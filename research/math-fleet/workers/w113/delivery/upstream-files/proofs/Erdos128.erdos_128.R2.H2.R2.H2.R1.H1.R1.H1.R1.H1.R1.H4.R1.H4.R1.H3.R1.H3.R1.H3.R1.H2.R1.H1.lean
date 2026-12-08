import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
def t14847 := AffineClosure.negative t12105 l12105
def l14847 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t14848 := AffineClosure.positive t14847 l14847
def l14848 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t15196 := AffineClosure.negative t14848 l14848
def l15196 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t15197 := AffineClosure.positive t15196 l15196
def l15197 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t15309 := AffineClosure.negative t15197 l15197
def l15309 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t15310 := AffineClosure.positive t15309 l15309
def l15310 : Linear 13 := ![1,-1,1,1,1,-1,-1,1,1,-1,1,-1,1]
def t15311 := AffineClosure.positive t15310 l15310
def l15311 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t15312 := AffineClosure.positive t15311 l15311
def l15312 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,-1,-1]
def t15313 := AffineClosure.positive t15312 l15312
def l15313 : Linear 13 := ![1,1,-1,-1,1,-1,-1,-1,1,-1,1,1,1]
def t15314 := AffineClosure.positive t15313 l15313
def l15314 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,-1,1,-1,1,1]
def t15315 := AffineClosure.positive t15314 l15314
def l15315 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t15316 := AffineClosure.positive t15315 l15315
def t15317 := AffineClosure.negative t15315 l15315
def l15317 : Linear 13 := ![-1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t15318 := AffineClosure.positive t15317 l15317
def l15318 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t15319 := AffineClosure.positive t15318 l15318
def t15320 := AffineClosure.negative t15318 l15318
def t15321 := AffineClosure.negative t15317 l15317
def t15322 := AffineClosure.negative t15314 l15314
def l15322 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t15323 := AffineClosure.positive t15322 l15322
def t15324 := AffineClosure.negative t15322 l15322
def t15325 := AffineClosure.negative t15313 l15313
def l15325 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t15326 := AffineClosure.positive t15325 l15325
def l15326 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t15327 := AffineClosure.positive t15326 l15326
def t15328 := AffineClosure.negative t15326 l15326
def l15328 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t15329 := AffineClosure.positive t15328 l15328
def l15329 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t15330 := AffineClosure.positive t15329 l15329
def t15331 := AffineClosure.negative t15329 l15329
def t15332 := AffineClosure.negative t15328 l15328
def t15333 := AffineClosure.negative t15325 l15325
def l15333 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t15334 := AffineClosure.positive t15333 l15333
def l15334 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t15335 := AffineClosure.positive t15334 l15334
def t15336 := AffineClosure.negative t15334 l15334
def t15337 := AffineClosure.negative t15333 l15333
def l15337 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t15338 := AffineClosure.positive t15337 l15337
def l15338 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t15339 := AffineClosure.positive t15338 l15338
def l15339 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t15340 := AffineClosure.positive t15339 l15339
def t15341 := AffineClosure.negative t15339 l15339
def l15341 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t15342 := AffineClosure.positive t15341 l15341
def t15343 := AffineClosure.negative t15341 l15341
def t15344 := AffineClosure.negative t15338 l15338
def l15344 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,-1,-1]
def t15345 := AffineClosure.positive t15344 l15344
def t15346 := AffineClosure.negative t15344 l15344
def l15346 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t15347 := AffineClosure.positive t15346 l15346
def t15348 := AffineClosure.negative t15346 l15346
def t15349 := AffineClosure.negative t15337 l15337
def l15349 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,-1,-1]
def t15350 := AffineClosure.positive t15349 l15349
def l15350 : Linear 13 := ![1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,-1]
def t15351 := AffineClosure.positive t15350 l15350
def l15351 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t15352 := AffineClosure.positive t15351 l15351
def l15352 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t15353 := AffineClosure.positive t15352 l15352
def t15354 := AffineClosure.negative t15352 l15352
def l15354 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,1,1,-1]
def t15355 := AffineClosure.positive t15354 l15354
def l15355 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t15356 := AffineClosure.positive t15355 l15355
def t15357 := AffineClosure.negative t15355 l15355
def t15358 := AffineClosure.negative t15354 l15354
def t15359 := AffineClosure.negative t15351 l15351
def l15359 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t15360 := AffineClosure.positive t15359 l15359
def t15361 := AffineClosure.negative t15359 l15359
def t15362 := AffineClosure.negative t15350 l15350
def t15363 := AffineClosure.negative t15349 l15349
def l15363 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t15364 := AffineClosure.positive t15363 l15363
def t15365 := AffineClosure.negative t15363 l15363
def l15365 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t15366 := AffineClosure.positive t15365 l15365
def t15367 := AffineClosure.negative t15365 l15365
def t15368 := AffineClosure.negative t15312 l15312
def l15368 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t15369 := AffineClosure.positive t15368 l15368
def l15369 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t15370 := AffineClosure.positive t15369 l15369
def l15370 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t15371 := AffineClosure.positive t15370 l15370
def t15372 := AffineClosure.negative t15370 l15370
def t15373 := AffineClosure.negative t15369 l15369
def l15373 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t15374 := AffineClosure.positive t15373 l15373
def l15374 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,-1,1,-1,1,1,1]
def t15375 := AffineClosure.positive t15374 l15374
def l15375 : Linear 13 := ![1,-1,1,-1,-1,1,-1,1,1,1,-1,-1,1]
def t15376 := AffineClosure.positive t15375 l15375
def t15377 := AffineClosure.negative t15375 l15375
def t15378 := AffineClosure.negative t15374 l15374
def l15378 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t15379 := AffineClosure.positive t15378 l15378
def l15379 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t15380 := AffineClosure.positive t15379 l15379
def t15381 := AffineClosure.negative t15379 l15379
def t15382 := AffineClosure.negative t15378 l15378
def l15382 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t15383 := AffineClosure.positive t15382 l15382
def t15384 := AffineClosure.negative t15382 l15382
def t15385 := AffineClosure.negative t15373 l15373
def l15385 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t15386 := AffineClosure.positive t15385 l15385
def l15386 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t15387 := AffineClosure.positive t15386 l15386
def t15388 := AffineClosure.negative t15386 l15386
def t15389 := AffineClosure.negative t15385 l15385
def l15389 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t15390 := AffineClosure.positive t15389 l15389
def t15391 := AffineClosure.negative t15389 l15389
def t15392 := AffineClosure.negative t15368 l15368
def l15392 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t15393 := AffineClosure.positive t15392 l15392
def t15394 := AffineClosure.negative t15392 l15392
def l15394 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t15395 := AffineClosure.positive t15394 l15394
def l15395 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,1,-1,-1,-1,1]
def t15396 := AffineClosure.positive t15395 l15395
def l15396 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t15397 := AffineClosure.positive t15396 l15396
def t15398 := AffineClosure.negative t15396 l15396
def t15399 := AffineClosure.negative t15395 l15395
def l15399 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t15400 := AffineClosure.positive t15399 l15399
def t15401 := AffineClosure.negative t15399 l15399
def l15401 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,1]
def t15402 := AffineClosure.positive t15401 l15401
def t15403 := AffineClosure.negative t15401 l15401
def t15404 := AffineClosure.negative t15394 l15394
def l15404 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t15405 := AffineClosure.positive t15404 l15404
def t15406 := AffineClosure.negative t15404 l15404
def l15406 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t15407 := AffineClosure.positive t15406 l15406
def l15407 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t15408 := AffineClosure.positive t15407 l15407
def l15408 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t15409 := AffineClosure.positive t15408 l15408
def t15410 := AffineClosure.negative t15408 l15408
def t15411 := AffineClosure.negative t15407 l15407
def l15411 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t15412 := AffineClosure.positive t15411 l15411
def t15413 := AffineClosure.negative t15411 l15411
def l15413 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t15414 := AffineClosure.positive t15413 l15413
def t15415 := AffineClosure.negative t15413 l15413
def l15415 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t15416 := AffineClosure.positive t15415 l15415
def t15417 := AffineClosure.negative t15415 l15415
def t15418 := AffineClosure.negative t15406 l15406
def l15418 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t15419 := AffineClosure.positive t15418 l15418
def t15420 := AffineClosure.negative t15418 l15418
def t15421 := AffineClosure.negative t15311 l15311
def l15421 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t15422 := AffineClosure.positive t15421 l15421
def l15422 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t15423 := AffineClosure.positive t15422 l15422
def t15424 := AffineClosure.negative t15422 l15422
def t15425 := AffineClosure.negative t15421 l15421
def l15425 : Linear 13 := ![1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t15426 := AffineClosure.positive t15425 l15425
def l15426 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t15427 := AffineClosure.positive t15426 l15426
def l15427 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t15428 := AffineClosure.positive t15427 l15427
def t15429 := AffineClosure.negative t15427 l15427
def l15429 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t15430 := AffineClosure.positive t15429 l15429
def t15431 := AffineClosure.negative t15429 l15429
def l15431 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,1,1,1,-1]
def t15432 := AffineClosure.positive t15431 l15431
def t15433 := AffineClosure.negative t15431 l15431
def t15434 := AffineClosure.negative t15426 l15426
def l15434 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t15435 := AffineClosure.positive t15434 l15434
def t15436 := AffineClosure.negative t15434 l15434
def t15437 := AffineClosure.negative t15425 l15425
end W113Vega13.C00

namespace W113Vega13.C00.N15316
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15316
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15316.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x962755905990922a010,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13a020904012d02]⟩,⟨2,0x1c0180991f75fe01cc94,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13a02012d020904]⟩,⟨2,0x1b526e4d8a1fccae6ab0,0x120101011001,[.raw 2 0x37ddd7d 23 0x13602053a053905340a2f0a2b1422021d041804160f13]⟩,⟨2,0x1007e1c12cc869fa1db0,0x110012000111,[.raw 2 0x35f7fd5 33 0x12d02733a193901b433412e732b02270a1a06190a1806140a131a12061102b61b]⟩,⟨2,0x9e553cde28b15b08680,0x101101211000,[.raw 2 0x375dd7f 14 0x133020b04013a012d012b022208]⟩,⟨2,0xa779c391da09230fd84,0x1001102111001,[.raw 2 0x1f5f57d 27 0x193a2d371933192b012a0a1a081708160813141208117317012f02]⟩,⟨2,0x6c7bf21359baba5b3e4,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,0x3103eb1b47d38020720,0x121101011001,[.raw 2 0x375dd7d 14 0x136020904013a012f012b022208]⟩,⟨2,0x369586c132fad87cd20,0x10110201111,[.raw 2 0x3dd7f55 19 0x53705341422041f0219021802160a0f013902]⟩,⟨2,0x499a2e7cb25b2447fac,0x10112001111,[.raw 2 0x3dd7f55 17 0x5370534041f0219021802160a0d013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15316.length) := [(0x29352f63afd29cf0c728,0,25),(0xa2604048124af1805a0,3,13),(0x4b9505f2f85271961f78,3,16),(0x138029e318c1ed93aea0,3,24),(0x3f6953e8de93d4789ef8,3,26),(0xd58694f215c1fdb06d74,3,46),(0x11fbd0341e59d30c1c98,7,31),(0x16d3398e4392b2faf64c,13,58),(0x2342739c41fbdb2cadc4,14,43),(0x3543ada2609dfab9ed0,16,24),(0x171ab2063b2968cbb888,16,58),(0x7b41271782e7a5edef8,18,26),(0x4023a79b9e1d1ddf6b8,18,29),(0x2dcecb39b6319431498,18,34),(0x5115fa7190a423529da8,18,47),(0x4f2853762ecc85398b88,18,57),(0xea1789bc4da62bf2c30,19,47),(0x3d9ac1dab70817ce964,19,55),(0x3987cc396cae530fc64,19,57),(0x155ee47a47fbbe24d360,20,34),(0x2df8ac8a38800e390750,22,34),(0xccd1ddaa55ab73670c0,22,43),(0x6f75a099f00eb7a39578,23,34),(0x222a132776e2649252b8,23,55),(0x1a813ff9738f5728f198,24,26),(0x6e5b9355713be7f6328,24,29),(0xc67cabcf51fc0cbb7d8,24,31),(0x4f7a44316a82726eb63c,24,47),(0x42b0cfc29b3469152084,24,49),(0x7691de43dfeaed085c4,24,51),(0x2e63d5708e216ee5d80,24,52),(0x3581cf85336f1b95d9a8,24,55),(0x23043db091ae9bac32e4,24,58),(0x392b5957c8c82c4c590,25,25),(0x113035d0f8e24685e288,25,36),(0x10abd836621cadfc1d1c,25,43),(0x2ba356932f3ce58555c,25,55),(0x181d9e08ade0ec6d68,26,40),(0x42ab52152fc03f081edc,26,49),(0x5ff6da3e8ae5f3349274,26,56),(0xfe6fe9d1ce8207a69a0,28,34),(0x38434c9b4e3a315c86f0,29,36),(0xe3c886c86695336b3c,29,39),(0x27e1b07c8793532fd4,29,40),(0x5b7e5ccdd95b683094,29,42),(0x3f90a635d0d1fefb7eb0,29,49),(0x2c2eb7dfd1a2e6f81400,29,51),(0x177ba7793b69eb7273a8,29,52),(0xb754404dac98424a364,29,55),(0x62a7b8e3cd0b9cb295c8,31,34),(0x2223ebee607fa850ac,31,40),(0x95662d9dbfb65f1e1bfc,31,47),(0x1a0b976572a27654772c,31,55),(0x2d6a567478993f4be98,32,49),(0x1540a59558f00c768b18,32,56),(0x35a7b621316da50aff48,33,34),(0x7ee5e84e6fcca120f02,33,56),(0xd0beef4712b6708a9e4,34,39),(0x2290456b3b0f858da8,34,40),(0x4e4150d085ce0bb69a8,34,42),(0x943241067d47c6dab8,36,40),(0xbde8b09fc56b222914,36,41),(0x8afac288fb903a281a80,36,47),(0x10d7f1766282651d930,39,47),(0x4ffc6c5f4800e182446,39,51),(0x13cc666cea505ee100e,39,52),(0x3b6410a3dda36899a10,39,58),(0x1451e91b7b2f2e68b58,40,51),(0xbcd7f08f0efcb8ccf5,40,56),(0x49fee7ed67ebf704b0,42,43),(0x40ef3d5125298668658,42,47),(0x1c04dbebb97dbc55470,43,43),(0x8b2c949525f0096083c,43,50),(0x19287bcf700113facb0a,46,56),(0x3c0cf8e6185b0aa2f44a,47,52),(0x544b526a840d4358c6be,49,49),(0x94f6dc3d9ecaa7382c12,49,55),(0x587125b16f23f0c5d4c8,49,56),(0x558bc317f9877bc62eca,49,58),(0x1fc80bab4170ed6608f8,52,57),(0x7c24255a1f0a15156ff9,54,56),(0x12aa85d637d2d9c79956,55,56)]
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
theorem conclusion : AffineWireTree.Solves t15316 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15316

namespace W113Vega13.C00.N15319
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15319
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15319.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4a392b5b4afde9580,0x110101020001,[.raw 2 0x35ddffd 27 0x13c0137012f0222080539053805330a2f061a021802140a030f11]⟩,⟨2,0x2be1696ba181b4c40,0x120101010001,[.raw 2 0x37dddfd 27 0x13c0137012f0222080539053805330a2f0218061602140a030f11]⟩,⟨2,0x348450ddfc7759bf8,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0x45ec47d77b6eaa9f0,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0x8d1ef15e33616258,0x1101211000,[.raw 2 0x3f5dd7f 10 0x13302012d0222020c06]⟩,⟨2,0xe424791f63038e28,0x100101211000,[.raw 2 0x37ddd7f 23 0x13102053b052d052b1422021d021a0218021602150f13]⟩,⟨2,0x42e0037c7430e5c8,0x1000102111100,[.raw 2 0x1fdf55f 21 0xa3b053705340a31041a0219021802160a11013a02]⟩,⟨2,0x1f4bb4b3da259ea80,0x1020100111100,[.raw 2 0x1fdf55f 25 0x53b05380a370a34052e14230a22021a061802160f15013a02]⟩,⟨2,0x2536bce803036a60,0x1001101210001,[.raw 2 0x1f5ddfd 29 0xa3c0a3b05370a33053214220619021802160a001415012f0222020306]⟩,⟨2,0x1f316aa7961b46de8,0x1001010121110,[.raw 2 0x1f77757 27 0x539053805330a2f061a021802140a030f11013c0137012f022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15319.length) := [(0x1016aa39507258df0,1,25),(0x99fe40e791c204050,3,18),(0x6a0348c1e70b608,3,39),(0x75cebe827bed9d208,13,60),(0x43911464b4836128,15,52),(0x142fe8230f3d1c846,16,24),(0x2e2ac83fd346431f0,16,26),(0x5124020d0c82d12c8,16,52),(0xc97969d3e187e850,17,34),(0x9e1ad76543274500,18,56),(0x4b95e3d93b5f8c2a,19,24),(0x1dd6d9e791f94fc68,19,51),(0x148ae283747fac7a8,19,56),(0x6fa9b5ac4501d77f0,20,36),(0x2c3c025ec6b972fa8,20,52),(0x83371c14c648dba70,22,60),(0xcd68025d62d67a2,24,24),(0x358aafebdee15afd6,24,25),(0x26d6103bd16d2840e,24,26),(0x2ac99ef6325162246,24,31),(0x9ade6a49ebfdb0ccc,24,36),(0x180e3a45c194b2d7,24,42),(0x494d6c1b8b96d23f3,24,47),(0x65a2d5b2de902be99,24,49),(0x25926028a5b31b294,24,52),(0x1ec09f3e799a7419b,24,59),(0x1fd4685eac5f25276,24,60),(0xfec915c48358f920,25,29),(0x172e3f6c319c1ae0,25,47),(0x1afe3ca1b7b5b7598,25,51),(0x27f0a61a5e1884388,25,52),(0xabcbb9a3022f1f58,25,56),(0x4bb4a56c31fe69740,26,26),(0x13e2b95ab0e222a130,26,36),(0x8026bf6d3f853bd10,26,47),(0x9e374cb303411fcd8,26,49),(0xe8f874bd9899f7f8,26,56),(0x7d1d2590f1c2338d8,26,60),(0xb4c8c6e8e0dad0fa0,27,47),(0x10be83657a076071e0,28,34),(0x327eb86654e6e7d78,28,55),(0x4e65196764abe5fd0,29,36),(0x5189c5fbf60a94ed8,29,60),(0x4a64744173f637360,31,34),(0xeb4125aa666973038,31,47),(0x49eb55a4d7741c518,31,56),(0x14c5c2385fff8e88,31,57),(0x5f848df116fc0a98,32,49),(0x4dafcf385d825db8,32,52),(0x34a46bae1a8ea3b10,32,59),(0x39d4c58416f2210f0,32,60),(0x1681fb6467a55ba90,33,34),(0x68917bdfbed5485c8,33,49),(0xc557998a4bf42630,33,59),(0x19056412daace7a38,34,38),(0xd718c9d37aa13628,34,39),(0xf94d11bbe18ba478,34,40),(0x20ef5dc054839108,34,42),(0x2ed54fc8b257edd9d0,36,46),(0x9df8891258dd1e7c,39,51),(0x9fa5da76487a7788,40,55),(0x3f8496c800d003a4,41,52),(0x48152f5377506610,42,47),(0x332280a09bddfd50,42,51),(0x211b64a73b486700,42,55),(0x1748351fa2147ae58,43,43),(0x357b62e25854eb058,43,58),(0x47b18eb670f61b6c0,44,56),(0x4c00a7136d2d0561c,45,55),(0x6c973917af6914bf0,46,49),(0xa6c536fd0cb3e3660,46,59),(0x71e64b615ddd55f88,46,60),(0x1a48242914b0465464,47,60),(0x5ff609a115e360244,49,49),(0x1a13539d26b1b1c718,49,51),(0x82f18c81d498b369c,49,56),(0x4da4283ecabcb2284,50,56),(0x88d2d3c9aa6ff9e94,50,57),(0x4af7c57ac6a165ed8,54,55),(0x4b66f874657b57904,55,55),(0x9a52b51ea03e6b6a8,55,58),(0x137a10d9f579db996c,57,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t15319 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15319

namespace W113Vega13.C00.N15320
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15320.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x5b120,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,29678,0x1000102111100,[.raw 2 0x1fdf55f 23 0x53c0f3b0537053305310a24061a021902110f13013a02]⟩,⟨2,72571,0x1020100111100,[.raw 2 0x1fdf55f 29 0x143c193b0a391438143705330a220620061a0a18061602132819013a02]⟩,⟨2,0x1c84d,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0x5fd14,0x120101011001,[.raw 2 0x37ddd7d 25 0x136020a3c053b053905340a2b1422021d021a0418020e0f15]⟩,⟨2,15446,0x10112001111,[.raw 2 0x3dd7f55 17 0x5370534041f0219021802160a0d013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15320.length) := [(7505,0,0),(14999,0,1),(14968,0,2),(15004,0,3),(15014,0,4),(15014,0,5),(15000,0,6),(15017,0,7),(15011,0,8),(15001,0,9),(14997,0,10),(15010,0,11),(15003,0,12),(0x90913,0,26),(0xca93e,0,29),(0x99e7a4,0,47),(7502,1,1),(15033,1,2),(14987,1,3),(15021,1,4),(14971,1,5),(15020,1,6),(15018,1,7),(15003,1,8),(15000,1,9),(14999,1,10),(14984,1,11),(15050,1,12),(0x4a046,1,24),(7562,2,2),(15005,2,3),(14981,2,4),(14853,2,5),(14983,2,6),(15063,2,7),(15036,2,8),(14926,2,9),(15064,2,10),(14991,2,11),(15024,2,12),(7519,3,3),(14970,3,4),(14991,3,5),(15002,3,6),(15000,3,7),(15005,3,8),(14995,3,9),(15010,3,10),(14995,3,11),(14981,3,12),(0x9b449,3,24),(0xde1db,3,34),(62185,3,49),(0x3ad21a,3,51),(0x34d04,3,52),(0x227679,3,56),(0xe11aa,3,57),(0x1c9868,3,59),(0x16c8ac,3,60),(7487,4,4),(15028,4,5),(14979,4,6),(15002,4,7),(14964,4,8),(15028,4,9),(15022,4,10),(15023,4,11),(14963,4,12),(7575,5,5),(14986,5,6),(14946,5,7),(14940,5,8),(15089,5,9),(14949,5,10),(15032,5,11),(14891,5,12),(7511,6,6),(14984,6,7),(15012,6,8),(14996,6,9),(15012,6,10),(14992,6,11),(15026,6,12),(7524,7,7),(14993,7,8),(14965,7,9),(15035,7,10),(14988,7,11),(14991,7,12),(7505,8,8),(14972,8,9),(15022,8,10),(14986,8,11),(15038,8,12),(7518,9,9),(14975,9,10),(15012,9,11),(14964,9,12),(0x6d2c6,9,43),(7503,10,10),(14982,10,11),(15055,10,12),(7505,11,11),(14998,11,12),(0x163c97,11,26),(0x53d0d9,11,52),(0x1f4413,11,60),(7514,12,12),(8404,15,56),(95161,16,56),(0x4cd99,17,56),(0x1db592,18,34),(0x49f15,18,55),(0x60aa2,18,56),(0x107bc4,18,57),(64954,18,59),(22439,18,60),(0x2d68e,19,55),(0x11acb4,22,34),(93026,22,43),(76153,24,31),(0x2d974,24,34),(0x60aa5,24,36),(0x70022,24,48),(0x627b5,24,49),(0xd3364,24,52),(77487,24,58),(0x64e55,24,60),(18178,25,29),(0x1ed43,26,34),(0x5cbf2,26,36),(17771,26,45),(0xa46ce,26,49),(0x9785a,26,56),(0x18f5e,26,58),(0x16f0f3,29,36),(0x373cc,29,50),(0x6f5ed,29,58),(44586,31,34),(0x50681,31,47),(0x277d7,31,56),(0x2e8d6,31,60),(0x275e44,34,36),(52417,34,39),(0x1358f4,34,43),(0x6e08a,34,48),(0x1da2f,34,52),(0xc7e4b,34,59),(0x16b7fe,36,47),(0x655c2,36,55),(0xcd8ac,36,57),(0xf1663,36,59),(0x1cfb40,36,60),(28912,43,43),(0x244f7,43,59),(80804,46,56),(0x4e9c8,48,56),(43095,49,49),(0xe20b7,49,51),(0xbec7b,49,52),(0x14e5a2,49,55),(0x1bca56,49,56),(1470,51,51),(0x158516,52,52),(0x25ec43,52,57),(0x1b6d38,52,58),(0x8dc41,52,59),(0x1e3dc7,52,60),(0x3b92d,53,56),(0x11b7ce,55,56),(0x88eba,55,58),(0x27008,56,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1c03d,![1,-3,2,0,4,-2,-2,3,-1,-1,0,4,-4]),(0x2d9b1,![2,-1,0,-4,0,1,1,2,1,-2,-1,-2,-1]),(22278,![1,4,-2,-3,3,-3,3,-2,0,3,-2,1,-1]),(1009,![1,10,25,-3,-7,-40,5,7,11,-19,15,-6,20])]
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
theorem conclusion : AffineWireTree.Solves t15320 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15320

namespace W113Vega13.C00.N15321
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15321
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15321.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x16ca3481,0x110101000120,[.raw 2 0x35ddfdf 8 0x13402013b020c04]⟩,⟨2,0x8f0ec1b,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0x9f22c6,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0x1978d93,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xca368ab,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,0x7aff98,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x8f17cee,0x20101011001,[.raw 2 0x3fddd7d 21 0x137020539052f0a22021d021802160210020e0a11]⟩,⟨2,0x39913db,0x10101021001,[.raw 2 0x3dddf7d 27 0x13702053b14390a3805340f2f0a22041b081a061802100a0b1917]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15321.length) := [(0xad012,0,0),(0x15a14f,0,1),(0x15a4a2,0,2),(0x15a23f,0,3),(0x15a155,0,4),(0x159f30,0,5),(0x159f2a,0,6),(0x15a703,0,7),(0x159fe6,0,8),(0x159b52,0,9),(0x15a301,0,10),(0x15a043,0,11),(0x159e5b,0,12),(0x1b486fb48,0,47),(0x776d0979,0,56),(0xad07a,1,1),(0x159fc7,1,2),(0x15a104,1,3),(0x15a18e,1,4),(0x15a1a3,1,5),(0x15a175,1,6),(0x159eb4,1,7),(0x15a0fd,1,8),(0x15a34b,1,9),(0x15a028,1,10),(0x15a136,1,11),(0x15a214,1,12),(0xacefc,2,2),(0x159ed5,2,3),(0x15a3a7,2,4),(0x15a1cf,2,5),(0x15a1c0,2,6),(0x159ec7,2,7),(0x159d75,2,8),(0x15a392,2,9),(0x159fa5,2,10),(0x15a00f,2,11),(0x15a5ed,2,12),(0x8838cfb6,2,56),(0xad032,3,3),(0x15a1c6,3,4),(0x15a19d,3,5),(0x15a1c4,3,6),(0x159e00,3,7),(0x15a03c,3,8),(0x15a3fd,3,9),(0x15a054,3,10),(0x15a14c,3,11),(0x15a2fc,3,12),(0x85536d46,3,46),(0x5031718a,3,56),(0x34f42659,3,57),(0xa2617e6e,3,59),(0xad0ee,4,4),(0x159f33,4,5),(0x159fa6,4,6),(0x15a59a,4,7),(0x159ee6,4,8),(0x159c71,4,9),(0x15a2b0,4,10),(0x15a05c,4,11),(0x159f9c,4,12),(0xad0a5,5,5),(0x15a12f,5,6),(0x15a0ba,5,7),(0x15a390,5,8),(0x15a161,5,9),(0x15a121,5,10),(0x15a1bb,5,11),(0x159f23,5,12),(0xad097,6,6),(0x15a09b,6,7),(0x15a396,6,8),(0x15a138,6,9),(0x15a129,6,10),(0x15a1af,6,11),(0x159ef8,6,12),(0xad20b,7,7),(0x159972,7,8),(0x159edd,7,9),(0x15a0ca,7,10),(0x159e22,7,11),(0x15a7ce,7,12),(0xad2b3,8,8),(0x15a839,8,9),(0x159ee5,8,10),(0x15a2d1,8,11),(0x15a1e2,8,12),(0xad185,9,9),(0x15a153,9,10),(0x15a3bb,9,11),(0x159a95,9,12),(0x5a9ca08c,9,58),(0xad056,10,10),(0x15a038,10,11),(0x15a35a,10,12),(0xad0e5,11,11),(0x15a0ba,11,12),(0x2e9eaf6,11,52),(0xace35,12,12),(0x3006e601,12,56),(0x19a425c4,14,34),(0x10406bee,14,58),(0x8121882,15,24),(0x23f6870,16,24),(0x23da490,18,55),(0x525540e,18,57),(0x2ca2fb66,22,34),(0x8af681f,22,46),(0x3926e88,22,47),(0x37840,24,32),(0xd1a54d,24,35),(0x2ecf5a,24,42),(0x3e6df4a,24,44),(0x790a6a8,24,46),(0x33c75147,24,47),(0x4628085c,24,50),(0x56bcab6,24,52),(0x6fba56e,24,54),(0x8be44a0,24,55),(0x1b1fb5f,26,46),(0xe03f72b,27,34),(0xf3702a,27,47),(0xba3e62f,27,55),(0x371269,27,58),(0x33b51f1e,28,34),(0x16b1a874,29,55),(0x52ddd034,31,34),(0x1591e1b3,31,47),(0x771b8af,31,55),(0x3544dd2,32,34),(0x1fac6c00,34,44),(0x59f19bf,34,45),(0x4bb29f5f,34,48),(0xf0aec1cb,34,51),(0x13603ca,35,43),(0x421dd936,35,56),(0x44c2ffd9,36,43),(0x82d6e23a,36,55),(0x31c298a8,36,56),(0x85f9bc8b,36,57),(0x1b9bd21,40,43),(0x10a7d88,40,51),(0x1da8cfb,40,52),(0x4f205e,40,55),(0x1a6b65c1,43,43),(0x4bb6c8ee,43,47),(0x1d7680a1,43,59),(0x1e3c3c89,44,56),(0x37e5a816,44,58),(0x4aa16c3c,45,56),(0x2876e468,45,58),(0x260e3866,46,52),(0x2540ae8,46,59),(0x308192c4,47,59),(0x7b9063c8,49,52),(0x3ecb4dcf,49,55),(0x25d7a321,49,57),(0x38b4178b,50,58),(0x30117209,51,55),(0x230fee05,51,57),(0x9cb6079a,52,52),(0x74064802,52,58),(0x550c4b6,53,56),(0x1c76add1,55,55),(0x60469150,55,58),(0x191a9beb,55,59),(0x40588e5a,57,58),(0x58fbc90d,57,59),(0x1eb725d2,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1ab452f,![3,-4,3,-2,0,-1,-1,0,1,2,0,3,-2]),(0x4d82e,![1,-26,-16,-40,-33,22,22,21,34,-27,-5,-9,15]),(0x3f39a,![22,-7,8,-7,22,-11,-11,40,-40,-37,8,-16,17]),(0x1ba155,![27,-11,-31,-17,17,10,10,-28,-21,29,-13,-5,40])]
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
theorem conclusion : AffineWireTree.Solves t15321 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15321

namespace W113Vega13.C00.N15323
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15323
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15323.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2f072f2bbf3b1752e29e5c,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x56e4aec3bed648d96c61e,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0x7e97f0642877987875fa0,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,0x4e41e3e008fca92d14c00,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0x3cdb797ee31a522a2294,0x100101211000,[.raw 2 0x37ddd7f 21 0x1310205370534052b1e22021a02180215040e0f11]⟩,⟨2,0xf51d775bbb102be89e8a2,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x145034e431600a8f0da482,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0x9af1c78584e3e77c1aa8,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12d0222020c06013302]⟩,⟨2,0x1cbbeb616c75d041062d4,0x110102000011,[.raw 2 0x35dfff5 21 0x13a0205370a2f052b0a23021a0418021202110a11]⟩,⟨2,0x11bdd119221431413c3d56,0x1011010200111,[.raw 2 0x1d77fd5 21 0x5370534052b1e22021a02180215040e0f11013102]⟩,⟨2,0x4b4d118a7b7fd14ab676a,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x8d5f769a414ae60a859ce,0x20101011001,[.raw 2 0x3fddd7d 12 0x13702012f0222020c020908]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15323.length) := [(0x1ef78e2f305ddc7f65258,3,26),(0x2f5faef9004507828214a4,3,33),(0x4139ba007f183e26d0e04,13,13),(0xa6227fee9d191c86a4124,13,14),(0xc3c7f0deacc6d55c7b650,13,29),(0x943607eaa3f8008ebd668,14,14),(0x25d4fc35879857c4603ac,14,25),(0x2fa25ec9090785251c3e,14,40),(0x143dc8c15c97ae30194bb0,14,56),(0xa4fe29c64785fd9f0421a,14,58),(0x220fe5aafa8596c480ad02,15,55),(0x11f5b5cc3ab62a10c7eb9c,16,46),(0x1659cf5a031695c4ce3990,16,52),(0x1b6ce0be232a3b5f33c214,17,46),(0x2b8b115bd3be030a82ccb6,17,49),(0x95ebad358ba704a98ae68,18,56),(0x1d81839b127f3394203174,20,35),(0x1ceb8eb701e9995db93b94,21,34),(0x6e5bf6e242e48b85fdf12,21,47),(0x568a442396b2f29ff9b2c,22,26),(0x5dbcc6773a90783f25d34,22,34),(0x194938096e921a7b6aaec,22,55),(0x2caba80acf23cb34363184,22,56),(0x20fdd9de8538563de6d7a,22,57),(0x95198d7667c42c74266e0,23,34),(0x8258c042587714cafd2c8,23,47),(0x5fc0e2407f1ba223882b2,24,38),(0x81ce5cc80b0c6f6e876e,24,40),(0x1a401a4d4e509a748e5cf0,24,46),(0x14901ae14bc09051c0da3a,24,47),(0x7c8eae50fa5a80c242b4c,25,29),(0x119e04f0bda1253820b80c,25,35),(0x1c9e898ef55cc87e2a1716,25,43),(0x1a03169dd1dbd5b8c0dfc,25,58),(0x1d3c21bd9ea6c3ca87440,26,29),(0x69ec7f3d104035c4d265ec,26,34),(0x38f8cc5b02b5b902bc2114,26,46),(0xaa26f1fb00a297e980d80,26,47),(0x16dadcb0c7a8db19f43a4c,26,56),(0x17f5ea4886bdfa77aafcc0,26,58),(0x35960990a362dd3263a8b4,27,34),(0x6249ea7380f23cca7fd3dc,27,47),(0x28058b3a0c11908570ae4c,28,34),(0x3ff2af82e0a6b83e9e19c4,29,35),(0x69082f26f13f12942f8c,29,40),(0x174ba58b6453352aa21714,29,54),(0xff36b7461b430111d27e0,29,55),(0x513221fb53b8e3110b1e9e,29,58),(0x4ab8a0d887b463461de400,30,34),(0x1e51be2b6f053e0396744,30,35),(0x70f19ecbe244ac683f562,30,55),(0x7c588b4a71e06a5b95c8c,31,34),(0x648340acbc576a36b1268,31,47),(0x14b42a64f1c0bef7fdd82c,31,56),(0x8c44f3b10351e20caf3c,32,55),(0x5632df9992401d72a83ce8,33,35),(0x25b99228d3c164f0217846,33,47),(0xe38062923e113fa2e0d78,33,58),(0x80dc41551a0256dfb6daa,34,38),(0x50f6f1f07e1500044265a,35,39),(0x18f302379e900c69fd7020,35,51),(0x191542178ee2c1b2ff38b4,36,46),(0xbc9cb4d1d3914b7c8199,38,47),(0x90e3cb4feaebb830d8,40,40),(0x7be1404fe266a8769cae,40,43),(0x13a954567911a2ba733b2,40,55),(0x3d601b640b1a5b50ce647,41,55),(0x11e584ddf654e52f6d12b2,43,43),(0x717f7cc12ff81e27292f6,46,46),(0x40f750b7ce294f9a812f69,46,49),(0x81c4647a870566eb7be031,47,53),(0x561dd805ba74caa9ab889,48,56),(0xc4d1153f7515d3ead81c9,49,52),(0x155075c1a841c883f14992,51,51),(0x3f17e068f189bfab776b91,52,52),(0x3b901005afe77e47eeb9f0,53,58),(0x10b54ca04ba86f43ff0d67,55,55),(0x482bd578caa33307d7d20e,55,57),(0xd0d5eb62a235ab444e568,56,56),(0x4b6004ef1038ead2e6de8,56,58)]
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
theorem conclusion : AffineWireTree.Solves t15323 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15323

namespace W113Vega13.C00.N15324
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15324
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15324.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,8489,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0x373a5,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0x36d11,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,7611,0x100102111100,[.raw 2 0x37df55f 13 0x13a01310130012c0209012b02]⟩,⟨2,11217,0x110101000210,[.raw 2 0x35ddff7 8 0x13402013a020004]⟩,⟨2,0x26211,0x110101000211,[.raw 2 0x35ddff5 6 0x13202013a02]⟩,⟨2,0x1f3c9,0x110101020011,[.raw 2 0x35ddff5 31 0x53923380f3705320f31052f0f2d052c02210220041e0e1d0819501b013a02]⟩,⟨2,0x1d251,0x120101011001,[.raw 2 0x37ddd7d 12 0x13602013a0134012b022208]⟩,⟨2,13708,0x1011010200111,[.raw 2 0x1d77fd5 21 0x5370534052b1e22021a02180215040e0f11013102]⟩,⟨2,78512,0x120100111100,[.raw 2 0x37df55f 12 0x13a01360134022208012b02]⟩,⟨2,26223,0x1001010111200,[.raw 2 0x1f7757f 6 0x13a02013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15324.length) := [(22845,0,0),(44780,0,1),(43096,0,2),(42980,0,3),(43864,0,4),(44146,0,5),(44142,0,6),(43949,0,7),(43628,0,8),(44121,0,9),(44916,0,10),(43941,0,11),(43383,0,12),(0x10a4f9,0,43),(0x12cefa,0,47),(22799,1,1),(43720,1,2),(43872,1,3),(43810,1,4),(43893,1,5),(43887,1,6),(43735,1,7),(43436,1,8),(43579,1,9),(44646,1,10),(43905,1,11),(44417,1,12),(22803,2,2),(44674,2,3),(44519,2,4),(43349,2,5),(43316,2,6),(45007,2,7),(44113,2,8),(43127,2,9),(43402,2,10),(44849,2,11),(44957,2,12),(22532,3,3),(44430,3,4),(44132,3,5),(44025,3,6),(43923,3,7),(43986,3,8),(44208,3,9),(43414,3,10),(44347,3,11),(44371,3,12),(47315,3,24),(68185,3,49),(0x11ec8b,3,56),(22241,4,4),(43958,4,5),(43873,4,6),(44426,4,7),(43712,4,8),(44081,4,9),(43710,4,10),(44765,4,11),(44064,4,12),(22314,5,5),(44659,5,6),(43355,5,7),(44256,5,8),(44920,5,9),(44130,5,10),(43585,5,11),(43451,5,12),(22360,6,6),(43418,6,7),(44289,6,8),(44920,6,9),(44208,6,10),(43632,6,11),(43488,6,12),(22525,7,7),(44164,7,8),(43218,7,9),(43855,7,10),(44738,7,11),(44520,7,12),(0x9ab86,7,56),(22480,8,8),(44059,8,9),(44104,8,10),(43466,8,11),(44448,8,12),(22738,9,9),(44009,9,10),(43882,9,11),(42964,9,12),(0x1dbbc2,9,34),(22341,10,10),(43655,10,11),(43983,10,12),(22678,11,11),(43946,11,12),(0x6051bb,11,35),(0x116668,11,44),(0x31290e,11,51),(0xbafd9,11,52),(0x1283db,11,55),(0x2770e3,11,56),(0xf85de,11,58),(22735,12,12),(0x1ed79,14,29),(0x1f221,14,56),(54408,15,56),(0x6f4c1,18,56),(0x2905a,19,47),(0x5d8b5,22,34),(0x36e16,22,49),(0x146e72,24,34),(0x65c55,24,46),(0x47d44,24,47),(456,24,52),(14523,24,55),(73036,24,57),(22090,25,54),(0x32707,25,55),(97139,26,43),(3595,26,49),(0x372c6,26,56),(64594,27,34),(0xa7804,27,47),(0x18d5d,28,34),(73272,29,29),(0x729fb,29,34),(2756,29,40),(216,29,42),(21848,29,44),(0x39327,29,47),(0x35523,29,52),(0x9e9e1,29,55),(67982,31,56),(0x3411c,32,34),(3685,32,56),(0x8a66d,33,34),(0x36155,34,44),(0xc911e,34,50),(0x26bd9b,34,51),(0x2a7e8b,34,57),(55506,35,39),(0x5c49a,35,43),(0x185e87,35,49),(0x204ebc,35,56),(65510,35,57),(15245,40,52),(8452,40,57),(61779,43,44),(0x3ad95,43,55),(0x2f76e,44,47),(0x3b0a7,44,52),(0x1fff8,44,57),(0x6b536,45,56),(0xa67a6,46,52),(0x122d31,46,57),(0xeef4b,47,50),(0x18347e,47,57),(0x20aee8,49,51),(0xa3e5c,49,52),(0x183dfa,49,55),(0x11e0cf,49,56),(0xc4cba,49,58),(0xd6ed0,55,57),(0x1f587,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(935,![18,-40,1,-30,-3,-2,-2,28,21,-4,5,1,-15]),(77914,![2,0,0,0,2,0,0,1,-3,1,-1,4,-3]),(489,![17,2,2,1,22,-5,-5,6,-34,12,-7,40,-32]),(1457,![24,7,-40,-13,-12,22,22,-28,-1,29,15,-22,-29]),(810,![39,40,-6,-27,-8,-17,-17,10,-13,-31,25,-4,14])]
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
theorem conclusion : AffineWireTree.Solves t15324 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15324

namespace W113Vega13.C00.N15327
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15327
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15327.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1fc5482f1f76104118c0e8,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x3b7ff69e752da9ab90914,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x8ccc5f5eb5503e5f16b10,0x110102000011,[.raw 2 0x35dfff5 19 0x13a020538052e0220021a02190218020e0a0f]⟩,⟨2,0x133139eb8276b1f237b3a4,0x110102010001,[.raw 2 0x35dfdfd 10 0x139020138020c020106]⟩,⟨2,0x11b6945ab3e229e4b73e4,0x20101011001,[.raw 2 0x3fddd7d 12 0x13702012f0222020c020908]⟩,⟨2,0x1b612a4257575d0841120,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,0x481bf9f2f7cf2a7f937bc,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0x69deea0d36085f7689b58,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0x3f8ee95f16e3a2d9c7dc,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩,⟨2,0x160fe802dd2a594336998,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x29e794ad41b7696c356c0,0x100101211000,[.raw 2 0x37ddd7f 23 0x1310205390534052b1422021a021802160215020e0f13]⟩,⟨2,0x87c4345a60a57d6e4bb28,0x1011010200111,[.raw 2 0x1d77fd5 23 0x5390534052b1422021a021802160215020e0f13013102]⟩,⟨2,0x15c3be75612f7d5c29078,0x1110010200110,[.raw 2 0x15f7fd7 12 0x12f0222020c060133020004]⟩,⟨2,0x16d5c5a9ed79b98b20d48,0x21101011001,[.raw 2 0x3f5dd7d 12 0x137020904012f0222020c06]⟩,⟨2,0x210d4f54c181502b0754,0x1001012101110,[.raw 2 0x1f77757 10 0x138020c020106013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15327.length) := [(0xeab42da98a7dabd4186d8,3,33),(0x1bbcbccaa982294fff2ce8,11,26),(0x2b0d0d993f482f68f10268,11,33),(0x4ec7d1796b68b02b836b0,13,13),(0xc7dd7a9c3ecee0a19feb0,13,14),(0x8a264fcb2e943edc760d0,13,18),(0xa58fbe9805444b40f8f00,13,26),(0x17ee0cbd17292ad3ca4be0,13,58),(0x1a3002bfad65f9dc70be8,14,14),(0x1fb3e96b7da1ae3848278,14,22),(0x4e4651c9249392a4cb90,16,26),(0xfb12af9d581570e0e9808,16,46),(0x41f31b0f18c0eb1b199f8,17,17),(0x9d6871a6b9ffcbc4e4ac6,17,46),(0xece77205364fdd8339afc,17,49),(0x310e5be6777a1aac33b00,18,29),(0xad2b83e5cea73195d7ee0,18,35),(0x12214da0009886a1dbc540,19,35),(0x2d012f622e0975fdac66a,19,46),(0x2fc6efcb10631884b12a8,19,47),(0xdf208fb9ab4a3bb901bb0,20,47),(0xc2a17c97afd8f0656b240,22,22),(0x7cb4eeb5b3669e55cee8,22,26),(0x3630fe06ee7e9e7189ff10,22,58),(0x15477bb2b2c135713ca5e6,23,46),(0x73b8edc2521ccc6e4a390,23,47),(0x4b6b3451f352b643f4158,24,38),(0x12afeed3401953501caf0,24,39),(0x4fcc8a2a1270722e62388,24,46),(0x13a690f4e77b55fb3d919c,24,47),(0x70dea79142fa0522e1324,24,49),(0xe08ba60d380a3f3b175e8,24,56),(0x2dab8b53daf3731641a90,25,29),(0x6cd2b84ae5ed72cccd258,25,51),(0x29dc3c4d2d26f4fb8059c,25,52),(0x12df49ea5557504765288,26,26),(0x3f23d88a5746c8fd4355d8,26,35),(0x8dd159f9f7ad9fae33b52,26,46),(0x8b376230f1122e9fcdb64,26,58),(0x118ed56cd4ee4149c97ce8,27,35),(0x19a1c6405c5a3ad85f6424,27,47),(0x26db597a23df1933d88f4,28,34),(0x11f358a98e34cdfe67528c,28,35),(0x6ef8615be7771d4c73748,29,31),(0xa002a6d9fe2fe6da145c,29,39),(0x62616ea4b85add3e66e8,29,40),(0x63a26436747f21f81e4fc,29,49),(0x1986d1d925b6756264f0ec,29,58),(0x34a7c468fc3dcc76d2b64,31,34),(0x1e5f5b5cf5fd7caa5ec20c,31,35),(0x1e907300f8f9109695fb58,31,46),(0x120c2e968428ec4327a078,31,47),(0x3323378ea5402a1a831e18,33,35),(0x2539ba16ac12f8e3707c84,33,47),(0xbb8346800b77b73ce17a4,33,58),(0x246b0e7a1ec193a5dffd0,34,38),(0x51914e86dea31d1df6c56,34,39),(0x4e1b17c466a0b0053feb0,34,40),(0x29e7cc3ccc971f6a469da,35,39),(0x32cd641978862e6d30440,35,42),(0x26cb0e691e9acfbc2994c,38,58),(0x93e63f34105e49bc985a,39,44),(0x20e9ff58c47b5c262c29d,39,46),(0x84a9271681138830b55a,39,49),(0x517695f7f438f5db574,39,52),(0xe23fc690b83e6b4fcb2c,40,47),(0x25bc1ef566e69b69c649c,40,56),(0xdf6d4db6e6fae18f0524,40,57),(0xac54b1ad22969d5b1010,41,43),(0x4ef2702695b8b1643b56,41,46),(0x62709f5f88a8252c2892,41,47),(0xec36e37542ef550ac036,41,56),(0x66d0690118ceab428a4a,42,43),(0xa4020d600c1829b5502f,42,46),(0x2c5f67a6722f6d1111a62,42,47),(0x19aed59815773561ca4fa,42,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t15327 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15327

namespace W113Vega13.C00.N15330
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15330
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15330.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x8469b29e6,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13c020904012d02]⟩,⟨2,0x96047beea,0x1000100121100,[.raw 2 0x1fdf75f 21 0x13c0205380536052f0a22041d021a040d0a070f11]⟩,⟨2,0x126a946742,0x1000100111200,[.raw 2 0x1fdf57f 21 0x13c02053a05380a2d041d021b0216020e0a0b1411]⟩,⟨2,0x158900ddec,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13b0133012b06012d02]⟩,⟨2,0xc29c140da,0x110101000211,[.raw 2 0x35ddff5 6 0x13202013a02]⟩,⟨2,0xdd34127c2,0x120101010001,[.raw 2 0x37dddfd 14 0x13902013a0134012b022202030a]⟩,⟨2,0x940fbf0a8,0x120101011001,[.raw 2 0x37ddd7d 12 0x13602013a0134012b022208]⟩,⟨2,0x6d0374f96,0x110101020011,[.raw 2 0x35ddff5 8 0x139020104013a02]⟩,⟨2,0x78b40012,0x1020010101110,[.raw 2 0x1ff7757 16 0x13c012f012b022202030a0139020904]⟩,⟨2,0xf63bb624e,0x121101010001,[.raw 2 0x375ddfd 16 0x139020904013c012f012b022202030a]⟩,⟨2,0xa08944622,0x1021010101110,[.raw 2 0x1f77757 14 0x13a0134012b022202030a013902]⟩,⟨2,0x96047beea,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013b0133012b06]⟩,⟨2,0x88e7126e,0x1010012000111,[.raw 2 0x1df7fd5 12 0x13c012d012b060131020904]⟩,⟨2,0x624dae2f6,0x1110012000111,[.raw 2 0x15f7fd5 10 0x13b012d012b06013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15330.length) := [(0xac8f1e5da2,1,60),(0x41c6ddff38,3,12),(0x1777e9a0bae,3,43),(0x2f32dc8ed8,3,46),(0x19ee9b71c7a,3,49),(0x2d2839eb1c,3,54),(0x4349a9c234,3,57),(0x246f6a6df1c,3,60),(0x18dd99b0b0,7,29),(0x2b2443160c,11,14),(0x2e011959b8,11,22),(0xd507b8f9e8,11,26),(0x17407b3ad4,11,29),(0x4fbafad00c,11,33),(0xd4c73838d4,11,47),(0x30c62ef36e,11,52),(0xa06564d88,11,56),(0x3458aa24e0,13,36),(0x13f3bc6dce,13,43),(0x14a021ff48,16,34),(0xfd5312bbe,16,46),(0x4c378273e,16,57),(0x17143307e8,18,25),(0x4c73ebec58,18,34),(0x778ae967ac,18,35),(0x8bf333926,18,43),(0x4f77b4809a,18,46),(0x3ebaab07ae,18,47),(0x302c0b6ad8,18,49),(0x33682d173e,19,60),(0x48e6f47548,20,34),(0xb62d2105a,20,49),(0x2378536f38,22,34),(0xf684c0924,22,43),(0x61d65499e8,23,34),(0x184015d3f4,24,24),(0x8049ee4ac,24,29),(0x18035d5550,24,36),(0x28088b062,24,47),(0x8af7909778,24,49),(0x16f1c086b0,24,57),(0x1391441ec8,25,29),(0x108b7b2c08,25,36),(0x4f8624b8d4,26,36),(0x54bea7901e,26,43),(0x16c2827322,27,47),(0xdb699a07a,27,56),(0x13f728a0bc,29,29),(0x4f06e45c,29,36),(0x8397b2c26,29,43),(0x6954fc5180,29,49),(0x46b05f39ca,29,57),(0x69e1f73c8,31,31),(0x73fc66914c,31,34),(0x36149fe1de,31,49),(0x15c534ecd6,31,57),(0x54314a486,33,43),(0xb7a228f0e,34,39),(0x4d4906e88,34,42),(0x1672f84111e,34,49),(0x5deba0142,34,55),(0x9566f26434,34,60),(0x40d4c49e744,36,47),(0x277995f8da,36,49),(0x1f0e14496ba,36,55),(0x370439facc,36,58),(0x8b33664b8,39,43),(0x6ddde4747,39,52),(0x1e0df5c9,40,52),(0x99594830d,43,43),(0x9a852a295,43,48),(0x3cb2023d1d,43,49),(0x5ee0b2e5a0,43,56),(0x6b0d54c3c9,52,56),(0x537bf87b62,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t15330 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15330

namespace W113Vega13.C00.N15331
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15331
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15331.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x17aec0bd7c37e,0x120101010001,[.raw 2 0x37dddfd 14 0x13902013a0134012b022202030a]⟩,⟨2,0xe6a85b4d87e8,0x110101000210,[.raw 2 0x35ddff7 8 0x13402013a020004]⟩,⟨2,0x80ec538bf0ea,0x110101000211,[.raw 2 0x35ddff5 6 0x13202013a02]⟩,⟨2,0x4437b31f2ea4,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13b02013c02]⟩,⟨2,0xa5d243a658be,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404013c02]⟩,⟨2,0x1f1063f9a6ee,0x120101011001,[.raw 2 0x37ddd7d 12 0x13602013a0134012b022208]⟩,⟨2,0x5ca101b407e2,0x1102111000,[.raw 2 0x3f5f57f 10 0x13302013b012d012b06]⟩,⟨2,0x9ab629cc95d4,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13b0133012b06012d02]⟩,⟨2,0x6699437bfe92,0x1101211001,[.raw 2 0x3f5dd7d 14 0x133020004013b012f012b022208]⟩,⟨2,0x922cecf95a9c,0x111021000011,[.raw 2 0x357dff5 8 0x13c02013a022404]⟩,⟨2,0x185003f9cb26,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013b0133012b06]⟩,⟨2,0xdb3337669aa,0x11011020011,[.raw 2 0x3d75ff5 25 0x53c053a0a370a2f052b0a22041d021a021902180f15013b02]⟩,⟨2,0x7ba989a3fb54,0x1021010101110,[.raw 2 0x1f77757 14 0x13a0134012b022202030a013902]⟩,⟨2,0x1e47ae17a10c,0x110010200110,[.raw 2 0x35f7fd7 19 0x12f0222040537053402190218021604120a0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15331.length) := [(0x1924aae7ec8e0,1,59),(0x6f176cd82387c,3,35),(0x61cd277442372,3,46),(0x7839d2dc5ea0e,3,49),(0x412c39e6366f4,12,26),(0x2485ae5619d76,13,59),(0x1d3ac089d40,14,14),(0x8e96113f018e,14,60),(0x4831bdc82e20c,16,34),(0x80709db2ba18,16,46),(0x5d889e7bbb62,16,55),(0x1f7b5adb82034,16,59),(0x7556e4dfbc76,17,52),(0xcaf0e5942d4,18,25),(0x74c6193c7124c,18,35),(0x331b7c10445e,18,43),(0x1043aefaceb38,18,46),(0x1699611f36f12,18,47),(0x256bdcd822b32,18,51),(0x54077731c0a4,19,43),(0xee71c7174f44,19,59),(0x142e8c5630654,20,43),(0x1c802b50454b2,20,49),(0x20dd91d176be,20,56),(0x3884ccd5f80c,21,52),(0x2a849e973138c,22,34),(0x7451c3cb182e,22,52),(0x133b43eb23084,24,24),(0x741b7081aae98,24,34),(0x19349f65baa,24,39),(0xfafc8fb6e6da,24,43),(0x97b1cc0ed9f2,24,46),(0x3664c08616170,24,49),(0x18010393b4f3c,24,52),(0x56d7f05c8464,24,56),(0x185060b5a50b8,25,29),(0x1015780f5cbf0,26,34),(0x65a5a3125da,26,43),(0x535f8f5e38e0,26,50),(0x1ba0c3e0c5f8e,26,60),(0x12b066814db70,29,35),(0x1f90a7c4e86e0,29,36),(0x1a4a3c54ce6c2,29,45),(0x204b41c931e18,29,47),(0x265b54cb138c0,29,49),(0x4b114682f8df2,29,57),(0x1db2e4f16eb9e,29,59),(0x93be5569e4a0,30,34),(0x29fd2cefb3e0,31,47),(0x137e4db2bfd06,31,57),(0x169181ad35788,32,36),(0x6ee8f3a82640,34,39),(0x2a41710830734,34,55),(0x7b666ac35f1b2,34,56),(0x48aee2bc4c69e,36,44),(0x1dabdb558d7b2,36,46),(0x14296979111028,36,47),(0x98802ee76bbf0,36,49),(0x14ced624c9f080,36,55),(0x145d6f8adbd7ae,36,58),(0x23d3c31ed4250,36,59),(0x6c91d1a2d7d3,39,43),(0x65bd9b16b86d,39,52),(0xf5bbc8c63313,43,43),(0x10f2b6790fdfb,43,51),(0x1a49fc517298c,45,60),(0x721d7bd123659,47,60),(0x2ca63a28794f2,50,59),(0x10fa286a17762,52,52),(0x105e270e44ae,52,55),(0x5abbc584e2b7f,52,56),(0x6b08129d9be6,52,59),(0x155c09e3f3b02,55,60),(0x2379c6ff30de6,56,60),(0xd709f3cc8e3e,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 74
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t15331 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15331

namespace W113Vega13.C00.N15332
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15332
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15332.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x17ad6df1a08,0x1100102111100,[.raw 2 0x17df55f 15 0x13a01310130012c040c020b013b02]⟩,⟨2,0x9bd59acc13e,0x110101000211,[.raw 2 0x35ddff5 6 0x13202013a02]⟩,⟨2,0x7601018aa18,0x110101000210,[.raw 2 0x35ddff7 8 0x13402013a020004]⟩,⟨2,0xf83f48c9c,0x1100120111100,[.raw 2 0x17df55f 10 0x13a0224020b06013b02]⟩,⟨2,0x25f8d69d78,0x110101020011,[.raw 2 0x35ddff5 8 0x139020104013a02]⟩,⟨2,0x510a79c727a,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a022404013b020b04]⟩,⟨2,0xf3864789004,0x120101010001,[.raw 2 0x37dddfd 14 0x13902013a0134012b022202030a]⟩,⟨2,0x4815500c4c2,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0xc1a4eeaa968,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0x20fba517016,0x11021000011,[.raw 2 0x3d7dff5 10 0x13b02013a0224020b06]⟩,⟨2,0x442abed318,0x120101011001,[.raw 2 0x37ddd7d 12 0x13602013a0134012b022208]⟩,⟨2,0x18eccff95a8,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0x60cacb0eb56,0x111021000011,[.raw 2 0x357dff5 10 0x13b020b04013a022404]⟩,⟨2,0x3a05c3f41c,0x1120101011000,[.raw 2 0x17ddd7f 10 0x12e02013b0222020206]⟩,⟨2,0x3fb108fce9a,0x1021010101110,[.raw 2 0x1f77757 14 0x13a0134012b022202030a013902]⟩,⟨2,0x2b0755c0b5c,0x110010200110,[.raw 2 0x35f7fd7 19 0x12f0222040537053402190218021604120a0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15332.length) := [(0x9fab6ec93e84,3,35),(0xb0df5f07ec8,3,46),(0x86474f9b7d9c,3,49),(0x5876a81aae42,3,55),(0x276c185a0b8,4,36),(0x4cf3cc96ed28,11,26),(0xb0e5464d94a0,11,47),(0x31e3a061fda4,11,53),(0xc84305d80e8,11,55),(0x81f9aeb9d258,11,57),(0x422d8d32c10,12,19),(0x1e5ad3b3e560,12,20),(0x1017afd30dc0,12,22),(0x126ebd54aa04,12,26),(0x12f0489e3c34,12,29),(0x1320d2a1b0c,12,39),(0x4a414887f2c,14,14),(0x44ad629ac582,16,34),(0x84ce7b03f7e,16,52),(0x25800c3c72c,18,25),(0x1d91173f201c,18,34),(0x1dceb3df6cc8,18,35),(0x635e6319a8a,18,43),(0xe7a89a48fe6,18,46),(0x287f92e600ac,18,49),(0x3489e158ff8,18,51),(0x1463287f36b4,18,52),(0x76bd849a034,20,34),(0x17cc75463346,20,49),(0x2dc9dbb46a90,22,34),(0x159d09081676,23,34),(0xdae4d9abc24,24,24),(0x5350b3b4f4e0,24,34),(0x542a51167cc,24,43),(0x113d0f763bf0,24,46),(0x2150f07780a0,24,49),(0x14278026e0d8,24,52),(0x29ca1d18554,24,59),(0x8855e18c070,25,29),(0x10627dffb8d4,25,36),(0x90d51ee2a3c,26,29),(0x94b94dc8bb8,26,36),(0x47afb94d4ecc,29,35),(0x1d2699cca0ec,29,36),(0x429dd53f272,29,44),(0x260e416f78ca,29,47),(0x7f58028d4f8,29,49),(0x348d3fcc68a6,29,57),(0x4d03b6d38cc,31,34),(0x6b3f5b7b1dc,31,46),(0xaf95c98e184,31,52),(0x1ea92036c1c,31,57),(0x6dc99ff16ea,32,52),(0x164105cf1faa,34,36),(0x3bb394b70b,34,42),(0x3e6018a4351,34,48),(0x6165066b586a,34,49),(0x2b18a6a795d8,34,55),(0x8d5a9f7d9858,34,56),(0x11dde5b298d0,36,46),(0x11daeb636bbd0,36,47),(0x11f44277b85a0,36,55),(0x687475e63d5c,36,57),(0xe54de1970332,36,58),(0x2487c9e0a7c,39,43),(0x2baa5bbebe8,39,52),(0x2cfe2c671b,40,52),(0x13cf98c22b1,42,52),(0x5bccf3d1dbe,43,43),(0x158c5353caec,46,59),(0x28136d5a5aa2,49,52),(0x1cdf2bd523c6,52,56),(0x5e0ec17643ae,56,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 69
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t15332 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15332

namespace W113Vega13.C00.N15335
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15335
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15335.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xa5ca5bc1e4cfde2,0x1000100121100,[.raw 2 0x1fdf75f 21 0x13b0205380536052f0a22041d021a040d0a070f11]⟩,⟨2,0x7570135f9631c2e,0x1000100111200,[.raw 2 0x1fdf57f 19 0x13b0205380a2d041d02180216020e0a0b0f0f]⟩,⟨2,0x144fdd314ea52cc,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13b02012b020b04]⟩,⟨2,0x2ffe4c34219a6,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13b020904012d02]⟩,⟨2,0xb10fe9495781b04,0x1001102111000,[.raw 2 0x1f5f57f 25 0x193b0a3923330a2e142b0525021304120211020d3715012d02]⟩,⟨2,0x3f2e00b2d6ddaae,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0x3d34e4499b4ad28,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013902]⟩,⟨2,0x9e5ed8040f2e468,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013602]⟩,⟨2,0x49c247e1ac26e2,0x120101011001,[.raw 2 0x37ddd7d 14 0x13602013b012f012b022202090a]⟩,⟨2,0x232b97bff5a79b0,0x120100111100,[.raw 2 0x37df55f 14 0x13b0136012f022202090a012b02]⟩,⟨2,0x36eb4dd13727b3e,0x111011000211,[.raw 2 0x3575ff5 19 0x5380a2d041d02180216020e0a0b0f0f013b02]⟩,⟨2,0xf7ce7e157087bc,0x111011020011,[.raw 2 0x3575ff5 21 0x5380536052f0a22041d021a040d0a070f11013b02]⟩,⟨2,0xd5a5ed91941660,0x110012000111,[.raw 2 0x35f7fd5 25 0x12d02193b0a3923330a2e142b0525021304120211020d3715]⟩,⟨2,0x960e1cfd27d3e2,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,0x67e9dfd912327a0,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d02013b020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15335.length) := [(0x1048dd7d99886100,7,24),(0x18bcaac1ffe6f1f4,11,18),(0x585257e13e78e5c,11,19),(0x16bea90c44b09c,13,18),(0x7625ab816ac42e8,13,29),(0x22dc86e8c5fae3ba,13,43),(0x30a074bf35f00b4c,13,57),(0xf893523c5f72338,16,55),(0x563ee28cfce4aba,17,43),(0x6290df38683b5998,18,35),(0xa66bfc3726e6e12,18,47),(0xa93efca9de9c564,18,49),(0x1d26347dc15fce48,20,34),(0x853f140c07d80fe,20,49),(0x3cc6d6545b4582e,22,59),(0xae09e8ced8344ac,23,34),(0x6e5cdff76ed64a0,23,55),(0x674ff6f18b6f6b4,24,25),(0x48484b631af6ceb8,24,34),(0x16a1c92011f62a04,24,36),(0x7054d1380359110,24,47),(0x2b99c2e448ec7f0c,24,49),(0x8f5c9c14a5c3ad6,24,55),(0x1b4463a2a65e8696,24,57),(0x796823547e71de8,25,29),(0x16c593048eb51268,25,34),(0x72ded5bbb5eea00,25,46),(0x100010a17d71d70e,25,54),(0x24ddbde7aba83e2,25,55),(0x779cda4475b84e0,25,57),(0x2baf840d783c29b0,26,34),(0x5130416f1321de60,26,36),(0x1081ba6443c67b92,26,46),(0x49c19c145543b00,26,57),(0x8c6859b1e3fe504,27,36),(0x1a6180c0e3eba0,27,40),(0x55bf9860e2c7ede,27,56),(0x45559f633c9c0cc,29,29),(0x55eba3c08bb9f6c8,29,36),(0x69fee779f94110,29,40),(0x4f937554d48dcb2,29,43),(0x1d173e57bf6cf154,29,49),(0x20d569e06805f822,29,57),(0x252bbd541a2eecb8,30,34),(0x6ae33b162390e44,30,55),(0x28b32272ad440c,31,31),(0x22ac3e0b01594f20,31,36),(0x206cf7c126cf154,31,47),(0x554911a6be1d56e,31,55),(0xf195302ef2ad0d8,33,34),(0x6e42896527b1410,33,36),(0x40f9ff651d46cb6,34,38),(0x3e44930b909eed6,34,39),(0x2a8bd492082fa7e,34,41),(0x40f479d9df4e0a76,35,46),(0x95a61e559af7b7f6,36,47),(0x77094e17e6c05162,36,54),(0x4e929ff0ee173b98,36,56),(0x7055c9c81395f9,38,43),(0xcfa6bdde1bb7cc,39,52),(0x18a8a5f565694,40,52),(0x390a7a897dac656,40,55),(0x380396a2cc0e8a76,43,56),(0x27098524b841a59a,46,46),(0x1e5c93ba73f8b4c0,46,57),(0x3cf31f5eb67b13f8,46,58),(0x193a00e9c96ede4c,46,59),(0x86ef939b1101241,49,54),(0x1fda70c45ccb05bc,49,55),(0x3033c1a3df35e370,51,57),(0x19e7351932faf894,52,52),(0x2f5079325fc98ff3,52,56),(0x64aff8041dcad969,57,57),(0x2d8869f54020a387,57,59),(0x1e20381a1fdf52a,58,58),(0x284f7de019c70e6d,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 85
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t15335 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15335

namespace W113Vega13.C00.N15336
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15336
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15336.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xb5bd0a4a09ab2d70,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0xf36c08426d7a29de,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13a02013b02]⟩,⟨2,0x173e8c13353ca5304,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013902]⟩,⟨2,0x5bf9c727fd0aeb60,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0x3030a88e5a816d4e,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0x7a78eae7877aaa78,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013602]⟩,⟨2,0x50fbfd82b462792c,0x211011000011,[.raw 2 0x3d75ff5 6 0x13b02013a02]⟩,⟨2,0xce9e94a4b1852654,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0x2788dfbd7ccb0d6c,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15336.length) := [(0xe5d13f5fd3a2d0936,0,47),(0x2fa72c59495574c84,0,53),(0x290f4f19bd90c0eec,0,59),(0x1ea8a7b91037af1c,13,18),(0x40aa845af8d9244,14,14),(0x149015c1d9061ba0,14,31),(0x110b59976db0ee0cc,14,58),(0xb55eb7171707f31a,14,59),(0xfa91dcc0e4895c42,16,55),(0x7abeab875cc54978,16,58),(0x5a6488adbc241a54,18,25),(0xdd8e239723044aa0,18,29),(0x66dc9c853d79fe38c,18,35),(0x4b9a9e2624547274,18,46),(0x90858982e965a430,18,47),(0x32d43d187b1116e2a,18,55),(0x3a926cf5c8bc3e4ea,18,58),(0x28ee1500511c058,19,24),(0x5c8bde3c25e4e3a0,19,29),(0x42fc0adae1c5aec88,20,34),(0x66d1b3ca0e79065c,20,52),(0x6f00031b80e75b0e,22,52),(0x3a6ab3631c79748fa,23,34),(0x54df1d69405bfc4c,24,25),(0xbbde78cfd012847e,24,34),(0x7bdcd15dd49dad530,24,36),(0x17f3b30204dc32be4,24,49),(0x1384020436e8458f0,24,52),(0x56c5844a84ff37586,24,57),(0x5696c26f2f6f22c78,24,59),(0xaf3c6da44886d58,25,29),(0x1abbd2b9cab6b2e92,25,34),(0x2ee5c60075d94a7ca,25,43),(0xa87d8fcda590a44c,25,46),(0x45e080cec00c41b8,25,57),(0x92fd70af411e570c,26,34),(0x6d9efa12a15f4b9f0,26,36),(0x2b4b0761506d392f0,27,59),(0x4c518e0ad260efde4,29,36),(0x3ea60075ecf975c2e,29,49),(0x2bdd46c9eef37319e,29,57),(0x12b8fc5a41846c272,29,59),(0xf49647dfac30fcf0,30,34),(0x1c46a9f3b321cb62c,31,34),(0x14e89c7a1ab980218,31,47),(0x9cbeee2e0f347786,31,55),(0x31ac33b1fcb7f0ab0,32,36),(0x4263d8fd53af6c55,34,42),(0x8857c714493df8ec,34,51),(0x31d62fcf5839fff94,34,56),(0x11b19f2ca99ea65a73,34,57),(0x7898caeb09b83d6d8,35,36),(0x25b9b851791ab39b2,35,57),(0x420955090240c40c2,36,44),(0x1031d1571da42400a0,36,47),(0x7fd5c93e818d0084,36,53),(0xec3d5ccff5c7d83ec,36,55),(0x11a8257c08d776f698,36,58),(0x452352219720adc1,39,52),(0x68ae050b60c97b51,40,55),(0x3cab8be517e1ee7f,40,58),(0xbd1934b744eb154,42,52),(0x4a7f14842d53d619,42,55),(0x3c9fd0070dc6b223,42,58),(0x14aa4c14cc0e731be,43,52),(0x4b5845ccd30772714,43,55),(0xd6a28a5c443db7ac,43,57),(0xe526700ab42b7533,43,58),(0x4d7417edeeaf47da5,45,59),(0xd9c6999b879a8942,46,50),(0xe356c743100959d13,46,57),(0x118d8e4f2328f3ea9,47,50),(0x4430cafe82e2d2e17,49,55),(0x68c946decf01c283,50,59),(0x1597c7d4ac12d257f,51,57),(0xa7cd12fa73ec0211,52,56),(0x2e200bc82399d87d7,53,59),(0x1c43a63ee77735d6a,55,55),(0x4c69f5cfa8c9e88da,57,57),(0x3ea11cb86e2f16074,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x6f69cadc386fd7dc,![1,4,-1,2,3,-2,-2,1,0,0,-2,2,-2]),(0x711e09245981e0,![28,4,12,30,13,-12,-12,-31,-23,-33,37,-3,40])]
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
theorem conclusion : AffineWireTree.Solves t15336 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15336

namespace W113Vega13.C00.N15340
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15340
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15340.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x64c1cfc93c8ba54ea5f2a,0x1120100111100,[.raw 2 0x17df55f 27 0x53d0a3c0a34192e0a2332220420021d021a0618060e1e17013a02]⟩,⟨2,0x4acd69f6bc5320f8bf4a4,0x100120111100,[.raw 2 0x37df55f 23 0xf3d053a0a310a2c0a240a220818020d0a0b1413012b02]⟩,⟨2,0x76e95f354ba29cd72626c,0x110102000110,[.raw 2 0x35dffd7 36 0x134025f3d693c02ca386e3701e12e0f2d1228021f018c1a01ae1902162e122a0e068c1b]⟩,⟨2,0xc51700a323ef51d015260,0x111021000011,[.raw 2 0x357dff5 23 0x13a020b04053d053c052f052e14240a23021908181411]⟩,⟨2,0xe3495fe5763a067ca03c,0x11021000011,[.raw 2 0x3d7dff5 25 0x13a02053d053b0531052f0a2402190618020f0a0c140b1415]⟩,⟨2,0x26608f3da95c7be687242,0x21011000011,[.raw 2 0x3f75ff5 27 0x13a02053d0a3c0a34192e0a2332220420021d021a0618060e1e17]⟩,⟨2,0x2d62a2c4eaaa520f7b4e2,0x100102111100,[.raw 2 0x37df55f 31 0xa3d0a3c05390a382d31052f282c06210820061f061a02180c11731b012b02]⟩,⟨2,0x24ce1ee014492ab7bf4b0,0x110010002111,[.raw 2 0x35f7fd5 8 0x13d020133020c04]⟩,⟨2,0xb6f570406edb44ebe9638,0x1110010002111,[.raw 2 0x15f7fd5 8 0x13d020c04013302]⟩,⟨2,0x862ccbc37e874542da82a,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013902]⟩,⟨2,0x1cca6a7aa29376e9c21b6,0x1000120111100,[.raw 2 0x1fdf55f 23 0x53d053c052f052e14240a23021908181411013a020b04]⟩,⟨2,0x344f68894cf24a9353a10,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0xc540a76aa245070e9316,0x1110012000111,[.raw 2 0x15f7fd5 21 0x53d053c052f052e14240a230219080e1411013302]⟩,⟨2,0x523e82e9475aa9631a616,0x110101010021,[.raw 2 0x35dddfd 21 0x53d053c052f052e14240a23081d02191411013902]⟩,⟨2,0x18f748be92ac4c81aaf5e,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013602]⟩,⟨2,0x80e3af1a2b2898a3fc04,0x1120101011000,[.raw 2 0x17ddd7f 10 0x12e02013a0222020206]⟩,⟨2,0x2c0f3bed0ae2efbd7e62c,0x1001010101120,[.raw 2 0x1f7775f 21 0x13902053d053c052f052e14240a23081d02191411]⟩,⟨2,0x5ef33df56b64625f8cae8,0x101102111000,[.raw 2 0x375f57f 12 0x133020b04013c012f012b06]⟩,⟨2,0x3235fbd5657ff93affa8,0x1011010200111,[.raw 2 0x1d77fd5 23 0x53c053a05341422021802160215020e020d0f13013102]⟩,⟨2,0x3bcd16a3f92648eecf66a,0x1001012111001,[.raw 2 0x1f7757d 36 0x5f3d693c02ca386e3701e12e0f2d1228021f018c1a01ae1902162e122a0e068c1b013402]⟩,⟨2,0x1a7e3b4c56bd25cd9b88,0x1110102011000,[.raw 2 0x15dfd7f 33 0x12e02373d3c3c019b3a3c392d38642c012a1422081a021904181613060e018c1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15340.length) := [(0xb5441e6aeeb7f99b1a2c,13,16),(0x10618e43ff676abc1a1324,13,19),(0x7f315624e6f9d40bc7b50,13,25),(0x4631a6cd3feed73ed44ec,13,36),(0x5421bc2576cfa50bb488,13,41),(0x2268fa23f7403dad3f3ce0,13,61),(0x192c482d9aa00f9fe1f66e,14,52),(0xdd2385814e0e8ce27afde,14,58),(0x16c2da3b3166c1e7c88ac2,15,60),(0x832e86f6ebfac61ee1028,16,26),(0xad702de496626df1446b4,16,60),(0x3ac22e8102c4f025fcf4c,17,18),(0x54efb39c42ef5c086e340,17,46),(0x362b41ce03c73472fd1708,18,35),(0x4ae5d8c8b4ecea349e2b8,19,29),(0x80e17f8dfb18fc83244b0,19,46),(0xb0fd564cc238791cf3340,20,24),(0x189961f6d6eef3b3824c82,20,47),(0x2893b75e68eda0088d3e4,22,25),(0x19725ada559c2cf4edb92,22,49),(0x8a1e092f68c3ae473554,23,34),(0x109cdbdeb5ec2c13be0750,23,46),(0x451b074e84bae166adcc2,23,55),(0x47332722b9b14311c24ec,24,24),(0x2e1e338b6090488c7ab6,24,39),(0x1817a6cd5f9b4d6fdf9ec,24,41),(0x419571448d6ef324c160,24,42),(0x13df2274440ed7fc95bd56,24,51),(0x41fbefcae9359f250b05a,25,43),(0x2e0321dd43dfec750db1e,25,55),(0x22b23e4a15b73bb7c60558,26,34),(0x2b0d3f71b986bf731c97e,26,49),(0x4b18c768a93e08e4f8fbc,27,52),(0x4c14512db05a8d5929eb6,28,49),(0xf3d084c0c6c4ea438300,29,42),(0x1327094baf57972417e2c8,29,44),(0x10f99bba966da2878687ae,29,47),(0x2fa4918e07b9bcd4f3ebca,29,49),(0x4e62bbbefeecf21023d880,30,34),(0x3739e175fd55af081901e,30,46),(0x147fd2a72aa78bf449164,31,46),(0x478ed2b056face681c502,31,47),(0xbd1815c09813bf42f8760,31,61),(0x15b5de31aa9ea147458348,32,36),(0xa3efe3855f2a751105944,32,49),(0x3f074d7e06ca0a16f2eb0,32,60),(0x964e8e69a09ee0c52f8ec,33,46),(0x15f9ee80a9442f35013a08,33,52),(0x290bef184bee3d3278709a,33,61),(0x1922fcfa8fd233174676e,34,38),(0x1e23a0d64ce5984784f10,34,39),(0xdffb916dd235f3e9b016,34,40),(0xca18d7440609bdea914e,34,41),(0x5b9ecbf9136a65e946ec4,35,39),(0x21b45b0268a55120bfb28,36,38),(0x45560aeb099afedfd5c9b,38,49),(0x29c9324387817f2eff2e8,38,52),(0x13075db34320fa032c655,38,58),(0x13713ea7b8d65fc88dc26,39,46),(0x58bc9eef4bb3019452b1,39,55),(0x1df8e7b6cfa23d8cda7aa,40,55),(0x52c1d2c0f12f99a19ed5f,40,58),(0x16aa789acba10f3abd927,40,61),(0x2a19fb7c67fa73488e23b,41,55),(0x5a8a6105b29919b3b1aa8,41,60),(0x2f8fba146c3a0d4986f4e,41,61),(0x57b3669003d3ee0e1f0b,42,47),(0x2da3c3ddb5c2d93f47e9c,42,52),(0x4213b6944c176f5b05239,42,58),(0xf29700b60d1913547f9d,58,58),(0x28f78a9bb0d41191d0c36b,59,59)]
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
theorem conclusion : AffineWireTree.Solves t15340 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15340

namespace W113Vega13.C00.N15342
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15342
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15342.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x40758,0x1120100111100,[.raw 2 0x17df55f 10 0x12e0222020206013a02]⟩,⟨2,0x37c7b,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013902]⟩,⟨2,12847,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013602]⟩,⟨2,68008,0x1001102111000,[.raw 2 0x1f5f57f 21 0x3c3d23391e371e331e2e01270a1a0c127811012d02]⟩,⟨2,67263,0x20101011001,[.raw 2 0x3fddd7d 28 0x13702053d233914340f2f0a2e0126019622041d0218120e080d4617]⟩,⟨2,63691,0x10010201111,[.raw 2 0x3df7f55 14 0x1390137012d022208013d020b04]⟩,⟨2,32729,0x110010201111,[.raw 2 0x35f7f55 10 0x12d0222020306013d02]⟩,⟨2,87167,0x11012000011,[.raw 2 0x3d77ff5 28 0x13a023c3c233b19313c2f232e01270420041f121920110410018c17]⟩,⟨2,62370,0x110012000111,[.raw 2 0x35f7fd5 21 0x12d023c3d23391e371e331e2e01270a1a0c127811]⟩,⟨2,0x1a951,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,4545,0x110210001111,[.raw 2 0x35f7f55 10 0x13e013b013a06013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15342.length) := [(4628,0,0),(9819,0,1),(9920,0,2),(10156,0,3),(9704,0,4),(10303,0,5),(10324,0,6),(9462,0,7),(10001,0,8),(10188,0,9),(9518,0,10),(9864,0,11),(9592,0,12),(5286,1,1),(10177,1,2),(9571,1,3),(9721,1,4),(9647,1,5),(9662,1,6),(9639,1,7),(10188,1,8),(9709,1,9),(10417,1,10),(9275,1,11),(10047,1,12),(5006,2,2),(9620,2,3),(9612,2,4),(9812,2,5),(9805,2,6),(9624,2,7),(10009,2,8),(9748,2,9),(10584,2,10),(9514,2,11),(10382,2,12),(5027,3,3),(10216,3,4),(10048,3,5),(10007,3,6),(10138,3,7),(9563,3,8),(9904,3,9),(9828,3,10),(10480,3,11),(10196,3,12),(5174,4,4),(10193,4,5),(10192,4,6),(9896,4,7),(9649,4,8),(10018,4,9),(9382,4,10),(10440,4,11),(9920,4,12),(4935,5,5),(9833,5,6),(10404,5,7),(9763,5,8),(9901,5,9),(9708,5,10),(10322,5,11),(9867,5,12),(4910,6,6),(10409,6,7),(9732,6,8),(9940,6,9),(9705,6,10),(10325,6,11),(9828,6,12),(4665,7,7),(9673,7,8),(9972,7,9),(9816,7,10),(10238,7,11),(10288,7,12),(4979,8,8),(9705,8,9),(10681,8,10),(9531,8,11),(10439,8,12),(4894,9,9),(10146,9,10),(10206,9,11),(10244,9,12),(0x121de9,9,62),(4904,10,10),(8928,10,11),(8994,10,12),(5442,11,11),(9560,11,12),(0xa9a04,11,24),(0x20a7ec,11,29),(0x4f9dbf,11,47),(0x33164e,11,55),(0x2e839b,11,60),(4343,12,12),(0x1469bd,12,46),(0x13083c,12,47),(0x298624,12,60),(0x30392,13,60),(0x33930,14,47),(95398,14,55),(0xaa5ef,14,62),(0x2d1e1,16,60),(0x43f12,18,29),(0x8d0c3,18,47),(0x2758f,18,60),(0x1a13b,19,60),(0x142bd2,24,36),(0xa8887,24,49),(0x65216,24,52),(0xbe819,24,57),(0x5bc0e,25,60),(0x95f76,26,36),(75098,26,57),(0x756a6,26,62),(0x13dfde,29,36),(0x94003,29,49),(0x33ab0,29,57),(0x19f1e,29,62),(0x798b7,30,34),(0x645db8,34,36),(36316,34,39),(0xfb8b0,34,46),(0x1a522a,34,48),(0x51a7e,34,49),(0xdde48,34,51),(49482,34,52),(0x771a3,34,55),(0xd08e3,34,56),(0x3464d9,34,57),(0x1a41bc,34,60),(0x22e3f1,34,62),(85319,35,52),(0x27f833,35,59),(0x46a1b,35,60),(0x5d333a,36,47),(0x4ef2fe,36,55),(0x112a74,43,47),(0x7ddec,46,46),(0x129531,46,49),(0x29c66,46,52),(0x51a7f,46,56),(0x25608b,46,57),(0xa731b,46,59),(0x18888a,46,60),(0x10072e,47,50),(0x6c0fa,47,57),(0x76924,47,59),(0x96974,47,62),(0x70a50,49,49),(0x352d6,49,52),(0x76489,49,57),(0x104dd4,52,52),(0x10a5a4,52,55),(0xc5a7b,52,56),(0xd3a24,52,57),(0x1bf3c,54,54),(0x103224,54,55),(0x88895,55,56),(0x17b799,55,58),(0x95a96,55,62),(17095,56,62),(0x12752d,59,60),(0xac811,60,61),(0x6374a,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(910,![14,-40,6,4,-34,7,7,4,7,8,16,-1,-8]),(601,![36,2,7,-5,11,-23,-23,40,3,-5,0,3,-13]),(61,![16,-3,-13,-10,3,-2,-2,-5,-17,-13,30,11,40]),(330,![5,-26,-19,18,21,14,14,12,-20,6,-28,40,-1])]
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
theorem conclusion : AffineWireTree.Solves t15342 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15342

namespace W113Vega13.C00.N15343
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15343
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15343.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3f8d3f5a67608,0x20101011001,[.raw 2 0x3fddd7d 28 0x13702053d233914340f2f0a2e0126019622041d0218120e080d4617]⟩,⟨2,0x849a028c62cb0,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013902]⟩,⟨2,0x774e4e48a43f8,0x110102000110,[.raw 2 0x35dffd7 10 0x13402013e0207020306]⟩,⟨2,0x867557bc89840,0x1120100111100,[.raw 2 0x17df55f 10 0x12e0222020206013a02]⟩,⟨2,0x4b43e1e513000,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013602]⟩,⟨2,0xcff10ee9bca10,0x11012000011,[.raw 2 0x3d77ff5 28 0x13a023c3c233b19313c2f232e01270420041f121920110410018c17]⟩,⟨2,0x79c45039898b8,0x1001102111000,[.raw 2 0x1f5f57f 21 0x3c3d23391e371e331e2e01270a1a0c127811012d02]⟩,⟨2,0x9ea6ee389780,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0xc2d4290afde8,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013d02]⟩,⟨2,0x663459f3fa20,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,0xf369bde22ada,0x10010201111,[.raw 2 0x3df7f55 14 0x1390137012d022208013d020b04]⟩,⟨2,0x220f3dfff44e,0x110010201111,[.raw 2 0x35f7f55 10 0x12d0222020306013d02]⟩,⟨2,0xfcd960693ae8,0x110110201110,[.raw 2 0x35d7f57 21 0x5390531052f1422041f021d0214020f0f11013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15343.length) := [(0x165ee4284d93430,9,36),(0x198f4b883ba6b0,11,24),(0x3f9686c576da14,11,29),(0x2f5c43ffcde5a0,11,33),(0x3eb90a70aade40,11,53),(0x1024e8b0571c50,11,54),(0x5306793efdaf50,12,47),(0xb2a57b3e9c330,13,57),(0x2191fdd6f20904,14,34),(0xccbd1bd799304,14,52),(0x22c93e008ef60,16,46),(0x4ee349b1c2c4,17,34),(0xafc090b350400,18,24),(0x6269cad1375c4,18,34),(0x16fc4fd1ac0718,18,47),(0x2d4962ad6227c2,18,62),(0x6692ae43f36c,19,24),(0x10602c91faf8d8,19,46),(0x1f86899479254,24,29),(0x14f55c03ebc698,24,34),(0x42da7e6e35b664,24,36),(0xfa37ecee730d8,24,49),(0xaf741346bd4c,24,52),(0x1c27702c1728c2,24,57),(0xdeea8e63a1480,24,58),(0x88c273002d2e4,25,29),(0x1d4601664bd316,25,34),(0x564d228a0be3c,26,29),(0x21c6f8e56b7558,26,36),(0x207030ac29e10,26,46),(0x1b52fbfd461bdc,26,57),(0x34a6a6b1bcc4,26,59),(0x24d74eb88c4c24,26,60),(0xe16be7417f6f4,29,36),(0x190a12ceb94c50,29,47),(0x197c226c5bf6d4,29,49),(0x57f71f86d7b64,29,57),(0xd8c9e25b22c5a,29,59),(0xc9950de6e62fb4,34,36),(0xb87e2cc08d8af,34,39),(0x1efc7e7fd69f9d,34,46),(0x90637c162164f3,34,49),(0x7fc4951cbbc25e,34,57),(0x253f532085be6b,34,59),(0x150e95597a72e3e,34,60),(0x33a4ec2febc230,35,46),(0xf0bc76213972b4,36,47),(0x5f8b0829c52ac6,36,54),(0xfa82ba66c830c2,36,55),(0x3f5a9cb79ac5fc,36,62),(0x10e45e686e3d2,40,52),(0x1a8f938cf63cd,40,54),(0x1679b25f06acb,40,55),(0x11709b991cbb80,43,47),(0x41e6ae386fa4,44,46),(0x3eea8222ec50f4,46,46),(0x26b7f5b2a1f99c,46,49),(0x2835522bf7aeec,46,52),(0xafbb3ccbb2f5ca,46,57),(0x220565b2b9db3,46,59),(0x9704a06d771407,46,60),(0x1da44a42cd1259,46,62),(0x30d376af30b9a,47,57),(0xe1df175197980,47,59),(0x285bb54f265b8c,47,60),(0x2a2dbbf4cbc2,49,53),(0x2596a24bf2ce1c,49,57),(0xd037b4b14d0da,49,59),(0x47f7f5e2b84c88,52,52),(0x3abeb9fbc67efc,52,56),(0x85f9f7cede4aea,52,60),(0x289dd7750ba938,54,54),(0x1278160756fdb8,55,62),(0x4d1e6b9dc19cf,57,62),(0xc20617f40c8ad,59,59),(0xfbc7f4d434a43,60,60),(0x48a5fc33b5f7ac,60,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xbb1998f0a10,![36,-13,-27,-12,3,-11,-11,38,-10,-21,40,0,-9])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 78
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t15343 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15343

namespace W113Vega13.C00.N15345
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15345
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15345.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x4c631,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013902]⟩,⟨2,80376,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0x44cf1,0x1120100111100,[.raw 2 0x17df55f 10 0x12e0222020206013a02]⟩,⟨2,36651,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013602]⟩,⟨2,48644,0x11012000011,[.raw 2 0x3d77ff5 27 0x13a02233b19390a380a34282e192c0220041f0819021504114117]⟩,⟨2,0x2525c,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,55657,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,31795,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12d0222020c06013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15345.length) := [(4388,0,0),(11060,0,1),(9873,0,2),(10208,0,3),(10733,0,4),(10319,0,5),(10355,0,6),(9739,0,7),(10497,0,8),(10317,0,9),(9181,0,10),(9865,0,11),(10884,0,12),(0x27af1,0,29),(4929,1,1),(10578,1,2),(10149,1,3),(9753,1,4),(9969,1,5),(9973,1,6),(10656,1,7),(9888,1,8),(10251,1,9),(10508,1,10),(10608,1,11),(9653,1,12),(5183,2,2),(10225,2,3),(10239,2,4),(10135,2,5),(10103,2,6),(10298,2,7),(10194,2,8),(10405,2,9),(9606,2,10),(10358,2,11),(10227,2,12),(0x120e0f,2,36),(0x2b48a0,2,60),(5086,3,3),(10152,3,4),(10159,3,5),(10140,3,6),(10215,3,7),(10143,3,8),(10187,3,9),(10154,3,10),(10198,3,11),(10154,3,12),(4981,4,4),(10118,4,5),(10133,4,6),(10305,4,7),(10036,4,8),(10058,4,9),(10604,4,10),(10234,4,11),(9922,4,12),(0x33ae44,4,59),(5101,5,5),(10167,5,6),(10142,5,7),(10155,5,8),(10079,5,9),(10399,5,10),(10114,5,11),(10138,5,12),(5100,6,6),(10136,6,7),(10149,6,8),(10059,6,9),(10431,6,10),(10109,6,11),(10101,6,12),(5114,7,7),(10247,7,8),(10416,7,9),(9550,7,10),(10300,7,11),(10291,7,12),(5036,8,8),(10096,8,9),(10502,8,10),(10163,8,11),(10037,8,12),(5163,9,9),(9985,9,10),(10383,9,11),(10011,9,12),(0x343bd,9,49),(4986,10,10),(9645,10,11),(10784,10,12),(5159,11,11),(10228,11,12),(0x1a822a,11,34),(0xe7035,11,44),(0x3757c1,11,47),(0x331947,11,55),(4933,12,12),(0x1ccaa7,12,44),(0xdbef1,12,46),(0x5043a,12,49),(0x47527,12,52),(0x591f92,12,59),(36786,13,59),(0x26821,14,47),(0x1d4b6,14,52),(0xa403a,14,61),(0x99b65,17,34),(0x2ccb7,17,52),(51867,18,26),(95662,18,29),(0x148b11,18,34),(0x25094,18,44),(0x38bbf,18,46),(0x4ca53,18,47),(0x18ad7,18,49),(0x3d772,18,52),(0xdbd5a,18,55),(0x86c99,19,34),(42729,19,46),(0x3f18d,19,59),(78279,22,52),(0x30abc,24,34),(0x1658d2,24,36),(0x9dd17,24,49),(0x2eb10,24,52),(60066,24,55),(0x8d592,24,57),(38064,24,61),(47158,25,46),(0x89451,26,36),(90693,26,60),(0x3181b,26,61),(0x18f14f,29,36),(0x4e86b,29,49),(68823,29,56),(0x2edd1,29,57),(0xab95a,29,59),(0x12b1b8,29,60),(0x1ca70,29,61),(113,30,59),(0x323f7,33,59),(0x526431,34,36),(41519,34,39),(0x1d9eb4,34,44),(0x74120,34,49),(0xdb0bb,34,52),(0x5d9640,34,57),(0x1805dd,34,59),(0x523eef,34,61),(0x106ec3,35,36),(0x1d52aa,35,59),(0x728b0e,36,47),(0x6e18c6,36,55),(16586,44,46),(0x38857,44,59),(0x4768d,46,52),(0x37f154,46,57),(0xb5360,46,59),(0x6e04e,47,59),(0x8e27e,47,61),(0xc7845,49,55),(0xdbc4d,52,52),(0xd524d,52,55),(0x12cd34,52,56),(0x9ce74,54,55),(0xf66b1,55,60),(0x2d81f,56,61),(0x86fdd,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2854,![40,-24,9,-1,-16,-5,-5,13,-10,-4,27,10,-20]),(74430,![0,3,3,0,-1,-1,-1,3,-1,2,-4,3,-1]),(889,![4,25,33,3,-8,-12,-12,30,-9,24,-40,30,-14])]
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
theorem conclusion : AffineWireTree.Solves t15345 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15345

namespace W113Vega13.C00.N15347
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15347
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15347.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x49cb2cc547ba8fad58ac,0x110201000011,[.raw 2 0x35fdff5 22 0x13e02012a01290128012701261421141a461801af11]⟩,⟨2,0x2436b171e4e9117d31d0,0x110101000021,[.raw 2 0x35ddffd 23 0x13e020a3c05390a340a2e0a2202200c1a021904181913]⟩,⟨2,0x11a6f3e1b720b0512834,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013902]⟩,⟨2,0x2307f5436c6d3570d236,0x110101010021,[.raw 2 0x35dddfd 25 0xa3e0537052f052e052c0a240a22041d041a020d1415013902]⟩,⟨2,0x13c62f0820d06ea8ac8a,0x11012000011,[.raw 2 0x3d77ff5 27 0x13a02233b19390a380a34282e192c0220041f0819021504114117]⟩,⟨2,0xbcb2e7fa6fdebcccd8c,0x1011012000011,[.raw 2 0x1d77ff5 29 0x12b020a3b05390a381931052f142c06210420021f021a021804114119]⟩,⟨2,0x244970905a043b36d028,0x110102000011,[.raw 2 0x35dfff5 19 0x13e020538052e0220021a02190218020e0a0f]⟩,⟨2,0x23513d1f0ffaf773a014,0x110101210000,[.raw 2 0x35dddff 16 0x13a012e012c022208013b013a013906]⟩,⟨2,0xad6caf56806b75f9002,0x102111100,[.raw 2 0x3fdf55f 14 0x1390137012c06013c013b012b06]⟩,⟨2,0x2111a3a1fa8ddc8163c,0x1000102111100,[.raw 2 0x1fdf55f 16 0x1390137012c020c08013c013b013a06]⟩,⟨2,0x7741060b67ab4f5462e,0x1120100111100,[.raw 2 0x17df55f 10 0x12e0222020206013a02]⟩,⟨2,0x17b30fa47656d355e32,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0x7be9e4ccebf9ca32574,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,0x178373339cae6fe61c1a,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013e02]⟩,⟨2,0x889a1e4398f9eb4d1c2,0x101101210001,[.raw 2 0x375ddfd 33 0xa3e0a3d053b053a05380531052d0a22041d06180f1501390137012f0222020c0a]⟩,⟨2,0xb02d62dc956b23b1e4,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0x583a8edfdff8f0b4936,0x1001010101120,[.raw 2 0x1f7775f 25 0x139020a3e0537052f052e052c0a240a22041d041a020d1415]⟩,⟨2,0x1d4a49de552dc2a6193e,0x100101211000,[.raw 2 0x37ddd7f 27 0x13102053d053a05350a34052b1e22021a021802160215020e1417]⟩,⟨2,0x8d2f1c68ff21fb6d034,0x1001012100110,[.raw 2 0x1f777d7 25 0x53e053d0a3905380a34052f0419041802150a0c1415013602]⟩,⟨2,0x13a61eeac72d998d56c,0x1101102110000,[.raw 2 0x175f5ff 43 0x2de3e05bc3d01e13c02f7343233323102932e0129042702de22321902de183c1307841b01390137012d06]⟩,⟨2,0x4c3e2b99f6d6ff8238a,0x1110100211000,[.raw 2 0x15dfd7f 27 0x12e0222040a3e053a0a380532052c0a22041a02190218020e0f15]⟩,⟨2,0x9c38c85fd9b415bbefe,0x1021010111001,[.raw 2 0x1f7757d 16 0x13d013c01390137013502220c013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15347.length) := [(0x19ade375e5a02635ea18,13,13),(0x56d5d77991233f8e3c0a,13,59),(0x4c0b0f758fd5d8998f30,13,60),(0x27053cd67ea45eb9fd2,14,40),(0x809e2456e1bf755e0a,14,41),(0x1fba78d4a2cb1d34120,14,42),(0x5ee9d5d3ee10ae02ad6,15,54),(0x17d36da01d232fd8b1b2,15,59),(0x987c5733edadff04714,16,22),(0x262956fb6b4ad3660a0,17,46),(0x5bcc5a8685a51050c46,17,49),(0x920ba5babe630beb69f2,19,61),(0xef1462a412f03ef4050,22,22),(0x50241f26f87b551d06cc,22,35),(0x3abd2d40995ba248b96,22,47),(0x3dd531fb303a15e2a9d6,23,46),(0x3f0269d974000fb58a58,23,60),(0x1a7e39d1efe1d956d004,24,38),(0x4b600cd13797cce423a,24,39),(0x31f52af14a80ac3dd60,24,40),(0x1775802957ab662f4ac,24,42),(0x4d3b5e42d9e6286ace14,24,60),(0x18c175d7547a269f2c4,25,52),(0x3f8f8ba0e582a74fc1c,26,34),(0x1559d6aa01777cc3cf8c,26,35),(0x11ec0403cb0ff61ba40a,26,47),(0x99d5da197ef7adfd8a4,26,59),(0x25152fe76bd1277b2be4,26,60),(0x7d60df73b806b4ce884a,26,61),(0x31017e025542cd8a6458,27,47),(0x3e7f7ee61b4cbd09d7a4,27,60),(0x9a157f6d3f7e318597f2,29,49),(0xa49800c1b209f277b106,29,62),(0x76bf045152225694254,30,61),(0x32014afcc1d253572468,31,34),(0x5c7ea9123a87b5479560,31,61),(0x5b212110e5aff7393f42,32,49),(0x4a7863a859dbcbee0,32,55),(0x19054d049b6ec7685114,32,59),(0x52f7b2152a0ea01f017c,33,35),(0x6480a415ffa3e504987c,33,46),(0xb6ed87ae618ff0285d86,33,47),(0x31feac16956844d8da1c,33,49),(0xa05d9519057b163f03d4,33,54),(0x36ff8534b7601f6d0a2,33,59),(0xced9d49880cdec3e0d4,33,61),(0x2b46f43b9b0a40832ff2,34,39),(0x1b6c7287d0df2168f026,34,40),(0xe2468d3e24d139878d8,34,42),(0x148455c976f6df69627,38,46),(0x1cf8dfd875da2bebf6d,38,47),(0x3e025599cadb5e95cf7,38,55),(0x1b84c63d98f30e59df88,38,61),(0x29d828f311586c51bbfe,38,62),(0x1191fa4d3915f8f56bb2,39,46),(0x180aeeccf28f8987b125,39,47),(0x1b2f478bbd7f5bb3320,39,55),(0x2c8fc2d448f787bdcb6,39,60),(0xda1973a7dbbef193771,40,47),(0x2422f8a77cc0f59f3d4,40,54),(0xc07a1fb52da5605e37e,40,55),(0x7e77a1c978226487acc,40,60),(0x2419d35d55f6a25f809,40,61),(0x31b026c2a6a2664ddf0,41,47),(0x1d288a8ff39943cbb35,41,54),(0x39b0b13b4befeaecb33,41,55),(0x31f2bb050b95acc6f84,41,61),(0x8e58ec142c22fde4039,42,47),(0xd1c2382df786da9a085,42,52),(0x173d3eb6a401545c926e,42,55)]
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
theorem conclusion : AffineWireTree.Solves t15347 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15347

namespace W113Vega13.C00.N15348
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15348
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15348.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x53a4fecceb2a42ec,0x110101000210,[.raw 2 0x35ddff7 10 0x13402013e013b013a06]⟩,⟨2,0x629733c02fcfe14,0x1100120111100,[.raw 2 0x17df55f 12 0x13e013c013b022408013a02]⟩,⟨2,0x211c3e86c1037ad0,0x1120100111100,[.raw 2 0x17df55f 27 0xf3e053d0a3b05351434142e28220220021d0416020f2317013a02]⟩,⟨2,0x1122dc4f90f2d10c,0x110102000110,[.raw 2 0x35dffd7 14 0x13402013d013a0139013501310a]⟩,⟨2,0x3c0861d389eaece8,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13e022404013c013b013a06]⟩,⟨2,0x52cb803b62087ee8,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013902]⟩,⟨2,0x5d3b35d55f7284,0x120101011001,[.raw 2 0x37ddd7d 12 0x13602013e0134012b022208]⟩,⟨2,0x1c03f52c0d93c1e0,0x1001010111200,[.raw 2 0x1f7757f 6 0x13e02013202]⟩,⟨2,0xaf46d19b236a708,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0xef7b55f79aa36b4,0x120100111100,[.raw 2 0x37df55f 12 0x13e01360134022208012b02]⟩,⟨2,0x3221bc639197f36c,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,0xfe2244121db6090,0x11021000011,[.raw 2 0x3d7dff5 12 0x13a02013e013c013b022408]⟩,⟨2,0xa992a62cbf3de28,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0x2d5f8ab731cf1f20,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0x30ce7ff7b8513790,0x111021000011,[.raw 2 0x357dff5 12 0x13c013b013a06013e022404]⟩,⟨2,0x26838fa0f89aaef8,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013602]⟩,⟨2,0x1447cc1dad93b668,0x1101101210001,[.raw 2 0x175ddfd 34 0x2de3d6435642c0b2a0428019624461d461850136e1206b91501390137012f022208]⟩,⟨2,0x13f8d0f27dc94990,0x10110201110,[.raw 2 0x3dd7f57 31 0x193a0f391e37193405310a2f0a244622021f041e061a0a180810321b013d02]⟩,⟨2,0x6c2a5f702c6efbc,0x110110200110,[.raw 2 0x35d7fd7 35 0x53c373401d22f022901dc24058022141e141d2a1b2a18141002f217013d0139013706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15348.length) := [(0x468a77d3185182e8,13,57),(0x6a5c52552f8c0d50,13,59),(0x754adf4b9c848bc8,14,14),(0x12c089b1ca8c2bf60,14,36),(0xf8eb2dcefc2cf794,14,60),(0x637c76e3096234bc,15,59),(0x579cdda85421e98,16,55),(0xb6c602a35c7435b8,17,34),(0x46892a822c19859a,17,46),(0x7093e31e00be0b6c,17,52),(0x26c60fa7ea8684c0,18,47),(0x530b5b367aaaa572,18,55),(0xc6640f0f6593dc68,18,56),(0xf508c56110273a0,18,60),(0xe45b0deda9803cb8,18,61),(0x1a79f446d262d5bc,22,49),(0x93a3b0814f86f408,23,34),(0x26acd50cd7db1018,24,24),(0x2cec9f6cf950dd58,24,49),(0x614a7db6fd3c5e0,24,57),(0x255431bcd67da2ec,25,29),(0x7b4e9ea1f3956372,25,46),(0x3fcc4bda9778633c,25,57),(0x4c7ffba5a854b45c,26,29),(0x32404de3d76806d18,26,34),(0x64e691e94573e7fc,26,36),(0x131c2efaddbc06eee,26,46),(0x11699dbb58807b398,26,57),(0x1837cd7fa3b98544,28,34),(0x10d65f0bf2f215e,28,55),(0x3c6dcdc3dba90f30,29,35),(0xc8971daf920201c4,29,47),(0x16a2174361c9c5236,29,49),(0x2432a802897dcc76,29,55),(0x38cb5e0899a48676,29,57),(0x3f4604c7121fe6d2,29,59),(0x61cfa55e3134554c,29,61),(0x3d49cb230fd40c40,30,34),(0xb54fb43f071dd6fc,31,34),(0xdaa1497df4dcf8c4,31,47),(0x7801120707201d56,31,55),(0x1a749dc3d8fa084a8,32,36),(0x5f50e633c7579c2,32,46),(0x3c55e6a0b93538b0,33,36),(0x4235db08492a063a,33,46),(0x3aeed9a37566baf8,34,38),(0x53b84313be425142,34,39),(0x105494f5243f7326,36,38),(0x2cb496331f79b2f1e,36,62),(0x1b34a90c08977e,39,46),(0x215bc66cedeef00a,39,52),(0x1226c8a616ddf499,39,55),(0x3213db49daf8b74,39,60),(0x16a953a0cf10f29d,40,55),(0x119a99d0f6ca06a,40,60),(0x18f7abe93d73313,41,55),(0x16b0ee3170997566,42,55),(0x122f524e8f8ac41b6,43,47),(0x1f5ba35168f0ce69e,45,59),(0x174773eaabdea00bd,46,46),(0xbae108b4745e477d,46,49),(0x71b2001f82eb3d2,46,51),(0x3953c4872ac14d0c,46,56),(0x2319f65f8a2c1356c,46,57),(0x1a808698ec19c9a3,49,55),(0x405cc2eef3895098,51,52),(0xf1b8339045192496,52,56),(0xa4c12f60d11aa19a,54,54),(0x8a70aea2411d3dea,55,55),(0x1d6cf01737c348fd0,56,60),(0x2d4a2075cb2646786,57,62),(0xab27479607428f76,59,59)]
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
theorem conclusion : AffineWireTree.Solves t15348 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15348

namespace W113Vega13.C00.N15353
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15353
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15353.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xcda17db2751fe5dd9adf1f0,0x110012000111,[.raw 2 0x35f7fd5 29 0x12d02143c0a3b05390a33142e0a230a22021a0419081802160e122d19]⟩,⟨2,0x9084f85d53dbd43d74b09c0,0x1100120111100,[.raw 2 0x17df55f 21 0xa3f0531052c0a2402190618020f140b1411013a02]⟩,⟨2,0xd2dc7c5862f4662ba9f2564,0x10101000120,[.raw 2 0x3dddfdf 25 0x13c020a3f053b05310a22021d021a0219021802120a0b0a15]⟩,⟨2,0xe7212c63418031acb992a76,0x1120010001111,[.raw 2 0x17f7f55 34 0x13f0205d53d07843b02f73302932e082907280fd022281d28151e1301dc1108cc17]⟩,⟨2,0xaa0f6d5cd02f64851d6411a,0x1110010001121,[.raw 2 0x15f7f5d 29 0x13f02233c233b0f331e310a2c28220a1d0c1a0419081802140e134b19]⟩,⟨2,0x12b514aade6547d0c97a1e38,0x11021000011,[.raw 2 0x3d7dff5 21 0x13a020a3f0531052c0a2402190618020f140b1411]⟩,⟨2,0x762bacf3c12a1bf6df5441e,0x10102000110,[.raw 2 0x3ddffd7 27 0x13c020a3f0a3805310a2f052c0128081a02190812040d0a0b2317]⟩,⟨2,0xf035267dd2c935b5697776c,0x111012000011,[.raw 2 0x3577ff5 14 0x13a020b04013d01390131020c08]⟩,⟨2,0xb502280511047db6f5502c0,0x120101011000,[.raw 2 0x37ddd7f 25 0x13e020f3d0f3c01295a22041a0219061812160415120e5515]⟩,⟨2,0x1a757d9983da6ead8c0fa98,0x110101012000,[.raw 2 0x35dddff 8 0x13e020139020004]⟩,⟨2,0x8033406c38fd876dddae542,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013902]⟩,⟨2,0x931f36ce49705e08c3de94a,0x110101010021,[.raw 2 0x35dddfd 27 0x143f053c0a370531052f052e0a2c142414220e1d06192817013902]⟩,⟨2,0xd635d3e8bd285615b29a138,0x20101000110,[.raw 2 0x3fddfd7 23 0x13c02053f053b0a360a23142204180212020e020d0a13]⟩,⟨2,0x32c806660318e5401f3b1ec,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0x66924b127b9f8341ab64500,0x1121110000,[.raw 2 0x3f5d5ff 36 0x643b02c53a7d3101e12c012904280196246422141d1e190196180a13640b03901b013f02]⟩,⟨2,0x701d4d863145d17dafa9a2a,0x1001010101120,[.raw 2 0x1f7775f 27 0x13902143f053c0a370531052f052e0a2c142414220e1d06192817]⟩,⟨2,0x3a27adc6566bd7093d26c72,0x20100111100,[.raw 2 0x3fdf55f 25 0x13e013d0139022208053f0a3b0a240a220412040e020d0f0f]⟩,⟨2,0x3975391a08cb16d7a11328a,0x100101211000,[.raw 2 0x37ddd7f 25 0x131020f3d0f3c01295a22041a0219061812160415120e5515]⟩,⟨2,0x4612ddca05b3eab7a316eb8,0x110101210001,[.raw 2 0x35dddfd 12 0x136012c012b022208013902]⟩,⟨2,0x63942276da4be94129b9db0,0x11010200111,[.raw 2 0x3d77fd5 32 0x143d053c053b143a0f380a2f018222041d061b081a0616060e41190131020c04]⟩,⟨2,0x26fce4ebb9eae135728bad4,0x1101012111001,[.raw 2 0x177757d 27 0xa3f0a3805310a2f052c0128081a02190812040d0a0b2317013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15353.length) := [(0xdf6fbd09ba51e863c9f9c94,0,40),(0xdfdb3974df28846aae77d6c,0,41),(0xdf1e31181100985d634e21c,13,26),(0xaceba6e8fa6d3d8addc57fc,13,29),(0xc5f1d053480b8364119c43c,13,31),(0x35e7e186dbf5b34ecf991aa,13,63),(0xa9569acfcc53128a151486,14,39),(0x2e6dd5a3c232a8ee3844b7c,14,59),(0x11880362a77f7da255f1a568,14,63),(0x8e3a32e3746ef80c703d0b8,15,24),(0x6837355c2a36c097d8d04b8,15,26),(0x281171eafd4929b27c8a9f0,16,26),(0xd17d397f264374fa73345fe,16,61),(0x1b3b45112cf0bb54bc91ad8e,16,63),(0x3a753e1241272b22fe7b714,17,18),(0x20596405679c0250a736b10,17,19),(0x676b2be5d57d96466078cfc,18,18),(0x96d53e05164fb041c721c0,18,40),(0x1b95ca56ad19a6e7404dfa1e,18,46),(0x8422914021ddee1ea621e3c,19,19),(0x129cb6cdef7fd946a48e0d2a,20,44),(0x22d3f00a347d87b5ba37173a,21,59),(0x14a9eed0e2fe0e83055dac,23,34),(0x5bc6ce95f353da114ec36d8,23,46),(0x3de0fb00aa25b3385c4f49ee,23,59),(0xb5dd6da755470222842595c,23,60),(0xde228b0aa1b8660b99fd8bc,24,24),(0x8481dde37172c9e2f46889c,24,27),(0xa2224d25622ca5370c1242c,24,29),(0x3adc38747d50680bea4cbe,24,42),(0x365b961a8876a69b6bae8c8,24,44),(0x89f318f096ebdb16e342fac,25,25),(0x65d8afd68472833c2fbe578,25,29),(0x7610c2bcd651574e4d0a31a8,26,34),(0x84d0c34ee55dc70dabb24a,26,41),(0x518cc7173ae4270e2ad01fc,27,29),(0x1aa39737d1aea765eac52542,27,59),(0x67115608aae829cadd34d82,28,49),(0x3c2227be75ded1bd0fd2bf4,29,31),(0x6a5a89f56d00af81d9dcdaf4,29,44),(0x286954dcc7555aad490d7eb6,29,47),(0x1d51874a534d5c920cbc3c94,29,49),(0x75e298d2993576d16f4b8620,30,34),(0x6ebeb6db951a80ec097a890c,31,34),(0x1c7dc0649206b7d5cf65717e,31,59),(0x410d996aef973da33f1d9918,31,61),(0x23d76e6780649c297c6e7754,31,63),(0x31e3766120b13fe296bdab6,32,49),(0x60138fd858143f04c970878,33,46),(0x199ea966f1733bc2d2e16a74,33,62),(0x7e68e464d912395dab22bf6,34,38),(0x4edad4d646239a5c18b55c0,34,40),(0x9428a63799db6be3756519c,34,42),(0xfe70835a0d23f997cf9d894,36,38),(0x8424aca9a150967891e84bee,36,61),(0x9682bce888b809df2bb6f2b,38,49),(0x168bf82bdcf5efeef208051,38,57),(0x352e167c0a9cd59fd961a8a,38,60),(0x1d2bb7f92fd66040628b44f,38,63),(0x34c07f618d82f033cd9179e,39,59),(0x216fb0db352e4a0510b1262,39,63),(0x101dc9dbbc2b2323576e561,40,55),(0x5a0f1802324eef6c846dd2d,40,58),(0x4beb8f90411b6ea0b3692b4,41,55),(0x31ecf27a7ddf11e81e77e9c,41,61),(0x478a5d924119658095fdb,42,59),(0x4365b59f91643e66b012b62,42,60),(0x15254565c78a1b2fa3fc6e6,42,61),(0x2a2b6cc4b4abeec5349eb879,43,43),(0xe09c631fb9c90bac5e83754,58,59),(0xb5bda50ab9f04d50d9e9841,60,60)]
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
theorem conclusion : AffineWireTree.Solves t15353 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15353

namespace W113Vega13.C00.N15356
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15356
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15356.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3f223,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013902]⟩,⟨2,67799,0x120101011000,[.raw 2 0x37ddd7f 25 0x13e020f3d0f3c01295a22041a0219061812160415120e5515]⟩,⟨2,0x1bdbd,0x1001102111000,[.raw 2 0x1f5f57f 23 0x53f053c053905330a2e02190218021604121413012d02]⟩,⟨2,30762,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,22129,0x112101010001,[.raw 2 0x35dddfd 6 0x14002013902]⟩,⟨2,10962,0x1010010201110,[.raw 2 0x1df7f57 18 0x1390137012f0222020c0a013f020b020006]⟩,⟨2,264,0x1110010201110,[.raw 2 0x15f7f57 12 0x1410223020c06013f020004]⟩,⟨2,1194,0x1110010201111,[.raw 2 0x15f7f55 14 0x1390136012d0222020c0a013f02]⟩,⟨2,52111,0x1110210001110,[.raw 2 0x15f7f57 10 0x141020c04013f020004]⟩,⟨2,56793,0x1120100111100,[.raw 2 0x17df55f 10 0x12e0222020206013a02]⟩,⟨2,0x20c97,0x110210001110,[.raw 2 0x35f7f57 10 0x14102013f020c020006]⟩,⟨2,0x2501a,0x11012000011,[.raw 2 0x3d77ff5 12 0x13a0201390136012c020c08]⟩,⟨2,18912,0x111012000011,[.raw 2 0x3577ff5 14 0x13a020b0401390137012c020c08]⟩,⟨2,80497,0x110012000111,[.raw 2 0x35f7fd5 23 0x12d02053f053c053905330a2e02190218021604121413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15356.length) := [(2613,0,0),(4004,0,1),(2704,0,2),(2402,0,3),(3933,0,4),(4210,0,5),(4224,0,6),(4108,0,7),(3065,0,8),(2942,0,9),(4522,0,10),(4536,0,11),(3392,0,12),(9560,0,13),(0x1a825d,0,14),(0x204cc,0,47),(0x6004a,0,59),(0x21bf2f,0,61),(0x450e00,0,62),(0x343378,0,64),(1823,1,1),(3692,1,2),(3643,1,3),(3668,1,4),(3923,1,5),(3964,1,6),(4082,1,7),(4114,1,8),(3412,1,9),(3790,1,10),(3846,1,11),(4074,1,12),(2615,2,2),(5005,2,3),(3628,2,4),(3739,2,5),(3780,2,6),(2362,2,7),(4446,2,8),(5246,2,9),(3082,2,10),(3730,2,11),(4544,2,12),(2894,3,3),(3817,3,4),(3306,3,5),(3251,3,6),(3751,3,7),(4719,3,8),(4537,3,9),(3149,3,10),(0x23e929,3,11),(4529,3,12),(0x6819d0,3,34),(1798,4,4),(3967,4,5),(3945,4,6),(4068,4,7),(4101,4,8),(3866,4,9),(3571,4,10),(3909,4,11),(3766,4,12),(2066,5,5),(4075,5,6),(3239,5,7),(3563,5,8),(3941,5,9),(3853,5,10),(4310,5,11),(3895,5,12),(2051,6,6),(3222,6,7),(3562,6,8),(3914,6,9),(3866,6,10),(4321,6,11),(3858,6,12),(3462,7,7),(3659,7,8),(2239,7,9),(4438,7,10),(2797,7,11),(2480,7,12),(2181,8,8),(4262,8,9),(3043,8,10),(3516,8,11),(4039,8,12),(2343,9,9),(3439,9,10),(3874,9,11),(5149,9,12),(2426,10,10),(3945,10,11),(3134,10,12),(2352,11,11),(4173,11,12),(34168,11,17),(0x235c4b,11,26),(0x743fb,11,33),(0x11159e,11,57),(1972,12,12),(0x395aca,12,57),(0x2dbe4,12,60),(0x3e193a,12,62),(0xd4d8a,14,36),(0x40e27,14,50),(99452,14,60),(0x88736,16,34),(0x18a2e,17,62),(0x1c59dc,18,34),(0x2afd7,18,46),(0x135219,18,62),(52147,24,26),(8362,24,29),(0x5b4de,24,34),(0x68749,24,52),(10400,24,62),(21233,26,29),(0x6b5d0,26,36),(0x1e03e,26,53),(0x58326,29,36),(0xc04dc,29,47),(0x4e654,29,49),(24894,33,34),(0xe984f,33,36),(0x6fa717,34,36),(0xc8dd9,34,48),(0x29066,34,49),(0x4573a,34,51),(0x25711d,34,57),(0x1d0105,34,60),(0x28a57b,34,65),(0x4a055,35,53),(0x8480c,36,55),(0xaa57a,36,60),(0x1ac0e7,36,62),(16554,40,60),(1285,40,65),(0x3374c,44,60),(20706,44,62),(79468,44,65),(0x4da23,45,61),(0x1d523f,46,52),(0x279eac,47,65),(0x2d565,48,61),(0x42f4a,49,53),(0x12f131,49,61),(0x1d8d6,50,62),(61914,52,56),(97771,53,59),(0x5a804,56,60),(21078,56,61),(0xa53f7,56,62),(0x8b098,57,61),(0x66ad8,57,62),(0x41b7b,58,61),(0x14f83c,59,65),(0x40aa8,61,65),(0x610ab,64,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(303,![7,-37,-13,-9,-40,10,10,16,1,7,22,-1,-8]),(47,![13,17,-29,-15,12,-4,-4,40,-1,-25,-6,-4,-26]),(273,![40,6,-12,-33,7,16,16,-30,-16,-18,11,33,17]),(1152,![22,-18,-29,-26,-19,4,4,32,-22,-18,40,-2,-21]),(1195,![5,-18,12,-4,1,5,5,-11,2,-22,15,1,40]),(3617,![8,-3,-1,-40,-2,20,20,-35,-8,20,-6,24,-7])]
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
theorem conclusion : AffineWireTree.Solves t15356 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15356

namespace W113Vega13.C00.N15357
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15357
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15357.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x241c16745d8,0x1001102111000,[.raw 2 0x1f5f57f 23 0x541053c05390a330a2e02190218021404121913012d02]⟩,⟨2,0x1a38a9e407c,0x10102000110,[.raw 2 0x3ddffd7 14 0x13c02014101390136020b02070a]⟩,⟨2,0x1723bebb2d6,0x110102000110,[.raw 2 0x35dffd7 12 0x13402014101390136020708]⟩,⟨2,0x1044f0a0884,0x110101012000,[.raw 2 0x35dddff 8 0x13e020139020004]⟩,⟨2,0x1aa4777f87e,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013902]⟩,⟨2,0xed06157716,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0xbec8382da,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013602]⟩,⟨2,0x473057e1be,0x1020100111100,[.raw 2 0x1fdf55f 14 0x13d0139012e022208013a020b04]⟩,⟨2,0xccca52b4e2,0x11012000011,[.raw 2 0x3d77ff5 23 0x13a0201410239013501310130012e022c020c020b0313]⟩,⟨2,0x1680f723ba0,0x121101010001,[.raw 2 0x375ddfd 14 0x1400201390137012f0222020c0a]⟩,⟨2,0xb607cd8ea,0x10110201110,[.raw 2 0x3dd7f57 25 0x53c053b05371422021f021e021a021802100f130141020b04]⟩,⟨2,0x117e8b673b6,0x110110201110,[.raw 2 0x35d7f57 25 0x53e0538052f1e22041f021e041d021a021806101915014102]⟩,⟨2,0x31f00db5b4,0x110112001110,[.raw 2 0x35d7f57 30 0x143e373b0a392d31412f04272821461f2c1804131610120d029d19014102]⟩,⟨2,0x106095b1f90,0x110012000111,[.raw 2 0x35f7fd5 23 0x12d020541053c05390a330a2e02190218021404121913]⟩,⟨2,0xbcaeeaba16,0x21011000011,[.raw 2 0x3f75ff5 10 0x13a02012e0222020206]⟩,⟨2,0x185156c5e0,0x121011000011,[.raw 2 0x3775ff5 14 0x13a020b04013d0139012e022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15357.length) := [(0x399e9d060c,0,14),(0x107af1c53eac,11,26),(0x16b9ec2d3964,11,29),(0x540615172a4,11,31),(0xb23e8a861c,11,33),(0x5df3988ea32,11,47),(0x163dcf0e2d8,14,14),(0xa5c15da2d4,14,50),(0x68cd02d64b0,15,36),(0xb014dac5d6,16,62),(0x135c39fa5d2c,18,34),(0x51f098aa25a,18,46),(0x2ef4cfd5dc0,18,59),(0x10bca21db86,18,60),(0x876178ce552,18,62),(0xc04d017c6aa,18,65),(0x7c7a2da013a,19,62),(0x39a55552a24,20,34),(0x44e06c518d8,20,62),(0x4fe02fd2118,22,34),(0x3b7a4939748,22,36),(0x5f83c66c62,22,62),(0x32235f1fd10,24,29),(0x56b1405f1c,24,34),(0x26316d5217e,24,44),(0x20d92de3022,24,47),(0x2c6ba0986ec,24,60),(0x9e53d8db2c,24,61),(0x45d272f1b24,26,29),(0x65018b188ca,26,34),(0xc2a3859c7ac,26,36),(0x7f966beadc2,26,57),(0xcf16445ba34,29,45),(0x35103839148,29,47),(0x3454227015c,29,49),(0x1125995f76,29,54),(0xcc9f2113d34,29,65),(0x3c146fbe4c8,31,34),(0x6002d126,31,53),(0x8b6ebeac72a,31,62),(0x77e4632cc8,32,36),(0x6062a4ed8fc,33,34),(0x1619f044bae,33,62),(0x253c98b342b,34,39),(0x829e831709e,34,46),(0x2921cd170ee,34,55),(0x3046f15c7ed,34,57),(0x1c702bf6a1a0,35,36),(0xd19f5245ba,36,40),(0x500b821968a,36,45),(0x13a7ca4340f6,36,54),(0x36b3c313c42,36,55),(0x2419ce3e98e,36,56),(0x143e4495aa38,36,65),(0xbf5f0a955,40,55),(0x29838b3394,40,59),(0x7e170d3f348,45,53),(0x955b66b9b89,46,46),(0x55e028170c6,46,55),(0x1a48b483cd3d,46,57),(0x6caa758c23,48,62),(0x25e1b281c6d,49,53),(0x6b840c44cc2,50,52),(0x5e951787829,50,53),(0x19b7b2f46a59,52,52),(0x4912c602ebe,54,59),(0xcdc4994d0e,55,55),(0x620cd53cac,55,62),(0x654da6e8e37,55,64),(0x213e0429bd1,55,65),(0xef1d1552469,57,65),(0xba9feabb1d,58,58),(0xb57a68abade,58,59),(0x2fdede95401,64,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 67
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t15357 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15357

namespace W113Vega13.C00.N15358
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15358
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15358.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x2609cfd367ca9abeddaa,0x110012000111,[.raw 2 0x35f7fd5 23 0x12d02053f053c053905330a2e02190218021604121413]⟩,⟨2,0x298a796e54ade8b87a6e,0x110101000120,[.raw 2 0x35ddfdf 23 0x134020a40053a05360a22021d021a02180212020d0a13]⟩,⟨2,0x34184c251f0dad4e89cc,0x1000102111100,[.raw 2 0x1fdf55f 33 0x4140283d0a3c0a37142e08200419061804170215061306120e11551b013a020b04]⟩,⟨2,0x273ec581c9cc3e00a4d4,0x1000120111100,[.raw 2 0x1fdf55f 23 0xa400a350531052c0a2402190618020f1e11013a020b04]⟩,⟨2,0x19ea941232c5625e7734,0x11012000011,[.raw 2 0x3d77ff5 35 0x13a0202b140463d018c2e01b92c022a3a210a200a1f1e195e1260113a0f1c0e04ce1b]⟩,⟨2,0x1aab0207f52bb12b916,0x111012000011,[.raw 2 0x3577ff5 33 0x13a020b044140283d0a3c0a37142e08200419061804170215061306120e11551b]⟩,⟨2,0x595022b56b9e4a9dc9ae,0x11021000011,[.raw 2 0x3d7dff5 23 0x13a020a400a350531052c0a2402190618020f3c0b1e13]⟩,⟨2,0x695bac57150916c187fa,0x111021000011,[.raw 2 0x357dff5 23 0x13a020b040a400a350531052c0a2402190618020f1e11]⟩,⟨2,0x12459c70e55d534af38a,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0x13b556318eeeb4d4bf5c,0x10012000110,[.raw 2 0x3df7fd7 29 0x140013d013b012f0209012a032801271421141a0a1332120a1101af11]⟩,⟨2,0x3a20809d3bb6972d6f5c,0x110102000110,[.raw 2 0x35dffd7 29 0x1340214400a3d1e380f370a2e052d0228101a0a190a12020e060d5019]⟩,⟨2,0x407715626c6d6015cb9c,0x120101011000,[.raw 2 0x37ddd7f 25 0x13e020f3d0f3c01295a22041a0219061812160415120e5515]⟩,⟨2,0x4008dc574bdd41b4b8ec,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013902]⟩,⟨2,0x7cdf50231cd89b80a24,0x110101021000,[.raw 2 0x35ddf7f 27 0x13e020a40053d052c1422041d041a02190418040e020d0a001417]⟩,⟨2,0x1c5646d27c7ff5652818,0x1101010101120,[.raw 2 0x177775f 25 0x139020b040a40053d053c0a370a240a22061d0219020d1413]⟩,⟨2,0x20cf87bdb90f50d3520e,0x1010012000111,[.raw 2 0x1df7fd5 38 0x140013d012d012b020c020b053e053b0a390a3814310a22081d021c041804120211140b2819]⟩,⟨2,0x60ef3b243144908bbab8,0x1010010201110,[.raw 2 0x1df7f57 37 0x18240373e413c053b0537052e012946230a22321602101a0f0e0d01c81b013f020b020006]⟩,⟨2,0x19dc09dd89e7ad1b0e8,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,0x19bfd85207ea7ffccc2a,0x111101010020,[.raw 2 0x355ddff 17 0x540053b061d0211020f0a0b0140020004]⟩,⟨2,0x14aee833e585a5796450,0x101101210001,[.raw 2 0x375ddfd 37 0x13f020b020006018240373e413c053b0537052e012946230a22321602101a0f0e0d01c81b]⟩,⟨2,0x5d441f29ad475ef3b456,0x110101010021,[.raw 2 0x35dddfd 25 0x1440053d0f360532052c1e240a230a220e1d060d2815013902]⟩,⟨2,0x3050c5a672a8ccb55188,0x1001010120111,[.raw 2 0x1f777d5 27 0xa40053d052c1422041d041a02190418040e020d0a001417013e02]⟩,⟨2,0x55677ff0a5bccb0ac606,0x20100111100,[.raw 2 0x3fdf55f 14 0x13e013d0139022208012b020b04]⟩,⟨2,0x2d2ec945ed47473b90c0,0x1001010111020,[.raw 2 0x1f7757f 23 0xa40053e053b0a22021d021a02180212020d0a13013202]⟩,⟨2,0xb27b0537c81afef0d9c,0x1101010111020,[.raw 2 0x177757f 27 0xa40053e053b0a22021d021a02180212020d140b0a15013c020004]⟩,⟨2,0x1501b22c622be9ffac00,0x1101010111021,[.raw 2 0x177757d 25 0xa40053a05360a22021d021a02180212020d140b0a15013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15358.length) := [(0x66b772becaa04e7d0fd8,0,40),(0x49f4e37223499dc0c544,13,18),(0x5cf786d56daa2c733878,13,29),(0xa094780c8fa07ed1f174,13,46),(0x1ad17c3c4e4ac79555f2e,13,64),(0x4b1ae99df01a93509b10,14,14),(0xa2460bf931e3e6879008,14,31),(0xe22f5389c31e43d5fc,14,39),(0x33c9be642dea2c9cf78,14,40),(0x1991d986f31fb9210808,14,42),(0x14202673ca38084486854,14,59),(0x376bbaa2add0c42dc88,15,31),(0x46eb9648700802528678,15,64),(0x925113b78372c1543484,16,53),(0x9de59e5616b282743808,17,18),(0x29b6f96ac8e0fca6a2f30,18,35),(0x4f8ecc2552b776acd38,18,38),(0x38d929d052332023c0,18,40),(0x2f079129b5c206a2da90,18,63),(0x3818c540cbaea489e0e8,20,61),(0x1d08a2457789a3e1a1de,20,64),(0x3c48a2c877f5267b7efd2,22,64),(0x5df191672c62b88cbd6c,23,59),(0x773f8fb52ebf1f25de0c,24,24),(0xfc8e1d639d8d25af23a,24,41),(0x865ab578e9282179bbe,24,42),(0x2bc9650b53d5a1aba22c,24,63),(0xbcc56a6d0123713fdc08,25,29),(0xa0293a9e18293ea78d8a,26,64),(0x5b65378517c7a53a50f0,29,31),(0x6453ba899b57e77b4,29,38),(0x6170ab5c8906167e3bc,29,40),(0x8363b86ed13d983f5056,29,44),(0x375230f0161bae49815a,29,47),(0x2ac586f34500945947304,30,34),(0x19ad979c819f0d6b44b44,31,34),(0x4d0247752e6ea46322aa,31,47),(0x2c038329893ef491068e,31,52),(0x4e9950632927c8ab9a00,31,61),(0xb96454c1cfcac5090af8,32,36),(0x4e5d9aa6248854ed621c,33,36),(0x6c869f36920b8a9f0fd8,33,46),(0xc74f983567bd33b31d88,33,53),(0x30788ea1ac8f90aff9c4,33,62),(0x8e2878b3d95857f0069c,34,38),(0xb154ac0ab852ae81c06,34,42),(0x1b81d107d5812353ebf8,36,38),(0x234786b598bf9ea5a355,38,55),(0x851d669315aa6829495,38,60),(0x328f1bff80daa0a01eef,38,64),(0x4ec81108d4602527b70,39,52),(0xc94a85c1b75a73c19fe,39,60),(0x2cfcbad0ff05160ec6bf,39,62),(0xd296bd0bc84f428b970,40,54),(0x1540f65e869ab2ffef4b,40,55),(0x2dc87d2cf70a1af7305d,40,58),(0xa1dcbd4c8a94ec9deb,41,54),(0x13ff63273227fdb1d6a5,41,55),(0x1e06e0aa2191407b2a30,41,64),(0x46289ce6d63fda11eb2,42,52),(0x45231401025ff19d2f3,42,59),(0x136d48b12e513b5b75cc,42,60),(0x136e90db8514ee412000,56,58),(0x206ff866d3b5f90826c03,56,59),(0x1571faf1111cf5890f36e,60,60)]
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
theorem conclusion : AffineWireTree.Solves t15358 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15358

namespace W113Vega13.C00.N15360
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15360
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15360.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x4605222f62981d264b75628ea,0x110101000021,[.raw 2 0x35ddffd 19 0x13f02053b0a39052e052c021d061a020f0f0f]⟩,⟨2,0x1b8176f06d92a43395629e42a,0x110201000011,[.raw 2 0x35fdff5 22 0x13f02012a01290128012701261421141a461801af11]⟩,⟨2,0x69df8b01692a9953731a48ec,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013902]⟩,⟨2,0xb099f88150009b57e67a8f34,0x110101010021,[.raw 2 0x35dddfd 8 0x13f020404013902]⟩,⟨2,0x53231252fe56d601911fffec,0x10101012001,[.raw 2 0x3ddddfd 8 0x137020139020b04]⟩,⟨2,0x2b15116328a499572a810faa,0x10101011002,[.raw 2 0x3dddd7f 8 0x13702013e020b04]⟩,⟨2,0x108fa75c25ade348618f51f7a,0x110012000111,[.raw 2 0x35f7fd5 29 0x12d02143c0a3b05390a33142e0a230a22021a0419081802160e122d19]⟩,⟨2,0xcb017a2a3e38f9649a79f474,0x10012000111,[.raw 2 0x3df7fd5 39 0x13e0137012f06323b01fa3901af3101af2e082802276422321d141832133c127811140d05bc1b]⟩,⟨2,0x119ca6e678b481d95f82f4f24,0x110101211000,[.raw 2 0x35ddd7f 31 0x373b3737019b31372e02290a236e223e20161c12161610140d02c019013e02]⟩,⟨2,0x2d840d2c0ed76079727d2f0e,0x11012000011,[.raw 2 0x3d77ff5 12 0x13a0201390136012c020c08]⟩,⟨2,0x4a59468e881243deded218ec,0x1000102111100,[.raw 2 0x1fdf55f 14 0x13d01390131020c08013a020b04]⟩,⟨2,0xbeccaab0ac0c89a4bbb15af6,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013f02]⟩,⟨2,0x214daca6a2f8a7c15fc3570,0x1010012000111,[.raw 2 0x1df7fd5 14 0x13e0137012f020c080131020904]⟩,⟨2,0x7bd728bab78587c30a40081c,0x110101210000,[.raw 2 0x35dddff 38 0x1963f4b3d02ac3b4b3702ac2e03c22c0429062801962307842228201e0d05bc190139020004]⟩,⟨2,0x6c45adf87633c7b0049d7bea,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201390136012c06]⟩,⟨2,0x10a1a1c99d309a4a621535de4,0x1111012000011,[.raw 2 0x1577ff5 12 0x12b020b04013d0139013106]⟩,⟨2,0x22f03620c238db3c391bb01a,0x110102000011,[.raw 2 0x35dfff5 29 0x13f020a3d23380a2f1e2e0126121a0a19021802150611020f020e4619]⟩,⟨2,0x13ae7b2013b943d186b328a22,0x1020100111100,[.raw 2 0x1fdf55f 14 0x13d0139012e022208013a020b04]⟩,⟨2,0x947c29dbac31c97e94f1b208,0x1101010100112,[.raw 2 0x17777d7 8 0x13e020b04013702]⟩,⟨2,0xd583f06189c2cc62fce7270e,0x1001010101120,[.raw 2 0x1f7775f 8 0x13902013f020404]⟩,⟨2,0x4554c47281b5d1963623728c,0x1001102111000,[.raw 2 0x1f5f57f 29 0x143c0a3b05390a33142e0a230a22021a0419081802160e122d19012d02]⟩,⟨2,0x1547eef0963cf62bee03b4460,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0x100c601181e398eef4079bde,0x1011010200111,[.raw 2 0x1d77fd5 30 0x413e193d193c012901266422061d24160615060f0a0e0a0d019b19013102]⟩,⟨2,0xec8641599f589e108a556ce,0x1111010200110,[.raw 2 0x1577fd7 25 0x53b053905341e220211020f040e020d0f11013e0137013106]⟩,⟨2,0x153ccae27a7427672e92b2768,0x100101211000,[.raw 2 0x37ddd7f 30 0x13102413e193d193c012901266422061d24160615060f0a0e0a0d019b19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15360.length) := [(0x12c68b4c195302556c88bcf98,13,13),(0x1757c954357cf725df243d02c,13,14),(0x1cdb300cc4f0a4a3784961f0,14,16),(0x1d3c4aac29cefb044eb1ee6f4,14,24),(0x32694a74de9634a55850d7cc4,15,53),(0x34bd3d43f36e4a4efbfbf086,15,54),(0x19ed0ca889f21bf03772528bc,16,61),(0x30ebc19b97aa38173af200cac,17,35),(0x434366ca26eee8d005d26779c,17,44),(0x333433fa784d9c1ca47e29c98,17,46),(0x75f538c0280b93c4692c3ec8,17,49),(0x112e64ebedf574753431d1c0,18,19),(0xb2f4c3103489adb7c742f84,18,41),(0x7fee797f206999cf7ce0e788,19,44),(0x1a238ffc9a76c552919d60406,19,46),(0xcc978f51d5fd2839cbefc7e8,20,47),(0x818c72dc77c1f4eaca0757a6,20,56),(0x2b1fb492a93053238383c0ac4,23,34),(0x23f3a7512ccd911603a8c975e,23,59),(0x31cf1f2f704192c5f7676e9e,24,38),(0x36e358704a9d1af0a6da6b4a,24,40),(0x393ade3205a2a846d640cd5a0,24,59),(0xfcfeda20aad101644e0326a0,25,29),(0x4b2352fdcaf73683eb9c6e6a4,25,46),(0x10f4d0f9c5907fb058cd0135c,26,26),(0x13803ac54b5c787e7238f3609c,26,35),(0x601956e8d0ae05b7c9fb1e89c,27,47),(0x32246a6b06d364e94032f0700,27,59),(0x5b9ac749d02f061377020daae,27,63),(0x4695c010afbc21fe4bba70884,28,34),(0x25d5c23771614c83701ac5b44,28,63),(0x810ac61a2b085ba3fde09674e,29,49),(0x1369358e5038886409477b0f6,29,63),(0x5895075efeee155ca0b60805c,30,34),(0x104baa8680b9cdc35cab2e698,30,46),(0x24172b4550b0083475c98e2d8,31,34),(0x48109272da83c3c6daa3ace3a,31,47),(0x7e7203b2d52bb42480788c7c,31,61),(0x8a11fc74a243959ad92de518,32,34),(0x296518b244bb636dc1bba89ec,32,49),(0xa264a5a10ab8641d6d6251ce,32,55),(0x43763c490475cb0e1308b7036,33,46),(0x2397afc7c5ac45c5f70f6bac4,33,47),(0x566f81fbb6623063cb94f9498,33,54),(0x10f8d75abcda2f398643f1d56,33,63),(0x8be9773a8578f0ca29dd5cfc,34,38),(0x26ab5ca94a3f7c1787159b5f0,34,39),(0x1729cef00bfa78a4296bce4c,35,39),(0x4382f1d705eb3a25cd942868,38,49),(0x4b47ad4a56fe0f7a24a57557,38,56),(0x6b40e650ea37c113a14d9623,38,63),(0x1167c05d808f9a8feaddccabc,39,46),(0x5c3df33feee55d7a1c407a,40,40),(0x36a0d98e600099ccfe32ae56,40,54),(0x8339cb7f918b9ada96c6ca7e,40,55),(0xc47c0ba02d48f88d1912852,40,59),(0x5ed6a33fdbcc54947f928f32,40,63),(0x457acc0f6ffb03cc2e75a3be,41,61),(0xc1079f9cf5a1266d32de663,42,44),(0x939a14314912fcb4536db22,42,56),(0x58d93714a915f415d32ff381,42,59),(0x77fb0f1cde140dbf8048ba00,42,61),(0x18624693b48d4bab07d908ce6,44,44),(0xaa9325b370f3b34ce34659f1,44,60),(0x365656af82da718405950faac,47,53),(0x3658c8eeb647390da5b7348bd,56,59),(0x32fe4aa4bd0c34e948477ec38,60,60)]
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
theorem conclusion : AffineWireTree.Solves t15360 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15360

namespace W113Vega13.C00.N15361
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15361
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15361.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x131a82642ae223bce,0x110101000210,[.raw 2 0x35ddff7 8 0x13402013f020004]⟩,⟨2,0x968990bd43fdd502,0x10102000110,[.raw 2 0x3ddffd7 14 0x13c02013f0131012b020b02000a]⟩,⟨2,0xad13dba6e339f18,0x110102000110,[.raw 2 0x35dffd7 12 0x13402013f0131012b020008]⟩,⟨2,0x326666d900925530,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013902]⟩,⟨2,0x23b92e3e5e1be449,0x110101011002,[.raw 2 0x35ddd7f 6 0x13602013e02]⟩,⟨2,0x3ec07267303f497d,0x110101011200,[.raw 2 0x35ddd7f 10 0x13f0136013406013e02]⟩,⟨2,0x9e1797073e1f3aaa,0x120101011001,[.raw 2 0x37ddd7d 27 0x13602553f553c233b1939192e022901f0220a16220e140c019115]⟩,⟨2,0x21dd4ccc3046652a,0x10012000111,[.raw 2 0x3df7fd5 36 0x13e0137012f06283f0a3b0a392331232e022714220a1d04180a131c120811040d018c1b]⟩,⟨2,0x7632cbe295739636,0x1001102111000,[.raw 2 0x1f5f57f 27 0x53f0f3c053b05390a330f2e0a220419041802160a122317012d02]⟩,⟨2,0x52806087d911f7da,0x1001010100112,[.raw 2 0x1f777d7 6 0x13e02013602]⟩,⟨2,0x927f3d0d4c370f7a,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013602]⟩,⟨2,0x571bd088a206b0f8,0x1101010102110,[.raw 2 0x17777d7 8 0x139020b04013702]⟩,⟨2,0xe40813b41de43e74,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,0x80fcbffdf8fe824a,0x11021000011,[.raw 2 0x3d7dff5 10 0x13a02013f0224020b06]⟩,⟨2,0x9c5abc6306314fda,0x111021000011,[.raw 2 0x357dff5 10 0x13a020b04013f022404]⟩,⟨2,0xd16ecb0df3ebb38,0x1100102111100,[.raw 2 0x17df55f 15 0x13f01310130012c040c020b013a02]⟩,⟨2,0xa8308e3e341adcd4,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0x1299362443d41fed2,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13f022404013a020b04]⟩,⟨2,0xb44867cb257d4ce,0x1100120111100,[.raw 2 0x17df55f 10 0x13f0224020b06013a02]⟩,⟨2,0x4eb914e91d3ddd76,0x120100111100,[.raw 2 0x37df55f 12 0x13f01360134022208012b02]⟩,⟨2,0x5577c434080c69f8,0x21011000011,[.raw 2 0x3f75ff5 12 0x13a02013f0132012e022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15361.length) := [(0x27def68fa787d7828,12,13),(0x134c8ba31d7321506,13,62),(0x1cd96fb1c624a5454,14,14),(0x240ad6b303e2c4948,14,36),(0xbdb1b3b23c98dbc4,14,58),(0x25b3c0b35299f2f2e,14,59),(0x21eeca6095c8eefe,14,60),(0x8d24d4b59376801b,14,62),(0x119fe6eb293f086d8,16,47),(0x5005a19b8a749e87c,17,34),(0xb774a70c86cb139c,17,46),(0xad7d80bc78d8640,17,60),(0x1b6da30ce27a4db6c,18,18),(0x33d7cd1461da2efe4,18,35),(0x7007a3d4f417c22,18,40),(0x15bb0a526651ac8,18,42),(0x8abb872505c7c160,18,49),(0x200bc1892d8478302,18,52),(0x5b6526885598b95b6,18,59),(0x1ffdf5cbb525bdc40,18,60),(0xa47259d8dea94570,20,49),(0x5a6390d9b998f11ec,22,34),(0x1a173a7f4ae9b4248,22,36),(0x6a9a8d05dedb833cc,23,34),(0x4b11b00d9b782c0,24,24),(0x1c01a8e1ac34f24f8,25,46),(0x213420a40bbd105f8,26,29),(0x341f05eaa91d31d12,26,34),(0x2c39a61f1aac1e900,26,46),(0x5c10e57ff9f2e966,26,53),(0x5302519a1d58a8eec,26,57),(0x27994033abf491288,29,35),(0x2b7177adde1a47d00,29,47),(0x5667e70d88044704c,29,49),(0xf28075a8030cedf8,29,55),(0x2686042951ec1361a,29,62),(0x41eba9e0ad31e80f8,30,34),(0x2557705a020ab30f8,31,34),(0x3b54cf1adb6711f8c,33,36),(0x32a015bb47d7cc430,33,46),(0x95f9ff24de0d8ae4,34,38),(0x2dce8102be266e,34,39),(0x2ba45a4669ffe56d,34,42),(0x5e39c9d5a3e858890,34,56),(0x13f295efc26874ec6,35,60),(0x7beec3b6632e3464,36,38),(0xc373c474f37211270,36,53),(0xa43932bf692bad408,36,61),(0x158df93d09c696a844,36,63),(0x15512acef3fe3a23,39,46),(0x2970316d242d8875,39,60),(0xbde720a59ac32e8,40,54),(0x5212b2bb08eebf67,40,55),(0x689c1fd67e4e8b7,40,59),(0x1a2f4e3057a701b0,41,55),(0x296545be9dbd93ab,42,60),(0x32a3d0d6fdaa7ea7e,43,47),(0x1e4a75c543022d530,44,52),(0xb63af4d1ca63da8a,46,46),(0x422640fa7fc5fe446,46,57),(0x720b7a275b15d3e8e,47,48),(0xec03cafdafecf569,49,59),(0x44d1bed90e283635a,56,59),(0x36d0b938257542d95,56,60),(0x594590ad6afa3abd2,57,63),(0x4d367936e78589666,59,59),(0x241c984e12d56e1f9,59,60),(0x34fb8aabd06993c65,60,60),(0x4dec0832c210dcab3,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t15361 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15361

namespace W113Vega13.C00.N15362
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15362
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15362.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x7b42983410e20ced0a,0x110201000110,[.raw 2 0x35fdfd7 28 0x13402283d1e370a2b012828241e22081d06192418020d01a0005f17]⟩,⟨2,0x1174ef8a3ed73117a38,0x110101000120,[.raw 2 0x35ddfdf 21 0x13402283d2337053501290a22021d1a1a04194b11]⟩,⟨2,0x2970a26efe14a0f152,0x10101000120,[.raw 2 0x3dddfdf 32 0x13c0201af3d01963604290128322432220a1d01821a0a190a0d02de0b02de17]⟩,⟨2,0x6631d72a653f85e0e8,0x1001210111000,[.raw 2 0x1f7757f 21 0x53d053b05370a240a2206180212020d0f11013202]⟩,⟨2,0x283ed2b191106ecd0,0x11021000011,[.raw 2 0x3d7dff5 10 0x13a02013d0135012c06]⟩,⟨2,0x4f0eedfa391475c7f8,0x11012000011,[.raw 2 0x3d77ff5 12 0x13a0201390136012c020c08]⟩,⟨2,0x718915fbdd75383a9e,0x120101011001,[.raw 2 0x37ddd7d 33 0x136021e3d019b3c233b052e012601822302c02234181816280e240d3c0c01dc19]⟩,⟨2,0x8a4bdec63739fe1c66,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013902]⟩,⟨2,0x5268229e1a23d305c8,0x1001120111000,[.raw 2 0x1f5f57f 21 0x53d053b05370a240a2206180212020d0f11012d02]⟩,⟨2,0x548e3eb8bee49a3cc2,0x1011010200111,[.raw 2 0x1d77fd5 23 0x53c05352822021d0219021804160415060e1e13013102]⟩,⟨2,0x850c99b30976c8c038,0x110012000111,[.raw 2 0x35f7fd5 29 0x12d02143c0a3b05390a33142e0a230a22021a0419081802160e122d19]⟩,⟨2,0xd4b19859f8258bd52,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,0xfeab3bad351da1d42e,0x110021000111,[.raw 2 0x35fdfd5 21 0x12d02053d053b05370a240a2206180212020d0f11]⟩,⟨2,0xe7993d02749ab6d828,0x1100120111100,[.raw 2 0x17df55f 10 0x13d0135012c06013a02]⟩,⟨2,0x3e67450f15ed929d56,0x1120100111100,[.raw 2 0x17df55f 10 0x12e0222020206013a02]⟩,⟨2,0x24ea1918d4c6d2d252,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013602]⟩,⟨2,0x682d1d3e32dba8dd26,0x102111100,[.raw 2 0x3fdf55f 25 0x1390137012c06053d0a3a052e0a240a220212060e020d1411]⟩,⟨2,0x59ae70233e4c067250,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0x3009dba5289cd93752,0x1001010111021,[.raw 2 0x1f7757d 21 0x283d2337053501290a22021d1a1a04194b11013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15362.length) := [(0x56b7cc66374bb0d27c,11,24),(0x214ec4370831a70f3c4,11,27),(0x27c90732394e3923b00,12,13),(0x3f2fca74727764699dc,12,25),(0x6c10ff0cf3be70df20,13,14),(0xd71f7a9c3a84dcf038,13,18),(0x2319eb7a5c98396ddfa,13,61),(0xafc3d35eebad55fd1c,14,14),(0x6af030d6891aabcb8c,14,36),(0x3b18d62802a4cf282,14,40),(0x8e04f41866e182546,14,41),(0x124b774323dff177db4,14,47),(0xf743474b2dfdbd0e90,15,53),(0x69419814210d25f532,16,46),(0x365e1234e817d0881c,16,55),(0x1befdd048ea737b92e4,17,34),(0x1c478d26498805a418,17,44),(0x32862f9c55a6e2d6746,17,46),(0xc1d77a73e75d070518,17,49),(0x7dd31e3eebd44c2bb0,17,61),(0x19b37e9947c64cdec,18,29),(0x1dfb16cef89bced341c,18,44),(0x115ec3e412a998e770e,18,59),(0xbe6a52c8aadc24868e,19,46),(0x241cf692b87525473c,21,34),(0xc9152c1981fdb9110,22,35),(0xda021ba2aa13a20406,22,55),(0x25d9b342971ddebe540,23,34),(0x134a503402805bbc1b8,24,24),(0x37655c38daedbd2ece,24,44),(0x15a1ebfc4373cd99f24,24,47),(0x275582e26a539ce0466,24,52),(0x3e7cd7f46f0e90196f0,25,35),(0x202599acb8e8860cc2,25,46),(0x3ea17dda358cecae510,25,55),(0x51cc905426f48b63ca,25,59),(0x534bc7aed1a2b2d61a,25,60),(0x9040ee4ae2939ed6dc,25,61),(0xee8f38381ea05bc90c,26,26),(0xbb7bef40e1ce30d90c,26,29),(0xbdc1a6b0144ab0448f0,26,34),(0x36ae669e2324f88e5b0,26,46),(0x2a01e8c87faf49973ce,26,61),(0x3a1c51202ff245a6cc,29,31),(0x3b5d0c45473fd983e9c,29,44),(0x2b8d5e1434333f40e8,29,49),(0x61014dd1a53dcc8cc4,29,50),(0x68345e5e36fd04e09c,29,61),(0x4b76cbe5b1f4987b4,30,55),(0x271b5f7d8a3869c8352,31,47),(0x3e6dd782d3ef39b4cb4,32,36),(0x10323468483123b16e0,32,61),(0x963f4d0921bc4e47e4,33,33),(0x9d750018d5e4f29f488,33,34),(0x376ec46d3218843264e,33,46),(0x1091efd2ae8410956c6,33,52),(0x11d703169d95e1e89ec,34,38),(0xcf1568240768572b6e,34,39),(0x9ebb9718e4bb911834,34,42),(0x1f658495c2434ff5f2,36,38),(0x33ee43e4a3531186ef,38,61),(0x279f0ee31f9353e5e3,39,55),(0x5317d482582200ad08,39,60),(0x8b76e222c7446c9a9f,40,55),(0x9c64a2f2b47fb8788,41,55),(0x8f803deac71cf1f23,41,60),(0x1a0cd9be67bc9c18e,42,59),(0x65fa269e226104889ad,43,59),(0x163ce8bbd8a41d9969c,44,61),(0x13bc7339a1cf52f58d,46,46),(0x22a2661e4fda5d84c30,47,48),(0x171a7a6b8cba4a2c22e,56,61),(0x2d2cfc9af48c736e42,58,59)]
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
theorem conclusion : AffineWireTree.Solves t15362 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15362

namespace W113Vega13.C00.N15364
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15364
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15364.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x704dbf32d9d794,0x110102000110,[.raw 2 0x35dffd7 29 0x13402143d193c37381437232e0f2d0128121a16190817081606127d19]⟩,⟨2,0x406f58585cb100,0x210101000110,[.raw 2 0x3dddfd7 6 0x13402013c02]⟩,⟨2,0x2ba7bdca5570e26,0x110201000110,[.raw 2 0x35fdfd7 27 0x134020a3c053a05390537052b14240a22021d061802120a001417]⟩,⟨2,0x2efdf2afceba5d4,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013902]⟩,⟨2,0x10c6583060de2fa,0x1001210111001,[.raw 2 0x1f7757d 27 0xa3c053a05390537052b14240a22021d061802120a001417013402]⟩,⟨2,0x10fe5cac3e1d2f8,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13d0139013306012d02]⟩,⟨2,0x1447267e64e44c6,0x1102111000,[.raw 2 0x3f5f57f 10 0x13302013d0139012d06]⟩,⟨2,0x8f694eae341570,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013602]⟩,⟨2,0x124b1b963093834,0x11012000011,[.raw 2 0x3d77ff5 19 0x13a02023d013c043901370130012e032c030f]⟩,⟨2,0x37d2035a31c01a,0x1021010111001,[.raw 2 0x1f7757d 25 0xa3d0f3c0a3b0f370a231422022006180816040d1e15013402]⟩,⟨2,0x3f43998c6ebab0,0x1011010200111,[.raw 2 0x1d77fd5 23 0x53d053b05321422021a021802160215020e0f13013102]⟩,⟨2,0xb70c2358acc94,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013d0139013306]⟩,⟨2,0xec65bfb1181d8e,0x1110012000111,[.raw 2 0x15f7fd5 10 0x13d0139012d06013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15364.length) := [(0x22162117a9a6468,11,26),(0x67fc0d4da9813cc,12,26),(0x2a7514a3beb41d4,14,29),(0x9cb3e1048d9c860,14,36),(0x2255494804b5e66,14,60),(0xb1a1f1a4b287662,14,61),(0x10a11315562fc08,16,34),(0x6ca764d28252f6c,17,34),(0x307ccc4d413d38,18,24),(0x8b73bd063e69054,18,34),(0x27123f0fe690614,18,44),(0x7844c2521ab5716,18,49),(0x9cd7ae768c8658,18,55),(0x6507d64282a1772,18,59),(0x1901e734fa2da7e,18,60),(0x419e98dd1c07ff4,18,61),(0x2adf51739130c90,19,46),(0x50e81144f74a84,21,34),(0x178be11be102748,22,34),(0x3d52ac28cc27228,23,34),(0x81a4ed1e1fff54,23,61),(0x519bc83eaa7c8,24,24),(0x221c7df9ec2e98,24,31),(0x80523dcd72420e0,24,36),(0x5ebb8ae47b99e,24,39),(0x2c7ef9f14695ae,24,42),(0x1f41a01fee3eaee,24,52),(0x10be64309751694,25,29),(0x8179b7a073f1d8,25,61),(0x277ef6570a92858,26,29),(0x3dfb0d0cb03a798,26,57),(0x4e3a948af488e5e,26,60),(0x37b9957ad027b2e,27,60),(0x96175368827696c,29,35),(0x1d34d03ba12a978,29,44),(0x3f1d2047f65f252,29,47),(0x593de6b9666d338,29,49),(0x156113f5adccc4a,29,61),(0x933ac29d010c484,30,34),(0x197df5ad8bf7f4c,31,34),(0x44ecb6b51bab3de,31,47),(0x48f514d55a1d1be,31,59),(0x4db99355aba0ae6,31,61),(0x3ac873f87fe01c,32,34),(0x560977ae25bb134,32,36),(0x77a7e6f5689e7be,33,52),(0x163e0511888ce04,34,39),(0x18b74675c31f226,34,56),(0x166313ad6a411596,36,47),(0x1fc68aec15d5e25c,36,55),(0x3294f7ab1d9890e,36,56),(0xf1c19a5781f97a,36,59),(0x249544bdeb09a4,39,59),(0xa139b36d2ddc54,40,55),(0x5f5f32c1d8cfe,40,60),(0x7fccee8aa8afcd,40,61),(0x98087ecd8e5dbd,42,59),(0x63bcf6e4f8709f,42,60),(0x1301253acf04cc,42,61),(0x54b0e82823d4650,44,57),(0x1e66cc7cb4a0f78,44,60),(0x24431122f064fc9,45,60),(0xea91e3de4ad3327,46,49),(0x6271d274339648,46,52),(0x28f4c8cc77a53e15,46,57),(0x216f5a092186e1f,47,50),(0xa83e75eaa6d1d38,47,57),(0x69e3c024dcf7a12,49,55),(0x8f30d6bbe01b0d4,52,52),(0xbb69b3fe728598b,53,60),(0x6d07ed4d0263144,54,55),(0x17b1b013743b01e,55,55),(0x7fcf605bda10109,55,61),(0x8a78c4365b86f07,56,59),(0xc0777d556c76639,56,60),(0x1a17ba08b84c3c2,57,59),(0x68d8ccf8350b0f4,59,59),(0x1ba9272247a1171,61,61)]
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
theorem conclusion : AffineWireTree.Solves t15364 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15364

namespace W113Vega13.C00.N15366
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15366
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15366.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1c58ecffbe90790822,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013902]⟩,⟨2,0x39590bef8f7b69c42c,0x110021000011,[.raw 2 0x35fdff5 22 0x13e02012a01290128012701261421141a461801af11]⟩,⟨2,0x243cb4f5b34ea8ef74,0x110201000110,[.raw 2 0x35fdfd7 27 0x134020a3c053a05390537052b14240a22021d061802120a001417]⟩,⟨2,0x18cfb82ca7ec8fd7d0,0x210101000110,[.raw 2 0x3dddfd7 6 0x13402013c02]⟩,⟨2,0x66da03c1a81b28ad4,0x110012000011,[.raw 2 0x35f7ff5 17 0x13e020537053402190218021604110a0d]⟩,⟨2,0x685c6db1aed9acf96,0x11012000011,[.raw 2 0x3d77ff5 19 0x13a02013c023901370130012e032c040c030f]⟩,⟨2,0x26a075731da3b2b36,0x1110021000011,[.raw 2 0x15fdff5 21 0x13e020c04053e0a3d0535052c021d021c06180f0f]⟩,⟨2,0x14e3ea408710bba29a,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0x76bdb9b7a968f4fa6,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,0x1d11d2e6265f20dcc4,0x110101010021,[.raw 2 0x35dddfd 25 0xa3e05370534052e052c0a240a22061d041a0a0c1415013902]⟩,⟨2,0x2ea3b8e58332493cc,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013602]⟩,⟨2,0x1635452c716ce533dc,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020131020204]⟩,⟨2,0x137c2b0148cafd6900,0x1120111100,[.raw 2 0x3f5f55f 21 0x53e0a3d0535052c021d021c06180f0f013e020c04]⟩,⟨2,0x9cafda927766818a8,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013e02]⟩,⟨2,0xa219584c5d0ca1d9a,0x1021010111001,[.raw 2 0x1f7757d 33 0x463c233b01a537232e052b0128018223028e22341824161c0e240d01e119013402]⟩,⟨2,0x2957ee914a646de8b0,0x1001010101120,[.raw 2 0x1f7775f 25 0x139020a3e05370534052e052c0a240a22061d041a0a0c1415]⟩,⟨2,0x1b83c15ad8f0fa9be,0x110101210000,[.raw 2 0x35dddff 40 0x4b3e02ac3b01e13702f72e048d2c062a0129032801c82307e822281d0a0f140d05bc1b0139020004]⟩,⟨2,0xcffc3b63b1122a9da,0x1011010200111,[.raw 2 0x1d77fd5 21 0x5370534052b1e22021a02180215040e0f11013102]⟩,⟨2,0x18e96c5da624885fe4,0x1102111100,[.raw 2 0x3f5f55f 27 0x538053705340533052c021d021a0218021602110f15013e020c04]⟩,⟨2,0xc03a17b6e234c5d48,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0x11c6d6d1e8ad88fd6c,0x1120101011000,[.raw 2 0x17ddd7f 10 0x12e02013a0222020206]⟩,⟨2,0x681d0a3b847bbc47c,0x1010102111,[.raw 2 0x3f777d5 8 0x13d020004012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15366.length) := [(0x68b544a24e3ff65440,12,13),(0x773e9d14422d9782f0,12,14),(0x1badd9f3db516f8be6,13,62),(0x2316c86720451c22b0,14,18),(0xb6ad85041d4331a98,14,19),(0x43ad766fae6d19358,14,29),(0x57bbe7d5a69cacfb20,14,36),(0x2bbe35d76a7ed255c,14,42),(0x245648c1fc1429187e,14,43),(0x126adeb159dcf0eef5a,14,62),(0x1c615a7e97791ab8a2,15,50),(0xb056014ce7403c4c,16,26),(0x304b840312f440e2a0,16,47),(0x5ab80c9b43cf4f74a0,17,34),(0x1bb3721728a36da1f4,17,46),(0x167624a396af0508c60,18,35),(0xb97c25b87d4970c8,18,40),(0x1cb8e3e4ad4b686e9c,18,44),(0x4d80cbfc7c8d58f05c,18,46),(0xb7dd5d6921790851a,18,59),(0x1465b299a8c2329e48,19,29),(0xc553c8052b465b6a0,19,55),(0x2728f51461bf5653e,19,60),(0x9c8017f6f2556da920,22,34),(0xd657d5dc4ce447f92,23,55),(0x2d679b6c2ad8f3e2f8,24,24),(0x141a9d7b9f196a1a7c,24,29),(0x3fb9d37af7fbb5002,24,42),(0xda08c9e7cd972617a,24,59),(0x3092e4e429830c0afc,25,29),(0x10fe985c49537ff4e0,25,46),(0x3460c29b1d56132ac0,25,60),(0x154f9c2258bc9696838,26,34),(0x1dacba09b8eec52db4,26,46),(0x6b63c1b5ef42450da8,26,53),(0x738fb938fd4022d1d8,26,57),(0x947cc31a255be0d5d4,26,62),(0x6f04538fcacd64c910,27,34),(0x58fa2ba74ed5a4f3ae,27,62),(0x3975e246cad1d1a67c,28,34),(0x1668c4c105b9e5876c,29,29),(0x7b9d60b817d3ef618c,29,44),(0xcb26a23febefe5e98,29,53),(0x8695031c0421507d4a,29,60),(0x8b71e745dd2f1716a,29,62),(0x1883365ac96172b5ee,30,55),(0x140416c6f17235cec8c,31,34),(0x760cc892d02a3a8a12,31,55),(0x594ff4b1f5dc0d09e0,32,36),(0x197f12b58cc1eafa66,32,61),(0x953961f52d3530d30a,33,52),(0xb5ad125ae831e0f8a,33,62),(0x329fe6d7e617da74a2,34,38),(0x5aa2ece2a5f323f48,34,39),(0x1f7632737b3616495c,34,42),(0xb616ae687d21f11896,34,56),(0x2ca836b2987d7c5dcbe,35,61),(0x95398b6374a9c8bf0,36,38),(0x10e13e9d7c40be47e6,38,62),(0x11d984e958c46e2aa4,40,55),(0xb3e8e2d1c54ea0f0,40,62),(0x7cdbad0317956342f,41,55),(0xb7cd76043aa89f861,42,59),(0x772aefb72a374a826f,44,55),(0xd7a767b6a7e2bceb7a,46,57),(0x11c80cf03d0b33bf4e9,47,48),(0x18b4960a095e836844,49,55),(0x63801dabd582ff014a,53,53),(0xbc7f844d9be47d383e,59,59)]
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
theorem conclusion : AffineWireTree.Solves t15366 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15366

namespace W113Vega13.C00.N15367
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15367
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15367.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x15543a93663b9c,0x110201000110,[.raw 2 0x35fdfd7 27 0x134020a3c053a05390537052b14240a22021d061802120a001417]⟩,⟨2,0xc37b82838d9c6,0x110102000110,[.raw 2 0x35dffd7 27 0x13402193c373814371435232e0f2d01280a1a1e1908160e127d17]⟩,⟨2,0x7fd209642e840,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013902]⟩,⟨2,0xfc46f48171a72,0x120100111100,[.raw 2 0x37df55f 12 0x13e0136012f022208012b02]⟩,⟨2,0x26342cbff1f2e,0x1120100111100,[.raw 2 0x17df55f 10 0x12e0222020206013a02]⟩,⟨2,0x15a67c7d123ba,0x20100111100,[.raw 2 0x3fdf55f 16 0x13e0137012f022208013c0134012b06]⟩,⟨2,0x13f62c8799c72,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13e02013c013b013206]⟩,⟨2,0x5a80f0fcc6c06,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13e02012d02]⟩,⟨2,0x2a30a376bf982,0x12011000011,[.raw 2 0x3df5ff5 10 0x13a02013e013c013406]⟩,⟨2,0x170ecd20a087c2,0x11021000011,[.raw 2 0x3d7dff5 12 0x13a02013e013c012f022408]⟩,⟨2,0xb15a3ee82944,0x112011000011,[.raw 2 0x35f5ff5 10 0x13c013b013206013e02]⟩,⟨2,0x13457cd845f1c6,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013602]⟩,⟨2,0x1031b79cb9e632,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0x764008407acb6,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15367.length) := [(0x103503d23445c0,11,53),(0x5e399c0bdca930,12,29),(0x41bc25c93ea908,12,33),(0x556d430b82fda,13,52),(0x14574cd8c5e030,14,14),(0xcc824631ddc70c,14,36),(0xaf8e61d560cdc,14,59),(0x49bd423135910,16,47),(0x262e7df366db5c,17,34),(0x1932aad29aa5a4,18,18),(0x86c74bc66e7c0,18,34),(0x10fd04123a3b34,18,35),(0x15e5c8a2eae870,18,44),(0x1c8cff6a24cb8e,18,55),(0x6c9135c15f8698,18,59),(0xde572b30ec4,19,52),(0x48882d6d22bf58,23,34),(0x1977ae8d5b954,24,24),(0x6731bc4bc25ee8,24,34),(0x6df9c0a4c654a4,24,36),(0x20bcf9b2d7d0,24,52),(0x1f5a2a3c3f80b8,26,29),(0x3cab21b47d5b00,26,34),(0x3ae55ac6a498f4,26,46),(0x20747d06631452,26,52),(0x30ea5517daecf6,26,57),(0x32e266d7f3a4b4,26,61),(0x1509bfff3c0b08,28,34),(0x22fede3f79330,29,35),(0x1ae4c481ea89fa,29,44),(0x4131045d010814,29,47),(0x2f6c33a3e55980,29,49),(0xd7848ad5c7256,29,52),(0x11b446f2cae1c2,29,60),(0x4b9d180e192e18,30,34),(0x21062c73838698,31,34),(0x240be4bdd2812,31,47),(0x7046e3b8af80a4,32,34),(0x651547ce84a5e0,32,36),(0x1e3b590974caf0,33,34),(0x73a558cf135b0,33,46),(0x135aa1b9a1dd8a,33,52),(0x7e9e722eca5a90,34,44),(0x6c756a5e15f2de,35,55),(0x20d70d85909284,35,61),(0xafe9fc18ddc710,36,47),(0x9275efad24fd6a,36,53),(0x6ba3a2bbe28d90,36,54),(0x8fe18790ad82dc,36,55),(0x138583f886cde6,36,62),(0x3aa8e75e2689c,40,55),(0x2beb2b2582f13,42,55),(0x76bb187b5f26,42,59),(0x61c2a62909b48,43,55),(0x1a79c769cd2926,44,46),(0x26c484cef69a4e,44,52),(0x6ce6447eb8f93c,44,60),(0x433beb44ca58f1,44,61),(0x5c2ec197098155,45,55),(0x488eb1e7d6784,46,46),(0x7afa27ce1c62b6,46,47),(0x43d820c598acfe,46,49),(0x1385da37a9040c,46,53),(0x23ef9f6e6fbfa,46,56),(0x640a8bc285c4b2,46,57),(0x120ee73ded93bb,46,62),(0x4573ac63544f7f,47,48),(0x5fce881eb5f06b,47,61),(0x91304795a55ecb,49,55),(0x2e11a48f1eab2c,49,61),(0x3c90e47c6a0454,49,62),(0x7c90532880dbb6,53,60),(0x7af60291c4824a,55,55),(0xa5cbba0d1ee54,55,56),(0x240b45b0ea11cf,56,59),(0x6cecc3906cc804,59,59),(0x5e7c4b09c42a6e,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 78
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t15367 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15367

namespace W113Vega13.C00.N15371
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15371
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15371.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xf5a0dd37ec72e3619808,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x15e97175af9d353a1e92c,0x110101000021,[.raw 2 0x35ddffd 23 0x13a0214380a370a34052b0a230c1a0219041802141913]⟩,⟨2,0x54f3b972edb7e6f4402e,0x110101020001,[.raw 2 0x35ddffd 23 0x1390214380a370a34052b0a230c1a0219041802141913]⟩,⟨2,0x606b1c0acd28b3cb544e,0x110101021000,[.raw 2 0x35ddf7f 23 0x1380214390a370a34052b0a220c1a0219041802151913]⟩,⟨2,0x29cbf54825d5b20578d8,0x120101010001,[.raw 2 0x37dddfd 23 0x139020a3805370534052b0a23021a0218041602140f13]⟩,⟨2,0x1099172ed96890f7f0172,0x100101211000,[.raw 2 0x37ddd7f 23 0x1310205390534052b1422021a021802160215020e0f13]⟩,⟨2,0x30c4168dad1b81f0bdc8,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0x3408b7589c360a316fcc,0x120100111100,[.raw 2 0x37df55f 10 0x1380222020206012b02]⟩,⟨2,0x18edda3ab86d90825e0c,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0x97f43b41da6bc56c9ffc,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0xeea7c5f96b72c6b67c4,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x1050b3d8bddca26715e,0x1001010121110,[.raw 2 0x1f77757 23 0x14380a370a34052b0a230c1a0219041802141913013902]⟩,⟨2,0x35f07b5f2b496e0b4ecc,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x5c9f9da17c34f9f8e02c,0x1011010200111,[.raw 2 0x1d77fd5 23 0x5390534052b1422021a021802160215020e0f13013102]⟩,⟨2,0x28c3da3e760da54abce8,0x1110010200110,[.raw 2 0x15f7fd7 12 0x12f0222020c060133020004]⟩,⟨2,0x10d7fdebbac5c90f082fc,0x210101010001,[.raw 2 0x3ddddfd 8 0x139020137020304]⟩,⟨2,0x57bd9b719028739c8026,0x1001210100111,[.raw 2 0x1f777d5 19 0xa3a053705320219061802160a000a0f013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15371.length) := [(0x55fcab8eeca92a4cc82,9,40),(0xe4eaccd52f0f60206dd4,13,14),(0x14f818df1c985fe0f4a0c,13,18),(0xf3b41358285db995c150,13,26),(0xa9b41be1a038f571d0d4,13,31),(0x3495367ef307c3283a60,16,22),(0x289f59891293373056c4,16,33),(0x64cc5870f9ee9c981b2c,16,56),(0x176ae2456d4779232300,17,25),(0xa5a91ca657dd62cfab80,17,35),(0x3d2e262bf387ac605876,17,46),(0x2f1faa458ecb14e39deaa,17,49),(0x99d105b7e641142bf264,17,55),(0x1f3ebfa7629a217a0340,18,18),(0x23c69f8705a8caeda358,18,26),(0x1ff561459599a79f2e4,18,29),(0x3744a27e41c916161684,19,55),(0x2196e5ad1a90b2db6f0e8,20,58),(0x4edd4218db8efc445fc8,21,24),(0x12be9a93d8763c1443028,22,22),(0x543226e0fca798e693d8,24,25),(0x3afe58b2d3b819eab218,24,38),(0x2aeac12c737b9d1226de,24,39),(0xa9b3ca27a7a7ff04a8,24,40),(0x173d963d1e6e9316d80,24,42),(0x17077bcdca76235db620a,24,47),(0x5187b47cec1b4a9579d0,25,25),(0x7a22a847c81a168a630,25,29),(0x13156a4b374413859f78,25,44),(0x7fca1176025cc51eaa3c,26,33),(0x39abeb8c2ddddbacf3598,26,55),(0x169aa243d5c96f9769ef0,27,35),(0x2bf9559502ff330efa6b0,27,47),(0x6e331c713acbb1ed1f5c,27,57),(0x66ba6a87a9550b9bc766,27,58),(0x262ad4966e88270b3ef0,28,34),(0xc26d2f978d0368837148,29,49),(0x144fc1c5defe7c894256c,29,58),(0x12d14e5112daef6d462d0,31,34),(0x3b7fd560f1698b245810,31,35),(0xa0b93a6f0ba833d1cd8e,31,47),(0x14e467f9daa0e5c73ae84,31,56),(0x757115c7eb12be931892,31,57),(0x2d7cd530e07b7df577e0,32,44),(0x11a6012b723b29ef654a,32,49),(0x2734602afa75acddf038,33,33),(0x13083dc163235b3f0a330,33,35),(0xa5d5086bf5943f0498e6,33,45),(0x13c7980c3f465cc0678a0,33,46),(0xfb4840c32f548a89827a,33,47),(0x15e12a53609e2fe4810d8,33,49),(0x138bd7a0a98f69f52e072,33,55),(0x4ac57441128428e7115a,34,39),(0x7f6c679895ba01754c56,34,40),(0x4ec5a9ce16c47829489,38,44),(0x75fa7f72ba989144961,38,47),(0x1b60599d3058285f65e5,38,49),(0x86abe60cd48a6faa557,38,57),(0x3d2b26e73ca88f5b48c6,38,58),(0x39deecbce989a6434e15,39,46),(0x3255f95aadb6bd942f6b,39,55),(0x2541368685678e3a1918,39,57),(0x247e2afadab1dfdfd7d2,39,58),(0x12a9e530a9123c57d487,40,51),(0x876efdcacc677571dff,40,56),(0x33403ee88557dbc0e1af,41,47),(0xa3a4dc89298859f52a8,41,56),(0x10c9a29bdfae38e0f59,41,58),(0x36a817002bdf5210739c,42,43),(0x120e39bca0f1c116647,42,47),(0x16a064f994f4bd9d6c12,42,51),(0x38f6480e5a6afa5bd5b6,42,52),(0x1beff1c43c6f476bc2d1,42,56),(0x698fd6d3217f43f709e,42,57)]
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
theorem conclusion : AffineWireTree.Solves t15371 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15371

namespace W113Vega13.C00.N15372
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15372
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15372.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1ac06c90ba174,0x110101000210,[.raw 2 0x35ddff7 8 0x13402013a020004]⟩,⟨2,0x2670a775f1ccc,0x110101000211,[.raw 2 0x35ddff5 6 0x13202013a02]⟩,⟨2,0x2a5a5e796667e,0x120101010001,[.raw 2 0x37dddfd 19 0x13902053a0a38053705340219061602140f0f]⟩,⟨2,0x33422a8c1a27a,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0x11f420215b76,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0x846a2d2871a6,0x110101020011,[.raw 2 0x35ddff5 8 0x139020104013a02]⟩,⟨2,0xc6b139750012,0x100101211000,[.raw 2 0x37ddd7f 23 0x1310205390534052b1422021a021802160215020e0f13]⟩,⟨2,0x3c4b787e8c3e,0x100102111100,[.raw 2 0x37df55f 13 0x13a01310130012c0209012b02]⟩,⟨2,0x1322f029c3e36,0x1001010121110,[.raw 2 0x1f77757 19 0x53a0a3805370534061a021902140f0f013902]⟩,⟨2,0x21fe95952572,0x1011010200110,[.raw 2 0x1d77fd7 14 0x13a0134012b0222080131020004]⟩,⟨2,0x4cc19fa96382,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0xf9bb189931ea,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15372.length) := [(0x15e1496c42bb0,0,26),(0x23069f6a1768c,3,25),(0xa9437116a3efc,3,26),(0x941edc9a4fea0,3,46),(0xadeb00d3c1328,11,26),(0x10a9a94fdc6c7c,12,26),(0x15ed7535cd652e,12,46),(0x54b63bd0c1fc,14,29),(0x680d8b36394a4,14,55),(0x77841e475553a,14,57),(0x69279842d0ec4,17,34),(0x79340b038098,18,18),(0xd7894de200b90,18,34),(0x28e190b1040,18,35),(0x5cf9c18a5d7b2,18,43),(0x2f596917e86da,18,46),(0x78669d54c7436,18,49),(0x219a3e298f318,18,51),(0x3ee703affbb16,18,52),(0x5f8972e07a83c,18,56),(0xc88a6b10a7070,22,34),(0x1873f37d040f4,22,56),(0xb0e58ea30668,23,36),(0xd1bd827ff898,23,56),(0x12ae78861c6c8,24,24),(0xbd61aa47a5e90,24,34),(0x309e336eecd90,24,36),(0x313b8c130eb4,24,40),(0x694868ab374c2,24,47),(0x22a0b4db76194,24,51),(0x4d141486360a,24,52),(0x784a1729df180,24,56),(0x2475e8cec5d04,24,57),(0x1426a5f233e44,25,29),(0xc5eae4426ec8,25,36),(0x1ea9109964a78,26,29),(0x3216eaaaacfac,26,55),(0xc26bc628ff060,29,35),(0xae45a850a5aea,29,47),(0x2e27f4dac809e,29,49),(0x10a7975dc2c52,29,55),(0xf95d3c638df80,29,57),(0x3ade8c512cbea,29,58),(0x4388e6bcf84c0,31,34),(0x8fd2bb24d27c0,31,47),(0x24544964e4fe,31,56),(0x4676b32d03f6e,31,57),(0x2bff5301f6b10,32,34),(0x6c3a445224ff8,32,36),(0x44bbb658436ca,32,56),(0xc6a5cb6001a8,34,39),(0x11169bcc77592,34,40),(0x1917ba9f04cc,34,42),(0xc8c20ae027954,34,51),(0x788d8a53565e8,35,36),(0x168509f46195ce,36,47),(0xc1f97230386fe,36,49),(0x275d031287aac,36,53),(0x1dd9ab899cd35e,36,58),(0xa43558084302,39,43),(0xabeb8512df36,39,52),(0x2588f0f9fbfa,39,56),(0x18a216bc84ae,40,43),(0x1db393f15d6f,40,52),(0x19cd46964115,42,43),(0xa19059fa3e5,42,52),(0x2497cab1844a,42,56),(0x370649c5703e0,43,43),(0x81964631c78be,43,51),(0xada963316612,44,55),(0x4b2edaa1f4786,46,48),(0x6a78fea361b9,49,52),(0x2607c7bb52057,49,56),(0xaaf39b83ab933,51,52),(0x543b8a8723ff4,51,55),(0xd34f438a1a7ca,52,55),(0x332c55b3b7ad,53,57),(0x3d0c9dd883e31,55,57),(0x1bdace6f049776,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t15372 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15372

namespace W113Vega13.C00.N15376
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15376
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15376.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x89c874f4c07790,0x110101021000,[.raw 2 0x35ddf7f 17 0x13802053b052d021d041a021902180a0d]⟩,⟨2,0xff2e00e7f4aeda,0x110101012000,[.raw 2 0x35dddff 8 0x138020139020004]⟩,⟨2,0xac8d676e17bad2,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0xb483f63dc853a0,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0x114e010fbfd5016,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013602]⟩,⟨2,0x1b39c0c018a502,0x120100111100,[.raw 2 0x37df55f 10 0x1380222020206012b02]⟩,⟨2,0xa1866bdf394438,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0x87ea3947363d0,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15376.length) := [(0x389c78ddd51ea90,0,24),(0x1a28ee70b556bc,0,40),(0x60d7ebbbd15b5a2,0,53),(0x12310c34478082b4,3,34),(0xddba81176bb1c,13,57),(0x25bd2f62bcf808,14,36),(0x14b5e8f3842dcbe,14,55),(0x2c06b1797aadd86,16,56),(0x1080f11d48c5ffc,17,34),(0x6ee00b04ff30d0,18,25),(0xb578de02950c2c,18,34),(0x17b076c5738b908,18,56),(0x17c14f07ac2cfd4,18,58),(0x8a05ffc0306a56,18,59),(0x4ab1527a3a52fa,21,60),(0x1ed32fa75d958f0,22,34),(0x203cdc453afe34,24,34),(0x54dd1cce9306378,24,36),(0x1244c349ed83724,24,43),(0x39944bbcbf3704c,24,49),(0xdd356561023fb2,24,55),(0x2e7523171321f8e,24,57),(0x2bbeef6891ca2c,25,29),(0xc39b1ce0b11ece,25,43),(0xb2ff723c5feea0,25,49),(0x1774ff348d5f9fe,25,51),(0x919b0483903ac6,25,54),(0x5eeb0797e7c29e,25,60),(0x7efdb732332b018,26,36),(0x333563b03f64e,26,40),(0x291489217963568,26,43),(0x7624b07fb80ac2a,26,55),(0x1de47fb6629ac96,26,56),(0x131304228a0c8ce,26,57),(0x1f9ca4a07346914,27,36),(0x3ab0bbee0d6944,29,36),(0x3a342130b53e42,29,43),(0x119692f11f762dc,29,47),(0x235fc307751d9b2,29,49),(0xb366167749201c,29,52),(0x36117131921fac8,29,55),(0x21b3f9275a80f5c,29,57),(0x549e2a6e7156d4,29,58),(0x19a2a1f666ed8ea,29,60),(0x15d5ac8f073e87c,31,34),(0x4be49f1dcec79a,31,47),(0xc3f1b0616f1cc,31,53),(0x88cd46b8b531a,31,59),(0x2adfb41c757434c,32,56),(0x11bd0510f49dd0e,32,60),(0x47b59aeba820428,33,36),(0x12f0b4a6cb187e8,34,48),(0x5fa63ccf615ec36,34,51),(0x62645af608133b0,34,57),(0x135486de728dd526,34,60),(0x386b28ed31dc902,35,56),(0x45e7e9a15f10910,36,45),(0x206855102b6adba,36,47),(0x4ab912031c0e80,36,53),(0x3c163aba2e44f,40,53),(0x9b129e9a3d777,40,54),(0x57def3c896061e,42,56),(0x49983546ff197a0,43,43),(0x7d4658d0fd3ed51,43,51),(0x63a476b5a19ba7,43,52),(0x16d1d9602372ec1,43,57),(0xa7112bbd125a5fb,43,59),(0x23172f6ceb41a48,44,49),(0x2fef28c49b2922d,45,60),(0x152645741ed286c,46,57),(0x721eb51d4c93cfb,47,47),(0x89f5a080d1ada17,47,60),(0x3541be89064c71,49,53),(0x9da3c87a19364e6,49,59),(0x36e74df2adb025a,52,55),(0x783870a058e497,52,59),(0x19c9b19d9311763,53,54),(0x1df0159085dcdc8,53,55),(0x4fcd75ad70aa45,53,60),(0x4555aba043dca99,57,57),(0x8ef6562c66f6324,57,59),(0x3d9f7a544c1f868,59,59),(0x26616f88744ba89,59,60),(0x19339e4e5855807,60,60)]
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
theorem conclusion : AffineWireTree.Solves t15376 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15376

namespace W113Vega13.C00.N15377
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15377
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15377.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,53306,0x110101021000,[.raw 2 0x35ddf7f 17 0x13802053b052d021d041a021902180a0d]⟩,⟨2,56856,0x110101012000,[.raw 2 0x35dddff 8 0x138020139020004]⟩,⟨2,0x218b1,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013902]⟩,⟨2,9046,0x100102111100,[.raw 2 0x37df55f 8 0x131020204012b02]⟩,⟨2,71160,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0x22b0f,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0x3f049,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0x1de4f,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013602]⟩,⟨2,99851,0x1001010101120,[.raw 2 0x1f7775f 21 0x13902053c053b0536052d1424061d021a02191411]⟩,⟨2,49724,0x120100111100,[.raw 2 0x37df55f 10 0x1380222020206012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15377.length) := [(5864,0,0),(12926,0,1),(11636,0,2),(13604,0,3),(11630,0,4),(12627,0,5),(13225,0,6),(12638,0,7),(12230,0,8),(12432,0,9),(13124,0,10),(11265,0,11),(12330,0,12),(0x4a3c7,0,13),(0x94924,0,24),(0xa64cb,0,25),(0x7b4b48,0,34),(0x968b1,0,53),(0x2d0cff,0,54),(0x5fb30d,0,56),(6383,1,1),(11850,1,2),(12986,1,3),(12721,1,4),(11553,1,5),(13387,1,6),(13529,1,7),(11974,1,8),(12453,1,9),(12990,1,10),(11487,1,11),(11635,1,12),(6226,2,2),(13014,2,3),(11405,2,4),(14491,2,5),(11780,2,6),(11204,2,7),(12593,2,8),(12291,2,9),(12671,2,10),(12198,2,11),(13924,2,12),(0x34c166,2,36),(6435,3,3),(12994,3,4),(11486,3,5),(12532,3,6),(13645,3,7),(12145,3,8),(11866,3,9),(12460,3,10),(12567,3,11),(11289,3,12),(5831,4,4),(12581,4,5),(13726,4,6),(13045,4,7),(12397,4,8),(12551,4,9),(13176,4,10),(10670,4,11),(11558,4,12),(6672,5,5),(10576,5,6),(12104,5,7),(13019,5,8),(11950,5,9),(12243,5,10),(14281,5,11),(13245,5,12),(6763,6,6),(13174,6,7),(12252,6,8),(13036,6,9),(12078,6,10),(12441,6,11),(11824,6,12),(5624,7,7),(12218,7,8),(13026,7,9),(11714,7,10),(12626,7,11),(13483,7,12),(0x10e0f2,7,59),(6272,8,8),(12719,8,9),(12446,8,10),(12750,8,11),(12864,8,12),(6262,9,9),(12931,9,10),(11916,9,11),(11851,9,12),(0x32236,9,34),(5815,10,10),(13860,10,11),(13309,10,12),(5250,11,11),(12697,11,12),(0x4ffe3,11,59),(5607,12,12),(47459,13,59),(0x233ea,14,34),(0x1da2f,18,24),(0x1b61b,18,25),(0x69644,18,34),(11678,18,51),(46592,18,58),(0x2c35f,18,60),(0x270db,22,36),(1209,22,40),(0x4f987,22,43),(28995,23,59),(0x19dbbf,24,34),(0x816dc,24,36),(0xa9313,24,43),(0x649f4,24,49),(0x9bf18,24,57),(0x19c01,24,59),(0xa2952,24,60),(17291,25,29),(96710,25,57),(0x87d3d,26,36),(0xca0c2,26,55),(0xc59a0,26,56),(0x2e7e0,29,36),(0x7bc9c,29,43),(0x72b17,29,49),(0x78571,29,55),(0x33196,29,59),(0x25add,29,60),(0x53cfa,31,47),(0x2f13e,31,53),(0x4455a,31,59),(0x35ab0,31,60),(0x1f017,33,36),(0x76b1f,34,43),(0x132a5e,34,50),(0xfb5e8,34,51),(0x590fec,34,57),(0x1cbb37,36,51),(0x1220de,36,53),(0x1fb0da,36,54),(0x8b9e4,36,60),(17085,40,51),(6542,40,60),(0x68737,43,47),(0x403fd,43,51),(0x5e77e,43,56),(0x69d9c,43,59),(0xc9462,49,59),(0x5c745,51,55),(0x1ca2b2,51,56),(0x23eef,51,59),(0x1d03ae,52,55),(0x1397c2,53,55),(0x57b9b,55,60),(0x42426,56,57),(0x2ac8e0,56,59),(0xe3071,56,60),(0x96bdd,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(811,![40,8,-1,-25,-12,15,-6,13,-26,29,-11,-11,21]),(1374,![14,-15,29,-22,5,-10,-7,34,-4,-7,7,20,-40]),(425,![1,-17,-9,6,-18,7,4,22,-8,-14,33,-40,-1]),(700,![30,-4,-24,-40,0,12,20,-20,18,1,2,-7,-13]),(2299,![7,26,-23,20,22,-40,31,15,-8,5,-9,-16,-24]),(30912,![0,1,3,-3,0,-2,-1,4,2,-2,1,-1,-4]),(1251,![3,11,33,-28,-1,-23,-7,38,22,-19,7,-14,-40]),(168,![36,1,12,-6,40,-30,-17,-1,-3,-1,-15,32,21]),(612,![14,0,12,40,-9,5,-18,15,-18,-25,12,-6,5]),(315,![38,12,-40,-6,-5,-29,29,20,-17,15,30,-28,6])]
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
theorem conclusion : AffineWireTree.Solves t15377 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15377

namespace W113Vega13.C00.N15380
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15380
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15380.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x6821eaf027056d8e67ec,0x110101000021,[.raw 2 0x35ddffd 25 0x13d0205390f3805370a340a230a1a021904180214020d1915]⟩,⟨2,0x1eafb5454e015fb25fc6,0x110101000120,[.raw 2 0x35ddfdf 12 0x13402013c013b0139022208]⟩,⟨2,0xbf6c22a7d768966da43a,0x110201000011,[.raw 2 0x35fdff5 22 0x13d02012a01290128012701261421141a461801af11]⟩,⟨2,0xf8c8afb9c6445fd6cfa,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0x862a11551c2f834e3ea6,0x210101011000,[.raw 2 0x3dddd7f 8 0x138020137020004]⟩,⟨2,0x2b1308bc6fa74e3356b8,0x110101210000,[.raw 2 0x35dddff 14 0x13c0133012f0222080139020004]⟩,⟨2,0x11a10ef204d29bda0bc6,0x100102111000,[.raw 2 0x37df57f 8 0x13102012b020204]⟩,⟨2,0x255b580d46c4f0088a9a,0x100101211000,[.raw 2 0x37ddd7f 10 0x13102012b0222020206]⟩,⟨2,0x1b49e6f0f271e4f5f232,0x120100111100,[.raw 2 0x37df55f 10 0x1380222020206012b02]⟩,⟨2,0x73b9683fe6cfdbb7a4,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013d02]⟩,⟨2,0x1cbc3d68792b62cea3ee,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201390136012c06]⟩,⟨2,0x2461d95bde554ebd9c54,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013102]⟩,⟨2,0xd7d2e0937de0243ef16,0x1001010101120,[.raw 2 0x1f7775f 25 0x13902053d053c0538052f0a240a220221041d021a02191415]⟩,⟨2,0xf598ea3c9054a4c4178,0x1110012000111,[.raw 2 0x15f7fd5 10 0x13c0139012d06013302]⟩,⟨2,0x40ef487eefbf89b84d10,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13c0139013306012d02]⟩,⟨2,0x6b609778c8718e79136,0x1102111000,[.raw 2 0x3f5f57f 10 0x13302013c0139012d06]⟩,⟨2,0x1356c922b60ae487367e,0x1001012100111,[.raw 2 0x1f777d5 12 0x139012c012b020008013802]⟩,⟨2,0x24659df71fc5f44aa544,0x1001210100111,[.raw 2 0x1f777d5 19 0xa3d053705320219061802160a000a0f013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15380.length) := [(0x14e93b0468e6f4326a0,0,41),(0x1271afb79e2f200ba83c,2,40),(0xc1990c71d3692f667f2,9,40),(0x737bc73f1e096d2a1680,13,14),(0x409d9d827c2ed4371a90,13,18),(0x5f8440daba66c76257cc,13,26),(0x1902acafca431fcdb03c,13,31),(0x95687bd0fbf7e9f2e46e,13,59),(0x4223e17fee191108174c,14,16),(0x6b296313b678493c398,14,41),(0x19711b7a20041f400c0,14,55),(0x1dcc76a55f2b4c0c6926,15,58),(0xcb1fb89f19de5b7d46,16,56),(0x2ef3528d8def2770de32,16,58),(0x34d4abc77e6888868ae4,17,49),(0x5d9dd00f37257d47f8ce,17,55),(0x32e672908348de6eee40,18,29),(0x6590f83c9d9bd805301a,18,58),(0x14b34ec8c40c24f829a,19,60),(0x1f26ac4309109b52beb4,20,35),(0xfeedb720daea75d98a,21,51),(0x38f26e7743cbf8d917dc,22,22),(0x10b055fd26f0dabb92,22,40),(0x250e6ebb3443da166034,23,35),(0x7ee302951414dc013c0,23,60),(0x18eafc35c80dc3a4b648,24,38),(0x88910cc39243d6c0d8e,24,39),(0xe571d109410f001cd06,24,40),(0xa42eace6d14130d81e6,24,42),(0xd8dbc87cfa68086833fe,24,47),(0x6564745ad0bcc8b2fc70,25,44),(0x1cce8bd0d7d8ad03c582,25,60),(0x5383a9201739594ce9c,26,26),(0x6b02269c23c72e854140,26,35),(0xb6d58e078ed273f691c6,26,55),(0x5c83587a606087fcf760,26,58),(0x12f9ce06cc6b90416e092,27,47),(0xc74b9232d48e6c574322,27,61),(0xeb838845a3ebad591df0,28,34),(0xd6414915e1bad0ffa4,29,40),(0x65f6ef0280b32baa2e6a,29,45),(0xb4fc5bad57658b94a806,29,49),(0x36436d94a834ee062966,29,61),(0x1d663ab0931839c0d2dfc,31,34),(0xc206bf2d191e351ac94,31,53),(0x166ca83f3f03bd321da0,31,54),(0x42a47c327131acc76d4,31,56),(0x51cca31b41d7edd211f6,31,60),(0x4890a8cd93085e050278,33,45),(0xae7b29a71f5cc74bcfba,33,47),(0x5ce7aba17445e181754,33,49),(0x3db64a30a884a08b356c,33,55),(0x83d2746ffeb8a12420be,33,58),(0x1589d465a31d115c2e192,33,61),(0x2cb7478a0b3899ec70a6,34,39),(0x1196be5ee6507dd36f20,34,40),(0x570db336fec722a5a96,35,38),(0x1c0194940e2da2fc235c,35,39),(0x277c9e44e5a7b77708aa,35,41),(0x24829d8fe5ff1f3e1d0d,38,44),(0x5bc14d7607d3acf8b8e,38,47),(0x794419ce0d98cd9c68a,38,55),(0x2800f322a024881ecf86,38,61),(0x209ddfe50a26b79ab242,39,56),(0xbd09eff956e50efa63b,39,60),(0xef49ec46281f122e336,40,54),(0xfc7ec9ff49ed719f31a,40,56),(0x1218a1d58b92e0a9f1d2,41,61),(0x2db383d2c5324ae5e164,42,43),(0x60b9ab21b9518c189fb,42,52),(0x11c5c47e936f267bd052,42,61),(0x8c25de51bb09fdaea237,44,44),(0x281d08916725f4a19cf7,44,51),(0x6257729f520de76125e3,47,53)]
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
theorem conclusion : AffineWireTree.Solves t15380 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15380

namespace W113Vega13.C00.N15381
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15381
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15381.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x37f3713fd394ada61c,0x110101000210,[.raw 2 0x35ddff7 8 0x13402013d020004]⟩,⟨2,0x510678cdeaf67a5944,0x110101000211,[.raw 2 0x35ddff5 6 0x13202013d02]⟩,⟨2,0x15dfcd14fd903e5bc,0x110101020011,[.raw 2 0x35ddff5 12 0x13c013b0134022208013d02]⟩,⟨2,0x19cd092bdd2616a638,0x120101011000,[.raw 2 0x37ddd7f 10 0x13802012b0222020206]⟩,⟨2,0x4bb8c95230f4088f8,0x100102111100,[.raw 2 0x37df55f 13 0x13d01310130012c0209012b02]⟩,⟨2,0x11a18d9ca3d537f59c,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0x3d1249db2db2651474,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013902]⟩,⟨2,0x170ec8c9bba2c7748,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013602]⟩,⟨2,0x32a01691d160b19af8,0x1001010101120,[.raw 2 0x1f7775f 12 0x13902013c013b0134022208]⟩,⟨2,0x54efb44246a8985630,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13c0139013306012d02]⟩,⟨2,0x1983ca96ed1af9b8cc,0x120100111100,[.raw 2 0x37df55f 10 0x1380222020206012b02]⟩,⟨2,0x20c28734b8f58fbf70,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013c0139013306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15381.length) := [(0xbf14f9778927f40e48,0,13),(0x2b988787f0e880da34,0,45),(0x7e367e876f23706c8,3,60),(0x65575c5edf5b4b07a0,14,60),(0x18010e00a24679be620,17,34),(0x4d8fb59af894a6899c,17,56),(0x145931677bea1057428,18,34),(0x102b4c88ac309de5a58,18,35),(0xab17c5d78b7e6e24a8,18,43),(0x3a965064dc6f5e10c4,18,49),(0x70072d28980f5c81e4,18,51),(0xe312d6ae9c2fd96c7c,18,60),(0x1c8f444e2a785037d08,22,34),(0x64c12c628160ae8030,22,55),(0x5362b3aca0842cc028,22,56),(0x8b0f9ffdf0a8e64048,23,34),(0xe1bac858ec19f50a28,24,34),(0x9bd47bfa369819d0c,24,40),(0x141404916f0c470174,24,49),(0x1b0b8fdf38dfbbaf64,24,51),(0x472dbb0869a6be8834,24,52),(0x10dea5a159c88f2d2ac,24,56),(0x1a2430671581670a48,25,29),(0xe2ae5635dfdcb33880,25,56),(0x3b32c5bc40e0a5d424,25,57),(0x8188afa3dc9f5edb8c,26,55),(0x92af43e4e4308dd072,26,56),(0x528848c77c0bcb1c64,26,57),(0x22f4f8338fc62988c,27,40),(0x560500b577b8fcdf3c,27,44),(0x3edd86a78f207f93d4,27,47),(0x160cee6bc34ac06a2e8,29,35),(0x109858af08a0a53a3dc,29,47),(0x36a76b308c6c4edbe0,29,49),(0x3f2e098c46138fdea8,29,55),(0x6db524cc1777105e6c,29,58),(0x748462ede9884f0220,29,59),(0x83dd8f67f656329524,29,60),(0x55a5d2b7ff5ed28dc,29,61),(0x86fcac226fd4c78d50,31,34),(0x50685b560bfb95be6c,31,47),(0xdf023b2eb9ebe2c160,32,36),(0x3d46ef04d5adb0e8fc,32,56),(0x247153c80891e53f80,33,55),(0x2894b465199f2d35cc,34,40),(0x5287cf43e31f944a34c,34,61),(0x469688f726e1f61e148,35,36),(0x254c75e6cdac85c1318,35,57),(0x1aceb91dbc1264e5bbc,36,44),(0xed029f15ffba068f38,36,51),(0x38ae933b0d374202404,36,61),(0x6cc30f183e003b768,38,56),(0xde464788f1619d0d9,39,56),(0x137712ab19e3cb29fc,40,43),(0x1f3d604db11fb77638,40,52),(0x198599f68988da0cb4,42,52),(0x41b3da8065c514d4be,43,51),(0x1265cde2fc638955d04,43,61),(0x79de350874a29db582,45,54),(0x54b6164a000071abfe,46,46),(0x2a82fe4409835d00f1c,46,57),(0x899bdf28e6abd7f068,47,50),(0x35904bb02427d3dc60,47,52),(0x2cd18a1c8eba98877e,51,55),(0x27e0bb5cad33535fe16,54,54),(0x15c2696d076b48e3e0e,54,60),(0x4def64fc556cd4b920,55,58),(0x8ecdd5f9e987cf1654,55,60),(0x2d151261cc6d283594a,55,61),(0xa3bd813f9cbc5da135,56,57),(0x209d1721ec04e39881c,56,58),(0xbcc4d4bedc85495814,57,58),(0xfd4d3fac0d47b09aba,57,61),(0x18c1801037bb6805b8e,58,58),(0xeea95992db60b16816,58,59),(0x9bd4c4c7a7bdb1c06c,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2e270b53ae8d0e1df8,![1,-1,1,-1,2,-2,-1,4,0,0,-2,2,-2]),(0x28ffc08c79c9934c08,![2,0,0,3,-1,0,-1,3,1,-4,1,-2,1]),(0xa9be8c16e8dfbe2c0,![1,-1,-1,4,1,4,-3,-1,-1,2,-1,0,-2])]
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
theorem conclusion : AffineWireTree.Solves t15381 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15381

namespace W113Vega13.C00.N15383
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15383
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15383.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x79038905407d818,0x110101000120,[.raw 2 0x35ddfdf 12 0x13402013b013a012b022208]⟩,⟨2,0x15001eb5a62f69e,0x120101011000,[.raw 2 0x37ddd7f 10 0x13802012b0222020206]⟩,⟨2,0x7f3aef2547078a,0x110101012000,[.raw 2 0x35dddff 8 0x138020139020004]⟩,⟨2,0x81c9fff44ae208,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013902]⟩,⟨2,0x6b58a4e98f50f6,0x100102111100,[.raw 2 0x37df55f 10 0x1390136012c06012b02]⟩,⟨2,0x33d50c5a61fe0c4,0x120100111100,[.raw 2 0x37df55f 10 0x1380222020206012b02]⟩,⟨2,0x145816b4f211650,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013602]⟩,⟨2,0x2ad91714c8255ce,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0x1ae872fce2c4d7e,0x1001010102111,[.raw 2 0x1f777d5 8 0x139020004013802]⟩,⟨2,0x5a8ecf4fa3c0e36,0x210101011000,[.raw 2 0x3dddd7f 8 0x138020137020004]⟩,⟨2,0xda40207e92f08,0x1001010111021,[.raw 2 0x1f7757d 12 0x13b013a012b022208013402]⟩,⟨2,0x13f55485272f240,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13a0133012b06012d02]⟩,⟨2,0x2027e6fd6f1376,0x11011002011,[.raw 2 0x3d75ff5 10 0x13c0136012b06013a02]⟩,⟨2,0x7cc7f203440364,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,0x1efefa95a736d8,0x110012000110,[.raw 2 0x35f7fd7 12 0x12f02013a0133012b020008]⟩,⟨2,0x14849eaed683d08,0x1110012000111,[.raw 2 0x15f7fd5 10 0x13a012d012b06013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15383.length) := [(0xd0c388fc4496ce,0,41),(0x55fecde866c014,13,54),(0xafa38e9a48ccfa0,13,58),(0xecd485565596ae4,13,59),(0x5732f50025232e4,14,29),(0x90d199ab81bd64a,14,43),(0x1278be4f5aaf1fc,14,53),(0x1d8bd18e273b3ab4,14,61),(0x636d0c86626f9ee,15,60),(0x2918286cf8084b6,15,61),(0x22c4464ac8a615e,16,58),(0x4d23d7eab847574,17,29),(0x1bf902f112c276d8,17,34),(0x19fe80ff30b7ca0,17,56),(0xe51b486006a640,18,24),(0x2cf7675dd4dbcc,18,25),(0x26d7cafe6df5a70,18,46),(0x262cd2e7692960a,18,56),(0x54d63cb42a8b38,19,56),(0x7b91782dcc8008c,21,43),(0x2e5a94aea0f5814,22,22),(0x27abd1c7865dbe,22,61),(0x6ca68de919fb2e0,23,34),(0x1e4e272997fe50c,24,29),(0x26ce292246dbef8,24,34),(0x7f30b5af9b8392,24,42),(0x8021e461e3d38a8,24,49),(0x29decf57746812,24,50),(0xa88c0eddcabeb40,24,52),(0x9b8a46f06ef535e,24,61),(0x883d5f189e600,25,25),(0xbe08c9f757357c,25,51),(0x10cc26df316da38,26,26),(0x90254551c39ac9e,26,55),(0xa5c7e60b73efd08,26,58),(0x3c38767c8abfac6,26,60),(0x7fcd6f849a2c778,27,34),(0x399b3ca19e358a8,27,52),(0x1dd1cfebe1922a2,27,60),(0xeee13f4de83019c,28,34),(0x3848d6e3df6dbec,29,31),(0x20f4155bc379be4,29,32),(0x220192807bad724,29,33),(0xb160f2d08f68e1a,29,45),(0x551d811eb0b640,29,47),(0x4ef85035aee5030,29,58),(0x11ed6efaba55279c,31,34),(0x3933f1e9bf67fb8,31,53),(0x4a5ebd5ee019bb8,32,34),(0x11f8f86fe58ce9f4,32,36),(0xb802d68feef8c40,32,61),(0xbff5044439dc1e,33,60),(0xdc5a3052263c5ac,33,61),(0xb6bc9b04c6f98c,34,38),(0x394d760be8ec30,34,42),(0x169c7ed5be58b40a,36,44),(0x444b238f948227,38,43),(0x956498078473f5,39,56),(0x784f8492599dbe,40,43),(0xb395c399b66803,40,44),(0x5955a52271c205,40,51),(0xb54c36fd23de94,42,43),(0x14e6ba0548e7245,42,52),(0x97c5d2798cc0d74,43,44),(0x1235806514dfe98b,44,49),(0x1172e55c1254637,44,51),(0x1e32bda3b02aa14,46,46),(0x2e2ddbc662b5cf6,51,51),(0x98a69f7e6dff1ca,52,52),(0x3beb0e4177244d,52,61),(0x968186dafec7e57,53,54),(0x13b2b0a7a9d96bb6,53,61),(0x63773453440d3ee,55,58),(0x4326b128ceac276,57,58),(0x134c4de49ddeec0,58,58),(0x348ac5733f9302b,60,60)]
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
theorem conclusion : AffineWireTree.Solves t15383 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15383

namespace W113Vega13.C00.N15384
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15384.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x55908beb0e92360b1f6,0x110101000120,[.raw 2 0x35ddfdf 12 0x13402013b013a012b022208]⟩,⟨2,0x424bba0e6d9fb0c7bbe,0x110101021001,[.raw 2 0x35ddf7d 25 0x13602143d0a3a05390f3705350a2f0a240a22041906181915]⟩,⟨2,0x5c11e9755406cee245a,0x120101011000,[.raw 2 0x37ddd7f 25 0x13802053d053705350532052b1e22021802160415020e1915]⟩,⟨2,0xc08be97776d780d6782,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013902]⟩,⟨2,0x873bfe50df909e411b0,0x120100111100,[.raw 2 0x37df55f 10 0x1380222020206012b02]⟩,⟨2,0x13c558320690cd056460,0x1100100121100,[.raw 2 0x17df75f 32 0x13a0201c83d643b1935642f4b2d322b0229032832240196220a1d3218029319]⟩,⟨2,0x6d1167053f6d836ebfc,0x1102111000,[.raw 2 0x3f5f57f 10 0x13302013a012d012b06]⟩,⟨2,0x2ac79fd312f3cdfa788,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13a0133012b06012d02]⟩,⟨2,0x152a10a8bfea14eb0ee,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013a02]⟩,⟨2,0x2e64fe54b187f5f509a,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013a0133012d06]⟩,⟨2,0x74995d9d5a36a926a0,0x11011002011,[.raw 2 0x3d75ff5 10 0x13c0136012b06013a02]⟩,⟨2,0x1bbe36aeac806d46e2,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013602]⟩,⟨2,0xb6baf66efe3a3305634,0x1001010101120,[.raw 2 0x1f7775f 12 0x13902013d01370136022408]⟩,⟨2,0x674d5c0631f90b9054,0x1001010120110,[.raw 2 0x1f777d7 25 0x143d0a3a05390f3705350a2f0a240a22041906181915013602]⟩,⟨2,0xaebb4088729d92c2ab2,0x110012000110,[.raw 2 0x35f7fd7 12 0x12f02013a0133012b020008]⟩,⟨2,0x5a9ae3bac1b3316fdda,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013a0133012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15384.length) := [(0x21f50ec0e4ab6d4edc8c,0,13),(0x639e44b999ca60ee060,13,60),(0xa8b654e88f0fb1e89da,14,55),(0x145cfeec74b140a09ab6,14,58),(0x2d0870aafc0e734b004,16,24),(0x13b52c88ccfad82a2718,16,60),(0xbc4717b39052d2b6380,17,34),(0x33fa2fbbf6addddada4,18,18),(0x37dc31f9639bc837328,18,24),(0x19eff01bbe62d062f30c,18,49),(0x45412aa248101125b4a,18,58),(0x60bd6af139ab5ddbf88c,18,61),(0x1601596fdbfa2cf4fb4,19,56),(0x38716716561f97b37fc,20,43),(0xae45fece5f65a649ade,20,56),(0x2aa7bf3b2a8666a6ad4,21,34),(0x3f21b0292cc7db827314,21,36),(0x856a6e771199d91f59a,21,56),(0x4c8441b92f34d32785c8,22,34),(0x815cd8b4a172c36cd48,22,56),(0x31d0851803a47bb212b4,23,34),(0x1c63ded4c3771a0afa2c,23,36),(0x222678bf92120320df64,23,56),(0x60c3c07ff23c82232d80,24,34),(0x31669dbc0e05ea90b10,24,36),(0x4031d7099a98194c10,24,42),(0x227328deeeadd275dee0,24,43),(0x30d547a6f7c232f9c46,24,46),(0x4172b5827015edf2da96,24,49),(0x66ba3a04cb6641fcdbe,24,52),(0x1cc037abe75cfd1c5d52,24,55),(0x11b1e2594fbe00d1ddac,25,36),(0x2d2b0ed802aadfc24ae,26,56),(0x10f8dc1ec4510e6e87e6,26,60),(0xd0efac491e7baef894,27,29),(0x1279aae5f54898b50714,27,36),(0x1656d47779fbb2ebabf0,27,52),(0xb800bd2e34d7f5bb75a,28,56),(0x61562e3c3029bd79048,29,29),(0x27db6000b51b0b9f510c,29,36),(0x76368ce389351078da,29,40),(0x152ba9b181d3a2169e,29,42),(0x2dc6cfb1ec6494804cb4,29,47),(0x1b280cf2578495e433ca,29,49),(0x8df805ed954cae3a71e,29,55),(0x1b9ef91fabace0296f6,29,60),(0x233cc861c9b421a02296,31,53),(0x4a6f55506998c502306,31,58),(0x5634f8680fdb2a6a8988,32,36),(0x1a7e15a8cacb0092eec8,32,60),(0x4a8169bc3b9599a1c0f0,33,34),(0x19fe3f080e1a6f52a494,33,36),(0x2f750737fa1ab9f88408,33,56),(0xf30e1fa847276069362c,34,51),(0xde4118870ce09ed9a58,36,44),(0x722fad92c6ace0ca4384,36,61),(0x3120e2febdbe47661b,39,60),(0x2f2b9a108afe618a760,40,43),(0xb575cdc8160c55cf9c,40,52),(0x26268326e01448c00c5,41,43),(0x359797499e7e50c9976,41,60),(0x6a0fb370d0fe8233bf4,43,43),(0x11eec37e572ba45baf9,43,51),(0x47a8e9d5090ecfe59b8d,43,61),(0x52e054e71eee9ad296cf,48,55),(0xa43c1e2a4e8ebb642dc,50,55),(0x3163bce4cd02b0c64515,53,55),(0x61158ddbc69b8a4cf96,54,59),(0x369ae2676b637e7f7962,55,61),(0x2b200d36cfdb25ed161f,57,57),(0x62c4ce99109cf34aeb5d,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1deeedaa974df23d26c,![0,1,1,-2,1,1,1,-4,1,1,-4,2,-1]),(0xdae066094da73295bbc,![4,-1,-1,-1,1,0,0,-1,0,0,1,1,1]),(0xa1329f087f4057d78ec,![0,2,-1,-2,4,-3,-2,3,0,0,-2,2,-2]),(0xa66222c8f06e133c2b0,![1,-1,3,-2,-3,1,0,1,0,0,1,4,-3])]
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
theorem conclusion : AffineWireTree.Solves t15384 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15384

namespace W113Vega13.C00.N15387
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15387
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15387.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x215f2,0x110101021000,[.raw 2 0x35ddf7f 23 0x13802053c053b053a0534052c0a22061a021902180f13]⟩,⟨2,23731,0x120101011000,[.raw 2 0x37ddd7f 23 0x13802053c053b053a05341422021a0218021604151413]⟩,⟨2,25723,0x110101012000,[.raw 2 0x35dddff 8 0x138020139020004]⟩,⟨2,0x28fd4,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013902]⟩,⟨2,37882,0x1100102111100,[.raw 2 0x17df55f 10 0x131020c020206013a02]⟩,⟨2,0x1977c,0x1100120111100,[.raw 2 0x17df55f 10 0x1370135013106013a02]⟩,⟨2,72772,0x11021000011,[.raw 2 0x3d7dff5 10 0x13a0201370135013106]⟩,⟨2,0x2a259,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0x1ec72,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013602]⟩,⟨2,0x1a988,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,23359,0x1110210000111,[.raw 2 0x15f7fd5 8 0x13c022404013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15387.length) := [(6800,0,0),(13477,0,1),(13608,0,2),(13572,0,3),(13489,0,4),(13249,0,5),(13424,0,6),(13741,0,7),(13446,0,8),(13257,0,9),(13760,0,10),(13452,0,11),(13683,0,12),(0xfefbd,0,26),(0x397f9,0,29),(0x10facb,0,45),(0x1c5307,0,47),(6373,1,1),(13370,1,2),(13476,1,3),(12639,1,4),(14413,1,5),(13454,1,6),(13169,1,7),(13539,1,8),(13577,1,9),(14131,1,10),(13337,1,11),(13338,1,12),(0x553bf,1,24),(6861,2,2),(13659,2,3),(13368,2,4),(13221,2,5),(13356,2,6),(13883,2,7),(13442,2,8),(13095,2,9),(13974,2,10),(13383,2,11),(13853,2,12),(0x58f049,2,36),(0x2f392,2,55),(6781,3,3),(13420,3,4),(13262,3,5),(13440,3,6),(13770,3,7),(13461,3,8),(13254,3,9),(13803,3,10),(13444,3,11),(13685,3,12),(6191,4,4),(14596,4,5),(13536,4,6),(13127,4,7),(13537,4,8),(13630,4,9),(14266,4,10),(13274,4,11),(13291,4,12),(6707,5,5),(13787,5,6),(12958,5,7),(13638,5,8),(14293,5,9),(11848,5,10),(13934,5,11),(13044,5,12),(6787,6,6),(13225,6,7),(13573,6,8),(13725,6,9),(13278,6,10),(13583,6,11),(13284,6,12),(7130,7,7),(13362,7,8),(12693,7,9),(14579,7,10),(13228,7,11),(14114,7,12),(6763,8,8),(13657,8,9),(13332,8,10),(13544,8,11),(13384,8,12),(7149,9,9),(12672,9,10),(13710,9,11),(12897,9,12),(6855,10,10),(13485,10,11),(14213,10,12),(6747,11,11),(13327,11,12),(0xa89ea,11,52),(6987,12,12),(0x3b5e5,12,18),(0x59fd2,12,24),(0x1eb944,12,56),(0x4363a,14,34),(0x2a074,14,59),(0x27227,18,26),(0x1d8d3,18,29),(0x18c295,18,34),(0x59ebf,18,35),(0x902ba,18,59),(0x4b177,22,34),(0x6edf0,24,34),(0x3b3ed,24,35),(84716,24,36),(0x1ce3b,24,43),(86247,24,47),(0xc37ba,24,49),(0x48dc7,24,55),(0x341ed,24,57),(0x1110a2,26,36),(0x11488d,26,55),(22967,26,60),(76287,27,52),(0x6a104,29,49),(0x19f85,29,55),(0x6fdc0,29,57),(0x5737d,31,34),(0x641fe,33,36),(0x72a708,34,36),(26504,34,39),(2905,34,40),(0x2fc610,34,56),(0x37e7ca,34,57),(0x3143e,34,58),(0x753ea,35,59),(0x64c47,35,60),(0xe8633,36,44),(0xe9b81,36,52),(0x236f76,36,53),(0x174f05,36,56),(0x2a447f,36,58),(28781,40,52),(5775,42,52),(12135,42,58),(0xe2735,44,50),(56174,44,54),(0xe3bec,44,56),(0x7d13f,44,58),(20949,46,56),(90701,46,57),(0x5465e,47,50),(0x208018,48,56),(0x23cdc,48,60),(0x1984eb,49,59),(22282,50,60),(47090,51,55),(0x2afe60,52,55),(0x7ee4c,52,58),(0x4b79c,52,60),(0x22c1f,53,55),(0x767d3,53,56),(0xe0b72,53,60),(0x182374,56,57),(0x87e77,57,57),(0x51b85,57,60),(0x10ddc7,58,58),(0xd2f16,58,59),(0x3a801,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(85467,![0,3,0,0,4,-4,0,1,0,0,-3,1,0]),(199,![0,34,3,0,40,-36,2,10,-1,1,-33,9,4]),(0x26c73,![1,-2,1,-1,1,0,-2,3,-1,0,0,3,-4]),(106,![11,-5,19,12,-6,-36,-12,38,-7,-37,40,-10,28])]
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
theorem conclusion : AffineWireTree.Solves t15387 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15387

namespace W113Vega13.C00.N15388
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15388
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15388.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x29f918f1db7891f11faf65c,0x1100102111100,[.raw 2 0x17df55f 10 0x131020c020206013a02]⟩,⟨2,0x105e357d0519b940ce747b8c,0x110101021000,[.raw 2 0x35ddf7f 21 0x138020a3b0a3a05370534052c0a22081a02180f11]⟩,⟨2,0xde14adc1453193dd02ef180,0x120101011000,[.raw 2 0x37ddd7f 23 0x13802053b053a05341422021a021802160215020e0f13]⟩,⟨2,0xa869cefc02805ecb8780b0,0x110101012000,[.raw 2 0x35dddff 8 0x138020139020004]⟩,⟨2,0xf2e281155df36bdfd49c02a,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013902]⟩,⟨2,0x174beecc21f0c17c41052956,0x1000120111100,[.raw 2 0x1fdf55f 14 0x13c0137013506013a0137013606]⟩,⟨2,0x1696254c2e7bcd5f776b32c,0x1100120111100,[.raw 2 0x17df55f 10 0x1370135013106013a02]⟩,⟨2,0xa61994927c0b6a77cd7db6c,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0x2131f5d9d2bc9ed300e7d48,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0x12a6f55f670af4fc70843fb0,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013602]⟩,⟨2,0x4fd90c3dc1f17c8c7cd9620,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0x84d5e887e763e5df93d51f2,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,0x14ad06da41ced5d6f0495f4,0x21011000011,[.raw 2 0x3f75ff5 10 0x13a02012e0222020206]⟩,⟨2,0x12fe1f0c2fe57b1701ffb372,0x111021000011,[.raw 2 0x357dff5 14 0x13a0137013606013c0137013506]⟩,⟨2,0x8733984de22a7b31a34c35a,0x1001102111001,[.raw 2 0x1f5f57d 23 0x53c053b05330532052b021a0218021604120f13012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15388.length) := [(0x163a385f95d194873771bcac,0,13),(0x56874362818aa284f8ac820,14,29),(0x14113934a6abd2a89cf99a1e,14,50),(0x21ecdb5c63e90975c0ab6d96,14,55),(0xd12ede1f2cd896edbe3be0,16,26),(0x19f52b5ddc2919cd2c9b78e,16,53),(0x16c80a06cdb40c9937aabe3e,16,56),(0xcfc4c87242cc5623fc891a2,16,57),(0x8565a06e3532d943ea9e62e,16,60),(0x4ebfd0b673eeaaa7c77d7c4,18,24),(0x13a64e5159a4240fb56b3010,18,26),(0x14ec570fa3ca485f91621290,18,29),(0x2e066c8c361c42465a65aa88,18,34),(0xd9b68c6b1beadc18ab82c8bc,18,35),(0x15342e498ffd6107f695c24,18,47),(0x13b99b9cf2f8e3c13e9eb284,18,52),(0xc4dcdc34e01806521b22dc,18,53),(0x6afc48757d9f63902ee1b22,18,58),(0x374e17e01f01565cfbc58edc,18,59),(0x56b85e18319c5761d6a1404,18,60),(0xbc064aed5b8cdcc9d1654b4,19,24),(0x1d6a79e89949bb39262b5060,20,57),(0x8ecd80407c6a7d79d21ab12,20,60),(0xadb49dc88da2c43a585a01e,22,56),(0x868839a2f7f2ec711d3d396,22,57),(0x1dc69ce9c1ca25907faf0704,23,34),(0x261752cbe5a7ea37034bb438,23,59),(0xbffab6ec6aed3e61ffd4344,24,26),(0x547d130c36d9d9e6669fd1ac,24,34),(0x8af0316d19269ebf0dcc65b8,24,36),(0x6658ff5c4f1ecb09bf045f2,24,49),(0x655d355838ccef5a3a36658,24,55),(0x42fbbcfe215588c6850396bc,24,57),(0x56c759836d6b4ea414163d22,24,60),(0x108baeab0d22e3e2a6b4f806,25,58),(0x9ef4e8c7288d3e3295b8a538,26,36),(0x3a0855bf1063becb9263488,26,46),(0x431ec16111d16dd946b9450c,26,55),(0x78f1fdaf50898f1c891b3b4,29,31),(0x1c6682c93ed8e10037d9fc98,29,36),(0x8d526bc6315791ba112202c,29,45),(0x33c6fc952f9be5228fb97aaa,29,55),(0x2e73f83412e446da8908e7c2,29,57),(0x8f48200ae9a6ebade3ab5a94,29,60),(0x3893bff3fe8b251f2ec9ff64,31,34),(0xe3817fa14cc723a392ff35e,31,53),(0x17751ddcd7934dc9217885b4,31,59),(0x8a00b1359961304f0daba8e4,32,36),(0x14c906b08e0d23d2f86a4ce8,32,56),(0x5780fe2d5483a2e40daa600c,33,36),(0x25f68463649988aa7be30890,33,55),(0x5cfe97b2baebb462509d45a,33,56),(0x1aeb22627119c6abbdb5efd8,33,59),(0xce0f36ffaffd3d0d4d73b50,34,39),(0xd2d4aed684ee77f422e5482,34,46),(0xb99cd7574c96aa820718316,34,57),(0x8dcab13032063604fb609c,36,38),(0x56e9f076d1c73dcb12efa9,40,50),(0x27574de542fe61b0d7555e1,40,52),(0x3e09e4e84818b92e726dc7,40,59),(0x65e4f7e909addfadea1c993,42,52),(0x295f9a7dca1bac8e2ab508b,42,58),(0x1e969f6d0cc626e53f0b0fb,43,55),(0x1dd5ea5991bc50516462524c,44,52),(0x2f50577454ee4d179c653b20,45,58),(0x585df049694507f580e0ed29,47,50),(0xe326ac58942655aa60274f5,49,52),(0x7fb99bbe0d2fd4628b9ef47,50,56),(0x17649041aaf24d0c79db563d,52,55),(0x24720a76dccd7b01b0a81f80,53,54),(0x78751304adca357282e3092,55,58),(0x19009b44a24652a41454fa3c,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2dc30e4c2eba2bc677646c,![12,-7,-13,37,7,14,-1,-27,8,-5,7,4,-40]),(0x31b3b80f7cce04d011452d0,![4,0,1,-1,2,-2,-1,3,1,-1,-2,1,-4]),(0x280a0dd30676283dfd7254,![5,-14,9,18,7,28,-40,0,20,-39,15,-13,8]),(0x22f1ffa3175d929dd93ddc,![4,-40,-5,-17,-40,24,21,17,-7,-2,18,3,-20])]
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
theorem conclusion : AffineWireTree.Solves t15388 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15388

namespace W113Vega13.C00.N15390
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15390
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15390.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,40464,0x1100102111100,[.raw 2 0x17df55f 10 0x131020c020206013a02]⟩,⟨2,0x1d51c,0x120101011000,[.raw 2 0x37ddd7f 10 0x13802012b0222020206]⟩,⟨2,0x444ae,0x110101012000,[.raw 2 0x35dddff 8 0x138020139020004]⟩,⟨2,0x29f61,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,31720,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,56324,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013602]⟩,⟨2,2567,0x1001012100111,[.raw 2 0x1f777d5 12 0x139012c012b020008013802]⟩,⟨2,28357,0x1021010100111,[.raw 2 0x1f777d5 10 0x12b0222020206013802]⟩,⟨2,23762,0x11021000011,[.raw 2 0x3d7dff5 10 0x13a0201370135013106]⟩,⟨2,0x24bdf,0x1100120111100,[.raw 2 0x17df55f 10 0x1370135013106013a02]⟩,⟨2,27073,0x1110210000111,[.raw 2 0x15f7fd5 8 0x13c022404013302]⟩,⟨2,67547,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15390.length) := [(9963,0,0),(20805,0,1),(20166,0,2),(19708,0,3),(19729,0,4),(21846,0,5),(20271,0,6),(19979,0,7),(19837,0,8),(21665,0,9),(19276,0,10),(19224,0,11),(22128,0,12),(0x7f355,0,24),(0x236cd4,0,56),(0x1057f1,0,58),(0x351b96,0,60),(9948,1,1),(20742,1,2),(20342,1,3),(20351,1,4),(20957,1,5),(20633,1,6),(20151,1,7),(19725,1,8),(20241,1,9),(20027,1,10),(20505,1,11),(20914,1,12),(10468,2,2),(20974,2,3),(20869,2,4),(20140,2,5),(20391,2,6),(20005,2,7),(20140,2,8),(20281,2,9),(19527,2,10),(20943,2,11),(20749,2,12),(0x379ae5,2,36),(0x3c1099,2,56),(0x3680ed,2,60),(10052,3,3),(21317,3,4),(20357,3,5),(21380,3,6),(19415,3,7),(20083,3,8),(20014,3,9),(18961,3,10),(21787,3,11),(21019,3,12),(10072,4,4),(20458,4,5),(20489,4,6),(19652,4,7),(20161,4,8),(20168,4,9),(20522,4,10),(20640,4,11),(21143,4,12),(9837,5,5),(19218,5,6),(21671,5,7),(20116,5,8),(21323,5,9),(20178,5,10),(19303,5,11),(21112,5,12),(9994,6,6),(20204,6,7),(21181,6,8),(19877,6,9),(21256,6,10),(20399,6,11),(19432,6,12),(10468,7,7),(19610,7,8),(20887,7,9),(19986,7,10),(19930,7,11),(20828,7,12),(10504,8,8),(19565,8,9),(21415,8,10),(20739,8,11),(19477,8,12),(10591,9,9),(19713,9,10),(19251,9,11),(21320,9,12),(10371,10,10),(20976,10,11),(18325,10,12),(10837,11,11),(19439,11,12),(0xd4bd5,11,44),(0xb19e7,11,52),(10627,12,12),(69795,12,29),(0x46ff8,12,46),(0x3ac5b,12,55),(0x7e5ac,12,56),(0xf0014,12,57),(0x321a2,18,26),(0x2802e,18,29),(0x239347,18,34),(0x35339,18,44),(0x5c927,18,46),(0x1b7d8,18,53),(0x513a9,18,56),(0x983dd,24,35),(0x79049,24,49),(69533,24,54),(38902,24,58),(0x40a22,24,59),(0x30919,26,36),(0x7bd35,26,55),(0x263bd,26,56),(0xef2bb,29,36),(0x6bf7b,29,49),(0x352c5,29,55),(0x44031,29,57),(0x5d5b8,31,34),(0xcaca4,33,36),(0x5e244,33,56),(0x2289bb,34,36),(0x9e05a,34,48),(0x75ffc,34,53),(0x874c3,34,54),(0x3a7e22,34,57),(0x2ae5b1,34,59),(0x1a7db0,34,60),(0x4f5fb7,35,36),(20907,35,56),(50246,35,60),(0xcfa64,36,44),(0xd2d87,36,51),(0x2262b,36,52),(0x5677f0,36,53),(43251,40,52),(28900,42,52),(19616,43,59),(1021,44,50),(0xb27c6,44,52),(11093,44,54),(0x2e8d9,44,60),(0x2f42d,45,52),(12259,47,52),(44800,49,52),(0x8cffc,50,58),(89817,51,60),(0x18c644,52,55),(0x17ded3,52,59),(0x1e7ed2,53,55),(73335,53,58),(0xd60a6,53,59),(0x21c37,54,60),(0x69168,58,58),(0xe4a11,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(668,![0,33,4,0,36,-36,-10,14,8,8,-40,20,-8]),(750,![2,-11,-9,-16,-4,1,-12,40,-11,-11,10,12,-33]),(1743,![19,3,5,14,-7,-40,-13,16,2,2,35,-5,23]),(72098,![1,-2,-3,-3,-3,2,1,0,1,1,4,-4,-1]),(60,![6,-20,-27,-30,-30,18,6,0,14,5,40,-35,-14]),(339,![18,-24,0,-40,14,6,24,9,-15,-11,-13,24,-4]),(590,![40,-6,0,19,11,-12,-24,32,-3,-12,8,-4,-39]),(11918,![1,-2,0,0,0,-1,-2,0,-2,2,4,4,2]),(1143,![34,8,0,-9,-5,29,-22,23,-28,34,-31,-34,40])]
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
theorem conclusion : AffineWireTree.Solves t15390 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15390

namespace W113Vega13.C00.N15391
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15391
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15391.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2813ed8f949602,0x1100102111100,[.raw 2 0x17df55f 10 0x131020c020206013a02]⟩,⟨2,0xdcf4f71ad3e6ce,0x120101011000,[.raw 2 0x37ddd7f 10 0x13802012b0222020206]⟩,⟨2,0x2f23c71914d294,0x110101012000,[.raw 2 0x35dddff 8 0x138020139020004]⟩,⟨2,0x822119e43d2974,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013902]⟩,⟨2,0x8f7aefd05f7a40,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0xf89b4fcfe50420,0x1000120111100,[.raw 2 0x1fdf55f 14 0x13c0137013506013a0137013606]⟩,⟨2,0x9192d0b9ee0d0,0x1100120111100,[.raw 2 0x17df55f 10 0x1370135013106013a02]⟩,⟨2,0xe0dac9918d076,0x1120100111100,[.raw 2 0x17df55f 10 0x12e0222020206013a02]⟩,⟨2,0x1161f970af8e9c,0x21011000011,[.raw 2 0x3f75ff5 10 0x13a02012e0222020206]⟩,⟨2,0x821f066b1ebb6,0x11012000011,[.raw 2 0x3d77ff5 10 0x13a020131020c020206]⟩,⟨2,0x8627a559d2e2ee,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013602]⟩,⟨2,0x58feb17e27cfc,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013102]⟩,⟨2,0x107417eaa56282,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,0xa4789aaa1a02bc,0x111021000011,[.raw 2 0x357dff5 14 0x13a0137013606013c0137013506]⟩,⟨2,0x1d0152261385fc,0x1001102111001,[.raw 2 0x1f5f57d 23 0xa3c052b021d0218021604120a0c0a020a000f13012f02]⟩,⟨2,0x2a72b55347fb38,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0x4bdf33d92ee008,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15391.length) := [(0x3d8115dadea18,0,24),(0x374272069bdabf0,0,29),(0x19e2e5899039e2,0,40),(0x13d22162b552700,12,19),(0x692350312fbad0,12,20),(0xc54ab8d88028d8,12,24),(0x1eb458d66f99072,12,46),(0x2284ad075ab4a18,12,57),(0x9dfd1ed231ad68,14,14),(0x2d204f5a476f8a4,14,50),(0x637732b39a069e,14,58),(0x46c35736faabee,16,52),(0x1d27e43f0a94878,17,34),(0xf4591f5fc1d7a4,18,29),(0x7bf99b1649e6454,18,35),(0x8c24c3f8f9b812,18,44),(0x14bb62b162d28b6,18,53),(0x12e13dc16f1ac4,18,56),(0x3214cc527f3392,18,58),(0x103f1776ca922c8,18,60),(0x1ea5c3604d4568,19,24),(0x79352c710f2624,20,60),(0x4e661b783d24b0,21,36),(0x52a05b8f0ba3aa0,22,34),(0x107ba4237209626,22,59),(0x5451c83755243c,24,26),(0x2951b78e3030aac,24,34),(0x1303f846bf0a8d8,24,36),(0x6f4af2d58067b8,24,50),(0x2ab3a6d22b517ca,24,57),(0x2b00186d9ffe6f0,24,60),(0x63b95f7b5ea0360,26,36),(0x2838675dd26fb38,26,46),(0x19753ec95fe6df2,26,55),(0x2c7fd5020ba5a6c,29,36),(0x855f2be41fdde,29,45),(0x552972249777c2,29,53),(0x3755363a2deae00,29,55),(0x115559e8324a0da,29,57),(0x5ca505a6c55f078,29,60),(0x4cffbf47f487f6c,31,34),(0x2885c05bbfceac,31,52),(0x69170cee69e1d4,32,34),(0x64a4d57819008c8,32,36),(0xe03dae9c12962,32,52),(0x1c925e34ec1d96,32,56),(0x258888c2c168f0,32,59),(0x647006c47c0caa,33,56),(0x3c621678e0264e,34,39),(0x1bcaa2ffa5927a6,34,59),(0x6c79b22830ce4c8,34,60),(0x1ffae87b29b8f72,36,44),(0xdd1879f6946856a,36,53),(0xf3f515022dc994,36,60),(0x1d4305d8211fcf,39,52),(0x6b5b899c1330f,40,50),(0x21f238dd7cb638,42,52),(0x180f050fc10bafc,44,56),(0x226c2b0cb93d2a,44,58),(0x53789ad176d409,45,56),(0xdfccd59d9ea0e1,45,58),(0x1071ab71f9021fa,46,46),(0x507fc8d5ae998,46,57),(0xf1eb74035eaf7e,47,52),(0x16b74f1a74d7900,49,52),(0x1acec2c142c288,49,56),(0x2b9d295b7b6d3b7,52,60),(0x760b8da50f414b,53,55),(0x3b4de7841db5fb,53,57),(0x279655eb94ab417,54,54),(0x15f183d9b87f9b4,54,56),(0x279b14a567d3ca0,58,58),(0x29af5d4df03f1a,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x88119af8286b08,![0,4,1,2,3,-2,-2,-1,1,1,-2,1,0])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t15391 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15391

namespace W113Vega13.C00.N15393
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15393
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15393.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x6ea3609118a35e08f3a6,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13902012d020904]⟩,⟨2,0x120a6415f1a955a56f06,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13902012b020b04]⟩,⟨2,0x49e3e67d6132b087520a,0x120101011001,[.raw 2 0x37ddd7d 14 0x136020139012f012b022202090a]⟩,⟨2,0x254a759c87343fe69d3c,0x1021010100110,[.raw 2 0x1f777d7 14 0x139012f012b022202090a013602]⟩,⟨2,0x8574d25455a9bc6d590,0x1110010200111,[.raw 2 0x15f7fd5 12 0x138012e012d022208013302]⟩,⟨2,0x358d5b65acbc05e1d3f6,0x1001102111000,[.raw 2 0x1f5f57f 23 0xf39053719330a2e0f2b02190214041202112813012d02]⟩,⟨2,0xfdd23b985d2632cabae,0x110012000111,[.raw 2 0x35f7fd5 23 0x12d020f39053719330a2e0f2b02190214041202112813]⟩,⟨2,0x232b24b462217c09f14a,0x1110012000111,[.raw 2 0x15f7fd5 10 0x138012e012d06013302]⟩,⟨2,0xbb0c84aa32e1fa55de8,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15393.length) := [(0x916de89954c44fc732bc,0,46),(0x96730183a0414704a224,1,3),(0xca0ced96e0eb42ba2268,1,24),(0x3ea75c5109ed7dca55d20,3,3),(0x221f56477deada672c158,3,24),(0x24523d3e05f8ad0257f40,3,29),(0x8a1a75301462cadae5fe,3,49),(0x22a4d7c9efc7946ef2d3c,3,51),(0x2b3174653249fc58acc,13,18),(0x3aa8a54ed73428f2066,13,57),(0xb45d9d491a8453fe9968,14,43),(0x32cd9da846f38715c1b2,14,52),(0x1ee5e86ef84091477698,18,25),(0x137b8c5ec17260250c728,18,35),(0xd5e107f3e944daf74ed0,18,47),(0x6cf108af8212d4fb8ae,18,49),(0x9a3b66859fbe368f7d74,20,34),(0xb720dbfe72e28201df8,20,47),(0x1aaf2097db930ce7661e,21,43),(0x2c0bd602e92a29c275a2,21,55),(0x8e5cf83acc57423391c0,22,36),(0xaaf74f3944911774e6dc,22,55),(0x146b9a1e3f98bc902be8c,23,34),(0x31a01fea32a3783eaad8,24,34),(0x6321f44fb5ff2ce52b44,24,36),(0x459d7a9224da841ba7ba,24,43),(0x43b7e878496b753e44e2,24,47),(0xfa8066799fee5efa4fa4,24,49),(0x5c6d69213394a360b908,24,57),(0x32c454673965adac978,25,43),(0x3716647d7efc5f35da2c,25,57),(0xae632faa4ae0f62edd7c,26,34),(0x1b1a343173595bb754c5c,26,36),(0xb0c7aa5e3ae7334a9eea,26,43),(0x935e5b5b066c32eb770e,26,46),(0x3c9b4a7e8ffe4f251d4e,26,57),(0x1faac80dcf13ae125a58,27,52),(0x26bf554b920135201044,28,34),(0x5946125cd2ee4b62122,28,55),(0x160a2329b8d811ca6f8a4,29,36),(0xabeafecd50197aeabc,29,40),(0x5ea30fa8832bb8bfb3de,29,43),(0x1713bf07ddb763b1f120c,29,49),(0x3457e5a5ca7eef5a948e,29,54),(0x7c3541531637e298f28,30,34),(0x5a7a1684314fc0820c5c,31,34),(0xd5cd5708847bfa16d840,31,47),(0xf131d01d41739ac17ae,31,52),(0x59ae01d2525ddce4bf20,32,36),(0x3b7d52266dafcaeacfb8,32,55),(0x17237b1870893b798623c,33,34),(0x13a79ed80ee1d189cac4,34,39),(0xce54a0ae4c5e55ebc88,34,40),(0x12426d439c4c69e2063d0,34,51),(0x5b09bea8ac2e14be0522a,36,47),(0x3a059bbcf3dc03cb27934,36,51),(0xd8d397e496f339304886,36,53),(0x1adb9b81044c23763ea60,36,54),(0x22be85ecb481548c072,38,43),(0x5997d7532c6d2f7ac44,40,56),(0x50b6f9484af9e02940,40,57),(0xbcfcd560db44f569a6b7,43,47),(0x1eb561c29ded08a27d6ad,43,51),(0xf9ba9b2b9713a02fe790,46,49),(0x5279d042518ab65b2a40,46,56),(0x130c250a21138d2c0dc4b,46,57),(0xa4473ba6158783e0865,47,52),(0x1b5b9fca812b68606fa9e,49,57),(0x52519d4a951648194522,50,55),(0x3a865097f608fd7c8648,51,55),(0xca404aa3b525333745e,52,52),(0x1737a1a4345491efd1d5,52,54),(0x683841ddb2697bf81f4,54,55),(0x1469e9901add054fe5067,55,56),(0xacd467fd06c7f3eb976a,55,57),(0xe0ce722d7f335078a30,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1daf0e5470b1941841e8,![4,-1,1,-2,1,-1,-1,3,2,-2,-1,-1,-2]),(0x2af1c8265aec581a0d74,![1,-2,-1,4,0,0,0,1,0,-4,2,-2,3]),(0x28d78c38df063b432d5e,![3,2,0,2,4,-2,-2,0,-1,-1,-2,1,3]),(0x230b8a90271e25700554,![0,0,2,-2,-2,0,0,1,2,1,1,-2,-4]),(0x15d288478f0c7ce781d0,![4,-2,-4,-2,4,1,1,-2,3,3,-4,-3,-1]),(0x10ee590285ba1d7cb0f2,![2,-1,-1,1,1,-1,-1,1,2,-4,3,-2,0])]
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
theorem conclusion : AffineWireTree.Solves t15393 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15393

namespace W113Vega13.C00.N15397
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15397
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15397.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x605fd,0x110101010002,[.raw 2 0x35dddff 8 0x13a020138020304]⟩,⟨2,18999,0x1001010101112,[.raw 2 0x1f77757 8 0x138020304013a02]⟩,⟨2,0x1e4af,0x1001210101110,[.raw 2 0x1f77757 12 0x13c013b0133020308013a02]⟩,⟨2,20542,0x100102111100,[.raw 2 0x37df55f 8 0x131020204012b02]⟩,⟨2,14529,0x1110012000111,[.raw 2 0x15f7fd5 10 0x138012e012d06013302]⟩,⟨2,73151,0x1110210000111,[.raw 2 0x15f7fd5 8 0x13c022404013302]⟩,⟨2,0x3819f,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201380133012e06]⟩,⟨2,0x1cf5d,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380133012e06012d02]⟩,⟨2,5539,0x100101211000,[.raw 2 0x37ddd7f 21 0x13102053c053b053a0a23021d0218041602150f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15397.length) := [(1583,0,0),(1390,0,1),(1006,0,2),(2504,0,3),(2670,0,4),(3619,0,5),(1329,0,6),(1812,0,7),(631,0,8),(3068,0,9),(1077,0,10),(1796,0,11),(3616,0,12),(1569,1,1),(2259,1,2),(999,1,3),(2450,1,4),(519,1,5),(2749,1,6),(1927,1,7),(3024,1,8),(1756,1,9),(2078,1,10),(2539,1,11),(1131,1,12),(0x3f026,1,24),(1351,2,2),(609,2,3),(1863,2,4),(1042,2,5),(2715,2,6),(1014,2,7),(2666,2,8),(2043,2,9),(2735,2,10),(3913,2,11),(790,2,12),(1034,3,3),(3188,3,4),(2497,3,5),(2373,3,6),(1249,3,7),(2894,3,8),(1119,3,9),(1838,3,10),(1819,3,11),(2187,3,12),(0x88ff9,3,22),(0x31c96,3,26),(0x6ccbd6,3,35),(0xfa22b,3,43),(0x249f4e,3,46),(0xed5cd,3,47),(0x1cd0d6,3,58),(1610,4,4),(2206,4,5),(1477,4,6),(2589,4,7),(1073,4,8),(2204,4,9),(739,4,10),(1584,4,11),(3575,4,12),(2319,5,5),(1026,5,6),(2524,5,7),(943,5,8),(2255,5,9),(1186,5,10),(823,5,11),(2332,5,12),(1146,6,6),(2567,6,7),(2865,6,8),(1432,6,9),(2656,6,10),(1581,6,11),(1524,6,12),(404,7,7),(1950,7,8),(2717,7,9),(1527,7,10),(2837,7,11),(2488,7,12),(1170,8,8),(2089,8,9),(2509,8,10),(1873,8,11),(2853,8,12),(993,9,9),(2143,9,10),(1824,9,11),(881,9,12),(1662,10,10),(2698,10,11),(1764,10,12),(1449,11,11),(970,11,12),(861,12,12),(12607,13,56),(0xebca3,14,34),(77099,18,26),(0x23913,18,29),(0x12bfdd,18,34),(23730,18,35),(12248,18,43),(0x9fabb,18,46),(0x2a642,18,47),(0x38af7,22,49),(0x496f2,22,55),(0x5a0ff,22,57),(0x71827,22,59),(0x131bfc,24,34),(0x24dc3,24,43),(0x2d9ec,24,46),(0xafcc5,24,47),(0x47261,24,49),(0x4f12a,24,52),(0x24a2a,24,54),(0x587c3,24,57),(3893,24,58),(0x65888,24,59),(0x3c020,26,31),(0xef370,26,55),(0x4c8aa,26,56),(0x2646a,26,57),(0x3de8b,26,59),(0x2dbec,26,60),(20347,29,31),(54613,29,49),(46146,29,55),(0x364cc,29,59),(0xe5785,31,34),(0x46846,31,46),(0xd3308,31,47),(0x8a043,31,58),(0x29ac4,34,49),(0x291056,34,52),(0x755c3,34,59),(0x76628,35,55),(0x70d37,35,59),(0x32c70,43,55),(0x76ed2,43,56),(0x127ac4,43,57),(0x4bb73,43,59),(24077,46,51),(0x149a4a,46,52),(0x1f1eac,46,56),(0x8ce2f,46,59),(0xd3cff,47,52),(0x24282b,47,56),(0x24f71,47,59),(0x10b293,47,60),(0x444c0,49,51),(0x90737,49,52),(0x882b5,49,58),(0x41873,51,55),(0xbff19,52,55),(0x209ea8,52,57),(0x16a9c7,52,58),(0xac391,52,59),(0x99242,55,58),(0x179a7a,57,58),(0xf472b,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(974,![2,31,2,-1,40,-33,7,9,0,-6,-31,4,11]),(875,![32,-10,10,1,10,-13,-23,38,23,-35,15,-27,-40]),(7,![18,-18,27,-5,15,3,-24,1,-30,5,-3,40,-6]),(364,![22,-24,-29,22,26,40,-9,0,-12,-10,-30,-23,21]),(960,![1,-16,-27,-40,23,7,16,-29,23,-11,-5,20,-29]),(770,![10,11,15,2,29,-24,17,16,-15,-13,-40,-1,5]),(32896,![2,-1,4,0,1,0,-4,1,0,-3,1,2,-3]),(1103,![15,-9,-7,40,5,-21,-8,8,12,-15,22,-20,34]),(2716,![40,-7,-20,-8,7,29,-25,14,-26,27,-13,-17,13])]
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
theorem conclusion : AffineWireTree.Solves t15397 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15397

namespace W113Vega13.C00.N15398
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15398
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15398.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x550199033495ea037d7603a,0x120101010001,[.raw 2 0x37dddfd 19 0x13a02053c0537052f052e021d021806160a0f]⟩,⟨2,0x193597a7a87d674a95dc6f8,0x110101010002,[.raw 2 0x35dddff 8 0x13a020138020304]⟩,⟨2,0x11070873c951c0709691df8,0x110201010001,[.raw 2 0x35fddfd 10 0x13a02013b0209020306]⟩,⟨2,0x3c5f3a7039e7544c40a57fc,0x110101020001,[.raw 2 0x35ddffd 21 0x13a02053c0537052f052e021d041a021802160a11]⟩,⟨2,0x3812f482f2d4fcfc7c2f7c0,0x1102111000,[.raw 2 0x3f5f57f 10 0x133020138012e012d06]⟩,⟨2,0x309173b23c2ebb0340b1e3c,0x110101211000,[.raw 2 0x35ddd7f 23 0xa3c0539052e0a230220021d021c0210020f1413013802]⟩,⟨2,0x1f339f5f794dbbfae09113c,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380133012e06012d02]⟩,⟨2,0x9a3677b1fee2ea5cf225a64,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13c0137013506013902]⟩,⟨2,0x178b16912215cd8465ce34,0x1001010200111,[.raw 2 0x1f77fd5 23 0x138020a3c0539052e0a230220021d021c0210020f1413]⟩,⟨2,0x7107640359f952b17d17782,0x1001010100112,[.raw 2 0x1f777d7 6 0x13802013602]⟩,⟨2,0x1f8de2326a0019d54c2c69c,0x1001010121110,[.raw 2 0x1f77757 21 0x53c0537052f052e021d041a021802160a11013a02]⟩,⟨2,0x77eec5b1d564fa6eae47c6,0x1021010101110,[.raw 2 0x1f77757 19 0x53c0537052f052e021d021806160a0f013a02]⟩,⟨2,0xe6551b6ce92ef4a0e15872,0x1101210001,[.raw 2 0x3f5ddfd 18 0x13a01380133060138012f012e022202030a]⟩,⟨2,0x4de8aa647c89ab8d49395a0,0x111021000011,[.raw 2 0x357dff5 10 0x13902013c0137013506]⟩,⟨2,0x59fdaca4a45739a0c40e46,0x100102110000,[.raw 2 0x37df5ff 23 0x13c013a013706053c052b022102180216040e0a030a0f]⟩,⟨2,0xd3e41b3b31ffd0a5ad68b4,0x100101210001,[.raw 2 0x37dddfd 23 0x13a0138013106053c0537052f052e021d021806160a0f]⟩,⟨2,0x167ab222cabb3780428d2e,0x100101211000,[.raw 2 0x37ddd7f 21 0x13102053a053805340a22021804160215020d0f11]⟩,⟨2,0x149fbded4614388fc401598,0x111012000011,[.raw 2 0x3577ff5 12 0x13902013c0138012e020208]⟩,⟨2,0xd16bb392f62b239f183b6e,0x1011010200111,[.raw 2 0x1d77fd5 21 0x53a053805340a22021804160215020d0f11013102]⟩,⟨2,0x3920ec18e645b125212c648,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201380133012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15398.length) := [(0x44c41098101b6c3387437a2,13,43),(0x57f2cafe23abe5edab1cfe,13,56),(0x44cb540d00f8537256a1708,14,43),(0x1adf4477b60bafc574c35a8,14,55),(0x36e5e263848da39373b643a,14,57),(0x3da8ed49131769070581468,14,60),(0x4406aa15d9e8e1ab47a748,15,34),(0x8953844315bce6524dd6b80,15,54),(0x67e0b6baff2a2e8b16f126c,15,58),(0x326598e8c3120a1cc63f1fc,15,59),(0x45750bbc19baf2c0d8ff0a4,16,22),(0x9a360ce55214c7fccb8c8d8,16,24),(0xa0e62a7515b3ac42ee1fec8,16,46),(0x371b8e293b83b2b33f14096,16,52),(0x384868b8d917e79c12c59a0,18,24),(0x7aa479ac1690e5e007e2488,18,26),(0xb8004933523faac0b5e95f0,18,29),(0xd3612c75331b5d361117b4,18,32),(0x39764287271f2159891afc98,18,35),(0x128da352cd95d2e269cbe658,18,46),(0x6e12d90d57ac2dc13435a28,18,47),(0x7bcaf85d4fb4ba173d9f402,18,60),(0x2104a603498bac3f2956144,19,24),(0x1010ace75963c21769041be,19,46),(0x549fca1f3472268cdf31bca,20,60),(0x8118667890a80bc914a261c,21,55),(0x3a5ae327277ea1dcb756dc,22,24),(0x34ed488c0108f852b13ba50,22,31),(0x25e0f63b6d26fe6237caae,22,40),(0x52970f979ba8945d9c5e624,22,59),(0x192d7c41e182102d23a2f08,24,25),(0x5094020af647106803b73c0,24,26),(0xee1986749d6bdac4c2b2b4c,24,34),(0x17054fc5812770336ce90,24,40),(0x1664c9ae35e4f741c1b6046a,24,59),(0x2228c38eaffeae351380fcea,24,60),(0x1d73be4aa7d5084c6bdac64,26,31),(0xfb05ecf9e5e5411728b66c8,26,56),(0x141703524fc990f9fef69e6a,26,59),(0x27a1a4f7d3b6acc8a6a61c4,27,47),(0x46178bb5ffa0f09eebb0a20,29,31),(0x4590a5d66949c2ce9327f36,29,46),(0x3bfa8003b2916a27aa41fca,29,49),(0xd9aaf1b20b47b371c840c54,29,59),(0x1b82e224788aea59d6744380,29,60),(0x5e2080b086100edf9dfbbf4,31,35),(0x1d8fb127e9fa73604d57f40,31,46),(0x8874af4452caed8af6ff2da,31,47),(0x57b280aadaa9aa33da6a91a,31,60),(0x19e7870a5d6bd9f104a2466e,32,59),(0xfb1a0b9ee70eb186dece58c,33,46),(0x370b7bde278e6b79b613a4a,33,54),(0x3f26e9ba4ded4b84eaca792,33,59),(0x48801209363c1809dfba66,34,40),(0x58959d28ec3b807cfd644d,39,52),(0x566509db2544df2a9f9660,40,46),(0x19afa9bcd61467f5a61e96,41,52),(0x1f244db1e10f4b44aa6bfd,42,52),(0x8ca8890118b0aad629c147,42,55),(0x5140db29a789342447789d5,43,43),(0xc28f9a309fb62025a194fc0,46,60),(0x1582377eba2b3aeecc84f1fb,47,50),(0xf4c52e3758fdc8600699214,47,56),(0x16e8101a26ec26a856b8dc59,52,55),(0x18717f6f42e190d14ef1c8f2,52,59),(0x6262df2a1af1c6061a534f,53,59),(0x70dc398d4893a6a742939e7,53,60),(0x27e92575c310bbf16295170,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x6af0909bc4cb5db14ab60,![1,3,7,27,-1,-5,-17,25,11,-29,11,1,-40]),(0x198c96c461e690ab1dc5ce0,![2,-1,0,-4,1,-2,1,-1,2,-3,2,-4,0]),(0x122bdcd323c397ffafa944,![8,27,8,0,40,-32,-16,4,4,-4,-23,12,16])]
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
theorem conclusion : AffineWireTree.Solves t15398 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15398

namespace W113Vega13.C00.N15400
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15400
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15400.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x666d8,0x110101010002,[.raw 2 0x35dddff 8 0x13a020138020304]⟩,⟨2,0x19c98,0x100102111100,[.raw 2 0x37df55f 8 0x131020204012b02]⟩,⟨2,33346,0x100101211000,[.raw 2 0x37ddd7f 21 0x13102053a053805340a22021804160215020d0f11]⟩,⟨2,32895,0x1001210101110,[.raw 2 0x1f77757 12 0x13c02380133012e08013a02]⟩,⟨2,96072,0x110210001110,[.raw 2 0x35f7f57 12 0x13c02013a02380133012e08]⟩,⟨2,30121,0x1110210000111,[.raw 2 0x15f7fd5 12 0x13c013a0238012e08013302]⟩,⟨2,0x369c8,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201380133012e06]⟩,⟨2,58710,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380133012e06012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15400.length) := [(22518,0,0),(44973,0,1),(45079,0,2),(44985,0,3),(45016,0,4),(44936,0,5),(45012,0,6),(45033,0,7),(44897,0,8),(44933,0,9),(44983,0,10),(44985,0,11),(44894,0,12),(22492,1,1),(44882,1,2),(44972,1,3),(44991,1,4),(44981,1,5),(44980,1,6),(44924,1,7),(45049,1,8),(45018,1,9),(44971,1,10),(44965,1,11),(45015,1,12),(22638,2,2),(45044,2,3),(45063,2,4),(44961,2,5),(44976,2,6),(45062,2,7),(44780,2,8),(44835,2,9),(44947,2,10),(44963,2,11),(44801,2,12),(22501,3,3),(45009,3,4),(45003,3,5),(44961,3,6),(44972,3,7),(44941,3,8),(44945,3,9),(44968,3,10),(44976,3,11),(44955,3,12),(0x6eeaf4,3,34),(0x272909,3,46),(0x16f215,3,47),(22509,4,4),(44958,4,5),(45009,4,6),(45033,4,7),(44930,4,8),(44945,4,9),(44954,4,10),(44994,4,11),(44956,4,12),(22522,5,5),(44949,5,6),(44971,5,7),(44999,5,8),(45008,5,9),(44982,5,10),(44946,5,11),(45024,5,12),(22502,6,6),(44992,6,7),(44981,6,8),(44960,6,9),(44978,6,10),(45009,6,11),(44941,6,12),(22489,7,7),(44926,7,8),(44923,7,9),(44961,7,10),(44993,7,11),(44903,7,12),(22574,8,8),(45063,8,9),(45003,8,10),(44998,8,11),(45083,8,12),(22531,9,9),(44997,9,10),(44969,9,11),(45086,9,12),(22500,10,10),(44983,10,11),(44978,10,12),(22509,11,11),(44958,11,12),(22553,12,12),(31004,14,59),(49469,15,52),(0x1defd,18,26),(0x1a8ebc,18,34),(0xb2870,18,46),(0x18d8d,18,47),(0xa0263,18,52),(0x9ef50,18,59),(0x4941c,24,34),(0x4c1a2,24,36),(20485,24,43),(22968,24,47),(0x40a68,24,52),(30562,24,56),(87831,24,57),(0x791dc,24,58),(0x1dbb5,24,60),(0x44647,26,31),(0x8b7b0,26,49),(0xd271c,26,55),(0x84bef,26,56),(63612,26,60),(0x3558a,28,52),(23230,29,31),(41681,29,36),(5287,29,47),(34863,29,52),(0x3c76c,29,58),(0x2bc54,31,34),(44331,31,46),(0x1de57,31,47),(77146,31,58),(71353,31,59),(0x17c374,34,36),(2719,34,39),(63306,34,49),(0xc0270,34,51),(0xceb62,34,52),(0x49d93b,34,56),(0x27f368,34,60),(0xec31c,35,60),(0x5f8c2,36,43),(0xc1399,36,46),(0x3a3e9,36,47),(0x3138bb,36,58),(0x79cf4,37,52),(0x9b13b,43,43),(0x46fc3,43,51),(0x9ac05,43,56),(0xb6fa8,43,58),(0xe4d8a,43,60),(0x2bab7,46,49),(0x64fe7,46,52),(0x18dd8a,46,56),(83950,46,60),(0x91512,47,48),(24730,47,51),(0x28ebb3,47,56),(0x24117f,47,60),(0x132e93,49,51),(0x112937,49,52),(0xc5dd7,49,53),(0x13fab0,49,58),(0x455f7,51,55),(0x4cc8a,51,56),(0x9cee6,51,60),(0xbb765,52,52),(0x18e7ce,52,55),(0x13c123,52,58),(0x150a8e,52,60),(0x6ddf5,53,56),(0x16f9c9,53,60),(0x181cfa,56,58),(0xd2d61,56,59),(0x11cd89,57,58),(0x9cf72,58,60),(0xc31bc,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(87718,![0,4,0,0,4,-4,0,1,0,0,-4,1,1]),(835,![16,-12,40,10,12,-3,3,14,-28,-23,-3,1,-25]),(40501,![0,1,-1,0,-1,-1,-1,4,1,-1,1,-1,-2])]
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
theorem conclusion : AffineWireTree.Solves t15400 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15400

namespace W113Vega13.C00.N15402
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15402
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15402.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1e5d18c29d4b112b10,0x110102000110,[.raw 2 0x35dffd7 10 0x13402013c0207020306]⟩,⟨2,0x1b086be4923a71919a,0x110101010002,[.raw 2 0x35dddff 8 0x13a020138020304]⟩,⟨2,0x16242132c52104c144,0x210101010001,[.raw 2 0x3ddddfd 8 0x13a020137020304]⟩,⟨2,0x15d69d1a88f72568e,0x110102001110,[.raw 2 0x35dff57 10 0x134020304013c020704]⟩,⟨2,0x9ff10f65bedf3ca20,0x1001010101112,[.raw 2 0x1f77757 8 0x138020304013a02]⟩,⟨2,0x6b33ca07956114a5a,0x1001012110001,[.raw 2 0x1f775fd 10 0x13c0207040134020304]⟩,⟨2,0x2337b15884a60008e,0x110110201110,[.raw 2 0x35d7f57 25 0x53b0a330f2f3222081f021e041d021a04180a102815013c02]⟩,⟨2,0xbfa74e2ff212ddedc,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380133012e06012d02]⟩,⟨2,0x4e897eb571771527a,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201380133012e06]⟩,⟨2,0x88e0070db418a0f70,0x1110012000111,[.raw 2 0x15f7fd5 10 0x138012e012d06013302]⟩,⟨2,0xe24d79d5722fbe608,0x1201101011001,[.raw 2 0x1f5dd7d 8 0x13d02012f022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15402.length) := [(0x6ec46d1c199c11dec,1,26),(0x20bffb6d6e3eebbc20,1,47),(0x15de2f6c11bd8acb37a,3,46),(0x20a29119fa24950ce0,13,56),(0x19cb3b434a1c8c1f44,13,61),(0x233c51dceca93c99f6,14,55),(0x31b9f503974e201e20,15,36),(0x1f96e4fd860a214c3c,16,47),(0x1b7f4e75592b655a76,16,59),(0x604d79cb53a5d9a6ac,18,34),(0x1b5e4448dd55981262,20,47),(0xfbae53d077182fac2,20,59),(0xd4b873fbadf28e15a,20,60),(0x1b6e79d57d96e4218,22,52),(0x10b51959521b53cde8,23,43),(0xb86c2c776366abcf0,24,24),(0x73701372e60b7683f0,24,36),(0x23c6540d3f532f0a6,24,40),(0x1a8191bbb7ce2ed438,24,49),(0x9d72b76d6508cf57e0,24,52),(0x20651839160c56ba1e,24,55),(0x39b0370b7847855a52,24,57),(0x19dacbf63632eaa348,24,58),(0x2859a20fc3dac72190,25,49),(0x1834709e1020990e98,26,26),(0x4470f9cb600d7dd10,26,29),(0x143c568f0e15388cb4,26,49),(0x5ea400fa74b4082c18,26,55),(0x556c810b202dedd79e,29,47),(0x2d30bcf5ee4c8f5b7e,29,49),(0x1b5636bd645a519752,29,55),(0x2d3c76302a89acbb88,29,56),(0x394b7528b53455e662,29,58),(0xcce77ff1c1dd19e5e,29,60),(0x26f30931555678b888,29,61),(0x9accf360f9f8edc1d8,31,34),(0x3fe3a883d81a560c6,31,43),(0x5cdfebd9258c2b8f0,31,46),(0x771c2ae95c808d37de,31,47),(0x1f23a91392a537eb6e,31,59),(0x2e595690dbd990a500,32,55),(0x1575e28b0296e3b592,34,39),(0x5291b7427f5ff70d6,34,40),(0x4aacb2b3f38a09f68,34,42),(0x31f89b1cefd80c60c,36,38),(0x18f1d1535494df3819c,36,47),(0xdad66f041cdcadecba,36,58),(0x106e622e9c681b012,36,59),(0x6e7c58524d308d406,36,60),(0x2d679c1f0c42b62c8,39,43),(0x1e613f2f2d9e069be,39,46),(0x38f73e99e825f8305,40,43),(0x2f4b82378b20f2ba4,40,51),(0x78f7eae646b94f78,40,57),(0x328bf2e3946da09ee8,43,43),(0x57f303f6b993a05090,46,49),(0x1409b628fbdcba4f58,46,51),(0xc821968d398b9061d1,46,56),(0x94efa3fad3c19b8dcd,46,61),(0x591fcaa7489515b751,47,55),(0x888aef971027ee3690,47,56),(0x76258e137b9cda5629,47,57),(0x4fc95542d16fa44943,47,61),(0x1d494792615896f15f,49,49),(0x211affcbd8b65e9b8d,49,51),(0x19173694563b733fb6,51,51),(0x391323550398dec0dc,51,57),(0x1099646b50718d39fb2,52,52),(0x11b51005850909ed99,52,55),(0xaf1f7299dc54b153bc,52,59),(0x129fc414d4efe2d020,52,60),(0x27901c9dfc2e55bb84,53,55),(0x28451dd7f997e1d4c3,53,61),(0x28f80f3edf3432b504,55,59),(0x59e4664a104bb55a73,55,60),(0x15a2555a757111a609,57,57),(0x74fdefd7708982bbf1,57,58),(0x1e45515a37f8aa7e3d,57,59),(0x8959b0fa18d3b858d8,57,60),(0x3471839b9d349649c,59,61),(0x210ab7a8a3096d7ee0,60,61)]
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
theorem conclusion : AffineWireTree.Solves t15402 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15402

namespace W113Vega13.C00.N15403
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15403
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15403.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xec23d7788ab77de4a,0x110102000110,[.raw 2 0x35dffd7 10 0x13402013c0207020306]⟩,⟨2,0x33f6d64513ae61190,0x110102001110,[.raw 2 0x35dff57 10 0x134020304013c020704]⟩,⟨2,0x5422deb130e07ffb8,0x120101010001,[.raw 2 0x37dddfd 29 0x13a02193d053c143b0a370534142e052b01270c1a021808160a144119]⟩,⟨2,0xfb03f94609283cef4,0x110101020001,[.raw 2 0x35ddffd 23 0x13a02053d0a370a330a2f0f2e021d0e1a021802141e13]⟩,⟨2,0x16a8974d3f612711ec,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380133012e06012d02]⟩,⟨2,0x43199ee6f6d17d5a0,0x1001010121110,[.raw 2 0x1f77757 23 0x53d0a370a330a2f0f2e021d0e1a021802141e13013a02]⟩,⟨2,0xc0274b8a4cdd2f8b8,0x121101010001,[.raw 2 0x375ddfd 14 0x13a020904013d0138012e020308]⟩,⟨2,0xf4422dd2424496ba,0x110110201110,[.raw 2 0x35d7f57 30 0x3c3d193b1e370a331e312822221f121d0a1c081a12182a10019119013c02]⟩,⟨2,0x69c636992751caeae,0x110112001110,[.raw 2 0x35d7f57 27 0x1933372f192e0127201f0a1d081a0c180a100a030a016e17013c02]⟩,⟨2,0x273abc93f3231c93a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x98a9abc32dfb44bb2,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201380133012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15403.length) := [(0x796513d5fafb5a5ca8,3,26),(0xbf2a2af71f2e92bd38,3,49),(0x3b492c6bc5142a89d8,11,26),(0x154397cc7c2429830,13,36),(0x39c61eb6e58f56596,13,53),(0x176e6f24e93e6e6c98,14,34),(0x11a64848c5144697f0,16,34),(0x36b41a9f6a6b4f36a,16,46),(0x22315bffd850a03d18,16,52),(0x2008a417966e079250,16,58),(0x29b66d45ab4d65a64,18,29),(0x1edf0567dfbaef8210,18,34),(0x69e323d7e68d901e94,18,46),(0x2c9a70ad5ef1889c46,18,49),(0x1d53c7edb5025a61a2,18,59),(0x2d85beafc610386c7c,18,61),(0x402c232cfdf7159f8,19,24),(0x97a56ee2548193d8c,22,34),(0xbf14ac6b619580cc2,22,59),(0x40eab20c1f7392c1c,24,29),(0x42061e9d91b3662c60,24,34),(0x15cdd2ba357a479274,24,36),(0x3c9f140d553abb98,24,40),(0xba025022c0b9b5e8,24,41),(0x366aa5d651d74be,24,42),(0x3db118b6b902cfd7c0,24,43),(0x465559d647d47b218a,24,49),(0x2c5749e3feda651b68,24,52),(0x30dbbc080c5979dec6,24,58),(0x63bf4258a055aaec,24,60),(0x9e023b715a4fdd01c,24,61),(0x1ad72ce08d7f282b28,26,29),(0x82d5c6b663233dc8ac,26,36),(0x92fe55caba0fb8d28,26,53),(0x5706e781e46db9d4bc,26,55),(0xa9e5e1b8966987f12,26,57),(0x3985c2cafe5e6eda80,29,47),(0x3adaa5cf23c1ce5c56,29,49),(0x1dda545e33eeb8da68,29,55),(0x20083387af4362f928,29,56),(0x6436aa0f04c6ba080,29,57),(0x6fb6b90246a74cab38,29,58),(0x27d48a778f6ffae20c,29,59),(0x59fa00a36adc701298,29,60),(0x2ab2be7cff14365d68,31,34),(0x7b958f6c56bff012c,31,46),(0x350fd06b775934d2fc,31,58),(0x810a5ff906f0b302a,34,39),(0x848557cd45f6072b8,34,40),(0xd722992be79ff74ac2,34,52),(0x7b5fe0b356ab34b66c,34,59),(0x2ce00e32f2f16dba14,36,46),(0xc2e07b074d1c087296,36,47),(0x375ccc7a513eaaa716,36,49),(0xc22b964b7fa63180a8,36,59),(0xfaebba25aae0fff0ee,36,61),(0xcf937997e86e51a6,39,52),(0x3ec1969f9c92e74d0b,43,57),(0x43277a3ade9940ea5b,43,59),(0x1b2ebb87013ed99187,46,46),(0x2d533d3a8f416dc55e,46,48),(0x2d58bbadfc4150aa55,46,52),(0x94d1cd681f796ddbe,46,55),(0x9e73ab0bc298aac971,47,57),(0x511b2bf8cc74fc27b4,49,56),(0x79e20d1d73f1620769,52,52),(0x2d01a8e2272a8f3a94,52,55),(0x5479ab6be3c9184cef,52,57),(0x1896160096998e9c0d,53,55),(0x11b720074a18411877,53,58),(0x4d838a458755dd84bb,54,61),(0x15a98d795fb155d1c5,55,56),(0x5e711191d8f437987c,55,60),(0x28e765069a04ba84ab,56,59),(0xd7d3f77eb3d2773f0,57,60),(0x3a1009bab144f70536,58,59),(0x1b324e3c0fd6720cfa,58,61),(0x7e1d6b6606340da3c,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x7b637a510eea3220,![17,-3,-40,-7,0,26,5,-12,-4,3,-7,-17,26]),(0xd23fe4cc824acf4,![13,-5,30,-40,17,28,-29,-39,-27,13,-18,16,-15])]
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
theorem conclusion : AffineWireTree.Solves t15403 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15403

namespace W113Vega13.C00.N15405
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15405
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15405.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x20648,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,9215,0x1110010002111,[.raw 2 0x15f7fd5 8 0x13b020c04013302]⟩,⟨2,55248,0x1011010200111,[.raw 2 0x1d77fd5 27 0x53805350534052b0a231422021d021802160215020e1417013102]⟩,⟨2,43995,0x110101011002,[.raw 2 0x35ddd7f 6 0x13602013802]⟩,⟨2,0x3dced,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013a02]⟩,⟨2,48961,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,64014,0x1001010102110,[.raw 2 0x1f777d7 6 0x13a02013602]⟩,⟨2,87025,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,81786,0x110010002111,[.raw 2 0x35f7fd5 8 0x13b020133020c04]⟩,⟨2,24753,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x309f7,0x100120111100,[.raw 2 0x37df55f 21 0xf3b05390a310a2c0a240a220818020d1411012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15405.length) := [(4757,0,0),(9370,0,1),(8723,0,2),(9007,0,3),(8767,0,4),(9327,0,5),(8616,0,6),(8926,0,7),(8487,0,8),(9611,0,9),(8601,0,10),(8789,0,11),(8887,0,12),(4256,1,1),(8435,1,2),(9287,1,3),(8829,1,4),(9392,1,5),(9159,1,6),(8918,1,7),(8333,1,8),(9173,1,9),(9171,1,10),(9031,1,11),(8747,1,12),(4319,2,2),(9388,2,3),(8831,2,4),(9204,2,5),(9280,2,6),(8780,2,7),(8758,2,8),(8913,2,9),(9231,2,10),(9236,2,11),(8598,2,12),(0x2541d1,2,36),(4168,3,3),(9343,3,4),(8401,3,5),(8673,3,6),(9218,3,7),(9401,3,8),(8534,3,9),(8777,3,10),(8728,3,11),(9516,3,12),(4453,4,4),(9166,4,5),(8881,4,6),(8800,4,7),(8766,4,8),(9255,4,9),(8865,4,10),(9149,4,11),(8631,4,12),(0x1971d6,4,59),(4361,5,5),(8665,5,6),(9090,5,7),(9083,5,8),(8826,5,9),(8642,5,10),(8720,5,11),(9411,5,12),(4474,6,6),(8935,6,7),(9339,6,8),(8647,6,9),(8926,6,10),(8887,6,11),(9081,6,12),(4468,7,7),(8812,7,8),(9299,7,9),(8992,7,10),(8895,7,11),(8700,7,12),(4439,8,8),(8754,8,9),(9339,8,10),(9203,8,11),(8583,8,12),(4524,9,9),(8771,9,10),(8565,9,11),(9412,9,12),(4505,10,10),(8856,10,11),(8929,10,12),(0xffc11,10,59),(4555,11,11),(9124,11,12),(4225,12,12),(64610,13,59),(85506,14,34),(0x3c979,15,59),(0x2b5f7,16,59),(0x1abed,18,29),(0x258ef,18,34),(43842,19,24),(0x65188,22,36),(58971,23,29),(0x20faa,24,24),(0x3f663,24,26),(7505,24,29),(0x3dae1,24,34),(0xf7553,24,36),(0x82f68,24,46),(0xfd64c,24,49),(0x577c0,24,52),(0x270ee,24,55),(51730,25,29),(85829,26,55),(0x38ef4,26,57),(49493,26,59),(0x101e9e,29,36),(1782,29,40),(0x66251,29,45),(43255,29,46),(0x13f359,29,49),(5070,29,53),(0x6b8bb,29,56),(0x3d63f,29,59),(0x1d65f,32,52),(0x142f7e,34,44),(0x2d2a0,34,49),(0x54ddc2,34,51),(0xe72e5,34,52),(78111,34,55),(0x3fb691,34,56),(0xdc3d0,34,58),(0x2fecc7,34,59),(0x9e467f,35,36),(40164,35,57),(0x1efbf2,36,52),(0x3bb93a,36,53),(28004,40,52),(97889,43,43),(0x77122,44,46),(0x72685,44,52),(0x38889,44,54),(0x181206,46,49),(91381,46,51),(0xd8c9d,46,52),(0x16a3de,46,56),(0x135c60,46,59),(0x1ff5d8,47,51),(0x177bdf,47,52),(0x39c3b7,47,56),(0xcc1c7,47,59),(0x65d05,49,52),(0xebaf3,49,54),(0x1aadb,52,52),(0x6d8ca,52,54),(0x9d51b,52,59),(0x736c3,53,55),(0x3bc39,53,56),(0x1246ec,53,57),(0x1bf6c,53,59),(0x27180,54,54),(0x4bf8f,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(8594,![0,3,0,1,3,-2,-2,-2,0,-1,-4,4,4]),(112,![25,25,17,-40,18,-22,-16,17,12,-15,-11,-20,36]),(1031,![40,-30,-24,-7,0,15,21,9,-31,-19,21,-10,15]),(37284,![2,1,2,-1,3,-1,-1,0,0,-2,-4,3,1]),(0x1d09d,![0,3,0,-2,-1,-2,-2,1,1,2,1,-1,4]),(335,![40,-2,-11,-21,-11,14,15,0,-21,-17,6,-13,18]),(1921,![2,7,11,5,20,14,-13,-22,-5,-5,-33,40,-1]),(0x1cfcf,![4,-4,-2,2,2,1,3,0,-2,-3,0,0,-2]),(1019,![40,15,-8,-12,11,5,-19,13,-18,21,-14,-17,16])]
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
theorem conclusion : AffineWireTree.Solves t15405 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15405

namespace W113Vega13.C00.N15409
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15409
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15409.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x4264a,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13c02013902]⟩,⟨2,42496,0x2100100111100,[.raw 2 0x37df55f 6 0x13c02012b02]⟩,⟨2,63069,0x110101011002,[.raw 2 0x35ddd7f 6 0x13602013802]⟩,⟨2,0x329f2,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013a02]⟩,⟨2,0x212bd,0x1001010102110,[.raw 2 0x1f777d7 6 0x13a02013602]⟩,⟨2,53632,0x101101211000,[.raw 2 0x375dd7f 14 0x131020904013d012f012b022208]⟩,⟨2,28036,0x1011010200111,[.raw 2 0x1d77fd5 23 0x53b05380535052f1422021d04160215020e1413013102]⟩,⟨2,0x2ad40,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,22183,0x211011000011,[.raw 2 0x3d75ff5 6 0x13902013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15409.length) := [(2663,0,0),(2337,0,1),(1572,0,2),(1791,0,3),(3225,0,4),(2914,0,5),(3679,0,6),(3755,0,7),(1278,0,8),(2692,0,9),(3080,0,10),(1888,0,11),(2392,0,12),(0x30738,0,47),(1082,1,1),(3861,1,2),(2974,1,3),(1455,1,4),(3241,1,5),(2179,1,6),(3158,1,7),(3305,1,8),(3046,1,9),(3486,1,10),(2386,1,11),(2549,1,12),(2282,2,2),(3815,2,3),(1930,2,4),(2218,2,5),(1280,2,6),(2715,2,7),(3720,2,8),(2309,2,9),(3119,2,10),(3139,2,11),(3408,2,12),(2085,3,3),(2194,3,4),(1769,3,5),(2102,3,6),(2310,3,7),(4327,3,8),(2179,3,9),(3721,3,10),(3465,3,11),(2951,3,12),(0x40c08,3,60),(1464,4,4),(3242,4,5),(3815,4,6),(2937,4,7),(2526,4,8),(3248,4,9),(2788,4,10),(2515,4,11),(2311,4,12),(1972,5,5),(3096,5,6),(2529,5,7),(1582,5,8),(3133,5,9),(1836,5,10),(2526,5,11),(2753,5,12),(2039,6,6),(2543,6,7),(1986,6,8),(2857,6,9),(2396,6,10),(2741,6,11),(2522,6,12),(1883,7,7),(2079,7,8),(2974,7,9),(2536,7,10),(2266,7,11),(2919,7,12),(2308,8,8),(2341,8,9),(3290,8,10),(3769,8,11),(3080,8,12),(1714,9,9),(1873,9,10),(2673,9,11),(2758,9,12),(1757,10,10),(3185,10,11),(3020,10,12),(1630,11,11),(2770,11,12),(0x9824f,11,54),(1463,12,12),(0x25dee,14,34),(0x82a2a,14,47),(67784,14,61),(23735,18,24),(639,18,26),(0x2b039,18,29),(0x4def8,18,34),(0x105d99,18,47),(0x5f9f2,18,61),(0x74df5,22,36),(0x4079a,22,60),(46081,22,62),(0x101776,24,34),(0xd5e80,24,36),(0x117a34,24,43),(0x134a93,24,49),(0x32be0,24,52),(0x4b84f,24,55),(0x2f8e5,24,56),(0x1d48f,24,57),(0x991da,24,62),(0x25b44,26,43),(0x28554,26,55),(0x6c6ed,26,56),(69192,26,58),(49151,26,62),(0xfa04c,29,36),(5827,29,40),(0xb06ec,29,43),(0xfe1d8,29,49),(0x8c493,29,56),(39554,29,57),(0x89022,29,62),(0xaa265,31,34),(0xb8e11,34,51),(0x4f86e,34,52),(0x2f12ff,34,58),(0x5d7576,35,36),(64036,35,55),(0x281ca,36,46),(0x58007d,36,47),(0xdece3,36,51),(0xace80,36,53),(0x113f3c,36,54),(0x506fae,36,61),(8499,40,47),(37230,40,54),(68011,40,61),(22946,42,47),(0x5168c,43,47),(0x6388d,43,53),(0xde051,46,49),(0x3fde7,46,55),(0x19896c,46,56),(0x18c619,46,58),(0x1235bc,46,61),(0x9df4a,46,62),(0x80323,47,56),(0x78dc4,47,57),(0x231079,47,62),(0xd907e,49,54),(0x31c8a,51,62),(0x58d9e,52,52),(0x1f421,53,56),(0x25893,53,57),(0x3679c,54,54),(0xc09d2,54,57),(0x147982,55,61),(95085,58,62),(0xbedbd,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(597,![1,40,-10,4,34,-27,-8,1,-6,-6,-27,13,18]),(51948,![0,1,2,2,-1,0,-4,0,1,1,1,3,-3]),(43461,![2,-2,-4,-2,3,3,1,-2,-1,2,-2,3,-3]),(16680,![0,2,-1,0,3,-4,-1,3,0,1,-3,1,2]),(596,![2,-19,9,0,-32,40,8,-26,-5,-14,33,-7,-17]),(1393,![8,13,-20,4,-9,-2,-13,0,25,31,4,-9,-40]),(305,![37,-13,-35,-35,18,22,27,12,-40,12,-16,-18,-9]),(2494,![40,3,4,10,-6,-24,-5,19,-3,-19,27,-9,0]),(2308,![1,-28,-36,19,28,-24,40,-30,23,-16,13,24,-9])]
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
theorem conclusion : AffineWireTree.Solves t15409 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15409

namespace W113Vega13.C00.N15410
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15410
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15410.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x13a894b489d1b795ff892efbb2b2,0x110102000110,[.raw 2 0x35dffd7 14 0x13402013e013a0139013501310a]⟩,⟨2,0x6dc77fad2993a5b8d50b914c2d8,0x110101011002,[.raw 2 0x35ddd7f 6 0x13602013802]⟩,⟨2,0x1500e7cbc47c4238fcb708258954,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013a02]⟩,⟨2,0x1abbacba70d0f684096e00fbf4c6,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13c02013902]⟩,⟨2,0x126fc97cec6a4cbbbde61a3bed1c,0x1001010102110,[.raw 2 0x1f777d7 6 0x13a02013602]⟩,⟨2,0x805b7549d3262ea7afc4972e2c2,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0x3d8e8262f0da6fc178c431be200,0x101101211000,[.raw 2 0x375dd7f 14 0x131020904013d012f012b022208]⟩,⟨2,0x1e83b34c384c9b03373d2e4b712,0x1001102111000,[.raw 2 0x1f5f57f 24 0x1e3d3c3b233a5a333c2e1e2b01270a1a0c1201b413012d02]⟩,⟨2,0x899ce0c106d606b055cc3b46dea,0x211011000011,[.raw 2 0x3d75ff5 6 0x13902013c02]⟩,⟨2,0x1de511fa829a7e5474610b783aa,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013c02]⟩,⟨2,0x92310e68897021fc6dbafef81c8,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013b02]⟩,⟨2,0x1d0b2a4a67c908f9c70d34e118a,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15410.length) := [(0x19008cbaf63fac90f70625bcbc8,13,36),(0x14e41e3086fc4cb02bd411259f44,13,43),(0x39f1e42ed05f2e7c22d60bfb4,14,29),(0x3b6384169c32826159634bbaa31c,14,52),(0x6f1844f4682adbf859540a22134,14,53),(0x14f198c9bd47a87b952abeefca9e,16,47),(0x64d441008c650053a298037a8958,17,34),(0x170984fce0959ff9fedaaace4920,17,46),(0x6e483335693652b73cce3900fb0,18,24),(0x645130dcce4d2154dd540222dea8,18,47),(0x10e90bff47288d25aa6580bbbfea,18,54),(0x4bd38208070018048b5ae9ca0c00,18,62),(0x3f0e48a5d1c0547d7ceb239ac650,22,34),(0x22d0aff28f687123cdc82eab5a4,22,36),(0xd85f208e1d5542951a7f0972f46,22,52),(0x14a0d3f0008c777bfdaccc4ac6ba,22,60),(0x6638b5f784308628ef85508e94e4,23,34),(0xd85e3ca8d9b5f23ddd7ed1f6f40,23,46),(0x13617eccd513ca79a4d7473df9e,23,54),(0x13ef44d2d1673a927d273aa4ab84,24,29),(0x44c1c04fda8d8f0cefeaec900c4,24,34),(0x9be6993fbd4df04adb0de95deda4,24,36),(0x143abf21e2cf23dc39591c7b8f4,24,39),(0x2903a9a8c5935c68b1c54a65c35a,24,43),(0x3c508360d4469421ba33127c3e90,24,49),(0x99a9f8a9dd883d6b2bea5e524ea,24,52),(0x503e0844a31c2c7f7db3e97ff772,24,57),(0x55ac285389d5b16edd975bde4c98,24,58),(0xef98c1407b0d99fdce4c55ebe04,25,54),(0xbe5292af9a070c3dd91e6bac7dc,26,34),(0x133efc6bc8ec770e4573e97e790c,26,36),(0x17ac241813a0415e9b4a2665a6b2,26,43),(0x29c20d4a24eef7fccf15adfc8afe,26,55),(0x841a6da71471c7fb2cd7a176208,26,57),(0x538755a9414c88baa4839f2e478,29,31),(0x88f5177c402772aecd374be40,29,40),(0x141a86d91082238f9ae4fa7cf60c,29,43),(0x812349e3c3dccb4a523f3042820,29,47),(0x6e42602df481723ee472abe46a20,29,49),(0x4a677ae17d9c05738d37cb62b980,29,56),(0x37a1c032a56a68adbc0bfacc8292,29,57),(0x15848fca79cdcb37ad73ec311c98,29,62),(0x1ffc5042bc803495b2c57574cd88,31,34),(0xccbe6679cbbf64a80299bb5c89a,31,46),(0x194b0afacaa66ad2a1d3ff6d1158,31,47),(0x61b74506f1d2958751106432be76,31,54),(0x8a989f7c6a9d0756fd019de21e04,32,36),(0x222f1d6eaddbc0e91b6270c9ea92,33,46),(0x1c6e68a00067efcadc7014bda558,33,55),(0x9f2ddb679f3c01855d2789e62d4,34,39),(0xe0ca369ab2ec4c9a86c985d04,34,42),(0x2b9719a4f9c0c2938134980255a,34,56),(0xed1cbae01623d2aaf76ae2928cf8,34,61),(0x67437aa18fd80fad7287003958ce,36,47),(0xa17f9f02ab3b4e48a0b6c0834926,36,53),(0x3b018d696869c4435f16bd70f95a,36,54),(0x11d7ee0a8cc288be49bbc6c3670e0,36,62),(0x79062696a892901a61f58d1b498,40,54),(0x244235abefa1020ff20d66e95fac,43,47),(0x33a95ebfd0bf09ea3d21fbf693eb,43,62),(0x31df9079b4ccb3164efb64ea3c0,46,51),(0x569d637085a11fb26819746c24ae,46,58),(0x68e8a9d88a0147ded6fa33bf2900,46,61),(0x2c9052543fb79a8f2c99be78e304,46,62),(0xdba865821aaf73d028af4f57f7a,47,55),(0x5c2232e9e45323b26660b3f98521,47,56),(0x754b4f6cf75450bfe0dc2f277237,52,52),(0x2600ee54f941399b0fff5bf0076,52,58),(0x2f843cb9e43dfdb4275ac8d90eae,53,56),(0x3c5dbb5a432c5f7cb913d163a04e,53,57),(0x35c2b09e76eb19f2f27036ea5c69,60,60),(0x593f75b5b2cc2646e210fb9cc72f,60,61),(0x3a64b1fdbaaa42132de59105ce01,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xeea39977e87916bb793731438,![15,-23,-3,-10,28,31,-7,-40,18,-2,-38,-23,17]),(0x2182a52c10b18e79d7e117682bc,![2,1,-2,0,-1,0,0,0,-1,-1,3,-3,4]),(0x199c92ddf973991ef7b589a62c,![23,-1,-11,-40,4,-19,22,-5,1,8,3,3,-15]),(0x19fa9e7bea328471de9ce71474,![10,40,-13,10,35,-23,-19,10,-5,-7,-23,13,13]),(0x20909b7907a7af69dd398cdf1c,![37,14,38,-1,-16,-21,-6,27,1,-16,7,-14,-40]),(0x39c18885c25a003f3b7f0e48ac,![0,1,-3,0,-1,-4,4,0,-1,0,4,2,-1])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 134
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t15410 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15410

namespace W113Vega13.C00.N15412
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15412
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15412.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4a0a5,0x110101011002,[.raw 2 0x35ddd7f 6 0x13602013802]⟩,⟨2,0x2753f,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013a02]⟩,⟨2,0x1a66b,0x2100100111100,[.raw 2 0x37df55f 6 0x13c02012b02]⟩,⟨2,0x1aa1d,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13c02013902]⟩,⟨2,71097,0x1001010100112,[.raw 2 0x1f777d7 6 0x13802013602]⟩,⟨2,36505,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020131020204]⟩,⟨2,0x256e6,0x211011000011,[.raw 2 0x3d75ff5 6 0x13902013c02]⟩,⟨2,6988,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,11896,0x1011010200111,[.raw 2 0x1d77fd5 23 0x53b05380535052f1422021d04160215020e1413013102]⟩,⟨2,2203,0x100101211000,[.raw 2 0x37ddd7f 23 0x13102053b05380535052f1422021d04160215020e1413]⟩,⟨2,23607,0x100102111000,[.raw 2 0x37df57f 8 0x13102012b020204]⟩,⟨2,12806,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15412.length) := [(9651,0,0),(20143,0,1),(19867,0,2),(19682,0,3),(19742,0,4),(20009,0,5),(20209,0,6),(19255,0,7),(20330,0,8),(19692,0,9),(19970,0,10),(19348,0,11),(20650,0,12),(9610,1,1),(19860,1,2),(20017,1,3),(19825,1,4),(20006,1,5),(19994,1,6),(19878,1,7),(20007,1,8),(20123,1,9),(20047,1,10),(19981,1,11),(19673,1,12),(0x11abb6,1,47),(9814,2,2),(20129,2,3),(20151,2,4),(19902,2,5),(19956,2,6),(19510,2,7),(20092,2,8),(19866,2,9),(19837,2,10),(19849,2,11),(20149,2,12),(9814,3,3),(19634,3,4),(19993,3,5),(19923,3,6),(20053,3,7),(19847,3,8),(19859,3,9),(19902,3,10),(19734,3,11),(19934,3,12),(0x84e7d2,3,34),(0x71cbe,3,46),(9781,4,4),(20028,4,5),(20002,4,6),(20013,4,7),(19892,4,8),(19868,4,9),(20016,4,10),(19692,4,11),(19972,4,12),(0x214bd7,4,36),(0x3944bb,4,62),(9920,5,5),(19743,5,6),(20034,5,7),(19766,5,8),(19851,5,9),(19819,5,10),(20028,5,11),(19801,5,12),(9832,6,6),(20396,6,7),(19557,6,8),(19998,6,9),(19771,6,10),(20288,6,11),(19377,6,12),(9292,7,7),(20738,7,8),(19610,7,9),(20079,7,10),(19235,7,11),(21109,7,12),(9662,8,8),(20074,8,9),(19759,8,10),(20353,8,11),(19127,8,12),(9858,9,9),(20013,9,10),(19649,9,11),(20309,9,12),(9855,10,10),(20088,10,11),(19642,10,12),(9662,11,11),(20730,11,12),(9231,12,12),(83942,18,54),(0xbf547,22,34),(41286,22,52),(0x34dcc,22,54),(0x119f7e,24,34),(0x2f4219,24,36),(0xa58ee,24,43),(0x3c2db,24,49),(0x4d685,24,52),(0x71207,24,58),(0x8e2a1,24,61),(0xc8354,24,62),(0x1e3d7,26,36),(0xb793c,26,60),(0x90aa3,26,61),(0x267f04,29,36),(0xd4957,29,43),(0xb76cf,29,49),(0x132b43,29,56),(0x936d9,29,58),(0x2cec4,29,61),(0xd6501,29,62),(0x2b132,31,54),(0x48e52,34,34),(0x2ec20b,34,47),(0x1e7cfe,34,49),(0x1485a8,34,61),(0xa72d83,35,36),(0x799aa,35,43),(0x46989b,35,56),(0x3b40c0,35,59),(0x1eddc8,35,62),(0x1f0aea,36,46),(0x60dc1,36,47),(0x185db7,36,53),(0x3352de,36,54),(0x10efae,36,60),(85933,40,52),(0x1039d7,43,47),(0xccbe2,43,53),(0x42469,43,54),(0x3c1ac,43,59),(0x3a13d,44,56),(0x2e1bf,46,46),(0x4ffa3,46,49),(0x21369,46,51),(0x128b35,46,58),(0x5c057,46,62),(0x11c8dd,47,56),(0x118539,47,57),(0xef9e2,47,58),(0x10cf17,47,62),(0xf3e08,49,52),(0x11ae7a,49,53),(0xf390a,49,54),(0x70801,50,54),(16626,51,60),(0x238412,52,52),(0xf9360,52,54),(0x11012c,52,60),(0x1971f1,53,56),(0x51faf,53,61),(0x5d5a6,53,62),(0x3a00f,54,54),(0x27ec6c,54,61),(0x5b7a9,56,59),(26672,58,59),(0x9268d,60,60),(0x4efe9,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(937,![2,-40,12,-9,-23,14,12,4,7,10,14,-8,-7]),(0x22f34,![2,-1,0,-4,2,1,2,-1,-2,-1,-2,1,2]),(165,![23,-3,7,1,2,-5,-16,37,-24,11,-7,24,-40]),(2046,![29,1,13,12,-6,-14,-6,4,-9,-29,40,-1,17]),(2960,![27,-37,-32,40,33,-3,1,-26,13,11,-1,19,-2])]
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
theorem conclusion : AffineWireTree.Solves t15412 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15412

namespace W113Vega13.C00.N15414
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15414
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15414.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2721d,0x110101011002,[.raw 2 0x35ddd7f 6 0x13602013802]⟩,⟨2,76521,0x120101011001,[.raw 2 0x37ddd7d 8 0x13602013e020904]⟩,⟨2,0x23966,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013a02]⟩,⟨2,69132,0x1001010102110,[.raw 2 0x1f777d7 6 0x13a02013602]⟩,⟨2,0x322cf,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13c02013902]⟩,⟨2,8648,0x211011000011,[.raw 2 0x3d75ff5 6 0x13902013c02]⟩,⟨2,27689,0x1011010200111,[.raw 2 0x1d77fd5 23 0x53e053805351e22041d021804160615040e2313013102]⟩,⟨2,0x28755,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,32824,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13f02013302]⟩,⟨2,0x1a57d,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15414.length) := [(4966,0,0),(10776,0,1),(10465,0,2),(10675,0,3),(10934,0,4),(10899,0,5),(11310,0,6),(10716,0,7),(11539,0,8),(10785,0,9),(10918,0,10),(9912,0,11),(10884,0,12),(0x6d33b,0,46),(4695,1,1),(10728,1,2),(10670,1,3),(9590,1,4),(12275,1,5),(10759,1,6),(10789,1,7),(11009,1,8),(11087,1,9),(12200,1,10),(10364,1,11),(10253,1,12),(5268,2,2),(10495,2,3),(11130,2,4),(10908,2,5),(11217,2,6),(10868,2,7),(11255,2,8),(11090,2,9),(10707,2,10),(10161,2,11),(10712,2,12),(0x4ba953,2,36),(0x9afaf,2,63),(5174,3,3),(11308,3,4),(10881,3,5),(11238,3,6),(10825,3,7),(11193,3,8),(11215,3,9),(10576,3,10),(10252,3,11),(10731,3,12),(4560,4,4),(12159,4,5),(10377,4,6),(10923,4,7),(10644,4,8),(10608,4,9),(12559,4,10),(11074,4,11),(10385,4,12),(4710,5,5),(11054,5,6),(11162,5,7),(10744,5,8),(10855,5,9),(9633,5,10),(11028,5,11),(11307,5,12),(5222,6,6),(10910,6,7),(10453,6,8),(10661,6,9),(11273,6,10),(11610,6,11),(10851,6,12),(5135,7,7),(11161,7,8),(10704,7,9),(10622,7,10),(10940,7,11),(11118,7,12),(5113,8,8),(10802,8,9),(11065,8,10),(11688,8,11),(10839,8,12),(5260,9,9),(10956,9,10),(11203,9,11),(11122,9,12),(4541,10,10),(10952,10,11),(11510,10,12),(4654,11,11),(10620,11,12),(5151,12,12),(10379,14,26),(21923,14,34),(0x40539,14,63),(0x315df,18,29),(19293,18,34),(0x5783c,18,35),(0x55481,18,62),(63557,22,24),(0x226cf,22,63),(0x1db55,24,29),(56538,24,34),(0x122f0e,24,36),(0x49ae9,24,43),(0x7e32c,24,52),(0x7635c,24,56),(0x581d1,24,58),(0x45fa7,24,61),(43238,24,62),(0x9593e,24,63),(4261,25,29),(0x8a3a1,26,36),(3092,26,40),(0x459f6,26,61),(0x4000b,29,31),(0x85529,29,36),(0x3b060,29,43),(0xbe33f,29,49),(0x10f04d,29,56),(0x28202,29,58),(0x5a757,29,63),(89550,31,53),(0x22227,31,62),(0x487ce,32,36),(0x1be6b,33,46),(0x647a1,33,61),(0x1020e4,34,51),(0x1a55ab,34,52),(0x38e5b6,34,54),(0x294f97,34,58),(0x622dac,35,36),(0xacf45,35,63),(0x2a009,36,46),(0x16fd8e,36,47),(0x1e369f,36,53),(0x30c849,36,54),(11257,40,52),(0xf2240,43,54),(47182,46,50),(0x21202,46,51),(0x48a08,46,56),(0xa4fed,47,52),(90103,47,53),(0x1d24b7,47,56),(0xc2b68,47,63),(0x10e20b,49,53),(0x30f5b,49,60),(0x233092,51,60),(0x14b5bf,51,61),(0xe1de7,52,52),(0x4094d,52,53),(0x159b0e,52,54),(0x1f30d9,52,61),(0xb06e1,52,62),(0x2bb22,53,58),(0x463f8,53,61),(0x7b345,53,63),(57289,54,59),(0x5d273,56,60),(0x2f3be4,56,62),(0xd02ce,58,60),(0xb8b63,60,60),(0x7998c,62,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(264,![2,-38,1,1,-39,36,-7,0,-2,1,40,-4,-15]),(134,![25,-4,9,3,3,16,-14,-23,-8,1,-15,40,2]),(79755,![1,-4,3,-2,-2,3,3,0,-2,-2,1,0,-1]),(1731,![30,6,7,-18,24,2,8,-33,-5,-5,-32,10,40]),(1621,![40,-4,-11,-27,23,-17,6,34,-23,37,-6,-2,-29]),(1787,![25,15,23,24,-16,-10,-23,12,-29,-13,12,40,5])]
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
theorem conclusion : AffineWireTree.Solves t15414 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15414

namespace W113Vega13.C00.N15416
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15416
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15416.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x37ef835c7b63b431a5320fd56f0,0x120101011001,[.raw 2 0x37ddd7d 28 0x1360223401e3f783e233d193701260a22161d0c1822160e0e01b417]⟩,⟨2,0x7a8c10b33d626741e4764f46206,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13c02013902]⟩,⟨2,0x7e6b2e9770f00cb691a1e2423dc,0x110101011002,[.raw 2 0x35ddd7f 6 0x13602013802]⟩,⟨2,0x71778006e6ab566da4ce907efdc,0x110101011200,[.raw 2 0x35ddd7f 10 0x1400136012f06013802]⟩,⟨2,0x61cc04755eceab72f6ebcd8d434,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013a02]⟩,⟨2,0x397d23adbdf7391242d2feffdd0,0x1102111000,[.raw 2 0x3f5f57f 10 0x13302013c012d012b06]⟩,⟨2,0x207a38754b2a4c64391a0e8b3e6,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13b020304012d02]⟩,⟨2,0x718563bd44c504014ed3638712e,0x1001010102110,[.raw 2 0x1f777d7 6 0x13a02013602]⟩,⟨2,0x24cc0ac528d478fb39691ca1a1a,0x1021010100110,[.raw 2 0x1f777d7 28 0x23401e3f783e233d193701260a22161d0c1822160e0e01b417013602]⟩,⟨2,0x31e140a64c5cdfdcc17f8f444b2,0x1110010201111,[.raw 2 0x15f7f55 14 0x13e01380136020b02030a013f02]⟩,⟨2,0x82a50f205808db986e11b1d36d0,0x1002100111100,[.raw 2 0x1fdf55f 6 0x14002013902]⟩,⟨2,0x62126499b16ba3b0a3cd51de86e,0x1001100111200,[.raw 2 0x1f5f57f 6 0x14002012d02]⟩,⟨2,0x389649d078730fbe8227ccf3f02,0x120100111100,[.raw 2 0x37df55f 12 0x1400136012f022208012b02]⟩,⟨2,0xc74ce5821e8171d177c8df2c90,0x1010010201110,[.raw 2 0x1df7f57 14 0x13e020304013f01380136020b08]⟩,⟨2,0x1402181facf2a07101728f9e4f4,0x1010010201111,[.raw 2 0x1df7f55 14 0x13e01380136020308013f020b04]⟩,⟨2,0x17964c1bc5e2dc7d30b7805536e,0x211011000011,[.raw 2 0x3d75ff5 6 0x13902013c02]⟩,⟨2,0x29e1edac146aca4589441337490,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013c02]⟩,⟨2,0x795fb6af6a68e774ba3166e758c,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013b020304]⟩,⟨2,0x2f52288f686e8d9dedd91e70aae,0x1110012001111,[.raw 2 0x15f7f55 12 0x13c012d012b020308013f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15416.length) := [(0x23ee9c9f6846f8c10f7cfe4e5970,3,46),(0x8e4ade5317efe02ca327d90b860,17,34),(0x8cf3abb3378ba5b10d2ae3c3508,18,26),(0xfd0ffccae531cb8d1bc7bb036f8,18,29),(0x469aaab9259e983b4c27eec8340,18,35),(0x34290663cd898d95211d54864452,18,47),(0x29c80d8404ce75fec806f8866b9e,18,54),(0x13277cb22ed863093b7bb459a842,18,60),(0x27259576154d3d9e0adc7650baf6,18,62),(0x19f4310bbb9e15f10935c96bc944,18,63),(0x198bda61a8709e610f68390b1904,22,34),(0x1e73a9793e689ca23f19272318,22,53),(0x2407121560bba6c91faffb1aee16,22,60),(0x1949474af49d521d4546d1619ed4,22,61),(0x8a4e5b66411b7f01f9b9ab2e28,24,26),(0x78c8193e672655ccd4f7d03dab4,24,29),(0x2130ce95e3a9490b07dc23d6d14,24,35),(0x3f6c42a58b41c291ebb986f10316,24,49),(0x35c3ce2cb1c21b3d4fc5a395992,24,52),(0x1246f4b956c6e1a31f809ca20f7c,24,62),(0x4bf5c5020dbba978bebe6fb8e1c0,26,34),(0x3e25ac944d9b48a28a563bd060bc,26,36),(0x11e09d0c4a8b70c5944a8d44391e,26,46),(0x18f419c2ae42e774428e35bb9edc,26,61),(0x21fbd6916ff45620e85deb41e988,29,36),(0x1a012d00274001f5e01c27652e24,29,49),(0xe929fec4edf6a3ed282f9b1b89c,29,58),(0xa561a51404237faac3b9cf0c03a,29,61),(0x3a2ba6afb539d4b493a674f18c80,31,34),(0x16501961d3219851d1bf77ef6ff0,31,53),(0x1c120bded91db7aa717f4a1aebb6,31,62),(0x24cc794f3a05ab4ad2f5284fb5c,32,34),(0x4e7327564a2db0915c404d504280,32,36),(0x1d678861fad9c263a6696e085d30,33,36),(0x2abb2fd9e21e2c1c93b011a1b48,33,46),(0xc0c88e0489dbfdb36788f009290,33,61),(0x495f1259f9ea0f58627d2fb2ca4,34,39),(0x74a706a4965f9d5b6e3e873d4aca,36,47),(0x3fb5eaa089df1a79b8d4d9842a44,36,53),(0xc3498d61e6f3237764879f00f31e,36,54),(0x4c666be5799db42c00722d262910,36,62),(0x84635d89453f6446387f2527662e,36,63),(0x365683c6a6a690abd4c4465322a4,36,64),(0x198cb0ac68cb476d46587d1ecdc,40,54),(0x16d571d9904a60ae281c3ae9e1d0,43,47),(0x1da53de9819e0b127b275432f3d4,43,53),(0x918b5db5f3db72a83c16afaff74,46,51),(0x519407bae64d720b30106be90cd2,46,58),(0x52afd96586ed5b5237ba73ec2737,47,52),(0x1d67275fd72e0f092995308b7028,47,61),(0x916ba23fa382cb39e9748f1912,48,53),(0x8c856a66e6bc2bcaf58fadf85b6,48,60),(0x36525ac80228da2dd4c13ef1051f,49,60),(0x9a71999ee23aa00e081163fce95,49,64),(0xd7b885a830aa69ac566d92556a3,51,61),(0x1cddd5e81892f7965896cd58da3c,52,52),(0x16b28db7ebe1cba624fb680e3cbb,52,58),(0x1731d7ccc5af09e0f4133f138cdb,52,61),(0x89c29b22d49c7d537d9e97a5a50,53,56),(0x3c9567da12d00211e99a0aea5bee,53,58),(0x81ceecea6ba531b8a0be62674d66,54,60),(0x3485ac1e25e5a68a55fb0735865d,58,60),(0x6876834a1ad345f86eed76a6ae0e,58,64),(0x7febcfbac4729e195b0e25b7e17,60,60),(0x4c0f0b6125a918664a9a9d484517,60,64),(0x1060cc5069727ba217210e1c7ae1,61,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xe772f1d34fa47ae6c63249e3a28,![2,0,0,-1,1,0,1,-2,-1,-1,-2,2,4]),(0x17215aa3fc03ba15930d842e754,![4,0,2,-1,0,-1,-1,4,-1,-1,-2,2,-3]),(0x97492c959087f7aa918b47d04,![0,5,9,40,5,-14,-14,17,-17,-16,15,0,26]),(0x148b65cab71b19135bf356b7d8,![6,35,-15,6,40,-29,-13,19,7,6,-35,8,3]),(0x2464fc1436aaa52443e05914e8,![1,-21,-40,-6,20,26,6,-25,6,35,-18,-27,11]),(0x2d3829e92fa355940c5ed9e3fc,![17,-25,-35,22,23,-35,40,-25,27,-22,29,27,-34])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 133
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t15416 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15416

namespace W113Vega13.C00.N15417
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15417
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15417.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x4a5e309547808,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013a02]⟩,⟨2,0x9d750831ae24,0x120101011001,[.raw 2 0x37ddd7d 21 0x13602053f0a3e053d053c021d02180416020e0f11]⟩,⟨2,0x4eb3a8c21e980,0x110101211000,[.raw 2 0x35ddd7f 29 0x1e3e0a3d0f360a333c310a2e012802210c200c1d0c16040f5a19013802]⟩,⟨2,0x9f3a71424ec38,0x110101010021,[.raw 2 0x35dddfd 21 0x540053e053c05360a240221061d02191411013a02]⟩,⟨2,0xb15591765c294,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11014002]⟩,⟨2,0x40f032d9d50d2,0x1001010101120,[.raw 2 0x1f7775f 21 0x13a020540053e053c05360a240221061d02191411]⟩,⟨2,0xb3032b6e5b28,0x211011000011,[.raw 2 0x3d75ff5 6 0x13902013c02]⟩,⟨2,0x8e85bfa4be650,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013b020304]⟩,⟨2,0x7e7b6ff2eb52,0x1102111000,[.raw 2 0x3f5f57f 10 0x13302013c012d012b06]⟩,⟨2,0x1250b956669c0,0x1011010200111,[.raw 2 0x1d77fd5 26 0x53f553e6e381e3501260a22161d161c18160e0e01af15013102]⟩,⟨2,0x16d5a8968366,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,0x31e6ad7595f1c,0x1011010201111,[.raw 2 0x1d77f55 26 0x12a01290128012701261421141a461601af110140013f013c06]⟩,⟨2,0xa3db844df4da,0x1110010201111,[.raw 2 0x15f7f55 29 0x2d40283c142d0a230421041a1a16021308120810060f020d4b19013f02]⟩,⟨2,0x64296706ba46,0x1110012001111,[.raw 2 0x15f7f55 12 0x13c012d012b020308013f02]⟩,⟨2,0x36c669c97be8,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13b020304012d02]⟩,⟨2,0x8dad519efe6,0x1010010201111,[.raw 2 0x1df7f55 14 0x13e01380136020308013f020b04]⟩,⟨2,0x7e7aabd709e8,0x101101211000,[.raw 2 0x375dd7f 12 0x131020904013e0138013606]⟩,⟨2,0x638ddb8d80f70,0x111021000011,[.raw 2 0x357dff5 14 0x139020140013f013c013a01350a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15417.length) := [(0x1080a868a2174a,13,56),(0x2ac746b19c74,14,26),(0x26a01fafed2f2,14,46),(0xb8a5c0034aa2,14,60),(0x27240d219c02b0,14,64),(0x8d85432efe96e,15,52),(0x1a72a1c956818,16,54),(0x7de1be6124fa2,17,46),(0xa57affb0c6360,17,60),(0x6e34c69bee89a,18,26),(0xf4d913bdb50bc,18,29),(0x4a1a60026c8da8,18,35),(0x1654054d830380,18,46),(0x17623519404238,18,62),(0xa27bfa57cbad2,18,63),(0x4bdebb0df422,20,63),(0xd0d3d49a358b0,22,22),(0x2789d5d044d5c,22,35),(0x608c63ca48cd6,22,46),(0x11be4d20241f8e,22,49),(0x112c1b333007ce,22,52),(0x3af18a62364f2,22,60),(0x19cccd50d6d2f2,22,62),(0x2abd9bbf1f0d54,22,64),(0xa67ecb803862e,24,26),(0x614e4c0c78948,24,29),(0x34a6d08dcad198,24,34),(0x275366fdc96b64,24,36),(0x1ead5d748995fc,24,54),(0x1feb559f33183c,24,62),(0x1c822d6159f24a,24,63),(0xc8bb81dc6ffec,25,29),(0x12862e8983086,25,56),(0x25da3084c6caf,26,46),(0x145cff2ed7bf97,26,53),(0x8697ffc35ac8,26,58),(0x16b07091fc77a4,26,60),(0x1b2d480b360560,26,64),(0x2aa0920171058,27,63),(0x654088cc82bb8,27,64),(0x3530b01c6c478,29,29),(0x774f5714c6e88,29,33),(0x32b49f03ed8008,29,36),(0x127649724041a8,29,52),(0x63fd30135ec0a,29,64),(0xbe30a940665ac,31,54),(0x2b324462ba6fe,31,60),(0x1117346a82f4e4,31,62),(0x123a121107174,32,34),(0x2961320c515d10,32,36),(0x162c2e732999d6,32,52),(0x28b1bbe15732a4,32,64),(0x3fb6354113bca,33,46),(0x5f029eb9fc6c0,33,53),(0xf0ac35f0b21e2,33,60),(0xf0fd8dbcfa030,33,64),(0x7b5f6efe7cd6,34,39),(0x3e05872e91d3a6,36,47),(0x4a7690e6f2980a,36,53),(0x18af4db57c5c7,38,52),(0x411fa2b82f8e2,40,54),(0xa824fd73294f,42,54),(0x6114f6b3acc4,43,46),(0x80037f5ce74a5,43,63),(0x1b643dea5b935,44,56),(0xc580fdcd32b1a,46,46),(0xba86510277e1d,47,56),(0x1d3d06f6a1b4ca,48,60),(0x76e213fe55cc9,48,62),(0x12ef95bb6bb81a,52,62),(0xec1f93a2b95e,53,64),(0x972d1873b8fe2,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 76
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t15417 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15417

namespace W113Vega13.C00.N15419
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15419
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15419.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2baabcdff2aa4f2001e,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013a02]⟩,⟨2,0x1b7385d45456517f156,0x110101011002,[.raw 2 0x35ddd7f 6 0x13602013802]⟩,⟨2,0xc5d0a3203e3ed922c5a,0x110201000011,[.raw 2 0x35fdff5 22 0x13d02012a01290128012701261421141a461801af11]⟩,⟨2,0x38bec1d7339f4305de8,0x110101010021,[.raw 2 0x35dddfd 8 0x13d020404013a02]⟩,⟨2,0x3bc0585990e6df9ac06,0x11021000011,[.raw 2 0x3d7dff5 10 0x13c0201370135013106]⟩,⟨2,0x5788597a430354780f6,0x110101211000,[.raw 2 0x35ddd7f 24 0x373c6931372e01293c2220200a1d14160a0f01a013013802]⟩,⟨2,0x2c3c54f50ad1d3417d4,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013a0136012c06]⟩,⟨2,0x4f37e6bc8b9391e172,0x1100102111100,[.raw 2 0x17df55f 14 0x13a01380136012e012c0a013c02]⟩,⟨2,0x15b16f2ed1f67bb0f42,0x100102111100,[.raw 2 0x37df55f 10 0x13a0136012c06012b02]⟩,⟨2,0x106cf29464f8550e86c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013d02]⟩,⟨2,0x4a350ad4f29522c3f3c,0x1001010111120,[.raw 2 0x1f7755f 23 0xf3a0a2f0a2e0a220220041d081a021904181913013d02]⟩,⟨2,0x2fdbf5e4bd3813c1458,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013b013a013606]⟩,⟨2,0x1456a7c768ac62f9d3c,0x1110012000111,[.raw 2 0x15f7fd5 10 0x138012e012d06013302]⟩,⟨2,0xccbd4e48ec0ecce1d6,0x1120100111100,[.raw 2 0x17df55f 10 0x12e0222020206013c02]⟩,⟨2,0x20bcf2fb19ada5609e4,0x1011010200111,[.raw 2 0x1d77fd5 23 0x53b05380535052f1422021d04160215020e1413013102]⟩,⟨2,0x361ca5c24ae707897f4,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13b013a013606012d02]⟩,⟨2,0x17ddb186aa252e5a8f8,0x1102111000,[.raw 2 0x3f5f57f 10 0x133020138012e012d06]⟩,⟨2,0x567c097c9465bda16,0x100102111000,[.raw 2 0x37df57f 8 0x13102012b020204]⟩,⟨2,0xcd3782ebf286688150,0x100101211000,[.raw 2 0x37ddd7f 23 0x13102053b05380535052f1422021d04160215020e1413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15419.length) := [(0x2090e089de12d2c368,13,13),(0x797485b0113455be2d8,13,14),(0x3c21733dea18d398588,13,26),(0x3c70a74800957e167c,13,29),(0xc60b4ebbbcf45e9d1c,13,46),(0xc2cfab0b5e89f31418e,13,54),(0x4a87bc4766b28bd3228,14,36),(0x5edd83e89059a895462,14,44),(0xb9a913fea06d1e6576,14,46),(0xb16278b306b5cd07c64,14,61),(0x1a66938d61c43461a58,15,22),(0x850ec5339c599b04966,15,54),(0x243bfa7e965f61df5b8,16,35),(0xbd271505d12bd618f42,16,54),(0x24381c19bc29e169290,17,47),(0xd90c936f1c9e860350,17,55),(0x8b77686bc524e7e90fc,18,29),(0x1f7bc6eb3377c19e3270,18,35),(0x936ec6a6684a38d5c28,18,46),(0x8b980379c1a2c15b6e6,20,47),(0xafec75af9a7aea9ed60,21,61),(0x82cf1070f1a7b4ccb5c,22,34),(0xc50a81612610cc56d50,22,35),(0x2ce31b2d446fd8a9c56,22,47),(0xd53b693c9388e8a3bea,22,61),(0x1431ea4b8c7d1ddb5194,23,35),(0x394a29ef83c55332e86,23,46),(0x198aff4cbc0bbe1b45a,24,38),(0xe7e1eb0623a41aa7ca,24,40),(0x56c4027e1c85d8db40,24,47),(0x3d4c9be349f851cdc16,24,55),(0x451c921b29c0db50e88,25,29),(0x4a3d779bd0221761658,25,46),(0x3dbde6459079052fb7c,26,26),(0x2cad879552e05b102018,26,34),(0x34fad6121c04526e908,26,35),(0x14e5716221e3da79065a,26,46),(0x4b9c7bc44de73efa438,26,55),(0xd34bbdb42619c9a3b66,27,47),(0x43df734e422beee707c,29,45),(0x20a1ed4d99678680e8d0,29,49),(0x87439478064b8803190,29,55),(0x1ec36de7a7965eb09d42,29,61),(0x2a4c69ee200c0f24400,30,35),(0xbbc8409c164f822698c,31,34),(0x16ac772bc8be3903338,31,46),(0x4a0afa77ccfdae3b976,31,52),(0x3ae9407e695d1b6a708,32,32),(0x7499a312cac33811c8,32,35),(0x1a4c4c0823c498062e,32,40),(0x8e71288ca3f041b4a98,32,49),(0x5385d060db3114fac82,32,61),(0x894c2a7ed3e632966ac,33,35),(0x4162c69f621c351b09a,33,46),(0xaa25cdc2ecf725dfbd2,33,47),(0xd609c7a66992f6a9f10,33,54),(0x1260d8cf51c00edd1f4,34,38),(0x5e88d2c92003718c646,34,39),(0x25b1f8930b96bc1b5a,34,40),(0xaf3c2e0337be046ce8,38,47),(0x93792dc07e6ef34070,38,61),(0x320592db587182c4fcb,39,46),(0x2b21ea7162f3dfd104,40,52),(0x5811e4c7c2bfe71f79,40,53),(0x17fb13befb4c82c7a70,40,54),(0x6c622472c28813e8f5,40,60),(0x27295c8ff3e78f9639,41,54),(0xfc4f6394b2a68b3d0a,42,47),(0x1080c15e816e95440f6,42,60),(0x1dc840ec6c0c90586a8,53,60),(0x37e8aced64b856b4e2c1,53,61),(0xf1094cca4557ab7a931,59,59),(0x1f9db03954dee3f93d1a,60,60)]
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
theorem conclusion : AffineWireTree.Solves t15419 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15419

namespace W113Vega13.C00.N15420
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15420
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15420.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xfc1899db13cc6d4e3abde4ff1580,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013a02]⟩,⟨2,0xe503f2f0aef6741786dd24a2ca20,0x110101011200,[.raw 2 0x35ddd7f 10 0x13d0136013406013802]⟩,⟨2,0xede0e80b232f057695988461a1e,0x110102000110,[.raw 2 0x35dffd7 14 0x13402013d013801360131012b0a]⟩,⟨2,0x430380ee9aef35f26fee93736f8e2,0x110101000210,[.raw 2 0x35ddff7 10 0x13402013d0138013606]⟩,⟨2,0x190346826c5e24bf55078e80b528e,0x110101000211,[.raw 2 0x35ddff5 6 0x13202013d02]⟩,⟨2,0x13050d6baa081403e8bb70a9d490c,0x120101011001,[.raw 2 0x37ddd7d 12 0x13602013d0134012b022208]⟩,⟨2,0x94d90854914134a89d73777ad32,0x120100111100,[.raw 2 0x37df55f 12 0x13d01360134022208012b02]⟩,⟨2,0x2f6eb3f6b067818144042cda78a0,0x1100120111100,[.raw 2 0x17df55f 10 0x1370135013106013c02]⟩,⟨2,0x115ed829dc96d365215c7906a5bde,0x1100102111100,[.raw 2 0x17df55f 17 0x13d023801310130022e012c020d013c02]⟩,⟨2,0xf44e0b98733ebf998d31dfd34b4a,0x1120100111100,[.raw 2 0x17df55f 10 0x12e0222020206013c02]⟩,⟨2,0x48ee8738423206a5bc54c0cee67c,0x1001010100112,[.raw 2 0x1f777d7 6 0x13802013602]⟩,⟨2,0x339a20e82dc3200ef0228f1f5d89a,0x1001010102110,[.raw 2 0x1f777d7 6 0x13a02013602]⟩,⟨2,0xbb19eeac6030bc181d5628d0a630,0x11012000011,[.raw 2 0x3d77ff5 17 0x13c02013d023801310130022e012c020d]⟩,⟨2,0xbb7127926504ea9abbab8496499a,0x11021000011,[.raw 2 0x3d7dff5 10 0x13c0201370135013106]⟩,⟨2,0xeba5e16c75e9c38bb1d1fd849c,0x1001012111001,[.raw 2 0x1f7757d 14 0x13d013801360131012b0a013402]⟩,⟨2,0x16cfe61b6155e00f099291cb9728,0x1001012100110,[.raw 2 0x1f777d7 10 0x13b013a012d06013602]⟩,⟨2,0x1d5c6a311691d8ec20f857685cb8a,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13d022404013902]⟩,⟨2,0x1d23e4cf6220ff0a85d7efb829fb4,0x1102111000,[.raw 2 0x3f5f57f 10 0x133020138012e012d06]⟩,⟨2,0x59dd7b310bb35a8f2dce84162e9a,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13b02013a0136012d06]⟩,⟨2,0x570eabe8cd08d32a0ca55253c3e6,0x111021000011,[.raw 2 0x357dff5 8 0x13902013d022404]⟩,⟨2,0xcc2c18c62b2c9d5c2ae5ef50624,0x100101211000,[.raw 2 0x37ddd7f 23 0x13102053b05380535052f1422021d04160215020e1413]⟩,⟨2,0x1c0165d6e711f033af4f4afda22cc,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013b013a013606]⟩,⟨2,0x6baef0a02e4eb8496ff4a633a7d8,0x1110012000111,[.raw 2 0x15f7fd5 10 0x138012e012d06013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15420.length) := [(0x1cf4bf556b2803b88f4706ad5765c,11,53),(0x644fb4d47c93a2fd91573d2b32368,14,36),(0x6eebd857dbafb44947d796164c484,14,52),(0x404bd3b7562794349eacbb10b1e1c,14,55),(0xd7a10063c85c4cb0ad85f1ca9602a,16,61),(0xf915edf270795e416abc010821260,17,34),(0x786545dcb24c3fc5444389f9b3150,17,46),(0x52a7ab2d0067b31901f717d7b26e4,17,52),(0x16f7f1c4048bf47bd76d648b9b2e0,18,34),(0x72bd9ba7ddc1423568a7e0396589c,18,35),(0x209796a3a7057d291f7e8cc50cd84,18,44),(0x1ef0efbda64111e440d16695bc2c,18,46),(0x17ca119f16e103fd81c2c3707f09a,18,47),(0x3eac67173cde75cf489a63ef07f4e,18,52),(0xcce1e1b3297ac77852dac6f9ee28,18,53),(0x212ac8de04192cc5eb18be20ba11e,18,59),(0x9845f2bb6713ca589689cbeeb5aa4,22,34),(0x1d7e40b6b8227a03daef392de1eee,22,49),(0x502f6a3c57cbba5973825cfb20106,22,55),(0x44f0906bd162aae7252663b3141e,22,58),(0x90d07025a0f46f1a204f182283080,23,34),(0xe1640b57d03f9ab0a82cf66cbe2bc,24,34),(0x3bd7eb3bb9439dabbc76504cbe50,24,36),(0xfb290e9f2e2a9c54c71cf3402d44,24,49),(0x5e0d77a79d7fb1931c2d0a42cce66,25,46),(0x6c5e95741fdcfd03c6ab36b7eb0b4,26,34),(0x7909d348c3e7b55bf1fe6f67a4c22,26,46),(0x5efcdf19d8f93924ffe501bc0097e,26,55),(0x637dc4bc000c2d0412afe97cb67fc,28,46),(0x7d25402f51c9339eb21407e01d350,29,35),(0x53a5f5406e4f33240b4347c8f44a,29,40),(0x23a614682e51c9f0d6f4cad90fbea,29,45),(0x5d5d1a5f359830b7c8fd9f8e3215c,29,47),(0xa6668b757758a7b3f06abfc086bae,29,49),(0xd18cd3f3d1b25f8bd16c8e98c85dc,29,56),(0x23e45bdcbe4542c69b0363959d186,29,58),(0x3ef180265757b5db0d071da11e64c,29,61),(0xeb9fae1cdcc3059e1a80bdfc54188,31,34),(0x2d1b692fc8102cb1cf2ac19c415a6,31,54),(0xaac4cb97155b8c991a4151466e670,32,34),(0x159f5c9b16d881dac861c16e94fe10,32,36),(0x36d5bba3979c7e1ee3269a30d4006,33,46),(0x9cceaf55fcab3ed12dac92566be2c,34,51),(0x59dd2e4e9447211513b56bd39808a,34,58),(0x8f7e30aa5f1fc9ec7bf02eacf720,36,38),(0xc2799f9c75907c6fe98a824d8678c,36,44),(0x18f235c7a3fb26996c68730bfa39d4,36,53),(0x70bfac8983748136ff66c28969f0a,36,61),(0xa93c375120f1c97be13f02ac18eb,39,52),(0x90d5645bf8de2c4b048f49f77cac,39,60),(0x17f1d6f75514e68858d02873bad6,40,52),(0x599c226cf9f8feb7cb51027f7676,40,54),(0x21b30fed27577f32b5aacbbcb978b,43,60),(0x6bd0d33328351ba953a3a3309850,45,50),(0x6bc00ee4eba5d1ecf553d55b3d240,46,46),(0xc9d362b46107b5b680bf70bc91c07,47,48),(0x44ec6264f481d4104bccbed1c580e,47,50),(0x3b76e0f68686331570d7d86ee489,47,55),(0xf7ffac2ccea42018851472dd2fcae,49,52),(0x54d3c9dca46936f62e4a741175ab9,53,54),(0xc2efb5e3806e98cee3c3744f9b5e7,55,61),(0x8d4db961ab62ea702dc7fab7d3714,58,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x78d6447f9e84a38b4b9ca998b24,![21,-33,-2,31,24,40,-30,-16,-1,8,-17,10,18]),(0x1dca609268bf3d657ef02c51d02f4,![1,4,1,2,4,-3,-2,-1,-1,0,-2,1,1]),(0x5014458e92002a12e25844fae48,![4,21,-17,-8,-7,12,10,-40,0,1,6,-12,23]),(0x1804a6f709ef7397368795e81b148,![3,2,2,-2,-3,-2,0,2,-1,-3,4,2,1]),(0x5fd2e03e1e288d718f3d0157b20,![30,24,21,-25,-28,-18,-4,15,-14,-29,40,17,8]),(0x4693dffbbe28834dc03c8f84dec,![40,-3,-29,-15,8,-18,26,4,-11,24,-4,-1,-23])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t15420 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15420

namespace W113Vega13.C00.N15423
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15423
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15423.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1901d,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13702012d020904]⟩,⟨2,0x532f2,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13702012b020b04]⟩,⟨2,0x3663a,0x1001010200110,[.raw 2 0x1f77fd7 27 0x1360205350a31052e052d052b142414230a220221081c0a001e17]⟩,⟨2,7208,0x1001100111200,[.raw 2 0x1f5f57f 8 0x137020904012d02]⟩,⟨2,60697,0x110101211000,[.raw 2 0x35ddd7f 10 0x131020a040136020004]⟩,⟨2,82057,0x1001010200111,[.raw 2 0x1f77fd5 10 0x1360200040131020a04]⟩,⟨2,57995,0x1010010200110,[.raw 2 0x1df7fd7 16 0x137012f012b0222080133020b020006]⟩,⟨2,65630,0x1010010200111,[.raw 2 0x1df7fd5 14 0x137012d012b0222080133020b04]⟩,⟨2,1071,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12d0222020c06013302]⟩,⟨2,59412,0x110012000111,[.raw 2 0x35f7fd5 23 0x12d020a37053614330a2e0a2b02190214041202112313]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15423.length) := [(36640,0,0),(72608,0,1),(72682,0,2),(73064,0,3),(72260,0,4),(72889,0,5),(73002,0,6),(72634,0,7),(72617,0,8),(72820,0,9),(72770,0,10),(72984,0,11),(72468,0,12),(44160,0,40),(36496,1,1),(72628,1,2),(72900,1,3),(73224,1,4),(72129,1,5),(72846,1,6),(72820,1,7),(72437,1,8),(72662,1,9),(72280,1,10),(72944,1,11),(73262,1,12),(0x8afff,1,47),(0x1f465a,1,55),(36383,2,2),(72470,2,3),(72552,2,4),(72828,2,5),(72588,2,6),(72469,2,7),(72658,2,8),(72804,2,9),(72878,2,10),(72736,2,11),(72959,2,12),(0x5916b,2,34),(0x5b601d,2,56),(36800,3,3),(73059,3,4),(72319,3,5),(73224,3,6),(73315,3,7),(72691,3,8),(0x3f860,3,9),(72104,3,10),(0x76222,3,11),(72187,3,12),(0x14f845,3,14),(0x1bbcb4,3,24),(0x1721c8,3,35),(0x297a78,3,53),(0xbf72f,3,55),(36977,4,4),(71759,4,5),(72922,4,6),(73152,4,7),(72412,4,8),(72421,4,9),(71700,4,10),(72968,4,11),(73296,4,12),(37057,5,5),(72687,5,6),(72102,5,7),(72981,5,8),(72674,5,9),(73079,5,10),(72916,5,11),(71714,5,12),(36578,6,6),(72782,6,7),(72491,6,8),(72540,6,9),(71994,6,10),(73288,6,11),(72494,6,12),(0x224fe,6,47),(36786,7,7),(73075,7,8),(72606,7,9),(72683,7,10),(71907,7,11),(72164,7,12),(36650,8,8),(72686,8,9),(73305,8,10),(71794,8,11),(71741,8,12),(36456,9,9),(73129,9,10),(72575,9,11),(72978,9,12),(0x620b5a,9,34),(0x2bde90,9,43),(0x15904c,9,46),(0x176602,9,49),(37161,10,10),(71392,10,11),(72359,10,12),(0x1a1a4,10,47),(37282,11,11),(73613,11,12),(0x53eb29,11,35),(0x136a11,11,51),(0xd59b9,11,53),(37577,12,12),(0x1b984e,12,47),(0x209dd,13,26),(0x34a48,13,47),(93447,13,53),(59308,14,29),(0x3d99f,14,34),(0x26fa5,14,47),(0x7ee09,20,47),(2134,23,29),(0x569d6,24,29),(0x7a06b,24,34),(0x774c5,24,36),(63636,24,43),(0xd2186,24,49),(0x66e84,24,56),(23045,26,26),(0x1f193,26,29),(0xec8a8,26,34),(0x303bf,26,36),(0x10c42a,26,43),(0x5c865,26,54),(0x65ebd,26,56),(5680,28,28),(0x25d24,28,46),(0x36b4d,28,49),(73955,29,33),(0x1ddce,29,43),(65061,29,46),(61118,29,47),(11480,29,51),(25395,29,53),(0x5452e,29,55),(0x59cb4,29,56),(0x3a27a,31,47),(0xc634c,34,45),(0x4cc99,34,51),(0x1e00b7,34,53),(0x1797d2,35,46),(0x4e315,35,52),(0x152900,35,56),(0x1162a4,36,53),(0x754a2,36,55),(1397,42,47),(0x303be,43,47),(0xa9f25,43,55),(0x18a8f,45,45),(3975,45,46),(0x8eda9,45,50),(0x3db3b,45,56),(4888,46,47),(20480,47,53),(0x544f3,49,53),(31850,55,55),(0x15fff6,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(95853,![0,2,0,1,3,-2,1,-1,-3,0,-4,4,4]),(6,![2,-17,1,-7,-28,23,-12,6,25,4,37,-37,-40]),(0x38483,![0,4,2,1,-1,0,-3,-1,1,1,-2,0,-1]),(155,![4,-9,12,-32,-29,28,-10,-40,-13,10,16,26,28]),(565,![17,-8,-5,19,-10,33,24,-8,-2,-11,-28,32,-40]),(757,![40,4,-1,25,-25,-17,10,8,-9,16,17,2,10])]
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
theorem conclusion : AffineWireTree.Solves t15423 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15423

namespace W113Vega13.C00.N15424
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15424
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15424.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x6aa4d796f94c5b5925615ca4799c,0x1000100121100,[.raw 2 0x1fdf75f 8 0x137020138020704]⟩,⟨2,0x4353bdaabfdbd0c345482166f0f4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13702012d020904]⟩,⟨2,0xe5a3b69ce05c261d81e12ea0faa,0x2100100111100,[.raw 2 0x37df55f 8 0x137020b04012b02]⟩,⟨2,0x816859dcacd2f32fab668c23542,0x110101011021,[.raw 2 0x35ddd7d 10 0x1380224020306013602]⟩,⟨2,0x396ba48da6d536efd23867bed02e,0x1001010200110,[.raw 2 0x1f77fd7 27 0x1360205350a31052e052d052b142414230a220221081c0a001e17]⟩,⟨2,0x42b29be9564a83105a0df2cc750e,0x1001010100120,[.raw 2 0x1f777df 10 0x1360201380224020306]⟩,⟨2,0x31d138a8809a5116c2c4913e066,0x1001010101120,[.raw 2 0x1f7775f 10 0x1360203040138022404]⟩,⟨2,0x26d8dbdd761ebcacdab358187b94,0x1001102111000,[.raw 2 0x1f5f57f 23 0xa37053614330a2e0a2b02190214041202112313012d02]⟩,⟨2,0xb0379d3e49e353a2d9665b687c0,0x110101211001,[.raw 2 0x35ddd7d 27 0x5350a31052e052d052b142414230a220221081c0a001e17013602]⟩,⟨2,0x1cedea6c92082d0741240b7db7e2,0x110012000111,[.raw 2 0x35f7fd5 23 0x12d020a37053614330a2e0a2b02190214041202112313]⟩,⟨2,0xce0a8d3b8ce8f71ffcefba17338,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013702]⟩,⟨2,0x2c0fd4feaa4b31782e7b1ffb9e58,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0x2e367947bd37e158f069ffc9408,0x1010010200111,[.raw 2 0x1df7fd5 14 0x137012d012b0222080133020b04]⟩,⟨2,0x2d504f0625635b7d84e0985bf9c6,0x110012000110,[.raw 2 0x35f7fd7 25 0x12f020f370a330a2b0221021d04170216021508120a002315]⟩,⟨2,0xe358825459d8cd238534384f8ca,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020137020b04]⟩,⟨2,0x44114d4429063ebab2d630351100,0x110101010021,[.raw 2 0x35dddfd 10 0x1380224040136020304]⟩,⟨2,0x1335d742a55d46a0cf7ab140da5a,0x1101211001,[.raw 2 0x3f5dd7d 14 0x1330200040136012e012d022208]⟩,⟨2,0xb39a8d5406e5c00383fd25dc1da,0x101101211001,[.raw 2 0x375dd7d 16 0x133020b0200060137012f012b022208]⟩,⟨2,0x10abd75f48df0b0a455302233d88,0x1000110101120,[.raw 2 0x1fd775f 10 0x1360224020306013802]⟩,⟨2,0x6f60e0b81ea6121f618244f1106,0x111001020011,[.raw 2 0x357dff5 10 0x1380201360135013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15424.length) := [(0x12dcf0070a40ee54d68c3a034dc0,3,16),(0x8f731bd06a67fb44b1f62f1e8cb8,3,18),(0x6544d285b136729ed6c54a25120,9,40),(0x3035a17966d041ae9d870c7d9b90,11,32),(0x1687d5f342483edfed1c53aefa88,13,29),(0x4bce5d1ab86271ff1d5df5f3ae6,14,49),(0x43cb18a789d707c053b84439b316,16,47),(0x2848c5505e4b35a881bae6155b0e,16,51),(0x43862e37439c871e2533161e55a,16,53),(0x1e54117788a8d890b2b774feef858,18,35),(0x1500ce554945941aae7064e02c3a,18,46),(0x3255405b5db78b54d973d42ccaba,18,47),(0x717d8fb2d052814443d541f7edd2,18,49),(0x91e56b6b77c25c38734c8020e826,18,55),(0x10ba20db469c44a990b9570fe7d22,18,56),(0x51933ce1ee304011ccedb8608a6,20,47),(0x15ed4fcf377da0e622b053fb56ec,22,34),(0x1812d380790291c7c7a0202c18,22,40),(0x136187bd591ca1f8c0bcecedbf79e,22,54),(0x65e9d413aa920b96cca9459a3504,24,34),(0x265513609cf7704518ab58fe329c0,24,35),(0x31f825738cb39efa199767bfa2b88,24,36),(0x3b829245569d45716751cc6f159c,24,43),(0x9ce383662199c83436bc5e93bfc,24,46),(0x19608233de28a4c6c030dd9695f68,24,49),(0x2c040c378fc73f5414442db74c86,25,43),(0xe680357795e933d3de95808b42ac,26,34),(0xa9bb36675e724f1019541e1374dc,26,43),(0x97d19e5b7fe643c442d9ec7bf914,26,46),(0x8855d2307cefe5a04ea6cc6b96e,26,55),(0x2524ac9850d4b994dca4d95cdd54,27,34),(0x21736a2337a20ea52bb0ea6e584,27,36),(0x63a143fda1f68037e7bf599e72,27,40),(0x34721348aed475f4ce88d85eb788,27,43),(0x881632956c97f1bd4b9e3bf01646,27,47),(0xa93dbed5797da3fe4977a9e01260,27,49),(0x560e7ac4ecdcd5e29d495a98102c,28,34),(0xa3cb9b42ac6e8369e68414d7f9c,29,40),(0x405fe6963db8fbf669c69c9757e8,29,47),(0x37f69cca6ddf43d4840f9b4253e0,29,49),(0xdc46194dc6407b2f3bde2b0e993c,30,34),(0x5f1843e17e44c75f63cceeed5634,31,34),(0x3bfe32556df68f79d8a720f0e158,31,36),(0x700057b7bc02eafb2f67e8bbd6c8,31,52),(0x43613fbcf1f8636d84780a9c9b28,31,53),(0x2e9db32e2132f25026236eb616a0,31,55),(0x243a0de721cef13ae7dff9899d660,32,36),(0x54a66ef7719a9bde9d03c4eeba68,33,36),(0x393a796cff570465ffc139499110,33,46),(0x2856f8267c5485a910985caeae96,34,38),(0xc250ad8892b0803ae51806b57714,36,47),(0xc8218c688886c66b245983c0c328,36,53),(0x52de35562648b7760ae9aaa350578,36,56),(0x198218d6b0c47ec976fb3523d0df,40,43),(0x80d5b39dce6eb465ca6b9d2b192,40,53),(0x8fbd7b3ae689465c27a38a65af7,43,44),(0xa20a61230e2de1cadefa616f8eb7,43,45),(0x18a5621af9c3b3f389a9bdefcd430,43,47),(0x4c19f789521a8c0a2131d517b58f,43,49),(0x10d42164471a0d583e84c33cb58fd,43,51),(0x114ac30b930dd2f97da9e19197b35,43,56),(0x310fa460f7d7eff0656d37e8d807,46,49),(0xdaa9946e450d918d739921eb3931,46,51),(0x18d2bf5d83a179c5aecd2edb68b3,46,56),(0x4d8c4f2ce62a09a39faa525b6c8d,47,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x266e26fe46f5008375012a980a20,![1,0,-1,0,1,-1,-1,3,3,1,0,-3,-4]),(0xc73b78fbf1260ea9beaab8ab04,![4,21,-15,-13,-1,5,5,-6,25,16,-18,-12,-40]),(0x2a37a99e9eaac06fe400e810930c,![4,-1,4,-1,0,-1,-1,2,2,-3,-1,1,-2]),(0x45b0eb4da75d929d211dd94cbb6c,![3,-2,-4,4,0,1,1,0,1,0,2,1,-1]),(0x9b6a4f61b03ab6932f9d5ae69c,![9,32,-13,4,40,-22,-22,11,-2,-3,-22,11,12]),(0x419e7d25dc5ccfcd3fb8800ef7c8,![2,0,-3,-4,1,1,1,-2,0,2,-1,0,-1])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 135
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t15424 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15424

namespace W113Vega13.C00.N15428
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15428
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15428.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,39967,0x1001010200110,[.raw 2 0x1f77fd7 29 0x136020a3a05390f351931052e0a2d0a2b462446230221041d181c5019]⟩,⟨2,0x21286,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13a02013302]⟩,⟨2,0x4de4b,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360135013106013702]⟩,⟨2,0x2d1c6,0x110101011201,[.raw 2 0x35ddd7d 10 0x13a0138013306013602]⟩,⟨2,56134,0x1110012000111,[.raw 2 0x15f7fd5 23 0x53a0539052f052e052d14240a230219080e1913013302]⟩,⟨2,7740,0x110012000111,[.raw 2 0x35f7fd5 23 0x12d020a390f361e33142e0a2b02190214041202112d13]⟩,⟨2,15110,0x111021000011,[.raw 2 0x357dff5 10 0x1370201360135013106]⟩,⟨2,0x2a47e,0x1001010100210,[.raw 2 0x1f777f7 10 0x13602013a0138013306]⟩,⟨2,5244,0x1001102111000,[.raw 2 0x1f5f57f 23 0xa390f361e33142e0a2b02190214041202112d13012d02]⟩,⟨2,62985,0x1011010200111,[.raw 2 0x1d77fd5 17 0x1e381e36052b01290a2216163c0d013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15428.length) := [(18254,0,0),(38991,0,1),(39709,0,2),(38386,0,3),(38320,0,4),(37751,0,5),(38603,0,6),(38677,0,7),(39271,0,8),(38369,0,9),(38689,0,10),(37718,0,11),(39280,0,12),(18519,1,1),(39308,1,2),(38399,1,3),(37185,1,4),(39374,1,5),(39288,1,6),(38564,1,7),(38412,1,8),(38432,1,9),(39786,1,10),(38273,1,11),(38201,1,12),(18626,2,2),(38873,2,3),(39405,2,4),(38926,2,5),(38076,2,6),(38210,2,7),(37845,2,8),(38805,2,9),(37650,2,10),(39707,2,11),(38691,2,12),(19215,3,3),(38476,3,4),(38311,3,5),(38903,3,6),(38785,3,7),(38674,3,8),(38358,3,9),(38709,3,10),(38202,3,11),(38540,3,12),(0x129ddf,3,54),(18433,4,4),(39625,4,5),(38826,4,6),(37977,4,7),(38568,4,8),(38761,4,9),(39867,4,10),(38644,4,11),(38346,4,12),(18488,5,5),(39015,5,6),(39578,5,7),(39058,5,8),(37941,5,9),(37952,5,10),(37451,5,11),(38817,5,12),(18397,6,6),(38276,6,7),(38952,6,8),(39423,6,9),(38472,6,10),(39267,6,11),(37948,6,12),(18681,7,7),(37959,7,8),(39053,7,9),(38500,7,10),(39725,7,11),(39119,7,12),(18928,8,8),(38629,8,9),(38220,8,10),(39379,8,11),(39019,8,12),(19031,9,9),(38510,9,10),(37891,9,11),(38824,9,12),(18640,10,10),(39007,10,11),(39253,10,12),(18462,11,11),(38284,11,12),(0x11d1ce,11,51),(0x50ab0,11,58),(18675,12,12),(0xcc3f0,13,57),(0x46f47,13,58),(0x280b2,15,58),(0x19da0,22,31),(0x39df2,22,34),(0x27938,22,36),(53257,22,49),(0x441f5,22,55),(59148,23,46),(0x162c4e,24,34),(0x1211d8,24,36),(78011,24,43),(0x2c4a1,24,46),(0x3bf47,24,47),(0x193f22,24,51),(0x2e7c6,24,52),(0x7255c,24,54),(79571,24,57),(0xa0c17,24,58),(42535,25,46),(0x74140,26,36),(0x94e1b,26,46),(0x6f6e5,26,58),(78144,27,58),(0x38203,29,36),(8400,29,40),(29455,29,43),(57972,29,46),(0x3e7a5,29,49),(0x1b1b7,29,54),(39160,29,58),(0x62313,31,34),(0x5d6a7,31,35),(0x32b49,31,46),(0x22d36,31,47),(0x229e4,33,36),(0x396d1,34,34),(0x1de1e8,34,51),(0x1759e1,34,52),(0x22a5e,34,56),(0x2faa3b,34,57),(0xc15be,34,58),(0x199cd,35,40),(0x204b51,35,55),(0x3b09c,36,47),(0x37ee7a,36,51),(0x171059,36,53),(0x33f100,36,56),(0x1925b1,36,58),(82571,40,47),(26496,40,57),(0x72a5c,43,53),(0xb2067,43,55),(0xa09f5,43,56),(9563,44,57),(0xa867f,46,49),(0x13244f,46,51),(46821,46,53),(0x63e70,46,57),(0x19d790,47,52),(0x1fc8c0,47,57),(75948,47,58),(0x16fdd1,49,56),(0x71339,51,52),(0xb87e6,51,56),(0xa39e7,52,52),(0x7e96d,52,54),(0x1c4a08,52,58),(0x29fc9,53,58),(0x106ebb,54,54),(82026,54,57),(0x3b822,56,57),(0x25b15,56,58),(0x1699ba,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(771,![8,-37,15,-1,-40,31,4,-12,-2,6,33,4,-13]),(595,![1,-10,-3,-3,-4,0,40,-13,-22,-15,-11,5,31]),(354,![40,-13,-12,-3,13,-5,15,24,-4,-10,2,-11,-21]),(324,![30,9,-34,10,6,26,-20,-24,-19,17,-14,40,1])]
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
theorem conclusion : AffineWireTree.Solves t15428 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15428

namespace W113Vega13.C00.N15430
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15430
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15430.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x8de86c0,0x110101011201,[.raw 2 0x35ddd7d 8 0x138020304013602]⟩,⟨2,0xf7cf8e4,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360135013106013702]⟩,⟨2,0x4013297,0x101101210000,[.raw 2 0x375ddff 16 0x13a020b040139012f012b022202030a]⟩,⟨2,0xa02bb8,0x110012000111,[.raw 2 0x35f7fd5 23 0x12d020a390f361e33142e0a2b02190214041202112d13]⟩,⟨2,0x3479852,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,0x5832400,0x1110012001111,[.raw 2 0x15f7f55 10 0x12d020c020306013a02]⟩,⟨2,0x30e004d,0x111021000011,[.raw 2 0x357dff5 10 0x1370201360135013106]⟩,⟨2,0x71239fd,0x1001010200110,[.raw 2 0x1f77fd7 23 0x1360205390a3705350531052e1e241e230221081c1e13]⟩,⟨2,0x8bbc138,0x1001010100210,[.raw 2 0x1f777f7 8 0x136020138020304]⟩,⟨2,0x2f7343a,0x1001102111000,[.raw 2 0x1f5f57f 23 0xa390f361e33142e0a2b02190214041202112d13012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15430.length) := [(0xab277,0,0),(0x156c48,0,1),(0x1569f6,0,2),(0x156bfa,0,3),(0x156cee,0,4),(0x156ac6,0,5),(0x156d0b,0,6),(0x156abd,0,7),(0x157411,0,8),(0x156a2e,0,9),(0x156c30,0,10),(0x1567e6,0,11),(0x156785,0,12),(0x8d60577,0,46),(0xab6cb,1,1),(0x156ae0,1,2),(0x156bac,1,3),(0x1570e6,1,4),(0x1566d5,1,5),(0x156ebd,1,6),(0x1568d7,1,7),(0x156ac8,1,8),(0x156938,1,9),(0x156a02,1,10),(0x157320,1,11),(0x1570d7,1,12),(0xab786,2,2),(0x156bce,2,3),(0x1569a8,2,4),(0x156a0a,2,5),(0x156db4,2,6),(0x1568e1,2,7),(0x156b3b,2,8),(0x156a05,2,9),(0x156e4e,2,10),(0x156f9a,2,11),(0x1570f9,2,12),(0x94e3754d,3,3),(0x156bec,3,4),(0x156c1d,3,5),(0x156bdf,3,6),(0x156bfd,3,7),(0x156bf9,3,8),(0x156bef,3,9),(0x156be9,3,10),(0x156bdb,3,11),(0x156c2b,3,12),(0x6ad35c28,3,24),(0x9056127,3,26),(0x13537f352,3,34),(0x107640424,3,36),(0x81b337fa,3,46),(0x7db6ff8c,3,47),(0x4ad6f87b,3,53),(0x3255b3b,3,55),(0xc4e4fa90,3,59),(0xab79c,4,4),(0x156d74,4,5),(0x1565a6,4,6),(0x157217,4,7),(0x156c47,4,8),(0x156d51,4,9),(0x1568e0,4,10),(0x1567e4,4,11),(0x156751,4,12),(0xab433,5,5),(0x1573d0,5,6),(0x156613,5,7),(0x156d76,5,8),(0x156b85,5,9),(0x156cdd,5,10),(0x156ddc,5,11),(0x156f79,5,12),(0xab1c1,6,6),(0x157265,6,7),(0x156bd5,6,8),(0x156f8c,6,9),(0x156cf1,6,10),(0x156413,6,11),(0x1564b7,6,12),(0xab47a,7,7),(0x156d94,7,8),(0x1569da,7,9),(0x156b61,7,10),(0x156e45,7,11),(0x156e94,7,12),(0xab24c,8,8),(0x156f8e,8,9),(0x156a9e,8,10),(0x156d55,8,11),(0x156e62,8,12),(0xab4e5,9,9),(0x156cbe,9,10),(0x156b9c,9,11),(0x15683a,9,12),(0xab6ac,10,10),(0x156b92,10,11),(0x156cff,10,12),(0xab56a,11,11),(0x156c67,11,12),(0x675c0026,11,57),(0xab457,12,12),(0x1f4daca1,13,57),(0x2549508d,18,35),(0x80c3620,22,36),(0x223856a,22,49),(0x2a4fc72,24,26),(0x73a57103,24,34),(0x3ce10891,24,36),(0xef989d9,24,43),(0x3c938e9,24,46),(0xa4eae8e,24,47),(0x2d9123,24,54),(0x5190786,24,57),(0x143157e6,26,36),(0x1ff1a541,26,46),(0xc4ceb74,29,34),(0x108c2ed8,29,36),(0xd56dea,29,40),(0x396fcc8,29,47),(0xa12ebaf,29,49),(0x455cbe2,29,57),(0x13695f95,31,35),(0xfc956f2,31,47),(0x1648782c,32,36),(0x11da67c0,33,36),(0x36f7d96b,34,52),(0x51298f13,34,54),(0x771afdbe,34,57),(0x2162b6e,35,40),(0x33710938,35,46),(0x6d9dc149,35,55),(0xfa98a44,35,59),(0x402db5c5,36,47),(0x73aa2b6,36,51),(0x2ab30253,36,53),(0x913b2bd5,36,56),(0x6f051,40,43),(0xece48d,40,46),(0x17c78d1,40,47),(0x305eaef2,43,53),(0x33039dba,43,59),(0x3827c26c,46,49),(0xcc7fa8d,46,51),(0x1c6b66b9,46,53),(0x262c92a9,46,55),(0x18654a49,46,56),(0x1dfcbbcb,47,53),(0x13387a4a,47,57),(0x7250a64f,47,59),(0xe84f784,49,51),(0xd48ff37,49,52),(0x2e25d9c8,49,53),(0x2d615192,49,56),(0xfc6f58c,49,57),(0x16f607e0,49,58),(0x7f65152,52,52),(0x41e3dd2,53,53),(0x262b8a66,53,54),(0x5ae26f25,53,57),(0x9aed227,56,57),(0x60c73c0,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x457d1,![3,-40,11,0,-37,22,19,-11,1,3,31,-15,-13]),(0x1a108,![11,12,13,0,-23,7,4,-30,-15,0,-6,40,25]),(0x363456,![40,-5,-13,0,9,-2,-2,5,-6,-1,10,10,-10]),(38074,![6,23,25,0,-23,28,-40,26,-11,-1,-4,-3,-23]),(0xf0abe,![22,-38,3,0,-25,32,4,2,-8,-21,40,7,-32]),(0x64eec,![40,-13,-1,0,9,-8,23,-14,-40,8,-9,36,31]),(0x85dcfe,![2,-2,-4,0,2,0,2,0,1,2,-1,-2,-2]),(0xf6e73,![17,-16,-40,0,24,0,22,-3,10,20,-10,-24,-22]),(0x64adc,![30,16,-3,0,-16,24,-40,33,-30,38,-2,-31,10])]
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
theorem conclusion : AffineWireTree.Solves t15430 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15430

namespace W113Vega13.C00.N15432
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15432.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x23674,0x110101011201,[.raw 2 0x35ddd7d 8 0x138020304013602]⟩,⟨2,0x45feb,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360135013106013702]⟩,⟨2,11115,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13a02012d020c020306]⟩,⟨2,0x2255f,0x101101210000,[.raw 2 0x375ddff 16 0x13a020b040139012f012b022202030a]⟩,⟨2,0x2d477,0x1001010200110,[.raw 2 0x1f77fd7 30 0x136027d3b19396432192d01290e2801fa2301c8226421141c0a10039017]⟩,⟨2,0x26528,0x111021000011,[.raw 2 0x357dff5 10 0x1370201360135013106]⟩,⟨2,11977,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,37172,0x1110012001111,[.raw 2 0x15f7f55 10 0x12d020c020306013a02]⟩,⟨2,24955,0x1011010200111,[.raw 2 0x1d77fd5 17 0x1e381e36052b01290a2216163c0d013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15432.length) := [(13486,0,0),(28533,0,1),(28239,0,2),(27970,0,3),(27579,0,4),(27446,0,5),(27447,0,6),(27857,0,7),(28302,0,8),(27728,0,9),(28162,0,10),(27000,0,11),(27932,0,12),(0x5ea27,0,35),(0xff1b5,0,56),(0x1a531,0,60),(13412,1,1),(27953,1,2),(27678,1,3),(27110,1,4),(28430,1,5),(28381,1,6),(27543,1,7),(27364,1,8),(27781,1,9),(28140,1,10),(28230,1,11),(27706,1,12),(13747,2,2),(27804,2,3),(28514,2,4),(27814,2,5),(27745,2,6),(27964,2,7),(27677,2,8),(27922,2,9),(27321,2,10),(28230,2,11),(27802,2,12),(13896,3,3),(27834,3,4),(27928,3,5),(27907,3,6),(27782,3,7),(27747,3,8),(27839,3,9),(27783,3,10),(27953,3,11),(27792,3,12),(0x26305,3,22),(0xe8810,3,24),(0x2de52,3,26),(0x45241f,3,34),(0x1e1a7c,3,47),(130,3,52),(0x2b7e56,3,53),(0x11c878,3,54),(13215,4,4),(28184,4,5),(28238,4,6),(27410,4,7),(27808,4,8),(27573,4,9),(28731,4,10),(27381,4,11),(27787,4,12),(13736,5,5),(27498,5,6),(28030,5,7),(28061,5,8),(27860,5,9),(27669,5,10),(27585,5,11),(27923,5,12),(13780,6,6),(28011,6,7),(28110,6,8),(27897,6,9),(27676,6,10),(27633,6,11),(27929,6,12),(13827,7,7),(27786,7,8),(27771,7,9),(28109,7,10),(27780,7,11),(27748,7,12),(13772,8,8),(27905,8,9),(27764,8,10),(28261,8,11),(27775,8,12),(13888,9,9),(28005,9,10),(27684,9,11),(27842,9,12),(13638,10,10),(28269,10,11),(27851,10,12),(13548,11,11),(27960,11,12),(0x5c2f8,11,46),(0x63ebf,11,59),(13876,12,12),(0x26c9e,13,46),(0x90725,15,57),(0x1a2cf,15,59),(0x1e069,17,46),(91213,18,26),(0x1f71b,18,29),(0x28949,18,35),(0x2c9ae,18,46),(0x36947,18,47),(0x1d0f7,18,59),(0x61ea9,22,36),(0x5ea76,24,34),(0xb51c0,24,36),(0x1defe,24,52),(0x3e99e,24,54),(0x93f64,24,59),(0x93c02,26,36),(0x5ceb6,26,43),(0x1dd0a,26,46),(0x25d5b,28,46),(57604,28,57),(71703,28,59),(86814,29,31),(0x6d576,29,36),(7555,29,40),(29517,29,45),(42804,29,47),(0x36ab7,29,49),(0x61a76,29,54),(0x752d8,29,57),(0x97cc1,29,59),(0x7dcc3,32,36),(40247,33,46),(0x1ca65c,34,34),(0x177ac4,34,36),(13589,34,40),(0x138f72,34,47),(0x1ce156,34,53),(0x1ee0ce,34,54),(0xc50ba,34,59),(0x57361,34,60),(0x37f0f5,35,55),(0x3d098a,36,47),(0x8cd91,36,53),(0x1087f5,36,56),(5833,38,46),(7632,40,57),(29425,40,59),(4729,41,57),(0x44278,43,53),(0x8cafc,45,46),(0xc0c16,45,60),(0x5fecc,46,49),(0xc28ac,46,55),(0xa9cae,46,56),(0x79273,49,59),(0x56ae3,49,60),(0xb2600,52,54),(66240,53,57),(1631,53,59),(0x18415c,55,60),(15077,56,57),(30364,56,59),(0xf27f4,57,57),(0xba25e,57,58),(0xa7cb9,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1222,![3,-29,16,-2,-40,16,16,-14,-6,-7,24,-5,-3]),(1202,![40,-26,-19,-7,15,15,15,0,-21,6,-16,37,-6]),(56327,![2,-3,-3,-2,2,-1,-1,3,1,0,3,-4,0])]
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
theorem conclusion : AffineWireTree.Solves t15432 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15432

namespace W113Vega13.C00.N15433
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15433
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15433.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x98f4bfd9edbcb4,0x110101000120,[.raw 2 0x35ddfdf 21 0x134020a3c05390a37021d021a0218021602120f11]⟩,⟨2,0x214f8c26a3fc50,0x110101011021,[.raw 2 0x35ddd7d 29 0x233c053b0a390f371e300a2e01280a220e21021f101d0a035019013602]⟩,⟨2,0x2b628c0cab1078c,0x1001010100120,[.raw 2 0x1f777df 29 0x13602233c053b0a390f371e300a2e01280a220e21021f101d0a035019]⟩,⟨2,0x1e5c4e7a88bea3c,0x1001010101120,[.raw 2 0x1f7775f 21 0x136020304013c0139012e022d04240223021d050f]⟩,⟨2,0x5a57ac372f5df10,0x1000120111100,[.raw 2 0x1fdf55f 19 0x53c0a390a2f0a2406180217020f190f013702]⟩,⟨2,0x617b6c844cac14,0x1001010200110,[.raw 2 0x1f77fd7 27 0x136020a3c053b05390f32052d01280a230a2204210220061c2317]⟩,⟨2,0xe31978b18a6b90,0x101101210000,[.raw 2 0x375ddff 21 0x13a020b04013c0139012e022d042402230216050f]⟩,⟨2,0x214241608e02f5c,0x1102111000,[.raw 2 0x3f5f57f 19 0x13302013c0139012e022d04240223020e050f]⟩,⟨2,0x34f05c459b50f48,0x111021000011,[.raw 2 0x357dff5 19 0x13702053c0a390a2f0a2406180217020f190f]⟩,⟨2,0x2caf712fb8975c,0x1011010200111,[.raw 2 0x1d77fd5 17 0x1e381e36052b01290a2216163c0d013102]⟩,⟨2,0x2c06e119859318,0x1000102111100,[.raw 2 0x1fdf55f 29 0x53c193b143905360534052f0a2e0221041804150411060e2319013702]⟩,⟨2,0x199cb569af625a8,0x1010010201111,[.raw 2 0x1df7f55 21 0x13c0139012e022d042402230216050f013a020b04]⟩,⟨2,0x21437fba7791558,0x110101010021,[.raw 2 0x35dddfd 21 0x13c0139012e022d04240223021d050f0136020304]⟩,⟨2,0x88ddf4456cf6f0,0x1110012000111,[.raw 2 0x15f7fd5 19 0x13c0139012e022d04240223020e050f013302]⟩,⟨2,0x20cc925f8b874f8,0x110012000111,[.raw 2 0x35f7fd5 23 0x12d020a390f361e33142e0a2b02190214041202112d13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15433.length) := [(0x1383b7cfff1f2aca,3,60),(0x46b59a8858c068,9,40),(0xf82d4ff4064b1fc,9,59),(0x22106c2dc1c9de6,11,60),(0x15bbd9b61529d5a8,12,26),(0xea091ca2943868,13,29),(0x62777e4da70ada0,13,54),(0x221fd778df45100,14,14),(0x1d1f4669e9e518,14,29),(0xcedbbd8431a0,15,34),(0x1437cd7eac2a870,15,54),(0x4692fd66e023708,15,57),(0xfc8cc6c78e74b8,16,22),(0x2f15e5ee8cc0918,16,34),(0xd296e51b4f3c99c,16,47),(0x8994652c45c3efc,16,57),(0x254c05b39da8e54,17,46),(0xf9a60816940afc,18,29),(0xc5ad4500d9d4f48,18,35),(0x758f05326b3f6a4,18,46),(0xe4a53428f66f80,18,47),(0x22e1438b5c152dc,18,58),(0x1c3fb74e0f0d50,18,59),(0x4084d815c6bfbe8,20,59),(0x3bb327874ae50f0,21,34),(0x23b21e3e9cc5590,22,22),(0x37a7152bcf43cd8,22,31),(0x2c6a98e6ffbefa8,22,34),(0x62372c3d0078f8,22,40),(0x1a13e048557d900,22,47),(0x83b412f937a4ff8,22,54),(0x395d1c4256e9d40,22,59),(0x6a110be56aec9c,24,29),(0x1e8d92024bbe8940,24,34),(0x106988084ab1c0e8,24,36),(0x666b48a08da3c58,24,52),(0x26e073c82ab5d20,24,54),(0xcbbd60521c0908,24,57),(0x10fb71275f9e7f74,24,59),(0x2a021d45accc48,24,60),(0x57d0ac8f26bfa0,25,29),(0x13a619ae71255b0,26,34),(0x58df1b8bfcd8668,26,36),(0x282bc28ff2bcd84,26,54),(0x252dcc32b899fd4,26,57),(0x6562e9460b53b8,27,56),(0x1237066d49c2de08,29,36),(0xd8b708f51c42f4,29,43),(0x289c4b082a4bf9a,29,46),(0x23e3fa8773341e6,29,53),(0x81a6dd49450ecec,29,57),(0x7f4d973d06177b2,29,60),(0x1b10b86c33472d8,30,34),(0x83f038e1ae84c,31,53),(0x51536dd3b08f3e0,32,34),(0x6bf1ad86452a248,32,36),(0x25c92cbdb518748,33,36),(0x2584a57be35d8a0,33,46),(0x132a350b9c91f72,34,60),(0xef918df77ae4940,35,43),(0x2c469365622b25f0,36,56),(0x190b89320cf29e,41,54),(0x6a40dfe95ca6a56,43,47),(0xfb468d41f59bc6,43,58),(0x697059ad8fffc10,46,60),(0x5cf8ba6d90b2f1c,47,55),(0xe69618513dc9ecc,52,52),(0x98c3dd2156c00d8,52,53),(0x135629559b8d6476,53,53),(0x12f0f1aea7b08c13,53,60),(0x321bf8b7931d2e0,54,54),(0xb32e87d0641428c,54,57),(0x4b476ea2ea8db15,54,60),(0x5f32206439bb18a,55,56),(0x1947ea72e3566a2,55,59),(0x64fe981113b3e96,57,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t15433 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15433

namespace W113Vega13.C00.N15435
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15435
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15435.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4bf5bc61c23bed5188f54,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0xd855373bd6a9f01610c0,0x110101011201,[.raw 2 0x35ddd7d 8 0x138020304013602]⟩,⟨2,0x1420ca825001e4c275ad0,0x110101010021,[.raw 2 0x35dddfd 10 0x13a0204040136020304]⟩,⟨2,0xe75811b017a279cdb9b0,0x1001010111120,[.raw 2 0x1f7755f 25 0x5390a360533052f0a2e0220021d0c1a021802101915013a02]⟩,⟨2,0xf66b3518e339e6e4ebbc,0x110101211000,[.raw 2 0x35ddd7f 36 0x373a503937351e33018231502e01280a2301a0223e200a1d14191e1602891b0136020004]⟩,⟨2,0x1076967a0edaf9a8d85ec,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,0x8014df96f1b14c0bcc4,0x1011010200110,[.raw 2 0x1d77fd7 10 0x136020a040131020004]⟩,⟨2,0x1209e165f8f667c046e60,0x1011010200111,[.raw 2 0x1d77fd5 17 0x1e381e36052b01290a2216163c0d013102]⟩,⟨2,0xe2e447253f47501d679c,0x1001010200110,[.raw 2 0x1f77fd7 21 0x136021e3a0535053101280a230a20021c0a1a2311]⟩,⟨2,0x6dce29c2a2bef0084b50,0x1001010100120,[.raw 2 0x1f777df 23 0x136020a3a053905350a31052e0221021d041a02160f13]⟩,⟨2,0x4074791e9549066b0b58,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xe5ad94938389dfb82b8,0x100101211000,[.raw 2 0x37ddd7f 17 0x131021e381e36052b01290a2216163c0d]⟩,⟨2,0x5ea554d38ade5dac5450,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0xbdf83a420384975038b0,0x111021000011,[.raw 2 0x357dff5 10 0x1370201360135013106]⟩,⟨2,0x18a3e1a89acd1848e6918,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0x22d42ac833d0ab6d9244c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360135013106013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15435.length) := [(0x683c00afb9722dee3c2c0,0,13),(0x1a28460e2ed8a713e0f80,11,14),(0x144ce4c2854ae9ac95948,11,18),(0x2a10f72faf71126472ad0,11,26),(0x1359682490c0e913ce218,13,14),(0x23d73bfb101846061d20,13,18),(0x1194b5f91a1e31afea28,13,26),(0x4d96705823a219a07170,14,26),(0xe537c16ee855e7ab5144,14,45),(0xc4d8377c2aacb177dc88,15,32),(0x29a35624f02017d16e294,15,46),(0x11d6f2e1c3747a6c8b3a4,15,53),(0x13c8d89b76f41c4007ec8,17,34),(0x392f3cd7836f2af92324c,17,46),(0xcb91ef975a8c3f89f480,18,34),(0x7a2d3d32d15c8f6a2e060,18,35),(0x183d7143daef0e7cc2876,18,46),(0x11182779e511724426bc0,18,57),(0x117bdbcef8e1994cef8d8,19,35),(0xf144df733b0b1b9dec30,19,46),(0x1d637e75782c55a7ba764,21,58),(0x150b35594c009b1df80e0,22,22),(0x3f75472e520274bf22198,22,34),(0x2d2355778f0c90999764,22,40),(0x6194435e097f9565bbb50,22,47),(0x5d6689d37edc74f1ba9b8,22,58),(0x172a284d3381cfd97de28,23,34),(0x1e378f3bca95022070790,23,46),(0x2d2e178475456d83e93c,23,57),(0x2f6b7d4fbcbefabd44020,24,24),(0x7bda5c276055bc5217460,24,32),(0x3a70560e11de98f983fc,24,40),(0x132ac5798d1d65a798434,24,51),(0x2ace965ac4f6363ada064,24,54),(0x14d773433a3a60bd4ec20,24,58),(0xae995fa2d1bd02150e38,25,29),(0x27a9f12b71fd430038ae0,25,56),(0x23053741b797e01141710,26,26),(0x7d9233605a6af834377b8,26,35),(0xc642cb3d53da630d8083a,26,46),(0x135147bbe573a4d29fba4,27,47),(0x7b6f425ca9edeb6c2b5b0,28,35),(0x676a264d9b385010bd7d0,29,49),(0x4e77671cf1dc2adf94a94,29,58),(0x112a0a2e7c8fbc232abf2,30,46),(0x514c2d1a4ba6a2f7b5510,31,34),(0x29a35624f02017d16e294,31,47),(0x1f1db5835259943e94a54,31,56),(0x514b5401390dbe319e78,32,32),(0xb6cfec9c2dfc0ea053eb0,33,35),(0x360351ad65186e7c50726,33,46),(0x172f927771d8f49deecc8,33,47),(0xdf7b2409e015278d09690,33,58),(0x1f460b33b9d1c4605074,34,39),(0x74266bb86d7067ef9244,35,39),(0x46208484ec30ef631b24,35,40),(0x8e5f836f22332b2b73d4,35,42),(0x6caf4ef53b91095815bb,38,46),(0x5bb878205dfc9322bf8c,38,47),(0x1ffa87815f14f1aad1fa,38,49),(0xef599c019c224082ea16,38,58),(0x53738b120656efa2cb8c,39,47),(0x17dcd1d97eb2c1f89bc,40,40),(0x6b1457ef8e762aadf0f2,40,51),(0xb59536c82cbbbcfba6,40,53),(0x3a74d05f4c366524cf72,40,56),(0x35f6c8008b15689def38,40,57),(0x1cf4b260806243cfdd5b2,43,43),(0x1409041f36512ef920b35,44,46),(0x1e81576ee40cd84f1cf74,44,56),(0x795fa471d36086b4fde4a,45,56),(0x2f095283e8e6fca8dd742,49,56),(0x3918a264f8bdc323a127a,53,53),(0x40fe7b9cc5572bb657d5e,53,58),(0x947197c55f6ea419cbc84,54,54),(0x40e33af83955bcb76b24c,56,58)]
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
theorem conclusion : AffineWireTree.Solves t15435 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15435

namespace W113Vega13.C00.N15436
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15436
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15436.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x746e82f8308d54b4892c561964,0x110101000210,[.raw 2 0x35ddff7 8 0x13402013a020004]⟩,⟨2,0x3a6b88a463e7ccf2ffb0be7e70,0x110101000211,[.raw 2 0x35ddff5 6 0x13202013a02]⟩,⟨2,0x3cd141639842ed88d78ac8ceda,0x110101011201,[.raw 2 0x35ddd7d 8 0x138020304013602]⟩,⟨2,0x12a0fb739a8acff6beb5359e5e,0x1001010111200,[.raw 2 0x1f7757f 6 0x13a02013202]⟩,⟨2,0x1010c7f47ca875292108ed6534,0x100102111100,[.raw 2 0x37df55f 13 0x13a01310130012c0209012b02]⟩,⟨2,0x38c71fcd3398877623363bea54,0x1001010200110,[.raw 2 0x1f77fd7 27 0x1360205350a31052e052d052b142414230a220221081c0a001e17]⟩,⟨2,0x219d9171760e05ac733b8306ea,0x1001010100210,[.raw 2 0x1f777f7 8 0x136020138020304]⟩,⟨2,0x2816d7fb1f4243599948600578,0x1011010200111,[.raw 2 0x1d77fd5 17 0x1e381e36052b01290a2216163c0d013102]⟩,⟨2,0x2378edfcd6de28f3a1609b9214,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0xa7124c6c8ce2ba8e670d530dc,0x1011010200110,[.raw 2 0x1d77fd7 10 0x136020a040131020004]⟩,⟨2,0x6110ad6ccf3c89a2630cc451b0,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360135013106013702]⟩,⟨2,0x6ba190c53ac406f4e42607e28,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,0x50198d7b5d99b297bf7ea185f8,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0x7ebd83efec1a87fffa9f5141a,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0x1d37677cd0e09c2698e0a4a94,0x110101010201,[.raw 2 0x35dddfd 8 0x138020136020304]⟩,⟨2,0xc81e4d137b5e3d74edd725666,0x100101211000,[.raw 2 0x37ddd7f 17 0x131021e381e36052b01290a2216163c0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15436.length) := [(0x19c8d075340d83bd3095bfc654,0,13),(0x2278ccf93cdb9c688f5769967c,0,29),(0xe40d272c31a3e396be4ddb9b6,0,40),(0x563ab557d2cd3549f37841e03c,3,13),(0x66cd65e864f56608615471621c,3,15),(0x80ee263fbcaa479f46e1045d80,3,26),(0x241f9548c42df3e280aadeb883c,11,35),(0x661e43b10432e499daff5fd594,12,57),(0x1a12224388b542b2deb19e9b52,13,53),(0x592fcdaa0f4ec5edae287dbafc,14,47),(0x41dfcc3693f05a8144ccf5af10,16,58),(0x147070f67192ff8d5093ee34e40,17,34),(0xa3ed9a687ddc4d172eebc47c38,17,46),(0x16b924451552d3900739ce3e08,18,29),(0xaee4d6a958506b3c182410f4,18,34),(0x11ff2ef7b2eceaea5bda8716f34,18,35),(0x364ab4c5fa7d58328700a80342,18,46),(0x4aebc163ee3a10cf79b19b5f2a,18,49),(0x8b1e60ca2a4b189576c18d9f66,21,57),(0x276c58df35f9a13867e97b2212c,22,34),(0xe2309077081aa1eccb0a53f68c,22,36),(0xa2d6aab3fa1eed148cc83c6188,22,46),(0x3d4c17b2340971e7181b7feeec,22,47),(0x8ea0d4e2cc679168eadd768346,22,54),(0x1184714a911833559f6f3a917b8,23,34),(0x4932d1c0366cb31aed9b988732,23,46),(0x5b552decb45d9bdec3d84dc70,24,26),(0x14db710cafe53ba5f2c742acfcc,24,49),(0x2c6db9e73707237f418bf375f8,24,51),(0x7230083f8a9a9f89697e05c3f8,25,46),(0x2439891ded7ddb29b82906d5a0,26,34),(0x13d1edc58a0739982ff03fa71ba,26,46),(0x55733f8e4faeb81ee837c2e4ae,26,53),(0x487b607876e4452c9d06108c74,26,54),(0x15295c75815fa1dff08ee88af4,28,36),(0x2efe4d36fb45106dcc5cfc79ca8,29,35),(0x727fc473df7df7ce184a30a36,29,40),(0x5b3e317c8bd1ec408cc9cbfa7a,29,58),(0xb1df2d739b5f7b42f9d1da7148,31,34),(0x6cb97f7418f2f1b7d0c3a98c84,31,35),(0x142f063500664c59c9e5859bc2,31,56),(0x24e782b28ced71567de0d372a64,32,36),(0x35d0602d28289310deddc0d28c,32,46),(0x11cd6b21fe22cdd5d05986c6d0,32,52),(0x19514855302e76df5f9ded78e68,34,48),(0x127c4799360c3023900e1b0dd54,34,53),(0xcefbed67f705c6afdcecd27431c,34,58),(0x7e933128665e292d24bace3aa,36,40),(0x20cf79a69aa863e556645a21816,36,51),(0x6508736a6fd8e9cdf3b51d747cc,36,56),(0xd6711398bdd5773651a7991a3,38,46),(0x79e668350eb48c6fc8a9a5f23,39,46),(0x904a0f9e90004f5419602c3d6,40,50),(0x2b901559823809e5b5357544,43,43),(0x12482bc1a28000208a1dcb0f6b,43,57),(0x84c70348d206ee3da365d5a6dd,46,46),(0xce88f6da6b323ed38e5960c695,46,49),(0x9243f71ac817a3d3e6da2c7008,46,51),(0x234feaa7056837227212c1c2f94,47,48),(0xbc251521fbe153e56d42d90830,49,52),(0xb69d2efa48ee3be6729744d226,50,56),(0x75a5f8e2e4604aca9d1e1687fa,53,53),(0x1f7a0b60c64d7d389ebd6b8c91,53,55),(0x14b069d304593e9e63882951684,54,54),(0x1ce5eeee5999f4a580c4e737e2,54,57),(0x7859c78316fb1d1bc98f44fd39,55,56),(0x3517bc321e54cf61226d4933e7,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1ef2e047c0e8eeb1790b91bf10,![1,4,0,0,4,-3,-2,1,-2,0,-3,2,2]),(0x79b28a35def4d8deae7e1dea8,![1,2,3,-1,-3,1,-1,-3,-3,-2,4,3,4]),(0x9dc1201ff359cda7a665ea6650,![4,0,-2,0,0,0,1,-1,-1,0,1,0,0]),(0x19400d28b711027e450ec517e8,![1,0,1,2,0,-2,-2,4,1,-2,3,-2,1]),(0x6ecc27cb6528d8dd2b9fdad8,![9,-19,2,26,18,40,-35,-15,7,-3,-14,-13,24]),(0x29d7f6627b22a57c6e36cd95b0,![1,4,1,2,2,-2,-1,-2,-2,1,-1,-2,4]),(0xcc0e2a06cc9c2b767ad4f7c00,![3,-2,0,-1,1,0,0,1,-2,1,-1,4,2]),(0x12f77c0e3fbd818f07dd979668,![1,1,-4,-1,0,2,2,-4,0,2,-1,-1,0])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t15436 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15436

namespace W113Vega13.C00.N15437
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15437
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15437.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,91570,0x110101000120,[.raw 2 0x35ddfdf 30 0x1340269382835283101280a233c220a21101d281a0c190e0d500001aa19]⟩,⟨2,91769,0x110201000110,[.raw 2 0x35fdfd7 27 0x134021e380a350a31012814240a22081d02191418020d78004117]⟩,⟨2,56187,0x1001010111021,[.raw 2 0x1f7757d 30 0x69382835283101280a233c220a21101d281a0c190e0d500001aa19013402]⟩,⟨2,81312,0x1001010100120,[.raw 2 0x1f777df 25 0x136020a38053705350531052e0a240a230621041d0a001415]⟩,⟨2,44265,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,26394,0x110101211000,[.raw 2 0x35ddd7f 10 0x131020a040136020004]⟩,⟨2,99134,0x110101011021,[.raw 2 0x35ddd7d 25 0xa38053705350531052e0a240a230621041d0a001415013602]⟩,⟨2,0x1faae,0x1011010200111,[.raw 2 0x1d77fd5 19 0x53605351422021d02160415020e140f013102]⟩,⟨2,36979,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,0x3579c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360135013106013702]⟩,⟨2,8042,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,26914,0x100102111100,[.raw 2 0x37df55f 8 0x131020204012b02]⟩,⟨2,35181,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020131020204]⟩,⟨2,21559,0x111021000011,[.raw 2 0x357dff5 10 0x1370201360135013106]⟩,⟨2,31947,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15437.length) := [(9557,0,0),(19855,0,1),(21770,0,2),(20036,0,3),(20664,0,4),(21406,0,5),(20494,0,6),(20291,0,7),(21446,0,8),(20202,0,9),(19921,0,10),(21076,0,11),(20737,0,12),(0xbff50,0,14),(92727,0,24),(0x1c548d,0,29),(0x774963,0,35),(0x1eece4,0,53),(0x299a83,0,54),(10307,1,1),(21075,1,2),(20585,1,3),(20646,1,4),(20996,1,5),(20327,1,6),(20240,1,7),(21329,1,8),(20324,1,9),(20460,1,10),(20451,1,11),(20200,1,12),(9835,2,2),(20644,2,3),(20840,2,4),(20217,2,5),(20877,2,6),(20783,2,7),(19972,2,8),(21024,2,9),(21177,2,10),(0x568f4,2,11),(20799,2,12),(0x85aff2,2,34),(0x117031,2,56),(9548,3,3),(21428,3,4),(21234,3,5),(20759,3,6),(19969,3,7),(21155,3,8),(20283,3,9),(20983,3,10),(19132,3,11),(20805,3,12),(0xb1089,3,29),(0x1bf3d,3,33),(0x248b26,3,34),(0x74dae,3,46),(10116,4,4),(20427,4,5),(20481,4,6),(20890,4,7),(20623,4,8),(20649,4,9),(20440,4,10),(21368,4,11),(20402,4,12),(10041,5,5),(20701,5,6),(20980,5,7),(20174,5,8),(20822,5,9),(20943,5,10),(20840,5,11),(20536,5,12),(10325,6,6),(20827,6,7),(20544,6,8),(20692,6,9),(20298,6,10),(21171,6,11),(20849,6,12),(10244,7,7),(20696,7,8),(20609,7,9),(20456,7,10),(20521,7,11),(21030,7,12),(10185,8,8),(20787,8,9),(21155,8,10),(20148,8,11),(20256,8,12),(10257,9,9),(20452,9,10),(20861,9,11),(20825,9,12),(0x4ba892,9,36),(0x5cbb0,9,56),(10096,10,10),(21023,10,11),(20314,10,12),(9742,11,11),(21519,11,12),(0x5ceff,11,22),(0xaa809,11,35),(9207,11,52),(10527,12,12),(44117,13,14),(0x94556,13,35),(0x1dd70,13,46),(25846,14,14),(40379,14,45),(12941,14,54),(0x4c8a5,14,56),(58528,17,46),(0x29e08,18,46),(94901,22,34),(0x713e7,22,47),(13852,22,53),(0x3a820,22,56),(77262,24,26),(55594,24,33),(0x439c9,24,36),(18742,24,44),(0x33dae,24,46),(0x6b792,24,49),(0x869be,26,46),(0x26e65,26,54),(81030,29,46),(0x1a684,29,49),(0x407ed,29,56),(0x32c83,32,34),(0x74cfa,32,36),(0x2579a,32,49),(0x32fab,33,46),(0x33a54,33,53),(0x12e023,34,35),(0x63439,34,36),(0xede44,34,51),(0xbc714,34,52),(0x1524f4,34,53),(0x24d04,34,54),(0x125d44,35,36),(8276,35,40),(0xdc87c,35,53),(0x2c9b35,35,56),(0x94cb9,36,53),(0x34a32,46,47),(0xa2bb2,46,49),(90243,46,51),(0x217fd,46,55),(0x7eedf,47,48),(0x4a97a,47,50),(81186,47,52),(74024,48,53),(0xc66df,50,53),(0xad13f,52,52),(0xef0b6,53,53),(0x13ce0d,53,56),(0x70b43,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(82093,![1,4,1,0,3,-1,-1,-3,-1,-1,-3,1,2]),(754,![3,2,8,40,-20,-11,-8,12,-2,2,-10,36,-12]),(268,![8,-29,2,-20,0,1,20,18,-27,12,-14,29,40]),(412,![40,18,-30,10,1,-20,6,9,-23,12,19,-12,1]),(1650,![6,-18,-26,31,18,40,-19,-8,-3,27,-35,-17,5])]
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
theorem conclusion : AffineWireTree.Solves t15437 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15437

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve15437 : AffineWireTree.Solves t15437 goal := N15437.conclusion
theorem solve15436 : AffineWireTree.Solves t15436 goal := N15436.conclusion
theorem solve15435 : AffineWireTree.Solves t15435 goal := N15435.conclusion
theorem solve15434 : AffineWireTree.Solves t15434 goal := AffineWireTree.combine t15434 l15434 goal solve15435 solve15436
theorem solve15433 : AffineWireTree.Solves t15433 goal := N15433.conclusion
theorem solve15432 : AffineWireTree.Solves t15432 goal := N15432.conclusion
theorem solve15431 : AffineWireTree.Solves t15431 goal := AffineWireTree.combine t15431 l15431 goal solve15432 solve15433
theorem solve15430 : AffineWireTree.Solves t15430 goal := N15430.conclusion
theorem solve15429 : AffineWireTree.Solves t15429 goal := AffineWireTree.combine t15429 l15429 goal solve15430 solve15431
theorem solve15428 : AffineWireTree.Solves t15428 goal := N15428.conclusion
theorem solve15427 : AffineWireTree.Solves t15427 goal := AffineWireTree.combine t15427 l15427 goal solve15428 solve15429
theorem solve15426 : AffineWireTree.Solves t15426 goal := AffineWireTree.combine t15426 l15426 goal solve15427 solve15434
theorem solve15425 : AffineWireTree.Solves t15425 goal := AffineWireTree.combine t15425 l15425 goal solve15426 solve15437
theorem solve15424 : AffineWireTree.Solves t15424 goal := N15424.conclusion
theorem solve15423 : AffineWireTree.Solves t15423 goal := N15423.conclusion
theorem solve15422 : AffineWireTree.Solves t15422 goal := AffineWireTree.combine t15422 l15422 goal solve15423 solve15424
theorem solve15421 : AffineWireTree.Solves t15421 goal := AffineWireTree.combine t15421 l15421 goal solve15422 solve15425
theorem solve15420 : AffineWireTree.Solves t15420 goal := N15420.conclusion
theorem solve15419 : AffineWireTree.Solves t15419 goal := N15419.conclusion
theorem solve15418 : AffineWireTree.Solves t15418 goal := AffineWireTree.combine t15418 l15418 goal solve15419 solve15420
theorem solve15417 : AffineWireTree.Solves t15417 goal := N15417.conclusion
theorem solve15416 : AffineWireTree.Solves t15416 goal := N15416.conclusion
theorem solve15415 : AffineWireTree.Solves t15415 goal := AffineWireTree.combine t15415 l15415 goal solve15416 solve15417
theorem solve15414 : AffineWireTree.Solves t15414 goal := N15414.conclusion
theorem solve15413 : AffineWireTree.Solves t15413 goal := AffineWireTree.combine t15413 l15413 goal solve15414 solve15415
theorem solve15412 : AffineWireTree.Solves t15412 goal := N15412.conclusion
theorem solve15411 : AffineWireTree.Solves t15411 goal := AffineWireTree.combine t15411 l15411 goal solve15412 solve15413
theorem solve15410 : AffineWireTree.Solves t15410 goal := N15410.conclusion
theorem solve15409 : AffineWireTree.Solves t15409 goal := N15409.conclusion
theorem solve15408 : AffineWireTree.Solves t15408 goal := AffineWireTree.combine t15408 l15408 goal solve15409 solve15410
theorem solve15407 : AffineWireTree.Solves t15407 goal := AffineWireTree.combine t15407 l15407 goal solve15408 solve15411
theorem solve15406 : AffineWireTree.Solves t15406 goal := AffineWireTree.combine t15406 l15406 goal solve15407 solve15418
theorem solve15405 : AffineWireTree.Solves t15405 goal := N15405.conclusion
theorem solve15404 : AffineWireTree.Solves t15404 goal := AffineWireTree.combine t15404 l15404 goal solve15405 solve15406
theorem solve15403 : AffineWireTree.Solves t15403 goal := N15403.conclusion
theorem solve15402 : AffineWireTree.Solves t15402 goal := N15402.conclusion
theorem solve15401 : AffineWireTree.Solves t15401 goal := AffineWireTree.combine t15401 l15401 goal solve15402 solve15403
theorem solve15400 : AffineWireTree.Solves t15400 goal := N15400.conclusion
theorem solve15399 : AffineWireTree.Solves t15399 goal := AffineWireTree.combine t15399 l15399 goal solve15400 solve15401
theorem solve15398 : AffineWireTree.Solves t15398 goal := N15398.conclusion
theorem solve15397 : AffineWireTree.Solves t15397 goal := N15397.conclusion
theorem solve15396 : AffineWireTree.Solves t15396 goal := AffineWireTree.combine t15396 l15396 goal solve15397 solve15398
theorem solve15395 : AffineWireTree.Solves t15395 goal := AffineWireTree.combine t15395 l15395 goal solve15396 solve15399
theorem solve15394 : AffineWireTree.Solves t15394 goal := AffineWireTree.combine t15394 l15394 goal solve15395 solve15404
theorem solve15393 : AffineWireTree.Solves t15393 goal := N15393.conclusion
theorem solve15392 : AffineWireTree.Solves t15392 goal := AffineWireTree.combine t15392 l15392 goal solve15393 solve15394
theorem solve15391 : AffineWireTree.Solves t15391 goal := N15391.conclusion
theorem solve15390 : AffineWireTree.Solves t15390 goal := N15390.conclusion
theorem solve15389 : AffineWireTree.Solves t15389 goal := AffineWireTree.combine t15389 l15389 goal solve15390 solve15391
theorem solve15388 : AffineWireTree.Solves t15388 goal := N15388.conclusion
theorem solve15387 : AffineWireTree.Solves t15387 goal := N15387.conclusion
theorem solve15386 : AffineWireTree.Solves t15386 goal := AffineWireTree.combine t15386 l15386 goal solve15387 solve15388
theorem solve15385 : AffineWireTree.Solves t15385 goal := AffineWireTree.combine t15385 l15385 goal solve15386 solve15389
theorem solve15384 : AffineWireTree.Solves t15384 goal := N15384.conclusion
theorem solve15383 : AffineWireTree.Solves t15383 goal := N15383.conclusion
theorem solve15382 : AffineWireTree.Solves t15382 goal := AffineWireTree.combine t15382 l15382 goal solve15383 solve15384
theorem solve15381 : AffineWireTree.Solves t15381 goal := N15381.conclusion
theorem solve15380 : AffineWireTree.Solves t15380 goal := N15380.conclusion
theorem solve15379 : AffineWireTree.Solves t15379 goal := AffineWireTree.combine t15379 l15379 goal solve15380 solve15381
theorem solve15378 : AffineWireTree.Solves t15378 goal := AffineWireTree.combine t15378 l15378 goal solve15379 solve15382
theorem solve15377 : AffineWireTree.Solves t15377 goal := N15377.conclusion
theorem solve15376 : AffineWireTree.Solves t15376 goal := N15376.conclusion
theorem solve15375 : AffineWireTree.Solves t15375 goal := AffineWireTree.combine t15375 l15375 goal solve15376 solve15377
theorem solve15374 : AffineWireTree.Solves t15374 goal := AffineWireTree.combine t15374 l15374 goal solve15375 solve15378
theorem solve15373 : AffineWireTree.Solves t15373 goal := AffineWireTree.combine t15373 l15373 goal solve15374 solve15385
theorem solve15372 : AffineWireTree.Solves t15372 goal := N15372.conclusion
theorem solve15371 : AffineWireTree.Solves t15371 goal := N15371.conclusion
theorem solve15370 : AffineWireTree.Solves t15370 goal := AffineWireTree.combine t15370 l15370 goal solve15371 solve15372
theorem solve15369 : AffineWireTree.Solves t15369 goal := AffineWireTree.combine t15369 l15369 goal solve15370 solve15373
theorem solve15368 : AffineWireTree.Solves t15368 goal := AffineWireTree.combine t15368 l15368 goal solve15369 solve15392
theorem solve15367 : AffineWireTree.Solves t15367 goal := N15367.conclusion
theorem solve15366 : AffineWireTree.Solves t15366 goal := N15366.conclusion
theorem solve15365 : AffineWireTree.Solves t15365 goal := AffineWireTree.combine t15365 l15365 goal solve15366 solve15367
theorem solve15364 : AffineWireTree.Solves t15364 goal := N15364.conclusion
theorem solve15363 : AffineWireTree.Solves t15363 goal := AffineWireTree.combine t15363 l15363 goal solve15364 solve15365
theorem solve15362 : AffineWireTree.Solves t15362 goal := N15362.conclusion
theorem solve15361 : AffineWireTree.Solves t15361 goal := N15361.conclusion
theorem solve15360 : AffineWireTree.Solves t15360 goal := N15360.conclusion
theorem solve15359 : AffineWireTree.Solves t15359 goal := AffineWireTree.combine t15359 l15359 goal solve15360 solve15361
theorem solve15358 : AffineWireTree.Solves t15358 goal := N15358.conclusion
theorem solve15357 : AffineWireTree.Solves t15357 goal := N15357.conclusion
theorem solve15356 : AffineWireTree.Solves t15356 goal := N15356.conclusion
theorem solve15355 : AffineWireTree.Solves t15355 goal := AffineWireTree.combine t15355 l15355 goal solve15356 solve15357
theorem solve15354 : AffineWireTree.Solves t15354 goal := AffineWireTree.combine t15354 l15354 goal solve15355 solve15358
theorem solve15353 : AffineWireTree.Solves t15353 goal := N15353.conclusion
theorem solve15352 : AffineWireTree.Solves t15352 goal := AffineWireTree.combine t15352 l15352 goal solve15353 solve15354
theorem solve15351 : AffineWireTree.Solves t15351 goal := AffineWireTree.combine t15351 l15351 goal solve15352 solve15359
theorem solve15350 : AffineWireTree.Solves t15350 goal := AffineWireTree.combine t15350 l15350 goal solve15351 solve15362
theorem solve15349 : AffineWireTree.Solves t15349 goal := AffineWireTree.combine t15349 l15349 goal solve15350 solve15363
theorem solve15348 : AffineWireTree.Solves t15348 goal := N15348.conclusion
theorem solve15347 : AffineWireTree.Solves t15347 goal := N15347.conclusion
theorem solve15346 : AffineWireTree.Solves t15346 goal := AffineWireTree.combine t15346 l15346 goal solve15347 solve15348
theorem solve15345 : AffineWireTree.Solves t15345 goal := N15345.conclusion
theorem solve15344 : AffineWireTree.Solves t15344 goal := AffineWireTree.combine t15344 l15344 goal solve15345 solve15346
theorem solve15343 : AffineWireTree.Solves t15343 goal := N15343.conclusion
theorem solve15342 : AffineWireTree.Solves t15342 goal := N15342.conclusion
theorem solve15341 : AffineWireTree.Solves t15341 goal := AffineWireTree.combine t15341 l15341 goal solve15342 solve15343
theorem solve15340 : AffineWireTree.Solves t15340 goal := N15340.conclusion
theorem solve15339 : AffineWireTree.Solves t15339 goal := AffineWireTree.combine t15339 l15339 goal solve15340 solve15341
theorem solve15338 : AffineWireTree.Solves t15338 goal := AffineWireTree.combine t15338 l15338 goal solve15339 solve15344
theorem solve15337 : AffineWireTree.Solves t15337 goal := AffineWireTree.combine t15337 l15337 goal solve15338 solve15349
theorem solve15336 : AffineWireTree.Solves t15336 goal := N15336.conclusion
theorem solve15335 : AffineWireTree.Solves t15335 goal := N15335.conclusion
theorem solve15334 : AffineWireTree.Solves t15334 goal := AffineWireTree.combine t15334 l15334 goal solve15335 solve15336
theorem solve15333 : AffineWireTree.Solves t15333 goal := AffineWireTree.combine t15333 l15333 goal solve15334 solve15337
theorem solve15332 : AffineWireTree.Solves t15332 goal := N15332.conclusion
theorem solve15331 : AffineWireTree.Solves t15331 goal := N15331.conclusion
theorem solve15330 : AffineWireTree.Solves t15330 goal := N15330.conclusion
theorem solve15329 : AffineWireTree.Solves t15329 goal := AffineWireTree.combine t15329 l15329 goal solve15330 solve15331
theorem solve15328 : AffineWireTree.Solves t15328 goal := AffineWireTree.combine t15328 l15328 goal solve15329 solve15332
theorem solve15327 : AffineWireTree.Solves t15327 goal := N15327.conclusion
theorem solve15326 : AffineWireTree.Solves t15326 goal := AffineWireTree.combine t15326 l15326 goal solve15327 solve15328
theorem solve15325 : AffineWireTree.Solves t15325 goal := AffineWireTree.combine t15325 l15325 goal solve15326 solve15333
theorem solve15324 : AffineWireTree.Solves t15324 goal := N15324.conclusion
theorem solve15323 : AffineWireTree.Solves t15323 goal := N15323.conclusion
theorem solve15322 : AffineWireTree.Solves t15322 goal := AffineWireTree.combine t15322 l15322 goal solve15323 solve15324
theorem solve15321 : AffineWireTree.Solves t15321 goal := N15321.conclusion
theorem solve15320 : AffineWireTree.Solves t15320 goal := N15320.conclusion
theorem solve15319 : AffineWireTree.Solves t15319 goal := N15319.conclusion
theorem solve15318 : AffineWireTree.Solves t15318 goal := AffineWireTree.combine t15318 l15318 goal solve15319 solve15320
theorem solve15317 : AffineWireTree.Solves t15317 goal := AffineWireTree.combine t15317 l15317 goal solve15318 solve15321
theorem solve15316 : AffineWireTree.Solves t15316 goal := N15316.conclusion
theorem solve15315 : AffineWireTree.Solves t15315 goal := AffineWireTree.combine t15315 l15315 goal solve15316 solve15317
theorem solve15314 : AffineWireTree.Solves t15314 goal := AffineWireTree.combine t15314 l15314 goal solve15315 solve15322
theorem solve15313 : AffineWireTree.Solves t15313 goal := AffineWireTree.combine t15313 l15313 goal solve15314 solve15325
theorem solve15312 : AffineWireTree.Solves t15312 goal := AffineWireTree.combine t15312 l15312 goal solve15313 solve15368
theorem solve15311 : AffineWireTree.Solves t15311 goal := AffineWireTree.combine t15311 l15311 goal solve15312 solve15421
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
    have v14847 : Valid t14847 x := by
      refine push_valid 38 t12105 ⟨negLinear l12105, true⟩ x v12105 ?_
      change 0 < evalLinear (negLinear l12105) x
      rw [evalLinear_neg, e12105]
      exact neg_pos.mpr (hneg 4921 (by decide))
    have e14847 : evalLinear l14847 x = signedMass w 3407 := eval_mask w 3407 l14847 (by decide +kernel)
    have v14848 : Valid t14848 x := by
      refine push_valid 38 t14847 ⟨l14847, false⟩ x v14847 ?_
      change 0 ≤ evalLinear l14847 x
      rw [e14847]
      exact hpos 3407 (by decide)
    have e14848 : evalLinear l14848 x = signedMass w 5767 := eval_mask w 5767 l14848 (by decide +kernel)
    have v15196 : Valid t15196 x := by
      refine push_valid 38 t14848 ⟨negLinear l14848, true⟩ x v14848 ?_
      change 0 < evalLinear (negLinear l14848) x
      rw [evalLinear_neg, e14848]
      exact neg_pos.mpr (hneg 5767 (by decide))
    have e15196 : evalLinear l15196 x = signedMass w 3399 := eval_mask w 3399 l15196 (by decide +kernel)
    have v15197 : Valid t15197 x := by
      refine push_valid 38 t15196 ⟨l15196, false⟩ x v15196 ?_
      change 0 ≤ evalLinear l15196 x
      rw [e15196]
      exact hpos 3399 (by decide)
    have e15197 : evalLinear l15197 x = signedMass w 7303 := eval_mask w 7303 l15197 (by decide +kernel)
    have v15309 : Valid t15309 x := by
      refine push_valid 38 t15197 ⟨negLinear l15197, true⟩ x v15197 ?_
      change 0 < evalLinear (negLinear l15197) x
      rw [evalLinear_neg, e15197]
      exact neg_pos.mpr (hneg 7303 (by decide))
    have e15309 : evalLinear l15309 x = signedMass w 3398 := eval_mask w 3398 l15309 (by decide +kernel)
    have v15310 : Valid t15310 x := by
      refine push_valid 38 t15309 ⟨l15309, false⟩ x v15309 ?_
      change 0 ≤ evalLinear l15309 x
      rw [e15309]
      exact hpos 3398 (by decide)
    have e15310 : evalLinear l15310 x = signedMass w 5533 := eval_mask w 5533 l15310 (by decide +kernel)
    have v15311 : Valid t15311 x := by
      refine push_valid 38 t15310 ⟨l15310, false⟩ x v15310 ?_
      change 0 ≤ evalLinear l15310 x
      rw [e15310]
      exact hpos 5533 (by decide)
    exact solve15311 x (fun j => hw.nonneg _) (weights_mass w hw) v15311
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
