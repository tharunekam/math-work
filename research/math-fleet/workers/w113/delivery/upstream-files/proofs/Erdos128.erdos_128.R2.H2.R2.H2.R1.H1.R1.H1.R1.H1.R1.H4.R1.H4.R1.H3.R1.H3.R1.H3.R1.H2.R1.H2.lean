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
def t15438 := AffineClosure.negative t15310 l15310
def l15438 : Linear 13 := ![1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t15439 := AffineClosure.positive t15438 l15438
def l15439 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t15440 := AffineClosure.positive t15439 l15439
def l15440 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t15441 := AffineClosure.positive t15440 l15440
def l15441 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t15442 := AffineClosure.positive t15441 l15441
def l15442 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,-1,1,1,-1,1,1]
def t15443 := AffineClosure.positive t15442 l15442
def t15444 := AffineClosure.negative t15442 l15442
def l15444 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t15445 := AffineClosure.positive t15444 l15444
def t15446 := AffineClosure.negative t15444 l15444
def l15446 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t15447 := AffineClosure.positive t15446 l15446
def t15448 := AffineClosure.negative t15446 l15446
def t15449 := AffineClosure.negative t15441 l15441
def l15449 : Linear 13 := ![-1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t15450 := AffineClosure.positive t15449 l15449
def t15451 := AffineClosure.negative t15449 l15449
def t15452 := AffineClosure.negative t15440 l15440
def t15453 := AffineClosure.negative t15439 l15439
def l15453 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t15454 := AffineClosure.positive t15453 l15453
def l15454 : Linear 13 := ![1,-1,1,-1,1,1,-1,-1,-1,1,1,-1,1]
def t15455 := AffineClosure.positive t15454 l15454
def l15455 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,-1,-1]
def t15456 := AffineClosure.positive t15455 l15455
def l15456 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t15457 := AffineClosure.positive t15456 l15456
def l15457 : Linear 13 := ![-1,1,-1,-1,-1,-1,1,-1,1,1,1,1,-1]
def t15458 := AffineClosure.positive t15457 l15457
def t15459 := AffineClosure.negative t15457 l15457
def t15460 := AffineClosure.negative t15456 l15456
def l15460 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t15461 := AffineClosure.positive t15460 l15460
def t15462 := AffineClosure.negative t15460 l15460
def t15463 := AffineClosure.negative t15455 l15455
def l15463 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t15464 := AffineClosure.positive t15463 l15463
def l15464 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t15465 := AffineClosure.positive t15464 l15464
def t15466 := AffineClosure.negative t15464 l15464
def t15467 := AffineClosure.negative t15463 l15463
def l15467 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t15468 := AffineClosure.positive t15467 l15467
def t15469 := AffineClosure.negative t15467 l15467
def l15469 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t15470 := AffineClosure.positive t15469 l15469
def t15471 := AffineClosure.negative t15469 l15469
def l15471 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t15472 := AffineClosure.positive t15471 l15471
def t15473 := AffineClosure.negative t15471 l15471
def t15474 := AffineClosure.negative t15454 l15454
def l15474 : Linear 13 := ![-1,1,1,1,-1,1,-1,-1,1,-1,-1,-1,1]
def t15475 := AffineClosure.positive t15474 l15474
def l15475 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t15476 := AffineClosure.positive t15475 l15475
def t15477 := AffineClosure.negative t15475 l15475
def t15478 := AffineClosure.negative t15474 l15474
def l15478 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t15479 := AffineClosure.positive t15478 l15478
def t15480 := AffineClosure.negative t15478 l15478
def l15480 : Linear 13 := ![-1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t15481 := AffineClosure.positive t15480 l15480
def t15482 := AffineClosure.negative t15480 l15480
def t15483 := AffineClosure.negative t15453 l15453
def l15483 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t15484 := AffineClosure.positive t15483 l15483
def l15484 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t15485 := AffineClosure.positive t15484 l15484
def t15486 := AffineClosure.negative t15484 l15484
def t15487 := AffineClosure.negative t15483 l15483
def l15487 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t15488 := AffineClosure.positive t15487 l15487
def t15489 := AffineClosure.negative t15487 l15487
def t15490 := AffineClosure.negative t15438 l15438
def l15490 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t15491 := AffineClosure.positive t15490 l15490
def l15491 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,1]
def t15492 := AffineClosure.positive t15491 l15491
def l15492 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t15493 := AffineClosure.positive t15492 l15492
def t15494 := AffineClosure.negative t15492 l15492
def l15494 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t15495 := AffineClosure.positive t15494 l15494
def t15496 := AffineClosure.negative t15494 l15494
def t15497 := AffineClosure.negative t15491 l15491
def l15497 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t15498 := AffineClosure.positive t15497 l15497
def t15499 := AffineClosure.negative t15497 l15497
def t15500 := AffineClosure.negative t15490 l15490
def l15500 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t15501 := AffineClosure.positive t15500 l15500
def t15502 := AffineClosure.negative t15500 l15500
def l15502 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,1,1]
def t15503 := AffineClosure.positive t15502 l15502
def t15504 := AffineClosure.negative t15502 l15502
def l15504 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t15505 := AffineClosure.positive t15504 l15504
def t15506 := AffineClosure.negative t15504 l15504
end W113Vega13.C00

namespace W113Vega13.C00.N15443
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15443
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15443.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x523d8,0x110101000211,[.raw 2 0x35ddff5 6 0x13202013802]⟩,⟨2,25579,0x110101000210,[.raw 2 0x35ddff7 8 0x134020138020004]⟩,⟨2,0x2c0b3,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,11666,0x100102111100,[.raw 2 0x37df55f 13 0x13801310130012c0209012b02]⟩,⟨2,0x20d13,0x1001010111200,[.raw 2 0x1f7757f 6 0x13802013202]⟩,⟨2,74762,0x1001010111201,[.raw 2 0x1f7757d 8 0x138020004013402]⟩,⟨2,10687,0x1001012111001,[.raw 2 0x1f7757d 12 0x1380131012b020008013402]⟩,⟨2,18336,0x100101211001,[.raw 2 0x37ddd7d 14 0x13102000401380134012b022208]⟩,⟨2,40032,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,8271,0x100101211000,[.raw 2 0x37ddd7f 23 0x13102053a05360532052f052b0a220219021806160f13]⟩,⟨2,80687,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,6911,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,17520,0x1011012000011,[.raw 2 0x1d77ff5 13 0x12b02013801310130012c0209]⟩,⟨2,53870,0x1011010200111,[.raw 2 0x1d77fd5 23 0x53a05360532052f052b0a220219021806160f13013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15443.length) := [(1593,0,0),(3911,0,1),(5527,0,2),(4897,0,3),(5209,0,4),(5172,0,5),(5079,0,6),(5234,0,7),(6418,0,8),(6384,0,9),(4425,0,10),(2756,0,11),(4549,0,12),(0x699cd,0,46),(2951,1,1),(5086,1,2),(4060,1,3),(4550,1,4),(5183,1,5),(5744,1,6),(4747,1,7),(4039,1,8),(6189,1,9),(3802,1,10),(4737,1,11),(4150,1,12),(3125,2,2),(5772,2,3),(4469,2,4),(4571,2,5),(4355,2,6),(5823,2,7),(4750,2,8),(4317,2,9),(5822,2,10),(5144,2,11),(5586,2,12),(2994,3,3),(0x1042d3,3,4),(4617,3,5),(4211,3,6),(5799,3,7),(5796,3,8),(4689,3,9),(5656,3,10),(4206,3,11),(5678,3,12),(0x468c6,3,25),(0x65a82,3,26),(0x17223a,3,34),(0x7c2c90,3,35),(0x9fda6,3,46),(0x145846,3,47),(0x1883f,3,55),(0x37c078,3,56),(2891,4,4),(5065,4,5),(4843,4,6),(4654,4,7),(5600,4,8),(4058,4,9),(5976,4,10),(3593,4,11),(6467,4,12),(2311,5,5),(5603,5,6),(4848,5,7),(4699,5,8),(5433,5,9),(4479,5,10),(6264,5,11),(4279,5,12),(2516,6,6),(4636,6,7),(4111,6,8),(5882,6,9),(4118,6,10),(6254,6,11),(3953,6,12),(3113,7,7),(5013,7,8),(4740,7,9),(5993,7,10),(3655,7,11),(5355,7,12),(3037,8,8),(4338,8,9),(6141,8,10),(5699,8,11),(5700,8,12),(2034,9,9),(4723,9,10),(4907,9,11),(4663,9,12),(2168,10,10),(5545,10,11),(4916,10,12),(1364,11,11),(5462,11,12),(2923,12,12),(0x3b030,18,46),(23590,22,26),(45493,22,29),(0x64821,22,34),(0x17222f,22,36),(0x9a1d3,22,47),(33796,22,55),(0x1a79e,22,58),(0x26203,24,24),(0xe8f3f,24,46),(0x22dd9,24,53),(0x369d8,26,46),(98746,26,53),(15286,28,46),(0x1705ae,29,35),(20997,29,40),(11080,29,46),(37795,29,56),(0x620ea,31,46),(0x79d9a,32,36),(0x5d8ce,33,34),(0x5c4f4,33,46),(0x22f54,33,53),(0x21d741,34,51),(0x21bbf,34,52),(0x7997d,34,54),(0x9802b8,34,56),(0x24f4ea,34,57),(0x15359d,35,36),(0x4ad103,35,43),(0xa145e,35,52),(29772,36,40),(0x14c4af,36,46),(0x56eb7,36,47),(0x59a88,36,51),(0x247475,36,53),(0x1b099d,36,54),(35410,40,52),(22904,40,58),(0x35832,43,43),(0x132f50,43,56),(0x79dee,46,49),(0x42f9a,46,51),(0x8da6b,46,57),(0x27b23,47,48),(0x2d6d3,47,51),(0xa8397,47,52),(0x82b90,47,57),(0x98c2f,47,58),(0x93e6f,51,53),(0x98552,53,54),(0x55ef6,53,56),(0xaa81c,53,57),(0xeee88,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2405,![40,0,-34,-5,3,2,4,-8,11,3,10,-5,-3]),(94,![11,40,1,-21,-39,7,24,11,-39,25,-22,-7,-37]),(1280,![4,-1,6,4,0,-40,31,8,1,-5,7,-5,5]),(799,![18,-3,30,-2,-40,5,-1,-16,32,-32,-8,30,-9]),(427,![40,15,6,-3,20,-10,-9,-33,-26,7,2,23,18]),(12872,![1,4,-2,1,-4,2,2,-2,-1,-3,4,-4,2]),(443,![37,-15,22,40,14,-18,-25,29,18,-11,15,-30,12]),(1102,![12,26,-15,-8,30,-17,-10,-20,-35,21,-5,-6,40]),(755,![40,9,-9,6,-5,0,-1,2,-3,-27,-11,27,1]),(485,![32,10,-15,3,24,-19,-19,7,-23,18,7,40,1]),(1075,![26,4,15,5,-22,1,1,2,22,-40,0,27,-26]),(742,![37,17,-22,1,-18,10,9,-15,-12,-14,40,-29,23]),(495,![1,11,-27,-15,0,22,19,-40,-4,6,-25,13,-16])]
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
theorem conclusion : AffineWireTree.Solves t15443 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15443

namespace W113Vega13.C00.N15445
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15445
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15445.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4b27c938760116b2,0x110101000211,[.raw 2 0x35ddff5 6 0x13202013802]⟩,⟨2,0x644467202da482d0,0x110101000210,[.raw 2 0x35ddff7 8 0x134020138020004]⟩,⟨2,0x5d59153f5ae39726,0x120101011001,[.raw 2 0x37ddd7d 12 0x13b0201380134012b022208]⟩,⟨2,0x185468d3f866e2c8,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x2d38902a3fc17bb6,0x1001010111200,[.raw 2 0x1f7757f 6 0x13802013202]⟩,⟨2,0x1644f0c4765c5f16,0x120100111100,[.raw 2 0x37df55f 12 0x13b01380134022208012b02]⟩,⟨2,0x6ffc7dd9fd56ca8,0x1011012000011,[.raw 2 0x1d77ff5 27 0x12b02053a05390538053505310a2c02210220021f021802121917]⟩,⟨2,0x7bd41c38b21ab58,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0x144ca65f2c2c6934,0x1021010100110,[.raw 2 0x1f777d7 12 0x1380134012b022208013b02]⟩,⟨2,0x24f5336fe236296,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,0xff829df80f3fd5c,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0x26e78a33b8a333aa,0x101101210000,[.raw 2 0x375ddff 33 0xa3b05370f363235052f0f2c01280a240a220a1d021914184119013a0222020c06]⟩,⟨2,0xfec1ace1f024704,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b02013b01380134022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15445.length) := [(0x5a29cd47e05499e8,3,13),(0x331a6dd89edb216c,3,15),(0x17391a84b30ed5b6e,3,46),(0x179d2bf52663bbf80,11,13),(0x113a4a79d5f185f30,11,26),(0x304ba78f931b1960,14,24),(0xc5188001d20d4364,14,34),(0x67b24faa37b9044c,14,36),(0x2132abd8ca1fad3c,16,24),(0xb7259f893e230548,16,56),(0x2847e9abe1de35a0,16,58),(0x1d596944736a24d4,16,59),(0xd649f2eb05442894,17,34),(0x25ae41a2f1e9970c,18,34),(0xb99c76d42ad74882,18,47),(0x3a824a280a64f062,18,55),(0x5d7070dfe152bf2,19,53),(0x5108bd7940c1d6fa,21,53),(0x29000d7dcc160920,22,22),(0x1977ca211c8f952c,22,24),(0x195e0cfa37ae0fc58,22,34),(0x820ef104c39af7b4,22,47),(0x72dfe87793fd11aa,22,52),(0x452f52cbd4a4e6b2,22,58),(0x7e6fcbaac01fc244,23,34),(0x32a6c924befae238,23,53),(0x26874509306a54b0,23,55),(0x48b5a1595279a858,24,24),(0x86ecb968fb46ff8,24,39),(0x15ba73c543b871e8,24,40),(0x93725f27b6b2e0ce,24,47),(0x1000278e20044de6,24,52),(0x329c14b61b376668,25,29),(0x19c3a91bac326c18,25,43),(0x15cb595ffe1f201e,25,53),(0x172b0263e1b780f84,26,34),(0x11574c92b44b4e420,26,46),(0x4f10a43dc938f22e,26,57),(0x34e15ec8a53c28b8,27,55),(0x2f5ef819ab3e1cd2,29,45),(0x1e4d2ec1bd6530b0,29,47),(0x3146403920408fc4,29,49),(0xc060db8ccc25ed46,29,53),(0x64ed63c1a9752bde,29,55),(0x269fdffa388fb8a84,29,56),(0x924dc5abade1ffa6,29,57),(0xf00b5d687d31dad2,29,58),(0x138d38f3fd078d154,29,59),(0x92e917171698090c,31,34),(0x13b1317b612ec67a4,31,47),(0x9a4ab1aeb4ddb73e,31,55),(0x27a814d18b1b7a808,32,36),(0x11e822cd2a7f428e,33,46),(0x68057ef75d39d4d8,33,53),(0x4052ccc73d11fdb4,34,40),(0x657b0889ca5919e6,34,58),(0xd6bc0ba5f383087,38,53),(0xe49f419cb88dd63,39,53),(0x6dd6fd42e520f93,40,43),(0x3b3807c5a1c4114a,40,52),(0x19104efe01c9db16,40,59),(0xc799cbb0d2080bd,41,53),(0x157931e8568019b6,41,59),(0xf14b03d06bf95f7,42,43),(0x99db9f9b1401420,42,52),(0x3d6b9f825ebe928,42,53),(0x17e1c22cb9693eb1,42,55),(0x22533029c7c87ca60,43,43),(0x10b9c8018281a982,43,55),(0x176f13079add64f1e,46,46),(0x18010748187f7693,46,49),(0x23476167f33c0277,46,51),(0x6288b4e0f88ebd08,47,48),(0x1e95917213b80937,47,57),(0x30eb9ef84e9082077,52,52),(0xb0d315ce84e8a115,52,53),(0x1a16b25e6085a9c,52,58),(0x29750f3b58ce7aed,53,55)]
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
theorem conclusion : AffineWireTree.Solves t15445 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15445

namespace W113Vega13.C00.N15447
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15447
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15447.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2139475d8e94c79a74,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13c02012b020b04]⟩,⟨2,0x4c30f1469ef3a501d8,0x1001010111200,[.raw 2 0x1f7757f 6 0x13802013202]⟩,⟨2,0xaa95a2b32f40a0b274,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13c02012d020904]⟩,⟨2,0x2c9209779895b9c278,0x110101000211,[.raw 2 0x35ddff5 6 0x13202013802]⟩,⟨2,0x5fc8a3166241abfb88,0x110101000210,[.raw 2 0x35ddff7 8 0x134020138020004]⟩,⟨2,0x567b133bd7f4fab7c,0x110101010201,[.raw 2 0x35dddfd 8 0x13602013b020304]⟩,⟨2,0x727ce58e0c4070384,0x1001102111000,[.raw 2 0x1f5f57f 25 0x143c05351e330f2e142b041902180414061204113c15012d02]⟩,⟨2,0x3337976df272054d70,0x1001010200110,[.raw 2 0x1f77fd7 29 0x13b02283a283719324131032801822214210a20101c0a190a16019b17]⟩,⟨2,0x150111e467be2de098,0x1001010200111,[.raw 2 0x1f77fd5 39 0x13b02000402c53a323502933303903101e12f04a62e09290b2809b02201c8205a1d321609fb19]⟩,⟨2,0x893edea780ddaf508,0x1001010100210,[.raw 2 0x1f777f7 8 0x13b020136020304]⟩,⟨2,0x20a31e360f421d858,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013c02]⟩,⟨2,0x4a19b228d8b93cffa8,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013c02]⟩,⟨2,0x48e18f1dcadc84bf24,0x101101210000,[.raw 2 0x375ddff 33 0x537193632350a31052f052c01280a240a220a1d021914184119013a0222020c06]⟩,⟨2,0x7ac5a772a0dce9c78,0x1010010201110,[.raw 2 0x1df7f57 37 0x13b013a012e0222080537193632350a31052d052c01280a240a220a1d021914187800411b]⟩,⟨2,0x13107a45d4ee61c7f8,0x110012000111,[.raw 2 0x35f7fd5 25 0x12d02143c05351e330f2e142b041902180414061204113c15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15447.length) := [(0x3b355522465b463ab18,3,13),(0x161b70f07fe91ff27e0,3,25),(0xb115bc7f220f3623b8,3,26),(0x3d900218108f23334,9,40),(0x79b60d3a6f0b2162d0,11,26),(0x1581bba7a14f5b9f0ec,13,43),(0x10524752ae99cf5ee98,13,46),(0x9b4d3066f2731c4f40,13,57),(0x111759d163bf743c844,13,59),(0x15fadc6a79358644fc0,13,60),(0x2d99faba5bc0155058,14,14),(0x41ba63b83a546249f8,14,53),(0xb4ed9272340caa004,14,55),(0x6bb007cc2d2c808a74,16,58),(0xa02e099ee35c231f52,17,53),(0xf75e4e618b8783f2,18,40),(0x614e86ae39db6262aa,18,53),(0x244ef6a138676748,18,54),(0x7a91ec3fc1e72f69a8,18,55),(0x1d9614346e00d7c9468,18,58),(0x11f1f8b510fb7c97948,20,58),(0x9f7fbb3decfe15f460,21,34),(0x2e403288896f3a5928,22,31),(0xad7224d35a0e333878,22,36),(0x8a321285c4b3afca18,22,43),(0xbd17f4126a52628e8,23,34),(0x604b3fd1a682559638,23,53),(0x96c3f7d9e2b4ee55a8,24,24),(0x6bf05d8311a84ecba,24,40),(0x6024807454feac4d84,24,51),(0xe477e70f89f5701570,24,58),(0x14bce237a12e9393208,24,60),(0x931dccc7a21f8e8ff0,25,29),(0x5f941153669a9807d4,25,46),(0x36e67f6a982c58c64c,25,53),(0x50919674d2128629858,26,34),(0x5366ee766946b67c30,26,46),(0x8d3718f68ec719dcd0,26,59),(0x1288ba4e89ab7cc4d8,27,31),(0x1bde5814e90c1911e0,27,40),(0xc225badd44d5f9082c,27,53),(0x34e4c91bcd4363c928,27,58),(0xaf201e16a406cdaa38,28,36),(0x1069ebb5ecda5e0e484,28,46),(0x2a1f1481b35fd36138,28,55),(0x79e9ceddaf7c26a94,29,40),(0x65c19b614220a76f1c,29,53),(0x123de96001eda8ee288,29,56),(0x56bf22ed8626fabbd0,29,60),(0xa36f42c620c7014e20,31,47),(0x8b2b4ed523ba04672c,31,52),(0xe2942a3b71969e0f40,31,54),(0x19e63f6ead6d1d87b0,31,58),(0xa6877e2b9fb6ba8d48,32,34),(0x4c221de02178165f0c,32,43),(0x7eea87cc0a01c03f64,32,46),(0x3ad62456faeac15b58,33,34),(0x2881c8d2b29eef3f8,33,53),(0x5cba02b931061e5110,34,38),(0x3c3544feafa14ca29c,34,40),(0xa1b86895e76ec5584,34,41),(0x1115160a22b00f0bdb0,35,43),(0x1573e66c6853cca0c8,36,38),(0x2e175f3780e49c680a0,36,54),(0x1a971ebfbf4099ed45,38,53),(0x4aed4024075108d69,40,46),(0x133e4a97d7a630be,40,52),(0xd23875fe21446e674,40,55),(0x954743db29bfa6dc4,42,53),(0x22966080597cf3fa970,43,47),(0x1749a1ba414ce20e236,43,54),(0x2486b605d13e8e7135e,43,56),(0x1d01c83444313575362,46,49),(0x2fe7e26c40c7908cf10,46,56),(0x1e8a0f6730d24b7c6d8,52,52),(0x1e35d9c9d497b4c7ebc,57,57)]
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
theorem conclusion : AffineWireTree.Solves t15447 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15447

namespace W113Vega13.C00.N15448
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15448.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x28652c4e04122f963c52282b96a,0x110101000211,[.raw 2 0x35ddff5 6 0x13202013802]⟩,⟨2,0xd96b5438ab4c048a6523f323768,0x110101000210,[.raw 2 0x35ddff7 8 0x134020138020004]⟩,⟨2,0x670ce954ae5fa2e660835d734e2,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404013c02]⟩,⟨2,0x4fe8b3807b66ed62b6ae27a4672,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013c02]⟩,⟨2,0x3ba0e5e476a0883f33cc01249a,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x430ee91c7868202c18dce9e2ff0,0x1001010111200,[.raw 2 0x1f7757f 6 0x13802013202]⟩,⟨2,0x6e7e0b0c3287e804a2b76c62f12,0x111021000011,[.raw 2 0x357dff5 8 0x13c020138022404]⟩,⟨2,0x2742f4ad9d277670f1a65586ace,0x110101010201,[.raw 2 0x35dddfd 8 0x13602013b020304]⟩,⟨2,0x30a353fd0543a41fd66d6720274,0x110101011201,[.raw 2 0x35ddd7d 8 0x136020304013b02]⟩,⟨2,0x3a1cb99b227e8fb34d08d3b04c2,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0x1ff0fd98a96af2bdecade08d86,0x1011012000011,[.raw 2 0x1d77ff5 27 0x12b02053a05390538053505310a2c02210220021f021802121917]⟩,⟨2,0x36b4056e526b3e8f0bd11a36d46,0x1001010200110,[.raw 2 0x1f77fd7 29 0x13b02283a283719324131032801822214210a20101c0a190a16019b17]⟩,⟨2,0x216111a929386f1f312639c6c1e,0x1001010200111,[.raw 2 0x1f77fd5 39 0x13b02000402c53a323502933303903101e12f04a62e09290b2809b02201c8205a1d321609fb19]⟩,⟨2,0x1d8d6cf6b4fc3ce7fc34f2240d4,0x1001010100210,[.raw 2 0x1f777f7 8 0x13b020136020304]⟩,⟨2,0x23dcd2315efff8c5398e2493df6,0x1010010201110,[.raw 2 0x1df7f57 38 0x13b013a012e022208053c0537193632350a310a2c01280a240a220a1d02191418018200461b]⟩,⟨2,0x4c8e1cfb7a57e4839703e21e11c,0x101101210000,[.raw 2 0x375ddff 33 0x537193632350a31052f052c01280a240a220a1d021914184119013a0222020c06]⟩,⟨2,0x1034e50ce617c1c1d02c28a35cc,0x1000102111100,[.raw 2 0x1fdf55f 14 0x13b013a0139013701330a013c02]⟩,⟨2,0x2307c072053660ecbbccf8265a,0x1010010201111,[.raw 2 0x1df7f55 33 0x13a0222020c060537193632350a31052f052c01280a240a220a1d021914184119]⟩,⟨2,0xae715384f14cf6138ba7328518,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15448.length) := [(0x18f7fde40604cc98102be4ab6c6,0,40),(0x38c5b77f1eba59d5ff0c34ed5bc,3,40),(0x69fae80d938c7135adfa858f68e,14,47),(0x1e988b9bbb523c99466e465d572,14,52),(0xd6eafd0bc0b7fddcbe327382e10,14,53),(0x12ff596ad6bf42e1d7a0b969db8,15,22),(0x50d266d0eea842a0d3988956f0,15,24),(0x10b184fbe973e3e8d917feb0d824,15,46),(0x5b299928abb880b6291ffa68930,16,22),(0x48586709aba41aae1b724bd8bb4,16,54),(0x16d7b82cac3e9a965600a1449e22,16,58),(0x101f9aec0db3db7fbf834dc5a400,17,34),(0x1817b7584f2b9416e6343c7b0a8c,17,46),(0x7ae22442321df08d9cfd4287744,17,53),(0x7f23c977ea3e78ad5a835a6f4d0,18,47),(0x7552091329b0e546ea7c379ed76,18,54),(0x11c948f8b31399ceda149fbfc6e,18,55),(0x87c01f83fe1326927e20be23b0a,19,55),(0x2351d7caad1d6b5461b797bbab0,20,47),(0x14073876c62abbf5c2e88c5fdee,20,58),(0xb33a95581d550841786b8f72014,21,34),(0xc7035ef25678fde9958e4288426,21,46),(0x10ba5c5bc21d1431a3534c26a454,22,26),(0xc5a90b93bb7b0bbc2bb09fcea44,22,34),(0x157a4fd83f162a7a219870079f64,22,47),(0x13f4101ea21cd6d3678e25a1955e,22,55),(0x2c4684d4ba53c33922e247d9684,22,57),(0x151b38071938d989e6f552c5868,23,29),(0x404be0c2b068f18c68f266327ac,23,34),(0x88c30581c5c2537098a563777b0,24,24),(0x466bd2595e0d27b677631701f5e0,24,34),(0x24a865031df614be09491e8901c,25,29),(0x7e5c5f633a06f6d1a46673be878,25,46),(0x5765de98ae698a7eb1e28bb104c,25,53),(0x1df1baf024cfcff58371e5d14120,26,34),(0xf1ed1b7bab03de90edba3c185b4,26,46),(0xc49c1c51091b1dd6c304833bc90,26,57),(0x10a33ea7721bf7e6da7527e17da,27,47),(0x336368a2ec6854f4f40a6de746c,27,53),(0x51fada3f4ba81b7845a5607c590,27,58),(0x9b815e1e421029636339f28e90,29,40),(0x12be64768737d0b355262ca373d4,29,49),(0x1324111f6c8b93037527c01df1b6,29,53),(0x1767f87d6fb020b37b677cb9a756,29,55),(0x2a50b9b8cdefdc752622d72dceb4,29,56),(0x2096600fa79849b4a1ae9efd4cf8,29,58),(0x65aee89995c09fd1357eb3df41a,31,53),(0x133f31b258b9f1257a7c64dbc030,31,54),(0xc635c577f7ea12979d042a1af54,32,34),(0x27f4afc23bf71baa19ff247627ac,32,36),(0x12363c98a669f6d3fa007df947d0,32,46),(0x18527db3269c458085648c487e8,32,53),(0xbd436b5c1a8af3f55fcc3bfda70,33,53),(0x986928b6f39fa9b621f311ac422,33,55),(0x1eb7ff79e564499d1b4754e3486,34,38),(0x53e5099433efd1088f339f03daa,36,38),(0x4fd5596f2ab41487a3d38ef9ab96,36,54),(0x14387352260d8403a22a6cdc0b0,38,53),(0x65650dd49a833cdd49504ab03e,39,52),(0xb837e73c0ad377faac554d9d20,39,53),(0x113861cba2c382628e0a372b994,40,60),(0xec6b849f36e9c13438105f4b4,42,52),(0xee6089682612bcac5a80b5e618b,47,48),(0x1b28454fddeaebff4731c013c499,52,59),(0x1190ea4c3fe7e0adb032e1cb5324,53,53),(0x1eebb79441e8f91ad420d287a850,54,60),(0x33010dd275a74ebe1bac193b302,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x66cf2e8946a0ee73d987077e474,![0,4,-1,0,3,-2,-2,1,-2,-1,-2,2,2]),(0x274253435e2ea132d6d7fbd1a0,![1,-1,-4,1,1,0,0,4,2,0,-1,0,-4]),(0x35dc4c0aeef1a6c56619e719f4c,![1,1,-3,2,2,1,0,-3,1,2,-1,-4,1]),(0x4287f1b409693d561b7125eb384,![3,-2,-1,-2,2,4,-2,-4,2,-3,-1,4,0]),(0x4bf4a982a2e29499525422e18,![11,11,17,-2,-12,35,-40,17,-11,9,-11,-17,-10])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 132
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t15448 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15448

namespace W113Vega13.C00.N15450
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15450
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15450.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x482d976c87625c59f90,0x110101000210,[.raw 2 0x35ddff7 8 0x134020138020004]⟩,⟨2,0xc28cdd1186499945968,0x110101000211,[.raw 2 0x35ddff5 6 0x13202013802]⟩,⟨2,0x7617631955b69ddde14,0x1001010111200,[.raw 2 0x1f7757f 6 0x13802013202]⟩,⟨2,0x4b04624d1aa6de43a0,0x11021000011,[.raw 2 0x3d7dff5 10 0x1390201380224020b06]⟩,⟨2,0x65507ac1a7b0e55f914,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0xb86165973d475541c,0x100102111100,[.raw 2 0x37df55f 13 0x13801310130012c0209012b02]⟩,⟨2,0x410509c8b84052f64ac,0x1100120111100,[.raw 2 0x17df55f 10 0x1380224020b06013902]⟩,⟨2,0x26bfd14a7b962442870,0x21010101110,[.raw 2 0x3f77757 27 0xf3a0a380536053505341e220221021f0218041614031417013702]⟩,⟨2,0xe25cbfce678e30596c,0x1120101010001,[.raw 2 0x17dddfd 27 0x137020f3a0a380536053505341e220221021f0218041614031417]⟩,⟨2,0x8974770b7b14a772ef8,0x111021000011,[.raw 2 0x357dff5 10 0x139020b040138022404]⟩,⟨2,0x683477873f70576f0,0x1011010200111,[.raw 2 0x1d77fd5 23 0x53605340a2b1e22021a021802160215020e1413013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15450.length) := [(0x11483b1d7b6bdc0aa65c,0,14),(0x1d9e65cfccc150c1cbc0,0,29),(0x31213ae2b162d01e650,3,13),(0x15f0e95809f665cbc124,3,15),(0x461f919c766b1168f34,3,26),(0x389c7b8ff0d35b3307ac,3,32),(0x7f57d5e5517c3eb95ca,11,45),(0x3c76ddd6ca1b9121cd50,12,35),(0xc074929fdb0428e8a2a,12,54),(0x81222ccaa1f6c48dcaa,14,45),(0x59ade60474ed9630ed6,14,55),(0x7a52f21b95b1c1dc9a4,15,34),(0x5cb16ec7f80b042b4e8,15,46),(0x3ca719eaa4a523d9a1c,16,34),(0x4e9106e27f49b7f377a,16,46),(0xd5b3ebd16bbae27379e,16,54),(0x29d492c9b72782198f0,18,55),(0x5f4ed5b7f9305d6d61a,18,58),(0x1a006b5131b123efdda,19,58),(0xa46df030b5773455d90,20,58),(0xb5fcd3549ff004e17b4,22,26),(0x3dc790a3f270a2b72480,22,35),(0x3ffba77a6bf7e63a161c,22,36),(0xfe6ba1cc67c6aa5d1f4,22,47),(0x39976e9419a6c7628b2,22,49),(0x1c0fb2e2d1d7f918af4c,23,34),(0x21057c8c8aa40daccf4,23,58),(0x46266d0f04306ef1cd8,24,24),(0x1ee1704192e1c40c0888,24,34),(0x50e47cc082283246ad8,24,46),(0x9663e69e48e4ca6c9e0,24,56),(0x1312f49a94d88dac4a68,24,58),(0x1cbcc2cb87d4ef830744,25,46),(0xfd026ef92e5546b7b9c,25,53),(0x53e964e4efeb68dc8c8,26,34),(0xe3bb60069720daf97c,26,46),(0xaa357f3ae04d3ee8534,27,53),(0x1aafe62d227eee419d90,28,36),(0x8b0481fbc9af21b4a6c,28,53),(0x58e05b7e810aa0cec2c0,29,35),(0x664e81c3ecb97ccf324,29,49),(0x1ff7c53c5cccf4d7a6e,29,53),(0x5e9aa5183ba09b64702,29,54),(0x1a09d8b9d742bf1e591c,29,55),(0x3bb90e5dd7eb354e9824,29,56),(0x55c941252541717de88,31,31),(0xa40595acd088b74809c,31,34),(0x49e9b3cd02df959f728,31,52),(0xea9a20a21a70a204a22,31,53),(0xc7ca06eebbea3631b28,31,55),(0x82cbb989bf255d28b1c,32,34),(0xdd54f4d44b1d0a389a0,32,36),(0x565ab98e19d948e054,32,46),(0x3955cc24d53a3207ee2,32,53),(0x7308f7e313ba005a79c,33,46),(0x131913a4f210526c2ada,33,53),(0x4a43175da8e785e59f44,34,49),(0x8b0762f7d521414cb3e4,34,56),(0x750c82bacec21b1e6c,36,40),(0xaec330ad9f54d8f21e4,36,52),(0x82456d6a9a152c7759d6,36,54),(0x77a0beec842695459e4,36,58),(0x3a44b6661bd5bca5a7,39,58),(0xb97120ea5dcc24bc19,42,53),(0xa5b8e8be4b415859444,45,53),(0x5ca262c4db133ed5054,46,46),(0x840eaf7e7174a4693e3,46,49),(0x3f8537f46ed6bdd28a0e,48,55),(0x1a4f9c2665c9d3b8012b,48,57),(0xaec4fe202205c2a52a4,49,52),(0x983bccb6bae0e55963b,50,55),(0x21ecc9c746aab86565fa,50,57),(0x581d80fcfd6e15a6ed6,52,52),(0x13e7070258a8420a890c,53,53),(0x7e136f690bfbdcea675,53,54),(0x15b1e3efc252ce159586,53,57),(0x2931f5038d567d8f9021,55,57),(0x2dad10ec995272902b4f,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xc80e05facde777650,![40,20,-24,40,0,-7,16,-7,7,-8,-7,-7,-35]),(0x97e028bf84e954028,![0,40,-5,1,34,-27,-22,5,-28,0,-10,22,17])]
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
theorem conclusion : AffineWireTree.Solves t15450 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15450

namespace W113Vega13.C00.N15451
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15451
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15451.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x84e476ef83c4c9937c27c8,0x110101000211,[.raw 2 0x35ddff5 6 0x13202013802]⟩,⟨2,0x1d1a734c5c8cbc05a0c5f4,0x110101000210,[.raw 2 0x35ddff7 8 0x134020138020004]⟩,⟨2,0x448e87af7eb4078fc3bb4,0x11012000011,[.raw 2 0x3d77ff5 15 0x13902013801310130012c040c020b]⟩,⟨2,0xbc8acec93c8c428413008,0x11021000011,[.raw 2 0x3d7dff5 10 0x1390201380224020b06]⟩,⟨2,0x5653adad37c20ad3507b54,0x1001010111200,[.raw 2 0x1f7757f 6 0x13802013202]⟩,⟨2,0x543fd7c1a2cc402efbc14,0x1001010111201,[.raw 2 0x1f7757d 8 0x138020004013402]⟩,⟨2,0x258bd0f2c445d2384785d0,0x1100120111100,[.raw 2 0x17df55f 10 0x1380224020b06013902]⟩,⟨2,0x52544f0972ef6efc8a108,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224040139020b04]⟩,⟨2,0x368911732939cde3759944,0x111021000011,[.raw 2 0x357dff5 10 0x139020b040138022404]⟩,⟨2,0x336e67ef910da008e90708,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0xb074295fa06032491ac88,0x1011010200111,[.raw 2 0x1d77fd5 23 0x53605340a2b1e22021a021802160215020e1413013102]⟩,⟨2,0x105fcd3ac287eb45b04b8c,0x1120101010001,[.raw 2 0x17dddfd 14 0x13702013901380134022202030a]⟩,⟨2,0x1bb58f4d22d19d9405c90,0x1101211001,[.raw 2 0x3f5dd7d 12 0x133020004012f0222020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15451.length) := [(0x1099af1d3e7274b8f2d9b88,3,15),(0xdda75734a940a4b3f6eea8,3,25),(0x122d17d433ed828db814d60,3,32),(0x9f93b2d93a124deae170f0,3,33),(0x556c9253dba0fd870e15150,12,35),(0x19c9e09999e9cfc9af9273c,12,47),(0x1aa7be2b443dae257e51b9c,12,56),(0x9a07383373d206c80a7b1c,14,55),(0x826f104fb0326166cfbc2c,14,58),(0x194f4d725d1ce09314bebc,16,46),(0x15cdb25fb7ad0b5b0a94dc,16,47),(0x169afd4b8446dbfcdbeca8,17,34),(0x346c271cbaa973bdf0eff0,18,34),(0xee79cdb310cf11091b45ac,18,57),(0x39fce8b7eb27add006fcd0,19,46),(0x39d54793632e28df6937c0,22,26),(0x177eb51502695155052c8,22,33),(0x29fe93cfe696f16fc6fb7f8,22,35),(0x25f42a7c4fa7df6e00dbb40,22,36),(0x266ddcf10814b4e722a8ec,22,45),(0xba3b36b2337b2928a3968c,22,47),(0x2c96f79284db992d221f2c,22,49),(0x431d4d599ccde9922b0b54,22,55),(0x51fe9e9844c705f62c5be8,23,34),(0x384f72364099e5d8be003c,23,46),(0x57c26880903490dd34aa36,23,53),(0x490fe8a5f4627472fb0378,24,24),(0x1a8de5c0c826d8b8a906180,24,34),(0x656c5a063bb3021bd56ce8,24,46),(0x3715c0ade504c25f7db38,24,51),(0x121328b100664489e16012,24,53),(0x3f56d1e76539beb7c13d60,24,56),(0x605f65c6ba32d4fd973d34,25,46),(0x6733368a65607017aea206,25,53),(0x180cdcb61d5f41320a15f34,26,34),(0x90aa708679403f3082fd24,26,46),(0x154bfb278485e2a1a34fbe,27,53),(0x3f7b66a5a236e9c1e5687c8,29,35),(0x46467322471e4589080b0,29,40),(0x2f9b9639709b619c33083e,29,53),(0x1032542df6c36c7cb2d0330,29,55),(0x1e388706db5a5bff979a01c,29,56),(0x7fdac26c34900db233208,29,57),(0xb1870dff5633de5e88ec8,31,31),(0x777eb9bda219ac215a98e8,31,52),(0x93a23c650d151629062b0e,31,53),(0x62c19ca98cc715f90bf234,31,57),(0x84511339cbc5db8f4ad7a0,32,36),(0x3876756cde5521ccc935e4,32,46),(0x2e96ee53e8a323f3354508,33,46),(0x62aaa9fba93b4ec235aff4,33,53),(0x101aeede6ffa29218d2d2a,34,38),(0x3f0a5b327f92d925571d01c,34,49),(0x38e008ea13588ba89598ce2,34,56),(0x247bf75c92b679a4d9dea0,36,40),(0x189d012375f8bcef37ca39c,36,46),(0xc3913bdb1b34db39b9582c,36,52),(0x86a4200df318f6aab4376bc,36,54),(0xcf1f6e852185107374df8,40,52),(0x210cf47f6760485d2727c,41,46),(0x40ba79b54be9ae0940562,42,53),(0x23bb1b4e64c2fd8c0b8b6,42,57),(0x1e264a87c120c874107b1b6,43,57),(0x1b19a8bcb14b8a59d14186a,44,53),(0x18252fb694768aa76108afe,46,49),(0x611df0374faf756c2a6516,46,58),(0x1640c3ddd27c1a443b6b248,48,55),(0x73f6b9c7345f8a1524cd1c,50,50),(0x9a66ca373be57029988295,50,53),(0x1ad4d0dda193cc01baad2f4,50,57),(0x9039af85203ac2ec161904,52,52),(0x2c5943471dea04fba04c0a,52,53),(0x6adac1c62a5d3bf5d5fbc5,53,54),(0xdd1b7da17dbdd215b148ca,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x23e383953cbfb3c36db6c0,![1,4,0,0,4,-3,-1,-2,-2,1,-2,1,2]),(0x322ad83eb4ad64a383eae0,![0,1,-1,0,0,1,0,-2,2,-1,0,-4,1]),(0x11050ac5e430ab888faa0,![40,14,-6,18,-5,5,6,-13,8,-24,-7,14,-20]),(0x6437d1a9cfb4fe482c0,![10,6,7,-40,-14,8,-7,-13,-3,-24,26,21,31])]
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
theorem conclusion : AffineWireTree.Solves t15451 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15451

namespace W113Vega13.C00.N15452
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15452
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15452.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xb708659,0x110101000021,[.raw 2 0x35ddffd 25 0x138020f35192f192e0a220220041d1a1a02190a1806143715]⟩,⟨2,0xc87661d,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x7a414ab,0x100102111100,[.raw 2 0x37df55f 8 0x131020204012b02]⟩,⟨2,0x4d84dd8,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x4f54a62,0x1001010111120,[.raw 2 0x1f7755f 25 0xf35192f192e0a220220041d1a1a02190a1806143715013802]⟩,⟨2,0x9cdde7,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0x470cdd1,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,0x465a484,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,0x130c677,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0x5fc34bd,0x100101211000,[.raw 2 0x37ddd7f 23 0x13102053605340a2b1e22021a021802160215020e1413]⟩,⟨2,0x190e536,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15452.length) := [(19095,0,0),(38966,0,1),(37751,0,2),(37468,0,3),(37790,0,4),(37983,0,5),(38125,0,6),(37775,0,7),(38100,0,8),(38214,0,9),(38267,0,10),(38236,0,11),(37815,0,12),(19587,1,1),(38215,1,2),(37838,1,3),(37714,1,4),(38127,1,5),(37867,1,6),(38317,1,7),(37526,1,8),(37654,1,9),(38983,1,10),(38300,1,11),(37481,1,12),(19092,2,2),(37542,2,3),(37151,2,4),(38074,2,5),(38023,2,6),(38307,2,7),(38967,2,8),(38194,2,9),(37801,2,10),(38086,2,11),(38071,2,12),(0x9ab8beb5,2,34),(19131,3,3),(38783,3,4),(37932,3,5),(38396,3,6),(37601,3,7),(38595,3,8),(38988,3,9),(37208,3,10),(0x8c94562b,3,11),(38437,3,12),(0x2a8ccbe4,3,15),(0x7b9b8cd,3,24),(0x2bd50140,3,45),(0x1c5eef08,3,49),(0x773f9eb9,3,55),(19581,4,4),(38152,4,5),(38513,4,6),(37810,4,7),(38176,4,8),(38899,4,9),(37776,4,10),(37807,4,11),(38198,4,12),(0x16f6e22,4,40),(0x7bcacf30,4,53),(18999,5,5),(38288,5,6),(37813,5,7),(38614,5,8),(38399,5,9),(37603,5,10),(38286,5,11),(37835,5,12),(19233,6,6),(37738,6,7),(38234,6,8),(38113,6,9),(37835,6,10),(38342,6,11),(37782,6,12),(19247,7,7),(38131,7,8),(38405,7,9),(38287,7,10),(37852,7,11),(39178,7,12),(19023,8,8),(37469,8,9),(38091,8,10),(38362,8,11),(38089,8,12),(19030,9,9),(38462,9,10),(37889,9,11),(38681,9,12),(19280,10,10),(37995,10,11),(38353,10,12),(19226,11,11),(37504,11,12),(19889,12,12),(0x16502ac9,12,47),(0x1fb4a583,13,35),(0xaa1140,13,43),(0x153c1a18,13,55),(0xca780a3,14,47),(0x1e5fe44,15,47),(0x9518784,17,47),(0x2728403,20,47),(0x43ac5,21,34),(0x50e7506,22,24),(0xaecfbcc,22,26),(0x2ccf8a47,22,34),(0xb64eace,22,36),(0x165a708d,22,47),(0x20d95ef9,22,49),(0x103bace5,22,55),(0x15b4167,23,47),(0x9ef2f57,24,24),(0x2d6c0db,24,32),(0x2fe9b54e,24,34),(0x369e5f26,24,35),(0x15ac1b2,24,40),(0x37745596,24,46),(0x26c55949,24,47),(0x107f8ada,24,53),(0x1d10b6c8,24,54),(0x17798b03,26,35),(0x1a58f447,26,46),(0x14319d1a,27,47),(0x25f77919,29,35),(0x109203e,29,40),(0x103ff3a8,29,56),(0xc10d7f7,31,46),(0x217e11f,31,47),(0x548c51f,32,34),(0x2e80f6b,33,34),(0x124f607e,33,46),(0xd120de9,33,47),(0x20676cf,34,38),(0x3dcff175,34,46),(0x2db78da8,34,48),(0x5e0ea087,34,51),(0x35a82722,34,54),(0x1df2a186,35,49),(0x30d50eac,35,56),(0x14672214,36,53),(0x644e96c9,36,54),(0x3fd4be,40,54),(0x86859a5,43,55),(0x274d8a18,44,46),(0xaaa5517,46,47),(0x2a7c00a2,46,49),(0x1a73c050,46,51),(0x15241d0a,46,53),(0x21366049,46,54),(0x4c90cddb,46,56),(0x17913ad4,47,55),(0x2b8260fb,49,53),(0x12b601df,49,54),(0x11d4cf37,53,54),(0x2ba06816,54,56),(0xf164641,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x503bd,![10,-6,27,5,-32,-2,2,-8,5,-8,-40,40,31]),(0x1a440bb,![3,4,-2,3,3,-2,-2,1,-3,1,-1,4,0]),(0x102539,![8,-9,30,31,4,28,-4,7,-31,-40,24,3,-4]),(0x3d4b37,![6,3,-2,-1,0,9,14,-22,9,-9,-11,13,-40]),(0xcd46a,![22,34,-40,4,31,-13,2,-12,-31,23,15,-3,-7]),(0xb52b7,![12,2,40,-6,24,-14,-9,-11,-23,-4,-8,20,32]),(0x1d679,![40,-23,8,27,7,-3,2,33,-3,-6,17,2,-13]),(0xa0aa4,![9,-17,-14,-38,-9,-32,1,28,17,30,13,-16,40]),(0x1714f5,![20,40,16,-33,-39,-4,-15,9,-9,-23,28,8,-17])]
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
theorem conclusion : AffineWireTree.Solves t15452 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15452

namespace W113Vega13.C00.N15458
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15458
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15458.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xb648a87,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x99d0274,0x120100111100,[.raw 2 0x37df55f 12 0x1370136012e022208012b02]⟩,⟨2,0x114beb1,0x110101010201,[.raw 2 0x35dddfd 10 0x1360201380137012b06]⟩,⟨2,0x13a84e93,0x110001000211,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x2f889c1,0x1001110110200,[.raw 2 0x1f575ff 23 0x53b05360535052b0a240a220818020d0a11013b020304]⟩,⟨2,0x3ddedf0,0x1001110111200,[.raw 2 0x1f5757f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0x999f891,0x1001010201110,[.raw 2 0x1f77f57 41 0x1380137012b0602f73b01af3a02f73601af3101291d2803902408cc225020461d0a1c01961907b619]⟩,⟨2,0x11e9cff,0x1001010101210,[.raw 2 0x1f77777 10 0x1380137012b06013602]⟩,⟨2,0x4d2280,0x1010100211100,[.raw 2 0x1ddfd5f 16 0x1390137012e02240801350207020006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15458.length) := [(0xc7338,0,0),(0x18e387,0,1),(0x18e492,0,2),(0x18e64b,0,3),(0x18e56c,0,4),(0x18e3af,0,5),(0x18e3da,0,6),(0x18e4cb,0,7),(0x18e3a4,0,8),(0x18e3b3,0,9),(0x18e2a6,0,10),(0x18e650,0,11),(0x18e314,0,12),(0x512823f9,0,13),(0x49fb4a3,0,40),(0x5268ce8d,0,49),(0xd8112,0,59),(0xc7226,1,1),(0x18e324,1,2),(0x18e3bf,1,3),(0x18e3bf,1,4),(0x18e45f,1,5),(0x18e42f,1,6),(0x18e2c0,1,7),(0x18e43c,1,8),(0x18e448,1,9),(0x18e429,1,10),(0x18e19f,1,11),(0x18e571,1,12),(0xc723b,2,2),(0x18e4ed,2,3),(0x18e2cf,2,4),(0x18e508,2,5),(0x18e4c6,2,6),(0x18e1c8,2,7),(0x18e338,2,8),(0x18e326,2,9),(0x18e41f,2,10),(0x18e139,2,11),(0x18e591,2,12),(0xc732e,3,3),(0x18e568,3,4),(0x18e3a3,3,5),(0x18e3bd,3,6),(0x18e4a3,3,7),(0x18e39a,3,8),(0x18e38c,3,9),(0x18e298,3,10),(0x18e62c,3,11),(0x18e302,3,12),(0x3b54817,3,40),(0x5cdd55c1,3,47),(0x34e1863,3,49),(0xc7201,4,4),(0x18e568,4,5),(0x18e568,4,6),(0x18e1a1,4,7),(0x18e3eb,4,8),(0x18e3f1,4,9),(0x18e294,4,10),(0x18e282,4,11),(0x18e1f6,4,12),(0x42a663c4,4,53),(0x447e7697,4,60),(0xc714d,5,5),(0x18e28f,5,6),(0x18e692,5,7),(0x18e47c,5,8),(0x18e46a,5,9),(0x18e38c,5,10),(0x18e793,5,11),(0x18e310,5,12),(0xc714e,6,6),(0x18e6a4,6,7),(0x18e46f,6,8),(0x18e489,6,9),(0x18e3a0,6,10),(0x18e7a5,6,11),(0x18e31e,6,12),(0xc70df,7,7),(0x18e311,7,8),(0x18e2ff,7,9),(0x18e4d3,7,10),(0x18e007,7,11),(0x18e375,7,12),(0xc722c,8,8),(0x18e46b,8,9),(0x18e391,8,10),(0x18e33d,8,11),(0x18e2bd,8,12),(0xc722d,9,9),(0x18e397,9,10),(0x18e35b,9,11),(0x18e2bb,9,12),(0xaf47b669,9,34),(0xc72f6,10,10),(0x18e316,10,11),(0x18e602,10,12),(0xc703e,11,11),(0x18e112,11,12),(0xc7479,12,12),(0xa5b3066a,12,59),(0x9775f6,13,24),(0x1db195e6,13,46),(0x34e45ae,13,56),(0x7c9c759,14,36),(0x1ee9c2ac,14,55),(0x1fe89851,15,46),(0x33dbf47,15,55),(0x21415ac,16,55),(0x8b41360,17,46),(0x13b406a8,18,46),(0x2735b0b3,18,59),(0x5591923,19,34),(0x10bf6f18,21,55),(0x24f75870,22,59),(0x110bed57,23,34),(0xb1e44f5,23,46),(0xc894e8ce,24,34),(0x167814e,24,40),(0x29fd59ed,24,46),(0x114797ba,24,53),(0xadce56e,24,59),(0x1be0156e,24,60),(0x17b77876,26,34),(0xad562fc,26,36),(0x12a1e384,26,46),(0xa4241c4,26,55),(0xf0f2330,27,46),(0x24687cfb,28,34),(0x213a1716,28,36),(0xbc1397c,28,46),(0x76ab17,29,40),(0xa2a6846,29,49),(0x5e64bfe,29,51),(0xec34717,29,53),(0x11833913,31,36),(0x6396e00,31,55),(0xe97034e,32,36),(0x4815cef9,33,34),(0xe1a66fd,33,36),(0x523c5e9,33,55),(0x3295c0d,34,38),(0x1000d74,34,40),(0x4e798dc,34,41),(0x1495d973,34,57),(0x484bb425,36,48),(0x54416aff,36,54),(0x9cd41011,36,55),(0xd4143daa,36,56),(0x267fb107,36,57),(0xf90d293d,36,59),(0x9882408,40,59),(0x23c03e,41,46),(0x20cfb723,43,43),(0x18351967,43,58),(0x1640de33,46,49),(0x8a5afb0,47,56),(0x1c0b06ec,47,60),(0x5506a9c4,55,56),(0x163d35ab,55,59),(0xf110598,56,59),(0xbc87cdff,59,59),(0x35073010,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3009f1c,![1,-1,-2,1,0,3,3,-1,-2,-2,1,-4,-2]),(0x50d900,![0,0,1,0,3,0,0,-3,1,1,-4,2,-3]),(0x899c2,![9,-14,-22,9,-21,27,27,-27,-8,-8,5,-40,-7]),(0x94329,![12,-9,-9,12,15,8,8,-5,7,7,-20,21,-40]),(0x37cc20,![1,-4,-4,1,-4,4,4,2,-2,-2,3,-2,-3]),(0x5cb48,![13,-39,-40,13,-36,40,40,18,-16,-16,25,-21,-29]),(0xbb55b,![10,40,-25,10,-7,-2,-2,0,-8,-8,15,-27,35]),(96501,![14,14,-40,14,35,2,2,7,23,23,-25,-2,-26]),(0x1e750,![40,-7,19,40,8,0,0,0,-15,-15,-14,10,8])]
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
theorem conclusion : AffineWireTree.Solves t15458 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15458

namespace W113Vega13.C00.N15459
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15459
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15459.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xba6684fcf483f65d895d0e,0x111101020010,[.raw 2 0x355dff7 23 0x53a05370535052e0220081d04180210040d1413013c02]⟩,⟨2,0x694caaed3e4d404a56df4b6,0x110101000210,[.raw 2 0x35ddff7 8 0x13402013c020904]⟩,⟨2,0x475766283e2134360b12d84,0x1001010101120,[.raw 2 0x1f7775f 35 0x1380137012b060a3c0a3b05370531052f0a2e052b2824142202210e1d0219020d281b]⟩,⟨2,0x8426d262ad0a8ed3450a66,0x1100100111200,[.raw 2 0x17df57f 10 0x1380201370136012b06]⟩,⟨2,0x9e098e9e1016ef7565e90a,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x1a3d4e3643e34185a4d6574,0x1000110111200,[.raw 2 0x1fd757f 29 0xf3c053a0531052f052e1e24021a02190c180210020f2d17013b020904]⟩,⟨2,0xc194a8e22099eead06c0e2,0x1011012000011,[.raw 2 0x1d77ff5 21 0x12b02053c05370a310a2c02210220021f04111e11]⟩,⟨2,0xa4396e09cf252a6431ce0e,0x11011000211,[.raw 2 0x3d75ff5 10 0x1370136012b06013802]⟩,⟨2,0x62df48b9bceaeba835e53c,0x1110111200,[.raw 2 0x3f5757f 39 0x7d3c323a03db3701c8363231192f0129092864240a1f6e1d01b418140f048d1b013b0138012b06]⟩,⟨2,0x1ed839cebc11b896be2f51e,0x120100111100,[.raw 2 0x37df55f 12 0x1370136012e022208012b02]⟩,⟨2,0x15175c9361668ecde52d4da,0x111001000211,[.raw 2 0x357dff5 29 0x13b0209040f3c053a0531052f052e1e24021a02190c180210020f2d17]⟩,⟨2,0xb827546a322ba49a4e9202,0x110002000111,[.raw 2 0x35fffd5 26 0x13b026433642e012804270a1f1e1e321950183c171e0d02f715]⟩,⟨2,0x983ac40db66aefb33c456,0x110001000211,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x20c40ee4fa86c57df5c39a0,0x110101010021,[.raw 2 0x35dddfd 35 0xa3c0a3b05370531052f0a2e052b2824142202210e1d0219020d281b01380137012b06]⟩,⟨2,0x87fade2e4385643730e08c,0x101101210001,[.raw 2 0x375ddfd 44 0x53c0a3623350f2c01280a240a1d0c185a003213143c0f3a0f370535052f142e0a2b1e2204160410020d1e17]⟩,⟨2,0x17c48f8765a0b27355faba8,0x1001112110001,[.raw 2 0x1f575fd 26 0x3236032a022832240a1d28191e181e1701af11013b0137012e06]⟩,⟨2,0x3e62e65693b973fc40dfbc,0x11011200011,[.raw 2 0x3d75ff5 34 0x1af3b02f73a02f73701c82d01291d2802de22461d0a1c019619501604bf17013802]⟩,⟨2,0xe95f35bd2bbe09804c0cc,0x1110010200110,[.raw 2 0x15f7fd7 14 0x138012f012b0222080133020004]⟩,⟨2,0x6c5db03673e3c3fbc8858,0x1011010200111,[.raw 2 0x1d77fd5 33 0x193c323a3239192f192b042a01290196220a1b141a0a183216140d01fa1b013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15459.length) := [(0x57548d24f250fe346043c4,11,41),(0x3d478916cb0e6b7e7b59d90,13,14),(0x10e8329ca987005458c531e,13,43),(0x1341729c853d7b6c2828024,14,24),(0x19337549e0fdc42effc4554,15,18),(0x1f6dac78c7c89f3f49de958,15,24),(0x16cb82f4105b2ffbf36d43c,15,31),(0xe164ac9e7c757995500c7a,15,56),(0xb88ea3916396a713c4c378,16,26),(0xa99573c7822c9ec0f83a5f8,16,60),(0x5c17dfb8018234a62887ae,18,40),(0x33cdd16e8d1edbc16581eee,18,47),(0xb8e72782e5247b6db743ea,18,57),(0x28744f985075bbe17e77a72,18,59),(0x462168dbcbc2d849a9ea0a,19,59),(0x1e9aa59c352e49aa2493168,20,53),(0x7594d305d3936f54b90f4c,22,22),(0x7a63aac837e22a22cbacc,22,24),(0x5011114a03b2629fcc6078,22,40),(0x4b86a5f5d7140798abf83aa,22,55),(0x8eeb125f396992ca74d6cbc,22,60),(0x35371aaa49ff5c96e283b80,23,34),(0xa2911f95892379115f76a96,23,53),(0x43de47cb2a86bf6b17ec84,24,38),(0xbc82dbee156821a9ef5600,24,40),(0x3932eebcefa2ff9d85368a,24,42),(0x1fca1c9e3963eb4e8df0448,25,29),(0x44f2cfb41bb5f0338f7f086,25,46),(0x9d85e4c9578fb09b167caa4,26,34),(0x4501fba0e84b2fbfaf6fada,26,53),(0x199ea2b7053f10605395b4,27,27),(0xbc2d5014ea26fc63023834,27,40),(0x15a516f95a6fbf5f06bf810,27,58),(0x26b7ce378aa785664f17d4e,27,59),(0x14dd337b269e9f3dea6d24,29,31),(0xf77eb974b26003e208786,29,41),(0x6d1349cf1431d0b602f54,29,42),(0x55dca3b0f9cff4cdc767270,29,44),(0x32d96d983ababecb25cdbde,29,47),(0x13a02974419475534c3aee4,29,49),(0x4cd01d317db693c09233546,29,59),(0x1c3123490c55cbcce15c57c,30,34),(0x19c3f885b755b11d5650ca,31,40),(0x243e9589c5fab97b7cfe4c2,31,47),(0x2971ea0401a7be3e58e2e14,31,54),(0x4a38b186af27af494a19396,31,59),(0xe1891a4862ae5e670ae2be,32,46),(0x8deed690ee38db51a2bf858,33,46),(0x149520e4a9f52bf6937b3e6,33,53),(0x454b297b8fd612292d80008,34,38),(0x66605580106d7e59299a22,34,39),(0x17365dfda54e8c692e589ec,34,41),(0x4a7f19f3fc29e7895a2fbc,34,42),(0x5bda789f0fb9a3c8484e1d0,36,38),(0x15e1dff458e352156d2ace7,38,46),(0x143395b76597988a908d140,38,53),(0xb69d6d548bd03808a17aea,38,55),(0x192997dcc422c600a3414b2,39,43),(0x10305ba64d92ad6ddbb80ec,39,46),(0x610387bff98b1a79c6e426,39,53),(0x1c2f0e80f79cd21eb05fcc0,39,55),(0x27b8b79d73f7102068f09c7,39,59),(0x1576a0f08620507aedd7abf,40,43),(0x8512cd699f7ac9d6bd078e,40,46),(0xd31b0794060dece4f9b153,40,58),(0x7776396cedbcb0d1ed9e85,41,46),(0x2d0626717bc88527df587,41,53),(0x389d523ab388311b41a4bb,42,55),(0x802a5305a15a49e7a29a97,42,58),(0xc4fff0636ae39da5b98dd1,42,59),(0x6f875f32bb6a252a15b7a71,43,43),(0xe7ac869fe41551d905d780e,58,58)]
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
theorem conclusion : AffineWireTree.Solves t15459 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15459

namespace W113Vega13.C00.N15461
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15461
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15461.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1a18a2bc41b90502c684,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13c02012b020b04]⟩,⟨2,0x357f62ab1a0af751ca3a,0x1000100111200,[.raw 2 0x1fdf57f 19 0x13c020a370536052d021c021b040e020d140f]⟩,⟨2,0x19b1cc5d665a80de5b48,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402013b020004]⟩,⟨2,0xaf7becef43ede0a414,0x1000100211101,[.raw 2 0x1fdfd5d 35 0x13c020004193a01963701963501af2f072908281e20141d28160a140a0f140d02c519]⟩,⟨2,0x1ca55858b977ccc96118,0x1001210111000,[.raw 2 0x1f7757f 6 0x13b02013202]⟩,⟨2,0x81559863ac364961f8a,0x1001210111001,[.raw 2 0x1f7757d 8 0x13b020004013402]⟩,⟨2,0xc6a1dc009f6bc57f188,0x120100111100,[.raw 2 0x37df55f 12 0x1370136012e022208012b02]⟩,⟨2,0x755a8de51ec5ba5a3c,0x110101010201,[.raw 2 0x35dddfd 10 0x1360201380137012b06]⟩,⟨2,0x12a749fe2d9192f8f18,0x111011200010,[.raw 2 0x3575ff7 35 0x193a01963701963501af2f072908281e20141d28160a140a0f140d02c519013c020004]⟩,⟨2,0x542088304d1bf7be21e,0x1001010201110,[.raw 2 0x1f77f57 16 0x1380137012b0601360131012b022208]⟩,⟨2,0x272ce6df3e17d9fb3c6,0x101101210000,[.raw 2 0x375ddff 18 0x13b0136013506013c012d012b022202030a]⟩,⟨2,0xb05d9631fca47fd8266,0x1011010200110,[.raw 2 0x1d77fd7 27 0x53a0a3905370535052f0a2b0a2204180410020d14150131020004]⟩,⟨2,0x106cba91aa246d03caa2,0x1001010101210,[.raw 2 0x1f77777 10 0x1380137012b06013602]⟩,⟨2,0x10cb56a00d4e1d883206,0x110012000111,[.raw 2 0x35f7fd5 25 0x12d02143c05351e330f2e142b041902180414061204113c15]⟩,⟨2,0x1582a51c72bff116b8c,0x110012001111,[.raw 2 0x35f7f55 31 0x12d020304503c0f3a1e364135322b022814240a1d06191618020e040d5019]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15461.length) := [(0x6a5b6a341a9f1d2b95e,0,38),(0x204869e0bc2c6dc342f8,0,40),(0x32f75d8e7524c80cbe0,0,41),(0x2e03a713b11ba5427210,3,26),(0x22443b803fca78535b20,3,33),(0x3a888d966116667d7908,12,26),(0x70044250cb0432367b8,13,22),(0x2e9629b05fe0f9114800,13,34),(0x920965d84c187f20bb3e,13,43),(0x5b26976279e2940e4c84,13,46),(0x51936217cba6229dd9fe,13,53),(0x2123b0383c15f3510ef6,13,56),(0x46851bc8cd542f10848,14,14),(0x127f90b9832ffbc42e3c,14,46),(0xcd4f32e537f978f709c,14,53),(0x193d09a2ca8d304857f8,16,47),(0xe8010cb3fa16cba511e,16,57),(0x18a292a5fb456ada2908,16,60),(0xbb6ad65cfce057642ce,17,46),(0x17b60be294dc7daa9222,17,53),(0xc7957a786f4f3722f59c,18,35),(0x2c188dd92240b75f43c,18,40),(0x27737857533576e052fe,18,45),(0x5ca679a04b265348922,18,47),(0x3aa0801f57f917290440,20,55),(0x8badb6510f6e15da2d4,22,26),(0x5d1e452515142df903ee,22,45),(0x3d780a4ef0fcf5583c1a,22,47),(0x4020d5ce2ce6b6f4064,24,34),(0x5e2644f51b137a486c6,24,40),(0x3dc4a65e6f3f6ae7997c,25,34),(0x3b45a15bbb9bfb2f2b70,25,46),(0x251b2818bcff1966e2b0,25,55),(0x1d3c8a1b12f214a8e00e,25,59),(0xf024b2e55d9857fa404,26,29),(0x5da64b8d2516467cffc,26,34),(0x529ed42a7310051c5bb0,26,46),(0x2154195e33f74338fa08,26,56),(0x1c9b4788d6cf22d189d6,26,59),(0x7aa8d6f4347336869db4,26,60),(0x3a00203f493959b02e,27,40),(0x18657e197b5e56706670,28,58),(0x1620bdb5815d0e33a168,29,29),(0x1196906e8cc3daebf0c4,29,34),(0x4f2c1527dfedf3f9bd4c,29,36),(0xf84458c1243e0f9ceaa,29,49),(0x18a00700c4655ef77ff4,29,53),(0x6fb454fb82ef6eda6d3a,29,60),(0x201c0656333c52c46f0,31,40),(0x4d82cba1bea96a1a1dcc,31,45),(0x7d97058cc08f7751b62,31,54),(0x952c755711bd82f7da34,32,36),(0x117d92a38a562179fc0e,32,43),(0x7426b46c8dd52beab7c2,32,46),(0x107be9d3e31ca3e7300c8,33,34),(0x6b471df34756201f1504,33,36),(0x24161654264733a1d18e,34,38),(0x89f2eaeef1b4d18f3e8,34,41),(0x12c2573f1db6f43a4d9c2,34,57),(0xbf43bc22b722add6e9e4,36,54),(0x51eb4bf3d7f76b9f6a20,36,57),(0x336b26a6a65ebb8874c,38,46),(0x3756aa891ebbca4d062,39,46),(0x6dd376bb93bda16293f,39,55),(0x31ad2ad18216c909799,40,43),(0x453467fb94053943477,40,58),(0x9be52656d91f599c7de,40,59),(0x9a95c1041c9a03633af,41,55),(0x6cd2d82a09f7be52e99,42,55),(0x81668b558a0f8f9c0c74,43,57),(0x74c6cd17578f74cb6670,46,46),(0x617f474c9362e93ad47e,49,58),(0x1a10b1c7718689d9ca72,49,59),(0x9fce5093c5aa4cd342b2,53,54),(0xd60024e88e477024732,57,59),(0x4d35cff60b0f45a17fdb,58,58)]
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
theorem conclusion : AffineWireTree.Solves t15461 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15461

namespace W113Vega13.C00.N15462
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15462
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15462.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x399d11efe064cd45843e28,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x661b013feb9328aeab35dce,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013c02]⟩,⟨2,0x1eff9e3a3387c6b58c18c0c,0x211011000011,[.raw 2 0x3d75ff5 6 0x13c02013802]⟩,⟨2,0xb856316e4bc5e34ce1f204,0x120100111100,[.raw 2 0x37df55f 12 0x1370136012e022208012b02]⟩,⟨2,0x67f34d10dadc25ae1fe03ae,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402013b020004]⟩,⟨2,0x1a2ebb9a8441d7d687779fa,0x110201000111,[.raw 2 0x35fdfd5 6 0x13202013b02]⟩,⟨2,0x1abdfcac3d3fb5917c5ef92,0x1001010201110,[.raw 2 0x1f77f57 16 0x1380137012b06013c01390131022408]⟩,⟨2,0x28eec1b681b0bc8f460b18a,0x1001210111001,[.raw 2 0x1f7757d 8 0x13b020004013402]⟩,⟨2,0x2eba9e0db4a6b1cbd5bca90,0x110101010201,[.raw 2 0x35dddfd 10 0x1360201380137012b06]⟩,⟨2,0x4a311f0321b78a599decac,0x110012000111,[.raw 2 0x35f7fd5 21 0x12d020a3a05350a330f2e04190618041606121e11]⟩,⟨2,0x105787b9fdbb5819454befc,0x1001010101210,[.raw 2 0x1f77777 10 0x1380137012b06013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15462.length) := [(0x31a29ea7be18beb688d5e14,0,13),(0x1be8fcab68e5d21f5ad4c3c0,0,25),(0x63f1f56f0bc83703fad250,0,26),(0xdb6bdb34b8a5f925e4bfcd4,0,32),(0x24340dbd8651831a91b7028,0,40),(0x3ea4dd341cc11d4e0e641ae4,0,54),(0x1994b1d8fe8f8269231d3834,0,57),(0x22e159bc60845495f707e712,3,47),(0x628db1967183f224ac3db1c,4,53),(0x363a42e82fb66bf2c918c28,14,34),(0x1cd8e58cc31440becf1d908,16,55),(0x240253b16131583d39a3c96,16,56),(0x1411a51a21b2d7591c2b2c2,16,58),(0x1de67dfb453055de7bfdf000,17,34),(0x70a993a71d9b514f43c7a00,17,46),(0x40e553f2c671f2f1e5a68e6,18,49),(0x1edc32ea89646e117c13ebe,18,57),(0x4de1e24bd28c5cfbf8e03b8,21,34),(0xa69a43b13785992f25506e6,21,46),(0x2a6649efe1063127bf1637c,22,34),(0xbf45b691a8ad56bf540ca2c,22,47),(0xf7aa3a54dbf22c6aafb7d18,22,56),(0x7f14777b32b92c70b44b7e4,24,34),(0x75397a6e3ba98389d18eb74,24,43),(0x383b2dba524d5035c6b05d0,24,53),(0x5d20624f5d347b05467edec,24,59),(0xe3aa57817407a03445f0440,25,46),(0x3b930cfe5f4d53725792ccc,25,53),(0x1ac3cafa4000897d295291e4,26,34),(0xc1afab1d0dd8f8c8e0e4c1a,26,53),(0x72f12fdf68aaed9cd70ad1e,26,58),(0x36020c63872f86d6b20d426,27,55),(0x12030196be91cd6578581d4,29,29),(0x1ee25475da5997a30b9b0c8,29,31),(0x8cad1122a6006fdf39a6f6c,29,36),(0xe88079233f5bef6a744b7a2,29,47),(0x103bf56c01f04a911c4bcf2,29,49),(0x489f217214676b3bca2cdfe,29,54),(0x9a4bbe9716d8259e8cf967a,29,60),(0x10f2efaa16fb5a0d15f7e0a,31,60),(0x14576a12b6b30ad1171784b0,32,34),(0x19e77236981b348f2183e158,32,36),(0xa41f13d7bcc1e3c3f5900b8,32,46),(0x284942d6198c3b211797c2c,33,36),(0xaf0ae2bef85ccb6bf69fda6,33,46),(0xd8a4c67d6d739539cf636,34,42),(0xb69d578f5e52be65cfbb244,34,56),(0xe1bcb195d8893d8f71813e0,34,57),(0x3893ae8f2971f89050f8a966,34,58),(0x3d3f945973924a0eeee94960,36,47),(0x21540311fe50221792b5ffa,36,53),(0x1732e9abcbdcec44f015dd5e,36,57),(0x342ca0c2051c99bdeae4da0,36,58),(0x13b10c240fac6947206e394,40,59),(0xd4febf4a55610790fbdd9a,42,55),(0x1c5fe7e80babcbfc3969a5,43,47),(0x587ce42974b82b18f011c80,43,55),(0x1325407b0f28dfed37621f0d,43,57),(0x5a45dafc19fdc039e72ba78,46,46),(0x16a94fe294d58469d953c7fc,46,53),(0x87a2919f410de45295bebc9,46,58),(0x8b641aa888ea2ecd3366f85,47,53),(0xdd6f1b187009b90fc77923b,47,56),(0xbb2e9e76c8a0e3a878b3a39,49,53),(0xa2656d98cc85073ed9588a7,49,59),(0x6be5c08817d7c484aef68de,51,59),(0x625595b222755ccd1e78688,53,54),(0xe40d035a37f4c1a811fc787,53,57),(0x26765161a673ddc2d24a3fa3,53,58),(0xc56d06366ac0688ec15b600,54,59),(0xdf656ba20b901d07b7263ac,55,58),(0x1e2165f8dcc119f931c06446,55,60),(0xf1406de3b70d7a46f9f99bd,56,56),(0x86db2ec96bb3823d7dcf010,56,58),(0xa4071773a8ddd281222b150,57,59),(0xf5cf8373f8bff2d4e04dbac,58,58),(0xd5636e00059ccbc53816e32,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x310de90a62fd1b88c6f2d58,![0,4,1,0,1,-1,-1,-2,-2,-1,-1,1,3]),(0x5cdce6673f3a5d2425db4,![31,0,16,37,-22,-11,-11,32,-2,-26,40,-34,35]),(0x58631ca4b3adb236d50cc,![40,-7,5,-8,23,-4,-4,-30,16,8,2,-17,-1])]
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
theorem conclusion : AffineWireTree.Solves t15462 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15462

namespace W113Vega13.C00.N15465
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15465
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15465.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x67e207014484f9f29ee,0x110101000210,[.raw 2 0x35ddff7 8 0x13402013c020004]⟩,⟨2,0x1c08c8a6642df4028b0,0x1001010111200,[.raw 2 0x1f7757f 6 0x13c02013202]⟩,⟨2,0x454f421ee629f6ed32,0x1001010111201,[.raw 2 0x1f7757d 8 0x13c020004013402]⟩,⟨2,0x168ceec75dc32ca00ec,0x120100111100,[.raw 2 0x37df55f 12 0x1370136012e022208012b02]⟩,⟨2,0x2a952cddb80b7fa2fd4,0x110101010201,[.raw 2 0x35dddfd 10 0x1360201380137012b06]⟩,⟨2,0x2104d158e84690349b8,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x1a88a43eadfee0f0ca,0x1001012111001,[.raw 2 0x1f7757d 12 0x13c0131012b020008013402]⟩,⟨2,0xbd9170aa79a1a7d4c4,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380133012b06012d02]⟩,⟨2,0x3803a413b121c5697cc,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13b02053914381435053204210819041602130412080d0a002817]⟩,⟨2,0xf4b6ff55b8ef7828e0,0x11011000211,[.raw 2 0x3d75ff5 10 0x1370136012b06013802]⟩,⟨2,0x8c78701387c2a57680,0x1011010200111,[.raw 2 0x1d77fd5 30 0xa3b3239282f322b032a1e2450220a1d181a06181616041001a519013102]⟩,⟨2,0x1897deb11f31b68fb98,0x1011010200110,[.raw 2 0x1d77fd7 29 0xa39053705350a340a2f052e142b1e22021a0618021019170131020004]⟩,⟨2,0x1929c4830a6d7e17300,0x1001102111001,[.raw 2 0x1f5f57d 12 0x1380133012b020008012f02]⟩,⟨2,0x2134bb2a4e0d52ffc4,0x1110010200110,[.raw 2 0x15f7fd7 14 0x138012f012b0222080133020004]⟩,⟨2,0x309dbba615b04dbe68,0x1001010101210,[.raw 2 0x1f77777 10 0x1380137012b06013602]⟩,⟨2,0x50f6beb5f08fbcbb8,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201380133012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15465.length) := [(0x6799f0cdf356ae837c,0,40),(0x40eb78e60465b42780,0,41),(0x4966e94d688e0d3bb38,3,25),(0x27f16cb7e92a998c92a,13,55),(0x1154e3ef8d753e44688,14,14),(0x708c9b7c1f7fea0e4a4,14,34),(0x2de47249281b1970164,14,47),(0x357f38ff71262eeae04,14,52),(0x349cbbdb7ad952250da,14,56),(0x2a8dc369b7f348894f8,14,59),(0x2efd1caa589c8d17eba,15,46),(0x4fbf2bcf5b0d70a9de8,15,55),(0xa3fba725e4d627e4c42,16,55),(0xb03ddb0b9cd45d4722c,17,36),(0x474b1eae19bf7350cac,17,53),(0x97a8e3934536dfb05a,17,59),(0x8e452ef180f5f25e544,18,36),(0x2e29fb1b9109b4e64de,18,54),(0x6e70f465b52b98fdfa4,20,46),(0x211f0b19f2fc955ac82,20,57),(0x5d582f925bda064fd4,21,59),(0xf9c85270cddf6a83e8,22,22),(0x24fff1a9730be1e0e28,22,43),(0x52a10646912b7ef0818,23,46),(0x13f65415a44e2a66278,24,24),(0x6b713c9c1e1357a50b2,24,53),(0x2fbc972cb0020cdba74,24,56),(0x3db25a88baba956a2d8,24,57),(0x885bc21a9722f1b88e6,24,58),(0x36e0fe271efcf067892,24,59),(0x77cea0f8f2f731e6a0,25,29),(0x2eac6fef27156bd714,25,46),(0x2151997a85825a1279e,25,53),(0x9ff5ef1e8cce44a5cd8,26,34),(0x35cbf9adc0571af2f3c,26,46),(0x4a26694e2c1c82eaa68,26,55),(0x2adff415cbb6fed9c84,26,58),(0x20a869edd399719bba,27,47),(0x3b42011541e28af84f2,27,53),(0x2c7ab3b48023759d63e,27,59),(0x43da19abf80f16b556,29,40),(0x9f11adfe537fa0f5534,29,45),(0x6ace43c41debff66450,29,49),(0x5880f8ed6fa3071589a,29,54),(0x260e652d97c7864441a,29,57),(0x115886ab02eb4b63c2b4,29,60),(0x551cc3919a84e0ceb78,30,46),(0x5bd904a3a1e10aa48ac,31,47),(0x42bd266229d4d508082,31,54),(0xbd34025534395fd618,31,57),(0x1b2cc7cb27a1acbb0080,32,36),(0xbb31b28e91fd0713fa,32,46),(0x7ee1fc5574e79515e24,33,34),(0x5ad6ed23dfde19a5a4,33,36),(0x52718ecf2b93fef5ade,33,46),(0xe0ae53fca69b248a2,33,53),(0xc19207afca1126a12e,33,58),(0x1a1370aab750c808b876,34,60),(0x89d0ae8a556d4197166,36,54),(0x126d51826d12107bbf5a,36,57),(0x5acfb9818f79a40727,38,46),(0x11b82ceb7eb20e4ce6,38,59),(0x171d26f939137e54d3,42,59),(0x1b7f94deca8c1997477,43,43),(0x148bc49ab6e2a47008f4,51,53),(0x3de149da2b887af07f5,51,59),(0x7a0d5fbb40df2dc6657,52,53),(0x91012d1d89e7ae1438c,54,58),(0x302da5384291b6ce930,54,59),(0x32092563fda2c86dc72,55,57),(0xce27f2d5a7cc101b637,56,56),(0xd8f0d1f4b1bf06b7e91,56,58),(0x71cf9087be53302f11b,57,59),(0xb34408e238d058dec3f,58,58),(0x15867573ffef26205513,59,59)]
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
theorem conclusion : AffineWireTree.Solves t15465 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15465

namespace W113Vega13.C00.N15466
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15466
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15466.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x7cac0b6102a7e1ebcb969e15a,0x210101000011,[.raw 2 0x3dddff5 29 0x13c02233a0a3914381e370a360535142f0f2e0a180211040e040d3719]⟩,⟨2,0x1e7ce0a70a5415a3486208702,0x110101000021,[.raw 2 0x35ddffd 32 0x13c020539143723350a342d2f3c2e02200a1d3c1a081914180c14080f01871b]⟩,⟨2,0x2311ccf197c005947063b53a2,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x413b78c9b29c0b38853c83262,0x110201001010,[.raw 2 0x35fdf77 33 0x13c0137012e06733c233a28391936282d052c012a0c1a0e194a18020e0a006919]⟩,⟨2,0x1b79d76fd988ea1184d34f8c,0x110101010201,[.raw 2 0x35dddfd 10 0x1360201380137012b06]⟩,⟨2,0x29a8e7c41850f2ba98637c9da,0x120100111100,[.raw 2 0x37df55f 12 0x1370136012e022208012b02]⟩,⟨2,0x2740f0c048b84fd88773aa720,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x278608d5f3ec66ac74a3d123a,0x110101010021,[.raw 2 0x35dddfd 12 0x13c02040401380137012b06]⟩,⟨2,0x699b65e8f7e276b902a108a0,0x120101011100,[.raw 2 0x37ddd5f 12 0x1370136012e06012b022204]⟩,⟨2,0xba99fd809692748fb6c23d58,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013802]⟩,⟨2,0x23afc8c4fd204b14b1066dcf0,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201380133012b06]⟩,⟨2,0xf3004587ba4a49c105e591d0,0x1001210110101,[.raw 2 0x1f775dd 33 0x733c233a28391936282d052c012a0c1a0e194a18020e0a006919013c0137012e06]⟩,⟨2,0x1cc9fb07df2d62dde6e4a2a38,0x11011000211,[.raw 2 0x3d75ff5 10 0x1370136012b06013802]⟩,⟨2,0x99e2d982141ead998aede248,0x1011010200110,[.raw 2 0x1d77fd7 29 0xa39053705350a340a2f052e142b1e22021a0618021019170131020004]⟩,⟨2,0x4b3872000b609141d069bc9d0,0x120011000110,[.raw 2 0x37f5fd7 25 0x12f021e3c053b0a3a0f390a3705330f2e052b041a06180f15]⟩,⟨2,0x1ee7c9345ea2c7bc0f1a98,0x1011010200111,[.raw 2 0x1d77fd5 26 0x4b3c4b394b2f192b032a022932221e1a1e18321601e115013102]⟩,⟨2,0xc5970e80bb8671291ebf0356,0x1001010110121,[.raw 2 0x1f775dd 31 0xf3c0539053805360a2f1422021d0a1a06190818040e1e17013c0137012e06]⟩,⟨2,0x13b52710111f97757ab74b7d4,0x20110101100,[.raw 2 0x3fd775f 21 0x13b02053c053905350a2e021d041a020e020d0f11]⟩,⟨2,0x4320934de0cb4b0dc3c39952c,0x10110201100,[.raw 2 0x3dd7f5f 31 0x13b02053c05390f380f350a230421021a0619021604130412020e060d281b]⟩,⟨2,0x39bb42c18741ff3babd694a0a,0x1001010101120,[.raw 2 0x1f7775f 12 0x1380137012b06013c020404]⟩,⟨2,0x36fcd16bef8a089e3a610172,0x1010102111,[.raw 2 0x3f777d5 8 0x137020004012e02]⟩,⟨2,0x105750dd6ec21d054bf2661a8,0x1021010100011,[.raw 2 0x1f777f5 12 0x12b02220401370136012e06]⟩,⟨2,0x2c003679e7a5e44d168cc4e30,0x100101211000,[.raw 2 0x37ddd7f 26 0x131024b3c4b394b2f192b032a022932221e1a1e18321601e115]⟩,⟨2,0xbeefaadd758513a353099106,0x1001100111021,[.raw 2 0x1f5f57d 29 0x5a3c0a3a0f390a370f350a33232e052b0a221a1a161802162819012f02]⟩,⟨2,0x30365eb2bb7da01529bdfb2,0x1100100111200,[.raw 2 0x17df57f 10 0x1380201370136012b06]⟩,⟨2,0x3f6b627081832bd910edfae8,0x1121001010011,[.raw 2 0x177ddf5 21 0x53c053905350a2e021d041a020e020d0f11013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15466.length) := [(0x11f2d49c78a56fe63840c5410,13,13),(0x2aaf52931f524091f5bae2a0,13,58),(0x12cd9b9443f1c30b4913b4f1c,14,14),(0x2b4f9a3ac96e0df019b69f498,15,24),(0x1e0e4d47ef535a80e7c589508,15,26),(0x71b4728325e93757ec0d6f97e,15,56),(0x281e5671fd4a5d7afec0d95d8,16,57),(0x2edcff0e757115a5c00d051d0,17,53),(0x849ae8b7e14b1a8d05f026ce8,17,56),(0x2e2b641603137e1c80af2be3a,19,46),(0xb8d3d0538641035f67da0b636,19,53),(0x21b7b7a6fdb1cda5d3fb06fac,20,47),(0x690615aa3369a06e5afbf66cc,22,22),(0xaa839d4f897ea2c684feee182,22,47),(0x4b9460e4c4e592f2607c8c70,23,40),(0x1bbb8f5739ffec3622db1f8c0,23,46),(0x992d243907168c4628c788ff0,23,53),(0xd531f1dcc29dde5265c38748e,23,57),(0x9cf5a0ab2f1612c6d1804cfa,24,38),(0x12b7285e5735452ef1994f4a8,24,40),(0x2f7bb6ce09742a4829225522e,24,53),(0x71fb959c1e9e0a7ba71d5ec30,24,57),(0xdbb7bad91c89b77d57a1ae50,25,25),(0x50c6354f62ef2f0d31092c420,25,43),(0x10a79a6d4cd3c6dbbf14ab4cc,25,51),(0xfea50803b7a2968c894de03e0,26,35),(0x2a8339fd767190136cb81001e,26,47),(0x4ea4ac37d70a3115258a18584,26,58),(0x3c38a2380addfc8fab2ef27e0,27,47),(0x46da7e4d419aaf043973de02,27,58),(0x112f0171badb22b1723e5073a,28,49),(0x12f82f3bf9eebd7936a99f388,29,29),(0x6d1e532250cab0756d64508,29,40),(0x5ad5537a4f3dd72cdaad8293a,29,54),(0x43f7e6e3ccff433ed7fcd06,31,40),(0x12c5362ec1a07c11850eb158e,31,45),(0x89f249ee10593104f44b96fb2,31,57),(0x2a03986db170ae078e5940f68,31,58),(0x32b5b26b66db38a7f75a66f42,31,60),(0xce1f8529f74f4de4beccf34c,32,33),(0x6b2a28127747cbcd9dbbd5c2e,32,59),(0x76b66d1851c61eee006de5b6,33,45),(0x12819069220c6870d33ee00b40,33,46),(0x766b7789e2d8004a82da9e138,33,47),(0x10dc0bceaed7aa7e1d40b0ea4a,33,58),(0x1694c5d78f3cd2034b9c276ce,34,38),(0x1e04e5ba34feb4e4b75648f6,38,55),(0x674ebadf97ef40cd63a34910,38,56),(0x5337606a2a1f540ae64770dc,38,58),(0x8d04763fef9c6abc8dd18c19,38,59),(0x29bb7059117235416713843f0,38,60),(0x11e464e7f792bb2889eb4dcbc,39,46),(0x4e26b725be9f67ca92e9047,39,53),(0x104b687235a7f90e6417b13ff,39,55),(0x19aab9cf42fc482741c2b8583,40,43),(0x38e6da1a6ee58eefc38bccc0,40,60),(0x1e90aa57024b4e1210dfbec23,41,46),(0x197401258e85144c7c2a3b8f7,41,54),(0x21ec73573bb1ef12c00154ac7,41,55),(0xbc7b1109d26f86c810913eaa,41,57),(0x7efd604a95ce778e2bc3c09b,42,46),(0x66cfdb39a6a3fe76636ff158,42,47),(0x7f4005f0bbcdbf81b756a63e,42,57),(0x4ffd6af3232c72e1a0287c51b,43,43),(0x12ea9fbc2dfd8f547ed47ad300,58,58),(0xc4148e55aff87415d39ed9be1,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 122
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t15466 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15466

namespace W113Vega13.C00.N15468
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15468
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15468.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x16d7997b4ed2015723e75175ec423a,0x110101010021,[.raw 2 0x35dddfd 14 0x13c0224020a0601380137012b06]⟩,⟨2,0x2500758e56909a1768af5554a63056,0x110101000120,[.raw 2 0x35ddfdf 18 0x13402013c013a01390237012e012b04240e]⟩,⟨2,0x71ed8e899e42350ccfb1683cd6bd0,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x3f92982d2572568f386e158720f8e,0x100102111100,[.raw 2 0x37df55f 10 0x1380133012d06012b02]⟩,⟨2,0x10d800c60556d4a04c784e148cda4a,0x1001010101120,[.raw 2 0x1f7775f 14 0x1380137012b06013c0224020a06]⟩,⟨2,0x7da5edc4736b975098322bbd5edc4,0x120100111100,[.raw 2 0x37df55f 12 0x1370136012e022208012b02]⟩,⟨2,0xca00f572826ea7619932b69188c2e,0x110012000110,[.raw 2 0x35f7fd7 12 0x12f0201380133012b020008]⟩,⟨2,0x8fa07c99de1abba8ddda65944d780,0x1110012000111,[.raw 2 0x15f7fd5 10 0x138012d012b06013302]⟩,⟨2,0x9140aff5142c7ba43bec62b5aff54,0x1011010200110,[.raw 2 0x1d77fd7 31 0x53b1939143705351434142f0a2e282b3c2202190c18061037190131020004]⟩,⟨2,0x1c380d4c5b7efa4965e7f0a5f08f9a,0x101001010021,[.raw 2 0x377ddfd 27 0x13c0205390a370a2f0f2e46240220021a041908160a1404103217]⟩,⟨2,0x1c64e0a42b2a4c394a4f1d0abcc962,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380133012b06012d02]⟩,⟨2,0xfa4acac4375e8b923dca8a221727a,0x1011010200111,[.raw 2 0x1d77fd5 33 0x1e13901962f01c82b092a01290196240390221e1b5a1a46161e1405a317013102]⟩,⟨2,0xaf46f90dbe5f738b3f744fcbf2cc,0x1010110101120,[.raw 2 0x1dd775f 27 0x5390a370a2f0f2e46240220021a041908160a1404103217013c02]⟩,⟨2,0x91b9aea087955b2e93bfca57eb118,0x1100100111200,[.raw 2 0x17df57f 10 0x1380201370136012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15468.length) := [(0x7720a668c5d2e033f812ac763f29c,0,25),(0x11c513274c2bb73d7e7f3e567a4ba,0,40),(0xcb8f78858e67d39a2f9a4e3e13a76,3,40),(0x7049b89a2fb9fdaf6a33c27a425abc,14,34),(0xd8058e9fc82cd1368e276210ab8930,14,36),(0x1a67040aa9f975e2ffe9d9d521f5f0,14,43),(0x719eb89db4151a0aa04635ffdb874,16,55),(0x2f3a21ad926042e2474ca1e0a303ac,17,34),(0x3d46fe8a462b8f25abda03229eda,18,40),(0x6ac382f7518a90bb4bfc8505a2e196,18,46),(0x34db44cacfd4ab257f65dc6eff626,18,49),(0x202298dae3f63c6bb9fd7b9e3d967c,18,55),(0x52a9ddb162dfa0036a31d4a8c70f0,22,22),(0xdc719bb396b910e0d8b83d9bdfd0,22,40),(0x5b5378f760381df39a5982383890f6,22,43),(0x45135891505ce8d62a05086e157d28,22,55),(0x2db403d311743f2f50412dbc2da08c,23,46),(0x89877c76dbf3fba07db148a30e460c,24,35),(0xc5cc7c888c2f5fc8f3daadfd3cb25c,24,36),(0x469c416f0074ab6b53634611ea76c,24,40),(0x1815e640df9a76f8d7765347d8c490,24,45),(0xd7d9aadd4e62d6c0b29413e1eba82,24,46),(0x195a6794d8d85b2be55365ab9dd7de,24,49),(0x28a7e9d522be29782e0b0877d13efc,24,53),(0xdc894edd5db03bc5ed27b10873f76,24,57),(0x681213e40b9fd3481027c687fe7766,24,60),(0x1e960a3e7d2200a80e43acd3fbb00,25,58),(0x4f8ec745851100507976af153b73c,26,58),(0x3d2505e5d2f13993bb47e961e10e88,27,36),(0x31a442b34af6d34976e78352857b82,27,47),(0x19a8eb9c5e7fb165c92e5eadcbf14,27,60),(0x9710d8116613bbaa28295fb6e5c51c,28,36),(0x16a4b46f7d022bbef55a460a60b376,28,43),(0x8e9e07e3ccde550ef2c72d666bb80c,29,36),(0x54bb84b87738406b94540b0d02bb02,29,47),(0x4588fb1c94cf491d00bc7ef68fd0f8,29,54),(0x3bae46ea6944cba5c2bfefb0939394,29,57),(0x22f26d49db7e51b0dd3f4fece7808e,29,60),(0x17697704bfe583d8a2406fca5e543c,31,46),(0x33c7dfa052c0a30aa3e6ffffbd60c0,31,47),(0x17647dbea5fb45ba630faabdee3b2e,31,60),(0x153281388157ebf22e71953989293a,32,46),(0x1db80490009c9a2a691e636687e174,33,58),(0x3345f24cbf5f1220a74f630701f8,34,38),(0x133eeb695678eb05d9d509ef6ca4b66,34,48),(0x14ef7fe44ac958259d65730c7e33176,34,51),(0x2ac18ce7d617204b556e64319304fa,34,52),(0x56b37c18004b5d3f139439e5448098,34,54),(0x18a1635e6da45b58edf8ad6f794e4da,35,58),(0x1f6c91673755cb74359fba15c4ad0,36,38),(0x15d806870ab2e51edc3270afb68374,36,40),(0x671d00a6d53d8279fe358a6073a8bc,36,54),(0x3be00b54a48155d8094396db6ca078,36,57),(0x81e662e2702813de28cdd01ce0a8f6,36,60),(0x5408136d6e79cab6c465785a68955,40,43),(0x385bd4c3f6b4e40cd2a57f6f92d02,40,55),(0x11377d85861f78a5fdb9ff6be54377,40,60),(0x6f657ba5edc70c5d216d02042b3e,42,46),(0x34ba4ba7cb70f162c2a9a3ef84658,42,55),(0x264b738ad86b5d441396955c37dbfb,43,53),(0x51d6a9919044493d8397b290127a1a,43,57),(0x6ae13404eb672e348e454e007d12b4,43,60),(0x187f41b6159fbebc65b29c434fefe5,44,46),(0x46ccc2db444739693692c738a2f640,46,55),(0x5f784ba59172c4a01ba0cf63f8bf9e,51,53),(0x37c5651dbe82a7d6defbae79aa45cd,53,57),(0x18e8e4890d4fda7ddbda5b12d6d6c8,55,56),(0x3b4af25bdc6c4e5b75432d4e5cccea,55,59),(0xc9fc78d786cac9f167a08ade16d227,57,58),(0x23adb9d280f9c003732177e4d2cb2a,58,60),(0x11322f2e6a14053a263113dad8948fa,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xecf9909f0407214bac92ded9c43e8,![0,4,4,0,1,-3,-2,1,-3,-3,-1,3,4]),(0x1d06d048662543abd23c0a7ab0,![0,39,35,1,15,-27,-22,5,-35,-33,-11,32,40]),(0x44a2d9cb21062dbef8a1ae389fa8,![11,22,-40,-25,-8,-28,39,-1,-38,35,13,-1,19]),(0x1374528a2558675476ca58964afd44,![0,2,-1,2,-1,3,1,-4,-1,-1,-3,-2,2]),(0x85b1447ea2b83270cb744a9e40738,![1,0,-3,2,2,-1,1,3,-1,0,-4,1,-1]),(0x4572d4b8a8764685f0c7450c39dfc,![1,1,4,2,2,-2,-2,0,-4,-1,-1,2,4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 142
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t15468 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15468

namespace W113Vega13.C00.N15470
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15470
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15470.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x5e7fb8b7200ea699cdd44,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13d02013a0134012b06]⟩,⟨2,0x9d16adf5e564005a11680,0x1000100211100,[.raw 2 0x1fdfd5f 29 0x13d0201c83701c83503902d112908280a1e5a1c0a1a50160a0e04f115]⟩,⟨2,0x1229f872f58530035ef450,0x1000100111200,[.raw 2 0x1fdf57f 19 0x13d020a370536052d021c021b040e020d140f]⟩,⟨2,0x1459b62bae4165b67f38fa,0x110101000210,[.raw 2 0x35ddff7 14 0x13402013d013a01370136012b0a]⟩,⟨2,0x3e363ca3694fd7aa28db6,0x100102111100,[.raw 2 0x37df55f 25 0x53d053705360f31052d052c0220021f021a04111e15012b02]⟩,⟨2,0x36c6e200e027f97610e96,0x120100111100,[.raw 2 0x37df55f 12 0x1370136012e022208012b02]⟩,⟨2,0x16be54bc9816a586d550c,0x2010110101100,[.raw 2 0x3dd775f 6 0x13c02013b02]⟩,⟨2,0xe1ba5060cc11b948d3916,0x1001010111201,[.raw 2 0x1f7757d 14 0x13d013a01370136012b0a013402]⟩,⟨2,0x7c9de8fd438c216e196ce,0x1001010201110,[.raw 2 0x1f77f57 33 0x283d0a3b0a3a3c370535052e1e2b021802120810080e461701360131012b022208]⟩,⟨2,0x42af6c434324d516626d2,0x2101001010011,[.raw 2 0x377ddf5 6 0x13b02013c02]⟩,⟨2,0x6222a8de05a19aeee96e4,0x110012000111,[.raw 2 0x35f7fd5 27 0x12d02233d0a3b05393733142e192b01270619041802140a125f17]⟩,⟨2,0x378f1874e12bdc434605e,0x110101210001,[.raw 2 0x35dddfd 33 0x1360131012b022208283d0a3b0a3a3c370535052e1e2b021802120810080e4617]⟩,⟨2,0x90c50e5c5fe33a8b39b66,0x101001010211,[.raw 2 0x377ddf5 10 0x13b0137013606013c02]⟩,⟨2,0x72f20cb8d0040ce137dc8,0x1010010201111,[.raw 2 0x1df7f55 37 0x13d012d012b022202030a0f3d053a32365a350a310f2f02281e240a22121d041920186919]⟩,⟨2,0x40c76da62c9a0e90d5272,0x1001010101210,[.raw 2 0x1f77777 27 0x283d0a3b0a3a3c370535052e1e2b021802120810080e4617013602]⟩,⟨2,0x4b8d0262eeab9885f8c3e,0x1001102110001,[.raw 2 0x1f5f5fd 41 0x5bc3d02c536048d35048d2b022a0d28019624641d321901a0181417089a0005bc190137012e012d06]⟩,⟨2,0x406d46e0f679b72d9a0de,0x1011010200110,[.raw 2 0x1d77fd7 25 0x53d053b0a390535142f0f2b1e22041806141e130131020004]⟩,⟨2,0x6934977214891667a694,0x1101001010021,[.raw 2 0x177ddfd 10 0x13b0201370224020a06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15470.length) := [(0x10f8ef4633e17eee00e782,0,40),(0x641e69f895158bb254e20,0,41),(0x27ac857354ab1059980a0,0,42),(0x11338f712897f482aa35d8,13,22),(0x205e9d4e61e97d6918ff0a,13,43),(0x14b428abd25480afc181e6,13,46),(0x135d39609083cddbf5ad9e,13,58),(0x4dd4f444b641f9231db0,14,14),(0x33c360c8c7b2ad4b90f0e,14,43),(0x68aae30a264df4a78f08c,14,53),(0x575fd65b482ff1b81eca2,15,58),(0x684b180f23240720113d0,16,22),(0x1d3de0721b8e1d9e325952,16,45),(0x9b0aaa0a20111d68d8cf0,16,47),(0x33d9a1f3b42578bc3c4f4,16,57),(0xbdf67ead52246b1f92d7e,16,61),(0x84c852c09ffdad75eb3fe,17,53),(0x726dcc22c95ca1a1644be,18,45),(0x2c8e8b7bb94d1eff910de8,18,47),(0xeca4bec601f106d5704be,18,49),(0x196782c1dba0b84698e5a0,20,47),(0x267c137df40fa85974a8ae,20,55),(0x97af42241947f7e8471a0,20,57),(0x15fe74944dd807db0eead6,20,61),(0x4dc7e4efb0505badb178,21,53),(0x235831c91ad6ff6ccdb8,22,22),(0x1b59aeed967a650288a6a6,22,43),(0x1d01b38ebedf2b071cefe,22,46),(0xeb5d9c0b535ea35e71c18,23,29),(0x50821f234f7ec18bc14aa,23,55),(0x778bcd1fb7a9ab890be24,24,34),(0x4dc0a0d0531654f0664fe,24,40),(0xea97b4df521ee8337adfc,24,55),(0xd939a2b892aafa6ea9e60,25,29),(0x15641c8bd4263ac1a04188,25,46),(0x204bccaf0d5ed8af12dbe0,25,53),(0x575fd65b482ff1b81eca2,25,58),(0x21325641ce82e275c078,26,34),(0x3969fb46b1734a13fe709c,26,58),(0x48865e34ba807e136b4cc4,26,61),(0x1781a24a53a79c4a3341e2,27,45),(0x162953d06495964407ea1c,28,36),(0x278927d5a1f5d8cc28166,29,40),(0xa8e9db1801a8f0843f66,29,49),(0x91560aa77d893c6a54834,29,51),(0x4a0defbf12b5427919692,29,54),(0x142fd8b92422e90d02cbec,29,55),(0x169bce94c35d15f47f5eaa,29,57),(0x12d3f8d53901acc98f9bf6,30,46),(0x5ddad7c96c704bcd03c60,31,31),(0x253e0d3c21dffb3627b8f4,31,47),(0x932897d80dfe8808c826c,31,53),(0x303b8f6c02e2af51c9b7cc,32,46),(0x30daf4a4c0e0249e7bfe4,32,53),(0x1c9146239205f245b67420,33,34),(0x171ac852ed64a83afa9c14,33,58),(0x67a7155c82e10e3577ae2,34,38),(0xca8b2b2eb9d8380ebe086,36,38),(0x156b8559dffecc1c02504a,36,57),(0x6fda4b7e39cc296930571,38,53),(0x1d201b548cb282c1119bf,40,46),(0x30a0a1ebb2a2cfbfd036b,40,58),(0x111fe1bdf7fe565567202,40,61),(0x33c326d14e9c0cea4afd7,41,55),(0x1636bff09771ee73d85e5,41,61),(0x8a3abffec15eba99ab22,42,53),(0xfc23c6b6cfba42ab0984,42,55),(0x314eeab1924881ad78a42b,43,47),(0x1992b6bffceb8f189ebf8,44,53),(0x25f208b88dda18c3bbd713,46,46),(0x3322de642c95ae02492d88,57,58),(0x1814e08991ef59f6e4b03e,57,60),(0x558df4a72a0ed5caa5482d,59,59)]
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
theorem conclusion : AffineWireTree.Solves t15470 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15470

namespace W113Vega13.C00.N15472
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15472.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x6000ebab629dae758,0x110101000211,[.raw 2 0x35ddff5 8 0x13202013e020304]⟩,⟨2,0x2eec794289c53dd42b8,0x110101000210,[.raw 2 0x35ddff7 10 0x13402013e0203020006]⟩,⟨2,0xe5b680f3ebcabfff94,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013d02]⟩,⟨2,0xab2160d41a32a62aac,0x120100111100,[.raw 2 0x37df55f 12 0x1370136012e022208012b02]⟩,⟨2,0x2d7479a578af8c3c28,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x15c7191dc2744095500,0x1001010111200,[.raw 2 0x1f7757f 8 0x13e020304013202]⟩,⟨2,0x499206346203be56c,0x1001010111201,[.raw 2 0x1f7757d 10 0x13e0203020006013402]⟩,⟨2,0x13b60ec696a71f9a8c0,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0x1336eadee22087d4ea0,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13e0224020306013d02]⟩,⟨2,0x2b6fca1752323eaa04,0x111021000011,[.raw 2 0x357dff5 10 0x13d02013e0224020306]⟩,⟨2,0xb5628bec7e6df8728,0x1001012111001,[.raw 2 0x1f7757d 14 0x13e0131012b020302000a013402]⟩,⟨2,0x97f37bf0e8ca78a640,0x2101001010011,[.raw 2 0x377ddf5 6 0x13b02013c02]⟩,⟨2,0x862e78fdce19fc3df4,0x1001102111001,[.raw 2 0x1f5f57d 10 0x133020c020006012f02]⟩,⟨2,0xf24da6e4aefaf0c448,0x1011010200110,[.raw 2 0x1d77fd7 33 0x1e3e19391937053519340a2f0a2e282b3222021908140810020d501b0131020004]⟩,⟨2,0x8b59cba9a6a53462a0,0x1011010200111,[.raw 2 0x1d77fd5 17 0x1e3e1e32052b01290a2216163c0d013102]⟩,⟨2,0x44dd3138a5a874b14c,0x1001010101210,[.raw 2 0x1f77777 8 0x137020c04013602]⟩,⟨2,0x14a81334b6efcd3c0b8,0x110101010201,[.raw 2 0x35dddfd 8 0x136020137020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15472.length) := [(0x15df65c8b3fd57e14c0,0,29),(0xb8b5ff6d9debe9f470,0,40),(0x1a8a8dae8203b35ebe0,13,46),(0x83740c0e39822c27c0,13,55),(0x5e60e08047d0ab99cf8,14,34),(0x12736aa4f36b3f7d6e4,14,47),(0x8da2ec6417c70773c,15,46),(0x76076191e20dd998f0,16,47),(0x37d82e76b0eee5946f8,16,55),(0x1988296cea196efeee4,17,53),(0x70f75e8f9a6a606fc50,18,36),(0x234d8bcacf3d60244a8,18,49),(0x3477c0b71f6f54830a2,19,46),(0x13a6604de153904766c,20,60),(0x19f40578675a7cf5348,22,22),(0xadddca21cc893797dd8,22,34),(0x5b681ed870f5a733b8,22,43),(0x37c12c2e2d079a3ceac,22,46),(0x2ad8ce6f2dddd573e48,22,47),(0x53435bf21babf420e7c,22,59),(0x652706c336b244c7dc0,23,34),(0x1446f769bfccb7cdf0,23,36),(0x26ce71a4fc4e71b73a0,24,34),(0x8468d820f44ee5608,24,40),(0x69e3eab9967dfe00a0,24,51),(0xee329676e75ad79fb8,24,62),(0x657f1b9b119e25d744,25,46),(0x12546cf7f68afb21d610,26,34),(0x61513889fbee64e53c6,26,46),(0x4d3ed4be952453396d0,29,35),(0x19084781852028d4c0,29,40),(0xb0aba80ed9e8fbae5c,29,45),(0x249f4d44c7eb548a8ec,29,49),(0x245e91062ebb69375d8,29,51),(0x5791da56b5101cd1f0,29,55),(0x1af295017f25c3eb94,29,57),(0x370938530c4e96d608,29,60),(0x3565a7629dd9d7080e0,29,62),(0x9a835e30d48b4d2648,31,36),(0x3868bd31c3c98312f5c,31,47),(0x8d85e712b071432c70,31,61),(0x3c9c8f858de62f77c68,32,34),(0xdacb222f61bbfbbb650,32,36),(0x693c6cd5621cbd5beb8,32,46),(0xf5ee0a8e7fcfc551d0,32,53),(0x17aa0e46e80256a8fde8,34,54),(0xac366f670c1cb1594f0,34,55),(0x4f710d329cdcc0d694,34,57),(0x123077e5ff99cdfbefe4,34,62),(0x18bd450520574b0dcf4,36,54),(0x106c1b1b717c5af74540,36,57),(0x4b7ccaa3952c60193,40,46),(0x380fcacb840a50e1ba,41,46),(0x238801ed0fedf26876,41,55),(0xaa068ad9465bacd30,42,60),(0x514b03bf02c491d74bc,43,52),(0xfe4a77fab53e50cbc64,45,50),(0x24021afe8ac261eeab9,46,57),(0x45b757354dcfd711d4,47,48),(0x11c32b673c9dafbae3c,47,53),(0x4e3804b2150c8c8da1e,47,59),(0x478b43301424e9d2614,51,53),(0x1832328a0e534743300,51,60),(0x5d60bc3a39a9200291a,52,53),(0x910145db2f2c7757e5a,52,60),(0x2e6d2d30a814ca0cba4,53,53),(0x4c35912c589f698dac2,53,57),(0x21ac457c08e3faf95bc,54,58),(0x2576ce8e3106d96070c,54,61),(0x4a9eca035df6f7d10f8,55,62),(0x7fe8efe19b3701ca6f8,56,56),(0x552fef80e61b5b116,56,58),(0x21b5a7ac2e8ade63516,58,58),(0x96ad6ee7ffd7197a7de,59,59)]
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
theorem conclusion : AffineWireTree.Solves t15472 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15472

namespace W113Vega13.C00.N15473
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15473
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15473.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1b6ff,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x1a0d3,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013d02]⟩,⟨2,57746,0x211011000011,[.raw 2 0x3d75ff5 6 0x13d02013802]⟩,⟨2,0x22d95,0x110101001021,[.raw 2 0x35ddf7d 29 0x13e02233b19392337282f0f2e0a2b3c243222041d021a061912183219]⟩,⟨2,59745,0x1001210110100,[.raw 2 0x1f775df 19 0x23d013b02390135012f06240218030f013e02]⟩,⟨2,0x1d09c,0x120100111100,[.raw 2 0x37df55f 12 0x1370136012e022208012b02]⟩,⟨2,16958,0x110201001011,[.raw 2 0x35fdf75 19 0x13e02023d013b02390135012f06240218030f]⟩,⟨2,75434,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,67119,0x210101000110,[.raw 2 0x3dddfd7 6 0x13402013a02]⟩,⟨2,37321,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013802]⟩,⟨2,12911,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b0201370136012e022208]⟩,⟨2,31362,0x110101010201,[.raw 2 0x35dddfd 8 0x136020137020c04]⟩,⟨2,67144,0x1001010110120,[.raw 2 0x1f775df 29 0x233b19392337282f0f2e0a2b3c243222041d021a061912183219013e02]⟩,⟨2,34344,0x2010110101100,[.raw 2 0x3dd775f 6 0x13c02013b02]⟩,⟨2,42625,0x2101001010011,[.raw 2 0x377ddf5 6 0x13b02013c02]⟩,⟨2,16519,0x1011010200111,[.raw 2 0x1d77fd5 33 0x1e13901962f01c82b092a01290196240390221e1b5a1a46161e1405a317013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15473.length) := [(809,0,0),(1605,0,1),(1758,0,2),(1624,0,3),(1651,0,4),(1620,0,5),(1645,0,6),(1616,0,7),(1684,0,8),(1682,0,9),(1528,0,10),(1704,0,11),(1564,0,12),(17930,0,29),(49287,0,46),(0x157071,0,47),(0x51260,0,54),(0x62746,0,55),(764,1,1),(1863,1,2),(1647,1,3),(1656,1,4),(1383,1,5),(1432,1,6),(1911,1,7),(1757,1,8),(1743,1,9),(1791,1,10),(1871,1,11),(1373,1,12),(1289,2,2),(1770,2,3),(365,2,4),(1713,2,5),(2621,2,6),(288,2,7),(1571,2,8),(1388,2,9),(518,2,10),(1688,2,11),(3422,2,12),(893,3,3),(1469,3,4),(1596,3,5),(1604,3,6),(1622,3,7),(1691,3,8),(1688,3,9),(1786,3,10),(1606,3,11),(1806,3,12),(0x15c079,3,34),(1414,4,4),(2070,4,5),(1244,4,6),(2369,4,7),(1458,4,8),(1551,4,9),(2219,4,10),(1311,4,11),(615,4,12),(643,5,5),(987,5,6),(2487,5,7),(1822,5,8),(2061,5,9),(2240,5,10),(1932,5,11),(735,5,12),(701,6,6),(1835,6,7),(1907,6,8),(2091,6,9),(1617,6,10),(2219,6,11),(1371,6,12),(823,7,7),(1287,7,8),(1126,7,9),(1750,7,10),(916,7,11),(1630,7,12),(789,8,8),(1507,8,9),(1472,8,10),(1466,8,11),(2043,8,12),(693,9,9),(1258,9,10),(1384,9,11),(2258,9,12),(999,10,10),(1040,10,11),(1566,10,12),(726,11,11),(2364,11,12),(951,12,12),(32126,18,57),(0x33f1d,23,57),(0x81ba4,24,34),(2745,24,35),(3266,24,40),(87765,24,47),(0x72e18,24,49),(10121,24,57),(0x9eaba,24,62),(0x4ccb8,25,57),(0x156f46,26,34),(3062,29,40),(0x7b72c,29,49),(55856,33,34),(0x24860,33,53),(0x28304,33,62),(0xd784f,34,46),(0x76f8c,34,49),(0x32dbde,34,54),(0xab0e5,34,55),(0xd1f5d,34,56),(0x24535,34,59),(0x52f87,35,46),(46631,36,40),(0x51ec2,36,47),(0x30572e,36,49),(0x2eba4f,36,53),(0x2084a,36,54),(0x144321,36,55),(0x1cff8f,36,57),(35790,36,58),(0x387c81,36,60),(41931,37,57),(31887,40,51),(37551,40,55),(820,40,57),(0x18df6,43,43),(0x3d5e3,44,57),(0x95ced,46,49),(0x7a15f,46,53),(0x4a17e,46,56),(0x53d04,46,57),(0x3aa0f,46,58),(0x82123,47,50),(71121,47,59),(0x5f3f7,49,53),(72674,49,57),(0xbee35,49,59),(10466,51,53),(0x5480d,53,54),(0x271fa8,53,55),(0x121580,53,57),(0x1fe7d,53,59),(0x168b4b,54,60),(0x167fd4,54,62),(0x213011,55,60),(0x4a128,55,62),(0x964ac,56,56),(0x36ad3,56,60),(0x2b9ec,57,57),(0x9461a,57,60),(0x4598e,58,62),(0x11e3b1,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(858,![1,-1,40,3,-34,-13,12,-22,5,6,-20,12,29]),(42186,![0,2,-4,0,0,4,3,-4,-2,-3,-2,-3,4]),(90,![2,16,-39,2,3,38,33,-36,-16,-29,-23,-30,40]),(28165,![2,1,1,2,1,0,-2,2,-4,-3,0,4,2]),(1704,![15,-1,2,-34,22,-2,23,-9,-7,4,-40,23,-28]),(391,![30,5,-13,22,-5,-15,15,-40,19,-13,30,19,-22])]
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
theorem conclusion : AffineWireTree.Solves t15473 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15473

namespace W113Vega13.C00.N15476
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15476
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15476.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x247946cf865c0bbee48e372,0x110201000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0xd2070bb78d6729926034ba,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x1bc83dc620e20a28c9e05cc,0x110101010021,[.raw 2 0x35dddfd 10 0x13b0204040137020c04]⟩,⟨2,0xac1afca2a6831c3fece480,0x120100111100,[.raw 2 0x37df55f 12 0x1370136012e022208012b02]⟩,⟨2,0x264cbccd6d48100c767178,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b02053a05370a3614310a2d0220021a021804111e13]⟩,⟨2,0x80a8265707945209a6e334,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0xde1e6eb26f2146ffcd9d70,0x110012000111,[.raw 2 0x35f7fd5 25 0x12d02053a053605350a330a2e052b02190418021602121415]⟩,⟨2,0x66c6013ab1898891e41212,0x1001010111120,[.raw 2 0x1f7755f 17 0x53a05370220021a0218040d0a0d013b02]⟩,⟨2,0x18872f49db1d6ddbb8360ce,0x1011010200111,[.raw 2 0x1d77fd5 23 0x53605340a2b1e22021a021802160215020e1413013102]⟩,⟨2,0x34d197274f1faff903a0bc,0x110101210001,[.raw 2 0x35dddfd 29 0x193b23360a33052f052e01280a2414233c220420081937170137020c04]⟩,⟨2,0x2edf17c3f2128de2be9896,0x11011000211,[.raw 2 0x3d75ff5 10 0x1370136012b06013802]⟩,⟨2,0x1ca486f4d697c108f382ec,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15476.length) := [(0xe3e6d03083f6184febeec48,0,13),(0x4c3985a63f72db50e93bd2,0,40),(0x4a6569f8a33da6120d8c150,3,13),(0x2907098e7d1c5bae3ce7d4,3,40),(0x1bc987b2b2a61d83998d984,11,13),(0x77b626bf4c15e86cf3becbc,11,57),(0xdffd24e3a98041d6bebd14,13,13),(0x463074fbdad09ab9905cec,13,29),(0x2e1ad613b010f9bf687e58,13,57),(0x18b1dfda60d78194f1a3902,14,56),(0x3d448ddc0b14d4819abad0,14,57),(0x1d45c79cab90edcf9ea1ba8,15,34),(0x26961ae5442dde98ed7a6be,15,54),(0x5429fb9af1c30724e7bbee,17,53),(0x3a366a84d0b877402d30d36,18,46),(0x2609f4ab10dcf7e4eabf494,18,53),(0x16bd527c5590494d59e0aa6,19,46),(0x1182e1dd47e21c10ed4e72c,20,34),(0x238738b7c236ec6387352ee,21,59),(0xd030a9b996c8484bdbcff0,22,22),(0xd53db763da3ece4ff611d8,22,35),(0x379c9e3df497d15aa0f45e,22,40),(0x1a060cc78f5dd1548f99a3e,22,43),(0x90c8601659a5fc49f031a32,22,45),(0x56241642fafa27218c32986,22,58),(0x3cce2e55e8271522866fc3c,23,35),(0x13cb871f76b2953faa834ae,23,46),(0x7fbc0443ff614137cb4b72,23,59),(0x2467ba2956b5239d5c31568,24,24),(0x14904dce0923b75e7444f8,24,32),(0xe630ac20b2973ac11508a4,24,34),(0x69c3b5ce0305220a8666e8,24,40),(0x4a9aa5ca1255ba02eb07098,24,46),(0x29593a3bf50e4a9792cb906,24,47),(0x22209ee9b32162ef2a94ba8,24,52),(0x3bbeb81515f55ed503d1a24,24,53),(0x3c7470f48b516d54b9b57c,24,59),(0x6554f2b356fa75b529a81a,25,53),(0x1ece3e265a258318e2e2d84,26,53),(0x47bced06f0db53a538bc5fc,29,34),(0x3274a0843aa4a25e14724,29,40),(0x394c57bcacfce6214897e8,29,57),(0x485ca00808a2f8d7c5fbf7a,29,59),(0x33dd8ae63f01aae0058d4c,30,46),(0xafa67c8e1969143e493910,31,46),(0x158f043bf7bef331aac070a,31,47),(0x19bf5aaa1e2c18e915a541c,32,36),(0x569813efa401666c74bc3c,32,54),(0x42767d9d670ab8df8e6f2b8,33,34),(0x1377f2c7c3d5564a5e597e4,33,35),(0x2e203bb2298f180ab1a217a,33,45),(0x208f796b6fee2c7204a9f8e,33,46),(0x242c757a0b763ad539f5d42,33,59),(0x235c85cbe862c21400560a,34,38),(0x53660b0b200d5f70e3a9c0,34,40),(0x1ec6b87c2e17bd7f5286814,35,51),(0x4eedc38905cee59ec402b10,36,54),(0x65b224748b62c0aca17722,38,47),(0x12fd9c2a43002402f2a4dc,38,58),(0x2d54a4744c5256369ae7ca,38,59),(0x3601f45ae3b86ffa3c2786,39,47),(0x29cce22638aa500b5d9,40,40),(0x28101c90966ce71a5759a1,40,51),(0x3604faa5e84092731d2065,40,54),(0x3dbdd7744f9f213dc8d527,40,55),(0x38f0a50454a4ffcdbd8b66,41,54),(0x16f3ae585c45fa2a63516,41,59),(0x27c7fda21dd43cb55e62c6,42,47),(0x3142b14d6d7fc64050ae135,43,43),(0x1201a0cc2c06474987b8018,44,54),(0x162eb705c685f35623d312a,46,57),(0x7a25d9710197c940cdfb3,47,52),(0x2cd25e0231add56a7fde41f,47,58),(0x422f920fe3a266479447a37,49,54),(0x1950954daa9bf3314107078,51,51),(0x1166aac0b397da348f3d4ec,53,53),(0x38705a2c331f474e935573,53,58),(0x3e22c4e63cae91a5571493f,54,57),(0x45bab204cb42ffe72bfaa41,55,56),(0x59894b998d06349e6811229,56,56)]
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
theorem conclusion : AffineWireTree.Solves t15476 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15476

namespace W113Vega13.C00.N15477
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15477
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15477.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2ab08,0x110101000210,[.raw 2 0x35ddff7 8 0x13402013b020004]⟩,⟨2,0x1eec7,0x110101000211,[.raw 2 0x35ddff5 6 0x13202013b02]⟩,⟨2,0x29139,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,30676,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013802]⟩,⟨2,0x1f858,0x1001010111200,[.raw 2 0x1f7757f 6 0x13b02013202]⟩,⟨2,9146,0x1001010111201,[.raw 2 0x1f7757d 8 0x13b020004013402]⟩,⟨2,0x18fbc,0x120100111100,[.raw 2 0x37df55f 12 0x1370136012e022208012b02]⟩,⟨2,10836,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b0201370136012e022208]⟩,⟨2,28171,0x110101010201,[.raw 2 0x35dddfd 23 0x136020a3b0a3a05390537053502180416020e020d1913]⟩,⟨2,0x1aa12,0x1011010200111,[.raw 2 0x1d77fd5 23 0x53605340a2b1e22021a021802160215020e1413013102]⟩,⟨2,72768,0x1001010201110,[.raw 2 0x1f77f57 29 0xa3b0a3a05390537053502180416020e020d191301360131012b022208]⟩,⟨2,38118,0x1100100111200,[.raw 2 0x17df57f 10 0x1380201370136012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15477.length) := [(26552,0,0),(52767,0,1),(53949,0,2),(53011,0,3),(52781,0,4),(53129,0,5),(53157,0,6),(53761,0,7),(53962,0,8),(53924,0,9),(53333,0,10),(53799,0,11),(53722,0,12),(0x68bc8c,0,34),(26272,1,1),(54954,1,2),(52458,1,3),(51910,1,4),(52610,1,5),(52748,1,6),(54028,1,7),(54709,1,8),(54641,1,9),(52858,1,10),(54396,1,11),(54173,1,12),(26486,2,2),(53730,2,3),(54258,2,4),(53605,2,5),(53561,2,6),(52526,2,7),(52447,2,8),(52677,2,9),(52738,2,10),(52644,2,11),(53009,2,12),(26555,3,3),(52896,3,4),(53129,3,5),(53109,3,6),(53950,3,7),(54067,3,8),(53939,3,9),(53608,3,10),(54194,3,11),(53623,3,12),(0x2740ee,3,34),(0x1adbeb,3,47),(26186,4,4),(52679,4,5),(52727,4,6),(54404,4,7),(54561,4,8),(54715,4,9),(53486,4,10),(54690,4,11),(54373,4,12),(0x41116,4,46),(26889,5,5),(53734,5,6),(53557,5,7),(53885,5,8),(53412,5,9),(53797,5,10),(52857,5,11),(53286,5,12),(26897,6,6),(53507,6,7),(53801,6,8),(53254,6,9),(53843,6,10),(52933,6,11),(53130,6,12),(26541,7,7),(52617,7,8),(52843,7,9),(53478,7,10),(53312,7,11),(53035,7,12),(26062,8,8),(52360,8,9),(53349,8,10),(52313,8,11),(52902,8,12),(26364,9,9),(53071,9,10),(53499,9,11),(52940,9,12),(27056,10,10),(53038,10,11),(53085,10,12),(26837,11,11),(54239,11,12),(26330,12,12),(0xfac65,12,55),(0x18f73,13,55),(96327,14,57),(63757,14,59),(28851,18,57),(0x7f606,22,35),(0xfe344,22,36),(0x8430a,22,43),(47593,22,47),(32807,22,57),(0x2779e,24,24),(0x90555,24,34),(11878,24,40),(0x4642f,24,46),(0x3ce53,24,53),(0x2d1b6,24,54),(0x1b746,24,55),(54706,24,56),(75597,24,57),(0x3ba93,25,46),(0x20efc,25,55),(0x41cb7,26,34),(0x842b1,26,46),(0xde216,29,35),(4948,29,40),(0x1e9c5,29,59),(0x2b235,31,58),(0x1de1d6,34,36),(0x6ee37,34,51),(0x246cfb,34,54),(0x17ab7d,34,55),(0x75f86e,34,59),(0x139faf,35,43),(0xd2d32,36,46),(0x231e0,36,52),(0x1735cf,36,53),(0x4c5e9,36,55),(18049,40,51),(72510,40,52),(0x1f648,40,54),(71371,40,57),(40456,40,58),(0x3eb79,43,43),(0x7c078,46,49),(0x2907c,46,54),(0x72f7d,46,56),(0x5fa33,46,58),(0x7a66b,46,59),(0x269b2,47,48),(0x13faa2,47,52),(0x102e45,47,54),(0x9922e,47,55),(0x11f863,47,58),(0x4c2d7,49,53),(19114,52,54),(2944,53,57),(0x68e49,53,58),(0x2292a,53,59),(0xe55f2,54,54),(0x11d5d6,54,57),(0x292a38,54,58),(83526,55,56),(0x94863,55,57),(0xe4a11,55,58),(0x64003,55,59),(0x4af04,56,57),(0x357fb,57,58),(0xaa5cf,57,59),(0xbe5bb,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1115,![5,22,5,6,21,-28,-28,4,-10,18,-24,40,22]),(219,![18,40,-29,20,39,10,8,-22,-36,-28,-4,-19,-16]),(0x19931,![4,0,3,3,-2,-1,-1,2,0,-3,3,1,1]),(1356,![0,0,4,-11,3,3,-2,-6,10,-13,0,31,-40]),(1184,![4,32,40,-21,-23,2,-1,-20,2,-4,-35,-23,-4]),(0x1f291,![1,1,0,-1,-1,-4,4,2,-2,1,0,0,-1])]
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
theorem conclusion : AffineWireTree.Solves t15477 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15477

namespace W113Vega13.C00.N15479
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15479
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15479.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3804e,0x110101000210,[.raw 2 0x35ddff7 10 0x13402013b0203020006]⟩,⟨2,80651,0x110101000211,[.raw 2 0x35ddff5 8 0x13202013b020304]⟩,⟨2,0x1efa6,0x1001010111200,[.raw 2 0x1f7757f 8 0x13b020304013202]⟩,⟨2,94816,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,73373,0x120100111100,[.raw 2 0x37df55f 12 0x1370136012e022208012b02]⟩,⟨2,19413,0x1001010201110,[.raw 2 0x1f77f57 14 0x137020c0401360131012b022208]⟩,⟨2,19032,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013802]⟩,⟨2,65883,0x110101010201,[.raw 2 0x35dddfd 8 0x136020137020c04]⟩,⟨2,39921,0x110101210001,[.raw 2 0x35dddfd 14 0x1360131012b0222080137020c04]⟩,⟨2,0x20d23,0x1011010200111,[.raw 2 0x1d77fd5 17 0x1e3b1e32052b01290a2216163c0d013102]⟩,⟨2,70289,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,17248,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,28598,0x1100100111200,[.raw 2 0x17df57f 10 0x1380201370136012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15479.length) := [(25988,0,0),(51617,0,1),(52513,0,2),(52088,0,3),(51401,0,4),(52137,0,5),(52232,0,6),(52329,0,7),(52430,0,8),(52018,0,9),(52417,0,10),(52098,0,11),(51954,0,12),(0x8116d6,0,34),(0x43c50,0,43),(25075,1,1),(53754,1,2),(51845,1,3),(49422,1,4),(52876,1,5),(52889,1,6),(52396,1,7),(53335,1,8),(51501,1,9),(53414,1,10),(52053,1,11),(51429,1,12),(26380,2,2),(52315,2,3),(51638,2,4),(52375,2,5),(52198,2,6),(50624,2,7),(51757,2,8),(50421,2,9),(52386,2,10),(52225,2,11),(51923,2,12),(26086,3,3),(51515,3,4),(52035,3,5),(52346,3,6),(52387,3,7),(52366,3,8),(51920,3,9),(52433,3,10),(51762,3,11),(51948,3,12),(0x10329a5,3,34),(45556,3,43),(0x90a9a,3,46),(25635,4,4),(53056,4,5),(53011,4,6),(53006,4,7),(52967,4,8),(53145,4,9),(52592,4,10),(50733,4,11),(51557,4,12),(25626,5,5),(50969,5,6),(52021,5,7),(51569,5,8),(52682,5,9),(51230,5,10),(53810,5,11),(52644,5,12),(25515,6,6),(52516,6,7),(51606,6,8),(52651,6,9),(51335,6,10),(53493,6,11),(52743,6,12),(26219,7,7),(51783,7,8),(52219,7,9),(51918,7,10),(50519,7,11),(52077,7,12),(25775,8,8),(51904,8,9),(51627,8,10),(52494,8,11),(52444,8,12),(26372,9,9),(51851,9,10),(50446,9,11),(51912,9,12),(0x5b8ae,9,59),(25847,10,10),(53211,10,11),(52543,10,12),(25182,11,11),(51126,11,12),(25832,12,12),(0x1d777,12,55),(10635,14,58),(10593,15,46),(0x2aae7,17,46),(0x4a8f8,21,46),(30484,22,29),(0xc477b,22,34),(0x9705e,22,36),(0x82da6,22,43),(0x8f720,22,47),(58795,22,57),(41508,23,34),(81151,23,46),(25480,24,24),(0xcd439,24,34),(2545,24,40),(0x590a3,24,46),(0x1add3,24,53),(0x291b4,24,55),(23989,24,56),(0x2cdbd,24,57),(0x71aac,24,59),(32795,26,43),(0x5aff0,26,46),(0x102aae,29,35),(21791,29,40),(65751,29,53),(0x25486,29,58),(0x3139b,29,59),(0x7f68a,32,34),(59840,32,46),(7444,32,52),(0x17fcf0,34,36),(0x2f430,34,51),(0x63f4d,34,54),(0x5e73ac,34,59),(0x197da,36,40),(0x1fe5fd,36,52),(0x1bf611,36,53),(0x246adc,36,54),(0x1a9e84,36,55),(43570,40,54),(4407,40,56),(49586,40,57),(7696,40,59),(0xa58ba,43,53),(42162,46,46),(0xead76,46,49),(0xb3f11,46,57),(0x544e4,46,59),(0x81aa2,47,50),(0x9960e,47,52),(0x737c2,49,52),(0x34857,51,53),(0x79028,52,54),(12063,52,55),(36430,53,53),(0xb417b,53,55),(0xa0fbc,53,57),(0x7dae6,53,59),(0x112dd9,54,57),(0x1c6c8,55,56),(0xe704c,55,57),(0x4b263,55,59),(0x63f57,56,57),(68730,57,58),(0x89186,57,59),(0x1a1e2,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(888,![9,40,-4,9,37,-30,-30,0,-21,8,-25,36,19]),(350,![12,36,-30,4,20,16,16,-30,-15,-26,1,-40,-6]),(124,![6,27,40,3,-32,2,-2,-28,3,-38,15,26,-4]),(1565,![14,16,-1,28,-16,-34,6,40,5,-14,14,-22,6])]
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
theorem conclusion : AffineWireTree.Solves t15479 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15479

namespace W113Vega13.C00.N15481
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15481
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15481.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0xf202cf6,0x120100111100,[.raw 2 0x37df55f 12 0x1370136012e022208012b02]⟩,⟨2,0x1001375b,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x9590eae,0x110102001100,[.raw 2 0x35dff5f 22 0x13c02012a01290128012701261421141a461901af11]⟩,⟨2,0xf3c18c8,0x120101001100,[.raw 2 0x37ddf5f 10 0x13c02012b0222020406]⟩,⟨2,0x3e43e38,0x110101010201,[.raw 2 0x35dddfd 10 0x1360201380137012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15481.length) := [(0x10c933,0,0),(0x218dde,0,1),(0x219058,0,2),(0x218fc5,0,3),(0x19c3e1e37,0,4),(0x218a7e,0,5),(0x218a94,0,6),(0x218db1,0,7),(0x218e55,0,8),(0x218e0d,0,9),(0x218ca8,0,10),(0x218ffc,0,11),(0x218ddf,0,12),(0x9c54b8ac,0,47),(0x10851489f,0,55),(0x10c834,1,1),(0x218ccc,1,2),(0x219059,1,3),(0x218b56,1,4),(0x218afb,1,5),(0x218aa6,1,6),(0x218d55,1,7),(0x218f1c,1,8),(0x218f39,1,9),(0x218fcd,1,10),(0x218cf1,1,11),(0x2190bb,1,12),(0x10c7c5,2,2),(0x218ee8,2,3),(0x218e3d,2,4),(0x218c50,2,5),(0x218bf6,2,6),(0x218d8d,2,7),(0x218d3a,2,8),(0x218d83,2,9),(0x218d02,2,10),(0x218de2,2,11),(0x218ddf,2,12),(0xc2780b9,2,24),(0x10c8a4,3,3),(0x218c91,3,4),(0x218949,3,5),(0x218971,3,6),(0x218ecb,3,7),(0x218ed7,3,8),(0x218ee3,3,9),(0x218d84,3,10),(0x21907a,3,11),(0x218f4d,3,12),(0x10c7e2,4,4),(0x218d93,4,5),(0x218dc2,4,6),(0x218f0e,4,7),(0x218bc8,4,8),(0x218bc0,4,9),(0x2189f8,4,10),(0x2190a6,4,11),(0x218a2b,4,12),(0x10c837,5,5),(0x21909c,5,6),(0x218c0c,5,7),(0x218bc3,5,8),(0x218bd8,5,9),(0x218cff,5,10),(0x218b0e,5,11),(0x218bae,5,12),(0x10c85b,6,6),(0x218c0e,6,7),(0x218bff,6,8),(0x218bea,6,9),(0x218cfd,6,10),(0x218b2d,6,11),(0x218bc1,6,12),(0x10c7e1,7,7),(0x218cb5,7,8),(0x218ca8,7,9),(0x218b1f,7,10),(0x219185,7,11),(0x218bd0,7,12),(0x10c73a,8,8),(0x218ea7,8,9),(0x218f2e,8,10),(0x218c47,8,11),(0x218f7c,8,12),(0x10c74b,9,9),(0x218f23,9,10),(0x218c5f,9,11),(0x218f6a,9,12),(0x10c808,10,10),(0x218957,10,11),(0x218ff8,10,12),(0x10ca2a,11,11),(0x218a40,11,12),(0x66829dc,11,24),(0x10c7e1,12,12),(0x158e336,13,46),(0x3ee343d3,14,60),(0x337f8e2,15,24),(0x1262689,15,46),(0xc507ae1,16,60),(0x97eb95e,17,29),(0x13434aa7,17,34),(0xbd44bf,18,26),(0x2b4503de,18,36),(0x33cd703,18,46),(0x19c22174,19,36),(0x35e36f6,21,29),(0x57da96,22,24),(0xc6e1f82,22,36),(0x244a9c4,24,26),(0xe717e34,24,28),(0xa4a8e9f,24,30),(0x249077,24,33),(0x17cab43a,24,34),(0x168a0b50,24,45),(0x17d6f6b5,24,55),(0x44ccd800,24,56),(0x22f50d4d,25,36),(0x11b1b049,26,29),(0x9c807992,26,34),(0x5e1546,26,40),(0x27874b23,26,43),(0x1857fc09,26,46),(0xf94d02a,26,53),(0x407af3b7,26,57),(0xeb5969e,26,60),(0x23ba5c05,28,34),(0x1627573,29,30),(0xc9aa9a,29,38),(0x5a2333,29,40),(0x3fd07b9,29,45),(0xb4be810,29,48),(0x242ba3d4,29,49),(0x1f6539e5,29,54),(0x1df9a6c,29,55),(0xd3e3f4a,29,58),(0x208e83e6,30,34),(0xe7b682b,30,36),(0x1f601813,31,34),(0x5c97c30,31,46),(0x7cb425c,31,60),(0x2bb3e1e1,32,36),(0xcb72385a,33,34),(0x1c86cbd8,33,46),(0xd67cafb,33,60),(0x22f8f1c,34,38),(0x7a707955,34,44),(0x211bcb9,34,49),(0x6204bf8a,34,56),(0x288bb6a,36,39),(0x23abdc7,36,53),(0x6a329,36,58),(0x2e14a9,40,46),(0x1219489,43,43),(0x1a3ed699,43,55),(0x1e591c46,43,59),(0x3b508cd4,46,49),(0x26abfc54,46,57),(0x2cc202ec,46,58),(0x8d92748,51,59),(0xbe28a696,54,57),(0x23ad27b7,54,59),(0x81e15ca5,55,60),(0x21753248,56,58),(0x64acba00,56,60),(0x8579db,57,58),(0x140fc9a,57,60),(0x465d7ee5,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x218bf,![14,14,14,10,-8,-28,-28,14,12,12,-9,40,22]),(0x5b69b7,![40,-25,26,-5,14,0,0,-17,-2,-2,10,-8,13]),(0x41815d,![0,0,2,-1,4,0,0,0,-2,-2,-4,4,-2]),(0x9f109,![0,40,35,2,-4,-31,-31,-15,10,10,5,17,39]),(0xa490f8a,![0,1,1,1,2,0,0,-1,-1,-1,-4,3,-1]),(0x93e54,![36,-40,15,-4,29,-1,-1,-10,-9,-9,18,10,24]),(0xe1060,![31,24,17,38,-1,-39,-39,18,14,14,-4,40,18]),(81010,![8,-28,4,-6,34,6,6,21,-19,-19,-33,40,-31])]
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
theorem conclusion : AffineWireTree.Solves t15481 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15481

namespace W113Vega13.C00.N15482
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15482
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15482.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x6c92b,0x110101000120,[.raw 2 0x35ddfdf 8 0x13402013c020304]⟩,⟨2,0x30873,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,53083,0x120100111100,[.raw 2 0x37df55f 12 0x1370136012e022208012b02]⟩,⟨2,19687,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201380133012d06]⟩,⟨2,49957,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b0201370136012e022208]⟩,⟨2,0x18989,0x1001010201110,[.raw 2 0x1f77f57 16 0x1380137012b0601360131012b022208]⟩,⟨2,56780,0x100102111100,[.raw 2 0x37df55f 10 0x1380133012d06012b02]⟩,⟨2,11706,0x1011010200111,[.raw 2 0x1d77fd5 23 0x53c05360534052b1422021804160215020e1413013102]⟩,⟨2,63073,0x110101010201,[.raw 2 0x35dddfd 10 0x1360201380137012b06]⟩,⟨2,1481,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380133012b06012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15482.length) := [(1094,0,0),(2839,0,1),(2957,0,2),(2967,0,3),(3091,0,4),(2943,0,5),(3297,0,6),(3320,0,7),(3127,0,8),(3325,0,9),(2718,0,10),(2938,0,11),(2530,0,12),(0xdf9cf,0,46),(0x3c2359,0,55),(0x28a440,0,58),(2015,1,1),(2748,1,2),(3104,1,3),(3050,1,4),(2632,1,5),(2776,1,6),(3119,1,7),(1982,1,8),(3162,1,9),(3745,1,10),(2967,1,11),(4029,1,12),(1747,2,2),(2976,2,3),(3072,2,4),(2590,2,5),(2580,2,6),(3163,2,7),(3742,2,8),(3688,2,9),(2411,2,10),(3991,2,11),(2763,2,12),(0x108c82c,2,34),(991,3,3),(3296,3,4),(3000,3,5),(3190,3,6),(2729,3,7),(3636,3,8),(2800,3,9),(2815,3,10),(3287,3,11),(2297,3,12),(0x6c7ca,3,34),(1747,4,4),(3246,4,5),(3092,4,6),(2929,4,7),(3084,4,8),(2594,4,9),(2587,4,10),(2787,4,11),(2595,4,12),(1773,5,5),(3805,5,6),(3060,5,7),(2699,5,8),(2628,5,9),(2981,5,10),(2139,5,11),(2544,5,12),(1799,6,6),(2806,6,7),(2831,6,8),(2334,6,9),(3105,6,10),(2025,6,11),(2832,6,12),(1329,7,7),(3535,7,8),(2883,7,9),(2964,7,10),(3378,7,11),(2968,7,12),(1770,8,8),(3722,8,9),(2223,8,10),(3857,8,11),(2573,8,12),(1573,9,9),(3257,9,10),(3891,9,11),(3285,9,12),(1875,10,10),(2802,10,11),(3924,10,12),(2185,11,11),(3238,11,12),(1880,12,12),(0x74e7b,12,59),(0x5a0d6,14,36),(0x25e51,14,54),(0x2ec98,14,59),(0x3e05e,22,36),(0x211bb,22,58),(16960,22,60),(0x621a4,24,34),(21425,24,40),(0x5749a,24,46),(0x96f01,24,47),(0x45b73,24,52),(0xc3a6f,24,53),(0x220e7d,24,54),(0x739ba,24,55),(0x497fa,24,56),(0x5ec50,24,59),(96008,26,34),(0x41f1a,26,46),(0x4489f,26,58),(0x3100f,27,46),(0x53b13,28,46),(20342,29,40),(0x4caa0,29,47),(0x379ad,29,53),(41017,29,54),(0x58f6a,31,46),(0x38aac,32,34),(0x3f94d,33,34),(0x2f89fd,34,36),(0xe9805,34,46),(69718,34,47),(0x2a4cce,34,49),(0x1929c,34,51),(0x22007e,34,54),(0x524056,34,55),(0x2d51c4,35,58),(0x233df4,35,59),(0x1b34f,36,40),(0x35a7b,36,53),(0x72483,36,54),(0x1a57b,36,56),(0x870a4,36,58),(28725,40,46),(29055,43,54),(0x18b6a1,43,55),(0x220dc,43,59),(0x89e29,46,49),(0x2220e,46,55),(0x13079a,46,57),(0x40773,46,58),(0xea2ab,46,60),(0xfb81f,47,59),(0x3cc41,51,58),(0x2af49,52,52),(0x4f16d,52,53),(0x1accc1,52,54),(0x43134,52,56),(0xabbbc,52,57),(0x1474be,53,59),(0x10fcaf,54,57),(0x51c80a,54,59),(0x1f6e53,55,57),(0x59220,55,60),(2256,56,58),(9290,58,59),(0x1d011,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1bad5,![0,1,3,0,-1,-3,-3,1,2,2,0,4,1]),(166,![4,-6,-25,2,12,28,28,-9,-16,-23,-3,-40,-13]),(502,![3,39,-5,13,40,-11,-11,-5,-30,-13,-23,16,2]),(334,![11,-11,7,40,-5,-3,-3,17,-27,11,14,-14,27]),(1015,![23,11,-25,28,29,11,6,-10,-40,-3,-37,15,6]),(756,![3,5,39,12,-1,-25,-22,23,-14,-13,4,40,12]),(1154,![6,-34,18,7,15,5,1,1,36,-1,-39,16,-40]),(6693,![17,-10,-4,-40,18,-11,15,0,-13,3,10,14,-9]),(1106,![40,5,7,-3,-5,14,-13,-23,17,-27,10,-1,10])]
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
theorem conclusion : AffineWireTree.Solves t15482 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15482

namespace W113Vega13.C00.N15485
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15485
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15485.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x58f235ef8a0f3e772,0x110101000210,[.raw 2 0x35ddff7 8 0x13402013a020004]⟩,⟨2,0x167057e05691c370,0x110101000211,[.raw 2 0x35ddff5 6 0x13202013a02]⟩,⟨2,0x3ae2965d0e54cd8c,0x110102011001,[.raw 2 0x35dfd7d 12 0x139020137012c012b020c08]⟩,⟨2,0x3ba3df6d99f824bfe,0x110101012001,[.raw 2 0x35dddfd 8 0x139020137020c04]⟩,⟨2,0x26f047af80fb3a4ec,0x120101011001,[.raw 2 0x37ddd7d 12 0x13902013a0134012b022208]⟩,⟨2,0x14779104254f49f64,0x1100102111100,[.raw 2 0x17df55f 15 0x13a01310130012c040c020b013802]⟩,⟨2,0x6c42dab286e6736c,0x11012000011,[.raw 2 0x3d77ff5 15 0x13802013a01310130012c040c020b]⟩,⟨2,0x615cc6333938a92c,0x1100120111100,[.raw 2 0x17df55f 10 0x13a0224020b06013802]⟩,⟨2,0x23fc405edeb44fb70,0x1001010111200,[.raw 2 0x1f7757f 6 0x13a02013202]⟩,⟨2,0x499dfe7c258d8b00,0x1001012111001,[.raw 2 0x1f7757d 12 0x13a0131012b020008013402]⟩,⟨2,0xd189b629c47835f2,0x1120101011000,[.raw 2 0x17ddd7f 25 0x12e0214380a370f3605343222021a021802160215020e1e15]⟩,⟨2,0x3336d7d6fa3e1ca2,0x120100111100,[.raw 2 0x37df55f 12 0x1370136012e022208012b02]⟩,⟨2,0x6088564ed0ab3e86,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a0224040138020b04]⟩,⟨2,0x3db3312f0704506a6,0x111021000011,[.raw 2 0x357dff5 10 0x138020b04013a022404]⟩,⟨2,0x2a99880ab04b33bbc,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0x1eeaea070aef8289e,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0x232f06202f96170a,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,0x16b305ede0df27b6e,0x1011010200111,[.raw 2 0x1d77fd5 23 0x53605340a2b1e22021a021802160215020e1413013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15485.length) := [(0x2ab28d2e7995eedef8,0,13),(0x1d43b2dfc7af4c6ac,0,25),(0xa4cea5e00cade050c,11,26),(0x190460a2f070d63090,11,47),(0x18c52ef82e25af0cdc,11,58),(0x1959ff94308d437b7c,12,13),(0x5bae3bd17b5a17ed4,12,25),(0x9c276bebcf2828308,12,26),(0x5b116497c8e0c97a4,12,29),(0x5b774ea58b32fda14,14,47),(0x43231ccae9d0b1d98,14,54),(0xf0ec7fe572ec9dc4,16,34),(0x16ea75ecbff6ea0a,16,47),(0x733938bc95acab55c,17,34),(0x47109a56e9a86a7f4,17,46),(0x43007e2a671ab3052,17,53),(0x132aa22ff582f51aa4,18,34),(0x85bbfedca3fd19dc0,18,54),(0x3b9632ebaab55d2a,18,56),(0x2f4d1d48581bba478,21,36),(0x48fbe7c964b5ee042,21,53),(0x2b6a430dfd82ce02c8,22,34),(0x8d1ac46649ca98134,22,36),(0x491836774e1134a26,22,52),(0x2b487c99f0d351862,22,54),(0xb22bbff05abcedfd0,23,34),(0x472a795be118f7a70,24,24),(0x26ee48a962022396,24,40),(0x696328279873aa5d2,24,56),(0x2183baab75ea60bf0,25,29),(0x3b25445ff4928d8ac,25,57),(0x4604e594147b18cb8,26,29),(0x49d0e324921530fc4,26,34),(0xe96373b990d3a7218,26,46),(0x10f74c7b673a1b2530,26,55),(0xdb61ac396398ec80,28,53),(0xc64585a564e80ddd4,29,45),(0x610983a9e8dd4084,29,47),(0x144c2348939c20bfa6,29,49),(0x69a930fe313dc4116,29,53),(0x98597edab082b60b6,29,58),(0xa61ededf236a71f0,30,46),(0x1ea41dddd7487bdd78,31,34),(0x580d247d37448949a,31,47),(0x2880d612b5f6a0576,31,54),(0x1c251f23cf8143c7fc,32,36),(0x99dd9237265bf0ed4,33,46),(0xff6b2a525c30fb274,34,44),(0x100845dfce64e38ba2,34,49),(0x493d12667068019456,34,58),(0x1723358627a40e642,36,38),(0x30ace0c8f799f41c,36,40),(0x13b6149ca852e9bae,36,54),(0x13ccda1aee6924c0c,36,56),(0x9644351d31144022,38,53),(0x14b1b3b2e4ad64514,39,46),(0x8f56dc3e747742f1,40,52),(0x2b82251306d44129,40,53),(0x12a434f20d825324a,40,56),(0xb1d9768af3b928fc,40,57),(0x11fe202f6f5a27db8,42,52),(0xcd2293fe8d1798ab,42,56),(0x92d254a3fb92f70c1,46,51),(0x5ff5054aeed44e85a,46,53),(0xb476497378dce5023,47,48),(0xf81c1026cab196259,47,55),(0x1c859eb1280ac1899,49,57),(0xcd04d9c3db0bad0d3,50,54),(0x8309ea2b76caaeb21,51,53),(0x1491cbfabd6d7a9111,52,56),(0x681d943143242d511,53,53),(0x117f4b0c68925f1535,56,56),(0x67b2b0ac8a3546032,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t15485 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15485

namespace W113Vega13.C00.N15486
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15486
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15486.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xdc559f688aca8170ae0,0x110101000021,[.raw 2 0x35ddffd 25 0x13a020f35192f192e0a220220041d1a1a02190a1806143715]⟩,⟨2,0x14560124b77b79c8c8ca,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x751958f2a858f953e58,0x110101012001,[.raw 2 0x35dddfd 8 0x139020137020c04]⟩,⟨2,0xdf2636daa4af0a2f8,0x110102011001,[.raw 2 0x35dfd7d 12 0x139020137012c012b020c08]⟩,⟨2,0xe55e60d26440579846,0x110101010021,[.raw 2 0x35dddfd 10 0x13a0204040137020c04]⟩,⟨2,0x14323934a204031590e,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x103d49903cb6a580156,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x35e2f9e3bbb2399b684,0x110101210000,[.raw 2 0x35dddff 16 0x138012e012c0222080137020c020006]⟩,⟨2,0x1d662301ad007c5bea0,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0x66119bf238715b6b18a,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0x1c29e087847817a7a18,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x21282d46d17412f9b0e,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,0x9cc99d36387c4196aa,0x1001010111120,[.raw 2 0x1f7755f 25 0xf35192f192e0a220220041d1a1a02190a1806143715013a02]⟩,⟨2,0x541bc593bb87b2c6eb2,0x120100111100,[.raw 2 0x37df55f 12 0x1370136012e022208012b02]⟩,⟨2,0xb0bb030ee16904ab8c,0x1110201011000,[.raw 2 0x15fdd7f 23 0x12e020a3a053805350532052d0a22021a08180a000a13]⟩,⟨2,0x313353e26053ecb5b00,0x100101211000,[.raw 2 0x37ddd7f 23 0x13102053605340a2b1e22021a021802160215020e1413]⟩,⟨2,0x180ede9c2b6b9f30b2e,0x21011000011,[.raw 2 0x3f75ff5 10 0x13802012e0222020206]⟩,⟨2,0x362efa3fac13be21f3e,0x1011200111,[.raw 2 0x3f75fd5 14 0x137012c012b020008012e022204]⟩,⟨2,0x322ee81e1176ea3fbf6,0x1011010200111,[.raw 2 0x1d77fd5 23 0x53605340a2b1e22021a021802160215020e1413013102]⟩,⟨2,0x160aa48a2d926a54f00,0x1001012101010,[.raw 2 0x1f77777 12 0x1370131012b020c08013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15486.length) := [(0xf094b219b23437e6fcc,11,13),(0x7243e503f4bb54988d4,11,26),(0xa7b6a4c87e8581402e4,13,14),(0xe578a45e729d10be67c,13,26),(0xaae98945afbc16d3244,13,57),(0x72b4e0a21ed9dcd6612,14,46),(0x2a8034bc6df39610924,15,15),(0x3352db4b9508d0882a4,15,26),(0x111a3f80e28b1fc7199c,17,46),(0x41ae4f5802ffb265f76,17,47),(0xeb1f1ac2e31349b3e98,17,53),(0x3a2b94c0237acca3f0a,18,54),(0x110546db6cee0ed0a6a,19,46),(0xf1354e4e2e206b1f04,19,47),(0x804b55c954754b7ace2,19,54),(0x34dd33c6b6c47ba210e,20,47),(0x88173e6984673cea82,20,53),(0xcc380bfff05ad110108,21,58),(0x452966be0c2dced8abc,22,22),(0xf3ca1e24c1cd94d3d7c,23,46),(0x1061063b21938974893e,23,53),(0x40ca94e6942c8c798a,23,54),(0x43445b1c79cae7b817a,23,56),(0x40b5b98e1865c24833a,24,38),(0xc49a8e1dc31888b9d4,24,40),(0xd823e9a2ad24585aa52,24,47),(0x4a81af88c653939cfde,24,56),(0x65a274a260e8b572e98,25,46),(0xd8d98335ef5bbc59e98,26,34),(0x229ceb755f576c7342ac,26,35),(0x5f33cac399104a2ee54,26,46),(0x1ed647af19f68d935db2,26,53),(0x52334b4fe179a229a18,26,57),(0x225c74191e02f6e7a84c,27,47),(0x2fcb67f9e9d92ba5a14,27,53),(0x23b934a8dbda30f6784,27,58),(0x88f44ad0e49f3dd087c,28,35),(0x25b2253a622a0ccbaaa,29,47),(0xca62ec32659aa316036,29,49),(0x59dbbc47ca5e51b2418,29,53),(0x1cbcf90dc892b04dd316,29,58),(0x49dc53ef9f38d1eaa20,30,34),(0x775021afcfb7a19035a,30,54),(0x9083b4d13dfa901472c,31,46),(0xb855f11a23ed51507d6,32,44),(0x21a4014f5d2ec77368c4,33,35),(0xdf5cd6bb515f3fac38c,33,45),(0xb8b4e4d1df1c735c196,33,47),(0x4063881e524a7bf9a3a,33,53),(0x21e03455c679fd6b048a,33,57),(0x2d82f6bb3a67cdd1476,33,58),(0x2ab7dc266bda2a5cad6,34,38),(0x95c7e1db1fb6ebe6398,34,39),(0x19915fd363e41982b5a,34,40),(0x144d094016914ef9cfe,35,40),(0x103701df772aa374183,38,46),(0x213325154fea0dd0391,38,53),(0x20e688cfc4dbecc6bfa,38,58),(0x4001514f293b3bbd1c6,39,46),(0x1201b11418f1098730c,39,47),(0x9ce9b513d7cf07d7c2,39,56),(0x19c47c02923a66f29c9,39,58),(0x1ae36f929eac27e3432,40,54),(0x15a1bf4ea467dd57a20,40,56),(0x276ee8966aacdd3f260,40,57),(0x1b2359872839f67fbc2,41,53),(0x2bce6a798634d7cc98b,41,57),(0x654ed27aab311df457,42,46),(0xab35e1cc6bb594614,42,52),(0x1939133f5931674a790,42,54),(0x30fe3674b3495ca97f8,42,56),(0xf37f0abb07491b749b5,56,56)]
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
theorem conclusion : AffineWireTree.Solves t15486 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15486

namespace W113Vega13.C00.N15488
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15488
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15488.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x27e5aa73e8dbab9e7686a,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0xf33b27d7419d9362ca00,0x110101000021,[.raw 2 0x35ddffd 29 0x13a02053905370a350f2f142e0220041d141a021906180414020f2d19]⟩,⟨2,0x983ad4f4d9e11060fd2,0x110101011201,[.raw 2 0x35ddd7d 8 0x136020304013902]⟩,⟨2,0xb001140e8c585e450170,0x110101010021,[.raw 2 0x35dddfd 10 0x13a0204040137020c04]⟩,⟨2,0x4746114de1b544edb10c,0x110101011200,[.raw 2 0x35ddd7f 12 0x1370136012e060139020004]⟩,⟨2,0x847b6752572e3b9aec8a,0x11012000011,[.raw 2 0x3d77ff5 10 0x13802012c020c020306]⟩,⟨2,0xe40d005c5a14fc483b22,0x110101211000,[.raw 2 0x35ddd7f 26 0x37386931372e01293c2220200a1d14160a0f01a0130139020004]⟩,⟨2,0x156ff2df310aacaf9f76,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xd34424da9ba9444671ca,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0x6111621323e813831948,0x1120100111100,[.raw 2 0x17df55f 10 0x12e0222020206013802]⟩,⟨2,0xa00cc0fceb8765371f3e,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x12afbaccb84382d19e8b0,0x1001010200110,[.raw 2 0x1f77fd7 25 0x139020a3a053301280a2414230a2206210420021a0a001e15]⟩,⟨2,0x44530b89c65e2b2bfab2,0x110101210000,[.raw 2 0x35dddff 16 0x138012e012c0222080137020c020006]⟩,⟨2,0xe0180bf2183240e5ee22,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0x5967ad6c776ec97773e4,0x100101211000,[.raw 2 0x37ddd7f 17 0x131021e391e36052b01290a2216163c0d]⟩,⟨2,0x340c4ac0571b881f3452,0x1011010200110,[.raw 2 0x1d77fd7 10 0x139020a040131020004]⟩,⟨2,0x34f56c5fb80763569a1e,0x21011000011,[.raw 2 0x3f75ff5 10 0x13802012e0222020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15488.length) := [(0x44c00f0d52502f599c79c,0,13),(0x328320f2055d5311c0,3,40),(0x2ab008364d00d7d3f8dc4,11,13),(0x2f2864ad8571e453b3db0,11,26),(0x1ebc41e6a9d9ea8d75324,11,33),(0x9a9596218b11330a3658,13,13),(0x47e263e4bda847dc66c4,13,14),(0xdfc6ca9f53e729396ff0,13,26),(0x11165f19cc1baa4bbef0,14,45),(0x1680cc707d7698e56dfd8,15,54),(0x74321aa204e7a87187d2,15,55),(0x203539c2772c6b1ccbc9c,16,54),(0x2084aa2fe893855b089b8,17,35),(0x15e981635080ca9e98026,17,53),(0x538686c025250da051388,18,34),(0x265aec9a94236e8a45eee,18,46),(0x7852c5c8e7cac612fdc2,18,54),(0x176e504b5ee4a67a0170e,19,46),(0x145ee5f35e1b07a9cf6d6,19,53),(0xebb27c868a65e851e3c8,19,54),(0xc3ad94e58e9a06703dbe,21,57),(0x2766cecb382afec095232,21,58),(0x19bb8355710c65e4d9bf0,22,34),(0x42d7c8c9ec0bad1227074,22,35),(0x1152466f70b58e3ac5924,22,36),(0x1918bb9949d824bb1e54a,22,58),(0x3d7ac6ea3dece6d5a424,23,34),(0x233e656f38e5b9e34e31c,23,46),(0xd49ce4c9a6163d7b15b4,23,53),(0x292f76a3533c3ede3b500,23,54),(0x34b8acb74ce575ecaa40,24,38),(0x40bea4333330a00fe19a,24,40),(0x114b8fb2eedcb1ac16fda,24,47),(0x1b36cb1e35610c3ef890a,24,53),(0xd510040295a1d97c6b20,24,56),(0x5e00c4eb0246a3fdcafaa,24,57),(0x13735fd76389be7364a3c,25,53),(0x181d7f7ba7f4ea96e39f6,26,53),(0x34d78100e574efb1bf4c6,27,47),(0x16795e64a0ec92bd06970,27,56),(0xc0537807165280d5f6f2,27,58),(0x13cc25e01e3abba27c64,28,40),(0x12c799cfc0aac48a922ae,28,49),(0x6032964702442a9d0b58,29,45),(0x24baa1f878968b1e2ac06,29,49),(0x1dc00d92122d55b76cd4e,29,53),(0x2ec37be11d08fa7c92694,29,58),(0x4a6d4d5f0060d8d2c178,30,34),(0x144a80ec43d209a55038,30,46),(0x4f981d19df51f7a939c88,31,34),(0x1220aae1498256d06fb6,31,54),(0x16582de44a47747585a74,32,34),(0xa554d7251f1aa191dac6,32,49),(0x32cb4c7a3cb8ef2ec7c9a,33,45),(0x4e4b9b4d6090a63cb6b38,33,46),(0x203ee34019dd424bc70e,33,47),(0xe1dbf8c86a1a033ece32,34,39),(0x33e013528c123caf78f6,34,40),(0x8f8b1911341fe913d7a1,38,46),(0x101ae6af9b717e7d115c,38,47),(0x202443051ebace8a8bab,38,58),(0x5127b19cd09468baa236,39,46),(0x56a070cca7ef6b2cf790,39,47),(0x6271ea45457e25ed13d,39,56),(0x7caefbab3a20c24af89,39,58),(0x1e60fbf35774bd1d10d,40,40),(0x61866a5f9da1a85bdcec,40,54),(0x69f9829c826333db28f6,40,55),(0x481009cb1336287f60f9,40,56),(0x394df33560bafcda2457,41,46),(0x3215d27ae69413dcc288,42,46),(0xd6630d0b9f0806d00f7,42,54),(0x33d47db9ae6e1444f0aa,42,56),(0x7ba4b0aa9b1dcec1af3ab,44,54),(0x4cd978a4cd68208b0d2d,56,56)]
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
theorem conclusion : AffineWireTree.Solves t15488 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15488

namespace W113Vega13.C00.N15489
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15489
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15489.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x202b205dd495a6ea,0x110101011200,[.raw 2 0x35ddd7f 12 0x1370136012e060139020004]⟩,⟨2,0x11f5eb400f85fc2,0x110101011201,[.raw 2 0x35ddd7d 8 0x136020304013902]⟩,⟨2,0x1b006eb5d6486222,0x110101000210,[.raw 2 0x35ddff7 8 0x13402013a020004]⟩,⟨2,0x196342b77a914172,0x110101000211,[.raw 2 0x35ddff5 6 0x13202013a02]⟩,⟨2,0x1db494e3dffa794,0x1001010111200,[.raw 2 0x1f7757f 6 0x13a02013202]⟩,⟨2,0x72f7c4c300363c2,0x1100120111100,[.raw 2 0x17df55f 10 0x13a0224020b06013802]⟩,⟨2,0x6edde64691755ca,0x11021000011,[.raw 2 0x3d7dff5 10 0x13802013a0224020b06]⟩,⟨2,0xc44dfac68436578,0x11012000011,[.raw 2 0x3d77ff5 15 0x13802013a01310130012c040c020b]⟩,⟨2,0x78b22942e409430,0x1100102111100,[.raw 2 0x17df55f 15 0x13a01310130012c040c020b013802]⟩,⟨2,0x69c0ac33cac7a86,0x1001010200110,[.raw 2 0x1f77fd7 27 0x1390205380531052e0128322432230a220a2102200a1c14003c17]⟩,⟨2,0x852032cdc3431bc,0x1001012111001,[.raw 2 0x1f7757d 12 0x13a0131012b020008013402]⟩,⟨2,0x958a539bd676674,0x111021000011,[.raw 2 0x357dff5 10 0x138020b04013a022404]⟩,⟨2,0x170a6dd479d3b6ac,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0x96348bf04923164,0x1011010200111,[.raw 2 0x1d77fd5 17 0x1e391e36052b01290a2216163c0d013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15489.length) := [(0x423d28889854dd78,0,13),(0xf5bb7d28f9d3e68,0,22),(0x9fafe30f4b81c1d4,3,26),(0x2c0794c9a8b38b4,3,33),(0x569310cf419e53d0,11,13),(0x7c1743c47f76e88,11,14),(0x23e8ff021197ad00,11,26),(0xb716266e3e6ba2a6,11,45),(0x41b5d67a1742f590,16,34),(0xaf47945bcc7b40cc,18,34),(0x1b903a551bc0a232,18,53),(0x2c462eceb070e156,18,54),(0x4ef513f52de0294,22,22),(0x65779f39481cf658,22,34),(0x7336f6424cdfc800,22,36),(0x1f7e9e5679aac10,22,45),(0x84add5f75371c8b8,23,34),(0x170844f405223500,23,46),(0x132dbe4be855ed66,23,53),(0x101a5e4124e08018,24,24),(0x2b9852bd7b06ecc,24,40),(0x2bc9af2c499da57a,24,49),(0x1254916d25a3cca,24,54),(0x64fec41bc337646c,25,46),(0x4a2da12f2cffcfc,25,53),(0x24f5dc278c796654,26,29),(0x36e7e429167bc856,26,46),(0x9cc2ae0e2ffaf78,28,36),(0x308f13b5a5fca368,29,35),(0x666ccf5964233754,29,45),(0x43c9ccd3fd8b9a92,29,49),(0x2252c9ccf7c1253e,29,53),(0x64d8f07cc4a43a84,29,58),(0x1b035cb0784a9392,30,46),(0x6216c38bf0570b30,31,34),(0x6e9a0d93941238e,31,52),(0x63eb1445f4e9c3a0,32,36),(0x201bbb2432fff238,32,46),(0x3d67726df8d850e,32,52),(0x5a76774db0a6f342,33,46),(0x14a92937254c499a0,34,35),(0x569adebbf8e0c976,34,44),(0xd8696bd3068825c,34,49),(0x244d938427beb5620,34,58),(0xadda223f2ac358d4,35,55),(0x383fad8990846e0,36,40),(0x3d53150e739f11c8,36,51),(0x2bb8e77f2e0d1c1c,36,53),(0x23373bbaf9655b19e,36,54),(0x127ac03e09b892778,36,55),(0x226d9d227e52c801c,36,56),(0x50c3aafa7ba6c5b,38,46),(0x427847c1b6b9c18,39,46),(0x707f545cf8d88b2,40,46),(0x9a469d5d8173c5a,40,50),(0x18ed6b1f18ff160,40,52),(0x7cdb74efb79416c,40,56),(0x142faa25ff770c,42,53),(0x11820147405cb9c,42,56),(0x8916635ae66cc0e3,43,53),(0x5558088b2ea56e63,43,56),(0x27b021d0ef3bd3c8,45,55),(0x90e58f18908b0e35,46,49),(0x2de3af7c4fdecadd,46,51),(0xb2e1a1c838c88dbd,47,55),(0x24d67b9678f74e5c,48,54),(0x36600f39a1e0183b,50,53),(0xa01ef01f831d8bc3,51,53),(0x5ed0232f7d8d5d7,52,52),(0x752694e55201bbe9,52,53),(0x148a766b227b6fdce,52,54),(0x50c60b03de42321e,53,54),(0x3f9a368b30f9259c,53,56),(0xfc8a4f4a285545e4,54,56),(0x9951526b3d539b08,55,57),(0xa8ce24a623576aa6,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x17faff2acc2ef8fc,![1,-3,-1,1,2,0,0,2,2,1,-2,1,-4])]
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
theorem conclusion : AffineWireTree.Solves t15489 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15489

namespace W113Vega13.C00.N15493
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15493
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15493.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x97cc7121f4e39c2,0x2000100111100,[.raw 2 0x3fdf55f 31 0x139020538053719360a32052e0a2d0a2b01280a22021f041d0c0e040d371b]⟩,⟨2,0xf4dfb516aa484e,0x1000200111100,[.raw 2 0x1fff55f 23 0x1390201af36322d0329072864241e1f461d781b03a911]⟩,⟨2,0x103fdccd4ae4f36,0x1000100211100,[.raw 2 0x1fdfd5f 36 0x139027d3601af3501962f02ac2d0829072801fa220a1e781c3c1b141a3219461604f11b]⟩,⟨2,0xfd9ec1907166f2,0x111211000011,[.raw 2 0x3575ff5 23 0x1af36322d0329072864241e1f461d781b03a911013902]⟩,⟨2,0x1efee54fbd86136,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020139020904]⟩,⟨2,0x2ff63c05a0e9ab8,0x110101000121,[.raw 2 0x35ddfdd 8 0x132020136020404]⟩,⟨2,0x351d176405ff122,0x1000010101121,[.raw 2 0x1ff775d 31 0x1390136012d0200087d397d367d2f04270126282001be1d2818280d02de13]⟩,⟨2,0x2dbcd3b772189a6,0x1001010111020,[.raw 2 0x1f7757f 8 0x136020404013202]⟩,⟨2,0x186b3457ee8efd2,0x1011010200110,[.raw 2 0x1d77fd7 27 0x539053805350a2f0a2b0a22021d041804160a0a0f150131020004]⟩,⟨2,0xb637dee5d3c4e6,0x1011012000110,[.raw 2 0x1d77fd7 14 0x139012f012b0209080131020004]⟩,⟨2,0x2c4bf57f408fa2a,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,0x333a0f765db60a8,0x1000010201110,[.raw 2 0x1ff7f57 25 0x1390136012d060538052d052c0a2b0a22021d061c02180f11]⟩,⟨2,0x3f1b353c57594fc,0x111101210001,[.raw 2 0x355ddfd 25 0x538052d052c0a2b0a22021d061c02180f1101390136012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15493.length) := [(0x21a5500a5676580,0,38),(0xf35b163187b298,0,40),(0x9c795c45799b60,3,40),(0x217e638fcc19eb0,4,40),(0x2c4231f340e3d4,10,31),(0x4330e4635f4324,10,41),(0x298f3bd43559b0c,13,13),(0x5c13b5d501ac96c,13,26),(0x16efbca5c6de42,13,40),(0x39208b88492952,13,45),(0x367046d0a20031a,13,46),(0x9aca12e937da3d4,13,54),(0x40e615ff878c460,14,14),(0x2cadaff78303ca,14,45),(0x4a98d302a422ec2,14,53),(0x3c8f0628f68368,15,22),(0xbc3578d32a52388,15,45),(0x63352577664718,15,57),(0x3399b348fa3e210,16,45),(0x1933b876830c7fc,16,47),(0x19dca0cc9e4d6c8a,16,57),(0x4c7e85e8107dbb0,20,24),(0x54272f02e259440,20,47),(0x13fa82e6ffc6a58,22,22),(0xea1d412804cbf3c,22,36),(0x35ff71a3865150,22,40),(0x3d91b031856c8aa,22,43),(0x1e3e080b2aa11d2a,22,45),(0x9886e4bf5c5312c,22,54),(0x341b573b1ee8026,22,56),(0x7ebd721f860970,22,57),(0x1f0ce63f90bbb0c,24,29),(0x7396940bb54b4ba,24,34),(0x108f42fbb58aa6c2,24,36),(0x36ff6d14763c91,24,42),(0x39cb4a05daa5a5d,24,51),(0x13df41d1540a302,24,53),(0x8334226b3662fae,24,54),(0x8dde18abfde8ac,25,29),(0x486ea0aaa42a5c,26,40),(0x11484639f0a5ad6,26,46),(0x1a8103b0cd4898b6,26,54),(0x27fa2032ab0adaa,26,57),(0x4870b99f007b590,27,57),(0x69fd03d4e4c9fe4,28,36),(0x1194270e549489c,28,40),(0x42ad60c611bc19c,28,53),(0x1933b876830c7fc,28,56),(0x207f01aa93a303c,29,29),(0xce2cf2e0042a58,29,32),(0x2c5567b5bf58b5c,29,34),(0x173e2f30fd7b31c8,29,36),(0x135418aed0befe5c,29,45),(0x5cf481d6f964264,29,47),(0x4b8c5175c3a1b32,29,57),(0x1f1546bf5a37ac,31,45),(0xa39784c780a8d6a,31,47),(0x1933b876830c7fc,32,43),(0xec1da3b40dc4dc8,32,54),(0x1db6a91adaea30,33,40),(0x35a2d12d8c52afe,33,45),(0x5c79a1a2e659b4a,33,57),(0x194bbcc3a48a46a,35,40),(0x2f8bb186d56fe3c,35,54),(0x1669ac134dd3d5b0,35,55),(0x189b15f52a285d5,38,57),(0xd8e74b79cf3ad9,39,47),(0x1e85301f785f70b,40,45),(0x7deb46dbccee13,40,46),(0x94cd863613b86f,41,47),(0xa8a9cfd7d0f30a,42,47),(0x9cb67dbf67167d1,55,55)]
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
theorem conclusion : AffineWireTree.Solves t15493 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15493

namespace W113Vega13.C00.N15495
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15495
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15495.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xde580427297afb2f0e,0x110101000210,[.raw 2 0x35ddff7 8 0x13402013a020004]⟩,⟨2,0x1205049194367d8be16,0x110101000211,[.raw 2 0x35ddff5 6 0x13202013a02]⟩,⟨2,0x14fcc6bf1c853d5a31e,0x1001010111200,[.raw 2 0x1f7757f 6 0x13a02013202]⟩,⟨2,0x244bf44a7cfc613f0,0x1001010111201,[.raw 2 0x1f7757d 8 0x13a020004013402]⟩,⟨2,0x1a820190dc6df31808,0x2100100111100,[.raw 2 0x37df55f 8 0x138020304012b02]⟩,⟨2,0x8694a6f1f1713436ce,0x1001012111001,[.raw 2 0x1f7757d 12 0x13a0131012b020008013402]⟩,⟨2,0x646117f3cc69b0568e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x138020304013902]⟩,⟨2,0x61b0260576e59736ce,0x100102111100,[.raw 2 0x37df55f 13 0x13a01310130012c0209012b02]⟩,⟨2,0x70bb294894114cd446,0x1011010200110,[.raw 2 0x1d77fd7 14 0x13a0134012b0222080131020004]⟩,⟨2,0xcedee8aa785f55b194,0x1011010200111,[.raw 2 0x1d77fd5 21 0x538052d052b0a22021d0218041602150f11013102]⟩,⟨2,0xd6849f739a70f397f0,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404013902]⟩,⟨2,0x36a4199855d527d626,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,0xd6f2a38529144150c2,0x111021000011,[.raw 2 0x357dff5 8 0x13902013a022404]⟩,⟨2,0x3ff523835bdd813f30,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0x593c38a48eedbff37e,0x1011012000011,[.raw 2 0x1d77ff5 13 0x12b02013a01310130012c0209]⟩,⟨2,0x727a73689bd44a785c,0x110101010120,[.raw 2 0x35ddddf 10 0x1340204040136020004]⟩,⟨2,0x948460b5522478345e,0x110101210100,[.raw 2 0x35ddddf 23 0x538052d052c0a2b0a220620021d02180f110136020004]⟩,⟨2,0x59d89d30a5e4b8526a,0x110101210101,[.raw 2 0x35ddddd 23 0x538052d052c0a2b0a220620021d02181e000f13013602]⟩,⟨2,0x2b9304db77579faa5e,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0x24887f90bce88611b0,0x1110010200110,[.raw 2 0x15f7fd7 29 0x14380536142f052e052d0a2b0a231e2204160410020d23170133020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15495.length) := [(0x244fe3f137a2db3c13c,0,13),(0x53225f19504e3cdd8d8,0,18),(0x1132415ed8c37a4a6f6,0,55),(0xa42420fdb8e78cb3d8,13,58),(0x36ecbed3b1cc0cb0ec4,14,45),(0xf28841577a37ea7aac,14,54),(0x86dfcfdd3797300272,15,46),(0x144f25b6d3aec84d6c2,17,56),(0x3ca35012b524f965e30,21,34),(0x2cf86ccc0169910e1a,21,46),(0x114ec5d5b018b5666a6,21,54),(0xbaf323993a8cb04130,22,22),(0x3ffb7480d6716e8cb8,22,26),(0x144db3d0396f399f3b8,22,35),(0xb33e894d5ff06decd5c,22,36),(0x3f53174884096966a2e,22,45),(0x180c673c80780703ecc,22,47),(0x405809289d0c0ff910,22,54),(0x137fa5234af09cf310a,22,56),(0x10081744546b22fbb2c,24,24),(0x7df55e652db4bbe806,24,56),(0xb0233b934b6ac5fab0,25,29),(0xc2935fda16ae2a7f88,25,34),(0xfbe8a0bf9276b23614,25,43),(0x235fe30e1e367e048c0,25,46),(0x8b611edcddb746c1d40,26,34),(0x57ec8729051968e68fe,26,46),(0x45ee47970bf9021b0c,26,56),(0x73687c53175dcad32,27,40),(0x2d67816c4712d07ffd8,28,36),(0x142d36f98d4b45568e4,28,47),(0x27610786a306db3d68,28,56),(0x426aff88afcb1255e34,29,35),(0x117f6155f47537172b2,29,43),(0x44234a2142f79e99bb4,29,58),(0xabc1515cf03a169d74,32,34),(0x277c43d7e0c2869ec08,32,36),(0x2d5785ee37bb65a1fa8,32,46),(0x2b395afb75b977ac358,33,34),(0x282287544205ed9c5e4,33,35),(0x31784a92386d27c2fb2,33,46),(0x222aaf68ae7a0aade20,33,54),(0x932dc656dc16b267c4,33,56),(0x1973749c3220373f0fee,34,58),(0x1b48f4399be50adbf02,36,51),(0x33cf982bcbddaeefe92,36,52),(0x344d7d87c71b5759b3,38,56),(0x2d36576797505b117,40,40),(0x1f6e198a5dbfdb5ab2,40,46),(0x205b476bdc951883c3,40,49),(0x9412a2c11a4d44e90,40,50),(0x13400cce6f8bcfe31e,40,51),(0x7d40ef5fe586c0bd35,40,52),(0x2c0bd3025a8410374f,40,57),(0x359f03add1fe2b6ce4a,43,43),(0x41dd9ccb0ff0145323c,43,54),(0x436ab09ffcf04488e2,45,46),(0x47a1070cef7fe6d2bfc,45,48),(0x2771a88831e66727a3,45,53),(0xea2037a29f91ded35f,46,46),(0x179db1df89dc2573a1f,46,56),(0x22bec49b41f309c5c13,47,48),(0x44852b9297482dc843a,47,52),(0x2f2207a8f94aa35cb37,49,53),(0x2d8b976f1efc2bc1bd7,50,53),(0x2f447faaeb1eaa74926,51,51),(0x1f69db60ade04b7f38e,51,53),(0x86f0a6dd354fec92b6d,52,52),(0x10f7d6e7ca71d53e273,53,53),(0x5b5309418f4009c0da6,54,55),(0x1b55fc06d647535e768c,54,58),(0x4d9f51a7c778dfa03dd,55,55)]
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
theorem conclusion : AffineWireTree.Solves t15495 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15495

namespace W113Vega13.C00.N15496
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15496
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15496.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xfe34bb4f4acf7d8e0,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0xd47c272b97eef6cdc,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x4b402ad5c987700f8,0x1001010111120,[.raw 2 0x1f7755f 17 0x53605340220041a0218020d0a0d013a02]⟩,⟨2,0x45b0274d648ca2e94,0x1200100111100,[.raw 2 0x1fdf55f 8 0x138020304013902]⟩,⟨2,0x54680a42f07bf0198,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0xe54e4de7d8787b40c,0x110101010021,[.raw 2 0x35dddfd 10 0x13a0204040136020204]⟩,⟨2,0x803e5ab1a9c595008,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x8328b2b99ad25b95c,0x1011010200111,[.raw 2 0x1d77fd5 21 0x538052d052b0a22021d0218041602150f11013102]⟩,⟨2,0x43f7bbaa53b2792dc,0x110101210100,[.raw 2 0x35ddddf 23 0x538052d052c0a2b0a220620021d02180f110136020004]⟩,⟨2,0x37061053a87bdecb4,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0x14bc7f91d739af238,0x100102111000,[.raw 2 0x37df57f 8 0x13102012b020204]⟩,⟨2,0x180b22f533a2ab944,0x100101211000,[.raw 2 0x37ddd7f 21 0x131020538052d052b0a22021d0218041602150f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15496.length) := [(0x27a756f2e1f5c6fad0,0,13),(0x1750b2f214e30840a8,0,31),(0x2052358fcec520aa0,0,33),(0x3727bdc5f0b260cb8,0,40),(0x1c2ddb69b79f9b4200,2,56),(0x28c33a3e513b5168,13,40),(0x55296c503ea1cd648,13,43),(0x236bc771eefc1ce720,14,36),(0x9381f0498b18c3e8,14,40),(0x2f0b54e89fc407518,14,43),(0xd5894e9eff2b79de8,14,45),(0x1d085582efbc0aa72c,14,47),(0x1d665a0c9e9171ce14,14,54),(0x1641aeddc14b39a4cc,14,56),(0x966b467356384d324,15,46),(0x4778cc7591b93974,16,46),(0x66cfadc44cc650f4e,17,46),(0x3dd166f3d42f3a6ea8,18,35),(0xecc3f6159afd58c82,18,46),(0x8765cb123aafa6018,22,22),(0x43ecc7173717f6650,22,24),(0x1c7382a39038d32d08,22,35),(0x26f97bdb0730f3f3c8,22,36),(0x862343564e03e16c,22,40),(0x1024b728045964a82c,22,43),(0x33763566964f4f09cc,22,45),(0x7002ca1c1db65a456,22,46),(0x1242ccc3bacabbac28,22,54),(0x18d0832d33d4242b50,22,56),(0x138b4b31bf01610a40,23,35),(0x16df271cffc6585296,23,46),(0x29ab5fec0f97e8900,24,24),(0x2145dc1ec39cb0d56,24,38),(0x494216b6cceb9c8a2,24,40),(0x6a634d18478d87156,24,43),(0x39259053b3ea4201e0,24,53),(0xabfb73acea17a09a,24,54),(0x138abe0807d7c3c8c6,24,56),(0x6ccee9ed6065a4a00,25,29),(0xcd8e0b167e01bb088,26,34),(0x1432b81dfac4d08118,26,35),(0x20e4a44bf8b73574,26,40),(0x1ff740353b4eaa10ac,26,46),(0xb6643f56c43d0d900,27,47),(0x32ac67334b4bda1208,28,35),(0x8378a62e92020ebe0,28,45),(0x113c6b4ddb37be3f98,28,47),(0x4911b78590ebb6aa8,29,29),(0x2615d06b7f7945400,29,40),(0x8548887e7952235dc,29,56),(0x34a4f5351ba39989ec,29,58),(0x8311367d3869beb4c,31,45),(0xe0739fa0d3b9ac6d0,31,46),(0x1274986f7ee5a41c06,32,46),(0xdb04d2e3594d96e78,32,47),(0x138a85c9f7471f053c,32,49),(0x71fd0c89e15d30338,32,54),(0x17c4086312e58cde8c,32,56),(0x486a39bd59449c31b8,32,58),(0x15d4716e989883a090,33,34),(0x235efd5992df8e260,33,35),(0x1fa507f3712a98728,33,56),(0x2b5afc19ed65bd8fb4,34,55),(0x2860041a724d03528,35,39),(0x10b67cbfb9a227b208,35,54),(0x1da48affe9c6caa06,38,47),(0xacdcd5f297b43f86,40,55),(0xa6da54853840c106,40,57),(0x8cbf28afcaa5d93b6,45,57),(0x15a881cbc5caca8d66,45,58),(0xb39a49c8429a36ba9,46,46),(0xb4cf2ba5d57e2e721,46,56),(0x97ca79fefc1c72e54,49,55),(0xf77d3844407f2d68e,53,55),(0xe5121592db78a030e,54,55),(0x4115be863547f58332,55,55)]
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
theorem conclusion : AffineWireTree.Solves t15496 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15496

namespace W113Vega13.C00.N15498
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15498
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15498.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,6711,0x110101000120,[.raw 2 0x35ddfdf 10 0x1340201360204020006]⟩,⟨2,39177,0x110101000210,[.raw 2 0x35ddff7 8 0x134020139020004]⟩,⟨2,0x41153,0x110101000211,[.raw 2 0x35ddff5 6 0x13202013902]⟩,⟨2,0x35c93,0x1001010111200,[.raw 2 0x1f7757f 6 0x13902013202]⟩,⟨2,0x21f08,0x100102111100,[.raw 2 0x37df55f 13 0x13901310130012c0209012b02]⟩,⟨2,25376,0x1011012000011,[.raw 2 0x1d77ff5 13 0x12b02013901310130012c0209]⟩,⟨2,19109,0x1011012000111,[.raw 2 0x1d77fd5 10 0x1390132012b06013102]⟩,⟨2,97009,0x1011010200111,[.raw 2 0x1d77fd5 12 0x1390132012b022208013102]⟩,⟨2,5995,0x110101210101,[.raw 2 0x35ddddd 10 0x12c020a020006013602]⟩,⟨2,15310,0x100101211001,[.raw 2 0x37ddd7d 14 0x13102000401390134012b022208]⟩,⟨2,67622,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,69079,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,28711,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15498.length) := [(2917,0,0),(4933,0,1),(4543,0,2),(4616,0,3),(4222,0,4),(4716,0,5),(4777,0,6),(4589,0,7),(5127,0,8),(3759,0,9),(5257,0,10),(4931,0,11),(3842,0,12),(0x33ca71,0,34),(0x470dc,0,36),(0x224db7,0,43),(0x5ee63,0,53),(0x166543,0,54),(2967,0,55),(2500,1,1),(4606,1,2),(6085,1,3),(4485,1,4),(5265,1,5),(5262,1,6),(3658,1,7),(4542,1,8),(3874,1,9),(4448,1,10),(4180,1,11),(3507,1,12),(2610,2,2),(6015,2,3),(5049,2,4),(5113,2,5),(5093,2,6),(3852,2,7),(3914,2,8),(4569,2,9),(3220,2,10),(4966,2,11),(4521,2,12),(0x784361,2,34),(3347,3,3),(5968,3,4),(4525,3,5),(4488,3,6),(3217,3,7),(2947,3,8),(3481,3,9),(4611,3,10),(3987,3,11),(4274,3,12),(0x183a5e,3,34),(0x2fd3af,3,35),(0xc713a,3,57),(2552,4,4),(4724,4,5),(4714,4,6),(5027,4,7),(4764,4,8),(4441,4,9),(4723,4,10),(4381,4,11),(2612,4,12),(2286,5,5),(4527,5,6),(4097,5,7),(4271,5,8),(4248,5,9),(4983,5,10),(4272,5,11),(5569,5,12),(2297,6,6),(4074,6,7),(4288,6,8),(4214,6,9),(5004,6,10),(4327,6,11),(5530,6,12),(3304,7,7),(5304,7,8),(6170,7,9),(4758,7,10),(5692,7,11),(4633,7,12),(2395,8,8),(5504,8,9),(5015,8,10),(5179,8,11),(5855,8,12),(2812,9,9),(5133,9,10),(4811,9,11),(5095,9,12),(0x34b3b,9,47),(2384,10,10),(4632,10,11),(3335,10,12),(0x291fe,10,54),(2912,11,11),(5075,11,12),(3005,12,12),(0x19d37,13,43),(0x4454b,14,36),(90288,14,54),(0x3cfd4,14,55),(0x28f59,18,34),(0x26968,18,46),(28747,19,46),(0x142bd0,22,34),(0x1908f0,22,36),(32991,22,46),(0xf9f00,22,47),(63208,22,55),(47627,22,57),(0x200cb,24,35),(0x8493c,24,46),(0x2f225,24,47),(34486,24,57),(0x78129,26,46),(0x4a707,28,46),(85889,28,55),(0x13f852,29,35),(4108,29,40),(34007,29,47),(0x3cbb7,29,54),(0x8acc1,29,57),(80923,30,46),(0x6c13b,32,36),(74267,32,46),(0x301cf,33,35),(10151,33,40),(0x23165,33,46),(0x2ddb27,34,51),(0x97ed5,34,53),(0xa6aa2,34,55),(15070,34,56),(0x7900df,34,57),(0x59e48,35,54),(0x233cab,36,46),(0x23296f,36,53),(17853,40,47),(603,40,52),(0x240a6,43,43),(36823,43,45),(0x2c9f8,43,56),(0x26e60,44,46),(0x580f9,44,53),(0x141d2a,45,52),(0x1b522,46,51),(0x47b0f,46,53),(78171,47,50),(0x2fadd,47,52),(0xcf52e,49,52),(0x4d555,53,55),(0x1f6b78,54,57),(24767,55,55),(0x79fce,55,56),(0x3e885,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(246,![1,23,-1,25,40,-13,-13,-5,-29,-2,17,-13,-26]),(429,![0,9,0,22,-18,22,22,-40,-2,-22,-8,-26,-2]),(0x18792,![0,1,-4,-2,0,0,0,-1,0,3,1,-2,1]),(1814,![2,-8,40,19,-2,-4,-4,10,3,-27,-8,18,-8]),(1829,![11,-11,-9,-6,-4,6,6,10,19,-4,9,-8,-40]),(1031,![9,18,27,40,11,6,6,-30,-23,-26,-15,-2,-14]),(736,![4,28,6,-13,40,-28,-28,3,-36,9,20,4,35]),(5804,![40,14,-17,-8,-10,-1,-1,-6,6,-19,18,13,-7]),(1116,![10,1,-40,3,13,12,12,-19,-17,27,-22,1,-1])]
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
theorem conclusion : AffineWireTree.Solves t15498 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15498

namespace W113Vega13.C00.N15499
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15499
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15499.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x9a593e4634e1f89031d015aafc,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x51a0dcaee0fe25b36a6fba2bf4,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,0x323789c8c8b755d900d23a4174,0x1001010111120,[.raw 2 0x1f7755f 17 0x53605340220041a0218020d0a0d013902]⟩,⟨2,0x7562640b6962eaff8379b75bfc,0x110101010021,[.raw 2 0x35dddfd 10 0x1390204040136020204]⟩,⟨2,0x531b51496e885a218e9cacf4b0,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013102]⟩,⟨2,0x52ee4e7d28a8907964f3fe1b8a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x5020d72e702f0ebe75401ab082,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x2bab1cb81eaeb6b57e4561a08c,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0x12ea2e452d6f1731e5e93c992c,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,0x201d7db896c0ed21c624cddcd4,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15499.length) := [(0xf20e0b40e87683f55eef13daa8,0,13),(0x866f6bf722acf615a6dd995314,0,15),(0x175a31f06349bbcba49439c910,0,22),(0x6092b29e00d0dcd6dbe9b12748,0,28),(0x9e335757d241ec9ab4bd697560,0,29),(0x292faeb2a45c7c13b2d93cc7624,0,34),(0x441989e35a9669a6654846cde28,0,45),(0x2d19929310fd497416bbc279348,0,47),(0x6df0fb1209f5ea971c3a21c061a,2,47),(0x5a39bf4390d3e07b5e469e5b3e8,3,35),(0x463d127da0b4ae3f8aab2e8293c,10,36),(0x1d813f0353588d3b2f9da344b4,10,40),(0x12a3f7f797f064c5cce29b2cff8,10,54),(0x109788e13090c90799e10edc49c,11,24),(0x7db5878f491928bd105af759ec,14,24),(0xe50141e3bb16937974923eb30,14,25),(0x3239bf854291463d8a58bd3f770,14,34),(0x1b3d7547a29a85b5f2483622d2c,14,36),(0x62b305523d1d1bd9e10fd7e22,14,40),(0x21c31981cd2a5162e27d9eb5a84,14,47),(0xd031c9d16ad2bc86680843993a,14,54),(0x10f130ae63e0c95cd4195d0410,15,56),(0x191e8b1583db84522e900d39c4,18,34),(0x117b82a46aca1c4fc5286dcb250,18,35),(0x34f14c414e0fd06e79b5b02780,22,34),(0x139f4ebf37364bdbbe232bf3e3c,22,35),(0x1aeabfc05119d40497c5a29ee58,22,36),(0x1be59b03e962c40389c74c4e0,22,40),(0x15d062d04acd3f28ea5c2652c32,22,45),(0x5ff3f5c68124a3bae4cc9c9bd4,22,54),(0xc01fcd0ac272cd015a881ce8e8,22,55),(0x44c0f294c912fa41a082346e10,24,24),(0x2e2e651e08c894569e33c377c0,24,34),(0x149ec3fa0e284def38d98fdb390,24,35),(0x1b89e250edafcf9ccd2bce6f1c,24,40),(0x114ff88da4b76ec7cfabf9f2974,24,46),(0x447148b02980ecbb011ed5ee2,24,47),(0x15abc3553539481b8dc5548fd1a,24,53),(0x26427f7857f5212e2e0274fea64,26,34),(0xb569f0d6a630de0946e8b5c7b2,26,46),(0x474d6b02146c5d3381491d7940,28,45),(0x1887b88ee7ae76846401c4b5e6c,29,35),(0xdf073df7b37071c563630f5684,29,36),(0x2bfc7a731772d103844efc11c,29,40),(0x5578cabfd3f7e6ae7a8976495a,29,45),(0x516c00ff5eff1a2077854bc870,29,46),(0x60c4e9cdc89e9551dea4c34aca,29,55),(0x1f93708df83cdfe78ec7ee16650,29,57),(0x22daefd888b3c7227f75a74a64,31,35),(0x1003dc4f628ee05f3e1335db550,31,46),(0x30cd89575ae7678ccc7abc96ec4,32,34),(0x18f95b03010d8da991482495200,32,49),(0x71a903b7bac1b6a6870ef0f7e,32,57),(0xd2b87af610dd14c9d691abf30c,33,34),(0x43841db7843a1a13dd50d7e13a,33,45),(0x6f7880cc522b34bb4870b3925e,33,46),(0x103ef9853850cb899b75b8fa864,34,56),(0x22026dc83ff01c15b1636c2422e,35,54),(0x75740cdfef2822b3fac6c6d038,35,55),(0x1711682ac50a516fee9a1634d74,35,56),(0x349c079f4258beaf6f7524ca72c,35,57),(0x482915ca12ba3d9a316d73a8ae,36,46),(0x27809bcff89a0ff7149661111c,40,55),(0x647a2c560f6e1148ba4034e71,40,56),(0x701a554dd5b5864e29aaae75cf,43,55),(0x1638e4eaadba50782f8aa50bc5d,44,46),(0x12a5fe84d2b33cd907a5f718fde,45,56),(0x1bb19b1b1980e85ff4ddd42465f,45,57),(0x11d9bb06c03f7150b027fdc63b,46,49),(0x4b74815450969104a97b7fac56,46,55),(0x1a027dcc932acff7c165e431db,53,55),(0x35f6df9bf7aa6de59f88e9eef2a,55,55),(0xc8601398db61e5282cd43e7eae,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3961faf7b75970005f3f6ce9ec,![3,0,0,1,-2,-1,-1,2,-1,-1,3,-1,4]),(0xa90cc6f1248d90490628e3d3c,![2,-1,-4,2,3,2,2,-3,-3,3,-3,-1,3]),(0x2bbbf20f6310c15619c7756c,![6,0,14,40,-10,-1,-1,15,-7,-17,3,-16,3]),(0x3ae8f787c37586c25a97005430,![1,-1,-4,-3,2,0,0,2,0,2,3,-3,0]),(0x737adbddd0be450aa74dc6a4,![25,11,0,23,-14,-13,-13,16,-13,2,10,-7,40]),(0x12837222870d69b650c5d5bd4,![1,-2,40,8,-4,11,8,-26,-6,-17,-11,9,4]),(0x82d85fc8d529e97e3b322ddcc,![2,3,-1,1,1,-1,0,-2,1,-4,1,-1,-4])]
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
theorem conclusion : AffineWireTree.Solves t15499 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15499

namespace W113Vega13.C00.N15501
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15501
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15501.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,2414,0x110101000120,[.raw 2 0x35ddfdf 10 0x1340201360204020006]⟩,⟨2,0x33df3,0x110101000210,[.raw 2 0x35ddff7 8 0x134020138020004]⟩,⟨2,0x1cf6a,0x110101000211,[.raw 2 0x35ddff5 6 0x13202013802]⟩,⟨2,0x28e9f,0x1001010111200,[.raw 2 0x1f7757f 6 0x13802013202]⟩,⟨2,30483,0x1001010111201,[.raw 2 0x1f7757d 8 0x138020004013402]⟩,⟨2,16835,0x1011012000011,[.raw 2 0x1d77ff5 13 0x12b02013801310130012c0209]⟩,⟨2,93126,0x100102111100,[.raw 2 0x37df55f 13 0x13801310130012c0209012b02]⟩,⟨2,42115,0x1011012000111,[.raw 2 0x1d77fd5 10 0x1380132012b06013102]⟩,⟨2,76250,0x10110201100,[.raw 2 0x3dd7f5f 25 0x137020a35052e052c0a23021d041a0213020d140c14001415]⟩,⟨2,60844,0x1011010200111,[.raw 2 0x1d77fd5 12 0x1380132012b022208013102]⟩,⟨2,51812,0x110101210101,[.raw 2 0x35ddddd 10 0x12c020a020006013602]⟩,⟨2,43814,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,3857,0x100101211000,[.raw 2 0x37ddd7f 12 0x1310201380132012b022208]⟩,⟨2,79764,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15501.length) := [(3305,0,0),(6141,0,1),(5873,0,2),(5882,0,3),(5536,0,4),(6243,0,5),(6289,0,6),(6037,0,7),(6323,0,8),(6206,0,9),(6507,0,10),(0x135edc,0,11),(6865,0,12),(0x946a7a,0,34),(0x5d6bc7,0,36),(90534,0,44),(0x30e9aa,0,45),(0xb2be7,0,46),(72405,0,49),(0x46ec0,0,55),(2799,1,1),(5098,1,2),(5407,1,3),(6007,1,4),(6280,1,5),(6106,1,6),(6610,1,7),(6369,1,8),(6848,1,9),(6756,1,10),(5565,1,11),(6776,1,12),(3560,2,2),(5790,2,3),(5660,2,4),(6513,2,5),(6382,2,6),(6280,2,7),(6926,2,8),(6164,2,9),(5584,2,10),(6583,2,11),(6112,2,12),(0x176723,2,47),(2597,3,3),(6133,3,4),(6185,3,5),(6257,3,6),(6593,3,7),(6576,3,8),(6897,3,9),(6351,3,10),(5766,3,11),(6245,3,12),(2964,4,4),(6183,4,5),(6254,4,6),(6687,4,7),(6607,4,8),(5267,4,9),(7071,4,10),(5534,4,11),(4049,4,12),(3120,5,5),(6293,5,6),(5717,5,7),(6269,5,8),(6131,5,9),(5742,5,10),(5956,5,11),(6379,5,12),(3158,6,6),(5757,6,7),(6303,6,8),(6183,6,9),(5814,6,10),(6014,6,11),(6453,6,12),(3332,7,7),(5383,7,8),(6252,7,9),(6222,7,10),(7043,7,11),(5874,7,12),(3062,8,8),(6249,8,9),(5107,8,10),(6192,8,11),(6733,8,12),(2243,9,9),(7090,9,10),(6347,9,11),(4516,9,12),(3033,10,10),(6531,10,11),(7344,10,12),(3859,11,11),(6241,11,12),(0x29cf5,11,55),(0x170cea,11,56),(2802,12,12),(0x121316,12,34),(8151,13,14),(0x6a422,14,36),(9452,14,40),(0x623b1,14,47),(0x2d6a6,14,54),(27498,15,46),(55577,16,46),(0x1c0f6,17,46),(38685,18,46),(0x3f719,22,34),(0xd907a,22,36),(0x66f62,22,47),(0x1c664,23,46),(0x27a54,24,47),(0x2e2ca,24,56),(14125,25,53),(0x8b7e8,26,46),(24917,27,46),(0x174e3a,29,35),(25182,29,40),(2352,29,43),(31734,29,53),(0x27e30,29,54),(0x49da0,31,46),(0x6d58c,32,46),(42041,32,49),(55011,33,34),(0x89918,33,35),(79134,33,44),(92430,33,56),(0x373af,34,35),(23648,34,43),(0xdd4b9,34,48),(0x2f009c,34,50),(0xc4793,34,51),(0xa6c96,34,55),(0x9d5e31,34,56),(0x2fa57d,35,54),(0x2edb55,36,46),(0x2fdc8e,36,53),(0xf8445,36,55),(0x72454,36,56),(0x1c45a,43,43),(0x93f0f,44,46),(0x285f2,44,48),(58017,44,50),(0xce958,44,53),(0xc36e4,44,55),(0x7b716,45,50),(0x1c9a7,45,55),(0x7ee34,46,55),(0xaf29f,47,52),(10735,47,56),(25565,49,50),(0x83e40,49,53),(0x29a0f,49,55),(34316,53,53),(0x10f09e,54,56),(0x75bbb,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(55190,![1,4,2,4,2,-1,-1,-2,-3,-2,-2,1,0]),(127,![9,38,19,40,16,-6,-6,-21,-25,-21,-18,13,-1]),(517,![9,-18,40,-4,-27,15,15,-24,28,-10,-28,11,19]),(312,![6,10,-16,1,2,8,8,-24,7,-4,-2,-40,8]),(1813,![0,7,-1,7,-32,4,4,3,13,-40,25,-2,-40]),(334,![29,19,-16,-6,-33,-4,-4,1,-11,0,24,16,40])]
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
theorem conclusion : AffineWireTree.Solves t15501 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15501

namespace W113Vega13.C00.N15503
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15503
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15503.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4d2a2f8d2dab16a697945ec28915a8,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x13b1ba747e9228d590fa6b0fe93c6a,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x18ac04ea318b03abd3d264ad2c4562,0x1001010111120,[.raw 2 0x1f7755f 17 0x53605340220041a0218020d0a0d013802]⟩,⟨2,0x25798bbd0d66225c87e8367aff7592,0x110101010021,[.raw 2 0x35dddfd 10 0x1380204040136020204]⟩,⟨2,0x206a808e3de4dec3d287e49da6914c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1e81712b8e69de4ee73ee0a4fc31a8,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013102]⟩,⟨2,0x23ad70326ea219da86ccfc9e6a2e2e,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1f31e0f2e462dd0d95606c5cf0586,0x10110201100,[.raw 2 0x3dd7f5f 23 0x1370205380535052c0a23021d041a0212020d140c0f13]⟩,⟨2,0xd75fe4b58af573c86357869fc297c,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,0x318f1b34617536f27e94a4de7dc44,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15503.length) := [(0x114a7cfaf19afc427a8e8697b8e6a90,0,13),(0xc1fe8bb5087a6989a440e8e37d478,0,29),(0x6a470936e862d9b0f2f43079d9ff0a,0,54),(0x96da7068a1a4a225fc508c2f45bc9c,2,53),(0x23ad46adbb601a767793887a931988,2,54),(0x4e71bf7260cb4eb8ec0ad621611de,3,57),(0x5411197069b00218ef215093444b8,12,14),(0x25febc19b305246f0b0534febf6140,13,14),(0x45f49fc6218b8a82ca28995859cf8,13,29),(0x11ac272cc5f4ea7955c2f3a9ec56c,13,40),(0x50ca2e24bd01ddb69725dcff57558,13,43),(0x9dfd75f971fdc139142b0e7e679e4,14,24),(0x8d7d3926ab36c9e9c7ae3ebc137f24,14,34),(0x178a4620f948a5b685f4da6e14dc1e4,14,36),(0x5a3f62f8f243634e23660f343f3370,14,47),(0x832315b0835dc969f1f8f099f21fac,14,54),(0x2b148a46567ca254af4d8676a4429a,14,56),(0x32113136becd2c7a727b105d380ca,15,55),(0x425495d8cb0b82025df4537bffea5c,17,35),(0x48c7ee34f63125ec561685950f8e40,18,35),(0x92311c63f761d8fdff19ec646af850,22,34),(0x5416cd26428eec333cf015f2f549b4,22,36),(0xdc650dad48e35e782004f6dd5e6a2a,22,45),(0x3b270ded538922d440ac3200f6522,22,54),(0x9879e7185626d6776f59704289f0,23,46),(0x49a546e0a0eda84f8942b447db6168,24,34),(0x492661ec76a41c68a9c64def1dace4,24,35),(0x5a8bd61f1952ad1e6394c47578b30,24,40),(0xbd5858e58e0e5331f7fd9e456242fc,24,46),(0x3bf361356df2a4be7301bbf7d00366,24,53),(0x64e3d311b995e8a30bc281eeeda49e,24,55),(0x3557a3d09bcfdadce668dd28fec148,24,57),(0x167f547575b83ff699d05f917de906,25,46),(0x6954b82a1f4c05e3abbe5849794bf8,26,35),(0x73bee26134de6bc4ab1d5f66433a,26,40),(0x4bbd1577d27fb002fb98374af86d7a,26,46),(0x1ebadc5f069cc6e27cc4be1ac7907c,26,53),(0x222c05aea3bf5fb694dd36a9cdc710,28,45),(0x32662b0456c17e087fd20276558e8,29,40),(0x1933b1c86f532b2000bebef7fef44e,29,44),(0x4d321e6fd0ce3e13c620d1735624a6,29,45),(0x50992f6d1456cc70caadaa792de2de,29,49),(0x4ed998164ee3895b1995f85aecf5e6,29,56),(0x7c7649e81be22e9d28313e56426ee0,31,35),(0x538b9105a097be50efd3f41591e4ae,31,46),(0x6486477feda7394ece13a1efe9afb0,32,34),(0x1484f89ce89c24a22e31ee6b3cbde,32,46),(0x79338113e05cc8de375ec2453c1c2a,32,49),(0x5134c93c7e346165c78dd5d64ee9c,32,56),(0xabdb65b27231a88f6c4b625bdd5e64,33,34),(0x54c3b8c0369fe3a8353d07f6c7cb8,33,35),(0x789a061cdfbcb2b134b47000a6ea,33,40),(0xad8c4dc48359a6d6852dce442880e,33,45),(0x37d2748d0ca2c2b3df74d298230848,33,46),(0x24b1137221b787bc87594cc45d9e76,33,47),(0x1d835f60e030fb2c22115933b9966,33,49),(0x53edea1f55ae95f5089768b74899c4,33,56),(0x9875856812bc3241b166dde699ffdc,34,51),(0x59153910d23308291a28fc394ef748,36,55),(0x16f72e4b931f510ae3d191aea051d,38,47),(0x134d53ffa260bee35f411043a159d,40,43),(0x308653a4a171692136ccd4c043a5,40,45),(0x1799278c8d04752bf41de88419636,40,47),(0x253a0e7a9ada2a00a60248d4555e9a,43,45),(0x49b1f8d355ca8afefc5dfc1de06b2d,44,46),(0x65d69d8d4e102074f72c138c966fe0,44,55),(0x1862e00528033d6f179c79892e5b37,45,46),(0x1c2223e6fd64917e266b545ee787be,45,55),(0x269669c7ea263ee755ff420d12f6e6,47,50),(0x53fbc0543684e3ddff82e9b76289ff,47,55),(0x411a3f9aeab7437ebeee9fad2aab45,51,57),(0x5242ecf3ec1c54c7e677c4086f6bff,54,57),(0x5b43faf718c7f79fc98ca27406ca4a,55,55),(0x3908ce1406db3157c63e1a5fe0b5ca,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x401d4e18e4bdfa208acd051845a0,![24,40,-35,-1,18,-1,-5,-24,-15,-16,12,-2,-17]),(0x380833b5b9c514dcc4eec688cc334,![2,1,0,2,-3,-3,-2,4,1,-2,4,1,-1]),(0xac1ca29043b15a448172ea48e18,![2,-5,-27,-40,22,7,-11,10,5,3,28,-18,5]),(0x13234cfb5ef6d3a17ebff203a1480c,![4,1,1,2,-1,0,-2,1,-1,-4,4,0,1]),(0x1397618e271a2cc799bc2c5001b150,![0,1,4,-4,0,-4,1,0,2,-1,0,2,-1]),(0x1089c7ae98576341d84f2b7ec6004,![0,5,-40,-19,6,-5,-4,11,-1,21,8,-15,10]),(0x2e8667cd59b3124b7216bef0cbd4,![14,-6,5,-2,14,-33,19,3,-8,13,-3,40,32])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 142
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t15503 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15503

namespace W113Vega13.C00.N15505
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15505
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15505.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x15d5a82243631fde9344,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x5448419b5668d93db5a,0x111201000011,[.raw 2 0x357dff5 25 0x1380209040f3a0539053605310a2f0618020f020d0a071413]⟩,⟨2,0x125e69342169c6beb86a,0x1000210111100,[.raw 2 0x1ff755f 25 0xf3a0539053605310a2f0618020f020d0a0714130138020904]⟩,⟨2,0xf766b58618120f23f86,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x645cd244d4cd6df2f20,0x1001010111120,[.raw 2 0x1f7755f 17 0x53605340220041a0218020d0a0d013802]⟩,⟨2,0xbcc5dd2aad3e42f5b96,0x110012000111,[.raw 2 0x35f7fd5 23 0x12d020a3905350a330f2e041906180416021204111e13]⟩,⟨2,0x7d690309016cb98cf4,0x1001010101120,[.raw 2 0x1f7775f 38 0x53a0a360535052f022104180216020e0f11053a053905380531052f041d021a020f020d0f13]⟩,⟨2,0x13e0acf529d3b89ab022,0x110101010021,[.raw 2 0x35dddfd 38 0x53a053905380531052f041d021a020f020d0f13053a0a360535052f022104180216020e0f11]⟩,⟨2,0xe6d844ecd58e026dd7e,0x111101210000,[.raw 2 0x355ddff 38 0x1963964354b2c01290428142602ac2302de22142001b41d28180a1504a619013a0136012d06]⟩,⟨2,0xff45531a83ed76f47f0,0x1011010200111,[.raw 2 0x1d77fd5 25 0x53a0539052f1e22021d041804160415040e020d1915013102]⟩,⟨2,0x245ff0fa86d0f8f2d90,0x1011012000011,[.raw 2 0x1d77ff5 21 0x12b02053a05350a310a2d02210220041802111411]⟩,⟨2,0xff11e31101a6bb799d2,0x102111100,[.raw 2 0x3fdf55f 34 0x13a0133012f0603a93803a936042911280427281f2816281202fc0e01fa0d0ca715]⟩,⟨2,0x16cbbc5b11e06d90f0c,0x1000010101120,[.raw 2 0x1ff775f 26 0x13a0136012f06012a01290128012701261421461d141a01af11]⟩,⟨2,0x2192f4d6d0588e314fc,0x1000200111101,[.raw 2 0x1fff55d 31 0x13a0202933802ac3603c22f01290c2807270a1f01be1d3c1b01b41804f115]⟩,⟨2,0x1afc007de4e7011fdb2,0x1000100211101,[.raw 2 0x1fdfd5d 33 0x13a0202ed3703b835192f04290426321e0a1d141c0a1b1e1a1e1601b00d049c19]⟩,⟨2,0x485e4af691a7b7419b4,0x100102111000,[.raw 2 0x37df57f 17 0x131020539052b0220021a0218040e0a0d]⟩,⟨2,0x1d181a54ff700d629f0,0x100101211000,[.raw 2 0x37ddd7f 25 0x13102053a0539052f1e22021d041804160415040e020d1915]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15505.length) := [(0x4b583f62bdbdad28604,13,13),(0x95a1386d5e94b379c10,13,29),(0x1a52e348cfbbca7b36dc,13,34),(0x39a147ea2b2eec150d8,13,40),(0x778b81a756236997004,14,16),(0x215c8529942738d8c,14,42),(0x190b16882cc16d401000,14,47),(0x83539744dbf264487b6,14,53),(0x2328124bf5e86211ff0,14,54),(0xe26a97a614d064ca434,14,55),(0x21c6653e4771ea069314,14,57),(0xb3a4a4cadbf68f43bd2,15,55),(0x2be1821f501accc1b48a,15,58),(0x1f2724252d09000c36f2,16,47),(0x2fe0481276e1f75fa964,18,35),(0xe1ea1770f3196821704,19,35),(0x127443684028e1a51e06,19,46),(0xe72aadd6438dfb6bd38,20,58),(0x18013ad755263c141c6,21,58),(0x3745d73d01e74850b58c,22,34),(0x1c8769b2fe505b7855b8,22,35),(0x1d58647d017a8366ef76,22,45),(0x52215475e27a6e361c4,22,54),(0x26dd35eb2eb30d1c9698,22,57),(0x3de4eaf743cf892bf38,23,35),(0xc242887b4184871d474,24,24),(0x30e37de813784d6cd14,24,38),(0x3c14a53528318f9c928,24,40),(0x1218b89e3268307ed42,24,42),(0x36cfaa8de6e6599dcc8,24,44),(0x4bc8bc66aa470055b42c,24,46),(0x78000cc8b18f95a36348,24,53),(0x3b639340bbb401fe96e,24,55),(0x1a52e348cfbbca7b36dc,24,57),(0x4cc9548d5c5ea22314,26,40),(0x19042fe0933d8a95672,26,46),(0x21442809291d65127266,26,54),(0x2416217d383f3cdacf00,27,47),(0xfee07ee0c95fcf932a0,27,55),(0xae78976c66561da3d90,28,49),(0x1055540a324081ec80f8,28,53),(0xb3a4a4cadbf68f43bd2,28,57),(0x7786b5f292077760df8,29,29),(0x34ddac5752d7ef4b74d8,29,35),(0x13e1afe3cf6230b3962,29,40),(0x31c8ac70ea00d8b6f352,29,53),(0x6079075963842837b53c,29,56),(0x2cde714c053552b0eda2,29,57),(0xd6d449e7d9acfd35a50,30,46),(0xa3e006ad5b53d6bc77e,30,58),(0xe4108673e37f2418e04,31,46),(0xd105a0a269126dadfc2,31,58),(0x36f642f51a1a29830794,32,49),(0x15044cc9320b578c5de8,32,53),(0x41c39de9f1f857358ddc,32,56),(0x3b8bb09fc671e253e530,33,34),(0x2c56a44fb9ed0ac8d7a0,33,46),(0x6605b552c44607a924c,33,58),(0x9448f47ed37852ed82a,35,39),(0x1a4c63bf98c76bb6288,35,40),(0x394d1689104986d6e24,38,46),(0x267cbcf38d0a288e63,38,55),(0x3a71f51e96f36ae6825,39,47),(0xc5f822bd74aa4d3088,40,47),(0x84fdcb47f37c9fca26,40,55),(0x181ee849f9ff2102e94,41,46),(0x1b641ef16ac979a635a,41,58),(0x22a37c10aeecd184b1f,42,47),(0x7eed4f26e6f8e725db,42,58),(0x5dfe95e5047422264e0,44,46),(0x7cfff6b329e16e9c96f4,55,55)]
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
theorem conclusion : AffineWireTree.Solves t15505 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15505

namespace W113Vega13.C00.N15506
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15506
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15506.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x125c168af11ac19d8,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x1072f07b027166054,0x110201000110,[.raw 2 0x35fdfd7 23 0x13402053a053905360531052e0a220818020d32000f13]⟩,⟨2,0x24cb2b9e2c672822,0x110201000111,[.raw 2 0x35fdfd5 23 0x13202053a053905360531052e0a220818020d14000f13]⟩,⟨2,0x8bc2eb0fc7b2a02c,0x110101000021,[.raw 2 0x35ddffd 17 0x13802053605340220041a0218020d0a0d]⟩,⟨2,0x1c8db6e523fc91722,0x110101010021,[.raw 2 0x35dddfd 10 0x1380204040136020204]⟩,⟨2,0xb64ccf68df4267a8,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0xf22b4d5aadb460a2,0x1001120111000,[.raw 2 0x1f5f57f 23 0x53a053905360531052e0a220818020d14000f13012d02]⟩,⟨2,0x1208cef0082b2dbc,0x110021000111,[.raw 2 0x35fdfd5 23 0x12d02053a053905360531052e0a220818020d14000f13]⟩,⟨2,0x854d7c0c21023d98,0x1001010111120,[.raw 2 0x1f7755f 17 0x53605340220041a0218020d0a0d013802]⟩,⟨2,0xbd292582a37ce3a8,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xf55444803eb1785e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x155c6033506423758,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5391422021802160215040e0a040f0f013102]⟩,⟨2,0x194d2d4dc65e066,0x1001102111000,[.raw 2 0x1f5f57f 23 0xa3905350a330f2e041906180416021204111e13012d02]⟩,⟨2,0xaea475375d264264,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,0xcb7b1573db476de,0x10110201100,[.raw 2 0x3dd7f5f 23 0x1370205380535052c0a23021d041a0212020d140c0f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15506.length) := [(0xd15d3ef75ed76b88c,0,13),(0x4862bc79f151283c4,0,28),(0x9598dd4ccdc209b8,0,33),(0x378fed057a46e7ed64,2,34),(0x6a0dc1762ecc847a6,2,56),(0xdc29c8d56bd8e70c,4,53),(0x109da52bc205a226dc,10,57),(0x63aad82cd6cc53988,11,14),(0x6122402b7ca5a5274,11,32),(0x16a9f6f201a06c70,12,14),(0x6803b90c8b815d34,13,13),(0x14a7219f7d7b3e32c,13,14),(0x12dc3b8c7ef4cb228,13,29),(0xcbe78569ad0a4484,13,58),(0xc4133ff3c7a9838c,14,26),(0x128edf44cf61bab08,14,34),(0x932c32c70a92c0d7c,14,36),(0x1010c7c1a19cd7900,14,45),(0xb2b627d456f217ee,14,47),(0x462421e215c295236,14,54),(0x723a92f1183590c94,18,35),(0x84787c68f9fcbc128,22,34),(0x76ee354a45285407c,22,45),(0x5f6a818a71d7089de,22,47),(0x71f627ba9e756e4c,22,57),(0xf6382d6959cf3c5c,23,35),(0x5f1319333050041c,23,46),(0xc5988b2c41b4c2d0,24,24),(0x72b897c1769b1b06c,24,34),(0x30ea07711b3db0900,24,35),(0x301fd8d49ccceb34,24,40),(0x28f641f3dfa852ada,24,46),(0x3abc4052210730fa,24,53),(0x1e5932379a5583d58,24,58),(0x24153c2d41de90f4,25,29),(0x3811fb02f92f3424,26,34),(0x8445326fca74d825c,26,35),(0x59eb9a92ad3a01afe,26,46),(0x9c40b74779a1f72,28,45),(0x18fce146d1327b98,28,46),(0x8a55477c85e4cd434,29,34),(0x1fc2bc2c7167a7c,29,40),(0x5590e0600c88742f0,29,49),(0x953dddae266f0ec0,29,54),(0x457883ea63aca03d4,29,57),(0x1d3251fa1da2866a4,31,35),(0x26d28a4095a4b4d4a,31,46),(0x247afa1cbf255ce78,32,34),(0xbd78c838ed169534,32,44),(0x1e591ee59c570fa86,32,47),(0x1376b6798f18df712,32,49),(0x72b897c1769b1b06c,33,34),(0x139f2e617fa0111ea,33,45),(0x3056acb577deeb2b4,33,46),(0x13347b2e90fb2292,35,40),(0x14eb12d7027217b84a,35,54),(0x1469cd63acbae8524,35,56),(0x1cc43ae8b00b1958,40,46),(0x29370418db8a3867,40,58),(0x234aae3e0fb682f9,41,46),(0x5dc96ccfab13f2324,44,46),(0xcf3ea7575c9ac7c5,44,55),(0x2f72ce387c9c5c0f0,46,49),(0x128423cc9da4ee68d,46,55),(0x623eca681cb2bbcfe,47,50),(0x5e7cc251bd3b8dd19,47,52),(0x11d1e38d348cbf7b5,47,55),(0x8fc7a7b1f972b4542,49,55),(0x621916296a77b6c0,55,55),(0xedafbefff8c80a46,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1cc7ee2a8fa53cf00,![0,0,0,1,-1,-1,-2,2,0,1,1,-2,4]),(0xd249b2558e141df8,![1,3,3,4,-1,-1,0,-3,-1,-2,-2,0,1]),(0xb80f274a191ca76c,![4,-1,0,3,-3,3,-4,3,0,-3,4,-4,1])]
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
theorem conclusion : AffineWireTree.Solves t15506 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15506

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve15506 : AffineWireTree.Solves t15506 goal := N15506.conclusion
theorem solve15505 : AffineWireTree.Solves t15505 goal := N15505.conclusion
theorem solve15504 : AffineWireTree.Solves t15504 goal := AffineWireTree.combine t15504 l15504 goal solve15505 solve15506
theorem solve15503 : AffineWireTree.Solves t15503 goal := N15503.conclusion
theorem solve15502 : AffineWireTree.Solves t15502 goal := AffineWireTree.combine t15502 l15502 goal solve15503 solve15504
theorem solve15501 : AffineWireTree.Solves t15501 goal := N15501.conclusion
theorem solve15500 : AffineWireTree.Solves t15500 goal := AffineWireTree.combine t15500 l15500 goal solve15501 solve15502
theorem solve15499 : AffineWireTree.Solves t15499 goal := N15499.conclusion
theorem solve15498 : AffineWireTree.Solves t15498 goal := N15498.conclusion
theorem solve15497 : AffineWireTree.Solves t15497 goal := AffineWireTree.combine t15497 l15497 goal solve15498 solve15499
theorem solve15496 : AffineWireTree.Solves t15496 goal := N15496.conclusion
theorem solve15495 : AffineWireTree.Solves t15495 goal := N15495.conclusion
theorem solve15494 : AffineWireTree.Solves t15494 goal := AffineWireTree.combine t15494 l15494 goal solve15495 solve15496
theorem solve15493 : AffineWireTree.Solves t15493 goal := N15493.conclusion
theorem solve15492 : AffineWireTree.Solves t15492 goal := AffineWireTree.combine t15492 l15492 goal solve15493 solve15494
theorem solve15491 : AffineWireTree.Solves t15491 goal := AffineWireTree.combine t15491 l15491 goal solve15492 solve15497
theorem solve15490 : AffineWireTree.Solves t15490 goal := AffineWireTree.combine t15490 l15490 goal solve15491 solve15500
theorem solve15489 : AffineWireTree.Solves t15489 goal := N15489.conclusion
theorem solve15488 : AffineWireTree.Solves t15488 goal := N15488.conclusion
theorem solve15487 : AffineWireTree.Solves t15487 goal := AffineWireTree.combine t15487 l15487 goal solve15488 solve15489
theorem solve15486 : AffineWireTree.Solves t15486 goal := N15486.conclusion
theorem solve15485 : AffineWireTree.Solves t15485 goal := N15485.conclusion
theorem solve15484 : AffineWireTree.Solves t15484 goal := AffineWireTree.combine t15484 l15484 goal solve15485 solve15486
theorem solve15483 : AffineWireTree.Solves t15483 goal := AffineWireTree.combine t15483 l15483 goal solve15484 solve15487
theorem solve15482 : AffineWireTree.Solves t15482 goal := N15482.conclusion
theorem solve15481 : AffineWireTree.Solves t15481 goal := N15481.conclusion
theorem solve15480 : AffineWireTree.Solves t15480 goal := AffineWireTree.combine t15480 l15480 goal solve15481 solve15482
theorem solve15479 : AffineWireTree.Solves t15479 goal := N15479.conclusion
theorem solve15478 : AffineWireTree.Solves t15478 goal := AffineWireTree.combine t15478 l15478 goal solve15479 solve15480
theorem solve15477 : AffineWireTree.Solves t15477 goal := N15477.conclusion
theorem solve15476 : AffineWireTree.Solves t15476 goal := N15476.conclusion
theorem solve15475 : AffineWireTree.Solves t15475 goal := AffineWireTree.combine t15475 l15475 goal solve15476 solve15477
theorem solve15474 : AffineWireTree.Solves t15474 goal := AffineWireTree.combine t15474 l15474 goal solve15475 solve15478
theorem solve15473 : AffineWireTree.Solves t15473 goal := N15473.conclusion
theorem solve15472 : AffineWireTree.Solves t15472 goal := N15472.conclusion
theorem solve15471 : AffineWireTree.Solves t15471 goal := AffineWireTree.combine t15471 l15471 goal solve15472 solve15473
theorem solve15470 : AffineWireTree.Solves t15470 goal := N15470.conclusion
theorem solve15469 : AffineWireTree.Solves t15469 goal := AffineWireTree.combine t15469 l15469 goal solve15470 solve15471
theorem solve15468 : AffineWireTree.Solves t15468 goal := N15468.conclusion
theorem solve15467 : AffineWireTree.Solves t15467 goal := AffineWireTree.combine t15467 l15467 goal solve15468 solve15469
theorem solve15466 : AffineWireTree.Solves t15466 goal := N15466.conclusion
theorem solve15465 : AffineWireTree.Solves t15465 goal := N15465.conclusion
theorem solve15464 : AffineWireTree.Solves t15464 goal := AffineWireTree.combine t15464 l15464 goal solve15465 solve15466
theorem solve15463 : AffineWireTree.Solves t15463 goal := AffineWireTree.combine t15463 l15463 goal solve15464 solve15467
theorem solve15462 : AffineWireTree.Solves t15462 goal := N15462.conclusion
theorem solve15461 : AffineWireTree.Solves t15461 goal := N15461.conclusion
theorem solve15460 : AffineWireTree.Solves t15460 goal := AffineWireTree.combine t15460 l15460 goal solve15461 solve15462
theorem solve15459 : AffineWireTree.Solves t15459 goal := N15459.conclusion
theorem solve15458 : AffineWireTree.Solves t15458 goal := N15458.conclusion
theorem solve15457 : AffineWireTree.Solves t15457 goal := AffineWireTree.combine t15457 l15457 goal solve15458 solve15459
theorem solve15456 : AffineWireTree.Solves t15456 goal := AffineWireTree.combine t15456 l15456 goal solve15457 solve15460
theorem solve15455 : AffineWireTree.Solves t15455 goal := AffineWireTree.combine t15455 l15455 goal solve15456 solve15463
theorem solve15454 : AffineWireTree.Solves t15454 goal := AffineWireTree.combine t15454 l15454 goal solve15455 solve15474
theorem solve15453 : AffineWireTree.Solves t15453 goal := AffineWireTree.combine t15453 l15453 goal solve15454 solve15483
theorem solve15452 : AffineWireTree.Solves t15452 goal := N15452.conclusion
theorem solve15451 : AffineWireTree.Solves t15451 goal := N15451.conclusion
theorem solve15450 : AffineWireTree.Solves t15450 goal := N15450.conclusion
theorem solve15449 : AffineWireTree.Solves t15449 goal := AffineWireTree.combine t15449 l15449 goal solve15450 solve15451
theorem solve15448 : AffineWireTree.Solves t15448 goal := N15448.conclusion
theorem solve15447 : AffineWireTree.Solves t15447 goal := N15447.conclusion
theorem solve15446 : AffineWireTree.Solves t15446 goal := AffineWireTree.combine t15446 l15446 goal solve15447 solve15448
theorem solve15445 : AffineWireTree.Solves t15445 goal := N15445.conclusion
theorem solve15444 : AffineWireTree.Solves t15444 goal := AffineWireTree.combine t15444 l15444 goal solve15445 solve15446
theorem solve15443 : AffineWireTree.Solves t15443 goal := N15443.conclusion
theorem solve15442 : AffineWireTree.Solves t15442 goal := AffineWireTree.combine t15442 l15442 goal solve15443 solve15444
theorem solve15441 : AffineWireTree.Solves t15441 goal := AffineWireTree.combine t15441 l15441 goal solve15442 solve15449
theorem solve15440 : AffineWireTree.Solves t15440 goal := AffineWireTree.combine t15440 l15440 goal solve15441 solve15452
theorem solve15439 : AffineWireTree.Solves t15439 goal := AffineWireTree.combine t15439 l15439 goal solve15440 solve15453
theorem solve15438 : AffineWireTree.Solves t15438 goal := AffineWireTree.combine t15438 l15438 goal solve15439 solve15490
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
    have v15438 : Valid t15438 x := by
      refine push_valid 38 t15310 ⟨negLinear l15310, true⟩ x v15310 ?_
      change 0 < evalLinear (negLinear l15310) x
      rw [evalLinear_neg, e15310]
      exact neg_pos.mpr (hneg 5533 (by decide))
    exact solve15438 x (fun j => hw.nonneg _) (weights_mass w hw) v15438
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
