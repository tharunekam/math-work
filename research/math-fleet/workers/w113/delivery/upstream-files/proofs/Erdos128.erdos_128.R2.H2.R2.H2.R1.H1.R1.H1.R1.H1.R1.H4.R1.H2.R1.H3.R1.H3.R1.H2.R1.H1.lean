import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
def t5985 := AffineClosure.negative t3089 l3089
def l5985 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t5986 := AffineClosure.positive t5985 l5985
def l5986 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t6680 := AffineClosure.negative t5986 l5986
def l6680 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t6681 := AffineClosure.positive t6680 l6680
def l6681 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t6682 := AffineClosure.positive t6681 l6681
def l6682 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6686 := AffineClosure.negative t6682 l6682
def l6686 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t6687 := AffineClosure.positive t6686 l6686
def l6687 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,-1,-1,-1,1]
def t6688 := AffineClosure.positive t6687 l6687
def l6688 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t6689 := AffineClosure.positive t6688 l6688
def l6689 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t6690 := AffineClosure.positive t6689 l6689
def l6690 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t6691 := AffineClosure.positive t6690 l6690
def l6691 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t6692 := AffineClosure.positive t6691 l6691
def t6693 := AffineClosure.negative t6691 l6691
def t6694 := AffineClosure.negative t6690 l6690
def l6694 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t6695 := AffineClosure.positive t6694 l6694
def t6696 := AffineClosure.negative t6694 l6694
def l6696 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,1,1,1,-1]
def t6697 := AffineClosure.positive t6696 l6696
def t6698 := AffineClosure.negative t6696 l6696
def t6699 := AffineClosure.negative t6689 l6689
def l6699 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t6700 := AffineClosure.positive t6699 l6699
def t6701 := AffineClosure.negative t6699 l6699
def l6701 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t6702 := AffineClosure.positive t6701 l6701
def t6703 := AffineClosure.negative t6701 l6701
def t6704 := AffineClosure.negative t6688 l6688
def l6704 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t6705 := AffineClosure.positive t6704 l6704
def l6705 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t6706 := AffineClosure.positive t6705 l6705
def t6707 := AffineClosure.negative t6705 l6705
def t6708 := AffineClosure.negative t6704 l6704
def l6708 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t6709 := AffineClosure.positive t6708 l6708
def l6709 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t6710 := AffineClosure.positive t6709 l6709
def t6711 := AffineClosure.negative t6709 l6709
def t6712 := AffineClosure.negative t6708 l6708
def l6712 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t6713 := AffineClosure.positive t6712 l6712
def l6713 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t6714 := AffineClosure.positive t6713 l6713
def t6715 := AffineClosure.negative t6713 l6713
def t6716 := AffineClosure.negative t6712 l6712
def t6717 := AffineClosure.negative t6687 l6687
def l6717 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t6718 := AffineClosure.positive t6717 l6717
def l6718 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t6719 := AffineClosure.positive t6718 l6718
def l6719 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t6720 := AffineClosure.positive t6719 l6719
def l6720 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t6721 := AffineClosure.positive t6720 l6720
def l6721 : Linear 13 := ![1,-1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t6722 := AffineClosure.positive t6721 l6721
def l6722 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,-1]
def t6723 := AffineClosure.positive t6722 l6722
def t6724 := AffineClosure.negative t6722 l6722
def t6725 := AffineClosure.negative t6721 l6721
def t6726 := AffineClosure.negative t6720 l6720
def l6726 : Linear 13 := ![-1,-1,1,1,1,-1,-1,-1,1,-1,1,1,1]
def t6727 := AffineClosure.positive t6726 l6726
def l6727 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t6728 := AffineClosure.positive t6727 l6727
def t6729 := AffineClosure.negative t6727 l6727
def l6729 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t6730 := AffineClosure.positive t6729 l6729
def t6731 := AffineClosure.negative t6729 l6729
def t6732 := AffineClosure.negative t6726 l6726
def t6733 := AffineClosure.negative t6719 l6719
def l6733 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t6734 := AffineClosure.positive t6733 l6733
def t6735 := AffineClosure.negative t6733 l6733
def t6736 := AffineClosure.negative t6718 l6718
def t6737 := AffineClosure.negative t6717 l6717
def l6737 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t6738 := AffineClosure.positive t6737 l6737
def l6738 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t6739 := AffineClosure.positive t6738 l6738
def l6739 : Linear 13 := ![1,-1,1,-1,1,-1,1,-1,1,-1,-1,1,1]
def t6740 := AffineClosure.positive t6739 l6739
def l6740 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t6741 := AffineClosure.positive t6740 l6740
def t6742 := AffineClosure.negative t6740 l6740
def t6743 := AffineClosure.negative t6739 l6739
def l6743 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t6744 := AffineClosure.positive t6743 l6743
def l6744 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t6745 := AffineClosure.positive t6744 l6744
def t6746 := AffineClosure.negative t6744 l6744
def t6747 := AffineClosure.negative t6743 l6743
def l6747 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,-1,1,1]
def t6748 := AffineClosure.positive t6747 l6747
def t6749 := AffineClosure.negative t6747 l6747
def t6750 := AffineClosure.negative t6738 l6738
def l6750 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t6751 := AffineClosure.positive t6750 l6750
def l6751 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t6752 := AffineClosure.positive t6751 l6751
def t6753 := AffineClosure.negative t6751 l6751
def t6754 := AffineClosure.negative t6750 l6750
def l6754 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t6755 := AffineClosure.positive t6754 l6754
def l6755 : Linear 13 := ![-1,1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6756 := AffineClosure.positive t6755 l6755
def t6757 := AffineClosure.negative t6755 l6755
def l6757 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t6758 := AffineClosure.positive t6757 l6757
def t6759 := AffineClosure.negative t6757 l6757
def l6759 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t6760 := AffineClosure.positive t6759 l6759
def t6761 := AffineClosure.negative t6759 l6759
def t6762 := AffineClosure.negative t6754 l6754
def l6762 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t6763 := AffineClosure.positive t6762 l6762
def t6764 := AffineClosure.negative t6762 l6762
def t6765 := AffineClosure.negative t6737 l6737
def l6765 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t6766 := AffineClosure.positive t6765 l6765
def l6766 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6767 := AffineClosure.positive t6766 l6766
def l6767 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6768 := AffineClosure.positive t6767 l6767
def l6768 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t6769 := AffineClosure.positive t6768 l6768
def t6770 := AffineClosure.negative t6768 l6768
def t6771 := AffineClosure.negative t6767 l6767
def t6772 := AffineClosure.negative t6766 l6766
def t6773 := AffineClosure.negative t6765 l6765
def l6773 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t6774 := AffineClosure.positive t6773 l6773
def l6774 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,1]
def t6775 := AffineClosure.positive t6774 l6774
def l6775 : Linear 13 := ![1,1,1,-1,1,-1,1,-1,-1,-1,1,1,1]
def t6776 := AffineClosure.positive t6775 l6775
def l6776 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t6777 := AffineClosure.positive t6776 l6776
def t6778 := AffineClosure.negative t6776 l6776
def t6779 := AffineClosure.negative t6775 l6775
def t6780 := AffineClosure.negative t6774 l6774
def l6780 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t6781 := AffineClosure.positive t6780 l6780
def t6782 := AffineClosure.negative t6780 l6780
def t6783 := AffineClosure.negative t6773 l6773
end W113Vega13.C00

namespace W113Vega13.C00.N6692
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6692
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6692.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xd6eaa22efbb4d5150809c,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13802012b020604]⟩,⟨2,0x151dec41ca3e14c52847c,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x2342a05b6b8e93ef687b6,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020604]⟩,⟨2,0x325b0ed3d69899b36b252,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013302]⟩,⟨2,0x4cb368d939352012acca,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1a909514a6e1154474ba4,0x10120101100,[.raw 2 0x3ddf75f 23 0x12f020a370535052d052c021902180211020e020d0f13]⟩,⟨2,0x66da726cad468d1859a6,0x1011011000211,[.raw 2 0x1d75ff5 8 0x138020604012b02]⟩,⟨2,0x46bdc2bfaac0d322ff52c,0x1211011000011,[.raw 2 0x1d75ff5 27 0x196357d317d2c012a032901280a1d0a193212280e02f715012b02]⟩,⟨2,0x8d445a8de165dae5e39e2,0x1001010101102,[.raw 2 0x1f7775f 21 0x136020537053505340531052d0a240420061d0f11]⟩,⟨2,0x30cbf6a42d6661968ade0,0x1001020110001,[.raw 2 0x1f7f5fd 14 0x12d0201370135012f020902060a]⟩,⟨2,0x2771303988d41b426ac90,0x1101021010011,[.raw 2 0x177ddf5 23 0xa370535052d052c021902180211020e020d0f13012f02]⟩,⟨2,0x120a9cea8c7a508a5af3e,0x1121001010011,[.raw 2 0x177ddf5 8 0x133020c04012f02]⟩,⟨2,0x83420c3edc066a3d8d9ec,0x110121001110,[.raw 2 0x35ddf57 14 0x1370135012f020902060a012d02]⟩,⟨2,0x207d61b878b33da6d6eb2,0x1101001210011,[.raw 2 0x177ddf5 25 0x5370a3505340f331423041902160613041204112315012f02]⟩,⟨2,0x1108b5bc0231fd5b191b4,0x121001010011,[.raw 2 0x377ddf5 8 0x13302012f020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6692.length) := [(0xd93718610e61029c95c2,3,40),(0x5e2cfd737644951e341f6,6,39),(0xe282878f2feeddb47c4f2,14,53),(0x977b630434831513e9854,14,55),(0xda599a175bcee1f6b99e,15,54),(0x27e47f17db62f2c4dde58,17,17),(0x4dd4e6edad2c0042defa,17,39),(0xd1a80f87caddbba651524,17,52),(0x15deea386e5a8d94be3d16,17,55),(0x2b113aeda58788c0102cc,18,24),(0x113fd75f7a39946882e05a,18,46),(0x18cd49f35d4f6f7e50b6e,18,53),(0x2efaf9dca522c896fa696,20,47),(0x551877a02a8f437efe456,20,52),(0x106646b4de1a172d0b30de,20,54),(0x58c59b3703ccb14d4f9f6,21,43),(0xde4ea366ad28825db7a1a,21,47),(0xc99bcfe14bff26fa6149e,22,46),(0x460f354a4959d7cd5bec4,22,47),(0x2159328abf413edbb0fb2e,22,54),(0x1b057d9cf681de1841c630,22,55),(0x5d7cfed78d541ee7467ba,23,56),(0x100640ab020825bd989b0,24,24),(0x518ab298dc5ed9a4bf46a,24,49),(0x37284e96a8a971f77d58c,25,25),(0x101188d6d03b8a4f6ee2c,25,32),(0x94f96f1ae447fe80230b4,25,35),(0x1cc8daa7c8788e37bcef8a,25,51),(0x1321c33e25972349f8e698,26,45),(0x5e66206736a394ca0a76e,26,49),(0x192585aa1b9cd8b69ec22,26,52),(0x1de4421f4c75c165aabcc4,26,53),(0x4a7cde833b848cf6fa746,26,54),(0xc03b6c165539118b54048,27,29),(0x1a35369ebd6937d620e046,27,49),(0x9c8ffd9abad4e58bfe11c,28,47),(0x1144dcf421ad4c55fddb66,28,49),(0xd606d0a39effcbc53c2b8,28,53),(0x3ceea9d71fd9d0e207fcc,29,29),(0xa46eff982ab7fb6a123a,29,39),(0x5747d9988c010b1a788ac,29,49),(0xbdf40d13cd126dc478b9c,30,53),(0xcf18503525ad73a85806e,31,53),(0x304a4d2d98633d7c9e728,32,32),(0x26f0ff6f5bd74993c5314,32,35),(0xfb9b3ada0314ccc3f399a,32,43),(0x1488ca5f34cacf9840c706,32,47),(0x46fdb64498248b232b25a,32,53),(0x14efb1f7110878ed58fdfe,32,55),(0x7e649135970832d7d1062,33,45),(0xe5a355f480c249644961e,33,52),(0x14e19a86f4e6473bd365ba,33,53),(0x123e697d85fbf5decf33c4,33,55),(0x2cc5acac5989bca35b87c,35,38),(0x1d5543936ce19d32b1a,38,55),(0x1aa6b9c448967a2fc08b,39,39),(0x1abc9d0c9b2392525257a,39,43),(0xfadf08df5353ed7a36de,39,46),(0x375a9aee5f5911c215241,39,52),(0x237c7db1c25b39a843ca,40,46),(0xc42dd1182a34ebcfde71,40,47),(0x2f8fa0de607b04ab1107,40,48),(0x3f286a96d6a7d0e9216,40,49),(0xa840fc762ee7ee2a286f,40,53),(0x2d0f2e7cd97ad3d70f389,40,55),(0x73d7c7b7c9f42056cf67,40,56),(0x510f63848c1bc945dffd,41,47),(0xc3e3bcfd355bf0ec032c,41,54),(0xea98828474752576c5d4,42,55),(0x16330d1db623a3c8929b4,42,56),(0x46a9bee6130f2324188b3,43,49),(0x2cb8b719ab0d421edb401,44,49),(0x770b4cb31c675b261b085,44,51),(0x41223d3f96a301b84302,45,49),(0x32d702f399e04f9064359d,45,56),(0x12c12c23ed5880622148cc,47,47),(0x1c368126e5caf4559638a,48,53)]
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
theorem conclusion : AffineWireTree.Solves t6692 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6692

namespace W113Vega13.C00.N6693
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6693
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6693.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1da02b853a07978f97930a8,0x1011010200111,[.raw 2 0x1d77fd5 28 0x37353734372d032a1620341d081a16184a161e15080f028417013802]⟩,⟨2,0x31be9e6da92e92abb1f079e,0x1001010101102,[.raw 2 0x1f7775f 21 0x136020537053505340531052d0a240420061d0f11]⟩,⟨2,0x630bfa934b91bdd1696e00,0x210010000111,[.raw 2 0x3df7fd5 21 0x130020a3805350531052d021d0214021204110f11]⟩,⟨2,0x91b93a68b9654bb8d6ef5a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1493b056b96614aeb1393e4,0x1211011000011,[.raw 2 0x1d75ff5 27 0x196357d317d2c012a032901280a1d0a193212280e02f715012b02]⟩,⟨2,0x41a722cc6f7276272770fc,0x110020000111,[.raw 2 0x35fffd5 28 0x1300264383231322e0127042632240a1d14191e181e17141401e117]⟩,⟨2,0x255aee2ae51341c79da5c2,0x1200101111000,[.raw 2 0x1fdd57f 10 0x138020c040130020904]⟩,⟨2,0xd7b3218215e87234d614aa,0x1000110121100,[.raw 2 0x1fd775f 21 0x537053505340531052d0a24042006180f11013302]⟩,⟨2,0x9036e941e10db9873b0a16,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013302]⟩,⟨2,0xc96dbfc72d6990fe5806d0,0x1001020110001,[.raw 2 0x1f7f5fd 14 0x12d0201370135012f020902060a]⟩,⟨2,0x171402851fa3c82f2b8a546,0x121001010011,[.raw 2 0x377ddf5 8 0x13302012f020c04]⟩,⟨2,0x344da4a5dd3c51cbb393f6,0x111001020011,[.raw 2 0x357dff5 21 0x133020537053505340531052d0a24042006180f11]⟩,⟨2,0x11a769d5bd64be094970014,0x110121001110,[.raw 2 0x35ddf57 14 0x1370135012f020902060a012d02]⟩,⟨2,0x376e28e42847ab9d25f2e,0x1000120111100,[.raw 2 0x1fdf55f 21 0x537053505340531052d0a24042006180f11012c02]⟩,⟨2,0x8138fd166c9062eef16b0e,0x110101211000,[.raw 2 0x35ddd7f 8 0x138020a04013202]⟩,⟨2,0x1583faf37ec6a4c909564c,0x1101001210011,[.raw 2 0x177ddf5 25 0x5370a3505340f331423041902160613041204112315012f02]⟩,⟨2,0x9647f3e32229107e2bb44,0x1101021010011,[.raw 2 0x177ddf5 23 0xa370535052d052c021902180211020e020d0f13012f02]⟩,⟨2,0x6599bfac1e47e15877f514,0x110101010012,[.raw 2 0x35dddf7 21 0x537053505340531052d0a240420061d0f11013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6693.length) := [(0x30012ee9d6842a265b733c,2,39),(0x1f4207dbdee60c1797d68a2,13,53),(0x24cc49b942587a572b11ef0,14,49),(0x4bab3e54987eb20c422c3c,14,52),(0x46cc9ade60bf9af01224d2,14,55),(0x477737b7664082161a8a0be,14,56),(0x1430b944dcd0323e63b1472,15,53),(0x4c4404383190f641b0295d2,15,54),(0x3daba65512d40d956c7b5ea,16,54),(0x170dbc0ba66c29a40cb8834,17,17),(0x595d6cc5a82c30178f48,17,24),(0x56beadadc2edf60862efd3a,17,52),(0x7883baaa0f0989e39f88de8,17,56),(0x784012476d8902fd6c6ad4,19,46),(0xacb5ef98eaaf476bd8e2c,20,39),(0x3f3a46d96c70abb28b9eaa6,20,52),(0x4d0feaaaf6ce6373274880e,20,54),(0x5ccc1e04d014f73e19292,21,39),(0x53819b060392add8a207a,21,49),(0xee27a8f1c19ac0676e5c,21,55),(0x1b701b48dcc1496c684cd28,22,46),(0x16d31136f1e12fc7b76b98c,22,52),(0x14a1301dfc90946051dc970,22,56),(0x2452064cc1459964c9304fc,23,29),(0x2938c254510ca7567742a2c,24,25),(0x10589fcdf01876f5763a680,24,32),(0x1c6140398e2f3a1a87c4a,24,39),(0xf8c7d47eecf0d87452bfae,24,56),(0x4cabe77a7e55dc7e81f5dba,25,51),(0x2fc4595d07985328b21516c,25,54),(0x182a9254b3284999da21508,26,35),(0xd6d5103fb7b9e0a2342ce,26,45),(0x5648565a192c1013b4157c2,26,49),(0x2ce048e9ab147743c9d835a,26,53),(0x40e2724b74cbbe8bed26f94,26,54),(0x365a81ca73ef197c065f2e,26,56),(0x56402b82a1c7c9aef919f8,27,29),(0xfa6edd67086bf018838ac6,27,49),(0x56d810f136b2de6c67254a,28,46),(0x4999e73e06622ef1cf30064,29,29),(0x3e22cfe84e2230536c8178,29,39),(0xf588f44fa86dd56b2b964c,29,46),(0x1053cffcf23ea48ae692618,30,47),(0x822ecb1f9ae2ed1b171ff2,30,53),(0xe33e4e216d62ae48f014f2,31,47),(0xc3fcff4030818a0f2e91c,32,39),(0x59ee0f320712738ca646caa,32,47),(0xb9d8a298d1730660cd4302,32,53),(0x1937708f84dfd817c59f21c,32,56),(0x74495e2ea04cd096ccc1f78,33,36),(0x1ad0f5a5aaefcb78b27988,33,40),(0x14b5ebedb5059241ee801d0,33,49),(0x1e40182d707dac3cb86a9b8,33,52),(0xa391021f7e4d838666455fa,33,53),(0x3b18c701f146191c19fd35c,33,54),(0x333f1ab450cf89724cc045,38,49),(0x27cbb934696ccd2a24a235,38,52),(0x236fbd5deb7d7a2a962862,38,53),(0x29fb086e0ecca688b1bcb4,38,55),(0x2657ed14046db910b59d9c,38,56),(0x49c1613065e67f2af631e,39,39),(0x1daef6a29e3fb9d54eeb3e,39,47),(0x3aa99e6b23d1ad550290cd,39,52),(0x44d357ba7e210c030ef23f,40,47),(0x694ee12596fc4dd7445260,40,49),(0x8b85cab840d143120716,40,53),(0x3ae898ebbaa23763c5c47b,40,55),(0x805e3ea45170919df54ddc,41,53),(0x5f2217d780c315f933842a,42,46),(0x5f051f8d0e0852bd55f857,42,47),(0x675e0e248e3748d46c75c0,42,49),(0x33f9ca7dc14608035fb5b2,42,52),(0x561cf79bde65e3ca8af879,42,53),(0x691c1289e9b4651a4a74a39,45,45)]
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
theorem conclusion : AffineWireTree.Solves t6693 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6693

namespace W113Vega13.C00.N6695
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6695
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6695.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2344cc4f0a93372568c4,0x1211011000011,[.raw 2 0x1d75ff5 27 0x196357d317d2c012a032901280a1d0a193212280e02f715012b02]⟩,⟨2,0x161089d57a2ad60f84c,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1d060efd5c1e7c836b4,0x1001020110001,[.raw 2 0x1f7f5fd 31 0x12d0201963801962e092701260196240a2132205a1f0a1e1e1d1e18039017]⟩,⟨2,0x108221bdea1ed9268258,0x1021010101100,[.raw 2 0x1f7775f 12 0x1370131012b060133022404]⟩,⟨2,0x19f7ab49c43743311ec,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x12018a0149d7d05bd9e4,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013302]⟩,⟨2,0x53f72e071f34e4d71a0,0x1000110121100,[.raw 2 0x1fd775f 23 0x53505340a31052e052d0a2b1424042006181413013302]⟩,⟨2,0xd559cd14d36c60c86fc,0x1001010101102,[.raw 2 0x1f7775f 8 0x136020133022404]⟩,⟨2,0x58c2eeb8d77db516468,0x1001010121100,[.raw 2 0x1f7775f 14 0x1370131012e022b080133022404]⟩,⟨2,0xbc8e72396bd7d0ef848,0x110101021011,[.raw 2 0x35ddf75 16 0x1330131012b0224080137012e012b06]⟩,⟨2,0xf4dd02e2353a05bffdc,0x110121001110,[.raw 2 0x35ddf57 31 0x1963801962e092701260196240a2132205a1f0a1e1e1d1e18039017012d02]⟩,⟨2,0x85d6586fcc308bd017c,0x110020001110,[.raw 2 0x35fff57 30 0x1380201e12e01e12d0e2a012901c8240a215a20281d3218018c1704bf15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6695.length) := [(0x73fa2288f379649a99e0,6,22),(0xad0a45b645be631b7ea0,6,29),(0x10ec1f638abb5c293480,6,33),(0x5f5618cd41aae3a583c,6,39),(0x3b0b37ebe6cc60dfe1c,13,49),(0x1d801670bc5ddfba007c,13,56),(0x6ca1498beb26c2f8798,14,56),(0x2a63800bd2dae943c49c,15,56),(0x18f95bb17dcdf2219a3c,16,54),(0x4c2d58fafd60036ae68,17,18),(0x3a2af16b2ae4aa45148,17,25),(0x1a2638c9dd1091b919c,17,39),(0xb594014a12f694e0b5e,17,52),(0x295fb1385403a4a2dcbc,17,54),(0x10950fb3b8091e4d7748,18,24),(0x9b5badca38f6d3cb418,18,33),(0xbf1617cdf3ea53de142,18,55),(0x3112f1ce44002a651d6,19,55),(0x7bd694177e13eac2acc,20,44),(0x117ac3ff8900c2ef04de,21,52),(0x16d418992bee39fd4b1c,21,56),(0x40f7a3386155d1618acc,22,36),(0x1341ba4e2a44bc68068,22,40),(0x12c3d24249cea5a41e94,22,45),(0x6a469a6a82d5f8553ef6,22,52),(0x4fb839c296e7663026c,22,53),(0x1c2e3352bf293768b1a0,22,54),(0x4aa8453901ee5a9ed17e,22,56),(0xa56fcc534cc1c446f0c,23,52),(0x683e80ae5e4c021af270,23,55),(0x39f76dcbbcbf93b1dda0,24,45),(0x23714092bdcacbbee0a4,24,49),(0x524a56ccba3ae356fac,24,53),(0x354bdec4c983f281c0ae,24,55),(0x8e81d4e352db68599c,25,46),(0x68bbff58198dab9d138,25,49),(0xece9ff783c702a409cc,25,52),(0xa48f504110e42455e04,25,54),(0x1ad5d00738c62766a060,26,49),(0xc6b1234ace4e7fb1efe,26,52),(0x1c800afc1d3b0adc0d10,27,49),(0x4752756fe8ac2d757c,29,39),(0x3a37e33590ed1bab30,29,40),(0x4f8a443c180a1685e854,29,44),(0xd59f6ae63d74ed79f48,29,46),(0x2d4f9092d8154380406e,29,47),(0x4cc1e3a294f4d886622,29,53),(0x313767e746ccd141492e,29,55),(0xfb2cf8acb63736f56d0,32,32),(0xac6241a56b131cf678,32,33),(0x38441119f8d57959cc40,32,43),(0x3ab952cfc8e16713cea0,32,47),(0x10ec3dee0d4acee73494,32,54),(0x75b6f82918a2cf7c0ff0,33,36),(0x18eb759c4ba09b4220,33,40),(0x1979e17a65546bf83eb4,33,56),(0x2606da3b9a76e184b6e4,35,54),(0x5eb481199bf29b0f2e4,38,49),(0xdd262cce944f2d29bca,38,52),(0xd635215543c430271e,38,56),(0x352e436b9330a5e79c,39,39),(0x12282315cd92e7c3d6,39,47),(0x1067d4d9fb3d2b37278,39,52),(0x23e2b3caa4a2eb1c315,39,55),(0x5702964da4c87b337b8,40,43),(0xb1edc55f42b3aedc0f0,40,49),(0x419220f2fe2cf4e8e7,40,52),(0x216341a0b9c2c85375e,40,56),(0xd6742d0c1f0fa5fea8,41,49),(0x1fe10ecd13e82f7cd0,42,49),(0x2fc3911729e5cee09d08,44,55),(0x35edcee81393fa475140,45,49),(0x4934909d500dc12e788e,46,51),(0x7c4b2be5dc32264bdb2,47,47),(0x5f2d7634fd6d8d0b1a,48,49),(0x2577cc16c00cfc7adb0b,52,52),(0x196b0f8b86499cf86e58,52,54),(0x26467b74eee65d4202d6,53,53),(0x3581f247b47cebf60cee,53,54),(0x261f30559c939d0cc243,55,56)]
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
theorem conclusion : AffineWireTree.Solves t6695 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6695

namespace W113Vega13.C00.N6697
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6697
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6697.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1b64c3d46a31c12a,0x1001010121100,[.raw 2 0x1f7775f 14 0x1370131012e022b080133022404]⟩,⟨2,0x11c5781992a4444c,0x1021010101100,[.raw 2 0x1f7775f 12 0x1370131012b060133022404]⟩,⟨2,0x14b1abd844ee486,0x10120101100,[.raw 2 0x3ddf75f 21 0x12f02053519303c2e052c1e2b01270c120a0d3c11]⟩,⟨2,0x23bd0a21721a313a,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020133020c04]⟩,⟨2,0x75d84949e6ef7c34,0x1001010101102,[.raw 2 0x1f7775f 8 0x136020133022404]⟩,⟨2,0xe21b4e338474efa,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x330523b72d28cb72,0x110121001110,[.raw 2 0x35ddf57 23 0x13901350131012f012e012c022b022402060213012d02]⟩,⟨2,0x4d492bb2c5543790,0x1211011000011,[.raw 2 0x1d75ff5 27 0x196357d317d2c042a01280a1d0a1932120a0e1e0d02f715012b02]⟩,⟨2,0x1d0b5de95bca8210,0x1121001010011,[.raw 2 0x177ddf5 8 0x133020c04012f02]⟩,⟨2,0xd599994bf7adfba,0x110101201110,[.raw 2 0x35ddf57 10 0x1390224022306012d02]⟩,⟨2,0x22b77db77e5598d4,0x110101021011,[.raw 2 0x35ddf75 16 0x1330131012b0224080137012e012b06]⟩,⟨2,0x1ae1d15b6b57588e,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d0201390224022306]⟩,⟨2,0x4cddbc22f795d6e6,0x110010000112,[.raw 2 0x35f7fd7 10 0x1300201380131012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6697.length) := [(0x55d7a515f72a0e,3,40),(0x1c2f2698f7c4d9b9a,3,52),(0x1de6c9ec51e999110,3,54),(0xd2eb0a40bd5baa10,6,29),(0x2f4345ef9852ec120,6,57),(0x503b24b2afeb8d88,12,18),(0xa84f150f774691b2,17,53),(0x28d6c707295fd640,18,20),(0xe294f132cb8cc54,18,24),(0x2fe4e31003d9571c,18,29),(0x74a0b10333d7a99a,18,43),(0x4115e8012e4e0e8a,18,56),(0x8986163e89b2c38c,20,53),(0x5ba3d87910d83a7c,20,54),(0x1338eb025d7d3f84,22,44),(0x22544e8b19cc24be,22,46),(0xfc04cdfe8c50d52,22,47),(0xd76f77c5ea9d7c6c,22,53),(0x2bf04f412b53ea58,22,54),(0x8aaabb8f9fd9f0e2,23,49),(0x9b0d1aadc377b7ec,23,55),(0xd0aecacb7a268686,24,45),(0x6a2b05a21f259598,24,49),(0x11de3d57b730813a,24,53),(0x1765ae70db37239c,24,54),(0x12104320e2ce70fa8,25,35),(0x5b3bce395ef836ce,25,52),(0xe980add03f158c72,25,57),(0xcb9d542a3bfeec1e,26,49),(0x494a7dec758acf6e,26,52),(0x42448bf87f5391ea,26,54),(0x14fcc4bc91d647eb4,29,36),(0xc8285faf0a3552,29,40),(0x81a19c692f465ffc,29,44),(0x576b6179ec6c43ca,29,46),(0x63a4172537223244,30,52),(0x7422499be5308552,31,49),(0x2e5befb83c0026f16,32,43),(0xf855852e530c4176,32,47),(0x12c184b146519e9b6,32,49),(0x3016072465a719ae,32,54),(0x5f5130252c43c8f8,33,44),(0x1cc06fbd764e72d0c,33,53),(0x482323f1ef4d5c36,34,46),(0xa0278c6d35014fe,35,39),(0x55d19d529431c738,35,52),(0x13e0741f41c272002,35,54),(0x3c0a290c2eb5a0c8,35,57),(0x47c4d6913d88210e,36,57),(0x1dde20caadf0f4a8,38,52),(0x6161d278988a7d,39,39),(0x824fbb722fc063a,39,43),(0x939bbe6dc973251,39,55),(0x15740851408687e7,39,57),(0x2c97304671938eab,40,49),(0x75868cccf35eff3,40,57),(0x52dba4c663defd0,42,49),(0x16c13b4e634d4277c,43,49),(0x37c9909c0166c8b9b,43,54),(0x90c3726b90ae944f,43,55),(0x2bc3ab88ccdd00d2,44,51),(0x492c2b9b366088e0,44,52),(0x2ade848908eaefa8d,44,55),(0x3514b1bfaabf18db,44,57),(0x3e2abcfa0afb7f5f,45,55),(0x3edbda3ef461223b,46,52),(0x1a04680beef72c9fc,46,55),(0x114b2b91aeb351fba,47,47),(0x16d2cb98e2bde94a1,47,52),(0x148f5cc95349256a,47,54),(0x9c704f6bd55ccdd3,47,55),(0x133efc99eb08dc2bd,47,57),(0x1eb4c89cc326388c,48,49),(0x100cd87dc857243f,49,52),(0x6e2f27ec4ce84cef,52,53),(0x285bc458b039e5256,52,54),(0xae57be7bbea93c6b,53,53),(0xc1e8eb262553e65c,53,54),(0x5a2883e6dea9087d,53,56)]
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
theorem conclusion : AffineWireTree.Solves t6697 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6697

namespace W113Vega13.C00.N6698
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6698
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6698.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xcd1b1979c97129f07a,0x1021010101100,[.raw 2 0x1f7775f 12 0x1370131012b060133022404]⟩,⟨2,0x16ea0a23d34e977253c,0x211011001011,[.raw 2 0x3d75f75 14 0x131012c012b0601380135012b06]⟩,⟨2,0xbe91505598818e9616a,0x1001010101102,[.raw 2 0x1f7775f 8 0x136020133022404]⟩,⟨2,0x2e82cb431d25d80e580,0x1001010121100,[.raw 2 0x1f7775f 14 0x1370131012e022b080133022404]⟩,⟨2,0x1800dfdc2909dc5f274,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x98242d7c45ceb8bf08,0x200100111100,[.raw 2 0x3fdf55f 26 0x12b0219397d357d317d2c042a01270a1d32120a0e280d02f715]⟩,⟨2,0x351a80e5f42ec784cec,0x1211011000011,[.raw 2 0x1d75ff5 26 0x19397d357d317d2c042a01270a1d32120a0e280d02f715012b02]⟩,⟨2,0x1b7b5550f863f258f8a,0x1101021010011,[.raw 2 0x177ddf5 21 0x53519303c2e052c1e2b01270c120a0d3c11012f02]⟩,⟨2,0x24e64f79dcf5af3b1ae,0x1011011200011,[.raw 2 0x1d75ff5 31 0x2de397d3401fa31012913273220018c1d321c32193216641504f117012b02]⟩,⟨2,0x12028611bd55000e7d6,0x1021010100100,[.raw 2 0x1f777df 12 0x1370201330131012b022408]⟩,⟨2,0xdfa6ca60128e2678,0x121001011011,[.raw 2 0x377dd75 14 0x1330131012b0601380135012f06]⟩,⟨2,0x17497121b7c3e5bf348,0x110101021011,[.raw 2 0x35ddf75 16 0x1330131012b0224080137012e012b06]⟩,⟨2,0x3f8a99b3ab5b4e7922c,0x110101020011,[.raw 2 0x35ddff5 14 0x13302240401370131012e022b08]⟩,⟨2,0x7860f4cd7069e788ec,0x1000120111100,[.raw 2 0x1fdf55f 27 0x1e39053505340a31052e0a2b012714240a21042012183217012c02]⟩,⟨2,0x628bf7b3d276236ee3c,0x110010000112,[.raw 2 0x35f7fd7 10 0x1300201380131012b06]⟩,⟨2,0xe564ab84889fd5f8d4,0x110010001112,[.raw 2 0x35f7f57 10 0x1310130012b06013802]⟩,⟨2,0x61f94c955daacf04c8,0x110121000011,[.raw 2 0x35ddff5 14 0x12c02240401370131012e022b08]⟩,⟨2,0x162387a06364f9a1b3a,0x110121001011,[.raw 2 0x35ddf75 16 0x131012c012b0224080137012e012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6698.length) := [(0x1050f045351f90e9bd00,6,22),(0x3e89bf51d258f753a2e,14,52),(0x2a787590d31814116a4,16,49),(0x3988b8d8c9745f9bb9a,16,53),(0x345a4bfc015215facdc,17,35),(0x1924514bf13b8cecd54,17,39),(0x7bacfa6db9ba35d04,17,43),(0x149fba00072fc2f3aae0,17,57),(0x2bbd10cefc27b4e97c8,18,29),(0x7360a5e4943d68ace84,18,43),(0x20a7d00cfb7090c97d8,18,53),(0x140e2a70c09f09c834a0,18,57),(0x8747f27867092e95b4,19,53),(0x1066c4fb2a4e55c3614,20,39),(0x12c9f89293c51b15b40,20,44),(0x1b9fe20d8161796bc86,20,46),(0x5247280a3d5c668d146,20,53),(0xe5e5db8403aa1012a36,20,57),(0x82517bd1c819a299e8,21,44),(0xcd64916f78f9c0518e,22,39),(0x1c8aace8c4f13e15be0,22,43),(0x1cabfb135d7b2b46a5fc,22,57),(0x37b3d0e5dc0a51a66b0,23,55),(0x15422ceeeb2beb32df0,24,24),(0x3f90ff2cf490b79b58,24,39),(0x11b515cf7a29c663f22,24,47),(0x1d590072d59b7fc0196,24,53),(0x1903117a36b75fb9ebf6,24,57),(0x1c72282b2cef9131760,25,25),(0x1f0d97f48bf147477de,25,44),(0x6251e5ad6a1935a1900,25,46),(0xde3e159d6c1f7e51de,25,54),(0x43f5c0dfcb5783228e6,26,53),(0x1ff498bdb965a8a8537c,26,54),(0x2a9673630f1bb551e06,27,55),(0x13ce5bda58686218e4f4,29,29),(0x2a972856b7c836e10da,29,39),(0xee565a17cc1e68dfd4,29,44),(0x72798abfca028ac3fb8,29,46),(0x37e51f2af0bf7d6c4762,29,57),(0xa66caaf347db22addf8,30,49),(0x88a5b77e4ecf2507ec,31,51),(0x522df8c5c5ee7b0f816,31,55),(0x9993eff0f519fc6182c,32,35),(0x1425406e2ba149d1e4be,32,43),(0x14794cdcfe0e985fa08,32,49),(0xf22d73943a234bde80c,32,52),(0x46393d5af02b0bd3232,32,54),(0x4f8e2587e46e8622f10,33,44),(0x138d9cb35d62fe30061a,33,49),(0x1a324cf27dc5a1082e0e,33,53),(0x2069717d7048c2b830f0,35,52),(0x143797e0e2c6607c2aea,35,54),(0x10fcb3a19e02abf98ef,39,43),(0xee3df079b60e9e3c33,39,50),(0xf1ecf1f006b603dfc1,39,51),(0x2841af5bd6f488295ea,39,54),(0x252888cab3308d625e,39,55),(0x15609745f5874600d23,40,49),(0x1f4efc7a6a95ad25a9d,41,49),(0xaa3356a28ad6c54417b,44,46),(0xed34b2406bd25c8590d,44,52),(0x2349bddfa2ea49018421,44,55),(0x14e5cefd7a44b1a0d0c0,46,47),(0x878a69e3c163592ffb6,46,50),(0x2c48f35f2b8fd214fbe,46,55),(0x24a786cffd251a7ba818,47,47),(0x6906a51438ca1e1861f,48,52),(0x1c143a0a5d1207d959f,51,57),(0x184f334ffe63a2491f6c,52,53),(0xa1818bf9949a28a53ca,52,55),(0x20dd1d70b9c03c387ee3,53,57),(0x22e2f12e27a4d6c8623,54,55),(0xbc8b8c699a43ad703e,57,57)]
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
theorem conclusion : AffineWireTree.Solves t6698 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6698

namespace W113Vega13.C00.N6700
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6700
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6700.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x161aad3955cab566054be8,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13702012b0209020606]⟩,⟨2,0x97a1bbdbe30cf43ea87c,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x615e55c11ff4d5cdaa012,0x111021000011,[.raw 2 0x357dff5 23 0x12c02053705360535053405310a2b0220041804170f13]⟩,⟨2,0x51bef0bd2eeb6ba7a8ff2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3a78b9ffc3d8b719c4c0a,0x1001010121001,[.raw 2 0x1f7777d 12 0x131012d012b060136020204]⟩,⟨2,0x6e38021906fc2be92e3cc,0x1001010100121,[.raw 2 0x1f777dd 10 0x1320201360131012b06]⟩,⟨2,0x47ac30c9da4c5ec8d43a,0x1001010101121,[.raw 2 0x1f7775d 10 0x1320131012b06013602]⟩,⟨2,0x50c3475711e074ac35e6,0x1001010120101,[.raw 2 0x1f777dd 12 0x12d02020401360131012b06]⟩,⟨2,0x4fa52efee2455bbf83e36,0x1000110121100,[.raw 2 0x1fd775f 23 0x53705360535053405310a2b0220041804170f13013302]⟩,⟨2,0x534289f90252caef81fc4,0x110101020110,[.raw 2 0x35ddfd7 12 0x1360202040131012d012b06]⟩,⟨2,0x2040a2e5b1a94a13f586a,0x1001010120001,[.raw 2 0x1f777fd 12 0x12d0201360131012b020208]⟩,⟨2,0x162a65a48bcd887fe907e,0x20110101100,[.raw 2 0x3fd775f 23 0x12f020a370a3605350f330531052d0216041204111413]⟩,⟨2,0x2d19764c3bf33caed6c40,0x1121001010011,[.raw 2 0x177ddf5 23 0xa370a3605350f330531052d0216041204111413012f02]⟩,⟨2,0x1194d8ea83df64c814f4c,0x100100110120,[.raw 2 0x37df5df 10 0x1360132012b06013102]⟩,⟨2,0x40f79865bea133b60774e,0x110101010020,[.raw 2 0x35dddff 10 0x1360201320131012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6700.length) := [(0x15044b78f62583d921e48,2,39),(0x51d8c111806028996f1a4,3,38),(0x50ca55eab8ba75164ba0,3,39),(0x201e06d0e7011e7acd352,3,40),(0x11463cd458a0d9abc65f5c,6,20),(0x926c682d9e89b272f53c0,6,39),(0x857c951a70745a53b24d2,9,39),(0x12413ef28607f5fa88dda0,14,52),(0x13d38235bbb3a8c092d084,15,43),(0xf78fccdc6173fd1908abc,15,52),(0x13b20631260aeee00e400,16,49),(0x4858840e0e15d71f684dc,16,52),(0x4f9019f638885273727d8,17,24),(0x67f838f96047866371330,17,25),(0x13795e98632c2df74c8fe,17,39),(0x1e8269a1e7e9d72d2c97dc,17,54),(0x95d3cfbb81a9d1d243d2c,18,18),(0x27b5d52781c1d4de74bf0,18,31),(0x6a35e38932ed1bbc58084,18,46),(0x2c697acab8c4a54f790570,18,55),(0x464b761b05679538a6fce,21,43),(0x5d9e42d902188be4bbc7c,21,44),(0xf22a0d0d5e7490dce72c6,21,54),(0xc02e9d535372d7c2c7890,22,46),(0x5d7dd8692f02f849e29f6,22,52),(0xbd8775f90ee21f220a8c,23,24),(0x5a9cd5f60ad5d42d6816e,23,43),(0x1072c9bbffa6af51252592,23,45),(0x145d29285cc497682dd78,24,24),(0x2f41b0b473f9b4cbdacdc,24,25),(0x13457ce9fbc66c2887a80,25,32),(0x693d9f1c5e85badd55814,25,35),(0x1236c629dbaf45c2838c,25,38),(0x63cdf2a383ecddb2172,25,51),(0x889dd11984f233c30fb48,25,53),(0x4d9c165733364b10126c,26,39),(0x9523b90bc2bc0df4a038a,26,49),(0x10e552206ce67f3b2da6ce,26,52),(0x77c207f8d437ab584354,26,53),(0x103ed544f628bd3db17286,26,54),(0x14cd8da4aad5856eb1188,27,29),(0xc77bed477e736af090fe,27,49),(0x14f0347c647e0ac1af4024,27,54),(0x28dec58bcb17f53438440,28,46),(0x9fc89a369d6497eb4b4ec,28,47),(0x64ffe7d425b52e87790ca,28,49),(0x142dcd9e112d0dad97a4b8,28,54),(0x366392175a83ed37d4a94,29,31),(0x54330b6086ed84ccb5eba,29,44),(0xab603606857b5afb21a26,29,54),(0x8a414dc45376aed3bd84c,31,34),(0x28f821e65b0c24d7183f94,31,49),(0x1465507385d66cce67706c,31,53),(0x10fa81b91947168fcc8e76,31,55),(0x6e3a05a6c50852d281000,32,54),(0x16190d4a4e4a7d728edc08,33,43),(0x4996cb7fc6b893af35b7c,33,53),(0x1321cf548a45a2b4c354ae,33,54),(0x3cc5249d1afb3caba33ba,35,39),(0x164cdf71662802b691b72,38,43),(0x3f804cf8c44609bac8f,39,39),(0x612dc00dd6964d1be3413,39,43),(0xd0c6fa3d2a15a906f56e,39,46),(0xc6c064cbf85b4bf3a73f,39,50),(0x1a389a03c294fb96195e9,39,51),(0x3119667660c4ececf6754,40,43),(0x3ee16e01091cd3f08dbed,40,44),(0x3f0cfbfd804b10a43357,40,45),(0x31c8a290becc23a7ea690,40,46),(0x2a5b03aad302280189f3,40,47),(0x1abfff5e251972e45c99,41,43),(0x41818a34cc2a6977ce41,41,46),(0x34043a518104cc1c6b99,42,44),(0x34326096ebe19a0326b3d,42,47),(0x1494856d738fdc5e61bf5,42,55),(0x3f7cc049c81d76a16626c8,47,47),(0x4c691075e2fadbe818816,48,55)]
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
theorem conclusion : AffineWireTree.Solves t6700 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6700

namespace W113Vega13.C00.N6702
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6702
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6702.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xe3f5d61a3535983524559c,0x210010000111,[.raw 2 0x3df7fd5 8 0x130020137020c04]⟩,⟨2,0xc3403bb6d148312a5d85d4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802013702]⟩,⟨2,0x61276c18105a3a92df617a,0x110020000111,[.raw 2 0x35fffd5 23 0x130020537053605350531052f02190218041702110f13]⟩,⟨2,0x35481d842116f27fa9c964,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13802012b020604]⟩,⟨2,0x7144c7057503720ddd359a,0x1001010100121,[.raw 2 0x1f777dd 10 0x1320201360131012b06]⟩,⟨2,0x3bfaecb4e3927dae08488,0x110101021110,[.raw 2 0x35ddf57 12 0x1360131012b020208012d02]⟩,⟨2,0x36026a70a4ddc0dae0139e,0x100100121100,[.raw 2 0x37df75f 28 0x12b025038373637311e2e1e2d01280a21162014190a180a0d018717]⟩,⟨2,0x6b8bab1a69116110427e32,0x1001010121001,[.raw 2 0x1f7777d 12 0x131012d012b060136020204]⟩,⟨2,0x69b074b1b4eb50bcb7b68,0x1010010200111,[.raw 2 0x1df7fd5 8 0x134020a04013702]⟩,⟨2,0x30d8805e2f12bd8f7a745e,0x1000110121100,[.raw 2 0x1fd775f 23 0x53505340a31052e052d0a2b1424042006181413013302]⟩,⟨2,0x291fc8934ee91bee6bdbf4,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013302]⟩,⟨2,0x2d325f0fc69514400b9fe0,0x110101020110,[.raw 2 0x35ddfd7 12 0x1360202040131012d012b06]⟩,⟨2,0x950344f8cc5074302cd5c,0x1201101111000,[.raw 2 0x1f5d57f 8 0x137020c04013002]⟩,⟨2,0xb32db66833d3eb77c7258,0x1121001010011,[.raw 2 0x177ddf5 8 0x133020c04012f02]⟩,⟨2,0x5db129f18d59c27f39e808,0x110101021010,[.raw 2 0x35ddf77 12 0x1360131012b06012d020204]⟩,⟨2,0x100a509877f813342a50b6,0x110101011020,[.raw 2 0x35ddd7f 10 0x1360131012b06013202]⟩,⟨2,0x30b83170d28157c5f4c94a,0x1000120111100,[.raw 2 0x1fdf55f 23 0x53505340a31052e052d0a2b1424042006181413012c02]⟩,⟨2,0x15df5da0de5994ac9d5b4,0x121001010011,[.raw 2 0x377ddf5 8 0x13302012f020c04]⟩,⟨2,0x158609f9da7a5d0469d1f6,0x100100110120,[.raw 2 0x37df5df 10 0x1360132012b06013102]⟩,⟨2,0x38c5cc2306c9b5eee209c,0x1210010000110,[.raw 2 0x1df7fd7 8 0x135020137020004]⟩,⟨2,0x4449f239ad4bb94b222fe2,0x110101010020,[.raw 2 0x35dddff 10 0x1360201320131012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6702.length) := [(0x1864eb76dd5993dbbab4e5c,3,33),(0x1525eb86f391c36ba069666,14,53),(0x12ec8c8c78e31094b2cc83c,16,43),(0xd6e06ca70fe50753d9fe98,17,17),(0x619a9b0fc074e8108edec,17,39),(0xa831532e5ad8d7ff158c48,17,53),(0x270cf90b593852403e44f3a,17,54),(0x9a75820c1e19e95103107c,18,18),(0x337a5782376655834d33f4,18,29),(0x317a38515f3acf8910bb20,20,33),(0x55f17a49abf52572a4607a,20,47),(0x6ec89fede6686488cf0,21,39),(0x1084781e2f40dfcdf70563c,21,52),(0x1abdcbbc3dd4701320e35b0,21,54),(0x3a412372f3ab7d91e83b44,22,31),(0xae097640dd698c487bcdd6,22,54),(0xa31f8652b27160cab07468,23,36),(0xa1060adb99c3a358a2268c,23,45),(0xecb008268b943941a92de,23,47),(0x5687dc47db6f39506ea24,24,24),(0x95983812d87f1335ea9fc,24,27),(0xb2ea42d1a27b59d1094e08,24,32),(0x99b8df531d8931f1f47fa,24,38),(0x3f39e392dcf016cccf1332,24,46),(0xc318f2bc96b0f0e45a962,24,47),(0xb1613272877de418d4418,24,56),(0x521cf2fa3bddb294ae25d8,26,46),(0x1446f6cb157b3f8eeae8a24,26,49),(0x11b6e0546a217d5c9d0c67a,26,52),(0xea5a0216b3de1ecb8248a6,26,53),(0x23f43c31e659ad87b6bf52,27,53),(0xed97efa230cb920f9ec464,27,54),(0xbc67d4473af6addbbff28e,28,49),(0x9199e4a9f1119287f586de,28,54),(0x6a75e80ca9cdb36690bddc,29,29),(0x100121540cee60e4ab4c7e,29,40),(0x745e955c5db4ad4b11ec5a,29,45),(0x2a26d32d4acf7cd466c526,30,52),(0x880954a0a387e1bed925b8,31,47),(0xdaf08fe2a9ebc91ae6de78,31,49),(0x22419fbe275d50776acce,32,39),(0x3ea6b646b249300f8b633a,32,47),(0x1f434fc1e9b9a567ac0e80,32,49),(0xf02011d6af8106a951be48,32,54),(0x11525848a0b9711a717e738,33,47),(0xae642a7d34db4881c09ce0,33,49),(0x5be42098488b9bfa7ac4da,33,52),(0x31ddf9c0d2fd2d5224d1806,33,53),(0x364bc52c39d88f0408916f6,33,54),(0x457d07ba452214ab8a0fb0,35,39),(0x39ae10915c81ecf340162,36,40),(0x3fc691a4979c97965376ec,38,47),(0x1b7a6dd73241cb63dfc627,38,49),(0x5597dfa3b250d2eca2a9b2,38,52),(0x12e97402370616a6e61e2,38,56),(0xf2e7c8224b085d48c288,39,39),(0x36b674c4e4a61fc6b1e03f,39,51),(0x27a0b52e05aa7e182e0d5a,39,52),(0x46fb0408e5f538044cdfc7,39,56),(0x256a9d3fc866f31c771d1a,40,43),(0x514be36334dc695c37f22,40,45),(0x150076a80d520a4e4b6ec8,40,46),(0x37836853618f1950650ab0,40,48),(0x40a6b3c5249e356777c3d2,40,49),(0x117a40f70a0acbc53dd50b,41,52),(0x26eec1d6dde2042cfec11e,42,47),(0x148212eb4478fb2a7321d0,42,49),(0x3afcfa4f4d4d01e41e8ce4,45,45),(0x7ed52d7bca5026cfba9e2,45,46),(0x18131fad218e2dc0496fcb9,45,48),(0x1c976d139e8ed44eff84ddf,48,48)]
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
theorem conclusion : AffineWireTree.Solves t6702 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6702

namespace W113Vega13.C00.N6703
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6703
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6703.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x124d48a48df6e5ae,0x1011010200111,[.raw 2 0x1d77fd5 28 0x37353734372d032a1620341d081a16184a161e15080f028417013802]⟩,⟨2,0xe58af817aef8c2e,0x210010000111,[.raw 2 0x3df7fd5 23 0x1300205380537053605350531052d0214041204111413]⟩,⟨2,0x2271e6c3a851cca,0x110020000111,[.raw 2 0x35fffd5 24 0x1300223383236233102270226061a0e191c18281701aa13]⟩,⟨2,0x8bb5a0cceb8ef6,0x1001010200111,[.raw 2 0x1f77fd5 25 0x132020a380a3605350531052f052d0420021c021602121415]⟩,⟨2,0x77fad860ffd9468,0x1001010101121,[.raw 2 0x1f7775d 10 0x1320131012b06013602]⟩,⟨2,0x1ed9b1d72db4ea0,0x1001010121101,[.raw 2 0x1f7775d 12 0x131012d012b020208013602]⟩,⟨2,0x80a720f131f9070,0x1001010121001,[.raw 2 0x1f7777d 12 0x131012d012b060136020204]⟩,⟨2,0x3e96943158d2192,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b020196357d317d2c012a032901280a1d0a193212280e02f715]⟩,⟨2,0x69783efd82ec842,0x1000110121100,[.raw 2 0x1fd775f 23 0x538053505340531052d0a240221022006180f13013302]⟩,⟨2,0x2e5c28f408a9320,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3958733146bfabc,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013302]⟩,⟨2,0x40f8bc86af8c8b4,0x1211011000011,[.raw 2 0x1d75ff5 27 0x196357d317d2c012a032901280a1d0a193212280e02f715012b02]⟩,⟨2,0x376da0631b26788,0x111021000011,[.raw 2 0x357dff5 23 0x12c020538053505340531052d0a240221022006180f13]⟩,⟨2,0x3b3c51cca7e0ec6,0x111001020011,[.raw 2 0x357dff5 23 0x133020538053505340531052d0a240221022006180f13]⟩,⟨2,0x2e131bef0993ef4,0x110101020110,[.raw 2 0x35ddfd7 12 0x1360202040131012d012b06]⟩,⟨2,0x345a3b1c468c1d8,0x110101011020,[.raw 2 0x35ddd7f 10 0x1360131012b06013202]⟩,⟨2,0xee3711cc0b3938,0x1201101111000,[.raw 2 0x1f5d57f 23 0x5380537053605350531052d0214041204111413013002]⟩,⟨2,0xa5af2042908a26c,0x110101010020,[.raw 2 0x35dddff 10 0x1360201320131012b06]⟩,⟨2,0x2dd749c422cb4dc,0x110101211000,[.raw 2 0x35ddd7f 25 0xa380a3605350531052f052d0420021c021602121415013202]⟩,⟨2,0x157d45d3e07ba8e,0x110021001011,[.raw 2 0x35fdf75 25 0x138013101300605360534052f052d021d04180211020e0a11]⟩,⟨2,0x10a07b3964ff3d0,0x1210010000110,[.raw 2 0x1df7fd7 8 0x135020137020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6703.length) := [(0xe26474a9c5e3e42,2,39),(0x1a2c6dcace618b660,2,54),(0xc239fce93cebeb4,12,33),(0x28aa49ca886d3200,12,36),(0x32c857e562b9d24,14,24),(0xac1e2db60ed0978,14,49),(0x3ffba5f75afc0bb0,14,52),(0x179fe33cdce0fa70,14,54),(0x172283381edc11e0,14,56),(0x129b68834090c90,17,17),(0x1c46e6ac13352e7a,17,56),(0x3cedf45125c95e8,18,18),(0x2b9a001cf9ab7a8,18,24),(0xac4f2ee9a193be4,18,29),(0xa3f186ce588438,18,45),(0x6b04925ee62df54,18,53),(0x3a827d4df051cde,19,53),(0xdad754c0807b50,20,22),(0x1923f70d632f9fa,22,39),(0x1ad112693359f26e,22,49),(0x49b12be8bc2e63b6,22,52),(0x1f75e00f8e1ec752,22,53),(0x40884ea4015dfea,22,54),(0xb3b59a563eac1b4,22,56),(0x2e35c90591c9614,23,24),(0x31077d3388c5410,24,26),(0x3a94f7c4630dc0c,24,32),(0x29b8864cf21b60,24,33),(0x50c72a7b70231f8,24,35),(0x21925f855854263a,24,45),(0xa16ed5d6e7a24fa,24,48),(0x3101c04079361864,24,52),(0x9582ecc514b0ff2,25,47),(0x1bf748979b02793c,26,49),(0x3ff69808d06d392,27,47),(0x22d86c7b9cc8a5d0,27,49),(0x6be0bc50fa5cc20,28,49),(0x264411eeeab3d73c,29,29),(0x4eb88947e02ad4,29,42),(0x2f5931dc9ca4a6ae,29,47),(0x3d397890216c0ac,29,48),(0x1dfc7e2524049c96,29,49),(0x372b27fdf1afa202,29,52),(0x6f574eace55f4b8,29,53),(0xbd1524452a9fc20,31,45),(0x1a51609852b8c6e2,31,47),(0x1cb9a204d2f3eac2,31,53),(0x14b238f2a019412c,32,36),(0x99c91b99f5879e8,32,43),(0x157bcf31ce7ade50,32,47),(0x141f73e7c456e0fc,32,52),(0x76049cab5c543d0,33,33),(0x276f4e30b10a6560,33,36),(0x10228adb40c1e908,33,47),(0x1d8963a0f120945e,33,49),(0x3c59818f0f189862,33,53),(0xaaf4aeab0816c482,36,45),(0x117b69e1d501cb6,39,53),(0x272a879543498ac,40,48),(0x43b34773a0b7e7e,40,49),(0x89e452292d527a,42,53),(0x141cf29b9e44108f,43,43),(0x81d9331e5769dd64,45,48),(0x39d04b5435734e1e,45,49),(0x850d0e7d05760bb,45,52),(0x3e9820c0ee90fe4c,47,47),(0xd392ac5d356770,47,54),(0x39ba7fed88179aaf,48,48),(0x32ee76404adbc361,48,49)]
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
theorem conclusion : AffineWireTree.Solves t6703 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6703

namespace W113Vega13.C00.N6706
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6706
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6706.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x47df34a420c1,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x18e6ecc97601,0x1121001010011,[.raw 2 0x177ddf5 8 0x133020c04012f02]⟩,⟨2,0x26fb01e779cc,0x1001010100112,[.raw 2 0x1f777d7 12 0x1320201360131012b022408]⟩,⟨2,0x3e184099e070,0x1001010101112,[.raw 2 0x1f77757 12 0x1320131012b060136022404]⟩,⟨2,0x16fed0425b94,0x1011011200011,[.raw 2 0x1d75ff5 38 0x1e13702ac3601af3502de3401af317d2f072904280e27461928155a1401fa0c04f11b012b02]⟩,⟨2,0x323ef7dc0a89,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x17ed5af47c2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x136224163d4,0x100100211100,[.raw 2 0x37dfd5f 38 0x12b0201e13702ac3601af3502de3401af317d2f072904280e27461928155a1401fa0c04f11b]⟩,⟨2,0x600f968bf99e,0x110101010002,[.raw 2 0x35dddff 12 0x13602240401320131012b06]⟩,⟨2,0x577fda98388,0x110101011002,[.raw 2 0x35ddd7f 12 0x1360131012b022408013202]⟩,⟨2,0x23510a47067,0x121001010011,[.raw 2 0x377ddf5 8 0x13302012f020c04]⟩,⟨2,0x7db8d372f1a,0x111021000011,[.raw 2 0x357dff5 12 0x12c02012f012e012b020c08]⟩,⟨2,0xb48d10fb67e,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0x4cbb01be9ea8,0x1000110121100,[.raw 2 0x1fd775f 12 0x12f012e012b020c08013302]⟩,⟨2,0x278e61fea95e,0x120001010011,[.raw 2 0x37fddf5 19 0x1370205360a2f021804140212020e0a0c0f0f]⟩,⟨2,0x72cf1d23fed8,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020135020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6706.length) := [(0x77e4339d1482,2,39),(0x5a7cb09d2bdc,3,26),(0x29bd77065924,9,39),(0x432440136332,9,46),(0x1ccbc0c0bbf08,12,18),(0x6bffe673af8a,13,49),(0x56566c4c7048,14,43),(0x4d5b3ab5904,14,52),(0x93a74617d12c,14,55),(0x15124ed22be6,15,43),(0x1c7ce44e0d9a,15,52),(0x21d73e2e6b9bc,17,43),(0x8b73528f0baa,17,49),(0x15b6d8273500e,17,55),(0xd0097ec14b4,18,20),(0x34ca0f410ec0,18,29),(0x6c58d6f12610,18,34),(0xed1d7ba1410,18,45),(0xac424740110,18,53),(0x9bd053a7f3fe,18,55),(0x2496cb7a04190,20,36),(0x10f08771524a,20,39),(0x156c9c72bfe38,20,44),(0x3246516e90a,20,46),(0x3e34c7b4d14e,20,49),(0x1e4c5af00a63a,20,54),(0x7104febbb0c4,21,43),(0x21d54cf4909c4,22,43),(0x3cb36d67694a,22,46),(0xbf575d558c22,22,49),(0x2f7efba39fb6c,22,52),(0x16ffe12a092,23,54),(0x2a5ea6ab505c,24,24),(0x8e95ba0522ae,24,43),(0x1064af7b7fd4c,24,46),(0x8f26447d6dc0,24,47),(0xc62e2d4dcd0e,24,48),(0x59f2b62ed922,24,54),(0x1d7b1021f4e6,25,54),(0xf82a807f04e2,26,49),(0x82297b1f6554,26,52),(0xba98baf0d30,27,55),(0x21cb07a15ba8c,29,36),(0x86afc4e92514,29,46),(0x4d19d38826c6,29,49),(0x8f3e54c7b312,29,52),(0x4e48e9da57d4,29,54),(0x269951549730,29,55),(0xa4fffb4fad9e,31,47),(0xcc77eb0c5604,31,55),(0x2d1dbe5d3618,32,43),(0x5794911f0e8c,32,52),(0xbd4910e1c4f6,33,46),(0xeb080f7be5e6,33,48),(0x4333d70ae760,33,49),(0x42cec0a560a,33,52),(0x1fdd631b592c,38,49),(0x428e7bfceace,38,52),(0x1d350744788,39,47),(0x15f140212fe7,39,49),(0x2de7a922cb08,39,50),(0x1a2300ec6cc3,39,53),(0x504c87cc4dd,39,54),(0x13eae61e27a0,40,49),(0x4a4bfdfb2d9,42,52),(0x14196d1db5173,44,53),(0x473a2cb6c0896,44,54),(0x18da3a56f65bc,45,53),(0x129a9d1130ddf,45,54),(0x5b66ea8371ecd,46,50),(0xeff30d92fc9d,47,47),(0x3253e0586f464,48,52),(0x119f5723a7c12,49,49),(0x2c3377c53b55,50,55),(0xfa7f1cfc28ad,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t6706 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6706

namespace W113Vega13.C00.N6707
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6707
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6707.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,95237,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x2fbf2,0x110201010001,[.raw 2 0x35fddfd 10 0x1360224040137020104]⟩,⟨2,0x20b01,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,60520,0x1121001010011,[.raw 2 0x177ddf5 8 0x133020c04012f02]⟩,⟨2,0x2d71e,0x1001010101112,[.raw 2 0x1f77757 12 0x1320131012b060136022404]⟩,⟨2,48406,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013302]⟩,⟨2,65397,0x1000110121100,[.raw 2 0x1fd775f 12 0x12f012e012b020c08013302]⟩,⟨2,63325,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020133020c04]⟩,⟨2,16384,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x20fda,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020135020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6707.length) := [(4271,0,0),(8965,0,1),(9199,0,2),(8778,0,3),(8907,0,4),(8537,0,5),(8659,0,6),(9292,0,7),(8635,0,8),(9213,0,9),(8637,0,10),(8832,0,11),(8561,0,12),(4388,1,1),(8700,1,2),(8857,1,3),(8826,1,4),(8954,1,5),(8812,1,6),(8717,1,7),(8921,1,8),(8767,1,9),(8906,1,10),(8851,1,11),(8976,1,12),(0xa69cc,1,31),(0x26bbb,1,39),(0x7d357,1,46),(0x3605f8,1,54),(0x39127,1,55),(4184,2,2),(8843,2,3),(8738,2,4),(9166,2,5),(8996,2,6),(8391,2,7),(9052,2,8),(8532,2,9),(8988,2,10),(8847,2,11),(9102,2,12),(73288,2,39),(0x26dc7,2,46),(4431,3,3),(8781,3,4),(8819,3,5),(8861,3,6),(8816,3,7),(8893,3,8),(8841,3,9),(8891,3,10),(8864,3,11),(8811,3,12),(0x342f0,3,15),(0x14cdac,3,32),(4414,4,4),(8896,4,5),(8846,4,6),(8881,4,7),(8786,4,8),(8942,4,9),(8712,4,10),(8787,4,11),(8818,4,12),(4121,5,5),(8290,5,6),(9229,5,7),(8818,5,8),(9312,5,9),(8794,5,10),(9071,5,11),(8812,5,12),(3825,6,6),(9331,6,7),(9066,6,8),(9658,6,9),(8752,6,10),(9061,6,11),(8906,6,12),(4117,7,7),(8931,7,8),(8191,7,9),(9035,7,10),(8798,7,11),(9135,7,12),(4375,8,8),(8762,8,9),(8887,8,10),(8819,8,11),(8742,8,12),(4010,9,9),(9003,9,10),(8779,9,11),(9160,9,12),(4432,10,10),(8835,10,11),(8716,10,12),(4343,11,11),(8625,11,12),(0x4d182,11,54),(4121,12,12),(0x3264f4,12,43),(0x65770,12,46),(91785,13,49),(0x4db31,13,52),(0x19bce,14,46),(1720,14,52),(0x79921,15,49),(97227,16,49),(0xd357a,16,52),(0x850b0,17,43),(0x27882,18,49),(0x79cf7,20,36),(31576,20,39),(0x51ce2,20,43),(0x2951b,20,44),(0xc9cc1,20,46),(0x2474d,20,52),(44200,21,49),(5058,22,43),(0x32c65,22,49),(11885,24,43),(0x59d65,24,44),(0x2e116,24,48),(55348,25,49),(8338,25,52),(0x2ea32,25,53),(0x4a7db,26,43),(0x7f0b6,26,46),(27723,26,49),(0x701e6,26,52),(0x1d4e9,28,49),(0xc450b,29,36),(0x2c6d4,30,52),(0x2fe60,31,35),(0x420d8,31,49),(2335,32,39),(0x7a633,32,43),(43030,32,44),(0xdebd7,32,52),(4133,33,39),(0x59828,33,48),(43712,33,49),(45644,33,52),(0xb3583,34,43),(0x80d0a,35,43),(0x5c171,35,44),(0x14160c,35,49),(0x9826e,35,52),(0x3345b5,35,54),(0x3f55bc,35,55),(0x2dfdb,36,51),(0x58738,36,53),(0x484c4a,36,54),(33989,39,47),(57932,39,51),(79297,44,47),(0x1fd41,44,53),(0x18f8ba,44,54),(50687,45,53),(71332,46,46),(0x218bf,46,48),(0xb5c12,46,51),(0x4f903,46,52),(0xd8f1b,47,47),(0x79103,47,48),(0xe3798,48,52),(0xb7ce6,48,54),(0xec131,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(465,![22,-12,-24,0,3,-8,-40,-12,18,3,4,15,37]),(254,![15,-9,-33,0,-22,40,-13,3,24,30,-10,-30,-36]),(187,![22,-6,-22,0,1,29,39,-34,0,-40,8,-5,14])]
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
theorem conclusion : AffineWireTree.Solves t6707 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6707

namespace W113Vega13.C00.N6710
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6710
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6710.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x35c9cc649019ac3080,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xdf0203cea568f4a6a,0x1001010200110,[.raw 2 0x1f77fd7 25 0x1370205330a310530052d052b1e240a230420041c02121415]⟩,⟨2,0x2291ce658ed3a44980,0x1001010100120,[.raw 2 0x1f777df 12 0x1370201330131012b022408]⟩,⟨2,0x1ac8f676dac2f7f5e,0x1001010101120,[.raw 2 0x1f7775f 12 0x1370131012b060133022404]⟩,⟨2,0x881cc4a08cd0e7dba,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xfd662fc22fdb7a6ca,0x100100112100,[.raw 2 0x37df5df 6 0x12b02013102]⟩,⟨2,0x577a818af663e089c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x28a3524950943b50f6,0x1000110121100,[.raw 2 0x1fd775f 12 0x12f012e012b020c08013302]⟩,⟨2,0xc76aedab28a00070c,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xc1c8465a69ffcd386,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013302]⟩,⟨2,0xcca3e1dbe3e7a9036,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0xbd2b9e415479dd9ea,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x63de4519fbfba1702,0x110101010021,[.raw 2 0x35dddfd 12 0x13302240401370131012b06]⟩,⟨2,0x10d77ca15cafc478,0x110101011021,[.raw 2 0x35ddd7d 12 0x1330131012b022408013702]⟩,⟨2,0xb74b721710c2f7448,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13802012b020604]⟩,⟨2,0x17e9188eec1b1ba9b6,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020135020c04]⟩,⟨2,0xaa91069f8e32d4dc,0x1110010000112,[.raw 2 0x15f7fd7 8 0x130020c04013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6710.length) := [(0x40106cb61b23320c06,13,49),(0x3d07462f8b82c88486,14,49),(0x253a077dd25c560f28,14,52),(0x1a27c31768ea8f923c,14,54),(0x24e46e60519b5e8228,15,43),(0xa3ae9fd071d5758dc,15,46),(0x50ca4e105e4982b4c,15,48),(0x72e9d34723be3ea2e8,16,43),(0x3835b87f1d6f1d2d9c,16,46),(0x14857ad5b21f504e32,16,48),(0x608d291c34d31f8110,17,35),(0x15c953ecc7a86621e8,17,36),(0xdefc9fa5183dfc6e,17,43),(0xb1b61aa9b1d073e98,17,48),(0x315ae5cce80b1206ce,17,52),(0x73cb8d89315bc541c,18,29),(0x249daac916dc380670,18,43),(0x13c64150fea87544a6,18,54),(0x13a2bc9bcf84cd2500,20,46),(0x597f3a36488c610846,21,43),(0x3641183381e25aee08,21,52),(0x107bce88ec494da0c24,22,36),(0xe5279e7bd4fa00004,22,46),(0xc555cb4a8538a8900,22,48),(0x2cfadc60402a42a6e8,22,52),(0x2119478ca2ddf3b810,23,35),(0x26704227dd3cdf1f32,23,43),(0xdeb475df3c02db2b4,24,35),(0x222e1e4ec723c24640,24,36),(0x1c4a28d92f9d45ebd0,24,45),(0xc728b63326a92eb18,24,52),(0x11f85f2cc8771cb74c,25,43),(0x2422094335d3c9cf8e,25,45),(0x33173e7932b1419c3c,25,47),(0x52ba37471a2e49948,25,53),(0x1440e7a0175c0db074,25,55),(0xe94ae8156ad98e238c,26,49),(0x4fe3fba1173bb8257c,26,52),(0x2849d1a60acea6e36c,27,36),(0x2cb119701751d8e2ce,27,49),(0x126e36c11fd1a6460,29,39),(0x321c960b2ec4561412,29,44),(0x4e5f7b4995814c6330,29,46),(0x254c0093b3890bbc82,29,49),(0x5bcc493097b7db4a70,29,53),(0x2b8806dc5c9c2f51c,31,32),(0x26ae7fa14a77f41bec,31,35),(0x9df3c93ab1c029970,32,32),(0x6addd258eae0297f18,32,36),(0x43be056273846373fe,32,48),(0x5f9096fefd861d5f24,33,36),(0x2d7d161a4d70cacacc,33,43),(0x2dabb49f23fd43d08e,34,46),(0x381553eff330d06ec,35,38),(0x9586e18a78f0aab396,36,56),(0xc93aa567068187b86,38,49),(0x97908184234405b8c,38,52),(0x7ac4d2b33e44b2e69,39,49),(0xbd9e62d248261c34,39,51),(0xecca804f184e4bb7a,39,53),(0xe500910ca4017484a,39,55),(0xe20a02a991ea86d24,40,49),(0x19f26418a7f03deca,40,51),(0x1f9c99fe409f32a18,40,55),(0x6d1532e994e5422e3,40,56),(0x2ef8267e89598a788,42,47),(0x33688fdb4b0a30fa,42,52),(0x18a18a7f3a2de8d0647,44,56),(0xbbe4636655124fd00e,45,45),(0x121e67775a988c79827,47,47),(0x1de0fcbc0a92397de,47,53),(0x6025d0eff0b2656334,48,56),(0xbc788e9325e3f25f2,52,52),(0x61550952b37da3d9c6,53,53),(0x1538dbc498aac2cd796,54,56)]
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
theorem conclusion : AffineWireTree.Solves t6710 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6710

namespace W113Vega13.C00.N6711
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6711
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6711.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x5f55caf397a64,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x94a5ec8970f20,0x1001010101120,[.raw 2 0x1f7775f 12 0x1370131012b060133022404]⟩,⟨2,0x1962cfbb53452,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1927c885b0784,0x1000110121100,[.raw 2 0x1fd775f 12 0x12f012e012b020c08013302]⟩,⟨2,0x64a247b585f32,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xc3dd072c16c2,0x1001010100120,[.raw 2 0x1f777df 12 0x1370201330131012b022408]⟩,⟨2,0x2647dc1c52330,0x111001020011,[.raw 2 0x357dff5 12 0x13302012f012e012b020c08]⟩,⟨2,0xb13ef4892526,0x111021000011,[.raw 2 0x357dff5 12 0x12c02012f012e012b020c08]⟩,⟨2,0xc86de637e99e,0x110101010021,[.raw 2 0x35dddfd 12 0x13302240401370131012b06]⟩,⟨2,0x2d6a8dff1812a,0x110101011021,[.raw 2 0x35ddd7d 12 0x1330131012b022408013702]⟩,⟨2,0x1954d64a2ba00,0x1011010200110,[.raw 2 0x1d77fd7 27 0x137020a0414380a35053405310f30052d0a240221022006121e15]⟩,⟨2,0x16ae1005cb262,0x1111001020011,[.raw 2 0x157dff5 12 0x133020c04012f012e012b06]⟩,⟨2,0x42367e5909c3a,0x110020000111,[.raw 2 0x35fffd5 28 0x1300264383231322e0127042632240a1d14191e181e17141401e117]⟩,⟨2,0x16df534504658,0x1011010200111,[.raw 2 0x1d77fd5 30 0x19373234192d012a0a201c1d0a1826160815080f0a0e3c0a019119013802]⟩,⟨2,0x102051fa1414a,0x1121111000,[.raw 2 0x3f5d57f 27 0xf380537053505310a2f0a2e0a2c0220021d061814150130020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6711.length) := [(0x20aa26369a9bc,2,39),(0x3dfc4aa8375b0e,2,56),(0x5a809b81794e4,12,13),(0x6d34145ddf44,12,18),(0x1532500bbfdf2c,12,26),(0x305947c9f33208,12,33),(0xb17dac23da26,12,40),(0xcbba34fab8d2,13,48),(0x18ddd0785d798,13,49),(0x26e603d4a1aee,14,29),(0x12c74e5c85d0,14,33),(0x29806a1a3983d8,14,36),(0x85b5b3f6adf26,14,46),(0x11bf90e69dca86,14,49),(0x3f84a2e70a44e,14,52),(0x177822dae8d2e4,14,55),(0xc973f8d2912cc,15,48),(0xbbe745a2fb20,17,17),(0xd85efba9c3762,17,52),(0x9af29c6aae8dc,18,43),(0xb4cdc8923d01c,18,45),(0x4d6bc75aa81b0,20,24),(0xc01283f4498f4,21,47),(0x716c7008230b8,22,43),(0xa5f7d91821e0,22,47),(0x8e05835e89984,22,48),(0xe4902ffec0b5e,22,49),(0x1058cbe61e2b46,22,52),(0x6f2c687c5d270,22,54),(0xec91ce70169c8,22,55),(0x11fb5f5bdb802c,22,56),(0x18c896720a6c4,24,25),(0x39a3b76e8b804,24,29),(0x33ff40a4ddfc94,24,36),(0x1fcb3c23d5df0a,24,45),(0x52ada8dec31c2,24,47),(0x20828feb44cfbe,24,49),(0xd3db26364d16e,24,52),(0x26c3f08f5ad1a0,24,56),(0x83fef7a3be42e,25,53),(0xde96b2eb2452c,26,49),(0x9c2af2b53ea6,27,29),(0x70c83a545de8a,29,29),(0xebe34b61fca2c,29,36),(0x55c6b2fdc221,29,42),(0x55cefab23e89c,29,45),(0x17c7297dd880e9,29,46),(0x5559d94e5b4c9,29,47),(0xcb9a5165f181b,29,49),(0x8da2b2a99f1a,29,52),(0x18beabf90de4a,29,55),(0xcb3635223558,31,33),(0x10e7f6016bb10,32,33),(0x8821e3506de56,32,43),(0x4c44e29aa124e,32,47),(0x61a499f8a7cf4,32,52),(0xfcce7207c73d6,32,53),(0x1456802461d8c0,33,36),(0x21ffbc013caa,33,40),(0x5fbf78af28054,33,47),(0x1620d848c4a5d4,33,48),(0x8a77fb90a8320,33,49),(0xa9c357b44e84e,33,56),(0x6ade94d62153e,36,45),(0x4f828d1288fc,38,53),(0x2bcab119ec6,39,53),(0x1203c23a1b37f,40,48),(0x2b049fb3911b8,40,49),(0xda86177adcbc,43,43),(0x1b056861cb3498,45,48),(0x1272b7ae41d5d0,45,52),(0x356f4a6b10a9f,47,47),(0xb5f5716f80ac5,48,48),(0x8393849389df3,51,52),(0x83173382ef1f0,53,55)]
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
theorem conclusion : AffineWireTree.Solves t6711 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6711

namespace W113Vega13.C00.N6714
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6714
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6714.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1d071,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,24166,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,57151,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x2159e,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,93829,0x110101011002,[.raw 2 0x35ddd7f 6 0x13702013202]⟩,⟨2,25919,0x111001020011,[.raw 2 0x357dff5 12 0x13302012f012e012b020c08]⟩,⟨2,0x2f65e,0x1001010100112,[.raw 2 0x1f777d7 6 0x13202013702]⟩,⟨2,20004,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020133020c04]⟩,⟨2,56928,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x19637,0x1000110121100,[.raw 2 0x1fd775f 12 0x12f012e012b020c08013302]⟩,⟨2,20041,0x1121001010011,[.raw 2 0x177ddf5 8 0x133020c04012f02]⟩,⟨2,35252,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13902012b020604]⟩,⟨2,12389,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0x1894c,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020135020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6714.length) := [(1446,0,0),(3665,0,1),(3507,0,2),(2869,0,3),(3514,0,4),(3827,0,5),(4050,0,6),(3480,0,7),(3468,0,8),(4079,0,9),(2812,0,10),(3485,0,11),(3108,0,12),(1370,1,1),(2974,1,2),(2644,1,3),(3531,1,4),(3950,1,5),(3057,1,6),(3605,1,7),(4359,1,8),(3664,1,9),(3311,1,10),(2624,1,11),(3125,1,12),(1158,2,2),(3362,2,3),(3767,2,4),(4121,2,5),(3771,2,6),(3575,2,7),(4194,2,8),(4266,2,9),(3229,2,10),(2506,2,11),(2791,2,12),(568,3,3),(1899,3,4),(6019,3,5),(3845,3,6),(3585,3,7),(3992,3,8),(3800,3,9),(3619,3,10),(2500,3,11),(2045,3,12),(0x2be3e8,3,36),(17901,3,39),(1039,4,4),(4649,4,5),(3494,4,6),(3164,4,7),(4168,4,8),(2871,4,9),(3918,4,10),(3279,4,11),(2598,4,12),(505,5,5),(2851,5,6),(3532,5,7),(1786,5,8),(2850,5,9),(3817,5,10),(4718,5,11),(5261,5,12),(1267,6,6),(3530,6,7),(3246,6,8),(2633,6,9),(4128,6,10),(3533,6,11),(4048,6,12),(0x765d1,6,54),(1609,7,7),(3509,7,8),(3185,7,9),(3656,7,10),(3587,7,11),(3366,7,12),(1318,8,8),(3151,8,9),(2884,8,10),(4563,8,11),(4558,8,12),(976,9,9),(4453,9,10),(4028,9,11),(3993,9,12),(1411,10,10),(3405,10,11),(3318,10,12),(1133,11,11),(2569,11,12),(1066,12,12),(0x6f479,12,52),(0x65e56,13,49),(8332,14,54),(43577,16,49),(0x77ca4,17,54),(0x3a0c6,18,35),(0x2bc19,18,51),(11908,20,52),(27074,24,25),(0x89587,24,35),(0xc9891,24,52),(12921,25,52),(4654,25,53),(31220,27,54),(63830,29,43),(0x2cfc4,29,46),(0x45227,29,49),(0x5946f,29,55),(0x6d6af,31,35),(0x54ded,31,54),(77058,32,48),(0x43eea,32,52),(1726,33,39),(0x1e860b,34,46),(0x3224f,34,53),(40998,35,39),(0x2b950b,35,52),(91194,35,53),(0x23049,36,43),(0x433e0,36,51),(0xa7367,36,57),(23475,39,43),(3520,39,46),(34198,39,47),(43152,39,51),(32435,39,52),(25812,39,53),(41554,39,57),(8622,40,49),(0xad588,43,48),(39627,43,56),(0x107d5d,43,57),(0x9a6ea,44,46),(0x31f05,44,47),(0x5604b,44,49),(95885,44,51),(0x223891,44,57),(0x20b73,45,46),(0xa25f2,45,49),(0x3b065,45,53),(0x803e1,46,47),(0x35322,46,48),(0x64c79,46,52),(0x7f868,46,57),(0xad110,47,47),(0x6d547,47,48),(94712,47,49),(0x69e19,47,54),(0x2c400,48,53),(73327,49,49),(0xc146d,51,52),(0x14c6cc,52,57),(0x2e9b1,53,54),(0x4194d,54,55),(0x63780,54,56),(0x16d25a,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(848,![16,-40,-12,-26,2,24,-19,3,0,14,6,-20,-11]),(1536,![18,11,25,-39,-7,4,-10,-2,-19,-40,-4,12,3]),(686,![18,-11,7,37,23,-40,-29,4,-15,-18,16,5,34]),(245,![28,23,-21,9,-4,-10,3,-26,40,-18,9,-4,-12]),(722,![36,-10,-30,40,7,-17,-22,10,15,-22,24,-11,-10]),(149,![12,31,-7,-20,4,-19,2,-14,40,-8,-20,4,-4]),(245,![1,-26,-16,-33,-18,40,-5,4,30,4,9,-33,-23]),(1242,![9,7,30,-16,-36,2,-18,-8,-4,-40,27,16,3])]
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
theorem conclusion : AffineWireTree.Solves t6714 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6714

namespace W113Vega13.C00.N6715
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6715
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6715.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x8f386efa,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x4da04e8c8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xc0dd7a20,0x111021000011,[.raw 2 0x357dff5 12 0x12c02012f012e012b020c08]⟩,⟨2,0x37a97d4aa,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3fc832e10,0x111001020011,[.raw 2 0x357dff5 12 0x13302012f012e012b020c08]⟩,⟨2,0xb71ddd28,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020139020c020906]⟩,⟨2,0x752a42ba,0x110020000111,[.raw 2 0x35fffd5 32 0x1300201fa3919383231192f01c82e022708260a1d141928185017461403f419]⟩,⟨2,0x6e2e253fa,0x1011010200111,[.raw 2 0x1d77fd5 23 0x5380533053205300a2202180216041502141413013902]⟩,⟨2,0x74602865e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x744f1eb94,0x110101011002,[.raw 2 0x35ddd7f 6 0x13702013202]⟩,⟨2,0x47f6800a,0x121001010011,[.raw 2 0x377ddf5 8 0x13302012f020c04]⟩,⟨2,0x4cb5f82a2,0x1001010100112,[.raw 2 0x1f777d7 6 0x13202013702]⟩,⟨2,0x6cfb17754,0x1000110121100,[.raw 2 0x1fd775f 12 0x12f012e012b020c08013302]⟩,⟨2,0x3855f3932,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6715.length) := [(0x38859d18,1,48),(0x6576611e4,2,39),(0x53acea9958,2,54),(0x1fd2fc4166,2,57),(0x68345932b4,3,3),(0x1f25abc658,3,34),(0x14b42ba05c,3,45),(0x6e59e6971e,3,56),(0x527892959e,4,48),(0x21afb2b30,6,47),(0x61e31e5ea2,9,46),(0x435106bd16,10,52),(0x21548d1bc8,12,12),(0x80dfb07088,12,43),(0x14f7023df0,12,46),(0xb40080340,12,49),(0x80c9779c1a,12,52),(0x91e0086ac,13,49),(0x1e53e47f0,14,20),(0x6826c9156,14,46),(0x83311e744,14,47),(0x1b94fc8bae,16,49),(0x1ffa48d86,17,54),(0x54422bfca,17,57),(0x9b71f810,18,24),(0x1349390a74,18,35),(0xa06d04f70,18,46),(0xaa0e2fa8,20,31),(0x996ab132e,20,53),(0x1fb32b279e,21,52),(0xfbf3c334,22,29),(0x230b27334,22,36),(0x130642d10,22,52),(0xacfa94e10,22,54),(0x1c0d28ccfa,24,45),(0x24896feb38,24,49),(0x1eccc43d04,24,52),(0x10192b61ea,24,54),(0x2447f0ced4,24,57),(0x4ffd1eabc,26,49),(0x9f29d1e80,29,29),(0x7a845120,29,33),(0xf6d3548b0,29,43),(0xaedd3352c,29,47),(0x279ff31d64,29,49),(0xc38116fcc,29,53),(0x24a2db5bc,31,47),(0x3f8bcfd30,31,51),(0x2cb333ed4,32,36),(0xe1aba4fa0,32,47),(0xa830117fa,32,52),(0x21a04280,33,39),(0x1fbf01462,33,54),(0x34d8b0fe2a,34,43),(0x24ce83b754,34,48),(0xf60ca81e4,35,53),(0x6e7159cba,36,51),(0x53889bb0,38,52),(0x7908e25f,39,47),(0x107de176e7,43,49),(0x3bb7b5bf47,43,54),(0x17a2e42af0,43,55),(0x267ea5d864,45,48),(0x1d34d48e19,45,49),(0x67734bee9,45,52),(0x1b002b1e37,47,47),(0xd8c0f8770,47,53),(0x29037946be,48,48),(0x3913971e3a,48,49),(0x375a21a38b,48,54),(0x8e78498c5,48,55),(0x57dc5dcd0,48,56),(0x3e676c92ec,49,49),(0x212a8b2d0b,51,52),(0x1fcd67a1dc,51,54),(0x12234b468e,52,56),(0x17f8abaff3,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t6715 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6715

namespace W113Vega13.C00.N6716
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6716
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6716.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xcdb648a7a61a4a50dbae,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x489fcf2fb3513812d1bc,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xe9e28fdaf50fbdec618e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x239edc8b9ab18982dcd6,0x1011011002011,[.raw 2 0x1d75ff5 6 0x13102012b02]⟩,⟨2,0x259f1e0b902b92d8b67a,0x1001010101120,[.raw 2 0x1f7775f 10 0x138020c040133022404]⟩,⟨2,0x14a876e3115d08ddb7b2,0x1001010102110,[.raw 2 0x1f777d7 8 0x138020c04013702]⟩,⟨2,0x9e1e0941adb75006f20,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xc0b23df7826e2c2ed1e0,0x110101012001,[.raw 2 0x35dddfd 8 0x137020138020c04]⟩,⟨2,0xef856de4c2a6b109c0f8,0x1000110121100,[.raw 2 0x1fd775f 12 0x12f012e012b020c08013302]⟩,⟨2,0x5f7c85348e54a7489156,0x110101011002,[.raw 2 0x35ddd7f 6 0x13702013202]⟩,⟨2,0xb80983b4e3c20c576e02,0x111021000011,[.raw 2 0x357dff5 12 0x12c02012f012e012b020c08]⟩,⟨2,0x12d73827f7175e00a1e6,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0xc11718b4db373ff8309c,0x1001010100112,[.raw 2 0x1f777d7 6 0x13202013702]⟩,⟨2,0x38141ac810bc6ffb6dd0,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020133020c04]⟩,⟨2,0x53fa768fc94e3f77aba4,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x134c8d41f12e0cf26a30,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x4a8c344bf29a9a35995c,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020135020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6716.length) := [(0xa6c4972dc0265f041584,2,39),(0x668c1957be78e7920b6ac,6,29),(0xa686d15bcb71c0c28b608,12,43),(0x544bff536fbeccf21bfa4,12,48),(0x33e93566463b0904591c2,12,54),(0x6a8be3a1aeb7f8c093d0,13,48),(0x39c5af732e0d8c16b2a5c,13,49),(0x16c447a5fa32bfe559732,14,49),(0x1ca6ccc40e1084e15c4d0,14,52),(0x479c895c126ff358ef64,15,52),(0x196e8b076e956cc2d1626,17,52),(0x99b66aa915ebdfb0f262,17,54),(0x3263fc05404bed194b3c,18,24),(0x63b6beb88e2c48bfcbac,18,32),(0x47ea7fc0173308acaef8,18,35),(0x49e29629b4720c1629f6,18,46),(0x11fea0746d24dbafa3588,18,49),(0x417c168376662d111df7a,18,51),(0x427c3627684d09e2f150,18,53),(0x1af9bfb025e54efb157be,20,56),(0x49bb12c2d3e245d2c2828,22,36),(0x20c042993dc17a38ac92,22,39),(0x6305ce0862243b85a77c,22,43),(0x2c75d1e5677ee06103b20,22,46),(0x28e4a9b3ba0418232df5a,22,52),(0x12e75aeeafc4a63143438,22,54),(0x48204880814e2e3ded3ac,22,55),(0x12526dea4be192c4523d2,22,56),(0x24e6abce88e4d75158,24,25),(0x26f1531f71c8f9596e1b4,24,35),(0x4793468969eb6a5e3b650,24,36),(0x43f661775637f56bce6,24,39),(0x3243bfb9ff1176bd2919c,24,45),(0x2ed13c517689604e85246,24,49),(0x11bd2facedf5778bdfe76,24,52),(0xc2b731b84d174a7b1e3a,24,54),(0x1e3db5f016fa10fbcd37e,24,56),(0x16b0ae4190f849c809e0,25,55),(0x1d035ee16e7a468d8c100,26,52),(0x138edac6447f5da1c93a,28,55),(0xb3be2df9cfb585fd54,29,29),(0x457f4cb462aca09edbfb0,29,36),(0x11bbfc8e63cddc443f2,29,39),(0x19d1498eb1b8677357424,29,46),(0xe1b18c2814ba10b23fbe,29,56),(0x27bcf5e1ec0f9f29f02b4,32,36),(0x1661c53b25fedf31a22bc,32,43),(0xb5493195d3aeb09c6b54,32,48),(0x49b18400d7b3f305bef10,32,52),(0x28cda11eda853c0732222,32,55),(0x2495f0189571642ef6322,32,56),(0x394087682defb22bc5224,33,36),(0xa31759b8a4944a44cf8,33,39),(0x38b71d6e6f25de6f07a4,35,43),(0x1e60801e8f9753dee6520,35,48),(0xf6d4a94a33c8331d724,38,52),(0x4e9a6bcdf215a79ee9,39,47),(0x1764b73e33f7d2d19f65,40,49),(0x94b0a0013104225cdcb,43,43),(0x6553ad2c957fd61e3e0ac,45,52),(0x1dab1c58a6e79ca748188,45,55),(0x13145309cb71b13e823ba,45,56),(0x167ba07e0fe99cc4d5b73,46,48),(0x3993f69cc4969b4413169,47,47),(0x2fc1fb7dcf70d7b48039a,48,48),(0x400d8acd15ed38bbd51b4,48,49),(0xc1b6ffd7ead9cb0a1a87,48,51),(0x4e8ec39b1e21abdae2af7,48,52),(0x5a22899151cf9b002acc,51,52),(0x3c9a0dae11f848b68629f,51,56),(0xe0374c814f6946ef7e8e,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x95d4b0b8d3fe24b2274c,![1,-2,1,-3,-3,3,4,-1,0,1,1,-1,-1]),(0x12486da24aeba65b2524,![1,0,3,-3,2,2,-3,-2,0,-3,-3,2,-4]),(0xe98e635700e5d41584,![32,-37,-34,33,39,-35,35,-40,37,-36,34,40,-37])]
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
theorem conclusion : AffineWireTree.Solves t6716 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6716

namespace W113Vega13.C00.N6723
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6723
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6723.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xbba6ca6a7cf93100c4f6,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020133020c04]⟩,⟨2,0x1adbfeda19e8e7ea6564,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x69275807b2e409d9e172,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xe3d4f8a32ff0bbc1c902,0x1011011020011,[.raw 2 0x1d75ff5 25 0x53605350534052f052e0220021d0419020d0a0c0f15012b02]⟩,⟨2,0x158e193011a8be31e4bc4,0x110121001110,[.raw 2 0x35ddf57 32 0x4b3a4b344b3001962e4b2b092701260196240a2114201e1f0a1e01fa19012d02]⟩,⟨2,0x14585983b672436039754,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x9cec7cc3e65dbbcbab82,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x6ea2870eb6e7158b76f8,0x1100100111200,[.raw 2 0x17df57f 10 0x12b020c040138020604]⟩,⟨2,0x955c8bada1a9fbfc5d7e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xbd9a360a8c82d4021db4,0x110100121100,[.raw 2 0x35df75f 21 0x536053505340a2b14220620021d020f1911012e02]⟩,⟨2,0x1141f8aa771c7f225b858,0x1000110121100,[.raw 2 0x1fd775f 12 0x12f012e012b020c08013302]⟩,⟨2,0x826561f6d2678f1a90c8,0x1001020110001,[.raw 2 0x1f7f5fd 32 0x12d024b3a4b344b3001962e4b2b092701260196240a2114201e1f0a1e01fa19]⟩,⟨2,0x78ab5e7dd11c81aaaffe,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012b020604]⟩,⟨2,0x308d40dc817e3f9b11de,0x11011020011,[.raw 2 0x3d75ff5 25 0x53a05380534052f052e0220021d0419020d0f13012b020c04]⟩,⟨2,0xa6f8eeeb215d66648246,0x1001010101102,[.raw 2 0x1f7775f 8 0x137020133022404]⟩,⟨2,0x2c2c8628bcdaa51f9142,0x1121001010011,[.raw 2 0x177ddf5 8 0x133020c04012f02]⟩,⟨2,0x11f0fcc7799b42d072e5e,0x121001010011,[.raw 2 0x377ddf5 8 0x13302012f020c04]⟩,⟨2,0x63d755f7f4e8c622a98e,0x1111001020011,[.raw 2 0x157dff5 12 0x133020c04012f012e012b06]⟩,⟨2,0xf2414de21baef776c700,0x10010001112,[.raw 2 0x3df7f57 25 0x13a020a39142d05251e240620061d08130a120411060e3715]⟩,⟨2,0x1f75d60ae04d0d7dd0420,0x10020001111,[.raw 2 0x3dfff55 10 0x13a02012e012b012506]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6723.length) := [(0x15c69f09f7413e565ae86,3,38),(0x380980f4f29a8d954ee14,6,29),(0x130d21340dc4f59a4caf4,13,13),(0x35da5f67baac3d6017a8,13,14),(0x1cc72bf855c97625d7b00,13,46),(0x1e0d5cbf014c917396f3e,13,48),(0xb7a0ad0f43e0403c8bbe,13,53),(0x9085303bf89354ff674,15,53),(0x75a204ed890e0b7241b8,16,17),(0x45f9cf663274a5e6fc104,16,53),(0x368e199c0a03b4873c744,17,34),(0x2295fa8c6b63191aea9c,17,39),(0x20f4539c8b8a7e173674e,17,43),(0xc2c92ffe225e846fb4f8,17,45),(0x51c441ece8d31e414d0c,18,24),(0xe633b2f537ee3089e9c8,18,29),(0x2d534ea517a2aa192c3c,18,38),(0x80d5f6b486bdcc7bc31c,18,45),(0xbc58038c21ff172d1bd0,18,47),(0x2fbd5d4b31d9d606876e,18,56),(0xbc267b18f343f5d525a2,18,57),(0xbac2fe3141c49c4a4098,19,25),(0x7840bdcbd1f34e0fbc6a,19,57),(0x126dd0f403c1eb5230334,20,25),(0x4b1573dd46e648e8b6278,20,57),(0x17d71b975bf277d61be0c,21,29),(0x2a203ad46f8f1cff0e8c,21,39),(0xd2680c0af88d3560f1c8,21,43),(0x3b58868928aabe2ffde44,22,36),(0x1c75135263f40e2de7722,22,46),(0x2ae201c5e3a07f978a524,22,58),(0xde8f98a3d98ec4934a68,23,29),(0x2d9d84f4cb6d466590028,24,35),(0x479d3227126d6cae3b0,24,39),(0x64d23a6d2e7c47a973ee,24,57),(0x54299e6ac9d21559fa50,25,25),(0x7dcaa2ca8ba2eb354f74,25,29),(0x583d0babdd35740a9d70,25,32),(0x5eb1765169cfcf366f880,25,35),(0xab194a5bd1bb7b44a98,25,39),(0x22eec5db9886f891ea338,25,45),(0x33d5539c585bd7c1181fa,25,57),(0x17b2f1740bcdeba02604e,26,57),(0x4009a799c2058933173e,27,39),(0x3eb9d77cdbc1566ee5868,27,58),(0x4ce211dacb1b7b5aa305c,28,36),(0x19857bc5fc46b43abbc8,28,47),(0x2e041df2494c5bde97204,29,29),(0x16e9bb56811a2c05369a,29,39),(0x55891fc2188b90480d6,29,42),(0x199cebf32bb99b903671c,31,34),(0x33a8dc99c4ad8ffb8c230,31,35),(0xa5c2777b5c75a6b6ead8c,32,36),(0x4284c78e367340f48326,32,39),(0xfa68c830e0d4caf721c8,32,43),(0x14e6f2fee95d8ae02ec8,33,39),(0x411a07bc14955974f4e2,35,38),(0x15974221659bcce36b938,36,42),(0x42a29026aed9940dbca5,38,43),(0x85d59d855ec5aa93e7c3,38,58),(0x3899445a8e9de003be1,39,39),(0x365c72232e4545133cd,39,42),(0x86d6e994e55d1d0c689f,39,46),(0x11fecf44e5ac267c2a36,39,56),(0x3999b436fbca4e8e7867,40,46),(0x5fc872c74899153d1ea,40,49),(0x2aad3f99d5229f172b9d,40,52),(0x7ce74984cbec64433b1e,40,58),(0x5d1b64347da591306c8e,42,43),(0x1912fdef792935a1d29f,42,52),(0x565115d18d08b9812cba,42,58),(0x6018807908a32f92e0562,47,47)]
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
theorem conclusion : AffineWireTree.Solves t6723 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6723

namespace W113Vega13.C00.N6724
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6724
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6724.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x29cd1175b71cea5a,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020133020c04]⟩,⟨2,0x1fa3779c10a3bcd6,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x26dc02a951d9418,0x11011000211,[.raw 2 0x3d75ff5 10 0x138020604012b020c04]⟩,⟨2,0xa1a41e5a8b97cee,0x1011011020011,[.raw 2 0x1d75ff5 25 0x53605350534052f052e0220021d0419020d0a0c0f15012b02]⟩,⟨2,0x7d4017e4d2d094e,0x1011011200011,[.raw 2 0x1d75ff5 14 0x13a01380131022402230a012b02]⟩,⟨2,0xaf92b54fb9f10da,0x100100121100,[.raw 2 0x37df75f 25 0x12b02053605350534052f052e0220021d0419020d0a0c0f15]⟩,⟨2,0x7707bdcc91641dc,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x2512a701e3ee80e0,0x210010000111,[.raw 2 0x3df7fd5 10 0x13002013a0131012b06]⟩,⟨2,0xc72e89a8ef7a18,0x110020000111,[.raw 2 0x35fffd5 14 0x13002013a0131012f012e012b0a]⟩,⟨2,0x17b8effc3b27446,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1455dfb096e68774,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0x1b0550e1ab2ae218,0x1001010101102,[.raw 2 0x1f7775f 8 0x137020133022404]⟩,⟨2,0xab94358b6cb3d4a,0x2010010001111,[.raw 2 0x3df7f55 6 0x13502013a02]⟩,⟨2,0x752c728d114b30e,0x1010010001211,[.raw 2 0x1df7f75 12 0x13502013a0138012b020608]⟩,⟨2,0x1029d52d3ae2cdba,0x210010001111,[.raw 2 0x3df7f55 10 0x135012c012b06013a02]⟩,⟨2,0x71b33b0c096c87a,0x110101010012,[.raw 2 0x35dddf7 8 0x133022404013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6724.length) := [(0x188f9c633b6c0c40,1,39),(0x1b0d995f7f56e4128,1,57),(0x50105c8b331a47a,3,41),(0x13b23b993d0d01a6,6,39),(0xe3b11ca7be3a0f26,6,52),(0xa1cd050f4224f2,13,43),(0x32e268dda8ec98e4,13,46),(0x422b0eceeae5eb4e,13,53),(0x3cdce453ba21a28a,14,46),(0x18d59f5f92df7940,14,52),(0x211d4e8d66b2176,15,43),(0x2cd72850423a0bf6,15,53),(0x5c9b8ccdcc087a4,17,39),(0x4f9c176214ef758a,17,43),(0x3aa64a2beba20c0,18,29),(0x292d523c7214cc90,18,34),(0x3c1f2475c4036268,20,36),(0x243c2324f8063038,20,57),(0x16a16731d97e93dc,21,43),(0x48c9686d0056d21c,24,35),(0x63b80e9f4f1533b2,24,53),(0x14763e7eacb403d6,24,56),(0x11ef27d71c0b4bec,25,25),(0xa99a67a6f2077bd8,25,36),(0x6dcf0536250457c,25,39),(0xaf1f98d0b6b49b48,25,43),(0x14839e738b0e892e,25,46),(0x7a463fe6eca8d094,25,47),(0x218bb08de6ccc69a,25,48),(0x424b864c005a5c02,25,53),(0x46b2a6d6299c0564,25,55),(0x2dd1de1a834773d8,25,56),(0x81cfbb32cdd5cb24,25,57),(0x121445c31ac80962,26,53),(0x136db5069fc9c918,29,29),(0x15f3d1c3321e98604,29,36),(0x1ce4ea555682980,29,39),(0x183670f5e2e79ba8,31,34),(0x9f52e3eb51e3cd7c,31,35),(0xe8796edd144b506,31,45),(0x24e2a69dc2e82ee4,31,47),(0x6cb0fd12a99dc638,31,53),(0x1d689b61d5f5840,32,39),(0x13c7866ec25fe1cc,32,43),(0x3d2275df69284286,32,46),(0x208b930eee523384,32,49),(0x206023fde5969a8,33,39),(0x3322458114a16f0,33,52),(0x11fd33af7e8a28d2a,35,43),(0x1d1800b37940d3ea8,35,44),(0x190bdabeafd41e04a,35,46),(0x124933417892afde,35,55),(0x80dd7e1e4cf3a6,36,39),(0x13f2ec69b3518541,38,43),(0x4ce970d1b922f15,38,53),(0xf29fd97ddac615,38,56),(0x8bca1d8cd8fd3f3,39,53),(0x118e05a99c74d07a,39,56),(0x52d3cdb4443af7e,40,49),(0x2d8a240909b6885,40,56),(0x674c08b09c0b2da,41,49),(0x38c8f2747ddc222,41,56),(0x3aba0c78ff6558f5,44,52),(0xc826e1bbf795c68d,46,46),(0x36805a5cecc0b8216,46,51),(0x56910a9e54b452f0,46,53),(0x5eff1f929409f7be,47,47),(0x60ec50be3379dbc5,47,49),(0x10f003dd176f2812d,47,56),(0x15b7c38bd9b498058,48,48),(0x7958f5956b5bb062,48,52),(0x7f43ba18bda7aa82,51,52),(0x7db0be002272e985,52,56),(0x609f8fd4a9bb25a2,52,57),(0x23b8b855266453a1,53,53),(0x1cb79e9a2c85334f,56,58)]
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
theorem conclusion : AffineWireTree.Solves t6724 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6724

namespace W113Vega13.C00.N6725
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6725
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6725.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2dd8e,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020133020c04]⟩,⟨2,31410,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012b020604]⟩,⟨2,0x2e583,0x110121001110,[.raw 2 0x35ddf57 31 0xa3905380a350f3414300a2f232e192b0227142404200a1f14063c1b012d02]⟩,⟨2,0x39e17,0x11010000211,[.raw 2 0x3d77ff5 10 0x13802012b020c020606]⟩,⟨2,32283,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x194ef,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,28643,0x1011011000211,[.raw 2 0x1d75ff5 8 0x136020604012b02]⟩,⟨2,4231,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,24160,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,49876,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020139020204]⟩,⟨2,92756,0x1001020110001,[.raw 2 0x1f7f5fd 31 0x12d020a3905380a350f3414300a2f232e192b0227142404200a1f14063c1b]⟩,⟨2,18282,0x1121001010011,[.raw 2 0x177ddf5 8 0x133020c04012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6725.length) := [(169,0,0),(2048,0,1),(2059,0,2),(2748,0,3),(485,0,4),(3582,0,5),(3056,0,6),(3473,0,7),(1745,0,8),(2437,0,9),(3299,0,10),(2434,0,11),(2824,0,12),(0x556bc,0,53),(1674,1,1),(2875,1,2),(1936,1,3),(3537,1,4),(1484,1,5),(1998,1,6),(1789,1,7),(2337,1,8),(2953,1,9),(965,1,10),(2102,1,11),(3124,1,12),(0x1a5456,1,52),(949,2,2),(2645,2,3),(3888,2,4),(2800,2,5),(1847,2,6),(2166,2,7),(1395,2,8),(1820,2,9),(1638,2,10),(1835,2,11),(2037,2,12),(520,3,3),(2367,3,4),(1537,3,5),(2540,3,6),(1911,3,7),(2990,3,8),(1533,3,9),(2301,3,10),(2600,3,11),(3052,3,12),(40771,3,55),(293,4,4),(1784,4,5),(2413,4,6),(2564,4,7),(3110,4,8),(4355,4,9),(1582,4,10),(2693,4,11),(3775,4,12),(957,5,5),(1913,5,6),(1674,5,7),(3309,5,8),(1172,5,9),(3057,5,10),(2894,5,11),(1109,5,12),(1206,6,6),(2241,6,7),(2196,6,8),(2782,6,9),(2431,6,10),(2210,6,11),(1934,6,12),(0x1e7fa3,6,34),(0x33bf1,6,39),(49630,6,45),(0x1bc953,6,48),(936,7,7),(2680,7,8),(1835,7,9),(2308,7,10),(2569,7,11),(2093,7,12),(636,8,8),(1904,8,9),(2997,8,10),(1258,8,11),(1117,8,12),(1011,9,9),(1185,9,10),(1728,9,11),(4350,9,12),(1585,10,10),(2033,10,11),(1555,10,12),(1385,11,11),(2114,11,12),(913,12,12),(0x4303dc,12,43),(0x19e65b,12,46),(0x210e58,12,57),(0x1f7aa,13,53),(0x8d5aa,14,53),(82622,15,53),(0x4afad,16,53),(0x340c4,17,48),(12014,18,39),(74766,18,47),(0x1ec85,18,56),(0x372e6,18,57),(16147,19,39),(0x2194f,19,53),(0x24b65,22,53),(0x3fa29,24,35),(0x269e4,24,53),(0x2b41f,25,56),(77083,27,53),(0x282d5,29,36),(0xe0167,29,46),(43452,29,47),(0x290fd,29,48),(769,31,39),(63350,31,53),(0xb6d55,32,36),(0x6866e,32,57),(0x22278,33,48),(0x21e8bb,34,43),(0x65a91,34,46),(0x31dedb,34,56),(0x75f8b8,35,36),(92563,35,39),(0x316686,35,43),(0x8d877,35,45),(0x3b1b72,35,46),(29225,35,48),(0xfb867,35,56),(0x18ece,35,57),(80887,36,39),(0x261234,36,43),(0x41a60,36,52),(0x1337f4,36,53),(0x22f3e3,36,56),(49,39,39),(36534,39,43),(53585,39,48),(29348,39,55),(9306,40,53),(54218,42,57),(65905,43,43),(0x2db09,43,47),(0xd59bf,44,56),(0xceed9,45,53),(0x1e3d89,45,55),(46052,45,56),(0x5f241,47,57),(0xad616,48,51),(38643,48,56),(0xb7658,48,57),(3724,49,55),(0x9c18b,52,57),(0x1a4126,55,56),(0x189339,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(784,![35,-15,-2,16,-27,-11,2,-9,40,12,-2,3,-5]),(509,![25,-40,-21,6,-33,22,8,5,19,-23,36,-7,-25]),(410,![8,-3,24,-33,-14,-28,6,-15,40,-15,1,13,20]),(1741,![11,3,19,7,-15,-23,-12,-3,-1,38,10,20,-40]),(2160,![30,2,-20,5,40,-29,2,-18,-3,-18,6,0,-13]),(235,![25,-19,-8,10,-23,-16,11,5,-1,1,7,40,-9]),(3594,![1,4,10,-4,-9,-15,4,-11,40,-6,7,-8,-2]),(347,![22,2,-26,7,21,-37,20,-4,0,40,-11,-20,33])]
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
theorem conclusion : AffineWireTree.Solves t6725 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6725

namespace W113Vega13.C00.N6728
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6728
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6728.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x28dde243175c0ae16514,0x210010000111,[.raw 2 0x3df7fd5 10 0x1300201380134013206]⟩,⟨2,0x1c3ec617ebb476702f16,0x110020000111,[.raw 2 0x35fffd5 28 0x130027d387d344b2f7d2e03270226141e321932184617141403a917]⟩,⟨2,0x1d1111b677b73eb5bc98,0x1020110101100,[.raw 2 0x1fd775f 10 0x1380136012f06013302]⟩,⟨2,0xdb03e3c9e187cdfc332,0x1000110121100,[.raw 2 0x1fd775f 19 0x538053505300a240220021906180f0f013302]⟩,⟨2,0xf47b26177d7f51c3b26,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1380136012c06012b02]⟩,⟨2,0x27e79d3c334d96c7ba0,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201380136012c06]⟩,⟨2,0x68e5e587e5866039304,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,0x5518b4ccdb288b31014,0x100100121100,[.raw 2 0x37df75f 23 0x12b02053905350534052f052e021d04190215020d0f13]⟩,⟨2,0x519f191363f66eeab7e,0x211011000011,[.raw 2 0x3d75ff5 13 0x12c02013901380132012b0209]⟩,⟨2,0x38e37cb9f39c333d08e,0x1200100111100,[.raw 2 0x1fdf55f 13 0x13901380132012b0209012c02]⟩,⟨2,0x1608c7ac126e8539d30a,0x1001010101102,[.raw 2 0x1f7775f 19 0x137020538053505300a240220061d02190f0f]⟩,⟨2,0x490db17bddbec520df6,0x1002010100111,[.raw 2 0x1ff77d5 6 0x13202013402]⟩,⟨2,0x751800410884d4e5f8,0x1101021010011,[.raw 2 0x177ddf5 27 0x5390a3805340a3337305f2e0a2d232b02271012080d5517012f02]⟩,⟨2,0x1d0f1e3f9189bd7137e,0x112101011000,[.raw 2 0x35ddd7f 6 0x13402013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6728.length) := [(0x875147d177f540e1db2,13,48),(0xf55d7a4255c49ae2bc0,13,53),(0x2311b1ac61ba77d1f6e8,14,46),(0x19e659b17c6a962debe0,14,48),(0xc35fb36db71bf57d03e,16,53),(0x31266f16a50f11559a4,17,39),(0x24c389009dab467663b6,17,43),(0x97faf8a3c6045e4e63a,17,56),(0x124c666e2f1312958698,18,18),(0x1c27cef0c310741291c,18,19),(0xf029c22c452f3a070,19,19),(0x1400d19f4f287e752792,19,43),(0x984101f8082ecd72a88,19,56),(0x36f4e48788e911c204a,19,58),(0xb848b009d92fb809e80,20,25),(0x61bb3011e763364ae0ea,20,43),(0x249f618642bf8cbf4840,21,24),(0x2c3b1a585f62f3a36008,21,36),(0x530fed57be4bf897dec,21,39),(0x9ac5b59ae400b941d4e,21,45),(0xd9470ee5c4c53bfddce,21,47),(0xd74417fbbf5e88e2542,21,49),(0x25b706f8de7063d7224,21,52),(0x4ad3ec4b9268deb1dc96,21,56),(0x3ed15d5bb83b4cd663f8,22,36),(0x64cd4da14fd149667d4,23,25),(0x3639bbff8756e8bc6898,23,29),(0xb0e0d4d366219cdf5b2,23,47),(0x13ea0bf1993486be6a64,23,55),(0x2724bb2c2f23fb8b4a8a,23,58),(0x15fc6ffd0b2f04be8c74,24,25),(0x80216de004e0a1851bc,24,32),(0x40bc9245765aa0f5b4,24,33),(0x2f6bc9ecb8512fab46ec,25,45),(0x2bf7974808cceb6ec120,25,55),(0x34b6c07a8cccf957093a,25,58),(0x70a6d7f3f6d93983664c,26,53),(0x2a7bac27be137fdbd556,26,58),(0x2dd290341708be2387f8,27,58),(0x32b3c41cc7cae9d0b946,28,45),(0x2e63c820ee19f5a066a8,29,29),(0x2054f15fc35cbd017af4,29,36),(0x5482cd4480bc15c4604,29,39),(0x4c99308734edc55107cc,29,44),(0x1f28bf0631a1b493204e,29,49),(0xae9c67fe6821e01da58,31,45),(0x28997cebb38aa012a878,31,58),(0xa7ac46f93cca91f6c2,32,39),(0x148539c0aaa6483bcacc,33,46),(0x38013e4107e19835271e,33,56),(0x3ee63dfed3e7c472fa42,33,58),(0x5e02d0ebd8f80ed721a,35,39),(0x2144962820a1f40c276,38,46),(0x76f60521f384d9699d0,38,58),(0x3e57ed93be54806739f,39,43),(0xcb4f2c09e84fc3778f7,39,53),(0x7c013c4821c639a8340,39,54),(0x9702ae224dc81ca33fd,39,55),(0x2aab0402797506d730,39,58),(0x64206a85bf8e8c2cc,40,45),(0x749293db3fd900cbae,40,47),(0xec47664270f50e6caa1,40,53),(0x20f89fef3b37e21b7b7,40,55),(0x13b889a2e8b3ea0caa7,40,58),(0x3a8de4215eeac82cafd,41,53),(0xb24259c1488a520cdd,41,58),(0xd1b1509373f6a551ff,42,45),(0x276b81890c4f97e65e8,42,58),(0x68ad37e2e3f4450f1209,43,57),(0xd8e2335b906968e71b,44,54),(0x116cb2cd86e6e411bb83,45,45),(0x4064eed73bdc992eac21,45,48),(0x89e8afb2da32052ec59d,46,54),(0x3eeed9801a2971cce273,47,47),(0xaf609e35c546fd5bd478,48,48),(0x6f12bc2d60bcb9dd21a,48,51),(0x301e70c48ce98139673e,48,52),(0x6ee3ce3f56de1c1ad31,49,55)]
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
theorem conclusion : AffineWireTree.Solves t6728 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6728

namespace W113Vega13.C00.N6730
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6730
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6730.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x81b7ea0,0x210010000111,[.raw 2 0x3df7fd5 8 0x130020138020904]⟩,⟨2,0xaf73e46,0x110020000111,[.raw 2 0x35fffd5 28 0x130027d387d344b2f7d2e03270226141e321932184617141403a917]⟩,⟨2,0x1241191,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x11c205b,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x711d5a1,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,0x663844e,0x1001010101102,[.raw 2 0x1f7775f 19 0x137020538053505300a240220061d02190f0f]⟩,⟨2,0xf4d8d0,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020133020c04]⟩,⟨2,0x4a45549,0x10210101100,[.raw 2 0x3df775f 8 0x12f02013a020104]⟩,⟨2,0x2ad53b,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f0201380133013206]⟩,⟨2,0x5103277,0x1101021010011,[.raw 2 0x177ddf5 27 0x5390a3805340a3337305f2e0a2d232b02271012080d5517012f02]⟩,⟨2,0x66e4e33,0x1020010101110,[.raw 2 0x1ff7757 10 0x13b02013a0133012f06]⟩,⟨2,0x2dd7a99,0x110101010012,[.raw 2 0x35dddf7 19 0x538053505300a240220061d02190f0f013702]⟩,⟨2,0x2de1333,0x1121001010011,[.raw 2 0x177ddf5 8 0x133020c04012f02]⟩,⟨2,0x6f3b3,0x121101010001,[.raw 2 0x375ddfd 10 0x13a0133012f06013b02]⟩,⟨2,0x1cd7bc2,0x112101011000,[.raw 2 0x35ddd7f 6 0x13402013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6730.length) := [(0x1d278,0,0),(0x3a54e,0,1),(0x3a5f8,0,2),(0x3a780,0,3),(0x3a783,0,4),(0x39f7f,0,5),(0x3a2bf,0,6),(0x3a141,0,7),(0x3a4b6,0,8),(0x3a6a3,0,9),(0x3a874,0,10),(0x3a4bf,0,11),(0x3a97e,0,12),(0x738caaaa,0,46),(0x1d2c7,1,1),(0x3a4f2,1,2),(0x3a30e,1,3),(0x3a2e9,1,4),(0x3a729,1,5),(0x3a603,1,6),(0x3a8a7,1,7),(0x3a58c,1,8),(0x3a495,1,9),(0x3a456,1,10),(0x3a431,1,11),(0x3a266,1,12),(0x5d8b0ca,1,58),(0x1d218,2,2),(0x3a334,2,3),(0x3a32e,2,4),(0x3a837,2,5),(0x3a63b,2,6),(0x3a7e5,2,7),(0x3a5c3,2,8),(0x3a4c8,2,9),(0x3a3b2,2,10),(0x3a4a5,2,11),(0x3a1ee,2,12),(0x3a1226f8,2,49),(0x1d38f,3,3),(0x3a6aa,3,4),(0x3a589,3,5),(0x3a4ff,3,6),(0x3a27f,3,7),(0x3a521,3,8),(0x3a63e,3,9),(0x3a4c8,3,10),(0x3a5fb,3,11),(0x3a4ac,3,12),(0x1d207,4,4),(0x3a7b9,4,5),(0x3a578,4,6),(0x3a57d,4,7),(0x3a42d,4,8),(0x3a602,4,9),(0x3a3dd,4,10),(0x3a554,4,11),(0x3a3cc,4,12),(0x1d112,5,5),(0x3a470,5,6),(0x3a442,5,7),(0x3a73d,5,8),(0x3a382,5,9),(0x3a649,5,10),(0x3a2c4,5,11),(0x3a929,5,12),(0x1d252,6,6),(0x3a492,6,7),(0x3a65b,6,8),(0x3a556,6,9),(0x3a56f,6,10),(0x3a44a,6,11),(0x3a6e1,6,12),(0x3caaf1b,6,39),(0x21b7f4e8,6,43),(0x2136c359,6,44),(0x46c92cfb,6,45),(0xa08422fc,6,49),(0x1d27c,7,7),(0x3a58c,7,8),(0x3a417,7,9),(0x3a44f,7,10),(0x3a4cc,7,11),(0x3a843,7,12),(0x1d1f4,8,8),(0x3a3b6,8,9),(0x3a31c,8,10),(0x3a6f9,8,11),(0x3a4f1,8,12),(0x1d23c,9,9),(0x3a5c3,9,10),(0x3a6b6,9,11),(0x3a4aa,9,12),(0x1d259,10,10),(0x3a867,10,11),(0x3a2e8,10,12),(0x1d1a8,11,11),(0x3a543,11,12),(0x1cf5e,12,12),(0x200c7b43,14,43),(0xde1a4b,21,39),(0x2ccb170,21,52),(0x3f0d942,24,25),(0x5147b4d,24,29),(0xb9ff34,25,39),(0x85254b1,25,43),(0x102c13d2,25,53),(0xce957a4,25,56),(0xa7662d,25,58),(0xd816b9,29,39),(0xc81621c,29,46),(0x354349c1,29,48),(0x12745c6c,29,52),(0xd0d4861,29,53),(0x492f76c9,29,56),(0x17ea6c6,32,39),(0x2679f8a6,32,43),(0x18ad1acf,32,46),(0x1c427de,32,49),(0x50c253d,33,45),(0xd39e30b,33,46),(0x90737f4,33,52),(0x80540c51,35,36),(0x28632e1,35,43),(0x68f08c81,35,46),(0x3b3844b,36,47),(0xa97e4bdd,36,53),(0x2cf042a,38,43),(0x6b5b76d,39,53),(0x6628493,43,45),(0x23f96ecf,43,48),(0x38e303cb,43,53),(0x43ee0258,43,55),(0x6eb3e413,43,56),(0x919ea8a,44,54),(0x8886db0,44,55),(0x273fd154,45,46),(0x48814f57,45,53),(0x9419fd,45,55),(0x843b1bf,46,53),(0x2c34f87a,46,54),(0x1f6bb935,46,55),(0x8fdece9,46,57),(0x469ab1b,46,58),(0x1838d82b,47,47),(0xcdc8d93,47,48),(0x19d8c50c,48,49),(0x26aba10,48,51),(0x94200850,48,53),(0x59f27ef,48,55),(0x2c4e9100,49,54),(0x2550540f,49,58),(0x3d796e4,50,52),(0x642ddce1,52,53),(0x9f9614d,52,54),(0x925b0661,53,56),(0x31538a64,53,59),(0x9d20d857,55,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x17bc4f,![40,-26,-22,23,3,7,-9,-10,-7,10,8,-5,-14]),(0x5791c,![8,1,8,-19,2,-22,-5,14,-8,-7,14,26,-40]),(0x50f3e,![31,-24,-22,1,-14,35,17,25,-24,-8,-14,12,-40]),(0x4bb4d,![21,3,-14,-10,-16,21,-17,-20,37,40,-16,-11,-3]),(0x7786d,![14,29,10,-26,-9,-10,-4,-14,-6,-7,-9,40,-9]),(0x76bb1,![1,-33,-13,17,12,12,20,24,-40,-21,6,3,-16]),(0x6eb89,![38,-21,-21,23,15,-24,-9,-40,-6,25,17,19,-1]),(0xda73f,![14,-9,-19,-3,1,-12,2,24,39,2,23,-33,-40]),(0x192140,![15,22,12,-36,-16,-27,-5,12,-21,-11,20,40,-30])]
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
theorem conclusion : AffineWireTree.Solves t6730 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6730

namespace W113Vega13.C00.N6731
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6731
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6731.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x1708e36b46fed274b37428,0x110101011002,[.raw 2 0x35ddd7f 14 0x13b013801350133012f0a013202]⟩,⟨2,0xadb1e5408686f6f89d24c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x17c46d1641867732a02960,0x210010000111,[.raw 2 0x3df7fd5 8 0x130020138020904]⟩,⟨2,0xee200cf58f21feb0ad84c,0x110020000111,[.raw 2 0x35fffd5 28 0x130027d387d344b2f7d2e03270226141e321932184617141403a917]⟩,⟨2,0x12a886530d5c94dc735c98,0x100100112100,[.raw 2 0x37df5df 6 0x12b02013102]⟩,⟨2,0x9787a3203928a5440287c,0x1010210101100,[.raw 2 0x1df775f 10 0x12f020c04013b020104]⟩,⟨2,0x569f772de7d7d83a05268,0x1001010100112,[.raw 2 0x1f777d7 14 0x13202013b013801350133012f0a]⟩,⟨2,0x86f54c0b986358bf2a1c4,0x111001020011,[.raw 2 0x357dff5 19 0x133020538053505300a240220021906180f0f]⟩,⟨2,0x3463ef6534ea50e780360,0x1101021010011,[.raw 2 0x177ddf5 27 0x53b0538053505331430282e052d142b01270612060d2817012f02]⟩,⟨2,0x8314a90736d97a13452dc,0x10210101100,[.raw 2 0x3df775f 8 0x12f02013a020104]⟩,⟨2,0x49f931247a7364acf1238,0x121001010011,[.raw 2 0x377ddf5 8 0x13302012f020c04]⟩,⟨2,0x10ba95726d11ec46d4c04,0x1000110121100,[.raw 2 0x1fd775f 19 0x538053505300a240220021906180f0f013302]⟩,⟨2,0x394326e7dcef6419a2a4c,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020133020c04]⟩,⟨2,0x27f987af8cd7347c15564,0x10120101100,[.raw 2 0x3ddf75f 27 0x12f02053b0538053505331430282e052d142b01270612060d2817]⟩,⟨2,0xa2646479edc35acb4aecc,0x101201010001,[.raw 2 0x377ddfd 17 0x13b0205350a2402200219041402100f0d]⟩,⟨2,0x1d5ce4c350e1fcd165018,0x101201010011,[.raw 2 0x377ddf5 10 0x13b020104012f020c04]⟩,⟨2,0x921fbc8daeff102d03704,0x110100121100,[.raw 2 0x35df75f 23 0x5390533052f0a2b0a220420021d0216020f1913012e02]⟩,⟨2,0x1ff312cde0b625ed2ef34,0x1101001210001,[.raw 2 0x177ddfd 10 0x13a022304012f020104]⟩,⟨2,0x3ae72b8b4cae88de45110,0x10110201110,[.raw 2 0x3dd7f57 10 0x12f020104013a022304]⟩,⟨2,0xe44b5fc8ea7bbf40f99fc,0x1001010101102,[.raw 2 0x1f7775f 19 0x137020538053505300a240220061d02190f0f]⟩,⟨2,0xa20a049db70eeb13b49d4,0x1010020001111,[.raw 2 0x1dfff55 27 0x135024b3b193832344b30322f322b01290327012632190a186417]⟩,⟨2,0xe423dff1b0c003709612c,0x1001021010011,[.raw 2 0x1f7ddf5 27 0x12e0203903003902f03db2b132810271e1e1e1b1e161e0f07b613]⟩,⟨2,0x4bdd75ed5ee08ffdc0e28,0x1001011020011,[.raw 2 0x1f75ff5 23 0x12e0205390533052f0a2b0a220420021d0216020f1913]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6731.length) := [(0x485027bf7f0778046d33a,1,39),(0x1692339099661c700cb5e,2,39),(0x11391c58e53dc8b663d60,3,38),(0x73d804498f9d1f3f887a0,3,40),(0xf066156a4575d86527a54,13,48),(0x25eed59a9b570ea2ba3434,13,53),(0x10e4cc0bccac489af5bda0,13,59),(0x3653a9f8526c9baf59b22c,15,53),(0x347141336f0d75741dd28,16,36),(0x3ba6fdaa9a603419935e90,16,56),(0x4793736641de99de674b0,17,17),(0x11bba4bfb94a2291761860,18,43),(0xa483f98d0ed39701a7010,19,56),(0x1dacfe44bf0c36d05a0340,21,25),(0x2a813c682729b219444fa0,21,43),(0x92ff20c484330f36ac5e8,22,55),(0x14604349fd41f9b553aaf8,22,59),(0x8176156e9f998e5173ae8,23,35),(0x22b274e5bbef87184c1010,23,52),(0x32a2c72a59f03cb01d1e8,24,25),(0x45e90137a979983dded590,24,35),(0x134b4d6ff71933d55c9128,25,25),(0x3542d89c41ab36edfd608,25,26),(0xce49e21026071cd6dc110,25,27),(0xfb03e57a596bad46e9a58,25,30),(0x19fdd1bc66015589109bc,25,38),(0x6fe800395312292285f4,25,42),(0x127f78d7162e5f2961e474,25,55),(0xdd59e76888f44ca50d330,26,49),(0xf0113709b6f1b9293ae94,26,56),(0x15ee2bd50e57655019bc0,27,35),(0x1b66c64bd0b1c19004a4a8,29,29),(0x49d1b465e1e37929e920,29,39),(0x50897575f077457061eea4,29,49),(0x2838a0a9034866854114dc,29,56),(0x78a2b2806417f870d8d64,30,46),(0x1aaa164314a2ca502c587c,30,53),(0x1184d8c88aa087cafaa28,31,48),(0xd92cb1a763bfd5b691e74,31,51),(0x181dde0f597c7e3a6b4340,31,52),(0x2376ecf6e4a8c821296b94,31,53),(0x81acbebdae1342d443348,32,39),(0x5f03e7a032eeb13b4d13b0,32,59),(0x1914ccb74ae37ceeb958c,33,39),(0x1015e23457a6a6f5de91e0,33,43),(0x5d12164532bea9f28e8ac,33,56),(0x148d2a1b3ac2614a64318,35,42),(0x4c7679a79fb0fc930430c,36,39),(0x35624d36d1f66045718b6,38,43),(0x1ef3e8a4dcfafad3a2224,38,46),(0xcb63d7022955146f09c8,38,47),(0x3d06363523a66a094399a,38,53),(0x1d6ab8b2bbd1787ebdb7e,38,59),(0x39e5e9f1cb8f8abe2ea3,39,39),(0x521830305b0be56acc4d,39,43),(0x2ae154c12f5086f59885f,39,47),(0x4791fd5e225edf74121f1,39,48),(0x335aedaf2e2b2c33aa526,39,50),(0x12de33ed04a4158f8e3d48,39,54),(0xe9eed59f62617d44d5ba,40,43),(0x8e424aefe29d7c02b7de,40,52),(0x6e8000888f668d6d1e128,40,53),(0x3c191aa403027a69fbc32,41,47),(0x5b61a5023c17a2795aa22,41,53),(0xe7ebc68b147ee702eea8c,41,59),(0x7832fba1e3920e612ee9a,44,44),(0xab1cff08cc958b2981119a,47,47),(0xa4784eef9966f45d7275e2,48,48),(0x2947ca8f3dc51ac9c86dea,57,59)]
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
theorem conclusion : AffineWireTree.Solves t6731 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6731

namespace W113Vega13.C00.N6732
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6732
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6732.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x5c4be94843e1e854b40ece,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x273ff3642ae3f3c338458a,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x91965916f06d8cf0997a,0x100200111100,[.raw 2 0x37ff55f 14 0x12b020139013601340224020c0a]⟩,⟨2,0x1ed29251fadb3e11e4afac,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b020a39053505310a2f05251423061d02190215280c1915]⟩,⟨2,0xb699dbcab3c11f5c6f022e,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,0x1687e7923af7e85ae60d2e,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020133020c04]⟩,⟨2,0x1ebdacaa38ebd413f108f8,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013302]⟩,⟨2,0x58d0a5b577fd7d7366db0a,0x110121001110,[.raw 2 0x35ddf57 27 0x5390a350f340f30052f0f2e0f2b01271424022114061917012d02]⟩,⟨2,0x2a29e4c89e19977216be22,0x1100100121100,[.raw 2 0x17df75f 12 0x12b020c040133012f012e06]⟩,⟨2,0x98d04df122020646dc2c4c,0x1000110121100,[.raw 2 0x1fd775f 19 0x538053505300a240220021906180f0f013302]⟩,⟨2,0x489906bb29f54edefbe876,0x210010000111,[.raw 2 0x3df7fd5 10 0x1300201380134013206]⟩,⟨2,0x70dc633a3032a103070cf0,0x110020000111,[.raw 2 0x35fffd5 28 0x130027d387d344b2f7d2e03270226141e321932184617141403a917]⟩,⟨2,0x5a545210eb95877801a56c,0x1012010000111,[.raw 2 0x1df7fd5 15 0x136020139013802340132012b020b]⟩,⟨2,0x9e1cd158c79767b051f2fa,0x1001010101102,[.raw 2 0x1f7775f 19 0x137020538053505300a240220061d02190f0f]⟩,⟨2,0x170170fbe572da24ee4a72,0x1011211000011,[.raw 2 0x1d75ff5 14 0x139013601340224020c0a012b02]⟩,⟨2,0x31d4a1bab2c90eaa2064c0,0x1001020110001,[.raw 2 0x1f7f5fd 27 0x12d0205390a350f340f30052f0f2e0f2b01271424022114061917]⟩,⟨2,0x10f1f7911c859447ab3070,0x1000120111100,[.raw 2 0x1fdf55f 19 0x538053505300a240220021906180f0f012c02]⟩,⟨2,0x1fd667f2a3a470ff03eec8,0x110101010012,[.raw 2 0x35dddf7 19 0x538053505300a240220061d02190f0f013702]⟩,⟨2,0x82b6b35ae697e7ed226e42,0x1010010002111,[.raw 2 0x1df7fd5 15 0x135020139013802340132012b020b]⟩,⟨2,0xb8219ab07fa576f274aef6,0x121001010011,[.raw 2 0x377ddf5 8 0x13302012f020c04]⟩,⟨2,0x22e7b290a041ee0663a2b2,0x111001020011,[.raw 2 0x357dff5 19 0x133020538053505300a240220021906180f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6732.length) := [(0x1c15b9bc38ec5189fe4b86,2,39),(0x4260de714cb217334c0de2,13,46),(0x1746a9c55aebe5a3160a142,13,48),(0x40e1af1b216e32e38fd3f0,14,16),(0x11cccdf57431fbb9879cde,14,39),(0x1a33b5192c38535744fb2ce,15,43),(0xc2b899ddb2ef5ffc4c718c,15,53),(0x5da5864de29d0a0a506700,16,32),(0x221f250df75c996e71f42cc,16,53),(0x5b48a694db5803d51533a8,17,24),(0x1461cdd30367a22bc14878,17,39),(0xb3b150b9c0c29a2feec070,17,56),(0x9b0520f355f67f990aa9c8,18,25),(0x4397146911522aaf71ebf8,20,21),(0x3d134ed0e16d53443e5bb0,20,32),(0x97a2c143a354b69f9da372,20,55),(0x2c29b18a9e4c2039868e560,20,57),(0x12b2f7a2a13c025f44afc3e,21,57),(0x2393bccacf810f6d2365d4,22,24),(0x47a1a7cb7caf81f263bd14,22,25),(0xe3aba98a1e23390e7ebf2a,22,46),(0x7a3406f1fad9601c87d190,23,35),(0x45c8b41b12fe42b0ee93be,23,52),(0x203fe45f17416a362a8c84,24,24),(0xc313e587f86bad057e45e,24,45),(0x334d419fa474cbeed6682c,25,29),(0x59805cdbd2cf35ef42da36,25,45),(0x8b8a218482077097d300e8,25,55),(0x1cfd681db6a2e8ff5a99c,26,26),(0x2187cb15b58a99ee831aec,26,45),(0x2a26cfd784121d57e79372a,26,53),(0x4e8c8b3ca5949e6013b34,27,39),(0xf6c5c4b4c84fc9c65a026a,28,56),(0x136af997a6d26d1ee01b3c4,29,29),(0x1e13bc62e1593a3e03e62a,29,40),(0x2c03a76b9eeddc7e08f78,30,53),(0x7a741fb4d357dc30220a74,31,48),(0x9408f6071f0b68001927ce,31,53),(0x55ff37d8be2a116a96896,32,39),(0x1707233074e9845f04a66a0,32,47),(0x140be9feeebcb49bcfcf60,33,39),(0x90c6a09ecd84f269e01fe2,33,53),(0xe14f0bb64daf138cfc83cc,33,56),(0xefba3d294d7a3661a166,36,38),(0x2d01e00e4962ae4e49b856,36,39),(0xb6ade3501271c3fe90a86,36,40),(0x5903bc8548cf4782c6aefa,36,42),(0x2e5772d4de4ef47db7d65,38,43),(0x30a4ff7bd561e17326213b,38,45),(0x2c97f3865614494e9002eb,38,56),(0x2bc2241ba7ef67b3435c4e,38,57),(0x9a6bb923f3015da619fe,39,39),(0x79896b646b9d71a3ec84,39,42),(0x36998895975d75e2e6f8fd,39,54),(0xa02d89f5be26b69576060,39,57),(0x248464d7c4929cb67d575a,40,43),(0x155b0bda66f01df0d357,40,45),(0xd6c0cfa80c9dbedec2207,40,46),(0x7a971f95b404fcb333beb,40,47),(0x2d845c2536720598834be9,40,52),(0x9e3038ba342b845bbd6649,40,53),(0x3b01566169b339dfa44dac,40,57),(0x12f47e12147e18f7a04b5c,41,45),(0xcc0e50dff1639876c4b2,41,52),(0x1bd23ba84799835a92f9ce,41,57),(0x9911ee189dc4071780502,42,43),(0xa0d545e6607603506d2cd,42,47),(0x13079905d69e71453ad99d,42,52),(0x5f196a28077159af759045,42,53),(0xcfa72f87ff705099bae9a,42,56),(0x282ba9d73325998fb6243c6,47,47)]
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
theorem conclusion : AffineWireTree.Solves t6732 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6732

namespace W113Vega13.C00.N6734
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6734
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6734.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0xb573a0042fd3cc8,0x11010000211,[.raw 2 0x3d77ff5 10 0x13802012b020c020606]⟩,⟨2,0x2e8331327500534,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020133020c04]⟩,⟨2,0x51c3fbd540359b8,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x1a244079bf72e04,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1c260765e354cd0,0x1001010121001,[.raw 2 0x1f7777d 12 0x131012d012b060137020204]⟩,⟨2,0x8faf39c659943c0,0x110121001110,[.raw 2 0x35ddf57 29 0x14371435143414300f2f372e232b03270820181f021e02186419012d02]⟩,⟨2,0x29709083932d1cc,0x1001020110001,[.raw 2 0x1f7f5fd 29 0x12d0214371435143414300f2f372e232b03270820181f021e02186419]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6734.length) := [(0x80c853bf36fa018,1,56),(0x2ffcc188c5c55ddc,3,48),(0x623a26fe20b8560,6,18),(0x4dfb8b7401bab068,6,34),(0xfe95d120e70082,6,39),(0x3c67cd69150bf8c,6,48),(0x4c15f2985722300,13,53),(0xb3d225e986477e,14,39),(0x7243dd6d270b0cc,14,49),(0x132d9af26c543398,14,55),(0x140f23f197d6f4a0,15,53),(0x448a2e28e084c,15,55),(0x3f0b065f00324e,17,39),(0xfa3d18d14bef00c,17,55),(0x572d3cc1ce7c7d0,18,31),(0x77aeeb3d5dfa8c8,18,47),(0x8ef82b53b870a6c,18,52),(0x2bfd5b946e3233f4,18,56),(0x134d474add92ca0,19,53),(0xe5097b1c0b1c73c,21,53),(0xbf4d407705cbda8,21,55),(0xcc3d50d39c2e624,22,43),(0x106755c654597558,25,35),(0xd68c47834fef4a,25,39),(0x7a51a394b548490,25,52),(0x6257fcedbb28c20,25,55),(0x22edf68680adddc,26,53),(0x15533ab6a7bcfab0,29,36),(0x10933e9d35f873c,29,53),(0x1d5292589a0a10,29,56),(0xbfab1f8b6f334a,31,39),(0x3b84fa5e816d4a8,31,48),(0x3710cc177728224,31,55),(0x2e49179cdd040098,32,36),(0x8fdd6f07eeb1ba,32,39),(0x129050d1a39b4430,32,55),(0x1afd2236b1308,33,39),(0x1361e4ae6249e7dc,33,48),(0x22e68d9468dbcc,33,53),(0x55aba4ae998ef38,33,55),(0x89e31ce6d85ee68,34,46),(0x2dcdc576768b120,34,52),(0x25136f351d57bd0,35,39),(0x4658f7f64d088434,35,43),(0x27ca874a78869e8,35,44),(0x5fdfb933a3af5e40,35,45),(0x763277ae6e049c40,35,46),(0x3747f8e7b2598c80,35,48),(0x42bc65dcfe7537f4,36,56),(0x2427d032a1c979e,38,43),(0x10d214a4ea629fe,38,53),(0x6b2a8e8c554abe,38,55),(0x15589577bf9a22,39,42),(0x3aa46f0f9bfb1dc,39,43),(0xd3bca8b99ac0ed,39,44),(0x160641913330017,39,56),(0x5e853774903bfe,40,49),(0x6a5a893e8d79e4,41,53),(0x4d6e7468e43052,42,49),(0x6de1f92f409cc8,42,53),(0x1638ecb73a3642,42,55),(0x1fb0d48ec3642eee,43,43),(0x1e81018bd92748a8,43,45),(0x2b44622a847ab5ae,43,51),(0xcabee65288825fa,43,52),(0x38f282d6c36de6b8,43,54),(0x952ca9467e90e04,43,56),(0x139f8e126f4fb8da,44,52),(0x2329bd6caa8aa428,44,56),(0x1838878802ef4748,45,46),(0x7c6ab3167e9f5fe,45,49),(0x779a43116ae2d12,45,52),(0x3d0b450dc9ccc374,45,56),(0x141248425217b0da,46,51),(0x1a57de17c467c042,46,54),(0xcc8b30c42bdbf9c,46,56),(0x131cc18f3c534b68,47,47),(0x3733d9a57c4be5e,47,49),(0x5ff9a5f438a2bda,48,49),(0xfe20a8130e59ae0,48,51),(0x227e7764cc167030,49,52),(0x12149aed2e059d44,49,54),(0x22d534ddffb7ec6,49,56),(0x779371b4d15004a8,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t6734 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6734

namespace W113Vega13.C00.N6735
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6735
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6735.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x229640c0b8303c489e878,0x210010000111,[.raw 2 0x3df7fd5 10 0x1300201380134013206]⟩,⟨2,0xd946489df175f8d4d5a8,0x110020000111,[.raw 2 0x35fffd5 30 0x130024b3832374b343231192f192e03270226141e32194618461702f719]⟩,⟨2,0x10d125e42797372714ab0,0x2011010000111,[.raw 2 0x3d77fd5 6 0x13602013802]⟩,⟨2,0x1dac41cc838cd630458,0x2100101111000,[.raw 2 0x37dd57f 6 0x13802013602]⟩,⟨2,0x605c51690dc163bb6eb8,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201380136012c06]⟩,⟨2,0x8159c0eca5d670aac6c8,0x100100112100,[.raw 2 0x37df5df 6 0x12b02013102]⟩,⟨2,0x2be147b4304dba710d2c,0x1201101111000,[.raw 2 0x1f5d57f 10 0x1380134013206013002]⟩,⟨2,0x752711a87eeae283faa2,0x110101211000,[.raw 2 0x35ddd7f 25 0x14380f3705350a3405300f2f14230220061c02192815013202]⟩,⟨2,0x41041d11e3f16a35a94,0x1011011020011,[.raw 2 0x1d75ff5 25 0x537053619350531052e052d012602200a1d0a192315012b02]⟩,⟨2,0x64052bbac418ab50988,0x110101021110,[.raw 2 0x35ddf57 12 0x1370131012b020208012d02]⟩,⟨2,0x554ea8bb01721453f752,0x1001010200111,[.raw 2 0x1f77fd5 25 0x1320214380f3705350a3405300f2f14230220061c02192815]⟩,⟨2,0x1977cdda95d0972a13fe,0x110101011020,[.raw 2 0x35ddd7f 10 0x1370131012b06013202]⟩,⟨2,0x37c625c4c9fb0c22b942,0x1001020110001,[.raw 2 0x1f7f5fd 29 0x12d0214371435143414300f2f372e232b03270820181f021e02186419]⟩,⟨2,0x2310d60ea0d1810b093a,0x1001010120001,[.raw 2 0x1f777fd 12 0x12d0201370131012b020208]⟩,⟨2,0xec2ee427e2e7b75c1c10,0x1001010121001,[.raw 2 0x1f7777d 12 0x131012d012b060137020204]⟩,⟨2,0x2198b273237a384b4,0x20110101100,[.raw 2 0x3fd775f 10 0x12f0201380136013306]⟩,⟨2,0x3fba8ad4d82b995d6fc8,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f0201380133013206]⟩,⟨2,0x62ad526aeb2267adec8c,0x1020110101100,[.raw 2 0x1fd775f 10 0x1380136012f06013302]⟩,⟨2,0x7d15e8ad5ddb67355790,0x110121001110,[.raw 2 0x35ddf57 29 0x14371435143414300f2f372e232b03270820181f021e02186419012d02]⟩,⟨2,0x626c5968656455b4d70,0x112101011000,[.raw 2 0x35ddd7f 6 0x13402013202]⟩,⟨2,0x57f5e839e531c243fb40,0x110101020110,[.raw 2 0x35ddfd7 12 0x1370202040131012d012b06]⟩,⟨2,0x432e5ebccdd55572bac,0x121101011000,[.raw 2 0x375dd7f 10 0x1340201360224022306]⟩,⟨2,0x21783223253a6713cc7e,0x1002010100111,[.raw 2 0x1ff77d5 6 0x13202013402]⟩,⟨2,0xfbe94030e58d888f884,0x1000120111100,[.raw 2 0x1fdf55f 19 0x538053505300a240220021906180f0f012c02]⟩,⟨2,0x43a3a0c2cf642317df6c,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0x83d660b36b983b714118,0x110101010020,[.raw 2 0x35dddff 10 0x1370201320131012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6735.length) := [(0x1bf8099f8dc8407263a18,13,43),(0xdfb71bc7c537e8670434,13,48),(0x19b3798de549f8ece70fc,13,53),(0x1eac7e4ed75e3710a6a8,16,33),(0x1c72c7d5af5936013c5c0,16,43),(0x665c25e4c4d9752acad4,16,51),(0x91066f050320aaf6cc08,16,53),(0x2fa180098c2bd12aaa10,17,39),(0x154351d0c0e66e85568f4,17,43),(0x453cf33a742b7d483b118,17,55),(0x1b22f896d2d77f4afdd7c,17,56),(0xff4768cf95e20f7ca1a8,18,18),(0xa6b9727d92fee69d6fc0,18,29),(0x56c6165b15e22e80cbb8,19,29),(0x6e96c1a579b7f5014288,19,52),(0xff3ecc2893842c234b38,21,24),(0x14ad9d6e855187f31a34,21,39),(0x9151d9049eaa9d53b4f0,21,45),(0x516196899cd10a98de7a4,21,55),(0x11fb8643f21f412748138,22,46),(0x2ce55e796597690c41e4,22,48),(0x10ddb0d37802b6bc483a4,23,45),(0xd58283039153067e4f2c,23,47),(0xabf0c0f30a62610d7b30,24,29),(0x2553cb6c03416dc5695c8,24,35),(0x8ef87a11b2b59eae34f8,25,25),(0x1c13971120b7ae7b518cc,25,45),(0x1af42438a60303ce8ef8,26,26),(0x21f2fab616298870331a0,26,53),(0x26c06569954314697f60,27,45),(0x3965b3d711c7e43e3a9a0,27,55),(0x5ad0f452a1e65a6cf1a6,28,45),(0x65118a88622cd9b17744,28,46),(0x2120b675a5cc5a88816b0,28,55),(0x1f859faca3e54f6cabae,29,39),(0x275528f92dca6d9a68f8,29,40),(0x439672a0fca4c043794,29,42),(0x893a741ce5d76196438,30,48),(0x1c437a36e8de6d9662c92,31,45),(0x21cb5bc80be8da3d39ae0,31,48),(0x2336e85e58a557b0bd014,31,49),(0x8be4f6b629503b185754,31,53),(0x46fc188649577f3b80ce,32,39),(0xbb1c7f55284c855d4b9c,33,34),(0x13db724a166a07ac2d48,33,39),(0xa0397b262ec8eefa1f2,33,43),(0x15f7138f3d19223b0e872,33,53),(0x56f9fedf45bf3f6c3ba9e,33,55),(0x1333a52d4600d0f5a6308,33,56),(0x1e30ffa9aa77d7236066,38,53),(0x249c11bc1c9f84df9,39,39),(0x7a549a5b1dcce8041b,39,42),(0xca20cc76ef8357a4132c,39,50),(0x920237066c81108db820,39,53),(0x34ef5535708fcdbdd2a2,40,47),(0x2b7665422fa969a8b0c,40,48),(0x27ab0c03ba6a46726af8,40,49),(0x4f99844d433541ace57a,40,53),(0x70867b3dd031f924c06,41,48),(0x3f90584136546cc9e58a,41,53),(0x1616d56cc75eb6ba7fa2,42,47),(0x339fbbd776b7225223f6,42,49),(0x40a49ca59ea721400b2,42,53),(0x49b49096b604ab441abba,44,44),(0x60bfe9603df10633a03b6,47,47),(0x2ac6e5764476316723546,48,48)]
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
theorem conclusion : AffineWireTree.Solves t6735 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6735

namespace W113Vega13.C00.N6736
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6736
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6736.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x39a9210f0dd72290,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x24d8a4053e1231b4,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x185c06e2d52a8a90,0x1000110121100,[.raw 2 0x1fd775f 21 0x536053505300a240220021906180a0c0f11013302]⟩,⟨2,0x1d985514b127ef54,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020136020c020906]⟩,⟨2,0x5427d2b9dba373dc,0x110020000111,[.raw 2 0x35fffd5 28 0x130026436193419314b2e0127042632241419141828171e1401fa17]⟩,⟨2,0x15907bf0ca61ff44,0x1210010000111,[.raw 2 0x1df7fd5 10 0x130020c040136020904]⟩,⟨2,0x1716df21bfad146e,0x1011010200111,[.raw 2 0x1d77fd5 21 0x535052d052b0a22021d04150214020e0f11013602]⟩,⟨2,0x6a37c9f1ebac0,0x1011011002011,[.raw 2 0x1d75ff5 6 0x13102012b02]⟩,⟨2,0x4070e03e1320e44,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x32b1507604ba4b82,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x2272cbfeb45473ba,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x368b8036d73660be,0x110101211000,[.raw 2 0x35ddd7f 8 0x136020a04013202]⟩,⟨2,0x2ca90e4523141b2,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x85c2b28130ed470,0x10110201100,[.raw 2 0x3dd7f5f 12 0x12f02013601330132020c08]⟩,⟨2,0xed610782e9a10a0,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013302]⟩,⟨2,0x175fad89e5c99ab2,0x1000120111100,[.raw 2 0x1fdf55f 21 0x536053505300a240220021906180a0c0f11012c02]⟩,⟨2,0x2723188d981717a8,0x121001010011,[.raw 2 0x377ddf5 8 0x13302012f020c04]⟩,⟨2,0x9598c77e652fb14,0x1002010100111,[.raw 2 0x1ff77d5 6 0x13202013402]⟩,⟨2,0x14dca59f67e54d84,0x1010010002111,[.raw 2 0x1df7fd5 8 0x135020136020904]⟩,⟨2,0x8eaa1404a3d7894,0x1121001010011,[.raw 2 0x177ddf5 8 0x133020c04012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6736.length) := [(0x79919867817c888c,2,20),(0x4bc95925df30c8e8,2,39),(0x1ddc8cd3266999b8,6,39),(0x27d15a141b003b2e,13,46),(0x31dfefa49656df9c,13,48),(0x2bec249652f99f46,13,53),(0x4fd8e781f9dfa1f2,14,53),(0x137e5c709a2be5b4,15,53),(0x784305c4f2a31e3e,15,54),(0x8e3345049c3f5b2c,16,53),(0x61e87f250bc44d8,17,20),(0xe1aaa662ae3a767e,18,53),(0xe36445cfd30333ac,19,43),(0x2cc10c42e3bef288,19,50),(0x75f586243c3acf8,20,21),(0x3609348700c362fc,20,23),(0x3298deda341b0ce8,20,33),(0x1460a886886d9a30,20,47),(0x11ab0da5385676126,20,50),(0x1812b57c38406ac0,21,25),(0x612186f9b0e6f2ae,21,47),(0x37bfc1f32c4f861a,21,54),(0x42a6bd47c7658c44,22,24),(0x62d59f7811ec9e4,22,29),(0x46619a2ff174254e,22,54),(0x524a57995f147700,23,25),(0x459067c88438d260,23,29),(0x9b2625c157ef7180,23,45),(0x1fa771a66d6fcac4,24,25),(0x1ea0e527180ab98,24,32),(0xccbae2f0cbe36fbc,24,54),(0x11cc26fccb6dba10,25,29),(0x2969cd59281e1e46,25,45),(0x3f847a0cb15838dc,26,29),(0x135dcf4bacef6b80,26,36),(0x130e2a096c5ae4b4a,26,53),(0xc7bc52fb1649c5da,26,54),(0x5521b4da3f6171b0,28,29),(0x19ab4421e950fe06,28,53),(0xf0ed02b27d0398b2,28,54),(0x44e24b2ce9aa1cec,29,30),(0x13d2dbb8c4a50318,29,31),(0x16234a59510c550c,29,33),(0x502542ce1bb4b70,29,39),(0x3d65e5ffb988734,29,40),(0x6fba64ff63c08d6,29,41),(0x7804c07f8987776a,29,49),(0x128a1156ad36aa2c,30,47),(0x13638e5a5da9a9874,30,53),(0x165d16de43b995f0,31,45),(0x103a673caa7e24d8,31,53),(0xa01f818fafbd7830,32,36),(0x35509a7057c19d18,32,47),(0x1748be10e3a5106fa,32,54),(0x11f096896ba5a950,33,36),(0x795575875108c33,38,54),(0x201837195671901,39,45),(0x615dbd393842cd7,39,46),(0x5bfb4a3594f8ef1,39,47),(0x5dfd626aa1e5bf9,40,48),(0x26a1e11433e02be9,40,53),(0xf217584758751f,41,47),(0x118d5d389856a537,41,53),(0x1affc0c6dabf9b5f,42,54),(0x1948a3c55d919286,44,44),(0xe0816fcce79d9cd,44,46),(0x185238943d6cb5cd0,44,52),(0x14ff9e7af1021597,46,51),(0x1c4defa15f95039c7,47,47),(0x1837f33e20ca8c3ae,48,48),(0x5844c34c624f77e8,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t6736 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6736

namespace W113Vega13.C00.N6741
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6741
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6741.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x128a481334f727398,0x110020000111,[.raw 2 0x35fffd5 25 0x1300214361434052f052e052b0127061e10190e1810175015]⟩,⟨2,0x25fe05aebfda03f9e,0x210010000111,[.raw 2 0x3df7fd5 12 0x1300201350131012b020c08]⟩,⟨2,0xa96d88d4c26b328,0x1210010000111,[.raw 2 0x1df7fd5 12 0x130020c0401350131012b06]⟩,⟨2,0x1c99922380be151f2,0x210010001111,[.raw 2 0x3df7f55 12 0x1310130012b060135020c04]⟩,⟨2,0x1dd7872cee05a3a10,0x1010010201111,[.raw 2 0x1df7f55 16 0x13701320131012f012b020c0c013502]⟩,⟨2,0x161c29d3ea3e53240,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3bb7e0892f01d91c,0x1010010200111,[.raw 2 0x1df7fd5 16 0x1370132012f020c0801350131012b06]⟩,⟨2,0x2d2725adacfc302c8,0x110101001112,[.raw 2 0x35ddf57 6 0x13902012d02]⟩,⟨2,0x749068e328fe38c8,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020133020c04]⟩,⟨2,0xa682f5bc695477e6,0x1121001010011,[.raw 2 0x177ddf5 8 0x133020c04012f02]⟩,⟨2,0xf4ba3a62a84f1a04,0x1001020110001,[.raw 2 0x1f7f5fd 25 0x12d020a390537053605340a300f2f192e0f2b0127021f1915]⟩,⟨2,0x3e39cf1148f1aef0,0x110101211000,[.raw 2 0x35ddd7f 29 0x4637323605350a34462f322b02270a230e1c1419021408127319013202]⟩,⟨2,0x60ab1e32a47f65f2,0x1101001210011,[.raw 2 0x177ddf5 16 0x137013501320131012b020c0c012f02]⟩,⟨2,0x1f43f86951ba7eb8,0x1101021010011,[.raw 2 0x177ddf5 23 0x536053319302d2e052d142b01270812040d2813012f02]⟩,⟨2,0xb06172ca902846e4,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x1539ba65a0d353ac0,0x112101011000,[.raw 2 0x35ddd7f 6 0x13402013202]⟩,⟨2,0x16ebe9398ef18c304,0x120001010011,[.raw 2 0x37fddf5 12 0x1370201340132012f020c08]⟩,⟨2,0x16626aa75bb1735b8,0x110001020011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x269dc8590d9bec8,0x121001010011,[.raw 2 0x377ddf5 8 0x13302012f020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6741.length) := [(0x6d5a593ed5b4cb658,1,14),(0x7ed1b539f88d1b4c0,1,21),(0x2dc8b3cb33dd54610,1,22),(0x184a02abe6af9ea236,1,56),(0x3ab3502f235facb94,2,39),(0x12dbce75abeffeca9a,3,56),(0x15336b6f65c6f6f78,6,29),(0x17546543a5fec121a,13,49),(0x638d656ac6471120,14,43),(0xc7ce451d286aa344,14,46),(0x144ae179e99ad1d74,15,55),(0x1ca308d62cc645196,16,55),(0xd1652ab4ed231488,16,57),(0x1727bb8a5ecca4790,17,43),(0x38c36f78b4872470,18,29),(0x346a848fa341a6e90,18,36),(0x6af3e1c941f613be,18,43),(0x599d55aed3ae258b4,18,45),(0x30e1983d898a5ce58,18,54),(0x63f3696a1bf4e1240,20,35),(0x8be21505f16ba1870,22,36),(0x98686af73ec655e98,22,43),(0x85b9142eac4da3d24,22,49),(0x58b4802f761064f08,22,54),(0x303167aba660663c,23,47),(0x65c662e8feeeb08b4,24,49),(0x9227bd70f2dad991c,25,55),(0x723a4b1399405d630,26,48),(0x2f70b861a002be42c,26,55),(0x12b895124688fb540,28,36),(0x5bc0cca01696938b0,29,35),(0xaab9db375c61d860,29,47),(0x73a738343ed878912,29,49),(0x2ffa5bd55d2804c,29,53),(0x59a88161387d0e0b6,29,56),(0xade93d669a86d78c8,29,57),(0x3b76cedbe778dd24,30,55),(0x8ab165ec50a710b40,31,47),(0x1a44c5d5a23b8b150,31,48),(0x28daf02864e06cb4,31,52),(0xb4f51016cb9aa3f2,31,55),(0x2dcaf0bef5aaf46bc,32,43),(0x7076120ab0996be34,33,48),(0x7af2f6144591f8670,34,56),(0x986d8708319da3200,34,57),(0x10c67009a013ff2306,36,47),(0xaf167c54fdd17211c,36,56),(0x1305ec0dfd418abf,39,56),(0x12fdb852aba936e28,39,57),(0x69a958be4e42c4a3,40,47),(0x5e346471858d9f30,40,48),(0xa07801d54d1b0eee,40,49),(0xa958c81f282beda6,40,55),(0x74c8adf7284b5f96,41,55),(0x9483c8287732628f1,43,43),(0x10bf8f5526171bc136,43,52),(0x12361b9f6cd19f853f,43,54),(0xaa3548218c6ac46cc,43,56),(0x53eedc52ca67d22a,45,49),(0x81bbd882e8877c192,46,47),(0x12a226d4a83bf1a197,46,56),(0x59ef6f08f94c25420,47,47),(0x1305d5d63d9778df5e,48,48),(0x116473814c5c22df9a,48,49),(0xa4092fdfe537ad3d4,48,54),(0x3a67af202c9d79794,48,55),(0x392697788b29a7c37,49,49),(0xccb4cf45f4d91cc81,49,54),(0x8314e378024755f0e,52,52),(0x85135eabfe7d9bde2,52,54),(0x19ee5ccf2b29e493e,53,56),(0xc59e3333b51ac3b55,54,56),(0x17acac3d1c18c776e4,54,57)]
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
theorem conclusion : AffineWireTree.Solves t6741 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6741

namespace W113Vega13.C00.N6742
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6742
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6742.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x70269d33c1d304f5e9a452,0x1001010200111,[.raw 2 0x1f77fd5 29 0x132020539463728360a34412f2d2b022702200c1c121902140a126919]⟩,⟨2,0x444a5ca25cbce0249f6612,0x210010001111,[.raw 2 0x3df7f55 12 0x1310130012b060135020c04]⟩,⟨2,0x7f866e08eede13b9be8dc4,0x1002010100111,[.raw 2 0x1ff77d5 6 0x13202013402]⟩,⟨2,0xd69ebb153b6b7d1449220c,0x210010000111,[.raw 2 0x3df7fd5 34 0x1300201c83903a93603a93403a92b012822275a1a01aa195a1302ca125a110da417]⟩,⟨2,0x2ee7195686d2d609616624,0x1001010121100,[.raw 2 0x1f7775f 21 0x1390131012b0202081e3701293c240a210c1d550b]⟩,⟨2,0x172af8f4a4a151989abc58,0x110020000111,[.raw 2 0x35fffd5 25 0x1300214361434052f052e052b0127061e10190e1810175015]⟩,⟨2,0x4cdeab50e4ed640e135990,0x200100111100,[.raw 2 0x3fdf55f 28 0x12b02233923363c313c30232c012a01270e130a120e0e060d019117]⟩,⟨2,0x1687c363bdb24329a50e5a,0x100100211100,[.raw 2 0x37dfd5f 34 0x12b0201c83902c53702c53102c52f082a0228052732193216641564131e1205bc19]⟩,⟨2,0x4e335e01732831bcb8bb8a,0x100100121100,[.raw 2 0x37df75f 23 0x12b0205370536052f0a2e021d021802160215020d0f13]⟩,⟨2,0x4f6e49e18c44ddf5147f0c,0x110101020101,[.raw 2 0x35ddfdd 16 0x1380133012f0601390131012b020108]⟩,⟨2,0x3056d87d7c9ef38edb88a8,0x110101021101,[.raw 2 0x35ddf5d 16 0x13801330131012f012b0a0139020104]⟩,⟨2,0xbf0c0df91331671b54a800,0x110101020011,[.raw 2 0x35ddff5 21 0x1e3701293c240a210c1d550b01390131012b020208]⟩,⟨2,0x5237bdb36a1d8088b5e38,0x110101020111,[.raw 2 0x35ddfd5 23 0x538053002210220021d021902140a0f01390131012b06]⟩,⟨2,0x93db2edbad3838b97a179a,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013902]⟩,⟨2,0x78b2d08a357c67851ddaf6,0x1010010201111,[.raw 2 0x1df7f55 16 0x13701320131012f012b020c0c013502]⟩,⟨2,0x2f94030c6ef9e913812314,0x101101210000,[.raw 2 0x375ddff 16 0x13502013701320131012f012b020c0c]⟩,⟨2,0x168a5cdaf7b254ecf3b25e,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020133020c04]⟩,⟨2,0x8fd1971136023726abf1e,0x10120101100,[.raw 2 0x3ddf75f 23 0x12f020539053605333730642e2d2b022714120e0d5f13]⟩,⟨2,0x19952effc713af25cd43f8,0x10010201111,[.raw 2 0x3df7f55 16 0x13701320131012f012b0a0135020c04]⟩,⟨2,0x8e6516634805d313cfd40,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013302]⟩,⟨2,0x5f55ad7147f829003accfc,0x1001020111000,[.raw 2 0x1f7f57f 39 0x1390131012b06029338323702933002932f02932e0b2a092964245a216e1f6e1e01821b08fe19]⟩,⟨2,0x507131c91845cef564a3fa,0x1001120111000,[.raw 2 0x1f5f57f 25 0xf390a310a2b0a24021f021d0218021402120f130130020604]⟩,⟨2,0x5eb427099d999fb58a805c,0x121001010011,[.raw 2 0x377ddf5 8 0x13302012f020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6742.length) := [(0x6a19a5e8c5f8b8b05ab6d2,2,39),(0xd0765a88435f05ea7c7b1e,13,48),(0xb67400d6668c3087098556,13,49),(0xb93ff613ac8a158628aed0,16,22),(0x449f8b242b2aeaa3718910,16,33),(0x11251a236a88a7f9c9b7ec2,16,48),(0x1483f012f5dc22489731b4,16,49),(0x20eebb34cf0aaeee8316a5e,16,56),(0x1038f75abdf9cc6c87711c,17,17),(0xf55b83dc00e1992dc2baa,17,39),(0x6f596c262f2db6effa5d76,17,53),(0x13bb7f4177da8c54b8a8d42,17,57),(0x6609fbdd78c51b1a2d4e04,18,18),(0x78a00edc7fc4091d8e6c,18,22),(0x13200fdccdfcca5be29374,18,29),(0x1168687d6b8058b99c8c10a,18,54),(0x11abcc4c3e84378b1a4af4a,18,55),(0x122afb1a3efbad8b689ad7a,18,57),(0x5979fb50b49aa28c719268,19,56),(0xc953b5b3348ae7894c7f0,20,55),(0x8aa12604c8ef409df70c78,21,36),(0x2974e2826e7dfc3a815468,22,25),(0xf6469270aeb19c6bbe5c28,22,36),(0xdb8870c787791fc1c5be2a,22,49),(0x1ddbe8fafce6a6565973250,22,55),(0x9ff6090114a05875e052a4,23,57),(0x39388f211de4f083fbfd18,25,50),(0x1e0a7c2a9b1e75f04d7b868,26,48),(0x38e657325bc129b9778b2c,26,54),(0x970faacf88881b02c7732,26,55),(0xc8c19c10eaf6748a4597d8,26,57),(0xe2d53a6b902bc95aea2458,27,55),(0x22e4a3375d328cd7db8a3c,28,29),(0x12759c7c38bdc68ca51cc16,28,54),(0x21e9f3eda88d6f102dbdd6,28,55),(0x1d56aabd4be5c35e4fb152,28,57),(0x37d18fc801088eab657634,29,29),(0x31c79ed26413ae0399ec04,29,32),(0xe8b36780f037864a50a24,29,39),(0xf7b887d91053421f199a6,29,42),(0x3baaef274a1fa59be354ac,29,53),(0xfb76831b9ab2d493094bf8,29,55),(0x1f95fff51f23b1670fe3ff2,31,48),(0xe375e9d1e30e319ca2fcc2,31,49),(0x7997a1acf03cb1db9cb2a0,31,54),(0xe97f033e021706b28911fc,31,55),(0x20e546d5f4941db1312b1b4,32,36),(0xcfc12b744a9d636d653fbc,32,43),(0x23148e972883752cdb58a8,32,53),(0x2760ff22cb56471410560e,33,39),(0x2dd4e3e2a103540a2f763cc,33,54),(0xea33a5a323c14cc60777fe,33,55),(0x16f6e0b0ba672feede1f064,33,57),(0x35d972a159b51afae844e0,38,43),(0x44c07ce1928f64d2ca960,39,39),(0x5c11599499d8016a51ab6a,39,47),(0x4f83e8198f824ea24b596,39,49),(0x35d4bb1818ef2e5d7f442f,39,50),(0x503e16902186a2d249533e,39,56),(0x35ae8da4aa3a006c6cb869,40,47),(0xbe69fafd5931626d7ab9a,40,48),(0x2c2eab1bf4be166c9a7db8,40,49),(0xa9f8fa62d27723f2b2e34,40,55),(0x469d5c8d8b55c67e60a754,41,49),(0x207ad22f6ace9e79c79bf4,42,47),(0x699ab38b0f5a2135aa8a9,42,49),(0x44f88272dce4f369e2d8ca,42,55),(0x395c906588342f7686b4905,47,47),(0x3f480b08719f25d5ed5af2,48,49)]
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
theorem conclusion : AffineWireTree.Solves t6742 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6742

namespace W113Vega13.C00.N6745
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6745
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6745.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x2c505addcafd7014bd5c,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13a02012b020604]⟩,⟨2,0x134dbf0af7ea2ca36b880,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13a0201350131012b06]⟩,⟨2,0x6e71b28e7aab7b8911e2,0x1012010001111,[.raw 2 0x1df7f55 10 0x13a0131012b06013502]⟩,⟨2,0x11f132694fad2c69bf3c4,0x210010000111,[.raw 2 0x3df7fd5 32 0x130020f39233846360f351434282b032716190e180e1332121c11080d01fa1b]⟩,⟨2,0x66663ece8829839d0b9e,0x210010001111,[.raw 2 0x3df7f55 10 0x1390200040135020c04]⟩,⟨2,0x7837f0990178729aeed8,0x100100121100,[.raw 2 0x37df75f 30 0x12b02643a373732363231322f052e02261221141d3a191418120d01c819]⟩,⟨2,0xde8cfb157c30268ac754,0x1001010200111,[.raw 2 0x1f77fd5 37 0x1320201d73801823701823628352d2b0229052801fa24019c20121e10190217341204dd1b]⟩,⟨2,0xe190791f49099f1b4360,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x107259044133af3041e36,0x110021000111,[.raw 2 0x35fdfd5 27 0x130020604053a05390a3805360535052e052d1424061804121415]⟩,⟨2,0x2773a158cde1f8ead59a,0x1001020110001,[.raw 2 0x1f7f5fd 29 0x12d0223390536232e02271e2402210c20141f041e061d021b08185f19]⟩,⟨2,0x125c85be61926f6dd4018,0x210010001110,[.raw 2 0x3df7f57 27 0x13902053705360535192d012a0a240421021d0213081206112d17]⟩,⟨2,0xfa1de74b33ae106c779e,0x1002010100111,[.raw 2 0x1ff77d5 6 0x13202013402]⟩,⟨2,0xd8646289423cef534ece,0x110101211000,[.raw 2 0x35ddd7f 37 0x1d73801823701823628352d2b0229052801fa24019c20121e10190217341204dd1b013202]⟩,⟨2,0x17f496b021119df0f08,0x112101011000,[.raw 2 0x35ddd7f 6 0x13402013202]⟩,⟨2,0x9e667ba65d738cb80fc8,0x20110101100,[.raw 2 0x3fd775f 21 0x12f020f3a05380f370536021302120411020d1411]⟩,⟨2,0x4f24f069bc75f112edbe,0x110121011000,[.raw 2 0x35ddd7f 29 0x2d39233732362d3505342d2f282e0f2d0128121f0c1802175519013202]⟩,⟨2,0x10ebf90a5f3769c9150ac,0x1001120111000,[.raw 2 0x1f5f57f 27 0x53a05390a3805360535052e052d14240618041214150130020604]⟩,⟨2,0x67962d4908638694673a,0x1201101110001,[.raw 2 0x1f5d5fd 27 0x53705360535192d012a0a240421021d0213081206112d17013902]⟩,⟨2,0x412bfdb66b7c5fc76432,0x110121000110,[.raw 2 0x35ddfd7 18 0x13a01390135022402060a0131012d012b06]⟩,⟨2,0x14bb9413b13bbced483d4,0x110001020011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x19574b76ec97ea4af56e,0x120001010011,[.raw 2 0x37fddf5 28 0x1370202ac3a1936193402c52f322d0227082664146412141104bf15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6745.length) := [(0xe94bdc415a726472effa,2,39),(0x1ded8ae931d69b81ee9d6,6,39),(0x16a38e07795864dc92b78,13,58),(0x8a3682a93f10c5a98952,14,55),(0x35826e7e85841961991d2,14,57),(0x17ce7304e6b141e40aa34,14,58),(0x2143c571b9b2073915660,15,43),(0x1200a4a76807a9c304f48,16,43),(0x2708c443a69da352f1c40,16,58),(0x9982e52466ed421f554c,17,17),(0xc4a5a2571564fd7fc90,17,39),(0x15fcc3264a55f9cd3ab84,18,18),(0x17fc4aabdec6daeed2fa4,18,29),(0x15c9751b200293f9a0914,18,54),(0x35f674f2cc562f6b7b7c2,20,50),(0x1dd0c4f15075c72df805c,21,55),(0x867f445cdfbbcbf92640,22,46),(0x2595a8e0ba8757a8bef92,22,54),(0x92756f0ce5ad79756a8a,22,57),(0x1c7290d37c575f097e48,22,58),(0x28ba79c16368a0746ef0,23,24),(0x23b174b4512e2af7d83c,23,36),(0x19f4c5e245121fa8c4650,23,45),(0x11d26df0448beaeede468,23,56),(0x1271fdc1b66d9c926f36,23,58),(0xe4604d1df95fc7f707e4,24,24),(0x29309a21ae044a26b0420,25,33),(0x8360f7f53492bc789a1a,25,43),(0x20b09b83065a6209b058e,25,58),(0x593f056507b4ccc706e84,26,36),(0x19e98872e433499c0a22,26,43),(0x1699c0fdd0c91fdcd4a1c,26,45),(0x257228f6404162dad82be,26,46),(0x4e716224f247d35d24fc,26,55),(0x2ae699f3f117839fdf29e,26,57),(0x48f2b514059ac11161e32,26,58),(0x56e08caeef43657ebcfa0,27,36),(0x396866a1de5703b9ae938,27,55),(0x1298787ba25ed11f60744,27,56),(0x40ed7303d8ed928713184,28,36),(0x1eb267b2df7cb582b4eb8,28,55),(0x173e6d28a7c679ec0d682,28,56),(0xb901f74bbe5a82fc5fe4,29,29),(0x905b32679ba70dfaa12,29,42),(0x527cb9144350c800b312,29,44),(0x22e2c79cd5b5f133ab710,29,49),(0x1b07dfafffb9edba62c8c,30,55),(0xfa01e760503633cacdc8,31,54),(0x1effc8ecdcecac8a3995c,31,56),(0x30fec62953ac078c6f754,31,57),(0x487d1c2ee7cd2fcdd20d8,31,58),(0x32d66c843dc7309726c20,32,57),(0x9b96fdcddda25d65c547c,33,36),(0x5bfa0c555bdb7d6d51cf0,33,54),(0x390032d7c4fb3dcabd518,33,57),(0x1cdad8fef626058b5250,36,38),(0x4a4841596035160a6776,36,39),(0x5684edbe93c0116fa8b8,36,40),(0x2e5b8d0de91387da4a4e,36,42),(0x3333d29d06b633ce4500,38,47),(0x9580aa5224de4c97c04e,38,55),(0x5a53f56c0a8321232e09,39,58),(0x1daa9b530bde647a3390,40,47),(0xad21d4423e73430502be,40,49),(0x3fc61ddb50f11217df38,40,57),(0x29b2783db526d3675c47,42,55),(0x6c2d7df0b83379b3d4a50,45,49),(0x7c1f1050e0b6f0376c3a2,47,47),(0x1a0cb64f5d2885601d5f,47,56),(0x8958e8726262527ce8a78,48,49),(0x1db505f1de4905797ed95,48,57)]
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
theorem conclusion : AffineWireTree.Solves t6745 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6745

namespace W113Vega13.C00.N6746
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6746
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6746.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x42c447aca40,0x1211010000111,[.raw 2 0x1d77fd5 12 0x13401320130020c08013a02]⟩,⟨2,0x257179f37a90,0x1011010200111,[.raw 2 0x1d77fd5 23 0x5320530052d0220021d0216021502140a0c0f13013a02]⟩,⟨2,0x1da2f3a191f4,0x210010001111,[.raw 2 0x3df7f55 10 0x1390200040135020c04]⟩,⟨2,0xcda7681aa28,0x210010000111,[.raw 2 0x3df7fd5 30 0x13002143a053919381e360535012702190a180a1316121411080d018219]⟩,⟨2,0x66378d26258,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x199786dcec44,0x110101211000,[.raw 2 0x35ddd7f 34 0x5ee3a02933801c83703db3601c82f162903281e2102ca20501c6e160def17013202]⟩,⟨2,0x29ae536a550,0x1001010200111,[.raw 2 0x1f77fd5 34 0x1320205ee3a02933801c83703db3601c82f162903281e2102ca20501c6e160def17]⟩,⟨2,0x1888d9bc6614,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x21c0678ad2b8,0x1001110121100,[.raw 2 0x1f5775f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x1a66168086bc,0x112101011000,[.raw 2 0x35ddd7f 6 0x13402013202]⟩,⟨2,0xb72d542bddc,0x1001020110001,[.raw 2 0x1f7f5fd 29 0x12d0223390536232e02271e2402210c20141f041e061d021b08185f19]⟩,⟨2,0x2c4909f64cc,0x1021110101100,[.raw 2 0x1f5775f 12 0x1340132012f020c08013702]⟩,⟨2,0x152cf80b558,0x120001010011,[.raw 2 0x37fddf5 12 0x1370201340132012f020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6746.length) := [(0x2e8d7800b764,0,36),(0x77a5ef54e55e,0,56),(0x4714152b5b5b8,2,36),(0x25dc755cfc5c,2,39),(0x2096defbdc8d4,2,46),(0x140b40b512b00,2,55),(0x38a36be2399c,2,58),(0xf0071825084,14,49),(0x24a4cd5e69e2,14,55),(0x37513c05c71e,14,57),(0x1f687b5e382a,17,55),(0x5f2e81b1117e,17,57),(0x17f7a6b4dd60,18,29),(0x39d5badba1f4,18,54),(0x2590c3d446d4,18,57),(0x14d28911902a,20,49),(0x626f1988e1a,20,55),(0x7b33ab61288,21,47),(0x11d32962eb8c8,22,36),(0x324e35e386d0,22,57),(0x6a615d17ee08,24,36),(0x245d7e349c7a,24,43),(0x3c248e923198,24,45),(0x317d59feb5ac,24,46),(0x3962c07324c0,24,49),(0x1bbc57cda6d4,24,50),(0x39269254b5ea,24,57),(0xd2a14638cb8,25,33),(0x187b38a57f78,27,36),(0x2cfb34ca1578,27,47),(0x176005b791d0,29,29),(0x56ef91c24f70,29,36),(0x7faf8d3a11ac,29,48),(0xd82d3aedf7de,29,49),(0x4e2a76222d62,29,55),(0xbd1e44c7dec,29,56),(0x3ac15f566b88,29,58),(0x445d493b2488,31,47),(0x6600e12ebccc,31,54),(0x586968714e20,32,47),(0x9e8aa2352368,33,36),(0x23d98a621c,33,39),(0x60b496263328,33,50),(0x3ed26913c3cc,33,54),(0xd86d6745a6c,33,56),(0x7abf46681b24,33,57),(0x555654394130,36,45),(0x21dbc88edd2da,36,48),(0x48bec2f18f00,36,52),(0x35889585a4,39,47),(0xb017510624d,42,49),(0x1eaa536579cbc,43,45),(0xa94269f5ce22,43,54),(0x3344ca2d3a6,44,47),(0x1c646fb52c9ca,45,48),(0x3b66eb1b16d20,45,49),(0xb5b581b59d6,45,57),(0x1f85e599e6ae,46,47),(0x1f4319dd9606,46,49),(0x174c70a4e2716,46,50),(0x3283b544a5f0,47,47),(0x7621e7db9b1d,47,49),(0x787c567b98b9,47,55),(0x23a551e498b8,47,56),(0xc7d21f4205d6,47,57),(0x81fb89a86261,48,49),(0x50718b1b2e4b,48,56),(0xae261632fe1b,48,57),(0xc0711beb8b86,49,49),(0x1250d804c90a1,49,54),(0x1b0f6fbac3add,49,57),(0x45a601270640,50,50),(0x72ee4107da8a,50,56),(0xc0bdf821439c,52,58),(0x6f68b6015c05,54,55),(0x12d2cc6c43da,54,57),(0x67d5c6bd041c,54,58),(0xa51839587d97,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t6746 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6746

namespace W113Vega13.C00.N6748
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6748
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6748.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x6a8a19d,0x210010001111,[.raw 2 0x3df7f55 12 0x1310130012b060135020c04]⟩,⟨2,0x7ee509e,0x1001010200111,[.raw 2 0x1f77fd5 37 0x1320201d73801823701823628352d2b0229052801fa24019c20121e10190217341204dd1b]⟩,⟨2,0x4e7fb86,0x210010000111,[.raw 2 0x3df7fd5 32 0x13002283841360f350a340f2e322b03270e190a180a132e121a110a0d01e61b]⟩,⟨2,0x424b969,0x110020000111,[.raw 2 0x35fffd5 27 0x130020538193605350f340a2e01270220081e0e19121814175f17]⟩,⟨2,0x743c8b0,0x1001101111002,[.raw 2 0x1f5d57f 10 0x13a0139013806013002]⟩,⟨2,0x162026e,0x1201101111000,[.raw 2 0x1f5d57f 32 0x283841360f350a340f2e322b03270e190a180a132e121a110a0d01e61b013002]⟩,⟨2,0x7c0201,0x1001121111000,[.raw 2 0x1f5d57f 27 0x538193605350f340a2e01270220081e0e19121814175f17013002]⟩,⟨2,0x69c8426,0x110101211000,[.raw 2 0x35ddd7f 37 0x1d73801823701823628352d2b0229052801fa24019c20121e10190217341204dd1b013202]⟩,⟨2,0x90206f,0x112101011000,[.raw 2 0x35ddd7f 6 0x13402013202]⟩,⟨2,0x66623b0,0x1010010201111,[.raw 2 0x1df7f55 16 0x13a013801370132012f020c0c013502]⟩,⟨2,0xea0420,0x1120101010001,[.raw 2 0x17dddfd 12 0x13901360130060138020204]⟩,⟨2,0x2edfc91,0x1101001210011,[.raw 2 0x177ddf5 29 0xa385f372d320a2e192d0a2b0227061a0a130e120e11140c5f19012f02]⟩,⟨2,0x7073dd9,0x110001020011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x2634ee8,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6748.length) := [(0xa5001,0,0),(0x14a3a4,0,1),(0x14a072,0,2),(0x149cb8,0,3),(0x14a056,0,4),(0x149fec,0,5),(0x149bef,0,6),(0x149b0c,0,7),(0x149a81,0,8),(0x14a108,0,9),(0x1498a9,0,10),(0x149fee,0,11),(0x14a38e,0,12),(0x51069279,0,54),(0xa4fcf,1,1),(0x149d49,1,2),(0x149ba7,1,3),(0x149ffd,1,4),(0x149e39,1,5),(0x149c8b,1,6),(0x149e2d,1,7),(0x14a28c,1,8),(0x149ba1,1,9),(0x149a17,1,10),(0x149c38,1,11),(0x14a07f,1,12),(0xa4daf,2,2),(0x149f2f,2,3),(0x149743,2,4),(0x149bcf,2,5),(0x149feb,2,6),(0x14a38c,2,7),(0x14a577,2,8),(0x1499c4,2,9),(0x14a636,2,10),(0x1499c6,2,11),(0x149974,2,12),(0x38edc51e,2,36),(0x92ea85ab,2,54),(0xa4fae,3,3),(0x149ed2,3,4),(0x149e26,3,5),(0x149e61,3,6),(0x149d6f,3,7),(0x149f9c,3,8),(0x149d0d,3,9),(0x149f44,3,10),(0x14a058,3,11),(0x149cf7,3,12),(0xef74ec8c,3,54),(0xa5159,4,4),(0x14a11e,4,5),(0x149dc5,4,6),(0x149c6a,4,7),(0x149ae6,4,8),(0x14a49b,4,9),(0x149aff,4,10),(0x149ad7,4,11),(0x14a1c4,4,12),(0xa4ffb,5,5),(0x149d4d,5,6),(0x149c51,5,7),(0x149e5a,5,8),(0x149f8d,5,9),(0x149b54,5,10),(0x149dcc,5,11),(0x14a0a7,5,12),(0xa4fa6,6,6),(0x14a1bf,6,7),(0x149bcf,6,8),(0x149e34,6,9),(0x14a0c8,6,10),(0x149de1,6,11),(0x149b39,6,12),(0xa5891f7,6,47),(0xa4dd7,7,7),(0x14a066,7,8),(0x149f0f,7,9),(0x149d9e,7,10),(0x14a350,7,11),(0x149e1a,7,12),(0xa4a80,8,8),(0x149e12,8,9),(0x14a190,8,10),(0x14a1d5,8,11),(0x149d80,8,12),(0xa4f69,9,9),(0x149a51,9,10),(0x1499ec,9,11),(0x149f75,9,12),(0xa5115,10,10),(0x14a555,10,11),(0x1499be,10,12),(0xa4c94,11,11),(0x149a5a,11,12),(0xa5109,12,12),(0x4cd08b93,12,49),(0x55c1ffd3,12,58),(0x1974843,18,24),(0x3179bc1,18,55),(0x4f586bb7,22,36),(0x1bc28070,22,46),(0x11ee2e7c,22,56),(0x55e0bf1,24,25),(0x70bec67,24,31),(0x2bfa3c76,24,35),(0x7dc2b2,24,39),(0x136c50a5,24,43),(0xa090795,24,48),(0xe2b4dc2,24,56),(0x3c2df10,24,58),(0x83062bb,25,29),(0x1c3a03e5,29,35),(0x1da0840f,29,36),(0x497899,29,39),(0x5be377a,29,49),(0xb6df3d0,29,55),(0x151974a3,29,58),(0x459a008,31,55),(0x127d1fe,33,39),(0x135a6307,33,46),(0x7da6eda,33,48),(0x2b2a99c6,36,55),(0x62f9f234,36,58),(0xdc29c3,39,47),(0x1bd8d0a,39,55),(0x16ca24c,42,55),(0x3454051,43,46),(0x28e69094,43,47),(0x1e91f16c,43,48),(0x5077319,43,49),(0x14d69fcb,43,54),(0x26efa18c,44,55),(0x254986ca,45,49),(0x5a780f13,45,58),(0xf69f4df,46,50),(0x1857b139,47,48),(0x819f5b9,47,53),(0x3f399cb2,47,54),(0x149935a7,47,56),(0x3e7f22b6,48,48),(0x7eaf9f59,48,49),(0x4aa903ef,48,55),(0x64ef249a,48,56),(0x1601576,49,53),(0x29462dfe,49,56),(0xcb7ab82,52,54),(0x22de9fb9,53,55),(0x1292ce92,53,58),(0x4082508e,54,55),(0x152346bd,54,57),(0xbf3cd6f,54,58),(0xa3b7b79,55,55),(0x269262b2,55,58),(0x7c7ad843,56,57),(0x2c208d7c,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xebbe5c,![3,-1,-1,-2,2,-1,1,3,4,-1,-3,-4,-2]),(0x6e89b,![40,32,-4,-13,13,12,-36,-5,-8,-9,-34,-10,31]),(0x707d1,![23,-12,-34,-4,2,-5,12,18,37,-15,7,-40,-6]),(0x3456c78,![0,2,4,-2,-1,-3,1,4,0,-2,-1,-1,0]),(0x8c734,![40,7,-21,-13,-2,17,-22,-10,-10,13,-16,-3,27]),(0x6fbac,![9,-5,19,-6,29,2,-30,33,-24,-40,-12,-18,-10]),(0x11a41a,![8,-16,22,-21,24,-11,13,-19,36,-10,-40,17,9]),(0x11cdbd,![8,-23,-40,5,1,2,1,-3,32,10,7,-6,-17]),(0x14b8a6,![40,8,-14,-13,10,8,-32,13,-9,-7,-18,-18,12]),(0x4a20d4e,![3,4,2,-1,-2,1,-3,-2,-3,0,-1,2,4]),(0x9ca84,![29,14,26,-40,-2,-27,27,27,34,-16,-30,-27,6]),(0x2db18,![14,-5,-36,-7,40,12,3,-9,-10,28,-34,-21,18])]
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
theorem conclusion : AffineWireTree.Solves t6748 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6748

namespace W113Vega13.C00.N6749
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6749
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6749.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1d54c0bb25eac36d737c1396cff02773042,0x210010000111,[.raw 2 0x3df7fd5 32 0x13002283841360f350a340f2e322b03270e190a180a132e121a110a0d01e61b]⟩,⟨2,0x1f79ee4d4d3297c958668161b8d4815851e,0x210010001111,[.raw 2 0x3df7f55 12 0x1310130012b060135020c04]⟩,⟨2,0x82e25dfb178febceef61e0c0d531370e0,0x1211011000011,[.raw 2 0x1d75ff5 31 0x323a7d366431019630322e4b2d4b2c012a04271e131e12320e02de19012b02]⟩,⟨2,0xa44a269baf4db55c604cb781d674a00440,0x110021000111,[.raw 2 0x35fdfd5 23 0x130020604053a053805360530052e0a24061804120f11]⟩,⟨2,0x3209530a3cda4788fb72873977543c45c6,0x1010010201111,[.raw 2 0x1df7f55 16 0x13701320131012f012b020c0c013502]⟩,⟨2,0x227d29502ddaa94089c5bb0efc432050ac0,0x1001010200111,[.raw 2 0x1f77fd5 37 0x1320201d73801823701823628352d2b0229052801fa24019c20121e10190217341204dd1b]⟩,⟨2,0x2caf016774be969de7e87188dca35feb448,0x1001120111000,[.raw 2 0x1f5f57f 23 0x53a053805360530052e0a24061804120f110130020604]⟩,⟨2,0x24b3b30749442b18c93d93769e3e92668,0x1001101111002,[.raw 2 0x1f5d57f 10 0x1390131012b06013002]⟩,⟨2,0x14e796a36e85037bc0a36eee3e019a0e0d2,0x1010010200111,[.raw 2 0x1df7fd5 16 0x1370132012f020c0801350131012b06]⟩,⟨2,0x9e14bd1065c06bb7acc752781829259048,0x1120101010001,[.raw 2 0x17dddfd 12 0x13901360130060138020204]⟩,⟨2,0x1589a3c2c36160e8a4de9da13f82fe627bc,0x110101211000,[.raw 2 0x35ddd7f 37 0x1d73801823701823628352d2b0229052801fa24019c20121e10190217341204dd1b013202]⟩,⟨2,0x1431cd70a442f6e621cf58feda64aa67758,0x112101011000,[.raw 2 0x35ddd7f 6 0x13402013202]⟩,⟨2,0xec7fc80a7e9920a66a1d9f4ddb67a3df90,0x110001020011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x41cf3bdda5eb006bbebe5e71a3befa5784,0x110010000112,[.raw 2 0x35f7fd7 10 0x1300201390131012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6749.length) := [(0x2b15271f627a096cf3a68019987fb71da74,2,39),(0xded0f65a344f31801d00d636dcb020eadcc,2,54),(0x167d79e93e54cb044e40fb2d8e1e602c63fc,2,56),(0xbb725ac39b47964c40177ab1a60ba0c46fc,2,58),(0x7e1995b6c9791fa24f2683d1c8d0d36b7a8,3,24),(0xbe43eb5cbcd8981fdb7407ca1519e9afd4e,12,49),(0x7ca7b3739db0b133dc49d009fe1fbdf8c82,14,43),(0x1f32a662bb1f551b04df262b8a8adea8088,14,49),(0x8314710d1e2b72489b24159ab3caa80efaa,14,55),(0x26132e519eb02c8cbc6d0e865b6a9c16c24,14,56),(0x27bd2c4c47eaf7ad212e562306238333e3c,16,47),(0x30e6dd296486d713db4063287c6ed459f6e,16,49),(0x4b25a2ff78088fb4c827f80e0ab3b837254,17,54),(0x42b82f2ffcde782c7f88222948e0c0b56aa,17,55),(0x32fac4eebcbb01739ff6867dee67ef99b8,18,29),(0x363b06d089359e595bef8b819eae0616698,18,55),(0xce8f9b038adf509f0962f91b1c75b71934,18,57),(0x603968374640b2ed353cfff394865b712f0,22,36),(0x1e5410d933aefbcb6e9287cfd5bb751790c,22,43),(0xad754c210eb0626ad67b0e75b79c51bd3e8,22,46),(0xe7c4fe8c9757a2b7cb70ab390f76330860,22,48),(0x6aef3b62e4e19d8bcfef7fe30f7f886b18,24,36),(0x8c690304e7f905a6a4f2ccfa4a4d493d282,24,43),(0xdf72d66dce6d74393abee321ac628b337c,24,45),(0x288661656d0e62ae506b2a65a8f358d8ecc,24,46),(0x65907d6f0ca941953c3c7ecf8a8b741534,24,47),(0x3a987ab51a49e3b9c67627a277191e70b98,24,55),(0x46471e826349972730a1b98fd80290baf0c,28,54),(0x239fc3e39f8645b245f9335d2de2924704,29,43),(0x2d31c6c30f92e143cd956c63ce3046e770c,29,46),(0x1a359d5069721abfd7e3549628c7c9b7234,31,47),(0x475b11d69671ac188c3ce81cc8f2eadf888,31,48),(0x1bff7db2adc63e724a96863c826ba446798,31,54),(0x6c6c0bf1c8b54d6977c861c3deeb0e9916c,31,55),(0x2da7bb44d0eb4f761343b5fa3710ecb210,32,43),(0x334f2bd968e62e11958bc4b8d6b2f825a94,32,54),(0xd7d777104f381aad169390e39c85758eb98,33,36),(0x2a5624434d2b5db2dbf551ec18db9b2b0c,33,39),(0x7460f176a15ae3cd38824da03ca07c4b22a,33,43),(0x3282dca0079a5716d043a1c5054ac96e5fc,33,45),(0x2402eb8d7390526a9621846f51c4e429638,33,46),(0x6476d55a44ebad29b7252a0a08b21f73684,33,54),(0x7a3ebec4bd35f0cfd21d47758303b85ad08,33,58),(0x9c1a031aadc85117ed2134ebd2080f70ca8,35,48),(0xab26546c78a9ebd236779036cfe336d8c08,36,45),(0x61f8e18a93d140f4c572d707bd1ad4281e8,36,52),(0xa4503c0b686a270c0f3e83d850ba48699e4,36,57),(0x303fa3b0a1397884a731f0181fa3a31cba,39,47),(0x15675c6bbca345fd827d83324ef799618,39,52),(0x2a863b5d655c173430afe49dd77126adc4,40,47),(0xad93585ea088645d4ae3b6a0b17155907,42,49),(0x68effbd7bdf92360a50070fee02ce0f1db9,43,45),(0xb7e501a80a6a1c03d3683b335f8f9d1ce0,43,48),(0xfe2d0024718d69a6089f0fe2e6cda6733e4,43,54),(0x9c1ac65bd330333cea70d9bdaf97a278d4c,45,49),(0xff209194fd9bb8211ed719bd8e689f310c,46,47),(0xb49c50c2eec1c8b8b3d837b9c148e578f42,46,57),(0x6d138e4633d86e65f6e141e878e936a1218,47,48),(0x38bb374f69ea4e824322535b1b73ecc30e4,47,54),(0x4e6b685658d69e71375ed6171b5c05d6530,47,58),(0x11cb1edcc33ffd8170eecdd12a1e75701b8,48,48),(0x1ad0e4809880ccfb2305bcd8680dec1aaaf7,48,49),(0x95b417cf182b0e826ab57da3545556084cb,48,55),(0x393c61170ab1bcc8322cd131c79accf61de,48,56),(0x113d0fcaeb341d180eb367cbbef3918bf5a4,49,54),(0x53918d022f0ff059d5cf32f51a435bf6fb2,52,53),(0x5790e8963592d1f759fd8857aa7b17f507e,52,54),(0x17dac512524d8aeda26f6ba61f25d44e268,52,58),(0x534bb5d0dda86927c0634684b9e0c40d757,56,57),(0x2048a414ae740c1126cc3a4df14c89f9a7b,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3b236a01e112cd805926d9c5ca1045398,![30,30,-32,-14,-18,-40,38,15,-24,17,30,-12,29]),(0x98a6b6e3db04c3008ed831f9b8806308,![5,-40,-34,17,-15,11,-7,2,-8,22,37,14,-36]),(0x1aadb778558a5d33b853be52a78f7320,![4,-34,5,0,7,-29,29,31,36,-40,14,-27,-10]),(0x556fc1ba252568d66724f4336d565c408,![5,11,40,-14,21,-28,-9,20,-6,-19,-27,-1,32]),(0x5845a220b242bee9d99259f8299d23a40,![31,13,-33,4,19,2,-40,-2,14,-6,-5,-6,9]),(0x61457457a7d6117fb8a92db4743aa4dc0,![4,19,10,-40,13,4,3,-35,-13,-2,-11,25,21]),(0x22a69ed136316f61ca4789734b2ec2598,![12,29,34,-13,16,-27,9,24,22,-11,-40,-24,-15])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 162
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t6749 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6749

namespace W113Vega13.C00.N6752
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6752
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6752.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xa49bd3b71ece5383c,0x1010010201111,[.raw 2 0x1df7f55 8 0x138020004013502]⟩,⟨2,0x90074ae9715080a5e,0x210010001111,[.raw 2 0x3df7f55 12 0x1310130012b060135020c04]⟩,⟨2,0x631f4268b496d8e4a,0x100100211100,[.raw 2 0x37dfd5f 14 0x12b02013901380135013201310a]⟩,⟨2,0x8006b5d715769582c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xf9aca0486b2a457b2,0x120101010001,[.raw 2 0x37dddfd 10 0x1390201380134013206]⟩,⟨2,0xfbe8296c62e94b132,0x110101020001,[.raw 2 0x35ddffd 14 0x13902013801340132012e012b0a]⟩,⟨2,0x74f6224682db0baf2,0x110101011002,[.raw 2 0x35ddd7f 10 0x1390131012b06013202]⟩,⟨2,0x3b77437c1ab6100b0,0x10120101100,[.raw 2 0x3ddf75f 23 0x12f020536053319302d2e052d142b01270812040d2813]⟩,⟨2,0x271c4f36a948d690a,0x101101210001,[.raw 2 0x375ddfd 8 0x135020004013802]⟩,⟨2,0x39045fccde0b3ade8,0x1002110101100,[.raw 2 0x1fd775f 6 0x13702013302]⟩,⟨2,0xa20f074ff4ef7102,0x1001210101100,[.raw 2 0x1f7775f 19 0x137020536053014240a230221061d0219140f]⟩,⟨2,0x5eed45e07f3c90af6,0x1001010101112,[.raw 2 0x1f77757 10 0x1320131012b06013902]⟩,⟨2,0x255f26dd6a947b852,0x1001010121110,[.raw 2 0x1f77757 14 0x13801340132012e012b0a013902]⟩,⟨2,0x405602629627f3610,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020133020c04]⟩,⟨2,0xc445b157a59a7126,0x1001210101110,[.raw 2 0x1f77757 8 0x137020104013902]⟩,⟨2,0xe2b62b17cceca4520,0x1001010100112,[.raw 2 0x1f777d7 10 0x1320201390131012b06]⟩,⟨2,0x11d264c2d7c3343b74,0x210010000111,[.raw 2 0x3df7fd5 12 0x1300201350131012b020c08]⟩,⟨2,0x732e4c3e6e67a26a8,0x110020000111,[.raw 2 0x35fffd5 25 0x1300214361434052f052e052b0127061e10190e1810175015]⟩,⟨2,0x4da83d83e1816b818,0x1001121111000,[.raw 2 0x1f5d57f 25 0x14361434052f052e052b0127061e10190e1810175015013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6752.length) := [(0x2063615b5f75750912,0,45),(0x180137315024613370,1,14),(0x11beb440163fa3614,1,17),(0xc53cfa0c4ab2927088,2,25),(0x2582ee16df3a6fe278,2,39),(0x26edef4f0347daede4,12,54),(0x10b160453fbe06404,14,43),(0x3fda2211ceadd6c8,14,56),(0x35f5eef6d759d9e88,16,33),(0xd17f5ebcc6b32f60c,16,54),(0x5396d5508ccd45e664,17,43),(0x205ec01443b797894,17,56),(0x2e3d5c00cc27161c30,18,45),(0x5d5610a377f2d7ab0,18,51),(0x6f15c4d92383d0812,18,52),(0x18fbb14faf9a32db10,18,56),(0x58a1889f12370e9e6,19,54),(0xdfc91b1449022eddc,20,46),(0xeadca710abdb1354,20,54),(0x9e8d66a63fc51a3d6,22,43),(0x14c9042419d40306da,22,54),(0x1271cc3ab6700dfe4c,23,43),(0x78467238471ada764,24,25),(0x5e824c75841a4e6a8,24,31),(0x44e86a86b5a43fa048,24,36),(0x32da383c9ce61e2c38,24,43),(0x2c9cf510bf5b15966a,24,46),(0xf018e10ceea968c50,25,33),(0x31d410d70b85fd48a4,25,46),(0x19b033a42f3e9e8586,25,47),(0x254956818e13d7ceda,25,50),(0x4ba56abff9c03a99d8,26,48),(0x27a8ceb3b669b8918,29,29),(0x2cc7c2a332fc0ebb34,29,36),(0x167bf98a214f6c7ee,29,39),(0xa82f6aa71715b0336,29,53),(0x11f19faa67f8901fc0,31,43),(0x21a92659b60d52d614,31,46),(0x100286ddbdb60b0668,31,48),(0x1b28f1f0a6a091bb04,31,52),(0x4b984018c2d09bcb00,31,56),(0x200f60c60a74bcff28,32,36),(0x27564b682cdcf73d4,32,55),(0x1ec9f48453e8fd6720,33,36),(0xd575de494ad5c392,33,39),(0x1662dbf61ceaa17b4,33,43),(0xeaca83c96bd4fa6de,33,45),(0x217f83521c78f8831e,33,46),(0x2cf2bf374f6f347f18,33,48),(0x47bb5af2907f1892ae,33,54),(0x604dc67e16955d9910,35,45),(0x350b0330153074532,35,55),(0x2388f3c8e9fd6accb4,36,51),(0x5f3608e5acfc11de2e,36,52),(0x36c1f38bf75668810a,36,56),(0x45e093c1c5fd68ac1,39,50),(0xc7e14bb87207d8f5,39,54),(0x4007d889b19dbec05,39,55),(0x36609bfa8db3f399e,40,48),(0x4d915962723e9e165,40,49),(0x11605f7312c13bc5,42,43),(0x530fb476cd228d9f,42,46),(0x42f9bdf7dd8e80c579,44,57),(0x2cd7c2db9e67cfebf5,45,49),(0x741e078d7c78fb3e95,47,47),(0x91d71051b65252da77,48,48),(0x3cb4ba9107ac33eaa,49,49),(0x4801833e0ed3e42ed2,49,52),(0xd83dc19d171dff7c7,49,54),(0x1440ad953b641bb575,50,54),(0xa76730608085dc875a,50,56),(0x570297d8cf6b4f31a7,51,55),(0x8d7f5c086801481833,55,56)]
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
theorem conclusion : AffineWireTree.Solves t6752 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6752

namespace W113Vega13.C00.N6753
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6753
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6753.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3631869e0940beba766,0x210010000111,[.raw 2 0x3df7fd5 27 0x13002233923360a351934192b012801270a190a130e120a117817]⟩,⟨2,0x3f68d67111423debbde,0x1001010101120,[.raw 2 0x1f7775f 19 0x139020536053014240a230221061d0219140f]⟩,⟨2,0x5aded492bdfba26718,0x1010010201111,[.raw 2 0x1df7f55 8 0x138020004013502]⟩,⟨2,0x1aecf9aa13e6cdab978,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3d6736a4c51570416e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x8915ca996ae5b06a14,0x210010001111,[.raw 2 0x3df7f55 12 0x1310130012b060135020c04]⟩,⟨2,0xe9af2bf807d20b6b30,0x1201101111000,[.raw 2 0x1f5d57f 27 0x233923360a351934192b012801270a190a130e120a117817013002]⟩,⟨2,0x2c9f618ec0998fdf78,0x101101210001,[.raw 2 0x375ddfd 8 0x135020004013802]⟩,⟨2,0x1cc517272c65b79582,0x1002010100111,[.raw 2 0x1ff77d5 6 0x13202013402]⟩,⟨2,0xc5aeb83889b3ed88c6,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xfb211b2535e950aeea,0x1010010201110,[.raw 2 0x1df7f57 8 0x138020135020004]⟩,⟨2,0xa440ea47b12d5cee64,0x110121001110,[.raw 2 0x35ddf57 14 0x13901340130022402060a012d02]⟩,⟨2,0xd3c2a76b6f678ca658,0x1001210101100,[.raw 2 0x1f7775f 19 0x137020536053014240a230221061d0219140f]⟩,⟨2,0x2c66fe4fbf3b95bb7de,0x1001020110001,[.raw 2 0x1f7f5fd 14 0x12d02013901340130022402060a]⟩,⟨2,0x2f1ed47977d4be27a52,0x110101211000,[.raw 2 0x35ddd7f 25 0x14360a350a310f2f0f2b0a242823021f061d02191e15013202]⟩,⟨2,0x11bf44361b57e6f5980,0x1001120111000,[.raw 2 0x1f5f57f 14 0x1390134012d0224080130020604]⟩,⟨2,0x2380eda722828a98378,0x110101010021,[.raw 2 0x35dddfd 19 0x536053014240a230221061d0219140f013902]⟩,⟨2,0x50aacc135087ffe69e,0x1001121111000,[.raw 2 0x1f5d57f 27 0x5391e3605351934052f052e01270a1e1419141816176e17013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6753.length) := [(0x114854f5bde23637c614,2,25),(0x2122ba050ac9afa3850,2,30),(0x20cbb90fb988eb27bcc,2,39),(0xa3037c8dad31ed4ba78,3,22),(0x3da391afde2d98fbd94,14,36),(0x2d502a99f7d2eb2f74,14,48),(0x5df6c481a746f73b3f0,14,49),(0x5737cb2584c44f92082,14,54),(0x45979381fa5a99591a6,16,54),(0x29ecd238301e06c07cc,17,35),(0x6ba519dab06c2765286,17,43),(0x2e1717a6b08ce3da114,17,53),(0x1d1601cc7dea2d09cd0,18,24),(0x41631bd7b081d9edb4a,18,43),(0xca5cca5a30f368a824,18,52),(0x48eeece75a38ece7dd4,18,54),(0x4b34b01b132a4a633d0,18,57),(0x6ce610384e48ffbbbac,21,36),(0x1f532005029a2bb5e8,21,39),(0x79893af34b218998a4,21,49),(0x2096d5b7444328976aa,21,53),(0x7d312c1515611be4d0,21,57),(0x7ae1c5956a9721ccd5a,22,43),(0x2434d5761d99c8f0644,22,48),(0x7fb1c6e34092df2ba6e,22,57),(0xa54b54af84a695cc24,24,29),(0x54944c2668005f5bd88,24,35),(0x1b7e6ccd386b2b2e4698,24,36),(0x37e2580762ab1f186ae,24,48),(0x21a9ba9e0d1044a293c,25,33),(0x250882ba060e6c92852,25,50),(0x6f364cd3aed679c49cc,25,55),(0x1aa7ea53ee4cade5da6,26,43),(0xb32cf42971b6699c36c,26,45),(0x16d61643ad7cd0cd226,26,48),(0x5d0ed7568c4d411fad6,26,54),(0x3a15012c3387cb06d76,28,47),(0x8182f545071b9c327dc,28,54),(0xa9c6bf56c4a0460e78,29,29),(0x2fb6392852dccd8084c,29,36),(0x4d1fe8c7ab7daf90ec,29,42),(0x3ad70eb77c96d12997a,29,45),(0x7e392474bb5b18a77c2,29,46),(0x4c6fb185250d11bbd56,29,53),(0x29201deb4155f8d9af8,31,47),(0xd2da44b8b479acbd9c2,31,48),(0x25145aab34fdf36894c,32,53),(0x104251073f7dafc1734,33,35),(0x1136ac57c488ef34fee4,33,36),(0xe537920f918092eaca,33,45),(0x20e57192b9ef99997f8,33,48),(0xaea6817e086f499ea3c,33,54),(0x2c8ae01de4563afa79c,35,55),(0x6ce37e1a9a5fb9ca50,39,47),(0x505b0b1c7610618635,39,54),(0x2f55304aabd8bd0cb9,40,47),(0x93f2e8be89968d0d3,40,48),(0x712dd5950bbbf728b9,40,49),(0x1cbe2339d6163d0df7,40,54),(0x653223a7dbf3e9525,42,46),(0x86cb296da5138fd094,42,52),(0x378c62ad1537360ad6,42,54),(0x6d67d32c042b768be0,42,57),(0x451189e82aa59025fc,43,43),(0x2b723907369fc60ccf9,44,47),(0x2b397e4ee3bf8bffedc,44,55),(0x9907e4bf53b41aa8fa9,45,45),(0x8eff4493cfe009833ef,45,49),(0x25c8a26abc254bd5e21,45,52),(0x779d308bc009bcd7daf,47,47),(0x1599e84fcbd8b69f91f,47,52),(0x27b6e59a9082a969f21,48,48),(0x9dc34d441e2cf692c37,55,56),(0x10a0a34f0f4cbdebe5a8,56,57)]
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
theorem conclusion : AffineWireTree.Solves t6753 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6753

namespace W113Vega13.C00.N6756
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6756
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6756.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x9b9e83f283d8c6bc6c,0x210010001111,[.raw 2 0x3df7f55 12 0x1310130012b060135020c04]⟩,⟨2,0x9e7c303c8e3fdf48bc0,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b0205390a381436143119300f2d0a2c01270a2302190613040e3219]⟩,⟨2,0xc54895fc6240d8686ac,0x100100121100,[.raw 2 0x37df75f 23 0x12b0205390536052f0a2e0220021d02190216020d0f13]⟩,⟨2,0x1946a6d90e720fd2afc2,0x210010000111,[.raw 2 0x3df7fd5 12 0x1300201350131012b020c08]⟩,⟨2,0x178b9264abefaf97fb68,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d02013a020204]⟩,⟨2,0x76d06882f6b927fc120,0x110101211000,[.raw 2 0x35ddd7f 27 0x3c3a053823361e35232f01283c240182230a200c1c019615013202]⟩,⟨2,0x982d0c3eb7e3fb39ea4,0x110020000111,[.raw 2 0x35fffd5 28 0x130024b3a32363234322f322e322b0727032646193218641703a917]⟩,⟨2,0xec2c199eda97b23fc22,0x110101011020,[.raw 2 0x35ddd7f 6 0x13a02013202]⟩,⟨2,0x83205bb60de3a9b379a,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1390201350131012b06]⟩,⟨2,0x42633dfdb10c0c988ac,0x1012010001111,[.raw 2 0x1df7f55 10 0x1390131012b06013502]⟩,⟨2,0x1827ad1738139efeeca,0x1211011000011,[.raw 2 0x1d75ff5 29 0x5390a381436143119300f2d0a2c01270a2302190613040e3219012b02]⟩,⟨2,0x77e0ff53ddbf9c1c692,0x102101010001,[.raw 2 0x37dddfd 12 0x13802013a01390137022308]⟩,⟨2,0x2c919d77690166567fe,0x201101010001,[.raw 2 0x3f5ddfd 14 0x13802013701360130022302010a]⟩,⟨2,0x192848c9929740347ea,0x1001010200111,[.raw 2 0x1f77fd5 27 0x132023c3a053823361e35232f01283c240182230a200c1c019615]⟩,⟨2,0xb632398a0304b8efce,0x1001010100121,[.raw 2 0x1f777dd 6 0x13202013a02]⟩,⟨2,0x3ff7ac3f3d8fb7777c,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020133020c04]⟩,⟨2,0x2d34562821ebc96eeb8,0x10110201100,[.raw 2 0x3dd7f5f 12 0x12f0201380223020c020108]⟩,⟨2,0xebd742ba557b2daaa6,0x110120001110,[.raw 2 0x35dff57 12 0x13a0137013006012d020604]⟩,⟨2,0x335e303a8606fea35e8,0x1010210101110,[.raw 2 0x1df7757 10 0x12f020c020106013802]⟩,⟨2,0x91010bf417aa133c68e,0x110201010011,[.raw 2 0x35fddf5 19 0x536053014240a230221061d0219140f013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6756.length) := [(0x31bba7493e100365d58,3,40),(0x7a0ff8863a18cedfbd92,3,45),(0x64add0c22d838cda5ce,6,39),(0x41b5ddccd616307588ac,13,36),(0x64c24c066986fc75c72,13,43),(0xf6a5d74051fb5b0a458,17,50),(0x1d185a05b33c8df007f0,18,43),(0x20aec7c7e2aa9c91a22,18,46),(0x1889d12af0ec1c77717a,18,54),(0x7ee60692991f9407c10,18,57),(0x2db1056604f0025e6e06,18,58),(0x5f98fed2e308bcdd9d8,20,35),(0x2d51ae445d1325fe702,20,49),(0x637322804ff5227c974,21,25),(0x13256c3f6b3bf77dbbc,21,39),(0x14a6c76b8bf4f923bdc,21,58),(0x29702e5a4f23b996f322,22,43),(0xeb97bf0f80b52852c64,22,46),(0xfa618f9e4938bc1ecc6,22,48),(0x3027827c1487f37e63d8,22,49),(0x234f51481266a755e6ec,22,54),(0x23ed42dc35269485fed8,22,58),(0x2ab6d1d3f7f897bed7f0,23,48),(0x10634c679b42561603e0,24,35),(0x93af3fd6f4eef1d7cba,24,43),(0x180066cd32c0b2f998f8,24,54),(0xba09e31cb25e2d338cc,25,25),(0x317fa6c028596476aa40,25,36),(0x222f33f1f57a6e5d4a30,25,47),(0x915c1a34206df10260,26,48),(0x61946503e3e1010544,26,54),(0x3aa73cf54a93216c288,26,57),(0xb6faed54e745e5bf00c,27,36),(0x67d9f60798f3ac14960,28,58),(0x2e723cb3049563b592ac,29,35),(0x18ac679b63ff6d902d2c,29,36),(0x35dd32e18c426f029dc8,29,49),(0x2b17b2c46ac7e4242856,29,56),(0x53295d168c88b6caba0,29,58),(0x2652050aacfd24061aca,31,54),(0x29da7b4c690ca35d7408,31,57),(0x169efb132ba58cc863ee,31,58),(0x17e7b817624ab3eade6,32,39),(0x193ada1b6b96c0135e6,33,39),(0x626090551a487637646,33,48),(0x1b47680380cfd8e13e8e,33,54),(0x4373c2299c95ae0acfc0,33,58),(0x23b653c6c39b13c0c4d2,35,57),(0x4250602fad03a49674c,36,40),(0x1fe4ea18b1201063cc8,36,41),(0x9e20818184dec605f46,36,44),(0x9660747d28805a0ec18,39,57),(0x1a55b31b9022483479,40,48),(0x31b891474f22cac1c90,40,49),(0x42750e9d441f9fc16ae,40,56),(0x179d432191d303210ba,41,43),(0x8edd94d8c7a796de78,42,46),(0x147253567e298eb6dc1,42,58),(0x14dca71af51eb5136e34,45,45),(0x47373f6db168e2fe81bb,45,46),(0x3cdfe81e18a3334cbe4c,45,47),(0x6ca81754ac4640a0d634,45,48),(0xed7325edee0b96d6498f,45,49),(0x3db548c5e4c0ed0f8e82,45,56),(0x903d0c147c8379e81793,47,47),(0x1631464867ff2a438764,47,49),(0xc4779ec482a66ada32e7,48,48),(0x6edd56fac70161c93697,48,49),(0x1318ac843e5debc778e0,48,56),(0x281122e9f436872b6595,49,49),(0x114c39e0e30289a0250d,54,54),(0xfd2a5189f5d7c024761,56,58)]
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
theorem conclusion : AffineWireTree.Solves t6756 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6756

namespace W113Vega13.C00.N6758
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6758
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6758.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0x180a89123e5329e4acc8ad52,0x110101011002,[.raw 2 0x35ddd7f 31 0x1963b5a361e331e303c2f1e2d01280a210c20181d18160c1501cd19013202]⟩,⟨2,0x341e955d4fcefaf9e308e422,0x110101211000,[.raw 2 0x35ddd7f 30 0x2d3b46361434322f052b0127642350221020081e141d1219018719013202]⟩,⟨2,0x1b4291ab0e81180dd954a7f8,0x110201010011,[.raw 2 0x35fddf5 19 0x536053014240a230221061d0219140f013702]⟩,⟨2,0x8122a3ea67849dd6c489f24,0x100101011002,[.raw 2 0x37ddd7f 21 0x13b023c39012a012946220a200a1a0a160e157811]⟩,⟨2,0x1a677c14da426008b28aef4,0x100100211100,[.raw 2 0x37dfd5f 36 0x12b02643a32397d3601fa317d2f062a042701c82403c2230196225a1d64191e1503f41b]⟩,⟨2,0xdfe0a2e6ae75fc104b98a8c,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b020a3a1936053314311930052e0f2d142c01270813040e3c17]⟩,⟨2,0x73b5ce4ad8d62bcc58a1c56,0x100100121100,[.raw 2 0x37df75f 23 0x12b0205390536052f0a2e0220021d02190216020d0f13]⟩,⟨2,0x2fa7b295d032ba7cc5c399ec,0x100100111200,[.raw 2 0x37df57f 8 0x12b020139020604]⟩,⟨2,0x20475ac164e6315f88e112b0,0x100201011001,[.raw 2 0x37fdd7d 19 0x13b020f390a350a2402200219041402100f0f]⟩,⟨2,0x28dd9333faa1e078b2f8ab40,0x100200111100,[.raw 2 0x37ff55f 35 0x12b0202ac3a32397d3601fa317d2f01c82e012a092704d82401aa1d14191e1403f419]⟩,⟨2,0x441a94b13ff391b215b3d270,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020135020c020306]⟩,⟨2,0xa3b165793705b54b33703ec,0x1010010101112,[.raw 2 0x1df7757 12 0x13902240223020308013802]⟩,⟨2,0x101f12ce037be775317098e8,0x1211011000011,[.raw 2 0x1d75ff5 27 0xa3a1936053314311930052e0f2d142c01270813040e3c17012b02]⟩,⟨2,0x287ba2e2cba04bd5bcfaf4f6,0x1001020110001,[.raw 2 0x1f7f5fd 28 0x12d02283b1436143450304b2f732e232b072720210a1e021801a017]⟩,⟨2,0x25eb1ae5f074a214763a66c0,0x1012010001111,[.raw 2 0x1df7f55 8 0x139020304013502]⟩,⟨2,0x2d4514f3922cf53ed216a36a,0x110020000111,[.raw 2 0x35fffd5 24 0x13002053b2d362d34052f0227101e26192418221701b413]⟩,⟨2,0x3a3842043c41bd87f17e1d92,0x1001010101102,[.raw 2 0x1f7775f 21 0x13a0203040536053014240a230221061d0219140f]⟩,⟨2,0x2da7b842df2daca2b454c9d8,0x121001010011,[.raw 2 0x377ddf5 8 0x13302012f020c04]⟩,⟨2,0x11c98e12355750952fa2c980,0x1101201010001,[.raw 2 0x177ddfd 10 0x138020c04012f020104]⟩,⟨2,0x87be5af88ad7411865f6c6,0x10210101110,[.raw 2 0x3df7757 10 0x12f0201040138020c04]⟩,⟨2,0x846ccd8282df8bd8934042a,0x1010210101100,[.raw 2 0x1df775f 10 0x12f020c040138020104]⟩,⟨2,0x1f38b67562a5543142d7aa2,0x1010210101110,[.raw 2 0x1df7757 10 0x12f020c020106013802]⟩,⟨2,0xa7c028371407462783ef672,0x10120101100,[.raw 2 0x3ddf75f 29 0x12f02283b0f360f3337304b2e232d142b0327081a081308110c0d6419]⟩,⟨2,0x179989e6c3f9f90587b202ea,0x111001020011,[.raw 2 0x357dff5 12 0x13302012f012e012b020c08]⟩,⟨2,0x14895cb7139e0ee9ddd14906,0x1101001210001,[.raw 2 0x177ddfd 12 0x1380223020c06012f020104]⟩,⟨2,0x28435ec9dd7fcef8f6840a8,0x1001010200111,[.raw 2 0x1f77fd5 30 0x132022d3b46361434322f052b0127642350221020081e141d1219018719]⟩,⟨2,0x10fd167aa667da694b3d00ea,0x200101011001,[.raw 2 0x3fddd7d 27 0x13b02233905360f350530142b01271e230a2202190410060d2317]⟩,⟨2,0x7fb818bbd36eb06cd80b88,0x110120101100,[.raw 2 0x35df75f 27 0x3903003902f03db2b132810271e1e1e1b1e161e0f07b613012e02]⟩,⟨2,0xcabd8ff309ea7d04c950d5c,0x1001021010011,[.raw 2 0x1f7ddf5 27 0x12e0203903003902f03db2b132810271e1e1e1b1e161e0f07b613]⟩,⟨2,0xacdb91ba7fc6e3d8aeb488,0x1110100021100,[.raw 2 0x15dff5f 25 0x1390136012b06013b013501330132022f022e022302010211]⟩,⟨2,0x1d69ee877239520c6eb58bda,0x1110100021110,[.raw 2 0x15dff57 18 0x1390136012b0201080138012f012e022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6758.length) := [(0x1127b223c822451f3c55140c,1,39),(0x108402f017bf6af6737b22d4,1,40),(0xc2512de93d87052c5e7d91f8,13,48),(0x3632e67526b4638f670df10c,13,49),(0x5cd317c11b04f38bbc551892,13,59),(0x12e2f398a2d4148a823489a0,14,57),(0xe0fea802f28010f14a4c3ac,16,22),(0x75ffb181d3e1dd1ba67a0e92,16,48),(0x5fe3c3dab1a690459c8cd00,16,54),(0x3a914bb90ce69c9f4eb5538,17,17),(0x4782abc080de4ffda75e64da,17,43),(0x7c055ab051eccb68da9a0ed2,18,54),(0x1cce81dc06c2c178c5e8514,19,32),(0x8b0da333cc74a49c451f756,20,39),(0x48fb27cc109271751df4d0b0,21,25),(0x176630254c9dffda34098514,21,53),(0x128b51a4de6c6452e8cfce10,22,48),(0x4cd8002c11315b7ef0a67eb8,22,49),(0x9a571e0820ca5b5dfe534ac,24,24),(0x512212ee861a54b285e80bc4,24,25),(0x6cc05def1138f34b26c9aa8,24,35),(0xb6ddb07becbd99736f1bb9c,25,27),(0x4ea819e2ded93c11957e609c,25,29),(0x18daed54b6ac5384d80f6e8,25,42),(0x9ece87136bc16d4e4d28b2a0,25,53),(0x55a9add5ea4e325aee5943b8,26,26),(0x29bce58a5a4df9a7955b0b8c,26,45),(0xedeba6f41d4c93bc31e85732,26,54),(0x601f2b61492aba8c6f466a0,27,54),(0x4c613e39a77713f1461bea38,28,59),(0x68e6aef43a250b4aadc2db70,29,29),(0x3bc04330ce22f6369262db2,29,39),(0x112d53a1abb98b9a5353e03c,29,56),(0x8a85cc8d94b1f891c8feba38,31,48),(0x1d76bd589a99c50b05686dd8,32,39),(0x17a7f1504b8e3d825cf58628,32,58),(0x16af6a6c5cba71ca5ca8542,33,39),(0xb8a6e5626ef42e2221e9aa08,33,48),(0xf229ce448eb4a24e6513197e,33,54),(0x8c4edd869ecd00009f24914,35,41),(0x1dc60372204389001a80c09a,36,39),(0x10d55258baaf119493b485a,36,42),(0x35bc1201d0428983cb4d94f,38,43),(0x2c28fc9a414c392ceae9d21,38,46),(0x193d0d095b4baaa6b322e774,38,59),(0xa4892d9a3f6a8900faa15a,39,39),(0x99cff10e397a3e09b87d9ac,39,46),(0x409c66820f6f0d23f0b8b4aa,39,57),(0xb2fe6298808f8c84502d46f,40,46),(0x1686e52d0aa64e8861ca97a5,40,47),(0xb6fe1d3f3467f944acfec7,40,48),(0x20c4954f1e2bf950eb3c87c,40,49),(0xf45d9c43517e40e875ebd6b,40,51),(0xd849ed06f5d366d0886ad3e,40,54),(0x10e54736ac7e235fd994268b,40,57),(0x57f0d56731daabe5d4bd513,40,59),(0x22a9516e67edcd09d6a3d02,41,47),(0x19361cb80e4b9ee4caab21a3,41,59),(0x1830531a44f0142fd1ec20ca,42,46),(0x8b94c471d6f7c5912eeb541,42,54),(0x1a00cb91486c73d2db15b5f3c,47,47)]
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
theorem conclusion : AffineWireTree.Solves t6758 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6758

namespace W113Vega13.C00.N6760
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6760
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6760.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0xd9bffaca618a3713b7da0,0x110101001112,[.raw 2 0x35ddf57 10 0x13c0131012b06012d02]⟩,⟨2,0x2972bcf8bcab832ccdd98,0x210010001111,[.raw 2 0x3df7f55 12 0x1310130012b060135020c04]⟩,⟨2,0x6e1253d4df2c1e220fc40,0x100100111200,[.raw 2 0x37df57f 8 0x12b020139020604]⟩,⟨2,0x50e647d833e12d32a66aa,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b02143a1936053314311930052e052d142c01270813040d3c17]⟩,⟨2,0x13700848ebbd1ac35b0b2,0x100200111100,[.raw 2 0x37ff55f 33 0x12b02643a01fa397d384b377d3601fa317d2f012a092704d824781d641903f419]⟩,⟨2,0xeb2ee00af6dfa98434b34,0x210010000111,[.raw 2 0x3df7fd5 12 0x1300201350131012b020c08]⟩,⟨2,0x39d0a445f2797e7b09a60,0x110020000111,[.raw 2 0x35fffd5 25 0x1300214361434052f052e052b0127061e10190e1810175015]⟩,⟨2,0xc6d4c7cf6026c4dbd9120,0x110201010011,[.raw 2 0x35fddf5 19 0x536053014240a230221061d0219140f013702]⟩,⟨2,0x25bd6482252c8b7af8202,0x110101211000,[.raw 2 0x35ddd7f 27 0x538143605350a310f2f0f2b0a242823021e061d02191e17013202]⟩,⟨2,0x1543f559a7f2c734f620a,0x1010010201111,[.raw 2 0x1df7f55 14 0x1390131012b022402230a013502]⟩,⟨2,0x133e3ba78f545262d5292,0x101201010001,[.raw 2 0x377ddfd 12 0x13802013b0131012b022408]⟩,⟨2,0x6f8fd0bdba1fce70bf5ee,0x102101010001,[.raw 2 0x37dddfd 10 0x13802013b0131012b06]⟩,⟨2,0x52b1369d2d727d8beb66,0x102101110000,[.raw 2 0x37dd5ff 10 0x1350201390131012b06]⟩,⟨2,0x6967e486acdfc077946a,0x102101111000,[.raw 2 0x37dd57f 10 0x1350131012b06013902]⟩,⟨2,0x1a5e3ebf7d06c091e709e,0x121001010011,[.raw 2 0x377ddf5 8 0x13302012f020c04]⟩,⟨2,0x1d08b5065382ea07b5236,0x1010210101110,[.raw 2 0x1df7757 12 0x13b0131012b022408013802]⟩,⟨2,0x702d390dfdaf2bd6146a2,0x1001010100102,[.raw 2 0x1f777df 23 0x13a02053614310530142b14240a230221061d02191413]⟩,⟨2,0x79e12d67ee708cbca353c,0x1001010101102,[.raw 2 0x1f7775f 23 0x13a0131012b060536053014240a230221061d0219140f]⟩,⟨2,0x9c28a114a22187ea83f8,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020133020c04]⟩,⟨2,0x2a5a8c24e6a6b8ec3738,0x10210101100,[.raw 2 0x3df775f 10 0x12f020138020c020106]⟩,⟨2,0x9a96dfd3c0196c4dc4c2,0x10120101100,[.raw 2 0x3ddf75f 23 0x12f020536053319302d2e052d142b01270812040d2813]⟩,⟨2,0x5d2497d55d7934c33e68,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013302]⟩,⟨2,0x6e040cdc814a57c6a9610,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d02013c0131012b06]⟩,⟨2,0x4d38afddf698b444522ba,0x1001010111002,[.raw 2 0x1f7757f 10 0x131012d012b06013c02]⟩,⟨2,0x6a85cd7cead117313b314,0x10110201100,[.raw 2 0x3dd7f5f 12 0x12f0201380223020c020108]⟩,⟨2,0x379fcdf6ffd75549e206,0x10210101110,[.raw 2 0x3df7757 10 0x12f0201040138020c04]⟩,⟨2,0x890fb310f15f92c38ab2,0x100120110100,[.raw 2 0x37df5df 36 0x193a323601c83502f730192f192e01af2b0127042602ac240a204619501802de1b013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6760.length) := [(0x85232c790232ef12b1c90,1,17),(0xb71da73ac0d910fd6793a,2,39),(0x1e2303bed25a4e4783a3e,3,38),(0xc7a041e97ea11da159674,6,20),(0x4a14a69bb0c64eadc5bb6,6,39),(0x577d00fd250ccc7104fdc,13,58),(0x121bac5c1759023ea730f0,14,36),(0x9da735e7315f133c4a6e,15,43),(0x4f25b47989d144fc97628,16,33),(0xff215a38dd4d68807a568,16,46),(0xe28c74a60bb86b88313de,16,54),(0x645cf50cb32be6d8e5efa,16,58),(0xea38825c574bde2f861c,17,20),(0x3a15f3a6abe276505c088e,17,43),(0x2193ee9814892856ebdeeb,18,54),(0x42acd67387c3e86d80a,20,39),(0x8abade20cc159a9eaf3b1,20,54),(0x2fb5dd45c679f553f62ac,22,43),(0x2195f991dab94a8c66f168,24,35),(0x104c492bd06d55fec20d1d,24,54),(0x12e9b73583c2ce560600b4,24,58),(0x14a68e035ec01f893f890,24,60),(0x6fd16dfef93e23c63e510,25,25),(0xe9e1313298c90c8a2e5a4,25,35),(0xaa5f1e5a896f1f4eea946,25,58),(0x277279dced923d786027fc,26,35),(0x1aa760800502c9e72c169e,26,48),(0x17a1cecca17151a33d5f34,26,49),(0xb87b2919537888924864,26,54),(0x95cd37e8d0b03bed4edd0,27,36),(0x29036f41f03574f638635,27,54),(0x16776e4115f95953dde2dc,29,36),(0xb7b8efc802ad83212cf01,29,54),(0x28f2754f68bd9469004cb4,29,56),(0xf88bb4307d1015ff04cd4,29,60),(0x230a4ccb0c40ce84b26d14,31,48),(0x18a0984745ba48575a686e,31,54),(0x288f4100a914bdbb4e307e,32,55),(0x81784137f69af6c22d9c0,33,36),(0x1814c69e36b5156cfff74,33,43),(0x1a7b2629d4c547168364cc,33,48),(0x2482c40d0a5f6268a1f1ec,33,54),(0x16fcc68538a7b6bbb2834,35,40),(0x6f179f814b0172072ba1c,35,41),(0x13fe63818a7df0c485246,36,38),(0x5251891dc6270cf07fbe,38,49),(0x5171f1b71bff3d52433,39,39),(0x993b1d9a8d21ddcbe3eb,39,46),(0x1cfd30ebfffbc1cd567e5,39,47),(0xc55e4c97816f48ef97,39,49),(0xd634818801b3afe70bca,39,55),(0x591b8137dc2cf1c44aef6,39,57),(0xef4553e9de4fa3fb6bb8,39,59),(0x352af80d5a369ad2cb7fb,39,60),(0x20648542e9cbd0f96deda,40,48),(0x33c54ced1e7258ff282af,40,49),(0x9fea95c587325f903c25,40,56),(0x208ae5c755937cef60024,41,56),(0x854d44f291b8e44734d2,41,58),(0x19735aa0b7767eabcd27d,42,54),(0x3afabf68fcb5d074efef7,45,58),(0x676e3b6562fd6922a58c70,46,60),(0x46d3e3fe6a728e728574e9,47,47),(0x2e8189af80747a2537db2e,48,48),(0x268f6178b06b00a5e7b99e,49,52)]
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
theorem conclusion : AffineWireTree.Solves t6760 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6760

namespace W113Vega13.C00.N6761
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6761
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6761.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0x24c5987f7ebdf76613a3f2,0x1010010201111,[.raw 2 0x1df7f55 14 0x1390131012b022402230a013502]⟩,⟨2,0x6f6b279b0ed5ea8f9795ea,0x1001010101102,[.raw 2 0x1f7775f 23 0x13a0131012b060536053014240a230221061d0219140f]⟩,⟨2,0x1c906d23214529c8a9b81c,0x1012010001111,[.raw 2 0x1df7f55 10 0x1390131012b06013502]⟩,⟨2,0x1693210f2ff83e8c08a6e4e,0x1001010200101,[.raw 2 0x1f77fdd 29 0x13a02053c0a3605350a31052f0a2b14241e230220021e061d28011919]⟩,⟨2,0xbf70651c1fe4b1c4cccc62,0x1001010100102,[.raw 2 0x1f777df 23 0x13a02053614310530142b14240a230221061d02191413]⟩,⟨2,0x9e71ce0cbf2c9b8f4c0f8e,0x210010001111,[.raw 2 0x3df7f55 12 0x1310130012b060135020c04]⟩,⟨2,0x25ee4596131d01ef7121322,0x210010000111,[.raw 2 0x3df7fd5 25 0x13002283c143605350f3401270221061e0e1310120e117315]⟩,⟨2,0x1e1bb3358bf8f28d00e2dc0,0x110101020011,[.raw 2 0x35ddff5 21 0x536053014240a230221061d0219140f013c020204]⟩,⟨2,0x25846effbd96fcb23dbdc,0x100100211100,[.raw 2 0x37dfd5f 31 0x12b02143b143a19364631232f022a28246e230a22121d141902150413781b]⟩,⟨2,0x77f98c2192b5641211d3ce,0x100100111200,[.raw 2 0x37df57f 8 0x12b020139020604]⟩,⟨2,0x12d757dc7376b694ae41274,0x200100111100,[.raw 2 0x3fdf55f 33 0x12b02643c323a193901af367d3101963001af2c032a02270a193c13280e03a919]⟩,⟨2,0x6d7d9e9c98bacc905ad31e,0x100100121100,[.raw 2 0x37df75f 29 0x12b02053c1e390f360a310f2f0a2e04210620061d0e190218080d3719]⟩,⟨2,0x64765a8a91c0a97c413fd8,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013902]⟩,⟨2,0xc318fa5b3bacaf682fa6c0,0x110101020101,[.raw 2 0x35ddfdd 25 0x53a0a390a38053605300a240221062002190f13013c020104]⟩,⟨2,0x1fa40be657242656f2be1e,0x110101020111,[.raw 2 0x35ddfd5 23 0x53b053905380530052e0a240421042002130f13013c02]⟩,⟨2,0xb0e629b3011e04a3afc586,0x1001010121000,[.raw 2 0x1f7777f 23 0x13c02053b053905380530052e0a240421042002130f13]⟩,⟨2,0x178ca439becd843fb1c48,0x110101011012,[.raw 2 0x35ddd77 23 0x53614310530142b14240a230221061d02191413013a02]⟩,⟨2,0x2046a5fd74bd858b50914e,0x1012010101110,[.raw 2 0x1df7757 10 0x13b0131012b06013802]⟩,⟨2,0xa6004cdd7414c5d1a19078,0x110101211000,[.raw 2 0x35ddd7f 29 0x53c05380f3605350a310a2f0a2b142428230220021e061d1e19013202]⟩,⟨2,0x4d033905e50dce66206cda,0x102101111000,[.raw 2 0x37dd57f 10 0x1350131012b06013902]⟩,⟨2,0x67b3d897c4ba05ed53e668,0x110121000111,[.raw 2 0x35ddfd5 26 0x3730372e032a6e24082116201e1f1e1b0819080f01cd15013c02]⟩,⟨2,0xef723760b362f4c4ac746,0x100101211001,[.raw 2 0x37ddd7d 14 0x1380131012b022402230a013b02]⟩,⟨2,0x1251c9d24f93ef1ba8900ba,0x1210010101110,[.raw 2 0x1df7757 29 0x53c14361930052b01270a242823061a021604100a0c0a012819013802]⟩,⟨2,0x2115f94a1cc62affaac09e,0x1010210101100,[.raw 2 0x1df775f 10 0x12f020c040138020104]⟩,⟨2,0x2dde047f2e3cea25e28bbe,0x10210101100,[.raw 2 0x3df775f 10 0x12f020138020c020106]⟩,⟨2,0xff8fe6116d86395320bcc,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020133020c04]⟩,⟨2,0x334ef952f52cc6c6162d08,0x10120101100,[.raw 2 0x3ddf75f 33 0x12f020a3c05380a360533553001962e462b0327021902131c12020e160d01961b]⟩,⟨2,0x205217c836df9c10c342bb6,0x1001020111000,[.raw 2 0x1f7f57f 26 0x13c023730372e032a6e24082116201e1f1e1b0819080f01cd15]⟩,⟨2,0x108326139e52c1409b117fa,0x102101010001,[.raw 2 0x37dddfd 10 0x13802013b0131012b06]⟩,⟨2,0x55eab71c1e229ed924ecb8,0x1021110001,[.raw 2 0x3f7d5fd 18 0x138012f012e022308013701360130020108]⟩,⟨2,0x7e9f130b1f6db7448533fa,0x1101021010011,[.raw 2 0x177ddf5 33 0xa3c05380a360533553001962e462b0327021902131c12020e160d01961b012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6761.length) := [(0xad0306508fd664b7af5c10,2,39),(0x12da138b92a97c3bb5b28a6,6,39),(0x13ffd5237333d74d4106e14,13,48),(0x16f3cc52860719c5911e56a,15,43),(0x973ea451bbabcccb2f457e,15,54),(0x23cd20f12e451de46b231c,16,33),(0x4a123114217aacdc5a057a,16,48),(0x1d6235835f6399893b77318,16,54),(0x23f641ee8de98f867a80dc,17,39),(0x4d3fabea5a4fa14cbf864e6,17,43),(0x15839d6d0b713839aa1180,17,58),(0x20abe77ce5f2cfb470c8a70,18,54),(0x2478d9ec9281e32e46ad28,20,25),(0x1af9371872ca77b009e728,20,58),(0x1fa4ca47b65930b5a0f70,21,39),(0xe0805f8870bb0851955be0,22,25),(0x470ede8af0ac7ac3db394f6,22,48),(0x512def1a9ce6dee8559f0a,22,54),(0x1a7912af6321abbd3871d10,22,58),(0x48bf535228bbba76d45f978,23,35),(0x1baf58d5a3ef5280f48c628,24,35),(0x23ec203534d81a00875feb0,24,58),(0xcefbeec11b43e162c70af6,24,60),(0xd5e57b3d19007269663474,25,26),(0x160617069bcad651d037508,25,33),(0x6c7659266e20290a3b2396,25,47),(0xac76c06272377bda6283010,26,35),(0xc0884ec0679dd091bb39500,26,36),(0x16cace9f30c61d158e96eea,26,48),(0x47975ca43e71a162eb32db4,26,54),(0x16608cbf82f8908ea4a80a0,26,58),(0x6f69536c1bdd3c667e83c40,26,60),(0x159f42873cd677c5d727384,27,54),(0x1c438236e764367eb0e5bfe,28,54),(0x1ebd435763d2a9d10f41744,29,29),(0x4a123114217aacdc5a057a,29,44),(0xc777c3b8683bf953f86b30,29,53),(0x9ca1c3f69713b4f54697a74,31,48),(0x2665b5c29cdb658fba93edc,31,49),(0x338b678530e13f4a9fc3b0e,31,60),(0x1634966b4d66724b99b068,32,39),(0x8b7b5c0b1977e060d9f0e,32,47),(0x160dfc887d5a1a174474a9a,32,53),(0x3483ae09136bab4d18632b4,33,35),(0x485debd8df12d1927a0662,33,39),(0x8605e822500d820b3657d84,33,54),(0x7ebc1ac1c195c5989e0e22,36,38),(0x1cbd7aa3b97d0ecce9f2370,36,39),(0x1715e16be7b2dbe5a1f2e,38,43),(0x15243e522a7e48c48f9f74,38,60),(0x262291130c5db316aac3d0,39,46),(0x8546f73fd3f480e803f17b,39,57),(0xa9b91ea688ebc61fed56a2,39,59),(0x1812ddd445b7cc4dbddffa,40,48),(0x8289f42fc008642eed2705,40,49),(0x35f000e7da7c3b257f6118,40,54),(0x150e01106e5251de7e41ac,40,56),(0x1906fafc2aa3f9c7df765d,40,60),(0x417ec1268a54664f3eb48a,41,49),(0xd68cbc029fece86ce1f98ef,47,47),(0x2f9aaecaca91aaf3cc47f08,53,53)]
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
theorem conclusion : AffineWireTree.Solves t6761 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6761

namespace W113Vega13.C00.N6763
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6763
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6763.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x206d53cf65c466766fd3c12,0x110101011002,[.raw 2 0x35ddd7f 31 0x1963a5a361e331e303c2f1e2d01280a210c20181d18160c1501cd19013202]⟩,⟨2,0x5be74b086592b24433de2ca,0x110101211000,[.raw 2 0x35ddd7f 23 0x37391e3619331e2f01290a230a20021d0a165513013202]⟩,⟨2,0x81134c680ef41213dc35bbc,0x110201010011,[.raw 2 0x35fddf5 19 0x536053014240a230221061d0219140f013702]⟩,⟨2,0x899290dc36ce04eeaac741c,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b020a380f36143119300f2d01270a23021d02190413040e2817]⟩,⟨2,0x8e9bd0658779821711126ea,0x100101011002,[.raw 2 0x37ddd7f 23 0x13a0205320530052d0220021d0216021502140a0c0f13]⟩,⟨2,0x4452d80e48f1da007f78c8c,0x1211011000011,[.raw 2 0x1d75ff5 27 0xa380f36143119300f2d01270a23021d02190413040e2817012b02]⟩,⟨2,0x66746458139bc1c581019d8,0x100100121100,[.raw 2 0x37df75f 23 0x12b020f360f3305300a2f192e0a2d0221041504141e13]⟩,⟨2,0x3b461e965ea6e8a1f86e51e,0x112001010011,[.raw 2 0x35fddf5 6 0x13302013702]⟩,⟨2,0x17dc4bf7c45e2e6b609c3e8,0x121001010011,[.raw 2 0x377ddf5 8 0x13302012f020c04]⟩,⟨2,0x31eec812e1d07160d82028a,0x101201010001,[.raw 2 0x377ddfd 10 0x13802012f020c020106]⟩,⟨2,0x900158ec1a8c0a9ebc2f48,0x1011011002011,[.raw 2 0x1d75ff5 6 0x13102012b02]⟩,⟨2,0x2350ce49491fb1b7303f6a,0x1101201010001,[.raw 2 0x177ddfd 10 0x138020c04012f020104]⟩,⟨2,0xd7eb47f56d17e449f06c1c,0x1010210101100,[.raw 2 0x1df775f 10 0x12f020c040138020104]⟩,⟨2,0x32e614904d445ee90e4cd42,0x10120101100,[.raw 2 0x3ddf75f 29 0x12f02283a0f360f3323304b2e232d282b0327081a0813080e0c0d6419]⟩,⟨2,0x9099f432fa997737d7f912,0x111001020011,[.raw 2 0x357dff5 12 0x13302012f012e012b020c08]⟩,⟨2,0x58172bbe736106d338edd4c,0x1001010200111,[.raw 2 0x1f77fd5 23 0x1320237391e3619331e2f01290a230a20021d0a165513]⟩,⟨2,0x2f989db5e9eeccd2e633214,0x1001020110001,[.raw 2 0x1f7f5fd 28 0x12d02143a2d390f360f345f30412f5f2e07272621041f0c18019b17]⟩,⟨2,0x17af44246bae7a73d08b8a0,0x10210101110,[.raw 2 0x3df7757 10 0x12f0201040138020c04]⟩,⟨2,0x1fe9eacb3a780704f5bcda4,0x1101001210001,[.raw 2 0x177ddfd 12 0x1380223020c06012f020104]⟩,⟨2,0x8aaaf924d9052b6f06e722,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x55fad902b8af0f73666ff4,0x110120101100,[.raw 2 0x35df75f 29 0x3903003902f03db2b13280d2703261e1e1e1b1e161e1007b615012e02]⟩,⟨2,0x45200b4cdd8db281299e3e2,0x210010000111,[.raw 2 0x3df7fd5 12 0x1300201350131012b020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6763.length) := [(0x3d38954c0f132140588a56,1,42),(0xc179d884a58634898bea98,2,39),(0x132aeb136b7e0a571e28c44,13,22),(0x449d06f8303a687bed5d224,13,26),(0x165ca8bb959975aa85aee9de,13,48),(0xc0e6fd44c6d453e2427286e,13,49),(0x231ccc528a2a78e68242d20,14,14),(0x2d301c4fee4ff541737dd5a,14,54),(0x4a88c6d54e752f8898fd1e6,15,54),(0x127692fc9f41ea1ea9d3dc1c,15,58),(0x3d9df8ae6e78b7dbd1dbeb0,16,33),(0x419e43b6c2fdd74ba0cf37e,16,54),(0x1faa3133e0f32ee69a0cd70,17,17),(0x3832bbdb29a4e1556d26ee8,18,29),(0x135dd55dfd739bbeff83288,18,43),(0xa960c23fd4290f2aa3152de,18,54),(0x49029443dfc775171657b6c,19,33),(0xd92c860baf8ea6c8460fa4,20,39),(0x1ab318dc533d72f3dbd7830,21,25),(0x5fe4c0566ce6f4e86980c0,21,29),(0x2d6bdc32bb006efe3639b8,21,42),(0xcf3b5cb7bdd4bb4132bfa64,21,53),(0x86a291a2d716f301d336ccc,22,48),(0x2035faa67542495d6e6c840,22,49),(0x23aeb6d3325832f282b2398,22,54),(0x1cda53c16e43d6fec6375f0,24,24),(0x34979dcae8ffce8e4d77cdc,24,25),(0xf8d7e90b46abb488ea5262,24,39),(0xda01d29852ce6430815e726,24,45),(0x1194410451831063227aa5c6,24,57),(0x20c6d618729f04e687c648,25,25),(0x347664cb03f8f0c1368243c,25,26),(0x59c216ae255183fc5237cc4,25,29),(0x5091b727cfc892df44c91e8,26,26),(0x40d1d59770ab628fa2d677e,26,45),(0x269659c6437db069c5415eec,26,58),(0x3ee17e68823ba55d3010764,28,58),(0x9f79217171bae4f5cb2868,29,29),(0x90f9195c9dfb688de35a9c,29,39),(0x150337529d60b1ea6de227f6,29,49),(0xcdc97f004a2c9106c6245e0,29,56),(0x24596039ff1cc72916ecf830,29,58),(0x9f84dfea0ee6a293394f7ec,31,48),(0xa908f727fd7fe2a94c002fe,31,54),(0x2c54dd08d0f7b38323842a4,32,32),(0x124810faa3d71aeac4d0cc4,32,42),(0x10abffca1722cfd25965ea3a,32,53),(0x650167c71d5b88e697336b6,32,57),(0xf896a7920e58cc3a69194a,33,39),(0x13968b0bce727a072f04d2d8,33,48),(0xcd2756a882952346c67e608,33,57),(0xfb753901f7cd1c0c3f96da6,33,58),(0x19a0a5853bb94623953a4ca,35,41),(0x217738e95fb375c308cab25,38,58),(0x10eb7c2d72c41a88bcdfc2d,39,46),(0x1075b8970087586ab3ff13f,39,47),(0x1e18a2a85e9a9ecedc5748f,39,48),(0x153d9f0650ffc5b2208bc4b,39,54),(0x24d3ec6170457073d85e336,40,46),(0x2708bbac9707e14ec475e1,40,47),(0x1286c58b90c0882901c26ee,40,48),(0xeca76937c97d6a3582a4ee,40,52),(0x1b1f9ba167d3c831efa6238,40,54),(0xda5cd2a7a9d02c8528ef78,40,58),(0x9c286634f0d5390e48365a,41,46),(0xc1a3c5fbea50e502e446bc,41,48),(0x329ecc0df5004a245c1ed96,42,46),(0x24e27232858b989f8a8f058c,47,47),(0xe98a7111bd3ee0653d0042b,49,52),(0xa3f5a1cda5057abf05d1f3b,52,52)]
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
theorem conclusion : AffineWireTree.Solves t6763 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6763

namespace W113Vega13.C00.N6764
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6764
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6764.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,40175,0x110101211000,[.raw 2 0x35ddd7f 23 0x37391e3619331e2f01290a230a20021d0a165513013202]⟩,⟨2,0x27482,0x100101211001,[.raw 2 0x37ddd7d 8 0x139020004013a02]⟩,⟨2,0x1ff17,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b020a380f36143119300f2d01270a23021d02190413040e2817]⟩,⟨2,14492,0x100100121100,[.raw 2 0x37df75f 27 0x12b02053a0a3605330a2f142e052d0221021d02160215020d1917]⟩,⟨2,77906,0x210010001111,[.raw 2 0x3df7f55 12 0x1310130012b060135020c04]⟩,⟨2,4872,0x1211011000011,[.raw 2 0x1d75ff5 27 0xa380f36143119300f2d01270a23021d02190413040e2817012b02]⟩,⟨2,0x292ce,0x1001010200111,[.raw 2 0x1f77fd5 23 0x1320237391e3619331e2f01290a230a20021d0a165513]⟩,⟨2,10228,0x201101010001,[.raw 2 0x3f5ddfd 14 0x13802013701360130022302010a]⟩,⟨2,7470,0x1001210101100,[.raw 2 0x1f7775f 19 0x137020536053014240a230221061d0219140f]⟩,⟨2,3386,0x1201101111000,[.raw 2 0x1f5d57f 12 0x1350131012b020c08013002]⟩,⟨2,0x1afd8,0x210010000111,[.raw 2 0x3df7fd5 12 0x1300201350131012b020c08]⟩,⟨2,45320,0x1001121111000,[.raw 2 0x1f5d57f 26 0x5392d362d34052f052e0227101e24192418241701b915013002]⟩,⟨2,0x36fb9,0x110201010011,[.raw 2 0x35fddf5 19 0x536053014240a230221061d0219140f013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6764.length) := [(8430,0,0),(17739,0,1),(18153,0,2),(17531,0,3),(17562,0,4),(17499,0,5),(18345,0,6),(18342,0,7),(17879,0,8),(18046,0,9),(17878,0,10),(17705,0,11),(17509,0,12),(0x282585,0,46),(0x1be086,0,48),(0x124a66,0,56),(0x15e493,0,57),(8595,1,1),(17634,1,2),(17864,1,3),(17943,1,4),(17772,1,5),(17678,1,6),(18209,1,7),(17428,1,8),(17825,1,9),(17879,1,10),(17804,1,11),(17572,1,12),(0xa558c,1,49),(8774,2,2),(17758,2,3),(17917,2,4),(18016,2,5),(17598,2,6),(17701,2,7),(17724,2,8),(17515,2,9),(17973,2,10),(17632,2,11),(17810,2,12),(0xcd47e,2,46),(0x21024c,2,57),(8497,3,3),(17673,3,4),(18034,3,5),(18310,3,6),(17833,3,7),(18220,3,8),(17319,3,9),(18327,3,10),(17044,3,11),(17622,3,12),(0x346e7a,3,45),(0xd7a14,3,48),(8836,4,4),(17763,4,5),(17993,4,6),(17794,4,7),(17965,4,8),(17818,4,9),(17826,4,10),(17705,4,11),(17779,4,12),(8782,5,5),(17834,5,6),(17935,5,7),(17683,5,8),(18118,5,9),(17533,5,10),(18094,5,11),(17800,5,12),(8602,6,6),(17615,6,7),(17454,6,8),(17923,6,9),(17527,6,10),(18136,6,11),(17972,6,12),(0x8a943,6,46),(8637,7,7),(17973,7,8),(17598,7,9),(17762,7,10),(17815,7,11),(18027,7,12),(8700,8,8),(18006,8,9),(17549,8,10),(18112,8,11),(17774,8,12),(8733,9,9),(18138,9,10),(17355,9,11),(17837,9,12),(8658,10,10),(18327,10,11),(17891,10,12),(8545,11,11),(17640,11,12),(8844,12,12),(32586,13,56),(0x495c6,17,54),(0x570f0,18,54),(0x27f41,20,54),(71674,21,54),(51740,23,54),(0x4ad6f,24,54),(45902,25,36),(0x55e59,25,43),(0x6b090,25,49),(0x543be,25,56),(0x48121,26,48),(0x67dc8,29,49),(0x4d4de,29,50),(0x1c915,29,55),(0x55219,29,56),(0x8594c,31,54),(0x1bbf7,31,56),(0x777c8,32,36),(35977,32,56),(13457,33,39),(69566,33,45),(0x8d31a,33,48),(52362,33,54),(72973,33,55),(72058,33,56),(0x10f855,33,57),(0x2350df,35,36),(0x1453ab,35,56),(0x3af61,35,57),(0x25fddd,36,46),(0x2e8d2a,36,48),(0xe2b7c,36,51),(77492,39,43),(40302,39,47),(24869,39,49),(9464,41,56),(0x8c180,43,45),(19525,43,58),(0x2a2b8,45,48),(0x120c68,45,57),(0x51200,46,46),(0x55e5c,46,47),(0x1da05,46,48),(78977,46,49),(0x113f48,46,50),(0xc62a5,46,55),(0x2de4d,47,47),(0x180a03,47,55),(0x4731e,47,57),(0xda654,48,48),(0x1d5388,48,49),(0xd602b,48,56),(73345,48,57),(0x23812,49,49),(0x96077,49,51),(0xbdd7c,49,54),(0x31cb2,49,57),(0x1efe1,51,55),(87268,52,54),(0x1a9ea,54,54),(53316,54,55),(0xdb865,54,56),(0x41eb9,56,56),(0x102b66,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1382,![40,8,-18,1,7,17,-18,-26,4,-18,6,-6,11]),(1531,![4,-40,-17,0,12,7,-11,23,-20,-5,12,-10,-11]),(654,![12,-5,3,40,7,-12,-26,-1,-22,21,-27,35,9])]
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
theorem conclusion : AffineWireTree.Solves t6764 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6764

namespace W113Vega13.C00.N6769
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6769
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6769.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,60902,0x210010001111,[.raw 2 0x3df7f55 12 0x1310130012b060135020c04]⟩,⟨2,81728,0x210010000111,[.raw 2 0x3df7fd5 12 0x1300201350131012b020c08]⟩,⟨2,66551,0x1012010001111,[.raw 2 0x1df7f55 6 0x13702013502]⟩,⟨2,49454,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,65031,0x110020000111,[.raw 2 0x35fffd5 16 0x1300201350131012f012e012b020c0c]⟩,⟨2,84218,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1c4ad,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020133020c04]⟩,⟨2,0x18e90,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,39692,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013302]⟩,⟨2,0x291b3,0x110101011002,[.raw 2 0x35ddd7f 6 0x13802013202]⟩,⟨2,50452,0x101101210001,[.raw 2 0x375ddfd 23 0x5380a360a35052d0a240220021d0412020e1413013a02]⟩,⟨2,737,0x110101021100,[.raw 2 0x35ddf5f 8 0x13902012d020104]⟩,⟨2,65501,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020139020104]⟩,⟨2,43655,0x1001010120011,[.raw 2 0x1f777f5 8 0x12d020104013902]⟩,⟨2,5791,0x1010010201110,[.raw 2 0x1df7f57 23 0x13a0205380a360a35052d0a240220021d0412020e1413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6769.length) := [(3627,0,0),(7567,0,1),(5554,0,2),(5460,0,3),(6633,0,4),(5359,0,5),(7626,0,6),(7230,0,7),(6424,0,8),(6356,0,9),(5965,0,10),(5294,0,11),(7554,0,12),(3715,1,1),(5367,1,2),(5839,1,3),(6936,1,4),(5174,1,5),(7097,1,6),(7443,1,7),(6147,1,8),(6193,1,9),(5784,1,10),(5413,1,11),(7765,1,12),(0xe3e45,1,57),(3390,2,2),(7490,2,3),(6407,2,4),(7035,2,5),(5164,2,6),(4908,2,7),(6569,2,8),(6583,2,9),(6717,2,10),(7646,2,11),(5016,2,12),(3221,3,3),(5623,3,4),(7079,3,5),(6082,3,6),(5360,3,7),(6401,3,8),(6413,3,9),(6845,3,10),(7182,3,11),(5944,3,12),(0xf2f1e,3,29),(0x334057,3,45),(0x20e79,3,52),(0x1000da,3,55),(0xc8205,3,56),(0x1143ea,3,57),(0x27a21c,3,58),(3282,4,4),(6070,4,5),(6919,4,6),(6733,4,7),(6276,4,8),(6184,4,9),(5862,4,10),(5925,4,11),(7181,4,12),(3700,5,5),(5285,5,6),(5499,5,7),(6396,5,8),(6434,5,9),(6712,5,10),(7217,5,11),(4901,5,12),(3418,6,6),(7792,6,7),(6046,6,8),(6078,6,9),(5911,6,10),(5174,6,11),(7320,6,12),(3435,7,7),(6823,7,8),(6881,7,9),(6031,7,10),(5184,7,11),(6858,7,12),(3013,8,8),(6026,8,9),(6280,8,10),(6234,8,11),(6541,8,12),(3039,9,9),(6288,9,10),(6250,9,11),(6605,9,12),(3465,10,10),(6743,10,11),(5763,10,12),(3861,11,11),(5692,11,12),(3861,12,12),(0x158412,12,43),(0xaf6ee,12,46),(0x1b00c,18,46),(4207,21,39),(0x4af35,22,36),(0x9133c,24,35),(0x4a47b,24,36),(0x57f2e,24,58),(0x34eaf,25,36),(83395,26,36),(0x1d236,29,31),(0xb39c8,29,36),(84889,29,43),(0x77f92,29,46),(1611,29,48),(0x43dbb,32,36),(19776,33,39),(13078,33,52),(0x13e8a3,34,36),(0x28b8fc,35,36),(0x95215,36,43),(0x85c6a,36,45),(0xcb0e6,36,47),(0x17d801,36,56),(0xf973c,36,58),(492,39,45),(2026,39,47),(32954,39,55),(4643,39,56),(10667,39,57),(14812,39,58),(0x10182b,43,56),(0x564c9,43,58),(0x4b7d0,44,55),(0x6167d,45,46),(0x94446,45,48),(0x1288c0,45,49),(0xb1545,45,54),(0x97ab1,46,48),(0xacdb6,46,49),(0xd4d2c,46,50),(0x51c23,46,55),(0xa5931,47,49),(0x26e51,47,54),(22668,47,58),(0xfe76d,48,48),(0x11b67d,48,49),(0xf6709,48,54),(36203,48,55),(0x71e30,48,56),(0x3131d,48,58),(98243,49,52),(78887,49,55),(0xb9d67,49,57),(0x6d389,50,58),(0x9e3cf,52,54),(0x45b00,52,55),(0xd0039,52,56),(0x19da4f,53,54),(0x95120,54,57),(0x145575,54,58),(21129,55,58),(0x45f8f,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(453,![18,-11,-29,40,24,-14,-33,14,-7,-7,-3,2,-14]),(680,![1,18,16,13,14,-18,-9,-25,-2,-2,-11,32,40]),(610,![1,-13,31,-2,-14,8,-20,40,-30,-30,-4,-7,25]),(1194,![5,6,-3,22,-30,-18,10,2,-1,-1,40,1,6]),(256,![39,39,-38,-27,18,-37,37,36,0,0,-18,-39,40])]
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
theorem conclusion : AffineWireTree.Solves t6769 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6769

namespace W113Vega13.C00.N6770
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6770
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6770.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,44562,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,95852,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,44005,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,85410,0x10110201100,[.raw 2 0x3dd7f5f 12 0x12f02013a0223020c020108]⟩,⟨2,22578,0x101201010011,[.raw 2 0x377ddf5 10 0x13a020104012f020c04]⟩,⟨2,0x1f00d,0x110101011002,[.raw 2 0x35ddd7f 6 0x13802013202]⟩,⟨2,30103,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013302]⟩,⟨2,88269,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020139020104]⟩,⟨2,5988,0x1001010100112,[.raw 2 0x1f777d7 6 0x13202013802]⟩,⟨2,69043,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,9942,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,13693,0x1101201010011,[.raw 2 0x177ddf5 10 0x13a020c020106012f02]⟩,⟨2,36714,0x1121001010011,[.raw 2 0x177ddf5 8 0x133020c04012f02]⟩,⟨2,65607,0x101201010001,[.raw 2 0x377ddfd 10 0x13a02012f020c020106]⟩,⟨2,387,0x10210101100,[.raw 2 0x3df775f 10 0x12f02013a020c020106]⟩,⟨2,41,0x110101011200,[.raw 2 0x35ddd7f 6 0x13902013202]⟩,⟨2,31737,0x1001010100211,[.raw 2 0x1f777f5 6 0x13202013902]⟩,⟨2,58478,0x1001010120011,[.raw 2 0x1f777f5 8 0x12d020104013902]⟩,⟨2,72656,0x210010001111,[.raw 2 0x3df7f55 12 0x1310130012b060135020c04]⟩,⟨2,47150,0x1012010001111,[.raw 2 0x1df7f55 6 0x13702013502]⟩,⟨2,13502,0x210010000111,[.raw 2 0x3df7fd5 12 0x1300201350131012b020c08]⟩,⟨2,37296,0x110020000111,[.raw 2 0x35fffd5 16 0x1300201350131012f012e012b020c0c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6770.length) := [(2939,0,0),(6914,0,1),(6595,0,2),(5858,0,3),(6100,0,4),(6579,0,5),(6938,0,6),(5935,0,7),(6161,0,8),(6208,0,9),(6154,0,10),(6334,0,11),(6324,0,12),(2734,1,1),(5389,1,2),(6894,1,3),(5938,1,4),(5892,1,5),(5526,1,6),(7595,1,7),(6291,1,8),(6321,1,9),(6920,1,10),(5302,1,11),(6790,1,12),(0x21a9d,1,36),(0xad41b,1,58),(2989,2,2),(6443,2,3),(6625,2,4),(6098,2,5),(5557,2,6),(6502,2,7),(6364,2,8),(6355,2,9),(6233,2,10),(6357,2,11),(5795,2,12),(3063,3,3),(5450,3,4),(6587,3,5),(6866,3,6),(6613,3,7),(6163,3,8),(6170,3,9),(6506,3,10),(5778,3,11),(6992,3,12),(0x24b972,3,45),(0xa7617,3,46),(0x5bce7,3,48),(0xee580,3,52),(63531,3,56),(3480,4,4),(6598,4,5),(6380,4,6),(5431,4,7),(6238,4,8),(6330,4,9),(5608,4,10),(6990,4,11),(5164,4,12),(3002,5,5),(5800,5,6),(6282,5,7),(6347,5,8),(6284,5,9),(6222,5,10),(6367,5,11),(6221,5,12),(2686,6,6),(7087,6,7),(6331,6,8),(6334,6,9),(6578,6,10),(5754,6,11),(6494,6,12),(4212,6,20),(0xaadc7,6,34),(3180,7,7),(6138,7,8),(6133,7,9),(6721,7,10),(5833,7,11),(7455,7,12),(3140,8,8),(6272,8,9),(6186,8,10),(6379,8,11),(6141,8,12),(3138,9,9),(6196,9,10),(6374,9,11),(6154,9,12),(3306,10,10),(5786,10,11),(7134,10,12),(0x26c37a,10,36),(3455,11,11),(4970,11,12),(3839,12,12),(0x405bb1,12,43),(0x8d12c,12,46),(0x99880,12,54),(0x167eda,12,58),(1346,18,46),(0x5b6ff,19,46),(41657,20,35),(1032,22,39),(0xafba5,24,35),(615,25,39),(59085,29,43),(0x754f8,29,49),(0x4ddf0,29,58),(15789,33,39),(38630,33,58),(0x9d56e,34,36),(0x1456e0,34,46),(0xbd711,35,36),(41100,35,39),(5237,35,45),(0x2f69b,35,47),(0xe2c5d,35,48),(0xcdc45,36,36),(17918,36,45),(0x3db3e,36,47),(0x123658,36,48),(0x9b7cc,36,51),(0x1c3c61,36,52),(50601,39,55),(0x1c992,43,49),(0x1098b9,43,56),(0x99b88,45,46),(0x8538e,45,48),(0x17359c,45,49),(0xa42eb,46,48),(0x135479,46,49),(0xd5eaf,46,50),(0x674b9,46,58),(0x224ad,47,47),(0xe6a84,48,48),(0x1a04e9,48,49),(0x4232f,48,54),(0x3ee47,48,55),(61995,49,51),(0xaff13,49,52),(0x21741,49,55),(0x1a1c7e,49,57),(0x41243,51,58),(0x832de,52,54),(0x7c1e4,53,54),(11855,54,57),(15845,55,58),(0x5908b,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(9823,![0,2,4,-3,-2,0,2,-3,1,1,-1,0,1]),(452,![9,37,3,40,15,-28,-8,-22,4,0,1,16,23]),(687,![25,-40,-26,18,12,-15,-37,26,4,4,7,-11,-6]),(588,![19,6,3,14,18,-33,-3,-23,-1,-1,-4,33,40]),(678,![2,-1,-9,38,-5,-15,28,-23,0,0,40,4,-33]),(3248,![1,21,-10,18,-27,-4,9,25,-3,-3,20,-28,40])]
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
theorem conclusion : AffineWireTree.Solves t6770 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6770

namespace W113Vega13.C00.N6771
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6771
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6771.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3df972dc048,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x59230d9b4da,0x1011010200011,[.raw 2 0x1d77ff5 10 0x139020a04012b020604]⟩,⟨2,0xbba847517ce,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x26683689dd4,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x6b8a1e0ad2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x57b67337080,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0xa61faf34c4a,0x110101011002,[.raw 2 0x35ddd7f 6 0x13802013202]⟩,⟨2,0x2d580df9c5c,0x1001010100112,[.raw 2 0x1f777d7 6 0x13202013802]⟩,⟨2,0x67d568a4ffa,0x110021000111,[.raw 2 0x35fdfd5 18 0x13002060401390134012f012e012b020c0c]⟩,⟨2,0x6994c6a4908,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13902012a012901280127012614214620141a01af11]⟩,⟨2,0x179e010a822,0x1001010100012,[.raw 2 0x1f777f7 8 0x139020138020204]⟩,⟨2,0x31d485eaec6,0x1121001010011,[.raw 2 0x177ddf5 8 0x133020c04012f02]⟩,⟨2,0x8b0f4ba9b1c,0x1000110121100,[.raw 2 0x1fd775f 12 0x12f012e012b020c08013302]⟩,⟨2,0x29d5168f8aa,0x210010000111,[.raw 2 0x3df7fd5 12 0x1300201350131012b020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6771.length) := [(0x14e7ea9ee404,1,31),(0x3db1e6c1aa31,1,49),(0x1888c4357bbc,1,52),(0x704ad8df14,2,14),(0x791c3044744,2,39),(0x120009c9904b8,3,12),(0x60720c84db34,4,57),(0x723fd2f40fe5,10,49),(0xb4274c2a60c,12,24),(0x77604b480ea4,12,43),(0x7d641cc6b74c,12,48),(0x7087ab74f592,12,55),(0x2a933e5ebab8,13,36),(0x560a55384d6,13,46),(0x1311e70288c,14,21),(0x18c48fad1da,14,46),(0x7ced5c25ce4,14,54),(0x1c2433793c4,15,36),(0xbc07367c7a,15,48),(0x1cca3b8c5c4,15,49),(0x2a2bf29daec,16,36),(0x1809d51459a0,20,36),(0xdd9c52954d0,20,46),(0x27c2da8d125,20,49),(0x246ce11dbfec,20,57),(0x1e8117f3ed8,21,54),(0x1091cd1dbfd6,24,43),(0xc014bae34f6,24,46),(0xb47f7b7ca92,24,48),(0xade04482910,25,57),(0x3647416a2c,26,57),(0x4159775cc8a,29,31),(0x3b7c250f66d,29,46),(0x163e2e4b6982,29,52),(0x1510de47b6d,29,53),(0x59d1eee3ed,29,54),(0x7e355924650,29,57),(0x128b8aa65130,33,36),(0x1167b64184a6,33,52),(0x2ab8848703e0,33,57),(0xe1d27b2c9a4,35,47),(0x42e2146b8017,36,49),(0x3c067a6708ce,36,51),(0x54ef31ff3528,36,55),(0x6c7f47d94b66,36,56),(0xfea321b7fc,38,48),(0xee15775fe8,39,54),(0x1d1ad0f20af,39,55),(0x1a7d8412cd4,40,46),(0x2f4f6975644d,43,43),(0x3f14aaaf03cc,43,45),(0x1f847d945554,43,47),(0x4ccf9a218ba6,43,52),(0x70f6a59a2da8,43,55),(0x36d3dd42f521,43,56),(0x1af05c81c2fe,45,46),(0x942a8d95a28,45,47),(0xdf12da8e4a5,45,48),(0x49a5401ceefc,45,49),(0x56ab38c710c0,45,57),(0x43c71d69a0,46,49),(0x5e668d7af899,46,55),(0x63614a4338b6,47,47),(0x13376a76bc81,47,56),(0x462eef730c03,48,48),(0x731898c022b7,48,49),(0x1b441145255c,48,55),(0x6f6bcf5ff5f,48,56),(0x9cdb020d6fb3,49,52),(0x489e007a260f,49,55),(0x1c7a135016a9,51,56),(0x2b6e21200e3a,51,57),(0x198346045ff0,52,55),(0x1bf25211e8e1,52,56),(0x1dcbf6830614,55,56),(0x48a3b7f81ba2,55,57),(0x261907fb1eb8,56,57)]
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
theorem conclusion : AffineWireTree.Solves t6771 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6771

namespace W113Vega13.C00.N6772
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6772
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6772.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x13bff1d64f39529cd92,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x754d8372d442e09632,0x1001010200110,[.raw 2 0x1f77fd7 25 0x1380205330a310530052d052b1e240a230420041c02121415]⟩,⟨2,0x10a7d4fb30539e4800e,0x1001010100120,[.raw 2 0x1f777df 12 0x1380201330131012b022408]⟩,⟨2,0x8ea523a2d982113fee,0x1001010101120,[.raw 2 0x1f7775f 12 0x1380131012b060133022404]⟩,⟨2,0xd812d2f9a6819fd3da,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x359f4794e733a5b00a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x5fde9d13bc7cc9f04c,0x110101211001,[.raw 2 0x35ddd7d 25 0x5330a310530052d052b1e240a230420041c02121415013802]⟩,⟨2,0x5a0559e653f1d2edc8,0x110101011021,[.raw 2 0x35ddd7d 12 0x1330131012b022408013802]⟩,⟨2,0x1199d18495c1677f880,0x210010000111,[.raw 2 0x3df7fd5 12 0x1300201350131012b020c08]⟩,⟨2,0x6ab2ae6d66e26c93dc,0x1012010001111,[.raw 2 0x1df7f55 6 0x13702013502]⟩,⟨2,0x11572070887487cf6a8,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x46e6990c66c78ef032,0x1000110121100,[.raw 2 0x1fd775f 12 0x12f012e012b020c08013302]⟩,⟨2,0x179e1cc31f82f20ba96,0x1001020110001,[.raw 2 0x1f7f5fd 18 0x12d020138013401310130012b022402060e]⟩,⟨2,0x341a0b148b1dff2824,0x110121100,[.raw 2 0x3fd775f 12 0x12f012e012b060133020c04]⟩,⟨2,0x2d1cfe68fa97ce62cc,0x1100100121100,[.raw 2 0x17df75f 12 0x12b020c040133012f012e06]⟩,⟨2,0x235ca6f2f10be217ec,0x110121001110,[.raw 2 0x35ddf57 18 0x138013401310130012b022402060e012d02]⟩,⟨2,0x115fb43c7ec97efbd4,0x111001020011,[.raw 2 0x357dff5 12 0x13302012f012e012b020c08]⟩,⟨2,0x2f0965ac4fe8ba1928,0x1121111000,[.raw 2 0x3f5d57f 16 0x1350131012f012e012b0a0130020c04]⟩,⟨2,0x30f6862546d47a28fc,0x1001121111000,[.raw 2 0x1f5d57f 16 0x1350131012f012e012b020c0c013002]⟩,⟨2,0x306cdb6dad7c700bf8,0x1002010100110,[.raw 2 0x1ff77d7 8 0x138020134020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6772.length) := [(0xf91cadb2ba7350a6c8,6,32),(0x3acdbe2db8a50d0b4f0,12,18),(0x395643c3d9acbbc4b48,12,26),(0xb0835fdc6603106150,12,31),(0x2912c030baaac8454c0,12,33),(0x3df21b44db987858bb6,12,43),(0x6dfa8c2f04e2f59c8a,13,45),(0x2b5d19f8534943d0c8,13,48),(0x7e2cb69ca6a4892eea,13,49),(0x10f758a18c3beaf0ab4,14,48),(0x2079ecd783cb22f79e8,14,49),(0x10f0b70a32eef646cf0,15,43),(0x4b469cb708983cdcc0e,16,55),(0x6053b5e1967e8aaf790,17,35),(0x878296daf921192da50,17,36),(0x8f26a86e6b9dbff4c,17,43),(0x2aaf603d3eac34f986c,17,56),(0xa204ddabb7e2aff5bc,18,32),(0x5a25f45c2327214df9e,18,52),(0x33db44bf62271de092,18,56),(0x166fad6f9c9ec2b5450,21,36),(0xf2ba570a9d8472d44,21,39),(0x18b9c005b6237d532c,21,53),(0x1fe63bc7a2fd2e7a9e0,22,36),(0x4ef5e4f4f79fe6eb3a6,22,43),(0x58dd3e886a4cfb06162,22,46),(0x2aca97b737028475d8,23,29),(0x6af2d3d389956a4fe0,24,34),(0x69fc7257b2781799f58,24,35),(0x70f63fe217a32212528,24,36),(0x174b2461d0786818c24,24,49),(0x3053f2b595fcbebc002,25,45),(0x109b18d8d465228ba44,25,55),(0xff091da80533f3910,26,36),(0x19384c0bed67b2ca426,26,45),(0x2f97609f16f51119238,27,36),(0x1a16fa27384273cea5a,27,49),(0x131088133edcdb00dec,28,36),(0x2792f9a6ccfd6325de,28,47),(0x14c8d3f53d79e0fedb0,29,36),(0x3704f8bc525cf0bffd2,29,46),(0x1f2fe274fc80c3f1b4e,29,47),(0xca0d5ba73cac9b3c3c,29,49),(0x2bfd84a574abea886cc,29,52),(0x107ca00cdd3a1fcb050,29,53),(0x65630419d040e32bfe,29,56),(0x9ab8a5d6a6e4cf5290,31,32),(0x39eb27602025806bfe,31,48),(0xad12dba7e27746ea04,32,35),(0x9f376b6ffac44e1bd4,32,43),(0x72d13ec4729801c582,32,54),(0x2b638d0f3e8b1ed57c4,33,36),(0x2f9b4ae8eef01fd096,36,38),(0x36d4e54249e6a49d6e,36,42),(0x4c30ae509368a8b32d,38,49),(0xef8ce86e2f2980e77,39,47),(0x376255b95c90ac25d9,39,54),(0x4850dbad1356f41687,39,56),(0x3ebdb25d4e52d51996,40,48),(0x111f115f4f5cc70559,40,49),(0x4163b09db6f1f8c4c4,40,55),(0x153618059cdce6820,42,52),(0xe81cfac124ad4bb93,42,53),(0x3da664e89a33fc80f65,45,45),(0x9b87b06fedd6f3270a,45,46),(0x1c32d7d0d47b1329d0b,45,52),(0x8eb3b9886e93ab51171,47,47),(0x5b2421a24ed1bc1a88b,48,48),(0x3a7dfb00106352f7e21,48,49),(0x8c85c07d45457c0399c,49,55),(0x308c31b5cdf680255e7,53,56),(0x23987aad54623ab0ed0,54,56)]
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
theorem conclusion : AffineWireTree.Solves t6772 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6772

namespace W113Vega13.C00.N6777
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6777
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6777.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x5a2d0d0135631f48f04,0x110101010002,[.raw 2 0x35dddff 8 0x13b020132020304]⟩,⟨2,0x4b309354471e67e71e,0x110101011002,[.raw 2 0x35ddd7f 8 0x13b020304013202]⟩,⟨2,0x34f1e10ed3e2ea53e44,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b0205390f370533193119300f2d0127041d0212040e020d1e0c2d19]⟩,⟨2,0x3d4bf25480bbf9d860,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x1c0362c20181240bd,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xc28e4fde8b931dd037,0x1211011000011,[.raw 2 0x1d75ff5 29 0x5390f370533193119300f2d0127041d0212040e020d1e0c2d19012b02]⟩,⟨2,0x1a218cf2d24f4ef5876,0x1001010100112,[.raw 2 0x1f777d7 8 0x13202013b020304]⟩,⟨2,0x2db7cc9fc50a749ecb0,0x110101001112,[.raw 2 0x35ddf57 6 0x13802012d02]⟩,⟨2,0x10e28b660bdce9559ae,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020133020c04]⟩,⟨2,0xdc0c0db70e46661dfe,0x11010200111,[.raw 2 0x3d77fd5 29 0xa3605330530052f052d0220021d02160215021414150137020c020306]⟩,⟨2,0x1e71768ed248b413a27,0x121001010011,[.raw 2 0x377ddf5 8 0x13302012f020c04]⟩,⟨2,0x4ed7553313f731f498,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013302]⟩,⟨2,0x1d8f1597691b237f28,0x1101001210011,[.raw 2 0x177ddf5 19 0x1390137013301320223020c0201020f012f02]⟩,⟨2,0xb085ac55379d5a1ac3,0x1121001010011,[.raw 2 0x177ddf5 8 0x133020c04012f02]⟩,⟨2,0x2a846ff7f64381862,0x11011200011,[.raw 2 0x3d75ff5 27 0xf37053605330a310a2f052c021d0219041602151415012b020c04]⟩,⟨2,0x27c4c09fb4b504b2bc0,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020135020c020306]⟩,⟨2,0xcc250bd960a9f103a8,0x110020000111,[.raw 2 0x35fffd5 25 0x130021e3719341e31192e01270a200a19161814170a106915]⟩,⟨2,0x6d50dea60e8a70062,0x101001210011,[.raw 2 0x377ddf5 19 0x13901370136013302230201020d012f020c04]⟩,⟨2,0x1262770633281d4c5d4,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013802]⟩,⟨2,0x71f68cf9adff5a1c0e,0x1001121111000,[.raw 2 0x1f5d57f 25 0x1e3719341e31192e01270a200a19161814170a106915013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6777.length) := [(0x190329db82494cc1b978,1,14),(0x107e15c20fa6caf2b930,1,17),(0x1227b5506afc69a6940,2,39),(0xde40f69e05e019189b4,3,26),(0x2aa89ec82adf5f39eba,13,48),(0x3ae041a8cf88abe2f14,13,54),(0x2131774b7289a55c5ac,15,49),(0x1f9457e79e3991769ba,15,57),(0x3fa9e7ae3313c374df4,16,59),(0x78fcd0ecb6e79eccc2,17,55),(0xba049a76163c8e6bd4,18,43),(0x7c0e0322202a915c54,18,47),(0x75731bae0f706a27d2,18,59),(0x2bf924fcec88df5ae74,19,46),(0x30bcb173434762cd42,19,55),(0x2965c1b8339094f3bc,20,21),(0x23286bd2dd79fb8444,20,47),(0x375dc4a8b090f4bfe54,20,54),(0x91a92d48d7fb1e1cadc,20,56),(0x14b194a94ecd2428f66,22,45),(0x4d960b51a4c700ad5a,22,47),(0x10ec0daf099be881b14,24,29),(0x58d730dc60e31c8e9a,24,39),(0x45bdad6a5fa6d4f53e2,24,49),(0xc908499f48e2dfe555e,24,55),(0x103540c9c3010819598,25,54),(0xce6a526d4292bfdd5f8,26,35),(0x4f7db0a611806fccac6,26,43),(0x392dd976e5dd73757c2,26,48),(0x182131c0b001308b1a2,26,55),(0x35caba655195b213e80,27,49),(0x38dec98df8193cd8088,28,49),(0x649117e39385d2e9642,28,55),(0xcb21a50ff1b202d02,29,39),(0x65a8b21383c5ce9ae98,29,46),(0x4b1c21ee04ff89a6ea,29,49),(0x57e6d9e2bec9c88731a,29,52),(0x56dd047f8fad317d278,29,55),(0x237d01b5900e33fa1bc,29,59),(0x2d6f67104a0a7898428,31,36),(0x919f50a989d5240d152,31,48),(0xddca4a4a8c62330b734,32,36),(0x807cac68e16d81933e0,32,54),(0x6575a024e530228af52,32,55),(0x81f05db1c63ae4853c4,33,36),(0xc5474b6159efec46ba,33,49),(0xdcafa673d93ea4450c,33,55),(0x737664bbb68757218a,35,54),(0x18e312e3754d3274ec,36,38),(0x19a5f2fd46f84ab6b8,36,40),(0x2047e2feefb103820aee,36,59),(0x1245320afbb5bfd6e6d,39,47),(0x169438889427170e2b1,39,58),(0x3b7bd072c02a630ea9,40,48),(0x95d4d9f92ace56a8b1,40,49),(0x41b43ac9d8b4f7deef,42,47),(0x90be7593c6808c00d3,42,55),(0x846e179e3e77786cac1,43,43),(0x6101f037ee931806ed5,43,58),(0x8ccec6e04d47d80df55,45,45),(0xc731ec52e28bf7811cf,46,46),(0x3fe6ea155deb86ce5db,46,51),(0x69d359ceb6674afbdb,47,56),(0x2271c90ff42c6133bf0,48,48),(0x207d1be7f7dd2536d26,48,49),(0x825e2444f7515a53335,48,58),(0x7d83fea6a6370e4ce9a,50,58),(0xdfbf8e24c84042ed1cd,51,54),(0x4887357fca8491f6391,51,57),(0x1954bbe7568ff3294a74,52,56),(0x16e4f82e5baa1ad187af,52,57),(0x183a242cbdef33d16d6a,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t6777 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6777

namespace W113Vega13.C00.N6778
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6778
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6778.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x36ca29c7578f83612,0x1001010101120,[.raw 2 0x1f7775f 8 0x13b020133022404]⟩,⟨2,0xd2708f3b382f6a58,0x110101210001,[.raw 2 0x35dddfd 23 0xa3a0f37053105300f2f052d041d021604120f13013b02]⟩,⟨2,0x2fcdf3ea1a6295a66,0x110101010021,[.raw 2 0x35dddfd 8 0x133022404013b02]⟩,⟨2,0x48b069007e97f48,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x2a674966957cb79e8,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b0205390f370533193119300f2d0127041d0212040e020d1e0c2d19]⟩,⟨2,0x8162af6323ed1434,0x1011010201011,[.raw 2 0x1d77f75 10 0x1310222040137020204]⟩,⟨2,0xb9dec1ac8f54df4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1264c609996bda4b8,0x110101001112,[.raw 2 0x35ddf57 6 0x13802012d02]⟩,⟨2,0x89ff779c38b74d20,0x11011200011,[.raw 2 0x3d75ff5 27 0xf37053605330a310a2f052c021d0219041602151415012b020c04]⟩,⟨2,0x2f73680e9aa73c10,0x1011011200011,[.raw 2 0x1d75ff5 25 0x2d3728310530052d0129021d0e160e1502140a0c4615012b02]⟩,⟨2,0x1eeb6e5dd7a25d5fc,0x1211011000011,[.raw 2 0x1d75ff5 29 0x5390f370533193119300f2d0127041d0212040e020d1e0c2d19012b02]⟩,⟨2,0x3820d6367c4cec,0x100101210001,[.raw 2 0x37dddfd 12 0x1380137012d06013b020a04]⟩,⟨2,0x9ed83abf93b93988,0x100101211000,[.raw 2 0x37ddd7f 27 0x137020304053a0532052f052d0a22021d021602150214020e1415]⟩,⟨2,0x2d858b79d1e2a7cc,0x121001010011,[.raw 2 0x377ddf5 8 0x13302012f020c04]⟩,⟨2,0xa6b44115ada7c3d8,0x110020000111,[.raw 2 0x35fffd5 25 0x130021e3719341e31192e01270a200a19161814170a106915]⟩,⟨2,0xe44952583184f35e,0x111001020011,[.raw 2 0x357dff5 12 0x13302012f012e012b020c08]⟩,⟨2,0x576aab946c1224a4,0x1001010200111,[.raw 2 0x1f77fd5 19 0x13202013a023701340131012f02220203020f]⟩,⟨2,0x55a386937977ee32,0x1011010200111,[.raw 2 0x1d77fd5 27 0x53a0532052f052d0a22021d021602150214020e14150137020304]⟩,⟨2,0x8260aaba989b4b4c,0x1110101211000,[.raw 2 0x15ddd7f 21 0x13a023701340131012f0222040c02030211013602]⟩,⟨2,0x44c91a7791771de0,0x1001120111000,[.raw 2 0x1f5f57f 14 0x13b0134012d0224080130020604]⟩,⟨2,0x9a3dc2eda7d3e8dc,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xa21a576e8d77b1b2,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013302]⟩,⟨2,0xa1cc218f44e32480,0x1100101211000,[.raw 2 0x17ddd7f 29 0x137020c0203060a3605330530052f052d0220021d0216021502141415]⟩,⟨2,0x1017b56e6a2c52560,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013802]⟩,⟨2,0x66b58af508461e50,0x110101201110,[.raw 2 0x35ddf57 25 0xa3b053a193819370534053105301423022008141e15012d02]⟩,⟨2,0x4c0103cb13dc8ee0,0x1121111000,[.raw 2 0x3f5d57f 27 0xa3b0f37053614340f2f0a2e021f021a0219041719150130020c04]⟩,⟨2,0x83fbba75e5f4206e,0x1001121111000,[.raw 2 0x1f5d57f 25 0x1e3719341e31192e01270a200a19161814170a106915013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6778.length) := [(0x104d60403e19dc1c2,13,48),(0x16736ba7b8d1a709a,13,49),(0x65ad2625f3c8e4384,13,57),(0x5d4182c1544f1ff8,14,20),(0x5b7028ff28f423d34,14,29),(0x163d03df6c908574,14,39),(0x50d4f4c0354b68f00,14,55),(0x27032798332de9e54,14,59),(0x6c456a765806735d2,15,48),(0x1866860b212563744,15,49),(0x30822e0e46f00e51c,15,57),(0x147dac882e1947fc8,16,48),(0x2d898aa4c99aec51e,17,55),(0x2e0531828a6cd2cfc,17,59),(0x9e7859079e1387e4,18,24),(0x508d362f7370133b8,18,43),(0x2427a4ca7567efdfc,18,52),(0x19e359dc69a11d4be,18,58),(0xc2c0e6575dc4562c,20,24),(0x316400ca24dc2eb92,20,47),(0x15ebec4989b0a1d08,21,55),(0x29128a14ce95f290,22,24),(0x1fff4b5f9bfea398,22,43),(0x1e3a4bc7ef33865d6,22,47),(0x2d735925495ed97e4,22,59),(0xff9db1737b65b84,24,29),(0x3bf798618c78a7008,24,36),(0x39776d736f06fa832,24,49),(0x12acc1391efa51bbca,24,55),(0x8e783b42fe7a627c,24,56),(0x42e47292e6f71df78,25,45),(0x53f93eb87e89095b4,26,45),(0x2cf5e91ef9a4ec25c,26,49),(0x49d229de195928b7c,27,49),(0x5db9226045c80e7b6,28,47),(0x43159b8cbc48b5ff4,29,29),(0x8ff6695af171e4090,29,36),(0xe92140994d79ad2ae,29,46),(0x7c42a3f96bfa81e76,29,47),(0x14fbcd68e30e481ec,29,52),(0xd896ad28d364317b8,29,55),(0x62a1d6c75e731850,30,47),(0x67afacfeb9c9ba72,31,47),(0x140450919f5d31e2e,31,48),(0x41564e2653af4e35e,31,52),(0x2ba7d16256a3c92ce,31,58),(0xa9ea865ffc0ffec50,32,55),(0xa39a3961d557bad64,33,36),(0x32263df674dec8f3e,33,47),(0x195b39bbd5557aa00,33,57),(0x248b9ef4661d68f08,36,38),(0x8b7273d8debd33ef,38,49),(0x2cadae9e3bedfa23,39,54),(0x4ac21edb2645dcf6,40,45),(0x42aed5043bb2c5c2,40,49),(0x87805d54e581d6b7,42,46),(0x76c8d3e3b2d3e993,42,47),(0x6d13ebaa11baa51b2,43,43),(0x1bc2588350075f477,45,45),(0x43a0b02e99cb744aa,48,48),(0x393a77b25ac983943,52,55),(0xbc765aeb780fca4d,52,57),(0x9f44ffaa3c314213e,56,58),(0x18b6955bcca5ee94e,57,58),(0x643ff56351186653d,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t6778 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6778

namespace W113Vega13.C00.N6779
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6779
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6779.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x380ef355e974808,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b020a3a23370a333c313c30192d02270a1d0a120e0e0a0d5a0c7819]⟩,⟨2,0x1c9d66757003358,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xc0938b47cdd8ba,0x1011011200011,[.raw 2 0x1d75ff5 25 0x2d3728310530052d0129021d0e160e1502140a0c4615012b02]⟩,⟨2,0x2e9ba6afcfbd740,0x1211011000011,[.raw 2 0x1d75ff5 29 0xa3a23370a333c313c30192d02270a1d0a120e0e0a0d5a0c7819012b02]⟩,⟨2,0x8729f62896e108,0x1011010201011,[.raw 2 0x1d77f75 10 0x1310222040137020204]⟩,⟨2,0x70fdfae2fe876,0x11011200011,[.raw 2 0x3d75ff5 29 0xa3a053805370a3105300f2f052c1e23081d061906152317012b020c04]⟩,⟨2,0x167144432a43df2,0x110101001112,[.raw 2 0x35ddf57 6 0x13802012d02]⟩,⟨2,0x12b0656ca467c4a,0x1210101100,[.raw 2 0x3f7775f 12 0x13a02020401330224020c06]⟩,⟨2,0x1382f07d0e0b158,0x1001210101100,[.raw 2 0x1f7775f 12 0x13a020c0202060133022404]⟩,⟨2,0x329793700c15566,0x110201010011,[.raw 2 0x35fddf5 12 0x133022404013a020c020206]⟩,⟨2,0x82d8f456f6ef96,0x110101211000,[.raw 2 0x35ddd7f 10 0x1340224022306013202]⟩,⟨2,0x2dc9b47a4077aba,0x1001010200111,[.raw 2 0x1f77fd5 10 0x1320201340224022306]⟩,⟨2,0x81f1c5f8e07c68,0x1011010200111,[.raw 2 0x1d77fd5 27 0x5320530052d0220021d0216021502140a0c0f1301370131012b06]⟩,⟨2,0x206856ad6694baa,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6779.length) := [(0xc4775b6c2648560,1,22),(0x6e2c2b1f9caaad8,1,54),(0x1e2185368525528,2,39),(0x508636481ee1de8,3,22),(0xf8d712514483068,12,17),(0x253c9edd98c661e8,12,24),(0xabb2b95845e0384,12,26),(0x5d312996e920944,12,33),(0x203b299c6a4fffc,12,38),(0x68c5d552bbebb74,12,57),(0x2fd4ac4cd7f486a,13,49),(0x2026b832669e1fc,14,20),(0x9b40730f7c12216,14,46),(0x5899e4e25cfadaa,14,48),(0x36be6c35c0ec246,14,52),(0x1e5a4f860073750,14,58),(0x5c1aa50d88dfa,15,49),(0x28ccaf209c14332,16,57),(0x3433dd14928660,18,43),(0x2f4ea97d0e6c9d2,18,46),(0x6b5a5fa71e52b9e,20,48),(0x1a7af5d8d990852,20,54),(0x3280e540fdb3e62,20,56),(0x3d6e4bc96fe16a6,21,58),(0x132def71d7ffee38,22,36),(0x682ad7d46fcb5bc,22,46),(0x8ff88df71f9e52,22,48),(0x375cf293d8d5294,22,49),(0xb7e15d7eeb7b398,24,35),(0x5c753012c8d5ee4,24,48),(0xb4373266e1a9716,24,49),(0xf8b472b2c9d6fdc,24,55),(0x131b6ccc3198007e,24,58),(0x1797d0d33cb92dc,27,58),(0x1e53a90ecf38114,29,36),(0x8d8b4325c4204fe,29,46),(0x45796d9e3f0212,29,48),(0x70f464d54fc2ac6,29,49),(0x9b99fe24bfdffd0,29,55),(0x53b6aa6d16db32a,29,56),(0x392495c6ff62dc2,31,48),(0x4bbc34a7c79334,31,52),(0x3f269a5a7de9f0c,32,32),(0x1630a400bb3ddbe,32,47),(0x18c3b73e87f952a,32,55),(0x6e0b408ff499618,33,36),(0x1fe96e1299b6e9a,33,45),(0x1d5ae8e891ff426,33,48),(0x335b2c397394cf2,33,57),(0x104be4e2df8040,33,58),(0x23400f1c3e732004,34,45),(0xe5e4e5babe1ac0,35,45),(0xacd224e7858060e,35,51),(0x174afbf1267ff9c,35,52),(0x2ad2ac3e30e6a2,38,49),(0x124e72d4b74d4f4,38,58),(0x4a667a470997bf,40,48),(0xb0651c8392728a,40,49),(0x88bf496211148d4,43,43),(0x56a87418795caad,43,45),(0x65ffb5d186327fd,45,45),(0x7a1627076569711,45,51),(0x2537f1743ae9622,45,55),(0x5ea5439a0ebc747,46,54),(0x9c9aca16b72ca8b,46,57),(0x37b6cb0c6af160,46,58),(0x4aac96fad2a07cf,47,47),(0x518fd309ad0fcb,47,49),(0x98ea2f5cbf275e6,48,48),(0x84cb8a920026cf1,48,49),(0x89a106d2f028f1a,48,52),(0xdfce811892d3b5a,48,57),(0x1259532af91feaae,51,58),(0x2885af0caa4d576,52,55),(0x5f5c3d3200a3d24,52,56),(0x9995f5a16cfd8df,52,57),(0xfe66dde2620c5a7,52,58),(0x163d6d3a7665547,54,58)]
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
theorem conclusion : AffineWireTree.Solves t6779 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6779

namespace W113Vega13.C00.N6781
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6781
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6781.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x8632efe5f08f32,0x210010001111,[.raw 2 0x3df7f55 12 0x1310130012b060135020c04]⟩,⟨2,0xd74262e28ec27a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x3e4a6bb29b572e,0x210010000111,[.raw 2 0x3df7fd5 12 0x1300201350131012b020c08]⟩,⟨2,0xda7b5b11423034,0x1120101011001,[.raw 2 0x17ddd7d 10 0x13a0201390134013206]⟩,⟨2,0x9fcfa75969ed8c,0x1011010200111,[.raw 2 0x1d77fd5 34 0x19392d321930192d012a0a201c1d0a1826161215080f640c01a51901370131012b06]⟩,⟨2,0x302ad778721006,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xc664b0d271554e,0x110101001112,[.raw 2 0x35ddf57 6 0x13802012d02]⟩,⟨2,0x24150fe18274b8,0x110020000111,[.raw 2 0x35fffd5 25 0x130021e3719341e31192e01270a200a19161814170a106915]⟩,⟨2,0x4b1d0eb18f0660,0x1110101021001,[.raw 2 0x15ddf7d 14 0x13a02013901340132012e012b0a]⟩,⟨2,0x577a3df9a1ca6a,0x101101211001,[.raw 2 0x375dd7d 21 0x5360534052b021f021c021904120f0f0139020c04]⟩,⟨2,0x1db844283aa2e4,0x111001020011,[.raw 2 0x357dff5 12 0x13302012f012e012b020c08]⟩,⟨2,0x710dd415c2e9f0,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020133020c04]⟩,⟨2,0x1931455b64af50,0x1001120111100,[.raw 2 0x1f5f55f 26 0x12a01290128012701261421141a461801af1101370131013006]⟩,⟨2,0x79fdaed28a9b5a,0x121101011001,[.raw 2 0x375dd7d 12 0x1380134012d060139020c04]⟩,⟨2,0x1305f1a3b9c4c4,0x1001010200111,[.raw 2 0x1f77fd5 29 0x13202193a19391e3714341931192b0a230420061c0419021404103c19]⟩,⟨2,0x1d5920428c4f66,0x110101211000,[.raw 2 0x35ddd7f 29 0x193a19391e3714341931192b0a230420061c0419021404103c19013202]⟩,⟨2,0x350978739a0b0,0x1010120110,[.raw 2 0x3f777d7 14 0x13901340132012e012b0a013a02]⟩,⟨2,0xa9ac2e4984b304,0x1001010120001,[.raw 2 0x1f777fd 16 0x12d02013901380134012e012b020c0c]⟩,⟨2,0x82e3c3f122ddda,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013802]⟩,⟨2,0x12115f25abb298,0x21010100110,[.raw 2 0x3f777d7 10 0x1390134013206013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6781.length) := [(0x3866221742764c0,6,29),(0x1d38c8e1f3cb590,12,26),(0x818b6d25c6a26b4,12,33),(0x35dacb9be27e428,14,36),(0x1978bd84221e6b8,14,46),(0x1f90ec4e5fe599e,14,49),(0x32a937a3a44ee34,14,54),(0x298c3c91fd6cd8c,14,55),(0x1a4ad6c43855bee,14,56),(0x14da2efe6865f5c,17,43),(0x2684418207f7e8,18,29),(0xb3de0de9db1c24,18,46),(0x154123e4446bbc8,18,52),(0x18131a7a75ac49c,18,57),(0x9282ceda48ed74,20,49),(0x3663aeef17dc9c,21,55),(0x189044d6d38c158,22,46),(0x26d1603b5ab751e,22,48),(0x15e5323bf090ad4,22,49),(0xfe4f6e8d6ee2e6,22,57),(0x2cdab421af23a14,24,43),(0x37c1af5e59b711e,24,49),(0x4c4ec9be8fac32,24,54),(0x1add2f4e161b00e,24,56),(0x1a8ad099f84819a,24,57),(0x1fa9d9416604ff2,26,43),(0x1569b981941ac54,26,48),(0xaf22bad1f15d66,28,48),(0x12184278a3e911e,28,52),(0x17b971c1a03a9bc,29,32),(0x4cc51b8ec49f788,29,46),(0x17512f7950cfbaa,29,49),(0x15598f9928a4848,29,54),(0x52ef9d2dbe0b10,29,55),(0x1d27359eb957fe0,29,56),(0x120bef27050590e,31,52),(0x109a15732ed0c9e,31,57),(0x131db68bc791084,32,36),(0x3d083c0cb22fd24,32,55),(0x616bad866dcd64,33,43),(0x29b5c53913263ea,33,48),(0x77549f0d4d3866,33,58),(0x3ed0f178c9e727,38,49),(0x2157ff5f3a54e4,39,47),(0x1cab80b990add8,39,54),(0x68e9a618206154,40,48),(0x1e2e3c7aa8f39c,42,46),(0x604c755929c39,42,49),(0x382dd9d630562c,43,43),(0x2ea0f83d29caad4,43,58),(0x831e38fed19a64b,45,45),(0xdb4417a9ef7357,45,48),(0xfdbdac599cf7a9f,45,49),(0xa8bcf564da63ddb,45,55),(0x5c1b2ae4ba1b3a,46,50),(0xf0e92424b48be7,46,54),(0x12ef30a073c83fc,47,47),(0x1be455b0143b32a,47,49),(0x1da71f15ae54347,47,52),(0x4ff9d7c1d571b9d,47,55),(0x72b10414779a408,47,57),(0x60414079fbe9b9a,48,48),(0x4793a9af3103eca,48,49),(0x75433c5c2be679,49,57),(0x1a54702fec15bb2,52,52),(0x29e7bb2bfb6108c,52,54),(0x1a006ed3c32bdfc,52,55),(0x771cf81879faee2,52,56),(0x71436986ff49d1e,53,54),(0x41385c7ba5a2061,54,55),(0x73965c7997dfb2f,54,57),(0xa060767648e71f4,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t6781 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6781

namespace W113Vega13.C00.N6782
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6782
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6782.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x16b0b2c43d24eb633c,0x110101001112,[.raw 2 0x35ddf57 6 0x13802012d02]⟩,⟨2,0x55fcc1486932faef3a,0x1001010100120,[.raw 2 0x1f777df 14 0x13a020c0401330131012b022408]⟩,⟨2,0x5dc1bdf296dbdfa68,0x1001010101120,[.raw 2 0x1f7775f 14 0x13a0131012b020c080133022404]⟩,⟨2,0x26d2302e56a5a2b428,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xe60692422e18b4714,0x1011010201011,[.raw 2 0x1d77f75 10 0x1310222040137020204]⟩,⟨2,0x879d713e232f9cf04,0x1010101120,[.raw 2 0x3f7775f 14 0x13a0131012b0601330224020c06]⟩,⟨2,0x553c376409fc4a73de,0x210010000111,[.raw 2 0x3df7fd5 23 0x13002053a05371e3405311e2b01270a190c12460c3c13]⟩,⟨2,0x41f82d0e4251c840a,0x1010200110,[.raw 2 0x3f77fd7 27 0x13a0205370a310530052d0a240a2202210420021c02121e0c0f17]⟩,⟨2,0x3371b15a7dd571a436,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013802]⟩,⟨2,0xe394e81e2423dfbf8,0x11011200011,[.raw 2 0x3d75ff5 37 0x2de3901fa3701fa3603db31642f642c042a0128321d01821c5019321506a019012b020c04]⟩,⟨2,0x1b0e277937f4341e82,0x110121001110,[.raw 2 0x35ddf57 23 0x23a0239013703340131012e022b021f0a0c0413012d02]⟩,⟨2,0x7685ba99f784dcd0d0,0x110101010021,[.raw 2 0x35dddfd 14 0x133022404013a0131012b020c08]⟩,⟨2,0x3573abcd2d5d1f0a8a,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x2bf0844020a209dfe6,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x2df795f179d0f041aa,0x110101211001,[.raw 2 0x35ddd7d 27 0x5370a310530052d0a240a2202210420021c02120f15013a020c04]⟩,⟨2,0x13733fbbafda1d6bf6,0x111001020011,[.raw 2 0x357dff5 12 0x13302012f012e012b020c08]⟩,⟨2,0x1acc711050f701178a,0x100101211000,[.raw 2 0x37ddd7f 34 0x1370131012b0619392d321930192d012a0a201c1d0a1826161215080f640c01a519]⟩,⟨2,0x23efd1e92cff0aaac4,0x1100101211000,[.raw 2 0x17ddd7f 25 0x1370131012b020c0805390536052d0220021d021b04160f0f]⟩,⟨2,0x13dff8e747336013f8,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020133020c04]⟩,⟨2,0x9e6518001d1253328,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013302]⟩,⟨2,0x72c0ed41c8e8fa428,0x1001010210001,[.raw 2 0x1f77dfd 27 0x12d0223390a3805370a310a2b01270821021d0a1202110a0c2317]⟩,⟨2,0x993998236f4369a8a,0x1001210110000,[.raw 2 0x1f775ff 14 0x13a0134012d0224020c0a013802]⟩,⟨2,0x511e560c152efc96a8,0x1001120111000,[.raw 2 0x1f5f57f 20 0x13a01340131012d012b0224020c0e0130020604]⟩,⟨2,0xf79d7ecb93d98c47a,0x110101211000,[.raw 2 0x35ddd7f 29 0x53919370f341e310530052d0a2b0a241e2202210820140c2319013202]⟩,⟨2,0x9be4a0237e65a644,0x201101111000,[.raw 2 0x3f5d57f 23 0xa3a05370f3405310a2b021e0219061219110130020c04]⟩,⟨2,0x1d87f619fb93a88c2a,0x110121100,[.raw 2 0x3fd775f 12 0x12f012e012b060133020c04]⟩,⟨2,0x1e211160a877af1d70,0x10010201110,[.raw 2 0x3df7f57 32 0x1390131012b0601af3703a92d112a03296421461d01aa12641102de0c06d213]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6782.length) := [(0x13dad645ee827147e2c,12,26),(0x88c4e157a79874524,12,39),(0x40d6d939fd2e782ca,12,42),(0x135b170213ee080e0d8,13,56),(0x485c55b54650e5ec0,14,48),(0x1038c3fd81cb68ced6e,14,49),(0x10dfac3dab0207ece9e,14,55),(0x98ea1c8d6dd7969e12,14,57),(0x1376b2c939778738f2,17,55),(0x9f4bbca3ef646a43ac,18,32),(0x22afa463bf35759d0,18,33),(0x2e8651df9c604af546,18,46),(0x12b6778b451b629338,18,57),(0x1fe1884e4136f9338,19,24),(0x215f739d2e6d5227ae,19,52),(0xc50be53c4804ada450,21,36),(0x884986e8add5e10266,21,55),(0xa8d69e84c546d92eee,21,58),(0x4175c4c53609398f4,22,22),(0x2b332c75458e92c134,22,26),(0x2d7720dfd6016fe1be,22,48),(0x102ec501d1bd7300ade,22,49),(0x50f54efcb6e23d722,22,58),(0x302ee1b6a56c1f9348,23,29),(0x281ac9fea30c40e934,23,47),(0x29212338c27f86d796,23,52),(0x6f601322347fc0fb6c,24,34),(0x9c3f732b346945bb14,24,36),(0x6555a6fd7cd6f23660,24,49),(0x11398d762dbc73e4600,24,55),(0xe71fb1c68a19676bdc,25,45),(0x20d8322d6c416401e4,26,43),(0x8bf0f93298130092e6,26,45),(0x9751b92c841065b6d0,26,48),(0x81726950efd4a279ee,27,49),(0x3b9115283e763372d8,29,29),(0xb642edb1f6239f2ccc,29,36),(0x12905c1de20da973cac,29,46),(0x665743738f52c5f0fc,29,47),(0x60ab3dceb011cf5556,29,52),(0xb089fb534e2a295b56,29,55),(0xdd1d5f811d1b9c8222,31,48),(0xb85aa21cd563da745a,31,52),(0x10d459b072e9cfc6f00,32,36),(0x12b7845015ece5ced2,32,43),(0x402c6ad8ccf23e2bd6,32,55),(0xc91ce6ab9a21810e1e,32,56),(0x2232c1f609dd7d6b550,33,36),(0x2435819ed2bf92c334,33,48),(0x4b80d94d975bfee968,33,52),(0x55fa469de1d02fb52,36,38),(0x318c4bd4a40e7123f,38,49),(0xe9cf1355905e40a40,38,56),(0x1d0843dbdd94e78365,40,45),(0x16f75f73ba9687ffeb,40,48),(0xc15d556ca77d8ae19,40,49),(0xd99e7d4b33cd6f67,40,52),(0xc0887ca7c026c21c9,41,47),(0xcbf4e93c849603591,41,52),(0xefa2ec921cbea1fd73,43,43),(0x1d46394e47f7c480afe,47,47),(0x1dc400890855acdfafa,47,57),(0xeeb6e85b9d302ff27b,48,48),(0x12c8d7f962db2cb2252,48,49),(0x19d5e5274be8b8ab665,58,58)]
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
theorem conclusion : AffineWireTree.Solves t6782 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6782

namespace W113Vega13.C00.N6783
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6783
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6783.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x96d89eb897998,0x1001010121100,[.raw 2 0x1f7775f 14 0x1380131012b0202080133022404]⟩,⟨2,0x926092035f076,0x11010200111,[.raw 2 0x3d77fd5 35 0x3c3801aa365530552f012901262220441d0a1a4416221502d41701370131012b020c08]⟩,⟨2,0x63d0dad57174a,0x1001010200111,[.raw 2 0x1f77fd5 27 0x13202053814370a3419310530052b0a241e22022108200a0c1e17]⟩,⟨2,0x8e4bda3f7f136,0x1211010000111,[.raw 2 0x1d77fd5 16 0x13401320130020c0801370131012b06]⟩,⟨2,0x78c9e3b60d722,0x1211011000011,[.raw 2 0x1d75ff5 21 0x53805370a310530021d02120210040e0f11012b02]⟩,⟨2,0x252f13033ee00,0x200100111100,[.raw 2 0x3fdf55f 21 0x12b02053805370a310530021d02120210040e0f11]⟩,⟨2,0x5dc14b8198162,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xec7b899e3254,0x1001010121000,[.raw 2 0x1f7777f 29 0x1380131012b061e3805370530012a0a241a21041d02150a0c14022d15]⟩,⟨2,0x22c66206daed8,0x1100101211000,[.raw 2 0x17ddd7f 35 0x1370131012b020c083c3801aa365530552f012901262220441d0a1a4416221502d417]⟩,⟨2,0x277fe6550c94,0x1201101111000,[.raw 2 0x1f5d57f 23 0x538053705340a31052b02130212041102101413013002]⟩,⟨2,0x591606e442efe,0x110101211000,[.raw 2 0x35ddd7f 27 0x53814370a3419310530052b0a241e22022108200a0c1e17013202]⟩,⟨2,0x5b305ce70cf9c,0x110101020111,[.raw 2 0x35ddfd5 29 0x1e3805370530012a0a241a21041d02150a0c14022d1501380131012b06]⟩,⟨2,0xa50b2aa6debf6,0x110101020011,[.raw 2 0x35ddff5 14 0x13302240401380131012b020208]⟩,⟨2,0x38553a0ec56a2,0x1010200111,[.raw 2 0x3f77fd5 27 0x13602053814370a3419310530052b0a241e2202210820460c1e17]⟩,⟨2,0x96808a1fd96,0x1001010120100,[.raw 2 0x1f777df 14 0x13802020401330131012b022408]⟩,⟨2,0x1a4c2a1a352f2,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020133020c04]⟩,⟨2,0x6f277318b4988,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013302]⟩,⟨2,0x76aa5d21d96,0x1110101211000,[.raw 2 0x15ddd7f 27 0x53814370a3419310530052b0a241e2202210820460c1e17013602]⟩,⟨2,0x9c2f2d89a575e,0x110101021011,[.raw 2 0x35ddf75 14 0x1330131012b0224080138020204]⟩,⟨2,0x9917c325206be,0x1001120111000,[.raw 2 0x1f5f57f 25 0xf380a310a2b0a24021f021d0218021402120f130130020604]⟩,⟨2,0xbd2e4cad608ea,0x1201101110000,[.raw 2 0x1f5d5ff 29 0x64386437022a01290227281d1412321101c80c02931301310130012b06]⟩,⟨2,0x21d20cb23e802,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013802]⟩,⟨2,0xddf4587ce83e,0x10120101100,[.raw 2 0x3ddf75f 29 0x12f02053805370534053305313c30692e322b022714120e0d140c6419]⟩,⟨2,0x89c6085f0860,0x1121111000,[.raw 2 0x3f5d57f 25 0xf3705360a340a31052f021f021a021904180f130130020c04]⟩,⟨2,0x1de7f036751c0,0x1001121111000,[.raw 2 0x1f5d57f 25 0x1e3719341e31192e01270a200a19161814170a106915013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6783.length) := [(0x460d4a4c88d594,0,56),(0xf89a928fdc3e2,2,39),(0x8682842acd34a,3,40),(0x3a23036283350c,12,17),(0x110a714d95b4f4,13,48),(0xd0f01958bfc10,14,43),(0x3b5bb73ecbd70c,14,49),(0x107c133386fa42,14,55),(0x27aaa81a5f6f38,14,56),(0x17836b662b9a0,15,43),(0x49497f17d44a8,16,47),(0x104b2cd2dcf64,17,17),(0x398352c385681c,17,55),(0x2609d10ef98968,18,43),(0x72deb021a8672c,18,56),(0x20d1969127c4e,20,47),(0x109e923aee2ec,21,29),(0x288a359bbbdc0,22,22),(0x22264f9f480e4,22,25),(0x1a570933f8c7a4,22,29),(0x3d5902a4a8db0,22,33),(0x352b11f7403648,22,34),(0xab7a7c2905c028,22,36),(0xa8c9984767668,24,46),(0xc8cccec544212,24,49),(0xeb286ca87fcd2,24,55),(0x542841ddb4da0c,24,56),(0xe42e8c3e7f0ac,26,48),(0x16fe8ac52dfb94,26,49),(0xb8345b2f38596,27,49),(0x1593e59e8cfb68,28,49),(0x1abecaa098bd84,29,29),(0x50df9100ab704,29,36),(0x5852981a248f8,29,47),(0x1cde9c1074480,29,48),(0x54929990f97e44,29,49),(0x94f49a1b574bc8,29,55),(0xa35a09a2e9652,31,48),(0x1d9f06a927a580,31,52),(0x4c986bd8448f8,31,56),(0x689c9501387610,32,36),(0x33daf36fd028e0,33,43),(0xcbabb04bca062,36,52),(0xa9c4ef74c67f,40,47),(0x1249b194885bc,40,49),(0xc93a720fa53a4,45,49),(0x13ac3d37b922d6,46,50),(0x213945a3889d,46,54),(0x342ff48f97a292,47,47),(0x2ac48cb2212856,47,52),(0xb0de796fb99ff1,47,55),(0x1389d6dada236d,47,56),(0x3c9d8e820df427,48,48),(0x2232b836d55da7,48,49),(0x19c2536039c175,48,52),(0x37014058a7c594,50,54),(0x59c37533cfcea,54,54),(0x25ac9b8f70993f,54,56)]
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
theorem conclusion : AffineWireTree.Solves t6783 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6783

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve6783 : AffineWireTree.Solves t6783 goal := N6783.conclusion
theorem solve6782 : AffineWireTree.Solves t6782 goal := N6782.conclusion
theorem solve6781 : AffineWireTree.Solves t6781 goal := N6781.conclusion
theorem solve6780 : AffineWireTree.Solves t6780 goal := AffineWireTree.combine t6780 l6780 goal solve6781 solve6782
theorem solve6779 : AffineWireTree.Solves t6779 goal := N6779.conclusion
theorem solve6778 : AffineWireTree.Solves t6778 goal := N6778.conclusion
theorem solve6777 : AffineWireTree.Solves t6777 goal := N6777.conclusion
theorem solve6776 : AffineWireTree.Solves t6776 goal := AffineWireTree.combine t6776 l6776 goal solve6777 solve6778
theorem solve6775 : AffineWireTree.Solves t6775 goal := AffineWireTree.combine t6775 l6775 goal solve6776 solve6779
theorem solve6774 : AffineWireTree.Solves t6774 goal := AffineWireTree.combine t6774 l6774 goal solve6775 solve6780
theorem solve6773 : AffineWireTree.Solves t6773 goal := AffineWireTree.combine t6773 l6773 goal solve6774 solve6783
theorem solve6772 : AffineWireTree.Solves t6772 goal := N6772.conclusion
theorem solve6771 : AffineWireTree.Solves t6771 goal := N6771.conclusion
theorem solve6770 : AffineWireTree.Solves t6770 goal := N6770.conclusion
theorem solve6769 : AffineWireTree.Solves t6769 goal := N6769.conclusion
theorem solve6768 : AffineWireTree.Solves t6768 goal := AffineWireTree.combine t6768 l6768 goal solve6769 solve6770
theorem solve6767 : AffineWireTree.Solves t6767 goal := AffineWireTree.combine t6767 l6767 goal solve6768 solve6771
theorem solve6766 : AffineWireTree.Solves t6766 goal := AffineWireTree.combine t6766 l6766 goal solve6767 solve6772
theorem solve6765 : AffineWireTree.Solves t6765 goal := AffineWireTree.combine t6765 l6765 goal solve6766 solve6773
theorem solve6764 : AffineWireTree.Solves t6764 goal := N6764.conclusion
theorem solve6763 : AffineWireTree.Solves t6763 goal := N6763.conclusion
theorem solve6762 : AffineWireTree.Solves t6762 goal := AffineWireTree.combine t6762 l6762 goal solve6763 solve6764
theorem solve6761 : AffineWireTree.Solves t6761 goal := N6761.conclusion
theorem solve6760 : AffineWireTree.Solves t6760 goal := N6760.conclusion
theorem solve6759 : AffineWireTree.Solves t6759 goal := AffineWireTree.combine t6759 l6759 goal solve6760 solve6761
theorem solve6758 : AffineWireTree.Solves t6758 goal := N6758.conclusion
theorem solve6757 : AffineWireTree.Solves t6757 goal := AffineWireTree.combine t6757 l6757 goal solve6758 solve6759
theorem solve6756 : AffineWireTree.Solves t6756 goal := N6756.conclusion
theorem solve6755 : AffineWireTree.Solves t6755 goal := AffineWireTree.combine t6755 l6755 goal solve6756 solve6757
theorem solve6754 : AffineWireTree.Solves t6754 goal := AffineWireTree.combine t6754 l6754 goal solve6755 solve6762
theorem solve6753 : AffineWireTree.Solves t6753 goal := N6753.conclusion
theorem solve6752 : AffineWireTree.Solves t6752 goal := N6752.conclusion
theorem solve6751 : AffineWireTree.Solves t6751 goal := AffineWireTree.combine t6751 l6751 goal solve6752 solve6753
theorem solve6750 : AffineWireTree.Solves t6750 goal := AffineWireTree.combine t6750 l6750 goal solve6751 solve6754
theorem solve6749 : AffineWireTree.Solves t6749 goal := N6749.conclusion
theorem solve6748 : AffineWireTree.Solves t6748 goal := N6748.conclusion
theorem solve6747 : AffineWireTree.Solves t6747 goal := AffineWireTree.combine t6747 l6747 goal solve6748 solve6749
theorem solve6746 : AffineWireTree.Solves t6746 goal := N6746.conclusion
theorem solve6745 : AffineWireTree.Solves t6745 goal := N6745.conclusion
theorem solve6744 : AffineWireTree.Solves t6744 goal := AffineWireTree.combine t6744 l6744 goal solve6745 solve6746
theorem solve6743 : AffineWireTree.Solves t6743 goal := AffineWireTree.combine t6743 l6743 goal solve6744 solve6747
theorem solve6742 : AffineWireTree.Solves t6742 goal := N6742.conclusion
theorem solve6741 : AffineWireTree.Solves t6741 goal := N6741.conclusion
theorem solve6740 : AffineWireTree.Solves t6740 goal := AffineWireTree.combine t6740 l6740 goal solve6741 solve6742
theorem solve6739 : AffineWireTree.Solves t6739 goal := AffineWireTree.combine t6739 l6739 goal solve6740 solve6743
theorem solve6738 : AffineWireTree.Solves t6738 goal := AffineWireTree.combine t6738 l6738 goal solve6739 solve6750
theorem solve6737 : AffineWireTree.Solves t6737 goal := AffineWireTree.combine t6737 l6737 goal solve6738 solve6765
theorem solve6736 : AffineWireTree.Solves t6736 goal := N6736.conclusion
theorem solve6735 : AffineWireTree.Solves t6735 goal := N6735.conclusion
theorem solve6734 : AffineWireTree.Solves t6734 goal := N6734.conclusion
theorem solve6733 : AffineWireTree.Solves t6733 goal := AffineWireTree.combine t6733 l6733 goal solve6734 solve6735
theorem solve6732 : AffineWireTree.Solves t6732 goal := N6732.conclusion
theorem solve6731 : AffineWireTree.Solves t6731 goal := N6731.conclusion
theorem solve6730 : AffineWireTree.Solves t6730 goal := N6730.conclusion
theorem solve6729 : AffineWireTree.Solves t6729 goal := AffineWireTree.combine t6729 l6729 goal solve6730 solve6731
theorem solve6728 : AffineWireTree.Solves t6728 goal := N6728.conclusion
theorem solve6727 : AffineWireTree.Solves t6727 goal := AffineWireTree.combine t6727 l6727 goal solve6728 solve6729
theorem solve6726 : AffineWireTree.Solves t6726 goal := AffineWireTree.combine t6726 l6726 goal solve6727 solve6732
theorem solve6725 : AffineWireTree.Solves t6725 goal := N6725.conclusion
theorem solve6724 : AffineWireTree.Solves t6724 goal := N6724.conclusion
theorem solve6723 : AffineWireTree.Solves t6723 goal := N6723.conclusion
theorem solve6722 : AffineWireTree.Solves t6722 goal := AffineWireTree.combine t6722 l6722 goal solve6723 solve6724
theorem solve6721 : AffineWireTree.Solves t6721 goal := AffineWireTree.combine t6721 l6721 goal solve6722 solve6725
theorem solve6720 : AffineWireTree.Solves t6720 goal := AffineWireTree.combine t6720 l6720 goal solve6721 solve6726
theorem solve6719 : AffineWireTree.Solves t6719 goal := AffineWireTree.combine t6719 l6719 goal solve6720 solve6733
theorem solve6718 : AffineWireTree.Solves t6718 goal := AffineWireTree.combine t6718 l6718 goal solve6719 solve6736
theorem solve6717 : AffineWireTree.Solves t6717 goal := AffineWireTree.combine t6717 l6717 goal solve6718 solve6737
theorem solve6716 : AffineWireTree.Solves t6716 goal := N6716.conclusion
theorem solve6715 : AffineWireTree.Solves t6715 goal := N6715.conclusion
theorem solve6714 : AffineWireTree.Solves t6714 goal := N6714.conclusion
theorem solve6713 : AffineWireTree.Solves t6713 goal := AffineWireTree.combine t6713 l6713 goal solve6714 solve6715
theorem solve6712 : AffineWireTree.Solves t6712 goal := AffineWireTree.combine t6712 l6712 goal solve6713 solve6716
theorem solve6711 : AffineWireTree.Solves t6711 goal := N6711.conclusion
theorem solve6710 : AffineWireTree.Solves t6710 goal := N6710.conclusion
theorem solve6709 : AffineWireTree.Solves t6709 goal := AffineWireTree.combine t6709 l6709 goal solve6710 solve6711
theorem solve6708 : AffineWireTree.Solves t6708 goal := AffineWireTree.combine t6708 l6708 goal solve6709 solve6712
theorem solve6707 : AffineWireTree.Solves t6707 goal := N6707.conclusion
theorem solve6706 : AffineWireTree.Solves t6706 goal := N6706.conclusion
theorem solve6705 : AffineWireTree.Solves t6705 goal := AffineWireTree.combine t6705 l6705 goal solve6706 solve6707
theorem solve6704 : AffineWireTree.Solves t6704 goal := AffineWireTree.combine t6704 l6704 goal solve6705 solve6708
theorem solve6703 : AffineWireTree.Solves t6703 goal := N6703.conclusion
theorem solve6702 : AffineWireTree.Solves t6702 goal := N6702.conclusion
theorem solve6701 : AffineWireTree.Solves t6701 goal := AffineWireTree.combine t6701 l6701 goal solve6702 solve6703
theorem solve6700 : AffineWireTree.Solves t6700 goal := N6700.conclusion
theorem solve6699 : AffineWireTree.Solves t6699 goal := AffineWireTree.combine t6699 l6699 goal solve6700 solve6701
theorem solve6698 : AffineWireTree.Solves t6698 goal := N6698.conclusion
theorem solve6697 : AffineWireTree.Solves t6697 goal := N6697.conclusion
theorem solve6696 : AffineWireTree.Solves t6696 goal := AffineWireTree.combine t6696 l6696 goal solve6697 solve6698
theorem solve6695 : AffineWireTree.Solves t6695 goal := N6695.conclusion
theorem solve6694 : AffineWireTree.Solves t6694 goal := AffineWireTree.combine t6694 l6694 goal solve6695 solve6696
theorem solve6693 : AffineWireTree.Solves t6693 goal := N6693.conclusion
theorem solve6692 : AffineWireTree.Solves t6692 goal := N6692.conclusion
theorem solve6691 : AffineWireTree.Solves t6691 goal := AffineWireTree.combine t6691 l6691 goal solve6692 solve6693
theorem solve6690 : AffineWireTree.Solves t6690 goal := AffineWireTree.combine t6690 l6690 goal solve6691 solve6694
theorem solve6689 : AffineWireTree.Solves t6689 goal := AffineWireTree.combine t6689 l6689 goal solve6690 solve6699
theorem solve6688 : AffineWireTree.Solves t6688 goal := AffineWireTree.combine t6688 l6688 goal solve6689 solve6704
theorem solve6687 : AffineWireTree.Solves t6687 goal := AffineWireTree.combine t6687 l6687 goal solve6688 solve6717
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
    have v5985 : Valid t5985 x := by
      refine push_valid 38 t3089 ⟨negLinear l3089, true⟩ x v3089 ?_
      change 0 < evalLinear (negLinear l3089) x
      rw [evalLinear_neg, e3089]
      exact neg_pos.mpr (hneg 3406 (by decide))
    have e5985 : evalLinear l5985 x = signedMass w 4819 := eval_mask w 4819 l5985 (by decide +kernel)
    have v5986 : Valid t5986 x := by
      refine push_valid 38 t5985 ⟨l5985, false⟩ x v5985 ?_
      change 0 ≤ evalLinear l5985 x
      rw [e5985]
      exact hpos 4819 (by decide)
    have e5986 : evalLinear l5986 x = signedMass w 6739 := eval_mask w 6739 l5986 (by decide +kernel)
    have v6680 : Valid t6680 x := by
      refine push_valid 38 t5986 ⟨negLinear l5986, true⟩ x v5986 ?_
      change 0 < evalLinear (negLinear l5986) x
      rw [evalLinear_neg, e5986]
      exact neg_pos.mpr (hneg 6739 (by decide))
    have e6680 : evalLinear l6680 x = signedMass w 3207 := eval_mask w 3207 l6680 (by decide +kernel)
    have v6681 : Valid t6681 x := by
      refine push_valid 38 t6680 ⟨l6680, false⟩ x v6680 ?_
      change 0 ≤ evalLinear l6680 x
      rw [e6680]
      exact hpos 3207 (by decide)
    have e6681 : evalLinear l6681 x = signedMass w 5835 := eval_mask w 5835 l6681 (by decide +kernel)
    have v6682 : Valid t6682 x := by
      refine push_valid 38 t6681 ⟨l6681, false⟩ x v6681 ?_
      change 0 ≤ evalLinear l6681 x
      rw [e6681]
      exact hpos 5835 (by decide)
    have e6682 : evalLinear l6682 x = signedMass w 3416 := eval_mask w 3416 l6682 (by decide +kernel)
    have v6686 : Valid t6686 x := by
      refine push_valid 38 t6682 ⟨negLinear l6682, true⟩ x v6682 ?_
      change 0 < evalLinear (negLinear l6682) x
      rw [evalLinear_neg, e6682]
      exact neg_pos.mpr (hneg 3416 (by decide))
    have e6686 : evalLinear l6686 x = signedMass w 3667 := eval_mask w 3667 l6686 (by decide +kernel)
    have v6687 : Valid t6687 x := by
      refine push_valid 38 t6686 ⟨l6686, false⟩ x v6686 ?_
      change 0 ≤ evalLinear l6686 x
      rw [e6686]
      exact hpos 3667 (by decide)
    exact solve6687 x (fun j => hw.nonneg _) (weights_mass w hw) v6687
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
