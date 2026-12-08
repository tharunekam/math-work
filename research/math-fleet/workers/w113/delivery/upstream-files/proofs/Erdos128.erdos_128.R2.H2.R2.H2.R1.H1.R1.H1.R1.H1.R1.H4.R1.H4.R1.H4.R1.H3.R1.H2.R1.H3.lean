import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
def t18176 := AffineClosure.negative t17626 l17626
def l18176 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t18177 := AffineClosure.positive t18176 l18176
def l18177 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t18178 := AffineClosure.positive t18177 l18177
def l18178 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t18179 := AffineClosure.positive t18178 l18178
def l18179 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t18180 := AffineClosure.positive t18179 l18179
def l18180 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t18181 := AffineClosure.positive t18180 l18180
def l18181 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t18182 := AffineClosure.positive t18181 l18181
def t18183 := AffineClosure.negative t18181 l18181
def l18183 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t18184 := AffineClosure.positive t18183 l18183
def t18185 := AffineClosure.negative t18183 l18183
def l18185 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t18186 := AffineClosure.positive t18185 l18185
def t18187 := AffineClosure.negative t18185 l18185
def t18188 := AffineClosure.negative t18180 l18180
def l18188 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t18189 := AffineClosure.positive t18188 l18188
def t18190 := AffineClosure.negative t18188 l18188
def l18190 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t18191 := AffineClosure.positive t18190 l18190
def l18191 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t18192 := AffineClosure.positive t18191 l18191
def t18193 := AffineClosure.negative t18191 l18191
def l18193 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t18194 := AffineClosure.positive t18193 l18193
def l18194 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t18195 := AffineClosure.positive t18194 l18194
def t18196 := AffineClosure.negative t18194 l18194
def t18197 := AffineClosure.negative t18193 l18193
def t18198 := AffineClosure.negative t18190 l18190
def l18198 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t18199 := AffineClosure.positive t18198 l18198
def l18199 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t18200 := AffineClosure.positive t18199 l18199
def t18201 := AffineClosure.negative t18199 l18199
def l18201 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,-1,1,1]
def t18202 := AffineClosure.positive t18201 l18201
def t18203 := AffineClosure.negative t18201 l18201
def l18203 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t18204 := AffineClosure.positive t18203 l18203
def t18205 := AffineClosure.negative t18203 l18203
def t18206 := AffineClosure.negative t18198 l18198
def t18207 := AffineClosure.negative t18179 l18179
def l18207 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t18208 := AffineClosure.positive t18207 l18207
def l18208 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t18209 := AffineClosure.positive t18208 l18208
def l18209 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t18210 := AffineClosure.positive t18209 l18209
def t18211 := AffineClosure.negative t18209 l18209
def t18212 := AffineClosure.negative t18208 l18208
def t18213 := AffineClosure.negative t18207 l18207
def l18213 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t18214 := AffineClosure.positive t18213 l18213
def l18214 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t18215 := AffineClosure.positive t18214 l18214
def t18216 := AffineClosure.negative t18214 l18214
def l18216 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t18217 := AffineClosure.positive t18216 l18216
def l18217 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t18218 := AffineClosure.positive t18217 l18217
def t18219 := AffineClosure.negative t18217 l18217
def t18220 := AffineClosure.negative t18216 l18216
def t18221 := AffineClosure.negative t18213 l18213
def l18221 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t18222 := AffineClosure.positive t18221 l18221
def t18223 := AffineClosure.negative t18221 l18221
def l18223 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t18224 := AffineClosure.positive t18223 l18223
def t18225 := AffineClosure.negative t18223 l18223
def t18226 := AffineClosure.negative t18178 l18178
def l18226 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t18227 := AffineClosure.positive t18226 l18226
def l18227 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t18228 := AffineClosure.positive t18227 l18227
def t18229 := AffineClosure.negative t18227 l18227
def t18230 := AffineClosure.negative t18226 l18226
def l18230 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t18231 := AffineClosure.positive t18230 l18230
def t18232 := AffineClosure.negative t18230 l18230
def l18232 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t18233 := AffineClosure.positive t18232 l18232
def t18234 := AffineClosure.negative t18232 l18232
def t18235 := AffineClosure.negative t18177 l18177
def l18235 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,-1]
def t18236 := AffineClosure.positive t18235 l18235
def l18236 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t18237 := AffineClosure.positive t18236 l18236
def t18238 := AffineClosure.negative t18236 l18236
def l18238 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,1,-1,-1]
def t18239 := AffineClosure.positive t18238 l18238
def l18239 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t18240 := AffineClosure.positive t18239 l18239
def l18240 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t18241 := AffineClosure.positive t18240 l18240
def l18241 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t18242 := AffineClosure.positive t18241 l18241
def t18243 := AffineClosure.negative t18241 l18241
def t18244 := AffineClosure.negative t18240 l18240
def l18244 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t18245 := AffineClosure.positive t18244 l18244
def t18246 := AffineClosure.negative t18244 l18244
def t18247 := AffineClosure.negative t18239 l18239
def l18247 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t18248 := AffineClosure.positive t18247 l18247
def l18248 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t18249 := AffineClosure.positive t18248 l18248
def l18249 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t18250 := AffineClosure.positive t18249 l18249
def t18251 := AffineClosure.negative t18249 l18249
def t18252 := AffineClosure.negative t18248 l18248
def l18252 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t18253 := AffineClosure.positive t18252 l18252
def l18253 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t18254 := AffineClosure.positive t18253 l18253
def t18255 := AffineClosure.negative t18253 l18253
def t18256 := AffineClosure.negative t18252 l18252
def t18257 := AffineClosure.negative t18247 l18247
def l18257 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t18258 := AffineClosure.positive t18257 l18257
def l18258 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t18259 := AffineClosure.positive t18258 l18258
def l18259 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,-1,1,1,1,-1]
def t18260 := AffineClosure.positive t18259 l18259
def l18260 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t18261 := AffineClosure.positive t18260 l18260
def t18262 := AffineClosure.negative t18260 l18260
def t18263 := AffineClosure.negative t18259 l18259
def t18264 := AffineClosure.negative t18258 l18258
def l18264 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,-1]
def t18265 := AffineClosure.positive t18264 l18264
def t18266 := AffineClosure.negative t18264 l18264
def l18266 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t18267 := AffineClosure.positive t18266 l18266
def t18268 := AffineClosure.negative t18266 l18266
def l18268 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t18269 := AffineClosure.positive t18268 l18268
def t18270 := AffineClosure.negative t18268 l18268
def t18271 := AffineClosure.negative t18257 l18257
def l18271 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t18272 := AffineClosure.positive t18271 l18271
def t18273 := AffineClosure.negative t18271 l18271
def l18273 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t18274 := AffineClosure.positive t18273 l18273
def t18275 := AffineClosure.negative t18273 l18273
def t18276 := AffineClosure.negative t18238 l18238
def l18276 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t18277 := AffineClosure.positive t18276 l18276
def t18278 := AffineClosure.negative t18276 l18276
def t18279 := AffineClosure.negative t18235 l18235
def l18279 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t18280 := AffineClosure.positive t18279 l18279
def t18281 := AffineClosure.negative t18279 l18279
def l18281 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t18282 := AffineClosure.positive t18281 l18281
def l18282 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t18283 := AffineClosure.positive t18282 l18282
def l18283 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t18284 := AffineClosure.positive t18283 l18283
def l18284 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,-1,1,1,-1]
def t18285 := AffineClosure.positive t18284 l18284
def t18286 := AffineClosure.negative t18284 l18284
def t18287 := AffineClosure.negative t18283 l18283
def l18287 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,-1,1,1,-1]
def t18288 := AffineClosure.positive t18287 l18287
def l18288 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t18289 := AffineClosure.positive t18288 l18288
def t18290 := AffineClosure.negative t18288 l18288
def l18290 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t18291 := AffineClosure.positive t18290 l18290
def t18292 := AffineClosure.negative t18290 l18290
def t18293 := AffineClosure.negative t18287 l18287
def l18293 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,-1]
def t18294 := AffineClosure.positive t18293 l18293
def t18295 := AffineClosure.negative t18293 l18293
def t18296 := AffineClosure.negative t18282 l18282
def t18297 := AffineClosure.negative t18281 l18281
def l18297 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t18298 := AffineClosure.positive t18297 l18297
def t18299 := AffineClosure.negative t18297 l18297
def l18299 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,1]
def t18300 := AffineClosure.positive t18299 l18299
def t18301 := AffineClosure.negative t18299 l18299
end W113Vega13.C00

namespace W113Vega13.C00.N18182
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18182
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18182.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x77403e5126e82d569536,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0xfcbe5c69fc3bdd8bd96c,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13802012c0209020306]⟩,⟨2,0xfb66841db9a986c12792,0x2010010000111,[.raw 2 0x3df7fd5 10 0x1380201330131013006]⟩,⟨2,0x14041d7ad896d0b783b24,0x1001010100120,[.raw 2 0x1f777df 10 0x1370201300224020306]⟩,⟨2,0x3db8a2022d2e7d0560a86,0x1000010201110,[.raw 2 0x1ff7f57 22 0x1390264327d2c032902283222141d501c0a1501fa11]⟩,⟨2,0x1522f50a9e53a9a19704e,0x1001010121100,[.raw 2 0x1f7775f 8 0x135020130022404]⟩,⟨2,0x7474d4905b4cf2622f3a,0x1000010101120,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0x1ad234ae0cf391e90f1a4,0x1000110121100,[.raw 2 0x1fd775f 8 0x135022404013002]⟩,⟨2,0x1130bd0a82bb7003f82e,0x110101011021,[.raw 2 0x35ddd7d 10 0x1300224020306013702]⟩,⟨2,0xe4d9a3b219e0deffba2a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x54c93d92a24b319b1b1e,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0x21483bd79d3184dc4b3c8,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x76b66ef2e6361dfcf274,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404013502]⟩,⟨2,0xbc6f8b16b3408ac0aa48,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xb7586e7022dc31a7085e,0x111001020011,[.raw 2 0x357dff5 8 0x130020135022404]⟩,⟨2,0x1a3f9c90622c5edbdb3e,0x1000110100120,[.raw 2 0x1fd77df 10 0x1370224040130020304]⟩,⟨2,0x4d3928c8ac8921243e92,0x1200110101100,[.raw 2 0x1fd775f 6 0x13302013002]⟩,⟨2,0x3b7a553f82c8689ab2b4,0x100101210100,[.raw 2 0x37ddddf 10 0x12c02012b0222020306]⟩,⟨2,0xf78676cb257c2c5fbd90,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0xb1d5f9e3cee83d30d2c,0x2100110101100,[.raw 2 0x37d775f 10 0x1330201380131013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18182.length) := [(0x2aef3d18125ff730cce8,3,40),(0x7ea2eb3a3ce85c12cdc,3,41),(0x22162e0ad66ae603012e8,13,14),(0x10d8f9c76b9a598d2f00c,13,23),(0x4fa3853cb7875d428424,13,43),(0x27b0d7d4399e6bdf2d922,13,54),(0x907277ce1ee883338bb8,14,15),(0x1f273ea4870e99d4f853e,14,57),(0x10a5e9751b8ba29d351dc,15,31),(0x36627d98f6b2e5724384,15,33),(0xe8abf2dd8c59e7c9e50e,15,46),(0x2711853bfc6b9fb1ae404,15,52),(0x10cc846895ef7fb8e574,17,18),(0xdb10707ecdda7477f540,17,51),(0x5c3f72a6f06a4204babb6,17,57),(0xc0eb2900a8563a303b94,18,18),(0xa14a7b71e245fc3eb9dc,18,24),(0x4e71d23b9105b9e65014,18,32),(0x116ff8d38bf7eacddb5a4,18,54),(0x3da8ed548dc2ce54ead12,19,54),(0xf3cd4481431bbf1e9984,20,44),(0x2551e61649d15f35f7e04,20,45),(0x333069d6ef244bf2cefe,20,46),(0x6b39eccd020a1a3ca0e0,22,40),(0x2f3aeecc76ad0a289a44,22,44),(0x4ac28fdf9088d36ff7bd8,22,45),(0x6beab4506c894e397188,22,51),(0xab180c544fc977bb65c,23,25),(0x32df408edc28a0512a4,23,38),(0xceac3c48fe4ecbc0a22,23,40),(0x806ae67a95ad3a7222ec,23,53),(0x64ca8c7152cd1628b924,23,57),(0x1753de426b819c1277610,24,25),(0x2312e51e7618d6f378f7c,24,26),(0x9be40244bf18a534ba54,24,28),(0x208ffa8ac8acc89a6838,24,38),(0x18b82c6945fc57189d0e,24,39),(0x10ab9d4c385217aba3c0,24,40),(0xdff829a6bdd595c056e,24,42),(0x10fcffeaad1b9f18db1c8,25,31),(0x97ab91b8d8f19f560192,26,51),(0x64294742bb3552b717874,26,56),(0xb1cb99f6005a7afddca56,26,57),(0x64e94f6dbb26d9bc61c,27,56),(0x4e5295a4bb524e32906e,28,40),(0x6a6ce6eac8b5540ea56e8,28,44),(0x2604c0c071a477def9f0,29,39),(0x98f27cf3b26056921a,29,42),(0x58f600683678ed5562b52,30,56),(0xeccf935d6896225da6f0,31,31),(0x3cfdea1c457d9df0ac0c,31,38),(0x112d0b6b607c2bc6d8238,31,56),(0x79fe6f9c10a06bd58450,32,32),(0xb5ca7ab202b313af06c4,33,33),(0x41bdf105e4711914954,33,40),(0xe11c089c73f465fbfeee,33,51),(0xdeaf9d04eb46f723f307,38,44),(0x831ad80afc310cf90dc5,38,46),(0x656102ff41b847894ce3,38,51),(0x338dfdd96ba088559740,38,57),(0x3f3a0a0d881a625b7b66,39,49),(0x14e7fea336421dec383d,39,54),(0x8941c6f6b4f23ad281c8,39,57),(0x39c4b8af41b4527c6d8,40,40),(0x265701af5766a210ed64,40,49),(0x3b8fdd548105f176a94c,40,50),(0x6bc542a73c205a1da16f,40,53),(0x596e655fca3317315c5d,40,56),(0xa14c5af289eb7112fad,41,46),(0x4af62d3bb25f12908b25,41,56),(0x8b06e675ba0f27dbaf0e,42,46),(0x6fb72737fedf9d5767a8,42,57)]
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
theorem conclusion : AffineWireTree.Solves t18182 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18182

namespace W113Vega13.C00.N18184
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18184
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18184.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2ed6db64ffe9a022b58b4,0x1001010100120,[.raw 2 0x1f777df 10 0x1370201300224020306]⟩,⟨2,0x1d5418eb6b0ae592d1a34,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x128b3bf276138ab68b65a,0x1000210100110,[.raw 2 0x1ff77d7 10 0x1370224040139020304]⟩,⟨2,0x422a8a5b2588dcf4e106,0x1001010101210,[.raw 2 0x1f77777 12 0x12f0201390138012c020308]⟩,⟨2,0x25e2084b62ef749fe0706,0x1000110121100,[.raw 2 0x1fd775f 8 0x135022404013002]⟩,⟨2,0x1c23cf04a6e5585e4047e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x85ba08947a77e72bc9b8,0x110101011021,[.raw 2 0x35ddd7d 10 0x1300224020306013702]⟩,⟨2,0x5143e97a517150842e78,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x6e06ce0e40e14ce8bde4,0x111001020011,[.raw 2 0x357dff5 8 0x130020135022404]⟩,⟨2,0x1c0de7e15d3e8544561a,0x2100110101100,[.raw 2 0x37d775f 10 0x1330201380131013006]⟩,⟨2,0x96189414d7cbf5f7d65e,0x1010010001211,[.raw 2 0x1df7f75 12 0x1380203040139012f012c06]⟩,⟨2,0x51356b51d35713b9e124,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0xf4c0d3554fc5f8ddfc6,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x1c5ec808a8a543663366,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x3e322fcd60d45407a23c,0x211001010011,[.raw 2 0x3d7ddf5 6 0x13002013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18184.length) := [(0xc60a2c180a13f5d823400,3,33),(0x1ddbf47f977b85d5f761c,3,38),(0x7d47b5d4797ff9c3609e,7,39),(0x44eaf5d96ae6e82c97a8,13,51),(0x1c96901c750db74eace94,13,54),(0xcf18990fa3ca73867f8c,13,56),(0x39a031c34d3d91d3025bc,14,35),(0x1c20cc445bfdd1ed4eb608,14,36),(0x14c7a3c14f0bce490f2e,14,51),(0xa6e76b33a511f9387eb6,15,56),(0x99fd46e1f6eff9e45c6e,15,58),(0x44f11e91a868207a3cc8,16,46),(0x2d263979787740ecd2492,16,52),(0x7e18d9daabcaee692a9f8,17,35),(0x1635f11ec8fe2e17a2c34,17,36),(0x1c6c66291b634426bcee8,17,47),(0x5ea994e285cc90f1a646,18,55),(0xb488f9604b0b9a3297e4,18,58),(0x8556674f21d1d8977ca6,20,46),(0x1615b0b59d9817f1b3ee,21,51),(0xcb2c5e2256bfb2707072c,22,35),(0x4309c9b20d362873b9148,22,51),(0x14fa2632ba43c4d16c240,22,58),(0x4944797e39b48784ca254,24,35),(0x17954bc8271efe5fb69554,24,36),(0x224b38712a2efca485fa,24,46),(0xe11d3f597f4f2508702e,24,55),(0x394a681ceebacd22ee6a0,25,46),(0x38794e87246f5510e478e,25,47),(0x1f1342fe8b4d695cba38,25,53),(0x581210cc1fee5321eaa82,25,56),(0x11883dccc41654434d40c,26,47),(0x6735888e8d295839c9170,26,51),(0x17e570411ab02f7d84e06,26,55),(0x496df0ff4c9e8206e1710,26,56),(0x6257afede32efb123641c,26,58),(0x15b6dbbd97a63a4567cdc,27,35),(0x185a7e905b5a7a242882c,29,29),(0x2bfb369165dc044d5d34,29,39),(0x282b1f1d53407bdd1a92e,30,47),(0x313ad7e30aa19404dc4a4,30,50),(0x28e1965e0bcf3b7a13bc0,30,51),(0x13c81cba4ee7fc4abecdc,31,32),(0xee9cb661812da9c42542,31,47),(0x1f35cc86c81991abc079e,31,56),(0xeb4bc1ff8c301046a7308,32,36),(0x1d617fa8f42f3cdda7f78,32,44),(0x307aa18abad3ec8ea3c9c,32,46),(0x5f9d3019d670df8c6c12,32,58),(0x81ed6e20d0a7a79f72aac,33,36),(0x18128a8ae3d0b8db2717c,33,47),(0x28bd2092ec96cb303c81c,33,58),(0xf443c0eedfe89e3f148,34,42),(0x8cb471eb19270dfe2cc96,34,46),(0x1fb79cb1c7b5d84b68102,35,38),(0x58ccf197fbbee7ee93f4,35,42),(0x428298b6e83fd4949f42,36,38),(0x1bdd67e41d809849ede44,36,53),(0x366a39a79a6dc502dba0,38,51),(0x5c66c7f93738bc98499a,38,58),(0x4e2a2942332bb7c244,39,39),(0x2b098b934a024411e3d,39,40),(0x1d32f47f9a26ed87001,39,47),(0xcaa97be55116c25e8d0,39,51),(0xa04cb04054089a58c4db,39,55),(0x7d186ec8ba27525dc9a0,39,58),(0x16c7b3b077382491085,40,40),(0x80d29b1cde9271c0a7a9,40,46),(0x3e7bdcb05cee17400b97,40,58),(0x60d492844c6cf0afb725,41,58),(0x18612664c6784fcf1dc1,42,51),(0x247a07101a342433f720,42,55),(0x5a8a0213010909a9d22dd,44,44),(0xdbd3647514c6d8ce87d69,45,56),(0x444f40562350b003f4ec9,46,49),(0x8425331716a3f8f182a8,47,54),(0x666cb6ee9176f752a3e6f,54,54)]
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
theorem conclusion : AffineWireTree.Solves t18184 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18184

namespace W113Vega13.C00.N18186
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18186
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18186.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xa2e6a322aec80e413a,0x1002010100110,[.raw 2 0x1ff77d7 8 0x137020139020304]⟩,⟨2,0xf85ec2ce0dd3a220a78a,0x1001010100120,[.raw 2 0x1f777df 10 0x1370201300224020306]⟩,⟨2,0xa5361aa712bb5b21f0fe,0x1000210100110,[.raw 2 0x1ff77d7 10 0x1370224040139020304]⟩,⟨2,0x12b357575de391b4f0fe,0x110101011021,[.raw 2 0x35ddd7d 10 0x1300224020306013702]⟩,⟨2,0xcd10c8368dfc87806e18,0x2001001010011,[.raw 2 0x3f7ddf5 29 0x13b0202c53a02c538039033032a102803270d261e211e163c0f06eb15]⟩,⟨2,0x1d0c85f05b5eddb7aa84,0x112101011001,[.raw 2 0x35ddd7d 8 0x139020304013702]⟩,⟨2,0xa7135bee362a5f7c8192,0x1000110121100,[.raw 2 0x1fd775f 8 0x135022404013002]⟩,⟨2,0x2c19b45651e50ac315a4,0x1001010121100,[.raw 2 0x1f7775f 8 0x135020130022404]⟩,⟨2,0x1a83049939af336d9da2,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x63e462b512b391081d6e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x53f39e1ac6835e53d556,0x1010010001211,[.raw 2 0x1df7f75 10 0x138020304012c020904]⟩,⟨2,0x644030b538cf5ef5352,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x70ed6881c4165a682e3c,0x2010010000111,[.raw 2 0x3df7fd5 10 0x1380201330131013006]⟩,⟨2,0x36cb24506100e6231e0,0x1001011010021,[.raw 2 0x1f75dfd 8 0x13b020704013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18186.length) := [(0x813a710390488bb91bc8,3,13),(0x25905f527aa31efd44934,3,25),(0x1b52d4fe28cb3c82b524,3,26),(0x3419f7ef03932296441b8,3,31),(0x9eceb8626635a3829d68,3,38),(0x10a7fffc2470f3e5e4da4,7,14),(0x12e3641966a0d0a36a6c8,7,32),(0xcc629384bccab6feb5fc,7,38),(0x3097cc2984088a081cde,7,39),(0x37f80e9869468eee4ca1e,7,43),(0x8af1180e2eef91a7aa38,7,56),(0x16871e331cb129e621ac6,13,51),(0xe21654637b082818591e,13,59),(0x215573677344eb6cb0b9c,14,35),(0x1a599f3a3491743a5ab74,14,36),(0x4b265d9372c4eaa18338,15,51),(0x19139849b48729fe9e012,15,56),(0xca29fa19d6170bd0a74,16,45),(0x105fdb383ace678f09730,16,46),(0x1cc4d3768fd26de5054c0,16,51),(0x257683063d6a9867c28e,17,51),(0x243e742275f341950544,19,51),(0x66f45bea3c40f8a4caec,22,35),(0xbf3eb7e1f4a6268f7df8,23,53),(0x5d8a03e04bcdd6ccf0e,23,59),(0x65511a2be83905a3cf28,24,32),(0x10776b364b57099a36dc,24,35),(0x87c49d458cb230df4370,24,46),(0x4abfe440241145f98a86,24,51),(0x4d0bdba3890e3306ae6,25,38),(0x3828fd5996f31b81fe720,25,46),(0x19821955753415365d80a,25,51),(0x28d3a49d4424c59c9591c,25,56),(0x36915bf99c7a69583bfce,25,59),(0x29956411b5afa61a74d42,26,51),(0x1a3dd0bc571abfbb8e2a2,26,56),(0x959e6ea2ae883e00a1a,29,39),(0xfdc433222a256ca8e174,30,46),(0x189c57e078ce0d72bb0fe,30,56),(0x24669b81abcfa0724020a,30,59),(0x1e6521a89c933bc617564,31,36),(0xf4087b47bb2ce0af5a22,32,44),(0x1ef8b53dc71c289278818,32,46),(0x3e3373336479219056c0,32,53),(0x5794971f7072303a7590,33,59),(0x10d7e47d9a6e428f2c7c,34,38),(0x5699923b27792dbf8480,34,40),(0x170e3c505f5b125408ae8,34,46),(0x15872039fc1c4f55dc024,34,56),(0xb7cae2b9896bc69d9060,35,38),(0xb028c819a7dd0e0ab330,36,38),(0xee2e9b0a0fb107dbe73e,36,45),(0xc74b8b35e3b797df2c6,38,44),(0x286de0a033ef84db846d,38,59),(0x33d656ca4e07d229a0b,39,44),(0x5310889e4cb925cec79,39,48),(0x2808ce9341ad890fa860,39,55),(0xce8c63b8b94bf41b0a,40,40),(0x356c9b1d7e976a45d3e8,40,46),(0x2789340d478869bf2054,40,48),(0x4928bc9d94787980e47,40,53),(0x851abe6c59b97d75c91,40,59),(0xb5290e9662384f1b39c,41,46),(0x40503b66d3cdc98af68b,44,44),(0x207480506f5017dcb8cf4,44,49),(0x109c0f94e2d7710fb92a9,44,51),(0xd3af57716c2c243b7e2e,45,56),(0x1cfe9268424db9b46a2cf,45,58),(0xb0be29c222d8c48f5393,46,55),(0x175685bc3f8f2576bb2be,46,56),(0x683c80f1fef0f6dddbca,47,47),(0x2fb0d7f1a831d88dfb33,49,59),(0x916bd2010afb7bcfa029,51,54),(0x32213013efeced0db463b,51,55),(0x3543f1a895b43abd567c5,54,59),(0x1c7c6e05f04e02accf3d3,55,55),(0x2efd629ba466c72c82504,56,56)]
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
theorem conclusion : AffineWireTree.Solves t18186 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18186

namespace W113Vega13.C00.N18187
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18187
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18187.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xc0c67cd,0x1001010100120,[.raw 2 0x1f777df 10 0x1370201300224020306]⟩,⟨2,0x3a6305a,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x215cab4,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13702013902240223020308]⟩,⟨2,0x11756759,0x1000110121100,[.raw 2 0x1fd775f 8 0x135022404013002]⟩,⟨2,0x29423d9,0x1000210100110,[.raw 2 0x1ff77d7 10 0x1370224040139020304]⟩,⟨2,0x114b0e3,0x2101001010011,[.raw 2 0x377ddf5 10 0x13602013b0138013106]⟩,⟨2,0x5767dd5,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1743e00,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13602013b02]⟩,⟨2,0x24981b0,0x110101010201,[.raw 2 0x35dddfd 12 0x1390138012c020308012f02]⟩,⟨2,0x1eb9ff6,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x624f22,0x110101211001,[.raw 2 0x35ddd7d 12 0x13902240223020308013702]⟩,⟨2,0x903bc1,0x112101011001,[.raw 2 0x35ddd7d 8 0x139020304013702]⟩,⟨2,0xfef32b,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13802012c0209020306]⟩,⟨2,0x33eda4,0x1010010001211,[.raw 2 0x1df7f75 10 0x138020304012c020904]⟩,⟨2,0x29084a2,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0x4de5d43,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18187.length) := [(0x3a2ce,0,0),(0x73f45,0,1),(0x741e9,0,2),(0x7438d,0,3),(0x74596,0,4),(0x745f6,0,5),(0x741a4,0,6),(0x7450c,0,7),(0x74169,0,8),(0x74363,0,9),(0x7461c,0,10),(0x74252,0,11),(0x744bb,0,12),(0x3a42f,1,1),(0x7493a,1,2),(0x74393,1,3),(0x7437b,1,4),(0x74007,1,5),(0x7470b,1,6),(0x74235,1,7),(0x74564,1,8),(0x74230,1,9),(0x7415b,1,10),(0x74323,1,11),(0x74214,1,12),(0x3a249,2,2),(0x743b5,2,3),(0x740b3,2,4),(0x741a2,2,5),(0x74551,2,6),(0x74115,2,7),(0x745c6,2,8),(0x7444f,2,9),(0x74119,2,10),(0x746b7,2,11),(0x742fe,2,12),(0x3a1f2,3,3),(0x743b8,3,4),(0x743bd,3,5),(0x74389,3,6),(0x74393,3,7),(0x743bc,3,8),(0x74394,3,9),(0x743b8,3,10),(0x743be,3,11),(0x74397,3,12),(0x2b359e96,3,15),(0xc7efec5,3,23),(0xa104da2,3,24),(0x20c21308,3,26),(0x288c01e7,3,31),(0x3337403,3,38),(0x2eba9389,3,45),(0x3a14d,4,4),(0x74427,4,5),(0x7427e,4,6),(0x74346,4,7),(0x74325,4,8),(0x7450c,4,9),(0x74372,4,10),(0x74616,4,11),(0x74593,4,12),(0x3a3dc,5,5),(0x741f1,5,6),(0x74540,5,7),(0x741ee,5,8),(0x7436d,5,9),(0x74506,5,10),(0x74157,5,11),(0x7432e,5,12),(0x3a235,6,6),(0x74168,6,7),(0x74463,6,8),(0x743b2,6,9),(0x74322,6,10),(0x745ca,6,11),(0x74373,6,12),(0x3a1e9,7,7),(0x7433d,7,8),(0x744a5,7,9),(0x74576,7,10),(0x7446e,7,11),(0x743f5,7,12),(0xd1eb4ea,7,14),(0x27ea26c1,7,43),(0x8d2d15d,7,46),(0x4a8aef82,7,49),(0x1d28279a,7,51),(0x13cf1e7c0,7,56),(0x3a2c2,8,8),(0x7437c,8,9),(0x743e4,8,10),(0x74391,8,11),(0x741db,8,12),(0x3a194,9,9),(0x74446,9,10),(0x74226,9,11),(0x74374,9,12),(0x3a1d7,10,10),(0x742d6,10,11),(0x7435f,10,12),(0x3a0f2,11,11),(0x74403,11,12),(0x3a35f,12,12),(0x17f20894,14,35),(0x3cf6f128,14,36),(0x19c9baa,14,47),(0x590996,14,55),(0x5f6bc16,15,46),(0x20d842eb,17,35),(0x3bec6b52,17,36),(0x473720f,18,55),(0xef509a8,24,51),(0x4768d47,25,51),(0xb2f366a,25,53),(0x100ed59,25,56),(0x1238c8ef,30,51),(0x50d0505,30,56),(0x2126ff7,31,51),(0x3898db,31,53),(0xd8f2694,32,35),(0x371dd101,32,36),(0xd55f63,32,45),(0x25d25cd9,32,51),(0x6b9dcd,32,56),(0x791c8eb,34,43),(0x40284a3,35,38),(0x7c4fcc4f,35,43),(0x90b5d2ef,35,46),(0x9cdf55fa,35,53),(0x4b0c9529,35,56),(0x5ec5e8ef,35,57),(0xc7402dbd,36,46),(0x76b2f7e3,36,53),(0x607bc4e3,36,56),(0x72bc59,38,46),(0x332395,39,46),(0x144aa46b,43,47),(0x8d49fbf,43,51),(0x37f7925,43,53),(0x1a3198bd,43,54),(0x4b829eb,44,59),(0x1cfb1319,45,51),(0xcd11914,45,56),(0x9999260,45,59),(0x1faa058,46,47),(0x1397bcdd,46,49),(0x31383f00,46,51),(0xf632a25,46,55),(0x10691b2a,46,59),(0xf4301d2,47,53),(0x371464a,47,54),(0x383e0b36,47,55),(0x14cf7fad,48,51),(0x6dc5986d,51,53),(0x3f54c687,51,56),(0x946d8af,53,54),(0xdbd41f2,53,56),(0x3d9ba4c,54,54),(0x22ab7bdd,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x26946,![27,-40,-29,0,10,15,-15,25,-5,7,11,-13,6]),(0xd9d84,![22,17,-38,0,-24,1,-7,-13,1,20,-15,40,22]),(0x514d865,![0,3,3,0,0,-2,0,-3,-2,-4,1,2,2]),(0x2ea88,![25,-29,-14,0,12,-6,16,40,10,3,-23,-28,3]),(0x14b24e,![19,-4,-21,0,6,-2,-3,-9,-21,5,-10,25,40]),(0x895cf,![11,-14,-8,0,-2,40,-12,-3,-20,-8,13,-13,-9])]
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
theorem conclusion : AffineWireTree.Solves t18187 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18187

namespace W113Vega13.C00.N18189
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18189
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18189.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xb1448c71b177185634c9882,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013802]⟩,⟨2,0x1ccce2c8b47ca9c5f694fff8,0x1001010100120,[.raw 2 0x1f777df 10 0x1370201300224020306]⟩,⟨2,0x1ab16905101e742735a3a78,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0xd94213e9bdcd587ce9e4d28,0x1001010121000,[.raw 2 0x1f7777f 23 0x1390205343c323c2c02290a242e210220041d02197d13]⟩,⟨2,0xf272eaa88b294da4101914,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0xaf1bff3e640ef3a1d0bc6ec,0x1011010001211,[.raw 2 0x1d77f75 8 0x132020304012c02]⟩,⟨2,0x1eda04f208eb9d788a62d2a,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0xa4ef73d9af5fcabfd363dfe,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x125d2455a8d0026c0f2cd384,0x1001020111000,[.raw 2 0x1f7f57f 19 0x139021932052d192c01290a24141f021b3c0f]⟩,⟨2,0x16e60d3bc84686d664cd724,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0x35bcb4b9d3e2183e6f99020,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13402013802]⟩,⟨2,0x258face2bf1299a32b5366e,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013202]⟩,⟨2,0x569d51033785ebcb9dd5d04,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x93b178a31118842b393d6bc,0x1101001020011,[.raw 2 0x177dff5 19 0x136020f390a32052e14240620021f021d0a0f]⟩,⟨2,0x5ccf8cb30d8d532ba0c44c0,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x57bc512dd31e40cf1788ec2,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x605436821586da1b390a7f2,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404013502]⟩,⟨2,0x3580cf625039bc51f7bb8d8,0x110101021011,[.raw 2 0x35ddf75 14 0x130022402030601390132012c06]⟩,⟨2,0x1c1c8cf5d876ed08282c6b4,0x110010200111,[.raw 2 0x35f7fd5 8 0x12d022204013102]⟩,⟨2,0x99900944a66e23bae10e000,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x1eb165ffb03457b814d7e9a,0x1000110121100,[.raw 2 0x1fd775f 8 0x135022404013002]⟩,⟨2,0x14171d2f8c5cee28c48eb34,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18189.length) := [(0x5bf14802da01042f9c7f042,14,52),(0x761350cd2e4e6510628a0b0,15,52),(0xbc5a34bd805a6965de752d8,16,18),(0x11863294e5b2fc57c5334fd0,16,31),(0x141a2b5bfd45df42d5db2f0,16,33),(0x1e1de5ab241ab80766acbf12,16,50),(0x68dc57fee198ca194c4b3c0,17,35),(0x2649af0725a4ee9fdacca2f0,17,36),(0x389ea0a9e101b299ea5ef70,18,25),(0x52d5b636e0cb97dda49bbfa0,18,36),(0x285e2a9844028b6e98d55e04,18,57),(0x14365a769fb88ffbfe2f79ae,19,49),(0x280bec05c6ed3c20f826f596,19,54),(0x11cabc84efa0aef48b9ca144,20,36),(0xa31bbaf549b23f2924624f6,20,43),(0x83c1579d6fd4ceeda577534,22,25),(0x1a4d0a76eede0ae82e2f3bb4,22,35),(0x5c641b7da4a8218b5782b3c4,22,36),(0x2c472f995fc6a76f940559c0,22,52),(0x1f6e3c6fcd916c8cb246d5e,23,57),(0x19d23deaad5959307950e254,24,35),(0xb619f8e013c15806a783764,24,36),(0x10cb08cd8185123599e6baec,24,57),(0x88f9b22af564de485e57488,25,49),(0x1f81493148e9de9869133fde,25,50),(0x2793be90751d8f5982a0e044,26,35),(0x16426db3376068e715b21094,26,52),(0x39c8b33534d62197deae9c40,26,57),(0x2f68e08df1edef4b15476cfc,27,43),(0x1003d4f4a260129f9fb57cb0,27,52),(0xa2bd68d8d7a54c0d82b7840,29,29),(0x4665be40e905e766a6354a,29,39),(0x1e816cbd3583b78a02c1bf2,29,40),(0x163c0db43025a1ee841290c,31,32),(0x3d28330b6413f2d9896fd2,31,39),(0xdbdc34169ff7524305bb6a,31,40),(0x214bd753d137f77620513108,31,43),(0xcb0be02a45d5bf582f1641a,31,52),(0xee370f9f18a77ac1d2547c4,32,32),(0x279313faf5100cbec33678da,32,46),(0x137d316d40b824825c7ae4c,33,33),(0x3f2d2478aa9a21e9bbed1600,33,36),(0x28797862301481c26b5a19c6,33,52),(0x1186f54d71fedee5c6dc0b3c,33,54),(0xd783b2f709706215ba21e6,34,40),(0x7c0dc36fcdbb015c5554a8a,34,42),(0x84f5400456534e90e06ff36,35,38),(0x11846c8e438e35c706fe7710,36,38),(0x25f3e6f86676de633d651ad,38,51),(0xd55594b842bc63cabd8242,38,52),(0x128e5726f280c24fa4b618c,38,57),(0x4a0ece5134af50736b67c1,39,43),(0x42e1e9aba244737c10244a0,39,44),(0x150b49cc1c51059a0bcf19a,39,46),(0x8319cf4fb51ca3a5389718,39,49),(0x1e019184f6221ec8a8f5a8b,39,54),(0x2529c95a9107b8fbf160c0,39,55),(0x67c04e7bc6eb8183a189c,40,40),(0x44cd1f28cfb6a9895253925,40,43),(0x36e6f49e28c32ec9cdb2d97,40,46),(0x195381330b271ec34de134d,40,50),(0x5afff380791fec25e464beb,40,57),(0x1785066f03754800ec57aca,41,46),(0x29bc1b2fc6bc907435b62fe,41,50),(0x103d65f41ebb23e3f0457d,42,43),(0x4df2537139a7f3b98ddd2ea,42,46),(0x1b6765628f2369829ae94b6,42,55),(0x36b6f379b1e45ba6b2a017c,42,57),(0x24fdbe5124c82dd8ab49e488,54,54),(0x361d5ff66aef40a80a7d3e2a,55,55)]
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
theorem conclusion : AffineWireTree.Solves t18189 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18189

namespace W113Vega13.C00.N18192
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18192.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x364a7,0x1001010100120,[.raw 2 0x1f777df 10 0x1370201300224020306]⟩,⟨2,0x1c908,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,6779,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13b0201330130012b06]⟩,⟨2,29093,0x1000200111100,[.raw 2 0x1fff55f 25 0x13b020a3a0f380f33052d142b0a240a22021f081d0a071915]⟩,⟨2,0x28f55,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13b020130020704]⟩,⟨2,0x2e459,0x1000110121100,[.raw 2 0x1fd775f 8 0x135022404013002]⟩,⟨2,28215,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,47536,0x2011011000011,[.raw 2 0x3d75ff5 10 0x12b02013b0133013006]⟩,⟨2,6200,0x2111011000011,[.raw 2 0x3575ff5 10 0x1330130012b06013b02]⟩,⟨2,1399,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩,⟨2,6765,0x110101011021,[.raw 2 0x35ddd7d 10 0x1300224020306013702]⟩,⟨2,75285,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,7527,0x111011000211,[.raw 2 0x3575ff5 21 0x53a05381930192e052d01260a1f0c0e3c11013b02]⟩,⟨2,16628,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,77905,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18192.length) := [(1083,0,0),(1944,0,1),(1794,0,2),(1983,0,3),(2280,0,4),(1917,0,5),(1929,0,6),(2019,0,7),(1914,0,8),(1927,0,9),(1998,0,10),(2249,0,11),(2302,0,12),(1014,1,1),(3000,1,2),(1996,1,3),(2120,1,4),(1795,1,5),(1523,1,6),(2109,1,7),(1835,1,8),(1794,1,9),(2224,1,10),(831,1,11),(1994,1,12),(1666,2,2),(2016,2,3),(1968,2,4),(1451,2,5),(1402,2,6),(1637,2,7),(1502,2,8),(1410,2,9),(2106,2,10),(1463,2,11),(2308,2,12),(0xedfe3,2,35),(0x6d87f4,2,36),(1019,3,3),(2037,3,4),(2022,3,5),(2003,3,6),(2020,3,7),(2058,3,8),(2014,3,9),(1992,3,10),(2001,3,11),(2025,3,12),(0x1c37b,3,23),(0x82524,3,26),(0x9df06,3,33),(63302,3,38),(0x283e4a,3,43),(0x1195f3,3,45),(66636,3,50),(0xf805b,3,53),(1019,4,4),(1724,4,5),(1809,4,6),(1955,4,7),(1739,4,8),(1729,4,9),(2304,4,10),(2805,4,11),(2080,4,12),(1138,5,5),(2514,5,6),(1914,5,7),(2253,5,8),(2248,5,9),(2066,5,10),(2650,5,11),(1897,5,12),(1155,6,6),(2498,6,7),(2492,6,8),(2582,6,9),(2102,6,10),(1861,6,11),(1369,6,12),(717,7,7),(1855,7,8),(1890,7,9),(1983,7,10),(3040,7,11),(2575,7,12),(0xab0e9,7,59),(1124,8,8),(2219,8,9),(2037,8,10),(2625,8,11),(1890,8,12),(1139,9,9),(2096,9,10),(2705,9,11),(1893,9,12),(641,10,10),(1365,10,11),(2398,10,12),(157,11,11),(1785,11,12),(0x9aade,11,43),(750,12,12),(0x567bc,13,43),(0xe2d88,14,35),(0x245ef,15,43),(0x39e12,17,35),(0x29798,18,36),(0xb7a33,21,35),(0x23dd9,22,43),(0x798fe,22,51),(39383,23,36),(0x35ad6,23,47),(93867,23,59),(0x306ab,25,34),(8680,25,40),(62478,25,59),(27993,26,51),(0x2d2cc,30,43),(0x1f17f,32,47),(0x7cf02,32,51),(0x43000,33,36),(0x9dd12,34,56),(563,35,38),(0x24181,35,43),(0x829d8,35,50),(0x2381b,35,51),(0x29085d,35,53),(0x4b355,35,55),(0x186084,35,58),(0x187d7d,35,59),(83406,36,38),(4088,36,40),(0xbb05d,36,44),(0x1c9d2a,36,45),(0x159118,36,53),(0xa72c4,36,56),(0x38beaa,36,58),(29056,39,46),(1654,40,43),(20585,40,46),(2488,40,47),(7364,40,55),(0x10a846,43,45),(0x912ba,43,53),(0x3d4d5,43,58),(0x183bfa,45,51),(0xd54b9,45,59),(88460,46,49),(0x7b867,46,55),(0xcb00b,47,51),(0x226e7,47,58),(80653,49,58),(87346,51,52),(0x10b2d2,51,53),(0x2f1dd,51,55),(85899,51,58),(0x172c3b,51,59),(0x293a3,55,56),(0x4e8b1,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(420,![36,13,-17,0,37,-21,-33,11,-21,-21,-15,40,25]),(463,![9,-3,-8,0,21,11,-23,36,11,12,-21,-40,-14]),(2058,![5,-20,-40,0,0,15,19,8,15,16,-5,26,-8]),(1504,![0,18,-15,0,1,-6,-1,-11,-6,-6,3,40,12]),(29257,![3,-3,-1,0,1,-1,-3,3,-1,-1,4,2,-2]),(206,![15,20,-16,0,4,-7,9,-9,-7,-7,-26,40,13]),(1283,![11,4,1,0,-21,-5,-16,19,-5,-5,36,38,-40])]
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
theorem conclusion : AffineWireTree.Solves t18192 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18192

namespace W113Vega13.C00.N18195
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18195
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18195.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x68575b7,0x1001010100210,[.raw 2 0x1f777f7 10 0x13702013c0204020306]⟩,⟨2,0xdbb3b39,0x1001010100120,[.raw 2 0x1f777df 10 0x1370201300224020306]⟩,⟨2,0x23d6324,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x74dec2b,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x68ed854,0x111021000011,[.raw 2 0x357dff5 8 0x13b020135022404]⟩,⟨2,0x33450bb,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013b02]⟩,⟨2,0x3ac012b,0x1000110121100,[.raw 2 0x1fd775f 8 0x135022404013002]⟩,⟨2,0x4e476ad,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x3666367,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xfde1af,0x1110010000211,[.raw 2 0x15f7ff5 12 0x13402013a0131012c020308]⟩,⟨2,0x36b558a,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0xc43b72,0x1001011010012,[.raw 2 0x1f75df7 10 0x13d02013c0222020306]⟩,⟨2,0x2e752c8,0x110100101102,[.raw 2 0x35df75f 10 0x13c0222020306013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18195.length) := [(0xc6e3f,0,0),(0x18d66b,0,1),(0x18d609,0,2),(0x18d6f9,0,3),(0x18daa5,0,4),(0x18d222,0,5),(0x18d493,0,6),(0x18d98b,0,7),(0x18d471,0,8),(0x18d45f,0,9),(0x18d944,0,10),(0x18d9cc,0,11),(0x18db4c,0,12),(0xc6c8a,1,1),(0x18d704,1,2),(0x18d73e,1,3),(0x18d572,1,4),(0x18d64e,1,5),(0x18d878,1,6),(0x18d5ba,1,7),(0x18d76d,1,8),(0x18d72c,1,9),(0x18d689,1,10),(0x18d93b,1,11),(0x18d687,1,12),(0xc6da3,2,2),(0x18d705,2,3),(0x18d5e8,2,4),(0x18d90c,2,5),(0x18d5e8,2,6),(0x18d672,2,7),(0x18d426,2,8),(0x18d3fd,2,9),(0x18d773,2,10),(0x18d971,2,11),(0x18d665,2,12),(0xc6b77,3,3),(0x18d701,3,4),(0x18d6ea,3,5),(0x18d722,3,6),(0x18d71b,3,7),(0x18d6fc,3,8),(0x18d71f,3,9),(0x18d712,3,10),(0x18d700,3,11),(0x18d71c,3,12),(0x6cd0d95,3,15),(0x15f8a30e,3,31),(0x419ee114,3,32),(0x1fdc21e6,3,33),(0x97125a4,3,43),(0x2c187e38,3,47),(0x71daa4de,3,52),(0x1fc2aa0a,3,53),(0x24758c9d,3,61),(0xc6f28,4,4),(0x18d3dc,4,5),(0x18d4f8,4,6),(0x18d77c,4,7),(0x18d5de,4,8),(0x18d5e1,4,9),(0x18d47f,4,10),(0x18d619,4,11),(0x18dd3d,4,12),(0x4d12fc8,4,36),(0xc6f05,5,5),(0x18d798,5,6),(0x18d65e,5,7),(0x18d816,5,8),(0x18d843,5,9),(0x18d5d5,5,10),(0x18d24d,5,11),(0x18d488,5,12),(0xc6ce8,6,6),(0x18d4ea,6,7),(0x18d9cd,6,8),(0x18d9e6,6,9),(0x18d58f,6,10),(0x18d6af,6,11),(0x18d3dd,6,12),(0xc6d0b,7,7),(0x18d5a3,7,8),(0x18d5d0,7,9),(0x18da09,7,10),(0x18d69d,7,11),(0x18d8bd,7,12),(0xc6dbc,8,8),(0x18db81,8,9),(0x18d51e,8,10),(0x18d358,8,11),(0x18d42f,8,12),(0xc6ddc,9,9),(0x18d547,9,10),(0x18d37b,9,11),(0x18d45b,9,12),(0xc6e2d,10,10),(0x18d99a,10,11),(0x18d570,10,12),(0xc6fe0,11,11),(0x18d650,11,12),(0xc6fa0,12,12),(0x3f0edaec,12,59),(0x81700ce,13,60),(0x12470d9,16,59),(0x4430e1a,16,60),(0x3f36b1a,17,51),(0x198131e1,18,35),(0x1a4a899d,22,35),(0x150435c0,22,51),(0x2f34492c,24,35),(0x6b66b829,24,36),(0x1a3e3aa,24,51),(0xb051a7b,28,51),(0x2b1f0a26,32,36),(0x1711636,32,43),(0x90cdf19,32,46),(0x4c301f6,32,51),(0xa68f02e,32,54),(0x7d9d785,32,60),(0x3949efc7,33,36),(0xf1f5c64,34,35),(0x4e6877ee,34,51),(0x6266c05,34,55),(0x684d0539,34,61),(0x351afd6,35,38),(0x8aa5a6,35,40),(0xcef093,35,42),(0x12df2ef7,35,46),(0x27b5333c,35,53),(0x13e57060,35,55),(0x4b63c3fa,35,58),(0x8cec80fa,35,60),(0x65a2c65,36,38),(0x48aa3756,36,48),(0x1c0bbbe9,36,50),(0xbae315f9,36,52),(0x21e1122a,36,53),(0x1a47ad6c,36,58),(0xbb04ddc3,36,60),(0x204911,39,59),(0x67d10a,39,60),(0x845be,40,59),(0x11226fd,40,61),(0x18fd4d7b,43,45),(0x3dbe44f5,43,47),(0x1147f4b2,43,54),(0x2d45bd2,43,56),(0xb6372a9,43,59),(0x245790d7,43,61),(0x14c2ba90,45,52),(0x17c044d0,46,49),(0x70cdcb7,46,51),(0x2595c04c,47,51),(0x1b68b18,47,52),(0x32351bfd,49,51),(0x1a244c0c,51,55),(0x32870d5f,51,58),(0x284471c,51,60),(0x1c8333e1,52,59),(0xc4f2a4c,54,59),(0x860d3a5,55,58),(0x306648,55,60),(0xa1d175c,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(64070,![25,-26,6,0,40,-14,-25,14,-16,-16,5,-2,21]),(0x1bdac8,![1,13,17,0,6,-17,7,-20,-13,-13,-13,40,-1]),(0x202639,![16,5,-36,0,14,-40,15,-2,24,24,-2,5,-1]),(0x9c1eb,![4,-5,11,0,4,3,-40,18,3,3,19,-40,-10]),(0x90afc,![40,7,2,0,4,-33,-22,25,-33,-33,33,37,31]),(0x193c1b,![6,2,-8,0,32,-1,-5,-5,-1,-1,-29,-20,40])]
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
theorem conclusion : AffineWireTree.Solves t18195 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18195

namespace W113Vega13.C00.N18196
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18196
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18196.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x1ab5aaf6477709ef060,0x120100111100,[.raw 2 0x37df55f 8 0x13d020404012b02]⟩,⟨2,0x2f6cd120172b306d442,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404013502]⟩,⟨2,0x6d415164ede245bdcc0,0x1001010100120,[.raw 2 0x1f777df 10 0x1370201300224020306]⟩,⟨2,0xba902b193e575ed1ac,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x383277d6b369f5a98d8,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b02013d020404]⟩,⟨2,0x157c651118d3326e91c,0x1200100111100,[.raw 2 0x1fdf55f 12 0x13d01360135022408013b02]⟩,⟨2,0x2994157ac6e97f61dc6,0x2100100111100,[.raw 2 0x37df55f 12 0x13d01360135022408012b02]⟩,⟨2,0x14318f6536c37786530,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13602013d020704]⟩,⟨2,0xbebf994278919a2922,0x1102001010011,[.raw 2 0x17fddf5 12 0x13602013d013a0131020708]⟩,⟨2,0x1310c37451f8f1c76c8,0x110101000211,[.raw 2 0x35ddff5 6 0x13902013502]⟩,⟨2,0x1a3245dbce8a5ddf846,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013b02]⟩,⟨2,0x527e14a29d2d47703da,0x1000110121100,[.raw 2 0x1fd775f 8 0x135022404013002]⟩,⟨2,0x22d0076fcf58950c906,0x210100101100,[.raw 2 0x3ddf75f 8 0x13d020136020704]⟩,⟨2,0x246a4e7727cd0664e06,0x2010110101100,[.raw 2 0x3dd775f 12 0x13d0135012b022408013602]⟩,⟨2,0x5593f363e698c7e92ce,0x1001010101210,[.raw 2 0x1f77777 8 0x12f02013c020404]⟩,⟨2,0x5147ef81a071878c0de,0x110100201100,[.raw 2 0x35dff5f 22 0x13d02012a01290128012701261421141a461901af11]⟩,⟨2,0x198e9d0386a86e9ccea,0x110101010201,[.raw 2 0x35dddfd 8 0x13c020404012f02]⟩,⟨2,0x2911a16deda37de9e06,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013d02]⟩,⟨2,0x59859a5cb3ebb378a60,0x1201011010011,[.raw 2 0x1f75df5 8 0x136020704013d02]⟩,⟨2,0x311d53627cf08c0c7c8,0x121001010011,[.raw 2 0x377ddf5 12 0x13002013d0135012b022408]⟩,⟨2,0x2e1cbb5aa7bab532694,0x110101000201,[.raw 2 0x35ddffd 8 0x13c020135020104]⟩,⟨2,0x19347600fbffd817bac,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x28ff93a0072009ddb52,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x1a5e09afecdc62e6de2,0x110210000111,[.raw 2 0x35f7fd5 12 0x13a01380134022408013102]⟩,⟨2,0x6437b5c6e7991d03868,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18196.length) := [(0x210e22861a48efad279c,3,33),(0x1378c6d893dea0b875a,3,38),(0x6f1af36e5683b6a42cc,3,40),(0x1e52fcc4d4a27c857ca,3,41),(0x309a5775fb771cceb82,3,42),(0xeb4971d169e8d65d38a,13,54),(0xd00f90518cd7e766c2,13,58),(0x2f27b538c1c1c8c07c0,15,51),(0x2dc9f0ceb3b3c5135e0,15,53),(0x7c6b1a1b589f9161264,15,61),(0x457f0d03f703dc6deb4,16,60),(0x6edc01b051633770808,17,54),(0x193c3ca7530a934fe,18,54),(0x14f7267496572fad200,20,36),(0x342192a4262b508472c,23,25),(0x484268e70f93c189d5c,23,35),(0x3680cb849f18b12fe9c,24,24),(0x4c3fc1aca34ccace5d8,24,25),(0x1b83d086c1a79f9e58a,24,51),(0x3e744097b73c1f36a0e,24,55),(0x1f0b0d2292ba3fdd5d0,25,25),(0x17f994157821e1f58ae4,25,46),(0x1f518ab918a4e66810f2,25,49),(0x115f6e77dd12b3249baa,25,53),(0x22643e70d02cee241c58,25,60),(0xb92ac59d717ebb6cc8a,26,51),(0x130b8e05c6aa6e095178,26,52),(0x1f674effe0e0080fe20,29,29),(0x2c4b33d5fa3358cbc62,29,43),(0x989624cbcc040937ebc,29,54),(0x5cc1e8139d9166a0aa,29,59),(0x1164eb1d67158774e6e,30,46),(0x6e8eabdad0c3af0ddfa,30,58),(0xe7ef851d7fe1ca046fe,30,60),(0x5ee362bc8c7a7235d80,31,33),(0x5b34cfb62ed90ef8b3e,31,43),(0x7747a9fb538f43f9b2a,31,47),(0xa51c5e4f2309cf4f5fe,32,51),(0xfa50226b124b41a8850,32,60),(0x9d0ded0bd8d077ad8ee,32,61),(0x105c7aeaad3266ae52dc,33,36),(0x5dda8c5101535942664,36,38),(0x13a36bd9369e6c2bfe0,36,39),(0x491fd9a44e4e3291310,36,42),(0xa6e412171b8a4461c4,38,61),(0x2c3b684ec7cfeebcfef,39,47),(0x21ea66f22a7365218ac,39,54),(0x10c83594701185b463b,39,55),(0x3abd69cbbdc66bd2e7a,39,58),(0x32d419b25e3c3656a,40,40),(0x194667e14053f601e36,40,52),(0x54e1074c40d00fc77,40,53),(0x669ff6eb10e6126a60,40,54),(0x299c63e700160690124,40,58),(0xe2803a6303270e4661,41,58),(0xd981a796aecac81a22,42,61),(0xd5134d4a6be85a33f84,43,43),(0xb30d056a64123ec5901,43,58),(0x16037045d1aa943638c,44,44),(0x11533bba57955019766,44,55),(0x3904ef0a399018162f56,44,61),(0xdcd41c5195832c5d219,46,55),(0x1b12358102ff9becbe8c,48,60),(0x14d61d6b04c997852d2e,49,49),(0x1beea0cf75e49b973040,49,56),(0x229da42949d936cb49d1,52,52),(0x1b068b34106ae766b0ff,54,54)]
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
theorem conclusion : AffineWireTree.Solves t18196 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18196

namespace W113Vega13.C00.N18197
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18197
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18197.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x5329a6fd4e1c49aaf66,0x1001010100120,[.raw 2 0x1f777df 10 0x1370201300224020306]⟩,⟨2,0x21377c7501b0f05a6ce,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x382e1fb415a4af39112,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x237f7839d23c6bf73da,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x4d81b045c4ffa04642,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13402013802]⟩,⟨2,0x24b591aaf35edb8d996,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0x9a3e9faf639f8e2670,0x1110010000211,[.raw 2 0x15f7ff5 12 0x13402013a0131012c020308]⟩,⟨2,0x47a8d3c18403c86420,0x111021000011,[.raw 2 0x357dff5 8 0x13b020135022404]⟩,⟨2,0x2a4c9e0928e55467b4,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x63ba30b8dfbf4c66a6,0x110101011021,[.raw 2 0x35ddd7d 10 0x1300224020306013702]⟩,⟨2,0x1eacb87900f621098ce,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1043cdeb2e4910a3ee8,0x111001020011,[.raw 2 0x357dff5 8 0x130020135022404]⟩,⟨2,0x223a429e9eca1365e6e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18197.length) := [(0x2b04092b8eb6d8ac4dc,3,13),(0x7fbadfed838aca2b74c,3,31),(0x8da703e1d14d657f8c,3,33),(0xfb1514dd1f1a016175a,3,45),(0xc55c331f997079d43ee,3,53),(0x15955de8833d30c90a86,3,60),(0x8888bc9ac5f2480f604,13,36),(0x23e208edcab66d65320,13,52),(0xb8191e91f66ca234580,14,36),(0x2070c4119eb228da0e,15,52),(0x482bdfdc5ee72cb4058,15,58),(0x1f910fbc62502f0c568,16,45),(0x57f30fcba920e17f04,16,58),(0x2117f108ba60f96ae7c,18,35),(0x46cdcf2cc25c4dd3942,18,51),(0x3978adf0c4accf0b36a,18,60),(0x3d5f31ead7ab4be3760,21,35),(0x55567cde556510ff218,21,36),(0x5c7b15ba753c81034a,21,51),(0x991d250c17c052b6ba4,22,35),(0xc7267e48beabe4f0902,22,51),(0x43d85bffb94893b22c,23,60),(0x1e4e147d11e6c469aea0,24,35),(0x38e8f705cc341860a8d8,24,36),(0x8946d0b0ff913e51542,24,60),(0x257043490dcd9b1166,25,40),(0xaf09584d6f3f8a5bce2,25,43),(0x2027c3f73ae6353c7f4,26,36),(0xaad21dcc3ed26d923c,26,60),(0x9728b99f42be559d05c,27,36),(0x18d5f23f1a8fb049fa,29,52),(0x3e27fe4006cb2711ed4,29,54),(0x34bc31cb334a9af83e4,30,58),(0x1c5120669cd0f2098f4,31,52),(0x3d1566762c0c5b4ee0,32,32),(0x374f7166a4186785f98,32,35),(0x1c377d69fef42477b3a,32,44),(0xc0939c4bd3a8d1e11ba,32,45),(0x7e9207b19960e6f8a02,32,47),(0x4ee468077877ae9f06,32,51),(0x146b61e3430ab4551920,33,36),(0x5078dfc248cf61f2316,33,52),(0x73ab7df5cd491aebc1c,33,60),(0xe24c316c97567ceb46,34,40),(0x1769ec11b91b0e058b18,34,44),(0x18473a394fa32102ff30,35,35),(0x16f1da40778808c2e860,35,51),(0x143322e1cf944c004dde,35,55),(0x1143579cb2351171afc,36,38),(0x178f14c526665ee5ddf8,36,50),(0x31db16782914c4fe996,36,58),(0x5059d4c2593589a401,39,54),(0x343c4543366b7e648c,39,55),(0x3a332cc55ba3a95dbd,39,59),(0x1d6c4b21b1bd11563,40,40),(0x5d623c28c1b311ce6d,40,43),(0x5062719672e6641762,40,54),(0x1244ac9edbde336ccd8,40,58),(0x65436a11953290f74a,40,60),(0x20b7c296f0c0e0b348,41,58),(0x170251d72815317b5bf,43,43),(0x3c628a624076705c799,43,46),(0x7a95471109e3c160a65,43,58),(0x71616ba3da13071b7c,44,55),(0x47afe180374e59bc6b4,45,47),(0x109aa064cb0ab87eb443,45,52),(0x101d7bc47d55d0dfa63b,46,55),(0xf990d15fbdec7951d6c,49,51),(0x304116a96151ed5ff06,49,60),(0xffdcee0129b4e86458f,50,59),(0x1bcb96682b61d2a65a82,50,60),(0x101365c62435fc421661,52,52),(0x65b00069822ed365721,54,54),(0x6987292c2ab86631cc9,54,60),(0x9f0d474f11cbd261bd2,55,55),(0x119b334eaf69481a2a4,55,59),(0x580957d964f0a7af854,58,58),(0x7a298a13dc994710ef6,58,59),(0x5b8b73d1a49484bed27,58,60)]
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
theorem conclusion : AffineWireTree.Solves t18197 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18197

namespace W113Vega13.C00.N18200
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18200
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18200.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x3554b3bb20f079772b62e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x21cdb648a0d7a3934d286,0x1001010100120,[.raw 2 0x1f777df 10 0x1370201300224020306]⟩,⟨2,0x134305994deebc725cfd4,0x110101000211,[.raw 2 0x35ddff5 6 0x13902013502]⟩,⟨2,0x101f8073d5c727e96cbca,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404013502]⟩,⟨2,0x1556daae8d5fa5bc1702c,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x2370d4b3ce9d5148d332,0x1001010121100,[.raw 2 0x1f7775f 8 0x135020130022404]⟩,⟨2,0xa2abbbefbd856477cd0a,0x110101000120,[.raw 2 0x35ddfdf 16 0x13b02013c0135012b0224022202030c]⟩,⟨2,0x4d691e2927bade46bdc4,0x110101001120,[.raw 2 0x35ddf5f 16 0x13b020304013c0135012b022402220a]⟩,⟨2,0xadefb3b93b3b988ecaf0,0x1001010110021,[.raw 2 0x1f775fd 16 0x13c0135012b022402220a013b020304]⟩,⟨2,0x2af66036142d6ae48fa0,0x1001010111021,[.raw 2 0x1f7757d 16 0x13c0135012b0224022202030c013b02]⟩,⟨2,0x2f912bb02bc4c88f5ebc,0x1001010111201,[.raw 2 0x1f7757d 8 0x135020004013b02]⟩,⟨2,0x13154ddb70ef81f30664a,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xa8a6b8ce7fa7a3476944,0x201001010011,[.raw 2 0x3f7ddf5 8 0x13c020133020a04]⟩,⟨2,0x3196721b208f8f06af88,0x101001020011,[.raw 2 0x377dff5 10 0x13c0201350224020a06]⟩,⟨2,0x1b1301c21e66747f9f69a,0x101001010021,[.raw 2 0x377ddfd 10 0x13c02012f0224020a06]⟩,⟨2,0x81365e35b8eba20a8b46,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013802]⟩,⟨2,0x872f2bb8840af87e7bfc,0x102101111000,[.raw 2 0x37dd57f 6 0x13802013202]⟩,⟨2,0x3dfec96dbc4430ad878,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13402013802]⟩,⟨2,0x5dc9aef9f677ecc9d170,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0xcd107080705818710c28,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0x2faea31c31e99d7dcad4,0x1000110121100,[.raw 2 0x1fd775f 8 0x135022404013002]⟩,⟨2,0xa7c2925f86939c565474,0x100100111120,[.raw 2 0x37df55f 16 0x13c013b01350224022202030c012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18200.length) := [(0x3504f2a9d1b6dce83ce3c,0,16),(0x1a84005246ae0100e2810,3,14),(0x89cf95e37bda5c83663b0,3,31),(0xb5b5a2b431fb637d31e68,3,33),(0x14ec6e953439a403b954,3,38),(0xd6f3aa6593574effec7c,4,40),(0x2eee227bdb3768d76bd4c,7,22),(0x155e4b4280f6021c2204c,7,40),(0xc1228040b1eb89be28c3c,7,50),(0x2c9f4b5b1bd9fdbdda4,13,40),(0x6e61f9b993e58d824f29c,13,60),(0x1140e292aeeb7b448840d4,14,36),(0x2ac6f4fbe8c34757d02a0,15,52),(0x1693fc77827f7c05f124c,16,50),(0xdaf22c9343deaa96b4b4,17,35),(0x4c041b6642ea5f20c7168,17,36),(0x80c379e911a225511ebe6,17,60),(0x48e5e4a918becb25fecc,18,25),(0x2a7c3a7f0c93067adcfc,18,47),(0x1d4f06ae1d0579ff11730,18,58),(0x163f9a45f4b8fb91ad8c0,20,46),(0x2774ce937c191757b3810,20,51),(0x9306eb1427fa61468c81c,22,35),(0x7ba2f024d68b334c1a80,22,45),(0x4b3defcdfda1bd6184a9e,22,51),(0x4916783c4693342790f08,22,53),(0x32c62119edce726857db2,22,60),(0x8091e4a9814b7ce6a68f8,23,34),(0x192d0a387e815ffb144a,24,40),(0xefd162ac82598b27e57e,24,43),(0x17dfab38933b14309df9c,24,58),(0x4b26d31c2eedcf5b6042,25,46),(0x6a713de40342134935bf2,25,50),(0x4774e6c1689806364c42c,26,60),(0x9ad954267d5468c5c942,27,43),(0xa12e3ea08586c746c4914,28,36),(0x1f74f4bc683cbe26e98e4,29,45),(0x17538a22158ed5527fe4,31,40),(0x511259af1c30d13f3108c,31,52),(0x4146c67507f5589764752,31,59),(0x1ee9c10244e13753dfea4,32,32),(0x6c95a9453eff3a9a37380,32,34),(0x76250bd6b44f4bb8516b4,32,46),(0x23050f8b8506750167c2c,32,51),(0x2e9d15324b8f95c46d90,34,44),(0xac1b91042bd4ee5662064,34,45),(0xe5b6b72923a61ead6b504,34,53),(0xe98ebb7cb5045adef764,36,38),(0xb7ce4bfcbc95584c79c,36,42),(0x508f0a94ac3d525e83ba8,36,50),(0x4e90a4f51f8d039faf9b,39,43),(0x306b596af811420172e,39,46),(0x317e0e4672ddd1c37b4,39,60),(0x4bc10a288cf9e2d227,40,40),(0x28ede84f5023c1fbe577,40,43),(0x55dedd2301b8fb6d2fdc,40,50),(0x2122e673d4a44dd4e3ba,40,53),(0x89d43de6e5d9a602eee9,40,60),(0x3426b70267ccaaa3d4fd,41,43),(0x2147a37e4ac565b4f79e,41,46),(0xe10f40fcadd4cc467d3f2,43,43),(0x28de6523345e4ec840072,43,46),(0x6bb56b0c971d5fc34e442,46,55),(0xc65601fef756b3091ba71,47,51),(0xf0670ac44ac66216949cf,49,51),(0x27a8ffd67f688decabc8f,49,55),(0x27e14d64e9660199119c7,51,53),(0xe5519b0a106c92ad30a77,52,52),(0x2e99ef9f38e965c4dd79a,55,55),(0x33e9ee5db96102e47219e,59,59)]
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
theorem conclusion : AffineWireTree.Solves t18200 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18200

namespace W113Vega13.C00.N18202
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18202
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18202.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x154063ac800f9d456e32,0x1001010100120,[.raw 2 0x1f777df 10 0x1370201300224020306]⟩,⟨2,0x78ebc93fb73c9ad7ed2,0x1001010111200,[.raw 2 0x1f7757f 6 0x13502013902]⟩,⟨2,0xc18f9672b2017c2616c,0x1000110121100,[.raw 2 0x1fd775f 8 0x135022404013002]⟩,⟨2,0x71ee618712f2a728f64,0x110101000210,[.raw 2 0x35ddff7 8 0x13b020135020004]⟩,⟨2,0xc2803a5eed3d328bee6,0x2100100111100,[.raw 2 0x37df55f 8 0x13d020404012b02]⟩,⟨2,0x3abc9e5db5c79ad2f04,0x1001010111201,[.raw 2 0x1f7757d 8 0x135020004013b02]⟩,⟨2,0x2c26e1fb456675c665a,0x2000110111100,[.raw 2 0x3fd755f 12 0x135022404013d0130012b06]⟩,⟨2,0xbc0da2683067f245b28,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404013502]⟩,⟨2,0x816ecb1d50380e76826,0x2101001010011,[.raw 2 0x377ddf5 6 0x13602013c02]⟩,⟨2,0x1cb8bbbb06471e8de98,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x838df70f56108d270e,0x110101011021,[.raw 2 0x35ddd7d 10 0x1300224020306013702]⟩,⟨2,0x692e6057c76a491f6ba,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x292bab71b7af9c3fc8,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0xf0e58ce0322523abe0,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1bcbda700ff114583bc,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0x1dd1c23235893e41be6,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18202.length) := [(0x2377a8eaa1846152700,0,40),(0x1d9a518fd184b8d353ea,0,51),(0x6bd2e6b58ebd8a186cc4,3,13),(0xe7cda6398753b3c5cf0,3,15),(0x48464e007a7117c9574,3,25),(0x29abde9c6b8e75e2240c,3,26),(0x51160864e36fac3f7f2c,3,33),(0x3340c157a08f81cb12c,3,38),(0x1f789d8acf897278b0a,4,40),(0x73426f15b4ab9ba1b90,13,54),(0x438cbe0a7052f39c247c,14,35),(0x43bf1bc4b782917a46f4,14,36),(0x50c8ae402995aeb90bc,15,46),(0xe20d00c0d4a4bd3179e,15,61),(0xac34fd8a607bc251fd8,17,35),(0x345509752314a2b84f34,21,35),(0x9c4e882c989e0f11310,22,35),(0x415f8836c99a20ef3d8,23,60),(0x11453fb33a4fdd72914,24,40),(0x17b16b818a7d640cc296,24,46),(0x3d722887e6dfe45d9c,24,53),(0x3f2ab69bbbd8ae46e7a,24,60),(0x1cbef0e7cae52e50d0f6,24,61),(0x1b0fcfeea629d82159d0,25,43),(0x14eb92bb07b46ba92b4c,25,46),(0x29e56a7f143501ce54b2,25,53),(0xcd1e35c1e59b324b636,25,61),(0xa31fa188e4756270a4,26,53),(0x1558734c4d95e3a23912,26,61),(0x2a4ac09277716c6eec0,27,35),(0x171ca508e21a9faf2be8,28,35),(0x25e081ce366b0d52a828,28,36),(0x2ea9fe6c2827bba8c7dc,29,35),(0x2b39ba7dac7f0dcb2ee,29,40),(0x1d74411672f32e1aa874,30,43),(0x1555c0beb7d8b8e368ee,30,61),(0x1a826f034b928183dec,31,31),(0x176e7566b691906ee47c,31,45),(0xe38dff8d94f61786910,31,61),(0x8d302cff0146888f94e0,32,36),(0x3c9376881fb1aabe97a,32,46),(0x1bc97ea1324115d15db6,32,55),(0xf595394b780732d36,33,40),(0x96c761280cb3dc4122e,33,51),(0x831b31e802768ce570,34,40),(0x189aec4cf20b0c44a66,35,46),(0x78fed7f90a688b57d7c,35,50),(0x1befa9b519e2e2c36c4,36,38),(0x897e53588b77bc63c3ba,36,50),(0x13bab414fe57b5e2f43,38,61),(0xb82435a0713a2486ce,40,46),(0x1281f896b42f1d1c434,40,52),(0x85aae108b9f5663fd01,40,53),(0x2fd5db20443641b1d796,43,43),(0x1296ea32fca0a9c6da92,43,59),(0x3347e4a11f7745edb449,43,60),(0xe27920ae6f2cba4531d,44,56),(0x10a9c14edf904f4f1d41,44,61),(0x15cb0e89abaa98dae528,45,47),(0x1afb4e5851580091e4b9,45,51),(0xc2a26055d4ee88977a4,45,61),(0x19790600e75b56102fc5,46,51),(0x1849c5c72d60473f246f,46,53),(0x3186dc8fcb01e2eecb49,46,55),(0x39555464344e686ff7ed,46,60),(0x70d1bb819f3a1573ab9,48,48),(0x39a4ac9159f1ea6a2c2b,51,53),(0x1639b40ec78ff0ecf009,51,61),(0x20af09863543dabc253e,52,52),(0xeb3d21137d975538e06,52,54),(0x315f36b8dea106a8adc1,53,60),(0x376b7ea970153f65a321,54,54),(0x23dec08f541504d8757e,56,56),(0x2b79668da9a5161541ba,56,59),(0x122ddfc1e7d484ec6432,59,59),(0x99fb5e65a18c30be331,60,60)]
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
theorem conclusion : AffineWireTree.Solves t18202 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18202

namespace W113Vega13.C00.N18204
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18204
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18204.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x66fe50318c9385f5e6b0,0x1001010100120,[.raw 2 0x1f777df 10 0x1370201300224020306]⟩,⟨2,0x1b82be0c7670348ed70e,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x222fc497384c25a273a0,0x110101000211,[.raw 2 0x35ddff5 6 0x13902013502]⟩,⟨2,0x3ce79536f64abf5ba3ca,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404013502]⟩,⟨2,0x14d236100a25f8f6ba4a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x130816ad48a2a6c840de,0x110101000210,[.raw 2 0x35ddff7 8 0x13b020135020004]⟩,⟨2,0x12b7b6ebd6c456ababfe,0x1001010111200,[.raw 2 0x1f7757f 6 0x13502013902]⟩,⟨2,0x132ce56150522d80ab92,0x1001010111201,[.raw 2 0x1f7757d 8 0x135020004013b02]⟩,⟨2,0x2ef8470bccec84703c0,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩,⟨2,0x4c5d0d60a2004317944,0x110101011021,[.raw 2 0x35ddd7d 10 0x1300224020306013702]⟩,⟨2,0x28be8f85910b9453b932,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x205a3eba4047c54dc03e,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0xb8dcfc018e1d4737544,0x1000110121100,[.raw 2 0x1fd775f 8 0x135022404013002]⟩,⟨2,0x9c8c184755741e6f1de,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13402013802]⟩,⟨2,0x14b46eda4ae6711ce6d6,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013802]⟩,⟨2,0x4801adec5ab8d745d9c,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x185df68eaf258e83c1f8,0x2101001010011,[.raw 2 0x377ddf5 6 0x13602013c02]⟩,⟨2,0xa6b1a4b1e51b0eea6f0,0x2010110101100,[.raw 2 0x3dd775f 6 0x13c02013602]⟩,⟨2,0x37d7018a6ca1b40a9d76,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1d0daabdf4f9193b04,0x110010200110,[.raw 2 0x35f7fd7 10 0x13e0222040131020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18204.length) := [(0x16187af268f46e7b0e62c,3,13),(0xa46711efd7019c2f378,3,18),(0x24f96b686485f8588f570,3,33),(0x8bef4d23b8739f97aec,3,40),(0x62fe4121362ec0aa6b42,13,52),(0x21e21ecf1bc8e1f926334,14,34),(0x2534a63b190e8d8724b4,14,36),(0x27d165665e6d6d0ac82,14,58),(0x6620c104c7bd79cfbf3e,14,62),(0x586cb1b8a9175dca416,16,46),(0x2c63d376ac2e53aca44c,17,34),(0xe68c1c67153248a16b8,17,35),(0x633c893b91a09cef8020,17,58),(0x9674189ebe1e58d09084,17,62),(0x10e2382c591b1cc52dd4,18,34),(0xd9d5b38e86b1b2411e5a,18,58),(0x18a1d0d2c576eaa08e60,20,46),(0x328550c5f53ffcade850,21,36),(0x61ca68b3f54a252ab860,21,62),(0x61132b41638d100605f4,22,34),(0x6713c7daab86d4cb6910,22,51),(0x3e1dc961fa62601afa56,22,58),(0x5197967e81404bc1894,23,43),(0x106e8d2aa1cd59400796,23,62),(0x37bd84bd6230376dbc4,24,24),(0x5633d3588b6768c2cf48,24,35),(0x4fde1592a9ceb0b8362,24,40),(0xa4d4b73799f4e147cba,24,60),(0x6c119fb7cf8283a2427a,25,50),(0x130f8647fee789025bd8,26,35),(0xecfb887a5753eb1f830,29,29),(0x944ab01878a8c7b04a4,29,40),(0x72765ec60e275919f5e,29,43),(0x257f2c33f35d30609c0,29,54),(0x1877aa9c52177f1abb2,31,40),(0x1e48ee841b996fc2a35a,31,43),(0x592b1a02d375648dc52c,31,52),(0x2c568b1dddf5e556ed90,31,62),(0x193235054cc7409def340,32,34),(0x32be204bb0a321d44780,32,35),(0x18e677c5abb3bc9ba84c8,32,36),(0xadcfeddeb4ff55044288,33,52),(0x8d9cfea6702f1d6e3836,33,62),(0x111d0bddbb72ffcf63e42,34,46),(0x193ab83c0e2fa93bd1852,34,50),(0x2394f614f3e3c50ae8d54,34,53),(0x256d81713054bd866ed0e,35,46),(0x1c5a7bd51bde5cac7cfe,36,38),(0x29c069a8c918a688cfc3a,36,50),(0x1ab17bde91fb741e62,40,40),(0xa6234c0b44aa22315f6,40,46),(0x103465f92d7dda1ad689,40,50),(0x22edb9f37ea258fc8be,40,52),(0x5c447aaad3c7b955f30,40,54),(0xaefd239e904010a8602,40,61),(0xba2e5406786d04ff9a6,41,43),(0xddbcf923594133b21f,41,50),(0x103f234e4eb93931dbb9f,43,43),(0x7c415fcfcf761865ce03,43,59),(0xcff4c5c0db27b4ca15d6,46,55),(0x13263ec7d6da047b36df1,46,58),(0x11829a62d0cf652231f2,46,60),(0x23bbfdb4d62a93bbf956,49,55),(0x106fe7951bf5857cef771,51,53),(0xea515dc74f4f96586e9d,51,60),(0xc558844e78deac8de452,52,52),(0x40372dc8beacff7a98aa,52,61),(0x676a763cfa21b25ed72b,53,53),(0x1204e384bf64860808413,54,54),(0x9eec3ece1d88bfbfdcb,55,60),(0x7722735de4427d9ed054,57,62),(0xd9056f96e493db25a808,59,59)]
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
theorem conclusion : AffineWireTree.Solves t18204 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18204

namespace W113Vega13.C00.N18205
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18205
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18205.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xdc46576,0x1001010100120,[.raw 2 0x1f777df 10 0x1370201300224020306]⟩,⟨2,0x3296e26,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x4861aa0,0x110101000210,[.raw 2 0x35ddff7 8 0x13b020135020004]⟩,⟨2,0x173402,0x110201000110,[.raw 2 0x35fdfd7 10 0x13b02013e013d013306]⟩,⟨2,0x1a25fb1,0x1001010111201,[.raw 2 0x1f7757d 8 0x135020004013b02]⟩,⟨2,0xb2393e2,0x1000110121100,[.raw 2 0x1fd775f 8 0x135022404013002]⟩,⟨2,0x4d86da7,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x5e6271e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x49b6887,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0x4978db5,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x135cad1,0x2101001010011,[.raw 2 0x377ddf5 6 0x13602013c02]⟩,⟨2,0x4225e5c,0x110211000110,[.raw 2 0x35f5fd7 10 0x13d013b013306013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18205.length) := [(0xf8329,0,0),(0x1efba8,0,1),(0x1efa0d,0,2),(0x1f0138,0,3),(0x1f03d2,0,4),(0x1f04ac,0,5),(0x1efd8f,0,6),(0x1f01c7,0,7),(0x1f02e3,0,8),(0x1f042a,0,9),(0x1f0187,0,10),(0x1f02e2,0,11),(0x1f023a,0,12),(0xf7fe6,1,1),(0x1f007d,1,2),(0x1f0130,1,3),(0x1f002e,1,4),(0x1f0536,1,5),(0x1f047b,1,6),(0x1f02cb,1,7),(0x1f02ef,1,8),(0x1f0460,1,9),(0x1efda9,1,10),(0x1efa82,1,11),(0x1f0056,1,12),(0xf7db8,2,2),(0x1f013c,2,3),(0x1efd4f,2,4),(0x1f07a7,2,5),(0x1f09dc,2,6),(0x1f01ba,2,7),(0x1eff04,2,8),(0x1f0771,2,9),(0x1f04b2,2,10),(0x1efc37,2,11),(0x1efb81,2,12),(0xb31935b,3,3),(0x1f013b,3,4),(0x1f0132,3,5),(0x1f0148,3,6),(0x1f0138,3,7),(0x1f0149,3,8),(0x1f0138,3,9),(0x1f0142,3,10),(0x1f0143,3,11),(0x1f0133,3,12),(0x51b91db,3,32),(0x20cf8905,3,33),(0x8d7a578,3,34),(0xc0b187,3,40),(0x13036280,3,44),(0x34aef5c7,3,48),(0x6dc1c302,3,51),(0x2706bd2c,3,52),(0xa7b91f25,3,53),(0x4ef272c,3,58),(0xf7e3d,4,4),(0x1f03c0,4,5),(0x1effd5,4,6),(0x1f034d,4,7),(0x1f01d8,4,8),(0x1f019b,4,9),(0x1f07e3,4,10),(0x1f0382,4,11),(0x1efd32,4,12),(0xf7b58,5,5),(0x1eff89,5,6),(0x1effb9,5,7),(0x1f0200,5,8),(0x1ef857,5,9),(0x1f0391,5,10),(0x1f0854,5,11),(0x1f0424,5,12),(0xf7f7d,6,6),(0x1f0150,6,7),(0x1f0312,6,8),(0x1eff0f,6,9),(0x1efac0,6,10),(0x1efe5b,6,11),(0x1f0299,6,12),(0xf7fe0,7,7),(0x1efd54,7,8),(0x1f033b,7,9),(0x1efee6,7,10),(0x1f019f,7,11),(0x1f04cb,7,12),(0x46943a19,7,50),(0xf7e5f,8,8),(0x1f02c4,8,9),(0x1f03ba,8,10),(0x1f0559,8,11),(0x1eff07,8,12),(0xf7cfc,9,9),(0x1f018d,9,10),(0x1f0316,9,11),(0x1f0604,9,12),(0x5c4b798a,9,35),(0xf7c6e,10,10),(0x1eff97,10,11),(0x1f03cb,10,12),(0xf7f0f,11,11),(0x1eff90,11,12),(0xf80b5,12,12),(0x3f30daec,14,34),(0xe8e2a0,14,35),(0x1bd787f1,14,36),(0xe1822e3,14,58),(0x10c35f1,16,46),(0x2fbd966,17,35),(0x5a7355cc,32,36),(0x1ea9ed6,32,58),(0x8bf0ada,33,51),(0xf6472e7,34,43),(0x19ff676b,34,45),(0x2f0b2839,34,53),(0xecb7f,35,38),(0x543aaf4,35,46),(0xaec989b,35,49),(0x39dd2567,35,50),(0x63df90db,35,51),(0xc9af2bb3,35,53),(0x3f9f286c,35,59),(0x88fe92,36,40),(0x2618c3cc,36,45),(0xdc88b92,36,50),(0x9802666,36,51),(0xc27ae5dc,36,53),(0x1e352b,40,54),(0xf5d66b1,43,52),(0xc3ad000,43,55),(0x16be90e4,43,61),(0x1879bf8e,45,47),(0x1e91522c,45,52),(0x14daf132,45,55),(0x14307da7,46,51),(0xae7790a,46,52),(0x9df23a9,46,55),(0x219cf3e4,46,58),(0x346572d5,46,60),(0x6141e73,47,53),(0x18c2ec7,48,54),(0xa08ad77,49,51),(0x3d66aaa,50,51),(0x2e2a5fc3,50,58),(0x42f91c2b,51,53),(0x477e2d45,51,59),(0x281b26c0,51,60),(0x87f37fa,51,61),(0x1808f4e7,51,62),(0x2cb6fb9,52,53),(0x1a632ba,52,61),(0x14d050e,53,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1a913,![19,-6,30,0,40,-11,-23,-19,5,-36,-10,-5,12]),(0x4e6edf8,![0,2,-1,0,0,-3,3,-3,1,-1,1,4,-2]),(0x13ac14,![9,13,20,0,-19,-40,-12,36,8,-6,26,-10,-4]),(0x33cc3,![2,3,-3,0,21,-40,12,17,0,2,-19,2,35]),(0xf2c5a,![7,-9,24,0,-11,7,-36,40,-12,-10,9,-17,17]),(0x77b79,![40,-26,-21,0,32,15,-35,-23,6,-5,7,29,-3]),(0x7842f,![22,0,-37,0,-7,-18,13,25,-6,22,-19,11,40]),(0x12b9de,![11,13,10,0,-4,-40,1,1,15,-30,22,18,7]),(0x30a5a,![17,10,15,0,33,-14,-19,-40,-15,-3,-25,36,16]),(0x7c92510,![0,1,-1,0,-1,-1,1,2,-2,1,-1,-1,4]),(0x40aa5,![9,-8,-40,0,12,8,7,-11,-19,33,19,8,-1]),(0x53be7,![15,35,16,0,-29,-9,-1,7,-40,-5,31,18,-16]),(0x4fd67,![7,4,-19,0,1,-40,37,-10,28,-22,16,17,-1]),(0x84f2f,![26,-10,-29,0,19,-25,-16,19,-12,27,6,0,40]),(0x89b85,![15,-3,-7,0,27,-14,0,-40,24,-14,-16,30,0]),(0x11961d,![4,27,1,0,-17,-40,34,2,-21,-20,40,29,1]),(0x27dda,![4,11,40,0,-9,-23,-38,16,12,-15,-10,6,12])]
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
theorem conclusion : AffineWireTree.Solves t18205 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18205

namespace W113Vega13.C00.N18206
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18206
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18206.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4b69b,0x1001010100120,[.raw 2 0x1f777df 10 0x1370201300224020306]⟩,⟨2,56191,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,50413,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,45861,0x1001010111002,[.raw 2 0x1f7757f 6 0x13b02013902]⟩,⟨2,0x2f7ba,0x1000110121100,[.raw 2 0x1fd775f 8 0x135022404013002]⟩,⟨2,77531,0x110101000112,[.raw 2 0x35ddfd7 6 0x13902013b02]⟩,⟨2,1169,0x111001020011,[.raw 2 0x357dff5 8 0x130020135022404]⟩,⟨2,0x2a21a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,10120,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,51742,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,26575,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,4447,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13402013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18206.length) := [(2420,0,0),(3982,0,1),(4053,0,2),(3346,0,3),(5582,0,4),(4814,0,5),(3835,0,6),(2636,0,7),(5342,0,8),(3672,0,9),(2835,0,10),(2962,0,11),(3259,0,12),(2543,1,1),(3313,1,2),(4280,1,3),(4528,1,4),(3504,1,5),(4819,1,6),(3622,1,7),(2332,1,8),(5512,1,9),(3923,1,10),(5218,1,11),(5871,1,12),(0x286b6,1,51),(2275,2,2),(3081,2,3),(3833,2,4),(6275,2,5),(3282,2,6),(4433,2,7),(2865,2,8),(4441,2,9),(4022,2,10),(4763,2,11),(3808,2,12),(2107,3,3),(3540,3,4),(3819,3,5),(5361,3,6),(63032,3,7),(3714,3,8),(5449,3,9),(4803,3,10),(5478,3,11),(4319,3,12),(0x46dd2,3,13),(81862,3,44),(0x87f4d,3,45),(0x5c58e,3,51),(0x1cc539,3,53),(79729,3,55),(0x41a90,3,59),(2551,4,4),(3431,4,5),(3271,4,6),(3746,4,7),(4358,4,8),(4239,4,9),(3313,4,10),(3766,4,11),(4673,4,12),(2593,5,5),(2615,5,6),(5178,5,7),(5165,5,8),(1877,5,9),(4419,5,10),(2532,5,11),(2509,5,12),(2320,6,6),(5595,6,7),(2953,6,8),(5473,6,9),(4874,6,10),(4883,6,11),(6252,6,12),(1693,7,7),(5390,7,8),(3522,7,9),(4673,7,10),(4070,7,11),(2115,7,12),(0x165c88,7,43),(0x2414f,7,49),(0x19871c,7,50),(2200,8,8),(4696,8,9),(4204,8,10),(4272,8,11),(4178,8,12),(1784,9,9),(4656,9,10),(4174,9,11),(4540,9,12),(0x32919,9,55),(93662,9,58),(2322,10,10),(4549,10,11),(4108,10,12),(2305,11,11),(4989,11,12),(0x1e292,11,43),(2099,12,12),(0x613a2,14,34),(0x424e5,14,35),(0xed72b,14,36),(0x48f86,14,58),(99865,15,46),(0x6d981,17,36),(40483,17,58),(0x2b793,18,55),(0x2988a,30,51),(0xfcb07,32,36),(65009,32,46),(0x3c8bb,32,51),(2193,32,54),(0x4cbe3,34,53),(66900,34,56),(0x62e08,34,59),(0x8103c,35,43),(0x10bc0f,35,49),(0xfb752,35,50),(0x11203e,35,51),(0x40b944,35,53),(0x1a0822,36,50),(0x1325fc,36,51),(0x31995a,36,53),(8847,39,59),(4662,40,47),(4722,40,55),(0x294d4,43,51),(0x54107,43,55),(0x197be,43,56),(0xa061c,43,59),(0x1786ed,45,50),(0x19e0a,45,51),(0x7fa69,46,51),(0x22a30,46,52),(0x3046e,46,55),(0xd6432,46,58),(0x3e97e,47,51),(0x46e21,47,59),(27313,48,49),(0x61fd1,49,55),(0x22a6e,49,56),(0x6dd3f,49,59),(6168,50,52),(0x18e636,50,55),(0x7c9d2,50,58),(0x55936,50,59),(0xf8dcd,51,53),(0x20e89,53,58),(48214,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(14755,![1,0,-3,-2,3,-2,-1,-3,-1,3,0,4,3]),(936,![4,-2,-1,0,0,-1,-1,3,-2,-3,2,0,3]),(21,![39,2,-4,-34,40,24,-27,-30,-16,-1,-40,-25,5]),(243,![16,17,18,2,29,-40,-11,-30,24,-22,-13,8,8]),(16169,![1,0,-2,-3,3,3,-2,-4,-2,4,-3,1,0]),(651,![7,22,-40,13,0,-37,30,4,-19,31,5,8,36]),(888,![11,7,25,25,9,-29,-5,3,1,-40,19,-10,6]),(288,![13,-30,13,-15,-23,40,-24,35,26,-23,6,-38,-38]),(617,![27,-24,-37,7,30,-18,-4,-7,40,2,-7,-1,-3]),(1124,![14,-9,-7,12,-2,-1,-29,34,-19,15,-8,-9,40]),(797,![14,-17,-40,-22,12,27,1,-2,-40,35,-3,25,15]),(0x2991f,![2,0,-2,2,2,-4,1,-1,1,-1,1,2,2]),(45,![20,2,-17,17,19,-40,9,-9,6,-7,8,24,15]),(630,![18,4,0,-5,-30,-13,-13,40,-9,2,22,3,5])]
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
theorem conclusion : AffineWireTree.Solves t18206 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18206

namespace W113Vega13.C00.N18210
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18210.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4eddbfb2596fe9ffb8,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x65934d214d443aee6,0x1001010201110,[.raw 2 0x1f77f57 12 0x12f020137012c012b022208]⟩,⟨2,0xb7650f4c6e9a775fe8,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013702]⟩,⟨2,0x71a67b848449da0aa8,0x1001010100112,[.raw 2 0x1f777d7 26 0xa3a5a382d3505332d2f5f2e022a0a221013121201be15013702]⟩,⟨2,0x1c98ea312bb73197146,0x1000110121100,[.raw 2 0x1fd775f 8 0x135022404013002]⟩,⟨2,0x9114f1ba2e89d85e82,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩,⟨2,0x11109a79c3dc6eef800,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b020137012f012c06]⟩,⟨2,0x28670480e58e5d3e82e,0x2001001010011,[.raw 2 0x3f7ddf5 22 0x13a026438193764330127042632221e1c1e1001c811]⟩,⟨2,0x1f4400cd27ede0283b2,0x110101012001,[.raw 2 0x35dddfd 6 0x13702012f02]⟩,⟨2,0x24fd2807fe1bf7a98e,0x1001012100110,[.raw 2 0x1f777d7 10 0x12f012c012b06013702]⟩,⟨2,0x1315c7a9779d0cc1d12,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x7c5985abec8800763a,0x1011010000211,[.raw 2 0x1d77ff5 10 0x132020137012f012c06]⟩,⟨2,0x4c7cf0bcfb4cab2ae8,0x100102111100,[.raw 2 0x37df55f 10 0x137012f012c06012b02]⟩,⟨2,0x50eabc74c72e80a568,0x2010010000111,[.raw 2 0x3df7fd5 8 0x138020131020b04]⟩,⟨2,0x14dd24882d53ca1ede,0x1010010000211,[.raw 2 0x1df7ff5 12 0x138020137012f012c020908]⟩,⟨2,0xf7b11031901e10f42a,0x1010010000112,[.raw 2 0x1df7fd7 12 0x1380201370131012e020b08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18210.length) := [(0x2533f34a7bfd22c67a0,1,14),(0x1e73c594a4d0b2b586,1,39),(0xc56f07e53241e90e2c,7,38),(0xd9da403d977476acee,7,39),(0x7079c0dc53b35c58c6,7,40),(0x141b5d1bbf76cb6e6a,11,40),(0x5fbd1de2396810c8306,13,51),(0x4db9de5b40ca5d7bc6,13,55),(0x46ef118d408901eb236,13,58),(0xbf80e094ad50cb0e4,14,25),(0x230ddaa7945f2134edc,14,34),(0x26971192f5e5c8b826c,14,35),(0x3d544e4db8386ead73c,14,57),(0x65ace5e9fa156dfacb2,15,46),(0x445be38cc9b90ff8af0,15,51),(0x2825e5f0175455a75aa,15,55),(0x7e655faaed98a1b6c,16,39),(0x245045150b6cdfedd7a,16,51),(0x16f66eed0bf38ef2a52,18,48),(0x331b8cfbc45bbd4b78,20,46),(0x148a9e907a472d3aa9a,20,51),(0x65bf3700fe550ff612,21,56),(0x59cdb4480b58275e890,22,35),(0xfc7fc51faf58fad1c4,22,45),(0x32c9d7848fc1a9e8fa,22,51),(0xdccedf2c700989041e,22,52),(0xcac54425e7ec4a9330,24,25),(0x38936eb6186a783390,24,35),(0xb49d6dba8bc70c6890,24,47),(0x89489bcba085bb8046,24,58),(0x672034d09818b3cacc4,25,46),(0xafda60d6ea3596f96a0,25,55),(0x60c44160883362cb6b2,25,58),(0x752a556045071573be8,26,51),(0x4f5303dab73e89a06e,26,55),(0x1f909a636b4dae9eea2,26,56),(0x19a45917d19f16f8c5e,26,58),(0x391ef39f97f0172582,28,51),(0x5607c50c8c0fa0e466,29,39),(0x1108296a885624ebca,30,39),(0x441400c5a443197ef4e,30,46),(0xc653501a1b00841be8,30,56),(0x54f960cb529a0692afa,30,58),(0x1f776be5fe2f584563c,31,32),(0x2dd7414ee821c0abb4e,31,55),(0xa950812b4cdb2bf3da,31,56),(0xa5791ae97961668ba6,31,58),(0x19585d1419387a79b18,32,36),(0x3aac518e1bfe97be172,32,44),(0x2185bfeb8dcedd7d9ec,32,51),(0x663734a4d0d2f52016,33,45),(0x16b074853fe6099db08,33,46),(0x481c8a3b24184e24c02,33,55),(0x7188b78ef4781561ea,34,39),(0xcabde97bc3029cde62,35,38),(0x98b8c8b2739872c5b2,35,40),(0x1add5782d277949c90e,36,38),(0x36170c67815d743c19,38,57),(0x872cbf052d948cb9de,39,47),(0x113c9e31a8a1457ab0,39,51),(0x82e616a6ae50db784f,40,48),(0x1743e7d1f0c909c10c,40,53),(0x556eb34a8a4f22036c,40,55),(0x65d8eee739c95b8138,41,46),(0x2da4414d99792ff71,41,51),(0x573bb193353aa1fc47,41,55),(0x14322b414e2d2ac4f1,41,56),(0x26833c764d36b4eab0c,44,44),(0x24c21c941075ba154cd,44,49),(0x9307c0a3d27cb721c2c,44,58),(0x9e9f848855c8dfc9d3f,45,56),(0x492db8a03a22e3c0b4c,47,47),(0xa3f2828139e8a67522,47,53),(0x16eaf454c143ed0879,52,52),(0x41fc3ef103e439fd9af,53,53),(0x44185c42aed088b724d,54,54)]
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
theorem conclusion : AffineWireTree.Solves t18210 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18210

namespace W113Vega13.C00.N18211
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18211
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18211.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x29829,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013702]⟩,⟨2,23288,0x1001010201110,[.raw 2 0x1f77f57 12 0x12f020137012c012b022208]⟩,⟨2,56306,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,14457,0x110101210001,[.raw 2 0x35dddfd 12 0x137012c012b022208012f02]⟩,⟨2,56819,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,52304,0x110101012001,[.raw 2 0x35dddfd 6 0x13702012f02]⟩,⟨2,19898,0x1001010121100,[.raw 2 0x1f7775f 8 0x135020130022404]⟩,⟨2,0x28038,0x1000110121100,[.raw 2 0x1fd775f 8 0x135022404013002]⟩,⟨2,86469,0x2101001010011,[.raw 2 0x377ddf5 10 0x13602013a0138013106]⟩,⟨2,87572,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13602013a02]⟩,⟨2,0x196ea,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b020137012f012c06]⟩,⟨2,15118,0x2010010000111,[.raw 2 0x3df7fd5 8 0x138020131020b04]⟩,⟨2,34115,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,82770,0x1010010000211,[.raw 2 0x1df7ff5 12 0x138020137012f012c020908]⟩,⟨2,32794,0x1010010000112,[.raw 2 0x1df7fd7 12 0x1380201370131012e020b08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18211.length) := [(3380,0,0),(6363,0,1),(5973,0,2),(6401,0,3),(6254,0,4),(6667,0,5),(6245,0,6),(6387,0,7),(6288,0,8),(6690,0,9),(6562,0,10),(6685,0,11),(6651,0,12),(3321,1,1),(6506,1,2),(6418,1,3),(6403,1,4),(6351,1,5),(6496,1,6),(6406,1,7),(6494,1,8),(6467,1,9),(6449,1,10),(6514,1,11),(6396,1,12),(0x84159,1,43),(3780,2,2),(6466,2,3),(7069,2,4),(6001,2,5),(6870,2,6),(6662,2,7),(6701,2,8),(5788,2,9),(6159,2,10),(5732,2,11),(5954,2,12),(3249,3,3),(6449,3,4),(6481,3,5),(6442,3,6),(6476,3,7),(6476,3,8),(6415,3,9),(6447,3,10),(6464,3,11),(6488,3,12),(0x46498,3,32),(0x10a96b,3,43),(0x378a02,3,51),(0x6833a,3,53),(0x2c0b86,3,56),(3399,4,4),(6278,4,5),(6639,4,6),(6631,4,7),(6525,4,8),(6120,4,9),(6254,4,10),(5963,4,11),(6211,4,12),(0x22d1aa,4,51),(3339,5,5),(6220,5,6),(6379,5,7),(6339,5,8),(6718,5,9),(6540,5,10),(6720,5,11),(6694,5,12),(3349,6,6),(6500,6,7),(6596,6,8),(6180,6,9),(6399,6,10),(6238,6,11),(6240,6,12),(3265,7,7),(6490,7,8),(6339,7,9),(6389,7,10),(6256,7,11),(6388,7,12),(0x17f39e,7,43),(0x9e991,7,46),(0x809c8,7,49),(0x6f527,7,51),(0x49783,7,53),(0x274851,7,55),(0x142f31,7,56),(3263,8,8),(6324,8,9),(6405,8,10),(6346,8,11),(6362,8,12),(3411,9,9),(6608,9,10),(6882,9,11),(6732,9,12),(0xe90a7,9,35),(0x13ee0b,9,57),(3285,10,10),(6673,10,11),(6589,10,12),(3524,11,11),(6770,11,12),(3353,12,12),(25188,13,46),(0x40f11,13,51),(0x104bad,14,35),(0xc601b,14,36),(0x247e7,14,57),(0x23477,15,46),(72676,15,51),(0x57e77,16,46),(0x4368c,17,35),(0xf97ab,17,36),(0x68d5a,17,57),(26773,18,35),(15538,24,45),(0x1c9b0,24,47),(21432,25,46),(72445,30,55),(0x24d92,32,44),(0x41792,32,55),(0x1c7de3,34,43),(0x2b390,34,53),(0x234137,35,46),(0x7054d,35,51),(0x21d16f,35,53),(0x4891ed,35,55),(28470,36,38),(0x30994,36,43),(0x1bebc9,36,46),(0x14b00a,36,53),(0x1de09c,36,55),(0x15f531,36,56),(1552,38,57),(1909,39,44),(4960,39,45),(17462,39,46),(52538,39,47),(10125,39,55),(1323,40,46),(0xfe52d,43,48),(0x99634,43,57),(0xc3d1b,44,58),(0x1e66b,45,49),(0x9827c,45,56),(0x20695,45,58),(0x48474,46,49),(0x760d0,46,57),(0xa6cd5,47,53),(0x4f9b3,48,51),(0x48c80,50,57),(0x2034f,51,52),(83371,51,53),(0x9a85f,51,56),(0x6e2be,53,57),(0xe62dc,54,54),(0x103a2c,55,55),(0x412ef,55,56),(0x946de,55,57),(0x988ee,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(512,![17,-1,-40,0,-22,17,-16,-8,-9,23,10,27,18]),(1237,![24,-40,-9,0,27,14,-18,14,-12,-4,-4,-31,12]),(32269,![0,0,2,0,2,1,-2,-4,-2,-2,-1,2,2])]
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
theorem conclusion : AffineWireTree.Solves t18211 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18211

namespace W113Vega13.C00.N18212
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18212
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18212.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x3d73f65ad685820c,0x1000110121100,[.raw 2 0x1fd775f 8 0x135022404013002]⟩,⟨2,0x4d22ca43a1ee6c0,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013702]⟩,⟨2,0x1f7466c0c41cb502,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404013502]⟩,⟨2,0x1ee68bd044ce0a6c,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x136020139020704]⟩,⟨2,0xee90a46c6ec990a,0x2101001010011,[.raw 2 0x377ddf5 12 0x13602013901380131020708]⟩,⟨2,0x1828a6ff652044f0,0x1001010111200,[.raw 2 0x1f7757f 23 0x135020f390f380a360a31052e0a2c052b061f041d1413]⟩,⟨2,0xa8c47ea15d36312,0x1001010201110,[.raw 2 0x1f77f57 25 0x12f020196397d387d377d2c042901280a1d281c3c1901fa13]⟩,⟨2,0xb45713bd0872782,0x110101012001,[.raw 2 0x35dddfd 6 0x13702012f02]⟩,⟨2,0x1b75dc24207db74a,0x2100100111100,[.raw 2 0x37df55f 12 0x13901360135022408012b02]⟩,⟨2,0x1012c1b47d3c02c8,0x120100111100,[.raw 2 0x37df55f 8 0x139020404012b02]⟩,⟨2,0x10dc6d64749dfe12,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013902]⟩,⟨2,0xb318f102e84ac6c,0x1021011010011,[.raw 2 0x1f75df5 23 0xa38053705310a30052b021e02190418020d0f13013902]⟩,⟨2,0x16fc22ddaf68f9a2,0x110101011002,[.raw 2 0x35ddd7f 29 0x13702323805360f35192f322e012a0a220219021806130a1202116419]⟩,⟨2,0x1b761b5f6fe8a22e,0x1001010101210,[.raw 2 0x1f77777 10 0x12f0201370132012c06]⟩,⟨2,0xf54156c82b5ff34,0x1020110101100,[.raw 2 0x1fd775f 12 0x13901380131020708013002]⟩,⟨2,0x8af5dca33462fcc,0x1001010100112,[.raw 2 0x1f777d7 29 0x323805360f35192f322e012a0a220219021806130a1202116419013702]⟩,⟨2,0x192649332cedd8ec,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020139020404]⟩,⟨2,0x529b47b8cd80d5c,0x2010110101100,[.raw 2 0x3dd775f 12 0x13901380131020708013602]⟩,⟨2,0xf1ad3cef82bd096,0x210100101100,[.raw 2 0x3ddf75f 8 0x139020136020704]⟩,⟨2,0x19d70d380c48a712,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x21a003ee6a73f850,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0x14426f5ed4353346,0x110100201100,[.raw 2 0x35dff5f 22 0x13902012a01290128012701261421141a461901af11]⟩,⟨2,0x1cc26fd6d2df6d4c,0x1010010001211,[.raw 2 0x1df7f75 12 0x1380137012f06012c020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18212.length) := [(0x3a54c523b061f38c,3,26),(0xd0cc5734ba6fb6a,3,40),(0x4b1c7155c1998cbc,13,54),(0x43eb487463d349c,13,56),(0x20aa7eeb3629c0ac,14,25),(0x32dd070a707dad16,14,47),(0x4c56e6d5b2f6a786,14,56),(0x4274c420fa458314,15,46),(0x683d923df515d7fc,15,51),(0x253cad65f0624e6c,15,57),(0x4df5c605eaea2b7c,16,46),(0x825a3e2c856aa3ca,16,54),(0x74d163077da7d298,16,56),(0x124f4e3b3526cf20,17,30),(0xcb497464d3d5e3c0,17,36),(0x552c7b1803dda7b2,17,47),(0xd6a8597a10954a8,18,48),(0x11fee02fec136dc2,18,54),(0xd9e3f426407cb46,22,47),(0x214c2a2f0434d238,22,54),(0x5233c8916df8495c,22,56),(0x202455ffaff95024,23,25),(0x2c5ac44efe7aaa98,23,32),(0x9aaca10c667746d2,23,47),(0x43e1f7548892fe4,24,24),(0x1a86413392de2dd4,24,25),(0x2a545f72710888b2,25,43),(0xcd37ec2b8028ea86,25,46),(0xd38a9ae5805c2416,25,49),(0x3b840eea156497e0,25,50),(0x36fbbda9c1a35f24,25,56),(0x10a7f26fbe590604,26,51),(0x499df185a78fe156,26,55),(0x28f03da1655eb3d6,26,56),(0x2ae95e1a84204fca,28,55),(0xbe1a2a6bd8af484,29,39),(0x1931e87f970517da,29,43),(0x658688f68266fcb8,29,49),(0x53292b9d069f268,29,54),(0x39c28421ce80f680,30,31),(0x2386aef498e7c1c,30,46),(0x337c748e14f80d2e,30,49),(0x71cee7202e6d73d0,30,56),(0xb62974c65623d130,30,57),(0x5c2e6fe2bb7961dc,31,35),(0x2193125f353ba33e,31,45),(0x5679b566d47a39d6,31,56),(0x56bd894991f1a856,32,44),(0x854c973bed11570,32,46),(0xc73d70d99376902,32,51),(0x48ef434eef4419ca,33,51),(0x694fb941ec445c8c,33,55),(0x1261d8e9c4046fa,33,57),(0x2b721d0addc6cf8,36,38),(0x14c138299f9082cc,38,47),(0x7056897b30849b0,39,46),(0x4193264d4d0d640,39,47),(0xa2b6e95a0530401,40,53),(0x1465e0cb9edafb1e,40,55),(0xe7942cb8e0a0810,40,56),(0xd993da7b50a359a,41,46),(0x19cc2e0ebecc309a,41,55),(0xb8f0ad569209c7d,41,57),(0x5de4f909940c79b,42,47),(0x27c0308c60c59185,44,44),(0x1f72f06a386cf870,45,45),(0x26510dfd321eb6f8,49,49),(0x192292332d202e1f0,51,53),(0x1832b234675dec554,54,54)]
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
theorem conclusion : AffineWireTree.Solves t18212 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18212

namespace W113Vega13.C00.N18215
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18215
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18215.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xcb04137,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b020137012f012c06]⟩,⟨2,0x64aa7fe,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013702]⟩,⟨2,0x53195d3,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x243a802,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x1cddb98,0x100102111100,[.raw 2 0x37df55f 10 0x137012f012c06012b02]⟩,⟨2,0x11d477b1,0x1000110121100,[.raw 2 0x1fd775f 8 0x135022404013002]⟩,⟨2,0x1b03711,0x110101012001,[.raw 2 0x35dddfd 6 0x13702012f02]⟩,⟨2,0x1704a9b,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1340201370131012e06]⟩,⟨2,0x1f5a7c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0xa487384,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18215.length) := [(0x26971,0,0),(0x4c515,0,1),(0x4bf5e,0,2),(0x4c997,0,3),(0x4d027,0,4),(0x4c1c3,0,5),(0x4c7cc,0,6),(0x4c4e4,0,7),(0x4c92b,0,8),(0x4c591,0,9),(0x4c636,0,10),(0x4cca0,0,11),(0x4c5da,0,12),(0x263af,1,1),(0x4cb09,1,2),(0x4c910,1,3),(0x4c56c,1,4),(0x4c98a,1,5),(0x4c657,1,6),(0x4ce5b,1,7),(0x4c68c,1,8),(0x4c9d8,1,9),(0x4c72f,1,10),(0x4c1a1,1,11),(0x4cad9,1,12),(0x26748,2,2),(0x4c629,2,3),(0x4c0f5,2,4),(0x4ccb6,2,5),(0x4c752,2,6),(0x4ca9e,2,7),(0x4c6bf,2,8),(0x4ca2e,2,9),(0x4c90e,2,10),(0x4c428,2,11),(0x4ca08,2,12),(0x268cb,3,3),(0x4cc08,3,4),(0x4c81d,3,5),(0x4c213,3,6),(0x4c857,3,7),(0x4c702,3,8),(0x4cbb5,3,9),(0x4bf37,3,10),(0x4c5b9,3,11),(0x4cb75,3,12),(0xcb782b6,3,44),(0x26896,4,4),(0x4c315,4,5),(0x4c7a1,4,6),(0x4c2b1,4,7),(0x4c9ce,4,8),(0x4c5fd,4,9),(0x4c55b,4,10),(0x4cb8b,4,11),(0x4c4f3,4,12),(0x26611,5,5),(0x4c771,5,6),(0x4c926,5,7),(0x4c6ad,5,8),(0x4c99e,5,9),(0x4c826,5,10),(0x4c5ed,5,11),(0x4c8ed,5,12),(0x265fd,6,6),(0x4c528,6,7),(0x4c9c4,6,8),(0x4c4d2,6,9),(0x4cdcc,6,10),(0x4ca90,6,11),(0x4c3b8,6,12),(0x2645f,7,7),(0x4c5e4,7,8),(0x4caf9,7,9),(0x4c3ce,7,10),(0x4c8ec,7,11),(0x4cd84,7,12),(0x5d7cba71,7,57),(0x26471,8,8),(0x4c650,8,9),(0x4c979,8,10),(0x4c92c,8,11),(0x4c5d9,8,12),(0x26563,9,9),(0x4c3fc,9,10),(0x4c4d6,9,11),(0x4cba3,9,12),(0xf9bfb477,9,35),(0x26801,10,10),(0x4cc38,10,11),(0x4c2d4,10,12),(0x2641e,11,11),(0x4c3de,11,12),(0x26712,12,12),(0xebaf32e,16,46),(0x12e8ba49,17,35),(0x2e9abddc,17,36),(0xe5a8be9,24,35),(0xfac12b2,24,36),(0x5ca79ae,24,43),(0x95dede0,24,46),(0x2a5a1cae,24,47),(0x3b44bb5a,25,34),(0x298fb4e0,25,43),(0xb89079,25,54),(0x37f5ce68,25,57),(0x93a7385,32,35),(0x5a6de483,32,36),(0x88be561,32,46),(0x54e3acb,32,51),(0x10ff6054,32,58),(0x1c4554d6,34,43),(0x284f67ac,34,45),(0xe1e7e632,34,58),(0x109de41,35,38),(0x579053b6,35,44),(0x3168112,35,46),(0x307d5d9f,35,49),(0x3b7c2e64,35,50),(0x26cbdbe8,35,53),(0x4d200a94,35,55),(0x4c12f9a,36,38),(0x657d9a1a,36,44),(0xc390b5a3,36,46),(0x842ffa33,36,49),(0xd34b491e,36,50),(0x100172d5,36,53),(0xa00f518a,36,55),(0x1a1dcaf4,36,56),(0x679a4f,38,46),(0x4fcf44,39,46),(0x12b8dd,39,57),(0x57e039e,39,58),(0x560983,40,46),(0x69ea29,42,58),(0x122b0670,43,43),(0x4b260bc1,43,47),(0x4099e9a3,43,51),(0x812f3375,44,47),(0x184422f3,44,51),(0x1062d01a,44,56),(0x8d7d55c,44,58),(0x9aee571,46,51),(0x67d9fb5d,46,56),(0x53be1341,47,49),(0x403fe3d4,47,50),(0x889f4d2,47,52),(0xf709d51,47,57),(0x207291e,48,51),(0x6b36829,49,51),(0x6c79cb66,49,56),(0x37c22df9,49,58),(0x159d84ae,50,51),(0x480df3e9,51,53),(0x8f02b4a,51,55),(0x3e4d1d88,51,57),(0x130d95a0,52,58),(0x158b0c3a,54,54),(0x15a9936a,54,56),(0x6e9b395,54,58),(0x235ab93a,56,57),(0x7db13578,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xaa114,![1,-39,27,24,16,-13,30,21,-14,-15,6,-40,-6]),(0x12a92c5,![1,-1,-1,-4,0,0,-1,4,0,0,0,-1,0]),(0x4c125,![40,2,-30,34,34,-27,-22,8,-1,8,-39,-3,21]),(0x4380ba1,![1,-3,-1,1,0,4,0,0,-4,1,0,3,-1]),(0x4515f,![40,-26,-34,-30,35,-28,31,-32,18,-32,34,31,-39]),(0x237ccdb,![1,-4,-1,0,1,0,0,4,0,0,1,-4,-1]),(0x6c979,![6,-35,-6,2,10,3,-3,40,3,-1,14,-37,-6]),(0x5b02b,![12,-17,-13,40,34,6,-10,-23,3,2,-18,4,-18]),(0x3a298,![40,-14,-35,-10,-12,0,-11,19,-12,2,0,39,9]),(0x4da6255,![0,0,2,3,-1,-1,0,0,-1,-4,3,1,0])]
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
theorem conclusion : AffineWireTree.Solves t18215 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18215

namespace W113Vega13.C00.N18218
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18218
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18218.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,51733,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13c0201380132012d06]⟩,⟨2,0x28283,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13c020130020704]⟩,⟨2,0x1c9a9,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013702]⟩,⟨2,0x3354f,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,72179,0x2011011000011,[.raw 2 0x3d75ff5 10 0x12b02013c0138013406]⟩,⟨2,37323,0x110101012001,[.raw 2 0x35dddfd 6 0x13702012f02]⟩,⟨2,0x2ba25,0x1000110121100,[.raw 2 0x1fd775f 8 0x13c020704013002]⟩,⟨2,52782,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,12366,0x2111011000011,[.raw 2 0x3575ff5 10 0x1380134012b06013c02]⟩,⟨2,42162,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1340201370131012e06]⟩,⟨2,60828,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18218.length) := [(3726,0,0),(7134,0,1),(7848,0,2),(7771,0,3),(7567,0,4),(7699,0,5),(7245,0,6),(7562,0,7),(7765,0,8),(7137,0,9),(7355,0,10),(7863,0,11),(7584,0,12),(4796,1,1),(6766,1,2),(7533,1,3),(8119,1,4),(7353,1,5),(5311,1,6),(7332,1,7),(8685,1,8),(6785,1,9),(6643,1,10),(9835,1,11),(8022,1,12),(3959,2,2),(7209,2,3),(7179,2,4),(7283,2,5),(9649,2,6),(7538,2,7),(6668,2,8),(8542,2,9),(8151,2,10),(5455,2,11),(7278,2,12),(3676,3,3),(7330,3,4),(7486,3,5),(8396,3,6),(7633,3,7),(7020,3,8),(8330,3,9),(8180,3,10),(6592,3,11),(7281,3,12),(0x7b5b2,3,43),(0xc22c0,3,51),(3868,4,4),(7414,4,5),(7390,4,6),(7443,4,7),(7540,4,8),(7666,4,9),(7430,4,10),(7928,4,11),(7675,4,12),(3880,5,5),(7700,5,6),(7687,5,7),(7102,5,8),(7764,5,9),(7860,5,10),(7650,5,11),(7541,5,12),(3931,6,6),(7527,6,7),(8349,6,8),(6275,6,9),(7002,6,10),(6620,6,11),(7345,6,12),(0x143002,6,57),(3822,7,7),(7465,7,8),(7549,7,9),(7695,7,10),(7551,7,11),(7478,7,12),(0xdf662,7,43),(0x2d01e,7,57),(3575,8,8),(8760,8,9),(8051,8,10),(6485,8,11),(7351,8,12),(3052,9,9),(6945,9,10),(8427,9,11),(7539,9,12),(70596,9,51),(3839,10,10),(7434,10,11),(7255,10,12),(4823,11,11),(8243,11,12),(0xaff5d,11,51),(3929,12,12),(0x438ae,14,35),(0x177c6f,14,36),(31447,16,56),(0x10b7ea,17,35),(0x7b213,24,51),(49875,24,56),(17638,25,40),(0x2e85a,27,51),(83056,29,51),(58545,30,57),(91590,32,35),(0x20d433,32,36),(0x9ec13,32,51),(0x503fa,32,57),(0x3a4d0,33,51),(0x180e27,34,43),(45715,34,47),(0x1e0f6,34,59),(0x45ac0,35,35),(54124,35,38),(0x1c7d04,35,46),(0x3c917c,35,47),(0x2b6813,35,50),(0x15bac7,35,53),(0x47039e,35,55),(38684,35,57),(7445,36,38),(0x4e449,36,45),(0x3bb62d,36,46),(0x69541,36,50),(0x415534,36,53),(0x15e7dc,36,55),(10999,38,43),(4177,38,56),(51974,39,43),(34371,39,46),(21572,39,47),(44622,39,56),(6806,40,46),(45205,40,56),(6444,42,47),(0x9f936,43,45),(0xc8e1d,43,48),(0x1cf75,43,55),(0x1101ce,43,57),(0x5a6f4,45,58),(0x411a7,45,60),(0x9948a,46,47),(0x819b0,46,51),(8286,46,58),(0x29131,46,59),(37772,46,60),(48512,47,51),(0xba71c,47,52),(0x16c1a5,47,53),(0x53885,47,60),(44824,51,51),(0x23482f,51,57),(0x6c379,53,57),(0x29480,54,58),(0xbd87f,55,57),(0x6798c,56,58),(0x18d97,57,57),(0x85258,57,59),(0x42393,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(49,![1,-40,36,2,-5,-4,39,-3,-4,-4,-6,-39,-2]),(29267,![1,-3,-2,0,0,2,-4,4,2,2,3,-3,-4]),(69583,![2,-1,-2,2,4,0,-1,1,0,0,-3,-2,2]),(54770,![0,4,-2,-2,1,-1,-1,-1,0,0,-3,4,2]),(269,![0,38,-15,-18,13,-7,-14,-8,-4,-1,-26,40,20]),(49982,![2,1,-1,-1,-1,1,-3,3,1,1,0,1,-4]),(1506,![11,-34,-4,-2,-7,25,1,10,-40,-2,7,33,11]),(169,![12,24,-30,-21,-3,-6,32,0,-32,40,18,-22,-1])]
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
theorem conclusion : AffineWireTree.Solves t18218 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18218

namespace W113Vega13.C00.N18219
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18219
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18219.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x190a8,0x111021000011,[.raw 2 0x357dff5 8 0x13c020135022404]⟩,⟨2,39295,0x111012000011,[.raw 2 0x3577ff5 10 0x13c0201390131012c06]⟩,⟨2,32065,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x1c1e9,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013702]⟩,⟨2,0x21e0b,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1f27b,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013c02]⟩,⟨2,26372,0x110101012001,[.raw 2 0x35dddfd 6 0x13702012f02]⟩,⟨2,17230,0x1001010201110,[.raw 2 0x1f77f57 12 0x12f020137012c012b022208]⟩,⟨2,0x25535,0x1000110121100,[.raw 2 0x1fd775f 8 0x135022404013002]⟩,⟨2,87449,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201390138012c06]⟩,⟨2,6974,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,76661,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,34266,0x110012001111,[.raw 2 0x35f7f55 10 0x1390138012d06013a02]⟩,⟨2,42684,0x2110010001111,[.raw 2 0x35f7f55 10 0x1390138013406013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18219.length) := [(7037,0,0),(14887,0,1),(14725,0,2),(13989,0,3),(14216,0,4),(14148,0,5),(14264,0,6),(13699,0,7),(14140,0,8),(14175,0,9),(14308,0,10),(14867,0,11),(14552,0,12),(6449,1,1),(13438,1,2),(15186,1,3),(14341,1,4),(14630,1,5),(14835,1,6),(15762,1,7),(14662,1,8),(14634,1,9),(14375,1,10),(13050,1,11),(13693,1,12),(0x4bfd5,1,51),(6761,2,2),(14728,2,3),(14537,2,4),(14578,2,5),(14219,2,6),(15246,2,7),(14612,2,8),(14596,2,9),(14401,2,10),(13570,2,11),(13971,2,12),(6858,3,3),(14411,3,4),(14131,3,5),(13795,3,6),(13434,3,7),(14145,3,8),(14124,3,9),(14301,3,10),(15132,3,11),(14729,3,12),(0x6cbde,3,44),(0x45371,3,53),(7068,4,4),(14292,4,5),(14624,4,6),(14241,4,7),(14286,4,8),(14267,4,9),(14264,4,10),(14303,4,11),(14272,4,12),(7114,5,5),(14296,5,6),(13928,5,7),(14214,5,8),(14213,5,9),(14274,5,10),(14607,5,11),(14465,5,12),(6695,6,6),(14037,6,7),(14280,6,8),(14315,6,9),(14410,6,10),(14775,6,11),(14592,6,12),(6331,7,7),(13916,7,8),(13946,7,9),(14197,7,10),(15700,7,11),(14987,7,12),(7122,8,8),(14190,8,9),(14274,8,10),(14606,8,11),(14452,8,12),(7106,9,9),(14259,9,10),(14611,9,11),(14462,9,12),(7145,10,10),(14369,10,11),(14330,10,12),(6541,11,11),(13707,11,12),(7018,12,12),(0x7eb96,13,57),(0x2dc0c,14,35),(0x315d2,16,46),(0x37618,17,35),(0xa2a71,17,36),(25671,18,51),(54784,21,47),(0x1e8dd,22,47),(0x24081,22,51),(57716,24,24),(0x1709d9,24,36),(0x81b96,24,47),(77022,25,25),(64774,25,58),(0x1035e1,28,35),(0x8a6e0,29,36),(38991,29,51),(0x517d0,30,57),(77448,31,51),(0x82830,32,35),(0x20c030,32,36),(0x58f3d,32,47),(0x2a281,32,57),(0x22b90,33,35),(0x818db,33,36),(0x29165,34,36),(0x80b84,34,51),(0x21fb5a,34,59),(26153,35,38),(20437,35,39),(0x2728b8,35,50),(0x236fab,35,51),(0x15febf,35,52),(0xa3d2b,35,53),(0x1951e3,35,55),(0x120588,36,46),(0xa0a09,36,48),(0x4fffcd,36,50),(0xbde82,36,51),(0x35a7c,36,52),(3488,38,57),(24247,39,45),(13156,39,51),(24353,39,54),(33303,39,60),(13663,40,46),(31319,40,57),(0x1c851,43,51),(0x2c7f9,43,60),(0x4068b,44,47),(30317,44,56),(94474,45,57),(0x3e104,45,60),(0x681fc,46,47),(0x64563,46,58),(0x97588,46,60),(0x10f513,47,47),(0x8409b,47,50),(0x2449f,47,58),(0x1083a1,51,55),(0xb07a9,51,57),(0x3e4d9,53,57),(0x8e945,54,54),(0x81ac8,54,60),(0x421a1,55,55),(0x43962,55,59),(0x10b5b7,56,58),(0x3b612,57,57),(0x158ff8,57,59),(0xf892c,58,59),(0x2c2ef,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(765,![5,3,-19,-12,17,5,-40,8,5,5,5,3,5]),(18618,![2,-4,-2,2,0,1,1,4,1,1,0,-4,-2]),(619,![16,-37,-23,23,1,9,11,40,9,9,2,-35,-17])]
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
theorem conclusion : AffineWireTree.Solves t18219 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18219

namespace W113Vega13.C00.N18220
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18220
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18220.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x9379fb6bdc7c76746858,0x1001010121100,[.raw 2 0x1f7775f 8 0x135020130022404]⟩,⟨2,0x1f17df90434b21b62dd90,0x1000110121100,[.raw 2 0x1fd775f 8 0x135022404013002]⟩,⟨2,0x108443389c905fc835cf0,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x7757a1769ef2800e90c8,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013702]⟩,⟨2,0x88bccd6e159997bf4e38,0x120100111100,[.raw 2 0x37df55f 8 0x13b020404012b02]⟩,⟨2,0xacfaf2de4255851fa128,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013b02]⟩,⟨2,0x60fac16f9e7358832890,0x1021011010011,[.raw 2 0x1f75df5 19 0x539052b0220021d02190218020d0a0f013b02]⟩,⟨2,0x35640760909bd5fdc610,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404013502]⟩,⟨2,0x360cf1839e6b77d04ac0,0x2101001010011,[.raw 2 0x377ddf5 12 0x13602013b0135012b022408]⟩,⟨2,0x12148d20d580e73d1bc68,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13602013b020704]⟩,⟨2,0x534937cf6ca04cf9ca20,0x1020110101100,[.raw 2 0x1fd775f 12 0x13b0135012b022408013002]⟩,⟨2,0xe054757eb184a5a63450,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b02013b020404]⟩,⟨2,0xaed0aabc40593296760,0x2010110101100,[.raw 2 0x3dd775f 12 0x13b0135012b022408013602]⟩,⟨2,0xbfe21fc78aec5781df50,0x2100100111100,[.raw 2 0x37df55f 12 0x13b01360135022408012b02]⟩,⟨2,0xe192e44c6e66388d8a58,0x110101012001,[.raw 2 0x35dddfd 6 0x13702012f02]⟩,⟨2,0x5d5c38c01622441619e8,0x110101011002,[.raw 2 0x35ddd7f 24 0x137023c3a1e391e361e341e335a2e012a0a1a0c16019113]⟩,⟨2,0x189a884cd7197489b828,0x110011000211,[.raw 2 0x35f5ff5 23 0x12d020f3b0a3a0a390a3605310530052e022108181413]⟩,⟨2,0x67d586bcd365ea64d920,0x110100201100,[.raw 2 0x35dff5f 22 0x13b02012a01290128012701261421141a461901af11]⟩,⟨2,0x2e46cfc86df559792d40,0x210100101100,[.raw 2 0x3ddf75f 8 0x13b020136020704]⟩,⟨2,0xabc7318cb65652c24bb8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x1d90e91aa3e97318cde0,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0x151c0bc87c08fd6ae6750,0x2110010001111,[.raw 2 0x35f7f55 10 0x1390133013006013a02]⟩,⟨2,0x44d2ab5956cf8e21690,0x1020010001111,[.raw 2 0x1ff7f55 12 0x13902013b013a0130020708]⟩,⟨2,0x5c328cd4f3f7be60ee0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x2d19ca531ff56daa5930,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18220.length) := [(0x277611fd5d0b0c0360512,13,54),(0x6d3827a2a9c29249089a0,13,57),(0x2bd2ce1883cab0a05d528,13,59),(0x614872ac8fb397d69f40,15,46),(0x35203ffb9ffee41f06620,15,51),(0x12e19ccbb7cbdd18031d0,15,59),(0x1209124641f2beee9a8f8,16,54),(0x23c835680d60d585a1e58,16,59),(0x878d091c96f7e5357e80,17,25),(0x61f6bd8bbd7f946bf67f0,17,36),(0x299ab5da27831906ff898,17,47),(0x68bec189b541982a15a0,17,56),(0x24dba70d36b6a857bfa08,18,48),(0x143fe5fe7d362a8b32bb2,19,54),(0x569448afcbfdb6e8e360,21,25),(0x1071f36181170ac3a4fc8,22,57),(0xb374c8aae6e65f26af00,23,25),(0xfccbdecbec4cc1986c80,23,32),(0x40d96f7e5b939980a90,24,24),(0x12fcd1f4cee9c198314c0,24,25),(0x1538f137cec7e746ca9a0,24,36),(0x2f654f50e9d710e17c140,25,46),(0x6ad4632d026c559ac7a28,25,49),(0x386adfabd4992adf82dd8,25,50),(0x3b3643d04a254ebbb5938,26,51),(0x3f41f5ed8f14ba224a710,26,57),(0x4b93d4d0f87428fd56780,27,36),(0x537e51a7cb7ea7e2a850,29,29),(0x4a5d7a2ac844b1c37c08,29,39),(0x3c4b2a806d8fa0a5963a0,29,54),(0x3163f89e189a757cf8478,29,58),(0x1adb60c9152d8d3ab030,30,31),(0x3005a7d79dada35c8b2e0,30,46),(0x2c605353b805b28a66b10,30,57),(0x5e75bd7c8b61b92288c8,30,58),(0x1df7403d27472b7b954f0,30,59),(0x1398279de17177a257370,31,32),(0x3491c3af1ac383e2a8d68,32,44),(0x1c359ffc61719292a5d8,32,49),(0x136e2e4d8d62fbe226220,32,51),(0x2786b52481a414ed4c680,32,55),(0x21e77333903d7399c550,32,56),(0x302a80ed486f613dabf8,33,56),(0x1ec4d95ad7243755a9fc0,33,59),(0x404eed3f2b7c97da228,35,38),(0x26ca2936041d9ce75eac,38,46),(0x88322088db5bdfa7bb88,38,47),(0x1f05aa4acbfc172e173c,38,57),(0x1bd3e94d2f3cb767cad4,39,43),(0x904aa41d65862b19d6c,39,46),(0x43ae83fc87b6c1df0e58,39,47),(0x13357ff8e3da7f51d5d0,39,57),(0x5586cee8406301c65844,40,48),(0x2f840e64adeaf7de5ed4,40,53),(0x68c6bee4fef59a6eff38,40,55),(0x169d7b31c3fd61414e64,40,57),(0xb9daf442ec19216cf9c8,41,46),(0x1ee368707743dd5f9407,41,54),(0x8b6a9007ce0802d39874,41,55),(0x27fed9f7c3eb4596ae54,41,57),(0xb00434c7c4a18a2ed00,41,59),(0x3a83b5726705a4a1c62c,42,47),(0x393dcbc3eb6c3fb43f04,42,57),(0x467e1daa0d1add5c8f1cc,45,45),(0x6ccf8b3b7cc6b8ab823e8,51,53),(0xcaba10d7b24eda7e2cd4,52,52),(0x7fcdae3c5a556d91f0a0f,54,54)]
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
theorem conclusion : AffineWireTree.Solves t18220 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18220

namespace W113Vega13.C00.N18222
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18222
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18222.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2afb1,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013702]⟩,⟨2,0x33e35,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b020137012f012c06]⟩,⟨2,0x25200,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,35003,0x1002010101110,[.raw 2 0x1ff7757 10 0x12f0201390137013206]⟩,⟨2,92347,0x100102111100,[.raw 2 0x37df55f 10 0x137012f012c06012b02]⟩,⟨2,89405,0x110101012001,[.raw 2 0x35dddfd 6 0x13702012f02]⟩,⟨2,12226,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,49098,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x2c41b,0x1000110121100,[.raw 2 0x1fd775f 8 0x135022404013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18222.length) := [(5594,0,0),(10985,0,1),(11416,0,2),(11409,0,3),(11374,0,4),(11493,0,5),(11648,0,6),(12180,0,7),(12106,0,8),(11751,0,9),(12117,0,10),(10905,0,11),(11136,0,12),(6455,1,1),(12413,1,2),(10732,1,3),(10961,1,4),(13122,1,5),(11083,1,6),(11879,1,7),(11377,1,8),(10810,1,9),(11624,1,10),(8846,1,11),(12029,1,12),(5302,2,2),(10733,2,3),(10696,2,4),(11482,2,5),(11392,2,6),(11922,2,7),(12270,2,8),(12238,2,9),(11037,2,10),(11365,2,11),(12580,2,12),(5398,3,3),(11005,3,4),(11787,3,5),(11783,3,6),(12337,3,7),(12374,3,8),(11820,3,9),(12250,3,10),(10634,3,11),(11851,3,12),(5719,4,4),(11208,4,5),(11594,4,6),(12302,4,7),(12644,4,8),(12228,4,9),(11455,4,10),(11193,4,11),(11692,4,12),(5502,5,5),(11192,5,6),(11375,5,7),(11448,5,8),(12072,5,9),(10592,5,10),(12249,5,11),(11844,5,12),(5977,6,6),(10896,6,7),(11405,6,8),(11675,6,9),(11669,6,10),(12881,6,11),(11344,6,12),(6016,7,7),(10739,7,8),(11120,7,9),(11163,7,10),(11045,7,11),(11528,7,12),(0xfa80a,7,43),(0x8fdd4,7,46),(5272,8,8),(10917,8,9),(11059,8,10),(12360,8,11),(11202,8,12),(5372,9,9),(11864,9,10),(11256,9,11),(11144,9,12),(5746,10,10),(13558,10,11),(11643,10,12),(5782,11,11),(10721,11,12),(5426,12,12),(0xb7e50,14,36),(89155,15,46),(91690,15,58),(0x2b89b,17,35),(0x23f3e,17,58),(6646,18,45),(31809,18,57),(92117,18,58),(1498,21,58),(0x1fe59,22,45),(0x26475,22,57),(0x3b238,24,35),(0xa818f,24,36),(0x1ae10,24,58),(0x23608,25,34),(0x1c3ab,25,43),(0x35815,25,52),(0x372d9,27,36),(78321,30,46),(0x2d60d,31,36),(1919,32,32),(0xc0c36,32,36),(50895,32,44),(0x6a537,32,46),(0xcdec9,32,51),(68253,32,58),(0x2fab1,33,51),(0xac97f,34,45),(0xd77e2,34,51),(17671,35,39),(0x1234f5,35,46),(0x183054,35,49),(0x25abf7,35,50),(0xe7c76,35,51),(0x4ceea9,35,55),(0x31f90,35,56),(58694,35,57),(81641,36,38),(0xe4c23,36,44),(0x26cf45,36,50),(0x46e16e,36,55),(8828,40,58),(0x3a1ac,43,43),(0x157203,43,52),(0x104b8f,43,53),(9159,44,46),(25871,44,51),(0x13d7ec,44,55),(81022,45,46),(0x1e45a,45,47),(0x4449b,45,54),(0x2b673,46,51),(0x73cbf,46,53),(0x2fe9f,46,57),(0x3dcf7,47,47),(0xc785c,47,51),(89294,47,52),(0x7eabd,49,57),(0x9b991,49,58),(0x1891b4,50,51),(0xb068e,50,58),(0xc3215,51,52),(0x184461,51,53),(0x2b41c,52,52),(0xd96e5,52,58),(0x2694c,53,58),(0x8191e,54,57),(36781,54,58),(0xbed5a,55,55),(99606,55,57),(0x5cfa6,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(21535,![3,-3,-3,1,3,-1,-2,4,0,0,-1,-2,2]),(338,![33,-27,-28,8,28,-13,-18,40,1,1,-12,-19,19]),(1340,![5,-40,-12,4,-10,-3,18,0,-3,-3,40,20,-10]),(17811,![4,-3,-2,0,3,1,-1,1,-2,-2,0,-1,3]),(634,![40,-29,-17,2,28,12,-9,9,-22,-22,-5,-12,30]),(1688,![5,5,-40,-17,-16,-15,-3,22,26,26,-12,4,27]),(934,![13,-5,-1,40,-21,-37,5,23,-4,-8,39,2,1]),(72,![1,40,9,2,-14,11,-17,17,-14,-6,-2,-35,12]),(427,![16,33,3,26,15,-24,-14,-12,-20,6,-36,40,6])]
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
theorem conclusion : AffineWireTree.Solves t18222 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18222

namespace W113Vega13.C00.N18224
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18224.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x10e2e6cea73ec1bc44e,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13b0201330130012b06]⟩,⟨2,0x736710fc05ef768602,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13b020130020704]⟩,⟨2,0xf9b1d2e95d15311a08,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13b0201380132012d06]⟩,⟨2,0xcaee45f2a2a21e8cd4,0x1000110121100,[.raw 2 0x1fd775f 8 0x135022404013002]⟩,⟨2,0x164230ab49a9ea2d006,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x91b1b4a7b81e3bb1a6,0x1001010100112,[.raw 2 0x1f777d7 25 0x1e3b053a23361e331932412e052b012a0a190c167815013702]⟩,⟨2,0x2cbd822635da44676,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013702]⟩,⟨2,0x465b9a2de50b41c67a,0x1001010201110,[.raw 2 0x1f77f57 32 0x12f024b3a0a390191370534232e1e2c01290a24019623101d02190e13019119]⟩,⟨2,0x4269c00086229b0a48,0x1020110101100,[.raw 2 0x1fd775f 8 0x13a020304013002]⟩,⟨2,0x1636f0ffffaac3a17f8,0x2101001010011,[.raw 2 0x377ddf5 8 0x13602013a020304]⟩,⟨2,0xe11605de1094899942,0x110101012001,[.raw 2 0x35dddfd 6 0x13702012f02]⟩,⟨2,0x517f57071804d04c40,0x110101011002,[.raw 2 0x35ddd7f 25 0x137021e3b053a23361e331932412e052b012a0a190c167815]⟩,⟨2,0xa28f0b81f0efae349e,0x1002010101110,[.raw 2 0x1ff7757 10 0x12f0201390137013206]⟩,⟨2,0x56a236c0fed4600cda,0x112101010001,[.raw 2 0x35dddfd 10 0x1390137013206012f02]⟩,⟨2,0x278121545e0a766c00,0x121001010011,[.raw 2 0x377ddf5 8 0x13002013a020304]⟩,⟨2,0x4b1bd48f353a8766e2,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x12a92916994af01eea,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1340201370131012e06]⟩,⟨2,0x276d24146bdc1b1bd4,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0x3304080ebad706a0de,0x2110010001111,[.raw 2 0x35f7f55 12 0x134020304013b0139012b06]⟩,⟨2,0x6729193e8f1f599b6,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13b0139012b06012d020304]⟩,⟨2,0xacf70701e7d66572d4,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18224.length) := [(0x864b81fb320c26e90a,3,40),(0x28258602442783d9188,13,43),(0x28e5144d6d0c30854da,13,51),(0x7e998fbc748181c620,14,30),(0xfba1bc5efda91590194,14,35),(0x5df6735b85df8f507f4,14,36),(0x490a805207b0003fa6,15,43),(0xce5e230432d667631e,15,51),(0x161d88e8caae5d4fcba,16,46),(0x151c8980be1f47719e8,16,59),(0xead25204e20b46a314,17,36),(0x401e4eaf73a564dda84,18,35),(0xf43f11c7639afb3dc,18,59),(0x6226a285742686b00a,20,43),(0x156160f837432e06af4,22,35),(0x87ffdeae820c407e70,22,43),(0xdaf8adba5aef33d8ea,22,58),(0x23e811fd392aa9b414,23,25),(0x144217263b1baa22b0c,23,35),(0x3faa8041de4e2566b4,24,35),(0x38cdff0bc03ab0dcd40,24,36),(0x80dda4a293b5acdd7c,24,47),(0x356b864ef5dcf3c17d2,25,46),(0x2e3d69ba0c8d5537ef0,25,53),(0x16f7a23e621592e51f2,25,54),(0x288c5fc745ac0b00216,25,55),(0x2ab81a76372243374b4,25,59),(0xf0bceb7ddb28f1bbdc,26,35),(0x1900519c06d2aceb334,26,36),(0x302ad048f456e1c7394,26,47),(0x27946b22296e8067956,26,51),(0x3eb3271596b9deb3a94,27,36),(0x54e6c3b4ffa53fe4136,29,43),(0x5a3ba561800d3b0327c,29,57),(0x36f9f8a39d0e504e494,30,46),(0xcf2f853b25729a68,30,50),(0x2f164d614c0ffb20a8,30,54),(0xd0c2f11e6e7d0f3202,30,55),(0x28676c6de5624806e24,30,59),(0x3310d2872108884c79e,31,45),(0x896d32efa59c89372a,31,55),(0x3a403b82d0dbc380fd6,32,51),(0x1f5824ce0c314cb437c,32,59),(0x1514667e174d2be63d2,33,51),(0x263829f4d8a6a649bf4,33,55),(0x826e729f4805e7497a,35,38),(0x96da1652a69be69016,35,40),(0x1673845a4577a6a3888,36,38),(0x5cf572f9d63e07edfd,38,43),(0x347cc1e102cee872fa,38,47),(0xda374df292568002,39,39),(0x313620488994b2fe65,39,45),(0x59ee6aa847f0721e0a,39,47),(0xb483434fe728ffa3e,39,48),(0x52ff3aa89ec663761,40,43),(0x2455260978f4e60b86,40,46),(0x585b42f397dbac349e,40,53),(0x3ac136220c1d2186aa,40,55),(0x1622c5250a8d939481,41,43),(0xc03c80dffdc4859ae,41,46),(0x836ea8a8744eb06176,41,55),(0x192ac950f30689f637f,44,54),(0x9864131210f93f5b5ca,45,54),(0x9772edf85d4bc8ee379,46,58),(0x6461ab661fc8f0d423c,48,51),(0x1c12f30029011cd4b53,51,53),(0x212d068237c8ec8ec1f,51,59),(0x23ccb208b52947f3888,52,52),(0x713e91317adeac63597,54,54),(0x44788aa8514407d000c,57,57),(0x143072a844dd2c711cb,59,59)]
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
theorem conclusion : AffineWireTree.Solves t18224 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18224

namespace W113Vega13.C00.N18225
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18225
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18225.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x21f65,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013702]⟩,⟨2,93908,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,49412,0x110101011002,[.raw 2 0x35ddd7f 8 0x13702012e020c04]⟩,⟨2,80492,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,53596,0x110101012001,[.raw 2 0x35dddfd 6 0x13702012f02]⟩,⟨2,40754,0x1001010121100,[.raw 2 0x1f7775f 8 0x135020130022404]⟩,⟨2,0x1d124,0x2101001010011,[.raw 2 0x377ddf5 8 0x13602013a020304]⟩,⟨2,0x1e113,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013b02]⟩,⟨2,69311,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,13513,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404013502]⟩,⟨2,0x1d9c5,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,75324,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,21065,0x1000110121100,[.raw 2 0x1fd775f 8 0x135022404013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18225.length) := [(3679,0,0),(8585,0,1),(7731,0,2),(7747,0,3),(7717,0,4),(6819,0,5),(8604,0,6),(7510,0,7),(8733,0,8),(8968,0,9),(7003,0,10),(8458,0,11),(7518,0,12),(2900,1,1),(7794,1,2),(8662,1,3),(8562,1,4),(8988,1,5),(7309,1,6),(7519,1,7),(5758,1,8),(7871,1,9),(8526,1,10),(9083,1,11),(7851,1,12),(4525,2,2),(8220,2,3),(6798,2,4),(8695,2,5),(7337,2,6),(8231,2,7),(7631,2,8),(5969,2,9),(9254,2,10),(7809,2,11),(7563,2,12),(0x4a7a7,2,35),(4045,3,3),(7152,3,4),(8298,3,5),(7565,3,6),(8373,3,7),(7857,3,8),(7058,3,9),(8534,3,10),(6805,3,11),(8085,3,12),(0x4b6a0,3,44),(0x1b4c3,3,51),(0x8545f,3,53),(24385,3,54),(4219,4,4),(7958,4,5),(9257,4,6),(6803,4,7),(7161,4,8),(9728,4,9),(6756,4,10),(8155,4,11),(7717,4,12),(0x12aa5d,4,51),(3665,5,5),(8201,5,6),(7077,5,7),(8931,5,8),(7800,5,9),(7148,5,10),(7787,5,11),(7967,5,12),(4003,6,6),(7070,6,7),(6326,6,8),(8287,6,9),(7551,6,10),(8244,6,11),(8614,6,12),(0xfcfd4,6,35),(4667,7,7),(9968,7,8),(7433,7,9),(8167,7,10),(7558,7,11),(7298,7,12),(0x5338b,7,43),(0xbfe24,7,49),(0x124713,7,54),(4104,8,8),(6407,8,9),(9438,8,10),(7038,8,11),(7436,8,12),(4867,9,9),(6799,9,10),(7247,9,11),(9053,9,12),(4093,10,10),(8031,10,11),(7513,10,12),(3663,11,11),(8750,11,12),(3620,12,12),(0x1975a,13,46),(3880,13,54),(0x87d21,17,36),(0x67a1d,24,36),(78277,24,47),(0x26bd9,25,50),(38213,25,52),(24621,25,53),(19164,25,58),(90919,27,36),(0x56ef4,29,36),(37949,30,46),(0x30920,32,36),(0x7221c,32,46),(67628,32,51),(0x747ae,33,36),(0x6343c,33,51),(0x65889,34,43),(0x2d7ee,34,47),(0x453d5,34,49),(0xe9c9b,34,51),(0x75410,35,44),(0x1fb6f6,35,46),(0xaa44d,35,49),(0x27fb26,35,50),(0x1ca712,35,51),(0x199615,35,53),(0x4c68ad,35,55),(0x78125,36,44),(0xe262e,36,46),(0x28cd7c,36,49),(0x20409b,36,50),(0x2093e1,36,53),(0x2eefd1,36,55),(0xc052a,43,59),(0x1b3b4,44,51),(0x10f5f2,44,55),(0x34172,44,57),(0x96995,45,51),(0x98a0c,45,54),(0x4594d,45,55),(0x81502,46,47),(0x9855b,46,53),(0x7fa8a,46,57),(0x1dfd3,47,47),(0xb626c,47,51),(96905,47,58),(15415,48,49),(0x86fd3,48,51),(0x155c75,49,53),(0xa25d9,49,57),(0x3f53b,50,59),(0x71226,51,52),(0xaa1f7,51,53),(0x24f7e,53,54),(0xfb4d4,53,55),(0x501e8,54,54),(0x64121,54,55),(0x2fad3,54,56),(0x1446f2,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(289,![37,-36,-16,2,37,4,-40,25,-17,-17,9,-28,37]),(2269,![0,2,-2,4,3,-3,2,-2,1,1,-4,2,4]),(407,![19,18,11,7,-27,-40,-10,23,-10,-10,24,24,10]),(88,![12,39,-14,-40,-1,-2,17,1,-6,-6,-1,-28,14]),(874,![21,-27,-35,-5,15,-16,-23,40,25,22,-10,-27,11]),(54,![19,-33,-15,-8,-7,37,-3,10,-40,-4,25,5,-12]),(1746,![10,6,-4,-40,-8,-7,12,6,11,-16,5,4,-7]),(1814,![13,17,-30,-24,31,-4,28,-28,-35,40,-26,5,16])]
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
theorem conclusion : AffineWireTree.Solves t18225 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18225

namespace W113Vega13.C00.N18228
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18228
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18228.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,14528,0x1001010121100,[.raw 2 0x1f7775f 8 0x135020130022404]⟩,⟨2,0x46fa2,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x351d8,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201370131012c06]⟩,⟨2,32375,0x100102111100,[.raw 2 0x37df55f 10 0x1370131012c06012b02]⟩,⟨2,0x20444,0x20110101100,[.raw 2 0x3fd775f 10 0x1360201340131013006]⟩,⟨2,66620,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404013502]⟩,⟨2,4947,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,21567,0x1110010000211,[.raw 2 0x15f7ff5 12 0x13402013801370231012c08]⟩,⟨2,0x1e609,0x1000110121100,[.raw 2 0x1fd775f 8 0x135022404013002]⟩,⟨2,69944,0x110010002111,[.raw 2 0x35f7fd5 6 0x13702013102]⟩,⟨2,25147,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18228.length) := [(1991,0,0),(2816,0,1),(1429,0,2),(2889,0,3),(3881,0,4),(2079,0,5),(2334,0,6),(3964,0,7),(2243,0,8),(2119,0,9),(2067,0,10),(1370,0,11),(3710,0,12),(0xb3b0a,0,47),(0x7f9bf,0,51),(1537,1,1),(2662,1,2),(2168,1,3),(2899,1,4),(2109,1,5),(2280,1,6),(2234,1,7),(2778,1,8),(2777,1,9),(1860,1,10),(3079,1,11),(2710,1,12),(1836,2,2),(2139,2,3),(1720,2,4),(2777,2,5),(2567,2,6),(1194,2,7),(2857,2,8),(3049,2,9),(2638,2,10),(3682,2,11),(1529,2,12),(1397,3,3),(2760,3,4),(2796,3,5),(2513,3,6),(3164,3,7),(2172,3,8),(2542,3,9),(2783,3,10),(2007,3,11),(2641,3,12),(0x79a5f,3,35),(0x197081,3,36),(0xc66f3,3,44),(0x9b724,3,45),(0xb95fb,3,47),(0x238926,3,51),(0xb1769,3,52),(1950,4,4),(2269,4,5),(2215,4,6),(3565,4,7),(2060,4,8),(2403,4,9),(1782,4,10),(1731,4,11),(3301,4,12),(1411,5,5),(2549,5,6),(2674,5,7),(2485,5,8),(2528,5,9),(3228,5,10),(2065,5,11),(2282,5,12),(1285,6,6),(2624,6,7),(2694,6,8),(2568,6,9),(2945,6,10),(2532,6,11),(2566,6,12),(0x1da560,6,36),(0x8bda6,6,47),(2125,7,7),(1831,7,8),(2033,7,9),(2586,7,10),(1191,7,11),(3418,7,12),(1426,8,8),(2762,8,9),(2374,8,10),(3498,8,11),(2318,8,12),(1302,9,9),(2539,9,10),(2762,9,11),(2295,9,12),(1633,10,10),(2640,10,11),(2135,10,12),(1785,11,11),(2174,11,12),(1684,12,12),(0x1c592e,12,44),(0x37daf0,12,55),(0x4d5ba,13,43),(0x48377,13,46),(79741,13,56),(47555,15,43),(5142,15,55),(87,16,43),(0x12a550,17,36),(40761,18,25),(68700,21,55),(0x49169,22,51),(0x26563,23,47),(0xd270f,24,35),(80962,25,34),(0x6b98b,25,49),(0x90e71,25,50),(0x81459,25,52),(0x1cb8b,26,55),(49809,30,46),(0x2fcab,30,56),(0xe0462,31,35),(0xdbc7b,32,36),(5704,32,55),(0x18aaa,33,55),(0xa16fe,34,43),(53748,34,45),(0x52742,35,36),(0x63f74,35,44),(0x7901b,35,46),(0xec2f6,35,47),(0xb4714,35,49),(0x19efa6,35,51),(0x164359,36,44),(0x6b9a0,36,47),(0x308e3,36,50),(0x16529f,36,54),(0x194b5c,36,55),(0x4392e7,36,56),(0x5a682,43,47),(0x325b8,44,51),(0x3fb30,44,52),(5121,44,54),(4856,45,49),(49931,45,54),(0x1911a,46,47),(0x43ee7,46,49),(0x4cdcf,46,51),(0xc7dbd,46,54),(44242,47,49),(0x71793,47,51),(0x3b812,47,53),(0x2cb9d,47,54),(0x172245,49,51),(0xd340e,50,51),(0xa203a,51,53),(0x6b7fc,51,54),(11037,52,53),(0x62d48,52,54),(0x1270f4,52,55),(15892,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(753,![13,-28,-26,19,0,16,8,40,-17,-12,26,-35,10]),(2872,![11,11,-22,-15,-8,-38,3,11,30,-12,8,7,40]),(46613,![2,0,-2,-4,-1,1,-3,-1,2,2,-3,3,-1]),(226,![40,11,-28,3,40,-19,-13,34,-7,-7,-19,-28,31]),(198,![40,-33,-32,-28,5,6,-27,24,-26,36,-14,27,-4]),(329,![0,1,1,-4,0,-2,0,-1,2,-1,-1,3,0]),(1694,![0,14,6,-40,-4,-19,2,-15,18,-8,-6,28,1]),(327,![14,8,-15,-5,18,-40,-18,29,20,-10,9,-32,39])]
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
theorem conclusion : AffineWireTree.Solves t18228 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18228

namespace W113Vega13.C00.N18229
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18229
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18229.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x37e35,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x2b6d1,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201370131012c06]⟩,⟨2,77473,0x1001010121100,[.raw 2 0x1f7775f 8 0x135020130022404]⟩,⟨2,52592,0x100102111100,[.raw 2 0x37df55f 10 0x1370131012c06012b02]⟩,⟨2,0x20cde,0x20110101100,[.raw 2 0x3fd775f 10 0x1360201340131013006]⟩,⟨2,24827,0x10110201100,[.raw 2 0x3dd7f5f 14 0x136020138013401310130012e0a]⟩,⟨2,72815,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404013502]⟩,⟨2,28321,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,35330,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0x18f35,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,54810,0x1000110121100,[.raw 2 0x1fd775f 8 0x135022404013002]⟩,⟨2,10478,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18229.length) := [(8086,0,0),(16323,0,1),(16099,0,2),(16052,0,3),(15998,0,4),(16035,0,5),(16113,0,6),(16207,0,7),(16026,0,8),(16379,0,9),(16137,0,10),(16070,0,11),(16365,0,12),(0x1d575b,0,47),(0x9812d,0,56),(8305,1,1),(15932,1,2),(15931,1,3),(15677,1,4),(16086,1,5),(16036,1,6),(16408,1,7),(15559,1,8),(17012,1,9),(15968,1,10),(15959,1,11),(16672,1,12),(8106,2,2),(16254,2,3),(16369,2,4),(16219,2,5),(16216,2,6),(16084,2,7),(16288,2,8),(15782,2,9),(16202,2,10),(16173,2,11),(15942,2,12),(8110,3,3),(16412,3,4),(16089,3,5),(16253,3,6),(16105,3,7),(16345,3,8),(15665,3,9),(16298,3,10),(16135,3,11),(15997,3,12),(0x3a947,3,25),(0x278e01,3,35),(0xba83d,3,46),(97609,3,47),(0x3633c9,3,54),(0x60839b,3,56),(8304,4,4),(16328,4,5),(16341,4,6),(16003,4,7),(16368,4,8),(15374,4,9),(16195,4,10),(16216,4,11),(15633,4,12),(7927,5,5),(16168,5,6),(16171,5,7),(16402,5,8),(15770,5,9),(16386,5,10),(16085,5,11),(16247,5,12),(8153,6,6),(16286,6,7),(15881,6,8),(15926,6,9),(16170,6,10),(15973,6,11),(16216,6,12),(0xce49e,6,54),(8230,7,7),(15395,7,8),(16555,7,9),(16070,7,10),(15811,7,11),(16606,7,12),(8752,8,8),(15420,8,9),(16134,8,10),(16895,8,11),(15031,8,12),(8744,9,9),(16087,9,10),(15860,9,11),(17141,9,12),(8009,10,10),(16209,10,11),(15892,10,12),(8236,11,11),(15793,11,12),(8378,12,12),(0xe144e,12,51),(0x54a4b,13,43),(0xae4cd,17,36),(14863,17,44),(61522,18,25),(10739,18,36),(0x1bcb4,21,55),(78148,23,35),(29272,23,47),(0xa40bf,24,35),(82449,24,43),(0x23232,24,52),(0x4d04c,25,43),(84730,25,46),(0xc62cf,25,50),(98958,25,53),(71965,28,36),(28541,29,29),(78219,29,36),(66195,29,46),(0x48748,29,52),(0x64fb1,31,52),(0x7eeb4,32,36),(0x30da6,32,44),(0x556fa,33,55),(0x607ed,34,36),(0x125b6a,34,43),(0xa7bc0,34,44),(0xecb1a,35,44),(0x1eff8f,35,51),(0x8b70e,35,54),(0x1949d9,35,55),(0x2bff1,36,50),(0x523ce,36,54),(0x840be,36,55),(0x93412,43,54),(0x677cd,43,55),(0x51d76,44,46),(0x4266d,44,47),(0x1ca03,44,50),(81384,44,52),(0x25753,45,55),(0x6c96f,46,47),(0x9f451,46,48),(0x53165,46,49),(0x7b846,46,53),(0x1884c7,46,54),(0x13ed92,46,56),(0x5dda8,47,51),(0x51642,47,53),(35158,47,54),(0x3c499,47,55),(85281,49,51),(0x22dec,49,56),(0x147879,50,51),(0x6b791,50,54),(0x147aad,50,55),(0x8f25c,50,56),(24971,51,51),(0x8c12b,51,53),(0x5b46e,52,54),(0x5590b,52,55),(0x2ace1,53,54),(0xf4997,53,55),(0x71407,53,56),(0xbbbbe,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(55676,![4,-4,-3,0,3,-1,-4,3,0,1,0,0,0]),(498,![5,15,-10,-15,-30,-7,-28,-19,40,32,-4,27,-7]),(982,![8,-9,-1,14,-11,40,2,-3,-22,16,-26,11,-31]),(836,![8,25,-10,-11,-20,-6,0,19,-39,40,-5,-16,34])]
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
theorem conclusion : AffineWireTree.Solves t18229 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18229

namespace W113Vega13.C00.N18231
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18231
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18231.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x8f0465f362698,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x109cb55a04108,0x1001010121100,[.raw 2 0x1f7775f 8 0x135020130022404]⟩,⟨2,0x921e0c15437f8,0x1000110121100,[.raw 2 0x1fd775f 8 0x135022404013002]⟩,⟨2,0x47f639ee4db68,0x20110101100,[.raw 2 0x3fd775f 10 0x1360201340131013006]⟩,⟨2,0x2c1fe933562a8,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13802012c0209020306]⟩,⟨2,0xcabfb0922840,0x2010010000111,[.raw 2 0x3df7fd5 8 0x138020131020b04]⟩,⟨2,0x163caaa6a6598,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x6c4929471888,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x39064f5c028e0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x9a46eca78e08,0x1121001010011,[.raw 2 0x177ddf5 10 0x1340131013006013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18231.length) := [(0x26abdbdfc18fa8,3,22),(0x451938569c8050,3,25),(0x59d17e7544d30,3,26),(0xc19b987e13c30,3,30),(0xbf96396d87738,3,31),(0x372cbe29a00b90,3,32),(0x182f6b6623dc,3,38),(0xb04cbc033d600,3,45),(0x5b30cf5f0463b0,3,51),(0x346800f91fd4d4,3,53),(0x1b49fad4c0e69c,3,56),(0x3166a16476cb20,4,56),(0x5f4b3786dce70,7,14),(0x675ffedd8450,7,17),(0x1f56ab8d652788,7,49),(0x63ed70c293240,14,25),(0x99fa68c8b6470,14,35),(0x41ed5511e25a0,14,36),(0x479bd820cfd38,14,47),(0x96b7fe345b668,14,51),(0x381729a6e13b0,15,56),(0x3fd7660ccc9460,17,36),(0xe710bcba730e0,17,47),(0x7a525e5c0c198,22,51),(0x11805f7f2a8e4,23,54),(0x1209bcec7b0380,24,35),(0x1105f011c8808,24,44),(0x6e2f4fb875a8,25,43),(0x646b5523fae90,25,46),(0x11bb4512b4f3d8,25,53),(0x545ee34205d06,25,54),(0x6afa9b64994c0,25,56),(0xba63ab97a0d0,26,54),(0x6018e07b07d8,26,56),(0x63b963722b90,29,29),(0x758ff65acd090,31,35),(0xc79d56da4dd0,31,44),(0x14e25d7388730,31,47),(0xb268689882610,31,51),(0xa06caf4723fba,31,54),(0x11f0d1dfebbbe0,31,56),(0x1197797c7718e0,32,44),(0x8ae81996ee0c0,32,47),(0x403d4e7a7e68,32,51),(0xbb931a50cd00,33,56),(0x2dba7d2ebd3204,34,46),(0x1069015eea690,35,40),(0x3bb1f4de602208,35,43),(0x251f5112b10790,35,46),(0x391cbc0c361a28,35,51),(0x33f746fef89c18,35,53),(0x1987be6d639c9c,35,54),(0x601c99575749c4,36,46),(0x41600490e9d7f8,36,56),(0x284fecfd29b0,39,44),(0xf2c4fc8be4da,39,46),(0x49ba1c1c6a68,39,48),(0x11376474d2624,43,51),(0xcfad89ed0a21d,44,54),(0x1574f6d478e60,45,45),(0xa908c63736164,45,51),(0x6c086e7ed5dac,45,53),(0x18fe93ec35bd48,45,56),(0x1b1b10bb92656,46,46),(0x39084c7ab93c2,46,47),(0x605800f951128,46,51),(0x652c075f6a313,46,54),(0x17bab50ddf5b12,46,55),(0x1a1af4d06a8fc,47,53),(0x84d8c5d9e6166,47,54),(0x606bae69572e0,48,55),(0x166e5f7eafc78,49,53),(0x44afef0e23ec94,51,53),(0x3ae172e254751,51,54),(0x569377aa5cf4c,53,53),(0xdccf16d266c61,53,54),(0x22766d45a324b0,53,56),(0x1e626261724270,54,54),(0x7de0a58dfc602,54,56),(0x87f343775e23c,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t18231 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18231

namespace W113Vega13.C00.N18233
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18233
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18233.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3cedd,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,59328,0x1020110101100,[.raw 2 0x1fd775f 10 0x1360134013106013002]⟩,⟨2,75404,0x1001010121100,[.raw 2 0x1f7775f 8 0x135020130022404]⟩,⟨2,0x23ed0,0x20110101100,[.raw 2 0x3fd775f 10 0x1360201340131013006]⟩,⟨2,36513,0x1121001010011,[.raw 2 0x177ddf5 10 0x1340131013006013602]⟩,⟨2,76529,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x187b5,0x1000110121100,[.raw 2 0x1fd775f 8 0x135022404013002]⟩,⟨2,23213,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,44896,0x2110010001111,[.raw 2 0x35f7f55 8 0x134020304013702]⟩,⟨2,81676,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,54441,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,51007,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18233.length) := [(2665,0,0),(5782,0,1),(5853,0,2),(5472,0,3),(5566,0,4),(5436,0,5),(5452,0,6),(5104,0,7),(5357,0,8),(5263,0,9),(5099,0,10),(5764,0,11),(5506,0,12),(2446,1,1),(5069,1,2),(5218,1,3),(5802,1,4),(5188,1,5),(5126,1,6),(5626,1,7),(5451,1,8),(5665,1,9),(5541,1,10),(5488,1,11),(5706,1,12),(2743,2,2),(5250,2,3),(6089,2,4),(5158,2,5),(4899,2,6),(5315,2,7),(5350,2,8),(5439,2,9),(5114,2,10),(5979,2,11),(5995,2,12),(2794,3,3),(5345,3,4),(5529,3,5),(5393,3,6),(5618,3,7),(5477,3,8),(5516,3,9),(5534,3,10),(5199,3,11),(5436,3,12),(0xa4eb5,3,32),(0x817ff,3,35),(0x2c443,3,43),(0x11d0f7,3,44),(0x1a0973,3,45),(0x20259e,3,52),(0x2baa55,3,53),(0x485c5,3,54),(3013,4,4),(5227,4,5),(5096,4,6),(4800,4,7),(5257,4,8),(5122,4,9),(4729,4,10),(6392,4,11),(5912,4,12),(2762,5,5),(5462,5,6),(5715,5,7),(5512,5,8),(5571,5,9),(5695,5,10),(5094,5,11),(5325,5,12),(2810,6,6),(5910,6,7),(5559,6,8),(5685,6,9),(6001,6,10),(4818,6,11),(5156,6,12),(0x1bf9d,6,47),(2846,7,7),(5493,7,8),(5452,7,9),(5783,7,10),(4832,7,11),(4942,7,12),(8199,7,43),(2737,8,8),(5461,8,9),(5576,8,10),(5255,8,11),(5261,8,12),(2696,9,9),(5546,9,10),(5221,9,11),(5186,9,12),(2974,10,10),(4615,10,11),(4839,10,12),(3288,11,11),(6202,11,12),(2919,12,12),(89606,13,43),(80522,13,52),(0x396c2,13,57),(0xeee9c,17,36),(35913,22,51),(0xc877d,24,35),(0x1ea71,24,36),(0x1c58c,25,43),(74446,25,51),(0x4189a,25,53),(52712,25,57),(0xcda84,31,35),(0x24fd6,32,36),(0x2d2c3,32,44),(0x3252d,32,47),(0x48b18,32,51),(0x9b110,33,36),(0x40482,33,51),(0x5a839,34,44),(0x266c5,34,45),(0x61c05,35,44),(0x1a52a4,35,47),(0x67a24,35,51),(0x955d4,35,53),(0x14d8a9,35,54),(0x26c399,35,57),(0x40210,36,44),(0x1835ff,36,47),(0x134d8a,36,50),(0x17c593,36,54),(0x24ec81,36,57),(4365,38,52),(23131,39,47),(58487,43,51),(0x3886f,43,53),(0x569e0,44,44),(0x20624,44,47),(0x1f0c5,44,52),(0x3fdcb,44,54),(0x4659b,45,47),(0xd45e2,45,52),(89001,45,53),(0x862df,45,54),(0x22076,46,51),(0x36467,46,54),(0x84228,46,55),(0x2efd6,47,47),(0x75b1e,47,51),(0x3b7b8,47,54),(89015,47,55),(0xff9e0,47,57),(0xcc751,50,51),(0x618cb,51,53),(98578,51,54),(6207,51,55),(0x55379,51,57),(0x2f4e9,52,52),(0x81b8a,52,53),(69058,53,53),(0x29020,53,57),(0x81e1b,54,54),(0x8ac37,54,57),(0x205b3,55,56),(0x74107,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(35290,![0,1,-2,-1,-3,2,-4,-3,2,4,0,2,-2]),(164,![22,-40,-29,-11,18,-13,-21,20,3,17,13,-4,17]),(284,![11,4,21,-6,31,-11,-21,-22,-7,-9,-28,40,25]),(19853,![0,3,-1,0,-2,-2,-1,1,3,-1,0,-1,4]),(3866,![10,18,0,-40,2,-20,10,0,-7,0,14,5,-13])]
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
theorem conclusion : AffineWireTree.Solves t18233 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18233

namespace W113Vega13.C00.N18234
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18234
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18234.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x35a5850d5ad0df2a,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x448daf5c5fe50a6,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013802]⟩,⟨2,0x1145b20d8c37d95e,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13402013802]⟩,⟨2,0x14c3644f3ca733ba,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0xde7813fe42f659a,0x2110010001111,[.raw 2 0x35f7f55 8 0x134020304013702]⟩,⟨2,0x1127b993c22d2c4,0x1001010121100,[.raw 2 0x1f7775f 8 0x135020130022404]⟩,⟨2,0x75fc628f736d8a0,0x20110101100,[.raw 2 0x3fd775f 10 0x1360201340131013006]⟩,⟨2,0x136039e96bc275f8,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404013502]⟩,⟨2,0x347ab4e0fab3be,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x166194fd3e1c0626,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18234.length) := [(0x6e34d86195de7386,0,52),(0xc15129c2424eba2e,0,53),(0xb051eb32099488e6,0,57),(0x19f452948cd50a80,3,3),(0x606a749884df1a04,3,32),(0x2c12a470b4cfefd58,3,35),(0x68fd5f5d3542e4f8,3,43),(0xd3593013e45c1caa,3,52),(0x19b449fc0a173ae46,3,53),(0x4dd9917cf5267bba,14,52),(0x7c33802a95edfd6,14,57),(0xdba6304ce6c52f2,15,54),(0x41bae98b70ae6c30,17,35),(0xb00c39200c3ecfc,17,47),(0x19a9c8c0609194d2,18,52),(0x383331e5bfe183b2,22,51),(0x1938707bb068cd86,22,54),(0x3ad52558dfd2164,24,35),(0xf6abb0a1311b94c,24,36),(0xe138d634d1b7cae,25,43),(0xc98601aea40cb26,25,50),(0x5127a82667493398,25,53),(0x15b1511017385ec0,26,43),(0x26d48099a7b4b1a,26,54),(0xba35870ca9062fc,28,54),(0x91f47cecadd9e5c,29,34),(0x2434f63ea90edb0,29,40),(0x1b6f7d95565c7c42,29,43),(0x533814d31f7dbc60,29,57),(0x243ccc2db202e92,30,54),(0x55da255a8817afe2,31,52),(0x10862f1a2a684f0c,31,54),(0x7fd85c598b43f32,31,57),(0x4912143b69cad06e,32,47),(0x1a0dab132e7b6268,32,51),(0x2adb6d24aed3ecd0,32,54),(0x473e7ffa1e112bb4,33,35),(0x1a52f47214f2ef62,33,45),(0x75f5978611e6a722,33,51),(0x4b0b87879eaf197e,33,57),(0x59d2010a99f9cf92,34,46),(0x334f96470258f7f2,34,50),(0x7b61850b69aa7356,34,51),(0xeb368431ea19c054,35,46),(0x1ff53c3796151016,35,50),(0x770ffa9d7e3c710,35,53),(0x19d1aa093472b58c,35,54),(0x12391d3f4be13f49c,36,36),(0x19a5e701d648daa54,36,43),(0x96e5b9ea791f1c84,36,45),(0x16a9a831d27cbb268,36,53),(0x18c80f8994fdbac,39,46),(0x1609511c188e2a,40,40),(0x2ad737704030856,40,46),(0x68725cb6a87d334,40,50),(0x33a27d87054aa8,40,52),(0x7215761545a76e,40,54),(0x8fde785697ef464f,43,43),(0x5edf94d17157fc59,43,46),(0x2ee7ad8917b73a4f,44,44),(0x1d73e658376ee4ff,44,47),(0xa7f4c56e9fafe275,44,57),(0x19bbccc7aaf8a520,45,45),(0x735efa7608dafe8f,45,53),(0x823cbe3318128419,45,54),(0x6cb86264f8e55eb8,45,57),(0x1e9e6e9bc15626dc,46,46),(0x1beafea3ba6aab68,46,48),(0xcedcf4e3a7635296,46,50),(0x2ccbb4f29e7c46ae,46,54),(0x12d13e533a88ca39,46,55),(0x225c36936cd72fe9,47,47),(0xa2b364268ab86b16,47,51),(0x2665a3d29ed8f2de,47,55),(0x185c01a1cf5aedfd,50,51),(0x449a0de886dc80ec,50,52),(0x249639f72b56a7fdb,50,57),(0x23688fb48eb2db18,51,54),(0x976b9c2296ad0f54,51,55),(0x54794f6cad744dac,52,52),(0x119c12377cfe6dce6,52,53),(0xa19a53e409e28713,53,54)]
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
theorem conclusion : AffineWireTree.Solves t18234 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18234

namespace W113Vega13.C00.N18237
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18237
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18237.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x909dd135a116b65242,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020135020404]⟩,⟨2,0x257606a70fcb929ea8,0x110101000021,[.raw 2 0x35ddffd 8 0x13502012f020404]⟩,⟨2,0x93faa300c01212ca18,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x705f95123dc15b31ee,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x16c45762db5a4cf218,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0x9be6abf6bf2b1866,0x110101010021,[.raw 2 0x35dddfd 8 0x135020404012f02]⟩,⟨2,0x85ea5283b18226972,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x12cdb7bf284b0e4a20,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x12d2954713dc167e74,0x1200110101100,[.raw 2 0x1fd775f 6 0x13302013002]⟩,⟨2,0x781148c811374e0728,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1b7309902490ab17ce,0x211001010011,[.raw 2 0x3d7ddf5 6 0x13002013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18237.length) := [(0x15421abf59ca691a75c,3,21),(0x263a7064601f93d4678,3,22),(0xdd35f9faa9d82a4e48,3,26),(0x1f35cf6e45d39568d8,3,33),(0x24880a9aeea28ef5a0c,3,35),(0x6ca4561ee98118996c,3,45),(0x89622b84859979baca,3,52),(0x90cae15e8b9cf1642c,13,43),(0x59bbe0c27113387e7a,13,50),(0x10cbd427417e6562c4e,13,52),(0xf5b7cb6503b935c1f4,14,34),(0xc6a8b000132e9d82a6,14,53),(0x2d1cd36a53f132c2ca,15,44),(0x17a9600aaa39717cda,15,46),(0x11974332d6832dfc6c,15,55),(0xce28ce7348b3e535a,16,52),(0x19770464724593e6de,17,51),(0x7fd64fac979c88f14,18,35),(0x3216f4fbd5ffe169a0,18,47),(0x127e07a2c070dad8c0c,18,48),(0x65ec521136b132a468,18,49),(0x7522a66ef74904c93a,19,53),(0x2b311f369e11adfece,20,53),(0xa8b4e7f23cd5898f06,21,55),(0xdb7616e397a1cb72be,23,53),(0x3d3d35372d104aa618,24,24),(0x14cd17f1c78b00191c,24,40),(0x10cf133298cde672098,24,50),(0x1ec3c1fe93403bb2280,24,55),(0x5887893688db92892,25,38),(0x192621d582af2a26c68,25,43),(0xb3060591950efe2966,25,50),(0x17cbdc8466031e88ce0,26,35),(0x91f03bcb1dc2bae6e,26,52),(0x1c0a0b2a394b488aac,26,53),(0x957381c0b75056ec0,27,53),(0x7cf357e62bb49940ce,27,55),(0x457d6740a87dc84822,29,55),(0xc2db117c7b5bf6734c,31,35),(0x1680bab29ac43995280,31,52),(0x4d2529e0e1d463e0ec,31,53),(0x1cb648d6e1c17793898,32,35),(0x2969c68c2dfc3b1cef8,32,36),(0x4bd29c3594e2d044,32,40),(0x201f2486c17f17edde,32,51),(0xdc20ce1e9e812b76b8,32,55),(0x1c096788c424bb87c8,33,53),(0x1024dd741a00d020df2,33,55),(0xf24290677f27fda88,34,40),(0x2e965953a77d002236c,34,43),(0x41eee7244faed95f366,34,44),(0x51750d56f8dc058ac,34,45),(0x2364310f1715a10711c,34,46),(0x5846a6a9c28d489b212,34,50),(0x2dc8d4cdd39341bf540,35,35),(0x225e87953ac7c328c4,35,40),(0x24af9d378d5130246b4,35,47),(0x581710737d766f99682,35,51),(0x25a800cbfa7737b2e60,35,54),(0x3f3e3d5ca9524f98a0,36,40),(0x15756b5bf87863ef5d0,36,50),(0x288e4e378d4f9f333ca,36,52),(0x623f1953680ea2bc422,36,54),(0x42620db83084e5e40,39,53),(0x9e4b59464a43f7ec,40,40),(0xc428e2dd2dbfe845a,40,50),(0x2564cd515800c4ae95,40,54),(0xa73100514a70cab7c,40,55),(0x8386cf198253c85bf,41,53),(0x3be44bbd4138f4f64,42,53),(0x17d4471ba91f298c353,44,48),(0xbd534b33f4618f8014,46,55),(0x11808ef424f0e08aec0,47,51),(0x132168c31b5eb850ea5,48,48),(0x4224cf337b3ebab569d,49,51),(0x93065078ee3bc05d91,50,51),(0x2940a717db483dc33fa,50,55),(0x17d9ce4d72e30e32197,51,52),(0x127cd73b308d0d93983,52,52),(0x535cc57dd08dce9c66,54,54),(0x234cb8dc7c90318169e,54,55)]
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
theorem conclusion : AffineWireTree.Solves t18237 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18237

namespace W113Vega13.C00.N18242
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18242
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18242.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,2124,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x40bf8,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020139022204]⟩,⟨2,20640,0x1001010201110,[.raw 2 0x1f77f57 27 0x12f02053b143a05370f35142c012814220820041d041c06192817]⟩,⟨2,93432,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,52517,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,19809,0x110101000021,[.raw 2 0x35ddffd 8 0x13502012f020404]⟩,⟨2,0x270ec,0x120100111100,[.raw 2 0x37df55f 8 0x139022204012b02]⟩,⟨2,0x24c64,0x1200110101100,[.raw 2 0x1fd775f 6 0x13302013002]⟩,⟨2,2718,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x268f5,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,75003,0x110010001211,[.raw 2 0x35f7f75 10 0x13b0201320131012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18242.length) := [(14568,0,0),(28685,0,1),(28836,0,2),(28764,0,3),(28700,0,4),(29076,0,5),(28868,0,6),(29182,0,7),(29029,0,8),(29058,0,9),(28832,0,10),(29160,0,11),(28937,0,12),(14944,1,1),(29236,1,2),(28988,1,3),(29892,1,4),(28146,1,5),(28643,1,6),(28434,1,7),(29055,1,8),(28868,1,9),(28577,1,10),(29221,1,11),(29491,1,12),(0x12898e,1,59),(14521,2,2),(28996,2,3),(29221,2,4),(28774,2,5),(28878,2,6),(28778,2,7),(28987,2,8),(28784,2,9),(28943,2,10),(28916,2,11),(29086,2,12),(14731,3,3),(28993,3,4),(28837,3,5),(29524,3,6),(28686,3,7),(28642,3,8),(29254,3,9),(29299,3,10),(28700,3,11),(28702,3,12),(0x35533b,3,35),(0x38052b,3,49),(0x69fbc,3,51),(0x1d5c6b,3,59),(14933,4,4),(28188,4,5),(28671,4,6),(28459,4,7),(29054,4,8),(28861,4,9),(28565,4,10),(29241,4,11),(29449,4,12),(15038,5,5),(29048,5,6),(29366,5,7),(28960,5,8),(28299,5,9),(29645,5,10),(28005,5,11),(28424,5,12),(14876,6,6),(28805,6,7),(28542,6,8),(29437,6,9),(29475,6,10),(28637,6,11),(28498,6,12),(20006,6,47),(14676,7,7),(29106,7,8),(28986,7,9),(28867,7,10),(29081,7,11),(28826,7,12),(0x29ccf7,7,54),(0x293105,7,55),(0xdda7b,7,58),(14574,8,8),(28717,8,9),(28663,8,10),(29100,8,11),(29180,8,12),(15161,9,9),(28501,9,10),(29965,9,11),(28992,9,12),(14944,10,10),(27855,10,11),(28370,10,12),(15261,11,11),(29490,11,12),(26143,11,25),(14697,12,12),(0xae1f3,12,59),(72343,13,43),(0x1d2e9,13,51),(0x352dd,13,58),(0x79ee8,14,47),(0x2fb18,15,24),(0xae610,15,53),(0xd4225,15,59),(0x22b4e,16,24),(0x72714,16,44),(33948,17,56),(0x1e3a5,20,53),(0x70046,21,47),(0x2372d,21,53),(52966,22,53),(0x24792,23,47),(67721,24,30),(0x43c4c,24,32),(0x1baa82,24,35),(0x2f7c65,24,36),(0x562e0,24,47),(0x37607,24,49),(0x512d4,24,56),(0xe6bca,24,57),(0xfe905,25,34),(0x265c2,25,47),(0x27399,25,48),(0x28256,25,55),(0x4c571,25,57),(0x3478b,27,53),(89912,31,47),(0x8d9ed,31,53),(0x1af091,32,35),(0xafe00,32,53),(0xeb740,33,53),(0x25c39d,34,59),(0x926af9,35,36),(0x1c7ba0,35,44),(0x44352,35,57),(0x350ca,35,58),(0x3374f0,35,59),(0x6f94b,36,44),(14700,39,58),(23153,40,46),(44817,40,58),(48944,43,47),(0x1a660,43,51),(0x2eb7a,44,49),(0x600cc,44,56),(0x176637,44,57),(0x58398,46,47),(0x33611,46,49),(55108,46,56),(0x1d507,47,47),(0x5aee0,47,51),(0xcbf85,47,58),(98960,49,49),(0xc1298,49,51),(67760,50,53),(0x57577,51,55),(0x8610a,51,58),(0xa8c47,53,58),(0xc0001,56,57),(0x250324,57,59),(0x80651,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(493,![1,-26,-5,5,-26,37,14,8,-6,-20,33,-40,-23]),(35107,![1,-2,-1,1,-2,0,2,1,-1,4,-1,3,-1]),(289,![10,-25,-10,6,-25,-1,18,14,-8,40,-6,25,-10]),(0x1e39e,![1,-1,-1,0,-1,-2,1,1,-1,-1,2,0,4]),(380,![18,-19,-7,-40,-19,22,-40,31,23,-22,-23,16,11])]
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
theorem conclusion : AffineWireTree.Solves t18242 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18242

namespace W113Vega13.C00.N18243
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18243
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18243.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3ca66,0x120100111100,[.raw 2 0x37df55f 8 0x139022204012b02]⟩,⟨2,0x3edef,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,31756,0x1001010201110,[.raw 2 0x1f77f57 31 0x12f02323a05381437373514300f2e372c0428462206211a20041d0c19781b]⟩,⟨2,53461,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,584,0x110101000021,[.raw 2 0x35ddffd 8 0x13502012f020404]⟩,⟨2,0x1a20f,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020139022204]⟩,⟨2,0x1e7d7,0x112001010011,[.raw 2 0x35fddf5 10 0x13002013b0136013306]⟩,⟨2,31742,0x1100120101100,[.raw 2 0x17df75f 6 0x13302013802]⟩,⟨2,7972,0x110101011200,[.raw 2 0x35ddd7f 21 0x139021e3b1e3a1e341e2f3c2e012a0a1a0c127311]⟩,⟨2,0x1a146,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,29813,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18243.length) := [(7120,0,0),(13987,0,1),(13118,0,2),(14551,0,3),(13542,0,4),(13545,0,5),(13842,0,6),(13907,0,7),(13534,0,8),(14230,0,9),(13717,0,10),(14106,0,11),(14464,0,12),(6894,1,1),(13825,1,2),(13938,1,3),(14319,1,4),(14085,1,5),(13367,1,6),(13616,1,7),(13716,1,8),(13395,1,9),(13906,1,10),(13887,1,11),(13489,1,12),(7565,2,2),(13219,2,3),(14644,2,4),(14339,2,5),(13539,2,6),(13341,2,7),(13853,2,8),(12782,2,9),(13961,2,10),(13616,2,11),(12478,2,12),(7720,3,3),(13615,3,4),(14172,3,5),(13478,3,6),(13362,3,7),(13240,3,8),(13407,3,9),(14340,3,10),(13847,3,11),(14027,3,12),(0x783be,3,32),(0x4b3a2,3,34),(0x656acf,3,35),(0x358aa,3,44),(0xb7697,3,55),(0x4aba60,3,57),(0x29db73,3,58),(0x16d281,3,59),(7317,4,4),(13667,4,5),(13466,4,6),(13615,4,7),(13674,4,8),(13224,4,9),(13561,4,10),(14240,4,11),(13052,4,12),(7073,5,5),(13949,5,6),(13299,5,7),(13378,5,8),(13339,5,9),(14034,5,10),(13694,5,11),(13457,5,12),(6976,6,6),(13881,6,7),(14067,6,8),(13930,6,9),(13956,6,10),(13339,6,11),(13884,6,12),(0x1c3ed,6,51),(7160,7,7),(14246,7,8),(14455,7,9),(13450,7,10),(13853,7,11),(14263,7,12),(0x30c3b4,7,54),(7012,8,8),(14294,8,9),(13494,8,10),(13944,8,11),(14026,8,12),(7360,9,9),(13539,9,10),(13654,9,11),(14708,9,12),(0x3ad20,9,25),(7032,10,10),(13671,10,11),(13681,10,12),(7013,11,11),(13754,11,12),(0x5e202,11,25),(0x149fd0,11,58),(7500,12,12),(61215,13,58),(0xf8010,14,53),(0x4df48,15,44),(95386,17,53),(627,18,35),(0x35a9c,18,56),(0x461e1,22,51),(0x35285,23,47),(78250,24,25),(24622,24,36),(0x58a34,24,51),(0xaea93,24,53),(38480,25,29),(21391,25,34),(878,25,38),(0x1b225,25,54),(0x2ace9,25,55),(77568,25,57),(0xd289a,26,51),(0x46923,29,53),(31346,30,51),(0x3cd53,31,51),(0x38c28,31,53),(0xb882e,32,51),(0x4ee33,33,51),(0x43c4e,33,53),(25467,34,44),(0x6df6f,35,35),(0x3514e8,35,46),(0x17d261,35,49),(0x564de,35,54),(0x208ba3,35,57),(0x73c15,35,58),(0xe7f43,36,46),(10781,38,58),(2289,40,45),(0xebc88,43,47),(7075,43,54),(0xb4da2,43,58),(0x5a681,44,53),(0xd8293,45,58),(0x96076,46,47),(0x5b105,46,49),(0xaacd9,46,56),(0x98474,46,57),(0x415ee,47,49),(0x77e51,47,51),(0x2aa84,47,53),(0x1191e2,47,54),(0x47076,47,58),(0x2b3e3,47,59),(20630,48,53),(0x6d77c,49,51),(54936,51,54),(0x2203f,51,58),(0x24bbe,52,57),(0x98d22,53,54),(0x6863a,54,58),(0x71f77,55,56),(0x16c8fc,56,57),(39626,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(506,![5,27,8,-1,37,-13,-24,-2,-11,-8,-17,40,-1]),(345,![29,-40,-14,-11,36,17,-39,15,22,-28,25,-14,-32]),(1325,![29,-7,-40,23,-6,-18,-8,20,4,21,-1,11,27]),(953,![10,9,-2,40,-5,17,-4,-22,-20,-18,15,-2,-2]),(1909,![6,-3,-5,1,-12,21,-5,-16,19,-9,-2,-40,-5]),(1218,![2,0,-27,0,-33,-5,18,2,0,30,-9,-3,40])]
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
theorem conclusion : AffineWireTree.Solves t18243 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18243

namespace W113Vega13.C00.N18245
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18245.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,13983,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,69105,0x110101000021,[.raw 2 0x35ddffd 8 0x13502012f020404]⟩,⟨2,0x2da67,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,65901,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x31fb4,0x120100111100,[.raw 2 0x37df55f 8 0x139022204012b02]⟩,⟨2,0x292d1,0x110201000110,[.raw 2 0x35fdfd7 10 0x13b0201380137013306]⟩,⟨2,92014,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020139022204]⟩,⟨2,54357,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,26422,0x1110010000211,[.raw 2 0x15f7ff5 10 0x1340201360131012c06]⟩,⟨2,46716,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,62291,0x1100120101100,[.raw 2 0x17df75f 6 0x13302013802]⟩,⟨2,8846,0x211001010011,[.raw 2 0x3d7ddf5 6 0x13002013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18245.length) := [(10930,0,0),(20242,0,1),(20152,0,2),(20749,0,3),(21989,0,4),(21623,0,5),(21506,0,6),(21552,0,7),(21800,0,8),(21479,0,9),(21034,0,10),(21611,0,11),(22214,0,12),(10872,1,1),(21684,1,2),(21095,1,3),(22229,1,4),(21943,1,5),(22116,1,6),(20044,1,7),(21176,1,8),(20571,1,9),(20928,1,10),(21583,1,11),(21286,1,12),(10818,2,2),(21143,2,3),(22515,2,4),(22060,2,5),(22308,2,6),(19727,2,7),(21067,2,8),(20349,2,9),(20954,2,10),(21749,2,11),(21344,2,12),(0x442f0,2,53),(10569,3,3),(22448,3,4),(21922,3,5),(21992,3,6),(20304,3,7),(21284,3,8),(20642,3,9),(21039,3,10),(21780,3,11),(21713,3,12),(0x1a717f,3,34),(0x81293a,3,35),(68282,3,40),(0xee19e,3,44),(0xf9acb,3,50),(0x361e5,3,52),(0x1ffa2e,3,57),(10280,4,4),(20657,4,5),(20587,4,6),(21922,4,7),(20484,4,8),(21194,4,9),(22189,4,10),(21278,4,11),(20843,4,12),(10450,5,5),(20901,5,6),(21787,5,7),(21004,5,8),(21514,5,9),(21805,5,10),(21158,5,11),(20898,5,12),(10419,6,6),(21754,6,7),(20976,6,8),(21451,6,9),(21772,6,10),(21095,6,11),(20800,6,12),(10772,7,7),(22326,7,8),(21888,7,9),(20750,7,10),(21481,7,11),(22183,7,12),(29697,7,24),(10947,8,8),(22317,8,9),(21482,8,10),(20953,8,11),(21143,8,12),(11104,9,9),(20921,9,10),(21140,9,11),(21627,9,12),(10516,10,10),(21657,10,11),(21812,10,12),(0x68440,10,51),(10717,11,11),(21343,11,12),(10716,12,12),(0x1f49e9,12,51),(0x389c2,13,52),(0x1c2fe,13,59),(32978,14,47),(0x377dc,14,53),(0x4dd54,15,46),(69155,16,46),(0x1a086,22,51),(0x12d8b9,24,35),(0x18a64,24,36),(1277,24,40),(45853,24,51),(0x20145,24,54),(6333,25,40),(38776,32,35),(0x7a726,34,35),(0x25d6f4,34,36),(0x224390,34,44),(0xdbf10,34,45),(0x202599,34,57),(0xbde70,35,35),(0x8f033,35,36),(0x21906f,35,46),(0x74763,35,47),(0xc5874,35,51),(0x195f3a,35,54),(17839,35,57),(0x1c6409,36,51),(0xcb68b,36,54),(0x22bf7f,36,57),(0x7fe16,36,58),(7024,40,55),(0x51e50,43,43),(0xe8543,43,47),(0xa2a47,43,54),(0x629c2,44,53),(92413,44,58),(0x7bfd1,45,53),(0x22bc6,45,59),(0x567dc,46,49),(0xff5ae,47,51),(0x80c4d,47,53),(0x79743,47,54),(0x54e9c,47,59),(0x40bcd,48,52),(45004,49,51),(69089,49,58),(0x74ce7,50,51),(0xc9872,50,53),(0x9ef6f,51,54),(0xb3aad,51,55),(0x244ddc,51,57),(54073,52,52),(0x426fb,52,54),(0x3a26e,53,54),(0x98cb9,53,57),(0x6f30c,53,59),(0x23801,54,55),(0x79bc5,55,56),(0x1cec03,56,57),(0x2d5ab,56,59),(0x4b9e8,57,57),(0x3c697,57,58),(0x3cbfe,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1a30c,![0,1,1,0,2,-3,-1,1,0,2,-2,4,-1]),(65247,![0,1,-1,3,-2,-1,4,-1,-1,2,-3,0,3]),(1276,![29,-31,-40,-19,-15,-6,-9,37,26,34,-4,-7,14]),(483,![40,-17,-10,16,24,-6,-10,3,-30,-30,18,24,28]),(571,![23,25,30,28,-40,-26,-28,32,-17,12,24,-11,-20])]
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
theorem conclusion : AffineWireTree.Solves t18245 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18245

namespace W113Vega13.C00.N18246
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18246
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18246.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1cc0d,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020139022204]⟩,⟨2,66209,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x2116f,0x120100111100,[.raw 2 0x37df55f 8 0x139022204012b02]⟩,⟨2,0x1c1a2,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,12693,0x1001010111102,[.raw 2 0x1f7755f 8 0x13b020204013502]⟩,⟨2,18872,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,98548,0x110101002110,[.raw 2 0x35ddfd7 10 0x1390135012f06013b02]⟩,⟨2,82177,0x110101012001,[.raw 2 0x35dddfd 10 0x13b0139013506012f02]⟩,⟨2,88406,0x110101000112,[.raw 2 0x35ddfd7 8 0x135020204013b02]⟩,⟨2,86934,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,76272,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,4714,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,57483,0x1200110101100,[.raw 2 0x1fd775f 6 0x13302013002]⟩,⟨2,39279,0x1100120101100,[.raw 2 0x17df75f 6 0x13302013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18246.length) := [(24172,0,0),(48165,0,1),(48016,0,2),(48211,0,3),(48187,0,4),(47786,0,5),(47793,0,6),(48054,0,7),(47967,0,8),(48091,0,9),(48013,0,10),(48376,0,11),(47906,0,12),(24541,1,1),(48179,1,2),(48142,1,3),(49108,1,4),(47855,1,5),(47378,1,6),(47213,1,7),(48190,1,8),(47946,1,9),(46964,1,10),(48869,1,11),(48235,1,12),(0x19a0d6,1,57),(24949,2,2),(47021,2,3),(48139,2,4),(47440,2,5),(46804,2,6),(49084,2,7),(47395,2,8),(47998,2,9),(48748,2,10),(48811,2,11),(46529,2,12),(0x3ee7f,2,53),(24522,3,3),(48120,3,4),(48509,3,5),(48365,3,6),(47247,3,7),(48244,3,8),(47907,3,9),(47645,3,10),(47774,3,11),(48652,3,12),(24511,4,4),(47917,4,5),(47381,4,6),(47203,4,7),(48194,4,8),(47963,4,9),(46937,4,10),(48880,4,11),(48202,4,12),(24891,5,5),(48442,5,6),(46900,5,7),(48006,5,8),(46927,5,9),(48298,5,10),(46787,5,11),(47811,5,12),(24672,6,6),(47848,6,7),(48501,6,8),(48171,6,9),(48096,6,10),(47059,6,11),(49050,6,12),(24968,7,7),(47601,7,8),(48772,7,9),(49266,7,10),(48363,7,11),(47283,7,12),(3623,7,24),(9835,7,50),(0x72832,7,55),(24204,8,8),(48220,8,9),(47425,8,10),(47948,8,11),(48870,8,12),(24476,9,9),(47795,9,10),(48640,9,11),(48649,9,12),(0x6f58a,9,53),(24866,10,10),(47341,10,11),(46864,10,12),(0x11bfe2,10,51),(24762,11,11),(47955,11,12),(24928,12,12),(0x171b2b,12,51),(19180,13,48),(0x29bfc,13,52),(0x5acd8,15,54),(56266,16,54),(19515,17,56),(9667,20,53),(0x93118,21,53),(0x76651,24,24),(143,24,32),(0x1b5696,24,35),(26048,24,45),(0xc4d47,24,53),(0x2bef9,24,56),(39732,25,57),(92699,29,53),(0x40fb9,30,57),(0x290dc,31,57),(0x4eb90,32,35),(0x3cc54,32,53),(80373,32,54),(0x1de5de,34,36),(0x2058ee,34,44),(0x248b0e,34,45),(0x127027,34,51),(0x997b6,34,59),(0x2e68a3,35,36),(0xc3c8a,35,46),(0x2e4817,35,47),(0x4fee8,35,54),(0x1c8290,35,57),(0x2c21e7,35,59),(28692,36,38),(0x1a9b91,36,51),(0x143c2f,36,57),(21677,38,46),(11491,38,54),(7736,39,46),(41584,39,47),(17460,39,53),(40516,43,47),(0xc8b81,44,47),(0x4f6e0,44,48),(53274,44,49),(0x18ddf7,44,53),(0x18ef58,44,57),(0x9436b,44,58),(0x2fdfa,45,47),(0x87a70,45,50),(0x2af2a,45,52),(95295,45,57),(0x1f305,46,57),(0xca9cf,47,47),(0xc406f,47,50),(0xce788,47,53),(0x82b87,50,51),(0x87304,51,57),(91347,51,59),(0x1e2b3,52,58),(0xb8267,53,54),(0xae593,53,56),(46135,54,54),(0x2ae99,54,56),(3342,55,56),(0x37659,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(585,![7,32,12,-3,32,-27,-25,-9,4,12,-34,40,7]),(1226,![23,-4,-13,40,-4,-4,-12,3,-11,3,11,10,-8]),(13696,![0,2,2,0,2,4,-2,-3,-1,-4,0,-1,-3]),(828,![0,17,17,2,17,40,-25,-31,-12,-38,2,-8,-34]),(35,![2,-9,40,-23,-9,-19,-21,38,-17,5,28,13,-35])]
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
theorem conclusion : AffineWireTree.Solves t18246 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18246

namespace W113Vega13.C00.N18250
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18250
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18250.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x505e20680443f8c863fc,0x11021000011,[.raw 2 0x3d7dff5 8 0x13c020133020404]⟩,⟨2,0x1c4753b8838ae9732528,0x11012000011,[.raw 2 0x3d77ff5 12 0x13c02013b0131012c020c08]⟩,⟨2,0x2f3756087ed940d7980a,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0xe3750b07c8aa83c6a36,0x1001010201110,[.raw 2 0x1f77f57 27 0x12f02053b143a05370f35142c012814220820041d041c06192817]⟩,⟨2,0x4bdb66c547536468914,0x1011010000211,[.raw 2 0x1d77ff5 10 0x13202013b0131012c06]⟩,⟨2,0x304f29d92e51cd2f10a,0x1011010001211,[.raw 2 0x1d77f75 10 0x13b0132013106012c02]⟩,⟨2,0x199c8f32196068ad5b2,0x11012001011,[.raw 2 0x3d77f75 12 0x13c013b013106012c020c04]⟩,⟨2,0x1057344277acc52a45be,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x1b0ab427868759a2a1f8,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x13b8c0aebe9ba46f89e,0x110201001011,[.raw 2 0x35fdf75 26 0x13b0135013106193a193964327d2c042901260a1d641801fa11]⟩,⟨2,0x1101de365d0804a9f336,0x110101000021,[.raw 2 0x35ddffd 8 0x13502012f020404]⟩,⟨2,0x520b759915144163098,0x111012001011,[.raw 2 0x3577f75 18 0x13c013b0133013101300a013a0131012c06]⟩,⟨2,0x7b322261ac42c8a770e,0x211001010011,[.raw 2 0x3d7ddf5 6 0x13002013302]⟩,⟨2,0x1b48f3f7aa53c1f7e0e,0x1001210110100,[.raw 2 0x1f775df 26 0x193a193964327d2c042901260a1d641801fa11013b0135013106]⟩,⟨2,0x40553122ac89c382852e,0x1200110101100,[.raw 2 0x1fd775f 6 0x13302013002]⟩,⟨2,0x825eb0b2054306d95d4,0x1100210101100,[.raw 2 0x17f775f 21 0x133020a3a053805360f31052e0a240220081d1411]⟩,⟨2,0x1d5d269a1c22f09255ee,0x110101210100,[.raw 2 0x35ddddf 28 0x323a32327d2c0329022632225020141d0a1501fa13013b0139013106]⟩,⟨2,0xb7221d7c858cec1cc74,0x120101000011,[.raw 2 0x37ddff5 25 0x13502053c143b193a1931143001261423142202200a181e15]⟩,⟨2,0x1b1b667b821bce0d3f84,0x1010010000112,[.raw 2 0x1df7fd7 23 0x13a02053c0f3b05390a310a2c021d021c021804120f13]⟩,⟨2,0xef59661232b762d330c,0x100101111200,[.raw 2 0x37dd57f 10 0x13b0131012c06013202]⟩,⟨2,0x1ecd9fbc0901f9159dd8,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13902012a012901280127012614214620141a01af11]⟩,⟨2,0x14f4eab5922adc32ec0c,0x110010001211,[.raw 2 0x35f7f75 10 0x13b0201320131012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18250.length) := [(0x22d04154ec3c616837c,3,40),(0x263fcf6c0692ecefa930,13,14),(0x96f7bf23d609b1c5488,13,17),(0x12701b26ef9d5ec10494,13,18),(0x178afba5e769c5a58c14,13,33),(0x467bfb0bcc9c5db39054,14,53),(0x332b8a12c1a2e86997c,15,24),(0xd2c5fe1d5606c0a1fce4,15,51),(0xb37ae7b9c4472c36328,15,59),(0x4872943916d6457dde2a,16,58),(0xa810c0c816cda22ebb2,17,57),(0x1d24623da119f283318,20,59),(0x369f90d3b63e3edb6376,20,60),(0x24fdb39fae972306cd48,21,35),(0x629f8dba2bbb3982144a,21,49),(0xa0962388e9b6d69c4a32,21,58),(0x38f0f79709d2489db4e4,22,25),(0x147e309f8d39d8f78257e,22,51),(0x7a56ecce65c85cd73e78,22,59),(0xcfe4050ca1e8ba8adb0c,23,35),(0x40eb40b3dd5de6f63dc,24,24),(0x961c717fcc49c68f9dc,24,30),(0x21433b0b1c81d6c9c46,24,40),(0x786713dd9177b123d7c,24,41),(0x30112e8e2da3f2a4aa62,24,44),(0x1ebded5975e22a26c8fc,24,51),(0x403fa52f9f20b0de562e,24,57),(0x162108aee6e8bad267ac,25,50),(0xf04ed5636a25ba8599a,26,47),(0x81a7668f25e375cee3a,26,51),(0x7c7ebdfb385980ea9ae,26,57),(0x29190949f24d31e0b5ea,28,51),(0x1270f0645660ee754bbc,29,29),(0x8bd19b4efb5bd031a546,29,44),(0x5a55525fdbc89efffb78,29,53),(0x2b19a9b07c7b38dbd016,30,54),(0x744555c310b1c3ac7120,30,58),(0x32b612b49c725c86898e,30,60),(0x2cccace69de008b4c9be,31,48),(0x58da91c7c32de3e988f4,32,32),(0x2d6389d43c52137bafe,32,39),(0x514497fac69ba141e92,32,40),(0x467cccde18cc9af3afc8,32,49),(0xe8f08b25a40b5170847a,32,58),(0x17436c7d2015d894687e,32,60),(0x403d675cbcbe75edc75e,33,53),(0x27d8d2947a3958337cdc,33,58),(0xd365307b8a049323e7c,33,59),(0x7b6d3d17e7bbf338174,35,42),(0xc356dc8d74d989f6980,36,38),(0x185bb40d98e9d1241614,36,40),(0x64f1b391dc3d037dbaa,38,44),(0xad3fee2da1b739a45d8,38,59),(0x6a28adbe9045475acf,38,60),(0x18a025351a63c97749cb,39,44),(0x71ba8583e45541e351b,39,47),(0x1a44f8a641702892d77c,39,49),(0x6af26d2b85eab62a301,39,59),(0x2d28b50e105cd63fb72,39,60),(0x8e5d96b64753b8f6563,40,49),(0x268dba423f7d645ef3e,40,58),(0x11a396fffcd1ebcd3a65,40,60),(0x626e081a2bda76246ac,41,44),(0x9914bdf61f5ec8b8288,41,59),(0x7d86cdf337ab3ea5e15,42,47),(0x11a6a958af61b523b321,42,53),(0x3f7613ce8ff1655f09,42,59),(0x3a95717bb75dccd5b62,51,55),(0x4ea1d2c216e39b7aeca0,58,58),(0xcb0f83446a4195863ef7,60,60)]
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
theorem conclusion : AffineWireTree.Solves t18250 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18250

namespace W113Vega13.C00.N18251
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18251
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18251.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x7274b,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013c02]⟩,⟨2,97795,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f02013c0138013506]⟩,⟨2,61065,0x1001010201110,[.raw 2 0x1f77f57 27 0x12f02053b143a05370f35142c012814220820041d041c06192817]⟩,⟨2,47223,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x21b5e,0x2100100111100,[.raw 2 0x37df55f 6 0x13c02012b02]⟩,⟨2,35249,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x19084,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,27644,0x110010002111,[.raw 2 0x35f7fd5 6 0x13b02013102]⟩,⟨2,21604,0x110010001211,[.raw 2 0x35f7f75 10 0x13b0201320131012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18251.length) := [(14448,0,0),(28961,0,1),(28984,0,2),(28889,0,3),(28915,0,4),(28812,0,5),(29043,0,6),(28873,0,7),(28771,0,8),(28831,0,9),(28921,0,10),(28890,0,11),(29160,0,12),(14493,1,1),(28923,1,2),(28882,1,3),(28934,1,4),(28911,1,5),(28952,1,6),(28942,1,7),(28812,1,8),(28898,1,9),(28900,1,10),(28873,1,11),(28953,1,12),(14324,2,2),(28901,2,3),(28902,2,4),(29269,2,5),(28616,2,6),(29071,2,7),(29148,2,8),(29148,2,9),(28802,2,10),(28927,2,11),(28420,2,12),(14480,3,3),(28905,3,4),(28902,3,5),(28929,3,6),(28916,3,7),(28993,3,8),(28927,3,9),(28967,3,10),(28966,3,11),(28911,3,12),(0x38184,3,56),(14457,4,4),(28930,4,5),(28931,4,6),(28891,4,7),(28888,4,8),(28902,4,9),(28864,4,10),(28891,4,11),(28982,4,12),(0x8dcce,4,59),(14167,5,5),(29446,5,6),(28693,5,7),(28576,5,8),(28605,5,9),(29118,5,10),(28913,5,11),(29732,5,12),(14165,6,6),(29076,6,7),(29289,6,8),(29180,6,9),(28701,6,10),(28898,6,11),(27981,6,12),(68363,6,32),(0x2575aa,6,35),(0x4490df,6,47),(0x275314,6,49),(0xaa900,6,53),(14425,7,7),(28765,7,8),(28823,7,9),(29018,7,10),(28903,7,11),(29187,7,12),(0x636652,7,54),(14376,8,8),(28705,8,9),(29077,8,10),(28964,8,11),(29494,8,12),(14377,9,9),(29024,9,10),(28891,9,11),(29372,9,12),(14460,10,10),(28971,10,11),(28591,10,12),(14497,11,11),(28888,11,12),(0x1a62a2,11,44),(13719,12,12),(0x2e3cbf,12,59),(0x590d6,13,24),(87121,13,25),(0xda752,13,53),(0x386bc,13,57),(0x2821a,13,59),(0x37706,14,53),(0x3ba14,14,59),(51977,15,59),(0x6a201,17,53),(29476,20,25),(78725,20,56),(47503,21,47),(0x4b171,21,53),(11503,23,47),(89945,23,49),(0x80f66,24,25),(0x4e703,24,29),(0x12650c,24,36),(56078,24,47),(0x95b1f,24,51),(0xec20d,24,60),(18706,25,39),(24667,25,40),(0x2183c4,25,48),(0x3dbc6,25,54),(0x730cd,25,55),(10981,25,57),(0xaf302,25,58),(7842,26,47),(0x28129,27,53),(0x479b7,28,53),(0x5b5cb,28,59),(0x43433,29,44),(0x8e77b,29,51),(0x4594f,29,59),(70705,30,47),(52244,30,49),(15995,30,56),(0x940c9,30,58),(0x3b515,32,43),(0x1fec6,32,47),(0x61a52,32,53),(0x15515f,32,56),(0x9fb3c,33,53),(0x14d62e,34,51),(0x1da71a,34,59),(0x3075a5,35,36),(0xf6889,35,49),(0x25cff0,35,51),(0xe4e10,35,56),(0x14f13d,35,58),(0x41bb48,36,36),(58836,36,47),(0x2c3324,36,57),(37330,39,56),(52169,40,56),(0x296d7,43,56),(0xfbdfc,43,58),(0x73ac7,44,44),(0xb8379,44,57),(0x14dd82,46,47),(0x101627,46,49),(0xb6207,49,49),(67671,49,57),(0x2d8b7,51,55),(0x13970e,51,60),(0x168110,53,56),(0x61961,54,56),(0x1dcc39,56,58),(0x1f1092,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(97557,![1,-4,0,0,-4,3,3,2,-1,-2,3,-4,-1]),(893,![6,1,-15,0,1,24,-25,8,17,13,-9,0,-40])]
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
theorem conclusion : AffineWireTree.Solves t18251 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18251

namespace W113Vega13.C00.N18254
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18254
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18254.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x12297af768d525ab173ad3a,0x11021000011,[.raw 2 0x3d7dff5 8 0x13d020133020404]⟩,⟨2,0x2d5b92aad806573c455abe,0x11012000011,[.raw 2 0x3d77ff5 10 0x13d02012c020c020306]⟩,⟨2,0x19db372e34621658bc10ba,0x11012001011,[.raw 2 0x3d77f75 10 0x13d020304012c020c04]⟩,⟨2,0x36bfa15f665f95008f81e2,0x1001010201110,[.raw 2 0x1f77f57 31 0x12f02323a05381437373514300f2e372c0428462206211a20041d0c19781b]⟩,⟨2,0x7b831e7bd630e61e5808be,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x4fbc71b6ed8ff3ecd861b0,0x112001010011,[.raw 2 0x35fddf5 10 0x13002013b0136013306]⟩,⟨2,0x9f0087444e130504d7bb96,0x1002110101100,[.raw 2 0x1fd775f 10 0x13b0136013306013002]⟩,⟨2,0x23a8ad7fac860075ee5510,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0x9b55822e69e1893a9ac26,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2cce87567cef0b0f8a24d8,0x1001210110100,[.raw 2 0x1f775df 24 0x193a193964327d2c042901260a1d641801fa110135020304]⟩,⟨2,0x4d0935c38bc3ae40e08520,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x1b0baf6bc9b05a90903fde,0x1110010000112,[.raw 2 0x15f7fd7 12 0x13402013d0137012c020308]⟩,⟨2,0x1821d7502de3caaae466c2,0x110101000021,[.raw 2 0x35ddffd 8 0x13502012f020404]⟩,⟨2,0x3bdaa92781a73da37d5334,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x3cb8b6c486df4a308b2af8,0x110201001011,[.raw 2 0x35fdf75 24 0x135020304193a193964327d2c042901260a1d641801fa11]⟩,⟨2,0x2909b963445c74472b8332,0x11011000012,[.raw 2 0x3d75ff7 12 0x13d0201370134012c020308]⟩,⟨2,0x12ba4afeb36fd8d9a5f9d8,0x1010010000211,[.raw 2 0x1df7ff5 27 0x13a02053d053605330530052f0f2c021d021c0218041114031417]⟩,⟨2,0x3184cd6c42282f7a4c060e,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013b02]⟩,⟨2,0x5c791ef41b334a00cfcea8,0x1010010000112,[.raw 2 0x1df7fd7 16 0x13a02013d013701330130012c02030c]⟩,⟨2,0x718bf61046a01195583374,0x110101210100,[.raw 2 0x35ddddf 35 0x193b643a01e1321930192e02c52c012a0b2903263222028420141d05bc190139020304]⟩,⟨2,0x9cc18b5af13f988d900c18,0x1200110101100,[.raw 2 0x1fd775f 6 0x13302013002]⟩,⟨2,0x589151eb4878dcc7a596,0x120101000011,[.raw 2 0x37ddff5 25 0x13502053d193a0531143001261423142202200a1828031e15]⟩,⟨2,0x46ad0290b89406a4539fc0,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xf8e0d88c1b168103c51f58,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13902012a012901280127012614214620141a01af11]⟩,⟨2,0x2e74948883f862574ac2c,0x1001201110000,[.raw 2 0x1f7d5ff 12 0x13b02013601330130022408]⟩,⟨2,0xd949406c580b014a9137e,0x110101210001,[.raw 2 0x35dddfd 31 0x323a05381437373514300f2e372c0428462206211a20041d0c19781b012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18254.length) := [(0x7fb61bcc6ea7bd65de487c,3,39),(0x5e1262d0f8c32673480de2,3,40),(0x23215016ecdb1aa87b9d38,3,42),(0x46e7bf526934cece9a46f8,13,13),(0x206f7ea0314622bd62eab42,13,48),(0xcb4b74bdb12b3839db23c8,13,52),(0x11786645a32098c09e3e1fc,14,60),(0x48c4de7273cde77c4036e86,15,51),(0x7fdb714af70e62d6323baa,16,54),(0x60336bee9c35e817002c3c,16,58),(0x1f1f2cbdc6f8fd9d61566aa,17,51),(0x9e23eb2b138e8dedac3582,17,53),(0xb6a564c5b152d87415f68,18,29),(0x33b5ab6c6a6a535287ae94,18,53),(0x33676e4eaac087c2911a10,20,51),(0x40569124760e9d4965bfaa,20,61),(0x164692c2a2be24f3b7a1a58,21,35),(0xa545733f4aa31216e86792,21,49),(0x2198a269524e715285d8c02,21,58),(0x46f03c1be0b887b88c138fe,22,51),(0x5697ac76abc3770379a0b8,22,58),(0x1b2099c9a7a21fd8d0294a8,22,60),(0x8ba44617119c493ebbd740,23,35),(0x3071dbf9f24c8494f43380,23,57),(0xeecaf5b58aec0ac99b5e0,23,59),(0x603d46644486f1dc5e93cc,24,24),(0xba119b324da7e4c7f1bf8,24,40),(0x2fb6cfb7d656482c7b198e,24,46),(0x129f525663747c4d6f37a30,25,55),(0x25f4bb1233572bd979c0972,26,51),(0x250aefcdd94d61b6e9d76fc,26,57),(0xd252bbe476ff65203d324c,27,57),(0x1b0b9274183ecb07d6184c,28,53),(0x3746d56917bf429def8e54,29,29),(0x1bcf383ae44968a6a8cc81a,29,44),(0x222f549594fb69156f14af0,29,51),(0xa087981797947c0aef8aaa,29,53),(0x2399e0a04b8359da32702ce,30,54),(0x5691d3e75d6b6dcd163bac,30,58),(0x1d487c7b2b18c911ac96a46,31,58),(0x122a250091241f2ec344ed0,32,32),(0x5dbb0bfbd4cdd2738bf88,32,39),(0x225953c07ec759667a8bac,32,40),(0x3be1370e18708073cd4098c,32,58),(0x25075d085376dc5b0f7952,33,52),(0x37c3ab43f1eff6788caaa6,35,38),(0x2117bc3418bb072a0e9a6,35,41),(0x23c343077d04aa82b2b3aa,36,40),(0x36d37b5ae985017e22bb58,38,44),(0x18eb996c33222e83d7dd70,38,51),(0x10b63833319ee6c2bf07a6,38,61),(0x81ae97999a613697d0c511,39,44),(0x222a1ab315f0228a9c4ab0,39,47),(0x370b9d6bf4eeea49c62ddf,39,49),(0xe2bb73ad8c3d125bf02f7,39,53),(0x23cc941d433f2b1a8f46f2,39,58),(0x2bb40a979f9e088a54ab6c,39,61),(0x9aa9e466fbf56f7b2552d,40,56),(0x26c164530000cbbf108b2,40,60),(0x38aa4813945650ba65072d,40,61),(0x1173326309a6e224fb3279,41,44),(0xf2365fb8ad1e2b9a54218,41,61),(0x3f5cc44fbd2597318e8347,42,53),(0xe176efeac17f0126c8938,42,57),(0x95bf1b040569055bbf2b3b,52,52),(0x7968dde130a3adfb98ec2e,59,59)]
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
theorem conclusion : AffineWireTree.Solves t18254 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18254

namespace W113Vega13.C00.N18255
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18255
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18255.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x477dc,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013d02]⟩,⟨2,0x26a9c,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,86643,0x1001010111120,[.raw 2 0x1f7755f 10 0x13d0138012f06013502]⟩,⟨2,59374,0x1001200111100,[.raw 2 0x1f7f55f 14 0x13d013b01360601380135013306]⟩,⟨2,31837,0x2100100111100,[.raw 2 0x37df55f 6 0x13d02012b02]⟩,⟨2,0x197ab,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d02013d013b013606]⟩,⟨2,0x31da9,0x112001010011,[.raw 2 0x35fddf5 10 0x13002013b0136013306]⟩,⟨2,62390,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18255.length) := [(23466,0,0),(46993,0,1),(46897,0,2),(46980,0,3),(46873,0,4),(46912,0,5),(46877,0,6),(46776,0,7),(46916,0,8),(46941,0,9),(46777,0,10),(46885,0,11),(47048,0,12),(23534,1,1),(46868,1,2),(46976,1,3),(46846,1,4),(46859,1,5),(46902,1,6),(46753,1,7),(46863,1,8),(46938,1,9),(46770,1,10),(46848,1,11),(47095,1,12),(23496,2,2),(46817,2,3),(46958,2,4),(46901,2,5),(46920,2,6),(47113,2,7),(46895,2,8),(46888,2,9),(47090,2,10),(46918,2,11),(46753,2,12),(23507,3,3),(46852,3,4),(46906,3,5),(46926,3,6),(46764,3,7),(46940,3,8),(46953,3,9),(46759,3,10),(46911,3,11),(47086,3,12),(34496,3,21),(0x4573e,3,22),(0xd830d,3,23),(0x2ab43,3,32),(0x45f5c6,3,35),(0x1158cf,3,58),(23487,4,4),(46927,4,5),(46910,4,6),(47035,4,7),(46947,4,8),(46904,4,9),(47016,4,10),(46944,4,11),(46785,4,12),(23483,5,5),(46928,5,6),(46946,5,7),(46932,5,8),(46929,5,9),(46925,5,10),(46933,5,11),(46904,5,12),(23466,6,6),(46889,6,7),(46924,6,8),(46930,6,9),(46926,6,10),(46902,6,11),(46919,6,12),(23626,7,7),(46918,7,8),(46855,7,9),(47225,7,10),(46969,7,11),(46576,7,12),(0x7b127,7,44),(23459,8,8),(46911,8,9),(46933,8,10),(46937,8,11),(46886,8,12),(23463,9,9),(46834,9,10),(46910,9,11),(46977,9,12),(23616,10,10),(46958,10,11),(46571,10,12),(23478,11,11),(46865,11,12),(23632,12,12),(0x15f796,12,35),(0x390d4,13,35),(0x57088,13,53),(0x6c08c,14,35),(0x9fe8b,14,53),(18375,14,56),(0x2f1f2,15,51),(24061,16,45),(0x1dbf3,17,47),(0x8a79d,17,60),(0x24a6c,18,47),(65154,18,56),(0x1f272,19,51),(0x25da5,19,53),(18631,19,60),(0x1d9e7,20,51),(82771,20,60),(0x107bab,21,35),(0x7cdbf,21,53),(0x5c1e1,22,35),(0x66dba,22,60),(0x256da,23,56),(27978,24,44),(0x4452f,24,46),(0xbe976,24,57),(0x456ed,25,54),(40414,26,47),(0x83a6f,26,51),(0x41bdc,27,53),(0x54726,28,53),(0x21393,28,60),(8163,29,51),(0x371f3,29,60),(41416,30,45),(47181,30,46),(0x1d36a,30,53),(0x95508,30,54),(70613,30,57),(0x40d1b,31,58),(0x3cb04,32,45),(0x2ea1c,32,54),(0x26770,33,35),(0x4d054,33,51),(78629,33,53),(17782,35,39),(55241,35,40),(10748,35,42),(0x145a2b,35,48),(0x14900b,36,43),(14027,39,57),(64932,40,56),(18989,40,58),(4153,42,60),(0x9feaf,43,54),(0x295f7,43,58),(0x2fdf4,44,51),(0x53882,44,57),(0x56a28,45,58),(15839,46,51),(0x3c2cc,46,56),(0x1a00b,46,57),(0x1c5d3,46,59),(0x3cc5b,47,52),(0x1060c3,48,60),(93350,49,54),(0xcee40,50,60),(0xd1163,51,55),(0x9c09d,51,58),(0x4a807,51,61),(13848,53,53),(0xa3361,54,58),(0x158784,56,58),(0x36a5e,56,59),(0x5e74a,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x28a29,![3,0,0,0,3,-1,-4,0,-1,0,-1,4,-1]),(51,![14,22,-18,19,-16,-3,0,-39,-3,7,-37,-6,40])]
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
theorem conclusion : AffineWireTree.Solves t18255 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18255

namespace W113Vega13.C00.N18256
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18256.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1d8db01f76a9abe79e,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x9ceea0d9c672cc63a,0x1020110100100,[.raw 2 0x1fd77df 14 0x13c013b013a0207080130020304]⟩,⟨2,0x634455b2a843865f6,0x1020110101100,[.raw 2 0x1fd775f 12 0x13c013a0131020708013002]⟩,⟨2,0x51f46c857675651c6,0x120100111100,[.raw 2 0x37df55f 8 0x13c020404012b02]⟩,⟨2,0x170cc97bfc54f328ec,0x1002110101100,[.raw 2 0x1fd775f 10 0x13b0136013306013002]⟩,⟨2,0x560f048372450938c,0x1001210110100,[.raw 2 0x1f775df 28 0x193b193a19344b32192e642c042901260a1d641801fa150135020304]⟩,⟨2,0xb17239b52e692cb52,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x595066f7786976ea4,0x120100101100,[.raw 2 0x37df75f 28 0x13c02193b693a69385031012614210a190a170a160a143e0d028417]⟩,⟨2,0x21419056c1f16ca8d4,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b02013c020404]⟩,⟨2,0x1cc466f1d942d7db42,0x110100201100,[.raw 2 0x35dff5f 22 0x13c02012a01290128012701261421141a461901af11]⟩,⟨2,0xf2d6da170f512fdd8,0x110101201100,[.raw 2 0x35ddf5f 10 0x13c0206040139020404]⟩,⟨2,0x11d7baf263ed0aa2be,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013c02]⟩,⟨2,0x131bf581d823bc6b26,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x701a51d7c00cb1264,0x110201001011,[.raw 2 0x35fdf75 28 0x135020304193b193a19344b32192e642c042901260a1d641801fa15]⟩,⟨2,0x14dd30a655553e916,0x1021001010011,[.raw 2 0x1f7ddf5 12 0x13a0131013006013c020704]⟩,⟨2,0x395ed66c9facb053a,0x120101001011,[.raw 2 0x37ddf75 31 0x135020304233c143b413a0a3914382d300a2c02263c230a221c18060d4b19]⟩,⟨2,0x833cfea7726011068,0x2110010001111,[.raw 2 0x35f7f55 8 0x134020304013b02]⟩,⟨2,0xac21307679704e6c,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13b02012d020304]⟩,⟨2,0x1274653eed491c48be,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x10d4854ea745bfd6aa,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013b02]⟩,⟨2,0x6aaab921ac6185e70,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18256.length) := [(0x24fd7ec324e4bdff98,3,16),(0x4ebacdccd422f3457c,3,30),(0x9b7c14d3eb34bb434,3,40),(0x3671b9807d8e043524,7,18),(0x28453df1dc9c50611c,13,14),(0x36201660f3b14b474,13,17),(0x8b96f748af7f44ac0,13,48),(0x6a6ca0a078d4ac390,13,54),(0x9edd297b2f7ed8fe4,13,58),(0x28fc363ab9b0f39c92,14,47),(0x2420983d368e5e644a,15,51),(0x2c9cce0625c65bf08e,15,54),(0x201b8e91439d5490b6,15,58),(0xc2cad0130bcc9731c,16,44),(0x488536eea09b54de70,17,47),(0x337d2650ce05270f60,17,51),(0x3ec30555dd84893910,17,53),(0x1fb6d674f6ad957f0c,18,56),(0x256d947543e812d82e,19,53),(0x66a7e4116463cb757a,22,51),(0x28fc363ab9b0f39c92,23,47),(0x3e0d128f73218e158,23,57),(0x54482798369b4638,24,24),(0x50555323cc7f6f2ca,24,38),(0xa355a17239fa486a2,24,46),(0x59e113b443e324c640,24,57),(0x81f99229471849052,24,58),(0x1e1acbc70f1afc3d3a,24,60),(0xbe5cf347d65a36178,25,33),(0x7e45aa6d9d11d73fe0,25,46),(0x47df9b4b7e693647a,25,47),(0xa3e36d10d02636c670,25,49),(0x11a757afff93ab982c,25,58),(0x54acc47c11bad83db8,26,51),(0x68446cf2fe3ec1d574,26,58),(0x2566510141fb3ed3f0,27,53),(0x1a70fff1fed8970ca8,27,58),(0x2d44078f6758d2b7f8,29,44),(0x72ca436ded6c8fa078,30,44),(0x8deabe956326bf9a18,30,54),(0x63be13aedf6256f902,30,58),(0x33e9f96e427c5afdd6,30,60),(0x26b81f579eb5b9cae,31,57),(0x160bb647e709c7d034,31,58),(0x111fa51bd2bb0904e6,31,60),(0x16e3ac764d44f837a0,32,32),(0x79f53477e9faee6c4,32,44),(0x38fb19a1327e4ae652,32,51),(0xa415ca5c507cc5974,33,44),(0x77a389931e92b692,38,51),(0x156c90f8fe08662b1,38,54),(0x1defc8329fd0fa34,38,58),(0x698f07ce8b6d9178e,38,60),(0x419389f78f8185c75,39,47),(0x16055bf72b0fe8d00,39,53),(0x1e012dc07ec83cff7,39,54),(0x1509e7e45d2257fe3,39,57),(0x2ebdb4dc93b98ecf8,40,54),(0x3d0a99860c1d7592f,40,60),(0x1041daf4d6955c6c0,41,54),(0x10e4206d61bdfb957,41,58),(0x4f383eb6b3cd5cda9,42,53),(0x4cc40faeba77b52b82,43,57),(0xca41d1b8a394847af,46,53),(0x2a0f65b99ca8a7930e,46,57),(0x14e08d7afb05341a77,51,51),(0x3124531b947a2a32df,51,60),(0x42166eb48d841de79f,53,59),(0x8f37e39adc6627014f,54,56),(0x2b1b8170093335a119,58,58),(0x731860be2deec93bed,59,59)]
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
theorem conclusion : AffineWireTree.Solves t18256 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18256

namespace W113Vega13.C00.N18261
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18261
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18261.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xf63e75f1c7eddfe272,0x112001010011,[.raw 2 0x35fddf5 21 0x13002053e053d053905350533052b022008180a11]⟩,⟨2,0x5bbe6d8e49c8380ec8,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x7355149862146974fe,0x1001010210011,[.raw 2 0x1f77df5 23 0x139020404053e053d053905350533052b062004180a11]⟩,⟨2,0x1dc28473aa73f69a3c,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x3e439fd23a69e3f55c,0x1200110101100,[.raw 2 0x1fd775f 6 0x13302013002]⟩,⟨2,0x1943696608f52a6af0,0x1002110101100,[.raw 2 0x1fd775f 21 0x53e053d053905350533052b022008180a11013002]⟩,⟨2,0x1b082160b781205570,0x11021010011,[.raw 2 0x3d7ddf5 6 0x13802013302]⟩,⟨2,0x341c35d742bae0d08a,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013902]⟩,⟨2,0x3b279a20222e1cc22c,0x1002110110100,[.raw 2 0x1fd75df 19 0x53905320a2c052b021d0618020f0f0f013d02]⟩,⟨2,0xaed55e47f64917a24,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x862e9b1dc7656b50fe,0x110001000211,[.raw 2 0x35fdff5 22 0x13e02012a01290128012701261421141a461801af11]⟩,⟨2,0x1cfffcac07c6a7f538,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18261.length) := [(0x19082ff541e2fa4cc6,13,40),(0x2c91377460ec249882,13,61),(0x1eb9d1b9aaec1487140,13,62),(0x2da5585cbb4cbe34,14,35),(0xeffc46c816d7b198,15,40),(0xc394ca6d5bb80fdcd8,15,51),(0xd780f2e3da5e74c12,15,59),(0x1039a69401406822852,15,61),(0x1e633fb3eec1a6b6c62,15,62),(0x177a9638ec05f0bbd30,16,51),(0x114c015b93ee53ed762,16,62),(0x130ad83ef5aa8652de0,18,35),(0x17bcde4ae5ef3198248,21,53),(0x4579fb24541bb0d58a,21,60),(0x510dffd718132f397c,22,35),(0x3375d21cb33705e380,22,60),(0xd711b784834ce28cfa,23,53),(0x9d59ae32e72bdbb998,24,24),(0x1015cbe31aa2fbf3c54,24,25),(0x250ae8b08e2769d10,24,30),(0x11769e7860f7bc6bea,24,44),(0x1e1db6233cd8fac6686,24,51),(0x206ea996d8419bb30,25,39),(0x9ceddf25310f1dee9c,25,51),(0x86b7fd9c8385ee50c,25,52),(0xb99ddaa9a06f1fd2e,25,57),(0xc49f81bd55bb69f50,25,60),(0x1aa21710e3a0b3b9c0,25,61),(0x268e80901ad3afa628a,25,62),(0x311a7cdd9b28d2f7e4,26,51),(0xf406d12beabc669ea6,26,57),(0x4f51387b4870ac790e,26,59),(0x175b5d9bc835ce1710,26,62),(0x97db738ab47416c890,29,53),(0x5a2f7319f1afc659e6,30,49),(0x193c886e3262d9a8a9c,30,57),(0xc30b22e1aaa2762f58,30,61),(0x997a6f9e844e457bf4,30,62),(0x1d6681a874ccdb1716,32,38),(0x3b38c55d6286396a0,32,43),(0x8879417a8da3be4d6e,32,49),(0x140b982cfff6658a558,32,51),(0x21de451d2bdfa73dbc,32,61),(0x4ff5fe7aa4954811f8,32,62),(0x115526f2671089f5408,33,51),(0xa7294d4ed177d79122,33,53),(0x7f18f4966f8b8ba98e,33,57),(0x570d979bae107fdfb8,33,59),(0xb5db3f28d65e884464,33,61),(0x18f7c8d58f33707f5ee,33,62),(0x28621e27b7614c33d58,34,59),(0x54228629575241d8f2,35,40),(0x15446fb0af6ea1a9ea,36,38),(0x729046ee58ab267f0,36,39),(0x61fb9e764739d390bc,36,40),(0xa244d02f9272e0a24,36,42),(0x6fecf816805b976c5a,36,55),(0x6ec33563df4598626,38,44),(0xee2cc454a411bb65e,38,56),(0x7ddfc198f27a31aa4,39,43),(0x26c55cc4a4dcbd94d3,40,56),(0x2fca1b7a703b1e376a,40,59),(0x1f5c1b941ed96204df,40,60),(0xacc4b37b68b8f5f98,41,53),(0x73e969fc9ec70d2f3,41,62),(0x77a05055d9f34fe764b,43,47),(0x17b1b15af5476e433c5,44,50),(0x265b871eaa669582389,45,62),(0x26503194192232c1e4f,47,51),(0x1e9c6120cf2a5c2890,48,59),(0x1aa449cbd7b641211b2,48,61),(0x2a4d6643fe138f8c3f8,51,56),(0x5ea2ad4dafd8650660,52,59),(0x23919edffba83a7b72,56,61),(0x159654737a75028113b,56,62),(0x3c8acd73475b0156b2,58,58),(0x309087eaca385d4662,58,61),(0x24bf676273d6aa359fb,59,59),(0x6918b5321e9b6f7877,60,60)]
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
theorem conclusion : AffineWireTree.Solves t18261 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18261

namespace W113Vega13.C00.N18262
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18262
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18262.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x36a5f02051361e394473e,0x111001020011,[.raw 2 0x357dff5 10 0x13002013e013c012c06]⟩,⟨2,0x362aec709ebf993c9c512,0x111001000211,[.raw 2 0x357dff5 14 0x13d0132012c06013e013c012c06]⟩,⟨2,0x54e0a4cbe07e127375c12,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x4cb5448ed9509687b13e2,0x1000110121100,[.raw 2 0x1fd775f 10 0x13e013c012c06013002]⟩,⟨2,0x8a57568254b80611c5e2,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x82d93ab5d145d8cd8c00,0x110101000021,[.raw 2 0x35ddffd 8 0x13502012f020404]⟩,⟨2,0x3f220b2901fd8038954b4,0x1000210111100,[.raw 2 0x1ff755f 31 0x13e013c012c067d3d193901c8351932192e032a0226321d32180a11029315]⟩,⟨2,0xa40d2e68d65f6d9ac4,0x211001010011,[.raw 2 0x3d7ddf5 6 0x13002013302]⟩,⟨2,0x26b77a06f8aa4951d73ec,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0xa96938b039f35b4a66e8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x44d975621f43acd6e97ec,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013902]⟩,⟨2,0x20cb3b38bac1d165e9288,0x11021010011,[.raw 2 0x3d7ddf5 6 0x13802013302]⟩,⟨2,0x11a1fee5c32151b4ce4be,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0x1b965a68cf66df83960e2,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2db8dce14cfb0960f5e1e,0x110021000111,[.raw 2 0x35fdfd5 6 0x12d02013e02]⟩,⟨2,0x27498bc32cf1438693d58,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13902012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18262.length) := [(0x4cd0e43e316c7933023c,13,25),(0x510e11bf605cbabd30664,13,32),(0x278507d5a58799c73d0aa,13,49),(0x3fffa9289f80f1a1032b8,13,59),(0xc72363dc30db760100736,13,60),(0x7928fd826eacf4634660,14,51),(0x65eddf1adf3620a8ac3c4,14,60),(0x47bd135f5928b24290a4,15,45),(0xf5c719ed33e5d3b2efe34,15,51),(0x92b88f966d29325cb8c18,15,59),(0x678fa2ab73e800a6699d6,15,60),(0x152f2bbe729e8ad38be3e8,16,44),(0x12df81c8ffeb947fa41c3a,16,60),(0x409abf0a02129f3762d92,16,61),(0x57fd418bada0b95c8f8a0,17,58),(0x798e2f7fdfbc22bf428ee,19,61),(0x3e656b34dbbcd6923001c,20,57),(0x3e2edc417bd7acfeafe04,20,61),(0x4f16d9629efe54e1884a8,21,47),(0x667cc6d6b709008ef634,22,47),(0xb495ae30675b54ace85f2,22,51),(0x44db60233519444c928ec,22,61),(0x3e656b34dbbcd6923001c,23,57),(0x29f6a0f2ccca4f3a1e404,24,24),(0xa84c4cd74eacc94d66ea,24,39),(0x10664ee742464914146ecc,24,62),(0x2ac7d7502cd8b6ae65d7c,25,29),(0x7126903b471279c879d0,25,38),(0x481ee563a598231ab9746,25,43),(0x20c28d5a0c59e2be9fc0,25,50),(0x5f2f690a392e4f0d0175a,25,59),(0x49d1976190c5d13e0ce2,26,51),(0x8b6c2bf5441958bc0a060,26,53),(0x14d80cdaad78a1d76c8a54,26,57),(0x8fdad4af4eeeaba5430a8,27,53),(0x3fab895453577cde9ee66,27,57),(0x263a3f6b8c13639bc2de0,28,53),(0x754046161a5701361cba,29,44),(0x1d82c12c4472348dc639cc,29,53),(0x38a003f64c43936342f78,30,50),(0xa3d568bf07345da31781c,30,60),(0x84c1dbd6028b05d5adca8,31,35),(0x2f0d55563e68582b8e41a,31,51),(0x22f655ecb0d4a21698ed8,31,57),(0x2332ad852630edd697326,31,60),(0x295934f15cd53255b06c8,32,32),(0x994f7a38896ab6471308,32,38),(0x130d912a82e6dc9a96a2a,32,45),(0x30c0743ccec6fec0e25e4,33,35),(0x1f7de29d91c9d3bac7c66,33,51),(0x7a682a28165d5e75ee1c,33,59),(0xd4f9094a94eb0b7f4b474,33,61),(0x206b59ad6a9cdcd5896ba,35,39),(0x2ccaa3ccf9a9e41628e00,35,40),(0x1d3d4ce2278b21d7ba60,35,41),(0x337e09e6c4a333db4470,38,43),(0x28ef3abd6078d80864bd,38,44),(0x14ffe8a8301aa58fa1598,38,45),(0xf0bb900ae86460a9b01a,38,51),(0x33fb896b39e3c67ab36b4,38,53),(0xe86b28b8bb56cd84d130,39,44),(0x25d051e9feaf9aa55d73,39,45),(0x58baa380994db9f6afd1,39,54),(0x73432af739dff9c4832b,39,56),(0x11ae4b0fe5572aafca900,39,61),(0xf1ce2061d1dd4e60906f,40,56),(0x15dfb17609f2a825496ba,40,60),(0x60b62d80709e78074963,41,44),(0x94aecfe7822d2b31c191,41,61),(0x23e9ecfffac59eb70323,42,44),(0xa77c44499e28cead8ee0,42,47),(0x1378de0cf58942e663b95,42,53),(0x6322db52230c64f6bdaf9,49,56),(0x4c3cb1f9b57157542b7e9,55,58),(0xe77d0f9bd0528448de14d,59,59)]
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
theorem conclusion : AffineWireTree.Solves t18262 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18262

namespace W113Vega13.C00.N18263
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18263
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18263.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x637096ab4c78c622,0x1001010201110,[.raw 2 0x1f77f57 29 0x12f020f3d053c0a37193505340f300a2e052c01280a230a2002192319]⟩,⟨2,0x197d0ffcf5ab730cc,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x18382ec7a9a75c682,0x1000110121100,[.raw 2 0x1fd775f 10 0x13d013c013a06013002]⟩,⟨2,0x9c905498bdefddc2,0x1000210111100,[.raw 2 0x1ff755f 14 0x13d013c013a06013a0135013206]⟩,⟨2,0x2ed331d819cc3b6e,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x5fe76bea97275376,0x111001020011,[.raw 2 0x357dff5 10 0x13002013d013c013a06]⟩,⟨2,0x5fe19263c1260e3c,0x111201000011,[.raw 2 0x357dff5 14 0x13a0135013206013d013c013a06]⟩,⟨2,0x14377983fd885d136,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013c013a012c06]⟩,⟨2,0xca0e37ee54c6321c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x42116e2afe09b916,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0xeef06f414735a2c2,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18263.length) := [(0xe6196f89284941e0,7,38),(0xe7d4af56bba66d54,13,59),(0x175ee4bcd9d02f5dc,14,35),(0x2c0e895218ab5fecc,14,36),(0xf059275337f07c,14,53),(0x82832ed33d989136,14,57),(0x22f919fc29597169c,14,60),(0x290156b824eafaee,14,61),(0x5b725a008938ea80,15,44),(0x1c1ab1415af1ff292,15,51),(0x19c7fbae91bf567a2,15,60),(0x32f1afba1f5a894c4,16,44),(0x1d4ef7602aea3105a,16,54),(0x278253ac4c57a06ac,16,59),(0x2796e6dc8e0456a2c,16,60),(0x176e873d60b1fa206,17,47),(0x3121dda33175f0e9a,17,53),(0x4b05fc7f21735756,17,56),(0xb334577fc0713746,17,58),(0x175299c901a0e9188,18,35),(0x2a0b0d74c6d0dbec2,21,51),(0x1b1c9ecedc655528,21,60),(0xd1801239e4e54c00,22,35),(0x122656746eb2f9ec4,22,60),(0x162887842b90f1da,23,57),(0xe1234bac66ec8dcc,24,44),(0xaba36180c6a0747a,24,45),(0x2495e8f7076862372,24,51),(0x185299f7c190826ba,24,57),(0x1c00bebcd75e2cf6,25,54),(0x11f9fb2aca003c158,25,57),(0xbbefc5f834e4901e,26,51),(0x8d8e65ca1f6d032e,26,53),(0x1c0f069eccaf84fde,26,57),(0x15144e9f4fd898e7e,26,60),(0x31038b70daedb8e4,27,35),(0x2a2bba4e3c98e8bc4,27,53),(0x73e844ceb635cc348,29,53),(0xc8293e5a36dd86a8,29,58),(0x2b98ff28084899836,30,54),(0xb101eb2cb159bd44,31,35),(0x1e9bdd9e6042df95c,31,51),(0x23271b646ce41b93e,31,60),(0x6b0fbce604757c78,32,32),(0x264ecc8e5dc336646,32,44),(0x189776a0442ea59a4,32,45),(0x195fc114f1b5eb14a,32,51),(0xf28fa98b3867e536,32,53),(0x4e7b433faf9bcbc90,33,35),(0x2d7203937c066924,33,51),(0xe4930a2ae3cea556,35,39),(0xc106a97cd575e9b8,35,40),(0x39b1e18894e25f6,38,45),(0x6663c8e6e95b9d86,38,53),(0x1805266908d36af,38,56),(0x48cda38ab283f913,38,58),(0x31b84b55a63c6311,39,47),(0x227515041143d8ee,39,53),(0xcd011785f06748d,40,45),(0x190da29089db8eb,40,56),(0xb476030cf8e1f04,40,57),(0x70dc67e59dd1ed44,40,60),(0x3a5e14f3f8a8e7189,43,56),(0x6811d3d79dc234767,43,61),(0x100b993426eb268e0,45,50),(0x2255ef80434c6daac,46,46),(0x4eb970a88e9e049e,46,53),(0x2464abcb1efdd4ae1,46,57),(0x7952eaefd06e98c7,46,61),(0x27254e01d7670ef3,47,49),(0x14219fcf999694ded,48,59),(0x1c186f9e2b7bd9682,49,56),(0x44c29e46664d420eb,50,58),(0x57cfe4f7cee8229f,51,60),(0x243e1217c8a4f82d4,51,61),(0x418c00bedf9a269ba,53,54),(0x1ba3e3c3527889f13,54,57),(0x3fb55a4aa14678560,54,61),(0xb643e8547ffefa568,55,58),(0x36580d5fe2eec8c04,59,59),(0xc18cba78a74913c,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 89
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t18263 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18263

namespace W113Vega13.C00.N18265
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18265
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18265.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x13459e076d3a8039cdb4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x9260acc410ea561c8f8,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x2c4ca1542b73c0a107c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x51fe0c8d3a0de0ece0c,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x39f9ffd4fd710292fe4,0x110201001011,[.raw 2 0x35fdf75 21 0x135020304053905320a2c052b021d0618020f0f0f]⟩,⟨2,0x275db6621122646fbc8,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x559b5642a46b96ecd1c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x18f9767bf43dbc500a8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x48c81c294657f3766b4,0x1021010011,[.raw 2 0x3f7ddf5 8 0x13d020133020a04]⟩,⟨2,0x70ae59ea7753220774c,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13902012a012901280127012614214620141a01af11]⟩,⟨2,0x6c09bb81c81f573e688,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0x3128ee6fef294e16fc,0x1210010001111,[.raw 2 0x1df7f55 8 0x134020304013c02]⟩,⟨2,0x25947b0515fd93edf68,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x8da4e581eb6849b9c8,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩,⟨2,0x28936f2e90175da8bc0,0x211001010011,[.raw 2 0x3d7ddf5 6 0x13002013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18265.length) := [(0x2c293c9e72bdd891378,13,24),(0x4bdbe8b06764014dffc,13,43),(0x16d0a124b6d57dd86dbc,13,52),(0xfef3a1857b577a9af8,13,61),(0x587f55bf252ea1a640,14,16),(0x11569b431d918a988a8,15,40),(0x30f017ccc2757f07924,15,43),(0xadb1a80c5daaefd5230,16,43),(0x5741ed4c1b5326d0b8,16,50),(0x131f0ca1897324782e08,16,54),(0x2507960358b3fc29f8,16,55),(0xef5b1c7a18638ac9940,17,47),(0x970f405cdde5a0283f0,18,47),(0x13b325fe9660f9448604,18,59),(0x53ab20fa9e86be21248,19,59),(0x25c0727ee418c991ded8,20,51),(0x494584387d6bc7f8d94,20,52),(0x8ca22c3c918d7fa77ac,20,53),(0x5ee150861ae7cc66284,21,53),(0x29a4593e1bbfee17e9c,21,57),(0xed04a928f0169515b20,22,51),(0x298a0683c445e4057e0,22,54),(0x20d1e98c86ad3f3160d8,22,57),(0x28e697d2e94bba31b244,22,61),(0x14a03532491c2e3f840,24,25),(0x1ac74530bf56623cba0,24,38),(0x4de19294d635f51c60,24,40),(0x35ff1b797f003937e9c,24,52),(0x885f4e42e6c2c5eeb8c,24,53),(0x1e32f2b544a0b50c36c,24,57),(0xbc28f1b022b15556274,24,59),(0x867f214bcf856dceb0,24,60),(0xc4cd575ab615faf67d8,25,54),(0x1bc99a182c7ffc68d54,26,52),(0x144c769623d2976ef082,26,57),(0xdc99bce0db89c831f14,27,52),(0x4fc5d5b5dac5a9c2a98,29,44),(0xbf9f7d9105418a5cac8,29,53),(0x35835a990abd5c099798,29,61),(0x69d692b341b98a29098,30,55),(0xde0cd748036f8d88490,31,52),(0x5b349387ceaedefde4c,31,54),(0x7a4abc75c4f26c2027c,31,59),(0x1cac5a5db8d0c6a35018,32,32),(0x25aab3cd6cae05dfdc4,32,46),(0x8605924a4cb30a3a404,32,47),(0x2248ffe8d4a8e7a171fc,32,54),(0x4d30d2c253df3790e0c,33,52),(0xe71c6166e0d21ff3aae,33,53),(0x3503cbc63f23eaf9b74,33,54),(0x122acfa1be4a99149b28,33,57),(0x2160322ba9ad88bc458,35,39),(0xe1c742155f70e2d382,38,51),(0x237a8280755a2e35739,38,53),(0x36935c5fdbbbba0a41f,38,57),(0x48109a9b79772cff7c0,38,61),(0x472f0d0dedc8bdedb2,39,49),(0xce9eafcf6d3270fd3c,40,43),(0x10b43b6132f45ce7fba,40,52),(0x393a7f12b4d7538b1c,40,53),(0x15b07d93b750f0c2586,40,54),(0x19ebd471a21dd768640,40,55),(0x7c88273e36f7ac697e,40,57),(0x174b77d7a22fda7a9a,40,61),(0x1aca1f3e621d332cf5c,41,43),(0x869fa6344daf83e66,41,50),(0x1541c28a135fcf15c76,41,53),(0x113e7c38f71141f3f18,42,53),(0x7158bdbaec3b1cc1f8,42,57),(0x3b918307e76995fc592,43,43),(0x4f7394e5c4f1f880a452,43,61),(0x6a178433b72e131cc0a,44,60),(0x2ed68c00ee56984ea560,48,51),(0x878eee3e89135a69638,49,61),(0x667693740b3a6e3fb54,51,59),(0x106a34be48979b1a4e36,59,59),(0x1d6d7d1a252a5a26dd58,60,60)]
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
theorem conclusion : AffineWireTree.Solves t18265 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18265

namespace W113Vega13.C00.N18267
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18267
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18267.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x8bbc42561a8,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013e0131012c06]⟩,⟨2,0x9a9b3da502,0x1001010111120,[.raw 2 0x1f7755f 8 0x12f020404013502]⟩,⟨2,0x2d7e7b9710,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x1d9d6638b00,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x19676cc22aa,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0xce437f4ef8,0x110101000021,[.raw 2 0x35ddffd 8 0x13502012f020404]⟩,⟨2,0x12589e7aa08,0x100102111100,[.raw 2 0x37df55f 10 0x13e0131012c06012b02]⟩,⟨2,0x124f4f5c842,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013902]⟩,⟨2,0x7d5018ff5e,0x110010002111,[.raw 2 0x35f7fd5 6 0x13e02013102]⟩,⟨2,0xd2bf7e1b50,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0x52203b3366,0x110010001112,[.raw 2 0x35f7f57 10 0x13e020137012c012b06]⟩,⟨2,0x114cbc0983e,0x1200110101100,[.raw 2 0x1fd775f 6 0x13302013002]⟩,⟨2,0x20fb477d560,0x210010001111,[.raw 2 0x3df7f55 10 0x13e02013c0134013106]⟩,⟨2,0x612b21cc30,0x211001010011,[.raw 2 0x3d7ddf5 6 0x13002013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18267.length) := [(0x2a5debd54fd0,10,25),(0x9328cbda0b8,13,24),(0x6c4b7f5f564,13,36),(0x126b4c59a550,13,43),(0xb07076c250a,13,53),(0x119cea6a2faa,13,62),(0x4968197d8dc,15,62),(0x8f1343b60e,16,53),(0x8d3f16eb61c,17,47),(0x131d34185b0,20,36),(0x46b4643f750,20,62),(0x2d0c2447e98,21,47),(0x1322d5f2d838,22,36),(0x16341b6d532a,22,62),(0x215667758f4,24,25),(0x1b3c0bb95c0,24,35),(0x42d7d37798,24,39),(0x100488b4c48,24,47),(0x17c30340e2e,24,49),(0x310543769fc,24,51),(0x3f1ce62c7c6,24,57),(0x76d4fde9658,25,34),(0x134b61e49d4,25,50),(0x4ccdc3d3fc6,25,54),(0x6fb884bf52,25,56),(0x7e122e6e74e,25,57),(0x23455955f66,27,47),(0x4e686df2110,27,53),(0x7a90ad04afc,29,36),(0x17c30340e2e,29,44),(0x24aef6d6636,29,51),(0x358e2d234b0,29,62),(0x1ff51dce95a,30,53),(0x13145981cc4,32,32),(0xb6bd5794400,32,44),(0x23455955f66,32,47),(0x481015191a,32,53),(0xca08b978dd4,32,58),(0x5292196a74a,32,62),(0x184bc316856,33,47),(0x440176b57b4,33,53),(0x1215573761c,33,60),(0x1a9c41e81bf4,34,44),(0xbdccb62788,36,40),(0x35c11020c2ac,36,50),(0x2153650a3d,38,53),(0x232c2fa27a,38,57),(0x2f5f167291,39,53),(0x5b9e02ba98,41,53),(0x1ff5e9bf703,43,43),(0x486f2ecf8b,43,56),(0x11510ffc909c,43,57),(0xecf1d99008e,44,47),(0x182fea51a527,44,48),(0xa4a59a85568,44,49),(0x21020579d48e,44,53),(0x4401128cc5b,44,60),(0x582d5f56e7f,46,47),(0x22d2190376f,46,60),(0x3069cc74bba,47,50),(0xc3eeda30498,48,62),(0x1051e83fc68c,49,57),(0xe4ca3a70334,50,51),(0x1060fa038e08,50,60),(0x40249feadcc,51,55),(0x1573fbabaead,51,57),(0x1a43c5037eb,51,59),(0x73cb242720,51,61),(0x1de0bfa6c6c5,54,60),(0xa4a59a85568,55,58),(0xc83d3143c6a,55,60),(0x10f85c89f4d,56,56),(0xf9ecba8ff10,57,59),(0x1bed1790d3cb,59,59),(0x1765a4b41a15,59,60),(0x3384d7f87e8,61,62)]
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
theorem conclusion : AffineWireTree.Solves t18267 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18267

namespace W113Vega13.C00.N18269
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18269
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18269.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x10a9b9b6,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020135020404]⟩,⟨2,0x101eecd4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2fb370,0x1001010111120,[.raw 2 0x1f7755f 8 0x12f020404013502]⟩,⟨2,0x921aa83,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0xab75322,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013902]⟩,⟨2,0x79287f,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x7ab2c8,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0x32bf513,0x2001011010011,[.raw 2 0x3f75df5 6 0x13f02013d02]⟩,⟨2,0x2a9a207,0x2110100101100,[.raw 2 0x35df75f 6 0x13d02013f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18269.length) := [(0x45360,0,0),(0x8a97f,0,1),(0x8a920,0,2),(0x8a54a,0,3),(0x8a839,0,4),(0x8ab9d,0,5),(0x8aa5a,0,6),(0x8aab8,0,7),(0x8aa5c,0,8),(0x8ac38,0,9),(0x8a926,0,10),(0x8a8c1,0,11),(0x8a8ce,0,12),(0x453ba,1,1),(0x8a77b,1,2),(0x8a5d7,1,3),(0x8abf6,1,4),(0x8a41e,1,5),(0x8a7a7,1,6),(0x8b023,1,7),(0x8ab61,1,8),(0x8aeb3,1,9),(0x8a98f,1,10),(0x8ab12,1,11),(0x8adcd,1,12),(0x453cf,2,2),(0x8a684,2,3),(0x8ab95,2,4),(0x8a80d,2,5),(0x8a942,2,6),(0x8a954,2,7),(0x8ad30,2,8),(0x8acd6,2,9),(0x8a7d4,2,10),(0x8adc5,2,11),(0x8a9b0,2,12),(0x44c31,3,3),(0x8a633,3,4),(0x8aaa5,3,5),(0x8a78c,3,6),(0x8ab0e,3,7),(0x8b314,3,8),(0x8b11a,3,9),(0x8a7f0,3,10),(0x8b11d,3,11),(0x8a3b6,3,12),(0x3612ca7a,3,44),(0x59d0293,3,52),(0x11a9d6c2,3,54),(0x45061,4,4),(0x8b1fe,4,5),(0x8aa01,4,6),(0x8a5f3,4,7),(0x8a9b9,4,8),(0x8a843,4,9),(0x8ac7b,4,10),(0x8a9d0,4,11),(0x89f5b,4,12),(0xf48165,4,40),(0x45152,5,5),(0x8a805,5,6),(0x8ab51,5,7),(0x8a9e7,5,8),(0x8af6d,5,9),(0x8a8bf,5,10),(0x8b50a,5,11),(0x8ac23,5,12),(0x45331,6,6),(0x8ae28,6,7),(0x8a92e,6,8),(0x8afe2,6,9),(0x8a9a4,6,10),(0x8ac95,6,11),(0x8a8c8,6,12),(0x4517d,7,7),(0x8ad28,7,8),(0x89e92,7,9),(0x8a82e,7,10),(0x8a379,7,11),(0x8acbe,7,12),(0x155dab3,7,40),(0x364cb04e,7,43),(0x2b1fe90a,7,54),(0x1ebc36ae,7,59),(0x234ea3eb,7,61),(0x7c1cec64,7,62),(0x451a2,8,8),(0x8a802,8,9),(0x8ad12,8,10),(0x8a1f1,8,11),(0x8abe0,8,12),(0x44bf7,9,9),(0x8ad00,9,10),(0x8a51f,9,11),(0x8a8a8,9,12),(0x451e3,10,10),(0x8a98b,10,11),(0x8ac5c,10,12),(0x45211,11,11),(0x8a593,11,12),(0x45321,12,12),(0x78d6cf7,13,54),(0x3f2906,14,57),(0x2672dc69,15,51),(0x8cf176c,15,54),(0x584c1a8,16,54),(0x8152c77,20,51),(0xc472e7b,21,51),(0x2b989c89,22,51),(0x16f5fb0,23,51),(0x13a1432c,24,53),(0x361c92ae,24,57),(0x8ddc880,24,59),(0x152a0384,26,51),(0x4d660ec,28,51),(0x3c8b9a4,32,35),(0x856e38,34,40),(0xa78d1e1,34,43),(0x6545de6,34,62),(0x43bce8bf,35,51),(0xffe9a474,35,54),(0x592c620,35,60),(0x1874a2f1,35,61),(0x6fd76832,35,62),(0xd0b2e9,36,40),(0x28d58253,36,43),(0x13ad26625,36,54),(0x3b6b2540,36,59),(0x1caf418d,36,61),(0x6b579cd5,36,62),(0x64a60a,38,57),(0x99c866,39,51),(0x48a6aa,40,47),(0x4011b893,43,56),(0x1c664863,43,57),(0x5511662c,44,53),(0xa2a5fd,44,58),(0x3296cca,44,61),(0x1947ec4,45,47),(0x20d1e40,47,53),(0xf455797,51,57),(0x5b8be6c2,52,53),(0x2aab19e,52,54),(0x27e5991,52,58),(0x1ae1aa0b,52,63),(0x11d0f2d3,53,54),(0x6e611871,54,57),(0x1a6afe59,56,59),(0x57d4508,56,62),(0x3cabe890,57,59),(0x16313473,57,62),(0x39ed2d0e,57,63),(0x68edd21,59,60),(0x5f83887,59,63),(0x1a8ed571,60,60),(0x4555343,60,62),(0x35e501ec,61,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x19316,![6,-30,-9,-27,24,-32,-20,40,5,27,13,32,10]),(13390,![26,1,-9,40,33,-18,-1,-17,-13,-13,-14,13,35]),(55784,![8,20,-4,7,-18,-35,-9,24,28,-8,5,-40,19]),(0x1a9036,![7,4,17,5,-15,-27,9,-11,9,-37,40,34,-20]),(0x12fa39,![12,7,3,0,-11,40,-3,-34,-5,-23,-7,-12,-19]),(0x1d3b2e,![8,6,-16,-6,20,11,2,-9,-18,5,-35,3,40]),(0x816d1,![4,6,11,29,-6,11,-8,18,-40,12,10,-13,1]),(0x27869,![14,12,9,27,11,1,8,-15,-2,-40,0,-27,11]),(0x694ef,![7,1,-15,12,17,-40,-9,5,38,15,-17,-7,21]),(0x5218e,![12,32,-2,-40,-25,8,-8,6,-2,-6,-30,-17,23]),(0x3331e,![14,15,4,9,-40,-21,-9,19,15,-9,29,-4,-23]),(0x15764e,![4,0,14,25,5,0,-20,38,-40,31,0,-31,13]),(0x3e996,![3,-6,-11,-28,3,-21,-16,8,25,40,-25,27,-1]),(0x41414,![7,-5,2,40,30,-39,6,9,-7,4,-1,8,27]),(0x2dab8,![7,21,-3,-15,-30,-16,-4,40,-11,0,7,-18,23]),(31574,![2,0,10,7,-25,-36,7,3,31,-19,40,24,-34])]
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
theorem conclusion : AffineWireTree.Solves t18269 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18269

namespace W113Vega13.C00.N18270
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18270
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18270.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2a243c2c8325ae215a60c,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b02013f020404]⟩,⟨2,0x2c86428ad6d3d228a7af6,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x2569a786023b8496ba8b4,0x120100111100,[.raw 2 0x37df55f 8 0x13f020404012b02]⟩,⟨2,0x274fb72d38b462915e830,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020135020404]⟩,⟨2,0x34af308aa356c39e75a94,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x1a78c2ab2348fc5aee3cc,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013902]⟩,⟨2,0x3e82f25610801a12bdc6,0x110101210100,[.raw 2 0x35ddddf 23 0x53f053e0538053419321e2c012916203c110139020304]⟩,⟨2,0xc400b28bc42ccafba32e,0x1201011010011,[.raw 2 0x1f75df5 8 0x13b020704013f02]⟩,⟨2,0x116ff7eb95c765b93a54e,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13b02013f020704]⟩,⟨2,0x946bfbef20b10f35d726,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x834f1161f1084594880e,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013f02]⟩,⟨2,0x15cc7964072f83d5ee92c,0x1102001010011,[.raw 2 0x17fddf5 25 0x13b022d3f0a3c0f380a36052e192b021f021e0e1802172815]⟩,⟨2,0x177fb002123d213b444e,0x1101001010021,[.raw 2 0x177ddfd 12 0x13b02013f0138012f022408]⟩,⟨2,0x1390f2008b0b08b845b94,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1387cafc072d783e0ea86,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0xcdf8c7626da2ea472a5c,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013e02]⟩,⟨2,0x896532ba855271055f8,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13e02012d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18270.length) := [(0x38783d4de2a72d02fcb8,3,15),(0xd66dcac9bc060b8c3e0d4,3,26),(0xeecb6df403bd332299ec,3,33),(0x9a987acf00aadaa7e470,3,40),(0xd72191e69de05250e80c,4,40),(0x271794ecca821a90edec4,13,23),(0x1ca3c37e0112e10af0ae0,13,24),(0x1f7a496997e54e05e43d2,13,52),(0x3ab45c10d6ad31a3339aa,13,54),(0xbc95afd1c77c893c82e1e,13,59),(0xf360c8956491589fdb7e,14,47),(0x921749dbb21870b5b0b20,14,53),(0xd35e28e9e614312b802,15,40),(0x3ad7571cdf39e5043fd62,15,51),(0xd2cb4ba2c33a3594ebf6,17,47),(0xcdd255770ca473305dfe,18,56),(0x19494e1844a4e1b9c68de,20,51),(0x8320a866f944bdabf01e,21,47),(0x400bd4c91edfbae21defe,21,57),(0x448d97ca1f3e3d2938098,22,36),(0xefedc66ebca356983932,23,47),(0x297ce6fe979c00259125a,23,59),(0x2a430a56f16a80f923aa,24,38),(0x17bcdfbfeb1626c7d062,24,39),(0x11b52765b8ebb38bd99a,24,40),(0xb5bfff9f330255556763e,24,43),(0x1a743fb1f09caa5b96a24,24,51),(0x262952cd5142309b14bc6,24,52),(0x353012801190828d20784,25,46),(0xa6c93cdaa38a0ddb7321e,25,53),(0xb2dba88eb26c279fc4eae,25,54),(0x2b54fc2cf3960cd5e7a58,25,55),(0x1f0bee911a9e07db9ad08,25,59),(0x2b16544dd0befe19b7a18,25,62),(0x75cfac503fd36c2207e34,25,63),(0x7d711654950eb81e57138,26,35),(0xc5c4340695b402c75343e,26,51),(0x172c467cfb71ad27b58e,27,53),(0x57f3367c0f1d5562d58a4,28,36),(0xf8a15d72434253804c40,29,51),(0x2f901dc3bd45f9baad018,30,44),(0x10558405fe7b3860c75c2,30,45),(0x3cf18453ca94d7b702c48,30,54),(0x18b6c38de6b6cb12c1638,31,52),(0x941b5f4e319371a48eb88,31,63),(0x2c8cb62d82690926e1ee4,32,32),(0x80266ace88f44c44551e8,32,35),(0x260973afecb8688285588,32,58),(0x15a18c4ab677acd817ec6,32,63),(0xaa5c8142603a95e522fd4,33,35),(0x52acb1dadb14c6829dc0,33,51),(0x12caa74f13e551d87b7496,33,53),(0xbf080c74cb0a8539d25,38,53),(0x33aa28e812a0bb61bd3d,38,54),(0xc3d1bf9eb4b0732c95a8,39,43),(0x423d1d7299c7333568ff,39,45),(0x26226ffd7ef1cb660921,39,53),(0x4abf0f48b296ebdc0c3f,39,59),(0x544fbc9b5ec4380b39,40,54),(0x8b86ad44eb4e8c3c8f5f,40,56),(0x3f24526f3b5abc5167c,40,63),(0x1381515170a01fb7670e2,43,43),(0xdc1727fec6f62d578b045,43,54),(0x26c4e7780b5c3047c4237,43,59),(0xb2511f99f6def7214e5b,44,53),(0x95a5d2b77ff6032e570a4,44,60),(0x74852fae776c8ae7d08d0,45,45),(0xb4a83d152fce2ea41c53b,45,54),(0x257d27014d798587c8efd,47,47),(0x791a95943bfa61f1d50a6,51,54),(0x7ac97680fb50ad2ecc49e,52,52),(0x1074f69267dd22c103953f,57,62),(0x8a7d3efe2f32183e754de,59,59),(0x21056dc678035c191fced,59,62),(0x6f423b1af802b3c898e26,60,62)]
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
theorem conclusion : AffineWireTree.Solves t18270 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18270

namespace W113Vega13.C00.N18272
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18272
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18272.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xc0a10ed5a7035a,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013c0131012c06]⟩,⟨2,0x35e1047d23888e,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0xf6db33fd41dbc,0x1001010111120,[.raw 2 0x1f7755f 8 0x12f020404013502]⟩,⟨2,0x3df2f27d8940e0,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x5542b5ad537e06,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x27c8486cd4e1e,0x110101000021,[.raw 2 0x35ddffd 8 0x13502012f020404]⟩,⟨2,0x2bfe2e9fbd4712,0x20110101100,[.raw 2 0x3fd775f 8 0x13b020130020c04]⟩,⟨2,0x175768a9d1f7e2,0x10110201100,[.raw 2 0x3dd7f5f 16 0x13b02013c013901310130012c020c0c]⟩,⟨2,0x11a00485ec7328,0x100102111100,[.raw 2 0x37df55f 10 0x13c0131012c06012b02]⟩,⟨2,0x2fc9993749277a,0x1020110101100,[.raw 2 0x1fd775f 8 0x13b020c04013002]⟩,⟨2,0x3307aa17b9716,0x1011010001211,[.raw 2 0x1d77f75 10 0x13c0132013106012c02]⟩,⟨2,0x59b9b26e9807e,0x110010002111,[.raw 2 0x35f7fd5 6 0x13c02013102]⟩,⟨2,0x23c089c2170982,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x1a3abe48d8d8f2,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0x1debc0d5875e7a,0x110010001211,[.raw 2 0x35f7f75 10 0x13c0201320131012c06]⟩,⟨2,0x29e6fda99df37a,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013902]⟩,⟨2,0x14c4086bd9b2cc,0x1121001010011,[.raw 2 0x177ddf5 8 0x130020c04013b02]⟩,⟨2,0x28f775ead8e5c,0x1101001210011,[.raw 2 0x177ddf5 16 0x13c013901310130012c020c0c013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18272.length) := [(0x1592d343d99a84c,3,32),(0x313d1ee9536e4,10,25),(0x187f2f3f522f00,12,25),(0x1c1a50cac31968,13,13),(0x38dd376c2b8bf8,13,24),(0x1bab23ea069e4a0,13,43),(0x845e8e0efb6060,13,50),(0x469e29e7d90e5e,13,54),(0x528b4a11017a,13,55),(0x173503c0fb9bfbc,13,60),(0x9b7473e13c3394,14,36),(0xaf9d98c0bcb820,14,53),(0x4c315ad83d28bc,14,60),(0x13b480331551168,15,49),(0x1154a49d00608a4,15,60),(0xdfdb473192bcb8,17,47),(0x6b6672be05ef9e,17,58),(0x81fdf6ca76430,17,60),(0x967b6b7b5ced8,18,47),(0xe32b527639b7a,18,58),(0x1f308db0c72ee0,19,60),(0x89fb429107f73e,21,47),(0x259ea635aa71008,22,36),(0x20daf14e80a1d86,22,60),(0x9f55062d6ba8b4,23,35),(0x459db5cade028e,23,47),(0x4a752b135346e,24,38),(0xe5d45418542352,24,43),(0xdc227fceaf420c,24,48),(0x94e9db9e4a9464,24,52),(0x1e564ed870ed24,25,34),(0xa229587adab9cc,25,35),(0x7a9db821fa33a,25,39),(0x36bfab9f5a454,25,40),(0x677e756690b516,25,43),(0xaca96d55f59dbc,25,48),(0xc363e772800418,25,50),(0x3aaeeabd518f42,25,52),(0xff00a1239cb9e4,25,55),(0x835b3b96bbffde,27,53),(0x2fdf28405d472,28,44),(0x4411831d4562bc,29,53),(0x30498ba5606e40,29,60),(0x1d6cb2d5f058d88,31,35),(0x1488db708fac45e,32,44),(0x139034561c00678,32,60),(0x1e6a6540787eecc,33,53),(0x9fbabdbff4c40,33,60),(0x3340573369e6ba6,34,44),(0x23979ca110f2a54,35,59),(0x8854439f3da7e2,36,43),(0x37cc52f7e7b46,36,50),(0x1b4a66a94c3365,39,44),(0x85d9f5fc391eb,39,54),(0x222938fa391bf,40,53),(0x21124c3eb513d1c,43,59),(0x2f113ad7e644f28,44,48),(0x3cf0546fc4ffe0,44,54),(0x4c4c7a9b21680e,44,59),(0x2159af743b1c0f,45,59),(0x3844e28d2f6fa1,46,59),(0xc58d8f46718b7f,47,47),(0xc60e68e143f9d0,47,51),(0xaed8a2b4558a14,47,57),(0x22f51f5dfa91c,48,58),(0x154b9d2ad381cbc,48,60),(0x11d25867f107f9,49,49),(0x32534d2165a5bf5,50,51),(0x14aeb49815a6f9d,51,52),(0x1a9791863683bda,51,55),(0x1083d5fbbd854bc,54,58),(0x191107af9c47d4c,55,58),(0x33d036f711e0db,57,57),(0x2b951499e7a0dce,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t18272 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18272

namespace W113Vega13.C00.N18274
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18274
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18274.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x18a78c53162199de,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x2a5232598e09e02,0x1001010201110,[.raw 2 0x1f77f57 31 0x12f020a3d053c0a3b0f370a350a341930142c01281e2414230a220220281b]⟩,⟨2,0x1181d0950824e676,0x20110101100,[.raw 2 0x3fd775f 8 0x13b020130020c04]⟩,⟨2,0x10e53140c06547ee,0x1002110101100,[.raw 2 0x1fd775f 10 0x13c0136013306013002]⟩,⟨2,0x212064e3b5a122e,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13b0201390130012c020c02030a]⟩,⟨2,0x611ed2c067fdbf4,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xd4f49ebf8010b2,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0x46ce384b7c5f086,0x2110010001111,[.raw 2 0x35f7f55 8 0x134020304013c02]⟩,⟨2,0xfdb405c168a7fa2,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013902]⟩,⟨2,0x7e62c699bfb778e,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x2905d59a503e59e,0x1121001010011,[.raw 2 0x177ddf5 8 0x130020c04013b02]⟩,⟨2,0x341a4341c1687b8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x303eb1378404284,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013c02]⟩,⟨2,0x37238e0055c9a,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013a02]⟩,⟨2,0x35b0bf1c0378346,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0x15abaec30c0279dc,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18274.length) := [(0x12e3d703a59790e8,3,15),(0x2cd66de97254505c,3,22),(0x6cfdcb93d54df180,3,35),(0x9a0888d2be5b826,3,40),(0x4d008bd537153764,3,52),(0x22874949677342b0,3,61),(0x95d36ee03a13c20,13,13),(0xbd04ade02c2b20,13,14),(0x6bc94b85688174,13,40),(0x3579cb1d7fa8b526,13,52),(0x20a52b9da0da870,13,61),(0x188f6541b1d5296,14,48),(0x741fdf5e32c27b4,14,56),(0x1c7354e09aa48486,15,51),(0x30a070eba2564cd8,15,61),(0x20df562012435a5c,16,54),(0x18745b7cb83ed8f8,16,61),(0x980504b1c82d839c,17,36),(0x1d0dd88674f2319c,17,47),(0x6ddc7d19e58c7a0,18,57),(0x58b5d9bf626ee420,22,51),(0x1d0c274ea17fefa0,22,61),(0x3a0ab565bddba624,24,53),(0x409921467ba4a260,24,57),(0xc053935814e66ea,25,54),(0xdc6750f60288bde,25,61),(0x404756a419028a,29,44),(0x233991d8c3080fe,29,53),(0x18baa3763fc2e8e6,31,52),(0x18947b4cf8ee59cc,32,44),(0xcbbb09533a70eea,32,47),(0x6d875ceba69bf864,32,51),(0x1117b9c9b6b1058c,32,53),(0x27c252d4c19e6d58,32,59),(0x16547be9920f71e,33,52),(0x2dfefee5c68b16a4,35,35),(0x1693ee6d10b7baa4,35,46),(0xbc1b5353e451208a,35,54),(0xc3bfe74777145d82,35,58),(0x1a0785026c97be76,35,59),(0x7cad278d49f064be,35,61),(0x4bbf22a842814e18,36,54),(0x61a0d91cb52e74a,38,58),(0xc2bb0db8bb0c49,39,53),(0xb0fefb169f5224,40,56),(0x1066ad06901a49a,40,61),(0x45182af289f6d1f6,43,61),(0x1d305f9c5e9c6a10,44,46),(0x2ae38654519a5f76,44,48),(0x8d917073047d4482,44,53),(0x5d45559caab2874,44,54),(0x35c9c3f247c16a0e,47,47),(0x239cee0c499c082,47,49),(0xa9175920d0f0911d,47,51),(0x1dad635cbd65d211,47,53),(0x14b98c9c50c9b2f5,47,55),(0x2c721211dd9a9602,47,61),(0x27d5f26bc756375e,48,51),(0x148229ed57981016,50,51),(0x4290d0f967a4de0e,50,53),(0x1b4319452389f1d6,50,58),(0x49c268f5b86872d4,51,52),(0x6831e855d8d734bb,51,55),(0xb28f7081dc41da5f,53,53),(0x49c48882dae966c0,53,54),(0xf011de8db3b822d,54,56),(0x2a4b46af58db3e68,54,59),(0x14fde0086b3128e5,55,57),(0x3144006d27670e49,55,59),(0x6b4eb180c988baa2,57,57),(0x6370e0dd40e31b1,57,58),(0x2396b354b26aae27,57,60),(0xb8feabb86177d3f,57,61),(0x1f13064519d2e47,58,60),(0x1c7d1f95026c44fe,59,59),(0x49ec8a1f3dd19edb,59,61)]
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
theorem conclusion : AffineWireTree.Solves t18274 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18274

namespace W113Vega13.C00.N18275
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18275
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18275.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x302de,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x1cf9d,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,16875,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x237d7,0x1012011000011,[.raw 2 0x1df5ff5 10 0x12b02013d0136012c06]⟩,⟨2,9331,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x1f089,0x20110101100,[.raw 2 0x3fd775f 8 0x13b020130020c04]⟩,⟨2,34153,0x1020110101100,[.raw 2 0x1fd775f 8 0x13b020c04013002]⟩,⟨2,90252,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0x2c80b,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013902]⟩,⟨2,6346,0x102100111100,[.raw 2 0x37df55f 10 0x13d0136012c06012b02]⟩,⟨2,12334,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,38761,0x1121001010011,[.raw 2 0x177ddf5 8 0x130020c04013b02]⟩,⟨2,21157,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18275.length) := [(2951,0,0),(4339,0,1),(1183,0,2),(3372,0,3),(2647,0,4),(2482,0,5),(2084,0,6),(3816,0,7),(3070,0,8),(2980,0,9),(2399,0,10),(2710,0,11),(4461,0,12),(0x8aab3,0,47),(2660,1,1),(3142,1,2),(2997,1,3),(1236,1,4),(1431,1,5),(2639,1,6),(3485,1,7),(3067,1,8),(2603,1,9),(3726,1,10),(3659,1,11),(3920,1,12),(2935,2,2),(2758,2,3),(2072,2,4),(1706,2,5),(4377,2,6),(3389,2,7),(2291,2,8),(2554,2,9),(5688,2,10),(4661,2,11),(1674,2,12),(1825,3,3),(3425,3,4),(2795,3,5),(3388,3,6),(2868,3,7),(3175,3,8),(3084,3,9),(3385,3,10),(3296,3,11),(2929,3,12),(74375,3,13),(0x604f1f,3,35),(0x34897f,3,36),(0x3a5d32,3,44),(0x221be4,3,47),(0x304ad2,3,52),(0xf9e5c,3,53),(0x3d1a4,3,57),(0x28fd4e,3,59),(62392,3,60),(0x20b23f,3,61),(2980,4,4),(4415,4,5),(3257,4,6),(2561,4,7),(3282,4,8),(4266,4,9),(1194,4,10),(2751,4,11),(3700,4,12),(0x109af6,4,43),(3453,5,5),(2262,5,6),(2199,5,7),(4280,5,8),(3777,5,9),(375,5,10),(436,5,11),(2765,5,12),(2106,6,6),(3088,6,7),(2539,6,8),(2817,6,9),(4661,6,10),(4318,6,11),(2245,6,12),(0x4760b,6,61),(2004,7,7),(2399,7,8),(2838,7,9),(3919,7,10),(3682,7,11),(3237,7,12),(0x4297d,7,60),(2021,8,8),(3390,8,9),(1883,8,10),(1959,8,11),(3252,8,12),(1930,9,9),(1671,9,10),(2733,9,11),(3778,9,12),(3665,10,10),(5393,10,11),(1328,10,12),(2742,11,11),(3057,11,12),(2585,12,12),(0x691dd,13,54),(78841,14,59),(0x1a749,17,36),(0x41721,17,56),(0x61e16,18,36),(0x1cd98,18,47),(44539,18,59),(39597,23,47),(42050,23,61),(0x1913e3,24,35),(0x1bc01,24,47),(0xaf5ce,24,51),(81940,24,53),(0x32586,24,57),(0x342de,24,61),(88527,25,52),(0x2fa87,25,54),(54456,25,61),(32837,26,47),(0x46664,26,51),(57549,31,35),(0x103331,32,51),(0xa46a9,32,53),(0x650f4,34,51),(0x1915a,35,36),(0x37c0cb,35,45),(60329,35,47),(0x44f72,35,51),(66254,35,54),(0x300f3,36,49),(0x15d783,36,54),(28770,43,44),(85478,43,52),(0xc3817,43,59),(0x84a4a,44,51),(0x2ad452,44,53),(0x39b3d,44,61),(0x30517,45,52),(0xef40f,45,59),(0x10e981,45,61),(0x74950,47,51),(1065,47,52),(0x7333e,47,54),(0x4963f,47,55),(0x31faa,49,59),(0x17a96e,50,51),(0x6b3fe,51,52),(0x1e0e3,51,55),(0x26b95,51,61),(0x1447f3,52,53),(0x17100f,53,54),(0x10b784,54,59),(0x5ea7b,56,60),(0x26ead,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(35,![32,-15,-40,0,28,27,-15,8,-2,12,-39,-23,17]),(564,![12,-20,-7,1,40,-37,-9,20,-6,22,-7,24,34]),(827,![30,27,-40,0,-10,11,-26,-12,23,0,-37,-23,34]),(1789,![35,36,4,-1,-40,-40,-6,23,-13,-16,31,14,3]),(1040,![14,-7,-22,0,16,3,-13,6,-17,40,-29,14,16]),(290,![4,1,8,2,9,-34,20,12,-26,-6,25,40,15]),(929,![4,23,-6,-3,17,-23,-7,-5,-1,27,-35,16,40]),(1082,![22,-16,-40,20,10,29,-16,-2,11,11,-20,-27,-1]),(2470,![17,-2,-19,40,21,-31,21,-19,6,-5,22,21,-11])]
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
theorem conclusion : AffineWireTree.Solves t18275 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18275

namespace W113Vega13.C00.N18277
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18277
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18277.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1e89578668f360563a,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020138020404]⟩,⟨2,0x54f5da1d75ae8f3c32,0x110201000110,[.raw 2 0x35fdfd7 8 0x139020137020704]⟩,⟨2,0x5d74b16a0e5699244,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x524e6236d07e502e8,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x2905696162eb151462,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0xad058d864c42aeda8,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩,⟨2,0xf731575c461108442,0x1200110101100,[.raw 2 0x1fd775f 6 0x13302013002]⟩,⟨2,0x2b05441770dd0c2054,0x2100100111100,[.raw 2 0x37df55f 8 0x138020404012b02]⟩,⟨2,0x44c046f64c6bec65e,0x211001010011,[.raw 2 0x3d7ddf5 6 0x13002013302]⟩,⟨2,0x1f1d4381d253bc48c4,0x211011010011,[.raw 2 0x3d75df5 8 0x130020704013802]⟩,⟨2,0x1f9bb73903c4bf8c5e,0x110201001011,[.raw 2 0x35fdf75 19 0x13502030405340a2c0a2b0a22021d08180f0d]⟩,⟨2,0xd3cb116bdada6dafc,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xd834c4145055cfb44,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0x21e7a5746a944ca8c,0x110211000110,[.raw 2 0x35f5fd7 8 0x139020704013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18277.length) := [(0x153f43dcaea9167ac0,0,40),(0x1b515f731c9f81ac220,3,13),(0x22da1c90577e087c60,3,14),(0x16ad028d487998b718,3,26),(0x2f65709337c3a12ba4,3,32),(0xb8902fd37405ba4bc,3,33),(0xc70fb5cca6121784c,3,45),(0x1c9d2f90986d674f06,3,52),(0x182149dc24f1dba04,7,14),(0xd8efc0ac2706aeef8,7,38),(0x98c473c089eec3c738,7,50),(0xeb146a7220d703a50,13,13),(0x50965dce9661e1167a,13,44),(0x5b1e664acdc1f5e8f8,13,45),(0x3e656cd060b68f99ac,13,48),(0x140eefef6a35aa6af8,15,52),(0x54c9a2ec9825f4fac2,15,54),(0xae404b11d1614dbb3c,15,56),(0x2d43d92511ccdc1d4,16,32),(0x54c386590af00668e4,16,35),(0x1897ff6047cf92c7e2,16,45),(0x228024ba64b186729c,20,35),(0xbafd67f414497a13a,21,54),(0xa24e08fe339de87cf4,22,35),(0x1994c9cf22bbffb700,22,54),(0xfc78958488e26061d4,23,35),(0x17e398162759f5404,23,40),(0x2321014dfb0ba755c8,23,53),(0x273d53d38663dea59c,24,24),(0x139a7c885f237c176,24,38),(0x114a1ecbbad4f40b70,24,40),(0x56dc619b8b6ae86a72,24,46),(0x486c8ea1b6149362,25,38),(0x25539da29d7c8f3464,25,47),(0x3edcdf64cbfcce3466,25,54),(0x269e8807ce58405e04,25,56),(0xfc29aa86ea0847b054,26,56),(0x7d848eff23dbe5a63e,29,44),(0x27015c3e5df476ff74,29,56),(0x3be56ec5d80c830984,31,35),(0x18aacd4b68f282a0dc,31,53),(0xa62ab53d7cf1056090,31,54),(0x3329939e4577ff6e00,32,34),(0x8878180cc5d5255074,32,35),(0x240c311bb235e372b30,32,36),(0x1b7c0ae2c758ebfb0,32,40),(0xe3a0a9b59988095aa,32,43),(0x6c190694e70c94eb52,32,47),(0xae564954a2f2dad1de,32,53),(0x3679cfc05e7a997be0,33,35),(0x12bcb2ef515ea05b6,33,40),(0x913a4294e6a0a7c1bc,33,53),(0x3b6debd19455cafee,33,54),(0x607a46a4c83cb71f36,33,56),(0x46d96c84e85dd20ff9e,34,45),(0x42d1fbdede803ccbe1e,35,43),(0x153b729d85f075f2a48,35,49),(0x11fdedb29250c2a82,36,40),(0x4ddec03792889e64b9e,36,43),(0xb4c5d9cf7e319b87e,36,52),(0xa4ea49f3116f09c8d6,36,56),(0x168025effad035da,40,40),(0x396949ceba9f3a7db,40,44),(0x8fef6d9492861541,40,54),(0x38d03b3a73d5cbd0,40,55),(0x4642cd500ee8f9441,41,54),(0x1bd3ad3d568ff6f32e4,43,43),(0x6378dd4a71a93890d6,43,54),(0x4ba6219f8149b3510a,44,47),(0xd65801edd65ce7c597,44,53),(0x4244e90775921e532d,44,56),(0x2050a00b74d266ff0e,47,47),(0x27cca72e313d83ff355,47,57),(0x757167078dd3c51c58,48,48),(0x2698d0d62ee31010ee,51,52),(0xd7526e49d8710b5677,51,56),(0xc45b093b6b82df658b,53,53),(0xa503a6e4eaa520e148,53,56)]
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
theorem conclusion : AffineWireTree.Solves t18277 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18277

namespace W113Vega13.C00.N18278
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18278
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18278.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x27f2f5b10e877d58,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020138020404]⟩,⟨2,0x9f56d52d416f97a,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x3ec341aa9c74f182,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x1ef7baa9bfbbb306,0x1001010111102,[.raw 2 0x1f7755f 27 0x1939053805360a320a2c02210220021a0218020e0a061917013502]⟩,⟨2,0x497a583664c0ac4,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x15d1f76a2f7fe126,0x2100100111100,[.raw 2 0x37df55f 8 0x138020404012b02]⟩,⟨2,0xf60c72b82caddb8,0x1200110101100,[.raw 2 0x1fd775f 6 0x13302013002]⟩,⟨2,0x35d85434e595f3cc,0x211001010011,[.raw 2 0x3d7ddf5 6 0x13002013302]⟩,⟨2,0x4013f5709c58417e,0x110101000112,[.raw 2 0x35ddfd7 23 0xa38053614350a320f2c052b0621021b02152313013902]⟩,⟨2,0xddf76d1cbd06168,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩,⟨2,0x3161c50e8ebee48a,0x110101200110,[.raw 2 0x35ddfd7 25 0x1435053205300a2f142c052b0a230420041402101915013902]⟩,⟨2,0xc15c649f855080,0x110101210001,[.raw 2 0x35dddfd 23 0x1439143505320f2c0a2b0a220620021d020f1413012f02]⟩,⟨2,0x316e33afccfd1ab6,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18278.length) := [(0x1430d1952ae2e0ca,1,56),(0xc8325f4ee9d5f164,3,13),(0x14be3378eaf2d348,3,33),(0x20ed7833dacd796,7,38),(0xbd85b215ec1d86,7,40),(0x16eb2d2fc79b5fd4,13,13),(0x4cf70bcaaa856dc,13,44),(0x4558b4bb5fde991a,13,47),(0x176489f84ea6f2b0,13,48),(0x1204efaa8b8fc398,13,56),(0x23a878ee5a7c0b5e,14,44),(0x3a7bac2d0fff8b4e,14,53),(0x3cdc4a7dfd2e8a0e,15,43),(0x2be18deab0540fc,15,47),(0x7a4917715a78faa4,15,56),(0xcb6fc566a3718620,16,45),(0x57f86e250cb83bc6,16,54),(0xc56b90d4e2705124,16,56),(0x3c582f6aecbcb2fc,19,47),(0x92f9d9d9f88509d8,20,43),(0x5a6750552269904,21,36),(0xe362eabaa112d6c,21,53),(0x14ee00614605aaf50,22,36),(0x9c8c40e977da517c,22,45),(0x16eb053f76a95fe4,23,35),(0x3b69be8cb6584d18,24,34),(0x4cdd3d34e029b540,24,35),(0x13b7beef2bb6a5cc,24,37),(0x6fa8aa679e0a1b4,24,38),(0x34ff6452a1608aa,24,40),(0x98ff53f9eca8675e,24,46),(0x99966bb3b289403e,24,51),(0x675e639dc7d58c8c,24,52),(0x56eea64231b22bae,24,56),(0xa7b142549567860,25,32),(0xc1bbc4abe0a40370,25,35),(0x3348df944988368,25,38),(0x1d56155f0034520,25,40),(0x7375f28d15666128,25,43),(0x294dd7c0be06306,25,48),(0x756df9b588db9e4c,25,56),(0xc74d0ff097907368,26,47),(0x888627c40836c60a,26,56),(0x4e57bb44e662c55a,27,53),(0x1bb2db2763ccc181c,29,44),(0x3fe754068546fb2,29,56),(0x4b3fcf7d732fd014,30,32),(0x8a2f9039b884a04e,30,43),(0x938682a3fe22dbe,30,54),(0x231f7b77777b5e24,30,56),(0x453de42a489d5484,31,35),(0x586afcfcab45d4a,31,53),(0x14043172035b224ec,32,35),(0x26f62298083b627f8,32,36),(0x5c6ad98db110b35c,32,47),(0x64899fc317b7f0e4,32,54),(0x88b6c18f7f7a41fc,33,53),(0x7610c9ff0a81ae98,33,56),(0x3b805632100cbd0,35,49),(0x748d8de65db9400,36,40),(0x371a68463f71af9,38,47),(0xc0d0d0f696b86c9,38,53),(0x923b0a2f29bbc08,39,44),(0xb2595a0e77e3a80,39,47),(0x98c3b8997cdcde,40,44),(0x21f0d28469d032c,41,45),(0xdf242ce807f17f,41,47),(0x459181d7c6999d4,42,45),(0x3232901009be436d,43,43),(0x5ab0478039b9c817,43,46),(0xf64cc93a2eb6dbc0,44,54),(0x258c72c5dbf081cde,44,56),(0xb2df2449d6108269,45,52),(0x40c1b0410afef8ff,46,46),(0x108469713e9110745,47,48),(0x97738e8d1b23a2e8,48,48),(0x1a5fb5dd8eea4651,52,52),(0x355a75577005c7f2,52,56),(0x15c0b85692700e07d,57,57)]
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
theorem conclusion : AffineWireTree.Solves t18278 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18278

namespace W113Vega13.C00.N18280
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18280
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18280.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x15f0d663928a18c54c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x2b83a8cc988a47a418,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x669da903b0ed55cbf8,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020135020404]⟩,⟨2,0x3e8de8e6fd9c7a9af0,0x110201001011,[.raw 2 0x35fdf75 33 0x13502030419371936193501af3201962c0429012832220a1d0a19018c1802c517]⟩,⟨2,0xefd9b8e023ac14928,0x110101010021,[.raw 2 0x35dddfd 8 0x135020404012f02]⟩,⟨2,0x2131814232a83ce088,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x26da86fde47c2eced0,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0x35938f3ca8d2a94768,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x3231c683b2d31487e4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xf34b90f0aff28fa6c,0x211001010011,[.raw 2 0x3d7ddf5 6 0x13002013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18280.length) := [(0x964405eae0b4f109e0,3,18),(0x1e7e9af935dc08bbb48,3,22),(0xf78f72c6c7db6c65d8,3,32),(0x2237bcdf1ce00028648,3,52),(0x16b034baa46a1ab39dc,3,54),(0x24a7dfe61c912d2cfc,4,40),(0x74b66d006305d7c390,10,24),(0x2230cd121ff55866360,10,46),(0xccd59bb7105e1c3b8,13,43),(0x7d9c1e5152e921e074,13,50),(0x57c3e10a70f227e8d0,13,52),(0x29b085a82209aa2cc8,13,53),(0x15e4f1f658e4d13dd78,14,34),(0x17ccf4b7bac415224,14,52),(0x7ef510ebd9af314d0,14,53),(0xe468b926d5adb83fc,14,54),(0x8ee7f2b9b51ca8f44,14,55),(0x50ea9961781f77d134,16,50),(0xc34a709f3c1e933dd4,17,54),(0x1098ea07f7e425630,18,35),(0x83c22ae986e3f5f90,18,47),(0x3cebd1f3ef871e4474,18,48),(0x370f2ea91e2e75f732,21,55),(0xe86b81970b9764da38,22,35),(0x7c484e2b18f983395c,22,51),(0x1cdc43824d92974c50,23,34),(0xb16344c39aabbbcb9c,23,53),(0x35fb65aa2452025e56,23,55),(0x360ebb4999a6607924,24,24),(0x66f69a47f4c47c54,24,38),(0xb2e32fba951dfe43c,24,40),(0x139ee6cdd124ab6d7b0,24,50),(0xc642148cc2b8119322,24,55),(0xcf5d0a97d2e77a2b94,25,43),(0x48aeb1d0a1ca160694,25,50),(0x2fa9a0b3e6c2caa18,26,35),(0x355fe87db8cb11eaa2,27,53),(0x5cf5eb095ff580b938,27,55),(0x6d88ff9b39c1936ac,29,29),(0x87177c68d13d2cff6e,29,53),(0x7cd21abbf0ff4632f8,29,54),(0x4b3cab3736fb597af8,31,35),(0x34b216237d24e4f98c,31,52),(0x2037e01274605d2efa,31,53),(0xbe630c923e73bcdf0,32,32),(0xb382b9eee0fb009a40,32,34),(0x790e304b6204d0f368,32,35),(0x17620885ee94f5cc0d0,32,36),(0x4db5c661f45c9abe3e,32,55),(0xcab758d0fe1ea44700,33,52),(0x2161e1d7081cc5ff34,33,53),(0xb866065d22031b2e46,33,55),(0x17e0be192edfbfe09b4,34,45),(0xc4c3bc409277370f0c,34,46),(0x6bc0c5ab595559bd9c,34,50),(0x12556fd1093c7e616e0,35,46),(0x28022e3137341c010c0,35,51),(0xdb9103534c40b19b8,36,40),(0x20465ba7604d3e73a,38,46),(0x79c4eec3c10ca528a,38,55),(0xe441856ed915eca,39,52),(0x663ad6fc1119161e,40,40),(0x6b81b76854d76ffde,40,43),(0x13d09ca14204803d70,40,50),(0x5bbca84bf53ed454,40,52),(0x3c2fe28f131d2fc57,40,55),(0x14b8eaad8845d535d,42,53),(0x853db1500c52c8042e,43,52),(0x3df3e9d94707c9db9e,44,55),(0x801e4bf49fd7331d0e,45,55),(0x9b936e129cc1fbd57a,46,48),(0x948a937252d4aa266a,46,49),(0x1e801f3194eb76e3ae,46,54),(0x9443deaef067bb7304,47,51),(0x6eef70aea9feb5ecdc,47,54),(0x10c40f10d6f924e9951,48,48),(0x46917a523c1c5e36e6,48,54),(0x290e4d8e72ab74f84c6,50,53),(0xb185562257dca80b2c,50,54),(0x2992716235dc02c3205,50,55),(0x8894029d06179ccfc8,52,52),(0x12b67778376cac4c398,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t18280 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18280

namespace W113Vega13.C00.N18285
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18285
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18285.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x6687637,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x5df596f,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0xbf15061,0x110201000110,[.raw 2 0x35fdfd7 8 0x138020137020704]⟩,⟨2,0x63be4d6,0x1200110101100,[.raw 2 0x1fd775f 6 0x13302013002]⟩,⟨2,0x454ece0,0x2100110101100,[.raw 2 0x37d775f 10 0x13302013a0131013006]⟩,⟨2,0x439555,0x211001010011,[.raw 2 0x3d7ddf5 6 0x13002013302]⟩,⟨2,0x253847c,0x111001010021,[.raw 2 0x357ddfd 8 0x13002012f022404]⟩,⟨2,0x7bcb57f,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x277950b,0x110211000110,[.raw 2 0x35f5fd7 8 0x138020704013702]⟩,⟨2,0xf60a6d,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x39c2a37,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0x7733f44,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18285.length) := [(0xcdc9f,0,0),(0x19baaa,0,1),(0x19b91d,0,2),(0x19b976,0,3),(0x19b8ff,0,4),(0x19bae0,0,5),(0x19bb05,0,6),(0x19baa5,0,7),(0x19bade,0,8),(0x19ba07,0,9),(0x19b9f0,0,10),(0x19b90a,0,11),(0x19ba5c,0,12),(0xcdc93,1,1),(0x19bca3,1,2),(0x19ba4c,1,3),(0x19bb41,1,4),(0x19b9f9,1,5),(0x19b7dd,1,6),(0x19b817,1,7),(0x19bb8b,1,8),(0x19b7f5,1,9),(0x19bcaa,1,10),(0x19b976,1,11),(0x19b690,1,12),(0xcdc10,2,2),(0x19b983,2,3),(0x19b710,2,4),(0x19b9a7,2,5),(0x19bd48,2,6),(0x19bb66,2,7),(0x19b91b,2,8),(0x19bb20,2,9),(0x19b8e9,2,10),(0x19bbb1,2,11),(0x19bc17,2,12),(0xcdad6,3,3),(0x19b947,3,4),(0x19bada,3,5),(0x19b789,3,6),(0x19bb47,3,7),(0x19bd04,3,8),(0x19bc4b,3,9),(0x19ba36,3,10),(0x19ba8e,3,11),(0x19b828,3,12),(0x108aa0e7,3,38),(0x5d6bead,3,40),(0x1be21077,3,44),(0x827b35ec,3,46),(0x4b57acca,3,58),(0x17e17881b,3,59),(0xcdbd5,4,4),(0x19bb09,4,5),(0x19bcb6,4,6),(0x19bc00,4,7),(0x19ba55,4,8),(0x19bb72,4,9),(0x19b91d,4,10),(0x19b9b3,4,11),(0x19bbd5,4,12),(0xcdc9b,5,5),(0x19b9c9,5,6),(0x19bac5,5,7),(0x19b8a9,5,8),(0x19bbf0,5,9),(0x19b853,5,10),(0x19bb6e,5,11),(0x19bc39,5,12),(0xcda8e,6,6),(0x19b938,6,7),(0x19bc15,6,8),(0x19baa2,6,9),(0x19bb93,6,10),(0x19baf5,6,11),(0x19b5f7,6,12),(0xcdc50,7,7),(0x19ba81,7,8),(0x19b734,7,9),(0x19bc03,7,10),(0x19b8a7,7,11),(0x19b921,7,12),(0xa4980da,7,38),(0x18afee41,7,56),(0x3e34b66f,7,58),(0xc1a74eb8,7,59),(0xcdb40,8,8),(0x19bb78,8,9),(0x19b759,8,10),(0x19bb92,8,11),(0x19be47,8,12),(0xcda41,9,9),(0x19bd87,9,10),(0x19b6bf,9,11),(0x19b841,9,12),(0xcdb29,10,10),(0x19bcb4,10,11),(0x19bdde,10,12),(0xcdbba,11,11),(0x19b722,11,12),(0x50d3cea,11,53),(0xcda6d,12,12),(0x3ef4099,12,51),(0x1c2ba4,13,54),(0x66184b,13,58),(0x9eb53fb,15,46),(0x2c4d35b,15,53),(0x11e3c220,15,58),(0xb52169b,20,35),(0x1942f24a,20,51),(0x54a661,22,51),(0x5ad8f85,22,58),(0xe01940a,23,35),(0x515a49b,24,24),(0x2c611ecd,24,35),(0x212f7ed,24,40),(0xbd9e304,24,53),(0x21685ff5,24,54),(0x72e41f,25,40),(0x2119017,27,58),(0x557e176,29,35),(0x3b79115,31,35),(0x4cabee3,31,58),(0x236c630c,32,53),(0x526fe60,34,38),(0x9b86d909,34,44),(0x1bf8fe39,34,45),(0x2023d76,34,46),(0x29176a3f,34,51),(0x19d3a73c,34,56),(0xdff7243a,34,59),(0x199cf0,35,39),(0x1d6cc4a,35,40),(0x67ce1f,35,41),(0x6d56d064,35,43),(0x1a5a3018,35,46),(0x8f1726a6,35,47),(0x1876aeb6,35,53),(0xde998f,38,46),(0x929945,38,53),(0x197c8cf,38,54),(0x335aea,39,51),(0x65200b,39,58),(0x168b5cb,40,46),(0x7f8511,40,47),(0x2e2ce59,40,54),(0x2671847,40,58),(0x1205ce4b,43,58),(0x2add4666,45,53),(0x2f8a1f2,45,54),(0x2973f355,45,58),(0x1b0f20ac,46,47),(0x164c626e,47,51),(0x5dc03bdc,47,58),(0x26d98459,48,53),(0x2aea15b,51,51),(0x1d2be7c,51,54),(0x168dff0d,51,55),(0x2c373bf,52,58),(0x2091ebb5,53,56),(0x6ea40de9,54,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3ae78,![12,-3,16,-11,22,-20,-19,-5,-16,15,-16,40,8]),(0x1e43b5,![40,-31,-35,5,2,9,-19,18,5,8,8,-2,9]),(0x84a8f,![14,-31,34,21,34,3,-21,-31,3,-40,30,-13,-30]),(0x65248,![9,-1,-19,6,6,2,31,-21,-18,-40,-3,15,37]),(0x1066e0,![5,-14,24,-16,21,-16,-4,-8,-12,-8,4,40,-7]),(59954,![7,-13,-16,-40,-9,11,-23,18,25,19,8,6,-17]),(0xa2b56,![6,8,24,-8,17,-14,-4,-33,-15,-17,-12,40,5]),(0x36006,![4,15,-12,40,-7,-12,28,11,-36,16,-24,4,38]),(0x35052,![37,-40,-36,-15,25,17,-1,-1,-4,-26,-1,-2,35])]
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
theorem conclusion : AffineWireTree.Solves t18285 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18285

namespace W113Vega13.C00.N18286
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18286
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18286.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x14f2ce29e8ee35730e,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x3a773081e3e3093c8,0x1001010110021,[.raw 2 0x1f775fd 18 0x13b013a01360130012e04030c0138020304]⟩,⟨2,0x266f705912d031f50,0x1001010111021,[.raw 2 0x1f7757d 16 0x13b013a01360130012e06030c013802]⟩,⟨2,0x56b139aacbd3fbe16,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x5a0f9171d50d2fbb2,0x1000210110100,[.raw 2 0x1ff75df 16 0x13b013a012c02030801350209020306]⟩,⟨2,0x2745b9ce145e173ae,0x1000210111100,[.raw 2 0x1ff755f 14 0x13b013a012c0403080135020904]⟩,⟨2,0x4897e75c3ddc6b4d0,0x110101001120,[.raw 2 0x35ddf5f 18 0x138020304013b013a01360130012e04030c]⟩,⟨2,0x101302b79ca6d78c36,0x1000110121100,[.raw 2 0x1fd775f 12 0x13b013a012c040308013002]⟩,⟨2,0x8f8ae1ec75be4090c,0x110211000110,[.raw 2 0x35f5fd7 8 0x138020704013702]⟩,⟨2,0x2b646057fe698b610,0x111201000011,[.raw 2 0x357dff5 14 0x135020904013b013a012c040308]⟩,⟨2,0x80179f78eae7e096c,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13a02012c0209020306]⟩,⟨2,0x52476586f90e53b92,0x2010010000111,[.raw 2 0x3df7fd5 10 0x13a0201330131013006]⟩,⟨2,0x7a5c6a508b75f2080,0x2010010001111,[.raw 2 0x3df7f55 10 0x13a0203040136020904]⟩,⟨2,0x15bbe293cbc77c42c,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0x7715cf9aae49b2be,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x7807cb663545dae42,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x2b6e88b6565af89bc,0x111001021011,[.raw 2 0x357df75 14 0x130020304013b013a012c020308]⟩,⟨2,0xd6b3f2e357b83802,0x110101210001,[.raw 2 0x35dddfd 29 0x143a0a3919350f300a2e142c02280a241e220e20041d06193c19012f02]⟩,⟨2,0x95eabda7b7cfb831c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18286.length) := [(0x254b2b0afeed2bf27c,3,18),(0x2d92b4f74829c36d94,3,38),(0xaad687313c1bc23e4,3,39),(0x58564529d7cf053c8,3,40),(0x43e50609a42353334,7,38),(0x63e00b2c06baf8e20,13,25),(0x6456489d66ee6c304,13,47),(0x51033e96b40b525ec,13,48),(0xf43a307e79370af58,13,54),(0x141a74aae713730e54,13,58),(0x1d57bd79f177280d88,14,35),(0x209f89ab8d5f10abbc,14,54),(0x260de3206e0efaaec,14,58),(0x198b876be4176cf492,14,59),(0x147f8f16a20b5e7eb4,15,58),(0xd4516e8a467649026,16,45),(0x182dc31d3927b06bc6,17,47),(0x1317ca59749de19f1e,17,51),(0x19d9e6f7d3c5fb3c2a,17,54),(0x154d22f7811185e33c,17,59),(0x1e57c5b7acec052b16,18,48),(0x13017fa2110578f112,18,54),(0xbb937bc2bfb8a8a74,20,46),(0xcd16cc38756514cee,22,45),(0x80ca090399d62b58,23,59),(0x2516e6849e7b14509e,24,53),(0x21ea8884284c9d24ec,24,54),(0xd3e87a6f36550874,25,25),(0x167c4bd2d6d7cdf96,25,43),(0xd04b04f5799422aa,25,47),(0x64126687bc6eca1338,26,35),(0xdeea4e3122f88e7d8,26,47),(0xd07a128585f200b6c,26,51),(0xdf16328b261b9f0b6,26,52),(0x31e3d60cd44997e80,26,54),(0x2d706491946fe3544e,26,58),(0x9a35abcd5b9a3798,27,59),(0x33f31e509e1f3567c4,29,48),(0x25d61b4b648b8395e4,29,53),(0xef168f49fb56c8538,29,56),(0xb2ac9939635b7e798,30,58),(0xe7a93ba7f15f89d58,31,35),(0x5d2b370d0367d0ef8,31,51),(0x28b5d29737136b2f96,31,58),(0xc7f6bdc1b9078f014,32,32),(0x13d30c48caeeda215a,32,46),(0xa1f22586c02b57c16,32,51),(0xf9b01bee10d36e350,33,51),(0x3adec0d7a77c7ae74,35,38),(0x6ce4849f07a63a39c,35,39),(0x7b524c15b526f64a2,35,40),(0xb000fdbbd05ac4b4,36,38),(0xee18c93d468da10e,38,46),(0x1cf542a254b22211b,38,51),(0x48e8b8533207e24c5,38,53),(0x1e742e499e0e31061,38,56),(0x4930e3c1602ef15ad,38,58),(0xccfaa6de049ae1c0e,38,59),(0x67c2c0a53817b0327,39,45),(0x40444efd933ba0bf3,39,46),(0xe6e55ae581e613fb,39,56),(0x3832a5f8fc6302fa5,40,46),(0x4855c7db9cd09d8ef,40,58),(0xbbb2e6fa0658128a,41,46),(0x350c9a20eec2894781,45,58),(0x4a2a693ce957a7a4d,46,58),(0x66ccae66150975c612,46,59),(0x32f4d02d24dad9855e,47,47),(0x208bb8c65aff256a9,47,51),(0x31d5ed0cf345406241,48,54),(0x15f483ad5fe88dab25,49,59),(0x84af02d4e8e8d705a,52,52),(0x311f13cf473acfb44e,56,56)]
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
theorem conclusion : AffineWireTree.Solves t18286 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18286

namespace W113Vega13.C00.N18289
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18289
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18289.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0x5b66e042d4ff73588031f636,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x16e19b68f93feff97f93a00e,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x51fa67a4bd2ab2296ad3872,0x111201000011,[.raw 2 0x357dff5 10 0x135020904013c020c04]⟩,⟨2,0xb3f05e4f23c409ca0d46e86,0x1111001000211,[.raw 2 0x157dff5 12 0x13b01360132020908013c02]⟩,⟨2,0x1c2f4a8f46bca8f6b7faae0e,0x1111001020011,[.raw 2 0x157dff5 8 0x130020c04013c02]⟩,⟨2,0x4e8cc2e791e49a7dfdd847c,0x1011021000011,[.raw 2 0x1d7dff5 10 0x12b02013c0133013006]⟩,⟨2,0x2dba5fa6b5631c07ce8210f2,0x1011012000011,[.raw 2 0x1d77ff5 25 0x12b020f3c0f3b0a3a053605330a2c02210220021904112815]⟩,⟨2,0x11512f9879ea6ba6b9249392,0x111001020011,[.raw 2 0x357dff5 8 0x13002013c020c04]⟩,⟨2,0x265e25ab9697751ea1654d08,0x1000110121100,[.raw 2 0x1fd775f 8 0x13c020c04013002]⟩,⟨2,0x29a2f405b47a01ef5a9e4f7a,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x1c56e894670a1f88ac17e928,0x1001010201110,[.raw 2 0x1f77f57 31 0x12f02283c19390f3641350a3428320530192c032864230e20121d0419641b]⟩,⟨2,0x228115a6c8c9da164bfbd9f2,0x100102111100,[.raw 2 0x37df55f 25 0xf3c0f3b0a3a053605330a2c02210220021904112815012b02]⟩,⟨2,0x577e143e652a62a95939f48,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0xe379c0b340a796e6862429a,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩,⟨2,0x3606b2c8c9de50851ae7beba,0x110201000110,[.raw 2 0x35fdfd7 29 0x138020f3c193714350533052f052e052b0128021f061a0818060d2d19]⟩,⟨2,0xb0c20a91c4dc4aa461935c4,0x1100120101100,[.raw 2 0x17df75f 10 0x13302013c0130012b06]⟩,⟨2,0x17a3a14b83cd47074be0eb92,0x111001021011,[.raw 2 0x357df75 12 0x130020304013c0136013206]⟩,⟨2,0x124e917958537cdd6d8a7f2a,0x110111200,[.raw 2 0x3fd757f 12 0x13c02013b01360132020908]⟩,⟨2,0x23c07548cfcac90dfd7cb77c,0x210111100,[.raw 2 0x3ff755f 14 0x13c020138013701330130012b0a]⟩,⟨2,0x8d8828b938a5b2e28a78d0a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x705acf125aaf6712072c36a,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0x12ee0bb21688b5a53c740f8c,0x1110020000111,[.raw 2 0x15fffd5 10 0x13402013c013a012b06]⟩,⟨2,0x11ac0576bbeb95d4cf6d337e,0x110101001021,[.raw 2 0x35ddf7d 16 0x135020304013c013601320130012f0a]⟩,⟨2,0x4b02c5b9c53378478f6efee,0x1111001200011,[.raw 2 0x157dff5 31 0x53b143737364135053446323c30052b032701a0230e161612018219013c02]⟩,⟨2,0x1259ece973c037579ff680c0,0x110101210001,[.raw 2 0x35dddfd 31 0x283c19390f3641350a3428320530192c032864230e20121d0419641b012f02]⟩,⟨2,0x293713ab4b29cf7baad4d656,0x1110010000121,[.raw 2 0x15f7fdd 14 0x13402013c013501310130012f0a]⟩,⟨2,0xb542af7f87d23b2038ba792,0x110211100,[.raw 2 0x3fd7d5f 31 0x13c02053b143737364135053446323c30052b032701a0230e161612018219]⟩,⟨2,0x4fea3e2661e0e1544053ecc,0x100101111200,[.raw 2 0x37dd57f 25 0xf3c0f3b0a3a053605330a2c02210220021904112815013202]⟩,⟨2,0x186da78afbed84575ace75f6,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013a02]⟩,⟨2,0x18ece1735e835820f70258a6,0x1011010000211,[.raw 2 0x1d77ff5 25 0x132020f3c0f3b0a3a053605330a2c02210220021904112815]⟩,⟨2,0xfa58b86e99600b6d287361e,0x2100101111000,[.raw 2 0x37dd57f 8 0x136020304013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18289.length) := [(0x23901a8a77d9310ff3d80c50,13,13),(0xfce32fdbe240bf0651736b0,13,14),(0x4ac4d70638148bb06a87aa2,15,46),(0x633e982ec6fbebf562892bfe,15,51),(0xb6ea5b7dfea41cac7f4dd530,15,59),(0x7f354c91ad2c488b8b9b0bd8,15,60),(0xdf3b8684a2dfefe6f748a982,16,59),(0xb44de019e99db133b01d917e,17,47),(0xdb646865d1e1ace3c3a531d6,17,54),(0xcbebd445ce4451304e14b9a,17,58),(0x963cb98575365dafd0e5e50,18,18),(0x7a2ca1149811376fda1e05a,18,55),(0x6e54f2000a67726d51e99d7a,20,46),(0x1e49288796378164cfd0213c,22,46),(0x2658b48be3257d122390c7fc,24,24),(0x5018b57eaa4dd6e36728d98,24,39),(0x83de3b494a922136edd6074,24,40),(0xa7c5082b4698dc4f16fd5608,24,54),(0x1f06054def67fb83cbd98e4,25,25),(0x6973b26323ba78c893f097d6,25,43),(0x6eb0acba9c27b9a07088d4d8,26,35),(0x649801f820751ee35a715316,26,54),(0x1b83d84e050989d17b35a75a,27,54),(0x151fdd2360bf5bb3f1c346e8,28,32),(0x6f887cf32398ba9f7a90f224,28,35),(0x48dafe394d564f2b82a93724,29,29),(0x105f129f9278950ff2c21fef6,29,53),(0x12b3a2a257a2bd5e0240d577e,29,54),(0xa2599645d4476f462dce9934,30,35),(0x73ed8c250243418f0e2e9e6,30,59),(0x6e543c8d81b67ab5e169946c,32,60),(0x4ba0bc26306b31c15613f980,33,35),(0xef469143c2bbd812de4b5a48,33,53),(0x68f2b716a58759de8b3739d4,33,59),(0x5c0cde0ca108951f2cb9c8c,34,42),(0xb9e80621d1150f28ae61b56,35,38),(0x15aac24d41de2561fcf6b530,35,40),(0x28345e03c456eab53fc69de,35,41),(0x179577192f7e2fdbd7720e16,35,42),(0x19804f8b7f9066e6d68676b,38,43),(0x710ea98799d0bfab836864,38,47),(0x451c79b18b339c681a18e099,38,53),(0x2da23a2cfb43c17bacd0c32f,38,60),(0x84d47fb900b9f96474f0141,39,43),(0xd74f51ffed3d27350b1694f,39,47),(0x14de658d5d03928d3a7c227,39,50),(0x7e79a5b02de4a93543ea160,39,56),(0xbd526018ebb6c6b2f38592,40,40),(0xfddee094bcba7689f1ebdd7,40,43),(0x131edddd3ebeec7223d58b8,40,50),(0x58477f9cf2a222e99a05d20,40,55),(0x1e143caa877dfacef4ed9a3,40,57),(0x87cda2a3a4291807834cea6,40,59),(0xf176e19df86b3606f8b1a27,40,60),(0xb5b833c08cd69ce62543df7,41,50),(0xb8d8ca55c7729278236f398,41,59),(0x7406e871dd9031533d857b1,42,43),(0x2490568c49ca58a773c939c,42,52),(0x1290226fd4e9fa9ac6f335b7,42,53),(0xbcb762beb7c0ff403711d94,42,60),(0xbd20375755c0c38a93496aa6,51,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t18289 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18289

namespace W113Vega13.C00.N18291
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18291
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18291.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x53b1b915864a3fbcc6b33c8,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13d02013c020704]⟩,⟨2,0x24afff808284de8b4fd574,0x1000200111100,[.raw 2 0x1fff55f 12 0x13d02013a01350132020708]⟩,⟨2,0x10742d924b413a802a913ec,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13d020130020704]⟩,⟨2,0x4b41b384eb671f9a29ff730,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13d02013a0132012d06]⟩,⟨2,0x1040937479f4bc6166dad68,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x1d6b9e548aa3fa38004600,0x110211000011,[.raw 2 0x35f5ff5 25 0x1350207040f3d0f3c053b0537052f052e0420041d0c181e13]⟩,⟨2,0x35f57879b745c230bd9b8fa,0x2111001000011,[.raw 2 0x357dff5 8 0x13c02013d020704]⟩,⟨2,0x754c7fde2922a172325bcd2,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x2b8f16028c3d65d4c816554,0x111001020011,[.raw 2 0x357dff5 8 0x13002013d020704]⟩,⟨2,0x51a4194084b8e3cd488e928,0x110201000110,[.raw 2 0x35fdfd7 8 0x138020137020704]⟩,⟨2,0x481fbbd2d75c3b55039e1c,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x2c57e09f64571f4ed4a18f4,0x211001010011,[.raw 2 0x3d7ddf5 6 0x13002013302]⟩,⟨2,0x5fa359e182608ad7314ce0,0x2100110101100,[.raw 2 0x37d775f 10 0x13302013d0130012b06]⟩,⟨2,0x45bf5776267997f55417832,0x110201001011,[.raw 2 0x35fdf75 23 0x13502030405360532052e052c052b021d0618020f0f11]⟩,⟨2,0x31a06bb90cbce3329935b0,0x2011001010011,[.raw 2 0x3d7ddf5 10 0x13d0130012b06013302]⟩,⟨2,0x1ac67fa5fdefbb9ed9795a4,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x12520f5a30e6053b4a25084,0x1001210111001,[.raw 2 0x1f7757d 8 0x137020704013802]⟩,⟨2,0x90b298479480bcd3d0f0ac,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x53d32cade82c8bb71dcc26,0x1001200111001,[.raw 2 0x1f7f57d 8 0x137020138020704]⟩,⟨2,0x296ebe0f16ac006a5391c4,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x2341ad21f07f3dcf9cfbe62,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0x7205a697bf538f26f15fe4,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13402013a02]⟩,⟨2,0x2e19c2f77ce3f6daf6f6ce,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013a02]⟩,⟨2,0x3ea7d2456b5b7998e3883a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x7c1fabcd297cc160c8a622,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18291.length) := [(0xf488272b36c35a0c47fb50,3,42),(0x1fa8d7268ae7616aaf60b68,13,13),(0x28281f9729404b9bede8b94,13,25),(0x3a23c08a6beab3c1d03ca4,13,40),(0x148021a07c7f10141702a84,13,59),(0x7d556356712a6fc30acea80,13,60),(0x416f94bd91def19a3e03348,14,59),(0x4dcdfaee21b5e2f73d77f8,15,15),(0xcc3d59e73e101995612a2,15,40),(0x57d54d21f78d655d3daefe4,15,51),(0x3509f58d8bfe908b4c9a088,16,32),(0x57677d9997d4dc8b68db930,16,45),(0x32a7d748ec6d0c031d159fc,16,52),(0x11c528092fc3f34f9841f0a6,16,59),(0x3bcd3aada3c06f877c75ed6,17,54),(0x5cee60415dba50fd8d52964,18,35),(0x3e8080769a9bf155974f2c,18,59),(0xb9a58503736fd1d6c42c0,20,30),(0x431df629edf0747e53fdebc,20,46),(0x96a7f8bf47e381f4604c2e,21,47),(0xb22e72b056fe508ea86a50,22,25),(0x1df47097dc208725467d42e,22,45),(0x18e2338cebb2bd2d696e00c,22,52),(0x689f8920820639644f50894,23,46),(0xc93d2a6fa89dec715e8a7fc,24,24),(0x30cc9f3c60bc92ecc40c604,24,30),(0xdeb7190eb23da4a4b1754,24,38),(0x15d4d44b104fdfe34ea5a24,24,40),(0x997d093d1ffe7f75f2dd37a,24,44),(0xcb4613862d64992aa7140c,24,54),(0x33e138a86cb16b328361e60,25,29),(0x123febf5473cda3d010212,25,38),(0x48033ef91d6320fea3e780,25,39),(0x405aa32175433439a1c9226,25,60),(0x9db7061e5586899da53f238,26,35),(0x9fc18afe124aead649840e,26,40),(0x33142728c7b8ed11febfe22,26,51),(0x47c1cd1034ef51b7a3934d8,26,54),(0x105bdd2ef7c8ad580b0b25fe,26,59),(0x15556d77bd79061a41443152,27,53),(0x15bde00b108a6b0e795f40,29,30),(0xde093738789e53a8f3b3188,29,53),(0x3bc9f17ced1da0232ea614c,29,56),(0x2240601bde05d2b75b756a,30,38),(0x2935356740f5d60f81e2dcc,30,50),(0x138d47d834b47428883dc330,33,35),(0x7b8e35efb0875eea4fccc54,33,51),(0xe96d2d69f713f488ed0c972,33,53),(0x2f9c7f162b511e6f7a55c18,33,54),(0x2d686be7a1838413c516632,35,39),(0x1cf1d6d7df434adaba19e00,35,40),(0x294fb6f84c50d19fbd6330a,35,42),(0x7789a234592132bfaef094,38,47),(0x3bf4b071472a2b3d7c47a1f,38,53),(0x3e84e7dae6b2a2976361d2,38,58),(0x839c3aa59bb9700364cd32,39,45),(0x6dd1b43a4773cf5f37204,39,46),(0x11caa5694941e029e9dc3f7,39,47),(0x28d9b7b6f04d298768faf1,39,56),(0x14870c6e9a317725ded3f9,40,40),(0xdd608010a3625c10915d07,40,43),(0x19ba08c22ea5b01ee4d2f84,40,45),(0xf95a7ef41b529f07bf1c52,40,59),(0x1123d889b7e8a9528d53708,40,61),(0xbe90d7b6b7d64ac4e82f71,42,46),(0x75d67b025bac9a71d4526e5,51,57),(0xb1949578bee85a815994553,52,52)]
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
theorem conclusion : AffineWireTree.Solves t18291 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18291

namespace W113Vega13.C00.N18292
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18292
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18292.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x44e94a66d18,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x28026e5b3f2,0x1001010111120,[.raw 2 0x1f7755f 8 0x12f020404013502]⟩,⟨2,0x8ef39dbd150,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x6b9c3e2f6c,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x4228622f81a,0x110201000110,[.raw 2 0x35fdfd7 8 0x138020137020704]⟩,⟨2,0x3885a37824c,0x211001010011,[.raw 2 0x3d7ddf5 6 0x13002013302]⟩,⟨2,0x263da5f29b6,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1a57638611a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x271c758320,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0x430460ed1b0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x428aac8e9ca,0x111011000012,[.raw 2 0x3575ff7 6 0x13d02013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18292.length) := [(0x1b292c7d3654,1,59),(0x45d407f712c,3,32),(0x4aa0704409de,3,35),(0x67b4530d43f4,3,43),(0x2c69b87bacac,3,50),(0x5fbc36fc8c9c,3,51),(0x2bfba36b056,3,52),(0x2557664f8188,3,59),(0x128a3b7b3a4,4,40),(0x23e6cf30a6e0,4,59),(0x55fbad85adfa,7,35),(0x210ca2411fac,7,43),(0x9b08da5f982,7,50),(0x1135fd5e376c,10,45),(0x1230b2249b00,10,51),(0x1454b1f8e93a,22,35),(0x46c8afc97c64,24,35),(0x15bf5eabd7a8,24,54),(0x296e6001d5e,25,35),(0x1cc3c8ac,25,40),(0x12dd4646d990,25,53),(0x1411d4b321a4,25,60),(0x183f5619eda,29,53),(0x9a7c1c94466,30,35),(0xa772caa890,31,35),(0x30770ca6640,32,35),(0x22ade025c370,32,36),(0x69a5b48cd2,32,46),(0x1237ab32df8,33,53),(0x2d5dc2fc3346,34,45),(0x9c58de5426c,34,46),(0x2c3faf3030c,34,51),(0x3e41e70fea3a,34,54),(0x7aa76d7f9682,34,59),(0x4f259728fb84,35,35),(0x36dd27fccf5c,35,36),(0x56fb9678f3,35,40),(0xaa3788d698d,35,43),(0x2e170da7902,36,38),(0x14062c81bc8,36,40),(0x360cc8d56226,36,43),(0x136a536108a2,36,51),(0x450d2f352452,36,52),(0x6f0f2e3b,40,40),(0xa0794d8392,40,55),(0x160c893a1721,43,52),(0x50ab22ac143,43,61),(0x958dcbfa0d4,44,48),(0xa87053ed398,44,53),(0x50e87e1cc43,45,53),(0x306d9f18b4,45,60),(0x47257bf7633,46,48),(0x1dd0308debe,46,53),(0x11c9ec3ab89,46,54),(0x1081e43600d,46,55),(0x245a896473c,47,52),(0x7fbba4ea1f7,47,54),(0x22f4901365f8,47,56),(0x29d802432afc,48,54),(0x22af3935f33f,48,59),(0x1c9a99c8e9c,48,61),(0x15e0eb51202,49,51),(0x1ff2a28bbe01,50,53),(0x15915bf3b39c,50,61),(0x1e215b2dff6,51,55),(0x10dce5bc6b28,51,56),(0x15cc20f556c5,51,57),(0x17f17e328ead,52,52),(0x484a2890659,52,56),(0x1932cb6e59b7,53,53),(0x1e3a817ad87d,53,56),(0x94384d488c7,53,59),(0x32e704595ec,54,55),(0x20406e2bf88,54,56),(0x91859124d80,54,58),(0x399957995f23,54,59),(0x2208d753ae7e,54,60),(0x7d26962ada2,55,61),(0xa740a6bf39f,58,59),(0x3b9468371959,59,59),(0x67b6dcfb4b9,60,61)]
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
theorem conclusion : AffineWireTree.Solves t18292 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18292

namespace W113Vega13.C00.N18294
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18294
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18294.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x93919cdee977dd748,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x59ad8a4b883aeb728,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x210ddf2ad4e9fc208,0x110201000110,[.raw 2 0x35fdfd7 27 0x13802053c0f3b14370532052e01281424041f061a021814032d17]⟩,⟨2,0x2a4d7c7edc0afe7bc,0x110201001110,[.raw 2 0x35fdf57 27 0x138020304053c2d3b193905350f340532142e0128061d06174115]⟩,⟨2,0x28ae2842d6b9d3988,0x1001010111120,[.raw 2 0x1f7755f 8 0x12f020404013502]⟩,⟨2,0x361851dbc6121b23c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x139ad42f71f6f5420,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x5e5d344d86cd1cf80,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xf0920f9e3878683c,0x110021000111,[.raw 2 0x35fdfd5 8 0x12d02013b020304]⟩,⟨2,0x2412a6d18c428f148,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0x156dec45d21147a38,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13402013a02]⟩,⟨2,0x1ca8c731b3a8a7488,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xb7afad135dde090,0x110101210001,[.raw 2 0x35dddfd 23 0x1e3b193923351430052e142d01281e230c203213012f02]⟩,⟨2,0xe89d6be2e7aaa638,0x211001010011,[.raw 2 0x3d7ddf5 6 0x13002013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18294.length) := [(0x5c53737bbe1496778,3,22),(0x7fcd90f6d6adb933c8,3,35),(0x6ce78cb623a80fb64,3,40),(0x22238826e53a3a37d4,3,43),(0xc60d99782d1a2e9014,3,45),(0xf0c669371b9e42b78,3,51),(0x2e4c9deb26ddee9938,3,52),(0x4bc7a08615ad5d6cd4,3,57),(0xe02b6e59b2e7e484,7,40),(0x241edca2c496a87470,14,35),(0x15a1d861f9c813ef8,14,51),(0xae241f73d03ca5b64,14,52),(0x6d7e66b8c573997c0,14,59),(0x5d30186d39b2fc2d4,15,45),(0x1100488cbb9526fe8,17,54),(0x38ad20d4f0e56c26c,17,60),(0x49552004747f90dd8,22,35),(0x16964be1dbe8a674,24,40),(0xf76d2f1e2f3d58bfa,24,53),(0x2059513ce5fabf620,24,59),(0xa2c7f3820e41c5fbe,29,53),(0xd29fdd97b9fb65b38,31,35),(0x75ce16b9931bdff30,31,52),(0x2babcc3b2c4886e08,32,32),(0xfa1c81cd0d9f653c0,32,34),(0x16f8f254e6b4714110,32,35),(0x350b025c4a1c4da08,32,36),(0x5ed93b463e015fe12,32,53),(0x5fb1f874ab895ec78,33,52),(0x1d36b357c874b3c90,33,53),(0xe1fa06d4a189e9fec,34,57),(0x1a2e2950b44ef042bc,35,45),(0x4744eb5654fb21f32c,35,46),(0xf6540f771c39b0334,35,47),(0x3216a3a7220040c42c,35,50),(0x2c12eaaed59a1d130,35,51),(0x2862ffa8c3bc1118,35,57),(0x35e734fba93e39dd4,36,38),(0x225ca846801a44a2c,36,43),(0x34bea0a7777d0a564c,36,50),(0x7c49d59786006b0f8,36,56),(0xc8e4f2785b977201,38,46),(0xa3ffae90d2a0a266,38,51),(0x4aa67078044d3716,38,60),(0x13317c330f15338af,40,46),(0x5fd9b697efaf7748,40,52),(0x2ba78fb0f845a591e,40,59),(0x2bd98da80db0ad9aaa,43,43),(0x517b1ddf87284feb0,43,51),(0x1d5e334b99ec75aa32,43,52),(0x9da3bac53788c5658,43,59),(0xd58dbd08235ddde0b,44,53),(0x1293cf2ac3f99709c,44,59),(0x4f912e0dcb67a99891,45,53),(0x37654091dad00c6b96,45,59),(0x6f6950f14ba71d917,46,56),(0x286654315ac375d3ac,47,47),(0x1d87ee72186f5dd6de,47,51),(0xfe5024cf3f100115c,47,54),(0x17a910d829d54a25ce,48,51),(0x110f4929cef503a3ca,48,54),(0x2f12df1f973a965962,48,60),(0xccc0bc0cdf9173434,49,60),(0x1ee75e589ca03add66,50,51),(0x4721a2f25f6897c28,50,52),(0x13fb8e1f0966e9710f,50,53),(0x30b3e3d99d40818f24,50,59),(0x34bdadc683bd109760,50,60),(0x12cae9d53a424cd63c,52,52),(0xd1bdb669cfaebe0e0,52,57),(0x17ff91218d39426626,53,56),(0xb9c2eefb975e7d4c6,54,54),(0x2fa567780a322fa904,54,55),(0x15c3e8ee0eb6140634,54,60),(0x127e9fed9ea4617518,55,60),(0x13088caa6e9d436d6e,56,56),(0x14b716a69c763335e2,56,60),(0x8a62464920ea2a4e,57,59)]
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
theorem conclusion : AffineWireTree.Solves t18294 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18294

namespace W113Vega13.C00.N18295
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18295
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18295.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xa76f64f,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x9c6fd1d,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x8fb60a7,0x110201000110,[.raw 2 0x35fdfd7 8 0x138020137020704]⟩,⟨2,0x3b75fa1,0x1020110101100,[.raw 2 0x1fd775f 8 0x13c020704013002]⟩,⟨2,0x52b5162,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x5787fdc,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0x328ca84,0x110211000110,[.raw 2 0x35f5fd7 8 0x138020704013702]⟩,⟨2,0x2a2364,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13402013a02]⟩,⟨2,0x9fa082,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x32473eb,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x3e54768,0x121001010011,[.raw 2 0x377ddf5 8 0x13002013c020704]⟩,⟨2,0x509fb52,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18295.length) := [(0xfbde6,0,0),(0x1f6561,0,1),(0x1f6838,0,2),(0x1f7029,0,3),(0x1f7554,0,4),(0x1f6ff9,0,5),(0x1f7177,0,6),(0x1f71de,0,7),(0x1f7081,0,8),(0x1f6c62,0,9),(0x1f7358,0,10),(0x1f72dd,0,11),(0x1f6ffa,0,12),(0xfbb00,1,1),(0x1f77a5,1,2),(0x1f7014,1,3),(0x1f6b65,1,4),(0x1f7113,1,5),(0x1f6ce4,1,6),(0x1f6c3d,1,7),(0x1f7179,1,8),(0x1f6ee9,1,9),(0x1f6e89,1,10),(0x1f6dbe,1,11),(0x1f6f75,1,12),(0xfba1e,2,2),(0x1f6fcc,2,3),(0x1f6c86,2,4),(0x1f6f4f,2,5),(0x1f6f39,2,6),(0x1f6e2e,2,7),(0x1f6efb,2,8),(0x1f7382,2,9),(0x1f6d24,2,10),(0x1f6e99,2,11),(0x1f6f30,2,12),(0x400d349b,2,35),(0xd3e03f90,3,3),(0x1f6fc1,3,4),(0x1f6ff6,3,5),(0x1f6fc6,3,6),(0x1f6fc2,3,7),(0x1f6fb2,3,8),(0x1f6fc4,3,9),(0x1f6fa9,3,10),(0x1f6fbc,3,11),(0x1f6fc4,3,12),(0x52afa527,3,14),(0x4465b471,3,24),(0xcadaa70e,3,35),(0x55d54d57,3,43),(0x173c19459,3,45),(0x22c123ff,3,47),(0xb183870a,3,51),(0x3e8044f8,3,52),(0x8dfb1d8c,3,54),(0x13453886,3,57),(0x732f842a,3,60),(0xfb8a2,4,4),(0x1f70ac,4,5),(0x1f7159,4,6),(0x1f6ce2,4,7),(0x1f70b0,4,8),(0x1f6d2a,4,9),(0x1f6f9a,4,10),(0x1f7419,4,11),(0x1f71b6,4,12),(0xe87caf8,4,51),(0xfb7a9,5,5),(0x1f702c,5,6),(0x1f6f67,5,7),(0x1f6f13,5,8),(0x1f7110,5,9),(0x1f6fbc,5,10),(0x1f705f,5,11),(0x1f6f5a,5,12),(0xfb76e,6,6),(0x1f72bb,6,7),(0x1f7026,6,8),(0x1f6f69,6,9),(0x1f712b,6,10),(0x1f6e32,6,11),(0x1f6fb3,6,12),(0xfbdbf,7,7),(0x1f6f5b,7,8),(0x1f723a,7,9),(0x1f70be,7,10),(0x1f6945,7,11),(0x1f6ebc,7,12),(0x36578c43,7,60),(0xfb78a,8,8),(0x1f70f8,8,9),(0x1f6fb8,8,10),(0x1f7059,8,11),(0x1f6f50,8,12),(0xfb7aa,9,9),(0x1f6f64,9,10),(0x1f6de7,9,11),(0x1f6f16,9,12),(0xfb70c,10,10),(0x1f6f0b,10,11),(0x1f72c8,10,12),(0xfbad7,11,11),(0x1f719b,11,12),(0x2143b0bb,11,45),(0xfb79f,12,12),(0x1d3f49de,14,35),(0x181c9352,14,52),(0x16d5927,14,54),(0x4cf4a61f,14,59),(0xd63eab0,22,35),(0x1c50e765,23,35),(0x239e5af6,24,35),(0x28fc51be,24,51),(0x107a1287,24,53),(0x98ca7ca,24,54),(0x4083f55,24,59),(0x979b2d,25,38),(0x1c33003,26,51),(0xd55e6df,31,35),(0xe59b395,32,51),(0x16638f2d,32,53),(0x42efb5d,35,38),(0x2e837589,35,45),(0x4317f37d,35,46),(0x6f43457f,35,47),(0x4d948c38,35,51),(0x415bd5bc,35,60),(0x4437d09,36,38),(0x34704d4c,36,60),(0x5eb569,38,46),(0x5c4ea0,38,59),(0x1072d3f,40,46),(0x5a5de5f,43,47),(0x336b8cb,43,51),(0x272946ef,44,53),(0x46abecd,44,59),(0x4ebc16c7,45,47),(0x28916264,45,48),(0x6287c91d,45,52),(0x6414fefe,45,53),(0x2a09189f,45,56),(0x68bffe9,45,60),(0x1c37725b,46,52),(0x3c1619c,46,53),(0x260d99c4,46,54),(0xaaa0bc,46,59),(0x29d7ee8,46,60),(0x3493dc8,47,52),(0xf29fe6,47,56),(0xb6525bd,48,54),(0x2feff5c1,50,51),(0xb6c7b37,51,57),(0x1c0f14af,51,60),(0x250d1387,52,56),(0x1c17af13,52,60),(0xb4f906a,53,56),(0x1bb03bd,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(3721,![11,-9,8,0,40,-8,-25,-13,-8,2,3,29,0]),(0x12d873,![21,-10,-31,0,12,-14,17,17,-14,6,-1,-5,40]),(0x37125,![34,-32,-21,0,-12,9,10,40,9,-14,6,-35,-3]),(0xb45bd,![37,-22,-20,0,25,7,-5,-40,7,-33,3,28,13]),(0x9d282,![38,-39,-22,0,40,-8,-1,17,-8,13,7,23,-4]),(0x94b1023,![1,-1,0,0,-1,0,-1,4,0,1,0,-4,0]),(0x39b3496,![0,3,-1,0,-4,0,2,-1,0,0,-3,-1,3]),(93195,![5,-29,5,0,40,2,-23,12,2,1,27,6,-32]),(29659,![36,-39,-22,0,13,8,-1,10,8,-22,-19,-18,40]),(0xdfcd0,![0,0,6,0,17,-5,16,-26,-5,-29,1,40,8]),(0x57286,![10,13,-25,0,30,-25,11,10,-25,40,-5,13,14])]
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
theorem conclusion : AffineWireTree.Solves t18295 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18295

namespace W113Vega13.C00.N18296
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18296
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18296.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x36cf92c7178f3ae8982c2,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0xd9daaddb6f58d536fcbe,0x110201000110,[.raw 2 0x35fdfd7 8 0x138020137020704]⟩,⟨2,0x4a20f9ec9634643874e6,0x1001010111120,[.raw 2 0x1f7755f 8 0x12f020404013502]⟩,⟨2,0x2e0f49bcf16477b484362,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x29d4c1dabb8309cc8cae6,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x2d4792ab419c4b04c3ac0,0x110201001011,[.raw 2 0x35fdf75 33 0x1350203041939193601c83201af2c04290128322432220a1d0a19018c1802de17]⟩,⟨2,0x39d4739f7ab9ddf2f82c,0x1210010000111,[.raw 2 0x1df7fd5 12 0x1340201390137012c020308]⟩,⟨2,0x29802332fdccce62cfcb0,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x14ad68cbe5147f33d6f0e,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0x1e7a969c741e6c83c69aa,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x3321a10d973e195313d54,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1d981a387fc15acdc76b6,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x388f819fbc03f0ca852a,0x211001010011,[.raw 2 0x3d7ddf5 6 0x13002013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18296.length) := [(0x60572fc9458f32a22b778,3,16),(0x189dfc28f05c9906d1a98,3,18),(0xcb7f60e24d1443e6eab7c,3,33),(0x18b458ad36257c9c81758,4,40),(0x7158b336d92bfd7d0d1e,13,48),(0x3549421aa66ed89581304,13,52),(0x58dbc72a0688306b6cca,13,55),(0x95cd8dbb71b07c191d5ec,14,34),(0x1b1116503e2f2bd5fa7fc,14,36),(0x78f3bfad1a87c38a6914e,14,52),(0x753f65f6bd984c036b1a,14,57),(0x80706c1cb16f91988fce,15,45),(0x962896a9af1b0091f158,16,32),(0x2f9052c4e67a4529aca7a,17,47),(0x8e94f55c97ab0e9e2db94,17,54),(0x8d4395bfdbdf921192704,18,35),(0x19ad97821b569ea6bf3a0,18,55),(0x12f0365d44ff3e4221e7a,18,57),(0x212a5f18ece59a0d5695e,20,45),(0x15209053bf02c405fe39a,20,52),(0x605cbb7fc438c653e07c2,21,57),(0xe93ddc44039180eeaa5e0,22,35),(0xdee5a9c39bc747c60df4,22,45),(0x7008f3f2115422b4e3382,22,51),(0x3b76adc609a7cda1da520,22,52),(0x300292b4b661176db822,23,57),(0x5d0f6d57973f4eaa3c9e,24,38),(0x41f576423fc6b4f43784,24,40),(0x8a25b97d250353b7d01aa,24,50),(0x80ba2f5828055b168f6fe,24,57),(0x65a9e30ffd7d39ace02,25,40),(0x67630bfb79667c0332b46,25,43),(0x77c9277ae6ef2442d3908,25,50),(0x5c777a8f59f98593c50fe,25,53),(0xf6e87bbab692807ac9734,26,35),(0x1f245663d76af5efef31a,26,54),(0x107dca98cceaf1deed2a0,27,52),(0x73bc93c9719b6edf943c,27,53),(0x39d11fdd73e3a17c70eb8,27,57),(0x6f583fb5adec7aaaae9ee,29,53),(0x67c729ed8072d34be27e0,29,54),(0x1ec59577885367adb82b8,31,32),(0xaa060e81205f348370284,31,35),(0x13c19ee0becf6afd9bd20,31,43),(0x59b3363311d641eb49314,31,52),(0x351655099fbfa7b9f1760,32,32),(0x421a7e1e38e7db71def60,32,34),(0x13fbc1ff1cd706cd714d94,32,36),(0xa0489dbc30c6a1c43e2ce,32,46),(0x7c31df781ff3f92c5b42,32,47),(0x98de2540579f50dac1a58,33,52),(0xacb5ddf7ede154becdddc,33,53),(0x18c8a91dba69ad18b1800,33,54),(0x2072ff2fafd16b22bcef0,33,57),(0x18806bf6b6ee6d76fa58a,34,45),(0xb64f8830dbd8af1f392a,35,39),(0xd90a22c20ae56b9eacc2,36,40),(0x145fb47d1b7bd555e9a13a,36,43),(0x37459e8c95baa12589010c,36,50),(0x22c12f95e7acafee6753,38,52),(0x5385b670228f69ca4cf,40,40),(0x57a5a62c2e1239b2214c,40,43),(0x3aad4c0235e9acf08cd5,40,46),(0x8057d74ce6805d5c1a96,40,50),(0x183d66cad9f9d4281057,40,55),(0x33cc89aed035fd21e049,40,57),(0x1637664a1de122fc3545,42,57),(0x1334efc0aa64f2ec530cf,44,46),(0x2dcfb368eb8373ef674d0,44,56),(0x235729f1b0433d8f8dc92,45,50),(0x5d5951329f5627bede150,45,53),(0xe910102fc0ea950f7fb,46,46),(0x1d582f519e97a6b4583e0,46,50),(0x953f0e10272c51a696576,46,53),(0x21d20545da26a4b0d1ad0,47,51),(0x12b9c3c6d5a9abd2a43d06,48,48),(0x3705a13e07e605075c8da,48,54),(0x4c5e038a4fd94dc73a42d,50,51),(0x11645540cb39870c16ba9f,50,57)]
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
theorem conclusion : AffineWireTree.Solves t18296 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18296

namespace W113Vega13.C00.N18298
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18298
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18298.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x29199,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,6781,0x1001010201110,[.raw 2 0x1f77f57 28 0x12f027d3964387d357d2c03290228322232200a1d281c0a1901fa17]⟩,⟨2,0x3cb3d,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,39490,0x1001010111002,[.raw 2 0x1f7757f 19 0x138020a390f35052e02210220021b0411140f]⟩,⟨2,90299,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,71889,0x110101000112,[.raw 2 0x35ddfd7 19 0xa390f35052e02210220021b0411140f013802]⟩,⟨2,60444,0x1200110101100,[.raw 2 0x1fd775f 6 0x13302013002]⟩,⟨2,10830,0x110101200110,[.raw 2 0x35ddfd7 30 0x69392d365535412f552e142c05275420221d08191013081001d219013802]⟩,⟨2,61960,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0x333f6,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,31415,0x110101210001,[.raw 2 0x35dddfd 28 0x7d3964387d357d2c03290228322232200a1d281c0a1901fa17012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18298.length) := [(2198,0,0),(4498,0,1),(4598,0,2),(4741,0,3),(4779,0,4),(4510,0,5),(4832,0,6),(4266,0,7),(4352,0,8),(4222,0,9),(4654,0,10),(4663,0,11),(4815,0,12),(2179,1,1),(4890,1,2),(4589,1,3),(4411,1,4),(4916,1,5),(4298,1,6),(4842,1,7),(4352,1,8),(4854,1,9),(4542,1,10),(4617,1,11),(4111,1,12),(1894,2,2),(4399,2,3),(4273,2,4),(4143,2,5),(4456,2,6),(4679,2,7),(5519,2,8),(4838,2,9),(4254,2,10),(3919,2,11),(4891,2,12),(2157,3,3),(4306,3,4),(4553,3,5),(4217,3,6),(4845,3,7),(4859,3,8),(4931,3,9),(4391,3,10),(4392,3,11),(4278,3,12),(0x23b82,3,24),(0x3c084,3,32),(0x536107,3,35),(30611,3,38),(0x272b2,3,44),(0x35e98e,3,45),(0x39137,3,47),(0x3d1c16,3,51),(0x2f4ef,3,54),(0x18cd23,3,56),(2268,4,4),(4498,4,5),(4445,4,6),(4631,4,7),(4754,4,8),(4523,4,9),(4615,4,10),(4448,4,11),(4436,4,12),(2081,5,5),(4686,5,6),(4385,5,7),(4968,5,8),(4549,5,9),(4364,5,10),(4297,5,11),(4990,5,12),(2103,6,6),(4841,6,7),(4708,6,8),(4782,6,9),(4538,6,10),(4571,6,11),(4139,6,12),(2147,7,7),(4309,7,8),(4359,7,9),(4556,7,10),(4586,7,11),(4976,7,12),(0x3161d,7,14),(0x14f1e1,7,17),(0x28e17,7,38),(0x1bc730,7,43),(0x2466f6,7,50),(0x13a63a,7,56),(1737,8,8),(4195,8,9),(4838,8,10),(5205,8,11),(4258,8,12),(2207,9,9),(4534,9,10),(4557,9,11),(4791,9,12),(0x4b0da5,9,54),(2245,10,10),(4461,10,11),(4693,10,12),(2033,11,11),(4768,11,12),(0x26237,11,53),(1900,12,12),(0x1cfca,13,53),(0x18afd,13,56),(0x3cc1a,13,57),(33008,14,34),(0x1c7d6,14,35),(0x1bb3b,14,54),(0x53f0c,14,57),(56523,15,57),(69506,17,35),(0x3c81e,17,54),(97398,18,54),(84515,24,35),(0x8b6d4,24,51),(0xcaa29,24,53),(0x1c60e,24,57),(48241,25,51),(0x20f71,25,57),(0x3529c,26,57),(83986,27,57),(0x25402,30,57),(0x1dbd9,31,57),(0x83bb7,32,51),(0x461c1,34,43),(0x1609d4,34,45),(84381,34,46),(0x6313d,34,51),(50404,35,38),(0x10988a,35,46),(0x7c554,35,50),(0x26c6ea,35,51),(74993,36,51),(35543,38,46),(37560,38,47),(17788,38,53),(12924,38,57),(13676,39,46),(0x127f67,43,47),(0xd5079,43,56),(58939,44,57),(37300,45,48),(0x2ae079,45,53),(75640,45,55),(0xee739,46,47),(0x828ba,46,48),(0x6e057,46,54),(0x28811,47,47),(20869,47,50),(0x1141fd,47,51),(0x1cb0b8,47,56),(0x1d0c6,48,54),(0x7df2d,49,51),(0x1c2b6,50,54),(0xcd9f4,51,53),(0x1db017,51,57),(75537,53,56),(0x53e28,54,56),(0xeecfc,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(80863,![0,1,4,2,1,2,1,-4,-2,-4,0,-2,-2]),(1211,![8,12,6,-16,12,-21,-15,-3,-4,21,-22,40,15]),(971,![20,-23,1,-23,-11,18,-29,29,8,23,1,2,-40]),(128,![6,9,-36,-10,-7,-18,-3,5,40,10,-11,-24,15]),(735,![35,-34,-26,-32,30,-10,13,-16,3,-40,25,19,-1])]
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
theorem conclusion : AffineWireTree.Solves t18298 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18298

namespace W113Vega13.C00.N18300
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18300
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18300.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x254b2,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b02013a020304]⟩,⟨2,62419,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020135020404]⟩,⟨2,0x1fe08,0x2100100111100,[.raw 2 0x37df55f 8 0x13a020304012b02]⟩,⟨2,82568,0x110101000112,[.raw 2 0x35ddfd7 8 0x135020204013802]⟩,⟨2,0x22392,0x110101010021,[.raw 2 0x35dddfd 8 0x135020404012f02]⟩,⟨2,92543,0x1001010201110,[.raw 2 0x1f77f57 23 0x12f02053a0f380f35052e052c0a2b0620021d020f0f13]⟩,⟨2,27590,0x1001010211001,[.raw 2 0x1f77d7d 25 0x138021435053205300a2f142c052b0a230420041402101915]⟩,⟨2,11868,0x1001010111002,[.raw 2 0x1f7757f 8 0x138020135020204]⟩,⟨2,0x1d87b,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,19976,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x1bf74,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,1640,0x110101210001,[.raw 2 0x35dddfd 23 0x53a0f380f35052e052c0a2b0620021d020f0f13012f02]⟩,⟨2,42392,0x110101200110,[.raw 2 0x35ddfd7 25 0x1435053205300a2f142c052b0a230420041402101915013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18300.length) := [(23401,0,0),(46923,0,1),(46754,0,2),(46757,0,3),(47002,0,4),(46751,0,5),(46958,0,6),(46889,0,7),(47007,0,8),(46981,0,9),(46874,0,10),(46816,0,11),(47135,0,12),(23158,1,1),(46733,1,2),(46818,1,3),(46719,1,4),(47238,1,5),(46695,1,6),(47466,1,7),(46990,1,8),(47302,1,9),(46865,1,10),(47307,1,11),(46254,1,12),(23369,2,2),(46503,2,3),(46714,2,4),(46910,2,5),(46844,2,6),(47184,2,7),(47122,2,8),(47299,2,9),(46912,2,10),(46970,2,11),(46665,2,12),(54199,2,47),(23168,3,3),(46779,3,4),(46727,3,5),(46933,3,6),(47171,3,7),(47187,3,8),(47442,3,9),(46935,3,10),(46805,3,11),(46902,3,12),(0x59bce,3,32),(0x3a32fc,3,35),(0x2eb986,3,36),(0x26c8ef,3,45),(0x126137,3,47),(0x9f539,3,51),(0xc24a8,3,52),(0x2746e0,3,54),(23419,4,4),(46912,4,5),(46758,4,6),(47234,4,7),(46898,4,8),(47155,4,9),(46854,4,10),(47082,4,11),(46615,4,12),(0xd9043,4,53),(23322,5,5),(47065,5,6),(46594,5,7),(46956,5,8),(46755,5,9),(46939,5,10),(46517,5,11),(47349,5,12),(23452,6,6),(47022,6,7),(46857,6,8),(46889,6,9),(46998,6,10),(46878,6,11),(46675,6,12),(0x2c9bf,6,47),(23080,7,7),(46714,7,8),(46316,7,9),(46812,7,10),(46582,7,11),(47522,7,12),(0x8e4bf,7,32),(0x1abe7,7,38),(0x382cf,7,48),(0x1ca5ec,7,50),(0x39fc9,7,55),(23350,8,8),(46619,8,9),(46869,8,10),(46977,8,11),(46815,8,12),(23152,9,9),(46759,9,10),(46831,9,11),(47254,9,12),(23501,10,10),(46762,10,11),(46937,10,12),(0x3c7e0,10,45),(23431,11,11),(47349,11,12),(0x1a344,11,24),(22970,12,12),(0x1b50f,13,53),(69382,17,54),(0xba3f6,24,34),(56759,24,35),(3849,24,38),(11633,24,40),(25741,24,48),(0xc124e,24,53),(0x32481,24,57),(61207,24,58),(7801,25,38),(0x23f3d,25,43),(0x30529,25,48),(67136,25,50),(4635,25,53),(0x89cb9,29,53),(0x212c9,29,54),(0x1a841,29,56),(74387,32,32),(0x12f7d4,32,53),(0x190cfe,34,45),(0x5c1d5,34,56),(0x1c1ffa,35,43),(0xda1bb,35,46),(0x4dc72,35,47),(0x2e396,35,50),(7677,36,38),(0xd5cb3,36,50),(68833,36,51),(0xc2d52,36,52),(0x4d7f6,36,53),(11712,38,46),(13077,39,45),(0x5138e,43,43),(0x8f547,43,47),(0xa9030,43,53),(0x4949b,44,48),(41739,44,53),(0x336ac,44,58),(0x102d40,45,50),(0x1bd98f,45,53),(0x5c105,45,55),(0x77cdf,46,54),(9340,46,58),(0x6f7dd,47,47),(0x2be16,47,49),(0x55b9f,47,52),(0xdcb29,48,54),(0x61618,50,54),(0xbc080,51,58),(0x8fb86,53,56),(0x43b6b,54,55),(0x7b914,56,56),(0x349a8,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1605,![7,16,4,1,20,-22,-24,-1,4,16,-26,40,1]),(136,![3,-33,-17,-14,-16,18,-8,38,7,30,4,19,-40]),(665,![16,-11,21,40,2,22,-8,-5,-23,-26,-2,17,-24]),(1567,![19,-28,-38,22,40,0,0,3,-6,8,-3,-14,19]),(93611,![3,2,1,1,-2,-3,-1,4,-4,1,3,-1,1]),(50,![38,23,-30,-27,10,-12,36,-35,-25,0,21,14,-40])]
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
theorem conclusion : AffineWireTree.Solves t18300 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18300

namespace W113Vega13.C00.N18301
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18301
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18301.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,31358,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020135020404]⟩,⟨2,67909,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x278aa,0x1001010111120,[.raw 2 0x1f7755f 8 0x12f020404013502]⟩,⟨2,0x35d01,0x110101010021,[.raw 2 0x35dddfd 8 0x135020404012f02]⟩,⟨2,61108,0x110101000112,[.raw 2 0x35ddfd7 8 0x135020204013802]⟩,⟨2,20530,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x3d433,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,96510,0x11012001011,[.raw 2 0x3d77f75 8 0x13a02012c020c04]⟩,⟨2,13079,0x110101210001,[.raw 2 0x35dddfd 25 0xf3805360f350532052e052c052b0620021d020f0f15012f02]⟩,⟨2,76195,0x1200110101100,[.raw 2 0x1fd775f 6 0x13302013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18301.length) := [(3302,0,0),(7447,0,1),(7246,0,2),(6715,0,3),(6251,0,4),(7084,0,5),(7138,0,6),(6506,0,7),(6672,0,8),(6365,0,9),(6776,0,10),(6735,0,11),(7059,0,12),(3432,1,1),(7327,1,2),(7590,1,3),(7626,1,4),(6851,1,5),(6773,1,6),(6273,1,7),(5995,1,8),(5822,1,9),(7055,1,10),(6848,1,11),(7660,1,12),(3611,2,2),(7153,2,3),(6655,2,4),(6362,2,5),(7288,2,6),(5988,2,7),(7017,2,8),(5444,2,9),(7540,2,10),(6969,2,11),(6839,2,12),(4129,3,3),(6682,3,4),(7923,3,5),(7847,3,6),(5605,3,7),(6074,3,8),(5909,3,9),(6437,3,10),(5090,3,11),(7164,3,12),(0x56b36,3,35),(0x12de6b,3,45),(92012,3,52),(0xc7fec,3,58),(2900,4,4),(6831,4,5),(7617,4,6),(6437,4,7),(7602,4,8),(7139,4,9),(6611,4,10),(6450,4,11),(6178,4,12),(0x30b3cd,4,56),(3341,5,5),(7690,5,6),(6114,5,7),(7493,5,8),(5948,5,9),(7500,5,10),(5907,5,11),(6249,5,12),(3337,6,6),(6496,6,7),(5501,6,8),(6394,6,9),(6466,6,10),(6041,6,11),(7759,6,12),(4036,7,7),(8134,7,8),(8285,7,9),(6980,7,10),(7833,7,11),(6055,7,12),(23433,7,38),(0x355d0a,7,50),(0x3deb3a,7,53),(2977,8,8),(8570,8,9),(5953,8,10),(7358,8,11),(7317,8,12),(4918,9,9),(6270,9,10),(7723,9,11),(5498,9,12),(0x3f5c7d,9,54),(0xc43ff,9,58),(3388,10,10),(6893,10,11),(7503,10,12),(4342,11,11),(6734,11,12),(3404,12,12),(0x1738ef,12,52),(67073,13,56),(0x46bc6,14,47),(0x1c229,17,46),(0x37cd0,17,54),(0x4aff6,24,35),(0x135a14,24,51),(53167,24,53),(0x6b800,24,54),(42976,25,56),(96642,29,54),(68536,32,32),(0x4a49a,32,35),(0x8713b,32,36),(0x2c3bc,32,44),(75546,32,51),(0x2f80e,32,52),(0xbe29d,34,56),(0x1621e2,34,58),(0x26bd30,35,36),(0x183d96,35,44),(0x12c531,35,45),(0x266c3b,35,47),(0x44973d,35,51),(0x12626f,35,56),(0xc298a,35,58),(0x191e7,36,38),(98195,36,51),(34546,38,46),(6268,38,52),(42433,38,58),(13362,39,44),(26722,40,58),(0x24854,43,56),(0x1b68f,44,47),(0x140f15,44,48),(20148,44,49),(0x239868,44,53),(0x80497,44,55),(0x25861,45,55),(0x381db,46,48),(0x2751d,46,49),(0x19751c,46,50),(0x29de0,46,53),(71898,46,54),(0x6d8c9,47,56),(0x8f3fc,47,58),(0x67b5e,48,54),(0x8f342,48,56),(0xce68d,49,52),(78649,50,51),(0x118640,50,52),(0x1d3115,50,54),(0xe3ebb,50,58),(0x160e5a,51,52),(0xad958,51,58),(0x1fd375,52,53),(0x3f09c,52,55),(0xc9eb1,52,58),(0x5896f,54,54),(0xa6ee5,54,55),(0x8cee1,54,56),(0xfd1a5,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(338,![9,22,16,34,4,9,20,-37,-23,-40,0,-24,18]),(99,![2,-38,-18,-1,-28,35,-1,30,11,-40,39,-36,-5]),(698,![2,-3,5,16,-8,24,7,-8,-11,-40,17,-29,4]),(465,![28,-28,-15,26,40,-26,-9,0,8,-12,23,8,-1]),(98512,![0,1,-4,0,-2,-1,2,3,-1,0,0,0,4]),(305,![4,5,-40,3,-17,-10,15,32,-7,-1,2,-3,39]),(2252,![4,-13,16,0,24,23,-26,13,-40,11,-16,1,27]),(962,![12,15,25,-31,-13,-19,-13,1,-9,-37,21,40,18])]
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
theorem conclusion : AffineWireTree.Solves t18301 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18301

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve18301 : AffineWireTree.Solves t18301 goal := N18301.conclusion
theorem solve18300 : AffineWireTree.Solves t18300 goal := N18300.conclusion
theorem solve18299 : AffineWireTree.Solves t18299 goal := AffineWireTree.combine t18299 l18299 goal solve18300 solve18301
theorem solve18298 : AffineWireTree.Solves t18298 goal := N18298.conclusion
theorem solve18297 : AffineWireTree.Solves t18297 goal := AffineWireTree.combine t18297 l18297 goal solve18298 solve18299
theorem solve18296 : AffineWireTree.Solves t18296 goal := N18296.conclusion
theorem solve18295 : AffineWireTree.Solves t18295 goal := N18295.conclusion
theorem solve18294 : AffineWireTree.Solves t18294 goal := N18294.conclusion
theorem solve18293 : AffineWireTree.Solves t18293 goal := AffineWireTree.combine t18293 l18293 goal solve18294 solve18295
theorem solve18292 : AffineWireTree.Solves t18292 goal := N18292.conclusion
theorem solve18291 : AffineWireTree.Solves t18291 goal := N18291.conclusion
theorem solve18290 : AffineWireTree.Solves t18290 goal := AffineWireTree.combine t18290 l18290 goal solve18291 solve18292
theorem solve18289 : AffineWireTree.Solves t18289 goal := N18289.conclusion
theorem solve18288 : AffineWireTree.Solves t18288 goal := AffineWireTree.combine t18288 l18288 goal solve18289 solve18290
theorem solve18287 : AffineWireTree.Solves t18287 goal := AffineWireTree.combine t18287 l18287 goal solve18288 solve18293
theorem solve18286 : AffineWireTree.Solves t18286 goal := N18286.conclusion
theorem solve18285 : AffineWireTree.Solves t18285 goal := N18285.conclusion
theorem solve18284 : AffineWireTree.Solves t18284 goal := AffineWireTree.combine t18284 l18284 goal solve18285 solve18286
theorem solve18283 : AffineWireTree.Solves t18283 goal := AffineWireTree.combine t18283 l18283 goal solve18284 solve18287
theorem solve18282 : AffineWireTree.Solves t18282 goal := AffineWireTree.combine t18282 l18282 goal solve18283 solve18296
theorem solve18281 : AffineWireTree.Solves t18281 goal := AffineWireTree.combine t18281 l18281 goal solve18282 solve18297
theorem solve18280 : AffineWireTree.Solves t18280 goal := N18280.conclusion
theorem solve18279 : AffineWireTree.Solves t18279 goal := AffineWireTree.combine t18279 l18279 goal solve18280 solve18281
theorem solve18278 : AffineWireTree.Solves t18278 goal := N18278.conclusion
theorem solve18277 : AffineWireTree.Solves t18277 goal := N18277.conclusion
theorem solve18276 : AffineWireTree.Solves t18276 goal := AffineWireTree.combine t18276 l18276 goal solve18277 solve18278
theorem solve18275 : AffineWireTree.Solves t18275 goal := N18275.conclusion
theorem solve18274 : AffineWireTree.Solves t18274 goal := N18274.conclusion
theorem solve18273 : AffineWireTree.Solves t18273 goal := AffineWireTree.combine t18273 l18273 goal solve18274 solve18275
theorem solve18272 : AffineWireTree.Solves t18272 goal := N18272.conclusion
theorem solve18271 : AffineWireTree.Solves t18271 goal := AffineWireTree.combine t18271 l18271 goal solve18272 solve18273
theorem solve18270 : AffineWireTree.Solves t18270 goal := N18270.conclusion
theorem solve18269 : AffineWireTree.Solves t18269 goal := N18269.conclusion
theorem solve18268 : AffineWireTree.Solves t18268 goal := AffineWireTree.combine t18268 l18268 goal solve18269 solve18270
theorem solve18267 : AffineWireTree.Solves t18267 goal := N18267.conclusion
theorem solve18266 : AffineWireTree.Solves t18266 goal := AffineWireTree.combine t18266 l18266 goal solve18267 solve18268
theorem solve18265 : AffineWireTree.Solves t18265 goal := N18265.conclusion
theorem solve18264 : AffineWireTree.Solves t18264 goal := AffineWireTree.combine t18264 l18264 goal solve18265 solve18266
theorem solve18263 : AffineWireTree.Solves t18263 goal := N18263.conclusion
theorem solve18262 : AffineWireTree.Solves t18262 goal := N18262.conclusion
theorem solve18261 : AffineWireTree.Solves t18261 goal := N18261.conclusion
theorem solve18260 : AffineWireTree.Solves t18260 goal := AffineWireTree.combine t18260 l18260 goal solve18261 solve18262
theorem solve18259 : AffineWireTree.Solves t18259 goal := AffineWireTree.combine t18259 l18259 goal solve18260 solve18263
theorem solve18258 : AffineWireTree.Solves t18258 goal := AffineWireTree.combine t18258 l18258 goal solve18259 solve18264
theorem solve18257 : AffineWireTree.Solves t18257 goal := AffineWireTree.combine t18257 l18257 goal solve18258 solve18271
theorem solve18256 : AffineWireTree.Solves t18256 goal := N18256.conclusion
theorem solve18255 : AffineWireTree.Solves t18255 goal := N18255.conclusion
theorem solve18254 : AffineWireTree.Solves t18254 goal := N18254.conclusion
theorem solve18253 : AffineWireTree.Solves t18253 goal := AffineWireTree.combine t18253 l18253 goal solve18254 solve18255
theorem solve18252 : AffineWireTree.Solves t18252 goal := AffineWireTree.combine t18252 l18252 goal solve18253 solve18256
theorem solve18251 : AffineWireTree.Solves t18251 goal := N18251.conclusion
theorem solve18250 : AffineWireTree.Solves t18250 goal := N18250.conclusion
theorem solve18249 : AffineWireTree.Solves t18249 goal := AffineWireTree.combine t18249 l18249 goal solve18250 solve18251
theorem solve18248 : AffineWireTree.Solves t18248 goal := AffineWireTree.combine t18248 l18248 goal solve18249 solve18252
theorem solve18247 : AffineWireTree.Solves t18247 goal := AffineWireTree.combine t18247 l18247 goal solve18248 solve18257
theorem solve18246 : AffineWireTree.Solves t18246 goal := N18246.conclusion
theorem solve18245 : AffineWireTree.Solves t18245 goal := N18245.conclusion
theorem solve18244 : AffineWireTree.Solves t18244 goal := AffineWireTree.combine t18244 l18244 goal solve18245 solve18246
theorem solve18243 : AffineWireTree.Solves t18243 goal := N18243.conclusion
theorem solve18242 : AffineWireTree.Solves t18242 goal := N18242.conclusion
theorem solve18241 : AffineWireTree.Solves t18241 goal := AffineWireTree.combine t18241 l18241 goal solve18242 solve18243
theorem solve18240 : AffineWireTree.Solves t18240 goal := AffineWireTree.combine t18240 l18240 goal solve18241 solve18244
theorem solve18239 : AffineWireTree.Solves t18239 goal := AffineWireTree.combine t18239 l18239 goal solve18240 solve18247
theorem solve18238 : AffineWireTree.Solves t18238 goal := AffineWireTree.combine t18238 l18238 goal solve18239 solve18276
theorem solve18237 : AffineWireTree.Solves t18237 goal := N18237.conclusion
theorem solve18236 : AffineWireTree.Solves t18236 goal := AffineWireTree.combine t18236 l18236 goal solve18237 solve18238
theorem solve18235 : AffineWireTree.Solves t18235 goal := AffineWireTree.combine t18235 l18235 goal solve18236 solve18279
theorem solve18234 : AffineWireTree.Solves t18234 goal := N18234.conclusion
theorem solve18233 : AffineWireTree.Solves t18233 goal := N18233.conclusion
theorem solve18232 : AffineWireTree.Solves t18232 goal := AffineWireTree.combine t18232 l18232 goal solve18233 solve18234
theorem solve18231 : AffineWireTree.Solves t18231 goal := N18231.conclusion
theorem solve18230 : AffineWireTree.Solves t18230 goal := AffineWireTree.combine t18230 l18230 goal solve18231 solve18232
theorem solve18229 : AffineWireTree.Solves t18229 goal := N18229.conclusion
theorem solve18228 : AffineWireTree.Solves t18228 goal := N18228.conclusion
theorem solve18227 : AffineWireTree.Solves t18227 goal := AffineWireTree.combine t18227 l18227 goal solve18228 solve18229
theorem solve18226 : AffineWireTree.Solves t18226 goal := AffineWireTree.combine t18226 l18226 goal solve18227 solve18230
theorem solve18225 : AffineWireTree.Solves t18225 goal := N18225.conclusion
theorem solve18224 : AffineWireTree.Solves t18224 goal := N18224.conclusion
theorem solve18223 : AffineWireTree.Solves t18223 goal := AffineWireTree.combine t18223 l18223 goal solve18224 solve18225
theorem solve18222 : AffineWireTree.Solves t18222 goal := N18222.conclusion
theorem solve18221 : AffineWireTree.Solves t18221 goal := AffineWireTree.combine t18221 l18221 goal solve18222 solve18223
theorem solve18220 : AffineWireTree.Solves t18220 goal := N18220.conclusion
theorem solve18219 : AffineWireTree.Solves t18219 goal := N18219.conclusion
theorem solve18218 : AffineWireTree.Solves t18218 goal := N18218.conclusion
theorem solve18217 : AffineWireTree.Solves t18217 goal := AffineWireTree.combine t18217 l18217 goal solve18218 solve18219
theorem solve18216 : AffineWireTree.Solves t18216 goal := AffineWireTree.combine t18216 l18216 goal solve18217 solve18220
theorem solve18215 : AffineWireTree.Solves t18215 goal := N18215.conclusion
theorem solve18214 : AffineWireTree.Solves t18214 goal := AffineWireTree.combine t18214 l18214 goal solve18215 solve18216
theorem solve18213 : AffineWireTree.Solves t18213 goal := AffineWireTree.combine t18213 l18213 goal solve18214 solve18221
theorem solve18212 : AffineWireTree.Solves t18212 goal := N18212.conclusion
theorem solve18211 : AffineWireTree.Solves t18211 goal := N18211.conclusion
theorem solve18210 : AffineWireTree.Solves t18210 goal := N18210.conclusion
theorem solve18209 : AffineWireTree.Solves t18209 goal := AffineWireTree.combine t18209 l18209 goal solve18210 solve18211
theorem solve18208 : AffineWireTree.Solves t18208 goal := AffineWireTree.combine t18208 l18208 goal solve18209 solve18212
theorem solve18207 : AffineWireTree.Solves t18207 goal := AffineWireTree.combine t18207 l18207 goal solve18208 solve18213
theorem solve18206 : AffineWireTree.Solves t18206 goal := N18206.conclusion
theorem solve18205 : AffineWireTree.Solves t18205 goal := N18205.conclusion
theorem solve18204 : AffineWireTree.Solves t18204 goal := N18204.conclusion
theorem solve18203 : AffineWireTree.Solves t18203 goal := AffineWireTree.combine t18203 l18203 goal solve18204 solve18205
theorem solve18202 : AffineWireTree.Solves t18202 goal := N18202.conclusion
theorem solve18201 : AffineWireTree.Solves t18201 goal := AffineWireTree.combine t18201 l18201 goal solve18202 solve18203
theorem solve18200 : AffineWireTree.Solves t18200 goal := N18200.conclusion
theorem solve18199 : AffineWireTree.Solves t18199 goal := AffineWireTree.combine t18199 l18199 goal solve18200 solve18201
theorem solve18198 : AffineWireTree.Solves t18198 goal := AffineWireTree.combine t18198 l18198 goal solve18199 solve18206
theorem solve18197 : AffineWireTree.Solves t18197 goal := N18197.conclusion
theorem solve18196 : AffineWireTree.Solves t18196 goal := N18196.conclusion
theorem solve18195 : AffineWireTree.Solves t18195 goal := N18195.conclusion
theorem solve18194 : AffineWireTree.Solves t18194 goal := AffineWireTree.combine t18194 l18194 goal solve18195 solve18196
theorem solve18193 : AffineWireTree.Solves t18193 goal := AffineWireTree.combine t18193 l18193 goal solve18194 solve18197
theorem solve18192 : AffineWireTree.Solves t18192 goal := N18192.conclusion
theorem solve18191 : AffineWireTree.Solves t18191 goal := AffineWireTree.combine t18191 l18191 goal solve18192 solve18193
theorem solve18190 : AffineWireTree.Solves t18190 goal := AffineWireTree.combine t18190 l18190 goal solve18191 solve18198
theorem solve18189 : AffineWireTree.Solves t18189 goal := N18189.conclusion
theorem solve18188 : AffineWireTree.Solves t18188 goal := AffineWireTree.combine t18188 l18188 goal solve18189 solve18190
theorem solve18187 : AffineWireTree.Solves t18187 goal := N18187.conclusion
theorem solve18186 : AffineWireTree.Solves t18186 goal := N18186.conclusion
theorem solve18185 : AffineWireTree.Solves t18185 goal := AffineWireTree.combine t18185 l18185 goal solve18186 solve18187
theorem solve18184 : AffineWireTree.Solves t18184 goal := N18184.conclusion
theorem solve18183 : AffineWireTree.Solves t18183 goal := AffineWireTree.combine t18183 l18183 goal solve18184 solve18185
theorem solve18182 : AffineWireTree.Solves t18182 goal := N18182.conclusion
theorem solve18181 : AffineWireTree.Solves t18181 goal := AffineWireTree.combine t18181 l18181 goal solve18182 solve18183
theorem solve18180 : AffineWireTree.Solves t18180 goal := AffineWireTree.combine t18180 l18180 goal solve18181 solve18188
theorem solve18179 : AffineWireTree.Solves t18179 goal := AffineWireTree.combine t18179 l18179 goal solve18180 solve18207
theorem solve18178 : AffineWireTree.Solves t18178 goal := AffineWireTree.combine t18178 l18178 goal solve18179 solve18226
theorem solve18177 : AffineWireTree.Solves t18177 goal := AffineWireTree.combine t18177 l18177 goal solve18178 solve18235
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
    have v18176 : Valid t18176 x := by
      refine push_valid 38 t17626 ⟨negLinear l17626, true⟩ x v17626 ?_
      change 0 < evalLinear (negLinear l17626) x
      rw [evalLinear_neg, e17626]
      exact neg_pos.mpr (hneg 1619 (by decide))
    have e18176 : evalLinear l18176 x = signedMass w 7303 := eval_mask w 7303 l18176 (by decide +kernel)
    have v18177 : Valid t18177 x := by
      refine push_valid 38 t18176 ⟨l18176, false⟩ x v18176 ?_
      change 0 ≤ evalLinear l18176 x
      rw [e18176]
      exact hpos 7303 (by decide)
    exact solve18177 x (fun j => hw.nonneg _) (weights_mass w hw) v18177
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1.H3 := W113Vega13.PhysicalCase.solution
