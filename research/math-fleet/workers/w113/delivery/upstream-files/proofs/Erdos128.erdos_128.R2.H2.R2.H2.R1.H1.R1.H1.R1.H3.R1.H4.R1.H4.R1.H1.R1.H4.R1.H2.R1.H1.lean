import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
def t3799 := AffineClosure.positive t3798 l3798
def l3799 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t3800 := AffineClosure.positive t3799 l3799
def l3800 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,1,-1,-1,-1]
def t3801 := AffineClosure.positive t3800 l3800
def l3801 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3802 := AffineClosure.positive t3801 l3801
def l3802 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3803 := AffineClosure.positive t3802 l3802
def l3803 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t3804 := AffineClosure.positive t3803 l3803
def t3805 := AffineClosure.negative t3803 l3803
def t3806 := AffineClosure.negative t3802 l3802
def t3807 := AffineClosure.negative t3801 l3801
def l3807 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t3808 := AffineClosure.positive t3807 l3807
def l3808 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3809 := AffineClosure.positive t3808 l3808
def l3809 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t3810 := AffineClosure.positive t3809 l3809
def l3810 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t3811 := AffineClosure.positive t3810 l3810
def l3811 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t3812 := AffineClosure.positive t3811 l3811
def t3813 := AffineClosure.negative t3811 l3811
def t3814 := AffineClosure.negative t3810 l3810
def l3814 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t3815 := AffineClosure.positive t3814 l3814
def t3816 := AffineClosure.negative t3814 l3814
def t3817 := AffineClosure.negative t3809 l3809
def l3817 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3818 := AffineClosure.positive t3817 l3817
def t3819 := AffineClosure.negative t3817 l3817
def l3819 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t3820 := AffineClosure.positive t3819 l3819
def t3821 := AffineClosure.negative t3819 l3819
def t3822 := AffineClosure.negative t3808 l3808
def t3823 := AffineClosure.negative t3807 l3807
def l3823 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3824 := AffineClosure.positive t3823 l3823
def l3824 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t3825 := AffineClosure.positive t3824 l3824
def l3825 : Linear 13 := ![-1,-1,1,1,1,-1,-1,-1,1,-1,1,1,-1]
def t3826 := AffineClosure.positive t3825 l3825
def l3826 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t3827 := AffineClosure.positive t3826 l3826
def t3828 := AffineClosure.negative t3826 l3826
def t3829 := AffineClosure.negative t3825 l3825
def l3829 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t3830 := AffineClosure.positive t3829 l3829
def l3830 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t3831 := AffineClosure.positive t3830 l3830
def l3831 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t3832 := AffineClosure.positive t3831 l3831
def t3833 := AffineClosure.negative t3831 l3831
def t3834 := AffineClosure.negative t3830 l3830
def t3835 := AffineClosure.negative t3829 l3829
def l3835 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t3836 := AffineClosure.positive t3835 l3835
def l3836 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t3837 := AffineClosure.positive t3836 l3836
def t3838 := AffineClosure.negative t3836 l3836
def t3839 := AffineClosure.negative t3835 l3835
def t3840 := AffineClosure.negative t3824 l3824
def l3840 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t3841 := AffineClosure.positive t3840 l3840
def l3841 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t3842 := AffineClosure.positive t3841 l3841
def l3842 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t3843 := AffineClosure.positive t3842 l3842
def l3843 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3844 := AffineClosure.positive t3843 l3843
def l3844 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t3845 := AffineClosure.positive t3844 l3844
def t3846 := AffineClosure.negative t3844 l3844
def l3846 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,-1]
def t3847 := AffineClosure.positive t3846 l3846
def l3847 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t3848 := AffineClosure.positive t3847 l3847
def t3849 := AffineClosure.negative t3847 l3847
def t3850 := AffineClosure.negative t3846 l3846
def l3850 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t3851 := AffineClosure.positive t3850 l3850
def t3852 := AffineClosure.negative t3850 l3850
def t3853 := AffineClosure.negative t3843 l3843
def l3853 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t3854 := AffineClosure.positive t3853 l3853
def l3854 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3855 := AffineClosure.positive t3854 l3854
def t3856 := AffineClosure.negative t3854 l3854
def t3857 := AffineClosure.negative t3853 l3853
def l3857 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t3858 := AffineClosure.positive t3857 l3857
def t3859 := AffineClosure.negative t3857 l3857
def l3859 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t3860 := AffineClosure.positive t3859 l3859
def t3861 := AffineClosure.negative t3859 l3859
def t3862 := AffineClosure.negative t3842 l3842
def l3862 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t3863 := AffineClosure.positive t3862 l3862
def l3863 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t3864 := AffineClosure.positive t3863 l3863
def t3865 := AffineClosure.negative t3863 l3863
def t3866 := AffineClosure.negative t3862 l3862
def l3866 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t3867 := AffineClosure.positive t3866 l3866
def t3868 := AffineClosure.negative t3866 l3866
def l3868 : Linear 13 := ![1,-1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t3869 := AffineClosure.positive t3868 l3868
def t3870 := AffineClosure.negative t3868 l3868
def l3870 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t3871 := AffineClosure.positive t3870 l3870
def t3872 := AffineClosure.negative t3870 l3870
def l3872 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,1,1,1,-1,1]
def t3873 := AffineClosure.positive t3872 l3872
def l3873 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t3874 := AffineClosure.positive t3873 l3873
def t3875 := AffineClosure.negative t3873 l3873
def l3875 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t3876 := AffineClosure.positive t3875 l3875
def t3877 := AffineClosure.negative t3875 l3875
def t3878 := AffineClosure.negative t3872 l3872
def t3879 := AffineClosure.negative t3841 l3841
def l3879 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t3880 := AffineClosure.positive t3879 l3879
def t3881 := AffineClosure.negative t3879 l3879
def t3882 := AffineClosure.negative t3840 l3840
def l3882 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t3883 := AffineClosure.positive t3882 l3882
def t3884 := AffineClosure.negative t3882 l3882
def l3884 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t3885 := AffineClosure.positive t3884 l3884
def l3885 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t3886 := AffineClosure.positive t3885 l3885
def t3887 := AffineClosure.negative t3885 l3885
def l3887 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t3888 := AffineClosure.positive t3887 l3887
def t3889 := AffineClosure.negative t3887 l3887
def l3889 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t3890 := AffineClosure.positive t3889 l3889
def t3891 := AffineClosure.negative t3889 l3889
def t3892 := AffineClosure.negative t3884 l3884
def l3892 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t3893 := AffineClosure.positive t3892 l3892
def l3893 : Linear 13 := ![-1,-1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t3894 := AffineClosure.positive t3893 l3893
def t3895 := AffineClosure.negative t3893 l3893
def l3895 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t3896 := AffineClosure.positive t3895 l3895
def t3897 := AffineClosure.negative t3895 l3895
def t3898 := AffineClosure.negative t3892 l3892
def t3899 := AffineClosure.negative t3823 l3823
def l3899 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t3900 := AffineClosure.positive t3899 l3899
def t3901 := AffineClosure.negative t3899 l3899
def l3901 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t3902 := AffineClosure.positive t3901 l3901
def t3903 := AffineClosure.negative t3901 l3901
def l3903 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t3904 := AffineClosure.positive t3903 l3903
def l3904 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t3905 := AffineClosure.positive t3904 l3904
def l3905 : Linear 13 := ![-1,-1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t3906 := AffineClosure.positive t3905 l3905
def t3907 := AffineClosure.negative t3905 l3905
def l3907 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t3908 := AffineClosure.positive t3907 l3907
def t3909 := AffineClosure.negative t3907 l3907
def t3910 := AffineClosure.negative t3904 l3904
def t3911 := AffineClosure.negative t3903 l3903
def l3911 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t3912 := AffineClosure.positive t3911 l3911
def t3913 := AffineClosure.negative t3911 l3911
end W113Vega13.C08

namespace W113Vega13.C08.N3804
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3804
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3804.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x275f1,0x2101001010011,[.raw 2 0x377ddf5 6 0x13602013102]⟩,⟨2,65775,0x1101001010021,[.raw 2 0x177ddfd 6 0x13602012702]⟩,⟨2,64248,0x1101001020011,[.raw 2 0x177dff5 11 0x13602012b192701261907]⟩,⟨2,0x27036,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x25afb,0x1101201010001,[.raw 2 0x177ddfd 10 0x1360131012d06012702]⟩,⟨2,81678,0x101201010001,[.raw 2 0x377ddfd 10 0x12d0201360131012706]⟩,⟨2,0x297f7,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0x22e32,0x100101211000,[.raw 2 0x37ddd7f 27 0x1380219350c2b022a04a622141678156e140a0f6e0e0a0d04f115]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3804.length) := [(15094,0,0),(29088,0,1),(28271,0,2),(29296,0,3),(29021,0,4),(28866,0,5),(28746,0,6),(28669,0,7),(29126,0,8),(29228,0,9),(28666,0,10),(28339,0,11),(28852,0,12),(14787,1,1),(29349,1,2),(29524,1,3),(28303,1,4),(28930,1,5),(28896,1,6),(28593,1,7),(29292,1,8),(29234,1,9),(28720,1,10),(28455,1,11),(29008,1,12),(14595,2,2),(29234,2,3),(28362,2,4),(28968,2,5),(29429,2,6),(29443,2,7),(29085,2,8),(29528,2,9),(28852,2,10),(28860,2,11),(28474,2,12),(14710,3,3),(28539,3,4),(28906,3,5),(28750,3,6),(28477,3,7),(29196,3,8),(29145,3,9),(28695,3,10),(28429,3,11),(29018,3,12),(150,3,25),(0xbdfd6,3,54),(14672,4,4),(28977,4,5),(29213,4,6),(29375,4,7),(28907,4,8),(28857,4,9),(29142,4,10),(29244,4,11),(28782,4,12),(14509,5,5),(28666,5,6),(28686,5,7),(28835,5,8),(28550,5,9),(29037,5,10),(29215,5,11),(29275,5,12),(14807,6,6),(29435,6,7),(28912,6,8),(29610,6,9),(28864,6,10),(28461,6,11),(28284,6,12),(0x16fab9,6,45),(14602,7,7),(28889,7,8),(29033,7,9),(28978,7,10),(28964,7,11),(28679,7,12),(14479,8,8),(29241,8,9),(28725,8,10),(28529,8,11),(28720,8,12),(14896,9,9),(28627,9,10),(27997,9,11),(28216,9,12),(27330,9,43),(0x233343,9,52),(14559,10,10),(29335,10,11),(29059,10,12),(0x5bf76,10,14),(15008,11,11),(29627,11,12),(14671,12,12),(44626,12,43),(0x482c9,13,45),(0x1daa3,14,29),(11551,14,43),(52468,14,46),(0xc540f,14,51),(0x90c97,14,56),(0x46875,16,51),(21162,17,43),(0x45bc8,17,52),(28007,22,24),(79362,22,52),(88933,22,53),(44103,24,32),(0x84f6c,24,35),(0xcdb0c,24,45),(0x20db3,24,46),(0x7916b,24,49),(0xd661c,24,51),(0xa691a,24,52),(0x854d8,24,54),(4424,25,32),(0x4e24b,25,45),(0x3c897,25,46),(14220,28,43),(0x68572,29,35),(0x4419a,29,45),(0x49a46,29,51),(0x23e0a,29,56),(0x220f8,30,56),(90701,31,55),(0x6017c,31,56),(0x2ed47,32,51),(0xdd4f8,32,56),(3729,33,35),(0x2ed8d,34,51),(0x3b54ea,34,52),(0xf03a2,35,39),(75643,35,43),(0x4b752,35,51),(0xc2ec8,35,52),(0x1c239,35,53),(0x282db0,35,54),(57008,36,50),(0x23f637,36,56),(18558,37,43),(781,38,43),(2932,38,52),(0x1c3a2,39,50),(61231,39,56),(2814,40,43),(10630,42,53),(53703,43,45),(4772,43,47),(93020,43,50),(13372,43,51),(0x1369fa,45,46),(0x35ae6,45,48),(0x14d1c2,45,53),(0x114203,45,54),(0x3d519,49,53),(0xa7b59,50,52),(93703,50,55),(0x28c60,51,53),(0x143454,51,54),(0xa018a,51,55),(0x19084d,51,56),(0x147a2f,52,54),(0x31b49,55,55),(30067,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(41418,![1,1,3,-1,-1,1,-1,1,0,-2,-4,2,-1]),(109,![19,24,-17,28,-21,14,-40,-31,1,-12,1,-4,32]),(415,![22,24,17,19,-14,-12,14,-3,16,33,-18,-40,-21]),(79454,![0,2,-1,-1,1,-2,4,-4,-1,3,-2,3,3]),(1665,![1,4,5,-4,-7,3,-26,-4,1,-40,-15,40,14]),(1207,![1,19,-5,27,7,12,-40,-15,-14,12,12,-23,40]),(2535,![6,-9,40,-13,1,-12,10,-19,14,-4,6,-11,23])]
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
theorem conclusion : AffineWireTree.Solves t3804 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3804

namespace W113Vega13.C08.N3805
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3805
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3805.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2f174,0x1101001010021,[.raw 2 0x177ddfd 6 0x13602012702]⟩,⟨2,0x33e78,0x2101001010011,[.raw 2 0x377ddf5 6 0x13602013102]⟩,⟨2,0x23aca,0x1101201010001,[.raw 2 0x177ddfd 10 0x138012f012d06012702]⟩,⟨2,64135,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,49166,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013602]⟩,⟨2,991,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,98220,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0x18918,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,21041,0x2100101111000,[.raw 2 0x37dd57f 6 0x12f02013802]⟩,⟨2,3389,0x1010210101110,[.raw 2 0x1df7757 10 0x138012f012706012d02]⟩,⟨2,56204,0x110011001012,[.raw 2 0x35f5f77 12 0x1330201380134012d022208]⟩,⟨2,54616,0x100101111002,[.raw 2 0x37dd57f 12 0x1340133012d022208013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3805.length) := [(18046,0,0),(37730,0,1),(38329,0,2),(38484,0,3),(37113,0,4),(38367,0,5),(37812,0,6),(38377,0,7),(37786,0,8),(38408,0,9),(38210,0,10),(37991,0,11),(38641,0,12),(18619,1,1),(38037,1,2),(38830,1,3),(37371,1,4),(37183,1,5),(37284,1,6),(38181,1,7),(37602,1,8),(37738,1,9),(38774,1,10),(38303,1,11),(38405,1,12),(0x274db3,1,45),(19693,2,2),(36606,2,3),(38343,2,4),(38773,2,5),(37013,2,6),(37501,2,7),(36351,2,8),(37250,2,9),(38636,2,10),(36762,2,11),(37699,2,12),(0x121024,2,51),(19109,3,3),(37499,3,4),(38155,3,5),(37542,3,6),(38379,3,7),(38433,3,8),(38096,3,9),(37137,3,10),(36681,3,11),(38161,3,12),(0x74530,3,25),(29653,3,43),(19198,4,4),(37483,4,5),(38579,4,6),(37288,4,7),(38790,4,8),(38093,4,9),(37148,4,10),(38182,4,11),(37608,4,12),(18342,5,5),(37419,5,6),(37902,5,7),(38004,5,8),(36902,5,9),(38674,5,10),(38582,5,11),(37522,5,12),(19379,6,6),(37291,6,7),(37462,6,8),(37776,6,9),(37052,6,10),(39857,6,11),(37347,6,12),(19212,7,7),(37778,7,8),(37654,7,9),(38520,7,10),(37104,7,11),(37804,7,12),(18419,8,8),(38891,8,9),(37103,8,10),(37999,8,11),(39211,8,12),(18949,9,9),(36668,9,10),(38270,9,11),(38333,9,12),(0x45ba9,9,25),(18860,10,10),(37785,10,11),(37714,10,12),(18968,11,11),(35798,11,12),(19160,12,12),(0x4d426,12,43),(0x2305a,14,52),(0x47c57,16,51),(0x2a59a,16,52),(0x32e7f,17,52),(0x39aa9,20,52),(7571,21,24),(27097,21,53),(1223,24,25),(53191,24,29),(0xb8811,24,35),(4055,24,43),(0x5e130,24,45),(80806,24,47),(0x3d004,24,49),(0x4369e,24,51),(0x59d56,25,35),(0xe06de,25,45),(15855,25,54),(0x4ac9a,25,56),(0xbf285,29,35),(0x7f059,29,45),(0x8a9d5,29,56),(0x5cca0,30,36),(0x27418,30,51),(0x2602f,31,36),(8637,32,32),(0x4651c,32,36),(0xe31fd,32,45),(0x9afed,32,51),(7680,32,55),(0x316aaa,34,52),(0x37df2e,35,36),(0xcb9e4,35,39),(0x25bd6,35,43),(0x52fe0,35,47),(0xec72d,35,51),(0x56d49,35,52),(0x167891,35,53),(0x2b31c7,35,54),(0x176b7e,36,45),(0x49155,36,51),(95624,36,53),(0x42571,36,55),(3932,38,43),(30040,38,52),(544,40,43),(4559,42,52),(0x22f60,43,45),(1049,43,47),(53151,43,49),(58718,43,50),(33166,43,51),(0x106904,45,51),(0x125362,45,53),(0x1a71d8,45,54),(0xa185f,49,53),(0xa3b0e,51,53),(0x20ee2a,51,54),(2425,51,55),(0xe058f,52,53),(0x162c13,52,54),(0x1a6f0,52,56),(0x21ee7,53,55),(0x4c722,54,56),(0x1b17a,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(266,![1,-7,-26,21,5,2,10,-5,4,32,34,-40,-6]),(19089,![2,1,-4,3,-2,2,-4,-1,2,-1,-2,1,2]),(1905,![2,11,38,1,-19,17,-40,17,-21,-16,26,-34,19]),(2885,![6,11,-19,7,-26,10,11,25,-13,-24,25,18,-40]),(957,![11,4,-40,39,-4,-11,-15,14,22,24,-2,-35,25]),(91457,![0,3,-2,0,0,1,-4,-2,2,-4,-2,4,1]),(168,![8,40,-9,-30,-10,32,20,0,21,2,-17,-39,-28]),(1119,![12,-8,9,6,-11,-31,11,-4,40,-12,7,5,-22])]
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
theorem conclusion : AffineWireTree.Solves t3805 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3805

namespace W113Vega13.C08.N3806
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3806
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3806.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x87a839a,0x2101001010011,[.raw 2 0x377ddf5 6 0x13602013102]⟩,⟨2,0xdbf4ae9,0x1101001010021,[.raw 2 0x177ddfd 6 0x13602012702]⟩,⟨2,0x5ec6383,0x1101201010001,[.raw 2 0x177ddfd 10 0x1360131012d06012702]⟩,⟨2,0x1f574f9,0x1001010121100,[.raw 2 0x1f7775f 10 0x137020204012e022404]⟩,⟨2,0xcafc340,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0xbc6b0e3,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩,⟨2,0x38ed23,0x110101020111,[.raw 2 0x35ddfd5 25 0xa350534012b1e240620021e061d02100c0e0a011e15013702]⟩,⟨2,0x4cfc1bb,0x2010110101100,[.raw 2 0x3dd775f 6 0x13102013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3806.length) := [(13180,0,0),(24232,0,1),(25221,0,2),(25656,0,3),(22370,0,4),(23958,0,5),(22862,0,6),(22799,0,7),(24558,0,8),(25735,0,9),(22894,0,10),(23686,0,11),(24565,0,12),(13089,1,1),(23353,1,2),(22462,1,3),(23366,1,4),(26131,1,5),(24516,1,6),(23707,1,7),(24619,1,8),(23117,1,9),(22670,1,10),(23128,1,11),(22481,1,12),(12650,2,2),(25444,2,3),(23294,2,4),(23238,2,5),(23337,2,6),(23330,2,7),(23939,2,8),(25433,2,9),(23895,2,10),(23889,2,11),(24602,2,12),(0x11314dac,2,35),(0x9a5bcae,2,36),(0x4cf279be,2,49),(0x1ec4cfe2,2,51),(13409,3,3),(23183,3,4),(22542,3,5),(22744,3,6),(22997,3,7),(24025,3,8),(26161,3,9),(24279,3,10),(24155,3,11),(25369,3,12),(0x7b2e623,3,54),(12573,4,4),(23391,4,5),(24782,4,6),(24751,4,7),(23462,4,8),(23251,4,9),(25203,4,10),(24207,4,11),(23969,4,12),(13102,5,5),(24158,5,6),(23842,5,7),(24620,5,8),(22668,5,9),(22279,5,10),(23819,5,11),(22558,5,12),(12335,6,6),(24187,6,7),(23997,6,8),(22872,6,9),(24684,6,10),(23836,6,11),(23351,6,12),(0xb8dd8db9,6,45),(12451,7,7),(23708,7,8),(22656,7,9),(24133,7,10),(24805,7,11),(23968,7,12),(12140,8,8),(24250,8,9),(23390,8,10),(23406,8,11),(23684,8,12),(12971,9,9),(24560,9,10),(23794,9,11),(25114,9,12),(0x4770bb86,9,52),(13266,10,10),(23432,10,11),(24579,10,12),(0x6ace5475,10,55),(12359,11,11),(24303,11,12),(12610,12,12),(0x3baf2b1a,12,53),(0x66e13704,12,55),(0x923f1d,14,25),(0x3b670841,14,35),(0x50a1833,14,36),(0x3c30dcf,14,43),(0x1aab2282,14,45),(0x1b6e955a,14,52),(0xe95fae6,14,54),(0x8b63a,15,43),(0xfafdfec,16,52),(0x732be9,17,43),(0x457696ee,17,52),(0x35e85e8,18,43),(0x142b6f46,20,52),(0x131c320,21,45),(0xd78a5,21,53),(0x12861e90,21,55),(0x1c153b9,22,55),(0x17c1b0c6,24,35),(0x1f5161e2,24,51),(0x111ea68e,25,45),(0x600315f,25,51),(0x37808a,26,45),(0x5c313f,29,52),(0x67b9c2,29,55),(0x31e48bcf,30,35),(0x2a9bcf3b,30,51),(0x3d0b921,31,35),(0x2025490f,32,35),(0x4ead8a91,32,36),(0x723bff,32,42),(0x11f929f,32,43),(0x1fcef187,32,45),(0xb510b8d,32,49),(0x24792757,32,51),(0x7f9730,34,43),(0xb151320f,34,52),(0x1b01842c,35,36),(0x7a85ccda,35,53),(0x6d24887e,35,54),(0xee5d8a5,36,51),(0x1422766,38,45),(0x27b456,43,43),(0x1b1f85f,43,45),(0x414ecb1,43,47),(0x1664c01,43,49),(0xa873d3,43,50),(0xb22450,43,54),(0x3609263,43,55),(0xc3e74e2,45,45),(0x1df7c19,45,46),(0x9e1bc11d,45,48),(0x991b20ef,45,53),(0x30c440ec,45,55),(0xda7751b,46,54),(0x7af2589,46,55),(0x1b8a266e,49,53),(0x20036665,50,52),(0x3c7f49d,51,53),(0x685604b5,51,54),(0x39420e36,52,53),(0x214ded7c,52,54),(0x2c8c6121,52,55),(0x225f6efa,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x365408b,![0,1,0,-1,-1,2,-2,1,0,-3,-4,3,0]),(0x5585e,![0,7,3,-10,-8,16,-15,11,1,-26,-40,32,-4]),(0x135c42d,![1,1,0,0,-3,2,3,3,2,2,-3,-4,-4]),(0xf15f3,![9,13,-1,4,-4,1,18,-5,3,25,8,-40,-11]),(38843,![27,-19,34,40,-13,-23,-21,-19,-2,30,2,11,17]),(49354,![40,23,10,21,-33,21,-24,-24,21,13,-35,-2,0]),(0xb238b,![9,-12,25,1,-3,-10,10,-8,-10,40,16,-32,2]),(0x5826c,![15,14,13,12,-15,3,-35,-19,19,-23,-25,40,5]),(29853,![3,-40,4,31,4,-34,-15,10,-7,17,12,14,33]),(0x810a1,![32,10,40,-12,-22,-25,13,1,19,6,0,-26,9])]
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
theorem conclusion : AffineWireTree.Solves t3806 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3806

namespace W113Vega13.C08.N3812
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3812
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3812.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1e0369ca6e7fbff9b333a12,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013602]⟩,⟨2,0x47588cf52611bd22b7235be,0x20110101100,[.raw 2 0x3fd775f 8 0x13602012e020c04]⟩,⟨2,0x9debf049d079dab77b0f20,0x10210101100,[.raw 2 0x3df775f 10 0x13602012d020c020106]⟩,⟨2,0x10e41b37cd79074774da6f0,0x10120101100,[.raw 2 0x3ddf75f 8 0x136020139020b04]⟩,⟨2,0x2ac013e701ea05ba1e422a2,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x30b70015b7c4e1fd372b968,0x1101021010011,[.raw 2 0x177ddf5 8 0x139020b04013602]⟩,⟨2,0x23f52f0b09a7bd20f76df54,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013802]⟩,⟨2,0x3935b322cd931b259a13472,0x111012000011,[.raw 2 0x3577ff5 6 0x13002013402]⟩,⟨2,0x27defb1fb449a411703a12,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x28a52bd6ce45f5e5856df98,0x101201010001,[.raw 2 0x377ddfd 21 0x12d02053b05370a31021e021d0219021402101411]⟩,⟨2,0x1026cf43c45f908afec1b24,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0x71e8063451a3804a2ac1362,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404013002]⟩,⟨2,0x6c32cd944fced056da5e8,0x1000101211100,[.raw 2 0x1fddd5f 8 0x134020130022204]⟩,⟨2,0x5f80e206a4decdd699e26,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x139020136020b04]⟩,⟨2,0x2da843f2b77b74f6004e520,0x1010010001112,[.raw 2 0x1df7f57 11 0x13b02192c012b012a1907]⟩,⟨2,0x215069807503f89175146e4,0x1001010121100,[.raw 2 0x1f7775f 8 0x13802012e022404]⟩,⟨2,0x619904734fc57691c3758a2,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13b02012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3812.length) := [(0x47567cf930c9ec792a3a1bc,12,43),(0x687d74657bd7dd7490dd90,13,51),(0x1f52021726a79f5e29fafe4,13,58),(0x11abd73694113a978a74d84,14,14),(0x16b87f2e5eeb1c0d6ebca4e,14,47),(0xb9710767fdae4835b060d96,14,51),(0x41122dc2011341d9ac073c2,14,59),(0x18eab4af19061343bae13b0,15,47),(0x11231675e888c1e1eb70d08,15,55),(0x1372372f5c5a5794cf55448,16,16),(0x638247ba35492c7c1b1c00,16,30),(0x19b7456b5d06f29d2c9eb8c,16,32),(0x1521fe32f82f35bcfc686608,16,35),(0x2785df850a8dcdf7b8c448c,16,36),(0x2ca30788601a76dd230fe6e,16,52),(0xb505a661fe4e6b04549fb22,16,55),(0xa90ff197c179ade7e343304,16,59),(0x2b0fd8ef7d84ad92ff8628c,17,17),(0x1c354323a6af16936b24e32,17,47),(0x637e8f156fc404441b36510,17,52),(0xf094591ddecdf0a84e07932,17,55),(0x7fc0da15beda308be3adb88,17,58),(0x292e893de8b9b983ef331ec,18,58),(0xf5f5762e29da843f505232,18,59),(0x5983adfeb0fe3d69331bb94,19,59),(0x3399de5be73f1fd329aee9e,20,52),(0x467aa3b3d3d6df90f3351de,20,53),(0x5bd021957c80d52b87ab6c2,21,45),(0x5d44063ad25be58db0db716,21,53),(0x1b4859dfc855998104023bc0,22,58),(0x4c6c87115ea92ed5045116,24,43),(0x4c2648ecf2fd383690a00e0,24,47),(0xf3207d159a017f4f90eb68,24,52),(0x15a06231f0d7b67f79a10e98,26,35),(0x44a907e27d0591aa7cbd39a,26,47),(0x189388dcf7f1bb8803c0f48,26,58),(0xbeb7449f03bff7732339e58,26,59),(0x3be1aa5c7341232cbfc2b2c,29,29),(0xc3788931ac8c67d1c4c0c0,29,43),(0x16b6cb80f1f7e5102958af8,29,45),(0x1142406301b692b0a27c0b70,29,52),(0x49ed43f40917cfe15a35ae8,29,53),(0x2affb7d3005d391068e763e,29,58),(0x9019eebdec7ebd25ce51658,30,35),(0x1aaa0f6f1a3154fcc1b24ebc,31,35),(0xcb842e1719c9dfa339fcc9e,32,44),(0x950bbb7888067e990bf9c3c,32,51),(0x173a72a08b02eb28fefb3830,33,59),(0x2f4eae0340a6f8fadf76f4a,34,43),(0xc37ec97c0b925208eee942,35,38),(0x14ea0ae6cdf3838ee0e21ea,35,41),(0x1e6c06f7ba35a3b8a1dab62,35,42),(0xe736104e3a59dec15a7a48,38,45),(0xe8b986f37f9374d65cae47,38,47),(0x2c0fafbe10ec49dc3cc923,38,51),(0x871884534bf92a0d019dea,38,55),(0x2484b87b2d9c93f19205e6,40,45),(0x643764cdd609ecfb2a4e19,40,51),(0x14f3c7a506115aa49284ee,40,53),(0xd8e355ddb90b7809a0cc20,41,45),(0x1279f993bdfe19caaadf4e4,41,51),(0xaa036571f4cfb9a1262fd3,41,55),(0x5b675f5740664ea57b53f,42,42),(0xa697258d99d2a16bb6a4ee,42,55),(0x1615b9868fa23a8e27fbd5,42,59),(0x405ed735255bc21fa204e,43,43),(0x32f632f5618a3238935294b,43,47),(0x105350b8753d3916f33126,43,59),(0x7f90b3ef8ba74be48408fc5,46,58),(0x28a9936507411fa082ccb96,47,50),(0x1da5c3fec6aab92a95c2c5d4,49,53),(0x1e37e21d276a842a383d801,51,51),(0x2cbb4b8a94f952400045d2e,52,53),(0x2f9072ec73031e6b3a03cd80,54,54),(0x29942b3647fbf49181ec6115,56,58)]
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
theorem conclusion : AffineWireTree.Solves t3812 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3812

namespace W113Vega13.C08.N3813
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3813
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3813.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,2653,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013602]⟩,⟨2,0x2bd18,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013602]⟩,⟨2,2424,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x32173,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,42708,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404013002]⟩,⟨2,73484,0x1101021010011,[.raw 2 0x177ddf5 8 0x139020b04013602]⟩,⟨2,49931,0x10210101100,[.raw 2 0x3df775f 10 0x13602012d020c020106]⟩,⟨2,0x285a2,0x101201010001,[.raw 2 0x377ddfd 23 0x12d020a3705330a3105270a24021504140210020d1e13]⟩,⟨2,5404,0x201101110000,[.raw 2 0x3f5d5ff 6 0x13b02013202]⟩,⟨2,0x226f2,0x1210010001111,[.raw 2 0x1df7f55 6 0x13202013b02]⟩,⟨2,0x18c69,0x1010010201111,[.raw 2 0x1df7f55 32 0x19637193401af334b32019631082b032a01962350162815141003c217013b02]⟩,⟨2,30940,0x1001010121100,[.raw 2 0x1f7775f 8 0x13802012e022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3813.length) := [(6531,0,0),(13285,0,1),(13562,0,2),(13554,0,3),(13107,0,4),(13564,0,5),(13164,0,6),(13381,0,7),(13411,0,8),(13311,0,9),(13301,0,10),(13258,0,11),(13370,0,12),(6155,1,1),(14001,1,2),(13633,1,3),(12864,1,4),(14290,1,5),(13049,1,6),(12926,1,7),(13467,1,8),(12798,1,9),(14036,1,10),(13513,1,11),(12175,1,12),(6490,2,2),(13202,2,3),(13558,2,4),(13235,2,5),(13401,2,6),(13111,2,7),(12945,2,8),(13203,2,9),(13369,2,10),(13711,2,11),(13336,2,12),(6628,3,3),(13358,3,4),(13481,3,5),(13331,3,6),(13075,3,7),(13011,3,8),(13075,3,9),(13573,3,10),(13731,3,11),(12994,3,12),(0x1de062,3,58),(6585,4,4),(13182,4,5),(13229,4,6),(13722,4,7),(13714,4,8),(13602,4,9),(13037,4,10),(12791,4,11),(13619,4,12),(7097,5,5),(13165,5,6),(12528,5,7),(12490,5,8),(12549,5,9),(14122,5,10),(14530,5,11),(12445,5,12),(6704,6,6),(13533,6,7),(13577,6,8),(13545,6,9),(13234,6,10),(13066,6,11),(13500,6,12),(6878,7,7),(13701,7,8),(13828,7,9),(12720,7,10),(12631,7,11),(13961,7,12),(6743,8,8),(13796,8,9),(12746,8,10),(12898,8,11),(14114,8,12),(6973,9,9),(12704,9,10),(12527,9,11),(14005,9,12),(7009,10,10),(14302,10,11),(12645,10,12),(7120,11,11),(12178,11,12),(0xeb381,11,52),(6937,12,12),(0x1366ea,12,14),(0x35a6a,12,43),(0x64f142,12,55),(0x19ec44,12,56),(11354,13,43),(3905,14,14),(0x347ca,14,51),(0x2e1d3,14,55),(43149,16,35),(8757,16,43),(0xb3c1d,16,51),(0x45faa,17,47),(0x197ae,17,55),(0x196f4,18,55),(7377,20,43),(42653,21,46),(58221,22,32),(0x36bb3,22,46),(0x5d82b,22,55),(0xbcc8e,22,58),(6319,24,43),(0x6023c,29,35),(7358,29,43),(0x4bb1e,29,45),(0x25d60,29,46),(0x52c2b,29,51),(0x301d1,29,53),(0x1d6b9,32,45),(0x902ac,32,51),(81878,32,52),(0x63b34,32,55),(0xd5d06,34,35),(98740,34,43),(87696,34,55),(0xd12b8,34,58),(0x70afc,35,44),(0x8090f,35,45),(0x183faf,35,50),(0x3c0ed,35,53),(0x297e3,35,55),(0x5d1a0,35,59),(89721,36,45),(0xa2b41,36,50),(0xd6717,36,51),(90133,36,53),(16958,42,55),(39045,43,45),(72605,43,47),(14556,43,50),(40852,43,51),(0x118423,45,46),(62586,45,47),(0x668ee,45,52),(0x48c32,45,55),(0xd0700,45,58),(0x705c4,45,59),(0x1d463,46,46),(0x1874cb,46,58),(39669,47,50),(0x6bebc,47,56),(0x1018ab,49,51),(0x112acf,49,55),(79930,50,55),(0x64023,50,58),(11362,51,54),(0x10aa3d,51,58),(0x5e2ef,51,59),(0x59669,52,53),(0x1187d9,52,56),(0xdf9af,52,59),(0x638e6,54,54),(0xbb861,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(82813,![2,2,0,-4,-2,2,1,1,2,-2,-2,-1,-2]),(29819,![1,2,-2,1,0,1,2,-4,1,4,2,-4,-1]),(2710,![1,40,-17,-4,6,-11,6,-1,-14,4,-6,13,19]),(23230,![0,2,1,1,-1,4,-1,-3,-2,-3,3,4,-4]),(38,![1,22,7,12,-14,40,-9,-27,-23,-29,32,39,-36])]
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
theorem conclusion : AffineWireTree.Solves t3813 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3813

namespace W113Vega13.C08.N3815
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3815
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3815.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xa05d8725cd3466b4e,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013602]⟩,⟨2,0xea7a38c3f3a736984,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013602]⟩,⟨2,0x1c4ec1f592f892d8a0,0x120100111100,[.raw 2 0x37df55f 11 0x193a012b01261907013b02]⟩,⟨2,0x51c54d2ae909ff91c,0x102100111100,[.raw 2 0x37df55f 10 0x13a0138012d06013b02]⟩,⟨2,0xc731bffaef0918f6c,0x1012011000011,[.raw 2 0x1df5ff5 10 0x13b02013a0138012d06]⟩,⟨2,0x6999becdc23a2859a,0x111012000011,[.raw 2 0x3577ff5 6 0x13002013402]⟩,⟨2,0xe4a971f17823c70a4,0x1101021010011,[.raw 2 0x177ddf5 8 0x139020b04013602]⟩,⟨2,0xd0fc70d590b33c9fe,0x1110010001112,[.raw 2 0x15f7f57 14 0x13202013b01370136022d02230a]⟩,⟨2,0x9dd246151be259cb0,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013802]⟩,⟨2,0x49bf68a2d31a57be,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13602012d0223020c020108]⟩,⟨2,0x6934da01cf226360,0x1001010121100,[.raw 2 0x1f7775f 8 0x13802012e022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3815.length) := [(0x7c0e9c702464db69f4,3,14),(0x3300939231e6c93bb6,3,50),(0x7997598a51f9f6db1a,3,56),(0x33e007c21e8651f54,11,43),(0x286642c030db7ff3c,13,43),(0x48a886ac03df4dae16,13,45),(0xdb069b093c6a35a78,14,14),(0x4b88b34d48c38e7c4,14,22),(0xb39273eaff7452b0c,14,35),(0x20381ed61637748412,14,45),(0x225c8763fa8396a1d0,14,50),(0xe9ca42eb13bfeabf4,14,53),(0x2c21fe740408c58ce0,14,55),(0x724eb1c7174327a26,14,58),(0x4e768d5c153721ee,15,43),(0x17ac7ef2db2f65e0c,16,43),(0x124dd2c9b4808d290e,16,55),(0x1c6fbf5e2d75f2c690,17,55),(0xd671fcf43d03647e,18,43),(0x105faf58b01db052bc,18,53),(0x1267494226cbdc2c64,18,55),(0x19a7b32cec6c822784,20,45),(0x161edf5b92031ff450,21,35),(0x1cb8f5c825cde710b8,21,45),(0x48cb3991040637538,22,22),(0x126fa05b54e085813c,22,51),(0x330ea509f0ce81e354,22,55),(0x239c4586cf4ff602e8,24,45),(0x5eb93ea9553c6f7958,24,55),(0x4839b45006c654a3f0,26,45),(0x20f42d12ce3222e4e4,27,35),(0xbf647f9ccd365954e,27,45),(0x1368eb27e1c19cdd8a,27,51),(0x33e1c43cd870833d58,29,55),(0x522d841a2efe6cfd68,30,35),(0x27ac8648814d325a66,30,45),(0x319550847991ad0be6,30,58),(0xd0e48288905fc4788,31,35),(0x1149989981faafe02,32,47),(0x40edc2e9614112e5a8,32,58),(0x2d276719a36f9f4a10,33,35),(0x64a87b030fdfc494f4,33,45),(0x1604f6aab503d429a6,33,51),(0x1dc7c4475da8ef0e92,34,55),(0xc5f1b85104c2e4934,35,43),(0x6bc9e4a1c9ef322826,35,52),(0xd896e119708fec90f4,35,53),(0x247b9c00b3ab5ef29a,35,57),(0x6406ef317afe6a865,38,45),(0x8d133ec7f12043919,38,51),(0x1b5b4dbbff14bbba7,38,55),(0x253be36a52ae6dedef,39,51),(0x291218f44e7c1f76,40,43),(0x2f7e8dd9ad3a2876d,42,53),(0x16fc11f949c03740,43,43),(0x2f13dd5a4bec80354,43,44),(0x607d62512f1a53aa1,43,47),(0xb0f16d6ec10ee887,43,50),(0x15be8454006c64e6a,43,58),(0x7609fae046489d78dc,44,47),(0x72bb04d75e20d31273,45,53),(0x3f51fcce383fad759,46,46),(0x43034ca125ab659988,46,47),(0xb62d471ca16dc1cfe,46,51),(0x20bbc166518c991f3d,47,53),(0x48a61fea7dff85112,47,56),(0x53fa5589ed9f8da3fa,47,57),(0x107b52794a81e819b7,48,51),(0x1c11ab59a27b8e3ff,50,50),(0x7e13eedda27671f788,50,51),(0xbfeab619649c43f839,50,55),(0x4d472991176851783f,51,53),(0x2429bb2440212dd47e,51,58),(0x2888c4dc2920c556ed,52,53),(0x49ee44cdb9bfdb3c1,52,58),(0x9fea5dd0678140dbab,53,59),(0xaba193a73a301ed965,54,54),(0x70fd3d54cdd543f3d9,55,58),(0x72fdd7b727bbca82cf,56,56),(0x98d60365e9fc709784,57,58),(0xdb95f146b180851124,59,59)]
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
theorem conclusion : AffineWireTree.Solves t3815 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3815

namespace W113Vega13.C08.N3816
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3816
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3816.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,46015,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013602]⟩,⟨2,59790,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013602]⟩,⟨2,0x24e12,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,22730,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013602]⟩,⟨2,0x2973c,0x101201010001,[.raw 2 0x377ddfd 23 0x12d020a3705330a3105270a24021504140210020d1e13]⟩,⟨2,11967,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013802]⟩,⟨2,76165,0x1211011000011,[.raw 2 0x1d75ff5 8 0x130020c04013b02]⟩,⟨2,0x243cd,0x100100121100,[.raw 2 0x37df75f 10 0x13b0201390131012e06]⟩,⟨2,79227,0x200100111100,[.raw 2 0x3fdf55f 8 0x13b020130020c04]⟩,⟨2,0x1f591,0x1200100111100,[.raw 2 0x1fdf55f 8 0x13b020c04013002]⟩,⟨2,872,0x101101010002,[.raw 2 0x375ddff 32 0x12d02019637193401af334b32019631082b032a01962350162815141003c217]⟩,⟨2,0x19c55,0x1010010101112,[.raw 2 0x1df7757 32 0x19637193401af334b32019631082b032a01962350162815141003c217012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3816.length) := [(7182,0,0),(13500,0,1),(13297,0,2),(13492,0,3),(15094,0,4),(14004,0,5),(13838,0,6),(14810,0,7),(13811,0,8),(14071,0,9),(14711,0,10),(13559,0,11),(13842,0,12),(7398,1,1),(14469,1,2),(14842,1,3),(13794,1,4),(14268,1,5),(14462,1,6),(13726,1,7),(14717,1,8),(14251,1,9),(14227,1,10),(14505,1,11),(14502,1,12),(6859,2,2),(14615,2,3),(14579,2,4),(13974,2,5),(14105,2,6),(13827,2,7),(14693,2,8),(14172,2,9),(14938,2,10),(14230,2,11),(14159,2,12),(7177,3,3),(13655,3,4),(14483,3,5),(14255,3,6),(13680,3,7),(15243,3,8),(13621,3,9),(14355,3,10),(14530,3,11),(13508,3,12),(0x53b730,3,35),(26740,3,43),(0x292f0d,3,45),(0xe3bfd,3,57),(7000,4,4),(14454,4,5),(13989,4,6),(14490,4,7),(13876,4,8),(13985,4,9),(13693,4,10),(14152,4,11),(13700,4,12),(7012,5,5),(14009,5,6),(13951,5,7),(14216,5,8),(14298,5,9),(14561,5,10),(14252,5,11),(14187,5,12),(7455,6,6),(14424,6,7),(14214,6,8),(14595,6,9),(13999,6,10),(14159,6,11),(15114,6,12),(7428,7,7),(13342,7,8),(14585,7,9),(13911,7,10),(13845,7,11),(14804,7,12),(7288,8,8),(14375,8,9),(14130,8,10),(14799,8,11),(14440,8,12),(7028,9,9),(14036,9,10),(13986,9,11),(14207,9,12),(620,9,43),(0xbf9f4,9,52),(6805,10,10),(14522,10,11),(13889,10,12),(0x1100b3,10,45),(7150,11,11),(13993,11,12),(18304,11,43),(7332,12,12),(0x28a9e,12,43),(0x3e32b,12,53),(0x331ec7,12,55),(0x146bd6,12,57),(0x2e0a6,12,59),(42063,14,14),(0x296f9,14,22),(4718,14,35),(0xa3bab,14,45),(0x2cd2a,14,51),(0x5cbb7,14,55),(0x99bab,15,51),(20440,16,51),(0x2db13,18,52),(0xac147,18,57),(0x312e9,20,51),(0x24ff3,22,52),(45816,22,53),(20026,22,57),(0x18ab3,24,35),(0x22a56,24,47),(0x34218,25,46),(0x1ee9c,25,54),(50927,25,56),(0x30d12,27,51),(0xc648f,29,45),(0x43737,29,51),(0x4df9a,29,57),(35720,31,51),(0x1bcff,32,51),(0x530f6,33,35),(0x34ec4,33,45),(0x3840e,33,51),(40501,34,43),(10122,34,52),(35336,35,43),(0x207e93,35,52),(0xace15,36,54),(0x141676,36,59),(11104,37,43),(0x70fca,37,52),(1576,38,45),(948,40,57),(6950,42,53),(34598,42,59),(54499,43,44),(32579,43,45),(10661,43,56),(11535,43,59),(0x661d8,45,46),(0xc9b2b,45,52),(0x1ba80,45,54),(0xd1d57,45,56),(0x2d464,46,55),(13703,46,57),(0x21e3b,47,54),(59226,49,51),(0x87da3,49,52),(0x7cebc,50,51),(0x8cd4e,50,52),(0xa5c22,52,54),(0x140585,52,58),(0xf2292,52,59),(35368,54,54),(0x80cc8,57,57),(0x56c91,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(570,![34,1,40,-6,-33,17,4,-1,-7,-5,-40,13,-7]),(0x218d8,![0,1,0,2,0,1,2,0,0,4,0,-4,-3]),(515,![18,-6,2,40,12,-12,-11,-20,-30,29,-4,13,30]),(1316,![16,-16,3,9,15,8,-40,-16,-3,-15,13,3,-40]),(594,![37,-32,-20,-40,20,-7,-2,38,-38,6,-8,-24,6])]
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
theorem conclusion : AffineWireTree.Solves t3816 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3816

namespace W113Vega13.C08.N3818
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3818
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3818.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x22099e5c9dbe928c28a64b6c,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x40be28c89c1d800e9084d28,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x18227dcd4f68f343b92f7668,0x111001020011,[.raw 2 0x357dff5 27 0x12e02323a1937193419331931192f012b012632240a1928187d17]⟩,⟨2,0x37f1c87668c9646453001db8,0x1200100111100,[.raw 2 0x1fdf55f 19 0x13a013901380137012f012d020c020f013002]⟩,⟨2,0x1327939c5d0f192122074468,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13602012d0223020c020108]⟩,⟨2,0x1764133e8a620930b7bfd254,0x20110101100,[.raw 2 0x3fd775f 8 0x13602012e020c04]⟩,⟨2,0x180a1c38ddec48029258b4d4,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013802]⟩,⟨2,0x37a8e519c80f07b671e4ad28,0x210010000111,[.raw 2 0x3df7fd5 8 0x13a02012c020c04]⟩,⟨2,0x5ff94f1441f3e3b8348fdf0,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13a020c04012c02]⟩,⟨2,0x1cb0dbef20017a840e3eb52c,0x110010000211,[.raw 2 0x35f7ff5 8 0x13a020134020904]⟩,⟨2,0x899c2b067732b9328bedb70,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013602]⟩,⟨2,0xb06d12d6f4ba4a836432ef4,0x101101010002,[.raw 2 0x375ddff 25 0x12d020f3a0f37053414330f310f2f012b1016081504103c15]⟩,⟨2,0x13a815eb4c311b43526a92a4,0x101201010001,[.raw 2 0x377ddfd 23 0x12d020a3705330a3105270a24021504140210020d1e13]⟩,⟨2,0x11f4b23fa9444b3a7649401c,0x201101111000,[.raw 2 0x3f5d57f 8 0x12c02013a020c04]⟩,⟨2,0x29ce66fe0cc1f3c3fad54d40,0x1000120111100,[.raw 2 0x1fdf55f 27 0x323a1937193419331931192f012b012632240a1928187d17013002]⟩,⟨2,0x133cb703a127ed6a213baa0,0x1200101111000,[.raw 2 0x1fdd57f 8 0x12f02013a020904]⟩,⟨2,0x18354b1b580f95e2964c65c4,0x1010010101112,[.raw 2 0x1df7757 25 0xf3a0f37053414330f310f2f012b1016081504103c15012d02]⟩,⟨2,0x4c90ccbc723fc0cf141347c,0x1001010121100,[.raw 2 0x1f7775f 8 0x13802012e022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3818.length) := [(0x4dc133d8b7f4216da950f460,12,13),(0x9cd2e1dac6670cc5f91b154,12,43),(0x239d4b0a507b850e57e8400,13,43),(0x603a15719bd0eab08c42dc30,13,51),(0x2845081bd7f0bcbb84314218,13,52),(0x1092e62747a0101c5e56ddd0,14,14),(0xa528d764ac8b832dd885c98,14,55),(0x282e12dcab9b9bab7c994198,15,51),(0x2293804b223d8115baeb0dc,16,43),(0x73e6f60223d6609bbe10914c,16,52),(0x75a23a547182608695be9d64,16,55),(0x6cd26e4ea6d002264f81cdac,16,57),(0x26989e03beace9405d285a70,17,52),(0x2a27de4319ec1dccb8a0ff0c,17,55),(0xe9627cc2d38e898264752f70,18,35),(0x30be8d804e23a62fd0ec3244,18,55),(0x8f181a4ee8d3c4aa5aea72c,18,56),(0x371315e9e515a81d5b156818,19,35),(0x9a6d53290bf69d9cd33f7b38,19,52),(0x56b64dbd724b9b6aed27fc8,20,43),(0x7d2185c55664726245b49e48,20,46),(0x1580443083e88acba7984120,20,51),(0x8f5b2aa1b440e01ca8726914,20,52),(0x152b07d2497d82ca23700c0a,21,51),(0x2f7302de578842344abb25f0,21,53),(0x4cb21c1be9287213f570008,22,46),(0x5782d087620b91b9d36a1936,22,51),(0x8cccbd3add721249e6e5f2c,22,55),(0x4e386b8cfec33c2758a43f9c,22,56),(0x2fdd3f8ac6cf1ad5563c2860,23,35),(0x2dc8aa55dd06c1e2eaacb480,23,53),(0x3c95de50639ae46d4504e200,24,25),(0x32a2916f792c359a2326264,24,43),(0x3910dc246f01a05de17264fc,24,57),(0xbd0324bfe68fa49542bd064,25,25),(0x24d56d6d9902b14d5d6170c,25,26),(0x70af941fdec469f811ae73f2,25,58),(0x1beba95c14495136d26fc4fc,26,51),(0x190b3b9282c2ede72aa38e8c,27,54),(0x16eea0c9dfbe505bce6808e8,28,45),(0x272fd2133b070518280cc380,29,29),(0x15cdb234513e902502dab18,29,43),(0x5b471cc7b06c598fe6cf0ef4,29,45),(0x25250e6e0cdc0fc517b0633c,29,46),(0x45cf9773a4be300b0157fd68,29,53),(0x7e945eeff9e7db290dca1250,31,35),(0xbb7364f128535b86b069d14,31,51),(0xc2db6f4fa71e017fdc6ab4f6,33,51),(0x583255f348e7a1552fdf54d8,35,55),(0x3f74d1156b48a22165f3805,38,51),(0x162d86d243dddc42b166c6bc,38,52),(0x533913f7c27661589644aa,40,43),(0x9693c7a0a677206d044ba2c,41,51),(0x756aad3fa91b7e357abcf06,41,57),(0x9c758cb9cf3faa0b8d4b343,42,51),(0x8154e0c921c425ec65126fa,42,55),(0xb702956448451370dc9240,43,43),(0x20d3eb0634f2f63140752bc6,43,47),(0x19ed73819de0effd82584d6,43,51),(0x34e49c2f30674b8cf29a78,43,57),(0x1fd7b9ac28ff44d69c7a13b2,44,45),(0x262d9fc7114ef04f466b06f2,44,53),(0x3390a5f6e828099c7bda377e,45,54),(0x1dc0bed7f8f3c997f8decca2,46,52),(0x8ffd5eb90569c0a03b756e34,47,50),(0x627daf509b10f5180330e390,47,55),(0x99d8786909e68e0a197712da,47,57),(0xadaae6c65759adc90106f19c,49,58),(0x1fc7ea3ae385fccd5ac87f2c,50,50),(0x1041132479ed77d52a5fd482,52,53),(0x4fe2dfd61291a0480e53d62,53,53),(0x16ea9a30a57851f93860cb1d8,54,54),(0x70efb361e6270856e6d147aa,55,57),(0xc1cd20fa8be4dbfa17beb550,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3818 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3818

namespace W113Vega13.C08.N3820
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3820
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3820.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x57c928d132f9a9950d2a4c,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x253d7b2f6876945e9a3dd0,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13602012d0223020c020108]⟩,⟨2,0x16de447d6c940d5ad2b080,0x20110101100,[.raw 2 0x3fd775f 8 0x13602012e020c04]⟩,⟨2,0x21fb5cccadc820d1dfa828,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13a02013b02]⟩,⟨2,0x9df1c91f6d98312842a93c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404013002]⟩,⟨2,0x261d2539eaaf319f266954,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0x26730b56d86268071df5c4,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013802]⟩,⟨2,0x8ab6811428651cc26d680,0x101201010001,[.raw 2 0x377ddfd 23 0x12d020a3705330a3105270a24021504140210020d1e13]⟩,⟨2,0x506546cf4813c57632f6c8,0x110012000111,[.raw 2 0x35f7fd5 6 0x13b02013a02]⟩,⟨2,0xf3d1761d7065895c8d044,0x1010010101112,[.raw 2 0x1df7757 27 0xf390f37053414330f320f31012b06190a16081504103c17012d02]⟩,⟨2,0x98fab15a2285795ff3e60,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013602]⟩,⟨2,0x14bfb067a518214c90790c,0x101101010002,[.raw 2 0x375ddff 27 0x12d020f390f37053414330f320f31012b06190a16081504103c17]⟩,⟨2,0x4841519b2db2a4eec4c90,0x1001010121100,[.raw 2 0x1f7775f 8 0x13802012e022404]⟩,⟨2,0x2c83b1d3718095341e7008,0x110010200111,[.raw 2 0x35f7fd5 8 0x13b022204013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3820.length) := [(0x1e3c4e6bc9827a58b4f1e4,12,38),(0x145170df44be625fe970f8,12,56),(0x1bfdf9ae54ef5ad87d08,13,14),(0x42a22477603044382ac96,13,43),(0xdee5eec645af26a03f0f8,14,14),(0x9244e9ab16465842fb41a0,14,35),(0x37758ad6e6cc51bc4512d8,15,52),(0x726201eb21e0b98f787fc8,15,55),(0x183f7b75a873c75ee220a4,15,57),(0x36bd643195f75e15ade1e,16,43),(0xf4b201b994de5b7f433d88,16,52),(0x815fea25a41bf4904442c0,16,55),(0x33c71a92116c5735c7234,17,55),(0x3940cf7f48ec0310a0b3f4,17,57),(0x2c172de83165953497bdc8,17,58),(0x114a343b83c68093f4300e8,18,35),(0xb81eaeb49d6578b589568c,18,55),(0xab524caeede6c93cc3acc,21,45),(0x4634d5d60a089e532b3880,21,51),(0x2b2940592655913f5652a4,22,51),(0x133472617ead76b58c2cd8,22,56),(0x307cb6ab1b182b64dd672,23,43),(0x36bf95228f7400ba1aa420,24,25),(0x3a214120caa5940c5ac5d0,24,35),(0xfc97538d4d5dbe651f4f2,24,43),(0xa7172a7b362053a0c99c2c,24,52),(0x834e9704a19dd85f229f4,24,55),(0x9b738f9872d35749497ba4,24,57),(0x312cc6f85c44eac2f0e180,25,25),(0x4b5a5b31c3ce8c6d0c08,25,26),(0x16a3d2fa812805dec6d92c,25,56),(0x4165f0543a0df7bb33f4,26,43),(0x5fdbdb07d4015c2357547c,26,51),(0xffb7a41fd87dc1af86c84,26,55),(0x12d4381f5806c4f2a4f4e4,27,51),(0x10eb7059483f959424dc14,27,59),(0x5f0c1179415411edc7a404,28,55),(0x8649c4a5cbcf26081ab68,29,29),(0xccb4186fb2689a729c0b4,29,43),(0x424ec5390b3243388a500,29,45),(0x3459a0b214cae91170cbe0,29,51),(0x59e13b4bf96d23679dc160,30,55),(0x78a2fd100a28f8e3309688,31,57),(0x3b7b0f63b91437b5c39b94,31,59),(0x405142b1e679af4cd78fc0,32,36),(0x701026e373a5459d76c614,32,45),(0x894636a033a0713b3f96a8,33,51),(0x58d10fc9ea012d2cd45d80,33,55),(0x421c8fef784efe0fc45574,33,57),(0xba8fee421e07c772c206c,35,40),(0x12c08b13b0a3bd2425a538,35,42),(0x4593a3fd02c492a0d4367d8,35,50),(0x7538b1f86c51b60d1be2a,38,51),(0x69391fdb6988b1a5a7da,38,57),(0x12d5c41cd4bb6b5478949,40,43),(0xf0301905f7bcbcec25772,40,51),(0x332144d2715c8462a160,41,43),(0xd660a457f1d39dc02d31e,41,51),(0x21e5804ff8246625394fb6,41,57),(0x2ac52588dd9f762001764,42,51),(0x12c2721001263fb02b6498,42,53),(0xed9b1dd679cffbc876f80,42,59),(0x9edef96dfa62593fff8,43,43),(0x399421ecd2937564ff7f5,43,44),(0x17d98935105b45870f6d37,43,47),(0xd6142f22e231e71d7f6c,43,51),(0x143960f25ae26bbdb9a4b3,43,55),(0x773faddf18074cded7cc4a,44,58),(0x147b47c7b4e617b54c4ae4,45,46),(0x52ae997330fe884eae5f2e,45,53),(0x9d70617260772702ebb670,46,58),(0x221aa23e56df619d37a90e,47,47),(0x711c75e0b26349aa3ff7da,47,57),(0xf8fe1357919f5d4a7f9c9e,50,50),(0x6ee02c0c35bd56aafe9dce,53,53),(0x241ae981c030f3345c57a48,54,54),(0xc812e510cd38142fff5fe,54,59),(0x2b1dc6aae48826f263ad1bc,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3820 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3820

namespace W113Vega13.C08.N3821
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3821
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3821.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x48b36656203a7161fd92e8,0x1002100111100,[.raw 2 0x1fdf55f 23 0x283b143914351434012b081802140211100e4113013002]⟩,⟨2,0xdc0abc12bc48185350b38,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0x136931d2f5223a86dd6707a,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404013002]⟩,⟨2,0x5572ca73b2003f3e439f32,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013602]⟩,⟨2,0x9c56445ec4017a7eb18b1e,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x2e82360231a67bc943690c,0x1001010121100,[.raw 2 0x1f7775f 8 0x13802012e022404]⟩,⟨2,0x131c9485c8b094d11e9f32,0x1101001210001,[.raw 2 0x177ddfd 31 0x3f43b03f42f03f42d152b0b2a0c8e230a120a1102ac0e0a0d089a15012702]⟩,⟨2,0xfbc2027e4bfb96120e28e0,0x1002100111000,[.raw 2 0x1fdf57f 8 0x13b020130020204]⟩,⟨2,0x31764454eb40ce6965aac8,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013802]⟩,⟨2,0x581529a83cf853d630352e,0x110011002111,[.raw 2 0x35f5fd5 8 0x133020204013b02]⟩,⟨2,0x4d1a01b7175d7f30c963fc,0x110211000111,[.raw 2 0x35f5fd5 32 0x19371934172b032a07e8241e1f01dc1e01e61b0a0f01c80e140d08fe17013b02]⟩,⟨2,0x793902f0cb2bd13081724,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204013b02]⟩,⟨2,0x78e7a47682a0ec23a2a4a,0x10110201100,[.raw 2 0x3dd7f5f 33 0x13602413b55372d33142f2d2e3c2d012b02842312192e130211340e5a0b01f51b]⟩,⟨2,0x56b5c2b1045bb34a9e79f0,0x20110101100,[.raw 2 0x3fd775f 8 0x13602012e020c04]⟩,⟨2,0x3205146e9dab293612c160,0x1001011210001,[.raw 2 0x1f75dfd 33 0x643b193a193801c8361933642f642d062b012664235a19640e01fa190139020104]⟩,⟨2,0x5bd71ac491b7a5b43af5a6,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13b02492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115]⟩,⟨2,0x5f61eb98d1bf6ff748308,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013902]⟩,⟨2,0x11e3c54cc4045f5b48aad2,0x112011000011,[.raw 2 0x35f5ff5 23 0x13002283b143914351434012b081802140211100e4113]⟩,⟨2,0xa2df71a335638a59706b42,0x110100201100,[.raw 2 0x35dff5f 23 0x1390201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x1ecfde4be5328a5eab4bd6,0x1000101211100,[.raw 2 0x1fddd5f 8 0x134020130022204]⟩,⟨2,0x46def5cf9aec3fd946d094,0x110011001012,[.raw 2 0x35f5f77 27 0x1330201c83b643964356434122b0d2a28180a140a11500e02c515]⟩,⟨2,0x1408bcb068450115f96d64,0x1000100211110,[.raw 2 0x1fdfd57 30 0x13702193b32394b36193332304b2d012b0128192501962314191e0e7d19]⟩,⟨2,0x3e2986642670cb45013fa2,0x110011001112,[.raw 2 0x35f5f57 13 0x133020204193b012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3821.length) := [(0xe8ad79239b321845c7320c,13,14),(0x1dc8cb9b6f6a29f7ce40bc,13,43),(0x1809c7e94e39b8c4495020,13,51),(0x789eed07c16d5c508cc6ba,13,57),(0x1b8dead90468d7b287ad6ec,14,14),(0x20cc2ca3bb85241421f9e0,14,32),(0x69b5b00a6faf15b1cc7c54c,14,35),(0x16e43c0038045b4fe7dad8,14,38),(0x25432301c41ede90d3c,14,40),(0x2b56feb567b3c9ada7c392c,15,57),(0xca15489d21578357b8f6c8,16,55),(0x9addec5e22aecbc0f30e0,16,57),(0x4e79029d144ec115fff5a0,17,17),(0x115b84aa0d8a41900e5470,17,43),(0x79a0dc9b1b44a6627468a0,17,47),(0x6dc24c1a7d9afa18dc3e0,18,43),(0xc360634edabdc3cd35949a,18,46),(0x875f812c4b1b97ee28b3ca,18,55),(0x9ecc9f93f69ee5671c79c,20,43),(0x1791bc71d57d33d5a58268,21,25),(0x3aec571c95b901961dc604,21,45),(0x71eefab9ede7fc4de595d6,21,51),(0x7d8bc205440b55a29a9940,22,47),(0x1514f63412d55f6f2d1ff08,22,51),(0xe26345a3be02c1c546e2,22,55),(0x58b29b6f13ddc0af0ed518,23,25),(0x597e2fabe8a6c4eaf163e,23,43),(0x476cb37a756d14be9b33f8,24,25),(0x262ac48610d977b31caa60,24,43),(0x26b414931c795de963a7892,24,54),(0xfbb77e482c2f8a322415c,25,25),(0xdb7b42a9d471edf46dd3fc,25,27),(0x563950d52dceacb97ff6f8,26,35),(0x31fb4aba4c93cf819648392,26,55),(0x43f12d477cb47f10072be,27,43),(0x5e1d3b5c66ddc4ada924e,27,54),(0x17adddbd1767515e98375d8,27,57),(0xa942773cd8f5e36d7ec970,29,29),(0x4d84c3924b11c7d127c5e,29,43),(0x8410613fbdbacaf1e8a0b6,30,52),(0x50042815c1dfd0fc71a86c,31,32),(0xa4aa92a5b6f1b158a6d6c,31,43),(0x22a8300d5a7d30d64bb53ec,31,54),(0x130d5ca8fcc5bf289b9095a,31,57),(0x602470d8993f2d41a24670,32,33),(0x1cbc5349fa6eeef0e2f1c24,33,47),(0x191938d7d3c06e026c8b5c,33,52),(0x1202e7d6a114bc79c284518,33,55),(0xbf1366aadfcef9dcae19b0,33,57),(0x605cc8e496a7edfc75b42e,35,40),(0x1a8f1827e01f89a1b6a45e,35,41),(0x5ae444dbd9eab02ae4c024,35,42),(0x2b75a82c7ecc546ba08b94,38,51),(0x69125fc906bdac9737dff,38,52),(0x1405732644deac60458ae3,38,57),(0xe0873e69535b5e7d0be074,38,59),(0x4441172f895649e318d74,40,43),(0x424d1e0411d48f293a35d6,40,51),(0x4b0e62f4a2f11708e51e51,40,55),(0x82b3fa5dd9516514d81d,41,43),(0xd2991026c1f67a4f8f2a3,41,51),(0x308eda05c23765f4f9ba4e,41,52),(0x172949e0ff3538457c942c,41,57),(0x23868ba654d9117fae7b0e,42,45),(0x3d534787100d2cc8427892,42,53),(0x565885edf0610be0e4fa60,42,54),(0x2b8be67f4a8365a41c0ee,43,44),(0x2330a1aca15cf38691b8343,50,50)]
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
theorem conclusion : AffineWireTree.Solves t3821 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3821

namespace W113Vega13.C08.N3822
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3822
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3822.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3b43c,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0x3c4ba,0x111012000011,[.raw 2 0x3577ff5 6 0x13002013402]⟩,⟨2,0x243b4,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x1d401,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013602]⟩,⟨2,17818,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,51724,0x110101000012,[.raw 2 0x35ddff7 32 0x1380201c8367d33122b032601fa236e1a01961832165012321101820e058a17]⟩,⟨2,0x1b765,0x110201000011,[.raw 2 0x35fdff5 24 0x13802012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,43708,0x1101001210011,[.raw 2 0x177ddf5 14 0x1370130012d0223020c0a013602]⟩,⟨2,16334,0x101201010001,[.raw 2 0x377ddfd 27 0x12d0205381437053319310a27021f0219021506140410040d3717]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3822.length) := [(3798,0,0),(7279,0,1),(6632,0,2),(6949,0,3),(6106,0,4),(6313,0,5),(6626,0,6),(5943,0,7),(6475,0,8),(7231,0,9),(5627,0,10),(5482,0,11),(5773,0,12),(3459,1,1),(6301,1,2),(6872,1,3),(6485,1,4),(6396,1,5),(6547,1,6),(6152,1,7),(6598,1,8),(7128,1,9),(5772,1,10),(5659,1,11),(6156,1,12),(3629,2,2),(7157,2,3),(6112,2,4),(7312,2,5),(5944,2,6),(5565,2,7),(7418,2,8),(6293,2,9),(6159,2,10),(5478,2,11),(4823,2,12),(2975,3,3),(5759,3,4),(7456,3,5),(6286,3,6),(5536,3,7),(6553,3,8),(7150,3,9),(6094,3,10),(5798,3,11),(6168,3,12),(0x1639ef,3,14),(0x11b971,3,47),(0xa7afa,3,52),(0x407169,3,55),(3297,4,4),(6489,4,5),(6131,4,6),(6777,4,7),(6232,4,8),(5805,4,9),(6707,4,10),(7021,4,11),(6769,4,12),(3295,5,5),(6239,5,6),(5574,5,7),(7107,5,8),(6128,5,9),(6531,5,10),(6227,5,11),(5903,5,12),(3587,6,6),(7221,6,7),(6221,6,8),(7487,6,9),(6217,6,10),(6072,6,11),(6325,6,12),(3877,7,7),(5362,7,8),(6684,7,9),(7068,7,10),(7609,7,11),(8114,7,12),(3384,8,8),(6546,8,9),(6487,8,10),(6081,8,11),(6127,8,12),(4097,9,9),(5710,9,10),(5237,9,11),(5656,9,12),(0x152a01,9,51),(3478,10,10),(7141,10,11),(6670,10,12),(0x4d87e,10,35),(3872,11,11),(7555,11,12),(1211,11,43),(0x196b26,11,56),(3842,12,12),(75245,12,35),(0x240d44,12,55),(25349,14,22),(4636,14,25),(9171,14,43),(43091,14,51),(59947,14,53),(0x5eac1,14,56),(0x5c0b0,15,35),(0x36496,15,56),(0x1d95e,16,56),(8136,17,35),(0xc121f,17,52),(14372,18,43),(0x187e8,22,25),(0x2e2a3,22,45),(0x941d7,22,52),(0x30b65,22,55),(0x77e2b,25,45),(0x9832d,25,46),(4029,28,43),(1855,29,43),(0x3a884,30,56),(0x5de44,31,56),(54601,32,35),(0x64431,32,47),(20099,32,52),(0x34fe8,32,56),(0x1fe7e1,34,51),(0x1ec03e,34,52),(8523,35,40),(17661,35,42),(0x67f6f,35,49),(0x1c2029,35,50),(0x3e2be,35,52),(0x3eb76a,35,55),(0x95465,36,56),(5931,37,43),(2738,38,43),(9415,38,51),(19983,38,52),(1320,40,43),(25446,43,46),(19974,43,47),(58366,43,50),(3742,43,51),(30538,43,56),(0x157107,45,46),(0x61364,45,51),(0x9c273,45,52),(0x13abc1,45,53),(0x92565,45,55),(0x6c0d7,46,47),(0x8dbf0,46,51),(0x10a14c,48,51),(69040,49,51),(0x441a6,49,55),(0x82d1d,50,52),(0x42831,50,55),(0xe2e56,51,54),(0x1c308,52,54),(0x8573e,52,56),(0x3fbb5,53,54),(0x7d7f7,54,54),(0xcb475,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(11,![40,25,27,31,-32,3,7,-27,7,35,-31,-30,-18]),(708,![10,-15,40,-7,-11,9,-24,-18,2,-22,-5,30,7]),(4852,![1,1,-3,0,-3,2,-4,4,2,-2,-3,-1,0]),(889,![2,29,-12,9,8,-4,-7,-16,-2,-4,-6,6,40]),(79374,![0,1,0,-4,-1,2,0,0,-1,2,0,-1,1]),(864,![5,6,-1,-40,-8,21,1,-5,-14,17,1,-6,8]),(1095,![10,19,-4,2,-6,2,23,-5,2,40,-9,-35,-20]),(823,![7,18,27,7,12,-17,14,-39,-17,12,10,10,40]),(995,![2,2,-36,-15,3,-24,21,40,-24,16,0,12,28])]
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
theorem conclusion : AffineWireTree.Solves t3822 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3822

namespace W113Vega13.C08.N3827
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3827
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3827.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,86094,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013602]⟩,⟨2,0x26324,0x110001020011,[.raw 2 0x35fdff5 26 0x13b02012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0x19778,0x120001010011,[.raw 2 0x37fddf5 21 0x13b0219373231192d012b01260a161e140a116411]⟩,⟨2,0x2d5e5,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13602012d0223020c020108]⟩,⟨2,51982,0x101201010001,[.raw 2 0x377ddfd 23 0x12d02053b05340532053105270a240219061402101913]⟩,⟨2,1964,0x111012000011,[.raw 2 0x3577ff5 6 0x13002013402]⟩,⟨2,37448,0x101101010002,[.raw 2 0x375ddff 21 0x12d02053b053605340a3214240a23021908161911]⟩,⟨2,0x39be4,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,70689,0x100101011002,[.raw 2 0x37ddd7f 27 0x13902192e0c2b022a04a6220a1a0a16781578140a0f6e0e04f115]⟩,⟨2,32170,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013602]⟩,⟨2,36541,0x112011000001,[.raw 2 0x35f5ffd 8 0x137020135020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3827.length) := [(2738,0,0),(4683,0,1),(5138,0,2),(4593,0,3),(4840,0,4),(5448,0,5),(5615,0,6),(5890,0,7),(5213,0,8),(5072,0,9),(5134,0,10),(5066,0,11),(4890,0,12),(2824,1,1),(4431,1,2),(4840,1,3),(5511,1,4),(5349,1,5),(5724,1,6),(5235,1,7),(5330,1,8),(4995,1,9),(5501,1,10),(4985,1,11),(5071,1,12),(2925,2,2),(5124,2,3),(4476,2,4),(5581,2,5),(5184,2,6),(5942,2,7),(5703,2,8),(4193,2,9),(5517,2,10),(5440,2,11),(4747,2,12),(0xa5a5f,2,55),(2570,3,3),(5045,3,4),(5325,3,5),(4847,3,6),(5955,3,7),(5736,3,8),(3712,3,9),(5823,3,10),(5632,3,11),(5306,3,12),(6267,3,43),(0x50bef,3,57),(2806,4,4),(4977,4,5),(5077,4,6),(5484,4,7),(5122,4,8),(5000,4,9),(5484,4,10),(5230,4,11),(5692,4,12),(2683,5,5),(5653,5,6),(4851,5,7),(5167,5,8),(5943,5,9),(5057,5,10),(4993,5,11),(4793,5,12),(2860,6,6),(4989,6,7),(4999,6,8),(5951,6,9),(4436,6,10),(5496,6,11),(5337,6,12),(2167,7,7),(4892,7,8),(6564,7,9),(4896,7,10),(4848,7,11),(5192,7,12),(2662,8,8),(5311,8,9),(5380,8,10),(5181,8,11),(5109,8,12),(2174,9,9),(4767,9,10),(5923,9,11),(5516,9,12),(29204,9,43),(2679,10,10),(5637,10,11),(5717,10,12),(2166,11,11),(4565,11,12),(2562,12,12),(0x1eadc4,12,14),(0x299c6,12,43),(0x11792e,12,52),(0x242ba1,12,53),(0x30841,12,57),(0x907f0,12,58),(0x2d978,13,57),(19788,14,17),(0x25935,14,25),(0x3a109,14,45),(45909,14,47),(91641,14,53),(17161,15,35),(0x4a827,15,57),(0xa6e36,16,35),(0x2bffa,16,52),(54733,16,57),(22865,17,25),(4183,17,43),(0x74d98,17,52),(41468,17,56),(0x1c0d5,17,57),(45764,18,57),(0xaab08,19,35),(0x68a0e,19,57),(0x60d31,22,52),(45286,23,57),(0x185622,24,35),(0x1c976,24,52),(19539,24,55),(0x102b88,24,57),(0x43f46,25,35),(0x85489,25,45),(94276,25,59),(0x1c004,26,35),(0x27523,27,35),(0x28ca2,29,57),(0x529ed,31,35),(0xa4e89,33,57),(0x26badb,34,52),(0x35e47,34,59),(3424,35,42),(94517,35,43),(0x3aadf,35,49),(0x17dba2,35,50),(0xa55ee,35,52),(15821,36,47),(0x72543,36,59),(31355,42,58),(11782,43,53),(8395,43,59),(0xf2a73,45,53),(0xc4786,45,55),(0x8eead,47,59),(0x1c8e9,49,52),(0x64f79,49,58),(0x35958,50,52),(0x3155c,51,56),(0x8508c,51,59),(0xb86a3,52,52),(63214,52,58),(0x96429,53,56),(0xfb6cf,54,55),(0x6adfa,54,56),(0x2c311,54,59),(0x220a9,55,56),(0x63838,55,58),(0x17b29d,55,59),(0x96285,56,56),(0xbb583,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(848,![16,21,12,4,-1,9,-22,-7,-2,-4,-28,40,33]),(7829,![1,1,2,3,1,-1,-1,-3,-1,4,0,-2,-1]),(248,![11,9,19,27,7,-13,-6,-33,-9,40,-2,-16,-5]),(330,![25,-27,40,-5,-35,19,11,10,5,5,-17,5,-25]),(1075,![15,-40,-4,-3,15,-19,-18,25,-14,14,-8,-7,21]),(881,![14,16,-32,-37,6,14,40,3,-17,38,-33,-2,0])]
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
theorem conclusion : AffineWireTree.Solves t3827 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3827

namespace W113Vega13.C08.N3828
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3828
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3828.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,17280,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,82859,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013602]⟩,⟨2,0x3b59d,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013b02]⟩,⟨2,56181,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013b02]⟩,⟨2,24301,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,41786,0x10210101100,[.raw 2 0x3df775f 10 0x13602012d020c020106]⟩,⟨2,0x28c09,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13602012d0223020c020108]⟩,⟨2,47920,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x44547,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,39773,0x100101011002,[.raw 2 0x37ddd7f 27 0x13902192e0c2b022a04a6220a1a0a16781578140a0f6e0e04f115]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3828.length) := [(8815,0,0),(17178,0,1),(16957,0,2),(17624,0,3),(17112,0,4),(16772,0,5),(17017,0,6),(18140,0,7),(16645,0,8),(16864,0,9),(17621,0,10),(17276,0,11),(17162,0,12),(9003,1,1),(16675,1,2),(17266,1,3),(17294,1,4),(17339,1,5),(17061,1,6),(17754,1,7),(17376,1,8),(16480,1,9),(17611,1,10),(16946,1,11),(16496,1,12),(8696,2,2),(16914,2,3),(17155,2,4),(17349,2,5),(17553,2,6),(17517,2,7),(17373,2,8),(17394,2,9),(17235,2,10),(17343,2,11),(17148,2,12),(40868,2,45),(8695,3,3),(17226,3,4),(16762,3,5),(16986,3,6),(18032,3,7),(16797,3,8),(16707,3,9),(17715,3,10),(17131,3,11),(16953,3,12),(8555,4,4),(17564,4,5),(17505,4,6),(17424,4,7),(17415,4,8),(17280,4,9),(17077,4,10),(17320,4,11),(17210,4,12),(8931,5,5),(17562,5,6),(16611,5,7),(17911,5,8),(17491,5,9),(16981,5,10),(17148,5,11),(17027,5,12),(8744,6,6),(16619,6,7),(17626,6,8),(17785,6,9),(16981,6,10),(17308,6,11),(17423,6,12),(8324,7,7),(16692,7,8),(17392,7,9),(17409,7,10),(17372,7,11),(18034,7,12),(8980,8,8),(17549,8,9),(16972,8,10),(17186,8,11),(17077,8,12),(8702,9,9),(17134,9,10),(17315,9,11),(17184,9,12),(8672,10,10),(17366,10,11),(17410,10,12),(0x6c5ac,10,57),(8648,11,11),(17305,11,12),(8470,12,12),(0x103ef4,12,14),(0x3282e,12,43),(0x62305c,12,52),(0x23ba0e,12,53),(0x474c6,13,57),(81807,14,25),(17167,14,43),(0x2e3e7,14,45),(0x694ce,14,47),(0x9a8f9,15,35),(0x94010,15,57),(0x9fee1,16,35),(0x409fb,16,52),(15343,17,25),(2223,17,43),(0x4d6c6,19,35),(0x21940,22,52),(0x1f0ef,22,58),(33338,23,57),(0xe4329,24,35),(0xc11ef,25,35),(0x73fce,25,45),(88961,25,56),(0x86392,25,57),(0x7a143,25,59),(0xc6589,26,35),(38436,29,56),(0x4cd4c,29,57),(0x79929,32,57),(0x33733,33,57),(0x360d2,34,52),(0x2bcbd6,35,36),(66761,35,43),(0x393fbd,35,52),(0x7c2f3,35,53),(0x1e399c,35,56),(0x4a7b7,35,58),(0x66d0e,36,58),(44948,42,58),(10063,43,45),(5241,43,46),(7579,43,53),(6820,43,56),(84659,43,57),(587,43,58),(0xf0110,45,53),(0x4f141,45,55),(0x21071,45,59),(0x4d079,47,53),(0xdd260,47,57),(0x473c9,49,58),(17347,50,52),(0xc33cc,51,56),(0xb2813,52,53),(0x8b864,52,56),(0x9ac79,52,57),(0x95ffa,52,58),(0x2dc4b6,52,59),(0xc0dc4,53,56),(0x1343b6,53,57),(0x30a23,53,59),(17667,54,55),(0x85fa1,54,56),(13827,54,58),(0x53cc1,54,59),(7786,55,55),(0x512dd,55,56),(0x4ac23,55,59),(0x105682,56,56),(0x1a25b,56,58),(0x7d829,57,58),(0x27b091,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(827,![16,24,15,23,2,-1,-12,-40,-1,18,-12,7,31]),(464,![3,-24,4,-1,10,-17,-7,7,-17,40,-9,6,-8]),(121,![39,17,-14,37,-10,-40,-30,36,-40,-28,23,1,3]),(0x19664,![1,2,0,0,0,0,-2,-1,0,-1,-2,4,4]),(598,![7,0,5,-19,37,-5,-9,-40,-5,11,13,-16,9]),(82483,![2,2,-1,-3,-1,1,3,0,1,4,-4,-1,0]),(808,![5,-40,14,-2,-3,-15,5,9,-15,21,-3,11,15])]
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
theorem conclusion : AffineWireTree.Solves t3828 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3828

namespace W113Vega13.C08.N3832
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3832.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3b639,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x1ddaa,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013602]⟩,⟨2,41158,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,53592,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩,⟨2,19224,0x10210101100,[.raw 2 0x3df775f 10 0x13602012d020c020106]⟩,⟨2,33189,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0x31791,0x1000120111100,[.raw 2 0x1fdf55f 21 0xf3d233b0f361434012b021e0a1810103c11013002]⟩,⟨2,86034,0x100101011002,[.raw 2 0x37ddd7f 27 0x13902192e0c2b022a04a6220a1a0a16781578140a0f6e0e04f115]⟩,⟨2,11336,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,23521,0x1010210101110,[.raw 2 0x1df7757 8 0x131020104012d02]⟩,⟨2,25057,0x110101001112,[.raw 2 0x35ddf57 10 0x138020304013b022204]⟩,⟨2,49764,0x111012000011,[.raw 2 0x3577ff5 6 0x13002013402]⟩,⟨2,6728,0x1211011000001,[.raw 2 0x1d75ffd 8 0x137020c04013d02]⟩,⟨2,20411,0x100100211110,[.raw 2 0x37dfd57 10 0x13d02013c013a013106]⟩,⟨2,34322,0x100100121110,[.raw 2 0x37df757 8 0x13d02013b020a04]⟩,⟨2,27484,0x1001010111002,[.raw 2 0x1f7757f 10 0x13b0222020306013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3832.length) := [(3759,0,0),(7444,0,1),(7416,0,2),(7443,0,3),(7724,0,4),(7401,0,5),(7400,0,6),(7425,0,7),(7532,0,8),(7370,0,9),(7631,0,10),(7612,0,11),(7448,0,12),(3801,1,1),(7591,1,2),(7558,1,3),(7389,1,4),(7560,1,5),(7521,1,6),(7541,1,7),(7497,1,8),(7563,1,9),(7467,1,10),(7489,1,11),(7555,1,12),(0x118821,1,17),(3801,2,2),(7601,2,3),(7162,2,4),(7635,2,5),(7816,2,6),(7675,2,7),(7534,2,8),(7686,2,9),(7323,2,10),(7384,2,11),(7396,2,12),(3806,3,3),(7089,3,4),(7606,3,5),(7897,3,6),(7682,3,7),(7593,3,8),(7707,3,9),(7298,3,10),(7393,3,11),(7359,3,12),(11030,3,43),(4222,4,4),(7116,4,5),(6638,4,6),(7099,4,7),(7291,4,8),(7098,4,9),(8131,4,10),(8020,4,11),(7882,4,12),(3807,5,5),(7804,5,6),(7666,5,7),(7584,5,8),(7670,5,9),(7351,5,10),(7388,5,11),(7409,5,12),(4277,6,6),(7891,6,7),(7761,6,8),(7912,6,9),(6789,6,10),(6988,6,11),(6926,6,12),(3853,7,7),(7615,7,8),(7669,7,9),(7266,7,10),(7301,7,11),(7339,7,12),(3761,8,8),(7641,8,9),(7302,8,10),(7373,8,11),(7402,8,12),(3847,9,9),(7245,9,10),(7316,9,11),(7318,9,12),(0x40929,9,35),(3972,10,10),(7777,10,11),(7937,10,12),(3851,11,11),(7808,11,12),(3953,12,12),(0xb25be,12,14),(0x204e0,12,43),(0x39b366,12,59),(0x1e5417,12,61),(17787,14,35),(3318,14,43),(0x18ab5,14,56),(0x1a35f,14,58),(0x704c6,15,35),(0xe3a41,15,57),(0x32d51,16,35),(47369,16,56),(29540,17,43),(0x7e497,17,52),(0x3a0ed,17,56),(0x27ca3,18,59),(52220,20,35),(0x5520b,20,52),(85975,20,59),(1069,22,43),(0x32850,22,59),(74762,26,35),(0x5cb1a,27,35),(85583,27,57),(0x1f6c1,28,35),(55961,28,57),(0x3c698,29,57),(0x393a5,31,57),(0x16cc6f,34,35),(0x2c65d9,34,52),(0x3c7e8,34,59),(62859,35,41),(0x16d0ac,35,48),(0x1f353f,35,50),(0x293a4,35,61),(11250,40,57),(16631,42,56),(48616,43,53),(43021,43,57),(39103,43,58),(15653,43,60),(0x55374,44,52),(0xbd1e1,45,46),(0x324bc,45,51),(0x15aca6,45,53),(0xa2801,45,59),(0x58b39,45,60),(0x4d61a,45,61),(0xa8f69,47,52),(41480,47,60),(0x788f1,50,56),(0x321d8,50,57),(17667,51,57),(84587,52,54),(0x40e89,52,55),(0xa9069,52,60),(29823,53,54),(0x801f9,53,58),(59950,53,59),(0xb2843,53,60),(0xa87a1,54,56),(0x4552d,54,57),(34138,55,57),(0x59f5d,55,61),(0x50472,56,56),(0x9faaa,58,59),(0xfdec1,58,60),(0x3929e,58,61),(0x1be81f,59,60),(0xf0517,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2fa99,![0,3,0,2,1,-1,1,-3,-1,4,-1,1,2]),(1681,![5,-2,-11,-13,35,-10,-40,-15,-10,-15,26,18,23])]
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
theorem conclusion : AffineWireTree.Solves t3832 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3832

namespace W113Vega13.C08.N3833
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3833
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3833.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1f830,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013602]⟩,⟨2,0x3269e,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,64201,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,43045,0x111012000011,[.raw 2 0x3577ff5 6 0x13002013402]⟩,⟨2,27604,0x1012011000001,[.raw 2 0x1df5ffd 8 0x13d020135020b04]⟩,⟨2,0x18ac8,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0x23b30,0x1110010001112,[.raw 2 0x15f7f57 14 0x13202013d0135012d022402230a]⟩,⟨2,13763,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13b0201040136020b04]⟩,⟨2,18442,0x1101021010011,[.raw 2 0x177ddf5 10 0x13b020b020106013602]⟩,⟨2,38339,0x101201010001,[.raw 2 0x377ddfd 23 0x12d02193d1934012b1927022102190c14161028015013]⟩,⟨2,0x2033c,0x120100111110,[.raw 2 0x37df557 19 0x1935192e012b0c20021d021a1610370f013d02]⟩,⟨2,975,0x100100111102,[.raw 2 0x37df55f 12 0x1390222020206013d020104]⟩,⟨2,78877,0x1001010111002,[.raw 2 0x1f7757f 10 0x13b0222020306013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3833.length) := [(7795,0,0),(14036,0,1),(14569,0,2),(15293,0,3),(12893,0,4),(14629,0,5),(14137,0,6),(15242,0,7),(14633,0,8),(13754,0,9),(13468,0,10),(13112,0,11),(13861,0,12),(7121,1,1),(14101,1,2),(14027,1,3),(14273,1,4),(14605,1,5),(14343,1,6),(14352,1,7),(14593,1,8),(14296,1,9),(14376,1,10),(14280,1,11),(14017,1,12),(0x44dd01,1,45),(7071,2,2),(14314,2,3),(13516,2,4),(14802,2,5),(14330,2,6),(14811,2,7),(14792,2,8),(13961,2,9),(14009,2,10),(13761,2,11),(13880,2,12),(0x7f8ff,2,56),(6732,3,3),(12708,3,4),(15922,3,5),(14634,3,6),(14507,3,7),(15960,3,8),(13311,3,9),(12479,3,10),(13347,3,11),(15256,3,12),(0xe02aa,3,59),(7775,4,4),(14411,4,5),(14596,4,6),(13551,4,7),(14459,4,8),(14837,4,9),(15233,4,10),(15463,4,11),(14112,4,12),(6481,5,5),(13934,5,6),(14775,5,7),(12999,5,8),(14642,5,9),(15103,5,10),(14231,5,11),(13670,5,12),(7103,6,6),(14359,6,7),(13906,6,8),(14513,6,9),(14755,6,10),(14447,6,11),(14032,6,12),(7186,7,7),(14763,7,8),(13796,7,9),(13134,7,10),(13702,7,11),(15333,7,12),(6500,8,8),(14632,8,9),(15073,8,10),(14205,8,11),(13672,8,12),(7218,9,9),(14344,9,10),(14762,9,11),(14611,9,12),(0x15a38e,9,59),(6969,10,10),(15230,10,11),(15643,10,12),(7613,11,11),(14009,11,12),(16983,11,43),(6036,12,12),(0x23526,12,43),(0x1c9c3a,12,53),(0xf6634,12,61),(0xb5532,13,35),(0x484cc,13,57),(20178,14,59),(0x174dc0,16,35),(0xaeb5b,16,57),(0x52c32,17,52),(0x47cf6,17,53),(61793,17,59),(0x24efa,18,59),(0x7a7bf,24,35),(8306,24,53),(75939,24,56),(0x136906,24,57),(0x84987,25,53),(41966,25,60),(83267,29,35),(0x5f5b6,29,45),(53107,29,57),(66364,29,59),(0x22bdc,30,56),(0x72cc4,32,35),(0x285b1,32,56),(0xc3f8d,32,57),(97099,34,43),(0x299115,34,52),(0xfcd2f,34,53),(84350,35,43),(0xc51c7,35,44),(0x1733eb,35,47),(0x134a71,35,51),(0x1a7c0f,35,53),(0x94863,35,54),(0x193db0,35,60),(7660,38,53),(13528,42,53),(76061,43,45),(7653,43,46),(54582,43,47),(27698,43,50),(54738,43,55),(1167,43,60),(0x12ba8a,45,46),(0x2eb2f,45,47),(0x2600e,45,52),(0x3d3cb,46,60),(0x4e98e,47,57),(0xbd6da,47,61),(0x7960e,50,52),(0x837f7,51,56),(0x80b0e,51,57),(0x30618,52,53),(98691,52,61),(0x3c89a,53,59),(0x15b672,53,60),(0x49fac,53,61),(0x4f250,54,54),(0x27f9a,54,55),(0xba80a,55,56),(84912,57,57),(27228,57,59),(0xe6ecc,57,60),(60442,57,61),(0x109ba7,58,59),(0x563c0,58,60),(0x155fe1,59,60),(0x963e4,59,61),(0x36307,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2847,![13,13,22,14,14,-17,-2,-17,-17,3,-11,9,40]),(628,![38,-3,14,31,-40,6,-5,23,6,-17,-27,-33,0]),(779,![1,-3,-5,-40,-7,34,11,-16,34,-12,-31,1,34])]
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
theorem conclusion : AffineWireTree.Solves t3833 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3833

namespace W113Vega13.C08.N3834
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3834
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3834.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,2765,0x111201010001,[.raw 2 0x357ddfd 25 0x7d37019631192d062b0126781d0a1c32110a0e02c513013c02]⟩,⟨2,0x7b55b,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,16109,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013602]⟩,⟨2,32505,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,32341,0x10210101100,[.raw 2 0x3df775f 12 0x13602013c012e012d020c08]⟩,⟨2,34426,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,36237,0x1010210101110,[.raw 2 0x1df7757 10 0x13c0131012e06012d02]⟩,⟨2,0x1a6dc,0x1000120111100,[.raw 2 0x1fdf55f 11 0x193c012b01261907013002]⟩,⟨2,0x30e67,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,18301,0x1001010111002,[.raw 2 0x1f7757f 10 0x13b0222020306013802]⟩,⟨2,13590,0x100101011002,[.raw 2 0x37ddd7f 27 0x13902192e0c2b022a04a6220a1a0a16781578140a0f6e0e04f115]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3834.length) := [(5388,0,0),(10834,0,1),(10874,0,2),(10669,0,3),(10999,0,4),(11286,0,5),(11174,0,6),(11312,0,7),(11267,0,8),(11217,0,9),(11024,0,10),(10827,0,11),(10572,0,12),(5206,1,1),(10568,1,2),(10451,1,3),(11351,1,4),(11221,1,5),(10836,1,6),(11554,1,7),(11260,1,8),(11007,1,9),(10778,1,10),(10895,1,11),(11114,1,12),(5343,2,2),(10671,2,3),(11391,2,4),(11148,2,5),(11072,2,6),(11304,2,7),(11229,2,8),(11499,2,9),(10820,2,10),(10673,2,11),(10756,2,12),(5042,3,3),(10786,3,4),(11581,3,5),(10823,3,6),(11639,3,7),(11580,3,8),(10202,3,9),(10931,3,10),(11572,3,11),(11049,3,12),(5350,4,4),(11279,4,5),(11301,4,6),(10815,4,7),(11238,4,8),(11124,4,9),(11259,4,10),(11144,4,11),(10317,4,12),(5406,5,5),(11063,5,6),(10844,5,7),(10779,5,8),(11379,5,9),(11042,5,10),(10893,5,11),(11367,5,12),(5284,6,6),(11112,6,7),(11048,6,8),(10535,6,9),(10906,6,10),(11329,6,11),(11766,6,12),(5435,7,7),(10821,7,8),(10743,7,9),(11280,7,10),(11367,7,11),(11442,7,12),(5381,8,8),(11366,8,9),(11059,8,10),(10874,8,11),(11346,8,12),(5207,9,9),(11001,9,10),(11600,9,11),(11089,9,12),(0x19e77d,9,59),(5453,10,10),(11009,10,11),(11322,10,12),(5314,11,11),(11163,11,12),(5057,12,12),(18135,12,43),(0x25deea,12,52),(0x28334c,12,53),(0x158a0e,12,59),(0x6b473,13,35),(0x3c759,14,46),(0x44250,14,47),(0x73572,14,58),(0xfdac1,15,35),(0xe51fc,15,57),(17655,16,57),(0x1b38b,17,35),(21158,17,43),(55970,17,46),(0xc6153,17,52),(0x66cfb,17,56),(7731,18,43),(0x2ec32,19,57),(0xae2b1,20,35),(0x437fa,20,57),(58547,21,57),(17936,22,43),(0x52f16,22,52),(0x21cac,22,56),(0x1fc1b,22,60),(84836,23,35),(74169,23,57),(46994,24,35),(0x514a6,25,57),(0x7c208,26,35),(0x2670b,26,57),(52102,29,59),(0x71910,32,57),(0x2155f8,34,52),(0x20155,34,56),(0x2cf74,34,57),(0x3ce7b,34,59),(45514,35,40),(24907,35,41),(91872,35,44),(0xb2490,35,47),(0x1fe674,35,60),(0x1a71ec,36,57),(37203,43,45),(30340,43,46),(38877,43,52),(70060,43,55),(7923,43,58),(5339,43,59),(0x76092,44,59),(0x1994cb,45,46),(0x13c23f,45,51),(0x1eb30,45,52),(0x285b8f,45,53),(0xab048,45,59),(0x6f0c6,46,46),(0x4452c,46,53),(95641,46,59),(0xed66f,49,56),(0x1949d4,49,60),(0x662be,50,60),(0xbea68,52,55),(0x1a757,52,57),(0x5d46e,52,60),(0xd9796,53,53),(0x13f83a,53,58),(0x8d1b6,54,56),(0x571c7,54,60),(0x110358,55,56),(0x4ab3a,55,59),(0x8d617,55,60),(0x2182e,56,56),(0x11f61e,56,60),(0x9769c,57,60),(0x3c01e,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1509,![13,22,12,40,4,-19,7,-16,-19,19,6,-10,12]),(1572,![19,3,18,-10,14,-4,-32,-14,-4,-32,-5,20,40]),(128,![18,-1,30,-35,34,6,-16,-40,6,36,-10,-19,-32]),(559,![6,37,32,-4,-40,10,16,-24,10,-24,24,34,-34])]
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
theorem conclusion : AffineWireTree.Solves t3834 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3834

namespace W113Vega13.C08.N3837
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3837
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3837.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2c9b9683badd00ed5de27762,0x1200100111100,[.raw 2 0x1fdf55f 8 0x13d020c04013002]⟩,⟨2,0x2350b9c7624d2b42533b0ef88,0x200100111100,[.raw 2 0x3fdf55f 8 0x13d020130020c04]⟩,⟨2,0x398bde6f572b156245e62c5c2,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x14ca34bcd356a534dabd86648,0x100100211100,[.raw 2 0x37dfd5f 8 0x13d02013a020a04]⟩,⟨2,0x7dc69ab4e9581e219fa835a4,0x1101021010011,[.raw 2 0x177ddf5 8 0x13c020b04013602]⟩,⟨2,0xe282b3edd0432bc1501d308c,0x111001020011,[.raw 2 0x357dff5 10 0x12e02013d013c013106]⟩,⟨2,0x1793bfbcbd842163a6b2b777c,0x10210101100,[.raw 2 0x3df775f 12 0x13602013c013b012d020c08]⟩,⟨2,0x158fbe9b8c3d2c1ce83c4c26c,0x100100121100,[.raw 2 0x37df75f 8 0x13d02013c020a04]⟩,⟨2,0x126ecf7c383197fd12030fa6,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0x3bc24c54ce3a29ddc583af8aa,0x100101011002,[.raw 2 0x37ddd7f 27 0x13902192e0c2b022a04a6220a1a0a16781578140a0f6e0e04f115]⟩,⟨2,0x1c2d5382fdc7c72ffbc73c880,0x1211011000011,[.raw 2 0x1d75ff5 8 0x130020c04013d02]⟩,⟨2,0x316d690ee3d08a16177412f6,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x9f4229592910a24c4c9eda8,0x111021000011,[.raw 2 0x357dff5 10 0x13002013d013c013106]⟩,⟨2,0x1e9e9b6d58471bec4b48c53e0,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13d013c013106013002]⟩,⟨2,0xa9afc8381a762816bd00b0d6,0x1010210101110,[.raw 2 0x1df7757 10 0x13c013b013106012d02]⟩,⟨2,0x36eb1899c54e8bb2f0d94394,0x1011011200011,[.raw 2 0x1d75ff5 8 0x13a020a04013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3837.length) := [(0x3286eb937e1d5804622657fb8,14,14),(0xc480c6f3208c6fe642255fb8,14,19),(0x9b92d778414622aa5f9d05f8,14,22),(0x6535a41fa22562d63b146d318,14,58),(0x212faac355436306dd208fd4,15,43),(0x567410f0d58a2514c99e37fbe,15,47),(0xa90e01fb121cef6cf6bf7e5e,15,57),(0x35b8637139420315611b9894,16,43),(0x5127488e626ba05cb4729d0c6,16,50),(0x20715cf6e5e3673cb727be20e,16,51),(0x1c98c83259e1573a91230d102,16,57),(0x121f8e66ed4a9d17684710dc,17,43),(0x5c65b4dc3538893e8ab651986,17,53),(0x1bfe721c6f663d291d8242b6,18,43),(0x3e164d49b7591aeb6fc342ab0,18,53),(0x33639aa09c588823a57c637a6,18,57),(0x251db178b834e06869b1175da,18,61),(0x3316ae77836d1587c333dad06,19,52),(0x1c1fe4d69cef4d1ba84b6c220,20,51),(0x49b61885e2aea2fd8277fecd0,21,35),(0x175009e9cb5cc703664662a8a,21,53),(0x16241ded508226d9925c1ebfc,21,55),(0xb378d727bf99f494830e7a4,22,30),(0x901d495e29c4f971120ad12c,22,32),(0x13887c00b01ebc4cad1814f72,22,56),(0x8710a4d0030e2c50ba72c672e,22,60),(0x47c6253bbafb717292e35c88,22,61),(0x4cf713068315caa334fb7e24,24,25),(0x6288332a355a872b789d942,24,43),(0x49b7a6495429ae331f740a030,24,57),(0x79d26a2036e2a4872a90e28c,25,25),(0x495fdf1e65d367b3c67b987dc,25,53),(0x1518d211f35bb63e3c2a6b6e6,26,51),(0xeeed58bb95ad1ab497280326,26,53),(0x9523279d0a8de606eedbb596,26,57),(0x5c4555cc1686b916360da1d6,26,61),(0x198bdaf9b4e5aeb4dbb8e9dd4,27,55),(0x175dcc008f8f42ef240eecfb2,27,58),(0x1c1a3e6cdd800a143ac3e53e8,28,53),(0xc6d26819b20538a44b40f218,29,29),(0x5736dd37a689dc891d58c0a7c,29,46),(0x7e2d83501bdc3f3acaa6b98b8,29,60),(0x24645b79731748df2c82d7f28,30,35),(0x25b16981079b92f2f34ce0428,31,53),(0x558ba0e9047ff2816f5ec2232,31,59),(0x2f868d29ac51586899eb36eb0,32,59),(0xafef48c586cea1d186b92dbc,33,44),(0x1c613d91db03fc05e6e2fc25a,33,45),(0x189557093665bd31bbcc354,33,46),(0x24a91575ae7990b1b941060be,33,55),(0xc6d2e1324d62d55ee7e366d48,33,57),(0x527d7af5d39006cd64807546,35,38),(0xc13e1a9593d5847a713b6dfa,35,42),(0x2385cd04c94031147107fe9ba,35,43),(0x1eb4d34021e9da40132381e0,38,47),(0x7b47e82433fe7f2bb5b71111,38,51),(0x30e4528fceaa6daa93538b55,38,55),(0x75d5321006b779bb63a84b87,38,57),(0x2e7ff386cbedc6d60d6e9367,40,51),(0x1ed469dcf08b6a572118c692,40,52),(0x4cbc51f32a76429b99e14941,40,57),(0x129e91a320fb92b8094696455,40,60),(0x3b91b17c6926ba0415871e47,41,51),(0x2c4d0cb0d7b5938f2607cac1,41,52),(0xc67a99b50505cb4e145cedb,41,54),(0xe2e2a0a4bbb59bea1aa8e5,42,43),(0xfd054bfcf4521412662790dd,42,52),(0x9f4b4e8a950a29d45d513be1,42,54),(0x46817777226a3ecb8d06d3c8,42,56),(0x824d4d0e97e91e1b3d12f89f,42,61),(0x1babcfa06430aa595cbe6a6,43,43),(0x17475189af9014e6623010c0,43,47),(0x2954634836e47700c719b797,43,49),(0xa1bca2da3496680ec8b8384c,43,55),(0x344ed797e862d50beaabab964,50,50),(0xbefe1edfcc030a1e802809f54,54,54)]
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
theorem conclusion : AffineWireTree.Solves t3837 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3837

namespace W113Vega13.C08.N3838
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3838
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3838.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2f1f73b263484db90f2e,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013602]⟩,⟨2,0x4d476769560b28fc5870a,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x62c58bc495dd71a97e0ac,0x120100111100,[.raw 2 0x37df55f 11 0x193b012b01261907013d02]⟩,⟨2,0x309cfb15b03eb9a127434,0x111012000011,[.raw 2 0x3577ff5 6 0x13002013402]⟩,⟨2,0x24c6cd5f1849253ed8ae,0x1101201010011,[.raw 2 0x177ddf5 12 0x13c013b012d020c08013602]⟩,⟨2,0xc217b4da585e176e0d2a,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xe7edc64c3909fd0f8e48,0x1021011000011,[.raw 2 0x1f75ff5 11 0x13d02193b012b01261907]⟩,⟨2,0x994207eaa52292a1f248,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13602013c013b012d0223020c0a]⟩,⟨2,0x147546c9dff6148bc2050,0x101201010001,[.raw 2 0x377ddfd 23 0x12d02193d19340531012b1927022102190c1416105513]⟩,⟨2,0x2b951e8485e88816e4852,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13c020136020b04]⟩,⟨2,0xb50d4c239aeae0382b68,0x112011000001,[.raw 2 0x35f5ffd 8 0x137020135020c04]⟩,⟨2,0x1fbbc05fe3c668ddfb888,0x110101001012,[.raw 2 0x35ddf77 25 0x13d013b0139060d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0xad1ffbff38ca57b1e40,0x1001010210011,[.raw 2 0x1f77df5 12 0x13c022204013b0137013406]⟩,⟨2,0x13ddf48f7485947e31cfe,0x100100111102,[.raw 2 0x37df55f 29 0x5a3b553905370532042b022a5023021e021a221804110e0e5f19013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3838.length) := [(0x9f833ee2fb8c123ac51c,12,14),(0x3a5c256cdba389a9dc656,13,57),(0x2f998ff50e668c666ac9c,14,22),(0xac3e050be1b277a6a6aa6,14,45),(0x4c65ef1f2aa5f8715d1f6,14,57),(0x574acd75e2c0257ad4634,14,58),(0x2a6420dc1f9eef4305416,14,59),(0x2e9cfb1cf4874c828635c,16,16),(0x11923daa234e89d85e99e,16,43),(0x1d17165fdf04c970266a2,16,47),(0x3280fdea3f78168eb3482,16,57),(0x5d1dd9ff38c4d518f89be,16,59),(0x17f0d7c770eb8a226f60c,17,17),(0x87d19dd0e07d333025c4,17,43),(0x2550ea45c83834eb39d2a,17,46),(0x53e8595ede5c0c9b8f6fc,17,52),(0x5bf2fe2b8b8884778a506,17,53),(0x255e04d243f682d882ab0,18,53),(0xabe846914d3ed00de22fe,20,57),(0x294f8b7735df3c124591e,22,52),(0x260de8979747d0e25dce6,22,53),(0x5a17b5433eb23e73345fa,22,56),(0x329d5f8a493c334a3a04,22,57),(0x33cb0dfeea2b51c0a3646,22,58),(0x21158b999dbdee917cdee,22,61),(0x39dbe4a7c77173ff49e3c,24,25),(0x6ad66deb14a2163fbe9f0,24,35),(0x4763ce6a33cb4154009a,24,43),(0xa28047de2439a6184f4ec,24,59),(0xe580323b0c8d551735e,25,43),(0x5aafd0ffe5568fdebcff4,26,57),(0x14ab749d73bbb05ece814,27,35),(0x2242ba08ee4b7087acdc4,27,57),(0x749916993c93326d6b440,29,57),(0xf94aa745b2e1bc27df7ec,30,35),(0x9179ff6bc38ed5e17b888,30,45),(0xee3d514ce35dd1656bbd8,30,59),(0xa926021b6bc93676c0750,32,35),(0x57d5e4628c8a7d4722ce,32,43),(0x491a9b21d65f414d23688,32,45),(0x3960a6cd44007adec041c,32,47),(0x4f3c6f52ac3cca54360f6,32,59),(0x2b3e01428dc59eda8a5b0,33,35),(0x39efdf956b1880bf59102,33,45),(0x74c853498f8fd966e6b48,33,57),(0x8793a2ff0f59ea69cbe6,34,43),(0x205f7287323be389ab28,35,42),(0x41e834c4891212e3ca904,35,43),(0x6722daca6ac01c94b95e,38,57),(0x998dc1c1a8222a86f9bb6,39,55),(0x118bd5a90b6f67ebd1ed1,40,57),(0x2ccea2536724a06a69f5,42,56),(0x158f59dc83bbb985b3f5,43,43),(0x19376800e293896db8675,43,44),(0x1987c3563cb9388c71212,43,45),(0x26a842b6dfd5431302e8,43,47),(0x5d950ff9ed673364d8e8,43,53),(0x91d3019d36c795a46fdb,43,59),(0xf4ad7aca3f1e15eeee121,44,53),(0xa3d1cc15e52c80796c724,45,52),(0xc3f169aa94d275c3eaf1e,45,60),(0x64f6c2f096de2aad641f2,46,46),(0x218449eb55cc57b2ead5b,46,53),(0x1474bc0e07aa825cf5967b,46,60),(0x5bc58a3a7d443906f4d26,47,47),(0x857904904a40bc2326a18,50,50),(0x556e0274eb24e74e2217f,52,56),(0xfbccd1c59c882e5529596,52,58),(0x196842a15c3c3f33b9138b,52,59),(0x1cb997bdc200471c4ba77,52,61),(0xd449ea13589001570e74c,53,53),(0xccc873ad1684dd062967d,53,55),(0x162bf34a18f99ba76b4b97,53,58),(0xa599d002741a2a6b93ce8,53,61),(0xdc1f3aa78596921404f38,54,54),(0x11c028bc3f3f1e8bfee9e7,55,60),(0x48e04633f13d0b90a6979,56,56),(0xd2cf7079e9bb3d6e9c0d,61,61)]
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
theorem conclusion : AffineWireTree.Solves t3838 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3838

namespace W113Vega13.C08.N3839
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3839
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3839.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x35ddb93,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013602]⟩,⟨2,0x14724f97,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x3f00e80,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13602012d0223020c020108]⟩,⟨2,0xd5fba33,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0x978d05,0x10210101100,[.raw 2 0x3df775f 10 0x13602012d020c020106]⟩,⟨2,0x2bf8862,0x1002100111110,[.raw 2 0x1fdf557 8 0x135020c04013702]⟩,⟨2,0xa284035,0x110100211100,[.raw 2 0x35dfd5f 11 0x193b012b01261907013a02]⟩,⟨2,0x2af3712,0x112011000001,[.raw 2 0x35f5ffd 8 0x137020135020c04]⟩,⟨2,0x1ef7bd1,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013602]⟩,⟨2,0x5ccda3,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3839.length) := [(0x2c1b9,0,0),(0x58081,0,1),(0x58283,0,2),(0x57f94,0,3),(0x57bb5,0,4),(0x58348,0,5),(0x57b48,0,6),(0x57f86,0,7),(0x5821c,0,8),(0x57b8e,0,9),(0x57826,0,10),(0x57dc3,0,11),(0x580d1,0,12),(0x2c0ce,1,1),(0x58016,1,2),(0x58198,1,3),(0x582d6,1,4),(0x58098,1,5),(0x57b74,1,6),(0x57da3,1,7),(0x57ecd,1,8),(0x5800b,1,9),(0x57ae1,1,10),(0x57e81,1,11),(0x581f2,1,12),(0x44000873,1,14),(0x19d6c6af,1,22),(0x55514412,1,55),(0x8075f81f,1,58),(0x465f5b02,1,60),(0x2bfb7,2,2),(0x57d8d,2,3),(0x57cfa,2,4),(0x57f06,2,5),(0x57fa5,2,6),(0x57f59,2,7),(0x57fcc,2,8),(0x58127,2,9),(0x57afb,2,10),(0x58002,2,11),(0x57fe2,2,12),(0x6a262d27,2,58),(0x1e2af27e,2,60),(0x2c10b,3,3),(0x581e9,3,4),(0x57d55,3,5),(0x57ca2,3,6),(0x57f54,3,7),(0x57d15,3,8),(0x58182,3,9),(0x57d00,3,10),(0x58253,3,11),(0x583a7,3,12),(0xbe746b,3,43),(0x98baaa,3,52),(0x2c566,4,4),(0x57c37,4,5),(0x57dfd,4,6),(0x57c4b,4,7),(0x57b65,4,8),(0x58703,4,9),(0x5805f,4,10),(0x57d92,4,11),(0x57ff6,4,12),(0x1a9eb2099,4,57),(0x2bf9b,5,5),(0x57d80,5,6),(0x58171,5,7),(0x57f9b,5,8),(0x57b84,5,9),(0x57f18,5,10),(0x57f41,5,11),(0x57d87,5,12),(0x2c2ca,6,6),(0x57ebc,6,7),(0x58048,6,8),(0x58130,6,9),(0x585b8,6,10),(0x57eb1,6,11),(0x57b21,6,12),(0x2c06a,7,7),(0x5803f,7,8),(0x579fe,7,9),(0x580c6,7,10),(0x57f55,7,11),(0x57f01,7,12),(0x2bfdc,8,8),(0x57d06,8,9),(0x57fda,8,10),(0x57ef9,8,11),(0x57da1,8,12),(0x2c384,9,9),(0x58238,9,10),(0x57e63,9,11),(0x57f35,9,12),(0x5113853,9,43),(0x2c2d3,10,10),(0x57d95,10,11),(0x57afd,10,12),(0x2c129,11,11),(0x58422,11,12),(0x2192271,11,43),(0x2c371,12,12),(0x26320702,12,14),(0x34196d9d,12,35),(0xda38923,12,43),(0x1198c9a09,12,52),(0xb6af73c6,12,53),(0x41ade7a,14,36),(0x85185,14,43),(0x17df0095,14,47),(0x5ae7797,14,56),(0x2f3abcf,16,57),(0x125c0dd,17,43),(0x8653b59,17,52),(0x46d9ff4,20,57),(0x4b0346ae,24,35),(0x18b36487,24,52),(0xdffa21c,24,56),(0x12399c87,24,57),(0x6fade81,24,58),(0x66d7500,25,57),(0x1fad096b,29,35),(0xa051b2b,29,53),(0x7e519a2,29,57),(0x1efd3a8,30,57),(0x183e16ee,32,57),(0x12efc50c,32,60),(0x309851c,35,43),(0x360ca9b6,35,47),(0x202ca34d,35,52),(0x14db0a6,36,51),(0x4050960c,36,57),(0x4e881a12,36,60),(0x37fe2b72,39,60),(0x1941afc,41,57),(0xada22b,43,50),(0x38663cd,43,55),(0x1ed592e,43,58),(0x469a3953,45,46),(0x15ab06a0,45,51),(0x3277024d,45,53),(0x78cef0,46,53),(0xac39a5,47,52),(0x2a229fb,47,53),(0xa79bb7d,47,57),(0x4d19778a,50,52),(0x743aa978,50,60),(0x10446c94,51,56),(0x1d372da6,51,58),(0x19f8b80,51,60),(0x38dc0545,52,53),(0x11a3bcdd,52,57),(0x95aeb2fa,52,58),(0xa925ff86,52,60),(0x266ff4bb,53,53),(0x1e475a08,53,57),(0x3ba083e5,53,58),(0x7272254,55,56),(0x21756718,56,60),(0x226b053,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x31904,![32,7,19,-8,-37,19,-26,9,12,-40,-37,17,13]),(0x1d4a4,![6,-9,-13,-32,-20,11,27,25,22,-15,10,-34,-40]),(0xd9f38,![39,6,23,7,-40,-3,0,2,20,-4,-21,-28,-5]),(0x1bf204,![4,-1,-16,13,-8,12,-21,21,-4,-40,2,7,14]),(0x19a867,![6,18,3,27,12,-14,-4,-3,-8,15,-20,6,40]),(0x3a2a1,![1,-2,-40,-11,-5,9,25,26,-3,15,-23,-16,5]),(0x422f8,![34,23,-13,-21,-16,-40,3,14,-23,5,24,29,-7]),(0x3627c,![2,2,-7,-40,-20,18,-18,36,35,-24,-30,6,-32]),(0x74411,![30,18,26,31,-29,-24,6,15,16,-21,-3,-40,4]),(0x112871,![3,-2,10,11,0,14,-22,-3,-12,-40,4,21,18]),(0x10b972,![15,25,-1,5,40,8,-33,-9,-5,8,-25,-22,-6])]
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
theorem conclusion : AffineWireTree.Solves t3839 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3839

namespace W113Vega13.C08.N3845
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3845
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3845.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xf96a5e99eac00030d9dda,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013602]⟩,⟨2,0x12bbad5dbc6bd1e945019c,0x101201010001,[.raw 2 0x377ddfd 23 0x12d02053e05340532053105270a240219061402101913]⟩,⟨2,0x30ebb48ce4aa5d07877098,0x120101010001,[.raw 2 0x37dddfd 12 0x13e0131012d060139020304]⟩,⟨2,0x19dcc21d42f424a769af2,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020139020304]⟩,⟨2,0xa2ad57cfb071eae4f80b4,0x110001020011,[.raw 2 0x35fdff5 26 0x13e02012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0x47bc59bda80524d48a4ac,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x92c3c06a9d7d8280a2218,0x110021001011,[.raw 2 0x35fdf75 19 0x13302053e0a390a2d14240a230818020e0f0f]⟩,⟨2,0xef9da762e24b9e8aacb84,0x110012001011,[.raw 2 0x35f7f75 10 0x1330201390134012d06]⟩,⟨2,0x6bb3c468a011a32570d04,0x1101021010011,[.raw 2 0x177ddf5 8 0x13b020b04013602]⟩,⟨2,0x1255029170ab5a3163f89e,0x110201000111,[.raw 2 0x35fdfd5 10 0x13802013d0131012d06]⟩,⟨2,0x2cab060c56aab4f809b2c,0x10120101100,[.raw 2 0x3ddf75f 8 0x13602013b020b04]⟩,⟨2,0x9187bebc35f047301b6de,0x10110201100,[.raw 2 0x3dd7f5f 23 0x13602053e053d053a0535052d1e230613040e0a0c1913]⟩,⟨2,0x1d16114fb41c0f78a5f94,0x110101001112,[.raw 2 0x35ddf57 10 0x138020304013c022204]⟩,⟨2,0x700ca759eae5e74faca9c,0x111012000011,[.raw 2 0x3577ff5 6 0x13002013402]⟩,⟨2,0xd8f5f34d07d5603050020,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0x92da278f08655af2f76a,0x112011000001,[.raw 2 0x35f5ffd 8 0x137020135020c04]⟩,⟨2,0xd14125dca00ad0daf80a,0x1010010121110,[.raw 2 0x1df7757 21 0x193e193d193919341932012b192701263211012d02]⟩,⟨2,0x29f6d9b5c87fe1f975ea0,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13b020136020b04]⟩,⟨2,0x2f2938b373b764ae5e422,0x1001010110002,[.raw 2 0x1f775ff 10 0x13c0222040138020304]⟩,⟨2,0x5389749425064a7b5f092,0x1001010111002,[.raw 2 0x1f7757f 31 0x233d0a3c233a19370f360a2d012b1e231e2202190a180e1602124b1b013802]⟩,⟨2,0x7dc840927ae0fe78fb542,0x1001210111000,[.raw 2 0x1f7757f 10 0x13d0131012d06013802]⟩,⟨2,0xadbc01afb2ab65d78d5dc,0x11010020111,[.raw 2 0x3d77fd5 18 0x13e013c0139013601350132012d0e012f02]⟩,⟨2,0x3e4a06fe2f5ce6cf03a82,0x1100101121000,[.raw 2 0x17dd77f 18 0x12f02013e013c0139013601350132012d0e]⟩,⟨2,0x2e5805fd73a3ef85c0d42,0x111010200011,[.raw 2 0x3577ff5 8 0x130022204013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3845.length) := [(0x19439d13f3b47039414880,11,43),(0x1e8538e1b734edbf74610,14,14),(0x1096daa68dd6151645f004,14,22),(0x15345f4b45573de259a108,14,25),(0x3c7134e611460c47227c2,14,53),(0x2fb0cd3be94af5815b859e,14,56),(0x44b8f5075c2c4efab5d1c,15,58),(0x703cf4526753819ae00c4,16,16),(0x39d4bed1da8e51287a0f90,16,51),(0x1efe29d7f0a5754d616940,16,52),(0x3aac467c960b6327f65902,16,56),(0x6cbbfcce3c054d312a0ec,17,18),(0xdd863e3573a62632867f4,17,19),(0x15612efad428d7611efcc,17,22),(0x1da7d03ac1d5b8b737cf4,17,29),(0xe625438137e777ae2068,17,43),(0xc2857b1269b83a1c31652,17,53),(0x4884063e4338daf37ff28c,17,58),(0x724c128d3f6f9b49fe0b90,18,35),(0x10d85025f0b4ee6a211594,18,61),(0x595a669fa5f48f5cdddac,18,62),(0x3029cd610aa30f52126c76,19,62),(0x123ff25cafbb99a89de9d4,20,60),(0x330248525c8bb93d109dda,22,60),(0x131518d630a313c971b872,23,55),(0x1037614e471b0fe77a3fe6,23,61),(0x3f999ddaaca8a08bb328,25,25),(0x514175782dc50493ecad1e,25,45),(0x97aa0d7859085b3cbbb0,25,55),(0xab71161b88adc0afa9ac0,25,60),(0x77bb6ecfdc8d67432c7e6,25,61),(0x4cd99d2aaca122a7291c00,26,35),(0x359123e9d7a16c441ab7a8,27,45),(0xf3947febfb2e0e505c1da,27,53),(0x6f0af26efb19654da0bde,27,62),(0x15cb1828b6599f14cacee,28,62),(0x93a11f44600bae72dd4b2,29,45),(0x4c147dd2291dd708ba9182,29,60),(0x13ba208bf9d8aa924f4c12,30,51),(0xf524699a1691335011aaa,30,62),(0x2e81bb4c0191cae018f54c,31,35),(0x2c7603868c186c44d111f0,31,55),(0xe83fb47b0291a94e347ea,31,62),(0x26075efc318b60a313fe68,33,45),(0x81d36246ab23be0cc50ff2,33,62),(0x57816ea36b0bda24358de,35,42),(0xa7e76501e32cd56329df2,35,43),(0x604041a6146d210f48993,38,45),(0x51e51ed641950ebd7c7fd,38,58),(0x5457868b92d2deb6bc455,40,62),(0x3777faa584f64d2eb9604,42,53),(0x66d863b58c637436e36a5,42,57),(0xaaa6af1800dd446cd9dd,42,61),(0xd9c022c221fa5c288638b,42,62),(0x2fd59004e9abdc0e98a8,43,45),(0x10ee943edf7cfd409dc62,43,50),(0x6ce02ed62c2dac5068747,43,58),(0x739b3a3e5d24a3c627e93,43,60),(0x912c51b3e8b3d9c0301c9,43,62),(0x244b7c9bb81f0623eb937,45,53),(0x8dcc0307f15db84c892e94,48,51),(0x4a4a0c60cc2abe457b2446,50,50),(0x2c2c2f5e9e2636a7d70eb4,51,55),(0x1e5c53876fb40d47caf729,51,61),(0x2775a45489a20c7f3985a3,52,57),(0xa5ba13203404897c665bcb,53,56),(0x7616b3933a5d86ed02fe60,54,54),(0x10009feb189f7d8860ba1d,55,61)]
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
theorem conclusion : AffineWireTree.Solves t3845 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3845

namespace W113Vega13.C08.N3848
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3848
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3848.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0xb375304812951f2639c92c7e,0x1121001010011,[.raw 2 0x177ddf5 10 0x13a0139012e06013602]⟩,⟨2,0x44cc539ee18be70ea85665800,0x11012000011,[.raw 2 0x3d77ff5 23 0x140020f3f0f381434232f012b021e0a110810080e3c13]⟩,⟨2,0x4faaba451ea46a3d3f4461250,0x1100120111100,[.raw 2 0x17df55f 25 0xf3f0f3c052f0a2d012b0a24021e06111210020e1e15014002]⟩,⟨2,0xf946533b03a4734ef85ecb6d,0x100102111100,[.raw 2 0x37df55f 14 0x13f0138012f060140013a013906]⟩,⟨2,0xbdde8332b0e5e3ba8193e2d,0x1100102111100,[.raw 2 0x17df55f 23 0xf3f0f381434232f012b021e0a110810080e3c13014002]⟩,⟨2,0x12363f2fc3d18c65d623f5fcc,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013e02]⟩,⟨2,0x71214a612ad1a813736b275e,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013e02]⟩,⟨2,0x3033e7fa58c4e8ada8d4e158d,0x101201010001,[.raw 2 0x377ddfd 21 0x12d02194019340531012b022102190c1416103c11]⟩,⟨2,0x1d93a2b0c380780fa29e2788d,0x1101201010001,[.raw 2 0x177ddfd 10 0x13a0139012d06012702]⟩,⟨2,0xda4d52f88c89c4490f9639f2,0x10110201100,[.raw 2 0x3dd7f5f 16 0x13602013d013a01390138012d02230c]⟩,⟨2,0x2f05354a867f7db8c4076b1c8,0x1110010001112,[.raw 2 0x15f7f57 12 0x1320201400134012d022208]⟩,⟨2,0x1165f14c4222167fa0d4182b2,0x101101010002,[.raw 2 0x375ddff 25 0x12d020f40143405330f32012b1e241e23101602150a103c15]⟩,⟨2,0x33e06f38eb77b494bf8c16256,0x10210101110,[.raw 2 0x3df7757 10 0x12702013a0139012d06]⟩,⟨2,0x3450e839541740a1a9d3ebf5c,0x110101020011,[.raw 2 0x35ddff5 12 0x12e022404013f013a013906]⟩,⟨2,0x1ccb033b66f1666af8ffed9b6,0x1101021010011,[.raw 2 0x177ddf5 8 0x13b020b04013602]⟩,⟨2,0x3c05a7071bd5cf2cce2b8c74,0x1001010121100,[.raw 2 0x1f7775f 12 0x13f013a013906012e022404]⟩,⟨2,0x1dc3295783c76c15dd23df1e,0x110012001011,[.raw 2 0x35f7f75 10 0x1330201390134012d06]⟩,⟨2,0x1637d3916475025dd99c19b6a,0x1010010101112,[.raw 2 0x1df7757 25 0xf40143405330f32012b1e241e23101602150a103c15012d02]⟩,⟨2,0x127d3bfc9bb9340073c3f5b1c,0x1100101211000,[.raw 2 0x17ddd7f 33 0x12f0201c84001c83f01e13901c8387d377d350e2b092a039022321e5a16058a17]⟩,⟨2,0x118fec229438f934a9819b0d4,0x1001021010011,[.raw 2 0x1f7ddf5 21 0x13b02053f05370f3605320f2d0a23022008101911]⟩,⟨2,0x5ad8b8266dfd2d1f89966894,0x110021001011,[.raw 2 0x35fdf75 29 0x13302143f143c4639322d012b5a24022002190e1808110a10020e4b19]⟩,⟨2,0x5c44466a65c626a1e3403a52,0x1000120111100,[.raw 2 0x1fdf55f 21 0xf3f143c1434012b1e24021e0a1810103c11013002]⟩,⟨2,0xa1214b1884d4d0d2e265a4d6,0x1110020001111,[.raw 2 0x15fff55 16 0x132020140013f0139012f012d02240c]⟩,⟨2,0x1fc68157e77681db5b49e22ce,0x11010200111,[.raw 2 0x3d77fd5 33 0x1c84001c83f01e13901c8387d377d350e2b092a039022321e5a16058a17012f02]⟩,⟨2,0x1573fe79a3b882a33bdae0058,0x1011010200011,[.raw 2 0x1d77ff5 16 0x140013a0139022208013f0138012f06]⟩,⟨2,0xcba1726dd057f73dcc9d4230,0x1001010110002,[.raw 2 0x1f775ff 10 0x13c0222040138020304]⟩,⟨2,0x1f0843710ff20075a4bc09506,0x1001010111002,[.raw 2 0x1f7757f 40 0x323f07cf3e079d3d01963c03db37643301963202f72f442b122803f42301fa16641210b41b013802]⟩,⟨2,0x23f79c924503b62146712a568,0x1001010111200,[.raw 2 0x1f7757f 10 0x13f013a013906013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3848.length) := [(0x44888247594003ab726b9d0a,12,43),(0x1bc9f7bbc435ee691bfca6196,13,53),(0x126eb9d3a680ffa8a7c873ee4,14,35),(0xa05d2ca907531f99cd2cb6356,14,53),(0xbb779e4ba5d1de753617439e6,14,56),(0x37104ce6498c5a5f2ceed415a,14,58),(0x2dc8698ca24b98581d05a34ac,16,32),(0xb26e9bbde001ada0a52cc1cce,16,51),(0x14a6d4ae2d610c6e11df29817c,16,53),(0x4f6c8a0f2d132ed212006de22,16,54),(0x414fb634f3533753f4b645ac6,16,56),(0x1aeb40c39411fa81c2e8d9f1c,16,63),(0x3d9a550ec3a9d729dabe978e0,17,17),(0x9daa3d5ee8ba53c810558c02,17,43),(0x59220865a6c924551c771be84,17,47),(0x6a7471d85137ff0ba5b69ece6,17,58),(0x4cf168993544a0cb777fba794,17,61),(0x2c13683f3fc01e99f65e4ab98,18,60),(0x9d276affb188ed3bb6060d6fc,18,63),(0x8504480ca13377bbd1d06d98,20,43),(0x1524165b4a503aff0f4ed06ec,21,61),(0x1a9b75cc82ba223e2bf638d3dc,22,60),(0xa4046fcfa48b84c5a5b4a1394,23,35),(0x3533131696f30afc12edc5314,23,61),(0x157929d413ed702d91eca64b0,25,61),(0x808b025b032cc3115ec2dd520,25,64),(0x143b624a100dfdf5e7fd8f5f14,26,35),(0xc6943bd92a968e3a2909e19e,29,43),(0x21598ad04bc393a54f1ffa73a,29,47),(0x6d43ab8ec300667cf5304cccc,29,51),(0x528a573e34092c2b1462fb054,31,35),(0xa94d58931f85670d928e63bd8,32,51),(0x6c7e875de11ae01b906213104,33,35),(0x33c6b87986ad0f819cd70978,33,50),(0x260af4d485ec49250b13cf08c,33,56),(0x3a54ad657d10db153ab74ac88,34,43),(0xa6876065e4b3462ef3689d0,35,38),(0xe0ab945a35546e40448b61c0,35,42),(0x1b047e47dd6d2221848a44c,38,43),(0x216942699c2d7ed51b26c072,38,51),(0xbf9146bed211d9d0ba228fa4,38,53),(0x1d26f794329eb216c04771b62,38,58),(0x29dd95bdb0d9e2be430af563,38,61),(0x24190ebc829c76a206856d08,42,45),(0x139d566dc529eaabb47dba5f0,43,46),(0xbb1e7f193c4ea8db9de7b520,43,47),(0x40712261d195e755f6483566,43,50),(0x4c93fdda6c4b1c1a54c5c91b,43,55),(0x2948fa2374bee6f826f58886a,43,58),(0x687e3f461b7f624628fea50b,43,61),(0x108de768efa4fb0d670437cc23,44,45),(0x119facef543c0d88980017be5a,45,45),(0x8690738feabd76351f4d4393d,46,52),(0xcf917eefa62c5609b612b0075,46,56),(0x1b1026468aa97aa0a7665cf306,50,50),(0x188434cf6b4128dde507da17af,50,51),(0x939fd73c627b9734bb605d725,50,63),(0xc5495bf3bb60d04d82557dc92,51,55),(0x1e19ab8c2888a5f8692f4dd648,54,54),(0x8faaf1cb712a48616e98fbd85,55,63),(0x428d26c3909e3ad8df306c7d0,60,60),(0x6701aa27893d6c1b5f5c1745,62,63),(0xe2e106b268f72aa5fb0a51b6d,63,63),(0x2085411aba06fd1a5dc0cd440f,64,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t3848 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3848

namespace W113Vega13.C08.N3849
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3849
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3849.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x9bedc8f429b0e051400ee,0x10210101100,[.raw 2 0x3df775f 14 0x13602013d013a01390138012d0a]⟩,⟨2,0x6e5a890c1ce05b12b9762,0x1100100121100,[.raw 2 0x17df75f 10 0x14002013c012e012706]⟩,⟨2,0x29a7722457028f8f8a2714,0x110101020011,[.raw 2 0x35ddff5 17 0x12e0224040140013f013c01390203020b]⟩,⟨2,0xfa3b0e94748c62d83cf7c,0x10210101110,[.raw 2 0x3df7757 10 0x12702013a0139012d06]⟩,⟨2,0x360ab67e4432b1d38b2e7a,0x1010210101110,[.raw 2 0x1df7757 26 0x283932342d33022b05275a24021528141610020d019615012d02]⟩,⟨2,0x2904ec9bf75bbd517a86be,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013e02]⟩,⟨2,0x1c041ca60b234773908dca,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013e02]⟩,⟨2,0x4fa300fbe4671f0d40d28,0x20110101100,[.raw 2 0x3fd775f 10 0x13602013a0139012e06]⟩,⟨2,0x93aec96ddc2486fe75be08,0x1200100111100,[.raw 2 0x1fdf55f 6 0x14002013002]⟩,⟨2,0x202b71f124ce6558ccf02e,0x101201010001,[.raw 2 0x377ddfd 26 0x12d02283932342d33022b05275a24021528141610020d019615]⟩,⟨2,0x34235bcf6a0c94b6b785e2,0x1101021010011,[.raw 2 0x177ddf5 8 0x13b020b04013602]⟩,⟨2,0xd51f3e437d2038cd8dd5a,0x1001010121100,[.raw 2 0x1f7775f 17 0x140013f013c01390203020b012e022404]⟩,⟨2,0x1e6a2f0c91aa44e456a7a6,0x211011000011,[.raw 2 0x3d75ff5 6 0x13002014002]⟩,⟨2,0x11faad97668cbbe7b818ec,0x1100101211000,[.raw 2 0x17ddd7f 38 0x12f027d3e02f73901963801e137643602ac3501c833122b082a01c82332220a191416048d1b]⟩,⟨2,0x4ddb4b30dc395c3afd8d0,0x110101000211,[.raw 2 0x35ddff5 15 0x138020140013f013c01390203020b]⟩,⟨2,0x193724a5ce4424af238498,0x110101001112,[.raw 2 0x35ddf57 10 0x138020304013c022204]⟩,⟨2,0x280998d82b974368312a52,0x11010200111,[.raw 2 0x3d77fd5 38 0x7d3e02f73901963801e137643602ac3501c833122b082a01c82332220a191416048d1b012f02]⟩,⟨2,0x167b0308a9767dd12c514e,0x1001010111002,[.raw 2 0x1f7757f 40 0x323f07cf3e079d3d01963c03db37643301963202f72f442b122803f42301fa16641210b41b013802]⟩,⟨2,0x8127d01106abf27f92f32,0x1001010111200,[.raw 2 0x1f7757f 15 0x140013f013c01390203020b013802]⟩,⟨2,0x22d24a6cc5b0030b0e222c,0x120101011001,[.raw 2 0x37ddd7d 10 0x13a0136012e06013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3849.length) := [(0xdef1b88d49fd77b4d430c,3,43),(0xbee9a6db7e1c0d562d343e,13,51),(0x2f865ee5ab60b86d8dfa0,14,25),(0xfffd50580ec05d42448f44,14,35),(0x87ee609a74919f0fbef64c,14,56),(0x2a6cc39d8451035943a470,14,58),(0x119cb3e8f57f9c428c5a00c,16,35),(0x662fcb687cb313c18fd3dc,16,51),(0x45262908ad53f994ee4ea0,16,52),(0x2986b611cf66b854f0c73c,16,53),(0x3f26524519cd755097583e,16,56),(0x2063c6d1022d6209165ed4,17,25),(0xe2ed004f4ddccfb5eecac6,18,52),(0x41083c597d1daec40e7b5c,18,60),(0x461137820c8bb6894bd56e,18,63),(0x23001b4ada1cf525c091d6,19,52),(0xa8367fe545aca126bd8fa0,19,63),(0x571c490df02b9e7a4600a,22,43),(0x13ac497c33cef52817019c,22,60),(0xc3ed305c0d851f3c5f06dc,25,35),(0x3acee2a3bb15a83a2f06b4,25,60),(0x99e9eb31da15ddb900bcac,27,51),(0x16302800679caff6ae69e2,28,51),(0x118f056283123246cc12c4,29,29),(0x3a9e7db0d0a44d4201c6a,29,43),(0xed700155a82b21229bea58,29,45),(0x10fabe4e9fe54bd20275450,29,51),(0x5b7ba86584187a0019c016,29,53),(0x2467d41bd5f63b2a8a8f4c,30,51),(0x1858f1fb66e4c2e1aba83a,30,53),(0x6434717b7a44adb0795a34,31,35),(0x265bed3158e797c0c57f72,31,51),(0xf2dfe38baaf1be79e3786e,32,45),(0x192866b78fd6b665f8dd1a,32,53),(0x78e6e5bfde323c450d8dfa,32,58),(0x1ab1b48fe91eaa5db07456,33,51),(0x1f0880c7773e524052d188,34,43),(0x283e25e2454a035b74ed1e,35,43),(0x16851da1576c385b5064dc8,35,58),(0x298ab48e9d161117184e206,35,64),(0x121fc03856f0bd73db0135,38,51),(0x1003f8c48e4ba51c5fa93,42,52),(0xd3dfbc0e587d2057c191e,42,53),(0x2f52c07ff12f8744774c1,42,56),(0x9d131d2c9a6bb8dca7414,43,46),(0x9d6355081adcfabe9dca6,43,47),(0x11c575e05431b69a968bed,43,55),(0x1444923b860aa77ac1752c,43,58),(0x84012130e32cfcc70e302,43,61),(0xaa387b6c6e9c4b78b6d35e,45,45),(0x1e1bb0f2f4fa7d7f6f2e43f,45,55),(0x844ac2694ca264f014b623,45,63),(0x4dd4165306924501c93375,46,58),(0x1939d4d0b1e6abbca45143,47,47),(0x3113f8f4c5e1571491e679,47,63),(0x263dbff6aa10a4ba9914cee,47,64),(0xd9b60962d61f2c426955e5,50,50),(0x1d0ff8a8eca1a61a44dd25,50,58),(0x5697b97db629773ad3697a,51,51),(0x19da86d0f644c27f850937d,51,63),(0x115007a79d59d3e4ddbc087,52,57),(0xbfdbd966788360df8b2217,52,64),(0x17e72fd64b1830d2e018d2a,53,55),(0x68863a6299626fc131474c,53,56),(0x1bd57fe2f991bd52cefb5eb,54,54),(0x82b4b3a7ee7dbc9b7d0b43,55,60),(0xe85553363e7cb84c3cf3c0,56,56),(0x784c87620854ef6ac8757a,57,58),(0x4ec25e8504c462a05cdac6,58,61),(0x39531e674bbb80bf8cf001,58,63),(0xf495a59dfe0b11b1c62010,58,64),(0x2c6d29d9147f756452351db,62,63)]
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
theorem conclusion : AffineWireTree.Solves t3849 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3849

namespace W113Vega13.C08.N3851
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3851
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3851.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x75a5abe857c951c572f139f2,0x1101021010011,[.raw 2 0x177ddf5 8 0x13b020b04013602]⟩,⟨2,0x151d2143fa2e7241db59d97d0,0x1121001010011,[.raw 2 0x177ddf5 10 0x13a0139012e06013602]⟩,⟨2,0xead01af37c4f3546e50b9cac,0x111012000011,[.raw 2 0x3577ff5 6 0x13002013402]⟩,⟨2,0xbc7fb5b454d84c392c4df532,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13602143f323d053a1938052e142d012b6e2310130a110c0e5a17]⟩,⟨2,0x12277d9567a6a3f4f3647b656,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013e02]⟩,⟨2,0xb3a7d332da2a9b0f27a4ef56,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013e02]⟩,⟨2,0x306c1f453861f560631cefa4,0x110012001011,[.raw 2 0x35f7f75 10 0x1330201390134012d06]⟩,⟨2,0x2ebd151575e051be46a35e36,0x1101201010001,[.raw 2 0x177ddfd 10 0x13a0139012d06012702]⟩,⟨2,0xb383b50c14ed0f58fee2872a,0x1101201010011,[.raw 2 0x177ddf5 32 0x643f323d373b0a3a3735642d022b041d0218041314111610180e01aa1b013602]⟩,⟨2,0x2015bd06671bc11ae81f77948,0x1010010002111,[.raw 2 0x1df7fd5 6 0x14002012c02]⟩,⟨2,0x91d5efc148014b138e0100e6,0x1010010001112,[.raw 2 0x1df7f57 11 0x14002192c012b012a1907]⟩,⟨2,0xa66531c1d9a18579fc852908,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0x139e8d59dc39651eedc8dde12,0x1001010111002,[.raw 2 0x1f7757f 22 0x4b3e4b3d4b374b2f062b01280a1a1e1601af11013802]⟩,⟨2,0x12f61d0b739cfa2991c494e60,0x1001010110002,[.raw 2 0x1f775ff 10 0x13c0222040138020304]⟩,⟨2,0x771fe9070eef4916b6c41f4e,0x1001010101102,[.raw 2 0x1f7775f 14 0x140013e012d022308012e022404]⟩,⟨2,0x1061dfdd9e7b4d62910cd280c,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13b020136020b04]⟩,⟨2,0xb0c229c01aecbd3300a32f6e,0x10210101100,[.raw 2 0x3df775f 32 0x13602643f323d373b0a3a3735642d022b041d0218041314111610180e01aa1b]⟩,⟨2,0xf203024644f1d5cbff61e6f6,0x120101111000,[.raw 2 0x37dd57f 34 0x373f463d23372d3605331e2f0f2c012b0a232c200a1d041c01821901400139012d06]⟩,⟨2,0x1fea432a83575d5ef8b9f3ffa,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1400139012d06012c02]⟩,⟨2,0xd16b34dffe3ff941716311cc,0x110101001112,[.raw 2 0x35ddf57 10 0x138020304013c022204]⟩,⟨2,0x66bcba4c5720296ba52c2df2,0x112011000001,[.raw 2 0x35f5ffd 28 0x137022840503f283d053b28397d35022b0e1804142411021001aa17]⟩,⟨2,0xd77e8722bd8a72bd3d5a53f6,0x101201010001,[.raw 2 0x377ddfd 35 0x12d0202ac40323f193d193b193902c5343231012b0b2902f727018214018c1008b319]⟩,⟨2,0xa74be510389c6d8db65900aa,0x1000120111110,[.raw 2 0x1fdf557 10 0x13d0224020206013702]⟩,⟨2,0xb5ec0342fd54762bf1cf01a2,0x1001210111000,[.raw 2 0x1f7757f 26 0x323f643d19373236192f322d012b012828180a14019615013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3851.length) := [(0x9a9fd814e9775f1f6ed8abb0,13,53),(0x41cff807f5f6c8d808e0696e4,13,64),(0x266218bb03b8342aecd8a58c0,14,14),(0x3a417594cd8dabf0e7da83c94,14,52),(0x4d1d5202b357b1df425eabf76,14,53),(0xdf1a8d599ce7eb9ca4a1795c,14,56),(0x18744483f8e70224dd6e139be,14,64),(0x3c58b25ee9d41b9135885976c,15,35),(0xfa9532980d48a5081390ed4c,16,16),(0xeb7f73d7e59e09a25b9cc1190,16,35),(0x4454ab757a9a1d661520a3b38,16,58),(0xa449abbdd6b1da050df1fa17c,16,64),(0x3bb662be67efd848b86de304,17,43),(0x1a9a78f384d2f595f14320a10,17,47),(0x5181467867ef57a8d6210a38a,17,52),(0x1b5d4c73c6ef78d575ac2301e,17,60),(0x55c4da0530c11688ca52f5b4,18,43),(0x21c8b13f8a345db1b7da315c,18,60),(0x9e036c11deed7b923ac599cd8,18,61),(0x15e89747f9c9492be2180bab2,19,63),(0xe28dff8c6fcf707bc1e4c6a6,19,64),(0x136c2ba0c124a270a801742d2,20,63),(0x1592dfad7a586f8184ae3f7ec,20,64),(0x1e7e6d2974457d5090910415a,21,61),(0xaf2a783a0748c47ced2521108,22,60),(0x22fe145fc065e528e51be2e54,23,61),(0xa8b7852d1adec01ae8c5e412,25,55),(0x1fc5a60e7c510e7b72f705a40,25,57),(0x27bc50db30ba3a1584bf82788,25,60),(0x82529d9755704bddcf957879a,27,63),(0x20f8edde554e8d0c57a720fea,29,51),(0x1e4f7be168c892ad5f91fd822,29,52),(0x583fd5617c774e6703e3f19b4,29,56),(0x3655fa0a2b5ed50c7ef21bc98,29,60),(0x15433e16b842dbb7bb50b26a,29,63),(0x3edd27489b7b3a6c49acc2e68,30,35),(0x2d84c531dbbe6fca156d134c,30,51),(0x15cb40e0c78dcb4e7d3595e06,30,55),(0xd681340954c4d59b798fe46a,31,63),(0x16f3d52799d5ddc88ba497318,32,51),(0x609df89350b002692712d1ee,32,53),(0x5f0e72a6e120c2083df109f9c,33,64),(0x1a2c56bbbac8b1aecfe4f8ea8,35,41),(0xea44b392b48cbcaf03aee8ba,35,43),(0x10f4ecdca1b068b24a938246e,38,45),(0x10acf0488fffa3291f9a6a25,38,53),(0x10f5295e72f032e67d3b4f2a0,41,45),(0x242053231dfa48159438a418,41,51),(0x760e3f5e6a931f48bec91b0c,42,61),(0x5e68326f47ce859cc4aad204,42,63),(0x2c91b7bb1f5f7cfb6600670,43,43),(0xc0fa2975c2ef239d91ccde4,43,45),(0x863d3aae70aac443e76eb097,43,46),(0x6302d7bcf67a6972eaaf229c,43,55),(0x3705b24d880240773a7926c5,43,58),(0x19ba3e9309656b5c255ca930,43,60),(0xf849a52cec5efc45823a8265,43,63),(0xa358fdb4941329dfcc73f515,43,64),(0x1988cd280682776cfde47c6a5,46,52),(0xb96ff90d01bdac53909fa1ca1,47,58),(0x1370b9e2f4e821580554e8816,51,54),(0x106912814ae0a03d8d3a179c5f,51,55),(0x30597eb1efcb2e4af07aaf30d,52,53),(0x3a68a568a8aec0795ca61a1b8,53,57),(0x57ba2522bd6b5902d135c0e06,53,63),(0x16fa2552442709317304e73bff,54,54),(0x43a75ae526107a23fe551396d,54,55),(0x78e5c6ade0355a3219ce46a7,60,60)]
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
theorem conclusion : AffineWireTree.Solves t3851 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3851

namespace W113Vega13.C08.N3852
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3852
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3852.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x36e24,0x1121001010011,[.raw 2 0x177ddf5 10 0x13a0139012e06013602]⟩,⟨2,32963,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013e02]⟩,⟨2,14713,0x1101021010011,[.raw 2 0x177ddf5 8 0x13b020b04013602]⟩,⟨2,0x2b5eb,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,18903,0x1001120110100,[.raw 2 0x1f5f5df 30 0x19640193b0196391938062b012a01fa240182180a0f320e02c515013302]⟩,⟨2,5816,0x111012000011,[.raw 2 0x3577ff5 6 0x13002013402]⟩,⟨2,0x2cc7d,0x1001010111002,[.raw 2 0x1f7757f 22 0x4b3e4b3d4b374b2f062b01280a1a1e1601af11013802]⟩,⟨2,15559,0x110201000111,[.raw 2 0x35fdfd5 26 0x13802323f643d19373236192f322d012b012828180a14019615]⟩,⟨2,0x35cf8,0x1210010001111,[.raw 2 0x1df7f55 6 0x13202014002]⟩,⟨2,0x19d2b,0x101201010001,[.raw 2 0x377ddfd 30 0x12d022d3f2d3b233964342d332d31042b642704153e143e10040d02d919]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3852.length) := [(9030,0,0),(18171,0,1),(18450,0,2),(18076,0,3),(17836,0,4),(18228,0,5),(18015,0,6),(17984,0,7),(18415,0,8),(17860,0,9),(18191,0,10),(18466,0,11),(17886,0,12),(8947,1,1),(18127,1,2),(18173,1,3),(18091,1,4),(18349,1,5),(17954,1,6),(18555,1,7),(17904,1,8),(17867,1,9),(17836,1,10),(17883,1,11),(18707,1,12),(0x127d81,1,63),(9315,2,2),(17700,2,3),(17902,2,4),(18217,2,5),(18007,2,6),(17378,2,7),(18794,2,8),(17454,2,9),(18359,2,10),(18824,2,11),(17258,2,12),(9119,3,3),(18390,3,4),(17949,3,5),(18265,3,6),(18414,3,7),(17780,3,8),(18582,3,9),(18019,3,10),(17676,3,11),(18390,3,12),(0x24bfbc,3,47),(0x1c89e3,3,64),(9048,4,4),(18160,4,5),(18151,4,6),(18460,4,7),(17939,4,8),(18414,4,9),(18129,4,10),(17766,4,11),(18428,4,12),(8971,5,5),(18217,5,6),(17839,5,7),(18306,5,8),(18195,5,9),(18168,5,10),(18389,5,11),(17737,5,12),(9062,6,6),(18193,6,7),(17976,6,8),(18149,6,9),(18180,6,10),(17917,6,11),(18373,6,12),(9849,7,7),(17108,7,8),(19050,7,9),(17135,7,10),(17116,7,11),(19370,7,12),(9405,8,8),(17314,8,9),(18547,8,10),(18960,8,11),(17302,8,12),(9297,9,9),(17787,9,10),(17104,9,11),(19300,9,12),(9424,10,10),(18581,10,11),(17415,10,12),(9490,11,11),(17138,11,12),(8194,11,43),(9452,12,12),(0x196d67,12,52),(7688,13,43),(0x2e80d,14,60),(0x5365a,14,61),(0x12b87f,14,63),(0x4b847,15,35),(0x5c95e,16,35),(7400,16,43),(0x2ad9e,16,51),(0x45b43,16,63),(10275,17,43),(0x48fa0,17,52),(40706,18,43),(5929,19,43),(0x4c1d6,22,60),(0xa381c,22,61),(0x1ad95,24,35),(24014,24,52),(0x46669,29,35),(3164,29,43),(0x2d539,29,63),(0xe367e,32,35),(0x3ca53,32,51),(0x698a5,32,53),(0x26bfe,32,63),(0x3442e1,35,57),(0x1595b6,35,60),(0x1fd966,35,61),(0x1d66af,35,64),(0xd2d03,36,51),(0xc6e9e,36,62),(24816,43,46),(5738,43,47),(12147,43,51),(29529,43,58),(1036,43,61),(73180,43,63),(0x12272f,45,46),(0x75adf,45,52),(0xa1c45,45,60),(0x84ccd,46,53),(0x158a5f,46,60),(55697,46,63),(0x840c7,47,53),(0x4965a,50,50),(0x69aeb,50,52),(0x89d2c,50,57),(0x7a509,50,60),(0xac8f5,51,54),(0xb578f,51,55),(36196,51,57),(35554,51,63),(0x3c446,51,64),(0x50129,52,55),(0x146a80,52,58),(0xa1960,52,62),(0x34ddca,53,57),(0x1508cf,53,60),(0x7084f,53,63),(0x25b10a,53,64),(0x472a4,54,56),(0x40041,55,56),(0xd369a,55,60),(0x18b8a9,55,64),(0x1e0ba,56,56),(0x122686,57,58),(0x1a37e9,57,60),(0x879c5,57,63),(0x284ce3,58,61),(0x659e2,58,64),(20564,60,61),(0xb41ea,61,63),(0x1e09ce,63,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(457,![15,20,18,-17,-13,2,-12,28,6,-18,-40,15,3]),(875,![6,-5,-32,-15,-24,19,0,24,21,-16,10,-40,-34]),(1056,![0,40,-11,-11,4,-27,15,-3,6,38,-4,9,-36]),(556,![8,-7,25,-13,-11,6,-4,-40,29,-29,21,33,-35])]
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
theorem conclusion : AffineWireTree.Solves t3852 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3852

namespace W113Vega13.C08.N3855
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3855
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3855.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x15d0159a5f920b7161d2,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013602]⟩,⟨2,0x95e4aac8f897b37fd220,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xaab86071f65417f2fec,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13602012d0223020c020108]⟩,⟨2,0x21675185a9115fcc51cc,0x20110101100,[.raw 2 0x3fd775f 8 0x13602012e020c04]⟩,⟨2,0x213ff132eb3f8d80a670,0x10210101100,[.raw 2 0x3df775f 10 0x13602012d020c020106]⟩,⟨2,0xb66d95fdb3380cf12852,0x120101010001,[.raw 2 0x37dddfd 10 0x13e0224040139020304]⟩,⟨2,0x2e05cfc2690007e306,0x110101000201,[.raw 2 0x35ddffd 14 0x13d02013f013c01390135012f0a]⟩,⟨2,0x403fe1e458fd3638d2a6,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0xbac1e0f865a4e5799b8,0x110101001112,[.raw 2 0x35ddf57 10 0x138020304013c022204]⟩,⟨2,0x87689be5af1b4136dbe,0x1002100111110,[.raw 2 0x1fdf557 8 0x135020c04013702]⟩,⟨2,0x6996046110fa512b7fe,0x11010200111,[.raw 2 0x3d77fd5 31 0x193f283d3739193723363c352330022b012a14231e2210190c16781b012f02]⟩,⟨2,0x3ffa4f0140145d764028,0x112011000001,[.raw 2 0x35f5ffd 8 0x137020135020c04]⟩,⟨2,0x8875088fb026abf39902,0x210010001111,[.raw 2 0x3df7f55 10 0x13f020139012f012d06]⟩,⟨2,0x5a68509f00ec6bd7510,0x110010001211,[.raw 2 0x35f7f75 10 0x13f0201390134012d06]⟩,⟨2,0x5767d9582f86477ae68e,0x1001010210001,[.raw 2 0x1f77dfd 16 0x13c022204013d013901350133012f0a]⟩,⟨2,0x14d4319140979f373fba,0x1001010121110,[.raw 2 0x1f77757 16 0x13f013c01390135012f0a013e022404]⟩,⟨2,0x953778c73b9740b57b4,0x1001010111210,[.raw 2 0x1f77577 14 0x13f013c01390135012f0a013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3855.length) := [(0x161ca0c96afa7daf9cf84,1,14),(0x83096660660efc80a4e8,1,19),(0x2af6038abf965ece35c,11,43),(0xb2394564a7612cb2bc84,13,35),(0xdbc09a7c2619413694a6,13,58),(0x8827e31a0700e9ee62ec,13,61),(0x4721b1b2838659d21182,14,46),(0x43c92929fb61f399abe6,14,47),(0x13ea766d8852f6d59f5e,14,51),(0x2d7238132b73e95d2276,14,53),(0x316c22619a62aa710fa2,14,58),(0x71ffb4a12d7fe5a0af3c,14,59),(0x210224b93318d3177314,14,63),(0x91911866e7db4c6cc760,15,35),(0x6c3f65c04285355934c6,15,61),(0x1b1bd328aad51c18d22f8,16,35),(0xc4732e3b82059b954498,16,51),(0x5676fbdb04c7e6b4383e,16,52),(0x901be5f97a32437ec78e,16,61),(0x73b0f201ddfeb0df60e2,17,47),(0x15e1e800578b7a5a69cfc,17,52),(0x3d1c6fc376f457a65e60,17,53),(0x7d35d394ad771e3baa34,19,57),(0xe0c00522d41848535f04,22,35),(0x51c3e26b882adf866c6c,22,47),(0x85a62be302ad8912feac,22,57),(0x1e6edcf363da66afb2df2,22,60),(0x869bf2e3355064031b72,24,61),(0xb028e1b4825a53a68da4,25,53),(0x2a3f36d18871d5289fec,25,57),(0xee9f6bb9906cfeb42198,26,35),(0x1c50197355a81a0d4326,29,59),(0x354333b5641760ee8580,30,51),(0x136270208a8a30c36360,30,53),(0x3fcbf8185c6b5390c504,31,60),(0x4afceb4541736df8a67a,32,58),(0xbd3c2eff43b3d06112e2,32,61),(0x1a46a2438f6487044eb2c,35,35),(0x189d20cd933a93d7b634,35,41),(0x138f8a7b6dad91dd1aac,35,43),(0x6bf8e8706e42d32ea31e,35,57),(0x256f281c89bd6b40e86e,36,43),(0x23280db8b334ed966917,38,51),(0x114ea92a4e942608223a,38,53),(0xbde517d008ff069a181,42,51),(0xfe86fdd89831a81cd0,43,43),(0x25aaebed77e5f433cc72,43,45),(0x4469e675120274e82de8,43,47),(0x1a232b301579f6e4d775,43,55),(0x27ca688a4eef7c60564f,43,60),(0x45bf8a8ef5a755065b6,43,61),(0x278e69a604b3f1976705,43,63),(0xaa1a21362e6ae85cc932,44,52),(0x62c497d9ffe09fb8e959e,45,46),(0x159b4574c656412ca7a5e,45,52),(0x118fe7e62951c7b3a1bfc,45,53),(0x21c0016332a0fa9da1e3,45,59),(0x199610d1ff383009c6d5b,46,46),(0x101307df1f0c8ab8398a,46,47),(0x1ed09e7b5823c2d1a9d58,46,59),(0x366298fb6f3d5b68ac0a1,47,58),(0x18b6f05b1182b7650e576,47,61),(0x20fd0b9dde7859dc32092,47,62),(0x65ea2ae004fe738beb3e,50,58),(0xd78165752e5cc6c3d4aa,50,63),(0x3075154f8167a5f61f01f,51,54),(0xfdf444a9bc2a226cafc2,51,55),(0x6423b0be0af52544fce8,51,60),(0x127712c582b2ac9454515,51,61),(0x11320ff05b5fc63563ca5,55,60),(0x37a66bdd203ba2212125,56,57),(0x2f835d4adc1ba0ae3a407,57,58),(0x48ccb6546ca48604f95a4,57,61),(0xa8102e5d96f9feb7f1,59,59),(0x11594df590ab52ae851e8,62,62)]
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
theorem conclusion : AffineWireTree.Solves t3855 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3855

namespace W113Vega13.C08.N3856
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3856
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3856.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x5055d93799aed83e0c,0x1101201010001,[.raw 2 0x177ddfd 10 0x13f0132012d06012702]⟩,⟨2,0x819d114bf5ab15e2a,0x1121001010011,[.raw 2 0x177ddf5 10 0x13f0132012e06013602]⟩,⟨2,0x1cab6edb5b4de1e09e2,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x19b0ba7ee757df6185c,0x120101010001,[.raw 2 0x37dddfd 10 0x13e0224040139020304]⟩,⟨2,0x770dda11336340af54,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0x37ad513ff69abf4732,0x1101021010011,[.raw 2 0x177ddf5 8 0x13b020b04013602]⟩,⟨2,0x8347fba3868bb2bce8,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13b020136020b04]⟩,⟨2,0x16998b9ff2840798d4,0x110101001112,[.raw 2 0x35ddf57 10 0x138020304013c022204]⟩,⟨2,0x8a580af164d2197e94,0x112011000001,[.raw 2 0x35f5ffd 10 0x13702013f0135013206]⟩,⟨2,0xb8b3a5669c8de8d3c8,0x1002100111110,[.raw 2 0x1fdf557 10 0x13f0135013206013702]⟩,⟨2,0x9e44a00e5a7692bf6e,0x110012001111,[.raw 2 0x35f7f55 8 0x133020204013f02]⟩,⟨2,0xfb120906f2492c4e00,0x2110010001111,[.raw 2 0x35f7f55 6 0x13202013f02]⟩,⟨2,0x4c188efbddce525866,0x1001010210001,[.raw 2 0x1f77dfd 16 0x13c022204013d013901350133012f0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3856.length) := [(0x7f1f64871f93c6723a4,1,14),(0x8807e99f29b978cf98,1,19),(0x15e97136117d8bd8fa48,1,45),(0x9d201386154ca76c4e,11,43),(0x9b6b753b427099b9ba,11,52),(0x172ca718396e1bd4c72,11,58),(0xe82f23181cbdde5148,11,61),(0x209abe928adededa2b0,13,35),(0xd3df5401f1348736e,13,43),(0x6bb7661a26e508fd90,13,51),(0xd400b0a4ba6e1f850,14,14),(0x4eb016d500fc8660eb4,14,35),(0x347b64ccca6352241a6,14,46),(0x9317a2b444832d469a,14,53),(0xca2131a3307f79c244,14,59),(0x7370c22b451464cf898,16,35),(0x4ea30ab17b51cf83154,16,61),(0x665472a7c5e3c87700,17,35),(0x14800707b0431f79ee0,17,52),(0xcea018ccf31c887660,17,53),(0x218fb12cc70262bcab0,17,62),(0x6b2da7824e3e58a7268,22,35),(0x5185f7d5e7ac9142d4,22,57),(0x703325f005ac6e1836,22,59),(0x24cdc7b7363eaa6ca08,22,60),(0x31e4ef74a753abd4,24,53),(0x18dbb4ac59e6181ba32,24,61),(0x485b4f7b751e51aa1a6,25,63),(0x4f5ba684a293fff1a2,27,51),(0x228bfd0cef69179d0da,29,51),(0xea121e8da0b6da9ea,30,43),(0x231845a58ef142c47f0,30,51),(0x40611db008553055d0,30,61),(0x1c74964c8aeb8a18a14,32,35),(0x7cd94954c2808d2ea,32,43),(0x1ee3e710cdbd34b99a6,32,45),(0xbff914ee64008ff7ca,32,51),(0x152bb12bc96fa2df874,32,53),(0x4660ac3359e015d6e2c,32,58),(0x2b578f94d195a110284,32,61),(0x22f1e6779977e7b3bd0,33,35),(0x57ff4aa4cd5c3a6da38,35,46),(0x814bf98d2f6600797fe,35,47),(0x2178ee1c6a4db470c68,35,50),(0x4d9ee4ed1d4557585b,38,51),(0x93ff24978da7c6c3c,43,43),(0xc23bd3af2f6190a17,43,44),(0xad5ea09f77c11e8dd7,43,47),(0x8697f23ceddd34a453,43,48),(0xa79b32b57378c3d6f3,43,55),(0x34bd29f063ad99d2b2,43,57),(0xfffe969c8090818d9,43,63),(0xff6c708c0fc7cbed3d5,45,46),(0x39ee7606b1e660fe108,45,52),(0x102af2318c0de1e2c3c,45,59),(0x20d38b9797b5aaad458,45,63),(0xa7c6a5b486025c6cf9,47,47),(0x2ec36655d2dce489b4c,47,58),(0x26e0d3a797f009f5587,50,50),(0xa99082a69af58a8d044,50,58),(0x2b773c15eb9ce635d6e,51,54),(0x68d0c0978663e04f847,51,55),(0x958988424b12b2bfe1a,51,57),(0x4ac2290f66b9568e344,52,53),(0x20eca58240354b96cb7,53,53),(0x1ae3f6475b158bfb724,53,59),(0x79dd1e8c056ba77cc5d,53,60),(0x472b32a0184645bf1fb,55,63),(0x184b1e55c78fd922909,56,59),(0x2613ab7cab7e297db9f,57,58),(0x8996b0c28f2dc1a5d95,57,61),(0x2164bad5729a01c3afe,58,59),(0x5e442b87e52cf0ea571,58,60),(0x2fd23b9fe81b3fc731a,59,61),(0x4e57a68ec02e03889ba,60,60),(0x2ea89a47e60dcc00c1b,60,61),(0x23cf73b2359f083771c,60,62),(0x574ee640b8ff9671d1,60,63),(0x1e081e1bdff313360d3,62,62)]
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
theorem conclusion : AffineWireTree.Solves t3856 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3856

namespace W113Vega13.C08.N3858
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3858
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3858.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x1fb9e3d0e37de33547d8668,0x11012000011,[.raw 2 0x3d77ff5 27 0x13f013e0137060f3e0534142f012b0620021e0a110210080e2d13]⟩,⟨2,0xe0ebaebd9f05525bfa5cf40,0x11021000011,[.raw 2 0x3d7dff5 17 0x13f013e013706193e012b0126320b1909]⟩,⟨2,0x13926cdbbcfdb61066338e7c,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x3bc9891d868b99ee1506292,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013602]⟩,⟨2,0x98efba98a60e6172e040a7a,0x111001020011,[.raw 2 0x357dff5 11 0x12e02193e012b01261907]⟩,⟨2,0x9bcba1ba63779a437d50f7e,0x11011000012,[.raw 2 0x3d75ff7 27 0x13f013e013706053e0a3d0532012b0a22021a0412061106101913]⟩,⟨2,0xa769bdf6e46c8d6e8c84694,0x1100120111100,[.raw 2 0x17df55f 17 0x193e012b0126320b1909013f013e013706]⟩,⟨2,0x1045e54e83b068ec7e47a7e8,0x1000120111100,[.raw 2 0x1fdf55f 11 0x193e012b01261907013002]⟩,⟨2,0x1c35ca603350afce5354cb4,0x110012001011,[.raw 2 0x35f7f75 10 0x1330201390134012d06]⟩,⟨2,0x4d9143b46838333814891d8,0x110021001011,[.raw 2 0x35fdf75 15 0x13302193e1939192d012b0126190b]⟩,⟨2,0xa14c2757a9cfbe0c16d3254,0x1110010001112,[.raw 2 0x15f7f57 31 0x13202323f2d3e0f3d0f3c0f39233605340a2f462d32231e22021908123c1b]⟩,⟨2,0x53b101ccd5699ffe4c3398a,0x20110101100,[.raw 2 0x3fd775f 8 0x13602012e020c04]⟩,⟨2,0xcdc4562c3c53a64c0b42926,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13b020136020b04]⟩,⟨2,0x3b1e8c7fbc0d90b97b14bf0,0x1101021010011,[.raw 2 0x177ddf5 8 0x13b020b04013602]⟩,⟨2,0x28163d59815ab43e3700890,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0x171fd98bc7c03100ac65dcc,0x1100100111102,[.raw 2 0x17df55f 27 0x53e0a3d0532012b0a22021a0412061106101913013f013e013706]⟩,⟨2,0x1631ca5fe2e9a6a37ff26c2,0x20101111000,[.raw 2 0x3fdd57f 14 0x13f0136012f0601390132012d06]⟩,⟨2,0x2cf913ef69345c9292e7a5c,0x11012000111,[.raw 2 0x3d77fd5 14 0x13d013c0139013501330a012f02]⟩,⟨2,0x3880034bbc2aa1fd5a824dc,0x101201010001,[.raw 2 0x377ddfd 19 0x12d02053f053e0a310221021902140410140f]⟩,⟨2,0x6d74c821401664cf809b8f8,0x1010010200111,[.raw 2 0x1df7fd5 32 0x53f463e413d01963905373c33372f062b012a0a230a220a16140c7d1b012c02]⟩,⟨2,0x7619ed3a6c513c82a4b7bb4,0x1100101211000,[.raw 2 0x17ddd7f 30 0x12f02323e323d7d394b3732367d356430082b032a64230a1e1e1601fa19]⟩,⟨2,0x3bf6db6a895fe738cf5d768,0x11010200111,[.raw 2 0x3d77fd5 30 0x323e323d7d394b3732367d356430082b032a64230a1e1e1601fa19012f02]⟩,⟨2,0x11dad8edb28a10db7eec4802,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0xf814584ece98ff7cd512abc,0x1120010001111,[.raw 2 0x17f7f55 14 0x13202013f01390136012f012d0a]⟩,⟨2,0x4d3d1e9ada240bef86c639a,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020139020304]⟩,⟨2,0x96418de8d640ad6fe63ea8,0x101102010001,[.raw 2 0x375fdfd 10 0x12d0201390134013306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3858.length) := [(0x4faca1e779b3458e8e64b1c,12,43),(0xaf437e10d7e7b7fe7ad3122,13,58),(0x252b50dc5d048a464e7eadd0,13,63),(0x89892e73d613ee64bd22f38,14,14),(0x6d19ecaae4679f2376273c8,14,22),(0x2d11d65a35b3301b0624e1be,14,63),(0x4fafb190e5387de58d1abc4,15,43),(0x1c15934adeb87118d23a794e,15,62),(0x1a9a9a4f402ae3a98d2f5b88,16,32),(0x3399eb8dd1d47aba054f4490,16,50),(0x1ce226fc5b0183e16c31c70c,17,17),(0x63f5b08b740f96e4ae0b5de,17,58),(0x49270d4f3c8fcc4822b99ee,18,43),(0x12d29ef76a4c0a16e27502a,19,43),(0x157b0d9cd891af59385df1c,20,43),(0xa11c2999959f4544d8b22ba,20,62),(0x2bcee53c970821279e2bb36a,21,63),(0x252d8c136bf8064b1792b12,22,51),(0x39ac1b9d0f755994b7e39e14,22,60),(0x5321b48901d7007eae9dc64c,22,62),(0x6c51db10b6715fb3d011d40,24,24),(0x69484bd5d0fb37bc2e0e35a,24,45),(0x816a4389eabb082dbb246bc,24,53),(0x41bfce9fda794d4d7458cb40,25,63),(0x33d7d7b48f979840c9c42140,27,35),(0x23b6f38e4f371a3aa8dfa266,27,53),(0x86b53cd80b69c6c30a01fea,28,51),(0x749ec14214bfa1205403204,29,32),(0x18ce50a5cb1d640bb8c9ce,29,43),(0x742018a17044d1c72bbd412,29,45),(0x44b8efbadcbe8edf31263f30,29,61),(0x10276db3e83eb305fc855770,30,55),(0x2197a2e2d66c83a66df2c358,31,63),(0x10cddb00b8bf53c25b1ed48c,32,51),(0x9ac30c7c1df94c103a37a48,32,61),(0xe56d57fda2f0a6183c13f7e,33,50),(0x636aec3dc927d325df8f130,35,38),(0x6368af2e21c6b9433b09014,35,40),(0x4d0a9f0c82866fdc8158dfc,35,41),(0x7642ff705428cab32a99f90,35,42),(0x214811c66e6337de399730d,38,51),(0xe8727cd770b069a846156c,38,53),(0x6f36168d44df1b296c202a1,38,58),(0x60aad326373f4818f6c7600,38,62),(0x3fcbd048754fe8a1327fdb4,38,63),(0x41f799ab8e62b24a0e84c86,40,55),(0x1f15067a40602fdf7b7f09,41,43),(0x563d1263189cb405e7b9474,41,45),(0x4d79adcd612e0c95da4238f,41,53),(0x1f0a94e944acc77ce6941c4,41,61),(0x75984e05486a66a1db9a144,41,62),(0x8ae29f94bb6a47e8644266,41,63),(0x430974c2346bf81cfd0cff9,42,51),(0x37c61237726bbba0bfe2482,42,61),(0xceb960e4aba80d1f33748f7,42,62),(0xc6114216e702ce0266a572,43,47),(0x6747cddfd87c9a135319c,43,49),(0x9708333d3e9f866629f0b,43,52),(0xe528adf3156f1a8689ca45,43,57),(0xd57768ea61149cd374fb2c,43,63),(0x2dbd327453503f1a6d868c00,44,45),(0x433787ac11af25a20cabe0bc,44,53),(0x405e91b5ed7b89cbe69aab24,50,50),(0x1df32a88586b5853ccff284b,52,58),(0x6e8c4c65b1fef9bcde07ec32,54,54),(0x62661e2c7f911836031b5d3,54,55)]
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
theorem conclusion : AffineWireTree.Solves t3858 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3858

namespace W113Vega13.C08.N3860
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3860
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3860.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xae35ad282d57d60b63a2f52,0x11012000011,[.raw 2 0x3d77ff5 23 0x140020f3e0534142f012b0620021e0a110210080e2d13]⟩,⟨2,0x4a296bb188147a153be9d7a,0x111001020011,[.raw 2 0x357dff5 11 0x12e02193e012b01261907]⟩,⟨2,0x13a6f75cd41a13d3f9213b48,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x7abd350e613bf1c7f1548d0,0x1100120111100,[.raw 2 0x17df55f 25 0x463f0f3b0f35022b0c20041e0a1804110a10100d5015014002]⟩,⟨2,0x3d883f4b37eecedefc0c2c6,0x1100102111100,[.raw 2 0x17df55f 23 0xf3e0534142f012b0620021e0a110210080e2d13014002]⟩,⟨2,0x269c5fa196021834a7e6e06,0x1101201010001,[.raw 2 0x177ddfd 10 0x13a0139012d06012702]⟩,⟨2,0x4d02dd28c631d864de2d7b2,0x110201011001,[.raw 2 0x35fdd7d 14 0x13a0136012e06013e0139012d06]⟩,⟨2,0xcf00d6c53147e19c82e5a2,0x20110101100,[.raw 2 0x3fd775f 10 0x13602013a0139012e06]⟩,⟨2,0x3817edb823b86195d0c4e7a,0x10210101100,[.raw 2 0x3df775f 14 0x13602013e013a0139012e012d0a]⟩,⟨2,0x6c602bed3ab24f81bfa3ddc,0x1110010001112,[.raw 2 0x15f7f57 12 0x1320201400134012d022208]⟩,⟨2,0x11027b1db972633860c3aa68,0x1000120111100,[.raw 2 0x1fdf55f 11 0x193e012b01261907013002]⟩,⟨2,0x3f856a45320259f332f6298,0x1101021010011,[.raw 2 0x177ddf5 8 0x13b020b04013602]⟩,⟨2,0x199eca820e97fd327135cfe,0x1100100111102,[.raw 2 0x17df55f 23 0x143f053a1438032b0a220816061210110e103c13014002]⟩,⟨2,0x287de53dd4f15e9d01da16a,0x101201010001,[.raw 2 0x377ddfd 21 0x12d02194019340531012b022102190c1416103c11]⟩,⟨2,0x7147458894a32b84c72306,0x1010010101112,[.raw 2 0x1df7757 25 0x53e053d0a390a340f33052f012b0a16021506102315012d02]⟩,⟨2,0x61fc49bb04960479cb22dca,0x11012000111,[.raw 2 0x3d77fd5 8 0x140020204012f02]⟩,⟨2,0xc92f9bf50efaec4359da134,0x11010200111,[.raw 2 0x3d77fd5 29 0x323e7d39323801af377d35082b032a322764230a1e1e1601fa17012f02]⟩,⟨2,0x4976c742bece26f74e87258,0x1010210101110,[.raw 2 0x1df7757 21 0x194019340531012b022102190c1416103c11012d02]⟩,⟨2,0x1f3c3a69aa90c07bc9fb9d8,0x10210101110,[.raw 2 0x3df7757 10 0x12702013a0139012d06]⟩,⟨2,0x4efa4cd1f9f066fefeb2d98,0x1010010200111,[.raw 2 0x1df7fd5 23 0xa400a3e0a3d0a3a1439012b1423021506101913012c02]⟩,⟨2,0x13cfbcaabe73f7370fe79ae,0x101101211000,[.raw 2 0x375dd7f 23 0x12c020a400a3e0a3d0a3a1439012b1423021506101913]⟩,⟨2,0xd3e50ecd3643a33cff5cdc,0x1110010200101,[.raw 2 0x15f7fdd 41 0x2c53f02c53d04a63901fa3701c83201fa2f1b2b042a03280390230a163210058a1901400135012f06]⟩,⟨2,0x15c4c4ecaad83978061dd1e,0x1001010110002,[.raw 2 0x1f775ff 10 0x13c0222040138020304]⟩,⟨2,0x154fc498629d8398912b60a,0x1001010111002,[.raw 2 0x1f7757f 10 0x13c0222020306013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3860.length) := [(0x3910efd3aecc1cbd463cfffc,13,35),(0x7dfdb981a914a3697baf24c,14,14),(0x9b38a549b66810b6bdc4020,14,22),(0x993f952c9427b8a0d495c5c,14,35),(0x1122b690f108f6970c1aa04,14,43),(0x17ea865a20ad2e9af36c9072,14,46),(0x107e80dcd62d6402cc904e8,15,43),(0x466af76b0b7650565d7ff6e,15,51),(0x267fc972e5c96b2a9cc83516,15,62),(0x1045ff141036e39340a4d2d0,16,32),(0x13588ae890b439dc88ee9c2,16,43),(0x2270e32b882c407fa0a4d4fc,16,51),(0x2c47e81094c3d3d44ffd6210,16,61),(0x125ed581b5439a4093d1c3e0,16,63),(0x5bc09f613c5ee7a9c2dc8c8,17,17),(0x362e972810fc04b0aaa0c8e2,17,47),(0x22159dfcfde77a72c19f9d2,17,58),(0xe48f28a517025e6e0ec130,18,43),(0x104b5bf35735d6a88b82c5fc,18,60),(0x1361caa1e925e675a74ac1e6,19,53),(0x46f284bd580835db9210fc0,20,35),(0x6aa88e56efc9851fc49fb08,22,35),(0x10c8c31baec1dc0c6045260,22,43),(0x24b0a4e260d0a7f2f48c41ec,22,51),(0xe38eb1f3c36d2b31df884c0,22,60),(0x5485d8ab337a108fd635fa48,22,62),(0xd3094b8469301feb6f8c58a,24,44),(0x6ac4e89ef1f54a1ebb3d46a,24,45),(0xdefded48b578b29dec31d20,26,46),(0x72ed900f81e2956abf7e5c6,26,50),(0xdfa00af98ab3821e45b6b86,26,53),(0xee931fc9efb0a402f2f35d4,27,51),(0x189576ed6fac19cfd90c98c4,27,53),(0x23c8fcba68095d960f97690,29,43),(0x1614dcbdf6712b7cae7d3948,29,51),(0x2fbe6b6a3d48ea6f8efa87a,29,61),(0xc00e2f324006fd2706b2e2,31,51),(0x126d482ca3127d4b92a50b4,32,43),(0x1c1a8a0c35be8eb3b69b9ca4,32,61),(0x153b9280fc547f3658d54388,33,50),(0x6a57ad1928b1e317743308c,35,40),(0x1e89d9360635a189b414316,35,42),(0x3aa1a706d21d8dd67111793,38,51),(0x12bbd2e4b25d0da167238dd,38,58),(0x32a84b64683507277d12a15,38,62),(0x662610738228f6197a6922,40,43),(0x5d7ba40fb84edf64ab9a28,40,62),(0x22dcd36c9a6f9442568f6e4,40,64),(0x6c95df571483ccbc2fb06,41,43),(0x1df92d509826201ec015c55,41,53),(0x111be91264c55b0783856d2,41,61),(0x2bfb896055a46f91a829e46,41,62),(0x103ada7b9893141c97cd28,42,43),(0x15284e60c77ecb2355e61e2,42,61),(0x25c372544fbace15544d525,42,62),(0x4d549c8e25d6d3c77f29c28,42,64),(0xbc3da3030e183f53991ca,43,43),(0x164fb972b82c8ea701b2ca2,43,58),(0x212461ebe9969ccbd6b0e085,44,44),(0x4493d5d036ffdf52abe68ee8,44,45),(0x16dc18bf9207054ece29a299,50,51),(0x15bedcc968cf210e6ad6d72d,51,55),(0x1e69d1647e59f0960e75fb4a,52,57),(0x2f9b6498beafd947223ea11,53,63),(0x29385a406489372564f73e42,54,54),(0x1410892fe6f7bc7ad7cb3fc5,55,64),(0xf0fef4eeebb11e68cda4c7a,56,56),(0x3c4f6ae7fbf420bb3d75ad36,64,64)]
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
theorem conclusion : AffineWireTree.Solves t3860 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3860

namespace W113Vega13.C08.N3861
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3861
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3861.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x3c8db41262400070e1a8b76,0x1100100111200,[.raw 2 0x17df57f 14 0x14002013d013c0139013501330a]⟩,⟨2,0x1a75d998dba577ea4a7a0b4,0x1101201010001,[.raw 2 0x177ddfd 10 0x13a0139012d06012702]⟩,⟨2,0x733ec727482cfea58c620ac,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x7c6933fa1afbe39d10ae18,0x10210101100,[.raw 2 0x3df775f 14 0x13602013e013a0139012e012d0a]⟩,⟨2,0x53859cfb1caf7c55c6a8a18,0x1200100111100,[.raw 2 0x1fdf55f 6 0x14002013002]⟩,⟨2,0xbb3cd9cb95ec63b609ec70,0x11011000211,[.raw 2 0x3d75ff5 14 0x13d013c0139013501330a014002]⟩,⟨2,0x37351e1138633e833625100,0x1010210101110,[.raw 2 0x1df7757 30 0x53b283932342d330531022b05275024021d021526141810019619012d02]⟩,⟨2,0xa1bea363b146de743bd7bc,0x1012010101110,[.raw 2 0x1df7757 8 0x139020304012d02]⟩,⟨2,0x12ccddafaab4c394720bacc,0x211011000011,[.raw 2 0x3d75ff5 6 0x13002014002]⟩,⟨2,0x1f7605e3c4c628537b180fa,0x10110201100,[.raw 2 0x3dd7f5f 16 0x13602013e013a0139012e012d02230c]⟩,⟨2,0x4b185a0890b99dac47d4b6a,0x110201011001,[.raw 2 0x35fdd7d 14 0x13a0136012e06013e0139012d06]⟩,⟨2,0xd6e9cae61c581b819fcd8c,0x101201010001,[.raw 2 0x377ddfd 30 0x12d02053b283932342d330531022b05275024021d021526141810019619]⟩,⟨2,0x1ab44638844464fbd839a0e,0x1000120111100,[.raw 2 0x1fdf55f 11 0x193e012b01261907013002]⟩,⟨2,0x8e0ded8d7287f1448be1dc,0x11011020011,[.raw 2 0x3d75ff5 10 0x13c012e012706014002]⟩,⟨2,0xa39680ab392bd45d5cea5c,0x110101001112,[.raw 2 0x35ddf57 10 0x138020304013c022204]⟩,⟨2,0x33dc7ce300b03c45f1a3234,0x11012000111,[.raw 2 0x3d77fd5 14 0x13d013c0139013501330a012f02]⟩,⟨2,0x8a3e13770a3e565b7cd84e,0x110021001011,[.raw 2 0x35fdf75 15 0x13302193e1939192d012b0126190b]⟩,⟨2,0x1aaefdae2d874282f56fbfa,0x1010010200111,[.raw 2 0x1df7fd5 30 0x7d3e01963d193a02c5397d33642f0b2b012a32220a19141601fa17012c02]⟩,⟨2,0x1f0174d140d889a021da456,0x1001010210001,[.raw 2 0x1f77dfd 16 0x13c022204013d013901350133012f0a]⟩,⟨2,0xf1bad1992b58e228eaea42,0x1001010111002,[.raw 2 0x1f7757f 10 0x13c0222020306013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3861.length) := [(0x8b070cae6749951515eb0b0,13,35),(0x7418f962eb5058de945ac8,13,43),(0x807c8a04ecc8328fbb6879a,13,51),(0x48d9b96c41e561cbfa947fe,13,53),(0x3e3fe825d3f8e86fcf1fd6c,14,14),(0x564d3184c4874dd5104e894,14,46),(0xdc6d99616e7fffef46794,14,51),(0x4d1c92c037509ca3c556de8,15,35),(0x6bc51f3d2ac32dc82238d0e,15,62),(0xff90b60d33b98e0575ccde,16,43),(0x122864a7cbd85d754c4348d8,16,51),(0x2b5b7cd72af3fc86f836112,16,62),(0x34df9a24494238b76cb6110,17,35),(0x557200748d2b7ae0d776bb0,18,35),(0x1462552f7a7136a49c4886a,18,60),(0x173c0877b6aef54d7d4c5a6,19,53),(0x140f78a72769da3efeaf2828,19,60),(0xc218a8ed2131e347252a4f4,20,51),(0x47d34d0a83a46bd22b820ec,22,35),(0x90c3966fc082edaf9ed442,22,43),(0xf8fb5f582437727348afc72,22,52),(0xb5839faef9450b6ee5eccd6,22,60),(0x4a5d01a88e34307dd66aee4,22,62),(0x4492908dac00d25effc0aa8,24,51),(0x3944cc1c0a29b005b593634,25,60),(0x466c68eeb72a302dd593da4,26,35),(0x7cc8d7fde0b0c168229b85e,26,53),(0x15c73439b243693e0bf34c18,27,51),(0x4a6e548908614bedb13e7fc,27,53),(0x2be4111710a5fbc08fc60a4,29,53),(0x279c9e994cdfe5053816e90,29,55),(0x42505a6f9140904a9f885c4,29,60),(0x1e2fc231de44e13cc522c48,29,61),(0x42093e3142054d7312a4d9c,30,61),(0x8b5153ea2dd90c242a41f10,32,45),(0x2af606170ee5decec04f3d0,32,61),(0xc9ccd6bbff3a664d88a2748,32,62),(0x9a500dde492ac839f2ce268,33,35),(0x10cdcf0849112e583530b62,34,43),(0xad9b43d868e78ce491d152,35,40),(0x1012b41483e86b0faba9c7c,35,41),(0x1c0b2034af04962f8bfd1d,38,62),(0xb880dbdd0e64b01ca0d27cb,39,61),(0xeea29bd7b0a40d733e5e0b,40,51),(0x2c6356742bc2daa3f14228,40,53),(0x84a33be0ec78dcc229a4,41,43),(0x18445b5a3a39049226c0f61,41,53),(0x1acc4bfc8ee57d0b4577f8f,41,61),(0x4a753f76abf70dc58eb6a1,42,60),(0x997c0a9c525574f7572daf,42,62),(0xf7a988e64cb3f645210d0,43,43),(0x1b8234011c562c4db18aa05,43,47),(0x28b96c050ad904a3bfbeb6,43,51),(0x2e6de88610aeb16f6519bef,43,55),(0x22c7b1de953c98328e32ce9,43,58),(0x484f6539596d1faf32ce0c4f,45,53),(0x4282077b57ba68e519acbc8,45,55),(0x67eddffaa1947cecb98ce45,45,60),(0x21353b80f78c25b7c4e110da,47,47),(0xfeffcc357cab4f23e8a07b0,47,64),(0x904ef295c6f302b3e1a6662,48,53),(0x77c7dadb2f467ded7e4e872,50,50),(0x74ac4efa3b8e08158c7e47c,52,64),(0xc1e62e02fa4b896480d30a3,53,55),(0xb1d2f997c3539f20a3f914c,54,54),(0x9384adfca4af015c4bbd758,54,55),(0x16ec1a4bd719ca4b665a0cfa,55,55),(0x237c552316ba868204f39896,55,60),(0x27881ca923637756f467da4,56,61),(0x48e5896b181e663f7949c41,57,61),(0x4801c06be2a84752ac943d28,57,62),(0x130b66b475b7cd8fa5c75b3c,61,61)]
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
theorem conclusion : AffineWireTree.Solves t3861 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3861

namespace W113Vega13.C08.N3864
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3864
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3864.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xc8f10eedc9d331112d78,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013602]⟩,⟨2,0x119f3c5036b76192fb300,0x111012000011,[.raw 2 0x3577ff5 6 0x13002013402]⟩,⟨2,0x439589100e7c8e766250,0x20110101100,[.raw 2 0x3fd775f 8 0x13602012e020c04]⟩,⟨2,0x11ed49eaa03f5b2201578,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13602013c013b012d0223020c0a]⟩,⟨2,0x672f67f88de2f9b1ba50,0x110012001011,[.raw 2 0x35f7f75 10 0x1330201390134012d06]⟩,⟨2,0x3a90eb104d9f446fb588,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1bd8ca8988d6df681078,0x1010010001112,[.raw 2 0x1df7f57 11 0x13e02192c012b012a1907]⟩,⟨2,0x3c00582addf7a3632cb0,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13e02012c02]⟩,⟨2,0x38f76d6d73cd58007c48,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0x662a8b8da31eb63017f0,0x101201010001,[.raw 2 0x377ddfd 25 0x12d021e3e053d1e34053101291e270a2402190e1410106915]⟩,⟨2,0x15e55de8dd9d996ea7408,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13b020136020b04]⟩,⟨2,0x396e5327fd9f65f9bc60,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13e0139012d06012c02]⟩,⟨2,0xded4817bc7b179b48a68,0x2010010001111,[.raw 2 0x3df7f55 10 0x13e020139012f012d06]⟩,⟨2,0x30a377e6bc50cb5fb468,0x2100101111000,[.raw 2 0x37dd57f 10 0x12f02013e0139012d06]⟩,⟨2,0x980393c44f03fcfb8bf8,0x110101001102,[.raw 2 0x35ddf5f 16 0x13e013c01370134012d0a013b022204]⟩,⟨2,0x4c39474c05b1c8b57140,0x1001011020011,[.raw 2 0x1f75ff5 11 0x13b02193c012b01261907]⟩,⟨2,0x39cc4bc5647265d53e20,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020139020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3864.length) := [(0x64af4d5fdc1a5d555360,1,42),(0x54e5be0f624e787e24ea,12,43),(0xb067ac082591a63decd8,13,62),(0x467baae4184c4f38dd30,14,14),(0x31301b890cdaf1f4fbb2,14,43),(0x409bfed0ef6cb8dd7d98,14,52),(0x422e67fb4eddeff63f70,14,53),(0x34256ca790f69a204010,14,56),(0x31f1c40db0bb20f7eee98,14,59),(0xc796b3de54e89171b078,14,61),(0x105494608b82717bb5a28,14,62),(0x5978c38d4f3890bde41a8,15,62),(0x3ea714a52a0510dbf8f10,16,35),(0x24c20bbd7dbabdd104a98,16,47),(0x948e9a7dc1a4959a5740,16,60),(0x11612cca525bcf2335ed0,17,17),(0xd34c9bb5df9d5fe583c0,17,52),(0xccf90f3db58b94cae188,17,58),(0x2fb3a71bb34798b9f670,17,61),(0xa676d6a3bf6ff4693c8,17,62),(0x1018b3a60d2f1775a1f4,18,43),(0x106a07886162eac270848,18,59),(0x31daaa11d15fe3b3e4fa8,19,45),(0x263732f402b50dad46248,19,59),(0x2b3a5262dda9feee3a810,20,62),(0x1db2203f13bb75292a2a0,24,35),(0x509ab6c6aaa73eb22b38,24,55),(0x2c54ee578e608ad48f88,24,58),(0x511c0a8b9beb097481df0,24,61),(0x209d6941346784d0887f8,24,62),(0x143bd84334ce30d2bea20,25,25),(0xa8429632c4eb4d29caf0,25,45),(0x1aa099f4c75202e2b65b0,25,57),(0x3763f0cf658c35554060,25,60),(0x12ccc81ad24dcdc24ad90,29,35),(0xfe94ced9f1628c7453c0,29,52),(0x3261d7d3edc39f1636c80,29,62),(0xaa2898f2cce63a8abff0,30,55),(0x13f64803b253a9e804b30,30,60),(0x8374208a8e858815ed18,31,47),(0x453325f45cd698cf43430,31,61),(0x208cff271969a64e0f348,32,61),(0x2f2f1594496240d2ca1b8,35,59),(0xa5ab9ab8386fdf79a9fb0,36,60),(0x6ca1daa85e13e710d2c8,38,45),(0x9398788340ac8f4d50b1c,39,55),(0xc8f2745458e8c73f0d,40,43),(0x4f35434b8f0fa497fbe8,41,45),(0x12cc55566f3b6b639d40,41,62),(0x62abecef61ae1cc496,42,43),(0x6992a57acf29c98df5e8,42,60),(0x509606fed3607a3843e,43,43),(0x2b189b2e1eb53f58834,43,46),(0xb3542936deb569aecbd4,43,47),(0x7cf550a1b85a6bae03bb,43,55),(0x426c4cdfaf0be9b8b47c,43,57),(0x4b4dffc5e526ef4a7090,43,60),(0x10b1d047568a120cd524,43,61),(0x12200820a7c6357b95d2,43,62),(0xd5beddbaaab6e2cdad40,47,53),(0x2d9fd89f9073786b42f18,51,51),(0x5f10f4dd967b96f3162cc,51,55),(0x96abb69775c88f8fb304,52,53),(0x5879a298d25c2f2f65690,52,60),(0x42df0e711953c63e1940c,52,61),(0x6a6b4c0f4f305020a980,53,55),(0x7f2170339344a7927ed0,53,57),(0x3295aa5ff0ec7fb977e64,53,58),(0x3aa92c6a4c4297083a2c,53,61),(0x3985a9f6b34b6aa45b4d8,54,54),(0xac3df6c68651efe29ba8,54,55),(0x205422c013e61506522e4,56,56),(0xbd91716807ff6451f308,58,58),(0x3dbc943a271433e8661b4,59,61),(0x5c8c63a51bb9b2c01dabc,61,61)]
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
theorem conclusion : AffineWireTree.Solves t3864 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3864

namespace W113Vega13.C08.N3865
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3865
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3865.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x447cf,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013602]⟩,⟨2,63122,0x110012001011,[.raw 2 0x35f7f75 10 0x1330201390134012d06]⟩,⟨2,0x40a9c,0x1210010001111,[.raw 2 0x1df7f55 6 0x13202013e02]⟩,⟨2,0x2d9e8,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,8913,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13602013c013b012d0223020c0a]⟩,⟨2,70215,0x101201010001,[.raw 2 0x377ddfd 23 0x12d02053d05340532053105270a240219041404101913]⟩,⟨2,55687,0x1101001210011,[.raw 2 0x177ddf5 14 0x13c013b012d0223020c0a013602]⟩,⟨2,55293,0x1101021010011,[.raw 2 0x177ddf5 10 0x13e013b013206013602]⟩,⟨2,14528,0x112011000001,[.raw 2 0x35f5ffd 8 0x137020135020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3865.length) := [(6345,0,0),(10904,0,1),(11692,0,2),(11570,0,3),(12230,0,4),(11978,0,5),(12274,0,6),(11982,0,7),(12353,0,8),(11920,0,9),(11811,0,10),(12726,0,11),(11327,0,12),(5491,1,1),(12310,1,2),(13057,1,3),(11347,1,4),(11647,1,5),(12360,1,6),(12490,1,7),(12398,1,8),(12006,1,9),(12551,1,10),(11374,1,11),(10787,1,12),(0x40a67,1,14),(0x281c9a,1,45),(0x14506e,1,55),(7281,2,2),(10444,2,3),(10916,2,4),(12677,2,5),(11996,2,6),(11320,2,7),(12218,2,8),(11832,2,9),(11409,2,10),(13510,2,11),(12461,2,12),(7009,3,3),(12750,3,4),(11501,3,5),(11896,3,6),(11630,3,7),(10590,3,8),(11740,3,9),(12497,3,10),(11184,3,11),(14057,3,12),(6437,4,4),(11919,4,5),(12144,4,6),(11536,4,7),(11602,4,8),(12394,4,9),(12177,4,10),(11656,4,11),(12887,4,12),(5980,5,5),(11743,5,6),(12076,5,7),(12171,5,8),(12002,5,9),(11838,5,10),(11421,5,11),(11429,5,12),(5976,6,6),(11650,6,7),(11308,6,8),(11800,6,9),(11915,6,10),(12472,6,11),(12313,6,12),(6331,7,7),(12855,7,8),(11192,7,9),(11729,7,10),(11646,7,11),(11031,7,12),(6397,8,8),(11641,8,9),(11443,8,10),(11000,8,11),(11102,8,12),(6286,9,9),(11909,9,10),(11906,9,11),(11943,9,12),(6048,10,10),(11877,10,11),(12582,10,12),(6944,11,11),(11297,11,12),(24007,11,43),(6247,12,12),(0x20e36,12,43),(0x17fb3d,12,53),(0x491402,12,59),(17052,13,43),(4665,14,43),(0xb56ef,14,47),(0x2d8cd,14,53),(0x63480,14,59),(0x4cec2,14,61),(0x77d6e,16,51),(0x37f15,16,58),(0x1f293,17,58),(67943,17,61),(6719,18,43),(9641,19,43),(95967,22,47),(0x5ff9e,22,59),(0x4428a,24,35),(0x52871,24,58),(0x47a6d,24,61),(42944,26,61),(9462,29,43),(72067,30,61),(0x4eaef,32,35),(4814,32,43),(0x3b64c,32,58),(0x441848,35,36),(4854,35,38),(57475,35,43),(0x7ec29,35,47),(0x20fb70,35,57),(0xce952,35,59),(0x5e104,35,61),(0x2b063e,35,62),(0x24dbe9,36,51),(0x6fe90,36,53),(0x12c467,36,56),(719,38,53),(2013,40,43),(11761,43,55),(58960,43,58),(39913,43,60),(0x3934e,45,45),(0x11630d,45,56),(0x248364,45,59),(0xfd775,45,61),(0x12d6ef,45,62),(0x32140,47,51),(0x16be1f,47,53),(0xbe434,47,58),(0x18ffe3,50,59),(24749,51,51),(0x84aa7,51,54),(22565,51,55),(0x15fd37,51,61),(0x195183,51,62),(0xe799e,52,53),(0x2f4e6,52,58),(0x157516,53,57),(0xd50c4,53,61),(0x12bd4f,53,62),(0xbadc1,55,60),(0x18f860,55,61),(0x19f675,56,57),(0x12fa72,56,60),(0x99ed7,56,62),(0xd7dbe,57,58),(0x20d53,58,59),(0xe8908,58,62),(0x95663,59,60),(0x16208e,59,61),(0x141cab,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1774,![4,36,-6,-17,6,16,-11,-20,-4,-1,-12,12,40]),(177,![9,-10,26,-40,-10,7,3,-12,5,15,-10,34,-24]),(1744,![4,-1,-8,-22,-17,2,-7,34,31,-10,-6,-18,-40]),(3215,![16,-6,-1,11,-13,-22,19,17,-19,-19,7,40,-17]),(293,![9,0,40,-21,-4,8,-4,-4,7,-17,-12,11,9]),(2349,![17,31,0,-13,-10,-14,-8,40,-28,3,2,-21,34])]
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
theorem conclusion : AffineWireTree.Solves t3865 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3865

namespace W113Vega13.C08.N3867
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3867
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3867.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x5704e,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013602]⟩,⟨2,70609,0x1101021010011,[.raw 2 0x177ddf5 10 0x13d013b012e06013602]⟩,⟨2,17383,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1b2f3,0x10210101100,[.raw 2 0x3df775f 12 0x13602013c013b012d020c08]⟩,⟨2,89281,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,13848,0x101201010001,[.raw 2 0x377ddfd 26 0x12d02283932342d33022b05275a24021528141610020d019615]⟩,⟨2,0x1df84,0x110012001011,[.raw 2 0x35f7f75 10 0x1330201390134012d06]⟩,⟨2,94278,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,94535,0x1100101211000,[.raw 2 0x17ddd7f 15 0x12f02193e19391936012b012a190b]⟩,⟨2,29531,0x120101011001,[.raw 2 0x37ddd7d 10 0x13a0136012e06013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3867.length) := [(11378,0,0),(21653,0,1),(22344,0,2),(22504,0,3),(24500,0,4),(22241,0,5),(22492,0,6),(22139,0,7),(22478,0,8),(22019,0,9),(22461,0,10),(23352,0,11),(23152,0,12),(11240,1,1),(22693,1,2),(23307,1,3),(22451,1,4),(22460,1,5),(22827,1,6),(22694,1,7),(22737,1,8),(22536,1,9),(22832,1,10),(23109,1,11),(23539,1,12),(11349,2,2),(22904,2,3),(22404,2,4),(22642,2,5),(22610,2,6),(22635,2,7),(22761,2,8),(22541,2,9),(22555,2,10),(22870,2,11),(22994,2,12),(10802,3,3),(22204,3,4),(22742,3,5),(22564,3,6),(22093,3,7),(22777,3,8),(22957,3,9),(22867,3,10),(23358,3,11),(23022,3,12),(0x11140b,3,62),(11733,4,4),(22516,4,5),(22114,4,6),(22615,4,7),(22305,4,8),(22725,4,9),(22097,4,10),(21636,4,11),(21906,4,12),(11059,5,5),(23319,5,6),(23525,5,7),(21441,5,8),(22713,5,9),(23528,5,10),(22303,5,11),(22710,5,12),(11389,6,6),(22729,6,7),(23040,6,8),(22529,6,9),(22415,6,10),(22462,6,11),(21486,6,12),(10898,7,7),(23680,7,8),(22464,7,9),(21926,7,10),(23461,7,11),(22365,7,12),(10467,8,8),(23042,8,9),(24239,8,10),(22092,8,11),(23455,8,12),(11033,9,9),(22910,9,10),(23215,9,11),(22171,9,12),(0xa07e5,9,62),(10834,10,10),(22417,10,11),(22059,10,12),(10711,11,11),(23342,11,12),(0x11fcc3,11,52),(11317,12,12),(0x1a038,12,43),(0x2acb12,12,52),(0x2a75de,12,57),(0x44877b,12,59),(0x215800,12,62),(4984,13,43),(0xc860b,13,62),(37360,14,43),(0x19e26,14,52),(18455,15,43),(1737,17,43),(33690,17,52),(0x1d1d4,17,62),(28991,18,43),(83866,19,52),(0x703ec,22,57),(0x53bcf,24,35),(7179,24,43),(13476,25,43),(75775,25,45),(86771,25,53),(69029,25,56),(0x34437,25,57),(1509,26,43),(885,29,45),(0x35be8,29,59),(0x427c6,29,62),(0x5a837,30,56),(0x21d15,32,45),(0x93470,32,55),(0x39377,32,56),(0x366f2,32,58),(0x251f6f,35,53),(0x132d71,35,56),(0x122b49,35,59),(0x12ee8b,35,61),(0x353748,36,55),(784,38,43),(34119,38,62),(11891,40,62),(449,43,43),(28844,43,52),(84615,43,58),(0xa1838,45,45),(0x5ea9a,45,46),(0x122ca7,45,52),(0x9b521,45,56),(0x1a5727,45,57),(0xd6eb8,45,59),(0xfe92a,45,62),(0xcd5bb,47,52),(0x94be7,47,61),(0x148ba7,51,61),(0x124871,52,53),(0xd9ebe,52,57),(0x8cc95,52,59),(0xb59ae,52,61),(0x40d2a,52,62),(0x10f2bc,53,56),(0x8d5e2,53,58),(0x6b078,54,56),(0x1acf3d,55,59),(0x3088e,55,62),(0x2cb59,56,56),(0x2579c,56,59),(0xd7f33,57,58),(0x2831b,57,59),(0x14ea95,58,60),(0x96723,59,60),(0x707b6,59,62),(0x312d0,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(3,![37,20,1,3,-38,30,-11,-6,25,21,-40,-34,-12]),(2235,![9,11,7,3,0,-16,-20,-12,6,6,-4,10,40]),(30,![13,5,12,4,-11,22,-1,24,-28,-40,-31,34,7]),(1212,![18,21,8,6,-16,-8,-18,-2,34,35,-23,-40,-4]),(4824,![5,2,0,23,-12,7,-6,22,-3,-22,-1,-5,-40]),(985,![11,1,2,7,-8,-24,9,28,-40,14,24,-28,16]),(1114,![17,29,11,-40,-17,3,-9,-3,-11,4,15,16,-17])]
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
theorem conclusion : AffineWireTree.Solves t3867 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3867

namespace W113Vega13.C08.N3869
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3869
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3869.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x47f9c,0x120100111100,[.raw 2 0x37df55f 15 0x193c012b01261907013f013c013b06]⟩,⟨2,0x2865d,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013602]⟩,⟨2,40927,0x112001010011,[.raw 2 0x35fddf5 10 0x12e02013f013d013506]⟩,⟨2,34240,0x112011000001,[.raw 2 0x35f5ffd 8 0x137020135020c04]⟩,⟨2,60572,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13602013c013b012d0223020c0a]⟩,⟨2,43400,0x110012001011,[.raw 2 0x35f7f75 10 0x1330201390134012d06]⟩,⟨2,0x32731,0x110021001011,[.raw 2 0x35fdf75 29 0x13302283e1e3d373b50390f35502d022b0c20041e1a1804110a107819]⟩,⟨2,30831,0x1021011000011,[.raw 2 0x1f75ff5 15 0x13f013c013b06193c012b01261907]⟩,⟨2,65563,0x1110010001112,[.raw 2 0x15f7f57 14 0x13202013f0135012d022402230a]⟩,⟨2,57545,0x1101021010011,[.raw 2 0x177ddf5 10 0x13d013b012e06013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3869.length) := [(12791,0,0),(23225,0,1),(22370,0,2),(22181,0,3),(25349,0,4),(22756,0,5),(23003,0,6),(22795,0,7),(23128,0,8),(23384,0,9),(23077,0,10),(23188,0,11),(23320,0,12),(11877,1,1),(24025,1,2),(23593,1,3),(22839,1,4),(23088,1,5),(23250,1,6),(23266,1,7),(23358,1,8),(23655,1,9),(23444,1,10),(23595,1,11),(23733,1,12),(0xcd335,1,14),(0x1ac555,1,45),(0x10f56d,1,59),(12213,2,2),(24023,2,3),(22069,2,4),(23227,2,5),(23435,2,6),(23309,2,7),(23283,2,8),(24114,2,9),(23703,2,10),(24074,2,11),(24126,2,12),(0x90125,2,63),(12196,3,3),(22382,3,4),(23192,3,5),(23378,3,6),(23350,3,7),(23218,3,8),(24077,3,9),(23894,3,10),(24033,3,11),(23939,3,12),(12816,4,4),(23049,4,5),(23166,4,6),(22826,4,7),(22887,4,8),(23261,4,9),(23104,4,10),(23237,4,11),(23077,4,12),(12183,5,5),(23863,5,6),(23890,5,7),(23614,5,8),(22631,5,9),(23109,5,10),(22946,5,11),(22727,5,12),(11832,6,6),(23616,6,7),(23395,6,8),(23001,6,9),(23202,6,10),(23229,6,11),(23031,6,12),(11938,7,7),(23904,7,8),(22879,7,9),(23274,7,10),(22935,7,11),(22995,7,12),(12048,8,8),(22851,8,9),(23281,8,10),(22742,8,11),(23043,8,12),(12029,9,9),(23619,9,10),(23932,9,11),(23970,9,12),(11766,10,10),(23535,10,11),(23591,10,12),(12015,11,11),(23834,11,12),(35499,11,58),(11970,12,12),(0x36b92,14,51),(0x2f814,14,58),(0x4501d,14,59),(0x2107b,14,63),(35863,15,43),(0x54a30,16,60),(7637,19,43),(30481,19,45),(0x2d0e8,21,53),(1998,23,43),(5683,24,43),(0x42889,24,51),(0x2b0c0,24,53),(0x9944e,24,58),(23007,25,43),(77811,25,45),(0x22236,25,53),(71398,25,56),(0x64219,29,35),(0x69814,29,45),(87752,29,60),(1526,30,43),(83085,30,60),(20437,32,43),(0x213f0,32,45),(0x7c1dd,32,51),(0xd16c2,32,60),(0x8ea54,33,45),(0xd8183,33,60),(26175,34,43),(0xde51d,34,53),(0x127217,35,36),(72738,35,52),(0x1f5b58,35,53),(0x2755fe,35,56),(0x10d72b,35,62),(0x1a66d6,36,60),(22071,36,61),(271,41,43),(251,43,43),(23558,43,44),(12468,43,45),(61749,43,61),(0x90a03,44,53),(0x626ec,45,46),(0xf92b7,45,52),(0x879cd,45,53),(5778,45,56),(0x4e068,45,57),(0x144293,46,58),(0x83362,47,47),(0x2aeea,50,51),(0x13c292,51,55),(0x86594,52,61),(39587,53,53),(0x31da9,53,54),(0x15cc7b,53,57),(0x17148b,53,62),(0xa0a3b,53,63),(0x2b50c,54,54),(0x77dd5,54,61),(0x70c95,56,56),(0x40ff6,56,60),(0x38f3c,56,61),(0x13ad37,56,63),(0x7e062,57,58),(0x225e9,57,63),(0x155777,58,59),(0x26dbbc,59,60),(0x2118fb,60,61),(0x51e47,61,63),(0x19f608,62,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(589,![13,15,27,24,5,-40,-19,-29,-28,39,12,32,33]),(412,![15,26,37,-40,-8,32,24,-12,-26,-5,-32,17,4]),(47305,![2,3,1,-2,-2,-3,-2,1,4,0,0,-2,1]),(1341,![25,27,10,-24,-23,-26,-17,8,40,-1,-2,-22,13])]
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
theorem conclusion : AffineWireTree.Solves t3869 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3869

namespace W113Vega13.C08.N3871
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3871
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3871.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xec0fe883d6b6583a8e4611a,0x120101010001,[.raw 2 0x37dddfd 27 0x2340283e283a19370f360f2d012b0a240a20121d69150139020304]⟩,⟨2,0x4f6dafeddb9f04f0427bb58,0x1121001010011,[.raw 2 0x177ddf5 10 0x13a0139012e06013602]⟩,⟨2,0x1b6226b42c4694ecfb0e7de,0x101201010001,[.raw 2 0x377ddfd 31 0x12d020a400f3e0a3b05381e341433012b0a270a24021902161a1412105f1b]⟩,⟨2,0x490ecfc5de8db9fb3713db2,0x110001020011,[.raw 2 0x35fdff5 26 0x14002012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0x4f61bcad8f0f834368cce96,0x110012001011,[.raw 2 0x35f7f75 10 0x1330201390134012d06]⟩,⟨2,0x5ad4e07ad81374d837ab054,0x110021001011,[.raw 2 0x35fdf75 26 0x13302323f4b3e1939322d012b01260a1d14193218140e019615]⟩,⟨2,0x39a1b5d53e22904d8e0fde2,0x10110201100,[.raw 2 0x3dd7f5f 16 0x13602013c013b013a0139012d02230c]⟩,⟨2,0x1db54786a553ccd4f8d69f0,0x1100101211000,[.raw 2 0x17ddd7f 37 0x12f027d3d643c02f73901fa3803903701963602c5353233102b012a32235a19501604d81b]⟩,⟨2,0xb88ec691c7d38ab9b98960,0x1000120111100,[.raw 2 0x1fdf55f 27 0xf400a3e0f3d0a3b14340a33012b0527021e141806103c17013002]⟩,⟨2,0x17767d8252afa6b4e4572d6,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0x87a8367fbee4aa25094300,0x111021000011,[.raw 2 0x357dff5 27 0x130020f400a3e0f3d0a3b14340a33012b0527021e141806103c17]⟩,⟨2,0x54151d01b93ece729933c2,0x11010200111,[.raw 2 0x3d77fd5 37 0x7d3d643c02f73901fa3803903701963602c5353233102b012a32235a19501604d81b012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3871.length) := [(0x231b14e70951808d6d9df20,13,51),(0x971a8fa681a9cffcffed410,13,58),(0x71a7b1f3bc3a776c27bed28,14,18),(0x15c1edc6f0d44fb555aeff0,14,21),(0x494ef5a844bd658d714fca8,14,22),(0x15e9f458d4afcd54a9a10e4,14,25),(0x4fd9ceb2994eb1b7efe8a,14,42),(0x4a95e05be3e9973a5593b8,14,43),(0x7ce8cb59b3fa9fa9668d7b4,14,56),(0x1e7b81bc4fc9b6466914fda,16,51),(0x1f37f7279b8510b51f5cd5c,16,61),(0x24e8cba3019408c5680ee0,17,17),(0x15256954970a35a9e761e00,17,43),(0x2d74d903a0e0ed2a839ac22,17,52),(0x5bbc4e92d69ab5f716e60fe,17,58),(0xcba7115faa2395b851b333e,17,60),(0x142ce4eded7887ebe19316a,17,64),(0x19806a54debe482397a1de90,18,35),(0x483ff849e716fe9d838a722,18,63),(0x12ca196282826bbae5ea6d2,18,64),(0xa7459ec7f8d90efe949b60,19,52),(0x3c2d7b8d2f61200e0ddf208,21,57),(0x680eb8502cc822609dfa82c,22,35),(0xc269c2d82ac57ef813ffa90,22,55),(0xd95004a2f6bfaf27b8a481e,22,61),(0x88469ff93fbb95c9de07f0,24,43),(0x5f55584cc0ac50f85c332d6,24,58),(0x139b679ea4968cc85320204,25,25),(0x1fde56143b94fa121ddf1a8,25,30),(0x6bd84bdeacfd10a001c428,25,43),(0x105eef37cf4d36261fc0b452,25,45),(0x1ca4e71deeba76b310a0eca,25,56),(0x48f4b26c5ad4c726d48688c,25,63),(0x13c16b33fdb61bdc4e17b88,26,35),(0x762c9cf2a8d85b02274d750,26,55),(0x17ad830e1d24cc6cdc0ea80,27,45),(0x3deae2ef2e7ef970132de0e,27,56),(0x17b0f9ca534ac667048995c,28,35),(0x953ecd042753ed1b01b5e62,29,45),(0x8bf013a549b918bc64663a2,30,55),(0xad8f8b30e3f4e00353e06b0,30,61),(0x7b664c0aed01d57e07b469a,30,63),(0x1083a531ada6701ca153fc7c,30,64),(0xa845f408890af592d99d9b4,31,35),(0xab8f7e958c0d4b08615312c,31,55),(0x141b672dc2a97cc38b696e4,31,61),(0x77a5f557772528cdedc2994,31,63),(0x8f7cfc7fe9025cd3869d76c,31,64),(0x158ea72eeac06b8a65433e3a,33,64),(0x944761b5c212f8754dc25a,35,43),(0x3e97060394df755027e7f32,38,45),(0x1e34fd775faaa488e715c43,38,51),(0x12d7f3bc7b00d01f39481d6,38,52),(0xb518b19406d9a27aec9576,38,56),(0x1a949fefa451e0e7ce2ad48,38,58),(0x128ef20823d55d534f82e17,40,64),(0xc07f4d4b70aaaabde19932,41,64),(0x1fe5e7e99f67109ad0f3c10,42,52),(0x1ebc098e95e2cbf06efd127,42,53),(0x1c1193ddcc8f57f14773b8c,42,57),(0xf785fabf82b91985f71f58,42,59),(0x39059272a8067ddff05a4d4,42,64),(0x1f12a7eb32cbb704010e70,43,43),(0x22b9898d60822e93074c42,43,52),(0x4b1aec45c0db4de9f699c7,43,55),(0xf9ca0a42650cb12601a347,43,59),(0x2055aa82b70aa5fb77a744a,43,61),(0x37e774e41bd02d3b37a2b3a,43,64),(0x132e33c7e977e50f3eec3dd2,45,53),(0x3935650033c8fb3b5162a4,45,63),(0xfa678a90a7b8db929c8c85a,51,51),(0x9ad4df6323af9239db22b23,51,55),(0x21470a7d5cf43471387fe8a,51,61),(0xb5a9e9e61472e124ff207a3,52,53),(0xb6bee5f9b35c1ece1db8a64,52,57),(0x12337373a665a7c7c2a08a1,52,63),(0x2c6e5e399c70c0d89b72edda,54,54),(0x56f55a7db358e49d7c3928b,56,63),(0x167ed035f54896679309c3f,57,58),(0x1b1ea29f50a92e582d0e4a6a,58,63)]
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
theorem conclusion : AffineWireTree.Solves t3871 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3871

namespace W113Vega13.C08.N3874
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3874
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3874.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x79c33dd28a351a5435eade,0x1121001010011,[.raw 2 0x177ddf5 10 0x13a0139012e06013602]⟩,⟨2,0x1a092efd4c61ad142a11b9c,0x1000120111100,[.raw 2 0x1fdf55f 32 0x1963f01e13e193d643b7d3401af333232322f062b0126018c1803db17013002]⟩,⟨2,0xc3a799f4389970893f5dee,0x110201010001,[.raw 2 0x35fddfd 10 0x1420224040140020104]⟩,⟨2,0x11271982858a035b0446e88,0x110012001011,[.raw 2 0x35f7f75 10 0x1330201390134012d06]⟩,⟨2,0x7fb10a2f0f53deb18d9436,0x110021001011,[.raw 2 0x35fdf75 26 0x13302323f4b3e1939322d012b01260a1d14193218140e019615]⟩,⟨2,0xa1968d6463b0a9fab39da0,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x44ad497382ec94b4a912a,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02014002]⟩,⟨2,0x350996a72d0d16ebaee5cd6,0x120101010001,[.raw 2 0x37dddfd 10 0x1420224040139020304]⟩,⟨2,0x8740799636037bdfae5596,0x120011001011,[.raw 2 0x37f5f75 14 0x133020142013e013a013901350a]⟩,⟨2,0x3e5bb243aa2415d221d4ac,0x20110101100,[.raw 2 0x3fd775f 10 0x13602013a0139012e06]⟩,⟨2,0x78093a0e24c16d59c9d306,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13602013a0139012d022302010a]⟩,⟨2,0xaa67402b016f23411df6ee,0x10210101100,[.raw 2 0x3df775f 12 0x13602013a0139012d020108]⟩,⟨2,0x880e274007b3c50dc5f9b4,0x100101211100,[.raw 2 0x37ddd5f 12 0x13f01370134060141022304]⟩,⟨2,0xa6d6aba1d56f88ab13a2c6,0x1101021010011,[.raw 2 0x177ddf5 10 0x13d013b012e06013602]⟩,⟨2,0x5d493e22ff7f15ff0a823e,0x1011010200011,[.raw 2 0x1d77ff5 12 0x141022304013f0137013406]⟩,⟨2,0x417aaf25e7740f0ee4d28a,0x11010200111,[.raw 2 0x3d77fd5 37 0x7d40193c02f7397d3801e137643602ac3501c833132b092a01c8230a191416048d1b012f02]⟩,⟨2,0x2a2659d97dfda4910f5094,0x100100121110,[.raw 2 0x37df757 10 0x13f020142013b013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3874.length) := [(0x19af68c160e525a396e2c00,3,50),(0x6f0298e396beb1a6837c00,13,35),(0xd661056799d89a83c55910,14,14),(0xbfddc51515ad302686710bc,14,35),(0x2a443bc6655c1952b93d61a,14,53),(0x1559a3d99cc7d4ead968c38,14,56),(0x303f033a54080e16d1ced0c,14,58),(0x3488b0da79078152297c130,14,60),(0xe39b155e5605eed880b14e,19,59),(0x607ce3f2d75497d9eaff028,21,35),(0x15a6f31e856270e0449a8f8,22,35),(0xa28fc6fb905d123e35ecbe,22,50),(0x83f5cfd9c6b7f7b81b2bd0,22,57),(0x110de269fdfe8176752e04,24,43),(0x3b4ed5bb7dacc01039cc430,25,59),(0x3dbf88fd77f51bc181360fc,25,63),(0x549931d678268525df32478,25,66),(0x57332df8046db5105f91428,26,35),(0x271570e2e0e60abe8b3a24,28,51),(0x157719031a9cf640c128de0,29,35),(0x2231a0471ca82600facca8,30,35),(0x563842f2f0e29559e4ee00,30,51),(0xe45a760408e46c3b1e23de,30,60),(0x97617b3c756a61cdb94848,31,51),(0xb3b0cc6af3819b8c34c42,32,43),(0x12485611fa99a7a89cadece,32,45),(0x45d04c8075cdd4edea2032c,32,51),(0x10bba7248426e4e7e8715be,32,58),(0x2d5e36301b30261245cc122,32,60),(0x2b7b672e2ab0669b258384,33,35),(0x1677b91570e9afe15c64ba,35,43),(0x575c156c00aeb8abce7ceb8,35,57),(0x6ef37620818db4d00e0942,36,47),(0x4dc9d5ab76d8478d2112218,36,52),(0x728b872b61c81ecec152b,38,58),(0x1ec7efe239b2286b973ec,42,51),(0x3cc9a729a829e895e6f23,43,43),(0x45219c0a637b7fad6ca1e2,43,47),(0x93d8fd971f83b4a57b96ae,43,51),(0x1d5d907c213253e8dda0c4,43,55),(0x356f705e29db908b4ca2f4,43,59),(0x4480fdaab69ba0efdafa66,43,61),(0xb4fda67e2b8411b46203d4,43,62),(0x98f3866519434b9fdbcf62,43,63),(0x893967d7dd5f2d8ac3ea2d,43,66),(0x1b9e9395147d92e9e713588e,45,52),(0xe516698350d324f3c0c7e5d,45,57),(0x40420395112c56d18c9fbfc,45,59),(0x17997ac63f8665e24ce25c6a,45,63),(0x18f13eecd7d94e1a317a5235,45,66),(0x242c8af123839cf0d6c575b,47,47),(0xae2be5d40f082f45b097295,47,52),(0xb9b76968236c5e0ce9f2af9,47,63),(0x112babd2cc959376e84a56e,50,53),(0xb08a7a73c6efa2f774a0c32,50,58),(0xc3317ad0ffcda739a6e9a76,51,55),(0x9bfaa0b562601bbda0ffb49,51,61),(0xcf49d8e0aef5ea55304a69,52,56),(0x35af72d53be6803769275db,52,60),(0x47a9da54c9fae68332383cf,52,61),(0x95d557b781346a49f20e1b5,52,62),(0x1efeb35e2522507de5ac01,52,65),(0x45f04fbc52de769cd7996c5,56,56),(0xf53541b04468148a92dcc03,56,57),(0xad60ad49818b6e52bcb7fea,56,59),(0x589f7735f44735a044a9006,56,63),(0x7c75ca6ff0ad502e3ae0965,56,66),(0x9c83a85f3f06974f5bd8e5f,57,58),(0x113ae6ead1351ad2dd70306b,58,59),(0xbd7821f7f3512ead3f78262,58,63),(0x1d0800efeff676c2a130f33c,58,66),(0x1f7f27c7118961335eb01b5,60,61),(0x4578f35819fecdea7282c5b,60,63),(0x1e7af22fcc0e1cd7fcb5398,61,63),(0x245d703a5e5a5c79b5cfa1f,64,66)]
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
theorem conclusion : AffineWireTree.Solves t3874 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3874

namespace W113Vega13.C08.N3876
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3876
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3876.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x1a4c3b415dcfbe1333cb60d2,0x1011012000011,[.raw 2 0x1d77ff5 14 0x143013a013906013f0137013406]⟩,⟨2,0xbd913901b4246c63ac4857b8,0x11011000021,[.raw 2 0x3d75ffd 10 0x14302013f013a013906]⟩,⟨2,0x37f7dc53c3766ac2c43fd730,0x1100120111100,[.raw 2 0x17df55f 31 0x1e13f03c23d643b092b0426321f321932183211018c0f320d06a017014302]⟩,⟨2,0x1709958f5f9cbc3ad68738cc,0x100102111100,[.raw 2 0x37df55f 14 0x13f01370134060143013a013906]⟩,⟨2,0x35d49a4f5f38e180b55f6344,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x5a16219e6d17710250e47762,0x1121001010011,[.raw 2 0x177ddf5 10 0x13a0139012e06013602]⟩,⟨2,0x62a2af149ccae75f47cd0f14,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02014002]⟩,⟨2,0x20b5734a26dfe2862695fcf8,0x111001020011,[.raw 2 0x357dff5 11 0x12e021942012b01261907]⟩,⟨2,0xbbada09844a8e6151c3e63d4,0x120100111100,[.raw 2 0x37df55f 15 0x193c012b012619070143013a013906]⟩,⟨2,0x518a19a697c32c4d884547c,0x1100100111102,[.raw 2 0x17df55f 26 0x323d233c233a082b022a06211416061228111a10019615014302]⟩,⟨2,0x7ea2a9d359b9c2cc3c6ca598,0x110021001011,[.raw 2 0x35fdf75 26 0x13302323f4b3e1939322d012b01260a1d14193218140e019615]⟩,⟨2,0x1eb0f3857397772fda40c250,0x110201011001,[.raw 2 0x35fdd7d 14 0x13a0136012e0601420139012d06]⟩,⟨2,0xa88ab20cd63e278f27746ec4,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1942012b01261907013002]⟩,⟨2,0x1aecbca7df54bf73a114f5ea,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0x971613f851da435ca439c194,0x1110010001112,[.raw 2 0x15f7f57 31 0x132026e432340323e233c053923352834232f5f2d032b5a2306130812731b]⟩,⟨2,0x605876ef3d0f107c589fd864,0x11010200111,[.raw 2 0x3d77fd5 39 0x1c84301e13c01e13901e13701c83601c835112b0c2a01c8230a1b5a1a0a151e0e058a1b012f02]⟩,⟨2,0xb913da80c19dfafb7f3b742,0x11012000111,[.raw 2 0x3d77fd5 8 0x143020204012f02]⟩,⟨2,0x16db2f334318ee7607ca6dba,0x10120101100,[.raw 2 0x3ddf75f 8 0x13602013b020b04]⟩,⟨2,0x3d8ab82f6694a1f58fdeb01c,0x110101001012,[.raw 2 0x35ddf77 25 0x143013c013a060d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0xf028ddf1c7f6f0a076ec3f6,0x1011010200011,[.raw 2 0x1d77ff5 12 0x141022304013f0137013406]⟩,⟨2,0x77ae0c2f9aa966e7c099714,0x1101201010001,[.raw 2 0x177ddfd 10 0x13a0139012d06012702]⟩,⟨2,0x1ae51b951ed1951f0732d046,0x101201010001,[.raw 2 0x377ddfd 23 0x12d021443053e19340533012b022102190e1414103c13]⟩,⟨2,0x27f29abab19dfe3978465996,0x101101010002,[.raw 2 0x375ddff 29 0x12d020542053e053c05390a340f330532052f012b0a16041504102819]⟩,⟨2,0x25b9eb9837788d9e1509f6ce,0x1001011020011,[.raw 2 0x1f75ff5 11 0x13b02193c012b01261907]⟩,⟨2,0x5e2a70098dccf0450f8d0044,0x1001021010011,[.raw 2 0x1f7ddf5 25 0x13b02143f193d193c2d372d36021e021c021b021a0c0f6415]⟩,⟨2,0xb3d664e6548f4ef5a945f4,0x1100102111000,[.raw 2 0x17df57f 8 0x12f020143020204]⟩,⟨2,0x2791e42820769a1f082a3f3c,0x10210100110,[.raw 2 0x3df77d7 14 0x143013f013e060140013a012e06]⟩,⟨2,0x15bddd1b3948364ceb595c0c,0x1100101211000,[.raw 2 0x17ddd7f 39 0x12f0201c84301e13c01e13901e13701c83601c835112b0c2a01c8230a1b5a1a0a151e0e058a1b]⟩,⟨2,0x567def4bd40b6bc3c655084,0x101102010001,[.raw 2 0x375fdfd 10 0x12d0201390134013306]⟩,⟨2,0x3b19756d61070a5615626e2e,0x10010201111,[.raw 2 0x3df7f55 35 0x14431942143c193605350f33022b32230420041f021a0a16060e461b0139012f012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3876.length) := [(0xa8d7008fc671b77255bc3dd4,14,14),(0x32e48b27ea677ce7c47f608,14,18),(0x1033a29496de81458ea8de60,14,22),(0x24dc0a8a934afa025fe8658c,14,29),(0x16e7dbb2c0963697f2a0f808,14,33),(0x69b8e624fd4b3b8f5e0db214,14,51),(0x477b5a56cb929e5192b70eb8,14,58),(0x1ca38be74eb72565b602fbf3c,15,60),(0x75333b5855335a9359354718,15,66),(0x3c01f582622849e40512a976,16,43),(0x10266421747df33766a8f264c,17,19),(0x2baa7e309a2d1b1db914fe04,17,47),(0x13e8af21f78a1d8bd7b15245a,18,63),(0x181743a547a0a98ff4f50874,19,43),(0x124c415069f383b6cba347de6,20,66),(0x1030085e50f0cfbc5e03a325c,22,50),(0x468641ccd6dd664c1b16a532,22,51),(0xc6c0fa6dba1f4b5646504ae,23,43),(0x1271397381d7511c8221f5a9c,24,24),(0x1f4242f0b390b4ea40fa375e2,25,57),(0x9aaebb1721cc9fca2019ebc,26,43),(0x283fd0e471bb440ec8421b74,26,61),(0xab3f6b37510f003d18019da,28,43),(0xc6f47e9567983532c8ba496a,29,51),(0x5e6c195389769f0e6ae8cac,30,43),(0x2cef4b22afda015cd2bf5c91e,30,60),(0x5b7cf601f35921b7f961a388,31,55),(0x18045eb07f9ca1aa47dece63a,31,60),(0x1af6fdf411b9e86c2e39d350,32,32),(0x1f7f0b02dc94130db6db4130,32,43),(0x74e6f873ff1d2471915ba98,33,58),(0x53c7efa2f4163aec9e338212,35,38),(0xa9584c41deb7a47de6f3a78,35,41),(0xfa451004fa74ac9a5a4cc56,35,42),(0x3035feb5de7bcef741214cac,38,47),(0x1b3c03f22a92ce3668cc62c2,38,51),(0xe967f3bcbf936f185ed5657,38,54),(0xd905ce03ff3455a1d8cf7f1,38,55),(0x6207b61a43112296f11b7e87,38,58),(0x50067951a752115d282238fd,38,60),(0x85ff73dc494996b2ecd5482,38,61),(0xf74ab0cdfa703d9ca4713db,38,64),(0x2a9b271ddb0828a9e7ffe82,40,43),(0x43350c069539fc3b6cde33e,40,61),(0xb0306a0a32922b9231c5e37,40,63),(0x108f4a849d8e00d2518c010e,40,66),(0x43be5f2533010d7fbe6d8fe3,40,67),(0x2840ebb01cd5e4de828f410,41,43),(0x351dcf95df5bbece44181efa,41,45),(0x3ee8aabf56b67cf5a64b917,41,53),(0x1d05e7e605f158db9fd41839,41,66),(0x1d381552c8a6507baafc3c7,42,43),(0x30235701c8a2e1f8b0f12767,42,52),(0xa567ebbeab816749592a4ce,42,53),(0x5625dc4709b7b405bf19b6ba,42,60),(0xb9ca59ea397338a8a50e2f3,42,63),(0x3b603952c6f41dc9bf9f33bc,42,66),(0x8cf0e70e566050a44c7e74b0,42,67),(0x209d36e5eb6cdab9fd85566,43,43),(0x2db1ede6a2b2c19fd67092714,50,50),(0xfb4132fb75490e606738e708,54,54),(0x14a499d00ce1aa6df4b5f17c4,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 119
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3876 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3876

namespace W113Vega13.C08.N3877
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3877
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3877.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x5b38c46c0c5fd1375e158,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404014002]⟩,⟨2,0x396298471b817ba0c9f20,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02014002]⟩,⟨2,0x1c1f5afdd6befb62224e8,0x1121001010011,[.raw 2 0x177ddf5 10 0x13a0139012e06013602]⟩,⟨2,0x195ca1765e8e05e6b25b40,0x1200100111100,[.raw 2 0x1fdf55f 6 0x14302013002]⟩,⟨2,0x8c1bde92f0ee62dccef80,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xe50ac5d1445f73cb6ed38,0x110201011001,[.raw 2 0x35fdd7d 14 0x13a0136012e0601420139012d06]⟩,⟨2,0x378c720967d5de5013aa0,0x110021001011,[.raw 2 0x35fdf75 26 0x13302323f4b3e1939322d012b01260a1d14193218140e019615]⟩,⟨2,0x51db4f02d3153a337df08,0x211011000011,[.raw 2 0x3d75ff5 6 0x13002014302]⟩,⟨2,0xcffaaa34a387e1880228,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1942012b01261907013002]⟩,⟨2,0x3a2c75937359a8e4a4eb0,0x10210101100,[.raw 2 0x3df775f 14 0x13602013c013b013a0139012d0a]⟩,⟨2,0x4a4f1571939ba6aef9598,0x101201010001,[.raw 2 0x377ddfd 27 0x12d021441053e14392d341933012b1427022102190e1414106417]⟩,⟨2,0x964f440f9b21ead038e80,0x1011010200011,[.raw 2 0x1d77ff5 12 0x141022304013f0137013406]⟩,⟨2,0x233c52a938e8a588771a0,0x100101211100,[.raw 2 0x37ddd5f 12 0x13f01370134060141022304]⟩,⟨2,0x2dc4cc1b0a1be1a609d8,0x11010200111,[.raw 2 0x3d77fd5 26 0x3242323c4b397d374b35062b012a0a1e0a161415019615012f02]⟩,⟨2,0x1a1904a24886d635960,0x1012010101110,[.raw 2 0x1df7757 8 0x139020304012d02]⟩,⟨2,0x7dd492c909be9253a4770,0x1010210101110,[.raw 2 0x1df7757 27 0x1441053e14392d341933012b1427022102190e1414106417012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3877.length) := [(0x21d9e7db98f9f4184c11f8,13,51),(0xbf2c331ccca7fa06a0ea0,14,22),(0x4157236eb6753a43c0f20,14,25),(0xc3700e676a786f5f44240,14,35),(0x1a895dc374d87e92d3cc0,14,53),(0x1e5fdc528e1b247911a618,14,58),(0x93db239ced896e51ac038,14,59),(0x3a9a075c37f4f026224a90,15,35),(0xf4aed923505c5907f250,15,51),(0x144417d8d889295d317348,15,66),(0x6f9224409436111bb5e2,16,43),(0x21a95bf2caf13ec875c290,16,51),(0x62959341c595a029028b8,16,60),(0x46eb6092ba6c741c593b70,17,35),(0x186c8300e1b96fe650808,18,43),(0x126352175aea21a85c74c8,18,52),(0x7b3488bf55cd7e5976708,18,63),(0x4b684f330610cabb85ca,19,43),(0x10a3ff3078be6c30108a8,19,52),(0x16f4b8317fad4ac45dd898,20,51),(0x5340efb4ad5b4f94756c8,22,52),(0x42a2f99a823296a2b2298,22,59),(0x1e71f7ae102088cb9e83c8,24,51),(0xa460cc6dd4f9f55c4a820,24,53),(0x83e7be52ef3970fbad388,25,59),(0x61a0fefec59d76c75b378,25,66),(0x327078706428af3de2ae0,26,53),(0x1f5cf229a6a8df51244b0,26,66),(0x21fdebb5e908119c772f8,27,45),(0x28288603316c69dae3b6b8,29,51),(0x1ca64d921856bb4558e960,29,55),(0x6c28a3594d6e2142b66b0,29,56),(0xfeebc26608eb7436ca118,30,66),(0x148f8b32e361d02a5235b8,31,51),(0x2564d0675e5f0c4af1ef48,31,55),(0x344251e33c2640bf69dc60,32,45),(0x2687189f568aef834881b8,32,55),(0x117f72dd78321ee5a0c3c0,32,58),(0x520a9b883c35f163fb3c8,32,60),(0x2bb9f29759d76876ab1268,32,66),(0x1dfa4dce51cb3874a2aa00,33,35),(0x1ef9cb42a7575cc40f29e,34,43),(0x52d3d172d96a68be3c48f0,34,52),(0x4832bed03941265befa00,35,43),(0x3f338c86d16ada459e5ae8,35,52),(0xb607a8cc4f719119e13b8,35,67),(0x500df633f2ab8d45d462c,38,45),(0x43dbd66e737b492f35608,38,66),(0x110c3331da37277e2fe6,40,43),(0xea375381f6f5cf10e538,41,66),(0x171c0271739ed99b5960,42,43),(0x3253df6cc8de4d7b4b54,43,43),(0x33da65a93223b4c7fc6d6,43,47),(0x53da3cdefc78611916a4c,43,51),(0x41615f4891c1ec3a07773,43,55),(0x16b4995136c892b18a7c0,43,60),(0x422f57fbb7a077e83d26b,43,65),(0xa9d74bac73f30a8c655258,45,53),(0x261cea91dc24520f470088,45,55),(0x6bfcbdd20b12cb63a50894,45,59),(0x202691ffc5bc2992a197b0,47,52),(0x3818e2c01e805a364ab1e0,48,53),(0xa9f87538b95163a3e27a4,52,57),(0x1cd067c5b920b9bc2c91c8,52,62),(0x6bde3f9475101217eead0,53,55),(0x795c7e5408ee4a839f890,53,59),(0x37e0aac6d8e2f8ce625568,53,65),(0x2359d6a285d3ba65999a98,54,54),(0x54d9aacb6502c7ba0e5ff4,55,55),(0x4e43ac3939d53a07b405d8,56,56),(0xb99f5527ba522fefa4b30,56,57),(0xdedfabd523681d80231cc,57,58),(0x422440ed4d4c2bd8ba34c0,57,66),(0x403ee9633cabaa64f1a50,58,63),(0x66958d6a099f37af5dd51c,58,67),(0x56653fa3074d9b162add8,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3877 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3877

namespace W113Vega13.C08.N3878
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3878
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3878.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xa200f062c16364874d9bd3c44,0x101201010001,[.raw 2 0x377ddfd 32 0x12d020a3e053b1e39053832342d33022b05273224021d021926141810018c1b]⟩,⟨2,0xcfd27e06ab0cdb3a5efe053f0,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020139020304]⟩,⟨2,0x6c423648627d20da601adefbc,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0xa4d7cd13bdfa5cd31ab124146,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x16e799bcbd442648aef79114b2,0x110201010011,[.raw 2 0x35fddf5 31 0xf41053e053b0f39053805341433052f012b3224181d0410140c3c1b014002]⟩,⟨2,0x4eec5043799e904657da0fa7e,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02014002]⟩,⟨2,0x371deb45ad7d9b05d912a6a9e,0x1000110121100,[.raw 2 0x1fd775f 28 0x23412d3e2d3b0a3a2d342333042b3224081e4418241001d717012e02]⟩,⟨2,0xcd7403b7ae821eca5495ebe50,0x1002110101100,[.raw 2 0x1fd775f 6 0x14002012e02]⟩,⟨2,0x7cee788be94d392b7542f411a,0x20110101100,[.raw 2 0x3fd775f 8 0x13602012e020c04]⟩,⟨2,0x3c2ce8df4c1bd18a486ccba80,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13602013c013b012d0223020c0a]⟩,⟨2,0x2786cc49ffc7deb2c135a75ee,0x1010210101100,[.raw 2 0x1df775f 10 0x13102013c013b012d06]⟩,⟨2,0x52a511e592a82e276f076d7b8,0x100101211001,[.raw 2 0x37ddd7d 25 0x1441143c14361433142d012b2824021e081912124115013902]⟩,⟨2,0x1555bdda5282fec01bf7f6aa4,0x1100201011001,[.raw 2 0x17fdd7d 10 0x13a020139012d012706]⟩,⟨2,0x9af1feec6c61c1503b892c87c,0x120101011001,[.raw 2 0x37ddd7d 10 0x13a0136012e06013902]⟩,⟨2,0x35938073de3aee20d3db6f1f0,0x1010010101112,[.raw 2 0x1df7757 25 0xf3e0f3c143414330f32012b06191016021504103c15012d02]⟩,⟨2,0x82b0b37527e91295db278ba8e,0x1100101011002,[.raw 2 0x17ddd7f 33 0x13a0219413240323c01af3932387d3732367d354b33092b042a1419141601fa1b]⟩,⟨2,0x5046c5d724f1680a8b4e5146e,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x82e1513dc3f586866c83b500,0x110012001011,[.raw 2 0x35f7f75 10 0x1330201390134012d06]⟩,⟨2,0x180c7919ed25c671de1f46e6a,0x110021001011,[.raw 2 0x35fdf75 28 0x133021941323f643e1939322d012b0129141d141950181e0e01c817]⟩,⟨2,0xbbb44fb3353f36091e0b5e02e,0x1000120111100,[.raw 2 0x1fdf55f 28 0x23412d3e2d3b0a3a2d342333042b3224081e4418241001d717013002]⟩,⟨2,0x29941e9a1c65bc3e445353220,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x397d420d0ac740c1d61bc3f8e,0x101102010001,[.raw 2 0x375fdfd 10 0x12d0201390134013306]⟩,⟨2,0x100da1fe621ec557e1f987cda,0x1001011020011,[.raw 2 0x1f75ff5 11 0x13b02193c012b01261907]⟩,⟨2,0x43ef2679ab4373f6ea7e8cfa6,0x110100201110,[.raw 2 0x35dff57 28 0x13c0219413240193e193a3237042b01280326461914150a1201e117]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3878.length) := [(0x30eaae671456f6f98cc27f278c,13,51),(0xeacba425c808f685c58cf6e94,14,14),(0x64f00ee613fd4869b701d6608,14,21),(0xd9014ad67e6e85b93c254f7e8,14,22),(0x4a074b4fddda8189d5ad04370,14,25),(0x2297c7b415bc1cadbdb3fbbd8,14,43),(0xa6d81773676a3e3c73578022,14,46),(0x9353c244878182d780ab3589a,14,51),(0x1aa00aa6b153c3747c84c9cabc,15,51),(0x2fdffa1dd8c97b31def7148dfc,15,58),(0x15ad7e5edda099ebb621b9e9e0,15,65),(0xa4d8ddfa03ee26bd66caf1cb8,16,16),(0xb3a1ec6e279e4e95cef89c884,16,51),(0x10555f8986f7c8f87a3e5aa4a,17,43),(0x15c9d3be5fd60a6f638794668a,17,58),(0x18488dfbeb1900e3197e403f2,18,59),(0x1e58745537a89b4cd6f5f6c262,19,65),(0x3ac476b7d770c98a1ba7ed6bc4,20,62),(0xb001405cecdde9de7aa273bd2,21,55),(0x95e9af6c6f56f2670dc05594,22,22),(0x8c429df9d17a5559b9f432572,22,50),(0x4f411e8a4f8816b7961fe65ca,22,51),(0x15bcb609331ca4559600ded908,22,55),(0x2336f6a61f9c7a98093fc2d7c,24,25),(0x17ba378bfcd7a3de38215020ea,24,52),(0x16eae98df47687b6d7377bfc6a,24,65),(0xf28346adfb4a5d0ee932f5f54,25,26),(0x17080e7458e60e420fc2ed492,25,42),(0x2f0bd16af57c35efcc3711aa,25,43),(0xce46080c80c7200748d66c36,26,43),(0x35cb2020e36b0da24a77e2a0f2,26,65),(0x1944aa1b909562df12f69bcb4,29,29),(0x4d68bff5c84dc33211c161d7ae,29,45),(0xc857bff4a52215090dcf49dd0,30,54),(0x1deb65558b02438ed5cc99d48,30,61),(0x4422a0f3597f758a5a8a6cad0,31,32),(0x497bf3c1077b7bf399fdd346,31,43),(0x1b59b1d84ec1c7e8aaf84ded66,31,60),(0x594d35c446ed5765aa344be220,31,65),(0x14ca5d16ed9c164b7e570a4042,33,56),(0x10880a5b880665a5f2fb6d8f5e,33,58),(0xd6b478dec8d2e4a2a3a93a4dc,36,42),(0x1cf3ed03ace4a8b4101d4cb3,38,43),(0x11b892ed78d66326e912903f7,38,45),(0x13bb5f0e6ceb2115fc6669d06,38,54),(0x145340fef5df960bf9eef97de,38,58),(0xcd366b3095f50ba37ba3d4fd2,38,64),(0x5d1b397c018fdf95f2e5d0cd4,38,65),(0x3b019fb1648573f01cb19da9,40,43),(0x2a3eeb4b14a06ce8a17ffd92e,40,59),(0x390ae1fb7a6b4f855042a9d8f,40,65),(0x164e84edef3916697edead5f,41,43),(0x40b43f0b3bfb031ff187ff3c2,41,55),(0x4974de5a29ebc0eaf9500d136,41,56),(0xdf4b31dad04e27e2ece158af,41,58),(0x755aceb52cc01a1f6efe7b06,41,64),(0x531c451c6ec0cf40e8171c894,41,65),(0x254eb26634181457d40509d,42,43),(0xa350865596ae4af6006de1a,42,51),(0xdf5b7521697abd5e4c23663,42,56),(0xc95a666ed789a377f684b63,42,59),(0x9b204dc271ed4e1b231df8dd4,42,65),(0x400c9f325e4d9bc2e57ef2b1,43,43),(0x6d99a5d47a8adddecd3cebf71,43,61),(0x45a3d571277c36d9968a04a15,43,65),(0x10c26d255196089899994d8a11,47,63),(0xb51e0a69bbc548914f4684fe3,52,63),(0x8bff79d1d3627e5a1dd6c9ade,58,63)]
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
theorem conclusion : AffineWireTree.Solves t3878 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3878

namespace W113Vega13.C08.N3880
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3880
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3880.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1b71ba91af39b8f242400e48,0x1120100111100,[.raw 2 0x17df55f 26 0x373b0f351434282e012b021402110210160f018c0c5f15013c02]⟩,⟨2,0x3f79117d648acb9338496560,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013602]⟩,⟨2,0x2a1dc93180a024a5cf4b2b0,0x21011000011,[.raw 2 0x3f75ff5 26 0x13c02373b0f351434282e012b021402110210160f018c0c5f15]⟩,⟨2,0x179e241f3ea04a5f3f33fb10,0x120100111100,[.raw 2 0x37df55f 23 0x373b1935192e012b0c20021d021a160f6e11013c020c04]⟩,⟨2,0x961dce4fff722277a3a04fc,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x45288caaa1018af132916bf8,0x112011000001,[.raw 2 0x35f5ffd 8 0x137020135020c04]⟩,⟨2,0x1b58fb452f6507df3a3adea4,0x11011000012,[.raw 2 0x3d75ff7 30 0x13c0202933b02933a1b2b0c2a0a1f6e1a0a160a12018c11018c1004f115]⟩,⟨2,0x7fbd4d82b32819232da41a8,0x1002100111110,[.raw 2 0x1fdf557 8 0x135020c04013702]⟩,⟨2,0x5d81624f04afeb3bed54160,0x110012001011,[.raw 2 0x35f7f75 10 0x1330201390134012d06]⟩,⟨2,0x1fd8920a6638dc010ff82d3c,0x1110010001112,[.raw 2 0x15f7f57 37 0x1320204a63c04d83b193502ac3402ac2d0c2b022a141d018c196e180a175a130a1204f11b]⟩,⟨2,0xfb371e1144bd49d246c5744,0x1001011210001,[.raw 2 0x1f75dfd 30 0x4b3732341931032b012a022832233c1914180a110a0e01c817013b020104]⟩,⟨2,0x5776b8ddea4785dd5734188,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013b02]⟩,⟨2,0x6ac1af1c4a4b0c5bb9edc0c,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013602]⟩,⟨2,0x214e19b395403f7db6a39b4,0x110211000001,[.raw 2 0x35f5ffd 10 0x1370224040135020c04]⟩,⟨2,0x551d3b7a4d3314e31df5cb8,0x1110211000001,[.raw 2 0x15f5ffd 10 0x1370224020c06013502]⟩,⟨2,0x28fa7f14c62aece1ec9a0390,0x1100100111102,[.raw 2 0x17df55f 30 0x2933b02933a1b2b0c2a0a1f6e1a0a160a12018c11018c1004f115013c02]⟩,⟨2,0x1c7f892d67a411895c6846ec,0x110101001002,[.raw 2 0x35ddf7f 34 0x13c013b013a0632393235072b022a0a1e141a1e1914180a1114101e0e320b01af19]⟩,⟨2,0x4f1919d3c0886a54154ccd0,0x1001211010011,[.raw 2 0x1f75df5 21 0x53c053a0a24021d02190418020e0a010a11013b02]⟩,⟨2,0x214a35022a000e87c78d39dc,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0xb69616a07c25de9e925c728,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3880.length) := [(0x1848958d6d262d0028035cfc,13,46),(0x3ec3eb0b63c27e8d586466d4,13,51),(0x206c49f5ae4513c5ad12c848,14,14),(0xf918b15d04006dc0c73bc98,14,22),(0x259685ddba570e2fef730268,14,26),(0x16410bcc264ea82f56d5d000,14,33),(0x4199a37175d5a0035ce7076c,14,46),(0x56dbe78bcad99791e2abd0,14,53),(0x10122f42a514207fe6f22190,15,43),(0x5847662ec646fe594f44ac08,15,59),(0x1d15651a55609caa2ef13038,16,24),(0x63dc950f1206d353eeef3770,17,17),(0x184337742f8d8330c59b8948,17,19),(0x1135c368e474e897a3c1850,17,25),(0x8395b51c8b3a3f145b3ee36,17,43),(0x1a63eee48d19a86be1ab14e8,17,53),(0x534d95badd0ff97bf2f4e70,18,43),(0x32863cac14f9f4108b6f1e,19,43),(0x86adc7a0d3e6ee1e535b8bfc,19,52),(0x9d6da9c326dfda6ea24dc50,19,53),(0x222098ea40613e0b3ec68d08,20,24),(0x3b4957883de35992f9b08f04,20,52),(0x427ca8f152f09c13534ab24,21,52),(0x276553f2ba8646b022a09ee8,22,24),(0x2af047056b882f1d6434ec64,22,50),(0x483ff46b7e0ad274cb45f438,22,52),(0x56cd8f2b2b26ba134fdbdcb8,22,58),(0x2a4bee145cbfee033ff43b0,24,24),(0x8f128f983f82637970e7be8,24,49),(0x434cc62dbe2712fa7563754,25,42),(0x405a11abda393a9b13ef0c,25,43),(0x7b5c59be02194908ea817ecc,25,53),(0x2c9d5eabd2042bca6efb86c8,25,57),(0x22b282cc0d56811dda9d660,26,26),(0x63d467256e45d7a7dfea7f4,26,50),(0x59df3787730ed621e7497d94,26,58),(0xaea5752e7862f0d79b780e4c,29,45),(0x5814e9f41d0670498b69356c,29,51),(0x23c49e9e7ce48d13b397ef2,30,43),(0x1aa028e04e03c28b743e11060,30,59),(0x324bf8bce4cf14192c790c20,31,51),(0x247e7c3dc40d11f7b6a44410,31,53),(0x850ceb393c05250111bf8004,31,59),(0x3a75a2769c63221c3ac4d10,33,33),(0x41648103d9e25d4960bd694,33,51),(0x55595ae8ef7dc9c0e763cf3c,33,58),(0x3c7b3cafc69aecab9eeb474,35,42),(0x1b060067f310c82ef1c6503c,35,43),(0x14509e994004bed5e3ce1ad6,38,47),(0xb063bbd7940005cbc096938,38,51),(0x62c0b98c7c71ab1ca9a8908,38,58),(0x11338fe158b9364fbf97dbac,38,59),(0x10b93ecc3b4acf19bc184a0c,38,60),(0x78dedfe383a2d99bc1de4d,40,43),(0x19b6ef01eb890b19920e032,40,51),(0x22e09ccc21feebeddc97e26,40,58),(0xcbcd84516f7b7ce3f05ffe,40,60),(0x96ee7a43f99c410992a026,41,59),(0x6c090c059b21e566da14ffe,41,60),(0xb07938e023e44c7f829e9b,42,43),(0x394726c15a015840735a8fa,42,52),(0x16be5cb0a3b1e444a850696,42,53),(0x547446edf8dc3bcab6fb3bc,42,56),(0x468e1320e37b6436d093684,42,59),(0x36788dcd2c36a6f57d3225e,42,60),(0x1d2141032d2db022b6786c,43,43),(0xac329483d1152bd4367f139,43,44),(0xaca0009c4f87323f3d4d8d1,43,47),(0x66acefa0856064c9b14d468,43,55),(0x8e2449f6fe31655bb4e3ba0,46,46),(0x2181d6103814adfee83b9c08,50,50),(0x50b9414df1c09945051ab600,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3880 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3880

namespace W113Vega13.C08.N3881
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3881
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3881.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xd4f3dd1,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013602]⟩,⟨2,0x8a77c13,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x1ea246fd,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13c02013002]⟩,⟨2,0x1ae48ef,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13602012d0223020c020108]⟩,⟨2,0x607af4,0x10210101100,[.raw 2 0x3df775f 10 0x13602012d020c020106]⟩,⟨2,0x110a81,0x1010210101110,[.raw 2 0x1df7757 30 0x2839053832342d330531022b05275024021928141610020d019619012d02]⟩,⟨2,0x611bde,0x110100201110,[.raw 2 0x35dff57 23 0x13b020104193c32371934012b01281e190a180a156411]⟩,⟨2,0x480dedd,0x120101011001,[.raw 2 0x37ddd7d 10 0x13a0136012e06013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3881.length) := [(0xa331e,0,0),(0x14630f,0,1),(0x14678c,0,2),(0x145f0b,0,3),(0x145d79,0,4),(0x1461b6,0,5),(0x14615d,0,6),(0x146344,0,7),(0x146553,0,8),(0x145e6f,0,9),(0x146028,0,10),(0x145f45,0,11),(0x146033,0,12),(0xa3158,1,1),(0x1461fd,1,2),(0x1d66312b8,1,3),(0x14611c,1,4),(0x1462c5,1,5),(0x145f9c,1,6),(0x1462d1,1,7),(0x1462c8,1,8),(0x145fb6,1,9),(0x146177,1,10),(0x146198,1,11),(0x14627c,1,12),(0xabf285d8,1,55),(0xa3644,2,2),(0x145cfd,2,3),(0x1458b5,2,4),(0x146158,2,5),(0x146111,2,6),(0x1464fa,2,7),(0x14687b,2,8),(0x145c5d,2,9),(0x14607e,2,10),(0x145d9d,2,11),(0x145d07,2,12),(0x17721cd05,2,59),(0xa34cf,3,3),(0x14694c,3,4),(0x146145,3,5),(0x1462a4,3,6),(0x14607d,3,7),(0x1459e0,3,8),(0x14677c,3,9),(0x146331,3,10),(0x14630a,3,11),(0x146962,3,12),(0xa35c2,4,4),(0x1462ed,4,5),(0x146136,4,6),(0x145f79,4,7),(0x145a2e,4,8),(0x1466ac,4,9),(0x146391,4,10),(0x14656a,4,11),(0x14685c,4,12),(0xa3128,5,5),(0x1462e3,5,6),(0x14617c,5,7),(0x1461f5,5,8),(0x1461bb,5,9),(0x14622e,5,10),(0x146227,5,11),(0x146227,5,12),(0xa2f8e,6,6),(0x1462a1,6,7),(0x1462ba,6,8),(0x146108,6,9),(0x1462a9,6,10),(0x1463bc,6,11),(0x146040,6,12),(0x2921d38b,6,51),(0xa3191,7,7),(0x146351,7,8),(0x1461b9,7,9),(0x146176,7,10),(0x1460cd,7,11),(0x146115,7,12),(0xa3547,8,8),(0x145d60,8,9),(0x1460cb,8,10),(0x146066,8,11),(0x145a92,8,12),(0x8d306213,8,53),(0xa337a,9,9),(0x146315,9,10),(0x1464e6,9,11),(0x1464f8,9,12),(0xa31a2,10,10),(0x1462ad,10,11),(0x1462a7,10,12),(0xa31ff,11,11),(0x1462cc,11,12),(0xa34e2,12,12),(0x1b86cf12,13,45),(0x156b1aa,13,58),(0xb590af0,14,25),(0x6dd2649,14,45),(0xec4cb6f,14,58),(0xd4db37c,16,52),(0x7d1f0f6,18,52),(0x5470087,19,52),(0x2487cbc4,19,53),(0x1ec66fe,20,43),(0x2e771c4c,20,52),(0xde34bf,22,52),(0x2ebcae0,22,60),(0x1a6daea8,24,25),(0x1f5bef7c,24,45),(0x271acf03,24,51),(0x36e714f3,24,59),(0x991e70,25,33),(0x22d9f85,25,43),(0x1d2e65ff,25,46),(0x13faecaf,25,50),(0x52392639,25,52),(0x3a783631,25,60),(0x1234dc1,27,51),(0x2022a69,27,53),(0x1ce9bd5c,29,35),(0xf0c5ab,29,43),(0x269e9bc,29,51),(0x7211df9,29,53),(0x26e1482a,30,51),(0x1fd75c9,30,53),(0x1a6a385b,30,59),(0x1661379a,32,45),(0x38a1cb73,32,58),(0x18b3228,34,43),(0x3a334335,34,52),(0x152d68c5,34,53),(0x9f5afe1c,35,36),(0x587ad107,35,52),(0x2bbc82a8,35,54),(0xcc1121,35,56),(0x65d8552a,35,57),(0x345cfffd,36,51),(0xb6a5a71,37,53),(0x4646193d,39,51),(0x708470,42,53),(0x332f2fc,43,44),(0x28e6e1d,43,45),(0x1c98334,43,47),(0x216722d,43,51),(0x626931e,43,55),(0x5cef105,43,58),(0x1177010,43,59),(0xad779b,44,53),(0x21010620,45,46),(0xc52f4b10,45,51),(0x76e56c9d,45,57),(0x81b4c74,46,58),(0x4852555a,48,51),(0xbdc0fcc,48,53),(0x2c64708f,51,55),(0x3b7df678,51,57),(0x3197ac53,52,55),(0x59ace9ca,52,59),(0x2640963f,53,55),(0x375041f,54,59),(0x1886ba1c,57,58),(0x8ecec25f,58,60),(0x5420709,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x82f09,![34,15,40,-27,-39,-4,-4,4,34,-31,-15,-18,-12]),(0x1353fd,![15,20,34,20,-4,1,-25,-12,-40,-5,13,-5,40]),(0x5416f,![8,16,12,-8,5,-22,40,-3,-6,33,-9,-14,8]),(0xd1b5c,![14,-10,40,-22,-36,-3,13,16,24,-5,-12,-11,-31]),(0x75356,![7,8,9,-40,-26,9,-7,10,37,-27,-5,-3,-32]),(0x2a7941,![2,1,6,14,0,22,-33,-1,-13,-40,10,-2,15]),(0x4e9b6,![17,-3,40,-9,-21,-11,2,4,8,-8,6,-19,-12]),(0x218639,![19,21,12,19,9,-15,3,9,-31,22,-15,-21,40]),(0xc6b947a,![1,-1,-1,-1,2,-3,4,-1,2,3,-2,0,-2])]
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
theorem conclusion : AffineWireTree.Solves t3881 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3881

namespace W113Vega13.C08.N3883
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3883
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3883.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x19aee184ce9b9ff45334a,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013602]⟩,⟨2,0x82b8cecebc97773c4c9a6,0x120101010001,[.raw 2 0x37dddfd 12 0x13b0131012d060139020304]⟩,⟨2,0x3a68643b6dd95a1ea0922,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x14aaf7b9b779965066688,0x110001020011,[.raw 2 0x35fdff5 26 0x13b02012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0x1d9cf288b525452a7f060,0x1210010001111,[.raw 2 0x1df7f55 10 0x13202013a012f012d06]⟩,⟨2,0x108af5d13c01e4ee7856e,0x201101110000,[.raw 2 0x3f5d5ff 10 0x13a012f012d06013202]⟩,⟨2,0x100b43815a95a48fe2f5a,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x1ac945a2e6cd547aa795a,0x1200101111000,[.raw 2 0x1fdd57f 10 0x12f02013a0132012d06]⟩,⟨2,0x203e08ffabfb8aa1ffdc2,0x1100101211000,[.raw 2 0x17ddd7f 25 0x12f0201e13a4b374b35192c0d2b082a281e0a1b5a1603a913]⟩,⟨2,0x2834da420f7f0d4085494,0x110021001011,[.raw 2 0x35fdf75 25 0x13302193b193a1939192f192d012b012a322428180a0e4b15]⟩,⟨2,0x2477936ec739ef47f4e54,0x110012001011,[.raw 2 0x35f7f75 10 0x1330201390134012d06]⟩,⟨2,0x2162956c1689eccf55348,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13602012d0223020c020108]⟩,⟨2,0xbdd1879473d93096d97a,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0x104c20cad371bf8663fb0,0x1000101111200,[.raw 2 0x1fdd57f 10 0x13402013a0132012d06]⟩,⟨2,0x6bba4c265e2367bf2b66,0x1010010201111,[.raw 2 0x1df7f55 29 0xf39143414330f32012b3c241e231616021504104b15013a012f012d06]⟩,⟨2,0x1c2cab5ec453803c685c,0x11010200111,[.raw 2 0x3d77fd5 25 0x1e13a4b374b35192c0d2b082a281e0a1b5a1603a913012f02]⟩,⟨2,0x13f108bad3cd8ce62617e,0x110211000001,[.raw 2 0x35f5ffd 10 0x1370224040135020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3883.length) := [(0x1975974480cca90f721c6,11,43),(0x53128a4c001e8e2b89b66,13,45),(0x5c68ede4c1d787adc358,14,14),(0x1773335bf0ca6901e06d4,14,22),(0x12481e4758b4a2e6e6bbc,14,25),(0x1d030d1222fdd3c63ad3c,14,29),(0x75f25b3ff5f37882beae,14,43),(0x27c17e66047381165a4ce,14,45),(0x10a948baf69e529e7a862,14,51),(0x947a09cc67b5bf3b65b42,14,52),(0x1035e60a07549c87aed66,14,56),(0x38ff23d5b259f078b26a,15,43),(0x642dbf5bf266c1bb7372,15,51),(0x3a9afe25809537189db8,16,16),(0x595fee66aaf7a672c18f8,16,35),(0x30794fd37077a40f97be0,16,36),(0x96fc0bab49ef7a7083734,16,47),(0x11f3dc5431064a6a83be1e,16,51),(0x8e84958d859b98536fa5c,16,52),(0x10595d792e7ce934fe368,16,53),(0x2746ed530e8ee6a28cb0c,16,56),(0xe6c4021c6663ed454bd4,17,17),(0x1da25d9f57440b720256e,17,45),(0x4ed99cd9baedd63e3e2b8,17,47),(0xb5ee76e7564a695fc46dc,18,35),(0x1e8b4d567324775011236,18,58),(0x760951071bf97c5a623a4,18,59),(0xa030a221ee6ff6f6b6a4,19,35),(0x13d0235281cc76d269b40,19,59),(0x9d215482167b1771483fa,20,58),(0x9f0b82f0d539cd49c26c,22,24),(0x2620f2474cae81103c12e,22,58),(0x29d9586bb9822f75684f0,24,31),(0x309519fa455cadf49a42,24,43),(0x1125ecb140bccc0b755e32,24,51),(0xbeae1e69dcf83dbd7826,24,53),(0x5eb7af60bfe95705b4178,24,54),(0x471ef40f1947ac54118b2,24,56),(0x22e54516759b318d9cdb4,25,25),(0x6edd05f6e1122e666f60,25,43),(0x96fc0bab49ef7a7083734,25,45),(0x4f1e98913f244d2b17bc4,25,56),(0x86a2ae321b72913b853cc,25,59),(0x1545dff9673958c4b6a48,27,45),(0x5bde4724e3176e3de7e18,29,59),(0x1dc806ec3fd55ccf99448,30,36),(0x22b088fb9b406e08d2ba0,30,45),(0x65b464c2206f197714da0,30,56),(0x12b4c15900a490fdedb2e,31,58),(0x1e809c574d7c244e9efd9e,31,59),(0x25c15955028b22f51d2b4,32,47),(0xd11b9d960023102cbe890,32,59),(0xed28a9e801737e7f3d8c2,33,45),(0x863d02bc78cd1406efe,38,43),(0x289dba31ce7507d131280,38,45),(0xf025e5561afba5a99495,38,51),(0xfd019324fc11b0e4e9b6,38,52),(0x28b525b07e60a4f5aa5f,42,58),(0x47a46d4c297b43987875,42,59),(0x144dfad9aeabe3f9b873,43,43),(0x11b3c09fd500dc34d9e7,43,45),(0x21f0a06981e90f282170f,43,47),(0x9dd5523d5bf3c86ed4b0,43,55),(0xae4d519f9be158d0e383,43,58),(0x3635c43214a2ad92bf78,43,59),(0x2a0ff0456d89a8be1dd1ed,45,53),(0xb41f2f0e17458fffdf42e,45,59),(0x1770d398143a6f7dde06f0,47,53),(0x13f0594b61bce97a5c6e9b,50,50),(0x60263aedc316f8bd2bf18,51,51),(0x32185beaa069f20fe74dc9,51,55),(0x9ab5aad8168518fde02d3,53,55),(0xbcf142ea1444e19807ff9,53,58),(0x161ed06d2d137336874e32,54,54),(0x15179283c4c217507b6cd2,56,58)]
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
theorem conclusion : AffineWireTree.Solves t3883 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3883

namespace W113Vega13.C08.N3886
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3886
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3886.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x47d94,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013602]⟩,⟨2,36277,0x1101021010011,[.raw 2 0x177ddf5 8 0x13c020b04013602]⟩,⟨2,46573,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013b02]⟩,⟨2,69837,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,63877,0x20110101100,[.raw 2 0x3fd775f 8 0x13602012e020c04]⟩,⟨2,6397,0x10210101100,[.raw 2 0x3df775f 12 0x13602013d0139012d022408]⟩,⟨2,42324,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13602193d143a142f052e012b3c2302191613021102100a0e5517]⟩,⟨2,0x301ab,0x1210010001111,[.raw 2 0x1df7f55 10 0x13202013a012f012d06]⟩,⟨2,6186,0x101201010001,[.raw 2 0x377ddfd 26 0x12d02283932342d33022b05275a24021528141610020d019615]⟩,⟨2,33487,0x110012001011,[.raw 2 0x35f7f75 10 0x1330201390134012d06]⟩,⟨2,0x263fd,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,47045,0x1200101111000,[.raw 2 0x1fdd57f 10 0x12f02013a0132012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3886.length) := [(2250,0,0),(4081,0,1),(3816,0,2),(4281,0,3),(4565,0,4),(3908,0,5),(4385,0,6),(4063,0,7),(4065,0,8),(4449,0,9),(4401,0,10),(4130,0,11),(3724,0,12),(2013,1,1),(3971,1,2),(4458,1,3),(4286,1,4),(3607,1,5),(4844,1,6),(4382,1,7),(3824,1,8),(5034,1,9),(4656,1,10),(4257,1,11),(3861,1,12),(2227,2,2),(4349,2,3),(4221,2,4),(4842,2,5),(3843,2,6),(4339,2,7),(4476,2,8),(3682,2,9),(4005,2,10),(4456,2,11),(3990,2,12),(2025,3,3),(4066,3,4),(4693,3,5),(3874,3,6),(4090,3,7),(4567,3,8),(3865,3,9),(3960,3,10),(4183,3,11),(4567,3,12),(2212,4,4),(4461,4,5),(3764,4,6),(4148,4,7),(4334,4,8),(3610,4,9),(3998,4,10),(4165,4,11),(4193,4,12),(1978,5,5),(4363,5,6),(4257,5,7),(4182,5,8),(4210,5,9),(4613,5,10),(3658,5,11),(4358,5,12),(2114,6,6),(4402,6,7),(4258,6,8),(4340,6,9),(4056,6,10),(4659,6,11),(4449,6,12),(0x27064f,6,58),(2056,7,7),(4190,7,8),(4510,7,9),(4106,7,10),(4601,7,11),(4217,7,12),(2207,8,8),(4218,8,9),(4507,8,10),(3634,8,11),(4363,8,12),(2223,9,9),(4133,9,10),(4618,9,11),(4563,9,12),(2001,10,10),(4293,10,11),(4489,10,12),(2358,11,11),(4318,11,12),(0x1b4cf8,11,52),(1813,12,12),(0x2465a,12,43),(0x77254,12,60),(0x382ac5,12,61),(34308,13,43),(0x35209,13,61),(12198,14,43),(79110,14,58),(0x37f5f,14,61),(10990,16,35),(33961,16,52),(22240,17,43),(10381,18,43),(34156,18,58),(20259,19,43),(0x5648f,20,60),(0x1ac1a,22,36),(0x41cb5,22,60),(15546,24,43),(0x32882,24,52),(0x4ccc5,24,56),(8663,25,36),(1429,25,43),(0x83b42,29,45),(0x19548,29,59),(18889,30,58),(0xbbe78,32,51),(26277,32,52),(79518,32,58),(88514,32,61),(0x7449ff,35,36),(45281,35,43),(0xb5b45,35,47),(0x1080c7,35,53),(0x126edf,35,58),(0xab8e9,36,51),(0x4a3912,36,56),(0x57ef3,36,61),(12116,38,61),(8417,40,58),(277,43,43),(39424,43,47),(50470,43,55),(28087,43,61),(0x19dc9c,44,52),(0x9dd6e,45,45),(0x18a1e0,45,46),(0x32c67a,45,51),(0x1129de,45,52),(0x5a6f5,45,56),(0xca562,45,61),(0x96746,47,50),(0x851aa,47,52),(55632,47,55),(0x118c70,47,56),(0xf766e,47,58),(0xf55a4,47,59),(0x14ece0,47,61),(0xf1279,50,51),(0xdeae8,51,51),(51238,51,56),(0x8ef11,51,58),(0x32bc4,51,60),(0x10361c,52,55),(0x934af,52,61),(0x51f26,53,55),(33683,53,56),(0x186d66,55,58),(0x220617,56,58),(0x32be5,56,60),(0x22ea34,57,61),(0x48262,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(485,![12,10,-30,5,-11,2,3,-15,25,15,19,-40,6]),(166,![20,40,-13,-29,-19,33,-28,-2,18,-28,-29,17,23]),(2918,![12,9,26,-4,-3,-22,3,7,-11,-3,3,-17,40]),(0x43190,![1,-1,-2,1,-1,-1,-1,4,-1,-3,1,0,0]),(379,![6,-6,-21,15,-10,-8,-8,40,-5,-25,9,-4,-3]),(2202,![20,33,-37,-23,-13,-34,30,12,-28,40,1,35,-5])]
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
theorem conclusion : AffineWireTree.Solves t3886 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3886

namespace W113Vega13.C08.N3888
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3888
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3888.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x19eb9e4374079c99c6bd240,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013602]⟩,⟨2,0x3eacb00d852a0ef406a080,0x110201010001,[.raw 2 0x35fddfd 14 0x13e013d012d020c08013b020104]⟩,⟨2,0x58fd01288bca6b1a5ac480,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x401c885e2fc7afaf669bb40,0x120101010001,[.raw 2 0x37dddfd 14 0x13e013d012d020c080139020304]⟩,⟨2,0x50cfaf9ecef77566965bc0,0x1110010001211,[.raw 2 0x15f7f75 10 0x13202013a0134012d06]⟩,⟨2,0x1dbc1b6e93b39e1a5565dc0,0x1210010001111,[.raw 2 0x1df7f55 10 0x13202013a012f012d06]⟩,⟨2,0xce89ef0a9956740a11cb80,0x1101021010011,[.raw 2 0x177ddf5 8 0x13c020b04013602]⟩,⟨2,0x15d2e7db13e80bbe4c8cc40,0x1200101111000,[.raw 2 0x1fdd57f 10 0x12f02013a0132012d06]⟩,⟨2,0x73690f9f15bb450fc99040,0x110012001011,[.raw 2 0x35f7f75 10 0x1330201390134012d06]⟩,⟨2,0xc1be8c48e6394d62417ec0,0x20110101100,[.raw 2 0x3fd775f 8 0x13602012e020c04]⟩,⟨2,0x88c4f34f1e999be2cf99c0,0x10120101100,[.raw 2 0x3ddf75f 8 0x13602013c020b04]⟩,⟨2,0x152332f84d8f15da4e15940,0x110021001011,[.raw 2 0x35fdf75 31 0x13302373d2d3c053a2339232d022b021d1a18041314111210040e020d691b]⟩,⟨2,0x87276a9c22b6302dcf800,0x1000101111200,[.raw 2 0x1fdd57f 10 0x13402013a0132012d06]⟩,⟨2,0x12e66aa818fd7d0c021f240,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0x54c828b34a41903fc63c80,0x11010200111,[.raw 2 0x3d77fd5 25 0x1e13a4b374b35192c0d2b082a281e0a1b5a1603a913012f02]⟩,⟨2,0x74deb01c61bfc43a00b00,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0xe3d0abd795b90ec2094b80,0x112011000001,[.raw 2 0x35f5ffd 8 0x137020135020c04]⟩,⟨2,0x34dee0bc725131f6a1ae40,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13c02013d0132012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3888.length) := [(0x40ca402671d3d25141b6c80,1,19),(0x144e7d16eb37ad4b1003080,12,14),(0x448cd9e438fb76136fbf4c0,12,50),(0x45811e778f9240372a5620,13,43),(0x211f657d880e92421d03240,13,56),(0x23b6c05e5497a1496ed00,14,29),(0x4b60b8dfe92f2a79e1aae0,14,43),(0x148cfdc6a5f632b8db24540,14,52),(0xcf4918cd3fb2b3697d59c0,14,53),(0x492d0dca19ecdaeb861fa80,14,56),(0x72ebfaf0898e2517f5c8e80,14,60),(0x43c9ea63b984279d2071b00,14,62),(0x20b7f139d387affc19fafe,15,43),(0x4299211b40ff8b3e0360d40,15,51),(0x223f3a1d4822277d62a760,16,43),(0x336fae82febe699cd9aed00,16,51),(0x5457fa70679e1e39ec2ccc0,16,52),(0x406e672aa72e57e9f508dc0,16,56),(0x30d9285bcff20d4e12b4c40,17,47),(0x1681e3b8e3983c3888375c0,17,52),(0xfc434f0ef1eec0258474c0,17,62),(0xbcb0472360207f7de1dde,18,43),(0x14b4ddf173f332e8501e080,18,47),(0x61024a15b6d32075a943bc0,18,58),(0x1c2ba08fe2b5ce1b642d600,19,35),(0x468e782e099710d09d8e7c0,19,47),(0x4069710ea14ec0bcb04280,20,60),(0x1cd118fcb24c6ce730a740,21,43),(0x11fd08fc54d099d0ece2280,22,35),(0x148e6cf59e20f9989cd7800,22,60),(0xe7fa7c9d452c53a762480,24,52),(0x34f830a4395bea58b90080,25,25),(0x207f1cdad90b6f764c69de,25,43),(0x2bdb052c648dcd8e2c60d80,25,58),(0x2cb8ae33ffd71f502cbde40,26,47),(0x31614e30377a97eb4ea7780,29,45),(0x542a136f8dcf85034245c80,29,60),(0x65bead271de896c89ec1a00,30,62),(0x7d56dfffb435d41a2ef1a80,32,45),(0xa3f674102f602b2a643e40,32,56),(0x230a66e7d776cdce2dc6f00,32,62),(0xd8b2577f8108cf04e551e,33,43),(0x8e5ceb0179790a757316040,33,45),(0x5b77fafb8e79ad434bd0,40,43),(0x213a2f285164a2cf824c60,41,51),(0x2c97c2eead8d5935a3ec0,42,43),(0x1a42c54fa424275245a5c0,42,58),(0xb91f83ef936ffc090bebd,43,43),(0x141d80d4df53c176a7b3715,43,47),(0x26ff37b1702c6be15796a0,43,52),(0x8b27acc7577f65feafc6360,45,45),(0x1b598d793170e04f9642de0,45,53),(0xd55fdbf16651d5038ca3b40,45,58),(0x72d35db116eca9711e0cda0,45,60),(0xb8b667b1726f52379cfb820,45,62),(0x15d41b841ff461fe64b4d220,47,56),(0x153c4b39105feeaa4aec1c0,47,62),(0x5a8974c5d1df1e65fd22320,50,50),(0x97c22060bf2b07d8c9e4560,51,55),(0x5c685e1ca21092ffb0d3e20,51,58),(0xe09053db67290fd3a781360,51,61),(0x5ab318f057c650aa87a99e0,52,52),(0x148e40c9d18d7d0d775cae0,53,58),(0x403b447e4179a0c9dc66fe0,53,60),(0xe50440f48b5c03dafed0a00,53,61),(0x25d2d02bc0e42dc2fde18c0,54,61),(0x64bcf14a22de605d8a55180,55,62),(0x40842032a9c69e83040f2a0,56,56),(0x284f4966acb292f6872f7140,56,58),(0x2cda63ac9bb70c202511d80,56,60),(0xd06752658f98f9018a7d080,57,59),(0xf836c75dc95173815f0640,58,61),(0x38d5fdaa8bff49588c51de0,60,60),(0x926d71b03546d10cf510880,61,61)]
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
theorem conclusion : AffineWireTree.Solves t3888 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3888

namespace W113Vega13.C08.N3890
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3890
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3890.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x131c3cf4abe64bf6620252,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013b02]⟩,⟨2,0x2bcfa9b9ec621af89b09cc,0x11012000011,[.raw 2 0x3d77ff5 8 0x13f02012f020204]⟩,⟨2,0x2f5dddaee62b8c9d7e05e0,0x11011000012,[.raw 2 0x3d75ff7 25 0x13f02233b233819320f2f042b14231e220812121110105015]⟩,⟨2,0x46eeaf38b4e198b3172f64,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013b02]⟩,⟨2,0x57d38d11982454bc2f8dd8,0x1100102111100,[.raw 2 0x17df55f 8 0x12f020204013f02]⟩,⟨2,0x262398eca1aaf4c1440cc4,0x1210010001111,[.raw 2 0x1df7f55 10 0x13202013a012f012d06]⟩,⟨2,0x316c12d488b4674fbe3ce6,0x1110010001211,[.raw 2 0x15f7f75 10 0x13202013a0134012d06]⟩,⟨2,0x7fed537d0fab672980d7a,0x1110020001111,[.raw 2 0x15fff55 10 0x13202013d013c012c06]⟩,⟨2,0xc165a81566594637911b4,0x201101110000,[.raw 2 0x3f5d5ff 10 0x13a012f012d06013202]⟩,⟨2,0x10d2a2ed5a0db860f71b8a,0x11010200111,[.raw 2 0x3d77fd5 23 0x2ac3a642c0d2b082a1e1f0a1e0a1b5a1603a911012f02]⟩,⟨2,0x5d7908d5bb84dfca12c38,0x11012000111,[.raw 2 0x3d77fd5 8 0x13f020204012f02]⟩,⟨2,0x1e4a0f2b1d226cb6d6496c,0x1101021010011,[.raw 2 0x177ddf5 8 0x13c020b04013602]⟩,⟨2,0x7afc2800765f1a08ec454,0x20110101100,[.raw 2 0x3fd775f 8 0x13602012e020c04]⟩,⟨2,0x2a42df72663f90bc5a8672,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x16575c8a77aca6b471632,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13602012d0223020c020108]⟩,⟨2,0x2d3be7ba9469a16f5cc14,0x10210101100,[.raw 2 0x3df775f 10 0x13602012d020c020106]⟩,⟨2,0x3154454c8cf7909b8b8e00,0x101201010001,[.raw 2 0x377ddfd 21 0x12d02193f19340531012b022102190c1416103c11]⟩,⟨2,0x1f9383b7925fbdf37aed6a,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13c02013d0132012c06]⟩,⟨2,0x14c901290c56570cd2da2,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x78d977aad0138f963f42a,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x16bee3a1f5bb482d4e7402,0x1100101211000,[.raw 2 0x17ddd7f 23 0x12f0202ac3a642c0d2b082a1e1f0a1e0a1b5a1603a911]⟩,⟨2,0x2ab9a44c0d4b367ee79c30,0x1010010201111,[.raw 2 0x1df7f55 35 0xf3f053d0538143405330f32052f012b0a241423021910160a10371b013a012f012d06]⟩,⟨2,0x390a60be96fed8f383c7e,0x1002100111110,[.raw 2 0x1fdf557 8 0x135020c04013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3890.length) := [(0x3a1ea02a1b9dc443ebeac2,1,42),(0x20641a61464100f4da89a38,12,52),(0x41b055d35048bf849f080,13,43),(0x24a4a60d53022e0f8e3cda,13,52),(0xdbb6cf9a8179aa33f92c4,14,14),(0xa072b6556616dc765ea1a,14,43),(0x3d640c682f247eaa20b56,15,43),(0x3333df39d83e171ab78aa,15,51),(0x15ba1bd1e6197db8e584b6,15,52),(0x1980e58d4e565d76492052,15,53),(0x1cd55cc842da2602db8aec,16,16),(0x7d24cbe1cb3eba0284c20c,16,35),(0xecb4eb92cfc1a181aa986,16,43),(0xe6b96742174726c813cf8,16,50),(0x1591e5a12d5862dd0102dce,16,51),(0x911f59544eb885ed971746,16,52),(0x1451645b0191ef199357c2,16,53),(0xea3e85e020e1269ce7ce22,16,56),(0x7e588879f75e48d42b7284,17,17),(0x41288e4bcc57966f3b52a,17,43),(0x148f528cad7d829312819e,17,45),(0xeb16f5f42cfd26b23a1f70,17,47),(0x276384e56e93c1f417420,18,43),(0x3e0ee4fe1b54e403b7f66a,18,58),(0x12b3f5515d9acd560fd646,18,60),(0xba2a8b7efdc1ab1f5e3be,19,43),(0x37054a24b5efc5b287fabe,19,56),(0x1f9b9788b6bd26704e17a,20,52),(0x124aa7d624d51f78cb1362c,20,62),(0x852d0fef5aef21c268904,22,43),(0xda5d1c107273029a5d8a18,22,47),(0x26d70e674df85b5d4d57d4,22,50),(0xcf3bc5d41dedf83c370920,22,60),(0xaaa55534bfa8c6bba2ca0,22,62),(0x3dba2b4da50a4acc8a210e,26,50),(0x136cde066c0346833eee76,27,51),(0x2fce09bc206fa1e292ad4,29,43),(0x2399cb83c27df776b525ef2,29,51),(0x491d339640e22303276c84,29,52),(0xbccb52c0f98163cc847f78,29,58),(0x61f51f4a1553bd4a9e59d6,29,62),(0x448513e40884b66d997e2a,30,53),(0x17034a75a33f0c19db48b8,31,58),(0x32c8b76679bcf627aa4476,32,56),(0x509225df2309e40df7d8e,33,43),(0x4f90f8787f54661d3f32d6,33,47),(0x23086b8e650c4eb6ddd105,38,51),(0x1461d74891b82eb60c5c1e,38,53),(0x2107a46451061f29bccfb,40,43),(0x765ddc9db7c782fb2930f,40,51),(0x29e507fbdee33496a0b46,41,53),(0xcefee3a71b111c136d51,42,56),(0x105bef84e255f3b77c0cef,44,53),(0x208e5aa7719c1f118850475,45,45),(0xe3e3fdab9f6d4a7a150e2b,45,46),(0x1ffa713e0579d5863b18da,45,53),(0x164a1ae521f2d052803f788,45,60),(0x255835bb73da312a48c7717,46,56),(0x183ecbc99f8daf1e2f2a0ba,50,50),(0x5a10d9e2217c6f68ae6cd4,50,52),(0x1050be30e5b6e6b107d22d1,51,55),(0x1cd305e5b44e56344fe904,51,58),(0x967a113d74793e929524a0,51,61),(0x10e86c90b742b0a93e6d866,54,61),(0x56d57b0e643182d97a01f5,56,56),(0x4e369c7cf6125c320f91f2,56,58),(0x1403dbb3838285117fd8cc6,60,60),(0x4d68e299d8fa58e8c3c8bd,60,63),(0x2de455541c41c1f16aa4f1,62,63)]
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
theorem conclusion : AffineWireTree.Solves t3890 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3890

namespace W113Vega13.C08.N3891
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3891
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3891.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x4be2b61cf498f3eebf1f014,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13f02013002]⟩,⟨2,0x113c26e4989b9ce62222ce0,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xa4b928b6dec3ae0d3fe904,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013b02]⟩,⟨2,0x235ce4eae33cb1981062a9c,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013b02]⟩,⟨2,0xf21022fae65697555c77b4,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013602]⟩,⟨2,0x29584dcce79c65ee4491bdc,0x1210010001111,[.raw 2 0x1df7f55 10 0x13202013a012f012d06]⟩,⟨2,0x1b23f03da5e059379f6886c,0x11010200111,[.raw 2 0x3d77fd5 23 0x2ac3a642c0d2b082a1e1f0a1e0a1b5a1603a911012f02]⟩,⟨2,0x1080f79d68f5ce2137e98d0,0x1100100121100,[.raw 2 0x17df75f 10 0x13f02013c0136012e06]⟩,⟨2,0xadd614c0237de5b48204f8,0x1110010001211,[.raw 2 0x15f7f75 10 0x13202013a0134012d06]⟩,⟨2,0x1262afb75db608ffc6e39e0,0x101201010001,[.raw 2 0x377ddfd 28 0x12d02053d053c233932342d33022b4624021d021526141810018c17]⟩,⟨2,0xb060cede472ef13d13a0c,0x110021010011,[.raw 2 0x35fddf5 14 0x13f013d013c0133012e0a013b02]⟩,⟨2,0x23cf163c1b35da511d6624,0x1012010101110,[.raw 2 0x1df7757 8 0x139020304012d02]⟩,⟨2,0xec89915755b630eef15c18,0x10210101100,[.raw 2 0x3df775f 10 0x13602012d020c020106]⟩,⟨2,0x6a20213893256a508245b8,0x20110101100,[.raw 2 0x3fd775f 8 0x13602012e020c04]⟩,⟨2,0x261869a925912b06c771ec,0x10120101100,[.raw 2 0x3ddf75f 10 0x13602013f013c013006]⟩,⟨2,0xa54c000a607c1ef121a7e4,0x211011000011,[.raw 2 0x3d75ff5 6 0x13002013f02]⟩,⟨2,0x422fa3ae7d27f9c288df2c,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13602012d0223020c020108]⟩,⟨2,0x170d00063a6cfc10fde5d04,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020139020304]⟩,⟨2,0x13a0903ce3069d4cce8318,0x1000120111100,[.raw 2 0x1fdf55f 27 0x1e3f233d233c28342333052f022b021e22181210020e7817013002]⟩,⟨2,0x9c414cda642c946ed51040,0x110021001011,[.raw 2 0x35fdf75 28 0x1330201963f193e4b3d01963c4b3a032b052a03261e1d501802ac15]⟩,⟨2,0x97d478b00c2ccf160d5d0,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x8af7078207786322ea6e4,0x1010010201111,[.raw 2 0x1df7f55 35 0x53d0a390538143414330a32012b1e2414230219141606100a0c411b013a012f012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3891.length) := [(0x280f6d77450dc6607b2754,1,42),(0x133826a089902fee14b67c,13,43),(0x72a5c2c353a390c0fb860,14,14),(0x7ccf485dbe4117576eb1fc,14,56),(0x2e427e952c0ec24ddff4ed0,14,60),(0x23d7e0223d3103cd239b388,15,51),(0x55d408e7ec0bb5f5ef4f2b0,16,35),(0x24cb019b14568a7186a996,16,43),(0x9b1d4607ff6db27e33c6480,16,56),(0xbab5f34c4df00946930470,16,62),(0x58f7f0f7dee7506b4e21840,18,52),(0x71ade51d6c3e449d4f54558,18,58),(0x3da4e8086e68c444a8635a,19,43),(0x46baffc4bd792666a50c4e8,19,52),(0x37771bcf539a72e020e6000,19,56),(0x20c8373bc8119566aa937fc,20,58),(0x3cd977790996504296f1e6c,20,60),(0x168b4868865558bcf9e35c,20,62),(0x705a78bca009baa6bb7e484,22,60),(0x5095e37355a70e44a8d6e4,24,51),(0x450d6bd4da9e4cb27a98064,24,62),(0xb2c86096707f910d215ec,25,43),(0x378944a29111440c151f630,25,53),(0x14b50655af3813001af1308,25,59),(0x1e2aa97e99e9d07f21cbd1c,25,62),(0x90cda2be343cdcf6e03bf8,26,47),(0xae6bc152d326202470bbb0c,27,51),(0x12502a88e61ffa31a6a80f28,29,45),(0x690e564ef40f3e13a38635c,29,51),(0xba3f32a08b36ea97d92e320,29,58),(0x1e3df5702ee8e9a9c9f464c,30,53),(0x4c15e0db7e904eccad19cbc,31,51),(0x2cbb1e31ad86eab4e3ec768,31,58),(0x6badda56642b3396d639d8,32,45),(0x7900db86392d1f7632a28,32,61),(0x35a4722bf5e4a2679ddd82,35,43),(0x1a6c10f1b6b56bfe6a6ce2,38,45),(0x15cc1c379a5656c03416ea6,38,51),(0xb40a3c82deafda5929fe88,38,52),(0x9561d4732f319f05676ec,40,43),(0xc157dfb59b575b84962b30,40,51),(0x3715a444c8b400d7701b44,40,52),(0x9b68c700be875764fce72a,40,53),(0xbfb956eccb8160bfac7f2,41,43),(0xb853ba4bbe095747a498c2,41,51),(0x2a48b78eb0a9e016dc25d0,41,62),(0x2246f6b6c8ce4abf5282a,42,43),(0x7259622883787a4776460c,42,52),(0x213c66f05ba52e916b8ad0,42,53),(0x1e122b7064c2d312ba89a6,42,58),(0x23a46e649932573f289d7e,42,63),(0x11d4d66d6273caba623d4,43,43),(0x6787f86f8f4a60af73398f,43,47),(0xda7e6817b695fc28e02843,43,50),(0x37185c29eb88cff91fe30d,43,51),(0x71d2da453137afe9a843fd,43,55),(0x7d2fbf2afaad35e245af220,44,45),(0x7448c1fea4b5dab86271962,44,53),(0xe40a35e53debce0236eaa30,45,45),(0x3fb4ab745c1d14395b3ecac,45,53),(0x115e83476a3ad93a2907161c,47,63),(0x1c2ef15e46b7c554867c752,52,63),(0xa166a740942845780e3de1e,53,61),(0x10ce7143940bb2314be0d316,54,61),(0x745cd636667d3541f2cf2b2,56,56),(0xd3596724313b36f1f580dc0,56,58),(0x285550d5b9c5957e20ba908,56,63),(0x19db921ad898fe2e8fad898,60,60),(0x15274202bc14bcf5aa4da54,61,61),(0x2535f436e1ec725f6ceeba,63,63)]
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
theorem conclusion : AffineWireTree.Solves t3891 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3891

namespace W113Vega13.C08.N3894
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3894
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3894.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x869802a2c245c3f17a4,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13602012d0223020c020108]⟩,⟨2,0x107d73246b07fdfec6e0,0x20110101100,[.raw 2 0x3fd775f 8 0x13602012e020c04]⟩,⟨2,0x92b1188b2cfaa586100,0x10210101100,[.raw 2 0x3df775f 10 0x13602012d020c020106]⟩,⟨2,0x223455b238fb86fcf044,0x1210010001111,[.raw 2 0x1df7f55 10 0x13202013a012f012d06]⟩,⟨2,0x120376da7943f9d98f88,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013b02]⟩,⟨2,0x121d88f8e7af3c253ff8,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013b02]⟩,⟨2,0x1c0173115aae889dba74,0x1000120111100,[.raw 2 0x1fdf55f 21 0x2d3e3234022b021f141916181410020f6911013002]⟩,⟨2,0x3ee7bcbb8b8d7a8cbcc,0x110021001011,[.raw 2 0x35fdf75 34 0x133027d3e01af3d03c23901963401962f02ac2d0d2b072a01263c1901821803db17]⟩,⟨2,0x134be789b04e3dbef4f4,0x110012001011,[.raw 2 0x35f7f75 10 0x1330201390134012d06]⟩,⟨2,0x5c5e2dbd702ad0714c4,0x101201010001,[.raw 2 0x377ddfd 26 0x12d02283932342d33022b05275a24021528141610020d019615]⟩,⟨2,0x17f718bdf4daa5043ddc,0x120101011001,[.raw 2 0x37ddd7d 35 0x643e643c7d3701c8340196334b314b2f0b2b012801821d01c80c02de0303a919013902]⟩,⟨2,0x9f66563a13de4be2670,0x1200101111000,[.raw 2 0x1fdd57f 10 0x12f02013a0132012d06]⟩,⟨2,0xa0e0167d6f3d0e0321c,0x1100101211000,[.raw 2 0x17ddd7f 25 0x12f0201e13a4b374b35192c0d2b082a281e0a1b5a1603a913]⟩,⟨2,0x5254b325706556234f0,0x1002100111110,[.raw 2 0x1fdf557 8 0x135020c04013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3894.length) := [(0x1d597a7f4b1fdf94aa60,1,14),(0x6a8e9bf9ceb958e9fd30,1,25),(0x133f7428215db11e608,1,42),(0x213b0e527a7f0192f268,1,56),(0x4bd0b457dca916fc49b08,3,62),(0x8be143d5a6b0ae9fc928,12,26),(0x3e3357b740e610e2b03c,13,51),(0xe6a8542d1db29178c90,13,52),(0x7460cea389062f0978,14,14),(0x252d272302531b22d186,15,51),(0x1acd4165cb7450f3f1a,16,43),(0x8f7e57aa3657384134,17,53),(0x915f514b95caba626b2,18,47),(0x2a35c5ec03f9afacb14c,20,62),(0x5293442d3847dc188e0,22,35),(0xe5e690b18caea9821e2,22,47),(0x32ba985639af95b83cec,22,58),(0x16b029031b3b70c70d8,24,43),(0x63b76b9797f51e5f6f94,24,52),(0xe13e4d89c71c68a52d8,24,53),(0x9f68514c69466438c98,25,25),(0x482e507805cf7daf0fa0,25,51),(0x87dfd9f1b7a67e1bd568,25,60),(0x5a163f5420b962e27c60,26,47),(0xda254dd7751fa0177f0,29,35),(0x4012739e0489772e90c8,29,53),(0x6726b71053d40e675cb0,29,60),(0xa5d593dfc4228288da8,29,62),(0x46aeac0caad2c8ecbbe,30,43),(0x374211e5af41902a188,31,52),(0xf45174d929df68858fa8,35,46),(0x51592629f396733d1f6,38,51),(0x2c05641b4bd04dd0006,38,52),(0x7b4b7cd6e181c337d2,38,53),(0xdf41cb104d489ae628,38,60),(0x50683bd4f65e2b4ab02,39,43),(0x404689b5bcb2dde07140,39,58),(0x28493221bb9dcfaa8a,40,43),(0x377d247780817fc8c2,41,43),(0x64abb933f9e6c6e9c92,41,51),(0x652065169d3000012a6,41,52),(0x4bc9249486418821fc,41,60),(0x22ec3dde6e9abbfc0d,42,43),(0x28e866b17ee0f704c60,42,52),(0xab0b3faf1a8fef8f6a,43,43),(0x470a073b62d2eae2b59,43,44),(0xc7f7e7e8a4125905d7,43,53),(0x397354e67f11ab9bed7,43,58),(0x92045a33e6e64c78d1e,43,59),(0x249cb4127054a522091,43,62),(0x59097b332436e8b8679a,44,60),(0x12ab1dcd0f148a64b0616,45,46),(0x361ff2ada0003ae7db02,45,52),(0x44f74f28ef2b687a64bc,45,53),(0xb812ba4643bfb9f78905,47,51),(0xa8337fe0af3ff02152f7,47,52),(0x104bcecfc80b10b63c24b,47,53),(0x158eba2de60cbcb89aa2b,47,56),(0xe2e40ea853a6d7949300,47,59),(0x1a4539aa262b67a6985a1,47,60),(0x775a4f187ed492f08240,50,50),(0x2d08d42693f697c32786,51,51),(0x4a0ee872042b3840608,51,54),(0x3ec8d88a6f253558df1b,51,57),(0x1328dfb7aa70b2035dfc2,51,58),(0x618d5686173142ee8391,51,62),(0x46f19a43017ddf6067d2,52,61),(0x237b0e61a5a9d4329f1a,52,62),(0x34ec14a8e67e552a759a,53,57),(0x7bb779f92e403ffb12ac,53,58),(0x18e0e818de7ab9c2600c,53,62),(0x34f1eefbc857fd37044a,54,58),(0xf4b5651c8c404b3c813a,56,56),(0x1c8180fd3e157742ed142,56,58),(0x29817fdbfd806e212bb6a,58,59),(0xb58334792dbd00e90404,58,60),(0xf6ec5a210bb6d707eef2,60,62),(0x1190e0858e9d05b9fc88,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3894 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3894

namespace W113Vega13.C08.N3896
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3896
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3896.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xdb815dab671632dda0c,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013602]⟩,⟨2,0x34f833f92d5304760d48,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013b02]⟩,⟨2,0x18b5dc212321051b7758,0x110201010011,[.raw 2 0x35fddf5 27 0x193f143a1938142f012b64240220161d021902100a0d6917013b02]⟩,⟨2,0x3af77ae47c15828c0c6c,0x20110101100,[.raw 2 0x3fd775f 8 0x13602012e020c04]⟩,⟨2,0x7ab8cfbec7443ac8840,0x10110201100,[.raw 2 0x3dd7f5f 8 0x13602013e020b04]⟩,⟨2,0x3a731452cfadd8958228,0x1200101111000,[.raw 2 0x1fdd57f 10 0x12f02013a0132012d06]⟩,⟨2,0x23ae747c9eea5c95170,0x1100101211000,[.raw 2 0x17ddd7f 23 0x12f0202ac3a642c0d2b082a1e1f0a1e0a1b5a1603a911]⟩,⟨2,0xbf52d458902ed2b7374,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0x2f39b54ebccd2552e0b0,0x110021001011,[.raw 2 0x35fdf75 37 0x13302323d7d3a01c839193401962f01af2d082b022a012601fa240a19018218320e02de1b]⟩,⟨2,0x1e5e780c07ba20c30bf8,0x110012001011,[.raw 2 0x35f7f75 10 0x1330201390134012d06]⟩,⟨2,0x13f6af8822dccec01b14,0x120101011001,[.raw 2 0x37ddd7d 10 0x13f0131012d06013902]⟩,⟨2,0x25070c0a35e38d625b04,0x1210010001111,[.raw 2 0x1df7f55 10 0x13202013a012f012d06]⟩,⟨2,0x4602b649363887f58b4,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020139020304]⟩,⟨2,0x5881b4f23386974e5e8,0x1002100111110,[.raw 2 0x1fdf557 8 0x135020c04013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3896.length) := [(0x867f92337d946b1ca1f8,12,63),(0x140c823f69aadf34599c,13,60),(0xf5719f7d8e887591080,14,14),(0x2a878186e62e54ec3d08,14,52),(0x131560def597787db2620,14,63),(0x473187d27349611adf6,16,43),(0x5823acb8afe88ba3822,18,43),(0x35725f3a77fabb50d614,20,60),(0x1595ac492fe891d69da,22,43),(0x53fe6b64f496ed7a86b8,24,52),(0xb17d3ac9ac1c99106f4,24,60),(0x2ed31060ef4a74970f38,25,36),(0x5971334fce956c588e50,25,56),(0xe176127fee2ce3f3230,25,60),(0x27ed0c197494d7ad56e,26,43),(0x8e27d0060c32fbeab840,29,45),(0x407797c735a982ecb1e8,29,51),(0x7e4ccaf40184d23ab384,29,60),(0xd6a635a01512c690a24,30,43),(0x15afd6c1e1b4472aa4a,32,43),(0x3fa171506415a306f5ae4,36,51),(0x174a386b197c0ef10cae0,36,52),(0x10cc04ece673a517ae6c,36,53),(0x11b9a6acfc15dd1496dbc,36,56),(0x8164c5820bec563b5f20,36,58),(0x146e5468d866c0c3c2a44,36,59),(0x3b53104361a51d8417338,36,62),(0x5a91f574cd2b85af26,38,52),(0x943dc7f30b3cf6a082,40,43),(0x632a800fd20c10da6e,42,52),(0xca33dd57f280342fe4,43,43),(0x8221df7700eccf4792,43,47),(0x315aee4dfae74d14edb,43,50),(0x113da126b86d6a368e03,43,51),(0x45a7f2e7e264793ab8c,43,52),(0xe246a7551cb703f0bc,43,63),(0xfd75fe08fe6bfb6abca2,45,45),(0xbcc01388de69d811c742,45,52),(0x237a10c84c6bd4568ac6,45,55),(0x185050f5901eab66ff7ac,45,56),(0x1f3958f199af5476c847c,45,58),(0x77fe64087c529361ad56,45,61),(0x235fb3ddf3f528beca654,45,63),(0x89a2e6ee8d0add12829e,47,50),(0x57e27843423d11ca2043a,47,51),(0x1865977b43c5814a11a8e,47,52),(0x217184efb356c91505f4c,47,53),(0x18e1a1ec88aa5a5839030,47,56),(0xbd9db83434d742c23472,47,59),(0x3dacededb35063411df38,47,60),(0x22be318bcd22370a02c3c,47,62),(0xbd4d1ce63668f160926e,50,61),(0x394c4619d9cbc4052ef1e,51,55),(0x2af7b71fd1e9a30102446,51,57),(0x37a794c51d101ba966654,51,58),(0x1d6e7bace7997f720deae,51,61),(0x1289061d89d633624aab0,52,55),(0x71060dc5aa51d6f1116c,52,58),(0x596fa2d615cff94b3c02,52,60),(0xb0e1a90d6dafba96415c,52,61),(0xddf3b45cc2785f106f58,53,55),(0x1a16876aa3737736373b6,53,58),(0x174af4dfaff0021c862aa,54,58),(0x1610e898dcb5cb09b13f0,54,60),(0x1a37fb26480a3706fa2c8,56,56),(0x140bef914f6b676fda3d6,56,57),(0x2c983fa25e2ff422da250,56,58),(0xe56639b52b46046348f8,56,61),(0xe061992f54aa392e15ce,57,62),(0x33e30ecd37b9bab25b12,58,58),(0x1e2c6696bf1607306ca8a,58,59),(0x82a02e26dc627e7e2612,58,60),(0xe1239762b593d648fda4,58,62),(0x244c12098b1b9236d25c8,59,61),(0x703ea1e14a4dc61ee868,60,61),(0x661a9ea8bdbd95af14b8,60,63),(0x2ac9f423ae5482309a03a,61,63),(0x6f55419678f1ae78205c,63,63)]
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
theorem conclusion : AffineWireTree.Solves t3896 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3896

namespace W113Vega13.C08.N3897
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3897
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3897.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x447a55708aea780450c,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013b02]⟩,⟨2,0x1f9f4e3b29fcb956b1c,0x20110101100,[.raw 2 0x3fd775f 8 0x13602012e020c04]⟩,⟨2,0x19c411a9af7f207f278,0x10110201100,[.raw 2 0x3dd7f5f 8 0x13602013e020b04]⟩,⟨2,0x67092a761dec9d72d4,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013602]⟩,⟨2,0xa9934049b569dc11c20,0x1000120111100,[.raw 2 0x1fdf55f 27 0x193f193d0f39233419330f2f022b04190e180410040f4617013002]⟩,⟨2,0x2bc1bdff2ebfa37ac4c,0x1110010001211,[.raw 2 0x15f7f75 10 0x13202013a0134012d06]⟩,⟨2,0x9fa3be2690a6a512778,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013b02]⟩,⟨2,0x161e89033945104190c,0x110021001011,[.raw 2 0x35fdf75 31 0x1330207843f7d3d02ac357d34112b0726142132204619460f01aa0d078417]⟩,⟨2,0x34288a60c59b4f754e8,0x1200101111000,[.raw 2 0x1fdd57f 10 0x12f02013a0132012d06]⟩,⟨2,0x2c1a1768678c331d50,0x1100101211000,[.raw 2 0x17ddd7f 23 0x12f0202ac3a642c0d2b082a1e1f0a1e0a1b5a1603a911]⟩,⟨2,0x96396a6c987ef485c34,0x1210010001111,[.raw 2 0x1df7f55 10 0x13202013a012f012d06]⟩,⟨2,0x16489ee84ef047ca50,0x1002100111110,[.raw 2 0x1fdf557 8 0x135020c04013702]⟩,⟨2,0x10d421980e2f4c9a1f0,0x1101201010011,[.raw 2 0x177ddf5 12 0x13e013d012d020c08013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3897.length) := [(0x1af806b3c5294b9a5b30,12,50),(0xf3a9b04b4def5814314,13,51),(0x683e7619db2c25c5bf8,13,60),(0x1714adfbd6989a7494cc,13,62),(0x41908e4d5f1dcee3104,14,62),(0x5a86b778a8e8f2192f4,15,51),(0x3be57a4a11c89a15108,15,52),(0xe1b01fd7bd830ab886,16,43),(0x2ea0d8c7a376586b328,16,52),(0x199a938f0f37e3d1882c,16,62),(0x20648600c194ef1d46,19,43),(0xd72c4fe36d4a7a5cd0,19,62),(0xe46f086b041e6aa650,20,43),(0x21d8a966bc4e84079ec,20,58),(0x2d970c5132fc988fccc8,20,63),(0x83493f768a6067f13cc,22,51),(0x392a155e5e61e171ef8,22,58),(0x21d68731719b66364ec,22,61),(0x1b268da847860b85f2,23,43),(0xa8274aa3793b477b52,24,43),(0x2bbff85d5cc47e948424,24,52),(0x97f7bd31471448f086c,25,56),(0x8b2ca10d1b2a5f50374,25,60),(0x14b13d860c51408402ac,25,62),(0x25daac7941254937944,25,63),(0x207d341a1581cb34ed8,29,35),(0x4fc5029e5398557eee,29,43),(0xd4bb7d2134b4bc311bc,29,51),(0xd68736aae93e5086b20,29,52),(0x18d1d2b91371bad5a664,29,53),(0x24d39e8b98cd473f3d2c,29,60),(0x6aa26a39656c1b0a6e8,29,63),(0xfd8c790d7f3b72794bc,32,51),(0x122f731fa66c2a287434,32,60),(0x9563e9d919258c146e,36,43),(0x15e8e448fe4ddb4f35dc,36,56),(0xca096f74be2fc582eb8,36,61),(0x119df97310c8eaccfbc,38,51),(0x55a72be2ae6d68c717a,39,60),(0xb6382dd9ce59e2e33,40,43),(0x10ad45d479a5981e2c8,40,52),(0x1b82e820f60aa5283a,41,43),(0x2632081665bdcd27422,41,51),(0x17500d6a8d74ffdd302,41,60),(0xc02a33722df41542aa,42,51),(0x1fb28a55276db3da13,43,43),(0x28f53c5ce2192224007,43,47),(0xdd5b91b5e7f9cd1434,43,60),(0x3ed4291601b45b5c4d7,43,63),(0x2de66da73ccd529ad0b4,45,46),(0x81006225dfe1a07470a,47,47),(0x251fc745add8b6a46b52,47,50),(0x1d57b86fe6a9a8d15b48,47,52),(0x50d68d9c6019d9e19994,47,53),(0x288bef3185c5374a9eb0,47,56),(0x1a91e7fcdd884bb9a0ea,47,59),(0x416ccdf926386f6bab5a,47,60),(0x14c9866327fd00a4a94c,47,62),(0x2c0b8c5e7a5bfd0eb438,47,63),(0x4144347456ffb4c1c67a,49,51),(0x9fb21411c7bffa08b20,49,52),(0x16aaf5de9ac97543796a,50,50),(0x2561e5a1b3d2c114d13c,50,61),(0x66245728dbb7aa566a6,51,54),(0x1a16e026dc608957866,51,58),(0x4f2e5872aca87fe09f8,51,60),(0x9618e44f6cb294de9cc,52,61),(0x1c946ff2c77d3d1a1040,52,63),(0x1d6b54621cb2021dd25a,53,54),(0x10b9cd4bc7f3052fc030,53,55),(0xa7cce598007069fd026,53,58),(0xbdfba1278fef5f5fb16,53,63),(0x1df5a7d55a9268cc908,54,60),(0x2b6d24c1c7f7708641b6,56,56),(0x357fddb46e6e8874c528,56,58),(0x21bfe6ffdbf4054aac7a,56,62),(0x3dfa710a74f0dea504f4,58,59),(0x2fc93689ef04fcf6fe60,58,60),(0x27b8555e84eaf60e9634,61,63)]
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
theorem conclusion : AffineWireTree.Solves t3897 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3897

namespace W113Vega13.C08.N3898
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3898
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3898.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x315b8,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013602]⟩,⟨2,67880,0x20110101100,[.raw 2 0x3fd775f 8 0x13602012e020c04]⟩,⟨2,0x1d431,0x1002100111110,[.raw 2 0x1fdf557 8 0x135020c04013702]⟩,⟨2,52695,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013b02]⟩,⟨2,64389,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013b02]⟩,⟨2,0x1ca0c,0x110012001011,[.raw 2 0x35f7f75 10 0x1330201390134012d06]⟩,⟨2,25134,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13602013d020b020106]⟩,⟨2,61607,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013602]⟩,⟨2,0x262ad,0x1210010001111,[.raw 2 0x1df7f55 10 0x13202013a012f012d06]⟩,⟨2,48720,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,36016,0x1000101111200,[.raw 2 0x1fdd57f 10 0x13402013a0132012d06]⟩,⟨2,47940,0x1200101111000,[.raw 2 0x1fdd57f 10 0x12f02013a0132012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3898.length) := [(2291,0,0),(4865,0,1),(5503,0,2),(6193,0,3),(5496,0,4),(4835,0,5),(5383,0,6),(5226,0,7),(4899,0,8),(6141,0,9),(5632,0,10),(6195,0,11),(5946,0,12),(2509,1,1),(5292,1,2),(6388,1,3),(5735,1,4),(4732,1,5),(5244,1,6),(5045,1,7),(4802,1,8),(6040,1,9),(5465,1,10),(6074,1,11),(5649,1,12),(0x1e4486,1,14),(0xe00cd,1,45),(13882,1,55),(0xcfb2e,1,61),(1760,2,2),(4942,2,3),(5161,2,4),(6258,2,5),(4834,2,6),(6143,2,7),(6382,2,8),(4436,2,9),(4215,2,10),(5266,2,11),(5013,2,12),(1752,3,3),(3973,3,4),(6730,3,5),(5156,3,6),(5799,3,7),(6613,3,8),(3509,3,9),(4903,3,10),(4228,3,11),(5263,3,12),(2134,4,4),(6445,4,5),(5381,4,6),(6144,4,7),(6216,4,8),(4220,4,9),(5158,4,10),(4383,4,11),(5074,4,12),(1905,5,5),(5608,5,6),(4303,5,7),(4053,5,8),(6975,5,9),(5943,5,10),(6332,5,11),(5561,5,12),(2631,6,6),(5751,6,7),(5586,6,8),(5066,6,9),(4971,6,10),(4902,6,11),(4661,6,12),(2191,7,7),(4559,7,8),(6331,7,9),(5748,7,10),(5787,7,11),(5164,7,12),(1978,8,8),(6733,8,9),(6061,8,10),(5860,8,11),(5439,8,12),(1652,9,9),(4595,9,10),(3818,9,11),(4597,9,12),(2296,10,10),(5193,10,11),(5204,10,12),(2089,11,11),(5531,11,12),(3197,12,12),(0xe078f,12,52),(68747,12,53),(29842,13,51),(0x84a73,13,61),(52878,14,29),(0x1a263,14,36),(12417,14,43),(0x5b165,14,47),(0x2d226,14,52),(25128,15,43),(0x5f510,15,51),(86811,17,52),(21206,18,43),(0x618be,24,52),(87238,24,60),(47737,24,61),(430,25,43),(39971,25,61),(0xbb75c,29,45),(73565,29,51),(0x20d58,29,53),(63640,29,59),(0x33aed,29,61),(0x350fb,32,51),(0x1b7f3,32,60),(0x74494,35,36),(74089,36,43),(0x453215,36,51),(0x13cac6,36,52),(0x153c97,36,53),(0xe83c9,36,58),(78596,36,59),(0x2bf37e,36,60),(294,38,43),(1347,38,51),(1591,42,43),(13641,42,52),(36698,43,45),(58457,43,47),(31611,43,55),(9198,43,59),(16252,43,61),(0x8fdcf,45,47),(0x1182f1,45,51),(0x130e0b,45,52),(0x8b12c,45,57),(0xb79a7,45,58),(0x2111fe,45,60),(0x9c4ed,45,61),(0x1635fd,47,51),(0xc4af2,47,52),(0xfe187,47,53),(0x81c09,47,59),(0x236a95,47,60),(0xda487,47,61),(0x35a60,51,51),(0x12fb49,51,55),(0x19a0c0,51,58),(0xab33f,51,60),(0x2f063,52,59),(0x175ba1,52,60),(0x75eb7,52,61),(24321,53,60),(0x6f18d,53,61),(0x3b44b,54,60),(0x112dbf,56,58),(0xd6795,58,59),(0x340d6a,58,60),(0x16934d,58,61),(0x23bfa,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(329,![10,13,-32,-35,-25,38,-5,25,36,-40,-21,-21,-12]),(82,![12,14,40,-27,-12,0,19,-14,-9,-8,22,-25,-10]),(3666,![11,6,-1,11,-3,-3,-19,-8,-6,-7,2,15,40]),(485,![24,24,18,-33,-30,25,-12,13,13,-38,4,-40,6]),(1456,![7,18,5,-40,-1,-11,21,-39,36,6,-10,31,4])]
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
theorem conclusion : AffineWireTree.Solves t3898 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3898

namespace W113Vega13.C08.N3900
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3900
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3900.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x4dc90c43f5793f7e18,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x2237d00c3949198be10,0x1200100111100,[.raw 2 0x1fdf55f 8 0x139020c04013002]⟩,⟨2,0x264a43f830bb898a860,0x200100111100,[.raw 2 0x3fdf55f 8 0x139020130020c04]⟩,⟨2,0x7e3b1a627ab2f8e80,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013602]⟩,⟨2,0xa81238ee4596b5a898,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x1f6e2c4ee934c92ef18,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x20bc57a4e352f46d4,0x10210101100,[.raw 2 0x3df775f 10 0x13602012d020c020106]⟩,⟨2,0x39c83f090579f44830,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x2d4d00c095770a67a0,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0xf11f199d3f39ca02e0,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x40698e91a88da7c364,0x1010210101100,[.raw 2 0x1df775f 8 0x13102012d020104]⟩,⟨2,0xd5eb6fe71aee02c948,0x1001010121100,[.raw 2 0x1f7775f 27 0x19395038193619351934012b0220021a0218200e5515012e022404]⟩,⟨2,0x16ff2da6e66bc3c4290,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xe758399a564cd489f0,0x110121000111,[.raw 2 0x35ddfd5 27 0x19340b2b012a03c2240a1f641e6e1b0a105a0e0a0d048d15013802]⟩,⟨2,0x5ea06ce3dcdcb0cc28,0x110101020111,[.raw 2 0x35ddfd5 27 0xa390f34012b0a270a240220021e0a1d02100c0e0a011e17013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3900.length) := [(0xbe4a470619a6427ca30,3,35),(0x1d986902775a96dbec8,3,43),(0x874dc0f2b67dca39af8,3,46),(0x6c12a550b292f4ea408,12,14),(0x803b13f5a999491e18,12,43),(0x38b54997be3e8cf2956,13,51),(0x16fb3a08d5a3e75a6e0,14,18),(0x135b75e17197dff4560,14,22),(0x1ccbc73d13542ac5700,14,45),(0x3125e3d0caeeb848ada,14,51),(0x8f244e502fe3c36fd0,16,51),(0x4d52af315504a0bea8,16,52),(0x27ba76e32901d4f955c,17,52),(0x1f410b6c823fcfba78,18,43),(0x2537c9d20cb09fc1994,18,51),(0x4b036232544fd57958e,18,52),(0x348187bdc44034a418,18,53),(0x2449111bd1f6bbc918,18,56),(0x156c70cdda7c6446098,18,57),(0x12a5fa5bdfd75645558,19,51),(0x65698b4d9be14a170a6,19,52),(0x8008313cfb613d4b60,20,25),(0x2bc1a1a84f92f9517bc,20,51),(0xa01cd276a1b218fbd48,20,52),(0x2d667330749c5b1e908,20,56),(0xe1c6d2d4442f3d70ac,21,45),(0x142227c320c0afb1f60,22,35),(0x5dba8a7a36a1dc0d864,22,45),(0x13c3ca41f02932c538,22,51),(0x1504791f85abedca190,22,57),(0x4ac905a4289aec72c50,24,35),(0x51fb967b10c3a566c0,24,47),(0xaf59a99c58fba8f608,25,55),(0x17a0335ff1294732396,25,56),(0x2aadedad5d92d2a2fe,27,51),(0xd8d61994a27fa2a01a,28,51),(0x2f4e60edb9f72a6d9f0,29,29),(0x3303eb5e857ada2eaa8,29,36),(0x357bbef688ac32090ec,29,45),(0x17a0335ff1294732396,29,52),(0x4b1070b515b063428ce,29,56),(0x31ce0ecd0d841ea033a,30,51),(0xf6907c0a3bcd4a1610,31,35),(0x17e78bb727f4bf221f0,31,51),(0x2ca88f4f41eb3aa8960,32,36),(0xbbe455a552c9b6c148,33,47),(0x1ab3616b39f8c849e18,33,51),(0x1829d6bf6a91723b948,34,57),(0x18e8ffb041a343e2a84,35,43),(0x1a1d06fbe443c0ef930,35,50),(0xf217fbfbe05186901e,35,52),(0xa6e2690f7c01f8f6e28,35,53),(0x2ceede2bf83043850ac,35,57),(0x137a3210f9919b2787f0,36,57),(0x9af77caa7dcdae9ff7,38,51),(0x357ed1a97457195677,40,56),(0x4758e2a321b7261868,42,52),(0xde4bb61aac6459b1ac,42,57),(0x125fd3d3fc43ea10c,43,43),(0xa8c7391c838b36e398,43,45),(0xd5104f4f71b607d198,43,47),(0x67b7a7e21fc328fad7,43,56),(0x5bb6ed893495a5f2b63,44,52),(0xc31e1954ce56b4ae28,44,53),(0x8d1542a973d78d138c8,45,46),(0xdac993137fd682b46c6,45,53),(0x24c1ac98820a3cd40ad2,45,55),(0x610471027bb063628c3,47,52),(0x38eee79f336d0eafe12,47,56),(0x15498b69264f8703dd74,47,57),(0x109b9bdd75298a4847c7,52,55),(0x8e8876adea6276ccf70,53,53),(0xdd40fbfa75a65d819c8,53,55),(0x690cccb62a62a80c188,54,54),(0x73b9de09dc64e36524,54,55),(0x2797e415baccbdb153c,54,57),(0x49fc0005a29f59486e8,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3900 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3900

namespace W113Vega13.C08.N3902
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3902
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3902.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,81995,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013602]⟩,⟨2,71308,0x110101020011,[.raw 2 0x35ddff5 10 0x12e0224040138020204]⟩,⟨2,0x25f26,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x47dc0,0x100102111100,[.raw 2 0x37df55f 10 0x13a0137013406013902]⟩,⟨2,85491,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013602]⟩,⟨2,18238,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x2cf06,0x1011012000011,[.raw 2 0x1d77ff5 10 0x13902013a0137013406]⟩,⟨2,22911,0x1001010121100,[.raw 2 0x1f7775f 10 0x138020204012e022404]⟩,⟨2,27278,0x1010210101110,[.raw 2 0x1df7757 23 0x193919340531012b1927022102190c1416105513012d02]⟩,⟨2,5644,0x110101020111,[.raw 2 0x35ddfd5 27 0x233a3734042b232732240e20041e241d041b08102e0e7d17013802]⟩,⟨2,17625,0x110121000111,[.raw 2 0x35ddfd5 25 0x19340b2b012903c2240a1f641e6e1b0a10640e048d13013802]⟩,⟨2,35675,0x101101010002,[.raw 2 0x375ddff 27 0x12d020f39143405331e32012b0f273c243c231616021504105a17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3902.length) := [(3068,0,0),(5512,0,1),(5736,0,2),(6081,0,3),(6373,0,4),(6325,0,5),(6257,0,6),(6350,0,7),(6146,0,8),(6088,0,9),(6309,0,10),(5790,0,11),(5597,0,12),(3021,1,1),(4692,1,2),(5775,1,3),(6455,1,4),(6863,1,5),(6077,1,6),(6598,1,7),(6158,1,8),(6286,1,9),(6659,1,10),(5136,1,11),(5313,1,12),(0x19561e,1,45),(0x2d52fa,1,57),(2749,2,2),(6623,2,3),(5927,2,4),(6505,2,5),(6037,2,6),(7134,2,7),(6003,2,8),(6315,2,9),(6171,2,10),(5740,2,11),(5811,2,12),(3095,3,3),(5876,3,4),(6179,3,5),(6009,3,6),(6137,3,7),(6700,3,8),(5552,3,9),(6350,3,10),(6323,3,11),(5830,3,12),(0x27b211,3,52),(0x41680e,3,58),(3240,4,4),(6109,4,5),(6291,4,6),(5925,4,7),(6034,4,8),(6202,4,9),(6164,4,10),(6065,4,11),(6034,4,12),(3099,5,5),(6227,5,6),(5922,5,7),(5786,5,8),(6511,5,9),(5874,5,10),(6243,5,11),(6433,5,12),(2969,6,6),(6253,6,7),(6185,6,8),(5998,6,9),(6140,6,10),(5973,6,11),(5882,6,12),(2768,7,7),(6445,7,8),(5842,7,9),(6177,7,10),(6628,7,11),(6333,7,12),(2809,8,8),(6896,8,9),(5686,8,10),(6531,8,11),(7322,8,12),(2622,9,9),(6728,9,10),(5797,9,11),(5021,9,12),(2832,10,10),(6433,10,11),(7012,10,12),(2985,11,11),(5801,11,12),(2567,12,12),(0x488f2,12,56),(8402,13,43),(0x2cd3b,13,45),(0x29221,13,51),(0x2519c,14,18),(0x817ff,14,34),(9938,14,43),(0x21cf1,14,47),(0x5f1be,14,51),(0x1f984,14,53),(18193,16,43),(0x7723b,16,51),(0x9ae9b,17,45),(36560,18,43),(0x44d01,18,56),(47,19,43),(77859,19,51),(0x39ad9,21,45),(5015,22,43),(0x2b4a5,22,45),(0x38698,22,56),(0x215d6,22,58),(8942,25,29),(0x1c8d4,25,45),(49328,25,46),(0x2da92,28,45),(24379,29,43),(0x32ac0,29,51),(0x36c66,29,58),(56695,30,51),(0x5374b,32,36),(0x92e42,32,51),(0x3aa21,33,35),(0x67632,33,45),(0x33703,33,47),(0x430cab,34,52),(0xd01a1,34,56),(0x87602,35,36),(43840,35,43),(0x36a851,35,58),(0x137ea1,36,46),(62024,36,51),(0x2ba14,36,53),(0xdd449,36,55),(0xe52eb,36,56),(27852,43,50),(20922,43,51),(19962,43,55),(62665,43,56),(1406,43,57),(0x649f6,45,46),(0x5f39c,45,47),(0x4d172,45,52),(0x84125,45,57),(0x4a11a,46,57),(0x25e2d,47,51),(0x6fb2b,47,52),(0x116e4f,47,53),(41106,47,57),(0xe7be0,51,55),(0x5c031,51,58),(0xf079c,52,53),(0x1d65a7,53,55),(0x1bbf14,53,58),(0x196a54,54,58),(0x5c9f9,55,56),(0x6aa34,55,58),(0x160dfe,56,57),(0xfd88b,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2904,![15,27,3,-3,2,-22,-16,6,0,5,-22,21,40]),(232,![9,40,1,-10,12,16,13,-20,-31,24,-5,-17,-11]),(42153,![1,-4,4,2,-1,1,1,0,-2,0,-1,0,-2]),(1315,![12,-40,37,20,-13,9,12,0,-17,3,-7,0,-23]),(881,![18,40,25,9,4,-7,18,-25,-38,36,-22,12,30]),(1544,![9,27,40,-17,-5,-2,0,-33,27,-33,13,11,-18])]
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
theorem conclusion : AffineWireTree.Solves t3902 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3902

namespace W113Vega13.C08.N3906
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3906
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3906.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x565f770659f044e13947fd1e6,0x120101010011,[.raw 2 0x37dddf5 16 0x12e022404013d013a01350223020c0a]⟩,⟨2,0x444fe2610ad532164638d7e64,0x120100111100,[.raw 2 0x37df55f 25 0x233d0f35142e012b462216200214021102103c0c4b15013902]⟩,⟨2,0x2f5271ec0a5a5112cef40d42e,0x10210101100,[.raw 2 0x3df775f 10 0x13602012d020c020106]⟩,⟨2,0x37765643be09cf342420fe68,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0xfc8d3e4f7f43fdc4748ebd42,0x100102111100,[.raw 2 0x37df55f 14 0x13d0134012d022302010a013902]⟩,⟨2,0x1887c7ddcee7d8e0e0566f77e,0x1011012000011,[.raw 2 0x1d77ff5 14 0x13902013d0134012d022302010a]⟩,⟨2,0x3b7ab1189a59180d02f09b4a2,0x1100101211000,[.raw 2 0x17ddd7f 17 0x12f02193d19391935012b012a3223190d]⟩,⟨2,0x4c071d9a26555bc161a021fc0,0x101201010001,[.raw 2 0x377ddfd 19 0x12d0214391434012b0f27021e0a1410103c0f]⟩,⟨2,0xb303705cba4c756ff2855dd8,0x1110010001112,[.raw 2 0x15f7f57 14 0x13202013a0135012d022402230a]⟩,⟨2,0x1a186950aeccd953a3e531e48,0x1010010101112,[.raw 2 0x1df7757 27 0xf39143405331e32012b0f273c243c231616021504105a17012d02]⟩,⟨2,0x83d2f1e75177a85bb8b9abe4,0x1010210101110,[.raw 2 0x1df7757 19 0x14391434012b0f27021e0a1410103c0f012d02]⟩,⟨2,0x8b84e60176080b7429f587ae,0x102101010001,[.raw 2 0x37dddfd 14 0x12d02013d013901350223020c0a]⟩,⟨2,0x1ddaa865f3e7714f1ed1ccf5a,0x110101021100,[.raw 2 0x35ddf5f 17 0x13d0134012e061938012b012a32011909]⟩,⟨2,0x13b5f5309ec545b64c69c4586,0x1001010120011,[.raw 2 0x1f777f5 17 0x1938012b012a32011909013d0134012e06]⟩,⟨2,0x2f0708731bdb603416452e700,0x1011010200011,[.raw 2 0x1d77ff5 16 0x139022204013d0134012d022302010a]⟩,⟨2,0x280c401332020141dd030d4d8,0x11010200111,[.raw 2 0x3d77fd5 17 0x193d19391935012b012a3223190d012f02]⟩,⟨2,0x209ab82fbfb2891cf6102dc00,0x110101001112,[.raw 2 0x35ddf57 13 0x13b0201041938012b012a1907]⟩,⟨2,0x7d8f0109ff99427b951c943c,0x1101021010011,[.raw 2 0x177ddf5 27 0x1e3d19380532192f1e2d012b0e190211140e020d6e013c17013602]⟩,⟨2,0x2b975c775780835491281effa,0x1001201110001,[.raw 2 0x1f7d5fd 25 0x3c3a1936143523340f2d012b1e221a1302115013013d020104]⟩,⟨2,0x197e3b5e22cd2eea644fc9656,0x1001010121100,[.raw 2 0x1f7775f 27 0x193d373819351934012b32230220021a0c18160e5515012e022404]⟩,⟨2,0x1e23e1eb1b26a0d1fa577d4,0x112011000001,[.raw 2 0x35f5ffd 8 0x137020135020c04]⟩,⟨2,0x1920d4864caa709ae4d6f58fa,0x110120001110,[.raw 2 0x35dff57 29 0x13d0201047d3c193819371934062b062a052601fa233c19321703a915]⟩,⟨2,0x210db7d20ae64d4662656beae,0x1001010112000,[.raw 2 0x1f775ff 8 0x13802013b020104]⟩,⟨2,0x544739a1adbfb9cbb2207f18e,0x1001020111000,[.raw 2 0x1f7f57f 25 0x1380219340b2b012903c2240a1f641e6e1b0a10640e048d13]⟩,⟨2,0x18bb1eed94e45b6938b41bdc2,0x110210000111,[.raw 2 0x35f7fd5 17 0x193d012b012a32011909013a0135012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3906.length) := [(0x60722de3358f5ac69a2fd0f32,13,51),(0x4312887fbe095c2dbe3c8c2f4,14,19),(0x8a2783cf392db446558047cc,14,22),(0xe1e85ba52777962ed01c7ce4,14,50),(0x8a4c0bc9fb82fdabc95e77672,14,53),(0xa177b35d8bf84336107788af4,14,59),(0xd24c70705988942316b049a6,15,53),(0x61ca065af038041722486b892,16,52),(0xd35689b9cb2baa2ce53fc3cd4,17,45),(0x13d3a1afcdbdae366f930485e8,17,47),(0x710182b7666873451cbaca46,18,43),(0xaeeca868f9f896dc519fdf77e,18,60),(0x405b68e68ad7ce1a9e69ee8c,19,35),(0x4a798de5fc79ffc80c341953a,19,45),(0xe8166eb3b3914e7e6179ceec4,19,56),(0x1404db1f0a997e181fbfe8284,21,61),(0x835f44abb967a651a5b417c6,22,43),(0x3bd598d39ac32145a8940300a,22,53),(0x16b20ec215bea62c43994e724,22,61),(0xdd8709db4ed4c348c8a7112d0,23,35),(0x8b322c18c1a930e8340bbdb6c,23,61),(0x8c7473d5025aacc5495d76ee8,24,35),(0xd662dac0aa9273d43f66d3da6,24,56),(0x2760ed457e947a3b14009848,25,56),(0x3de72b5827134462606b35d2c,25,58),(0xe3e324367130ce2fba6a0a3ac,26,35),(0x3b5768df5f6b3dc35f73986ec,26,56),(0x64aef4706fc7ff2ab8e22c55e,27,58),(0x1e066bb31f43812afd52c9a08,29,29),(0x9e82a4636347d20c50a23f84,29,43),(0x879b0f961577a99ba518501d8,29,45),(0x6daf0d4f25107f8784e6bb1e,29,51),(0x1ca01b740d2bb0ff9fb8ce292,29,58),(0x13abd0093f8c7d07bfb54a52,29,59),(0x73d662c1f0e664a53826c12b0,30,35),(0x6ea6dcbd65deaeedc1f7b8d04,30,61),(0xa7fa8d17b2aaad754018ce05c,31,35),(0xabd8573a4f97ec99050c20096,31,61),(0x399ea437a254ff490e5e5480,32,43),(0x12bf85d0d2b0414856ba0fd5ac,32,47),(0xc1ad4cfe5ce0e67980b54b986,32,53),(0x16cf2012c758f9b7c85402fce,32,59),(0x11d0a471cc9646d9b3615c5aa4,32,61),(0x3f3db91a95bc0d8456c90e0c,34,43),(0xe48b2d0fd46c02a068fd118e,35,42),(0x57a0fa851f112137ce021dc0,35,43),(0x28ab7dba4edc29644f5c667e,38,51),(0x96516d0c473898b8844e18fb,38,53),(0x5bfdc771fe2680ff7e54dae2,40,53),(0xde15415287b218ee186a265c,40,61),(0xc8b8c5b6127446226f3e4e03,41,51),(0xa0765cb3ed3e6ca227dd57a,42,45),(0x1737dfaf1040e96111b2107ec,42,53),(0xd061d387e0b2e4209d06feff,42,60),(0x66929e7233eedc4568bf015,43,43),(0x19b9a1223f2781c61eff3fe0e,43,46),(0x13e89a871346c3783644b81bd,43,47),(0xa39d560abbacbff5502589d2,43,53),(0x2742620dd316a1bb832f85340,43,56),(0x13c11a07c546d81d5f9aa8ef2,43,59),(0xc0d12521c9746d956d173f419,46,47),(0x1765dc8db8d95172a4fcb0827,49,61),(0x1fbddfdbcdca521a8338e408ff,50,50),(0x7bee70b0e68deebc03bc36699,52,61),(0x71813526740fb0f9d59f2f9d5,54,54),(0x1a1eb89153dbde168b2d318526,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3906 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3906

namespace W113Vega13.C08.N3908
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3908
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3908.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x13c2909b7ab92bffeef27b0,0x1101001210011,[.raw 2 0x177ddf5 25 0xa3e0a3d05380533052e052d14230613040e0a011e15013602]⟩,⟨2,0x6e3f3ced39e4ca4bbb766e8,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x6a4bbb83e860484b5841954,0x211011000011,[.raw 2 0x3d75ff5 6 0x13002013e02]⟩,⟨2,0x176725a036eb41480d9a464,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13e02013002]⟩,⟨2,0xa2dad72a09850e0d1ae6fbc,0x2100100111100,[.raw 2 0x37df55f 6 0x13e02013902]⟩,⟨2,0x452fb86b7111b873721bee0,0x1110010001112,[.raw 2 0x15f7f57 10 0x13202013d0136012d06]⟩,⟨2,0x14f6b020f3210f260aaba38,0x10210101100,[.raw 2 0x3df775f 10 0x13602012d020c020106]⟩,⟨2,0x2ca82f3dc990eb5c86c00e8,0x1101021010011,[.raw 2 0x177ddf5 10 0x13c020b020106013602]⟩,⟨2,0x3141c224b37b422ed591630,0x1001010121100,[.raw 2 0x1f7775f 10 0x138020204012e022404]⟩,⟨2,0x1d272fd5f83e1bbe78ef4e8,0x101201010001,[.raw 2 0x377ddfd 23 0x12d02193919340531012b1927022102190c1416105513]⟩,⟨2,0x1b0b112cccc1de8013ddb30,0x101101010002,[.raw 2 0x375ddff 27 0x12d020f39143405331e32012b0f273c243c231616021504105a17]⟩,⟨2,0x40bd9f699f2504597f0250,0x110101001112,[.raw 2 0x35ddf57 13 0x13b0201041938012b012a1907]⟩,⟨2,0x1ba5a5b4bef07bdbb9f4868,0x110011002011,[.raw 2 0x35f5ff5 10 0x13302013e013a013506]⟩,⟨2,0x3a22786f32e19b7e360b574,0x1001001110012,[.raw 2 0x1f7d5f7 10 0x13d0201360132012d06]⟩,⟨2,0xb1be5c28a38533b1b95fe8,0x1010010101112,[.raw 2 0x1df7757 27 0xf39143405331e32012b0f273c243c231616021504105a17012d02]⟩,⟨2,0x4985756c4fb7130f9d58eb8,0x1010210101110,[.raw 2 0x1df7757 23 0x193919340531012b1927022102190c1416105513012d02]⟩,⟨2,0x5285c5295c4721c695c55c,0x1001020111000,[.raw 2 0x1f7f57f 27 0x1380219340b2b012a03c2240a1f641e6e1b0a105a0e0a0d048d15]⟩,⟨2,0x14923bac69e0311a60a3fdc,0x1001010121000,[.raw 2 0x1f7777f 25 0x138020a350534012b1e240620021e061d02100c0e0a011e15]⟩,⟨2,0x49fc576f832a9eec0c90ce8,0x1001010112000,[.raw 2 0x1f775ff 8 0x13802013b020104]⟩,⟨2,0xf9ab811e2a20d5ec4f0b8,0x110011001012,[.raw 2 0x35f5f77 15 0x13302193e193a1935012b012a190b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3908.length) := [(0x41bff68bf09bf2562f7fdcc,13,56),(0x3e5460cb8d6c10d8ef25ef4,13,58),(0x48ef8f9a7c7758acb863b78,14,45),(0x14e1a302faa4bb38c69153c,14,50),(0x5ffab4be04bec96a5725000,14,51),(0x11cba1d770355b7f361e55d4,14,53),(0x148864ae5b0d163977b61f14,14,59),(0x12513f15a5a4c1cc4a6c0194,14,61),(0x856d37affe6dd17f19109e,16,43),(0x246136756fd6578284d534c,16,52),(0x99453e0b1820e193120c7c8,17,45),(0x48b939e54297697a4bd48e4,17,61),(0x5fc0150b6b22c68bef79d78,18,35),(0x11f3516da00a6569a74fdc0,18,43),(0x7f9b035bc43a72dd166d66c,18,52),(0x33bae6897078202662ed860,19,52),(0x2209e528d39e4cf7f79e76,20,43),(0x1f3f1df88dd97b99112c928,21,56),(0x686ec28beaff22e997a46b0,22,35),(0x5421945984749382e514a,22,43),(0x8d829e58e1eeeb42a2d0cd4,22,52),(0xa49a9ec4d4cbb652b50e7fc,22,53),(0x3552e6b8744fd04c95b69624,22,60),(0x7483e71b619eaa0edb5a520,23,35),(0x6c77d37d76c0cee81b0992c,23,56),(0x4fcd363724de97fdc9d8468,25,58),(0x60a4ea9d9dc9f537f0318f4,26,51),(0x5ede41b8a7ca960c9578f3c,27,51),(0x426943add54c46329b84080,28,51),(0x13f4f52a90f3999328dc4e0,29,29),(0x308286bfae2d6ddc7c488a0,29,32),(0x12abb4e416898325ab53d48,29,43),(0xb7b061273cbc99304cb62d8,29,47),(0x7ba2b47d69ded59c1f610d8,29,52),(0x4c02b4884be54747759dbdc,30,51),(0x33a5f977259dcb0f17f88f0,30,59),(0x496ffdb3159cbbbbb0dbb20,31,35),(0x40c4ae516737dc8a77eec28,32,47),(0xd6ad1254db45c6ec12661a8,32,51),(0x81b8f63f73b262a27bf7384,32,53),(0x279a3b9308748c20a9c8e48,32,58),(0x45816bce7e35deeed725350,32,59),(0xb6bca0e8b1c813d266ad3a4,33,51),(0x147d5fb80478ec88fb2e670,34,43),(0x1f13376f0ff02f9bba34be4,35,42),(0x16dd9873cf6ddf63485123e,38,51),(0x17db45a3b82bfb14b757de6,38,53),(0xbffde5121d08ae88f72c7e,38,56),(0x1bb753159ffa9ecef4e8142,38,58),(0xd2f14ed06362e4d06d0344,40,53),(0x1b1304cac05690f02752a64,41,53),(0x10585909251d76df12c466,41,56),(0x7e387ba790b4e92a6669d4,42,53),(0x18779d25e98af68aadd81a3,43,46),(0x254df8c204b057d14f5f17b,43,47),(0xf1a9d22c936d5b4db926a4,43,55),(0x3d5157def082dbc2b8b961,43,56),(0x18adea4149ee0cf94e7baf6,43,58),(0xe7c7c4e12b6cac35ba62e5,43,62),(0x3169c2f38afcce0f5bbb1130,45,45),(0x1dc3b6e9405d60e064111538,45,55),(0x69035d33bbf690627fb1e28,46,51),(0x1169fb6c53ef762dfd93b8be,46,58),(0x4b860e7841e716ecc6bae5a,46,61),(0x823a58f7cce509573bf45c8,47,47),(0x2cd946ad9485f2c3236d87e0,50,50),(0x161b108e9404f1d7d7d916d8,52,62),(0x223ede538152c3c4a4553d48,54,54),(0x1871196fa1e322da5cc1b830,58,60),(0x2af36a47a9e2c0be475fcdd2,59,62),(0xb738321a0dbb58f478f684a,61,61),(0x3dcf45724fe6cf920a566866,62,62)]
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
theorem conclusion : AffineWireTree.Solves t3908 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3908

namespace W113Vega13.C08.N3909
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3909
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3909.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x4ba48945d01dbd21cd76cccc,0x1100120111100,[.raw 2 0x17df55f 12 0x1380224020b020208013e02]⟩,⟨2,0x3f85cca73c1831ecf9a9770c,0x11012000011,[.raw 2 0x3d77ff5 8 0x13e020134020b04]⟩,⟨2,0x542bdc9eb6a9de44fca7dc,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xf27f581315de200fbf1cb54,0x110101020011,[.raw 2 0x35ddff5 10 0x12e0224040138020204]⟩,⟨2,0x37bc8ee6add2caa01b14a8f0,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x3a6345392550937c05489bc,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x32f206582730d7a62113c4bc,0x1110010001112,[.raw 2 0x15f7f57 10 0x13202013d0136012d06]⟩,⟨2,0x1054f9ed278292d9cd60fa38,0x1100102111000,[.raw 2 0x17df57f 8 0x12f02013e020204]⟩,⟨2,0x19079a8795cd931f0ed4bdac,0x101101010002,[.raw 2 0x375ddff 25 0x12d020f3e143405330f32012b1e241e23101602150a103c15]⟩,⟨2,0x1ca7c269a88f54e6e2311384,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x13d020136020b04]⟩,⟨2,0x191d942eb60bd005dd2a03a0,0x101201010001,[.raw 2 0x377ddfd 23 0x12d02193919340531012b1927022102190c1416105513]⟩,⟨2,0x23371254eada6aaf47e54e98,0x1101021010011,[.raw 2 0x177ddf5 10 0x13c020b020106013602]⟩,⟨2,0x56fc53d30d16648a45f7018,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13c0201040136020b04]⟩,⟨2,0x15b982a3f3a4faa24fce3a04,0x1001010121100,[.raw 2 0x1f7775f 10 0x138020204012e022404]⟩,⟨2,0x27db5bc352b03d42a9e0ff1c,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0xa77d7438622bd9c838361e8,0x112011000001,[.raw 2 0x35f5ffd 8 0x137020135020c04]⟩,⟨2,0x55151c12ca8335130b7bbe4,0x1010010101112,[.raw 2 0x1df7757 25 0xf3e143405330f32012b1e241e23101602150a103c15012d02]⟩,⟨2,0x53359204e05c451b99908d4,0x1010210101110,[.raw 2 0x1df7757 23 0x193919340531012b1927022102190c1416105513012d02]⟩,⟨2,0x38424c64d08d0e374c97d34c,0x1001020111000,[.raw 2 0x1f7f57f 27 0x1380219340b2b012a03c2240a1f641e6e1b0a105a0e0a0d048d15]⟩,⟨2,0x17563981249ee1eba08ee67c,0x1001010112000,[.raw 2 0x1f775ff 8 0x13802013b020104]⟩,⟨2,0x39338bdf97058ddcf7a143f8,0x11010200111,[.raw 2 0x3d77fd5 34 0x1c83e193701c83601e135092b042a192701c82303c2220a1501820e03c217012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3909.length) := [(0x12c4301e7bf6fc8bef11cb04,13,51),(0x9f16cb6ff9c11605e9002cf4,14,50),(0x6292f42665bf92eb7804f0c,14,51),(0x98b8c2aec2062518b4c2ea5c,14,53),(0x415e613567769663cf062d58,14,59),(0xaf29040e9cc07ff9198b5cc4,14,61),(0x2217f67c4c0ff6f898d65a0,15,43),(0xa3b9354cebc888957bfe4c,16,16),(0xa82beebe715dc4bc0ccf4fc,16,43),(0x60021b368b00dcf02a4cedac,16,53),(0xc9b305671966cadc643e7cfc,16,54),(0x35b996a93fd2cb653bbd2efc,17,17),(0x76097bd35a49480bae2b660,17,43),(0x10c6e3894e38d96849433efa0,17,47),(0x2856b83a1785a52d8a4a96e0,17,50),(0x2ad095d60a39ab790086f7c0,17,56),(0xbe78a11e1cf12372955cbdc,18,43),(0x1467f409cc2952adbe34a8b8,18,60),(0x200466de0be3a5aeebba8a7c,20,52),(0x189823c833fd4dff6cc5a0a8,22,25),(0x79bdc5773b3aabbc3e50ae0,22,43),(0x24953855c941a7128ba6e6f8,22,52),(0x120c7e6b6a43d4fc15a2a8180,22,60),(0x57d210e42be8d76fba653224,23,56),(0xf2cc96a70b32ee5f3bed20,24,56),(0x9b160c79bd58f6de6552c64,25,45),(0x94373e310d981357cb1ce334,25,53),(0x32aa271d26168cac548cd4a4,25,58),(0x8c7c82de4a9406f547d6f9c,25,62),(0x197db720c126ecd2b398cd84,26,50),(0x5a3836c04f7e6072777e9f4,26,53),(0x334fb226e5533a425b5fb7b8,26,56),(0xb5343c7313605645dcddf50,29,43),(0x3ec7fb6dd2b6209fb20e9ed8,29,47),(0x46dbb7f1970a26e37ab92214,29,52),(0x1232a993688549ba6cd6b98,30,34),(0x5707c7f425db66dfc4f94224,30,51),(0x5db7dca017e13be9f6189eb0,30,53),(0x30bcbd87098475397947e194,30,59),(0x136f35d3e72699b177e0c93c8,31,35),(0x448ecc04849c52314c700e0,32,43),(0x2994dfe97de7e2b23d97501c,32,51),(0x11bab6d666b604399be61b18,33,33),(0x6a2f17378e9e353ede033074,33,50),(0x70e337e53cd69737a2954e8,35,41),(0xb1777f83bc3d45311324284,35,42),(0x265f8cbac2a0aa1a4649378,38,47),(0x459754c9b6500bceef2d28c,38,51),(0x41e590cfd7cf691b883da22,38,53),(0x8a4ecb33a68685245a6fbf4,38,56),(0x6d5cc796d1527bfcead3c16,41,53),(0xbbd49893b2c9faf1a438642,42,45),(0x36b33bc4d04ae0bf2cdfa26,42,53),(0x1161aafe82a98fd7877ec16a,42,62),(0x3c20434f46b9bada284991,43,43),(0x11c0088654b678baab3e25e8,43,46),(0xfd1519042e93d06aa456780,43,47),(0x3be6dc87d9a6b24ce8116ea,43,50),(0x1893a4d04e54937564ad47e8,43,56),(0xafdd65710bddbc2c265aab2,43,58),(0x231a12fce490451fb4b673442,45,45),(0x4fd2cea8f7c5d42a4ea55c2c,46,47),(0xc3e0d2bd3aa8f080045f51b2,50,50),(0x94ab8ffa72fe2a862ff4b20,50,52),(0xa44746dc52a10797bf30eeac,51,55),(0x5b8b11c1d88c8443bdc82aa4,52,58),(0x6b830febe48d76a401d3a0d6,54,54),(0x8dae64e79263a3d0d1f7d37e,58,60),(0x6662c59346c874999bad7d90,60,61),(0xe285210dd528f542ef487af8,61,61),(0x1d65b40bd70b11a151164cfdd,62,62)]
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
theorem conclusion : AffineWireTree.Solves t3909 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3909

namespace W113Vega13.C08.N3910
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3910
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3910.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x15312a31d64675ab902e8b30,0x110101020011,[.raw 2 0x35ddff5 10 0x12e0224040138020204]⟩,⟨2,0x9ccd03a690a2c6c1639fdd40,0x120100111100,[.raw 2 0x37df55f 11 0x193c012b01261907013902]⟩,⟨2,0x4a476f8dd18b9f2343d3148,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13602012d0223020c020108]⟩,⟨2,0x17bb443ff5d58ade42882bd8,0x112011000001,[.raw 2 0x35f5ffd 8 0x137020135020c04]⟩,⟨2,0x49ab867a041fd966adf4298,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013602]⟩,⟨2,0x176e3dd55a7e93917e697110,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xb8d36c1a6df51a9a1db90d0,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013602]⟩,⟨2,0xee098d596a2eb1f9ceab350,0x111012000011,[.raw 2 0x3577ff5 6 0x13002013402]⟩,⟨2,0x1a195c609ff450601d5802f8,0x102100111000,[.raw 2 0x37df57f 27 0x13c0138012d063739193619351934012b022102180215200e5513]⟩,⟨2,0xdacf3255adfbc583ed780b0,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x257ffb2c333d759febb16c58,0x1021011000011,[.raw 2 0x1f75ff5 11 0x13902193c012b01261907]⟩,⟨2,0x19e0b0b7547766fb58a3f190,0x1110010001112,[.raw 2 0x15f7f57 14 0x13202013a0135012d022402230a]⟩,⟨2,0x1f00dad14857656e183f0078,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x24c9f204a265ebf1f8fafc80,0x1001020111000,[.raw 2 0x1f7f57f 27 0x1380219340b2b012a03c2240a1f641e6e1b0a105a0e0a0d048d15]⟩,⟨2,0xfdd9e8a0ed4850135b06aa8,0x120101010011,[.raw 2 0x37dddf5 14 0x12e022404013c013a0138020208]⟩,⟨2,0x456d925d6e5a6bc33e69af68,0x1001010112000,[.raw 2 0x1f775ff 8 0x13802013b020104]⟩,⟨2,0x171ef93769042c0f40411c8,0x1002010111000,[.raw 2 0x1ff757f 29 0x138024b3c193b193a193932351934322d012b012a0a1d0a1b1e0e7d19]⟩,⟨2,0x4dea3da1409036d42ae1fc40,0x110101001112,[.raw 2 0x35ddf57 13 0x13b0201041938012b012a1907]⟩,⟨2,0x2753eba1c6ca7c69a49d84c8,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224020206013002]⟩,⟨2,0xf2bc70a4ea5586360b445f8,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x5ead831b6e5468ba98c3658,0x110101002111,[.raw 2 0x35ddfd5 8 0x13b020104013802]⟩,⟨2,0xef5b76bf5a9c76bd3b0dec0,0x101101010002,[.raw 2 0x375ddff 27 0x12d021e3c0f3a0f36143405331e32012b0c190a16021504103c17]⟩,⟨2,0xfa392112414f38ce87baa0,0x101201010001,[.raw 2 0x377ddfd 23 0x12d02193919340531012b1927022102190c1416105513]⟩,⟨2,0x8e73cb7ea25d06b07795608,0x111010200011,[.raw 2 0x3577ff5 8 0x130022204013402]⟩,⟨2,0x16ab303c23fc4e54767146e0,0x1010211000111,[.raw 2 0x1df5fd5 29 0x28390f360f351934012b05277824021b0214180e4115013c0138012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3910.length) := [(0x3747ce854a1239ee60a0916,13,43),(0xa6ef2f78aa9fc9aa4d771178,13,45),(0x11c46b21a21ade6db26abd50,13,51),(0x2933d185fd9dd67580b7e3c0,13,58),(0x1f8268836bc948b2200aaef0,14,14),(0x1edeea421a38333b0df011d8,14,45),(0x501aea860d7332c7b48af790,14,58),(0x6b0d5efec22389b55ccd1610,14,59),(0xfa25cf352fd3a7c52da172c,16,43),(0x19adc1d83166b33b62836c20,17,17),(0x293471125d897d1e2c81d0,17,19),(0x462e7e7f6c8f9235eabbe678,17,47),(0x7d1ee007d4be684900fa2aa8,17,53),(0x451abb2050a42ae26d239ec0,17,60),(0x6b396ee648dea4b416a7c3c,18,43),(0x4bb3afdd812160d721867ea,19,43),(0xa1fb40f17fed6bdfe212a0,19,53),(0x2f25eab77667bcabb68e0f50,20,52),(0x23f1bf99bca6d3473b096e60,21,53),(0xce9d5e5d427fe064d97c980,25,32),(0x106b3999cda34ad7755659800,25,35),(0x1ad970efab1c83167c6a0f90,25,54),(0x377cb5321630d3d1a9ab69c8,25,55),(0x287d9cec46077cb508b6b168,25,56),(0x56e130a2059a3639e41650b8,25,60),(0x1a8e99b819a3d9e085f4982,26,43),(0xa40345daaec53f6ab136668,26,60),(0x882fbdf95528c6a3ee5f2df0,27,58),(0x34f382fd3e92727b3c9d9a,28,43),(0x48ac557696695bec399c00a8,29,51),(0x16de5f52a6d8e1d68d713c40,30,45),(0x26164ce7cdd941a38bbda4a38,30,60),(0x3005c6f886103d755071be50,31,47),(0xf9bf224a91acf5353220b40,31,58),(0x8f6fa24ffe413130c9ac7d10,31,59),(0x11e031080d36ba2ea9cdd99a,32,43),(0x7b55d703e91bd23caefa4ec0,32,45),(0xcfafa00ecedc364202e9d690,33,47),(0x11bef068f0a49be2d1158088,33,59),(0xb12341623b9eb9024841b4e0,33,60),(0x4b25f513f254a5230879928,35,41),(0x2a20fe3571d498a0df71fec0,36,38),(0x3004358c19b487a2b8a71d94,38,45),(0x199821554f1da53f6bea7614,38,51),(0x13e6b7164bf7a46273c78bcc,38,52),(0x4119d5581a764051974588e0,38,56),(0x57c8b2d6d384ded29f750a0,38,58),(0x61942a37b178f44ddbb64e4c,38,60),(0x2f49b440395583c0a7edc3c,40,51),(0x139f16956947b531e7ba2920,40,52),(0x2ab78a17f663b636de333d4,40,56),(0xa76594ced37f3f7a53f8dec,41,45),(0x10ce59afa7956b88ba6dfd0c,42,52),(0x7a0fa86ede88f5dd8461854,42,53),(0x1891922b3d6baa449c772e5,43,43),(0x2b182257142df662ec6f1aaf,43,44),(0x434b80a75888dc7f2a539da,43,47),(0x2545a1f024967cf83d0ffbd,43,51),(0x16d5230064b33a63492ea6ef,43,56),(0x35ae6e815592e55008c7d8e2,43,60),(0x6bc36cbed3dbe314f28ac74,47,47),(0x1fb5e0d094b8cba185fc72a38,50,50),(0x415d8134ab8d63ec86178964,51,55),(0xab9d79b62d42c5af9724388,53,53),(0x15251259311b5c8207dcfdf98,54,54),(0x3fa18e877591c15be1ec7dd4,55,55),(0x935c663e80bb6763a6a97814,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3910 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3910

namespace W113Vega13.C08.N3912
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3912
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3912.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1079c9f4cd3e95f644a75dc6,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x255a1c3f8e9f10fde25aae66,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013602]⟩,⟨2,0x2bb62c0615ba69b6d8c19076,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013602]⟩,⟨2,0x44a7051fd06a1b60f1acb062,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xcd07242bfe8d9548466c641e,0x2100101111000,[.raw 2 0x37dd57f 6 0x12f02013c02]⟩,⟨2,0xa6be252b14572504835acff8,0x120101111000,[.raw 2 0x37dd57f 35 0x1e3b323a5f3801aa366433028e2f012b018c236e207e1d021c1416141003d61b013c02]⟩,⟨2,0x13c36469c46b0fd6f24cb443e,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13c02012c02]⟩,⟨2,0x2eb80b1c128153bafb5fbb48,0x110101020011,[.raw 2 0x35ddff5 10 0x12e0224040138020204]⟩,⟨2,0x25cba2c43600cc2ab6cfe3e2,0x111010200011,[.raw 2 0x3577ff5 8 0x130022204013402]⟩,⟨2,0x187479862f15ea6b9a4841690,0x101201010001,[.raw 2 0x377ddfd 23 0x12d02193919340531012b1927022102190c1416105513]⟩,⟨2,0x2de6f9dd3d23fa9b086c4fe,0x1100201111000,[.raw 2 0x17fd57f 10 0x12f02013c012d012706]⟩,⟨2,0x2ad902c6d5420b26ae481e5c,0x10210101100,[.raw 2 0x3df775f 10 0x13602012d020c020106]⟩,⟨2,0x5727244aaf41c19a2d98276,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224020206013002]⟩,⟨2,0x4764c7998810caea936706b2,0x1001010121100,[.raw 2 0x1f7775f 10 0x138020204012e022404]⟩,⟨2,0x1e634911a28b61652d5bb0aa0,0x1001020111000,[.raw 2 0x1f7f57f 27 0x1380219340b2b012a03c2240a1f641e6e1b0a105a0e0a0d048d15]⟩,⟨2,0x39f3b6485bbfab3769986406,0x110011001012,[.raw 2 0x35f5f77 12 0x13302013c0134012d022208]⟩,⟨2,0x7ce356c4ee0e759197ac546,0x1002100111110,[.raw 2 0x1fdf557 8 0x135020c04013702]⟩,⟨2,0x7073015c4d989fd6acb5bbf8,0x11210000111,[.raw 2 0x3d77fd5 10 0x13c012d012706012f02]⟩,⟨2,0x45e0299b8b54b6da466054e4,0x1010010101112,[.raw 2 0x1df7757 23 0xf3c14341433012b1e241e23101602150a103c13012d02]⟩,⟨2,0xfa2b0eba379301b2a2f2372,0x1010210101110,[.raw 2 0x1df7757 23 0x193919340531012b1927022102190c1416105513012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3912.length) := [(0x3f7e6cdff594709125b03f7c,3,43),(0x5c239acf66e5a9f51202cb68,13,52),(0x11fb4c58764d5e3420368a968,13,53),(0x1651f09baeb933e684db40f16,14,58),(0x2f894ef515898ac25442a48a6,14,60),(0x8b03135670e54cf55a17e6f8,16,16),(0x78fcd276d40022733abd6894,16,32),(0x7b473d3c27c70339cf055cd0,16,35),(0x239ea14f056ae5dc3639d065c,16,47),(0x227aecb71c4aac10009d5045e,16,51),(0x3356ece32a56e8286fc966632,16,52),(0x1161a00c3ef101d476d0b376,16,54),(0x15b269521677489fde81a886,17,43),(0x1a8b1d8d95fc8fdcc36c443c,17,47),(0x39477140b4f4a79ff53e485a6,17,52),(0x3c86cb231469263b4a4d8b808,17,59),(0xa66aa2704653d1c5319de64,18,43),(0x5d99a26315db5503afb5f7d40,18,45),(0x15a275c0d6df90322c587f328,18,47),(0x1aedf21622a74394a39c31072,18,51),(0x4decf553d32d265f449788be,18,59),(0x697813f72124e7d78744498,19,47),(0x11e1ba371ab3c0f46570e79b2,19,51),(0x1692eacd5bf81eef3281342e8,20,35),(0x299c74887d7aabcceed56bf06,20,59),(0xf38fd5595a57c2bd8c0a2eb0,21,58),(0x4a653adafa7ed854b67b8668,22,43),(0x19c03f06e78d73c868bd723c,22,59),(0x59eac684c537abdd3bfc6600,23,35),(0x798ecfc10a0adf3b34942120,23,59),(0x1a876d942cbb8e587349ab70,24,58),(0x6d51a235f0d5742985381532,25,45),(0x777cd09cc3b5895469825fec,25,59),(0x1b478b29c65582c18ad343e06,26,59),(0x881f93f24ac8b88162d76788,27,51),(0x5e2e9c6656c95c897456d0ec,27,58),(0xb8e7f68902f21f1876809d3c,28,36),(0xa63bf449f2a5346e2be51f92,28,51),(0x20cf8cc1f71c73cbd6bb8d62a,28,59),(0x6fc79479370094268e07045c,29,29),(0x1437597727ea01ce655834b6,29,43),(0x9471c2f8097f993d4078a328,29,52),(0x2ba4fd78e6f4ba1fbfa227f2,29,58),(0x1217535cb21d8db4e04f86130,30,51),(0x1c1680be06e5a8264a2806100,31,35),(0x3f6d749a7d9cb92d02e5bc08,32,33),(0x14ef2d719a21ca80e47dc746,32,43),(0x1496eb74727b998a1f194b14,35,41),(0x1fc3781d493bba429d2e5f80,35,42),(0x2ecb1537edabc03dab1beaac,38,51),(0x36fbc0a97f14f1ab40f4d734,38,52),(0x2efbaa63f96f1ec2671d652a,38,56),(0x1d2ca5eaf5804a022786c784,40,51),(0xa5cc8bbc8e12e592ca41d8b,40,59),(0x92a3ff06592593fc2bd0abd,41,53),(0x39be08a5c963bf5437c362ac,42,45),(0x32648b70d3e7872f3eec29d3,42,53),(0x1e789f5f41e919aeba3b13c8,42,58),(0x137162a74adeab7b4ae484,43,43),(0x534cf5a767d2872a7b96e61f,43,46),(0x681a2d6f3f326e77e872bedd,43,47),(0x813cf3f6ee42a69fa272881,43,50),(0xa14694a88882ee9766298b6f,43,56),(0x1b372c6c97bea974fc7d7443,43,58),(0x755c75ba7a5351151cb348ed,45,45),(0x37a4ae16e63ca8f2456b16df9,45,55),(0x8b23ffde61a637b189931342,45,58),(0x1c65247a76c306ae786cb0b5,47,47),(0x4184ba7d79d29b690136fc7c0,50,50),(0x24540217cfe2a9f48d2a0a7ea,53,58),(0x51d3d185f619221b498a0a4cc,54,54),(0x6875788882e5d78e9c28ddaf,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3912 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3912

namespace W113Vega13.C08.N3913
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3913
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3913.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x133d4630b70c18324cbe02,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x27740027280d78f3236630,0x110101020011,[.raw 2 0x35ddff5 10 0x12e0224040138020204]⟩,⟨2,0x257069a6f92bbb4418a144,0x100102111000,[.raw 2 0x37df57f 23 0x13c023739193619351934012b022102180215200e5513]⟩,⟨2,0xb6c271ee7dcfa64dffe86,0x1101112000,[.raw 2 0x3f5d5ff 10 0x13c013a013506013202]⟩,⟨2,0x40b3bc329f77615c13ed42,0x101201010001,[.raw 2 0x377ddfd 23 0x12d02193919340531012b1927022102190c1416105513]⟩,⟨2,0x5f261efcbb5a60a499e24,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x1e7f54d4a9565a70f4fd4e,0x101101010002,[.raw 2 0x375ddff 27 0x12d020f39143405331e32012b0f273c243c231616021504105a17]⟩,⟨2,0x296e7d565299c74aa764b2,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x3e989ab78a5e2ddf7319e,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0x2afe81f5c3538ee1a614cc,0x1110010002111,[.raw 2 0x15f7fd5 10 0x13202013c013a013506]⟩,⟨2,0x3eee35750d2209ed137e2,0x1101110002,[.raw 2 0x3f5d5ff 15 0x193c193a1935012b012a190b013202]⟩,⟨2,0x9bc7efe9b7fdc6578d3ea,0x100101211000,[.raw 2 0x37ddd7f 19 0x13c02193b022b022a0a2014160a140a0e4b0f]⟩,⟨2,0x54551c77802c99e7cf664,0x1011010002111,[.raw 2 0x1d77fd5 10 0x13a0135013206013c02]⟩,⟨2,0xa2ba29d2b5fa24b5b2136,0x10210101100,[.raw 2 0x3df775f 10 0x13602012d020c020106]⟩,⟨2,0x1dc87e041c7fd07db259d8,0x100120111100,[.raw 2 0x37df55f 16 0x13c013b01360132012d02020c013902]⟩,⟨2,0x27ac034d1ceaec02cf7c8,0x1011012000111,[.raw 2 0x1d77fd5 23 0x3739193619351934012b022102180215200e5513013c02]⟩,⟨2,0xc268d1b6e41f8512a022c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x13902013c020204]⟩,⟨2,0x2633e7db019488979ace50,0x1011010200111,[.raw 2 0x1d77fd5 19 0x193b022b022a0a2014160a140a0e4b0f013c02]⟩,⟨2,0x74e27eaebc8184f435bb0,0x1011021000011,[.raw 2 0x1d7dff5 16 0x13902013c013b01360132012d02020c]⟩,⟨2,0x173e2ea255cc47ff896180,0x2100111110,[.raw 2 0x3fdf557 8 0x135020137020c04]⟩,⟨2,0xb8b04be27854c6e90fb30,0x1001010121100,[.raw 2 0x1f7775f 10 0x138020204012e022404]⟩,⟨2,0x16019598266623659043ea,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x451e7e4f0e468fea434676,0x100101112000,[.raw 2 0x37dd5ff 10 0x13c02013a0135013206]⟩,⟨2,0x10c15a55f8f9d4363eab78,0x1000120111100,[.raw 2 0x1fdf55f 29 0xf3c0f3b05380f3614340a32012b1e24021f0e180410080e3719013002]⟩,⟨2,0x1c55c596eff888be45ab2,0x112011000001,[.raw 2 0x35f5ffd 8 0x137020135020c04]⟩,⟨2,0x5c4ec99ae28064f1af7972,0x1001020111000,[.raw 2 0x1f7f57f 27 0x1380219340b2b012a03c2240a1f641e6e1b0a105a0e0a0d048d15]⟩,⟨2,0x8615ab3bf76c877633eac,0x1001010120010,[.raw 2 0x1f777f7 33 0x13b02193a01fa371936193201fa310d2b012a022601f0210a1f0a1c781104f119]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3913.length) := [(0x33fb4a7255d5dff7f225a,13,43),(0x2751e74fd55031f45d4958,14,14),(0x66e5922de21358eabe9d4,14,18),(0x1ef9cf9056d336043f7848,14,26),(0x18efc698ecccc085a0b920,14,29),(0x6aea412b1b8050e00b9a,14,43),(0x2483a4e780391a8af91504,14,50),(0x20f8e8407dc3e2230e60bc,14,57),(0x5fd420595296ce9f97bfa,15,43),(0x5fe4557ba2a68756857f00,16,16),(0x365a0b1363d6af6f73ce74,16,31),(0x1e99eefeccbdebc700461c,16,32),(0x823e1540325debeeaa578,16,43),(0x2d0dd2e7206ce2aa633e68,16,50),(0x797ec12d3030a0cea6d216,16,52),(0x4c1099cbbc967b0457f00,17,17),(0x1f52a598c9572f5bcfad40,17,19),(0x3c0c2da87743a9d59caccc,17,24),(0x80f952c4ecca3d9e632e0,17,43),(0x505bf825365ecb08118d5c,17,45),(0x9e0ba2455f6a6eb6035aa4,17,47),(0xb3cc3cb8f7a311e08136e,17,52),(0xeddbaa514a13706cd0df4,18,31),(0xdac1b08d42a6ce72b8af0,18,43),(0x5b2a7b396761e0b4493da4,20,35),(0x7c9a5aba57026bbcbbd7e6,20,59),(0xc6fb7e30647eabbaf4b68,22,43),(0x8680ea2aa8596640417c00,22,59),(0x32c2dfbdd977679721f1dc,23,59),(0x1de43a90576a50aeb8758,24,56),(0x3bf9433a083c6b3f0eb806,25,56),(0x9e8671b5461a1b981db8,26,43),(0x8cb363eabd54f6bc3bb9c,26,50),(0x17655e51cb2870e7c0f562,26,56),(0x10c4508fade49c2a8d0000,27,58),(0x5fade3aed3b8f651d13d4,28,43),(0x13848376f1147a79b6874,29,29),(0xfa26a04053a93647c3ca4,29,32),(0x53049ff78f09b81fd89dc,29,43),(0x76bf5b75f61f38d65ddce4,29,46),(0x285660bb40201af2d81b7c,31,32),(0x446f9819c2b9b1554cbc04,31,35),(0x103ea1f9174a7ae188e48,31,42),(0x236ab2b5b8a2e258573e7e,31,47),(0x262f1fc21ad5bb44f051a0,32,39),(0x13947e0b5b760e8bc4fee,32,54),(0x6821488a95a504830d740,38,52),(0x1df8deca1f7c06dae8f61b,38,53),(0xd43770cf6b04685556544,38,56),(0x19f357c51ef5c9d8c64ff4,38,58),(0x29aada6c504df8b2ef217b,38,60),(0xa014329d102bcf26bf9db,40,51),(0x1bb6e38d6aeb8f64a7aca,40,60),(0x1b9bb23b2b67a70f9b0ad,41,52),(0x1d9a923065a4992d45bff,41,53),(0x407314a457955c651f084,41,58),(0x5c3c56437a08f351ebf56,42,45),(0x1039bd516bd935f108f245,42,53),(0x8733a4eafbc074c86ae2,42,54),(0x1c43390e206a4c946d2bd2,42,58),(0x69d40bc8d29003d2a4e2f,43,46),(0xc99f23c186e09ea3a57b,43,50),(0x216fd88c0a80abc405c8b9,43,56),(0xc62a4098a8a5a56cd5e222,50,50),(0xe05eebf00b9877988a6f13,54,54)]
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
theorem conclusion : AffineWireTree.Solves t3913 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3913

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve3913 : AffineWireTree.Solves t3913 goal := N3913.conclusion
theorem solve3912 : AffineWireTree.Solves t3912 goal := N3912.conclusion
theorem solve3911 : AffineWireTree.Solves t3911 goal := AffineWireTree.combine t3911 l3911 goal solve3912 solve3913
theorem solve3910 : AffineWireTree.Solves t3910 goal := N3910.conclusion
theorem solve3909 : AffineWireTree.Solves t3909 goal := N3909.conclusion
theorem solve3908 : AffineWireTree.Solves t3908 goal := N3908.conclusion
theorem solve3907 : AffineWireTree.Solves t3907 goal := AffineWireTree.combine t3907 l3907 goal solve3908 solve3909
theorem solve3906 : AffineWireTree.Solves t3906 goal := N3906.conclusion
theorem solve3905 : AffineWireTree.Solves t3905 goal := AffineWireTree.combine t3905 l3905 goal solve3906 solve3907
theorem solve3904 : AffineWireTree.Solves t3904 goal := AffineWireTree.combine t3904 l3904 goal solve3905 solve3910
theorem solve3903 : AffineWireTree.Solves t3903 goal := AffineWireTree.combine t3903 l3903 goal solve3904 solve3911
theorem solve3902 : AffineWireTree.Solves t3902 goal := N3902.conclusion
theorem solve3901 : AffineWireTree.Solves t3901 goal := AffineWireTree.combine t3901 l3901 goal solve3902 solve3903
theorem solve3900 : AffineWireTree.Solves t3900 goal := N3900.conclusion
theorem solve3899 : AffineWireTree.Solves t3899 goal := AffineWireTree.combine t3899 l3899 goal solve3900 solve3901
theorem solve3898 : AffineWireTree.Solves t3898 goal := N3898.conclusion
theorem solve3897 : AffineWireTree.Solves t3897 goal := N3897.conclusion
theorem solve3896 : AffineWireTree.Solves t3896 goal := N3896.conclusion
theorem solve3895 : AffineWireTree.Solves t3895 goal := AffineWireTree.combine t3895 l3895 goal solve3896 solve3897
theorem solve3894 : AffineWireTree.Solves t3894 goal := N3894.conclusion
theorem solve3893 : AffineWireTree.Solves t3893 goal := AffineWireTree.combine t3893 l3893 goal solve3894 solve3895
theorem solve3892 : AffineWireTree.Solves t3892 goal := AffineWireTree.combine t3892 l3892 goal solve3893 solve3898
theorem solve3891 : AffineWireTree.Solves t3891 goal := N3891.conclusion
theorem solve3890 : AffineWireTree.Solves t3890 goal := N3890.conclusion
theorem solve3889 : AffineWireTree.Solves t3889 goal := AffineWireTree.combine t3889 l3889 goal solve3890 solve3891
theorem solve3888 : AffineWireTree.Solves t3888 goal := N3888.conclusion
theorem solve3887 : AffineWireTree.Solves t3887 goal := AffineWireTree.combine t3887 l3887 goal solve3888 solve3889
theorem solve3886 : AffineWireTree.Solves t3886 goal := N3886.conclusion
theorem solve3885 : AffineWireTree.Solves t3885 goal := AffineWireTree.combine t3885 l3885 goal solve3886 solve3887
theorem solve3884 : AffineWireTree.Solves t3884 goal := AffineWireTree.combine t3884 l3884 goal solve3885 solve3892
theorem solve3883 : AffineWireTree.Solves t3883 goal := N3883.conclusion
theorem solve3882 : AffineWireTree.Solves t3882 goal := AffineWireTree.combine t3882 l3882 goal solve3883 solve3884
theorem solve3881 : AffineWireTree.Solves t3881 goal := N3881.conclusion
theorem solve3880 : AffineWireTree.Solves t3880 goal := N3880.conclusion
theorem solve3879 : AffineWireTree.Solves t3879 goal := AffineWireTree.combine t3879 l3879 goal solve3880 solve3881
theorem solve3878 : AffineWireTree.Solves t3878 goal := N3878.conclusion
theorem solve3877 : AffineWireTree.Solves t3877 goal := N3877.conclusion
theorem solve3876 : AffineWireTree.Solves t3876 goal := N3876.conclusion
theorem solve3875 : AffineWireTree.Solves t3875 goal := AffineWireTree.combine t3875 l3875 goal solve3876 solve3877
theorem solve3874 : AffineWireTree.Solves t3874 goal := N3874.conclusion
theorem solve3873 : AffineWireTree.Solves t3873 goal := AffineWireTree.combine t3873 l3873 goal solve3874 solve3875
theorem solve3872 : AffineWireTree.Solves t3872 goal := AffineWireTree.combine t3872 l3872 goal solve3873 solve3878
theorem solve3871 : AffineWireTree.Solves t3871 goal := N3871.conclusion
theorem solve3870 : AffineWireTree.Solves t3870 goal := AffineWireTree.combine t3870 l3870 goal solve3871 solve3872
theorem solve3869 : AffineWireTree.Solves t3869 goal := N3869.conclusion
theorem solve3868 : AffineWireTree.Solves t3868 goal := AffineWireTree.combine t3868 l3868 goal solve3869 solve3870
theorem solve3867 : AffineWireTree.Solves t3867 goal := N3867.conclusion
theorem solve3866 : AffineWireTree.Solves t3866 goal := AffineWireTree.combine t3866 l3866 goal solve3867 solve3868
theorem solve3865 : AffineWireTree.Solves t3865 goal := N3865.conclusion
theorem solve3864 : AffineWireTree.Solves t3864 goal := N3864.conclusion
theorem solve3863 : AffineWireTree.Solves t3863 goal := AffineWireTree.combine t3863 l3863 goal solve3864 solve3865
theorem solve3862 : AffineWireTree.Solves t3862 goal := AffineWireTree.combine t3862 l3862 goal solve3863 solve3866
theorem solve3861 : AffineWireTree.Solves t3861 goal := N3861.conclusion
theorem solve3860 : AffineWireTree.Solves t3860 goal := N3860.conclusion
theorem solve3859 : AffineWireTree.Solves t3859 goal := AffineWireTree.combine t3859 l3859 goal solve3860 solve3861
theorem solve3858 : AffineWireTree.Solves t3858 goal := N3858.conclusion
theorem solve3857 : AffineWireTree.Solves t3857 goal := AffineWireTree.combine t3857 l3857 goal solve3858 solve3859
theorem solve3856 : AffineWireTree.Solves t3856 goal := N3856.conclusion
theorem solve3855 : AffineWireTree.Solves t3855 goal := N3855.conclusion
theorem solve3854 : AffineWireTree.Solves t3854 goal := AffineWireTree.combine t3854 l3854 goal solve3855 solve3856
theorem solve3853 : AffineWireTree.Solves t3853 goal := AffineWireTree.combine t3853 l3853 goal solve3854 solve3857
theorem solve3852 : AffineWireTree.Solves t3852 goal := N3852.conclusion
theorem solve3851 : AffineWireTree.Solves t3851 goal := N3851.conclusion
theorem solve3850 : AffineWireTree.Solves t3850 goal := AffineWireTree.combine t3850 l3850 goal solve3851 solve3852
theorem solve3849 : AffineWireTree.Solves t3849 goal := N3849.conclusion
theorem solve3848 : AffineWireTree.Solves t3848 goal := N3848.conclusion
theorem solve3847 : AffineWireTree.Solves t3847 goal := AffineWireTree.combine t3847 l3847 goal solve3848 solve3849
theorem solve3846 : AffineWireTree.Solves t3846 goal := AffineWireTree.combine t3846 l3846 goal solve3847 solve3850
theorem solve3845 : AffineWireTree.Solves t3845 goal := N3845.conclusion
theorem solve3844 : AffineWireTree.Solves t3844 goal := AffineWireTree.combine t3844 l3844 goal solve3845 solve3846
theorem solve3843 : AffineWireTree.Solves t3843 goal := AffineWireTree.combine t3843 l3843 goal solve3844 solve3853
theorem solve3842 : AffineWireTree.Solves t3842 goal := AffineWireTree.combine t3842 l3842 goal solve3843 solve3862
theorem solve3841 : AffineWireTree.Solves t3841 goal := AffineWireTree.combine t3841 l3841 goal solve3842 solve3879
theorem solve3840 : AffineWireTree.Solves t3840 goal := AffineWireTree.combine t3840 l3840 goal solve3841 solve3882
theorem solve3839 : AffineWireTree.Solves t3839 goal := N3839.conclusion
theorem solve3838 : AffineWireTree.Solves t3838 goal := N3838.conclusion
theorem solve3837 : AffineWireTree.Solves t3837 goal := N3837.conclusion
theorem solve3836 : AffineWireTree.Solves t3836 goal := AffineWireTree.combine t3836 l3836 goal solve3837 solve3838
theorem solve3835 : AffineWireTree.Solves t3835 goal := AffineWireTree.combine t3835 l3835 goal solve3836 solve3839
theorem solve3834 : AffineWireTree.Solves t3834 goal := N3834.conclusion
theorem solve3833 : AffineWireTree.Solves t3833 goal := N3833.conclusion
theorem solve3832 : AffineWireTree.Solves t3832 goal := N3832.conclusion
theorem solve3831 : AffineWireTree.Solves t3831 goal := AffineWireTree.combine t3831 l3831 goal solve3832 solve3833
theorem solve3830 : AffineWireTree.Solves t3830 goal := AffineWireTree.combine t3830 l3830 goal solve3831 solve3834
theorem solve3829 : AffineWireTree.Solves t3829 goal := AffineWireTree.combine t3829 l3829 goal solve3830 solve3835
theorem solve3828 : AffineWireTree.Solves t3828 goal := N3828.conclusion
theorem solve3827 : AffineWireTree.Solves t3827 goal := N3827.conclusion
theorem solve3826 : AffineWireTree.Solves t3826 goal := AffineWireTree.combine t3826 l3826 goal solve3827 solve3828
theorem solve3825 : AffineWireTree.Solves t3825 goal := AffineWireTree.combine t3825 l3825 goal solve3826 solve3829
theorem solve3824 : AffineWireTree.Solves t3824 goal := AffineWireTree.combine t3824 l3824 goal solve3825 solve3840
theorem solve3823 : AffineWireTree.Solves t3823 goal := AffineWireTree.combine t3823 l3823 goal solve3824 solve3899
theorem solve3822 : AffineWireTree.Solves t3822 goal := N3822.conclusion
theorem solve3821 : AffineWireTree.Solves t3821 goal := N3821.conclusion
theorem solve3820 : AffineWireTree.Solves t3820 goal := N3820.conclusion
theorem solve3819 : AffineWireTree.Solves t3819 goal := AffineWireTree.combine t3819 l3819 goal solve3820 solve3821
theorem solve3818 : AffineWireTree.Solves t3818 goal := N3818.conclusion
theorem solve3817 : AffineWireTree.Solves t3817 goal := AffineWireTree.combine t3817 l3817 goal solve3818 solve3819
theorem solve3816 : AffineWireTree.Solves t3816 goal := N3816.conclusion
theorem solve3815 : AffineWireTree.Solves t3815 goal := N3815.conclusion
theorem solve3814 : AffineWireTree.Solves t3814 goal := AffineWireTree.combine t3814 l3814 goal solve3815 solve3816
theorem solve3813 : AffineWireTree.Solves t3813 goal := N3813.conclusion
theorem solve3812 : AffineWireTree.Solves t3812 goal := N3812.conclusion
theorem solve3811 : AffineWireTree.Solves t3811 goal := AffineWireTree.combine t3811 l3811 goal solve3812 solve3813
theorem solve3810 : AffineWireTree.Solves t3810 goal := AffineWireTree.combine t3810 l3810 goal solve3811 solve3814
theorem solve3809 : AffineWireTree.Solves t3809 goal := AffineWireTree.combine t3809 l3809 goal solve3810 solve3817
theorem solve3808 : AffineWireTree.Solves t3808 goal := AffineWireTree.combine t3808 l3808 goal solve3809 solve3822
theorem solve3807 : AffineWireTree.Solves t3807 goal := AffineWireTree.combine t3807 l3807 goal solve3808 solve3823
theorem solve3806 : AffineWireTree.Solves t3806 goal := N3806.conclusion
theorem solve3805 : AffineWireTree.Solves t3805 goal := N3805.conclusion
theorem solve3804 : AffineWireTree.Solves t3804 goal := N3804.conclusion
theorem solve3803 : AffineWireTree.Solves t3803 goal := AffineWireTree.combine t3803 l3803 goal solve3804 solve3805
theorem solve3802 : AffineWireTree.Solves t3802 goal := AffineWireTree.combine t3802 l3802 goal solve3803 solve3806
theorem solve3801 : AffineWireTree.Solves t3801 goal := AffineWireTree.combine t3801 l3801 goal solve3802 solve3807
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
    have v3799 : Valid t3799 x := by
      refine push_valid 38 t3798 ⟨l3798, false⟩ x v3798 ?_
      change 0 ≤ evalLinear l3798 x
      rw [e3798]
      exact hpos 3275 (by decide)
    have e3799 : evalLinear l3799 x = signedMass w 4476 := eval_mask w 4476 l3799 (by decide +kernel)
    have v3800 : Valid t3800 x := by
      refine push_valid 38 t3799 ⟨l3799, false⟩ x v3799 ?_
      change 0 ≤ evalLinear l3799 x
      rw [e3799]
      exact hpos 4476 (by decide)
    have e3800 : evalLinear l3800 x = signedMass w 830 := eval_mask w 830 l3800 (by decide +kernel)
    have v3801 : Valid t3801 x := by
      refine push_valid 38 t3800 ⟨l3800, false⟩ x v3800 ?_
      change 0 ≤ evalLinear l3800 x
      rw [e3800]
      exact hpos 830 (by decide)
    exact solve3801 x (fun j => hw.nonneg _) (weights_mass w hw) v3801
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
