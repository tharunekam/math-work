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
def t4001 := AffineClosure.negative t3799 l3799
def l4001 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t4002 := AffineClosure.positive t4001 l4001
def l4002 : Linear 13 := ![1,-1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t4003 := AffineClosure.positive t4002 l4002
def l4003 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t4004 := AffineClosure.positive t4003 l4003
def l4004 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4005 := AffineClosure.positive t4004 l4004
def t4006 := AffineClosure.negative t4004 l4004
def l4006 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t4007 := AffineClosure.positive t4006 l4006
def t4008 := AffineClosure.negative t4006 l4006
def t4009 := AffineClosure.negative t4003 l4003
def l4009 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t4010 := AffineClosure.positive t4009 l4009
def l4010 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t4011 := AffineClosure.positive t4010 l4010
def l4011 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4012 := AffineClosure.positive t4011 l4011
def l4012 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t4013 := AffineClosure.positive t4012 l4012
def t4014 := AffineClosure.negative t4012 l4012
def t4015 := AffineClosure.negative t4011 l4011
def l4015 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t4016 := AffineClosure.positive t4015 l4015
def t4017 := AffineClosure.negative t4015 l4015
def t4018 := AffineClosure.negative t4010 l4010
def t4019 := AffineClosure.negative t4009 l4009
def l4019 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t4020 := AffineClosure.positive t4019 l4019
def l4020 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t4021 := AffineClosure.positive t4020 l4020
def t4022 := AffineClosure.negative t4020 l4020
def t4023 := AffineClosure.negative t4019 l4019
def t4024 := AffineClosure.negative t4002 l4002
def l4024 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t4025 := AffineClosure.positive t4024 l4024
def l4025 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t4026 := AffineClosure.positive t4025 l4025
def l4026 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t4027 := AffineClosure.positive t4026 l4026
def t4028 := AffineClosure.negative t4026 l4026
def l4028 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t4029 := AffineClosure.positive t4028 l4028
def l4029 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t4030 := AffineClosure.positive t4029 l4029
def t4031 := AffineClosure.negative t4029 l4029
def t4032 := AffineClosure.negative t4028 l4028
def t4033 := AffineClosure.negative t4025 l4025
def l4033 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4034 := AffineClosure.positive t4033 l4033
def l4034 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t4035 := AffineClosure.positive t4034 l4034
def t4036 := AffineClosure.negative t4034 l4034
def t4037 := AffineClosure.negative t4033 l4033
def t4038 := AffineClosure.negative t4024 l4024
def l4038 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t4039 := AffineClosure.positive t4038 l4038
def l4039 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t4040 := AffineClosure.positive t4039 l4039
def t4041 := AffineClosure.negative t4039 l4039
def l4041 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t4042 := AffineClosure.positive t4041 l4041
def l4042 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t4043 := AffineClosure.positive t4042 l4042
def l4043 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t4044 := AffineClosure.positive t4043 l4043
def l4044 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,1]
def t4045 := AffineClosure.positive t4044 l4044
def l4045 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t4046 := AffineClosure.positive t4045 l4045
def t4047 := AffineClosure.negative t4045 l4045
def t4048 := AffineClosure.negative t4044 l4044
def t4049 := AffineClosure.negative t4043 l4043
def l4049 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t4050 := AffineClosure.positive t4049 l4049
def t4051 := AffineClosure.negative t4049 l4049
def t4052 := AffineClosure.negative t4042 l4042
def t4053 := AffineClosure.negative t4041 l4041
def t4054 := AffineClosure.negative t4038 l4038
def l4054 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4055 := AffineClosure.positive t4054 l4054
def t4056 := AffineClosure.negative t4054 l4054
def t4057 := AffineClosure.negative t4001 l4001
def l4057 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4058 := AffineClosure.positive t4057 l4057
def l4058 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4059 := AffineClosure.positive t4058 l4058
def l4059 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t4060 := AffineClosure.positive t4059 l4059
def l4060 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t4061 := AffineClosure.positive t4060 l4060
def t4062 := AffineClosure.negative t4060 l4060
def t4063 := AffineClosure.negative t4059 l4059
def t4064 := AffineClosure.negative t4058 l4058
def l4064 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,-1,1,1]
def t4065 := AffineClosure.positive t4064 l4064
def l4065 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t4066 := AffineClosure.positive t4065 l4065
def l4066 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t4067 := AffineClosure.positive t4066 l4066
def l4067 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4068 := AffineClosure.positive t4067 l4067
def t4069 := AffineClosure.negative t4067 l4067
def t4070 := AffineClosure.negative t4066 l4066
def t4071 := AffineClosure.negative t4065 l4065
def t4072 := AffineClosure.negative t4064 l4064
def l4072 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t4073 := AffineClosure.positive t4072 l4072
def l4073 : Linear 13 := ![1,1,-1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t4074 := AffineClosure.positive t4073 l4073
def l4074 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t4075 := AffineClosure.positive t4074 l4074
def t4076 := AffineClosure.negative t4074 l4074
def t4077 := AffineClosure.negative t4073 l4073
def l4077 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t4078 := AffineClosure.positive t4077 l4077
def t4079 := AffineClosure.negative t4077 l4077
def t4080 := AffineClosure.negative t4072 l4072
def l4080 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4081 := AffineClosure.positive t4080 l4080
def t4082 := AffineClosure.negative t4080 l4080
def t4083 := AffineClosure.negative t4057 l4057
def l4083 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t4084 := AffineClosure.positive t4083 l4083
def l4084 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t4085 := AffineClosure.positive t4084 l4084
def t4086 := AffineClosure.negative t4084 l4084
def l4086 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t4087 := AffineClosure.positive t4086 l4086
def l4087 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t4088 := AffineClosure.positive t4087 l4087
def t4089 := AffineClosure.negative t4087 l4087
def t4090 := AffineClosure.negative t4086 l4086
def l4090 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t4091 := AffineClosure.positive t4090 l4090
def l4091 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,-1]
def t4092 := AffineClosure.positive t4091 l4091
def t4093 := AffineClosure.negative t4091 l4091
def l4093 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t4094 := AffineClosure.positive t4093 l4093
def t4095 := AffineClosure.negative t4093 l4093
def t4096 := AffineClosure.negative t4090 l4090
def t4097 := AffineClosure.negative t4083 l4083
def l4097 : Linear 13 := ![1,-1,1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t4098 := AffineClosure.positive t4097 l4097
def l4098 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t4099 := AffineClosure.positive t4098 l4098
def l4099 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t4100 := AffineClosure.positive t4099 l4099
def t4101 := AffineClosure.negative t4099 l4099
def l4101 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,1]
def t4102 := AffineClosure.positive t4101 l4101
def t4103 := AffineClosure.negative t4101 l4101
def l4103 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t4104 := AffineClosure.positive t4103 l4103
def l4104 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t4105 := AffineClosure.positive t4104 l4104
def l4105 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,1]
def t4106 := AffineClosure.positive t4105 l4105
def l4106 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t4107 := AffineClosure.positive t4106 l4106
def t4108 := AffineClosure.negative t4106 l4106
def t4109 := AffineClosure.negative t4105 l4105
def t4110 := AffineClosure.negative t4104 l4104
def t4111 := AffineClosure.negative t4103 l4103
def t4112 := AffineClosure.negative t4098 l4098
def l4112 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t4113 := AffineClosure.positive t4112 l4112
def t4114 := AffineClosure.negative t4112 l4112
def t4115 := AffineClosure.negative t4097 l4097
end W113Vega13.C08

namespace W113Vega13.C08.N4005
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4005
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4005.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x35c23,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x29285,0x110101020011,[.raw 2 0x35ddff5 10 0x12e0224040138020204]⟩,⟨2,83420,0x1001010121100,[.raw 2 0x1f7775f 10 0x138020204012e022404]⟩,⟨2,88393,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,25462,0x1200101111100,[.raw 2 0x1fdd55f 8 0x12f020204013402]⟩,⟨2,0x27c59,0x1200101111000,[.raw 2 0x1fdd57f 8 0x12f020134020204]⟩,⟨2,83291,0x1001020111000,[.raw 2 0x1f7f57f 27 0x138020b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩,⟨2,16663,0x1001010121000,[.raw 2 0x1f7777f 25 0x13802012b322402210a200c1d021902100a0e3c0228013715]⟩,⟨2,36556,0x211010000111,[.raw 2 0x3d77fd5 8 0x134020204012f02]⟩,⟨2,51380,0x211010000011,[.raw 2 0x3d77ff5 8 0x13402012f020204]⟩,⟨2,15131,0x1010210101110,[.raw 2 0x1df7757 8 0x131020104012d02]⟩,⟨2,16752,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224020206013002]⟩,⟨2,31271,0x100100111102,[.raw 2 0x37df55f 12 0x13702220202060136020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4005.length) := [(1135,0,0),(3262,0,1),(1410,0,2),(2465,0,3),(3042,0,4),(2988,0,5),(2430,0,6),(2402,0,7),(2998,0,8),(2682,0,9),(3295,0,10),(1994,0,11),(2698,0,12),(1411,1,1),(2582,1,2),(1947,1,3),(2101,1,4),(2285,1,5),(2999,1,6),(3302,1,7),(2288,1,8),(3508,1,9),(2675,1,10),(2665,1,11),(1478,1,12),(0x38159,1,22),(0x5be585,1,35),(34467,1,43),(0x18c087,1,45),(0x71d4f,1,46),(0x8f5a3,1,52),(0x107723,1,53),(0xc7b98,1,54),(0xc2ad2,1,56),(414,2,2),(2485,2,3),(3939,2,4),(3706,2,5),(2242,2,6),(2180,2,7),(3690,2,8),(3665,2,9),(2318,2,10),(1074,2,11),(3642,2,12),(0x3b598c,2,35),(0x65b19,2,52),(683,3,3),(3260,3,4),(2937,3,5),(4099,3,6),(2189,3,7),(2917,3,8),(3976,3,9),(3231,3,10),(1243,3,11),(1747,3,12),(30215,3,43),(1169,4,4),(2193,4,5),(2849,4,6),(3078,4,7),(2189,4,8),(2244,4,9),(2046,4,10),(3401,4,11),(2965,4,12),(1218,5,5),(2654,5,6),(3046,5,7),(2428,5,8),(2586,5,9),(2047,5,10),(3464,5,11),(2530,5,12),(548,6,6),(3182,6,7),(2664,6,8),(2174,6,9),(1403,6,10),(3266,6,11),(4305,6,12),(0x28ccf9,6,52),(723,7,7),(3060,7,8),(1866,7,9),(4643,7,10),(2104,7,11),(2432,7,12),(1218,8,8),(2587,8,9),(2056,8,10),(3492,8,11),(2519,8,12),(7,9,9),(3964,9,10),(4075,9,11),(3846,9,12),(92,10,10),(3302,10,11),(2855,10,12),(500,11,11),(1790,11,12),(999,12,12),(0x4f495,12,32),(0x3782a1,12,35),(0x213a18,12,55),(8217,14,43),(0x34e68,14,55),(0x2fe26,14,56),(0x6688e,16,35),(0x95bc0,16,55),(0x379dd,17,25),(25508,17,43),(15139,17,45),(0x31038,17,55),(40980,19,32),(0x2c790,20,47),(63568,22,25),(0x6a7fc,22,36),(11648,22,43),(0x42bc6,24,55),(0x4836d,25,45),(0x2af14,25,54),(0x2547e,25,55),(94412,25,56),(50072,29,53),(0x199a9,29,55),(88071,32,34),(0x19bfa,32,47),(80687,32,54),(0xc2b3a,32,55),(0x1cc3c,33,35),(0x13faac,35,36),(0x20f4f,35,43),(0x1c22cd,35,47),(0x164984,35,49),(0x1f934,35,50),(0xc6e54,35,53),(0x1ca0c2,35,56),(0x65765,36,54),(0xe2fda,36,55),(0x39a9e,39,52),(7797,42,53),(4738,42,56),(28609,43,45),(16634,43,46),(28866,43,52),(35112,43,54),(79033,43,55),(62339,43,56),(0x181e56,45,46),(0xa4909,45,53),(0x97917,45,56),(0x4d5a0,47,54),(0x4b8db,52,53),(0x5f028,52,54),(0x477f4,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(41986,![1,0,-1,0,0,1,-2,-2,1,-4,2,1,4]),(284,![18,-7,35,32,-19,-21,-17,29,-21,-12,-40,36,23]),(25026,![2,3,-1,0,4,-1,-1,-2,-1,2,-3,-1,2]),(1359,![33,38,1,-20,-17,-36,40,-8,-36,4,33,21,0]),(1087,![4,-12,11,6,-9,-15,-11,25,-15,40,-22,13,-38]),(928,![1,15,-16,-25,-9,10,3,-10,10,0,25,3,-40]),(14502,![1,-2,1,-3,-1,-1,3,1,-1,4,-1,-1,-3]),(1121,![11,-21,11,-32,-7,-6,30,13,-6,40,-11,-14,-35]),(606,![11,-38,20,12,-21,-16,-19,40,-16,-17,-6,4,12]),(593,![9,2,34,-6,-13,-5,24,-20,-5,-31,40,18,-19]),(1373,![30,40,-34,-3,-13,-25,-16,23,-25,0,23,-7,-19])]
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
theorem conclusion : AffineWireTree.Solves t4005 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4005

namespace W113Vega13.C08.N4007
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4007
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4007.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4a86a,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,42733,0x211010000011,[.raw 2 0x3d77ff5 8 0x13402012f020204]⟩,⟨2,66898,0x1101021010001,[.raw 2 0x177ddfd 8 0x139020b04012702]⟩,⟨2,55307,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1b49f,0x211010000111,[.raw 2 0x3d77fd5 8 0x134020204012f02]⟩,⟨2,0x1bd62,0x1001010111002,[.raw 2 0x1f7757f 32 0xf391e371936053541340f33502f0f2c032b32230a192c18281601911b013802]⟩,⟨2,4317,0x111020000011,[.raw 2 0x357fff5 12 0x134020139012f0127020208]⟩,⟨2,0x26696,0x110101001112,[.raw 2 0x35ddf57 10 0x1380203040139022204]⟩,⟨2,24117,0x1200101111100,[.raw 2 0x1fdd55f 8 0x12f020204013402]⟩,⟨2,18981,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,11580,0x1001021010001,[.raw 2 0x1f7ddfd 25 0x139021934052c012b192702200a1e021b021a08110e103c15]⟩,⟨2,87681,0x100100111102,[.raw 2 0x37df55f 12 0x13702220202060136020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4007.length) := [(3660,0,0),(7110,0,1),(6877,0,2),(6865,0,3),(7213,0,4),(7053,0,5),(6928,0,6),(6935,0,7),(6970,0,8),(6599,0,9),(7074,0,10),(6330,0,11),(6937,0,12),(3066,1,1),(7209,1,2),(6945,1,3),(7391,1,4),(7269,1,5),(6842,1,6),(6277,1,7),(7274,1,8),(7118,1,9),(6551,1,10),(7782,1,11),(5768,1,12),(54862,1,14),(0x1a8285,1,17),(0x28c0f,1,32),(0x29702,1,43),(0x254ee4,1,45),(92485,1,46),(0x406206,1,52),(0x181444,1,54),(0x2743c4,1,56),(3926,2,2),(7284,2,3),(7890,2,4),(5779,2,5),(6971,2,6),(6488,2,7),(5930,2,8),(7450,2,9),(7319,2,10),(8189,2,11),(7850,2,12),(0x17c950,2,52),(0x11bde5,2,56),(3471,3,3),(7456,3,4),(6705,3,5),(7049,3,6),(6514,3,7),(6780,3,8),(7316,3,9),(7085,3,10),(7353,3,11),(7030,3,12),(3828,4,4),(5825,4,5),(6893,4,6),(6878,4,7),(5920,4,8),(6822,4,9),(7349,4,10),(7709,4,11),(7686,4,12),(3804,5,5),(7042,5,6),(8044,5,7),(7541,5,8),(7070,5,9),(6596,5,10),(5588,5,11),(6912,5,12),(3505,6,6),(6931,6,7),(7065,6,8),(7347,6,9),(6728,6,10),(7120,6,11),(6543,6,12),(3262,7,7),(7947,7,8),(6842,7,9),(6685,7,10),(6599,7,11),(5834,7,12),(3728,8,8),(7095,8,9),(6669,8,10),(5743,8,11),(7009,8,12),(3670,9,9),(6883,9,10),(7103,9,11),(6458,9,12),(3482,10,10),(7970,10,11),(7013,10,12),(3995,11,11),(9011,11,12),(3118,12,12),(99533,12,43),(0x1418f9,12,47),(0x45949,12,53),(0x16a083,12,55),(0x44b3e,13,35),(98321,14,47),(2366,14,56),(0x2a5c1,15,55),(25079,16,53),(0x27a0e,16,55),(0xc6800,16,56),(34065,17,43),(38548,17,53),(7941,17,57),(0x231b3,20,55),(530,22,43),(0x1498ce,24,35),(0x71601,24,55),(0x4af8a,25,35),(0x1e0c4,29,35),(0x59302,29,55),(96984,29,57),(20847,30,56),(68435,32,35),(0x85e55,32,55),(0x89e26,32,56),(0x3efec,33,55),(0xb7217,34,53),(0x13be61,35,39),(45237,35,41),(80209,35,43),(0x29dfe1,35,47),(0x1b2394,35,52),(0x20a8bc,35,53),(0x141e69,35,57),(0x1254a3,36,54),(0xf0553,39,52),(308,43,43),(49324,43,52),(9362,43,53),(29744,43,54),(22962,43,55),(2398,43,56),(0x7ccc7,45,45),(0x129b8e,45,46),(0x178d89,45,57),(0x6ce83,46,46),(0x15c035,46,57),(0x2b607,47,50),(0x240e9,47,53),(0xa7889,49,55),(41955,50,53),(0x1a90c,50,55),(0x89265,52,53),(0x86673,52,54),(0x86ae5,52,56),(0x15ae03,52,57),(0x7c654,54,57),(0x94f24,55,55),(0xf506d,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(253,![3,-15,-10,-18,0,-1,-22,-4,-1,-40,14,24,36]),(475,![1,-5,14,31,-40,-2,-1,36,-2,-23,-11,23,-15]),(272,![37,-14,-40,-10,2,-13,-22,24,-13,18,-28,-2,-5]),(1359,![6,-32,7,-4,14,14,-8,-26,14,-5,-10,27,-40]),(73555,![0,2,0,-1,1,0,2,-2,0,4,-1,-1,-2]),(1429,![5,-20,-2,6,-12,1,-17,16,0,-40,15,10,16]),(522,![7,-3,-36,-11,-28,29,-1,22,25,-2,-15,-40,-19]),(62457,![1,4,0,2,-2,-4,-3,3,0,1,1,2,-4])]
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
theorem conclusion : AffineWireTree.Solves t4007 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4007

namespace W113Vega13.C08.N4008
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4008
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4008.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x44bb1ab85a506ec9e,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x7070ff9228264743a,0x120100111100,[.raw 2 0x37df55f 13 0x1939012b012619070136020104]⟩,⟨2,0x32d23c0d8de3696e6,0x1021011000011,[.raw 2 0x1f75ff5 13 0x1360201041939012b01261907]⟩,⟨2,0x25edb800af52e972,0x211010000111,[.raw 2 0x3d77fd5 8 0x134020204012f02]⟩,⟨2,0x4c6807c1f0291d330,0x211010000011,[.raw 2 0x3d77ff5 8 0x13402012f020204]⟩,⟨2,0x2a6150a687227bd26,0x1021011000001,[.raw 2 0x1f75ffd 23 0x136021e391e2e012b02210a2002190c180c1028013713]⟩,⟨2,0x4643f299a658fe490,0x1001010111002,[.raw 2 0x1f7757f 32 0x1e372836053541340f33502f0f2c032b3223061a0a192c18221601911b013802]⟩,⟨2,0x4fa711b00f41f4504,0x110101001102,[.raw 2 0x35ddf5f 35 0x1390137013602020823392d34052e022b0a22021a26191218021402130410500c6919]⟩,⟨2,0x38b9cf3710adf17d2,0x110101001002,[.raw 2 0x35ddf7f 31 0x139013701360601fa390b2b012a0a200a1d141a6e196e180a106e0e02ac15]⟩,⟨2,0x5c1385c303769bca,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0xb2ff644ccd33568,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1dda1804c7568ae2,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x1092d0555c6371fa6,0x1021011010001,[.raw 2 0x1f75dfd 23 0x3236012b02210a2002190a1802140c0d1e013713013902]⟩,⟨2,0x33383c013476a850,0x1001011210001,[.raw 2 0x1f75dfd 30 0x29337029336132b0f2a132605ee2302ac196e185017280e09c915013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4008.length) := [(0x301d951239b7ce4d8,1,17),(0x38135f54b137f8484,1,29),(0x29186fe8658be9b80,1,43),(0xa267df3f3bb2fa84,11,43),(0x3a723f663a0be9213a,12,50),(0x632681eb3d78acd44,13,52),(0x3d21cd92a89974b02,14,45),(0x61acedfb0fc8d60cc,14,52),(0x88519932fb5f3372e,14,56),(0x31ab5086c90a24a36,14,57),(0xc135ad7f5ee9a446,16,43),(0x3197c717b1bb43e44,16,49),(0xef3555dc52fbbec44,20,54),(0x8d5678cc2054cb316,20,55),(0x402c48ebb479f468,21,24),(0x4be8fbc6e57569c2c,22,24),(0x5ad97f802832736b4,24,30),(0x1a4e74623b28045c,24,32),(0x145ee8129a921b04dc,24,35),(0x225507529210daa6,24,42),(0x7078ceb5a358c434,24,43),(0x1d0e32919b8ac0908,24,45),(0x1cade335f0951db028,24,52),(0x3bf7bdf70b806fd0,24,54),(0x1a6b76fa492a2520f0,24,55),(0x195a67a055927736a8,24,57),(0x2225532b6e0b3ac74,25,29),(0x144fa6be7e20d326a8,25,35),(0x9bdcd139b4eaae998,25,44),(0x36e27b5d347396bd8,25,46),(0xaf542d4c215ff03ae,25,52),(0x34fd32047184b8034,25,54),(0x32e5ea36a649aa9dc,26,54),(0xbf2b2641eeb9a01c2,29,45),(0xbc6a229879148b0,29,46),(0x1cc89d9902aa1688,30,43),(0xc51c46000de9ebea,30,52),(0x2d38ad1a67c26a4aee,30,57),(0x9e6f3403a9822edda,31,52),(0x116586095d3600297e,31,54),(0x298e0b4ad6528dda0,32,32),(0xc42dae75d152ac050,32,35),(0x7be1951362ae6b708,32,36),(0x3dacd0f077e53d83e,32,39),(0x1019fd0c3004e181c,32,43),(0x12c8b398e5f590c24,32,45),(0x21632ac624ce1ea60,32,57),(0x63a99facabfc4c0ac,33,45),(0x17881f63844b8dcd8a,33,55),(0x94e570b431aee4636,35,39),(0x591710f317b99267c,35,43),(0x25a6acb96efa685d8,35,47),(0x1f6acd590cad6551fc,36,49),(0xb3817a0678968c75c,36,57),(0x111d0547bc02cb5c6,38,55),(0x3e318335e26f138d,38,57),(0x9e4e44aa772e36d,43,43),(0x1717514feeadd949d,43,47),(0x1b1d1d1c7076c6586,43,52),(0xb10e5b9003884d01,43,55),(0x83f2a2c5a3a6398b,43,57),(0x13e13d56f48c215dea,47,47),(0x76638f318f1fa9071,47,49),(0x11d4879ad529d92063,47,51),(0x370ea5adac7a99b64,47,53),(0xd2a32342fb788fb0b,49,55),(0x54bac1678fe8fc5e3,50,50),(0x10b958fb3824a6cce4,50,57),(0x25db508e3bd9dd8ee9,51,52),(0xcb65ca6b878ff27f0,51,54),(0x518bf2af93aa35b93,51,55),(0x156571f5211160f734,51,57),(0xda83f02c0b34078a9,52,53),(0x672ee06e992a922e,52,54),(0xbef658c36544df4d2,53,55),(0x2ca54e06e619015fc4,53,57),(0xd267e8df810fa1958,54,55),(0x13baab7743a9f5dec0,56,56)]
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
theorem conclusion : AffineWireTree.Solves t4008 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4008

namespace W113Vega13.C08.N4013
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4013
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4013.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x4850bbebbb70d78c041c,0x11012000111,[.raw 2 0x3d77fd5 8 0x13b020204012f02]⟩,⟨2,0x1ee3dd26bc3de794cd88,0x211010000111,[.raw 2 0x3d77fd5 8 0x134020204012f02]⟩,⟨2,0xd8eec82f41ef10850088,0x11012000011,[.raw 2 0x3d77ff5 8 0x13b02012f020204]⟩,⟨2,0x48c81edb2350ab44be78,0x110201000111,[.raw 2 0x35fdfd5 30 0x1380201af3b323a01af3402de2f192d072b0228322401a018501403c215]⟩,⟨2,0x5138eb141a592f576238,0x11010200111,[.raw 2 0x3d77fd5 27 0x143b283819371434192d012b19275a23021b10180a164617012f02]⟩,⟨2,0x918f1c2490a116c766a0,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x8217d8d4bc3632766080,0x110101000121,[.raw 2 0x35ddfdd 6 0x13802013a02]⟩,⟨2,0x1f9638aac55745ce7278,0x110101020101,[.raw 2 0x35ddfdd 11 0x1938012b01261907013a02]⟩,⟨2,0xb85478bf2410f141eae0,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x9d8e1f2e92c3e748f258,0x1100102111100,[.raw 2 0x17df55f 8 0x12f020204013b02]⟩,⟨2,0x34799af7acf4bac3dec0,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x5980c134033ab1c1f034,0x1001010111020,[.raw 2 0x1f7757f 6 0x13a02013802]⟩,⟨2,0x16ea5ee1d5558fb56e1c,0x1001210111000,[.raw 2 0x1f7757f 30 0x1af3b323a01af3402de2f192d072b0228322401a018501403c215013802]⟩,⟨2,0x48d5669b066d90c43c8,0x120101011001,[.raw 2 0x37ddd7d 10 0x1350131012d06013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4013.length) := [(0x1659460af87b1c6a6b160,13,35),(0x9655b041818a7c8cae4,13,43),(0xaa938b235fdfc5c77288,14,52),(0xe36d2659fd0ae6152a88,14,53),(0xac54957890cc6f47640,17,17),(0x360bd85d22a411f0b2df0,17,35),(0x1f700aec380031bd95ecc,17,45),(0x1ec410fec10c4730c3884,17,53),(0x2367dee38201c47e0e38,17,56),(0xdaaf701c5c39bacf9e84,17,57),(0x1772d11ac4ea639473ee8,17,58),(0x246f9dcf0702c6c5b29f8,18,35),(0x1081dc24c9067ca604544,18,47),(0x17262c688c9e34a1a50,18,57),(0x8757dbf64bbc86e8787c,19,56),(0x17f79177dbc5df43d99b8,20,35),(0x18a9dd08ddc2e0acab8d0,20,36),(0x8b3aaa001ffe0d2bf174,21,52),(0x1913c9a6eeeeec5eda6e,22,43),(0x1dff5d26f55e7a3ef8194,22,47),(0x1c9515c9e362c2b738fd0,22,57),(0x10265d506c824942e5868,24,52),(0x1e6f693582cfb659d9844,24,59),(0x6988e5585fcf88c83e20,25,53),(0x141cf765db982013981b8,25,54),(0x120288467c88968815034,25,58),(0x9090ea2ffa9711d2bb74,25,59),(0x1ef03105daad68cb02b0,26,52),(0x6edf3da3dd1daf9d2e28,26,58),(0x4b9e90ed232cc41dc190,27,58),(0xafc150e005fa206a7bc0,29,35),(0x1288688c419ce898e05d0,29,51),(0xc1453a33e43c66dd29fc,29,56),(0x1bcd74f56be8949e08374,29,57),(0x2a5971caccd0c5df18828,30,52),(0x1074fa0f86e261c4e4da4,30,53),(0x1a3bcbe8569aedfdc378,30,58),(0xdd4b9feba4db67edee68,31,47),(0x11acda0c77bd2291b3a3c,31,52),(0xad262309dfdb6df56328,31,58),(0x20491fdcc5d2e8dae648,32,32),(0x575562a25114298f6a098,32,36),(0xa413009e331386f69730,32,47),(0x333c1680be7a7ba98bc4,32,52),(0x104907ef2b7d9555be0e4,32,59),(0xe9a9026c666f8c8addd8,34,51),(0x71c6f8c93b4cb6e53ec0,34,57),(0x25f2643b89b548f4800,35,40),(0x33dfb686df783f002c0a,35,43),(0x5a1e3fc21ea8b43c8d04,35,50),(0x652dedaeba0a2b9c81be4,36,54),(0x314abab8cb8685198c94e,36,59),(0xd0d36ae7f96a2e1b2b,38,43),(0x125260aeee9963f8455,40,43),(0x96a5d71a4f5a00b125,43,43),(0x14b9a45d5796619bb7d8,43,46),(0x3ef3eb74ce28f616e295,43,47),(0x7822e7e5af88fb003e34,43,52),(0x410273f0dd7d27c3ff03,43,53),(0xa61f8802de4af09b531,43,54),(0xd52038da0bea92c5558,43,55),(0x160a8e7b05ae931c918b,43,58),(0x4e96d076efe037cf2c66,44,57),(0x40cae49e0161d1c82d25e,44,58),(0x79ed3ae976aa0a6bbc60c,45,45),(0x31a3de2e33ba13133ea58,45,57),(0x12599f27175a1c6cc222d,45,59),(0xb6c7ed790436b626e784,47,51),(0x398bea12c13276afed4e6,47,53),(0x32936473ce908f1533832,47,54),(0x1a9b9de743212f65850be,50,50),(0x21ac95a1bc924bc917b56,51,52),(0x2f198d3c65f882c32f39e,51,54),(0x225fa285d7148ddf45f6c,52,57),(0x72e44d07a77d1c85538d7,52,59),(0x176ae6c50ac2f8ec9170e,56,56),(0x7db98ff2393cadce3d30,58,59),(0x4b18a4e66626a7cb32999,59,59)]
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
theorem conclusion : AffineWireTree.Solves t4013 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4013

namespace W113Vega13.C08.N4014
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4014
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4014.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2897c,0x2011011000011,[.raw 2 0x3d75ff5 8 0x136020104013b02]⟩,⟨2,0x216f0,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x26465,0x2100100111100,[.raw 2 0x37df55f 8 0x13b020136020104]⟩,⟨2,16346,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13b02013002]⟩,⟨2,0x1ac83,0x1121001010001,[.raw 2 0x177ddfd 10 0x13b0136012e06012702]⟩,⟨2,0x1a2ca,0x211010000111,[.raw 2 0x3d77fd5 8 0x134020204012f02]⟩,⟨2,0x2ccd7,0x110201000111,[.raw 2 0x35fdfd5 35 0x1380201e13a01af3601af3401af2f192d01af2c072b022803902401a018501404f117]⟩,⟨2,6706,0x110101020101,[.raw 2 0x35ddfdd 11 0x1938012b01261907013a02]⟩,⟨2,31333,0x120001011011,[.raw 2 0x37fdd75 10 0x1350201370131012d06]⟩,⟨2,24571,0x1001010111020,[.raw 2 0x1f7757f 6 0x13a02013802]⟩,⟨2,23963,0x1001210111000,[.raw 2 0x1f7757f 35 0x1e13a01af3601af3401af2f192d01af2c072b022803902401a018501404f117013802]⟩,⟨2,197,0x1001011020011,[.raw 2 0x1f75ff5 19 0x139020f3b1434012b1020081402110210280f]⟩,⟨2,15461,0x120101011001,[.raw 2 0x37ddd7d 10 0x1350131012d06013702]⟩,⟨2,21018,0x1012010101110,[.raw 2 0x1df7757 8 0x137020304012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4014.length) := [(2110,0,0),(4869,0,1),(4481,0,2),(3934,0,3),(4076,0,4),(4290,0,5),(4388,0,6),(3951,0,7),(3965,0,8),(4069,0,9),(4181,0,10),(4011,0,11),(4183,0,12),(2337,1,1),(4158,1,2),(3545,1,3),(4641,1,4),(4761,1,5),(4905,1,6),(3416,1,7),(3882,1,8),(4178,1,9),(3942,1,10),(3844,1,11),(4534,1,12),(0x109ec4,1,53),(0x31bcd0,1,54),(2005,2,2),(4009,2,3),(4487,2,4),(4389,2,5),(4369,2,6),(3996,2,7),(4196,2,8),(4176,2,9),(4156,2,10),(4010,2,11),(4138,2,12),(38967,2,45),(0x62378,2,47),(0x90efd,2,52),(2371,3,3),(4110,3,4),(3760,3,5),(3648,3,6),(4825,3,7),(4537,3,8),(4243,3,9),(4383,3,10),(4485,3,11),(3861,3,12),(0x206e9c,3,35),(0x14088c,3,47),(0x6f75b,3,53),(0x1c379,3,57),(2001,4,4),(4066,4,5),(4076,4,6),(4219,4,7),(4059,4,8),(4079,4,9),(4209,4,10),(4169,4,11),(4143,4,12),(2359,5,5),(4896,5,6),(3647,5,7),(4059,5,8),(4337,5,9),(4029,5,10),(4169,5,11),(4829,5,12),(2544,6,6),(3477,6,7),(3969,6,8),(4325,6,9),(4043,6,10),(4007,6,11),(4841,6,12),(0x21db49,6,53),(2452,7,7),(4478,7,8),(4232,7,9),(4380,7,10),(4490,7,11),(3822,7,12),(2194,8,8),(4262,8,9),(4288,8,10),(4466,8,11),(4168,8,12),(2150,9,9),(4238,9,10),(4212,9,11),(4292,9,12),(2108,10,10),(4410,10,11),(4212,10,12),(15044,10,43),(2082,11,11),(3876,11,12),(2211,12,12),(0x2c5b1,12,43),(8582,13,43),(3050,14,43),(0x37a79,14,58),(3314,17,43),(0x4d573,17,45),(0x44d82,17,47),(0x46280,17,52),(0x23973,17,58),(12498,20,57),(0x5cc4f,22,57),(7441,24,47),(0x3c5f3,25,53),(97928,25,54),(5309,28,43),(0x55c7d,29,51),(0x387d3,29,57),(0x6317d,30,52),(0x42c7c,31,52),(0x6c856,32,36),(0x1cd18,32,45),(0x3dcfa,32,51),(0x3d61c,32,58),(0x1ad57,33,47),(0xc5e82,35,35),(0x6e570,35,39),(31076,35,43),(0x24ffcd,35,45),(0xa10d8,35,51),(0x1cbad4,35,54),(0x210f0b,35,56),(0x16deec,35,58),(0x4929c,36,59),(0x205c0,39,53),(0x4165c,39,54),(522,40,43),(60286,43,47),(2260,43,50),(94301,43,52),(22185,43,53),(25709,43,59),(0x932a9,44,54),(0x384db,44,57),(0x11823f,45,45),(20280,45,54),(0x30aa1,45,55),(0x38d10,45,56),(0x11a49d,45,57),(0x1f04f,47,56),(0x1194be,47,59),(0xa041d,51,52),(66255,51,55),(0x72177,51,59),(0x35670,52,56),(0xa1a56,52,57),(0x14d5d6,52,59),(91226,53,53),(0xd1950,53,54),(0xc0472,53,56),(0x1ad6c2,54,54),(30040,54,58),(0x1f2cb,55,58),(0xd0bd4,56,56),(0x3d9aa,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1084,![10,4,25,3,-2,-27,-15,-5,-16,3,-23,38,40]),(811,![12,36,8,-31,-1,31,40,-35,-13,3,-9,-13,24])]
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
theorem conclusion : AffineWireTree.Solves t4014 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4014

namespace W113Vega13.C08.N4016
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4016
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4016.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1d866d032a69d7fcccf638,0x11012000011,[.raw 2 0x3d77ff5 8 0x13b02012f020204]⟩,⟨2,0x25ede170eea1881addaac0,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x2c47b8f706028470d61ac,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xae4d9dea83d7455c941ac,0x110201000111,[.raw 2 0x35fdfd5 30 0x1380201fa3b029334193304a62f0b2b01280a1d0a1901f018781404d815]⟩,⟨2,0x1342932db367781c5a1ed0,0x11010200111,[.raw 2 0x3d77fd5 38 0x1e13b02de3a02de377d344b2d01962c062b012a01e12701c82301c822018c1a04bf19012f02]⟩,⟨2,0x99197bbea0d31cbfd44bc,0x11012000111,[.raw 2 0x3d77fd5 8 0x13b020204012f02]⟩,⟨2,0x12a71ef455acd130b0decc,0x1100102111100,[.raw 2 0x17df55f 8 0x12f020204013b02]⟩,⟨2,0xe81b9c63bb02ba25e32b4,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x10835849d4a9d605decae4,0x110201000101,[.raw 2 0x35fdfdd 25 0x13a020f3b0a3919342d2f052c012b052710180c1450013215]⟩,⟨2,0x5180aaa9376d996110ffc,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xa9ff83b6973d243aaf624,0x1001010111012,[.raw 2 0x1f77577 27 0x53519340533192f012b0c1a0a1902180c1402121e033717013a02]⟩,⟨2,0xbe9bfcbea2552d5aa81c,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x210f48619e351ed8907f0,0x1001210111000,[.raw 2 0x1f7757f 30 0x1fa3b029334193304a62f0b2b01280a1d0a1901f018781404d815013802]⟩,⟨2,0x182989148d094c70c0e3ec,0x110101001102,[.raw 2 0x35ddf5f 33 0x13a02030405371434052f012b1422021a0e190618021402130210140c1401371b]⟩,⟨2,0x64279fb6164c17c078818,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020137020304]⟩,⟨2,0x100f1ed951b50e96f268b4,0x1001021010011,[.raw 2 0x1f7ddf5 23 0x139020a3a0a340533052f05270a230220061802100f13]⟩,⟨2,0x6b51b48d15fb9c969068,0x1021010111010,[.raw 2 0x1f77577 30 0x7d3b02933702ac3501963402932f062b01260a196e18461402ac15013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4016.length) := [(0x78068c7753c34b2fdda220,1,17),(0x2752c9f2c8199d40ca8af0,12,14),(0x63ffa204a0033ff934fdc8,12,50),(0x356e695f6ae345e7ada330,13,35),(0x1b5fd82c976b3fd76dca4c,13,52),(0x157ff57eeb57768ebc182,14,43),(0xd840f862b0897cc4b0320,14,52),(0x3ca245eea9150edd2688c,14,54),(0x29ed3c143bb4cb5d6a7068,16,53),(0x73a6912437853d015aff8,16,54),(0x885ccd4529e2149549048c,16,58),(0x15d80e4c39b31f834ad148,17,17),(0xd7c5959c5a328784b078,17,43),(0x2b21d647c28c041aeb7350,17,45),(0x7c37e88ae70d4a8ecdf8f8,17,53),(0x4c407fcc60bc514e7822c,17,56),(0x286d6e626cde71e3abc6a4,17,57),(0xb91bc5c26f52343a7002,18,43),(0x8bfb9b9577928c57ee3d78,19,35),(0xb33141baa5c1f91090ab8,19,53),(0x1b80459e1730db96c9dc98,19,57),(0x26ce15c5063f7c3248d1b8,20,51),(0x3b2d505c8db59c72b8580,20,58),(0xc918d95629a76461dca34,21,47),(0x1dffcd0f6f163270508df0,22,47),(0x2312f32555e80e23916c8,22,52),(0xa3c89e2f6969eb8fd4ad4,22,56),(0x2b685e36b98cd5c16ff594,25,52),(0x45c8dfc5f70202247fc6b8,25,54),(0x109b112ed76a0dc812fb1c,25,59),(0x32dbd20b5d14bfc0a61db8,26,52),(0x177f200ce0c78458d4dcd8,29,35),(0xd9f2f025d994ac9cf491c,29,51),(0x3599f3dc2047bfbf926554,29,56),(0x766e0c02859cebedd24580,29,57),(0x3c985d9b1274d07eba9a34,29,59),(0x4b59afd52bb928ac4e9cb8,30,52),(0x32d78de02f2f68eabae94,30,53),(0x2da7b07bc1f7d1fb8e091c,30,59),(0x45981ff0ca46846cc1d578,31,52),(0x4100adbe84942466eea1f0,31,53),(0x3941992b7dba8586b2934,32,43),(0x333d70e5cb72672046b658,32,47),(0x2f59658fdc5cd2a0426150,33,58),(0xd03e234ba3604fd988bb2,35,43),(0x7da84130ddee204aa6dcbc,35,57),(0x3fdf0ddf1d34db078baed0,36,49),(0x257ede7c309d73fc572d2,38,52),(0x3a83491bab7af948330f6,38,59),(0x1b271b88dd08f575246a,40,43),(0x6829f6b36cc1d60ede608,40,47),(0x1a9174db83e025bfd8df2,42,53),(0xf06b1834f1247469d7b,43,43),(0xb6c64a7c847b9726844e3,43,46),(0xf58fa04806ca947a1b05,43,47),(0x664f10cdb4d0d31c1064a,43,50),(0x9683bd4412d3a4b5c20e0,43,52),(0x6fff9e29f6fc67bb52479,43,53),(0xd5c8cb6d8724a845b363e,43,54),(0x669edeb1d9499a26b8b4a,44,51),(0x137d0239be5cc823982100a,45,45),(0x4d5647b6a155f269cf068,45,53),(0x28d0ed84513a79599a0c62,45,57),(0x30c113a4278f4bad129856,45,59),(0x2189561f14924aa6a246aa,47,51),(0x161064c0b35835bc99672e,47,53),(0x39b6614ac83d758c83ff7e,49,58),(0x220df585e9ff3af88636c6,50,50),(0x2b57852ed5617cf41c6a5e,51,52),(0x5e1a5f57038f0e86ac9918,51,54),(0x2b91834697f40b05daffb6,52,59),(0x15878eebb2b8f52667d68c,54,57),(0x1f0ec6d82ee8bcf5b6e5cc,55,56),(0x4586af049a065ffc2aa05e,58,58),(0x63561843ed11d16222487a,59,59)]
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
theorem conclusion : AffineWireTree.Solves t4016 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4016

namespace W113Vega13.C08.N4017
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4017
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4017.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,62418,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x20d1a,0x1121001010001,[.raw 2 0x177ddfd 10 0x13b0136012e06012702]⟩,⟨2,0x45767,0x2011011000011,[.raw 2 0x3d75ff5 8 0x136020104013b02]⟩,⟨2,77356,0x110101000102,[.raw 2 0x35ddfdf 27 0x13a02053519340533192f012b0c1a0a1902180c1402121e033717]⟩,⟨2,0x31e92,0x110101001102,[.raw 2 0x35ddf5f 24 0x13a02030401963b019634062b01290a1a78193c1402c50f]⟩,⟨2,23864,0x211010000111,[.raw 2 0x3d77fd5 8 0x134020204012f02]⟩,⟨2,42165,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13b02013002]⟩,⟨2,81465,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,30338,0x2100100111100,[.raw 2 0x37df55f 8 0x13b020136020104]⟩,⟨2,23463,0x1021011000011,[.raw 2 0x1f75ff5 21 0x1360201040f3b1434012b1020081402110210280f]⟩,⟨2,926,0x101201010011,[.raw 2 0x377ddf5 8 0x12d020104013102]⟩,⟨2,24843,0x120101011001,[.raw 2 0x37ddd7d 10 0x1350131012d06013702]⟩,⟨2,9783,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4017.length) := [(13715,0,0),(28100,0,1),(27806,0,2),(27921,0,3),(27114,0,4),(27538,0,5),(28135,0,6),(27898,0,7),(28213,0,8),(27552,0,9),(28104,0,10),(28044,0,11),(27925,0,12),(13599,1,1),(27710,1,2),(27935,1,3),(28334,1,4),(27748,1,5),(27431,1,6),(27764,1,7),(27417,1,8),(28098,1,9),(27528,1,10),(27386,1,11),(27399,1,12),(0x378554,1,35),(13879,2,2),(27769,2,3),(27822,2,4),(27833,2,5),(27609,2,6),(27774,2,7),(27700,2,8),(27774,2,9),(27720,2,10),(27740,2,11),(27739,2,12),(0xd7491,2,47),(0x213331,2,52),(13606,3,3),(28131,3,4),(28142,3,5),(27616,3,6),(27527,3,7),(27443,3,8),(27619,3,9),(27517,3,10),(27835,3,11),(28028,3,12),(13313,4,4),(27418,4,5),(28231,4,6),(28064,4,7),(28621,4,8),(27362,4,9),(28358,4,10),(28224,4,11),(27971,4,12),(13768,5,5),(27891,5,6),(27902,5,7),(28096,5,8),(27864,5,9),(27969,5,10),(27737,5,11),(27639,5,12),(13588,6,6),(27817,6,7),(27410,6,8),(27621,6,9),(27597,6,10),(27641,6,11),(27560,6,12),(0xf091d,6,52),(13773,7,7),(27531,7,8),(27918,7,9),(27580,7,10),(27672,7,11),(27843,7,12),(13576,8,8),(28003,8,9),(27284,8,10),(27472,8,11),(27676,8,12),(13599,9,9),(27990,9,10),(28120,9,11),(27999,9,12),(13725,10,10),(27498,10,11),(27683,10,12),(13733,11,11),(27525,11,12),(13742,12,12),(30248,14,43),(0x260e3,17,47),(0x199ed,20,51),(0xc8312,20,58),(35364,21,53),(0x1d11c,22,53),(42172,24,52),(0x20541,24,58),(0x56209,25,35),(0x59f38,25,53),(0xdf9ec,25,54),(0x218a6,26,47),(35313,26,52),(0x1e881,27,58),(57197,28,53),(2863,28,58),(30878,29,45),(0x83f3f,29,51),(9665,29,53),(67609,29,54),(0xd436d,29,57),(0x4467b,30,52),(49994,31,53),(0x30304,31,58),(15271,32,43),(0x2127b,32,45),(0x74681,32,51),(0x8faac,32,56),(61506,32,58),(0x36e8e,33,53),(51831,33,58),(0x1e1e17,34,57),(0x5bda7,35,35),(27741,35,43),(0x144adf,35,45),(0x103e6a,35,47),(0x20d73b,35,52),(0x8e939,35,56),(0x4bd8d,36,52),(0x6935d,36,53),(25024,39,51),(0xaa778,39,53),(0x4eb34,39,58),(54234,43,47),(40042,43,52),(15531,43,54),(13517,43,55),(8715,43,57),(2517,43,58),(90559,43,59),(97575,44,57),(0xf5ec2,45,45),(0x10e10d,45,46),(0x94b3d,45,56),(0xb2d51,45,59),(0xacc65,47,59),(0x7d976,49,52),(0x1c77e,50,52),(0xd94a0,51,52),(0xa5ad3,51,59),(0x11933e,52,57),(0xe9cb3,52,59),(49798,53,53),(0x1c9e58,53,54),(0x8f0ad,54,54),(0x427c2,54,55),(0x232fd,54,56),(0x2d362,54,57),(0x859a1,54,58),(0x6f0be,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1e69e,![2,0,3,2,0,-4,-2,0,-1,1,-3,3,4]),(972,![0,27,-1,-40,4,24,-3,-11,-10,-26,-5,18,27]),(2576,![4,-10,-8,6,-2,1,-40,20,3,-28,8,9,-10]),(1326,![23,-21,-4,-11,40,11,-16,-9,-29,13,-21,-16,-8])]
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
theorem conclusion : AffineWireTree.Solves t4017 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4017

namespace W113Vega13.C08.N4018
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4018
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4018.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x273de,0x120100111100,[.raw 2 0x37df55f 25 0x1e39192e012b0c20021d021a0a180a10020f3c130136020104]⟩,⟨2,16424,0x211010000011,[.raw 2 0x3d77ff5 8 0x13402012f020204]⟩,⟨2,0x45e0f,0x110101000112,[.raw 2 0x35ddfd7 29 0x138020f39143614340533192f052c012b081a06190a18041614032d19]⟩,⟨2,0x2df5c,0x1021011000011,[.raw 2 0x1f75ff5 25 0x1360201041e39192e012b0c20021d021a0a180a10020f3c13]⟩,⟨2,0x23bc2,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x1aaa1,0x1001010111002,[.raw 2 0x1f7757f 29 0xf39143614340533192f052c012b081a06190a18041614032d19013802]⟩,⟨2,22429,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,38285,0x1200101111100,[.raw 2 0x1fdd55f 8 0x12f020204013402]⟩,⟨2,20419,0x1001010210011,[.raw 2 0x1f77df5 33 0x5371434052f012b1422021a0e190618021402130210140c1401371b0139020604]⟩,⟨2,11648,0x1021011010011,[.raw 2 0x1f75df5 25 0xa370f360a350a240421021d04190618040d0a011915013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4018.length) := [(1844,0,0),(3357,0,1),(3274,0,2),(3584,0,3),(3474,0,4),(3290,0,5),(3764,0,6),(3562,0,7),(3258,0,8),(3675,0,9),(3509,0,10),(3300,0,11),(3806,0,12),(2024,1,1),(0x54770,1,2),(3344,1,3),(3490,1,4),(3441,1,5),(3346,1,6),(3305,1,7),(3531,1,8),(3645,1,9),(3626,1,10),(3710,1,11),(3010,1,12),(0x2554e0,1,14),(0x4afb1,1,17),(0x15687a,1,24),(0xff652,1,32),(0x479ab3,1,35),(0x1c3406,1,53),(0x31415,1,55),(2203,2,2),(3152,2,3),(3777,2,4),(3017,2,5),(4418,2,6),(2565,2,7),(3586,2,8),(4580,2,9),(3616,2,10),(3679,2,11),(2869,2,12),(0x36cc8,2,47),(0x21b136,2,52),(1797,3,3),(2631,3,4),(3197,3,5),(3266,3,6),(4291,3,7),(3668,3,8),(3116,3,9),(3590,3,10),(3831,3,11),(4691,3,12),(0x1be8fa,3,25),(0x855f6,3,55),(1430,4,4),(2874,4,5),(4268,4,6),(3334,4,7),(3879,4,8),(4187,4,9),(3516,4,10),(4181,4,11),(3708,4,12),(2041,5,5),(3158,5,6),(4120,5,7),(3609,5,8),(3071,5,9),(3454,5,10),(3669,5,11),(3678,5,12),(1317,6,6),(2608,6,7),(4434,6,8),(2383,6,9),(3525,6,10),(4240,6,11),(2494,6,12),(0x9b499,6,52),(0x2dcee,6,57),(2257,7,7),(3069,7,8),(2677,7,9),(3456,7,10),(2933,7,11),(4146,7,12),(1570,8,8),(4331,8,9),(3525,8,10),(2913,8,11),(3178,8,12),(1500,9,9),(3352,9,10),(4406,9,11),(2524,9,12),(1813,10,10),(3449,10,11),(3450,10,12),(1465,11,11),(2929,11,12),(2244,12,12),(0x102565,12,51),(0x53e05,13,45),(0x2e549,14,45),(0x98fc9,14,57),(0x60eb9,17,36),(2189,17,43),(0x30371,17,52),(35732,20,51),(0x1aa1b,24,25),(0x4a8a2,24,35),(31900,24,43),(0x5f6cb,24,45),(0xec34a,24,47),(0x874e2,24,51),(0x35e39,24,52),(0x2bc5f,24,56),(0x11b147,24,57),(3656,25,43),(0x836eb,25,47),(0x71bf4,25,52),(0x22fcc,25,54),(0x5469b,25,57),(97291,26,52),(0x27d8f,26,53),(32261,26,55),(0x4867b,29,51),(31802,30,57),(0x5c077,32,36),(2831,32,43),(0x4aefe,32,45),(56701,32,47),(0xee66b,32,57),(0x1ae22,35,43),(0x23024a,35,47),(0xcd2e8,36,45),(0x1a8f9,36,51),(0xc9ed1,36,53),(0x2ae048,36,56),(0x1ca184,36,57),(0x2ebe1,39,47),(813,43,44),(42458,43,47),(11163,43,51),(44359,43,52),(47611,43,53),(50219,43,55),(0x34362,45,45),(0x1a666c,45,53),(0x284f5,45,54),(0x180a9a,47,53),(43967,47,55),(0xcc2c4,51,52),(0x151a21,51,53),(0x92792,51,54),(0x634bc,51,55),(0x1cf513,51,57),(0x917c6,53,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(744,![6,-11,-27,9,-22,3,-11,34,-3,-17,0,-11,40]),(181,![3,15,-5,-11,2,-3,-11,13,-14,40,-15,-6,5]),(1079,![13,-40,-16,-8,28,-4,7,-9,3,5,-21,-3,5]),(1540,![9,-1,20,0,-8,-40,9,-6,15,9,4,14,27]),(1099,![8,-1,-23,20,-5,2,7,13,-39,22,-4,-13,40]),(0x26315,![0,0,2,3,-1,0,-3,1,-2,-4,2,1,1]),(764,![8,-4,7,-27,-40,-31,-6,18,32,-13,3,34,37]),(40744,![1,0,2,0,2,0,-4,-1,2,-4,0,2,-3]),(599,![5,-4,17,1,20,1,-35,-15,23,-40,1,15,-29]),(1989,![14,-2,16,-40,11,-8,19,-31,9,18,-4,-4,-9])]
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
theorem conclusion : AffineWireTree.Solves t4018 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4018

namespace W113Vega13.C08.N4021
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4021
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4021.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x59926b8f5f754107418b6,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x85eb733e41add9ee54858,0x2101001010011,[.raw 2 0x377ddf5 6 0x13a02013102]⟩,⟨2,0x154a8ddc358d18a550323a,0x1101001010021,[.raw 2 0x177ddfd 6 0x13a02012702]⟩,⟨2,0x6014f54bd8391ad89d0c2,0x110101020011,[.raw 2 0x35ddff5 35 0x7d3a7d3701fa356434062b012909b0245a200a1e01c81d2819320e06eb190138020204]⟩,⟨2,0x63d7f954263377eeefcc,0x1101001020011,[.raw 2 0x177dff5 11 0x13a02012b192701261907]⟩,⟨2,0x2b37be2f2079458d898e0,0x211010000011,[.raw 2 0x3d77ff5 8 0x13402012f020204]⟩,⟨2,0x926ac1910665f220b3616,0x211010000111,[.raw 2 0x3d77fd5 8 0x134020204012f02]⟩,⟨2,0xc8caefaee3be6082ade2,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩,⟨2,0x1d7b7e4b422e4b4be02e8,0x1200101111100,[.raw 2 0x1fdd55f 8 0x12f020204013402]⟩,⟨2,0x817c87064318deca4b494,0x110101020111,[.raw 2 0x35ddfd5 36 0x3903a3239039037122b032a05ee2401be2101b4200a1d01a01b0a18141006eb19013802]⟩,⟨2,0x108c8a04053dbbb011368e,0x1001020111000,[.raw 2 0x1f7f57f 27 0x1380219390c2b022a04a6240a210a1f781e781b0a0f6e0e04f115]⟩,⟨2,0x2552dc06b5c858dbbc51a,0x120101011001,[.raw 2 0x37ddd7d 10 0x1350131012d06013702]⟩,⟨2,0x7d3153a6b50fbc1b6358a,0x100101211001,[.raw 2 0x37ddd7d 12 0x12d02240223020308013702]⟩,⟨2,0xc795dabfe1c91e31d0d4,0x110121000111,[.raw 2 0x35ddfd5 27 0x19390c2b022a04a6240a210a1f781e781b0a0f6e0e04f115013802]⟩,⟨2,0x2187fd3e14a2fb975f4be,0x1010010121110,[.raw 2 0x1df7757 14 0x13801370135022402020a012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4021.length) := [(0x15aa930b562fe86e256e54,3,13),(0x21666ae370b03cb74fc866,3,56),(0x6d26d3c53974222874afc,6,27),(0x21acba1c4d6e4ebbbc0678,6,29),(0x55e6e5091766e5cf2cafca,6,52),(0x519b249f61173a535a424,14,31),(0x247d32cdb9f06ae9dc6e64,14,35),(0x2ef8cd25fb3468d793cdb4,16,36),(0x4a8ada8c7949a96c963a4,17,25),(0x54f69e97eda220f20036e,17,43),(0x33c28dac8ab552cfe6bf8,17,52),(0x22eb399796fae6a89b4d1c,17,56),(0x92b8895f34bc069187c88,18,32),(0x7050b73cbf154621b084c,19,53),(0xe346b0ab341875229528a,19,58),(0x152173f2283d866ca5a240,20,54),(0x121465b3dd35fd50550e8,21,29),(0x9febdda9a21f28371b8e4,21,55),(0x1722edf21a920654c7fda,21,58),(0x940bd31e9828338c19fa8,22,25),(0x60be8811627ad426926838,22,36),(0x5efade6583c0d5d396da,22,43),(0x126b601f352cddde901670,22,53),(0x21ddf8beee243d787c0798,22,55),(0x24f36e5de2fb1725115cc,22,57),(0x557a0236513c9dffbaa76,24,45),(0x23eca38903abcf345c4654,24,54),(0xff68105b12dd331d2d8c,25,26),(0x16cea6dff300882e88dcfc,25,35),(0x2c4ea9215d7e6bb231256,25,44),(0x41b560231a3c2d3e78cc2e,25,45),(0x112e2dce9e47c78fd5bcc2,25,54),(0x4dc72d1a122b7c832bed2,25,56),(0x79c7e3dcd038c1cce1e8a,26,56),(0x84875b429e4d6ba440114,26,58),(0x1a0e6d780b73a7e92a76c8,27,45),(0x3f0b308055849651571b8,28,54),(0xdf557b45edc12fc52d5c,29,33),(0x24db8857e0259734acf48e,29,54),(0x475c13dade3a2449cb7cc,30,31),(0x78f657e3bd193ce77173fc,30,35),(0x36494c4b0194d6eb22f5e6,30,45),(0x78bad0ff422a2966eb308,31,31),(0x12ba6a1778e093262cfcac,31,35),(0x2a1fbe0b277f21bc3e548,31,51),(0xfd5ab479ccab658384dfe,31,52),(0x1469c86950ada514f381b4,32,33),(0x4808d4fc600e59e4232804,32,36),(0x1198849b3e6f291d2da4de,32,45),(0x331bf3414c50f500d25c6,32,47),(0x9cab24283270789cb4b76,32,58),(0x37e1e1d9a906e0625bb7c,33,36),(0x1064ba0a3ea36f47bf3bc4,33,55),(0x2fa8906e9d8d773ce195dc,33,58),(0x1335fde653b834d693d9a,35,40),(0x5c233f911a4aec0b16f12,35,43),(0x15b74099bed7460a3f96b0,35,51),(0xa30aa85a6f8f9c5144c8,36,42),(0x11b203f44855c9cc16b120,36,50),(0x8eff994a5620f5046029,41,54),(0x1432c293d489aa95f7f6d,41,58),(0x2db8decc5e92055592c83,42,53),(0x127399e4b6366045ea4c,42,58),(0x4d6b30aa209c3ded59a5,43,43),(0x7b5e1c2d3f83dee5c1232,43,47),(0x3b626744a07b3b84e3cbd,43,50),(0x998f4c9fb1cd883c8a7fb,43,52),(0x327ec517e2edac456b3bd,43,53),(0x7bd19b9c598121bc26e5e,43,54),(0x4482c61d2a9c2535b8481,43,56),(0x1fb5a5cef94888b4e521d,43,58),(0x1488d192c21215a1d3928,44,54),(0x2388458a67be49ca5ecc6a,47,47),(0xcc0fd8cd1a58484fb2dd1,47,50),(0x209af28a2baa85d8886929,47,53),(0x3900d434bfa28e7eca0b87,51,51),(0x5c6093eab773b9dcab67e,56,56)]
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
theorem conclusion : AffineWireTree.Solves t4021 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4021

namespace W113Vega13.C08.N4022
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4022
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4022.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x6a574f2,0x211010000111,[.raw 2 0x3d77fd5 8 0x134020204012f02]⟩,⟨2,0xe1e3c1b,0x110101020011,[.raw 2 0x35ddff5 10 0x12e0224040138020204]⟩,⟨2,0x60c529d,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013a02]⟩,⟨2,0x6f112b,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xcd21ba,0x110101020111,[.raw 2 0x35ddfd5 27 0xf370a2d012b282406210820021d021b0211080e28012817013802]⟩,⟨2,0x5fe85,0x1200101111100,[.raw 2 0x1fdd55f 8 0x12f020204013402]⟩,⟨2,0x7d8fb91,0x1001020111000,[.raw 2 0x1f7f57f 27 0x1380219390c2b022a04a6240a210a1f781e781b0a0f6e0e04f115]⟩,⟨2,0x237d3ef,0x1001010121000,[.raw 2 0x1f7777f 27 0x138020f370a2d012b282406210820021d021b0211080e28012817]⟩,⟨2,0xc7235b9,0x1200101111000,[.raw 2 0x1fdd57f 8 0x12f020134020204]⟩,⟨2,0x110e4dc,0x1001010121100,[.raw 2 0x1f7775f 10 0x138020204012e022404]⟩,⟨2,0x2dd1d51,0x1101021010011,[.raw 2 0x177ddf5 8 0x139020b04013a02]⟩,⟨2,0x16b3e9e,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013a02]⟩,⟨2,0x3ac4ee7,0x1010210101110,[.raw 2 0x1df7757 8 0x131020104012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4022.length) := [(0x6e243,0,0),(0xdc34d,0,1),(0xdc2e7,0,2),(0xdc318,0,3),(0xdc546,0,4),(0xdc546,0,5),(0xdc385,0,6),(0xdc4ea,0,7),(0xdc309,0,8),(0xdc6a6,0,9),(0xdc09f,0,10),(0xdc38d,0,11),(0xdc61d,0,12),(0x6e2d3,1,1),(0xdc4d0,1,2),(0xdc84f,1,3),(0xdc93d,1,4),(0xdc3ab,1,5),(0xdc250,1,6),(0xdc677,1,7),(0xdc046,1,8),(0xdc8a9,1,9),(0xdb870,1,10),(0xdc4b6,1,11),(0xdcc10,1,12),(0xbaa9c3c,1,14),(0xc3bec03e,1,35),(0x13c9198,1,43),(0x9e8b3ae,1,52),(0x620d25,1,53),(0x8aa5c7ef,1,54),(0x6e392,2,2),(0xdc5f1,2,3),(0xdc2b3,2,4),(0xdbf73,2,5),(0xdc66e,2,6),(0xdc4eb,2,7),(0xdc5f5,2,8),(0xdc58c,2,9),(0xdc436,2,10),(0xdc72e,2,11),(0xdc056,2,12),(0x3ae74cbd,2,53),(0x754d640,2,54),(0x6e440,3,3),(0xdc626,3,4),(0xdc196,3,5),(0xdc6df,3,6),(0xdc43a,3,7),(0xdc0d6,3,8),(0xdc6e3,3,9),(0xdbdff,3,10),(0xdc82f,3,11),(0xdc80d,3,12),(0x1fff208a,3,32),(0x71ab42a,3,43),(0xbb1b7e09,3,47),(0xd4856916,3,52),(0x3475680e,3,55),(0x6e29a,4,4),(0xdc474,4,5),(0xdc5f9,4,6),(0xdc316,4,7),(0xdbfb6,4,8),(0xdc3a3,4,9),(0xdc293,4,10),(0xdc635,4,11),(0xdc84d,4,12),(0x6e317,5,5),(0xdc825,5,6),(0xdbe70,5,7),(0xdc60b,5,8),(0xdc15e,5,9),(0xdc8d5,5,10),(0xdc56d,5,11),(0xdc3ba,5,12),(0x6de9c,6,6),(0xdc6c1,6,7),(0xdc0c3,6,8),(0xdc13e,6,9),(0xdc2b6,6,10),(0xdbe52,6,11),(0xdc9ce,6,12),(0x49eeb4da,6,52),(0x6e28a,7,7),(0xdc5bb,7,8),(0xdc6e8,7,9),(0xdc27f,7,10),(0xdc937,7,11),(0xdbe13,7,12),(0x6e437,8,8),(0xdc09e,8,9),(0xdccbe,8,10),(0xdbef3,8,11),(0xdbf14,8,12),(0x6e12f,9,9),(0xdc3d1,9,10),(0xdc5f8,9,11),(0xdc18a,9,12),(0x6e4f8,10,10),(0xdbcd6,10,11),(0xdc20c,10,12),(0x6e0d6,11,11),(0xdc9c4,11,12),(0x6e536,12,12),(0x9709ae11,12,35),(0x12a6b139,14,53),(0xa23c964,17,25),(0x101c6c93,17,36),(0x1bf84ea,17,43),(0x14be51dc,17,47),(0x5ba21b,19,43),(0x2527e06,21,53),(0x41f9c44,22,47),(0x4e8ae6a,22,53),(0xe213be2,22,56),(0xa367d1e,22,57),(0x61df380,25,52),(0x14a0cdda,32,45),(0x1a361f,32,54),(0x14e2d6d,33,53),(0x5181389d,35,36),(0x49e3065,35,43),(0x5734b7f2,35,47),(0x53067f5,35,54),(0x213b00e2,35,56),(0x2e47ff8f,35,57),(0x110e6f9b,36,45),(0x6183475,36,52),(0x9302b4da,36,53),(0x4f78ae43,36,56),(0x1676646e,39,54),(0x58fe9b,42,53),(0x1ace3f,42,56),(0x99ab67,43,44),(0x175c69a,43,45),(0x180b452,43,47),(0xa5ce24,43,51),(0x2d65df1,43,52),(0x1216f93,43,53),(0x2cf24d2,43,54),(0x17d149c,43,56),(0x1a84c214,45,52),(0x42fe9e21,45,53),(0x99609dd,45,54),(0x604b7248,45,55),(0xac53a35,45,56),(0x364a32bc,45,57),(0xafeb406,51,52),(0x19e0758a,51,55),(0xb99fc0c,52,54),(0x7a6a330,54,55),(0x8acb90c,54,56),(0x21a693b9,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1801fa,![4,-15,14,-9,-10,-4,7,11,-1,15,4,-2,-40]),(0x8d0aad,![1,1,2,2,0,-3,-1,2,-4,3,-3,3,1]),(0x310c58,![10,40,-13,-15,-3,-5,21,-20,-1,0,9,26,-16]),(0x5ae5516,![2,2,3,0,2,-2,1,1,-4,2,-3,0,1]),(0x8dd712,![1,0,-3,1,2,3,1,-3,-2,-2,0,0,4]),(0x68967,![12,5,-27,5,24,28,6,-31,-23,-20,-2,0,40]),(0xefc3a,![21,40,-8,10,-13,-24,21,-13,-13,-28,39,29,-26]),(0x2d957e3,![3,-4,-4,-3,4,-3,4,-4,3,3,-3,3,-3]),(0xa3441,![11,38,-8,7,6,-4,-9,17,-28,18,-40,17,13]),(0xf6845,![13,-8,-8,23,37,14,-31,-19,-10,-40,-3,-14,26]),(0xd587f,![13,-12,12,-1,-19,-17,-5,27,-17,22,-7,17,-40]),(0x5518af,![0,3,2,4,2,-2,1,0,-3,0,-3,2,2]),(0x3aea9,![1,-26,-17,-40,-19,23,-11,-1,27,-3,33,-22,-25]),(0x2919c2,![14,40,-10,-8,-9,-14,8,-7,-7,-10,27,9,-9]),(0x126518,![6,15,12,5,-9,19,-40,26,-28,-15,6,-26,12])]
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
theorem conclusion : AffineWireTree.Solves t4022 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4022

namespace W113Vega13.C08.N4023
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4023
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4023.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x4e80dd83e2f8b14981896c,0x110101020011,[.raw 2 0x35ddff5 10 0x12e0224040138020204]⟩,⟨2,0x2266d24e78746be456a34c,0x102100111100,[.raw 2 0x37df55f 16 0x1390138012d020202010a0136020104]⟩,⟨2,0xe9c1ccff846b11b42c9764,0x120100111100,[.raw 2 0x37df55f 25 0x1e39192e012b0c20021d021a0a180a10020f3c130136020104]⟩,⟨2,0x39b47ec1a8fddb82fc95c8,0x1012011000111,[.raw 2 0x1df5fd5 16 0x136020202010601390138012d020108]⟩,⟨2,0x51321bcdb24785a6c5c2,0x110101020111,[.raw 2 0x35ddfd5 27 0xf370a2d012b282406210820021d021b0211080e28012817013802]⟩,⟨2,0x826ada9e4bc70417b3967c,0x120101010011,[.raw 2 0x37dddf5 19 0x12e022404013901380137013602030202020d]⟩,⟨2,0xa2b768d407de21749c221a,0x110121000111,[.raw 2 0x35ddfd5 27 0xb2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815013802]⟩,⟨2,0x60e039513d5438370dcbac,0x1021011000011,[.raw 2 0x1f75ff5 25 0x1360201041e39192e012b0c20021d021a0a180a10020f3c13]⟩,⟨2,0x5f4e4f3e58988ade59818a,0x211010000111,[.raw 2 0x3d77fd5 8 0x134020204012f02]⟩,⟨2,0xb5127f1785301018447c0,0x1200101111000,[.raw 2 0x1fdd57f 8 0x12f020134020204]⟩,⟨2,0x10c8d1ce1a7450efff1f06c,0x1001020111000,[.raw 2 0x1f7f57f 27 0x138020b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩,⟨2,0x7cc9ec6ac78e991c83e00,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x6e1f4ee52f5f7fbc917084,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x3deee5909917a716dfcef0,0x1001010210011,[.raw 2 0x1f77df5 29 0xa380a370f34012b0a24041a0a19021802140613041032170139020604]⟩,⟨2,0x10c0a1300ea1e631500872,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x2a1a32ae1c252c413c398,0x1010210101100,[.raw 2 0x1df775f 8 0x13102012d020104]⟩,⟨2,0xe483b1f39684295d5ed10,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4023.length) := [(0xa01810141779bcaf7bb5aa,1,38),(0x1ff7615614fd52a6d11c02,1,43),(0x1114718a312a5aa4358b460,3,13),(0x29ad1bb5d671f1bb6c7094,3,25),(0x55079951b860caee0e0280,3,30),(0x2441130a35e5f1637b1fcac,3,32),(0x6783bbb13606c7d341251e,13,45),(0x2d0f58cac8238e1cf9bc2c,14,18),(0x41d0e106fbca155300e16c,14,22),(0x3788c7a134c9b90134f2f4,14,26),(0x2ab532d6e08a427fa8d3a36,14,45),(0x235017cd05078fd0a7d44c,16,17),(0x5765a190f3c24e5a86306,16,43),(0x1abd4a76fbaa86b59dbe78,17,25),(0x7256a463f510dc02876e4,17,36),(0xe1b0b5c2a8980a59463e4,17,43),(0x19d801d8a3c0794373c0ee4,17,47),(0x3a80c5606e5560ef3670c8,17,52),(0xbe95aa209848594fd2d540,18,47),(0x1b04e675cfff8cd7e6a6e,19,43),(0x76beebfa296afe8f9a83da,19,53),(0x1ec50851eaf9f3820b276c,20,35),(0x8b50ca88e7c5e471fcacb4,20,54),(0x81eb06d47b9322dfa036e0,22,25),(0xef9e939c19633f9446dd2c,22,36),(0x33c1ceb7ada5d4fd5e57da,22,51),(0xa84a744d38176a1e96c79c,24,35),(0x903b87cb41c960002ec504,24,55),(0x31a62149fa4e5625217312c,24,56),(0x18a1fbc5d99d80f0796ddc0,24,57),(0x8b4dacead9ad6e87c33c7c,25,26),(0xe24111f1fda610f01e0506,25,44),(0xa602ae322ba608b89f2ec0,25,45),(0x1caffa1d7b60ed3adcb77c2,25,53),(0x1d5b811e781a40003a26eb0,25,57),(0x76cb1b53f1c9e782a0d1d4,26,35),(0xb47057d7ddcb43e178b1b2,26,52),(0x1c234de18efa9cce9193efa,27,45),(0x53fe2ca1806b089ad249bc,28,36),(0x2587872d3924ae46a32e3e,28,47),(0x13d58a5ce110345f320676,29,43),(0x8eb6e7b52717aabfcc0e08,29,47),(0x35cc1671a0b6bb2466b938,29,51),(0x3ac8ef7a37fa66244f801a,29,53),(0x3a17d75722b58e1275ce72,29,54),(0x21bcb7b2ef109ef7fc3a1c,30,45),(0x2fa283c2755ce16532bb0e,30,56),(0x2c4ecee3a9052e96ba6d83e,30,57),(0x474b7794f7c8adbe0ca550,31,52),(0x13c42e36b7c005ae25be7c,31,53),(0x48493b73e0b2f7dde910de,31,54),(0x3a3b2f95f5dd6d2de18ae,32,43),(0xac97f17dc404ac1a6f201e,32,44),(0x4b3045e770ce83f3147df0,32,57),(0x8ea6b6a6d6e6d02463695c,33,35),(0x16068ba43efca5f5db986da,33,47),(0x840d0cf0b508f0d0ab046a,33,52),(0x19e2a1be94116ff684b454a,33,57),(0x5e4ec68ece8677a0f928fa,36,38),(0x2e9091010323e04f6d9366,38,45),(0x58ddc9088df260e37391be,38,57),(0x3a3bf85753537266573c4,42,54),(0x4ad9f8ac9723c6c8b21f5,42,56),(0x3a14312399328e96a2643,43,43),(0x28c38745ab89b6148ece1c,43,44),(0x585451e0446fa50f19ed52,43,47),(0xb0ed7004ebcdca0324078,43,53),(0x8b1e99753d7b995eeb3105,43,56),(0x6bfb6ecf7cc4890200eeb6,43,57),(0x42fc80ee8ecf02ffb6250ba,50,50),(0x1e8294300d844153372ad8d,51,53),(0xde38ad58725f4cb027dad5,51,54),(0x88d2ff4a632e979e1ea09c,52,54),(0x4169640df6cb2c8f0f6af5,53,53),(0x29d5c61f91c07ac520d5dd0,54,54)]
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
theorem conclusion : AffineWireTree.Solves t4023 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4023

namespace W113Vega13.C08.N4027
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4027
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4027.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x41b1b25,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x11ed15c0,0x1101001010021,[.raw 2 0x177ddfd 6 0x13902012702]⟩,⟨2,0x299018b,0x2101001010011,[.raw 2 0x377ddf5 6 0x13902013102]⟩,⟨2,0x81ad45c,0x211010000011,[.raw 2 0x3d77ff5 8 0x13402012f020204]⟩,⟨2,0x4bc897e,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0xd7260b,0x1200101111000,[.raw 2 0x1fdd57f 8 0x12f020134020204]⟩,⟨2,0x26db4e1,0x1200101111100,[.raw 2 0x1fdd55f 8 0x12f020204013402]⟩,⟨2,0x3d859ac,0x100100111120,[.raw 2 0x37df55f 6 0x13602013802]⟩,⟨2,0x9ca6ef7,0x110101001012,[.raw 2 0x35ddf77 21 0x137020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x5043ad1,0x1011011000021,[.raw 2 0x1d75ffd 6 0x13802013602]⟩,⟨2,0x365b55,0x1001010110102,[.raw 2 0x1f775df 21 0xd2b072a012602ac230a1a78183c0e02c50f013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4027.length) := [(0x597e7,0,0),(0xb3438,0,1),(0xb35f4,0,2),(0xb307f,0,3),(0xb2b2b,0,4),(0xb3307,0,5),(0xb3390,0,6),(0xb32c5,0,7),(0xb32ad,0,8),(0xb2f6d,0,9),(0xb340e,0,10),(0xb3080,0,11),(0xb3183,0,12),(0x599f9,1,1),(0xb33e0,1,2),(0xb2f2f,1,3),(0xb3177,1,4),(0xb31f3,1,5),(0xb3254,1,6),(0xb2f7b,1,7),(0xb3081,1,8),(0xb2d0b,1,9),(0xb31ac,1,10),(0xb313c,1,11),(0xb314f,1,12),(0x59bf6,2,2),(0xb2f03,2,3),(0xb2fec,2,4),(0xb3110,2,5),(0xb3435,2,6),(0xb3087,2,7),(0xb3045,2,8),(0xb2e37,2,9),(0xb3334,2,10),(0xb2dab,2,11),(0xb2f79,2,12),(0xa06c07e6,2,35),(0x37febf85,2,45),(0xd6554ed,2,47),(0x729f81e5,2,56),(0x596b2,3,3),(0xb3313,3,4),(0xb31ed,3,5),(0xb2f62,3,6),(0xb3428,3,7),(0xb2fc4,3,8),(0xb3202,3,9),(0xb2ecb,3,10),(0xb349e,3,11),(0xb2e42,3,12),(0x5972b,4,4),(0xb3271,4,5),(0xb33a2,4,6),(0xb31dd,4,7),(0xb3127,4,8),(0xb34fa,4,9),(0xb316b,4,10),(0xb3430,4,11),(0xb3299,4,12),(0x59850,5,5),(0xb30fc,5,6),(0xb2f62,5,7),(0xb30b8,5,8),(0xb2fda,5,9),(0xb3164,5,10),(0xb30a9,5,11),(0xb32b6,5,12),(0x59ce2,6,6),(0xb2ece,6,7),(0xb2dab,6,8),(0xb35d5,6,9),(0xb3114,6,10),(0xb2cea,6,11),(0xb2edc,6,12),(0x13917fe4,6,32),(0x48f626a2,6,35),(0x1770d1c5d,6,45),(0x1079da7be,6,52),(0x59881,7,7),(0xb3317,7,8),(0xb31c0,7,9),(0xb31ef,7,10),(0xb2de0,7,11),(0xb320a,7,12),(0x59967,8,8),(0xb2fd2,8,9),(0xb30cc,8,10),(0xb30b2,8,11),(0xb3097,8,12),(0x59e1b,9,9),(0xb2e6b,9,10),(0xb2e9f,9,11),(0xb2c32,9,12),(0x5994b,10,10),(0xb2e90,10,11),(0xb31c9,10,12),(0x59be0,11,11),(0xb32ec,11,12),(0x8a87074,11,43),(0x599e4,12,12),(0x6f4f653,12,43),(0x4b215c7,14,39),(0x10d0015,14,43),(0x1c0fb2d,14,51),(0x18da5619,14,54),(0x1b9272a,17,24),(0x395c01,17,43),(0x11c390c,18,43),(0x2ee38a9,20,47),(0x38a2c89,22,24),(0xbe4e2ef,22,36),(0x8033812,24,35),(0x2e19fb,24,43),(0x3c6d288,24,45),(0x2e5069f,24,49),(0x75ee3e5,24,52),(0x1c1d7c67,24,55),(0x2359728,24,57),(0x18ec72c,25,32),(0x15a5d881,25,35),(0x18cf5fc,25,56),(0x84a220f,25,57),(0x1c4a9e3,29,51),(0x9f06ff6,31,32),(0xcd6deee,31,52),(0x64b734d,31,55),(0x24642da6,32,35),(0x13faee88,32,36),(0x33ddb2e,32,45),(0x1d41281f,32,47),(0x7ee4637,32,51),(0x11ba884,32,54),(0x571e5a5,32,55),(0x2ca6b12,33,51),(0x3d2fa7c,34,43),(0x1a6c0546,35,36),(0x8e7442bb,35,39),(0x1bcb013,35,43),(0x33e22e6d,35,56),(0x5eb40a53,35,57),(0x69be6f1,36,52),(0x2106efff,36,53),(0x436a28ec,36,55),(0x4dc59e,38,43),(0x17317fa2,39,45),(0x28a830,43,43),(0x107721c,43,45),(0x19fb855,43,52),(0x4cf3b54,43,57),(0x216a7a96,45,46),(0x49b9ffea,45,54),(0x34e21820,45,56),(0x219f4321,47,54),(0x14da41da,49,54),(0x71b80b,49,55),(0x4d94039f,51,52),(0x7bf6669,51,55),(0xfd47479,51,57),(0xd5113d9,55,55),(0x320129f,56,56),(0x45b62cb,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x53e14,![18,5,-10,40,-10,10,4,-26,10,25,-3,-37,10]),(0x17976aa,![1,0,3,-1,-1,0,2,0,0,2,0,-1,-4]),(0x837eb,![9,2,26,-10,-6,-3,25,5,-3,23,-5,-9,-40]),(0x2c3dc,![24,34,25,-17,-16,7,12,-13,7,-40,14,-14,13]),(0x155ba9,![12,5,-11,-38,-12,-21,1,31,-21,34,6,-28,40]),(0xe5b33,![5,5,-7,40,2,-11,-5,-27,9,-2,8,-16,31]),(0xf2043,![4,4,4,7,-10,1,-40,3,13,-37,-3,29,-3]),(0xd54f4,![11,23,40,-5,3,11,32,-24,-35,-32,12,15,11]),(0x399b8e8,![2,-1,2,-1,-2,0,-1,2,1,-1,2,-4,0]),(24499,![17,-5,24,-10,-17,-3,-9,22,9,-14,23,-40,5])]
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
theorem conclusion : AffineWireTree.Solves t4027 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4027

namespace W113Vega13.C08.N4030
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4030
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4030.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2d95e757595f09460fe70e,0x11012000011,[.raw 2 0x3d77ff5 8 0x13b02012f020204]⟩,⟨2,0x82bf2a8bb755bb6c3e904,0x11021000011,[.raw 2 0x3d7dff5 27 0x13b022d3a14340533282f052d022b02191c180c111610020f4b17]⟩,⟨2,0xf3969a4aa2fa0d01949ce,0x1100120111100,[.raw 2 0x17df55f 27 0x2d3a14340533282f052d022b02191c180c111610020f4b17013b02]⟩,⟨2,0x16276a6cccf57cc72d4fae,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x2638c2ab6e45a74f36692,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013902]⟩,⟨2,0xc1d6a487733c5cc14c814,0x11010200111,[.raw 2 0x3d77fd5 10 0x13b0222020206012f02]⟩,⟨2,0xf2e849b12654dea0cabcc,0x1100101211000,[.raw 2 0x17ddd7f 10 0x12f02013b0222020206]⟩,⟨2,0x14decfe99444a32a0e4b30,0x110101001012,[.raw 2 0x35ddf77 21 0x137020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0xfb463719eab2e8af2e14e,0x11010200011,[.raw 2 0x3d77ff5 10 0x13b022204012f020204]⟩,⟨2,0x18286d2b8f03c78b1aea46,0x1100100111120,[.raw 2 0x17df55f 8 0x136020c04013b02]⟩,⟨2,0x1f362374f311c939bbfdf6,0x110021000111,[.raw 2 0x35fdfd5 30 0x13a0201fa3b029334193304a62f0b2b01280a1d0a1901f018781404d815]⟩,⟨2,0xea59c646b7a5e573475a6,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x14a43a805ee4d70f5b9c6,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x3202e709ae20316aedba4,0x1001120111000,[.raw 2 0x1f5f57f 30 0x1fa3b029334193304a62f0b2b01280a1d0a1901f018781404d815013a02]⟩,⟨2,0x13e516bf0ed25ced4f5a20,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x176dbcd531b2a6fea8750,0x1011211000001,[.raw 2 0x1d75ffd 10 0x1380131012d06013602]⟩,⟨2,0x3cb10a733a6caa20fd3c2,0x100200111110,[.raw 2 0x37ff557 10 0x1360201380131012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4030.length) := [(0x352aa341cc2133906e4b0,13,43),(0x15587d66fb2d9f191369a0,14,14),(0x21a80cca8fb2d047159988,14,35),(0x1365dbf519e227e0d90014,14,46),(0x10ad97a6b08904cb8f5326,14,53),(0x307fb0162948d5b2b503c,15,43),(0x4c83b07c95b5ad389f50a,15,53),(0x206c004db79b99ee6fbb4c,16,16),(0x2327b10554554025617b4,16,32),(0x44a89ead3d70da15042974,16,36),(0xb49e65bba9d26f6c5ede,16,43),(0x1dff5a2da984b9b3984820,16,53),(0x2bbf6a2541440d26b4b440,17,17),(0x24ef8c215bcf424f721e0,17,19),(0x104bfa300b707e674a8fd4,17,25),(0xf5e259bb9b4e9b7268fc,17,26),(0x159da74df8bbea02a4a58,17,43),(0x25e908012afe72aad40900,17,45),(0x2997134f88f0f259bff03e,17,54),(0x4f6ccb9ea3924cc3edf17c,17,55),(0x1c6cd0e4c14a778556f0a,18,43),(0x351ff9cc79abac5f10d14,19,25),(0x3fae1b84a4e12f9b0f5b4,19,43),(0xefcefe970522f00881f18,20,24),(0x1b75be16f02c3972540dd4,20,25),(0x3f93b04d9e02150ef2458,20,43),(0xb34477cc1b869ead3bcb6,20,54),(0x266b5679c9395bf3beccc,21,25),(0x1cb6ff65f984a5a5379ca2,21,56),(0xaad619bb51a9c0811188,22,24),(0xfc11f5eac29e6e51a2ce,22,43),(0x3c0c0165b7d244bc05404e,22,47),(0x1df71af2277915cd91c454,24,24),(0x9d8cc5b4d24ed9981c3706,24,52),(0x16f03f0da045e891411406,24,54),(0x6e3aa10f9c4a00a45cdaca,24,55),(0x91df719810f749e26dd1c,25,29),(0x2e30d94963878ab24e29c,25,35),(0x363f61752c0c1bb6123170,25,52),(0x1f3befba73f313135cc550,25,59),(0x338d6374838ee33e1809e,26,43),(0x16851dc6517589a10b2bd0,26,54),(0xbfa778e1599a092d50ec4,27,54),(0x25da73a6549f00460e2be,28,47),(0x149e2f2c748c805c75b746,28,54),(0x515d15a5805639b6b90bb0,29,51),(0x314dadf498c18a8b1dda4e,29,54),(0x94ff7827d7699561f7abcc,31,52),(0x2c6120b2f26ec73305efe4,31,55),(0x151f6dad0f7f3482422e988,32,36),(0x151fd27f6e5a7b2a1e7cf2,32,53),(0x3b4b42d2e077b47f181f96,32,58),(0x18d239a939ef69bffb14ac,33,35),(0x2d02162d6333073badddb0,33,47),(0x3a4a9d97922f324035c6de,33,52),(0xdd0ec33ea1aedfac9c93a,33,54),(0x7ffbe0731e00bd7f15290,38,47),(0x6dad1e475a86379b87d69,38,54),(0x7b53bedbb11613334720,40,43),(0xe09515b810e8b8c59266,40,47),(0x1f44cab19685e1cbc4140,40,53),(0x365377de6e09e0c5f8cf2,40,59),(0x58318bf3fdfba21f2f016,42,54),(0xc3ded0223b4d2536351d2,42,59),(0x2c752bb83464839b95154,43,46),(0x300d2e738007f6101461e,43,47),(0x4ac6d21e1091c1480bfdd,43,52),(0x9a47b99569d1f2ea37e9bc,45,45),(0x68e93c96d0723bc850a36d,49,49),(0x3120fc8857059d5e96b37c,50,53),(0x40a0b08f889dd0c4904d8b,51,52),(0x1dfa6ec7e1db941f80fd49,52,58),(0x3c8d2fee04da621216a766,54,54),(0x5c75e45e62c29e493fc57e,55,55),(0x1bd090e025fc5771ca9651,57,57)]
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
theorem conclusion : AffineWireTree.Solves t4030 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4030

namespace W113Vega13.C08.N4031
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4031
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4031.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,92261,0x211011000011,[.raw 2 0x3d75ff5 6 0x13002013b02]⟩,⟨2,0x39f62,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13802013b02]⟩,⟨2,2962,0x120100111100,[.raw 2 0x37df55f 33 0x1c33b0a3601c334082b01a220041d021c021b06164e140211080f03a419013802]⟩,⟨2,0x31978,0x2100100111100,[.raw 2 0x37df55f 6 0x13b02013802]⟩,⟨2,72576,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13b02013002]⟩,⟨2,0x22db8,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013902]⟩,⟨2,0x37511,0x110101001012,[.raw 2 0x35ddf77 21 0x137020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,22308,0x1001010110102,[.raw 2 0x1f775df 21 0xd2b072a012602ac230a1a78183c0e02c50f013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4031.length) := [(13991,0,0),(27324,0,1),(27599,0,2),(27404,0,3),(27756,0,4),(27129,0,5),(27005,0,6),(27899,0,7),(27216,0,8),(27678,0,9),(27381,0,10),(27943,0,11),(27283,0,12),(13973,1,1),(27366,1,2),(27929,1,3),(27300,1,4),(27553,1,5),(27931,1,6),(27181,1,7),(28054,1,8),(27209,1,9),(27796,1,10),(27626,1,11),(27957,1,12),(0x1cffb7,1,56),(13735,2,2),(28030,2,3),(27550,2,4),(26720,2,5),(26747,2,6),(28025,2,7),(27458,2,8),(27510,2,9),(27497,2,10),(28348,2,11),(27915,2,12),(31745,2,25),(0xd2e77,2,56),(14012,3,3),(26923,3,4),(28011,3,5),(28480,3,6),(27050,3,7),(27822,3,8),(27947,3,9),(27281,3,10),(27158,3,11),(28010,3,12),(0x12c226,3,59),(14136,4,4),(28181,4,5),(27731,4,6),(27575,4,7),(26918,4,8),(28065,4,9),(27300,4,10),(26666,4,11),(27257,4,12),(13616,5,5),(27172,5,6),(27667,5,7),(27440,5,8),(27400,5,9),(27772,5,10),(27642,5,11),(28579,5,12),(13777,6,6),(27304,6,7),(27943,6,8),(27150,6,9),(27871,6,10),(27817,6,11),(28926,6,12),(0x35222,6,20),(0x108a82,6,29),(0x1261fd,6,52),(13902,7,7),(27326,7,8),(27638,7,9),(27365,7,10),(27569,7,11),(26718,7,12),(14101,8,8),(27172,8,9),(27994,8,10),(27849,8,11),(27767,8,12),(13914,9,9),(27151,9,10),(27509,9,11),(28083,9,12),(13980,10,10),(27543,10,11),(27171,10,12),(13886,11,11),(26513,11,12),(14104,12,12),(0x2a00b,12,43),(0x1386ef,12,54),(4430,13,43),(64065,14,14),(13821,14,43),(0x2b622,14,55),(1421,16,43),(0xad215,17,36),(90773,17,54),(28859,17,59),(0x32177,20,25),(0x44b19,20,36),(0x27609,20,51),(59627,20,58),(0x32772,22,36),(81336,22,56),(308,24,25),(0x45d7c,24,34),(0x944f0,24,35),(0x850fa,24,45),(72342,24,47),(0xb5d8a,24,52),(0xea348,24,55),(0x24f0b,25,32),(11955,25,43),(0x53ae7,25,46),(5589,29,43),(0x425de,29,45),(0x63d6c,29,51),(0x2858a,29,58),(9475,31,52),(0x1c626,32,36),(9739,32,43),(87480,32,54),(0x8aa08,32,55),(41163,32,58),(0x28561,33,35),(69594,33,45),(0x39b14,33,52),(72442,33,55),(0x58cfa,34,53),(92145,35,43),(35873,35,53),(0x15dff0,35,54),(0x2d0132,35,56),(0x1e433f,35,58),(0x1a87d,36,43),(0x10d06b,36,52),(0x1d172a,36,57),(52309,43,47),(56647,43,52),(21101,43,56),(0x35a8a,45,45),(0xa64eb,45,53),(0xe5490,45,54),(0x1cd9b,45,55),(0xf6c45,46,56),(0xf436c,51,52),(0x1aad2,51,57),(86431,51,59),(0x17fc3b,52,54),(0x2e426,52,55),(0x1310ec,53,55),(0x545b9,53,56),(0x104039,53,57),(0x250c83,54,59),(0x7cbd1,55,55),(68395,55,56),(0x5cb31,55,57),(0xd1f76,57,57),(0x47a87,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(886,![10,4,36,-24,-23,39,40,-16,3,16,-11,-31,-38]),(375,![25,-2,40,39,-32,-23,-1,0,-7,31,-38,21,20]),(46214,![2,1,2,-2,0,1,-1,0,-1,-4,-1,0,3]),(1127,![18,-20,13,-25,3,-13,-31,25,-15,0,-3,16,-40]),(2369,![2,-21,-4,-1,40,17,-8,4,-34,27,-24,-31,19])]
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
theorem conclusion : AffineWireTree.Solves t4031 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4031

namespace W113Vega13.C08.N4032
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4032
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4032.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x75680fb253d9103d2bd34ba,0x120100111100,[.raw 2 0x37df55f 25 0x1e3a0f390f361934022b1a20041404110a100c0e4115013802]⟩,⟨2,0x3fb5dc8c7855c58110eb478,0x1021011000011,[.raw 2 0x1f75ff5 25 0x138021e3a0f390f361934022b1a20041404110a100c0e4115]⟩,⟨2,0x3182574696064448c8a3dc,0x112010000011,[.raw 2 0x35f7ff5 10 0x13402013a0206020206]⟩,⟨2,0x140044bcc10cbc7a55578cc,0x112010000111,[.raw 2 0x35f7fd5 10 0x134020204013a020604]⟩,⟨2,0x217cfff3efdf78974cb8ca0,0x1101001210001,[.raw 2 0x177ddfd 31 0x3f43a03f42f03f42d152b0a2a01290c8e230a120a1102b60e089a15012702]⟩,⟨2,0x10fda6c2b5e49d6e6a349d0,0x1001010110102,[.raw 2 0x1f775df 21 0xd2b072a012602ac230a1a78183c0e02c50f013702]⟩,⟨2,0x26a8f486a6120f82c851d94,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013902]⟩,⟨2,0x28d24a77420f1fe7a25d22,0x110211000111,[.raw 2 0x35f5fd5 27 0xb2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815013a02]⟩,⟨2,0xa6d6d6810cfbddbe1998ce,0x110011002011,[.raw 2 0x35f5ff5 8 0x13302013a020204]⟩,⟨2,0x3a555a4a06fad34984b12fc,0x110011002111,[.raw 2 0x35f5fd5 8 0x133020204013a02]⟩,⟨2,0xd20633813b80bd8a0e0042,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x1dde1171a14bbcc9db63e8e,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13a020204013002]⟩,⟨2,0x4d6d75699b86cfd718c61d0,0x1001100112000,[.raw 2 0x1f5f5ff 8 0x13a020133020204]⟩,⟨2,0x206f8462a608f3b468ff0b0,0x1200101111000,[.raw 2 0x1fdd57f 8 0x12f020134020204]⟩,⟨2,0xeb620c18f700e23009054c,0x211010000111,[.raw 2 0x3d77fd5 8 0x134020204012f02]⟩,⟨2,0x79d96fd68a95aa09f09a70,0x10110201100,[.raw 2 0x3dd7f5f 31 0x139023c3a28362d350534142f0f2d012b01aa2312192e130411320e01c819]⟩,⟨2,0xbbb813b20e5dd4522eba4a,0x20110101100,[.raw 2 0x3fd775f 8 0x13902012e020c04]⟩,⟨2,0x12d690cc62bc95cbdcd9c44,0x110101001012,[.raw 2 0x35ddf77 21 0x137020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x111ab59b6bfde743f9546a4,0x110011001012,[.raw 2 0x35f5f77 13 0x13302193a012b012a32021909]⟩,⟨2,0x3ba99b4f7929a59c4fa952,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩,⟨2,0x7a0d849a605ca766bb8f34,0x10110201110,[.raw 2 0x3dd7f57 31 0x1270203f43a03f42f03f42d152b0a2a01290c8e230a120a1102b60e089a15]⟩,⟨2,0xedb4b43b70a626ba078eee,0x100100211110,[.raw 2 0x37dfd57 12 0x1360201380131012d022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4032.length) := [(0x4041873368b4d03984a56f8,6,42),(0x3e123b345105d194d4db5dc,13,52),(0x2c19f06c95737bfbdc2f666,13,53),(0x2de42c46b33bc42ab41adf8,14,14),(0xa8e0f08d33ccfa2f5ab694,15,43),(0x28be48b9e3432ae615181a6,15,54),(0x23517d261a220163093cb9c,16,24),(0x8b4f0eae1f19036a5f97ab2,16,50),(0x24e6b68645da01841b11bb2,16,53),(0x18fa4a378ffcda892ce016c,17,32),(0x5c4736f5db8ae99e764d7d0,17,35),(0x9060aacbd5da3fccdfc61c,17,43),(0x1caf57ca4ad12b250c8c0d0,17,47),(0x197cc1ef56b558154b5b6f6,18,53),(0x4e4a0326906905429914130,22,25),(0x778cf79b8886a8afaa51320,22,36),(0xaa74f4f475b1052f9b90268,24,35),(0xdf2e2f59a71a439fa27e8,24,43),(0xbb658746593e67f06e04d24,24,52),(0xcd95c11112327a9b9b02e96,24,58),(0x1af8d8578ac419eaffdf1d8,25,29),(0xebc91520e1d9ca4bbf32c4,25,44),(0x5dbc3ee3389a138315f8b8c,25,45),(0x4ba4b84578a82f76e65fa,26,43),(0x63ef235074d952f5258dc7a,26,54),(0x5360066becac22667e15b60,26,58),(0x3cf0224990c4f0fd4824868,28,36),(0x9062824533a3d881c16be74,29,45),(0x37a5d08fc246d811972f1f8,29,51),(0x44ddd6b61f6c08c38db4020,30,32),(0x2741018ac6bdc4f0e2e072a,30,39),(0x1128b9d4675fd1de91c7ada,30,43),(0x6d7ac5d2ac8adc98ca130f4,30,54),(0xa23ef87eb0f59ed79d62c9c,30,57),(0x1146c0574d0cf0c2dd609f0,31,55),(0x9e430ccfa47f8f852d5658,32,32),(0x21ca5d2f4b2f34008318efc,32,45),(0x26a8ce4b16b9b529fffba26,32,47),(0xb2e5b1774088635caea1376,32,54),(0x9420e88171fc691a2a632a0,33,51),(0x793e876daa0df8256f7d720,33,52),(0x126a6813087d0e11ef61530,33,54),(0x2ab3a2da6936525eb0984c0,33,55),(0x64e975d086d8b2af092e72,35,38),(0xf8665c6f0b3355fca850e6,35,43),(0x6c02372664f7c601c2b1,38,43),(0x32175124373862debd3ae3,38,52),(0x1a253ceddfbe8a21d2385,38,53),(0x83126da8a2448b9797575b,38,54),(0x5508207f89831302a23f45,38,55),(0x1cb1e3f86d26fc8334a56a2,38,58),(0x19f55f0dd990433e8762d4,40,43),(0x9ed2755623afdd3f2f4356,40,53),(0x6ff5eed85ec451489becb0,40,56),(0x697d381d92cf3b57755ce3,40,58),(0x661862fc22e668cade6f6,41,53),(0x150545e3378ecff9b68f569,41,54),(0xabec3b4ba646ed96f39a0e,41,57),(0x740959d1773515579489b,42,43),(0x9fbcda71b9813e68fca19,42,53),(0xe6f4076418943cf9b513a8,42,54),(0x976f9ea606e7a6d0745bec,42,57),(0x1233d7350684d15b5b6037,43,43),(0xb82b3d631ae00269595e8,43,52),(0x12e42d6e0a4cc283549a3f2,43,54),(0xa3c0e88afbe021900cfe31d,47,53),(0xa6f82a534fabbbe8e85162b,50,50),(0x150d469e4f88f19042458de3,52,56),(0xc2214142a552d0e575be1af,54,54),(0x211047e737d9ac4828651d3a,57,57)]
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
theorem conclusion : AffineWireTree.Solves t4032 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4032

namespace W113Vega13.C08.N4035
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4035
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4035.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xb473d0edb425b587b6,0x200100111100,[.raw 2 0x3fdf55f 8 0x138020130020c04]⟩,⟨2,0x39d80f4018bbc03be2,0x110101020001,[.raw 2 0x35ddffd 12 0x13a0131012d060139020204]⟩,⟨2,0x59299d2a65422da0fe,0x1200101111000,[.raw 2 0x1fdd57f 8 0x12f020134020204]⟩,⟨2,0x312db1630a63822194,0x211011000011,[.raw 2 0x3d75ff5 8 0x130020138020c04]⟩,⟨2,0x1c6631814d9d39d274,0x1211011000011,[.raw 2 0x1d75ff5 8 0x130020c04013802]⟩,⟨2,0xdc5355a578c7dd250,0x211010000111,[.raw 2 0x3d77fd5 8 0x134020204012f02]⟩,⟨2,0x732eef919c79139f78,0x110001020011,[.raw 2 0x35fdff5 24 0x13a02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x337151d5e5d48e601c,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x7bee386b544a71d4a8,0x110101001012,[.raw 2 0x35ddf77 21 0x137020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x1229974c8cf22b2f70,0x120001010011,[.raw 2 0x37fddf5 8 0x13a020131020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4035.length) := [(0x15523cbc0961a9c458,2,25),(0x2353c72ac5d44ca524,3,47),(0xa9e4b8a13ee5484484,6,29),(0xfaa8ae92518f29c208,6,32),(0x17dc835892c6125bf46,6,39),(0x283aeb486af699640a,6,42),(0x4ded12ed76d61fe9c1c,6,45),(0x29bdb2d0606d14b2772,6,52),(0x55f85c21c8b5be7252,12,43),(0x6d603428d7917e2f848,12,47),(0x18f69f3c0364ab6560,12,50),(0xafe33497674915ee,12,51),(0x6723d1803be2b7ceec,14,14),(0x197065107911f8c06a2,14,51),(0x45e6dec6f56ed3cee,14,52),(0xec52d9fcf69ecf8c2,14,58),(0x133314dc99415fa1254,16,55),(0x2068825bbb3399c3020,17,35),(0x3e76de81421f93797c,20,45),(0x3221bc83a9e96ec068,21,25),(0x7ba464989092b8e31e,21,45),(0x7d74e01dce571f3932,21,56),(0x3b331bfd72b26b234c,21,58),(0x768771abefdbce0a9a,22,55),(0x18a0c94f8fedb1ee0d8,24,35),(0x3d92a7a54e95a5ac8,24,42),(0x3cb9fbc6be8a961c6ae,24,45),(0x56a8ef4d5f92c92de4,24,47),(0x1502d5b092e51c92888,24,49),(0x3bb754c63e853d40128,24,51),(0x1fbb782d30f63cf0c56,24,52),(0x6495c21d1c2c7cac82,25,39),(0x4582f2b1f60fc2fa,25,43),(0x10ec52993275003076,25,54),(0x7f38522b1b984024c6,25,58),(0x18709cc30b5476c57b0,29,45),(0x14cdaa3b0c835000b7a,29,51),(0x57fb8e80864e7945d2,31,52),(0x165e802b4af6a8ca79c,32,35),(0x332ab39b2c308429b84,32,36),(0x455d6da339ca9e2656,32,45),(0x55728d7e6083dc91d4,32,49),(0x1f5cddd4f69665b363e,32,55),(0xaac0ce206d782a98f2,33,45),(0x5d75bdb4a0b36f2d4a2,35,39),(0x7213e8cad05e255a18,35,43),(0x187b8d0b7b9b989dfe,35,54),(0x2e35cfd93bfcdcfe5e8,35,56),(0x94b2ef51495428d090,36,39),(0x8978347d6e46ca9d2,36,51),(0x3849836d592724e1f2,36,56),(0x8febdea6af419895ad,37,58),(0x5efb7f6ab097aae3d,38,45),(0x511ab821a372e523f,39,42),(0xeb29c3d1d335b4084e,39,45),(0x77c90407f1e337588,40,55),(0xbe424f8029561f185,40,58),(0x2c37b862b24d57ec,43,43),(0xb55b7511ed9315298,43,45),(0x192b7a0318cbcb372f,43,47),(0x4fa2398c3ca56f06a,43,49),(0x176044730f769fec8c,43,51),(0x1297ca1ac4cc1824cb,43,52),(0x8d2a239be53bd8699e,45,53),(0x90a56968c2e2fb75a9,47,47),(0x4392889566c3a0efe2,47,50),(0x55f520cee467b510f9,47,53),(0x19bf68f83db98a9900,47,56),(0x1a37c3a482b0cf73ecb,47,57),(0x258f59b66f4231e3e0c,48,58),(0x1d31f8e6645bcbb06d0,49,49),(0xbaf795d0e58f933724,49,51),(0x1d1ca43985265a1870f,49,58),(0xa8a7f6f944bbff1c6b,50,55),(0x29620737ab673c22fa6,51,52),(0x1b8e1173b356f6edc2c,51,55),(0x1c54a6f446cf58498b1,52,55),(0x258166707f30ed7bee2,52,58),(0xbd83dbeb1b9f3a0eb2,53,55),(0x1b4c1fce721e4f2a861,55,55),(0x1788dbb159f73ffe953,56,56),(0x2581bbc90590ce7d326,58,58)]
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
theorem conclusion : AffineWireTree.Solves t4035 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4035

namespace W113Vega13.C08.N4036
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4036
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4036.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x44628,0x200100111100,[.raw 2 0x3fdf55f 8 0x138020130020c04]⟩,⟨2,0x23c5d,0x1200100111100,[.raw 2 0x1fdf55f 8 0x138020c04013002]⟩,⟨2,0x258a6,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013a02]⟩,⟨2,0x26a52,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013a02]⟩,⟨2,52095,0x1200101111000,[.raw 2 0x1fdd57f 8 0x12f020134020204]⟩,⟨2,0x1fbb1,0x1211011000011,[.raw 2 0x1d75ff5 8 0x130020c04013802]⟩,⟨2,79251,0x110101001012,[.raw 2 0x35ddf77 21 0x137020d2b072a012602ac230a1a78183c0e02c50f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4036.length) := [(3399,0,0),(7057,0,1),(7106,0,2),(7250,0,3),(6985,0,4),(6947,0,5),(7102,0,6),(7209,0,7),(7217,0,8),(6869,0,9),(7338,0,10),(7561,0,11),(6861,0,12),(3427,1,1),(7015,1,2),(7025,1,3),(7146,1,4),(6706,1,5),(7171,1,6),(7664,1,7),(7127,1,8),(7153,1,9),(7241,1,10),(7152,1,11),(6840,1,12),(19749,1,42),(0x14e735,1,45),(0x10333a,1,49),(0xcadb3,1,51),(0xe702a,1,52),(3499,2,2),(7173,2,3),(7201,2,4),(6790,2,5),(7048,2,6),(7300,2,7),(7071,2,8),(7071,2,9),(7165,2,10),(7307,2,11),(7230,2,12),(3411,3,3),(7106,3,4),(7345,3,5),(7283,3,6),(7227,3,7),(7166,3,8),(7270,3,9),(7083,3,10),(6683,3,11),(6591,3,12),(3458,4,4),(7365,4,5),(7200,4,6),(7249,4,7),(7126,4,8),(7220,4,9),(7082,4,10),(6884,4,11),(7117,4,12),(3014,5,5),(6914,5,6),(7804,5,7),(7078,5,8),(6882,5,9),(7360,5,10),(7820,5,11),(7152,5,12),(3486,6,6),(6901,6,7),(7109,6,8),(6926,6,9),(7162,6,10),(7511,6,11),(0x5225db,6,12),(0x22517,6,14),(0x7ca88,6,35),(51830,6,42),(0x110b38,6,45),(0x6d51c,6,49),(0xdaa79,6,52),(2615,7,7),(7310,7,8),(6430,7,9),(7172,7,10),(7912,7,11),(6756,7,12),(3489,8,8),(7348,8,9),(6948,8,10),(6811,8,11),(7671,8,12),(3247,9,9),(7454,9,10),(8199,9,11),(6537,9,12),(3425,10,10),(6541,10,11),(7724,10,12),(2614,11,11),(7834,11,12),(2309,12,12),(0x1d954,12,25),(0x18035f,12,36),(0xfb186,12,57),(10073,13,43),(0x19044,14,14),(19206,14,43),(0x4da35,14,51),(0xe53d5,14,55),(6382,16,36),(0x7f261,20,36),(0x3b1a8,20,51),(2733,21,24),(72502,21,56),(0x32463,24,25),(0x1420e0,24,35),(0x1045a8,24,45),(0x9a32e,24,49),(0x2d4c5,24,51),(0xe4107,24,55),(0x36e79,24,58),(0x6a101,25,53),(0x1d2be,25,56),(71843,25,57),(0x6cb63,29,36),(6146,29,43),(0x7fb7a,29,45),(0xabdbb,29,51),(58943,29,55),(0xd6c90,32,35),(0x813b1,32,36),(1889,32,43),(0x3c6d9,32,47),(0xe2216,32,55),(0x2a261,32,56),(0x11512a,33,35),(0x7f034,33,45),(0x1b050,33,51),(96967,33,55),(0x4a426,33,58),(0x4409d3,35,36),(0x1b91e,35,43),(0xebb7a,35,53),(0x10fa8e,35,56),(0x4525d,35,57),(0x5074f,36,36),(0x18fb8,36,43),(0x4220c,36,54),(0x3269ca,36,55),(0xf8c6e,36,56),(49181,39,45),(9073,39,51),(0x9528f,39,55),(0x69cd0,39,58),(1734,42,57),(1344,43,43),(80496,43,47),(35674,43,49),(18081,43,51),(40545,43,52),(27452,43,55),(0x364be,45,57),(0x93f37,47,57),(0x24d18,49,54),(0x109f7c,52,53),(88587,52,55),(0x1deed1,53,55),(0x1047cc,53,58),(0x4efe6,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2122,![7,17,12,-8,-6,40,5,-38,3,2,-7,-16,-8]),(2052,![2,11,-3,17,5,-4,-12,-22,-6,-8,-5,17,40]),(36053,![1,2,1,-4,-1,-2,1,0,1,1,0,1,1]),(519,![10,0,1,-3,-3,7,5,24,-11,25,-15,-40,35])]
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
theorem conclusion : AffineWireTree.Solves t4036 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4036

namespace W113Vega13.C08.N4037
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4037
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4037.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2d43e,0x200100111100,[.raw 2 0x3fdf55f 8 0x138020130020c04]⟩,⟨2,0x19424,0x1200100111100,[.raw 2 0x1fdf55f 8 0x138020c04013002]⟩,⟨2,0x3a51e,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x1b836,0x1211011000011,[.raw 2 0x1d75ff5 8 0x130020c04013802]⟩,⟨2,49785,0x1211010000011,[.raw 2 0x1d77ff5 10 0x134020c040138020604]⟩,⟨2,14596,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,27929,0x211010000111,[.raw 2 0x3d77fd5 8 0x134020204012f02]⟩,⟨2,1351,0x110101000102,[.raw 2 0x35ddfdf 29 0x139020f37143528340533282f012b121a10190e1806160c1402125519]⟩,⟨2,99869,0x110101001012,[.raw 2 0x35ddf77 21 0x137020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x2334b,0x110101001102,[.raw 2 0x35ddf5f 31 0x13902030414362d34022b3222021a26190a180a1402130210020d500c7d19]⟩,⟨2,21829,0x1001010110102,[.raw 2 0x1f775df 21 0xd2b072a012602ac230a1a78183c0e02c50f013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4037.length) := [(919,0,0),(4139,0,1),(3383,0,2),(3917,0,3),(3818,0,4),(4387,0,5),(4095,0,6),(2567,0,7),(4001,0,8),(4054,0,9),(3727,0,10),(3534,0,11),(2870,0,12),(1627,1,1),(3151,1,2),(2781,1,3),(3758,1,4),(3512,1,5),(4004,1,6),(3579,1,7),(3730,1,8),(3418,1,9),(3266,1,10),(2397,1,11),(3306,1,12),(0x6b6bd,1,35),(41620,1,40),(0x4b72a,1,47),(0x665f2,1,49),(0x269a5b,1,52),(1568,2,2),(2902,2,3),(3674,2,4),(3389,2,5),(3635,2,6),(4111,2,7),(3337,2,8),(4053,2,9),(3338,2,10),(3274,2,11),(2674,2,12),(0x480b0,2,55),(1112,3,3),(3818,3,4),(4199,3,5),(3931,3,6),(4339,3,7),(3187,3,8),(2769,3,9),(3602,3,10),(2188,3,11),(3092,3,12),(61540,3,57),(1582,4,4),(2932,4,5),(2869,4,6),(3112,4,7),(3488,4,8),(3303,4,9),(3544,4,10),(3878,4,11),(3789,4,12),(474,5,5),(2412,5,6),(4057,5,7),(3951,5,8),(4163,5,9),(3344,5,10),(4468,5,11),(4180,5,12),(1116,6,6),(3262,6,7),(4259,6,8),(3207,6,9),(4193,6,10),(3322,6,11),(0x75fd3,6,12),(0x8a16c,6,20),(0x1a269,6,25),(0x1099cc,6,29),(0x17006e,6,35),(0xdc596,6,45),(0x2d78d7,6,52),(1439,7,7),(2900,7,8),(3001,7,9),(3414,7,10),(4592,7,11),(4313,7,12),(2033,8,8),(3081,8,9),(3373,8,10),(2107,8,11),(3945,8,12),(1704,9,9),(3324,9,10),(2858,9,11),(2212,9,12),(71664,9,24),(1424,10,10),(3469,10,11),(4861,10,12),(1618,11,11),(2345,11,12),(1489,12,12),(0x1e80a4,12,36),(0x2a4ee,12,51),(0x3433b,14,51),(4309,17,43),(95577,17,57),(41501,20,24),(0x2e8c6,20,51),(27275,20,56),(0x2d6f5,20,57),(0x116894,24,35),(43021,24,46),(0x10d4a9,24,55),(47842,24,57),(81563,25,29),(2150,25,38),(0x1ef2c,25,46),(632,29,43),(0x2d964,29,45),(7619,30,57),(0x46a3b,31,57),(64537,32,45),(0x1bd0e,32,55),(0x34a9e,32,56),(63042,32,57),(0x613dd,33,35),(0x94ad2,33,55),(0x2213a,33,57),(0x4f0e59,35,36),(29448,35,43),(0xa38bd,35,53),(54181,35,54),(0x112544,36,47),(0x679a0,36,49),(0x1d832,36,52),(0xc8065,36,57),(14236,37,43),(2025,38,43),(0x6d464,39,47),(0x69e4b,39,57),(7496,43,45),(9573,43,47),(85495,43,52),(0xf1c6b,45,53),(0x10f178,46,51),(0x3fbb9,46,56),(0xe1f2d,47,53),(0x14ea16,49,51),(95315,49,54),(0x23e1b,49,57),(0x77e1f,52,53),(0x9449c,53,55),(82438,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(162,![17,12,24,14,-16,30,2,-40,-8,-5,-15,-9,4]),(250,![23,4,3,22,-8,-40,-6,-5,8,6,-13,17,38]),(0x1ef9b,![2,4,-2,0,0,-1,-2,1,-4,0,2,0,-2]),(2841,![5,-2,-17,-1,-1,-40,-3,23,18,19,1,6,4]),(906,![7,-16,-8,3,1,-2,-10,21,-15,-39,7,8,40]),(49113,![2,-1,-1,-2,4,0,1,-1,-2,2,-2,-2,2]),(3259,![18,-9,-11,-19,40,1,6,-7,-24,23,-22,-15,18]),(720,![13,2,25,11,-19,9,-7,-22,-18,-28,-11,18,40]),(236,![13,17,-13,10,-1,-15,14,-12,40,-6,8,-32,29]),(0x1d0dd,![1,3,0,-2,-3,-3,1,2,-2,4,1,1,2]),(666,![12,27,2,-18,-26,-29,8,21,-24,40,9,8,22]),(293,![40,-26,-11,-34,7,1,3,28,-17,-26,-6,-27,7]),(684,![14,7,5,6,-15,-19,-40,5,8,-15,24,1,-19])]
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
theorem conclusion : AffineWireTree.Solves t4037 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4037

namespace W113Vega13.C08.N4040
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4040
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4040.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,30093,0x110101021001,[.raw 2 0x35ddf7d 12 0x1350131012d060137020104]⟩,⟨2,0x1a1ef,0x110101020001,[.raw 2 0x35ddffd 14 0x1390131012d0601370203020106]⟩,⟨2,1306,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,954,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x27d37,0x2100101111000,[.raw 2 0x37dd57f 6 0x12f02013802]⟩,⟨2,0x27f82,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩,⟨2,32042,0x101201010011,[.raw 2 0x377ddf5 8 0x12d020104013102]⟩,⟨2,0x2294e,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,77438,0x110101020011,[.raw 2 0x35ddff5 17 0x1e3901293c240a210c1d550b0137020304]⟩,⟨2,0x33418,0x110021001011,[.raw 2 0x35fdf75 23 0x1330203c2370b2a042902de242821461d01dc1805d50f]⟩,⟨2,5605,0x1001120110100,[.raw 2 0x1f5f5df 23 0x3c2370b2a042902de242821461d01dc1805d50f013302]⟩,⟨2,11695,0x1101021010001,[.raw 2 0x177ddfd 12 0x1370133012d020c08012702]⟩,⟨2,34792,0x1001010121100,[.raw 2 0x1f7775f 17 0x1370203041e3901293c240a210c1d550b]⟩,⟨2,20653,0x120001010011,[.raw 2 0x37fddf5 10 0x1390201380131012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4040.length) := [(10109,0,0),(20640,0,1),(19208,0,2),(20111,0,3),(18001,0,4),(21430,0,5),(19097,0,6),(18746,0,7),(19704,0,8),(20465,0,9),(19286,0,10),(21407,0,11),(21084,0,12),(9764,1,1),(20128,1,2),(19675,1,3),(20283,1,4),(19872,1,5),(19251,1,6),(19286,1,7),(18901,1,8),(19914,1,9),(19622,1,10),(19809,1,11),(20468,1,12),(65748,1,47),(10284,2,2),(19083,2,3),(20807,2,4),(19182,2,5),(20045,2,6),(20528,2,7),(19534,2,8),(19635,2,9),(19652,2,10),(18983,2,11),(19510,2,12),(10491,3,3),(18970,3,4),(19479,3,5),(20217,3,6),(19675,3,7),(21145,3,8),(19252,3,9),(19523,3,10),(21264,3,11),(19251,3,12),(0x169f5d,3,47),(0x252810,3,52),(0x5e8b3e,3,55),(0x2d27a5,3,57),(10084,4,4),(19633,4,5),(20371,4,6),(21019,4,7),(19576,4,8),(20097,4,9),(20343,4,10),(18430,4,11),(19657,4,12),(10529,5,5),(18634,5,6),(18432,5,7),(18774,5,8),(20467,5,9),(19436,5,10),(20169,5,11),(20927,5,12),(10362,6,6),(20751,6,7),(20603,6,8),(19203,6,9),(20363,6,10),(19270,6,11),(18691,6,12),(0x3e4f1,6,14),(0x3b0432,6,36),(0x5ed36,6,45),(0x1a5a3,6,47),(0x1729ba,6,52),(0xa1630,6,55),(0x13e244,6,57),(10553,7,7),(20227,7,8),(19290,7,9),(20430,7,10),(18495,7,11),(18666,7,12),(10523,8,8),(19100,8,9),(20292,8,10),(20314,8,11),(18836,8,12),(10103,9,9),(19709,9,10),(19477,9,11),(20278,9,12),(10248,10,10),(18823,10,11),(18920,10,12),(11231,11,11),(20457,11,12),(10463,12,12),(0x135b21,12,35),(9554,12,43),(0x9a94a,12,51),(50988,12,54),(3966,14,25),(0x339b0,14,51),(0x3e752,16,51),(24728,17,51),(0x2006f,18,47),(0xecf85,20,36),(0x2e4da,20,51),(0x3d6c9,21,55),(36678,22,51),(84685,22,57),(0x2413d,23,45),(36777,25,25),(0x35b40,25,35),(1597,25,43),(0x8bd38,25,45),(0x1ad08,25,54),(0x23224,28,45),(43430,29,45),(88681,29,51),(0x20e81,29,57),(0x421f1,31,57),(0x733fb,32,36),(0x279cb,32,51),(0x50803,33,57),(21482,35,43),(0x17ece1,35,51),(0xe8822,35,56),(25467,36,38),(0x1ab19e,36,47),(0xfaf75,36,49),(0xf7aab,36,53),(0x38e108,36,55),(0x118cae,36,56),(0x177382,36,57),(0xadda5,39,49),(0x1bf7c,42,57),(16,43,43),(18190,43,47),(14655,43,50),(65075,43,52),(40137,43,55),(0x890e3,44,45),(91950,45,47),(0x8a83f,45,49),(0xfe801,45,53),(0x8c274,45,57),(0x4fcfd,47,47),(0xe8ba7,47,51),(0xe8aa2,47,54),(0xf08af,49,57),(38021,51,52),(0x4130a,51,53),(0x117a1c,53,57),(0x3a428,55,56),(45092,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(18916,![1,-2,-4,0,-1,3,0,-1,1,2,4,-3,-2]),(496,![8,-18,-40,-1,-10,27,1,-10,13,17,38,-28,-15]),(10,![39,10,-19,7,-27,33,-28,-39,-13,11,-21,40,32]),(1200,![20,-40,15,22,12,-17,-6,-9,-20,-3,15,-4,11]),(0x1bfdf,![0,1,0,1,1,0,-4,0,0,-1,0,0,-3]),(2283,![1,13,13,-40,24,17,-17,-3,-38,18,-1,-35,18])]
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
theorem conclusion : AffineWireTree.Solves t4040 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4040

namespace W113Vega13.C08.N4046
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4046
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4046.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2b1514106e1a08664317220,0x1101001010021,[.raw 2 0x177ddfd 6 0x13e02012702]⟩,⟨2,0x6c2568f6a8708bde87994c,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x3bd1f643d54b4be9f7e3f0e,0x1201001010011,[.raw 2 0x1f7ddf5 21 0x13e02043901370434013301320624022302200511]⟩,⟨2,0x24d29e05ba9ae03af5dc04,0x110101021001,[.raw 2 0x35ddf7d 14 0x1350131012d06013e0137012706]⟩,⟨2,0x25704f1906f452b300d35a,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x33150ba2ab8041b153cac70,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0x201d732f7e4afba6273a058,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013902]⟩,⟨2,0xb01ea1bd01a9554bb9642c,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x22c006805dcfc015781ae98,0x110021001011,[.raw 2 0x35fdf75 23 0x1330203c2370b2a042902de242821461d01dc1805d50f]⟩,⟨2,0x177e520c3b8575f4718fcec,0x1001010121100,[.raw 2 0x1f7775f 26 0x13b013701310601963d062b012902ac240a213c1e781d03db0f]⟩,⟨2,0x1ca4180e578ea884bb9a46a,0x1010210101110,[.raw 2 0x1df7757 17 0x53c0a2402200219041402100f0d012d02]⟩,⟨2,0x129e1c0d1677d89429144e4,0x100101111002,[.raw 2 0x37dd57f 14 0x1390135012d022402230a013802]⟩,⟨2,0x16d324785fc47f7709604,0x1010010001112,[.raw 2 0x1df7f57 11 0x13c02192c012b012a1907]⟩,⟨2,0x296d46e1781446463e203da,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13c02012c02]⟩,⟨2,0x9188b14d0c046db50296d4,0x2100101111000,[.raw 2 0x37dd57f 6 0x12f02013802]⟩,⟨2,0xb19c936dbe8f3d86d58516,0x1200101111100,[.raw 2 0x1fdd55f 23 0x53e053c0537052f14240a230220021f06111413013402]⟩,⟨2,0x2d0a9530dd7ad154c673dd8,0x1000120111100,[.raw 2 0x1fdf55f 27 0x193c1937192f012b32240220021f081e0219161802105017013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4046.length) := [(0xbb6c54fb37c983db0ae76c0,6,29),(0x42949b56ae659eb971e410,6,38),(0x1c6452c9aff5ad8821ce72c,6,52),(0xfcc4deea5c764610b6c7a0e,6,55),(0x470c003801df7fc1bbdd450,13,35),(0x1af6cf06e4f665a85521216,14,60),(0xae842b7440cf2ebcb2fa624,16,35),(0x2ce9ce417870ee7421c82ec,16,36),(0x98cf5c368c862e7cb5fdaac,16,60),(0x1eeafe3b23da24f02b7dbdc,18,25),(0x2f55f5318b300e5df8ad90,20,43),(0xd9b1fb0319d189df5788be,20,60),(0x1c98753393f1db791a7f74,21,25),(0x116b7428598d89f2b7f6dcc,21,29),(0x22e7b912ff143cb19393a92,21,39),(0xd63b6c163345a92d800ed8,21,55),(0x1efc5e617ef06c1ecb76160,22,25),(0x7b17eabcc041fc0cfb249a0,22,36),(0xf2cd96caffc4a5a1e96dde0,24,47),(0xa921e4e4a4f2fc6a9ead3cc,24,57),(0x91249eb946887016ff6f50,25,25),(0xe91a54c991a00dcf47fb4,25,42),(0x1577e0f4abbec5e67d4a6ae,25,52),(0x4c02f717518276a2f666c2e,25,56),(0xb27e2d461b12bc0d16c4f16,25,57),(0x7717572bf5d7856f6b3c7b4,25,62),(0x60e0c20fd6434c54e4753a2,26,60),(0x3c24d612e3236bbcfd7b2d4,29,35),(0x138ce1672b7507f1caa5ad78,30,35),(0x8669f5d50d263b072032298,30,51),(0x4492a4d035f3f2f3bcccb1e,31,55),(0xac2a96e09201cdefee77a90,32,36),(0x538b41ebd121e1e91c41a,32,43),(0x20f4532465aa5cd3985707a,32,45),(0xba606382107cf7dbe8181b0,32,51),(0x756e6d12ab80c502bc85f52,32,55),(0x376c4485ecfc05b909bda,34,43),(0x3a7afb5bff5e29b84b57a2,35,43),(0x31eaec914b9367a7718e84c,35,54),(0x6f7fa1f0b3c950169887dc2,35,55),(0xce33512bc050c930edfc36a,35,61),(0x24c3edfb13c59c764ed6fc2,36,42),(0x2a3461861df1adfd9103b820,36,54),(0x1cbade4b72e2660f6fd5ca4c,39,45),(0x2eba35582ae474a0849cca79,39,49),(0x181c088e412181b67c4fbc,40,43),(0x5d8c67c9b5edb3ba672640,42,51),(0x3b84b7174baaf75eeb08b,43,43),(0x1227f69b7021903d100d7f1,43,47),(0xb52e5517277e5327924819,43,49),(0x42176ea9fb1385a9f98995,43,52),(0x9bd2ec9b67a6a3c76f2898,43,55),(0x44adf8b7e02d5212caf83b,43,61),(0x2a90159d491ed50ee9bf66dc,45,53),(0x1779b8a40040e70c628e094d,47,47),(0xaa8309a7cedb19c9e907228,47,52),(0x61b75ba4f623eef2ff134b0,47,54),(0x633888c31148bbb558e35b1,47,57),(0xcfe0c1c956e2f250a25ab53,47,59),(0x13b7467848fbd7465b06fae9,49,51),(0x18ff3d06a34a308caa39a34a,49,59),(0x16392f8611c4e311c8f3abd1,51,51),(0x4e9dcac5672f2d4339198e0,51,55),(0x13c9ab7f765e38c22b7cbbc4,52,59),(0x5656d7ff5aa20b5f77421f9,53,57),(0xc1f73bef8d86ca035bf0c9a,54,60),(0x439b7f1abea4ce7678bc3d3,54,61),(0xb2081a21d43eea2c931ad61,55,55),(0x36880a6a37718253f669534,55,59),(0x127bdd32f4b66eea1d72c599,55,60),(0x171709653e4f967a4478dde8,56,60),(0x5bb9ab041733baa6d873ac5,59,61),(0x1934d88560bd88225b6e2cef,60,61),(0xbc079856c4de68f35fc2d7d,60,62),(0x4a4bb3f06843ee992bcf686,62,62)]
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
theorem conclusion : AffineWireTree.Solves t4046 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4046

namespace W113Vega13.C08.N4047
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4047
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4047.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xbca64019535696472c4644a0,0x1101001012011,[.raw 2 0x177ddf5 6 0x13a02013e02]⟩,⟨2,0x12f3c7e569af5d0449bd9b610,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013e02]⟩,⟨2,0x1e6fe14b8e9b297973e23bc6c,0x1101021010011,[.raw 2 0x177ddf5 23 0xa3b05370534052f142402190218040e020d0f13013e02]⟩,⟨2,0x13091c314276069842a1b5cee,0x110101020001,[.raw 2 0x35ddffd 29 0x13e013d012d06053c053b053a0f3705360535021e0219021804141415]⟩,⟨2,0xe92b576ce835d17173ee2ea8,0x20110101100,[.raw 2 0x3fd775f 8 0x13e02012e020c04]⟩,⟨2,0x1313e4e936b648048fc378da8,0x10120101100,[.raw 2 0x3ddf75f 23 0x13e020a3b05370534052f142402190218040e020d0f13]⟩,⟨2,0x10abcb362a0de84156f5fc628,0x10210101100,[.raw 2 0x3df775f 10 0x13e02012d020c020106]⟩,⟨2,0x1adad7dce8c1eb68cccf5cc84,0x2100101111000,[.raw 2 0x37dd57f 6 0x12f02013802]⟩,⟨2,0xa47d443c2d17efabb1e92d64,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xb83feb9a4d5dac3d43521326,0x1001010101102,[.raw 2 0x1f7775f 28 0x13c0139012d02230801963d062b012902ac240a213c1e781d03db0f]⟩,⟨2,0xaaff4f025dd1a079a0d315e0,0x100101111002,[.raw 2 0x37dd57f 15 0x193e193b192f012b012a190b013802]⟩,⟨2,0x314d130f344c615ebae5a4a52,0x110201010001,[.raw 2 0x35fddfd 12 0x13e013d012d060139020104]⟩,⟨2,0x10646bf5068f9e4f4bc54140,0x110101010002,[.raw 2 0x35dddff 23 0x13e013d012d06193c193b3239012b012a32233201320f]⟩,⟨2,0x12a6f032c9b3d4bc9e912d0a8,0x1200101111100,[.raw 2 0x1fdd55f 8 0x12f020204013402]⟩,⟨2,0x106e6f69972e6a75b16f45c86,0x110021001011,[.raw 2 0x35fdf75 23 0x1330203c2370b2a042902de242821461d01dc1805d50f]⟩,⟨2,0xee7b5f119c820604c93c3502,0x110101020011,[.raw 2 0x35ddff5 26 0x1963d062b012902ac240a213c1e781d03db0f013b0137013106]⟩,⟨2,0x309f94c00f45f51e24e8957a,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x17b5962720065efdad0da5b3c,0x211010000011,[.raw 2 0x3d77ff5 8 0x13402012f020204]⟩,⟨2,0x4584162844db7c469d91511c,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013902]⟩,⟨2,0x31d417662594949053eaca1a2,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13c02012c02]⟩,⟨2,0x189279d0dd64dda995278a054,0x1010010001112,[.raw 2 0x1df7f57 11 0x13c02192c012b012a1907]⟩,⟨2,0x1a5092dcb5561dd74c7ce5cf6,0x1010020001111,[.raw 2 0x1dfff55 25 0x13c02053e0a37053405300a2f0a2d041e021d021902180f15]⟩,⟨2,0x27ff7305aa348cf857fd13642,0x1000120111100,[.raw 2 0x1fdf55f 27 0x193c1937192f012b32240220021f081e0219161802105017013002]⟩,⟨2,0x179bc0b2ae782faf61680b54,0x110121001011,[.raw 2 0x35ddf75 19 0x5390f330a24021f041d02170210140f013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4047.length) := [(0x880d4561629dd5ee519ceb5c0,13,59),(0x3140b02614fe794e11331128a,13,60),(0x5a5fdb620ae6a98f7bc75bdfa,14,51),(0x7ac035171931c7936a01e6c7e,15,47),(0x2e5cca14df58e8848ae4c53e0,16,54),(0x15ad0c3d1f236e571a17fc3c4,16,59),(0x38988aa7e6958cc2c9cb9b5aa,16,60),(0xe0730fc8b3fcddd8781e021a,17,54),(0x8da0e2b4430eda79e4261a74,17,55),(0x41d45f391759b13872ad28860,17,61),(0x2cb9eed205610e688ebce8010,19,25),(0x7ecd661b5d1ee4e8e63233010,20,36),(0x10632699bfae389b3e6186410,21,29),(0x3b78e81149a9f97870c642596,21,52),(0x2b978078efc131962d48b24f8,23,55),(0x18bdbee33053b4a4cc77341cc,24,55),(0x3d1ee30cdcafd5a6661b488c,25,25),(0x25ad972e63ba932189932e3a,25,38),(0x64799b932b5128e7dfec364,25,41),(0x29c283fe5dd259c1557d9e34,25,42),(0x4b91256339ee9d249a6dd956,25,43),(0x10e23f9e93092872dc0f10f74,25,45),(0x513c1e7f555e70cf1020d9b12,26,47),(0x702e61c218d05b03e20aa0112,26,55),(0x5a397093cf8d9e6de268c34a0,26,60),(0x49f25ceda15227e9687961504,28,36),(0x8b92000fbdd9399a37320d0,29,29),(0x7c8a7c173c2e067dc759961c8,29,45),(0x2abeaf0d2ebb6a094ccd571bc,29,60),(0x212a4845f85750d3d16e0b616,29,62),(0x32260a123d88e7e14b32a790,30,30),(0x36c8a0e75613b5f55661fc298,31,35),(0x36a1e0c3472e8b153b97e9f7e,31,54),(0x40ebd5b895c457d4a155cbf6a,31,55),(0x71a6767f70fe0576514b37a56,31,61),(0xff4684b9ab63a2ab39a210fa0,32,36),(0xb2d6e5aedf660748b8cc78aa8,32,45),(0x44836388bf293fc86a3f7a9f6,32,51),(0x93c27acee2255c93a01d073a,35,43),(0x266b17ea9f4ba05fdc84bb5a,38,47),(0x5fd8e6c32cf4fb3e3aa62e08,38,51),(0x78d0226e8f76bd10ab5ad413,38,55),(0x1163f1a77ad710a60b66e3eda,38,59),(0x10693a4e26e8dcb38458f16e3,39,42),(0x50715a91306c3d20c4ccf57,40,43),(0x5c57d62b23bddc44a2d4aa5d,40,45),(0x5c743232131323416f649a86,40,59),(0xfef5aaee1e2fe2e06a7d406a,40,62),(0x95e3bcb44e1ac6628d9a28a6,41,45),(0x3d60d2357c964c61ce8bf602,41,59),(0x2a482cc62957251b59bc79a4,41,62),(0xd0fcef4b94c6371c95ee8ea8,42,51),(0x1834fda61147654d88a5ca1a,42,54),(0xa06620a6dcc977b1f27ff441,42,55),(0x1a305ebbb9da9cb9271f80eae,42,61),(0x454b63a714516a4213f5aca,43,43),(0x18ab3d2f9725d7267ca44f49b,43,47),(0x177aeb859dfde6374b1978421,43,52),(0x156db5c0c23031080e373d7d3,43,60),(0xfc08a2d53f0706f0f7a65d99,43,61),(0xb5475bc0be6aa19a61e323f0f,47,47),(0x59dcb3d576412ee9de6a7f499,47,54),(0xdab0940faf31cba32bb9886b7,51,51),(0x9c95c3c56b0779aca36c2d12c,51,52),(0x9b2acef754074a29ba35dc091,52,62),(0x8e63a460395faecbed1106dc,54,54),(0x20e50cc2fd8c89a8c189599f2,59,61),(0x19109c6263faa36f156c88eff3,62,62)]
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
theorem conclusion : AffineWireTree.Solves t4047 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4047

namespace W113Vega13.C08.N4048
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4048
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4048.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xc6c96987f741d5e2,0x1010210101100,[.raw 2 0x1df775f 8 0x13102012d020104]⟩,⟨2,0x127d2143751c8bde6,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0xdee8a67753efafc2,0x1010210101110,[.raw 2 0x1df7757 17 0x53c0a2402200219041402100f0d012d02]⟩,⟨2,0x1583d310fe83be38,0x1101201010001,[.raw 2 0x177ddfd 10 0x138012f012d06012702]⟩,⟨2,0x15d716a9ddc6e0c44,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x3fb98eeaa45f463f4,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013902]⟩,⟨2,0xc2985e005dfad40a,0x1101001210001,[.raw 2 0x177ddfd 12 0x138012f012d022308012702]⟩,⟨2,0x614ab5bb3ddb6b36,0x1100201111000,[.raw 2 0x17fd57f 21 0x12f02283d3c38012b14272824101d0a1b02145511]⟩,⟨2,0x63fe5de013cc348c,0x2100101111000,[.raw 2 0x37dd57f 6 0x12f02013802]⟩,⟨2,0x1011135418ec025a2,0x1200101111000,[.raw 2 0x1fdd57f 31 0x12f0201fa3d01fa38029336048d340b2b012664200a1b0a1601d20e06a015]⟩,⟨2,0x199b0ac5e676094d4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0x2265ec70b6c163ca6,0x1001010121100,[.raw 2 0x1f7775f 10 0x137020304012e022404]⟩,⟨2,0xaf46abd292738d8e,0x1200101111100,[.raw 2 0x1fdd55f 8 0x12f020204013402]⟩,⟨2,0x442c4f8a317b4bd1a,0x1000120111100,[.raw 2 0x1fdf55f 27 0x193c1937192f012b32240220021f081e0219161802105017013002]⟩,⟨2,0x3bcb51d3037e1feb6,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13c02012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4048.length) := [(0x1af8b0165d62ccad0,6,52),(0x1043f16c58068301d4,13,35),(0x4657bfddb67a9cef2,14,51),(0x6cb8dbc5c11186f80,14,55),(0x7cde37be8b18a0628,14,60),(0x8a50a51d36c112cf6,15,47),(0xde8148296539e83bc,16,35),(0x11de81fc3780b82074,16,60),(0x6d8ab8b39e769e24a,17,47),(0x36e383d37ef3d5474,17,55),(0x7050f8cdf69da4bc,18,25),(0x31a85f9512957b9aa,18,51),(0x11fcd22990f591a038,20,36),(0x6297128d2ff2a256,20,43),(0xae2905d6f45ac1f4,22,25),(0x128134091d7c911a8,22,36),(0xc69f535afacad4b0,24,35),(0xa4a8e5b4c9430d3c8,24,47),(0x2286001ca07e76a0,25,25),(0x84fb2895dbcc4824c,25,35),(0x305a3ac0784921fc,25,43),(0x34785adcc1b21b7ee,25,47),(0x3f5670a077a89b0c,25,59),(0xe0a206094945fb592,25,60),(0x1f85e53c94b2dbb6,25,61),(0x240b9b1994f0b8ae2,26,47),(0x70790c1654fc1bfc,29,43),(0x906d8c0a22654a6ac,29,61),(0x140935fdbd5fb4c36,30,47),(0x2764827035409440a,30,60),(0x76bdfb47c02767bc4,31,35),(0x2f44a5aa91aa58f3e,31,47),(0x2ee40afdc65fda48,32,32),(0x946ad72c2b4e98f54,32,36),(0x32befc8017fdb3d5c,32,52),(0x48e4ea74fd4671824,32,60),(0x8d67a79b1e660fc0,33,35),(0x2332d4ced12da3d20,35,36),(0x136d52865f7c8784,35,38),(0xb44f8ec416131218,35,41),(0x7113c91ecd5aedbe,35,42),(0xa4d715272bd20300,35,60),(0x1a4914c349ee99976,36,42),(0x1019d312505779f926,36,54),(0xad39426f542965070,36,59),(0x80a34aa5934dadbc,38,51),(0x1e7f0c43a2d1c641,38,55),(0xd1c1361ed7087356,38,61),(0x2964530d37235995,40,51),(0x1475ab4fad73ad16,42,47),(0x183ac38f53b9a142,42,53),(0x12a3af20366744c1,43,43),(0x23da77f5157cbe39b,43,47),(0x1046a245054561606,43,49),(0x94f5d114aa5e3e25,43,52),(0x908e4a38cb843b0,43,53),(0xee60f231d110158b,43,60),(0xef07e55049d54ec54,45,51),(0xe3bc0d6354d8ebd46,45,53),(0x1124cf11c98eb207e6,45,55),(0x103fc6cc25ac3d9b1d,47,47),(0x176ddee82cf1c6433b,47,55),(0x10f0e55ec6a6aa6880,49,53),(0x29b2edef62e12fd48,49,59),(0x39df40930f624037ed,49,61),(0xef6c05bdcc3287433,50,60),(0x1e63492545a42e02f,51,52),(0x24cb692ad12934a70,51,57),(0xa3bba8efac0f667d4,52,59),(0x9ec3132810990097d,52,61),(0xdd2879965f16b247c,53,60),(0x1658f2dd986c493e89,53,61),(0xdc02bf2937dc8f1f7,55,55),(0x100091ce56439d3af0,55,57),(0x1759ff4aef73d1341d,55,60),(0x27bd4e33d65b20097a,55,61),(0x3a137cdd159bbdc1f,60,60)]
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
theorem conclusion : AffineWireTree.Solves t4048 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4048

namespace W113Vega13.C08.N4050
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4050
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4050.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2770c,0x2101001010011,[.raw 2 0x377ddf5 6 0x13d02013102]⟩,⟨2,29166,0x1201001010011,[.raw 2 0x1f7ddf5 21 0x13d02043901370434013301320624022302200511]⟩,⟨2,0x1e229,0x1101001010021,[.raw 2 0x177ddfd 6 0x13d02012702]⟩,⟨2,75381,0x1101201010001,[.raw 2 0x177ddfd 10 0x138012f012d06012702]⟩,⟨2,33328,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,71271,0x1001010121100,[.raw 2 0x1f7775f 10 0x137020304012e022404]⟩,⟨2,27217,0x110021001011,[.raw 2 0x35fdf75 23 0x1330203c2370b2a042902de242821461d01dc1805d50f]⟩,⟨2,75543,0x120101111000,[.raw 2 0x37dd57f 10 0x13c0135013106013802]⟩,⟨2,16671,0x100101111002,[.raw 2 0x37dd57f 12 0x12d02240223020308013802]⟩,⟨2,877,0x211010000011,[.raw 2 0x3d77ff5 8 0x13402012f020204]⟩,⟨2,0x1d77f,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0x19488,0x1200101111100,[.raw 2 0x1fdd55f 8 0x12f020204013402]⟩,⟨2,7568,0x1010210101100,[.raw 2 0x1df775f 8 0x13102012d020104]⟩,⟨2,1311,0x1010210101110,[.raw 2 0x1df7757 8 0x131020104012d02]⟩,⟨2,0x25367,0x110101021001,[.raw 2 0x35ddf7d 12 0x1350131012d060137020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4050.length) := [(6230,0,0),(9977,0,1),(10729,0,2),(10529,0,3),(13043,0,4),(10660,0,5),(10507,0,6),(10516,0,7),(10283,0,8),(11160,0,9),(10527,0,10),(10621,0,11),(10673,0,12),(4962,1,1),(11440,1,2),(11014,1,3),(10040,1,4),(10365,1,5),(12212,1,6),(12073,1,7),(11950,1,8),(11301,1,9),(11608,1,10),(11604,1,11),(10598,1,12),(0x11d267,1,51),(5427,2,2),(11168,2,3),(10606,2,4),(11363,2,5),(11046,2,6),(11023,2,7),(11222,2,8),(11189,2,9),(11324,2,10),(10904,2,11),(11010,2,12),(5892,3,3),(10382,3,4),(10355,3,5),(11188,3,6),(11569,3,7),(11460,3,8),(10875,3,9),(10956,3,10),(11612,3,11),(12008,3,12),(6853,4,4),(10729,4,5),(10138,4,6),(10193,4,7),(9854,4,8),(11245,4,9),(10270,4,10),(10252,4,11),(10800,4,12),(5486,5,5),(11960,5,6),(11454,5,7),(11311,5,8),(11376,5,9),(11481,5,10),(10951,5,11),(10299,5,12),(5517,6,6),(10908,6,7),(11417,6,8),(10699,6,9),(11369,6,10),(11169,6,11),(10575,6,12),(0x6c819,6,25),(0x32959,6,29),(0x44362e,6,52),(0x12fcf8,6,55),(0x23226f,6,60),(0xc54bf,6,61),(5491,7,7),(11351,7,8),(10732,7,9),(11165,7,10),(11319,7,11),(11389,7,12),(5867,8,8),(10471,8,9),(11316,8,10),(11514,8,11),(11158,8,12),(5694,9,9),(10823,9,10),(10893,9,11),(11223,9,12),(5661,10,10),(11228,10,11),(10744,10,12),(0x23315,10,43),(5620,11,11),(11716,11,12),(5888,12,12),(0x34ca1,12,43),(13511,17,43),(0x53e1d,20,47),(0x45a45,20,57),(0x32df7,21,53),(97654,24,47),(77764,25,32),(0x63c14,25,35),(0x8df16,25,45),(0x7abbd,25,57),(0x2abe4,25,59),(95864,29,45),(0x1f0e8,29,57),(0x89358,31,36),(180,32,47),(0x2bd42,32,51),(0x734f62,35,36),(24307,35,43),(0x4279f,35,51),(0x1cc488,35,53),(0x256b86,35,55),(0x44ca9,36,36),(0x48331,36,39),(0x37b826,36,45),(0x140340,36,51),(0x59bb9,36,52),(0x1c0c1,36,54),(0x27da52,36,55),(0xf66c7,36,57),(417,38,43),(0x3435e,39,45),(0x66a11,39,47),(363,43,43),(849,43,45),(61638,43,47),(72039,43,52),(51800,43,55),(22188,43,57),(2686,43,58),(0x34eb40,45,53),(0xa4d44,45,55),(84702,45,59),(0xe5f28,45,60),(0xd8c4c,47,47),(0x3d4bc,47,53),(0xc3040,47,54),(0x41877,47,55),(0x39f62,47,59),(0x26dfd,49,49),(0x19d001,49,53),(0xddbbd,51,52),(0x153d9c,51,53),(0xa077a,51,54),(0x13f4b3,51,55),(54044,51,56),(0x5f15d,51,61),(0x955e7,52,57),(0x54218,52,59),(0x1f1353,55,57),(0x9d292,55,59),(0xb7e8b,55,61),(0x3d343,59,61),(0x7a249,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1497,![2,-5,-40,12,-1,3,-1,-1,19,19,19,-24,3]),(677,![1,-7,-5,32,4,-26,-20,6,-2,-1,-15,14,40]),(1587,![4,40,-6,8,-3,25,-20,-18,-8,-9,-4,-5,8]),(1770,![14,16,6,-23,-3,-10,31,3,-3,-1,6,-21,40]),(783,![25,-19,-1,-17,40,2,-19,-16,-34,24,-14,-18,0])]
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
theorem conclusion : AffineWireTree.Solves t4050 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4050

namespace W113Vega13.C08.N4051
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4051
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4051.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x2e7b2d9,0x1101201010001,[.raw 2 0x177ddfd 10 0x138012f012d06012702]⟩,⟨2,0x497939,0x1101021010011,[.raw 2 0x177ddf5 23 0xa3b05370534052f142402190218040e020d0f13013d02]⟩,⟨2,0xa051e5e,0x1121001010011,[.raw 2 0x177ddf5 10 0x138012f012e06013d02]⟩,⟨2,0x58507c,0x120101111000,[.raw 2 0x37dd57f 10 0x13c0135013106013802]⟩,⟨2,0x31576b9,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013802]⟩,⟨2,0x3321b86,0x2100101111000,[.raw 2 0x37dd57f 6 0x12f02013802]⟩,⟨2,0x20e3c6c,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x166243e,0x20110101100,[.raw 2 0x3fd775f 10 0x13d020138012f012e06]⟩,⟨2,0x125f6a4,0x10210101100,[.raw 2 0x3df775f 12 0x13d02013c013a0138022408]⟩,⟨2,0x2ad66e5,0x10110201100,[.raw 2 0x3dd7f5f 17 0x13d02053a0537053514230813020e190d]⟩,⟨2,0x6b2911e,0x1200101111100,[.raw 2 0x1fdd55f 8 0x12f020204013402]⟩,⟨2,0x3625ba5,0x110101020011,[.raw 2 0x35ddff5 10 0x12e0224040137020304]⟩,⟨2,0x247ac94,0x1001010121100,[.raw 2 0x1f7775f 10 0x137020304012e022404]⟩,⟨2,0x60a235a,0x110021001011,[.raw 2 0x35fdf75 23 0x1330203c2370b2a042902de242821461d01dc1805d50f]⟩,⟨2,0x67e683f,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0x14f3aa3,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013902]⟩,⟨2,0x272b39f,0x10210101110,[.raw 2 0x3df7757 10 0x127020138012f012d06]⟩,⟨2,0xd48409,0x1010210101110,[.raw 2 0x1df7757 8 0x131020104012d02]⟩,⟨2,0x11edff2,0x110101021001,[.raw 2 0x35ddf7d 12 0x1350131012d060137020104]⟩,⟨2,0x1e26773,0x1210010001111,[.raw 2 0x1df7f55 6 0x13202013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4051.length) := [(0x80bc2,0,0),(0x1018d3,0,1),(0x101819,0,2),(0x10177d,0,3),(0x101617,0,4),(0x101800,0,5),(0x1017dd,0,6),(0x1018e8,0,7),(0x101706,0,8),(0x101595,0,9),(0x101871,0,10),(0x1018de,0,11),(0x1017db,0,12),(0x80bd4,1,1),(0x1018bc,1,2),(0x101774,1,3),(0x10181c,1,4),(0x101a15,1,5),(0x101644,1,6),(0x1018dd,1,7),(0x1012bd,1,8),(0x1014ac,1,9),(0x1016ac,1,10),(0x101a23,1,11),(0x1016d4,1,12),(0x80c85,2,2),(0x1017ba,2,3),(0x1017e9,2,4),(0x101896,2,5),(0x101744,2,6),(0x101843,2,7),(0x101565,2,8),(0x101647,2,9),(0x1016f7,2,10),(0x1018c3,2,11),(0x1018a5,2,12),(0x80d96,3,3),(0x101727,3,4),(0x101c30,3,5),(0x101372,3,6),(0x101851,3,7),(0x101593,3,8),(0x1015b3,3,9),(0x1015bd,3,10),(0x101927,3,11),(0x1013f7,3,12),(0x80a9f,4,4),(0x1016e9,4,5),(0x101906,4,6),(0x101857,4,7),(0x101aac,4,8),(0x10173a,4,9),(0x101953,4,10),(0x101848,4,11),(0x1016ca,4,12),(0x80dad,5,5),(0x101223,5,6),(0x101844,5,7),(0x10160b,5,8),(0x101571,5,9),(0x1014e2,5,10),(0x101889,5,11),(0x1017f3,5,12),(0x80e91,6,6),(0x1016d9,6,7),(0x101b6d,6,8),(0x101b82,6,9),(0x101a2e,6,10),(0x10154d,6,11),(0x101aa6,6,12),(0x1c5609d,6,25),(0x411374b9,6,47),(0xedd5fb65,6,52),(0x1128548,6,55),(0x80c36,7,7),(0x101572,7,8),(0x101653,7,9),(0x1016d5,7,10),(0x1017ee,7,11),(0x10191d,7,12),(0x80cc7,8,8),(0x101e56,8,9),(0x101886,8,10),(0x101558,8,11),(0x1014b8,8,12),(0x80dfa,9,9),(0x1019ff,9,10),(0x1015b0,9,11),(0x1013f4,9,12),(0x8b6648b,9,43),(0x80c84,10,10),(0x10168c,10,11),(0x1019f5,10,12),(0x33c7177,10,43),(0x80c05,11,11),(0x101b4e,11,12),(0x80b36,12,12),(0x2e1ec40c,12,25),(0x5aeb7bc,12,43),(0x725bb492,12,59),(0x169166e3,14,53),(0x2970d1,17,25),(0x62e77e,17,43),(0x8581035,17,47),(0xa0ad05,20,43),(0x8aeae68,20,47),(0x9df3539,21,55),(0xf316094,24,47),(0x12052cee,25,45),(0x11609294,25,56),(0x73e831a,25,58),(0x42aebb2,29,45),(0x30aa8d82,32,36),(0x39b177,32,51),(0x1b272cfcc,35,36),(0x4ca7b2,35,43),(0x38419ab5,35,55),(0x1d9eb485,35,59),(0x70d6962e,36,36),(0x226322c,36,42),(0x5e20eb4e,36,45),(0x2e805a03,36,47),(0x5cb89cab,36,51),(0x501158d7,36,52),(0x2148f84f,36,60),(0x28f4e195,36,61),(0x1561d862,37,59),(0x1e8e13,43,43),(0x1c3036,43,46),(0x437ced5,43,47),(0xe89176,43,52),(0x27ed905,43,55),(0xa2579a,43,58),(0x58481a7c,45,53),(0x1e816d39,47,47),(0xeaa80f2,47,57),(0x3bc807cb,47,59),(0x138b4a6e,47,60),(0x1f26d124,47,61),(0xf6a68f1,48,59),(0xdf65783,50,53),(0x6549c35c,51,53),(0x1dd8796d,51,54),(0x4b06a5f4,51,55),(0x3f835835,51,61),(0x1215a2be,52,56),(0x3c6a62e7,52,59),(0x2e059339,52,61),(0x17c8429b,53,56),(0x7aed342,54,61),(0x344a26a5,55,57),(0x8bff01a,55,59),(0x617c9946,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x15ef35,![4,3,-9,29,1,2,-40,-8,-8,-8,-1,17,30]),(0x972a4,![2,-16,21,40,-7,-5,-38,35,-27,-25,-18,23,-8]),(0xda90c,![1,34,4,4,2,40,4,-5,-18,-19,-11,-16,-8]),(0x1026fe,![5,20,3,17,7,-11,-17,-9,8,8,-9,-11,40]),(88619,![16,14,9,-34,-7,-21,29,22,-32,-37,22,19,40]),(0x25815,![6,30,13,24,-7,40,-35,9,-35,-38,-22,11,1]),(0x5c64687,![0,2,2,-1,1,-2,0,-1,-1,0,0,1,4]),(0xec69a,![2,18,20,-11,8,-19,4,-10,-5,-4,-1,9,40]),(0xab32e,![11,-20,-8,-1,29,5,-1,-8,-40,25,-13,-4,5])]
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
theorem conclusion : AffineWireTree.Solves t4051 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4051

namespace W113Vega13.C08.N4052
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4052
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4052.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2af0c12,0x1001010121110,[.raw 2 0x1f77757 14 0x13a0137012706013b0135012d06]⟩,⟨2,0x1064dce2,0x110101020001,[.raw 2 0x35ddffd 14 0x13b0135012d06013a0137012706]⟩,⟨2,0x1a22181,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x28f32f3,0x110201010001,[.raw 2 0x35fddfd 12 0x13b0135012d060139020104]⟩,⟨2,0x5df2ce2,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0x1a9f9e2,0x1101021010001,[.raw 2 0x177ddfd 12 0x1370133012d020c08012702]⟩,⟨2,0x9d93691,0x2100101111000,[.raw 2 0x37dd57f 6 0x12f02013802]⟩,⟨2,0x3c1788d,0x1001010121100,[.raw 2 0x1f7775f 23 0x1370203040a3b05360f35052d1424061d0219020e1911]⟩,⟨2,0x29e3ea3,0x1010210101100,[.raw 2 0x1df775f 8 0x13102012d020104]⟩,⟨2,0x1e85db1,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x830b871,0x110021001011,[.raw 2 0x35fdf75 25 0x13302373b018c3701293c240a210c1d161b4218161301fa13]⟩,⟨2,0x890239,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x225639,0x1200101111100,[.raw 2 0x1fdd55f 8 0x12f020204013402]⟩,⟨2,0x1cf0980,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224020306013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4052.length) := [(20935,0,0),(39174,0,1),(40331,0,2),(38020,0,3),(39559,0,4),(38806,0,5),(38835,0,6),(40163,0,7),(37023,0,8),(38224,0,9),(41125,0,10),(38175,0,11),(40113,0,12),(20552,1,1),(39721,1,2),(40498,1,3),(40243,1,4),(38982,1,5),(38793,1,6),(40257,1,7),(39962,1,8),(39303,1,9),(38725,1,10),(38479,1,11),(38369,1,12),(19757,2,2),(37379,2,3),(40174,2,4),(39457,2,5),(39286,2,6),(38796,2,7),(37779,2,8),(42028,2,9),(38752,2,10),(39248,2,11),(39862,2,12),(19377,3,3),(39685,3,4),(40966,3,5),(42521,3,6),(37673,3,7),(40536,3,8),(40165,3,9),(38313,3,10),(41361,3,11),(40069,3,12),(0x14e0a2c,3,36),(0x7fcfc3cc,3,47),(0x4bc8776e,3,52),(0x3bdc54e5,3,59),(19573,4,4),(39061,4,5),(39044,4,6),(40432,4,7),(39652,4,8),(38261,4,9),(40164,4,10),(38530,4,11),(39166,4,12),(19659,5,5),(38699,5,6),(39823,5,7),(40945,5,8),(38580,5,9),(39661,5,10),(39291,5,11),(39636,5,12),(19398,6,6),(39672,6,7),(40887,6,8),(37936,6,9),(39792,6,10),(40628,6,11),(38702,6,12),(0x355677d3,6,36),(0x8523900,6,45),(0x27af9f16,6,47),(0x61dc2f9c,6,52),(0x17dfaff0,6,59),(19622,7,7),(38579,7,8),(41046,7,9),(38722,7,10),(38830,7,11),(38830,7,12),(20634,8,8),(41360,8,9),(36879,8,10),(41326,8,11),(38942,8,12),(19351,9,9),(40788,9,10),(38039,9,11),(37462,9,12),(19424,10,10),(40080,10,11),(40872,10,12),(20508,11,11),(40188,11,12),(20239,12,12),(0x8d132e39,12,35),(0x3de19f4,13,51),(0x38d952c,14,51),(0x8bde20a,14,53),(0x5d5e2fa,17,51),(0x245f4b6d,20,36),(0xceef15,20,43),(0x1402a3c,21,55),(0x188b65c,22,55),(0x3ff1b7c,25,45),(0x585e8cd,28,51),(0x8c7dd66,29,45),(0x8ce6cb7,31,47),(0xbc16e3e,32,36),(0xca0ed65,32,51),(0x8c096eb,33,47),(0xe48c6c5,35,35),(0x6df8ff5d,35,36),(0x52579bf,35,43),(0x4b4e81a8,35,51),(0x65a4646d,35,53),(0xb918eab4,35,55),(0x92b73b6,35,56),(0x3548eec2,35,58),(0x6272c9e0,36,47),(0x5fbce170,36,53),(0x1465923ac,36,55),(0x3b673e3a,39,47),(0x489355,43,51),(0x8e562f,43,52),(0x1c7000,43,53),(0x2068eb6,43,55),(0x124de0f,43,56),(0x18ea12f,43,58),(0xa7205dd,44,51),(0x5f535c4,45,46),(0x9c2210ca,45,47),(0xb396f0a3,45,53),(0x2940b621,45,55),(0x944d9b6,47,54),(0x31981940,47,57),(0x339e0b37,47,58),(0x259bcaf5,50,51),(0x1cb2aee2,50,53),(0x15c193e,51,52),(0x48c36e8,51,54),(0x1ff2856d,51,58),(0x2cfbe822,52,57),(0x1c2df5a,52,58),(0x14c0bf,53,57),(0x51c035cc,53,59),(0xa9fc4e98,55,57),(0x548a9ecf,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3f139,![26,-40,5,-9,-12,-2,-14,-24,-22,-12,37,14,34]),(0xd2d2c,![9,-9,1,40,11,-15,-33,11,-3,-2,-12,-9,4]),(0x18111e2,![1,-4,3,-1,-1,-2,2,0,-1,-1,2,0,1]),(0xce050,![8,-21,-40,-33,-13,15,6,-5,22,8,25,-6,-18]),(0x87dc4,![11,14,-14,-31,15,-3,40,-12,-26,30,-21,-1,33]),(64655,![40,3,-12,-8,15,0,-29,12,-28,-24,11,-30,13]),(0x25b21,![11,23,-17,30,5,-7,-40,-10,-3,-6,6,-9,35]),(0x909f0,![15,0,22,-22,7,-12,23,-5,-31,-15,6,-1,40]),(0xd06bf,![33,-34,-29,-23,3,-12,-8,-29,15,-6,40,2,-8]),(0x4ede7,![16,11,-37,-11,23,15,8,-23,-34,40,-32,26,-4]),(0x2d03b,![26,4,1,-15,-15,-33,-19,40,-16,31,-2,-21,-12]),(0x14a8eb,![12,-40,-10,-24,-14,-2,20,2,6,-5,21,10,-18]),(0x2187e06,![2,-1,1,3,-1,-2,-2,1,-3,-4,3,1,2]),(0xdf8b4,![26,8,27,-40,4,-19,-17,21,-34,33,4,-34,-16]),(0x24029,![29,21,-33,-1,17,-11,37,-15,-40,6,-8,23,10])]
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
theorem conclusion : AffineWireTree.Solves t4052 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4052

namespace W113Vega13.C08.N4053
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4053
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4053.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3de0d,0x110101020001,[.raw 2 0x35ddffd 20 0x13a01380135012f012d0a013901370135020108]⟩,⟨2,24715,0x1101201010011,[.raw 2 0x177ddf5 16 0x138012f012d020108013a0139013506]⟩,⟨2,78055,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,87041,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013802]⟩,⟨2,82009,0x2100101111000,[.raw 2 0x37dd57f 6 0x12f02013802]⟩,⟨2,0x2869a,0x110021001011,[.raw 2 0x35fdf75 23 0x1330203c2370b2a042902de242821461d01dc1805d50f]⟩,⟨2,66345,0x1001010121100,[.raw 2 0x1f7775f 35 0x13901370135062d3a1438143641352d2f012b01822402212e1d0a190210120e01a019]⟩,⟨2,39665,0x1200101111100,[.raw 2 0x1fdd55f 8 0x12f020204013402]⟩,⟨2,48778,0x10210101100,[.raw 2 0x3df775f 16 0x13a01390135060138012f012d020108]⟩,⟨2,8480,0x100101111002,[.raw 2 0x37dd57f 14 0x1390135012d022402230a013802]⟩,⟨2,68278,0x1121001010011,[.raw 2 0x177ddf5 14 0x138012f012e06013a0139013506]⟩,⟨2,38647,0x1010210101100,[.raw 2 0x1df775f 8 0x13102012d020104]⟩,⟨2,39003,0x1010210101110,[.raw 2 0x1df7757 10 0x138012f012706012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4053.length) := [(2714,0,0),(4623,0,1),(4069,0,2),(4556,0,3),(5212,0,4),(5199,0,5),(4066,0,6),(4654,0,7),(4115,0,8),(4604,0,9),(4510,0,10),(4471,0,11),(5098,0,12),(0x368499,1,1),(4283,1,2),(4050,1,3),(4662,1,4),(5024,1,5),(0x1971a4,1,6),(4763,1,7),(4786,1,8),(5038,1,9),(4937,1,10),(4445,1,11),(4562,1,12),(19375,1,17),(0x6b383,1,35),(0x92f8f,1,47),(2859,2,2),(5283,2,3),(4077,2,4),(3709,2,5),(5007,2,6),(4403,2,7),(5964,2,8),(4586,2,9),(6059,2,10),(5030,2,11),(4677,2,12),(3239,3,3),(4614,3,4),(3630,3,5),(4484,3,6),(5258,3,7),(5583,3,8),(5319,3,9),(4306,3,10),(4789,3,11),(3672,3,12),(41067,3,43),(0x62edf7,3,47),(0x1f47fd,3,51),(0x248dfa,3,52),(0x395ac,3,54),(0x22046e,3,55),(0x80f83,3,58),(2566,4,4),(5107,4,5),(4400,4,6),(4854,4,7),(4264,4,8),(4859,4,9),(4302,4,10),(4443,4,11),(4664,4,12),(2907,5,5),(4815,5,6),(4653,5,7),(3856,5,8),(4700,5,9),(4540,5,10),(4329,5,11),(5273,5,12),(2846,6,6),(4970,6,7),(4970,6,8),(5067,6,9),(4454,6,10),(5065,6,11),(4290,6,12),(0x248406,6,52),(0x63e6d,6,54),(2599,7,7),(4961,7,8),(5342,7,9),(4058,7,10),(4625,7,11),(3884,7,12),(2696,8,8),(4798,8,9),(4723,8,10),(5324,8,11),(4355,8,12),(2679,9,9),(3597,9,10),(4850,9,11),(3812,9,12),(2985,10,10),(5389,10,11),(6182,10,12),(2319,11,11),(4551,11,12),(3156,12,12),(11610,12,43),(0x19484,12,53),(96593,14,51),(0x3e6ed,14,53),(13165,16,51),(0x44abc,16,53),(67219,17,54),(0xa13aa,20,36),(15157,20,43),(7919,20,51),(31322,22,55),(5278,25,25),(36145,25,35),(0x37c09,25,45),(24371,25,47),(0x3b8c0,29,45),(91955,30,51),(0x219bd,31,58),(0x7369b,32,36),(0x3f9e6,32,51),(0x289b5,32,53),(0x1bcc3a,35,36),(84254,35,43),(0x1e06b,35,47),(0x27b09,35,51),(0x6ecb2,35,55),(0x2d8b1,36,44),(0x249499,36,47),(96197,36,53),(0x21cffb,36,55),(0x8f2c3,36,58),(0x1dccc,39,47),(536,43,52),(41981,43,53),(48980,43,55),(48456,43,56),(0x40e27,44,45),(0x289ba,45,45),(0x1aaad1,45,47),(0x31b247,45,53),(0x3661d,45,55),(0x10e423,45,58),(0x7fed9,47,53),(0x592de,47,54),(0x79e3d,49,51),(0x35e24,50,51),(0xc37e9,50,53),(62255,50,58),(0x6cc4b,51,55),(0x6227e,51,58),(0x37093,52,53),(0x112b1c,53,58),(11571,54,54),(96142,54,55),(0x9ea42,54,57),(0x2272e4,55,57),(0x75ab5,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(294,![4,11,40,-3,5,-2,7,8,-26,-16,-31,25,14]),(244,![4,-3,6,-34,-5,10,-1,-23,-8,-25,40,-1,39]),(433,![15,-18,5,28,7,-9,-40,-3,-2,-10,2,-2,11]),(416,![22,11,-40,-18,20,35,-15,5,-33,4,-27,-15,8]),(1079,![4,28,-2,24,9,11,-33,12,-17,-1,-40,13,1]),(0x24f73,![1,2,1,-3,2,0,3,0,-4,0,-1,-1,4]),(15074,![0,3,-3,-3,2,1,-1,-4,3,4,0,-1,-1])]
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
theorem conclusion : AffineWireTree.Solves t4053 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4053

namespace W113Vega13.C08.N4055
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4055
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4055.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,47632,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x19ba6,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x22c57,0x200101111000,[.raw 2 0x3fdd57f 10 0x138020134020c020206]⟩,⟨2,12204,0x1200101111000,[.raw 2 0x1fdd57f 8 0x12f020134020204]⟩,⟨2,0x2046e,0x110101020011,[.raw 2 0x35ddff5 10 0x12e0224040137020304]⟩,⟨2,5069,0x211010000111,[.raw 2 0x3d77fd5 8 0x134020204012f02]⟩,⟨2,37275,0x1211010000111,[.raw 2 0x1d77fd5 10 0x134020c020206013802]⟩,⟨2,82369,0x100101211000,[.raw 2 0x37ddd7f 19 0x138021937012b012a0a1d14160a150a104b0f]⟩,⟨2,5241,0x1001010121000,[.raw 2 0x1f7777f 36 0x1390201c837019636072b022a058a2401aa214620018c1d0a193c150a1001820e05d519]⟩,⟨2,0x2c146,0x1001020111000,[.raw 2 0x1f7f57f 27 0x139021937072b022a02de240a21141f461e461b3c0e0a0d039015]⟩,⟨2,174,0x1001120110100,[.raw 2 0x1f5f5df 23 0x3c2370b2a042902de242821461d01dc1805d50f013302]⟩,⟨2,20503,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,84572,0x1011010200111,[.raw 2 0x1d77fd5 19 0x1937012b012a0a1d14160a150a104b0f013802]⟩,⟨2,13515,0x1200101111100,[.raw 2 0x1fdd55f 8 0x12f020204013402]⟩,⟨2,6354,0x200101111100,[.raw 2 0x3fdd55f 10 0x1380202040134020c04]⟩,⟨2,3934,0x1001010120110,[.raw 2 0x1f777d7 12 0x13702010401350131012d06]⟩,⟨2,9057,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224020306013002]⟩,⟨2,53653,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,5071,0x110101020111,[.raw 2 0x35ddfd5 36 0x1c837019636072b022a058a2401aa214620018c1d0a193c150a1001820e05d519013902]⟩,⟨2,52814,0x110101021001,[.raw 2 0x35ddf7d 12 0x1350131012d060137020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4055.length) := [(8480,0,0),(17327,0,1),(17202,0,2),(15087,0,3),(17564,0,4),(18138,0,5),(18331,0,6),(16388,0,7),(16788,0,8),(18340,0,9),(15603,0,10),(16790,0,11),(17647,0,12),(8841,1,1),(17028,1,2),(18917,1,3),(17447,1,4),(16710,1,5),(15012,1,6),(16460,1,7),(16949,1,8),(15911,1,9),(18224,1,10),(17127,1,11),(0x38d8a9,1,12),(8490,2,2),(17334,2,3),(17207,2,4),(16960,2,5),(16757,2,6),(16934,2,7),(17014,2,8),(16931,2,9),(17194,2,10),(17037,2,11),(16976,2,12),(0x4fbe3,2,56),(8325,3,3),(15802,3,4),(18210,3,5),(17781,3,6),(17826,3,7),(17254,3,8),(17467,3,9),(17063,3,10),(17142,3,11),(0x5c8eea,3,12),(0x1e2e82,3,47),(0x2f3a2e,3,52),(0x10dda3,3,53),(53459,3,54),(0x3defb0,3,55),(8999,4,4),(17813,4,5),(17250,4,6),(15757,4,7),(16577,4,8),(17871,4,9),(16117,4,10),(16808,4,11),(17431,4,12),(8151,5,5),(15574,5,6),(16350,5,7),(16868,5,8),(16251,5,9),(17766,5,10),(17091,5,11),(16886,5,12),(8498,6,6),(17613,6,7),(17268,6,8),(16387,6,9),(17440,6,10),(17139,6,11),(0x755fa,6,12),(0x3114b,6,14),(0x1f108,6,29),(0x116618,6,45),(0x105b69,6,52),(0x21e06,6,54),(0x1a1cb9,6,55),(9343,7,7),(17628,7,8),(16555,7,9),(17760,7,10),(17403,7,11),(16830,7,12),(8586,8,8),(16988,8,9),(17257,8,10),(17138,8,11),(17057,8,12),(8304,9,9),(17229,9,10),(17034,9,11),(17538,9,12),(8578,10,10),(17153,10,11),(16533,10,12),(8508,11,11),(16990,11,12),(8801,12,12),(0x10cef0,12,14),(0x80543,12,24),(0x2ee567,12,36),(81955,12,43),(51895,14,14),(0x3ac71,14,36),(0x4ab4f,14,45),(0x50028,17,36),(16185,17,43),(0x1d799,17,55),(0x4c41d,17,56),(0x38b62,17,57),(161,19,43),(0x33c43,19,57),(3109,20,29),(0x364a8,20,36),(1326,20,43),(48805,21,29),(370,21,43),(11604,22,43),(0x331c7,22,53),(3049,22,57),(18419,25,25),(33534,25,45),(73498,29,29),(0x3147e,29,45),(0xa3e64,32,36),(21439,32,51),(36101,32,56),(0x3186e,33,53),(0x7f061,34,57),(0x3167ef,35,36),(51481,35,43),(0x113c59,36,49),(95681,36,52),(0x17eb2e,36,53),(13148,42,53),(5828,42,57),(26533,43,45),(38745,43,52),(67318,43,57),(0x516a9,45,45),(0x339b4,45,53),(0x4ea07,45,57),(0x1a376,49,51),(0x22aa8,49,52),(0x8d968,49,56),(0x538d5,51,52),(0x779a7,53,53),(0x1e76e,54,56),(0x735ea,55,57),(0x860ff,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(48714,![1,-1,-3,-1,0,2,1,-1,1,1,4,-4,-2]),(226,![2,-40,-5,-8,-20,-21,36,35,11,2,-3,5,13]),(249,![38,-34,-6,40,16,-37,-35,-6,0,-30,24,3,2]),(514,![40,-27,-2,-38,40,2,9,-38,-11,22,-32,-9,30])]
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
theorem conclusion : AffineWireTree.Solves t4055 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4055

namespace W113Vega13.C08.N4056
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4056
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4056.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x31b3f0a,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x954f8dd,0x110101020011,[.raw 2 0x35ddff5 21 0x53905370a3528240a23081d020d1e0f0137020304]⟩,⟨2,0x1edb4b0,0x101201010011,[.raw 2 0x377ddf5 8 0x12d020104013102]⟩,⟨2,0x68bcb3e,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x70e8f8c,0x1211010000111,[.raw 2 0x1d77fd5 25 0xf390f3723340f32012b0814081102100a0e1e0c3715013802]⟩,⟨2,0x897eefe,0x100101211000,[.raw 2 0x37ddd7f 19 0x138021937012b012a0a1d14160a150a104b0f]⟩,⟨2,0x1c143da,0x200101111000,[.raw 2 0x3fdd57f 25 0x138020f390f3723340f32012b0814081102100a0e1e0c3715]⟩,⟨2,0x238fbf5,0x110021001011,[.raw 2 0x35fdf75 21 0x133026439019637012a042932240a1d641802930f]⟩,⟨2,0x2020d1a,0x200101111100,[.raw 2 0x3fdd55f 10 0x1380202040134020c04]⟩,⟨2,0x2bad45,0x1001010121100,[.raw 2 0x1f7775f 21 0x137020304053905370a3528240a23081d020d1e0f]⟩,⟨2,0x36ba8bf,0x110101021001,[.raw 2 0x35ddf7d 12 0x1350131012d060137020104]⟩,⟨2,0x33d548e,0x110101000211,[.raw 2 0x35ddff5 8 0x139020137020304]⟩,⟨2,0x783c6b8,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224020306013002]⟩,⟨2,0x26d40f7,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x489477,0x1001010111200,[.raw 2 0x1f7757f 8 0x137020304013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4056.length) := [(0x51d8d,0,0),(0xa3da6,0,1),(0xa3aea,0,2),(0xa3bab,0,3),(0xa3b9c,0,4),(0xa3c2b,0,5),(0xa3d0d,0,6),(0xa3a72,0,7),(0xa3aa4,0,8),(0xa3c07,0,9),(0xa3b76,0,10),(0xa3c3e,0,11),(0xa3c5b,0,12),(0x51a51,1,1),(0xa3b88,1,2),(0xa33db,1,3),(0xa3d94,1,4),(0xa3bf7,1,5),(0xa3f47,1,6),(0xa4074,1,7),(0xa3b38,1,8),(0xa3ee3,1,9),(0xa3a9c,1,10),(0xa3472,1,11),(0xa3b6d,1,12),(0x51e7f,2,2),(0xa3efb,2,3),(0xa3b32,2,4),(0xa3bc8,2,5),(0xa37d3,2,6),(0xa3c06,2,7),(0xa3c7c,2,8),(0xa38fe,2,9),(0xa3c62,2,10),(0xa3c52,2,11),(0x79814c1b,2,12),(0x51e8f,3,3),(0xa3b49,3,4),(0xa3ad5,3,5),(0xa3b80,3,6),(0xa409b,3,7),(0xa3da3,3,8),(0xa37dd,3,9),(0xa3e29,3,10),(0xa36f5,3,11),(0x300dd8b6,3,12),(0x10bf6bba,3,35),(0x2a019aec,3,47),(0x972604ec,3,52),(0xff4b5b75,3,55),(0x51d8d,4,4),(0xa3afb,4,5),(0xa3c6b,4,6),(0xa3850,4,7),(0xa3d43,4,8),(0xa3c24,4,9),(0xa3d84,4,10),(0xa3d12,4,11),(0xa38e3,4,12),(0x51d24,5,5),(0xa41bc,5,6),(0xa37e9,5,7),(0xa3dec,5,8),(0xa38fe,5,9),(0xa40a0,5,10),(0xa3c7c,5,11),(0xa39ce,5,12),(0x5186b,6,6),(0xa3f61,6,7),(0xa34b0,6,8),(0xa3fd7,6,9),(0xa330d,6,10),(0xa3ab5,6,11),(0x7a64a963,6,12),(0x207fdd9c,6,29),(0x3be5aa3,6,47),(0x7733244f,6,52),(0x1ff58288,6,57),(0x51b24,7,7),(0xa3ec2,7,8),(0xa3945,7,9),(0xa3f98,7,10),(0xa43a4,7,11),(0xa3beb,7,12),(0x51ca5,8,8),(0xa3be1,8,9),(0xa375c,8,10),(0xa3a6e,8,11),(0xa3d0f,8,12),(0x51f5b,9,9),(0xa3ba4,9,10),(0xa3e94,9,11),(0xa39f7,9,12),(0x51b22,10,10),(0xa3810,10,11),(0xa3efc,10,12),(0x51a6a,11,11),(0xa3d3e,11,12),(0x51e1b,12,12),(0x21785ed7,12,26),(0x7f9201ff,12,36),(0x579bf2f,12,43),(0x16447d2c,12,50),(0x6edc2306,12,51),(0x6adaacc,12,54),(0x361b9c29,12,55),(0x1c3cf0,13,57),(0x343b2b,17,43),(0xc9c1e8b,17,56),(0xe82e115,18,53),(0xa3739c,20,43),(0x280539e,20,57),(0x1271b7e4,22,53),(0x4350b,24,43),(0x1329a984,24,56),(0x8f0b11f,25,35),(0xe028f06,25,45),(0x62c33b,25,57),(0x4e7d2d9,29,45),(0x4800287,29,53),(0x4331b1ab,32,36),(0x954288c,32,51),(0x16b69204,32,56),(0x146a9f1b,33,56),(0x88c6a1c1,35,36),(0x148489a2,35,51),(0x43d1f207,36,49),(0x147001e8,36,51),(0x113080ed,36,52),(0x361e6d9f,36,53),(0x8949cde,36,57),(0x5841b,43,43),(0x19720fe,43,44),(0x261d916,43,46),(0x99826f,43,47),(0x13b0730,43,52),(0x8cda23,43,53),(0x215c7d3,43,55),(0x219d7bb2,45,53),(0x2281ebf2,45,55),(0x9eb270,45,56),(0x19f9790,47,47),(0x1172516,49,53),(0x15ce6f77,51,52),(0x38ec7052,51,53),(0x1696916e,51,55),(0x23676798,51,57),(0x1d3f1c34,52,53),(0x1b6f6cc9,53,56),(0x311fcb2c,53,57),(0x2676185b,55,57),(0x5a1440c,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x94f983,![1,-1,-3,0,-1,2,1,-1,1,2,4,-4,-1]),(0x31d86,![8,25,-6,22,-3,16,-40,-33,-3,24,-11,13,-1]),(0x6625c,![8,26,-32,-27,-3,8,40,1,-29,32,-23,8,37]),(0xf6bb9,![6,-27,0,-11,11,25,-40,39,-21,13,-30,-40,11]),(0x37f79,![3,-37,26,-11,-5,-22,9,29,-13,-40,-13,37,28]),(0x1160e5,![0,4,1,-40,-4,10,26,-7,4,-12,14,-4,-10]),(0x87b96,![12,-3,-5,13,-23,2,-35,4,14,-40,37,5,-30]),(0x4f3f92a,![1,-1,-1,0,0,-4,1,-2,4,2,2,1,1]),(0x2485f,![9,-40,11,-27,-3,-13,37,1,26,2,29,-26,-19]),(0x4dd53,![19,-1,-4,11,8,39,-26,-25,-8,-13,20,-40,-13]),(0x1f1fe,![4,16,-11,-24,20,-2,2,-24,-1,40,-15,-3,-18]),(0x653b361,![1,-3,0,0,3,0,-1,0,-1,0,-2,-1,4])]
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
theorem conclusion : AffineWireTree.Solves t4056 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4056

namespace W113Vega13.C08.N4061
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4061
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4061.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xd33df2b,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩,⟨2,0x56e95ba,0x110101020011,[.raw 2 0x35ddff5 10 0x12e0224040137020204]⟩,⟨2,0x136c457,0x110201010011,[.raw 2 0x35fddf5 10 0x12e0224040135020304]⟩,⟨2,0x3b85475,0x1001010121000,[.raw 2 0x1f7777f 25 0x137020f35012b142408210a20061d021902100a0e28012815]⟩,⟨2,0xd85c50,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013902]⟩,⟨2,0xb081939,0x2100101111000,[.raw 2 0x37dd57f 6 0x12f02013902]⟩,⟨2,0x78c233,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xa34ff27,0x1001020111000,[.raw 2 0x1f7f57f 27 0x137020b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩,⟨2,0x3a344b0,0x112001010011,[.raw 2 0x35fddf5 8 0x12e020135020304]⟩,⟨2,0x57f214c,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x3f6f088,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x61aee9,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4061.length) := [(0x260fa,0,0),(0x4bfca,0,1),(0x4c0fa,0,2),(0x4be5f,0,3),(0x4bf40,0,4),(0x4c01a,0,5),(0x4c110,0,6),(0x4bc89,0,7),(0x4c029,0,8),(0x4c041,0,9),(0x4c4ac,0,10),(0x4c095,0,11),(0x4c3d1,0,12),(0x261dc,1,1),(0x4c14a,1,2),(0x4bd83,1,3),(0x4be96,1,4),(0x4c0bc,1,5),(0x4c396,1,6),(0x4c0d1,1,7),(0x4c0ad,1,8),(0x4c319,1,9),(0x4bef0,1,10),(0x4c155,1,11),(0x4bf95,1,12),(0x214dd768,1,35),(0x8ddda15b,1,47),(0x3abdc8f8,1,49),(0x23eb137d,1,52),(0x2cc5967a,1,55),(0x2d254390,1,56),(0x260ae,2,2),(0x4beef,2,3),(0x4beb3,2,4),(0x4c13f,2,5),(0x4c0f8,2,6),(0x4c0f5,2,7),(0x4c130,2,8),(0x4bed7,2,9),(0x4c1c0,2,10),(0x4bf51,2,11),(0x4c0fb,2,12),(0x2636a,3,3),(0x4c305,3,4),(0x4c09b,3,5),(0x4bc30,3,6),(0x4c3cc,3,7),(0x4c096,3,8),(0x4be2f,3,9),(0x4beb1,3,10),(0x4bfc8,3,11),(0x4be84,3,12),(0x2cc87e58,3,14),(0xb4b9c63,3,25),(0x236b6ede,3,35),(0x262544525,3,36),(0x3d3bc7e,3,43),(0x33857b55,3,47),(0xad45a14,3,51),(0xa611a7f8,3,52),(0x202034c4,3,54),(0xe213621a,3,55),(0x26171,4,4),(0x4bf32,4,5),(0x4bf87,4,6),(0x4be55,4,7),(0x4bf75,4,8),(0x4c365,4,9),(0x4bfa5,4,10),(0x4c29e,4,11),(0x4c067,4,12),(0x26085,5,5),(0x4c04b,5,6),(0x4c1d1,5,7),(0x4c106,5,8),(0x4befc,5,9),(0x4c0b9,5,10),(0x4bfb0,5,11),(0x4c091,5,12),(0x26210,6,6),(0x4bfa7,6,7),(0x4c04e,6,8),(0x4c3f7,6,9),(0x4be8e,6,10),(0x4c19f,6,11),(0x4bf93,6,12),(0x6bd2c8d0,6,55),(0x2627d,7,7),(0x4c1b6,7,8),(0x4bf74,7,9),(0x4bf15,7,10),(0x4c038,7,11),(0x4bf06,7,12),(0x26081,8,8),(0x4bef5,8,9),(0x4c0bc,8,10),(0x4bfb5,8,11),(0x4c08e,8,12),(0x263ef,9,9),(0x4b9f7,9,10),(0x4c392,9,11),(0x4bcd0,9,12),(0x26308,10,10),(0x4bd21,10,11),(0x4c38b,10,12),(0x260f4,11,11),(0x4be42,11,12),(0x260ff,12,12),(0x109509ba,12,35),(0x7e056da,12,43),(0x1331db7,14,32),(0x59e3116,14,56),(0x8c13f0a,16,47),(0x1b20bc56,17,47),(0x53e16cf,17,55),(0xea7dd46,20,36),(0x3ff25c5,20,51),(0x19547dd,22,43),(0x556c578,25,44),(0x14b31de8,25,45),(0x2279397,25,52),(0x20a0529,29,45),(0x17a097c,29,51),(0x9373e7e,31,47),(0xa62cd10,31,56),(0x135ad46,32,43),(0x14cbbdd7,32,51),(0x4818e6d,32,53),(0x819e3949,35,36),(0xe80e76,35,43),(0x56891f00,35,45),(0x34c90877,35,50),(0x91140fc,35,53),(0x7b5af009,35,54),(0x45c9f630,35,56),(0x276a4535,35,57),(0x28e28174,36,44),(0x5d5c0b7,36,52),(0x9c96af3,36,53),(0xe2be0cd,36,56),(0x1db238db,39,53),(0xafa18e,42,56),(0x21f5d,43,43),(0x56899d,43,46),(0x45fdbae,43,47),(0x2531b91,43,52),(0x3cb8bca,43,55),(0x16ab345,43,56),(0x290e37d3,44,47),(0xfa9c64f,44,51),(0x51708f5,44,55),(0x3f0ecd1a,45,45),(0x6ffe0163,45,47),(0x105a7a4f,45,52),(0x218c0e53,47,47),(0x74ede906,47,51),(0x4ac9bd12,47,53),(0x371233a2,51,52),(0x69e8486,51,56),(0x146b6c0,52,56),(0x7702cae1,53,55),(0xc1fc8ed,53,56),(0xb953c5f,54,55),(0x194f220f,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1142db,![2,-2,40,11,6,-23,9,8,-23,-7,-16,14,31]),(0x43fd7,![32,-23,0,-1,12,-3,-23,-17,-3,-40,34,-20,19]),(0x2da27a2,![1,-4,0,-2,-2,0,1,2,0,0,-1,1,-1]),(0x68f4e,![12,-40,-4,-17,-17,0,7,18,0,-1,-12,8,-6]),(0x5b01e,![29,-5,-16,-17,40,-17,4,-31,-17,26,-18,10,-9]),(0x86cb1,![13,20,13,-40,-23,3,25,-14,3,4,15,-2,13])]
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
theorem conclusion : AffineWireTree.Solves t4061 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4061

namespace W113Vega13.C08.N4062
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4062
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4062.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x77bffdf7a46631350b452,0x1011012000011,[.raw 2 0x1d77ff5 8 0x138020139020204]⟩,⟨2,0xc554d4641158fa16189de,0x1011010200111,[.raw 2 0x1d77fd5 27 0x192e0c2b022a04a6220a1a0a16781578140a0f6e0e04f115013902]⟩,⟨2,0x3742fc2b13fb05666bea6,0x1211010000111,[.raw 2 0x1d77fd5 10 0x1350132012e06013902]⟩,⟨2,0x67b60b0fd8f6819b1ae80,0x1011021000011,[.raw 2 0x1d7dff5 14 0x13802013901370134022404020a]⟩,⟨2,0x2a9a085c0ec60358c829a,0x211010000111,[.raw 2 0x3d77fd5 8 0x134020204012f02]⟩,⟨2,0x1e4277267528a63b2a35a,0x100102111100,[.raw 2 0x37df55f 8 0x139020204013802]⟩,⟨2,0x4a338e685426fae06f264,0x100102111000,[.raw 2 0x37df57f 8 0x139020138020204]⟩,⟨2,0xf786cf249dd4207730b3e,0x100101211000,[.raw 2 0x37ddd7f 27 0x13902192e0c2b022a04a6220a1a0a16781578140a0f6e0e04f115]⟩,⟨2,0xc74e0cd603a7631bd8dc0,0x200101111000,[.raw 2 0x3fdd57f 10 0x1390201350132012e06]⟩,⟨2,0x2aea9296896264056983c,0x1200101111000,[.raw 2 0x1fdd57f 8 0x12f020134020204]⟩,⟨2,0x188dd4f564a176b21278f8,0x1001020111000,[.raw 2 0x1f7f57f 27 0x137020b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩,⟨2,0xe230372ef00ce8665a626,0x110101020011,[.raw 2 0x35ddff5 10 0x12e0224040137020204]⟩,⟨2,0xb50f4c9af6ee945267d5e,0x1001120110100,[.raw 2 0x1f5f5df 25 0x2d35012b0a20021d02190c180210020e080d28013215013302]⟩,⟨2,0xc3b02510f0604838e810e,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x3e75500ed0fd7d969269a,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x63e9fca7dff609983491c,0x110121000111,[.raw 2 0x35ddfd5 27 0xb2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815013702]⟩,⟨2,0x23148b5a7291085a60dbe,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x268067397e9717f11e882,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x4dbf54f4a9a5d5dde59da,0x110201010011,[.raw 2 0x35fddf5 10 0x12e0224040135020304]⟩,⟨2,0x38d828b339b496e4c4a76,0x100120111100,[.raw 2 0x37df55f 14 0x13901370134022404020a013802]⟩,⟨2,0x5c935d675bae6d6a3ecc4,0x100201111000,[.raw 2 0x37fd57f 27 0x13902019638029335019632062b012a3c213c1d0a183c1402ac13]⟩,⟨2,0x12f23141891fa9768ea6b2,0x112001010011,[.raw 2 0x35fddf5 8 0x12e020135020304]⟩,⟨2,0xddb188faa0552cc7fd578,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4062.length) := [(0x1192dc5d6d3bb28aa9718,1,40),(0x7c36826d04c8d1965cfe4,1,42),(0x1a7cbe902d860222b929c8,3,13),(0xd496b972bbd8306a88e3e,13,50),(0x19783dfa81bd44ec3a108,14,17),(0x13c2121391ab1aa9e4ab3c,14,33),(0x42745676ee3cb6b54d1898,14,45),(0x24bbc9da0230f9502c715c,14,56),(0x7837ca22afea30ea5cec,15,43),(0xe158b1f48cd0f9c060d26,15,57),(0x2aa8cc41b11c8b1b212b4,16,16),(0xdc77c34eb773914b8ad90,16,33),(0x55d63bcccc766dc79130a,16,47),(0x5d0f7115249e01ead3fd0,16,50),(0x32956435782313fd55b14,17,17),(0x9a95b8cb8426eff79bc2,17,43),(0x3d421689ad7ea495822f5a,17,45),(0x3e895442b02453cbd29aae,17,47),(0x1783fe13ef18d9694d3c4c,17,54),(0x539e2470707e4adba1bb2,18,43),(0x3c4a1a1363f276526f4b4,20,56),(0x99db048580a46905ffa68,21,52),(0xa07d7d5a65e8f838a9bc6,21,53),(0x878885f363b7155b29a80,22,25),(0x33e865a5dcceef61b8da5c,22,36),(0x33ec17f05d9ab5b8399f2,22,43),(0xa345007ed0e20dd81b6ba,23,52),(0x12c68fdd0d56dd69bf95c8,23,53),(0x18ded1d1d0deca9afaa0a,24,47),(0x3cc9a5411d05d92b4bffa0,24,53),(0x4f2e92ded6477dae0fb0c,25,53),(0x4171df5b06604d9a9c7a2,25,55),(0x57de4dd3222a7cb54f378,26,54),(0x32695add368ab0303cd69a,26,55),(0xe9749f7cad069387312ba,27,57),(0x1005ef814a7642913b671a,28,52),(0x2c817f9f3b92f8903a93b8,28,57),(0x35905ff8946120b3d356c,29,29),(0x3296985a57f4382f9e90c,29,43),(0xc89fc8b509e9f8f845882,29,46),(0xe7caa45677b71038756be,29,56),(0xb7cff5d28afc8950b9030,31,32),(0x2e216446bdcb2659cd174,31,35),(0x7c8ffd2460fa4a71485ea,31,52),(0x6f9b2a3a7532e8653fcf7c,32,36),(0x22e997c6a1bf542fa8ee,32,43),(0x690ad80acd85b72642126,32,52),(0x1d7ad99127961831896d54,33,35),(0x19dd5b6d54e02e504964c,33,42),(0xefed35912c011a21028c,33,43),(0x475fcbb7b7782e6fdf47,38,43),(0x2c64ce5ea24c539b3a6e2,38,57),(0x2abea3e84f447cbd70fc90,39,39),(0x775ff8320fc47bfe0cd5,40,51),(0x178ca608b38166f92533b,40,56),(0x1255e1f27f3e53bf8a63,42,51),(0x58886e374d5427a30e9c8,42,56),(0x316099645054dc967d26,42,57),(0x1698fe66ebf3ab9911b1,43,43),(0x5a088b57239b3992ec20,43,46),(0xb66a7fe60b97f7657ecc,43,47),(0x1020b2ef7ca5d5b18a648,43,54),(0x54ca376aa4e185b3b9912,43,55),(0x6ff26c8502ba0179f3b66,47,50),(0x69d45975c8e0b5e8360aa6,50,50),(0x13acc51751ca5a23c4b3dd,50,54),(0x327f215b4db4082fced70b,51,52),(0x25f3664e538a212b1ac3c5,56,56)]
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
theorem conclusion : AffineWireTree.Solves t4062 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4062

namespace W113Vega13.C08.N4063
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4063
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4063.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x43148f2,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1177d6,0x1211011000011,[.raw 2 0x1d75ff5 23 0x537053505340a33052f041d0215040e140c1413013802]⟩,⟨2,0x7a8cba4,0x1001010121100,[.raw 2 0x1f7775f 10 0x137020204012e022404]⟩,⟨2,0xeede4c9,0x200100111100,[.raw 2 0x3fdf55f 23 0x138020537053505340a33052f041d0215040e140c1413]⟩,⟨2,0x8613668,0x211010000111,[.raw 2 0x3d77fd5 8 0x134020204012f02]⟩,⟨2,0x3fb1930,0x1200101111000,[.raw 2 0x1fdd57f 8 0x12f020134020204]⟩,⟨2,0x564c7c5,0x110101020011,[.raw 2 0x35ddff5 10 0x12e0224040137020204]⟩,⟨2,73696,0x1010210101100,[.raw 2 0x1df775f 8 0x13102012d020104]⟩,⟨2,0x2d2a38f,0x1010210101110,[.raw 2 0x1df7757 8 0x131020104012d02]⟩,⟨2,0x32acf33,0x110201010011,[.raw 2 0x35fddf5 10 0x12e0224040135020304]⟩,⟨2,0x4841f13,0x112001010011,[.raw 2 0x35fddf5 8 0x12e020135020304]⟩,⟨2,0x47d8fba,0x110101020111,[.raw 2 0x35ddfd5 25 0xf35012b142408210a20061d021902100a0e28012815013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4063.length) := [(0x1884c,0,0),(0x30fb4,0,1),(0x30e9f,0,2),(0x3108e,0,3),(0x311af,0,4),(0x310de,0,5),(0x3127f,0,6),(0x31071,0,7),(0x30dce,0,8),(0x312f3,0,9),(0x30df1,0,10),(0x3100f,0,11),(0x31414,0,12),(0x18924,1,1),(0x312b5,1,2),(0x30f74,1,3),(0x30e11,1,4),(0x30e88,1,5),(0x30d3f,1,6),(0x31089,1,7),(0x31332,1,8),(0x30fd5,1,9),(0x312b1,1,10),(0x31147,1,11),(0x30ffa,1,12),(0x1e27234b,1,49),(0x5a8ae3,1,55),(0x18a44,2,2),(0x30bb5,2,3),(0x30b0a,2,4),(0x310b7,2,5),(0x30d9a,2,6),(0x310f8,2,7),(0x317b9,2,8),(0x311ae,2,9),(0x31502,2,10),(0x30f54,2,11),(0x30589,2,12),(0x4b5e7286,2,53),(0x187c6,3,3),(0x31190,3,4),(0x3103e,3,5),(0x30fcc,3,6),(0x311f3,3,7),(0x310c4,3,8),(0x312ab,3,9),(0x31198,3,10),(0x30e3c,3,11),(0x30d88,3,12),(0xa84b46f,3,13),(0xc8ba89e,3,14),(0x34cd102e,3,25),(0x4e372aef,3,32),(0x50887aa,3,36),(0xa6f326,3,43),(0xa199aa5d,3,47),(0x36d154b6,3,55),(0x3de66ba,3,56),(0x18a37,4,4),(0x310eb,4,5),(0x310f2,4,6),(0x310dc,4,7),(0x30b75,4,8),(0x31376,4,9),(0x30df4,4,10),(0x30f36,4,11),(0x311f7,4,12),(0x8daf17b,4,51),(0x18a78,5,5),(0x30f89,5,6),(0x311aa,5,7),(0x30d7b,5,8),(0x31188,5,9),(0x30f65,5,10),(0x30ea3,5,11),(0x3052b,5,12),(0x1881f,6,6),(0x3139c,6,7),(0x30c19,6,8),(0x31646,6,9),(0x30de4,6,10),(0x30f7e,6,11),(0x30dd5,6,12),(0x3bae9aa2,6,35),(0x48d4e247,6,52),(0xb7456df0,6,53),(0x187e2,7,7),(0x3105c,7,8),(0x30c92,7,9),(0x30f82,7,10),(0x310c2,7,11),(0x31311,7,12),(0x18a8d,8,8),(0x30d1a,8,9),(0x3133d,8,10),(0x3129f,8,11),(0x31419,8,12),(99735,9,9),(0x30d28,9,10),(0x312ea,9,11),(0x315ff,9,12),(0x188d9,10,10),(0x3126e,10,11),(0x31489,10,12),(0x11e92397,10,45),(0x187e2,11,11),(0x30fbd,11,12),(0x18b61,12,12),(0xfee869e,12,45),(0x6171f90,13,51),(0x1eab5f9b,14,51),(0x993eb8,18,43),(0x267cf13b,20,51),(0x1872f640,22,36),(0xb9cef7,22,43),(0xd7d9718,22,55),(0x3deecce,22,56),(0x339276f,27,51),(0x895fd,28,43),(0x1a32d5f,29,29),(0x8c9175,29,43),(0x18950e98,29,45),(0x4026f21,29,51),(0x5190e1d6,32,36),(0x59c0a7e,32,47),(0x1935a2a9,33,35),(0x3b2adf38,33,51),(0x5c43371,33,52),(0x23b2da60,33,53),(0x889e463a,35,36),(0x1de68fe,35,43),(0x3cbee78,35,45),(0xf23bb2c,35,55),(0x3468bb68,35,56),(0xe32bb4a,36,49),(0xb0b54e,36,52),(0xd6c849c,39,51),(0x16a7e770,39,53),(0xaacb2b,43,46),(0x42b1ff5,43,47),(0x28abb3f,43,51),(0x812f95,43,52),(0x4181c39,43,55),(0xdb01444,45,49),(0x2a9b87b,45,52),(0x3773c6ec,45,55),(0x2bebab55,46,51),(0xcd6e37d,47,47),(0x73703a4,49,56),(0x158fa30,51,52),(0x22aae94,51,54),(0x8c5dbfe3,51,55),(0xec9e200,53,54),(0xd080ba8e,53,55),(0xfed10a4,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(4660,![2,1,-24,3,9,-31,-13,2,12,1,11,2,40]),(0x148c2d,![6,10,8,7,4,-17,-3,-4,-11,-3,-3,6,40]),(0x1990f5,![5,-15,20,3,-23,-13,-25,40,-15,13,-16,-2,-6]),(0x29f9b,![20,8,-11,-40,-10,-25,29,14,15,21,6,-20,7]),(0x1648148,![1,-2,-3,1,3,1,2,1,-4,2,-3,-1,0]),(0x331af,![13,-18,-29,7,25,15,21,8,-40,15,-30,-8,2]),(0x3b1ef,![3,-8,40,5,-6,10,15,-3,-15,-19,-10,5,4]),(0x232bcf,![0,3,0,1,1,-1,0,-3,1,-1,0,2,4]),(0x4e680,![23,8,24,-35,-26,-40,5,13,13,20,4,0,13]),(0x44b58,![6,-6,-17,-22,-8,-25,-18,16,12,40,22,-11,-36]),(0xd2247,![18,-5,-31,-5,16,-26,19,-5,-8,17,-1,1,40]),(0xc5e61,![1,3,-7,-9,28,16,9,-40,-4,8,5,5,-21]),(0x4dc25,![27,2,0,1,1,-29,0,-9,18,-40,20,14,-11]),(0x7fbe2,![1,36,-32,3,18,-11,-11,-27,10,-11,14,10,40]),(0xd7b21,![29,2,6,-33,-16,-40,-11,16,10,17,13,-14,11])]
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
theorem conclusion : AffineWireTree.Solves t4063 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4063

namespace W113Vega13.C08.N4068
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4068
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4068.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2eb6195cc005560954,0x2101001010011,[.raw 2 0x377ddf5 6 0x13a02013102]⟩,⟨2,0xbbc352724726718ca4,0x1101001010021,[.raw 2 0x177ddfd 6 0x13a02012702]⟩,⟨2,0x156be07a150c7f678d4,0x1201001010011,[.raw 2 0x1f7ddf5 27 0x13a02643537343733022b2c20021f041802160212161050036e17]⟩,⟨2,0x5c96a193dd26162e10,0x110201010011,[.raw 2 0x35fddf5 12 0x138012e0127060135020304]⟩,⟨2,0x156157c425eceed7a40,0x112001010011,[.raw 2 0x35fddf5 8 0x12e020135020304]⟩,⟨2,0x16250804413fbc5dda0,0x110101021100,[.raw 2 0x35ddf5f 11 0x13b021936012b012a1907]⟩,⟨2,0x3ff7178753165120cc,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xece9ebf4525a4902d4,0x1100201010001,[.raw 2 0x17fddfd 8 0x138020127020904]⟩,⟨2,0x10e171a719a0a472f0c,0x211010000111,[.raw 2 0x3d77fd5 8 0x134020204012f02]⟩,⟨2,0x1d8bd07cd7a61b3f170,0x1001010120011,[.raw 2 0x1f777f5 11 0x1936012b012a1907013b02]⟩,⟨2,0xc99911e26cfd09c88,0x1001120110100,[.raw 2 0x1f5f5df 25 0xa390a362335012b0a20061d021908180610060e2815013302]⟩,⟨2,0x95d0cd56a8244fb614,0x110021001011,[.raw 2 0x35fdf75 25 0x133020a390a362335012b0a20061d021908180610060e2815]⟩,⟨2,0x5ef307742c73ff33b0,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x7c8bd06b2fa986ef0,0x210011001011,[.raw 2 0x3df5f75 12 0x13302013b013a0135022208]⟩,⟨2,0x7c436108fe672e7e64,0x110201000111,[.raw 2 0x35fdfd5 10 0x1370201360131012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4068.length) := [(0xb77d4486ef08227d2e8,3,54),(0x27041be5a7a9003c938,6,29),(0xf3842d86772cd8750c8,12,56),(0x14d4f4379d3376868ec,13,51),(0xf63af5712d943b1258,15,35),(0x2146359c6b6e64e2dfc,16,51),(0x274038c2c65d2a8635c,16,55),(0x1567e34846a0854fd70,16,56),(0x588be4e46528dc68bec,16,58),(0x254ae09e7f172a49ec,17,43),(0x72b62efe00ad4721ac,17,52),(0x344f08eb12d99505d4,17,59),(0x86340b68735823a020,20,22),(0x3d9d0a28d19b7f71ee0,20,56),(0xc129eeedd5dbf44090,21,29),(0x111d8d3a322690cd1d4,21,46),(0x22bd4586c75981a5e30,21,52),(0x2846821ae218ec646c0,21,56),(0x7e5d07a99662e5da78,21,57),(0x4afe716756434e56f4,22,52),(0x670a6751f0eabbc1d4c,22,57),(0x7b607a556065735064c,22,59),(0x44d094a794d9a07a5a,24,43),(0x42cbcc29664b873428c,24,53),(0xabc9538126154834b0,25,25),(0x3c73d1164f29d358af0,25,45),(0x9e0c571ee7ba560ec4,25,53),(0x1ea9f7f9ed21e2425a8,25,58),(0x2ff19b7b3029e561ae0,26,51),(0x1b1e739a37019da34f4,26,52),(0xc97cc65cd4168fe130,26,58),(0x1ca36deada344967c30,29,45),(0x30302d7c6a559124f58,29,51),(0x1930bf34b0d872ae20c,29,53),(0x5d4bebd2a3a57c25da0,30,35),(0x8b6abda66ce39b19550,30,51),(0x9f5ae9c57e32db9dea0,30,53),(0x2fa5c0f218848446ed4,31,52),(0x25f2b87c2fdfe7230c8,32,32),(0x1afeeacdf7f3871bec,32,43),(0x2dec8628fb8f9f760cc,32,51),(0x176ba5f1b9bbc2db950,32,52),(0x23a215728a9597f0410,32,53),(0x30759accbc36baddc38,32,56),(0x2d57d6ba1ecb67a2154,32,59),(0x55fffcc6113398745c,35,38),(0x2271605304fdbf9c84,35,41),(0xb37f36751b4cacd6ae,35,43),(0x2daa9199723cadfb4,38,43),(0xa5cf72e678f12c852a4,39,53),(0x74c2377fa69c4d6e52,41,51),(0x3d5434e809c4cf6fa8,43,47),(0x628b2f7c00bb21241f,43,50),(0xe7b3af6858054c9d21,43,51),(0x77f5622d084ce25689,43,52),(0xaa5dbcd1e001aae493,43,53),(0x1097073551dbf15e666,43,56),(0x1d6a611cbd15af1a824,44,45),(0x4f01da1b51bd509d9b8,45,45),(0x6e01545066b58b61e98,45,46),(0x8f1acbd1d386f35e7c8,45,57),(0xb303d7c5cd605e5e020,45,59),(0xdd57ac3bf4f04b8ff4,46,51),(0x1feb5812d0c6e26e614,49,49),(0x1303f451ab353a0edb8,50,55),(0x2a0d17d05f2b281c490,51,54),(0x16a7f55e4fc2d40c758,52,55),(0xa74713a7cbcf014425a,53,54),(0x7d10f8db6567b8001b2,53,57),(0x18b53f98580d231243e,54,58),(0x217b5993f51fc7e9456,55,55),(0x233adeca5795170a2c,55,56),(0x42920d34ef289512f2a,55,59),(0x17086bd5c858c0db082,56,56),(0x4b6acee4424627e3170,56,58),(0x31faa813fcbab76c456,56,59),(0x3fba513b51588da335a,59,59)]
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
theorem conclusion : AffineWireTree.Solves t4068 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4068

namespace W113Vega13.C08.N4069
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4069
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4069.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xed6d37658be7f41fc56,0x1101001010021,[.raw 2 0x177ddfd 6 0x13a02012702]⟩,⟨2,0x16957340fcd3fb6efac4,0x2101001010011,[.raw 2 0x377ddf5 6 0x13a02013102]⟩,⟨2,0x14df33657097ff330bf0,0x112001010011,[.raw 2 0x35fddf5 8 0x12e020135020304]⟩,⟨2,0xd12cb95e432e379a268,0x1201001010011,[.raw 2 0x1f7ddf5 27 0x13a02643537343733022b2c20021f041802160212161050036e17]⟩,⟨2,0x1170d4b8d408b5ada51a,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x119164f0cbc0173be3ae,0x110201010011,[.raw 2 0x35fddf5 12 0x138012e0127060135020304]⟩,⟨2,0xb8f16e5f3faaa0e0526,0x211010000111,[.raw 2 0x3d77fd5 8 0x134020204012f02]⟩,⟨2,0x1fc9189af25dd9d0bf5e,0x211010000011,[.raw 2 0x3d77ff5 8 0x13402012f020204]⟩,⟨2,0x128369de3edaae3c9678,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x118c39ebe61c546a3bb8,0x110101011102,[.raw 2 0x35ddd5f 31 0x193801963101af2d072b0226502146200a1f14163c0e02ac0302f717013b02]⟩,⟨2,0xfc6620d1494643be316,0x1001010100012,[.raw 2 0x1f777f7 31 0x13b02193801963101af2d072b0226502146200a1f14163c0e02ac0302f717]⟩,⟨2,0x1397e5b2e0d674bcd918,0x1001010101012,[.raw 2 0x1f77777 13 0x13b0203041937012b01261907]⟩,⟨2,0x269c88b6e9f5819e639a,0x1001010200011,[.raw 2 0x1f77ff5 26 0x13b02012a0229012802261e2166200a1e141a0a160a11029815]⟩,⟨2,0x230ea46e0399c725caee,0x1001120110100,[.raw 2 0x1f5f5df 25 0xa390a362335012b0a20061d021908180610060e2815013302]⟩,⟨2,0x41cebdab4fb092251dc,0x110021001011,[.raw 2 0x35fdf75 25 0x133020a390a362335012b0a20061d021908180610060e2815]⟩,⟨2,0x261bd8457ec0a53ed340,0x110101211100,[.raw 2 0x35ddd5f 26 0x12a0229012802261e2166200a1e141a0a160a11029815013b02]⟩,⟨2,0x9f64a7f8e36254e2c68,0x110011001012,[.raw 2 0x35f5f77 27 0x13302053b053a053805370f35012b0420021d0416041404111417]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4069.length) := [(0x2ed063e5c030837e8dfa,3,43),(0xfa5008780c510ddd2f8,6,29),(0x109dc022c448c2178e36,6,38),(0x49cc29dbbb07b9b6eea4,13,51),(0x87a13addc7c08f11d38,13,56),(0x230c4dcf8f18d706a8c6,14,56),(0x5adbf32d2548403f53e,15,51),(0x102e5d2c3dcceb38ac8a,16,55),(0xa1be9879dec4596ff198,16,56),(0x1ce8fd35add301417444,16,58),(0x14b74f6f538cec20b14,17,32),(0x64977de0ce9145ff438,17,54),(0x49e3787e159f811b8dc0,18,54),(0xf2b3f442c268e132d4e,20,49),(0xa27fce70274d08eebdc,21,21),(0x159100780ad403b1b204,21,29),(0x23f2b22c83e6308d49e4,21,46),(0x20e988d68ca7a4dc25e8,21,52),(0x4598be97e1ebba9f4036,21,56),(0x3b56838801024f1e90ca,22,51),(0x501f51e0b692995c7a2,24,43),(0x5a9c26bd08d1a972d1e4,24,53),(0x51d76029245d08a33e0,25,45),(0x63f001797f645d7a11a,25,52),(0x3e5828d1ac6f4889a04a,25,53),(0x10fc50481a85b7785544,25,58),(0x67eca93cc275c1f4c37c,25,59),(0x30e181a3c2efefe01ddc,26,51),(0x3f88e0e9d89a7b2e4e7a,26,52),(0x2220d4868f449a650a52,26,56),(0xbdadb7b20685211db82,26,59),(0x9b803bd40b79173870da,29,45),(0x351f49355686703c8578,29,51),(0x6bc9e733851fee2e6a38,29,53),(0x35c86e33b1c065860818,29,57),(0x3354a9d4fd47f490967a,30,51),(0x503e3d247051f21fb7c0,30,53),(0x5c0209256abb3254e9a,31,39),(0x4191cac055f810fcfcd0,31,52),(0x391ffdbdac79b0aad5d0,32,32),(0x243928729f2b7ccd974c,32,35),(0x22b8a4ece2878ff6e3a,32,38),(0xbc6312b2de76dcb2c0,32,40),(0x2c8720346bad49ea314c,32,45),(0x3ec5846690abd4f2b32c,32,47),(0x67b82cc9639c7da82184,32,51),(0x78a0e182d91474d7ce2e,32,52),(0xf04e534fd22c55b270e2,32,56),(0xe90e47d8c2e8e09e6d4,33,51),(0x391bf1f732f2d76998e,33,53),(0x5318dacd94cd97fed14e,33,56),(0x64e08804258f5434b4,35,40),(0x9e7eb04af5da3e375ba,35,43),(0x77ea67c13a95e28afa,38,43),(0x55d4f44b80c0e7bcd48,38,45),(0x83a736e084cd00d9409c,39,53),(0x381511d2ae1205a83e4,40,46),(0x5fa060379d33cf3f934,40,57),(0xeb3b387aee3df9d3a4,41,58),(0xa5a86c4bf7ab12ea9e6,43,45),(0xa0dcf237a85218fd3bc,43,52),(0x1108118a80e6193fda47,43,53),(0x168f2ffb16d8a740c411,43,56),(0x447ee6cef3a97346f8a,43,58),(0x9a577a44e4a1cc48545,43,59),(0x1b72f09ee20d07ed644e,44,52),(0x13f839dce9bce56e8910d,45,57),(0x883ff31a73957c79f742,49,49),(0x226b69af8c30b3442f66,50,50),(0x3853dfa5f529b183ed34,50,55),(0xb3f4ce7a5f2a1bbf9d57,51,52),(0x25302f5f97c7e8fa5e7,54,56),(0x793ec09766b4ab47a041,55,55),(0x75099a5f3c8a6152d000,56,58),(0x659a64e01f4cc0ff6475,58,58)]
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
theorem conclusion : AffineWireTree.Solves t4069 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4069

namespace W113Vega13.C08.N4070
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4070
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4070.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x256b4f1,0x1101201010011,[.raw 2 0x177ddf5 23 0xf3805360a2d021d021602140211020e1e011413013a02]⟩,⟨2,0x1014db2d,0x110101020001,[.raw 2 0x35ddffd 12 0x13a0138012e060136020204]⟩,⟨2,0x58ecd4,0x110201010001,[.raw 2 0x35fddfd 14 0x13a0138012e0601350203020106]⟩,⟨2,0xc410f0,0x110201010011,[.raw 2 0x35fddf5 12 0x138012e0127060135020304]⟩,⟨2,0xb00af41,0x211010000111,[.raw 2 0x3d77fd5 8 0x134020204012f02]⟩,⟨2,0x366a08e,0x1001010121110,[.raw 2 0x1f77757 12 0x136020204013a0138012e06]⟩,⟨2,0xb6e3324,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013a02]⟩,⟨2,0x3800a01,0x1200101111000,[.raw 2 0x1fdd57f 8 0x12f020134020204]⟩,⟨2,0x4d0c974,0x1200101111100,[.raw 2 0x1fdd55f 8 0x12f020204013402]⟩,⟨2,0x3b10b8,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13a01380136020208013002]⟩,⟨2,0xf89f78,0x1010210101100,[.raw 2 0x1df775f 8 0x13102012d020104]⟩,⟨2,0x4b83585,0x1001210111000,[.raw 2 0x1f7757f 10 0x1360131012d06013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4070.length) := [(0x914d4,0,0),(0x1228a5,0,1),(0x121ff6,0,2),(0x121efd,0,3),(0x1227f4,0,4),(0x12202c,0,5),(0x122887,0,6),(0x1228cf,0,7),(0x12203f,0,8),(0x122ec8,0,9),(0x1224d3,0,10),(0x1220e3,0,11),(0x12268f,0,12),(0x91204,1,1),(0x12219d,1,2),(0x122936,1,3),(0x122745,1,4),(0x122126,1,5),(0x1221bc,1,6),(0x122a80,1,7),(0x122131,1,8),(0x122873,1,9),(0x122542,1,10),(0x122324,1,11),(0x1220de,1,12),(0x917f6,2,2),(0x122b6f,2,3),(0x1220be,2,4),(0x122988,2,5),(0x1224b5,2,6),(0x122741,2,7),(0x122979,2,8),(0x121eec,2,9),(0x121ff5,2,10),(0x1226e5,2,11),(0x12243b,2,12),(0x57ab8a5f,2,51),(0x912f9,3,3),(0x121bd1,3,4),(0x122800,3,5),(0x122788,3,6),(0x1227ca,3,7),(0x122807,3,8),(0x12269f,3,9),(0x1227be,3,10),(0x122830,3,11),(0x121f2a,3,12),(0x1c231f6,3,43),(0x5bd90774,3,52),(0x1ab49ff16,3,54),(0xdddf373e,3,56),(0xccfb26fb,3,57),(0x9131c,4,4),(0x12219e,4,5),(0x122b1d,4,6),(0x1226b1,4,7),(0x12219f,4,8),(0x1230e2,4,9),(0x12288b,4,10),(0x12208f,4,11),(0x122335,4,12),(0x915ae,5,5),(0x122407,5,6),(0x12214e,5,7),(0x122b61,5,8),(0x121c91,5,9),(0x1226d7,5,10),(0x122831,5,11),(0x1224c2,5,12),(0x90fcb,6,6),(0x12221a,6,7),(0x12240e,6,8),(0x122305,6,9),(0x12245c,6,10),(0x122632,6,11),(0x122392,6,12),(0x1bfc42d,6,43),(0x91192,7,7),(0x122173,7,8),(0x12255d,7,9),(0x1222a4,7,10),(0x122aaa,7,11),(0x1228aa,7,12),(0x915ab,8,8),(0x121ca2,8,9),(0x1226b4,8,10),(0x122838,8,11),(0x122501,8,12),(0x91543,9,9),(0x12207b,9,10),(0x1222a1,9,11),(0x1229db,9,12),(0x91329,10,10),(0x122508,10,11),(0x12274e,10,12),(0x9119c,11,11),(0x12225c,11,12),(0x91035,12,12),(0x1c076d6,12,43),(0x5245cb68,12,56),(0x138fda3,14,43),(0xb1061c,14,51),(0x9c78d39,14,54),(0xd2ff85,14,55),(0x415de32,15,35),(0x5de8a1,17,43),(0x19f2a577,17,54),(0x18ede4d9,17,55),(0xe36969,20,51),(0x1d9ec0e,21,56),(0x10949022,22,46),(0x82b0afc,22,51),(0x97e8209,22,56),(0x17671425,23,35),(0x9782283,24,35),(0x19836c2,25,32),(0x79fb197,25,35),(0x1264b925,25,46),(0x19a4ead9,26,35),(0x4678a99,26,54),(0xaf7c17,29,46),(0x1d216ad,32,35),(0xaccf59e,32,45),(0xc013686,32,51),(0x93de06,32,53),(0x68369e4,32,55),(0x1c7efc86,32,56),(0x156f04bc,33,35),(0x1185e98,33,56),(0x15f5dcf,35,43),(0x4063b830,35,47),(0x1435e652,35,49),(0x40ca5ae8,35,50),(0x7769d274,35,54),(0xba13009,35,57),(0x33ac386,43,47),(0x12e97e0,43,53),(0xb2c344,43,54),(0x6bbc50d1,45,46),(0x21b859cf,45,54),(0x20ce3115,45,57),(0x3349c47c,45,58),(0x4a60de1c,46,51),(0x7d36637,46,52),(0x3c35a26c,46,56),(0x70327fa,50,51),(0x223fc2dc,51,52),(0x37a75a4c,51,55),(0x88b1d016,51,58),(0x5be66ea9,52,57),(0x5e2e4aa6,53,54),(0x2effa365,53,57),(0x493ab638,54,55),(0x1b6f716e,54,56),(0x1f8a672f,54,57),(0x84c7ff1,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xc5f45,![1,2,40,-2,-10,-10,6,25,-10,20,-26,-4,-11]),(0x488f1,![6,40,17,16,9,-10,-1,-19,-10,-9,-13,19,38]),(22414,![20,5,-17,-21,35,-20,17,-15,-20,40,2,-18,1]),(0x133b2bf,![1,-4,0,1,2,0,2,0,0,-2,-2,-2,3]),(0xe02f6,![13,1,-15,10,16,-5,14,-34,-5,-20,17,1,40]),(0xc20ca,![13,-12,-12,-15,-1,2,3,-19,2,11,40,-15,-31]),(0x12e06e,![40,1,-20,-25,20,-31,-20,21,-31,31,-14,-17,17]),(0x3067f,![5,32,30,6,-1,-10,-40,6,-10,6,-20,19,-10]),(0xd2b5d,![22,-13,-27,23,40,-6,-26,-36,-6,-32,-2,20,19]),(0x19cf1,![34,-21,-8,-38,2,-22,-18,-17,-22,40,38,7,-32]),(0x24505f,![12,33,-24,-22,24,-19,19,8,-19,31,-27,-12,40]),(0x9c996,![15,-34,-40,-28,20,2,13,-23,2,-5,23,-8,6]),(0x3afc0,![21,-40,-6,25,23,-10,-39,38,-10,-15,-24,-32,-3]),(0x31655,![25,40,-36,10,16,-35,-4,10,-35,31,10,8,-11])]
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
theorem conclusion : AffineWireTree.Solves t4070 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4070

namespace W113Vega13.C08.N4071
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4071
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4071.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xa90d1d5,0x110201010011,[.raw 2 0x35fddf5 12 0x138012e0127060135020304]⟩,⟨2,0x5ba49ae,0x112001010011,[.raw 2 0x35fddf5 8 0x12e020135020304]⟩,⟨2,0x227d8ac,0x1101201010001,[.raw 2 0x177ddfd 8 0x138020904012702]⟩,⟨2,0x11f1beda,0x1200100111100,[.raw 2 0x1fdf55f 12 0x13901380136020208013002]⟩,⟨2,0x8cda4b7,0x211010000111,[.raw 2 0x3d77fd5 8 0x134020204012f02]⟩,⟨2,0x3a2398,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x9b77930,0x110201000111,[.raw 2 0x35fdfd5 10 0x1370201360131012d06]⟩,⟨2,0x439c700,0x1001010210011,[.raw 2 0x1f77df5 13 0x1936012b012a19070139020604]⟩,⟨2,0x3d0e78,0x1001210111000,[.raw 2 0x1f7757f 10 0x1360131012d06013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4071.length) := [(0x24388,0,0),(0x48719,0,1),(0x486f1,0,2),(0x48646,0,3),(0x48811,0,4),(0x4885f,0,5),(0x487be,0,6),(0x48688,0,7),(0x487f8,0,8),(0x4869b,0,9),(0x48631,0,10),(0x48703,0,11),(0x4884b,0,12),(0x241f1,1,1),(0x48608,1,2),(0x48775,1,3),(0x48c2a,1,4),(0x48d25,1,5),(0x48993,1,6),(0x48459,1,7),(0x488fa,1,8),(0x48308,1,9),(0x4838c,1,10),(0x482bc,1,11),(0x48c8c,1,12),(0x4e9d9502,1,51),(0x2424b,2,2),(0x48b69,2,3),(0x489e2,2,4),(0x48a3e,2,5),(0x489d6,2,6),(0x48829,2,7),(0x487bf,2,8),(0x48526,2,9),(0x48666,2,10),(0x48351,2,11),(0x48706,2,12),(0x23f2d,3,3),(0x48516,3,4),(0x481a3,3,5),(0x480d8,3,6),(0x484f5,3,7),(0x48867,3,8),(0x48e7d,3,9),(0x485e6,3,10),(0x48d11,3,11),(0x4891a,3,12),(0x18c3fdfd,3,29),(0x5c7549cf,3,32),(0x8aecbdd7,3,46),(0x3318144,3,52),(0xa333eb01,3,56),(0x2403a,4,4),(0x4841b,4,5),(0x48727,4,6),(0x48877,4,7),(0x4854a,4,8),(0x487f4,4,9),(0x48bbc,4,10),(0x48bf9,4,11),(0x483de,4,12),(0x24363,5,5),(0x48702,5,6),(0x4842e,5,7),(0x48597,5,8),(0x488d3,5,9),(0x4899a,5,10),(0x489a2,5,11),(0x48889,5,12),(0x242ca,6,6),(0x48346,6,7),(0x486fb,6,8),(0x48926,6,9),(0x486a2,6,10),(0x48931,6,11),(0x48ad5,6,12),(0x7604318,6,20),(0x2c7165fd,6,25),(0x9db32947,6,36),(0x21f6c131,6,49),(0x7acef11f,6,52),(0x565194c3,6,54),(0x5ff07736,6,56),(0x6c872383,6,57),(0x2436f,7,7),(0x4881b,7,8),(0x48abb,7,9),(0x48525,7,10),(0x48929,7,11),(0x48875,7,12),(0x2429f,8,8),(0x487ba,8,9),(0x4899b,8,10),(0x4887d,8,11),(0x485a0,8,12),(0x24139,9,9),(0x486e4,9,10),(0x4853a,9,11),(0x4858c,9,12),(0x2bfb45f2,9,51),(0x24182,10,10),(0x48513,10,11),(0x48b30,10,12),(0x153dcfe9,10,45),(0x2411f,11,11),(0x48620,11,12),(0x241ea,12,12),(0x5e7df2ee,12,56),(0x3772f8e,13,57),(0x1b4b25cd,14,51),(0x17a66216,14,57),(0x16ffc6fd,20,35),(0xc3ea1f,20,43),(0x1b49c,20,45),(0xb16fe40,20,51),(0x4fc5d4,21,43),(0x506f3c5,21,54),(0x2087ae7,22,32),(0x16d74160,22,54),(0x15440df,24,51),(0xa4840e9,25,32),(0x12d0f0ac,25,33),(0x18cb411,25,43),(0x82203f4,27,51),(0xbc020de,29,35),(0xb78f1d,29,43),(0x3946094,29,45),(0x12f6a69b,29,55),(0xf19e742,32,53),(0x2329ba25,32,56),(0x3a929167,32,57),(0x1ccc89c6,33,51),(0x7a117ee,33,56),(0xfef9990,33,57),(0x260f930c,35,46),(0x251a0f8e,35,49),(0x6b17efc2,35,54),(0x80a9a704,35,56),(0x826509bd,36,57),(0x20d8a7,37,43),(0x1b837f57,39,45),(0x2a3798cf,39,51),(0x23a1b590,39,57),(0x256b90f,43,47),(0x29b0476,43,51),(0x677c48e,43,52),(0xcd0c95,43,53),(0x56570fd,43,56),(0x3fa4674,43,57),(0x4158ed66,45,46),(0x1f3ebc1,45,52),(0x23d35438,45,54),(0x37540e29,46,51),(0x13a79d65,46,53),(0x16c04861,46,55),(0x139ac33,46,56),(0x115a8b45,47,56),(0x1bdc16dd,51,52),(0xf0a330a,51,54),(0x2c7ceb49,52,55),(0x812bd82,53,54),(0x315e199a,54,56),(0x498ecbda,54,57),(0x2897b8dd,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x72333e,![1,-4,-1,1,1,-1,1,2,1,2,0,-3,-3]),(94799,![11,-40,-14,12,8,-6,12,21,6,15,-1,-29,-31]),(0xf1934,![16,-29,10,34,20,19,7,-22,-20,-40,8,-15,31]),(0x46ec1,![10,27,1,35,-36,-7,17,22,-27,-21,40,11,-31]),(0x1718b1,![14,34,18,4,1,17,-15,-40,-18,-30,10,14,33]),(9182,![7,17,7,-23,-3,-29,-22,-7,-13,40,9,16,-6]),(0x7e6c3,![5,33,7,-19,-3,40,30,-27,-2,-31,5,-13,26]),(0x62725,![1,-16,-29,40,34,18,15,9,0,-11,-10,-34,-4]),(64047,![1,-32,6,-12,22,1,-20,-18,-3,-4,-22,9,40])]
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
theorem conclusion : AffineWireTree.Solves t4071 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4071

namespace W113Vega13.C08.N4075
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4075
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4075.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x8a1c6f5a9affd02e2e96f4,0x11012000011,[.raw 2 0x3d77ff5 8 0x13b02012f020204]⟩,⟨2,0x82f211afa2c15da87ad974,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩,⟨2,0x3fa3b31fc11a203312831c,0x1001210111000,[.raw 2 0x1f7757f 27 0x193b193a1936193519344b2f012b012819270a1d28187d17013702]⟩,⟨2,0x1dd4c171098dcc25c2f1a2,0x1001010110002,[.raw 2 0x1f775ff 37 0x1af3a643604a63501af3401af2f1f2b0628052604a6234619140e140d06b9190137020304]⟩,⟨2,0x201daa6318370b8ae1bf10,0x1001010210001,[.raw 2 0x1f77dfd 39 0x1af3a643604a63501af3401af2f1f2b0628052604a6234619140e140d06b91901380137012f06]⟩,⟨2,0x45ba212a20f34a07e925e0,0x112001010011,[.raw 2 0x35fddf5 8 0x12e020135020304]⟩,⟨2,0xbb65fe4078af981bff64,0x11011000012,[.raw 2 0x3d75ff7 29 0x13b02233723352332232f042b4622041f041604121611081032035a19]⟩,⟨2,0x169b7e90ef84f67df31ebc,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xbdcf81146e608870e0214,0x110201010011,[.raw 2 0x35fddf5 10 0x12e0224040135020304]⟩,⟨2,0x18bce82377509bb11e23a,0x1100102111100,[.raw 2 0x17df55f 8 0x12f020204013b02]⟩,⟨2,0x1497992bbd7f889231b924,0x1001010121010,[.raw 2 0x1f77777 11 0x136021937012b01261907]⟩,⟨2,0x3bcb762c05344817121fa,0x1100201111000,[.raw 2 0x17fd57f 19 0x12f02143b28371434012b021b10180a142d0f]⟩,⟨2,0x54f31780a1ea226fa78d4,0x1100101211000,[.raw 2 0x17ddd7f 11 0x12f021938012b012a1907]⟩,⟨2,0x1a8b9acd30dc1d6326008e,0x1200101111000,[.raw 2 0x1fdd57f 8 0x12f020134020204]⟩,⟨2,0x2c5c3d830a72368e11279c,0x120101111000,[.raw 2 0x37dd57f 31 0x4b3b193a19363234193101962f012b0128192732225020141d01e119013902]⟩,⟨2,0x113b76d93accfe55dbd77c,0x110201000111,[.raw 2 0x35fdfd5 27 0x13702193b193a1936193519344b2f012b012819270a1d28187d17]⟩,⟨2,0xd3513480cfe5c59bcd532,0x110101000121,[.raw 2 0x35ddfdd 6 0x13702013602]⟩,⟨2,0x1d67bef96edfd62a65e2ee,0x1001020111010,[.raw 2 0x1f7f577 15 0x13602193719351933012b0126190b]⟩,⟨2,0x3086feef1e1b09a5279b96,0x1100100111102,[.raw 2 0x17df55f 29 0x233723352332232f042b4622041f041604121611081032035a19013b02]⟩,⟨2,0x1b953eb7a82ce59958fb38,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x16aa9fe3ca396f1f8a4b1c,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1f92cd50411134de5b1eec,0x110121000101,[.raw 2 0x35ddfdd 15 0x193719351933012b0126190b013602]⟩,⟨2,0x25bc6936ce39e329b79e40,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x135e7621f7eb3d22dada9e,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4075.length) := [(0xf4758b7380f2aad7f66968,13,35),(0x5fcaf761b9d7c6bcb10740,14,17),(0x838c4a644bb9f6bd8df86,14,43),(0x182583ce13ecd6f23a46454,14,55),(0x9add3ad308473f1f4810e6,14,57),(0x1a2c8863356a41d1e83aade,14,58),(0x109efb2b657aedd2ada144,16,32),(0x1bef981cc50aaa8f8e6434,16,33),(0x34cf415b3df5406a209ee,16,43),(0x4f437559835af173cce544,17,17),(0x11cfb4b560f5e46ea9eb34,17,47),(0x33a8a430d0652e1ef3ec3c,17,54),(0x1c96c4293eb00d143a4174,18,43),(0x18455767fbf09d1f2695ee8,18,47),(0x1142b6c56dacdb6f9be48ce,18,54),(0x2b4451d49d7a7884fdb77c,19,55),(0xb9f4e203a81db68bcbeef8,20,36),(0x3cb4c2f3dd0c0f787ca952,20,53),(0xa07b5ad217dca10a0b627c,22,36),(0xd0d73ac254a6a9023f4e8,22,43),(0xc7cceda8b05fcb52c811e0,22,47),(0x2c063e5d23b429c821dc6a,22,53),(0xd2a2e5b97c0cadfbeccff6,23,53),(0x43bfd188db6cbe0a76d93c,24,58),(0xefa016929a50506296b0d2,25,45),(0x51b0e8a4f1c912d0a639ba,25,52),(0x56c806d9ac84297dc94ff6,25,58),(0x68a33a926dd36c0e251c84,25,59),(0x9067569bad62a2f07a51ce,26,54),(0x2c792d71a3b703843ad94c,27,52),(0x3d0d8763336d704dea1ddc,27,54),(0x5c6622820d114acd7a289c,28,47),(0x7698763123a7314b3f1206,28,53),(0x21cad3b99c5795dc3eafd2,28,54),(0x45e1685bb25f075da0ecc,29,35),(0x64f356ccba2ef26b6cddb6,29,51),(0x21d848724b32a3018876e8,29,55),(0x2b2658d1704ca019237fac,30,52),(0x7448a84a7717ca6dc74978,30,58),(0x159009597247b7973bf0428,31,52),(0x7a9b528c5e517e5c516b64,31,58),(0x1b2007c2b387510b35cdda8,32,36),(0x1fa3489a677326e4802f56,32,43),(0x4d105ad10e7f1dc9aa78ac,32,51),(0x1655ebe3c7fd5976df642ca,32,55),(0x1666dc40f9a995bf45dcd84,33,47),(0xafed2a32e947f9cd7ad102,33,55),(0x1e682438fc9e892448d998,35,38),(0x16aa7f1a193187f941528c,35,41),(0x12261f1702984358cb4e5,38,51),(0xc3da1a5627bd05b9e6d4,38,54),(0x5302637b2800f556d827c,38,58),(0x1f65953d515fbc18876d42,40,51),(0x6732d6298f95dfad1b232,40,59),(0x87b80d76a8e1bd50c63c0,41,59),(0x25b27a257d0a588bb839,42,43),(0x1235238609a704c80254cc,42,47),(0x5db2ff203c57cc0dffb2,42,59),(0x4bab3629c18f2e84c0b4,43,43),(0x1103793a6276963a30bec2,43,46),(0x21433fa1edb32cae214ebf,43,47),(0x1a79d64ff1f45729cf37d2,43,52),(0x317da4c7a3a5dc1cac9060,43,57),(0x29b6477feb1a88a74f480e,43,58),(0x1a49b90b14860f03ae86e1,44,45),(0xb1e1e1b1f607b23261e1d5,44,52),(0x3f26d670e0692f3e2e79c60,45,45),(0x395dccd1b619df19bd36f9,52,59)]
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
theorem conclusion : AffineWireTree.Solves t4075 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4075

namespace W113Vega13.C08.N4076
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4076
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4076.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x940c043b59d50317f8ac,0x211011000011,[.raw 2 0x3d75ff5 6 0x13002013b02]⟩,⟨2,0x1221a68a35787e8981cfa,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩,⟨2,0x1d3b7d6301652d18f0a4,0x2011010000111,[.raw 2 0x3d77fd5 6 0x13902012f02]⟩,⟨2,0xa87b3af3ac80ec5eadba,0x1001210111000,[.raw 2 0x1f7757f 35 0x1fa3a03a9360293351933192f01e12d022b0628012603902464203c1804d819013702]⟩,⟨2,0xc0f2a6576d8d1f80278,0x110201010011,[.raw 2 0x35fddf5 10 0x12e0224040135020304]⟩,⟨2,0x263ecb0e98c77642c5d6,0x110021001011,[.raw 2 0x35fdf75 25 0x133022d35012b0a20021d02190c180210020e080d28013215]⟩,⟨2,0x12ae1693f0cfa9465739e,0x1001010210001,[.raw 2 0x1f77dfd 39 0x1af3a643604a63501af3401af2f1f2b0628052604a6234619140e140d06b91901380137012f06]⟩,⟨2,0x16ebb7ca73be5f7b784a,0x110201011001,[.raw 2 0x35fdd7d 35 0x2ac3a6437643319317d2f01c82d092b042601962478200a1f0a1d03a9190135020104]⟩,⟨2,0x10e77f71cecd0b3651aec,0x112001010011,[.raw 2 0x35fddf5 8 0x12e020135020304]⟩,⟨2,0xedba828ee15c22321c92,0x110101001112,[.raw 2 0x35ddf57 37 0x13702030401af3a643604a63501af3401af2f1f2b0628052604a6234619140e140d06b919]⟩,⟨2,0xfb3f6311ed75eac7648e,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13b02013002]⟩,⟨2,0x2129d3cdb9f30ed3d04c,0x1010210101100,[.raw 2 0x1df775f 8 0x13102012d020104]⟩,⟨2,0x415884156e7e650c8f52,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x10c215857276e89e8f6e,0x101201010011,[.raw 2 0x377ddf5 8 0x12d020104013102]⟩,⟨2,0xe606c226b8cf8c817b6,0x1011010001012,[.raw 2 0x1d77f77 26 0x13a0250375035282f282d0a2b012a7823321e2211080e01a515]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4076.length) := [(0x530cbf418ae1e02569f00,6,52),(0x1a0c0a646cc11f4d4d402,12,55),(0x929eb69350787ca3a3e08,13,35),(0xae35136e0e51b74bd0f8,13,55),(0xb2ed63165b99161aea62,13,58),(0x5f3b9c34f8b5c466e50,14,43),(0x17928d8ef5eced1b27540,14,57),(0x113eaf9ca66c42a10efbe,14,58),(0x119fd4629b57ddd1c0820,14,59),(0xf53620bae565f56c6c70,16,55),(0x2a3b4aeddcf8d923921b0,17,47),(0x2eebb4a6f7b0e1b12084e,17,54),(0x291f708a9a0933080c5a4,18,36),(0x11f6c27a22f481f4bb1ca,20,51),(0x1e6311c4dfa50eeb0086c,21,47),(0x11ea68fe6e2b80d308b0a,23,51),(0x1ea6e5412a299e1f758da,23,53),(0x1c90c080f536d9ba93f4,24,35),(0x100db539fc3135f5df33a,24,53),(0x3c85c14ab2e8b3e52e100,24,58),(0x21842b0ae4edd13d1edc,25,25),(0x8a769baa55578cf9cbf8,25,29),(0x176ac46118fd2a61cad98,25,35),(0x14725a8aaacccb32ade4a,25,45),(0x355270a6892461632ba96,25,53),(0x12bb05f8a8f065a7add0,25,55),(0x20f5409cbf8cd01161a82,25,58),(0x1a598da5fc1f80eac8d42,26,47),(0x3432b556be48056b6e84,28,36),(0x2ccdd8033b046d75562c,29,29),(0x2b51c74c08a5efbe9e970,29,45),(0x2d220e25fb15d09811b6e,29,51),(0x53be60ad3a022b508a70,29,56),(0x162778b33d0e5d8745094,31,51),(0x146e4c94d577fa16ee900,31,58),(0x2d8434834ac389e7a0288,32,36),(0x1c7bcccb4bdaa102d8c8,32,39),(0x23cf74a16d6c2cefd900,32,43),(0x5b9dcae453f66c7b6db2a,32,55),(0xb2316c7b52deb39b0978,33,35),(0x10cc5fd37bf63adaf06bc,33,55),(0x353a079e6dd4a05dee250,35,36),(0xcabc257be7fe1080277a,35,43),(0x1e7c37ddc2f36d4340e68,35,49),(0xc5763fbeda9d2f85a6966,35,54),(0x5657b639cb80f558da29,38,58),(0x11be2616fbfb9970739de,39,56),(0x2f711b19b98afd450459,40,51),(0x53d50b35bbb668842d9,43,43),(0x325f99dbe7d559cd182e,43,46),(0xd1739f0b34258df89e78,43,47),(0x3719f509585ded4fc5e8,43,52),(0x9918863bb8bc92e7b014,43,53),(0x16e1c74e4053ed9e48c5,43,55),(0x414707caf70879e653a6,43,57),(0xe84a5fc896dd0b4571dc,43,58),(0x5f67f9003b743fb5de863,45,45),(0x1239a5aef89f89b0a2225,45,51),(0x48dd7798dcca6caa755e,45,52),(0x1c0ed74316a2fcdb5489f,45,53),(0xf5bd6753bd4f0d77d1b5,45,54),(0x375f0bd01b806d2c1c7e4,47,47),(0x4c86d2399cc077490472,47,50),(0xe3f48d2baef031867385,47,59),(0x14117aeb88a3e1fb3fe2c,50,55),(0x16695b74f54d8ac5af086,50,58),(0x48e4aaeb0c7e89f090fb5,51,52),(0xf0e8367db2aaea2c2e98,51,53),(0x1a2f41a082d9cb77c01be,52,54),(0xd59425cfa05a220d9b8f,52,56),(0x3c99350c57885ea91d6b,53,53),(0x5e94fc5a0c141e96a622e,53,56),(0x9b8b1647acfd46a8b84d4,54,55),(0x5f188c6e02be23f767171,54,58),(0x1076987f44701db4ad0da2,55,57),(0x8ab5a43ea446ba33bec2,57,57),(0x1c6ebed084040a56d4ea1,59,59)]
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
theorem conclusion : AffineWireTree.Solves t4076 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4076

namespace W113Vega13.C08.N4078
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4078
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4078.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x539364ffe676a661a65e4,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13902013a020304]⟩,⟨2,0x254fcbb82f5cd72a715d64,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩,⟨2,0x17dd96c0751666f0b5dfe0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x13b02013a020304]⟩,⟨2,0xacf22a64a20fbde2fbd58,0x100101111200,[.raw 2 0x37dd57f 8 0x13a020304013902]⟩,⟨2,0x181635fdba6059bc6e73f4,0x100102111100,[.raw 2 0x37df55f 8 0x13a020304013b02]⟩,⟨2,0x935b82eccf380f475cac8,0x101201010011,[.raw 2 0x377ddf5 8 0x12d020104013102]⟩,⟨2,0xa8c3b23eb714c7a179ea4,0x110201010011,[.raw 2 0x35fddf5 10 0x12e0224040135020304]⟩,⟨2,0x10068a14c0fb95f2a71030,0x112001010011,[.raw 2 0x35fddf5 8 0x12e020135020304]⟩,⟨2,0x6f41e67eca3774c8d77a8,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xca0f68c2c35b05200aebc,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xf0e831f9a8816423f0b84,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020138020c04]⟩,⟨2,0x14b7d7bcb144c660af99ac,0x110101001112,[.raw 2 0x35ddf57 30 0x1370203044b3b643601e1354b344b2f0e2b042801fa230a18140e02de15]⟩,⟨2,0x90ef393058df7076ea5c,0x1200101111000,[.raw 2 0x1fdd57f 8 0x12f020134020204]⟩,⟨2,0x129baf776c39f8f8e5529c,0x1001010111002,[.raw 2 0x1f7757f 27 0x193b0f3519340a33192f022b32231218041604123c033c17013702]⟩,⟨2,0x1175ba8cb325a13a6dc6a8,0x1001210111000,[.raw 2 0x1f7757f 10 0x1360131012d06013702]⟩,⟨2,0xf7468eb4ef1d46cc8c90,0x100120111100,[.raw 2 0x37df55f 27 0x503a053823342d330a320f2c022b021f2418121028035a17013b02]⟩,⟨2,0x7a7aa0f5e0829c36731b0,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x2f5f15f8b9b17ae2fa068,0x1010210101100,[.raw 2 0x1df775f 8 0x13102012d020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4078.length) := [(0x889e9d9e64461e7dc7b3d0,1,14),(0xe3ec7cc0199f8100132ac,14,50),(0x122118860a870a94b4fa8,14,52),(0x6c50a6f7ad50e3e2a7344,14,55),(0x36bb7457a5e3a10bf3b6c,14,57),(0xcc076794f392d7f19d934,15,51),(0x2638be8da59b7b40acb654,16,51),(0x4c2660b2f1bd4f91113ad0,17,45),(0x1e1414b0725ba20ed7fff8,17,47),(0x37f00bc9d8cd627a5e788,17,54),(0x234aef243ab31629c121a,18,43),(0x1bdec9c42d92b7b7533560,18,45),(0x9791e5910fcbc90f319a80,18,54),(0x170d7badbcce4b0bf3a3ac,19,45),(0x2b69942630fdafcb941210,19,58),(0x37d322de355f1ea11edbf0,20,51),(0x16ae2dcc843f3f4d7c53bc,20,53),(0x428387706537a77c55fb8,22,43),(0x14c2c8059176e5e482fdd0,22,54),(0x5dd1048d7e7166a08c4134,22,58),(0x3950d8d0336c436f2f2f94,23,47),(0x4b5f855215f1b076d6b04,24,52),(0xfd0da221c5e74e7574910,24,53),(0x332c8876f55f55c35bb914,25,47),(0x4ef92abc530a7e66ab9d90,25,52),(0x19746e70fdfd49b41ff7f0,25,54),(0x3584bc4b550d34b28ba5a0,25,59),(0x14982a7902c43b122cfdf8,26,54),(0x19bded6f0307ee60635f00,27,47),(0x1b6356776c249458f60c6,28,43),(0x1976b7338dac8083ccf174,28,51),(0xc228a4decc353ae9f160,29,35),(0x34c916bf47a0d1eaff55f0,29,51),(0x27ce7aefce7fb8bcda30d0,29,55),(0x16d62de31eec813e85cfdc,29,58),(0x28bac4dfbe9c6fa01709c4,31,47),(0x12e605c713ae19cfd992dc,31,52),(0x24a7446187e07d306428a0,32,35),(0x980757d10c75d4b83373e0,32,36),(0x2a429824ec60d0812f2b0,32,39),(0x2e2bbebde660db8df88ce,32,43),(0x21b5823b3e0a95872c5de0,32,51),(0x6bbe293e15cfa793f6fac,32,58),(0xe0fc2484e4b5c22dd5f50,33,52),(0x41c1692b59066176e9c270,33,55),(0x3f7380e5ecdb4664273bc,33,58),(0xff9415bb6ee385476c668,35,39),(0x3de326fe8e612e4eae062,35,43),(0x44c0e161fd0535da4328e8,35,54),(0xea1a851b1528f7f095170,35,58),(0x17d9cb7cb35e6fda42483,37,43),(0x566745a6e5d2450c637,38,43),(0x2b3e54a69010159179972,38,51),(0x35e8e5f57e3d608bb8118,38,53),(0x320434fca6028ec9aedf0e,39,56),(0x2332b679374075b82026,40,43),(0x7f7a169b9789c5928dd04,40,51),(0x1e31e67cbfb982c5c52f0,40,53),(0x2e8b1b89a2ea1a0c2ce4,41,51),(0x30a525e4afeeebe78010e,42,59),(0x2c4ec286f0fbbc586f764,43,46),(0x2b94025579abe92b2db94,43,47),(0x8f9ea46d3e32077c6a453,43,52),(0x9310e45b205d2eb8417dd,43,59),(0x5584160d793577954df432,45,45),(0x133c64de3296c58d92b0e,45,47),(0x81f4d6d4420f4b47446c94,45,52),(0x3b8f5849d0ed75ec5c967a,46,58),(0x435e8b8766c7e64e7f627e,49,53),(0x9d96e402b2a35006f2aea0,50,50),(0xf8789b5e2ba9a964be91b6,52,59),(0xb0f145237bfa2f9490679a,53,59),(0x607bc2a862bcf9931f9660,56,56),(0xa697bd6dc9ac7f9518abf6,59,59)]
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
theorem conclusion : AffineWireTree.Solves t4078 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4078

namespace W113Vega13.C08.N4079
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4079
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4079.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x241ff,0x200100111100,[.raw 2 0x3fdf55f 8 0x13b020130020c04]⟩,⟨2,78667,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13902013b020604]⟩,⟨2,2469,0x1011011000211,[.raw 2 0x1d75ff5 8 0x139020604013b02]⟩,⟨2,0x18ceb,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩,⟨2,85470,0x110201010011,[.raw 2 0x35fddf5 10 0x12e0224040135020304]⟩,⟨2,0x3451a,0x112001010011,[.raw 2 0x35fddf5 8 0x12e020135020304]⟩,⟨2,10864,0x101201010011,[.raw 2 0x377ddf5 8 0x12d020104013102]⟩,⟨2,93936,0x1200100111100,[.raw 2 0x1fdf55f 8 0x13b020c04013002]⟩,⟨2,20406,0x100101111200,[.raw 2 0x37dd57f 8 0x13b020604013902]⟩,⟨2,63426,0x210010001111,[.raw 2 0x3df7f55 14 0x13b01390133060135012f012e06]⟩,⟨2,73850,0x110201000111,[.raw 2 0x35fdfd5 10 0x1370201360131012d06]⟩,⟨2,60499,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,21345,0x1010210101100,[.raw 2 0x1df775f 8 0x13102012d020104]⟩,⟨2,25193,0x1001210111000,[.raw 2 0x1f7757f 10 0x1360131012d06013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4079.length) := [(10969,0,0),(20775,0,1),(21808,0,2),(21880,0,3),(21612,0,4),(20898,0,5),(21131,0,6),(21970,0,7),(21525,0,8),(21191,0,9),(21119,0,10),(20780,0,11),(21250,0,12),(10681,1,1),(22081,1,2),(21077,1,3),(21767,1,4),(23155,1,5),(20288,1,6),(21719,1,7),(20760,1,8),(19616,1,9),(21616,1,10),(21783,1,11),(19715,1,12),(0x356164,1,35),(0x1b800,1,52),(84195,1,55),(10486,2,2),(21054,2,3),(21776,2,4),(21336,2,5),(21873,2,6),(20784,2,7),(21419,2,8),(21985,2,9),(21587,2,10),(21650,2,11),(21894,2,12),(10996,3,3),(21178,3,4),(20318,3,5),(22231,3,6),(21666,3,7),(22104,3,8),(22640,3,9),(21413,3,10),(21212,3,11),(22611,3,12),(0x123736,3,25),(0x1e9d6,3,35),(0x3e7d5d,3,36),(0x18f080,3,51),(0x4e8dc,3,58),(10918,4,4),(21696,4,5),(21073,4,6),(21234,4,7),(21075,4,8),(20899,4,9),(21299,4,10),(21318,4,11),(20959,4,12),(11219,5,5),(21487,5,6),(20316,5,7),(20811,5,8),(21297,5,9),(21743,5,10),(22648,5,11),(21477,5,12),(10530,6,6),(22545,6,7),(21755,6,8),(20957,6,9),(21372,6,10),(21141,6,11),(21077,6,12),(0xd87bf,6,36),(0x4e4d7,6,47),(0xc54c6,6,52),(0x3ec1a4,6,53),(0x3178b,6,59),(10565,7,7),(22025,7,8),(23087,7,9),(21541,7,10),(21362,7,11),(22922,7,12),(10982,8,8),(21968,8,9),(21410,8,10),(21209,8,11),(21966,8,12),(10479,9,9),(21322,9,10),(20781,9,11),(21025,9,12),(10788,10,10),(21737,10,11),(21375,10,12),(31342,10,43),(10872,11,11),(20644,11,12),(10483,12,12),(0x3d563,12,14),(0x8e118,12,47),(0x397c2,12,50),(0x3fc98,12,59),(0xd36d2,13,51),(60070,14,54),(55133,14,57),(17364,15,51),(18699,17,47),(65160,17,54),(99732,18,54),(0x657e0,20,51),(33573,20,58),(420,22,51),(0x1e336,25,36),(18699,25,43),(0x19c63,25,47),(8321,26,51),(1682,29,43),(0x5fc3b,29,45),(0x4a503,29,51),(0x301fd,29,59),(0x3fd84,30,51),(0x2c2eb,32,47),(0x71f7e,32,51),(0x3f635,32,53),(33998,32,54),(0x6170c,33,35),(0x5a0ab,33,47),(0x4d8e8,33,51),(29164,33,53),(0xe1cc8,35,36),(9903,35,43),(0x1a5e3,35,47),(0xf218c,35,55),(71266,36,39),(0x23d326,36,53),(0x43d4e9,36,55),(0x18096c,36,56),(25313,37,43),(268,40,43),(1327,43,43),(91549,43,47),(37471,43,49),(12158,43,51),(65087,43,52),(0x70a66,45,54),(0x12eaaa,46,55),(0xc9cef,47,47),(6159,47,54),(0x73f48,47,58),(0x21cd5,49,54),(0x59556,49,59),(85686,50,57),(0x7bd38,51,54),(0x5c239,52,55),(0x1e75c2,53,54),(85354,55,55),(0x125b06,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(5025,![1,0,-2,1,-1,3,2,-1,2,1,2,-4,-3]),(303,![7,0,-24,6,-7,32,22,-15,16,13,20,-40,-28]),(480,![17,-37,-4,30,-10,-40,13,25,23,25,-7,-24,23]),(631,![13,40,-22,-19,6,-20,29,-37,1,40,3,14,38])]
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
theorem conclusion : AffineWireTree.Solves t4079 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4079

namespace W113Vega13.C08.N4081
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4081
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4081.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1c12d,0x200101111000,[.raw 2 0x3fdd57f 10 0x1390201350132012e06]⟩,⟨2,11849,0x1200101111000,[.raw 2 0x1fdd57f 8 0x12f020134020204]⟩,⟨2,30776,0x110201010011,[.raw 2 0x35fddf5 10 0x12e0224040135020304]⟩,⟨2,0x272c0,0x112001010011,[.raw 2 0x35fddf5 8 0x12e020135020304]⟩,⟨2,47059,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013a02]⟩,⟨2,22979,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,90907,0x1011010200111,[.raw 2 0x1d77fd5 25 0x193a7d3501962e072b022a3c163c150a143c1002c513013902]⟩,⟨2,59683,0x1211010000111,[.raw 2 0x1d77fd5 10 0x1350132012e06013902]⟩,⟨2,15301,0x1001010121100,[.raw 2 0x1f7775f 8 0x13a02012e022404]⟩,⟨2,38792,0x100101211000,[.raw 2 0x37ddd7f 25 0x13902193a7d3501962e072b022a3c163c150a143c1002c513]⟩,⟨2,28416,0x200101111100,[.raw 2 0x3fdd55f 10 0x1390202040134020c04]⟩,⟨2,44010,0x1200101111100,[.raw 2 0x1fdd55f 8 0x12f020204013402]⟩,⟨2,88843,0x1001010111200,[.raw 2 0x1f7757f 6 0x13a02013702]⟩,⟨2,39259,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,34952,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404013002]⟩,⟨2,9454,0x101201010011,[.raw 2 0x377ddf5 8 0x12d020104013102]⟩,⟨2,61415,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,5714,0x1102101010001,[.raw 2 0x17dddfd 8 0x12d020c04013802]⟩,⟨2,31961,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,11757,0x1010210101100,[.raw 2 0x1df775f 8 0x13102012d020104]⟩,⟨2,31538,0x110201000111,[.raw 2 0x35fdfd5 10 0x1370201360131012d06]⟩,⟨2,19899,0x1210010001111,[.raw 2 0x1df7f55 10 0x1320201390135012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4081.length) := [(1563,0,0),(2513,0,1),(1102,0,2),(1540,0,3),(2061,0,4),(1988,0,5),(1526,0,6),(1876,0,7),(1578,0,8),(1796,0,9),(1584,0,10),(653,0,11),(1172,0,12),(535,1,1),(1867,1,2),(2021,1,3),(2718,1,4),(1151,1,5),(2305,1,6),(1881,1,7),(1707,1,8),(2217,1,9),(1295,1,10),(2062,1,11),(2367,1,12),(861,2,2),(1868,2,3),(2015,2,4),(1878,2,5),(1526,2,6),(2650,2,7),(1582,2,8),(2414,2,9),(1654,2,10),(1949,2,11),(1434,2,12),(911,3,3),(1671,3,4),(2212,3,5),(1908,3,6),(1572,3,7),(2056,3,8),(1836,3,9),(2224,3,10),(2041,3,11),(0x304ecb,3,12),(0x2ba744,3,36),(0x1b6fb,3,43),(0x175487,3,47),(0x1723ef,3,52),(0x286044,3,53),(0x3dde49,3,54),(845,4,4),(1559,4,5),(1439,4,6),(1685,4,7),(1601,4,8),(1657,4,9),(1677,4,10),(2226,4,11),(1670,4,12),(878,5,5),(2954,5,6),(1784,5,7),(2263,5,8),(2253,5,9),(1938,5,10),(1767,5,11),(2585,5,12),(774,6,6),(2056,6,7),(2166,6,8),(1670,6,9),(2370,6,10),(865,6,11),(0x7ee78,6,12),(0x63286,6,47),(0xe1b50,6,52),(0x31d300,6,53),(186,7,7),(2268,7,8),(854,7,9),(2788,7,10),(3289,7,11),(2874,7,12),(1037,8,8),(2273,8,9),(1934,8,10),(1299,8,11),(1733,8,12),(464,9,9),(2542,9,10),(2469,9,11),(2394,9,12),(0x1bcb7,9,43),(832,10,10),(1227,10,11),(1806,10,12),(0x18ac38,10,51),(1035,11,11),(979,11,12),(516,12,12),(0xd56c5,12,14),(0x828a8,12,17),(0x33470,12,43),(0x359d3,12,51),(0x25389f,12,54),(0x1fc056,12,55),(6338,13,51),(65884,14,47),(0x385c6,14,51),(90995,14,54),(0x35c80,16,51),(0x237d3,17,47),(9770,18,51),(76290,21,51),(60309,25,45),(0x60720,29,55),(30989,32,55),(0x7f116,32,57),(78758,33,35),(0x6e3cd,33,51),(0x38b86b,35,36),(70172,35,43),(0x39f23,35,51),(0x1cb912,35,54),(0x1cd4c,35,57),(0x6168f,36,49),(0xd7c86,36,53),(573,38,43),(1623,40,43),(36286,43,45),(14986,43,46),(26172,43,47),(14764,43,52),(3543,43,54),(84871,45,45),(58828,45,53),(0xeb4d6,45,54),(0x3b53c,45,57),(0xcad49,46,51),(26018,46,55),(0x24f73,47,53),(0x28daa,47,55),(0x48b08,51,51),(0x2958e,51,55),(0x304be,52,55),(0xe6116,53,54),(0x65d09,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(19461,![2,2,-2,0,-2,3,1,-2,2,0,2,-4,-1]),(124,![17,16,-23,-2,-16,33,10,-18,16,-3,18,-40,-5]),(2380,![0,4,0,0,1,0,-2,-3,0,0,0,2,0]),(109,![1,-40,2,3,-6,-3,16,29,2,-2,3,-24,-5]),(0x2d4d9,![0,0,3,1,0,1,-2,0,1,-4,0,-1,0]),(1406,![0,3,27,12,-2,8,-22,4,6,-40,5,-7,-3]),(287,![4,40,-13,-14,-9,36,-21,-33,9,-21,26,-13,-14]),(25483,![2,0,-1,1,-1,-1,0,2,4,-3,-1,-2,2]),(448,![12,-6,19,-4,0,-14,15,-40,9,-21,12,37,32])]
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
theorem conclusion : AffineWireTree.Solves t4081 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4081

namespace W113Vega13.C08.N4082
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4082
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4082.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x9a200e1b4f46503ee64f3a,0x1211010000011,[.raw 2 0x1d77ff5 10 0x134020c040139020204]⟩,⟨2,0x268f242814176f7824ee32,0x211010000111,[.raw 2 0x3d77fd5 8 0x134020204012f02]⟩,⟨2,0x12b7302df951e720a098b5a,0x112001010011,[.raw 2 0x35fddf5 8 0x12e020135020304]⟩,⟨2,0x83104dfafa9e737153609c,0x110201010001,[.raw 2 0x35fddfd 15 0x193a012b0126190701350203020106]⟩,⟨2,0x629b86a5ceeb83158b5f38,0x120101010001,[.raw 2 0x37dddfd 13 0x193a012b012619070138020c04]⟩,⟨2,0x16dbdf81875876a6ccf68c,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xf4ce1d10672b773b6ae9de,0x200101111000,[.raw 2 0x3fdd57f 10 0x1390201350132012e06]⟩,⟨2,0x5a119eb5015c49f83e6160,0x200101111100,[.raw 2 0x3fdd55f 10 0x1390202040134020c04]⟩,⟨2,0x4e3c0ad42390734d92de06,0x1200101111000,[.raw 2 0x1fdd57f 8 0x12f020134020204]⟩,⟨2,0x9dcb37ea676628c6c225c,0x110201000111,[.raw 2 0x35fdfd5 10 0x1370201360131012d06]⟩,⟨2,0x1adfb5ac92696b615cef66,0x110101000021,[.raw 2 0x35ddffd 8 0x13a020136020204]⟩,⟨2,0xb1ad07cd346eb6a966c948,0x1011010200111,[.raw 2 0x1d77fd5 28 0x2933502ac2e0c2b022a0a1a781678150a146e100a0f04f115013902]⟩,⟨2,0x19a3a689318705a33eb536,0x1001120110100,[.raw 2 0x1f5f5df 25 0x2d35012b0a20021d02190c180210020e080d28013215013302]⟩,⟨2,0x39bccc98c13f03e78a0182,0x1001010111102,[.raw 2 0x1f7755f 31 0x3a93503a933242b012a14260a1f01c81a01b4160a1201aa11079d15013a02]⟩,⟨2,0x3dbfe6087cd664e0f64756,0x1021010111100,[.raw 2 0x1f7755f 13 0x1938012b0126320c1909013a02]⟩,⟨2,0x815a77297d469ad1686ee,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020138020c04]⟩,⟨2,0x3153d74356897e82097ede,0x101001210011,[.raw 2 0x377ddf5 10 0x12d0223020106013102]⟩,⟨2,0x3d0997f680f6f87f5eadca,0x1001120110000,[.raw 2 0x1f5f5ff 17 0x193a19361935012b0126190b0133020204]⟩,⟨2,0x3314aefe97bd2f279f419c,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4082.length) := [(0x1116d2470d51fc1e59f2314,3,16),(0x76258aebed943d514bded0,6,42),(0x115cf0b7c54bd7a0f333570,13,14),(0x180693075eac614759d050,13,43),(0xf2f5235dc7c14ada55402,13,45),(0x1cc60a91edfdd5ceb9c71dc,13,51),(0x3e2ab141f92f832fea58bc,14,14),(0xbce420ad8fa3d7736cba04,14,17),(0x361af43de9e7123772e53c,14,18),(0x4e1412ea6779e3607ebac4,14,33),(0x76c4889612a3d99aac1136,15,51),(0x38748678701aa0c8fb9920,16,22),(0x7858fc07c20e4bf910756c,16,32),(0x614da7c63b0ac050067e58,16,33),(0x2d34be54c1eb28c7a367c4,16,47),(0x2b0dfc6603c57357052c4fa,17,47),(0xb6acf52cfe04a825ddf904,17,53),(0x3912b1aa44aa6a496bc412,18,43),(0x3e16ca484c80a7801cce932,18,54),(0x6839cf26cc193bdd3b24,19,43),(0x850ac831720e0b77c51cc8,19,54),(0x5f47ce2ddf6e4531f40968,20,51),(0x2088edff205d66609d60e,20,52),(0xeb1171cf6aad4734fb017c,20,53),(0xd73a1cf248aca03579284,21,43),(0x636d884588a56460ac8dde,21,49),(0x11ff9bbe6f97d8926218f3e,21,58),(0x6f3dbf2d85ee0e68a4d60,22,39),(0x144dc6c956770142bafec,22,43),(0xb9266cd3af19692abde9a4,22,49),(0x178028e81d64a9dad895b5a,22,51),(0xc3090923618a36585a8188,22,56),(0xb375f75738bd8a443c9dc,22,58),(0x82f44c31d722e92c84d1d6,23,52),(0xf5b81c9ea16e2b59a0c348,23,53),(0x9ad9907a64d9bcfdba7ee4,24,24),(0x1779ad3415a3f67bb41cdac,24,25),(0x820d7d9204027a3dbefd5e,24,54),(0x26f5ddafb6ddeb959f81e2,25,56),(0x50fda94e55a53f68a0225e,26,54),(0xc75050fc15ef412a3b2ec,27,54),(0x8236d125e7e44e3623fea,28,58),(0x1f96ed77201d10b747b0e02,29,45),(0x18174e3b9502b91338ed846,29,51),(0x10ab667c2022a1b5f48638,29,52),(0x36252fe5935a004344d5e4,30,56),(0xd0ab4539064df10b74ae0,32,32),(0x1e647a85060e0cdc8abde0c,32,35),(0x3d8f9d06994cc663d77230,32,43),(0x13fe6fc6c559b42975bcff6,32,53),(0x46e368677504c60211a4efa,32,57),(0xb3fd9ae94fc4514f125364,33,50),(0xc0193c9a2b04c5a94d310a,33,52),(0x10df369882945d4d6ce28e6,33,53),(0x191b0f1f12db0813f8047e,33,57),(0x10775079ac82a1e44b69418,33,58),(0x64ccace0ced5af59d5306,35,43),(0x291f62fb76c89b7d57172e,38,51),(0x320e6d6a5e425822680edd,38,53),(0x4376cc205b344d7ac2df4b,38,58),(0x1b1550a1afdc8f968303a,40,43),(0xfa1ec4c8a99950d66b687,40,58),(0x41972f5195cf0907a7fa2,41,51),(0x52e923d23691c6d53f831,41,58),(0x2128dceb1fb7a321b1009,42,43),(0x4b8a492341250b80451b93,42,54),(0x5984d58cae28881e650582,42,58),(0x1fc781c4a448526206f3,43,47),(0x29070a2060ebea30b00128,43,50),(0x46e6ad8803f44001dd265,43,51),(0x14762be7c99d746ef4c0c97,50,50),(0xf0e1ef10993459d5c529af,51,52),(0x1f79a5282a73bdfe2f77b38,52,54)]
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
theorem conclusion : AffineWireTree.Solves t4082 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4082

namespace W113Vega13.C08.N4085
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4085
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4085.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4ad4756ea898d93c0,0x112001010011,[.raw 2 0x35fddf5 8 0x12e020135020304]⟩,⟨2,0xc74955881c5a1210,0x110201010011,[.raw 2 0x35fddf5 27 0x1938012b322402210a20161d02190210320c280150150135020304]⟩,⟨2,0x423241a3bceb099a0,0x110201011011,[.raw 2 0x35fdd75 31 0x193703903303902f112b0129012801b4210a1e01a01d01aa1406d215013502]⟩,⟨2,0x63b9196757672380,0x110021011011,[.raw 2 0x35fdd75 23 0xf3814371933012b14270820021e08180a0d2d13013502]⟩,⟨2,0x36a27e70f1a18312,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩,⟨2,0x1d6f8f5fdd3e6351e,0x101201010011,[.raw 2 0x377ddf5 8 0x12d020104013102]⟩,⟨2,0x6db843e18a516f00,0x211010000011,[.raw 2 0x3d77ff5 8 0x13402012f020204]⟩,⟨2,0x9e1fc08faf0402f0,0x110101001102,[.raw 2 0x35ddf5f 31 0x136020304053705350f34052e012b1e221019061802140410140c14013719]⟩,⟨2,0x329c67e30c37906c0,0x110021000011,[.raw 2 0x35fdff5 24 0x13802012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x40c158a823902b78,0x1200101111100,[.raw 2 0x1fdd55f 8 0x12f020204013402]⟩,⟨2,0x10cfabc0d9f90508,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0xffd76e4f6390f580,0x1010210101110,[.raw 2 0x1df7757 8 0x131020104012d02]⟩,⟨2,0xccd483f1afb31c00,0x1001010111012,[.raw 2 0x1f77577 27 0x5370f340a33142f052c012b081a0619021802160a142817013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4085.length) := [(0x1f5036fa8dd7faa3c4,1,1),(0x3592811608c24a004,1,20),(0xc9c4f9e933ba2e9e0,1,29),(0x2ec94cab7cf7df8a40,1,34),(0x30d12c3ee171dd2498,1,35),(0xc625a0fad1242e75c,1,47),(0x85afd731e3a86d35ec,1,54),(0x8d6c27025dbed5270,3,32),(0x561085143a1f93298,6,45),(0x6a8ca821804e9d9060,6,53),(0x5d4b87bab633630298,12,35),(0x2e17c606cf73756890,12,36),(0x18806bd2c0b69ce28c,12,47),(0x2ab0816ba47e8c1348,12,51),(0x158cbb48f31ac3a1c8,12,53),(0x25557df5b1ce2760a0,12,54),(0x126b24eb2b940ad50,13,35),(0xb9b01388018de8e74,13,54),(0x5eab3b53d4b56f784,13,55),(0x4fa69978770c07220,14,35),(0x13014ab1a98c6845c,14,47),(0x1022e066a6ec64340,14,53),(0x12c57776a9769b7e,15,43),(0xd9b581c122c101228,16,35),(0x3c3a393fcfa3c1c0c,16,54),(0xdc3d96cd08f4596ac,16,55),(0xd86b921d80435820c,16,56),(0xf6bd2e8e67af0554,17,43),(0x490521c11def9dab0,19,56),(0xcb155e5d0abed420,20,20),(0xf05a5d9f50277b10,20,54),(0x323294dedfbaa1eb0,20,56),(0x42e0d3868987fcd1c,21,54),(0x6948c4ff731ae9648,21,56),(0x1121cf31dd684cd0,22,25),(0x2455aab82b7da9850,25,25),(0x1465d43b5d2219bf0,25,29),(0xc70dbc7419c7f2ff8,25,35),(0x5ad62acc6cba27cc8,25,52),(0xd2e9b4268477d2594,25,55),(0x5c369ad5f66a8b4c,25,56),(0x9c14cc4daf5bed78,26,55),(0x1134c9b0730237b10,29,29),(0x7541488be9e81eb88,29,35),(0x67d5b5f7c26dfc510,29,54),(0x21f7ed74410d3e46c,29,55),(0x3e4ab517faf2ac74,30,43),(0x7782bd58b91af8410,31,56),(0x10ebd41282068788c0,32,35),(0x45734da578ad9ade,32,43),(0xdb07261a7027fa89c,32,47),(0x1623f783b850498870,32,51),(0x19edefd870f99fff80,32,53),(0xd55ef9cfe204d0dc4,32,54),(0xbcb888954c545f4e0,33,35),(0x106530bb27623b82c,33,47),(0x61daaed363250688c,33,54),(0xa452db9797b5219f0,33,55),(0x648d7809d35ac160,33,56),(0xb232968f2374b07a,35,43),(0x365aefa1b314ad6878,35,46),(0x62fdc8d9ef66616,38,43),(0x4f5458dc58328adc8,39,55),(0x3738483e8a94c6fba,39,56),(0x3addb960d742cb5,40,43),(0x5034a32d671e68f8,41,56),(0x19e8d96128b06f12,43,43),(0x1b36411ea155d19c8,43,51),(0x6f06ca6744ed2669,43,52),(0x19b9c1dd47d958fa5,43,53),(0xd2bdb265f8a7652e,43,54),(0x5467cace9f51f613,43,56),(0x1131cef0f6754edc48,44,46),(0x1d3de5d9b10db815e,46,47),(0x1f3af977d597593cc8,46,51),(0x2d7c1e01a76f1eb6b4,46,54),(0x1725c0805386fbefbc,46,55),(0xd0556fa575bb9e7c,47,50),(0xcad3f8e42213a78bc,51,56)]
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
theorem conclusion : AffineWireTree.Solves t4085 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4085

namespace W113Vega13.C08.N4088
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4088
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4088.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x6030aa0,0x112001010011,[.raw 2 0x35fddf5 10 0x12e0201380135013306]⟩,⟨2,0x10d73b5c,0x110201010001,[.raw 2 0x35fddfd 12 0x13902240401370135012706]⟩,⟨2,0x1bf4bcb,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x2290f2e,0x11010200111,[.raw 2 0x3d77fd5 16 0x13a013801360134012702230c012f02]⟩,⟨2,0x27b4f26,0x211010000111,[.raw 2 0x3d77fd5 8 0x134020204012f02]⟩,⟨2,0xcca79fa,0x1001021010011,[.raw 2 0x1f7ddf5 21 0x13a020536053505340a330a220420041802100f11]⟩,⟨2,0x17693ff,0x112011000011,[.raw 2 0x35f5ff5 6 0x13002013802]⟩,⟨2,0x1318a0e,0x1102001011011,[.raw 2 0x17fdd75 10 0x1370201390135012706]⟩,⟨2,0x86aab0b,0x110101001102,[.raw 2 0x35ddf5f 26 0x1380136013306019638019634062b01290a1a78193c1002c50f]⟩,⟨2,0x4b0ba7d,0x1010210101100,[.raw 2 0x1df775f 8 0x13102012d020104]⟩,⟨2,0x1af52b5,0x1100101211000,[.raw 2 0x17ddd7f 16 0x12f02013a013801360134012702230c]⟩,⟨2,0x1f89a1,0x1200101111000,[.raw 2 0x1fdd57f 8 0x12f020134020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4088.length) := [(0x67a6f,0,0),(0xcf5b9,0,1),(0xcf4cf,0,2),(0xcf4d3,0,3),(0xcf561,0,4),(0xcf436,0,5),(0xcf5b5,0,6),(0xcf500,0,7),(0xcf598,0,8),(0xcf5f4,0,9),(0xcf4a6,0,10),(0xcf46c,0,11),(0xcf4d5,0,12),(0x67a48,1,1),(0xcf46a,1,2),(0xcf582,1,3),(0xcf570,1,4),(0xcf455,1,5),(0xcf400,1,6),(0xcf4e9,1,7),(0xcf5a5,1,8),(0xcf49b,1,9),(0xcf411,1,10),(0xcf5f5,1,11),(0xcf54a,1,12),(0x63322588,1,47),(0x487b9cc4,1,52),(0x794dea8b,1,54),(0x204c3425,1,55),(0x7d5acaa4,1,57),(0x2e688b24,1,58),(0x67b58,2,2),(0xcf74e,2,3),(0xcf634,2,4),(0xcf5b3,2,5),(0xcf3c6,2,6),(0xcf4f9,2,7),(0xcf513,2,8),(0xcf3e1,2,9),(0xcf395,2,10),(0xcf5b3,2,11),(0xcf204,2,12),(0x67b9e,3,3),(0xcf566,3,4),(0xcf3b5,3,5),(0xcf568,3,6),(0xcf4fb,3,7),(0xcf565,3,8),(0xcf557,3,9),(0xcf3d3,3,10),(0xcf4b9,3,11),(0xcf408,3,12),(0x2a4afc87,3,57),(0x67a19,4,4),(0xcf3d9,4,5),(0xcf502,4,6),(0xcf577,4,7),(0xcf4db,4,8),(0xcf577,4,9),(0xcf45d,4,10),(0xcf4e9,4,11),(0xcf638,4,12),(0x67c5e,5,5),(0xcf4a9,5,6),(0xcf57e,5,7),(0xcf2a9,5,8),(0xcf3d3,5,9),(0xcf6e4,5,10),(0xcf47c,5,11),(0xcf383,5,12),(0x67997,6,6),(0xcf509,6,7),(0xcf5b3,6,8),(0xcf401,6,9),(0xcf41d,6,10),(0xcf6ed,6,11),(0xcf612,6,12),(0x67a6b,7,7),(0xcf4dc,7,8),(0xcf4ce,7,9),(0xcf50c,7,10),(0xcf4de,7,11),(0xcf431,7,12),(0x67aee,8,8),(0xcf5d5,8,9),(0xcf44e,8,10),(0xcf4fc,8,11),(0xcf6c5,8,12),(0x67a60,9,9),(0xcf404,9,10),(0xcf606,9,11),(0xcf609,9,12),(0x67b61,10,10),(0xcf55e,10,11),(0xcf577,10,12),(0x1a3e4596,10,51),(0xa73d8a9f,10,54),(0x679e3,11,11),(0xcf503,11,12),(0x23ea5dd0,11,51),(0x67aad,12,12),(0x9eeb1184,12,35),(0x6baf6baf,12,51),(0x4a3ede85,12,52),(0x5d461d2d,12,55),(0xebea4f5,13,54),(0xc60b0d9,13,55),(0xc6e70b,14,43),(0x12b0fbef,14,51),(0x26f73c55,14,53),(0xb50006b,16,54),(0xc9f37e7,20,52),(0x40486c4,21,52),(0x239ca96,22,47),(0xb22ef85,22,52),(0x3709c1e,23,54),(0x5e1155,25,52),(0x1484645,25,54),(0x305ba99,25,57),(0xe1d5b2e,25,58),(0x76c92ca,28,51),(0x2b6debab,29,51),(0x3c646f0,29,52),(0x281452a5,29,54),(0x11d64316,29,55),(0x1591ea,30,43),(0x55031ed,30,54),(0x77608a,32,43),(0x10879cf5,32,51),(0x2c258a98,32,53),(0x2a1c65f1,32,54),(0x5b5a29de,32,55),(0xe3c39e15,35,36),(0x30cc61c,35,43),(0xd78023ba,35,46),(0x539d5d81,35,47),(0x4b5fdc93,35,51),(0x3b8cd689,35,52),(0x6e5ab25,35,57),(0x2913e5b5,35,58),(0xe2f6602,36,54),(0x2d5d1f2a,36,55),(0x17c210f3,39,54),(0x1057428,43,46),(0x3feb7b1,43,47),(0xc46819,43,52),(0x1c50932,43,53),(0x3a17178,43,54),(0x6584b1f,43,57),(0x410738d,43,58),(0x26aa6dd8,45,57),(0x8d0bfef7,46,53),(0x5b042d53,46,55),(0x30a2ba9,47,50),(0x646a407d,47,53),(0x3fd715d,47,55),(0x24aa6fd5,50,51),(0x8256527,50,53),(0x12b6dc3c,51,51),(0x337f203b,51,57),(0x2c808477,53,57),(0x2c635cf9,53,58),(0x3b6e3417,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x608fd,![14,-14,-7,-3,-10,-7,-18,0,-9,-10,19,-2,40]),(0xb12df,![14,-11,40,40,6,-10,-27,3,-8,-17,-20,5,-7]),(0x3229f52,![3,-4,-3,-1,4,0,1,1,0,-3,-1,-3,-2]),(0xe55c4,![7,7,-14,11,16,-40,7,-9,24,13,-15,5,14]),(0x1cee6d,![24,-21,11,17,-7,-6,-40,5,-11,-24,-7,15,28]),(0x712ea,![13,12,34,-14,-23,-10,22,5,-31,11,21,-38,40]),(0xc486a,![4,12,-5,11,1,-40,9,-1,27,17,-20,7,21])]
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
theorem conclusion : AffineWireTree.Solves t4088 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4088

namespace W113Vega13.C08.N4089
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4089
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4089.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xc36cceb0972f8a93f2,0x112001010011,[.raw 2 0x35fddf5 10 0x12e0201380135013306]⟩,⟨2,0x1b83572de49653d4df4,0x110201010001,[.raw 2 0x35fddfd 12 0x13902240401370135012706]⟩,⟨2,0x1afb2ade44a2cc2a94,0x110021011011,[.raw 2 0x35fdd75 23 0x5372833012b05270820021e08180a0d1e012d13013502]⟩,⟨2,0x3eacab4b84f08b9118,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13802013002]⟩,⟨2,0x5930dc52384515e790,0x1200101111100,[.raw 2 0x1fdd55f 8 0x12f020204013402]⟩,⟨2,0xe85b48c4f790952ade,0x1001010210011,[.raw 2 0x1f77df5 24 0x19638019634062b01290a1a78193c1002c50f013a020604]⟩,⟨2,0x619a058716d5819d80,0x112011000011,[.raw 2 0x35f5ff5 6 0x13002013802]⟩,⟨2,0x3bab0ea64b8adcf354,0x110101001102,[.raw 2 0x35ddf5f 26 0x1380136013306019638019634062b01290a1a78193c1002c50f]⟩,⟨2,0x3d6c171de607aac848,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x3af46592be54af7f0,0x1010210101100,[.raw 2 0x1df775f 8 0x13102012d020104]⟩,⟨2,0x481664251554ace26a,0x110101201100,[.raw 2 0x35ddf5f 24 0x13a020604019638019634062b01290a1a78193c1002c50f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4089.length) := [(0x415720585f3b7d5e78,1,14),(0xd34b5acd09a3b19428c,1,52),(0xea57b013ef7a208f76,1,54),(0xb6491f1dffdf61bbc06,1,55),(0xb0d5c5c355c722a632,2,47),(0x3098ca9c3056c60564,3,32),(0x8aafa393344f210fd0,3,57),(0x2b644c3210be1669a76,6,47),(0x14cfa9200579ef35c2,6,58),(0xf007336d0d3bdb6232e,10,54),(0xb42cbfb1151b55fe5d8,12,12),(0x1ecdeca6387e798e9694,12,35),(0x946d747bee89e63e48,12,50),(0x1b11bbeb5060528b4bc,13,25),(0x28472d5e66649a24422,13,51),(0x32fe194b7596c9a45ea,13,53),(0x51ce90c9baf7bdb99d4,13,54),(0x595cc1693a40268e3ce,13,55),(0x3f6a7cb15fc29f812d8,13,58),(0x17ad816ddbce728252,14,43),(0x931eb620b5f59841ec,14,53),(0xc2eb47c49f08109502,14,55),(0x2cc4e36181b8b5ed028,14,58),(0x2b30d069cb9e8a7efd8,16,51),(0x1f8206fe6b0e79bec,16,54),(0x57e23b259d52845a50,16,55),(0x1d970911b0a5fac7ea,17,43),(0x45de7e2d12c847f86,18,43),(0x37a5cdcc727af3e742,20,57),(0x7622eac7ba156b1eec,24,53),(0x215e90774d36772a2f6,24,55),(0x50911edd81e621886a,24,56),(0x4701fbccffcf7e1a04,25,25),(0xf56d8b0c543b9ed31c,25,32),(0x83d853c9bdc3b15120,25,35),(0x276fde3e77d5aa1a4e0,25,36),(0xad5b6d46e4d4be9cb0,25,52),(0xa22126429f819b5120,25,53),(0x1a391dc80b5e11af146,25,57),(0x6ebbbb4f8da5367e38,29,57),(0x178f0759a0e158f81ba,32,45),(0xa73edd6fc89d810562,32,47),(0x207400ca1655566cce8,32,51),(0x431dd335c117fd7c71e,32,53),(0x9c999e3830ebbbef6c,32,54),(0x39b83070543dd7b9e32,32,55),(0x5dc623d463a19fc7400,32,58),(0x156b715a0db63ea8a90,33,47),(0x18e55c721a80b057cc0,33,53),(0x1534e4d6df190c9fa2e,33,54),(0xf937dff96a0cb17fac,33,55),(0x5244e1294510da99990,35,36),(0x1d014a4d954033b5fe,35,43),(0x151d128acabbfeb280,35,47),(0x881c12a1a403731f04,36,51),(0x2dd4cd4dcdc5d418e90,36,54),(0x13c715d8cf2a17e1c42,36,55),(0x1ac0cf0cc2484fb12bd,39,47),(0x979cca4e3b5c13ab84,39,54),(0xd2cc2d0e79ea197e,42,43),(0x7c77908e769ea0487,43,43),(0x228ac207e77add213c,43,47),(0x59d4eaa7edb4ad5936,43,51),(0x1ab43bef7bbb8a73cb,43,52),(0x247b037f61911511ba,43,53),(0x5e3094656ede228af,43,54),(0x24e47c9beb7ad1ada8,43,55),(0x41d80b700188cc3d7c,43,58),(0xcc6b3a0f522d3f9656,45,45),(0x2f4c1e5e6d9710d63,45,56),(0x5f9feb03b5bed3b0d48,46,51),(0x1a96ccb20dab1dc10d3,46,54),(0xdfa1b6bcd257bb7c67,47,47),(0x26d508021e947bc0f60,47,56),(0x49a12343c92fab7c754,49,51),(0x68b74adf507a25c77b,51,51),(0x786eb2a0b140232112,51,54),(0x7f59e5b34eb3ec9072a,51,57),(0x7f6ccdb27ca2686b73,52,55),(0x1acecd43ecd1d434a61,57,57),(0x1a4a8343f176995a6b8,57,58)]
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
theorem conclusion : AffineWireTree.Solves t4089 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4089

namespace W113Vega13.C08.N4092
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4092
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4092.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1cd79,0x112001010011,[.raw 2 0x35fddf5 10 0x12e0201380135013306]⟩,⟨2,0x49961,0x110201010011,[.raw 2 0x35fddf5 12 0x12e02240401380135013306]⟩,⟨2,60478,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x25cd1,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,50631,0x1211010000011,[.raw 2 0x1d77ff5 14 0x134020c04013b0136012f020108]⟩,⟨2,15549,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13802013002]⟩,⟨2,0x1aa64,0x200101111100,[.raw 2 0x3fdd55f 14 0x13b0136012f0201080134020c04]⟩,⟨2,1760,0x11010200111,[.raw 2 0x3d77fd5 39 0x1af3b019636019635019634192e072b022a01af2702ac233c1d46163c1502ac0103f41b012f02]⟩,⟨2,52562,0x1200101111000,[.raw 2 0x1fdd57f 8 0x12f020134020204]⟩,⟨2,34277,0x1100101211000,[.raw 2 0x17ddd7f 39 0x12f0201af3b019636019635019634192e072b022a01af2702ac233c1d46163c1502ac0103f41b]⟩,⟨2,0x18b58,0x112011000011,[.raw 2 0x35f5ff5 6 0x13002013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4092.length) := [(3374,0,0),(5250,0,1),(4817,0,2),(4992,0,3),(6773,0,4),(5077,0,5),(5288,0,6),(4925,0,7),(5126,0,8),(5316,0,9),(5101,0,10),(5282,0,11),(5076,0,12),(2120,1,1),(5625,1,2),(5322,1,3),(5133,1,4),(5023,1,5),(6086,1,6),(6443,1,7),(4986,1,8),(5754,1,9),(5713,1,10),(5234,1,11),(6342,1,12),(0x1a6ca7,1,57),(2731,2,2),(5595,2,3),(4978,2,4),(5641,2,5),(5813,2,6),(5468,2,7),(5628,2,8),(5979,2,9),(5542,2,10),(5663,2,11),(5233,2,12),(0x3bcef,2,51),(2937,3,3),(5059,3,4),(5697,3,5),(5636,3,6),(5685,3,7),(5718,3,8),(4954,3,9),(5477,3,10),(5504,3,11),(5812,3,12),(0x50817,3,59),(3283,4,4),(5079,4,5),(5079,4,6),(5256,4,7),(5200,4,8),(4935,4,9),(5118,4,10),(5039,4,11),(5297,4,12),(2753,5,5),(5685,5,6),(5919,5,7),(5484,5,8),(5160,5,9),(5554,5,10),(5389,5,11),(6032,5,12),(2458,6,6),(5389,6,7),(5788,6,8),(5108,6,9),(5533,6,10),(5428,6,11),(5246,6,12),(0x1b5400,6,35),(0x9434e,6,47),(0x1087f1,6,52),(0x37ddc,6,57),(2301,7,7),(5774,7,8),(5761,7,9),(5410,7,10),(6033,7,11),(4885,7,12),(2643,8,8),(5041,8,9),(5549,8,10),(5588,8,11),(6325,8,12),(3086,9,9),(5847,9,10),(5428,9,11),(5594,9,12),(2771,10,10),(5605,10,11),(5205,10,12),(0xc2a9f,10,55),(2571,11,11),(5474,11,12),(82564,11,43),(2094,12,12),(0x7f862,12,52),(0x178641,12,54),(0x5ff8c7,12,57),(0xe18d3,13,35),(642,13,43),(58673,13,54),(0x58851,13,55),(10315,14,35),(0x45d19,14,52),(59668,14,55),(0x55ba9,14,57),(0x68840,15,51),(0x469fc,16,51),(9156,17,43),(9184,18,43),(2439,19,43),(0x1d6bd,19,54),(0x30a75,20,51),(0x98eed,20,54),(387,22,51),(36992,25,29),(0x2395c,25,54),(32385,25,56),(43429,25,57),(4606,26,43),(79056,26,51),(12507,27,43),(20722,29,45),(0x116ebc,32,35),(150,32,43),(0xae5b9,32,45),(77218,32,47),(0x2f7bd,32,51),(0x72093,32,52),(0x63a23,32,53),(0xb07f0,32,54),(99883,32,55),(0xb3a71,32,57),(52985,33,35),(8012,33,43),(99278,33,51),(0x68796,33,54),(0x94404,34,51),(0x22b10,35,43),(0x40a28,35,46),(0xa71e4,35,47),(0x9928c,35,54),(0x2e3b2d,35,57),(0x50593,39,51),(1092,43,43),(28401,43,45),(21450,43,51),(0x210495,46,51),(0x1a97c9,46,54),(0x3bd01,46,55),(0xe7023,46,57),(0x617a3,47,54),(0x17a2ef,47,56),(0x7e8e5,47,59),(0xd42d9,49,59),(0x2b40f,52,55),(96959,52,59),(0x6a901,53,59),(0x52feb,54,55),(61902,55,59),(0x185af9,56,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(731,![3,40,13,-1,0,8,-26,-28,-3,-15,2,18,4]),(2729,![5,11,6,-25,-6,-14,-7,2,-18,40,11,0,-10]),(1478,![11,4,20,-6,-21,-6,-40,37,15,-21,7,-36,-10]),(1373,![4,-29,9,-5,-2,-13,7,22,-20,-9,7,-3,40]),(9332,![1,2,2,1,0,0,-4,-4,-3,0,2,3,2])]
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
theorem conclusion : AffineWireTree.Solves t4092 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4092

namespace W113Vega13.C08.N4094
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4094
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4094.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x49e5d442062fbb5ef2a4a46a,0x1021011000011,[.raw 2 0x1f75ff5 19 0x13c020f381434012b1020021402110810280f]⟩,⟨2,0x32c2ac62b9348a3e66da5af4,0x112001010011,[.raw 2 0x35fddf5 10 0x12e0201380135013306]⟩,⟨2,0x1902ffbcf118016ff7157ada,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x1c5d44bbb76c567f860c3236,0x110201010011,[.raw 2 0x35fddf5 12 0x12e02240401380135013306]⟩,⟨2,0x4154caaa713082ac81f085a4,0x1001010110002,[.raw 2 0x1f775ff 34 0x643c0196357d347d2f0b2b012801fa230a1932180a160a0d02ac1701370136012706]⟩,⟨2,0x1c65a7f8a78b027c3f388c5a,0x120100111100,[.raw 2 0x37df55f 19 0xf381434012b1020021402110810280f013c02]⟩,⟨2,0xe0d8c156d189ce9d58eab4,0x110011002011,[.raw 2 0x35f5ff5 6 0x13302013802]⟩,⟨2,0x6317d4e9bc9623e60eaa7c2,0x110211000011,[.raw 2 0x35f5ff5 23 0x5360a3505340f331e24021e041d0219020d1913013802]⟩,⟨2,0x14f50a6dd7d920693cdf8286,0x1001010111002,[.raw 2 0x1f7757f 29 0x193c1e380f3519342833192f022b32231218041604123c170136020104]⟩,⟨2,0x21087e224b9f3cb8f803ec22,0x211010000111,[.raw 2 0x3d77fd5 8 0x134020204012f02]⟩,⟨2,0x1a9c5c158704eadea9c6d4ec,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13802013002]⟩,⟨2,0x6e046acbcb5fcea5ab3c2,0x110101001112,[.raw 2 0x35ddf57 34 0x1370136012706643c0196357d347d2f0b2b012801fa230a1932180a160a0d02ac17]⟩,⟨2,0xbfbd2f04a10fc218d1da846,0x11010200111,[.raw 2 0x3d77fd5 18 0x13c013a013801360134022302010e012f02]⟩,⟨2,0x118f8e72900f0fb1c6a4f484,0x1010210101110,[.raw 2 0x1df7757 23 0x193c19390531012b02210a2002190c140c103c13012d02]⟩,⟨2,0x39bac989805162636cae22c,0x110101001102,[.raw 2 0x35ddf5f 26 0x1380136013306019638019634062b01290a1a78193c1002c50f]⟩,⟨2,0x21ec276ce7ec3841bf9ce834,0x110201000101,[.raw 2 0x35fdfdd 16 0x13602013c013a01380134012f02010c]⟩,⟨2,0x12393f744004492ab322326e,0x100100111102,[.raw 2 0x37df55f 27 0x2d39193623340533142c032b0a2308200616101104102d17013c02]⟩,⟨2,0x689ee4cf6fcdc188ca8e68,0x1101001210001,[.raw 2 0x177ddfd 40 0x4a63c03903b02f73504bf3404a62f02f72d2e2b012611fc230a190a1203cc11500e0c8e1b012702]⟩,⟨2,0x24ade5bb0fd66a207bf70e4,0x1010010101112,[.raw 2 0x1df7757 33 0x553c1e3b01aa39373355321e31192f0a2b7823382064162015201003a41b012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4094.length) := [(0xe6a873fc33b3fbf496071c0,3,38),(0x112f036455a4b1a8d80cfff60,13,35),(0xbb3885cbff1d2ee2cafa6eda,13,52),(0x4ef8778ba9e0265039262f1c,13,54),(0x54847b47e709dfd8f0087b0,13,55),(0x9a1524a49225ef3cbe93a678,13,59),(0x88ff5e3ae9549d3a975d74,14,59),(0x528b1a651ee254a47effa48,15,43),(0x10ed5b71d9a65e01c148ad84,15,55),(0xc844c3acb9c4f5cfd3bffc44,15,57),(0x3a937429d9f5790d430c54e,17,43),(0x18c91a27665eaee23107a134,17,55),(0x416b4acaa20df8deacfbba8,18,43),(0x151adfa2c8a9450b26a8883e,18,60),(0x154c2790ecb592aef966963e,19,51),(0x86fbf1cf4631f08717e64146,20,45),(0x2e637f2f0eeff94516bda25c,20,51),(0x2bdd11d705a7b0544cff44f8,21,52),(0x434aaf74e87ec9dc9ff5834,22,25),(0x6018a18bd50dd88b25ef220e,22,51),(0x461030514a4dc07b511a3a04,22,57),(0x1fddf5d306bd4947e05bbd4,22,58),(0x2d2582fe07afc793f21e40,23,60),(0xa32da31c31fbcc02adfa156,24,44),(0x67a5ba731214d8e458862514,25,35),(0x86cbe7c5a1941877b6eef3aa,25,44),(0x322f0f5e3ed794564a850696,25,45),(0x437a71cb41bd61e01a6428e0,25,52),(0x130002479529985cf77ddce8a,25,56),(0x16afa1d0589a8c5b88bea280,28,51),(0x41c2605f08620cb52b41b408,28,58),(0x5fb8c63b43a59a14871410c,29,33),(0xaaf2a236ad350831b4949570,29,45),(0x3c4f7e4d6ec6cba9afdebe1a,29,54),(0xf62dc5abc17673bfe799b04,29,57),(0xa842c47b729f9d2d34a06522,30,52),(0x8e414011e9960f4738e9c7dc,32,32),(0x8a9f7ac25a74033d65a75c2,32,43),(0xead2e7f1cd24f5fc14f63fc,32,47),(0x3b1ab42bbc4a6eed8f3c0adc,32,51),(0x10485f8538dc8355f4803ba6,32,54),(0x8ba0e2ab476b6e26d414902a,32,57),(0x8a7b6a686fe96bf1600eeefe,33,52),(0x3ba671a7f30817c823a0671c,33,54),(0x8dd1105aa4dee4f58a397f26,33,55),(0x7b7f4b49cc0e25344daa43ce,33,57),(0x5b3c79fbd0c54d77425af2a8,33,59),(0x93d82f6ca261559a3b1f7f2,35,38),(0x243acc9faa11202ede05c478,35,41),(0x12a75c15469003a2737b3c8c,35,43),(0x8c6b6d2f2042225f24cf147,38,44),(0x6d3a591896705d8d50f7278,38,47),(0x1c77a817621dabc4f7f14844,38,52),(0x14e133fe863455785037aac7,38,54),(0xdaf9e896bcf9fb8ed70c8dd,38,55),(0xaf5f2cc1359fc7e30bb04ea,38,56),(0xd7694c3cf756c39cf5e3887,38,57),(0x3f583445baebd469c1b800,40,43),(0x5a0410f983f34ae27336bac,41,51),(0x1a935109c1fa3072752c7f9,41,57),(0xaf8999e39430175db6d52f4,42,57),(0x52aff240000bf9144f57d5,43,43),(0xbeef786982ab457b789de2a,43,47),(0xa77d9987c1dab989da54d43,43,51),(0x1f1a2057d1c458ca1a4e7625,43,52),(0xef6331dbef2f427226b5b26,43,54),(0x2274f5332ccd29e0e3b7474,43,58),(0x377ec228d478544007280f08,47,47),(0x1ec177c00875d2f1014a6a4f,47,55),(0x21812b781fa72fd29df7257c,53,60),(0x76ffb3eb4fa98f0d9a9acff4,55,55),(0x904a707daeb1c29bda0aa8e5,56,58),(0x115e9eb4e37697610109b46fc,60,60)]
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
theorem conclusion : AffineWireTree.Solves t4094 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4094

namespace W113Vega13.C08.N4095
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4095
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4095.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x73be43bfbaa0ce94cfd548,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x1110183b643d6cc94301a6a,0x112001010011,[.raw 2 0x35fddf5 10 0x12e0201380135013306]⟩,⟨2,0x544e8594dffa6b7feaf985e,0x200100111100,[.raw 2 0x3fdf55f 8 0x13c020130020c04]⟩,⟨2,0x3cb7e0f3af5871db1327200,0x110201010011,[.raw 2 0x35fddf5 12 0x12e02240401380135013306]⟩,⟨2,0xeb5b30460609bfaf96a00,0x1211010000011,[.raw 2 0x1d77ff5 10 0x134020c04013c020604]⟩,⟨2,0xa65c03e7447d423f3ab02a,0x112011000011,[.raw 2 0x35f5ff5 6 0x13002013802]⟩,⟨2,0x757542bb315ffcd7f2eca4,0x110011002011,[.raw 2 0x35f5ff5 6 0x13302013802]⟩,⟨2,0x111336bf9ebba7cb3ad6c28,0x110021011011,[.raw 2 0x35fdd75 25 0x643a7d3701e133062b7d27012628200a1e5a0d02de13013502]⟩,⟨2,0x10a7709b9cc92bf9e505e8,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13802013002]⟩,⟨2,0x8b4b111f417b728a8e755e,0x1000120101110,[.raw 2 0x1fdf757 11 0x139021930012b01261907]⟩,⟨2,0x13ad98e08f3d9e32ef7e62c,0x211010000111,[.raw 2 0x3d77fd5 8 0x134020204012f02]⟩,⟨2,0x9f9a0123a60b88fcbb798,0x10210101110,[.raw 2 0x3df7757 17 0x12702193b19371935192d012b0126320d]⟩,⟨2,0xfb972925e94736742586aa,0x110101001102,[.raw 2 0x35ddf5f 26 0x1380136013306019638019634062b01290a1a78193c1002c50f]⟩,⟨2,0x1c7a04ee1f95d2c9927b94,0x110101000102,[.raw 2 0x35ddfdf 27 0x1360205370f340a33142f052c012b081a0619021802160a142817]⟩,⟨2,0x151467ea2521eb7b172b1e8,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x907a8012f264ceda24510,0x110011001012,[.raw 2 0x35f5f77 11 0x133021938012b012a1907]⟩,⟨2,0x2ee49609a80cfd85a0a72c,0x1001010111012,[.raw 2 0x1f77577 27 0x5370f340a33142f052c012b081a0619021802160a142817013602]⟩,⟨2,0x1300ad51649b9ed13e6818,0x1010010101112,[.raw 2 0x1df7757 29 0x53b0f390a330a320531012b142304200616041504140a0c2819012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4095.length) := [(0xe6157aaf5571b1f827500a,3,38),(0x13b7fc2444e0c48e71bb00,6,40),(0x9dd43af41805dca2dcbd4,6,42),(0x1e2404f6ef29335b4be6890,6,45),(0x95b0e859153518a4af2907e,13,51),(0x647dbdc7b6454ff0d86be3c,13,55),(0x178e574de7cabb9e6e1e5ee,13,59),(0x2497b1ee549f43bc263ec8,14,14),(0x3da47528ff4fe14c39a6a32,14,59),(0x3160f6e65537733da7aa092,15,51),(0x1004d53c15b2f1cf41fed80,16,55),(0xab673a0da729eabeea2ec6,17,55),(0x3f233aadb65e5dcab14cea8,18,32),(0xa2c007a836275c827ff40a,18,46),(0x2d8d24e46ffaf3293076982,19,57),(0x45c6fbffc90d77db56e1734,20,45),(0x70bfdbcc8b98a2f8275a7ac,20,51),(0x34c5ed685269f41b92ce01e,20,54),(0xe08d32b961b080a5c3a9d2,21,52),(0x22cc6427c2bfd9e728fe6a,21,54),(0x1920631209c94f6540014ac,21,57),(0x12d6b14a4e4bbb507f85eda,22,57),(0xc5ff046e1359df70b305de,22,58),(0x4697b308a91ff2adf9ed7e0,24,24),(0x1261439d7c79552925558aa,24,49),(0x5bc03308d52af97320bb7a8,24,51),(0x84c178de5ec52be662fbfa,24,54),(0x59d2144a271366a8b4aa54,25,25),(0x107e538d31301dc6b193d94,25,29),(0x40b3220e37053b3c3037a2,25,39),(0x129d4a438dc72b0113a7e0,25,43),(0x1cd6ef1f4e9a329fc05d566,25,54),(0x18812ae6eb4ceaad5e18c84,26,51),(0x28950d80dae0e0403e17cbc,27,51),(0x149460ca1eca3709b188a,28,43),(0x3ddcf7853187a058372d5b6,29,45),(0x269f3031f3e54a88d104f4c,29,51),(0xb4b1e7cbfe6b6eb026ff068,30,35),(0x2451e57422cda80889109b0,32,35),(0x1e3c510227ad9e8894e306,32,43),(0x7ddedee0a0e1b06bd31ab10,32,44),(0x697caeb698fd15487286d6,32,47),(0xe6d1f1a70a6f033afb90588,32,57),(0x2403e255903d1995f9ae6f2,32,59),(0xac4e7dbc9d914e35c3800b0,33,35),(0x4c340a7280ed4a691a0972,33,45),(0x829cd128a739a2c4222feb2,33,51),(0x685df60284f23b234570984,33,52),(0x2330a77a56ae52cee426e0,33,53),(0xc56a744e11581137eb9de0a,33,54),(0x31b2846a85f6f5879571eaa,33,57),(0x4a9787cc18fffe6210edef8,33,59),(0x132dda355a0dd3901cd19ec,35,43),(0x645024d0ddb05b8f190b9aa,35,60),(0x24552076b33d37ca2e7284,38,49),(0x37bd92f22dded615331658,38,51),(0xf7d0c2388c2ba4ce80b918,38,54),(0x444deee9eb242ccfd3d62,38,55),(0x23d645c2cd8ba1ecd6a3fb9,39,54),(0xe2b556806496663425fa,40,43),(0x92c55c86a06f27bba2a78,42,43),(0xd393c4b69084dddf93822,43,43),(0xc241babce894a205b706e2,43,44),(0x155ad2c833fc21ab2cd29bd,43,47),(0xb0dedee9d44d749fdb6e95,43,51),(0x44fdbebb6c36c52cde4e45,43,52),(0x24b278e0102df37c31a9a1,43,54),(0x8f6575f28540f2a36cf2375,45,46),(0x4b9b8a8a728b0eca611deff,45,56),(0xc1a119f6eca0c3da1c2a588,46,54),(0x54c9a50280405ca2d4895bc,47,55),(0x3edfafead442c253b012f57,55,55),(0x12dd7ce141763d6e39ec1d42,57,59),(0x16211bbc5db61297eb9bdc6,58,59)]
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
theorem conclusion : AffineWireTree.Solves t4095 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4095

namespace W113Vega13.C08.N4096
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4096
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4096.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x7ac5017d13a22a520397b,0x112011000011,[.raw 2 0x35f5ff5 6 0x13002013802]⟩,⟨2,0x4864b6ea02fe202b99d14,0x112001010011,[.raw 2 0x35fddf5 10 0x12e0201380135013306]⟩,⟨2,0x6babc0273d800a1b30f34,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x37787db05f316b8fbfe28,0x110201010011,[.raw 2 0x35fddf5 12 0x12e02240401380135013306]⟩,⟨2,0x1fa06ed6a4d45a179c9b0,0x1121001010001,[.raw 2 0x177ddfd 11 0x193a012b01261907012702]⟩,⟨2,0x2838bdf1e29473bf912c,0x111021010001,[.raw 2 0x357ddfd 11 0x1930012b01261907013902]⟩,⟨2,0x3b44be9157aabc3b8adfd,0x110011002011,[.raw 2 0x35f5ff5 6 0x13302013802]⟩,⟨2,0x255d0a83792647c4f5094,0x110021001011,[.raw 2 0x35fdf75 25 0x133022d35012b0a20021d02190c180210020e080d28013215]⟩,⟨2,0x65b31735c058f70a682ce,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1939012b01261907013002]⟩,⟨2,0x8858dab02b0a63b81a1ea,0x1001010111002,[.raw 2 0x1f7757f 31 0x323a1e3505344133142f0f2c042b46232418021702160c144b190136020104]⟩,⟨2,0x3de84f8b8779a0f59992e,0x1000110121100,[.raw 2 0x1fd775f 11 0x1939012b01261907012e02]⟩,⟨2,0xf463ea55055c89b74e58,0x211010000111,[.raw 2 0x3d77fd5 8 0x134020204012f02]⟩,⟨2,0x53cef94670686c48e4c88,0x110101001102,[.raw 2 0x35ddf5f 26 0x1380136013306019638019634062b01290a1a78193c1002c50f]⟩,⟨2,0x326b6d3cd66f10713f9da,0x1101001210001,[.raw 2 0x177ddfd 42 0x6a03a03db3502c53406a02f03db2d3a2b0a2a0d2612e02301821901821202841101a00e11ca1b012702]⟩,⟨2,0x18262cd2f1dad7a880644,0x1010210101110,[.raw 2 0x1df7757 27 0x193a32391e31012b192702210a2002190c1402100a0d5517012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4096.length) := [(0x70276e13cb8d491a109ac,6,20),(0x234ea0a12a48e0a62373d4,13,35),(0x15733c6f53c5f8a3056b0,13,44),(0xb35ecd167b3cd63dad892,13,54),(0x25fdc78a20ab12992fe670,13,58),(0x134d6b95e404c3a57f7c8c,14,35),(0x10739ae6a09fafcd6583e,14,43),(0x60420c5fee9e7fe435700,14,44),(0x1450054eb2ec9804e28e40,14,54),(0x16f5884c44fa42111992cc,14,57),(0xe6f43d64da5f598f8ec38,14,58),(0xadde9d1894e31deb22588,15,35),(0x1dfd7b736ce31069951ee,15,43),(0x1cfd95b4e89ac2885de0e8,15,51),(0x5d0d9e511be22e326dfc,15,54),(0x176eb8c809f2f8b892723c,15,57),(0x93d54b0452af3cea321b8,15,58),(0x95418dee161bf4a7e9914,16,32),(0x171d7e1cc797095ec5ec,16,43),(0x58daf13b836cf35dd3ec2,16,57),(0x31b7b4c5141c30a8619d8,17,32),(0xb0013f08accf2151a28a,17,43),(0xc6e8f5a8da9d979b9997c,18,32),(0xe0118fd5a9546979f8e8,18,43),(0x6f25b6f45e5614538387c,19,35),(0x1b226b082bdb89a1786a,19,43),(0x1493d0fd43e08386c113e,19,55),(0x780ea63a94014d449e456,19,58),(0x4a5cf3db293c075b38304,20,25),(0x6c9f7eef5f3e4d8e6beb0,20,53),(0x1e004a9d7ab35107938c8,20,54),(0xd35a3f4b618d06ea10ed0,21,53),(0x3ea05200ad0b472dec0c8,22,25),(0x204c995283d594807a299a,22,51),(0x86be7f922ed51580b8808,24,24),(0x9099b819e6daa59a3f608,24,49),(0x1483703f10afaf7a6c1a1b,24,56),(0x70982c192cd8e5127b70,25,25),(0x219b75c7ff4de5200b368,25,28),(0x27120473e96d77be2600,25,29),(0x170d6620b2afdc5d64972,25,43),(0x18e8ce5af7d78e8e3e2e54,25,44),(0x1197c6e3ef01e3cae3498,25,52),(0x6a003bde87dc488ea7d7c,26,35),(0x442405adc12a22163098,26,43),(0x1a73ba517ce05177f025b6,26,58),(0x3657681bbe044c22ba4f4,29,29),(0x1608b110154f00d375018,29,33),(0x118071aeaba6795070ee64,29,54),(0x73931729b1dc5c46233c0,30,51),(0x1315053463da1e9f92ede,30,52),(0xff70ae4c28f1a110a5e06,30,58),(0x2a05ff83aaf1bcffaa6e8,32,32),(0x3b1d991025c6d98e61b92,32,50),(0x5c210783c31277d6e34aa,32,52),(0x4c7ad87d0589d39d9d6c6,33,45),(0x11746f269adfb23623496a,33,54),(0x18e51452eb0e3631bf1d8,33,57),(0x237f4895406754c90d35e,35,38),(0x2649d16853777df26ee08,35,41),(0x2ec63248fc86d78f8480,38,39),(0x6c5b3bb461c771a959f0,38,51),(0x14f6740182b529594d7f7,38,54),(0xfdc1545586938a026710,38,56),(0x11db8f6eb372df51d25fe,38,58),(0x2b2d3259e6e640a28a27,40,51),(0xbf95e75e23d93ccbc1ca,41,51),(0xe6b139a59ae65546ead0,41,58),(0x4b37f7c2b8149d28f4,42,43),(0x169a59e88c23b838b55fc,42,57),(0xaf38144d986a477c2c96,43,52),(0x58d41b75b04eecd38ee4,43,53),(0x11339ee3896308facc717e,45,46),(0x16371e632a00ab54a1fa6,46,52),(0x14822b92820c6905207500,47,55),(0x2a2a8faa41ccfd8974d14,49,49),(0xd080022cec2776db3c5f6,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t4096 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4096

namespace W113Vega13.C08.N4100
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4100.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,5520,0x121001010001,[.raw 2 0x377ddfd 8 0x139020131020104]⟩,⟨2,16355,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x188be,0x112001010001,[.raw 2 0x35fddfd 10 0x1390201350203020106]⟩,⟨2,0x291a0,0x112001010011,[.raw 2 0x35fddf5 8 0x12e020135020304]⟩,⟨2,0x30748,0x110201010001,[.raw 2 0x35fddfd 12 0x13902240401350203020106]⟩,⟨2,75907,0x110201010011,[.raw 2 0x35fddf5 10 0x12e0224040135020304]⟩,⟨2,13828,0x20110101100,[.raw 2 0x3fd775f 10 0x137020304012e020c04]⟩,⟨2,60913,0x10210101100,[.raw 2 0x3df775f 12 0x137020304012d020c020106]⟩,⟨2,0x30adf,0x1200101111100,[.raw 2 0x1fdd55f 8 0x12f020204013402]⟩,⟨2,31608,0x211010000011,[.raw 2 0x3d77ff5 8 0x13402012f020204]⟩,⟨2,5765,0x1010210101110,[.raw 2 0x1df7757 8 0x131020104012d02]⟩,⟨2,69456,0x1200101111000,[.raw 2 0x1fdd57f 8 0x12f020134020204]⟩,⟨2,53890,0x1001010111012,[.raw 2 0x1f77577 28 0x41340a33462f052c032b201a1a1920140212020d6e03019117013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4100.length) := [(10823,0,0),(21750,0,1),(21827,0,2),(21879,0,3),(21613,0,4),(21861,0,5),(21566,0,6),(21978,0,7),(21846,0,8),(21878,0,9),(21730,0,10),(21621,0,11),(21363,0,12),(10923,1,1),(21774,1,2),(21742,1,3),(21745,1,4),(21782,1,5),(21834,1,6),(21795,1,7),(21775,1,8),(21780,1,9),(21777,1,10),(0x38555f,1,11),(21833,1,12),(3243,1,19),(0x2d9c4,1,27),(36644,1,42),(0x2056fe,1,44),(0xaa6bc,1,54),(0x87005,1,55),(10878,2,2),(21794,2,3),(21836,2,4),(21758,2,5),(21713,2,6),(21917,2,7),(21821,2,8),(21823,2,9),(21589,2,10),(21711,2,11),(21542,2,12),(10933,3,3),(21846,3,4),(21724,3,5),(21765,3,6),(21911,3,7),(21835,3,8),(21623,3,9),(21541,3,10),(21677,3,11),(21836,3,12),(0xe25ac,3,55),(10860,4,4),(21768,4,5),(21805,4,6),(21809,4,7),(21719,4,8),(21889,4,9),(21879,4,10),(21757,4,11),(21812,4,12),(0x338e4c,4,58),(10880,5,5),(21757,5,6),(21760,5,7),(21809,5,8),(21653,5,9),(21802,5,10),(21774,5,11),(21771,5,12),(11183,6,6),(21648,6,7),(21700,6,8),(21824,6,9),(21892,6,10),(21900,6,11),(22475,6,12),(28020,6,43),(0x11fbe7,6,47),(0x707bf,6,54),(10803,7,7),(21767,7,8),(21224,7,9),(21822,7,10),(21847,7,11),(22417,7,12),(10941,8,8),(21464,8,9),(21767,8,10),(21727,8,11),(21936,8,12),(10925,9,9),(22258,9,10),(22259,9,11),(22227,9,12),(10857,10,10),(21720,10,11),(21207,10,12),(10925,11,11),(21468,11,12),(10843,12,12),(0x12bf5a,12,32),(0x222dea,12,35),(0x236ea,12,54),(0xe8398,12,56),(0x39ad51,12,58),(0xbfa1d,13,35),(19184,14,43),(43100,14,46),(0x52085,15,58),(85705,16,35),(4476,17,43),(10048,19,43),(0xc2382,20,35),(51764,21,47),(20595,22,32),(10991,22,43),(67499,22,55),(0x10be3c,24,35),(0xbc521,24,58),(27087,25,32),(1151,25,43),(92797,25,46),(27168,25,47),(69499,25,57),(0xb22a2,29,58),(0x128e97,32,35),(0x2a075,32,51),(0x9f100,32,52),(0xc6799,32,53),(0x56240,32,54),(0xb97b4,32,58),(0xae09c,33,35),(77205,33,54),(0x234aa,33,58),(0x385b5,35,43),(0x3d5a3b,35,47),(0x3f3a0,35,51),(2132,43,45),(40217,43,51),(57529,43,53),(92752,43,58),(0xc620b,46,52),(0x22e185,46,54),(57366,46,58),(0x336f0,47,54),(0x186a7,47,56),(13786,50,51),(0x9c0bb,51,51),(0x1311e7,51,52),(0x12d8ce,51,54),(53543,51,55),(0x10f8fe,52,56),(0x77776,52,57),(0x9bf1f,53,55),(0xcfcab,53,56),(42295,54,54),(0xca8ab,54,55),(0x23f4c,54,56),(0x5a760,55,58),(0x30241,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(10205,![2,0,1,0,0,0,-1,-3,-1,-3,2,2,4]),(1862,![15,0,11,2,0,-3,-14,-29,-9,-30,25,17,40]),(197,![5,0,29,38,12,-29,-30,17,-32,34,-40,35,16]),(89943,![1,0,1,0,-1,0,-4,0,0,-1,1,0,-3]),(104,![13,0,9,0,-11,4,-40,-3,5,-10,6,1,-34]),(304,![1,0,-8,-24,11,-7,5,-29,-21,40,29,25,-20])]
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
theorem conclusion : AffineWireTree.Solves t4100 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4100

namespace W113Vega13.C08.N4102
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4102
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4102.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2c9ac,0x110201010011,[.raw 2 0x35fddf5 24 0x1963b062b012902ac240a213c1e781d03db0f0135020304]⟩,⟨2,0x262bd,0x211010000111,[.raw 2 0x3d77fd5 8 0x134020204012f02]⟩,⟨2,0x19253,0x1101201011011,[.raw 2 0x177dd75 12 0x12d020c0203020108013702]⟩,⟨2,82346,0x1101021010011,[.raw 2 0x177ddf5 14 0x1380134012f0201080137020304]⟩,⟨2,0x20747,0x110101001102,[.raw 2 0x35ddf5f 31 0x136020304193a0a353234232f032b0a1a1a1906180a140613061014017319]⟩,⟨2,0x296e6,0x110021001011,[.raw 2 0x35fdf75 27 0x13302053b053a0a371935012b041e021d0a180611060d14012817]⟩,⟨2,89928,0x120101010001,[.raw 2 0x37dddfd 10 0x139022404013a020304]⟩,⟨2,2386,0x1200101111000,[.raw 2 0x1fdd57f 8 0x12f020134020204]⟩,⟨2,19637,0x1021010101110,[.raw 2 0x1f77757 10 0x13a0203040139022404]⟩,⟨2,46392,0x1200101111100,[.raw 2 0x1fdd55f 8 0x12f020204013402]⟩,⟨2,14629,0x1001010111012,[.raw 2 0x1f77577 28 0x41340a33462f052c032b201a1a1920140212020d6e03019117013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4102.length) := [(1437,0,0),(1500,0,1),(2080,0,2),(1875,0,3),(2736,0,4),(1972,0,5),(2773,0,6),(2406,0,7),(1671,0,8),(2847,0,9),(2059,0,10),(1750,0,11),(2763,0,12),(2454,1,1),(3638,1,2),(2054,1,3),(1349,1,4),(2233,1,5),(2859,1,6),(1916,1,7),(3746,1,8),(1419,1,9),(2453,1,10),(2936,1,11),(2199,1,12),(0x30789,1,14),(0x7d8f60,1,35),(0x47b536,1,45),(0x330f23,1,51),(0x2655e5,1,52),(0x888c4,1,53),(0x27c766,1,54),(0xec8f2,1,57),(0x79bb04,1,59),(1964,2,2),(2075,2,3),(894,2,4),(1714,2,5),(3569,2,6),(2798,2,7),(2707,2,8),(2789,2,9),(2289,2,10),(1794,2,11),(2687,2,12),(0x46ea3,2,51),(1600,3,3),(2167,3,4),(2003,3,5),(2500,3,6),(2223,3,7),(2802,3,8),(2952,3,9),(2188,3,10),(2683,3,11),(2158,3,12),(0x103f86,3,47),(0x7142e,3,52),(0x729c33,3,59),(1807,4,4),(2271,4,5),(2355,4,6),(1620,4,7),(2064,4,8),(2599,4,9),(2093,4,10),(2554,4,11),(2289,4,12),(2167,5,5),(378,5,6),(2324,5,7),(2058,5,8),(555,5,9),(2993,5,10),(2558,5,11),(1193,5,12),(2090,6,6),(1735,6,7),(2887,6,8),(3818,6,9),(1342,6,10),(2701,6,11),(2468,6,12),(0x31af7b,6,52),(1850,7,7),(1635,7,8),(2019,7,9),(2573,7,10),(1068,7,11),(2933,7,12),(2221,8,8),(2050,8,9),(1684,8,10),(3239,8,11),(1022,8,12),(2256,9,9),(1436,9,10),(2495,9,11),(2736,9,12),(1513,10,10),(2223,10,11),(2738,10,12),(1818,11,11),(1553,11,12),(2187,12,12),(0xa38a5,12,59),(0x3b126,14,51),(10402,17,43),(0x537c3,17,51),(0x246be,19,59),(0x6f1a1,22,52),(92082,22,55),(0x21417,22,59),(4562,24,35),(0x3fb6e,24,54),(0x215e7,25,25),(68881,25,35),(0x192ed,25,45),(43444,25,52),(0x1dee6,25,55),(0x42373,25,57),(0x7c818,25,59),(17782,29,47),(6181,32,35),(17253,32,43),(0x1fdce,32,47),(0x99e09,32,51),(0x7c364,32,54),(0x76d28,35,35),(0x310e6,35,39),(25688,35,43),(0x160706,35,47),(0x46ae5,35,51),(66849,35,55),(12025,35,56),(0x1fe6a2,35,59),(82226,43,47),(0x1a18c,43,52),(6884,43,53),(45563,43,56),(55682,43,57),(11198,43,59),(0xb2113,44,54),(0x14b6c4,45,46),(0xdd9d4,45,51),(0x117234,45,59),(0xa4a84,46,51),(0x2b243a,46,53),(0x1ce52,47,47),(0x77bc3,47,54),(0x1fcbe,47,55),(0x1f610f,51,52),(0x757b5,51,54),(0x971d0,51,55),(0xbe5f4,51,59),(0x81951,52,54),(0x57730,52,56),(13063,53,55),(94556,53,59),(0xea492,54,55),(0xa3cb3,54,56),(57857,54,58),(0x2beea7,54,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(81,![12,-2,27,0,-11,-40,39,11,-11,39,-10,-17,28]),(1255,![17,10,5,-24,1,-8,-9,31,13,-30,-10,-40,-1]),(716,![2,-40,-28,25,19,-13,-34,21,-28,-1,12,-13,40]),(904,![7,-9,17,21,23,-13,-40,-4,-2,-27,-6,19,-4]),(17380,![1,-2,0,-2,0,2,-2,2,-4,-1,1,-2,1]),(549,![13,-23,-4,-19,-2,21,-20,17,-40,-9,14,-23,10]),(300,![21,-40,-31,-1,34,-11,11,-16,-6,28,-20,5,-15]),(1438,![13,30,-11,-30,27,-15,10,-29,-15,-14,13,14,40])]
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
theorem conclusion : AffineWireTree.Solves t4102 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4102

namespace W113Vega13.C08.N4107
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4107.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x1348519017e5ac4d9ce2574,0x11012000011,[.raw 2 0x3d77ff5 8 0x13f02012f020204]⟩,⟨2,0xc3b7aaaf83d136dc677cd8,0x11010200111,[.raw 2 0x3d77fd5 34 0x193f03903b02de3a01fa34132b092a7d2704a6236e21321d1e165a1506a019012f02]⟩,⟨2,0x107d8da6abaa50f33e58544,0x110201000101,[.raw 2 0x35fdfdd 25 0x136020f3f0a3d19342d2f052c012b052710180c1450013215]⟩,⟨2,0x54afe5d51f79017b6f6718,0x1100102111100,[.raw 2 0x17df55f 8 0x12f020204013f02]⟩,⟨2,0x3085d5b9d244b4991fbc10,0x1110020001111,[.raw 2 0x15fff55 10 0x13202013d0137012c06]⟩,⟨2,0xab5d6ffb0b51d53f7c7fa0,0x11011000012,[.raw 2 0x3d75ff7 31 0x13f02193b1e3605352332232f042b142208160214081314110e101401501b]⟩,⟨2,0x146b94f348afc6b80af6ac,0x121001010001,[.raw 2 0x377ddfd 8 0x139020127020c04]⟩,⟨2,0x2e825c18388ef6f8445be8,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x312a4c1a7bcd78e705c5c4,0x1121001010001,[.raw 2 0x177ddfd 8 0x139020c04012702]⟩,⟨2,0x2fef5ab384da2706525f1c,0x1121001010011,[.raw 2 0x177ddf5 10 0x12e020c040137020304]⟩,⟨2,0x1ea119f043db96b1f600f0,0x112001010011,[.raw 2 0x35fddf5 8 0x12e020135020304]⟩,⟨2,0x1163fb145259f4df09b280,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x3882a03c50f40f4431916c,0x1101201010011,[.raw 2 0x177ddf5 12 0x12d020c0201060137020304]⟩,⟨2,0x3c563d837c94de8ddbe70c,0x110021001011,[.raw 2 0x35fdf75 29 0x133022d3d193a2d3728350a34032b061e0a1d14181c110e10060d6e19]⟩,⟨2,0x4b94aa8bb0dd65268089e8,0x110101001102,[.raw 2 0x35ddf5f 31 0x136020304193a0a353234232f032b0a1a1a1906180a140613061014017319]⟩,⟨2,0x39100d5a53fc1b5a6a8044,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x1154b7ff60c46cc5f71a59c,0x120101010001,[.raw 2 0x37dddfd 10 0x139022404013a020304]⟩,⟨2,0x27081c9a8f7d43d467bf8c,0x101201010011,[.raw 2 0x377ddf5 8 0x12d020104013102]⟩,⟨2,0x44dc2ee7bffda2b4fe724c,0x1100100111102,[.raw 2 0x17df55f 31 0x193b1e3605352332232f042b142208160214081314110e101401501b013f02]⟩,⟨2,0x2e559ccc93bd0e3d1cb0e0,0x1200101111000,[.raw 2 0x1fdd57f 8 0x12f020134020204]⟩,⟨2,0xd7b8a66aa7690ecd8a1a2c,0x1101021010001,[.raw 2 0x177ddfd 10 0x1380134012f06012702]⟩,⟨2,0x88b65c529d397acf37a9b0,0x1001010110012,[.raw 2 0x1f775f7 31 0x193a0a353234232f032b0a1a1a1906180a1406130610140173190136020304]⟩,⟨2,0x39261e2cb46f863dfe8b48,0x1001210111010,[.raw 2 0x1f77577 25 0xf3f0a3d19342d2f052c012b052710180c1450013215013602]⟩,⟨2,0xddb77f103e45319c46584,0x1001021010011,[.raw 2 0x1f7ddf5 33 0x13d0201fa3b193764367d346433192f022b012a012864233c204610460f03db1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4107.length) := [(0x7ed7522f3d6f10824915918,1,17),(0xac3b3fddaaec8573f0d0f8,1,32),(0x5049e403f72a8da3317160,1,33),(0x1eec436cdfb689c739e28a,14,43),(0x1ade13ed1260d89adf493e4,14,52),(0x30fd7811aa98dfeb0c1340c,14,62),(0x1f9b934ac92346ca2eebb6,15,43),(0x21789fd2d401cbd6ef76d8,16,43),(0x760fafab75b5b47c0f6418,16,54),(0x165feecb5812667de2b6970,16,62),(0x22f8446f46e8d78d85096d0,17,17),(0xfc3f685d39c5b3fc03b68,17,43),(0xd98eca5aaeb95fbf1f48b0,17,47),(0x2e613ae8c99925dcad81cc0,17,52),(0x1ac20fd2cd9a9a6207104e8,18,35),(0x1a6bb4065ba0be78380192,18,43),(0x28db125d990f173f97941b0,18,61),(0x11efdd10ea80cae7011fb90,19,35),(0xa495200c560a14909af518,19,61),(0xaecbe56966461755aaf6f8,20,54),(0x12907d4f420207e86f7615c,20,55),(0x18f20abae067f6e45ebe9f4,22,47),(0xf86dd06231928657df85a0,22,50),(0x9d68fc2c3151e234ebcd0,22,53),(0x1e01c86a0517e85b7a2fe4,22,55),(0xb75ccb2af65cbc19417430,25,52),(0x136cae182a72db1b2c60850,25,57),(0x1ef434f812529e297b61c14,25,63),(0xdbbbae1524cbd4d85b121c,27,52),(0x959917cae296084b0cc6cc,28,47),(0x1022840b8ce6a04bcbfd704,28,51),(0x532cbbb4f2721e89824b1c,29,47),(0x1163728cc6561038ac6a38,29,51),(0x3629aed8193a53b9ae1ab58,29,61),(0x48aa4b2ffb4cb4e905e208c,30,52),(0x329a3c653bbdd3fa8da4e5c,31,52),(0xb30f179e0344d63b8a52d8,32,36),(0x3df076c7b095f269209eba4,32,47),(0xd545f0796fe1c5ba034f9c,32,51),(0x4883e9aac1998e7ce4e477c,32,54),(0x339f6a3bd44e16b29718c8,33,33),(0x2329d7f06fcc75c53f9c1c8,33,54),(0x12dc88903e07f978148984,35,40),(0x5290b4ba549ef93c39f000,35,42),(0x6fd7cead75f5bf8a9d5930,35,43),(0x4815e4e1026b1d2433d754,38,47),(0xd05e599e4e6317128bcb6,38,51),(0x95063c5adcf456748741e,38,52),(0x17bc0ab6075ccaa0e13a3a,38,59),(0x23b67c32ca96638e454ba2,42,58),(0x7953f45841b9f758d491c,42,62),(0x12364c37a8257f32e7458,43,43),(0x46ec72ef34dd303cefcdbf,43,47),(0x12da645deaf32d66eeda0b,43,50),(0x2aeb494873cb1d7d0eec10,43,52),(0xc5bef535af676e811b993,43,53),(0xd22bf3aa3899b1edaf808f,43,57),(0x1ef88a02c72a544ecccd6e,43,58),(0x39c7bc05369437ad15dc596,45,45),(0x42fa2352bbaf5c6f3238c18,45,46),(0x326d45c81506cdb07e3b52c,51,57),(0xd9b6cfb7c8154f35fdba22,51,59),(0x67c6a3c6e2cf5f045bb464,52,59),(0x3b0ffa9131ca2fa71b9ca8,53,58),(0x201c8e8d492eac9f2142756,53,63),(0xb1e877bc599b86154f9bd8,55,55),(0xb3f1ac24a4e755b88a77ba,55,63),(0x24d11d540f41e7d3850582c,57,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t4107 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4107

namespace W113Vega13.C08.N4108
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4108.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x31dd03636e57e3c9c3437130,0x1021011000011,[.raw 2 0x1f75ff5 19 0x13c020f3f1434012b1020081402110210280f]⟩,⟨2,0x6daa201e21527611905b4f8c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13c02013f02]⟩,⟨2,0xb4397a6891920da6df5ca4e4,0x1101201011011,[.raw 2 0x177dd75 12 0x12d020c0203020108013702]⟩,⟨2,0xf71f3e9fc92a5cec7b115fb4,0x120100111100,[.raw 2 0x37df55f 19 0xf3f1434012b1020081402110210280f013c02]⟩,⟨2,0x5f65f4fc4c8035242dc72d38,0x2100100111100,[.raw 2 0x37df55f 6 0x13f02013c02]⟩,⟨2,0x6adb99b2a6b66f8a4072d420,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13f02013002]⟩,⟨2,0x1c564730cc64edb3bf867a424,0x110201010001,[.raw 2 0x35fddfd 12 0x139022404013b020c020106]⟩,⟨2,0x9bd5939d24efd80170784dc,0x110201010011,[.raw 2 0x35fddf5 10 0x12e0224040135020304]⟩,⟨2,0x9e5926283382076ee9300920,0x112001010011,[.raw 2 0x35fddf5 8 0x12e020135020304]⟩,⟨2,0x2a36c726b8f097ef9b3588f4,0x1110021010001,[.raw 2 0x15fddfd 16 0x13d013901370132012f0a013b020104]⟩,⟨2,0x27adc763530ee06d6b774730,0x11011020011,[.raw 2 0x3d75ff5 10 0x13d0139012706013f02]⟩,⟨2,0x139c1f438ba565f0062233920,0x211011000011,[.raw 2 0x3d75ff5 6 0x13002013f02]⟩,⟨2,0x1a671813664b8aaa8df6c554,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x15fd8b0225bb316c175f1280,0x1121001010011,[.raw 2 0x177ddf5 10 0x12e020c040137020304]⟩,⟨2,0xaa8fa7e094d2cf591b0d1efc,0x211010000111,[.raw 2 0x3d77fd5 8 0x134020204012f02]⟩,⟨2,0x12b50a480431f614f042e42a4,0x11010200111,[.raw 2 0x3d77fd5 39 0x7843b05ee3a193604d8342a2b112a02ac2709b02301e621781d3c1601f01532010e881b012f02]⟩,⟨2,0x1772a71c13ca1273cdbdafb4,0x1110020001111,[.raw 2 0x15fff55 10 0x13202013d0137012c06]⟩,⟨2,0x90ff22d2fbccf630b000e328,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x1031077bd4a774c8de25054c,0x110101000102,[.raw 2 0x35ddfdf 29 0x13602053e2d340a332d2f052c022b161a12190218161402123c036419]⟩,⟨2,0x1e95421a26d41148e4bc3eb4c,0x110101001102,[.raw 2 0x35ddf5f 24 0x13602030401963f019634062b01290a1a78193c1402c50f]⟩,⟨2,0xf24fc23130727d4f8da53420,0x120101010001,[.raw 2 0x37dddfd 10 0x139022404013a020304]⟩,⟨2,0x15866c3ae880aa3c6950ddd0,0x1021010101110,[.raw 2 0x1f77757 10 0x13a0203040139022404]⟩,⟨2,0x1ff6714055cbf3f85e470b74,0x110021001011,[.raw 2 0x35fdf75 25 0x133020f3f053a05380a370535041d021b04190818020d1e15]⟩,⟨2,0x7d4a381ccd06f422a3e5f9e8,0x10210101100,[.raw 2 0x3df775f 12 0x137020304012d020c020106]⟩,⟨2,0x109c6b9f824c94a37ae20138,0x1100100121100,[.raw 2 0x17df75f 10 0x13f02013d0139012706]⟩,⟨2,0x550c4e0c0af20af929235a74,0x1200100111110,[.raw 2 0x1fdf557 12 0x13f02010401390135013306]⟩,⟨2,0x49d08b24e606a8b221ec2380,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0xde4a5f8cd925526abc8b2e04,0x1001010111012,[.raw 2 0x1f77577 29 0x53e2d340a332d2f052c022b161a12190218161402123c036419013602]⟩,⟨2,0x6df51a363afc9a23b4a3d164,0x1001021010011,[.raw 2 0x1f7ddf5 42 0x13d0202933f0bc33b02933703f43605ee3405ee33092b092a0a2803f42303862003861003860f179f1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4108.length) := [(0x1b25694dc7ecc8af080bc4928,1,17),(0x19de26a1424d559e3f3659ef8,1,30),(0x58bef1ebd925d0ec07b08174,1,38),(0x2fcb17e2fb115c63d40249500,13,54),(0x2916ce186fef54488d8840a64,14,52),(0x839e72a921455c3939b08240,14,62),(0xab7967925833cd8be14bc7d4,16,62),(0x7c6b6bf4ba5aa9907dbeb670,17,45),(0x2f2dd7ed5f170346cb294a750,17,47),(0x1081c98679ab407f4e0f1e108,18,61),(0x11a53e307d82090dcd81fea58,19,35),(0x1f3b5794679f31574a61f9aac,19,46),(0x2aea35c6cf14ea420cdcf69f4,19,57),(0x34020a51e3360676acdc84240,19,61),(0x1d63bb59d3652788667789de4,20,51),(0x31c33aeb364c5201fca73a1fc,22,51),(0x1ebc90d902791b9ff54936c8,22,55),(0x224b133f6db85245c06e9fc2,24,43),(0x462e477cf66158eb37411278,24,59),(0x5f54d516f1aca378bf084f638,25,35),(0x1c6ea887d1b4f4b49fec96290,25,57),(0x11766acd0428bc5816bc7eb84,26,52),(0xba8391005896f16afa7e9800,28,51),(0x2cc7d09b59f597909ba47a2ac,29,51),(0x2cf3185f50b2f9e5666acd3c,29,54),(0x29b1de17b3982707bbbb9c3fc,29,59),(0x3f174abadabb09461e8f5abd8,29,61),(0xe723547a2ad4d524912f2eac,30,51),(0x422ae8c6891e4973697277f90,30,52),(0x380f0405fb125bf374236d660,31,52),(0x4f01da7f20cd953e7d20670c0,32,36),(0x5534278f0c2cab808d2cf8f1c,32,47),(0x8b0e53da10f42ebfa0c1c6e4,32,51),(0x38a4b45efd6c54e180e801f50,32,54),(0x1bbeb93b7846b7c06d0d49e28,32,59),(0x972d75e00776b00c7a499ec0,33,51),(0x98a124fb2bdd0f2b503de0a1c,33,54),(0x3aa226aea99963f99e6a6c88,35,41),(0xe4b6a03a732ac81047697f06,35,43),(0x3c9f6bbdf81c90e127ccfe0,38,43),(0xf682d13cdeb0e7b7207bf332,38,51),(0x28add6cbdb8410df37aedc9c,38,54),(0xa7f7fb9de9bc27154ec53c16,38,59),(0x603c316459a71db3d3abb00,43,43),(0xfa034c9aa5d08080147440e4,43,47),(0x59d844bee2257fb71c0136c4,43,49),(0x14befcb7b9f49b597ffec4f5,43,50),(0xe72d57b5486215aafaf244ff,43,51),(0xbd65447da4861718143363b1,43,52),(0x4bb37164351dc17b41fae94d,43,53),(0xbf9ac954d54b9ac6190e4732,43,57),(0x43dd3bf51162616c44a5a3192,45,45),(0x6219823441b7809fa728db482,45,46),(0x6745bf668aa220dd0e6ffa02a,50,62),(0x50d6da26102d46e44b5eaced8,51,52),(0x10af72d3bfa632f91223ed616,52,56),(0x6d5f019d8d0f3e639483e6034,54,58),(0xf0dd615cd4fe95abb27f0b62,54,61),(0x445d9a239a13fdecf6358ead4,55,55),(0x15361bc7a9d62477f801be12e,56,60),(0x6b39097cfa2236c93328d6a54,60,60),(0x35a65876b0bde322918c91e5a,62,63),(0x98aded140f05a450416076fd2,63,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4108 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4108

namespace W113Vega13.C08.N4109
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4109
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4109.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x404dc,0x1210010001111,[.raw 2 0x1df7f55 10 0x13202013e012f012e06]⟩,⟨2,53681,0x211010000111,[.raw 2 0x3d77fd5 10 0x13e0132012e06012f02]⟩,⟨2,9153,0x110201010011,[.raw 2 0x35fddf5 10 0x12e022404013b020c04]⟩,⟨2,60682,0x112001010011,[.raw 2 0x35fddf5 8 0x12e02013b020c04]⟩,⟨2,19221,0x1101201010011,[.raw 2 0x177ddf5 12 0x12d020c0201060137020304]⟩,⟨2,0x1b286,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,56539,0x1121001010011,[.raw 2 0x177ddf5 10 0x12e020c040137020304]⟩,⟨2,99284,0x1011011000012,[.raw 2 0x1d75ff7 29 0x13c020f3b0a36053405320a2f012b0a230a2202210411021014011419]⟩,⟨2,8414,0x110021001011,[.raw 2 0x35fdf75 32 0x13302233e3c3d233a19372335022b04210a1d0e18041314110610120f01821b]⟩,⟨2,89596,0x120101010001,[.raw 2 0x37dddfd 10 0x139022404013a020304]⟩,⟨2,62179,0x110101001112,[.raw 2 0x35ddf57 34 0x1360203020106643c0196357d347d2f0b2b012801fa230a1932180a160a0d02ac17]⟩,⟨2,0x28ae1,0x1001010111002,[.raw 2 0x1f7757f 31 0x373c1e3b32340f3305324b2f042b3c231c1810160811140364190136020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4109.length) := [(1787,0,0),(3566,0,1),(3480,0,2),(3516,0,3),(3282,0,4),(3769,0,5),(3511,0,6),(3966,0,7),(3791,0,8),(3232,0,9),(3831,0,10),(3609,0,11),(4313,0,12),(1859,1,1),(3661,1,2),(3673,1,3),(3490,1,4),(3668,1,5),(3647,1,6),(3666,1,7),(3670,1,8),(3688,1,9),(3639,1,10),(3657,1,11),(3673,1,12),(0x9c8fd,1,13),(0x2a9484,1,14),(0x1fdaaa,1,29),(0x24897,1,43),(0x8b88d,1,46),(0x8e83eb,1,47),(0x123583,1,52),(0x1e5bd1,1,55),(0x10365b,1,57),(0x5ac20d,1,58),(0x1839cb,1,61),(0x3be25a,1,62),(2041,2,2),(3964,2,3),(4086,2,4),(3425,2,5),(3891,2,6),(3296,2,7),(3369,2,8),(4242,2,9),(3481,2,10),(3977,2,11),(2903,2,12),(2030,3,3),(4044,3,4),(3651,3,5),(3821,3,6),(3326,3,7),(3107,3,8),(4200,3,9),(3605,3,10),(3847,3,11),(3139,3,12),(0x5a760d,3,47),(0x3a8faf,3,51),(0x7e301,3,52),(0x6069c4,3,55),(0x74019f,3,61),(2063,4,4),(3529,4,5),(4073,4,6),(3276,4,7),(3307,4,8),(4252,4,9),(3733,4,10),(4025,4,11),(2933,4,12),(1947,5,5),(3452,5,6),(3757,5,7),(3424,5,8),(3459,5,9),(3720,5,10),(3438,5,11),(4036,5,12),(2014,6,6),(3199,6,7),(3578,6,8),(4241,6,9),(3554,6,10),(3764,6,11),(2676,6,12),(0x18bff4,6,52),(2021,7,7),(3809,7,8),(3000,7,9),(3601,7,10),(3409,7,11),(4493,7,12),(2259,8,8),(3187,8,9),(3506,8,10),(3400,8,11),(3696,8,12),(2369,9,9),(3579,9,10),(4047,9,11),(2301,9,12),(1825,10,10),(3482,10,11),(3692,10,12),(1958,11,11),(3158,11,12),(2813,12,12),(0x35ae80,12,61),(3899,13,43),(32581,14,47),(0x57bc2,16,51),(0x11811c,20,35),(376,24,43),(41003,24,51),(35866,25,43),(20086,32,43),(0x2349b,32,51),(16185,32,52),(0xaece3,32,54),(0x9ebab,35,39),(61797,35,43),(0x3daf4,35,46),(0x5eab07,35,47),(0x192f6c,35,52),(0x57c13,35,55),(0x27dcac,35,57),(0x1d607b,35,58),(0x46caa,35,60),(0x2aaffd,35,61),(1767,38,43),(4479,43,46),(61482,43,47),(0x2924e,43,52),(23264,43,58),(22660,43,61),(19561,43,62),(0x12ab13,44,52),(0xa52f9,45,46),(0x1b7cf,45,61),(0xda1c7,46,47),(0x106053,46,54),(0x1ebb0c,47,54),(0x16f19a,47,59),(0x5480f,47,60),(0xbca72,50,50),(0x625cf,50,51),(0xad487,50,58),(0x25e94,50,60),(0x8a43d,51,52),(0xcd3d4,51,55),(0x1f40f2,51,58),(40600,51,59),(0x1c8cca,52,54),(0xc39ed,52,59),(0x18a02e,52,60),(0x2175bf,54,55),(0x1db9e,54,58),(0x2fc526,54,61),(0x2ac1cd,58,62),(0x3b9ed,59,61),(0x116178,60,61),(0xcf0b5,60,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(42193,![1,0,-3,-2,-2,1,-2,2,1,-3,1,-2,4]),(542,![14,0,-26,-18,-22,12,-17,18,13,-34,6,-21,40]),(66520,![1,0,2,0,1,-4,-1,-1,1,0,1,2,4]),(700,![1,0,2,19,6,17,-9,2,-40,5,7,2,21]),(2476,![11,0,0,-9,-11,-5,-22,21,5,-26,-8,6,40]),(10009,![1,0,3,-1,0,-2,0,-4,0,-1,4,2,1])]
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
theorem conclusion : AffineWireTree.Solves t4109 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4109

namespace W113Vega13.C08.N4110
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4110.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x47d45f637b47f020f87d40,0x1021011000011,[.raw 2 0x1f75ff5 23 0x13c021e3d192e012b0c20021d021a0a180a10020f3c13]⟩,⟨2,0x330fa5ae16073a3bd8efa4,0x110021001011,[.raw 2 0x35fdf75 31 0x13302053a053828372d35022b021e041d0219141812110410100d46015f1b]⟩,⟨2,0x49c238e2033981dd850f30,0x120100111100,[.raw 2 0x37df55f 23 0x1e3d192e012b0c20021d021a0a180a10020f3c13013c02]⟩,⟨2,0x100ea8494b9033ee99af30,0x112001010001,[.raw 2 0x35fddfd 10 0x1390201350203020106]⟩,⟨2,0x140ba51e047e561436b2b0,0x110201010011,[.raw 2 0x35fddf5 10 0x12e0224040135020304]⟩,⟨2,0x19255d96cf1bb5f8d49ec,0x112001010011,[.raw 2 0x35fddf5 8 0x12e020135020304]⟩,⟨2,0x12ab64d83b02f792d4d574,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x103070a4a2f2cad426d024,0x1001010111012,[.raw 2 0x1f77577 25 0x53c14340533192f052c012b0c1a06190a1414032d15013602]⟩,⟨2,0x7e7c0ed4ee809929f2390,0x211010000111,[.raw 2 0x3d77fd5 8 0x134020204012f02]⟩,⟨2,0x6bc597f5eaee5c0bcd17c,0x11010200111,[.raw 2 0x3d77fd5 28 0x373d463b373a37340f2e052b101e0a1d0a1a2c153c0101a517012f02]⟩,⟨2,0x1118e9f8d58281d0760dd4,0x1001120110100,[.raw 2 0x1f5f5df 31 0x53a053828372d35022b021e041d0219141812110410100d46015f1b013302]⟩,⟨2,0x2ae2e3696d8bc82fc3ca8,0x111020000011,[.raw 2 0x357fff5 10 0x134020138012f012706]⟩,⟨2,0x5242b844cb7915501fcd4,0x1001210101110,[.raw 2 0x1f77757 12 0x13502030201060139022404]⟩,⟨2,0x92ed29fa8405d727b5af4,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x7107f82ad56ec0c6068e4,0x1020110101110,[.raw 2 0x1fd7757 8 0x131020104013902]⟩,⟨2,0x9f8d72e519dda3fbdca48,0x110101000102,[.raw 2 0x35ddfdf 25 0x13602053c14340533192f052c012b0c1a06190a1414032d15]⟩,⟨2,0x25d4ec7e9ff1e50187fa54,0x1001010210011,[.raw 2 0x1f77df5 31 0x193a0a353234232f032b0a1a1a1906180a140613061014017319013d020604]⟩,⟨2,0x3f0ee0ae91ee39199ecac8,0x110101001102,[.raw 2 0x35ddf5f 31 0x136020304193a0a353234232f032b0a1a1a1906180a140613061014017319]⟩,⟨2,0xd87d731c9255890b1e5d4,0x120101010001,[.raw 2 0x37dddfd 10 0x139022404013a020304]⟩,⟨2,0x9bc74cd6b559ca5cfe2d8,0x1021010101110,[.raw 2 0x1f77757 10 0x13a0203040139022404]⟩,⟨2,0x1cdf3513d7660a892cb1c,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩,⟨2,0x1b6c7e4339a135c896740,0x100100111102,[.raw 2 0x37df55f 33 0x693d01823b1e3605355f32232f0d2b1e231c1e1e132411320b780101e11b013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4110.length) := [(0x112b13678e4d85d15d54af0,1,30),(0xb085c5f5f8698ed87c8a88,1,32),(0x116fb764111e1d41ba22bc,1,38),(0xf958bbf39fed05e7b9948,1,41),(0x1f7b662648ad6df5a7fa64,1,42),(0x7fe78a694c478fe0ad9788,13,45),(0x135a195fd6ce8c1dbb62e8,13,51),(0x6d9ff1a8628ee563ee41c,13,52),(0x4c42b3ad81ba53555ea0a4,14,45),(0xb50118d5edaa2f1b76b9fc,14,60),(0x2c3c558671afa26b4b458,15,43),(0xb69bf9077f5defcb05636,16,43),(0x94f760ea11c8378c9ea0,17,29),(0x2ecd0d20f0df9613c3b18,17,43),(0xa468bf5e1a28eb6811d98,18,58),(0x28d39d8dc518195f5fbcc,19,47),(0x13fd29643a48a682028858,19,56),(0x93f48987c29902e89437f8,20,53),(0x14a9d378e56fc88abf9f0c,20,59),(0xe6752acbf0cce072726d8,21,53),(0x1b8ddff0f5217b47e90860,21,55),(0xc3b176998c3565ca18250,22,24),(0x2e1aa02feafec6e214478,22,51),(0x10f2b08d78c8aa7f113954,22,60),(0x4d8ec2b12a2f16ded28ca,24,43),(0xfb01a2a001135444446c8,25,25),(0x92d7405765e8052a995d98,25,35),(0x3101a544db911fa540170,25,44),(0x2cc91ce13da7eafbfc688,25,45),(0x41440313fba083cbcb1b28,25,52),(0x2baea5d4c9d6b0a2c328bc,25,61),(0x75cf38e318efdc8edac044,26,47),(0x8b77220f82de57ddf501d4,26,52),(0x3bb367d306deb719c89e40,29,45),(0x4b1bce4e9666a22422ef10,29,51),(0x242dfdfb63933d44d6c02c,29,56),(0x1b1b0c2992300f46420ced4,30,61),(0x6dc8ddbb48d2f8b09577c,32,43),(0x3fa9cc45328622e51af0fc,32,47),(0x7464d3c3afb6917d8ba048,33,45),(0x55051624b4f0888bcd7a0,33,52),(0x876be701b05891e3c7e1b0,33,54),(0x306b7d1d976fe6880c0038,33,61),(0xf61236dd3844040db0856,34,43),(0x174548ba30c447f0b588ee,35,43),(0x13f744a9dc66492d432f08,38,47),(0x114eded39a911a804d2a0a,38,51),(0x13c213acaf72ab95ca5334,38,59),(0x28f78f44b922d27c54efd8,38,61),(0x46a724b2755254a5b7e4a,40,60),(0x4e5d0afc6ba04ade3d29c,41,47),(0x198cb7f92fc17d0e6fa1c,42,56),(0x100577dc3c692677d9328,43,43),(0x1f544ec7bf90eb7d5b7dc0,43,44),(0x83f2a3d919fb67eed395,43,52),(0x139453893a68b6626760e3,43,55),(0x5bc1e7b3be135a0644a99,43,58),(0x60b12ab70ec177e820061,43,61),(0x235e9e5337b5003f44b8cc,47,58),(0x19894b8ba58f793809a17fc,50,50),(0x4015e5df48bec93cc348f8,51,52),(0x75c5f49cc7261c5b57d654,51,57),(0x6d972b23b171465ec16a4,51,58),(0x445d53f0d30e952eb72c72,52,60),(0x56a405d30bccaf0d8482ea,53,56),(0x2b9ffa1579d356942d55c4,53,60),(0xa3778ce66f13cf2c61be00,54,55),(0x1c59f518eac9ea751afe12,55,59),(0xa00301778cd5ce4b402994,56,61),(0x1b9ee117d1c07a88672396,60,60)]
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
theorem conclusion : AffineWireTree.Solves t4110 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4110

namespace W113Vega13.C08.N4111
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4111.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x7e10c2cd8e15133ef9f8c0,0x120101010001,[.raw 2 0x37dddfd 10 0x139022404013a020304]⟩,⟨2,0x19e7478a636ab89237d551c,0x200100111100,[.raw 2 0x3fdf55f 8 0x13c020130020c04]⟩,⟨2,0x37dd3c92d9bb2387d5359a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x13c020c04013002]⟩,⟨2,0x8ceb02abc816377a327f6e,0x110201010001,[.raw 2 0x35fddfd 12 0x139022404013b020c020106]⟩,⟨2,0x4f672639cb6804c616f88c,0x112001010001,[.raw 2 0x35fddfd 10 0x13902013b020c020106]⟩,⟨2,0x5e3a0f2c6592f93f3af1c2,0x110201010011,[.raw 2 0x35fddf5 10 0x12e022404013b020c04]⟩,⟨2,0xa34f90fa7a89e5f46e5a8c,0x112001010011,[.raw 2 0x35fddf5 8 0x12e02013b020c04]⟩,⟨2,0x158f41f66a2cd37a0453bc,0x110021011001,[.raw 2 0x35fdd7d 13 0x1933012b012619070135020104]⟩,⟨2,0x29a28cdaae7bd218119598,0x1101201010011,[.raw 2 0x177ddf5 12 0x12d020c0201060137020304]⟩,⟨2,0x7b23ef0fed8ec0ddf17bae,0x10210101100,[.raw 2 0x3df775f 12 0x137020304012d020c020106]⟩,⟨2,0x2e457f9ca26b792f183e38,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x847ec7f51b7d1f4270fe6,0x1010210101110,[.raw 2 0x1df7757 8 0x131020104012d02]⟩,⟨2,0xa33f867aba5739ebafc04,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x55c85936bc0f664f7702a0,0x211010000111,[.raw 2 0x3d77fd5 34 0x3a93c02f73b03903a06b934102b012601a021141b0a1a0a1602c00e09e217012f02]⟩,⟨2,0x7dfee6e101e1ca608ac178,0x11010200111,[.raw 2 0x3d77fd5 31 0x283c233b143a05362d340f2e022b1e270a23061d061622150a016e1b012f02]⟩,⟨2,0xb32c51a7a9bc02eff1716c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x130020c04013c02]⟩,⟨2,0x79a8b0d6712c56a765c970,0x1001210101110,[.raw 2 0x1f77757 12 0x13b020c0201060139022404]⟩,⟨2,0x20ef29d1531912b112ac2a,0x1012010101110,[.raw 2 0x1df7757 8 0x13a020304012d02]⟩,⟨2,0x6bdee30d0f1913f2defd12,0x110101000102,[.raw 2 0x35ddfdf 28 0x1360241340a33462f052c032b201a1a1920140212020d6e03019117]⟩,⟨2,0xdbe5305cfa896b6c8cbb9c,0x110101001102,[.raw 2 0x35ddf5f 31 0x136020304193a0a353234232f032b0a1a1a1906180a140613061014017319]⟩,⟨2,0x270240c76063300eb68a14,0x100101211001,[.raw 2 0x37ddd7d 27 0x233b0f362333232f022b0a271423022106200c1306124617013a02]⟩,⟨2,0x23448db58583f1273689f2,0x110021001011,[.raw 2 0x35fdf75 32 0x13302283c283a323832374135022b1e241e1d14192e1814111810100d01cd1b]⟩,⟨2,0x14005f7817ddf88eb5bad6,0x1001010111012,[.raw 2 0x1f77577 28 0x41340a33462f052c032b201a1a1920140212020d6e03019117013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4111.length) := [(0x6dff009d3a013c4c2ff354,1,19),(0x3d9d3da935ba6e2146f71fc,1,30),(0x40c4d5bfd507ab7394ca8c,1,32),(0x1110c38103fcff68a54cf58,12,14),(0x90de2894fcf4835eace9c80,12,56),(0x25872091f586d0007d4a9f6,13,51),(0x9de83d07176474dffecc4,14,29),(0x38e9601d0171e4cbb3890a,14,54),(0x302ce4afb5d28f8e3780fd8,17,47),(0x947f6344b95b3a4a7fe3e2,18,56),(0x13def3d59bd0795b5f595cc,19,46),(0x1b304b88ce794392d47a4ec,20,56),(0x18a9e8a4e6a6518249d6a2,20,59),(0x33c6290aab614ecaf54657a,22,51),(0xbc298955f6b4a933fbf6ce,22,55),(0x59c4566d8d0cf3b0163148,22,60),(0xc117d719171e18f8dc73e0,24,47),(0x1a96ef0f0c340473a528ba6,24,59),(0x826ca5f3d5629e4e7c40c4,25,25),(0x14bc8358b8bb2649e8f4bcc,25,57),(0x1354f5ca61b562f4ba9f4d8,25,59),(0x89552dbb521d830b6796fa,25,60),(0x3aba0458385f5c787c4936,26,47),(0x17075e232a0d90688fa0172,27,51),(0x83b4e7a5adb639fa1b6904,28,51),(0x1c95391e254156ea4461c70,29,45),(0x122e0e8a0da45d469fd2866,29,51),(0x10f3d03caa82a44a864cb7c,29,56),(0x6bc4f0c689988b6a306268,30,35),(0x109608b42c9597735c7c34e,30,51),(0x20cad060ba1fb17b98a7ce,31,51),(0x17d2aa601024c9233252088,32,35),(0x5875cb6585db030b2a8f578,32,36),(0x30c1c2e6bf38a0d2be66380,32,47),(0x39eb4223880f8e590d96354,32,54),(0x4395d1cabc67e4424ec33fc,32,59),(0xd601e4a4abeae7fffc79ae,32,60),(0x541b66708c42200d0e8958,33,47),(0xf423e31b367376a7839634,33,50),(0x5184313e008dfa45fa5786,33,51),(0x1be165059b55874a72b2088,33,52),(0x468cd0bbf4d3daedbd7ff90,33,54),(0x1b30c22fce0a8e846cf2c34,35,35),(0xbcdb94c2b864a6a131982c,35,43),(0x7adccd45724a1f52142eca,35,55),(0x83168e7d6da8ea41363c406,35,60),(0xa7df834c00a1c44975b3c7,38,51),(0x9808e364f420ea6b021ee,38,54),(0x87ef2b79b9b845d58d30ed,39,60),(0x2591c440d3119afbcd1c1,43,43),(0xbd347bd225622578b1c33e,43,47),(0x8a985e81e58ce2bf0202c2,43,51),(0x1b1456f3755ef711f8d6ca,43,52),(0x3e04266f500dd78f8c4785,43,55),(0x26285a4b2b030231bc821b,43,56),(0x4fcf72c8cea090ac6c4984,43,57),(0x192c39524122f0c22b6686,43,60),(0xc9e5f548bec0e8cabbd07,45,56),(0x176cc6ebfd264ef3835dcb2,45,57),(0x8db58eb64c6bddc7a1b09,46,52),(0x1ae0eb8f1d6250bb9a4082a,50,50),(0x9085323521aa53f9e4ebc,51,52),(0x385e0d3d17e83a187a9a382,52,56),(0x459a8b058280d073db14413,53,56),(0xb76b17323ac3d0777ffd48,53,57),(0x3646d1e3a46db345100e30b,54,58),(0x1b52a6b31a3c635e73c33e5,55,55),(0x14446f3c553a7401b665a17,55,59),(0x2c9b104c4feb53463f0cc5,59,59)]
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
theorem conclusion : AffineWireTree.Solves t4111 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4111

namespace W113Vega13.C08.N4113
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4113.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,44156,0x1121001010011,[.raw 2 0x177ddf5 10 0x12e020c040137020304]⟩,⟨2,0x3fb51,0x110201010011,[.raw 2 0x35fddf5 10 0x12e0224040135020304]⟩,⟨2,0x33750,0x211010000111,[.raw 2 0x3d77fd5 8 0x134020204012f02]⟩,⟨2,36142,0x110021001011,[.raw 2 0x35fdf75 25 0x133022d35012b0a20021d02190c180210020e080d28013215]⟩,⟨2,46161,0x1101021010011,[.raw 2 0x177ddf5 14 0x1380134012f0201080137020304]⟩,⟨2,80168,0x1011011000012,[.raw 2 0x1d75ff7 27 0x13a022d39193623340533142c032b0a2308200616101104102d17]⟩,⟨2,55436,0x1001010111002,[.raw 2 0x1f7757f 29 0x193a0f3519340a33192f022b32231218041604123c033c170136020104]⟩,⟨2,0x22720,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1939012b01261907013002]⟩,⟨2,89208,0x110101001112,[.raw 2 0x35ddf57 34 0x1360203020106643a0196357d347d2f0b2b012801fa230a1932180a160a0d02ac17]⟩,⟨2,35928,0x1010210101110,[.raw 2 0x1df7757 23 0x193a19390531012b02210a2002190c140c103c13012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4113.length) := [(2620,0,0),(6427,0,1),(5312,0,2),(5328,0,3),(5107,0,4),(5878,0,5),(6401,0,6),(5823,0,7),(5882,0,8),(5955,0,9),(5881,0,10),(5680,0,11),(6250,0,12),(3577,1,1),(5495,1,2),(5271,1,3),(5856,1,4),(5299,1,5),(6986,1,6),(5298,1,7),(5301,1,8),(5590,1,9),(5318,1,10),(4901,1,11),(6327,1,12),(7865,1,43),(0x3fcb33,1,46),(0x395702,1,47),(0x659b9,1,51),(0x1dafca,1,52),(0x4195be,1,54),(0x458f02,1,57),(0x2680a3,1,58),(2351,2,2),(5439,2,3),(5321,2,4),(6104,2,5),(5441,2,6),(5515,2,7),(6066,2,8),(5051,2,9),(6501,2,10),(5328,2,11),(5960,2,12),(2860,3,3),(5418,3,4),(5871,3,5),(5282,3,6),(5667,3,7),(5863,3,8),(5437,3,9),(6032,3,10),(5693,3,11),(5592,3,12),(0xc0fc1,3,32),(0x13900e,3,46),(0x49906e,3,47),(0x9fbd6,3,51),(0x340545,3,55),(0x89e1a,3,56),(2553,4,4),(5935,4,5),(5902,4,6),(5918,4,7),(5953,4,8),(5930,4,9),(5986,4,10),(5903,4,11),(6001,4,12),(2720,5,5),(5343,5,6),(5653,5,7),(5477,5,8),(5715,5,9),(5342,5,10),(5809,5,11),(5262,5,12),(3415,6,6),(5302,6,7),(5339,6,8),(5524,6,9),(5404,6,10),(4943,6,11),(6255,6,12),(2775,7,7),(5663,7,8),(5416,7,9),(5732,7,10),(5579,7,11),(5487,7,12),(2719,8,8),(5729,8,9),(5328,8,10),(5787,8,11),(5282,8,12),(2604,9,9),(5958,9,10),(5273,9,11),(5785,9,12),(2514,10,10),(5939,10,11),(5157,10,12),(70902,10,43),(2835,11,11),(5342,11,12),(2888,12,12),(55685,12,43),(0x54b34,12,45),(55279,12,51),(0x1d2629,12,57),(0xbbca7,13,35),(2366,13,43),(0x3b7dd,13,54),(0x38e6f,13,57),(0x1fe1b,14,57),(0x2108d,16,57),(0x89b2e,17,46),(0x23a68,17,51),(90750,20,45),(0x2d1c7,20,51),(63277,20,52),(0x272ff,21,57),(0x72921,22,51),(0x57cca,24,35),(56871,24,52),(35445,25,35),(22150,25,43),(0x7fa5b,25,52),(0x3fead,26,52),(5393,29,43),(33122,29,52),(80644,32,45),(0x4cc30,32,54),(0x17a8f1,32,57),(31760,32,58),(23947,33,43),(0x1cf92,33,52),(42068,34,43),(0x1a3c97,35,35),(9304,35,43),(0x551083,35,46),(0x36051d,35,47),(0x259bb0,35,55),(0x22d8ef,35,57),(0x1493b2,35,58),(0xbf90f,39,52),(129,41,43),(60,43,43),(92083,43,47),(11858,43,51),(0xd5791,45,46),(0x1ba04,45,47),(0x5c3ca,45,55),(0xaedfd,46,47),(0x157206,46,51),(0x1b348,46,52),(0x29e7b6,46,54),(0xa9467,47,47),(0x1b97d0,47,54),(0x3d2c9,47,58),(0x74979,50,51),(0x23660,50,54),(0xfdf9d,51,52),(0x14b8e0,51,54),(0x4175b,52,56),(0x342fd,52,58),(0x2f6ca,53,55),(0x1f1c5e,54,55),(0x2e3c0,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(455,![4,2,40,14,5,-14,5,7,-14,22,-29,14,-13]),(87303,![1,1,2,0,0,-1,-2,-2,-1,-2,1,4,4]),(1470,![13,40,-3,-10,-1,-7,36,-6,-7,2,-7,-16,19])]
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
theorem conclusion : AffineWireTree.Solves t4113 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4113

namespace W113Vega13.C08.N4114
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4114.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x37423e6ebd7f945f7eda18,0x110201010011,[.raw 2 0x35fddf5 10 0x12e0224040135020304]⟩,⟨2,0xa3ae306c118e90a3aea48,0x110201011011,[.raw 2 0x35fdd75 29 0x3c23303c22f112b0129012801c82101b41d0a1a01b414079d13013502]⟩,⟨2,0x2444c9ccbb7bd2498fc4cc,0x112001010011,[.raw 2 0x35fddf5 8 0x12e020135020304]⟩,⟨2,0x10e920bf6196779d8e9568,0x112001011011,[.raw 2 0x35fdd75 8 0x12e020304013502]⟩,⟨2,0x63454ac0c7cafce4d32d04,0x200100111100,[.raw 2 0x3fdf55f 8 0x13a020130020c04]⟩,⟨2,0x177c81de8937a759bc077c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x130020c04013a02]⟩,⟨2,0x715d236097cf1c7fdb470,0x1101201011001,[.raw 2 0x177dd7d 12 0x12d020c0203060137020104]⟩,⟨2,0x27d5ff9a3019d3e159c360,0x211010000111,[.raw 2 0x3d77fd5 8 0x134020204012f02]⟩,⟨2,0x18a5d7331d1e8dd5dc12b8,0x1001210101100,[.raw 2 0x1f7775f 10 0x135020304012e022404]⟩,⟨2,0x5cc9d04ae3eacee6a5710,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x16b2cc3b5715bb683216ec,0x1010210101110,[.raw 2 0x1df7757 8 0x131020104012d02]⟩,⟨2,0x1f9e981a95babbe7b7e738,0x110101001102,[.raw 2 0x35ddf5f 31 0x136020304233a2d34052e022b0a22021a26190418101402130410500c6919]⟩,⟨2,0x354e19e577216873af310,0x1010010101112,[.raw 2 0x1df7757 27 0x14390f3714330531012b28230821101602150210460c4117012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4114.length) := [(0x2506aa89a2334bcb71237b8,1,54),(0x4ea60697f3df524476b3d8,3,29),(0x438220d16093a581b60058,3,38),(0x27030b9384a8b79e29fbc,3,40),(0xbdbdfff3b753f5b863fd70,6,25),(0x7be1a8a9bcfab7159c48,6,29),(0x12538fdfbef9935a52fbe00,12,14),(0x4d6b431317863c1a4c92,13,43),(0x66d5054f5855c9d6bb9016,13,51),(0x163848ab4124d5e6f855fc,13,54),(0x6c5f05a0e186ca0da62,14,43),(0xa425cf55ceaed0519d50ce,14,51),(0x4f1bf24dd382bc5a31c262,15,51),(0x15d1f94380760eb57049f8,16,54),(0x96ed01107beec03ba46e28,16,57),(0x131a4cf57ce2244e80f48,17,29),(0x60087a57ce0ea9f7d00634,17,47),(0x54a079aac7f28bf95ed90,18,32),(0x5abfb1b48035dc6cd2b84,18,43),(0x4ecaa584b7a9b151b1afec,19,46),(0x56457a9a735ca2566dfeec,20,45),(0xc7ede46328e6668d8e3e3c,20,51),(0x465689ad111ca284aebf00,20,54),(0x287715b6d1fc92b15dbd0c,22,51),(0x5b02727ba4e83642e9b3ac,22,57),(0x1d42057eaa88aa5c287c0c,22,58),(0xd9849b460b62116c61dc0,24,55),(0x44786e805fe9f1105a978,25,32),(0x7535a30aeb701ef0cabc,25,43),(0x3a66883ad965db258de6ec,25,46),(0x2be0f1504df90d7ee50e4,25,55),(0x230a4b9bb1de9476f20d82,26,51),(0x32e8cd342c9dfb50d64682,27,51),(0xb5cddf5fa56ad9ed2ced00,29,35),(0x5d19a0d847ac7fa741f3ec,29,54),(0xbe245c48531f1fc7d8,29,56),(0xd3748f1630cd5fe35673c0,29,57),(0x17106c121272aad57d762,30,43),(0x72497ea017b11c11f87ac,30,51),(0x1a6b1f6fdf8fcd14f582680,32,35),(0x2cb976e3bec1e2b1ff0a0,32,43),(0x346495c5a6ae39610a731c,32,45),(0x3580d3405316c4ec2958bc,32,51),(0x4084df1b3edad794153e94,32,52),(0xf3509d9cc77726985e983c,32,54),(0xb0f92bd64081d7979585ac,32,57),(0x6f60f57173ed5aa5c41880,33,47),(0x7e2ac35304d03f706c1b70,33,51),(0xaf5ff7c9bcd708898e5a0c,33,54),(0xdc362261a6f292c1c33618,35,35),(0x191d37d717a2a1c2833822,35,43),(0x404abc90a830c9e9abb5378,35,57),(0xd9f8abef011964d30608a4,35,58),(0x38d586e07264c8d4930a,40,43),(0x4625f887b40897b4103c,40,56),(0x3c1814699f59595afb8e,41,43),(0x7d5b38d2b3bcbe5323e3,43,43),(0xd9c0d819dfec5961d7550,43,47),(0x183d2affa34cede4cf1e6b,43,51),(0x4dca987516d9900f99e8e,43,58),(0x88807aeaec02675642be66,44,44),(0x13acbb24fa64226e20a36f6,44,55),(0xd497888daf7b6b665e9956,45,46),(0x695350f20595fb8d830d87,46,51),(0x1773a9e94ac0bda1d5b19be,46,52),(0x77a388133ee02aeb216a24,46,54),(0x53b4bb7bec42d2898e7aa4,47,47),(0x21a74f5e21367fb9a753c6,47,54),(0x1fc2d50edf6c77395d4252,47,57),(0x1f07b3f7c2c390982e7062,47,58),(0x234234105b632f3262fb82,49,56),(0x4dc9a8ee1c740909fedae3,51,52),(0xedacad045e48653779063c,52,56),(0x750099b3beb0e35fa38804,53,55),(0x26fd7a3165d9affb2e21dd4,53,56),(0x704c565452d1f33cfab174,55,55),(0x298e11fc2bbca5bada1eda,55,57),(0x7f2d13b91f7210fc0970,56,56),(0x5d36a4634ac6179da90842,57,57)]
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
theorem conclusion : AffineWireTree.Solves t4114 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4114

namespace W113Vega13.C08.N4115
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4115
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4115.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2fe7b7c,0x211010000011,[.raw 2 0x3d77ff5 8 0x13402012f020204]⟩,⟨2,0x6ee392a,0x110021001011,[.raw 2 0x35fdf75 27 0x1330219371435012b021d02190c180a110210020e080d28013217]⟩,⟨2,0x98748be,0x112001010011,[.raw 2 0x35fddf5 8 0x12e020135020304]⟩,⟨2,0x953033d,0x110201010011,[.raw 2 0x35fddf5 10 0x12e0224040135020304]⟩,⟨2,0x1a2f71d,0x110201000101,[.raw 2 0x35fdfdd 19 0x1360205380533021d021906180a0c0a010a0f]⟩,⟨2,0xf29df7d,0x1200101111100,[.raw 2 0x1fdd55f 8 0x12f020204013402]⟩,⟨2,0x3494d68,0x1001120110100,[.raw 2 0x1f5f5df 27 0x19371435012b021d02190c180a110210020e080d28013217013302]⟩,⟨2,0x4162d31,0x211010000111,[.raw 2 0x3d77fd5 8 0x134020204012f02]⟩,⟨2,0x20ae127,0x1121001010011,[.raw 2 0x177ddf5 10 0x12e020c040137020304]⟩,⟨2,0x2876479,0x110101001102,[.raw 2 0x35ddf5f 24 0x136020304019638019635062b0129461a3c193c0d02c50f]⟩,⟨2,0x215328b,0x1001210111010,[.raw 2 0x1f77577 19 0x5380533021d021906180a0c0a010a0f013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4115.length) := [(0x3b553,0,0),(0x76929,0,1),(0x7692c,0,2),(0x76ad2,0,3),(0x76843,0,4),(0x766d7,0,5),(0x76c70,0,6),(0x76a5a,0,7),(0x76981,0,8),(0x768c9,0,9),(0x76b10,0,10),(0x76c6f,0,11),(0x766e4,0,12),(0x3b4c6,1,1),(0x76905,1,2),(0x768c7,1,3),(0x7691d,1,4),(0x769d8,1,5),(0x76968,1,6),(0x76a03,1,7),(0x76a17,1,8),(0x769f4,1,9),(0x7695f,1,10),(0x768a1,1,11),(0x148ea3601,1,12),(0x1acd67b7,1,22),(0x43d9d31e,1,25),(0x840407c6,1,35),(0x99e56529,1,45),(0x4cdadf34,1,51),(0x303d6eff,1,52),(0x56b447eb,1,53),(0xdde0a3f4,1,54),(0x77163483,1,56),(0x3b53f,2,2),(0x76b10,2,3),(0x769ab,2,4),(0x768a0,2,5),(0x7688a,2,6),(0x76a1c,2,7),(0x76872,2,8),(0x76b51,2,9),(0x769f4,2,10),(0x76a17,2,11),(0x767ea,2,12),(0xd80165c,2,51),(0x3b576,3,3),(0x769cc,3,4),(0x76718,3,5),(0x769b2,3,6),(0x768d5,3,7),(0x76759,3,8),(0x769fc,3,9),(0x76b4a,3,10),(0x76bf1,3,11),(0x7682f,3,12),(0x8431e83,3,14),(0xbfd7e64c,3,47),(0x777c29f4,3,52),(0xf9ad8a0a,3,55),(0x3b5da,4,4),(0x76c48,4,5),(0x76643,4,6),(0x76878,4,7),(0x76a29,4,8),(0x76a2b,4,9),(0x7681b,4,10),(0x767c2,4,11),(0x76ae8,4,12),(0x3b788,5,5),(0x763fd,5,6),(0x768db,5,7),(0x76b9b,5,8),(0x76b6c,5,9),(0x765d3,5,10),(0x76366,5,11),(0x76c7c,5,12),(0x3b7bf,6,6),(0x76b98,6,7),(0x76903,6,8),(0x767e5,6,9),(0x76c7a,6,10),(0x76d3d,6,11),(0x76514,6,12),(0x1fa9b60,6,14),(0x1f0648e,6,43),(0x13a925051,6,47),(0x498956eb,6,52),(0x3b41f,7,7),(0x768d5,7,8),(0x76785,7,9),(0x76ab2,7,10),(0x76b35,7,11),(0x76bb2,7,12),(0x3b565,8,8),(0x7681e,8,9),(0x76833,8,10),(0x766e8,8,11),(0x76c1a,8,12),(0x3b46c,9,9),(0x76969,9,10),(0x769a6,9,11),(0x76dac,9,12),(0x3b577,10,10),(0x76cd5,10,11),(0x7663f,10,12),(0x3b72a,11,11),(0x7642f,11,12),(0x3b38a,12,12),(0x21955631,12,17),(0x1ef89b6b,12,32),(0x1d7529053,12,35),(0x4d7b268,12,47),(0x174204c2,12,56),(0x8d635c5,13,56),(0x10a6356,14,32),(0x7841d47,14,33),(0x7d7d02,14,43),(0xb76f5f,14,46),(0x16cde9e9,14,51),(0x604efd8,14,54),(0xbe33aa1,14,56),(0x1462209,15,43),(0x239a35,16,43),(0x7d462d3,16,56),(0x5ec5c4a,17,56),(0x2118b97,18,43),(75774,19,43),(0x4b160a3,24,35),(0x26bbd175,25,46),(0x319482f9,25,55),(0xe14832a,26,56),(0xa71cc46,30,56),(0x625988,31,43),(0x1443c3b0,32,35),(0xe39e7a,32,43),(0x8b9482a,32,51),(0x22f86c43,32,53),(0x1646de6e,32,54),(0x3c60b6fb,32,56),(0x6846ff6,33,35),(0x9acd17,33,43),(0xd9ce0b6,33,51),(0xc6904cb,33,53),(0x875286e,33,54),(0x199c3352,33,56),(0x353f987,35,43),(0x192fa81,35,50),(0x2c07acb,35,55),(0x27ad3f5,35,56),(0x15d43f4,36,43),(0x2785e81,43,47),(0x5efe97d1,45,46),(0x1d0f8a31,45,55),(0x656da57b,46,51),(0x79887,46,53),(0x37833535,46,54),(0xd573b98,47,47),(0x706e260,47,56),(0xf58ff4,50,56),(0x232301f0,51,52),(0x1425496,51,54),(0x3407c0e5,51,55),(0x26b3efa7,53,55),(0x661aedfb,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x201418,![7,3,8,-5,-1,5,4,-20,-13,-24,16,8,40]),(0x609c6,![7,7,-29,-40,-16,2,32,6,32,-22,-4,-18,0]),(0xd0636,![22,-3,3,12,-16,-40,36,6,-14,-11,23,37,-26]),(0x6f222,![8,11,18,7,6,6,19,-29,-9,-30,-11,27,40]),(0x1ee8e,![2,-3,-8,-40,-9,-4,17,-14,21,-4,12,0,0])]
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
theorem conclusion : AffineWireTree.Solves t4115 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4115

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve4115 : AffineWireTree.Solves t4115 goal := N4115.conclusion
theorem solve4114 : AffineWireTree.Solves t4114 goal := N4114.conclusion
theorem solve4113 : AffineWireTree.Solves t4113 goal := N4113.conclusion
theorem solve4112 : AffineWireTree.Solves t4112 goal := AffineWireTree.combine t4112 l4112 goal solve4113 solve4114
theorem solve4111 : AffineWireTree.Solves t4111 goal := N4111.conclusion
theorem solve4110 : AffineWireTree.Solves t4110 goal := N4110.conclusion
theorem solve4109 : AffineWireTree.Solves t4109 goal := N4109.conclusion
theorem solve4108 : AffineWireTree.Solves t4108 goal := N4108.conclusion
theorem solve4107 : AffineWireTree.Solves t4107 goal := N4107.conclusion
theorem solve4106 : AffineWireTree.Solves t4106 goal := AffineWireTree.combine t4106 l4106 goal solve4107 solve4108
theorem solve4105 : AffineWireTree.Solves t4105 goal := AffineWireTree.combine t4105 l4105 goal solve4106 solve4109
theorem solve4104 : AffineWireTree.Solves t4104 goal := AffineWireTree.combine t4104 l4104 goal solve4105 solve4110
theorem solve4103 : AffineWireTree.Solves t4103 goal := AffineWireTree.combine t4103 l4103 goal solve4104 solve4111
theorem solve4102 : AffineWireTree.Solves t4102 goal := N4102.conclusion
theorem solve4101 : AffineWireTree.Solves t4101 goal := AffineWireTree.combine t4101 l4101 goal solve4102 solve4103
theorem solve4100 : AffineWireTree.Solves t4100 goal := N4100.conclusion
theorem solve4099 : AffineWireTree.Solves t4099 goal := AffineWireTree.combine t4099 l4099 goal solve4100 solve4101
theorem solve4098 : AffineWireTree.Solves t4098 goal := AffineWireTree.combine t4098 l4098 goal solve4099 solve4112
theorem solve4097 : AffineWireTree.Solves t4097 goal := AffineWireTree.combine t4097 l4097 goal solve4098 solve4115
theorem solve4096 : AffineWireTree.Solves t4096 goal := N4096.conclusion
theorem solve4095 : AffineWireTree.Solves t4095 goal := N4095.conclusion
theorem solve4094 : AffineWireTree.Solves t4094 goal := N4094.conclusion
theorem solve4093 : AffineWireTree.Solves t4093 goal := AffineWireTree.combine t4093 l4093 goal solve4094 solve4095
theorem solve4092 : AffineWireTree.Solves t4092 goal := N4092.conclusion
theorem solve4091 : AffineWireTree.Solves t4091 goal := AffineWireTree.combine t4091 l4091 goal solve4092 solve4093
theorem solve4090 : AffineWireTree.Solves t4090 goal := AffineWireTree.combine t4090 l4090 goal solve4091 solve4096
theorem solve4089 : AffineWireTree.Solves t4089 goal := N4089.conclusion
theorem solve4088 : AffineWireTree.Solves t4088 goal := N4088.conclusion
theorem solve4087 : AffineWireTree.Solves t4087 goal := AffineWireTree.combine t4087 l4087 goal solve4088 solve4089
theorem solve4086 : AffineWireTree.Solves t4086 goal := AffineWireTree.combine t4086 l4086 goal solve4087 solve4090
theorem solve4085 : AffineWireTree.Solves t4085 goal := N4085.conclusion
theorem solve4084 : AffineWireTree.Solves t4084 goal := AffineWireTree.combine t4084 l4084 goal solve4085 solve4086
theorem solve4083 : AffineWireTree.Solves t4083 goal := AffineWireTree.combine t4083 l4083 goal solve4084 solve4097
theorem solve4082 : AffineWireTree.Solves t4082 goal := N4082.conclusion
theorem solve4081 : AffineWireTree.Solves t4081 goal := N4081.conclusion
theorem solve4080 : AffineWireTree.Solves t4080 goal := AffineWireTree.combine t4080 l4080 goal solve4081 solve4082
theorem solve4079 : AffineWireTree.Solves t4079 goal := N4079.conclusion
theorem solve4078 : AffineWireTree.Solves t4078 goal := N4078.conclusion
theorem solve4077 : AffineWireTree.Solves t4077 goal := AffineWireTree.combine t4077 l4077 goal solve4078 solve4079
theorem solve4076 : AffineWireTree.Solves t4076 goal := N4076.conclusion
theorem solve4075 : AffineWireTree.Solves t4075 goal := N4075.conclusion
theorem solve4074 : AffineWireTree.Solves t4074 goal := AffineWireTree.combine t4074 l4074 goal solve4075 solve4076
theorem solve4073 : AffineWireTree.Solves t4073 goal := AffineWireTree.combine t4073 l4073 goal solve4074 solve4077
theorem solve4072 : AffineWireTree.Solves t4072 goal := AffineWireTree.combine t4072 l4072 goal solve4073 solve4080
theorem solve4071 : AffineWireTree.Solves t4071 goal := N4071.conclusion
theorem solve4070 : AffineWireTree.Solves t4070 goal := N4070.conclusion
theorem solve4069 : AffineWireTree.Solves t4069 goal := N4069.conclusion
theorem solve4068 : AffineWireTree.Solves t4068 goal := N4068.conclusion
theorem solve4067 : AffineWireTree.Solves t4067 goal := AffineWireTree.combine t4067 l4067 goal solve4068 solve4069
theorem solve4066 : AffineWireTree.Solves t4066 goal := AffineWireTree.combine t4066 l4066 goal solve4067 solve4070
theorem solve4065 : AffineWireTree.Solves t4065 goal := AffineWireTree.combine t4065 l4065 goal solve4066 solve4071
theorem solve4064 : AffineWireTree.Solves t4064 goal := AffineWireTree.combine t4064 l4064 goal solve4065 solve4072
theorem solve4063 : AffineWireTree.Solves t4063 goal := N4063.conclusion
theorem solve4062 : AffineWireTree.Solves t4062 goal := N4062.conclusion
theorem solve4061 : AffineWireTree.Solves t4061 goal := N4061.conclusion
theorem solve4060 : AffineWireTree.Solves t4060 goal := AffineWireTree.combine t4060 l4060 goal solve4061 solve4062
theorem solve4059 : AffineWireTree.Solves t4059 goal := AffineWireTree.combine t4059 l4059 goal solve4060 solve4063
theorem solve4058 : AffineWireTree.Solves t4058 goal := AffineWireTree.combine t4058 l4058 goal solve4059 solve4064
theorem solve4057 : AffineWireTree.Solves t4057 goal := AffineWireTree.combine t4057 l4057 goal solve4058 solve4083
theorem solve4056 : AffineWireTree.Solves t4056 goal := N4056.conclusion
theorem solve4055 : AffineWireTree.Solves t4055 goal := N4055.conclusion
theorem solve4054 : AffineWireTree.Solves t4054 goal := AffineWireTree.combine t4054 l4054 goal solve4055 solve4056
theorem solve4053 : AffineWireTree.Solves t4053 goal := N4053.conclusion
theorem solve4052 : AffineWireTree.Solves t4052 goal := N4052.conclusion
theorem solve4051 : AffineWireTree.Solves t4051 goal := N4051.conclusion
theorem solve4050 : AffineWireTree.Solves t4050 goal := N4050.conclusion
theorem solve4049 : AffineWireTree.Solves t4049 goal := AffineWireTree.combine t4049 l4049 goal solve4050 solve4051
theorem solve4048 : AffineWireTree.Solves t4048 goal := N4048.conclusion
theorem solve4047 : AffineWireTree.Solves t4047 goal := N4047.conclusion
theorem solve4046 : AffineWireTree.Solves t4046 goal := N4046.conclusion
theorem solve4045 : AffineWireTree.Solves t4045 goal := AffineWireTree.combine t4045 l4045 goal solve4046 solve4047
theorem solve4044 : AffineWireTree.Solves t4044 goal := AffineWireTree.combine t4044 l4044 goal solve4045 solve4048
theorem solve4043 : AffineWireTree.Solves t4043 goal := AffineWireTree.combine t4043 l4043 goal solve4044 solve4049
theorem solve4042 : AffineWireTree.Solves t4042 goal := AffineWireTree.combine t4042 l4042 goal solve4043 solve4052
theorem solve4041 : AffineWireTree.Solves t4041 goal := AffineWireTree.combine t4041 l4041 goal solve4042 solve4053
theorem solve4040 : AffineWireTree.Solves t4040 goal := N4040.conclusion
theorem solve4039 : AffineWireTree.Solves t4039 goal := AffineWireTree.combine t4039 l4039 goal solve4040 solve4041
theorem solve4038 : AffineWireTree.Solves t4038 goal := AffineWireTree.combine t4038 l4038 goal solve4039 solve4054
theorem solve4037 : AffineWireTree.Solves t4037 goal := N4037.conclusion
theorem solve4036 : AffineWireTree.Solves t4036 goal := N4036.conclusion
theorem solve4035 : AffineWireTree.Solves t4035 goal := N4035.conclusion
theorem solve4034 : AffineWireTree.Solves t4034 goal := AffineWireTree.combine t4034 l4034 goal solve4035 solve4036
theorem solve4033 : AffineWireTree.Solves t4033 goal := AffineWireTree.combine t4033 l4033 goal solve4034 solve4037
theorem solve4032 : AffineWireTree.Solves t4032 goal := N4032.conclusion
theorem solve4031 : AffineWireTree.Solves t4031 goal := N4031.conclusion
theorem solve4030 : AffineWireTree.Solves t4030 goal := N4030.conclusion
theorem solve4029 : AffineWireTree.Solves t4029 goal := AffineWireTree.combine t4029 l4029 goal solve4030 solve4031
theorem solve4028 : AffineWireTree.Solves t4028 goal := AffineWireTree.combine t4028 l4028 goal solve4029 solve4032
theorem solve4027 : AffineWireTree.Solves t4027 goal := N4027.conclusion
theorem solve4026 : AffineWireTree.Solves t4026 goal := AffineWireTree.combine t4026 l4026 goal solve4027 solve4028
theorem solve4025 : AffineWireTree.Solves t4025 goal := AffineWireTree.combine t4025 l4025 goal solve4026 solve4033
theorem solve4024 : AffineWireTree.Solves t4024 goal := AffineWireTree.combine t4024 l4024 goal solve4025 solve4038
theorem solve4023 : AffineWireTree.Solves t4023 goal := N4023.conclusion
theorem solve4022 : AffineWireTree.Solves t4022 goal := N4022.conclusion
theorem solve4021 : AffineWireTree.Solves t4021 goal := N4021.conclusion
theorem solve4020 : AffineWireTree.Solves t4020 goal := AffineWireTree.combine t4020 l4020 goal solve4021 solve4022
theorem solve4019 : AffineWireTree.Solves t4019 goal := AffineWireTree.combine t4019 l4019 goal solve4020 solve4023
theorem solve4018 : AffineWireTree.Solves t4018 goal := N4018.conclusion
theorem solve4017 : AffineWireTree.Solves t4017 goal := N4017.conclusion
theorem solve4016 : AffineWireTree.Solves t4016 goal := N4016.conclusion
theorem solve4015 : AffineWireTree.Solves t4015 goal := AffineWireTree.combine t4015 l4015 goal solve4016 solve4017
theorem solve4014 : AffineWireTree.Solves t4014 goal := N4014.conclusion
theorem solve4013 : AffineWireTree.Solves t4013 goal := N4013.conclusion
theorem solve4012 : AffineWireTree.Solves t4012 goal := AffineWireTree.combine t4012 l4012 goal solve4013 solve4014
theorem solve4011 : AffineWireTree.Solves t4011 goal := AffineWireTree.combine t4011 l4011 goal solve4012 solve4015
theorem solve4010 : AffineWireTree.Solves t4010 goal := AffineWireTree.combine t4010 l4010 goal solve4011 solve4018
theorem solve4009 : AffineWireTree.Solves t4009 goal := AffineWireTree.combine t4009 l4009 goal solve4010 solve4019
theorem solve4008 : AffineWireTree.Solves t4008 goal := N4008.conclusion
theorem solve4007 : AffineWireTree.Solves t4007 goal := N4007.conclusion
theorem solve4006 : AffineWireTree.Solves t4006 goal := AffineWireTree.combine t4006 l4006 goal solve4007 solve4008
theorem solve4005 : AffineWireTree.Solves t4005 goal := N4005.conclusion
theorem solve4004 : AffineWireTree.Solves t4004 goal := AffineWireTree.combine t4004 l4004 goal solve4005 solve4006
theorem solve4003 : AffineWireTree.Solves t4003 goal := AffineWireTree.combine t4003 l4003 goal solve4004 solve4009
theorem solve4002 : AffineWireTree.Solves t4002 goal := AffineWireTree.combine t4002 l4002 goal solve4003 solve4024
theorem solve4001 : AffineWireTree.Solves t4001 goal := AffineWireTree.combine t4001 l4001 goal solve4002 solve4057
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
    have v4001 : Valid t4001 x := by
      refine push_valid 38 t3799 ⟨negLinear l3799, true⟩ x v3799 ?_
      change 0 < evalLinear (negLinear l3799) x
      rw [evalLinear_neg, e3799]
      exact neg_pos.mpr (hneg 4476 (by decide))
    exact solve4001 x (fun j => hw.nonneg _) (weights_mass w hw) v4001
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1.H3 := W113Vega13.PhysicalCase.solution
