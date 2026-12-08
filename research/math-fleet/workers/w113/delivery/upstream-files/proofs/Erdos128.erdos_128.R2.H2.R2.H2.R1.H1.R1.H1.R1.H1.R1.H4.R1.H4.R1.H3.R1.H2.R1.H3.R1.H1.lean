import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
def t12106 := AffineClosure.positive t12105 l12105
def l12106 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,1,-1,1,-1,-1]
def t14064 := AffineClosure.negative t12106 l12106
def l14064 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t14354 := AffineClosure.negative t14064 l14064
def l14354 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t14355 := AffineClosure.positive t14354 l14354
def l14355 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t14356 := AffineClosure.positive t14355 l14355
def l14356 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t14357 := AffineClosure.positive t14356 l14356
def l14357 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,1,-1,1]
def t14358 := AffineClosure.positive t14357 l14357
def l14358 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t14359 := AffineClosure.positive t14358 l14358
def l14359 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t14360 := AffineClosure.positive t14359 l14359
def l14360 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t14361 := AffineClosure.positive t14360 l14360
def l14361 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t14362 := AffineClosure.positive t14361 l14361
def t14363 := AffineClosure.negative t14361 l14361
def t14364 := AffineClosure.negative t14360 l14360
def l14364 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14365 := AffineClosure.positive t14364 l14364
def t14366 := AffineClosure.negative t14364 l14364
def t14367 := AffineClosure.negative t14359 l14359
def l14367 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t14368 := AffineClosure.positive t14367 l14367
def t14369 := AffineClosure.negative t14367 l14367
def l14369 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t14370 := AffineClosure.positive t14369 l14369
def t14371 := AffineClosure.negative t14369 l14369
def t14372 := AffineClosure.negative t14358 l14358
def l14372 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t14373 := AffineClosure.positive t14372 l14372
def t14374 := AffineClosure.negative t14372 l14372
def l14374 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t14375 := AffineClosure.positive t14374 l14374
def l14375 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t14376 := AffineClosure.positive t14375 l14375
def l14376 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t14377 := AffineClosure.positive t14376 l14376
def t14378 := AffineClosure.negative t14376 l14376
def t14379 := AffineClosure.negative t14375 l14375
def l14379 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14380 := AffineClosure.positive t14379 l14379
def l14380 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t14381 := AffineClosure.positive t14380 l14380
def l14381 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t14382 := AffineClosure.positive t14381 l14381
def l14382 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t14383 := AffineClosure.positive t14382 l14382
def l14383 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t14384 := AffineClosure.positive t14383 l14383
def l14384 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14385 := AffineClosure.positive t14384 l14384
def t14386 := AffineClosure.negative t14384 l14384
def t14387 := AffineClosure.negative t14383 l14383
def t14388 := AffineClosure.negative t14382 l14382
def t14389 := AffineClosure.negative t14381 l14381
def t14390 := AffineClosure.negative t14380 l14380
def t14391 := AffineClosure.negative t14379 l14379
def l14391 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t14392 := AffineClosure.positive t14391 l14391
def l14392 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t14393 := AffineClosure.positive t14392 l14392
def t14394 := AffineClosure.negative t14392 l14392
def l14394 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14395 := AffineClosure.positive t14394 l14394
def t14396 := AffineClosure.negative t14394 l14394
def t14397 := AffineClosure.negative t14391 l14391
def l14397 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t14398 := AffineClosure.positive t14397 l14397
def t14399 := AffineClosure.negative t14397 l14397
def t14400 := AffineClosure.negative t14374 l14374
def l14400 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14401 := AffineClosure.positive t14400 l14400
def l14401 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t14402 := AffineClosure.positive t14401 l14401
def t14403 := AffineClosure.negative t14401 l14401
def t14404 := AffineClosure.negative t14400 l14400
def l14404 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t14405 := AffineClosure.positive t14404 l14404
def t14406 := AffineClosure.negative t14404 l14404
def t14407 := AffineClosure.negative t14357 l14357
def l14407 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14408 := AffineClosure.positive t14407 l14407
def l14408 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14409 := AffineClosure.positive t14408 l14408
def t14410 := AffineClosure.negative t14408 l14408
def t14411 := AffineClosure.negative t14407 l14407
def l14411 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t14412 := AffineClosure.positive t14411 l14411
def t14413 := AffineClosure.negative t14411 l14411
def l14413 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14414 := AffineClosure.positive t14413 l14413
def l14414 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t14415 := AffineClosure.positive t14414 l14414
def l14415 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t14416 := AffineClosure.positive t14415 l14415
def t14417 := AffineClosure.negative t14415 l14415
def t14418 := AffineClosure.negative t14414 l14414
def t14419 := AffineClosure.negative t14413 l14413
def t14420 := AffineClosure.negative t14356 l14356
def l14420 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,-1,-1]
def t14421 := AffineClosure.positive t14420 l14420
def l14421 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t14422 := AffineClosure.positive t14421 l14421
def l14422 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14423 := AffineClosure.positive t14422 l14422
def t14424 := AffineClosure.negative t14422 l14422
def t14425 := AffineClosure.negative t14421 l14421
def l14425 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t14426 := AffineClosure.positive t14425 l14425
def l14426 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t14427 := AffineClosure.positive t14426 l14426
def l14427 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t14428 := AffineClosure.positive t14427 l14427
def l14428 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t14429 := AffineClosure.positive t14428 l14428
def t14430 := AffineClosure.negative t14428 l14428
def t14431 := AffineClosure.negative t14427 l14427
def t14432 := AffineClosure.negative t14426 l14426
def t14433 := AffineClosure.negative t14425 l14425
def t14434 := AffineClosure.negative t14420 l14420
def l14434 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t14435 := AffineClosure.positive t14434 l14434
def l14435 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t14436 := AffineClosure.positive t14435 l14435
def l14436 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t14437 := AffineClosure.positive t14436 l14436
def l14437 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t14438 := AffineClosure.positive t14437 l14437
def t14439 := AffineClosure.negative t14437 l14437
def t14440 := AffineClosure.negative t14436 l14436
def t14441 := AffineClosure.negative t14435 l14435
def l14441 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t14442 := AffineClosure.positive t14441 l14441
def t14443 := AffineClosure.negative t14441 l14441
def l14443 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t14444 := AffineClosure.positive t14443 l14443
def t14445 := AffineClosure.negative t14443 l14443
def t14446 := AffineClosure.negative t14434 l14434
def l14446 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t14447 := AffineClosure.positive t14446 l14446
def t14448 := AffineClosure.negative t14446 l14446
end W113Vega13.C00

namespace W113Vega13.C00.N14362
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14362
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14362.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x31d8a3019bd8bfb256,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x4f4a70c40c2d59d3e8,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x3eff3335a45d89ae1a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0xb2ab8f012d12f31c8,0x2010010001111,[.raw 2 0x3df7f55 32 0x1360207b6304b2e4b2c0b2a03280b2706a02401be1d01dc183c1350120adf17]⟩,⟨2,0x1db898183055f6d5c2,0x1020010001111,[.raw 2 0x1ff7f55 19 0x136020a3905350530021e041d021902180a0f]⟩,⟨2,0x6dae6bf4721993348,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,0x39a252065124bdfe58,0x1001010201110,[.raw 2 0x1f77f57 25 0x1330223390f350a340530052e0a2d1e24061d021c0c191e15]⟩,⟨2,0x208b21a3b520c8d0c0,0x110210001110,[.raw 2 0x35f7f57 10 0x13802012f012c012b06]⟩,⟨2,0x23467a775c292540fa,0x110101210001,[.raw 2 0x35dddfd 25 0x23390f350a340530052e0a2d1e24061d021c0c191e15013302]⟩,⟨2,0x1c9bdd50902410de08,0x110100201100,[.raw 2 0x35dff5f 22 0x13902012a01290128012701261421141a461901af11]⟩,⟨2,0x17129669ecc9cc4478,0x120100101100,[.raw 2 0x37df75f 17 0x1390205370a350221021d041902140f0d]⟩,⟨2,0x86c1f334fa2fc6378,0x120101001110,[.raw 2 0x37ddf57 8 0x131020135022204]⟩,⟨2,0x136bed6b0ea05dee78,0x1021010110001,[.raw 2 0x1f775fd 8 0x135022204013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14362.length) := [(0x2c3ced59e2fb90f87e,3,40),(0x603b37d6afcb11376,3,41),(0xdec2a57a96d7a6e732,3,53),(0x3b48673be72ed53d74,9,25),(0x1650d4470a6e5dcb4,13,29),(0x4f135911139e2046ca,13,54),(0x2ef0528c9309f952e6,14,48),(0x39e3031431d114bd1a,14,54),(0x1efdc153d96ff7be06,14,55),(0x281537389266c1e6c0,15,54),(0x182c18dd55fe6af61a,18,48),(0x210eb455dcfbffd96e,18,53),(0x11a17179d285b0fa54,19,45),(0x60de5d7702b6306b6,21,56),(0x409b6b97ec60812384,22,45),(0x7e7c71bedbbab8b8e0,23,53),(0xaa7fcce519f516ef04,24,25),(0x41b23ef43385fcd5e8,24,29),(0xcd27bc870b5502e894,24,36),(0x16b233a110470088a,24,43),(0x1b05adb6c032c8745a,24,50),(0xe98d633995315a2c4e,24,51),(0x1277c3969ec1843ca50,24,56),(0x6b386b94585ce006a2,24,57),(0x16d42c52e5d22a5838,25,26),(0x72640d9fa1d1c35f4,25,27),(0x2f982fa337d630dbdc,25,29),(0x25e69e38b3d8accf96,25,51),(0x81f039a503a03ed38,26,29),(0xbd5fddfc582ea17880,26,34),(0x1983da1667e6aad6ee4,26,36),(0x27af8ff2fed0710bb4,26,43),(0x3a6975ec5deca1ecee,26,48),(0x791022078a1673ddec,26,55),(0x4a4d6dedb3624321a6,26,57),(0x2de2d793eafde3d028,27,29),(0xc13f408433f6984c12,27,57),(0x30e3ec381d27188b84,28,57),(0x6b48a94df6df5f002,29,40),(0x516553c8ffba35712,29,41),(0x17a26ee51c6475619a,29,45),(0x1ab842151d43a808d8,29,52),(0x4e7b241a67860ef4e8,29,55),(0x35c9e78f67e6ee1406,29,56),(0x3e325df6fe7f04888,31,35),(0x6f479613336135bb60,31,45),(0x1c994e33e152489af0c,32,36),(0x211ba62b0ad2ccbee8,32,56),(0x34a896cb5d99f1102c,33,36),(0x9502fc4f67ae29b81a,33,48),(0x729c6db9fe0cffb4a,33,55),(0xcf512f98956b174a,33,57),(0x10f38c86397a08da70,35,40),(0x11907c21d3af26772c,35,42),(0x211b00ed151a53d78,38,54),(0x153638c7795925680e,38,57),(0xe6ce1ccc917d924c0,40,50),(0x90d283448422e0543,40,52),(0x1489ded158ae86c7cf,40,53),(0xc0d7c2c76ad030fd0,40,57),(0x1c9bbbff85d35fa60,41,51),(0xc9ba4214a462d13b2,42,45),(0x27c85247fa5bdbe9a,42,51),(0x10fd54984eda27eba5,43,52),(0xf518a88fba0d9ed956,44,47),(0xef341f90c5f617242,44,54),(0x7878e03b78ee9ae7ae,45,49),(0x3248e34332279e212c,45,55),(0xbe2dbff187f1bae0de,46,52),(0xd9868a48a402dda264,47,52),(0x4b931642e32925458d,47,53),(0x13962fd41df34fe93a5,48,48),(0x77a5da4a474ab30f28,48,54),(0x6ca3916ac90032b41b,48,55),(0xdbe031997cab2f4d1,49,55),(0x7ab5ee3baa263b779a,49,56),(0xc925726c503c07ac24,50,56),(0x49854544cbb6a485a0,52,57),(0x10a68be5d6d71f93f67,54,55)]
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
theorem conclusion : AffineWireTree.Solves t14362 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14362

namespace W113Vega13.C00.N14363
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14363
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14363.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x288808e2e77544,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0xf2c0b61873778,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x44d0efb8163f44,0x1001010110021,[.raw 2 0x1f775fd 8 0x139022204013102]⟩,⟨2,0x548d53f0651d74,0x2010010001111,[.raw 2 0x3df7f55 32 0x1360207b6304b2e4b2c0b2a03280b2706a02401be1d01dc183c1350120adf17]⟩,⟨2,0x4bacc439237fa4,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x45d2afc19b74,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0xfc07a1cb2960c,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x6a9f73f1fb614,0x110101001120,[.raw 2 0x35ddf5f 8 0x131020139022204]⟩,⟨2,0x13ae07169174d0,0x110210001110,[.raw 2 0x35f7f57 10 0x13802012f012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14363.length) := [(0xd6945ab145d068,3,24),(0xcc39aa2200550,3,40),(0x284ceeb440fc8c0,3,53),(0x30d93c6807f1fe4,4,34),(0x70feb1d1e1738,15,34),(0x51558aa7f58614,18,48),(0x11c8fa06bc7ff48,22,56),(0x16fa1eb7e14c50,24,24),(0xcd209f19399b8,24,25),(0x1acbd7200d33a8,24,29),(0x44244ac84ba3e0,24,34),(0xad13df9fc2fe08,24,35),(0x19c2628f1bfcf24,24,43),(0xb703b339103f54,24,50),(0x3bd4d907c27464,24,51),(0x9eb071fa4e50a0,24,56),(0x20dac6743703b0c,25,34),(0x504ca785694ca8,25,36),(0x4a5f71fca7a2c,25,44),(0x123b97f711b412,25,48),(0x234724ae4ab57c,25,50),(0x3b2e3f220f3b90,25,53),(0x189e77278176e4,25,57),(0x15c03bef5fcc3e8,26,34),(0x225ff8c1cacf60,26,43),(0x792f5e11ce67c,27,49),(0x507a7cc1a82c4,27,51),(0x1f1b64a420f8f8,27,56),(0xd204f6479ec4,28,47),(0x11465855a5d200,28,56),(0x5f9d4b4bc1520,29,29),(0x12b0690a914a1b0,29,34),(0x4cc134da1c288,29,36),(0x23ef355b79c20,29,42),(0xa25a961e7261e8,29,43),(0x159f11756a1d9c,29,47),(0x72f7b5f30590a6,29,48),(0x441ec312bebbac,29,53),(0x551d63f26fedd4,29,54),(0x4433e6139224f0,29,55),(0xaf5d8e74fe9880,29,57),(0x144ffe1b5409aac,32,34),(0x32e5e441b3c070,32,47),(0x4c43dcda02b0c4,32,56),(0x3d22c5051e63d6,33,48),(0x283480f2c824264,34,34),(0xe6774516ac49dc,34,50),(0x208cdb8acdf37b0,34,52),(0x9d50529015f3c,35,40),(0x53f2c8ca0714c,35,42),(0x65e2f539635bc2c,35,43),(0x14697e30091042,35,48),(0x2a2e9c9ad78388,35,50),(0x428940a8cbb6e4c,35,53),(0x1ca2915806a423c,35,55),(0x1124ccac549196c,36,52),(0x21808455804b9f0,36,57),(0x4191a68b5647c,39,51),(0x3ff9645847734,40,50),(0xecf62a7ee7e0,40,53),(0x81c8b081f9f2,40,54),(0x82562e3a9933c,42,51),(0x318d5050909b966,43,45),(0xa68b8c3b1cd9f6,43,52),(0x1f454c23633fdae,43,54),(0x63a1aad7f5f546,44,51),(0x234bdd14750444,45,45),(0xd59ef65bee168e,45,48),(0x3f4369cbfdc6ce,46,53),(0x16910667fe5b95a,47,53),(0xe062620d50a228,48,48),(0x232a635baa93ec,48,49),(0x3200570645c6519,48,51),(0x1f9af8958e5511e,48,52),(0xe9c871ad1d5a66,48,54),(0x428ab1a43d6ce7,48,55),(0xeadb16d2046938,48,57),(0x85ae2ca9f3122c,49,49),(0x512a4669f59954,50,56),(0x102a544097c1438,52,56),(0x4a8ec477f2780c,53,56),(0x177e0ee4da6460,54,54),(0x14872d0e19d79ac,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t14363 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14363

namespace W113Vega13.C00.N14365
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14365
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14365.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x38ae4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x3ca4f,0x1001010112001,[.raw 2 0x1f775fd 6 0x13902013102]⟩,⟨2,0x290b2,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,59019,0x1001012110001,[.raw 2 0x1f775fd 10 0x139012c012b06013102]⟩,⟨2,69057,0x1010010001211,[.raw 2 0x1df7f75 8 0x13602012c020904]⟩,⟨2,45663,0x2010010001111,[.raw 2 0x3df7f55 32 0x1360207b6304b2e4b2c0b2a03280b2706a02401be1d01dc183c1350120adf17]⟩,⟨2,4267,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x19743,0x110102001110,[.raw 2 0x35dff57 10 0x131020139012c012b06]⟩,⟨2,58695,0x2110010001110,[.raw 2 0x35f7f57 27 0x1370201c8386432192f042a01276424321d0a1b0a18281702ac15]⟩,⟨2,10363,0x110112001110,[.raw 2 0x35d7f57 8 0x131020704013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14365.length) := [(16375,0,0),(33420,0,1),(32415,0,2),(34244,0,3),(35061,0,4),(33757,0,5),(33348,0,6),(33325,0,7),(33754,0,8),(32863,0,9),(34586,0,10),(32302,0,11),(33731,0,12),(17122,1,1),(34422,1,2),(33103,1,3),(32155,1,4),(33564,1,5),(33770,1,6),(33776,1,7),(32934,1,8),(33751,1,9),(33684,1,10),(34420,1,11),(33098,1,12),(16866,2,2),(32637,2,3),(33080,2,4),(34093,2,5),(34411,2,6),(33624,2,7),(33768,2,8),(33656,2,9),(33390,2,10),(32900,2,11),(33127,2,12),(16748,3,3),(35117,3,4),(33260,3,5),(32954,3,6),(32391,3,7),(34173,3,8),(33239,3,9),(32677,3,10),(33231,3,11),(34380,3,12),(0xe6352,3,48),(17143,4,4),(32695,4,5),(32310,4,6),(33646,4,7),(33049,4,8),(33230,4,9),(34335,4,10),(34341,4,11),(33930,4,12),(16756,5,5),(33707,5,6),(33841,5,7),(33389,5,8),(33899,5,9),(33198,5,10),(34062,5,11),(33366,5,12),(17023,6,6),(34015,6,7),(33611,6,8),(34092,6,9),(32824,6,10),(33804,6,11),(33247,6,12),(16512,7,7),(34402,7,8),(33894,7,9),(31846,7,10),(32994,7,11),(33875,7,12),(0x26b60,7,43),(0xba235,7,47),(16686,8,8),(33753,8,9),(33990,8,10),(33678,8,11),(33180,8,12),(16844,9,9),(33493,9,10),(33007,9,11),(33252,9,12),(15816,10,10),(34116,10,11),(34618,10,12),(16267,11,11),(33512,11,12),(16679,12,12),(0x1c5ff,14,57),(5588,18,29),(0x24a6e,18,55),(82258,21,55),(0x2ddb5,22,55),(0x237169,24,34),(7782,24,39),(13674,24,40),(0x29090,24,43),(0x118c78,24,47),(0x32374,24,48),(0x1648d8,24,49),(0x79518,25,34),(0x1c3a6,25,46),(0x1b1dc,25,47),(0x502ae,25,48),(0x7e8f6,25,50),(90860,26,48),(0x1db07,29,30),(0x1eb5d2,29,34),(0x789ec,29,36),(3271,29,39),(2977,29,40),(669,29,41),(0x823f7,29,43),(60774,29,46),(0x78120,29,47),(0x56def,29,48),(0x7f5ad,29,49),(0x9dc83,29,56),(53676,30,55),(0x9ddc8,32,34),(0xfac64,32,36),(0x56d9d,32,48),(0x9c0e0,32,49),(0xf2ee0,34,35),(0x56ec1,34,44),(0x44c105,34,45),(0x2f7dfc,34,51),(0x1a3864,34,57),(0xf50fc,35,36),(0x23ac2,35,39),(0x184a48,35,46),(0x29e84f,35,47),(0x1a739,36,49),(0x139997,36,51),(41140,39,45),(4601,39,53),(12598,39,55),(9141,40,57),(10930,42,55),(53401,42,57),(0x6a23e,43,44),(0x293f3b,43,45),(0x7576c,43,51),(0x120864,43,57),(30154,44,49),(22167,44,55),(0xac3a8,45,47),(0x83a5c,45,48),(0xa8c54,47,53),(0x3690f,48,48),(0xafca1,48,51),(0x2bf5e,48,53),(0x71dcc,48,55),(0x7239e,48,57),(23686,49,50),(0x191293,49,55),(66876,50,51),(0x1411e3,51,53),(0x38d27,51,55),(0x7d35f,52,55),(0x76230,55,56),(0x31dde,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(567,![40,-14,20,-3,-21,-16,-14,-3,-5,13,-30,38,9]),(2547,![24,-22,-26,28,40,-14,-26,-15,-1,-15,14,1,15]),(957,![3,-12,8,28,-21,-5,-1,32,-20,1,40,12,-18]),(1330,![4,-40,-1,14,2,0,15,31,29,17,-23,-29,-1])]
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
theorem conclusion : AffineWireTree.Solves t14365 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14365

namespace W113Vega13.C00.N14366
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14366
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14366.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x364546e520defc50e986,0x110102000110,[.raw 2 0x35dffd7 10 0x1390201380207020306]⟩,⟨2,0x8f79dc1189a26dc7a28,0x110101000210,[.raw 2 0x35ddff7 10 0x1390201350134013306]⟩,⟨2,0x407d78ed89929e63e232,0x110201000110,[.raw 2 0x35fdfd7 8 0x13902012f020704]⟩,⟨2,0x54fbacc35acaf3f8df72,0x1001010111201,[.raw 2 0x1f7757d 10 0x1350134013306013902]⟩,⟨2,0x1101e81777d226aca860,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,0x6011cc142b7e234beaea,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x148db41d11d930df6dda,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x1705dd90e6238897130,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x346f51d53fd5de928178,0x110102001110,[.raw 2 0x35dff57 8 0x131020138020704]⟩,⟨2,0x1ddd43dd721a6caaff6,0x1001012110001,[.raw 2 0x1f775fd 8 0x138020704013102]⟩,⟨2,0x4692ccec004b89891f2,0x110101010201,[.raw 2 0x35dddfd 10 0x1390135013406013302]⟩,⟨2,0xa79c93dd12516b27c10,0x2010010001111,[.raw 2 0x3df7f55 27 0x136024b3901af30012a032801276424141d32181e130a12029315]⟩,⟨2,0x348ff96590cf4bad49b0,0x1001010101210,[.raw 2 0x1f77777 10 0x1330201390135013406]⟩,⟨2,0xfe5db1242cf9cca150e,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x366964e1032798973c22,0x2110010001110,[.raw 2 0x35f7f57 23 0x13702053923381432052f012a0a240a1d02180a173c13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14366.length) := [(0xc8fcf471b32d96dec9c,3,38),(0x58295f089c1fd1c88e48,3,40),(0x5ba1d4aa443bed6cb79c,13,29),(0x171eebea2f1f014ada0c0,13,35),(0x454370efe99b240c3e0,13,54),(0x805cc9013ad507a22f74,13,55),(0xd0556b2545d650986ed0,14,34),(0xdef56befc02d19e2edb6,14,55),(0x179fd76903aa64d7fa8,15,29),(0x51a492a065435ec2e2b6,18,48),(0x1831603f503294da9190,20,24),(0x312b772a964d52c77868,22,34),(0x3d6e29504c8883bbc2c2,22,45),(0x366a8e037eb65d29a30,22,48),(0x8f8aad1dd0f0413a8166,22,55),(0x135e7e1b3b196ea094a,23,40),(0xab490d8c19924248198,24,31),(0x69347cd89f1b220e872,24,39),(0x46a5a1397a4227d4b60,24,40),(0x582e58f692dcf01a96d2,24,43),(0x1436d4c2da2f8658cd666,24,47),(0x1122e095b7656fb403d0,24,57),(0xa86b429040c7db55724,25,35),(0x1d07c1c594b086e0892,25,40),(0x3f5a560213ad6affc180,25,48),(0xbddb27563cad2e8fd7d2,25,53),(0xb82176c17e8151646c1c,25,56),(0x231e1df63c424428c9b8,26,29),(0x276709a7ad3cc9da11a94,26,34),(0x44e3fd25d039633c6528,26,55),(0x33ef5c497ffe5489f0ec,27,27),(0xb894bed4cae1cc6d3a8,27,34),(0xa7fbd9d1963a4dea7dfc,28,34),(0x1de2909ac3159f2a543c,29,32),(0x45dcc5f270c83c1be0a4,29,34),(0x10fbd1f5d665991cf6570,29,35),(0x13f37dd3b9f96d93ca96,29,48),(0x3e7ed787c77033c9a27a,29,50),(0x3fa53a908559e373cf54,29,53),(0x130610e16ebd4fa9abace,29,56),(0x1f8d93b8f1c0d6c50ee4,30,32),(0x259c7d7d4f6560c04438,30,57),(0x4b0af527144cb4aba0cc,31,48),(0xbbbb1e559b2295fa54ae,31,53),(0x3730423d49bc175ac36a,31,57),(0x177890e2c6f0c41a15218,32,36),(0x69ee69559b7acc2c69de,32,46),(0x120eec73f706e19741f8,32,49),(0x74f274147408089f6202,32,55),(0x4a0119c08173b5b60bf0,33,34),(0x12ba2a241d970381d6e44,33,55),(0x4a55e6b137b9a6240b74,34,38),(0xa2e8c7a3a195fb280e4,34,53),(0x312c8f75e0afa8bbc17a,35,39),(0x28e5dc5de55c710706e,35,41),(0x164e5d2136108b448fe0,36,52),(0x1c1f14e56e81ae58b4b,38,55),(0x143f6184ccf8ddb637d,39,45),(0x855d7aa789615db9247,39,57),(0x6c08208182e00064a44,40,45),(0x4fc986ee950138c4e02,40,52),(0x1b8f83c51e259e92b73f,40,53),(0x3300a7c3a515f8aa58f,40,56),(0x642c02f1a07922fc47b,42,45),(0x3a379662aee3715aab4a,43,51),(0xfdce8af8506d76b98c99,44,47),(0x53f4bbb3e42fb1fded46,44,49),(0x18a8f69cd1c329d84d184,45,47),(0x35775f5271d463ec8af8,46,46),(0x1f8b2f73bff2a875be89d,47,52),(0x227d75ca2e33b20b1cbed,47,53),(0x168580f73a6893dc47082,48,51),(0xadceb58637d2e41e492d,48,55),(0x1a34515a503b15b6ac598,51,53),(0x1089073d35f1f52f7b93d,51,57),(0x40a874dbbb0c52a1a687,52,54),(0xf9bad8018f789ca6f9b8,55,56)]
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
theorem conclusion : AffineWireTree.Solves t14366 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14366

namespace W113Vega13.C00.N14368
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14368
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14368.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xf4593da03a3faf6747855e4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1bbb8a0bd13f42877ee0acd4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x13045c835e4639a9f2e0ffe4,0x1000100121100,[.raw 2 0x1fdf75f 10 0x132020138020a020706]⟩,⟨2,0x34916b7bfcca82e550888f60,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x97d8dc64341c7ddade5f8,0x2100100111100,[.raw 2 0x37df55f 8 0x132020b04012b02]⟩,⟨2,0x121aad962a23332b6c7e51e8,0x1001010110021,[.raw 2 0x1f775fd 21 0xa380536052b0a241e2204190418020d1411013102]⟩,⟨2,0x14c04328a957371e0728128c,0x1001001010021,[.raw 2 0x1f7ddfd 14 0x1380132012b0601310222020706]⟩,⟨2,0xfe62112b66ddd31c5180d4a,0x1001010101120,[.raw 2 0x1f7775f 25 0x133020a380a36052e052d3224142302200e1d0219020f2815]⟩,⟨2,0x31a84ce3748e9ed98f0cd52c,0x101001020011,[.raw 2 0x377dff5 25 0x138020f360a3514240a220820021d041906180414060f2315]⟩,⟨2,0x1b62bfe253feeffa2d04cfce,0x101001010021,[.raw 2 0x377ddfd 17 0x1380205360a2402200219041402100f0d]⟩,⟨2,0x8040c1c1794702139510e8c,0x1000110121100,[.raw 2 0x1fd775f 10 0x1320207040138020a04]⟩,⟨2,0x64e1fdc61e7573b5027c9c4,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x21955b03e7fdd3364c2c6c5c,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201370133012e06]⟩,⟨2,0x16d60064789ac40c3b1ea04e,0x1001002110001,[.raw 2 0x1f7f5fd 12 0x13701360130060131020704]⟩,⟨2,0x13e91a583d0929b2e45d8c22,0x1001001210001,[.raw 2 0x1f7ddfd 14 0x137013601300601310222020706]⟩,⟨2,0x25028431b814b78cb9af6926,0x1110010001112,[.raw 2 0x15f7f57 8 0x136020b04013702]⟩,⟨2,0x56f4c9b28b9c90784914158,0x1001010201110,[.raw 2 0x1f77f57 12 0x133020137012e012d022208]⟩,⟨2,0x14ce9f71160c04529e34ab56,0x110101210001,[.raw 2 0x35dddfd 12 0x137012e012d022208013302]⟩,⟨2,0x29d9b16d71e19ed98b3ce8c,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1370133012e06012d02]⟩,⟨2,0xb0d15201ad30f5fa3e87bd0,0x1101210001,[.raw 2 0x3f5ddfd 12 0x137020133012e012d022208]⟩,⟨2,0x2ef389e288a6afc46aaf9a6e,0x2010010001111,[.raw 2 0x3df7f55 32 0x1360207b6304b2e4b2c0b2a03290b2706a02401be1d01dc181e136e120adf17]⟩,⟨2,0x5800f1b3cb933c67efe2fe,0x110112001110,[.raw 2 0x35d7f57 12 0x13102070401370136013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14368.length) := [(0x843c7edbfae806f7f2a3d73a,13,54),(0x1f51e2b4aedd3f13e452050,14,16),(0x12b4d0a57889ed04709c452c,14,25),(0x25ae58dd6cad80842f9093e2,14,45),(0x141eeb81c3e1277b5bf90108,15,16),(0x19c3fefc693e4c19c42a3c8,15,18),(0x52b94a08f1eb1842d824f36e,15,52),(0xacfc017efc2b8d30e51d20,16,16),(0x8a698f1e02365f7b546e5ec,16,52),(0x1df2a9849728149f909dac96,18,50),(0x66638d618f6a27eed2d3ff90,18,56),(0x84685b09a0ede6d61dc17d9c,19,48),(0x1575e3301bc0180a1485f90c,19,50),(0x25bb25e901c1ddbeb18169c8,19,56),(0x161dae4c8c8d51195e3018b0,20,24),(0x2da1a7499a01187254eb700,20,27),(0x8976cbc48f140c2db7b3388,20,55),(0x4e48a163836ef30a865bebec,21,56),(0x137f90959f8ab78bde393dfc,22,22),(0x2ba45f7a6533eea556a6ebe0,23,24),(0x3a4292fee7f7d4d1eb3db78,23,55),(0x195666a14961f6084066beba,23,56),(0xe00f79ff60cfa42586487e4,24,25),(0x45635c0a0f69217a0268644,24,39),(0x58caa85839a8ce81d43c50c,24,41),(0x41e1dca689ef0b6af3bfb7f4,24,55),(0x592db68f0ed98f0ca6fd79a,25,40),(0x3cd5a4a08446352e9c06be,25,42),(0x5164d7af66d4876c62cd7598,26,48),(0x6e6f1ca2c12c5af172db2952,26,54),(0x2d3b2bc8e8aee772c1e83b1c,27,30),(0x1177ef4713891e18bea2e940,27,32),(0x1a4bb777035581d3e31c4848,27,43),(0x1356bad6ab9c35a674a983bc,27,54),(0x2ee76ecfbad08079d004ce0,29,30),(0x3d9f50d88344bb1ba0782b94,29,31),(0x12d63dcae4f5cd71ad89d38,29,40),(0x32aae98ad96e09f92d325860,29,55),(0x2f3e41c0316bf760415d048,30,42),(0xa426f8c98d0b668876cad06,30,53),(0x1af2789d3e8f01b45d9bad8,32,39),(0xd0b40b0b0643fb3e46fd696,32,40),(0x1ff50f2ab3bfe287e881ae6a,33,56),(0x3b1c3abf2efbe6a07b030e2,34,38),(0x103df66e91bf93865dfe0e7c,34,39),(0x2d5e0cedb1355d9b6c4cc85a,34,41),(0x17bcfa3816084026a9218b0,34,42),(0x6086e0d4764cbe1657e891e,35,38),(0x7485c2e717fd79b53ffbac2,35,39),(0xb08b5c7a27a29231d391bc6,36,42),(0x627814a9f7f4848646dd69a,38,49),(0xb1f0e9c0d9d83582c7cf3ad,38,54),(0x2033e4a6cfb6bc7a482fd93,38,55),(0x34c6e51d904f851f81b7d2,39,39),(0x861351ac4fc839bd92f948,40,40),(0x13cf59700e5427ad0ba836f,40,46),(0x97ecb27d4a2e72610269bf6,40,53),(0x1b6864ad39b20670d1f6bd36,40,54),(0x24713a37d4cb99ae2edd27f,40,55),(0x7d385e973c1ddc811e67486,41,43),(0x472c6ab064c8c64bfa4fb73,41,53),(0xaffbd978f6482a7f2be1f43,41,54),(0x1c3c453a4e35a22da5f99815,41,55),(0x2509811b453ed951a93e70ab,41,56),(0x10260a306a1338a5b018ab51,42,54),(0x37324d4bb52c09d9cde5fb34,46,52),(0xd025ce1f0a50fe262fc77b7a,46,56),(0x66bd090cf01a44cc709807bd,50,52),(0x141e7b04ff621f7f69a87200,54,56),(0x13f76d6d353f43e15bad9d66,55,55)]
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
theorem conclusion : AffineWireTree.Solves t14368 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14368

namespace W113Vega13.C00.N14370
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14370
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14370.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x44d8f,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x1da7e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x36524,0x1001010201110,[.raw 2 0x1f77f57 12 0x133020137012e012d022208]⟩,⟨2,8076,0x2010010001111,[.raw 2 0x3df7f55 32 0x1360207b6304b2e4b2c0b2a03280b2706a02401be1d01dc183c1350120adf17]⟩,⟨2,64653,0x1010010001112,[.raw 2 0x1df7f57 8 0x136020137020b04]⟩,⟨2,0x1dc83,0x1001012110001,[.raw 2 0x1f775fd 12 0x13701360130020708013102]⟩,⟨2,13295,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,4408,0x110101210001,[.raw 2 0x35dddfd 12 0x137012e012d022208013302]⟩,⟨2,30768,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,58178,0x110110201110,[.raw 2 0x35d7f57 14 0x131022202070601370136013006]⟩,⟨2,72668,0x110112001110,[.raw 2 0x35d7f57 12 0x13102070401370136013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14370.length) := [(3619,0,0),(9122,0,1),(9621,0,2),(9056,0,3),(7711,0,4),(8377,0,5),(8396,0,6),(9386,0,7),(8231,0,8),(8956,0,9),(7832,0,10),(7834,0,11),(8739,0,12),(4538,1,1),(8859,1,2),(7226,1,3),(8403,1,4),(8598,1,5),(8633,1,6),(7904,1,7),(7977,1,8),(7874,1,9),(8310,1,10),(8356,1,11),(8371,1,12),(3879,2,2),(7060,2,3),(8723,2,4),(8658,2,5),(8696,2,6),(8038,2,7),(8229,2,8),(8765,2,9),(8678,2,10),(8308,2,11),(8167,2,12),(3957,3,3),(9501,3,4),(9002,3,5),(8973,3,6),(8336,3,7),(8010,3,8),(8946,3,9),(8497,3,10),(9103,3,11),(8929,3,12),(0x19e8d,3,24),(0xa3628d,3,36),(0xdaf7c,3,46),(0x29d045,3,48),(0x1858f0,3,54),(0x282c89,3,56),(0x2d657f,3,57),(4173,4,4),(8398,4,5),(8369,4,6),(9071,4,7),(8390,4,8),(8882,4,9),(8130,4,10),(8668,4,11),(8962,4,12),(0x5d8f3,4,34),(4141,5,5),(8246,5,6),(8411,5,7),(9010,5,8),(8265,5,9),(8800,5,10),(8450,5,11),(8319,5,12),(4111,6,6),(8400,6,7),(8952,6,8),(8242,6,9),(8780,6,10),(8430,6,11),(8292,6,12),(3793,7,7),(9126,7,8),(7380,7,9),(9305,7,10),(8869,7,11),(8127,7,12),(0x916c9,7,43),(0x182d31,7,47),(0x89592,7,54),(0x536f0,7,56),(4010,8,8),(9349,8,9),(8259,8,10),(8371,8,11),(8479,8,12),(3254,9,9),(9278,9,10),(9090,9,11),(8177,9,12),(4079,10,10),(8230,10,11),(8456,10,12),(4220,11,11),(8962,11,12),(0x3a3288,11,35),(0x18aa34,11,54),(4434,12,12),(0x28a27,13,34),(0x402e3,13,54),(66141,24,25),(0x3b8b9,24,34),(0xf367c,24,35),(0x3d3a2,24,46),(0x3011e,25,34),(89961,25,43),(0x7e25c,25,48),(0x61deb,25,54),(0x6a677,26,34),(10106,28,40),(0x97b78,29,34),(0x116948,29,36),(2104,29,39),(0x7f436,29,48),(0x3344e,29,51),(31653,29,56),(44561,30,34),(2535,31,54),(8625,32,36),(6645,32,40),(60780,32,46),(52534,34,38),(64241,34,39),(15168,34,41),(0x4ba98,34,44),(0x22c370,34,57),(0x273a28,35,36),(8245,35,39),(28680,35,40),(0x1c177,35,43),(0x5b892,35,48),(0x1c1258,35,54),(0x160b5e,36,52),(0xa1f51,36,55),(0x6e9919,36,57),(95714,39,45),(16492,40,45),(9741,40,53),(24124,40,55),(2697,40,57),(0x67cd7,43,45),(0x74027,43,51),(0xc6c31,43,57),(0x8aa59,45,54),(0x2aa5a,46,46),(19513,46,50),(0x56b08,46,52),(0x455fc,46,54),(0xe905e,48,48),(11007,48,52),(0xcdb40,48,54),(0xf19fd,48,57),(0x12c1c6,51,57),(0x856f2,52,54),(0x6b519,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(35302,![3,-4,2,1,-4,1,1,-1,-1,1,1,3,-1]),(452,![27,-40,-9,-18,16,7,7,23,6,-15,-10,-40,8]),(625,![20,3,-36,-6,6,-3,-3,6,-26,40,19,6,13]),(72,![40,4,-22,1,16,-14,-14,-36,31,-31,30,14,-15]),(868,![15,-2,9,6,-28,7,7,15,-11,2,-9,40,-8]),(313,![5,26,-3,10,18,-14,-14,-17,-32,-6,-27,16,40]),(1464,![7,-14,12,1,6,-1,-1,-20,4,-40,11,10,-3]),(573,![12,40,27,-36,-22,-2,-2,-7,-8,-11,-6,-21,-15]),(1681,![25,-16,-26,-40,15,15,15,-8,-16,6,-2,6,0])]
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
theorem conclusion : AffineWireTree.Solves t14370 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14370

namespace W113Vega13.C00.N14371
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14371
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14371.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x29cd3550df684d8a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xca94f04fc655822,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x5ad02101bc770e4,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,0x1b7ab94dbfa6d3ce,0x1001010201110,[.raw 2 0x1f77f57 12 0x133020137012e012d022208]⟩,⟨2,0x8011eec1973a18e,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0xb9bd264553c42d2,0x1001012110001,[.raw 2 0x1f775fd 12 0x13701360130020708013102]⟩,⟨2,0x1780d6e3cf6719d6,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x4e7520e4420c5ee,0x110101210001,[.raw 2 0x35dddfd 12 0x137012e012d022208013302]⟩,⟨2,0x26198e05ce4794a,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1370133012e06012d02]⟩,⟨2,0xf2a2065dfcaa83a,0x110102001110,[.raw 2 0x35dff57 12 0x13102013701360130020708]⟩,⟨2,0x4c23f4954650d92,0x2010010001111,[.raw 2 0x3df7f55 32 0x1360207b6304b2e4b2c0b2a03280b2706a02401be1d01dc183c1350120adf17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14371.length) := [(0x2bd82711c8bcdf40,3,16),(0x16b936bc150b38e40,3,36),(0xc174621491158cac,4,34),(0xd5e0f81e0516648,7,20),(0x1bf777b6b0fda9c,7,24),(0x85589ecac3ca613c,7,29),(0x589fa654d7875238,7,34),(0x10cc5147859b91d16,7,53),(0xc2b2a858eafec6ce,7,54),(0x1f8ccde401d79c0f4,11,35),(0x31332c961eccdb94,11,54),(0x8eec651e688ab28,13,25),(0x44977e754f1d4650,13,34),(0x2bf239ca6ab1b570,13,48),(0x2fab2951cb264eec,13,54),(0x435f34975dd72ea6,14,45),(0x213967ad3593d628,15,34),(0xfecf09fd5524394,16,35),(0xaee4d9ee9de5354,16,54),(0x493d2a69763a742,22,45),(0xd206ede31b41228,24,24),(0x16d9b1f26f0ffcbc,24,25),(0xc57a2434972f1ff4,24,34),(0x11319d08c714157fc,24,36),(0x8d1b14bc0af47b2,24,43),(0xe04e068bad3d3a6,24,55),(0x2acc1b4e5adc6904,24,57),(0x523697b4f3196fc,25,25),(0x15c4a358b7d04214,25,29),(0x643029f5c6f957e8,25,34),(0x4160b1c091e63b6,25,48),(0x2bd62246e1cf4c06,25,54),(0x10a17bdff826db5c,26,34),(0x4b8c7c323cc8a2ae,26,48),(0x6dc95280675861c,27,35),(0x27eccf0c61618ee6,27,55),(0x29ea89700ff8b38,29,29),(0x2b9d6ab2c7b14b78,29,34),(0x6e0fd78c067ba560,29,36),(0x333c951cf899610e,29,43),(0x115231e867cc694e,29,46),(0x1fff4c2006683d28,29,48),(0x2075e26082613ebe,29,51),(0x51eee171499a1f50,29,57),(0x2e4cf76ca6316368,32,34),(0xd2b3abebe46062,32,40),(0x1fbd2388ed455922,32,57),(0xabc7a0a78e5bdc,33,34),(0xe9262574da22a64e,34,45),(0x672e3f300d91e512,34,52),(0x25b48427bdecaead0,35,36),(0x3ae8f3b618c66250,35,37),(0xbaa3171390c2552,35,40),(0x562668a2fb1a98a,35,42),(0x190e99613afdb76ec,35,43),(0x734c30a3166bfacc,36,52),(0x559a599fd69547e,38,57),(0x2641d6cbd041168,39,45),(0x1765f5ae5dbc07,40,40),(0x28704883e413887,40,52),(0x6cb242769b7e987,40,53),(0xe3adfc80515a2a,40,55),(0x31ec6b15c437ab7,42,45),(0x777f1e955d676,42,55),(0x4d4bf49bbfc02491,43,51),(0x49eaf000e59043cb,45,48),(0x4a10e5b09159ac22,45,56),(0x113a89ee16cf9ed2d,45,57),(0x1dd3e3ad618dbb5,46,46),(0x19253a96ac39a54c,46,54),(0x65d1a8ba989f5433,48,48),(0x243ad28a75f9d6fd,48,52),(0x3288b086814e26a9,48,53),(0x9ef195894b77614a,48,57),(0x5c67aa5f8d20d31f,51,51),(0x32c191b13c0dde2d,52,54),(0x21fa917d850ecb5c,52,56),(0xcc5b179e289c19bc,52,57),(0x723dddc4ecc39d50,53,57),(0x514e05cfe2273c6d,54,54),(0x80da0290c2c179e6,54,57)]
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
theorem conclusion : AffineWireTree.Solves t14371 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14371

namespace W113Vega13.C00.N14373
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14373
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14373.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,94712,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,7924,0x1000100121100,[.raw 2 0x1fdf75f 10 0x132020137020a020706]⟩,⟨2,0x2157b,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,39130,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,15431,0x1011012000011,[.raw 2 0x1d77ff5 21 0x12b02053705360a3205300a230220061f02180f11]⟩,⟨2,48294,0x111011020011,[.raw 2 0x3575ff5 10 0x137020a020706013202]⟩,⟨2,24853,0x110101010021,[.raw 2 0x35dddfd 10 0x1370224020a06013302]⟩,⟨2,36448,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d0201360132012b020308]⟩,⟨2,39456,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,4169,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x1d0f4,0x110101001120,[.raw 2 0x35ddf5f 14 0x1310201370132012b022202070a]⟩,⟨2,0x2a434,0x1001010101120,[.raw 2 0x1f7775f 10 0x1330201370224020a06]⟩,⟨2,0x21772,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1360132012b020308012d02]⟩,⟨2,0x1e399,0x101001020011,[.raw 2 0x377dff5 10 0x137020132020a020706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14373.length) := [(14362,0,0),(29457,0,1),(29006,0,2),(29886,0,3),(29252,0,4),(29758,0,5),(29683,0,6),(28956,0,7),(28974,0,8),(30232,0,9),(29311,0,10),(28789,0,11),(30187,0,12),(14389,1,1),(29327,1,2),(29043,1,3),(30105,1,4),(29429,1,5),(29443,1,6),(29833,1,7),(29257,1,8),(29682,1,9),(29100,1,10),(28950,1,11),(29692,1,12),(14544,2,2),(29588,2,3),(29504,2,4),(29586,2,5),(29642,2,6),(29140,2,7),(28999,2,8),(30042,2,9),(29307,2,10),(28867,2,11),(30029,2,12),(14399,3,3),(29884,3,4),(29231,3,5),(29280,3,6),(30024,3,7),(29594,3,8),(29204,3,9),(29207,3,10),(0x1c66a1,3,11),(29035,3,12),(0x4e187c,3,36),(0x1b4cb,3,40),(0x8759f,3,46),(0x578aa,3,47),(0x3d9f9,3,48),(0x144f17,3,51),(14293,4,4),(29473,4,5),(29489,4,6),(28790,4,7),(29678,4,8),(29129,4,9),(29833,4,10),(29895,4,11),(28947,4,12),(0x24a9d,4,34),(14589,5,5),(29248,5,6),(29601,5,7),(29524,5,8),(28982,5,9),(29439,5,10),(29770,5,11),(29163,5,12),(14601,6,6),(29603,6,7),(29539,6,8),(29035,6,9),(29409,6,10),(29725,6,11),(29197,6,12),(14400,7,7),(29285,7,8),(29698,7,9),(29693,7,10),(29493,7,11),(29701,7,12),(0x73042,7,46),(14352,8,8),(30195,8,9),(29067,8,10),(28699,8,11),(30541,8,12),(14042,9,9),(29790,9,10),(30705,9,11),(28188,9,12),(0x284763,9,36),(14533,10,10),(28862,10,11),(29914,10,12),(0xccc4d,10,36),(13995,11,11),(30528,11,12),(0x2831c9,11,35),(13816,12,12),(30566,13,34),(0xa4347,14,35),(0xc1af9,16,35),(0x2e990,17,34),(55712,22,43),(0x5ef8b,23,34),(0x6921e,24,34),(0x2d398,24,35),(0x1d1ec,24,36),(6963,24,40),(0x20e21,24,48),(0x28c38,24,55),(83014,25,34),(0x38227,27,34),(0x7dd0d,27,36),(61451,28,36),(0xa0b75,29,36),(8506,29,40),(0x2ebea,29,48),(0x45169,29,55),(44201,30,48),(13223,32,40),(14319,34,38),(31280,34,41),(49587,34,52),(0x2a6a32,34,53),(0x1866a7,34,55),(24956,35,39),(0x3d413,35,43),(0x33b923,35,47),(0x117257,35,48),(0x198407,35,51),(40893,36,38),(168,36,40),(0x8356a,36,52),(0xaf0df,36,53),(0x14467f,36,55),(37178,38,43),(14633,39,43),(11572,40,43),(88195,40,50),(43533,40,53),(5843,42,49),(0x83be4,43,45),(0x35527,43,48),(0x138742,43,53),(0x1eb0b6,43,55),(30386,46,46),(0x96d1c,46,50),(18556,46,51),(19710,46,53),(0x5f654,46,55),(0x55100,47,49),(0xe83b5,47,51),(0xacc4d,48,55),(0x14e8b0,50,50),(0x310dc,50,53),(0x116133,50,55),(0x8d072,53,55),(84214,54,54),(0x18ed7,54,55),(0x833f8,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1014,![10,5,2,13,10,-19,-19,-2,-25,-21,-4,31,40]),(236,![22,-31,8,-35,40,-9,-9,39,0,-5,-20,-13,-2]),(1095,![21,9,17,-6,-10,-9,-9,5,25,-36,13,35,-40])]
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
theorem conclusion : AffineWireTree.Solves t14373 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14373

namespace W113Vega13.C00.N14377
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14377
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14377.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1be38,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,62020,0x110201000110,[.raw 2 0x35fdfd7 8 0x13a02012f020704]⟩,⟨2,0x2aa3e,0x110101000210,[.raw 2 0x35ddff7 10 0x13a0201350134013306]⟩,⟨2,0x2ec29,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,37833,0x1010010201111,[.raw 2 0x1df7f55 16 0x1390132012f012d012b02230c013602]⟩,⟨2,37171,0x1001010111201,[.raw 2 0x1f7757d 10 0x1350134013306013a02]⟩,⟨2,45309,0x110101010201,[.raw 2 0x35dddfd 10 0x13a0135013406013302]⟩,⟨2,0x1eb45,0x1001010101210,[.raw 2 0x1f77777 10 0x13302013a0135013406]⟩,⟨2,47607,0x1010010201110,[.raw 2 0x1df7f57 16 0x1390132012b0223080136012f012d06]⟩,⟨2,25129,0x101101210000,[.raw 2 0x375ddff 16 0x1360201390132012f012d012b02230c]⟩,⟨2,81043,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1360132012b020308012d02]⟩,⟨2,57708,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d0201360132012b020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14377.length) := [(11114,0,0),(23009,0,1),(21759,0,2),(22369,0,3),(23431,0,4),(22521,0,5),(23006,0,6),(22529,0,7),(22649,0,8),(21829,0,9),(22532,0,10),(22088,0,11),(21585,0,12),(0x53d58,0,45),(10894,1,1),(23580,1,2),(22784,1,3),(21432,1,4),(22376,1,5),(21541,1,6),(22380,1,7),(22098,1,8),(23454,1,9),(22349,1,10),(23337,1,11),(24220,1,12),(11018,2,2),(22486,2,3),(23058,2,4),(22657,2,5),(22689,2,6),(21854,2,7),(22571,2,8),(22112,2,9),(22683,2,10),(21705,2,11),(21932,2,12),(11212,3,3),(22498,3,4),(22456,3,5),(22516,3,6),(22312,3,7),(22471,3,8),(22502,3,9),(22553,3,10),(22383,3,11),(22416,3,12),(0x39bbfd,3,34),(99442,3,40),(0x3cae5c,3,46),(0x146020,3,53),(0x1542c7,3,56),(11166,4,4),(22249,4,5),(22201,4,6),(23378,4,7),(22273,4,8),(22528,4,9),(22085,4,10),(23445,4,11),(23014,4,12),(11256,5,5),(22529,5,6),(22573,5,7),(22531,5,8),(22589,5,9),(22506,5,10),(22525,5,11),(22427,5,12),(11310,6,6),(23197,6,7),(22611,6,8),(22545,6,9),(22357,6,10),(22961,6,11),(22521,6,12),(11617,7,7),(22747,7,8),(21620,7,9),(22313,7,10),(22297,7,11),(21250,7,12),(11282,8,8),(22635,8,9),(22483,8,10),(22644,8,11),(22489,8,12),(11335,9,9),(22897,9,10),(21845,9,11),(22374,9,12),(0x25d00b,9,35),(0x73113,9,57),(11289,10,10),(22656,10,11),(22967,10,12),(10957,11,11),(21629,11,12),(11114,12,12),(0x72b8e,14,35),(30770,15,57),(92739,20,48),(0x19bcb,20,57),(0x3bd99,21,57),(0x9878f,22,35),(7227,22,48),(0x36120,22,51),(0x5cc23,22,57),(14711,24,40),(0x35c2e,25,46),(0x93a5d,26,34),(96,26,40),(36754,26,46),(25009,27,57),(67316,28,56),(0xb61e3,29,35),(0x3bcf8,29,36),(15790,29,40),(0x2a2fe,29,48),(93540,29,57),(0x1507d4,32,36),(92515,32,48),(0x2fa1e,32,57),(61507,33,46),(0x162f04,34,45),(0x296ca6,34,50),(0x1e57ee,34,51),(0x1885ae,34,52),(0x3d6680,34,53),(0x1fc73,35,40),(0x146512,35,43),(0x77a49,35,46),(0xe55a3,35,47),(0x12ece6,35,48),(0x199c0a,35,58),(0x2fd9c,36,52),(0x1653fb,36,53),(0x56b23,37,57),(7553,40,50),(51683,40,52),(35379,40,54),(0x266e3,43,45),(0x730a7,43,48),(0x53c2d,43,49),(0x9588f,43,52),(0x237cdb,43,53),(0x2aba1,43,58),(0x5410d,45,45),(0x9e947,45,46),(0x4365d,46,48),(93574,46,49),(0x71d72,46,50),(0x46a16,46,53),(0xcdfa8,47,53),(0x75f66,47,56),(0x656ff,48,48),(0xce457,48,51),(0x740c9,48,53),(69864,48,57),(0x4e236,48,58),(0x92501,53,57),(54275,54,54),(0x877df,54,56),(0x28a28,54,57),(67014,55,56),(70905,56,57),(0x188da,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(917,![17,24,0,-2,40,-23,-22,1,-23,-21,-10,22,22]),(314,![26,-40,30,4,-30,-4,-17,19,-7,20,-9,31,34]),(292,![16,-29,-9,-4,19,2,18,40,6,-24,-13,9,-30])]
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
theorem conclusion : AffineWireTree.Solves t14377 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14377

namespace W113Vega13.C00.N14378
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14378
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14378.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1ba181c99cf4,0x1001020111001,[.raw 2 0x1f7f57d 10 0x13a020139012c012b06]⟩,⟨2,0xa0ae3775ad2,0x1001010112001,[.raw 2 0x1f775fd 6 0x13a02013102]⟩,⟨2,0x71f52c813c,0x1001010110201,[.raw 2 0x1f775fd 12 0x13a0138012d020908013102]⟩,⟨2,0x7114d39096a,0x1000100121100,[.raw 2 0x1fdf75f 23 0x132020a3a0a390535053305300a2d0220061d02190f13]⟩,⟨2,0x17d584ea2044,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x17245633668,0x1021010110001,[.raw 2 0x1f775fd 8 0x135022204013102]⟩,⟨2,0x71cae7432f6,0x1010010201111,[.raw 2 0x1df7f55 16 0x1390132012f012d012b02230c013602]⟩,⟨2,0x1a7015ad6be,0x110101020110,[.raw 2 0x35ddfd7 27 0xa390a380535053305310530052d02210220041d02190f17013a02]⟩,⟨2,0x35e2df0cf5c,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013a02]⟩,⟨2,0x507710f8686,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x7ddf8358d8,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1360132012b020308012d02]⟩,⟨2,0x9bf3d87498,0x110101200110,[.raw 2 0x35ddfd7 27 0x23380a362831052d0a2b012a3c231422021f0a1e0a1d4117013a02]⟩,⟨2,0x133d996dc8c4,0x110102001110,[.raw 2 0x35dff57 10 0x13102013a012c012b06]⟩,⟨2,0x975fe027d48,0x101101210000,[.raw 2 0x375ddff 16 0x1360201390132012f012d012b02230c]⟩,⟨2,0x4eb576f3e32,0x101101211000,[.raw 2 0x375dd7f 14 0x1360203040132012d012b022208]⟩,⟨2,0x40619afe820,0x110012001111,[.raw 2 0x35f7f55 12 0x12d02030401360132012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14378.length) := [(0xd3d9de1b43c,14,14),(0x5961269eb2a,17,48),(0x319db3a04c54,18,57),(0x827ae13912a8,20,35),(0x1cb7d885c1a2,20,49),(0xfe14408220a,20,56),(0x3cd6cf63bb58,22,35),(0x13473ccb7d20,22,45),(0x1041b133353a,22,51),(0x1616c8464a7a,22,53),(0x25d09ad91c6a,22,56),(0x7d437eca224c,22,57),(0xb8aefd36f46,23,57),(0xd24963e39c,24,48),(0x22701106329c,25,35),(0x1e1c691da5e4,25,43),(0x241898226d14,25,48),(0x74085b8e120,26,29),(0xd7ed2bffaf14,26,34),(0x17d063231b1c,26,43),(0xc2fc32d8c1a,26,46),(0x19119cb76d50,26,47),(0x36839f2a3dc6,26,48),(0xa55022f144c,28,48),(0xf2c4999d728,28,56),(0x11c4fa70724c,29,29),(0x843d775df258,29,35),(0x99d51d88fcc,29,48),(0x227789221014,29,51),(0x7d2704226f2,29,52),(0xa7deb5ff0d2,29,56),(0x19f47ca98474,31,56),(0x21e43fc8d738,31,57),(0x1e12df4af97e,32,43),(0x988480f1016,32,48),(0x1836daba0ea4,32,51),(0x168736345bba,32,57),(0x7598ba380a4,33,34),(0x3acad7e9b02e,33,46),(0x1e356f3cfe5c,33,47),(0x80729988c16,33,56),(0xcf03d0f796a,33,57),(0xfb9a6014cb74,34,53),(0x180eb5806c406,35,46),(0xa9c9f8cdb42,35,51),(0x1fe4a9a783cc,35,57),(0x35352ed4d77e,36,54),(0x455da87aa8a,38,49),(0x14d7954dc26,39,56),(0x64f6c2d39aa,40,54),(0x466893edc00,40,57),(0x178625ade4e,42,56),(0x4b156fac12e9,43,45),(0x265578ba7f4a,43,51),(0xc347abfe573e,43,53),(0x5d2ddc5940fe,43,57),(0x2c872cb9078c,45,46),(0x3695a63313ec,46,46),(0x942e7838992,46,48),(0x904e4e7d29e,46,50),(0x345eec57ffec,46,57),(0x78042d8fe937,46,58),(0x17037dc61c00d,47,53),(0xe590e685d808,47,56),(0x5814ee821855,48,48),(0x141524e99137,49,50),(0x454405ed56c8,49,56),(0x428b9af3f96d,50,51),(0x92efd85b08e6,50,57),(0xd70afff3732,51,51),(0x16b84ed43911,53,57),(0x3cd39d5525d7,54,54),(0xa7b35e64aec9,54,55),(0x16fa3490b7bd,55,55),(0xb134c8637f5,57,58),(0x2cb73cb37313,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t14378 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14378

namespace W113Vega13.C00.N14385
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14385
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14385.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,96876,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13202013e0136012d06]⟩,⟨2,0x3d6c1,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202013d012d012b06]⟩,⟨2,0x39eba,0x1001010112001,[.raw 2 0x1f775fd 6 0x13a02013102]⟩,⟨2,30558,0x1001010110201,[.raw 2 0x1f775fd 14 0x13e013a01380136012d0a013102]⟩,⟨2,65492,0x2101001010011,[.raw 2 0x377ddf5 6 0x13b02013702]⟩,⟨2,13574,0x2010110101100,[.raw 2 0x3dd775f 6 0x13702013b02]⟩,⟨2,61549,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13c0139013106012d02]⟩,⟨2,45064,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x1390201310222020706]⟩,⟨2,0x1c483,0x110102001110,[.raw 2 0x35dff57 29 0x131020f3a0a39053805370a3605350530142d052b0419021804172819]⟩,⟨2,82217,0x1012010001111,[.raw 2 0x1df7f55 6 0x13e02013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14385.length) := [(10885,0,0),(20323,0,1),(20798,0,2),(22328,0,3),(22485,0,4),(20953,0,5),(20962,0,6),(20928,0,7),(22604,0,8),(20826,0,9),(21361,0,10),(20677,0,11),(21688,0,12),(10859,1,1),(22747,1,2),(22361,1,3),(20370,1,4),(21161,1,5),(21114,1,6),(21751,1,7),(21769,1,8),(20949,1,9),(21408,1,10),(22236,1,11),(20833,1,12),(0x57cdd,1,48),(11128,2,2),(21669,2,3),(19975,2,4),(21334,2,5),(21305,2,6),(21376,2,7),(21021,2,8),(20897,2,9),(22431,2,10),(21115,2,11),(21458,2,12),(10928,3,3),(20449,3,4),(20895,3,5),(20887,3,6),(21931,3,7),(21467,3,8),(21089,3,9),(22447,3,10),(21583,3,11),(20719,3,12),(0x2807b,3,29),(0x6a72c,3,46),(0x2e1960,3,56),(11362,4,4),(21593,4,5),(21580,4,6),(21327,4,7),(21157,4,8),(22061,4,9),(20622,4,10),(21156,4,11),(21557,4,12),(0x6e95b,4,61),(10897,5,5),(21796,5,6),(21428,5,7),(20948,5,8),(21820,5,9),(20535,5,10),(22142,5,11),(21066,5,12),(10889,6,6),(21463,6,7),(20914,6,8),(21818,6,9),(20558,6,10),(22125,6,11),(21063,6,12),(10443,7,7),(21527,7,8),(20833,7,9),(21803,7,10),(21091,7,11),(21476,7,12),(10777,8,8),(21170,8,9),(22415,8,10),(20591,8,11),(21483,8,12),(10733,9,9),(20829,9,10),(21221,9,11),(21749,9,12),(11035,10,10),(21226,10,11),(21283,10,12),(11318,11,11),(20409,11,12),(11116,12,12),(0x7dbaa,13,35),(74485,13,49),(0x5ad69,13,57),(21104,14,51),(0xc38ee,16,35),(0x19f7b,20,34),(0x3562f,22,45),(0x92b65,24,34),(0x27348,25,61),(89545,27,51),(0x13cb5d,29,34),(0x28578,29,35),(0x9ad6b,29,36),(9314,29,40),(0x82a44,29,43),(46649,29,46),(0x76faf,29,47),(0x707ba,29,48),(0x2ca6a,29,49),(7826,32,36),(3047,34,43),(0x3f6e6,34,45),(0x313d5e,34,49),(0xf1047,34,53),(0x186ceb,34,56),(0x262264,34,60),(0x52fc8,34,62),(0x23df44,34,63),(0x4d5cd,35,46),(0x363d5,35,56),(0x140f60,35,61),(0x30d22,36,54),(0xa0c52,36,56),(0x20968,36,58),(0x4d622,36,63),(72918,40,58),(7825,40,60),(9624,40,63),(0x1549f0,43,45),(0x65c3b,43,56),(0x1181de,43,58),(0x241fa4,43,63),(90389,45,48),(94641,45,49),(0x224bc7,45,61),(0x3e358,45,62),(0x1e87d,46,46),(0x1ff94e,46,49),(0x98ea6,47,56),(0x3dc96,47,60),(0x1a75ff,47,63),(0xf9f13,48,51),(99154,48,60),(30207,49,56),(0x1f104b,49,60),(0x1c6fff,49,63),(0x457c3,51,55),(37900,51,56),(0x5f066,51,57),(14705,52,60),(16452,54,55),(0x67d0a,54,56),(0x1e497,54,60),(0x3c3eb,55,56),(0x5b561,55,63),(0x27630,56,60),(0x9e319,56,61),(0x2067e5,58,61),(0x10f123,58,62),(0xb2037,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(68984,![1,1,1,1,2,-3,-3,-3,-3,0,0,4,4]),(462,![20,-24,27,-16,-11,-19,-19,40,8,26,-22,24,-13]),(812,![35,-16,-6,11,9,-25,-25,3,29,-8,22,-40,20]),(165,![29,2,-28,31,17,1,1,1,11,-13,4,33,-40]),(714,![40,33,-18,-32,-16,3,3,11,-34,14,24,-7,-5]),(3648,![11,-32,-34,-27,40,12,12,-9,-7,18,-30,-6,11])]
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
theorem conclusion : AffineWireTree.Solves t14385 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14385

namespace W113Vega13.C00.N14386
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14386
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14386.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0xba5b23e31fda4b980a2c6,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202013d012d012b06]⟩,⟨2,0xe25ecd3abdfd7468bba8,0x1000200110100,[.raw 2 0x1fff5df 14 0x13802013f013e0136020702030a]⟩,⟨2,0x4319a0c70b5f323c87d0,0x1001010112001,[.raw 2 0x1f775fd 6 0x13a02013102]⟩,⟨2,0xe61861890f64d0950c30,0x1001010111002,[.raw 2 0x1f7757f 25 0x13a020f3f05390a3805340a31052d0221041b0216020e1e15]⟩,⟨2,0x46478474e13d8e6379ee,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13202013e0136012d06]⟩,⟨2,0xe58269a0d5a2e01b754e,0x1000210111100,[.raw 2 0x1ff755f 12 0x132020704013f013e013606]⟩,⟨2,0x26404f6fcbb305f485194,0x110101010021,[.raw 2 0x35dddfd 8 0x13f020404013302]⟩,⟨2,0x2145dc0b40ba194bdb6c,0x110201000011,[.raw 2 0x35fdff5 22 0x13f02012a01290128012701261421141a461801af11]⟩,⟨2,0x17e0e2ff7be2238f38b08,0x2001010111001,[.raw 2 0x3f7757d 27 0x13a02143f0a3b323823310a2e0a2b0127022104100c0e040d4617]⟩,⟨2,0x7dd8d07a62c3f533f2a8,0x1001010201110,[.raw 2 0x1f77f57 28 0x133027d3f643a7d387d2d03290228322232200a1d281c0a1901fa17]⟩,⟨2,0x69e6952e79d2992902e4a,0x1001010101120,[.raw 2 0x1f7775f 8 0x13302013f020404]⟩,⟨2,0x374018287399dfcc2e3c6,0x110101210001,[.raw 2 0x35dddfd 28 0x7d3f643a7d387d2d03290228322232200a1d281c0a1901fa17013302]⟩,⟨2,0x255400dba769daafc801e,0x2111001000011,[.raw 2 0x357dff5 12 0x13f013e0130060132020704]⟩,⟨2,0x5d0ffd2e43f4f725c7ae,0x2100100111100,[.raw 2 0x37df55f 10 0x13d0132012d06012b02]⟩,⟨2,0x2e61edec513b977d9e898,0x1001012110001,[.raw 2 0x1f775fd 29 0xf3a0a39053805370a3605350530142d052b0419021804172819013102]⟩,⟨2,0xc9f16fe919617672f78,0x2011011000011,[.raw 2 0x3d75ff5 10 0x12b02013d0132012d06]⟩,⟨2,0x3fbd7140086edc52325ce,0x110101200110,[.raw 2 0x35ddfd7 29 0x323f7d384b31192d322c022a032701c823281e321d141601fa17013a02]⟩,⟨2,0x43536fbcfe069c82c8f64,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x4dcbdca87ee5d3b99c96,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13c0139013106012d02]⟩,⟨2,0x26371c371c3143268ed2a,0x110101001012,[.raw 2 0x35ddf77 16 0x13f020304013e013a01380136012d0a]⟩,⟨2,0x4999a04a4725d452b2be,0x210011000111,[.raw 2 0x3df5fd5 6 0x12d02013d02]⟩,⟨2,0xa28c6bc116ca0cf524f6,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013c0139013106]⟩,⟨2,0xec9dbd867dff2b22922e,0x2101001010011,[.raw 2 0x377ddf5 6 0x13b02013702]⟩,⟨2,0x9aa7cb4db7249eff3df6,0x1001011210001,[.raw 2 0x1f75dfd 31 0xf3a0a39053805370a3605350530142d052b04190218041728190131022204]⟩,⟨2,0x17688211b65ad07236a44,0x1011010001211,[.raw 2 0x1d77f75 6 0x13e02012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14386.length) := [(0x1127af84bb347be3784ea,4,40),(0x4685f91d4439136fad164,13,13),(0x2f3a125c02003a211392c,13,14),(0x9e5135181c8ca1be427c,13,22),(0x79baecb2a0cf02c5787f6,13,48),(0x83d85582e77b5bd963502,14,45),(0x22da25fc6adae0abcdce4,14,59),(0x6a780b0dfb304c0274c,15,15),(0x80c9ebcb069d65565c24,15,16),(0x2f6bb6b1b09e907cb9c1c,15,33),(0x34ca80dd944369b00eb4c,15,52),(0x439858e84bb141a08969c,16,62),(0x1fdbcdd022ace65114370,17,48),(0x43b547b28bb75fbd8958c,18,48),(0x45482357e1fdb6e2916be,19,56),(0x6fc8e729759ecd7cbbb00,20,24),(0x1a6bc50b3562c3a33dc98,22,25),(0x106ff059f61fabb7fe3b6e,22,45),(0x76d0c27d16b3a646ac6dc,24,24),(0x19c1ff967e99456392f40,24,32),(0x1bef5c351919fcf161e4,24,39),(0x10262b370c8ff6667d9c6,24,40),(0x1eb5fa6248ed4499ee328,24,54),(0x210f55f26a31da44d9070,24,56),(0x57189afcbc5f86d4400dc,25,29),(0x111b014de7fe8fd11247f2,26,48),(0x11624ce7a97fd91a56f30,26,56),(0x1d45b251e4db5b02b25a0,29,30),(0x95508084ce80d00dc5e0,29,31),(0x98c447744ec5516f278d8,29,44),(0x794ca831422589d5cac36,29,54),(0x278798109acdc131103058,29,63),(0x1266c12f4946ab8389760,31,32),(0x671cea1d258695b71224,32,38),(0x6f474dd561ce2065db74,32,39),(0x52d3e01ac128cf8f477a6,33,46),(0x5b4ccc5c8264993a52130,33,52),(0x16305550776d1c9be0e51a,33,63),(0xb752d29677cae379d792,34,42),(0x14018e7d85d4e32735c74,35,38),(0x384982fcc204cc06e717c,35,39),(0x1c59189a7fd35d4c1c51e,35,40),(0x11c03e9857a32dec391da,35,41),(0xedebb09e374793d97a7,38,46),(0xa3ecdecaeac857076e95,38,49),(0x1be428fed78cc96b15322,38,54),(0x3736ec3a4e24b7570120,38,58),(0x684f49a1a0adeaf45c0a,38,61),(0x868b0cb80694f67c68a30,38,63),(0x6eda6425cbd5213b8ff4,39,45),(0x1614ea27b67f28801b51f,39,51),(0x11fe5ec372c0729b8449,39,56),(0x18356bfbe56f5bb043899,40,45),(0xe69c4501d4ff48441c63,40,53),(0xba257ad7eb220cce8460,40,56),(0x211f6a205a339ad8b13bb,40,58),(0xc4d3bfc7f594ca31ae4b,40,62),(0x1b981342ee4d99adab04,41,45),(0xa439f4509945586d1875,41,51),(0x68c6bd9054159f0d0995,41,56),(0x1745e389c6b3aa935c850,42,45),(0x9fe2fb2ce27ff0d06c7e,42,56),(0x9ebe208b205a3a77336a,42,58),(0x40eccb33fc6b3fc41af2,42,62),(0x12814e0d65494dec99624,52,52)]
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
theorem conclusion : AffineWireTree.Solves t14386 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14386

namespace W113Vega13.C00.N14387
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14387
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14387.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x134a343b7a023dcba8,0x2001010111001,[.raw 2 0x3f7757d 14 0x13a02013d01380131012d012b0a]⟩,⟨2,0x49393ffe22e727e078,0x1001010112001,[.raw 2 0x1f775fd 6 0x13a02013102]⟩,⟨2,0xfa770723e137fe3e30,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202013d012d012b06]⟩,⟨2,0x679577c366b0941552,0x1001012110001,[.raw 2 0x1f775fd 21 0x53e053a1e391e2d052b01280a190c183c11013102]⟩,⟨2,0x3d719f99286cbee336,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x4526cea3d63611edfc,0x100102111100,[.raw 2 0x37df55f 25 0xf3e0a3a0539053414310a2d0220021a041802111915012b02]⟩,⟨2,0x106f1c42a8e17fd7a54,0x1001010201110,[.raw 2 0x1f77f57 27 0x133020a3e053905380535052e0f2d14241422021d061c02161917]⟩,⟨2,0x832b79cc3026ca6c0,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013a02]⟩,⟨2,0x402c9cfd531fb75c90,0x2110101000110,[.raw 2 0x35ddfd7 14 0x13d01380131012d012b0a013a02]⟩,⟨2,0x37105fbccababb3e7c,0x110101210001,[.raw 2 0x35dddfd 27 0xa3e053905380535052e0f2d14241422021d061c02161917013302]⟩,⟨2,0x716e1457256a128006,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13c0139013106012d02]⟩,⟨2,0x789ccd82bfd3bda7ba,0x2101001010011,[.raw 2 0x377ddf5 6 0x13b02013702]⟩,⟨2,0x12ba418e229ff8bc,0x2010110101100,[.raw 2 0x3dd775f 6 0x13702013b02]⟩,⟨2,0x5a4693320d1ae4831e,0x1011012000011,[.raw 2 0x1d77ff5 25 0x12b020f3e0a3a0539053414310a2d0220021a041802111915]⟩,⟨2,0xd3e8fe14c958301b4,0x1010010201111,[.raw 2 0x1df7f55 16 0x13a01320131012d012b02220c013602]⟩,⟨2,0xa051b1596a2981f98,0x1011012000111,[.raw 2 0x1d77fd5 31 0x539053805350a31052d0a2b021b021a02180216020e1417013e013a013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14387.length) := [(0xf02f9621a0ae385fa0,13,22),(0x6ddedf4c0acc3d0758,13,43),(0x6d7512806803ec6162,13,51),(0xf00d464a0ba04012dc,13,59),(0x24d2386a3518b533864,14,45),(0x21a6c5cbbecc09648e6,14,62),(0x688eaca7de96596fda,15,47),(0x15759df33adf862762,16,50),(0x88b7922015cc2df44,16,51),(0x905eb64b56e371beae,18,56),(0x1ad345833f5e8292262,18,58),(0x4c3b4345c38d8fe6a,19,58),(0x5e0a197f689a2c9d6e,20,51),(0x241d605c4b6307c734,21,29),(0x843e29ecf529e26f60,22,34),(0x3d986fce7c4bb48dfa,22,45),(0x421f14f67a94f137b0,22,53),(0x21ffda5b8870f24a3ce,22,56),(0x7f8e9d92541987040,23,29),(0x196fd340100b6ea98,24,31),(0x2d946ac5a73843cccd0,24,34),(0x47eaba0cfac85b704c8,24,36),(0x7dab29760efc43ab6,24,42),(0x2b9f3e340211895a0c6,24,43),(0x155238c40000f41a1ea,24,47),(0x2c92cec9dca3d85eb5e,24,62),(0x17ed99c44b7bf595b62,25,51),(0x7546954798818554dc,26,34),(0x30e82a32f6531566d8,26,43),(0x86b25fe737fea7d94,26,47),(0xb693505ffe1e798616,26,56),(0x1da71e1fdeb41263fe0,26,61),(0x22ef8c1c1798b593ec,28,29),(0x122323dd13cc60903f0,28,56),(0x202317ee389969a01c,29,31),(0x61e7b9c47440de0e0,29,39),(0x1268ce088b9b919816,29,40),(0xf9fb89c9616a46ad2,29,42),(0x10816699d1cc705f17c,29,43),(0xc8716be8751ff5b5e,29,55),(0x31ad2e1d18e83003c0e,29,62),(0x82254b7125eadbd548,31,32),(0x16f02fbafcaa260668,31,33),(0x14d508d12e756773a5e,31,52),(0x865a539a3f58018e0,32,40),(0x274d1abe83ece69eb52,32,47),(0x17904f4e5b0e62168a8,32,49),(0x4ed3f1c0bb1908beee,32,55),(0x265d5bd5a1f4b7abccc,32,62),(0x57930b8bc12f5ceed8,34,38),(0xa4177f57264f38a88,35,39),(0x4d37b75b407f1e4f68,35,40),(0xf06eab464185886e5,38,49),(0x3d4c6e2ec08588119,39,45),(0x21c58a8866d2797047,39,51),(0xf02402ee46d8a2f33,39,56),(0x325cf82fa888c8a52c,40,45),(0x2bc985c5e097ae776c,40,53),(0x32477e8d84d4915599,40,58),(0x4e0b7cc24d6ca01e3,41,51),(0xc56af788312bb3e45,42,45),(0x11bc20b7e0baecd182,42,58),(0x1f34f8de89dd264ec2e,45,47),(0x1e4d01cd7c392d6af4b,46,46),(0x753af99633af8170b8,46,48),(0x112ad2e3e1afe98925c,46,52),(0xb3af8db5b629af7b5d,46,59),(0xeb2ee712e96b1d3206,47,58),(0x6d99529c8b9f939f42,48,48),(0x2de4a52e3ee8474ab6f,48,62),(0x3c099a08318f9026cd,49,62),(0xe844b23cc4f8d3e440,51,51),(0xf39177ed67b2e28579,52,56),(0x298eecdad5f3c149524,59,59)]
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
theorem conclusion : AffineWireTree.Solves t14387 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14387

namespace W113Vega13.C00.N14388
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14388
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14388.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x22330acc9ea9548ca,0x1001010112001,[.raw 2 0x1f775fd 6 0x13a02013102]⟩,⟨2,0x884648b23422753b2,0x1001012110001,[.raw 2 0x1f775fd 29 0x143d143a0a390538053605300a2c01280a1904180217060e3c19013102]⟩,⟨2,0x89a0016c31cdb7c14,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0xf71714f4ee953b6fe,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x1149d5620efbe1e26c,0x1001010201110,[.raw 2 0x1f77f57 31 0x13302143d0f39053805340f30052e142d01283c243c2206200a1d061c3c1b]⟩,⟨2,0x74195b8a44b9eda0a,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013a02]⟩,⟨2,0xa431083fe3659b45e,0x2101001010011,[.raw 2 0x377ddf5 6 0x13b02013702]⟩,⟨2,0x19b245078b6433e3e,0x2011011000011,[.raw 2 0x3d75ff5 15 0x12b02013801340133012e020b020b]⟩,⟨2,0x3aa55739f398ec840,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x6b30eab5b8fb270b0,0x2010110101100,[.raw 2 0x3dd775f 6 0x13702013b02]⟩,⟨2,0x71cf1bb21d18e9a4,0x1001102110000,[.raw 2 0x1f5f5ff 19 0x13c0139013801360131012b020d012d020304]⟩,⟨2,0xcd8ec79c001f5b588,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13c0139013106012d02]⟩,⟨2,0x30d292490467ff362,0x110102001110,[.raw 2 0x35dff57 29 0x13102143d143a0a390538053605300a2c01280a1904180217060e3c19]⟩,⟨2,0x4866ae3799a26999e,0x110101210001,[.raw 2 0x35dddfd 31 0x143d0f39053805340f30052e142d01283c243c2206200a1d061c3c1b013302]⟩,⟨2,0x6dc2dfe1ae9f345e,0x1010010201110,[.raw 2 0x1df7f57 16 0x13d0133012e0222080136012f012d06]⟩,⟨2,0x14c4a3085fdadacd2,0x1101210001,[.raw 2 0x3f5ddfd 16 0x13d0136012f060133012e012d022208]⟩,⟨2,0x2b85c6a5de69232c,0x101101210001,[.raw 2 0x375ddfd 16 0x136012f012d06013d0133012e022208]⟩,⟨2,0x4f7a452c28fe7123e,0x1010012000111,[.raw 2 0x1df7fd5 29 0x193d053b053a053905380a32052e0a2b021f0410040e1e170136020304]⟩,⟨2,0x1c028251e55e49dc8,0x1010010201111,[.raw 2 0x1df7f55 29 0x193d0a3b0a3a053405320a2e1e2414230a220e1606100a032d19013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14388.length) := [(0x1b0d75e911063c8ff4,11,31),(0xafabddee9fd8cbe58,13,34),(0x588c4f4bfc911e4de,13,48),(0x20fafdef78df75bfa,13,51),(0x7d05226857a2aa4a04,14,34),(0x2462b7e553a8c26788,14,45),(0x119f4cd68a9e989368,14,46),(0x1f83b9337f4610284a,14,58),(0x47754adff251950dbe,14,61),(0xb36e19af717c46522,15,46),(0xbba1d588b1a89a392,16,51),(0x4c1d40082e4b226fc,16,58),(0x1154f10856df31d810,20,34),(0xb3989e808965c1a84,22,34),(0x31b6461a44daf083e2,22,46),(0x80e889d4be620fd14,22,56),(0xf14b33df0c5305852,22,58),(0x21d1012b8db51436f8,22,60),(0x14c5792f3d1fe3916,22,61),(0x4ec927f85db33943bc,24,34),(0x8b21b5a335ea37a4a8,24,36),(0x8ee305a42fb4bdba,24,39),(0x1b0b81a8e78bf75bf2,24,43),(0x151f34c357697261c6,24,57),(0x1dbc193a898e7946a,25,58),(0x33b15d745c34f0ee38,26,34),(0x475192c520ced4096,26,56),(0x11639d98a1d247436,28,56),(0x1a63438de4214a8db0,29,34),(0x257b860baa332d042,29,39),(0x17ee305b90cbfea14,29,40),(0x1e69e63ee98928aa,29,42),(0x261b9355159c3dd430,29,54),(0x2252d5f376845e69cc,29,55),(0xb2cbc2fde88cb4e1a,29,57),(0x3bea58836151ddd7c2,29,61),(0x5f2b0395d7c4d51fa,31,49),(0x5a088665f4315d716c,32,36),(0xafa8773e0c173062,32,40),(0x219713dcb3b9260ca8,32,47),(0x9af527a1821164216,32,54),(0x2b37a178d586997a4,33,46),(0x48779086715aa634,34,38),(0x531e4644adc0ed7a,34,40),(0x4aed23dc06af0e842,34,42),(0x2da90149762c858fd6,36,52),(0x4395866a88b38a06,38,48),(0x5a2e52d3b44fec727,39,48),(0x4f6395ab657918ac4,39,61),(0x2e1c948fdd24a87bc,40,48),(0x1cca492741a083822,40,52),(0x977ce6227cce0b9fb,40,58),(0x2dfcf909a5b3eb19b,40,61),(0x25758e06a98a6a640,41,58),(0xaa141b3759efe916,42,58),(0xb7777893317d9689,42,61),(0x302fd1f27feac28d4e,43,51),(0x244ce54c6fc9437a48,43,61),(0x1b500932e1d889ffbf,46,46),(0x10e9141fd1d188555b,46,52),(0x2f6e5a0c560e6b1887,47,61),(0x70bbd1f5bdcb055af,48,48),(0x23a593ce08961b6c4a,48,54),(0x19cce17f3fb4911a64,48,59),(0xe1b9a7e37dbc92589,48,60),(0x68c1a16947272bd439,51,51),(0x4754589126d08a825d,51,56),(0x9a074edd7e27a8c7d,51,60),(0x4d550723d1c22c5ce3,56,58),(0x9eeec30a10452c7d0,58,58),(0x1799b2b7dadb2775a0,58,59),(0x996bdb06eb28d66e5b,59,59)]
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
theorem conclusion : AffineWireTree.Solves t14388 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14388

namespace W113Vega13.C00.N14389
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14389
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14389.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2a77e1e0006df381c2a78,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x21c4ce65f9296d942cde6,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0xb82b9d6c0125267ec3b0,0x1001010112001,[.raw 2 0x1f775fd 6 0x13a02013102]⟩,⟨2,0x1cb0ebd2e602b520c3cfe,0x1001010111002,[.raw 2 0x1f7757f 21 0x13a021e3c14380a310a2f012a02210c1f081d4111]⟩,⟨2,0x4439f2f6626b179f3534,0x1001012110001,[.raw 2 0x1f775fd 29 0xf3a0a39053805370a3605350530142d052b0419021804172819013102]⟩,⟨2,0x2153a3e40d3f239cb9e8e,0x1001010201110,[.raw 2 0x1f77f57 31 0x13302373c0a3a0f38143614350f2d02286e245a220e200a1d0a1c0a19691b]⟩,⟨2,0xa1c90d5fa600227f312c,0x1001010101210,[.raw 2 0x1f77777 31 0x1330201c83c7d3864356434192e322d032802260a20281f3c1d3218029319]⟩,⟨2,0x60ed8fea712d8ef9f2fe,0x110101210001,[.raw 2 0x35dddfd 31 0x373c0a3a0f38143614350f2d02286e245a220e200a1d0a1c0a19691b013302]⟩,⟨2,0x3eeb8955bfe6cda3edaa,0x2010110101100,[.raw 2 0x3dd775f 6 0x13702013b02]⟩,⟨2,0x229332e7aef4308b11a2e,0x2101001010011,[.raw 2 0x377ddf5 6 0x13b02013702]⟩,⟨2,0x47c7feaf7e62bb1bf5e4,0x2011011000011,[.raw 2 0x3d75ff5 15 0x12b02013801340133012e020b020b]⟩,⟨2,0x57bddd1952de09484a5e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xe3c84c0b31be7a89b7aa,0x110112001110,[.raw 2 0x35d7f57 8 0x131020704013902]⟩,⟨2,0x1ad9a8778f7884fad0048,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14389.length) := [(0x26fffaee10301e3108364,7,39),(0x3061bf062efeb3c1c836c,11,25),(0x8a4ed0075f3a8be4906cc,11,33),(0x1ec1be2a925466714b820,13,46),(0x4f73755d54f1da24ed050,13,51),(0x12f507becb74e29d4d22c,13,58),(0x931e4fc94dd0ed449efa,13,59),(0x95c8dc62e7d7a4f6cf078,13,60),(0x5633bb3a2a525a4f4261c,14,34),(0x7af3941f76fee256df04,15,16),(0x1aedf64e9741e9c407600,15,34),(0xc56f9694453f54a8cda0,15,36),(0x3b336d6fdf317f86e978e,15,47),(0x1d93596879f8653bcc792,15,58),(0x3a209497f8c9f1cfbef4,16,46),(0x45c470e94ec65ac742e0,16,60),(0x48934ff0cd4c5fdc1aa0,20,24),(0x164b033067b71abcf89b4,20,34),(0x49a26c235fbf641c169f2,20,43),(0x178a78015aeec194e8c14,22,56),(0x278c09006d3306670738,23,29),(0x798f7cfb8b3adda28418,24,29),(0xae1d3f48a4dda15147cc,24,31),(0xc43db301887e672520360,24,34),(0xf4d460710307cb4cdca4c,24,36),(0x56ffb953f063cbce8d8,24,39),(0x20f715fa971af5752128,24,40),(0x1477f13c6dea9d8f719c,24,42),(0x5307581661ea0de516a28,24,43),(0x47e080d4ec4031c167ae6,24,47),(0x5604223d789ff2e849c2,25,46),(0x1007f150fc2830482f250,25,47),(0x1553b575d6f1a01f515ba,25,48),(0x5611c9273ba23b36cb168,26,34),(0x36ed5e14d585748f9b50,26,46),(0x2576fa32585356297050,26,58),(0x40dafe682ee04eadcf552,28,56),(0xa19fa2fd6eff0679efa18,29,36),(0x5186838d47c888ff24a,29,39),(0x670191ed0f6c4c388d80,29,40),(0x13c700337d8bff7124e4,29,41),(0x84d03f69c6369dff14c38,29,43),(0xafc73d231b376c23f3db8,29,54),(0x6d86c3a3958772bd2c53a,29,55),(0x14d1d909d422246fb1456,29,56),(0x312930e2dd4585442072e,30,46),(0xb3767d14691845897470,31,31),(0x10087066bd4a397cc53bc,31,45),(0x14198dceb41a4f0de04b6,31,52),(0x76dda1fbdf635eac802b0,31,60),(0x279147e6d0006a930f72,32,40),(0x2c9216a16ba9a4bfb6d42,32,46),(0x379b3a4ed53c63422ee42,32,47),(0x2adeec873df6f27acf98,33,46),(0xa450cc5d0a87a1a7d396,34,38),(0x1354855d9c172c38b2284,35,39),(0x3144db2a7c062d7dafca,35,40),(0x65a0f21634dfae630dcfc,35,46),(0x17e12e69c60029c1f004a,36,38),(0x57dd826c348b18bc294b,39,45),(0x7fd1c82f2a3db45ca944,39,51),(0x592570586ace7df72193,39,53),(0x8ae0fb0a12565e45185b,39,54),(0xbe1260391a7bf8ad73b8,40,45),(0x25aa599bc4b135bb0e02,40,53),(0x221a048159ac63358150f,40,58),(0x56358278053c47183152,40,60),(0x568e03b0155b28bf5ae6,41,51),(0xc7a605e93650a4277157,41,58),(0x14cd1a335db50d4730a52,41,60),(0x59641343316a850f03c7,42,60),(0x22ddd4024ded8e411a090,43,53),(0x81c032b7af15efdd59821,45,47),(0x5a00b60261ec502d2a8e9,46,46),(0x51c65385a9b524567faab,48,59),(0xca9059d2857b99707093,49,54),(0x580ccbc1035c97647aa5b,54,54),(0x94a53cf2b9380d5df953b,59,59)]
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
theorem conclusion : AffineWireTree.Solves t14389 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14389

namespace W113Vega13.C00.N14390
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14390
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14390.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xf0902f7be0a9c3596,0x1001010112001,[.raw 2 0x1f775fd 6 0x13a02013102]⟩,⟨2,0xd13a4a5be5bd12b96,0x1001012110001,[.raw 2 0x1f775fd 31 0x53b143a23390a380a3605350a30322d0a2b01280e190c180617641b013102]⟩,⟨2,0xfa06c3b9fa576c4f4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0xcc8510f9a06fa028a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xed5ad7489271cb30e,0x1001010201110,[.raw 2 0x1f77f57 29 0x133020a3b1e3905340530052e1e2d01283c240a23322208200e1d3c19]⟩,⟨2,0x11bc7fef39db800868,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13b020130012f012d020108]⟩,⟨2,0xa14a425a9cc5351b8,0x110102001110,[.raw 2 0x35dff57 31 0x13102053b143a23390a380a3605350a30322d0a2b01280e190c180617641b]⟩,⟨2,0x7b123ef520ed7602,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013a02]⟩,⟨2,0x395b067f21ef77fc,0x2110101000110,[.raw 2 0x35ddfd7 12 0x1380131012b020b08013a02]⟩,⟨2,0x113e3ce3c5e0c89f76,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1360132012b020308012d02]⟩,⟨2,0x23d5a2e13267d9c8e,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x7c72b02dd24050440,0x110101210001,[.raw 2 0x35dddfd 29 0xa3b1e3905340530052e1e2d01283c240a23322208200e1d3c19013302]⟩,⟨2,0x44e7ce88382730330,0x1010010201111,[.raw 2 0x1df7f55 14 0x132012d012b022202030a013602]⟩,⟨2,0x215d1de951765ca78,0x2011011000011,[.raw 2 0x3d75ff5 15 0x12b02013801340133012e020b020b]⟩,⟨2,0x4cdf45ff18ddf2d62,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0xce667e5dedb32ba,0x1101001210011,[.raw 2 0x177ddf5 12 0x130012f012d020108013b02]⟩,⟨2,0xa6c4cd38016ad7ec,0x1010012001111,[.raw 2 0x1df7f55 12 0x132012d012b020308013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14390.length) := [(0xdff52fbc0dcc13e034,4,47),(0x1e243a987f6dc6adc,11,33),(0x5676bd0d784b50bbc,13,22),(0x17800962b707c88f68,13,34),(0x5eb8b334ec9869de6,13,47),(0xb5a807e795771c912,13,51),(0x12345c00eecc2b41f8,14,34),(0x2f1954ee8926c6687c,14,45),(0x3d9ecd52e07fdee34,14,58),(0x68753db1b3a9edb00,14,59),(0x7efce0906333aaf72,16,50),(0x3612cb2bf885fb0172,16,51),(0xf74028784331a39c4,18,48),(0x3ce87a409e51d731e,18,52),(0x1ae6f852519f0312ee,18,58),(0x3cc5fd26389b2a52c,19,29),(0xd258797bca866ad12,19,48),(0x18b944d7f00b5fd680,19,56),(0x149ef1d2d887c8d30,22,29),(0x12459c1defe670a3e0,22,34),(0x2fa0f885c51bc66b58,22,46),(0xdc15ac12fbe3ed54a,22,58),(0x4d6352922e5b2f25a,22,59),(0x79176711e410d4c9e,23,48),(0x7d9b7f3c53448538f8,24,34),(0x32cb55297ff7c03bc4,24,35),(0x441c775ee92626b420,24,36),(0x164e47065d394233b0,24,47),(0x33c4c4b6c00de89e46,24,49),(0x3547f22a895545d9ea,24,57),(0xe8948915d66b98190,25,29),(0x31b302db9abf4fdfb8,25,51),(0x42cdf3bf1d74ad5f2,25,56),(0x85d53d191b0c94344,26,34),(0x38e07f7ce84b10cae,26,47),(0x30ac68935676483014,26,51),(0x91b989c19712db412,28,56),(0x850e858aca2ae6f62,28,59),(0x670fec6e6e2e48094,29,30),(0x7fe6e6d2276ae9710,29,32),(0x3190c45f3e2469cd4,29,42),(0x566c4f85f481ec884,29,52),(0x16b8e4ec6916e865a,29,56),(0x26d625dcfe9e4cc218,29,59),(0x318d30d69e9ea3d06,31,48),(0x5605714be7fe178884,32,36),(0x29b4c4b1c8179352b8,32,46),(0x9ead246c0eb08c50,32,47),(0x31a400bce135642a54,33,34),(0x2d7417fe5ad408dcfc,33,36),(0x30c469441c5a905420,33,46),(0xd171294b86889f8a,34,38),(0x407cb04c3d8bc8d930,34,53),(0x6e6a21a6251983646,39,48),(0x178f23fd59a9e2304,39,56),(0x54c7d8022056a3134,39,59),(0x39586aa1ab43c8f6b,40,45),(0xa23b615bfd415acef,40,58),(0x465fd272942f3aec8,41,48),(0x5383464c6181b28d,41,56),(0x419257c5ccce5a7c0,41,58),(0x56fbbc98df5255a97,42,45),(0x62b02d06f02e3ffea,42,58),(0x36a9ec48c0884764f,42,59),(0x2f250079b5ee61314b,43,53),(0x2c08508f546b95c13e,45,47),(0xe9efa39dc982b6677,46,46),(0x34f0a4fdd556503801,46,58),(0x1f6e357a17bd947c64,48,54),(0x17cbb43a5050441f75,49,54),(0x411891548744fa8ef2,51,56),(0xb2a170ab07bfb9e29,52,52),(0x6a30fae74a0d3a6f9a,56,58),(0x776259ac2fd4cde342,59,59)]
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
theorem conclusion : AffineWireTree.Solves t14390 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14390

namespace W113Vega13.C00.N14393
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14393
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14393.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,82980,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x3d2ff,0x1001010200110,[.raw 2 0x1f77fd7 23 0x13b0205350534052e1e241e23021f021d061c0a031913]⟩,⟨2,22249,0x1001010100210,[.raw 2 0x1f777f7 10 0x13b0201350134013106]⟩,⟨2,0x261b5,0x110101000210,[.raw 2 0x35ddff7 10 0x13a0201350134013306]⟩,⟨2,2179,0x110201000110,[.raw 2 0x35fdfd7 8 0x13a02012f020704]⟩,⟨2,0x32ab7,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,39002,0x110101011201,[.raw 2 0x35ddd7d 10 0x1350134013106013b02]⟩,⟨2,0x1a447,0x1001012110001,[.raw 2 0x1f775fd 8 0x139020704013102]⟩,⟨2,45425,0x1001012111001,[.raw 2 0x1f7757d 10 0x1390207020306013a02]⟩,⟨2,41992,0x2110010000111,[.raw 2 0x35f7fd5 12 0x13c0201360132012b020308]⟩,⟨2,44331,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13c020136020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14393.length) := [(3408,0,0),(7500,0,1),(8480,0,2),(7572,0,3),(7206,0,4),(7298,0,5),(7538,0,6),(7367,0,7),(8322,0,8),(7359,0,9),(7031,0,10),(8124,0,11),(7392,0,12),(3337,1,1),(7488,1,2),(7610,1,3),(6774,1,4),(8032,1,5),(7966,1,6),(7913,1,7),(7568,1,8),(7465,1,9),(8309,1,10),(7718,1,11),(7280,1,12),(3157,2,2),(7580,2,3),(7867,2,4),(7957,2,5),(7682,2,6),(7955,2,7),(6574,2,8),(7836,2,9),(8439,2,10),(6796,2,11),(7741,2,12),(3772,3,3),(7546,3,4),(7528,3,5),(7561,3,6),(7532,3,7),(7558,3,8),(7547,3,9),(7577,3,10),(7568,3,11),(7528,3,12),(0x8adcf,3,13),(0x7b776,3,15),(0x7a420,3,22),(0x125961,3,24),(0x7ae2a,3,26),(0xbf013,3,34),(43672,3,40),(0x1caa60,3,48),(0x1240f8,3,53),(0xc40ca,3,60),(3324,4,4),(8104,4,5),(7799,4,6),(7783,4,7),(7699,4,8),(7520,4,9),(7944,4,10),(8051,4,11),(7301,4,12),(46250,4,48),(0x3fa1e,4,60),(4153,5,5),(6569,5,6),(7223,5,7),(6987,5,8),(7831,5,9),(6362,5,10),(7904,5,11),(8215,5,12),(3942,6,6),(7383,6,7),(8210,6,8),(7351,6,9),(7527,6,10),(7387,6,11),(7301,6,12),(3664,7,7),(7839,7,8),(0x256756,7,9),(7092,7,10),(7647,7,11),(7603,7,12),(70108,7,22),(3162,7,40),(0x1ec3ce,7,47),(0xeefea,7,51),(0xf195b,7,59),(3725,8,8),(7566,8,9),(8601,8,10),(6834,8,11),(7301,8,12),(3774,9,9),(7255,9,10),(7850,9,11),(7655,9,12),(0x43a297,9,34),(0x3fb7e,9,46),(3342,10,10),(7727,10,11),(7406,10,12),(3580,11,11),(7857,11,12),(0x2af2b,11,34),(0x1744b2,11,35),(3855,12,12),(0x68224,13,43),(14927,13,47),(0x486f5,13,51),(51470,13,60),(83365,22,46),(0x1cd07e,24,34),(0x226410,24,36),(6376,24,40),(0xb0284,24,43),(0x6aac1,24,48),(0x47ae9,25,48),(0x5026e,25,60),(0x1f0fc,26,60),(0x287ba,28,46),(8516,29,40),(0x3510e,29,48),(8065,31,32),(14447,31,45),(0x56f60,32,36),(0x7a0f1,34,34),(0x157702,34,35),(18183,34,40),(0x15f871,34,48),(0x13c714,34,52),(0x1b5fda,34,53),(0x43170,34,60),(0x32a65a,35,36),(7069,35,39),(1996,35,40),(0x1b5338,35,43),(0x232d9,35,48),(0x189f04,35,51),(0x1c7a63,35,54),(0x2071d8,35,60),(0x9c8cc,36,45),(0xe6bc0,36,52),(0x2ad55f,36,53),(88393,40,45),(55972,40,52),(56840,40,53),(6179,40,54),(0x2dd10,45,55),(0xd945a,45,58),(0x19457,45,60),(0xa3dc0,46,48),(0x8446f,46,52),(5265,46,57),(0x2c1f2,46,58),(47342,48,50),(0xb5b80,48,53),(77273,51,59),(47059,54,55),(38794,58,58),(0xe887e,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(805,![15,36,-13,0,40,-21,-13,-10,-8,5,-20,-19,13]),(949,![28,-11,-40,0,1,14,10,14,-27,8,35,-20,1]),(359,![27,-27,-3,0,22,4,-5,-27,10,-40,2,17,3]),(209,![4,5,-3,0,-4,-40,25,2,26,-10,20,-12,-18])]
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
theorem conclusion : AffineWireTree.Solves t14393 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14393

namespace W113Vega13.C00.N14395
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14395
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14395.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x30d4a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x24f2b,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x39753,0x1001010200110,[.raw 2 0x1f77fd7 23 0x13b0205350534052e1e241e23021f021d061c0a031913]⟩,⟨2,8920,0x110101011201,[.raw 2 0x35ddd7d 10 0x1350134013106013b02]⟩,⟨2,67455,0x110102000110,[.raw 2 0x35dffd7 10 0x13a0201390207020306]⟩,⟨2,71317,0x110101000210,[.raw 2 0x35ddff7 10 0x13a0201350134013306]⟩,⟨2,70415,0x1001102111000,[.raw 2 0x1f5f57f 31 0x3c3c053905331e32142f1e2e1e2b012708190218021302120811731b012d02]⟩,⟨2,16744,0x110102001110,[.raw 2 0x35dff57 8 0x131020139020704]⟩,⟨2,1900,0x1102111000,[.raw 2 0x3f5f57f 8 0x13c02012d020c04]⟩,⟨2,32730,0x1001012110001,[.raw 2 0x1f775fd 8 0x139020704013102]⟩,⟨2,69668,0x1001012111001,[.raw 2 0x1f7757d 10 0x1390207020306013a02]⟩,⟨2,50827,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x139020131020704]⟩,⟨2,13575,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013c02]⟩,⟨2,9753,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14395.length) := [(8416,0,0),(16107,0,1),(16121,0,2),(16554,0,3),(15482,0,4),(17028,0,5),(16967,0,6),(17375,0,7),(16545,0,8),(16944,0,9),(17391,0,10),(16542,0,11),(15528,0,12),(8137,1,1),(17078,1,2),(17163,1,3),(15905,1,4),(16679,1,5),(16796,1,6),(15988,1,7),(17316,1,8),(16109,1,9),(16816,1,10),(16507,1,11),(15515,1,12),(8628,2,2),(17065,2,3),(17267,2,4),(15990,2,5),(16203,2,6),(15926,2,7),(16600,2,8),(16079,2,9),(15506,2,10),(16509,2,11),(16993,2,12),(9105,3,3),(16122,3,4),(16377,3,5),(16360,3,6),(16725,3,7),(16349,3,8),(16482,3,9),(16371,3,10),(16226,3,11),(16228,3,12),(0x440ba,3,13),(72793,3,40),(0x187156,3,46),(0x122af8,3,47),(0x34cc4,3,48),(0xe4ae4,3,53),(0x29ca05,3,59),(0x46a646,3,61),(7677,4,4),(17019,4,5),(17032,4,6),(16483,4,7),(16682,4,8),(16483,4,9),(17157,4,10),(17242,4,11),(15552,4,12),(0x3006c,4,34),(9064,4,40),(8177,5,5),(16292,5,6),(16744,5,7),(16152,5,8),(16730,5,9),(16340,5,10),(16366,5,11),(17217,5,12),(8127,6,6),(16681,6,7),(16112,6,8),(16666,6,9),(16279,6,10),(16306,6,11),(17164,6,12),(8672,7,7),(16507,7,8),(17382,7,9),(16042,7,10),(15873,7,11),(16435,7,12),(3085,7,40),(0x1d9c9e,7,47),(7790,8,8),(16280,8,9),(16939,8,10),(16923,8,11),(17410,8,12),(8656,9,9),(16118,9,10),(16241,9,11),(16535,9,12),(8504,10,10),(15981,10,11),(16769,10,12),(8146,11,11),(16818,11,12),(0x385179,11,35),(46987,11,52),(52874,11,55),(7571,12,12),(31368,13,43),(0x3365b,13,48),(0x8f8cb,13,51),(0x20f7f,15,34),(0x8ed8e,23,34),(0x256ee,27,34),(34500,28,34),(0x727bd,29,36),(8935,29,40),(2828,31,40),(53669,31,45),(42285,31,46),(43521,32,36),(47688,34,38),(25498,34,41),(0x264909,34,47),(0x1b5fbd,34,53),(0x927ae,34,54),(0x1bd9c,34,56),(0x789bd,34,60),(0x38fb11,34,61),(3738,35,43),(0x1c0cf2,35,46),(0x1bb8a8,35,47),(0x2eb064,35,59),(15587,36,40),(0x6a230,36,46),(0x6bbda,36,53),(0x4c71b,36,60),(0x5eddbd,36,61),(60402,40,45),(23866,40,46),(19014,40,52),(20955,40,53),(22889,40,60),(0xc4a91,43,53),(0x1158ad,43,61),(0x70f36,45,55),(0x68697,46,47),(0x1366b4,46,52),(0xf4d18,46,53),(0x1f30d,46,55),(0xcb052,46,60),(0x71f0e,47,48),(0x2ff21,47,60),(0x64782,47,61),(90435,48,48),(0xfcbec,48,53),(0x655d0,48,61),(0x3a4cc,52,55),(0x22bae,52,58),(0x29b23,52,59),(0x3d35a,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(115,![3,32,-22,1,40,-12,-12,10,-2,-7,-22,-8,18]),(72139,![2,-2,0,0,1,0,0,0,4,-2,-1,-3,-2]),(730,![25,-18,-12,0,-4,7,7,40,-11,38,-22,-5,-5]),(382,![13,-10,-29,-40,6,3,3,-4,3,-2,25,4,6]),(281,![30,23,-21,39,-15,-4,-4,9,-5,-7,40,-11,-8]),(1425,![26,18,-15,0,30,-17,-17,-5,-18,-1,-9,-9,40]),(2468,![40,-5,5,0,-9,-4,-4,-4,7,-16,11,13,-12]),(744,![9,-23,-10,0,23,4,4,-21,40,0,-31,-25,-11]),(454,![25,-17,-24,0,-10,10,10,40,-10,33,-4,-16,-4])]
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
theorem conclusion : AffineWireTree.Solves t14395 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14395

namespace W113Vega13.C00.N14396
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14396
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14396.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x123d3a9bd2cda16418dd2a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x25345c827ca64f806cc3e,0x1000210111100,[.raw 2 0x1ff755f 10 0x132020704013d020904]⟩,⟨2,0x182f004b518f7e3a68566,0x110101010021,[.raw 2 0x35dddfd 8 0x13d020404013302]⟩,⟨2,0x952da3915cd590b14378,0x110101011021,[.raw 2 0x35ddd7d 10 0x13d0204020306013b02]⟩,⟨2,0x46e188df4cb672b62500,0x1001010110201,[.raw 2 0x1f775fd 10 0x13b0135013406013102]⟩,⟨2,0x211ca4d68caf79eb10702,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x47a56105a37319ea61026,0x1001012110001,[.raw 2 0x1f775fd 8 0x139020704013102]⟩,⟨2,0x1ca00c7527c01409a7f2e,0x2011011000011,[.raw 2 0x3d75ff5 15 0x12b02013801340133012e020b020b]⟩,⟨2,0xce71dafead60c3d8644,0x2011011001011,[.raw 2 0x3d75f75 10 0x12b0203040138020b04]⟩,⟨2,0x3073b5b5aa48643faa096,0x110101210001,[.raw 2 0x35dddfd 31 0x7d3d4b38323532344b2d0129042801962232200a1d141c1e1901fa19013302]⟩,⟨2,0x1b0af60f17260e2937510,0x110101001021,[.raw 2 0x35ddf7d 10 0x13d020304013b020404]⟩,⟨2,0x48c8b9bc67fe8b37094f6,0x110201000011,[.raw 2 0x35fdff5 22 0x13d02012a01290128012701261421141a461801af11]⟩,⟨2,0x3284ed7140ee7a687fa3a,0x110201000110,[.raw 2 0x35fdfd7 8 0x13a02012f020704]⟩,⟨2,0x1cd94932c4d1279d674b8,0x110101001210,[.raw 2 0x35ddf77 10 0x13102013b0135013406]⟩,⟨2,0x17ed62f032967707a6b90,0x111201000011,[.raw 2 0x357dff5 10 0x13d0209040132020704]⟩,⟨2,0x587652977e7092307bb50,0x1001010101120,[.raw 2 0x1f7775f 8 0x13302013d020404]⟩,⟨2,0x1a5302645de2db4be6380,0x1001010200110,[.raw 2 0x1f77fd7 25 0x13b020a3d053c05370534012814230a220821022002191e15]⟩,⟨2,0x2905743d825de76c73aaa,0x1001010201110,[.raw 2 0x1f77f57 31 0x133027d3d4b38323532344b2d0129042801962232200a1d141c1e1901fa19]⟩,⟨2,0x20a06096b95fc3eae3d12,0x1102111000,[.raw 2 0x3f5f57f 8 0x13c02012d020c04]⟩,⟨2,0x1a076c3d9248351b4f308,0x101101210000,[.raw 2 0x375ddff 14 0x136020132012d012b022202030a]⟩,⟨2,0x37743fa5aa8b615949c6,0x111011001211,[.raw 2 0x3575f75 10 0x12d0209020306013802]⟩,⟨2,0x24f484c24ef57bf775d1a,0x110012000111,[.raw 2 0x35f7fd5 31 0x12d023c3c053905331e32142f1e2e1e2b012708190218021302120811731b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14396.length) := [(0x289f66f477f55d371f124,3,40),(0x704cd91686e3bde5ff540,13,13),(0x213dcf205c2be9919aae4c,13,35),(0x5d47f2a16bded29c2664a,13,46),(0x2cf18ddb8f1e8648c8218,13,48),(0x36c86b693f413c336aae0,13,61),(0x8a53a8624cef168d2ab5c,14,35),(0xc7570bed9f120f9f09286,14,45),(0x30006999b63efd8b19a12,14,52),(0x11be003a230381b9b5ab06,14,61),(0x10853e28466db74bef97c,15,15),(0x30645406472b99d10f90c,15,31),(0x6f8183d44999d0b251e3c,15,50),(0xa76097cac6ae99cd2212c,15,52),(0x481850352742737334504,16,24),(0x1acda21f2d9ebe443c140,16,46),(0x69d414f27023aa90db740,16,53),(0x33ffc0a5dc0274141f300,17,46),(0x79900515b6d7c890650c,18,35),(0x3d1af606b1b21253cd988,18,48),(0x425c56a1a939ae9d734ea,19,48),(0x1fb4ab4135eb2e506bf0c,22,22),(0xcfe4417a3dcdade5670c0,22,45),(0x26e5f96671dc874b9d052,22,51),(0x555ecb6b51271c04002c0,23,34),(0x58b6d529ab65193a4267c,24,30),(0x9773163f692f52506108,24,32),(0x848f72bb7da3197ec72e,24,40),(0x70587c4c7c8d9e51c0432,24,54),(0xe22c16b447c452b60d6f8,24,55),(0x107fbed6a24048b818e60c,24,56),(0x10d18f49158c8f35d54136,24,60),(0x17d628a6e2b392cd7c6286,24,61),(0x46a6e5d1ff4f13c12f634,25,29),(0x9667228d1b9acedb3367c,25,34),(0x5b9f3456b61267273efe4,25,53),(0x24c95016265978e8c2ed74,26,35),(0x40bd79deabe5f9addbee,26,40),(0xa69030810c89537e74090,26,46),(0x4dc0279950a5fcce70022,26,48),(0x19f1c2805bd90f91a845c,26,52),(0x145ef8bf12b9cd71c50b8,29,30),(0x718c437e328d635065cec,29,48),(0x156b9df6ebf6e798e45e8,29,59),(0x8a11454bb6535f0ff68a2,29,60),(0x1154f41836ed3ed2e0c16a,29,61),(0x52a8461625066c432a44,31,32),(0x7a8a56734caf82b7b2d8,32,39),(0x10ae552d4dca95a6f6b3c,32,40),(0x659fec6c6607dec813e84,32,60),(0x3426b4d776fb6c8e5570e0,32,61),(0x38ddcd5375fb8a19abd50,33,46),(0x1839476d3a9d14255ec45c,33,61),(0x1e0bca004d910624a7ed4,34,41),(0x548a4d39d25f3801ac938,35,39),(0x29a5855bb7b41e4277354,35,40),(0x1fcb35a8cabe76d192708,35,42),(0x8d658341f93cfcc08849,38,51),(0x3f639dd5ff408b00cf94,38,59),(0x1ff73217b6e7ed8f80c1,39,48),(0x32a50d93f1afe3360cf6,40,45),(0x1c197c61fcedc8c1a053b,40,52),(0x3ccca8e24f0870176f10d,40,53),(0xca689e50feac91c4923a,42,45),(0x4ff4bb7ea3d3e46dcb91,42,53),(0x2b65f3fdbf51fc88ee75,42,56),(0xb06e85ef1093880c5d3cd,52,52),(0xd63b06b00e9561106b291,53,61),(0xd46da3951a90907d0828,56,56)]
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
theorem conclusion : AffineWireTree.Solves t14396 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14396

namespace W113Vega13.C00.N14398
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14398
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14398.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xa97b62537390706ee6,0x1001010101210,[.raw 2 0x1f77777 10 0x13302013a0135013406]⟩,⟨2,0x2d6d5322c4179869902,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xd3d7368db9577a9ecc,0x110101010201,[.raw 2 0x35dddfd 10 0x13a0135013406013302]⟩,⟨2,0xa8644f1f52c6bd97c,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x13802013b0133012d020908]⟩,⟨2,0x7b0a73a7913fcb8aa8,0x1001010111201,[.raw 2 0x1f7757d 10 0x1350134013306013a02]⟩,⟨2,0xf2244e03a843c24a0c,0x2110101010001,[.raw 2 0x35dddfd 12 0x13b0138012b020b08013302]⟩,⟨2,0x9fe8659117fbf5970,0x1001210100110,[.raw 2 0x1f777d7 27 0x2d3c233805364633052d052b01290a22121d0c1b020d4617013b02]⟩,⟨2,0x2788d27d251e0ccd55c,0x1000210101100,[.raw 2 0x1ff775f 22 0x13c02012a01290128012701261421461d141a01af11]⟩,⟨2,0x71193dad21c51e21c,0x110102001110,[.raw 2 0x35dff57 8 0x131020139020704]⟩,⟨2,0x5093dbd344e406e582,0x110101000210,[.raw 2 0x35ddff7 10 0x13a0201350134013306]⟩,⟨2,0xbb82e33c10468e47a8,0x110201000110,[.raw 2 0x35fdfd7 8 0x13a02012f020704]⟩,⟨2,0x2298731223c4bf6eb8,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x138020904013b0133012d06]⟩,⟨2,0x129905b6ecd1143c714,0x1001012100110,[.raw 2 0x1f777d7 32 0x193c01af3a019639193601c83301962d192b042701263c19321802c517013b02]⟩,⟨2,0x1b6588544f43c030c8,0x1010010201111,[.raw 2 0x1df7f55 16 0x13b01330132012d012b02220c013602]⟩,⟨2,0x6104539a1aebe3eaee,0x1001012110001,[.raw 2 0x1f775fd 8 0x139020704013102]⟩,⟨2,0x2e877d8b0e6d657946,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0xa96fd34ebaf2cc548,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x1360132012b06013b0133012d06]⟩,⟨2,0x886c8a1db6df4f73d0,0x1001102111000,[.raw 2 0x1f5f57f 14 0x13b013601330132012b0a012d02]⟩,⟨2,0x9133cf428544c24510,0x101101210000,[.raw 2 0x375ddff 16 0x13602013b01330132012d012b02220c]⟩,⟨2,0x618f522eeb24a956e0,0x111011200011,[.raw 2 0x3575ff5 16 0x13b01360133012d012b02220c013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14398.length) := [(0xc8eb8dc237123e886c,13,26),(0x3be12831831f4f2838,13,35),(0x2f4eabefeb2003aeed4,13,45),(0x9b4f61ef620272fa74,13,48),(0x121d68ea5d543125a7a,13,50),(0x2fbe555d6c5d83c5362,13,51),(0x842bb4e2867d97d786,13,52),(0xdc210fd77016295836,14,45),(0x31ba5c31dad6ba21288,14,60),(0x1e9bf89655b13f78ac,15,35),(0xcdf6e90121baba1842,15,48),(0x1d46d51ac89426c2c8c,15,51),(0x106c44214e718d4e2b2,15,52),(0x194400bbe44a1d0ba6c,15,59),(0x405944631a4be6fbdaa,15,60),(0x1a6437b7e58b49e5e8,16,24),(0x121fdf4c2760bbcfbe8,16,45),(0xa2a23f83f582417528,16,50),(0x89bf0c4f1bcbce7f62,16,53),(0x5b2b68a5b3714232324,17,35),(0x16e15f050e40847ab14,18,24),(0x801b583b6678ae39dc,18,48),(0x82558a494bc1f43f22,19,56),(0xe768f0850c7d12ca90,22,22),(0x2377173514305553f68,22,34),(0x1c1014a39dff2428254,24,25),(0x37d27287c56de0eca48,24,29),(0xbde17f636ff38ea9e4,24,31),(0x83f867dc66aafa922f8,24,34),(0x5a4afabbd4fe8d6d6,24,39),(0x2729dbb2535aba826bc,24,43),(0x10b5cc9664644020a530,24,60),(0xfcc84bab554e2cbe8,25,32),(0x4e9b33c2a1313e9182,25,48),(0x119623a2fec46357c44,25,52),(0x36c95ea3e8724d2f26,25,59),(0x82c5727c923d79db0,26,26),(0x3d5a96c64a2dd4c09e0,26,34),(0x2ff43e528ef6933032c,26,35),(0x2054e4674fe3bbcc308,26,48),(0xfb75b2b16fea61c5cc,28,29),(0xa1943c9a4800be10ec,29,29),(0x6ea24b53f18938dcfa4,29,32),(0x3a43326978c436f0c80,29,54),(0x81395f7314a45dd3ec,29,57),(0x1378d3eb5284a089e9c,31,32),(0x11c5671eef5c8698fd8,32,36),(0x1b6994fea82ec353fae,32,59),(0xe35efd332a7e7400218,32,60),(0x15a4692ea03e69b944e,33,48),(0x40e65e148b2cbde577c,33,59),(0x739528ce6c0294a4e4,34,38),(0x118d358429054b7ea32,35,38),(0xb835441433c37fe18e,35,40),(0x4099704cd08f82f810,35,41),(0xffa36d26c221bc50dc,35,42),(0x33a058ea7ec2e03e52,38,48),(0x7b8aa196e17a7a26c4,38,51),(0x12a2c40e5125e91b31,39,56),(0x2d5aa51caf264bc390,39,58),(0x3bbf86988d491da295,40,45),(0x34d662e77a8868f750,40,48),(0x6eb20770f48de54207,40,53),(0x6c48448811f60f36ba,40,59),(0x1c6565139eda3ce563,41,59),(0x6d96ee7af9ae0814be,42,45),(0xafe1cfd55670a4310,42,53),(0x24485784814c4a3045,42,56),(0xe5e2b6ae1b228ceb3,46,46),(0x49933b9d250b051cc7e,46,48),(0x186e88b09526ef5be62,52,52)]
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
theorem conclusion : AffineWireTree.Solves t14398 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14398

namespace W113Vega13.C00.N14399
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14399
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14399.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x28d66,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,57644,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,9174,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13202013c020704]⟩,⟨2,93346,0x110101010021,[.raw 2 0x35dddfd 8 0x13c022404013302]⟩,⟨2,47900,0x110201000110,[.raw 2 0x35fdfd7 8 0x13a02012f020704]⟩,⟨2,26615,0x110101000210,[.raw 2 0x35ddff7 10 0x13a0201350134013306]⟩,⟨2,90613,0x110102000110,[.raw 2 0x35dffd7 12 0x13a02013b01390133020708]⟩,⟨2,36950,0x1001012110001,[.raw 2 0x1f775fd 8 0x139020704013102]⟩,⟨2,43148,0x1020110101100,[.raw 2 0x1fd775f 6 0x13702013c02]⟩,⟨2,5552,0x110102001110,[.raw 2 0x35dff57 8 0x131020139020704]⟩,⟨2,16580,0x1001010101120,[.raw 2 0x1f7775f 8 0x13302013c022404]⟩,⟨2,0x229fb,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013b02]⟩,⟨2,18688,0x101101210000,[.raw 2 0x375ddff 16 0x13602013b01330132012d012b02220c]⟩,⟨2,0x2199b,0x1001102111000,[.raw 2 0x1f5f57f 14 0x13b013601330132012b0a012d02]⟩,⟨2,62977,0x121001010011,[.raw 2 0x377ddf5 6 0x13c02013702]⟩,⟨2,6939,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x1390201310222020706]⟩,⟨2,20562,0x111011020011,[.raw 2 0x3575ff5 8 0x13c020704013202]⟩,⟨2,5150,0x110112001110,[.raw 2 0x35d7f57 8 0x131020704013902]⟩,⟨2,2468,0x1010012000111,[.raw 2 0x1df7fd5 14 0x132012d012b06013b0136013306]⟩,⟨2,8264,0x101102110000,[.raw 2 0x375f5ff 14 0x13602013b01330132012d012b0a]⟩,⟨2,711,0x101102111000,[.raw 2 0x375f57f 14 0x13b01360133060132012d012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14399.length) := [(13358,0,0),(28064,0,1),(29089,0,2),(28625,0,3),(28572,0,4),(29319,0,5),(28734,0,6),(26987,0,7),(29838,0,8),(28245,0,9),(27276,0,10),(28054,0,11),(27173,0,12),(13560,1,1),(27509,1,2),(28719,1,3),(27536,1,4),(29251,1,5),(29064,1,6),(28789,1,7),(28858,1,8),(29327,1,9),(29166,1,10),(27700,1,11),(27995,1,12),(13396,2,2),(28870,2,3),(28357,2,4),(28541,2,5),(28536,2,6),(29028,2,7),(27690,2,8),(29369,2,9),(29457,2,10),(27975,2,11),(29588,2,12),(14036,3,3),(28071,3,4),(28214,3,5),(28425,3,6),(28766,3,7),(28308,3,8),(28227,3,9),(28425,3,10),(28565,3,11),(28020,3,12),(13321,4,4),(28911,4,5),(29140,4,6),(29787,4,7),(28663,4,8),(29082,4,9),(29468,4,10),(27986,4,11),(27169,4,12),(0x1925e,4,48),(13762,5,5),(27927,5,6),(28711,5,7),(27503,5,8),(27959,5,9),(28483,5,10),(28949,5,11),(29261,5,12),(13976,6,6),(28126,6,7),(28010,6,8),(27994,6,9),(28082,6,10),(28770,6,11),(29118,6,12),(13182,7,7),(29336,7,8),(27801,7,9),(26759,7,10),(28443,7,11),(28260,7,12),(60519,7,40),(0x367c2,7,43),(0xe1f98,7,47),(0xaf736,7,59),(13555,8,8),(28556,8,9),(29190,8,10),(28778,8,11),(29850,8,12),(13758,9,9),(27541,9,10),(28945,9,11),(28331,9,12),(13423,10,10),(28690,10,11),(28019,10,12),(13989,11,11),(28111,11,12),(0x4a829e,11,35),(0x17e37c,11,59),(13020,12,12),(0x3393f,13,48),(33219,13,59),(0x4dc97,14,34),(30021,14,51),(69553,15,51),(0x22a22,16,35),(67636,22,34),(0x2575e,22,51),(0x15c0db,24,34),(0x1d8fff,24,36),(0x1fc72,24,43),(0x434b7,24,47),(0x680f1,24,48),(15911,24,54),(0x3ca21,24,59),(0x24d3c,25,60),(93264,26,48),(9102,31,38),(57388,31,46),(0xdf33c,34,45),(0xe4bd5,34,51),(0x73f35,34,52),(0x1bbe8,34,55),(0x6c2be,34,56),(0xf26b4,34,57),(0x1a2ef0,34,58),(0x3ab5c3,35,36),(32391,35,39),(81582,35,40),(0x5bbe4,35,43),(0xcb4ed,35,46),(0x39f02f,35,47),(0x31dc6,35,55),(48701,36,38),(0x311574,36,59),(2824,40,59),(25021,40,60),(0x344bc,43,48),(0x6f341,45,58),(0x3a158,46,48),(0xd23d1,46,51),(0x57bf6,46,52),(0x3109a,46,57),(0xf259c,46,59),(0xea47a,47,59),(0x4584d,48,49),(0xf8869,48,51),(0x68522,48,53),(0x96ce8,48,56),(38484,48,60),(0x21858,50,51),(0x12a344,51,51),(0x6c5c8,51,53),(0x3aa63,51,56),(0x40e21,51,60),(0x5b09c,54,54),(0x35bbc,54,60),(0x1186b5,56,59),(0x4b4b2,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(561,![15,33,6,1,40,-26,-23,-17,-21,-22,-18,19,37]),(19102,![1,2,-3,0,4,0,1,3,0,3,-4,0,-4]),(462,![40,-8,-31,0,-13,-13,0,40,-32,17,39,0,29]),(1039,![18,28,40,-25,-26,-16,-2,29,-5,-21,2,17,-31])]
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
theorem conclusion : AffineWireTree.Solves t14399 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14399

namespace W113Vega13.C00.N14402
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14402
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14402.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3703f3147a030,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xa21b4b860448,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x60860716dd50,0x1001010110201,[.raw 2 0x1f775fd 10 0x13a0135013406013102]⟩,⟨2,0xbc018e65ddd0,0x1001010211001,[.raw 2 0x1f77d7d 12 0x139020131012c012b022208]⟩,⟨2,0x939251d9c928,0x1001012110001,[.raw 2 0x1f775fd 10 0x139012c012b06013102]⟩,⟨2,0x1f525f5246542,0x1001010200110,[.raw 2 0x1f77fd7 19 0x13a020539052e052d1e2414230221081c190f]⟩,⟨2,0x29ce7f80a8b0,0x110101011201,[.raw 2 0x35ddd7d 10 0x1350134013106013a02]⟩,⟨2,0x2fa6ed5d67816,0x2001010100110,[.raw 2 0x3f777d7 10 0x13a02012f012e012d06]⟩,⟨2,0x35377f8a30b8,0x2100100111100,[.raw 2 0x37df55f 8 0x132020b04012b02]⟩,⟨2,0x2a04bc9d5350,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013902]⟩,⟨2,0xd77c2edf0108,0x110102001110,[.raw 2 0x35dff57 10 0x131020139012c012b06]⟩,⟨2,0x2c7fb8cc6200,0x110101001210,[.raw 2 0x35ddf77 10 0x13102013a0135013406]⟩,⟨2,0x252bf2de308c0,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13801360232012b08012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14402.length) := [(0x713f3a0b9c180,1,29),(0x27812aa87ddb8,4,56),(0x133feb1fc7c88,7,56),(0x15c807a1e9ab70,9,36),(0x3c9a145f075e0,13,46),(0x32d9f328ce2c,13,56),(0x2988a25cdd0a8,13,57),(0x42855f6cbce60,14,34),(0xa7faa2f682d70,14,35),(0x363bc5baf4e10,14,36),(0x42decb0ec4ba8,14,45),(0x9b26c9883548,14,46),(0x56b59db94dc8e,14,57),(0x283547d742a28,15,47),(0x2ca7d0808ad34,15,56),(0x25353847291b0,16,50),(0x3cafb0a2f84c8,19,57),(0x1764a5e833c48,20,48),(0x25bc1936bfaf0,22,34),(0x31b287c7e2eb8,22,46),(0x28584c6549700,22,57),(0x2bc047c0bfce,22,58),(0x4cc92f488dd00,24,34),(0xed8df64964760,24,35),(0x22493949c1dca0,24,36),(0x248333dc55fe8,24,43),(0xc004ec74b2e0,24,47),(0x2027ea3b89bf8,24,54),(0x6b370237b57e4,24,56),(0x17822ac55b21e,24,58),(0x9b636a661410,25,29),(0x5369e622c6cd0,26,34),(0x408b953fc4f22,26,46),(0x5ab33da60aefa,26,58),(0x1446dc698b33a,28,58),(0x3787e5e014250,29,34),(0xcafc0c1641c0,29,35),(0x18803dec5e2a0,29,46),(0x1a09b98f656dc,29,48),(0x16530c0bd857e,29,57),(0x6c16af74ec58,29,58),(0xab75742b2ed40,32,36),(0x81c8ab138b68,32,40),(0x6cc9606a95398,32,47),(0x1e52285ee5f28,32,54),(0x307a210f57a00,32,55),(0x504e1e2d4ee0,32,56),(0x24f5ec65f8b8,32,58),(0x63fff429b0ef6,33,46),(0xaf9c47185e00,34,38),(0x9ffd1b80804c4,34,48),(0xb1e2f2cf3d318,34,53),(0x5df318d59fd0,35,39),(0x1b0d669b8124a8,36,52),(0x1bb09559caa930,36,53),(0x118cf4971584,38,58),(0x250dddd61ba8,40,48),(0xf5e85053258,40,53),(0x32082aa6421f,40,57),(0x83d178352a7,41,57),(0x8284d50b94a88,43,53),(0x1f3df53afdbb0,45,45),(0x68921c2df073c,45,49),(0x488f59717d148,45,52),(0x37811259da24,45,56),(0xa2011d02873a8,46,48),(0xee32f7e98838,46,50),(0x182b8df9bc7788,46,51),(0x173559a5803a45,47,57),(0x5b4f0d0051f6a,48,48),(0x79c4e7a36f242,48,53),(0x1856f46a18bcd,48,58),(0x8bbaad279bf08,49,50),(0x981c06676ddfe,50,50),(0x177fde6f118a2,51,51),(0x7912771280448,51,58),(0x206efc49f9c8e,53,56),(0x6fe55ff7aec0c,57,57)]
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
theorem conclusion : AffineWireTree.Solves t14402 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14402

namespace W113Vega13.C00.N14403
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14403
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14403.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1113667df8c3894396e08,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xba7304935c3f5242f30e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x7fa8f7e7076b91e9d1ea,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02013302]⟩,⟨2,0x13949ebcdfb153f3fd38,0x2100100111100,[.raw 2 0x37df55f 8 0x132020b04012b02]⟩,⟨2,0xfe11e1f3aba20e584860,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013a02]⟩,⟨2,0x53ab40a098e1ef4d1414,0x1001010112001,[.raw 2 0x1f775fd 6 0x13902013102]⟩,⟨2,0x408a36b9382a627d8904,0x1001012110001,[.raw 2 0x1f775fd 10 0x139012c012b06013102]⟩,⟨2,0x44b5883689cb045a778,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,0x4e1eedc47f742ad1c47e,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x88fa9eaa7e5e6c56f496,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013902]⟩,⟨2,0xcb9f968349c359c0ed7a,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13801360232012b08012d02]⟩,⟨2,0x2466f51dfa33121ea22,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013801360232012b08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14403.length) := [(0x8ad267003d6109ddca4a0,3,46),(0x62d38667539ea4086a8fc,4,47),(0x1cca93a950692b20dd83c,13,43),(0x106d5db9b79ed33fe1660,13,48),(0x7a78aa1583f1cf333694,13,49),(0x1b9826d2e4676935a5d06,13,51),(0x3712308d1e9dc35cd380,14,34),(0x2e4a92f0aa5d7ce1f25c8,14,35),(0x132a45624afa94e7d600,14,36),(0x4c4f1197e1ce56e9714a,15,43),(0x7835d3fd97ad618b644e,15,48),(0xdb6f9acebca88c36c0f8,15,56),(0x3a085b996a9b52cb3682,16,45),(0x1126fda087f73f84f49f2,16,51),(0xe35bb091923260158730,22,34),(0x85a5028101e9427082a4,22,36),(0xa32a6bd1c7bdfcf5b904,22,48),(0x6954d368c2f8a315be5f0,24,34),(0xbbe5051803fd938c7ddb8,24,36),(0x231a47b491be2bd789f80,24,43),(0x20acafa83e04ee5556828,24,47),(0xabbceebe6f2e8dd03ff4,24,48),(0x5ea2d41f6c662d1e8c4c,24,49),(0x311bfeca798d8c5c6060c,24,51),(0x265fac0b5007da10b668c,24,54),(0x1477a391cb21815049d84,24,56),(0x4c16aaafcd37ba9929070,26,34),(0x9d098bd868d46c17b542,26,46),(0x887820ef0fc0aacad038,26,48),(0x324a660eb8606efd772d8,29,35),(0x91b554e41fc00a08ce6e0,29,36),(0x3239ae45b298f8288bcec,29,48),(0x12ea4b61cb72ed61b52a2,29,51),(0x76e0305bd5d552378d1e,29,55),(0x20a7cafe9e4cd987e2aa8,29,56),(0x1ad257836f66bc9887a8,31,49),(0xb08db4ef81161c8851d00,32,36),(0x5c4bf000d284de4ad78,32,39),(0x3903bf2f995042f4e60e,32,43),(0x14ae53372149c7a077a90,32,48),(0x30f8b3ca66303e1d1a24,33,36),(0x460b59a2db725c850004,34,38),(0xe579edf64c2cbab2f40,34,40),(0x537daa3b558230582d2,34,42),(0x8ea1fb1dd09501c14266,35,39),(0x6e6b215df629bbbe557e,35,40),(0x1512970e2fd9d35f5b8c,35,42),(0x47103c2fb8041a96d2912,35,46),(0xd6eb2de1fc6579164ebc4,35,47),(0x732f3b0a5ea2d353d18a2,36,58),(0x330972c7b805e163e9f,38,56),(0x139ff2466acee38e30a1,39,45),(0x10c7ab5587162eed0bfd,40,53),(0x2dfd673c2bee9d51fa9b,40,58),(0x36486933529357f5978,41,56),(0x67df7258d5837b2a5c6,42,45),(0x25abb84c8befd338d53,42,56),(0xd1c0884f3c34e73f1bf1,43,45),(0x3cc8a2b5c2897e63df85,43,53),(0xea69aba153f54444c26a,44,56),(0x1319852b4415011d0c095,46,48),(0x5b723e1245dee1cb715f8,46,50),(0x2ddfec7e98a1a00e4af72,46,51),(0x7b37b20591f5109c97ce,46,57),(0x91f57287f2ac424a61f,47,50),(0x1cac533a7ac2fa958b0ff,47,53),(0x85d89d1bdbb76dd30311,47,57),(0x17dd4ec9ab34d01cb5e67,48,48),(0xf46280a67a6615dd0062,48,51),(0x147a1ddf5864805100a45,48,57),(0x1142b567f99dfbf262691,50,51),(0x3f76ceb2524b1f5994dcf,50,57),(0x35329ee2e866d2ad28a92,51,51),(0x1549deb9518286090c7d8,53,56),(0xe587c35c08922d30d59f,55,56),(0xb8bec53d9e820e57ae,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1306121d1720173ccfa8,![2,0,4,2,0,-2,-2,2,3,-3,-3,-2,-2]),(0x8fa95e31db76dac7a86c,![1,4,-1,0,2,-1,-1,-1,-1,-2,-1,1,2]),(0x25a791ae7eb86c8d4e0,![40,-37,-10,5,13,-5,-5,17,-6,-21,3,17,12])]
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
theorem conclusion : AffineWireTree.Solves t14403 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14403

namespace W113Vega13.C00.N14405
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14405
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14405.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x4d82dff40cf63bc6cc8,0x110101000210,[.raw 2 0x35ddff7 10 0x1390201350134013306]⟩,⟨2,0x14b9c5ed0400a3c1ff76,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x5e1097c2759654dc238,0x110201000110,[.raw 2 0x35fdfd7 8 0x13902012f020704]⟩,⟨2,0x26d501c6f811cf16e68,0x1001010101210,[.raw 2 0x1f77777 10 0x1330201390135013406]⟩,⟨2,0x5a53d2ae087ea7e24a0,0x1001010201110,[.raw 2 0x1f77f57 19 0x13302043a01350134012e012d0623021d020f]⟩,⟨2,0x549e54b0d3752f957d6,0x1001010111201,[.raw 2 0x1f7757d 10 0x1350134013306013902]⟩,⟨2,0x4ed4e4dbb59c9e291be,0x110101010201,[.raw 2 0x35dddfd 10 0x1390135013406013302]⟩,⟨2,0x95ff9866dbb02acdcc4,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x58fb248ce4394304880,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x1887d95ed80ca031506,0x100102111100,[.raw 2 0x37df55f 10 0x1380132012c06012b02]⟩,⟨2,0x13ba50aade22e61b056,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013801360232012b08]⟩,⟨2,0x6789b5f847df696b3a,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x1360132012b0601380132012d06]⟩,⟨2,0x17db65480b3df4448d6,0x1010010200111,[.raw 2 0x1df7fd5 16 0x132012d012b02220801380136013206]⟩,⟨2,0xd32db042dc78faefdc,0x1010010201111,[.raw 2 0x1df7f55 14 0x1380232012d012b02220a013602]⟩,⟨2,0x302221b873ca83b734c,0x101101210000,[.raw 2 0x375ddff 14 0x1360201380232012d012b02220a]⟩,⟨2,0x1325a43fd6d22195918,0x1020100110100,[.raw 2 0x1fdf5df 12 0x13901350132022208013802]⟩,⟨2,0xdc19de2d5d7282dc66,0x1021010110001,[.raw 2 0x1f775fd 8 0x135022204013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14405.length) := [(0x19ded2275df889671a6,3,41),(0x36e65b2e4ee17d186a8,13,26),(0x47fa947ab8a4b41e8b2,13,50),(0x15c056e19d3ffa0c6b2,13,51),(0x582debac3ae3c6910ca,13,56),(0x8bb0014702f28d6f8cc,14,34),(0x108c97d5a1a845e6495e,14,45),(0xfbcfc3224b887f71e80,14,58),(0x6459d3983a74396cd6,15,56),(0xc4f06a4ec55456d8476,15,58),(0xa3ae50f6491dda8ba6c,16,45),(0x91dea5ed53e111b75c6,16,50),(0xa3a50cb1c6ad148ea32,18,45),(0x3fac1636185af0e8ddc,18,52),(0x1a51119f36efec3fb68,19,35),(0xd05b85b702c8065cfe6,19,50),(0x80afc2419212c87b7cc,21,34),(0x1faf63abd78d16480e0,22,22),(0x10b082db333a86f41484,22,34),(0x17a4960a16375815f926,22,45),(0x294711a3cdf7afcd2c8,24,25),(0x15e40f4c3ec9e4f59a98,24,29),(0x79cfba739c40e12ca20,24,34),(0x1522849576b5584d050,24,43),(0x15a9a92899dd5f119416,24,47),(0x5e9f692ce9ae5623713e,24,58),(0x4a45fd6ce9bdbcbe978,25,29),(0x12e31bbb2713ede0890,25,52),(0xd62fc386ea40b66810,25,53),(0xa359f2c7da2a64d55ea,25,56),(0x4a0c34d9178af554d7dc,26,34),(0x1c1f757ad8827b44627a,26,46),(0x38a24f525c4c64a5134,28,29),(0x29dd21355836ea1eb07c,29,32),(0xe3042e0956afdef6e1a,29,54),(0x45d6905df0902622432,31,45),(0x2fc90476618a26fbca4,31,46),(0x2703d9f07ba58cfced7c,32,36),(0x5954167fbdca13037b2,32,46),(0x1211dd73b7b7915c77c,32,47),(0x9754e36f8f34d67fb3c,32,56),(0x65f39b14918b2144cd4c,32,58),(0x32fa7ad5bb1e3fcbb8e4,33,35),(0x44adab783c9377cce4,33,46),(0x875dfea68a17daee5be,33,52),(0x265f204f895021e0b44,34,38),(0xbf2671ae5607ba93068,35,38),(0xe2b600fb34f136cf42,35,39),(0x1fdb0463b77ce0e200e,35,40),(0x3002a667f1f93145d8e,35,41),(0xcb6136703c9be051c4,35,42),(0x780adc02421833968d,38,46),(0x3ce401f62108036cb04,38,56),(0x517e39d9ca7eb2e3a7,39,48),(0x128227bb92dbbcaf349,39,50),(0x43cfcb27f46d079013,39,51),(0x1f55f7365cef00453dc,39,57),(0xbec7817b093c2a4866,40,45),(0x1cf25428041b4be1c10,40,50),(0x2907b33a44a63d32784,40,52),(0x26813bf5e6f84129d92,40,53),(0x495fe41d914714fd6a,40,56),(0xefc9220794f6dc67b2,41,53),(0x15f20b15e9655baaf8,41,56),(0x2133ffa6993c0d2e7236,45,46),(0x211f45560e71701f1208,46,46),(0x2ea5a4cdd1c39d80b82,46,48),(0xb27b619dbf32c5f610f,46,56),(0x7a937f4eb4759a48247,47,52),(0x275ed61236488d198000,47,53),(0x2150a61286c6409826ca,48,48),(0x6006fbb42aa984272e4,48,51),(0x180033ad6fc183290fdd,51,51),(0xae9c0198c3af30cb6ff,52,52)]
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
theorem conclusion : AffineWireTree.Solves t14405 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14405

namespace W113Vega13.C00.N14406
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14406
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14406.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x153ae9540d7c08,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13202013a020704]⟩,⟨2,0x739c96e7ab53d8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x75950019929b0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x406c4e56b95560,0x110101000210,[.raw 2 0x35ddff7 10 0x1390201350134013306]⟩,⟨2,0x4f0df32bb49530,0x110201000110,[.raw 2 0x35fdfd7 8 0x13902012f020704]⟩,⟨2,0xeb2ba65426ff8,0x110101010021,[.raw 2 0x35dddfd 8 0x13a022404013302]⟩,⟨2,0x44e5b939e725d0,0x1001010101120,[.raw 2 0x1f7775f 8 0x13302013a022404]⟩,⟨2,0xd0aad57e9bb08,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x30c11828715d68,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13801360232012b08012d02]⟩,⟨2,0x931bf6305b528,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013801360232012b08]⟩,⟨2,0xa69c7b9f448d8,0x101101210000,[.raw 2 0x375ddff 14 0x1360201380232012d012b02220a]⟩,⟨2,0x1ea0928df784b0,0x121001010011,[.raw 2 0x377ddf5 6 0x13a02013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14406.length) := [(0x34c354c09a1715e,3,46),(0x33ab27524b5e80,4,46),(0x569d461a9e97b88,11,45),(0x2e6f1f02c23bf20,11,50),(0x2ba560b9a713a0,13,45),(0x100ada67c2f4730,14,34),(0x67ac96954fa610,14,35),(0x62eb29e9d16b20,16,35),(0xfcbe418be3e080,17,34),(0x24bfc8f20e6d44,20,56),(0x58093a08db940,21,34),(0x2ff28acdd0f5f0,22,34),(0x44ab6ca973b530,22,48),(0x82993bd526bd8,22,51),(0x5c68b4f5fbe6d0,23,56),(0x22e6946d9f7990,24,34),(0x240c0166824780,24,35),(0x15d1d4df0370e10,24,36),(0x6b357c378968,24,40),(0x7afbf98969a970,24,47),(0x3e0f1e9ffc8bd0,25,46),(0xf31122cacb10,25,53),(0x59f8f9632c8198,25,58),(0x16612187b645480,26,34),(0xf30d1e1741a308,26,46),(0x14b224abf46c8,26,48),(0x4242af8eec5ff0,27,34),(0x6b823259bc570,29,29),(0xf8aa213b7d4ab0,29,35),(0x6ac0e1e1b33fa,29,56),(0x25829a471c0906,31,56),(0x109cd7f603f5e50,32,34),(0x30dddf47344c360,32,36),(0x72f9ce9a75aa0,32,46),(0x505408998e36e,32,56),(0x31f4f4ae5c610,33,34),(0x1c6f750c97b262,33,56),(0x28eea42f9219aa0,34,52),(0x2a6575f5c34f8a8,34,53),(0x1be62d9c725918,35,39),(0xd187b184e19f80,35,43),(0x14564ce0e203c58,35,46),(0x391d2cabf4d4328,35,47),(0x715a349da697790,35,51),(0x10487b433e20670,36,53),(0x12f8bbb67180de,39,56),(0x11d77c50ec8,40,40),(0x701c207b79284,40,53),(0x9791c1738d7d0,40,54),(0x6f5135dd6894c,40,55),(0x29c7232cce138,40,56),(0xfb9a4df948f1b,42,56),(0x9ab4e789ab4b48,43,45),(0xc51f8b720795f8,43,48),(0x4b16b4decfea28,43,54),(0x17b023b4283150c,43,57),(0xcb0a874a36c534,45,47),(0x62c7961b160a04,45,51),(0xce8047c7bb2200,46,46),(0x1d40500d2adbb98,46,48),(0x62aed5acbd15e9,46,50),(0x72da1021c6b258,46,52),(0x13ac6245ec27480,46,58),(0x9a8c6ba408ac78,47,52),(0xf16afde6b37cc0,47,53),(0x55c9dc7bfec1e0,47,55),(0xf4fa6b5e8afd7c,48,50),(0x8333ddbfe085cc,48,51),(0xbac513b5decf6c,48,58),(0x23c1d7b03b3048c,50,51),(0x1ae5f074ef82a0,50,52),(0xb88efdbdefda50,50,56),(0xd925a4af0b7a4,51,51),(0x85e411d0e4e84,51,52),(0x10379be33fdaec,52,52),(0x17e8ca4b65811c0,54,54),(0x757be2064ce08,54,57),(0xaf48cff34e66f8,55,55),(0x2785470927fb26,55,56),(0x188e65cdd6c7668,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t14406 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14406

namespace W113Vega13.C00.N14409
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14409
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14409.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x723b1b4cf1d5d31d54,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x32565531c0c8f3f698,0x1001010112001,[.raw 2 0x1f775fd 6 0x13602013102]⟩,⟨2,0xa6be14c62de55cb78,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x883ea5101f7907178,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201360131012c06]⟩,⟨2,0x806db1a1c049bac0c,0x110101200110,[.raw 2 0x35ddfd7 12 0x135012c012b020a08013602]⟩,⟨2,0x6a17dc7ff4d80b210,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0xdc09456df11500f68,0x1001012110001,[.raw 2 0x1f775fd 10 0x136012c012b06013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14409.length) := [(0x7b8a3cbd88443bd90,7,22),(0x1baf11d69dac7ba430,13,22),(0x1f2b230e6514d5c740,13,43),(0x192c00648a966f4454,13,46),(0x106d276444236b1ec4,13,48),(0x618d00552d60c3360c,13,53),(0x1565534adc10e1413c,13,54),(0x1cdff58e3449f67284,14,53),(0x218f91e30ae5caa330,14,54),(0x906822c6bf64b1a20,16,49),(0x2182bbdfca2deab18,20,29),(0xd1333527363e69d78,20,32),(0x67666c2ee38eb2acc0,20,35),(0x33bdd1a30377020be4,20,50),(0x5248b8cd69d11c6aa4,20,53),(0x61c2fe3e8018a338,21,24),(0x4c24111f1b06d560,22,25),(0xc6c8e5c0dad00115e4,22,45),(0x27cd6fdbd6ce6925f4,22,48),(0x8236645db021b675c8,22,54),(0x1bdd07c6434b824220,24,24),(0x2923919ba088db4ca8,24,28),(0x4302d8e174111328a8,24,32),(0x84c8cc1134d49696d0,24,47),(0x7d011bee09a7c51fc8,24,53),(0x2effbbfefbcd056538,25,34),(0x3bbbcaf42af56634c0,25,47),(0x357796332bd2029f80,26,34),(0xf595099fb2f4ef0b42,26,43),(0x329d7a39238cf6cfb0,26,48),(0x9a5edb14115f1dc7a8,26,53),(0xc97f0b07b84bf7840,28,32),(0x4ad855a52e12129a18,28,36),(0x4d00eda8593c7e620,28,44),(0x8a5fe8fb69a4751c64,28,45),(0x2de0b69aebd62b39ec,28,50),(0x406b94d30abe70934c,29,29),(0x32a02e81d375b347d0,29,32),(0x15f5ab33b156c1d1584,29,35),(0x3fc489f240927bbbc,29,40),(0x7c805dd0e112bc9ba6,29,43),(0x4e39d2ffbac57eb14a,29,46),(0x2837f48b535e300732,29,47),(0x2665cfc8f55952ac9c,29,48),(0x3c6a807a4f894085d8,29,50),(0x6fadd1ae9df06131be,29,53),(0xd04aa9b5b9a0ba0fe8,29,54),(0x10e0b1e77215cd2c80,30,43),(0x6c8d64ea2a5076520,32,32),(0x166e83282162b243b0,32,34),(0x5bdd0f4641e841fec0,32,36),(0x99183422e6ce7d5114,32,43),(0x105b03a755a101b76c,32,50),(0x1041de488f95d68a204,32,53),(0xa92611732a923e268,33,43),(0x48a3a1e42e345315e0,33,46),(0x224bbbf9697d8cb2d4,33,53),(0x586bf43b7c6a5ffca0,34,48),(0xf2b9695cc5e903ef4,34,50),(0x14c622fd1361c5b6d20,34,55),(0x12176217e6e12cc1f0,35,39),(0x152cb3a32eb11d2a64,35,40),(0x2b3a73be970164c7e18,35,46),(0xb8327f57b0437c7a44,35,48),(0x1058dd4854575aa47b,38,43),(0x40578b444bb65b7ac,40,50),(0xdea2d0172d20a77f4,40,55),(0x18846676afefe7608,42,55),(0x14a73796a00df8f9c15,43,55),(0x1d421d47030ae17302,44,53),(0xdb8be684b9e5fb7b20,45,48),(0x7ae90fd9db3aa51988,46,46),(0x7ef54c0c65f1adf07e,46,54),(0x3c085aa023d1957d22,47,54),(0xa6593af105e0ee852e,47,55),(0x1abb7e1ad031d816a,48,48),(0x7058999c512f0a6480,48,55),(0xa1cf38a7fbb2fbd42a,50,53),(0xf4704b04c811583a16,52,54),(0xf02eebd9de17dc336,53,55),(0x404a4a8cbb86900832,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x31955360b7f134c618,![1,0,0,0,0,-1,-2,0,4,0,1,-3,1]),(0x77dcf6d81a183e0c0,![4,-4,4,-2,-3,-2,-1,-2,-1,3,-2,3,2]),(0x1d21f28f278a83a0,![9,12,19,16,-33,4,-40,29,30,9,16,-16,-14])]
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
theorem conclusion : AffineWireTree.Solves t14409 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14409

namespace W113Vega13.C00.N14410
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14410
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14410.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x7b14855812d629bc90f6,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x10cd1d0143410e1a92f6,0x100102111100,[.raw 2 0x37df55f 10 0x1360131012c06012b02]⟩,⟨2,0x41997e68dc91e2e3b26,0x1000200111100,[.raw 2 0x1fff55f 10 0x1320201370209020706]⟩,⟨2,0x1ac4ba71d5a787016e8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x4d82754a7a9ef5bb834,0x1000210111100,[.raw 2 0x1ff755f 10 0x1320207040137020904]⟩,⟨2,0x30453e5ec292ab0d808c,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201360131012c06]⟩,⟨2,0x382a2965fc26e0c1d3a2,0x1001010101120,[.raw 2 0x1f7775f 8 0x133020137020404]⟩,⟨2,0x304928e50a816e33ef6a,0x110101010021,[.raw 2 0x35dddfd 8 0x137020404013302]⟩,⟨2,0xa46695d06b44f9cab64,0x1001010112001,[.raw 2 0x1f775fd 6 0x13602013102]⟩,⟨2,0x199d84de275f189875fc,0x1001010111002,[.raw 2 0x1f7757f 8 0x136020137020204]⟩,⟨2,0x250b9b7cc958e661e3b4,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x835e63ba6f826a6ab9c,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,0x2ff68ceda87f833886e,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x79d920a110e8839895e,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x3ae6dc81da75760800c,0x1001010201011,[.raw 2 0x1f77f75 12 0x1360135012b06012c020a04]⟩,⟨2,0x68aae74c01b6766e01c,0x1011010200011,[.raw 2 0x1d77ff5 12 0x12b02220401360131012c06]⟩,⟨2,0x1bfefb6b6a28abf173ee,0x110101200110,[.raw 2 0x35ddfd7 23 0xf370532053105300a2d0f2c1423021d08141913013602]⟩,⟨2,0x1a14794e75212a76f19a,0x1001012110001,[.raw 2 0x1f775fd 10 0x136012c012b06013102]⟩,⟨2,0x9746398926369b8b78e,0x100101210001,[.raw 2 0x37dddfd 12 0x1370136012c060133020a04]⟩,⟨2,0x33429f9d7bb167d4bce,0x100101200110,[.raw 2 0x37ddfd7 12 0x135012c012b060136020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14410.length) := [(0x12166e18371f7d991ef2,10,40),(0xb7e75f561534f468ec8,10,41),(0x2425858d8dfad8dfd168,13,13),(0xa4d00a4e82a9da1a458,13,25),(0x3a410f6a0bdabc70c3f2,13,43),(0x330e75de591206e3a2cc,13,46),(0x1c5f1a6b9ca8f5ced9f2,13,48),(0xcef32066eff4d2ad1d48,13,55),(0x1e757b09c4c2794c5040,14,14),(0x9aef6c6fc44cfc345fac,14,45),(0x907245342f94dee93b2,14,46),(0x674e3ad1af7b1d11170,14,48),(0xb82c1cf2096970ccc910,14,53),(0x45df20d1766bd12270ac,14,54),(0x104ae69492e7343c3bf4,14,55),(0x3d9f98289e98ff1e6868,15,50),(0x15e056e5bbbff22de128,16,22),(0x9e7783a9552047ca472,16,45),(0x428187ac0d0d1744f204,18,45),(0x60002c23d32186107158,18,48),(0x143a52fd48a43bb7af2c,20,24),(0x1c5721a7e5b2b3af18f0,22,25),(0xde33cec0e9e1276859f4,22,45),(0x1abfe3e06404dcd82136,22,54),(0x159492809f828caf1110,23,32),(0x536bf2e4f2521da6ccac,24,24),(0x2b6a1a1ede55b826e318,24,32),(0x29bc6b5120ea10debc8,24,39),(0xb0ac336db2c3e63ab3c,24,40),(0x10e93076f3eaceaa570,24,41),(0x4e7110d3461d96983ba,24,42),(0x43d89620e76662c1d35a,24,53),(0x18317c41b163a3946ab72,24,55),(0x1028fae568dee3c30b74,25,48),(0x5725a6bbfd87af372706,26,46),(0x60f89c1b6082e8db5696,26,48),(0x642a8bebb9242a47ea42,26,53),(0x1385ce3dbefd29f9514ee,26,54),(0x9a90e10ac993588475c,29,29),(0xfbb31484ea184edb210,29,30),(0x392c33f6ea54a23c1ec,29,41),(0xcf24c4c75e95fd351b88,29,44),(0x2381915c3270d96eee8e,29,55),(0x16fd28893c7692cfdb1c,30,32),(0x1502ca2d9c42345dc204,31,32),(0x8feacf70126d7e45796,31,46),(0x29583e827c85b8ce980,32,32),(0x3251fd250a56f2cf4e6,32,40),(0x6a111736d44d1fe5b96,32,44),(0x9a1dfa2d47ea89fd94ea,32,53),(0x442a40976f58fba79f18,32,55),(0x548a24901d0bb5b84356,33,46),(0x43d89620e76662c1d35a,33,53),(0xbf97002451b8122f69ca,33,55),(0x2fc7ba842a7b695ddb86,35,39),(0x4241d38c08413ca36ba,35,41),(0x6a85af95cfa58229c11,38,50),(0x22f0e7b93d6e1120d2f,39,46),(0x11c0cdecf91d31da54b,39,48),(0xac1853b89bb2bf7b9e7,39,51),(0xc4f1370f6217ec992e7,40,45),(0x40293c9788a3e14869d,40,48),(0xeb573f1e3c291ea5770,40,54),(0x1224c1d7bc68b08a6ab,41,54),(0x6ef57bebacfeb1a6e45,42,45),(0x42c3de5d1510c4ae886,42,50),(0x14981eab0671321eb52,42,54),(0x33347f6dc1bd487abd38,50,52)]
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
theorem conclusion : AffineWireTree.Solves t14410 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14410

namespace W113Vega13.C00.N14412
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14412
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14412.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x475fe17b67eebb3992,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x8f4f9eba484c18a2a,0x1000100121100,[.raw 2 0x1fdf75f 10 0x132020137020a020706]⟩,⟨2,0x22519cd226869d47e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x154ca6dfcce4b6a870,0x110101010021,[.raw 2 0x35dddfd 10 0x1370224020a06013302]⟩,⟨2,0x2ff06b1f748e595ab2,0x110201000110,[.raw 2 0x35fdfd7 8 0x13602012f020704]⟩,⟨2,0x185d185a0110f64994,0x100102111100,[.raw 2 0x37df55f 25 0xa3705350a320a30052c0a230620081f041802171e15012b02]⟩,⟨2,0xaa5d9629be2957224,0x2100100111100,[.raw 2 0x37df55f 8 0x132020b04012b02]⟩,⟨2,0x152eb2a3cc72f9aab4,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x512adf4dd66b7325e,0x111011020011,[.raw 2 0x3575ff5 10 0x137020a020706013202]⟩,⟨2,0x43599289dcd53a5be,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x6af33257efcccc14c,0x1001010111021,[.raw 2 0x1f7757d 16 0x1370132012b0222020702030c013602]⟩,⟨2,0x14b8de6e479a76cc98,0x1001010110021,[.raw 2 0x1f775fd 14 0x1370132012b022202070a013102]⟩,⟨2,0x237441bbf8ba37ba84,0x1001010101120,[.raw 2 0x1f7775f 10 0x1330201370224020a06]⟩,⟨2,0x6702a57a1e79e22f4,0x101001020011,[.raw 2 0x377dff5 10 0x137020132020a020706]⟩,⟨2,0x1afdb99b9619ff1622,0x101001010021,[.raw 2 0x377ddfd 10 0x1370201330224020a06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14412.length) := [(0x271e518e156d9d630c,3,18),(0xa65aac0da1f86d470,3,39),(0x1fb1705e83e5c5d0f6,3,40),(0xfaeea22e5f51f1a98,4,40),(0x1d6c41ea9f19b29256,10,40),(0xbc450adb1e95a85a98,13,35),(0xd3d3aef71a3a42728,13,46),(0x714345560843b38c9c,13,55),(0x232785f5eb74b28b78,14,22),(0x6e27582ab77e521630,14,45),(0x6b2246cd952c733a76,14,46),(0x1a5e397383862f0326,14,53),(0x8f5899045d029ad0aa,15,47),(0x78d9654013f15d8836,16,45),(0x1d75aa610bade11778,16,46),(0x171f1d1d0b2a8fc7a8,16,50),(0x13fc84a44f8d642952,16,55),(0x26c83c48e8b63de182,17,53),(0x3d3dd0282ff25f0ca4,18,35),(0x1386eeab947ad18a88,21,34),(0x1b5103fb39d96588a2,22,43),(0x4745f6e9d23c1eb0f0,22,45),(0x195e08382b315ce98c,22,48),(0x55e04467ec526089f4,22,51),(0x3cc78a1fb69d1159a2,22,53),(0x30b523accd3e2b02c,23,32),(0x1491b57bea02c4278c,23,34),(0xfba81cab03eb8ecb4,24,24),(0x743e2cb19d18f6c5c,24,28),(0x59f88d5796fd0d3b0,24,32),(0x12f1ec0c52854ad3ae,24,40),(0xa87cd52dcd717ee46c,24,54),(0x55bad987faf4adeec,25,28),(0x3b4552e7d7436a3968,25,35),(0x37a3679a6fc02326a4,25,55),(0x37c72b03b64c06dfe4,26,35),(0x1c75043a0c572e832,26,40),(0x333c407266fc9c68d4,26,50),(0x44c81dbb55531c6a90,26,53),(0x360537a27b896bdb30,28,36),(0x62f83ca8f4fbb1b6ac,28,43),(0x1b8dffa9f7215a0ef4,29,29),(0x3dc0a49ce73855de08,29,34),(0x4f225828da548ab418,29,36),(0xbb3141f46b5482d1a,29,43),(0x322ed06dc0ccdaa328,29,44),(0x18579f074e42fc5e76,30,43),(0x282c812559ba3b9408,31,45),(0x2b6157fcc557742cca,31,53),(0x111d2112ec6448af0,32,32),(0x874bbe374854897fe,32,40),(0x18004d36e2d336e0f0,32,43),(0x7f4165d20a16fac4ae,32,53),(0x3aa48e37b201fc80c,33,35),(0x9749c3e40e87ea0b4,33,53),(0x204907ca7ec7cf0644,34,38),(0x1122324c7dbdfb3b22,35,39),(0x77baabab7447112e8,35,40),(0x95fc515f95a5fed34,36,38),(0xba8ee1fc572ddef1a,38,43),(0x12b459ee05c258b89,38,50),(0xf014db728a955b4c3,38,53),(0xa6680fc5296724909,39,50),(0x55f05c4bee1193d3,40,40),(0x1172de4936c222e0f3,40,43),(0x180c46a47a69849926,40,45),(0x125c55ce37b8d7dba6,40,50),(0x10ba2a9a8f693c0121,40,55),(0x183bfdc066f5ec8d3,41,43),(0xca2229ef2312ccff0c,45,46),(0xa51c658692452a028f,46,46),(0xfc5f16cf21bbc8736d,46,55),(0x5e3d3a362a99c55849,49,53),(0x173107f41ba3ffd194,50,52),(0x4887494d41c8e7151,50,53),(0xb737ea81faad47315b,52,52),(0x6ff844fbab73667dea,54,54)]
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
theorem conclusion : AffineWireTree.Solves t14412 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14412

namespace W113Vega13.C00.N14416
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14416
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14416.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x662b3,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,10091,0x2100100111100,[.raw 2 0x37df55f 8 0x132020b04012b02]⟩,⟨2,14450,0x2100100110100,[.raw 2 0x37df5df 10 0x139020b04012b020304]⟩,⟨2,15119,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,42761,0x110101000210,[.raw 2 0x35ddff7 10 0x136020138012f012d06]⟩,⟨2,99766,0x110201000110,[.raw 2 0x35fdfd7 8 0x13602012f020704]⟩,⟨2,8155,0x1001010110201,[.raw 2 0x1f775fd 10 0x13a012f012d06013102]⟩,⟨2,78729,0x1001010111200,[.raw 2 0x1f7757f 10 0x138020136012f012d06]⟩,⟨2,66702,0x1001010111201,[.raw 2 0x1f7757d 10 0x138012f012d06013602]⟩,⟨2,71121,0x110101001210,[.raw 2 0x35ddf77 10 0x13102013a012f012d06]⟩,⟨2,30278,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x1c85b,0x2001010100110,[.raw 2 0x3f777d7 14 0x13a0135012b06012f012e012d06]⟩,⟨2,27517,0x2110101011001,[.raw 2 0x35ddd7d 14 0x12f012e012d06013a0135012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14416.length) := [(7191,0,0),(15243,0,1),(14892,0,2),(14595,0,3),(13605,0,4),(14491,0,5),(15158,0,6),(13247,0,7),(13214,0,8),(14833,0,9),(13526,0,10),(15969,0,11),(15563,0,12),(6589,1,1),(14865,1,2),(14509,1,3),(14508,1,4),(14574,1,5),(14125,1,6),(15739,1,7),(16345,1,8),(14038,1,9),(15460,1,10),(13159,1,11),(14111,1,12),(7458,2,2),(14499,2,3),(14599,2,4),(14187,2,5),(14354,2,6),(14302,2,7),(14186,2,8),(14219,2,9),(14209,2,10),(15298,2,11),(14916,2,12),(7295,3,3),(14555,3,4),(14622,3,5),(14576,3,6),(14583,3,7),(14540,3,8),(14620,3,9),(14560,3,10),(14536,3,11),(14591,3,12),(0x1dc59,3,13),(0xabeaf,3,16),(0x80302,3,20),(0x7daf7,3,22),(0x1ec071,3,34),(0x1ee4da,3,46),(0x1e8111,3,47),(0x1a7ef9,3,48),(6696,4,4),(15290,4,5),(15807,4,6),(13786,4,7),(14897,4,8),(14908,4,9),(14561,4,10),(13810,4,11),(14102,4,12),(7336,5,5),(14315,5,6),(14875,5,7),(14764,5,8),(14523,5,9),(14821,5,10),(14327,5,11),(14171,5,12),(6701,6,6),(15955,6,7),(15250,6,8),(14351,6,9),(15256,6,10),(13804,6,11),(14163,6,12),(6655,7,7),(13480,7,8),(15284,7,9),(14084,7,10),(15031,7,11),(14434,7,12),(62584,7,46),(0xc5448,7,47),(0xf87fd,7,53),(6677,8,8),(15012,8,9),(14086,8,10),(15067,8,11),(13980,8,12),(7336,9,9),(15023,9,10),(14166,9,11),(14474,9,12),(0x385c81,9,35),(7266,10,10),(14417,10,11),(13998,10,12),(7372,11,11),(15719,11,12),(31042,11,43),(7946,12,12),(0x147345,13,35),(0x294ad,13,46),(0x3f037,14,34),(0x18847,14,43),(0x318bf,22,34),(2901,22,40),(0xae331,22,45),(42107,23,28),(0x36c5d,24,47),(54936,24,55),(0x4d957,25,46),(8450,25,53),(0xe98a4,28,36),(14877,28,40),(12649,29,29),(0x7b1df,29,35),(7323,29,40),(0x4851e,29,46),(90197,29,47),(6830,31,40),(84005,31,55),(29682,32,40),(0x6c20c,32,43),(0x111eee,32,53),(57615,32,55),(0x37169,32,57),(16878,33,40),(0x2ea0e1,34,47),(0x173515,34,48),(0x201220,34,56),(0x1f033a,35,43),(0x131ef2,35,45),(0xae85d,35,46),(0x22a14,35,48),(0x8b49c,35,54),(0x40a98,36,47),(0x59f5c,36,57),(60712,40,45),(1200,40,52),(72379,40,56),(67562,40,58),(0xbe13c,43,45),(0x5b50e,43,46),(0x3ef06,43,48),(0x3bfc6,43,52),(53104,43,53),(0x903e2,43,56),(0x7e3df,43,58),(0x830cd,45,45),(0xfbc31,45,46),(0x23f78d,45,53),(0x34d2c,45,55),(0x63f2f,46,46),(0x2f963,46,49),(72225,46,56),(0xdd43f,50,53),(0x333b5,53,54),(0x10aafd,53,58),(0x4ca01,54,55),(0x38b5a,55,55),(0xc83af,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(655,![31,-14,17,0,-18,-12,-13,-7,-15,-7,-19,34,40]),(701,![4,22,-10,0,40,-13,-23,11,-17,-3,0,16,-4]),(271,![33,-40,4,0,14,-5,-31,40,37,-14,20,-24,1]),(146,![2,-3,-24,0,-15,-24,20,36,-16,40,20,3,15])]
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
theorem conclusion : AffineWireTree.Solves t14416 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14416

namespace W113Vega13.C00.N14417
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14417
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14417.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x6ff39b4d8f737131f80,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xab7bf6856c860b1dd4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x2318c69d39509733ac,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x13902013a0138012d020908]⟩,⟨2,0x12a2bea413b74eaf400,0x1000200110100,[.raw 2 0x1fff5df 10 0x13902013a0209020706]⟩,⟨2,0x25656052808065b4c00,0x110201000110,[.raw 2 0x35fdfd7 8 0x13602012f020704]⟩,⟨2,0x15e1908d7bc267ff14,0x1001012110100,[.raw 2 0x1f775df 10 0x138012c012b06013a02]⟩,⟨2,0x2af3e5e826e3572dfec,0x1001010111200,[.raw 2 0x1f7757f 10 0x138020136012f012d06]⟩,⟨2,0x20c2fdd00a574932440,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201380136012f06]⟩,⟨2,0x16966256ac8acbedbc0,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14417.length) := [(0x39ef6a1d7609af8e500,3,25),(0x19a5c419cf6df280540,3,40),(0x1065a0b39a28386f99d2,3,46),(0x686cf00f8bdd9967e80,7,22),(0x7fcf4356eaa6c013480,7,28),(0x33aa4d9b9034a38dc0,10,40),(0x20dbc76d5dc137ea6f00,13,35),(0x125d8111f40b9ea456,13,58),(0xb460bf3c66960b7ff80,14,35),(0x40a1b07ff8034684680,14,43),(0xdcff6e7d2d63cf52c0,14,48),(0x3b2f129d285a712a9a0,15,58),(0x3002e6295c65b369200,16,56),(0xdafa92e4cb74e4a1500,18,35),(0x96b9cc57094662348c0,20,56),(0x5fa4351518db03b3c0,21,53),(0x3a4602e0520aa1c940,22,40),(0x113eda6e1bf8514d4100,22,43),(0xc835ebcd02edf0bde00,22,45),(0x147b01cdf8057ad1d900,22,53),(0x20ce9bbc71553b9bc00,23,34),(0x41389a50099bb864c00,24,29),(0x21f913cdbf1021d00,24,32),(0x8e89c23b8d7f3e94280,24,34),(0x9f5f4b57c12f5d33280,24,35),(0xa39e73518b40cb3c840,24,50),(0x8450e8053842315eb00,25,34),(0x76e0a8a78b01faac1a0,25,58),(0x691c47d6d6279016080,28,34),(0x3083589f9c4c6f42a00,28,53),(0x2081f9dc2eadc094d80,29,34),(0x3bdde7303f58509d080,29,35),(0x57f5050c1a6e738280,29,40),(0x180c296dda4b7f64f40,29,43),(0x4380d45875d9100ab40,29,46),(0xeccb367348a980c380,29,48),(0x111e883383b7ff01e480,32,34),(0xcff76980f40c6ed00,32,40),(0xfb8af80bfbd0dbdf380,32,43),(0x5a6c90822fe6af4bd80,32,53),(0x414ccfe45934fc77c00,32,55),(0x1847b8bce31421e7340,32,58),(0x101b19eb58b7ad9e6680,33,34),(0x6758fa42a4eee394240,33,48),(0x10e946e748c7ca8abf08,33,58),(0xadf2691e06503041ec0,34,47),(0xcb8f47f699f0c330600,34,56),(0xbac6d5f63483fb015c0,35,46),(0xc893df8b4c942c3140,35,47),(0x1419534cec32f5f021c0,35,48),(0x290ed771a033786ca80,35,53),(0x4bc592a67e81c0a06f,38,58),(0xa2eed47c9a1745f4e0,40,50),(0x7e9d02d6f0e250eca0,40,56),(0x548e50924785853e0,41,56),(0x8d35864c5b16b387720,43,46),(0x3b4111fa755a2112c40,43,52),(0x3e78028910ebd7a9a40,43,54),(0x2d38715b9967a25b9c0,44,53),(0xf13a5c91cc39d4a5d80,44,58),(0xd22ff57353358bca6a0,45,48),(0xce63f3ea5006df6b020,45,55),(0x14d501afa49038eedefc,45,58),(0x377b47a89508f7b300,46,47),(0x31ae98e42b538b6a740,46,50),(0x5052d0b9944bcd6fe57,46,56),(0x8084f1821875d65afe0,47,56),(0x292e8df5059a97f6a60,48,48),(0x46b39945d3b31d02940,48,54),(0x2bfddab1cd87a892500,48,57),(0x235b59b094646996740,51,57),(0x6398fa85c0069528680,52,53),(0xf2d50f55dbcb42f1100,52,55),(0x1a07ab03a501fa5abf60,53,54),(0x9430329f10142a7aaa0,53,57),(0x8a993b1891643b28de0,55,57),(0xf451e67ba746afb013,56,58),(0x239f7c936f296470853,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x14c9eb59adab445e400,![2,-3,4,-1,-4,-1,0,2,-1,-1,0,2,-1]),(0xf502a21228f60dbf80,![3,2,-2,-4,-2,-1,-2,1,-1,-1,4,-2,4]),(0x3146715a5d9082880,![7,1,15,9,-9,-26,-17,-21,-26,1,-10,36,40]),(0xb21a92d73b80d75300,![3,-4,2,-1,-4,2,2,1,2,1,-1,-1,-3])]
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
theorem conclusion : AffineWireTree.Solves t14417 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14417

namespace W113Vega13.C00.N14418
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14418
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14418.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0xdb27542e8a401e06f795c0a7d334b8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x577ce6b8153d7b418fc77f0c1511b28,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x1a6fd9509fbebe361607bdcdb03f64,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0xc520e1d4e0b27d727ee0d88a948272,0x110101000210,[.raw 2 0x35ddff7 10 0x1360201380134012b06]⟩,⟨2,0x21056cff05a9ccbf8596163e8f5e820,0x110201000110,[.raw 2 0x35fdfd7 8 0x13602012f020704]⟩,⟨2,0xf4aac2c9e1097b67d10ddbcd5430ec,0x1001010111201,[.raw 2 0x1f7757d 10 0x1380134012b06013602]⟩,⟨2,0x68c5e6e0dbd8abbc2c3ce3156d663e,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201390132012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14418.length) := [(0x1820e95269e3da67f66306414747cc,3,40),(0x2f6e65d47f9bde051cbfe46a450f144,4,47),(0x182227397a7d42a6ce05df320cb8bd1c,13,35),(0x1b67b2271745e9a093e8adeb76cc04a,13,57),(0x2098de8fb349cacf0076deea2b57d8,14,35),(0xd2548a90d13242fee1897628796c9c,14,53),(0x14b45422901aa9ce4d780631c8cbae8,14,55),(0x4e0d5c93411f7536c7c6f20541cd7c0,14,57),(0x3fe589acd89a4392484831fa0c2aae,15,47),(0x130e982f9f33be1e0d67892f16222,15,57),(0x500f6883b673693b92b663b101af7c,17,34),(0xff10b0dd7cb6f0478f56572223cd28,17,35),(0xaf0ff4cb8c9fec63d16e21f59e7da4,18,35),(0x16e06ab02cca8792785b1ed4bff70cc,20,50),(0x2288e22f0cd6d5848c3c5c5f55c8ee6,21,53),(0x2deb822a039cce0b7d5f6814ad7a6c,22,24),(0x35d139d6694ab161bd8e9b7e6406dc6,22,43),(0x391bf60dc293a838c6436172df8a21c,22,45),(0x45f3da79d0597f581ae2d70ce4cc4e8,22,48),(0x389b377e8a4b84d723c073420a0a05a,22,51),(0x3067350fae905124c825c9d1677504,22,53),(0x233080e6094a309b1e2edf7532ece48,22,55),(0x15d9aad17448adda82c627d1ea1443c,23,34),(0x7eb73d772e2c3a47bc28fa9dfd2bd4,24,29),(0xf77a4c82cdb79712af14f24c98b950,24,32),(0x1edb52026388acb96eb48ba7aa4ddb8,24,34),(0x248bc62712e17a1b0d6bcecf63a4910,24,50),(0x5de968e55d54c06d6836d706af41ac,25,28),(0x53a422b4b385818d5fbcd231115623c,25,46),(0x2cb7538b7e76593bb09a92ad5569f96,25,47),(0x357afd681bbf6c7698329a078f3f3d4,26,34),(0x32559ca0e7bf0af854effc2a1927bb6,26,53),(0x11ade49b2fb1e4b6f5402719db5fd1c,27,34),(0x28aff9362fc6cfbf6acf4375a2abcc0,27,35),(0x2cc0584989b1ad4be00677455b7244,27,53),(0x5092ae0a6998a2f0f012acc1035c58,28,29),(0x8d7b3ac17f7904d870d807bce68d1c,28,36),(0x9a936147f32640d5c550c90c52e678,29,29),(0xea0f5b8084fdcbccd38433b82e2610,29,32),(0xa805643cc5655a2b3857b718d32d78,29,34),(0x3a6aee060aee5306d27b5c09ca32054,29,35),(0x2c53ac45797d7bf45f6b638c853502,29,40),(0x8ab8635c6b0615a310f1d37723796c4,29,50),(0x73e5eef14d3da80d6b241af4847ab0,30,50),(0x19eb3aaed46092fc35e046f93204b10,32,36),(0x5e2a95edcaa5d201a221fadc4a335c,32,40),(0x94110f08ff4c4e483f404cbfd281dbe,32,43),(0x260b4d9f03932a7dca961e4bc2a0b6,32,46),(0x27db1d28b91e67850412f6a6c81758c,32,50),(0xec28e7ff3c1c82c7bb72bba5f902250,32,53),(0x341b72e6d8ce174276fbbf81dd1325a,32,55),(0x902f120cb10e86d2fe13285e1b860d8,33,34),(0x2b0de12a009c40a674d39e1e9fdefb4,33,46),(0x61a8c1dec854ef5c01c7c4c37dc2b36,33,57),(0x1e53bc033cd4447b8ade11de1f9a072,34,52),(0x2f2fea30a0f44a08c4aadad9483ede,35,39),(0x468f39b5422d8682fc371c456f7a76,35,40),(0xf35a363e1ce1682cf5d6e63365bee,39,50),(0x36da6ad8cb3fd1cad1f45b856b4f12,40,50),(0x11a0bacf8b108981f5e36f27bf428f2,40,56),(0x550105372b157973ca4ae1278aa16b,41,57),(0x1b9cb694a3c16825ad56e1fde7680f3,43,52),(0xe06ddbabecaa8f5bcf5664b93bc5f9e,43,56),(0x6197e3500930d282f64d47780bd86c9,45,47),(0x525a605903afb4450cab9ba8fbc7e6a,45,48),(0x1871a03702c73cf50658e868bcb8645,45,53),(0x2219a977c2d3fa9d15ea4c8c16813d8,45,55),(0x78972c048908396d23793b9955020,45,57),(0xb0cc76b3fed7a96cc3d7d9caf0d2d96,47,52),(0x99d55b7195843380cfa61a160df3d5a,47,56),(0x7d37261bbdd4ab38df09701d1ba16,49,55),(0x1f017da851cbab05bac60db8e32d110,51,53),(0x24cf205d04f04e2a58b65af5c2afe0f,51,54),(0xcd1665ab7b665aeec361ca8e4386579,52,55),(0x39caa86a88a6e21a159ee2a42d2d356,53,54),(0x108edd3fbbbe28ccb04f7d7fc5463780,53,56),(0x5b15340f72b21be672f445321a5a91e,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2bf7804a21bc6f433a0b37e3efc624,![2,-4,1,-1,-2,0,1,2,4,0,1,-1,-3]),(0x9f93a7b01a9d0547628262bce95884,![2,1,1,-3,-2,2,-2,3,-3,2,0,-4,2]),(0x5247c49222a8664cba80406653d4,![14,-40,-25,4,23,0,-22,18,25,20,20,-2,9]),(0x2f7887f059c22b5d1de649aa59b48,![24,-10,20,-9,-23,19,-8,4,19,23,-25,-5,-40]),(0x3125c16f7083631b65ad9857d7cb0,![1,-20,-28,12,34,7,-14,12,-9,40,-26,7,10]),(0xdfe137302ef1bb65876b28ff586a30,![2,-1,3,-1,-2,-3,-2,-1,-3,1,-1,3,4]),(0x1d79ef92632991046dab87fc33148,![33,-40,-17,27,12,-17,-26,30,32,23,26,-35,28])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 146
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t14418 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14418

namespace W113Vega13.C00.N14419
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14419
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14419.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x917c284fb2bec2,0x1000210111100,[.raw 2 0x1ff755f 10 0x1320207040138020904]⟩,⟨2,0x38f8bdda5d363cc,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x164511c2af5e86,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xba625e6be88186,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0xa392154d14e20c,0x111201000011,[.raw 2 0x357dff5 10 0x1380209040132020704]⟩,⟨2,0xd55a6b8132074,0x110101000021,[.raw 2 0x35ddffd 8 0x138020133020404]⟩,⟨2,0x28460f97b3122,0x1001010111120,[.raw 2 0x1f7755f 8 0x133020404013802]⟩,⟨2,0xba7b4a55dcad0e,0x1001210110100,[.raw 2 0x1f775df 23 0x538053205300a2d052b0a22021d08180a110138020304]⟩,⟨2,0xed869c46d342a6,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x53fe10bf14e0d4,0x110201001011,[.raw 2 0x35fdf75 23 0x1380203040538053205300a2d052b0a22021d08180a11]⟩,⟨2,0x157814b1b348006,0x110101010021,[.raw 2 0x35dddfd 8 0x138020404013302]⟩,⟨2,0xb3176670b78bfc,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x10c4d2c2d686560,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x1e5e89055f88d5a,0x1001010101120,[.raw 2 0x1f7775f 8 0x133020138020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14419.length) := [(0xf1e0037c3533356,2,53),(0x3fe8bf49e9d332c,3,14),(0x46f4a873c94e52c,3,18),(0x78c287c7bb03c,3,40),(0x10f3393b76c76a2,4,40),(0x341ca58bd10e06c,7,29),(0x1351a923d0aaa94,7,33),(0xaf7bab117b76e4,10,40),(0xa52895e58f2d04,13,13),(0x51247a2c32300b8,13,35),(0x2381b0d0c3ba876,13,46),(0x597c4ba833c042,13,52),(0x36f393e5a25da0c,14,35),(0x11f72336f0887f4,14,43),(0x31c05b33a4e9550,14,45),(0x2d7feb3b80093e,14,46),(0x481e2b0ed24c0aa,14,48),(0x115b1245765f84,14,51),(0x29f9bcb8687bce,14,55),(0x7c39567e754c8c4,14,56),(0x2b2da2cf75bf96,15,45),(0x1fc7ba84a18913a,15,50),(0x2af48325a8bfc96,16,50),(0x5760ba3d85898c,17,48),(0x9204d4abe7a419c,18,35),(0x33c59e76ac05cc,22,40),(0xc9c4841bd5324c0,22,45),(0xbceba50ddb2ca6,22,46),(0x5760ba3d85898c,22,48),(0xb8db3b47c492f50,22,51),(0x3d774cd6f00948e,22,56),(0x2cbecb73fdc8b68,24,24),(0x10bbdc577c35238,24,32),(0x907ca093f451a,24,39),(0x13d52740df3e7bc,24,43),(0x4db6c93be755be,24,54),(0x43079e15eac9db8,24,55),(0x8f696537e312bb4,24,56),(0x20820f424d08db8,25,29),(0x15b32b4acdf4784,25,35),(0xa99ee4bc2474e38,26,35),(0x4c8e74a7d584446,26,46),(0x541d0eae3be380,26,53),(0x8bce23c480a27c,29,29),(0x54f0cd45600ca90,29,34),(0x420b3ddba09d4de,29,56),(0x4b7d616b1c49884,31,35),(0x22482e6c596eeac,31,45),(0x226a4bd6f45d44,32,39),(0x1545cc59e743f0,32,40),(0x29153803fc2e0b0,32,43),(0x2af33c0deae4078,32,53),(0x1a2c2b08ecbac5a,32,55),(0x79282ffa7f76048,32,56),(0x1ce47ea0638f0d8,33,46),(0x12f798423151548,33,53),(0x89956ff049a3d68,33,56),(0x8d4e45f77ca830,35,39),(0x881a30cc3df474,35,40),(0x66385dae02f6d4,35,42),(0x6763a6b7b5fda,39,48),(0x378d4c2218ab18,40,45),(0x4cc5d2ba93d02e,40,50),(0x80da613bec09931,45,45),(0x221c9c93fe5a5a6,45,46),(0xc21955d06a22017,45,50),(0x11055543ac2565b,45,55),(0x8798032649494c,46,52),(0x54da8218894c236,48,49),(0x1bdc462db8f1f58,48,51),(0x150b5197c5aa653,50,53)]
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
theorem conclusion : AffineWireTree.Solves t14419 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14419

namespace W113Vega13.C00.N14423
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14423
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14423.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x35c7c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x3ba3b,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,59846,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,0x4cb9a,0x1000010101120,[.raw 2 0x1ff775f 22 0x13602012a01290128012701261421461d141a01af11]⟩,⟨2,88061,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d020134012f012c020308]⟩,⟨2,26082,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,37978,0x1001102111000,[.raw 2 0x1f5f57f 12 0x134012f012c020308012d02]⟩,⟨2,9199,0x111101010021,[.raw 2 0x355ddfd 22 0x12a01290128012701261421461d141a01af11013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14423.length) := [(39531,0,0),(78797,0,1),(78570,0,2),(78832,0,3),(78516,0,4),(78253,0,5),(78458,0,6),(78900,0,7),(78560,0,8),(79242,0,9),(78800,0,10),(78188,0,11),(78939,0,12),(0xb2466,0,52),(39385,1,1),(78605,1,2),(78723,1,3),(78671,1,4),(78460,1,5),(78545,1,6),(78641,1,7),(78601,1,8),(78783,1,9),(78659,1,10),(78573,1,11),(78792,1,12),(39298,2,2),(78626,2,3),(78650,2,4),(78751,2,5),(78726,2,6),(78574,2,7),(78701,2,8),(78559,2,9),(78644,2,10),(78702,2,11),(78559,2,12),(39315,3,3),(78544,3,4),(78464,3,5),(78624,3,6),(78730,3,7),(78603,3,8),(78794,3,9),(78778,3,10),(78544,3,11),(78693,3,12),(40894,3,24),(0x54d83,3,36),(0x27f14,3,40),(56417,3,42),(0x77471,3,47),(0x3cb34,3,48),(0x405873,3,50),(0x2a3287,3,54),(39440,4,4),(78666,4,5),(78582,4,6),(78428,4,7),(78597,4,8),(78292,4,9),(78496,4,10),(79022,4,11),(78727,4,12),(39510,5,5),(78848,5,6),(78483,5,7),(78725,5,8),(78190,5,9),(78539,5,10),(78947,5,11),(78288,5,12),(39364,6,6),(78634,6,7),(78691,6,8),(78536,6,9),(78588,6,10),(78648,6,11),(78485,6,12),(39438,7,7),(78653,7,8),(79137,7,9),(78788,7,10),(78284,7,11),(78737,7,12),(0x258b38,7,47),(39329,8,8),(78634,8,9),(78624,8,10),(78600,8,11),(78524,8,12),(39789,9,9),(78918,9,10),(77846,9,11),(78794,9,12),(39367,10,10),(78352,10,11),(78733,10,12),(39652,11,11),(78639,11,12),(0x1b221,11,45),(0x26467,11,52),(0x1969fc,11,53),(0x16f970,11,55),(39472,12,12),(78458,13,29),(61787,13,46),(0x1aa70f,14,35),(0x4e2d5,14,45),(63687,14,52),(56567,14,55),(33163,17,54),(0x55007,22,54),(25349,23,54),(5475,24,24),(78006,24,31),(0x154f9e,24,34),(0x45a9a,24,49),(0x23c70,24,50),(30565,24,53),(12257,24,54),(39248,25,54),(75276,26,52),(0x5e48e,26,54),(0x2b1da,27,53),(0x4468d,27,55),(0xa7cfb,29,36),(53233,29,46),(75378,29,47),(0x6113c,29,50),(0xa2d35,31,45),(0x22ec1,31,53),(0x386b8,32,34),(47131,32,47),(0x301a0,32,50),(0xaad30,32,54),(12834,33,40),(50458,33,52),(65590,34,34),(0x1f73e7,34,35),(0x38ffc4,34,36),(31155,34,40),(0x640b8,34,44),(0x2fdd3a,34,45),(81236,35,40),(0x1fe9ef,35,46),(0x2eb1c2,35,47),(0x43ea9,35,48),(0x264212,35,54),(0x279988,36,50),(0x1bf1a1,36,55),(51647,39,45),(42394,40,45),(30577,40,50),(41101,40,55),(2921,42,55),(0x26cfb,45,47),(68708,45,49),(0x2d6b4,45,52),(0x1b5a3,46,46),(0x53ba3,46,52),(0xb9795,47,55),(0x189a6,48,52),(97078,50,52),(56729,50,54),(0xcb863,52,55),(30617,53,54),(0x4d6d1,54,54),(0x8e5b3,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(874,![3,-4,34,10,-37,2,0,-40,-7,33,-11,30,10]),(997,![17,19,-9,5,29,-30,-22,-10,-17,-11,-5,26,40]),(11041,![1,-2,-1,4,-1,1,1,0,-1,-2,3,1,1]),(34,![8,-24,-12,40,-14,6,8,-2,-6,-20,34,6,11]),(732,![27,8,-4,9,-14,-22,-7,19,-2,40,13,-33,11])]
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
theorem conclusion : AffineWireTree.Solves t14423 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14423

namespace W113Vega13.C00.N14424
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14424
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14424.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2f08383700da1a,0x1000210111100,[.raw 2 0x1ff755f 10 0x1320207040137020904]⟩,⟨2,0x105a197647a0210c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0xa85a30340cdd162,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x6e302a09df40892,0x111201000011,[.raw 2 0x357dff5 10 0x1370209040132020704]⟩,⟨2,0x10c5162004d49788,0x1000200111100,[.raw 2 0x1fff55f 10 0x1320201370209020706]⟩,⟨2,0x3176793797b038f4,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x3d8d2dcc674fbce,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x2570f83e7ee9396e,0x1001010101120,[.raw 2 0x1f7775f 8 0x133020137020404]⟩,⟨2,0x127c620398c0630e,0x1000010101120,[.raw 2 0x1ff775f 22 0x13602012a01290128012701261421461d141a01af11]⟩,⟨2,0x82a5c63e109546a,0x110101010021,[.raw 2 0x35dddfd 8 0x137020404013302]⟩,⟨2,0x10f9cd2b958a1112,0x110012000111,[.raw 2 0x35f7fd5 27 0x12d0205370536053505340a30052f0220021d041802170a030f17]⟩,⟨2,0x8ef2f38eddbf630,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x146ff03704ca22e,0x1000010201111,[.raw 2 0x1ff7f55 27 0x136012f012d06053705340530052d0a220220021d021c04180a13]⟩,⟨2,0x62c13ee6a38da30,0x110201001011,[.raw 2 0x35fdf75 23 0x1370203040537053205300a2d052b0a22021d08180a11]⟩,⟨2,0x1ec6d2f3da0f4d4,0x110101001021,[.raw 2 0x35ddf7d 25 0x13702030405360534053205300a2d0a22041d021a04180a13]⟩,⟨2,0x9783c0d1d841a6a,0x1001210110100,[.raw 2 0x1f775df 23 0x537053205300a2d052b0a22021d08180a110137020304]⟩,⟨2,0x1a5bba8d5e72a15c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1305f9c3e571feb0,0x111101210000,[.raw 2 0x355ddff 27 0x53705340530052d0a220220021d021c04180a130136012f012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14424.length) := [(0x8ea0c71f98d82d0,3,40),(0x14b2aac890bfc3c0,4,40),(0x42126d2411280428,11,33),(0x276ae891bb1553fc,13,13),(0x2b04065da47508,13,40),(0x3830c4eea10920,14,14),(0x99d803096bdb1c,14,22),(0x11c708b907e5f082,14,48),(0x2027666585978e0,14,49),(0x43ba4cf70474ad06,14,54),(0x48103ad66b386290,14,55),(0x2e9c22d6b97b16a0,15,50),(0x2c667c45a4714a46,16,45),(0x2a76458b90420296,16,50),(0xc794c57e6023720,17,35),(0x3f4cdf0f02b7365e,17,48),(0xc0e48e804caae28,18,22),(0x206618b1a829b12c,18,35),(0x2c734ed0ff135c4,18,46),(0x14d55e1b0a56675c,18,50),(0x1cf3ff884c3c5ca0,20,24),(0x57b0cb5f50cf2a0,22,31),(0x5e6f7acf1b22a1e,22,40),(0x146ce3949b40f9e,22,42),(0x36210e646cc71a6,22,44),(0x9be4e96d8d65ef36,22,45),(0x1f3a9e6c4359c980,22,48),(0xb1b1e627a660d052,22,54),(0x16a4d37661b44180,24,24),(0x113b52a66af87e88,24,30),(0x300a8f16122d090,24,32),(0x3d51b797770ca1d4,24,34),(0x2dadba4730e68c8,24,39),(0x47f76166076f0f4,24,40),(0x1ea8dbcbbb8650ea,24,52),(0x805551e7bd2e669e,24,55),(0x18e37dc01f19fb8c,25,29),(0x36814ca488dc60,26,40),(0x2c3af43317abf202,26,47),(0x20eaeb311bebe928,26,48),(0x4d9192cfcc0312a0,26,54),(0x62f0235dfa19ec80,27,45),(0x46e88e3f0c36a5c,29,29),(0x5811c65174b7ec60,29,34),(0x164aae5cb3dc0c66,29,52),(0x596af68b08943fba,29,55),(0x15ce05e069d56d70,31,32),(0x222e95e986114620,31,50),(0x6d5fe01536ba86c,32,32),(0x10f722aaf1919da,32,39),(0xd811095b95a3c8,32,49),(0x8679023cc356c974,32,55),(0xee29e047d5a1200,33,34),(0xb1ceeaab3559e38,33,50),(0x52c165c3a2791c1c,33,54),(0x6ab5e0d0f47061ee,33,55),(0x18a8b771c2fad56e,35,39),(0xda65215353bdd78,35,40),(0x10d37bcd4da8d43,39,45),(0x7baca56fd710e8b,40,45),(0xef4e6eca726e48,42,45),(0x2705ca012e843e6c,46,46),(0x89a759f1ab42158,46,54),(0x3a0d052f0884c6e,48,48)]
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
theorem conclusion : AffineWireTree.Solves t14424 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14424

namespace W113Vega13.C00.N14429
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14429
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14429.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x38549,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201360133012d06]⟩,⟨2,0x2019c,0x2000100111100,[.raw 2 0x3fdf55f 10 0x132020138012d012b06]⟩,⟨2,0x1efa1,0x1001010201110,[.raw 2 0x1f77f57 10 0x1330201360224022306]⟩,⟨2,81469,0x1002010101110,[.raw 2 0x1ff7757 6 0x13302013602]⟩,⟨2,59560,0x1001010101210,[.raw 2 0x1f77777 10 0x133020137012f012d06]⟩,⟨2,58866,0x121101010001,[.raw 2 0x375ddfd 12 0x13602013a0132012b022308]⟩,⟨2,9533,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1370133012f06012d02]⟩,⟨2,35926,0x110101010201,[.raw 2 0x35dddfd 10 0x137012f012d06013302]⟩,⟨2,66623,0x1001102111000,[.raw 2 0x1f5f57f 12 0x134012f012c020308012d02]⟩,⟨2,36265,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d020134012f012c020308]⟩,⟨2,47683,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201370133012f06]⟩,⟨2,40621,0x110211000110,[.raw 2 0x35f5fd7 31 0x1e13a4b39323701af344b2d01af2c032902273c1f1e1b141903c217012f02]⟩,⟨2,74360,0x110210001110,[.raw 2 0x35f7f57 10 0x13a02012f012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14429.length) := [(2087,0,0),(5573,0,1),(4431,0,2),(4870,0,3),(4583,0,4),(4401,0,5),(4507,0,6),(5400,0,7),(4314,0,8),(5442,0,9),(5026,0,10),(4330,0,11),(5130,0,12),(0x319eff,0,35),(2128,1,1),(3544,1,2),(4315,1,3),(6198,1,4),(4915,1,5),(4798,1,6),(4933,1,7),(5532,1,8),(5171,1,9),(4267,1,10),(6075,1,11),(4297,1,12),(1801,2,2),(5279,2,3),(3744,2,4),(5083,2,5),(5326,2,6),(4795,2,7),(4922,2,8),(6489,2,9),(5751,2,10),(4715,2,11),(5441,2,12),(2678,3,3),(4571,3,4),(4966,3,5),(5065,3,6),(4990,3,7),(4562,3,8),(3683,3,9),(5198,3,10),(4168,3,11),(5210,3,12),(0x611ad,3,36),(0x2891e,3,40),(0x32382c,3,45),(0x188d41,3,48),(0x617b6c,3,50),(0x218b0e,3,57),(0x18f9fd,3,58),(3236,4,4),(4097,4,5),(3944,4,6),(6331,4,7),(4300,4,8),(4775,4,9),(4387,4,10),(4833,4,11),(4853,4,12),(2368,5,5),(4854,5,6),(4704,5,7),(4518,5,8),(5100,5,9),(5112,5,10),(4343,5,11),(5027,5,12),(2474,6,6),(4585,6,7),(4540,6,8),(4682,6,9),(5135,6,10),(4255,6,11),(5053,6,12),(2881,7,7),(4653,7,8),(2858,7,9),(4488,7,10),(4680,7,11),(4850,7,12),(0x74a35,7,47),(0x1b937,7,53),(2294,8,8),(5630,8,9),(4776,8,10),(4669,8,11),(4718,8,12),(2229,9,9),(3501,9,10),(5935,9,11),(3372,9,12),(0x9f0ec,9,52),(2500,10,10),(4338,10,11),(4956,10,12),(2538,11,11),(4394,11,12),(2500,12,12),(0x246f0,13,34),(65894,13,46),(54365,13,48),(0xd3736,14,35),(43731,16,58),(0x10d7cc,18,35),(5583,22,35),(0x44766,22,45),(0x298c4,22,48),(0x4b344,22,58),(0x20ce9,23,58),(0xf1b84,24,34),(0x6f304,24,36),(2346,24,52),(28141,24,53),(0x3c752,25,47),(0x1e489,25,50),(58855,25,57),(0x5e4df,25,58),(0xa0035,26,36),(0x29a87,26,46),(0x466fb,26,47),(0x31472,26,48),(0x6a4a2,26,52),(0x2642d,29,48),(0x3323f,31,35),(90697,31,58),(0x2ee738,34,35),(0x7caa2,34,54),(0x2889c4,34,55),(0x136129,34,58),(0x2af3ef,35,36),(0x20c0e,35,40),(0x15c6b7,35,43),(0xd8d0f,35,47),(0x27d2db,35,51),(0x20d111,35,57),(0x12ebd2,36,54),(0x5a22cc,36,55),(0xe95d0,36,58),(785,40,40),(1483,40,46),(18099,40,47),(44363,40,53),(30143,40,54),(0x1fa35,43,58),(0xe4f01,45,45),(0xe3584,45,51),(0x36a1e,45,52),(0x4fefd,45,53),(0x21ed9,47,48),(0x5c3cd,47,57),(0x99a51,48,52),(25062,48,54),(0x11901d,48,55),(0x255d3,51,52),(0x99e4a,51,57),(0x1319df,51,58),(0x36ce3,52,52),(0x4e924,52,55),(0x5e646,53,58),(0x1a8a1,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x19ec7,![1,1,1,1,0,-1,-1,-2,-2,-1,0,3,4]),(823,![7,2,-23,11,39,-6,-6,40,-9,-31,2,-7,12]),(322,![2,40,-14,-32,35,-14,-22,-1,8,28,-32,32,-27]),(71755,![4,3,1,-1,-2,0,-2,1,1,0,-1,-4,1]),(347,![24,-14,24,-6,15,11,5,-19,15,-40,-16,15,-16])]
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
theorem conclusion : AffineWireTree.Solves t14429 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14429

namespace W113Vega13.C00.N14430
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14430
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14430.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2a546,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201360133012d06]⟩,⟨2,0x35e18,0x2000100111100,[.raw 2 0x3fdf55f 10 0x132020138012d012b06]⟩,⟨2,0x2204b,0x1001010201110,[.raw 2 0x1f77f57 10 0x1330201360224022306]⟩,⟨2,15057,0x112101010001,[.raw 2 0x35dddfd 6 0x13602013302]⟩,⟨2,0x1c5ce,0x1002010101110,[.raw 2 0x1ff7757 6 0x13302013602]⟩,⟨2,1533,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1370133012f06012d02]⟩,⟨2,0x214fd,0x110102001110,[.raw 2 0x35dff57 8 0x13102013a020704]⟩,⟨2,25038,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d020134012f012c020308]⟩,⟨2,0x1da0e,0x1001102111000,[.raw 2 0x1f5f57f 12 0x134012f012c020308012d02]⟩,⟨2,50980,0x111011000211,[.raw 2 0x3575ff5 10 0x1360133012d06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14430.length) := [(3262,0,0),(6115,0,1),(5439,0,2),(5437,0,3),(6458,0,4),(6084,0,5),(6102,0,6),(6246,0,7),(6467,0,8),(6444,0,9),(4797,0,10),(5730,0,11),(4755,0,12),(2237,1,1),(5960,1,2),(6135,1,3),(4645,1,4),(6728,1,5),(6822,1,6),(5797,1,7),(6030,1,8),(5197,1,9),(7264,1,10),(4943,1,11),(5602,1,12),(3483,2,2),(5603,2,3),(5639,2,4),(5857,2,5),(5983,2,6),(5079,2,7),(6056,2,8),(5185,2,9),(6000,2,10),(5779,2,11),(5964,2,12),(3028,3,3),(6896,3,4),(5412,3,5),(5390,3,6),(5896,3,7),(6619,3,8),(6298,3,9),(5267,3,10),(6846,3,11),(5810,3,12),(0x4cd6f,3,16),(56824,3,22),(0x9edeb,3,31),(0x25c1d,3,40),(0x3559a5,3,45),(0x9bffe7,3,50),(0x1e4ee2,3,51),(0x8adc5,3,52),(0x162b49,3,57),(2647,4,4),(6524,4,5),(6445,4,6),(6208,4,7),(6306,4,8),(5438,4,9),(6483,4,10),(5224,4,11),(5687,4,12),(0xd0881,4,34),(0xa4bac,4,52),(2841,5,5),(5589,5,6),(5809,5,7),(5778,5,8),(6291,5,9),(5019,5,10),(6212,5,11),(5964,5,12),(2803,6,6),(5781,6,7),(5768,6,8),(6217,6,9),(5045,6,10),(6246,6,11),(5863,6,12),(3042,7,7),(5491,7,8),(5570,7,9),(6503,7,10),(6110,7,11),(6779,7,12),(0x26d61f,7,47),(7865,7,52),(3010,8,8),(5491,8,9),(5509,8,10),(5926,8,11),(6063,8,12),(3052,9,9),(6912,9,10),(5739,9,11),(6293,9,12),(2690,10,10),(7109,10,11),(6270,10,12),(2759,11,11),(5941,11,12),(2807,12,12),(17273,13,52),(0x12c086,14,35),(0x4f5c8,22,45),(72565,22,56),(0x450bf,23,34),(0x18f30,24,31),(0xca83b,24,34),(0x195882,24,36),(96808,24,49),(0x348a5,24,52),(60964,24,56),(7169,25,57),(32314,25,58),(0x14c5fb,26,34),(0x683f7,26,36),(0x7398c,26,48),(0x91557,26,52),(0x196fe,26,56),(21847,29,40),(0x9f62f,31,34),(0x3192f,31,35),(0x9abae,31,45),(0x3316d,31,55),(0xb8380,32,34),(0x7474e,34,44),(0xa9c57,34,45),(0xc3582,34,53),(3554,34,54),(0x50ba5,34,55),(0x223147,34,57),(0x3721aa,35,36),(0x23da9,35,40),(7352,35,42),(0x94490,35,46),(0x135297,35,47),(0x14b1ea,35,52),(0x882d1,35,54),(0x282dc7,35,56),(0x9b3ec,35,57),(0x1878fa,36,54),(0x484fa5,36,55),(0xe9640,36,58),(1328,40,40),(2789,40,54),(10321,40,55),(0x3a51d,45,45),(0x37cae,45,49),(0x124f49,45,51),(0x2ce2a,46,52),(9006,46,58),(12372,47,57),(0x43258,48,52),(0x101469,48,55),(0x1f487,48,58),(22628,49,51),(0x38fa0,51,51),(0x671df,51,55),(0x5d2c4,52,55),(21819,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2113,![1,2,1,1,0,-1,-1,-2,-2,-1,0,2,4]),(793,![8,17,7,7,2,-15,-15,-18,-19,-10,0,23,40]),(604,![24,7,-30,5,37,-4,-4,40,-1,-33,-9,-18,11]),(125,![11,-33,-1,27,-23,14,14,-8,-6,-28,40,-21,16]),(34,![1,-20,-40,-25,17,2,2,-20,13,6,20,25,5]),(606,![9,34,-9,-3,40,-16,-16,-5,-15,-11,-12,-1,20]),(368,![33,3,-15,-16,14,12,12,-4,17,17,-37,-13,-40]),(863,![2,-9,-40,0,7,-2,-2,11,-3,26,18,18,4]),(2341,![5,-16,-2,40,14,-5,-5,-10,25,-8,-6,10,-1])]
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
theorem conclusion : AffineWireTree.Solves t14430 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14430

namespace W113Vega13.C00.N14431
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14431
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14431.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x447b0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x1c9e2,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,2159,0x110101010201,[.raw 2 0x35dddfd 10 0x1360132012d06013302]⟩,⟨2,59068,0x112101010001,[.raw 2 0x35dddfd 6 0x13602013302]⟩,⟨2,0x20e50,0x1002010101110,[.raw 2 0x1ff7757 6 0x13302013602]⟩,⟨2,77912,0x1001010101210,[.raw 2 0x1f77777 10 0x1330201360132012d06]⟩,⟨2,39801,0x1001010201110,[.raw 2 0x1f77f57 10 0x1330201360224022306]⟩,⟨2,45655,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,86634,0x1001102111000,[.raw 2 0x1f5f57f 14 0x13901340132012f012c0a012d02]⟩,⟨2,0x2013b,0x110012000111,[.raw 2 0x35f7fd5 14 0x12d02013901340132012f012c0a]⟩,⟨2,23042,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,1891,0x101101211001,[.raw 2 0x375dd7d 16 0x139012f012c0601340132012d022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14431.length) := [(4743,0,0),(9976,0,1),(11515,0,2),(10725,0,3),(9249,0,4),(10926,0,5),(10789,0,6),(10849,0,7),(10551,0,8),(10903,0,9),(10912,0,10),(10162,0,11),(9723,0,12),(0x23c030,0,34),(0x279bc,0,57),(4408,1,1),(10737,1,2),(10143,1,3),(10505,1,4),(10940,1,5),(10989,1,6),(10025,1,7),(10363,1,8),(10539,1,9),(11360,1,10),(11362,1,11),(10151,1,12),(4331,2,2),(10184,2,3),(12502,2,4),(10847,2,5),(11270,2,6),(9412,2,7),(9991,2,8),(10471,2,9),(9527,2,10),(10807,2,11),(11218,2,12),(4620,3,3),(10564,3,4),(10588,3,5),(10146,3,6),(10254,3,7),(11686,3,8),(11009,3,9),(10529,3,10),(11159,3,11),(9424,3,12),(3952,4,4),(10557,4,5),(9986,4,6),(11680,4,7),(11761,4,8),(10839,4,9),(11301,4,10),(9861,4,11),(8764,4,12),(4918,5,5),(9687,5,6),(10939,5,7),(10728,5,8),(10241,5,9),(10783,5,10),(10694,5,11),(10937,5,12),(4526,6,6),(11360,6,7),(11684,6,8),(10443,6,9),(11026,6,10),(10732,6,11),(10188,6,12),(4689,7,7),(9809,7,8),(10851,7,9),(9939,7,10),(11099,7,11),(11070,7,12),(0x15130e,7,47),(4052,8,8),(10304,8,9),(10087,8,10),(10450,8,11),(12505,8,12),(4740,9,9),(11009,9,10),(10545,9,11),(11297,9,12),(4652,10,10),(10106,10,11),(10845,10,12),(4711,11,11),(10315,11,12),(0x4d551,11,52),(4048,12,12),(4125,13,34),(0x2489a,13,52),(0x2561c,13,57),(0x1066ad,14,35),(52693,14,52),(0x419ee,14,57),(0x22cb0,18,57),(0xb92d9,22,35),(52272,22,48),(0x19a20a,24,34),(0x307d1,24,36),(0x2dccf,24,52),(0x60f1c,24,57),(0x1d88b,25,34),(0x114170,26,36),(39177,26,48),(0x42c20,26,52),(0x1ef80,26,56),(0x118e26,29,34),(394,29,40),(0x888ca,29,48),(87894,29,52),(0xe1d82,31,34),(0x1b74d,31,45),(5816,33,40),(32886,33,48),(0x2a6ed3,34,36),(0xa667d,34,43),(0x12f994,34,45),(0x1135c0,34,50),(0x22cc4,34,53),(0xdc893,34,55),(7406,35,39),(0x2dcf7,35,40),(0x92872,35,47),(0x35e9d,35,48),(0x68653,35,49),(74719,35,54),(0x2bf9dc,35,56),(11088,36,40),(0x3fa3ed,36,47),(0x219028,36,50),(0xcf7b8,36,53),(0x9e6166,36,55),(0x48880f,36,57),(1656,40,46),(41213,40,50),(0x11c3fd,45,45),(0x1d5562,45,51),(0x46e8f,46,47),(0x75cf7,46,57),(76925,47,55),(0x54425,47,57),(0xdeb41,48,50),(0x210a5,48,52),(0x32abf,48,53),(39866,48,55),(0x1e467b,50,51),(0x129e0b,50,56),(0x6b71c,50,57),(0x2272c,51,55),(0x6ef17,52,54),(0x4d6c4,52,55),(0x27f26,52,56),(0x11ae27,54,57),(22681,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(12656,![1,2,0,1,1,-2,-2,-1,-2,-1,0,2,4]),(1244,![15,-40,-34,-36,36,10,10,-31,9,0,7,40,-6]),(791,![25,17,-20,4,40,-16,-16,11,-14,-17,-2,0,33]),(122,![14,36,-37,-18,8,15,13,-9,27,12,-40,-21,-27]),(8237,![1,0,1,4,0,1,0,0,1,-2,-1,0,-1]),(122,![14,14,13,-14,-13,-22,-37,16,40,-9,13,10,-12]),(1098,![17,8,-40,-1,17,14,-3,25,26,-5,-10,-33,-17]),(348,![21,14,-22,14,34,-6,9,-19,-28,-9,-17,5,40]),(1268,![3,6,-5,-20,8,-5,-13,-11,3,40,-20,9,-8])]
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
theorem conclusion : AffineWireTree.Solves t14431 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14431

namespace W113Vega13.C00.N14432
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14432.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x28139,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201360133012d06]⟩,⟨2,2015,0x1100100111200,[.raw 2 0x17df57f 12 0x132020b0401380136013306]⟩,⟨2,0x3255c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x26f59,0x1001010201110,[.raw 2 0x1f77f57 10 0x1330201360224022306]⟩,⟨2,88908,0x1002010101110,[.raw 2 0x1ff7757 6 0x13302013602]⟩,⟨2,25380,0x112101010001,[.raw 2 0x35dddfd 6 0x13602013302]⟩,⟨2,0x240a0,0x110102001110,[.raw 2 0x35dff57 12 0x1310201380130012f020708]⟩,⟨2,31193,0x111011000211,[.raw 2 0x3575ff5 10 0x1360133012d06013202]⟩,⟨2,20460,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x1c238,0x1001102111000,[.raw 2 0x1f5f57f 12 0x134012f012c020308012d02]⟩,⟨2,15685,0x1001012110001,[.raw 2 0x1f775fd 12 0x1380130012f020708013102]⟩,⟨2,23585,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201370133012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14432.length) := [(5968,0,0),(10171,0,1),(10747,0,2),(10612,0,3),(10803,0,4),(10944,0,5),(10984,0,6),(10032,0,7),(11065,0,8),(10686,0,9),(10556,0,10),(11119,0,11),(10729,0,12),(6309,1,1),(12264,1,2),(10205,1,3),(10524,1,4),(10051,1,5),(10039,1,6),(10257,1,7),(10224,1,8),(10763,1,9),(9983,1,10),(10634,1,11),(11052,1,12),(5979,2,2),(10282,2,3),(10876,2,4),(10238,2,5),(10182,2,6),(11161,2,7),(10611,2,8),(10946,2,9),(9243,2,10),(10366,2,11),(10324,2,12),(5519,3,3),(10671,3,4),(10906,3,5),(10943,3,6),(10889,3,7),(10758,3,8),(10607,3,9),(11352,3,10),(0x991543,3,11),(30516,3,12),(0x7d803,3,14),(78145,3,24),(0x20ded3,3,36),(0x2a059,3,40),(0xa283de,3,50),(0x1711b6,3,51),(0x7aaed,3,52),(5262,4,4),(10760,4,5),(10753,4,6),(9751,4,7),(10672,4,8),(10640,4,9),(11293,4,10),(11134,4,11),(11216,4,12),(0x485e77,4,34),(5524,5,5),(11030,5,6),(10964,5,7),(10924,5,8),(10698,5,9),(11067,5,10),(10765,5,11),(10508,5,12),(5569,6,6),(10938,6,7),(10937,6,8),(10733,6,9),(11105,6,10),(10785,6,11),(10512,6,12),(4886,7,7),(10670,7,8),(10903,7,9),(11720,7,10),(11191,7,11),(10961,7,12),(9504,7,29),(0x2a15d2,7,47),(5472,8,8),(10951,8,9),(10716,8,10),(10885,8,11),(10621,8,12),(5670,9,9),(10191,9,10),(10862,9,11),(10606,9,12),(5923,10,10),(10387,10,11),(10801,10,12),(5360,11,11),(10784,11,12),(0x8ed6a,11,22),(0x23fb4b,11,45),(0x80ddf,11,51),(0x2115c,11,56),(5656,12,12),(0x44eb7,13,48),(0x21bf3,13,52),(0x112d7d,14,35),(51039,14,48),(0x3dbed,15,34),(0x4af61,16,56),(0x7882f,17,34),(0x2263c,18,55),(0x2a0af,18,56),(38182,19,34),(0x292e6,21,34),(92060,23,34),(9558,24,31),(0xe6d1b,24,34),(0x1d26e1,24,36),(0x67625,24,48),(0x1f905,24,49),(0x46e5c,24,52),(0x6d66b,26,36),(0x924da,26,52),(16546,29,40),(0x54989,29,48),(0x49826,31,55),(0x31998,31,56),(15541,34,42),(0xf2424,34,44),(0x1e9461,34,47),(0x5b90b,34,48),(0xb492a,34,50),(0x3e9c47,35,36),(90676,35,40),(0x8dd7d,35,47),(0xe2467,35,52),(0xfd77e,36,48),(0x1c3a45,36,54),(0x320117,36,55),(23305,39,45),(1566,39,56),(1396,40,40),(8602,40,45),(10073,40,46),(9798,40,54),(365,40,55),(379,41,48),(0x5d164,45,51),(97185,46,47),(0x876f6,47,48),(0xa549b,47,56),(0xba7af,48,48),(0xc7295,48,50),(0x79bd0,48,52),(8252,48,55),(0x23c0c,50,50),(23520,51,55),(0x41486,52,54),(0x5cdbf,52,55),(0x8b6cc,52,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(962,![15,24,4,4,12,-15,-15,-13,-20,-22,0,13,40]),(627,![21,8,-28,-1,37,-4,-4,40,5,-4,-24,-17,-5]),(21223,![0,3,-3,-1,4,-2,-2,1,-1,-2,1,-1,3]),(146,![0,30,-27,-7,40,-16,-16,8,-9,-19,7,-14,26]),(1345,![40,-14,-10,-4,15,6,6,-4,10,-9,-10,-1,-9]),(579,![9,25,25,-15,3,-12,-12,-5,3,18,-40,4,2])]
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
theorem conclusion : AffineWireTree.Solves t14432 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14432

namespace W113Vega13.C00.N14433
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14433
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14433.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x30fb94762a8f131d8508,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0xaf3ea58e35d4ba83a0f4,0x2000100111100,[.raw 2 0x3fdf55f 38 0x1320202de3701e13432307d2e01af2d012a092801c82464225a1d01c80e1e0d02de0b06eb1b]⟩,⟨2,0x309a13a1f2ea716cbbc6,0x2111011000011,[.raw 2 0x3575ff5 38 0x2de3701e13432307d2e01af2d012a092801c82464225a1d01c80e1e0d02de0b06eb1b013202]⟩,⟨2,0x5108bbecb8943200f888,0x1001010201110,[.raw 2 0x1f77f57 10 0x1330201360224022306]⟩,⟨2,0x9e97f6b20bc515ab6a,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,0x3e73ed6733bd40344ba2,0x1002010101110,[.raw 2 0x1ff7757 6 0x13302013602]⟩,⟨2,0x70b568fa5ad2a4961be,0x1000210101110,[.raw 2 0x1ff7757 8 0x133022404013602]⟩,⟨2,0x1252fa376e212fb4899a,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d020134012f012c020308]⟩,⟨2,0xf6dec07c4391b05e38,0x1010010201110,[.raw 2 0x1df7f57 18 0x1340132012d022202030a01370136012c06]⟩,⟨2,0x62763bf2fe93084b1b8,0x110101010201,[.raw 2 0x35dddfd 10 0x1360132012d06013302]⟩,⟨2,0x247e7c22a7bc1267d456,0x112101010001,[.raw 2 0x35dddfd 6 0x13602013302]⟩,⟨2,0x6eb5e96cf90adaebb9a,0x101101210001,[.raw 2 0x375ddfd 18 0x1370136012c0601340132012d022202030a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14433.length) := [(0x516ff89c6dfded6cc21c,3,14),(0x34890f3bb1dc5c7eb36c,3,40),(0x11a1f13005c8ff661d5c,3,42),(0x100c8774eeba8af72e2e,3,52),(0x56e8a21c6f278bc87038,7,54),(0x15fda2871431aa188e54,11,52),(0x176c0f1e40015600821c,13,46),(0x3d0381b7cd3b2d20781c,13,52),(0x32a9910003eabf317af2,13,55),(0x1acd53be6e5d04b20ccfc,14,35),(0xb5466d83ebd566191012,14,45),(0x5381267ffa9ce2a8551c,14,48),(0x67b3dfa5a556f571df12,14,55),(0x10309ae88a6183bc5c040,16,45),(0x62ec90b84dc83a5ba692,16,50),(0x6fee48d64c4e91ddcd64,18,35),(0xb64482ec7d641a773768,18,45),(0x66e8df26cdf1534bd0c6,18,50),(0x94104766b17198186a4c,22,36),(0x150906c21e2491c9a134,22,44),(0xa01b0e9d059d8dacc3de,22,45),(0x1475c1d0ee06ef3ed590,23,34),(0x33777dd1993ce2f683f4,24,24),(0x19e96612a690c9003e4,24,25),(0x5c0343ea02794f8ccdc,24,28),(0x3fb584f3b00e424d48c,24,29),(0x2b5b4cd46491326c3ed8,24,32),(0x13f4f074e96cfe43b7560,24,34),(0x344426a5368e8b963f568,24,36),(0x8d3aa883b8a3cc020d56,24,44),(0x2f254e8e7dd491c45d46,24,52),(0xe3a0dddc5a45380c3f48,24,53),(0x18a5522ca14d314ef5384,24,55),(0x14aff9a6403c93499c780,26,36),(0x53da401da7e9a75a8c54,26,46),(0x94de24d1d83afcb5ae54,26,48),(0x3f460c0d4d17bd8ae75e,26,52),(0x739b3a6e885611a94924,26,55),(0x1ab667e7861a9de83720,27,29),(0x54fccbae0b7482792098,29,34),(0x61d9f5095d4fdd15e784,29,36),(0x161a761f89497d7b42c,29,40),(0x656f4e7c23510a93a030,29,44),(0x84b3d2d6455ced5f89a0,29,52),(0x5134daa54e25cd8b94f2,30,54),(0x1fe0f03470a32c71d770,31,32),(0xa6922c7f944f1a2476fa,31,45),(0x7c83fe27330eb6f329a6,31,50),(0x2fed9de874bdb7502020,31,52),(0x253d846a1ec20cf1e0698,32,36),(0x766e58291988928f2a6,32,44),(0x32e404fe336ca724c3c,32,53),(0x1b3f1d989267781505e0,32,55),(0x28bad3648fd25744c332,33,45),(0x653491b41b3bf7999b9c,33,48),(0x1a1baecb4b6ea846dff5e,33,55),(0x7a85451fc190d0f8ab74,34,53),(0x604aab719a62056a885a,35,40),(0x15bf033726987ed51c14,35,42),(0x5ba108822b14a07fd1eca,36,54),(0x227e4207342961c6c0bb,40,54),(0x4d70f6756460f3577c80,44,49),(0x7d19dcacb32991d7707e,45,46),(0xdf035d592c99e0ba9cd6,45,49),(0x197a1e05844947a61e29f,45,53),(0x4244fb179519b872bed7,45,55),(0xe6582cfdb4ac8f597af4,46,46),(0x2e35877ebef526ba0db2,48,48),(0x162a215b20d037eb815d,48,49),(0x20cb559b64e3a3edaa3f0,49,50),(0x4183402a949aae25d3db,49,53),(0x398871ed4dc82a68ed16,50,51),(0x17c9904dccf7b08a0de62,50,55),(0x162207abe29115f78f69e,51,52),(0x19e89a25eb1b3eee84f3,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x12527905011a9eadf484,![2,-4,-1,2,-1,1,1,-1,-1,-2,4,0,1]),(0x14b2b8b6c74e5c1ce820,![0,0,3,1,1,1,-2,-1,2,-4,-1,1,-1]),(0xfb2986d0eec2804de0,![8,-12,-23,-25,29,-22,23,-40,31,-1,12,23,-20]),(0x366c53c7c54611397f1c,![1,1,-2,0,4,-1,-2,3,0,-2,0,0,1])]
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
theorem conclusion : AffineWireTree.Solves t14433 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14433

namespace W113Vega13.C00.N14438
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14438
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14438.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x26f7a,0x1001010110200,[.raw 2 0x1f775ff 8 0x139020131020004]⟩,⟨2,0x1d7f3,0x1001010110201,[.raw 2 0x1f775fd 8 0x139020004013102]⟩,⟨2,0x1bd9a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x2d307,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,39283,0x110101001210,[.raw 2 0x35ddf77 8 0x131020139020004]⟩,⟨2,66730,0x1001102111000,[.raw 2 0x1f5f57f 12 0x134012f012c020308012d02]⟩,⟨2,81493,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x12f012c012b06013602]⟩,⟨2,0x1cfc6,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d020134012f012c020308]⟩,⟨2,12362,0x110210001110,[.raw 2 0x35f7f57 10 0x13602012f012c012b06]⟩,⟨2,46583,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012c020304]⟩,⟨2,55226,0x2001010100110,[.raw 2 0x3f777d7 8 0x13802012e020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14438.length) := [(11892,0,0),(23956,0,1),(24818,0,2),(25079,0,3),(24566,0,4),(25603,0,5),(25455,0,6),(24813,0,7),(25614,0,8),(25130,0,9),(24477,0,10),(23845,0,11),(24667,0,12),(0x99c22,0,43),(0x59286,0,52),(0x2f2b8b,0,55),(11900,1,1),(24894,1,2),(24829,1,3),(24118,1,4),(25799,1,5),(25709,1,6),(25253,1,7),(25736,1,8),(25448,1,9),(24463,1,10),(23983,1,11),(23937,1,12),(12307,2,2),(24933,2,3),(25126,2,4),(24769,2,5),(24795,2,6),(24615,2,7),(24773,2,8),(24691,2,9),(24827,2,10),(24737,2,11),(25283,2,12),(12328,3,3),(24543,3,4),(24820,3,5),(24846,3,6),(25130,3,7),(24839,3,8),(25003,3,9),(24926,3,10),(25156,3,11),(24322,3,12),(0x339e62,3,34),(0x20de79,3,36),(47074,3,40),(0x11e0d8,3,43),(0xea7dd,3,46),(0xf447b,3,48),(0x1720a5,3,52),(0x115b85,3,53),(72781,3,55),(11928,4,4),(25487,4,5),(25435,4,6),(25621,4,7),(25456,4,8),(25610,4,9),(24703,4,10),(24695,4,11),(23381,4,12),(0x33113e,4,47),(12015,5,5),(24084,5,6),(24464,5,7),(24048,5,8),(24339,5,9),(25128,5,10),(25546,5,11),(25638,5,12),(12096,6,6),(24424,6,7),(24119,6,8),(24281,6,9),(25072,6,10),(25388,6,11),(25630,6,12),(12070,7,7),(24478,7,8),(24280,7,9),(24872,7,10),(24732,7,11),(26052,7,12),(12028,8,8),(24243,8,9),(25127,8,10),(25557,8,11),(25608,8,12),(12152,9,9),(24953,9,10),(25027,9,11),(25952,9,12),(0x78bf5,9,50),(0x20fcb3,9,52),(0x9201b,9,53),(12366,10,10),(24526,10,11),(24722,10,12),(11946,11,11),(24856,11,12),(0x2fdb09,11,35),(0x31478,11,50),(11302,12,12),(0xf71a8,13,35),(0x6266a,13,47),(0x70f63,16,35),(0x4d916,19,35),(0x94d49,20,35),(856,23,40),(0x1b926a,24,34),(0x4cd3c,25,34),(1414,25,40),(0x250c6,25,47),(0x21bab,26,52),(74828,26,53),(0x1c5a2,29,29),(0xf2708,29,35),(0xeb917,29,36),(41625,29,46),(0x1a5a7,29,47),(17321,29,48),(0x719b5,29,50),(0x987b2,29,52),(0x80d18,29,53),(0x195e5,31,54),(0xdab1a,32,34),(0x8232c,32,36),(0x49139,33,53),(6319,34,44),(10106,35,39),(0xcb765,35,46),(0x915e1,35,48),(4601,35,49),(0x35db6,35,51),(0x93ce5,35,54),(0xbead0,35,55),(0x281609,36,54),(0xe26f7,36,57),(4690,40,57),(0x5d687,43,53),(81784,43,55),(76030,44,46),(0x1110c2,45,50),(0x155595,45,52),(0x2e3ac,45,55),(90887,46,48),(0x103a08,47,47),(59953,47,53),(0x7562b,47,57),(25234,48,48),(0xad6f0,48,50),(0x96295,48,53),(45885,49,50),(0x68611,49,54),(0x84c65,50,51),(0xa1ed0,50,54),(92530,50,55),(0xb94a5,52,54),(0x13c646,52,57),(0xee3fa,53,55),(0xcb790,53,57),(0x4d12d,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(41195,![0,0,1,1,-4,0,1,-1,0,0,-1,3,3]),(430,![21,31,-6,4,29,-27,-25,-20,-27,-23,8,17,40]),(2362,![37,17,12,-21,-20,-15,-8,26,-15,10,11,39,-40])]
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
theorem conclusion : AffineWireTree.Solves t14438 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14438

namespace W113Vega13.C00.N14439
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14439
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14439.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1fad8b7281eca8e952a9ec,0x1001210110100,[.raw 2 0x1f775df 34 0x3f4373235323403f42c012a0c29022801962464221e1d141902fc1807cf19013902]⟩,⟨2,0x1dcd640379ab9b99cecfdc,0x2000100111100,[.raw 2 0x3fdf55f 22 0x132023c3923351933232b012a0128180e140d019111]⟩,⟨2,0x545ea6cc96b54b0a27124a,0x1001010100120,[.raw 2 0x1f777df 8 0x138020139020404]⟩,⟨2,0x20b993023500f4b8f3dc78,0x210011000111,[.raw 2 0x3df5fd5 10 0x12d0201360130012f06]⟩,⟨2,0xa13215e72cb028b76ae4a,0x110011000121,[.raw 2 0x35f5fdd 25 0x12d020a39053505340a330f320a22061d021902180a030f15]⟩,⟨2,0x77153fee7c3b98bb1d378,0x110012001111,[.raw 2 0x35f7f55 12 0x12d0203040134012f012c06]⟩,⟨2,0x568ed453ac15fea60b12a,0x2100100111100,[.raw 2 0x37df55f 8 0x132020b04012b02]⟩,⟨2,0x9b7aecea1d7e45bc9307c,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,0x84801b735f9ad247ba6a6,0x2110010000111,[.raw 2 0x35f7fd5 20 0x139013701350132012d0a0134012f012c020308]⟩,⟨2,0x1571c79031a85c48807570,0x110101001021,[.raw 2 0x35ddf7d 8 0x139020138020404]⟩,⟨2,0x1ed47662c08e63b6850a86,0x110101011021,[.raw 2 0x35ddd7d 8 0x139020404013802]⟩,⟨2,0x44735f5712c7474e1a7ba,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x8deb815573c2a2d578e0c,0x110211000110,[.raw 2 0x35f5fd7 23 0x3c363c3419321e2d3c2c01290a240a1f0c1b7813012f02]⟩,⟨2,0x17997480541b43c30ba812,0x1000100211100,[.raw 2 0x1fdfd5f 23 0x1320205390a38053505340a2d0a22021f061c02190f13]⟩,⟨2,0x81e6764a7dbd795d400ca,0x1001102111000,[.raw 2 0x1f5f57f 12 0x134012f012c020308012d02]⟩,⟨2,0x9c3c6b046d20eb25b0446,0x2011010000111,[.raw 2 0x3d77fd5 23 0x137020f390a3514320f30052e041f021e021902171913]⟩,⟨2,0x3c74c0b5fc856f6d36fd4,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012c020304]⟩,⟨2,0x776dc67f31d6bc5425af0,0x1011010001211,[.raw 2 0x1d77f75 8 0x137020304012c02]⟩,⟨2,0x271363d04871e29382f02,0x111011200011,[.raw 2 0x3575ff5 23 0x5390a38053505340a2d0a22021f061c02190f13013202]⟩,⟨2,0x7639579b597cf723cff1a,0x1011010200010,[.raw 2 0x1d77ff7 12 0x134022204012c0203020006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14439.length) := [(0x1633020159502ba8417b9c,13,13),(0xe4c0467b2dbe53da02658,13,26),(0x23f718d7a46def2c0ca0c4,14,53),(0x483f7fca5cc47f6f9880aa,14,57),(0x6971753b2bb8289fd1e692,15,45),(0x7938aca070495388abe44e,16,55),(0x3084b17ab6bdf856dd5ba4,17,34),(0xc29fe43b9c3ad457e3dcf0,17,50),(0x3ef5d3f7631168a4d21bb8,17,52),(0x7aef40152c83fdf313aee6,17,53),(0x78368f7d18f9c462695a24,17,57),(0x2d9845f6532ab3288870c4,21,45),(0x42e169a9f17439e8fdefc,22,22),(0x54d8c9bdd7a04a18d7c690,22,35),(0x26f4a10c90eccf8d535536,22,53),(0x293dd5e1fff43fc398626c,23,29),(0x94aa077316f388c571ce8,23,32),(0x15014b282231676be525e0,23,34),(0x1740f0ec5d7da74dfb474,23,40),(0x326141bd267ed84bb2a3e4,24,30),(0x662bf6d2f2b2c696f9e724,24,34),(0x3ba204c6671ebd6eae950c,24,36),(0x556b43a434b0b43579e02,24,40),(0x1e55743274d4ebc7fe9e4,24,41),(0xf8f283bb41777c1feb620,25,25),(0x9637d9062a83c0be78b74,25,29),(0x12c4b1915ac3af3b898f46,25,43),(0xb7be9c80645460e0d31c0,25,52),(0x63ca322cc6e95b7a7f2322,25,55),(0x30de5d36a4ae1fa8ff30a8,26,34),(0x426afc21a7cab228065870,26,35),(0x4485129178e91b13840e92,26,46),(0x3b46638f0c31b19ee2b86c,26,53),(0x4cfc2094690b2ece8c45a,26,57),(0x2bd1759a1fec026be0aa8e,27,52),(0x65fccaa2968e99d175bec,27,57),(0x12f53c268965663242192,28,40),(0x221b7738296a26dc3b6e64,28,52),(0x5efba5e822ddd9e1aa6a82,28,53),(0x53fd8ae0cd188f6f713814,28,57),(0x136f5d9d43afc8b79260f8,29,29),(0x6366dd5c40370047a31f2,29,52),(0x658221a77f0728db6e330,29,53),(0x5b03f97ba6151f2953773a,29,57),(0xf53b8c08aeab0475c43f8,31,32),(0x2109f80ee8502b708000ce,31,55),(0xba45818d4d572132324590,32,36),(0x295b725ac0f74f696c76,32,50),(0x558b3f6821646a4cde06e2,33,46),(0x12bc2fd5108eff35ff8514,33,50),(0x8ffd39e49b2173db34d1a6,33,53),(0x40dea4bac8d86949cf260a,33,54),(0xdb87fb9464f0320ac9b67c,33,57),(0x12f3b67ac10ac379b76e4e,34,38),(0x561edb0b25a8958d8ec6e,34,39),(0x548436bbe8f5a983660d6,35,39),(0x3d4c95276172929925382,35,40),(0x24577ad293846ce3ade798,35,42),(0x1befdbb4b27d10121b948,36,38),(0x35817e6265c3d3b1d374d,38,50),(0x925ad2c504d3f9a183f83,38,52),(0x13f2072b8e4d1bfc94cf1,38,53),(0xcf51a93c54cf54f60eb75,38,57),(0x3f6c0669fee4af4cef3fd,40,47),(0xa2565e27485d4e988605a,40,55),(0x14cd766bafb2baa083c8,41,47),(0x86cda0f982cf6b88298cb,42,44),(0x66a5bf879b1c955a1e131,42,45),(0xb5dc51165a0c97b35d83,42,50),(0x9d8a43df2ac6c3a3d8745,42,56),(0xcb5f8cfcc1fcb2b9ce042a,48,48),(0x1885097113b6d2cc2fe429,54,54)]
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
theorem conclusion : AffineWireTree.Solves t14439 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14439

namespace W113Vega13.C00.N14440
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14440
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14440.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x9ea668aebcacd60e378,0x1001010120110,[.raw 2 0x1f777d7 23 0x537053605350f3405320f2c0a22021d081a1413013802]⟩,⟨2,0x154aee24a8f91d6887d4,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013802]⟩,⟨2,0x159146c671bdfa715c04,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xd0f283ce969f13c908c,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0xb3e81106efe43216644,0x110101021001,[.raw 2 0x35ddf7d 23 0x138020537053605350f3405320f2c0a22021d081a1413]⟩,⟨2,0x775993e6a0d9343378c,0x1021010100110,[.raw 2 0x1f777d7 29 0x2d37053523340a33192c1e2332220620021d021a081402104619013802]⟩,⟨2,0xee5482d8da840fc6500,0x1001102111000,[.raw 2 0x1f5f57f 14 0x13801340133012f012c0a012d02]⟩,⟨2,0xa1fe65065827f39c73c,0x210101001110,[.raw 2 0x3dddf57 10 0x131020135012f012d06]⟩,⟨2,0x97f14a7a425062ec600,0x120101011001,[.raw 2 0x37ddd7d 29 0x138022d37053523340a33192c1e2332220620021d021a081402104619]⟩,⟨2,0xb9672792a12c20628b0,0x1001010101210,[.raw 2 0x1f77777 10 0x1330201380137012c06]⟩,⟨2,0x6ce13fddb6d35f0dcd0,0x2001010101110,[.raw 2 0x3f77757 12 0x13302013801370130022408]⟩,⟨2,0xcec8d204a58df255e50,0x110012000111,[.raw 2 0x35f7fd5 14 0x12d02013801340133012f012c0a]⟩,⟨2,0x82f474eea38223a9ae4,0x110012001111,[.raw 2 0x35f7f55 14 0x1380133012d060134012f012c06]⟩,⟨2,0x6a2b0b2d75c12b93e8,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x10a0d92c2d50be37ac6c,0x110210001110,[.raw 2 0x35f7f57 10 0x13602012f012c012b06]⟩,⟨2,0x9f5e3d6be4401d8da44,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x134012f012c0601380133012d06]⟩,⟨2,0x5164cda27f84f8e36c8,0x1201010110001,[.raw 2 0x1f775fd 10 0x135012f012d06013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14440.length) := [(0xdea53526c61e77ae484,13,52),(0x15da4ab47fc2fbaea344,13,55),(0x8c849bc8f8dcdaa1c040,14,35),(0x18c14c69c4fecfc0736c,14,55),(0x47157a25ee38d58ae1b8,16,55),(0x11b9c6d61678c41ea238,17,34),(0xa0b8a6ece05758486c0,17,50),(0x2d91a139dab73f439d04,17,52),(0x3a35dd0461a7a5e49788,17,53),(0x59f5427d8abc9e388520,18,35),(0x8683c75f1c02ab1947b8,18,50),(0xcd6de9b194e319d3028,18,53),(0x48697192b61845832204,18,55),(0x12fab41602c73a0c8590,19,29),(0x1655ceae5bf2ed0862c0,19,48),(0xc1f3d7b2b891355a0cc,19,52),(0x25cd6c12c0023861294,19,55),(0x1c5bd2403f9c9f336840,22,35),(0x23629d05d8fb156b16e4,22,50),(0xcceda26efd33258cdd0,22,55),(0xe85e4aa69f8576e7c00,23,24),(0x1c0c3b19603215cd8664,23,44),(0x43612991b48be36a4cc,23,53),(0x34245ba8538052d65d70,24,31),(0xc311ac0f9664efef6548,24,34),(0x688a28436bf890a13738,24,35),(0xa1c60764738263b22d98,24,36),(0x559616147a337cb818e4,24,52),(0x35292013b066631fc30,25,25),(0xd8a0b97b62502e97c38,25,29),(0x4185a69f847414651ac,25,53),(0x553761ece20903dd8398,25,55),(0x7a77689570ca18c4270,26,26),(0x435205fab2c7d0ea762c,26,50),(0x2b9008b57f122f6ed1f8,26,52),(0x5ef5c0cf311f5ea742d2,26,53),(0x36189ada14c9f07ad680,26,54),(0x53fabcffa29271858c00,27,34),(0x15d7756234a417a4ce8c,27,52),(0x2416601a2d7d3d77170c,28,47),(0x18f0fc4f535acde399e8,29,51),(0x7c3b6f35903d6faac0,29,52),(0xe2f6f4ce047a39969d8,29,53),(0xbb09931a2f46052febc,31,44),(0x5be6f953865294d4fc40,31,45),(0x20a1c97c90d3a0bffec,31,50),(0xf6ed64e275e1d519d58,31,55),(0x60c2f22d41d2876b0808,32,36),(0x11ca8598a848e597deb8,32,47),(0x292668ad5a334b8741d0,32,50),(0x727cdc6f5195e7fbd088,33,45),(0x7226569c606b9f5efadc,33,50),(0x5e689379d38fc0a55094,33,53),(0x27d8d8074ca1eeddbe74,33,54),(0x12a3d0f9971e4a6fd508,34,38),(0x16a8fd6d136b1b39aa5c,35,40),(0xbeadc2d744274317764,35,42),(0x6145e51c2f5d1ee0af8,36,44),(0x497125ec7cb74c2b6a8,38,52),(0x1b9894f79cf0acc8896,39,50),(0xd110b3c93377c6e086,39,52),(0x5e094e43bf100c4a97d,39,53),(0xee2fdf5f1a302916578,40,56),(0x1607d08750c0df401da,41,45),(0x35fab410d6396e6e65e,42,44),(0x1856f8a17c3ad2013c4e,44,44),(0x59e26d7985190d5f4b68,46,56),(0x632db96f1ca0ff5dc62e,47,48),(0x29576dd0d7cd19dd7516,48,48),(0x29997804dddb35878ef2,48,49),(0x7327de66495734451910,49,49),(0x2baaf90c0272314415a2,49,55),(0x7bf70cef85684080df89,51,53),(0x2b7b96799ca137660b62,51,55)]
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
theorem conclusion : AffineWireTree.Solves t14440 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14440

namespace W113Vega13.C00.N14442
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14442
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14442.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x18704,0x1000200111100,[.raw 2 0x1fff55f 23 0x132020a3705360535052f0f2b0a22021f021d061b1413]⟩,⟨2,0x3af4e,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x3a2c4,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,41928,0x1001102111000,[.raw 2 0x1f5f57f 17 0x13701340132012f02090206020d012d02]⟩,⟨2,20544,0x101101211001,[.raw 2 0x375dd7d 18 0x137012f012d02090801340132012d022208]⟩,⟨2,62700,0x100101211000,[.raw 2 0x37ddd7f 23 0x1370205350a32052d052b0a22021d021b041602150f13]⟩,⟨2,55104,0x1010010200110,[.raw 2 0x1df7fd7 18 0x1340132012d0222080137012f012d020908]⟩,⟨2,5130,0x1011010200111,[.raw 2 0x1d77fd5 23 0x5350a32052d052b0a22021d021b041602150f13013702]⟩,⟨2,0x1d550,0x1000010121100,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,17647,0x1201010110001,[.raw 2 0x1f775fd 10 0x135012f012d06013102]⟩,⟨2,96940,0x210101001110,[.raw 2 0x3dddf57 10 0x131020135012f012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14442.length) := [(14282,0,0),(28582,0,1),(28533,0,2),(0x1beaeb,0,3),(28515,0,4),(28546,0,5),(28528,0,6),(28548,0,7),(28542,0,8),(28514,0,9),(28597,0,10),(28520,0,11),(28542,0,12),(0x7277e,0,46),(14234,1,1),(28589,1,2),(28503,1,3),(28495,1,4),(28589,1,5),(28596,1,6),(28608,1,7),(28621,1,8),(28626,1,9),(28599,1,10),(28420,1,11),(28450,1,12),(0x363bd5,1,35),(14284,2,2),(28566,2,3),(28548,2,4),(28535,2,5),(28525,2,6),(28545,2,7),(28490,2,8),(28506,2,9),(28520,2,10),(28579,2,11),(28621,2,12),(0x7e5aa,2,34),(0x2af863,2,47),(0xbd8fc,2,52),(14282,3,3),(28534,3,4),(28571,3,5),(28588,3,6),(28599,3,7),(28547,3,8),(28552,3,9),(28584,3,10),(28479,3,11),(28521,3,12),(0x483f77,3,35),(0x2c2bdf,3,46),(0x9ecef,3,48),(0x1585be,3,53),(14283,4,4),(28558,4,5),(28536,4,6),(28551,4,7),(28564,4,8),(28556,4,9),(28536,4,10),(28507,4,11),(28507,4,12),(14254,5,5),(28544,5,6),(28508,5,7),(28510,5,8),(28505,5,9),(28521,5,10),(28629,5,11),(28585,5,12),(14255,6,6),(28526,6,7),(28524,6,8),(28529,6,9),(28537,6,10),(28591,6,11),(28605,6,12),(14248,7,7),(28524,7,8),(28478,7,9),(28521,7,10),(28612,7,11),(28592,7,12),(14251,8,8),(28535,8,9),(28524,8,10),(28622,8,11),(28593,8,12),(14262,9,9),(28512,9,10),(28612,9,11),(28573,9,12),(0xf32f0,9,34),(0x607d2,9,52),(14280,10,10),(28599,10,11),(28583,10,12),(14206,11,11),(28428,11,12),(0x3b1d12,11,35),(14212,12,12),(0x8b4cd,16,56),(42125,17,47),(0x26f05,19,56),(13272,20,56),(0x2355a,21,34),(0xe351d,22,34),(0x13606d,22,36),(0x7b771,22,47),(0xbf84e,22,52),(0x580b4,23,56),(0x13dcb9,24,34),(42504,24,47),(0x2cb85,24,52),(0x8c732,24,55),(39690,24,56),(0x21162,26,34),(0x42a8d,26,47),(0x669ed,27,34),(0x5c85e,27,55),(0x62460,28,36),(0x1df45,28,45),(0x70af0,28,47),(0x3dc50,28,51),(70289,29,29),(0x1974e7,29,34),(0x9667e,29,46),(0x1b6efe,29,47),(97591,29,50),(0x1a9fe1,29,52),(0x3fdc4,29,53),(0x4ae52,29,54),(0x11f963,29,55),(0x2486f,31,36),(0xb7e52,32,34),(0x289e5,32,36),(40701,32,47),(45248,32,51),(0x3312d,32,52),(0xb52e2,33,34),(0xe558d,35,43),(0x1776c1,35,45),(0xcb372,35,46),(0x14ee0a,35,48),(0x15f3b8,35,53),(0x300a9a,36,55),(28789,39,56),(49108,40,55),(0x8849b,45,46),(0x5f0a4,45,55),(0xd8ee3,46,56),(0xee9a0,47,48),(0x9f7be,47,53),(0x3d6024,47,56),(0x68242,48,48),(0xb8d01,48,52),(0x7bc9b,49,50),(0x42d36,50,50),(0x7f7b8,50,52),(0xfb1f1,50,55),(47723,51,52),(0x69ff0,52,53),(0x223020,52,56),(0xd3d1d,53,56),(0xcb441,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(505,![0,37,-15,14,9,-18,-18,-20,-21,-16,-15,40,39]),(47533,![1,4,-4,-1,2,1,1,2,1,-4,-1,-3,-1]),(268,![38,0,1,38,-12,-8,-8,12,-11,-14,40,-10,4])]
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
theorem conclusion : AffineWireTree.Solves t14442 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14442

namespace W113Vega13.C00.N14444
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14444
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14444.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xcc775eb1cc4368e5feb4,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x200cf3e369b16feb6d10,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0xcff18e51319207a00968,0x1001010111200,[.raw 2 0x1f7757f 12 0x13902030401380132012d06]⟩,⟨2,0x1670c5a5e5d882972c66,0x1000200111100,[.raw 2 0x1fff55f 21 0x132020538053505340a22041f021d021b02170f11]⟩,⟨2,0x3d1270af8ca12feac1fe,0x1001010110201,[.raw 2 0x1f775fd 8 0x139020004013102]⟩,⟨2,0x7940934cbc3b1c152f0e,0x110201000111,[.raw 2 0x35fdfd5 21 0x1380132012d060139013701360134022f0207020d]⟩,⟨2,0x2f1eba4a33acd64e0e4,0x1001020110100,[.raw 2 0x1f7f5df 12 0x1390201370136012b020008]⟩,⟨2,0x65f4bad00cb00d84f392,0x1001102111000,[.raw 2 0x1f5f57f 17 0x13701340132012f02090206020d012d02]⟩,⟨2,0xdbcda8652807294962e,0x1001012110001,[.raw 2 0x1f775fd 12 0x1390137012b020008013102]⟩,⟨2,0x5b8674e8cffc1b0774c2,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013702]⟩,⟨2,0x1c3b3b056b0771bb890c,0x110101001210,[.raw 2 0x35ddf77 8 0x131020139020004]⟩,⟨2,0x603a6178bde84edf84f4,0x110102001110,[.raw 2 0x35dff57 12 0x1310201390137012b020008]⟩,⟨2,0xe6173627c5177214ab2,0x110012001111,[.raw 2 0x35f7f55 12 0x12d0203040134012f012c06]⟩,⟨2,0x47b3f2cbb55bec7e5042,0x101101210000,[.raw 2 0x375ddff 18 0x13901380137060132012d012b022202030a]⟩,⟨2,0x54194ef7dd9b6e8ef5c2,0x101101210001,[.raw 2 0x375ddfd 18 0x1390138013702000801360132012b022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14444.length) := [(0x1ab6bcc59b46b6c391578,3,13),(0x394f78a3d8003a9e904c,13,29),(0x3c4f1c025c1bb2e5cb818,13,35),(0x15cf8c77f80ade2a8b1b0,13,47),(0xcf92530b0802a7c63046,13,53),(0x776309086824f879c806,14,45),(0x1380306c603505c11e6e0,14,53),(0x4a35775e5be11e83f5da,16,45),(0x7033dc3d7d3a8cf3ddfe,16,50),(0x3677fb6bfaa61237f406,17,53),(0x437be4ddfeae9d5f7734,18,45),(0x4964064e5a1eee8c7ab2,18,53),(0x48a84c53961284574910,19,35),(0x90ead36146b5cd56ff8e,19,50),(0x1a6290895351ad452d75c,20,34),(0xc112d79fd0f9289ee4d4,20,35),(0x1262e5bc9daaef0bf97e,20,52),(0x12f39b6c09947e6907b78,21,34),(0x18276ed7cbba2a1855f2,21,54),(0x1868bfbc7d8d20f9d8dc,22,22),(0xe3b6bfcdbcaa42188370,22,26),(0xdbd4cdcf02d7f56f0464,22,45),(0x1394b0a638e7ab0a22c16,22,50),(0xe720612b647ada7f564a,22,52),(0x28e82d01ec708a248ffc,22,54),(0x21aff2d0b2cf71f80330,23,34),(0x8e3a90be29548efdc46e,23,55),(0x4226cc7bc2b2ca6c2a3c,23,56),(0x4ea433f8a669247bfd6c,24,24),(0x40637b90b4af304433c9c,24,34),(0xb49bd5720e8f87aa92fa,24,57),(0xc1b502df1345f136095c,25,29),(0xf30e7f8a11ca20d2e314,25,47),(0xc09c43a071c5d65c9546,25,52),(0x2a2a49403a9d4f484cd8,26,29),(0x172e0e56f94039225a2c8,26,35),(0x111467b021793e2e65c7c,26,46),(0x75810f02138edd98cdb2,26,48),(0x6dfcc20a72a5fbc874b8,26,50),(0xb5f338f5984f9befbb94,26,52),(0x17c6b50c5f8dd889355fe,26,53),(0x275c4652345755414c0,28,40),(0x1e20c7ac9c2d2883e678,28,53),(0x195a32a74b6e038b559b6,28,55),(0x4ef24a34427d151adfb2,28,57),(0x375ff8002a25085c3b518,29,35),(0x87881812dee0d4f1a5bc,29,52),(0x2a10e19423ec9f18b716,30,52),(0x1d2a88cc8701bdf7ba420,31,45),(0x3922e90ed5e151493ca14,32,34),(0x1ca1935be3d01cc94cd8c,32,47),(0xd79f4595a30213282d18,32,52),(0x1a31c5b4290a9509e1d7e,32,54),(0x903d03f375e3f7d330ae,32,55),(0x2161a83752056b53c8d48,33,34),(0x210fe89631ca1ddf05a84,33,46),(0xaa5c873e28a897e18b76,33,47),(0x135dfc965ee3ac2be9dae,33,50),(0x65e940361e1ac1ed102e,33,53),(0x1fd210ab730ba05e6718,35,41),(0x595acd30d77aea576b8a,38,52),(0x739db0ed38d6d92b2ab,38,55),(0x1669aa5556fe5db8a2eb,39,45),(0x3748c5e976c8c9fbb976,39,50),(0x128acfc1c43bdc1c479a,39,55),(0xd8db71cc706e01bab6,40,40),(0x3afbf0922b121ad55a50,40,47),(0x13c57dc6bede8a199958,40,54),(0x2016af61b8c9a2b4ae12,40,57),(0xf385bb9c3064f4150a2,42,45),(0x5b3f0fab40e48fe1107,42,55),(0x1dd0c9e48a5c936653d77,44,55),(0x5622f5fbb0c97544ff75a,45,56),(0x1b75754bae0c4511bdf8,46,53),(0x1767c33d41d4db3dfc61c,48,48),(0x1de0bc2ff4c78ab84125,52,57),(0xa726bf43747b16e601f5,56,57)]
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
theorem conclusion : AffineWireTree.Solves t14444 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14444

namespace W113Vega13.C00.N14445
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14445
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14445.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2e3e9854784,0x1000210111100,[.raw 2 0x1ff755f 8 0x132020704013802]⟩,⟨2,0x4de64912a7e,0x2000100111100,[.raw 2 0x3fdf55f 22 0x132023c3923351933232b012a0128180e140d019111]⟩,⟨2,0x645f054426,0x210011000111,[.raw 2 0x3df5fd5 10 0x12d0201360130012f06]⟩,⟨2,0x291c10dae22,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x749115e03b8,0x1001010110120,[.raw 2 0x1f775df 25 0x5350a3405330a320a2d052c0a22041d041a02180f15013902]⟩,⟨2,0x734ffe880a,0x1001210110100,[.raw 2 0x1f775df 23 0x5350a32052d052c0a2b0a22021d021b06180f13013902]⟩,⟨2,0x6929a18906,0x110201001011,[.raw 2 0x35fdf75 23 0x1390205350a32052d052c0a2b0a22021d021b06180f13]⟩,⟨2,0x243183f4f3e,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x3e5543028a,0x1001102111000,[.raw 2 0x1f5f57f 17 0x13701340132012f02090206020d012d02]⟩,⟨2,0x2679608fca,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013702]⟩,⟨2,0x31a266099f2,0x100101211000,[.raw 2 0x37ddd7f 23 0x137020532052d052b1422021d021802160215020e0f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14445.length) := [(0x248032c20a2,2,55),(0x1b96f12efaba,2,57),(0x94876abaa3c,3,14),(0x16fa4455dfc,3,22),(0x6adf618f6a,3,46),(0x1636064785c2,3,53),(0x38710022edfa,3,57),(0x34eedac1eaa,4,43),(0x820f050bbd46,4,47),(0x5039c6ec4a5a,9,55),(0x3a4ff16e0a84,9,57),(0x11c3c8dc2e84,13,35),(0x61023a849e8,13,50),(0xd3a138aceba,13,52),(0x7c56c6534,14,52),(0x19c0c9c5258,14,54),(0x608f7b607f0,15,35),(0x5603e4f16d8,16,35),(0x1aed0a7b50e,16,50),(0x3aaa8a22f5a,19,50),(0x1025367c5220,21,35),(0x402526da936,21,45),(0x5e6c9faf3ac,22,22),(0x557f813f88,22,26),(0x38fccb0cf2,22,45),(0xc02c949395a,22,50),(0x3986e53b6,22,52),(0x809b135ae2c,22,53),(0xc3f5e88a0,22,54),(0x172965d116c,24,24),(0x58288da77778,24,34),(0xea07345bf9c,24,36),(0x210093ae8a,24,40),(0x4403c32f92,24,42),(0x93593f618c4,24,44),(0x82b347a9c90,24,47),(0x1bff8f470644,24,52),(0x4f1f443f284,24,55),(0x19a6405fdc,25,32),(0x9a62b34c45e,25,50),(0x1007e83be98,26,34),(0x4ddb971a994,26,35),(0x1b5c00664,26,40),(0xd7c9bc3ea4,26,50),(0xb461e382e7a,26,52),(0xdbc9eb959c0,26,53),(0x11267f46c24,28,52),(0x11267f46c24,28,53),(0x52965adccb8,29,29),(0x1d3ee039a1ac,29,34),(0x1ea978c47990,29,35),(0x5a2f81bbfc,29,44),(0x2479b9e1526,29,50),(0xddb556bf678,29,52),(0x1b9fcfcb676,29,56),(0x416a6eb3a5a,30,50),(0x32c3b4bdb8c,32,34),(0xc05ee2cef2,32,45),(0xd52ded01388,32,50),(0xa08f6832292,32,52),(0x2ee43034556,32,53),(0x150c708555e8,33,50),(0x1ad8efffb9e,33,52),(0x10fe2bdbd6b8,33,53),(0xe471a12a452,33,57),(0x2951b6afde4,35,41),(0x1b65faf0d2fc,35,44),(0x1a19d8ff8460,35,53),(0xea6d615852,39,50),(0xb3d5efdf2e,42,45),(0x10b2e73e689,46,46),(0x15d4a51ac833,46,53),(0x2ae03e30e5a,47,47),(0x1c5d2eabbce,48,48),(0x380c3fc5e67,48,50),(0x279b8026d7,48,52),(0x145577dede8e,48,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t14445 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14445

namespace W113Vega13.C00.N14447
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14447
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14447.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,68679,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x2a275,0x1001010110201,[.raw 2 0x1f775fd 10 0x137012f012d06013102]⟩,⟨2,0x2456f,0x1001010110200,[.raw 2 0x1f775ff 10 0x137020131012f012d06]⟩,⟨2,0x2f136,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,62871,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,88009,0x1001012110001,[.raw 2 0x1f775fd 8 0x136020704013102]⟩,⟨2,21341,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,1719,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,65922,0x110102001110,[.raw 2 0x35dff57 8 0x131020136020704]⟩,⟨2,45705,0x1001102111000,[.raw 2 0x1f5f57f 12 0x134012f012c020308012d02]⟩,⟨2,89520,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d020134012f012c020308]⟩,⟨2,41902,0x110012001111,[.raw 2 0x35f7f55 12 0x12d0203040134012f012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14447.length) := [(28989,0,0),(57356,0,1),(56951,0,2),(58270,0,3),(57444,0,4),(57062,0,5),(56963,0,6),(57466,0,7),(57410,0,8),(57355,0,9),(57539,0,10),(57575,0,11),(58237,0,12),(0x905fb,0,47),(29124,1,1),(57911,1,2),(56930,1,3),(58080,1,4),(57013,1,5),(56992,1,6),(56574,1,7),(56650,1,8),(56911,1,9),(57527,1,10),(57743,1,11),(57869,1,12),(29016,2,2),(56357,2,3),(57773,2,4),(57486,2,5),(57545,2,6),(56857,2,7),(56934,2,8),(57215,2,9),(57286,2,10),(57372,2,11),(56970,2,12),(29438,3,3),(57010,3,4),(57042,3,5),(57118,3,6),(58018,3,7),(57802,3,8),(57628,3,9),(57611,3,10),(57501,3,11),(58381,3,12),(0xb97e5,3,43),(0x21937e,3,46),(0x677161,3,47),(0x15b010,3,54),(28969,4,4),(57082,4,5),(57065,4,6),(56756,4,7),(56780,4,8),(57009,4,9),(57531,4,10),(57643,4,11),(57783,4,12),(0x2dbae3,4,34),(0x1dc7dd,4,47),(0x12156e,4,52),(0x111196,4,53),(28902,5,5),(57831,5,6),(57729,5,7),(57729,5,8),(57637,5,9),(57197,5,10),(57106,5,11),(56593,5,12),(28909,6,6),(57710,6,7),(57775,6,8),(57629,6,9),(57182,6,10),(57092,6,11),(56628,6,12),(29081,7,7),(58128,7,8),(57851,7,9),(57259,7,10),(57143,7,11),(57109,7,12),(29038,8,8),(57851,8,9),(57266,8,10),(57102,8,11),(56961,8,12),(28811,9,9),(57315,9,10),(57222,9,11),(57052,9,12),(0xf8d1f,9,52),(28746,10,10),(57516,10,11),(57824,10,12),(0x2110b1,10,47),(28779,11,11),(57910,11,12),(0x903e3,11,50),(29471,12,12),(0x2976a,12,53),(0x341e3,13,34),(0x893cf,14,35),(49067,14,52),(45387,15,34),(0x310df,20,53),(0x2f4b9,22,35),(39591,22,36),(0xd912e,22,45),(94273,22,52),(0x58f42,22,53),(0x4aa2c,22,54),(0x19afa2,24,34),(5879,25,46),(43722,25,53),(0x1836c0,26,34),(0x72d6f,26,52),(0x6c9ed,26,54),(0xb33aa,28,34),(42495,28,50),(38176,29,29),(0x863c8,29,35),(73996,29,46),(0x1f3b3,29,50),(0x8c2e6,29,53),(0x2a266,29,54),(0x9d289,30,34),(68209,30,50),(0x10e452,31,35),(60100,31,50),(0x5d37b,31,54),(47549,32,36),(0x32950,32,49),(0x3b48d,32,50),(0x3eccc,32,52),(0x3bb6a,32,53),(22505,33,34),(0x5b54e,33,54),(25509,34,38),(7557,34,39),(10219,34,41),(0x7ce3f,34,46),(0x4e47b,34,53),(0x4d9430,35,49),(0x1f89d9,35,50),(0x1a9822,35,52),(0x3f4ea1,35,53),(37137,38,52),(61721,40,45),(9569,40,51),(0x6311c,45,47),(0x31138,45,52),(0x23fe5,45,54),(0x69c05,46,53),(0x2ebf7,46,55),(0x9055d,47,53),(0x253f8c,47,55),(0x5d197,49,49),(0x1137f1,49,50),(0x4c175,51,52),(0x431d1,52,55),(0x375006,53,54),(0xb80ac,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(46244,![1,3,0,0,3,-2,-2,-3,-3,-2,1,2,4]),(216,![14,31,5,4,25,-24,-24,-27,-28,-18,11,17,40]),(568,![21,-15,-26,40,-12,-7,-7,18,13,6,5,2,23]),(0x7e2a3,![2,-1,-4,-1,2,2,2,-4,1,1,0,-3,1])]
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
theorem conclusion : AffineWireTree.Solves t14447 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14447

namespace W113Vega13.C00.N14448
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14448.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1d193cf8229cac0,0x1001210110100,[.raw 2 0x1f775df 37 0x1c83601c83501c83403c232058a2d0d2a022901962403902201d21d04881807cf17013702]⟩,⟨2,0xdce1fd7d78b5d86,0x2000100111100,[.raw 2 0x3fdf55f 22 0x132023c3723351933232b012a0128180e140d019111]⟩,⟨2,0x1090fb2e1c4da83e,0x1001010110120,[.raw 2 0x1f775df 25 0x5350a3405330a320a2d052c0a22041d041a02180f15013702]⟩,⟨2,0x3701eda862ce9ec,0x110201001011,[.raw 2 0x35fdf75 37 0x1370201c83601c83501c83403c232058a2d0d2a022901962403902201d21d04881807cf17]⟩,⟨2,0x24546987bec5462,0x110012000111,[.raw 2 0x35f7fd5 25 0x12d020a37053605340533053205300220021d041802170f15]⟩,⟨2,0x6d1e91b7b26b2d0,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x53d9da4c70b688,0x111011200011,[.raw 2 0x3575ff5 23 0x5370535053414230a22021f021c041b02190f13013202]⟩,⟨2,0x4ecb05bfb6aca7c,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x3612e32635e5c72,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x20987122b36ca68,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1350131012f06012d02]⟩,⟨2,0x34a47c849850b8,0x1011010201011,[.raw 2 0x1d77f75 10 0x12b0222020306012c02]⟩,⟨2,0xa977d7e3d666fe,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14448.length) := [(0x4e80bb5af064c532,2,55),(0x97d41b0662f29dc,3,29),(0x1b6b0915230592f0,3,33),(0x60fc64eccfd4a048,3,46),(0x1d01a978ebed6d0,4,29),(0x13af650270124298,13,35),(0x131afbe780513c36,13,50),(0xbd9a2304560ed96,13,52),(0x1eb177def6d3424,14,34),(0x27a0dc3a9ad4a7c8,14,35),(0x3847528229de68e,14,49),(0x1ff4028cefde674,14,52),(0x33420abc127f726,15,52),(0x800d88bef5417d8,15,54),(0xd410661528ab9e0,16,50),(0x1b5254befa79a3d0,17,35),(0x9a9cdab31d50400,17,50),(0x101c359599bad098,19,35),(0x8f8d4fdc3a909ec,19,50),(0x2cea1a4ce486c56,20,54),(0x7a7361914e8c51c,21,34),(0x76878126189560c,22,22),(0x299cd809e505ca84,22,35),(0x20cadb0ac771da,22,40),(0x2e62989f8ad7cbd6,22,45),(0x2c5ff857ae308ec,22,46),(0x2769bc418908e95a,22,50),(0x1e7974bb5f207944,22,52),(0x48a903748c37f0e6,22,53),(0x7367368ddef50dc,22,54),(0x4cecff832e7bcd80,22,55),(0x419313f652b9a74,23,24),(0xf2bfc63e69ba1dc,24,24),(0x254d432a266611c,24,28),(0x647a22b3ad0e228,24,32),(0x122fd68ed5fba41b4,24,34),(0xbcac26d3f34a324,24,44),(0x4228ad43d9e769ba,24,52),(0xe32b7bd3761bf56,24,54),(0x1dfd4201c26ed004,24,55),(0x390bcefd9b03fb4,25,29),(0xefed6563ac8874,25,54),(0x49dd9ac024a9cb5c,26,34),(0x168e4fa5aa15989a,26,47),(0xd7cf5b589934234,26,50),(0x26e0305c3036b97e,26,52),(0x1ad7589bfdd9f2f4,26,53),(0x147802ca9b31d32e,26,54),(0xc0956b262098074,29,29),(0x4827bc0f275329f8,29,34),(0x32ea1275cd601888,29,35),(0xa1aef64457c72a,29,40),(0x152b9442d8d0590e,29,47),(0x2b585f1f47a27b02,29,50),(0x34deba29e40923fc,29,52),(0x2feb285ae5a60f62,29,53),(0x29816ccff65541ae,29,55),(0x5bc6adecc65df538,32,34),(0x12d3db881d142244,32,36),(0x42fd84b4ab1728a,32,47),(0x158f5be7c93f9f7e,32,50),(0x1d1e8cf1fa63bf64,32,52),(0x79360b02ed76958,32,53),(0x167ec47a6ebfa706,32,54),(0xa8221c0fe98a7a2,33,47),(0x5f22c21cfbf72446,34,45),(0x63b6f36fdc29734,35,41),(0x4fbd3064a635b4,38,52),(0xbee02285d3f977,39,50),(0x957790f299c8e4,40,54),(0x2749848eb2d5927,42,45),(0x368223f30afef13f,46,53),(0x742742ec37bde0f,48,48),(0x3bc053c698be95c,48,49),(0x40d3c573b1fbd8cc,48,53),(0x1dbd6948b9c9a47d,49,49),(0x213e1274cef6d2e,52,53),(0x25518254671933ea,52,54),(0x1d383a13641943d3,53,55)]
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
theorem conclusion : AffineWireTree.Solves t14448 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14448

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve14448 : AffineWireTree.Solves t14448 goal := N14448.conclusion
theorem solve14447 : AffineWireTree.Solves t14447 goal := N14447.conclusion
theorem solve14446 : AffineWireTree.Solves t14446 goal := AffineWireTree.combine t14446 l14446 goal solve14447 solve14448
theorem solve14445 : AffineWireTree.Solves t14445 goal := N14445.conclusion
theorem solve14444 : AffineWireTree.Solves t14444 goal := N14444.conclusion
theorem solve14443 : AffineWireTree.Solves t14443 goal := AffineWireTree.combine t14443 l14443 goal solve14444 solve14445
theorem solve14442 : AffineWireTree.Solves t14442 goal := N14442.conclusion
theorem solve14441 : AffineWireTree.Solves t14441 goal := AffineWireTree.combine t14441 l14441 goal solve14442 solve14443
theorem solve14440 : AffineWireTree.Solves t14440 goal := N14440.conclusion
theorem solve14439 : AffineWireTree.Solves t14439 goal := N14439.conclusion
theorem solve14438 : AffineWireTree.Solves t14438 goal := N14438.conclusion
theorem solve14437 : AffineWireTree.Solves t14437 goal := AffineWireTree.combine t14437 l14437 goal solve14438 solve14439
theorem solve14436 : AffineWireTree.Solves t14436 goal := AffineWireTree.combine t14436 l14436 goal solve14437 solve14440
theorem solve14435 : AffineWireTree.Solves t14435 goal := AffineWireTree.combine t14435 l14435 goal solve14436 solve14441
theorem solve14434 : AffineWireTree.Solves t14434 goal := AffineWireTree.combine t14434 l14434 goal solve14435 solve14446
theorem solve14433 : AffineWireTree.Solves t14433 goal := N14433.conclusion
theorem solve14432 : AffineWireTree.Solves t14432 goal := N14432.conclusion
theorem solve14431 : AffineWireTree.Solves t14431 goal := N14431.conclusion
theorem solve14430 : AffineWireTree.Solves t14430 goal := N14430.conclusion
theorem solve14429 : AffineWireTree.Solves t14429 goal := N14429.conclusion
theorem solve14428 : AffineWireTree.Solves t14428 goal := AffineWireTree.combine t14428 l14428 goal solve14429 solve14430
theorem solve14427 : AffineWireTree.Solves t14427 goal := AffineWireTree.combine t14427 l14427 goal solve14428 solve14431
theorem solve14426 : AffineWireTree.Solves t14426 goal := AffineWireTree.combine t14426 l14426 goal solve14427 solve14432
theorem solve14425 : AffineWireTree.Solves t14425 goal := AffineWireTree.combine t14425 l14425 goal solve14426 solve14433
theorem solve14424 : AffineWireTree.Solves t14424 goal := N14424.conclusion
theorem solve14423 : AffineWireTree.Solves t14423 goal := N14423.conclusion
theorem solve14422 : AffineWireTree.Solves t14422 goal := AffineWireTree.combine t14422 l14422 goal solve14423 solve14424
theorem solve14421 : AffineWireTree.Solves t14421 goal := AffineWireTree.combine t14421 l14421 goal solve14422 solve14425
theorem solve14420 : AffineWireTree.Solves t14420 goal := AffineWireTree.combine t14420 l14420 goal solve14421 solve14434
theorem solve14419 : AffineWireTree.Solves t14419 goal := N14419.conclusion
theorem solve14418 : AffineWireTree.Solves t14418 goal := N14418.conclusion
theorem solve14417 : AffineWireTree.Solves t14417 goal := N14417.conclusion
theorem solve14416 : AffineWireTree.Solves t14416 goal := N14416.conclusion
theorem solve14415 : AffineWireTree.Solves t14415 goal := AffineWireTree.combine t14415 l14415 goal solve14416 solve14417
theorem solve14414 : AffineWireTree.Solves t14414 goal := AffineWireTree.combine t14414 l14414 goal solve14415 solve14418
theorem solve14413 : AffineWireTree.Solves t14413 goal := AffineWireTree.combine t14413 l14413 goal solve14414 solve14419
theorem solve14412 : AffineWireTree.Solves t14412 goal := N14412.conclusion
theorem solve14411 : AffineWireTree.Solves t14411 goal := AffineWireTree.combine t14411 l14411 goal solve14412 solve14413
theorem solve14410 : AffineWireTree.Solves t14410 goal := N14410.conclusion
theorem solve14409 : AffineWireTree.Solves t14409 goal := N14409.conclusion
theorem solve14408 : AffineWireTree.Solves t14408 goal := AffineWireTree.combine t14408 l14408 goal solve14409 solve14410
theorem solve14407 : AffineWireTree.Solves t14407 goal := AffineWireTree.combine t14407 l14407 goal solve14408 solve14411
theorem solve14406 : AffineWireTree.Solves t14406 goal := N14406.conclusion
theorem solve14405 : AffineWireTree.Solves t14405 goal := N14405.conclusion
theorem solve14404 : AffineWireTree.Solves t14404 goal := AffineWireTree.combine t14404 l14404 goal solve14405 solve14406
theorem solve14403 : AffineWireTree.Solves t14403 goal := N14403.conclusion
theorem solve14402 : AffineWireTree.Solves t14402 goal := N14402.conclusion
theorem solve14401 : AffineWireTree.Solves t14401 goal := AffineWireTree.combine t14401 l14401 goal solve14402 solve14403
theorem solve14400 : AffineWireTree.Solves t14400 goal := AffineWireTree.combine t14400 l14400 goal solve14401 solve14404
theorem solve14399 : AffineWireTree.Solves t14399 goal := N14399.conclusion
theorem solve14398 : AffineWireTree.Solves t14398 goal := N14398.conclusion
theorem solve14397 : AffineWireTree.Solves t14397 goal := AffineWireTree.combine t14397 l14397 goal solve14398 solve14399
theorem solve14396 : AffineWireTree.Solves t14396 goal := N14396.conclusion
theorem solve14395 : AffineWireTree.Solves t14395 goal := N14395.conclusion
theorem solve14394 : AffineWireTree.Solves t14394 goal := AffineWireTree.combine t14394 l14394 goal solve14395 solve14396
theorem solve14393 : AffineWireTree.Solves t14393 goal := N14393.conclusion
theorem solve14392 : AffineWireTree.Solves t14392 goal := AffineWireTree.combine t14392 l14392 goal solve14393 solve14394
theorem solve14391 : AffineWireTree.Solves t14391 goal := AffineWireTree.combine t14391 l14391 goal solve14392 solve14397
theorem solve14390 : AffineWireTree.Solves t14390 goal := N14390.conclusion
theorem solve14389 : AffineWireTree.Solves t14389 goal := N14389.conclusion
theorem solve14388 : AffineWireTree.Solves t14388 goal := N14388.conclusion
theorem solve14387 : AffineWireTree.Solves t14387 goal := N14387.conclusion
theorem solve14386 : AffineWireTree.Solves t14386 goal := N14386.conclusion
theorem solve14385 : AffineWireTree.Solves t14385 goal := N14385.conclusion
theorem solve14384 : AffineWireTree.Solves t14384 goal := AffineWireTree.combine t14384 l14384 goal solve14385 solve14386
theorem solve14383 : AffineWireTree.Solves t14383 goal := AffineWireTree.combine t14383 l14383 goal solve14384 solve14387
theorem solve14382 : AffineWireTree.Solves t14382 goal := AffineWireTree.combine t14382 l14382 goal solve14383 solve14388
theorem solve14381 : AffineWireTree.Solves t14381 goal := AffineWireTree.combine t14381 l14381 goal solve14382 solve14389
theorem solve14380 : AffineWireTree.Solves t14380 goal := AffineWireTree.combine t14380 l14380 goal solve14381 solve14390
theorem solve14379 : AffineWireTree.Solves t14379 goal := AffineWireTree.combine t14379 l14379 goal solve14380 solve14391
theorem solve14378 : AffineWireTree.Solves t14378 goal := N14378.conclusion
theorem solve14377 : AffineWireTree.Solves t14377 goal := N14377.conclusion
theorem solve14376 : AffineWireTree.Solves t14376 goal := AffineWireTree.combine t14376 l14376 goal solve14377 solve14378
theorem solve14375 : AffineWireTree.Solves t14375 goal := AffineWireTree.combine t14375 l14375 goal solve14376 solve14379
theorem solve14374 : AffineWireTree.Solves t14374 goal := AffineWireTree.combine t14374 l14374 goal solve14375 solve14400
theorem solve14373 : AffineWireTree.Solves t14373 goal := N14373.conclusion
theorem solve14372 : AffineWireTree.Solves t14372 goal := AffineWireTree.combine t14372 l14372 goal solve14373 solve14374
theorem solve14371 : AffineWireTree.Solves t14371 goal := N14371.conclusion
theorem solve14370 : AffineWireTree.Solves t14370 goal := N14370.conclusion
theorem solve14369 : AffineWireTree.Solves t14369 goal := AffineWireTree.combine t14369 l14369 goal solve14370 solve14371
theorem solve14368 : AffineWireTree.Solves t14368 goal := N14368.conclusion
theorem solve14367 : AffineWireTree.Solves t14367 goal := AffineWireTree.combine t14367 l14367 goal solve14368 solve14369
theorem solve14366 : AffineWireTree.Solves t14366 goal := N14366.conclusion
theorem solve14365 : AffineWireTree.Solves t14365 goal := N14365.conclusion
theorem solve14364 : AffineWireTree.Solves t14364 goal := AffineWireTree.combine t14364 l14364 goal solve14365 solve14366
theorem solve14363 : AffineWireTree.Solves t14363 goal := N14363.conclusion
theorem solve14362 : AffineWireTree.Solves t14362 goal := N14362.conclusion
theorem solve14361 : AffineWireTree.Solves t14361 goal := AffineWireTree.combine t14361 l14361 goal solve14362 solve14363
theorem solve14360 : AffineWireTree.Solves t14360 goal := AffineWireTree.combine t14360 l14360 goal solve14361 solve14364
theorem solve14359 : AffineWireTree.Solves t14359 goal := AffineWireTree.combine t14359 l14359 goal solve14360 solve14367
theorem solve14358 : AffineWireTree.Solves t14358 goal := AffineWireTree.combine t14358 l14358 goal solve14359 solve14372
theorem solve14357 : AffineWireTree.Solves t14357 goal := AffineWireTree.combine t14357 l14357 goal solve14358 solve14407
theorem solve14356 : AffineWireTree.Solves t14356 goal := AffineWireTree.combine t14356 l14356 goal solve14357 solve14420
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
    have v12106 : Valid t12106 x := by
      refine push_valid 38 t12105 ⟨l12105, false⟩ x v12105 ?_
      change 0 ≤ evalLinear l12105 x
      rw [e12105]
      exact hpos 4921 (by decide)
    have e12106 : evalLinear l12106 x = signedMass w 1423 := eval_mask w 1423 l12106 (by decide +kernel)
    have v14064 : Valid t14064 x := by
      refine push_valid 38 t12106 ⟨negLinear l12106, true⟩ x v12106 ?_
      change 0 < evalLinear (negLinear l12106) x
      rw [evalLinear_neg, e12106]
      exact neg_pos.mpr (hneg 1423 (by decide))
    have e14064 : evalLinear l14064 x = signedMass w 4785 := eval_mask w 4785 l14064 (by decide +kernel)
    have v14354 : Valid t14354 x := by
      refine push_valid 38 t14064 ⟨negLinear l14064, true⟩ x v14064 ?_
      change 0 < evalLinear (negLinear l14064) x
      rw [evalLinear_neg, e14064]
      exact neg_pos.mpr (hneg 4785 (by decide))
    have e14354 : evalLinear l14354 x = signedMass w 4412 := eval_mask w 4412 l14354 (by decide +kernel)
    have v14355 : Valid t14355 x := by
      refine push_valid 38 t14354 ⟨l14354, false⟩ x v14354 ?_
      change 0 ≤ evalLinear l14354 x
      rw [e14354]
      exact hpos 4412 (by decide)
    have e14355 : evalLinear l14355 x = signedMass w 4782 := eval_mask w 4782 l14355 (by decide +kernel)
    have v14356 : Valid t14356 x := by
      refine push_valid 38 t14355 ⟨l14355, false⟩ x v14355 ?_
      change 0 ≤ evalLinear l14355 x
      rw [e14355]
      exact hpos 4782 (by decide)
    exact solve14356 x (fun j => hw.nonneg _) (weights_mass w hw) v14356
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 := W113Vega13.PhysicalCase.solution
