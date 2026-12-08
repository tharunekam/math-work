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
def t14449 := AffineClosure.negative t14355 l14355
def l14449 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t14450 := AffineClosure.positive t14449 l14449
def l14450 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,-1,1,1]
def t14451 := AffineClosure.positive t14450 l14450
def l14451 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t14452 := AffineClosure.positive t14451 l14451
def l14452 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,1,-1]
def t14453 := AffineClosure.positive t14452 l14452
def l14453 : Linear 13 := ![-1,-1,-1,-1,1,-1,1,1,1,-1,1,1,-1]
def t14454 := AffineClosure.positive t14453 l14453
def l14454 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t14455 := AffineClosure.positive t14454 l14454
def t14456 := AffineClosure.negative t14454 l14454
def t14457 := AffineClosure.negative t14453 l14453
def t14458 := AffineClosure.negative t14452 l14452
def l14458 : Linear 13 := ![-1,1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t14459 := AffineClosure.positive t14458 l14458
def l14459 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,-1,-1,-1,1]
def t14460 := AffineClosure.positive t14459 l14459
def t14461 := AffineClosure.negative t14459 l14459
def l14461 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t14462 := AffineClosure.positive t14461 l14461
def t14463 := AffineClosure.negative t14461 l14461
def t14464 := AffineClosure.negative t14458 l14458
def l14464 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t14465 := AffineClosure.positive t14464 l14464
def t14466 := AffineClosure.negative t14464 l14464
def t14467 := AffineClosure.negative t14451 l14451
def l14467 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,-1,1,1,-1]
def t14468 := AffineClosure.positive t14467 l14467
def l14468 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t14469 := AffineClosure.positive t14468 l14468
def l14469 : Linear 13 := ![-1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t14470 := AffineClosure.positive t14469 l14469
def t14471 := AffineClosure.negative t14469 l14469
def t14472 := AffineClosure.negative t14468 l14468
def t14473 := AffineClosure.negative t14467 l14467
def t14474 := AffineClosure.negative t14450 l14450
def l14474 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,-1,1,1,-1]
def t14475 := AffineClosure.positive t14474 l14474
def l14475 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,1,-1]
def t14476 := AffineClosure.positive t14475 l14475
def l14476 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t14477 := AffineClosure.positive t14476 l14476
def t14478 := AffineClosure.negative t14476 l14476
def l14478 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t14479 := AffineClosure.positive t14478 l14478
def t14480 := AffineClosure.negative t14478 l14478
def l14480 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t14481 := AffineClosure.positive t14480 l14480
def l14481 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t14482 := AffineClosure.positive t14481 l14481
def l14482 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t14483 := AffineClosure.positive t14482 l14482
def t14484 := AffineClosure.negative t14482 l14482
def t14485 := AffineClosure.negative t14481 l14481
def t14486 := AffineClosure.negative t14480 l14480
def t14487 := AffineClosure.negative t14475 l14475
def l14487 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t14488 := AffineClosure.positive t14487 l14487
def l14488 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t14489 := AffineClosure.positive t14488 l14488
def t14490 := AffineClosure.negative t14488 l14488
def t14491 := AffineClosure.negative t14487 l14487
def t14492 := AffineClosure.negative t14474 l14474
def l14492 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t14493 := AffineClosure.positive t14492 l14492
def l14493 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,1,-1]
def t14494 := AffineClosure.positive t14493 l14493
def l14494 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t14495 := AffineClosure.positive t14494 l14494
def t14496 := AffineClosure.negative t14494 l14494
def t14497 := AffineClosure.negative t14493 l14493
def t14498 := AffineClosure.negative t14492 l14492
def l14498 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,1,-1]
def t14499 := AffineClosure.positive t14498 l14498
def t14500 := AffineClosure.negative t14498 l14498
def l14500 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t14501 := AffineClosure.positive t14500 l14500
def t14502 := AffineClosure.negative t14500 l14500
def l14502 : Linear 13 := ![-1,-1,-1,1,1,-1,1,1,1,-1,1,1,-1]
def t14503 := AffineClosure.positive t14502 l14502
def t14504 := AffineClosure.negative t14502 l14502
def t14505 := AffineClosure.negative t14449 l14449
def l14505 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t14506 := AffineClosure.positive t14505 l14505
def l14506 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t14507 := AffineClosure.positive t14506 l14506
def t14508 := AffineClosure.negative t14506 l14506
def l14508 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t14509 := AffineClosure.positive t14508 l14508
def l14509 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t14510 := AffineClosure.positive t14509 l14509
def t14511 := AffineClosure.negative t14509 l14509
def t14512 := AffineClosure.negative t14508 l14508
def l14512 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t14513 := AffineClosure.positive t14512 l14512
def t14514 := AffineClosure.negative t14512 l14512
def t14515 := AffineClosure.negative t14505 l14505
def l14515 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t14516 := AffineClosure.positive t14515 l14515
def l14516 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t14517 := AffineClosure.positive t14516 l14516
def t14518 := AffineClosure.negative t14516 l14516
def t14519 := AffineClosure.negative t14515 l14515
def l14519 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t14520 := AffineClosure.positive t14519 l14519
def l14520 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t14521 := AffineClosure.positive t14520 l14520
def l14521 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t14522 := AffineClosure.positive t14521 l14521
def t14523 := AffineClosure.negative t14521 l14521
def l14523 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14524 := AffineClosure.positive t14523 l14523
def t14525 := AffineClosure.negative t14523 l14523
def t14526 := AffineClosure.negative t14520 l14520
def t14527 := AffineClosure.negative t14519 l14519
def l14527 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t14528 := AffineClosure.positive t14527 l14527
def l14528 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t14529 := AffineClosure.positive t14528 l14528
def t14530 := AffineClosure.negative t14528 l14528
def l14530 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t14531 := AffineClosure.positive t14530 l14530
def l14531 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t14532 := AffineClosure.positive t14531 l14531
def t14533 := AffineClosure.negative t14531 l14531
def t14534 := AffineClosure.negative t14530 l14530
def t14535 := AffineClosure.negative t14527 l14527
end W113Vega13.C00

namespace W113Vega13.C00.N14455
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14455
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14455.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xdfd7c7e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x6444ac7,0x1000100121100,[.raw 2 0x1fdf75f 29 0x13202693850371e36192d012601a023341d0a1b141a1416140d01eb17]⟩,⟨2,0xd0e1247,0x110101000120,[.raw 2 0x35ddfdf 12 0x1340201370132012b022208]⟩,⟨2,0x5e27ee7,0x110201000110,[.raw 2 0x35fdfd7 21 0x134020a3805370535142f021f0219021804161411]⟩,⟨2,0x4bdf18d,0x1001210111001,[.raw 2 0x1f7757d 21 0xa3805370535142f021f0219021804161411013402]⟩,⟨2,0x444b2ae,0x1001010111021,[.raw 2 0x1f7757d 12 0x1370132012b022208013402]⟩,⟨2,0x322e94,0x1001110120100,[.raw 2 0x1f577df 33 0x4b3803c23619353232193003902c032a0c2964221e1d1e1902f21807b619013902]⟩,⟨2,0x68d2c37,0x110001021011,[.raw 2 0x35fdf75 33 0x139024b3803c23619353232193003902c032a0c2964221e1d1e1902f21807b619]⟩,⟨2,0x4a67288,0x1011010001211,[.raw 2 0x1d77f75 8 0x136020304012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14455.length) := [(0x41f34,0,0),(0x83e21,0,1),(0x83df6,0,2),(0x83ec7,0,3),(0x83ec6,0,4),(0x83f43,0,5),(0x83ecc,0,6),(0x83f0e,0,7),(0x8412f,0,8),(0x83f49,0,9),(0x83fb0,0,10),(0x83e1a,0,11),(0x83d7b,0,12),(0x17476c4b,0,34),(0x421ae,1,1),(0x83d53,1,2),(0x83ed2,1,3),(0x8373b,1,4),(0x841ef,1,5),(0x841bc,1,6),(0x83cab,1,7),(0x843c4,1,8),(0x843be,1,9),(0x83eb1,1,10),(0x842dd,1,11),(0x83aa4,1,12),(0x58f84648,1,48),(0x420fa,2,2),(0x83f0d,2,3),(0x84080,2,4),(0x83ccb,2,5),(0x83b9c,2,6),(0x83c76,2,7),(0x83cfd,2,8),(0x83e8f,2,9),(0x841ca,2,10),(0x83d4a,2,11),(0x84295,2,12),(0x15495ee1b,2,34),(0x41f64,3,3),(0x83ecf,3,4),(0x83ebf,3,5),(0x83ef0,3,6),(0x83ee8,3,7),(0x83ed8,3,8),(0x83ee6,3,9),(0x83eeb,3,10),(0x83ee2,3,11),(0x83ed1,3,12),(0x1bee79dd,3,13),(0xbf7f2f1,3,20),(0x304537cb,3,23),(0x2884eefa,3,26),(0x7261dc0,3,27),(0xab633b5,3,29),(0x1c2d7845,3,33),(0x8313e9a,3,38),(0xcb0f755b,3,54),(0x104310132,3,55),(0x70a55d3d,3,56),(0x42523,4,4),(0x839f3,4,5),(0x83ad6,4,6),(0x84244,4,7),(0x83939,4,8),(0x83723,4,9),(0x840f8,4,10),(0x8389c,4,11),(0x84477,4,12),(0x42142,5,5),(0x840b5,5,6),(0x83ddc,5,7),(0x8438b,5,8),(0x84329,5,9),(0x83cb2,5,10),(0x84059,5,11),(0x83aa3,5,12),(0x421a4,6,6),(0x84095,6,7),(0x8413e,6,8),(0x83f7c,6,9),(0x83d59,6,10),(0x8426c,6,11),(0x83ab4,6,12),(0x42198,7,7),(0x83e0f,7,8),(0x83ad1,7,9),(0x83e32,7,10),(0x83e00,7,11),(0x83df5,7,12),(0x420ca,8,8),(0x843e8,8,9),(0x83919,8,10),(0x841ef,8,11),(0x83a7c,8,12),(0x42336,9,9),(0x83cef,9,10),(0x84161,9,11),(0x83b52,9,12),(0x8cf09893,9,43),(0x4dbf8e79,9,53),(0x41f3c,10,10),(0x83f46,10,11),(0x8431f,10,12),(0x421a1,11,11),(0x83b35,11,12),(0x4225a,12,12),(0xf03a976,20,57),(0x1bd1b87a,21,34),(0x23666cf,22,34),(0xa250bf9,22,47),(0x4cccc37,22,48),(0x5110d83,22,57),(0x5b9f11,23,53),(0x1507ba0,24,43),(0x159653fa,24,47),(0x91e3fe8,24,48),(0x369ed111,24,53),(0xc9f303d,25,48),(0xb08862e,26,34),(0x1643843,27,53),(0x10097275,28,53),(0x1dd04156,29,51),(0x12ca0cbc,32,53),(0x1c294de25,34,35),(0xee72e93d,34,45),(0x68763438,34,48),(0x8b74f1d8,34,49),(0xd4cc30db,34,55),(0x3b6926cd,34,57),(0x9a5f8c36,35,43),(0x10e4da4f1,35,46),(0x112760734,35,47),(0x1f782f34,35,55),(0x8636f8e3,35,56),(0x7a9c16,38,53),(0x5af5bf,39,51),(0xdad133,39,57),(0x1ac3fdb,40,47),(0xa780b37e,43,45),(0x48872c67,43,48),(0x264b5eae,43,51),(0x60c0a62,43,52),(0x9ac1951,43,53),(0x2c15f2d8,43,54),(0x4a7f3db8,43,55),(0x193bbb43,43,56),(0x1e40d157,45,53),(0x298d6178,46,47),(0x2294f7ac,46,51),(0x19aa668a,47,50),(0x481e3cb9,47,51),(0x9096557d,47,54),(0x60af81c0,47,56),(0x474cbe8e,48,50),(0x531fe116,48,55),(0x284efad8,49,52),(0x3bc97f7e,49,56),(0x96fcd767,50,57),(0x375fa7de,51,52),(0x4467f577,51,53),(0x82f3f7b8,51,55),(0x174f979c,51,56),(0x132b3bc9,52,57),(0x12cb1f9a,53,53),(0x4ae73e92,53,54),(0x315a14d2,54,57),(0x89aa0dd,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x351aa,![7,26,-24,0,-37,26,26,6,32,24,-24,22,-40]),(0x10fdcd,![24,19,12,0,-1,1,1,1,-40,1,-39,19,13]),(0x7e668,![23,2,40,0,14,-26,-31,-11,-40,5,-14,11,27]),(0xe6578,![3,-26,-13,0,40,-11,3,33,-11,-35,-5,-17,1]),(0x276ecb,![8,-18,2,0,18,20,-33,-13,25,26,-13,-40,0])]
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
theorem conclusion : AffineWireTree.Solves t14455 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14455

namespace W113Vega13.C00.N14456
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14456
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14456.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x258ccc5bbd82e9177d6,0x110201010001,[.raw 2 0x35fddfd 10 0x1330201390203020106]⟩,⟨2,0x15fd606de737d94b028,0x110102010001,[.raw 2 0x35dfdfd 16 0x133020139013701320131012b02230c]⟩,⟨2,0x24033fb4a77487594f6,0x1001010110201,[.raw 2 0x1f775fd 16 0x139013701360133013202230c013102]⟩,⟨2,0x899078cc70da816898,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x1b17a4364a2e79d4ab2,0x1000100121100,[.raw 2 0x1fdf75f 29 0x13202693850371e36192d012601a023341d0a1b141a1416140d01eb17]⟩,⟨2,0xebd1a64f8a0f3a02be,0x110102000110,[.raw 2 0x35dffd7 18 0x134020139013701330132012b022302030e]⟩,⟨2,0x13baeda1e1aba9dad1c,0x110102001110,[.raw 2 0x35dff57 16 0x131020139013701330132012b02230c]⟩,⟨2,0x29f9fe669cf796d2a6a,0x110101000120,[.raw 2 0x35ddfdf 12 0x1340201370132012b022208]⟩,⟨2,0xb7c9cf0dac95cc7920,0x110101001210,[.raw 2 0x35ddf77 16 0x131020139013701360133013202230c]⟩,⟨2,0x34efb7e71ffe544312,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x12309423f44bc703428,0x1001210100110,[.raw 2 0x1f777d7 10 0x1390201040133020304]⟩,⟨2,0xeddb4c26fc77100240,0x1001010111021,[.raw 2 0x1f7757d 12 0x1370132012b022208013402]⟩,⟨2,0x1d87b6c0ebc54711f0,0x1001012110001,[.raw 2 0x1f775fd 16 0x139013701330132012b02230c013102]⟩,⟨2,0x59a8c80c14080320fa,0x2100101111000,[.raw 2 0x37dd57f 10 0x1300224020306013602]⟩,⟨2,0x1367ae9bf2fc7fcdd10,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x119b98439a98918832,0x2100101110000,[.raw 2 0x37dd5ff 10 0x1300224040136020304]⟩,⟨2,0xd2bfb83e3a1d4321c0,0x101101021011,[.raw 2 0x375df75 16 0x1370134012f06013801360132022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14456.length) := [(0x1758132639448e37640,3,13),(0x132aa433fdb7564a8320,3,15),(0x23c6175547d8386a758,3,38),(0x2a3b03f453d1b90f29e,13,55),(0x1150acac9460f0a99908,14,34),(0x589a543d65d8e0e2114,14,53),(0x375b6f959ec2a319a0e,14,54),(0xae78a0813ff6506b4c,15,53),(0x7a2381daa7399ad5c8,15,55),(0xfff10f4e3858284e798,16,35),(0x101e8746d84cb5ad30a,16,50),(0x2ee7aab356a1434552e,16,55),(0x284edb67d4588faab4c,17,34),(0x1f2f601d65b757c1aa8,18,54),(0x3b2d51fc98d863f9926,18,56),(0x4f4e3bf4c3796d4caea,19,48),(0x4053429aa6d414f3aca,19,54),(0x38b2ec4794734b34aa4,20,48),(0x535d7bebd998825d518,21,34),(0x597d54c76a5e4a8b8c,21,43),(0x305340f9bc72b244e36,22,43),(0x1da7e51b954602647be,22,54),(0x3cd6f5bcfa544e9c0f0,23,34),(0xa5d1c3b4f73760c1dc,23,48),(0x5a9ad670db6d8fc1ec,24,25),(0x16d05b860a6d8c616008,24,34),(0x6b4b012746e18bd2b3a,24,47),(0xc0020ad816583f6ba64,24,52),(0xa50e2a71c6bd103df2,24,53),(0x162fb98cda1f3cac050,24,55),(0x588a8ac5fed73f6876a,25,48),(0x5110e6ef896e4f25cc2,25,55),(0x22b363ca19f412b2178,25,56),(0x53abc9df1aff99c5ec0,26,34),(0x9a9e672442ea7bb64b4,26,48),(0x5ec424ac2b81a5f8e58,26,54),(0xfd02adb43041395c5a0,29,35),(0x4adf223e216bb1049ca,29,51),(0x442117253db5bb36420,32,34),(0x288a15567991f10940a,32,43),(0x62a4560fe113d5f3836,32,53),(0x1609f6124cd69dc3d32,33,48),(0x55b3960d17936a31ea4,33,53),(0x5f5a2ec7efecc9ef8ca,34,44),(0xd474bea97622867dac,35,39),(0x1a46c6f7cf63c2bd340,35,40),(0x5287bc5d2431391c82,35,41),(0xf3faed14956e144dae,35,43),(0xa3fe898b997c2b934f,38,43),(0x14f4adcf3a03fabbbde,38,47),(0x4f1806ca0779681ca9,38,53),(0x2b38efbc746dda8c84,39,43),(0x2838809947d5ffa9a,39,49),(0x169ed72f5c63c39e97d,39,52),(0x103d831cc6d144675b,39,55),(0xf02bf043aa6222b46c,39,56),(0x92ceefb7cc7e6f7134,39,57),(0x42b948a2d1157bc93a,40,55),(0x32be8fca4ac0cd94e,41,55),(0x8b031fbfae4acd0126e,43,43),(0xe585a1658ac6dab22f7,45,46),(0x92b526be06654d28204,46,48),(0x49586bed4fd330cbe05,46,49),(0x2439da540b92620c247,47,56),(0x9609cd00a13346cc9b0,49,49),(0x1ff5ca0fa94188ad1d5,49,52),(0x39dc0297c14bca5a523,50,50),(0x382394ac7ca7fa014d,50,53),(0x18b77b34f1391653ca26,51,51),(0x865688718fbc5e002d6,53,54),(0x2d085f342be024bcb1c,54,54),(0x76b4fe2aadf9ba2920,55,55),(0x370b994b935f24988d,55,56),(0x1f0c2a30d0fbff49631a,56,57),(0x1a990c854977a62b271,57,57)]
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
theorem conclusion : AffineWireTree.Solves t14456 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14456

namespace W113Vega13.C00.N14457
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14457
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14457.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1a4ec382d8b26857455be728,0x110101010002,[.raw 2 0x35dddff 19 0x133020a3805370535021f021902180416140f]⟩,⟨2,0x58074cf73608f56d3f6ff66,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x8ac79b219fdf09022cc9d72,0x110101000210,[.raw 2 0x35ddff7 27 0x13402023802370236013504330132012d012b0623021804030417]⟩,⟨2,0x1e5ba1232a5d9d8d5d493d8,0x1001010111021,[.raw 2 0x1f7757d 12 0x1370132012b022208013402]⟩,⟨2,0x7d8b9071dd6e115a342ca32,0x1001010111201,[.raw 2 0x1f7757d 27 0x23802370236013504330132012d012b0623021804030417013402]⟩,⟨2,0x3f7bfb73e40132c5b11eef6,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x885ae09e85948bb7a37ac2a,0x1001010101112,[.raw 2 0x1f77757 19 0xa3805370535021f021902180416140f013302]⟩,⟨2,0x87a9fde7e058400d64ff422,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x281e7cc5b7d48d221ac0e34,0x2100100111100,[.raw 2 0x37df55f 8 0x132020b04012b02]⟩,⟨2,0x4db40b25b3f972ba749520,0x101011011021,[.raw 2 0x3775d7d 12 0x1370201340132012b022208]⟩,⟨2,0x26a207d9ec39a69718985a,0x110100100120,[.raw 2 0x35df7df 12 0x13402220401370132012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14457.length) := [(0x7324048a6f4a33ec0bd75d6,3,38),(0x2098763f921df5c5f4bbb24,7,40),(0x21af13bb100b8f7356f7288,13,36),(0x10db3c5808213c9a6f0aacc2,13,43),(0x8efd30dbef184e08d8d5e6a,13,53),(0x1b455120f7ebf9e61b14c380,13,56),(0x1199d33cbd42c8c223c07ab0,14,34),(0xd934ad71e212bd29ebc843e,14,55),(0x171476f792a7ca7f68732e50,15,53),(0x15e961efd7719daf65962944,15,55),(0x21d1a0ced6ede363b48d5414,15,56),(0x1191d6efd86727be8935e814,16,35),(0xe0de3de816cb443f94924fc,16,45),(0x4d7b5dcf66317af12f14220,16,46),(0xf2f493c652099a9c83a5f20,16,55),(0x2f008fe170659d5a5a5fc30,17,55),(0x6c090a32bdf381d3db493b0,18,46),(0x5808801c3e6971d531d5936,19,46),(0xe7bfaf4b1fa60fbb4cf1a3e,19,48),(0x9915f1c1b362a9bde98ca36,21,55),(0x2ee656a842e01c6bd4b71c84,22,35),(0x11a5acb4ebde60e6c9c119ea,22,43),(0x1515dff3926abcc9802dce98,23,34),(0xb30e1e2510c68001aeafb2,23,48),(0x3cb9639aa4603a3bccba154,24,24),(0x5b5cdced52891ba8853fde8,24,28),(0x51650869f63095c465a76e8,24,29),(0x1a34a95b3b5defa1ce232778,24,34),(0xfcc8c5981180586da8c61c,24,39),(0x9183b8ce902957f6bb00a4,24,40),(0xe432ae57a802813084326ec,24,47),(0x12a98d151081516538eedbc4,24,48),(0xf98d213af0da0776395282c,24,53),(0x3e3891b8a4f73fe3a92dcd8,25,29),(0x4385cd3d83fec1690ee3834,25,48),(0x95d308623ba336217736dcc,25,52),(0x1085af330eac0d862c4af7c,25,54),(0x1e9ef33d9738bb0bb2b7c82,25,55),(0x16319fd8de245d467d8b3c4,26,48),(0x2d40774691a8f83e824d901c,26,55),(0x2829c4b60fb118031fde5efa,29,51),(0x444b64fa684c27a36336e58,29,52),(0xdc0dae8b9cc8e817699f0c2,29,53),(0x55d0208290935427edf24e4,30,46),(0xce6efc002c2b972b64f21bc,31,46),(0x11c49d2a423e64d82be232,31,54),(0x17aaa4a3eff81e99825e99c,32,39),(0x3f5935a49fcb89bef03081a,32,43),(0xb4589ccefb4007072ede85a,32,47),(0x2fc9d5a8690c691e90be4074,32,53),(0x11439911425d229f12a0223e,32,55),(0x769431a9dafc3854d196b42,33,46),(0x218486fc8457c173794124,33,48),(0x9e0f6a6fcde0e4ccc993fa6,34,38),(0x7de3105e0adafcbdbca9444,35,39),(0x295426a83ae83544fd3a69c,35,40),(0xd0f33a66bc359411290fc1d6,35,56),(0x5d59c56bf666bed89ce2a26,36,38),(0x9f714148a05c492b32ded44,36,54),(0xaa45032203366ac8273c5,38,40),(0x65a0fe323f07442fd2fedad,38,43),(0xec2fc21b2cd7a9f40147c,38,53),(0x17cbbca28e18631dcbb416,38,55),(0x23926917f38ceb24ca90ec0,39,43),(0x89587d0fae6854fd3b0d21,39,46),(0x25a74926f7024c60363eb98,39,51),(0x5f310eb97d67b2dfbe55fe9,39,52),(0x313fa92203561ce431b707b,40,51),(0x1fdb3194b74962293056d38,40,54),(0x117e5d00fc25b25c4a15226,40,55),(0x94520a0aa44164f2cfc573,41,48),(0x1e736237fcb20075130fa06,41,51),(0x4d8ddcbbcf27929db116d9,42,55),(0xed154826f545012dd214ce1,43,45),(0xa1da130055312a0cc7a65c2,45,56),(0x50d90081bd806bf0a7eca57,46,46),(0x3d0a7c01795169ba25149ad7,48,55),(0x3443cf18f579b26f5c104b70,50,50),(0x312dbbd0803232f1ba16a95,51,53),(0x5d73766401d9b63e2e3768a2,53,54),(0x5893ab378ce923cd0b13dc47,54,56)]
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
theorem conclusion : AffineWireTree.Solves t14457 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14457

namespace W113Vega13.C00.N14460
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14460
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14460.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x4e3f467cd8f564e2a,0x1001010120100,[.raw 2 0x1f777df 12 0x13902090401330203020106]⟩,⟨2,0x2a8baec4565af1e,0x1001010120110,[.raw 2 0x1f777d7 12 0x13902090201060133020304]⟩,⟨2,0x2c6a200008208833a,0x1001010121110,[.raw 2 0x1f77757 12 0x13902090203020108013302]⟩,⟨2,0xbe0945c8470403fc4,0x120101010001,[.raw 2 0x37dddfd 16 0x1330201390131012b0222020902030c]⟩,⟨2,0xb5eb03b85984f36e,0x110101020001,[.raw 2 0x35ddffd 12 0x13302013902090203020108]⟩,⟨2,0x3c2cba70536f1b83a,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0xfe3eb1fa2bca486c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xd80039ca7561f42c,0x1001010111201,[.raw 2 0x1f7757d 12 0x13902090203020008013402]⟩,⟨2,0x3c00327bc04d9ff78,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013402]⟩,⟨2,0x1f17cd7fe894f8cda,0x110101000210,[.raw 2 0x35ddff7 12 0x13402013902090203020008]⟩,⟨2,0xa4bc05bcaaa85c53c,0x110101001210,[.raw 2 0x35ddf77 10 0x1310201390209020006]⟩,⟨2,0x211e98387a2a0f318,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x3c138ddcfae62fbb0,0x1020010100110,[.raw 2 0x1ff77d7 16 0x1390131012b02220801330209020306]⟩,⟨2,0x3e1fc37128310535e,0x1021010100110,[.raw 2 0x1f777d7 16 0x1390131012b022202090a0133020304]⟩,⟨2,0x1087df7c1c611b24,0x120100111100,[.raw 2 0x37df55f 16 0x139013301310222020902030c012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14460.length) := [(0x5374040310f29dea0,3,13),(0x65354c80d540c2f74,3,14),(0x62dcca3f0eecb92a0,3,15),(0x12529fc1a6cbd3120,3,16),(0x45b9d795c0701edf0,3,18),(0x3163486d21a3d6b94c,3,19),(0x36f216072b38c658,3,26),(0x46d4aeaec987c1f290,3,33),(0x1d22f118e9efaa50c8,9,25),(0x1f68c1a1b57a06f700,11,14),(0x3559942638e8d3918,11,26),(0x2a0428e4e4b88e6ce,13,43),(0x1efb45258c3f2de1c8,13,45),(0x193a6d3b6b14e7bd2a,13,47),(0x15b60d6e46911b0534,14,34),(0x7361b68fe5c94b0b2,14,43),(0x72f6fec3c032dfa6a,14,56),(0x1255fe2c2873877516,16,48),(0xf042faecdf2d3250,16,57),(0x152d332a2a9acbffd4,17,34),(0x51b96d40b79a1a4a4,18,34),(0xae134843b0011a082,18,56),(0xd5a5cdae872be5de4,19,48),(0x1d301fbaae9e2c9d8,19,54),(0x224a8bc1af35ff3612,19,57),(0x703d2076b5ddef56,21,43),(0x146e9d05852d309ecc,22,34),(0x131effee3bd9bed5e0,22,35),(0x7a1b983fafe880894,22,43),(0x159314874edf0c1cf6,22,53),(0x1ef72fb1c6e960a8,23,24),(0x1eb60d98500471e90,23,29),(0xe07a40ed6bbbdeac,23,34),(0x808cd71d3bce4d6e,23,39),(0x66930f9ca2e074904,23,56),(0x18a76761822455384,24,24),(0x16ce986995d0001624,24,34),(0x10c4844578cee910e,24,40),(0x7ddd495ae52e0b5be,24,53),(0xbb5667500dc78b6,25,39),(0xd6e4dd45c6caec958,25,48),(0xd02ec16e9a09713ea,25,52),(0x53c19ee41fa510722,25,54),(0xb389722040eb1e234,26,48),(0x1a738ee50af111c332,26,53),(0x20af64f944bc3d0c1e,26,54),(0x11c3f96f27c2e81110,27,34),(0xa14e0d25747eaabc6,27,53),(0x2aea03a865caae59c,28,34),(0x73f9eb175f5938ba,28,40),(0x7a7f9cc353095b658,29,29),(0x11050e8cf23efac06c,29,48),(0xb65bc7413bde47b3c,31,48),(0x14dfdc1c5cc859d82,31,53),(0xb66b004a257e090f0,31,57),(0xa259f852c34ccecaa,32,53),(0x2c923c492f4e6f1fa,33,57),(0x1374c7401d35ce892a,35,55),(0x1a9bdfd2e221f0007,38,53),(0x1bae657a9bac5f66,39,39),(0x25fd3a0b843e2ab27,39,43),(0xf27c65af514dc78d,40,47),(0x7e7e18555aeb7ec10,43,45),(0x10340d630946cae34d,44,56),(0xcfec5601fb5974aea,45,46),(0x2f024fd424feebd2,45,48),(0x259f2a15cf2a3da79,45,53),(0x359cf25d101fb1598,46,50),(0xa753460cc401c9442,46,51),(0x62f6333127574ca4f,46,57),(0xbce53eeb554d4253,47,54),(0x15bd4cfa6e3cf641ee,49,55),(0x38ae865608b4e325d,49,57),(0x7775e50ef0e1cfbb2,50,57),(0x2e291ac2b53fd7bdb4,52,52),(0x1b000d39112b396cbc,52,56),(0x4f067890f147a6a80,55,55)]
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
theorem conclusion : AffineWireTree.Solves t14460 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14460

namespace W113Vega13.C00.N14462
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14462
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14462.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xd1b6dc2d9240f43174,0x1001010110200,[.raw 2 0x1f775ff 10 0x13a020131012f012d06]⟩,⟨2,0x1d2aace10e98e60c996,0x120101010001,[.raw 2 0x37dddfd 14 0x13302013a0131012b022202030a]⟩,⟨2,0x287efbd4ef4d03bac18,0x120101011001,[.raw 2 0x37ddd7d 14 0x133020304013a0131012b022208]⟩,⟨2,0x2c55fd143df8eedd938,0x110101020001,[.raw 2 0x35ddffd 10 0x13302013a0203020106]⟩,⟨2,0x30c15faf1c8cad28508,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x807eef137b1b9e2094,0x1001010110201,[.raw 2 0x1f775fd 10 0x13a012f012d06013102]⟩,⟨2,0x127b211e4076a9c902c,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013402]⟩,⟨2,0x18fc92e9d86693894ea,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x473851546d3f41e4652,0x110101001210,[.raw 2 0x35ddf77 10 0x13102013a012f012d06]⟩,⟨2,0x13038e0bea1135e96c,0x1001010121110,[.raw 2 0x1f77757 10 0x13a0203020106013302]⟩,⟨2,0x2aab9ff395c373b8de,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x1ce7dd6ce1388b1af6a,0x1021010100110,[.raw 2 0x1f777d7 14 0x13a0131012b0222080133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14462.length) := [(0xdeafb167618a62ddb80,3,13),(0x13dc75e852a8f3a8dbc,3,14),(0xb9f416c92986985e00c,3,15),(0xf36d074912b0365ba4,3,16),(0x2604110c8c1ce437e2c,3,19),(0x1f6e001c3fa413cd438,3,33),(0x1eb05b4ece1ed7e1eab4,11,26),(0xc2c23f29d850566d020,13,45),(0x4c3e0be85ff5c92036c,13,47),(0x5273d8ca82eba2ab598,13,48),(0x383c7226140271a456c,13,51),(0x170bf58ee1a857a8c4,13,57),(0x1257afa949b8ef6c45e4,14,34),(0x92bd7d4a4dc77b622f2,14,43),(0x81f871617eb8492f274,14,53),(0x2f9763b4b8915a0c5c0,15,51),(0xe274098d81114b31bc,16,45),(0x33d782b184f4beaafb0,16,48),(0xe19daf91e062a8bd7c,18,35),(0x1f1819774415a91de0,19,45),(0x186236ba71d64d2f822,19,48),(0x1666ada0b2d5b18a200,22,35),(0x18d80fcead55e9f2560,22,53),(0x2fcd5ebb8f91a9c066,23,39),(0x46c55ee7ea48342f4,23,40),(0xa31bfa0398177c0182c,23,56),(0x1e3d378937b86d23d74,24,24),(0x5d212512c84c38df84c,24,34),(0x512e623b85a1ec2216,24,40),(0x7de45bf93b991718c88,24,53),(0xc88e9b323bd0b7850,25,39),(0x1441a97ad97987f0308,25,48),(0x984d0649ab7da55ff24,25,58),(0x6bcfc60d28de6eaec66,26,48),(0x4f5330182d36acce59a,26,53),(0x22daa4d84c2a3139f68,26,54),(0x733a27c39a4e98b486,27,53),(0x3d4d14b9b01c79c9b0,28,40),(0x4d9abd2b6d78a1c4d8,29,48),(0x937c6f34e47fe247ea,29,56),(0x1d960d4841fde7b3f58,30,55),(0x4e6b2debac8f1fc3cac,31,35),(0x23b3d21bbf9cf661ad6,31,56),(0x81f871617eb8492f274,32,53),(0x61de0bbb0e3feb4980,32,55),(0x2dba8029da23379904a,33,51),(0x62fc3f395ad3414a5a,34,38),(0x263c5042eeb4a850be,34,40),(0x1ec6208ef567a97db82,35,42),(0x28a485adfcfb0e04086,35,47),(0x587792c04d206a216d8,35,55),(0x1363121fdd2471549582,35,57),(0xb21617d6bc76fac3b6,38,53),(0xf52f6f6fb434e61026,38,57),(0x4e38157da91d753d9,39,39),(0x770b96ed9edadcd08b,39,43),(0x9c37c1cb3e64ce6239,39,52),(0x2d4f0f064a8c5b9f24,39,53),(0x145afc5c921eb08565,39,57),(0x3d6393c9ad097acb8c,40,51),(0x1fe22c5a291961696,40,57),(0x10da7783fb5d3ff5234,43,48),(0x12011636901c47dc34f,43,57),(0xb86b222bbda6c99f8ae,44,56),(0x2168233c99f86f57b8,45,47),(0x8b8efd0050fcd41dcb,45,53),(0x1f2c85a6489a3d1120,46,47),(0x32854d6bb5698159c2f,46,51),(0x6f6fc4e68ac4fdf726a,47,54),(0x156f9939fb57a0277d29,47,58),(0x13deae33d0a8d72aea57,48,56),(0x135c453b31b9aace70e,48,57),(0x1ee163da920be93dd40,51,51),(0xb4702642bcc264f3685,52,52),(0xfe0ef24ca3b6d10ab13,52,56),(0x2de5a724656260cc08b,53,58),(0x12011636901c47dc34f,55,55),(0x3ca5827697d8bfaad6f,56,57),(0x15720a9556f366a1d61e,57,58)]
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
theorem conclusion : AffineWireTree.Solves t14462 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14462

namespace W113Vega13.C00.N14463
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14463
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14463.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3716f,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x2117b,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x311c7,0x1001210110100,[.raw 2 0x1f775df 30 0xf3750360a350530142d502c03290a220a1d06195818020d01cd19013a02]⟩,⟨2,0x1d062,0x110201001011,[.raw 2 0x35fdf75 30 0x13a020f3750360a350530142d502c03290a220a1d06195818020d01cd19]⟩,⟨2,0x20014,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,9407,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,15711,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013402]⟩,⟨2,0x27afc,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14463.length) := [(9558,0,0),(19638,0,1),(19475,0,2),(19396,0,3),(19352,0,4),(19392,0,5),(19382,0,6),(19347,0,7),(19409,0,8),(19365,0,9),(19433,0,10),(19391,0,11),(19483,0,12),(9488,1,1),(19373,1,2),(19478,1,3),(19372,1,4),(19641,1,5),(19622,1,6),(19507,1,7),(19612,1,8),(19613,1,9),(19311,1,10),(19173,1,11),(19079,1,12),(9662,2,2),(19505,2,3),(19621,2,4),(19294,2,5),(19238,2,6),(19392,2,7),(19264,2,8),(19214,2,9),(19428,2,10),(19332,2,11),(19600,2,12),(9596,3,3),(19152,3,4),(19505,3,5),(19546,3,6),(0x153f31,3,7),(19540,3,8),(19655,3,9),(19307,3,10),(19443,3,11),(19057,3,12),(0x51a6e3,3,34),(35187,3,40),(0x612f1b,3,43),(0x13ab8f,3,45),(0x24324c,3,48),(0xc8106,3,51),(9514,4,4),(19596,4,5),(19551,4,6),(19531,4,7),(19660,4,8),(19821,4,9),(19195,4,10),(19481,4,11),(18979,4,12),(9515,5,5),(19046,5,6),(19352,5,7),(19008,5,8),(18973,5,9),(19600,5,10),(19694,5,11),(20025,5,12),(9556,6,6),(19371,6,7),(19036,6,8),(19051,6,9),(19653,6,10),(19749,6,11),(20039,6,12),(9615,7,7),(19349,7,8),(19228,7,9),(19436,7,10),(19262,7,11),(19424,7,12),(26164,7,40),(0x181f6e,7,55),(9498,8,8),(18968,8,9),(19603,8,10),(19697,8,11),(20004,8,12),(9383,9,9),(19626,9,10),(19490,9,11),(20118,9,12),(0x4179d,9,43),(0x2a09fc,9,53),(9678,10,10),(19346,10,11),(19056,10,12),(9468,11,11),(18954,11,12),(9104,12,12),(0xfd6f7,12,35),(0x1b70e1,13,35),(0x22a77,13,48),(0x210dd,14,35),(0x4ae0d,16,35),(0x503de,24,24),(0x115bad,24,34),(1924,24,39),(11365,24,40),(0x117ea1,24,43),(0x83081,24,48),(0x39826,24,56),(0x215ab,24,57),(33119,24,58),(0x68f38,25,34),(0x736ea,25,35),(0x2682e,25,48),(0x2d0bf,25,51),(0x350d4,25,55),(21552,25,56),(0xa7950,26,34),(0x48e99,26,48),(0xe505f,26,58),(0xd1cf2,29,43),(0x33305,29,48),(0x26ee4,29,56),(0xca8cf,29,58),(0x116e36,32,34),(10096,32,56),(0xcd36a,32,58),(0x2147d,33,34),(0x1d6634,34,45),(0x13455f,34,50),(0x229873,34,51),(78735,35,39),(68506,35,42),(0x1077cc,35,43),(0x76692,35,48),(0xff5a2,35,53),(0x125af8,35,54),(0x28578d,35,57),(22681,39,45),(4067,39,52),(29685,40,51),(0x256343,43,45),(0x119adf,43,48),(0x994c4,43,51),(0x153b07,43,54),(0x511f8,45,48),(0xad8ee,45,53),(48254,45,55),(0xfe449,45,58),(0x4a432,48,48),(0x9366a,48,51),(0x8e7dd,48,56),(0x41eb4,49,53),(22956,50,56),(0x4c29b,51,53),(0x1a818,51,56),(89384,51,58),(0x4124e,52,53),(69561,52,56),(0xa5224,52,58),(0xd7aeb,53,54),(0x3a11c,54,58),(0x3bd5f,55,56),(94110,56,56),(0x7a6d5,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1002,![3,-12,7,-11,-16,22,22,3,22,27,-12,-14,-40]),(436,![40,-34,-7,4,-5,-5,-5,25,-5,11,0,23,4]),(88625,![0,3,-3,-1,3,-1,-1,4,-1,4,1,-2,0]),(199,![11,-30,-15,22,36,6,6,-9,6,-19,1,-40,-4])]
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
theorem conclusion : AffineWireTree.Solves t14463 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14463

namespace W113Vega13.C00.N14465
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14465
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14465.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x15cf75420d7199b3484,0x1001210101110,[.raw 2 0x1f77757 10 0x1390209020106013302]⟩,⟨2,0x8e4c96362ad03be384,0x110201010001,[.raw 2 0x35fddfd 10 0x1330201390209020106]⟩,⟨2,0x5a7178a65a6b4eb2116,0x110101010002,[.raw 2 0x35dddff 8 0x133020138020104]⟩,⟨2,0x752a7efd4058ec264ac,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x5866d121a93817a2b70,0x1000210101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0x5fd0231b50a51c45e90,0x2000110101100,[.raw 2 0x3fd775f 14 0x13902013601330130020302010a]⟩,⟨2,0x102b82f4a8ed342a3be,0x1001010111201,[.raw 2 0x1f7757d 17 0xa3805330220041a0218020d0f0d013402]⟩,⟨2,0x546adef3451cb0eecac,0x1001012110001,[.raw 2 0x1f775fd 21 0xa380a330530052b0220061902180a071411013102]⟩,⟨2,0x4e67bfad29e9a2928f0,0x110101000210,[.raw 2 0x35ddff7 17 0x134020a3805330220041a0218020d0f0d]⟩,⟨2,0x1e9ae7dacb4440fd496,0x110201001110,[.raw 2 0x35fdf57 21 0x131020a39053805330a22041d02190218020d0a11]⟩,⟨2,0x72513fea189391b010,0x110102000110,[.raw 2 0x35dffd7 23 0x134020a380a330530052b0220061902180a0728031413]⟩,⟨2,0x5b86eeeb48772588a1c,0x1001010101112,[.raw 2 0x1f77757 8 0x138020104013302]⟩,⟨2,0x603a6145bb9b7b62c,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x2738853bbfb8689a10e,0x2111001010011,[.raw 2 0x357ddf5 14 0x13601330130020302010a013902]⟩,⟨2,0x6b17c64e586f97946a,0x1011010001211,[.raw 2 0x1d77f75 8 0x136020304012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14465.length) := [(0x23733ba00ea9813e6d8,3,15),(0xae516db787164b57ed2,3,38),(0x1a49e6350fcaa8528cb0,11,26),(0x2e0ab4cb287e15444c,11,33),(0x512a10d65b19839c298,13,13),(0x13aa5ed9957bc1cd64,13,22),(0x153db2e83535fed5c774,13,35),(0x61703d5bf7c6f412796,13,45),(0x12d83f4d8b28dacd8da8,13,48),(0xb142d917ae293d3e018,13,56),(0x42169309cf68f695d48,14,35),(0x36c113878b19635c96e,14,45),(0x10253bfafb706074a094,15,56),(0x450b5129f672b867a88,16,26),(0xc5fbbe111b44146b422,16,45),(0x85dc93cf97bc93a915c,16,46),(0x1d18b8c2d420e54abec,16,50),(0xbfeacd195709c8af5e,16,51),(0x227377972b1405e874,18,24),(0x1317663d110feec8500,18,45),(0x499e33eefa69da1e37c,19,24),(0xe2356f15bb2ada26658,19,35),(0x1317663d110feec8500,22,45),(0xbbfe3d9db6ee85ba6b0,22,56),(0x46db441b14519f50d30,24,25),(0xc60c27c9899550c6d6c,24,29),(0xf7d15d0af3d677fcf58,24,34),(0xc3bded518e1e5c484c,24,39),(0xbb180f8dd09d65f4aa8,24,53),(0x16e3f4baf1fff42f5216,24,57),(0x415f681ac278dfc140,25,38),(0x45306e4d9d4453e7ffc,26,26),(0x112d0d2e30bba7e8f78,26,33),(0x26ad39462cecd4270ee8,26,35),(0x3d5da3421c664ea81e6,26,45),(0xc2caa7c1ee38d037f20,26,46),(0x203ce956ace7363d7e,26,49),(0x15168024c059c2611c3a,26,56),(0xdd32f03df9fc940a40,27,29),(0x2bf26c3c64779ac8e0,28,29),(0x57a3974253e33cc8a44,29,29),(0xc8685675a98827974a4,29,32),(0x11273e7a41cabbcf4a6,29,38),(0x58d77411d0fed479dc,29,39),(0x37297f78c4b6fedbbc8,29,48),(0x359a7bf290f342c2b00,29,55),(0x12029cb3c23d7676194,30,48),(0x56461df59c96f538f08,30,56),(0x1254bd13eb23c3c5fa8,31,54),(0x85dc93cf97bc93a915c,32,53),(0x63777ebd205ace3fe70,32,57),(0xa1eedf701b34e4dc90a,33,48),(0xd9dc485f77d50cdee7e,33,49),(0x2b3c9858f74e0624078,34,38),(0x2226e7e774dba1f302,34,40),(0x4a5deddf342beeab3ba,35,38),(0x6e5a28f57a9c5505066,35,39),(0xd529de00aaae294be,35,40),(0x2c3627065acab6ca6e6,35,41),(0xc57ee4d0c82d683086,38,43),(0x9cbb3b9f6393a49e74,38,48),(0x57a628f2a3c25c860d9,38,57),(0xe9202e711c6953b9a,39,43),(0x1359569aa5350a5a09f,39,45),(0xa8391dd11f5440d3f2,39,48),(0x1945632dd61c2c5024f,39,52),(0x10aa188ec00dafe4465,39,54),(0x174b9f6d543fd1f65b6,40,51),(0x331933f2ac65d448d6,41,48),(0x114bcb420508d88fa11,41,56),(0x2748b4b21ba65edb5,46,46),(0x5c99bea55e25d6bd2bd,50,50),(0x57901bbcb68084aa921,50,53),(0xfed042fb6dadf6e0838,51,53)]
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
theorem conclusion : AffineWireTree.Solves t14465 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14465

namespace W113Vega13.C00.N14466
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14466
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14466.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xa5a6657cf2a88a6,0x110101010002,[.raw 2 0x35dddff 8 0x133020138020104]⟩,⟨2,0x2dff318f94aedd0,0x1000110121100,[.raw 2 0x1fd775f 8 0x132020704013902]⟩,⟨2,0xfbf81363ea92d46,0x1020110101100,[.raw 2 0x1fd775f 10 0x1370207020306013902]⟩,⟨2,0x613583ee2cb8120,0x1001012110001,[.raw 2 0x1f775fd 21 0xa380a330530052b0220061902180a071411013102]⟩,⟨2,0x6b5d82453e0450a,0x110101000210,[.raw 2 0x35ddff7 17 0x134020a3805330220041a0218020d0f0d]⟩,⟨2,0x6be4984f89d3574,0x1001010111201,[.raw 2 0x1f7757d 17 0xa3805330220041a0218020d0f0d013402]⟩,⟨2,0xbc973eca25ce450,0x110102000110,[.raw 2 0x35dffd7 23 0x134020a380a330530052b0220061902180a0728031413]⟩,⟨2,0xa7e7515f899e5b0,0x1001010101112,[.raw 2 0x1f77757 8 0x138020104013302]⟩,⟨2,0x61949d7784b0d1c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x74c37881c76a6fe,0x121001010011,[.raw 2 0x377ddf5 10 0x1390201370207020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14466.length) := [(0xeb23ac61dd1d5c40,1,45),(0x658b2b60f55b5816,1,48),(0x6c20f09148271260,3,13),(0x4a37e9df95f29f8c,3,15),(0x61f3cac24d48dea8,3,26),(0x425b81892e9120e0,3,32),(0x126a625aab0177c,3,33),(0xcb5dbbcedf8fa078,3,45),(0x1db99bfdc0e78a476,3,50),(0x1b9e58b721928b9c,7,48),(0x37f4eba82e53d4ac,7,56),(0x2a48c43a2a425234,13,53),(0x26b3bcb89ee12b14,16,35),(0x31dd2e2500bc2de,16,48),(0x2c98e1ac46defdd4,16,56),(0x78f630146dbf72c,18,24),(0x4252c6ed518006c,20,56),(0x3b9fe6ad87e3688,22,56),(0x142a540c3682a10c,24,25),(0x36bf8241b94b9ec,24,28),(0x667c0994305ad74,24,29),(0x6c0dcd36c6a776e8,24,34),(0x1e2d8c9b0487db2a,24,47),(0x1aa9f7ac8f4ce1c,24,48),(0x1aa9f7ac8f4ce1c,24,51),(0x52bb2bb493104588,24,52),(0x1f34b23b2c1681a,24,53),(0x1a927be7193d2f24,24,56),(0x9063d1d078dfd4,25,34),(0x3d14276377b39e78,25,35),(0x493dfa3736adea,25,38),(0x1697122a1fe5f52a,25,46),(0x3f0bae1805b6f7e,25,51),(0x12b49a7fe64d57fc,25,56),(0xcb633d00b19504c,26,34),(0xa08aa7b42a181bc,26,35),(0x28a4c99bde64cd26,26,48),(0x2be5f67e4c9d95ae,26,54),(0x4037bffefdbeee0,26,57),(0x9c8e4f9eff36fce,29,48),(0x27d6ea773eccbdb8,29,51),(0xec76760d3f2e24,30,39),(0x2a494b746ea6a170,31,35),(0x93fb6ee7221ec28,31,56),(0x18349063764a7f0c,32,53),(0x2201806d7483c1f8,34,44),(0xd9ec25e67f89114,34,48),(0x30b78f4158fae9a0,34,50),(0x58150816511e19a,35,39),(0x86436ac7926c84f8,35,43),(0x1d5f3ff47691a6dc,35,47),(0x3bc5c2b474b82832,35,50),(0x7213a1f7c6838cd2,35,53),(0x1e5c152efb12c28,36,55),(0xecc32268ef363a,38,53),(0x15baba03fb190f,39,40),(0x16942e5034758a,40,40),(0x1492e9a28303505,40,56),(0xced391b7966743,41,56),(0xb47cc6449717c9,43,43),(0x2e32a8268ad49c98,43,46),(0xe89a99dc9131a1b,43,55),(0x20e7fc5a5f04acf9,45,47),(0x4f4a46ba05956e2,45,50),(0x6a27c906412086ca,45,53),(0x3675f13b60757c20,45,54),(0x109bab49d85c2082,46,50),(0x13119e0b8dc2ebe1,46,53),(0x1082ff6138a9cc7b,47,51),(0x55227be13bafae,48,53),(0x22febd0c14c94015,49,49),(0x39a121a267d26e04,49,52),(0x313de0fb8cd6c57c,49,55),(0x5fac4b5fc612dcc,50,50),(0x872be28ff81b4a77,50,53),(0x1d002f0ae7ebd71c,51,53),(0x50f7e63f3a463a4,52,52),(0x120d092b14c27231,53,54),(0x1dd56d16d51617db,53,55),(0x339d0403f88ad1f,54,54),(0x1d155d21bb69fb5b,55,55),(0x3360e9ce1019af62,57,57)]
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
theorem conclusion : AffineWireTree.Solves t14466 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14466

namespace W113Vega13.C00.N14470
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14470
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14470.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1e272467ab43fc10bcf17a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x2313a3457e288813ffa4fe,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x3b486ea7833266dc82bbfc,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x5fd1051c892f651522ca60,0x120101010000,[.raw 2 0x37dddff 22 0x13902012a01290128012701261421141a461601af11]⟩,⟨2,0x25a04e2a7255a69c5aada4,0x110101020000,[.raw 2 0x35ddfff 20 0x13902012a012901280127012614215a1a01af0f]⟩,⟨2,0x2ac980755c9c6bb60f3016,0x110101021000,[.raw 2 0x35ddf7f 17 0x13902030405390535021d061a02150a0b]⟩,⟨2,0x168ca0db7a935afbbb9760,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020137020904]⟩,⟨2,0x1cbdd831a7177deec10c46,0x1001200111001,[.raw 2 0x1f7f57d 8 0x12f020134020704]⟩,⟨2,0x1a4589322e075f74fa478a,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1360132012b020908012d02]⟩,⟨2,0x3738728cc0a721dd501d1c,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0xf0484ec08eda96a37fecc,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013402]⟩,⟨2,0x14c0724a0617b226824fec,0x100102111000,[.raw 2 0x37df57f 8 0x13602012b020204]⟩,⟨2,0x5e54a6e08238d6b72adae,0x121101010000,[.raw 2 0x375ddff 27 0x139020904013801370136013501330232022d012b021602030415]⟩,⟨2,0x14044762e96e73b1ec056,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d0201360132012b020908]⟩,⟨2,0x12e1cac47f3451034d14e0,0x1001010120111,[.raw 2 0x1f777d5 17 0x5390535021d061a02150a0b0139020304]⟩,⟨2,0x4b8647fbfee12fb9081fe,0x1020010100111,[.raw 2 0x1ff77d5 16 0x132012d012b02220801390209020306]⟩,⟨2,0x8625f0ef2cef63942f09e,0x120100110100,[.raw 2 0x37df5df 12 0x1390222020206012b020304]⟩,⟨2,0x108633dbaf6d991ba0daf8,0x1010010200111,[.raw 2 0x1df7fd5 14 0x132012d012b0222080136020904]⟩,⟨2,0x10669a2ebae0bb5a7abe94,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013602]⟩,⟨2,0x4c2f9bafbd9810bebb2b0,0x110011020011,[.raw 2 0x35f5ff5 8 0x137020132020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14470.length) := [(0x343947264bd6c7a54d16a,0,40),(0x32e79fd62645212cb994a4,3,38),(0x1f5b64432c986d6568eb88,3,40),(0x3121a5e9ab8125c2dea87c,3,41),(0x1add698933fce5bf25621c,11,33),(0x37720c5fa0e75205f23d6c,13,14),(0x284fc02d719dc185c973d4,13,26),(0x5868c7b4159ebc8d769cf2,13,48),(0x26432120ab64a5d64f932c,14,14),(0x2e6f5504008fd795052578,14,26),(0x13af6fa61ce008dd3e9c28,14,53),(0x386e3b99938f6821502f44,16,31),(0x1ae1b6eeeb72b9a50262a,17,56),(0x6c03ce4efdc9628186ec04,18,26),(0x499d686543b7f70e34f1d8,18,48),(0x55bffeca12a3c6636b54e,18,55),(0x1121adfb07c8a31ef70c70,20,27),(0x1a22597da125b352a21248,20,54),(0x268505b88b3a27b3af1d74,21,43),(0x394840bd95731f613b35e0,21,53),(0x50101c1e60d9a84821244,22,22),(0x4898d3d9c22f31f73cefc,22,27),(0x9380abfc85477c8aadb48,22,31),(0x50354de6c13cb1a1cd2a4,22,39),(0x5260dc727f78eb0aea,22,40),(0x2964ab0315a8af30d8520a,22,43),(0x35fa1174164882a8200064,22,47),(0x8a90826b3fca01b30077fc,23,34),(0x3de34f90136bfd5c02132,23,54),(0x1611b396668f74af879084,24,24),(0x295545406a5eaab3db6584,24,25),(0x1dfb9b9e56fcf5aabd3340,24,27),(0x355dec6dda8c05d25c1008,24,30),(0x6b78b7230dcf658ac5bbe8,24,34),(0x47e5f9132e67e9f184e4fe,24,44),(0x6d91dac353c8c0db650012,24,54),(0x2337cb4aaa7263693821c4,25,25),(0x42e696357be644abe8bbf0,25,27),(0x64799b5f8a3eb01ada180,26,29),(0x1196f5e6d998f1c4a77cf7e,26,53),(0x1397b5ce893704c1ca01538,26,56),(0x2d97a78aef944b8c81bcdc,27,27),(0x3459c50b89b24eb4fabf5c,27,34),(0x695d81a3bd8f903648de6,28,43),(0x58a0e3e37f452de793e05a,28,47),(0x3ce6b8366e9a9adc3469ca,28,53),(0x27f78fb1333def39cfaae0,29,30),(0x2f97423c328fd70d61f94,29,31),(0x4df625976c57c1f3f51138,29,44),(0x6a59f375f850df2402cb8,30,31),(0x408e167f44bbdc92429cc,30,56),(0x348c4d64bc7a1eab55fe1a,30,57),(0x120f02c8fdf7562c5c87e4,31,31),(0xbc7af821a84c57da76e3a,31,55),(0x4636ea5c0908cdcf155dde,32,56),(0x782e074dc19842d615a98c,32,57),(0xa1321d42cb9a6024c4ac48,33,54),(0x7963ed360a492898f63f96,33,56),(0x182428af05bf18b30f21e4,34,42),(0x49c2c61c43ebb9166615b4,35,39),(0xebb6045088250912ac034,38,47),(0x1176771e30859e022ff044,38,53),(0x9bf5e345326bceea2cc10,38,54),(0x47f9a7cdb436be69700c5,38,57),(0x3906f1806ba46761a4d37,39,50),(0x133d1ffb76101fdf0aac6c,39,52),(0x788c56a8788560ad703c7,39,56),(0xc5c1cee9510a9dea19bfd,40,43),(0xbd18ae1b003adaf3946f8,40,47),(0x16aa8f88641658ccfd7a28,41,54),(0x22f7de73f075c05483cf9c,41,57),(0x8142321b8e1bca001dce70,48,56)]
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
theorem conclusion : AffineWireTree.Solves t14470 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14470

namespace W113Vega13.C00.N14471
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14471
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14471.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3945feabdd7c4e,0x110101010002,[.raw 2 0x35dddff 6 0x13302013902]⟩,⟨2,0x24654c17bdee1c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x17049f6a9efc80,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x744d39669470e,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013402]⟩,⟨2,0x11e07494468c3c,0x100101211000,[.raw 2 0x37ddd7f 23 0x1360205340533052b1422021a021802160215020e0f13]⟩,⟨2,0x139163a2263366,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x8011d517fd000,0x100102111000,[.raw 2 0x37df57f 8 0x13602012b020204]⟩,⟨2,0xa8ebe6d9afd74,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x6869fb6016ff2,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0xf358555033ce8,0x1001010101112,[.raw 2 0x1f77757 6 0x13902013302]⟩,⟨2,0x67e8699ac9934,0x1011010200111,[.raw 2 0x1d77fd5 23 0x5340533052b1422021a021802160215020e0f13013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14471.length) := [(0x921979c52fcf5c,3,14),(0x48262070b45254,3,15),(0x81b7ae125730b0,3,16),(0x7712b4495a611c,3,17),(0x475b5a7cd6f230,3,18),(0x926dff72a71c4c,3,26),(0x24d0e5d9a942a,9,42),(0x85058a55a4820,11,14),(0x465f8c2bd4d2dc,11,26),(0x68af724cd4c656,13,48),(0x1850c5e8ace79a,13,53),(0x19f9f5fe648b9e,13,54),(0xdff8afbb2bf9a,18,55),(0x142b8041719d44,20,24),(0xffad25ee999fc,20,29),(0x12c6a81f10c3b8,20,51),(0x1c5e814c4952bc,20,52),(0x2f35e17c19a614,22,22),(0x71fff6b343d44,22,27),(0xd57f14f13d6c,22,52),(0x2087613d89ac70,23,24),(0xa3bbb50803bc4,24,24),(0x1f856a567d8660,24,27),(0x232d54843f22fc,24,29),(0xac1aa25267c58,24,31),(0xb05adcf804497c,24,34),(0x3bcd9bcea5fb4a,24,54),(0x5c9a6b5c77ce78,24,56),(0x2cddb6e862fd0,25,55),(0x543ac359a4cada,26,48),(0xee722fe9fb840,26,53),(0x4933bf644bf708,26,56),(0x5857b2171ad7bc,27,35),(0x416c213882a95e,27,51),(0x202fc8a7d92da2,27,52),(0xd227b1fff9c34,29,29),(0x405177c86419b0,29,34),(0x2028bbe4320cd8,29,43),(0x3eb57fdc95570e,29,51),(0x82b847f45e07a,29,52),(0x71b968dd12c340,29,54),(0x7b04b4b0f2ae6,29,55),(0x20d633cfff0682,29,56),(0x12cb6092747924,31,32),(0x8e03ea644b2f22,31,55),(0x2ccb59e6f998f8,32,34),(0x57d742c31f394a,32,43),(0x1e73a45c15c484,32,47),(0x73887ee42c8e7c,32,53),(0xa66f5d7c226e48,32,54),(0x354d40afb43864,32,56),(0x1d04b056672370,32,57),(0x6dafb6229f5a6,33,53),(0x1908479e934c8c,33,56),(0xf8d8908b56eda,35,39),(0x6c15d23df06e14,35,43),(0x8ba11c1b4035ee,35,47),(0xc0b1fbc334da,39,45),(0x1cd93966e7109,39,51),(0x1ba3f347114e6,39,52),(0x273fa318188d1,40,51),(0xb0f7d8aba597cc,43,55),(0x2757a12954152a,45,56),(0xa6aee9f35c9abc,45,57),(0x2170b4998ec79c,46,54),(0x10f454763154f,46,57),(0xc7e509c399ee84,47,55),(0x9928276bf05fb,48,48),(0x1a115ca5687f18,48,56),(0x6df4049bfe7895,48,57),(0x790f1fea9e024,49,49),(0x2578ad79bccb1c,51,56),(0x76eb0c815317f0,52,52),(0x340230e5e3af2a,53,55),(0x747222b4b69839,55,56),(0x9a2a8d0668902c,55,57)]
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
theorem conclusion : AffineWireTree.Solves t14471 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14471

namespace W113Vega13.C00.N14472
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14472.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x20c00,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x51168,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020137020904]⟩,⟨2,0x235ea,0x1000100111200,[.raw 2 0x1fdf57f 8 0x132020138020104]⟩,⟨2,0x3e02f,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,15490,0x101101211000,[.raw 2 0x375dd7f 14 0x1360209040132012d012b022208]⟩,⟨2,56549,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013402]⟩,⟨2,37817,0x111011020011,[.raw 2 0x3575ff5 8 0x137020904013202]⟩,⟨2,24992,0x1011012000111,[.raw 2 0x1d77fd5 23 0x538053405320f2b0221021a02180215020e1413013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14472.length) := [(6832,0,0),(13301,0,1),(13432,0,2),(13284,0,3),(13208,0,4),(13371,0,5),(13355,0,6),(13281,0,7),(13238,0,8),(12960,0,9),(13070,0,10),(13168,0,11),(13252,0,12),(6159,1,1),(13186,1,2),(13293,1,3),(13688,1,4),(12731,1,5),(12732,1,6),(13999,1,7),(13380,1,8),(14042,1,9),(13615,1,10),(13977,1,11),(13466,1,12),(0x1cbbe0,1,34),(0x2e912,1,35),(80971,1,56),(6675,2,2),(13282,2,3),(13277,2,4),(13224,2,5),(13246,2,6),(13391,2,7),(13272,2,8),(13252,2,9),(13269,2,10),(13336,2,11),(13296,2,12),(6642,3,3),(13293,3,4),(13285,3,5),(13307,3,6),(13288,3,7),(13290,3,8),(13300,3,9),(13292,3,10),(13285,3,11),(13289,3,12),(0x19dcdf,3,13),(0x47902,3,18),(64536,3,19),(0x1cbb30,3,21),(0x306e6,3,25),(8945,3,26),(54553,3,28),(0x2b052,3,30),(0xb8b24,3,32),(14397,3,38),(76571,3,40),(0xab856,3,56),(6578,4,4),(13502,4,5),(13509,4,6),(12988,4,7),(13277,4,8),(13073,4,9),(13213,4,10),(13038,4,11),(13229,4,12),(0x1b1b28,4,34),(6487,5,5),(13000,5,6),(13682,5,7),(13332,5,8),(13677,5,9),(13445,5,10),(13674,5,11),(13373,5,12),(6478,6,6),(13666,6,7),(13334,6,8),(13649,6,9),(13436,6,10),(13648,6,11),(13373,6,12),(6425,7,7),(13197,7,8),(12813,7,9),(13096,7,10),(12801,7,11),(13215,7,12),(0x192a14,7,34),(6645,8,8),(13268,8,9),(13285,8,10),(13240,8,11),(13264,8,12),(6510,9,9),(13199,9,10),(12856,9,11),(13250,9,12),(6652,10,10),(13140,10,11),(13263,10,12),(6424,11,11),(13180,11,12),(0x15d807,11,54),(6652,12,12),(10349,20,24),(17612,21,34),(16280,22,46),(0x52bd0,22,47),(0xe4616,22,49),(0x7097f,22,53),(0x9dfa8,24,34),(0xac81e,24,43),(0x1b7f6,24,46),(0xaf4b1,24,47),(99907,24,51),(0x19865,24,52),(0x3b7d3,24,53),(0xc70f5,24,54),(0x23152,24,56),(0x79c5d,25,34),(0x18037c,26,34),(0x25a41,26,43),(0x19bd7,26,46),(0x2337c,26,47),(0x5c5bd,26,49),(0x17e2b2,29,34),(0x11a23f,29,43),(42966,29,46),(70272,29,47),(0x4d259,29,52),(0x18a35,29,53),(0x107f68,29,54),(0x1e9ad,29,56),(0x1d6e44,32,34),(46476,33,34),(0x3deef,33,54),(0x1c48bb,34,45),(0x25326d,34,55),(0xe2898,34,56),(0x63c2da,35,43),(0xb15ed,35,46),(0x28b07d,35,47),(0x20afa3,35,48),(0x102e87,35,49),(0x38837c,35,53),(0x1e6194,36,56),(0xe22b8,43,48),(0xc470f,43,50),(0x2e5098,43,55),(0xe70ff,43,56),(0xeaee3,46,55),(0x12f886,47,51),(72966,47,55),(0xefa6c,47,56),(0x15d202,49,54),(0x3c6a1,49,55),(0xf2c2b,50,50),(0x5d282,50,52),(0x81fb2,50,54),(0x20091,51,53),(94758,51,54),(0x15bc73,52,52),(0x4ec87,53,54),(0xb3c95,53,56),(0xb2e84,54,54),(0x16e555,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1d004,![0,1,1,0,2,-1,-1,-3,-4,-1,-1,3,4]),(296,![6,-40,-3,0,15,-22,-22,28,3,26,10,26,6]),(119,![40,-14,14,0,-4,-1,-1,7,-4,-25,-18,-2,-5])]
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
theorem conclusion : AffineWireTree.Solves t14472 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14472

namespace W113Vega13.C00.N14473
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14473
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14473.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x13d996410fc,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x533fb49702,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x9ae4826c00,0x110201010001,[.raw 2 0x35fddfd 10 0x1330201370207020106]⟩,⟨2,0x1b8fe3442a,0x1001210101110,[.raw 2 0x1f77757 10 0x1370207020106013302]⟩,⟨2,0x9ce42598b0,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x4a5fc21b2a,0x1001210101100,[.raw 2 0x1f7775f 10 0x1370207040133020104]⟩,⟨2,0x3cd4c149f4,0x110201010011,[.raw 2 0x35fddf5 10 0x1330201040137020704]⟩,⟨2,0xf9603878c,0x101101211000,[.raw 2 0x375dd7f 14 0x1360209040132012d012b022208]⟩,⟨2,0xf9603878c,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14473.length) := [(0x83a174006a6,1,49),(0x535cfec935c,1,52),(0x3a73479fb60,3,14),(0x1fb2a14d1c0,3,15),(0xb8e3ba6da4,3,16),(0x10056ce93c8,3,21),(0x3cb446d7398,3,25),(0x24992b96864,3,26),(0x4997f75076,3,38),(0x6583991d84,3,40),(0x4b17f380966,3,46),(0x1134815535e,4,43),(0x4b8b6b041c2,4,54),(0x5dc9e5a686c,7,24),(0x49909522c08,7,29),(0x2fbf950c3a8,10,55),(0x258a4be153c,11,22),(0x4be53406f6c,11,35),(0x38bcf9b1fc8,11,45),(0x763423371c2,11,48),(0xa8635bb44,13,26),(0x286724772f0,13,35),(0x17b61ebe1f4,13,43),(0x29edf02140,13,45),(0x2b732c5292,13,48),(0x9715bfff48,13,53),(0x596e13a50c,14,45),(0x1675d18c34,15,55),(0x139ab2d5010,18,35),(0x41df5ae1d4,19,35),(0x9bdc234b78,22,34),(0x25ecfbb2c2e,22,45),(0x1f0ca7ce8ce,22,55),(0x9d89d6f54,24,24),(0x2b70138c6b4,24,34),(0x443e168c4d6,24,43),(0x67d89b8ca6,24,47),(0xe78c47d1e,24,51),(0x24c84a91604,24,53),(0x23898c9852e,24,54),(0x28296900a9a,24,55),(0x2a3284b858,25,29),(0x839b9cb818,25,35),(0x5c78110318,26,26),(0x5631dc3b010,26,34),(0x1343aa35ec0,26,46),(0x3245162412,26,51),(0x22b5d0d5b58,26,54),(0xa60a532a54,29,34),(0x2a018be3330,29,35),(0x85630113c6,29,43),(0x1148d1c8fde,29,54),(0x187d42438d2,29,55),(0xcd61e98d64,31,32),(0x1552b0ab3ac,31,35),(0x11b7040c234,31,45),(0x7f67508ebc,31,51),(0x7e416fba6b0,32,34),(0x259270532f0,32,43),(0xcabc5791e4,32,53),(0x36bd9a956a8,32,54),(0x1063b3dc740,32,55),(0xbe307889c8,34,52),(0x1a3082929dbc,35,43),(0x18a78925528,35,47),(0xa3863660616,35,53),(0x11de78a047,38,55),(0x27af650a,39,49),(0x194647078e,40,45),(0x121eb68633a,43,49),(0x2c498a1e582,45,47),(0xca3edb7776,45,51),(0x223dfd8077f,45,53),(0xc2d32c1e56,46,53),(0x682638a6056,47,51),(0x5f183c44e4,49,54),(0xa3161897e6,50,54),(0x296d77e47c4,51,51),(0xbcc40d3b90,52,52),(0xc2d32c1e56,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t14473 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14473

namespace W113Vega13.C00.N14477
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14477
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14477.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x97644b176ebc87b2fb0dce,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x1362c9fb6b73c5f6abb13a,0x1000100111200,[.raw 2 0x1fdf57f 10 0x132020137012d012b06]⟩,⟨2,0x692df0ae2e6dd0b77575a6,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x4cd012d986ec22e528fd3c,0x120101010001,[.raw 2 0x37dddfd 30 0x1330241381e351e341e322330232b01277823181824160c140a0d019619]⟩,⟨2,0x80e5469edac19c4955f000,0x110101020001,[.raw 2 0x35ddffd 29 0x1330241381e351e341e322330052b01273c23241a0c1918180a0d7819]⟩,⟨2,0x539c588d2cc36ee4e1dde,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x4ecf9b236ae98ef13cf76,0x111011000211,[.raw 2 0x3575ff5 10 0x137012d012b06013202]⟩,⟨2,0x46496f08e497d3df13b488,0x110011000211,[.raw 2 0x35f5ff5 23 0x12d02053705350a340a3205300a2f06180216020e1913]⟩,⟨2,0x4f5acee152e0354b097ff0,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x1cee727602b1daa56208cc,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1380130012f06012d02]⟩,⟨2,0xe6e18fd04aa81f3916bd8,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013402]⟩,⟨2,0x202904ac4f3b92d4c68eb4,0x2101100111000,[.raw 2 0x375f57f 14 0x1380130012f060132012d012b06]⟩,⟨2,0x61c456c17c270c513ce2f6,0x210110001110,[.raw 2 0x3dd7f57 10 0x138020130012f012d06]⟩,⟨2,0x173d95ffa63b9c433ce244,0x120110001110,[.raw 2 0x37d7f57 27 0x1380205350534143305320a30052f0a2b14230418041602151417]⟩,⟨2,0x1908033401ba0cf7f8350a,0x1021010101110,[.raw 2 0x1f77757 30 0x41381e351e341e322330232b01277823181824160c140a0d019619013302]⟩,⟨2,0x237f772a1342dbc80002e2,0x1001001110021,[.raw 2 0x1f7d5fd 21 0x536053405320530052f021d061902160f11013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14477.length) := [(0x31c513f7cf4bf35e281e7c,13,25),(0x4c32bd538306fddbb9c9d4,13,26),(0x313216f529c81cf3050228,13,48),(0x18e7e6fbc57edcd51ae8816,13,54),(0x601ebca97b28bcdcb077c4,14,14),(0x16688c408be22188b6ebf68,14,34),(0x1932402927c8e0e5b97b0,15,34),(0xe0768e1ec6242a1fabcdd0,16,54),(0xa9c685db53bc3a695c08c0,17,34),(0xb70a9994637cb4512ce536,17,48),(0x51cd6ccfa1e9489ef1e794,18,22),(0x86e773b7d802ad3db579bc,18,48),(0x7dbd8ffc2079a0b1c42526,18,54),(0xe2375717b13aae6381d8e2,19,48),(0xea6d2a185641ddba2d2d80,19,50),(0xb2dabcff4bc8fc3d26ab5e,20,48),(0x1411d95b9fc765f6d70514,22,45),(0xc4fee5910a6e0f6d59ec0c,23,35),(0x3b5479e2688b3a02c8fe44,23,56),(0x55b25cf72258a19a3d3da,24,39),(0xb53055890720ce661c0ca,24,40),(0x44693ae3ec7ddfb1bb394,24,42),(0x16785c97079c86fd1363ab6,24,56),(0x1bc0b9d99ebc3286709968,25,25),(0x1f2005e1166c330a3c7072,25,45),(0xac169063493a1e37b317a,25,46),(0x481c9ef5e273a6d5963f4a,25,52),(0xecb6ebcd6e759f1b138ea8,25,53),(0x56c0bd2ecfd54c47b1123c,25,56),(0x1f8ed2025c03375cec57f28,26,34),(0x6dcb745c2f4cc4d4755cb4,26,48),(0xffe5d1b8e0ba2b806754,26,56),(0x95a333a01f6dd27be855f2,28,51),(0x823dafc695e39788c1816,28,52),(0x9d9f3646d5d31de279eec,29,29),(0xea6d2a185641ddba2d2d80,29,48),(0xdac260d842ff2560a6950c,29,52),(0x22e799f736d7b93a7b3660,30,43),(0x3ee82c9ca125a1f0a31a62,30,52),(0xc99201493e47072dcbd8,30,53),(0x9118a066c8bf6adb76ca8a,31,50),(0x113d47cc33a4ab1eb87e1d2,31,53),(0x224ea5c17be004fa2401cc8,33,34),(0xf64f2333d7020f4318b92e,33,48),(0xe8fa64d2c1c95cfbb045e2,33,51),(0xd96cc79cb33c209bafbce2,33,54),(0x140740ef5e28372a6d672fa,33,56),(0x133883200132655893538e,34,38),(0x5133e070fe130f326f3b36,34,42),(0x3175b70e1b0e804df0d24c,35,39),(0x256bebd534267202dd0cb8,35,40),(0x38681f50bfaab780cb2d36,35,42),(0x27f283f2c09df0ca0c8b18,36,38),(0xa62a79dfe5259161adf5c,38,43),(0x3d7211999adaee9aaafa1f,38,47),(0x2a60d7e30f5facb50d3f3d,38,56),(0xbd985969f62b6931a3e23,39,48),(0xb442d0e166b2bafe4ac73,39,51),(0x240c63c54a0b5a2a6e5f13,39,52),(0x21f3126b8c413c3a31dbd,39,53),(0x11a58e12179e7d4f4db76,40,40),(0x1bc8ac0ab62f2edd37f24e,40,43),(0xea60a0dee7a63c0d18874,40,50),(0x100c65cd5c8118db1a7914,40,51),(0x105952e2e0aa4a94dafc0b,40,53),(0xe3b2b0054c51d6a9426c0,40,54),(0xe99946646ae3c9c40758e,41,48),(0x163ce28a27419847a838e4,41,50),(0x20f67e30e38823ca06ceab,41,51),(0xd29e9402f4ebd27563af7,41,53),(0x8ae51c2d21af02fa51cf2,41,56),(0x1b042d79067120f430e100,42,43),(0x1b75e5e60395c9fff75fbb,42,53),(0x354ee10c61663afe81a4b2,42,56),(0x10b3b62b6a7716b8da5968d,47,55),(0x120264c15c8d754c7bd8bf1,54,54)]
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
theorem conclusion : AffineWireTree.Solves t14477 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14477

namespace W113Vega13.C00.N14479
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14479
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14479.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x135c0a8d,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xcbb89d,0x1000200111100,[.raw 2 0x1fff55f 14 0x1320201390134012b022202070a]⟩,⟨2,0x27aa52f,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x5c00318,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x20103b6,0x1001012111001,[.raw 2 0x1f7757d 10 0x1380207020306013402]⟩,⟨2,0x4af0f15,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013402]⟩,⟨2,0x2d020c8,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x5b0e253,0x110102000110,[.raw 2 0x35dffd7 10 0x1340201380207020306]⟩,⟨2,0x5ed4137,0x110102001110,[.raw 2 0x35dff57 8 0x131020138020704]⟩,⟨2,0x52a307b,0x101101011002,[.raw 2 0x375dd7f 12 0x139020132012d012b022208]⟩,⟨2,0x18e49bf,0x101201011001,[.raw 2 0x377dd7d 14 0x1390201340132012b022202070a]⟩,⟨2,0x3618d37,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x1380201310222020706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14479.length) := [(0x27499,0,0),(0x4e93a,0,1),(0x4e964,0,2),(0x4e949,0,3),(0x4e946,0,4),(0x4e93f,0,5),(0x4e97a,0,6),(0x4e967,0,7),(0x4e95b,0,8),(0x4e971,0,9),(0x4e950,0,10),(0x4e963,0,11),(0x4e963,0,12),(0x274de,1,1),(0x4e92e,1,2),(0x4eb0b,1,3),(0x4e98c,1,4),(0x4e9ae,1,5),(0x4e906,1,6),(0x4e7ef,1,7),(0x4e8a8,1,8),(0x4ea3d,1,9),(0x4e988,1,10),(0x4e843,1,11),(0x4e957,1,12),(0x274ed,2,2),(0x4e8ac,2,3),(0x4e96a,2,4),(0x4e989,2,5),(0x4e8fb,2,6),(0x4e9ef,2,7),(0x4e98f,2,8),(0x4e8c2,2,9),(0x4e88c,2,10),(0x4e93f,2,11),(0x4e949,2,12),(0x27687,3,3),(0x4e9e1,3,4),(0x4e8fb,3,5),(0x4e932,3,6),(0x7e34422e,3,7),(0x4e6f9,3,8),(0x4ebad,3,9),(0x4eac5,3,10),(0x4e6f6,3,11),(0x4e8ea,3,12),(0x44a85b3d,3,13),(0x8cb820a5,3,46),(0x274b0,4,4),(0x4e934,4,5),(0x4e943,4,6),(0x4e8e3,4,7),(0x4e8f2,4,8),(0x4e9b4,4,9),(0x4e97e,4,10),(0x4e8e5,4,11),(0x4e931,4,12),(0x27487,5,5),(0x4e94c,5,6),(0x4e935,5,7),(0x4e93b,5,8),(0x4e915,5,9),(0x4e944,5,10),(0x4e95a,5,11),(0x4e91f,5,12),(0x274d2,6,6),(0x4e976,6,7),(0x4e95d,6,8),(0x4e96f,6,9),(0x4e984,6,10),(0x4e9a1,6,11),(0x4e95f,6,12),(0x276ce,7,7),(0x4eb9d,7,8),(0x4e6a1,7,9),(0x4e7e5,7,10),(0x4ebd4,7,11),(0x4e962,7,12),(0x20c5f5fe7,7,34),(0x2a0ee9ff,7,35),(0x51c07f53,7,46),(0x4881a607,7,51),(0x10a377c2,7,54),(0x27543,8,8),(0x4e7e2,8,9),(0x4e892,8,10),(0x4eaa8,8,11),(0x4e984,8,12),(0x27566,9,9),(0x4ea41,9,10),(0x4e7f4,9,11),(0x4e91d,9,12),(0x27514,10,10),(0x4e8c3,10,11),(0x4e957,10,12),(0x27578,11,11),(0x4e97e,11,12),(0x3edc613,11,35),(0xf24178b5,11,54),(0x27491,12,12),(0xde67d,13,40),(0x3d27e89,13,46),(0x107bd5b8,13,48),(0xc1301e4,15,34),(0x3fa7359b,16,35),(0xdf8e6cf,16,51),(0x276d38f2,24,34),(0x48c409b3,24,36),(0x195a0a9,24,39),(0x3690dd0a,24,43),(0x5e729b9,24,48),(0x197534c,24,53),(0x45b4e6c1,24,57),(0x1aa247,25,40),(0x4d5828c,25,46),(0x183c00e5,25,48),(0x77417621,26,34),(0x204e0b,26,40),(0x25a45901,26,43),(0x2f0884e,26,48),(0xfb8a132,29,35),(0x6088f0b,29,51),(0x2d418c7,31,57),(0x18e6319f,32,34),(0x45a2952,34,38),(0x20f4927,34,40),(0x891a51e0,34,45),(0xc9762ce7,34,48),(0xa9ae8e26,34,50),(0xaef14f52,34,51),(0x8e79d0f5,34,53),(0x1179692,35,39),(0xa8de8563,35,43),(0x31aa8b8e,35,48),(0xc166e312,35,52),(0xd06bb0f8,35,57),(0xad041d0a,36,51),(0x59c61b37,36,53),(0x4ae124ce,36,55),(0x6efcec,39,45),(0x5049bf,39,53),(0xa4fffb82,43,45),(0x58a570a3,43,48),(0x98ace461,43,51),(0x3c2780f8,43,53),(0x44d9f65,43,54),(0x1c27e946,44,57),(0x29c12300,45,57),(0xa492a2c,46,46),(0x94ebfc,46,51),(0xbff109,46,53),(0x44cb4901,48,51),(0x1336c67a,48,53),(0x26629c1f,50,57),(0x185f6832,51,52),(0x57b08579,51,57),(0x36006091,52,52),(0x179ee7fb,52,53),(0xa6cf89a,52,54),(0x38600b77,52,55),(0x14ac956b,53,53),(0x2e9e45a0,53,57),(66676,54,57),(0x9e608ad,56,57),(0x1a669f39,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x27e05cd,![1,2,1,1,2,-2,-2,-1,-2,-2,-2,3,4]),(0x27632a6,![2,-3,4,-1,-4,-2,-2,-3,1,2,0,-1,2]),(0x18def8,![33,4,-30,-14,-7,2,2,26,-29,40,2,7,9]),(0x1cffc,![0,13,-7,38,6,-1,-1,-40,-21,23,14,-22,-2])]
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
theorem conclusion : AffineWireTree.Solves t14479 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14479

namespace W113Vega13.C00.N14483
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14483
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14483.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3fd59,0x1000100111200,[.raw 2 0x1fdf57f 10 0x132020137012d012b06]⟩,⟨2,0x1ed9b,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,16014,0x110101020001,[.raw 2 0x35ddffd 12 0x13302013c01390137020308]⟩,⟨2,0x363b4,0x120101010001,[.raw 2 0x37dddfd 27 0x13302143a28390f3719350227142314220a180816060d46035a17]⟩,⟨2,0x1a7df,0x110112000110,[.raw 2 0x35d7fd7 10 0x1340207040138020304]⟩,⟨2,30794,0x110112001110,[.raw 2 0x35d7f57 8 0x131020704013802]⟩,⟨2,21608,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,58485,0x1001010110021,[.raw 2 0x1f775fd 8 0x13c022204013102]⟩,⟨2,3273,0x1001012110001,[.raw 2 0x1f775fd 8 0x138020704013102]⟩,⟨2,25922,0x1001011010021,[.raw 2 0x1f75dfd 8 0x13c020131022204]⟩,⟨2,14479,0x1001011020011,[.raw 2 0x1f75ff5 12 0x13c02013901370133020308]⟩,⟨2,38610,0x1001001211001,[.raw 2 0x1f7dd7d 12 0x13802030401340222020706]⟩,⟨2,31081,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,41262,0x1001010121110,[.raw 2 0x1f77757 12 0x13c01390137020308013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14483.length) := [(2548,0,0),(5423,0,1),(5848,0,2),(4930,0,3),(4590,0,4),(5409,0,5),(5258,0,6),(5269,0,7),(5103,0,8),(6398,0,9),(5251,0,10),(5100,0,11),(4848,0,12),(2226,1,1),(4785,1,2),(5561,1,3),(5751,1,4),(5416,1,5),(5345,1,6),(5004,1,7),(6160,1,8),(5155,1,9),(5614,1,10),(5219,1,11),(4513,1,12),(1863,2,2),(5679,2,3),(5533,2,4),(5514,2,5),(5489,2,6),(5487,2,7),(5500,2,8),(4787,2,9),(6445,2,10),(5185,2,11),(5280,2,12),(2423,3,3),(4736,3,4),(5421,3,5),(5448,3,6),(5142,3,7),(5046,3,8),(5654,3,9),(5350,3,10),(4886,3,11),(5145,3,12),(0x3044a,3,22),(0x54653,3,24),(26751,3,26),(2555,3,38),(0x989ad,3,46),(0x4c2e2,3,50),(0xc752c,3,55),(36517,3,58),(2155,4,4),(5548,4,5),(5600,4,6),(5716,4,7),(5057,4,8),(6450,4,9),(5463,4,10),(4693,4,11),(4885,4,12),(0x126ff7,4,48),(2573,5,5),(5148,5,6),(5298,5,7),(5122,5,8),(4810,5,9),(4934,5,10),(5527,5,11),(5615,5,12),(2592,6,6),(5325,6,7),(5314,6,8),(4848,6,9),(4921,6,10),(5542,6,11),(5574,6,12),(2298,7,7),(5691,7,8),(4930,7,9),(5116,7,10),(5022,7,11),(4825,7,12),(16680,7,39),(0xe9e4f,7,43),(0x190700,7,47),(2203,8,8),(5001,8,9),(5016,8,10),(5199,8,11),(6378,8,12),(1918,9,9),(5087,9,10),(5651,9,11),(6347,9,12),(2132,10,10),(5911,10,11),(5749,10,12),(2442,11,11),(5077,11,12),(0x75703,11,24),(0x11bce7,11,34),(0x46b86d,11,35),(0x935c4,11,50),(0xac57e,11,53),(49836,11,54),(0x6f813,11,57),(0x249c47,11,59),(1827,12,12),(0x39ed4,15,34),(0x2b478,16,34),(0x453ed,17,34),(0x46854,18,46),(0x1a63c,18,53),(0x54cc6,23,34),(3239,24,29),(0x797ec,24,34),(0x103e08,24,36),(93245,24,48),(0x20fe0,25,48),(0x28763,29,48),(49671,31,34),(0x4b88c,31,46),(0x212d76,34,36),(8109,34,40),(82298,34,44),(0x715c6,34,46),(0xe666c,34,48),(0x3ce0f,34,60),(50556,35,39),(0x140154,35,43),(0x299004,35,47),(0xa6588,35,60),(0x3fe13,36,48),(74571,36,51),(0x30d90f,36,53),(0x3b31c8,36,55),(9918,39,57),(8572,40,49),(16193,40,52),(0x71aca,46,48),(0x47dbf,46,54),(0x11193d,47,48),(0x161ab7,47,53),(0xaf52d,47,55),(0x4ba3c,47,57),(0x5d531,48,50),(0xb3ef8,48,51),(0x5a0ac,48,53),(0x8acd3,48,55),(0x9f04d,48,60),(53293,51,51),(0x2b091,54,57),(0x1fa55,54,58),(0x90e61,54,60),(0x33920,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(463,![21,16,8,11,32,-14,-14,-1,-20,-40,-30,16,35]),(64,![20,-34,-40,33,27,-6,-6,16,37,-6,15,27,-13]),(366,![14,8,-4,0,40,1,-1,-10,-6,-38,-24,-24,-1]),(11863,![1,-4,-1,0,0,0,-1,-3,3,-4,3,3,1]),(1665,![40,0,-8,0,0,-2,-15,-1,-25,12,6,4,14]),(391,![16,-16,-5,0,30,-28,-10,-5,37,40,-18,2,-24]),(1404,![20,-17,-29,0,32,2,1,-21,10,-40,12,-19,0]),(31,![12,21,-40,0,-23,10,10,23,-36,1,38,-5,25]),(1509,![2,5,-2,0,-6,-5,-5,21,-17,-13,1,-1,40]),(2755,![4,-15,-20,0,40,-8,-8,4,28,-24,-13,-17,7])]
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
theorem conclusion : AffineWireTree.Solves t14483 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14483

namespace W113Vega13.C00.N14484
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14484
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14484.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1df5dc964f4a8873efb60,0x1000100111200,[.raw 2 0x1fdf57f 10 0x132020137012d012b06]⟩,⟨2,0x33f12a9e360053f8efe4a,0x110102000110,[.raw 2 0x35dffd7 10 0x1340201380207020306]⟩,⟨2,0x1c08141e057480dd9f2b2,0x110112000110,[.raw 2 0x35d7fd7 10 0x1340207040138020304]⟩,⟨2,0x6b29dda3afb3e7e2c00e,0x110102001110,[.raw 2 0x35dff57 8 0x131020138020704]⟩,⟨2,0xc1b3299c2bf974cf0b44,0x110112001110,[.raw 2 0x35d7f57 8 0x131020704013802]⟩,⟨2,0x1bafd85e91e8f8afe6814,0x110110201100,[.raw 2 0x35d7f5f 23 0x13c0207040a3b053505320530052f0619021402131411]⟩,⟨2,0x25c7fe767364e2386f606,0x1001100111200,[.raw 2 0x1f5f57f 30 0x3c3a19383c37233514346e320a302d2f0227061d1c180a1101d719012d02]⟩,⟨2,0x74497b4304743990baaa,0x1001110110200,[.raw 2 0x1f575ff 29 0x233a0a340a330a30052d192c01290a241422021b041924185019013602]⟩,⟨2,0xd44afddc552920f88afc,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x936b19496ef7878618d6,0x120110101100,[.raw 2 0x37d775f 31 0x13c0207040a3b0f3a0a390a381e3528320a30052e1e2b0a1d0213080d4619]⟩,⟨2,0x5036ebddfa6e27d2acdd0,0x120101010001,[.raw 2 0x37dddfd 29 0x133020f3c143a19391935022714231422061a0a180216060d28034b19]⟩,⟨2,0xfc446e15a8d89d86b106,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013402]⟩,⟨2,0x78cff8410fa765a2240,0x110110200110,[.raw 2 0x35d7fd7 12 0x13402220207060138020304]⟩,⟨2,0x8d66298c178386c146de,0x110110201110,[.raw 2 0x35d7f57 10 0x13c0207020106013802]⟩,⟨2,0xb5f2ace4f01b237c3bfe,0x1120110100100,[.raw 2 0x17d77df 14 0x13c013a0130022402070a013502]⟩,⟨2,0xd185ff4544e5d560300c,0x1021011010011,[.raw 2 0x1f75df5 29 0x50396935503301d22b012934212a1954180a150a0f540d03a417013c02]⟩,⟨2,0x31c62c6d68318d5a9f96,0x1021001010011,[.raw 2 0x1f7ddf5 31 0xa3b0f3a0a390a381e3528320a30052e1e2b0a1d0213080d4619013c020704]⟩,⟨2,0x29c5f347c5f17b6023ee,0x21001011011,[.raw 2 0x3f7dd75 14 0x13502013c013a0130022402070a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14484.length) := [(0x4f08da74e9ef743b62450,3,13),(0x1a559d555bdee0b1c7e78,3,15),(0x1822c5f59abeb7a58ab5e,3,40),(0x1b05f3547944e79b7fe5c,7,39),(0xd531a6e12eebf857b97c,7,40),(0x1059ef4e1dbffb12d72ed0,11,15),(0xbc8a1d393119d9a9d00c8,11,26),(0x78a0d8f7215f9173af4d2,11,46),(0x110ec7ff8002ab8a5b673e,11,50),(0x32ae078735feda739a0f0,11,53),(0x3c6b0d3f20e8dc462187b4,11,54),(0x8c1e9b3aa697eb65d9a3e,11,58),(0x2dddbb596a46ce83af762,13,47),(0x44d455698861510e6b708,14,58),(0x3d75876d5aceffe8cf652,15,47),(0x41a26991e0a2c7a0eba18,16,24),(0x22723e548eb7e8310b1a8,16,54),(0x110add6bd6d852808796,16,58),(0xd63e0f7bf2f890348ce7e,16,59),(0x189ff20f6073e1333b040,16,60),(0xf7afb24c90541e916a54,18,24),(0x3a68614ccec508dcedd36,18,53),(0x527ada9e2d2227c3739f8,19,48),(0x228df036843fba2cbfc62,19,59),(0x2e155f4a55c521d180d2c,22,34),(0x227c9e77f9d34728238ac,24,24),(0x7f369a17970d54b453aa4,24,29),(0x24ed271004e23d6742d04,24,36),(0x14ab797cc1934ae32ec,24,39),(0x5f0507fd248c0ead69a,24,40),(0x2990e9692dc1e2c48921c,24,44),(0x141b7b2b3e93babdadd2a,24,46),(0x6bba1b6ee1ccbfd1692cc,24,60),(0x5cac7def2627f679cb04,25,25),(0x2120dbbc3a770926887d8,26,36),(0x18788c7b8232d9031b6e6,26,47),(0x8b5dbb711c97321220f04,27,60),(0x62cd35ab697afa0b52da,29,44),(0x2f0ebbdda8e194d2df764,29,45),(0x8f2d9091bd4bd8a1a68ee,29,48),(0x63db4ee5e24ec456af86a,29,51),(0x3b375a390ba32b73ebcdc,29,53),(0x291fa286eb4b1b65e3ae8,29,54),(0x188076fb09c9b256c91b2,29,55),(0x368c324b7acbcf4d9f378,29,59),(0x59839472238ea6dcee692,31,53),(0x4c639525946ccbf49e792,31,57),(0x4354dda1c99eaf1363136,31,59),(0x3538e75515ca41cbab74c,31,60),(0x170e2e0552c125c9e05adc,32,36),(0x12147e027ecd6d2b1751c,34,40),(0x174801f127cb50cf5e26c,35,39),(0x14e4c28bf4708b06bad946,35,47),(0xeb6f377caf683358f9f08,36,53),(0x336c0c167c588ffdeeb,39,39),(0x97246b8908cb93c69afe,39,43),(0x51208b9bc1e989930413,39,45),(0x3112a3f9b5049ef5a98b,39,48),(0x478cbda99652bbeff82d,39,53),(0x15af44eaea99de3212fa,39,57),(0x293f33e6cd73ca3dca64,39,58),(0xd317cca4ffc7c81887a5,39,60),(0x65fbc2c07da3012ef9823,46,46),(0x3688a87d0a864d4a3dcf9,46,55),(0xc4abadc7343868821094a,47,48),(0x920f83b8b8a91c2c080b,47,51),(0x8169b0669d6ff9ebdeae0,47,53),(0xddc9b358e58da56011c38,47,55),(0x23c1339b9d41176927efd,50,50),(0x90e5d0a80bdc7452b2892,51,51),(0x2034cbd02ee58c60e3d360,52,55),(0x714387ae618efb5113ae7,52,59),(0x23382215826295ac6b5b2,58,58),(0x3f011c042b7912cd81f6c,60,60)]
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
theorem conclusion : AffineWireTree.Solves t14484 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14484

namespace W113Vega13.C00.N14485
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14485
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14485.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x10a40d84,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x29f396,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013402]⟩,⟨2,0x3d57757,0x110112000110,[.raw 2 0x35d7fd7 10 0x1340207040138020304]⟩,⟨2,0x655b3f7,0x110112001110,[.raw 2 0x35d7f57 8 0x131020704013802]⟩,⟨2,0xb9ebca0,0x120101010001,[.raw 2 0x37dddfd 27 0x133020a3b143a3239193719350227142306180c16060d46036417]⟩,⟨2,0x25f2896,0x1001012111001,[.raw 2 0x1f7757d 10 0x1380207020306013402]⟩,⟨2,0x33354cf,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x9d17a7,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x560e736,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13b0138013106012d02]⟩,⟨2,0x1215d07,0x1001012110001,[.raw 2 0x1f775fd 8 0x138020704013102]⟩,⟨2,0x21f5bf7,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13b0138013406012d020304]⟩,⟨2,0x201dcac,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x11cb0a5,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x138020131020704]⟩,⟨2,0x3131e68,0x1021010101110,[.raw 2 0x1f77757 27 0xa3b143a3239193719350227142306180c16060d46036417013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14485.length) := [(0x5b404,0,0),(0xb67d2,0,1),(0xb670d,0,2),(0xb68a9,0,3),(0xb6c08,0,4),(0xb6927,0,5),(0xb6908,0,6),(0xb6623,0,7),(0xb6b46,0,8),(0xb64b0,0,9),(0xb683b,0,10),(0xb6834,0,11),(0xb6690,0,12),(0x5b3e2,1,1),(0xb694b,1,2),(0xb68a7,1,3),(0xb66fe,1,4),(0xb68aa,1,5),(0xb68aa,1,6),(0xb6945,1,7),(0xb6967,1,8),(0xb697e,1,9),(0xb690d,1,10),(0xb697e,1,11),(0xb682a,1,12),(0x2395267,1,35),(0x5b3b2,2,2),(0xb68a4,2,3),(0xb69b5,2,4),(0xb69ae,2,5),(0xb69d7,2,6),(0xb673c,2,7),(0xb6a05,2,8),(0xb672b,2,9),(0xb6940,2,10),(0xb6749,2,11),(0xb65a9,2,12),(0x5b450,3,3),(0xb68a7,3,4),(0xb687e,3,5),(0xb6895,3,6),(0xb68a8,3,7),(0xb6891,3,8),(0xb6877,3,9),(0xb68b2,3,10),(0xb68a9,3,11),(0xb6881,3,12),(0x48ad2c38,3,15),(0x3b7f40b9,3,46),(0x60086fb1,3,47),(0x370c12b3,3,58),(0x5b404,4,4),(0xb66f7,4,5),(0xb66aa,4,6),(0xb6a75,4,7),(0xb660e,4,8),(0xb68d0,4,9),(0xb676f,4,10),(0xb6abe,4,11),(0xb6e28,4,12),(0x5b3d7,5,5),(0xb67e4,5,6),(0xb69e0,5,7),(0xb678d,5,8),(0xb6abe,5,9),(0xb68cb,5,10),(0xb6969,5,11),(0xb6a1b,5,12),(0x5b3e5,6,6),(0xb6a43,6,7),(0xb674d,6,8),(0xb6b16,6,9),(0xb688a,6,10),(0xb693f,6,11),(0xb6a60,6,12),(0x5b319,7,7),(0xb6b81,7,8),(0xb6673,7,9),(0xb6940,7,10),(0xb671d,7,11),(0xb63cf,7,12),(0x55d26ef4,7,34),(0x5b1bd,8,8),(0xb6bf9,8,9),(0xb67e3,8,10),(0xb690d,8,11),(0xb6dba,8,12),(0x5b482,9,9),(0xb6a2b,9,10),(0xb6696,9,11),(0xb61e6,9,12),(0xca6b0870,9,34),(0x66fc39d6,9,54),(0x5b437,10,10),(0xb6875,10,11),(0xb68f5,10,12),(0x5b385,11,11),(0xb6740,11,12),(0x146707653,11,35),(0x13b2639,11,40),(0x37ba0f45,11,50),(0x23d2a3b5,11,57),(0x5b174,12,12),(0x6ccb75,13,54),(0x62f44e9,14,54),(0x6b414df,15,59),(0x9217f27,16,48),(0x68c7e05,16,54),(0x1557c960,18,53),(0xc3ce6ce,22,48),(0xc6903c6,22,54),(0x27ba310,22,59),(0x163f053f,23,59),(0x4680e37e,24,34),(0x4ec87f,24,39),(0x2efa13b,24,49),(0xd246ef4,24,52),(0x57d6d8f,25,46),(0x2f598ae,25,53),(0x23dd167,25,57),(0x265e431,26,34),(0x7728097,26,48),(0x85156b9,26,59),(0x3678551,28,59),(0x163e68a5,29,48),(0xc0451b3,29,51),(0x982e8b0,29,55),(0x52656f9,31,46),(0x2e63313,32,59),(0x989be95a,34,35),(0x4a4b883c,34,48),(0x2a7f6541,34,53),(0x211c5fc3,34,55),(0x2a139981,34,56),(0x72f57536,34,58),(0x1090dd10f,35,36),(0x32d1a74,35,39),(0x4bcc8fbb,35,43),(0x5c608e5b,35,47),(0x2b4ecdb5,35,49),(0x88eef8a1,36,51),(0x71859703,36,53),(0x17ac34e20,36,55),(0x8763ae5b,36,57),(0x1a68fe6,39,45),(0xc3941c,39,57),(0x27e08413,43,57),(0x3a4c051,46,48),(0x4438c192,47,48),(0xb1b41e0,47,53),(0x29f1ea5f,47,57),(0x5598ad8d,48,48),(0x2ed40ae8,48,50),(0x1a881ae5,48,53),(0x4ac5614,48,54),(0x816d9dd,48,55),(0x1c16150f,48,58),(0x131dbd9b,49,55),(0x35a4b92d,50,59),(0x48a0912,53,59),(0x1a4c68ae,54,55),(0x816eab7,54,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1afeb,![18,-2,21,0,-24,-19,-19,27,-24,31,-3,16,40]),(0x21336d,![20,-4,-7,0,33,-7,-9,-12,-2,-40,-12,3,19]),(0x8eab8,![19,7,6,0,-12,1,-4,13,-40,17,-14,-1,35]),(0x5a2f5,![1,20,-9,0,40,-2,-2,-22,1,-25,-10,-18,-10]),(0x427cf,![16,24,-19,0,-5,2,2,14,-40,9,10,-28,24]),(0x1a0667,![4,-5,-16,0,27,3,3,-18,8,-40,4,-13,-2])]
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
theorem conclusion : AffineWireTree.Solves t14485 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14485

namespace W113Vega13.C00.N14486
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14486
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14486.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xbd1dc9378b76aabcb28,0x1001100111200,[.raw 2 0x1f5f57f 23 0x53705350a340a3205300a2f06180216020e1913012d02]⟩,⟨2,0xa4d292a4ef76a234a28,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x8e38fc9401df255b334,0x1000100111200,[.raw 2 0x1fdf57f 10 0x132020137012d012b06]⟩,⟨2,0x62afd01864f117ac720,0x1001102111000,[.raw 2 0x1f5f57f 30 0x463a23381935323214310a30142f462b02270a1d1c180612018219012d02]⟩,⟨2,0x39067eccd1d0e2379a0,0x2100100111100,[.raw 2 0x37df55f 8 0x132020b04012b02]⟩,⟨2,0x2e3dfb623147b99eede,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x7766f503bd9e67af60a,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x3334ea0f2da903a6a6e,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x61295749a74b63fed36,0x100102111100,[.raw 2 0x37df55f 21 0xa3a05360a2c0220021f021a021802111911012b02]⟩,⟨2,0x56d99cccd37767969c8,0x110102000110,[.raw 2 0x35dffd7 10 0x1340201380207020306]⟩,⟨2,0x1990b8bb456f867f4f50,0x120101010001,[.raw 2 0x37dddfd 12 0x1330201390137012b020308]⟩,⟨2,0x11e81cfa910c367eaec,0x110110201110,[.raw 2 0x35d7f57 10 0x1310222020706013802]⟩,⟨2,0x2b0f55438800b6cf1e,0x1021010101110,[.raw 2 0x1f77757 12 0x1390137012b020308013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14486.length) := [(0x12e076ba6d0c68f6b52,3,40),(0x277231dfd5e33ccdfdc,7,40),(0x2f0d736c110e7b1bd7b0,11,15),(0x2e8ca692d5cfb1db28b0,11,26),(0x4bb7ad50ffaf8b6f51e4,11,50),(0x82ab0fcfea2213fcd50,11,53),(0x1055f20bdbb147d734ac,13,13),(0x995b183de8343537fe,13,46),(0xab8fa9166894be2842c,13,47),(0x419a3101ea9bf4c8678c,14,54),(0x23dedad563386eade7bc,15,36),(0x24fbe7805a02629945ac,15,47),(0x798ee0b934091d61d94,16,24),(0x11282213feabbe29fcf2,16,50),(0x22cc05efed36a0dfd9ac,16,54),(0x42f8db21b516ca99268,16,57),(0x1495b4dd41b80bc52c36,16,58),(0xbcad03e6df569bffc1e,18,54),(0x780dcd084fc974d55f0,19,53),(0x9bf9de95f914bde32f8,23,34),(0xb08624c75c0e0d3c68c,23,58),(0x2a9a76791c5d608484e,24,24),(0x325e79bbc94685a0aea,24,27),(0x856a35a3ebfd46b565a,24,29),(0x489725fa8a47e92473ac,24,36),(0xe630b5227cc3962b51,24,39),(0x71d7840eb25366bc04,24,40),(0x13ffeafaa7d75917a76,24,42),(0x39168014ae3a6340ae95,24,47),(0x1129ddf1d16b0e10afcc,24,52),(0x39a3f8bfc36716a9940e,24,58),(0x11865d75aa68c7136434,26,36),(0x93aec86823d44d88be,26,46),(0x1622bbec6c053a104302,26,47),(0x1a36c0632aeaf64b1768,27,52),(0xc58b12e35719fe248fe,27,55),(0x279588a14fcb66fe188,29,29),(0x10196cb7f94096cd0ef6,29,51),(0x45066192d975967876a,29,52),(0x123bf8bc910cfd189c34,29,57),(0x113c786e9410beced08c,31,51),(0x3b758b7e89898b5817a,31,54),(0x1be5f3e8ef3ba7a76a6a,31,57),(0x5b1d25e9db7fd1007f8,31,58),(0x173c0b8ced47478450,32,34),(0x3ba75624e0f834d8ef80,33,34),(0x7544a930bd94d8ec68a0,33,58),(0x1b6ec704d838bf3ee06,34,38),(0x3a3cac62bb54d80c742,34,39),(0x89497401c54286a24dc,34,42),(0x78ad7e5a41d31746b38,35,39),(0x379a96c73a9c6d00cade,35,43),(0xb9a0a1124ccabc54243c,35,47),(0xd1639533a5a140f1971e,36,53),(0xb8396496f543fb623f0,36,57),(0x1a326587143a2bbb55f,38,43),(0x19695779b231c749f9,39,39),(0x14f2cec109ef848f30d,39,43),(0x230ec76d65737958616,39,53),(0x45a44b16dca500799a,39,55),(0xb5d260714861db70a0,39,57),(0x973a2547d2c4eb0b,40,40),(0xdc9f9f2100d6572407,40,58),(0x6965a32cad48abe2d98,41,58),(0x6d53a54c70f8576af4,42,55),(0x5c2975b19a1ca6961fe5,43,45),(0x1748c8b333fff67449d2,43,48),(0xffe774ee6b150e14198,43,53),(0x3ed5418d5574b4ef987,43,54),(0x23179cc7ea9cdc136da9,43,57),(0x345f5854988d7ec77ef2,45,47),(0x59e16ab375045429efa1,47,48),(0xc076b89cf1943dca983d,47,53),(0x4d1e34df964f56fd07d,47,54),(0x2c1a04e5dab91eabe9b4,47,57),(0x4ff90eb8aa57b4e3c1c,47,58),(0x279748343265851c4861,48,48),(0x664e13802f47bb5b831,52,52),(0x6ef2cdc61c3e3623371,54,54)]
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
theorem conclusion : AffineWireTree.Solves t14486 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14486

namespace W113Vega13.C00.N14489
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14489
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14489.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x382f7,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x1bd07,0x1001200111001,[.raw 2 0x1f7f57d 8 0x12f020134020704]⟩,⟨2,0x1ab13,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x19e29,0x120101010001,[.raw 2 0x37dddfd 30 0x1330201af384b3601af350e27012601962302de220a1a5a181e0d02de15]⟩,⟨2,54343,0x1001010111021,[.raw 2 0x1f7757d 10 0x1390222020706013402]⟩,⟨2,9296,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x23001,0x110101000120,[.raw 2 0x35ddfdf 10 0x1340201390222020706]⟩,⟨2,12257,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,54008,0x1001100111200,[.raw 2 0x1f5f57f 21 0x536053405320530052f021d061802160f11012d02]⟩,⟨2,32047,0x2010010000111,[.raw 2 0x3df7fd5 28 0x1380214394630142e01270a24101e121d1a18221208103c03019b17]⟩,⟨2,80916,0x1001001011021,[.raw 2 0x1f7dd7d 10 0x1390201340222020706]⟩,⟨2,54353,0x1021010101110,[.raw 2 0x1f77757 30 0x1af384b3601af350e27012601962302de220a1a5a181e0d02de15013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14489.length) := [(1529,0,0),(5480,0,1),(3635,0,2),(4291,0,3),(4648,0,4),(5409,0,5),(5307,0,6),(4758,0,7),(5581,0,8),(4692,0,9),(4870,0,10),(3604,0,11),(3372,0,12),(1976,1,1),(5007,1,2),(4813,1,3),(4642,1,4),(3961,1,5),(3959,1,6),(4396,1,7),(3989,1,8),(4238,1,9),(4324,1,10),(5171,1,11),(5456,1,12),(1917,2,2),(4636,2,3),(4627,2,4),(4749,2,5),(4823,2,6),(4583,2,7),(4987,2,8),(4252,2,9),(4989,2,10),(4342,2,11),(4569,2,12),(0x68fa0,3,3),(0x4abb81,3,4),(4790,3,5),(4798,3,6),(0xfd0f3d,3,7),(4531,3,8),(5160,3,9),(4625,3,10),(4293,3,11),(4195,3,12),(0xdb978,3,46),(0x10560c,3,49),(0x4948a5,3,50),(0x1058b7,3,53),(28315,3,56),(0x205a34,3,57),(2491,4,4),(5130,4,5),(5016,4,6),(4648,4,7),(4860,4,8),(4999,4,9),(4066,4,10),(3884,4,11),(3096,4,12),(2070,5,5),(4155,5,6),(4404,5,7),(4264,5,8),(3885,5,9),(4265,5,10),(5040,5,11),(4910,5,12),(0x371a2,5,24),(2087,6,6),(4434,6,7),(4309,6,8),(3896,6,9),(4265,6,10),(5036,6,11),(4968,6,12),(2246,7,7),(4480,7,8),(0x4b6337,7,9),(4524,7,10),(4738,7,11),(4730,7,12),(18338,7,40),(0x1a157a,7,47),(0xc5df8,7,56),(2065,8,8),(4447,8,9),(4137,8,10),(4871,8,11),(4568,8,12),(1718,9,9),(4802,9,10),(5220,9,11),(5911,9,12),(0x18865,9,56),(2283,10,10),(4857,10,11),(5138,10,12),(2026,11,11),(4046,11,12),(0x1c0b1,11,23),(0x7e2c84,11,35),(0xd9a28,11,44),(0x10d94d,11,47),(0xa70ab,11,53),(0x299ae,11,57),(2242,12,12),(0x2938a0,12,34),(0x1b887,13,48),(82765,14,34),(0x39f72,15,48),(60058,16,48),(0xf54b0,17,34),(17266,19,24),(0x2ccd1,20,48),(0x2c2ce,21,34),(0xbfa41,22,34),(4274,22,48),(0x74bd8,23,34),(0x66514,23,48),(10214,24,25),(0x3a643,24,34),(26801,24,36),(1563,24,39),(850,24,42),(0x6d02b,24,44),(0xa850c,24,47),(0x45493,24,50),(0x1984a,24,52),(0x108e75,24,55),(0x3c6ac,26,48),(0x4da58,29,44),(30997,34,38),(0x1ec40,34,43),(0x87f69,34,47),(0xa5c81,34,48),(0x2e7d15,34,56),(0x778bc,34,57),(9563,35,39),(0x186f68,35,55),(0x13d0f5,36,51),(0x1c161,36,53),(50830,39,45),(16162,39,54),(33347,40,48),(37696,40,56),(1610,40,57),(0x12eb6e,45,47),(0x210b02,45,55),(0x7cde4,47,48),(0x2b8196,47,53),(0x71489,48,53),(0x30135,48,55),(0x1fbcf3,48,57),(0x1dd36,51,51),(0x2c018,51,57),(0x10e352,53,55),(0xa0ea6,54,55),(0x20ba7,54,57),(0x1b2ebb,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1195,![21,-7,33,-10,-32,-4,-4,2,-24,40,-8,3,3]),(7352,![4,-3,1,1,2,-2,-2,-1,-1,-3,-1,3,3]),(615,![40,-28,10,14,25,-24,-24,-8,-15,-31,-12,25,30]),(1653,![11,-7,-13,0,40,5,5,-2,14,-29,-12,-4,-26]),(729,![40,3,-1,0,23,-29,-29,-15,-15,4,-12,-2,34])]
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
theorem conclusion : AffineWireTree.Solves t14489 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14489

namespace W113Vega13.C00.N14490
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14490
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14490.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x23eba,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x3b005,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,96608,0x110110201100,[.raw 2 0x35d7f5f 23 0x1390203040536053405320530052f021d061902160f11]⟩,⟨2,10772,0x120101000110,[.raw 2 0x37ddfd7 31 0x1340205393c38193641350530052832236e22041a20180216020f0a0d7d1b]⟩,⟨2,0x21417,0x120101010001,[.raw 2 0x37dddfd 31 0x13302053919380a361e350530022714232822021a0e1802160210040d371b]⟩,⟨2,47610,0x1001200111001,[.raw 2 0x1f7f57d 8 0x12f020134020704]⟩,⟨2,76023,0x110011000211,[.raw 2 0x35f5ff5 21 0x12d020536053405320530052f021d061802160f11]⟩,⟨2,73539,0x1001100111200,[.raw 2 0x1f5f57f 21 0x536053405320530052f021d061802160f11012d02]⟩,⟨2,0x1d3fb,0x1020110100100,[.raw 2 0x1fd77df 12 0x1390132012b060135020b04]⟩,⟨2,21513,0x1001001210011,[.raw 2 0x1f7ddf5 23 0x536053405320530052f021d061902160f110139020304]⟩,⟨2,29118,0x1001001211011,[.raw 2 0x1f7dd75 30 0x3736323519321e311e303c2f01270a1a2c1908120a100a03018719013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14490.length) := [(8568,0,0),(13853,0,1),(13865,0,2),(14331,0,3),(16196,0,4),(14794,0,5),(14869,0,6),(15132,0,7),(14358,0,8),(13277,0,9),(13627,0,10),(14382,0,11),(14409,0,12),(7769,1,1),(15446,1,2),(14666,1,3),(12861,1,4),(15259,1,5),(15274,1,6),(14859,1,7),(13635,1,8),(15548,1,9),(14606,1,10),(14683,1,11),(15120,1,12),(0x7c17b,1,54),(7565,2,2),(14731,2,3),(13793,2,4),(15090,2,5),(15116,2,6),(14813,2,7),(14186,2,8),(14836,2,9),(14514,2,10),(14716,2,11),(14940,2,12),(7390,3,3),(14484,3,4),(14691,3,5),(14664,3,6),(20138,3,7),(14881,3,8),(14781,3,9),(14850,3,10),(14772,3,11),(14753,3,12),(0x5682c,3,13),(0x301951,3,24),(0xcdca0,3,31),(36613,3,38),(0x1567bb,3,45),(0xa317d,3,46),(0x3dc21c,3,51),(0x309b7,3,53),(0x1323b7,3,57),(8353,4,4),(13376,4,5),(13399,4,6),(13914,4,7),(15744,4,8),(14939,4,9),(15455,4,10),(14521,4,11),(13971,4,12),(7801,5,5),(15601,5,6),(15415,5,7),(13625,5,8),(14529,5,9),(13945,5,10),(14700,5,11),(15092,5,12),(7821,6,6),(15403,6,7),(13601,6,8),(14486,6,9),(13922,6,10),(14670,6,11),(15070,6,12),(7707,7,7),(14081,7,8),(14227,7,9),(13979,7,10),(14699,7,11),(14949,7,12),(0x96286,7,24),(8562,7,39),(0x3b915,7,43),(0x3116c3,7,47),(0x1386e7,7,48),(0x19079,7,55),(0xc52c1,7,56),(0x212d3c,7,57),(8148,8,8),(15125,8,9),(15855,8,10),(14861,8,11),(14282,8,12),(7342,9,9),(14986,9,10),(14782,9,11),(14730,9,12),(0x2e617,9,55),(7774,10,10),(14815,10,11),(14458,10,12),(7368,11,11),(14740,11,12),(0x60375,11,24),(0xccdbf,11,34),(0xf5924,11,35),(0xec136,11,47),(0x5ab1a2,11,48),(0x37ba86,11,53),(0x68fb1d,11,54),(0x38bcaa,11,56),(0x432769,11,57),(7465,12,12),(0x15089c,18,34),(0x35f02e,24,34),(0xe3ac2,24,48),(0x53c08,24,50),(0x9b51e,24,51),(0x74997,24,54),(26123,24,55),(0x7231f,24,56),(0xcde72,24,57),(47072,25,48),(3041,26,39),(0x35cd4,26,47),(0x3850b,29,35),(0x26125,29,44),(18100,29,48),(10622,29,51),(0x7095d,29,57),(0x400e3,31,49),(0xbb56f,34,47),(0x46558,34,48),(0x91078,34,50),(16017,34,51),(0x331370,34,52),(0x62d0c5,34,54),(0xa80b5,34,56),(0x49d84c,34,57),(34819,35,39),(0x419254,35,55),(44654,36,44),(0x22a7a5,36,48),(0x1173cb,36,51),(0xa5ff3,36,53),(0x6ed88,36,54),(609,39,39),(0x1dfa3,45,47),(27560,45,55),(0x1997ce,47,48),(0x109576,47,53),(0xdea58,47,56),(0x507fd,49,49),(0xaeb6a,51,51),(0x5e04c,52,52),(0x12d441,54,55),(0x44595,55,56),(0x14c1d5,55,57),(0x3b485,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1134,![20,-32,5,-1,-33,-5,-5,2,-10,40,17,0,1]),(931,![40,-25,-14,0,12,6,6,17,4,-21,-13,0,-2]),(324,![6,24,14,-3,-36,29,29,20,-40,-8,-28,-3,12]),(18664,![4,3,3,0,2,-2,-2,-2,-1,2,-3,-1,0]),(93711,![0,1,-2,0,1,2,2,-2,0,2,0,0,-4])]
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
theorem conclusion : AffineWireTree.Solves t14490 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14490

namespace W113Vega13.C00.N14491
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14491
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14491.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x13d41a06,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0xeddc669,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x8493d8b,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0xc951b2,0x2100100111100,[.raw 2 0x37df55f 8 0x132020b04012b02]⟩,⟨2,0x14ca5fd,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,0x5064a46,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013402]⟩,⟨2,0x3b23e64,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x2ae0a8e,0x110011000211,[.raw 2 0x35f5ff5 21 0x12d020536053405320530052f021d061802160f11]⟩,⟨2,0x30d139a,0x1001100111200,[.raw 2 0x1f5f57f 21 0x536053405320530052f021d061802160f11012d02]⟩,⟨2,0x160d85,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14491.length) := [(0x6da2e,0,0),(0xdb236,0,1),(0xdb08b,0,2),(0xdb23e,0,3),(0xdb4a4,0,4),(0xdb0eb,0,5),(0xdb0d4,0,6),(0xdb092,0,7),(0xdaf9a,0,8),(0xdb100,0,9),(0xdb0e6,0,10),(0xdb53e,0,11),(0xdb543,0,12),(0x6d6b3,1,1),(0xdaff7,1,2),(0xdb1b0,1,3),(0xdb380,1,4),(0xdb147,1,5),(0xdb158,1,6),(0xdb5ac,1,7),(0xdb462,1,8),(0xdb36e,1,9),(0xdb202,1,10),(0xdaf88,1,11),(0xdb367,1,12),(0xa8d0b60,1,48),(0x51b5210c,1,51),(0x6d857,2,2),(0xa8ae078b,2,3),(0xdb31c,2,4),(0xdb1e4,2,5),(0xdb211,2,6),(0xdb3e1,2,7),(0xdb56e,2,8),(0xdb108,2,9),(0xdb1ef,2,10),(0xdaf03,2,11),(0xdb1ec,2,12),(0x6d901,3,3),(0xdb262,3,4),(0xdb1f9,3,5),(0xdb1e1,3,6),(0xdb1de,3,7),(0xdb1fc,3,8),(0xdb1d1,3,9),(0xdb1ea,3,10),(0xdb22c,3,11),(0xdb209,3,12),(0x1ebec0c7,3,14),(0x3381ab0c,3,15),(0x6d8b40a0,3,24),(0x3cccbbaa,3,26),(0x66814038,3,35),(0xd19a2d77,3,45),(0xdced4be1,3,50),(0x191928a0,3,52),(0x154cce22,3,54),(0x6d837,4,4),(0xdb1e3,4,5),(0xdb197,4,6),(0xdb189,4,7),(0xdaf86,4,8),(0xdb376,4,9),(0xdb30a,4,10),(0xdb538,4,11),(0xdaffa,4,12),(0x30f7663a5,4,34),(0x68d602b4,4,56),(0x6d927,5,5),(0xdb237,5,6),(0xdb2c3,5,7),(0xdb36e,5,8),(0xdb245,5,9),(0xdb218,5,10),(0xdb03c,5,11),(0xdb150,5,12),(0x6d90e,6,6),(0xdb2ea,6,7),(0xdb374,6,8),(0xdb207,6,9),(0xdb20d,6,10),(0xdb032,6,11),(0xdb165,6,12),(0x6d65e,7,7),(0xdae31,7,8),(0xdafc5,7,9),(0xdb060,7,10),(0xdb39a,7,11),(0xdb3e3,7,12),(0x58da0b6,7,39),(0x136b6f9d6,7,47),(0xf65c4fe,7,52),(0x1e6a1f55,7,55),(0x4d3f03be,7,56),(0x6d516,8,8),(0xdb706,8,9),(0xdb06a,8,10),(0xdb24f,8,11),(0xdb514,8,12),(0x1c66d224,8,34),(0x6d4d6,9,9),(0xdb1dc,9,10),(0xdb156,9,11),(0xdb01c,9,12),(0x6d844,10,10),(0xdb1c6,10,11),(0xdb509,10,12),(0x6dab0,11,11),(0xdb4f9,11,12),(0x1f9617ced,11,35),(0x285e600,11,40),(0x8a3eddd,11,45),(0x5349b350,11,53),(0x8a66522a,11,54),(0x1a95bea3a,11,55),(0x112e2b7eb,11,56),(0x6d5a8,12,12),(0x1add482a,17,34),(0xe0df17b,21,34),(0x3297943,23,34),(0x25fdf3f,24,24),(0x13563811,24,29),(0xec1f567,24,34),(0xab3acfd,24,47),(0xec8c8c8,24,48),(0x3d9cd836,24,55),(0x2c3d28ac,24,56),(0xd769fa4,25,34),(0x1d8b11,26,39),(0xaf75d47,26,46),(0x4330353,26,48),(0x3540b699,27,34),(0x7560763,29,50),(0x3db94c66,29,54),(0x13810813,29,56),(0xfd3845,30,34),(0x5720777,32,34),(0xb55963,34,38),(0x4d98f96b,34,49),(0xb42bc22,34,53),(0x7df8405,35,39),(0xe97834cb,35,47),(0x9a068f82,35,55),(0x3f67d7ff,36,53),(0x18810f3,38,55),(0x273ba62,39,45),(0xe09116,39,53),(0x2803641,39,54),(0x462a03,40,55),(0x148df74,43,48),(0xae15f95f,45,55),(0x22056e4f,46,56),(0xfc580e8,47,48),(0x1d140b0d,47,51),(0x4f077dee,47,53),(0xa79d1b9,48,48),(0x4e845d36,48,55),(0x75425d9,49,54),(0x13ea74ca,51,55),(0x26c35d53,51,56),(0x56e299db,52,56),(0x111e8e262,53,55),(0x889c0c40,53,56),(0xe689bba,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2853af,![7,-22,-7,-1,1,0,0,7,34,-40,6,-4,-8]),(0x2c792,![35,-13,-21,2,26,-15,-15,5,-13,-2,-2,40,26]),(0x82fb1c0,![4,-1,2,0,-4,1,1,2,-1,3,-2,1,-2]),(0xca003,![36,-36,-18,0,33,-17,-17,-7,-33,18,-3,28,40]),(0x199435,![10,-11,9,0,-20,0,0,19,-15,40,11,4,-12]),(0xa74f6,![9,-11,-14,0,4,-6,-6,28,40,-9,13,-7,-28]),(0x66fcf,![2,-35,-21,0,29,-8,-8,18,0,16,-11,-9,40])]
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
theorem conclusion : AffineWireTree.Solves t14491 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14491

namespace W113Vega13.C00.N14495
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14495
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14495.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x5565b3fdcd4e1e6f7376,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013402]⟩,⟨2,0xd34cbcd66e0cb4f689fa,0x1001120111000,[.raw 2 0x1f5f57f 8 0x136020304012d02]⟩,⟨2,0xc4e5e116a13101f44742,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1390130012f06012d02]⟩,⟨2,0x300b9472d7df8efe70da0,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x15b9599ba366d6389a5a8,0x1000100121100,[.raw 2 0x1fdf75f 12 0x1320201360135012d020b08]⟩,⟨2,0x949b19588d4d38ae737e,0x110021000111,[.raw 2 0x35fdfd5 8 0x12d020136020304]⟩,⟨2,0x1b189f8ef2cbce28554c0,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x20e5d73c70b524f32efa8,0x110101020001,[.raw 2 0x35ddffd 29 0x133025a391e351e341e323c30052b01260a23241a16190e180a167819]⟩,⟨2,0x13d9af4ee84557d7ca552,0x120101010001,[.raw 2 0x37dddfd 30 0x133025a391e351e341e323c30232b012646230a190e182e160c14019619]⟩,⟨2,0x1e2a7aedaf460adc8ecc,0x2101100111000,[.raw 2 0x375f57f 14 0x1390130012f060132012d012b06]⟩,⟨2,0x2ecf8a582fee9d867b74,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xa2b9c88e085c7d1077fc,0x1021010101110,[.raw 2 0x1f77757 30 0x5a391e351e341e323c30232b012646230a190e182e160c14019619013302]⟩,⟨2,0x541061d430fc65654c1e,0x110210001110,[.raw 2 0x35f7f57 10 0x13902012f012c012b06]⟩,⟨2,0x7deae807fdfb82c43442,0x210110001110,[.raw 2 0x3dd7f57 8 0x139020130020004]⟩,⟨2,0x3a8f49fcb5bb7cb311d8,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0xa8304e1633c15360496a,0x120110001110,[.raw 2 0x37d7f57 27 0x1390205350534143305320a30052f0a2b14230418041602151417]⟩,⟨2,0x711d7f75336760eca130,0x2101001110001,[.raw 2 0x377d5fd 12 0x13002000401390132012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14495.length) := [(0x2d7c6c0ad2f345663f24,3,40),(0xb4e7e6b6637e63a6dacc,13,35),(0x1ef57afb33e2b0d42d606,13,52),(0x95a4d089dcd268707d30,14,22),(0x481b14646c2824e39275c,14,34),(0x3fb73248bede108ad0882,14,48),(0x2c1027fcad180778f7e54,14,55),(0xf39def3a74bd2606b80a,16,44),(0x14c78ad61a26a1364c63a,16,45),(0xed383c7eb2feffb30faa,16,50),(0x37e09e903ce303d0d06c0,17,34),(0x218cdf852e85fb911f30,18,22),(0x35da4ce6fbc181d9519d0,18,35),(0x2971f6eb56bbf474c9560,18,50),(0x2af2ab69dc74df57f8b0,18,53),(0x1f21fdb6dd069d4ab57a,18,55),(0x1024b09161b9b8777783c,19,35),(0x68dddb04f025d34c19abc,19,48),(0xa67dbcfbc62d6cd42262,19,50),(0x371d88d6963843ba7bf18,19,53),(0x476e3e2bc21516caa5f0,22,22),(0x152f2996f65662405b4,22,42),(0x7aba9536b6f4e4b76ede,22,56),(0x262b9106e554c35f139c,23,57),(0x4c10faa5cebd7ff7f5dc4,24,34),(0x3780b42802345603a09f0,24,54),(0x381e50cf64fb9d33b9d96,24,57),(0x3a744d7ec7e33cbbe2e3c,26,34),(0x338208647d11acc7cc036,26,48),(0x26aa7f2620e5aaaaae73c,26,55),(0x36194b4ba11832dfd19a,27,43),(0x6ffc549122b898831df8,27,54),(0xed29bc116e80cb310a8e,28,50),(0x2426cfc58031ca60a2302,28,51),(0x226251ea19bf800f00126,29,44),(0x1bf04f481e7181e868360,29,51),(0x260982a46e665baa9073c,29,52),(0x18ec3581d10da360e2ae2,30,50),(0xb9d175fe713d5067bdf4,30,53),(0x1c4b9486afbadd37552ba,30,57),(0x20f0af5900e50f3b4942c,31,46),(0x542f6240a577791313072,31,53),(0x3bc678de7aaf1f398a210,32,36),(0xd5618fc9173edb6a9552,32,46),(0x209eb96be402b5e76b6a8,32,57),(0x6d446e05e10200a5184d0,33,34),(0x2fa9cd6835031738779fc,33,35),(0x6fdc4f4dc51222ab271d0,33,48),(0x10f3ea288430f82b1e380,33,51),(0x341a36e5ecf3e69bbf36,33,52),(0x4bbf6a6236103f0f985fa,33,55),(0x35fceaae251f6732cce76,33,57),(0x18cd2f73ed6de032bace,34,38),(0x126736fa02a5f0fd60f06,34,42),(0xdd9ff5559f73b22c33ae,35,39),(0xdc331e998226a32082aa,35,40),(0x70cb30045e045f464eb8,35,42),(0xfc61b67559b7ac40bdf5,38,47),(0x105207de08548fc63965,38,57),(0x4e8fad97c0bfa3bfc784,39,43),(0x66c379d2da62959f161a,39,48),(0xa3c63f31e04371197d2f,39,52),(0x75c2dc97b0041940202,40,40),(0x66803116d35c66baaf32,40,43),(0x1604b17471e5b5802d69,40,47),(0x2c97e93c2837a78ccf9f,41,52),(0x8b3ab9c55a5a152db51b,41,53),(0xe177b9c83af2ed2849d,42,53),(0xba5f3ce24a2cc560658a,42,57),(0x2152caf42e629836edcf,44,46),(0x15988b69a55cab6ed499,44,53),(0x63620dc189e6105a6ccea,44,57),(0x35a37bb8cb0132f62271,47,56),(0x1d8a42c3d777af377b6c2,50,56),(0x1d87feb2c4c3f7032a9fc,55,55)]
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
theorem conclusion : AffineWireTree.Solves t14495 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14495

namespace W113Vega13.C00.N14496
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14496
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14496.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x22616dc4581a0,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x1f37053ad6570,0x1000100121100,[.raw 2 0x1fdf75f 12 0x1320201360135012d020b08]⟩,⟨2,0xdcdeb8987eb0,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013402]⟩,⟨2,0x86d764eeadf0,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x56a9d5bd12b90,0x110102000110,[.raw 2 0x35dffd7 10 0x1340201390207020306]⟩,⟨2,0x1327c013a6410,0x1000110120100,[.raw 2 0x1fd77df 12 0x1360132012d060135020b04]⟩,⟨2,0xa8f4d96b9b90,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x19e9fa563d8c0,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13901360131020308012d02]⟩,⟨2,0x1170955b5ed90,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xa70d50b90cb0,0x1001012110001,[.raw 2 0x1f775fd 8 0x139020704013102]⟩,⟨2,0xf780bbe84270,0x1001012111001,[.raw 2 0x1f7757d 10 0x1390207020306013402]⟩,⟨2,0x364bce3977180,0x2110010001111,[.raw 2 0x35f7f55 10 0x1370201390136013106]⟩,⟨2,0xbe3ce962d920,0x111011020011,[.raw 2 0x3575ff5 12 0x1360135012d020b08013202]⟩,⟨2,0x9b9e908f06e0,0x2001101110000,[.raw 2 0x3f5d5ff 10 0x1390136013106013702]⟩,⟨2,0x15690144693c0,0x111001021011,[.raw 2 0x357df75 12 0x135020b0401360132012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14496.length) := [(0xda270caadb890,1,53),(0xdb077fbfa11680,3,3),(0x1ecde30357800,3,24),(0x107a17dec914d80,3,35),(0x2600a197caee0,3,40),(0xdb2d21deb5690,3,43),(0x50ae3d9780df80,3,51),(0x15f9234ef249c0,3,53),(0x6bb69c6d4a79d8,3,54),(0x2b5388b9a89100,11,51),(0x202976aa5e44b6,13,34),(0x11255471192b1a,22,34),(0x36ac14d4dced0,22,54),(0xb587dda3127a0,23,54),(0x6949013698f3c,24,34),(0x167c3384070e0,24,36),(0x39e0d09098be0,24,47),(0xb44fcca1943f0,24,49),(0x50063e37f8ea0,24,54),(0x5d594743f6270,24,55),(0xb23853e5680,25,40),(0xb987793790000,25,48),(0x10e87040cb2718,26,34),(0xc08e47b77e60,26,43),(0x876b71092f040,29,35),(0x2db3c06fa1570,29,51),(0x5e435bc03c790,29,53),(0x7ee80d62ecfa0,31,51),(0x3ae955c8df330,31,54),(0x3ed3753f741820,34,35),(0x132bba83585a3,34,40),(0x616c4c21b01c84,34,45),(0x1a959bb565c1e1,34,51),(0x9a2ceff8b08c9,34,53),(0x4db69374aa463,34,55),(0x2677b1f97bd4ca,34,56),(0x15297e2e1d3be4,34,57),(0x36098f2dd59200,35,36),(0x21f7d4ed903cc0,35,47),(0x12fc23b08bd9d0,35,48),(0x8103bd26020720,35,49),(0x6511e0eb3c6868,35,54),(0x254346a7c94ef0,35,55),(0x2052d635777850,36,51),(0x35b88aead99b40,36,53),(0x8f540099ac8,38,55),(0x5bfaaaeb29d0,39,45),(0x705444c42508,40,54),(0x3a33488ab79900,43,45),(0x1b4789e0f2d510,43,53),(0x2367922364ce0,43,56),(0x9de5757e826c8,45,52),(0x288db854f1c58,46,50),(0x15f3584c760b8,46,53),(0x823dbb2ac94f0,46,55),(0x3dd5865ef5ff8,47,51),(0x8f878248c123c,47,54),(0x5f42cb81beed0,47,56),(0x4eb341b00f930,48,48),(0x23c72e8cacc588,48,53),(0x29180703c48790,48,55),(0x10a30a3ec1bc58,48,57),(0x783eb91e22608,49,53),(0x10a5b029314bf8,49,55),(0x571ab19a1dd90,50,50),(0xa3bf930c7b748,50,52),(0x784a841692e98,50,56),(0x2b82c07b81e40,51,51),(0x788ef19b8b8,51,54),(0xac8e003722f98,52,52),(0x2d8d038b35ec8,52,55),(0x3a961f4aeaf5f8,52,56),(0x5cae9b2ef4428,53,53),(0x1548c286678008,53,55),(0xdbdd48738c404,54,57),(0x1b4975d33e0898,55,55),(0x6e4626bcf7188,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t14496 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14496

namespace W113Vega13.C00.N14497
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14497
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14497.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x6993dd2,0x1001210110001,[.raw 2 0x1f775fd 10 0x136012f012d06013102]⟩,⟨2,0xd5e1233,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0xa262010,0x1000100121100,[.raw 2 0x1fdf75f 12 0x1320201360135012d020b08]⟩,⟨2,0xad01e58,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x647d102,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x4918dd0,0x111011020011,[.raw 2 0x3575ff5 12 0x1360135012d020b08013202]⟩,⟨2,0x1f120e8,0x1000110120100,[.raw 2 0x1fd77df 12 0x1360132012d060135020b04]⟩,⟨2,0x33244d8,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x2b076ff,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14497.length) := [(0x3bc91,0,0),(0x77a5c,0,1),(0x7746e,0,2),(0x7783c,0,3),(0x776a7,0,4),(0x778ea,0,5),(0x778e1,0,6),(0x77431,0,7),(0x77622,0,8),(0x7730e,0,9),(0x78033,0,10),(0x77f93,0,11),(0x77735,0,12),(0x3ba49,1,1),(0x779c2,1,2),(0x77852,1,3),(0x77bf9,1,4),(0x77658,1,5),(0x775f5,1,6),(0x77993,1,7),(0x778a2,1,8),(0x779ee,1,9),(0x7747f,1,10),(0x770cd,1,11),(0x77bd1,1,12),(0x3f9a278,1,48),(0x3bb91,2,2),(0x7786e,2,3),(0x77957,2,4),(0x777da,2,5),(0x777d5,2,6),(0x77cb5,2,7),(0x77ac6,2,8),(0x77d5c,2,9),(0x774b3,2,10),(0x7711d,2,11),(0x7797d,2,12),(0x3bc0a,3,3),(0x77831,3,4),(0x77815,3,5),(0x77853,3,6),(0x77848,3,7),(0x7783a,3,8),(0x7783a,3,9),(0x7784e,3,10),(0x77854,3,11),(0x77828,3,12),(0x1699ca9,3,13),(0x138fe1f2,3,24),(0xc614e47,3,26),(0x5be10875,3,29),(0x72bfcd18,3,33),(0xa1e0e40,3,38),(0x51689aeb,3,47),(0x3e627747,3,50),(0x16bb3f4b,3,51),(0x2a60017,3,53),(0x2f272ccb,3,55),(0x3bc06,4,4),(0x77a11,4,5),(0x77a6a,4,6),(0x77266,4,7),(0x77977,4,8),(0x77739,4,9),(0x77a54,4,10),(0x77d74,4,11),(0x770e4,4,12),(0x3bbb5,5,5),(0x77795,5,6),(0x7781f,5,7),(0x777f2,5,8),(0x7757b,5,9),(0x7786f,5,10),(0x7768d,5,11),(0x77a47,5,12),(0x3bbbc,6,6),(0x77830,6,7),(0x77835,6,8),(0x7759c,6,9),(0x7787a,6,10),(0x7767f,6,11),(0x77a5e,6,12),(0x3bf73,7,7),(0x774d7,7,8),(0x77953,7,9),(0x775ac,7,10),(0x77842,7,11),(0x77e4a,7,12),(0x3bba7,8,8),(0x77462,8,9),(0x778ff,8,10),(0x778f8,8,11),(0x77897,8,12),(0x3bc4c,9,9),(0x776eb,9,10),(0x773ad,9,11),(0x77ff3,9,12),(0x25eae3da,9,54),(0x3bd76,10,10),(0x77be0,10,11),(0x7756e,10,12),(0x3bac4,11,11),(0x77c4e,11,12),(0x14fd89d,11,35),(0x23fdb5b4,11,49),(0x3d7e598c,11,53),(0xe7dedb84,11,56),(0x3bb2b,12,12),(0x3d607e20,13,34),(0x21b94c,13,48),(0x1878f4ce,18,53),(0xb74984,19,48),(0xb6bc67d,21,34),(0xa8bb12d,23,34),(0x40d9b742,24,47),(0x2a8761d9,24,56),(0x419de8,25,40),(0x66c5467,25,48),(0x9daac01,25,51),(0x26b1c66a,26,34),(0x5f448,26,40),(0x12ff38fe,26,48),(0xb011877,27,34),(0x355af77,28,54),(0xcf78eb9,29,51),(0x21134ca,29,53),(0x1b1404f,30,34),(0x1261f840,31,53),(0x52d4b1b7,33,34),(0x1b33b325,33,48),(0x49fa636,34,38),(0x433565,34,39),(0x769563ad,34,44),(0x17c3b54c,34,45),(0x5ae0a859,34,49),(0x51631cfd,34,53),(0x85f67ec,35,39),(0x2fa3b348,35,43),(0x105d26c68,35,47),(0x1b107c6e,35,48),(0x86f23d33,35,54),(0x8956313c,35,55),(0x205d456b,36,51),(0x3310348,39,45),(0xd3658,39,53),(0x3129f05,40,54),(0x43e478e5,44,49),(0x210d23c9,44,51),(0x5f80485c,45,47),(0x8ead13fb,45,56),(0x1a942f1f,46,48),(0x257b053c,47,51),(0x375df303,48,48),(0x2fb19564,48,53),(0x1af75084,48,55),(0x273cab9d,48,56),(0x42feff22,49,53),(0x1884139b,53,54),(0xc2cf1363,53,56),(0xb2118b9,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x873c5,![40,-16,10,0,-10,3,3,12,3,32,-21,15,-15]),(0xff6c8,![5,-26,-2,0,-22,12,12,32,-7,-40,1,23,19]),(0x1b86d83,![4,-2,4,0,-1,-2,-2,0,-2,2,-1,1,2]),(0x65881,![5,-21,3,0,-11,12,12,29,18,40,0,12,-38]),(0xfda8e7,![3,-4,-2,0,2,0,0,0,2,-3,0,0,0]),(0x29096,![6,10,-1,0,8,-4,-4,-40,10,3,12,37,-21]),(0x55c9d59,![3,2,-4,0,0,0,0,1,-2,1,2,0,0]),(0x153122,![40,-10,-6,0,-22,-7,-7,21,-23,20,6,20,24]),(70957,![9,-34,-12,0,17,-3,-3,16,8,-10,-7,-40,20]),(0x3df41,![40,-15,-39,0,26,2,2,-32,8,-27,34,20,-25]),(0xe4187,![21,-23,13,0,16,-18,-18,-4,-22,-23,-2,-15,40]),(1532,![40,-6,-9,0,-27,12,12,30,-28,13,-1,14,2]),(0xb0a5c,![27,-9,-40,0,28,-6,-6,1,18,16,5,-20,-9])]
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
theorem conclusion : AffineWireTree.Solves t14497 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14497

namespace W113Vega13.C00.N14499
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14499
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14499.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,55296,0x1000200111100,[.raw 2 0x1fff55f 14 0x13202013801360134012f012d0a]⟩,⟨2,96659,0x1000100121100,[.raw 2 0x1fdf75f 12 0x1320201360135012d020b08]⟩,⟨2,0x349e8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x50d9e,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,18242,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013402]⟩,⟨2,0x18d32,0x111011020011,[.raw 2 0x3575ff5 12 0x1360135012d020b08013202]⟩,⟨2,0x24644,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1370201380132012d020c08]⟩,⟨2,25255,0x1102111000,[.raw 2 0x3f5f57f 12 0x1380137013206012d020c04]⟩,⟨2,7111,0x111001021011,[.raw 2 0x357df75 12 0x135020b0401360132012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14499.length) := [(5853,0,0),(11984,0,1),(11883,0,2),(11851,0,3),(11668,0,4),(11980,0,5),(11960,0,6),(11374,0,7),(11854,0,8),(11688,0,9),(11601,0,10),(11872,0,11),(11436,0,12),(5817,1,1),(11667,1,2),(12081,1,3),(12132,1,4),(11724,1,5),(11716,1,6),(11736,1,7),(11322,1,8),(11962,1,9),(11683,1,10),(11612,1,11),(12356,1,12),(0x24483a,1,35),(0x6b849,1,46),(0x2b5c04,1,52),(0x3b202,1,53),(5818,2,2),(11857,2,3),(11977,2,4),(11730,2,5),(11736,2,6),(11907,2,7),(11434,2,8),(12002,2,9),(11750,2,10),(11653,2,11),(12193,2,12),(0x1acf0f,2,34),(4869,3,3),(11182,3,4),(11796,3,5),(11825,3,6),(12346,3,7),(11981,3,8),(11417,3,9),(12112,3,10),(12167,3,11),(11296,3,12),(0x20f83,3,24),(5663,4,4),(11955,4,5),(11963,4,6),(11598,4,7),(12195,4,8),(11451,4,9),(11789,4,10),(12060,4,11),(11004,4,12),(5791,5,5),(11616,5,6),(11950,5,7),(11671,5,8),(11659,5,9),(11958,5,10),(11764,5,11),(12090,5,12),(5799,6,6),(11964,6,7),(11670,6,8),(11686,6,9),(11922,6,10),(11738,6,11),(12114,6,12),(5728,7,7),(12171,7,8),(11881,7,9),(11595,7,10),(11782,7,11),(11276,7,12),(5583,8,8),(12390,8,9),(11699,8,10),(11414,8,11),(12681,8,12),(0x2c660,8,56),(5625,9,9),(12115,9,10),(12078,9,11),(11225,9,12),(5753,10,10),(11647,10,11),(11753,10,12),(5793,11,11),(12250,11,12),(5161,12,12),(0x19a89,13,34),(19253,13,43),(89338,13,46),(0xe0ced,14,34),(3586,15,43),(0x4d891,15,50),(90748,15,56),(15491,20,50),(0x9e042,20,56),(64651,21,34),(75563,21,56),(0x48f18,23,34),(0x1ae4e9,24,36),(4678,24,43),(0x117188,24,47),(0x840f4,25,34),(0x26ad5,25,46),(0x7b445,25,56),(0x596ec,26,34),(0x2c893,26,43),(0x3bb89,26,46),(42414,29,50),(0x5734b,29,56),(10860,30,34),(0x50c91,30,56),(89585,31,56),(0x157e19,32,34),(0x33b38,32,36),(0x495fb,32,56),(0xea51e,33,34),(0x2b1a3,34,45),(0x29d66,34,49),(0x45580,35,46),(0x411385,35,47),(0x9c403,35,48),(0x11a222,35,52),(0x432d0a,35,54),(0x1b6975,36,48),(0x192e5d,36,49),(0x3d1fdd,36,51),(0x24ad1,36,52),(0x280663,36,53),(2700,40,54),(0x9e770,43,45),(0xa9259,43,51),(0x2c848,43,53),(0x56bbc,44,56),(0x14cb3e,45,46),(0x9a7ab,45,47),(0xc419b,46,48),(0x8233e,46,51),(0x1d6cd6,47,51),(76375,48,51),(0xcd2c0,48,52),(0xbfb9b,48,53),(60453,48,55),(0x212688,50,51),(0x1ea4ea,50,52),(0xbaa05,50,54),(0xbdcfc,51,54),(0x3e902,51,55),(0x3056d3,51,56),(0xefb7d,52,53),(16967,53,53),(0x3dd1b,54,54),(0x79315,54,55),(0x27f28,54,56),(0x3f59a,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(20207,![2,-4,2,0,-2,0,0,-1,0,3,0,-1,0]),(167,![14,-15,-8,0,19,-20,-20,29,-13,-2,18,-7,40]),(45555,![4,-3,2,0,-2,0,0,0,1,1,-3,1,-1]),(1174,![21,27,3,-6,6,14,14,-40,-21,-11,-17,8,-5]),(45711,![0,0,2,0,-1,-1,-1,0,-1,-1,0,4,3]),(213,![4,-6,-12,-40,2,5,5,15,-27,19,-6,-5,20]),(6321,![0,12,8,-40,-18,-1,-1,8,19,-21,12,14,-24])]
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
theorem conclusion : AffineWireTree.Solves t14499 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14499

namespace W113Vega13.C00.N14501
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14501
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14501.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0xdb1c84aeb29c58f58bba,0x1000100121100,[.raw 2 0x1fdf75f 12 0x1320201360135012d020b08]⟩,⟨2,0x28593f7c34d20423c62ee,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x6a245c7d143b2f2b8c84,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x2f09857d460c62d050d78,0x110101020001,[.raw 2 0x35ddffd 21 0x133020a3905350532052d052b0a23061804100a11]⟩,⟨2,0x5f3bec5c66c2688c71dc,0x2100100110100,[.raw 2 0x37df5df 10 0x138020b04012b020304]⟩,⟨2,0x100f18112479092dff584,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13702012d020c020306]⟩,⟨2,0x18d0efd3aa4bf6ad1c178,0x1102111000,[.raw 2 0x3f5f57f 10 0x137020304012d020c04]⟩,⟨2,0x5707b63a10c093143cd8,0x1101211000,[.raw 2 0x3f5dd7f 12 0x137020304012d0222020c06]⟩,⟨2,0xdd0572694b284b5f22ba,0x1001120111000,[.raw 2 0x1f5f57f 8 0x136020304012d02]⟩,⟨2,0x1812bb8de93f4a01faf68,0x1001200111001,[.raw 2 0x1f7f57d 8 0x12f020134020704]⟩,⟨2,0x404805e9e15e1027ca6e,0x101101210000,[.raw 2 0x375ddff 16 0x137020b040132012d012b022202030a]⟩,⟨2,0x251a9a3d52880023a1b2,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xe1bfd37fd927ea17b584,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x5d77a6bafcfce167469a,0x110011001211,[.raw 2 0x35f5f75 10 0x12d0203040138020904]⟩,⟨2,0xf9e5e8a2dc9e5f076cdc,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x12b78c7b4617160f7cb42,0x110101001120,[.raw 2 0x35ddf5f 14 0x1310201390132012b022202070a]⟩,⟨2,0x944ac894d2c979bc97a4,0x1001010110021,[.raw 2 0x1f775fd 14 0x1390132012b022202070a013102]⟩,⟨2,0x6c213931d7c468b81882,0x1001010111021,[.raw 2 0x1f7757d 16 0x1390132012b0222020702030c013402]⟩,⟨2,0x7f780d34587b03cad838,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩,⟨2,0x389b1e864085cdb9f206,0x110021000111,[.raw 2 0x35fdfd5 8 0x12d020136020304]⟩,⟨2,0xf0c71ab4ddedbc03fede,0x1100100121100,[.raw 2 0x17df75f 12 0x132020b0401360135012d06]⟩,⟨2,0x5e82aeda2d2feb7fb82e,0x110012001111,[.raw 2 0x35f7f55 41 0x12d02030406d23809fb3701af3001fa2f03a92e06d22b03281127641946186413281201821112c71b]⟩,⟨2,0x22c52f708d005520ee400,0x1001001010021,[.raw 2 0x1f7ddfd 14 0x1390132012b0601310222020706]⟩,⟨2,0x190d6ea0fcdbfd35c1200,0x101001020011,[.raw 2 0x377dff5 25 0x139020536053505330a32052d052b021e02180216040f0f15]⟩,⟨2,0x24962bd28c81f064d1116,0x101001010021,[.raw 2 0x377ddfd 23 0x139020538053605350532052b021f021e021604100f13]⟩,⟨2,0x925067316280839c8c72,0x1001010121110,[.raw 2 0x1f77757 21 0xa3905350532052d052b0a23061804100a11013302]⟩,⟨2,0xbab7683d053468ff1ea,0x1110010200111,[.raw 2 0x15f7fd5 12 0x12d0222020c060137020304]⟩,⟨2,0x9bded89f30c81dc2dc5c,0x1110010201111,[.raw 2 0x15f7f55 12 0x12d0222020c020308013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14501.length) := [(0x208945558c6382cf3e0e,7,40),(0x24ba7c48dafed9427abae,13,43),(0x6c150fda1cf64a3717ca,13,48),(0x33df8348f8b91f1e6623c,13,57),(0x236571fd7030e4c525470,14,14),(0x190b408e2f5f7e75abef8,14,22),(0x6d611f4a72170167033c,14,43),(0x473f0e74ab00bac57cdb4,15,18),(0xed00445d8df5a26026a0,16,24),(0x2a9beb17e524bfd41bcd0,17,57),(0x2f98bc2034b773c141558,18,46),(0x202e6789f8c5cd037dd6,18,53),(0x1873161f1f451de7ea5f4,19,57),(0xd6ff0fde5a41751053bc,20,31),(0x7c5f7913cee891965d32,20,55),(0x7d2d857139f7b1d6603a,21,43),(0x1705b75f81f2d650e17b6,21,57),(0xd67d555107cdc394d688,22,23),(0x1cc3957ce279c9fee6e80,22,25),(0x122576f5655b5bddaf030,22,26),(0x76231b3553cf9f2cda894,23,54),(0xf0edfd9d4b1e2c6ca7f4,24,24),(0xbb7007acbe68bc540920,24,25),(0x8e9d26cecaed2bc015354,24,35),(0x3fbef813fd968caa5fb6,24,40),(0xde67c5de0d5f3d558c458,25,57),(0x7c4aba62e099b221eeb74,26,47),(0x579f555a2d77460d4e522,26,48),(0x47bb227f1a1df51a6b814,27,56),(0x8dafb6340eee42f4b5638,29,35),(0x794fa77167acb325d9f2,29,49),(0x4a30b9cf4b3f809936e86,29,51),(0x8631b1eb34e9b54c05bc,29,52),(0x5ae2043d2b07c8735018,29,53),(0x237080f79aa48a4b7a8ac,29,56),(0x3d79c897a210605096a30,30,31),(0x1c19151739e0383b58aa,30,39),(0x16424d61929d685d961d4,30,55),(0x82360856b7064e09a614,31,31),(0x1f44014e81841d936aee,31,39),(0x6def2634f010bf81dab66,32,47),(0x774b2c3a4f6b861341e10,33,57),(0xfe628b5b14a41d1b08a0,34,38),(0x20de37b1747977879fa18,34,42),(0xe3be31d49ae1b8824b2c,35,39),(0x14c68f50d8c278d30071a,35,40),(0xa3450d4d262f77e4b7c6,35,41),(0x2da64cd8b1615817cdb6,35,42),(0xa4bf148bc5f7f5d4d93a,36,38),(0xe9a2e56e335f4f9ba5b,38,56),(0x9b67898592db6524992,39,50),(0x418a4176715ceb30f82b,39,52),(0xbe0ed6ad106cbb7706c6,39,55),(0x2427d80ab915a0e303b7,39,56),(0x9bbb96e4b3829112ab6b,40,43),(0x10eea179bd5792cfa60ef,40,45),(0x37aced7c47b9d92e8f23,40,50),(0xfee80e28e77c499c7e87,40,51),(0x16c24dd91bc1f9ceb8880,40,53),(0x33e11b0c124b13f0417b,40,56),(0x263fb1e7fe48349ac025,42,45),(0x968162e4ef9cb5c82c37,42,53),(0x3381f16116188e48dc0c,42,56),(0xfdb9c7ff352d072cba9a4,55,55)]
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
theorem conclusion : AffineWireTree.Solves t14501 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14501

namespace W113Vega13.C00.N14503
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14503
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14503.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x26326,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x42f19,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x39095,0x1000100121100,[.raw 2 0x1fdf75f 12 0x1320201360135012d020b08]⟩,⟨2,98756,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13702012d020c020306]⟩,⟨2,0x1df6d,0x1102111000,[.raw 2 0x3f5f57f 10 0x137020304012d020c04]⟩,⟨2,2505,0x1101210000,[.raw 2 0x3f5ddff 12 0x13702012d0222020c020308]⟩,⟨2,35036,0x1001102111000,[.raw 2 0x1f5f57f 31 0x23370a351e3205310530052f0f2e142b0127061906180a123203501b012d02]⟩,⟨2,16255,0x1100100121100,[.raw 2 0x17df75f 12 0x132020b0401360135012d06]⟩,⟨2,31627,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013402]⟩,⟨2,28812,0x1110010201111,[.raw 2 0x15f7f55 12 0x12d0222020c020308013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14503.length) := [(5581,0,0),(7773,0,1),(6695,0,2),(8024,0,3),(8329,0,4),(8412,0,5),(8442,0,6),(5930,0,7),(7471,0,8),(8649,0,9),(7912,0,10),(7871,0,11),(7620,0,12),(0x697527,0,34),(4330,1,1),(8200,1,2),(7997,1,3),(8280,1,4),(7920,1,5),(7886,1,6),(7511,1,7),(7730,1,8),(7892,1,9),(7761,1,10),(7852,1,11),(8455,1,12),(4572,2,2),(8006,2,3),(7344,2,4),(8131,2,5),(8119,2,6),(8105,2,7),(9082,2,8),(7282,2,9),(7787,2,10),(7554,2,11),(7245,2,12),(0x90da47,2,34),(3992,3,3),(8010,3,4),(7988,3,5),(7992,3,6),(8000,3,7),(8002,3,8),(8003,3,9),(8007,3,10),(0x16f8f0,3,11),(7998,3,12),(0x1a3fa2,3,24),(0x1621cd,3,32),(0x4560e2,3,45),(0x1e3fb5,3,48),(0x1a8ee8,3,50),(0xd4926,3,51),(0x285178,3,53),(4246,4,4),(8018,4,5),(8072,4,6),(7517,4,7),(7422,4,8),(7894,4,9),(8483,4,10),(8634,4,11),(7965,4,12),(3916,5,5),(7821,5,6),(8031,5,7),(8055,5,8),(7998,5,9),(7849,5,10),(7910,5,11),(8291,5,12),(3915,6,6),(8025,6,7),(8053,6,8),(8020,6,9),(7819,6,10),(7890,6,11),(8283,6,12),(5228,7,7),(8283,7,8),(8555,7,9),(8064,7,10),(8061,7,11),(7886,7,12),(4454,8,8),(8008,8,9),(6911,8,10),(7032,8,11),(8135,8,12),(4296,9,9),(8345,9,10),(7980,9,11),(7505,9,12),(0x204b2a,9,34),(4066,10,10),(8211,10,11),(9222,10,12),(4474,11,11),(8955,11,12),(0x36b0ae,11,36),(0x1e25da,11,43),(0x179e37,11,48),(0x1d6acf,11,49),(0x3e358,11,51),(56893,11,55),(3254,12,12),(57227,16,58),(0x43fc8,24,36),(0xae532,24,47),(0x718ce,24,54),(0x91282,26,34),(25814,26,43),(0x6b8e3,26,46),(0x240f9,26,52),(0x430be,29,35),(59837,29,45),(97774,29,48),(6128,31,48),(0xb795b,34,35),(0xdbb8b,34,48),(0x353cb7,34,49),(0x192786,34,50),(94626,34,52),(0xdbb8f,34,53),(0xc0a85,35,46),(0x2d0c56,35,47),(0x3b269,35,48),(0x666a4e,35,54),(0x73d44,36,45),(40197,36,48),(0x2a3488,36,53),(0xf806a,36,55),(0x1d0e4e,36,58),(1184,39,53),(0x43042,43,45),(0x226d0,43,48),(0x119dfd,43,53),(0x30865,43,58),(0x916e7,45,46),(0x8af3c,45,49),(0x3d23f,45,54),(0x1d31f,46,53),(0x52379,46,58),(0xe481f,47,51),(0x2c9c2,47,53),(0x2d9df,47,55),(0x173021,47,58),(34518,48,49),(11903,48,51),(0xead85,48,53),(0x53a6a,48,58),(0xcfff7,49,53),(0x577e1,49,56),(1203,50,50),(0x144770,51,54),(0x21018,52,52),(0x2b54e,52,55),(0x15b078,52,56),(0xe88c2,52,58),(0x78e5b,54,58),(29252,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(211,![26,3,-1,0,-14,9,9,5,40,5,-31,-12,-37]),(794,![24,14,-40,0,8,3,3,2,-17,26,14,5,-10]),(647,![23,-40,-13,0,-19,7,7,23,19,17,-5,1,-11]),(2363,![15,-13,15,0,8,-18,-18,13,-10,0,-7,-4,40]),(126,![33,1,8,0,-5,4,4,-40,4,3,-12,-26,-1]),(583,![23,-35,-7,0,-6,-7,-7,40,-8,26,8,-11,9]),(0x1a80a,![3,-2,1,0,1,-1,-1,-1,4,-2,-2,-2,0]),(775,![40,-5,-21,0,18,0,0,-27,-21,-4,8,23,10]),(2179,![7,10,-17,0,-3,-4,-4,21,18,-12,28,23,-40])]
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
theorem conclusion : AffineWireTree.Solves t14503 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14503

namespace W113Vega13.C00.N14504
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14504
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14504.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1d884,0x1000100120100,[.raw 2 0x1fdf7df 10 0x138020135020b020706]⟩,⟨2,24714,0x1000100121100,[.raw 2 0x1fdf75f 12 0x1320201360135012d020b08]⟩,⟨2,6143,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13802012d0209020306]⟩,⟨2,0x1ca71,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x1eae0,0x110101010002,[.raw 2 0x35dddff 10 0x13302013a0207020306]⟩,⟨2,76740,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013402]⟩,⟨2,35781,0x1000110120100,[.raw 2 0x1fd77df 10 0x1380207040135020b04]⟩,⟨2,0x2210c,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,76236,0x111011020011,[.raw 2 0x3575ff5 12 0x1360135012d020b08013202]⟩,⟨2,34910,0x1100100121100,[.raw 2 0x17df75f 12 0x132020b0401360135012d06]⟩,⟨2,0x1f42a,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13702012d020c020306]⟩,⟨2,31743,0x1101210000,[.raw 2 0x3f5ddff 12 0x13702012d0222020c020308]⟩,⟨2,34213,0x1101211000,[.raw 2 0x3f5dd7f 12 0x137020304012d0222020c06]⟩,⟨2,47954,0x1001210101110,[.raw 2 0x1f77757 14 0x13a01360131020702030a013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14504.length) := [(903,0,0),(676,0,1),(1980,0,2),(1301,0,3),(1030,0,4),(1390,0,5),(1445,0,6),(1143,0,7),(979,0,8),(1013,0,9),(1732,0,10),(1196,0,11),(894,0,12),(1476,1,1),(1088,1,2),(1291,1,3),(836,1,4),(1616,1,5),(1745,1,6),(823,1,7),(845,1,8),(1143,1,9),(1836,1,10),(1738,1,11),(864,1,12),(894,2,2),(1325,2,3),(1281,2,4),(1141,2,5),(1265,2,6),(729,2,7),(828,2,8),(1057,2,9),(1352,2,10),(1997,2,11),(1541,2,12),(673,3,3),(1326,3,4),(1361,3,5),(1338,3,6),(1339,3,7),(1341,3,8),(1381,3,9),(1317,3,10),(1328,3,11),(1349,3,12),(0x23190,3,15),(0x107faf,3,24),(0x5de8d,3,26),(2437,3,32),(0x72402f,3,35),(0x1d08d,3,38),(0x17a345,3,45),(0x24b2fa,3,51),(0x25eede,3,53),(801,4,4),(1221,4,5),(1246,4,6),(2036,4,7),(1813,4,8),(1528,4,9),(1046,4,10),(722,4,11),(1524,4,12),(729,5,5),(1437,5,6),(1043,5,7),(1267,5,8),(1256,5,9),(1525,5,10),(1561,5,11),(1042,5,12),(679,6,6),(1057,6,7),(1196,6,8),(1204,6,9),(1540,6,10),(1557,6,11),(1039,6,12),(1154,7,7),(2121,7,8),(1890,7,9),(725,7,10),(639,7,11),(1950,7,12),(1219,8,8),(1791,8,9),(849,8,10),(915,8,11),(1277,8,12),(881,9,9),(1005,9,10),(995,9,11),(1642,9,12),(960,10,10),(1669,10,11),(666,10,12),(1075,11,11),(764,11,12),(0xf0c29,11,25),(0x1cc607,11,34),(0x3d0dc5,11,35),(0x3ecdac,11,36),(1418,12,12),(0x1edac,14,48),(22669,24,31),(0xdef79,24,34),(0x20d55f,24,36),(5674,24,40),(0x51126,24,48),(0x7ca59,24,54),(0xc19bb,24,58),(0x26c06,25,53),(0x2177b,29,48),(64567,31,34),(0x4aeaa,31,46),(0x1b6f8,31,48),(0x54bd4,31,51),(86449,31,53),(0x24dfc,31,55),(0x1e6f9,32,34),(0x4dd82,33,34),(53991,33,48),(0x1c6d4,34,34),(0x2a9ef7,34,45),(0x414415,34,49),(0x3ae57f,34,51),(0x7882c,34,53),(0x16148c,34,58),(29044,35,39),(91951,35,40),(0x189b7,35,46),(0x6f55ca,35,54),(0x3cb6dd,35,58),(1052,36,38),(0x227093,36,45),(0x19efe,36,46),(0x2a4632,36,51),(0x5da61,36,52),(0x36a81d,36,53),(50349,39,45),(3335,39,51),(42240,40,54),(0xac167,43,45),(0x8ccee,43,53),(0x1a9e0,45,55),(0xe4894,45,58),(0x6e2a7,46,48),(0x29bb8,48,49),(0x9d491,48,50),(0xe0b2b,48,51),(0x16c6d8,48,53),(0x29f4e,48,58),(0xdbe35,51,55),(0x640d7,51,58),(16682,52,52),(0xa0a6a,52,55),(0x84cb9,53,58),(0x4d427,54,54),(0xa615d,54,58),(0x508e8,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(448,![20,-40,19,0,-14,-2,-2,-1,-6,9,0,-2,5]),(298,![40,5,-20,0,25,-13,-13,-15,-6,-3,-6,18,17]),(1049,![22,-15,-27,0,14,5,5,11,22,-3,17,-30,-40]),(43,![14,12,14,0,-19,10,10,-34,-13,-17,23,34,-40]),(1654,![31,-40,20,0,15,-12,-12,-1,-5,-11,-9,0,17]),(1893,![30,0,-37,0,1,-9,-9,37,-18,40,18,0,8]),(1297,![15,19,4,0,-10,3,3,-23,-40,-14,18,0,11])]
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
theorem conclusion : AffineWireTree.Solves t14504 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14504

namespace W113Vega13.C00.N14507
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14507
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14507.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x5b225922aa11d808b567c,0x1001020111001,[.raw 2 0x1f7f57d 10 0x134020136012c012b06]⟩,⟨2,0xab81cc1a818d2b5b884c4,0x1001012110001,[.raw 2 0x1f775fd 10 0x134012c012b06013102]⟩,⟨2,0x64ed2292950110127d482,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x1ab66cf41aa798e64def4,0x110121000110,[.raw 2 0x35ddfd7 10 0x136012c012b06013402]⟩,⟨2,0x3a974585703d0e70790e0,0x2001010111001,[.raw 2 0x3f7757d 32 0x1340204a63504f13103a9304b2e082a022702de24461d64181e13141204f117]⟩,⟨2,0xba3443fb30f2d7627374,0x110101020110,[.raw 2 0x35ddfd7 25 0xa360f350a310a30052c02210420061d041904181415013402]⟩,⟨2,0x14aa95354f0eb95c03aaa,0x1001010121110,[.raw 2 0x1f77757 25 0x536053505340a3105300a23021d021a021904180a15013302]⟩,⟨2,0xddc964c8047037c37537a,0x2010010000111,[.raw 2 0x3df7fd5 31 0x135020f360f341e3137300f2f192e01270a1e0a1d041a061910181a12781b]⟩,⟨2,0xa29e2027e59665f2c708,0x2010010001111,[.raw 2 0x3df7f55 29 0x13501340131064b3301af30012a04276424141d32181e130a12029313]⟩,⟨2,0x1b1d79178caddffa3291e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x9ba1516e95068637cd540,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x9078f0566c39e78783986,0x1020010101110,[.raw 2 0x1ff7757 14 0x1360132012b0223080133020904]⟩,⟨2,0xeb067a2072979ca6cfd8,0x110101020001,[.raw 2 0x35ddffd 25 0x133020536053505340a3105300a23021d021a021904180a15]⟩,⟨2,0xd0ebc5ace1dbded33c84e,0x120101010001,[.raw 2 0x37dddfd 27 0x133020536053505340a310530052b1423021d0418021602140f17]⟩,⟨2,0x1c0fecd1440df5a3d2daa,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x71a2c68b9f46159f4ff64,0x110210001110,[.raw 2 0x35f7f57 10 0x13602012f012c012b06]⟩,⟨2,0x1948340c3ae899a27fa2,0x121101010001,[.raw 2 0x375ddfd 14 0x13302090401360132012b022308]⟩,⟨2,0x1b739d0359ea4127e9544,0x1010010000211,[.raw 2 0x1df7ff5 12 0x1350201340131012c020908]⟩,⟨2,0x1a541d169f07653073b6c,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x52fb610fc7291bab924ca,0x210110001110,[.raw 2 0x3dd7f57 10 0x136020130012f012d06]⟩,⟨2,0x732d448da4b57f80bb90,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14507.length) := [(0xa6fde1ef4a0417276cfe,9,42),(0x2dc3187d499c017a294e28,11,26),(0x3e9281b8023135dc33568,13,26),(0x59d4f6dd432c07dc99d1c,13,31),(0x5382ca11e8d731b364c7e,13,53),(0x6e05a2bc92e9e9862e8f0,14,26),(0xbd46295b5245fde6c765a,14,48),(0x5cffbd9666c9740356858,16,26),(0xa73c59df2d266beb7acc,18,24),(0x5c61310df4bfd9d0ecd6e,18,46),(0xbf6876580fe7977c79cd2,18,48),(0xf289a51d15ea3f44dc9c,19,24),(0x27e1c99d551b03ce42358,19,26),(0x2cab0427dff2bd013610c0,19,48),(0x1564833dd5d2f635fad4ee,19,50),(0x70d29c4f1f311e2b34620,20,35),(0xd819abd8a7a0bfeeeb1d2,20,44),(0x2389493778841bf9834e8,22,22),(0x14afb585af8934112948a2,22,45),(0x17cea1dec7933291c70486,22,53),(0x13b2fabe0912088442a14,23,24),(0x34dee08cecbf23695ae4c,24,24),(0x14d36e27ef6c127970070,24,28),(0xd3569a4ecc1437b044bd4,24,30),(0x627ee5b62d5a2a954d264,24,34),(0x188770dfde2089630a71c,24,39),(0x56bc8b65116181b3b7d6,24,40),(0xf814fc8eee0e9c1d4104,24,42),(0x20ea20f810ba58ce8a78,24,44),(0x25381a92adb0d3c660e322,24,47),(0x8ea5fb9a8c6a20e5cf4,25,40),(0x2466abe560d187c799334,26,26),(0x154b13cf997a529acf1a0e,26,48),(0x1c8fdcf7ee598d51d0c71a,26,53),(0xae8d7136c0ac32c41a48a,26,54),(0xfd8d4f3edfbea568db68,27,28),(0xc1ba264a565648fdaf304,27,29),(0x7e69043d268b002c7e2a,28,43),(0x279e1461d2f5c9d862484,28,53),(0x6260c0e4097a9945a7f4c,29,29),(0x2968cece86164290ffdf4,29,33),(0xec3c2756df9b37dda06cc,31,46),(0x796f3061813b766c6943c,31,48),(0x7e69043d268b002c7e2a,32,54),(0x5ac0f1fdda61036e634bc,33,33),(0x1744b9ddfdbf9e64cc5566,33,48),(0x127c93f29ab417a96944d2,33,51),(0x10c83e23c257e90414a9f0,33,54),(0x341f76cb43d12cd94d58e,34,38),(0x4ef5077c6e04a66108bfa,35,39),(0x163f66f910bb3df1fb814,35,40),(0x6d08770a4645241b2b1f8,35,41),(0x1a55a558911904199fa9e,35,42),(0x1f0985208841cdcb4b984,38,47),(0xa6c7271b711fb31847bf,38,49),(0xec90161b0e97cc650a1,39,39),(0x56cf775d5c5f168bfd257,39,45),(0x2169a9ab093559bc2ea34,39,49),(0x42bf16720ec34a716d3e,40,43),(0x1200efc139df0151f13c2,40,45),(0x42eb2575ed90598fef715,40,52),(0x11370f7523b44e4f31be5,40,53),(0x2be4230cd8865f76ad2d1,41,53),(0x32281a3b103e913346c95,42,43),(0x16e9c7af1aa32ba44777a,42,48),(0x17183b4005a71e0b9ca2e,42,49),(0x4d02174113fe6c6d0172d,42,54)]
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
theorem conclusion : AffineWireTree.Solves t14507 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14507

namespace W113Vega13.C00.N14510
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14510
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14510.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xc27ba6cb915ac1284a2a,0x1001012110001,[.raw 2 0x1f775fd 10 0x134012c012b06013102]⟩,⟨2,0x1e42e3d12822626cf586e0,0x2001010111001,[.raw 2 0x3f7757d 36 0x134024b3702c535323203a9310293304b2e092a012701fa24321d3c180a10640b03db1b]⟩,⟨2,0x139fae59f47b4414536ef6,0x1001010121100,[.raw 2 0x1f7775f 10 0x1380209040133020104]⟩,⟨2,0x60db9fa8e5f258e4435e0,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x1f1ea7ec9f0bf0b0e490bc,0x1000010121100,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,0x9b89bb2616e30761e795a,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x12f12c9ee74db77c663a90,0x110102001110,[.raw 2 0x35dff57 10 0x131020134012c012b06]⟩,⟨2,0xe1e0530f01f956bd384e4,0x110101001210,[.raw 2 0x35ddf77 12 0x1310201350134012c020908]⟩,⟨2,0x6f3389a26b2f92df56b7c,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x79a85ed5391ea8ebc656,0x2110101000110,[.raw 2 0x35ddfd7 36 0x4b3702c535323203a9310293304b2e092a012701fa24321d3c180a10640b03db1b013402]⟩,⟨2,0x1bb48ea7a985d9cd1d081c,0x121101010001,[.raw 2 0x375ddfd 14 0x13302090401380131012b022208]⟩,⟨2,0x121ede354ea429bea53664,0x120101010001,[.raw 2 0x37dddfd 14 0x1330201380131012b022202090a]⟩,⟨2,0x175a80d7a517adbda64fb8,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x419be779c793f6ef3e71c,0x1001010121110,[.raw 2 0x1f77757 10 0x1380209020106013302]⟩,⟨2,0x15dcf214a6ddfd779fb12a,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x136020131020704]⟩,⟨2,0x26f99272ab48ede759814,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x1c33e79ffe26292c47bd36,0x2010010000111,[.raw 2 0x3df7fd5 30 0x135021437323432314630142e01270a24101e121d1a1822120810019b19]⟩,⟨2,0xe900b89c3d00a6b51425c,0x2010010001111,[.raw 2 0x3df7f55 29 0x13501340131064b3301af30012a04276424141d32181e130a12029313]⟩,⟨2,0xbb26a9edfe8a8428394a4,0x1001001020011,[.raw 2 0x1f7dff5 16 0x137020138013301310222020902070c]⟩,⟨2,0x1143a71bef1d00e5431d4,0x110110201110,[.raw 2 0x35d7f57 10 0x1310222020706013602]⟩,⟨2,0xf43c50cc57f4028e11be0,0x1020010101110,[.raw 2 0x1ff7757 14 0x1380131012b0222080133020904]⟩,⟨2,0x15f92f0152615617c173b0,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x1360201310222020706]⟩,⟨2,0x2024b30207514975cfb82,0x1021011010001,[.raw 2 0x1f75dfd 14 0x1380133012b0209080131022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14510.length) := [(0x49c588e44b133b29886334,11,14),(0x8ac2214bc54e0961ab0e2c,11,16),(0x70f0fd08f7ab5acdb85fdc,11,18),(0x3b2102cd148748a50ea08c,11,26),(0x2b681439b31e80bb854c8,13,18),(0x3ceb304375bd90f8aff0fc,13,53),(0x3902f7e61455026520180,14,31),(0x31263ddd44fc90ebd42cce,14,52),(0x5255bc136c316fb96bbd5c,15,34),(0x4d4fa68762f977e812c226,15,49),(0xbcf7e636bb74d37e9e774,16,26),(0x3290c358aef5a7911633e,16,49),(0x4817c06a14dc89786bea40,16,50),(0x21d2e0c4933cdd3d781a84,16,53),(0x2221ebacbf1b234fff158,18,24),(0x3a0730ec669478b8b78894,18,29),(0xb4cfa0ddc6c36160835e6,18,46),(0xdcb5f19fe72462f7155b5a,18,56),(0x42d3150b400dc2840d8c82,19,48),(0x4676777a54a30ccd79291e,19,55),(0x213c5a616b5f050726ab98,20,34),(0x3aa86017c75f607c11f248,20,35),(0x1ff6f4ff049c00a79ce6f6,22,48),(0x7a7f2140128792b2b02860,22,53),(0x1d990e7d327ffae767a08,23,24),(0x4f209bac0ed45892d1d96,23,48),(0x2684dda68ab347031994e0,24,24),(0x27f6e63edd40290f39a8c,24,30),(0x17ad479aa3c47f59e125fc,24,34),(0x21cea6dd8f5e6b63caf3d8,24,44),(0x1a142b5bdca4f7d0424af6,24,47),(0x4b7208fbde00230e0d5d0,25,54),(0x633fedef3b9fd6d44ada56,26,48),(0x2c9d5f0340aabebc0d0ff6,26,53),(0x5da68289bd3981615e436,27,39),(0xd890c486e9803a85b8b4e,28,46),(0x144a7a947b3a5008d2cc9e,28,51),(0x121bbc506db30f044313d6,28,55),(0x30fcd23ffa3cd919c5b0fc,29,29),(0x14ab2be16b7aa1e4d3de50,29,47),(0x5e87f2ed145337ca54b5c0,29,54),(0x2a4d5f20b0492715ea18c,30,39),(0x8655e1d07fea004780260,30,53),(0x2184a0d1dc56405aaecee,31,38),(0x2d06613c82100390cb98,31,39),(0x4623c6e5792b7ee60ee6,31,40),(0x165c2ab85872d9f80aa1b6,31,46),(0x1193e9e50f8cd96692d81c,31,48),(0x3a41d068c51ac4fb9637a,32,43),(0x731749662d8cb030f0274,32,55),(0x172d72f24de800e9bb1ce0,33,46),(0x38a3330682ee92cae9a,33,48),(0x69a97ae89a2dda3ceb9f6,34,38),(0xb5efe96efd8e4247ae498,34,41),(0x9234e9a3d67b7a6acf7e8,35,39),(0x11a5f21865cd389032b00,35,41),(0x334b1a3d06500e47ff803,38,52),(0x2e03a110c11fec76995d,39,39),(0x551a2b2cafb82c6122bca,39,44),(0x1d3a2ce5fed1b17d6e172,39,53),(0x6e5870f331f45a010b0f2,39,54),(0xa370a3d1aaae726c032b6,40,52),(0x48e1355d485701379ac1,40,54),(0x2cc84a7fa1104bac5a281,41,48),(0x1cc4357a0dd7e8ec6c7a0,42,48),(0x7c89e4934dede6f01c18d,42,52),(0x34823b96a2290eb1ed5fd,42,55),(0x3ac92869be55ebe783207,42,56),(0x1a9b51b0f0d9340f08a4b,47,48)]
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
theorem conclusion : AffineWireTree.Solves t14510 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14510

namespace W113Vega13.C00.N14511
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14511
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14511.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x13f32d7e8578724e,0x1001010110021,[.raw 2 0x1f775fd 10 0x1370222020706013102]⟩,⟨2,0x15d8b6414f129fa,0x1001010110201,[.raw 2 0x1f775fd 12 0x1350134012c020908013102]⟩,⟨2,0x201acec975cde7b6,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x46baf69dbebbd836,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xede2d8a5444bbbe,0x1000200111100,[.raw 2 0x1fff55f 8 0x132020138020704]⟩,⟨2,0x1d904d1e27aa4c34,0x2001010111001,[.raw 2 0x3f7757d 27 0x134021e3819373c353c312330192e192c012a0a240c180a105517]⟩,⟨2,0x50e6996a7ef3fe6,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x1027d7ddcebf519e,0x111201000011,[.raw 2 0x357dff5 8 0x138020132020704]⟩,⟨2,0x61c5915a4d20f78,0x111211000011,[.raw 2 0x3575ff5 8 0x138020704013202]⟩,⟨2,0x1a7024b2db8868e,0x110101200110,[.raw 2 0x35ddfd7 12 0x131012c012b022208013402]⟩,⟨2,0x1d07e82f0e9e2f6e,0x110101001210,[.raw 2 0x35ddf77 12 0x1310201350134012c020908]⟩,⟨2,0x1e9e368fe0fab16c,0x1001001010021,[.raw 2 0x1f7ddfd 10 0x1370201310222020706]⟩,⟨2,0x47d891d208a05aa,0x1010010001211,[.raw 2 0x1df7f75 12 0x1350134013106012c020904]⟩,⟨2,0x405eadfa2d4096e,0x2010010000111,[.raw 2 0x3df7fd5 30 0x135021437323432314630142e01270a24101e121d1a1822120810019b19]⟩,⟨2,0x10e700d131539d70,0x2010010001111,[.raw 2 0x3df7f55 23 0x135013401310605381933233001270a240c180a133c0f]⟩,⟨2,0x51a8ca1c19c961e,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x1360201310222020706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14511.length) := [(0xb29a8a16a8b860,3,41),(0x8e49ecfe6ab54130,7,28),(0x5431394ed82b1368,11,14),(0x2b1d5672e6c8db2c,11,18),(0x845c2638548e3c38,13,35),(0x7c5a4f00c4cf1b2,13,48),(0x884db28a85f95d92,13,52),(0x3089f0d5467edc1a,13,53),(0x1ea202fb3a77e72a,13,55),(0x6aae1abe0a6b2834,13,56),(0x53bb21244c644c36,14,52),(0x433401a5e8be1b38,14,53),(0x48bc7e0c05a1f330,15,34),(0x45520da915a2145e,15,52),(0xbf1de02dd5703bc,15,53),(0xad97fdd3ac20b02,15,55),(0x50ed1c6dd15fa35e,16,48),(0x4257279cfa46f6d8,16,49),(0x3215cc08a1e18d96,16,51),(0x25a23783529b4478,16,53),(0xa5642d22b7a89c4,17,34),(0x17bf12f102a1cfc0,19,34),(0x32c5e65bd4e4a3f4,19,48),(0x8be4ba0557bfeb04,20,34),(0x7f1c3cc9271b80,21,52),(0x3a59667bd53ee540,22,52),(0x204c08dedc7d30cc,22,53),(0x77c799ec42f08bc,23,24),(0xdf70d3333b63d38,24,25),(0x127d2c6d8e767c68,24,30),(0xb805aa852ab708,24,34),(0x8048ce597becd238,24,36),(0x98b0905d1bf46ec,24,39),(0x22da736d48e0c96,24,42),(0x674e0b1916e959e,24,44),(0xb406f518b641e018,24,47),(0xb3bc34c85a75e82,24,54),(0xd933dafd5d44ebc8,24,56),(0x1b52fb85d37daf94,25,29),(0xade3d5370bd9048c,25,35),(0x97b86083a76589bc,26,48),(0x8f85d63c5d9bdae,26,52),(0x75b7a22f2c01b960,26,53),(0x47a4f1fc7094fb7e,26,56),(0xf1f8e7e332616b04,29,35),(0x9bb1f8d5589ac80,29,36),(0xba3f9fd82cf90e,29,39),(0x1766af88ddc1f1f4,29,43),(0x6cca34c186dc9dfe,29,47),(0x41406a60bfdf7ada,29,49),(0x7cb717e2252b08e2,29,54),(0x3ccb42cb068f29a8,29,55),(0x7bef16fa3533d1b2,29,56),(0x3bcf9d722a113600,30,43),(0x3db53155a948a8,32,36),(0x7e817c0f726ca4a,32,43),(0x204b58185e0ff700,32,46),(0x81edf24b4b130580,33,34),(0x22d94d72ec5fcf5a,33,46),(0x11150ff638e898ec,33,49),(0x23dee97f61aa9408,33,53),(0x60681d1c3dc5d42,34,40),(0xa65bb14fdb2497c,34,41),(0x2c2a1ea5d83a0e68,35,39),(0x24d4768312276ac,35,40),(0xab83cf1deb7f91f0,35,46),(0x3ccf20444a0742b,38,55),(0x2b0e429d19566d,39,44),(0x12c9123b72de65f7,39,45),(0x127cd1cb34332641,39,49),(0xb7e17bb8e5ce316,41,49),(0x2a30d34fc68998ab2,45,56),(0x2a8f9553f0013f3b,46,46),(0x753e68b0c38854c4,46,49),(0x5b94ae1910c75e03,46,51),(0x5cbd3d9625601306,46,55)]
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
theorem conclusion : AffineWireTree.Solves t14511 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14511

namespace W113Vega13.C00.N14513
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14513
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14513.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x8a4cd12ab604a8,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x327d913a8287d4,0x1001010211001,[.raw 2 0x1f77d7d 12 0x134020131012c012b022208]⟩,⟨2,0x6cbd3403319ebc,0x110102001110,[.raw 2 0x35dff57 25 0x1310205370a360534053305300a2d052b0419041802171915]⟩,⟨2,0x1e3b051c64718e,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x4eb8de57eee302,0x1001010121001,[.raw 2 0x1f7777d 21 0x1340205380a3505310530052c021e041d04180a11]⟩,⟨2,0xc382c82e2cdba2,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x3cee396791d242,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x87c4090412220,0x110101020110,[.raw 2 0x35ddfd7 21 0x5380a3505310530052c021e041d04180a11013402]⟩,⟨2,0x45bcdbfa8fa48c,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x220cd298ae3efa,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x849c24ce0ed6e8,0x110001021011,[.raw 2 0x35fdf75 35 0x1380203a93501c83002c52c012a0d29012601c8225a1d501b0a1a03fe18281508b319]⟩,⟨2,0x509ed65860fd7a,0x110110201110,[.raw 2 0x35d7f57 8 0x137020104013602]⟩,⟨2,0x5edceeb13f27cc,0x2010010000111,[.raw 2 0x3df7fd5 26 0x13502323832300a2e03271e24041e0a1d221804132212019115]⟩,⟨2,0x81770e79b7e38,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x136020104013702]⟩,⟨2,0x3d4bc1ddbb8a34,0x1021001010011,[.raw 2 0x1f7ddf5 23 0xa380a360a3505310530052b041d041802140f13013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14513.length) := [(0x35bd127636340ec,3,53),(0x47fd0ebf46ad2f6,7,47),(0x12b7d236bb8e2a4,9,16),(0x20c21ce20d2b5e,9,39),(0x6b4674c3971dd18,11,11),(0x2036eaa2ee974a0,11,14),(0x363f8c212fe5a36,11,47),(0x3942f87f2e317f0,11,53),(0x3b62719a5f7284,13,49),(0x139166ad4c8cb72,14,53),(0x1da2d58b6b4e958,16,35),(0x3012e375b3dac60,16,49),(0x46e237cf7099d4,16,55),(0x53b5a3a5fafa3a,17,48),(0xb16aaaf93e6040,18,29),(0x3d1edc00a291a8,19,29),(0x115edef1a463828,20,56),(0xa0cc9ae76c6e10,22,29),(0xbd5e49200bdbc,22,34),(0x19f4ea640ba8f76,22,53),(0x36e5d6d9b0a2fd0,24,34),(0xcc97722c4fdee,24,39),(0x6f34f6d55e7bfe2,24,47),(0x6bbdbc18ca3944,24,48),(0x58e327941e62f1e,24,49),(0x123d26d7ab68bc,24,50),(0x4f699eb79f5a24,24,53),(0xb91f8385465b7c,24,54),(0x50ea690c12ee30,24,55),(0x3410bcaac428d0,25,43),(0x6c834d39f19aa2,25,54),(0x1ceec83684cba8c,26,34),(0x3e810cd3aa71c38,26,48),(0x18e5a43d1d9e0dc,26,53),(0x456982185cc2ca4,29,34),(0x382ccb7427a6d8,29,35),(0x5f7bbbd7280dac,29,43),(0x5f9af9baf66626,29,47),(0x25c70c6beb2a288,29,49),(0x41da811aa923e4,29,53),(0x2d545d15e037d8c,29,54),(0x76eb8cbc8df5f8,29,56),(0xabcf18030fd1088,34,56),(0x8064c29cdae6b1c,35,36),(0xc4783d05bfbef2,35,39),(0xeb542e1ecacd9e,35,46),(0x3dbd3bd6cc19ee0,36,54),(0x369567e041e4674,36,55),(0x4353e8d5033d6a,39,45),(0x117a203f0f5218,39,48),(0x135c4851bead5d,39,53),(0x108ecb40ee8946,39,55),(0x1a6f890d932683,40,52),(0x108365fc3e0de8,42,52),(0x2037a5c17b0db71,43,48),(0x4af6a8c6154e1ea,45,47),(0xbc54d833813ce8,46,48),(0x86589d0c8103b6,46,49),(0x2ca74bd4d11c7da,46,56),(0x4fef8b9d2ec5f62,47,48),(0x41a9c509ca8ebd2,47,53),(0x2dc45ce43d684f5,47,55),(0x33fee83930fee05,47,56),(0x1e2b73be9958961,48,48),(0x1d538d95d3af17e,48,49),(0x1da5d2e8bacd9e5,48,50),(0x1d822d777f8e490,48,56),(0x83b5fc0bd844ce,49,55),(0x6c1170b1c9fdc05,49,56),(0x21afeaf094df507,50,50),(0x33a9b3ebafadc29,50,56),(0x4f3be3f789c00c7,52,52),(0x8624b3aa796e5a,52,53),(0x7135ce52cc7730,52,55),(0x47c4fec2c0b0ec1,53,56),(0x6525034f17a9bc,55,55),(0x2892c87e7e10eac,56,56)]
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
theorem conclusion : AffineWireTree.Solves t14513 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14513

namespace W113Vega13.C00.N14514
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14514
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14514.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x604647caf00,0x1001210101110,[.raw 2 0x1f77757 12 0x13801340131020108013302]⟩,⟨2,0xd9176b7c3f8,0x110101200110,[.raw 2 0x35ddfd7 27 0xa38143619352331192c0127142428232822081e0e1d3c17013402]⟩,⟨2,0x3153f63a3f8,0x110101001210,[.raw 2 0x35ddf77 12 0x1310201350134012c020908]⟩,⟨2,0x1cb900fc514,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x48a07db471c,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x8afe8a5fe0,0x1001010110201,[.raw 2 0x1f775fd 12 0x1350134012c020908013102]⟩,⟨2,0xfc0c56341e0,0x1001012110001,[.raw 2 0x1f775fd 25 0x5370a360534053305300a2d052b0419041802171915013102]⟩,⟨2,0xa0cd63405c4,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x3c55edd5ec4,0x1001210101100,[.raw 2 0x1f7775f 12 0x13801340131060133020104]⟩,⟨2,0x2ecd387b88c,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x4dc7ebe4c10,0x110201010001,[.raw 2 0x35fddfd 12 0x13302013801340131020108]⟩,⟨2,0x180351e584c,0x110110201110,[.raw 2 0x35d7f57 8 0x137020104013602]⟩,⟨2,0xbbe2adddec,0x2010010001111,[.raw 2 0x3df7f55 38 0x1350134013106029338058a3001e12e01e12c09290b2701c82401821d6e185a136e120adf17]⟩,⟨2,0x4dc7ebe4c10,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x136020104013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14514.length) := [(0x11ce22109da0,1,26),(0x38a734a6c048,3,31),(0x248e4b2642a8,7,43),(0x1090977e780d0,7,56),(0x53d893628670,9,16),(0xd71b46068f18,11,11),(0x54fca6513b8,11,14),(0xe8fada30458,11,33),(0x547e443d3b84,11,49),(0x80ab06212f0,13,34),(0x544f0b4ab4c,13,49),(0x18e8dafcd290,13,56),(0x121ae454ac98,14,53),(0x1888e353564,15,52),(0x61c8617f360,15,53),(0x6d246a3f4138,16,35),(0x22031dfae910,16,49),(0x23cfc3994fd8,16,53),(0x4ee07165914,17,48),(0x9f2dc769210,18,24),(0x19d08c45cde4,18,52),(0x279d675076f8,18,53),(0x9b6bdd9e672,19,29),(0x11e641326df4,19,48),(0x7ef43f9ddac,19,52),(0xb4523917878,20,48),(0x1b16f9fea8,21,48),(0x1798e6d19b5e,22,29),(0x57fa33e4fe0,22,53),(0xa0d4cdfc5128,24,34),(0x1a2f7d21e78,24,36),(0x256a9596910,24,39),(0x59c8b281e3c,24,43),(0x5fc09aeef204,24,47),(0x1219fffd25c,24,48),(0x12e875f44aa0,24,49),(0x230f3086a00,25,25),(0x29f461f9630,25,29),(0x2628922f3ec,25,48),(0x29cd46729de,26,29),(0x338dd3c9a678,26,48),(0x8ff1f9929fc,26,52),(0x39e4a17cfb7c,26,53),(0x18a372face6c,28,48),(0x1e5c4a4936e8,29,35),(0xfa3fede663b,29,45),(0x2436dd159c2,29,48),(0x52cee6daedfc,29,49),(0x97fecc2610c,29,54),(0x33d39a1dd39,29,56),(0x10beab5b020,31,52),(0xf182000acc,31,53),(0xc51419a8820,32,36),(0x181a2a9585c4,34,45),(0xa59375f4aca0,34,51),(0x1d5cae31d238,35,36),(0x72800257964,35,39),(0x24d1b1367034,35,43),(0x107446dca4e0,35,46),(0x26d4dfb348d8,36,49),(0x12587bf838c,39,43),(0x25d768fa23e,39,45),(0xc123231548,39,48),(0x1a6683e152e,40,52),(0x74456d8440,40,55),(0x346bcddc186,41,48),(0xc0e07cfcc38,43,43),(0x4bd7e704c8dc,44,49),(0x3912b4b5f194,45,47),(0x3e6dc1af35da,45,52),(0x1286656c07de,45,56),(0x3f9698187478,46,49),(0x3b69f1c46e40,47,51),(0x58acb725fc80,51,51),(0x30f6cbb00548,52,52),(0x1a72d93a7e4,52,55),(0x14a0ea1f597e,53,55),(0x2a5130200c28,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t14514 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14514

namespace W113Vega13.C00.N14517
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14517
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14517.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2054f,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,20636,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020137020704]⟩,⟨2,0x2c6a4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x29a72,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x24877,0x110102001110,[.raw 2 0x35dff57 10 0x131020134012c012b06]⟩,⟨2,30550,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,84357,0x111011020011,[.raw 2 0x3575ff5 8 0x137020704013202]⟩,⟨2,69236,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1350132012b06012d02]⟩,⟨2,50430,0x111001020011,[.raw 2 0x357dff5 8 0x137020132020704]⟩,⟨2,0x1ae7c,0x101101011002,[.raw 2 0x375dd7f 12 0x136020132012d012b022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14517.length) := [(1967,0,0),(2493,0,1),(2412,0,2),(3762,0,3),(4046,0,4),(3078,0,5),(2879,0,6),(3104,0,7),(3356,0,8),(3875,0,9),(2663,0,10),(2939,0,11),(2837,0,12),(1699,1,1),(3789,1,2),(3469,1,3),(2815,1,4),(3187,1,5),(3202,1,6),(2929,1,7),(3459,1,8),(2642,1,9),(3322,1,10),(3442,1,11),(3034,1,12),(0x103de3,1,49),(0x6dfa9,1,50),(0x179ee2,1,51),(2049,2,2),(2508,2,3),(2192,2,4),(3240,2,5),(3424,2,6),(3296,2,7),(2824,2,8),(2364,2,9),(3683,2,10),(3411,2,11),(3575,2,12),(1299,3,3),(3692,3,4),(3110,3,5),(3312,3,6),(2454,3,7),(3050,3,8),(3642,3,9),(3355,3,10),(3379,3,11),(2439,3,12),(0x1c1f12,3,34),(0x7eae1,3,46),(0x1a6d03,3,50),(2149,4,4),(3069,4,5),(2982,4,6),(2482,4,7),(3507,4,8),(4048,4,9),(2851,4,10),(3209,4,11),(2255,4,12),(0x2e4c8,4,49),(0x131dff,4,54),(1592,5,5),(3154,5,6),(3262,5,7),(3115,5,8),(3083,5,9),(3189,5,10),(3121,5,11),(3327,5,12),(1585,6,6),(3166,6,7),(3296,6,8),(2927,6,9),(3210,6,10),(3250,6,11),(3219,6,12),(2338,7,7),(2476,7,8),(3020,7,9),(3015,7,10),(2435,7,11),(4649,7,12),(0x86225,7,43),(0x252c28,7,49),(0x16a169,7,54),(1642,8,8),(3371,8,9),(3359,8,10),(3485,8,11),(2509,8,12),(1915,9,9),(2768,9,10),(2972,9,11),(2821,9,12),(1644,10,10),(3384,10,11),(3098,10,12),(1809,11,11),(2512,11,12),(0x12e9e2,11,36),(0x14f875,11,49),(0x5bc10,11,50),(2343,12,12),(0x2b1ad,13,43),(0x27431,13,49),(34440,14,35),(0x253e4e,16,35),(0x25efdd,24,34),(0x18268f,24,36),(0xa6420,24,43),(0x96301,24,47),(0x5da85,24,48),(0x6c2fd,24,49),(0xfd946,25,34),(0x26285,25,43),(0x5777d,25,48),(0x1f240b,29,35),(0x451cc,29,36),(48998,32,48),(0x74dec,34,43),(0x4fcffd,34,45),(0xa6b3e,34,46),(0x7903f,34,50),(0x13d032,34,51),(0x29d77c,34,52),(0x4ea3e,34,54),(0x16c0b8,34,55),(34552,35,39),(0x1b6b98,35,43),(0x90b2e,35,46),(0x152fda,35,48),(0x1e53e6,35,50),(0x1043ae,35,54),(0x3c16f,36,45),(0x86438,36,46),(0x103c7d,36,49),(0x289955,36,51),(0x1b7d0c,36,55),(10923,39,51),(0x1d9367,43,45),(0x92726,43,48),(66344,43,51),(0xbb9db,43,52),(0x172262,43,55),(68744,44,54),(0x9573d,45,48),(0x2efde,46,46),(0x59113,46,49),(0x4522d,46,51),(0x73552,47,51),(45673,47,52),(0xbf4da,47,55),(0x13a126,48,50),(0xa6b02,48,52),(47606,48,54),(0xcff1b,48,55),(0x2b078,49,50),(8854,50,53),(0x3559e,50,54),(0x1fd8f,51,52),(0x66c40,51,53),(82426,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(8242,![3,2,1,2,2,-3,-3,-1,-3,-2,0,4,4]),(417,![26,17,8,18,16,-27,-27,-14,-30,-16,-3,40,39]),(337,![23,-7,-26,22,37,-5,-5,-35,17,22,-6,10,-40]),(572,![36,-33,40,-1,-13,-5,-4,-5,-33,-17,1,15,4]),(31244,![2,2,-4,4,4,-2,-2,-4,-2,-2,4,2,3]),(41242,![1,0,-2,0,-2,0,0,4,1,-2,1,4,-1]),(1461,![33,-31,-34,-2,19,-1,-9,40,-13,28,-23,-31,28]),(2008,![11,18,-10,-40,-4,1,10,-3,-19,7,12,1,-1])]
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
theorem conclusion : AffineWireTree.Solves t14517 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14517

namespace W113Vega13.C00.N14518
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14518
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14518.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x6262df101ed064e8,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x7317834a537f00c,0x110201010001,[.raw 2 0x35fddfd 10 0x1330201370209020106]⟩,⟨2,0x1467c6ae852d7a46,0x110201010011,[.raw 2 0x35fddf5 10 0x1330201040137020904]⟩,⟨2,0x27506140394e5f0,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x2afedfd342a5c23c,0x1000210101100,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,0x28abf85f1bc3c20,0x1001210101100,[.raw 2 0x1f7775f 10 0x1370209040133020104]⟩,⟨2,0x12bcf5ccdbbef25e,0x1001210101110,[.raw 2 0x1f77757 10 0x1370209020106013302]⟩,⟨2,0x4109feff6b9213a,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x10f00536ff98d334,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1350132012b06012d02]⟩,⟨2,0x8bfa9e841cd2ca6,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013702]⟩,⟨2,0x90325266ce05362,0x110102001110,[.raw 2 0x35dff57 10 0x131020134012c012b06]⟩,⟨2,0x1fb5382aa866ee66,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x7d6b2a9df86a2b2,0x110101200110,[.raw 2 0x35ddfd7 12 0x131012c012b022208013402]⟩,⟨2,0x20ef955fdab8e194,0x1001012110001,[.raw 2 0x1f775fd 10 0x134012c012b06013102]⟩,⟨2,0xceaa93755720d44,0x101101011002,[.raw 2 0x375dd7f 12 0x136020132012d012b022208]⟩,⟨2,0x6fa66e5bed1b832,0x101101211000,[.raw 2 0x375dd7f 12 0x135020132012d012b022208]⟩,⟨2,0x11f6842821d6ac24,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x2db1546c74bea0,0x1010010200111,[.raw 2 0x1df7fd5 12 0x132012d012b022208013502]⟩,⟨2,0x508cb4823b9ed96,0x1010010100112,[.raw 2 0x1df77d7 12 0x132012d012b022208013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14518.length) := [(0x1128f08bb8428b104,3,13),(0xe61b8d1e902c428,13,22),(0x80f2a591b7864da6,13,48),(0x41a7bd627622b044,13,49),(0x7a22f7fb380f3dea,13,55),(0x13ecf769d28ca6d4,14,22),(0x276c68e0811b40,14,39),(0x3a6c87c9056a2366,14,45),(0x29a6d11fbddb2f8,15,22),(0x68210acf5aa3f6c,15,35),(0xa3fd4edcb9ab9506,15,52),(0x68210acf5aa3f6c,15,54),(0x14d3688fdeed97c,16,26),(0x717894a022794654,16,45),(0x34108567ad51fb6,16,46),(0xbf546b465532c74,16,49),(0x6e378c49a7a4269e,16,50),(0x1ff7bb97936fe034,17,35),(0x1e5c1b547590ec50,18,35),(0x4eb8b0ab926d67da,18,50),(0x2b6fa5677dedc720,18,52),(0x5f769676b8eb82a,19,50),(0x9b2b986212607ab0,20,35),(0x118c5ebadd0366c,20,48),(0x1518e306dbf32436,20,49),(0x13a99113bfee48ac,21,29),(0xec07f9f68e0369c,22,22),(0x2049afb029eed02a,22,45),(0x85fc32ee05743e2c,24,29),(0x186ac71d4b61009c4,24,34),(0x509b4ca84651c42,24,39),(0x171c0bb0031de4e,24,42),(0xbcd4283d655dc576,24,43),(0x39e0adbf8e7bc62,24,48),(0x5c7e1fa037fc4082,24,54),(0x256cf57b26e4a5240,24,55),(0x1ec3e9b2b78e2444,25,29),(0x9180b119054ee44,26,26),(0x58f6de304c3f6650,26,48),(0x3fa08b898d6395c,26,49),(0x3212aef3c5ae59dc,29,29),(0x9a60a71473e85d80,29,32),(0x118346f204b82c94,29,44),(0x1a937754fb3bc2dc,29,54),(0x1338a7b664a193ee,30,49),(0x275c3252ad9bc3fe,32,47),(0x5c8b6de98e986dcc,32,49),(0x406dd54eb4adf558,32,54),(0x190374f37789f2258,32,55),(0xfc2365e0556e20b0,33,34),(0x3ca8bba97126beb4,33,35),(0x631017025b3b1d2e,33,49),(0x490d8cf18ec5f202,33,54),(0x2a09ccf1c8b52434,35,38),(0x2bb2daf6086b89da,35,41),(0xd0e9d06509b8610,35,42),(0xb9925f264223be,38,48),(0xccc035b13c98de,39,45),(0x81281f7ad4e133f,39,48),(0x7ff408b3e1b0f6a,39,49),(0x6c1770764a62d45,40,45),(0x3a16bf2a268c225,40,51),(0x3b26f019ce42911,40,52),(0x5a29941fbab4509,42,45),(0x56a030a118850ed1,51,51),(0x2b374ae93e761cde,51,54),(0xa1116d02839f709f,51,55),(0x750bd18e8b78f093,52,52)]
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
theorem conclusion : AffineWireTree.Solves t14518 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14518

namespace W113Vega13.C00.N14522
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14522
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14522.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3070642c6fd735faec8,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x283b2b6ba25090464b2,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x5c7d10a4727e6d01b10,0x120101010001,[.raw 2 0x37dddfd 12 0x13302013601340131020908]⟩,⟨2,0x126e683a82c45e06e62,0x1001010121001,[.raw 2 0x1f7777d 25 0x134020f3905380a3614310a2c02210a1d021b0218040d1e15]⟩,⟨2,0x2bf8144f7c9f630916a,0x1001012110001,[.raw 2 0x1f775fd 10 0x134012c012b06013102]⟩,⟨2,0x2561fcfa5dacd0bd710,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x456c5121602097830e,0x100102111100,[.raw 2 0x37df55f 10 0x1340131012c06012b02]⟩,⟨2,0x12b0194d99810314990,0x120100111100,[.raw 2 0x37df55f 14 0x13901330131022202090a012b02]⟩,⟨2,0x1232cef5a677be6c70c,0x101101211001,[.raw 2 0x375dd7d 8 0x135020004013602]⟩,⟨2,0x1ceafc70f571e50568a,0x110102001110,[.raw 2 0x35dff57 10 0x131020134012c012b06]⟩,⟨2,0x1c941a7a59d8284d012,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x9a7dd4a73363e426c4,0x110101020110,[.raw 2 0x35ddfd7 25 0xf3905380a3614310a2c02210a1d021b0218040d1e15013402]⟩,⟨2,0x81332ffe723d41d18a,0x2110101000110,[.raw 2 0x35ddfd7 12 0x1380131012b020b08013402]⟩,⟨2,0x1d0bedee0be017cfd70,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x1380135012b0601340131012d06]⟩,⟨2,0x2f4d142a154eb13515a,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1350132012b06012d02]⟩,⟨2,0x6697f303c7d9bf55bc,0x1001010121100,[.raw 2 0x1f7775f 10 0x1390209040133020104]⟩,⟨2,0x117477cb679b741c5e8,0x1001010121110,[.raw 2 0x1f77757 10 0x1390209020106013302]⟩,⟨2,0x32edf9dfec8e17334e2,0x1020010101110,[.raw 2 0x1ff7757 12 0x13601340131060133020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14522.length) := [(0x1a5ebfbae1af626e3ac,11,26),(0x27908b785f149cca438,13,47),(0x3853a5eb097014119fc,14,14),(0x111577041eb4558a0d0,14,26),(0x7aa6287c269dbd677b8,14,34),(0x3ba43fc9116fb22faa,14,52),(0xdf2a832aa8b7b77e02,14,55),(0x567cf6f126306a7287c,16,57),(0x8afff3c3429cfe09c98,17,34),(0x4ca02baefe81d3d011c,18,29),(0x5cd0742d271a922b96,18,54),(0x39c8ba4b282f159834a,18,55),(0x1f6548c4ebe8389b21c2,18,57),(0x4e4c33b7914e8d82e5c,19,29),(0xbe0bee6477a82db8640,19,48),(0xa37425598710a07af20,19,57),(0xfb9cb95371277179504,20,35),(0xbf94cff62371772b5f8,20,56),(0x2bf25458dfd8bd7864a,22,43),(0x39ba9efbcec308f2282,22,48),(0x18e58321b22c516d3e4,22,54),(0x638612de5e2caa3cefa,22,55),(0x1b536ce42c83b6a3af4,23,34),(0x125d1f851ddeb22866c,24,25),(0x16569bd7d3fa86f82750,24,34),(0x4441a4f51062fb1de8c,24,36),(0x2269e9b7968df3bf0f0,24,51),(0xa22ca12cdb398861366,24,53),(0x918c65692e94ef4dfc,25,25),(0xff73a8934ba57f014c,25,29),(0x914396659056a1257c,25,55),(0x1e0fc8e1d04d19afdca,25,56),(0x29971119e52f4af12bc,26,34),(0x21d892fe8ec18e98980,26,48),(0xbc19a1e53c16506ec8,26,54),(0x41366ac28aa45126ece,26,55),(0x177222da5d34854d06a,26,56),(0xf73fd0186ee9874570,27,27),(0x34e216677cb0a2491ba,27,53),(0x1ce419cfad7c13e2096,28,51),(0xf994fe3e0070879204,29,29),(0xa3464dd1e6e45cf7608,29,35),(0xcd6bd4ac1bc8546eee,29,47),(0x9912b5144d000a1f82,29,48),(0xa5b86967913fcfcf402,29,51),(0x399faf53b57c862c404,29,56),(0xf7dd4782da3119eb608,30,36),(0x5d716923d0145e05836,30,56),(0xecb100857d9e59a58c,31,31),(0x4ca1a7408dde50215c4,31,45),(0x10884d7b594bdd419cc,32,49),(0x3567f673659620ad5ca,32,56),(0xa7b44f6a70c90c67fc8,33,49),(0xc0c1f82abcbd5998606,33,55),(0xc8ebc2d481bb4a01ea,34,38),(0x143e47892ceb80a48b4,34,39),(0x4bf59d5b757def5c7c,35,39),(0x1bcad3e6e248d0b734b8,35,55),(0x9a9d2c3d9e7570acfa,36,38),(0xd512259ef0b8abbc1,39,39),(0x10bb39f90766b0bb4d7,39,43),(0x26c5c750579f799c57b,39,53),(0x776a95dc14b9ebc617,39,54),(0x1d9fc7d6f729a4b3ad3,40,52),(0x12c7d79d88cc6e8653b,42,52),(0xa9f0dca39cc6bda734b,43,48),(0xd5f06013f6c2337ac2,43,54),(0x326ae017f3a4ec7c07d,45,55),(0x591ac14a472ecc330f6,46,46),(0x4238a1afd5fa88206cd,46,49),(0x9512667eb0c6d79ba01,46,50),(0xd89329532d3a3aa3ea0,47,57),(0x723aa29c6aac5126de6,49,51),(0x2ed084c3b91e869521bc,51,53)]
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
theorem conclusion : AffineWireTree.Solves t14522 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14522

namespace W113Vega13.C00.N14524
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14524
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14524.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x103104fb4b3cef662b10,0x1001010111002,[.raw 2 0x1f7757f 15 0x13402013901380131012f022d020b]⟩,⟨2,0xa727f1bedea99257644,0x110101000112,[.raw 2 0x35ddfd7 15 0x13901380131012f022d020b013402]⟩,⟨2,0x152fc3de17fa86d1a2c,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x7bd36cd39faede09d00,0x110101200110,[.raw 2 0x35ddfd7 25 0x143905380f360a310f2c0a230220041e021602132315013402]⟩,⟨2,0x36a93a0f9ed7ba96d20,0x110101001210,[.raw 2 0x35ddf77 12 0x1310201380134012d020908]⟩,⟨2,0x2afdc6ec3ed0c8ec44c,0x110101000211,[.raw 2 0x35ddff5 15 0x13901380131012f022d020b013a02]⟩,⟨2,0xa24c037eb84faa6d330,0x110101020001,[.raw 2 0x35ddffd 8 0x13302013a020104]⟩,⟨2,0x22046ac266bcba7ea6b8,0x1001010111200,[.raw 2 0x1f7757f 15 0x13a02013901380131012f022d020b]⟩,⟨2,0x5a4b4ac6ce788cc2760,0x1001012110001,[.raw 2 0x1f775fd 10 0x134012c012b06013102]⟩,⟨2,0x113c6bd450db26af2884,0x110102001110,[.raw 2 0x35dff57 10 0x131020134012c012b06]⟩,⟨2,0x1d58416dde883ecc0708,0x120101010001,[.raw 2 0x37dddfd 12 0x13302013601340131020908]⟩,⟨2,0x1b94dff7c2c1b6783508,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x4f0e38ff85e9bda5a9c,0x1001010121110,[.raw 2 0x1f77757 8 0x13a020104013302]⟩,⟨2,0xd9b13a92f511ffa83f4,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x1380135012b0601340131012d06]⟩,⟨2,0xe8f321237a8ae28b110,0x101101210001,[.raw 2 0x375ddfd 14 0x1390134012c0601360134013106]⟩,⟨2,0x13c426f7b439ad6377c,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b02013a01330131022208]⟩,⟨2,0xa0689d6753982f612dc,0x1021010101110,[.raw 2 0x1f77757 12 0x13601340131020908013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14524.length) := [(0x389ba593328b0ae3e228,11,14),(0x61aad29f702c64c9f890,13,35),(0x17edb3b64151b8626af0,13,43),(0x19d862d03bce17855944,13,48),(0x16b9dde14c12fff321c0,14,34),(0x2f621771efff6c7d6588,14,45),(0xeeaf897c263b01aac60,14,52),(0x209396d43c1e8101130,15,47),(0x1e611c8d0a2f2d4ea1f8,15,50),(0x48d783e975ffaf95a44,15,56),(0x33810d3bec76df7314b0,16,45),(0x1491fde8fd77d970fb30,16,50),(0x8dfb7d0a3728d8ec36c,17,54),(0x42ea850cc584e8e921a8,18,45),(0x13b976d3e8457a0f19cc,18,46),(0xbff4fb4612d4159cac,18,48),(0x90be8157d60e44c40f8,18,54),(0x912cd966df515df1a2c,19,45),(0x380e36b8d4acb3c0df40,19,48),(0x2453cfc6ec1bdc972d48,20,48),(0x9748ad9a6bbbbdb89f4,21,55),(0x13eada7fb333f48b8128,22,52),(0x3e9753d3f031e07543ec,22,54),(0x2c18039b7e854a97f64,23,48),(0x15aa95ed055fcc60934c,23,54),(0xde59dc89f85dc134768,24,34),(0x7b0d7fd5e7f53caf89b0,24,36),(0x64297f2c0eead2d4d28,24,39),(0x2a1616d624747d82fb20,24,48),(0x72f5067251d64eb3ff4,24,56),(0x3c8378a42b17e57d0c8,25,25),(0x120e1d805b95afda75d8,25,29),(0x9c1a2719884944c4ec,26,26),(0x36aa64a28ac7bbf2c434,26,48),(0x39f51ad6ac75b0d22a06,26,52),(0x52bb6727637477fd7834,26,55),(0x145f955ae16bbe7e1458,27,54),(0x49ae50742d12c598870,29,29),(0x192fe61b55db59a7ba14,29,48),(0xe09c79c946e7b338214,29,54),(0x21862db1c4ba158850c0,29,56),(0x7b29b6e4432362d7970,31,31),(0x16e71277ac721df7c3bc,31,45),(0x63100e2cf77d7653e500,32,36),(0xfbd0e03fdfd4d091704,32,55),(0x600c577e20522553528,32,56),(0x8676598b3bd1a8deb24,33,46),(0x70b37aba1c0de277578,33,48),(0x319d7753a45ef54b6814,33,49),(0x3b70fb496ad93dcef64,33,50),(0x38daf263c7a3df7f8834,33,55),(0x99dda499e66570c42a8,34,38),(0x63f3b2e19b2dabbd3c,36,38),(0x2a056a0d06a096da48f8,36,44),(0x44fd9c13ced29aafb26,38,52),(0xa768695fc009ee001b8,38,57),(0x401960af84bcf96856,39,39),(0x225b3921b3e5fcadb24,39,48),(0x1f4cac396be87a18b80,39,51),(0x3c358abb7079f33b98,39,53),(0x88486805bf2e56dd82e,39,54),(0x9491fa5cba4934631,40,40),(0xa3173acf8924abe100,40,51),(0x67c1dcf2470752894f1,40,52),(0xaba2c75204e1f88ade4,40,53),(0x222a967b31a4aeb23d0,41,48),(0x90bfc62ff93b8a2ac,41,51),(0x86f41ad5978054a2738a,45,49),(0x60d665b12c4aa79f3d02,45,57),(0x3f5ab46a6f436a6a705e,46,46),(0x3b280141a65eeefa4dd2,46,51),(0x576b373be802298782e8,47,54),(0x2ac225605d8c96019abc,53,53),(0x3460ff2b2be60bad0e94,53,56),(0x336e86297da4082c39e2,54,57)]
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
theorem conclusion : AffineWireTree.Solves t14524 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14524

namespace W113Vega13.C00.N14525
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14525
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14525.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x129aeb82f26e650,0x1000210111100,[.raw 2 0x1ff755f 8 0x132020704013902]⟩,⟨2,0x9caac19a1f6ca4e,0x1001210110100,[.raw 2 0x1f775df 41 0x4f13802de3602de3401af3001af2c0b290426461d02c01b281a049218460d0cc019013a0134013106]⟩,⟨2,0xafd41b7fed058e,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x2411b6108aeb682a,0x120101010001,[.raw 2 0x37dddfd 12 0x13302013601340131020908]⟩,⟨2,0xce24c755d07d7f4,0x1001010110201,[.raw 2 0x1f775fd 12 0x1380134012d020908013102]⟩,⟨2,0x2f59936c3b8258c0,0x1001012110001,[.raw 2 0x1f775fd 10 0x134012c012b06013102]⟩,⟨2,0x7c1e3e8d4078f19e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xa90457ed62d8522,0x1001010111002,[.raw 2 0x1f7757f 15 0x13402013901380131012f022d020b]⟩,⟨2,0x158565b6621cf192,0x2001010111001,[.raw 2 0x3f7757d 29 0x134020f3a1e38053723310530052e0a2b0219021804100a0e020d2d19]⟩,⟨2,0x1a22924091e7aae,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0xf36fa8fed45361c,0x110101001012,[.raw 2 0x35ddf77 16 0x13a013401310601380134012d020908]⟩,⟨2,0x4ab966a278009634,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x31d051b86a1d454,0x110102001110,[.raw 2 0x35dff57 10 0x131020134012c012b06]⟩,⟨2,0xf36fa8fed45361c,0x110101200110,[.raw 2 0x35ddfd7 31 0x643a23384136323101a52c042746230620141e281d2e160613028919013402]⟩,⟨2,0x10b1d6876ac88fc2,0x101101210001,[.raw 2 0x375ddfd 14 0x1390134012c0601360134013106]⟩,⟨2,0x628352832709c6c,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201350132012d06]⟩,⟨2,0x94227bac077f860,0x1010012000111,[.raw 2 0x1df7fd5 10 0x132012d012b06013502]⟩,⟨2,0x14a8968d62d77844,0x1021010100110,[.raw 2 0x1f777d7 12 0x13602090401340133013106]⟩,⟨2,0x1071a348bd642eec,0x1021010101110,[.raw 2 0x1f77757 12 0x13601340131020908013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14525.length) := [(0xae3c04768782be4,3,40),(0x24db43c51ddb6db8,9,39),(0xb1db40ea514f6a0,13,13),(0x284288e5205d1f94,13,22),(0x6131b0b7a4334f24,13,35),(0x2572f3712fed8bfa,13,46),(0xb2de73a3442c38d6,13,48),(0xddcb0c530e29b3de,13,52),(0x14ca2ab4813e5391c,13,58),(0x17f862313c22a65c,14,14),(0x7ab5d855ce3ec5ec,14,45),(0x3e9e8b7d2d74a5dc,14,52),(0xa22ecb199842b32,17,48),(0x7fb0474b36119376,18,45),(0x2e7118b8efe2d4c4,18,48),(0x13caf89485a063a6,20,54),(0x25dbe7eac6e3ea50,22,26),(0x67aab9277f162034,22,45),(0x3e3de8e6faf3f48,22,48),(0xafe11347692aa76,22,54),(0x5f3f98128e72a4c,24,28),(0xbeabbca70d8e922,24,39),(0x174aa6a01fc9c20e,24,40),(0x447183308cc5b46,24,42),(0x10650b1881c0a4da,24,44),(0x4ada8f3d31eb8dd6,24,53),(0xbeddaa81d8656eb2,24,56),(0x299c479502eff458,24,58),(0x24a7ff56e7ce14e0,25,29),(0x7d8bd4323f81304,25,32),(0x1693fe4b317b7f94,26,46),(0xcbb5deaa9c37312c,26,48),(0x73b2379894064962,26,54),(0x174cc6f35e148fbc,29,29),(0x8d11347d88b7268,29,30),(0x1e21736045e9aa7c,29,32),(0x624c121bd190de6,29,46),(0xfe5ef11e043901e,30,46),(0x36b69863f0413da2,30,51),(0x570230f28cee239e,31,45),(0x2a31d7730b67af1e,32,46),(0x3a9a443e99573a5a,32,53),(0x139dd927d9ec2f8a,32,55),(0xcf66d066d5cf13a2,32,58),(0x4f748fb9a0bbd926,33,46),(0x5ba3fe5943833430,33,55),(0x5c96332d4030df34,33,58),(0x237706212171723e,35,39),(0x2192973e293e465a,35,40),(0xde9b6287614efe6,35,41),(0x61a5bc7c639c7fe,35,42),(0x9d26cb9df58bfd3,38,54),(0x2b920d9f253eb18,39,45),(0x28590d0eaeecbb2,39,48),(0xc65c5ebbec7e1e2,39,49),(0x82d7db8f43a68f7,39,54),(0x4e74e76d1c21d2f,40,45),(0x15633b6bc8451d6,40,48),(0x550418332323376,40,52),(0x63d47fac6bd86c9,41,48),(0x14b2cf02488a76f,41,54),(0x49a9aa9f2f6b29e,42,45),(0x9dadb9fdbcf2421,42,48),(0x7d3acf0470429b8,42,54)]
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
theorem conclusion : AffineWireTree.Solves t14525 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14525

namespace W113Vega13.C00.N14526
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14526
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14526.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xa074b0b8d6ff208,0x1001012110001,[.raw 2 0x1f775fd 10 0x134012c012b06013102]⟩,⟨2,0x59c0254bb50b8368,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x49aec4ab1ff0d5a2,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x6d3e005977e1d850,0x2000100111100,[.raw 2 0x3fdf55f 10 0x132020137012d012b06]⟩,⟨2,0x538da8616ea0e778,0x110102001110,[.raw 2 0x35dff57 10 0x131020134012c012b06]⟩,⟨2,0x4b22667de0fc2272,0x120101010001,[.raw 2 0x37dddfd 21 0x1330205380a3605340a310530021d041804160f11]⟩,⟨2,0x1896ee382e599b16,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x51bf6e96e90eb35c,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1350132012b06012d02]⟩,⟨2,0x6fc3f52ad9778dfa,0x1021010101110,[.raw 2 0x1f77757 21 0x5380a3605340a310530021d041804160f11013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14526.length) := [(0xaf366254dfe8a5f4a,0,54),(0x145afb5817b92e3e0,1,29),(0x2a2ff4ef107d3efc8,1,48),(0x11224fecc30d1f064,1,51),(0x37d959e0826055afe,3,50),(0xf2666e7ab697f682,4,51),(0x88cfaa3c8928a8c0,7,51),(0x5e2e082adde3b60,11,26),(0x2e9f71559b8192688,11,45),(0x6933ddb7243a17e4,14,26),(0x51fa99dbe0f02d58,14,34),(0x6c52d94827aae5c6,14,45),(0x7294899f3e0b0b8,14,50),(0xb13fa02c25b23850,14,52),(0x3d496a8b84eeacfe,14,54),(0x15ceaf90ad354aebe,14,55),(0x19f6bd752115d67a8,16,49),(0x2632a59896936b74,16,56),(0x25668589fd5dbd74,19,48),(0x5b29e661f230984a,19,54),(0x136322496dc079f1c,20,48),(0x10c6cf5b784320c84,22,34),(0x46f6e5118a671772,22,49),(0x37bca852e08b482,22,50),(0xdcdab2f1b55ca730,22,52),(0xeb8f10448432312,22,54),(0x64fef0b5bd69b8854,24,34),(0x451710b181621d7ac,24,36),(0x200f136cbff3983a,24,39),(0x3c19eda9d45afd6,24,42),(0x12b34db876ddc0038,24,43),(0xfc3b9746538cb356,24,47),(0x265b688c8d52e410,24,48),(0x4c40f6b2235188cc,24,53),(0xbed3c81523a7e232,25,48),(0xc6aa66cb184ea0a,26,55),(0xe6d4891e20d6b2c,29,29),(0x713904fc64cb8b98,29,34),(0x7256c7938b1d26f8,29,45),(0xadf9f80521f23f52,29,48),(0x448e2f5f82523c42,29,51),(0x999879ce054abbc,29,54),(0x1a06f87100ec7a04,31,49),(0x3d27918200d1d2ba,31,56),(0x1eb82d5c10e80f74,32,34),(0x1f888f9e66bc7756c,32,36),(0x6e0996f28f90dfc2,33,50),(0xbe16c73e08191850,33,55),(0x1f2a2b4110a3100d6,34,54),(0x60d396e88cfc5e1e,35,39),(0x3ee4b776a147e9ea,35,43),(0x1ed3fb5f95b865162,35,54),(0x78fa1a3ec4a039e5a,35,55),(0x1bbc5e6c6a3aa30a6,36,51),(0x9ab0b69abd01fbd,39,48),(0x6ff54bc26264f48,39,49),(0x17efab7ebe517db4,40,56),(0x9c6ea2304b314b,42,48),(0x1379438ec523a789,42,56),(0x13e9d2d76f91a9805,43,48),(0x39fc55ea1f609f83,43,49),(0x38877cb122c77bf02,43,54),(0x22144546cc6fef300,43,56),(0x6813eeb407306adf,45,55),(0x189e7f25ae375a839,46,49),(0x1ae0852b3ae7af8c0,46,50),(0x6e218a4869aab858,47,52),(0xcd6675d8cc5176a7,48,54),(0x1dc1063c7901d9e90,48,55),(0x213e96816164ab913,49,54),(0xd86cd3d497ce3701,50,52),(0x15ae800d5d6cf46b7,50,55),(0x1acba00f3c7cf2a87,50,56),(0x37b7040981857953d,51,52),(0x26f3e81973fcae60f,51,53),(0xabd4a9e78d9f1e75,51,56),(0x1ad12ef71fab97676,52,52),(0x4de736db473ec1373,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x87cf15ccf5cd288,![1,-3,3,2,-4,-1,1,0,-1,1,0,1,4]),(0x4b80e17e412e28,![31,-40,-12,28,21,4,14,-3,-2,-31,0,14,-20])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t14526 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14526

namespace W113Vega13.C00.N14529
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14529
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14529.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x4b2f1d7dcb7d1e1d5f6ea34,0x120101010001,[.raw 2 0x37dddfd 12 0x13302013601340131020908]⟩,⟨2,0x5657d80c5b38d0e0f2b827a,0x121101010001,[.raw 2 0x375ddfd 12 0x13302090401360134013106]⟩,⟨2,0x204d1a369d7b1a8e2bccb28,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x1dbaf200031f85d20fb3a8e,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x124cb8fe2947c0c0a426190,0x1000100121100,[.raw 2 0x1fdf75f 14 0x13202013901360133020902070a]⟩,⟨2,0x5c07bfed9878ff5201f515c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x30d49560777b1e1acc72b26,0x1001010121110,[.raw 2 0x1f77757 34 0x381393238039a36192c072714212820141e0a1d018c1a01cc18460d05ad19013302]⟩,⟨2,0x15436aae276d3d57fcb53fa,0x110102010001,[.raw 2 0x35dfdfd 29 0x133027d3901c8374b347d323230012a0e271e1a141914180a1201fa17]⟩,⟨2,0x644281d4f725de1549f710,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,0x185cef857df96a6cd4f675e,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b02053905350a3205300a2c0a230220061f02181913]⟩,⟨2,0x2b9e0acdbf84b8670e2e68,0x1001012110001,[.raw 2 0x1f775fd 33 0x1c83701fa347d3301c830322c032a02284619321832171415140e04a619013102]⟩,⟨2,0x4387668560f837c231c03ba,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x2a8a348976128c5c683c4fa,0x101101211001,[.raw 2 0x375dd7d 27 0x53905370a350534052f052c0a22021f021c021b04121917013602]⟩,⟨2,0x345dd93614880ce9a128bce,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x18bf0a7600510ef104ac6f4,0x1001001210001,[.raw 2 0x1f7ddfd 14 0x1370130012f0601310222020706]⟩,⟨2,0x830af7e0ff680108baa7c96,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1350132012b06012d02]⟩,⟨2,0x2898562b1bba1dcb4e15be,0x101101011021,[.raw 2 0x375dd7d 21 0xf3905380a24021f021d021b021802121411013602]⟩,⟨2,0x3426a3c20e0f1b3d3ec3b94,0x1001010121001,[.raw 2 0x1f7777d 25 0x1340205390a36053305320a31052d052c041d0418020d0f15]⟩,⟨2,0x42255ce52ee0a1c7538781e,0x111001020011,[.raw 2 0x357dff5 14 0x139013601330209080132020704]⟩,⟨2,0x15d40a07a90135d9054716c,0x1020010101110,[.raw 2 0x1ff7757 12 0x13601340131060133020904]⟩,⟨2,0xe6a7756836519ad0e2847a,0x10011000211,[.raw 2 0x3df5ff5 10 0x137020132020b020906]⟩,⟨2,0x82fe691ac24b0609cb1afc,0x1010010100120,[.raw 2 0x1df77df 21 0x136020f3905380a24021f021d021b021802121411]⟩,⟨2,0xb2c3c13e0b27d549c4c72e,0x110112001110,[.raw 2 0x35d7f57 12 0x13102070401370130012f06]⟩,⟨2,0x290a711bc1dae649d463572,0x110110201110,[.raw 2 0x35d7f57 14 0x131022202070601370130012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14529.length) := [(0x37f98b61ff13f07fc658ddc,14,14),(0x9b9e2a717e184b716119426,14,45),(0x64b0d51b5aaa4a154d1c126,14,48),(0x658fc5e3822c0cfaea4df14,14,52),(0x74f6baaa7a7b26af5b646ca,14,54),(0x5ddfac60d7aa366a13316b6,14,55),(0xfa2c3ca2540c15fa55f97e2,15,57),(0xa728694e7bd3f75e53f1e20,16,16),(0x2c12d48f3713198a4b93ce8,16,22),(0x6c532c388b296bec6c8a316,16,46),(0x11c38821dc3204055bbe513a,16,50),(0x550e6f83c41dd48c9435948,16,57),(0xae805ef71497db0a9fbead0,17,48),(0x668bfa912cf88c3efda9472,18,46),(0x12b5aed19daf754b1d9a0f60,18,48),(0x86acbd2643fcbbd73bbc432,18,50),(0x157848cdec788c4c8e9ec8,18,54),(0x3f595f7a2ccec83457c7ddc,18,57),(0x5acc0e3f8d794cfc67fb3b6,19,57),(0x2fbf9b72ef5c2f53531c178,20,48),(0x38381a8aef4e3c58be49970,21,57),(0xe62097c6e992c49f7b3f70c,22,48),(0x4686156dfea0e624080d3b6,22,52),(0x2ca966086e1b7edc7f87354,24,24),(0x1904fa028465d04567607f8,24,25),(0x176b5800c6a6e2c6929ae42,24,42),(0x84eeb20d153479da07d2d52,24,44),(0xf4ee7282c735f1a4caa774c,24,53),(0xe737fd7b37f35825958c60,25,43),(0xaa1289affe112a794cc9b8,25,47),(0x11d012f5b0e764c5bf6119a,25,56),(0x6b7839001f3df738f659e48,27,34),(0x753f94c3f734b110d139cfc,29,29),(0x79a6b32ec5fb25dc5ef62,29,39),(0xaf045243a86f0bfc7e03c18,29,44),(0x192e81c5968e0191f6cc44b6,29,48),(0xe37992fa4093452f433136e,29,54),(0xf74d987187646d338a37c92,29,55),(0x98271a19fa47d7a9cfa8fa8,30,51),(0x513a6b07430c888a1b7b630,31,51),(0x2c613f414397065b0c1732c4,32,36),(0x121f2ed987d2c51f470ddd0,32,46),(0x25e4feb7e0e6839e3de2ae4,32,47),(0xb24fcdadefc66d9b92c7716,32,51),(0xb98270fa120f8e0367fb0a6,33,51),(0x171da061345a5995d8f5425e,33,57),(0x3f5fa1a39ddf452cfba1a4e,34,38),(0x43f0918150e1c4638254e60,34,42),(0x26c12094c98931e10beddec,36,38),(0x1a3cc3627d77503668a7921,38,47),(0x339e7c48415bfb8b3ad55d,39,43),(0x132f5d3d87d9d53f8b8560e,39,48),(0x28e70efa7a02137cf859b82,39,49),(0x16f758a9c9f39998fc979b7,39,51),(0x303d33e0b4e9469d58cd652,39,53),(0x3ddf73f47425f083402ffca,39,54),(0x3d61b47dac1274b15bd628e,39,55),(0xe92ed3bb963c449d54d934,40,43),(0x12ed9a93febf60cd21e6ef1,40,51),(0x20c0360e63b3cc21b624bd1,40,52),(0x6676295d123e2d78ef606a,40,55),(0x18eb772065fd796fa2a400d,41,57),(0x1e5c20c24b3245266f9c04e,42,51),(0x1f345ac482b35ee17108435,42,54),(0x25954084b28ba3e36ac2a42,42,55),(0x3239fe2b18c43bb1d11571c,42,57),(0x7956bc89e210eda48036512,43,48),(0x2dfdcd86d8c724f42c5ce61b,47,54)]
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
theorem conclusion : AffineWireTree.Solves t14529 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14529

namespace W113Vega13.C00.N14532
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14532
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14532.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xb043e1ce7627387c0,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x3b6ba6e25504b770c,0x1001010121001,[.raw 2 0x1f7777d 14 0x13402013b013a0131020b02070a]⟩,⟨2,0x312079ead2d378826,0x1000100121100,[.raw 2 0x1fdf75f 10 0x13202013b020b020706]⟩,⟨2,0x35b289ea0201782e6,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x6ec20a7ed85ac7a6e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x7e3cb7a6dcd311e8,0x1001012110001,[.raw 2 0x1f775fd 33 0x1c83701fa347d3301c830322c032a02284619321832171415140e04a619013102]⟩,⟨2,0x69785b3e9b696093a,0x120101010001,[.raw 2 0x37dddfd 10 0x1330201360209020306]⟩,⟨2,0xb8528605c05494d38,0x110101001210,[.raw 2 0x35ddf77 12 0x13102013a0134012d020908]⟩,⟨2,0xa836c7e71f55756e,0x110102001110,[.raw 2 0x35dff57 33 0x1310201c83701fa347d3301c830322c032a02284619321832171415140e04a619]⟩,⟨2,0x5cacc6e895fa51a70,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x3187f8405b5abdad8,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13a0135012b06012d020304]⟩,⟨2,0x6232dbd63c6e676a,0x111011020011,[.raw 2 0x3575ff5 10 0x13b020b020706013202]⟩,⟨2,0x4cdd649d788bfb286,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x196c99b366c4b8e1a,0x101102111000,[.raw 2 0x375f57f 8 0x135020137020c04]⟩,⟨2,0x39d648d6aeb9db9e0,0x1021010101110,[.raw 2 0x1f77757 10 0x1360209020306013302]⟩,⟨2,0x1ea2f8d181cfb2df0,0x1101211001,[.raw 2 0x3f5dd7d 12 0x1370135012f060136020b04]⟩,⟨2,0x2619b3bd218df7be2,0x101101211001,[.raw 2 0x375dd7d 10 0x135012f012d06013602]⟩,⟨2,0x1256b50ab1658700,0x110012001111,[.raw 2 0x35f7f55 12 0x12d020304013a0135012b06]⟩,⟨2,0xcff630eb30b4ba962,0x1020110101100,[.raw 2 0x1fd775f 10 0x139020304013b020b04]⟩,⟨2,0x3db2f901cacd874c,0x10011000211,[.raw 2 0x3df5ff5 10 0x137020132020b020906]⟩,⟨2,0xc2ad0ee5811dc78,0x110112001110,[.raw 2 0x35d7f57 12 0x13102070401370130012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14532.length) := [(0x2a3fae07825fbfb368,11,14),(0x1c8684131728f06530,11,22),(0xc3db542c39229f30,11,26),(0x27559a967ac423040,13,34),(0x15aeb74295a4e8eb88,13,52),(0xf6a12c6fd7624dd4,14,26),(0x1d741b719ffba69208,14,35),(0xb85f8569d4f7d4fca,14,45),(0x1595884dccc0229a12,14,48),(0x14fb59b683ba4fca64,14,52),(0x809ab84fc1401bf4c,15,49),(0xa7d10b58f126d8410,16,34),(0x18a8409d9fddab1334,16,35),(0x327726c1e2c9b4d1e,16,48),(0x4239c5de7cbc8264c4,16,49),(0x2befd791b6ee3cd51e,16,52),(0x15d2c7198e7e55f2,16,54),(0x2781564aca0238fc,18,48),(0xa9c4594dd2c552e88,19,48),(0x1238e53beeb2ee1b16,20,48),(0x159676a79b48b96056,22,52),(0x8c472bd4268606ad80,24,34),(0x1d2640b1e751fa7f8,24,39),(0xab8ab80d08be05d1c,24,43),(0x5b1592715474ad4098,24,47),(0x134999214616031ed4,24,48),(0x174356dd575190f0ec,24,49),(0x173873fc5c6c092378,24,55),(0x369b0dc206de1a14,25,58),(0x1f3a4452b4c94c978,26,34),(0x153ac51e65d1bdbd56,26,58),(0x70235b74979ccb574,29,49),(0x6dad98619d531490a,29,53),(0x1a663d5ebad8c10304,29,55),(0x192d6ef84a0c02e802,29,59),(0x76c8124e98e264986,31,46),(0x3fe9201af5c7445a4,31,48),(0x491c3b0beb76f3c538,32,36),(0xd621ce4bf3b5a148,32,47),(0x1f7c788dccaff2cc4,32,56),(0x5e976e503d26c4914,34,39),(0x61b85bc543e328814,34,41),(0x4ba9ff70ae6c553e,34,42),(0x3c52d684e2ec0a9ba,35,43),(0x14603cfe106adf90ec,35,46),(0x376caeb07dbf9f0ff2,35,47),(0x284522e917f905b92,36,46),(0x19c11f17f6ef9674,39,39),(0x3246b986bd7d5381a,39,48),(0xd07373b1ac4436d8,39,53),(0x2088ccd55990b426e,39,54),(0xab075d2eaad590425,39,55),(0x1e10b5d1b4ca66785,40,52),(0x173bbccb97716ec01,41,49),(0x352ddd145da654710,43,54),(0xdd63aa950fa43f45a,43,55),(0x4b6c3a5d606eb26e66,45,47),(0x4eb72d627fb7defea,46,46),(0x2a50ed207f3f0de62e,46,48),(0x3550489490a5cf20ea,46,49),(0x1bf46c9fd6efec1043,46,52),(0x1a8557836a4b3f6be8,47,54),(0x11caf59589f177b121,47,59),(0x41b5986a9f51a34d6f,48,56),(0x1e89042f72705e3d38,49,58),(0x77767aac27c4074d,50,50),(0x8a012ceee6603be46,50,58),(0x2e2cc0ebe35bd13021,51,53),(0x42e7ecd2f92ce59088,53,53),(0x14e0afbef85df2f9e,54,56),(0x3655f7fad672542d2,56,59)]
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
theorem conclusion : AffineWireTree.Solves t14532 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14532

namespace W113Vega13.C00.N14533
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14533
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14533.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x60c6408f1b50,0x1001210101110,[.raw 2 0x1f77757 12 0x13b01380137020908013302]⟩,⟨2,0x9a5ff41ccbc6,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x226d26703a00,0x1001210110001,[.raw 2 0x1f775fd 23 0xf3b0a3a0a3705350f340a2b0a22081d02180f13013102]⟩,⟨2,0x3e5f648e68f6,0x1001012110001,[.raw 2 0x1f775fd 33 0x1c83701fa347d3301c830322c032a02284619321832171415140e04a619013102]⟩,⟨2,0x1b2789270273a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x27a9698f30f0,0x2100100111100,[.raw 2 0x37df55f 8 0x132020b04012b02]⟩,⟨2,0x17caa98f9e8e,0x1100210101100,[.raw 2 0x17f775f 19 0x13b0205380a37052f052b0220061d02180f0f]⟩,⟨2,0xb3f8c4098dd4,0x1021010101110,[.raw 2 0x1f77757 10 0x1360209020306013302]⟩,⟨2,0x7e874df27902,0x110102001110,[.raw 2 0x35dff57 33 0x1310201c83701fa347d3301c830322c032a02284619321832171415140e04a619]⟩,⟨2,0x6731492cff88,0x110101001210,[.raw 2 0x35ddf77 12 0x13102013a0134012d020908]⟩,⟨2,0x41496e619eaa,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x1a4dc4866a52,0x1020010101110,[.raw 2 0x1ff7757 10 0x1360203040133020904]⟩,⟨2,0xb3228f6dba6,0x121101011001,[.raw 2 0x375dd7d 10 0x1330209020306013602]⟩,⟨2,0x686b56db1008,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13a0135012b06012d020304]⟩,⟨2,0x6760ce1bfb9c,0x101101211001,[.raw 2 0x375dd7d 10 0x135012f012d06013602]⟩,⟨2,0x6b207fe0bc88,0x110201010001,[.raw 2 0x35fddfd 12 0x13302013b01380137020908]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14533.length) := [(0x2220cb92d7e0,3,40),(0x33e91024c6b3c,11,14),(0x46cf0fdc5ff80,11,26),(0x1880f6d27e84e,13,43),(0x11208e4954a7a,13,48),(0x3d32014ef230,13,56),(0x8ab7d6486976,13,59),(0x61000cd145b8,14,14),(0x2617dd0a4eef6,14,52),(0x184609d52610,14,54),(0x9a85d936a2aa,16,49),(0x2571aa09ac90,16,52),(0x25b6840028130,17,34),(0x3b5886c87d68,18,52),(0x7f950aee4fca,19,48),(0xc3b9e91bd8e0,22,48),(0x194a9a97ddbfe,22,52),(0x1ce79aa30a5ae,22,54),(0x95e14bd54234,23,34),(0x12e2dfb47a24a,23,49),(0xa960d7b8110e0,24,34),(0x36fa7956bfc,24,39),(0xb0a2ab52447d6,24,43),(0x226fd013a588c,24,47),(0x2f83cf9cab6a2,24,49),(0x756c91aca486a,24,53),(0x45c129d9930ee,24,55),(0x5184afb11c8ea,24,56),(0x10f0604ce1f52,24,58),(0x707a5f2c4d636,24,59),(0x55e65af8f8b8,25,34),(0x21e272df12b82,25,48),(0x16a08d13594f0,26,34),(0x595ed959e106,26,59),(0xad0f794a656,27,48),(0x5b8f5c500176,27,55),(0x5b3f51f072b3c,29,35),(0x63943198e846,29,48),(0x297e93e2febe6,29,55),(0x290aec60957c4,29,56),(0xdda22fbeb2d4,31,48),(0x47bbc2e6b3e0,31,49),(0x31b6efb12d210,32,59),(0x79250b37e3ac,34,38),(0xc9f0fce3972a,34,39),(0x3a5a9465e7f6,34,40),(0xc64cdc1ff7102,35,43),(0xb8e27b7bc2d7,39,48),(0x8068b5c63cf2,39,49),(0xb6777589c1cc,39,55),(0x495cbdf2e08c,40,52),(0xc5001b3f731,40,55),(0x5d33b754c1b,41,55),(0xfdb0946fb18,42,52),(0x231f3507b7484,43,45),(0x1bcd3f00016b2,43,48),(0x143f325b8698,43,54),(0x5e232c8052462,45,56),(0x52de4946af0ee,45,59),(0x8d38b0533633e,46,49),(0x214e71c3e7a5,46,50),(0x447708c867525,46,52),(0x197b32f7adb7e,47,54),(0x2c87d36e2c826,48,52),(0x50811cdcb2aa5,48,56),(0xdc4980a5e9ec,50,50),(0x36d40e23a5091,50,51),(0x2008c6db756fa,50,58),(0x4b9ae26fcd568,51,51),(0xc5900a1c1aadc,51,53),(0x508ba01052fb2,51,55),(0x1095c72556639,52,59),(0x5cd380e32745e,54,56),(0x3167f37ffad5f,55,55),(0x1b4413f78c815,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t14533 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14533

namespace W113Vega13.C00.N14534
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14534
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14534.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xba81ec81e65e7eda2,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x10965c87aef2b995a2,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x46cc3f8755a25c388,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x1a2e25cfd58972e7e,0x2100100111100,[.raw 2 0x37df55f 8 0x132020b04012b02]⟩,⟨2,0xb2deed9fcb1cbe15c,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x77d328935704a4f44,0x110102001110,[.raw 2 0x35dff57 33 0x1310201c83701fa347d3301c830322c032a02284619321832171415140e04a619]⟩,⟨2,0x77bba5d1f23e8666,0x1001012110001,[.raw 2 0x1f775fd 33 0x1c83701fa347d3301c830322c032a02284619321832171415140e04a619013102]⟩,⟨2,0x90109a4fceb0a8598,0x120101010001,[.raw 2 0x37dddfd 21 0x13302053a0a3605340a310530021d041804160f11]⟩,⟨2,0xa77ca7267a040de7e,0x1021010101110,[.raw 2 0x1f77757 21 0x53a0a3605340a310530021d041804160f11013302]⟩,⟨2,0xa4da148eda09f921c,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x6df37cf04a57a0df0,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x9a5955806828e3972,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1350132012b06012d02]⟩,⟨2,0x19bb69328c2fe693e,0x101101211001,[.raw 2 0x375dd7d 10 0x135012f012d06013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14534.length) := [(0x9555b69647e826a198,3,46),(0x4ada75b83048e9d92,13,48),(0xb8c1cc75dca029c4a,14,48),(0x637ebaf01637ca06e,14,52),(0x176b45e403568fe692,14,54),(0x817fdd709aeecf89a,14,55),(0x6505808bbe0f256e,14,56),(0x46067eaf9259d6e78,14,58),(0xe569f0a0e04ff6ac0,15,36),(0x7a755e57ad7380b8,16,35),(0x42cc71b67c1399b71a,16,49),(0x48eae7d53f5998a06,16,50),(0x1747b32e91c8d54efa,16,55),(0x8d1f45184b69fbacc,16,58),(0xa20073e97fd2b0c14,17,48),(0x1b10b70a1259cc9a0e,18,48),(0x13e93d2f997d4714ce,19,48),(0x2e95952dd7e8d6b4,19,54),(0x391d263bb0f2bcebec,20,48),(0x8ad26dbb831f51648,20,58),(0x2250d547af3ffe53fc,22,34),(0x13fe46315aab2af370,22,48),(0x382c0bcb6a3a613a2,22,58),(0x6dd229b5fc1adb587c,24,34),(0x72edc503d759db8df0,24,36),(0x301ba448c39f8393e,24,39),(0x70d5a7e603e05fe,24,42),(0xfd61ba67bfae69c04,24,43),(0x5e1855c0794ff54060,24,47),(0x72933fe04b812b14,24,49),(0x1d0a1e1d57ee587fc,25,29),(0x1429e49e5b62e1716,25,51),(0x6ef57fa85495361930,26,34),(0xa31a0593ae251c640,26,43),(0x1e15ad9c7ed9d27e24,26,47),(0x42cbf20ba8219080,29,29),(0x4ea2d03d798260b97c,29,36),(0xb9b45340e5fb7ca4,29,43),(0x1f0824701d98b97410,29,48),(0x5c9a2ca3e4ccf956,29,49),(0x173f4e12a2196edf1c,29,53),(0x2c0ead0cb20a09a99c,29,55),(0x1cd11cf6bfa5189d20,29,56),(0xbe7065f42f94eeec4,30,49),(0x6bac9f0ecd9f4053fc,32,36),(0x1130782af0427ff758,32,56),(0x8888b3ec287aa1d02,33,49),(0x3f4cbb1341c907ca,34,38),(0x518cc576df799c4e6,34,39),(0xb82c30a2ea1714ce4,34,40),(0x6ca8d697fe85c181a,34,42),(0x9cbcc0069c8885c632,35,46),(0xd521bf26d575db01a,36,46),(0x192f3c5ebf716c9f12,36,51),(0x45cd7ace7cdf3a94,38,58),(0x4040e5b5e047f0db3,39,48),(0xa01e9cd19fc3dc2d1,39,55),(0x407eeb163e4fd68f,39,58),(0x234eb160783f9af2f,40,58),(0x18e32094a77c92723,42,54),(0x7d5930696d77bb229,42,58),(0x37b1fd76913053ffe7,43,55),(0xe9881b3907036e1d8,46,46),(0x5b911d5c25a4484ff1,46,52),(0x262a36ff83bc581436,46,56),(0x35bfbfc122cb0f93b2,46,58),(0x26ee053cfa607752de,47,54),(0x4eabcf10933c3b6b4b,47,55),(0x5e32764d6eab0f0aa5,47,58),(0x1920670a504dac9ef3,48,48),(0x22ba7b607fa0e74496,48,56),(0x12da52b8fbab1eb1a4,49,53),(0x9fb94779bfda2fe4f,49,56),(0x405bb916110cb9f8c4,51,51),(0xb6c55c93c0d28f7a,51,53),(0x4de6f37e7c19fdff7,51,56),(0x4e428f4aa7a5285c05,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xa342391e0eeba3da4,![2,2,1,1,1,-1,-1,-2,-1,-1,0,2,4])]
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
theorem conclusion : AffineWireTree.Solves t14534 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14534

namespace W113Vega13.C00.N14535
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14535
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14535.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,93542,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x32c69,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x1a5d9,0x120101010001,[.raw 2 0x37dddfd 12 0x13302013601340131020908]⟩,⟨2,20934,0x110102001110,[.raw 2 0x35dff57 21 0x13102053805340533053004190218021702151411]⟩,⟨2,80344,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x3c26e,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,12039,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x1a33c,0x110110201110,[.raw 2 0x35d7f57 14 0x131022202070601370130012f06]⟩,⟨2,70707,0x1021010101110,[.raw 2 0x1f77757 12 0x13601340131020908013302]⟩,⟨2,52758,0x101101211001,[.raw 2 0x375dd7d 23 0x53805370f35052f0a22021f021d021a04121413013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14535.length) := [(5294,0,0),(10321,0,1),(10467,0,2),(9775,0,3),(8665,0,4),(9605,0,5),(8527,0,6),(10480,0,7),(9667,0,8),(10205,0,9),(10327,0,10),(9164,0,11),(9010,0,12),(4673,1,1),(10478,1,2),(9692,1,3),(9538,1,4),(9242,1,5),(9436,1,6),(9861,1,7),(9770,1,8),(9822,1,9),(9316,1,10),(9607,1,11),(9387,1,12),(0x1a8f1b,1,34),(0x102112,1,48),(0x20d83,1,56),(5025,2,2),(9784,2,3),(9244,2,4),(9345,2,5),(8801,2,6),(9601,2,7),(9132,2,8),(10218,2,9),(10224,2,10),(10021,2,11),(10097,2,12),(4833,3,3),(9602,3,4),(9599,3,5),(9675,3,6),(9661,3,7),(9592,3,8),(9904,3,9),(9638,3,10),(9737,3,11),(9701,3,12),(4686,4,4),(10250,4,5),(10320,4,6),(9915,4,7),(9807,4,8),(10479,4,9),(9538,4,10),(9343,4,11),(9359,4,12),(4880,5,5),(9985,5,6),(9602,5,7),(9949,5,8),(8812,5,9),(9445,5,10),(9523,5,11),(9582,5,12),(5338,6,6),(8984,6,7),(9585,6,8),(9512,6,9),(9371,6,10),(10174,6,11),(10396,6,12),(4960,7,7),(9879,7,8),(8541,7,9),(10147,7,10),(9376,7,11),(9416,7,12),(4966,8,8),(9010,8,9),(10074,8,10),(9352,8,11),(9359,8,12),(4725,9,9),(9158,9,10),(0x212053,9,11),(11113,9,12),(4792,10,10),(9261,10,11),(8991,10,12),(5084,11,11),(10050,11,12),(0xeb040,11,22),(0xc9f16,11,29),(0x1fbd27,11,35),(0xb17d6,11,48),(8138,11,50),(0x28e47f,11,52),(0x4f555,11,54),(0x7f610,11,55),(0x1d41dd,11,56),(4951,12,12),(76048,13,43),(85265,13,47),(64605,14,49),(0x616d5,14,52),(0xb3fbd,16,34),(0x10ea7f,16,49),(0x32729,16,52),(0x227aa,19,48),(0x22d306,24,34),(0x1e4ecd,24,36),(12967,24,39),(0x8531d,24,43),(21358,24,46),(0x11d76f,24,47),(0x6ebd5,24,48),(0xb652e,24,49),(0x1b621,24,51),(95131,24,56),(31818,26,39),(90723,26,43),(16616,27,48),(20467,29,29),(0xc3a48,29,34),(0x121c21,29,36),(0x41162,29,43),(0x60248,29,47),(0x76c47,29,48),(0xe7c46,29,49),(0x58c9a,29,52),(19599,29,53),(0x1c8e5,31,48),(0x2037e0,34,36),(0xc61fb,34,46),(0x2054d5,36,48),(0x6d5e71,36,49),(0x1ad361,36,52),(0x23a99,36,54),(0x1f92bd,36,56),(0x334ea,37,49),(75598,39,48),(65886,39,49),(73606,39,52),(56517,39,54),(7287,39,55),(71724,39,56),(4438,43,48),(0x5d85c,43,49),(0x1b112,43,52),(0xfa83f,43,54),(0x8e1cf,43,56),(0x11cc48,46,49),(0xf2492,46,52),(0xd2c50,46,53),(0x48bb0,46,55),(0xdf322,47,48),(0x2b0a8b,47,52),(0x6c36b,47,54),(0x169515,47,55),(0x9f6d5,47,56),(0x70268,48,49),(0x2bda7,49,54),(0x62238,49,56),(0x73ce2,50,53),(0x11117b,52,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(486,![19,14,35,7,-13,-23,-16,-13,-23,40,-7,25,24]),(2543,![18,2,-3,3,29,-12,-11,-18,-4,-40,-1,14,23]),(486,![11,-40,37,-1,9,-18,15,5,15,-8,-40,-6,-18]),(317,![40,12,16,0,-16,-5,-38,25,8,-17,22,-20,-25])]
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
theorem conclusion : AffineWireTree.Solves t14535 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14535

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve14535 : AffineWireTree.Solves t14535 goal := N14535.conclusion
theorem solve14534 : AffineWireTree.Solves t14534 goal := N14534.conclusion
theorem solve14533 : AffineWireTree.Solves t14533 goal := N14533.conclusion
theorem solve14532 : AffineWireTree.Solves t14532 goal := N14532.conclusion
theorem solve14531 : AffineWireTree.Solves t14531 goal := AffineWireTree.combine t14531 l14531 goal solve14532 solve14533
theorem solve14530 : AffineWireTree.Solves t14530 goal := AffineWireTree.combine t14530 l14530 goal solve14531 solve14534
theorem solve14529 : AffineWireTree.Solves t14529 goal := N14529.conclusion
theorem solve14528 : AffineWireTree.Solves t14528 goal := AffineWireTree.combine t14528 l14528 goal solve14529 solve14530
theorem solve14527 : AffineWireTree.Solves t14527 goal := AffineWireTree.combine t14527 l14527 goal solve14528 solve14535
theorem solve14526 : AffineWireTree.Solves t14526 goal := N14526.conclusion
theorem solve14525 : AffineWireTree.Solves t14525 goal := N14525.conclusion
theorem solve14524 : AffineWireTree.Solves t14524 goal := N14524.conclusion
theorem solve14523 : AffineWireTree.Solves t14523 goal := AffineWireTree.combine t14523 l14523 goal solve14524 solve14525
theorem solve14522 : AffineWireTree.Solves t14522 goal := N14522.conclusion
theorem solve14521 : AffineWireTree.Solves t14521 goal := AffineWireTree.combine t14521 l14521 goal solve14522 solve14523
theorem solve14520 : AffineWireTree.Solves t14520 goal := AffineWireTree.combine t14520 l14520 goal solve14521 solve14526
theorem solve14519 : AffineWireTree.Solves t14519 goal := AffineWireTree.combine t14519 l14519 goal solve14520 solve14527
theorem solve14518 : AffineWireTree.Solves t14518 goal := N14518.conclusion
theorem solve14517 : AffineWireTree.Solves t14517 goal := N14517.conclusion
theorem solve14516 : AffineWireTree.Solves t14516 goal := AffineWireTree.combine t14516 l14516 goal solve14517 solve14518
theorem solve14515 : AffineWireTree.Solves t14515 goal := AffineWireTree.combine t14515 l14515 goal solve14516 solve14519
theorem solve14514 : AffineWireTree.Solves t14514 goal := N14514.conclusion
theorem solve14513 : AffineWireTree.Solves t14513 goal := N14513.conclusion
theorem solve14512 : AffineWireTree.Solves t14512 goal := AffineWireTree.combine t14512 l14512 goal solve14513 solve14514
theorem solve14511 : AffineWireTree.Solves t14511 goal := N14511.conclusion
theorem solve14510 : AffineWireTree.Solves t14510 goal := N14510.conclusion
theorem solve14509 : AffineWireTree.Solves t14509 goal := AffineWireTree.combine t14509 l14509 goal solve14510 solve14511
theorem solve14508 : AffineWireTree.Solves t14508 goal := AffineWireTree.combine t14508 l14508 goal solve14509 solve14512
theorem solve14507 : AffineWireTree.Solves t14507 goal := N14507.conclusion
theorem solve14506 : AffineWireTree.Solves t14506 goal := AffineWireTree.combine t14506 l14506 goal solve14507 solve14508
theorem solve14505 : AffineWireTree.Solves t14505 goal := AffineWireTree.combine t14505 l14505 goal solve14506 solve14515
theorem solve14504 : AffineWireTree.Solves t14504 goal := N14504.conclusion
theorem solve14503 : AffineWireTree.Solves t14503 goal := N14503.conclusion
theorem solve14502 : AffineWireTree.Solves t14502 goal := AffineWireTree.combine t14502 l14502 goal solve14503 solve14504
theorem solve14501 : AffineWireTree.Solves t14501 goal := N14501.conclusion
theorem solve14500 : AffineWireTree.Solves t14500 goal := AffineWireTree.combine t14500 l14500 goal solve14501 solve14502
theorem solve14499 : AffineWireTree.Solves t14499 goal := N14499.conclusion
theorem solve14498 : AffineWireTree.Solves t14498 goal := AffineWireTree.combine t14498 l14498 goal solve14499 solve14500
theorem solve14497 : AffineWireTree.Solves t14497 goal := N14497.conclusion
theorem solve14496 : AffineWireTree.Solves t14496 goal := N14496.conclusion
theorem solve14495 : AffineWireTree.Solves t14495 goal := N14495.conclusion
theorem solve14494 : AffineWireTree.Solves t14494 goal := AffineWireTree.combine t14494 l14494 goal solve14495 solve14496
theorem solve14493 : AffineWireTree.Solves t14493 goal := AffineWireTree.combine t14493 l14493 goal solve14494 solve14497
theorem solve14492 : AffineWireTree.Solves t14492 goal := AffineWireTree.combine t14492 l14492 goal solve14493 solve14498
theorem solve14491 : AffineWireTree.Solves t14491 goal := N14491.conclusion
theorem solve14490 : AffineWireTree.Solves t14490 goal := N14490.conclusion
theorem solve14489 : AffineWireTree.Solves t14489 goal := N14489.conclusion
theorem solve14488 : AffineWireTree.Solves t14488 goal := AffineWireTree.combine t14488 l14488 goal solve14489 solve14490
theorem solve14487 : AffineWireTree.Solves t14487 goal := AffineWireTree.combine t14487 l14487 goal solve14488 solve14491
theorem solve14486 : AffineWireTree.Solves t14486 goal := N14486.conclusion
theorem solve14485 : AffineWireTree.Solves t14485 goal := N14485.conclusion
theorem solve14484 : AffineWireTree.Solves t14484 goal := N14484.conclusion
theorem solve14483 : AffineWireTree.Solves t14483 goal := N14483.conclusion
theorem solve14482 : AffineWireTree.Solves t14482 goal := AffineWireTree.combine t14482 l14482 goal solve14483 solve14484
theorem solve14481 : AffineWireTree.Solves t14481 goal := AffineWireTree.combine t14481 l14481 goal solve14482 solve14485
theorem solve14480 : AffineWireTree.Solves t14480 goal := AffineWireTree.combine t14480 l14480 goal solve14481 solve14486
theorem solve14479 : AffineWireTree.Solves t14479 goal := N14479.conclusion
theorem solve14478 : AffineWireTree.Solves t14478 goal := AffineWireTree.combine t14478 l14478 goal solve14479 solve14480
theorem solve14477 : AffineWireTree.Solves t14477 goal := N14477.conclusion
theorem solve14476 : AffineWireTree.Solves t14476 goal := AffineWireTree.combine t14476 l14476 goal solve14477 solve14478
theorem solve14475 : AffineWireTree.Solves t14475 goal := AffineWireTree.combine t14475 l14475 goal solve14476 solve14487
theorem solve14474 : AffineWireTree.Solves t14474 goal := AffineWireTree.combine t14474 l14474 goal solve14475 solve14492
theorem solve14473 : AffineWireTree.Solves t14473 goal := N14473.conclusion
theorem solve14472 : AffineWireTree.Solves t14472 goal := N14472.conclusion
theorem solve14471 : AffineWireTree.Solves t14471 goal := N14471.conclusion
theorem solve14470 : AffineWireTree.Solves t14470 goal := N14470.conclusion
theorem solve14469 : AffineWireTree.Solves t14469 goal := AffineWireTree.combine t14469 l14469 goal solve14470 solve14471
theorem solve14468 : AffineWireTree.Solves t14468 goal := AffineWireTree.combine t14468 l14468 goal solve14469 solve14472
theorem solve14467 : AffineWireTree.Solves t14467 goal := AffineWireTree.combine t14467 l14467 goal solve14468 solve14473
theorem solve14466 : AffineWireTree.Solves t14466 goal := N14466.conclusion
theorem solve14465 : AffineWireTree.Solves t14465 goal := N14465.conclusion
theorem solve14464 : AffineWireTree.Solves t14464 goal := AffineWireTree.combine t14464 l14464 goal solve14465 solve14466
theorem solve14463 : AffineWireTree.Solves t14463 goal := N14463.conclusion
theorem solve14462 : AffineWireTree.Solves t14462 goal := N14462.conclusion
theorem solve14461 : AffineWireTree.Solves t14461 goal := AffineWireTree.combine t14461 l14461 goal solve14462 solve14463
theorem solve14460 : AffineWireTree.Solves t14460 goal := N14460.conclusion
theorem solve14459 : AffineWireTree.Solves t14459 goal := AffineWireTree.combine t14459 l14459 goal solve14460 solve14461
theorem solve14458 : AffineWireTree.Solves t14458 goal := AffineWireTree.combine t14458 l14458 goal solve14459 solve14464
theorem solve14457 : AffineWireTree.Solves t14457 goal := N14457.conclusion
theorem solve14456 : AffineWireTree.Solves t14456 goal := N14456.conclusion
theorem solve14455 : AffineWireTree.Solves t14455 goal := N14455.conclusion
theorem solve14454 : AffineWireTree.Solves t14454 goal := AffineWireTree.combine t14454 l14454 goal solve14455 solve14456
theorem solve14453 : AffineWireTree.Solves t14453 goal := AffineWireTree.combine t14453 l14453 goal solve14454 solve14457
theorem solve14452 : AffineWireTree.Solves t14452 goal := AffineWireTree.combine t14452 l14452 goal solve14453 solve14458
theorem solve14451 : AffineWireTree.Solves t14451 goal := AffineWireTree.combine t14451 l14451 goal solve14452 solve14467
theorem solve14450 : AffineWireTree.Solves t14450 goal := AffineWireTree.combine t14450 l14450 goal solve14451 solve14474
theorem solve14449 : AffineWireTree.Solves t14449 goal := AffineWireTree.combine t14449 l14449 goal solve14450 solve14505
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
    have v14449 : Valid t14449 x := by
      refine push_valid 38 t14355 ⟨negLinear l14355, true⟩ x v14355 ?_
      change 0 < evalLinear (negLinear l14355) x
      rw [evalLinear_neg, e14355]
      exact neg_pos.mpr (hneg 4782 (by decide))
    exact solve14449 x (fun j => hw.nonneg _) (weights_mass w hw) v14449
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1.H2 := W113Vega13.PhysicalCase.solution
