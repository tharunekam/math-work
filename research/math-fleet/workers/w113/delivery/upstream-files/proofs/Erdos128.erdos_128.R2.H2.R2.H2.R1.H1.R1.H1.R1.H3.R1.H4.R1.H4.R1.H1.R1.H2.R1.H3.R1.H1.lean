import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
def t3357 := AffineClosure.positive t3356 l3356
def l3357 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t3453 := AffineClosure.negative t3357 l3357
def l3453 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t3455 := AffineClosure.negative t3453 l3453
def l3455 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t3457 := AffineClosure.negative t3455 l3455
def l3457 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t3458 := AffineClosure.positive t3457 l3457
def l3458 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t3459 := AffineClosure.positive t3458 l3458
def l3459 : Linear 13 := ![-1,-1,1,1,-1,1,1,1,1,-1,-1,-1,1]
def t3460 := AffineClosure.positive t3459 l3459
def t3461 := AffineClosure.negative t3459 l3459
def l3461 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,1]
def t3462 := AffineClosure.positive t3461 l3461
def t3463 := AffineClosure.negative t3461 l3461
def t3464 := AffineClosure.negative t3458 l3458
def l3464 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t3465 := AffineClosure.positive t3464 l3464
def l3465 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t3466 := AffineClosure.positive t3465 l3465
def l3466 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t3467 := AffineClosure.positive t3466 l3466
def t3468 := AffineClosure.negative t3466 l3466
def t3469 := AffineClosure.negative t3465 l3465
def t3470 := AffineClosure.negative t3464 l3464
def l3470 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t3471 := AffineClosure.positive t3470 l3470
def l3471 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t3472 := AffineClosure.positive t3471 l3471
def l3472 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,1]
def t3473 := AffineClosure.positive t3472 l3472
def l3473 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t3474 := AffineClosure.positive t3473 l3473
def l3474 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t3475 := AffineClosure.positive t3474 l3474
def t3476 := AffineClosure.negative t3474 l3474
def l3476 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3477 := AffineClosure.positive t3476 l3476
def t3478 := AffineClosure.negative t3476 l3476
def l3478 : Linear 13 := ![1,-1,-1,1,1,-1,-1,-1,1,1,-1,1,-1]
def t3479 := AffineClosure.positive t3478 l3478
def t3480 := AffineClosure.negative t3478 l3478
def t3481 := AffineClosure.negative t3473 l3473
def l3481 : Linear 13 := ![-1,-1,1,1,1,-1,-1,-1,1,-1,1,1,-1]
def t3482 := AffineClosure.positive t3481 l3481
def l3482 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t3483 := AffineClosure.positive t3482 l3482
def t3484 := AffineClosure.negative t3482 l3482
def t3485 := AffineClosure.negative t3481 l3481
def t3486 := AffineClosure.negative t3472 l3472
def t3487 := AffineClosure.negative t3471 l3471
def l3487 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3488 := AffineClosure.positive t3487 l3487
def l3488 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t3489 := AffineClosure.positive t3488 l3488
def l3489 : Linear 13 := ![1,-1,-1,-1,1,1,-1,-1,-1,1,-1,-1,1]
def t3490 := AffineClosure.positive t3489 l3489
def t3491 := AffineClosure.negative t3489 l3489
def l3491 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3492 := AffineClosure.positive t3491 l3491
def t3493 := AffineClosure.negative t3491 l3491
def l3493 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,1,-1,1,1,-1]
def t3494 := AffineClosure.positive t3493 l3493
def l3494 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t3495 := AffineClosure.positive t3494 l3494
def t3496 := AffineClosure.negative t3494 l3494
def l3496 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3497 := AffineClosure.positive t3496 l3496
def t3498 := AffineClosure.negative t3496 l3496
def t3499 := AffineClosure.negative t3493 l3493
def t3500 := AffineClosure.negative t3488 l3488
def l3500 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t3501 := AffineClosure.positive t3500 l3500
def l3501 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t3502 := AffineClosure.positive t3501 l3501
def l3502 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3503 := AffineClosure.positive t3502 l3502
def t3504 := AffineClosure.negative t3502 l3502
def t3505 := AffineClosure.negative t3501 l3501
def t3506 := AffineClosure.negative t3500 l3500
def t3507 := AffineClosure.negative t3487 l3487
def l3507 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,1]
def t3508 := AffineClosure.positive t3507 l3507
def l3508 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3509 := AffineClosure.positive t3508 l3508
def t3510 := AffineClosure.negative t3508 l3508
def t3511 := AffineClosure.negative t3507 l3507
def t3512 := AffineClosure.negative t3470 l3470
end W113Vega13.C08

namespace W113Vega13.C08.N3460
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3460
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3460.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1a348,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013202]⟩,⟨2,63305,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020132020904]⟩,⟨2,0x2ab7b,0x1000110121100,[.raw 2 0x1fd775f 21 0x14360f350530012b021e0a180810080d2d11012e02]⟩,⟨2,85311,0x100111200,[.raw 2 0x3fdf57f 27 0x13502012a0129022802261e210a1e1e1a0a140a13018e0e02ca15]⟩,⟨2,64201,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,791,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x1330130012d060132020304]⟩,⟨2,98130,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020133020304]⟩,⟨2,91321,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x3a0ab,0x110100201100,[.raw 2 0x35dff5f 26 0x13102012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,60081,0x102101011001,[.raw 2 0x37ddd7d 8 0x12d020304013302]⟩,⟨2,16814,0x1012010100110,[.raw 2 0x1df77d7 8 0x13302012d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3460.length) := [(28747,0,0),(57977,0,1),(58881,0,2),(59020,0,3),(58629,0,4),(59043,0,5),(59096,0,6),(59228,0,7),(58635,0,8),(59158,0,9),(58555,0,10),(58638,0,11),(59474,0,12),(29598,1,1),(58916,1,2),(58787,1,3),(57496,1,4),(58740,1,5),(58785,1,6),(58513,1,7),(59060,1,8),(58739,1,9),(59148,1,10),(59121,1,11),(58407,1,12),(0x1e9d59,1,54),(29385,2,2),(58533,2,3),(58360,2,4),(58522,2,5),(58571,2,6),(58177,2,7),(58742,2,8),(58547,2,9),(58862,2,10),(58873,2,11),(58233,2,12),(29255,3,3),(58803,3,4),(58516,3,5),(58486,3,6),(58518,3,7),(58524,3,8),(58534,3,9),(58505,3,10),(58509,3,11),(58523,3,12),(0x87388,3,13),(0x29a8c,3,14),(0x34812,3,15),(0x1141b5,3,16),(0x8fbfb,3,18),(0x6f6e0,3,22),(22878,3,38),(59107,3,40),(0x8924f,3,46),(0x260449,3,48),(0x5b59f,3,51),(30085,4,4),(58839,4,5),(58801,4,6),(59553,4,7),(57915,4,8),(58881,4,9),(57718,4,10),(57765,4,11),(59861,4,12),(29261,5,5),(58510,5,6),(58573,5,7),(58481,5,8),(58503,5,9),(58474,5,10),(58456,5,11),(58595,5,12),(29251,6,6),(58444,6,7),(58510,6,8),(58538,6,9),(58511,6,10),(58536,6,11),(58508,6,12),(29588,7,7),(58039,7,8),(58576,7,9),(57909,7,10),(57836,7,11),(59218,7,12),(29621,8,8),(58399,8,9),(59354,8,10),(59334,8,11),(57669,8,12),(29253,9,9),(58381,9,10),(58390,9,11),(58670,9,12),(29763,10,10),(59497,10,11),(57447,10,12),(29739,11,11),(57450,11,12),(0x1632b4,11,45),(0x21a6ef,11,54),(29842,12,12),(0x4bd856,12,35),(4426,13,43),(0x73b26,13,49),(0xa04f7,13,52),(0x88888,13,54),(96120,14,22),(0x1c39a,14,25),(16565,14,43),(0x7de55,14,49),(53797,14,52),(0x1065c9,14,54),(0x1fccf,17,45),(39365,18,45),(0x29f5d,22,35),(14340,22,47),(0xc062f,22,53),(0x1b76f,24,48),(0x911d3,24,53),(0x21724,24,54),(93931,25,52),(0xbfdb5,25,54),(0x28633,29,47),(0x1e9db,31,31),(95598,31,36),(0x6b135,31,47),(0x70589,34,53),(81642,35,43),(0x16d68b,35,52),(0x48bda,36,50),(0x5373b5,36,53),(150,38,43),(58448,38,49),(0x99b5d,39,47),(7518,40,45),(2855,40,47),(36632,40,53),(57267,43,44),(49755,43,45),(16830,43,46),(5595,43,47),(77271,43,50),(1140,43,53),(0x554e8,44,45),(0x28e60,44,52),(0x14d40f,44,54),(63779,45,45),(0x9d492,45,46),(0x3fdc2,45,47),(0x91bd3,45,49),(0xc2e0d,45,52),(0x71b3f,46,49),(0x1f3326,46,52),(0xd986a,47,49),(0x285ac,47,52),(0x65767,49,49),(0x1dfb9c,49,50),(0x12dea3,49,53),(0x8f264,50,52),(0x5ed80,50,54),(0x3662d,51,54),(0x2b17d8,52,53),(0x25caa0,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(57214,![2,2,0,0,-1,1,-2,1,0,-1,-4,3,-1]),(487,![13,3,34,0,-11,1,11,-40,-19,14,-12,-1,15]),(0x21cb8,![1,1,0,0,-2,2,1,1,0,3,-1,-4,-4]),(1482,![16,-14,-13,0,40,2,-1,25,-30,5,-36,-36,39])]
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
theorem conclusion : AffineWireTree.Solves t3460 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3460

namespace W113Vega13.C08.N3462
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3462
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3462.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x77fb0b61725a42915d7c,0x1001102111000,[.raw 2 0x1f5f57f 8 0x137020304013202]⟩,⟨2,0x1633c35e6c567e2d20fce,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x137020132020304]⟩,⟨2,0xc7ffa9f8c34998664b98,0x100111200,[.raw 2 0x3fdf57f 24 0x13502012a02260a210a1f0a1a0a160a13380e0a0d01a513]⟩,⟨2,0xf794745acba2c0e17c8,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,0xae4bcb11b0147f6b1398,0x100121100,[.raw 2 0x3fdf75f 22 0x13502012902260a210a1f0a1a0a160a13420d01a511]⟩,⟨2,0x156bd1048ab663e11e8ac,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x1330130012d060132020304]⟩,⟨2,0x576979308d53c6a01056,0x1000110121100,[.raw 2 0x1fd775f 8 0x130020704012e02]⟩,⟨2,0x21c9f5ad78f9207bc336a,0x110100201100,[.raw 2 0x35dff5f 26 0x13102012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0xfdd807d0b0a7300fba4,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x923780735dd9421acf8e,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x901bd57dd402e7ebe98,0x101201011001,[.raw 2 0x377dd7d 10 0x12d0203040133022404]⟩,⟨2,0xe237f9bab41421bd3b94,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020133020304]⟩,⟨2,0x6248e60469c3ae71270,0x1110011001211,[.raw 2 0x15f5f75 14 0x132020c02030601350133012d06]⟩,⟨2,0xd4f6dbbe2e6dafac28c4,0x110012000111,[.raw 2 0x35f7fd5 8 0x132020137020304]⟩,⟨2,0x15071cada9e7f9851d14,0x110012001111,[.raw 2 0x35f7f55 8 0x132020304013702]⟩,⟨2,0xac89ea546f21ed6e3c2a,0x102101011001,[.raw 2 0x37ddd7d 8 0x12d020304013302]⟩,⟨2,0x14bba1899aa5fb30f232,0x111001020011,[.raw 2 0x357dff5 8 0x12e020130020704]⟩,⟨2,0x5d9c1970177e4940657a,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013102]⟩,⟨2,0x13e1e7da1440a4db77cf4,0x100211100,[.raw 2 0x3fdfd5f 21 0x1350205360531052f0525021f04190216020e0a11]⟩,⟨2,0x513003ca1f116d2b9b2e,0x110010021111,[.raw 2 0x35f7f55 27 0x1e361e353732012b021f021a0a180a10020f0c0d6e033c17013702]⟩,⟨2,0x10faf73860c74becdb4c,0x110010201111,[.raw 2 0x35f7f55 10 0x1320222020306013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3462.length) := [(0x29466666d42d8d399176c,3,26),(0x5ec47d8d200bab1ec36e,3,38),(0xa24cd1336edcbdbc01d6,3,40),(0x4e32c62295c37eb1c2b80,7,31),(0x98fad67271e81759486a,7,43),(0x48e372e2f19be9ff05e8,10,40),(0xd04c3f2f04f930898014,13,20),(0x41385bb6e43987b69c1c,13,31),(0x474a64d43d51c1ead4458,13,36),(0x261185d5d22d07672bba,13,40),(0x8d7a355360940769e13c,13,52),(0xa0e4782c47a887af8c98c,14,35),(0x8773f7ec68dfb4146518,14,47),(0xa9aa2c373353668fa134,16,16),(0x22c10905b4d7e35d884e,16,43),(0xa955057b4d1a27abcfe4,16,48),(0x23aab6b88c71f37a2edc,16,54),(0x2a60789cead4cc2856aa,17,49),(0x22a4ccbf3b5c9e0433c7e,18,45),(0x59f7ca857fa446b961a38,18,47),(0x248715aeb8c876f50f2dc,18,54),(0x81557a8abe1b6fe490c4,20,25),(0xa157139470b5edccebefc,20,35),(0x11ace5b03e9e09c933c8,20,38),(0x1435db98183258a476ebc,22,25),(0x57e1af54b44e2027dc8c,22,35),(0xfd4657401d5fa638760c,23,25),(0x307944a80bf41e3c67c28,23,53),(0x23de61fc5a94d146519c,24,25),(0x85910dedb0c1e6affce2,24,53),(0x15802e403d4ea0be76b30,25,25),(0xfb5da2f54b4e22484aa,25,43),(0x16fccce16b87cb6f5295a,25,45),(0x16a8fac8ae5bb45b240ee,25,52),(0x3fccfda3b21c3805abb4e,25,55),(0x281f85e3d7bda99c9e570,26,53),(0x9c13d908954752f66ec,29,30),(0x19f5ed174193bb2744298,29,54),(0x1bbfa96c61c233d5f5be0,30,31),(0xaffc26163471229824c04,30,36),(0x38afe55a7d1726d0f9c00,30,45),(0x24bbe918179ac499ab24c,30,53),(0xa0dcf68bb7a8ee2ab45e,30,55),(0xf21ad080233bf7ad677c,31,31),(0x1f083ac795fd453e30800,32,49),(0x466a0d1b1a78bb8bc5564,32,52),(0x5dc5af3cbdcc1975a4a6,32,55),(0x1d2dbbef1c186c1e7af58,33,54),(0x3394d09b0ed147e8da40,35,42),(0x20f83d1611498b7e5886,36,38),(0x30196e5ab8bf50ce6d2,36,40),(0x442ac73d9dfcad17f0a0,36,41),(0x9803e4b11dd06b83f94c,38,49),(0x3b5d3b05e21ecb3b40c5,38,55),(0x12c35e4f09ed9c2c762,40,43),(0x4f02465cdc2e3a73152,40,48),(0x4b56bc5c43dfdc8b984e,40,54),(0x42287f093d9fb334bf1,40,55),(0xac2642d27426820bc3fe,41,53),(0x4dea8ecc67d99ba661be,42,45),(0x13d0ac96c76ba4800bf2,42,54),(0x64a0df578ca26da746f7,43,45),(0x38a12d69ab9b20d38a6f,43,47),(0x55596e2f89166162d458,43,49),(0x5d9ff2b976bb8099f9b,43,52),(0x38ea405d8d533d61a579,43,53),(0x430126b8058f2386c681b,45,50),(0x1ecb2e075bec50220f7ba,47,54),(0x23d3269929da9a1b7fc68,48,49),(0x2c1848e9d836bad88f3b3,49,49),(0x405b5ca1af1a85d70a26a,52,52)]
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
theorem conclusion : AffineWireTree.Solves t3462 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3462

namespace W113Vega13.C08.N3463
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3463
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3463.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,85471,0x1201101110000,[.raw 2 0x1f5d5ff 10 0x133012f012d06013702]⟩,⟨2,53407,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,82462,0x1200101111000,[.raw 2 0x1fdd57f 10 0x12f0201370133012d06]⟩,⟨2,73471,0x100111200,[.raw 2 0x3fdf57f 24 0x13502012a02260a210a1f0a1a0a160a13380e0a0d01a513]⟩,⟨2,37819,0x100121100,[.raw 2 0x3fdf75f 22 0x13502012902260a210a1f0a1a0a160a13420d01a511]⟩,⟨2,40254,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x26783,0x110100201100,[.raw 2 0x35dff5f 26 0x13102012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,46808,0x210010001111,[.raw 2 0x3df7f55 10 0x137020133012f012d06]⟩,⟨2,0x189d8,0x110011000211,[.raw 2 0x35f5ff5 8 0x132020130020904]⟩,⟨2,0x1cb43,0x1000110121100,[.raw 2 0x1fd775f 8 0x130020704012e02]⟩,⟨2,40437,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1f513,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020133020304]⟩,⟨2,35630,0x102101011001,[.raw 2 0x37ddd7d 8 0x12d020304013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3463.length) := [(6440,0,0),(14296,0,1),(13594,0,2),(13585,0,3),(13980,0,4),(13886,0,5),(14298,0,6),(13627,0,7),(14040,0,8),(14056,0,9),(14464,0,10),(13029,0,11),(13620,0,12),(6794,1,1),(13028,1,2),(13633,1,3),(13602,1,4),(13962,1,5),(14117,1,6),(14585,1,7),(14479,1,8),(13475,1,9),(13162,1,10),(13455,1,11),(12980,1,12),(6530,2,2),(13675,2,3),(14428,2,4),(13520,2,5),(13221,2,6),(13321,2,7),(13917,2,8),(13989,2,9),(14062,2,10),(14273,2,11),(14269,2,12),(6808,3,3),(13825,3,4),(13757,3,5),(13832,3,6),(13414,3,7),(13713,3,8),(14038,3,9),(13702,3,10),(13843,3,11),(13882,3,12),(0x4e95b,3,13),(0x32fa7,3,25),(0x1799a9,3,35),(0x25fcd,3,38),(14964,3,40),(0x1b96f,3,44),(0xb9732,3,50),(0x16cddc,3,54),(0x308e04,3,55),(6605,4,4),(13802,4,5),(13906,4,6),(14169,4,7),(13494,4,8),(13968,4,9),(12712,4,10),(13461,4,11),(13994,4,12),(6590,5,5),(13763,5,6),(14579,5,7),(14239,5,8),(13145,5,9),(14242,5,10),(13467,5,11),(12974,5,12),(6649,6,6),(13842,6,7),(13590,6,8),(12689,6,9),(14071,6,10),(13930,6,11),(13234,6,12),(0x20835,6,30),(0x1a4c88,6,39),(0x3474f,6,44),(0xe6d27,6,45),(0x412e4,6,49),(0x397dd,6,52),(0x348e5,6,55),(6358,7,7),(13008,7,8),(13996,7,9),(13457,7,10),(13188,7,11),(14327,7,12),(6456,8,8),(13281,8,9),(13589,8,10),(13872,8,11),(13681,8,12),(0x3322be,8,53),(6673,9,9),(13807,9,10),(13964,9,11),(14354,9,12),(6283,10,10),(14635,10,11),(13339,10,12),(92257,10,52),(7167,11,11),(13514,11,12),(7385,12,12),(0x6c28f,12,25),(0x2aec26,12,47),(0x4d84f,12,51),(52090,13,23),(0x5f257,13,49),(5101,13,52),(0x7dd0b,16,53),(82814,19,53),(4976,20,38),(5570,22,38),(0x267bb,22,47),(0x1fc0c,23,25),(1015,23,54),(0x91d41,24,53),(38070,25,25),(57381,27,53),(0x23edc,28,53),(96843,29,29),(0x23265,29,45),(0x3ab2b,29,47),(0x1a795,29,49),(35720,29,52),(33117,29,53),(0x74bd5,30,36),(49045,30,53),(0x46add,31,45),(0xc395c,35,45),(0x195bed,35,48),(56023,36,38),(0xf4420,36,44),(0xb087d,36,47),(0x22183,36,49),(0x1616ea,36,50),(0xdf451,36,54),(0x31bcd0,36,55),(7760,38,49),(626,39,40),(14745,40,49),(2372,40,52),(13811,40,54),(144,43,47),(0x20334,44,53),(0x6b6d2,45,45),(0x46281,45,46),(0x164e7a,45,47),(0x82e34,45,49),(0x37335,45,50),(0x4fca9,46,52),(0xb2079,47,48),(0x3813f,47,49),(0x21439,47,52),(0x1953f,48,51),(0x18e6e,49,53),(0x27bdd,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(427,![25,-12,13,2,-25,9,3,8,-7,-1,-40,12,-4]),(557,![5,-21,-2,6,1,-27,-5,40,26,-8,6,1,-13]),(669,![11,26,-20,-6,-8,18,21,3,10,-23,4,-7,-40]),(374,![29,4,-19,7,16,-4,-40,-4,-20,-36,5,17,6]),(2079,![7,17,-10,-4,17,3,-3,23,-4,3,-23,-40,19]),(386,![6,-25,-40,-10,18,11,8,-11,18,16,-13,13,4])]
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
theorem conclusion : AffineWireTree.Solves t3463 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3463

namespace W113Vega13.C08.N3467
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3467
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3467.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x16f7edc54977ad81ee96938,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020132020904]⟩,⟨2,0x3838a740184a3f6610b7aa,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,0x1f427a3c6bd6a236d78e4bc,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13002013502]⟩,⟨2,0x4d22255f9573d43e254a76,0x1101201010001,[.raw 2 0x177ddfd 10 0x1350130012d06012702]⟩,⟨2,0x4d6b04013e2b3a4f7a0e1c,0x1001100111200,[.raw 2 0x1f5f57f 25 0x5380536053305310f30052d021d04180216020e1415013202]⟩,⟨2,0xa383c424029488afb48474,0x1101001210001,[.raw 2 0x177ddfd 12 0x1350130012d022308012702]⟩,⟨2,0x519b04e0b060d359da010,0x111001020011,[.raw 2 0x357dff5 8 0x12e020130020704]⟩,⟨2,0x11f4ffd263728a548a49486,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13802013202]⟩,⟨2,0xaf5063635bf557979c291a,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020133020304]⟩,⟨2,0x62a1d58606b3ba572b191c,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013102]⟩,⟨2,0x1863f62264fa529e2902d06,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013802]⟩,⟨2,0x1ac0b1beb27b3d512491178,0x110100201100,[.raw 2 0x35dff5f 23 0x1310201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0xa5f103f9be81712e97dfa,0x1010110100120,[.raw 2 0x1dd77df 8 0x133022404013602]⟩,⟨2,0x2f925a9e207a97587d9de,0x101001011021,[.raw 2 0x377dd7d 8 0x136020133022404]⟩,⟨2,0x677d30749fff0248387e8,0x100101011021,[.raw 2 0x37ddd7d 8 0x136022404013302]⟩,⟨2,0xa7e0c4ab44f24ddc195078,0x102101011001,[.raw 2 0x37ddd7d 8 0x12d020304013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3467.length) := [(0xf58b996701566f3b2588f64,3,13),(0xb6edcd15716ba0886ee82,3,38),(0x610c94d2e632132110ee0c,3,40),(0x39b4140ca53768bd8db40e8,10,13),(0x171974ecf5895a0b262ba6a,13,53),(0x2013decfb933001435afb0,14,14),(0x52746c94e4dc52ed6496374,14,35),(0x1b311346746abc2dbff49ce,16,48),(0x258a2dc9ad1bf3840074a44,16,54),(0x5aa0e9ca598117d7297bfa,16,55),(0x3112f9ea8ccab3e0772c584,17,49),(0x2364525a411a3adaa409fee,18,48),(0x1d9a967252d49888d156a1a,18,54),(0x43d8d383c749eeec963434,21,24),(0xb62f508ceafafe618db04,21,25),(0x717f0ef19f1e50fa512030,22,25),(0x58af90a84507ee86d840a84,22,35),(0x38a751070fe1af280c2c8,22,38),(0x15d6126bcb836f375d50a98,22,48),(0xc21ae7da77decfd8fefa8,23,43),(0xab6e4d0884fdd5052c4292,23,54),(0x37bdc330c6fd18516afc734,24,36),(0x2ee51f43a91a3600c1f4876,24,39),(0x8f84ad8344c1773e01f94,24,43),(0x144cc1ca1ad62876be7c87c,25,25),(0x987e00c85ec687cf030744,25,31),(0x3119559eeedebf256f2d7fc,25,45),(0x5bcd52435f4643cf49cedb8,25,56),(0x7a0d644fb6d0112196f952,26,48),(0x1e5d18d23f5d4fbf187fec,29,29),(0xa7969a2ef18fc27308f8b8,29,39),(0x35467303378c06262a30ce4,29,49),(0xddad85ac6fc1265cc5e3f30,30,36),(0x53493adaa9aadb3dad19e02,30,45),(0xa9d7a65d51730a222f7300,31,35),(0x5dd3a7dce535b3cca84a5c,31,50),(0x370369bd37063d2d3bc7ff8,31,54),(0x219ef0075b40e81490e9b34,32,52),(0x1a969c748b5016f195db5c0,33,49),(0x107cb62f75128b60a99894c,33,54),(0x667185328f1f9d240fe8030,35,53),(0x1c52490f3bf857733cf6be2,35,55),(0xd33c4fe7a464ab55fd8b16,36,38),(0x9b35ba648e013534a137e8,36,43),(0x6f5bbf06d1e0b97b799dca,38,49),(0x4867c59451879bc9ed6ff5,38,53),(0x4c4d20617827e0ccd902fc,38,56),(0xc2e8fc3dedd087cfb068725,39,39),(0x4e43fa916ee39e1c94f10,40,43),(0x4841d5fab718e001f94956,40,48),(0x8ad9bc6dbdee1054b09f1f,40,49),(0x39f5267b75a6477b02a89b,40,54),(0x2ff4838738c56a3ba562d9,40,56),(0x4cae1db5666274c4591f0,41,43),(0x1585ce887dd0a7d75569f9,42,50),(0x30ec63ff7a6a1dce6d9754,42,54),(0x1607e2bb15902a601bb92,43,43),(0x4cabc078efd772f4913f60,43,45),(0x65df4dfcaf5ddfa4c26d4a,43,47),(0x717814da4574c6c9bd1f37,43,52),(0x7126f23c4ba21e30b0d184,43,55),(0x651d417ec2766c1c61e665d,45,45),(0xdb6dd66a11674247edc411,45,49),(0x73316fa88ccbc6333a00741,45,50),(0x5185b0f368f5665a236fb77,46,56),(0x6a79ad20dc10d8fa3202ba8,47,49),(0x69a076e2891088e53faf75d,47,52),(0x19d4a2ad105e92c98d27088,47,54),(0x1ea4fee7d3b4ce15d3f84f0,47,55),(0x6a145dab36ce3bf14b84f12,48,54),(0x247a4789c79df52e8380e1d,49,55),(0xcab47168bc79fee4d4794d,51,56),(0x1c14a4c0ceff1d009565bdc,52,52),(0x282b8ffda0ca46b20341bbb,52,54),(0x9dd8b7a909a122ba3477202,52,56),(0xb2b03f4289f558cdbf456b,54,56)]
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
theorem conclusion : AffineWireTree.Solves t3467 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3467

namespace W113Vega13.C08.N3468
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3468
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3468.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,71683,0x1101201010001,[.raw 2 0x177ddfd 10 0x1350130012d06012702]⟩,⟨2,35193,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013202]⟩,⟨2,9817,0x1201101111000,[.raw 2 0x1f5d57f 10 0x1360130012506013802]⟩,⟨2,9347,0x1001101111200,[.raw 2 0x1f5d57f 10 0x1300209020606013802]⟩,⟨2,0x25bc2,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020132020904]⟩,⟨2,53723,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,0x2b3a9,0x210010000111,[.raw 2 0x3df7fd5 10 0x1380201360130012506]⟩,⟨2,0x2555f,0x101001011021,[.raw 2 0x377dd7d 8 0x136020133022404]⟩,⟨2,30786,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13002013502]⟩,⟨2,9287,0x1000110121100,[.raw 2 0x1fd775f 8 0x130020704012e02]⟩,⟨2,53470,0x100101211001,[.raw 2 0x37ddd7d 25 0xa362831142f0a2d012b081f021e0c19041702122d15013302]⟩,⟨2,0x1bf32,0x110100201100,[.raw 2 0x35dff5f 23 0x1310201290521051e0a1a2019051705150511050d6913]⟩,⟨2,23575,0x210100101100,[.raw 2 0x3ddf75f 23 0x13102053805370536052f052d04190218020e020d0f13]⟩,⟨2,0x19694,0x1012010101110,[.raw 2 0x1df7757 8 0x133020304012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3468.length) := [(3304,0,0),(6397,0,1),(7117,0,2),(6403,0,3),(4915,0,4),(6344,0,5),(6218,0,6),(6305,0,7),(5508,0,8),(4685,0,9),(5269,0,10),(7932,0,11),(7120,0,12),(3086,1,1),(5827,1,2),(5739,1,3),(7760,1,4),(6079,1,5),(6231,1,6),(6092,1,7),(6234,1,8),(7540,1,9),(6841,1,10),(4550,1,11),(5833,1,12),(3066,2,2),(5794,2,3),(6604,2,4),(6309,2,5),(6293,2,6),(6268,2,7),(5870,2,8),(5668,2,9),(5980,2,10),(6399,2,11),(6547,2,12),(3258,3,3),(6755,3,4),(6382,3,5),(5862,3,6),(6296,3,7),(5708,3,8),(7238,3,9),(6712,3,10),(5811,3,11),(6631,3,12),(39076,3,13),(0x1761d1,3,32),(81812,3,38),(5993,3,43),(0x7f136,3,46),(0xb5118,3,47),(0x178264,3,48),(13139,3,52),(38542,3,54),(0x3d3e3a,3,56),(3317,4,4),(5606,4,5),(5751,4,6),(5804,4,7),(7566,4,8),(7092,4,9),(6758,4,10),(5395,4,11),(4749,4,12),(3281,5,5),(6605,5,6),(6599,5,7),(6561,5,8),(5639,5,9),(5941,5,10),(6845,5,11),(6186,5,12),(3300,6,6),(6525,6,7),(6485,6,8),(5997,6,9),(6191,6,10),(6424,6,11),(6376,6,12),(0x1fffa,6,24),(0x32b54,6,37),(0x3bc54a,6,45),(0xd8c86,6,47),(0x102889,6,51),(0x111300,6,52),(0x1ae051,6,55),(0x614a9,6,56),(3308,7,7),(6441,7,8),(6018,7,9),(6136,7,10),(6415,7,11),(6237,7,12),(3504,8,8),(8437,8,9),(7252,8,10),(3638,8,11),(5276,8,12),(4026,9,9),(7400,9,10),(4859,9,11),(3967,9,12),(3550,10,10),(5427,10,11),(5335,10,12),(0x23a9f,10,54),(4126,11,11),(9212,11,12),(3974,12,12),(0x4c997,12,54),(0x440ab,13,48),(0x2ac9e,20,48),(0x3d304,21,47),(22332,22,25),(0x24129,22,35),(0x1bed1,23,25),(7206,24,43),(0x2f52e,24,48),(0x1eadc,25,31),(0x5b673,25,45),(0x2d575,25,48),(0x2c06c,31,35),(12920,31,47),(29748,32,36),(9925,32,49),(45063,35,45),(0x1213e8,35,48),(83475,36,38),(0xc69c0,36,44),(0x11b2f3,36,45),(0x569f6,36,47),(0x35a4c2,36,49),(0x9a72d,36,54),(0x2dbdcd,36,56),(10665,38,48),(57279,38,49),(281,40,43),(29832,40,54),(47767,43,45),(67714,43,47),(1160,43,52),(11234,43,53),(1052,43,54),(7835,43,55),(0xb3506,45,49),(0x9dab9,45,52),(0xb180f,47,48),(0x279e4,47,49),(0xdc757,47,54),(0x2241e,48,51),(0xf6bff,48,52),(0x45661,48,54),(0x1aafb,49,49),(0x4087a,49,50),(0x29254,49,51),(0x32df2,52,54),(22072,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(147,![36,-31,5,-6,-33,22,4,15,-34,-40,-29,40,35]),(0x1b17f,![1,-1,-2,4,1,-2,-3,-1,-2,2,1,2,1]),(286,![8,-8,-19,40,13,-16,-32,-12,-22,20,10,21,11]),(60382,![4,2,-2,1,1,-2,-3,3,2,-4,0,-1,-3]),(81,![24,-18,-28,-39,-8,38,-37,24,-15,40,12,-39,4]),(747,![13,-18,-40,-36,14,-7,18,-29,18,10,-3,37,-17]),(731,![12,-4,10,-3,-10,-10,4,-10,-27,-34,-11,40,38]),(96595,![0,1,-1,4,2,-2,0,2,-1,-1,2,-1,1]),(680,![18,-31,0,-23,23,15,6,4,-40,25,2,-35,31]),(1024,![0,8,12,-14,-23,5,6,40,9,-23,11,-21,11])]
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
theorem conclusion : AffineWireTree.Solves t3468 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3468

namespace W113Vega13.C08.N3469
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3469
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3469.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2f5eef32f3e142304f54aa,0x1101201010001,[.raw 2 0x177ddfd 10 0x1350130012d06012702]⟩,⟨2,0xe1004ae0387b8467dfe1aa,0x1000100111200,[.raw 2 0x1fdf57f 29 0x1300219373236193519334b321931012b0126141b0a180a140a0e7d19]⟩,⟨2,0x399041e2563c86d0e2dd26,0x111001020011,[.raw 2 0x357dff5 8 0x12e020130020704]⟩,⟨2,0x22741ca69ff70af4731f28,0x1001100111200,[.raw 2 0x1f5f57f 27 0x19371936193419314b30192d012b01260a181414140e6417013202]⟩,⟨2,0xa53fbdaca1dd16bf3202cc,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13002013502]⟩,⟨2,0x44337c27b169b9377a19e,0x1000200111100,[.raw 2 0x1fff55f 10 0x130020135012d012706]⟩,⟨2,0x169eff2194d13207a319f0,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020133020304]⟩,⟨2,0x448d267eb6e42b4495c384,0x101201010001,[.raw 2 0x377ddfd 10 0x12d0201350130012706]⟩,⟨2,0x9da4a508db0bce2b996832,0x1001001210001,[.raw 2 0x1f7ddfd 29 0x137013501300605360532053105270a22021e021d021804100a071415]⟩,⟨2,0x35ab62e79a1bcd3c93ea0a,0x110011000211,[.raw 2 0x35f5ff5 27 0x1320219371936193419314b30192d012b01260a181414140e6417]⟩,⟨2,0xb51be647993e39467a5c0,0x10110201110,[.raw 2 0x3dd7f57 12 0x1270201350130012d022308]⟩,⟨2,0x16e0107818fcf05184db00,0x110100201100,[.raw 2 0x35dff5f 26 0x13102012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x6482b1e94cdaa1dfe662ea,0x101001011021,[.raw 2 0x377dd7d 8 0x136020133022404]⟩,⟨2,0x62ba10cbd61cd10df4838,0x1012010101110,[.raw 2 0x1df7757 8 0x133020304012d02]⟩,⟨2,0x30a9a422b53b19ef3c80d0,0x110110201110,[.raw 2 0x35d7f57 29 0x5360532053105270a22021e021d021804100a07141501370135013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3469.length) := [(0x26330d383c85715b47a5ec8,3,13),(0x7bbe6d7590d24a8c99dd36,3,38),(0x367f52fd726817d17b5ab0,3,43),(0x8f24b0994e4a23383f222,13,40),(0x12d4fa56b5e4cb55507317e,13,47),(0x8b02998d3e26c322b5d0b6,13,49),(0x1a05bbfd25c2649ecf9b602,13,52),(0xc2320c7571468607952a0c,14,14),(0x6726a45f889a969b99bdbc,14,22),(0x4713b0122638da4d565f9c,14,31),(0x571e15a5021685340b0fd4,14,47),(0x2ec45d8d90bbe54a496a646,14,53),(0x25a16e9222df16773df2320,14,55),(0x88ba7db0e17203f8855e,15,49),(0xbf0139497cd06c3cc14088,16,16),(0x661f7635225e5196642ac8,16,49),(0x920a841871528a13197bda,16,54),(0x1b63ce0d52fff9da5f7f766,18,48),(0xb31b54ef571034c7582214,18,54),(0x64cad0c97d3904f46dbd10,20,24),(0x694a9ae01f4826bfab79e,20,38),(0x2b16967f2956efe2c62344,20,54),(0x6cb302502c3e7a277ada54,20,55),(0x5c6ebbf71d2ac516c1f416,23,51),(0x13197157c80b07f38dbd938,23,54),(0x235bc8047c30a67eb860290,23,55),(0xa6fe96b839c45dffc2740,24,24),(0x744424da29dff4efc64f8,24,40),(0xc2b47aa3c1026599432864,24,48),(0x2588f6e1146ce878ce0bc2,25,52),(0xa501060fc2191d3644c7e0,26,36),(0x35c2692e44ab14e8281cda,26,48),(0x34cc3600d30a33e45d15894,27,36),(0xc454533fbaf69af2680692,27,45),(0xf236a9ec5780b4e163c148,27,55),(0xbcc8ed0fef7f6201e9e44,29,29),(0x13a5561dd252e18e7c95504,29,39),(0x18b1b7f8f08c766b310734,29,45),(0x696330d3fce78be4f9db40,29,49),(0x2db8ec4aee8fef4350923a,29,52),(0xa6e1bff3ae2bdeb0dc78c8,29,55),(0x1f7dec91cd0c80399edddf4,30,36),(0x8ee3eeaffdb2b5ed82c584,30,52),(0x7da9349ee937a476733f8,31,49),(0x2cebdeed39c64852915b20,32,47),(0xffcec95077702e2f69f43c,32,53),(0xf1373e58e8c531c6c9cfb4,33,49),(0x10ec44851c1ff46679a8d32,33,54),(0x84bc5227bf9aa3f93c4ec2,33,55),(0x2660847bf0c8752f85fabbc,35,47),(0x6ffe0c191012b8d4707fae,36,38),(0x1c1366e8a77f147022d5f6,36,43),(0xf74cfecb631541d7e7f8,38,40),(0xf30b9aecf7900fb0fb70b,38,49),(0x15c6996ee856aeaaafc80b,38,52),(0x1657b4c27a7a12960838b5,38,55),(0x1a559534cacfeef73214a,40,43),(0x5d2c355a09588aca6110a,40,48),(0x1ccacf4d6eb11e0f944241,40,50),(0x9ef2ea264a5903bc70408,40,54),(0x12ec1683f2aacdfce66f8,41,49),(0x14b54a68988aef3319db66,42,48),(0xb9552d47f5a456f4a24d1,42,49),(0xd7b61f5b68e7af299e84,42,54),(0x254b767634cc2860e03021,42,55),(0x1a204d0a5c4d4f6f88638,43,43),(0xafea45a046a48e3aa594,43,45),(0x2d50751182cca02686d7c8,43,47),(0x3b4785d5bc8ce0d24ee127,43,48),(0x1a3a1a80881278feb51962,43,52),(0x675ecd92ebc5dae9026867,43,53),(0xa156c21280e6e5360065cc,45,45),(0x2a0edecf938a94bbe69f55b,45,48),(0x1202559f05251c00e243d37,46,52),(0xb2ce84ebb31ab82244a99a,47,49),(0x5cf3766112a5ef3dedf631,47,50),(0x86be2bdc1584fd7e1c582d,51,52)]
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
theorem conclusion : AffineWireTree.Solves t3469 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3469

namespace W113Vega13.C08.N3475
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3475
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3475.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,94704,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x1330130012d060132020304]⟩,⟨2,0x55854,0x20110101100,[.raw 2 0x3fd775f 8 0x13b02012e020c04]⟩,⟨2,30449,0x10210101100,[.raw 2 0x3df775f 31 0x13b02053905383234192f282d012b1424061f021d021902131a0e1401461b]⟩,⟨2,27412,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x1380201320209020306]⟩,⟨2,2377,0x1000100120100,[.raw 2 0x1fdf7df 10 0x13802012e0207020306]⟩,⟨2,62958,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,64084,0x2000100110100,[.raw 2 0x3fdf5df 8 0x138020135020304]⟩,⟨2,71106,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13002013502]⟩,⟨2,17923,0x1101201010011,[.raw 2 0x177ddf5 31 0x53905383234192f282d012b1424061f021d021902131a0e1401461b013b02]⟩,⟨2,3000,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,2861,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020133020304]⟩,⟨2,35133,0x102101011001,[.raw 2 0x37ddd7d 8 0x12d020304013302]⟩,⟨2,70678,0x100101210001,[.raw 2 0x37dddfd 30 0x643202c5317d2f01e12d062b012a01c8240a1e01821902de130133020304]⟩,⟨2,20312,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013b02]⟩,⟨2,0x2351d,0x110011001211,[.raw 2 0x35f5f75 12 0x13202030401330130012d06]⟩,⟨2,2042,0x201101011001,[.raw 2 0x3f5dd7d 10 0x12d0203040139022304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3475.length) := [(1887,0,0),(4496,0,1),(5455,0,2),(5225,0,3),(5021,0,4),(5667,0,5),(4100,0,6),(4925,0,7),(5965,0,8),(6269,0,9),(5265,0,10),(5185,0,11),(5457,0,12),(2393,1,1),(4469,1,2),(5219,1,3),(5205,1,4),(6197,1,5),(4822,1,6),(6455,1,7),(5837,1,8),(4941,1,9),(5365,1,10),(4009,1,11),(4137,1,12),(2465,2,2),(5207,2,3),(5502,2,4),(5541,2,5),(4265,2,6),(5680,2,7),(3695,2,8),(6640,2,9),(5096,2,10),(5236,2,11),(5896,2,12),(2617,3,3),(5208,3,4),(5231,3,5),(5255,3,6),(5239,3,7),(5244,3,8),(5244,3,9),(5220,3,10),(5217,3,11),(5234,3,12),(0x8251b,3,13),(0x3595f,3,19),(0x823f5,3,25),(48378,3,26),(0x10c935,3,35),(72632,3,40),(67054,3,43),(2518,4,4),(5359,4,5),(5253,4,6),(4848,4,7),(5743,4,8),(4812,4,9),(5246,4,10),(5350,4,11),(4880,4,12),(1831,5,5),(6167,5,6),(4493,5,7),(5336,5,8),(5303,5,9),(5196,5,10),(5760,5,11),(6374,5,12),(2231,6,6),(6231,6,7),(5661,6,8),(5501,6,9),(5389,6,10),(4405,6,11),(4739,6,12),(0xd9de2,6,31),(0x217ae8,6,36),(0xcf3d0,6,49),(0x36690,6,53),(0x15c427,6,57),(1785,7,7),(6597,7,8),(3864,7,9),(5316,7,10),(6500,7,11),(5324,7,12),(0x138e9d,7,48),(2179,8,8),(4579,8,9),(5496,8,10),(4494,8,11),(4854,8,12),(2403,9,9),(4710,9,10),(6486,9,11),(5172,9,12),(2700,10,10),(5010,10,11),(4818,10,12),(2023,11,11),(5122,11,12),(2151,12,12),(0x1c6289,12,35),(0x4de03,21,45),(24579,22,47),(0x2a479,22,50),(95202,22,55),(0x54359,22,58),(0x56f4e,23,35),(65549,23,58),(0x6685b,24,35),(0x6e82f,24,49),(3832,25,32),(0x1f1da,25,45),(27596,25,49),(0x9e982,25,50),(42799,25,55),(0x2e602,25,58),(50938,29,45),(0x10886d,31,49),(16459,32,45),(0x26adc,32,52),(11706,33,45),(0x7937c,35,47),(28366,35,53),(0x10a339,35,57),(0x35e42c,35,59),(0x43be2,36,46),(0x2232c8,36,58),(3223,39,45),(70268,43,45),(24723,43,47),(2189,43,52),(26715,43,53),(60468,43,57),(42204,43,59),(0x9752c,44,48),(0xf2aa9,45,46),(0x10cdaa,45,47),(0x77d91,45,49),(0x270f3,45,52),(0xfa459,45,58),(0x491a7,46,47),(0x46728,47,49),(56350,48,55),(0x792fc,49,57),(0xb0f61,49,58),(0x1126b5,52,55),(0xfb844,52,58),(49264,52,59),(0x70270,53,58),(0x54f01,54,58),(0x43456,55,56),(0x72fd9,56,59),(99096,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x19fe1,![1,2,2,0,0,-4,0,-3,-1,-1,1,3,4]),(526,![18,-3,10,0,-20,37,21,3,-18,-15,-40,22,-12]),(389,![13,33,18,0,-4,-37,40,-29,28,-32,1,15,6]),(58543,![4,1,-1,0,2,-2,0,2,-4,-2,1,-1,1]),(151,![7,-35,23,0,-2,15,-31,-10,-37,40,-11,14,14]),(999,![37,-9,14,0,-12,35,15,-1,-22,-40,-18,13,-39]),(315,![1,21,-7,0,0,-5,3,-32,-8,-9,2,40,17]),(43497,![3,1,-2,0,2,-2,1,2,-4,1,0,-1,2]),(1156,![35,14,-21,0,16,-20,14,24,-40,5,2,-10,16])]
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
theorem conclusion : AffineWireTree.Solves t3475 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3475

namespace W113Vega13.C08.N3477
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3477
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3477.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x57d11c09891e2e8beb0,0x110101001210,[.raw 2 0x35ddf77 25 0x13c02030403c2370d2b072a01263c1f0a1a3c163c1203db11]⟩,⟨2,0x1e343ebf394a998e130,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xb17b380753a8e946530,0x120101010001,[.raw 2 0x37dddfd 13 0x193c012b012819070133020304]⟩,⟨2,0x107f5755ae6ce5cae7b0,0x110100201100,[.raw 2 0x35dff5f 26 0x13102012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0xa08130a03bd98de4f30,0x120101000110,[.raw 2 0x37ddfd7 13 0x13c021933012b012832031909]⟩,⟨2,0x28983662f805dbbb7a0,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x1380209040132020304]⟩,⟨2,0x31fe779721c763f5150,0x1000100120100,[.raw 2 0x1fdf7df 10 0x13802012e0207020306]⟩,⟨2,0x534933477925544c810,0x1101001010021,[.raw 2 0x177ddfd 6 0x13b02012702]⟩,⟨2,0x1a50dabe5ec960db600,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020136020304]⟩,⟨2,0x516a7e31b495d8cb640,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020133020304]⟩,⟨2,0x3632b109b0069f86140,0x111011020011,[.raw 2 0x3575ff5 8 0x12e020704013002]⟩,⟨2,0x3283acef327a021b020,0x210100101100,[.raw 2 0x3ddf75f 8 0x13102013b020704]⟩,⟨2,0x6a50b09d2be65457b60,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13002013502]⟩,⟨2,0x1da11a8c9e797d263e0,0x1000200110100,[.raw 2 0x1fff5df 12 0x138020135012d0127020308]⟩,⟨2,0x4456bb28408fbf55240,0x1001010110201,[.raw 2 0x1f775fd 25 0x3c2370d2b072a01263c1f0a1a3c163c1203db11013c020304]⟩,⟨2,0x378a9c4e3fb20b8a5d0,0x1021010110001,[.raw 2 0x1f775fd 13 0x1933012b01281907013c020304]⟩,⟨2,0x305645ef532d6821cb0,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x1339ecb7ddac593c710,0x10110120100,[.raw 2 0x3dd77df 17 0x193c1937012b01281927190b013b020304]⟩,⟨2,0x58e313fb135edf0590,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x401b4c73f6f6021dd20,0x110011001211,[.raw 2 0x35f5f75 10 0x1320203040138020904]⟩,⟨2,0x5ac61485d136bd2ff0,0x1001010120110,[.raw 2 0x1f777d7 22 0x13b013a013701330207020b193c012b012832031909]⟩,⟨2,0x138e7273d2e2798e7e0,0x1001100111020,[.raw 2 0x1f5f57f 6 0x13402013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3477.length) := [(0x37d199dd158b70b0680,3,38),(0xf43023d2e3c07620130,3,40),(0x16da2e703914a9a65a0,3,41),(0x54297fb8b59722b48a0,3,42),(0x56029c1d720a5fb1b0,7,42),(0x5f0d79fab01e3a86a80,13,14),(0x34668eb0e8990fca60,13,40),(0x23181a87cebfcb3e076,13,43),(0x7e09ade10b3a3bb9680,14,16),(0x7daff3cd1bca1ef2ce0,14,22),(0x4e23eaca29fab5e320,14,40),(0xacce9426e69f4cde18,14,43),(0xa5f5e975628b77fcc50,14,53),(0xb7efd8307529371d98,15,43),(0x2564f5cec92374a1e870,15,49),(0x29cd83916022aaf9220,16,35),(0x1031bae9a2eb5f2c708,16,43),(0x1135b9fd3b137b9d33d0,16,47),(0x31e690a1824cc561bf0,16,50),(0x223056539f0207b781e0,17,59),(0x677e2d8d96001ebd740,18,26),(0x17245b1e0d4d08f2e7e,18,43),(0x5c18b9dd087f1afff20,18,50),(0x71761a8b90098d908d0,18,55),(0x62465b9b480f59aa6e0,20,25),(0x5239dba252b347dbe0,20,40),(0x10420013c12fcbc6a080,20,55),(0x5a42cee6cd3e1203e60,22,22),(0x582c0af0907f3440f60,22,24),(0x65313da1311245aa70,22,40),(0x6d0a615336b37289840,23,25),(0x3399239ba68cafe48e0,23,29),(0x22492810a11f6db140,23,41),(0xd10a7cf10253f427f80,23,44),(0x503c5d56b326cd00f40,23,55),(0xbafafaa3cc6334bdd40,24,24),(0xa3575f8c6868a8dd30,24,42),(0x2c9da7fd325eb8c1530,24,43),(0xb38d976a5c6cc2c73c0,25,25),(0x5f136f11a3e316239c0,25,39),(0x8c03e885c0a2e341a60,26,49),(0x45e2aa341169c34d90,27,45),(0xe8f83e98bda6d193820,30,45),(0x627c09ae64e5abc66b0,30,47),(0xcfcba66eae6ef03c0,31,40),(0x135d93194789798a06d0,31,50),(0x13dc73bd765d5563db30,32,45),(0x5e25a119c25c57c170,33,45),(0x15c0034f1127c2f5f050,33,49),(0x48b731dc1f383eea0d0,36,38),(0x1606830217a0cbee88,38,40),(0x3ae582800496f8fb408,38,45),(0x2942fc622dbd268f580,38,49),(0x38b518409f7e03d70e8,38,52),(0x36598fb1af447b6edd0,38,53),(0x22be128d77f2a7ba120,38,54),(0x2c190f0bf627bbd199,40,43),(0x2cb4afbbb0500539830,40,60),(0x2aa5f9b60eaa2677290,41,45),(0x17b100c9a488ab81ea0,41,60),(0x12b79b1947ad0920a8,42,43),(0x4964a1bcad8084a550,42,44),(0x4df96e397cf6c7a350,42,45),(0x1f25dfabd704564f978,42,49),(0x2463bf610013bb40d18,42,55),(0x1d399bf86b294463a8,43,43),(0x1bf7edc5123f5870380,43,45),(0x8930ffa2d5175edbe0,43,49),(0x5ddae2cdc8f44eb168,43,55),(0x5c50b1279c8f520ce55,43,59)]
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
theorem conclusion : AffineWireTree.Solves t3477 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3477

namespace W113Vega13.C08.N3479
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3479
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3479.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,32389,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020132020904]⟩,⟨2,58315,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,21272,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,58315,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13002013502]⟩,⟨2,4816,0x1000100120100,[.raw 2 0x1fdf7df 10 0x13802012e0207020306]⟩,⟨2,20214,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x1380201320209020306]⟩,⟨2,45914,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x1330130012d060132020304]⟩,⟨2,0x197c0,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13b020131020704]⟩,⟨2,28160,0x2101001010011,[.raw 2 0x377ddf5 8 0x13b020136020304]⟩,⟨2,0x1ed96,0x1101001010021,[.raw 2 0x177ddfd 6 0x13b02012702]⟩,⟨2,0x1bdb8,0x210011000111,[.raw 2 0x3df5fd5 10 0x13202013d0133012f06]⟩,⟨2,52000,0x110011001211,[.raw 2 0x35f5f75 12 0x13202030401330130012d06]⟩,⟨2,1389,0x1001010120100,[.raw 2 0x1f777df 10 0x13702012e0224020306]⟩,⟨2,52469,0x1020110100100,[.raw 2 0x1fd77df 8 0x13602012e020304]⟩,⟨2,32060,0x1020110101100,[.raw 2 0x1fd775f 8 0x136020304012e02]⟩,⟨2,53832,0x1012010100110,[.raw 2 0x1df77d7 8 0x13302012d020304]⟩,⟨2,21333,0x100101210001,[.raw 2 0x37dddfd 30 0x643202c5317d2f01e12d062b012a01c8240a1e01821902de130133020304]⟩,⟨2,77260,0x100101211001,[.raw 2 0x37ddd7d 23 0x2831142f0f2d052c012b0a1f101902121e032d13013302]⟩,⟨2,95416,0x110100201100,[.raw 2 0x35dff5f 23 0x1310201290521051e0a1a2019051705150511050d6913]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3479.length) := [(2432,0,0),(4558,0,1),(4237,0,2),(4278,0,3),(4369,0,4),(4372,0,5),(4118,0,6),(4364,0,7),(4226,0,8),(3975,0,9),(3935,0,10),(4305,0,11),(4200,0,12),(2323,1,1),(4595,1,2),(4294,1,3),(4257,1,4),(4430,1,5),(3692,1,6),(4402,1,7),(4116,1,8),(4555,1,9),(4077,1,10),(4191,1,11),(4368,1,12),(2270,2,2),(4371,2,3),(4118,2,4),(4441,2,5),(3963,2,6),(4399,2,7),(4271,2,8),(4634,2,9),(4340,2,10),(4272,2,11),(4417,2,12),(2179,3,3),(4339,3,4),(4354,3,5),(4396,3,6),(4388,3,7),(4357,3,8),(4399,3,9),(4382,3,10),(4384,3,11),(4372,3,12),(0x6c8e9,3,13),(0xe53c4,3,16),(0x73c97,3,25),(35774,3,43),(2281,4,4),(4208,4,5),(4653,4,6),(4097,4,7),(4512,4,8),(4286,4,9),(4666,4,10),(4160,4,11),(4317,4,12),(2217,5,5),(4182,5,6),(4438,5,7),(4270,5,8),(4348,5,9),(4135,5,10),(4458,5,11),(4368,5,12),(2754,6,6),(4398,6,7),(4654,6,8),(3897,6,9),(4621,6,10),(4757,6,11),(4302,6,12),(0x1086ea,6,25),(0x264ac,6,35),(0x5869b,6,44),(0x9f437,6,45),(0x6f15a,6,46),(0x13c183,6,47),(0xf47a9,6,50),(0x2319bb,6,58),(0x425a08,6,61),(2282,7,7),(4318,7,8),(4153,7,9),(4053,7,10),(4637,7,11),(4340,7,12),(13344,7,43),(0x918f0,7,49),(2225,8,8),(4352,8,9),(4565,8,10),(4388,8,11),(4376,8,12),(2515,9,9),(4878,9,10),(3892,9,11),(4501,9,12),(2653,10,10),(3960,10,11),(4471,10,12),(2425,11,11),(4299,11,12),(2180,12,12),(33970,21,25),(68989,21,35),(8147,22,55),(5269,23,58),(20978,24,49),(0x19baf,25,25),(0x2a9e2,25,31),(0x1f6db,25,59),(0x6161a,30,49),(41068,31,47),(0x5865f,31,49),(0x1b21b,31,58),(7268,32,49),(0x803f5,35,36),(0x1f1ed,35,45),(0x10ecd2,35,48),(0x60d24,35,52),(0xaea33,35,56),(0x95b91,36,44),(0x30b3a9,36,50),(29282,36,58),(168,38,43),(0x24b40,39,54),(84475,43,47),(9700,43,49),(64964,43,50),(50285,43,53),(51233,43,54),(35740,43,55),(10727,43,60),(0x1bda7,43,61),(0x80f5f,45,46),(0xb86d5,45,47),(0x7bde0,45,49),(0x4c5b7,45,58),(0x1063b2,47,49),(38186,47,58),(0x65fd7,48,48),(0x9fc59,48,51),(0x91eef,48,52),(0x1c3bf,48,57),(0xd114f,49,50),(0x6c98e,49,61),(7017,52,55),(0x104854,52,56),(0xe6290,52,61),(0x6150c,53,58),(0x4fba1,54,55),(0x37a44,54,56),(0xaca69,54,58),(0x3697a,55,56),(30506,56,56),(0xa737b,58,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(958,![13,7,1,0,-17,10,-3,17,-7,-25,-40,24,-4]),(95102,![0,1,-1,0,-1,2,1,2,3,1,0,-3,-4]),(769,![0,23,16,0,-14,7,-40,0,-10,20,-5,-15,4]),(21934,![2,-4,0,0,0,4,-1,3,-3,-2,2,-3,1])]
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
theorem conclusion : AffineWireTree.Solves t3479 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3479

namespace W113Vega13.C08.N3480
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3480
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3480.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1c54b,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,75720,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013202]⟩,⟨2,16278,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x1330130012d060132020304]⟩,⟨2,0x2976b,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13b020131020704]⟩,⟨2,0x19e2b,0x1101001010021,[.raw 2 0x177ddfd 6 0x13b02012702]⟩,⟨2,14020,0x1001010120100,[.raw 2 0x1f777df 10 0x13702012e0224020306]⟩,⟨2,13855,0x110011000211,[.raw 2 0x35f5ff5 8 0x132020130020904]⟩,⟨2,0x1ee97,0x110011001211,[.raw 2 0x35f5f75 12 0x13202030401330130012d06]⟩,⟨2,14712,0x2010110101100,[.raw 2 0x3dd775f 8 0x136020304013b02]⟩,⟨2,94742,0x100101210001,[.raw 2 0x37dddfd 30 0x643202c5317d2f01e12d062b012a01c8240a1e01821902de130133020304]⟩,⟨2,35955,0x110101200110,[.raw 2 0x35ddfd7 12 0x13d0131012d020108013c02]⟩,⟨2,93823,0x1020110101100,[.raw 2 0x1fd775f 8 0x136020304012e02]⟩,⟨2,63934,0x110100201110,[.raw 2 0x35dff57 12 0x131020104013d013c012d06]⟩,⟨2,32977,0x1010210100110,[.raw 2 0x1df77d7 21 0x193d193919361934012b012a19274b0f012d020304]⟩,⟨2,25467,0x1012010101110,[.raw 2 0x1df7757 8 0x133020304012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3480.length) := [(3910,0,0),(8983,0,1),(9394,0,2),(9124,0,3),(9396,0,4),(8907,0,5),(8787,0,6),(8794,0,7),(9801,0,8),(10347,0,9),(9389,0,10),(7964,0,11),(9360,0,12),(3916,1,1),(9143,1,2),(9024,1,3),(10689,1,4),(8824,1,5),(7320,1,6),(8381,1,7),(8328,1,8),(7786,1,9),(8600,1,10),(9327,1,11),(11283,1,12),(5141,2,2),(9094,2,3),(8148,2,4),(8553,2,5),(8711,2,6),(9256,2,7),(8881,2,8),(10179,2,9),(9633,2,10),(8578,2,11),(8946,2,12),(4519,3,3),(9101,3,4),(9044,3,5),(9029,3,6),(9052,3,7),(9014,3,8),(9025,3,9),(9109,3,10),(9045,3,11),(9043,3,12),(0x3d7bd,3,15),(0x8d56f,3,18),(0x7dab0,3,30),(44346,3,31),(13085,3,40),(0x2ac9e,3,43),(0x5e080,3,44),(0x35330,3,50),(0x93838,3,60),(4204,4,4),(9349,4,5),(10493,4,6),(9100,4,7),(9477,4,8),(8111,4,9),(8529,4,10),(10108,4,11),(7788,4,12),(4375,5,5),(9668,5,6),(9259,5,7),(8932,5,8),(9360,5,9),(10306,5,10),(9059,5,11),(8459,5,12),(3917,6,6),(8847,6,7),(8752,6,8),(8308,6,9),(8208,6,10),(8783,6,11),(10589,6,12),(0x93110,6,45),(0x14c402,6,50),(0xcdfe1,6,58),(4665,7,7),(9131,7,8),(9815,7,9),(9307,7,10),(8330,7,11),(9088,7,12),(17347,7,43),(4151,8,8),(8332,8,9),(9306,8,10),(9545,8,11),(9259,8,12),(4983,9,9),(8756,9,10),(8471,9,11),(8875,9,12),(3361,10,10),(8699,10,11),(9677,10,12),(4566,11,11),(10034,11,12),(85091,11,49),(3827,12,12),(0x381b6,12,58),(15761,14,43),(0x29f5b,22,55),(65,24,43),(51731,24,49),(0x1afc0,25,45),(0x5ea53,25,50),(0x2f7f7,29,45),(0x635de,30,45),(0x8336d,30,49),(16001,31,43),(0xb8f21,31,49),(0x7313c,31,61),(0x21b17,32,49),(32686,35,36),(35094,35,45),(0x99ccb,35,48),(0x103e05,35,54),(0x286f82,36,50),(80662,36,58),(0x21683,43,45),(37854,43,47),(57907,43,49),(22750,43,50),(6633,43,54),(30258,43,57),(66023,43,60),(0x16282e,44,45),(0x7f0a9,44,48),(0xb18a5,45,61),(0x40471,46,48),(0x782a1,47,49),(85188,47,50),(0x2a772,47,61),(0xff762,48,55),(0x4b38b,48,60),(0xa6eb2,49,50),(0x6d4ff,49,56),(0x5ee7f,49,57),(0x72034,49,58),(0xe2b5a,49,59),(0x68d19,50,59),(0x545ac,50,61),(0x4ed2b,52,55),(0x5a50a,52,56),(0x44e03,52,58),(0x71da5,53,58),(0x2a0e4,54,55),(0xae216,54,58),(7928,55,56),(27053,57,61),(0x3c26e,58,61),(0xad3cd,59,59),(0x6daeb,59,61),(0xef477,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(899,![23,9,5,0,-25,20,3,9,0,-15,-40,10,-9]),(180,![31,-40,1,0,15,-4,-23,5,-34,-24,6,14,19]),(18,![14,-21,30,0,-23,1,-12,15,-5,40,5,-26,-9]),(587,![7,40,40,0,-13,-36,-25,-24,-4,-3,-2,12,28]),(33038,![2,-2,-1,0,-2,2,2,4,0,-4,-3,1,-1]),(12506,![0,2,2,0,1,-2,1,-3,-3,-3,-2,4,3]),(1316,![15,34,-7,0,-28,-16,38,8,-4,0,32,22,-40])]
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
theorem conclusion : AffineWireTree.Solves t3480 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3480

namespace W113Vega13.C08.N3483
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3483
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3483.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x16445612525044784b1a,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013202]⟩,⟨2,0x23ace8d57548bea808698,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020132020904]⟩,⟨2,0xc64f6d8d4d77c99752ee,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,0x3460ac15638d9a768c20a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13c02013202]⟩,⟨2,0x314add62124d05a6eafe4,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13002013502]⟩,⟨2,0x1aefefd19d5ba5888bfcc,0x1101001210001,[.raw 2 0x177ddfd 28 0x193a14381434142f282d012b018223021308120211100e5a17012702]⟩,⟨2,0xf4e69d094b8a0b6e0cb8,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x1380209040132020304]⟩,⟨2,0xa0d721974e5a5556331a,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020133020304]⟩,⟨2,0xe10e7568ec7e2f428b60,0x110101020011,[.raw 2 0x35ddff5 10 0x12e0224040137020304]⟩,⟨2,0x6131beb6330f7fbe0e,0x102101011001,[.raw 2 0x37ddd7d 8 0x12d020304013302]⟩,⟨2,0xc279b937b51b7b628efe,0x1020110100100,[.raw 2 0x1fd77df 8 0x13602012e020304]⟩,⟨2,0x29518252fdcacc4d02cb0,0x110100201100,[.raw 2 0x35dff5f 26 0x13102012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0xb7e46b62aa22462181b2,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013102]⟩,⟨2,0x7e320b44f7bbad5766a4,0x121001011011,[.raw 2 0x377dd75 8 0x12e020304013602]⟩,⟨2,0x66ff9981afc451eb55a4,0x10110201110,[.raw 2 0x3dd7f57 28 0x12702193a14381434142f282d012b018223021308120211100e5a17]⟩,⟨2,0x2c4ca38a979e846800d92,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013c02]⟩,⟨2,0x48e6df69885b4e32ce90,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020136020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3483.length) := [(0x16d14386ebcc154c3b6494,3,13),(0x170617bb8967c76d5abfc,3,16),(0x1273bdc8e24a8b12076274,3,18),(0x6aa4fe8dd813d89845b20,3,47),(0xacff80ece00a0cdbf27a0,14,35),(0x322832edc0b2fd5ce8ba,16,43),(0x1b66729c16e512dc6e4a8,16,48),(0x77c7459d7d1099521888,16,59),(0x1cdef30bef86eff87950a,17,49),(0x17a51090d5e873c32578,17,52),(0x12fc44f3ab145475056dbc,18,35),(0x295ce70919d1da2dfaf6e,18,49),(0x41fb5c6ef5e036ef8e1f2,18,52),(0x1f5cd04ac842d5e7956,19,43),(0xc759710883465d4d3e6e8,20,35),(0xcaf56dbffea80f03e284,21,45),(0x102a4870414a3aebec91a,22,55),(0xfa7b9161bed8aceb35e,23,43),(0x2d545429144b48240e7c,24,43),(0x37bab5be05fabcf7e488e,24,49),(0x18d5db751cd08f6a308b0,25,25),(0x652f4d45db3e2634bd4de,25,45),(0x43d27740786ce4e2f6430,25,60),(0x2c5888105da8890e72,26,43),(0x1b15209063dcb58060e1c,26,48),(0x2e4f2e135ce187ab8dd08,26,56),(0x41846fbd69bde341a0f98,29,46),(0x4e1c13be5cf661d113174,29,49),(0x1fab5eed0ead23ac918d2,29,59),(0x1ee25893aae83cf8acd90,29,60),(0x7e8e06b9dad2f2e4bb718,30,36),(0x24a36759e0d00dfbacc4,30,43),(0x247fa1609c6a76896e990,30,45),(0x2c5c11753c886cd9d0f24,31,35),(0x29dcbee79651a42ff38,31,43),(0x24dfaf1dd3718dd11f3a4,31,44),(0x20fdbfe6fcea2138a13fa,31,50),(0x221602ec16d1b4954408,31,59),(0x449c25d790916e11b6b64,32,52),(0xcdbfc9fff396d7ef1d2,33,43),(0x3c54910d14473335d636,35,42),(0x3a735a1068e1a0cc44028,35,52),(0x136a4b8884018a3b32ff5e,35,57),(0x138058409826bf98ac5e84,35,58),(0x46a20eed720bad90223d0,36,44),(0x1a011edf3fc2abfd4fc184,36,59),(0x9c634d2177b21ab2061c,38,49),(0x4f135024b411467d415e,38,52),(0x20f947f70f94edeb1ea079,39,39),(0x13f6b0a0f4b85909f810e5,39,45),(0xd964d4da2222e3279af,40,43),(0x9f1d360d1fcd00154c1b,40,60),(0x108dc6d969b9ed75ac3,41,43),(0x45b9cedbbbfe133d902,43,43),(0x9221c062da3c602e1cf3,43,47),(0xf6d75b25c1997aaf2d44,43,52),(0x9c4d500a50c7e79ed98ef,44,56),(0x635ef143469735baa3970,44,60),(0x158005a291139bb8098031,45,45),(0x5a45e6a1251e26eb17caa,45,49),(0x2178b3df8fd17383c907c7,45,50),(0x63e218dbe4149c3349c7a,45,56),(0xb3db0b4f54de4fea140d,46,52),(0x16af705ff4a0a4b76f8f1,47,47),(0xcf987bf2f1a23b36219bc,47,49),(0x2fddd1feb9620f057e59b,47,52),(0x248b88ea6fecf2dce08c7,47,59),(0x108482a28cee26a7b1807,48,58),(0xee2a9d80629160e47db34,49,59),(0x288547d9b871046783e0a,51,58),(0x7c58b0e4d474f5ecff555,52,52),(0x9c5e94596d6cbfe2aefcd,52,60),(0x64fb3e3ff6124c05f8e93,53,59),(0xc122ca4145f430fd792e0,58,59),(0x4e7ccad45a0e0b2467a7d,60,60)]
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
theorem conclusion : AffineWireTree.Solves t3483 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3483

namespace W113Vega13.C08.N3484
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3484
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3484.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,16341,0x110100021110,[.raw 2 0x35dff57 33 0x13b020104233a05381e3705320f31052d012b142304201819121702151e066e1b]⟩,⟨2,0x19ee3,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013202]⟩,⟨2,69892,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13002013502]⟩,⟨2,46119,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,2461,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x1380201320209020306]⟩,⟨2,0x1b387,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020132020904]⟩,⟨2,0x1dd7a,0x110101021100,[.raw 2 0x35ddf5f 25 0x13b020604323c193a3234012b012932220a1a1e190a187d13]⟩,⟨2,81841,0x1101001210001,[.raw 2 0x177ddfd 28 0x193a14381434142f282d012b018223021308120211100e5a17012702]⟩,⟨2,36883,0x1001010121100,[.raw 2 0x1f7775f 10 0x137020304012e022404]⟩,⟨2,29143,0x1101201010001,[.raw 2 0x177ddfd 33 0x5f3a05392d385f343730322f01962d022b121f021d021702122a0e01cd1b012702]⟩,⟨2,73877,0x110100201110,[.raw 2 0x35dff57 33 0x131020104233a05381e3705320f31052d012b142304201819121702151e066e1b]⟩,⟨2,0x22143,0x210010000111,[.raw 2 0x3df7fd5 19 0x13c02053a19351e341e2f1e2c01281611730f]⟩,⟨2,6791,0x210010001111,[.raw 2 0x3df7f55 12 0x13c02030401380135012c06]⟩,⟨2,16940,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020133020304]⟩,⟨2,12301,0x102101011001,[.raw 2 0x37ddd7d 8 0x12d020304013302]⟩,⟨2,3188,0x101201010011,[.raw 2 0x377ddf5 10 0x12d0201040136020304]⟩,⟨2,11484,0x1020110100100,[.raw 2 0x1fd77df 8 0x13602012e020304]⟩,⟨2,68416,0x1012010100110,[.raw 2 0x1df77d7 8 0x13302012d020304]⟩,⟨2,44796,0x1001011210001,[.raw 2 0x1f75dfd 33 0x233a05381e3705320f31052d012b142304201819121702151e066e1b0131020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3484.length) := [(5041,0,0),(9881,0,1),(9714,0,2),(9731,0,3),(9470,0,4),(10019,0,5),(9572,0,6),(9999,0,7),(9774,0,8),(9551,0,9),(9126,0,10),(9995,0,11),(9686,0,12),(4678,1,1),(10069,1,2),(9750,1,3),(9483,1,4),(9956,1,5),(9627,1,6),(9470,1,7),(9253,1,8),(10020,1,9),(9099,1,10),(10270,1,11),(10431,1,12),(0x1c47e5,1,49),(0x59efa,1,52),(4888,2,2),(9759,2,3),(9884,2,4),(9665,2,5),(9768,2,6),(9655,2,7),(9792,2,8),(9517,2,9),(9806,2,10),(9857,2,11),(9674,2,12),(4877,3,3),(9733,3,4),(9782,3,5),(9736,3,6),(9746,3,7),(9774,3,8),(9790,3,9),(9762,3,10),(9745,3,11),(9787,3,12),(0x7c28c,3,13),(0xe6378,3,15),(0x6a867,3,26),(70736,3,43),(0x239dd,3,47),(0x727b1,3,55),(0x24ad25,3,58),(4928,4,4),(9571,4,5),(9870,4,6),(9701,4,7),(9656,4,8),(9985,4,9),(10268,4,10),(9537,4,11),(9888,4,12),(4975,5,5),(9635,5,6),(9842,5,7),(9829,5,8),(9534,5,9),(9223,5,10),(10006,5,11),(9629,5,12),(4944,6,6),(9619,6,7),(9678,6,8),(9933,6,9),(10034,6,10),(9645,6,11),(9890,6,12),(0x95fa2,6,44),(0x7c86e,6,45),(0x245f00,6,49),(0x64084,6,56),(0x167a76,6,59),(4941,7,7),(9839,7,8),(9908,7,9),(9591,7,10),(9640,7,11),(9679,7,12),(4861,8,8),(10143,8,9),(9826,8,10),(9541,8,11),(9912,8,12),(4851,9,9),(10437,9,10),(9332,9,11),(9319,9,12),(5613,10,10),(8959,10,11),(9826,10,12),(5176,11,11),(9927,11,12),(4762,12,12),(0x2212e,14,49),(50944,14,58),(0x1fd6b,17,49),(14625,20,56),(0x37e22,22,47),(745,24,43),(0x3d87e,24,56),(53562,25,25),(17203,25,44),(0x1a69d,25,45),(0x78a72,25,47),(0x1b33d,25,48),(0x1c4e3,26,52),(57631,30,56),(0x5ff95,31,47),(0x28e93,33,52),(0x2476a2,35,36),(0x22616,35,45),(0x260ab9,35,48),(0x48ec6,35,49),(0x33d040,35,52),(0x2b080c,35,58),(0x8abc4,35,60),(0x2b12fc,36,59),(12049,38,56),(0x2d913,39,39),(56792,43,45),(54406,43,47),(7860,43,52),(232,43,57),(12810,43,60),(0x95e12,44,49),(0x38591,44,52),(0x3cccc,44,56),(0x1010eb,45,47),(0x123762,45,52),(0xe2ae2,45,58),(0xe1e7e,46,58),(0x1e15b,47,48),(0x4324c,47,49),(0x85da2,47,52),(0x70050,47,58),(0xb0cc4,47,60),(0x654d9,48,48),(0x34961,48,52),(0x17237f,48,58),(0xe73ae,49,50),(0x5ae83,49,55),(0x207060,49,59),(0x87a35,52,52),(0x1cf181,52,59),(0x8f513,58,60),(0x6970e,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(892,![16,14,2,0,-14,14,-8,1,-5,-16,-40,24,3]),(28259,![3,-3,-2,0,-2,2,-2,4,3,2,-1,-3,-4]),(568,![29,-32,-23,0,-17,20,-18,40,31,16,-14,-31,-35]),(838,![1,-40,12,0,-8,6,-5,-8,-18,26,-11,4,27]),(0x3b420,![0,1,2,0,0,-1,-4,2,-1,-1,1,-2,1])]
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
theorem conclusion : AffineWireTree.Solves t3484 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3484

namespace W113Vega13.C08.N3485
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3485
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3485.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1ae7c643b8c0ca941290,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13002013502]⟩,⟨2,0x1ab109e007e582c1c58,0x2000100110100,[.raw 2 0x3fdf5df 8 0x138020135020304]⟩,⟨2,0x482cc25f963150e9760,0x1000200110100,[.raw 2 0x1fff5df 12 0x138020135012d0127020308]⟩,⟨2,0x1153d0767eb7d4eb85c8,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x1380201320209020306]⟩,⟨2,0x55aa899f9c170525698,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020136020304]⟩,⟨2,0x4859dd6500c40226b50,0x121001011011,[.raw 2 0x377dd75 8 0x12e020304013602]⟩,⟨2,0x1676efc2665f27e47d8,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x1330130012d060132020304]⟩,⟨2,0x1b7da7350c4a91ba1c8,0x1121001010001,[.raw 2 0x177ddfd 10 0x13a0130012e06012702]⟩,⟨2,0x5726555f29d1382f458,0x1001010120100,[.raw 2 0x1f777df 10 0x13702012e0224020306]⟩,⟨2,0x1f0f2afede77104980,0x1001010121100,[.raw 2 0x1f7775f 10 0x137020304012e022404]⟩,⟨2,0x191da1920946f6d9e94,0x1101001210001,[.raw 2 0x177ddfd 28 0x193a14381434142f282d012b018223021308120211100e5a17012702]⟩,⟨2,0x1659263ef01dc76e588,0x1001011210001,[.raw 2 0x1f75dfd 13 0x193b012b012619070131020104]⟩,⟨2,0x692fdc93093f321ba48,0x110011001211,[.raw 2 0x35f5f75 12 0x13202030401330130012d06]⟩,⟨2,0xc6a1df60e0fcda0f80,0x1020110100100,[.raw 2 0x1fd77df 8 0x13602012e020304]⟩,⟨2,0x47265f4e0dff9d02128,0x1020110101100,[.raw 2 0x1fd775f 8 0x136020304012e02]⟩,⟨2,0x3a4bfef7ecd189ab44,0x1101201010001,[.raw 2 0x177ddfd 33 0x5f3a05392d385f343730322f01962d022b121f021d021702122a0e01cd1b012702]⟩,⟨2,0x4327d3ccbea35f65370,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3485.length) := [(0x421915e97067e114c8f0,3,13),(0x53e0a85cf6222ce553c0,3,14),(0x5c000e300a335be2260,3,26),(0x30d35333fe6cd5467c8,3,40),(0xc9b32c7188a9f213ac,13,43),(0x1137ecf042cf2942ef30,13,47),(0x5b08ddc3354f5205718,13,52),(0x72ed01f85eb9c814ec0,14,50),(0x872594419c66757422,15,43),(0x5d1c97556e245277ad8,15,52),(0x1903d5d81af8a0d91088,16,48),(0x27113434396d15a6390,17,59),(0x54b1ace8b9fb61c5078,21,59),(0x9b3c8fe98f35cb2184,23,43),(0x22295f111a4673c67c,24,43),(0x1137ecf042cf2942ef30,24,45),(0x28270777c90c5670f3b0,24,49),(0x2da078b4808e4c1ece8,25,47),(0x35899c6ec6b7d42b0378,25,52),(0x1f74f6233b834ded580,25,56),(0xaa57e0beafcc4e9b70,25,58),(0x9bbdf436343a0424378,25,59),(0xa4bf4737feeba29de20,26,48),(0x3c8b81e44c92c79176c8,26,49),(0xe889654524801aca68,26,52),(0x555ab5b07cfd516df038,26,59),(0x33925264b75b0f2f8c0,27,45),(0x2e401e9f79348678bdf0,27,59),(0x56ae763b99669f13d20,29,32),(0xca26341e8475e60ca20,29,46),(0x24250070ec4c83834ca,30,43),(0x63e88aaa3a5371b79a0,30,45),(0x28014c4aa9960a342830,30,49),(0x527211de8ef047c7710,30,58),(0x990cd9f48496605f6,31,43),(0xa5e61e42a4c9a78cf70,31,45),(0x1a28970a7887ae81e8a8,32,45),(0x17ee4ad3bd2b3a69a9f0,32,47),(0xb6096b1ad7070b71f50,32,49),(0x42073a8bea01984a1af8,32,59),(0x4429610dc775432a65c8,33,49),(0x1d44d80eeaa1010e73a8,33,59),(0x8f8cc4b37f566cd9dd80,35,47),(0x3461b5829b78e9d66b88,35,52),(0xc754471b52b2cef47138,35,57),(0x1abc73b5607a74be6e380,35,58),(0x28d303639e09c70aba,38,43),(0xc0e1a80c7c614d5834,38,47),(0xe0c22041939af9e394,38,52),(0x33218c820b4bdd3d9df6,39,39),(0x8ad0de72d00276c47020,39,44),(0xd6b84d370c6f02065cc,39,45),(0x45cb9732ab92b60de2f4,39,54),(0x1d49c3a4557a11c31,40,43),(0x1cbc9afd9ac64be08f,41,43),(0x137df5536a4cc3b157c,42,49),(0x4a7b580719798300f9,43,43),(0x10f842dfa45e65fe112,43,47),(0x5181ba4b0e3ef5d9ec0,43,52),(0xaee6668c0d655fed35,43,57),(0xd04389f6f08e2e07c8c,44,45),(0x6234d0756879129ba368,44,52),(0x17f1299355a701cefacc,44,54),(0x36fc9fa6ad575ec62924,45,45),(0x29b9832493221a073f8c,46,46),(0x6deb718da71049be858,47,47),(0x67d0c718b50b2e8f690,49,56),(0x86fb4c5a7f60946f36bc,50,59),(0x4c7f15e1ad797899e50,52,52),(0x19fa949d4423c7df710c,52,55),(0x69bf378d6121fc029b4,55,56),(0x35fcc50d5c9fbdd70b7c,55,58),(0xfd9b4fc1f8b548aaef0,55,59),(0x11eda376396c8ae582a8,56,56),(0x205b522c4b4e8e68d644,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3485 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3485

namespace W113Vega13.C08.N3486
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3486
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3486.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x112165c27185764af85c,0x1001100111200,[.raw 2 0x1f5f57f 19 0x539053405310a30021d0418040e0f0f013202]⟩,⟨2,0x1fabb8e55e89c8d1c8a4,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x1380201320209020306]⟩,⟨2,0x894c1164de2e3526220e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020132020904]⟩,⟨2,0x1240a1f360644b9da54a,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13002013502]⟩,⟨2,0xcb8b48ce50bea8a9c4e,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x799af8886ec132eba322,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020136020304]⟩,⟨2,0x151a6f835990fa684bfa,0x121001011011,[.raw 2 0x377dd75 8 0x12e020304013602]⟩,⟨2,0x10a3adc0fe893361a432,0x1001011210001,[.raw 2 0x1f75dfd 34 0x643964374b3632353232322f192d022b022832191e17140e02ac1901340132013106]⟩,⟨2,0xce0ba71a3991318856e,0x10110201110,[.raw 2 0x3dd7f57 12 0x12702013901380135020b08]⟩,⟨2,0x1ff839723d4cba7156ba,0x1001010121100,[.raw 2 0x1f7775f 10 0x137020304012e022404]⟩,⟨2,0x4d301f31abc59dd3e72c,0x1001001210001,[.raw 2 0x1f7ddfd 12 0x13901380135060127020b04]⟩,⟨2,0xf3b3b39c1c05b92e7dc,0x1020110100100,[.raw 2 0x1fd77df 8 0x13602012e020304]⟩,⟨2,0x9c957ca190c399df6de,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x180bc2ac6a65e41373ac,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020133020304]⟩,⟨2,0x7ddf886b9ed207fe894,0x101201011001,[.raw 2 0x377dd7d 12 0x12d02030401360134013206]⟩,⟨2,0xf2be7ed1b2c21a5f820,0x110011000211,[.raw 2 0x35f5ff5 19 0x132020539053405310a30021d0418040e0f0f]⟩,⟨2,0x22d4c1245c3669b2c374,0x110110201110,[.raw 2 0x35d7f57 12 0x127020b0401390138013506]⟩,⟨2,0x65419380dadfa813890,0x110100201100,[.raw 2 0x35dff5f 26 0x13102012901260a210a1e141a40190a170a150a130a0d01d215]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3486.length) := [(0x1e1d5b6da51541737d6cc,3,13),(0x38d9c818e28529fa73e4,3,14),(0x204e1c20112caa413330,3,18),(0x424bcdf9839038ce6974,3,43),(0x343e5bb4cee8d0b0497a,12,43),(0x71e28cc2571b7189bce,13,43),(0xb490867d2be51141eca2,13,47),(0x2680afcf76f43061b8d8,13,49),(0x8e8b0d8aa21a6450fb7c,14,14),(0x387cb93805ca105a255c,14,22),(0x3322ba2da077725c3688,14,25),(0x134259601867844a5940,14,26),(0x487ff15320b75a41638,14,43),(0x775f913111d7a96eece6,14,47),(0x1353ac1f9dae950a472d4,14,57),(0x677a706f00b9a89b76ec,15,47),(0x4c6653f4221fd0c7a8c0,16,16),(0x40d02572084c35f5ceae,16,47),(0x135b8bd6bc4252e7b0f4,16,49),(0x136132bbd1e8c03f4c96,17,45),(0x9495f74f59286f0c4876,17,47),(0x50fb74cbebbcfa3a2264,17,57),(0x40b6144df1b6424df8d0,18,48),(0x640afc304c3e69dd720c,18,50),(0x4419f843ffb32d515bce,18,55),(0x196d7b9d43c9f4833a14,20,25),(0xc4ee1150164e1840d30,20,50),(0x6fee3555e947819f2266,23,50),(0x1a4a6767886e4b810496a,23,57),(0x12ae02152e787bfc2110,24,49),(0x34ac8af15657e73a0014,24,56),(0x21440c22e90e719f3e34,24,57),(0x7d0a9b369de0e66d1f1e,25,45),(0x262a7ac3368667640dea,25,56),(0x2bed7059cc89762484ac,25,57),(0x191d863098c6de3c0a0c,26,47),(0x27be3be451fe22aeb85c,26,48),(0x3c91efa9127a695a938c,26,52),(0x14aa9791b9950dcf4984,26,56),(0x927121eb57fefd30ddb4,27,45),(0x424cd037a04e57580a2a,27,52),(0x4cc3d4d4753e8f508da2,27,57),(0x1ced7190ce1484d478bc,28,52),(0x23c5bf919ab319eb6398,29,29),(0x3fb06848518b1dcf6da,29,39),(0xb2248255f0edf13582fa,29,45),(0x91c3120c10bacf0be556,29,57),(0x2ea7775f220c1d23dad2,30,49),(0x6a411f25bff5c7814c74,31,49),(0x8e4115e24dfdaec9552e,33,45),(0x78bd407ca29e43ec7486,33,49),(0x3de7238b393e01985336,33,57),(0x14d1ae48317b7a804829,39,39),(0x23f261c6b272627d3f,40,46),(0x4683564321d2ad0aafa,40,56),(0x641d5f7091c6124684,41,52),(0x11ce280cb8f78d5fa3aa,42,50),(0xc8ceb970515f0cff01,42,55),(0x303c29cb7e7c465a6bc,42,56),(0x10df67340df856ed12d,43,43),(0x673ffce24ccfcb68277,43,45),(0x278b0d63e9c740946384,43,47),(0x16d5eab1110b5baa9de9,43,49),(0x5f7495ee68d1ab3de48,43,52),(0x1014a537fb9a73142993,43,53),(0x1b25db9138a90ac5b916,43,55),(0x1163578526ca26207de0f,44,52),(0xb03db80664cb3f69dda6,45,55),(0x38d090484e5c3fe972d7,45,56),(0x1f8a57dd87ee78680e30e,46,52),(0x14d0849391cca0e86cfe,47,47),(0xebfb6e280bc76ff5f0ad,47,49),(0x14517f186201aa2591a48,52,55),(0x102a9dbfeb05072755e40,56,57)]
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
theorem conclusion : AffineWireTree.Solves t3486 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3486

namespace W113Vega13.C08.N3490
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3490
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3490.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x46fbcb53efe00fd27bcffa,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13002013502]⟩,⟨2,0x139f8c91094d4fc14330c2,0x1000200111100,[.raw 2 0x1fff55f 10 0x130020135012d012706]⟩,⟨2,0x9742387fa7fc34b29f34,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x493c02c2fcc551f5ec4786,0x121001010011,[.raw 2 0x377ddf5 10 0x12e0201380136013006]⟩,⟨2,0x1222b4561d6967ab4949f8,0x102101010001,[.raw 2 0x37dddfd 10 0x12d0201380133013006]⟩,⟨2,0xc47a3e8f4004e55188116,0x1001010210001,[.raw 2 0x1f77dfd 12 0x13b02070401310206020106]⟩,⟨2,0xbee0052264fd677d30436,0x1001011210001,[.raw 2 0x1f75dfd 34 0x1963b643864374b366432322f192d022b02263219321701c80602de190131020104]⟩,⟨2,0x29f1876f404386bfc9dd40,0x1001000110002,[.raw 2 0x1f7f5ff 29 0x13b02022a0129022801261e2101841f0a1e1e1a0a140a110a0d02ca17]⟩,⟨2,0x51fc35d2efc8795471a1ba,0x1001000210001,[.raw 2 0x1f7fdfd 27 0x13b02022a0129022801261e21018e1e1e1a0a140a110a0d02ca15]⟩,⟨2,0x2864cfe902a4125b86c09a,0x1101001010012,[.raw 2 0x177ddf7 27 0x13902233b143814361931012b1427101f0818021702151e062d17]⟩,⟨2,0x876968de3f0a02be66606,0x1001010120100,[.raw 2 0x1f777df 12 0x1370201380130012e022408]⟩,⟨2,0x194e1096e45af8f9354ea0,0x1001010121100,[.raw 2 0x1f7775f 12 0x1380137013006012e022404]⟩,⟨2,0x23153725b70b25d614f02,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013102]⟩,⟨2,0x1a1870a56a0535fd9e530,0x1020100110100,[.raw 2 0x1fdf5df 10 0x1360130012e06013802]⟩,⟨2,0x2f909cffc122e511c012a,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013902]⟩,⟨2,0x7133669e5b5a126def180,0x100101210001,[.raw 2 0x37dddfd 30 0x2c53b64327d2f01e12d062b012a01c824018c1e02de1101380133013006]⟩,⟨2,0x169cbabcfe87bab01ffede,0x110011000211,[.raw 2 0x35f5ff5 8 0x132020130020904]⟩,⟨2,0x228011515f47f12b47cfa2,0x110011001211,[.raw 2 0x35f5f75 14 0x138013201300601330130012d06]⟩,⟨2,0x8ec3d287ea6f34ecb2dd6,0x110011000112,[.raw 2 0x35f5fd7 25 0x132024b3b193819343230192d012b0128141f14140a126415]⟩,⟨2,0xecd3c4788e7c822832164,0x210100101100,[.raw 2 0x3ddf75f 8 0x131020139020704]⟩,⟨2,0xd9ef7ed1417caaa3d3a88,0x1020110101100,[.raw 2 0x1fd775f 10 0x1380136013006012e02]⟩,⟨2,0x9d408002243b7f2ada066,0x2110100100100,[.raw 2 0x35df7df 10 0x1390136013106013a02]⟩,⟨2,0xcd639d69e3fe4c12a0d2e,0x10110101102,[.raw 2 0x3dd775f 27 0x233b143814361931012b1427101f0818021702151e062d17013902]⟩,⟨2,0x5a110c3eaedbb04d52e0c,0x1012010100110,[.raw 2 0x1df77d7 10 0x1330201380130012d06]⟩,⟨2,0xca57c23de5c89fefd5196,0x1110011000112,[.raw 2 0x15f5fd7 16 0x132020c04013b01380130012d01270a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3490.length) := [(0xada5c4a3e38cab90b925e,3,41),(0x3829adc347791c8d2050b6,3,43),(0x322e30a2dff14efd621a,6,42),(0xead0ffe72cbb9691ceaa0,13,13),(0xcbc300f24a3b2b161ba28,13,14),(0x960b192fd979b85f41eec,13,22),(0x143fecfa29e3b0967253a0,13,56),(0x319c5746c7af1c1de2f682,13,58),(0x187c7ce70bdb79db4ce64c,14,14),(0xb6ff43c2020532112c1a8,14,35),(0xbd5fe3972d1ee44a2f946,14,47),(0x4c79350ee40bef12c66d26,14,50),(0xdc950bcdd5583048afdce,14,58),(0x32d172d6c531ce84017934,15,48),(0x77c0cad7341543e769c216,15,49),(0x3e4eeee96bb29b56c121e8,16,47),(0x66bfeb22d49cc4d011807e,16,48),(0x3789b393ee71b766c43804,17,57),(0x16e4aac400a2b72cdd0f68,20,20),(0x6f7d3db08734b7deba90,20,25),(0x337a82a06ad1344aa2b9b8,21,51),(0x45afaf64cf8d2c9e32ece6,21,56),(0x4d0398537c10526ef7d26,22,54),(0x68c9d7deae3fb641c80590,22,58),(0xc9694c88a4d457ac62cac,23,55),(0x2d0683dfa5f6a7f401f46c,24,24),(0xa9123d68ca8798f8193d0,24,29),(0x111eb0b0efe550efd0caea,24,39),(0x28b3aa94a298ff6bdaf0a,24,43),(0x9c1ba2c6dafa4213e3e332,25,44),(0x13d72aed90c7b7b4e4c90c,25,45),(0x2ef650e040bb76725e6a7e,25,51),(0x554b5f7b6f4ce6cce68fa8,26,59),(0x448d2a9f5bd54cdbd6578c,27,39),(0x1b0ad013fe1fa0f5f3d334,28,58),(0x3699a784ea85ec1a8b8a1c,29,29),(0x6b8ee4490442975942504,29,32),(0xbff3b39921bce8c185762a,29,44),(0x2166a665911454d9949ab4,29,58),(0x5038eff64cb2697838890,32,38),(0x4b437547846f19f810faa8,32,45),(0x41d8b844c1ce2c6c4da6c6,32,47),(0x133b9c83ed01c6088e971c,32,53),(0x1a6266db27769be820c322,33,49),(0x1a80fee1a6e75725042442,33,56),(0x2268c527bd794900b2b39c,33,57),(0xb8d67745464d24818bed6,38,39),(0x382ab93bb28b9744849e2,38,46),(0x515606d6acade165152b8,38,52),(0x103e433466d9f030a4515b,38,56),(0xb628f5c28d0b1751c1668,38,59),(0xbf9405fe9ebaf8b636c1b,40,48),(0xa5724f90d8656b7297540,40,50),(0x939b850267fdff8d43be4,40,58),(0x6dee711df9d1bce10ce90,41,49),(0xe6298fc5d2c2480ed588,41,56),(0xe78f62a132f5e255f9e30,41,59),(0xc8e8b71ce7047724497c5,42,48),(0x81d4bae434dd46ea50bca,42,51),(0xa7d61270e8b19f2d9ecc,43,43),(0x14569d7ed0f589dd1364a6,43,45),(0x690f3e370014b4cf834ce,43,48),(0x1195066864c018d43ba07,43,49),(0x2f91b5df7c77e83e029dc6,43,53),(0xb72fac65aae5dbf6a9806,43,54),(0xe7a795b5fe38d8ab83171,43,59),(0x973a58619f9e144d59f99,46,47)]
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
theorem conclusion : AffineWireTree.Solves t3490 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3490

namespace W113Vega13.C08.N3492
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3492
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3492.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x866432bab25ad814831a5e,0x1101001010021,[.raw 2 0x177ddfd 6 0x13902012702]⟩,⟨2,0x3d80b2bbace1d9ad80d012,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013202]⟩,⟨2,0xda45b079387e4315ee419e,0x120101010001,[.raw 2 0x37dddfd 15 0x193c012b012a190701380133013006]⟩,⟨2,0x57dbe06eafcbae66983dc6,0x101201010001,[.raw 2 0x377ddfd 25 0x12d02053c053a053305300527142402160215021404101915]⟩,⟨2,0x3f888e2f3d16845e852c06,0x102101010001,[.raw 2 0x37dddfd 10 0x12d0201380133013006]⟩,⟨2,0x1cf74b3a30c6d133475c9e,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x152fcd47f82d09f549cdd8,0x101101020001,[.raw 2 0x375dffd 27 0x12d02643c053a413328322830012b0220181a1019081612105517]⟩,⟨2,0x319ed3740f599a536bdf8c,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x139020131020704]⟩,⟨2,0x22b2c24bce03c0cdcb7ff8,0x1000200111100,[.raw 2 0x1fff55f 10 0x130020135012d012706]⟩,⟨2,0x42cfd64b50330aa93b52d4,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13002013502]⟩,⟨2,0x6eccb1a4708d7f4b959c,0x1200100110100,[.raw 2 0x1fdf5df 12 0x13901370131022408013802]⟩,⟨2,0x43528db5645465b87c86de,0x1001100111020,[.raw 2 0x1f5f57f 6 0x13402013202]⟩,⟨2,0x9f8e843e790949982062f0,0x110011000211,[.raw 2 0x35f5ff5 8 0x132020130020904]⟩,⟨2,0x3e87672ed72980555e254a,0x120011000111,[.raw 2 0x37f5fd5 21 0x13202053c0139013703360334032d022302160411]⟩,⟨2,0x36fbe32ce1cd86d4913f14,0x120101011000,[.raw 2 0x37ddd7f 24 0x13c0203c233122b172a052905263221321a01e616088111]⟩,⟨2,0x56d18c54468ee4ad8481c,0x110101021000,[.raw 2 0x35ddf7f 28 0x13c0264371933032b032a14210a1d0a1b3c1a14190a13141001e117]⟩,⟨2,0x39e4d6c0dd9e125f7ed3b4,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013902]⟩,⟨2,0x3d327ea42602b7a750ce76,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x2e2a0dcd1dce4310de318c,0x110100201100,[.raw 2 0x35dff5f 23 0x1310201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x1e80b240dead5cd60277ee,0x110100201110,[.raw 2 0x35dff57 14 0x131020104013a0136012d022308]⟩,⟨2,0xec04407193befbc4bf94a,0x1001010120110,[.raw 2 0x1f777d7 25 0x13702010403c23c0c2b062a01280a213c1f3c163c1203db11]⟩,⟨2,0xac2a4f3af4e8c43d630b6,0x1001010120111,[.raw 2 0x1f777d5 28 0x64371933032b032a14210a1d0a1b3c1a14190a13141001e117013c02]⟩,⟨2,0x26f4512201c016d8b4657e,0x1001010121110,[.raw 2 0x1f77757 17 0x13801370130020108193c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3492.length) := [(0x75b9512adc2dd3d96d288,13,31),(0xf4c9ebea730f89f17b5348,14,14),(0x276d67af7adbd1198467f4,14,22),(0x1fad0305a28f8e1b63895c,14,43),(0xba707206eeb5a497224e88,15,49),(0x12963178183d8d72815360,16,16),(0x34bcc7e6c3223b3f50b89c,16,31),(0xbdf4fc71e92868d55c716,16,43),(0xe3ec3d9ec94843b15aa218,16,57),(0x59be894d682852273f3a06,17,49),(0x398da9d98f28ea539cfdc,17,57),(0x2b0dac3229eef69941bdd84,18,35),(0xd4c2d7c33be7c30f8db3a,18,43),(0xb991ff61872f92cadbf54,18,44),(0x5228d902fbbbb84abe6034,19,57),(0x98f1c16e3c4ae05f6f37f0,20,20),(0x9380c5b91fb88cbfa4666,20,60),(0x25a079f264253b03bdf5bf6,21,56),(0x72fdd72d1122bd88e43d9e,22,54),(0xa298f6035b5aab4d3d958,23,25),(0xbfcbfee8f1450af72150,23,43),(0x1175f695f67e967d3a8ef68,23,55),(0x41bf59db7bff0eafcb84cc,23,56),(0x17b87d6208efac8f758af4,24,43),(0xdd7e6301b21ee025de976,24,45),(0x1f8e4e45a05892ab928bbe,24,52),(0x32025e741854f90391a06c,25,25),(0x1092fd6e5259cb53b427108,25,27),(0x1e88b9df5f5a5d69f68802,25,42),(0x1818f690db0eb7f689d6acc,26,47),(0x21b897fa6d427105b1ba4c0,29,45),(0xd167e75bd6d61a63fe48fc,30,31),(0x28af11abb0dde7c7004dd0,30,47),(0x297bcb97da929f1a385390,30,49),(0x21357754d1e6bf08d71994,31,32),(0xbf7184caba3d690d9b868,31,35),(0x4be195b452513e1f61ea8,31,41),(0x2a54d0499ae3476a746c7ae,31,49),(0x190be9ee9d390e856b13ba,31,60),(0x72ccadfba760119fa622f4,32,45),(0x6ee64b60c8943b05ed5b22,33,47),(0x14af3fd5c2ea8faf7b27614,33,57),(0x12efe22be0ce7a41426e592,33,60),(0x2bd29b43e10a774f11cac6,35,40),(0x31b1da0a93b9ed98c0a594,35,42),(0x2c99ea35731645c5e85f5b,38,45),(0x3a7a98e7f2629a18f10945,38,48),(0x1d0496e132997905917024,38,49),(0x32d7723875a8459fa5e36e,38,52),(0x102870f3ecc1a1d6478a83,38,60),(0xd255e140f2adc1d62d626,40,50),(0x19fd742876d07cd199afa4,40,56),(0x18e4f997b0669db02ed170,40,58),(0x3139db9aff6dafd060f869,40,60),(0xe28d67721b49719d091b0,41,45),(0x5179ffec84bdb38562f29a,41,48),(0x2934d99a15d947753fb65a,41,60),(0x4d6a769fb030d82c827905,42,49),(0x82cb14ab351cfd1113ddf,42,50),(0x1c07f4a95bbf7d7011ccac,42,55),(0x3c707ac63a24de6b5f6de7,42,60),(0x32e468141be94bbda794e,43,43),(0x346f140841798d4c61eb4,43,45),(0x401583041b0318c5c23e30,43,47),(0xe553c506665d3c630c644,43,49),(0x658cb8d683f3f35a278d9,43,50),(0xb299569cec5f70e139386,43,55),(0x4d4e786f2743ee6167f02d,43,56),(0x485d7c78023d79d6a22ced,44,44)]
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
theorem conclusion : AffineWireTree.Solves t3492 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3492

namespace W113Vega13.C08.N3495
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3495
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3495.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x17d978130d774f5126d1a386,0x120101010001,[.raw 2 0x37dddfd 18 0x13e013a01360131012d0a013a0133013106]⟩,⟨2,0x6cc0ea5ef551183aa2df1e4,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013202]⟩,⟨2,0x955a7122f29cf868b2f72ac,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13002013502]⟩,⟨2,0x3ea9fab0b62f2c64a9c58e2,0x1200100110100,[.raw 2 0x1fdf5df 12 0x13901370131022408013802]⟩,⟨2,0x110afdf7527c55e6d608166c,0x110011000211,[.raw 2 0x35f5ff5 8 0x132020130020904]⟩,⟨2,0x1d4c336f12690cb0350b350,0x110011001211,[.raw 2 0x35f5f75 14 0x13a013201310601330130012d06]⟩,⟨2,0x2263b94232279ee6c2c6c28,0x102101010001,[.raw 2 0x37dddfd 10 0x12d02013a0133013106]⟩,⟨2,0x6669e8dbd9375d123229c7e,0x101201010001,[.raw 2 0x377ddfd 27 0x12d020a3e053a0a360a30052f0527041f02190216081404102317]⟩,⟨2,0x166932bc4adf692cfee455c,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x70573319e58f12be5211fa6,0x110101011002,[.raw 2 0x35ddd7f 14 0x13e023a01360231012d0a013c02]⟩,⟨2,0x1bf201130c2e946a577786e,0x121001010011,[.raw 2 0x377ddf5 10 0x12e02013a0136013106]⟩,⟨2,0xb663c860df1bcccbc3f6352,0x1101001010021,[.raw 2 0x177ddfd 6 0x13902012702]⟩,⟨2,0x8dd32076669cf7978f9ec90,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x139020131020704]⟩,⟨2,0x10967d8b8c98ad974a74360,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x3f4a7b13457aa46f2a9a25c,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013902]⟩,⟨2,0x5268accfccfad97b4946526,0x1020110101100,[.raw 2 0x1fd775f 10 0x13a0136013106012e02]⟩,⟨2,0x1cacdf651082d9db68cb4d0,0x1001010121110,[.raw 2 0x1f77757 22 0x13a01370134013201310a013e013a01360131012d0a]⟩,⟨2,0x2340981f2615ccc5d2eb30,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013902]⟩,⟨2,0x26e9565fdf6b9be662e240,0x2110100100100,[.raw 2 0x35df7df 10 0x1390136013106013a02]⟩,⟨2,0x43d2f5f2ff47abad02f66d4,0x110100201110,[.raw 2 0x35dff57 16 0x1340132013106013a0136012d022308]⟩,⟨2,0x5f57b1b807c70651889da06,0x110011000121,[.raw 2 0x35f5fdd 6 0x13202013402]⟩,⟨2,0x44dd6f1a1f4f3987b728914,0x1010010200111,[.raw 2 0x1df7fd5 14 0x13e013c013a013601310a012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3495.length) := [(0x103c09de011df188849faa28,13,48),(0xdaa5706ae28a097234c5698,14,22),(0x711320b1b67725925d467c8,15,49),(0x91b5e3270bea99932ec3cf0,16,31),(0xccadd8df77e000139debb0,16,43),(0x4e0525ea382984076e0861a,16,47),(0x33d1419bbb22968c050f3ac4,16,48),(0x1d84ea5dffb1ab03d29e8320,16,49),(0x882f64bb472cddbf51fd518,16,57),(0x98cfb2eeb4018a7012ac34c,17,49),(0x104af633183ecc44d8ade610,17,62),(0xabe92d680a74845693a28c4,18,62),(0x4888eb4853f1661088ae6ca,20,54),(0x209e3ba540d8e804d31123e8,21,56),(0x9919d2f5d714e6d2a46fc1e,22,55),(0x11978c3f5403b8d7bad7138,23,25),(0xee670b08b5f0cfedcaf166,23,44),(0x1cfa7fba55e78e3e8f8e98d4,23,55),(0x2af2c97fb8d3d7e39534493e,24,45),(0xb8ced1ea981f523d640897c,24,52),(0x57e6c1cb8c9233894f7ce74,25,30),(0x59ef72e076816adc029a78,25,42),(0xb42b2e98ad32c4b62821050,25,45),(0x11614ec73116328d1cc91890,25,49),(0x19b9ac87a1e06efceb0006e6,26,47),(0x11d85d1d5c4d63e2db5cfca8,27,54),(0x3b82fc23ee1f8d80bab79d0,28,47),(0x2e49e9b9e973b3ab9de58d94,29,45),(0xd2cc4f8612a07a3f0b6b20a,29,52),(0x1026c2f712aecea9b44bd24e,29,58),(0x196e9cfb99c9d512c29e4e08,29,61),(0x100fb3c79df7e74d62157aa8,30,31),(0x124cd8437d3e1e5c5a570bec,30,47),(0x3f89dfca11cabe97bac7848,30,49),(0x9a51431193072da716c2248,30,56),(0x182d071e8e72935c91c50c64,31,35),(0x4b03ed81a80cb249a3a7ff0,31,50),(0x675039882a46e47aa667f9e,31,56),(0x255e949da7f2c675907ab4c2,31,62),(0x3fdb116dd5257f2718ae5184,32,45),(0x177d3e62b9feae2af118b01a,32,47),(0x17c25fa5d7e05dc81d302462,33,49),(0x18f83f4b029a4a2f745645d4,33,56),(0x8f605cf9528e41490bf8810,33,62),(0xec23e688773d8bdab48f1de,35,42),(0x3715687680ce19440a03390,36,38),(0x559322f042b0ca9e3ead7a,36,41),(0x15bafd7a6fcdc70fee18b8c,38,45),(0x2e07b200a6c93f80c236044,38,48),(0x1a026cbd8f36e016f4aac01,38,49),(0x1c55add374b2df418728925,38,52),(0xa67b0105d0310ee5a24bd,39,40),(0xa4c53000ed73971604fc6e,40,54),(0x4f0154ccc6d49b02377f48b,40,56),(0x1c96182acc7675c1962141b,40,58),(0x40057b0c057dc4dfbd6cc71,40,62),(0x4ca52cd7b51629abab3d828,41,48),(0x5183e95cf7a1da1e121017,41,58),(0x19b9ee9dff168b8be6c055d,42,58),(0x27b77f8b1f29bf73984a3fa,42,61),(0x51bb7bd7d962fe7ffa10381,42,62),(0x610412012975dfd7f1e204,43,43),(0x8edb81927ce78d0e28a932a,43,47),(0x44fcc809b5f996a5ec228fd,43,50),(0x33d50ea1816b54abb8b8c0a,43,53),(0x379bce49bb726979a215ecf,43,55),(0x58e75604886cef989dc75b9,43,56),(0x4ac6adc33ef7e8cefe0e5,43,57),(0xba3078b5968aae7426730f9,54,54),(0x781a3d758d3d8e5182f3bf2a,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3495 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3495

namespace W113Vega13.C08.N3497
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3497
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3497.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x332b0cb,0x1000100121100,[.raw 2 0x1fdf75f 33 0x1300204a638048d37192e172b0129022601e61e01dc1d0a1b141a01e60d08fe17]⟩,⟨2,0x28a49aa,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x3e76b6c,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13e0130012e06013202]⟩,⟨2,0x5eb6f1c,0x1101001010021,[.raw 2 0x177ddfd 6 0x13902012702]⟩,⟨2,0x7aef436,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x139020131020704]⟩,⟨2,0x108856c,0x102101010001,[.raw 2 0x37dddfd 10 0x12d0201380133013006]⟩,⟨2,0x4e78121,0x100101211001,[.raw 2 0x37ddd7d 25 0xf3828310f30142f0f2d052c012b0a1f101902122d15013302]⟩,⟨2,0x52cace7,0x110101011200,[.raw 2 0x35ddd7f 6 0x13f02013c02]⟩,⟨2,0x4c267e7,0x2010110101100,[.raw 2 0x3dd775f 10 0x1380136013006013902]⟩,⟨2,0x209a212,0x1020110101100,[.raw 2 0x1fd775f 10 0x1380136013006012e02]⟩,⟨2,0x3321ccf,0x1001010121100,[.raw 2 0x1f7775f 12 0x1380137013006012e022404]⟩,⟨2,0x9771549,0x110011000211,[.raw 2 0x35f5ff5 10 0x13202013e0130012e06]⟩,⟨2,0xa5fc58,0x1001011210001,[.raw 2 0x1f75dfd 16 0x13a0136012d02230801340132013106]⟩,⟨2,0x428051a,0x110100201110,[.raw 2 0x35dff57 16 0x1340132013106013a0136012d022308]⟩,⟨2,0xf7c87c,0x1001010100211,[.raw 2 0x1f777f5 6 0x13c02013f02]⟩,⟨2,0x44759,0x1012010101110,[.raw 2 0x1df7757 10 0x1380133013006012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3497.length) := [(0x7a116,0,0),(0xf3e8b,0,1),(0xf3e96,0,2),(0xf3de6,0,3),(0xf3cfe,0,4),(0xf3e1c,0,5),(0xf3fa6,0,6),(0xf3cc9,0,7),(0xf3d24,0,8),(0xf3869,0,9),(0xf3936,0,10),(0xf40da,0,11),(0xf3f07,0,12),(0x7a00f,1,1),(0xf43dd,1,2),(0xf3e1d,1,3),(0xf390d,1,4),(0xf3c17,1,5),(0xf3f87,1,6),(0xf3c58,1,7),(0xf3b19,1,8),(0xf3adc,1,9),(0xf3ce3,1,10),(0xf4061,1,11),(0xf4186,1,12),(0x7a13d,2,2),(0xf3e38,2,3),(0xf39bc,2,4),(0xf3a76,2,5),(0xf3e86,2,6),(0xf3b91,2,7),(0xf3ce2,2,8),(0xf37c7,2,9),(0xf3c04,2,10),(0xf4240,2,11),(0xf422b,2,12),(0x79eaf,3,3),(0xf3dd6,3,4),(0xf3d1c,3,5),(0xf3e0c,3,6),(0xf3d35,3,7),(0xf3d54,3,8),(0xf3d1f,3,9),(0xf3d74,3,10),(0xf3de0,3,11),(0xf3d81,3,12),(0x7a111,4,4),(0xf3d14,4,5),(0xf3aa2,4,6),(0xf3dcb,4,7),(0xf3e24,4,8),(0xf4265,4,9),(0xf4230,4,10),(0xf3aa8,4,11),(0xf3d7f,4,12),(0x7a1c5,5,5),(0xf400c,5,6),(0xf40fb,5,7),(0xf3f51,5,8),(0xf3dde,5,9),(0xf385e,5,10),(0xf3c9a,5,11),(0xf37bb,5,12),(0x79d21,6,6),(0xf4001,6,7),(0xf3c6e,6,8),(0xf3cf1,6,9),(0xf3a54,6,10),(0xf3de4,6,11),(0xf3d73,6,12),(0x5bd567e,6,31),(0xf48d28e8,6,36),(0x131a1e,6,43),(0x53bd4bc3,6,50),(0x486db53,6,57),(0x3211afc3,6,61),(0x7a028,7,7),(0xf3e6d,7,8),(0xf3cec,7,9),(0xf3a67,7,10),(0xf3def,7,11),(0xf3a04,7,12),(0x79e98,8,8),(0xf4214,8,9),(0xf3ef6,8,10),(0xf3ab6,8,11),(0xf3bb9,8,12),(0x7a2cb,9,9),(0xf4415,9,10),(0xf384d,9,11),(0xf397a,9,12),(0x7a3d9,10,10),(0xf3a1c,10,11),(0xf3f5d,10,12),(0x7a049,11,11),(0xf405d,11,12),(0x7a15d,12,12),(0x233a96e7,13,48),(0x39ce198,13,56),(0x1a3f838d,13,58),(0x186c273,14,43),(0x5c37033,14,52),(0x131976b8,15,49),(0x43ad8d2,15,56),(0x1244522,16,48),(0xd637104,16,49),(0xb07dbf3,16,56),(0x403f9a6,21,56),(0x3d4d04d,22,56),(0xa4f2abc,25,45),(0x1d64519b,25,49),(0x121172d1,25,56),(0x25288f,29,45),(0x1681781,31,43),(0xa58307d,32,45),(0x2ca71b2,32,56),(0x126dc1be,33,49),(0x1c7d0b1c,33,56),(0x1dab84bf,35,36),(0xd6d233,35,43),(0xef2b6df,35,47),(0x130ad492,35,53),(0x30292b92,35,57),(0x418136d,36,49),(0x472a9f9b,36,50),(0x1395c918,39,47),(0x130bef,40,43),(0x26f2d7,43,43),(0x4f9490d,43,47),(0xc667ef,43,48),(0x11edd4c,43,49),(0x132ffc7,43,50),(0x30cbbc7,43,62),(0xb329ef,43,63),(0x68d3f49,44,45),(0x3883eab2,45,46),(0x3c04d0f8,45,47),(0x116ab730,45,52),(0xd726578,45,63),(0x1a1b951a,46,47),(0x1c4c63e3,47,48),(0x73fee938,47,49),(0x1d1628f4,47,50),(0x5dcdb565,47,58),(0x308a68,47,63),(0x468ae72a,48,49),(0x5872dca7,48,52),(0x66944a3d,48,55),(0x105c1bf7,48,59),(0xc4137e6,48,61),(0xf75a18d,49,50),(0x5f02fb4d,49,59),(0x179aa5f9,49,61),(0xcda21dc,52,54),(0x11119d94,52,58),(0x5c0e50c,52,63),(0x9f86a57,54,58),(0x332e796f,55,58),(0x1c74494a,57,57),(0x192e4628,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xbcf2a,![24,14,11,0,-24,21,11,2,-1,-19,-40,10,-7]),(0xa2a23,![16,1,22,1,-17,1,-40,-6,-30,22,3,1,22]),(0xd5a59,![1,-40,12,-1,-3,15,20,16,-18,13,-1,-13,-11]),(0x77612,![18,31,35,2,-12,-33,-7,-20,-18,-37,-2,27,40]),(0x5ddb2,![7,-10,2,1,-11,22,18,31,-11,-33,-40,17,-11]),(0x154924,![12,6,2,8,-14,6,-40,21,-5,4,-3,-15,5])]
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
theorem conclusion : AffineWireTree.Solves t3497 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3497

namespace W113Vega13.C08.N3498
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3498
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3498.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0xa5866a09e699e74eedac50,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13002013502]⟩,⟨2,0x293a7275e72d6e6de3b9bc,0x1000200111100,[.raw 2 0x1fff55f 28 0x1300201af3f01af3d7d387d2d03290728321f461d321b321404a615]⟩,⟨2,0xb2a2c95a059632019c58e,0x1000100121100,[.raw 2 0x1fdf75f 33 0x1300204a638048d37192e172b0129022601e61e01dc1d0a1b141a01e60d08fe17]⟩,⟨2,0x53c7987f5e1e61c9f1263a,0x1000100211100,[.raw 2 0x1fdfd5f 23 0x13002373f05381932142e01260420081e021d081c3213]⟩,⟨2,0x3ab3d407b9c985715d0eaa,0x1101001010021,[.raw 2 0x177ddfd 6 0x13902012702]⟩,⟨2,0x59ed1ad7669aec1b4db38,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x139020131020704]⟩,⟨2,0x760b078853e224d43770c2,0x121001010011,[.raw 2 0x377ddf5 10 0x12e0201380136013006]⟩,⟨2,0x179c23fb11db2135e3f38a,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x5a2f83fb3e5e1bea102574,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013e02]⟩,⟨2,0x16920f828bdda4a74c0d52,0x1020100110100,[.raw 2 0x1fdf5df 10 0x1360130012e06013802]⟩,⟨2,0x1146387199171724c69ca,0x102101010001,[.raw 2 0x37dddfd 10 0x12d0201380133013006]⟩,⟨2,0x196f2aec19da6dbeaf520c,0x1001010120100,[.raw 2 0x1f777df 12 0x1370201380130012e022408]⟩,⟨2,0xcf7c6df3c1583d9affb78,0x1001010121100,[.raw 2 0x1f7775f 12 0x1380137013006012e022404]⟩,⟨2,0xbf5eb02a4ebc061988ab8,0x1020110101100,[.raw 2 0x1fd775f 10 0x1380136013006012e02]⟩,⟨2,0x1b132b57ed8c0755478b14,0x1001010210001,[.raw 2 0x1f77dfd 19 0x193f1937012b01283209013401320131020608]⟩,⟨2,0x172ecfc56f8918772426de,0x100101210001,[.raw 2 0x37dddfd 32 0x643202c5317d2f01e12d062b012a01c8240a1e01821902de1301380133013006]⟩,⟨2,0x4e430169d9698f6f4b7baa,0x1001020110001,[.raw 2 0x1f7f5fd 13 0x193f1937012b01283209013b02]⟩,⟨2,0xb08732cf19d324e793fd4,0x110101010120,[.raw 2 0x35ddddf 14 0x13d0130012e06013f0138013006]⟩,⟨2,0x6c12601ff753549b3bf9a0,0x110011000112,[.raw 2 0x35f5fd7 14 0x13202013f01380230012d020a0a]⟩,⟨2,0x315c20247033783e06d8a4,0x110011001211,[.raw 2 0x35f5f75 14 0x138013201300601330130012d06]⟩,⟨2,0x15f313628005e96253120e,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013902]⟩,⟨2,0x2ee07a292c7b0d6c6e741c,0x1001200110001,[.raw 2 0x1f7f5fd 12 0x13f0130012d020a08013b02]⟩,⟨2,0x1139f2334d8c1dba17b980,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013902]⟩,⟨2,0x35e6daae8cb8d348fff8f0,0x1012010100110,[.raw 2 0x1df77d7 10 0x1330201380130012d06]⟩,⟨2,0x13fbee8c8e14f6a7e051fc,0x1012010101110,[.raw 2 0x1df7757 10 0x1380133013006012d02]⟩,⟨2,0x13a998adbef131a6fae232,0x210110101100,[.raw 2 0x3dd775f 8 0x131020704013902]⟩,⟨2,0x4fb417208e09908ee045ec,0x1001011210001,[.raw 2 0x1f75dfd 19 0x193f1937012b01286406320b01340132013106]⟩,⟨2,0x28b8618fec8ce5d4b3e916,0x210100101100,[.raw 2 0x3ddf75f 31 0x13102503f413d01a539463850324b2f052d032b041f061e4218260d01f519]⟩,⟨2,0x21d30441e3acf8c8bf5c0c,0x110100200110,[.raw 2 0x35dffd7 25 0x13f013d01310130012e0a193e193a012b012832233206320d]⟩,⟨2,0x49820730534fd9bb81e94,0x110100201100,[.raw 2 0x35dff5f 23 0x1310201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0xeb1525f42615a70005692,0x110121010100,[.raw 2 0x35ddddf 15 0x193d012b01261907013f0138013006]⟩,⟨2,0x2564bec2a288b509bb9028,0x110121011100,[.raw 2 0x35ddd5f 11 0x193b012b01261907013f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3498.length) := [(0xa9fe2400f90ffffd5d1f0,6,41),(0x397d025bcce32ff6623d8e,6,42),(0x299851980f5cc3d8b63434,13,14),(0x387e85737d2e52eb25b202,13,53),(0xc9326e89c869035d3b8ae,13,56),(0x17b0e9f653d760d581592,13,57),(0x32587858d48d9069690bb0,14,14),(0x6e29b8d6bb19430be6c0f4,14,22),(0xf129f61bc2bac7d0de3210,14,35),(0x112f0d8ab1444bf99b4ed00,15,48),(0x24e9c2b2b5299a2c0b6c2bc,15,49),(0x2ece1673baf0b9090b221a,16,48),(0x1426f278ec1f71ce59dd4b4,16,57),(0x3765219d97592d82aa9bae,21,56),(0x20b78231ed4c560a4b13b2,21,61),(0x22f3eefbb87b5830fcf9d2,22,54),(0x80b9b4efbcfd7e0f9e08c8,23,44),(0x130457eddbf415b4213ecde,24,45),(0x14099153983dfa201156492,24,63),(0xda108feb4b36087ee74a0,25,44),(0xaeae77fcd06f071293465a,25,45),(0x84b994938d06e9ccae15ae,26,48),(0x3ed0a42f812bfb68094540,26,49),(0x7dd245ae1ef1a7438c70a0,28,58),(0x6bf8d6272cccc38143650c,29,29),(0x1556d71e645007ae5dc184e,29,44),(0x10c21ff5ac5c97d18a5aac,29,45),(0x11c9d23c99a8602876429c,29,58),(0x10354c4e5f3de064a9a0184,30,63),(0x1e57e19c6e4d0bfdf3157fa,31,49),(0x778018dc9f6e683b5ec600,31,50),(0xf1b44a04d1da5cacb3547a,31,61),(0x25c8952560e8b7ef82e88ca,32,45),(0x1b30eb4d3b45e036a1d4630,32,47),(0x2ed52d0c39f0fea14a396a,32,56),(0xa83f6f2a52ad64c726de48,33,56),(0x64db5fff3207faeb12736,35,40),(0x26e8b6c43ff0e392b9a358,36,43),(0xb6c4b1e077d3d40bec4b2,38,49),(0xa910348dbfb8d779e4387,38,54),(0x18593fafb46017f01c5264,38,63),(0xb61ac5bd4d349a862b9,40,43),(0xbce84e7dbe8fee6a86ba,40,46),(0x1f4423108f0bdf2ecf875,40,48),(0xfe9bf805a9207b56bc4c4,40,55),(0x49d7fe5c08fe803d0c7268,40,58),(0x54279db2e29e5485072de,41,48),(0x2e72473bf6396b6a9c9301,41,49),(0x9a03aae78adc8470649ce,42,49),(0x2654a7ded73d23db70f91,43,43),(0x38220a30de78c1aadcb48e,43,45),(0x1e858e2c124768a436aaaa,43,47),(0x1a15a2e7e285a4d92a4ed7,43,48),(0x89e8aebaec65d161381957,43,53),(0xc5d98838eed478d0aea57,43,58),(0x9ee9d6b6ac5adecf60b5a,43,62),(0x286ccae2e8f6f15b37e3fc,43,63),(0x2fe0b3830aa9fd603782e7,44,45),(0x860772325ea84c00b27cd7,47,57),(0x4cfef4bc40a9b579a9eaa1e,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3498 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3498

namespace W113Vega13.C08.N3499
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3499
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3499.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xce64fff7070190bdf8fc6,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x139020131020704]⟩,⟨2,0x4e5fd4080cc78f2272f384,0x1101001010021,[.raw 2 0x177ddfd 6 0x13902012702]⟩,⟨2,0x1b52802115a1b5b4a5444a,0x1000100121100,[.raw 2 0x1fdf75f 33 0x1300204a638048d37192e172b0129022601e61e01dc1d0a1b141a01e60d08fe17]⟩,⟨2,0x740392b44fc7a0495e2ee0,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13002013502]⟩,⟨2,0x19e92d9fe8a557917ea31e,0x1000200111100,[.raw 2 0x1fff55f 10 0x130020135012d012706]⟩,⟨2,0x3c9b175357d64d86fd2ad4,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020136020304]⟩,⟨2,0xf3efb00e25571dc1fbe3e,0x1101001010012,[.raw 2 0x177ddf7 31 0x13902463d1438143737360f321931232d012b3727181f021702151e06501b]⟩,⟨2,0x4527c551397b66582e37c6,0x1001011210001,[.raw 2 0x1f75dfd 33 0x4b3d32384b374b363232192f322d012b012828190a1701960601c8190131020104]⟩,⟨2,0x2fe2e517931ad6a4b5873a,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020133020304]⟩,⟨2,0x423b50bdf60bc9d4c06e4,0x1001211010011,[.raw 2 0x1f75df5 12 0x13a0136012d020108013102]⟩,⟨2,0x39066efeadb76c39d9271a,0x1001010121100,[.raw 2 0x1f7775f 10 0x137020304012e022404]⟩,⟨2,0x2bc0fd39d4f170c9dbe088,0x1020110101100,[.raw 2 0x1fd775f 8 0x136020304012e02]⟩,⟨2,0x72ba9ab1f75b2270a5ece,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013902]⟩,⟨2,0x46ad12668f5d348e2bb2e2,0x1001000112001,[.raw 2 0x1f7f5fd 6 0x13d02013b02]⟩,⟨2,0x246a16e712ab24148086c6,0x1001000111002,[.raw 2 0x1f7f57f 11 0x13d02193b012b012a1907]⟩,⟨2,0x180740f0e6ae871418698e,0x2001000111001,[.raw 2 0x3f7f57d 10 0x13d02013b0139013606]⟩,⟨2,0x3e390a2fe8c20c51134c50,0x110011000211,[.raw 2 0x35f5ff5 8 0x132020130020904]⟩,⟨2,0x376018868a116b6a5dfb40,0x110011000112,[.raw 2 0x35f5fd7 17 0x13202283d142d012b282412140a12410d]⟩,⟨2,0xf3e3859aaec148ccd663c,0x210100101100,[.raw 2 0x3ddf75f 8 0x131020139020704]⟩,⟨2,0xf885e3cbe468e9867bea8,0x110100201100,[.raw 2 0x35dff5f 23 0x1310201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x8e55aa25ffbf49937f56c,0x10110201110,[.raw 2 0x3dd7f57 27 0x12702413d41390f36412f502d022b032a022601d223100e01c315]⟩,⟨2,0x87c53ee5129e6fe5d166a,0x110011001112,[.raw 2 0x35f5f57 19 0x132020304193d19361934192d012b012a320d]⟩,⟨2,0xa30d0c64707897ef61c9c,0x1010010101112,[.raw 2 0x1df7757 12 0x13d01320127020c08012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3499.length) := [(0x1235a7edd845461c58a40,6,42),(0x1a7848aed7e0ca8062e91c,13,13),(0x539a2173d6264f5f946f14,13,50),(0xe7411d1d4d1cbe3761ba8,13,57),(0xc81e50073dc3e01b1f3c8c,13,58),(0x10ef57c49cb90e6db5be692,13,61),(0x2163cbe8993b9678453acc,14,14),(0xb42aee6b94c10225d24be4,14,35),(0x7c48b7d62a88f72df5560,14,43),(0x5edef1fb70bf80069e42c4,14,50),(0x6a9014c40ef77e8dd0c06,14,51),(0x9d55de5d85d7d9ba8c31e4,15,49),(0xc0fb19e0c0ac92b9f3a28,15,61),(0x4a7050cb3ed1e0025dd3dc,16,16),(0xc99d0494e6e5c6a41ef0,16,43),(0x73f929a6b4fb3428f3984c,16,57),(0x544df903e2ac863d2df3ec,17,52),(0x968e6b6cf6e638ebec7bc,17,61),(0x2dcf53a0b2c442b5181d24,19,48),(0x3298167540ac1a4573cd44,20,25),(0xb558116bce91a2349ad1ea,20,51),(0x272953d6b1034adf43c214,21,21),(0x816e64a0ec9a0d78cdea4,21,25),(0x7384b4fea3888ebf0df2c,21,51),(0x64e611d870bcc40aa2fb30,21,56),(0xd0a00517143428d9c49a6e,22,58),(0x261e87e5ab9b0e56928530,23,49),(0x8ae775680d857a93d893e,24,43),(0x5567b367da58b7287d7b26,24,45),(0x888de63722333cc20a9b86,24,54),(0xcb5c7cd8630577562550f4,25,44),(0xe78a9ecf2c930785cc94f8,25,45),(0x88c5d3c650f737f59a20d2,25,56),(0xd087108ee86ffdc223e69a,26,48),(0x8eb5d4114360f1019dcf86,26,61),(0x7aefae738cf86dea277788,29,29),(0x181a7fa210598592ddbe10,29,32),(0x4ea9637690078f2e025964,29,44),(0x8099b9d3df0fc29eae7eb2,29,45),(0x333218c8e9a1c0fd607a8,31,43),(0x36978df3f6efbbbf6f70e6,31,49),(0x3915b0740c6c74aae3ccb2,31,50),(0x2d31cf747a77df0774d620,32,45),(0xba12f99e67330960a41d8e,32,47),(0x5e61d0d72d70e56a86fd48,32,53),(0x79ec0c952cc5792a45cd04,32,56),(0x33a3faf2b946b18b0ed13c,32,57),(0x6147ff60d30a331a7a704a,33,47),(0x3601a0141b27c2cbc61e72,33,49),(0xf9f0cc464377a081c95fb,38,46),(0xb04d1b54f4498402c63d1,38,49),(0x1266b5a1e07a260122842a,38,61),(0xc6a345ee453fe2b0b59bc,39,40),(0xb553f8674a648021d5c0a,40,48),(0xb7f2070361c38745d46ce,40,58),(0x4b29526f3bb74e7e33716,41,48),(0x18febdd549f6dcd785b61a,41,61),(0x11b823cadabd498ddcd472,42,55),(0x806f758597c1fe6a4d63,43,43),(0x124496f1cef2744ac18c3e,43,45),(0xbef01788dd83d0af473d9,43,47),(0x3b7518962fcc0609e1f95,43,48),(0x64cea80c8a35f89b8e15c,43,49),(0x3f3a61d7799dc7e07e31dd,43,53),(0x2da0248e20a5f18784d2c,43,54),(0x153160546111af98d7bf0d,43,61),(0x43443a1b099a9905d4b317,46,47),(0x3819cf33f9fc88f2de7b5c,54,56),(0x533db19c478e1fa9557f76,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3499 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3499

namespace W113Vega13.C08.N3503
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3503
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3503.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x2517c,0x1000100121100,[.raw 2 0x1fdf75f 33 0x1300204a638048d37192e172b0129022601e61e01dc1d0a1b141a01e60d08fe17]⟩,⟨2,6407,0x200100110100,[.raw 2 0x3fdf5df 14 0x13c0130012d0223080135020304]⟩,⟨2,22855,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13002013502]⟩,⟨2,18001,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020136020304]⟩,⟨2,76975,0x2101001010011,[.raw 2 0x377ddf5 8 0x139020136020304]⟩,⟨2,9042,0x1201001010011,[.raw 2 0x1f7ddf5 25 0x13902323d193a323819363231192f012b0128141e1e187d15]⟩,⟨2,24965,0x1201001011011,[.raw 2 0x1f7dd75 31 0x139020304323d4b3c01963a32384b371936192f012b0128141e1e1701c817]⟩,⟨2,83406,0x1101001010021,[.raw 2 0x177ddfd 6 0x13902012702]⟩,⟨2,92338,0x210010000111,[.raw 2 0x3df7fd5 15 0x13d0201390130012c01250203020b]⟩,⟨2,32031,0x210010001111,[.raw 2 0x3df7f55 12 0x13d02030401390136012c06]⟩,⟨2,12352,0x110010001211,[.raw 2 0x35f7f75 14 0x13d02030401330130012d020608]⟩,⟨2,6397,0x110011001211,[.raw 2 0x35f5f75 12 0x13202030401330130012d06]⟩,⟨2,42560,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13d020c04012c02]⟩,⟨2,57816,0x100101210001,[.raw 2 0x37dddfd 25 0x1e3a0a31142f0f2d052c012b0a1f101902122d130133020304]⟩,⟨2,46443,0x100101211001,[.raw 2 0x37ddd7d 23 0x2831142f0f2d052c012b0a1f101902121e032d13013302]⟩,⟨2,4743,0x110100200100,[.raw 2 0x35dffdf 26 0x13a023238322f01261421141a34190a170a160a143c03019b15]⟩,⟨2,55333,0x110101200100,[.raw 2 0x35ddfdf 32 0x13a0206047d3d0196380196347d2f062b0128141a3c19321832160a1002c517]⟩,⟨2,45748,0x1001010121100,[.raw 2 0x1f7775f 10 0x137020304012e022404]⟩,⟨2,93515,0x1201001110001,[.raw 2 0x1f7d5fd 12 0x12d0223020c06013c020304]⟩,⟨2,16981,0x1020110100100,[.raw 2 0x1fd77df 8 0x13602012e020304]⟩,⟨2,76015,0x1020110101100,[.raw 2 0x1fd775f 8 0x136020304012e02]⟩,⟨2,24146,0x1012010101110,[.raw 2 0x1df7757 8 0x133020304012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3503.length) := [(2388,0,0),(4309,0,1),(4421,0,2),(5598,0,3),(5573,0,4),(5225,0,5),(5691,0,6),(4877,0,7),(6256,0,8),(5442,0,9),(5579,0,10),(6119,0,11),(5099,0,12),(2914,1,1),(5662,1,2),(5403,1,3),(4090,1,4),(5720,1,5),(5214,1,6),(5706,1,7),(5173,1,8),(5733,1,9),(5420,1,10),(5054,1,11),(5580,1,12),(2337,2,2),(5303,2,3),(5025,2,4),(4944,2,5),(5543,2,6),(3940,2,7),(6544,2,8),(5373,2,9),(5168,2,10),(6613,2,11),(4446,2,12),(2547,3,3),(5474,3,4),(5049,3,5),(5114,3,6),(5091,3,7),(5071,3,8),(5080,3,9),(5059,3,10),(5076,3,11),(5041,3,12),(0x55026,3,32),(0x51145,3,47),(0x2d741,3,49),(2949,4,4),(4858,4,5),(5852,4,6),(5540,4,7),(5580,4,8),(4775,4,9),(5597,4,10),(5447,4,11),(5388,4,12),(3153,5,5),(4292,5,6),(5528,5,7),(4380,5,8),(6026,5,9),(4926,5,10),(4634,5,11),(5604,5,12),(2774,6,6),(4714,6,7),(5632,6,8),(4513,6,9),(5151,6,10),(5371,6,11),(4728,6,12),(65376,6,30),(0x375e3a,6,44),(0x3f9953,6,45),(0x3a681,6,52),(0x17d387,6,57),(0x3f1f65,6,58),(0x1fc408,6,60),(1958,7,7),(6393,7,8),(6029,7,9),(4798,7,10),(5906,7,11),(4094,7,12),(2336,8,8),(4279,8,9),(5336,8,10),(3757,8,11),(5341,8,12),(2710,9,9),(4909,9,10),(4441,9,11),(5697,9,12),(2434,10,10),(5475,10,11),(4808,10,12),(2153,11,11),(6046,11,12),(10177,11,43),(2461,12,12),(25473,13,56),(0x49b2b,17,48),(0x8af8f,20,48),(49046,21,44),(18222,21,47),(0x2131d,21,48),(0x364a5,22,25),(67120,22,47),(2549,24,43),(0x23b60,25,45),(0x5f257,25,46),(73631,25,52),(53169,26,48),(0x2cad8,30,56),(0x366b9,32,56),(55970,33,56),(0x92499,35,36),(0x176e68,35,45),(0xf366f,35,47),(0x180441,35,48),(0x2606fa,35,54),(6321,36,39),(40525,36,45),(520,38,43),(0x336e0,39,54),(1721,40,43),(16130,41,56),(77818,43,45),(58429,43,47),(51685,43,49),(12584,43,55),(26814,43,57),(21696,43,59),(4355,43,60),(30790,43,61),(0x407c1,45,47),(0x13dbbf,45,52),(0x115cf6,45,58),(0x1ae1a,46,47),(0x296c6,46,54),(0x79d5b,46,56),(0xf3743,47,48),(0x20b8d,47,49),(0x8b648,47,50),(0x7742c,47,57),(0xe2797,48,51),(0xbab03,49,49),(0x255e7,49,52),(0x87f6a,49,60),(0x9b6d5,52,58),(15770,56,61),(0x2850d,57,58),(0xdc95c,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(791,![13,0,22,0,-6,-7,4,40,-9,-25,12,-32,11]),(1158,![11,-10,11,0,20,-40,27,-15,26,-32,5,15,-17]),(1336,![6,12,4,0,-11,2,0,20,-1,-40,-32,22,-5]),(691,![2,8,-5,0,-1,-2,0,34,38,-2,2,-40,-26]),(864,![12,-4,29,0,-7,4,0,32,-40,-1,3,-31,26])]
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
theorem conclusion : AffineWireTree.Solves t3503 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3503

namespace W113Vega13.C08.N3504
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3504
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3504.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0xb3aedc128dac18fc00,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13d02013202]⟩,⟨2,0x12bf99c961c78617b210,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013202]⟩,⟨2,0x355ee0e3b6e5830e9cf0,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13002013502]⟩,⟨2,0x766752940afd5deec80,0x1000100121100,[.raw 2 0x1fdf75f 33 0x1300204a638048d37192e172b0129022601e61e01dc1d0a1b141a01e60d08fe17]⟩,⟨2,0x2adf02a9ebf1a9f2a700,0x200100111100,[.raw 2 0x3fdf55f 14 0x13c0130012d022302030a013502]⟩,⟨2,0x34883280e6c46004e360,0x1101001010021,[.raw 2 0x177ddfd 6 0x13902012702]⟩,⟨2,0xc0b52fdbc8a4899df30,0x2101001010011,[.raw 2 0x377ddf5 8 0x139020136020304]⟩,⟨2,0x18f258ec0058c45b8110,0x121001011011,[.raw 2 0x377dd75 8 0x12e020304013602]⟩,⟨2,0x139e2f98dfa8eca9cd80,0x102101011001,[.raw 2 0x37ddd7d 8 0x12d020304013302]⟩,⟨2,0x22cfc6686c954b76160,0x100101210001,[.raw 2 0x37dddfd 25 0x1e3a0a31142f0f2d052c012b0a1f101902122d130133020304]⟩,⟨2,0x37bf3bbdc15148fc3e10,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013d02]⟩,⟨2,0xa291f6687232e8ca960,0x110210000111,[.raw 2 0x35f7fd5 23 0x2ac3c092b042a281f0a1b281628120a1002c511013d02]⟩,⟨2,0x1ba3f16675baf8c4a640,0x110011001211,[.raw 2 0x35f5f75 12 0x13202030401330130012d06]⟩,⟨2,0xd9ee7d980a95b3bcfc0,0x110101020011,[.raw 2 0x35ddff5 10 0x12e0224040137020304]⟩,⟨2,0x9a2b9b5c51dbaf51820,0x110100200100,[.raw 2 0x35dffdf 30 0x13a02323d193b4b38322f012b012614210a1e1e1a3c190a17141601c819]⟩,⟨2,0xdd8c21369db1a5d6a40,0x110100201100,[.raw 2 0x35dff5f 23 0x1310201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x1384e3392991e0f3fd40,0x1001201110001,[.raw 2 0x1f7d5fd 13 0x193d012b012a1907013c020304]⟩,⟨2,0x2882abaf770cf07f7720,0x1201001110001,[.raw 2 0x1f7d5fd 12 0x12d0223020c06013c020304]⟩,⟨2,0x13023807debc0aae1790,0x1001010120100,[.raw 2 0x1f777df 10 0x13702012e0224020306]⟩,⟨2,0x4dfb3393f1a6b76d050,0x1001010121100,[.raw 2 0x1f7775f 10 0x137020304012e022404]⟩,⟨2,0x101b0586863b2054360,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013102]⟩,⟨2,0xf7ad45b94660ef99b70,0x210100101100,[.raw 2 0x3ddf75f 36 0x1310201c83c02c53901c8384b3701af2f072b0228281f5a1950180a103c0e0a0d03f41b]⟩,⟨2,0x3ae42f2f77c886a0fc0,0x1020110100100,[.raw 2 0x1fd77df 8 0x13602012e020304]⟩,⟨2,0x1916a63e94d15f94f50,0x1012010100110,[.raw 2 0x1df77d7 8 0x13302012d020304]⟩,⟨2,0x19a0192c45d4d5ecf1f0,0x1012010101110,[.raw 2 0x1df7757 8 0x133020304012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3504.length) := [(0x38feb946ccf25842af00,3,40),(0xa7515701b137dc2b32,13,43),(0x1b94fe88abac199bff70,13,46),(0x38deb20a996102754dd0,13,53),(0x32b4bb21385451bb3c20,13,57),(0x1c8fdd5c1908061551a0,14,22),(0x6337f594c1fd7127928,14,43),(0x802ac959258948ce5e8,16,43),(0x8d3a472a82fdce9b4e10,16,48),(0x48093c4b42c49b3e6fe0,17,35),(0x86cbb4c321f728d16e90,17,58),(0x1e07a29f41c58f427ae0,18,35),(0x3bfeca255a2c3d6078a,18,43),(0x40bff6ce2263d0e8cf30,18,48),(0x3c5ca6831d1e98894590,19,58),(0x8842c36d0e1cb356b60,21,25),(0x10b6f712f4d8e48f7450,21,56),(0x1da9eacba4ac82588120,22,25),(0x77a76d78fe835f79dbf0,22,51),(0xe59df9195db05e846e0,24,25),(0x597e20c622a0e854460,24,35),(0x5aacd750700a5b4c1850,24,61),(0x213d664d373726414be0,25,25),(0x1dfe7616b0f4356c0380,25,26),(0x6c1f0d5d7d04614d980,25,27),(0x9ff5d25f5d18298cee0,25,31),(0xa996beeaf5e17df4580,25,39),(0x1cecfb91009032ebcea0,25,44),(0x101733333a89c9a04d1f0,25,45),(0x25709768e65af291d2e0,26,35),(0x8b9cb9153df8dfcfd520,26,48),(0x2db1c7f2c42b521241d0,28,61),(0xc381acee7846e69c00,29,29),(0x4504c488009c8858bc8,29,43),(0x40dbde38f3e8c1c9cbc0,29,52),(0x5c9a7a46fca7caa0bd20,29,58),(0xff3be38fe8202a590650,29,61),(0x2c2ee29c4a59fde29160,30,31),(0x123ca047a22620201d80,30,45),(0x9125aa0ef566773166c0,30,58),(0x1185c35b95b12baf4c8,31,43),(0x60c3a5372e2aa7887240,31,50),(0xbb711500b8e337250380,31,60),(0xe4f3faf6d19f92c7fa0,32,52),(0x41019587ca3d673911a0,32,57),(0x139d07236dfc4161ced0,32,60),(0x11ec42a9adaee830c18,33,43),(0xa8e5b7e32a4bea6a4c00,33,56),(0x6492e2211f6ac74f5a50,33,57),(0x1073f615f776d1a8e740,33,58),(0x28fbb94a125daf6b840,35,42),(0x7afbdef33f28b89d5f8,38,56),(0x169d5302d8b64afa3a7,40,43),(0x862e8a4952f55fdd9e8,40,46),(0xd9a7b6c5afdb71c8410,40,48),(0x5124bed9fe1236e51c8,41,56),(0x3405bf7d952f02d030,43,43),(0x633f21ee6929aec0a50,43,49),(0x4e4b0d8efee3c644b77,43,57),(0x24d6d47ac21db68e798,43,58),(0x1117b4e3cf9cde31a504,43,60),(0xd025460edfd48adc23f8,47,49),(0xae5bf8fb14f0c0a7ffe8,47,52),(0x5d5cd33f1afffb131270,51,53),(0xcba952b2ba17c5aca8c0,51,54),(0x104183b854c1c8d2310d0,57,57),(0x2d22d3eab168b6a32e90,58,60)]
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
theorem conclusion : AffineWireTree.Solves t3504 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3504

namespace W113Vega13.C08.N3505
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3505
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3505.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x458e3dc7008437d7773c26,0x2101001010011,[.raw 2 0x377ddf5 10 0x1390201380136013006]⟩,⟨2,0x118caf942b3080ec736f07c,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x139020131020704]⟩,⟨2,0x751cae1d3cbdf60fbb065e,0x1101001010021,[.raw 2 0x177ddfd 6 0x13902012702]⟩,⟨2,0x103a22b00450175527f925e,0x121001010011,[.raw 2 0x377ddf5 10 0x12e0201380136013006]⟩,⟨2,0x795785a7b01c6bbff79bb2,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13002013502]⟩,⟨2,0x30be4c985d7e73b99c6d14,0x1000200111100,[.raw 2 0x1fff55f 25 0x13002053b053a14380a3605340a2d0a24021d041b04191915]⟩,⟨2,0xeee5dfaaa93083e45a6d0a,0x1000100121100,[.raw 2 0x1fdf75f 33 0x1300204a638048d37192e172b0129022601e61e01dc1d0a1b141a01e60d08fe17]⟩,⟨2,0x8eebf42ce26c89f62f7a22,0x1000100111200,[.raw 2 0x1fdf57f 15 0x13002013801330132012d0202020b]⟩,⟨2,0x4ea9495a11b88cf886eba2,0x1101001210001,[.raw 2 0x177ddfd 30 0x193c323a32391937192f192d012b012864230a191412140e019619012702]⟩,⟨2,0xe41e9379434beca74d3928,0x1001010121100,[.raw 2 0x1f7775f 12 0x1380137013006012e022404]⟩,⟨2,0x50c69f906638f7971683a,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013902]⟩,⟨2,0x18ea57bc01ee1066ccced20,0x110011000211,[.raw 2 0x35f5ff5 8 0x132020130020904]⟩,⟨2,0x794927164b80a4bd1c0c9a,0x102101010001,[.raw 2 0x37dddfd 10 0x12d0201380133013006]⟩,⟨2,0x51d226e35b3300b948308e,0x102101011001,[.raw 2 0x37ddd7d 10 0x1380130012d06013302]⟩,⟨2,0x3ae04c1f4854b89f7076f2,0x10110201110,[.raw 2 0x3dd7f57 30 0x12702193c323a32391937192f192d012b012864230a191412140e019619]⟩,⟨2,0x747e76dd8d7f9314fc2cb2,0x1001011210001,[.raw 2 0x1f75dfd 30 0x4b3c32384b374b363232192f322d012b012828190a1701c8170131020104]⟩,⟨2,0x15d957ae9725f51d54a050,0x110100201100,[.raw 2 0x35dff5f 26 0x13102012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x15f078ea22c5d64410764e,0x1020110101100,[.raw 2 0x1fd775f 10 0x1380136013006012e02]⟩,⟨2,0xf29783fb6c3416e7cd14ac,0x1001001211001,[.raw 2 0x1f7dd7d 31 0x13c022d3b4b3a19381e3705321e2d012b1e270a1e021d141906103201551b]⟩,⟨2,0x4f19ed91bc064e3732b36c,0x110100201110,[.raw 2 0x35dff57 30 0x1310201044b3c32384b374b363232192f322d012b012828190a1701c817]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3505.length) := [(0x290cea86874b642b4046f2,13,49),(0x1d40849b97102423c41e434,13,52),(0x1524e86532a64f247e8d016,13,56),(0x2435a555c1199de899b04c4,13,60),(0xe986e25f7516a505c09c,14,14),(0x3d756d09a4dfcec8495a08,14,43),(0xc655a17239d617c1f4f790,14,51),(0x33a003c7cb4388a907bad92,14,57),(0x3327e2da64bf18da3131af0,14,60),(0x4651f327ef8f80d8ee927a0,16,35),(0x1206a298b16564c5b82574,16,43),(0x30ca9e4580eb93748f3ec28,16,57),(0xa0a4d6e78e48d7d63af8c,19,58),(0x90934c76be4c576298a64c,21,60),(0x14ab4d1b3172fbcae3d3754,22,25),(0x4e956f7bec30b6767c55a6,23,39),(0x85424c1727057217b02b2,24,43),(0x15ab0c48ef629fb9bd7d9c8,24,48),(0x909bf1a0479e4b4ca94444,25,31),(0x60d32e0c29bba67c597f24,25,39),(0x672aa84727d93d11eec2488,25,45),(0xe768c59ca57d1fc660154c,25,49),(0x2e8c01b276f0ec8be794f26,25,56),(0x29d464af1b29f7eca0f7536,25,60),(0x1e7138183a2a3b6c22f82e2,26,48),(0x11caa68262c1cdf4614fb44,29,29),(0x76be85e8ae9fe99f1f646a,29,46),(0xb435f97b8355c1d1f0035e,30,47),(0x18401012cf5ed5d1db8077e,30,56),(0x23680bd39ff0ed010995360,30,58),(0x9f13d2f04a27788761af0c,31,31),(0x18fab2c0d60cb91f8bfd944,31,50),(0xad43e61e54338de0eb7f8a,31,56),(0x38a6d5d3465864e2666b4b6,32,45),(0x146fd0573c2b0205d425a00,32,47),(0x4b9bb08de8ef22de5d743e,32,56),(0x383503d7ea6941cc2d9a36c,33,56),(0x79acdd69e41cdda9eb3a34,33,57),(0x4165976f478edf7e332fd2c,33,58),(0x4526d129e10cae03b52fee8,33,60),(0xa6c77d617f3e7137ba122,35,40),(0x13b68e9fb5bb8cc952971a,35,42),(0x30b7d54b348fabcc5a9921,38,52),(0x1a94d2cf0a90dfcf078906,38,60),(0x6bec73cbe5c43e33be0e9,40,43),(0x2039a17fa3f1503e5f9b2,40,46),(0x10a760b263f517e65a0e39,40,48),(0x2fe677816324c1e9744d7e,40,56),(0x16ac8c082c6a5080dc909c,42,48),(0x1be7de58ca49ba7b562212,42,50),(0x183b50b75ac8d9623c99b,42,58),(0x3d680b8a25e98b0c3263d,43,43),(0xb02e98da89df6ff1494199,43,47),(0x33c2df510eaccecd2fc0a0,43,49),(0xa916d7829b60d4e3dcba8,43,54),(0x2b9c049cc311348d7b48b5,43,55),(0x87b21b10250d1cc1de7414,43,59),(0x2ee6d2806ff3a3c269a645,43,60),(0x5ee3f79718e0171e6669e81,45,45),(0x340c9738fc4434647a31303,46,60),(0x2e1dd2d3cded0718db92399,47,47),(0x71ddd35c22734950ec58502,47,49),(0xe4447ea6fe65cd6bf15a2c,47,56),(0xa6f60c3681ac818eb94d41d,49,59),(0x597223864939f3a101cda80,50,60),(0x6e082387b8661ebc8102809,51,54),(0x3d7d00bcf32aa0b104861d7,52,52),(0x279aa5e81b7d1de7a0b80a4,54,55),(0x63de294afbe5aafaefaa9a1,54,56),(0x13f37994ac158e7604f360d,55,60),(0x495fb6cd3ec88e66aa5693b,57,57),(0x656f8d156a992358d266421,59,59)]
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
theorem conclusion : AffineWireTree.Solves t3505 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3505

namespace W113Vega13.C08.N3506
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3506
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3506.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x6974c1f4cb738128b6580,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x139020131020704]⟩,⟨2,0x1428ac5bc563d3ca4784aa,0x1101001010021,[.raw 2 0x177ddfd 6 0x13902012702]⟩,⟨2,0x26ec6471906442034dd366,0x121001010011,[.raw 2 0x377ddf5 10 0x12e0201380136013006]⟩,⟨2,0x4cf006df4c26afabb6904,0x121001011011,[.raw 2 0x377dd75 10 0x1380130012e06013602]⟩,⟨2,0xde6f5f8b2273f4ab0dbdc,0x1101001010012,[.raw 2 0x177ddf7 29 0x139020f3b053a0f3814361431012b052714240a1f0618041708162d19]⟩,⟨2,0x130a51b3bf2907124dd9a,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x110e8e98ca4ce2be88b158,0x1000120110100,[.raw 2 0x1fdf5df 8 0x137022404013802]⟩,⟨2,0xbabc68ea0e2b731ac9e5a,0x1000100111200,[.raw 2 0x1fdf57f 27 0x13002053b05390f380a3705330a3205310221061b020e0a022317]⟩,⟨2,0x2412368cfc992004490882,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13002013502]⟩,⟨2,0xc6d81a3141ead509ab2f2,0x1000200111100,[.raw 2 0x1fff55f 10 0x130020135012d012706]⟩,⟨2,0x1ad72c572ac82076380b9a,0x101201011001,[.raw 2 0x377dd7d 12 0x1380130012d060133022404]⟩,⟨2,0x8b542a0ad2f477c094d9a,0x1020110101100,[.raw 2 0x1fd775f 10 0x1380136013006012e02]⟩,⟨2,0x2533ab248a317eda90762,0x102101011001,[.raw 2 0x37ddd7d 10 0x1380130012d06013302]⟩,⟨2,0x2ffeba7f565240759350a,0x10110101102,[.raw 2 0x3dd775f 29 0xf3b053a0f3814361431012b052714240a1f0618041708162d19013902]⟩,⟨2,0x7fd68fd25f16cd7617d14,0x10110201110,[.raw 2 0x3dd7f57 29 0x12702323b4b3a64393237322f022b02280196230a193212280e029317]⟩,⟨2,0x2add11df5135441a94c09a,0x110011000211,[.raw 2 0x35f5ff5 8 0x132020130020904]⟩,⟨2,0x92838f49fbd35f4ed34c0,0x210100101100,[.raw 2 0x3ddf75f 8 0x131020139020704]⟩,⟨2,0x367d53aeb4c045da603ba,0x110100200100,[.raw 2 0x35dffdf 26 0x13a0250381e30322f01261421141a34190a170a160a14019b15]⟩,⟨2,0x4e2410152e7bd596b2a36,0x110100201100,[.raw 2 0x35dff5f 23 0x1310201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x14c6a0ed1f37458f95d24e,0x1001010120100,[.raw 2 0x1f777df 12 0x1370201380130012e022408]⟩,⟨2,0x9a866c698a8e42021051e,0x1001010121100,[.raw 2 0x1f7775f 12 0x1380137013006012e022404]⟩,⟨2,0x3bea8e1777043ff257642,0x110011000121,[.raw 2 0x35f5fdd 6 0x13202013402]⟩,⟨2,0x491efd82048f28e53c71a,0x110100201110,[.raw 2 0x35dff57 32 0x1310201044b3b32384b37323619321930322f022b022828191e171e0e01fa19]⟩,⟨2,0x287d85bf09cbd46dafb174,0x1001001210001,[.raw 2 0x1f7ddfd 25 0x13b020c04193a1938012b0c1e021d021a0a180c1028013713]⟩,⟨2,0x11279995ed5096066105e8,0x110110200110,[.raw 2 0x35d7fd7 16 0x13a0207020106013b01380130020c08]⟩,⟨2,0x580282c96751eaf171106,0x1012010101110,[.raw 2 0x1df7757 10 0x1380133013006012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3506.length) := [(0x89e2119d63a98005b9142,3,40),(0x36390d4585435b1be9da8,3,41),(0x5557702456a712b6cf258,13,22),(0x37486b2080eac3089f844e,13,56),(0x1392a5ff71da2bd981369c,14,14),(0x10d94ada3455df5db7e078,14,21),(0x181fb7a84261adb05003b8,14,25),(0x44be114a331518755edc4,14,43),(0xce3c8f6c3ca660103e968,15,48),(0x30ab9296320028a61dcaf8,16,16),(0xa460b24c082f0577e6cc8,16,48),(0x1b75502f906f13e529da48,16,58),(0x22e697b433051cad076078,17,57),(0x138a39532de062bbda491c,19,57),(0x1f41223660974418d87a2c,20,24),(0x18a32a44b84ab1dbc641d8,20,54),(0x47d6b310e1f77cd36aef12,21,56),(0x3b850d8a5def2af0ca9d4,22,25),(0xe18cab1b4222ee12453cc,22,31),(0x6443d8d8140d256119fe,23,51),(0x96b898f8689998159d75c,23,56),(0x8e9b5bf8fa916c4650face,23,59),(0x10c2732950055efe6d81f8,24,24),(0x6d08de20adc1d94b7208e,24,43),(0x292bd3c124a2e135d8bcca,24,52),(0x3cc8206ea3fcb3d4870d7c,25,59),(0x162f83fcdd2064f15ee678,26,47),(0x80758b66e3d47e789b2fc,26,57),(0xb7f882d09772fbafd5b916,27,59),(0x16bdd7bcecf8ecb28c1b9c,28,57),(0x2a1be1fa26b148897fb900,29,29),(0x1875b10f3cb3de4518919e,29,45),(0x20273c7e4dce4620287d8a,29,52),(0x497fa5f1e5542b929a738a,30,58),(0xc68edcaf525e759993d54,31,31),(0x27a90e752cb66f41c39dc,31,42),(0x282abc2fd50f40ee70182,31,49),(0xf941ad14a260b5c960b56,31,56),(0x41196c5ab25e29a5ec50b2,32,45),(0x4f83bc69f276f3591aae82,32,47),(0x3ac11104d56af3db9be166,33,49),(0x2af76bef70af5a840ee904,33,56),(0xa8a5f0af19cbf1a1e097c,33,58),(0x31195efb22e4f9768d46,38,43),(0x41063ae65e3e036675d91,38,52),(0x7b9dc2b4046e146a72ae3,38,54),(0x4c8d07b4c6ca9e8a1045f,38,56),(0x88db6d2d709f0eb3b60a,38,59),(0x991a12f0d4d13a7a6d3a,39,42),(0x1c2f8c0aad3c3405131b,40,43),(0x1edef016e4a1730a06763,40,46),(0x65e9f70dc9d0d44454184,40,48),(0x561f2c6b0c0cc11f1be71,40,50),(0x969ee939e87f44249622,41,48),(0x225275459421f2a59cb4e,41,49),(0x179e2c8a6e348a68bb411,41,52),(0x1580808807ff4d1bad7c68,42,48),(0x9ccc528e1f810db53bb75,42,50),(0x241b8ddbaa87e946a2c82,42,59),(0xcc8e5098bc15563df326,43,43),(0x14ea0ad67fb19419d886e1,43,47),(0x876304ff36d22ddb86712,43,48),(0x7f04bbb4500eff30cf035,43,49),(0x17fa6d79756a8f42a60b8f,43,53),(0x4e187e67d7bdf518f042,43,57),(0x4d5bacc63131d773ef5e1,47,49)]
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
theorem conclusion : AffineWireTree.Solves t3506 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3506

namespace W113Vega13.C08.N3509
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3509
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3509.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1d384,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013b02]⟩,⟨2,95562,0x1101001210011,[.raw 2 0x177ddf5 33 0x2d3b05387d34552f052e4b2d022b02d4231021121928130411440e028e1b013902]⟩,⟨2,65639,0x1000100121100,[.raw 2 0x1fdf75f 33 0x1300204a638048d37192e172b0129022601e61e01dc1d0a1b141a01e60d08fe17]⟩,⟨2,0x1f815,0x200100111100,[.raw 2 0x3fdf55f 10 0x13b0130012c06013502]⟩,⟨2,31942,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13002013502]⟩,⟨2,1683,0x110101020011,[.raw 2 0x35ddff5 12 0x12e02240401380137013006]⟩,⟨2,26740,0x20110101100,[.raw 2 0x3fd775f 8 0x13902012e020c04]⟩,⟨2,0x26969,0x210010000111,[.raw 2 0x3df7fd5 8 0x13b02012c020c04]⟩,⟨2,25819,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13b020c04012c02]⟩,⟨2,27906,0x1200101111000,[.raw 2 0x1fdd57f 8 0x12f02013b020904]⟩,⟨2,73538,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013902]⟩,⟨2,40963,0x110100201100,[.raw 2 0x35dff5f 23 0x1310201290521051e0a1a2019051705150511050d6913]⟩,⟨2,47240,0x110101201100,[.raw 2 0x35ddf5f 34 0x13102060404bf3b01af37048d34072b052a0c281e1a01e61914181416141206eb17]⟩,⟨2,77244,0x1001010121100,[.raw 2 0x1f7775f 12 0x1380137013006012e022404]⟩,⟨2,54932,0x1012010100110,[.raw 2 0x1df77d7 10 0x1330201380130012d06]⟩,⟨2,12472,0x1012010101110,[.raw 2 0x1df7757 10 0x1380133013006012d02]⟩,⟨2,11536,0x100101211001,[.raw 2 0x37ddd7d 25 0xf3828310f30142f0f2d052c012b0a1f101902122d15013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3509.length) := [(7713,0,0),(13959,0,1),(13853,0,2),(13872,0,3),(15276,0,4),(13886,0,5),(13846,0,6),(13914,0,7),(13885,0,8),(13817,0,9),(13682,0,10),(13880,0,11),(13781,0,12),(7206,1,1),(14340,1,2),(14253,1,3),(13745,1,4),(14331,1,5),(14293,1,6),(14305,1,7),(14342,1,8),(14206,1,9),(13929,1,10),(14419,1,11),(14098,1,12),(0xdf45e,1,47),(0x5f5a1,1,57),(7168,2,2),(14298,2,3),(13744,2,4),(14359,2,5),(14278,2,6),(14342,2,7),(14286,2,8),(14233,2,9),(14204,2,10),(14351,2,11),(14225,2,12),(7152,3,3),(13879,3,4),(14311,3,5),(14261,3,6),(14273,3,7),(14289,3,8),(14238,3,9),(14314,3,10),(14289,3,11),(14298,3,12),(0x1aa552,3,16),(0x142487,3,35),(0x37660,3,53),(0x732a5,3,56),(0x1b825b,3,59),(7739,4,4),(13760,4,5),(13855,4,6),(13894,4,7),(13764,4,8),(13999,4,9),(14295,4,10),(13669,4,11),(14093,4,12),(7231,5,5),(14281,5,6),(14280,5,7),(14392,5,8),(14220,5,9),(13910,5,10),(14384,5,11),(14163,5,12),(0x35c3c7,6,6),(14242,6,7),(14306,6,8),(14268,6,9),(14201,6,10),(14305,6,11),(14258,6,12),(0x64978,6,30),(94465,6,31),(0x419e73,6,45),(0x115df8,6,47),(0x17de80,6,49),(0x4bc405,6,52),(0x8a354,6,57),(7143,7,7),(14268,7,8),(14239,7,9),(14193,7,10),(14275,7,11),(14239,7,12),(7171,8,8),(14244,8,9),(14088,8,10),(14369,8,11),(14205,8,12),(7164,9,9),(14442,9,10),(14182,9,11),(14400,9,12),(7620,10,10),(13935,10,11),(14656,10,12),(7219,11,11),(14112,11,12),(7254,12,12),(0x553582,12,48),(0x3676c,12,52),(0x2ef91a,12,56),(88020,13,48),(0x2e8d8,13,56),(0x19c7f,14,25),(82447,16,48),(7311,18,43),(0x6d4cb,18,52),(0x1e3ed,21,44),(86195,21,52),(95753,22,25),(0x36e07,22,48),(81112,22,55),(0x2a71f,24,25),(60395,25,25),(6975,25,43),(0x2d322,25,56),(0x258c2,25,57),(18832,26,56),(10914,30,49),(85407,32,49),(54347,33,56),(0x66e65,35,36),(0x1000a3,35,45),(0x562a1,35,47),(0x232ee2,35,48),(0x29d54,35,58),(5167,36,43),(0x77318,36,45),(0xf4b7e,36,52),(0x31d5c5,36,59),(10397,40,48),(1200,43,43),(52188,43,45),(85141,43,47),(12845,43,49),(60749,43,52),(14832,43,54),(86696,43,56),(33283,43,57),(0x10d3b1,44,49),(0x3563d,44,57),(0xdc2d8,45,47),(0xdb8f4,45,52),(0x5581c,45,57),(0xdde38,46,53),(0x22de3,46,54),(0x537cb,47,49),(0x3d93b,47,50),(96156,48,53),(0x75fcd,48,54),(0x8c14e,48,55),(0x38233,48,59),(0xd586e,49,52),(0x11a117,52,52),(0x25582,52,54),(0x16a7e4,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(890,![7,15,6,0,-18,14,2,3,8,-9,-40,15,-18])]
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
theorem conclusion : AffineWireTree.Solves t3509 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3509

namespace W113Vega13.C08.N3510
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3510
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3510.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xefcd512febc3c32cb1c,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013202]⟩,⟨2,0xbd875826efacc134eaf0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13b02013202]⟩,⟨2,0x7eb86bf70fc880b4fddc,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13002013502]⟩,⟨2,0x360e818ce99e001b616c,0x1000100121100,[.raw 2 0x1fdf75f 33 0x1300204a638048d37192e172b0129022601e61e01dc1d0a1b141a01e60d08fe17]⟩,⟨2,0x101452a775d93fb75a0,0x1200100110100,[.raw 2 0x1fdf5df 12 0x13a0130012d022308013802]⟩,⟨2,0x4bb27d545d2df3237b68,0x1000100111200,[.raw 2 0x1fdf57f 15 0x13002013801330132012d0202020b]⟩,⟨2,0x1d32f428d3c802214d40,0x110101020011,[.raw 2 0x35ddff5 12 0x12e02240401380137013006]⟩,⟨2,0x2cc88ab47cf7b59b0470,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x3e36bc64661c1791560c,0x1101001210011,[.raw 2 0x177ddf5 25 0x19341e2f052e192d012b6e23021a0e13160e32015a15013902]⟩,⟨2,0x5228b3227e9e5525985c,0x20110101100,[.raw 2 0x3fd775f 8 0x13902012e020c04]⟩,⟨2,0x11948f0c5c8ce20e4b94,0x10110201100,[.raw 2 0x3dd7f5f 25 0x1390219341e2f052e192d012b6e23021a0e13160e32015a15]⟩,⟨2,0x61e8698d43656db5776c,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013b02]⟩,⟨2,0x3a6964d91f122efe6ce4,0x110011000211,[.raw 2 0x35f5ff5 8 0x132020130020904]⟩,⟨2,0xa259873fc6892218044,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013902]⟩,⟨2,0x482681ead54536016428,0x121001010011,[.raw 2 0x377ddf5 10 0x12e0201380136013006]⟩,⟨2,0x17948b501271e5d3aa54,0x121001011011,[.raw 2 0x377dd75 10 0x1380130012e06013602]⟩,⟨2,0x478dca202f1211d3473c,0x1001010121100,[.raw 2 0x1f7775f 12 0x1380137013006012e022404]⟩,⟨2,0x956443b0d8d954ce28,0x102101010001,[.raw 2 0x37dddfd 10 0x12d0201380133013006]⟩,⟨2,0x4b32debc1ee367eb1eb4,0x110100201100,[.raw 2 0x35dff5f 23 0x1310201290521051e0a1a2019051705150511050d6913]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3510.length) := [(0x68af5dd18206f012d50c,3,40),(0x255629ae50edec32210,13,43),(0x5b1edf57789363e696bc,13,53),(0xa54bf81d11cf5391ed18,13,56),(0xaba84056215d8ffa368,13,59),(0x2a277c69d1037ea640e30,14,35),(0x7c888cd103df08e0a2a,15,43),(0x42f7fad337357b27c58,16,43),(0x33ad5ecaad269efd47b60,16,48),(0x17cae4d6ef551f0683c40,16,56),(0x33e63b31e1db604a917c8,18,35),(0x26289745d2750e3ba70,18,43),(0x1d64718f8bdb759753984,18,48),(0x39d1ab1fa37abaa50b3c,18,52),(0x4bd02d97abc4e9419610,19,52),(0x2daa9e62637fb9d90da8,21,45),(0xf11d8b7669b14810bca0,21,56),(0x3db934aaba5e00e2c798,22,52),(0xbae5578aee0480e8b0c,22,55),(0x2ea09023af470a6bddb0,22,56),(0x7c739295cf8f468f42e8,23,35),(0x2c0cddf485fd9ba582c10,24,35),(0x326441ce9fe9db6d1cb0,25,25),(0x18a13a112555746ba0f0,25,26),(0x23f767b4e561fd8bcabcc,25,39),(0x1b4a7a0c3a38a43226f2c,25,45),(0x99246ba41cccaae91824,25,52),(0xd08d6b6d24a76ffa67d0,26,48),(0x10a207ea693be6a5f965c,28,52),(0x69341ae67d278475f40,29,29),(0x992a327e3ad9f137238,29,43),(0x2a3c437363806f70e37c0,29,49),(0x1ac693d93405310eff0ac,29,59),(0x1f1c8f7b8f9480e22132c,30,49),(0xafec7eb31d8cf8e00b48,30,52),(0x7338c56817434704a5f8,31,35),(0x5d0bcb72de119af1a5dc,31,45),(0x8065d595d613eb8cdcb0,31,49),(0x39e0315ce06f2eaec1be0,31,50),(0x1ddc25d46dbe3ae9a8c20,31,52),(0xcdb122082a7735f9f1c,32,47),(0x4898f2affbcce793c10,33,43),(0x24b8be5aadf18c5ce2e4,33,45),(0x86c1635b84607ea862bc,33,52),(0x1221bbddf799c36bd740,33,56),(0x384e597fc912990d3e58,35,42),(0x1b942f63b3beee9e2203c,35,58),(0x3aceea33144eb545d00,38,49),(0x3fdcecb530f3e39f5f9a4,39,45),(0x1bcccea85783c0a0c73,40,43),(0x15964e6c861b9e2f1a6a,40,48),(0xc3062637775a89372b2,41,56),(0x6358bec96f293de25df,43,44),(0xb9adee648a5454ec2eb,43,46),(0x2402310612b13e585f6b,43,47),(0xea586c5a6932faeb609,43,49),(0x82365cd847a45bf8725,43,52),(0x1d5d30fa91dc08a06df8,43,56),(0x436d018047d5ef7552238,45,45),(0x28e9fac414c5553722b4,45,49),(0x6413b935d98cf6126c32e,45,50),(0x149fe217081a146d8b7bc,46,47),(0x3c68da91e3b95249d8262,46,53),(0x29569a07bb26998277c8,46,59),(0xff01caff7ce58571dfa0,47,47),(0x1f22e0e75ef263ce89cf0,47,49),(0x3b71d243805c00e8c87de,47,56),(0x29658bf4b0eab1b993b8c,47,59),(0x2071608cd5bd8b1b83136,49,58),(0x66e66a30d31bf3b42baa,52,52),(0x556aace64cba838cec6ac,57,57),(0x664e7b0598607f456890,57,58),(0x69f33c16becc45d8db48,59,59)]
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
theorem conclusion : AffineWireTree.Solves t3510 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3510

namespace W113Vega13.C08.N3511
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3511
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3511.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x70749521435e37f94,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x2787c23b17a8db0b4c,0x1000100111200,[.raw 2 0x1fdf57f 25 0x130020a3a0f3814370f320a31052e02210a1b080e14013715]⟩,⟨2,0x1d0c3f7e1b8ef56c88,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13002013502]⟩,⟨2,0x65bfc36d45c92272c,0x1001100111200,[.raw 2 0x1f5f57f 19 0x53a053405310a30021d0418040e0f0f013202]⟩,⟨2,0x11a343ec833d590a78,0x20110101100,[.raw 2 0x3fd775f 8 0x13902012e020c04]⟩,⟨2,0x2096ca8acc9ea36318,0x121001010011,[.raw 2 0x377ddf5 10 0x12e0201380136013006]⟩,⟨2,0x803945dc282f38b5c,0x121001011011,[.raw 2 0x377dd75 10 0x1380130012e06013602]⟩,⟨2,0x1f284e4b60a0bbc44c,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x45a7af53bd1ad670c,0x110101020011,[.raw 2 0x35ddff5 12 0x12e02240401380137013006]⟩,⟨2,0x493914a6dc63d88b0,0x110100201110,[.raw 2 0x35dff57 30 0x131020104323a323932371936322f192d022b022832190a17280e01c817]⟩,⟨2,0x192d2671e044644dc,0x1020110101100,[.raw 2 0x1fd775f 10 0x1380136013006012e02]⟩,⟨2,0x9c664fb4bc89bb2dc,0x110011000211,[.raw 2 0x35f5ff5 19 0x13202053a053405310a30021d0418040e0f0f]⟩,⟨2,0x364679f9b7d361de8,0x110011001211,[.raw 2 0x35f5f75 14 0x138013201300601330130012d06]⟩,⟨2,0x22c18c8edb46f05a0,0x1110110200110,[.raw 2 0x15d7fd7 17 0x53705360532021d021306100f0d013a02]⟩,⟨2,0x5e7daebdb80e81f54,0x102101011001,[.raw 2 0x37ddd7d 10 0x1380130012d06013302]⟩,⟨2,0x1f992785b9c7a8acc,0x1001211001,[.raw 2 0x3f7dd7d 17 0x13a02053705360532021d021306100f0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3511.length) := [(0x2358f67b88ca195d6,13,43),(0x3eaf2e397c0ed89020,13,47),(0x52e32050eb99c112b4,13,56),(0x8df71ab60c35d54ac,13,58),(0x52d5dbd224beaa1520,14,14),(0x40dc45111f5a0a33c,14,43),(0x1e44e6b55ea7c791b0,14,47),(0xaf82a3e086a12f1b4,14,49),(0xd498fed650ed30300,14,56),(0x52e6068b4ed0eed8a8,14,58),(0x2f4f21b4214f3457a0,16,47),(0x27d5d26e9d5230ca40,16,48),(0x4a688bbb2c29bf3930,16,50),(0x24f2f60bfcf2858654,17,45),(0x4f33e897c7b0e04dec,17,47),(0x258d745bef686e1d6c,17,52),(0x289d22582b70066cc,17,58),(0x45889d276efc43b9c8,18,35),(0x108c09a3699022614,18,43),(0x2ed7ae90a28ebf72c0,18,48),(0x43649cea8de4a348cc,18,50),(0xe69f8b1490071bb94,18,58),(0x34e09a6f7a68d1a43c,20,52),(0x1778686f23d69f4ab4,21,52),(0x107a9684c549b1ddac,22,48),(0x67f9a7690b0bdd120,22,50),(0xdcbe434d394660300,23,58),(0x1a505463598f9a99c,24,45),(0x4f711263b6d213ca8,24,52),(0x2a85cfc5b0292f4c8,25,25),(0x523973ea0db529558,25,26),(0x38485a08b4d982aae8,25,45),(0x15ea03da7b9e729104,25,49),(0x1721649d9a1014cd48,25,56),(0x2d1765e957f760a79c,25,58),(0x185c2fcfc85299c3c8,26,58),(0x1fc936493ba1ce7a80,27,45),(0x1ed466f49253056570,27,52),(0x7aeb6649fc0a675aa8,27,58),(0x120e62cfa3947c26c0,29,29),(0xb839a51e2f45bcdfc,29,45),(0x3b98a246aef8dabde4,29,48),(0xb94f9a3a32a2306f8,29,52),(0x1a02ece9aabc13b744,29,57),(0x2c764bca53f0fc4f20,30,36),(0x17bf2ffe517e8c4928,30,45),(0x6bfb4ac95d6d40a204,31,49),(0x5c4fa452b73673fb0,31,50),(0x47e67c49073ecc5838,33,45),(0x1ee677e3cf8150580,33,49),(0x107b295c740fbd830c,33,52),(0x2e03c2c2000e2e05f8,33,56),(0x18b4fe9db62091a2298,36,50),(0x151917881724478f5c0,36,55),(0x1a7f62f5457d196e0,38,52),(0x785e0262a3549c822,38,58),(0x4aa9b071dd92c2b72,40,48),(0x82e26d72450bf22,42,48),(0x1cedb5a2847e28870,42,49),(0x8123af74c050cbcc6,42,50),(0x1af22a30b8de1d284,42,58),(0x6daa4612bcc87478,43,43),(0x687fae273479bcce4,43,45),(0x14f3a8cff918a13096,43,47),(0x13d75c4b2f358c4af6,43,48),(0x6f20b21e6481f1393,43,49),(0x586d2f6e6461fb96d,43,52),(0xd078c6278fcb4b239,43,53),(0x6b2eaa56da05f3b31,43,55),(0xfcde302e1da98049d,43,56),(0xb9a48e4d1b45227b,43,58),(0x43667708174f1de0ae,45,45),(0x3a0d01c0214828a2e0,47,47),(0x8aa2b870a5efb6adbe,47,49),(0xc383cfd8ec54c78626,47,56),(0x2f755dd0cb74bb8722,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3511 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3511

namespace W113Vega13.C08.N3512
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3512
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3512.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1f09d1cc2c1b7edf3a9a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020132020904]⟩,⟨2,0xd91687617b5082a9b88,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,0x4688cf3beb94163d3090,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13002013502]⟩,⟨2,0x2f8ad89d4995a2611b72,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020136020304]⟩,⟨2,0x15781d341cb1d9c5291c,0x110011000211,[.raw 2 0x35f5ff5 8 0x132020130020904]⟩,⟨2,0x277ae5d5ad3fa42ecbbc,0x110011001211,[.raw 2 0x35f5f75 12 0x13202030401330130012d06]⟩,⟨2,0x10763a2918d021724aae,0x1101001210001,[.raw 2 0x177ddfd 12 0x1350130012d022308012702]⟩,⟨2,0xd929cd9885a5c0c6a52,0x110101001012,[.raw 2 0x35ddf77 21 0x137020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x1c6d90611addcb7d90c6,0x110100201100,[.raw 2 0x35dff5f 26 0x13102012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x12272ca6944c2b1de7ce,0x1101201010001,[.raw 2 0x177ddfd 10 0x1350130012d06012702]⟩,⟨2,0x6407db636f33f39c0a4,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013102]⟩,⟨2,0x753c2bdc14b047576e6,0x1001010110102,[.raw 2 0x1f775df 21 0xd2b072a012602ac230a1a78183c0e02c50f013702]⟩,⟨2,0xfe1e0b148001fdfe95a,0x120101011001,[.raw 2 0x37ddd7d 11 0x1937012b01261907013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3512.length) := [(0xb751c7537dad3e3ca900,3,13),(0x81fba7d30cf055921710,3,16),(0x15bb8fea613ddf65ebf8,3,40),(0x160f5d4aceb0a695d92,3,41),(0x3c254493ad58caf15e,3,42),(0x15caefe92c8caf5cb864,7,43),(0x19d44708225c45c35c188,11,48),(0xd6bc6e0f35f05c38c8c,13,13),(0x4770bb5474a616ff8068,13,35),(0xca4515307ff6205758,13,38),(0x18c87860a1af00fb40e,13,43),(0x33fade0df44a297e1896,13,47),(0x30228cacb58e71c01d2c,13,49),(0x43668bf0483ad76bb54a,13,55),(0x47156ad122ec4f54eb8c,14,14),(0x1e70946177aa4c44fbf68,14,35),(0x54d39d408400d53da9e,14,52),(0x689f8d3f546e23c64034,14,55),(0x19bfa870d77ebb51224c,15,35),(0x1990cd09483e9a50d0f6,15,49),(0xe6be87c6a8a9e65751c,16,35),(0x3f074ac3683ee2d4a2,16,43),(0x801680447fc9a86bb79e,16,48),(0x1a3cb4a92d7774221ff0,17,35),(0x2ff4806ecd936b9c01be,17,45),(0x2afe11980187426a6be6,17,52),(0x8dca64b7bfd0511a8514,18,35),(0xe30e71c24c2df3d1ec8,18,50),(0x3f2ee06e28bb305773a0,19,35),(0x9409ec6074a2432f3a6,21,44),(0x4029af662f83ff9347c,23,50),(0x32e19546ad8e0a44ff30,24,39),(0x1e94f4ccbaf5874146da,24,45),(0x1b8683e4c75150f1586,24,52),(0x3b22309153890ae7e8d8,25,25),(0x362330a2b2143ff28dc,25,27),(0x6f751fa6ccb29dfa0d8,25,31),(0x148acf065af62e4c718,25,32),(0xd7f5e4b26048f7b817c,25,33),(0x4052ec568f49f44ae928,25,39),(0x43cf4d33498206335c10,25,44),(0x35bd57bc7e7469fb64fa,25,45),(0x506619d6cd56612d0060,25,50),(0x2d0d848d1dd9d505b37e,26,55),(0x26ec865da19eade6c6cc,27,45),(0xa3424a16e4ffe2b32f0,27,52),(0x3997da42d21f2a740d06,29,44),(0xbc7157b5b8da4a7db4,29,45),(0x320fa6d84fab2ca26af6,29,52),(0x93147fd5aa97c0812b1c,30,49),(0x4099bea2d4f04b60b14c,30,54),(0x60962153716b6d33bd4a,30,55),(0x2f0bd171a2c7504c5e40,31,35),(0x1675a9b8b9cce4dbaf66,32,45),(0xb47c9194070395bc8da,32,47),(0x88f9b7ca445cf4fa01c8,33,35),(0xb720118475bfab971942,33,45),(0x4c4ff91c309a112676b2,33,55),(0x17d76800ad6a4e742c6,35,38),(0x535b23455e5d38f4708,35,47),(0x522b3c196bd8b931c6,38,49),(0x91f6cb2dd1cb34622a2,38,55),(0x957dd969b8e7945d4fe5,39,39),(0x4766fca46322aee28dd9,39,45),(0x1929df2d9d08e8bd06,40,43),(0x7b40f19229c6ff26d38,40,46),(0xa373279e6087c1361ba,42,50),(0x7e61c6c28b8aa073f9,43,43),(0xeb5049a80568ab02769,43,47),(0xd08b87e4075350116b6,43,49),(0x14e1051c64f614ebb069,43,53),(0x25f4a53aa18af238496,43,54),(0x6d050ba4778c0ab58df5,46,52),(0x1eed461670ad8a134037,47,47),(0xa631da6e1fe89038fcd4,47,49),(0x47250ae223cabae0f702,48,53),(0x9b6f365af395ba7f203,50,54),(0x17ad26dd2c0f2b0f7c72a,50,55)]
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
theorem conclusion : AffineWireTree.Solves t3512 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3512

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve3512 : AffineWireTree.Solves t3512 goal := N3512.conclusion
theorem solve3511 : AffineWireTree.Solves t3511 goal := N3511.conclusion
theorem solve3510 : AffineWireTree.Solves t3510 goal := N3510.conclusion
theorem solve3509 : AffineWireTree.Solves t3509 goal := N3509.conclusion
theorem solve3508 : AffineWireTree.Solves t3508 goal := AffineWireTree.combine t3508 l3508 goal solve3509 solve3510
theorem solve3507 : AffineWireTree.Solves t3507 goal := AffineWireTree.combine t3507 l3507 goal solve3508 solve3511
theorem solve3506 : AffineWireTree.Solves t3506 goal := N3506.conclusion
theorem solve3505 : AffineWireTree.Solves t3505 goal := N3505.conclusion
theorem solve3504 : AffineWireTree.Solves t3504 goal := N3504.conclusion
theorem solve3503 : AffineWireTree.Solves t3503 goal := N3503.conclusion
theorem solve3502 : AffineWireTree.Solves t3502 goal := AffineWireTree.combine t3502 l3502 goal solve3503 solve3504
theorem solve3501 : AffineWireTree.Solves t3501 goal := AffineWireTree.combine t3501 l3501 goal solve3502 solve3505
theorem solve3500 : AffineWireTree.Solves t3500 goal := AffineWireTree.combine t3500 l3500 goal solve3501 solve3506
theorem solve3499 : AffineWireTree.Solves t3499 goal := N3499.conclusion
theorem solve3498 : AffineWireTree.Solves t3498 goal := N3498.conclusion
theorem solve3497 : AffineWireTree.Solves t3497 goal := N3497.conclusion
theorem solve3496 : AffineWireTree.Solves t3496 goal := AffineWireTree.combine t3496 l3496 goal solve3497 solve3498
theorem solve3495 : AffineWireTree.Solves t3495 goal := N3495.conclusion
theorem solve3494 : AffineWireTree.Solves t3494 goal := AffineWireTree.combine t3494 l3494 goal solve3495 solve3496
theorem solve3493 : AffineWireTree.Solves t3493 goal := AffineWireTree.combine t3493 l3493 goal solve3494 solve3499
theorem solve3492 : AffineWireTree.Solves t3492 goal := N3492.conclusion
theorem solve3491 : AffineWireTree.Solves t3491 goal := AffineWireTree.combine t3491 l3491 goal solve3492 solve3493
theorem solve3490 : AffineWireTree.Solves t3490 goal := N3490.conclusion
theorem solve3489 : AffineWireTree.Solves t3489 goal := AffineWireTree.combine t3489 l3489 goal solve3490 solve3491
theorem solve3488 : AffineWireTree.Solves t3488 goal := AffineWireTree.combine t3488 l3488 goal solve3489 solve3500
theorem solve3487 : AffineWireTree.Solves t3487 goal := AffineWireTree.combine t3487 l3487 goal solve3488 solve3507
theorem solve3486 : AffineWireTree.Solves t3486 goal := N3486.conclusion
theorem solve3485 : AffineWireTree.Solves t3485 goal := N3485.conclusion
theorem solve3484 : AffineWireTree.Solves t3484 goal := N3484.conclusion
theorem solve3483 : AffineWireTree.Solves t3483 goal := N3483.conclusion
theorem solve3482 : AffineWireTree.Solves t3482 goal := AffineWireTree.combine t3482 l3482 goal solve3483 solve3484
theorem solve3481 : AffineWireTree.Solves t3481 goal := AffineWireTree.combine t3481 l3481 goal solve3482 solve3485
theorem solve3480 : AffineWireTree.Solves t3480 goal := N3480.conclusion
theorem solve3479 : AffineWireTree.Solves t3479 goal := N3479.conclusion
theorem solve3478 : AffineWireTree.Solves t3478 goal := AffineWireTree.combine t3478 l3478 goal solve3479 solve3480
theorem solve3477 : AffineWireTree.Solves t3477 goal := N3477.conclusion
theorem solve3476 : AffineWireTree.Solves t3476 goal := AffineWireTree.combine t3476 l3476 goal solve3477 solve3478
theorem solve3475 : AffineWireTree.Solves t3475 goal := N3475.conclusion
theorem solve3474 : AffineWireTree.Solves t3474 goal := AffineWireTree.combine t3474 l3474 goal solve3475 solve3476
theorem solve3473 : AffineWireTree.Solves t3473 goal := AffineWireTree.combine t3473 l3473 goal solve3474 solve3481
theorem solve3472 : AffineWireTree.Solves t3472 goal := AffineWireTree.combine t3472 l3472 goal solve3473 solve3486
theorem solve3471 : AffineWireTree.Solves t3471 goal := AffineWireTree.combine t3471 l3471 goal solve3472 solve3487
theorem solve3470 : AffineWireTree.Solves t3470 goal := AffineWireTree.combine t3470 l3470 goal solve3471 solve3512
theorem solve3469 : AffineWireTree.Solves t3469 goal := N3469.conclusion
theorem solve3468 : AffineWireTree.Solves t3468 goal := N3468.conclusion
theorem solve3467 : AffineWireTree.Solves t3467 goal := N3467.conclusion
theorem solve3466 : AffineWireTree.Solves t3466 goal := AffineWireTree.combine t3466 l3466 goal solve3467 solve3468
theorem solve3465 : AffineWireTree.Solves t3465 goal := AffineWireTree.combine t3465 l3465 goal solve3466 solve3469
theorem solve3464 : AffineWireTree.Solves t3464 goal := AffineWireTree.combine t3464 l3464 goal solve3465 solve3470
theorem solve3463 : AffineWireTree.Solves t3463 goal := N3463.conclusion
theorem solve3462 : AffineWireTree.Solves t3462 goal := N3462.conclusion
theorem solve3461 : AffineWireTree.Solves t3461 goal := AffineWireTree.combine t3461 l3461 goal solve3462 solve3463
theorem solve3460 : AffineWireTree.Solves t3460 goal := N3460.conclusion
theorem solve3459 : AffineWireTree.Solves t3459 goal := AffineWireTree.combine t3459 l3459 goal solve3460 solve3461
theorem solve3458 : AffineWireTree.Solves t3458 goal := AffineWireTree.combine t3458 l3458 goal solve3459 solve3464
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
    have v3357 : Valid t3357 x := by
      refine push_valid 38 t3356 ⟨l3356, false⟩ x v3356 ?_
      change 0 ≤ evalLinear l3356 x
      rw [e3356]
      exact hpos 4412 (by decide)
    have e3357 : evalLinear l3357 x = signedMass w 4819 := eval_mask w 4819 l3357 (by decide +kernel)
    have v3453 : Valid t3453 x := by
      refine push_valid 38 t3357 ⟨negLinear l3357, true⟩ x v3357 ?_
      change 0 < evalLinear (negLinear l3357) x
      rw [evalLinear_neg, e3357]
      exact neg_pos.mpr (hneg 4819 (by decide))
    have e3453 : evalLinear l3453 x = signedMass w 4920 := eval_mask w 4920 l3453 (by decide +kernel)
    have v3455 : Valid t3455 x := by
      refine push_valid 38 t3453 ⟨negLinear l3453, true⟩ x v3453 ?_
      change 0 < evalLinear (negLinear l3453) x
      rw [evalLinear_neg, e3453]
      exact neg_pos.mpr (hneg 4920 (by decide))
    have e3455 : evalLinear l3455 x = signedMass w 2393 := eval_mask w 2393 l3455 (by decide +kernel)
    have v3457 : Valid t3457 x := by
      refine push_valid 38 t3455 ⟨negLinear l3455, true⟩ x v3455 ?_
      change 0 < evalLinear (negLinear l3455) x
      rw [evalLinear_neg, e3455]
      exact neg_pos.mpr (hneg 2393 (by decide))
    have e3457 : evalLinear l3457 x = signedMass w 4922 := eval_mask w 4922 l3457 (by decide +kernel)
    have v3458 : Valid t3458 x := by
      refine push_valid 38 t3457 ⟨l3457, false⟩ x v3457 ?_
      change 0 ≤ evalLinear l3457 x
      rw [e3457]
      exact hpos 4922 (by decide)
    exact solve3458 x (fun j => hw.nonneg _) (weights_mass w hw) v3458
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := W113Vega13.PhysicalCase.solution
