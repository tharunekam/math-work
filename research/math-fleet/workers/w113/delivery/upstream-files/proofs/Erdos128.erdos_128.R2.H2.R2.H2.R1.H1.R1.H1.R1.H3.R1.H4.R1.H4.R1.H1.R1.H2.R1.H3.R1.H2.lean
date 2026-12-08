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
def t3513 := AffineClosure.negative t3457 l3457
def l3513 : Linear 13 := ![-1,-1,1,1,-1,1,1,1,1,-1,-1,-1,1]
def t3514 := AffineClosure.positive t3513 l3513
def l3514 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t3515 := AffineClosure.positive t3514 l3514
def l3515 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t3516 := AffineClosure.positive t3515 l3515
def l3516 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3517 := AffineClosure.positive t3516 l3516
def t3518 := AffineClosure.negative t3516 l3516
def l3518 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t3519 := AffineClosure.positive t3518 l3518
def t3520 := AffineClosure.negative t3518 l3518
def t3521 := AffineClosure.negative t3515 l3515
def l3521 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t3522 := AffineClosure.positive t3521 l3521
def l3522 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t3523 := AffineClosure.positive t3522 l3522
def t3524 := AffineClosure.negative t3522 l3522
def l3524 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t3525 := AffineClosure.positive t3524 l3524
def l3525 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t3526 := AffineClosure.positive t3525 l3525
def t3527 := AffineClosure.negative t3525 l3525
def l3527 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t3528 := AffineClosure.positive t3527 l3527
def t3529 := AffineClosure.negative t3527 l3527
def t3530 := AffineClosure.negative t3524 l3524
def t3531 := AffineClosure.negative t3521 l3521
def l3531 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t3532 := AffineClosure.positive t3531 l3531
def l3532 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t3533 := AffineClosure.positive t3532 l3532
def t3534 := AffineClosure.negative t3532 l3532
def t3535 := AffineClosure.negative t3531 l3531
def l3535 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t3536 := AffineClosure.positive t3535 l3535
def l3536 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t3537 := AffineClosure.positive t3536 l3536
def t3538 := AffineClosure.negative t3536 l3536
def t3539 := AffineClosure.negative t3535 l3535
def t3540 := AffineClosure.negative t3514 l3514
def l3540 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t3541 := AffineClosure.positive t3540 l3540
def l3541 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3542 := AffineClosure.positive t3541 l3541
def t3543 := AffineClosure.negative t3541 l3541
def l3543 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t3544 := AffineClosure.positive t3543 l3543
def t3545 := AffineClosure.negative t3543 l3543
def l3545 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t3546 := AffineClosure.positive t3545 l3545
def t3547 := AffineClosure.negative t3545 l3545
def l3547 : Linear 13 := ![-1,1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t3548 := AffineClosure.positive t3547 l3547
def t3549 := AffineClosure.negative t3547 l3547
def t3550 := AffineClosure.negative t3540 l3540
def l3550 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t3551 := AffineClosure.positive t3550 l3550
def l3551 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t3552 := AffineClosure.positive t3551 l3551
def t3553 := AffineClosure.negative t3551 l3551
def l3553 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t3554 := AffineClosure.positive t3553 l3553
def t3555 := AffineClosure.negative t3553 l3553
def l3555 : Linear 13 := ![-1,-1,1,-1,1,1,1,-1,1,-1,-1,-1,1]
def t3556 := AffineClosure.positive t3555 l3555
def l3556 : Linear 13 := ![-1,-1,1,-1,-1,1,1,1,1,-1,-1,-1,1]
def t3557 := AffineClosure.positive t3556 l3556
def l3557 : Linear 13 := ![-1,1,-1,-1,1,1,1,-1,1,1,-1,-1,1]
def t3558 := AffineClosure.positive t3557 l3557
def l3558 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t3559 := AffineClosure.positive t3558 l3558
def l3559 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t3560 := AffineClosure.positive t3559 l3559
def t3561 := AffineClosure.negative t3559 l3559
def t3562 := AffineClosure.negative t3558 l3558
def t3563 := AffineClosure.negative t3557 l3557
def t3564 := AffineClosure.negative t3556 l3556
def l3564 : Linear 13 := ![-1,1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t3565 := AffineClosure.positive t3564 l3564
def l3565 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t3566 := AffineClosure.positive t3565 l3565
def l3566 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t3567 := AffineClosure.positive t3566 l3566
def t3568 := AffineClosure.negative t3566 l3566
def t3569 := AffineClosure.negative t3565 l3565
def l3569 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t3570 := AffineClosure.positive t3569 l3569
def t3571 := AffineClosure.negative t3569 l3569
def t3572 := AffineClosure.negative t3564 l3564
def t3573 := AffineClosure.negative t3555 l3555
def t3574 := AffineClosure.negative t3550 l3550
def t3575 := AffineClosure.negative t3513 l3513
def l3575 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t3576 := AffineClosure.positive t3575 l3575
def l3576 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3577 := AffineClosure.positive t3576 l3576
def t3578 := AffineClosure.negative t3576 l3576
def t3579 := AffineClosure.negative t3575 l3575
def l3579 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3580 := AffineClosure.positive t3579 l3579
def l3580 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t3581 := AffineClosure.positive t3580 l3580
def t3582 := AffineClosure.negative t3580 l3580
def t3583 := AffineClosure.negative t3579 l3579
def l3583 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t3584 := AffineClosure.positive t3583 l3583
def l3584 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,1]
def t3585 := AffineClosure.positive t3584 l3584
def t3586 := AffineClosure.negative t3584 l3584
def t3587 := AffineClosure.negative t3583 l3583
def l3587 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t3588 := AffineClosure.positive t3587 l3587
def l3588 : Linear 13 := ![-1,1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t3589 := AffineClosure.positive t3588 l3588
def l3589 : Linear 13 := ![-1,-1,1,-1,1,1,1,-1,1,-1,-1,-1,1]
def t3590 := AffineClosure.positive t3589 l3589
def l3590 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t3591 := AffineClosure.positive t3590 l3590
def t3592 := AffineClosure.negative t3590 l3590
def t3593 := AffineClosure.negative t3589 l3589
def t3594 := AffineClosure.negative t3588 l3588
def t3595 := AffineClosure.negative t3587 l3587
end W113Vega13.C08

namespace W113Vega13.C08.N3517
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3517
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3517.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,32485,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x341b2,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0x2aabe,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x138020131020704]⟩,⟨2,10823,0x111001020011,[.raw 2 0x357dff5 8 0x12e020130020704]⟩,⟨2,0x27e69,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,65748,0x1000110121100,[.raw 2 0x1fd775f 8 0x130020704012e02]⟩,⟨2,0x257f5,0x100101211001,[.raw 2 0x37ddd7d 28 0x196373235323401c831322c072b02281e1e3c19321202c515013302]⟩,⟨2,31062,0x110100201100,[.raw 2 0x35dff5f 23 0x1310201290521051e0a1a2019051705150511050d6913]⟩,⟨2,16839,0x210100101100,[.raw 2 0x3ddf75f 8 0x131020138020704]⟩,⟨2,0x1d7c0,0x110011000211,[.raw 2 0x35f5ff5 8 0x132020130020904]⟩,⟨2,17045,0x1012010101110,[.raw 2 0x1df7757 8 0x133020304012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3517.length) := [(3766,0,0),(8017,0,1),(8071,0,2),(7315,0,3),(7327,0,4),(7406,0,5),(7597,0,6),(7415,0,7),(7439,0,8),(7611,0,9),(7458,0,10),(7246,0,11),(7231,0,12),(3599,1,1),(7272,1,2),(7488,1,3),(8092,1,4),(7573,1,5),(7638,1,6),(7476,1,7),(7594,1,8),(7658,1,9),(7375,1,10),(7275,1,11),(7208,1,12),(3704,2,2),(7542,2,3),(7947,2,4),(7591,2,5),(7619,2,6),(7430,2,7),(7595,2,8),(7656,2,9),(7413,2,10),(7280,2,11),(7316,2,12),(3847,3,3),(7347,3,4),(7692,3,5),(7633,3,6),(7665,3,7),(7688,3,8),(7628,3,9),(7643,3,10),(7634,3,11),(7682,3,12),(0x133e76,3,13),(0x6bbc3,3,14),(0x29d86,3,16),(0x14f0b2,3,24),(0x432ee,3,29),(0x1ed1f,3,31),(0x40d05,3,33),(31293,3,43),(0x122b62,3,49),(0x3980d,3,52),(0xdee3e,3,54),(0x1a723,3,56),(3653,4,4),(7321,4,5),(7410,4,6),(7500,4,7),(7313,4,8),(7362,4,9),(7574,4,10),(7600,4,11),(7534,4,12),(3829,5,5),(7577,5,6),(7604,5,7),(7625,5,8),(7587,5,9),(7601,5,10),(7647,5,11),(7769,5,12),(3751,6,6),(7502,6,7),(7545,6,8),(7550,6,9),(7548,6,10),(7544,6,11),(7770,6,12),(0x21bdad,6,45),(3827,7,7),(7571,7,8),(7502,7,9),(7623,7,10),(7737,7,11),(7788,7,12),(3810,8,8),(7548,8,9),(7637,8,10),(7682,8,11),(7792,8,12),(3777,9,9),(7553,9,10),(7587,9,11),(7748,9,12),(3811,10,10),(7675,10,11),(7617,10,12),(3860,11,11),(7587,11,12),(3715,12,12),(0x126791,12,35),(0x288d8,12,43),(29384,13,43),(2380,16,43),(72215,22,25),(0x3b0e0,22,35),(0x8351f,22,46),(0x69be8,22,55),(0x1a9fe,24,29),(56300,24,43),(31741,24,45),(0x7eec5,24,49),(0xa0f15,24,53),(1905,25,25),(0x5b331,25,35),(0x4d693,25,39),(0x52fbe,25,45),(22943,25,46),(0xce2a6,25,52),(0x10a230,25,55),(0x5db24,26,53),(0x34627,29,35),(0x684f7,29,39),(0x1afd5,29,44),(0x838e3,29,46),(0x680b1,29,52),(23159,31,55),(0x5416e,35,36),(35718,35,40),(47176,35,43),(0x17512b,35,49),(26030,39,45),(0x3c57e,39,47),(0x28c03c,39,49),(0x16f344,39,53),(0xb03a8,39,56),(881,40,43),(43874,40,46),(10662,40,52),(7777,40,54),(43095,40,55),(3934,43,47),(37014,43,49),(50756,43,51),(69351,43,52),(17923,43,56),(0xd0126,44,47),(0xf7910,45,46),(53749,45,52),(0xf44a3,45,54),(0x11f505,45,55),(0xb3941,46,49),(0x14ae51,46,53),(0x170e2e,46,56),(0xb04ba,47,52),(0x1cf15e,48,49),(0x2f2513,48,56),(0x38f812,49,52),(0x32a880,49,55),(0xf1966,51,53),(0x110905,52,52),(0x10daf6,52,53),(0x2d86b3,52,55),(0x4536d,52,56),(0x206863,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(200,![31,20,40,0,-25,5,19,-22,7,23,-14,-39,-15]),(472,![16,35,19,0,-14,-16,-25,-15,-23,-25,2,17,40])]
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
theorem conclusion : AffineWireTree.Solves t3517 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3517

namespace W113Vega13.C08.N3519
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3519
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3519.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,21263,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,27640,0x1101201010011,[.raw 2 0x177ddf5 12 0x1370133012d020c08013802]⟩,⟨2,0x2038b,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020138020c04]⟩,⟨2,0x30ecd,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020132020904]⟩,⟨2,81972,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,90393,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020133020304]⟩,⟨2,59927,0x100101211001,[.raw 2 0x37ddd7d 28 0x196373235323401c831322c072b02281e1e3c19321202c515013302]⟩,⟨2,84955,0x20110101100,[.raw 2 0x3fd775f 8 0x13802012e020c04]⟩,⟨2,23845,0x10210101100,[.raw 2 0x3df775f 12 0x1380201370133012d020c08]⟩,⟨2,37375,0x110100201100,[.raw 2 0x35dff5f 26 0x13102012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,48331,0x1001010121100,[.raw 2 0x1f7775f 10 0x139020304012e022404]⟩,⟨2,97112,0x110011001211,[.raw 2 0x35f5f75 10 0x1320203040136020904]⟩,⟨2,18274,0x1012010101110,[.raw 2 0x1df7757 8 0x133020304012d02]⟩,⟨2,13838,0x1010210100110,[.raw 2 0x1df77d7 10 0x133022404012d020304]⟩,⟨2,62699,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3519.length) := [(2389,0,0),(3788,0,1),(4331,0,2),(4375,0,3),(4669,0,4),(4069,0,5),(4086,0,6),(4525,0,7),(3796,0,8),(4386,0,9),(4218,0,10),(5128,0,11),(4954,0,12),(1725,1,1),(3477,1,2),(4433,1,3),(5039,1,4),(4385,1,5),(3872,1,6),(4985,1,7),(4416,1,8),(3022,1,9),(5088,1,10),(4978,1,11),(4644,1,12),(1619,2,2),(4367,2,3),(5578,2,4),(4268,2,5),(2639,2,6),(4842,2,7),(3555,2,8),(3065,2,9),(4667,2,10),(5795,2,11),(5157,2,12),(2228,3,3),(4421,3,4),(4405,3,5),(4446,3,6),(4419,3,7),(4442,3,8),(4406,3,9),(4390,3,10),(4432,3,11),(0x47f40,3,12),(0x1e37a5,3,13),(0xdcf32,3,20),(0xd222d,3,24),(0x70b27,3,25),(11836,3,26),(0x15ae0b,3,34),(12473,3,40),(6141,3,43),(0x3982e9,3,48),(1439,4,4),(4544,4,5),(6275,4,6),(4198,4,7),(4909,4,8),(5485,4,9),(4177,4,10),(3835,4,11),(3801,4,12),(2049,5,5),(4459,5,6),(4464,5,7),(4223,5,8),(3599,5,9),(4989,5,10),(4861,5,11),(4956,5,12),(1398,6,6),(4897,6,7),(4218,6,8),(4044,6,9),(4962,6,10),(4090,6,11),(4330,6,12),(2101,7,7),(4695,7,8),(5035,7,9),(4295,7,10),(3561,7,11),(4015,7,12),(2176,8,8),(3836,8,9),(5264,8,10),(4596,8,11),(4671,8,12),(2031,9,9),(4974,9,10),(5326,9,11),(5276,9,12),(2157,10,10),(2894,10,11),(3310,10,12),(2112,11,11),(4308,11,12),(2017,12,12),(0x70503b,12,35),(0x507fc,12,48),(0x1cb3c2,12,52),(0x1ace86,12,55),(0x63ef3,16,54),(0x1f57e,18,55),(0xcd47c,20,35),(46663,21,55),(0x80878,22,35),(84640,22,44),(0x92026,22,52),(2963,22,55),(28861,24,48),(3893,25,25),(0x2b7b1,25,45),(0x18ba4,25,46),(21718,25,48),(0x4d644,25,52),(0xb25b3,25,57),(37652,29,44),(0x2d4ce,33,55),(0x26be0,34,48),(30864,35,40),(0x75f36,35,45),(0x38fce,35,49),(0x364414,35,55),(0xd2961,36,55),(0x1a09b,39,49),(0x6d32c,39,53),(26100,40,52),(59193,40,55),(28413,42,55),(30813,43,44),(6001,43,47),(9014,43,55),(61624,43,57),(0x766c7,44,45),(0x146b55,44,49),(0xc5e8f,44,53),(0x207e71,45,46),(0x74ced,45,48),(89870,45,54),(11678,45,57),(0x23bc7,46,47),(0x44eb1,46,49),(0xaf76b,46,53),(0x1ba76,47,48),(0xc6d86,47,57),(0x1d2895,49,52),(0x16fafc,49,55),(0x9dd9c,49,56),(0x1a5829,49,57),(0x83c9e,50,53),(0x109d5c,52,55),(21707,53,56),(0x8c86c,53,57),(0xea153,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(33,![11,27,40,0,-37,13,33,-16,19,35,-23,-27,-23]),(76,![21,-8,38,0,-7,-12,-22,-24,-17,3,-39,39,40]),(42351,![0,1,-1,0,3,1,-4,-1,1,1,-2,-2,-1]),(30,![1,7,-5,0,27,13,-40,-12,11,14,-20,-23,-7]),(0x1befe,![1,2,1,0,-4,2,2,2,1,1,-3,-1,-1]),(935,![6,7,36,0,-3,-23,1,-24,-8,2,-14,13,40]),(1333,![25,-9,7,0,-16,-4,19,20,-40,-30,14,20,-8]),(44,![19,-20,-13,0,9,-19,16,9,-10,40,-6,-3,2]),(2652,![4,40,-10,0,1,-1,-5,-4,-19,14,17,-3,1])]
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
theorem conclusion : AffineWireTree.Solves t3519 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3519

namespace W113Vega13.C08.N3520
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3520
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3520.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1b34dc66f8659fb7cd4b94,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020132020904]⟩,⟨2,0xf50b3b19825b870b741f6,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,0x18ff91189c46c83641fa84,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020138020c04]⟩,⟨2,0x92c775387519a7f9b963a,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xffef77cdd17f2aa340b42,0x110101001012,[.raw 2 0x35ddf77 21 0x139020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x726972c6980fb72a19bce,0x20110101100,[.raw 2 0x3fd775f 8 0x13802012e020c04]⟩,⟨2,0x8500bfb48b6cac29c674c,0x10110201100,[.raw 2 0x3dd7f5f 14 0x1380201370133012d0223020c0a]⟩,⟨2,0x469e098d2ae52b7fc9ac8,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x19187be5e2b45e31643002,0x110011000211,[.raw 2 0x35f5ff5 8 0x132020130020904]⟩,⟨2,0x99bfe83df4b095da21a8,0x1101001210011,[.raw 2 0x177ddf5 14 0x1370133012d0223020c0a013802]⟩,⟨2,0x335fb3805075700c33b86,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020133020304]⟩,⟨2,0x3a0653957b90924ca9dbc,0x1001010110102,[.raw 2 0x1f775df 21 0xd2b072a012602ac230a1a78183c0e02c50f013902]⟩,⟨2,0x3adc8aa33d18a53f451a8,0x1001210110100,[.raw 2 0x1f775df 27 0x7d367d337d324b2d022b05290226141b01aa18141303a915013902]⟩,⟨2,0x2ffaf5f1956ecd0d97c2a,0x1010010200111,[.raw 2 0x1df7fd5 23 0x1439143614341433012b0819081602150a102d13012c02]⟩,⟨2,0x81beef977c3bde136b3f2,0x110100201100,[.raw 2 0x35dff5f 26 0x13102012901260a210a1e141a40190a170a150a130a0d01d215]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3520.length) := [(0x82a0967235ff4966391014,3,13),(0xac8ef19b8f732852e58ee,3,40),(0x3e954b9132436ffba8ac,3,43),(0xf151cc8df9d81476e128,11,43),(0xcd6423a658277ec3774710,11,48),(0xc39ae5533c7d7810c1ba4,13,13),(0x29b2dac51364195dc69b2,13,43),(0x264eac089f039bc8fe46d0,13,49),(0x380a709074f4853818260c,13,57),(0x1513ef1bcabaf9360a8ce4,14,14),(0x33d1c04ae2ff905c1748c,14,22),(0x45cecd6fb42359f2d646e0,14,35),(0x2764b6da2b87c8610c76d8,14,48),(0x607d7237c9f088208c678,15,35),(0x73d1dd0cab349ff1e9118c,16,35),(0x2ebecba5fcffac48fe0ba0,16,48),(0x1e49f680a94e9342f18fe,16,49),(0x169b5479cfcd731475d2f4,16,52),(0xf7af9fbaa2bafc6bc608,17,17),(0x2d959f28e7d945aaf4cb44,17,35),(0x6a6378fad04e39a2e9d22,17,44),(0xdea872f7b48aea602d9ca,17,46),(0x13b2a60e690fbbc3abf78,17,54),(0x16d24c88a9fbbc932f04fa,17,55),(0x17d3939e057bd841ef0b2,18,46),(0x8d00825a354c16ac4d432,18,52),(0x6a0d3a7bdba7ec72ca480,18,55),(0x3159f72ef773ab2dd4f22,20,51),(0x61f668e3f26f1253f84aa,22,55),(0x2bd432025baf7ff27bfb40,23,35),(0x1b758ba999bdd8ea3417ba,23,46),(0xbb033dfd760810ebf4dc0,24,44),(0xff48b7bbe7998fae814b8,25,25),(0x1641cb37bf935a8603eb0,25,26),(0xdceb8424bf3620a80dbd0,25,27),(0xabbc930b3a63ead52eda0,25,44),(0x1b97342c2554d4bf2651a8,25,50),(0x1851208aca18d30067afdc,26,35),(0x6f08798e22c486e58e1b6,26,55),(0x231299c6f999464edb8dd8,27,45),(0x312555408389b5fa1eb6d6,27,51),(0x30baea9abf3c296c059608,27,57),(0x75b915467a314a7e8a350,29,29),(0x1d7e1292e7575cc710d364,29,44),(0x3f928620f4ae17543b63c,29,56),(0x95f65f871f50f42c8f620,30,49),(0x2bcce1315d5eef7e935898,30,57),(0x1dfc0f2cac181351376030,31,35),(0x1d269ff1060d752009acfe,31,49),(0x46ffa22b97ea1b10b6dcfa,31,57),(0x8808883d294d27b119708,32,47),(0x4b5547c926fb8839b998e,32,54),(0x1df28f65b8d49c28f3e718,33,49),(0x9ea090e41b82349675db0,35,42),(0x5697b3e6572d2481b51f0,35,43),(0x22d6b8d35e84bdda98c0,38,49),(0x2c5064f576228d0d89d69,38,54),(0x1c47dcbdd2161cbb0d921,38,57),(0xff461e43c9502bc82dc43,39,56),(0x67acab6d0ac5318755bd,40,46),(0x1bb0e8ca6d6a4441264c6,40,52),(0xbb7f611dc7849bc71edc,41,56),(0x6074a03e19f874963ecc1,42,52),(0x4bc3bb37ca82eecbde404,42,55),(0x1c41489d3912db23acb8,43,43),(0x44e6cba6ff9e863e35826,43,47),(0x35fe8357e7d06d6b96753,43,52),(0x3076e4bc9b5460cf1aab4,43,55),(0x203c623ac655e112f76670,44,44),(0x2624a005ab35f1babacc1e,44,54),(0xa2eae33fa1a3076c34fbc,46,53),(0x44e89634ddb003e076402,47,48),(0x316cb1b27dd7da37476a8,49,53),(0xf50dd9946392e411d054f,49,54),(0x42f83b35fffb5c3ad7ba1b,49,55),(0x4c5f8019a2852f1ac08f67,50,53),(0x6b5109121a7c65cb4633af,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3520 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3520

namespace W113Vega13.C08.N3523
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3523
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3523.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3c72a,0x1101001210001,[.raw 2 0x177ddfd 19 0x19391937192f192d012b012a3223320f012702]⟩,⟨2,21095,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,9696,0x121001010011,[.raw 2 0x377ddf5 10 0x12e0201370224020306]⟩,⟨2,95891,0x2101001011011,[.raw 2 0x377dd75 8 0x139020137022404]⟩,⟨2,0x2ca0d,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,35500,0x1001011210001,[.raw 2 0x1f75dfd 21 0x19371934012b01281e190a170a11640f0131020104]⟩,⟨2,0x1dec3,0x1020110101100,[.raw 2 0x1fd775f 10 0x1370224020306012e02]⟩,⟨2,0x27b34,0x120101010001,[.raw 2 0x37dddfd 10 0x1380224040133020304]⟩,⟨2,2861,0x110100201110,[.raw 2 0x35dff57 21 0x13102010419371934012b01281e190a170a11640f]⟩,⟨2,0x1d25f,0x110011000211,[.raw 2 0x35f5ff5 8 0x132020130020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3523.length) := [(7023,0,0),(11828,0,1),(11883,0,2),(11550,0,3),(11311,0,4),(11283,0,5),(11875,0,6),(12702,0,7),(10465,0,8),(10729,0,9),(11070,0,10),(11569,0,11),(11620,0,12),(0x168c78,0,57),(5824,1,1),(11551,1,2),(11616,1,3),(12959,1,4),(11637,1,5),(11359,1,6),(11034,1,7),(12085,1,8),(12053,1,9),(11918,1,10),(11495,1,11),(11696,1,12),(0x14143a,1,53),(6205,2,2),(11660,2,3),(11460,2,4),(11452,2,5),(11797,2,6),(12101,2,7),(11271,2,8),(11908,2,9),(12156,2,10),(11625,2,11),(12477,2,12),(5992,3,3),(11739,3,4),(12088,3,5),(12102,3,6),(11990,3,7),(11947,3,8),(11795,3,9),(11635,3,10),(0x23928,3,11),(11606,3,12),(0x3a379,3,13),(0x61acd0,3,56),(6004,4,4),(11850,4,5),(11082,4,6),(10723,4,7),(12672,4,8),(12146,4,9),(11981,4,10),(11532,4,11),(11563,4,12),(6144,5,5),(12126,5,6),(11835,5,7),(12274,5,8),(11798,5,9),(11561,5,10),(12152,5,11),(11366,5,12),(6266,6,6),(12739,6,7),(11521,6,8),(11392,6,9),(11406,6,10),(12267,6,11),(11575,6,12),(0x348142,6,45),(6714,7,7),(10669,7,8),(11003,7,9),(11286,7,10),(12239,7,11),(11858,7,12),(6533,8,8),(12448,8,9),(11999,8,10),(11878,8,11),(11366,8,12),(6251,9,9),(12425,9,10),(11666,9,11),(12097,9,12),(6241,10,10),(11531,10,11),(12430,10,12),(6075,11,11),(11541,11,12),(6336,12,12),(0x2574f5,12,35),(22535,13,43),(6242,14,43),(28759,16,43),(0x5b470,19,57),(2888,20,43),(26998,22,25),(96326,22,35),(4826,22,52),(0x21145,22,54),(0x6db1f,22,55),(0x1ee96,22,56),(36432,24,29),(29705,24,43),(0xd8a07,24,49),(0xa521d,24,53),(38936,25,25),(0x2ecf7,25,26),(36036,25,35),(0x3f2d4,25,45),(0x6767f,25,46),(0xd59f4,25,52),(0x3e4ef,25,55),(0x8fadf,25,56),(0x5e479,26,57),(0x4271d,29,44),(0x4859c,29,50),(0x4371d,29,52),(0x20bb8,31,56),(0x13fc32,34,56),(0x36374,34,57),(0x61645e,35,36),(0x53cea,35,47),(0x1a1a35,35,49),(0x93416,35,54),(0xd54d2,35,57),(0x18b60,36,43),(0x826ab,36,44),(0x1a73fa,36,52),(57664,36,57),(571,38,43),(0x3bc7d,39,56),(45019,43,45),(11918,43,53),(33650,43,54),(7228,43,55),(16330,43,57),(0x66dc8,44,47),(0xfff8f,45,46),(0x5c5df,45,48),(0x36ca7,45,50),(0x48b73,45,51),(0x111eaa,45,54),(0x1227ec,45,56),(20544,46,49),(0xbad2c,47,57),(0x19dfb6,49,50),(0x1b9728,49,52),(0x1188f6,49,54),(0xf5766,49,57),(0x9c793,50,53),(0x11877c,51,53),(0x916b6,52,52),(0x1052b8,52,54),(0x1fd606,52,56),(0x35b983,52,57),(0x35dd4,53,54),(0x68d08,53,57),(0x3f40b,54,55),(0xb53b8,54,57),(0x1eb30,56,56),(0xa8fcd,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(16638,![2,1,4,0,-2,1,3,-2,1,3,-3,-3,-3]),(679,![9,3,31,-16,-4,-29,-20,-5,-24,12,28,-21,40]),(2041,![33,-16,8,2,-26,-3,20,40,-32,-23,-15,7,1])]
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
theorem conclusion : AffineWireTree.Solves t3523 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3523

namespace W113Vega13.C08.N3526
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3526
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3526.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x779050f5ebff11548c92,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020132020904]⟩,⟨2,0x1dae64022757ef4e2406,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,0x6b18b445d017713c91c4,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x1e9c3d5f0585935c6d34,0x1101001211001,[.raw 2 0x177dd7d 14 0x12d0223020c0203080139020104]⟩,⟨2,0x5fb0bd9fc724e5415c78,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x1360201320209020306]⟩,⟨2,0xcd0cb16caef761d035e,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13b020c040132020304]⟩,⟨2,0x2a15eaf3d270c8141016,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13b020c020306013202]⟩,⟨2,0x2e4c90b57b76e319d2a0,0x110101020011,[.raw 2 0x35ddff5 10 0x12e022404013a020304]⟩,⟨2,0x40d05c9df533a880db26,0x120101010001,[.raw 2 0x37dddfd 10 0x1380224040133020304]⟩,⟨2,0x1d17ca55c77a017d0a54,0x1101201011001,[.raw 2 0x177dd7d 12 0x12d020c0203060139020104]⟩,⟨2,0x468382381ef56084dfe8,0x20110100100,[.raw 2 0x3fd77df 10 0x13902012e020c020306]⟩,⟨2,0x2ec3d432be16309b8504,0x20110101100,[.raw 2 0x3fd775f 10 0x139020304012e020c04]⟩,⟨2,0x354890b1c3bb8ea7efae,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13b020132020c020306]⟩,⟨2,0x3d36031b58fb914248ee,0x1102111000,[.raw 2 0x3f5f57f 10 0x13b0203040132020c04]⟩,⟨2,0x83ba4184cd7704eb8d70,0x1101210000,[.raw 2 0x3f5ddff 27 0x13b020f380f2f032b6423101f061a10160a122e10140e14037317]⟩,⟨2,0xb9f7fc4b225da1d10c52,0x121001010011,[.raw 2 0x377ddf5 10 0x12e0201370224020306]⟩,⟨2,0x1f88663ed3b2c24af732,0x1102111010,[.raw 2 0x3f5f577 12 0x13b02030201060134020c04]⟩,⟨2,0x1c260f7782c8e2806ae6,0x1001100110210,[.raw 2 0x1f5f5f7 14 0x1330130012d0201080134020304]⟩,⟨2,0x19a4ffc4404b78ac3bf0,0x1000100110210,[.raw 2 0x1fdf5f7 12 0x13602010401340209020306]⟩,⟨2,0x33fa3e03f25892398b5c,0x1020110100100,[.raw 2 0x1fd77df 10 0x137022404012e020304]⟩,⟨2,0x49e53b89d51e167da26e,0x110100201100,[.raw 2 0x35dff5f 23 0x1310201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x346e377a2e50a90b597e,0x1001010121100,[.raw 2 0x1f7775f 10 0x13a020304012e022404]⟩,⟨2,0xc07e421cce7be938f1e,0x110100201110,[.raw 2 0x35dff57 21 0x13102010419371934012b01281e190a170a11640f]⟩,⟨2,0x21dd3b10672300783c3a,0x1001010121110,[.raw 2 0x1f77757 12 0x13a02030201060138022404]⟩,⟨2,0x347da9b725ffc36a5224,0x110011000211,[.raw 2 0x35f5ff5 8 0x132020130020904]⟩,⟨2,0x30fd44ad12ce01141016,0x1110010200111,[.raw 2 0x15f7fd5 33 0x492b262a0dd62314200a1e141a0a160a1205da1002e80e140d0ea117013b020304]⟩,⟨2,0xa97887e014d9749402e,0x111011020011,[.raw 2 0x3575ff5 8 0x12e020704013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3526.length) := [(0x214815205246375c6d68,3,38),(0x303da4ead0557241d184,3,40),(0x14b4e006069436f026e,3,41),(0x27065bd5f6e2f3206fe,13,43),(0x2b3c50903e7f4573ba04,13,47),(0xd60e2e9ae1eabbe725f8,14,14),(0x62e6a4e20801ce87808,14,43),(0x102a2bbd3aa0224f3633e,14,45),(0x622c074db2da95d7368,15,43),(0xd2b38aee31ff8ed7ca34,15,47),(0x3fc475f7a5520bae265c,15,48),(0x5d908e5ba9cbff27f158,16,16),(0x31fb5d5bcd0155753818,16,43),(0x2b7761a0d914d52d2f0fe,16,49),(0x139c18c50308921601bc6,17,45),(0x2f16236ef4bd4c5e1728,17,47),(0x14be01f0469c4599384c4,18,35),(0x1e8ce3f88a9301cd381c,18,43),(0x70659a40d7eb1f897c2,18,44),(0x55cfe52292aa54ec8f42,18,50),(0x15b7ee79732d173feb06,18,52),(0x1770777f6213d247e9da,19,44),(0x8b64598c7fe2bed8fcec,20,59),(0x636bc00cc739da3066b0,23,59),(0x974b779777f3987f7e20,24,25),(0x56c2f5be35c7f2814f210,24,35),(0x5bec21d5e6779aa38a4,24,43),(0x848b2d0d49fea51d1608,24,53),(0x9e9ec6d674ebbea67f8a,24,54),(0xfad313f74db5b05adc4,25,25),(0x920e5edb3c1d6b559e8,25,26),(0x15e17e47ab1e24db0c720,25,45),(0x408f2586f70e903d62a8,26,26),(0x2c570894b70460bdb3ca,26,54),(0x39b5fbbac7cdd1cc5e4a,28,59),(0x72e50cf02fee146b5b20,29,46),(0xf383b1e009b6ccb4cb2a,29,56),(0x2bc92362d594e85a1554,30,31),(0x12913343f09122f7f9fc2,30,45),(0x9568c22d5c71c6cc88d2,30,49),(0x9d471808921dfbe5690a,30,59),(0x32ac51e35aaec3817eec,31,31),(0x13e2062d4efefe8b3614,31,49),(0x2f548a463a26c2295f0,32,36),(0x21e3dbfb6e94d92b2c30a,32,45),(0x88b7a3a381cb166312fe,33,47),(0xa22ca36227173d66c29a,33,54),(0x9ff66d3510b2f526d3a,35,40),(0x69a186164b7914a68aee,35,42),(0x359f57e631d1573b3f9,38,47),(0x29308bc007b872c81757,38,48),(0x16a39ced7d3cef1404ea5,39,57),(0x5b9d88687839aa5b33,40,43),(0xf6715a90ee67a09c94c,40,52),(0xe7022a4d75a1c7b5a5,40,56),(0x350b01e257e7a091c4a,41,47),(0x10ab8100ef2d8d9356a,43,43),(0x3536f817e10cb46cebfc,43,45),(0x223955057c630a345d6,43,47),(0x1e009846c5eda59c2a1,43,48),(0xbe955a19d7b751fe701,43,54),(0x3510accfa5e95f841407,43,56),(0x254e23a14028715e0b57,45,52),(0x17cd7bb7e263d6b3b611e,57,57),(0x297138a857fbfce2c9ebf,59,59)]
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
theorem conclusion : AffineWireTree.Solves t3526 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3526

namespace W113Vega13.C08.N3528
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3528
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3528.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,7523,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,85139,0x1101001210011,[.raw 2 0x177ddf5 14 0x12d0223020c0201080139020304]⟩,⟨2,40307,0x1101001211001,[.raw 2 0x177dd7d 14 0x13c013b012d0223080139020104]⟩,⟨2,0x1e38c,0x110101020001,[.raw 2 0x35ddffd 12 0x138022404013a0203020106]⟩,⟨2,17414,0x110101021001,[.raw 2 0x35ddf7d 12 0x1380224020306013a020104]⟩,⟨2,40802,0x120101010001,[.raw 2 0x37dddfd 10 0x1380224040133020304]⟩,⟨2,0x19827,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,76024,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x1360201320209020306]⟩,⟨2,98029,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020132020904]⟩,⟨2,90769,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13c02013202]⟩,⟨2,98251,0x20110101100,[.raw 2 0x3fd775f 10 0x139020304012e020c04]⟩,⟨2,31487,0x10110201100,[.raw 2 0x3dd7f5f 14 0x139020304012d0223020c020108]⟩,⟨2,32889,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,20605,0x110100201110,[.raw 2 0x35dff57 21 0x13102010419371934012b01281e190a170a11640f]⟩,⟨2,13725,0x1001011210001,[.raw 2 0x1f75dfd 21 0x19371934012b01281e190a170a11640f0131020104]⟩,⟨2,82407,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013c02]⟩,⟨2,10702,0x110210000111,[.raw 2 0x35f7fd5 12 0x13b0139012d020108013c02]⟩,⟨2,25651,0x1001010121110,[.raw 2 0x1f77757 12 0x13a02030201060138022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3528.length) := [(12708,0,0),(26173,0,1),(25999,0,2),(26251,0,3),(25564,0,4),(25920,0,5),(25724,0,6),(25706,0,7),(26000,0,8),(26289,0,9),(26661,0,10),(26410,0,11),(26590,0,12),(0x4dca38,1,1),(25955,1,2),(25932,1,3),(26191,1,4),(25955,1,5),(25971,1,6),(25982,1,7),(25951,1,8),(25988,1,9),(25903,1,10),(25904,1,11),(25994,1,12),(0x175c9f,1,16),(0x5d7ee,1,25),(0x4412c9,1,45),(0x1f8565,1,53),(12567,2,2),(25906,2,3),(26483,2,4),(26099,2,5),(25721,2,6),(26191,2,7),(26133,2,8),(25590,2,9),(26512,2,10),(25561,2,11),(25793,2,12),(12970,3,3),(26233,3,4),(25955,3,5),(25974,3,6),(25954,3,7),(25945,3,8),(25954,3,9),(25927,3,10),(25913,3,11),(25967,3,12),(0x361e7,3,18),(17271,3,25),(29181,3,26),(50023,3,40),(0x231fd,3,41),(77453,3,47),(0x28c881,3,48),(0x1a536,3,54),(0xd9601,3,59),(12662,4,4),(25832,4,5),(25876,4,6),(25576,4,7),(25818,4,8),(26587,4,9),(26409,4,10),(26570,4,11),(26660,4,12),(13239,5,5),(26650,5,6),(26811,5,7),(26459,5,8),(25500,5,9),(25277,5,10),(25559,5,11),(25096,5,12),(13354,6,6),(27062,6,7),(26686,6,8),(25255,6,9),(25383,6,10),(25316,6,11),(24834,6,12),(0x335ae,6,49),(13644,7,7),(26755,7,8),(25349,7,9),(24981,7,10),(25214,7,11),(24544,7,12),(13220,8,8),(25522,8,9),(25195,8,10),(25565,8,11),(25088,8,12),(13073,9,9),(26636,9,10),(26371,9,11),(26793,9,12),(13013,10,10),(26639,10,11),(27005,10,12),(13022,11,11),(26622,11,12),(13732,12,12),(0x174ed5,12,35),(0x17fe14,12,56),(5766,13,45),(0xac618,16,48),(75397,18,56),(0x58c0f,20,35),(13575,20,48),(0x18f70,22,56),(9896,24,43),(62519,24,48),(0x103489,25,35),(58,25,43),(0x34907,25,44),(0x2837d,25,45),(0x2ebee,25,48),(0x6d236,25,58),(0x36965,29,56),(0x287de,30,49),(6164,34,43),(0x286127,35,45),(0x376b87,35,59),(0x122ec4,35,60),(0x52bc7,36,44),(0xbbec7,36,46),(0x3101a1,36,56),(21902,39,60),(75,43,43),(1967,43,44),(21503,43,45),(44453,43,47),(6385,43,57),(46658,44,45),(0x16fe03,44,49),(0xbc128,44,53),(0xe3e34,45,46),(0xc3a12,45,47),(0x5fda9,45,50),(0xb00f4,45,58),(0x1b242,46,47),(0x7a6bf,46,49),(6552,47,50),(0x1e52a,47,58),(0xfac6f,48,48),(0x435cb,49,56),(0x5d595,49,57),(0xb4a5f,49,58),(38111,49,60),(0x90374,52,59),(0x2074c,53,58),(0x9dc45,56,60),(0xc8c9b,57,57),(0x2e0cd,57,60),(69573,58,59),(0x457f0,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1222,![8,0,40,0,-15,-5,12,-6,-8,14,-29,15,4]),(338,![5,0,1,0,-17,8,6,-20,5,40,14,-35,-14]),(228,![13,0,-2,0,14,-24,-30,-38,-24,21,26,20,40]),(784,![1,0,2,0,1,2,-4,2,-2,0,-2,-3,1])]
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
theorem conclusion : AffineWireTree.Solves t3528 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3528

namespace W113Vega13.C08.N3529
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3529
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3529.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0xc21548ad5f5afb988,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x1360201320209020306]⟩,⟨2,0x6a38593c46158ed7a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020132020904]⟩,⟨2,0x3f3640a63651ae87d2,0x1000100121100,[.raw 2 0x1fdf75f 23 0x13002053c0538052e052c0527021f02190218040d0f13]⟩,⟨2,0xc110aa090fc96e97,0x1101201010011,[.raw 2 0x177ddf5 12 0x12d020c0201060139020304]⟩,⟨2,0x26cd23eedc2a39971,0x1101201011011,[.raw 2 0x177dd75 12 0x12d020c0203020108013902]⟩,⟨2,0x57d278ddab2606c41,0x1101001210011,[.raw 2 0x177ddf5 14 0x12d0223020c0201080139020304]⟩,⟨2,0x1e7d615f3d02554485,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x1998aa6dd59cf3f6c0,0x1201101110000,[.raw 2 0x1f5d5ff 12 0x133012f012d06013c020304]⟩,⟨2,0x3c0aa8b9560b798aca,0x120101010001,[.raw 2 0x37dddfd 10 0x1380224040133020304]⟩,⟨2,0x38fa102bd34ce07c2,0x110101021001,[.raw 2 0x35ddf7d 12 0x1380224020306013a020104]⟩,⟨2,0x1852badc3aa740eef0,0x110010001211,[.raw 2 0x35f7f75 12 0x13c02030401360209020606]⟩,⟨2,0x207f2d0dd5d1a0ad88,0x210010000111,[.raw 2 0x3df7fd5 8 0x13c02012c020c04]⟩,⟨2,0x8c98ead2ec4eb456b,0x20110100100,[.raw 2 0x3fd77df 10 0x13902012e020c020306]⟩,⟨2,0x21b6d6e31945857f17,0x20110101100,[.raw 2 0x3fd775f 10 0x139020304012e020c04]⟩,⟨2,0x1f37f5cbd8d2b57a2,0x1020110100100,[.raw 2 0x1fd77df 10 0x137022404012e020304]⟩,⟨2,0x13a7c320bcc33ba271,0x1020110100110,[.raw 2 0x1fd77d7 10 0x1330224040138020304]⟩,⟨2,0x3ab7145ed17016f71,0x1020110101110,[.raw 2 0x1fd7757 8 0x127020c04013802]⟩,⟨2,0x64ffc02208623980a,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13c020c04012c02]⟩,⟨2,0x268a201bb8ab7e2b4,0x1121001010011,[.raw 2 0x177ddf5 10 0x12e020c040139020304]⟩,⟨2,0x602bd36c55837321f,0x121001010011,[.raw 2 0x377ddf5 10 0x12e0201370224020306]⟩,⟨2,0x9ab2ac7bf5f3af505,0x121001011011,[.raw 2 0x377dd75 10 0x12e0203040137022404]⟩,⟨2,0x88ed5eae6a30eb778,0x110011001211,[.raw 2 0x35f5f75 10 0x1320203040136020904]⟩,⟨2,0x1918f3b0dc8f6100e2,0x110100201100,[.raw 2 0x35dff5f 26 0x13102012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x2047ceb95c07b495db,0x1001010120100,[.raw 2 0x1f777df 10 0x13a02012e0224020306]⟩,⟨2,0x3a6cf5441fdae10c9,0x1001010120110,[.raw 2 0x1f777d7 12 0x13a02010401380224020306]⟩,⟨2,0x141cfee4808d9b67a,0x1001010121110,[.raw 2 0x1f77757 12 0x13a02030201060138022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3529.length) := [(0x813d4561dd73588c8,1,38),(0x15a2939a5c08b31238,1,42),(0x1546535e30b6879753,3,38),(0x118643fa4abb993297,3,40),(0x6e95c656905a3bfc1,3,41),(0x391277d182faa9289,3,42),(0x1f5f6dd8291bc0820,13,43),(0x27f25f8fd119af353c,14,14),(0x280b51c26226146c28,14,47),(0x1488b76dcc51723e7a4,16,35),(0x16f5c23b359a43b708,16,49),(0x5b47eacb7149d19dd6,16,54),(0x4ef888feae4a7ffffe,17,48),(0x2742046a62070812e0,17,53),(0x77a067ee7f4f4b17d8,17,54),(0xbaef24931898edd614,18,35),(0x164849078179f9fc5a,20,54),(0xe3002e1364fa87b66,22,44),(0xf18d318e06561e78a,22,58),(0x3c1d69bea326905fc0,24,25),(0x92751a5c8f518e3460,24,35),(0x6649d70479cfa7dba2,24,49),(0xd3a2c17842a6a235c,24,54),(0x2afb62bf23471466e4,25,25),(0x34dae0ce26dc7e9da,25,43),(0x5dbc6d4b030e6c689c,25,45),(0x2ee952f9654beaed30,25,55),(0x1eeea659a1905b6704,29,29),(0xd5e3896e841661756e,29,44),(0x19d1f583d60b02fa94,29,47),(0x22bd0f65634d181a78,29,54),(0xcfa034668525e8f3e,30,49),(0x3240ba3d0f3df4511c,30,53),(0x27fb1d2d1aa716647e,31,44),(0x88109bd2f74b41449e,32,45),(0x3cf4fa7cefd0cb9738,33,47),(0x136dedcd37837863aa,35,42),(0xde060c05aeaa7085e2,35,45),(0x1bce1bf41e644a4b408,35,53),(0x29cf887832a9fa688,35,59),(0x4494ecc48bfcf704,38,45),(0x7b763854cd8d4fd51,38,48),(0xae64ddfe48853d6c1b,39,57),(0xbf7ac59e6137d989a,40,56),(0x3d2b0700d6e720fd,43,43),(0x521b58fd3f588132,43,44),(0x140776b6efc1a0a542,43,47),(0x11ec6c4f359f8587e,43,56),(0x151a1d50312c81b9d9,43,60),(0x4c67d50c5ca2716300,44,45),(0x2e76c5ea91bed08662,44,49),(0xc838534cbb436dc618,44,53),(0x1a47b37e0ebe42c317,45,47),(0x220c4236106c0101c1,45,51),(0x7e92b89135c33a4d92,45,58),(0x98bc063b494ed2dc5e,46,47),(0x3fce56703461b95cc0,47,47),(0x2162735c2ffbc14994,47,49),(0x1301d5c2f7d4cbeea85,47,60),(0x1f768aac7bb3f4ef5b,51,53),(0x960a63cbc8441c1754,52,60),(0xf122ad5aa459e0ffb4,53,58),(0x1854b499c752c73ffb,53,60),(0x1904a4a218804a6319,54,54),(0xb25d3c03d83e5a68f9,57,57),(0xc030bfde9d51afe5f,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t3529 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3529

namespace W113Vega13.C08.N3530
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3530
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3530.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x14fb9fbed4c889254d80e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020132020904]⟩,⟨2,0x3c0152d1e77db31b03f6c,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,0x6ee2a6fd25f55d0ef7d6,0x1000200110100,[.raw 2 0x1fff5df 10 0x13602013a0209020706]⟩,⟨2,0x15cbea713417c24de73b8,0x121001010011,[.raw 2 0x377ddf5 29 0x12e022d3a14392d3719351430012b081802140810020f080d28034619]⟩,⟨2,0x5ffda8af7c52eaf6da28,0x1121001010011,[.raw 2 0x177ddf5 10 0x12e020c040139020304]⟩,⟨2,0x10cfd9012390c46717e9a,0x121001010001,[.raw 2 0x377ddfd 25 0x13802193a193514331e30012b1e2702150c140c100c0d5515]⟩,⟨2,0x2ce959b2ff50c707cb39a,0x110101001012,[.raw 2 0x35ddf77 28 0x13a020196374b340d2b072a0126461a1e193c181e1101960b039015]⟩,⟨2,0x2c5b4946423df8f0f0f02,0x110011000211,[.raw 2 0x35f5ff5 8 0x132020130020904]⟩,⟨2,0x5b97706c24f82239306e,0x20110101100,[.raw 2 0x3fd775f 10 0x139020304012e020c04]⟩,⟨2,0xca1fd686e9cdb42e79b8,0x10110201100,[.raw 2 0x3dd7f5f 14 0x139020304012d0223020c020108]⟩,⟨2,0xdd0b22d2efdbe0db3dd4,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x5a9532b407c0f52476b7,0x1001010110102,[.raw 2 0x1f775df 28 0x196374b340d2b072a0126461a1e193c181e1101960b039015013a02]⟩,⟨2,0xab11fec0d28a9287d581,0x1001210110100,[.raw 2 0x1f775df 25 0x7d367d337d324b2d022b0729141b01aa18141103a913013a02]⟩,⟨2,0x6ac0379de4c70333dbf0,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x6631603b8ac8a3c18692,0x1101201010011,[.raw 2 0x177ddf5 12 0x12d020c0201060139020304]⟩,⟨2,0x149d8f071b8e6819596a,0x101101211000,[.raw 2 0x375dd7f 23 0x12c02143a143614341433012b0819081602150a102d13]⟩,⟨2,0x69d2c9898e664675b758,0x1001011210001,[.raw 2 0x1f75dfd 21 0x19371934012b01261e190a170a12640f0131020104]⟩,⟨2,0x210a5f79a4d50aa24e9a,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013102]⟩,⟨2,0x163e530aa642a8b143aef,0x110100201100,[.raw 2 0x35dff5f 23 0x1310201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x444b5aca1592119a97a1,0x110100201110,[.raw 2 0x35dff57 21 0x13102010419371934012b01261e190a170a12640f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3530.length) := [(0x145510a44cc5a485a9a1,1,40),(0x71c7d37961b405bc9a48,1,42),(0x1ea53b600bddad0d07d0c,3,40),(0xe83574a38c11213bd5d6,3,41),(0x3caa6619e2f8f61c52b2,3,42),(0x45075aeb4543d2fa3b68,3,43),(0xc0bde4a1bb6f9c0b5082,11,43),(0x2cb535aa0c217363d4984,11,48),(0x5af4c59b3be1a3d79f30,13,13),(0x110be8d5f18d5071b002,13,43),(0x16851b47a59227685e374,13,49),(0x45e37d7df27496611c18c,13,56),(0x252b87db4752f38d7fc8c,14,14),(0x16a19f4237e381053f94,14,22),(0x6a092a62d00c80b0113b0,14,35),(0x982bbb9257e000b41718e,14,48),(0xdf10d48b77038b4537b4,16,16),(0xb6a87285cf936515d75e8,16,35),(0x12262a85e5afb6c80f66,16,43),(0x97165331bcb990d927ac,16,47),(0x22869c8b772077450759c,16,48),(0xb77ba116bfeb0f3af5124,17,35),(0x174402767515f06fafb0e,17,44),(0x5ffe3029de46002d9074,17,45),(0x740a13bc417484bff7ae2,17,54),(0x4feec763118ffcb4d31b0,18,50),(0x66de8f7a3775b8b47ad0,20,44),(0x914d03992f995d831d86,20,46),(0x2af5b605510fc3797bf9c,20,56),(0x1aebef74eb7c66878000,21,25),(0x38e38b22d0f4a205d86d0,21,45),(0xf3eb195b71788ca05788,22,50),(0x1d973c2c7979e114b6502,23,56),(0x3f9989f5e3c1f9a6523fc,24,44),(0x1f07592c94cf1a793081a,24,49),(0x461758bae2146a63ff4f8,24,55),(0x39d1f7afe66291ab3d304,25,25),(0x1aa5080b4c064db746df0,25,27),(0x2939c6dd285106c6226e4,25,52),(0x1c9dae5cb8dacd3a16674,25,57),(0x1cfa77a2341d05efca4a0,26,35),(0x5fe8dcdafc86a02be6fd3,27,58),(0x52981ea774ebb7e5de18a,29,44),(0x50d7355f2d305d7880c6,29,45),(0x26b52ffea30496339d041,29,58),(0x8886e82243832a310f8fc,30,58),(0x44919d2d5ded8cc3f9128,31,49),(0x4cca56265ddfe40bc2b3a,31,55),(0x44ad0ad3f03e4fea9cbfb,31,58),(0x2fbe7b8ce8407469b082c,33,49),(0x174aeb38d430b32b86dbc,33,58),(0xca4dfa996cc8727a0612,35,42),(0xc0dec264a37483f28a8e,35,43),(0x3e3a3063645a81fec61ec,35,53),(0x5afc8e88d490297f5b7d,38,49),(0xb0ac74c18e60558727a6,38,58),(0x8ab0f4e34c0e271fad20,41,56),(0x47c3addcce4ce007814,41,58),(0xaad944cb4825ead894be,42,50),(0x3c67ed1ad67a3f3b290,43,43),(0x9ebf3401a1eef41ec9c7,43,47),(0x6baf11c77fd0b330b694,43,52),(0x7fdbb2150cf7483f13cf,43,58),(0x23cfa6f01017cfbcc91b,44,44),(0x558d8898256c3a43e309a,44,45),(0x323a2b3c9dfa42a6e9903,44,53),(0x6d744e16468cd8b7ca856,45,45),(0x60af34dd13991aa8cacb,47,47),(0x56c92ca268c13ff5726bb,47,49),(0x1324539e0740571edd0a5,49,53),(0xa5af39b47aa36d7dcc154,50,53),(0xe48ccab3f4fbccedd8e78,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t3530 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3530

namespace W113Vega13.C08.N3533
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3533
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3533.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1107834a9aaa1721722,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x1360201320209020306]⟩,⟨2,0x39fd8cbcaf2626acf0e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020132020904]⟩,⟨2,0xb86a08b57e861dd2c,0x1000100120100,[.raw 2 0x1fdf7df 10 0x13602012e0207020306]⟩,⟨2,0x571bc85aef6869853c,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,0x1a4d5039c86ae81b69a,0x110201010011,[.raw 2 0x35fddf5 14 0x12e02240401380137012d020308]⟩,⟨2,0x1e12b5bb598717917a,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013202]⟩,⟨2,0x139db6dbb5d8e3c50fc,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13a02013202]⟩,⟨2,0x120dced32fa54c88314,0x1101001210001,[.raw 2 0x177ddfd 37 0x1e13a029339193732361934322e02932d092b042a06d2231419321201aa0e058a1b012702]⟩,⟨2,0x1895bb697e9e4507960,0x1020110100100,[.raw 2 0x1fd77df 10 0x137022404012e020304]⟩,⟨2,0xd61cdf9649a478e536,0x120101011011,[.raw 2 0x37ddd75 10 0x12e0224020306013702]⟩,⟨2,0x4295f2a2b1cc9d8fc8,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x454a74ce1327bc53d8,0x121001010011,[.raw 2 0x377ddf5 10 0x12e0201370224020306]⟩,⟨2,0x6dda906c201a7f056,0x121001011011,[.raw 2 0x377dd75 10 0x12e0203040137022404]⟩,⟨2,0x9e7464e991f7f7b1d4,0x110100201100,[.raw 2 0x35dff5f 23 0x1310201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x27764457fb03c73f002,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3533.length) := [(0x2975e2ede403080c058,3,18),(0x12836bc278b3975bce8,3,33),(0xe506fc8f75e69f63a0,3,40),(0x3a2c31dca09d20ed8,13,43),(0x141d32a4ea60c8f7f12c,14,35),(0x351dbcf59a38485fa8,14,52),(0x1991e758f4d6090ec80,16,35),(0x68fddd71ebd4d6efe0,16,52),(0x76016d2641e00ae42,17,48),(0x17e7c07076ccb0f9758,18,35),(0x364cbe304aed7a0d056,18,46),(0x1418d51e52d942aae68,22,46),(0x2d886cf34c4a39f040c,22,57),(0x2d34d8c6bcc6ea2318,24,43),(0x49aaa041c6d6eb43ff8,24,49),(0x22825dd65a937bc2f1e,24,52),(0x4656c0fca5a4a649ca,24,56),(0x3e96cc6a0d01860d70,25,25),(0x33ca8f24ad1dd2d9798,25,29),(0x2d56ef29e9f11007688,25,39),(0x533be97d731b3348fa,25,43),(0x10e915af2dc418d836a,25,45),(0x10fbe7f05e0d052063e,25,57),(0x4ed76fe224418e88d08,25,58),(0x3485a56a6d6fb51ab56,26,54),(0x10ab3f89c293cbf41f4,26,56),(0x2157bd57006f43e2dac,26,57),(0x19b7012fea70405fe50,27,45),(0x5457093cbfb56bec35c,27,52),(0x4089afdd5e10a518e,29,43),(0x8845142aeed322bafb8,29,45),(0xc5ad1cfd5385241d94a,29,49),(0x480be70340997227d0,30,43),(0x562b0bc25e168568c7e,30,45),(0x31d5af348d3bd7d9a4a,30,49),(0x44eab99d1cb83b94d36,30,56),(0xa386eb2e00dba67d200,31,46),(0xe750397ba60dbd80da,31,49),(0x58503c165e4cc5427f0,31,52),(0x352e0a2303d632450,32,48),(0x146001601afb4c5f7de,32,54),(0x5f3b28dcd9d027cfc12,32,57),(0x279a3a1b973d3535ab8,33,35),(0x18240d1f02c38062d78,33,46),(0xcf979f76aa2d828700,35,40),(0x15e47cc9af2a560008a,35,42),(0x8f6a06dfc74d7445948,35,57),(0x3b367b473102bf8f2,38,43),(0x4c65e63e33d1c527d7,38,49),(0x3e404d1ecfcfd2f36e,38,56),(0x3710356031b16cbef1,38,58),(0x149b6e46e0961f2d7102,39,39),(0x685791518edc9d462ca,39,45),(0x83c900c3d0f3b57941a,39,58),(0x36cd21d8e5c269f4a,40,43),(0xd2322be61962e33,41,43),(0x6a49f65e0738b9c88,43,43),(0x2f763f1dd495371885,43,47),(0x3066d76c7837d3e462,43,53),(0xc3e4e3989b15933697,43,57),(0x5645f9a7d6ed89ea458,44,53),(0x31fbd54e04ae417c642,44,54),(0x703316e15640e5524b9,44,56),(0x86ed307626945d26b64,44,58),(0x294c24c0751819b7641,45,50),(0x6c0fec26e9d80dd6f43,46,48),(0x20a7da6b77ff62c609c,46,58),(0x4e912daffd85df1caa5,47,57),(0xaf72bb6ad184084f7d5,48,57),(0x43e9ea434f28c63392f,50,54),(0x1502baf3777916340072,50,56),(0x235f0e62e58233108c7,52,54),(0x92953689459e4626b53,53,55),(0x4059b17522c51494a77,53,57),(0x239128e39a4098d17bb,55,55),(0xdd5ab1c5f98d49ca0f,55,58),(0x90ce495c036de3545c,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3533 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3533

namespace W113Vega13.C08.N3534
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3534
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3534.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x6a8d6abc65f95e,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xead9304fee1f8c,0x110201010011,[.raw 2 0x35fddf5 14 0x12e02240401380137012d020308]⟩,⟨2,0x73761b5c121f90,0x110201011011,[.raw 2 0x35fdd75 14 0x12e022402030601380137012d06]⟩,⟨2,0x188a2821cb022e8,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,0x35b38b13cf50a78,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020132020904]⟩,⟨2,0xfd2a749be7d14,0x1001101111200,[.raw 2 0x1f5d57f 12 0x1350130012e020908013a02]⟩,⟨2,0x164fe7618dd80c0,0x120101010011,[.raw 2 0x37dddf5 10 0x12e0224040137020304]⟩,⟨2,0x9859aff5c064b2,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x89b1a85e5c1ecc,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013a02]⟩,⟨2,0x38e837d5a8ccfe,0x1012010100110,[.raw 2 0x1df77d7 8 0x13302012d020304]⟩,⟨2,0x9bfe2a44f65d7a,0x1012010101110,[.raw 2 0x1df7757 8 0x133020304012d02]⟩,⟨2,0x19d6866bc37bcea,0x1020110100100,[.raw 2 0x1fd77df 10 0x137022404012e020304]⟩,⟨2,0x117e579981d536a,0x1020110101100,[.raw 2 0x1fd775f 10 0x1370224020306012e02]⟩,⟨2,0x2151dc79c2d049a,0x210010000111,[.raw 2 0x3df7fd5 8 0x13a02012c020c04]⟩,⟨2,0xd51e9ed6500dba,0x210010001111,[.raw 2 0x3df7f55 12 0x13a0203040133012f012d06]⟩,⟨2,0x2a4b09d3b61fc8,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13a020c04012c02]⟩,⟨2,0x7da79f157244,0x110100201100,[.raw 2 0x35dff5f 23 0x1310201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x1b9ad157e43cc,0x110101201100,[.raw 2 0x35ddf5f 21 0x1350131012e06053a0539021d0419021802160a0d]⟩,⟨2,0x4cbeb6b2872dcc,0x1001010210011,[.raw 2 0x1f77df5 21 0x53a0539021d0419021802160a0d01350131012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3534.length) := [(0x5f6c4c886b1bec0,3,13),(0x141293cf979b958,3,14),(0x1e2b9f85a10fe28,3,18),(0x260206c53760236,3,38),(0x465ed4433b40bc,3,40),(0x1f378e66d0aca90,3,43),(0x223b4293581e948,6,14),(0x2affe7ffd1e08a88,12,35),(0x101598c873ec258,13,35),(0x22a0b66e9da1fe48,14,35),(0xc670cd1b1196c4,14,53),(0x245b39dc9e47ed0,17,48),(0x12f96ca65b1cab4,17,53),(0x11cc5aa1844c78,18,46),(0x86569bb69f02750,20,35),(0x20699ee79c0c54c,20,54),(0xc900f0aee14808,22,52),(0x27ec65cb5a868cc,24,49),(0xec32a0f01c9ac0,25,25),(0x3e38e6d804c9ec0,25,39),(0x9f1f7c5ea7c944,25,43),(0x908b0093f2123e8,25,44),(0x2fc417698382fa8,25,49),(0x40f122e3f726cfc,25,53),(0x19074c075051428,25,57),(0x34105d2ddd3af14,26,53),(0x27147ef2ed93004,26,57),(0x326f95d7bf76ee8,29,35),(0x18a4f549f60164,29,43),(0xa9ccb2c8df1b0cc,29,44),(0x204ebeb7788098c,29,45),(0x354f2b2ad6bc7b8,29,46),(0xa4167992751b30,29,52),(0x280804d094e044,29,54),(0x147bf55d643fbdc,30,49),(0x306a3084306ef8,30,56),(0x32273ae36744,32,56),(0xf30b09a4ab05ac,35,40),(0x7c0915b68ea749c,35,56),(0x1e7e4bccec97682c,35,57),(0x2c134b06b70c29dc,36,52),(0xe18e0982e408869,39,39),(0xef22f4f597c965,39,43),(0xb81346d83ca09f2,39,49),(0x3103a78c7cd70,43,43),(0x8e2f2db49a864e,43,44),(0x89ef7afbc9947a,43,46),(0x8ece79e4ba1560,43,52),(0x6bd5fddcc2545e,43,55),(0x13ff3540c41a8c2,43,57),(0x130e7930c2fd20e,44,45),(0x21c1ac4ea23bc5c4,44,49),(0x1c8ce05c1f6af82e,44,53),(0x67f64a1a73bdf84,44,54),(0xecd8305cd218608,45,46),(0x57af38763d66ce0,45,47),(0x87d02fc0d7e9c26,45,55),(0x22b26dc4071857a,46,49),(0x14bc397670c0a30a,46,56),(0x177ef26d217e38a,46,57),(0x16891644dafa959a,47,48),(0x52f3c3ad4ff1ab6,47,56),(0x911d69e090394b1,48,48),(0x48119e7484cf4fe,48,55),(0x3af17f9514e060,48,57),(0xbdc9f8e951c72c,50,57),(0xc961b5a44419ae0,51,53),(0x4d2d077e6b8132e,53,55),(0xc5ea406d1ba86aa,53,58),(0x61e3eec84b4928f,54,54),(0x2bf357e936f0d52,54,55),(0x58de82b3be2525c,55,55),(0x8a06d8955dc0858,57,58)]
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
theorem conclusion : AffineWireTree.Solves t3534 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3534

namespace W113Vega13.C08.N3537
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3537
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3537.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x83a7406bc3de4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020139020b04]⟩,⟨2,0x1573e707d4c906,0x20110101100,[.raw 2 0x3fd775f 8 0x13a02012e020c04]⟩,⟨2,0x640da2e2b5242,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,0x349f0183f68ce,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x136020139020b020306]⟩,⟨2,0xf236979358c94,0x100100111200,[.raw 2 0x37df57f 8 0x13b020139020c04]⟩,⟨2,0x21bdf2ebad484,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013a02]⟩,⟨2,0x2e113772e1ec,0x1101001210011,[.raw 2 0x177ddf5 14 0x138012e012d0223020c0a013a02]⟩,⟨2,0x25f8fac8e4bfa,0x120101010011,[.raw 2 0x37dddf5 10 0x12e0224040137020304]⟩,⟨2,0x6e34483d511c2,0x120101011011,[.raw 2 0x37ddd75 10 0x12e0224020306013702]⟩,⟨2,0x139657dc194c0,0x1001011210001,[.raw 2 0x1f75dfd 23 0x19371934012b01281e190a170a11640f01380131012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3537.length) := [(0x5259b7e0bba208,3,13),(0x4772f2da1a0c70,3,14),(0x308f402e9ee0c0,3,16),(0x1d191c602d325c,3,17),(0x5554b7a1f8784,3,18),(0x3183c5f8ceb328,3,19),(0x785f7fbe38764,3,20),(0xe86ff552decb0,3,22),(0x2c42ecbbae87a8,3,26),(0x6e843757bc274,3,38),(0xcff288950bc242,12,48),(0x59eab2cf1ca586,12,52),(0x1012a8f124342c,13,35),(0x1b78198313580,14,14),(0x17cc43b98bfe4e,14,45),(0x63a13f4893e22,14,52),(0x4e30e24392f0,16,48),(0x20ed123fdfe328,17,45),(0xc41ce162143c8,18,48),(0x12c42a1d0acc6,18,57),(0x3de449467cbb2,19,48),(0x68f468975db30,20,44),(0xc5ba4b83517bc,20,48),(0x826d99bad85ce,20,49),(0x23eed63712852,21,45),(0x25668e42f7ccc,22,45),(0x105748319b66e,22,48),(0xa60a59cd7611a,22,53),(0xca6c82826c64c,22,56),(0x1da30c8cb1f040,22,57),(0x22ee16c8ab404c,24,49),(0x44b6cc49ac6e6,25,44),(0x12cd1627bd8b8,25,45),(0x1a0a478930b480,25,53),(0x14426a1b5a2428,25,56),(0x367fc7a23acf44,25,57),(0xb0b32510ce1f0,25,58),(0x47518136fb1e4,29,29),(0x11e321eb9d9a52,29,44),(0x261228c132d4e,29,47),(0x14db48d1f9b596,29,48),(0xedffb53c1e2f0,29,53),(0x2b97bbc29c194,29,57),(0x54fb6ae7a238a,31,49),(0x5bf10646e5148,32,47),(0x36de7d5ed5ac8,35,40),(0x220f55ef1a9a0,35,43),(0x4336ffba29229e,35,45),(0x7bc96eee04bfe4,35,55),(0xe15beaa4bd13b2,35,56),(0x12149259a39578,35,58),(0xde174b781a4,38,49),(0xfde6fc0c27a4,39,43),(0x201a0a22526af,39,56),(0x176512880d8e,40,44),(0x2ed258d47d00,43,43),(0x697076449a7cc,43,44),(0x432472cf772f,43,47),(0x3f54b596ba83,43,56),(0x522aff24cead1,43,58),(0x3ef21cddac20d,43,59),(0x2209fd94c591f4,44,44),(0x16f4bf8de9478f,44,47),(0x43a650de0e60dc,44,56),(0x836821704c818c,44,58),(0x37c586efd377e1,45,46),(0x4608e2840e7a80,45,51),(0x48e1ff06da7287,45,57),(0x46090d30a524ae,47,58),(0xa3ff0bde1d21f2,47,59),(0x4e2aa7411d8439,49,49),(0xe9ccd58ba6feb,49,53),(0x5e3a34432e193a,49,56),(0x157d5214bb65149,49,57),(0x333a876d3b819f,49,58),(0xb93f50d06a78d,53,53),(0x52a7a10db38f64,53,57),(0x1cc89be2bd977e,54,56),(0x34fed9c7d56289,55,56),(0x76a4816222e30f,56,57),(0x451594de6509f,56,58),(0x63466a36342aac,56,59)]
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
theorem conclusion : AffineWireTree.Solves t3537 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3537

namespace W113Vega13.C08.N3538
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3538
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3538.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x14d2e815b8d1642d5ec51c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13002013b020b04]⟩,⟨2,0xa43ba34a26ee5f09a1a9a,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,0x79e13b907d2262122302e,0x1000100120100,[.raw 2 0x1fdf7df 10 0x13602012e0207020306]⟩,⟨2,0x6cc7681a80471e7e63db0,0x120100111100,[.raw 2 0x37df55f 23 0x1e31192e012b0c20021d021a0a180a10020f3c13013b02]⟩,⟨2,0x767be2beb941d02e09762,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x136020139020b020306]⟩,⟨2,0xb720f362a17a5ab65c58e,0x110201010011,[.raw 2 0x35fddf5 14 0x12e02240401380137012d020308]⟩,⟨2,0x8e7ceb7d2c08bdd3b632,0x110201011011,[.raw 2 0x35fdd75 14 0x12e022402030601380137012d06]⟩,⟨2,0xb63232c32aede872aa990,0x20110101100,[.raw 2 0x3fd775f 8 0x13a02012e020c04]⟩,⟨2,0x1a89eb13b5f23d7f0be2a,0x1020110100100,[.raw 2 0x1fd77df 31 0x1fa3b01fa3a643702f73664344b2d022903280a1b6410048d15012e020304]⟩,⟨2,0x2bb0fcb835ce069c94e2,0x1001210100100,[.raw 2 0x1f777df 14 0x1380137012d06012e0224020306]⟩,⟨2,0x7a89a9ff06f620b832248,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13a020138012e012d0223020c0a]⟩,⟨2,0x1480a1a230c195060472,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x61c4e26da589259b80cd0,0x121001010011,[.raw 2 0x377ddf5 23 0x12e02233b323a053405313730012802180c10080e5513]⟩,⟨2,0x2ade18fc1c88b2d4886e,0x121001011011,[.raw 2 0x377dd75 31 0x12e02030401fa3b01fa3a643702f73664344b2d022903280a1b6410048d15]⟩,⟨2,0x139f02701dda9c4567b3e,0x120100101100,[.raw 2 0x37df75f 27 0x131025a3b1430142e012b14270a210a200a19121802141c0d7317]⟩,⟨2,0x8a06890ea1d7850539dc4,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13b0136012c060132020304]⟩,⟨2,0xa25b232052e02dfc904c2,0x110100201100,[.raw 2 0x35dff5f 23 0x1310201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x90c1c6a9c98d19f9a88c2,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x6e3ce1938ae853ca6a566,0x120101011011,[.raw 2 0x37ddd75 10 0x12e0224020306013702]⟩,⟨2,0x1257bfcb6a66f050c9926,0x1010012000111,[.raw 2 0x1df7fd5 10 0x13b0132013006012c02]⟩,⟨2,0x1ffc9d34896ee81c1cd0a,0x1021011010011,[.raw 2 0x1f75df5 27 0x5a3b1430142e012b14270a210a200a19121802141c0d7317013102]⟩,⟨2,0x2b3fb2e97cd24f162b870,0x1001011210001,[.raw 2 0x1f75dfd 23 0x19371934012b01281e190a170a11640f01380131012e06]⟩,⟨2,0x9036764e63c38824bad92,0x1010010200111,[.raw 2 0x1df7fd5 23 0x143b143614321431012b0819081602150a102d13012c02]⟩,⟨2,0x4869602965b36ece0df20,0x110011001211,[.raw 2 0x35f5f75 12 0x13202030401330130012d06]⟩,⟨2,0x103665566f5a42455a8536,0x110012000111,[.raw 2 0x35f7fd5 10 0x13202013b0130012c06]⟩,⟨2,0x719962316371001ecd00,0x110200101100,[.raw 2 0x35ff75f 31 0x131025f3b01963832355f2d022b14212a1d141928180217020e280d01c819]⟩,⟨2,0x155da6fb273023e6586c6,0x1010010200101,[.raw 2 0x1df7fdd 34 0x4b3b32384b3719364b344b31322f062b012a0a1914160a100196190138012e012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3538.length) := [(0x9f0d076dd109980942fae8,3,13),(0xb15dbaefac1c26276c1d6,3,40),(0x4247bbfcfa522e951402,13,43),(0xfba752e59ea532dd2481c,13,52),(0xab237b52846a7ea2e17b0,14,14),(0x1c9402e0fc847a8c208868,14,52),(0x795ec40bff16187e376dc,15,35),(0x33710fc616ffa40a4a0d0,16,43),(0xd0d45306184cc0cb8860e,16,50),(0x2dd1e034fdc656a32dc58,17,48),(0x1e91aa95f70394f0e98c,18,43),(0x9c19e25f331603e1bb06e,18,46),(0xbf1c2bd7523fcdc691bcc,18,48),(0x798ae9a018d8e66def91a,19,48),(0x123bcf0b399e9571fa6944,20,49),(0x153d59d0812d059436681a,21,56),(0x1e3506f4ac84d583a437a,24,49),(0x7ae72ebcd319105d76938,25,29),(0x3665b9176c66e512854c6,25,43),(0x26df5055d9003a6753f42c,25,44),(0x558b43fc36f077d3d2db4,25,45),(0xa2517466bda5c23dcbf52,25,53),(0x53b1365aba897daef0e32,25,57),(0xc7c97a4686c0d4bded2e8,25,59),(0x1de1f9f966694f4ddc2c06,26,56),(0xfef71db56472781cb3f44,27,49),(0x1cf9f96d5723a794655070,27,56),(0x9614071874721ab53ccf0,29,29),(0x1339bbf838a5a075200644,29,39),(0x7ae362599f84e064eb996,29,54),(0xe5f36e62a83a6566b5654,29,57),(0x1b71decbf980156f289e58,30,56),(0x1eca59e961bbc93a0689a,31,43),(0x3ef3a875a0dda83aabae30,31,46),(0x16863433690f62c522273a,31,50),(0x57aa432657cee3454b67ba,32,45),(0x553bf7d5a7da079c9a0d6,32,49),(0x44b6db409d80419ec77404,32,56),(0xa39907c25971ef7fa4baa,32,59),(0xcecd57a96d030a23dbd90,33,35),(0x4897490e1d446dedc43238,33,49),(0x3058a1c228b93be88fcf8,35,38),(0xfd1de298760c87994c38,35,40),(0xa4df16bbf9aa894af48a2,35,42),(0x5ba1114ffc75ba2ea94fd,38,49),(0x23d8734e74dd46ac6980,40,43),(0x373eaad35fed0ba5b8a5a,40,46),(0x25873f0e392a038686ae,41,43),(0x9047c6dea800f83df43b,42,49),(0x2fa8ac7691afdd2462456,42,56),(0x23ca51bd458cfb55ace6,43,43),(0x21d655bb97bebd7f11be2,43,45),(0x16dc30211adb49165683a,43,47),(0x1108928af0ed5fd38bc7f,43,52),(0x50881d90e49de6f1b2bb,43,59),(0x2f82bdbd19c508216151ae,44,44),(0x19b3624ab831d2911d9571,44,45),(0x1bcb1dd22e847fe73704ba,44,53),(0x1e7af4d6d3ef357c4a4226,44,54),(0x231053ce1697444469dcec,45,45),(0x2a509f91c1685f995f29f3,45,57),(0x264f4f6cf6e46f6cac808,47,47),(0xfea9bd1360ca17f949e2a,54,54),(0x5af9116e6a6dee7bf82be3,57,59),(0xb3db142061d4633a1891d7,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3538 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3538

namespace W113Vega13.C08.N3539
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3539
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3539.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x9020d6da97220f0db22b8,0x1101001010021,[.raw 2 0x177ddfd 6 0x13a02012702]⟩,⟨2,0x177cd2f40b889a749b54f8,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13a020131020704]⟩,⟨2,0x6c3502aa9b1c65a49a848,0x1101001010012,[.raw 2 0x177ddf7 15 0x13a02193919381931012b0128190b]⟩,⟨2,0x64e49c39afd23b3cb7c50,0x1000210101110,[.raw 2 0x1ff7757 21 0x13802193705340530192d012808210e1d0a033711]⟩,⟨2,0x691f56c29f3c62ea57a10,0x1020110100100,[.raw 2 0x1fd77df 10 0x137022404012e020304]⟩,⟨2,0x14324fbe9956144be65e8,0x1020110101100,[.raw 2 0x1fd775f 10 0x1370224020306012e02]⟩,⟨2,0x704839d5b4847b0e56d8,0x1000110120100,[.raw 2 0x1fd77df 10 0x136020704012e020304]⟩,⟨2,0x6da62022513e94ffc2068,0x1002110101100,[.raw 2 0x1fd775f 12 0x1380137012d020308012e02]⟩,⟨2,0x6d69390b156704cb47560,0x110201010011,[.raw 2 0x35fddf5 14 0x12e02240401380137012d020308]⟩,⟨2,0x4978693e44e1b8c26cf88,0x1101001210001,[.raw 2 0x177ddfd 27 0x5f3a463719342d2f0f2d1e2c032b022a0182231c1201b915012702]⟩,⟨2,0x33d5babc9b342b71f68a0,0x10110101102,[.raw 2 0x3dd775f 15 0x193919381931012b0128190b013a02]⟩,⟨2,0x5cdd4e16d08fb45b2378,0x1001210100100,[.raw 2 0x1f777df 14 0x1380137012d06012e0224020306]⟩,⟨2,0x12a57b9409e64c66c6830,0x121001010011,[.raw 2 0x377ddf5 10 0x12e0201370224020306]⟩,⟨2,0x26c62bd4d8cc40542a478,0x112001010011,[.raw 2 0x35fddf5 12 0x12e0201380137012d020308]⟩,⟨2,0x65c1cf704f385ac48a300,0x1000100120100,[.raw 2 0x1fdf7df 10 0x13602012e0207020306]⟩,⟨2,0x66c760ab32f65f4944780,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x136020139020b020306]⟩,⟨2,0x241053150fccd9144efa0,0x210100101100,[.raw 2 0x3ddf75f 8 0x13102013a020704]⟩,⟨2,0xd0e9de7efea57239aa100,0x110100201100,[.raw 2 0x35dff5f 23 0x1310201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x350a7e635a83383341cc0,0x110100201110,[.raw 2 0x35dff57 21 0x13102010419371934012b01261e190a170a12640f]⟩,⟨2,0x41d7fe67a74e555157be0,0x1001011210001,[.raw 2 0x1f75dfd 21 0x19371934012b01261e190a170a12640f0131020104]⟩,⟨2,0x375816169d0ba002f65c0,0x12110100100,[.raw 2 0x3dd77df 12 0x137012d012706013a020304]⟩,⟨2,0x38f55018f6f50bd958be8,0x120101010011,[.raw 2 0x37dddf5 10 0x12e0224040137020304]⟩,⟨2,0x2a207031e0d275dccaa70,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020133020304]⟩,⟨2,0xd2a1fc4ba0a8c28cfd8e0,0x110011001211,[.raw 2 0x35f5f75 29 0x1320203040a3a0539053714360531052d052c021d0418021602141917]⟩,⟨2,0x304095ab4a9eba2a2e930,0x100101210001,[.raw 2 0x37dddfd 30 0x643202c5317d2f01e12d062b012a01c8240a1e01821902de130133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3539.length) := [(0x6f1e77d4d764a3db55ad8,3,38),(0x9c3c20de67c741d993a90,3,40),(0x18e406a50ad07ae0008,3,42),(0x333f8e88965d0fbb35bb8,13,52),(0x71f0091ceac762c8fa7e8,13,53),(0x2ccf0e6d609a35bad0f50,14,43),(0x51d956b4376d915301698,14,48),(0x348d0ee4c29056492da7b0,14,58),(0x2c7fb678e7e62068c5504,15,43),(0x1c70fea1f602f8162f7328,15,49),(0xbfcd10773455f33f5524,16,43),(0xd6bc7b2c81418ef66cc68,16,58),(0xa616d6082ab1877479d6,17,43),(0x2f557345090182bce2e4c,18,43),(0xc38490fb1d2f60ec2b228,20,48),(0x16a55f8b828d0adbbdbea0,20,57),(0x1c8699ceba63701c306578,21,57),(0x163aee1e391e185ce9f5d8,21,58),(0x456e630a512782385ca90,22,48),(0x3da3e211b12f3a7a45e10,23,45),(0x13d8c9f2ebc109514081b0,23,57),(0xfa7b37c1f1ee579b2f88,24,43),(0x2d8165a259c7dfec45b718,24,48),(0x19bb3f9bbf1cb669292ee8,24,53),(0xa3fca749b324c29884f20,25,25),(0x82f5a6aed7d9ca7c26950,25,30),(0x23c8c29e15f3c2f338766,25,43),(0x1c30a831659a0939ee4fb8,25,44),(0x1a50328fc0c0543dadb530,25,45),(0x48efb19f500db4f9de20,26,43),(0x7adfd8025701b6ca90c90,26,49),(0x302ddcbd1d97a0f20242d0,26,53),(0x24a30765c47b9cea2d478,27,53),(0x1d796161ed38dbe6b3c710,27,57),(0xa5bcf7d776833fda17840,28,57),(0x2b97e1323d90d1bb560018,29,45),(0x7c8197c9517a34027d828,29,56),(0x19025c2a6d1f913fca36f0,29,57),(0x5c5af430fc8aff67d0ba68,30,49),(0x4600ead52a04d5604b1d68,30,52),(0x3a804557692c4939810500,30,53),(0x11dd41e0f1b0bfba1f13e0,30,56),(0x2fc95bf09279ddf28d5460,31,35),(0xc41647fadb41b1fb798e,31,43),(0xa12b615bd2ef75e553320,31,52),(0x7e31c77653e5ba1b49140,31,57),(0x6206ac142820351ed3faa8,32,45),(0x45948dee8f49d221fd5890,33,49),(0x29ee331e6ee6859672300,35,42),(0xc287b53d3493b679cdfc,38,48),(0x17455702cd3cd1d550a0c,38,49),(0x248996d54afe274f7fa88,38,55),(0x13aca4f6c656aa78ca954,40,52),(0x31aeeb4071755c50df1fc,40,57),(0x65725864c40986ad717f0,41,49),(0x614878e0ff3a336e312c,41,57),(0x22ab594595205a06deb48,42,48),(0x4f43e9b3bd9b9f7d94ad8,42,56),(0x1102842715c423390c3f,43,43),(0x292ccf86cfaedd500b583,43,47),(0x7164276e4d7e0d15f6401,43,52),(0x121b39d41cde0c814dbd9,43,53),(0x35c53c67ad126326f6e018,44,45),(0x300972dc81e5ad89066aa4,44,53),(0x3c58f79448bf550d8055e4,46,53),(0x71b39427cd864c05af734c,48,55),(0x2d1ed79163d1813526fb9c,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3539 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3539

namespace W113Vega13.C08.N3542
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3542
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3542.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,21604,0x1101201010001,[.raw 2 0x177ddfd 10 0x1370133012d06012702]⟩,⟨2,0x28be8,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x138020131020704]⟩,⟨2,0x55063,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,13966,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,0x52508,0x1000100111200,[.raw 2 0x1fdf57f 15 0x13002013601330132012d0202020b]⟩,⟨2,398,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013802]⟩,⟨2,24608,0x110100201100,[.raw 2 0x35dff5f 23 0x1310201290521051e0a1a2019051705150511050d6913]⟩,⟨2,13115,0x1012010101110,[.raw 2 0x1df7757 10 0x1360133013006012d02]⟩,⟨2,74001,0x100101011201,[.raw 2 0x37ddd7d 12 0x13601320230012d08013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3542.length) := [(2819,0,0),(7251,0,1),(6948,0,2),(7613,0,3),(5798,0,4),(6997,0,5),(6065,0,6),(6453,0,7),(6316,0,8),(7426,0,9),(7758,0,10),(6264,0,11),(7787,0,12),(3527,1,1),(6823,1,2),(6642,1,3),(6525,1,4),(6742,1,5),(6110,1,6),(6192,1,7),(6439,1,8),(6761,1,9),(6585,1,10),(6211,1,11),(6760,1,12),(0x12d615,1,53),(0x2c84c9,1,55),(3242,2,2),(6641,2,3),(6881,2,4),(6569,2,5),(5593,2,6),(6445,2,7),(5541,2,8),(6109,2,9),(7378,2,10),(6496,2,11),(7777,2,12),(2894,3,3),(5972,3,4),(6792,3,5),(6738,3,6),(6702,3,7),(6994,3,8),(6260,3,9),(5733,3,10),(6619,3,11),(6120,3,12),(2606,4,4),(6776,4,5),(7515,4,6),(7212,4,7),(7580,4,8),(6358,4,9),(6068,4,10),(7450,4,11),(5840,4,12),(0x5fad9,4,54),(3346,5,5),(6558,5,6),(6342,5,7),(6750,5,8),(6954,5,9),(6287,5,10),(6203,5,11),(6362,5,12),(3388,6,6),(7132,6,7),(6565,6,8),(5941,6,9),(6383,6,10),(7179,6,11),(6424,6,12),(0x37ccda,6,45),(0x21898,6,48),(3657,7,7),(6060,7,8),(5948,7,9),(5893,7,10),(6865,7,11),(6678,7,12),(0x1204ff,7,54),(3833,8,8),(7278,8,9),(6546,8,10),(6568,8,11),(5528,8,12),(3499,9,9),(6990,9,10),(6262,9,11),(6238,9,12),(0x1ca338,9,25),(0x3086e5,9,48),(3551,10,10),(6056,10,11),(6601,10,12),(0x9fece,10,56),(3479,11,11),(6013,11,12),(24430,11,43),(3712,12,12),(74138,13,35),(549,13,43),(93811,13,54),(35976,15,43),(0x31abd,15,54),(24576,17,43),(0x2a98c,20,54),(0xca762,21,54),(0x4a0bd,22,46),(0x52cb5,24,29),(19613,24,43),(0xd7938,24,49),(0x108882,24,53),(0x56a7a,24,54),(0x1470d8,25,39),(28752,25,43),(0x405be,25,45),(0xb7a35,25,46),(0xd7513,25,51),(0xce2e7,25,52),(1856,26,43),(71158,26,54),(0x25e09,27,54),(0xced25,29,39),(0x24ce5,29,46),(0x691b8,29,52),(6094,30,43),(0x2f9e4,30,54),(0x17f1fc,35,36),(0xf2b0f,35,47),(0x330af,35,49),(0xecdd1,35,55),(0x1670ed,35,56),(0x39dab,36,52),(0x58940,39,45),(0x5b28e9,39,49),(0x1e1852,39,53),(0xbd670,39,54),(0x4cbb4,39,55),(0x21f814,39,56),(96736,40,48),(383,41,54),(1057,43,43),(15414,43,47),(56668,43,53),(0x1cd47,43,55),(0x123637,44,47),(0x742bb,44,49),(0x13473a,44,53),(0xfc835,44,55),(0x2b6558,45,46),(0x28318b,46,49),(0x722ed,46,54),(0xab16e,46,55),(0x9ba3e,46,56),(0xde2af,48,48),(0x357d83,48,51),(0x615a8,48,53),(0x1cf0de,48,56),(0x227eef,49,50),(0x23a846,49,52),(0x259d80,50,53),(0x5c298,50,55),(0x5b084,52,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(32604,![2,1,4,0,-2,0,1,-2,1,4,-1,-3,-1]),(79,![25,6,40,0,-18,-4,13,-21,11,36,-12,-33,-14]),(642,![6,17,-8,-9,-12,14,4,7,23,-16,-40,19,-30]),(3258,![2,4,1,-1,-2,-2,-4,1,0,-2,0,0,2]),(4,![12,-7,-3,34,-4,16,13,34,-23,-4,-40,-23,31]),(399,![38,24,31,3,-28,8,-21,-35,4,40,13,-40,8]),(457,![28,9,7,-40,-40,9,6,8,22,-24,-32,18,-26]),(579,![8,9,21,-7,-10,-7,-9,13,-40,-27,4,6,32])]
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
theorem conclusion : AffineWireTree.Solves t3542 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3542

namespace W113Vega13.C08.N3544
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3544
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3544.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,23403,0x1101001012011,[.raw 2 0x177ddf5 6 0x13902013802]⟩,⟨2,0x515a6,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013802]⟩,⟨2,0x31d6c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020132020904]⟩,⟨2,0x3a297,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,14539,0x20110101100,[.raw 2 0x3fd775f 8 0x13802012e020c04]⟩,⟨2,0x275df,0x120101011001,[.raw 2 0x37ddd7d 10 0x1380137012e06013302]⟩,⟨2,19370,0x110011000211,[.raw 2 0x35f5ff5 8 0x132020130020904]⟩,⟨2,5848,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3544.length) := [(6102,0,0),(11966,0,1),(12985,0,2),(12673,0,3),(13143,0,4),(12589,0,5),(13254,0,6),(12607,0,7),(12736,0,8),(13586,0,9),(13301,0,10),(12427,0,11),(13252,0,12),(5660,1,1),(12967,1,2),(12227,1,3),(13483,1,4),(12425,1,5),(13652,1,6),(12605,1,7),(12212,1,8),(14426,1,9),(13803,1,10),(11893,1,11),(13482,1,12),(0x4fc440,1,36),(0x15c2ef,1,45),(0x20e706,1,49),(0x38544c,1,53),(0x4cbe66,1,54),(0x8fc9e,1,55),(6388,2,2),(12856,2,3),(12819,2,4),(12813,2,5),(12738,2,6),(12858,2,7),(12833,2,8),(12669,2,9),(12730,2,10),(12908,2,11),(12729,2,12),(5887,3,3),(12793,3,4),(13747,3,5),(12590,3,6),(13424,3,7),(11797,3,8),(13255,3,9),(13638,3,10),(11920,3,11),(12549,3,12),(6150,4,4),(13565,4,5),(12193,4,6),(13176,4,7),(12887,4,8),(11985,4,9),(12579,4,10),(13055,4,11),(12353,4,12),(5610,5,5),(13666,5,6),(11840,5,7),(13657,5,8),(13361,5,9),(12419,5,10),(13282,5,11),(13599,5,12),(6121,6,6),(13379,6,7),(12600,6,8),(12122,6,9),(12670,6,10),(12972,6,11),(12250,6,12),(0x115464,6,45),(6122,7,7),(13373,7,8),(13187,7,9),(12590,7,10),(13132,7,11),(13325,7,12),(5909,8,8),(13252,8,9),(13585,8,10),(11924,8,11),(12582,8,12),(5722,9,9),(11991,9,10),(13679,9,11),(12206,9,12),(5992,10,10),(13708,10,11),(12707,10,12),(5945,11,11),(12871,11,12),(6154,12,12),(0xf99a4,12,57),(24893,13,43),(0x48087,13,57),(0x331c4,14,57),(8446,16,43),(0x23198,17,25),(0x43c3f,21,51),(0x4dffd,22,35),(0x675dc,22,46),(0x21e0f,22,52),(0x47544,24,25),(0x371ea,24,29),(30895,24,43),(0x103907,24,49),(0x8a40c,24,53),(0x5744c,24,55),(0x412bb,24,57),(96492,25,27),(56624,25,29),(30059,25,32),(0x81ec3,25,39),(20106,25,43),(67750,25,44),(22010,25,45),(0xe358d,25,46),(54785,25,49),(0xccb07,25,50),(0xfa692,25,51),(0x7583c,29,46),(67228,29,48),(0x384f3,29,50),(0x3d764,29,51),(19845,29,52),(0x1ab95,30,54),(0x228f24,35,36),(0x73c9e,35,49),(0x30f3a1,35,55),(0x304f5,36,50),(0x1ceb90,36,57),(0x134781,39,45),(0x211259,39,49),(3232,42,52),(59475,43,47),(18169,43,53),(4396,43,54),(0x18da0,43,55),(78293,43,57),(0x975d2,44,45),(0x18658c,44,47),(0xdbacb,44,54),(0x1574cc,44,55),(0x23f4e,44,56),(0x20399f,45,46),(0x183c0f,45,48),(0x83a40,45,50),(0x7f477,45,57),(0x283305,46,49),(84129,46,53),(0x198b67,46,55),(0x47649,47,54),(0xc8747,48,48),(0x2253c8,48,49),(0x19db14,48,51),(0x1d97af,48,57),(0x41c8f6,49,50),(0x11c726,49,51),(0xfdce3,50,53),(0x17e9b7,50,55),(0x208f6,51,53),(0x51538a,51,57),(90587,52,52),(0x3f4cb,54,54),(0x13f5be,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(66769,![3,0,4,-1,-3,1,1,-2,1,4,-3,-2,-3]),(129,![21,40,-4,16,-18,8,-18,5,16,-38,-25,25,-15]),(1714,![4,2,0,-29,-14,40,-19,25,-27,-6,16,-18,-18])]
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
theorem conclusion : AffineWireTree.Solves t3544 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3544

namespace W113Vega13.C08.N3546
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3546
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3546.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x854855e859ebca565a4c,0x1000100111200,[.raw 2 0x1fdf57f 15 0x13002013601330132012d0202020b]⟩,⟨2,0x18605b70ca9c86e086ac,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x271a944892fcd773a534,0x1020100110100,[.raw 2 0x1fdf5df 12 0x1390130012e020c08013602]⟩,⟨2,0x3053a7a15872c366cdc,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013802]⟩,⟨2,0x51290bda9a0650bef84c,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020133020304]⟩,⟨2,0x6786db253857ce5a0a94,0x120101010001,[.raw 2 0x37dddfd 12 0x1390137012e060133020304]⟩,⟨2,0x609f2dbd4f1bb0cbd38c,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020138020c04]⟩,⟨2,0x41e384a82c5eecafd13c,0x20110101100,[.raw 2 0x3fd775f 8 0x13802012e020c04]⟩,⟨2,0x17e528705772d0428a8,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x5c1313130f7bd796a5bc,0x100101211000,[.raw 2 0x37ddd7f 24 0x13a0203c233122b172a052905263221321a01e616088111]⟩,⟨2,0x171b167846de3aae450,0x110100201100,[.raw 2 0x35dff5f 23 0x1310201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x110817995e585a50ef08,0x110011000201,[.raw 2 0x35f5ffd 10 0x1340201300209020106]⟩,⟨2,0x4c9637d50cc63862b664,0x110011000211,[.raw 2 0x35f5ff5 8 0x132020130020904]⟩,⟨2,0x93f879d1956f6baa30,0x110011001211,[.raw 2 0x35f5f75 12 0x13202030401330130012d06]⟩,⟨2,0xa6ced5102955a4bff8,0x1000100110102,[.raw 2 0x1fdf5df 11 0x1930012b012a1907013602]⟩,⟨2,0x2301f53e556fb79c5fc,0x1011010200111,[.raw 2 0x1d77fd5 24 0x3c233122b172a052905263221321a01e616088111013a02]⟩,⟨2,0x14502e74b3ab3533764c,0x1000200111110,[.raw 2 0x1fff557 14 0x13002010401390136012d020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3546.length) := [(0x117a95ee5315cf32d168,1,42),(0x20868711ea9e2cb36bf0,3,42),(0x3f66cdc4556c61eb5b8,13,48),(0x1022a8088f6c89385c738,13,55),(0x6b2028e1431716017bc8,14,48),(0x9bbb392d2deb15ec8d8,15,43),(0xc25de0f6b7f99a9fcbb4,15,48),(0x2e5f6467e758ac59ebb0,15,58),(0x118eb3d4999be7ebbfc30,16,48),(0xb862dbcb8598115af68,16,54),(0x168f59855a341dd7a8acc,17,58),(0xb38f6cf92f8f27831b90,18,48),(0xd5d4e5d7501cd262c10c,19,48),(0xccb7722b48b3d5b2ffe0,21,51),(0x4c08fe7f5826a8a0eb4c,21,52),(0x1e69ff662342a9d9f7b8,22,25),(0x17c97a2e2cd342895a78,22,26),(0x46ec49ad97665b76608c,22,51),(0x6615f4097ffaaedbdf4c,22,52),(0x1039ddf5c26e22008c134,22,54),(0x1057ee8515b88d4a356c,23,46),(0x4873c748b86cde4d55d8,23,51),(0x1e69ff662342a9d9f7b8,24,25),(0xbebe49c1ba8de92408a0,24,29),(0x34423219a22798ac69c0,24,45),(0x2e362cf08dbc755c8a0,25,25),(0x1ac3cf9989d49f121160,25,29),(0x33650bf65dc2bf78cb0,25,43),(0x2b0bf65d92f22120b3c8,25,45),(0x2e630df6d18ff8674e0,25,51),(0x2e5f6467e758ac59ebb0,25,57),(0x86efa0fba051c73f67c,26,43),(0x911e32baeb3f824b4e8,26,45),(0x253fece867c591662bd4,26,53),(0xb633217b75abc4d4f14,26,55),(0x424cf24593fb30a14768,29,29),(0x1371b5ab6606ecd46e30c,29,46),(0xe8a9e4adca8787405df4,29,50),(0x1b7093fd3f9631d5640,30,43),(0x2d9d39fd4c70a7aa23a8,30,58),(0x732febe1a959e2a4616c,31,49),(0x32f143091d96c1811768,31,50),(0xaf3ff30a9bab9fe19244,31,54),(0x22b7db0067aa99884844c,31,58),(0x10a6fa81b1b3a5dd88ec,33,45),(0x4bd2b8f3e5c60dc383c,35,40),(0xa8f4c37aa174cda7ff2,35,43),(0x8d608da50ead37a0f35c,35,55),(0x2b388198c55a7626ab,38,43),(0xc85eae8a0ad46feb114,38,55),(0xcb9128af8b8a456b64e,38,58),(0x8b52b219d7bf386bceb0,39,57),(0x59e3d4c04763cbcebf,40,43),(0x1f834e2b2c96dbd9750,40,50),(0x8026357261221b809b6,40,51),(0x44b7f0075b35c05e39a,40,52),(0x35a0b6b450665699ddee,41,58),(0x13f1056460ed3e115bd4,42,46),(0x345aa37e8df224f5cb20,42,50),(0x901d7cc7ab2e4e9305c,42,54),(0xcd0e1dac55b75ec133,43,43),(0x1eb99a84648e46e2bea1,43,47),(0x8c24d571afba9072efa,43,52),(0x563be232ff69ab961c,43,53),(0xf59a1a831f864c3ec6d,43,54),(0xa02684cc15e08853741,43,58),(0xf566b1df3a2b5480701c,44,45),(0xa4c108fe073801e9406e,45,45),(0x4b12a6b70c104da747aa,46,53),(0x2e0257c6db2a7b6762fe8,46,55),(0x2a98c18b97c3aaf233b9a,50,55),(0xbfff064b2d528c6bc6c4,51,55),(0x1038c29fc28cead57a246,52,55),(0x12c3ab3a116cf73f92aa2,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3546 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3546

namespace W113Vega13.C08.N3548
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3548
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3548.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x742b9d986602735a44,0x1000100121100,[.raw 2 0x1fdf75f 34 0x13002048d3b643905bc3601af34642c1c2b03290a26018c1e01d21d01dc0d0aad17]⟩,⟨2,0xaf1ef5a0acdc64aa7c,0x1000100111200,[.raw 2 0x1fdf57f 15 0x13002013601330132012d0202020b]⟩,⟨2,0xc42069f62d2933d4a6,0x120101010001,[.raw 2 0x37dddfd 12 0x1390137012e060133020304]⟩,⟨2,0x49c33e3358b520f8f4,0x20110101100,[.raw 2 0x3fd775f 8 0x13802012e020c04]⟩,⟨2,0x76b825188cbc08052,0x120101011001,[.raw 2 0x37ddd7d 10 0x1380137012e06013302]⟩,⟨2,0x3255cdfbffc70bf682,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013802]⟩,⟨2,0xa8b8f6a56107ca780,0x10210101100,[.raw 2 0x3df775f 10 0x13802012d020c020106]⟩,⟨2,0x50677842e2499153e,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020138020c04]⟩,⟨2,0x89ef7c5a53f754808,0x110100201100,[.raw 2 0x35dff5f 23 0x1310201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x329443582ce0dcd29e,0x1101021011011,[.raw 2 0x177dd75 10 0x13b0137013606013902]⟩,⟨2,0x251c2bda1188bbd7a0,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x1ee38e0046b1521744,0x100101111200,[.raw 2 0x37dd57f 10 0x1320130012c06013a02]⟩,⟨2,0x45eeb44008c658b99e,0x110011000211,[.raw 2 0x35f5ff5 8 0x132020130020904]⟩,⟨2,0x2d65895311885b963c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13a02012c02]⟩,⟨2,0x26ac75acac1718b7ea,0x1001010121110,[.raw 2 0x1f77757 12 0x13b02030401390137012e06]⟩,⟨2,0x13083b062473d6ae00,0x1010010200111,[.raw 2 0x1df7fd5 10 0x13a0224022306012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3548.length) := [(0x83297ca404092edd00,1,14),(0x7d34d7cc1386220430,1,17),(0x13d803b2cb529e47b4,1,26),(0x1c3113591b098343b00,1,27),(0x272152bf22baed18d88,1,30),(0x29eea6dd4fe29c495a,1,38),(0x37b8182ae662f13c1e,1,42),(0xc6b205d96e5e8b414,3,41),(0x65c56d8464e61bee588,3,55),(0x3c5a46f304db156a908,6,45),(0x327ed54cfc83fe4ea,13,43),(0x35aaa6461d25c840b4,14,14),(0x111fadea95f34e99098,14,35),(0xd638e99edc61eb0304,14,48),(0x435e4c0e1630711ec4,16,35),(0x2f19812d6bdd132fe38,16,48),(0x1fe6bb920e727e2c508,16,54),(0x176fe789adc10ad874,17,48),(0x77217f3c4989a18192,18,48),(0x8c4fc34cabc84d1eca,19,48),(0x7dec7c8a2539fdee2,20,43),(0x18e4d646bb3dc49171c,22,35),(0x50b107d48a34dc9398,22,52),(0x3ecad5886c46817a2,24,43),(0xbe56b368ab719bd752,24,48),(0x7e536e4117a62e4124,25,35),(0xa730a21c2e804158,25,43),(0x2c429d859fe5364284,25,44),(0xf132f9c3330fd68976,25,46),(0x5b0dfab167a5b70134,25,49),(0x14e9c848795bb114fec,25,52),(0x1080f865f56040f10b0,25,54),(0x52f1ba8de792138998,25,57),(0x20789134f8b9b66f532,25,59),(0x8fa7267f6a021bff8,29,29),(0x5712a67d1da7f6c73a,29,46),(0x9c63ba14f874d7e4f2,29,57),(0x4a2a4960b8ef037e8a,30,49),(0x7bbc58365337961698,30,54),(0x15db911ccc4087a6df0,31,35),(0x45e5a13a5010c1315a,32,49),(0x1a33fa757af27f2321c,34,59),(0x1dd101b68fbc6f69e8,35,42),(0xf29210a4806c20a9b4,35,53),(0x612a52d1144d9ed7d98,35,58),(0xc2268af769d6dad0f,39,43),(0x168475ad7f7f79deaea,39,44),(0x16726213a2a50e195b,39,57),(0x1f4c3b9a25776744c8,40,54),(0x274459dc51cecc39,41,54),(0x2116c3cb9c584cfb82,42,54),(0x27f7927784d39a3a2,43,43),(0x916871c3cf3b08f8ce,43,47),(0x241af337bcb0858c71,43,54),(0x6a6f05978183262eb,43,56),(0x11f13730fe8f08dadd,43,57),(0x262d8f964ea344cc3c1,44,44),(0x2c4524927d61832ca67,44,47),(0x225c42c1b291a5f545d,44,57),(0x16ad6d44e8ccdda6343,45,46),(0x729c00216236ed30a0,45,50),(0x1214ed26d8beab0d48,45,54),(0x11670625d11035c98b9,45,59),(0x855e01cf4388554c812,46,55),(0x40dcb5d9b3c3073406e,47,47),(0x210900db6f13da8e77,47,54),(0x14b7422ff18a195490c,49,50),(0x45d533c9a955e79f061,49,52),(0x5a2f788b2562f1972,49,53),(0x294f57f44cdf2d2efa9,49,59),(0xc45f96414112a2ad83,50,53),(0x57891d3939aa6261b16,52,55),(0x15509036ac70db2a0d8,53,53),(0x13a47aa7dbcb820dbf2,54,55),(0x6bb66cecf7baee91ee8,55,59),(0x1b01c0906b0e864fc4b,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3548 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3548

namespace W113Vega13.C08.N3549
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3549
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3549.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x28d6844d652f02c7f904ec,0x1000100111200,[.raw 2 0x1fdf57f 15 0x13002013601330132012d0202020b]⟩,⟨2,0x224db58dee400aa289ad08,0x121001010011,[.raw 2 0x377ddf5 30 0x12e02373b1e3a46381e3505342d334b300128041906181010100d019119]⟩,⟨2,0x8aba2fac1af4d03b4054c,0x1000100121100,[.raw 2 0x1fdf75f 31 0x13002143919360f32232e052d0a2c012b061e02190c18120d0a0b1e014b1b]⟩,⟨2,0x5eaf2d3d2cee86f3f4368,0x1000200111100,[.raw 2 0x1fff55f 25 0x13002053b053905360a2d021b021902140210020d0a010f15]⟩,⟨2,0x4a5b6c927184c8583eba0,0x110011000211,[.raw 2 0x35f5ff5 8 0x132020130020904]⟩,⟨2,0x20359ba77176bfa657dfc,0x110011001211,[.raw 2 0x35f5f75 12 0x13202030401330130012d06]⟩,⟨2,0x34f35a6881dfac56a7e46,0x110201001001,[.raw 2 0x35fdf7d 23 0x13b02053305320530052d021d0219041802100a010a13]⟩,⟨2,0x6f0102ac1d5c145a35adc,0x110201001011,[.raw 2 0x35fdf75 23 0x13b0201040539053305320530052d06180213020d0f11]⟩,⟨2,0x934c56c20c9711fdf4c72,0x110101001002,[.raw 2 0x35ddf7f 25 0x13b0214330f32012b021b081a021906180613021102102815]⟩,⟨2,0x49ea1e18d9b8a5beb3708,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13802012d0223020c020108]⟩,⟨2,0x91668b98a0dcc057a86cc,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0xef68bf6aa97295e84eb8,0x20110101100,[.raw 2 0x3fd775f 8 0x13802012e020c04]⟩,⟨2,0x4551de432bae2b4d14b10,0x1000200111110,[.raw 2 0x1fff557 31 0x130020104323b0a3a37393236412d012a0a25041910180410040e0e0d6919]⟩,⟨2,0x31381393f49329422bd68,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x23a75b361311cfc87885c,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013802]⟩,⟨2,0xdec59497690c18e669c3c,0x110011001201,[.raw 2 0x35f5f7d 14 0x13402030401330130012d020108]⟩,⟨2,0x5df984c6a91a250e6ba54,0x100101111200,[.raw 2 0x37dd57f 10 0x1320130012c06013a02]⟩,⟨2,0xaf78a8bc52be4793592e0,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013102]⟩,⟨2,0xf4ee96186b730563a798,0x120101010001,[.raw 2 0x37dddfd 29 0x143b193905370f340f30142f012b0220101d020e080d41170133020304]⟩,⟨2,0xd8f28bd41171071c82624,0x110100201100,[.raw 2 0x35dff5f 23 0x1310201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x601a832cf87e8d422ae8c,0x1001010110102,[.raw 2 0x1f775df 23 0xd2b072a012602ac230a1a78183c0e02c50f013b020104]⟩,⟨2,0xe0eccf59fcfec7dfd1164,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13a02012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3549.length) := [(0x54f53b680f16d9e7b7704,1,42),(0x193a47fe51089db100d6ec,3,41),(0x5126accff8469a669609c,13,43),(0x18bd9e3f4dc7505c54c2c8,13,47),(0x159d7b236868b125892440,13,49),(0xfd352b3a076bc9820407c,13,59),(0x1186f9efc737bda6f32f40,14,14),(0x15f1ec844e02cd466ce5a8,14,48),(0xbb8cf954d2e5a7d20e2d0,15,35),(0x1d5ca450d90b13203c4700,15,48),(0x4513986dfe98c724d4058,15,49),(0x5e1e11e4fedf03c0d7800,16,16),(0x1a8e76f3946e1b8509b28,16,43),(0x266f51ece8fc3278eec000,16,49),(0x6f9656feefefb168327bc,16,52),(0x3048d12b769be08a3aaa0,19,48),(0x1989910486273727d0c70,19,52),(0x45ff13baf2ed1d92b52c5c,20,54),(0xe139fbd75c58dcad574f8,20,57),(0x40d581d10991f6d0e76a8,21,25),(0xdb9072500fb64271c55b4,21,45),(0x153e04c10be16ba46d4ba4,22,50),(0x136d0e4578ae3d5a4f6270,22,58),(0x32a9b85dc142f3b7862ff8,23,35),(0x3c08152c488e770fd4048,23,57),(0x3db1dafa14aca21919900,24,43),(0x3c0188a87ce313e2104e0,24,44),(0x36ec22adfc5191ac8d8ce8,24,45),(0x1b601c21b1acae13f43bc4,24,49),(0x16045bf5286fc101fab670,25,25),(0x1b1cbd15234d838c7f4fb8,25,27),(0x28cfe5742254f0448ebe0,25,44),(0x33b4e75d745be4b27977fc,25,45),(0x65cfe9cbeff6c8d27248,25,52),(0x9245d8b527260de84b0d8,25,57),(0x4c22986ce4ae63c5b9429c,27,59),(0x100d33f93a69d8b65dadc0,29,29),(0x65337371c5dd0cda20a14,29,39),(0x13465ac959fbf551ae9f60,29,44),(0x37e0e71983605c09d958fc,29,45),(0x1e6b01ec569de24b2ffd70,29,57),(0x22348b746e58422bcbfd4c,30,59),(0x4ed701664222592665808,31,35),(0x10216d911fa11322f2a8e8,31,49),(0x10999c8cf3da41e07c1e60,31,54),(0x31d2ca7b945941a6a3e11e,31,59),(0x61215112caa2fa72ac324,35,38),(0x951590f2abf03915033e4,35,42),(0x10f0f350ccb78da3d4de1c,35,43),(0xb6587ec790441a2b203d9c,35,55),(0x45b555c02704c08a0e130,38,48),(0x177c3122d5284a4c3d7ea,38,49),(0x48194082156f2717a46b1,38,59),(0x30d30ee671651e72bf8d4,40,54),(0x20f1d512c50238876202a,41,48),(0xed567c12eade541c3d9a,41,52),(0xa594e8f2487090da864ec,42,50),(0x186f6bfcafb24c338876,43,43),(0x3e5ce3c10d69fd474b1b2,43,47),(0x1858881e44fa33ba81e7c,43,55),(0x10b57878034027bda1a400,43,59),(0xd91973c4ba941adea8c00,44,44),(0x5fe8c1cebc47a9caecc81c,44,45),(0x3111d20af6c2e19928494e,47,47),(0x26f8cc843569d587097664,49,55),(0x26c1163777ce6849de0058,52,55),(0x255bc359323542ee593379,52,59),(0x12c36dc81b9937da1f804c,54,59),(0x174fa88be7dcbbe6aa0b66,56,57),(0x73c111c43d2e397494312a,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3549 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3549

namespace W113Vega13.C08.N3552
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3552
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3552.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x17515e8480d7ed1526c6378,0x1101001010021,[.raw 2 0x177ddfd 8 0x139020c04012702]⟩,⟨2,0xcf5ff3628851b86de6b5ec,0x201001010011,[.raw 2 0x3f7ddf5 27 0x139024b35193401af311930032b0828281878101e0f460e03db15]⟩,⟨2,0xc31275acc0bd9c2d9a48,0x10110101120,[.raw 2 0x3dd775f 8 0x127020139020c04]⟩,⟨2,0x1967a857b235e63d8f2b734,0x1000110121100,[.raw 2 0x1fd775f 25 0x19380f3719350a300f2f022b041e04190e18040f4615012e02]⟩,⟨2,0x767b68b7973f95dba5d66,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1612219eb604fb29e7581a6,0x101201011001,[.raw 2 0x377dd7d 12 0x1360130012d060133022404]⟩,⟨2,0x190a9877f53a1d2d2ff618,0x1010112101100,[.raw 2 0x1dd775f 8 0x135020a04013902]⟩,⟨2,0xbaf711b59629a2ab5d8414,0x1000200111100,[.raw 2 0x1fff55f 12 0x1300201360133012d022408]⟩,⟨2,0x673baf1496d08fd967ce56,0x10210100110,[.raw 2 0x3df77d7 14 0x13702240401360130012d020c08]⟩,⟨2,0xdd8c701861f93da51d1e84,0x102101010001,[.raw 2 0x37dddfd 10 0x12d0201360133013006]⟩,⟨2,0xb0991313588eca23ab2724,0x1000100211100,[.raw 2 0x1fdfd5f 31 0x1300264394b377d363231032b062a03290428019623281e14190a1602ac19]⟩,⟨2,0xd768186bdb9c597d1ddca2,0x1100101010021,[.raw 2 0x17dddfd 14 0x1390224020c0601370136013006]⟩,⟨2,0xcffcb35a8e5f387e325ada,0x1010110101102,[.raw 2 0x1dd775f 31 0x3235193432313230052b012a04280196240a1f28161e14140e01af19013902]⟩,⟨2,0xab5a1109f5b39986e8c6ac,0x101001021011,[.raw 2 0x377df75 17 0x13901360130061933012b012632241909]⟩,⟨2,0xa3cf2dafc5cd5e58739b06,0x210100101100,[.raw 2 0x3ddf75f 36 0x13102079d3904d8387d3401e12f092b0e28281f02981901b418281001b40e280d08fe19]⟩,⟨2,0x6940d0d4c2ca82bccca0d0,0x110100200110,[.raw 2 0x35dffd7 25 0x1390133013102240819391936193519331930012b0128190f]⟩,⟨2,0x6663b7302d1bab501e8cfa,0x110100201100,[.raw 2 0x35dff5f 26 0x13102012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x2b863af82a29dcfa776842,0x12010101110,[.raw 2 0x3df7757 12 0x1370136013006012d020c04]⟩,⟨2,0x941f8b81d28cf9d62d5e2e,0x1011010100120,[.raw 2 0x1d777df 12 0x13302013901360130022408]⟩,⟨2,0x9912f904e10c0dafdc7d24,0x1110011000211,[.raw 2 0x15f5ff5 14 0x132020c04013701360230012d08]⟩,⟨2,0xdceea94a71e3300f0d80fa,0x1110011001211,[.raw 2 0x15f5f75 16 0x13601320130020c0801370130012d06]⟩,⟨2,0xa629bd5a2cda8b7acca57a,0x110100101200,[.raw 2 0x35df77f 27 0x131022339053719350a340f30012b022102180c14040e080d1917]⟩,⟨2,0x58b83168a2f1f9ca1e0eb6,0x100101101200,[.raw 2 0x37dd77f 29 0x13901350131060a3905370a340f30012b022102180c14040e080d1915]⟩,⟨2,0x7601811eda536c2bbc927e,0x1021110001,[.raw 2 0x3f7d5fd 15 0x193919371935012b0128190b013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3552.length) := [(0x2bf0cac873befe58c42e6a,3,38),(0x8c7fea38b07c408e7b8c2c,3,40),(0x8c7920c2b4124a28dc3ddc,13,14),(0x4546f69af0e28221a2aab4,13,52),(0x1d0bdf73e5049a76d3c7c0,14,14),(0x1d8d09b702e24f4d9334e24,14,22),(0x825756759e24921e010de2,14,43),(0x6da9d75c51e4e15280efde,14,54),(0x2fe77c4f0d0fd8ec7039be,15,43),(0x1ad85fcd941f912a96d9e10,15,48),(0x314eecf337dc9cfaa057e0c,15,49),(0x14fb958ffc888e160808158,16,16),(0xc3460a3557e15cfeb19634,16,31),(0x36335e7d6c72f5df377a22,16,43),(0x178842b49efb43e7b8b3c8a,16,47),(0xc90711d1d5c368e390904,17,43),(0x393bd1c593fa07b53f889a,18,43),(0xf28d01b87ef6d64ba2ba8a,19,57),(0x8a1a4efe664698665aa3c8,20,24),(0x395f67b501b7176073631a6,20,55),(0x6509d5a0f88829b6b73e6e,21,52),(0x17ac2b92ff9cb086b1be62a,21,54),(0xa4d9da4a224738cb0db5ae,21,55),(0x1f0069af4ed92f53b5e068,23,24),(0x25f5617f668fe23febdd4,23,43),(0x7ac733daa928dc00625cce,23,55),(0x17a9d76cd601cfaa8291da,24,40),(0x205eb73e5344a4adfa5286,24,43),(0x123ec0df214fbc2f5ad69a,24,48),(0x1c8e4616410709895e5056,25,43),(0x290599783f99dd3ab5da48,26,43),(0x5f038502995bf30c8726514,26,53),(0x9c97cd94d6565cdc053320,28,45),(0x155c4903c3ffd4f892ac968,28,53),(0x2c93eb43432dabea8de120c,29,29),(0x26353a3eceefeaebf8c30c,29,40),(0x26b490eeb879a67e950c3ea,29,45),(0x65e4f6ae1a23af35bb4420,30,31),(0x1b41550ec1d512f0c91cf7e,30,49),(0x8f41e35c0fdcefcc99a32c,31,31),(0x931bfe275ebfc4dc223e38,31,32),(0x3a6ef10b02fd7e00443d0,31,43),(0xee0bf7352a3aaae7b093ca,31,47),(0x289335aa7766c0088ee4aae,31,49),(0x4592f2ac8015ff8ce5ac09c,31,52),(0x3d2a940fe6049b68b83d254,32,45),(0x4735539d20fc70a61503d2,33,47),(0x1f89b8da465325469bff28,33,49),(0xa7899fdf258b456637a41c,33,52),(0x50f6e2a6ad3b58a80818,38,40),(0x90cb8ff4768fbcd14f8c9,38,48),(0x19d0ccaffe032c90f0736c,38,49),(0xbcf43cc4f3627056e16f61,38,53),(0x61902d33a653bda8d6f7c9,39,42),(0x81adbe1618d2cca3bff7a,40,43),(0x81d527c47964d22ded532,40,54),(0x6ebba09d4af11309bd6bb1,40,55),(0xb44b1c54e9e9da9ee6eb6,41,49),(0x8c38fd7c799732d4bca271,41,52),(0x8b37a7205672d1f5bb1e1f,41,53),(0x99027c0bb5f51e899ee988,41,57),(0x89c92236a87a104fb9ddd5,42,48),(0x449b90baf9910455a16e3f,42,49),(0x111c2106e1d636555c5df03,42,53),(0x3ba36334147608ee5817f2,42,55),(0x1096dd07c7959c3bf16d913,42,57),(0x3b47e20369b23617e8aac2,43,47),(0x46f85534ba4a5f51657ec,43,53)]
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
theorem conclusion : AffineWireTree.Solves t3552 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3552

namespace W113Vega13.C08.N3554
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3554
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3554.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1a2ddbc3daa1e563d0,0x120101011001,[.raw 2 0x37ddd7d 10 0x13a0139012d06013302]⟩,⟨2,0x1ad91cf9d29f9cd124,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013902]⟩,⟨2,0x3a89750d48e0f6648,0x1020110101100,[.raw 2 0x1fd775f 6 0x13902012e02]⟩,⟨2,0xde2ec19181b0c2370,0x1000100121100,[.raw 2 0x1fdf75f 25 0x130020f370536052e0f2c012b041f041e021b0218100d2d15]⟩,⟨2,0xe8eb2bfc29bfc1800,0x1000100111200,[.raw 2 0x1fdf57f 23 0x130020537053605340532052e041b021a0211020e1913]⟩,⟨2,0x9a6349a49aea8fb80,0x1000200111100,[.raw 2 0x1fff55f 12 0x1300201360133012d022408]⟩,⟨2,0xf0b6e501f0161b20c,0x110011000211,[.raw 2 0x35f5ff5 8 0x132020130020904]⟩,⟨2,0xbff7f6059f0e5ca10,0x101201010001,[.raw 2 0x377ddfd 25 0x12d02053a05390538053005270a2402190215041402101915]⟩,⟨2,0x21a94d88eb450252c,0x110100201100,[.raw 2 0x35dff5f 23 0x1310201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x15223995169bdf237c,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x17c57795228fa9fee8,0x101101210000,[.raw 2 0x375ddff 23 0x137012f012d06053a053405300a240219061602100f0f]⟩,⟨2,0x39f64afa523115024,0x1101001211001,[.raw 2 0x177dd7d 14 0x12d0223020c0203080137022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3554.length) := [(0x20c97eada0f05caf88,1,14),(0x3a2b90a1ec0c110f18,1,25),(0x50a33cafeb503623f8,1,50),(0x4e3ea302dbb823f5c,3,38),(0xcbfb92330d7b9bb64c,3,55),(0xe09dca1745f792c46,13,45),(0x4088db6934401f3cf4,13,53),(0x14f4970201541637b0,13,54),(0x2b46f872c5d015c1ec,13,58),(0x12fc325eb9a808c788,14,25),(0x2439eedc735ead2168,14,35),(0x2c282a1138fea3c674,14,50),(0xb857ed359f8efa170,16,48),(0xb770f55c30a9fdd3c,16,58),(0x7225760749fbd677d4,17,45),(0x31470ee9b1114db434,17,48),(0x137288bad036ba40e4,17,58),(0x5ecafc21c508aa310,18,52),(0x19b763e12e997367c4,19,48),(0x2f9b3dd3c106c8a46c,19,52),(0x55ee2847534e3e1d4,20,48),(0x7d333826bc41470b50,20,55),(0x31313db075794884d0,20,58),(0x3931938bff1585692c,22,48),(0xa534fadc344f1031c,22,52),(0x25252f13bd09096e1c,23,55),(0x260ce735b8d731a08,24,43),(0x31b1d21c453e10d844,24,47),(0x44a2aa105ceaa848bc,24,58),(0x5691a3d6b3dfaf3e8,25,26),(0x91b8fae1a1b252e808,25,35),(0x9c580fac3c60783aa0,25,45),(0xcd096e39de273ab4,25,49),(0x254002d56c2d2efdc,26,48),(0xc8e7ba650d4ed70d8,26,58),(0xec8bf792ff4abcfaa,27,45),(0x1862212fc85d78d908,27,58),(0x55a807515c649f32ee,29,45),(0x1adc5d947d1bd963dc,29,53),(0x5ca8350c70ca3596d0,29,58),(0x15660e406cdcaf7f90,30,45),(0x3078c241d7ea496d5c,30,47),(0x9918bff42c899835c,30,53),(0x31c954699dfe8e0d78,30,58),(0x66aee6ed7c3d368dc,31,52),(0x5fcaf1d357c29496c,31,58),(0x2644d65d2954d4848a,32,45),(0x411797a471d0b2f378,35,35),(0x1a4f35f17bc1c9fd5d8,36,36),(0x408951db0148ee3230,36,39),(0x1ee9bd4a6b19053994c,36,55),(0x30f6760644982a591,38,45),(0x3ab6f82ac92518990,38,53),(0x1e04808b3613c4e9c,38,54),(0x8dcf005c7da50910,38,58),(0x1d6323ca8131dbe3f6,39,55),(0x173690943014bb30,40,43),(0x7a57a53e96867328,41,53),(0x474c30c440fd3bfd0,41,58),(0x398426ce48a12d63a,42,53),(0x86ae12e16afd580e,43,43),(0x1ddca5a5105eff664,43,45),(0x1277f4d18301821c5a,43,47),(0xe0586b8cb1b99c3a,43,49),(0x5e217d46be2d1f14c,43,52),(0xa2f293c4ef38ee320,43,54),(0x5f8384a04be9c57dc,43,56),(0xfe546c90f047c85cc,44,44),(0x15fcf2d5e8a9026c83,45,50),(0xb563a616c27eefc8b2,45,55),(0x905619337d86582eba,47,47),(0x6eab6c17a34161711e,47,49),(0xbb53c5659b19338e2c,47,56),(0x1a166ea6b215f52e6,48,55),(0xe5fc81f711cdd28b3e,49,50),(0x28c99deda5b7cbb72e,49,52),(0x1045e5e91c742cbcde,49,56),(0xf3f40911c41e00574,52,53),(0x20f93bc37b60fb3f8e,53,53),(0x14f245860f5bdc1904,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3554 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3554

namespace W113Vega13.C08.N3560
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3560
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3560.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4e221b1a35146bbc6c72,0x1000100111200,[.raw 2 0x1fdf57f 23 0x130020537053605340532052e041b021a0211020e1913]⟩,⟨2,0x9dfb6ddd5482fd0ebbe0,0x1000100211100,[.raw 2 0x1fdfd5f 34 0x1300201af3703c2364b34019631642c082b0c2a0b29039023281e3c191e1305d519]⟩,⟨2,0xcfdee73901745f0bd53e,0x20110101100,[.raw 2 0x3fd775f 8 0x13e02012e020c04]⟩,⟨2,0xa69414904acae41d1198,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13f02013202]⟩,⟨2,0x432fd7ebe620769f31d0,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13e02012d0223020c020108]⟩,⟨2,0x181763c2e554ef912254,0x110100201100,[.raw 2 0x35dff5f 23 0x1310201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x3d232d482ef7cd9e9a2,0x10110200110,[.raw 2 0x3dd7fd7 16 0x13702240401360130012d0223020c0a]⟩,⟨2,0x366b600bd3f85d7f16f6,0x110100201110,[.raw 2 0x35dff57 36 0x13102010401af3f01963a02ac340c2b0c280526322302a2190a18321632110a0e078419]⟩,⟨2,0x5f850fb58639803adbdc,0x1000102110100,[.raw 2 0x1fdf5df 6 0x13b02013602]⟩,⟨2,0x64b8c0bc5b79e20f8d84,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013f02]⟩,⟨2,0x2ff686dcacebb0bf97b2,0x110201010011,[.raw 2 0x35fddf5 12 0x12e022404013a0136013006]⟩,⟨2,0x1ddaf8d32d139b03ba24,0x110201011011,[.raw 2 0x35fdd75 12 0x1360130012e022408013a02]⟩,⟨2,0xb616e97cc13151b0442,0x110010200111,[.raw 2 0x35f7fd5 8 0x132022204013f02]⟩,⟨2,0x5dbb428a6e6fe21fa7e2,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0xfa138f6784ad2ec9b52,0x1001011210001,[.raw 2 0x1f75dfd 36 0x1af3f01963a02ac340c2b0c280526322302a2190a18321632110a0e0784190131020104]⟩,⟨2,0xc546522aa8fd25769f4,0x102101011001,[.raw 2 0x37ddd7d 10 0x1360130012d06013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3560.length) := [(0x20d90de33f54d218e03e4,1,30),(0x3674f94ba0c438cff5bd8,1,31),(0x9425afc12901e842be34,1,33),(0x8f5cf9ea1ae09e8fa5ba,3,40),(0x23069656de9829211df6,3,41),(0xc87b12cbf1b2e6eeb2f6,13,54),(0x4f9b6c4652ecd1ba4b00,14,14),(0x86b7c4b2297a0bf81a92,16,47),(0x34c06d158b4a230ef951e,16,48),(0x8c920ae93548f56a2512,17,49),(0x8697f7b589fc78214574,18,35),(0x24b6450bb67ac0472e95a,18,48),(0x10bfc6e23cdb08f0be5b6,19,45),(0x602a3817374870613ffe,19,49),(0x677fa86494e49b2d2644,20,48),(0x113a6121a6825f9d20c76,20,55),(0x70b783dd7803919510be,20,63),(0x82ddd63dc311db66a402,21,45),(0x27b0c3d9e7909c0f0f70,22,48),(0x91be30c2cfdf7fdd47e,23,43),(0xf0047241f409825ec01c,23,49),(0x2d3197156c72100199ac,23,55),(0x461fff25299491a1a8ea,24,49),(0x586a2c3e43449b98cad8,25,25),(0x22e2df1f3ca593502ee86,25,44),(0x2cc6406af8642d125eee,25,62),(0x2139e70ecaa1b7ef4a04c,26,35),(0x9c6027bc8f73094bca5c,26,48),(0x576f5f87b81bccad13a,28,43),(0x1f79620dc95d4ce7a6866,29,49),(0x4d9602e4e690d56e1384,30,36),(0x3d465d65579dab674da,30,43),(0x10d24a46f688d64f2e3a6,30,45),(0x22a80e1c50a346f4a1d14,30,49),(0xf13b43c1df7ea0b28eba,30,54),(0x1eb3e08454197e44a37c,31,35),(0x8c30bf6fa66c3d57184,31,43),(0x1ac004d5110752943f094,31,45),(0x723f8fc5799d527a1b86,31,50),(0x797759a7bb302f7d5b6a,31,55),(0x1d33d7291d9976524f3a,33,45),(0x66deab91214298dc720,33,49),(0x4e02c28239c17b847770a,35,56),(0xb2de7ea1ae1143cfd6d7e,35,58),(0xa5c260bec37b8955a0942,36,55),(0xbdaf3f93bd48c3c67a,38,54),(0xd4e44e4ec1b842f37c5e,39,39),(0x6f2e3f2d1f00c0e8f,39,43),(0xf0516ae980058fa4ea6,40,48),(0x1f23832fd038e13249f,41,43),(0x1dee04755cfe7ea3f390,41,54),(0x905780f6bc1de3aabf5,42,45),(0x1a07c998807a1a686a6c,42,48),(0xba8078fb20d22674329,42,55),(0xb64c8c94777ab33485,43,43),(0x206a14cdde4e6bee08a9,43,47),(0xe5d8d51f7d345730694,43,53),(0x122d103def768a2f71f,43,60),(0x178d3150ce319d506e69,43,61),(0x28ac0e4992d6145aa42,43,62),(0x23887f52bde9fcfeab051,44,49),(0x640b5120a315a51fb802,44,53),(0x100b8571cec2b0eddafa1,44,60),(0x19b4ebd4d590886489b52,45,45),(0xd7efffac09738d25003e,45,49),(0x19093762f5fa6a447d888,46,56),(0x1ebd53ade6504b5adf138,46,58),(0xbfca0445ea1f906d092,47,49),(0x9ebe9119670a744c2a41,52,52),(0x255f1d490bb38ea2c12d4,52,58),(0x241f8dceb5b22a67826e2,55,58),(0x1b300255edfab242acf,55,60),(0x1a4f1347cf322f26a594f,60,60),(0xe0beeff43adc8de2301e,61,61),(0x22d3e81bba0173853daeb,62,62),(0x2d0c722b8f28790cf79ea,63,63)]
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
theorem conclusion : AffineWireTree.Solves t3560 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3560

namespace W113Vega13.C08.N3561
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3561
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3561.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x3930d616fa38204851a,0x1001210100100,[.raw 2 0x1f777df 12 0x13a0201360130012e022408]⟩,⟨2,0x7216bf974234c62ca28,0x1020110101100,[.raw 2 0x1fd775f 6 0x13902012e02]⟩,⟨2,0x2d5d99900a6f88e7ae12,0x20110101100,[.raw 2 0x3fd775f 8 0x13e02012e020c04]⟩,⟨2,0x270f9a92862c62f8618e,0x1201101110000,[.raw 2 0x1f5d5ff 14 0x13a012f012e06013f0136013006]⟩,⟨2,0x27e78e7a688fc9e6a8aa,0x110201011011,[.raw 2 0x35fdd75 12 0x1360130012e022408013a02]⟩,⟨2,0x267aab7b2272f443ed48,0x200100110100,[.raw 2 0x3fdf5df 16 0x13f01370130012f012d0a0136020c04]⟩,⟨2,0x1a8fcc1ade1900697e44,0x1000100211100,[.raw 2 0x1fdfd5f 40 0x1300205a33f0390370aad367d3404f1317d2e03902c2b2a202908cc236e1e01dc1c04881915f01b]⟩,⟨2,0x14158f4b9222b8f52270,0x1000100121100,[.raw 2 0x1fdf75f 25 0x130020f370536052e0f2c012b041f041e021b0218100d2d15]⟩,⟨2,0x2517e9d28a6c51818756,0x1000120110100,[.raw 2 0x1fdf5df 27 0x53f0f3c053a0a380f3705300f2f012b021d0418020d1917013602]⟩,⟨2,0x284d3e927f930e13c5e6,0x110100201100,[.raw 2 0x35dff5f 23 0x1310201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0xff848f48e772dbe57f6,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013e02]⟩,⟨2,0x4784fc2c91fa0e2911ec,0x210010000111,[.raw 2 0x3df7fd5 8 0x13f02012c020c04]⟩,⟨2,0x61f2c30f9ecb07420dc,0x210010001111,[.raw 2 0x3df7f55 14 0x13f0136013006013a012f012e06]⟩,⟨2,0x237b0b63ea9c5625294a,0x1012010100110,[.raw 2 0x1df77d7 10 0x1330201360130012d06]⟩,⟨2,0x8ca920710e6cbca9bdc,0x1012010101110,[.raw 2 0x1df7757 10 0x1360133013006012d02]⟩,⟨2,0x7add20693fcae50bb4,0x1210010100110,[.raw 2 0x1df77d7 14 0x13f0133012f0601360130012d06]⟩,⟨2,0x72be4c3fdfd9c28c87e,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013e02]⟩,⟨2,0x22d311f232b9fabea66,0x1200101111000,[.raw 2 0x1fdd57f 8 0x12f02013f020904]⟩,⟨2,0x1089827cfcbf213b6180,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3561.length) := [(0x4d92522c678d8c0f57e,3,38),(0x3a9012a4b98a027c23c,3,41),(0x32193669e94605509b4e,13,54),(0xfeef36c7dc8b525d77c,14,14),(0x1bcf82cda1ac0e5f3538,14,52),(0x112257cc8dd840bfa88,16,48),(0x5d7c5e79106bb1f39ce,16,63),(0xadcf4c9d65e98e467c84,19,48),(0x51aeda110a5f7d5a00c8,19,49),(0x2b59e09d2b28591e7f4e,19,61),(0x128922ba27d97cdd5162,20,48),(0xea06ad6b87b109aeb842,20,55),(0x2fa1da3014f2ddde9b6,20,59),(0x49efaf5aac7824d90fbc,22,47),(0x37e7ba29fda85f8ae6ee,22,48),(0xd019d5c076c955c176c,24,35),(0x4b2e0b6306a932abf512,24,49),(0x24d911ef27720e707398,24,53),(0x3e3ea738603d53356358,25,25),(0x2718d0eba5bcd7158a08,25,26),(0x2bb8f0aa15874009a24,25,43),(0x20496db2d47c96c7af7b0,25,45),(0x10d43f198f11dcd36dae,25,54),(0x2c295db85d7090fd0fd8,25,55),(0x47a40785c262485f2644,26,47),(0xaa2b3cde86012779ea6,26,61),(0x545823ae886dbe57f6ce,27,54),(0x20073f9506913c93040,29,29),(0xc36bc8ed4051972c4f70,29,45),(0x12c62b839f1b325ed5a2,29,49),(0xa7fa23db7c2abedac24c,30,36),(0x9d9e0f6a6b139cfaee54,30,49),(0x76dc0ced29e21e7fc444,30,60),(0x1df16fe8dc536f05d938,30,61),(0x83512378c2b266a2896e,30,63),(0x42c4eafe98415ee06d6,31,47),(0x6a191a22b77f853e7782,31,54),(0x4a9c3605829ad167675c,31,61),(0x254d38a93b1596908810,31,63),(0x136b84956bcb58dc2738,32,60),(0x9c5724a7379a74268a6c,33,61),(0x3316c2b22bfa510d5e40,33,63),(0x82ba37d4466c4673086,34,43),(0xf8d359ec9fc71a40d6fe,35,58),(0x232bc306dbd5a6a9bc28,36,43),(0xb5c26ae85a2559c9f3a,38,48),(0xbeb7bb5ca5599a55875,39,39),(0x24dfb6db146c72e287c,40,45),(0x7b0661dc3770234295a,40,48),(0xa507afbac34d6d1e87e,40,55),(0x43a7a105d93d346ce5c,41,48),(0x4b5a8753958641d0ce,41,49),(0x60111d24c2d7a87e007,42,48),(0x151b171b5fea61d11c9f,43,47),(0xd8b4dd4470fa934e942,43,54),(0x59b76f0ed1a0460f351,43,56),(0x6bac0f24ec1c5fd3f05,43,58),(0x2f9e1d05f097f0ea293,43,61),(0x23c6a215e96b3543dc7a,43,62),(0x13ba98f67e24bdae0bf9,43,63),(0x239ca05aebdf93dbd5bb,44,45),(0x151527508401958f9fdf7,44,49),(0xc018eeed9d60670a255b,44,53),(0xcbac9f90d055d848fc9,44,61),(0x349e8bb0f0c34efd5626,45,45),(0xa486f9e9595c757251f2,45,47),(0x26d6e76498153d0080df7,45,49),(0x66eb51e16d179a1c7416,52,56),(0x143decd800186f307e0da,55,60),(0x9b9564997c6cc587d24f,55,62),(0x13f1cd9fcfc63f3ee4c6f,58,59),(0x8b401d55f33e0fd7e0b8,62,62),(0x64228a43f69e141b6c52,63,63)]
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
theorem conclusion : AffineWireTree.Solves t3561 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3561

namespace W113Vega13.C08.N3562
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3562
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3562.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x6358d3d8e89fb6fe793208,0x1101001010021,[.raw 2 0x177ddfd 6 0x13e02012702]⟩,⟨2,0x9c6023503fc32e4b02c60e,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13e020131020704]⟩,⟨2,0x74a497986b65995b59be6,0x1101001011012,[.raw 2 0x177dd77 37 0x13e02030401fa3c7d3a01e13901963701fa3601fa311c2b082a4b276424321d0a1603db19]⟩,⟨2,0x19781a9a7470ffd7c20a62,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013e02]⟩,⟨2,0xac2b8eb32c92b7de8f844,0x210110101100,[.raw 2 0x3dd775f 8 0x131020704013e02]⟩,⟨2,0x40490f9ccf2694e6858abc,0x1020110101100,[.raw 2 0x1fd775f 6 0x13902012e02]⟩,⟨2,0xd983e6892b802ef5db068,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013902]⟩,⟨2,0x18f61e621d642e6dc1398,0x10110101102,[.raw 2 0x3dd775f 27 0x7d3c32374b3601af310c2b0228281f14171416321401e115013e02]⟩,⟨2,0x4ea7bcfef6300851f80d5e,0x1000100111200,[.raw 2 0x1fdf57f 23 0x130020537053605340532052e041b021a0211020e1913]⟩,⟨2,0x25054cf04551557ff6606c,0x1000100110120,[.raw 2 0x1fdf5df 12 0x13e01370130022408013602]⟩,⟨2,0xc3259104b89c1f8137432,0x1000120110100,[.raw 2 0x1fdf5df 25 0x143c053b0a3a19381e37192f052d022b0418020d2815013602]⟩,⟨2,0x3f990a7455462ffa4f5142,0x1002110101100,[.raw 2 0x1fd775f 8 0x13a020304012e02]⟩,⟨2,0x35f3df5a68de80215fbb52,0x1001210100100,[.raw 2 0x1f777df 10 0x13a02012e0224020306]⟩,⟨2,0x1b5207041c321157f06c5a,0x110100200110,[.raw 2 0x35dffd7 23 0x13e01370131022408193e19371935012b01283203190d]⟩,⟨2,0xc096e2d5db0028e24cf08,0x110100201110,[.raw 2 0x35dff57 19 0x13e0131012706193e19371935012b0128190b]⟩,⟨2,0xc051a60b16e1535d0dd24,0x210100101100,[.raw 2 0x3ddf75f 8 0x13102013e020704]⟩,⟨2,0x3c937c20d702c7a36bfa56,0x110100201100,[.raw 2 0x35dff5f 23 0x1310201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x4ede9d71439f8c7b039fe,0x10110201110,[.raw 2 0x3dd7f57 32 0x1270203903e4b3b7d3a32347d314b2d042b092804a62314151e120a11048d19]⟩,⟨2,0x3f61f8e67474c6f019f9c6,0x110011000211,[.raw 2 0x35f5ff5 8 0x132020130020904]⟩,⟨2,0x284f43612e687c685b7010,0x110011001211,[.raw 2 0x35f5f75 12 0x13202030401330130012d06]⟩,⟨2,0x1be789c1dd8d289895b544,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020133020304]⟩,⟨2,0x38236c1f81afdaaf9c16f0,0x102101011001,[.raw 2 0x37ddd7d 8 0x12d020304013302]⟩,⟨2,0xf9a36e098f68f975be9ac,0x101201011001,[.raw 2 0x377dd7d 10 0x12d0203040133022404]⟩,⟨2,0x2cf9ab7c88e71da58b924c,0x110100010201,[.raw 2 0x35dfdfd 37 0x323b193a643819371934019631192d0b2b0126281d0a181e0e01c819013e01370135020308]⟩,⟨2,0x83f66ea2e80cba0727d2,0x110012001101,[.raw 2 0x35f7f5d 8 0x134020304013d02]⟩,⟨2,0x62b076aec2ee1849de45e,0x110100210001,[.raw 2 0x35dfdfd 17 0x1931012b01291907013e01370135020308]⟩,⟨2,0x5ab72982b2daa0295f7e8,0x1001011211001,[.raw 2 0x1f75d7d 23 0x193e19371935012b01283203190d013e01370131022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3562.length) := [(0x4da1266b8cc631850a6c68,3,40),(0x5d8a758b27a27cc2e069a,3,41),(0xe90100eddb1c4e963bde80,13,52),(0x5c2845202731eb931a0a6,13,62),(0x575c62a2111b624e200c48,14,22),(0x17804ac1ca3def072c4eec,15,43),(0x10bd54ea8959aebce80a53e,15,48),(0x4e2b6f185126c6ad7e99a,16,43),(0x3ba96fd27e62f30d90e058,16,47),(0x13e9504f59f0c5e2fdc85ea,16,49),(0x117e0fcf498ab4c5ad1167e,16,62),(0x4c248f9a559925c51a526,17,43),(0x1566ba87bce7c2bf84e862,18,43),(0xa6ff21ed94902264e92620,19,53),(0xeb32f57a526b96b62fe38a,20,48),(0xbb9f29b6a457b25b7d6708,20,55),(0x2e83db9721d78aacc3c724,21,55),(0x15c6a60b625826149daa8,22,22),(0xe9ee1b9255d4f0fb25bb4a,23,55),(0x14fcc79eb688aca654538,24,43),(0x71a414a4570ea9db1e8020,24,47),(0xe14266113e0faeef36f092,24,48),(0x601c07e22a7ddba7debb38,25,25),(0x90a0c0ecdb15cd6ee5f478,25,31),(0x1d18e26439d79b1f442c6a,25,44),(0x2693914f8153df852cc1e2,26,47),(0x8249cd067600434fe036e0,26,53),(0x17d01a0738fa501d379184e,27,53),(0x9517faea45762640cbc17c,28,60),(0x773ea3e528185447eb6674,29,29),(0xdc86aec9113a927d04e91c,29,45),(0x24e0463b2bb70e6d9b395a,29,55),(0x95883b5a27b7c8103b3114,30,31),(0x131304033de0d2724e6c5a,30,43),(0x379c5700c195d16f46ff1e,30,45),(0x397a7df9bac108478c5e672,30,49),(0x1f00b80ecd7556c22b2bbd4,30,60),(0x234b76bcd9331445783c98,31,31),(0xb373ab188966fe0588250,31,43),(0x20953875a40139ed23cb810,31,49),(0x129c8eb6eacb26c8229c782,31,54),(0x4e67f4aa3c486d36542504,31,55),(0xba3ca3a9606ba89f075064,32,45),(0x118b0b8e7beb99d06ec6176,33,49),(0x2647d44946e3a3b2750bb4,33,54),(0x12a5e1da7e4cea449919278,33,62),(0x166408cbbb963df2e139af,40,48),(0x9583fcd56f95daa0d408c,40,52),(0xbdb37fef6ecd165dbd69c,40,55),(0x20b1d993c8a6bbecde3b2f,41,49),(0x5026bbbdd4334bb30e2f8,41,52),(0x6d12ff0ba6e83a088a3e3,41,54),(0x1d6e1726dce327001bf26,42,43),(0x14ae80ddf80e389b01eb44,42,48),(0x211c73359f50e2625cc4f5,42,55),(0x24173e0c3afb9e1ed5f3b8,42,62),(0x1ba170a193154ce6b54ba,43,43),(0x10374d09d5c91d2d292a0c,43,45),(0x1638436e3592ac646aca8d,43,49),(0x120fead31f6f9c37794086,43,52),(0x673cd0753b573385bc5f9,43,60),(0x107c72514e3ec15c2033c3c,44,44),(0x8f19d529c19477bdda9db3,44,45),(0x6f6ccc241bee39d1fae97a,44,47),(0x931ed8bba54d0d7dce847,44,60)]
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
theorem conclusion : AffineWireTree.Solves t3562 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3562

namespace W113Vega13.C08.N3563
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3563
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3563.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x3464a4cf46dfae84,0x1020110101100,[.raw 2 0x1fd775f 6 0x13902012e02]⟩,⟨2,0x359324586cef2ab0,0x1000100121100,[.raw 2 0x1fdf75f 25 0x130020a370a360a2e052d052c012b081e021b04180e0d2d15]⟩,⟨2,0x1e85e37e0b686614,0x1000100111200,[.raw 2 0x1fdf57f 23 0x130020537053605340532052e041b021a0211020e1913]⟩,⟨2,0x881bd80e12ae1b0,0x1001210101100,[.raw 2 0x1f7775f 10 0x13a020304012e022404]⟩,⟨2,0x6b497fabe2008b0,0x1000100211100,[.raw 2 0x1fdfd5f 34 0x1300201af3703c2364b34019631642c082b0c2a0b29039023281e3c191e1305d519]⟩,⟨2,0x61d77374f21945c,0x1001101110200,[.raw 2 0x1f5d5ff 10 0x13b020904013d020104]⟩,⟨2,0x1202702428b248bc,0x1201101110000,[.raw 2 0x1f5d5ff 12 0x13a012f012e06013d020104]⟩,⟨2,0x191c830b89b8d744,0x110201010011,[.raw 2 0x35fddf5 10 0x12e022404013a020304]⟩,⟨2,0x3b86ae66bcb24530,0x210010001111,[.raw 2 0x3df7f55 12 0x13d020104013a012f012e06]⟩,⟨2,0x48a526fd0a38d58,0x110010001211,[.raw 2 0x35f7f75 10 0x13d020104013b020904]⟩,⟨2,0x24ea84340e208a90,0x110100201100,[.raw 2 0x35dff5f 23 0x1310201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x1436b775f4af20f6,0x1012010101110,[.raw 2 0x1df7757 8 0x133020304012d02]⟩,⟨2,0x5830f61a8469164,0x1010210101100,[.raw 2 0x1df775f 8 0x13902012d020104]⟩,⟨2,0x4be2f854301f87e,0x1010210101110,[.raw 2 0x1df7757 8 0x139020104012d02]⟩,⟨2,0x551128f38bdadec,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x17b06c80343fecc8,0x1101001211001,[.raw 2 0x177dd7d 14 0x12d0223020c0203080137022404]⟩,⟨2,0x134e8c7a0362e48,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020133020304]⟩,⟨2,0x28ca47df4d88ba0,0x102101011001,[.raw 2 0x37ddd7d 8 0x12d020304013302]⟩,⟨2,0x5529b1ddaf1e350,0x100101211001,[.raw 2 0x37ddd7d 23 0x2831142f0f2d052c012b0a1f101902121e032d13013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3563.length) := [(0x8b6d94f5d58503c8,1,30),(0x34c4fe4567b8a750,1,31),(0x734804c40a662ae0,1,33),(0x88f8b2f5fdafbcc0,1,47),(0x3a2007baf8e57ddc,1,50),(0x5c90a6304303ebb4,3,38),(0x22a675b9621ec8a8,3,41),(0x31a6b1d32763a51d0,12,35),(0x551cb8770a69a644,13,54),(0x38fbd9fe939fbb04,13,61),(0x6540e7a5fbea6d78,14,35),(0x2a076f6720c53488,17,60),(0x941fb41500e44800,18,35),(0xae6bab52208c8560,19,48),(0x1817a1bf83150d74,20,55),(0x2388b01c258ea1dc,20,60),(0x180c28dc90345f08,20,61),(0x3530db84fc7b5c10,22,47),(0x118f0dfe3381e0a4,22,48),(0x3658964de5e05120,22,61),(0x32800139e339bd38,23,45),(0x18f2d5fab17530cc,24,53),(0x1c4b9fc9377ba130,24,55),(0x2eb2496c8957b28,24,60),(0x34608c97c41b49c8,25,25),(0x3c9f757466e2130,25,43),(0xb49dd053286e930a,25,45),(0x27aa6ed41317160,25,48),(0x2b64f05f2b807d4c,26,48),(0x4393c3907b92551c,27,60),(0x1646cc890a5a36c74,29,45),(0x38f58e39f4c30d44,29,49),(0x253997cdb5baa08,29,54),(0xf3b2d36bf04af73c,29,55),(0x57658edea0c19830,30,49),(0x7b5cc2ba1de809f0,30,54),(0x220f68be2498043c,31,49),(0x31ad3a88df8e0e8c,31,60),(0x190539b99347878c,33,47),(0x2d8b3f7ea4074994,35,47),(0x87de55671bceae44,35,56),(0x443b8094fd92f27cc,35,58),(0x1faadc4ebfac3aec,36,43),(0x18e9d6fa7b18acda,38,48),(0x484194a6b48010a,38,53),(0xc6a3b1191e0edbc2,39,39),(0x14f36c6c86ffeeba,39,43),(0x5d31f3b0a99e1f10,39,55),(0x1e8795d400467e8,40,54),(0x39d034683ce14c,40,55),(0x3858d81a48055b4,41,54),(0x1a906e78da806558,43,47),(0x4943053af46f6ce,43,48),(0x273c83f19c9fff4,43,49),(0xeee840b2dd296dc,43,54),(0x16e0b36651654d4,43,58),(0xbeef5b07759127c,43,61),(0x11955e41725d3708,44,45),(0xa24f9bb3441713fa,44,53),(0x192ff08c79137f83,45,45),(0x2517bcc1a858c9f43,45,49),(0x1a3f64437826767ec,47,49),(0xb6e2e0eb14d619ea,47,50),(0xdba94bb368604680,48,51),(0x75387666b33602de,49,56),(0x42218587e39a066,53,55),(0x1c5cf0a49081ecf2,53,58),(0x1d2debf343958ea32,55,57),(0x247626111ce45b7c,56,60),(0xdfbe0e9094fa72c,56,61),(0x124ddf0b427d9010,57,61),(0x3c0fb2b41fef138,58,59),(0x73ca26cae46ea6d6,61,61)]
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
theorem conclusion : AffineWireTree.Solves t3563 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3563

namespace W113Vega13.C08.N3567
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3567
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3567.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x13de0af434094309935e9df0,0x1000100111200,[.raw 2 0x1fdf57f 23 0x130020537053605340532052e041b021a0211020e1913]⟩,⟨2,0xafa2e6ee71934323f0df65e,0x1020110101100,[.raw 2 0x1fd775f 6 0x13902012e02]⟩,⟨2,0x963ac1eb1939b22fa86a2ec,0x110201010011,[.raw 2 0x35fddf5 12 0x12e022404013a0136013006]⟩,⟨2,0x52720ba9982829c15a6eb5c,0x110201011011,[.raw 2 0x35fdd75 8 0x13f020a04013a02]⟩,⟨2,0x77ec4b5344a30bcba08881c,0x1000200111100,[.raw 2 0x1fff55f 34 0x13002193f03db3a1938193704a6363234012a0e2901fa24781f01c81d0a19079d19]⟩,⟨2,0x5d27dbf8b28e8403bf461e0,0x1000120110100,[.raw 2 0x1fdf5df 31 0x1e3e0a3d0f3b0a3a14382d3723350a340f2d022b142406180a0d3c1b013602]⟩,⟨2,0x397959a6ba4e190343df104,0x110100201100,[.raw 2 0x35dff5f 23 0x1310201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0xac8375a6bdd41e9ddc3f058,0x200100110100,[.raw 2 0x3fdf5df 37 0x553f01aa3e6e3d143c143a01be3701aa3419312330692d012b0a18121101d71b0136020c04]⟩,⟨2,0x8ebf31f222b058f08b6e8ce,0x110101201100,[.raw 2 0x35ddf5f 26 0x1350131012e0601963c01963a062b01290a1a78193c1002c50f]⟩,⟨2,0x12f50b92999f7aac6d8057d2,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013902]⟩,⟨2,0xdb4e820c3b22f6c264013cc,0x210011000111,[.raw 2 0x3df5fd5 15 0x13202013e013c013a012c020c020b]⟩,⟨2,0x2c885131a461e916f9fa578,0x110011001211,[.raw 2 0x35f5f75 14 0x1360132013006013a0130012e06]⟩,⟨2,0xa0d0936bb7a388a649aef8,0x1010210100110,[.raw 2 0x1df77d7 12 0x13302240401360130012d06]⟩,⟨2,0x18c2c8025d3a07c72c69a5e,0x1210011000111,[.raw 2 0x1df5fd5 16 0x132020c04013e013701360130012d0a]⟩,⟨2,0x5b89a9ff7682e2028c4b58e,0x1012010100110,[.raw 2 0x1df77d7 10 0x1330201360130012d06]⟩,⟨2,0xba0069947ecf96d2f0bf160,0x1012010101110,[.raw 2 0x1df7757 10 0x1360133013006012d02]⟩,⟨2,0x108acd1909c12dd176bc2c0,0x102101010001,[.raw 2 0x37dddfd 10 0x12d0201360133013006]⟩,⟨2,0x6c615a5cfbe740bbf28b34c,0x102101011001,[.raw 2 0x37ddd7d 10 0x1360130012d06013302]⟩,⟨2,0x116bf4fb211878d40cc1a8e,0x1210010101110,[.raw 2 0x1df7757 8 0x138022304012d02]⟩,⟨2,0xc722a3befa2df7401062612,0x100101210001,[.raw 2 0x37dddfd 35 0x643f323e323b19354b3401fa317d2d042b012a03290a1e5a1902931901360133013006]⟩,⟨2,0x2d78af2ce959d233ae29a26,0x200101011011,[.raw 2 0x3fddd75 38 0x13f0202c53e01af3c02ac3a643701e13401e1334b31322e012b0328082601fa23780e04bf1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3567.length) := [(0x1c2e6c4144b7347bc2b4774a,13,54),(0xeccc14b1764ba68da136cd8,14,14),(0x61d27877ab24b1632b70768,14,22),(0x64285681a6a6a8e0f1eec78,14,25),(0x7472b3e68aca18f49c5f0fc,15,62),(0x365f23cfebb9d3cf8308a9d0,17,62),(0x10f91de66f58f8b1621eeb2c,19,45),(0x82981427914b5725765d090,20,35),(0x1d93aaf2b7488980d9fb0d9c,20,52),(0x3d5751626fd17cc93b973348,20,55),(0x1e84740fd82bb7c675ebb4,22,25),(0x86fa1f29bc8aad4d201280,23,25),(0x147cca08502fadd5b4f7ba8c,23,55),(0x2696f2b53939906b2712822,23,60),(0x4b5e5dad85001d61206b264,25,25),(0x27ac3e4447673ce9eeba24c,25,43),(0x2b6597e3ea6dedf3c106d45e,25,45),(0x17330d3197b3b0b920f6eaec,25,58),(0x912928fcb708e9509ea97e,26,43),(0x1c5ec3ecbcd2e2848ec4e7fc,26,48),(0x3e652f916a304d210767d9e,26,53),(0x1248155264d9c6fe66494072,26,62),(0xc3bcf9a94065c8d1169ca02,26,63),(0xc97cd00966cfcad5b1db22e,27,55),(0xdef1248a092ed6f67861e16,28,53),(0x11d6d8e1c86665bc0f4eb904,29,29),(0x34cdada7f6dd15057d7ae7c0,29,45),(0x2cd1c3290f02177314c9609a,29,55),(0x10511c2b70e56c7bb5ff98c,30,43),(0x18a610091df899f971842572,30,49),(0x69b2b08cacbcc5c956cba40,30,63),(0x1c6a66c195c49184983d4836,31,49),(0x270b6f5d55c7104f8344af8a,31,52),(0xf2808ec6d7a5edf49e6ac58,31,60),(0x251e0dc154f49158ddb3a330,31,63),(0x5e0813c6f4009177ad39bfc,32,53),(0x51886cf6a7357ae8fa78758,33,54),(0x198c9f2997af4b18aac173f2,33,62),(0x24a81abc27995295eba5220,33,63),(0x91bbf7fb19870fbf398117a,35,42),(0x10b2d86888c3d81b2d4180e,35,43),(0x349306140243d93b289b1b,38,43),(0x48ddfbfd8cc387df9cc08bd,38,49),(0x57fd2f7c8fe824b6090ae58,38,53),(0x17164c97418ed57460074f0,38,54),(0x2c393d2c0b7cc44e430d690,38,62),(0x1617b130d5b7903b4f6a5ec,40,48),(0x1d96c2ccb05423aec9ef09a,40,52),(0x261ca01268dab7845406a09,40,55),(0x1fa47cd96ab24392590a36e,40,60),(0x28c2f62d4fe2a79b49666d4,40,63),(0x23cba43a294d9cb418789b2,41,48),(0x2f1d602d48ba22ee6c1cd13,41,52),(0x778a0c597fd6f7cb2571b8c,41,53),(0x4971d06f58f9e838ff7186d,41,63),(0x457331936cecea313c25e52,42,48),(0x8ea1b96a1c678de67150326,42,52),(0x53a7a34a485c15fc3329d10,42,55),(0x17e449b7be4987067d67bdc,42,59),(0x5768c7a6ae680ef4f015c73,42,62),(0xa4e3ff3051b3c8212e8d54c,42,63),(0x422ca665f7fb46940cc0af,43,43),(0x1904cb676b6686441bb58c6,43,44),(0x648f341cbad9cb40d85af60,43,52),(0x4b73390523441f2432fe3b5,43,54),(0x51ead75be1c8fc67f7dbf17,43,55),(0x2199eca065db0b044b9ee1,43,60),(0xe089b10ef38f36cf3e0b201,43,62),(0x74ae3997378542bfee4a901a,44,45),(0x159a44b7ccc7f3f610954152,45,45),(0x495c0f62f3da8e787e925e53,55,58)]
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
theorem conclusion : AffineWireTree.Solves t3567 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3567

namespace W113Vega13.C08.N3568
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3568
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3568.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2725e,0x1000100121100,[.raw 2 0x1fdf75f 25 0x130020f370536052e0f2c012b041f041e021b0218100d2d15]⟩,⟨2,0x3d76b,0x1000100111200,[.raw 2 0x1fdf57f 23 0x130020537053605340532052e041b021a0211020e1913]⟩,⟨2,6099,0x110201010011,[.raw 2 0x35fddf5 12 0x12e022404013a0136013006]⟩,⟨2,9130,0x1201100111000,[.raw 2 0x1f5f57f 23 0x53f193e0a3c053a05360a2d0219041404111e13013202]⟩,⟨2,2980,0x1020110101100,[.raw 2 0x1fd775f 6 0x13902012e02]⟩,⟨2,51056,0x1001210100100,[.raw 2 0x1f777df 12 0x13a0201360130012e022408]⟩,⟨2,35655,0x1001210101100,[.raw 2 0x1f7775f 12 0x13a0136013006012e022404]⟩,⟨2,66968,0x110101201110,[.raw 2 0x35ddf57 36 0x13d013601350131012e0a7d3f01963e01963a19377d360c2b02280a1a3c190a0e02c515]⟩,⟨2,89767,0x210011000111,[.raw 2 0x3df5fd5 23 0x13202053f193e0a3c053a05360a2d0219041404111e13]⟩,⟨2,0x1c6de,0x120101010011,[.raw 2 0x37dddf5 12 0x12e022404013f0136013006]⟩,⟨2,93208,0x120101011011,[.raw 2 0x37ddd75 12 0x1360130012e022408013f02]⟩,⟨2,11043,0x1021010101100,[.raw 2 0x1f7775f 12 0x13f0136013006012e022404]⟩,⟨2,68562,0x1010210100110,[.raw 2 0x1df77d7 12 0x13302240401360130012d06]⟩,⟨2,8748,0x1012010100110,[.raw 2 0x1df77d7 10 0x1330201360130012d06]⟩,⟨2,28232,0x1012010101110,[.raw 2 0x1df7757 10 0x1360133013006012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3568.length) := [(10281,0,0),(21533,0,1),(21544,0,2),(21540,0,3),(20547,0,4),(21583,0,5),(21633,0,6),(21683,0,7),(21649,0,8),(21742,0,9),(21562,0,10),(21542,0,11),(21558,0,12),(11038,1,1),(21537,1,2),(21303,1,3),(21576,1,4),(21548,1,5),(21724,1,6),(20686,1,7),(21238,1,8),(20823,1,9),(21491,1,10),(21481,1,11),(21557,1,12),(0x17220a,1,52),(10695,2,2),(21337,2,3),(21532,2,4),(21384,2,5),(21431,2,6),(21189,2,7),(21284,2,8),(21194,2,9),(21384,2,10),(21366,2,11),(21405,2,12),(10674,3,3),(21544,3,4),(21296,3,5),(21289,3,6),(21313,3,7),(21297,3,8),(21304,3,9),(21315,3,10),(21323,3,11),(21291,3,12),(41709,3,40),(45662,3,43),(10252,4,4),(21582,4,5),(21652,4,6),(21696,4,7),(21615,4,8),(21737,4,9),(21574,4,10),(21566,4,11),(21563,4,12),(0x91da7,4,62),(10668,5,5),(21460,5,6),(21118,5,7),(21265,5,8),(21131,5,9),(21364,5,10),(21414,5,11),(21345,5,12),(10762,6,6),(20908,6,7),(21232,6,8),(20997,6,9),(21375,6,10),(21391,6,11),(21427,6,12),(10866,7,7),(21360,7,8),(21613,7,9),(21177,7,10),(21157,7,11),(21149,7,12),(10639,8,8),(21331,8,9),(21270,8,10),(21282,8,11),(21326,8,12),(10731,9,9),(21200,9,10),(21184,9,11),(21122,9,12),(10685,10,10),(21348,10,11),(21373,10,12),(10679,11,11),(21395,11,12),(10669,12,12),(0x7bd05,12,25),(0x4d6bb,13,49),(0x1990f,14,25),(13230,15,53),(0x217f9,17,62),(0x26abc,18,54),(0x2f9e3,20,45),(0x42e21,20,48),(0x32b0e,21,62),(0x31564,22,25),(0x98da1,22,48),(0x15311c,22,52),(0x2910f,22,53),(0x1a0192,22,55),(0x15ecb3,22,60),(38806,23,48),(20374,23,60),(0x7aae4,24,53),(90411,24,62),(0x1b0e2,25,25),(4664,25,43),(0x4c2ff,25,45),(77737,25,48),(17072,25,60),(64405,25,62),(0x2b4ae,25,63),(0x650bb,26,53),(0xdbeb6,26,62),(0x1f640,27,62),(0x83006,28,53),(0x19f6e,28,54),(0x3ccaf,28,62),(18903,29,43),(0xbc4f6,29,44),(45749,29,54),(0x18f13,29,55),(0x2c01b,32,62),(38199,33,53),(0xbc182,35,56),(0x1d231,35,61),(0x39d64d,36,52),(0x36e15b,36,55),(0x36914c,36,60),(0x52847,37,54),(0x20373,39,48),(81229,42,53),(12691,42,54),(898,43,43),(0x2475c,43,45),(75536,43,47),(47554,43,48),(16669,43,53),(3242,43,62),(6921,43,63),(0x13ccf8,44,49),(0x180b1b,45,49),(0xbd07c,45,54),(0x21879b,45,55),(0xe8c11,45,63),(0xecf31,48,57),(0x2f592,49,52),(42386,49,53),(0xaf421,49,56),(0xead18,49,59),(0x256bf,52,62),(15454,53,63),(0xa7465,54,63),(0x1fb5b,55,57),(0x7e4f1,55,58),(0x6e085,62,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x247de,![1,-1,2,0,-3,0,-1,-2,-2,4,-1,2,4]),(1310,![6,-40,-10,0,5,-13,-24,29,3,21,-9,-10,-12])]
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
theorem conclusion : AffineWireTree.Solves t3568 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3568

namespace W113Vega13.C08.N3570
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3570
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3570.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1646a3733e852f01c08cc8,0x1000100111200,[.raw 2 0x1fdf57f 23 0x130020537053605340532052e041b021a0211020e1913]⟩,⟨2,0x53664595d91aede00c024a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13f02013202]⟩,⟨2,0x7d89e742ae3369825df26,0x20110100110,[.raw 2 0x3fd77d7 14 0x137022404013f013c0134020c08]⟩,⟨2,0x50efa1c8c00f1fd69271ae,0x1000100121100,[.raw 2 0x1fdf75f 25 0x130020f370536052e0f2c012b041f041e021b0218100d2d15]⟩,⟨2,0x1e3866e4c2313354dffc88,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x22530d3707870f7b9de6a8,0x110201010011,[.raw 2 0x35fddf5 12 0x12e022404013a0136013006]⟩,⟨2,0x1fdec138a86689639996e,0x110201011001,[.raw 2 0x35fdd7d 16 0x13f013c0134022408013d013a013606]⟩,⟨2,0x129cd1ec446a4301ce422a,0x1000100211100,[.raw 2 0x1fdfd5f 34 0x1300201af3703c2364b34019631642c082b0c2a0b29039023281e3c191e1305d519]⟩,⟨2,0x3664f9551c6eb3c0bdf400,0x110100201100,[.raw 2 0x35dff5f 23 0x1310201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x713464518f6eee307b7dc,0x110101201100,[.raw 2 0x35ddf5f 26 0x13f013201310601963c01963a062b01290a1a78193c1002c50f]⟩,⟨2,0x29a724f99fb33c8b466176,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013f02]⟩,⟨2,0x15630a68e35e56333075bc,0x110210000111,[.raw 2 0x35f7fd5 12 0x13c013a0132022408013f02]⟩,⟨2,0x25aea5fe78b4ff7de27458,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x1beedeafe1f9bde8730530,0x120101011001,[.raw 2 0x37ddd7d 12 0x13f013c0134022408013302]⟩,⟨2,0x288ce756b81230211176,0x1100100110200,[.raw 2 0x17df5ff 18 0x13d013c013a0134012f0a013e0136013006]⟩,⟨2,0xe4eb158c226a5a9a41b24,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013902]⟩,⟨2,0xb86b333d00a4947cbe15a,0x1001010210011,[.raw 2 0x1f77df5 26 0x1963c01963a062b01290a1a78193c1002c50f013f0132013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3570.length) := [(0x17b7ac28e12d5149dfd73c,7,43),(0x83907c79c85cfbd761daca,13,48),(0x35e3e6947d051afae8e1c2,13,53),(0xae31b5224298d66a93bc2c,13,54),(0x135b53626f6c120766a300,14,14),(0x10420a139c40123dcc1ce18,14,35),(0xf1968da66335ad0011f46,14,52),(0x35e3e6947d051afae8e1c2,14,60),(0x1f72c64059c0cfc2618cc2,15,54),(0xe5947ebf37798d964c1642,16,48),(0xd58cc90c4cfe557ec1984e,16,60),(0xcf6bf7e89d9dc50c3af11e,17,48),(0xd9ab5b6c4fcc32a381d460,18,35),(0x2db888ab1159108ca9a79c,18,47),(0x50a67545996edf33ff32f6,18,48),(0x359309cced5a6f3e6e332e,18,60),(0x57ab6353a0e0018b6bbbac,19,45),(0x2c401e9c1bb61f34005856,20,49),(0x5b68a00b6767fe2eeacce6,20,55),(0x952eb30d1a4500a6ddad8,21,60),(0x48dd4acaf78f8f44b5def2,22,47),(0x70788a43adddc0b0dd3e8a,22,48),(0xe7e131094e88443c7cb72,23,60),(0x15cc77c0a3f8318970558c,24,25),(0x269eac50a5079fdd902392,24,54),(0x1ca045846ddbe1142e0214,25,25),(0x517161c52ff7947dae344,25,26),(0x4920cb1fa5f63cf7498494,25,58),(0x1e6570ae94709dc70d71d8,26,35),(0x1562ab6715c471e091c402,26,47),(0x128e505016f53f5090e052,26,48),(0xa2f65d4fcc45b7621bbee,29,45),(0xc32b51c9f146a6a044eb0,29,49),(0x22cc33f4c277cccc756d3c,29,55),(0x21cc0eba7b3d26e25f76354,30,36),(0x73531471cca25d1a67b99c,30,45),(0x29e7c5dac64154ab1ba80,30,61),(0x394405c747a9584146f30a,31,50),(0x1eba636bb711d5739cc2dc,31,52),(0x9cbfee66136c959db435c0,31,55),(0x994e2d56d25a929ffdd804,32,45),(0x1e8afb474f8486bcf7cec2,33,47),(0x7208c2657d87aebc3b64e8,33,60),(0xdfe844272eee9be907766a,35,58),(0x1e6a23f441263a03dd41a0,36,43),(0x25e696126de6e063d19fa,38,48),(0x183a6f75f5e83914bade17,38,49),(0xd30c1ed5e64cc366d7e2a,38,53),(0x12e41bd0d14b626938a2c39,39,39),(0x7c417b4042e3e3b61ddb,40,43),(0x3d73308dc98e64a0baf2e,40,49),(0xc7f520ffcafc2977d88e2,40,60),(0x12464653d954c396330d09,40,63),(0xaf2bde2743e4e5be46cf,41,49),(0xcd4ccc22c71394616660f,41,54),(0x2cd49df9916bb9cbad0be,42,45),(0x1d191498846ed44c21885,42,49),(0x5a7622ffd436d1fc5527c,42,52),(0x3d9f77e0ae91b95aaf062,42,55),(0x2a02d73c801f64d12a9d9,42,60),(0xbf72a5d216a61c9e8bfd,43,43),(0x6c38d51512e28de75e2eb,43,45),(0x388e3c489fe4598d8a695,43,47),(0x1a279875652007b02b46c,43,52),(0x71e36e6583b575aa7c1c3,43,54),(0x1e54f924f7d0ccb435f40,43,56),(0x6f7eefe93e0ff65bd7949,43,58),(0xa6b040ed765b92313a8ba1,45,45),(0x1dd7255e18c1fb6a2fdbe6f,45,50),(0x1db5a94747e141ec45f5c1b,52,56),(0xcba3c7411ab8acd2182b29,52,58),(0x28c445040cdc45fb725ba4,53,60),(0x419e1469baf2a148b531a6,55,58),(0x14fdaa2ab6849ee8a51ea1,59,60),(0x5870ee5fb80eaa15e07a3e,63,63)]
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
theorem conclusion : AffineWireTree.Solves t3570 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3570

namespace W113Vega13.C08.N3571
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3571
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3571.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x41ba4cf036ed8d0ee554,0x110100201100,[.raw 2 0x35dff5f 23 0x1310201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x99824e1392e6c4e2066c,0x1020110101100,[.raw 2 0x1fd775f 6 0x13902012e02]⟩,⟨2,0x13557b4e9e6a01c13ec8,0x110101201100,[.raw 2 0x35ddf5f 26 0x1350131012e0601963c01963a062b01290a1a78193c1002c50f]⟩,⟨2,0x312689728fb2b8cbcb0,0x1001210100100,[.raw 2 0x1f777df 12 0x13a0201360130012e022408]⟩,⟨2,0x2190345abcf635144558,0x1001210101100,[.raw 2 0x1f7775f 12 0x13a0136013006012e022404]⟩,⟨2,0x4c5157738ea1f829bd30,0x110201010011,[.raw 2 0x35fddf5 12 0x12e022404013a0136013006]⟩,⟨2,0x581230fa1c6eeaf25610,0x1000100121100,[.raw 2 0x1fdf75f 25 0x130020f370536052e0f2c012b041f041e021b0218100d2d15]⟩,⟨2,0x5697af2afe1002198310,0x200100110100,[.raw 2 0x3fdf5df 16 0x13f01370130012f012d0a0136020c04]⟩,⟨2,0x377c48153842553458b0,0x1002100110100,[.raw 2 0x1fdf5df 10 0x13a0130012e06013602]⟩,⟨2,0x1481c3ad19ee951ad17c,0x1201101110000,[.raw 2 0x1f5d5ff 14 0x13a012f012e06013f0136013006]⟩,⟨2,0x8b81fe9d960a66856524,0x100100111200,[.raw 2 0x37df57f 12 0x13f0130012c06013e020c04]⟩,⟨2,0xc67c119d0d720756f22c,0x210010000111,[.raw 2 0x3df7fd5 8 0x13f02012c020c04]⟩,⟨2,0x10df73cceb4f1426a0ac,0x210010001111,[.raw 2 0x3df7f55 14 0x13f0136013006013a012f012e06]⟩,⟨2,0x24ffb46f6bec786a6218,0x110010001211,[.raw 2 0x35f7f75 12 0x13f0136013006013b020904]⟩,⟨2,0x2219ee84065a7035b5a8,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0xb2ff478befc3f9157c0,0x1101001211001,[.raw 2 0x177dd7d 16 0x1360130012d0223020c0a0137022404]⟩,⟨2,0x3a4b5b5c2aa5411e344,0x1012010100110,[.raw 2 0x1df77d7 10 0x1330201360130012d06]⟩,⟨2,0x19867720527421814ae8,0x1010210101110,[.raw 2 0x1df7757 10 0x13d0139013606012d02]⟩,⟨2,0x2117be162e866c2667c0,0x1012010101110,[.raw 2 0x1df7757 10 0x1360133013006012d02]⟩,⟨2,0x1e69f6c6c0211fa7c9d8,0x102101010001,[.raw 2 0x37dddfd 10 0x12d0201360133013006]⟩,⟨2,0x2a9dcd083add898e2340,0x102101011001,[.raw 2 0x37ddd7d 10 0x1360130012d06013302]⟩,⟨2,0x31e37ec85180fd7f5914,0x1001010210011,[.raw 2 0x1f77df5 26 0x1963c01963a062b01290a1a78193c1002c50f01350131012e06]⟩,⟨2,0x187124195882e7d8e67c,0x101201010001,[.raw 2 0x377ddfd 10 0x12d02013d0139013606]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3571.length) := [(0x3287a769c9bbd1b5d87c,3,38),(0x157ec0eff7fb6bf3ca05c,13,54),(0x2f045a2dfcddde7ec5d8,13,60),(0x1f406f9d3932c487a4a28,16,48),(0x520f896fe7180d82c168,17,47),(0x2375ed6d42b5934a11728,17,48),(0xae343df95078d0926edc,19,53),(0x590520faa5f0253cc40,20,25),(0x76abf423f66199ba9c18,20,35),(0x7ece49eee5c7cdb52ad8,20,62),(0x4ffbee911e835cab36c8,22,25),(0x11eaaee4d4a700912a10,22,48),(0xe1218c74eb0eea97ebac,24,55),(0xcf4034704f7f8a14fc8,25,43),(0x9ca13e4b06a29d066964,26,47),(0x88b0d8441c42c6a541e8,26,48),(0x185769e5a4df9078a518,26,53),(0x2bb634d09145d8a90894,27,54),(0x4307bd8373b057017e4c,28,53),(0x1352fd6e8fa97c972a78c,29,44),(0x27eb171647e4c5ac54b08,29,45),(0x1be858d80bde775fae380,29,49),(0x192f46f2106f04b1443fc,29,55),(0x16fed939ec34cbad79460,29,61),(0x1b0ee07c473a0211dee20,30,36),(0x205d1ea2cfe492632e70,30,53),(0x8013ca073ab5d5b30544,31,47),(0x215371632b032b917d30,32,49),(0x1058bf1b26d214eae3d9c,33,47),(0x792f67525d2640564908,33,49),(0x128f0e9cfff8143a953ec,33,54),(0x3223e75b312c91dbee30,33,60),(0xb05e091867abe7469454,35,56),(0x5f021a52d87ec7ea7a058,35,58),(0xb87e0a80e596b290ca72,36,43),(0x1e15e659a58bf57fa70,38,48),(0x2e5c7e99c012083b605a,38,49),(0x295d874d45e5a6be215e,38,53),(0x17323bcc7ab1c952dd4,38,55),(0x228bc96b18d049014e172,39,39),(0x178a9901c94133e255aa2,39,55),(0x31ae6e48619df66e071a,40,48),(0x9e1315352db879f0872,40,55),(0x1d7f9280fdfec1bcf10c,40,60),(0x18c32dac49dd2160ae7a,41,53),(0x1acac8c4048a4087222c,41,54),(0x135af52f97c83060d0ee,42,53),(0x117e66e1c3dd7b4124a,42,54),(0x384e416973a92ba0053,43,43),(0xf7584de06fc08d6577f,43,45),(0x66c21d7f00fead63fcd7,43,47),(0x96f33251ab56dd86c20,43,49),(0x5438c7cd823df76ec3be,43,54),(0x5c9afdb85ed865bb86ec,43,55),(0x2cf772e43a4adcf62ecb,43,58),(0x1297b5fc3f04ec094379,43,60),(0x845e3d78c7de42bfe33,43,63),(0x9de04fdf8efe52bc3b66,44,44),(0x23951a0c0cd205e3c4f8,44,45),(0x1252a2b416df47033d9e0,45,47),(0xcf05b934e79f4a757c10,52,56),(0x3d0b6f21d95c234c71e2,52,58),(0xa1b5efd309b1054c8940,52,63),(0x2d7b8c528a3278b1fa258,53,55),(0x1ebab2192905b146f3690,56,60),(0xe70567603e84928e3794,56,62),(0x230f307885cc2e159339e,56,63),(0x5cccc0726cd3e2309c0e,58,59),(0x1bc87ff5db8481f297b16,61,61)]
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
theorem conclusion : AffineWireTree.Solves t3571 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3571

namespace W113Vega13.C08.N3572
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3572
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3572.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2fa794328ff69ae4,0x1201100111000,[.raw 2 0x1f5f57f 10 0x13c013a012f06013202]⟩,⟨2,0x6c141ca8aba13e9c,0x20110101100,[.raw 2 0x3fd775f 14 0x13d01370130022408012e020c04]⟩,⟨2,0xad088cca56a4e50,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0xfba8c1a559ab4e4,0x1001210101100,[.raw 2 0x1f7775f 10 0x13a020304012e022404]⟩,⟨2,0x53efa622a9aa46c4,0x1000100111200,[.raw 2 0x1fdf57f 23 0x130020537053605340532052e041b021a0211020e1913]⟩,⟨2,0x2f2fa44f00d01eac,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x2176b7d65b12deb0,0x110011000211,[.raw 2 0x35f5ff5 23 0x13202053d053c053719300a2d021904140211020e1413]⟩,⟨2,0x1d4911a4b9c818ac,0x210011000111,[.raw 2 0x3df5fd5 10 0x13202013c013a012f06]⟩,⟨2,0x3bdf744e680cf044,0x120101010011,[.raw 2 0x37dddf5 12 0x12e022404013d0133013006]⟩,⟨2,0x9d163a0edb59ecc,0x120101011001,[.raw 2 0x37ddd7d 12 0x13d013c013b022408013302]⟩,⟨2,0x699a6493cae9e44,0x110011000201,[.raw 2 0x35f5ffd 25 0x13402053c053714300a2d021904140211020e0a031e011415]⟩,⟨2,0xbc3ceac2302e570,0x110101201100,[.raw 2 0x35ddf5f 26 0x13b013601310601963c01963a062b01290a1a78193c1002c50f]⟩,⟨2,0x9d3d138986d8468,0x110201011001,[.raw 2 0x35fdd7d 14 0x13d013c013b022408013a020104]⟩,⟨2,0x3f6880b6aa486b4,0x1001010210011,[.raw 2 0x1f77df5 26 0x1963c01963a062b01290a1a78193c1002c50f013b0136013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3572.length) := [(0x181bb0e676b93bd8,1,14),(0x4c443bb94f0f1fe8,1,16),(0x1a46295fb85510c0,1,43),(0x8c7d7248d0a2aa40,3,16),(0x20693a94c96146b8,14,14),(0xbb9704ebd83f2e8,14,45),(0x201509d855dd0268,16,53),(0x356b081f24f8fed0,16,54),(0x1ef78e831cfaf70,18,60),(0x34bfabad773b1824,19,47),(0x3e467bd49c8d230,20,25),(0x3a738e13ede0730,20,45),(0xf760dc1c71fa3d28,20,48),(0x847b2a0b6db92b78,20,55),(0x9a2db29bc7722184,20,61),(0xa8c8579af2e6158,22,47),(0x9f5b563f8ec9e5f4,22,60),(0xfeed36f4c526de8,24,25),(0x37ca348a45d62b20,24,45),(0x14358b3bb59ffe352,24,48),(0x4672fbcef2ad1cf6,24,60),(0x76c013ea742151c,24,61),(0x25f75b006823dae4,25,25),(0x81a84585d4edc56e,25,44),(0xaa39d0deb67a5e14,25,47),(0xba12392b2bc6caa8,25,54),(0xa0b2eeafbc9edd66,25,55),(0x63ebcd2c63a9219c,25,58),(0x3ed559a8ae7ca0d2,25,60),(0x82ca4e2b8ddc4be2,25,61),(0x8f04126bd939d8f8,26,35),(0x311464e533311704,26,60),(0x36fcb58cf13b34a8,29,29),(0x8126fe8b856460b0,29,45),(0x18f71477df2c3640,29,47),(0x274f794e27466a8,30,43),(0x4d0850b8a26c1514,30,49),(0x3cdfe7c15c2421a2,30,53),(0x5559786ae625486,30,54),(0x653870870be28ac,31,43),(0x6f09b3df3cec81f8,31,47),(0x1353b50850648308,31,50),(0x344e86e6d27602ce,32,53),(0x9159a5b7005cc8a6,32,54),(0x10e5ae1728f3c835c,33,47),(0xc626923ad4224f28,35,56),(0x6c2336ec729909e0c,35,58),(0x8f46be0c4fb5ee4bc,36,55),(0x585b92bf6cc81c8,38,45),(0xa6d8f62480ef25f,38,48),(0xa8562c7a310901f,38,60),(0x151b8332aea80f19e,39,55),(0x906fa6321a8fdfd,40,48),(0xe56a73117b563f,40,60),(0xb738fa007c72d56,40,61),(0x31c2e6c075875656,41,48),(0xd0dfe4c66bbda8e,41,61),(0x6d0bfdf347af426,42,48),(0x6826f4215a69e1a,42,53),(0xf0e4620f05aa812,42,61),(0x1be3b6dadc74c1e,43,43),(0x2eb55884674c4f00,43,47),(0x8d75e0e5ce825e4,43,49),(0x1b746cd1f0c63838,43,50),(0xe96891a6a0898b7,43,53),(0x3a5035f14b5a743,43,54),(0x1021acf0714a1e0c,44,48),(0x2cd30043f604195e4,44,49),(0x13ec3e3f7e0d91948,45,55),(0xc9731020b0524e32,45,58),(0x1167c2a3baaeed646,47,47),(0xbefef3911edc9c0c,48,49),(0x12b156a91ebdf432c,49,50),(0x10119927313c0f5e2,50,54),(0x9a6df1be61d7171,52,53),(0x9e38ab51fc304fc3,52,54),(0xb6d776b64eff3ac,55,58),(0xe4b52ee65b924ae,55,61)]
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
theorem conclusion : AffineWireTree.Solves t3572 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3572

namespace W113Vega13.C08.N3573
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3573
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3573.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xdcfff8c941424c961cd8,0x1000100211100,[.raw 2 0x1fdfd5f 34 0x1300201e13b3237193664343231642e322c0b2a042901fa23461e321c6e1904bf1b]⟩,⟨2,0x24255346ea430c875e5c,0x1020110101100,[.raw 2 0x1fd775f 6 0x13902012e02]⟩,⟨2,0x1566cbf0f4ca537b39d2,0x1000100121100,[.raw 2 0x1fdf75f 25 0x130020a370a360a2e052d052c012b081e021b04180e0d2d15]⟩,⟨2,0x4f21dbb31ab58d153594,0x110201010011,[.raw 2 0x35fddf5 10 0x12e022404013a020304]⟩,⟨2,0x82c683220ed5fcb28c0a,0x110100201100,[.raw 2 0x35dff5f 23 0x1310201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x481e48744a85a3e94198,0x1001210100100,[.raw 2 0x1f777df 10 0x13a02012e0224020306]⟩,⟨2,0x3169b3c67a2333308f5a,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x57f199c7ff5c4ef4e980,0x210010001111,[.raw 2 0x3df7f55 14 0x13b01320130060133012f012d06]⟩,⟨2,0xaa7d33d09e200ddad34,0x1210010001111,[.raw 2 0x1df7f55 16 0x13b01320130020c080137012f012d06]⟩,⟨2,0x2656a9515832dc9ed84,0x1201101110000,[.raw 2 0x1f5d5ff 14 0x133012f012d06013b0132013006]⟩,⟨2,0x313399d586ccc298f2bc,0x1200101111000,[.raw 2 0x1fdd57f 27 0x12f02283b05382d371432053123302d2d012b021a0810120e4617]⟩,⟨2,0x3103e869dc5fb3e847cc,0x1210010101110,[.raw 2 0x1df7757 8 0x138022304012d02]⟩,⟨2,0x1303a3a4f12aba7db150,0x1012010101110,[.raw 2 0x1df7757 8 0x133020304012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3573.length) := [(0xa1b41d7a1cec775309d0,1,31),(0x2120f8a3b2b5c475a868,3,41),(0x659be0a4a3404b9e074,13,52),(0x2dd55d3d8771c2a09db8,14,14),(0x676ffe83ea0bb9d5a148,14,35),(0x12ddd848fc74d77407e8,14,52),(0x10a71936fc9e91c1a302,15,49),(0xb2db4c280fd316ad37b0,17,35),(0x4c2fb7abfd613dc5a5f0,17,47),(0x5f670700fce597e4391c,17,49),(0x4f75cf635a7d8d8a1ff8,18,35),(0x556901b8b07e069a9f36,18,45),(0x53aae1d83bce449c5912,18,47),(0x11409bba981f49897b84,19,49),(0x2af7417a5fb91fe0d5e2,20,52),(0xc61e147a17d186bbf17e,20,55),(0xb2f26ae839843c690698,20,59),(0x26b01929ee1e983d48a2,21,47),(0x73c2afdf721a30378e3a,22,47),(0x3e4ce66f58c8a77e8cc8,23,53),(0x50ffc7e985691f3f5ce,23,54),(0x9a0dcc517e55a5fcb20c,23,55),(0x102a45e5f6b1ec7850b68,24,53),(0x660ededd756dd786b5a0,24,55),(0x44d852a558946257c948,24,59),(0x8466303acb785457fb50,25,25),(0x18d90135e3ea80c73136,25,43),(0x3112eafaebb7b2c41772,25,45),(0xf3ed1770f819e3609820,25,53),(0x79b3cb951d9216bbbbc,25,54),(0x29a613cd2451152a81d2,26,53),(0x24a6dcd870916a634be6,26,59),(0x18132d312bdad6f627da,27,49),(0xc5f47caaea9fd25d1d78,27,53),(0x21e7d564e55934c28f92,27,59),(0x112659cb02efd6e7aab6,28,45),(0x12ed6c8d37c9af2f1c4ec,28,53),(0x6609b11caafc29214784,29,29),(0xa3478d57cdbb01701318,29,30),(0xec03437b731a43f7fc8,29,43),(0x2197ade62879656f7b02,29,44),(0x2140f82aecc18f4935d98,29,45),(0x474d9dcf99a14f776b22,29,49),(0x14b4d634036e6f104fd8e,29,55),(0x190914daabdd66087eab4,30,36),(0x92b87a230271bab872fe,30,49),(0x343a03fcbce2f97de15c,31,39),(0xb906e6a330f6285695f2,31,50),(0x315f36ffcc0a13f83fb2,31,55),(0xbae64b8b174b8deb1e56,31,59),(0x132a4dcc8c94f294e876,32,48),(0x3565018c194e254784c0,32,49),(0x1c488c7c61ab8031e3a4,33,36),(0x27f5846851f6ee8663f2,35,42),(0x4b0a0013a6cdac3e04d18,35,56),(0x39e23d690b9240fd1af6,36,43),(0x1c4b0f214b0d99e65e04,38,48),(0x36fe6451445fa176f5f4,38,53),(0x4697f9b53cf707935a12,38,59),(0x4c0e9346c29e64a26017,39,39),(0x7fe78ee44b2a1bdb991,40,45),(0x3ffb07ce18109643b7d5,40,46),(0x555950a3a3eae971e59c,40,48),(0x1b0228ce47f85e501c5e,40,52),(0x154712c27821fc5b0406,40,55),(0x2ab7e57ebe0859b67766,40,59),(0x1fe1dc4b11f91700bcac,41,48),(0x1b85cc4122d09e0cad9c,41,53),(0x3bd6199bd56421f32f6,41,55),(0x220cf964cae37e46f361,41,59),(0x12a98b3f6edb5d10206,42,59),(0xe7a5384c2f9cd306d72,43,47),(0x26be87da341b31ca237c,43,49),(0x1426d6257838df141ab0,43,53),(0x176621af74caa20115a,43,54),(0x36afc3c56b09554d08df,43,59),(0x38f2f0c5e78004367a15,45,45),(0x759c28c485c151621abe,52,56),(0xb38555360573454e5a52,55,58)]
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
theorem conclusion : AffineWireTree.Solves t3573 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3573

namespace W113Vega13.C08.N3574
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3574
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3574.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,13905,0x1000100211100,[.raw 2 0x1fdfd5f 34 0x1300201963801af3703c2364b34642c082b0c2a0b29039023281e1e133c1005d519]⟩,⟨2,0x1c228,0x1000100121100,[.raw 2 0x1fdf75f 25 0x130020f370a36052d0a2c012b0221061e021b0218100d2d15]⟩,⟨2,0x4718b,0x1000100111200,[.raw 2 0x1fdf57f 23 0x130020537053605340532052e041b021a0211020e1913]⟩,⟨2,83115,0x10110200110,[.raw 2 0x3dd7fd7 16 0x137022404013801360130020c020b0a]⟩,⟨2,32643,0x10110201110,[.raw 2 0x3dd7f57 10 0x127020138020c020b06]⟩,⟨2,11340,0x1002100110100,[.raw 2 0x1fdf5df 10 0x1330130012d06013602]⟩,⟨2,0x1bbd6,0x110110200110,[.raw 2 0x35d7fd7 37 0x3a93701963219307d2f02ac2d062b012901fa240a1e01b41003c215013801360130020c08]⟩,⟨2,48228,0x110110201100,[.raw 2 0x35d7f5f 12 0x1310207040138020c020106]⟩,⟨2,26236,0x1101001210001,[.raw 2 0x177ddfd 10 0x138020c020b06012702]⟩,⟨2,1016,0x111011001012,[.raw 2 0x3575f77 11 0x136021930012b012a1907]⟩,⟨2,57858,0x111001020011,[.raw 2 0x357dff5 8 0x12e020130020704]⟩,⟨2,55084,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,47188,0x1101201011001,[.raw 2 0x177dd7d 14 0x1360130012d020c080137022404]⟩,⟨2,10883,0x1100101211000,[.raw 2 0x17ddd7f 31 0x12f02193801fa3719361931322c0c2b072a1927141e1e1b0a1a501603a919]⟩,⟨2,65435,0x102101010001,[.raw 2 0x37dddfd 10 0x12d0201360133013006]⟩,⟨2,24777,0x102101011001,[.raw 2 0x37ddd7d 10 0x1360130012d06013302]⟩,⟨2,2220,0x1001001210011,[.raw 2 0x1f7ddf5 12 0x138020c0201060131020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3574.length) := [(7749,0,0),(17638,0,1),(17063,0,2),(16859,0,3),(16144,0,4),(17417,0,5),(17556,0,6),(17057,0,7),(17401,0,8),(17753,0,9),(16531,0,10),(16124,0,11),(16675,0,12),(0x1a4530,1,1),(16983,1,2),(16786,1,3),(16858,1,4),(16479,1,5),(17038,1,6),(16401,1,7),(16613,1,8),(15989,1,9),(16525,1,10),(17808,1,11),(16955,1,12),(0x2d4c3,1,45),(0x22669,1,47),(0x120a5d,1,49),(8029,2,2),(16797,2,3),(17226,2,4),(17341,2,5),(16105,2,6),(16978,2,7),(16353,2,8),(16090,2,9),(17230,2,10),(16687,2,11),(16502,2,12),(8386,3,3),(16843,3,4),(16800,3,5),(16831,3,6),(16804,3,7),(16803,3,8),(16844,3,9),(16813,3,10),(16809,3,11),(16789,3,12),(0x54009,3,15),(0xa53cb,3,18),(0x68c5d,3,37),(8150,4,4),(16875,4,5),(17810,4,6),(16785,4,7),(17248,4,8),(17201,4,9),(16438,4,10),(16881,4,11),(16959,4,12),(7944,5,5),(16493,5,6),(16280,5,7),(17401,5,8),(16924,5,9),(16719,5,10),(17230,5,11),(16446,5,12),(7672,6,6),(17123,6,7),(16107,6,8),(16861,6,9),(17401,6,10),(16046,6,11),(17089,6,12),(8604,7,7),(17156,7,8),(16862,7,9),(16558,7,10),(16543,7,11),(16828,7,12),(7430,8,8),(16794,8,9),(17013,8,10),(16534,8,11),(18116,8,12),(7311,9,9),(16962,9,10),(17643,9,11),(16050,9,12),(8376,10,10),(17281,10,11),(16818,10,12),(8323,11,11),(17013,11,12),(7893,12,12),(7611,12,43),(0x3b1322,12,45),(0x35ea9b,12,52),(0x28177,12,56),(0x25f10,13,54),(50125,14,25),(0xa013b,14,56),(0x7263c,15,48),(0x1b878,16,46),(0x2dd83,16,48),(19112,16,52),(0x37b80,19,48),(0x214a9,20,46),(0x7a388,20,48),(0x6787a,20,52),(0x3ce58,20,55),(11250,21,48),(7459,22,52),(0xb9748,23,48),(0x326c7,23,54),(0x442e9,24,47),(0xa466b,24,56),(0x61e41,25,54),(0x4e989,25,56),(0x1a71a,26,56),(0x4f6eb,27,54),(39426,28,54),(0x6a076,29,45),(0x5fe6c,29,55),(66291,33,49),(0x18cfda,34,52),(0x2b3744,36,44),(0x8f6ff,36,45),(0x3aa119,36,46),(0x1d741b,36,48),(0x17a9d3,36,50),(0x1c6312,36,52),(0x26620d,36,55),(23831,38,54),(29882,43,45),(54529,43,47),(18468,43,56),(15964,44,47),(0x7c169,44,49),(0x1089e3,45,47),(0x15cb66,45,49),(0x8c30a,45,54),(0x1a7d3d,45,56),(0xbeaf6,46,49),(0xc1bcc,46,53),(0x93a05,47,55),(0x74477,48,53),(0x27d56,49,49),(0xdd328,49,50),(0x204e5,49,55),(0x5e61f,52,54),(0x36d2f,53,55),(0x440fe,53,56),(67894,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(318,![25,6,38,0,-27,2,2,-20,-15,12,-40,31,19]),(74,![39,-30,-5,0,8,-24,13,40,-3,-23,-24,-21,16]),(1576,![8,30,-22,0,36,-8,-11,-10,-22,-2,1,7,40]),(1075,![14,1,7,0,5,9,-7,-9,-23,29,-2,-40,-11]),(1227,![18,-16,32,0,-16,-7,14,-6,-29,23,-26,12,40]),(428,![40,-20,-19,0,23,-7,-21,8,-26,-37,5,6,9]),(952,![13,-30,16,0,-16,-21,36,-5,40,-36,-19,33,-26]),(1209,![18,2,14,0,12,-40,-28,-11,21,23,4,-6,-6])]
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
theorem conclusion : AffineWireTree.Solves t3574 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3574

namespace W113Vega13.C08.N3577
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3577
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3577.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x61582d1c59adf4cd60,0x1101001010021,[.raw 2 0x177ddfd 6 0x13702012702]⟩,⟨2,0x29c6fd497714dbcff0,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x16d0e5bf17765b6bb0,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x137020131020704]⟩,⟨2,0x6b04ee387376b98ce8,0x110001020011,[.raw 2 0x35fdff5 26 0x13602012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,0x1e118cf7723637e298,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020133020304]⟩,⟨2,0x2c16762ee4914e6120,0x101201010001,[.raw 2 0x377ddfd 21 0x12d020536053405300a240219061402100a030f11]⟩,⟨2,0xb3915edea7219a2d88,0x110011001211,[.raw 2 0x35f5f75 12 0x13202030401330130012d06]⟩,⟨2,0x20932db4d9ae8d4a50,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x1330130012d060132020304]⟩,⟨2,0x3435ff45f21d8eefe0,0x102101011001,[.raw 2 0x37ddd7d 8 0x12d020304013302]⟩,⟨2,0x13e3e8e543f865fcf0,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020132020904]⟩,⟨2,0xda049ca0c98457fc0,0x1001110120100,[.raw 2 0x1f577df 27 0x1e3605340f3305300f2d012a0a2402191c1802102d150136020304]⟩,⟨2,0x5b6221060841b06110,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013702]⟩,⟨2,0x13163c89b417947b80,0x210110101100,[.raw 2 0x3dd775f 8 0x131020704013702]⟩,⟨2,0x28f460cc9d04c47cf0,0x101101020001,[.raw 2 0x375dffd 25 0x12d020f3605340a330a300527021904180210020d1e030f15]⟩,⟨2,0x209140ddda306c18c8,0x100101010201,[.raw 2 0x37dddfd 12 0x1320130012d060133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3577.length) := [(0x62bf42a0208fe03c10,3,30),(0x9198356425f5529e8,3,38),(0x59d1a740a9962fc490,3,40),(0x1456c8fde76ae5cada,3,43),(0xdacefb089c4e8fe4c0,6,29),(0x2cb4936e86f3af9e68,6,38),(0x44e352cddbf061da4,11,43),(0x2a62ee105989d021b8,14,48),(0x29470b44d8e50ba71f0,14,54),(0x449c9d5baef2fe6570,16,36),(0x1f3d90910d61597e0e0,16,48),(0x5d0eb59550171a33d0,16,52),(0x1be591e99b64b26660,17,45),(0xbd58a1200bbc8924f8,17,55),(0x6a8267fe2127baae0,18,25),(0x8b3879b8b6f82d56e0,18,52),(0x4cb87fb4bfa21ae8c0,19,25),(0x6f1a22294a9d7104a0,19,55),(0x23d30f86c08633760,20,52),(0x847f3853d8c9370,22,24),(0x5a4995cee752d15f50,22,25),(0x100d81adde47c6607f0,22,52),(0xe46b16435977470b38,22,53),(0x30f497b4242ca949a0,23,24),(0x9740564a3c33bc6e88,23,52),(0x4903b4782538a687f0,23,53),(0x7bb0604bf42e8bff2,24,43),(0xcc0603af48683dcd00,24,45),(0x1bde4e2ed476e4dc068,24,48),(0x22987de3f616169c88,24,52),(0x554e81ff60f6f29500,25,25),(0x11a3560cc4f70503330,25,30),(0xd6b881da32e6d50a70,25,31),(0x39d37e37c4b8943f0,25,33),(0xa696abb8e8abbc210,25,43),(0x3ffaa8bf6e7bcf5e18,25,48),(0x8c5544671a4a975d28,25,49),(0x3f2f205558b881bd8,26,49),(0x15d5a300316f0c6dbd8,26,52),(0x4a42eeca8baaf9c690,27,45),(0x10dda45084ddbbcc00,29,29),(0x1c3a87fbee5f95dcee8,29,54),(0xd8a753a60b5fc91550,30,36),(0xdb861cbce910049310,30,45),(0x96832cb07d89c79018,30,48),(0x3123d69bd77cea4a7d0,30,49),(0x109aa3d3b1a803d578,30,54),(0xa0bab69572d46eb060,31,31),(0xc0efd6064baac9a940,31,47),(0x24df1c43c01881850f8,31,49),(0x4562193b9654ac9248,31,52),(0x19ca46db9311ed7f3d0,31,54),(0x7185a957f3b5d283d0,32,45),(0x8854303038c00701d0,33,52),(0x6adca6b4acdb34bea,34,43),(0x10b63ad1101fca68,40,43),(0x378501e80f165f174,40,54),(0x2ae21117116242d6c,41,54),(0x364458689ec2d9da4,42,45),(0x110e65b4c2e1034fac,42,52),(0x1bd7e12142653f4218,42,54),(0x7d48a66c59c782272,43,44),(0x8d7750ec3cbbba6b9,43,45),(0x5e59de4b5f7d8161a4,43,47),(0x332d6b4b7e599d8c87,43,52),(0x35a5b78b4ce08dc101,43,53),(0xcfa7a162f8339fd0b,43,55),(0x85c562dd130a37bfec,44,45),(0xd62505ac257ed8574c,44,48),(0x11708bf0c31f8629434,44,49),(0x2e3d2ca770c88e1de00,47,49),(0x2ee17e6d4e542276bf4,47,54),(0x3e2fa8b3511ee0b86f4,48,53),(0xf9ae0425ad4e2c1690,48,55),(0x33c1b200c0ae997c,49,49),(0x826702cb2cc5ebc1e4,49,55),(0x49dc2122f6b04e1f04,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3577 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3577

namespace W113Vega13.C08.N3578
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3578
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3578.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,39978,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,66844,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x2b492,0x110011000211,[.raw 2 0x35f5ff5 8 0x132020130020904]⟩,⟨2,76164,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020137020c04]⟩,⟨2,0x1cabb,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013702]⟩,⟨2,0x29bfa,0x120101010001,[.raw 2 0x37dddfd 14 0x1370136012d020c080133020304]⟩,⟨2,25986,0x120101011001,[.raw 2 0x37ddd7d 14 0x1370136012d020c02030a013302]⟩,⟨2,0x187ca,0x10110201100,[.raw 2 0x3dd7f5f 25 0x1370205350530052f052d1423021902130212040e14011415]⟩,⟨2,60034,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,90073,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013202]⟩,⟨2,46803,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020132020904]⟩,⟨2,28085,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x1330130012d060132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3578.length) := [(8253,0,0),(17358,0,1),(16957,0,2),(17320,0,3),(17694,0,4),(16843,0,5),(17724,0,6),(17424,0,7),(17656,0,8),(17574,0,9),(18128,0,10),(16421,0,11),(17119,0,12),(8706,1,1),(17330,1,2),(17311,1,3),(17338,1,4),(17311,1,5),(17342,1,6),(17318,1,7),(17289,1,8),(17276,1,9),(17361,1,10),(17328,1,11),(0x2ef3dd,1,12),(0x1053bc,1,48),(8534,2,2),(17324,2,3),(17617,2,4),(17072,2,5),(17538,2,6),(17322,2,7),(17504,2,8),(17455,2,9),(17722,2,10),(16884,2,11),(17214,2,12),(8692,3,3),(17320,3,4),(17369,3,5),(17331,3,6),(17331,3,7),(17374,3,8),(17350,3,9),(17328,3,10),(0x5df35e,3,11),(17349,3,12),(0x4fb28,3,13),(0xda3c2,3,14),(0x2e4e2,3,18),(0x89b15,3,25),(57532,3,26),(0xcba6c,3,28),(39062,3,43),(0x4ae1c,3,45),(0x22e6a4,3,52),(8524,4,4),(17586,4,5),(17075,4,6),(17351,4,7),(17153,4,8),(17233,4,9),(16967,4,10),(17759,4,11),(17466,4,12),(8551,5,5),(17550,5,6),(17351,5,7),(17568,5,8),(17511,5,9),(17735,5,10),(16819,5,11),(17222,5,12),(8602,6,6),(17301,6,7),(17161,6,8),(17203,6,9),(16950,6,10),(17807,6,11),(17428,6,12),(50123,6,53),(8659,7,7),(17312,7,8),(17322,7,9),(17279,7,10),(17365,7,11),(17351,7,12),(8614,8,8),(17255,8,9),(17021,8,10),(17687,8,11),(17422,8,12),(8619,9,9),(17076,9,10),(17644,9,11),(17407,9,12),(8313,10,10),(18135,10,11),(17505,10,12),(8195,11,11),(17127,11,12),(36705,11,25),(0x1748de,11,48),(0x195916,11,54),(8650,12,12),(0xa7bde,12,53),(0x1c92f,13,25),(0x58daa,13,48),(0x1abfc,13,54),(0x2f32d,14,14),(0x244e6,14,22),(72501,14,25),(0xf00a4,14,35),(0xe5f5d,14,45),(0x217de,14,48),(25287,14,54),(71575,15,54),(0x81d0a,17,45),(35609,18,25),(0x87466,18,54),(0x29f59,22,24),(48510,22,44),(31360,22,47),(0xf78ef,24,45),(0x87de8,24,48),(0x2de88,24,49),(87977,24,54),(966,25,25),(0x2dbca,25,26),(0x3a6de,25,35),(0xbe6d2,25,45),(0x2a499,25,47),(0x842a6,25,52),(0x4f15e,25,53),(0x2af61,26,47),(327,26,54),(0xaae6d,27,54),(0x366b5,29,44),(0x4a43b,31,54),(0x30b82,35,45),(0x1411cf,35,47),(0xfa620,36,44),(71296,36,50),(0x27307c,36,52),(27652,38,45),(12437,40,54),(10698,43,47),(39741,43,52),(26815,43,54),(79819,44,45),(0x7d913,44,48),(0x23f45,44,49),(35997,44,55),(0xea688,45,47),(0x52f76,45,52),(0x1a3678,45,53),(0xbe856,45,54),(0x19910f,47,48),(0x4de28,47,50),(0x3f072,47,52),(0x17e06b,48,53),(0x131f35,49,50),(0x7afc6,49,52),(0x3a72e,52,52),(0x272f1,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(488,![37,0,19,0,-19,21,-18,-2,-15,-12,-34,40,9]),(0x1e4f2,![1,-2,0,0,3,-3,-3,0,-2,0,1,0,4]),(29641,![1,4,3,0,0,-3,4,-1,2,-3,-2,-1,3])]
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
theorem conclusion : AffineWireTree.Solves t3578 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3578

namespace W113Vega13.C08.N3581
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3581
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3581.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x1223ce48bb844f5534ea,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x173b9f59abd8c4618dad6,0x1010110101102,[.raw 2 0x1dd775f 32 0x323601af3401fa30032b032a0a2803c2241e1f141d018c161e1403a917013802]⟩,⟨2,0x37b2e68c22314b68f592e,0x101001010021,[.raw 2 0x377ddfd 8 0x138020127020c04]⟩,⟨2,0x6fb2f227c83e49a9aebec,0x1101001010021,[.raw 2 0x177ddfd 6 0x13702012702]⟩,⟨2,0x14ee7678653c4bfbc24b94,0x201001010011,[.raw 2 0x3f7ddf5 39 0x1380203a93603a93403a93103a930032a222803261e1f1e161e12049c1001e60f01aa0e12ae1b]⟩,⟨2,0x2970c6409c92deb82bc7a,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013602]⟩,⟨2,0x2ec9a924cac38182a2b0e,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xd106b379f27fa7990bd34,0x100101010021,[.raw 2 0x37dddfd 10 0x1380224040133020304]⟩,⟨2,0xbed69d244c214e515fa0,0x100101011021,[.raw 2 0x37ddd7d 10 0x1380224020306013302]⟩,⟨2,0x1a01c37905abcca7fcc38,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020133020304]⟩,⟨2,0x10692129a8a692063b1fcc,0x110100201100,[.raw 2 0x35dff5f 23 0x1310201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x5308c41c9723160573462,0x1210110100100,[.raw 2 0x1dd77df 18 0x136013501340133012f02240c0138020304]⟩,⟨2,0x5cb7eb0a33db1beba60fc,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x3aee91be61b694a41a64c,0x100101210001,[.raw 2 0x37dddfd 31 0x323832340293317d2f01af2d082b032a01c8241e1e6e1902de150133020304]⟩,⟨2,0x98a1d4dbd5bed406e77e8,0x201001011011,[.raw 2 0x3f7dd75 18 0x1380203040136013501340133012f02240c]⟩,⟨2,0x29261229e25d035d561e6,0x1002110101100,[.raw 2 0x1fd775f 6 0x13602012e02]⟩,⟨2,0x570cbf2ed2beccb9e4516,0x1001210101100,[.raw 2 0x1f7775f 8 0x13602012e022404]⟩,⟨2,0x32d100a3f40d728d0ca2c,0x110001010211,[.raw 2 0x35fddf5 10 0x1320130012e06013602]⟩,⟨2,0xed3188cd23dbbbed24b8,0x1110001010201,[.raw 2 0x15fddfd 16 0x13701340130020a0801380136012706]⟩,⟨2,0x2d0717b880dd4fec0d7a2,0x10110201110,[.raw 2 0x3dd7f57 29 0x127022d3705360f340a3319311430142d012828230819021502123719]⟩,⟨2,0x12387719493a7e502fc1a,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1360135012f06013202]⟩,⟨2,0x4445ca835ed95297b686,0x110011000211,[.raw 2 0x35f5ff5 10 0x1320201360130012e06]⟩,⟨2,0xcbcfcca4945d9ec60a56e,0x210011000111,[.raw 2 0x3df5fd5 10 0x1320201360135012f06]⟩,⟨2,0xd2eefe33cfb353960364,0x200101011011,[.raw 2 0x3fddd75 18 0x13802240203060136013501340133012f0a]⟩,⟨2,0x333de590f30316b0ab0e6,0x1000100211100,[.raw 2 0x1fdfd5f 25 0x130020a38053505340a3105270a25021f061902160a030f15]⟩,⟨2,0x6fcce7d6cea1f367fbe20,0x1012010100110,[.raw 2 0x1df77d7 8 0x13302012d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3581.length) := [(0x5370f40d4feabf4cdd5de,3,38),(0x78950dcde84a0ad6db9e6,3,41),(0x56c525ab026b9a65dbe8e,3,43),(0x15dad2495f2f16132dc26,6,38),(0x24479c9177089eaa69d4,13,14),(0x320e47ef4e94463d9058c,13,22),(0xcb7bc4601409283b580,13,43),(0xe6c29438d067ad0972244,13,52),(0xcca50d416167193a0ff0,14,22),(0x42476167a80973dd4b3ac,14,52),(0xb9cfea90d1034f8e3a004,15,48),(0x464b2dbd11d4cdafa401fc,15,52),(0x6b92d89ef462c51ec6178,16,16),(0xa698cd846dd05ef28d510,16,31),(0x144d57c03e1fc9eba49ef8,16,36),(0x1ff3b06f0f67b01b592a66,16,47),(0x342bd3ffd5701b76f1f8b4,16,48),(0x1ebef727be8d517930706a,16,49),(0x821eafac22c50e176c3e0,16,52),(0x23185fce8a0c62bd96c592,17,48),(0x18638a155d77f523f3cc9a,18,47),(0xe38e448aea6019af320d2,18,56),(0x2ee7e598594aa25df8fba,19,47),(0x1028781ed2b16203da8f46,19,56),(0x62510ab92423e2ae0bd88,20,20),(0x30376ecebdaaaa6e2cbc,21,25),(0xfeeb311c71f53f494e0c,22,22),(0x1531ac8cad21f649df1fa4,22,52),(0x3d4c979ff20983ee48560,23,25),(0x6644f41191aed094d74f0,23,32),(0xa223958fe16b6364d147a,23,44),(0xe2974954465749aa088aa,23,56),(0x19e33e69d5979f3a384ec,24,43),(0x9c7b103e189c76d8a3240,25,25),(0x82f7f9f3a12d9e32884ac,25,27),(0x1b28cb3b0d30ba99ed2e2,25,42),(0xa25ca625e1f438731ba,25,43),(0x3c4ce3b1f0922bdc6dc17c,25,54),(0x1cd93a954d1dc826306fe6,26,52),(0xc5ced8203db130ecc067c,29,29),(0x2752326d2ac62994ac9820,29,45),(0x2ea12c32b0ffe31994b4d0,30,36),(0x21349ad3204835f6a570be,30,52),(0x39f786af90dd3a49106a,31,43),(0xf0ae408eec67feabe5b42,31,49),(0x317be9563bc5f5f308282,31,52),(0x2ecceb75115985a77e84a4,32,45),(0x8a4493e57517bb69dda5a,33,47),(0x25188c0fe7bfee48830b14,33,52),(0x55aab9f44d470441f2e3a,36,41),(0x254030a307e5b35651934,36,42),(0x21083f0231e8f6378efb9,38,45),(0x3bc13cb8082d02b8d469d,38,48),(0x52514cafe6cd8c131ede,39,40),(0xf8987a3b5c6c34bbe80d,39,42),(0x19bc7e49b82423cd8fb63,40,48),(0x3b4b2e5a42fa44bb19c3e,41,48),(0x819f3ec3423ed5e1df10f,41,52),(0x488d6c157f280168e8897,42,48),(0x887e53761dd3c923ede0,42,49),(0x4a1985f3fd1dae1a92caf,42,56),(0x4e0b8254272796d86374,43,43),(0x88db118c9e8d3bb8d77ea,43,47),(0x1b94732685059f688d7da,43,52),(0x2cf804a6c4a04bbb4ea2a,43,54),(0x2eb266a30f9982d0b321d,43,55)]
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
theorem conclusion : AffineWireTree.Solves t3581 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3581

namespace W113Vega13.C08.N3582
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3582
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3582.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xa1ea3b7,0x1101001010021,[.raw 2 0x177ddfd 6 0x13702012702]⟩,⟨2,0x7afbae6,0x2101001010011,[.raw 2 0x377ddf5 6 0x13702013802]⟩,⟨2,0x295b9d3,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x137020131020704]⟩,⟨2,0x661e735,0x1101201010001,[.raw 2 0x177ddfd 10 0x1380137012d06012702]⟩,⟨2,0x4043864,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013602]⟩,⟨2,0x344ba26,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1360135012f06013202]⟩,⟨2,0x12a440,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1360130012e06013202]⟩,⟨2,0xcf9a1e,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1300201360132012e06]⟩,⟨2,0x71c20d9,0x1000100121100,[.raw 2 0x1fdf75f 23 0x1300205350534052e052c0527021f02190218040d0f13]⟩,⟨2,0x8114b59,0x210011000111,[.raw 2 0x3df5fd5 10 0x1320201360135012f06]⟩,⟨2,0x1caada1,0x110101201100,[.raw 2 0x35ddf5f 24 0x131020604019636019635062b01290a1a78193c1002c50f]⟩,⟨2,0x283d94a,0x1012010101110,[.raw 2 0x1df7757 8 0x133020304012d02]⟩,⟨2,0x468ae89,0x1012010100110,[.raw 2 0x1df77d7 8 0x13302012d020304]⟩,⟨2,0xc4f7ce,0x100101211001,[.raw 2 0x37ddd7d 23 0x2831142f0f2d052c012b0a1f101902121e032d13013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3582.length) := [(71296,0,0),(0x22798,0,1),(0x228c0,0,2),(0x226e9,0,3),(0x22cf0,0,4),(0x22645,0,5),(0x22699,0,6),(0x2269c,0,7),(0x22582,0,8),(0x22700,0,9),(0x22744,0,10),(0x22748,0,11),(0x22923,0,12),(70510,1,1),(0x22b7a,1,2),(0x22923,1,3),(0x22874,1,4),(0x2265d,1,5),(0x226f7,1,6),(0x225f8,1,7),(0x22618,1,8),(0x22b4c,1,9),(0x22cb0,1,10),(0x226a0,1,11),(0x22dc1,1,12),(0x4aa7c9b0,1,36),(0x14789662,1,49),(71048,2,2),(0x228df,2,3),(0x226be,2,4),(0x227c7,2,5),(0x228c9,2,6),(0x228ec,2,7),(0x2268e,2,8),(0x22174,2,9),(0x224b0,2,10),(0x22df8,2,11),(0x22abf,2,12),(70764,3,3),(0x226e9,3,4),(0x22901,3,5),(0x228e6,3,6),(0x228ef,3,7),(0x228e2,3,8),(0x228ed,3,9),(0x228ed,3,10),(0x228f7,3,11),(0x228ea,3,12),(0x12b7de34,3,13),(0x233d9e3a,3,22),(0x1478eabc,3,31),(0xece12e63,3,35),(0x115fbe202,3,36),(0x3f74c0dd,3,39),(0xe2e5c3,3,40),(0x665a91,3,43),(0xe2364751,3,46),(0x7e1f75e9,3,47),(0x21e019d9,3,53),(0x65c1276e,3,56),(71290,4,4),(0x2279d,4,5),(0x227d3,4,6),(0x22750,4,7),(0x22860,4,8),(0x226cc,4,9),(0x225c8,4,10),(0x22784,4,11),(0x225db,4,12),(70788,5,5),(0x227e1,5,6),(0x228ad,5,7),(0x228fa,5,8),(0x22e44,5,9),(0x22cdd,5,10),(0x22543,5,11),(0x228fa,5,12),(70245,6,6),(0x228c5,6,7),(0x226a0,6,8),(0x22d95,6,9),(0x22d23,6,10),(0x2260d,6,11),(0x22b3c,6,12),(0x74a90b39,6,35),(0xbda1262,6,44),(0xf3b2efc8,6,45),(0x738ceaf0,6,53),(0x5a4ff614,6,54),(70742,7,7),(0x22770,7,8),(0x22c9c,7,9),(0x22cd8,7,10),(0x22612,7,11),(0x229f5,7,12),(70943,8,8),(0x2328d,8,9),(0x2301c,8,10),(0x2222e,8,11),(0x22805,8,12),(70335,9,9),(0x22198,9,10),(0x22b60,9,11),(0x21cfd,9,12),(0x19c04106,9,25),(69504,10,10),(0x22e70,10,11),(0x21fe5,10,12),(70498,11,11),(0x2313b,11,12),(70928,12,12),(0x541984b,12,48),(0x1e6bfd9,13,43),(0x6b26921,21,53),(0x92505c8,22,25),(0x415952f,24,49),(0x578303,25,40),(0x1a36d30b,25,46),(0x377f9c1,25,49),(0x955a0a1,25,51),(0x10fa03b4,25,52),(0xb779ae8,25,53),(0x10647be0,25,56),(0xc845d5,30,52),(0x3c4735dd,35,36),(0x52cdc048,35,45),(0x54dce839,35,47),(0x8bd5b98e,35,48),(0x6378b9c,35,55),(0x5568c9b0,36,39),(0x41c08cb,36,43),(0x1e875f48,36,45),(0x6f3df113,36,53),(0x9321ba,38,48),(0x13b41dd2,39,49),(0xbdd715ca,39,52),(0x7ae70,40,43),(0xddccab,40,48),(0x130345,43,43),(0x20285a0,43,45),(0x38def5f,43,47),(0x2e7aca7,43,52),(0x3bf2a6b,43,53),(0x8d45b8b,43,54),(0x4edfd74,43,55),(0x1a0d062,45,46),(0x5cf196af,45,47),(0x15696b1d,46,55),(0x3d3eb0c0,47,50),(0x39ca831b,47,52),(0x7502aaf,47,55),(0x2ba7dc55,48,48),(0x187287fa,48,49),(0x14347bb9,48,51),(0x80da1b8,48,52),(0x1e9e85ed,48,54),(0x25b9907f,48,56),(0x5e559b9f,49,53),(0x4c6cccb4,52,52),(0x64dccd8d,52,53),(0xfae708b,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2f869,![2,25,-11,0,-5,9,-7,17,13,-34,-40,29,-19]),(0x154d1c,![3,22,-19,0,-2,16,28,0,19,-40,-19,23,-28]),(0x3047f0d,![1,2,3,0,0,-2,-1,-1,-3,-3,-1,2,4]),(0x3e9fa,![7,18,27,0,-3,-16,-9,-10,-28,-35,-13,25,40]),(0x28653ad,![0,0,1,0,0,-1,-3,-1,-3,3,4,-2,3]),(9182,![5,4,-6,0,-5,12,33,11,27,-30,-40,19,-31]),(0x9cb64,![5,-21,24,0,-9,-3,5,21,-40,-25,-8,17,16])]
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
theorem conclusion : AffineWireTree.Solves t3582 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3582

namespace W113Vega13.C08.N3585
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3585
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3585.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x70dadc519612ba5038694,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x139020132020304]⟩,⟨2,0x2c2ac5ca88fa7386638a8,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304013202]⟩,⟨2,0x293f23e080f4441e349d8,0x1001201110000,[.raw 2 0x1f7d5ff 24 0x1390241364b35032b3e1f021b0418021602122010019b13]⟩,⟨2,0x3a30c2001a7880ea047c4,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x1380201320209020306]⟩,⟨2,0x6e662b1811e1b222c5ab4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020132020904]⟩,⟨2,0x3d3896bbb7b5c3f9b1bc8,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x23f3325b116a4c862a8ee,0x1101001210011,[.raw 2 0x177ddf5 25 0x5350530052f052d1423021902130212040e14011415013702]⟩,⟨2,0x25bf6b747fe0d53b8b52a,0x1000100121100,[.raw 2 0x1fdf75f 25 0x1300205370a3505340a2e052c041f021e04190418060d1915]⟩,⟨2,0xb4e32dd4c7dffb42e6a2,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013702]⟩,⟨2,0x21299debd24554cc92074,0x1002101111000,[.raw 2 0x1fdd57f 12 0x13902030401360135013206]⟩,⟨2,0xc52ae2bb856f104a9a82,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x26e06b81f11bba7ff428c,0x120101010001,[.raw 2 0x37dddfd 16 0x13901350134022402030a0133020304]⟩,⟨2,0xb0888f3d41c53a7c8b42,0x120101011001,[.raw 2 0x37ddd7d 14 0x13901350134022404030a013302]⟩,⟨2,0x842ffbd3e32ad3daacb08,0x20110101100,[.raw 2 0x3fd775f 8 0x13702012e020c04]⟩,⟨2,0x12726ceb0ee4527d14830,0x110012000111,[.raw 2 0x35f7fd5 8 0x132020139020304]⟩,⟨2,0xcbf3e35057915e53eb3a,0x110210001111,[.raw 2 0x35f7f55 24 0x41364b35032b3e1f021b0418021602122010019b13013902]⟩,⟨2,0x2ea058f3f7d0e9fca3118,0x110011001211,[.raw 2 0x35f5f75 10 0x1320203040138020904]⟩,⟨2,0xd7e01687c7b8a3b1e6ba,0x1001102110010,[.raw 2 0x1f5f5f7 10 0x1390201040134020304]⟩,⟨2,0xb4f9966998224f0ff2ae,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013702]⟩,⟨2,0x1ba9eb67623337f2757e2,0x1001010211011,[.raw 2 0x1f77d75 25 0x19361e35012b021a161902170c106e033c1101390132013106]⟩,⟨2,0xa26cdd1f8efc686e39bc,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020137020c04]⟩,⟨2,0x2ef5e71d347582c7f590c,0x110101200100,[.raw 2 0x35ddfdf 25 0x139013201310619361e35012b021a161902170c106e033c11]⟩,⟨2,0x1763380ae3dd804ef57b0,0x110100201110,[.raw 2 0x35dff57 36 0x13102010401af3901af3602ac340d2b0c280626322302ac19321632110a0e3203079d19]⟩,⟨2,0x40752545e057b07ccfb7c,0x110201010001,[.raw 2 0x35fddfd 16 0x13901350134022402030a0136020104]⟩,⟨2,0x14ae09cc05e8afff2d2b8,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013602]⟩,⟨2,0x249af2329f5752f1e09a6,0x112010000111,[.raw 2 0x35f7fd5 12 0x13601350132060139020304]⟩,⟨2,0x362cbe1a2e08c5930620,0x110010200111,[.raw 2 0x35f7fd5 10 0x1320222040139020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3585.length) := [(0xf3e0e06d881eddb32a0fc,3,13),(0x3ef156aa7cc2f831b48d0,3,17),(0x2e99608d4fc3d9519c362,3,38),(0x527f76050c2b8697bc32a,3,40),(0x1065463d82b3541265316,12,43),(0x37c24aec6efab9924b848,14,14),(0x3465b2ec2aca58e3f108,14,43),(0x114343168bace943cd600a,14,52),(0xab929365d4cd0493fc37a,14,53),(0x2f39c8d90b324b25606964,16,35),(0x99fa669d13a9bdfefd26,16,43),(0x21e3d97704a8f964de8e04,16,48),(0x182661e46b5666aba1013c,16,53),(0xb9e9edc4cd305a12ff1d4,17,48),(0x5022460f794b54c1d2bac,19,35),(0x39df762365541fc383a00,19,44),(0x1c29aa3cd93f76917d184,20,25),(0xadac956f7b70ef9397cec,20,56),(0x203ca170a1b9fba8a48c6,21,45),(0x5d50b211f5b903a993454,21,53),(0x5253fcfadf1cd9daa2cbc,23,25),(0x111a365a4597cf987999be,23,53),(0x24f73f265e204eec9aef58,24,35),(0x7ef31f2dcb67f6b2ec93c,24,49),(0x4cb727e65bb8fa933e26a,24,56),(0x1f2e266a2e24bc76d29c,25,25),(0x3fe133dd68f8ddd7b144,25,43),(0x18ef6027ce9e91ed67d78a,25,54),(0x5e9612d9c3c1fdc00558,26,26),(0x23fa9227d61890fc71350,26,45),(0x905cd1f6974a94bf342b0,26,48),(0x18c60bca0b89f3279c6b2,28,47),(0x9a7bc338a8dbb797f1d0c,30,31),(0x1d7ce2958390fd6ea7ca3c,30,36),(0x70c9ad8e14ab2715c7e26,30,39),(0x23fe54996317ecae6bb8d8,30,45),(0x66b6987ce3d45c26563ca,30,56),(0x8911b5d87722c8370db34,31,50),(0x3217fa27de978f617f422,31,53),(0x18d5c03e0a2f099bafa9b8,32,45),(0x3c7cba559a29cc1f85aca,32,47),(0x42b03f5cde9eb0999f2c6,32,54),(0x30908aa5da067f8c84034,33,45),(0xc295bc14c7a563b51662a,33,53),(0x148aeb4c2d90df3ade0c2,35,41),(0x2002a73d121c5449b82ae,35,42),(0x229733bf93effdfe31c77,38,48),(0x5687349d1adb4eb6ee84,38,49),(0xd294e5867a1e1928cddfe,39,39),(0x9ce7fa07ac7096d45389,40,52),(0xf0909bd0df6f2bf7d3cb,40,57),(0x14c966b1ceadce330b0a3,41,56),(0x198e36868db2404b17c20,42,44),(0xd5369de20b2f9ada8953,42,52),(0x2441ef4dc9c951889add9,42,53),(0x2f0d9d69d40547dfa1e2,42,56),(0x340adbc4451e9195ed4d,43,43),(0x3384aea20bc84f8851423,43,45),(0x343c7ea324b81da3ef012,43,47),(0x59c65dc05757fec3006e,43,53),(0x9208abc2959b41f2472c,43,54),(0x89dce8ca2cd2d9403db48,47,53),(0x3ee99be4038602383c241,48,53),(0x44600d979ef301f8c8ed2d,55,55),(0xd8e3fffaf0176dfa35174,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3585 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3585

namespace W113Vega13.C08.N3586
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3586
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3586.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xcbaf8d,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x4cd9d1a,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013702]⟩,⟨2,0xd9012c4,0x1000100121100,[.raw 2 0x1fdf75f 25 0x1300205370a3505340a2e052c041f021e04190418060d1915]⟩,⟨2,0x2349a2a,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1360135012f06013202]⟩,⟨2,0x59973a0,0x1201101110000,[.raw 2 0x1f5d5ff 10 0x133012f012d06013902]⟩,⟨2,0x5629567,0x1101001210011,[.raw 2 0x177ddf5 25 0x5350530052f052d1423021902130212040e14011415013702]⟩,⟨2,0x43ccfb9,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013602]⟩,⟨2,0x2355124,0x1001210101100,[.raw 2 0x1f7775f 8 0x13602012e022404]⟩,⟨2,0x36e084,0x20110101100,[.raw 2 0x3fd775f 8 0x13702012e020c04]⟩,⟨2,0xa7d99fa,0x210010001111,[.raw 2 0x3df7f55 10 0x139020133012f012d06]⟩,⟨2,0x6a51b5f,0x1012010101110,[.raw 2 0x1df7757 8 0x133020304012d02]⟩,⟨2,0x5531c9,0x110100201100,[.raw 2 0x35dff5f 26 0x13102012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x31fdee2,0x110101201100,[.raw 2 0x35ddf5f 24 0x131020604019636019635062b01290a1a78193c1002c50f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3586.length) := [(0x2cd83,0,0),(0x59f30,0,1),(0x59afe,0,2),(0x59d74,0,3),(0x59bc1,0,4),(0x59e85,0,5),(0x59f13,0,6),(0x59b2c,0,7),(0x5a0d4,0,8),(0x59c8d,0,9),(0x59aaf,0,10),(0x59c0c,0,11),(0x59b44,0,12),(0x2cbdf,1,1),(0x59abe,1,2),(0x59eb0,1,3),(0x59c59,1,4),(0x59d79,1,5),(0x116a97568,1,6),(0x5a3c8,1,7),(0x59eb8,1,8),(0x59915,1,9),(0x59a33,1,10),(0x598d0,1,11),(0x59616,1,12),(0x1dcabb22,1,36),(0xe8f209,1,43),(0x4327d68a,1,47),(0x2882596c,1,49),(0x48084e2e,1,52),(0x2cd55,2,2),(0x59cea,2,3),(0x59e59,2,4),(0x59bf9,2,5),(0x59bae,2,6),(0x598d7,2,7),(0x59c85,2,8),(0x5a0ed,2,9),(0x59be0,2,10),(0x59e20,2,11),(0x59d75,2,12),(0x2cb59,3,3),(0x59deb,3,4),(0x5983f,3,5),(0x59c14,3,6),(0x5967f,3,7),(0x59a8d,3,8),(0x59ddd,3,9),(0x59c8c,3,10),(0x5a23e,3,11),(0x59eef,3,12),(0xab1836d2,3,13),(0x140d558,3,38),(0x3a75de2a,3,47),(0x3b959f9d,3,51),(0x2918dcb5,3,52),(0x20c090dd,3,54),(0x743ff935,3,55),(0x2576f544,3,56),(0x2cd3e,4,4),(0x59dc2,4,5),(0x59e16,4,6),(0x59f5d,4,7),(0x59b49,4,8),(0x59a90,4,9),(0x59d18,4,10),(0x59a91,4,11),(0x59d4d,4,12),(0x2ccae,5,5),(0x59a89,5,6),(0x599cf,5,7),(0x59bc8,5,8),(0x59c69,5,9),(0x59ca2,5,10),(0x59f41,5,11),(0x59c10,5,12),(0x2cc57,6,6),(0x59d82,6,7),(0x59aec,6,8),(0x59beb,6,9),(0x59c0d,6,10),(0x59ca9,6,11),(0x59b12,6,12),(0xc97d041,6,20),(0x3fb04ab4,6,47),(0x2999c988,6,48),(0x28227f84,6,49),(0x383e1335,6,54),(0x2c7c7,7,7),(0x5a10f,7,8),(0x5a1c1,7,9),(0x59ad2,7,10),(0x5a3c1,7,11),(0x59e1a,7,12),(0x2cefd,8,8),(0x595b8,8,9),(0x59bed,8,10),(0x59ab3,8,11),(0x597dc,8,12),(0x2ccf2,9,9),(0x59fb2,9,10),(0x59995,9,11),(0x59f95,9,12),(0x2cef3,10,10),(0x59c3c,10,11),(0x59d2a,10,12),(0x2cbe0,11,11),(0x59ba9,11,12),(0x2cf6e,12,12),(0x42f314b8,12,25),(0x12550ed11,12,35),(0x7489b927,12,48),(0x53bc426d,12,53),(0x6ae5cc3,14,25),(0x5a396c3,17,56),(0x1458552,19,25),(0x1ded3ff,21,25),(0x1e63894,21,47),(0x67dd69d,21,53),(0x6a8aa27,21,56),(0x11f51d4,22,25),(0xaff78ef,22,44),(0x11adc303,22,53),(0xc549730,22,56),(0x91fbfa1,24,49),(0x92dcce0,25,25),(0x882490b,25,29),(0x2246a2fe,25,45),(0x2c5215cc,25,53),(0x2744f322,25,54),(0x35d6862,26,56),(0x10f6543c,29,52),(0x33a3904,33,56),(0x5a9f981,35,36),(0x6292f292,35,47),(0x3aaa90d9,36,50),(0xa9b983f9,36,53),(0x33591f91,36,57),(0xb3037,38,48),(0xfb669b9,39,47),(0x11c65fbc,39,52),(0x153e000,43,44),(0x330eae2,43,47),(0x133465,43,53),(0x2ea66103,44,49),(0x5bafe92,44,55),(0x30237e1b,45,46),(0x80b58403,45,47),(0x4f501c8,45,53),(0x4349296,45,55),(0x2876573f,47,48),(0x1e7868e1,47,50),(0x15153324,48,51),(0x3569b04,48,52),(0x5deef525,48,54),(0x6bf68dc,48,55),(0x142fcf13,48,56),(0x3344ce2,52,53),(0x92ddaf4,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xca4a6,![10,31,12,-1,-8,-3,3,12,3,-40,-19,10,2]),(0xbb1bf,![29,-27,2,3,14,-17,-40,21,-26,-14,0,-5,-7]),(0x149231,![11,-2,-20,-24,1,4,-1,8,33,-7,5,-12,-40]),(0x192db9,![13,19,-8,-36,16,-28,-17,-40,-2,12,-1,34,5]),(0x71ca3,![25,31,-17,-3,0,0,2,10,40,-36,-28,2,-40]),(0x216d96,![14,-11,21,-2,-13,-5,-6,40,-24,-30,9,-12,-2]),(0x2d257,![16,14,4,-4,1,-1,-1,14,1,-40,-2,-5,-13]),(0x37475,![9,-40,-23,4,11,3,-15,22,16,10,-6,-15,-37]),(0xcea86,![4,-4,-5,-40,1,-11,17,-13,13,1,2,17,-14])]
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
theorem conclusion : AffineWireTree.Solves t3586 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3586

namespace W113Vega13.C08.N3591
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3591
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3591.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1ffa2c176295e1c5256,0x1000100121100,[.raw 2 0x1fdf75f 25 0x13002193919381935192e022b02260a1e0a1b14190a0d6415]⟩,⟨2,0x807c0245f1e466cfb6,0x1121001010011,[.raw 2 0x177ddf5 10 0x13c0133012e06013702]⟩,⟨2,0x16c8068d54f879d3ad2,0x120101011001,[.raw 2 0x37ddd7d 10 0x13c0137012e06013302]⟩,⟨2,0x1704540ec1dce7a022,0x1101001210011,[.raw 2 0x177ddf5 21 0x53c05351423021904130211020e0a011411013702]⟩,⟨2,0x3e691c2f6eff690f5a,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1360135012f06013202]⟩,⟨2,0x3bf1673ddb8220910e,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013602]⟩,⟨2,0xf5e829179f41c823ec,0x110011000211,[.raw 2 0x35f5ff5 10 0x1320201360130012e06]⟩,⟨2,0xde46ac36a80d0f0c6a,0x20110101100,[.raw 2 0x3fd775f 10 0x13702013c0133012e06]⟩,⟨2,0x7fc96268ed5c7b9cc0,0x210011000111,[.raw 2 0x3df5fd5 10 0x1320201360135012f06]⟩,⟨2,0x63dbf655eee5bdcc06,0x110012000101,[.raw 2 0x35f7fdd 6 0x13402013a02]⟩,⟨2,0x5c44fb3c110f777d3c,0x1101001210001,[.raw 2 0x177ddfd 12 0x13c0133012d022308012702]⟩,⟨2,0x760c9a68f985247964,0x110100201100,[.raw 2 0x35dff5f 23 0x1310201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x4a5a5d1b9895104f2,0x1021010100110,[.raw 2 0x1f777d7 10 0x13302013c0137012e06]⟩,⟨2,0xba322cdf9bba9a9d0,0x1010210100110,[.raw 2 0x1df77d7 12 0x13302240401380130012d06]⟩,⟨2,0x4d9ef06470ccaff14,0x1001010210011,[.raw 2 0x1f77df5 26 0x19636019635062b01290a1a78193c1002c50f013b0138013106]⟩,⟨2,0x358070339e56918440,0x1201001110001,[.raw 2 0x1f7d5fd 12 0x13c0133012d022308013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3591.length) := [(0x2d8224a9234af15a550,3,13),(0x19a10c1b6ed6e3cd18,3,16),(0x15eda154c6ea5b0c9bc,13,48),(0x10ba1e7a2b344adf22,13,60),(0x7e000a173dd95b108c,14,22),(0x164c72cc5bcc8884376,14,60),(0x12b82e961fb1a11ed0a,15,56),(0x101e44501a9f7d18f20,16,48),(0xb4d78c6e26e842b5bc,16,58),(0x1956c9e82957de2f7d4,17,49),(0x64ee747f284aff1a9a,17,53),(0x50c4f6fee3daddaca6,17,60),(0x23f1b622a9909a220c0,18,35),(0x46f238af64eb56a55e2,18,48),(0x2319050ada40776c3da,18,53),(0x7f2f7e65c96236b17c,19,59),(0x9ca4992b6ddf8f2bb0,22,35),(0x58cd31503c9f69c9da,22,48),(0x3345b5dcd1e8a289770,22,53),(0x18cc7f5c5aa799bbee8,23,35),(0x176f85620e0653d1c88,23,53),(0x3b457c419ea7318f97a,24,48),(0x75d0e05973c0beaae6,24,49),(0xd25e13079dad4fb2a8,25,25),(0x6860bd6c36ef5555f8,25,29),(0x20ab6d1135641d2d8f0,25,31),(0x2ffc8a744ed769c76e,25,43),(0x208b0c1aafa0aa463d0,25,45),(0x3668153f1084bd37ace,25,55),(0x5e4dc5d7e6222c83ee,25,60),(0x159f2868355c36da5c2,26,48),(0x91c37060fbc4413e6c,26,60),(0xc173bcf67a1337d018,29,29),(0x2e538534497a927a8a,29,44),(0x22b23bd87f175a74430,29,45),(0x1071b244c9cc821c70a,29,57),(0xf0f3123db1e34858d6,29,59),(0x2f7e5881deb953f274c,30,49),(0x154fee3075013866e86,30,56),(0x15b70d2e4a617429d6a,30,58),(0x1d642aa7238c3a9b0d6,31,57),(0x9b3cacd1babfd5ecee,32,45),(0xaa7d3a24eb7f961a26,32,49),(0x12f4f09b14fbc9deb58,32,60),(0xa3f051f596351e9c48,33,53),(0x118a1b9eb1f62ef644c,33,57),(0xb7fe16a79231c86af8,35,42),(0x1223ec8c3c460b1f7ca,35,60),(0x36cd4688e1e76f5a120,36,52),(0x2c1106a831f53d56c2,36,59),(0x8f0642bb4d7362b41,38,56),(0x240169501544608159,38,60),(0x1a38029320d7b8deb2,40,53),(0x1d75941c7305f8f4a0,40,56),(0x5b9efc8be32919be6b,41,56),(0x18b333a5cfdeaaf5a5,41,58),(0x290393f768e8037016,42,52),(0x22369d8122c5e8e74f,42,59),(0xdfb1b2b682b82bb296,43,47),(0x857b7ba8fb67f2740e,43,52),(0x51d8289d20026d2c42,43,53),(0x3f953769c028f91d94,43,55),(0x8ea5ee6c7fb176c3d7,43,57),(0x1d26d1d80b3d69d6007,44,45),(0x23b3b498bb7c09fe0b4,44,58),(0x4e77187c2711522ae47,45,55),(0x9d9922612f4f9ce3f23,46,60),(0x1707d083edd46d6705a,47,58),(0xac427cfcd30f8395dc,48,60),(0x2c3e4bca93c9dd149f9,49,50),(0xbe1563c177aefbd165d,49,57),(0x5d2fcf2815328e7b7eb,49,59),(0x4b96d67f080d184bbc1,50,60),(0xe709ba49fcc6e7fad7,52,55),(0xcf45be46719a3ce2d8,52,60),(0x7ec2c5febd026000db8,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3591 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3591

namespace W113Vega13.C08.N3592
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3592
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3592.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,91867,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1360135012f06013202]⟩,⟨2,46824,0x10110201100,[.raw 2 0x3dd7f5f 25 0x1370205350530052f052d1423021902130212040e14011415]⟩,⟨2,0x28ffb,0x20110101100,[.raw 2 0x3fd775f 8 0x13702012e020c04]⟩,⟨2,78368,0x110101201100,[.raw 2 0x35ddf5f 26 0x13b0138013106019636019635062b01290a1a78193c1002c50f]⟩,⟨2,0x38b25,0x1000100121100,[.raw 2 0x1fdf75f 31 0x13002193c14391938142e192c032b01260c1e021d0a1b021a0819200d7d1b]⟩,⟨2,66372,0x10210101100,[.raw 2 0x3df775f 10 0x13702012d020c020106]⟩,⟨2,1893,0x1001100110200,[.raw 2 0x1f5f5ff 14 0x13b013601350601380132013006]⟩,⟨2,21309,0x1020100110100,[.raw 2 0x1fdf5df 12 0x13b01370135020c08013802]⟩,⟨2,48917,0x1101001210011,[.raw 2 0x177ddf5 25 0x5350530052f052d1423021902130212040e14011415013702]⟩,⟨2,35898,0x210011000111,[.raw 2 0x3df5fd5 10 0x1320201360135012f06]⟩,⟨2,51607,0x110011001211,[.raw 2 0x35f5f75 14 0x1380132013006013b0136013506]⟩,⟨2,49728,0x1010210100110,[.raw 2 0x1df77d7 12 0x13302240401380130012d06]⟩,⟨2,9634,0x1012010100110,[.raw 2 0x1df77d7 10 0x1330201380130012d06]⟩,⟨2,5080,0x1012010101110,[.raw 2 0x1df7757 10 0x1380133013006012d02]⟩,⟨2,28881,0x102101011001,[.raw 2 0x37ddd7d 10 0x1380130012d06013302]⟩,⟨2,63461,0x1201001110001,[.raw 2 0x1f7d5fd 10 0x12d0223020c06013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3592.length) := [(2135,0,0),(3008,0,1),(2953,0,2),(2776,0,3),(3973,0,4),(3017,0,5),(2785,0,6),(2875,0,7),(2827,0,8),(2362,0,9),(2488,0,10),(2817,0,11),(2603,0,12),(1447,1,1),(3171,1,2),(3182,1,3),(2063,1,4),(4497,1,5),(2915,1,6),(3877,1,7),(2909,1,8),(3028,1,9),(2656,1,10),(3029,1,11),(2131,1,12),(97435,1,47),(0x78b5d,1,49),(0x50293,1,58),(1456,2,2),(3155,2,3),(2740,2,4),(3192,2,5),(3152,2,6),(3080,2,7),(3620,2,8),(3565,2,9),(2871,2,10),(3090,2,11),(2660,2,12),(1555,3,3),(2783,3,4),(3183,3,5),(3173,3,6),(3155,3,7),(3147,3,8),(3142,3,9),(3146,3,10),(3135,3,11),(3195,3,12),(0x77b23,3,39),(9991,3,43),(1964,4,4),(3310,4,5),(2554,4,6),(3218,4,7),(2198,4,8),(2955,4,9),(3127,4,10),(2534,4,11),(2682,4,12),(896,5,5),(3716,5,6),(2150,5,7),(4330,5,8),(2899,5,9),(2711,5,10),(3680,5,11),(3712,5,12),(1463,6,6),(3420,6,7),(3088,6,8),(3303,6,9),(2951,6,10),(2952,6,11),(2742,6,12),(0x130494,6,49),(1185,7,7),(4158,7,8),(3377,7,9),(2861,7,10),(3366,7,11),(3344,7,12),(798,8,8),(1789,8,9),(3357,8,10),(3278,8,11),(3354,8,12),(1108,9,9),(4076,9,10),(3363,9,11),(4447,9,12),(1766,10,10),(2855,10,11),(3253,10,12),(0x22695c,10,56),(1488,11,11),(2634,11,12),(1211,12,12),(14828,12,43),(0x6bd97,12,45),(0x25327c,12,60),(0x18d4e,13,56),(0x9d7a6,15,48),(52433,15,56),(0x7951d,16,48),(0x7bc93,16,56),(0x5c107,19,48),(0x342c7,20,48),(0x324e8,22,45),(0x12c972,22,48),(0x3205f,22,53),(0x3c514,22,56),(10754,22,60),(58823,23,48),(0x27ed3,25,25),(78446,25,35),(59150,25,49),(0x8c090,25,53),(0x34936,25,54),(0x2603d,31,56),(63538,31,58),(0x1d8e0,33,48),(0x8207a,35,36),(0x10970c,35,47),(0xf7e9a,35,53),(0x3f086d,35,54),(14007,35,58),(42412,36,43),(0x12aa32,36,52),(0x22c85b,36,60),(0x444e6,39,56),(23700,40,45),(55702,40,48),(49211,40,56),(20755,41,48),(27291,41,56),(386,43,43),(46274,43,45),(25651,43,47),(38130,43,52),(30796,43,54),(13738,43,55),(48338,43,57),(0x1b492,44,49),(0x2c667,45,45),(0x24d444,45,49),(0x2fc15,45,55),(0x209c8b,45,58),(38155,47,49),(0xed010,48,58),(0x169ea0,49,57),(24491,49,58),(0xe86c7,49,59),(0x5577b,50,56),(0x6a2d4,50,58),(0x32398,52,53),(0x71e7f,53,53),(24615,53,54),(0x57d28,53,60),(0xe22f0,54,60),(0x14bc3e,55,60),(0x372b2,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(762,![21,35,9,0,-17,23,7,5,18,-32,-40,12,-24]),(50385,![3,-1,4,0,-3,-1,-2,-2,-2,4,-3,2,4]),(724,![2,-17,-15,0,-4,14,-11,-1,26,40,-13,-14,-34]),(1112,![2,25,-4,0,17,-40,10,-29,36,11,-7,7,10])]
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
theorem conclusion : AffineWireTree.Solves t3592 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3592

namespace W113Vega13.C08.N3593
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3593
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3593.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1b700,0x1101001210011,[.raw 2 0x177ddf5 33 0x143b143a14352330282f232d012b01a02308191a130211200e500101911b013702]⟩,⟨2,0x1f532,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1360135012f06013202]⟩,⟨2,0x3dbf4,0x1000100121100,[.raw 2 0x1fdf75f 23 0x13002193b1939322e022b02260a1e0a1b14190a0d6413]⟩,⟨2,82309,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013602]⟩,⟨2,78342,0x20110101100,[.raw 2 0x3fd775f 8 0x13702012e020c04]⟩,⟨2,0x2532f,0x210010001111,[.raw 2 0x3df7f55 14 0x13b01320130060133012f012d06]⟩,⟨2,41640,0x210011000111,[.raw 2 0x3df5fd5 10 0x1320201360135012f06]⟩,⟨2,45030,0x110100201100,[.raw 2 0x35dff5f 23 0x1310201290521051e0a1a2019051705150511050d6913]⟩,⟨2,19388,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013702]⟩,⟨2,9572,0x1201001110001,[.raw 2 0x1f7d5fd 10 0x12d0223020c06013902]⟩,⟨2,77745,0x1012010101110,[.raw 2 0x1df7757 10 0x1380133013006012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3593.length) := [(4047,0,0),(7999,0,1),(7817,0,2),(7918,0,3),(8190,0,4),(7511,0,5),(7902,0,6),(8200,0,7),(8337,0,8),(7676,0,9),(8071,0,10),(7375,0,11),(7603,0,12),(3793,1,1),(8066,1,2),(8303,1,3),(8543,1,4),(6914,1,5),(8267,1,6),(8395,1,7),(8062,1,8),(7973,1,9),(8846,1,10),(6702,1,11),(8178,1,12),(0x17cf80,1,36),(4107,2,2),(8180,2,3),(7698,2,4),(8063,2,5),(8174,2,6),(7913,2,7),(7384,2,8),(7842,2,9),(7894,2,10),(8129,2,11),(8334,2,12),(4137,3,3),(7827,3,4),(7806,3,5),(8259,3,6),(8192,3,7),(7762,3,8),(7495,3,9),(7924,3,10),(7779,3,11),(8103,3,12),(0x9c9a5,3,25),(0x27b763,3,47),(0x3fb6f8,3,48),(0x5dca8,3,51),(0x4bc3cd,3,55),(0x67444,3,59),(4002,4,4),(7707,4,5),(7806,4,6),(8354,4,7),(8720,4,8),(7106,4,9),(7596,4,10),(7584,4,11),(7143,4,12),(4077,5,5),(7815,5,6),(7203,5,7),(6953,5,8),(9165,5,9),(8367,5,10),(8437,5,11),(8685,5,12),(4125,6,6),(8194,6,7),(7788,6,8),(7442,6,9),(7900,6,10),(7780,6,11),(8105,6,12),(0xe962d,6,47),(0x105643,6,57),(4330,7,7),(8633,7,8),(7124,7,9),(8123,7,10),(6925,7,11),(7567,7,12),(4621,8,8),(7468,8,9),(8272,8,10),(6585,8,11),(7107,8,12),(4033,9,9),(6922,9,10),(9490,9,11),(7791,9,12),(0x20393,9,25),(3521,10,10),(8317,10,11),(7406,10,12),(4367,11,11),(8992,11,12),(4164,12,12),(0x899ae3,12,35),(0x1b2e2,12,43),(0xa887a,12,48),(0xe7e9d,13,48),(44889,13,52),(0xaf7a7,13,56),(0xb5176,13,59),(0x3b960,14,58),(8639,16,48),(81247,17,58),(0x60fb9,19,58),(0x23338,21,44),(53383,21,47),(0x407c8,21,53),(1381,22,25),(0x409d8,23,35),(0x5f37f,24,48),(0x370b5,25,25),(5510,25,26),(0x20aa1,25,35),(0x2010f,25,45),(0x3d2f7,25,46),(0x4da4e,25,52),(0xac5ac,25,53),(0xc9efd,25,55),(0x4f2aa,25,56),(21591,29,58),(0x170cc5,35,45),(0x362ffe,35,48),(0x13740e,35,52),(0x72e3a,35,54),(0xfe499,35,56),(0x86143,35,59),(70267,36,43),(0x25a941,36,50),(0x1820f3,36,53),(0x4da62,37,58),(3519,38,48),(4288,38,59),(0x3b6a9,39,47),(88352,43,45),(46600,43,47),(3397,43,54),(36447,43,57),(0x10bd6e,44,49),(38856,44,55),(0x128f58,45,47),(0x97e0b,45,55),(0xb2682,45,58),(0x1fede,46,47),(0x7ee7a,46,59),(0xa463c,47,48),(0x6baa8,47,50),(0x219ad3,48,51),(0x5c4cf,48,59),(0x12a11f,49,53),(0x712c3,49,57),(0x361b0,51,52),(0x3e884,52,53),(7719,52,55),(0x96c58,52,57),(0x665f0,53,56),(18836,53,59),(0x1ae438,55,55),(61103,55,56),(0x28cb7,55,59),(0x7b354,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(643,![4,35,-2,-4,-19,27,-4,1,10,-34,-40,29,-20]),(26,![14,18,-7,5,20,-29,5,29,37,-30,7,-40,-23]),(460,![6,-26,-37,-40,13,8,-40,-20,37,29,-8,4,-36])]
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
theorem conclusion : AffineWireTree.Solves t3593 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3593

namespace W113Vega13.C08.N3594
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3594
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3594.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,24500,0x1201101111000,[.raw 2 0x1f5d57f 10 0x12c020c04013a020104]⟩,⟨2,42283,0x1201101110000,[.raw 2 0x1f5d5ff 16 0x133012f012d06013a01380130020108]⟩,⟨2,77872,0x1101001210011,[.raw 2 0x177ddf5 25 0x5350530052f052d1423021902130212040e14011415013702]⟩,⟨2,44153,0x1000100111200,[.raw 2 0x1fdf57f 15 0x13002013801330132012d0202020b]⟩,⟨2,0x2a122,0x1000100121100,[.raw 2 0x1fdf75f 25 0x13002193919381935192e022b02260a1e0a1b14190a0d6415]⟩,⟨2,14441,0x1000100211100,[.raw 2 0x1fdfd5f 30 0x13002323a6438323519333231192c042a012932231e1e141c3c1901e119]⟩,⟨2,3418,0x1002100110100,[.raw 2 0x1fdf5df 10 0x1330130012d06013802]⟩,⟨2,21049,0x1000101111200,[.raw 2 0x1fdd57f 12 0x13002060401360135013206]⟩,⟨2,0x1d5e4,0x20110101100,[.raw 2 0x3fd775f 8 0x13702012e020c04]⟩,⟨2,0x19e4b,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013602]⟩,⟨2,0x2b9fe,0x210010000111,[.raw 2 0x3df7fd5 10 0x13a020104012c020c04]⟩,⟨2,22227,0x100101210001,[.raw 2 0x37dddfd 32 0x643202c5317d2f01e12d062b012a01c8240a1e01821902de1301380133013006]⟩,⟨2,11823,0x100101211001,[.raw 2 0x37ddd7d 25 0xf3828310f30142f0f2d052c012b0a1f101902122d15013302]⟩,⟨2,5006,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013702]⟩,⟨2,70648,0x1012010100110,[.raw 2 0x1df77d7 10 0x1330201380130012d06]⟩,⟨2,13350,0x1012010101110,[.raw 2 0x1df7757 10 0x1380133013006012d02]⟩,⟨2,71872,0x1201001110001,[.raw 2 0x1f7d5fd 10 0x12d0223020c06013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3594.length) := [(1495,0,0),(2623,0,1),(3146,0,2),(2860,0,3),(3034,0,4),(2269,0,5),(2843,0,6),(2975,0,7),(2394,0,8),(2760,0,9),(3325,0,10),(2712,0,11),(3320,0,12),(1957,1,1),(2417,1,2),(2831,1,3),(2703,1,4),(3216,1,5),(0x654390,1,6),(2630,1,7),(3581,1,8),(2419,1,9),(2906,1,10),(2841,1,11),(2695,1,12),(0xc5a89,1,47),(1974,2,2),(2818,2,3),(3185,2,4),(1839,2,5),(2772,2,6),(3363,2,7),(1611,2,8),(2078,2,9),(3490,2,10),(2409,2,11),(3765,2,12),(1411,3,3),(2873,3,4),(2853,3,5),(2836,3,6),(2843,3,7),(2791,3,8),(2848,3,9),(2792,3,10),(2789,3,11),(2839,3,12),(4511,3,40),(0x231b08,3,47),(1402,4,4),(2439,4,5),(2811,4,6),(3057,4,7),(2481,4,8),(2628,4,9),(2976,4,10),(2933,4,11),(2988,4,12),(1893,5,5),(2934,5,6),(2368,5,7),(4029,5,8),(3649,5,9),(2590,5,10),(2955,5,11),(2184,5,12),(1502,6,6),(2908,6,7),(2826,6,8),(2855,6,9),(2847,6,10),(2886,6,11),(2891,6,12),(0x2ce94a,6,45),(0x249ef7,6,54),(1605,7,7),(2139,7,8),(2411,7,9),(3228,7,10),(2559,7,11),(3453,7,12),(0x6b679,7,56),(2154,8,8),(3564,8,9),(2139,8,10),(3164,8,11),(1820,8,12),(1879,9,9),(1901,9,10),(3388,9,11),(1822,9,12),(1212,10,10),(2935,10,11),(2786,10,12),(1388,11,11),(2825,11,12),(1628,12,12),(0x73c743,12,35),(0x6a066,12,46),(0x25862,12,53),(0x4444a,13,56),(9450,16,48),(4535,18,25),(0x9bcbb,18,48),(0x552a0,18,53),(11361,18,56),(0x61ce1,20,48),(0x20f68,21,48),(0x307f0,21,53),(60997,22,25),(45,22,44),(0x21edd,22,47),(11720,22,53),(21030,23,48),(82987,23,53),(79754,24,25),(73191,25,28),(13775,25,40),(15602,25,43),(0x89097,25,44),(0x40810,25,45),(7404,25,51),(0x20c6f,25,55),(0x4db4d,25,58),(0x2cadf,29,45),(0x42928,29,56),(1490,31,43),(0x21401,31,56),(0x260e0,32,48),(0x3d431,33,56),(0xeb0d3,35,54),(20978,36,43),(0x9172f,36,45),(0x1bbd4d,36,46),(0x13d258,36,48),(83330,36,52),(0x2ac5b,36,53),(75623,38,48),(26795,40,56),(2376,43,45),(35767,43,47),(6222,43,56),(22095,43,57),(19255,43,58),(0x1604c3,44,49),(61568,45,46),(0x13fc04,45,47),(0xc1c43,45,49),(0x3b97b,45,55),(3765,46,54),(0xb743e,47,50),(0x90396,47,58),(0x42503,49,57),(36929,52,58),(0x6b7bc,53,55),(0x12263c,55,55),(0x5b7f3,55,57),(0xaa4b8,55,58),(0x7583c,57,58),(0x21380,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(144,![13,29,1,0,-8,20,1,3,10,-38,-40,22,-33]),(2260,![5,35,8,0,-2,1,1,8,1,-40,-4,1,-1]),(323,![10,-21,31,0,11,-33,0,17,-40,-14,21,-12,31]),(1042,![34,10,-17,0,30,-36,-40,-26,3,3,-17,17,3])]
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
theorem conclusion : AffineWireTree.Solves t3594 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3594

namespace W113Vega13.C08.N3595
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3595
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3595.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x47b2f2f7a0ed376178,0x1000100121100,[.raw 2 0x1fdf75f 25 0x13002193819351932012b01260a1e0a1d0a190a180a0d4b15]⟩,⟨2,0x1662c30a34f5557164,0x1001100111002,[.raw 2 0x1f5f57f 16 0x139013801360135013002240c013202]⟩,⟨2,0x3410b07ad6abee7d20,0x1000100211100,[.raw 2 0x1fdfd5f 37 0x1300204a63801e13704a63564344b3101e12c052b242a092805bc2301b41e01fa190aad19]⟩,⟨2,0xb5a5cf7035ef49848,0x1002100110100,[.raw 2 0x1fdf5df 10 0x1330130012d06013802]⟩,⟨2,0x36fac6d52a9deb140,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x406f9bfcee733ef882,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013702]⟩,⟨2,0x275d308fc1e91ae888,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020137020c04]⟩,⟨2,0x45f85aceed12c95ea8,0x20110101100,[.raw 2 0x3fd775f 8 0x13702012e020c04]⟩,⟨2,0x5de0cf3595bfe3ea,0x210011000111,[.raw 2 0x3df5fd5 10 0x1320201360135012f06]⟩,⟨2,0x3a067f960d9240d2e,0x110011000211,[.raw 2 0x35f5ff5 8 0x132020130020904]⟩,⟨2,0x1b72acc7874fa523d8,0x110011001211,[.raw 2 0x35f5f75 14 0x138013201300601330130012d06]⟩,⟨2,0x27abcafaec295e7f8a,0x110011000112,[.raw 2 0x35f5fd7 16 0x132020139013801360135013002240c]⟩,⟨2,0x1a30a5b3aa82da5f82,0x110011000102,[.raw 2 0x35f5fdf 18 0x1340201390138013601350130022402010e]⟩,⟨2,0x31569706f20eeb8ed0,0x1001001210001,[.raw 2 0x1f7ddfd 31 0x13902053823362d350531052c022b05270a22281e041b021a04181a10781b]⟩,⟨2,0x2db350a362e0b6a816,0x1001001110002,[.raw 2 0x1f7d5ff 24 0x1390241364b35032b3e1f021b0418021602122010019b13]⟩,⟨2,0xf4c6b04efe289d822,0x1001001111002,[.raw 2 0x1f7d57f 16 0x1390138013006013601350132022408]⟩,⟨2,0x10471c3a36fb3b12ac,0x1001010210011,[.raw 2 0x1f77df5 24 0x19636019635062b01290a1a78193c1002c50f0131020604]⟩,⟨2,0x1b57b853cbd479a072,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013602]⟩,⟨2,0x131150f2ab550338b8,0x110110001112,[.raw 2 0x35d7f57 24 0x41364b35032b3e1f021b0418021602122010019b13013902]⟩,⟨2,0x1ac64c9b9b50ce2c10,0x102101010001,[.raw 2 0x37dddfd 10 0x12d0201380133013006]⟩,⟨2,0x139954a91a6dbe11e0,0x110110201110,[.raw 2 0x35d7f57 31 0x53823362d350531052c022b05270a22281e041b021a04181a10781b013902]⟩,⟨2,0x154b4e314900f2e184,0x110100201100,[.raw 2 0x35dff5f 26 0x13102012901260a210a1e141a40190a170a150a130a0d01d215]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3595.length) := [(0x91c9c63548dad0c4b8,1,17),(0x1434ecb0ec816f88dc4,1,29),(0x4bfa112b2b3fe59d8,1,42),(0xb5ef74b84b2a9c2348,3,13),(0x12155f4e533e527ad4c,3,18),(0x177aeaf37b238e369c,3,38),(0xba4b1cb35d5746970,3,40),(0x67565237421754f0ec,6,29),(0x3bd602d851e029a850,12,13),(0x3e91e1ca7412674898,12,43),(0x2f7d2f32cb0bc180e2,13,47),(0x1023dc616954995a302,13,53),(0x154e20621e0f3f06d22,13,56),(0x807aa535269a8f96dc,14,14),(0xeefaa8a902d6957c8,14,33),(0x12d396662643b1ab56,14,47),(0x2092660f736d5bde058,14,48),(0xd27e4ff5abea14276a,14,53),(0x557da641f31f56a57c,16,35),(0x2e08ac106e091c55b0,16,47),(0x11580025e4fe553c43e,16,48),(0xcdfd23f040e760ad9e,16,53),(0x10bc01d931cd8e89e1a,17,48),(0x1b7e59705da3a71e12,18,48),(0xb44224963375dc574e,18,53),(0x18bddfe321f63cdf28,19,53),(0x18978001739d75988c,20,44),(0x6aec998f1c2d08dda,20,51),(0x3b202b4067e49ba916,20,53),(0x924dead2a81ca07c6c,21,56),(0x724d2d66ced26370,22,47),(0x5e6c5769a40dd12f76,23,53),(0xa59648e80fbff08eda,23,56),(0x4b4bb9f50072e86d64,24,53),(0x36dc02846e03dbe984,24,57),(0x2c80350f1f2a26778c,25,25),(0x21ce9e5e9ca4454664,25,45),(0xb6ed7d2733263f0ff0,25,54),(0x2a7783413537364390,25,55),(0xe456d03a40b11ee1fe,25,57),(0x5dafc4cfbffbc107c0,26,48),(0x62878dadc441e490,29,29),(0x1093d11a1e0674f80c,29,44),(0xdde11c1bb815ed273a,29,45),(0x4a89f9f899ff2bfc86,29,57),(0x5034f7a4d243e1e56,30,45),(0xe6280704ca9a763e12,30,49),(0x10194d9174e828cbb82,32,45),(0x16883a70e31d0ce712,32,47),(0x12f3bc5a21f4cbf1c8,32,54),(0x23d49a925e3acca0ac,33,45),(0x828dbde0e08ec2d396,33,56),(0x6c4cd7883ba7004636,35,47),(0xacab5935f2e0b7b52,38,57),(0x1e890b72c83a7a7f71,40,48),(0x6470811e52672d877,40,57),(0xb71ea581c641b7e6,43,43),(0xd1847c197bb75baa3,43,47),(0x42d0398cd5800e3ec,43,52),(0x124732e473b3c0e26,43,53),(0x9c29d5ad88bc63cf,43,56),(0x2242936c7fd07a14d,43,57),(0x48b9cb62d6f220c273,44,54),(0xa6bccbd4cce6ca09ce,44,57),(0x6eb8ebebabe350ed60,45,45),(0x610bd9e648ba065e1b,47,56),(0x14845b26059564cae9a,48,53),(0x55c37b185fd4653782,48,56),(0x1bd6542012dc6add58,52,52),(0x10dd95aa42f366accbd,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3595 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3595

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve3595 : AffineWireTree.Solves t3595 goal := N3595.conclusion
theorem solve3594 : AffineWireTree.Solves t3594 goal := N3594.conclusion
theorem solve3593 : AffineWireTree.Solves t3593 goal := N3593.conclusion
theorem solve3592 : AffineWireTree.Solves t3592 goal := N3592.conclusion
theorem solve3591 : AffineWireTree.Solves t3591 goal := N3591.conclusion
theorem solve3590 : AffineWireTree.Solves t3590 goal := AffineWireTree.combine t3590 l3590 goal solve3591 solve3592
theorem solve3589 : AffineWireTree.Solves t3589 goal := AffineWireTree.combine t3589 l3589 goal solve3590 solve3593
theorem solve3588 : AffineWireTree.Solves t3588 goal := AffineWireTree.combine t3588 l3588 goal solve3589 solve3594
theorem solve3587 : AffineWireTree.Solves t3587 goal := AffineWireTree.combine t3587 l3587 goal solve3588 solve3595
theorem solve3586 : AffineWireTree.Solves t3586 goal := N3586.conclusion
theorem solve3585 : AffineWireTree.Solves t3585 goal := N3585.conclusion
theorem solve3584 : AffineWireTree.Solves t3584 goal := AffineWireTree.combine t3584 l3584 goal solve3585 solve3586
theorem solve3583 : AffineWireTree.Solves t3583 goal := AffineWireTree.combine t3583 l3583 goal solve3584 solve3587
theorem solve3582 : AffineWireTree.Solves t3582 goal := N3582.conclusion
theorem solve3581 : AffineWireTree.Solves t3581 goal := N3581.conclusion
theorem solve3580 : AffineWireTree.Solves t3580 goal := AffineWireTree.combine t3580 l3580 goal solve3581 solve3582
theorem solve3579 : AffineWireTree.Solves t3579 goal := AffineWireTree.combine t3579 l3579 goal solve3580 solve3583
theorem solve3578 : AffineWireTree.Solves t3578 goal := N3578.conclusion
theorem solve3577 : AffineWireTree.Solves t3577 goal := N3577.conclusion
theorem solve3576 : AffineWireTree.Solves t3576 goal := AffineWireTree.combine t3576 l3576 goal solve3577 solve3578
theorem solve3575 : AffineWireTree.Solves t3575 goal := AffineWireTree.combine t3575 l3575 goal solve3576 solve3579
theorem solve3574 : AffineWireTree.Solves t3574 goal := N3574.conclusion
theorem solve3573 : AffineWireTree.Solves t3573 goal := N3573.conclusion
theorem solve3572 : AffineWireTree.Solves t3572 goal := N3572.conclusion
theorem solve3571 : AffineWireTree.Solves t3571 goal := N3571.conclusion
theorem solve3570 : AffineWireTree.Solves t3570 goal := N3570.conclusion
theorem solve3569 : AffineWireTree.Solves t3569 goal := AffineWireTree.combine t3569 l3569 goal solve3570 solve3571
theorem solve3568 : AffineWireTree.Solves t3568 goal := N3568.conclusion
theorem solve3567 : AffineWireTree.Solves t3567 goal := N3567.conclusion
theorem solve3566 : AffineWireTree.Solves t3566 goal := AffineWireTree.combine t3566 l3566 goal solve3567 solve3568
theorem solve3565 : AffineWireTree.Solves t3565 goal := AffineWireTree.combine t3565 l3565 goal solve3566 solve3569
theorem solve3564 : AffineWireTree.Solves t3564 goal := AffineWireTree.combine t3564 l3564 goal solve3565 solve3572
theorem solve3563 : AffineWireTree.Solves t3563 goal := N3563.conclusion
theorem solve3562 : AffineWireTree.Solves t3562 goal := N3562.conclusion
theorem solve3561 : AffineWireTree.Solves t3561 goal := N3561.conclusion
theorem solve3560 : AffineWireTree.Solves t3560 goal := N3560.conclusion
theorem solve3559 : AffineWireTree.Solves t3559 goal := AffineWireTree.combine t3559 l3559 goal solve3560 solve3561
theorem solve3558 : AffineWireTree.Solves t3558 goal := AffineWireTree.combine t3558 l3558 goal solve3559 solve3562
theorem solve3557 : AffineWireTree.Solves t3557 goal := AffineWireTree.combine t3557 l3557 goal solve3558 solve3563
theorem solve3556 : AffineWireTree.Solves t3556 goal := AffineWireTree.combine t3556 l3556 goal solve3557 solve3564
theorem solve3555 : AffineWireTree.Solves t3555 goal := AffineWireTree.combine t3555 l3555 goal solve3556 solve3573
theorem solve3554 : AffineWireTree.Solves t3554 goal := N3554.conclusion
theorem solve3553 : AffineWireTree.Solves t3553 goal := AffineWireTree.combine t3553 l3553 goal solve3554 solve3555
theorem solve3552 : AffineWireTree.Solves t3552 goal := N3552.conclusion
theorem solve3551 : AffineWireTree.Solves t3551 goal := AffineWireTree.combine t3551 l3551 goal solve3552 solve3553
theorem solve3550 : AffineWireTree.Solves t3550 goal := AffineWireTree.combine t3550 l3550 goal solve3551 solve3574
theorem solve3549 : AffineWireTree.Solves t3549 goal := N3549.conclusion
theorem solve3548 : AffineWireTree.Solves t3548 goal := N3548.conclusion
theorem solve3547 : AffineWireTree.Solves t3547 goal := AffineWireTree.combine t3547 l3547 goal solve3548 solve3549
theorem solve3546 : AffineWireTree.Solves t3546 goal := N3546.conclusion
theorem solve3545 : AffineWireTree.Solves t3545 goal := AffineWireTree.combine t3545 l3545 goal solve3546 solve3547
theorem solve3544 : AffineWireTree.Solves t3544 goal := N3544.conclusion
theorem solve3543 : AffineWireTree.Solves t3543 goal := AffineWireTree.combine t3543 l3543 goal solve3544 solve3545
theorem solve3542 : AffineWireTree.Solves t3542 goal := N3542.conclusion
theorem solve3541 : AffineWireTree.Solves t3541 goal := AffineWireTree.combine t3541 l3541 goal solve3542 solve3543
theorem solve3540 : AffineWireTree.Solves t3540 goal := AffineWireTree.combine t3540 l3540 goal solve3541 solve3550
theorem solve3539 : AffineWireTree.Solves t3539 goal := N3539.conclusion
theorem solve3538 : AffineWireTree.Solves t3538 goal := N3538.conclusion
theorem solve3537 : AffineWireTree.Solves t3537 goal := N3537.conclusion
theorem solve3536 : AffineWireTree.Solves t3536 goal := AffineWireTree.combine t3536 l3536 goal solve3537 solve3538
theorem solve3535 : AffineWireTree.Solves t3535 goal := AffineWireTree.combine t3535 l3535 goal solve3536 solve3539
theorem solve3534 : AffineWireTree.Solves t3534 goal := N3534.conclusion
theorem solve3533 : AffineWireTree.Solves t3533 goal := N3533.conclusion
theorem solve3532 : AffineWireTree.Solves t3532 goal := AffineWireTree.combine t3532 l3532 goal solve3533 solve3534
theorem solve3531 : AffineWireTree.Solves t3531 goal := AffineWireTree.combine t3531 l3531 goal solve3532 solve3535
theorem solve3530 : AffineWireTree.Solves t3530 goal := N3530.conclusion
theorem solve3529 : AffineWireTree.Solves t3529 goal := N3529.conclusion
theorem solve3528 : AffineWireTree.Solves t3528 goal := N3528.conclusion
theorem solve3527 : AffineWireTree.Solves t3527 goal := AffineWireTree.combine t3527 l3527 goal solve3528 solve3529
theorem solve3526 : AffineWireTree.Solves t3526 goal := N3526.conclusion
theorem solve3525 : AffineWireTree.Solves t3525 goal := AffineWireTree.combine t3525 l3525 goal solve3526 solve3527
theorem solve3524 : AffineWireTree.Solves t3524 goal := AffineWireTree.combine t3524 l3524 goal solve3525 solve3530
theorem solve3523 : AffineWireTree.Solves t3523 goal := N3523.conclusion
theorem solve3522 : AffineWireTree.Solves t3522 goal := AffineWireTree.combine t3522 l3522 goal solve3523 solve3524
theorem solve3521 : AffineWireTree.Solves t3521 goal := AffineWireTree.combine t3521 l3521 goal solve3522 solve3531
theorem solve3520 : AffineWireTree.Solves t3520 goal := N3520.conclusion
theorem solve3519 : AffineWireTree.Solves t3519 goal := N3519.conclusion
theorem solve3518 : AffineWireTree.Solves t3518 goal := AffineWireTree.combine t3518 l3518 goal solve3519 solve3520
theorem solve3517 : AffineWireTree.Solves t3517 goal := N3517.conclusion
theorem solve3516 : AffineWireTree.Solves t3516 goal := AffineWireTree.combine t3516 l3516 goal solve3517 solve3518
theorem solve3515 : AffineWireTree.Solves t3515 goal := AffineWireTree.combine t3515 l3515 goal solve3516 solve3521
theorem solve3514 : AffineWireTree.Solves t3514 goal := AffineWireTree.combine t3514 l3514 goal solve3515 solve3540
theorem solve3513 : AffineWireTree.Solves t3513 goal := AffineWireTree.combine t3513 l3513 goal solve3514 solve3575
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
    have v3513 : Valid t3513 x := by
      refine push_valid 38 t3457 ⟨negLinear l3457, true⟩ x v3457 ?_
      change 0 < evalLinear (negLinear l3457) x
      rw [evalLinear_neg, e3457]
      exact neg_pos.mpr (hneg 4922 (by decide))
    exact solve3513 x (fun j => hw.nonneg _) (weights_mass w hw) v3513
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := W113Vega13.PhysicalCase.solution
