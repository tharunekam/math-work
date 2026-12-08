import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
def t3090 := AffineClosure.positive t3089 l3089
def l3090 : Linear 13 := ![1,-1,1,1,1,-1,-1,-1,1,-1,1,1,-1]
def t4450 := AffineClosure.negative t3090 l3090
def l4450 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t5302 := AffineClosure.negative t4450 l4450
def l5302 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t5500 := AffineClosure.negative t5302 l5302
def l5500 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,1]
def t5700 := AffineClosure.negative t5500 l5500
def l5700 : Linear 13 := ![-1,1,-1,-1,1,-1,1,1,-1,1,1,-1,1]
def t5701 := AffineClosure.positive t5700 l5700
def l5701 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5702 := AffineClosure.positive t5701 l5701
def l5702 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t5703 := AffineClosure.positive t5702 l5702
def l5703 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1]
def t5704 := AffineClosure.positive t5703 l5703
def l5704 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5705 := AffineClosure.positive t5704 l5704
def l5705 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t5706 := AffineClosure.positive t5705 l5705
def l5706 : Linear 13 := ![1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t5707 := AffineClosure.positive t5706 l5706
def l5707 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t5708 := AffineClosure.positive t5707 l5707
def t5709 := AffineClosure.negative t5707 l5707
def t5710 := AffineClosure.negative t5706 l5706
def l5710 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t5711 := AffineClosure.positive t5710 l5710
def t5712 := AffineClosure.negative t5710 l5710
def t5713 := AffineClosure.negative t5705 l5705
def l5713 : Linear 13 := ![1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t5714 := AffineClosure.positive t5713 l5713
def l5714 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t5715 := AffineClosure.positive t5714 l5714
def t5716 := AffineClosure.negative t5714 l5714
def t5717 := AffineClosure.negative t5713 l5713
def l5717 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t5718 := AffineClosure.positive t5717 l5717
def l5718 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t5719 := AffineClosure.positive t5718 l5718
def t5720 := AffineClosure.negative t5718 l5718
def t5721 := AffineClosure.negative t5717 l5717
def t5722 := AffineClosure.negative t5704 l5704
def l5722 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t5723 := AffineClosure.positive t5722 l5722
def l5723 : Linear 13 := ![1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t5724 := AffineClosure.positive t5723 l5723
def l5724 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t5725 := AffineClosure.positive t5724 l5724
def t5726 := AffineClosure.negative t5724 l5724
def t5727 := AffineClosure.negative t5723 l5723
def l5727 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t5728 := AffineClosure.positive t5727 l5727
def l5728 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t5729 := AffineClosure.positive t5728 l5728
def t5730 := AffineClosure.negative t5728 l5728
def t5731 := AffineClosure.negative t5727 l5727
def l5731 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t5732 := AffineClosure.positive t5731 l5731
def l5732 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t5733 := AffineClosure.positive t5732 l5732
def t5734 := AffineClosure.negative t5732 l5732
def t5735 := AffineClosure.negative t5731 l5731
def t5736 := AffineClosure.negative t5722 l5722
def l5736 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t5737 := AffineClosure.positive t5736 l5736
def l5737 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5738 := AffineClosure.positive t5737 l5737
def t5739 := AffineClosure.negative t5737 l5737
def l5739 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t5740 := AffineClosure.positive t5739 l5739
def t5741 := AffineClosure.negative t5739 l5739
def t5742 := AffineClosure.negative t5736 l5736
def t5743 := AffineClosure.negative t5703 l5703
def l5743 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t5744 := AffineClosure.positive t5743 l5743
def l5744 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t5745 := AffineClosure.positive t5744 l5744
def l5745 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5746 := AffineClosure.positive t5745 l5745
def t5747 := AffineClosure.negative t5745 l5745
def l5747 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,1,1,-1,1]
def t5748 := AffineClosure.positive t5747 l5747
def t5749 := AffineClosure.negative t5747 l5747
def t5750 := AffineClosure.negative t5744 l5744
def l5750 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t5751 := AffineClosure.positive t5750 l5750
def t5752 := AffineClosure.negative t5750 l5750
def t5753 := AffineClosure.negative t5743 l5743
def l5753 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,1,-1,1]
def t5754 := AffineClosure.positive t5753 l5753
def l5754 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t5755 := AffineClosure.positive t5754 l5754
def l5755 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t5756 := AffineClosure.positive t5755 l5755
def t5757 := AffineClosure.negative t5755 l5755
def t5758 := AffineClosure.negative t5754 l5754
def t5759 := AffineClosure.negative t5753 l5753
def l5759 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t5760 := AffineClosure.positive t5759 l5759
def t5761 := AffineClosure.negative t5759 l5759
def t5762 := AffineClosure.negative t5702 l5702
def l5762 : Linear 13 := ![1,1,1,-1,1,-1,1,-1,1,-1,1,-1,-1]
def t5763 := AffineClosure.positive t5762 l5762
def l5763 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t5764 := AffineClosure.positive t5763 l5763
def l5764 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,1]
def t5765 := AffineClosure.positive t5764 l5764
def l5765 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,1,-1,1]
def t5766 := AffineClosure.positive t5765 l5765
def t5767 := AffineClosure.negative t5765 l5765
def l5767 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,1]
def t5768 := AffineClosure.positive t5767 l5767
def t5769 := AffineClosure.negative t5767 l5767
def t5770 := AffineClosure.negative t5764 l5764
def t5771 := AffineClosure.negative t5763 l5763
def l5771 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t5772 := AffineClosure.positive t5771 l5771
def l5772 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,1,1,1,1]
def t5773 := AffineClosure.positive t5772 l5772
def l5773 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t5774 := AffineClosure.positive t5773 l5773
def t5775 := AffineClosure.negative t5773 l5773
def t5776 := AffineClosure.negative t5772 l5772
def t5777 := AffineClosure.negative t5771 l5771
def t5778 := AffineClosure.negative t5762 l5762
def l5778 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,-1]
def t5779 := AffineClosure.positive t5778 l5778
def l5779 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t5780 := AffineClosure.positive t5779 l5779
def t5781 := AffineClosure.negative t5779 l5779
def t5782 := AffineClosure.negative t5778 l5778
end W113Vega13.C00

namespace W113Vega13.C00.N5708
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5708
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5708.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1d26df54641348237b754,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13902012b020604]⟩,⟨2,0x7627e7571aff861a7482,0x1011011200011,[.raw 2 0x1d75ff5 10 0x12e020a020006012b02]⟩,⟨2,0x5da24f3597019d2b6c37e,0x110020000111,[.raw 2 0x35fffd5 22 0x136027d32192e192d7d2b012804270a186417029311]⟩,⟨2,0x27fff96b6b90d224db2f4,0x110020001111,[.raw 2 0x35fff55 27 0x136020304143805370532232e052b01281424041d04190e182d15]⟩,⟨2,0x22911b494d74fd283a7f0,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b020f390a3723340532142f1e2e052d022814230e1d0a0e280c5a19]⟩,⟨2,0x1977d35a16f6e3930f42e,0x110101000120,[.raw 2 0x35ddfdf 12 0x137020131020c0204020308]⟩,⟨2,0xd0d4856c36afb3d4f314,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,0x212f6e69b657e6f4fcbf2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x21b73fac8e60ff8e1df02,0x1001010100210,[.raw 2 0x1f777f7 8 0x130020c04013302]⟩,⟨2,0x3c87453a2459c40fc202c,0x110101011201,[.raw 2 0x35ddd7d 8 0x133020130020c04]⟩,⟨2,0x126eb78316afb3c602218,0x1010100210,[.raw 2 0x3f777f7 8 0x130020133020c04]⟩,⟨2,0x44dff674f3a1e520e982,0x1110101001120,[.raw 2 0x15ddf5f 10 0x12d020c040131020404]⟩,⟨2,0x5b3beec26b7b806a5cfc,0x1001010111021,[.raw 2 0x1f7757d 12 0x131020c0204020308013702]⟩,⟨2,0x497e841ec00b39573dea,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x28f06b45748cf7f6a14aa,0x1211011000011,[.raw 2 0x1d75ff5 29 0xf390a3723340532142f1e2e052d022814230e1d0a0e280c5a19012b02]⟩,⟨2,0x15f50cb14e7ae0be5781a,0x1001010201011,[.raw 2 0x1f77f75 34 0x131020c020306019638019635192e192b0128042632200a1d28130a11320c029317]⟩,⟨2,0x9d5caf30604542847e7c,0x1010110021,[.raw 2 0x3f775fd 10 0x131020404012d020c04]⟩,⟨2,0x5c21d418b95921de46a4,0x1100100121100,[.raw 2 0x17df75f 12 0x12b020c0401330132013106]⟩,⟨2,0x84a28c3df419592eed3e,0x10010200110,[.raw 2 0x3df7fd7 22 0x13502012a032801271421141a0a1332120a1101af11]⟩,⟨2,0x3357da4de72245e1155f6,0x1010010200110,[.raw 2 0x1df7fd7 31 0x135020c040a310f2f0f2b0521011e0d1c011b021a06170113061205113c19]⟩,⟨2,0x6625fb076aaca16f6c,0x1101101211001,[.raw 2 0x175dd7d 22 0x12a032801271421141a0a1332120a1101af11013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5708.length) := [(0xa53ad6b7d359e11a5332,3,38),(0x7e3897fb999563e740938,12,17),(0x44b242fb8f9d4d9a376,12,38),(0x56aea09b814d137f2eeb2,13,43),(0x8abf654b71fd57d9a7f6c,13,52),(0x48468d4ce2008e4a76a4c,13,57),(0x59d5bba1bf8ba0759e4c4,14,43),(0x1b6ff2fb89509ec9e27be,15,43),(0x3ac40177195ffcdc58c0e,16,43),(0x326bd010944465342b14c,17,43),(0x16a95639f5f006bc16c48,18,18),(0x1d035984de9c29591272c,18,47),(0x56f371be75d19c8dbbb58,20,24),(0x4f4fb89f0ada9d41b40a4,20,36),(0x29fdfc5a6627877c9850c,20,50),(0x10e5a3637d9d0acbc0e20,20,53),(0xdbbda8de37d0025976618,21,36),(0x449d15a8ef8864c17d2ec,21,50),(0xcc6e91ef3503745ad58,22,24),(0x523e84fa3f7e4aceb2e94,22,49),(0x43544e17229f9ab231d6a,22,50),(0x8531e976d764685e6b4f8,22,54),(0x864e7b1890d2a1a0fdc74,23,36),(0xafefae70a98a59447be6,23,40),(0xbc2fa36af97b3475832e8,23,50),(0x1ff0bcbfecf58dab7f9c,24,29),(0x5cee8d709da218029cccc,24,46),(0x50154c2da2ee96158540,24,50),(0xbe75449d825c9fcf7ac6,24,53),(0x1f791ee068d18027cfce4,25,29),(0x46354515b267da5f2ca6,25,40),(0x5f9b7c7a74c5c286d99fc,25,57),(0x40bf41e7bbc0593a3280,28,54),(0x32a9b507d0b10da5d5d5c,29,31),(0x3def2a4c9ab5c19a50e0,29,33),(0x9c5658edd1c9c244c3060,29,47),(0x2cb56f590c8fae9cd6d26,29,50),(0x14dff4d8cec28ccf3002,29,52),(0xe405d68351a5d97e875da,29,54),(0x1f21ed63690944b30ea6e,29,56),(0x3e0bd4b88883542d6c930,31,45),(0x4b2065ee5e1a447a85132,31,53),(0x1d4596ae308ce1e23a510,31,57),(0x2a81f74522680beeec27c,32,32),(0xaed768a0f53cff0cf9998,32,36),(0x6515d6d7cb7aa7d654496,32,43),(0x59e12e498bc3825ee34c6,32,53),(0x1b96ea9770874439589fcc,33,36),(0xcd82c96f9e3dd21c79a3c,33,50),(0x1bf56cf7cd349ec26ea10,38,45),(0x17989cc871f51d780b124,38,49),(0xa369a4fda393f2fe3b66,39,45),(0x2b7eac2db3fc10e3800e,39,47),(0x1999a4bebf0182b2d9af,39,49),(0x29c219eee8b6ac6711b5,39,54),(0x7db8c076e12c8fd79966,39,55),(0x2bc5014999f5290d98483,39,57),(0x50fa2c1dbdc919517a9a,40,46),(0x51f3795a902dc5fe951d,40,47),(0x2bc7f53a5fc59c6c3ab04,40,51),(0x19af168df289c49ebd6d1,40,53),(0x151dd3859929683210e4,40,56),(0x5329080de979f01db45d,40,57),(0x19655ba5881ec380f527,41,50),(0xacf37854e1cd615ede9a,41,57),(0x107a933d8ab5c358e4f040,43,52),(0xaf48ba24de4410b69e94c,47,57),(0x807a0bdb8468e3be9e5db,50,50),(0x13b0ed1375cbdd3421247f,52,52),(0xc607f5dcc3789f7812e40,52,54),(0x398a0374ed8160f6421e7,53,53)]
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
theorem conclusion : AffineWireTree.Solves t5708 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5708

namespace W113Vega13.C00.N5709
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5709
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5709.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4adb14e958c32734f2aa,0x1210010000111,[.raw 2 0x1df7fd5 10 0x136020c040139020904]⟩,⟨2,0xc6355ec3f906d0bdc0c8,0x210010000111,[.raw 2 0x3df7fd5 10 0x136020139020c020906]⟩,⟨2,0x2110523daa3a53a5f580,0x211010000111,[.raw 2 0x3d77fd5 10 0x1360209040139020c04]⟩,⟨2,0x114f8ddaef5d4ce1bc872,0x110020000111,[.raw 2 0x35fffd5 27 0x1360201e13901e13202290b2702261421141a5a1801c81705d513]⟩,⟨2,0x163316d0906596fe65fcc,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b020f370a340a320531142f01280a23041d0416040e320c2d17]⟩,⟨2,0xe4f18ae9700732a1c87c,0x110101011201,[.raw 2 0x35ddd7d 8 0x133020130020c04]⟩,⟨2,0x148f8845680d434802ff4,0x1001010200110,[.raw 2 0x1f77fd7 12 0x130020c040139020a020006]⟩,⟨2,0x60e1c2b37e9d68b86dae,0x1011010200111,[.raw 2 0x1d77fd5 29 0x1e381e350531012a3c220c1d0a190c18221602150c0e460c7819013902]⟩,⟨2,0x8ed1862f939667210586,0x1001010201110,[.raw 2 0x1f77f57 18 0x130020c020306013901380131020c020a0a]⟩,⟨2,0x1766c62121573c7bfcba4,0x110101000120,[.raw 2 0x35ddfdf 12 0x137020131020c0204020308]⟩,⟨2,0x7142b88a55d63a4f62d8,0x1010200110,[.raw 2 0x3f77fd7 12 0x130020139020c020a020008]⟩,⟨2,0x43f467a14dd82c6ba456,0x1010010201110,[.raw 2 0x1df7f57 44 0x135020c02030601af39068738089a31322f02f72b0d2a1628282001f01d018219141701821202b6110da41b]⟩,⟨2,0x22d92f2104773e445e24,0x101101210001,[.raw 2 0x375ddfd 44 0x1af39068738089a31322f02f72b0d2a1628282001f01d018219141701821202b6110da41b0135020c020306]⟩,⟨2,0x45ce119bb23eafce12a2,0x101101211001,[.raw 2 0x375dd7d 31 0xa310f2f0f2b0521011e0d1c011b021a06170113061205113c190135020c04]⟩,⟨2,0x8c68c4a09fa80d38c90,0x1011011200011,[.raw 2 0x1d75ff5 10 0x12e020a020006012b02]⟩,⟨2,0xb807e6dde5b95e20138,0x1001011200011,[.raw 2 0x1f75ff5 10 0x12e020004012b020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5709.length) := [(0x2078155283595b7b2a4,12,14),(0x386c9033b76dee5b8944,12,17),(0x42bfbe65b0a057939efe,12,38),(0x38c3bfaf11f081d793f0,12,39),(0x90ed7254e282799e41ec,13,54),(0x26b53502a996cbac2ae08,14,29),(0x88b5cb0e6dd68cf7f6064,14,36),(0x4520c433d61b11d84bc24,14,52),(0x1c84e6473267f68b1d58,15,22),(0x5f8720640c8cdde6b0e,15,55),(0x155558377d192c47d014c,16,24),(0xf125fbc6f38bc49c8010,16,45),(0xdb3c2bef81716efead82,16,55),(0x7aabfb47b3cf6d619b30,17,43),(0xbf1e97e6de566fbdef6,20,50),(0x1a47670c6601792a9512,20,53),(0x2c00123381764d3dbf754,20,55),(0xa4e1d681afd9c4043170,21,36),(0x85c6daa12ce1340e74e8,22,24),(0x2c19abbaf5a83d1f0ad0,22,40),(0x20607d2eba84e3ffcfcd4,22,43),(0x119ef09edc9356ca0ee22,22,50),(0x2fcdda1d429ac3a11cb56,22,53),(0x64f6c65fd438d0745888,22,57),(0x1e3c7ddc16ea49dc9c6,23,40),(0x15a2773b4cdd4e4b9a5c8,23,50),(0xdc8d10c62f9f73fa0c90,24,29),(0x57a009b5b95fec6e1454,24,33),(0x622dc6e7d5d68d01623f8,24,36),(0x49323740ecd14fda23e,24,41),(0x1dc996b6b44eab394b926,24,45),(0x2da9dc0a5585d9430476c,24,46),(0x1076419eb311829b2da2a,24,50),(0x9fa6031557f5dd0a745c,24,52),(0x341a0a778bf4ce290bf70,24,53),(0x53d9df5458697145d310,26,29),(0x1251c9398e769c0462bc2,26,43),(0x290b34f3f18a3f504e076,26,50),(0x507ed05ce7949a502d07e,26,52),(0x1bdd5e4b9db3d36b2bbc,29,33),(0x70cb7f2e3ff5c7bf15f8,29,45),(0xff1d401fa9f15df96828,29,47),(0x5c32a7219329d498d3aa,29,48),(0x1ace915c9f468d8346604,29,50),(0xce01e0cd8e7b07d8ef20,31,36),(0x27e355a8595a224dbba2c,31,50),(0x230b84d3d4ed702d238c0,31,53),(0x2949656a8534ff8b04ce,31,55),(0xbda5e07f018173063646,32,56),(0x5591423c41c877ddc488,33,33),(0xc6f953ea6ba6f83313a,33,43),(0x23332a290793e234f96e,33,50),(0x36a2deb5e1c000c5fde,33,53),(0x1387244350f2f46f360b6,33,54),(0x2927a3c1e74ad0a1de4e,33,55),(0xd4b169381f7568502c4,36,38),(0x9e7780417c452ca26ed94,36,51),(0xc6b6d94e9e3b4762636b8,36,56),(0x21912684480e0405f55c,39,54),(0x149c7a6d7aab73f67d8,40,40),(0x4f76aa9070a716486631,40,49),(0x10d8f4f6f8083fd65b586,40,51),(0x39027fbb849ede1a3a51,40,56),(0xc02935469271f7706eb,41,50),(0x536f9902b0d8bfa0ce160,43,43),(0x914aeaa2d3be8ca42346,47,54),(0x114c4096e5306e6398d7a,50,50),(0x78ac5f0b489a219b3109,50,52),(0x8acd9f820aef89c1d7d1,51,57),(0x1e0b6c7448c9c8142c080,52,52),(0x4b158350cdf3a8c692afd,52,55),(0x18ad38ea8889e18bfb0b9,53,53),(0x2ab287be4104c4a142fdf,53,56),(0x36e7435ef31eeb07a9910,54,54),(0x45b7692806645f85e1e8c,55,55),(0xa09e513a47ee7ed6f2f7a,56,57)]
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
theorem conclusion : AffineWireTree.Solves t5709 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5709

namespace W113Vega13.C00.N5711
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5711
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5711.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xc8c747dd345669a5cb3be,0x110101000120,[.raw 2 0x35ddfdf 10 0x1370201380204020006]⟩,⟨2,0x322f137a116d8875cad08,0x1011011200011,[.raw 2 0x1d75ff5 10 0x12e020a020006012b02]⟩,⟨2,0xa972806a8cddd15d026de,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b0205390a370f34053205310a2f0a2e01280a23061d060e1e0c2d19]⟩,⟨2,0x797dcb409f9721271c5c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x9bb590c3e3b16cd9db052,0x210010000111,[.raw 2 0x3df7fd5 23 0x136020f3805370f320a2d0f2b0128041308120a113713]⟩,⟨2,0x867ae222064c10e8a4b0e,0x110101011201,[.raw 2 0x35ddd7d 8 0x133020130020c04]⟩,⟨2,0xb8ce8009d8267166f8470,0x110020000111,[.raw 2 0x35fffd5 20 0x13602193819377d327d2b042701266e1702930f]⟩,⟨2,0x138c415b759f09f007134,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,0x13a53f01265b544104366,0x1011010200011,[.raw 2 0x1d77ff5 12 0x131020c020a06012b020604]⟩,⟨2,0x165d46ffc7682cdfa6216,0x1100100121100,[.raw 2 0x17df75f 12 0x12b020c0401330132013106]⟩,⟨2,0x4fd70cfcc80978383612a,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xa9d89f7c1f6607365a18e,0x1211011000011,[.raw 2 0x1d75ff5 29 0x5390a370f34053205310a2f0a2e01280a23061d060e1e0c2d19012b02]⟩,⟨2,0x25bb2090b70c928442484,0x1110101000120,[.raw 2 0x15ddfdf 14 0x137020c04013801330131020408]⟩,⟨2,0x91dc4a62e747b258e6c80,0x1001010200011,[.raw 2 0x1f77ff5 24 0x131020c04012a012901280127012614214620141a01af11]⟩,⟨2,0x32690a20c96fded71c5c4,0x1010010100120,[.raw 2 0x1df77df 19 0x135020c040538052f0421021d021802120a0d]⟩,⟨2,0x16053af5b2e7d05125726,0x10010100120,[.raw 2 0x3df77df 19 0x135020538052f0421021d02180212140c0a0f]⟩,⟨2,0x2bc9b11f5e58c7c80fe44,0x1010200011,[.raw 2 0x3f77ff5 23 0x13102053204210a200415041202110210040f280c2313]⟩,⟨2,0x141a7539349d78a29e240,0x1110101021101,[.raw 2 0x15ddf5d 12 0x133020c0401320131012b06]⟩,⟨2,0x17342ff18e0a461424586,0x1010120010,[.raw 2 0x3f777f7 12 0x1320131012b060133020c04]⟩,⟨2,0x9f6d0426119c941c574,0x1001010120010,[.raw 2 0x1f777f7 12 0x1320131012b020c08013302]⟩,⟨2,0x5d53a3674587d9be6286,0x1101101011021,[.raw 2 0x175dd7d 19 0x538052f0421021d02180212140c0a0f013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5711.length) := [(0x56c03359e0452c9363658,12,13),(0x214bd8cbe969add9a356ec,12,17),(0x173cf2d84e59cdf85f4a0,13,56),(0x1efe924f5ba7d77f021116,13,57),(0x59b446792a7fd1b18d194,14,29),(0xd9ae20768c68918d833dc,14,49),(0x8dbda7bdffe347e1346c6,15,54),(0x3f1bb432a4bd2998b7ea2,16,54),(0xbd643e7adbc344562034,17,29),(0x15f9cbd7b29ad60a4bf286,17,57),(0x5674b0dd778b7152495b4,18,18),(0x35823ea64d405a0ead77c,20,24),(0x1d3645c42a7194328ed04,21,29),(0x12d2217d0d23622bed7614,21,36),(0x54af15e6d89f5a944378,21,40),(0x888ab80bfc4ae678a657c,21,49),(0xfe55e0a32ad76a9c4e408,21,56),(0x16684b334bea739ee23c3c,23,36),(0x20b309d82bcba5ff048ec,23,40),(0xd59f750392b20752dd2ca,23,50),(0x211e0854f96aadca39c6e6,23,53),(0x1cdd899c3b0bdc170170c,24,24),(0x90483ee85a59f21bf2c4,24,38),(0x81f0973321e61897cf26,24,40),(0x5152ce5048064b4465c2,24,42),(0x37cc601f7aa304e4e25394,24,55),(0x17834b78e87563a6d8874c,24,57),(0x153f62a32deb952154eb40,25,29),(0x2c2ecc14d0c6430e8e714,25,36),(0x6818ffe30d66d3379172,25,40),(0x45a6a88abe0ea27fd576,25,56),(0xf7168b4515e3fbfb64800,25,57),(0x3ce2df82f4c12cf8c64,26,29),(0xfab7bfdf04f35d0343b20,26,50),(0x1003c85a049adcef07b7ea,26,54),(0x1a9f953746ac785fe9a13c,26,56),(0x4cc7aa5d1953e5daf9a8,27,29),(0x32a143b24768b1e352472,27,57),(0x170229f843e54d32f824a4,29,31),(0x9589e10ea36c13a61b250,29,33),(0x45ec6b0a9e7532ad8360,29,38),(0x41ebc01dcdffd88c5920,29,39),(0x13ff70da888041cf302f50,29,47),(0x1ad38d7721883f9011ee34,31,53),(0x3517dd597ec61c14ed140a,31,57),(0xf2ddb37e3185678452260,32,32),(0x112b59f2c7897077da90dc,32,43),(0x3c1fac51cf05d8faab98,33,33),(0xcd50e6fa97aa0a8ee0c92,33,50),(0x447675d5d529cca4bfaab,38,49),(0x419d95af2486fc2dc09ab,38,55),(0x167e155a318da5eee3ff1,38,57),(0x24be28088d4268652e7b5,39,57),(0x1b2502396b4eef8d5ede1,40,49),(0x418288937268f2e4c47b0,40,50),(0x809ddb9e919268e9cbeb7,40,51),(0x1a7bb0cb2ee54ae513695,40,53),(0x1ce633164e6a4aeac7a2b,40,54),(0x57054fb67907ee2026d99,40,55),(0x25e7e1f60fbec7dd5bbc2,41,54),(0x158cfa02a5a472af5a009,41,57),(0x136d7702e48f7afe447d6,42,55),(0x1bb396a96c414017e5fe70,43,43),(0x21299ccff18d970199632,47,57),(0x10702c8708f35627c21269,48,49),(0x64e1821e4da4551741614,50,50),(0x1639d2b8739218af28edf5,51,56),(0x4ecb6ceaa06fae06266732,52,54),(0x2bc9b3f6ad62df4b2a75b7,53,53),(0x5661ee2f44b84e4f87229,54,54),(0x81394485b15895fa418952,55,55)]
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
theorem conclusion : AffineWireTree.Solves t5711 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5711

namespace W113Vega13.C00.N5712
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5712
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5712.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x251e7cfe870f4a84194640,0x110101000120,[.raw 2 0x35ddfdf 10 0x1370201380204020006]⟩,⟨2,0x2659980e607a59e0b8ed0,0x1210010001111,[.raw 2 0x1df7f55 8 0x134020139020904]⟩,⟨2,0x20f73089b5016de83ac206,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b020f370a340a320531142f01280a23041d0416040e320c2d17]⟩,⟨2,0x169e92077206054c159894,0x1001010200110,[.raw 2 0x1f77fd7 16 0x130020c04013901380133020a02000a]⟩,⟨2,0xc8e149b3b7bbced32aacc,0x1001010200111,[.raw 2 0x1f77fd5 16 0x130020c020006013901380133020a08]⟩,⟨2,0xc783f4c0da4af73e2d2e2,0x210010000111,[.raw 2 0x3df7fd5 27 0x136020f391e380f32052d01280421061d0e1216110410020f5a17]⟩,⟨2,0x2a458658952a30ec173ec,0x1210010000111,[.raw 2 0x1df7fd5 19 0x136020c040538052f0420021d021802120a0d]⟩,⟨2,0x4c1454b91e9de40ef518c,0x110101010120,[.raw 2 0x35ddddf 31 0x1437053605350a330f320f2b0221021d0219021802130a0c1e190138020004]⟩,⟨2,0x5d02867dd3a258cd0e65a,0x110101011201,[.raw 2 0x35ddd7d 8 0x133020130020c04]⟩,⟨2,0x56a85489779b2e02bcadc,0x110102011101,[.raw 2 0x35dfd5d 6 0x13302012e02]⟩,⟨2,0x2b9eac214ba9a08e8c9ae,0x110101021101,[.raw 2 0x35ddf5d 12 0x1330201320131012b020c08]⟩,⟨2,0x711f76385a0e43665304c,0x211010000111,[.raw 2 0x3d77fd5 14 0x136020904013901380133020c08]⟩,⟨2,0xa38d245dd1f322edc6dd0,0x11010200111,[.raw 2 0x3d77fd5 33 0xf360a3505330a310530052b061d041c0618061608152817013901380133020c08]⟩,⟨2,0xc4ed4204681cf3990266a,0x110020000111,[.raw 2 0x35fffd5 32 0x1360202de3903a93802de3203291127142601c8211e1901aa1803e0170cd915]⟩,⟨2,0x4432ca4e2995f6b8ae6b6,0x1011010200111,[.raw 2 0x1d77fd5 23 0x5360a22021d0218021604150a0c0f0f01390138013306]⟩,⟨2,0xa9be46a0c38d501ca052,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013902]⟩,⟨2,0x1f72548ef3508689e5506,0x1001010101020,[.raw 2 0x1f7777f 25 0x138020537053605350a330221021d0219021802130a0c0f15]⟩,⟨2,0x5a5320dd863f01c3b5f46,0x101101011021,[.raw 2 0x375dd7d 19 0x538052f0421021d021802120a0d0135020c04]⟩,⟨2,0x1d2f8ee53675fa16da598,0x1101101011021,[.raw 2 0x175dd7d 19 0x538052f0421021d02180212140c0a0f013502]⟩,⟨2,0x3f9191498205e49d5859c,0x101101211001,[.raw 2 0x375dd7d 31 0xa310f2f0f2b0521011e0d1c011b021a06170113061205113c190135020c04]⟩,⟨2,0x7e24b4d262d6ccb6c864,0x1011011200011,[.raw 2 0x1d75ff5 10 0x12e020a020006012b02]⟩,⟨2,0x231129d97ba58908d6df0,0x1001011200011,[.raw 2 0x1f75ff5 10 0x12e020004012b020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5712.length) := [(0x1c394ec3a9d774d753130,10,39),(0x36b8193339135a80ec6898,12,14),(0x57e70d0c30429ceb0c3138,12,17),(0x2d1601c621d98e998b9024,12,26),(0x6f295bcfcd01b064febf8,13,50),(0x306eca35cd7b7c8692d50c,14,29),(0xb43a9a7abc4521c071a808,14,36),(0x344113e04460e56c085678,14,52),(0x314f15e611b6b87d9908ac,14,54),(0x5b10c67522ad7627965180,14,56),(0x1ee8a155dd1aaa88ce96f8,15,55),(0xe370f776e90efd8423eb4,16,24),(0x508f6a44e37b1fc9381ca2,16,51),(0x2699c8ce2dbe5f74a2613a,17,56),(0x60bc3ad4b20e3aeb34478,20,24),(0x18f5a6d2494f23e8703100,20,54),(0x218b8ac39a2366d5c016c0,20,55),(0x4e4191035d3724afa2cd8,21,24),(0x2bb26d92e7b4bf01b211d8,21,36),(0xe6f1f3292be0481a2896,21,40),(0x6c4cd0b084b0ad8128f84,22,29),(0x265a9c70e92ba26e91f420,22,53),(0x8ea6902ed55ae34991130,22,54),(0x2d3725e73fcd5f5a00133c,22,56),(0xf47e8cecf29562722313c,23,29),(0x136433861d324fe77ec81a,23,50),(0xf1a0f1c8ec9284336868,24,31),(0x518aff08b91b3aa41a53f0,24,36),(0x138fa3a4715f241233bc2,24,40),(0x2005b082332e2d0890588,24,41),(0x646c75b6e305b5daf39a82,24,45),(0xbd5d351b2f8ab7ea613ec,24,46),(0xb0db6d43340df79bf17f4,24,50),(0x1ef7e48216503c589ea192,24,53),(0x150d99f95eace8990922a,24,56),(0x42133806e88c8656d3050,26,29),(0x1bf1f6296c4492d1e90024,26,43),(0x3e4abfbe84a1a27dcff2fe,26,50),(0x1702cf5a899ba157d78032,26,52),(0x4702c50cb33d274aa6a324,26,54),(0x31db720d93a91a1e1401b6,26,56),(0x5da28596c7ec9b89a74cc,29,29),(0xbab2e860944366edf7ad4,29,33),(0x21a0e377f2121516f8d516,29,47),(0x1ef7fe612c1074c28d5b6e,29,50),(0xb08008edc69bd68bbb440,29,56),(0x24aa8b2128a08df7c4f576,31,50),(0x2694b0f12fdc280905b474,31,54),(0x24ba9d6a2eb78f6e41ecc,32,32),(0x1eb3a7153c8848485547c,33,33),(0xf43205359e1ebb6237b4a,33,54),(0x15fbc5e176adfbef8dd42,36,38),(0x93e97a258b526bae7bcdc4,36,55),(0x1122011100c80342c3f2,40,40),(0x38f322f1662fc13722997,40,49),(0x19e00c61f8d566f2290b5,40,50),(0x105f6f6b62cbd3b75e0962,40,51),(0x2a7e7b70b05707b435879,40,53),(0x1a01f09a6f1159c8368b4,40,55),(0x28475aea41b19cbb11a6c,42,53),(0x16ee9ba56b0282b9ee40e,42,54),(0x8557d807447da71f353271,43,43),(0x11819fdf06a9c2637089b9,45,45),(0x15fb3ecb1edf30ba7d784c,47,50),(0x2a53d941ad803fb0af496e,50,52),(0x4bf301e2981d1694fc0ac,50,56),(0x1eb72f41b2fe0f9cc00f32,52,52),(0x1131e0430cca2f8f5b9ad1,52,54),(0x25eb20e87cec0d9426a717,53,53),(0xcf3ae8b0ec88b34349fce5,55,55)]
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
theorem conclusion : AffineWireTree.Solves t5712 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5712

namespace W113Vega13.C00.N5715
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5715
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5715.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x2ef433b36045af1a7fd19e,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13902012b020604]⟩,⟨2,0x716102846323708269aa0,0x1011011200011,[.raw 2 0x1d75ff5 10 0x12e020a020006012b02]⟩,⟨2,0x4fe0aa9dde45858db1fc74,0x110020000111,[.raw 2 0x35fffd5 22 0x136027d32192e192d7d2b012804270a186417029311]⟩,⟨2,0x25bcaca3c6ec6dcfcc7770,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b020f390a3619340532142f1e2e0f2d022814230e1d0a0e3c0c5a19]⟩,⟨2,0x2147337a92abcf31aea1c8,0x110020001111,[.raw 2 0x35fff55 34 0x1370136012d0601e138323203902e322b0928012601fa24321d1e19018c1803db15]⟩,⟨2,0x43da958b25087a375d818,0x100100121100,[.raw 2 0x37df75f 8 0x12b020132020004]⟩,⟨2,0x21133556bab8d3bdd20874,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x414d27b77860e44d584580,0x1001010100210,[.raw 2 0x1f777f7 8 0x130020c04013302]⟩,⟨2,0xf64e63eb1b235186ce5e,0x110102001110,[.raw 2 0x35dff57 10 0x12d0201380137012e06]⟩,⟨2,0xf9e3263b80cf6ad5f9fc2,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013702]⟩,⟨2,0x36c37ac9bbf500d63429b8,0x110101011201,[.raw 2 0x35ddd7d 8 0x133020130020c04]⟩,⟨2,0x11a5818d18eb38fa18280e,0x110101020110,[.raw 2 0x35ddfd7 29 0x14380536053514320a300a2e0f2d192b0a240421061d280c2819013702]⟩,⟨2,0x12296b33bee8646f0b342a,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x224760f49801d2e815c41c,0x1211011000011,[.raw 2 0x1d75ff5 29 0xf390a3619340532142f1e2e0f2d022814230e1d0a0e3c0c5a19012b02]⟩,⟨2,0x3a166eba8052cd35e4472,0x1001011200011,[.raw 2 0x1f75ff5 10 0x12e020004012b020a04]⟩,⟨2,0x23eb537c26e85e3834dee,0x1001010110021,[.raw 2 0x1f775fd 29 0xa390a3705340a320a310f2b0a240a22021d061902130a0c1e19012d02]⟩,⟨2,0x15088a397240374c31f3a0,0x1001010111002,[.raw 2 0x1f7757f 12 0x1370201380131012d020c08]⟩,⟨2,0x5b46d17d617e9b4fb792e,0x1001012110001,[.raw 2 0x1f775fd 10 0x1380137012e06012d02]⟩,⟨2,0x32df78037f7fd916881fe,0x1001010200011,[.raw 2 0x1f77ff5 24 0x131020c04012a012901280127012614214620141a01af11]⟩,⟨2,0x5a55d4cf2dc9d94620cd6,0x1010110201,[.raw 2 0x3f775fd 12 0x1380137013006012d020c04]⟩,⟨2,0xf4706bf6d79e2a2936a4c,0x1010110021,[.raw 2 0x3f775fd 25 0x53705350a31052b0221021d02190218020d0f13012d020c04]⟩,⟨2,0x212dd4a63c7cd731b65e0,0x1100100121100,[.raw 2 0x17df75f 12 0x12b020c0401330132013106]⟩,⟨2,0x152d8164d4f0e5f59025d0,0x10010200110,[.raw 2 0x3df7fd7 22 0x13502012a032801271421141a0a1332120a1101af11]⟩,⟨2,0x254521257f5422289bc052,0x1010010200110,[.raw 2 0x1df7fd7 31 0x135020c040a310f2f0f2b0521011e0d1c011b021a06170113061205113c19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5715.length) := [(0x132b9f3458727723e13f274,12,17),(0x1637ab4dabdc397fb79616,12,38),(0x9653086a58f5428828cec,13,29),(0x33f9923aa064a8bf93dee4,13,43),(0x1c4b2cf06b195f8e49c48c,13,52),(0x90789d8a963e25072e262e,15,43),(0x1fd141df08df4d90fe7bee,15,52),(0x1cf8248c9bedb66c52b8,16,54),(0x2911e06f67cf108f73e5b8,17,43),(0x5f8140ad53be83dd0fb3b4,18,43),(0xc6db3cd1f2931e37f9a60,18,47),(0x4ca6fd54b980e36711fa74,20,24),(0x499e5d7c79502d21f70ab0,20,36),(0x53b8ef954306183b92a558,20,50),(0x2548f02af42b3cf8556b0c,20,53),(0xcc92f9c086e1579fed2104,21,36),(0x395f1e24fa5c471ff37e72,21,50),(0x182014fee3a9679f7b1594,22,24),(0x28e253fc21de081c7fd9cc,22,47),(0x43c944136413feb5196dd4,22,49),(0x33baca9128503a16f64b14,22,50),(0x4be65f786066ba71b32f3e,22,54),(0x7de2c0ddd6fc50cea7e4b8,23,36),(0xf8491d9fb139c9115f5c2,23,40),(0x7b0539d684d9d7bd58920e,23,50),(0xf4b2b0d7fe04d794132a,24,40),(0x9b2e6af92e3ba64b0e306a,24,46),(0x611dd7740e843b19cb3ea8,24,49),(0x41b0761009ba2d82bec8aa,24,57),(0x2df04b37d926aaf433ffa0,25,29),(0x20e0b057cbcf0b966dfa2,25,40),(0x1958b6005e108070ab08e2,25,57),(0x2776758ae7f0c4e980f3b6,28,54),(0x383c2ed415a74cf9a7b1a4,29,31),(0x936e0036da54cab8443136,29,47),(0x2240bb4330edf98c8b1306,29,50),(0xec138fd711bfe256fd806,29,52),(0xb1d3cdd0973bae3e4e8a66,29,54),(0x5e9afa822d052ccaad58b4,30,45),(0x27069661d56a0108bd8d3c,31,53),(0x45b56c564b51d9b9c058da,31,57),(0x32b1a79f296880da1f8fc0,32,32),(0x105154a013dac09f4208b24,32,36),(0xda6a54c009787968f3850,32,43),(0x7fccbd4255e22dbcb7cbc2,32,53),(0x1ab072d2b19ee480361bcf0,33,36),(0x28b2707c88c354401a5f0,33,40),(0xe7c9fc21a1702623aa214a,33,50),(0x2266ce2154f0ebb35dd9f2,38,45),(0x19b5582c26ae64fab77dd9,38,49),(0x39db116e948062ab32cdc,39,45),(0xb31921f519c74bdf8e414,39,47),(0x3c4f48a35e8267304ece2,39,54),(0x1e6d79f2d69d46f556e8b3,39,57),(0x4c46e81a35c9ef23c224d,40,47),(0x2c280ea97fc857989cf8d,40,50),(0x99c71ed6681d49e265218,40,51),(0x19755ae47b1735f8681a3f,40,53),(0x130f94de0e2b6a05f282fb,40,55),(0x10bbb59c4105fe1a29fc6b,40,56),(0x17f475b4da91f0f6698aae,41,57),(0x18d6672811f710ebad5f6,42,45),(0xce7edcf65a61b5d946c53c,47,57),(0x292a5f3c6de23bdeefcb04,50,50),(0x12bcdce47aee8ae9608015f,52,52),(0x107d3d40e66190d74efdf02,52,54),(0x8aef7ff848899bcd8941e8,53,53),(0x339fb03ff7424db8906598,54,54)]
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
theorem conclusion : AffineWireTree.Solves t5715 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5715

namespace W113Vega13.C00.N5716
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5716
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5716.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x614bcf52a74703f200a,0x110101011201,[.raw 2 0x35ddd7d 8 0x133020130020c04]⟩,⟨2,0x517fd86ffba8cb67b66,0x210010000111,[.raw 2 0x3df7fd5 10 0x136020139020c020906]⟩,⟨2,0xdcf22e742570e13a4f3,0x1001010200110,[.raw 2 0x1f77fd7 12 0x130020c040139020a020006]⟩,⟨2,0x9cb7f97fdd8b6a7569a,0x110020000111,[.raw 2 0x35fffd5 27 0x1360201e13901e13202290b2702261421141a5a1801c81705d513]⟩,⟨2,0xc7dde657c7a2479ab6e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xea29b4601099eb8ef1,0x1010200110,[.raw 2 0x3f77fd7 12 0x130020139020c020a020008]⟩,⟨2,0x3f47df239f11624c4dc,0x1011010200111,[.raw 2 0x1d77fd5 29 0x1e381e350531012a3c220c1d0a190c18221602150c0e460c7819013902]⟩,⟨2,0x1305548e21222fb5112,0x211010000111,[.raw 2 0x3d77fd5 10 0x1360209040139020c04]⟩,⟨2,0x4fdd60e3ccf166f52fa,0x110101000112,[.raw 2 0x35ddfd7 12 0x1380131012d020c08013702]⟩,⟨2,0x4db8e4eb20ff1183fa,0x1001010121001,[.raw 2 0x1f7777d 29 0x1370214380536053514320a300a2e0f2d192b0a240421061d280c2819]⟩,⟨2,0x5fa5a94ed5fca41b4e,0x1001010111002,[.raw 2 0x1f7757f 12 0x1370201380131012d020c08]⟩,⟨2,0x1099f3efdfe8cfa3860,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x5272c35b8b7320a8b4c,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013702]⟩,⟨2,0x28e95d2419798b2018c,0x110201001110,[.raw 2 0x35fdf57 32 0x12d020196383237193201fa31192b012904280196241e1d501803f40c029317]⟩,⟨2,0xd3791ff14c5a960396,0x1010110201,[.raw 2 0x3f775fd 12 0x1380137013006012d020c04]⟩,⟨2,0xbcea3bd33fc6bc6612,0x1011011200011,[.raw 2 0x1d75ff5 10 0x12e020a020006012b02]⟩,⟨2,0x2fadb5c8ad8ebdea3e,0x10010201110,[.raw 2 0x3df7f57 29 0x1370135012d061e381e31052e052b0128021d081302120a11460c3715]⟩,⟨2,0x1d98917741c6741d0e,0x11011200011,[.raw 2 0x3d75ff5 12 0x131020a020606012b020c04]⟩,⟨2,0x4494a68c1832732e943,0x101101211001,[.raw 2 0x375dd7d 31 0xa310f2f0f2b0521011e0d1c011b021a06170113061205113c190135020c04]⟩,⟨2,0x1c45595765d901cce2f,0x1101101211001,[.raw 2 0x175dd7d 22 0x12a032801271421141a0a1332120a1101af11013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5716.length) := [(0x2512b6c9e5f800f41a78,12,14),(0x11785c2595d980befd98,12,17),(0xbe133335dd92ee6fd8,12,21),(0x39003120d7ab51a9be56,12,26),(0x31c51c72398318a6522,12,38),(0x111b33fdaf2f0c0af8f8,14,29),(0x224456e39a84a062f3a8,14,36),(0x1620661cfce971d88cc,14,50),(0x19b6ec41483a9ac6189c,14,54),(0x17b1fa765f3622e3420,15,22),(0x13e14f005f4acacd4b6a,15,45),(0x65066f851f1160058f6,16,24),(0xc4972e73fc4a6e3dc,17,29),(0x1202fc42010eadb26a0,20,36),(0xcfcb4369ba20e475014,20,50),(0x956266a16d12b146c0e,20,53),(0x117e0b8986e512895f74,21,36),(0x44be3ca16dcf2acaf18,22,24),(0x40aec8c520d5600d060,22,36),(0x9632dc49c9695e16b6,22,40),(0xcc540bb2fcd8f77a42a,22,43),(0xf118283a2d0a1a404d0,22,53),(0xbf913d6eef5d87bf5a0,23,50),(0x326f7e4517ff83acba8,24,29),(0x2b07d80d0b999d00c166,24,36),(0x6e8840783d8e931d73,24,40),(0xfe35d622d6d367c681,24,45),(0x11940a999c5c2214af73,24,46),(0x85da3444399bc9ec5fa,24,49),(0x1a2987c9a8a1367bd0d,24,50),(0x7ea055b006631fd3551,24,52),(0x16979a0fd143d375f0e5,24,53),(0x2ca96491e47dd386d92,24,57),(0x7133390b17e2615c6ec,25,29),(0x53e051657786e12a722,25,54),(0x36a64c692d89eac5588,26,29),(0xc827859a239b0d8ec48,26,43),(0x12d8eb825bd317af6adc,26,50),(0x1cae52ac7e9290edfbb4,26,54),(0x27fdea9be5a9fac38a,29,38),(0x4956fd54a9134ef7b8c,29,47),(0xb5f660ad814c8ce9bdc,29,50),(0xd4428fbd13a6e6ba6a8,29,51),(0xb9e0e6057bb5d5e3dae,29,52),(0x267e142e2001c0cf9e,29,55),(0xf9a97ff3365a7f8da82,31,45),(0x10975f4a123e12a0257c,31,50),(0x609f6ef18f91f593c66,31,54),(0x22451f3789590c8cdbe,32,56),(0x6613426264b1aa44c9e,33,43),(0x1a155d131842c9a3dae,33,50),(0x29b70e85589b5ed99ec,36,38),(0x9064fd98ebd8fc662392,36,56),(0x187b1edfca7af04ab3f,38,45),(0x538ebec0ea7e6ec8d,40,40),(0x326abd6ac28c2504d06,40,49),(0x1ade3070d8a53e0eac8,40,51),(0x73a77faade26755cf61,40,55),(0x81c0b14a321b4cdcdd8,40,56),(0x1f1ae733eba750cfb12,41,45),(0x2fd3e4cbab03deac19,41,56),(0x240a9a62b2ae30479fd,42,45),(0x2c7b5631ed5237655d,42,53),(0x213f9edf5b33460c71,42,56),(0x36f02234ef7b99f169d6,43,43),(0x70c7e774b937eabb5d8,47,54),(0x2d0f8cfadb426ded888,50,50),(0x2ac52079f30686ad8789,52,52),(0x12caf29883b3e7afde94,53,53),(0x28e9263c1d0d6eb96821,53,56),(0xfc13d91fd787e851373,54,54),(0x46fdf6f48deb4cba7ce6,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t5716 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5716

namespace W113Vega13.C00.N5719
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5719
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5719.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xe1e65f4fc44fcfe,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13902012b02]⟩,⟨2,0x16e0989251866942,0x210010000111,[.raw 2 0x3df7fd5 27 0x1360214381432142e142d192b0126081d20120611060f0a0c6417]⟩,⟨2,0x6fd9ea84cb5aeae,0x1210010000111,[.raw 2 0x1df7fd5 19 0x136020c040538052f0420021d021802120a0d]⟩,⟨2,0x1d8a79d8ca6ecaa2,0x200100111100,[.raw 2 0x3fdf55f 31 0x12b020f390f3819360a340532142f0f2e0f2d022814230e1d0a0e5a0c5a1b]⟩,⟨2,0x312fa250cd4928e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1731e3f1037009ce,0x110020000111,[.raw 2 0x35fffd5 26 0x1360219386432192e322d642b0129022702260a186417029315]⟩,⟨2,0x129052497382bc0,0x1110101011201,[.raw 2 0x15ddd7d 8 0x133020c04013002]⟩,⟨2,0x7d132789e520d9c,0x1010100210,[.raw 2 0x3f777f7 8 0x130020133020c04]⟩,⟨2,0x12fa4b9bf3883bea,0x1001010100210,[.raw 2 0x1f777f7 8 0x130020c04013302]⟩,⟨2,0x3297b77400b46a4,0x110101011102,[.raw 2 0x35ddd5f 8 0x133020131020c04]⟩,⟨2,0xf2e71a9d9c33070,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x49b03e020c2e36a,0x1211011000011,[.raw 2 0x1d75ff5 31 0xf390f3819360a340532142f0f2e0f2d022814230e1d0a0e5a0c5a1b012b02]⟩,⟨2,0x169eccbab7a9896,0x1001010200011,[.raw 2 0x1f77ff5 24 0x131020c04012a012901280127012614214620141a01af11]⟩,⟨2,0x753a95479b8e5c6,0x1010200011,[.raw 2 0x3f77ff5 23 0x13102053204210a200415041202110210040f280c2313]⟩,⟨2,0xd017c92d2b21b74,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013702]⟩,⟨2,0x79afb088babd8d6,0x1001010112001,[.raw 2 0x1f775fd 6 0x13702012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5719.length) := [(0x90a4d8b789a537ec,10,33),(0x1a3c114a3e0155b04,10,51),(0x289ea308806282c8,12,15),(0x533836fe2c897c6c,12,16),(0x17d5d0bedecd70c0,12,17),(0x1d89a8d146c5ad98,12,24),(0x1410ce43d8a386fc6,12,43),(0x6b326050f6a48e0,13,29),(0x2fb5c6e56031f4b0,13,36),(0x6013add99828e78e,13,58),(0x34ca48f78520548,14,24),(0x263790a97af64f34,16,58),(0xfb7ac952748aac8,23,36),(0x151065291323ac8c,23,53),(0x2e1a458846df9880,23,58),(0x8f7e09a5b080738,24,24),(0xd25be4de912b3f8,24,29),(0x4804bf34688aa75c,24,36),(0x1d2739451c66012,24,40),(0x1540c41a217b136,24,42),(0x4c44e753c2a6eac6,24,49),(0x67c32ca32e6dceb8,24,53),(0x2bff8b79592f45d4,24,57),(0x4bbff4a369a9448c,24,58),(0x16e6505445d738cc,25,29),(0x17c70e8e97a9b754,25,58),(0x1b96a8d079f1f0a0,26,29),(0x165cd8fa1ef4ba0a,26,53),(0x1397aa3061f75b2a,26,58),(0x4d0f279664be9f0,29,29),(0x13fe9148a01cc848,29,30),(0xfb52cfe0767ade,29,38),(0x1786284ffebf4d4,29,40),(0x4df8d2b5f09098,29,41),(0x505acb97033d0552,29,47),(0x9c8eaa037138bea,29,56),(0x276b535b5eb3a4e4,30,53),(0x642ee9e8377bda8,30,58),(0x16d56e499c88f406,31,58),(0x80d4c9b5f2a5fd8,32,32),(0x1e7093708b200a8a,32,43),(0x1094a169338a360c,32,51),(0x11d3c508d9087802,32,53),(0xbf869b2f9e8cd070,33,36),(0x23949cf097a3eaa8,33,45),(0x4f59f1c5e3f2fd2,33,53),(0xebbae72234e9018,36,40),(0x227b456b055b47f0,36,50),(0xbd74450d41382f14,36,51),(0x71bdc8074a36e5ae,36,54),(0x4042fa57ba5d11ac,36,55),(0x16ff9f9fac7c8be6,37,49),(0xfd7e34bac983c4,39,58),(0xac225c616134fdd,40,49),(0xa46972818900664,40,51),(0x7b08bf540931222,40,53),(0x559706009a9c73d,40,57),(0x192c1a343fc2083,41,58),(0x81869a6ee2cffb8b,43,43),(0x5662ed308eecc191,43,45),(0xac9e78ddc23ec506,43,56),(0xb0d778d46c5baecc,45,48),(0xec1d3b8f1b0e791f,45,57),(0x22083e0db9c2c462,46,49),(0x6c60f1c57cd1c5f3,46,57),(0xb4fa390ba8a358df,47,58),(0x1b8180bd1cafb49a,49,49),(0x2d84822b4c1b818f,49,53),(0x49571188bf30726d,49,57),(0x20d3f0606ee39901,50,54),(0xdade99cf9acd206d,51,56),(0x33739e9cc5d35d54,53,53),(0x2b2b55c8f9bc3ed2,53,56),(0x10557ffe70b98ac79,54,54),(0x6d025880181a9eaa,55,55),(0x3d39a2e3cd0bed87,56,58)]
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
theorem conclusion : AffineWireTree.Solves t5719 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5719

namespace W113Vega13.C00.N5720
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5720
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5720.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x33f5dd0238a87dfc90c,0x1011010200111,[.raw 2 0x1d77fd5 23 0x5360a22021d0218021604150a0c0f0f013a0138013306]⟩,⟨2,0x224aeec28773c6bc950,0x1001010200111,[.raw 2 0x1f77fd5 16 0x130020c020006013a01380133020a08]⟩,⟨2,0x1e268b9f3c66e05fbd4,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13902012b02]⟩,⟨2,0x366cd382b117a01984c,0x110101011201,[.raw 2 0x35ddd7d 8 0x133020130020c04]⟩,⟨2,0x2e82e4abafec72afd8,0x210010001111,[.raw 2 0x3df7f55 14 0x1380136013306013a020c020906]⟩,⟨2,0x500a093258e1885afc,0x210010000111,[.raw 2 0x3df7fd5 27 0x136020f3a1e380f32052d01260421061d18120c110410020f5a17]⟩,⟨2,0x1a81c13ee83caa11eb8,0x1010200110,[.raw 2 0x3f77fd7 16 0x13002013a01380133020c020a02000c]⟩,⟨2,0x3239d98a443ed533c60,0x1001010200110,[.raw 2 0x1f77fd7 16 0x130020c04013a01380133020a02000a]⟩,⟨2,0x22daebd10e7ddea5604,0x110021000111,[.raw 2 0x35fdfd5 36 0x13a0139013501340133012f020d053a1e380a37053201281e240221081d1418020f4115]⟩,⟨2,0x5abae3aad1fea834c84,0x200100111100,[.raw 2 0x3fdf55f 31 0x12b020f390f3819360a340532142f0f2e0f2d022814230e1d0a0e5a0c5a1b]⟩,⟨2,0x172339925ff91fcaec8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x826867c85b40181e08,0x11010200110,[.raw 2 0x3d77fd7 16 0x135020904013a01380133020c02000a]⟩,⟨2,0x2e9de1a0266e72d5204,0x110020000111,[.raw 2 0x35fffd5 32 0x1360202de3a03a93802de3203291127142601c8211e1901aa1803e0170cd915]⟩,⟨2,0x4ffab1e4ea7cb06040,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x30e75d0a4f14998bad0,0x1001120111000,[.raw 2 0x1f5f57f 36 0x53a1e380a37053201281e240221081d1418020f4115013a0139013501340133012f020d]⟩,⟨2,0x8262e0a4cf6911ac9c,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013702]⟩,⟨2,0x39b2980e50bc84575d8,0x110101001120,[.raw 2 0x35ddf5f 31 0x12d020a381e371436143505310a2b0a240e1d041a0c1906180413460c411b]⟩,⟨2,0x13d115ce5e52f688d88,0x101101011021,[.raw 2 0x375dd7d 19 0x538052f0421021d021802120a0d0135020c04]⟩,⟨2,0x1056c76d57489a7ba4c,0x101101211001,[.raw 2 0x375dd7d 31 0xa310f2f0f2b0521011e0d1c011b021a06170113061205113c190135020c04]⟩,⟨2,0x4873b2de63de27ead4,0x1101101011021,[.raw 2 0x175dd7d 19 0x538052f0421021d02180212140c0a0f013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5720.length) := [(0x28f9188a9789abb7f20,12,14),(0x17a71538107b9e3b8810,12,17),(0x307ec7004627f3beb6d0,12,26),(0x1a5053b0b905df8d354,13,29),(0xd816ba6247438a361c,14,45),(0xc1aba5efc98ccd6a640,14,54),(0x907cd51e1fa021c2754,14,56),(0x25babef984e072e3460,15,24),(0x2a6ebac6fda77801508,16,45),(0xd75071e4c82391e80c,16,54),(0x2ed65a6a80466c59482,18,50),(0x48172a3c8752095af70,19,54),(0x14788fcfa9ba3240df8,20,24),(0x3f7ee6b04eec54d0cca,20,54),(0xa31cd0fefdd3da828c0,21,36),(0x5a4ca69bf12e391c038,22,36),(0x2ca94aaf1b425a11f6c,22,50),(0xe7d12cc1bfe2c0318e8,22,53),(0x45773b5b500999ffc58,22,56),(0x4f6ddb903cced0e7ee8,23,29),(0x7c8ae9c78d8ff2c62,23,50),(0x1bd3e7a427704dd3fac,24,29),(0x4d3e39b94dad5215208,24,32),(0x8bd0c35d3c228a366a0,24,33),(0x289e98eb4b1b0c78d288,24,36),(0x28ca92253c64f1d9a0,24,40),(0x2f95a1157c8624bb60a,24,50),(0x88b03a47b7fba0547b8,24,53),(0x2dbfa02ca8617b7ca42c,24,56),(0x5c7d15aa0b5334187a8,26,29),(0x2842ceaa6055f8024ee,26,50),(0x6ec8b994d007c651878,26,54),(0x4858aac01a7878f29ce,27,50),(0x1130e676e5dc58124a8,28,53),(0x16c645a56a573fbaa94,29,29),(0x3c17cde692672714bd0,29,31),(0xf823601205023d1758,29,33),(0xe79568df9cec8c6852,29,47),(0x691a1a17bd9621fe32e,29,50),(0x55ee548afb87107f042,29,56),(0x11aa1c55f27127bc97c,31,53),(0x2d6ee5eedce8e44a338,31,54),(0x400bf37f3feaa45a60,32,32),(0x992b2fcc9da903619d0,32,36),(0x588116ef2933b8330b4,32,53),(0x407ccdacb9d77c87cb8,32,58),(0x4107cbb0e4ee4705bd8,33,45),(0x1e4826cdc3e9980d750,33,50),(0xb0396f403bc733ab9bc,33,52),(0x19eb7a8581dc9754eb6,33,54),(0x16f500546c22fe983f8,36,38),(0x192a424846c093c8734c,36,51),(0x982b07b99b6e4fa43e8,36,57),(0x3b8f5e68b75d960,40,40),(0x1ba6cb473225d739fe,40,49),(0x3c0ff665c02d92a3fd4,40,51),(0x62041a4621f4515eb4,40,55),(0x5a1c19ea99d749c9ba,40,57),(0x2df3013bebb52dfe2a,42,53),(0x230cea8cea4b180a248c,43,43),(0x116c7bb947dc318a2dd6,45,45),(0x7a058031888063d90f6,45,52),(0x55dab433e0e725a6fd5,47,50),(0x81e8ac171b6d2ce8f2,49,50),(0x97d8b82e59e34c32ae2,51,53),(0x601ecf216f889a4b30a,51,56),(0x1b5f3ff8b3c43b5cfb0,51,58),(0xad2d9ef3bdb532f4cfa,52,52),(0xbebf20c1bedc65d2873,52,54),(0x114f4f576fe5b4b3fde2,54,56),(0x1a09284634aa4f3f6ad2,55,55),(0x5d6ea4a39867490ed14,57,58)]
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
theorem conclusion : AffineWireTree.Solves t5720 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5720

namespace W113Vega13.C00.N5721
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5721
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5721.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x7d1ccdd3061047464d9a2,0x110101011021,[.raw 2 0x35ddd7d 14 0x1390132012d0400080130020c04]⟩,⟨2,0x131357fec3fed6d89e4e2e,0x110101011201,[.raw 2 0x35ddd7d 8 0x133020130020c04]⟩,⟨2,0xfd631e98f66eaa94fe65c,0x211011000111,[.raw 2 0x3d75fd5 21 0x53305300a2c0220021b021a040e140f0139020c04]⟩,⟨2,0x328adf8bca11b93115473c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x340fc61dcb7f8d6d15172,0x1210010000111,[.raw 2 0x1df7fd5 25 0x136020c0405390a380a2f0620041d021c0218021704111913]⟩,⟨2,0x67c91102cc725b265181a,0x1001010200111,[.raw 2 0x1f77fd5 14 0x130020c0200060139020a020606]⟩,⟨2,0xfe92203774e0583ebbd3a,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013702]⟩,⟨2,0x15cff60b5347e64e7f934,0x110101211001,[.raw 2 0x35ddd7d 14 0x139020a02060200080130020c04]⟩,⟨2,0xca7f394555e90edf76e08,0x1010200110,[.raw 2 0x3f77fd7 14 0x130020139020c020a020602000a]⟩,⟨2,0x147fcff00ea4e3b33df4c,0x1001020111001,[.raw 2 0x1f7f57d 31 0x13702643664324b304b2f642d012a04260390241420141b0a110a0e029319]⟩,⟨2,0xab3e55fdc6635d223f02,0x1010200111,[.raw 2 0x3f77fd5 14 0x1300200040139020c020a020608]⟩,⟨2,0xb4995b341921111e854ac,0x11010200111,[.raw 2 0x3d77fd5 31 0xf360a3505330a310530052b061d041c06180616081528170139020c020606]⟩,⟨2,0x48ead49ff685a2231f8e4,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a04012e020004]⟩,⟨2,0x12707daac19ca05421e5d2,0x110021000111,[.raw 2 0x35fdfd5 32 0x1360206044b3964381937193432320129042864241e1d641814170a1402de19]⟩,⟨2,0x212ae5683fefdaabb567c,0x110020000111,[.raw 2 0x35fffd5 29 0x1360201fa3903db32192e192d092701265a1e64180386175a1109c915]⟩,⟨2,0x7b306cafa0ec6a83830b6,0x110101010121,[.raw 2 0x35ddddd 25 0x536053505330a240221041d021902110a0c0a020f15013802]⟩,⟨2,0x493e07a98a0067f6b736,0x11011200111,[.raw 2 0x3d75fd5 27 0xa350f3305321930061f0a1c021b021a0419101537150139020c04]⟩,⟨2,0x130bfbf6ed602935d3e5ec,0x110101001120,[.raw 2 0x35ddf5f 29 0x12d021e391e371e361e351e310129181d161a18190c1801b40c019117]⟩,⟨2,0x115a6bf3b4a3307f63a52e,0x1001120111000,[.raw 2 0x1f5f57f 32 0x4b3964381937193432320129042864241e1d641814170a1402de190136020604]⟩,⟨2,0x8a3b25d8de2fa1b240332,0x1001010101020,[.raw 2 0x1f7777f 25 0x138020536053505330a240221041d021902110a0c0a020f15]⟩,⟨2,0x8926b92f562c954b17ab0,0x101101211001,[.raw 2 0x375dd7d 31 0xa310f2f0f2b0521011e0d1c011b021a06170113061205113c190135020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5721.length) := [(0x1b8c1f61cac0d4a1b31990,12,17),(0x2b5c61cc96f7136c5099e8,12,25),(0xa391488273f86489649ba,12,38),(0xc4ff6129a424e20623e28,13,29),(0x250ee71bb01044e4f0e540,14,14),(0x33fc562f61de6b6e6f2cda,14,56),(0xc55dadebf664689325102,15,45),(0x1db6af5658ffb0a5093d90,16,24),(0x127cf79e5257d4f656a636,16,45),(0x5773e7a7cc77c33b58c72e,16,51),(0x65160a2a78ec3f30af8c8,17,53),(0x2c80684fd3a2609068973e,17,57),(0x1aa22662d6e6d06ee09510,20,24),(0xb252c714de996a909ba7e,20,50),(0x29f96564430e421babc624,21,57),(0x8806c1178f37145a9ff28,22,22),(0x17788e8385bf2d0112024,22,24),(0x4f2edf370810c8bf3a66d4,22,53),(0x8b92027e40bf7fc3ec180,22,54),(0x3950935dc4d16f5a3ee10,22,56),(0x7107f978ae60f0f4c56ae,22,57),(0x3ca2894d2a0fddc81c33c,23,29),(0x1674e0c8a2c3c7f862dd2,23,40),(0x38ff1e32954ad679dc7ed2,23,50),(0xe98dd590c24aafc4e8a6c,23,53),(0x9013e29a1273461154b0,24,40),(0x91f9ba6d8d0f9c7a9c8,24,41),(0xf6f099c1011f168e629b4,24,53),(0x20cf06a8d0b91669a5cf78,24,54),(0x274208b6bb05f09c18df82,24,56),(0x187956d1fa604cf6ac0104,25,29),(0xd5192c97cdf8875571de4,26,29),(0x1b7716d10a74be792a6fa8,26,54),(0x79b3f809ea59a0fbfb5a08,26,57),(0x69ae7b73dfb92073ef720,27,29),(0x210d1c7235d4960bfde18,27,57),(0x1163328d3b07b1a968368,28,49),(0x17d2890a9a6d01c50870f4,29,31),(0x14cd8d014c7aa9fe6fe1c4,29,33),(0x280f158e1a372adcb98ba,29,38),(0x58ebe38be4da7827b14,29,39),(0x1d7af60a682c47b369c422,29,47),(0x184b0c01178934091ce712,29,50),(0xe1527e5585426ca79c962,31,50),(0x21c52a2ab36e62f12e44b8,31,54),(0x857a60521aa9d10007c07c,32,36),(0xb0b751911dc0e4971b42,32,42),(0x11df2a7148c0afcb3b27e6,32,45),(0x49828a9f80eabbc8c1f44a,32,57),(0x9b5a2fc9ea9d9c519a78,33,33),(0x1c3409c3cb5f021ce2668c,33,45),(0x1578a91dabaf429b4823c,33,52),(0x1c1042ee2e7303c79feb5a,33,54),(0x3cc44a1feb24f41a137c0,36,38),(0x32607b3cca1d3c1a92431,38,49),(0x23b5a0ec71eb97482edfd,38,57),(0x84fa6a44d7c9a28432a18,39,45),(0x3a0d7e5f5ac4099ac48b9,39,53),(0x48262d25d0962d9175c33,40,49),(0x14a1f4433f8155c61be926,40,51),(0xc7b0e30426259e915713,40,55),(0x126ba10e3c81e3135401a,41,51),(0x10a9a1849928e05bb0166,42,48),(0x341d93ed8b7d6671f6f41,42,53),(0x2456345007e1a3d5174e98,47,54),(0x3a8e9c891d84ba29d7531a,48,53),(0x2d36d772eb052f0aae59c,48,57),(0x480880c30a448867ac798e,50,52),(0x78eeb3756e75e41154fe2e,52,52),(0x52e8f3dffdd45f9b02b92b,54,56),(0x3f2bc9c363368c4f422f0d,55,55)]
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
theorem conclusion : AffineWireTree.Solves t5721 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5721

namespace W113Vega13.C00.N5725
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5725
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5725.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4967aba,0x110012000111,[.raw 2 0x35f7fd5 15 0x13801350134012f0206020b013602]⟩,⟨2,0x57e07a3,0x1110020001111,[.raw 2 0x15fff55 31 0x1340223382d36233514321931322f052e052b012828240820041d1418411b]⟩,⟨2,0xabd582e,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b020f370a340a320531142f01280a23041d0416040e140c2d17]⟩,⟨2,0x1a3f1ac,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x544644,0x1110010001211,[.raw 2 0x15f7f75 10 0x1340201380136013006]⟩,⟨2,0x9a97bdb,0x110101011201,[.raw 2 0x35ddd7d 8 0x133020130020c04]⟩,⟨2,0x5eb9733,0x1010120101100,[.raw 2 0x1ddf75f 23 0x139020533053205310f2f0a2b022102190218040d1413]⟩,⟨2,0x3c30b34,0x1001010100210,[.raw 2 0x1f777f7 8 0x130020c04013302]⟩,⟨2,0x7b9177b,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,0x52ec9db,0x1211011000011,[.raw 2 0x1d75ff5 27 0xf370a340a320531142f01280a23041d0416040e140c2d17012b02]⟩,⟨2,0x1171ef7,0x1001010110021,[.raw 2 0x1f775fd 10 0x131020c020406012d02]⟩,⟨2,0x2b63526,0x101021010011,[.raw 2 0x377ddf5 23 0x533053205310f2f0a2b022102190218040d1413013902]⟩,⟨2,0xc363d1,0x1010010100120,[.raw 2 0x1df77df 23 0x135020c040f360a3405310a2f052b0421041d02180f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5725.length) := [(0x22645,0,0),(0x44eef,0,1),(0x44b95,0,2),(0x44ced,0,3),(0x44b26,0,4),(0x44afd,0,5),(0x44bdf,0,6),(0x44be8,0,7),(0x44d1d,0,8),(0x44ec9,0,9),(0x44ba1,0,10),(0x44edb,0,11),(0x44c98,0,12),(0x226a7,1,1),(0x449ae,1,2),(0x44cb6,1,3),(0x44ccd,1,4),(0x44f98,1,5),(0x44c1a,1,6),(0x44ced,1,7),(0x448dc,1,8),(0x44c36,1,9),(0x44a78,1,10),(0x44d4c,1,11),(0x44b95,1,12),(0x22992,2,2),(0x44c66,2,3),(0x44c00,2,4),(0x44dac,2,5),(0x44a3e,2,6),(0x44def,2,7),(0x44e0f,2,8),(0x449bb,2,9),(0x44cc7,2,10),(0x44db6,2,11),(0x449e7,2,12),(0x63b7e4e,2,29),(0x22584,3,3),(0x44e0a,3,4),(0x44f12,3,5),(0x44ce4,3,6),(0x44a07,3,7),(0x44c4d,3,8),(0x44a27,3,9),(0x44b35,3,10),(0x44dc6,3,11),(0x44a4b,3,12),(0x28088be,3,40),(0xca00cafa,3,43),(0x134ab334,3,53),(0xbf2d7ad9,3,55),(0x224e6,4,4),(0x44dd2,4,5),(0x44bad,4,6),(0x44a67,4,7),(0x4503d,4,8),(0x44d97,4,9),(0x44c88,4,10),(0x44cbb,4,11),(0x44aa5,4,12),(0x223c3,5,5),(0x44e8a,5,6),(0x44a3b,5,7),(0x44ed1,5,8),(0x44ac5,5,9),(0x45003,5,10),(0x44ef8,5,11),(0x44e9d,5,12),(0x2259e,6,6),(0x44e09,6,7),(0x44ce2,6,8),(0x45090,6,9),(0x44b08,6,10),(0x449b6,6,11),(0x44f37,6,12),(0x22745,7,7),(0x44db0,7,8),(0x44ffc,7,9),(0x44dba,7,10),(0x44ab9,7,11),(0x44d72,7,12),(0x225ed,8,8),(0x449c6,8,9),(0x44d1b,8,10),(0x44b12,8,11),(0x44d22,8,12),(0x227bd,9,9),(0x44e53,9,10),(0x4496c,9,11),(0x44f52,9,12),(0x2fd93e7e,9,52),(0x22543,10,10),(0x44a1e,10,11),(0x44d88,10,12),(0x29f284d7,10,24),(0x1ba8c52a,10,36),(0xedafa98f,10,49),(0x2de685d6,10,52),(0x2286a,11,11),(0x447c5,11,12),(0x22672,12,12),(0x4925c04,12,50),(0x21a83e,14,29),(0x44c4740,18,53),(0xde73d26,22,36),(0x169622,22,40),(0x15f53ac5,22,43),(0xfab4904,22,47),(0xada057,24,29),(0xcb66d3,24,40),(0xd8a190,24,43),(0xff0b2c4,24,45),(0x9a51dd,24,52),(0x1755aab6,24,53),(0x4aa6b83,24,55),(0xd82695,24,57),(0x15cad74e,29,45),(0x1fd45291,29,46),(0xa8f4e47,29,47),(0xf4eef8a,29,48),(0x802409e,29,50),(0x535fcbcf,29,51),(0x2d78cf,29,52),(0x9da71b9,29,54),(0x124f27,33,38),(0x264a94b,33,40),(0x15ee5069,33,43),(0x92ffe65,33,55),(0x7768e4d8,35,56),(0x5b8ec1,36,50),(0x1cd2a283,36,53),(0x96d8e259,36,56),(0x1cc3cdb,40,51),(0x1437f053,43,45),(0x318602c7,43,49),(0xa8bbd21,43,53),(0x5c2d66a2,43,54),(0x135609d,43,55),(0xe850d83,45,52),(0x5a9fd8a7,45,53),(0x36870608,45,56),(0x19f7db96,45,57),(0x2b3be9b,47,53),(0x14693e1b,47,56),(0x321e83f6,48,52),(0xdccfe48,48,57),(0x48283f22,49,50),(0x1d1bab38,49,53),(0x6170a83,50,52),(0x23a15db4,50,56),(0x313c1004,51,53),(0x3db0378,51,55),(0xf1db0f9,52,52),(0x40413376,52,56),(0x8d83e3,53,57),(0x66a5806,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1d4c6,![28,-11,-26,-7,40,16,17,-3,-34,-27,-7,6,-4]),(0x2abbe,![14,23,-40,10,35,15,8,-32,-28,-29,-15,19,2]),(0xd8d6fd3,![0,0,1,-4,0,2,-2,-1,0,0,-3,1,-1]),(8443,![40,-25,-9,-8,12,4,-9,24,-19,7,2,-10,8]),(0xd5cb4,![16,10,-14,-6,40,-15,8,-7,-23,-12,-7,16,6]),(0x193dbd,![0,40,11,8,-27,-29,-7,10,-17,14,2,18,9]),(0x732f8,![34,-24,-3,40,-1,-8,-4,37,-18,-9,30,-7,-11]),(0x16b120,![0,1,-40,-13,-2,-6,27,17,-6,40,8,-38,35]),(15545,![3,2,0,-15,-8,-25,40,-13,18,-10,35,4,-23]),(0x803cb76,![4,0,-3,-1,4,-1,1,0,-3,-1,-1,2,-1]),(0x371b9,![40,1,-29,-7,35,-11,9,2,-34,-5,-14,24,-12]),(0x18e1be,![5,-27,-7,-18,2,40,-6,-3,4,-1,-17,-19,-24]),(0x3aea2c6,![1,-1,1,2,-1,0,-3,4,-2,2,0,-1,0])]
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
theorem conclusion : AffineWireTree.Solves t5725 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5725

namespace W113Vega13.C00.N5726
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5726
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5726.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x174449cb32e55c9a6d9ede4,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b0205390a370f3405320531052f0a2e0128041d0216060e2817]⟩,⟨2,0x1621e4abe8cd690de1527e8,0x110012000111,[.raw 2 0x35f7fd5 15 0x13801350134012f0206020b013602]⟩,⟨2,0x7d6230d39070a189784028,0x1110020001111,[.raw 2 0x15fff55 37 0x134024b3901963802843602c535193202932f0f2e072801c8241020241d7418101702d41b]⟩,⟨2,0x1e5c9c28deef9648e3ad2c,0x1110010001211,[.raw 2 0x15f7f75 10 0x1340201380136013006]⟩,⟨2,0x2d946cb647a5ab5060608a,0x1110010001121,[.raw 2 0x15f7f5d 23 0x134020f3605350a30052e052b0a240221061d02191413]⟩,⟨2,0xbd19b25a2990526e96a8bc,0x100100211100,[.raw 2 0x37dfd5f 31 0x12b020a3919371e36143514340a32233102280621021902160e150a003c1b]⟩,⟨2,0x421fe1074a4bc1c987042c,0x110010200111,[.raw 2 0x35f7fd5 30 0x73387335028934028931732b062a032950234a200e1a1e0d02fc17013602]⟩,⟨2,0x1f2c844fabbd4239adcd7ce,0x1001010101120,[.raw 2 0x1f7775f 14 0x136013401300601390224020a06]⟩,⟨2,0x7619cb4a2f804136b2bea8,0x110101011021,[.raw 2 0x35ddd7d 14 0x1390224020a0203080130020c04]⟩,⟨2,0x993d4cb16b93b9d7372372,0x110101011201,[.raw 2 0x35ddd7d 8 0x133020130020c04]⟩,⟨2,0x7ac4ab871678ce174d0a58,0x110101010021,[.raw 2 0x35dddfd 14 0x1390224020a0601360134013006]⟩,⟨2,0x181e382710704878a4e29c,0x1110010201110,[.raw 2 0x15f7f57 40 0x1939193732364b3503c23401af32192e01e12b02280827058a233222781005ee1b01380136013106]⟩,⟨2,0x4ec326188beea2bd7d7bcc,0x1011011200011,[.raw 2 0x1d75ff5 31 0xa3919371e36143514340a32233102280621021902160e150a003c1b012b02]⟩,⟨2,0xa42632b15dcb2634dd2f8e,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,0x13f33f83e824919db2543d6,0x101001010021,[.raw 2 0x377ddfd 29 0x1390205370f3614350a34053228240421021804170616061408103719]⟩,⟨2,0x45834775fcf150c1545f2,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x438ac790675508ed9f7512,0x1211011000011,[.raw 2 0x1d75ff5 27 0x5390a370f3405320531052f0a2e0128041d0216060e2817012b02]⟩,⟨2,0x8098f095af66bf65579e3e,0x1101110200,[.raw 2 0x3f5d5ff 10 0x1380136013006013402]⟩,⟨2,0x716b5656dc6101f1d08062,0x1110101000120,[.raw 2 0x15ddfdf 10 0x1370201310204020306]⟩,⟨2,0x1beaf59dcc2a82053728ce,0x101101210001,[.raw 2 0x375ddfd 31 0x283832310a2f052e052b01260820061d0418081310124b1701360135013406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5726.length) := [(0x5795c1efe528a4c0327406,3,38),(0xf6a2e98758a27209f05754,3,40),(0x19b8fa7a8fa2e394b43ff9c,12,18),(0x15f53941a1a77d3354ecd6e,13,49),(0xa625f30f43db759a38daee,13,52),(0x346b16613b6889b6ac7b758,13,56),(0x14af6faf99e450c64865250,13,57),(0x11a3b038a4b3560bf54b454,14,36),(0x36dc3e90e96104af7d8c38,14,52),(0x113e1b59c327268d56cb760,14,53),(0x1c597454bc3c42ab2164b22,15,57),(0x6cc0b77fbc1c9c9023004,16,56),(0x1c86449690c16416f0b9ba,17,43),(0xa6275b085e425f34eb3074,18,43),(0xb14d1c80face5d1400063c,18,54),(0x1d8893bdfa3384409a8ac44,20,55),(0xad29cdbd00d97d66512924,22,32),(0x5bd5d5ff58e0abc95feb54,22,35),(0x152dba4cacc39ba7e551ce,22,38),(0x242b1eef1bb6f29fcbef66,22,39),(0x2615cf6145bbe2cc8e676a,22,40),(0x1116580d06257f98215767a,22,43),(0x79577c6ac9c58d96a3eeb38,22,49),(0x2eb55b6433c3ab063a3a5bc,22,53),(0x1408a696bc5a8c7596787fe,22,55),(0x391cf443ab46c883bebd26a,23,50),(0x92576572363c7eb94c5178,24,31),(0x5387a97c43b6fb890f91e8,24,40),(0x2b785883c21eb0143986804,24,45),(0x22d5344f8e8faa61e52e0b4,24,46),(0x22f1134ad95e6a5fc7fd03a,24,52),(0x3efd3b909eab1e80b40e5c4,24,53),(0x1b4377f568a4c219fd84596,24,55),(0x26dd36ef59df20c4d5c182c,25,49),(0x102e27a8ac33d94816bf966,26,52),(0x61dfad0f65b4dfd5cf2c90,26,57),(0x5a245a775ecd26175a1a888,27,36),(0x2170adffe6f253651c8210c,29,36),(0x4d6f7e5440728ebff12139a,29,47),(0x453861d4b1bd8ebfb96d8be,29,50),(0x37e7653f3b7660cae540e6c,29,56),(0x1b3bc3227c2b6b12e65709c,30,56),(0x2983adba51e564a6540ac98,31,52),(0x4ddfeb957302301f7dba522,31,53),(0x32f7a4e826494eb687a2fe0,31,56),(0x9bebff313ef423d146f88a,32,43),(0xc47d091016731249c06242,32,49),(0xdd86f23adefe78c56a86c,33,40),(0x15684a9650f074b1ce7acb2,35,43),(0x67b78a8c17460953badb2e,36,40),(0x1104003ea1878d49f49b8,38,45),(0x6d04d9df4884c5288e0ea5,38,49),(0x1b5eafed31e82ce67491c4,38,51),(0x41f2e5cb5a275a930486d4,38,53),(0x3672de872edc5c64ad2ed5,39,45),(0x1fb95bb68f02f908eaca30,39,55),(0x3ff9152a28b354c9418189,40,45),(0x3f0697faec1134f84f0049,40,49),(0x18a7cc522b1ff9d0e7860c,40,50),(0x89b67a28e4ef6ee9acd46e,40,51),(0x3dac83f5eda5982985368b,40,54),(0x8f3b19219ae7236263d,41,49),(0x62d1f9c1234c24f13441dd,41,56),(0xaad8c5286b58d33e9aed481,43,43),(0x4d1f4530b5cc0f52da04669,45,45),(0x1cbd0073ee72b8e29f6bdc5,47,50),(0x1bff006972589b850dacaf3,47,52),(0x1071d51ee32007f0163e062,47,53),(0x90fabc043800e5b1f450d5,48,53),(0x32b147441cd345d6f9c65f,49,50),(0xf1801c84224f9b84fd0c1,50,50),(0xa39e96f1f2e2432537ab618,52,52)]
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
theorem conclusion : AffineWireTree.Solves t5726 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5726

namespace W113Vega13.C00.N5729
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5729
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5729.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x244ce,0x1210010000111,[.raw 2 0x1df7fd5 25 0x13a022d381e36322f322b01261220121d0a1c081708117815]⟩,⟨2,0x20df4,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13a02013602]⟩,⟨2,27175,0x1110020000111,[.raw 2 0x15fffd5 31 0x13a02193823360a35373328323c31322f0f2d0128322416201a180417551b]⟩,⟨2,0x20619,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,88910,0x110101011201,[.raw 2 0x35ddd7d 8 0x133020130020c04]⟩,⟨2,68665,0x110101011120,[.raw 2 0x35ddd5f 17 0x1e32052d1e2b012716213c0b0131020c04]⟩,⟨2,37197,0x1110101011021,[.raw 2 0x15ddd7d 14 0x139013801330224020a0a013002]⟩,⟨2,5804,0x110101000121,[.raw 2 0x35ddfdd 12 0x13701330131060138020404]⟩,⟨2,0x1c1b5,0x1010101120,[.raw 2 0x3f7775f 14 0x138013301300601390224020a06]⟩,⟨2,0x21952,0x1101001010021,[.raw 2 0x177ddfd 30 0x1390228385a352d310f2d02285a2422210e200e1f141802161e1401aa19]⟩,⟨2,87259,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,16326,0x1001010111020,[.raw 2 0x1f7757f 12 0x13802040401370133013106]⟩,⟨2,23,0x101101010021,[.raw 2 0x375ddfd 27 0x53905370531052f052b0221041d021802170f1301360135013406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5729.length) := [(6671,0,0),(13705,0,1),(13481,0,2),(13193,0,3),(13566,0,4),(13847,0,5),(13434,0,6),(12981,0,7),(13624,0,8),(13379,0,9),(13294,0,10),(13746,0,11),(13289,0,12),(6667,1,1),(13479,1,2),(13499,1,3),(13377,1,4),(13271,1,5),(13741,1,6),(13885,1,7),(13801,1,8),(13564,1,9),(13675,1,10),(13469,1,11),(13743,1,12),(6721,2,2),(13578,2,3),(13694,2,4),(13542,2,5),(13591,2,6),(13359,2,7),(13569,2,8),(13491,2,9),(13507,2,10),(13696,2,11),(13545,2,12),(6391,3,3),(13132,3,4),(13962,3,5),(13653,3,6),(12975,3,7),(14330,3,8),(13320,3,9),(13133,3,10),(13590,3,11),(13219,3,12),(0xd6894,3,49),(6543,4,4),(13456,4,5),(13788,4,6),(13790,4,7),(14104,4,8),(13515,4,9),(13517,4,10),(13272,4,11),(13564,4,12),(6601,5,5),(13629,5,6),(14381,5,7),(13394,5,8),(13776,5,9),(13887,5,10),(13222,5,11),(13871,5,12),(6688,6,6),(13233,6,7),(13188,6,8),(13493,6,9),(13472,6,10),(13668,6,11),(13405,6,12),(6044,7,7),(13709,7,8),(13211,7,9),(12921,7,10),(14062,7,11),(12944,7,12),(6214,8,8),(13730,8,9),(13747,8,10),(13582,8,11),(13659,8,12),(6730,9,9),(13384,9,10),(13627,9,11),(13377,9,12),(0xb760c,9,36),(0x226525,9,53),(6627,10,10),(13744,10,11),(13247,10,12),(0x25fb7,10,24),(0x2c7fcb,10,49),(6639,11,11),(13696,11,12),(6635,12,12),(2077,14,29),(0x3cdef,14,36),(0x21c9d,14,53),(0xf2075,15,51),(0x24b50,16,51),(9695,18,53),(3724,22,40),(0x5a2f1,22,43),(0x2da6c,22,45),(7673,22,47),(49921,22,53),(20955,22,58),(25967,23,29),(45791,24,24),(1533,24,36),(17382,24,40),(0x9140e,24,45),(98247,24,50),(63192,24,52),(0x35fd5,24,53),(0x397e9,24,54),(0x6a83f,24,55),(0x54ba3,24,56),(0xba622,29,47),(54110,29,49),(0x3994d,29,50),(0x109709,29,51),(0x2d8a2,29,54),(0x4df0a,29,55),(0x23ed0,29,57),(35442,32,49),(18394,33,40),(19201,36,45),(0x8427d,36,48),(77764,36,51),(40010,38,49),(3319,38,51),(842,38,58),(36775,40,45),(9977,40,48),(40060,40,49),(79596,40,51),(52270,40,53),(5333,40,55),(48227,42,53),(0xbf59c,43,43),(0x68013,43,45),(22468,43,48),(0x6cb60,43,49),(0x9eaee,43,53),(0xdaed0,43,57),(0x9dca6,44,49),(0x1aac14,45,45),(0x79de6,45,49),(0x139c74,45,51),(24171,45,52),(0x1e48bc,45,53),(0x33e15,45,58),(0xfc0d2,47,51),(0x6bb5d,47,53),(0x6e9ee,49,53),(0x6bc1c,49,56),(66394,50,51),(0x8a74c,50,58),(0x6e180,51,56),(0x26f35,52,58),(0x44941,53,58),(0x360b1,55,58),(0xece8f,56,58),(0x100d07,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x18f22,![1,0,-1,-2,4,0,2,1,-1,-4,-2,-2,1]),(538,![3,-13,5,-24,-29,-6,17,16,40,-2,0,-13,3]),(899,![17,-8,2,24,0,-22,4,40,-15,11,19,-13,17])]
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
theorem conclusion : AffineWireTree.Solves t5729 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5729

namespace W113Vega13.C00.N5730
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5730
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5730.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2c313,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x27492,0x1110012000111,[.raw 2 0x15f7fd5 12 0x1350133012f040c08013a02]⟩,⟨2,86196,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13402013a02]⟩,⟨2,95231,0x110101011201,[.raw 2 0x35ddd7d 8 0x133020130020c04]⟩,⟨2,0x1aaeb,0x1010101120,[.raw 2 0x3f7775f 14 0x138013301300601390224020a06]⟩,⟨2,18528,0x1110101011021,[.raw 2 0x15ddd7d 14 0x139013801330224020a0a013002]⟩,⟨2,73756,0x110101000121,[.raw 2 0x35ddfdd 12 0x13701330131060138020404]⟩,⟨2,42122,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,0x265f4,0x1101001010021,[.raw 2 0x177ddfd 34 0x13902413a643802cf353231552b062801e6245e213c1f1a18081706166c1404971b]⟩,⟨2,38495,0x1001010111020,[.raw 2 0x1f7757f 12 0x13802040401370133013106]⟩,⟨2,2480,0x1211011000011,[.raw 2 0x1d75ff5 31 0x53905380f370a3405320531052f0a2c0128021d02190216060e2d1b012b02]⟩,⟨2,6728,0x1011011200011,[.raw 2 0x1d75ff5 29 0x5390a3705360a3505320a310a2e012804210416041514001e19012b02]⟩,⟨2,2165,0x101101010021,[.raw 2 0x375ddfd 39 0x323a01963919374b31018c2f322b022a0196243821561d421806130a1202fc1b01360135013406]⟩,⟨2,25913,0x101101011021,[.raw 2 0x375dd7d 19 0x538052f0421021d021802120a0d0135020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5730.length) := [(1312,0,0),(2831,0,1),(2652,0,2),(2689,0,3),(2715,0,4),(2746,0,5),(2539,0,6),(2492,0,7),(2686,0,8),(2577,0,9),(2649,0,10),(2494,0,11),(2612,0,12),(0x1565e9,0,52),(1426,1,1),(2627,1,2),(2374,1,3),(2970,1,4),(2603,1,5),(2626,1,6),(2713,1,7),(2307,1,8),(2362,1,9),(2530,1,10),(2647,1,11),(2655,1,12),(1398,2,2),(2571,2,3),(2343,2,4),(2596,2,5),(2717,2,6),(2750,2,7),(2658,2,8),(2643,2,9),(2693,2,10),(2850,2,11),(2548,2,12),(0x19f910,2,52),(1581,3,3),(2758,3,4),(2921,3,5),(2656,3,6),(2675,3,7),(2352,3,8),(2845,3,9),(2740,3,10),(2637,3,11),(2575,3,12),(1562,4,4),(2867,4,5),(2490,4,6),(2161,4,7),(3054,4,8),(2309,4,9),(2670,4,10),(2393,4,11),(2879,4,12),(1534,5,5),(2481,5,6),(2506,5,7),(2331,5,8),(2552,5,9),(2719,5,10),(2574,5,11),(2698,5,12),(1383,6,6),(2735,6,7),(2885,6,8),(2878,6,9),(2708,6,10),(2647,6,11),(2583,6,12),(1376,7,7),(3034,7,8),(2803,7,9),(2659,7,10),(2664,7,11),(2576,7,12),(1235,8,8),(2596,8,9),(2373,8,10),(2984,8,11),(2780,8,12),(1688,9,9),(2974,9,10),(2609,9,11),(2511,9,12),(0x17215d,9,53),(1416,10,10),(2597,10,11),(2679,10,12),(0x35c4c,10,24),(18198,10,58),(1390,11,11),(2608,11,12),(1419,12,12),(0x9ff08,12,24),(94801,13,51),(6032,14,24),(0x904f9,14,36),(0x63eb3,14,53),(0x5506d,15,51),(0x262f9,18,53),(1151,22,40),(0x60947,22,43),(0x246b0,24,35),(19559,24,40),(0x29eee,24,52),(0x913b3,24,53),(0x6501d,24,55),(0x3168c,24,57),(0x2026f,25,52),(0x1b914,26,52),(0x1abb8,27,53),(0x9b4aa,29,47),(19067,29,48),(0x1e97b,29,49),(0xd0641,29,51),(0x328e3,29,55),(0x4f007,29,57),(0x2a4e0,29,58),(25002,33,40),(54856,33,43),(0x94473,36,51),(0x8d6c8,36,52),(24102,38,49),(86417,40,49),(0x1ba68,40,51),(69457,40,53),(324,40,57),(63845,40,58),(10815,42,53),(0xaa20d,43,43),(0x9824d,43,45),(0x364c4,43,48),(0x49607,43,49),(0x6137d,43,51),(34903,43,53),(0x30dd8,43,55),(8693,43,57),(0x16c9ce,43,58),(0x36820,45,45),(86221,45,47),(0x7916a,45,51),(0x225ab7,45,53),(19054,47,49),(0x159f50,47,51),(0x55ed8,47,52),(0x79af3,49,50),(0x2be7d6,49,53),(37355,49,55),(0x61683,49,57),(0x58356,50,51),(25762,51,52),(0x14709d,51,53),(0xfa8dd,51,55),(0x2ca55,51,56),(0x9d96e,52,52),(0x63617,52,53),(0x23f92,52,57),(0x1123cb,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(416,![11,6,-11,-7,40,6,-6,-1,-18,-27,-10,-5,11]),(30371,![1,0,1,-4,-1,-1,-1,1,4,-2,-1,0,1]),(68955,![1,0,1,-4,3,2,-1,-3,-1,-4,-1,1,4]),(342,![13,-7,-10,4,40,33,-16,-29,-40,-2,20,-3,13]),(1678,![13,-9,-8,-8,40,3,0,8,-33,-14,-9,4,10]),(399,![6,-9,-10,40,-3,23,2,-2,-25,21,19,-17,-14]),(814,![3,9,-21,-22,15,-30,24,5,4,40,26,-22,14])]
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
theorem conclusion : AffineWireTree.Solves t5730 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5730

namespace W113Vega13.C00.N5733
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5733
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5733.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1fddf3d8bfcbdd0138,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13a02012b02]⟩,⟨2,0x3852dbefe9ae67ca888,0x110012000111,[.raw 2 0x35f7fd5 12 0x1350133012f020c08013602]⟩,⟨2,0x3a017a96ba40f5618c8,0x200100111100,[.raw 2 0x3fdf55f 21 0x12b020a3b19370531142f01280a230416080d2d11]⟩,⟨2,0x47b3d25e19e0877d44,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xa796e817cf07a5a848,0x1011011200011,[.raw 2 0x1d75ff5 29 0xf3b05381e370a360a3505321e3102281423082106190a153719012b02]⟩,⟨2,0x701e81051ac84a4998,0x1110010001121,[.raw 2 0x15f7f5d 23 0x134020f3605350a30052e052b0a240221061d02191413]⟩,⟨2,0x59b8c44db6588e1370,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a04012e020004]⟩,⟨2,0x20738759645e490c334,0x1001010100210,[.raw 2 0x1f777f7 8 0x130020c04013302]⟩,⟨2,0xbc91ff8f29a83425d8,0x110101011201,[.raw 2 0x35ddd7d 8 0x133020130020c04]⟩,⟨2,0xad79f71fc4fbee02c4,0x110101011120,[.raw 2 0x35ddd5f 17 0x1e32052d1e2b012716213c0b0131020c04]⟩,⟨2,0x6323e5bc0072af3d68,0x1001010111020,[.raw 2 0x1f7757f 12 0x13802040401370133013106]⟩,⟨2,0x1f729c4b4fb3bae5f28,0x10120101100,[.raw 2 0x3ddf75f 19 0x139020a2f052b022102190218040d140c0f0f]⟩,⟨2,0x10fe5c1d47ed058be70,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xd9c1da2c00ea666018,0x1211011000011,[.raw 2 0x1d75ff5 21 0xa3b19370531142f01280a230416080d2d11012b02]⟩,⟨2,0x3b56f44853ab4cda74,0x1011011020011,[.raw 2 0x1d75ff5 8 0x132020004012b02]⟩,⟨2,0xb7899c608d56b6156c,0x10110201100,[.raw 2 0x3dd7f5f 23 0x139020537052f052b1423041d021a02190212140c0f13]⟩,⟨2,0x14b2b107a9c5a047b60,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,0x75c6fbf7224dcd2018,0x110101000121,[.raw 2 0x35ddfdd 12 0x13701330131060138020404]⟩,⟨2,0x14ab5d2ce050bbe0da8,0x1001010120010,[.raw 2 0x1f777f7 12 0x1320131012b020c08013302]⟩,⟨2,0x7be3e7a1579408a970,0x1101021010011,[.raw 2 0x177ddf5 19 0xa2f052b022102190218040d140c0f0f013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5733.length) := [(0x3f3957dc88b498ba0e0,13,50),(0x4a0cd010b00ed5749f2,13,59),(0xc30ac9cbf41eb86610,14,24),(0x59044995c0506fd31c8,14,47),(0x37d82cf467062e1fd0c,14,55),(0x22887a66b3b600a5dc,14,59),(0x8b5dbd03a6a7e8937c,15,51),(0x211bb03d5889ed26328,16,51),(0xa46616b3570c5fe567c,17,43),(0x45ae7e6930d28e643bc,17,55),(0x2d0eadde23783e22c6c,18,54),(0x2b3351f5fc2d0bd018,20,43),(0x578982958a126ef5fd8,21,49),(0x38849a925e052b6a428,22,36),(0x2831c859cbfc6fabef8,23,29),(0xd23a128ec6223e3b8,24,28),(0x2170ad0b9d4fc659690,24,29),(0x63feee8b3b8a539ef8,24,40),(0x254b1e8f53c4d5ff120,24,43),(0x7e4a6906f1bfaa4c574,24,49),(0x20e07560025aeb01ae4,24,52),(0xc1c0bbfe3fee1ab3378,24,53),(0x639367666d8b8171478,24,55),(0x3dcab8538420df4f9b4,24,56),(0x957bf1cf90c20cb87fe,24,59),(0x19576d659f7ae2f7e80,25,29),(0x19f0b11fc7928d7474,25,40),(0x2dee4dcb240d094140,25,49),(0x65238f74e4329119bc4,26,52),(0x15641a3b9a4c24cd2ec,27,55),(0x1805ab0fb497d586f52,27,59),(0xfd0869d43a63613968,29,31),(0x122692ada90e127ccb0,29,33),(0x99df81b7ca25ec20848,29,45),(0x39eeba0da0579662e5c,29,47),(0xf07861f7b3819c6204,29,55),(0x145a75f302d2d167fb0,29,58),(0x27231fe4a7e9b28d0d0,31,53),(0x75b914c73ade41ed070,31,59),(0x510f9fbb39bdf721bb0,32,36),(0x3b7d79114bcca6a174,33,40),(0x156ad76adb7c8e2dcb4,33,43),(0x475dd9c6d91f7052590,33,52),(0x2237f231a8b729375bc,33,53),(0x5dcb820fb7efde0ab4,36,40),(0xa9a68e4a4be3d8f6cbc,36,53),(0xe217e7de24ee9aecfe,38,49),(0x299d6e784aa1f693a2,38,59),(0xd8805530cb396202b1,39,59),(0x15259dfcefc1b48603e,40,51),(0x390a9c1c5d3365f476,40,59),(0x3b792852dab42f440a,41,49),(0xae8c24a3035f4ef556,43,43),(0x7480fd0e9e66b1f809a,43,45),(0xb3efd7b9370dfc3536,43,54),(0x3b678e7fd53d85c2828,45,54),(0xe4d0270041cd0e26256,47,53),(0x5121e02e92ff16579fc,47,59),(0x3b852676e66479dd744,48,48),(0xb3933f48cb04dff720,48,57),(0x314f82e877d01e75c2c,50,50),(0x43aeee314375860a5cc,50,52),(0xb9f45c84c25e9b484ee,51,53),(0x763a7aae21c091d3c64,51,55),(0x8b6f2d3c5692961f5ac,51,57),(0x51d9ea10ec43a2301e4,53,57),(0xf4a14baad4eabf7c338,54,54),(0x107adcda6c3eac8054a,54,56),(0x9b23151245d559ca378,55,55),(0x140ff975a2c99ee1745c,55,57),(0x6f45ca9c0d0979b210f,55,59),(0xb5180745ec3dbb7ecde,57,57)]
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
theorem conclusion : AffineWireTree.Solves t5733 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5733

namespace W113Vega13.C00.N5734
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5734
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5734.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x75239ada7eb2c7109bc,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b020a3a0a380f370a3405310a2f01280a23041d040e040d2d17]⟩,⟨2,0x5595286f11e1282948,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x5592c9dbc944cc953e0,0x1001010200110,[.raw 2 0x1f77fd7 16 0x130020c04013b01380133020a02000a]⟩,⟨2,0x2526e4874f61e7a6e00,0x1001010200111,[.raw 2 0x1f77fd5 16 0x131020c020206013b01380133020a08]⟩,⟨2,0xf8268af9fe66751b48,0x1210010001111,[.raw 2 0x1df7f55 8 0x13402013b020904]⟩,⟨2,0x287afb123ba9b770358,0x110012000111,[.raw 2 0x35f7fd5 17 0x13b013a013501340133012f020d013602]⟩,⟨2,0x185d5634e682517dbb2,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13a02012b02]⟩,⟨2,0x2fd2b520eb525566b00,0x110101011201,[.raw 2 0x35ddd7d 8 0x133020130020c04]⟩,⟨2,0x17482912c194947e38,0x1211011000011,[.raw 2 0x1d75ff5 27 0xa3a0a380f370a3405310a2f01280a23041d040e040d2d17012b02]⟩,⟨2,0x2563579917368ff798,0x110101011120,[.raw 2 0x35ddd5f 17 0x1e32052d1e2b012716213c0b0131020c04]⟩,⟨2,0x7545a4b41234c501c,0x100100111200,[.raw 2 0x37df57f 6 0x12b02013a02]⟩,⟨2,0x438de16a9cafe39ab30,0x10120101100,[.raw 2 0x3ddf75f 19 0x13902053b0a2f0221021a0218040d140c0f0f]⟩,⟨2,0x8487d199c92d6306f0,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,0x33265f6bcb4aeb7140,0x1101021010011,[.raw 2 0x177ddf5 19 0x53b0a2f0221021a0218040d140c0f0f013902]⟩,⟨2,0xf4be429ccf766d9d26,0x1011011200011,[.raw 2 0x1d75ff5 31 0xf3a05381e370a360a3505321e31022814230821061906160415371b012b02]⟩,⟨2,0x4b142f1545b93a25990,0x110101000121,[.raw 2 0x35ddfdd 12 0x13701330131060138020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5734.length) := [(0x1cdf7118703f47865d68,3,50),(0x13c33c2835686dafabe0,9,56),(0xfe807b69d75aa34f8a0,10,47),(0x3ff2294934d4b056640,13,50),(0x451f85812134788280,14,29),(0x11e23f7e84c188bc13a0,14,36),(0x91722f0b93fb2183060,14,45),(0x8288cd4a7847c8bfda0,14,49),(0x158e447fbddaa8cb68f0,14,52),(0x55b2009d8a696315db8,14,56),(0x44392c7d499b108c930,16,24),(0x8006f39290159c6b018,16,51),(0x1e5c2690566cf528d90,17,43),(0x11c3ea742126bc13e60,17,56),(0xaf089797e50b21e3a0,22,24),(0x1621b5f77ecb0ae941a0,22,36),(0x17be93eca2b735c0220,22,45),(0x4c161792115c4464128,22,47),(0xd36bab3393710e2cf48,22,56),(0x5733cf7ba88cf2eb520,24,29),(0x272d6ed1501bf33340,24,39),(0x817e3cfb95f8867d50,24,40),(0x4ac0f0fdf45d1f5e9c8,24,45),(0x47d6e63fe212eb0e978,24,49),(0x6a225d522989b768190,24,52),(0xda0186b525605f4c4d0,24,53),(0xfe94e60e6a636ba3a18,24,55),(0x94ab40cd03dca300ad8,24,56),(0x7eb21321f95043a8c8,24,57),(0x96321a6ff7b55f83770,26,43),(0x9184002e59293b93330,26,50),(0x8091ef4df18ad6a0260,26,52),(0x636111af92d7b552a8,29,40),(0xeb362f16a80b9e0ae38,29,45),(0x6b1f1afb88f753e2c88,29,47),(0xdc91bd65d176e14f18,29,50),(0x33f0b69dfff85da9a0,29,52),(0x2e6794986fb591e0e10,29,55),(0x1b6622f84aa1c87ed0,29,56),(0x132b611a084c5b90b28,29,57),(0xcb08065430615cdd600,29,58),(0x53e534343c988ab5f62,31,43),(0x46ca785e4e0f57b6a70,33,52),(0x3431faca9660497e200,33,53),(0x19d22105b3842153500,33,55),(0xd0e5752eb60d819d018,36,51),(0x1ab4edac1cc2727afea8,36,53),(0x1b3b4204ba79122200,38,49),(0x81901a8c5c3ac45744,38,56),(0x1767f8be6affa5b284,40,50),(0x379333d2e95bc731050,40,51),(0x4f95bfe6f9ed467a30,40,54),(0x2175a226af351273e19f,43,43),(0x1305d6885348c7e944b,43,46),(0xc511fc7003b2877cccd,43,55),(0x11a70b373b6eed27507d,43,56),(0x1a8d5149334fd3af59e,45,45),(0x2c7469068e708d6a044,45,48),(0x1297c8f4bc378d12bd24,45,55),(0x123e431478f02c6defb0,47,50),(0x531dd39d940d93ad02c,47,52),(0x65b6ba14353f87ecc70,47,53),(0x5a663a663f2263fdbd0,48,52),(0x3d118a1c35a6b892b4c,48,53),(0x88f5a15f8e924a2c674,48,55),(0x100ff67bb98097e038d8,48,57),(0xb2a9398b4a9720b0b8,49,53),(0xed00693295eb3efc7e4,50,51),(0xeb8e5417d66e3757910,50,52),(0x1bea9bb460400e00bb44,51,57),(0x7a53b2ad240b65642fe,52,52),(0x5ca9af27d5cbf2e4f4a,54,54),(0x131336d71434938ee45e,55,55),(0x1be408fceafb6fdbd1d8,55,57),(0x147449f0b1d5c47e3128,57,57),(0x3b7e0b5ab7f84f9aa0,57,58)]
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
theorem conclusion : AffineWireTree.Solves t5734 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5734

namespace W113Vega13.C00.N5735
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5735
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5735.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x302548ed60c35ecac257670,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110131020c04]⟩,⟨2,0x83eb2142407e96d76f90c8,0x110101011201,[.raw 2 0x35ddd7d 8 0x133020130020c04]⟩,⟨2,0x18f1cfde2d7888bc5b27a98,0x110101211000,[.raw 2 0x35ddd7f 35 0x2d3a0a380f37143623350a321e2d0428282310211420061d06197d1b0130020c020006]⟩,⟨2,0x18d3a3c1c83986938d8b9c0,0x1001120111000,[.raw 2 0x1f5f57f 42 0x1e13a04a638193401c83201291d2805bc2401961d461a03cc1814170a140c8e1901350133012f020c08]⟩,⟨2,0x31c151379ce8b74af8ec7b0,0x1120111000,[.raw 2 0x3f5f57f 33 0x143a0f390a380f330f320f310a2f041d021c0c180217281701350133012f040c08]⟩,⟨2,0x96c07ff188f234993fa5900,0x110201000111,[.raw 2 0x35fdfd5 40 0x137013301310601e13a04a638193401c83201291d2805bc2401961d461a03cc1814170a140c8e19]⟩,⟨2,0x3590e65b85e34f5600a7a78,0x1001010200110,[.raw 2 0x1f77fd7 29 0x130020c04053a053705360a35053101280a2308210220021214001917]⟩,⟨2,0x3f93bbffddd9491125dbfa4,0x1001010100120,[.raw 2 0x1f777df 14 0x130020c04013a0132012d040008]⟩,⟨2,0x5fb682d6e3ee800b3fcd32c,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b020a380f370a340a3205310a2f01280a23041d080e14002d17]⟩,⟨2,0x47390a6e77a16f532ada8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x197283407fb0f0d6b5ae39c,0x110021000111,[.raw 2 0x35fdfd5 42 0x1350133012f020c0801e13a04a638193401c83201291d2805bc2401961d461a03cc1814170a140c8e19]⟩,⟨2,0x109291c3cec985b4ce44f4,0x1110021000111,[.raw 2 0x15fdfd5 33 0x1350133012f040c08143a0f390a380f330f320f310a2f041d021c0c1802172817]⟩,⟨2,0xab5cf2e901c5838560a6e4,0x110012000111,[.raw 2 0x35f7fd5 12 0x1350133012f020c08013602]⟩,⟨2,0xcc846c496c6df03ac72250,0x1210111001,[.raw 2 0x3f7757d 31 0x193a0a3905380f342d330a326431022810210a1d22180c1702166e1b013702]⟩,⟨2,0x3df49d729d968dea2c342e0,0x110101010021,[.raw 2 0x35dddfd 18 0x13a013701330132013102000c0138020204]⟩,⟨2,0xe57000cb4ac5b51b9a2bc8,0x110101011021,[.raw 2 0x35ddd7d 14 0x13a0132012d0400080130020c04]⟩,⟨2,0x86e3a715c3bf972ae0364,0x1011010200111,[.raw 2 0x1d77fd5 27 0x5350a22021d021802160215020e0a0c0a000f13013a0133012e06]⟩,⟨2,0x1e7b7012b4772c609e97068,0x100100211000,[.raw 2 0x37dfd7f 22 0x13a02012a01290128012701261421141a461501af11]⟩,⟨2,0xb066d4d3a31360e945b468,0x201100111000,[.raw 2 0x3f5f57f 14 0x13a02090401350133012f040c08]⟩,⟨2,0x516ee9c3ae1015ba2b5164,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xf47ecda6b8e00bd8f4be50,0x10120101100,[.raw 2 0x3ddf75f 19 0x139020a2f052b022102190218040d140c0f0f]⟩,⟨2,0x36beab3327bd3d1a03c7fc,0x1001010120010,[.raw 2 0x1f777f7 27 0xf3a05350a3205310a30021d021a02190218020d280c1917013302]⟩,⟨2,0x83c288aaf195aee49344e8,0x1001010200011,[.raw 2 0x1f77ff5 24 0x131020c04012a012901280127012614214620141a01af11]⟩,⟨2,0x14221757d5f1afb2d3bb4ac,0x1011010200011,[.raw 2 0x1d77ff5 14 0x131020c020a060133012e012b06]⟩,⟨2,0x5235ed0c2649c1f197037a0,0x100100121000,[.raw 2 0x37df77f 10 0x13a0201320202020006]⟩,⟨2,0xd387a10d90504dfba10340,0x1001010110021,[.raw 2 0x1f775fd 25 0x53a05350531021d021a02190218020d140c0a000f15012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5735.length) := [(0x1cc94fc7e0165c2c550ce0,13,13),(0x37df67f8d6535b3a94b7c20,13,14),(0x1f328008f63adcf8d3c0b70,13,24),(0x422e564dc26bac89983c418,13,29),(0x356cd167fd2d7323572fed8,13,33),(0xbceb2b06ee8c2ce5e5abd7c,13,47),(0x12d3c3eed0e24d6bd223938,14,20),(0x40ec5d513904d72de30b6c,14,39),(0x105650b141d0e935cff5b11c,14,52),(0x78a84f27c90c6316e7dbec4,14,56),(0x16f94525ff2db9c4f676468,15,24),(0x28276e982608292666479c,17,58),(0x737be20c92f36e0954a5c,19,50),(0x1d4fd579d6c2df3503d9d38,21,22),(0x82bb5a020ff99b73458e88,21,53),(0x14e1c0b641f31bbeebb4d58,22,22),(0x3a78d099026df1bdbd65870,22,24),(0x3ff2f692a2b17cb2cdf9ee0,22,53),(0x1ccb6248e4b25b7dc932e8,23,40),(0x602966a55a0e21022259734,23,50),(0x7d26b3bd82e543e3f483808,23,53),(0xf2a3a0e5860a637bf24b30,24,29),(0xf041ffd6706eb3a3780c5c,24,38),(0x6c95b8665d458ade565228,24,41),(0x10435a7ed4b61ffd18dcd0ec,24,58),(0x6e4bfaedd0c5d86875c720,26,53),(0x3e6b38740f4136f9bdca500,26,56),(0xa074913613fec9b5f8e641c,26,58),(0x2db4d66f155e615bfe07970,27,29),(0x1786be0c78390109e205530,27,50),(0x55a7ef73c768aedab2264a4,27,53),(0x6e93a86faa5f7401a1af3e4,27,58),(0x692c87c9b5cbde58df92d4,28,53),(0x1330a08cb914b5104dd2a18,29,31),(0x18a397337e1e18f4e049d98,29,55),(0x298cbe7a02921e34bf2f54,30,53),(0x30547a01e78bf9c7c64251c,31,52),(0x6a5d67915570a9c181ec04,32,57),(0x693d0bc240ec70ee37b0cb0,33,33),(0xad1964a473a0352054ff89c,33,52),(0x863a976762bc3917477224c,33,55),(0xa79d2053db7d34ae24a4c54,33,58),(0xcf8c1a76c839dba4d6b176,38,45),(0xcd073e2a74f99553f7f014,38,55),(0xce0b0b8b6aef5ee0f08944,38,56),(0x2623da1c2103a0dcce9eaa6,38,58),(0xce596f8acc0078221adaea,39,50),(0x1c4ab8a6bf1fdaa450302ea,39,51),(0x416e321834478a26f1a04c,39,52),(0x1430482893a9552e94c26a,39,53),(0xbf1ed6ba749756c0f662c8,39,55),(0xb80251a9ce949d1530fc16,39,57),(0x8c538a28371acae78082d,40,40),(0xac99122a85564d514969dc,40,47),(0x13072b38c84afe10f651243,40,50),(0x408cb8c5750a8d08542fc74,40,51),(0x2bc24d66ca923c95465223,40,54),(0x20e75d562d3d0d2d91e90b,40,57),(0x15e78678e26fa41d0667c8,41,50),(0x1d86608ae7279886aa367d8,41,51),(0x24dc17de809e21c21a4714e,41,54),(0x353b6a5897632cbefaef10,42,48),(0x10df456a0bfd10c6d8c3f70,42,53),(0x1b2e141ecb4fb44edd6eba,42,58),(0x8c9f784c6eae58326880312,52,52),(0x8c1f2d9e27ff9b7c2545534,57,57)]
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
theorem conclusion : AffineWireTree.Solves t5735 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5735

namespace W113Vega13.C00.N5738
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5738
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5738.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1dcf7,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x202df,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,45808,0x110012000111,[.raw 2 0x35f7fd5 12 0x1350133012f020c08013602]⟩,⟨2,32826,0x1110010001121,[.raw 2 0x15f7f5d 23 0x134020f3605350a30052e052b0a240221061d02191413]⟩,⟨2,0x3883b,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1360201350133012f020c08]⟩,⟨2,0x3226d,0x1001010121000,[.raw 2 0x1f7777f 25 0x1390205380a350a330a2b14240421061d0419060e0a0c1915]⟩,⟨2,88163,0x1001010100210,[.raw 2 0x1f777f7 8 0x130020c04013302]⟩,⟨2,21098,0x110010200111,[.raw 2 0x35f7fd5 37 0x3903501fa34643364314b2f02c52b0a2a0229032801fa231e1d320d03c20004bf1b013602]⟩,⟨2,0x1a519,0x1010010101120,[.raw 2 0x1df775f 25 0x13601350134060a380f2f052b0a240221061d02190a0c1411]⟩,⟨2,13489,0x101101011021,[.raw 2 0x375dd7d 33 0x14390a380f360f340f311e2f0f2d0a2410210a1d061802130612321b0135020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5738.length) := [(26367,0,0),(51925,0,1),(51697,0,2),(51818,0,3),(52547,0,4),(52820,0,5),(52003,0,6),(51233,0,7),(51845,0,8),(51815,0,9),(52137,0,10),(52160,0,11),(52203,0,12),(82988,0,45),(0xbdb93,0,52),(26409,1,1),(51824,1,2),(53043,1,3),(52104,1,4),(52287,1,5),(51990,1,6),(51480,1,7),(51538,1,8),(51660,1,9),(51804,1,10),(52133,1,11),(52228,1,12),(26106,2,2),(51959,2,3),(51934,2,4),(51744,2,5),(52048,2,6),(52657,2,7),(52231,2,8),(52322,2,9),(52001,2,10),(51912,2,11),(51879,2,12),(0x34918,2,45),(26744,3,3),(51679,3,4),(52269,3,5),(52231,3,6),(51246,3,7),(51512,3,8),(51479,3,9),(51828,3,10),(52251,3,11),(52066,3,12),(0x477503,3,57),(26281,4,4),(52453,4,5),(51784,4,6),(51550,4,7),(51810,4,8),(51744,4,9),(52280,4,10),(52159,4,11),(51988,4,12),(0x19556,4,49),(26609,5,5),(51911,5,6),(50987,5,7),(51132,5,8),(51139,5,9),(52466,5,10),(52299,5,11),(51967,5,12),(0x114c7f,5,56),(26165,6,6),(52172,6,7),(52228,6,8),(52204,6,9),(51938,6,10),(52057,6,11),(52294,6,12),(0x33d4d,6,57),(26652,7,7),(53159,7,8),(53140,7,9),(51781,7,10),(51700,7,11),(51664,7,12),(26307,8,8),(52594,8,9),(52140,8,10),(51995,8,11),(52369,8,12),(26281,9,9),(52128,9,10),(51961,9,11),(52336,9,12),(26021,10,10),(52001,10,11),(51723,10,12),(0x6b9c4,10,25),(0x47a4d,10,47),(0x23ea81,10,51),(0x94434,10,56),(26049,11,11),(52056,11,12),(26165,12,12),(45068,12,31),(0x384541,12,45),(28243,12,47),(0x8733b,12,51),(0x13fb14,12,52),(0x257ac0,12,54),(0x1be0c5,12,55),(0x1ad524,12,56),(0x199f0,15,56),(40714,16,56),(0x359de,17,56),(0x24346,18,56),(0x524b4,18,57),(0x31bc0,19,56),(0x3b48e,22,36),(76733,22,43),(0x19697,22,53),(0x2d5ab,22,56),(0x8b036,22,57),(0x821a7,24,53),(8165,25,29),(5860,25,40),(32456,25,49),(0x3a7f5,27,49),(55275,29,29),(11852,29,47),(44140,29,48),(0x1d163,29,50),(51308,32,56),(0x3c8e2,33,36),(11938,33,40),(41417,33,56),(0x2184ae,34,36),(0x514379,35,56),(0x148f2f,35,57),(0x291eed,36,43),(0x83f57,36,45),(0x122262,36,49),(0x137f32,36,51),(0x441813,36,52),(0x185bc8,36,53),(0x8f8470,36,54),(0x32d454,36,55),(17268,38,49),(4345,38,57),(14391,39,57),(41110,40,43),(41475,40,51),(64084,40,53),(6556,40,55),(54021,40,57),(0x6f6cd,43,45),(0x24adfe,45,51),(0x236894,45,53),(0x46042,46,57),(11873,49,50),(0x14c280,49,51),(0x1372bf,49,53),(0x5b023,50,57),(85914,51,52),(0x2e4d6,52,52),(0x572e2,52,53),(0x320b6,52,54),(72541,53,55),(0x1aa4c,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1074,![17,17,-13,22,12,33,-4,-40,-26,-26,3,7,1]),(518,![8,-36,7,11,-40,35,36,6,-1,-1,1,-5,0]),(525,![23,-26,-5,-40,22,17,-9,-1,2,2,12,-1,-3]),(47,![20,4,-18,-2,0,-11,17,-13,14,14,-14,4,40]),(328,![15,-4,-4,5,-3,-19,-1,40,-32,-32,37,14,33])]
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
theorem conclusion : AffineWireTree.Solves t5738 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5738

namespace W113Vega13.C00.N5740
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5740
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5740.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x6ae13e0edb5e463186fd6a,0x11011000211,[.raw 2 0x3d75ff5 16 0x13a013601350133012f0a012b020c04]⟩,⟨2,0x5c6c31fb0e70e2a742a3bc,0x1011011000211,[.raw 2 0x1d75ff5 10 0x13a0133012e06012b02]⟩,⟨2,0x85014872f6acccd86d66fe,0x112010000111,[.raw 2 0x35f7fd5 10 0x13a012c012b06013602]⟩,⟨2,0x16c053fb629ca8662309eb6,0x110012000111,[.raw 2 0x35f7fd5 12 0x1350133012f020c08013602]⟩,⟨2,0xbd1bead939133df6d63e1e,0x1012010000111,[.raw 2 0x1df7fd5 33 0x13a02193701af36323201962f192d01e12b0128032701263223141d281c02c519]⟩,⟨2,0x2b4fdd253f83b8d8b6fc002,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b020a3a05350a340f2f0a2e0a2d01280a23061d040e020d280c2d19]⟩,⟨2,0x12be1c02ebc8212f302c73e,0x100100121100,[.raw 2 0x37df75f 8 0x12b020132020004]⟩,⟨2,0x13981dc4f123bbbe689eb0,0x110210000111,[.raw 2 0x35f7fd5 29 0x413a0a3914350534232f322b01285024061f0a1d0210040f4619013602]⟩,⟨2,0x107afad57ad96135b05fe9a,0x1110010001121,[.raw 2 0x15f7f5d 23 0x134020f3605350a30052e052b0a240221061d02191413]⟩,⟨2,0x14920c5f20c3d58ed184d36,0x1010100210,[.raw 2 0x3f777f7 8 0x130020133020c04]⟩,⟨2,0x1c134e657512f2251d3c38,0x1001010100210,[.raw 2 0x1f777f7 10 0x13a012e012b06013302]⟩,⟨2,0x1028eee5f03f9baf92bd48a,0x110101011201,[.raw 2 0x35ddd7d 10 0x13302013a012e012b06]⟩,⟨2,0x732e9fef0d237727461990,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13802012c02]⟩,⟨2,0x14d6c9fd77f613275fe94fc,0x1001010112001,[.raw 2 0x1f775fd 8 0x137020c04012d02]⟩,⟨2,0x8c625e7f74ab505b9e4d64,0x1001010110021,[.raw 2 0x1f775fd 31 0x53a05380537053405320a310a2b0a240a22021d0619020d140c191b012d02]⟩,⟨2,0x47474b13dc954989326eca,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x196f9d2c6ae04b5390f7ef2,0x1211011000011,[.raw 2 0x1d75ff5 29 0xa3a05350a340f2f0a2e0a2d01280a23061d040e020d280c2d19012b02]⟩,⟨2,0xac63606b5f15aa2db3b348,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020137020c04]⟩,⟨2,0xc6761274c7b9e7f774a6d8,0x110101001120,[.raw 2 0x35ddf5f 31 0x12d02053a05380537053405320a310a2b0a240a22021d0619020d140c191b]⟩,⟨2,0x1ed00682f6ad5bc1d18d7e,0x101021000011,[.raw 2 0x377dff5 27 0x12f020a3a053805370f360f3505340a33053214240217080f1e17]⟩,⟨2,0xe431e924e7e1d42f2182e8,0x10010101120,[.raw 2 0x3df775f 30 0x137013602350134012d020b0a380f2f052b0a240221061d0219320c1411]⟩,⟨2,0xc1ff226b7f567e716e3c62,0x101101010021,[.raw 2 0x375ddfd 25 0xa380f2f052b0a240221061d02190a0c141101360135013406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5740.length) := [(0x12512704d12c78f2c19e416,12,38),(0x2a0dd0effcac4c7ab4fafc,12,39),(0x3a21e51c1dd8944dc354e0,13,29),(0x3cd3522ef21cf3a1d6d8e58,13,58),(0x1409c967e28f5d007a5c0d8,14,47),(0x166f4f13ce226c54885a218,15,56),(0x1c0d8f2572673cc53667194,16,24),(0x14fc91e95bef0743ed5a75c,16,51),(0x6ec4a04652144bde42d45c,18,50),(0x18519ec8f170d49f73bbd30,18,54),(0x767370def4a835e5baf224,20,36),(0x13914635e37dbd68d124602,20,50),(0x2e46472464259ab03344efc,21,53),(0x17f383fe70d603cdea92230,22,36),(0x116b88eb3b8fd46ac15d770,22,47),(0x559a7bd79324bbfb48b428,22,50),(0x327e3300f0e48b48d1a79e0,22,53),(0x634df1c9c1de3e23878f1b0,22,55),(0x34978509b5089ee0f0f7840,24,49),(0x2db2a32804e50f95ad73f36,24,58),(0x425a3647b318180f605aad4,25,29),(0xa837944aae599d05fa662,25,40),(0x1d3b9091faad806660d6550,25,54),(0x1692965300bc329ddc0adf6,26,52),(0x3d2298e48549088319124d0,27,58),(0x39feb39706b9128b23bf7e4,28,36),(0x14688a3f34c9e02283c4eda,28,53),(0x563eb7974a2aaa502a534c,29,32),(0x2a9954b7a6d2c80e3a6b390,29,33),(0xd4e1b80d48c09edbd7632,29,38),(0x2372a5042366d0e9cb8c38a,29,43),(0x68df5003c3fb530bc5f0bca,29,47),(0x48a87d9179935917c9685a,29,50),(0x344f093b92da963e98a198a,31,45),(0x83c1cd8e1086d4102dfa38,31,52),(0x5fb80efa7827654985e5c28,31,53),(0x32d7b3a23c8a0934da6ac2c,31,58),(0x5664dc0f975429fb6192a0,32,32),(0x8b86e5f9e8d3ef01f910e48,32,43),(0x540fa7ab0dd09fb970ee846,32,53),(0x89d75959862d7e6f8fc0ab8,33,36),(0x417c130a91c64f5079dbbfe,33,45),(0x29bfdc6197c28dd24393e5c,33,50),(0x3042827613645c32d3aef48,33,52),(0x66ee30fd641cc79feaf5f6,36,38),(0xb111985320f4b981ed5fea,36,40),(0xb7c4eb7607116049e27060,36,41),(0x8301c96935c6c147375c9a,36,42),(0x130628246a27e5708b16181,38,45),(0x15e6323db0af34fd7cc3b0c,38,49),(0x1da890b3ff13e3b6c3ba56,38,54),(0x780b01c07c2bda6d046404,38,58),(0x42a2b96a1cf85e675c0ae9,39,45),(0x385122eb36e7ba211a67f2,39,47),(0x4eb7cb38d51e047e644acc,39,54),(0x568c51cae11f04c7aa3656,39,58),(0x689b64e92c2f2ca9a5b246,40,47),(0xe0959345cace3d19e6c532,40,50),(0x1cbae00ebfc8b728b88a89f,40,51),(0x118e7249c25cffd27d625a,40,53),(0x3b865ee9d4d23a13723e54,40,54),(0x94ab9f8214120c38383c8b,40,55),(0x46c860ccb9287a39cac37a,41,55),(0x6c461b0c3c56e53a9cf3a7,41,58),(0x1506635271ac8082f6c6c1,42,55),(0x1bea2066da807eda75749ad,43,43),(0x6374c0bd7fc8bdb06f092a0,47,58),(0x3002e7edd58aa53b8e3c744,49,55),(0x9e9e764dc22e98180b71ecd,52,52),(0x747895953d78f1aa8ce1b8,53,55)]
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
theorem conclusion : AffineWireTree.Solves t5740 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5740

namespace W113Vega13.C00.N5741
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5741
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5741.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x17ca395a4fca8c0d28,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1c7cd0d275b48cffc,0x1110010001121,[.raw 2 0x15f7f5d 25 0x13402053a05380a3605350a30052e0a240221061d02191415]⟩,⟨2,0x1172b09fff21c71244,0x110012000111,[.raw 2 0x35f7fd5 12 0x1350133012f020c08013602]⟩,⟨2,0x1635369bb11c0ff128,0x1001010200110,[.raw 2 0x1f77fd7 12 0x130020c04013a020a020006]⟩,⟨2,0xe3344b0d8c9062918,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13802012c02]⟩,⟨2,0xd6012fb803ac5d84,0x1011010200110,[.raw 2 0x1d77fd7 14 0x1380135012c020c08013a020004]⟩,⟨2,0x5790e3354228ac74c,0x1011010200111,[.raw 2 0x1d77fd5 29 0x2933802ac351931092901280a1d64166e0e640c04a60004a615013a02]⟩,⟨2,0x181daf73a3e3e3698,0x1010121001,[.raw 2 0x3f7777d 12 0x1370201390132012b020c08]⟩,⟨2,0x3b185200ef10608f4,0x1010111002,[.raw 2 0x3f7757f 8 0x137020139020c04]⟩,⟨2,0xb80146df9426f358,0x1010112001,[.raw 2 0x3f775fd 8 0x13702012d020c04]⟩,⟨2,0x9ff8e5e837452fec,0x1001010112001,[.raw 2 0x1f775fd 8 0x137020c04012d02]⟩,⟨2,0x73ae2a49e01d7ab48,0x110101011201,[.raw 2 0x35ddd7d 8 0x133020130020c04]⟩,⟨2,0x4fedc6fcc22b6d3b4,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x6fd555e1791213fdc,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020137020c04]⟩,⟨2,0x17d6b64aa6cf74124,0x110101001120,[.raw 2 0x35ddf5f 27 0x12d020a380537053505340a31052b0a24021d0419040d140c1417]⟩,⟨2,0x38c8849fca5732424,0x1011011200011,[.raw 2 0x1d75ff5 27 0x1939053605350a3205310a2e01280a23041908160a0c2317012b02]⟩,⟨2,0x90225bd41d99f7a9c,0x101101010021,[.raw 2 0x375ddfd 25 0xa380f2f052b0a240221061d02190a0c141101360135013406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5741.length) := [(0x2392a3f68168c1338,12,25),(0x10d212be4550944848,12,26),(0x3991f45bdd20f2c78,12,38),(0x82e4feb8122daefbc,12,40),(0x99911bba60e0bbc08,13,29),(0xb4cdc7a75eafd94e0,13,49),(0x1ef62f75dc8f2e70,14,29),(0x41421be1225da2ae40,14,36),(0x27e1d943dc5f9ac254,14,45),(0x376dc26778212acac,14,47),(0x2774dbe779ad8565c,14,49),(0x23ef31bbf057572e28,14,52),(0x17c9a1a760cd645458,15,36),(0x1d11108982f7ee8bfc,16,56),(0xa7240b5874f95dc8,20,47),(0x19221b5bb0da197ca0,20,50),(0x18d95215e5a9218e8,20,55),(0xf075bbe9cb4881310,20,56),(0x674e5f0258db4969c,22,50),(0xdd979bdadf164a5d8,22,53),(0x9ba0638d7be445f88,23,29),(0x15c688eaf432d5c80,24,24),(0x1b20de62802ac6d58,24,29),(0x3f25f4bd0c89ba6060,24,36),(0x1a0a9015a41cb93ff4,24,45),(0x5ce9478152bbac9460,24,49),(0x96a0a3a6100ea00ec,24,50),(0x1f3449cd659184e6d8,24,52),(0xae0dd2338c17de350,25,29),(0x9bd9adc8097177158,25,36),(0x21f87980184bd878,25,40),(0x1d58bacaec1df9998,26,36),(0x2c9dd35d69b08b0186,26,52),(0x3fcec936dae784230,26,56),(0x2d2139d4f0202c20f0,27,36),(0x42745dc661bdfbac8,29,29),(0x226773394ef355fcbc,29,47),(0x1604c44612a553ec10,29,50),(0xa7fb1915c975f80c8,29,51),(0x8afdb896796a560ac,29,55),(0x50e281b7e51d1e59a,31,52),(0x35ae53c1fe4e9b7d64,31,53),(0x8fa33a7bed22d2b74,32,43),(0x1b54fa08e5206f94b0,32,53),(0x4080c4fa9f5daef88,32,56),(0x5beaf6bd27451da918,33,36),(0x57f4f92cfd5da5d5c,33,45),(0xf7d909066b01dfdf2,33,52),(0x18ea43f073524c0598,33,56),(0x6943b373f7fc98ef4,36,38),(0x22934f79fee51f75e4,36,43),(0x51ef7f5470585b2f24,36,51),(0xb6f887d98cac595c0,40,51),(0x7a61cccdc09a8015c,40,55),(0x3f9e5354d84cd4e0e,42,53),(0x126eb418af934915a7,43,43),(0x211eab7cf1b2b5c50a,43,45),(0x271a80b5774ba4940,43,53),(0x3bb0c1ed1d88e5f65f,43,56),(0x18fd4dec103c5afdce,45,45),(0xac4399f7daabec9c,45,48),(0x45360e102027e1795,45,52),(0x35b8f0d733aa92de2c,47,50),(0x1af9f3d3eb912b27bd,47,52),(0x13bad51d0e1600a2fa,48,52),(0x126811983720624ac8,50,50),(0x30025d6e9dd2cde67d,50,52),(0xd454317841e547cbc,50,54),(0x977db00b10b5c418a,51,53),(0xb20610d08b54f09a5,52,52),(0x58138f348400f22336,53,55),(0x1f229b36005f9e436f,54,54),(0x2df8988844bd1a44e9,54,56),(0x677a8c345d3a1f6f69,56,58),(0x1e9561a924a2e2f2a9,58,58)]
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
theorem conclusion : AffineWireTree.Solves t5741 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5741

namespace W113Vega13.C00.N5742
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5742
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5742.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x11bd7377f755df7e32,0x110101011021,[.raw 2 0x35ddd7d 25 0xa380537143605350f34052b0a240421061d14130130020c04]⟩,⟨2,0x1d6d3f89db54b4103c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xc80b45a2895914672,0x1001010100120,[.raw 2 0x1f777df 25 0x130020c040a380537143605350f34052b0a240421061d1413]⟩,⟨2,0x994415ce2383dd9a0,0x1001010200110,[.raw 2 0x1f77fd7 25 0x130020c040538053714240a2302210220021c0412140a1413]⟩,⟨2,0x5267ce47ebb93d128,0x110101211001,[.raw 2 0x35ddd7d 25 0x538053714240a2302210220021c0412140a14130130020c04]⟩,⟨2,0x230193fa8b0d5573e,0x1001010200111,[.raw 2 0x1f77fd5 16 0x131020c02020601380136012b020a08]⟩,⟨2,0x32f7689ba5094c1be,0x100100211100,[.raw 2 0x37dfd5f 28 0x12b0202933802933619351931092901280a1d64166e15640c04a615]⟩,⟨2,0xb479dddda8adec00,0x110101011201,[.raw 2 0x35ddd7d 8 0x133020130020c04]⟩,⟨2,0xb675cee1f6e723c,0x1010200111,[.raw 2 0x3f77fd5 16 0x13102020401380136012b020c020a0a]⟩,⟨2,0xdb70899e1861a778,0x1010100120,[.raw 2 0x3f777df 25 0x130020a380537143605350f34052b0a240421061d280c1415]⟩,⟨2,0x2917501bfa8700380,0x1120111100,[.raw 2 0x3f5f55f 23 0xa37053002210220021e021d021b0a1819110138020c04]⟩,⟨2,0x157caf356780ebe662,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x97bdf66283e5c4a16,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1208b48499b8e5aaec,0x1011010200111,[.raw 2 0x1d77fd5 27 0x5350a22021d021802160215020e0a0c0a000f1301380136012b06]⟩,⟨2,0xb7c8d51c4ead250f2,0x110012000111,[.raw 2 0x35f7fd5 8 0x138020204013602]⟩,⟨2,0x822ced925fb177db6,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020137020c04]⟩,⟨2,0x2b47acabd4f694498,0x101101211001,[.raw 2 0x375dd7d 31 0x5370531052f052b0321011e051c011b02170113041203111e190135020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5742.length) := [(0x2ab4b9b4f0d065ef00,12,21),(0xfc56eecff29d09e8d4,12,26),(0xe4da753112cf2da6c,12,28),(0xc6fe3337c3dd8add2,12,40),(0x2e89fa40f20f94bde,13,49),(0x8b2a0d5eba2980c0c,14,14),(0x73a15adfd3f0766f9c,14,36),(0xb9f4bb6fbe3cebe9a,14,45),(0x201b2158fdb6c2d53a,14,49),(0x2d5a48666bb85da00c,14,56),(0x12683441a113a916a,16,51),(0x3cce747b3acc4f18,20,50),(0x50ef229822816bda5c,22,36),(0x5274f8abb35d23aba,22,50),(0x105fbde4da41bbbd8,22,52),(0x4006ea5f0afd7513c0,22,53),(0xde7e2e7e6ad5f2342,22,56),(0xc8ec83f8db7d97930,23,29),(0x15f552d40c81d556a,23,53),(0x1357d0769a8a5d9678,24,29),(0x10729310de355be570,24,34),(0xff7d301bdc700d1aa4,24,36),(0x1e20717e5cfc995c6,24,40),(0x436ac96554e38a1884,24,43),(0x65aec6f5af7d95ec3e,24,49),(0x3f2082590c50c0ef6c,24,50),(0x89a499189c55964f20,24,52),(0x3ff8fed9dbac99a234,24,53),(0x95eb5b38d8c8411bd8,24,54),(0x10126e1efd733c164c,24,55),(0x4f3b0706cb00e327b4,24,56),(0x1b1e46b84c7d6274b8,29,29),(0x2b8cba01d93eaaf34,29,33),(0x59a34248979227a590,29,36),(0x200c60d32ba6487678,29,47),(0x1b9b3493b85f28ecfe,29,49),(0x2fa8bd1d1df6a67388,29,50),(0x882b52b96648f82d02,29,52),(0x71b141d0f8ff0b05ee,29,54),(0x51b39153150b1999ca,29,55),(0x79a3d66a4a8ba32454,32,36),(0xaa7ed046ee67671358,33,36),(0x219cd76223b81125a0,33,52),(0x8905af80f424bd655a,34,51),(0x495bd05d7c3892982,36,38),(0x7d990f7a4a327684ba,36,51),(0x549409cd139dcc14f4,36,53),(0x20462e5fe9163568a,38,45),(0x9d26bcd4d67f2863,40,50),(0xa145515ed5c137afe,40,51),(0x16f98ac9655923631,40,54),(0x4ebc38fc0b0e50cb8,40,55),(0xd1784526f3fa2c2f,42,43),(0x3b3f3441a9fe306cc,42,53),(0x7d82842db543ed1dcc,43,43),(0x24a3618ac62ec26165,43,45),(0x3cd02bee3028d92676,43,48),(0x7cd79d2ca253ce009,43,49),(0x23bf20f3520610d089,43,51),(0xb894b990e4f2271b30,43,54),(0x8c401797f65112b560,45,50),(0x57d96cdffdf2f36e07,45,51),(0x681129d44a71013b59,45,52),(0x291c1bda7a02e058f5,45,53),(0x11989c5b4d0c32e880,45,56),(0x3ea22d9119bc84e34,49,50),(0x27f63d4d94eadad595,49,51),(0xc73920f45b5cd61d11,49,53),(0x1a9f0510eca66faaa1,50,52),(0x34784e3e40426de8fc,50,55),(0x9aebf68efbbe2e43a4,51,53),(0x7d82842db543ed1dcc,52,52),(0x93dd912c626dc453f7,52,55),(0x19779f7630fbb31d4d,53,54),(0x585fcd7cea21a39220,55,55)]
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
theorem conclusion : AffineWireTree.Solves t5742 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5742

namespace W113Vega13.C00.N5746
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5746
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5746.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x24f66,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1f74b,0x110101011201,[.raw 2 0x35ddd7d 13 0x13302013701360130012e0209]⟩,⟨2,0x192f5,0x110020000111,[.raw 2 0x35fffd5 22 0x138027d32192e192d7d2b012804270a186417029311]⟩,⟨2,77189,0x210010000111,[.raw 2 0x3df7fd5 30 0x13802193632354b32322e192d7d2b0228032732230a1d3212320c01e119]⟩,⟨2,59734,0x1210010000111,[.raw 2 0x1df7fd5 29 0x13702143614350f3219310f2f0a2e142d192b01280a230a20021d2d19]⟩,⟨2,0x34ce7,0x1010200110,[.raw 2 0x3f77fd7 12 0x13002013502240223020a08]⟩,⟨2,86748,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,28263,0x2010100110,[.raw 2 0x3ff77d7 8 0x130020135020a04]⟩,⟨2,22767,0x1001010100210,[.raw 2 0x1f777f7 13 0x13701360130012e0209013302]⟩,⟨2,30218,0x1001010110021,[.raw 2 0x1f775fd 10 0x131020c020406012d02]⟩,⟨2,73654,0x1211011000011,[.raw 2 0x1d75ff5 29 0x19370f350a320a310f2e0f2d052c01280a23041d0216060e3219012b02]⟩,⟨2,59,0x1112101011001,[.raw 2 0x15ddd7d 8 0x135020a04013002]⟩,⟨2,21675,0x110010000211,[.raw 2 0x35f7ff5 8 0x138020136020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5746.length) := [(4358,0,0),(8081,0,1),(7401,0,2),(8071,0,3),(8489,0,4),(7818,0,5),(8606,0,6),(7521,0,7),(7772,0,8),(7703,0,9),(8035,0,10),(8155,0,11),(7434,0,12),(4006,1,1),(8034,1,2),(8022,1,3),(8184,1,4),(8279,1,5),(8043,1,6),(7810,1,7),(7625,1,8),(7662,1,9),(7974,1,10),(7812,1,11),(7971,1,12),(4370,2,2),(7798,2,3),(7865,2,4),(8551,2,5),(7504,2,6),(8037,2,7),(7562,2,8),(7682,2,9),(7883,2,10),(7551,2,11),(8414,2,12),(4003,3,3),(7809,3,4),(7615,3,5),(8018,3,6),(8043,3,7),(8225,3,8),(8251,3,9),(7950,3,10),(8131,3,11),(7816,3,12),(0x2c43a,3,14),(0x2287c,3,51),(0x1fe6cc,3,54),(0x2dfec6,3,56),(4482,4,4),(8634,4,5),(8509,4,6),(7185,4,7),(6988,4,8),(7045,4,9),(7965,4,10),(7768,4,11),(7692,4,12),(4201,5,5),(7783,5,6),(7246,5,7),(7099,5,8),(7675,5,9),(7687,5,10),(7914,5,11),(8045,5,12),(4210,6,6),(7462,6,7),(7706,6,8),(7949,6,9),(7931,6,10),(8253,6,11),(7561,6,12),(4251,7,7),(8842,7,8),(8968,7,9),(7889,7,10),(8313,7,11),(8147,7,12),(4604,8,8),(9014,8,9),(8063,8,10),(8312,8,11),(8085,8,12),(4066,9,9),(8311,9,10),(7843,9,11),(8129,9,12),(3936,10,10),(8176,10,11),(7906,10,12),(0x1f825,10,14),(18222,10,24),(0xd1d59,10,36),(60831,10,38),(0xd631b,10,47),(0x2c99cf,10,48),(0x2202bf,10,51),(3948,11,11),(7878,11,12),(4127,12,12),(0x76ad8,12,24),(0x1bfb3,12,51),(0x1f4b3f,12,54),(0x27ca3,14,45),(0x1a969,14,50),(0x19a6e,20,56),(0x65d3f,21,36),(33130,22,40),(43223,22,45),(0x62010,22,50),(0x5d06a,24,36),(0xd65e1,24,45),(0x132d16,24,49),(0xc060f,24,50),(97325,24,54),(96079,29,32),(94280,29,35),(4650,29,40),(0x386a0,29,47),(0x8718d,29,49),(0x3e1a9,29,50),(0x2a8d1,29,51),(0x1eaaf,29,53),(0x2b4ce,29,56),(0x20b48,31,50),(398,32,36),(49148,33,49),(0x604a0,33,50),(0x5a100,33,56),(67977,36,38),(10633,36,40),(0xa7edf,36,48),(0xe4f5c,36,50),(0x2d3dd9,36,51),(0x9f90b,36,54),(0x20efa8,36,56),(76559,40,51),(17297,40,54),(0x4eaa5,43,49),(0x18c8ba,43,51),(0x1a2af6,43,54),(0x21fd8e,45,45),(0x22d592,45,49),(0x90a06,45,50),(0x1dec7,45,51),(0x6a9be,45,53),(0x180ceb,45,54),(0x50077,45,56),(0xd67d5,46,54),(0x157e95,46,56),(0x427c4,47,50),(0xc9266,47,56),(0x9a53a,48,49),(0x96785,48,56),(84053,49,49),(0x555e6,49,50),(0x5e757,49,52),(90508,49,53),(0x8cbb0,49,54),(0x370d7,50,50),(0xc09bb,50,53),(0x17f48d,52,54),(0x203fe4,52,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(208,![14,11,5,-8,36,23,13,-32,-40,-29,-4,-6,-8]),(449,![1,-6,-11,8,-14,23,17,27,10,-40,20,-26,2]),(1920,![38,1,-40,14,6,-23,30,-5,12,3,6,14,-27]),(9942,![3,-1,0,3,1,-1,-2,2,-2,0,-1,0,4])]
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
theorem conclusion : AffineWireTree.Solves t5746 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5746

namespace W113Vega13.C00.N5748
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5748
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5748.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2113432217ddd68d6c,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b0219370f350a320a310f2e0f2d052c01280a23041d0216060e3219]⟩,⟨2,0xbbbf2f1f64221ab58,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x15b475ec36a5e3064,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02012e020a020006]⟩,⟨2,0x2546061a84de8fb800,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,0x1110d3142e5f794e38,0x1001010200011,[.raw 2 0x1f77ff5 24 0x131020c04012a012901280127012614214620141a01af11]⟩,⟨2,0x4756edbc2244676c,0x112010000111,[.raw 2 0x35f7fd5 25 0xf390f3705340a3305310a300a2f052b081d02181915013802]⟩,⟨2,0x19bc1581c7c6b43996,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13702013802]⟩,⟨2,0x7849c241f5379003e,0x1210010000111,[.raw 2 0x1df7fd5 31 0x1370219390293387d3202932f192e192d03a92b012804270a1d641c04a617]⟩,⟨2,0xa297bafbb6b12ee88,0x1001010100012,[.raw 2 0x1f777f7 8 0x131020c04013302]⟩,⟨2,0x19c9b5e0f2522777c0,0x110101011201,[.raw 2 0x35ddd7d 13 0x13302013701360130012e0209]⟩,⟨2,0x38a7574100950ace0,0x1010200110,[.raw 2 0x3f77fd7 12 0x13002013502240223020a08]⟩,⟨2,0xf033dce2316516628,0x1011011200011,[.raw 2 0x1d75ff5 10 0x12e020a020006012b02]⟩,⟨2,0x1511c14c138d3e39a4,0x1010210101100,[.raw 2 0x1df775f 27 0x139022404053714360535192f052e0a2b142404210c1d04192815]⟩,⟨2,0x1a9ecef774219c440,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x880489e3d5bc3f480,0x1211011000011,[.raw 2 0x1d75ff5 29 0x19370f350a320a310f2e0f2d052c01280a23041d0216060e3219012b02]⟩,⟨2,0x182545921391cbf98,0x1001010110021,[.raw 2 0x1f775fd 10 0x131020c020406012d02]⟩,⟨2,0x4cdedd18246059a60,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13602012c02]⟩,⟨2,0x7db52a0f7380f414,0x101201010011,[.raw 2 0x377ddf5 27 0x53714360535192f052e0a2b142404210c1d041928150139022404]⟩,⟨2,0x417f9c7084facf5c4,0x101021010011,[.raw 2 0x377ddf5 25 0x533053205310f2f0a2b022102190218040d14130139022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5748.length) := [(0x13b7b647c71c99cb5c,13,49),(0x1982695c6a7f9e8c3e,13,50),(0x121050e234e8e0e29c,13,55),(0x61e1a946418ff8c10,14,46),(0x2369122cc2584a5692,14,55),(0x16c9c2a742e135dc5c,15,57),(0x4b3a5b82f66db7713c,17,54),(0x1f479e48451ae7930,17,55),(0x760189f792210b96c,18,53),(0x201092075aa70bc54,18,54),(0x56e2c18f721a8c8ab8,21,36),(0xa61531dc908a4a3f0,21,49),(0x24a2e6d3530cb60f18,22,49),(0x2425f16b7f96ca285a,22,55),(0x131db84297b37c828,23,36),(0x1be9a50309a71df1ec,23,49),(0x2289d4303c1225996a,23,50),(0x4e0ae53a296e553a38,24,34),(0xd153be12987067aa30,24,36),(0x8b48d538f1e70ad3c0,24,45),(0x211bc51673c4791012,24,50),(0x56cd0df2ddee2dcc9c,24,52),(0x2934b10fa94fc6e6e0,24,56),(0x8bc036e449d17cf290,24,57),(0x1726284cae2a5c6e0,25,29),(0x1ea365cad93a264598,25,36),(0x96d0fae7fa28719e0,25,53),(0x37d00d3f7dda24930,25,55),(0xc03ff8a47b0276aa0,26,29),(0x29b716b7044f951cec,26,49),(0x70235adc380efac2e,26,50),(0x10521ce18402a71ec6,26,55),(0x37e9828a9580d3e9a8,27,45),(0x1a753e54643e127c2,28,55),(0x28feb0c29de76e1d40,29,31),(0x30919d5273a494c9f0,29,33),(0x650e32572d808e8dc0,29,47),(0x43be862e445925d934,29,48),(0xe347cd1aaaa506d66,29,50),(0x1607501b0eb0468dbc,29,51),(0x8f7898b6fac642928,29,52),(0x326a8a6b8d49e7872c,29,57),(0x677bd684b652c56b28,31,36),(0xaec6255a66f5fb454,31,49),(0x67dd116bc0b13be9b0,31,57),(0x533c52a34eb8ede0e0,32,36),(0x10790734ef2758cd8,33,36),(0x158601b89b27d1444,33,40),(0x1bf920ebcd0c39bc,33,49),(0x15a4076abecd30d7ae,33,50),(0x249bcd05bffafe4cf8,33,52),(0xcf304b26b89e65950,38,49),(0x5536756518ec80c25,38,55),(0xff474e919921ad16,38,57),(0x9116f7bca5f0b0c,39,54),(0x2ec483a9c85007ff2,39,55),(0x3f9506d07411d3050,40,48),(0x6af2f6f255da38f14,40,50),(0x19d628047e4fe2ed22,40,51),(0xe7cacbe3a7dc8a7b9a,43,43),(0xda44128a746ed10418,45,45),(0x67a96ea9ec231c1ed2,45,51),(0x7d43e1bdcd4f3ecd44,45,57),(0x3619d0549d1b79784a,46,54),(0x5cf74993599499390e,47,54),(0x580c7bb3782aa418e4,47,55),(0x4118562efad8d4ac40,47,56),(0x914d4b413ca66d6066,48,57),(0x58e2976d27ad08ec0,50,50),(0x4119c6b6d04349f1c9,50,51),(0x8bee8a7ab26a02fb6,50,55),(0xdf8e2f09b874b3933a,52,52),(0x56b55f46d03a5753f2,53,54)]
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
theorem conclusion : AffineWireTree.Solves t5748 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5748

namespace W113Vega13.C00.N5749
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5749
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5749.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x5f2fae6aa255ba612d19f8,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b0219370f350a320a310f2e0f2d052c01280a23041d0216060e3219]⟩,⟨2,0x289313638b3eba8bd8f08a,0x1001010100120,[.raw 2 0x1f777df 17 0x13701360130012e02090139020a020306]⟩,⟨2,0x225628d9ea659d7a0cc0a0,0x110101011201,[.raw 2 0x35ddd7d 13 0x13302013701360130012e0209]⟩,⟨2,0x38c655c28c3f3bfcf131d0,0x1001010101120,[.raw 2 0x1f7775f 12 0x13801340130060139020a04]⟩,⟨2,0x11c31f2b8e513a3bf0fe8c,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x14a817b34cb87f9f4461cc,0x1211011000011,[.raw 2 0x1d75ff5 29 0x19370f350a320a310f2e0f2d052c01280a23041d0216060e3219012b02]⟩,⟨2,0x3d86fefc2299c504eaa34,0x1011010200011,[.raw 2 0x1d77ff5 12 0x131020c020a06012b020604]⟩,⟨2,0x8021713ddef10f8c2caa8,0x1112101011001,[.raw 2 0x15ddd7d 8 0x135020a04013002]⟩,⟨2,0x4ce30e3106f5ebd86f4d04,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13702013802]⟩,⟨2,0x2068c9a7dbc48cb79e9358,0x1210010000111,[.raw 2 0x1df7fd5 35 0x1370201af383232193101962f192d01e12b0128022702263223141d281c320302c51b]⟩,⟨2,0x14ebf968f0c1fff2f39fa0,0x110101011102,[.raw 2 0x35ddd5f 8 0x133020131020c04]⟩,⟨2,0x2952e4c9b09a3ab4978ac4,0x110101010021,[.raw 2 0x35dddfd 12 0x139020a0401380134013006]⟩,⟨2,0x260d71296795bd7739e2d4,0x110101001120,[.raw 2 0x35ddf5f 27 0x12d02193919371e3619321e3101280a2414231422081a04193c17]⟩,⟨2,0x18f92716bd8c97402b8f24,0x1011011200011,[.raw 2 0x1d75ff5 29 0x53905380f321e31142d01280a2414230c15320c140a14003219012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5749.length) := [(0x88631e4ca8a737000dd224,10,14),(0x24f95d4dc47dfc12f9c2d8,10,27),(0x3379cb64d8f99aa86941cc4,10,31),(0xd00d819dcac57efbfe13e,10,38),(0x5e3c6593faf6e754004b48,12,24),(0x45779f303fd0a149ee58fe,13,55),(0xb51c725c80a587f25e2e,14,42),(0x5244ccc74a24d6ef0cab06,14,45),(0x54dacde337f35825814910,14,56),(0x1e667989088a5d12ffe2de,15,49),(0x57e54a784389194fab290,16,24),(0x4c389509c382b87daeef8,16,49),(0x7243ba9801d9b177d087d6,16,51),(0x176077f790eb2dc2f0956c,16,54),(0x1878a70ab1c256dd791400,18,54),(0x832ff1151ff3499787a23c,21,36),(0x6f345bd14eac3e2d4184,21,40),(0x936bb3ced50598813296,21,42),(0x2521ab948a8bd0785ad760,21,46),(0x2176355672e66a9e8dbcc6,21,55),(0x177d20a0bc47b732a7ddc8,22,35),(0x4a58581c1f0deb2fe2ea88,22,48),(0x44a9682481b8df1c006cba,22,49),(0x28890700cc8f3fa7b9d240,23,36),(0xd9cc9af6c4174cdd1023d4,23,50),(0x3938cc9ed38d41f8a46b68,23,56),(0x117591bc48678decd0e5680,24,36),(0x33490e300626aa1f3abe6,24,40),(0xf8e0860b01e805f987b8c0,24,45),(0x4ea015606bbf6ffee1c956,24,50),(0x1738abeaa25f7060a28632,24,52),(0x1ea2272ec431ddeb95ab7a,24,56),(0x5779e253be63db66de5ef2,25,49),(0xb4574756152f1c5485b20,25,55),(0x4b1a70e78117b07978ad54,26,49),(0x106d8e54a2e9a88d5ccdda,26,55),(0x303613893b8c8c48dad6a4,27,36),(0x5121a42427506c60a43b1e,27,45),(0x244fb2f8d5dabc0000e650,29,29),(0x6948c9c8abee6d1930a6f0,29,36),(0xa307d65fcf869b31fcfd10,29,47),(0xb4ff8e2cc10f11b0334eb8,29,50),(0x9bb60f010c76d3836834e,29,51),(0x74c52a87288c689dd93afe,29,55),(0x52d3c2688601af4c33c82,31,50),(0x3e8c4a9443599429b33658,32,32),(0x37b0df5e97ecf26ed4f718,32,49),(0xa37daada61a3be7a7a6810,32,54),(0x797f2a73ac35c5c1933ac8,33,36),(0x12273eb155c159ba8c6a00,36,38),(0x391f2887a08b7c709fa12,36,41),(0x98e848de9866d00c1186c0,36,50),(0x7c918cc8708ce2951f508,38,45),(0x2334f72450c6e2e0d44001,38,49),(0x1a697f2af97e871f4118be,38,55),(0x2bf2ba01e87f0688f6fe7,39,48),(0x510ec8fd2b8221a995d,39,54),(0x52296d34288c4cc7fa795,40,48),(0x1cbd8b324d05e83c59d2ec,40,49),(0xa7c95c8a0bdfb4095fb26,40,50),(0x375f1f8eced5a574945360,40,51),(0x1953ec05726c3963ec130d,40,54),(0x20d94a475b290374c4bbc,41,49),(0xfa2dc9e21fb5560d98000,41,55),(0x536da290c85673311257de,43,43),(0x200428b66c1ebc032b74581,43,54),(0xdc7302d1b762e1655b7b6c,45,45),(0x1ced25688fa5ca0c2ec8538,46,54),(0x51828bbd8bd7cc0a3cd27b,50,50),(0x83332da11a3cf7c05b5fec,50,51),(0x86a7ecc6faf9697a62c284,50,53),(0x7c8fc9a150000e8123b3bd,50,55),(0x2fd3a87d501d0e16d3ad78,51,56),(0x1d6ea8ada19d9b69a3bc290,51,57),(0x23453ade85147aeafd50491,52,52),(0x7e35e6f21b283e546b865a,52,54),(0xa0d96405b6917ec395bbd6,53,53),(0xa91a3a442c9f300975a921,57,57)]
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
theorem conclusion : AffineWireTree.Solves t5749 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5749

namespace W113Vega13.C00.N5751
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5751
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5751.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,84367,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2e7ee,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,45035,0x110101010021,[.raw 2 0x35dddfd 19 0x1380224020a060137013602340130012e020b]⟩,⟨2,40329,0x110101011021,[.raw 2 0x35ddd7d 16 0x138013701340224020a0a0130020c04]⟩,⟨2,72058,0x110101011201,[.raw 2 0x35ddd7d 8 0x133020130020c04]⟩,⟨2,90595,0x1001010100120,[.raw 2 0x1f777df 16 0x130020c040138013701340224020a0a]⟩,⟨2,0x2980d,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,39717,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13602012c02]⟩,⟨2,0x200c5,0x1001010101120,[.raw 2 0x1f7775f 19 0x137013602340130012e020b01380224020a06]⟩,⟨2,35404,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13402013702]⟩,⟨2,3230,0x1110010001121,[.raw 2 0x15f7f5d 29 0x134020a38053719360a32143105300f2e0a2d28240820081d04192819]⟩,⟨2,34731,0x110101011102,[.raw 2 0x35ddd5f 8 0x133020131020c04]⟩,⟨2,13078,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,26422,0x1101110020,[.raw 2 0x3f5d5ff 29 0xa38053719360a32143105300f2e0a2d28240820081d04192819013402]⟩,⟨2,23322,0x1101112000,[.raw 2 0x3f5d5ff 6 0x13702013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5751.length) := [(15484,0,0),(31562,0,1),(31734,0,2),(31753,0,3),(31383,0,4),(31589,0,5),(31416,0,6),(31736,0,7),(31367,0,8),(31336,0,9),(32122,0,10),(31338,0,11),(31125,0,12),(8359,0,52),(15788,1,1),(31416,1,2),(31391,1,3),(31539,1,4),(31495,1,5),(31552,1,6),(31430,1,7),(31501,1,8),(31540,1,9),(31426,1,10),(31502,1,11),(31311,1,12),(15494,2,2),(30964,2,3),(31556,2,4),(31826,2,5),(31721,2,6),(31272,2,7),(31668,2,8),(31771,2,9),(31040,2,10),(31407,2,11),(30878,2,12),(15432,3,3),(31572,3,4),(31938,3,5),(31616,3,6),(31258,3,7),(31713,3,8),(31790,3,9),(30823,3,10),(31344,3,11),(30796,3,12),(0x53bd3,3,24),(0x159417,3,43),(0x6165e,3,51),(15784,4,4),(31480,4,5),(31409,4,6),(31569,4,7),(31436,4,8),(31438,4,9),(31641,4,10),(31483,4,11),(31515,4,12),(15552,5,5),(31450,5,6),(31632,5,7),(31427,5,8),(31390,5,9),(31704,5,10),(31702,5,11),(32464,5,12),(15737,6,6),(31522,6,7),(31459,6,8),(31440,6,9),(31597,6,10),(31490,6,11),(31607,6,12),(15680,7,7),(31654,7,8),(31650,7,9),(31072,7,10),(31474,7,11),(31366,7,12),(15691,8,8),(31400,8,9),(31811,8,10),(31510,8,11),(31760,8,12),(15690,9,9),(31810,9,10),(31507,9,11),(31768,9,12),(15202,10,10),(31523,10,11),(31296,10,12),(0x35472,10,23),(0x3efe2,10,24),(0x87847,10,31),(0x1a4ce,10,46),(0x1ab64c,10,47),(15685,11,11),(30979,11,12),(14816,12,12),(0x2ecb3b,12,24),(0x27d899,12,49),(0x3c411,12,54),(26084,13,49),(0x2a19b,14,36),(0x1e9aa,14,45),(0x1d128,14,49),(0x9eb09,15,36),(98369,22,32),(56460,22,45),(60647,22,48),(26425,23,52),(0x5dc3d,24,35),(24612,24,40),(0x944e8,24,45),(0x133cc8,24,49),(0x3902c,24,55),(36309,25,49),(0x61d57,26,36),(0x25bba,27,36),(0xa36d3,29,36),(0x4131a,29,47),(0x4758e,29,50),(0x190d0,29,53),(25939,31,52),(0x7d6b5,32,36),(0x543af,32,54),(0x352e4,33,36),(0x95e77,35,49),(0x18723f,35,54),(0xf99fe,36,43),(99439,36,48),(0x18701a,36,50),(0x26e0d6,36,51),(70660,36,52),(0x1b6e0c,36,54),(51345,40,49),(46752,40,50),(80875,40,51),(5342,40,52),(8376,40,53),(22028,40,54),(561,40,55),(9926,40,56),(0x3ba1d,43,43),(0x1dea6,43,51),(0xdbb0e,43,55),(86707,45,45),(0x1cb2b,45,48),(0x21cda,46,54),(91841,47,49),(21942,47,52),(0x1009c9,49,50),(0x1f397,49,51),(0x16ded5,49,52),(0x52bba,50,50),(5907,50,51),(0x135d50,50,53),(27452,51,51),(0x830c2,51,56),(45079,52,52),(0x6efd3,52,53),(0x89221,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(980,![1,10,-21,8,40,-15,-23,6,-11,-11,-2,9,-10]),(0x23a26,![1,-1,0,1,0,4,-1,-2,-2,-2,0,1,1]),(1162,![33,0,-6,-11,5,-11,2,-14,8,8,-40,11,33]),(4944,![3,-4,-20,-25,3,21,4,-10,10,10,-21,-9,-40])]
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
theorem conclusion : AffineWireTree.Solves t5751 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5751

namespace W113Vega13.C00.N5752
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5752
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5752.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2b698,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,29553,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a04012e020004]⟩,⟨2,54168,0x1001010100021,[.raw 2 0x1f777fd 17 0x131020c041e32052d1e2b012716213c0b]⟩,⟨2,0x19a66,0x1010210101100,[.raw 2 0x1df775f 21 0x138020a360f2f052b0a240221061d02190a0c1411]⟩,⟨2,34082,0x1010200110,[.raw 2 0x3f77fd7 12 0x13002013502240223020a08]⟩,⟨2,38366,0x1001010100210,[.raw 2 0x1f777f7 8 0x130020c04013302]⟩,⟨2,32701,0x1011011200011,[.raw 2 0x1d75ff5 10 0x12e020a020006012b02]⟩,⟨2,95351,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,63811,0x1001010110021,[.raw 2 0x1f775fd 10 0x131020c020406012d02]⟩,⟨2,69035,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13402013702]⟩,⟨2,87516,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13602012c02]⟩,⟨2,8310,0x110101011102,[.raw 2 0x35ddd5f 8 0x133020131020c04]⟩,⟨2,0x1b43e,0x110101011201,[.raw 2 0x35ddd7d 8 0x133020130020c04]⟩,⟨2,30830,0x101021010011,[.raw 2 0x377ddf5 23 0x533053205310f2f0a2b022102190218040d1413013802]⟩,⟨2,61721,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5752.length) := [(2749,0,0),(5041,0,1),(6347,0,2),(4224,0,3),(4524,0,4),(5173,0,5),(4919,0,6),(3458,0,7),(5449,0,8),(4732,0,9),(4227,0,10),(5140,0,11),(5558,0,12),(2260,1,1),(4910,1,2),(5203,1,3),(5615,1,4),(5314,1,5),(4762,1,6),(4761,1,7),(4832,1,8),(4165,1,9),(4902,1,10),(5205,1,11),(4825,1,12),(2023,2,2),(3795,2,3),(5589,2,4),(5876,2,5),(4934,2,6),(5219,2,7),(4029,2,8),(4018,2,9),(4490,2,10),(4713,2,11),(5631,2,12),(0x97408,2,53),(2563,3,3),(4420,3,4),(4237,3,5),(5077,3,6),(6176,3,7),(4616,3,8),(5889,3,9),(5481,3,10),(4414,3,11),(4464,3,12),(0x5b7f9,3,50),(0x4d05f,3,51),(0xc190c,3,54),(0x220806,3,56),(1598,4,4),(3937,4,5),(5325,4,6),(4590,4,7),(5631,4,8),(6348,4,9),(5019,4,10),(4486,4,11),(4866,4,12),(2337,5,5),(5114,5,6),(4083,5,7),(5469,5,8),(5394,5,9),(4590,5,10),(4803,5,11),(5325,5,12),(2374,6,6),(4779,6,7),(4764,6,8),(4655,6,9),(4746,6,10),(5095,6,11),(4927,6,12),(2543,7,7),(5422,7,8),(5591,7,9),(5445,7,10),(5038,7,11),(4142,7,12),(2054,8,8),(4509,8,9),(4645,8,10),(4829,8,11),(5252,8,12),(1810,9,9),(5444,9,10),(5212,9,11),(4161,9,12),(2482,10,10),(4897,10,11),(4705,10,12),(0x102b1c,10,24),(0x32ee5b,10,36),(0x6ecca,10,51),(2323,11,11),(4988,11,12),(2545,12,12),(0x29bcce,12,24),(0x13e189,12,51),(0x5e6e5,12,53),(0x9618f,13,49),(0x1d7f3,14,45),(0x1dc54,14,49),(0x3ea6f,14,52),(0x1e96f,14,55),(0x1ad50,24,35),(0x1faa8,24,45),(0xc9894,24,49),(0x40f57,24,52),(0x6d743,24,55),(0x57104,24,56),(47951,25,53),(28839,28,51),(92028,29,33),(47017,29,36),(0x542c0,29,47),(0x3cbc0,29,48),(0x2f3f2,29,50),(0x267a3,29,51),(0x7b96a,29,52),(0x956a5,29,55),(0x24414,33,53),(0x17793b,35,49),(0xc8715,35,53),(0x73f3a,35,54),(0xa5adb,36,43),(0x4dbe6,36,45),(0xb2267,36,51),(0xf3ccf,36,52),(0x6e3ac,36,53),(0x16e426,36,54),(2412,38,49),(21762,40,50),(69168,40,51),(0x6e3ce,43,43),(0xb7111,43,49),(0x345c1,43,53),(0x73727,43,54),(0xe862f,43,55),(13579,45,45),(0x9fca2,45,48),(0x1ae5e,45,50),(76003,45,51),(0x812ef,45,52),(0x4a8d2,45,56),(0x105697,47,54),(0x3c918,47,56),(0x1636ec,48,56),(34017,49,50),(0x1fa5d,49,51),(0x891b7,49,52),(0x1c438,50,50),(0x6d056,50,52),(0x9e83c,50,53),(42442,50,56),(0x3e15e,51,52),(0xd1ad7,52,52),(0x3dd71,52,53),(0x2a0d4,52,54),(45369,52,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1016,![15,-14,-29,5,40,24,-7,17,-23,-34,0,5,0]),(283,![40,4,27,-37,-3,22,2,-35,4,-20,-23,2,27]),(882,![20,0,-5,-18,-20,-1,21,7,26,-35,40,-15,-38]),(1565,![21,20,-40,-40,-22,-4,11,33,-24,29,-3,-22,20]),(8493,![2,1,-1,0,3,-4,4,-3,-1,1,1,3,0])]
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
theorem conclusion : AffineWireTree.Solves t5752 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5752

namespace W113Vega13.C00.N5756
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5756
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5756.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xaf9aa5e36865e5771db15a,0x1001010100120,[.raw 2 0x1f777df 16 0x130020c04013901370136022402030a]⟩,⟨2,0x13f2cc5d12e415c32008e6,0x110101011201,[.raw 2 0x35ddd7d 8 0x133020130020c04]⟩,⟨2,0xb54c1afb78ce81c7569dcc,0x200100111100,[.raw 2 0x3fdf55f 33 0x12b023239643619354b3432324b31192e06280427281d0a16460e02ac0c03901b]⟩,⟨2,0x4b8ea0df684ad8efdfbe36,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13802012b02]⟩,⟨2,0x5fa218230010f3c3f53aa2,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b02053605320531052e0a24041c02160415140c1413]⟩,⟨2,0x58b8430b30894d47042bdc,0x1001010101120,[.raw 2 0x1f7775f 16 0x130020c020306013901370136022408]⟩,⟨2,0xa9fe5c53415a7e8f8e388c,0x110101010021,[.raw 2 0x35dddfd 16 0x139013701360224080130020c020306]⟩,⟨2,0xdbc6f7b74e8c1ad52776fe,0x1211011000011,[.raw 2 0x1d75ff5 33 0x3239643619354b3432324b31192e06280427281d0a16460e02ac0c03901b012b02]⟩,⟨2,0x7259160f5c0be39925334,0x11010200110,[.raw 2 0x3d77fd7 14 0x137013601300601350224022306]⟩,⟨2,0x4d7ffbf6ed34d52da6c5c2,0x101001010021,[.raw 2 0x377ddfd 25 0x139020a32052e052d052b3224022002180a16021404102315]⟩,⟨2,0x490eb76cb4ffa47e855c2,0x1112101011001,[.raw 2 0x15ddd7d 10 0x1370136013506013002]⟩,⟨2,0x7ac9ce1cf037bda389a6e4,0x110101011102,[.raw 2 0x35ddd5f 8 0x133020131020c04]⟩,⟨2,0x15910e847f313bd0f03f70,0x100101211100,[.raw 2 0x37ddd5f 14 0x12b020604013701360131020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5756.length) := [(0xfcb58699518a162156caf8,3,24),(0x232b98faf0d01490ecd478,3,40),(0x1fdc9dc1de623621994cd64,3,52),(0x279798fd8008274d6d08bc8,12,14),(0x8c35a344cfb8c0ab087ee4,12,17),(0x79c92b6c3733e1dc12a00a8,12,24),(0xa53814ab995c227609aee4,12,25),(0x2a56024256e2cc066a608c,12,38),(0x39b75dde13389999660d4,13,36),(0x46690e48be1197565b1008,13,49),(0x2eb01950e89f903a68777b4,13,53),(0x1bd5a3a52a9f83c4477aac4,13,54),(0x1ecee1486bb397a61005d28,14,36),(0x1787bab2998b871833c7246,14,45),(0x2c9b08d55f779de8b880dd4,15,36),(0x322a72ea0bccc910ddd1bc,15,54),(0x3b8dfe958ee95273e28b3c,20,49),(0x180b1049b54df8be4e67d38,21,49),(0xb76c14f7bbbeffeefe15c,22,22),(0x8fbece5baca8d8eb2f5ba,22,40),(0x7708ae7c024dc65d41f0fa,22,45),(0x8b514f90591a189d6e660e,22,54),(0xe0caa59bd99074c29aab6c,22,56),(0x691759535d721c5170cde8,23,55),(0x145d6b75ff00a0152adef94,24,29),(0x96bd3457e518721953ca64,24,36),(0x2e617f03ea3a0c5853dacc,24,40),(0x255acc3b4b953b73dc66c1c,24,45),(0x1e525ef7b65b8ee6bf621b6,24,50),(0x22eb29618b6945bfa0e643c,24,52),(0x16d52f710cd8fd35f5beb32,24,54),(0x74d9145841548f2610d50,25,53),(0x1171bfe59505d91cd358e80,26,36),(0x16be5c20af1c270aa933b38,26,49),(0x1339510eafe991c48185b20,26,53),(0x3364d477976df054e710d4,27,49),(0x6b7351b6d1074a9d31145e,28,51),(0x2192c91b09117af9444694,29,29),(0x6aebe27dac4a2eb4945f88c,29,36),(0x207b2b534f04601b46baac0,29,50),(0x8148c77de9bf14c3d21ab4,29,51),(0x26f19473ea7f1e56f99c2ea,29,53),(0x45ba1277874a0066eeb66c4,29,54),(0x310633fde1f0f193f1023c,32,32),(0x282c7485b6ba91b403e3e,32,40),(0x106f068b5c32568eb756388,32,51),(0x1c681b0f7e5cb10f42898a,33,51),(0x3bdc29d76de59b634425d0,36,38),(0x1d0235c05cfdfa28c445298,36,43),(0x5b4379bf7697aa6cc78f81c,36,51),(0x463fe5a08205389b3065,38,40),(0x5d8bc3cf5fa635a86bf02,38,45),(0x54543bbe3bcca20e7279a9,38,49),(0x3d2dd263574d82c6525f1,38,55),(0x1dc951f53df2902aa4539e,40,45),(0x9815b5db3db590c03b627,40,48),(0x195a03e709342b328a9780,40,51),(0xeba53f717f5831427ca69,40,54),(0x330bb5eb39daaf6586b358,40,56),(0x1780c88d9dee4a7e1b71bc,42,56),(0x348d2733dbf8f0d460e7501,43,43),(0x4755c5b47f86b97071f2ec3,45,45),(0x1a08729bcc2534ece1aa337,45,51),(0x1576afdb483ccdb39e03226,45,55),(0x26883488b21cf0bc8260544,45,56),(0x1b98b6fb94d729553326e0b,46,55),(0x163756c6f3e6ec990971d2f,47,55),(0x2c30ca1707479648bec2770,49,50),(0x3bced2c3213e1d41dfed97,50,50),(0xa0af169d8b1026919c6beb,50,52),(0x1a1c97e747f0db7acd4588c,50,53),(0x2a3d30cd2f3d3f7e779678d,50,54),(0x78f9f0c8796016b22476c8,50,57),(0x38bff85120d333683010237,52,52),(0x32da742b5ce35e24fee645b,52,54),(0x33b64d2e4034ffe68ad480,53,53),(0x17108148e4e5b5271e9fe82,53,57),(0x19e05f96358b37595221f,55,56),(0x1ebef5428b58b444e932da8,56,56)]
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
theorem conclusion : AffineWireTree.Solves t5756 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5756

namespace W113Vega13.C00.N5757
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5757
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5757.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1bcdc,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13802012b02]⟩,⟨2,0x18740,0x110101011201,[.raw 2 0x35ddd7d 8 0x133020130020c04]⟩,⟨2,88773,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,78860,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,22744,0x110100211100,[.raw 2 0x35dfd5f 12 0x1370136012b06012e020004]⟩,⟨2,42993,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,40857,0x2010100110,[.raw 2 0x3ff77d7 10 0x1300201370136013506]⟩,⟨2,67805,0x1010200110,[.raw 2 0x3f77fd7 14 0x13002013701360135022402230a]⟩,⟨2,30892,0x1001010100210,[.raw 2 0x1f777f7 8 0x130020c04013302]⟩,⟨2,14120,0x110101011102,[.raw 2 0x35ddd5f 8 0x133020131020c04]⟩,⟨2,98870,0x1010210101100,[.raw 2 0x1df775f 23 0x139020a350a30052f052b0a240221061d02190a0c1413]⟩,⟨2,69748,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,30885,0x1001010200011,[.raw 2 0x1f77ff5 24 0x131020c04012a012901280127012614214620141a01af11]⟩,⟨2,95718,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,60675,0x110021000111,[.raw 2 0x35fdfd5 18 0x1380136012b060139013501320131012b0a]⟩,⟨2,36154,0x101201010011,[.raw 2 0x377ddf5 23 0xa350a30052f052b0a240221061d02190a0c1413013902]⟩,⟨2,6862,0x101021010011,[.raw 2 0x377ddf5 23 0x533053205310f2f0a2b022102190218040d1413013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5757.length) := [(5250,0,0),(8741,0,1),(10144,0,2),(8471,0,3),(8552,0,4),(10430,0,5),(9530,0,6),(8087,0,7),(9113,0,8),(8228,0,9),(9047,0,10),(9216,0,11),(9306,0,12),(4663,1,1),(8939,1,2),(9574,1,3),(9385,1,4),(8675,1,5),(9079,1,6),(9560,1,7),(9270,1,8),(9473,1,9),(9364,1,10),(9233,1,11),(9161,1,12),(5062,2,2),(9928,2,3),(8858,2,4),(8834,2,5),(9816,2,6),(8349,2,7),(9191,2,8),(8722,2,9),(9867,2,10),(9602,2,11),(10195,2,12),(5460,3,3),(9478,3,4),(7915,3,5),(9081,3,6),(9147,3,7),(9499,3,8),(8747,3,9),(10246,3,10),(9847,3,11),(0x141e69,3,12),(0x5d98b,3,14),(0x99236,3,24),(0x158e1d,3,29),(0x196fb8,3,43),(0x2fdb3,3,50),(0x841b0,3,52),(0x1630c0,3,57),(4922,4,4),(8832,4,5),(8510,4,6),(9891,4,7),(8775,4,8),(8964,4,9),(8621,4,10),(9954,4,11),(9273,4,12),(5084,5,5),(9636,5,6),(8839,5,7),(8791,5,8),(9450,5,9),(8465,5,10),(8814,5,11),(9983,5,12),(4878,6,6),(8403,6,7),(9885,6,8),(9090,6,9),(9991,6,10),(8410,6,11),(8412,6,12),(5120,7,7),(8920,7,8),(9559,7,9),(8512,7,10),(9441,7,11),(8842,7,12),(4949,8,8),(9833,8,9),(10228,8,10),(8337,8,11),(8714,8,12),(4940,9,9),(9417,9,10),(8070,9,11),(7633,9,12),(5464,10,10),(8463,10,11),(8479,10,12),(0x688c0,10,53),(5464,11,11),(10272,11,12),(4526,12,12),(0x8c3ed,12,24),(0x10f2f0,12,48),(0x1d34f8,12,51),(0x1587d2,12,53),(0x212c1,14,49),(0x59714,18,51),(73279,24,43),(82924,24,45),(0x29434,24,52),(0x606be,24,54),(0x990f2,24,55),(0x651b5,24,57),(0x29164,25,49),(63008,29,33),(24978,29,45),(88529,29,46),(0x502f6,29,47),(0x6e74d,29,48),(96889,29,49),(0x39215,29,50),(0xb7c51,29,51),(0x322c3,29,54),(78078,32,51),(4308,33,40),(0x29835,33,53),(56388,33,54),(0x35896,35,53),(0x1c32d7,36,43),(0x21214c,36,55),(15196,40,51),(0xcea15,43,43),(0x5bc87,43,49),(0x550dc,43,50),(45777,43,55),(0x679b9,45,45),(0xbeaeb,45,48),(0xa560f,45,51),(47411,45,54),(0x1e996,45,57),(0x35207,46,52),(0x44de5,47,49),(45582,47,52),(0x1d80c,47,55),(0x140a38,48,49),(0xb14da,48,52),(32747,48,55),(0x11b62a,48,57),(0xd9302,49,50),(0xd6ee5,49,51),(0x142d6d,49,53),(0xb7433,50,53),(0x250d5,50,54),(0x19001d,51,54),(0xe3726,51,57),(0xb9daf,52,52),(0x1cd86,52,54),(25618,53,55),(96968,53,56),(0x8e2b7,54,56),(0x1e2a45,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(483,![40,-14,20,-19,-21,28,19,-31,1,-13,2,-8,11]),(64567,![3,-3,-3,4,4,2,0,1,-1,-2,2,-1,-2]),(425,![8,-4,0,-9,18,11,-24,10,-31,-26,-40,40,29]),(622,![2,4,31,40,1,-24,3,-14,3,-23,24,23,12]),(582,![19,-4,-20,5,4,-22,19,4,-6,26,3,-2,40])]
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
theorem conclusion : AffineWireTree.Solves t5757 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5757

namespace W113Vega13.C00.N5758
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5758
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5758.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1304ff46def8c840feea,0x110101011201,[.raw 2 0x35ddd7d 8 0x133020130020c04]⟩,⟨2,0xf05aba49784b6f8d01c,0x1112101011001,[.raw 2 0x15ddd7d 10 0x1370136013506013002]⟩,⟨2,0x5d88c3417d940a2b2e4,0x110101011120,[.raw 2 0x35ddd5f 17 0x1e32052d1e2b012716213c0b0131020c04]⟩,⟨2,0x2d67e881ac8467d2a966,0x200100111100,[.raw 2 0x3fdf55f 32 0x12b021938323619354b34193219314b2e04280127281d0a163c0e640c02931b]⟩,⟨2,0x255a18943ee4bffb1ee6,0x1001010100120,[.raw 2 0x1f777df 29 0x130020c0414380f3605350f32052d14240c21041d0217081604122817]⟩,⟨2,0x5397f84629cd3c65972,0x1001010200110,[.raw 2 0x1f77fd7 27 0x130020c04053805370a3605330a240220021c0219021602120f15]⟩,⟨2,0xfc2ae16d3394e2f94cc,0x110101021101,[.raw 2 0x35ddf5d 12 0x1330201320131012b020c08]⟩,⟨2,0x43fb5a54f9bef6200fe,0x200100111000,[.raw 2 0x3fdf57f 22 0x13802012a01290128012701261421141a460e01af11]⟩,⟨2,0xa49bd18cba2998b61ce,0x211011000111,[.raw 2 0x3d75fd5 21 0x53305300a2c0220021b021a040e140f0138020c04]⟩,⟨2,0x18447ece59536502e2bc,0x1211011000111,[.raw 2 0x1d75fd5 22 0x12a01290128012701261421141a460e01af11013802]⟩,⟨2,0xb47d04686a328ca612,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,0x1ca2324281bfb6a4f58a,0x1001120111000,[.raw 2 0x1f5f57f 42 0x8813803903501e13406a03204bf310229172802de2404ba1801b41701fa1402de0c1392190136020204]⟩,⟨2,0x4790e29970b329f9918,0x1011011200111,[.raw 2 0x1d75fd5 22 0x12a01290128012701261421141a461501af11013802]⟩,⟨2,0x59f3f1a60b8800265ac,0x110021000111,[.raw 2 0x35fdfd5 42 0x13602020408813803903501e13406a03204bf310229172802de2404ba1801b41701fa1402de0c139219]⟩,⟨2,0x39bcacc2fbe8704ac1e,0x1001011200111,[.raw 2 0x1f75fd5 14 0x12e020202000601380137013606]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5758.length) := [(0xbc4e2646f6694e886564,3,29),(0x2538f72c95a66dda6198,12,18),(0xb65968b69a19b9bdfde8,12,26),(0x3be0aa3f58f99cc5e8f2,13,49),(0x713056fc65d8102291b8,13,53),(0xc4f546e9a4e7fa2f46e,14,45),(0xa014aa33ebe393182fc,15,22),(0x1550ee92669ae1f5a784,17,36),(0x345011fe54e181a1bf7a,18,56),(0x3f06a29077b9dcb908c0,20,24),(0x1342c6ffd951225fe114,20,36),(0x119c7b34e5a1a5154548,20,48),(0x1d6210c9b5e6747b5b0,21,49),(0x961b018d3feda3362ac,21,55),(0x3d049e15de8318f876c,22,24),(0x47480e42b402861799e6,22,51),(0x1ab8144cfd9bc9bde6b0,22,52),(0x595f873a2b590725bb50,22,54),(0xf6580e898c78892a8ac,23,29),(0x6c11738333ab7f35160,23,36),(0x2d7162f1d5db2b3bb4c2,23,50),(0x2902c1b9780a7b184256,23,55),(0x92fdfd6a79638141490,23,56),(0x1e55feb93209f5258168,24,25),(0x64f64c25db2d5975254,24,29),(0x4475ca97d7a828e20e,24,41),(0x7e5b47bafe794b9ec2e,24,46),(0x13d382efabda68ad6432,24,49),(0xc5817280268b6047bde,24,50),(0x6d8bd12a34f8d7419458,24,52),(0x1fd2abf5eb0fde668060,24,53),(0xb412891e4f0607856f7c,24,56),(0x4e4821448d08062685f8,25,49),(0x22ce7d64ba2a61094764,25,56),(0x8a4fbec53bad23d1118,26,36),(0x117d14f757820ab1a020,26,50),(0x209719c993c37e95cade,26,56),(0x407a83ffb849e70f4678,27,54),(0x239a1e7ffb07b17a03e0,28,36),(0x10b6f22119a0b9f654e8,29,31),(0x2680fdc6dce4a43f0d4,29,33),(0x26ba034e6ef1618dd422,29,45),(0x5e1a754336f3fe754a7c,29,50),(0x3b4dbfb9439aad27618a,29,53),(0x20ba2c9ca30158d7a618,30,55),(0x3c9ee38f5f7ea9f33cea,31,50),(0xbcbaaeb8ffa3c9c5188,31,52),(0x892b624f0e491f44980,32,36),(0x692099c6fc792c791bc,32,54),(0x1c0cfd1480190422afd8,32,55),(0x345c98e2e52d0944c762,32,56),(0xfa590a2abe667cdd0fe8,33,36),(0x127e4536dd69d92124d8,33,50),(0x7da5de321b2d62e46ea,33,52),(0xaa760a0179731ca45468,33,56),(0x11fe1641898faf86efa6,36,38),(0x846d7ac32167237ff6,36,39),(0x80bf36898de2d62eb8,36,41),(0x544f31ab9f2d6406458,38,54),(0x36375562348022662ff,39,48),(0x145ee12b84a8cc03254,39,55),(0x456e8b4ecf887fa9770,40,49),(0x839412c8ce24f6114e,40,50),(0xff82432429be4265883,40,51),(0x15c70d698e995b7060d,40,56),(0x124b5141de74e83fde7,41,49),(0x17cf3006c0d8087b2d3e,45,45),(0x16e4e6b25a420107c4de,45,48),(0x2ed7f6be5fb71073ce4e,45,51),(0x9047b814f2af895360c6,45,52),(0x3d61188622096a9a2e87,46,55),(0x2b1ac46812b12723ba1,48,54),(0x4918d8d57e31901fb31e,50,50),(0x94ce30f356d48a0cfb65,50,52),(0xab6c0d0784567ce98ed1,50,53),(0xad1a61d5eb3a1d26cb67,52,52),(0x5d6b43448a7344e5c2f1,52,53)]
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
theorem conclusion : AffineWireTree.Solves t5758 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5758

namespace W113Vega13.C00.N5760
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5760
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5760.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xa75e76ef0082385272,0x110101010021,[.raw 2 0x35dddfd 14 0x1380224020a060130020c020306]⟩,⟨2,0x64cf82b7672e275124,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b020a3605310f2e0a24021d021902170416061504120a0c320a2819]⟩,⟨2,0x4bc1f5c4529c525e8e,0x1001010100120,[.raw 2 0x1f777df 14 0x130020c0401380224020a020308]⟩,⟨2,0x30c54c11c9cce5b82c,0x110101011201,[.raw 2 0x35ddd7d 8 0x133020130020c04]⟩,⟨2,0x521761ac71c1c13644,0x200100111100,[.raw 2 0x3fdf55f 33 0x12b023238643619354b3432324b31192e06280427281d0a16460e02ac0c03901b]⟩,⟨2,0x2b4d6b52015fb881fc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x943b31a23d1efa3742,0x1001010101120,[.raw 2 0x1f7775f 14 0x130020c02030601380224020a06]⟩,⟨2,0x34fb0d346523e2fd84,0x101001010021,[.raw 2 0x377ddfd 25 0x138020a32052e052d052b3224022002180a16021404102315]⟩,⟨2,0xd9270833ae6822aa4e,0x1211011000011,[.raw 2 0x1d75ff5 33 0x3238643619354b3432324b31192e06280427281d0a16460e02ac0c03901b012b02]⟩,⟨2,0x514059f00fa2d30152,0x1010200110,[.raw 2 0x3f77fd7 12 0x13002013502240223020a08]⟩,⟨2,0x259a88d4ff8a464a40,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x9b16b2cd635fd009fe,0x110101011102,[.raw 2 0x35ddd5f 8 0x133020131020c04]⟩,⟨2,0xbb36b54b8de95f914,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110131020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5760.length) := [(0x2b868edbd07dd408194,3,24),(0x3db8571c4c400eb3dcc,3,43),(0x1b2b0354681488155c,3,52),(0x3b06016d434f0b508,9,40),(0x2e27fd0a111550a2c14,10,14),(0x1b2475bf9a32d0775d0,10,22),(0x6d4bac630688e416d0,10,24),(0x4ad66c8572db478888,10,40),(0xa0422321c1b5eacba78,10,45),(0xbeab10535ac022ce63e,10,53),(0x170a1819cd31ef82bdc4,10,54),(0x11dbf8e20496d1ed4718,12,12),(0x9e63a51e48751e44c54,12,24),(0x32310fdddeb281358fa,12,50),(0x60826d4ab10426f638,13,36),(0x18a6c4ac27e58f43252,13,53),(0x185fcb89a2ca2e725c,13,55),(0x40f1bceedd4ff55ce8,14,14),(0x1e9be5e814f7fc4d15c,14,36),(0x43b2214de59340fca,14,40),(0x197f3fc8dfbf347aafc,14,45),(0x1143c1ff618f411a19c,14,49),(0x913b63ba9602a8d3e6,15,49),(0xa37b3465bf195e4f20,15,53),(0xc65dd478a5258ad60,21,40),(0x56ecd84fa3bab3cee,21,42),(0x369a2f819fc858fd38,21,49),(0x4e5d6abaa428bf7aa0,22,22),(0xe33822baa31476982,22,40),(0xb47dc262835159bb0a,22,45),(0x154f35f797b73f02de4,24,29),(0x33d1f89de385d390bf4,24,36),(0x3de5bd6dad41a9dc3a,24,40),(0x3229a39e7d7ba973a4c,24,45),(0x2307ed46c04f570c4a2,24,49),(0x246e205ef4c0111703e,24,50),(0x1c2852481348b1977d4,24,52),(0xfaa84a6fb5c43ac0dc,24,54),(0x47868e758e10b7c490,26,55),(0x43183010b4573a4204,28,51),(0x9e1ccf503e70b269a0,29,29),(0x5b627151a59551f7b90,29,36),(0x2627b2ea4029aa8f6f2,29,50),(0x1f210c420cdaef7e8,29,51),(0x8589f40f989290eaaa,29,54),(0x1f190f7223c628685c6,29,55),(0xb0c9e8ab0d0e1686c,32,32),(0x5e91a0c2b563d97788,32,36),(0x9cfbeced9a549f580,32,40),(0x7a723eb98c18f61f92,32,51),(0x2cbd46c6a4937f59066,34,55),(0x3244db939e0e7cb5a18,35,49),(0x635a544cc40b5fa90a,36,38),(0x4f5a2c21cbcf95331d0,36,43),(0xcfcd6f09664a34966e0,36,51),(0x5aee80e1187fb8c2e42,36,54),(0x31c75695150516450a,36,56),(0x153cde7d8666c7f854,38,45),(0x1db89897bda32534a3,38,49),(0x10d12b528a829a6804,40,50),(0xb0e1403e9a79d57cb,40,51),(0xbc10d5edcc3b6695c,40,53),(0x27d8ee68911d70e283,40,56),(0x3a1a7a1c37a41022d77,43,43),(0x2148764bc9a062bc456,43,51),(0x327c8d8f6d80851373d,45,45),(0x3778782f086919a2a49,49,50),(0x17e15823bab97328b66,49,55),(0x12744341746eb5b38cd,50,52),(0x3c4da97b3f7fb9532b,50,53),(0x3a51030005088ccaf6c,50,55),(0x4c474b7e79940d8d9a,51,51),(0x1e3faa05d6f43b44386,51,53),(0x271be7448566b448198,52,52),(0x49ef854c173984d3ef7,52,55),(0x460f214eedcf3dad70e,53,54),(0x61584402d7fe090909e,53,56),(0x892617b31cd4af52b0,54,54),(0x1030b4e1367b1ff1c37,55,56)]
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
theorem conclusion : AffineWireTree.Solves t5760 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5760

namespace W113Vega13.C00.N5761
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5761
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5761.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2be892fab5576c8,0x110101011201,[.raw 2 0x35ddd7d 8 0x133020130020c04]⟩,⟨2,0x52d01c9c7f27e,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x173076dd51975de,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1ab9546cfd764e6,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xde5cf500677e32,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b0214380f3605320a2e0a23081d04190616061506122815]⟩,⟨2,0xa848ca0ca9715c,0x110100211100,[.raw 2 0x35dfd5f 25 0x12b020a040537053505310a2e0a2402190216041502121913]⟩,⟨2,0xd5854512859904,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2492e9bd8219504,0x101201010011,[.raw 2 0x377ddf5 19 0x537053505300221041d021802130f0f013802]⟩,⟨2,0x11004155c0a302c,0x1010200110,[.raw 2 0x3f77fd7 12 0x13002013502240223020a08]⟩,⟨2,0x814d6fbec5bc5c,0x2010100110,[.raw 2 0x3ff77d7 8 0x130020135020a04]⟩,⟨2,0x1453889431aa1be,0x110021000111,[.raw 2 0x35fdfd5 16 0x1360202040138013501320131012b0a]⟩,⟨2,0x25f8024d9e3a0ba,0x1010210101100,[.raw 2 0x1df775f 19 0x138020537053505300221041d021802130f0f]⟩,⟨2,0x100c9f17c26136a,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x9de34890b8c20c,0x110101011102,[.raw 2 0x35ddd5f 8 0x133020131020c04]⟩,⟨2,0x31b53b218407a72,0x1001010200011,[.raw 2 0x1f77ff5 24 0x131020c04012a012901280127012614214620141a01af11]⟩,⟨2,0x27b23a91df5224,0x1001010100021,[.raw 2 0x1f777fd 17 0x131020c041e32052d1e2b012716213c0b]⟩,⟨2,0x7e4482458a14e2,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5761.length) := [(0x8a80e5ca83d197c,3,15),(0xad6541c2a238dc4,3,24),(0xfda66a14d3a7f84,3,29),(0x130ed0bfc9ba2ca2,3,50),(0x56afacb0c17bf50,12,14),(0x3ed411cb62851ea,13,49),(0xfe09d2bf14a934,13,53),(0x2678f2be977dbe4,13,55),(0x71e12a6d992cac,14,14),(0x276abe046048e4a,14,45),(0x4c3d02f40dad312,15,55),(0x4848707eb30e79e,18,43),(0x1b71607e3375320,18,51),(0x25dfc4031e4af70,19,53),(0x2fdfe11e7a328a,19,55),(0xaa4d029e3ec37e,20,50),(0x230aaee08cb12d0,21,55),(0x2415bb7f971ca28,22,48),(0xaf7f8c4d58a8dc,22,49),(0x24cd708e2e8dc10,22,52),(0x45d262d946d7722,22,55),(0xc856f4435dd0930,24,34),(0x48f65a354bbb8e0,24,35),(0x192e307bc2e6216,24,43),(0x52f3290c47a478c,24,45),(0x70ae5093f54dc76,24,50),(0x4c1c4f396022d0c,24,52),(0x942e5cd3d786400,24,56),(0x46c465d5803964,25,43),(0x27e629dbf40bf60,25,53),(0x72d616311696fa4,26,49),(0x86bc33dde2d26f4,26,53),(0x88ba80acb75870,26,55),(0xc142526807008,28,49),(0x1093f22465115ce,28,51),(0xbad1ff73b74bc,28,55),(0x51e534489d7640,29,32),(0xfa0c0916cb8ae4,29,33),(0x5badc23c840875a,29,45),(0xb221431b1c743ee,29,48),(0x8064bea6c9f63ce,29,49),(0x74b72f1903023ba,29,50),(0x9d06575cb1d193a,29,51),(0xb813b3426ccf034,29,53),(0xbc6d26cd71226c,29,55),(0x10db11a8ec51aec,32,32),(0x1663e48355c3f50,32,43),(0x3a0593dcc5b2870,32,51),(0x37fbe92ca028980,32,55),(0x404bb4b3d73ccaa,32,56),(0xd2f12d4407294e,33,52),(0x427989a56563600,33,53),(0x2cb4ec3283ae08c,34,55),(0xc370dec2c1b3c08,35,53),(0xc4faa7496d1e3c,38,56),(0xbef802e1f4faba,40,50),(0x1638d34e7e85aa0,40,51),(0x174c532ef7e10,41,55),(0x34a6fc9e13e13a,42,48),(0x16da9bd7db7b20,42,51),(0xda5282308144f5f,43,43),(0x2b680522c7f1699,43,50),(0x5a90944c609d9,43,53),(0x860dc6914046e57,45,45),(0x13ce60356225b109,45,48),(0xad97b0efcc9ff7b,45,52),(0x19bc5ffcc46a35f,48,53),(0x6d63387dd85baf9,49,49),(0x65b388443948412,49,50),(0x53b8bb18bc3f01a,50,52),(0x39ab81255ee219b,50,53),(0x8cc38623298093,50,56),(0x10086c24232fbd1a,51,54),(0xf89441a40c4937,51,56),(0xe10e6b36942f93d,52,52)]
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
theorem conclusion : AffineWireTree.Solves t5761 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5761

namespace W113Vega13.C00.N5766
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5766
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5766.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,70648,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201380137012f06]⟩,⟨2,0x30f66,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1a178,0x100100211100,[.raw 2 0x37dfd5f 32 0x12b022d3850370f3641353c31782e1e2d062828244623101d2416141501eb1b]⟩,⟨2,0x2cbd8,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1380137012f06012b02]⟩,⟨2,161,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1bd26,0x1001010110021,[.raw 2 0x1f775fd 10 0x131020c020406012d02]⟩,⟨2,62167,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020304013702]⟩,⟨2,62648,0x110101011201,[.raw 2 0x35ddd7d 8 0x133020130020c04]⟩,⟨2,11169,0x110101011120,[.raw 2 0x35ddd5f 17 0x1e32052d1e2b012716213c0b0131020c04]⟩,⟨2,48882,0x1010101120,[.raw 2 0x3f7775f 12 0x13002030401360224020a06]⟩,⟨2,0x1e671,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,15160,0x110101021101,[.raw 2 0x35ddf5d 12 0x1330201320131012b020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5766.length) := [(4133,0,0),(8359,0,1),(8404,0,2),(8285,0,3),(8099,0,4),(8169,0,5),(8415,0,6),(8428,0,7),(8498,0,8),(8488,0,9),(8420,0,10),(8276,0,11),(8391,0,12),(4143,1,1),(8505,1,2),(8516,1,3),(8102,1,4),(8660,1,5),(8390,1,6),(7923,1,7),(8269,1,8),(8207,1,9),(8309,1,10),(8349,1,11),(7876,1,12),(4203,2,2),(8447,2,3),(8587,2,4),(8406,2,5),(7974,2,6),(8374,2,7),(8144,2,8),(8126,2,9),(8280,2,10),(8558,2,11),(8260,2,12),(0xa9cbf,2,49),(3913,3,3),(8404,3,4),(8413,3,5),(8567,3,6),(8203,3,7),(8227,3,8),(8289,3,9),(8231,3,10),(8005,3,11),(9073,3,12),(0x8c226,3,14),(0x488a8,3,29),(0x2afb82,3,43),(0x8d332,3,51),(0x201456,3,56),(3598,4,4),(8301,4,5),(8875,4,6),(8133,4,7),(8886,4,8),(8918,4,9),(8685,4,10),(7967,4,11),(8047,4,12),(3752,5,5),(7787,5,6),(9298,5,7),(8651,5,8),(8685,5,9),(8755,5,10),(8503,5,11),(8520,5,12),(3968,6,6),(9104,6,7),(8437,6,8),(8369,6,9),(8509,6,10),(8629,6,11),(8193,6,12),(0x2c29b,6,49),(3625,7,7),(8107,7,8),(8119,7,9),(7916,7,10),(8022,7,11),(8276,7,12),(4011,8,8),(8038,8,9),(8052,8,10),(8343,8,11),(8527,8,12),(4004,9,9),(8108,9,10),(8407,9,11),(8463,9,12),(4054,10,10),(8138,10,11),(8367,10,12),(0x20c934,10,36),(4104,11,11),(8757,11,12),(3701,12,12),(0x27e0e9,12,24),(0x1defc0,12,43),(0x13145f,12,53),(0xb8cb6,12,54),(0x210f2,13,47),(0x23a14,13,54),(79230,14,24),(0x19b2e,14,53),(0x20a23,15,49),(35807,15,51),(70017,16,51),(0x2a391,22,36),(0x1fd87,24,34),(0x66dc2,24,35),(27112,24,40),(0xcf3a9,24,45),(0x11c239,24,49),(0x1a75c,24,51),(0x44bfa,24,55),(0x4cac4,24,56),(0x42cb9,25,49),(0x631e5,25,56),(28859,26,49),(46983,27,49),(0x5051e,29,47),(0x19c75,29,49),(0x6e949,29,51),(0x3cde4,30,49),(0x20814,30,51),(0x3030d,31,51),(0x2c716,32,36),(0x2c180,32,49),(0x3e2ab,33,36),(0x243e4,33,49),(0x13a1ee,35,36),(0x247b30,35,56),(0x2072e5,36,43),(76837,36,44),(0xd26a8,36,45),(0x259de,36,48),(0x19f527,36,50),(0xa4183,36,51),(0x172c4c,36,56),(13180,40,51),(41396,40,53),(8025,40,54),(8549,42,53),(0xaec07,43,43),(0x136fae,43,52),(0xee852,43,56),(0xacfc4,45,45),(0x18b20,45,53),(0x11f09a,47,50),(53214,47,56),(4455,48,56),(0x6656d,49,50),(0x4acd9,49,53),(0x547ef,50,51),(0x1a69a2,50,56),(0x8bfcb,51,56),(0x620d6,52,52),(0x46375,52,53),(33653,54,54),(87656,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(205,![2,-9,6,-9,-10,33,25,-40,-10,-8,-14,-14,2]),(1924,![10,2,-13,-4,40,7,-8,1,-19,-19,-13,8,10]),(32797,![1,3,-2,-4,0,-3,4,-1,-1,0,3,-1,1]),(94059,![1,-1,0,-1,4,4,1,-4,-2,-2,-3,-1,1]),(1045,![9,-17,-40,-3,25,-12,24,19,7,6,5,-9,-3]),(1834,![5,-17,-7,30,0,12,-7,-6,1,-2,-2,16,-40]),(367,![11,-9,-8,-4,-7,-7,-4,10,-3,-2,-28,40,19])]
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
theorem conclusion : AffineWireTree.Solves t5766 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5766

namespace W113Vega13.C00.N5768
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5768.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x37188,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,8428,0x100100211100,[.raw 2 0x37dfd5f 26 0x12b024b3932324b31192e0229032814200a1914163c1501fa15]⟩,⟨2,0x2a9e7,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2b2e6,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x259f5,0x1001010100120,[.raw 2 0x1f777df 16 0x130020c040139013301320131012b0a]⟩,⟨2,17338,0x1110101010021,[.raw 2 0x15dddfd 12 0x1360224020a060130020304]⟩,⟨2,0x349d8,0x110101011021,[.raw 2 0x35ddd7d 16 0x139013301320131012b0a0130020c04]⟩,⟨2,27512,0x1010101120,[.raw 2 0x3f7775f 12 0x13002030401360224020a06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5768.length) := [(12476,0,0),(24302,0,1),(24226,0,2),(24395,0,3),(24630,0,4),(24287,0,5),(24510,0,6),(23939,0,7),(23903,0,8),(24669,0,9),(23439,0,10),(24880,0,11),(24908,0,12),(0x1a439,0,56),(11915,1,1),(23980,1,2),(24863,1,3),(24472,1,4),(25029,1,5),(24004,1,6),(24465,1,7),(24413,1,8),(24227,1,9),(24765,1,10),(24214,1,11),(24058,1,12),(12089,2,2),(24832,2,3),(24435,2,4),(24876,2,5),(24085,2,6),(24335,2,7),(24346,2,8),(24250,2,9),(24597,2,10),(24323,2,11),(24158,2,12),(11820,3,3),(24299,3,4),(23570,3,5),(24712,3,6),(24423,3,7),(24407,3,8),(24485,3,9),(0x3d7c7c,3,10),(24372,3,11),(24732,3,12),(0x95fb7,3,24),(0x1999ea,3,29),(4796,3,40),(0x566c95,3,43),(0x36b04,3,49),(0x81452,3,51),(0x13494b,3,57),(12254,4,4),(24123,4,5),(24499,4,6),(24082,4,7),(24076,4,8),(24552,4,9),(23719,4,10),(24703,4,11),(24735,4,12),(11735,5,5),(24766,5,6),(24477,5,7),(24405,5,8),(24551,5,9),(24022,5,10),(24308,5,11),(24700,5,12),(12116,6,6),(24218,6,7),(24267,6,8),(24307,6,9),(24389,6,10),(24476,6,11),(24311,6,12),(12319,7,7),(24669,7,8),(24115,7,9),(25138,7,10),(23958,7,11),(23831,7,12),(12349,8,8),(24148,8,9),(25136,8,10),(24005,8,11),(23887,8,12),(12177,9,9),(24038,9,10),(24545,9,11),(24487,9,12),(12899,10,10),(23517,10,11),(23605,10,12),(0x28f4d,10,45),(0x114dda,10,51),(0xccd37,10,56),(0xa45de,10,57),(12426,11,11),(24881,11,12),(12361,12,12),(0x1225d5,12,36),(0xc791a,12,56),(0x2806f,13,52),(89048,14,24),(0x83063,14,36),(0x41332,14,49),(28915,14,53),(0x1d67b,15,52),(5929,15,57),(59386,22,22),(0x2e9fb,22,24),(0x157279,22,36),(25629,22,45),(82430,22,49),(0x55501,22,56),(0x18810f,24,35),(36828,24,40),(24348,24,46),(0x44fab,24,50),(0x54a22,24,52),(0xb4152,24,57),(67921,28,49),(0x477ef,29,36),(3491,29,40),(0x5ff2a,29,47),(43714,29,50),(41612,29,52),(0x1d99f,29,57),(0x6849a,35,43),(0x7a81e,35,49),(0x74cb90,36,43),(0x65a56,36,51),(0xb2bf6,36,52),(0x152e9f,36,53),(62065,36,54),(0x2a66f,36,57),(16598,38,49),(4225,40,43),(187,40,49),(55991,40,53),(13064,40,54),(11457,40,57),(0x16bcb4,43,51),(0x1e1334,43,52),(24424,43,53),(0x1fd93,44,49),(0x150c79,44,51),(0x66ace,45,49),(0x2d682,45,51),(0xb4aed,49,50),(0x902d4,49,51),(0xa18f6,49,52),(0x124ae8,50,51),(0x6f560,50,52),(0x1de6f8,50,57),(0x5b247,51,51),(0x2c11b,51,56),(0x16f9ff,51,57),(0x2b702,52,52),(0x116fc7,52,53),(2299,52,56),(0x35dda,53,56),(69099,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(94223,![1,2,-2,2,4,-2,-3,1,-1,-1,-1,1,1]),(0x20204,![2,0,0,0,2,4,-1,-4,-2,-2,-1,-1,2]),(469,![19,0,16,-40,14,-19,10,9,7,-5,-17,-6,20]),(0x42795,![1,0,-4,0,3,-3,0,3,1,1,0,0,0]),(110,![6,-3,-40,1,35,-31,-4,27,13,6,0,0,-2]),(1172,![25,-7,-3,3,16,1,4,-19,-19,10,-40,22,24]),(1229,![8,-30,-22,31,11,40,-18,-6,-4,-10,13,2,-13])]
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
theorem conclusion : AffineWireTree.Solves t5768 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5768

namespace W113Vega13.C00.N5769
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5769
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5769.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,1328,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x260ab,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,99040,0x100100211100,[.raw 2 0x37dfd5f 31 0x12b02143723351e313c2e0f2d03280a2428230a1d121608153c0c1e0a731b]⟩,⟨2,1445,0x1010121100,[.raw 2 0x3f7775f 12 0x13902030401360224020a06]⟩,⟨2,35790,0x1101001020011,[.raw 2 0x177dff5 12 0x1360201390224020a020308]⟩,⟨2,92901,0x1111001020011,[.raw 2 0x157dff5 12 0x136020a0401390224020306]⟩,⟨2,0x2a97a,0x1010101120,[.raw 2 0x3f7775f 12 0x13002030401360224020a06]⟩,⟨2,25319,0x1010100120,[.raw 2 0x3f777df 12 0x1300201360224020a020308]⟩,⟨2,54701,0x111021000011,[.raw 2 0x357dff5 12 0x12c0201390224020c020308]⟩,⟨2,65132,0x110101011201,[.raw 2 0x35ddd7d 8 0x133020130020c04]⟩,⟨2,60728,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1390224020c020308012c02]⟩,⟨2,15803,0x1110101011021,[.raw 2 0x15ddd7d 12 0x1360224020a020308013002]⟩,⟨2,9646,0x1001010110021,[.raw 2 0x1f775fd 10 0x131020c020406012d02]⟩,⟨2,43071,0x1001010110201,[.raw 2 0x1f775fd 10 0x139020c020006012d02]⟩,⟨2,15604,0x1011011200011,[.raw 2 0x1d75ff5 31 0x143723351e313c2e0f2d03280a2428230a1d121608153c0c1e0a731b012b02]⟩,⟨2,61344,0x1110012000111,[.raw 2 0x15f7fd5 8 0x137020134020304]⟩,⟨2,64410,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,23461,0x1110012001111,[.raw 2 0x15f7f55 8 0x137020304013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5769.length) := [(4502,0,0),(8377,0,1),(7678,0,2),(6209,0,3),(7594,0,4),(6044,0,5),(8141,0,6),(7479,0,7),(7319,0,8),(7140,0,9),(8222,0,10),(7839,0,11),(7385,0,12),(0x4a80a,0,57),(4116,1,1),(7505,1,2),(6722,1,3),(7903,1,4),(6789,1,5),(8008,1,6),(6766,1,7),(7304,1,8),(7375,1,9),(7439,1,10),(7730,1,11),(7558,1,12),(5124,2,2),(7461,2,3),(6596,2,4),(8215,2,5),(6545,2,6),(7735,2,7),(6816,2,8),(5914,2,9),(7072,2,10),(8133,2,11),(6871,2,12),(4331,3,3),(7251,3,4),(8686,3,5),(6824,3,6),(8052,3,7),(7751,3,8),(7827,3,9),(7229,3,10),(7114,3,11),(0x800758,3,12),(0x3f0ce,3,22),(0x40e78,3,24),(0x206a7,3,40),(0x2087fe,3,43),(0x30b13a,3,49),(0x33ec6,3,52),(4225,4,4),(7429,4,5),(7827,4,6),(6543,4,7),(7448,4,8),(8206,4,9),(7156,4,10),(7219,4,11),(8229,4,12),(4687,5,5),(6383,5,6),(7438,5,7),(7341,5,8),(7579,5,9),(6550,5,10),(7121,5,11),(7776,5,12),(4217,6,6),(7392,6,7),(7824,6,8),(7919,6,9),(7955,6,10),(7490,6,11),(7664,6,12),(4526,7,7),(7857,7,8),(7201,7,9),(8413,7,10),(7842,7,11),(6662,7,12),(3864,8,8),(8014,8,9),(7955,8,10),(7424,8,11),(7455,8,12),(4229,9,9),(7316,9,10),(7085,9,11),(8035,9,12),(0x2e33fe,9,36),(4251,10,10),(7805,10,11),(6957,10,12),(0x198cfc,10,52),(0x10c040,10,56),(3835,11,11),(7470,11,12),(3868,12,12),(0x7e678,12,43),(0x3a93d1,12,57),(0x82682,14,36),(21494,14,45),(0x6380c,14,49),(0x21922,15,51),(0x1a948,17,49),(0x1a93a,18,36),(0x1a4ed,18,57),(56154,21,45),(0x2a983,22,22),(0x37ca6,22,35),(0xe22dc,22,36),(21169,22,43),(0x22aaa,22,52),(91127,22,56),(0x30c07,24,35),(0x666ee,24,36),(34836,27,45),(0x279ab,27,49),(30326,29,45),(0x21eb2,29,49),(0x18cf1,29,56),(0x21d47,31,45),(12158,32,45),(0x4e786,32,49),(0x44d7f,32,51),(0x12c0a4,36,43),(0xb22a1,36,51),(943,38,49),(74976,40,53),(47873,40,57),(0x6ec30,43,43),(0xbcfac,43,52),(3954,43,56),(0x9bdf5,44,45),(0x853ea,44,51),(0xeb844,45,45),(66347,45,50),(0x25044,45,52),(0x1dfdd,45,53),(0xe38b9,45,57),(71914,46,51),(0xa197e,47,49),(0x881a8,47,51),(0x9e8e1,49,50),(19784,49,51),(0xd09de,49,52),(0x169e77,49,57),(0x4d1b0,50,51),(0x30fb4,51,56),(0x7a9c8,52,52),(3147,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(23840,![0,0,1,1,0,4,-1,-4,0,-1,-1,0,0]),(1048,![14,-29,-31,27,7,10,-2,7,19,-9,-10,25,-40]),(53003,![3,2,-4,-2,4,-3,-1,-1,-1,0,0,3,1]),(61,![4,10,-6,-17,-29,-40,38,25,11,8,17,4,-11]),(1036,![11,23,28,-34,-4,-7,-13,3,23,-40,-18,-16,23]),(547,![14,2,37,14,-8,-16,-17,20,-40,-8,3,29,-4]),(2094,![33,23,-39,-30,24,-40,31,-20,3,15,13,0,10]),(450,![8,-19,-19,12,-16,-14,5,40,15,0,34,7,-23]),(464,![27,14,40,-25,-14,-16,-3,6,-9,-31,8,12,-10])]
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
theorem conclusion : AffineWireTree.Solves t5769 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5769

namespace W113Vega13.C00.N5770
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5770
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5770.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x74510d5d0e63d084e02fc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xf445c809b666fef1fa5e,0x1001010200110,[.raw 2 0x1f77fd7 27 0x130020c0405370533052d0128282432230621021d041c0a002815]⟩,⟨2,0x127c5d0b9d44605c6d270,0x100100121100,[.raw 2 0x37df75f 8 0x12b020132020004]⟩,⟨2,0x2ea1d244b03bb2476b840,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1a1e7c1e4b02eb3d795e8,0x2100111000,[.raw 2 0x3fdf57f 22 0x13702022a0128012701261421141a3c0e0a0d01af11]⟩,⟨2,0x7bf620203a760172dd1c,0x1002100111000,[.raw 2 0x1fdf57f 21 0x137020c04053305300a2c0220021b021a040e140f]⟩,⟨2,0x53e3d788b11ec9ad6be10,0x1200111000,[.raw 2 0x3f7f57f 21 0x1370205351e24021f021702130210020f0a0e1911]⟩,⟨2,0x1a78531574b7e29cd7ab0,0x1001200111000,[.raw 2 0x1f7f57f 27 0x137020c041e3505311e2f012a142402200c1f021b0c0f040e4615]⟩,⟨2,0xa025b86dc81ca09cf68c,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a04012e020004]⟩,⟨2,0x3b58efbb053c902d3771c,0x1001011200011,[.raw 2 0x1f75ff5 10 0x12e020004012b020a04]⟩,⟨2,0x94f87957556c721f18cc,0x1001010110021,[.raw 2 0x1f775fd 23 0x537053605350f31021a0219040f020d140c1413012d02]⟩,⟨2,0xf89d4c990ad365d683dc,0x110101211001,[.raw 2 0x35ddd7d 27 0x5370533052d0128282432230621021d041c0a0028150130020c04]⟩,⟨2,0x49fde9186f120c27f82,0x1110101211001,[.raw 2 0x15ddd7d 29 0x5370a360a33052d01283c243223042102160612280c280a2d19013002]⟩,⟨2,0x1b99da2dfdb37170fcd50,0x110101011120,[.raw 2 0x35ddd5f 17 0x1e32052d1e2b012716213c0b0131020c04]⟩,⟨2,0x6a0d12c5a9742ce7289c,0x1201011000011,[.raw 2 0x1f75ff5 10 0x12f020c04012b020a04]⟩,⟨2,0x1834a904541e5b77c9c,0x1010110021,[.raw 2 0x3f775fd 27 0x53705350533053219310a2b021a0219020f040d1915012d020c04]⟩,⟨2,0x28367a4632a23c746f836,0x1001010200011,[.raw 2 0x1f77ff5 24 0x131020c04012a012901280127012614214620141a01af11]⟩,⟨2,0x1443be5c3a9a24dfaa4de,0x1010101120,[.raw 2 0x3f7775f 12 0x13002030401360224020a06]⟩,⟨2,0x40ba3212172ab0bae50,0x1011010200011,[.raw 2 0x1d77ff5 12 0x131020c020a06012b020604]⟩,⟨2,0x283305723a53b1dfcc06,0x1100211000,[.raw 2 0x3f5fd7f 30 0x13702032a03ae2404c4232821141f2819141514121410280f740e02ed17]⟩,⟨2,0x6a9b0532fac3e88a6c6,0x110211000111,[.raw 2 0x35f5fd5 27 0x1e3505311e2f012a142402200c1f021b0c0f040e46150137020c04]⟩,⟨2,0x40160c62898f874aae8ee,0x110101001120,[.raw 2 0x35ddf5f 23 0x12d020537053605350f31021a0219040f020d140c1413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5770.length) := [(0x55632dbce9b7a7fc3ff78,3,15),(0x169c799b2d03c517a0781c,3,33),(0xeb2474d8016b9151f7268,10,24),(0x39c890d2734cedf6bb10c,12,17),(0x7ee51f586d3ea5189e8c8,12,23),(0x41d131d229bac95a156fc,12,24),(0x13e299a771272313053420,12,25),(0xa365053b024ec8eb3e82,12,38),(0x330198e6b255195c42a3c,13,13),(0xd90f901be8ee16afda84,13,26),(0x7a6b22094d40bc7e51d2c,13,36),(0x5a26e7992eaa67bd18ff6,13,50),(0x1841cc324b1bb3cb42438,14,14),(0xe0f1cf3c140a28452386,14,48),(0x29230c3b69ef6896c002c,15,15),(0x607eee46b07b99ebf54f8,16,24),(0x25bfc8c27e122d678f4d6,16,50),(0x2799f7d027e48014e35ec,16,51),(0x5a8d3ddc4208c6025766,18,53),(0x1044f4061d5ecb64fc2ce,21,53),(0xf18d1fb61f66ab3b6af0,22,24),(0x8819cf0ff7b4bdebfed4,22,32),(0x10dd3817d316d96b4245c,22,43),(0x4f77a7d775cd5d2c6d9f8,22,48),(0x27e0513587198d31293b8,24,34),(0x5395fb39615a3ead0e414,24,35),(0x66279d2299e24a528b8,24,40),(0xc79a01912a980d9e2d358,24,54),(0x176207d703ff90752df30,25,36),(0x10b77dd2cca489c0653f00,25,49),(0x2facc6c0872f9dff83394,25,53),(0x2d1ee08e4f18c6b2cdf0,25,54),(0xa73f56278039484f935ac,26,36),(0x2e863e3e83a2460b5ba0,26,40),(0xab96015901c7d3b288cb6,26,49),(0x3f1b3a70ba3c71102a102,26,54),(0x60e3bf6a291efea17d360,26,55),(0x75f660b4fb6be24b1205e,29,47),(0x102ca632b437c2d1e8946,29,50),(0x829aa902b6c861c26ef4,31,31),(0x125b5523c6a24b28cdf1c8,31,36),(0x2927ba6b6a9cf26890dac,31,50),(0x29617546e60e19cc2e0e0,32,32),(0xa55a724b16a00f1ff7402,32,43),(0xc960d4a67ebdbf7f59d0,32,48),(0x49d2771acc3ea5bcedbaa,32,55),(0x1494c1a8fd77ea1a65d384,33,36),(0x24404a61a98ba052c04da,33,55),(0x45d1cf6de19937fd2f26,35,42),(0x51791bd75d3d33b4087c,36,38),(0xad94fc58c9b7a323f6a2,36,39),(0x7a949c96df9b8c08ddb4,36,41),(0x1ce7c9b8e2f42d48f6698,38,49),(0x1ce3a0db8f5f2ac0d51fb,38,55),(0x5aaef63f184cdea1e50a,40,43),(0x16fb77357edcca2423ad3,40,50),(0x1eadc8788584313470089,40,51),(0x3245bfa4f04ed21f22fc,40,55),(0x514622cde4963c0b1f2d,41,51),(0x6c4b828d2d795bfe99d1,42,51),(0x11eea61bcdd0eff4a3d5,42,53),(0x41fca59911f63592cede,45,45),(0xc4c609bdc9775b15468c1,45,50),(0x973c5fdb0ab6655164b91,46,53),(0x3fdb2560e3b6b08e7cd1a,49,51),(0xc209adf87df39a3dbfe35,50,54),(0x4df1ef8a368e2dce51f98,50,55),(0x18920e35ec4c61eb7e8a32,52,52),(0xd4d5814110b2b1deecf7f,54,54),(0x677c24961694b6d5feb98,55,55)]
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
theorem conclusion : AffineWireTree.Solves t5770 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5770

namespace W113Vega13.C00.N5774
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5774
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5774.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3ab5f,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,62608,0x100100211100,[.raw 2 0x37dfd5f 31 0x12b0223353231282e232d03280a242823021d0a161015080d640c1e0a731b]⟩,⟨2,9314,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,50078,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1aa4d,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13902012c02]⟩,⟨2,72874,0x10120101100,[.raw 2 0x3ddf75f 19 0x136020a2f052b022102190218040d140c0f0f]⟩,⟨2,15121,0x10210101100,[.raw 2 0x3df775f 21 0x136020a390f2f052b0a240221061d0219320c1411]⟩,⟨2,0x24be3,0x1001010100210,[.raw 2 0x1f777f7 8 0x130020c04013302]⟩,⟨2,50043,0x1112010001111,[.raw 2 0x15f7f55 8 0x138020004013402]⟩,⟨2,62124,0x101201010011,[.raw 2 0x377ddf5 23 0xa390f2f052b0a240221061d02190a0c14110136020c04]⟩,⟨2,3626,0x1011011200011,[.raw 2 0x1d75ff5 31 0x23353231282e232d03280a242823021d0a161015080d640c1e0a731b012b02]⟩,⟨2,0x2a815,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5774.length) := [(1926,0,0),(2075,0,1),(3114,0,2),(2848,0,3),(2851,0,4),(3604,0,5),(2274,0,6),(2884,0,7),(2100,0,8),(2396,0,9),(2282,0,10),(3318,0,11),(2772,0,12),(2400,1,1),(3541,1,2),(2957,1,3),(1914,1,4),(1551,1,5),(2541,1,6),(2319,1,7),(3145,1,8),(2839,1,9),(3071,1,10),(2789,1,11),(2755,1,12),(2451,2,2),(3833,2,3),(1023,2,4),(2588,2,5),(1308,2,6),(3436,2,7),(2379,2,8),(2183,2,9),(3054,2,10),(3336,2,11),(2727,2,12),(0x1b2df9,2,49),(2294,3,3),(1839,3,4),(2181,3,5),(1290,3,6),(4272,3,7),(1348,3,8),(2745,3,9),(3558,3,10),(4162,3,11),(2733,3,12),(0x1cf63,3,13),(0x88aa8,3,14),(0x2f490,3,29),(0x71ba8,3,35),(49378,3,40),(0x1c97b0,3,43),(0x16613f,3,51),(0xbfa75,3,52),(0x1038f2,3,56),(0x35219,3,57),(2139,4,4),(3279,4,5),(3783,4,6),(2199,4,7),(2958,4,8),(2970,4,9),(2419,4,10),(2279,4,11),(2760,4,12),(2054,5,5),(2832,5,6),(2568,5,7),(2954,5,8),(2126,5,9),(2296,5,10),(2096,5,11),(2751,5,12),(2148,6,6),(1622,6,7),(3847,6,8),(3203,6,9),(2254,6,10),(1734,6,11),(2753,6,12),(2109,7,7),(1568,7,8),(2688,7,9),(3468,7,10),(3750,7,11),(2761,7,12),(2294,8,8),(2488,8,9),(2567,8,10),(785,8,11),(2768,8,12),(1798,9,9),(2627,9,10),(3479,9,11),(2787,9,12),(1757,10,10),(2670,10,11),(2761,10,12),(0x5f56c,10,24),(0x5047a,10,47),(2699,11,11),(2763,11,12),(1384,12,12),(0x19eba3,12,24),(0x9abf7,12,26),(0x3110c,12,47),(0x1059d6,12,48),(0x6d7af,12,49),(0x40c270,12,51),(0x15bc56,12,56),(0x10c1b2,12,57),(22720,18,24),(73633,18,57),(98842,22,24),(0x224eb,22,51),(0x26ed5,24,45),(0x46b73,24,54),(55922,26,29),(1954,29,33),(0x59073,29,47),(0x38704,29,50),(0x22afb,29,51),(1404,29,53),(11678,29,55),(0xe9409,32,36),(0x27f4ef,34,51),(0x67f4f,35,36),(0x6f10b,35,43),(0x6afdd,35,49),(0x1141f2,35,57),(0x143c62,36,45),(0x1a1fab,36,51),(0x1097f5,36,57),(38193,40,53),(38560,40,55),(421,40,57),(0x8e1c8,43,43),(0x80b86,43,49),(0x48d4c,43,51),(0x2112d,43,52),(0x29e8f,43,54),(81914,43,55),(0x93563,43,57),(0x14861f,45,51),(0x9d22a,45,54),(0x1284d4,45,57),(0x54bae,47,54),(0x3ca9b,47,57),(0x401bc,48,49),(0x46bda,48,54),(0x47752,49,50),(0x59c64,49,52),(0x3b079,49,53),(0x77b6c,49,55),(0xbc401,49,57),(0x61222,51,54),(37140,51,56),(0xf456a,52,57),(0x2b794,54,54),(53177,54,55),(0x5f7e2,54,57),(9993,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(12783,![1,-4,-3,-2,2,2,3,-1,0,1,-2,0,0]),(1206,![5,-40,-34,-24,25,17,28,-8,4,14,-18,-3,0]),(676,![7,16,-7,0,5,-16,3,-11,-20,20,-14,40,0]),(38098,![0,2,4,0,-4,-1,0,-1,2,0,-1,0,0]),(1404,![3,-17,-40,5,39,8,4,9,-16,-3,11,-2,0]),(501,![39,-17,14,-15,5,40,-10,-13,-1,-25,-21,-6,0]),(333,![15,-19,21,39,-16,1,-32,38,-40,1,9,40,0])]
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
theorem conclusion : AffineWireTree.Solves t5774 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5774

namespace W113Vega13.C00.N5775
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5775
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5775.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x34dfd,0x200100111100,[.raw 2 0x3fdf55f 31 0x12b0241391938192f192e0228141d0a16061406121a0e060d01960c01b419]⟩,⟨2,72682,0x1211011000011,[.raw 2 0x1d75ff5 31 0x41391938192f192e0228141d0a16061406121a0e060d01960c01b419012b02]⟩,⟨2,62800,0x1001010200110,[.raw 2 0x1f77fd7 18 0x130020c040139013401330222020c02030c]⟩,⟨2,66439,0x1120111100,[.raw 2 0x3f5f55f 19 0x5370530052c0221021c06180f0d0139020c04]⟩,⟨2,29082,0x1001010200111,[.raw 2 0x1f77fd5 20 0x130020c02000601390134012b020c020a02030c]⟩,⟨2,73158,0x110101011201,[.raw 2 0x35ddd7d 8 0x133020130020c04]⟩,⟨2,10508,0x110101011102,[.raw 2 0x35ddd5f 8 0x133020131020c04]⟩,⟨2,15225,0x11010200111,[.raw 2 0x3d77fd5 35 0x536053505340a330a310a3014220416040e020d0a0a191701390134012b040c02030a]⟩,⟨2,71121,0x1011010200111,[.raw 2 0x1d77fd5 35 0x5360a35053405312822021806160215080e020d140c231701390134012b020c02030a]⟩,⟨2,22265,0x110012000111,[.raw 2 0x35f7fd5 12 0x1390202040134020c020306]⟩,⟨2,41217,0x120111100,[.raw 2 0x3fdf55f 31 0x1370241391938192f192e0228141d0a16061406121a0e060d01960c01b419]⟩,⟨2,31922,0x10210101100,[.raw 2 0x3df775f 21 0x13602053405310a2f052b0421041d02183c0c0f11]⟩,⟨2,47611,0x1010210101100,[.raw 2 0x1df775f 23 0x136020c04053405310a2f052b0421041d02181e0c0f11]⟩,⟨2,0x2a524,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,49841,0x101201010011,[.raw 2 0x377ddf5 23 0x53405310a2f052b0421041d02181e0c0f110136020c04]⟩,⟨2,16210,0x10110201100,[.raw 2 0x3dd7f5f 23 0x1360205340a2f052b1e230221041d021a0213320c1413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5775.length) := [(5104,0,0),(10165,0,1),(10135,0,2),(10169,0,3),(10247,0,4),(10153,0,5),(10131,0,6),(10204,0,7),(10079,0,8),(10151,0,9),(10197,0,10),(10175,0,11),(10162,0,12),(0xc718f,0,43),(4970,1,1),(9762,1,2),(10280,1,3),(10758,1,4),(10150,1,5),(10044,1,6),(10565,1,7),(9784,1,8),(10070,1,9),(10316,1,10),(10288,1,11),(10163,1,12),(4725,2,2),(10367,2,3),(11226,2,4),(10180,2,5),(9973,2,6),(10873,2,7),(9477,2,8),(9894,2,9),(10422,2,10),(10389,2,11),(10153,2,12),(7638,2,29),(0x1e3266,2,43),(32590,2,49),(5046,3,3),(9875,3,4),(10142,3,5),(10199,3,6),(9998,3,7),(10295,3,8),(10197,3,9),(10112,3,10),(10117,3,11),(10156,3,12),(0x5382d,3,14),(0x140b1e,3,24),(0x17b1b7,3,29),(13953,3,40),(0x445adb,3,43),(0x295a8b,3,51),(0x436e4,3,52),(33756,3,54),(4323,4,4),(10104,4,5),(10458,4,6),(9103,4,7),(11101,4,8),(10441,4,9),(9821,4,10),(9870,4,11),(10149,4,12),(5083,5,5),(10163,5,6),(10161,5,7),(10166,5,8),(10157,5,9),(10104,5,10),(10161,5,11),(10158,5,12),(5065,6,6),(10304,6,7),(10030,6,8),(10146,6,9),(10178,6,10),(10204,6,11),(10143,6,12),(4771,7,7),(10758,7,8),(10331,7,9),(10011,7,10),(9944,7,11),(10210,7,12),(4783,8,8),(10019,8,9),(10343,8,10),(10354,8,11),(10154,8,12),(5098,9,9),(10149,9,10),(10192,9,11),(10172,9,12),(5076,10,10),(10074,10,11),(10123,10,12),(0x15097d,10,24),(0x14b302,10,51),(5044,11,11),(10153,11,12),(5101,12,12),(0x3bff9,12,17),(0xea04b,12,24),(0x7a05a,12,26),(0x476f7,12,33),(0x2854c7,12,45),(87164,12,47),(0x2ca622,12,48),(0x46bb0e,12,51),(0x24620a,12,55),(0x18b46,14,29),(0xf2f69,14,36),(0x2048c,22,49),(0x3487f,22,57),(0x300aa,24,34),(33693,24,45),(84480,24,54),(0x2b4a9,24,57),(94675,26,29),(0x1fd48,29,47),(0x4b78e,29,51),(0x5a335,29,53),(49723,29,55),(27354,29,57),(0x199232,35,36),(0xa46c0,35,49),(0xfaed5,36,43),(0x2e139,36,45),(0x1190a4,36,52),(8291,40,51),(0x1513e0,43,43),(0x41f37,43,45),(0x36c64,43,47),(0x53d2f,43,49),(0x1f9b84,43,52),(0xa9ac0,43,53),(69721,43,55),(0x23c66,45,45),(0x5b372,45,53),(0x142bcd,45,54),(0xe2cb8,45,56),(0x63249,47,56),(0x1604e4,48,49),(0x3d9bc,48,56),(0xdac6c,49,50),(0x14deb9,49,51),(0x3790b,49,53),(78032,49,56),(0x20bf6,50,52),(0xdfbdf,51,52),(0xc062f,51,54),(0x20822f,51,57),(0xc4da5,52,52),(0x15f0d3,52,57),(0x47bf1,53,54),(73686,53,56),(0x11d459,54,55),(0xa28dd,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(28282,![0,2,3,-1,-4,0,1,-3,3,1,-1,-1,0]),(586,![2,16,28,-7,-40,-1,7,-27,25,7,-8,-8,0]),(24041,![4,1,0,1,2,0,0,-3,-1,1,-1,1,0]),(1762,![21,10,34,11,-22,5,-22,23,-25,-40,21,10,0])]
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
theorem conclusion : AffineWireTree.Solves t5775 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5775

namespace W113Vega13.C00.N5776
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5776
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5776.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x24eb91613db2,0x120111100,[.raw 2 0x3fdf55f 8 0x13702012c020c04]⟩,⟨2,0x2355aec71da,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137020c04012c02]⟩,⟨2,0x513af4ba2dcc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x183e5f2ba1ea,0x100100211100,[.raw 2 0x37dfd5f 28 0x12b0201af3801af2e7d2d022a0329052878161e15460d640a03a915]⟩,⟨2,0x1b502b8e3a3a,0x111021000011,[.raw 2 0x357dff5 8 0x12c020137020c04]⟩,⟨2,0xa3bdb6ecbfc,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x186c773a8af0,0x1001010200110,[.raw 2 0x1f77fd7 23 0x130020c040a38052d012814230a220821021c02101e11]⟩,⟨2,0x1203d68f3cb4,0x110101011201,[.raw 2 0x35ddd7d 8 0x133020130020c04]⟩,⟨2,0x1197e591a0c,0x1010210101100,[.raw 2 0x1df775f 23 0x136020c0405380a2f052d052b061d021a0218140c0f11]⟩,⟨2,0x2831a0f8de34,0x1001010201110,[.raw 2 0x1f77f57 14 0x130020c0203060138020b020a06]⟩,⟨2,0x281fa26d8e6e,0x101201010011,[.raw 2 0x377ddf5 23 0x5380a2f052d052b061d021a0218140c0f110136020c04]⟩,⟨2,0x87ca85e5054,0x1101021010011,[.raw 2 0x177ddf5 19 0xa2f052b022102190218040d140c0f0f013602]⟩,⟨2,0x2e8446c24a0,0x110101011102,[.raw 2 0x35ddd5f 8 0x133020131020c04]⟩,⟨2,0x4adb544f4be,0x1011011200011,[.raw 2 0x1d75ff5 28 0x1af3801af2e7d2d022a0329052878161e15460d640a03a915012b02]⟩,⟨2,0xcc30ad85720,0x1011011020011,[.raw 2 0x1d75ff5 8 0x132020004012b02]⟩,⟨2,0x3b8d80fa75e8,0x110101001120,[.raw 2 0x35ddf5f 27 0x12d020a380a3219310a2b0a241422021d081a0218080d320c2d17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5776.length) := [(0x1c6288c0bb400,0,14),(0xc1af6e2914e2,0,51),(0x170224f2baea2,2,49),(0x3fc26edd54e4,3,13),(0x668be9118bb4,3,14),(0x106df1c9f7434,3,22),(0xcd45801c26fc,3,24),(0x18322ae31ae34,3,29),(0xa4130e82792,3,40),(0xd47915855814,3,43),(0x183451a7a524,10,56),(0x6900340a5ddc,12,17),(0x476d35303ec0,12,21),(0x21bdf027c6a88,12,24),(0x4dad3fa20550,12,26),(0xb2dff2d0089c,12,27),(0x83b84c8214b8,12,32),(0xf0babb3a86a,12,38),(0x253f1601d339e,12,48),(0x216910f902532,12,53),(0x28e5e7528fb8,14,29),(0x12ff1881458e8,14,45),(0x7a9e36fb5550,14,49),(0x3744c3ffd446,14,56),(0x2d8ca1961d0,17,29),(0x629407cbe69a,17,49),(0xad818f4c0b4e,18,43),(0xca56f856ddc,18,45),(0x1cccce41a69c,18,47),(0x470cc9ff61e,20,43),(0x15fddef608f0,22,36),(0xa91dc4cc9bc,22,43),(0x5f76ea4cf32c,22,45),(0x9660f7580d24,22,56),(0x202fa65f0254,24,29),(0xf6b18da0a790,24,45),(0x52f1cc0d5910,24,49),(0x6ddf064acec,24,50),(0x3f4850199600,24,52),(0x55911540dbd8,24,54),(0x36a1000800f8,26,29),(0x3a8485c7b0ca,26,49),(0x6f3ec11c5fba,28,56),(0xa5934a023ef0,29,45),(0x972df0473762,29,47),(0xfdd03974128,29,48),(0x572e467fa8de,29,50),(0x6a4e71455a36,29,52),(0x808283c7dda6,29,56),(0x19c7dab977f4,32,54),(0x28c4cb5b186a,32,56),(0x7ccc0bb63ac4,33,43),(0x12c39673191f6,34,51),(0x1a7e6d1d1ed2,36,43),(0x1a10ed63644ee,36,51),(0x10009e68b263,40,50),(0x1f2a16e429ec,40,51),(0xd9349a0deda2,43,43),(0x1338c172c592a,43,54),(0xa8d5ad26015c,43,56),(0x6feddaa01d73,44,51),(0x210ac77ebb474,45,45),(0x5dd9f8c5645a,45,51),(0x3123eea3a01e,45,52),(0x489513b362bc,45,54),(0x8e7e9affe914,45,56),(0x156df1515256f,48,49),(0x74a5e75bd419,48,54),(0xf99c7f1b9854,49,50),(0x9c0e379ecf5a,49,51),(0xa9c27572a38,52,52),(0x1c1e91268bdc,52,54),(0x11c5b6e02262d,52,56),(0xf93d793696be,54,54),(0x70243280bad0,54,56),(0x12307d3e1e89,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5776 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5776

namespace W113Vega13.C00.N5777
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5777
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5777.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x7a258571ad16c5b8a68776,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x10cf4b644e35102f25a8814,0x1211011000011,[.raw 2 0x1d75ff5 30 0x413719320f31232f02281424061f0617041610101a0e100d01b419012b02]⟩,⟨2,0x1976e2b738950a57c8c059a,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,0x1bc63c8496f21fba405f942,0x200100111100,[.raw 2 0x3fdf55f 30 0x12b02413719320f31232f02281424061f0617041610101a0e100d01b419]⟩,⟨2,0x56ae6ab32a76ada0ce700e,0x100100121100,[.raw 2 0x37df75f 8 0x12b020132020004]⟩,⟨2,0x26e5740f7989095a76dc9d,0x1011011200011,[.raw 2 0x1d75ff5 26 0x413728361935192e012902280a1e1a1914160a15018c15012b02]⟩,⟨2,0x2db7846d449a07a00195b6,0x110101000121,[.raw 2 0x35ddfdd 20 0x1370133013002240801320131012b020c02030a]⟩,⟨2,0xb37c599ea9e2fc5de1fd2a,0x110101011201,[.raw 2 0x35ddd7d 8 0x133020130020c04]⟩,⟨2,0x2dba2e122219e5958c7c72,0x1100100211100,[.raw 2 0x17dfd5f 25 0x12b020c040537053605320a310220021f021c021902150f13]⟩,⟨2,0x404440668f2b06f175a12e,0x110101021101,[.raw 2 0x35ddf5d 12 0x1330201320131012b020c08]⟩,⟨2,0x8a9e6d3fd8743a08287566,0x1210111100,[.raw 2 0x3f7755f 19 0x536052f0220021d021a04180a0d0137022404]⟩,⟨2,0x2d8b0af25dc4fd1a677600,0x110101010021,[.raw 2 0x35dddfd 20 0x137013301320131012b02240c0130020c020306]⟩,⟨2,0xa1c7cb9769819593a5e1a6,0x1110201000011,[.raw 2 0x15fdff5 19 0x1370224040536052f0220021d021a04180a0d]⟩,⟨2,0x708a14f9467ff151a2baef,0x1001010200011,[.raw 2 0x1f77ff5 24 0x131020c04012a012901280127012614214620141a01af11]⟩,⟨2,0x265fe7de2b7e0cd39021d2,0x1110101210100,[.raw 2 0x15ddddf 27 0x53705350a34052b0a240a230220040f040e140c0f150131020304]⟩,⟨2,0x9d5a2b76e5f0dccd79b7ea,0x1001010110021,[.raw 2 0x1f775fd 10 0x131020c020406012d02]⟩,⟨2,0x694d32dad096abac2fa368,0x1110100211100,[.raw 2 0x15dfd5f 12 0x12b020c020a060131020604]⟩,⟨2,0x9905e426b884d1921aeffa,0x121001010011,[.raw 2 0x377ddf5 16 0x137013301320131012b0a0136020c04]⟩,⟨2,0x17848b4b9700f5efc78f4,0x1020110101100,[.raw 2 0x1fd775f 16 0x136020c040137013301320131012b0a]⟩,⟨2,0x533173a541b5ba0cd9965c,0x1010210101100,[.raw 2 0x1df775f 27 0x136020c040f3705340f2f0a2b14240421061d021a021906181915]⟩,⟨2,0x9b4a47ace74da0227d6834,0x1112001000011,[.raw 2 0x15fdff5 17 0x137020536052f0220021d021a04180a0d]⟩,⟨2,0x375436e8213ddedb46a389,0x1011200011,[.raw 2 0x3f75ff5 12 0x131020604012b020c020a06]⟩,⟨2,0x113ad5b83744112e69434a6,0x1001010101120,[.raw 2 0x1f7775f 20 0x130020c0203060137013301320131012b02240c]⟩,⟨2,0xd0330aa98ce6cb0ea86f6,0x1010200011,[.raw 2 0x3f77ff5 23 0x13102053204210a200415041202110210040f280c2313]⟩,⟨2,0x16867855aaeaa36bad006b,0x11010200011,[.raw 2 0x3d77ff5 12 0x131020a04012b020c020606]⟩,⟨2,0x2905be02072f4b3072b168,0x1010201011,[.raw 2 0x3f77f75 27 0x131020304053705350a34052b0a240a230220040f040e140c0f15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5777.length) := [(0x74001977b35132cf5d1acc,3,38),(0x2470c2c2feb4082514b798,12,42),(0x1727fd44eed351881cfbf16,13,47),(0x894410428c23c96e2ecfe,13,50),(0xfcb24c6e456dd6ffb7cd2c,14,36),(0x20e79bd722b847d9410646,14,45),(0x5e563c3dfcae45403cb284,16,51),(0xe455f397e508f0686d0f8a,16,55),(0xa720c57f5d040e1c8b5658,20,47),(0x84f3c3fa1c0cedf0597016,21,54),(0x2d3b022d49286b4b8789e1c,22,47),(0x198ab1fa8bfa34de9bf908a,22,54),(0x2a7a54e69fe1f20e255b68,23,24),(0x3f25001ba3e1f4ac986420,24,39),(0x1875141c2bf10104e023850,24,47),(0x67dc070c2ad8fc48c50fa,25,40),(0x54000e08774783b88026f44,25,49),(0x18053c3b2d97cc676724712,25,55),(0x84ca06241b1dce35115868,26,35),(0x55da35f5951902cffbb4e,26,40),(0x5ba964b535f8feef646ea,26,47),(0x2be48ba8e0af8d4a6769780,26,49),(0xaac33e1452cde8523a81b4,27,45),(0x28a6c88ff358d34dd39eeb8,27,47),(0x2ab8e34c2a37547dc88325c,27,54),(0x10abf0e3ef2084de1917224,29,36),(0x26f33fef16aa8407d489e8,29,45),(0x74e893afed1a9fe7d77965a,29,47),(0x2416d652db78986bd467774,29,50),(0x25c53d4c348a50a57f325ac,29,51),(0x13384313c3ca9936a716b1e,29,53),(0x13322ea4cafff34a68a35d2,31,45),(0x35b0713e5d1f63eabd8b24,31,51),(0x27f4a6fde3e4fa1e9121d20,31,54),(0x1ee6d71513cc12b200a7d8c,31,55),(0x5a98b5539715d312efb0896,32,43),(0x907aed8640dc76acb9f252,32,49),(0x25b480b279bc8c81579995a,32,52),(0x1b8b9d366bf4deed5cde68a,32,54),(0x53c7f942238402e85ca64a,33,51),(0x1dde2c3b369a805f5a2350,35,40),(0x6c95f5ac21f5efd3c87d80,36,38),(0x392349cf4efbe950da150c,38,47),(0xac600b5d616ed41f38660f,38,49),(0x225aeb7ea5176d1e2d24a7,38,55),(0x3a5195029f471284121849,39,54),(0x3af2b21c331706e6434030,39,55),(0x2f0d672772f1083520dbbf,40,43),(0x73d275941aa431a7a58b,40,47),(0x2dc6fd9efd78aa81c52244,40,48),(0xac82639fb7607d5e539866,40,50),(0xea6c1e498148b44e644999,40,51),(0x297a8f6bc403044a6b3d7,40,52),(0x447bb4c3a0703a6a4dba0,41,50),(0x30514252dacface21aca3e,41,51),(0x20a9e03460d72934821d64,42,53),(0x2659c9960e0bad3a423f39,42,55),(0x5e842aa8a21c56830911240,45,45),(0x6ddc29ae9c814ff37d1396,48,49),(0x9a1ca939c00a244391b538,48,54),(0x233c2d6422a9ee0c02e9340,50,50),(0x87e125efd71f0ed09b642e0,52,52),(0x147d7df694bc5a08b8b79e0,53,53),(0x55148930f3ae0fedab90d03,53,55),(0x528bea0e22d2775a1adb2e7,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t5777 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5777

namespace W113Vega13.C00.N5780
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5780
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5780.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x60ec67fd6fd513d4dc,0x1010101120,[.raw 2 0x3f7775f 12 0x13002030401370224020a06]⟩,⟨2,0xd05894e1720374078,0x100100211100,[.raw 2 0x37dfd5f 31 0x12b02053705340f321931142d01281424142302160a15280c0a0a14002d1b]⟩,⟨2,0xf8fbb5a522b4dc3404,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x7cfb828b24a23de5a0,0x1001010200110,[.raw 2 0x1f77fd7 25 0x130020c040137013501340233013104240223040a02030213]⟩,⟨2,0x4e663ab7fd9759f9c6,0x110101011201,[.raw 2 0x35ddd7d 8 0x133020130020c04]⟩,⟨2,0x585783e5cb98e79dfe,0x110101011102,[.raw 2 0x35ddd5f 8 0x133020131020c04]⟩,⟨2,0x47434442baf2b854e0,0x110121100,[.raw 2 0x3fd775f 12 0x1360132012b060137020a04]⟩,⟨2,0x6c8421756f9321244,0x10110121100,[.raw 2 0x3dd775f 12 0x1360132012b020a08013702]⟩,⟨2,0x24edc9ce333ac4149c,0x1011010200011,[.raw 2 0x1d77ff5 23 0x131020c020a060a370536052e052b0620021f02180f0f]⟩,⟨2,0x29eb14ba0166f036e6,0x1201001010011,[.raw 2 0x1f7ddf5 14 0x137020135013301300224020a0a]⟩,⟨2,0x926f04b6f76d799d18,0x1101001020011,[.raw 2 0x177dff5 12 0x1370201360132012b020a08]⟩,⟨2,0x4db4aa4760659c426,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1360132012b020c08012c02]⟩,⟨2,0x406b30e0656ff94290,0x100100121100,[.raw 2 0x37df75f 8 0x12b020132020004]⟩,⟨2,0x12fb016170b1537f30,0x111021000011,[.raw 2 0x357dff5 12 0x12c0201360132012b020c08]⟩,⟨2,0x41ef91ad5464010936,0x1111021000011,[.raw 2 0x157dff5 12 0x12c020c0401360132012b06]⟩,⟨2,0x47f2898e34d56bcf66,0x1001010110021,[.raw 2 0x1f775fd 12 0x13701360132022208012d02]⟩,⟨2,0x64cf5f7176e497706,0x1110101010021,[.raw 2 0x15dddfd 12 0x1370224020a060130020304]⟩,⟨2,0x1202961ab7208c7ca8,0x1011011020011,[.raw 2 0x1d75ff5 8 0x132020004012b02]⟩,⟨2,0x615c5f26e876aaa152,0x110101001120,[.raw 2 0x35ddf5f 12 0x12d02013701360132022208]⟩,⟨2,0x403db29640c8b7474,0x1110010201111,[.raw 2 0x15f7f55 23 0x5370a3505311e24142306210616040f040e1413013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5780.length) := [(0x399412b6b22a58b798c,3,24),(0x439637b1ad0b88890cc,12,24),(0x21d4739292015391a90,12,29),(0x520fe59863343fed56,13,55),(0x538cd011e5eed5d9c,14,14),(0x3fb00127514bdab9a98,14,36),(0x22c9c0a92b89d25b92c,14,45),(0x90f7ded099ca55383a,14,49),(0x7313e8218a3fb417ac,14,50),(0xf576cae07905b506c6,14,54),(0xdd2d70ec54e1112cc4,15,52),(0x3790715cf5dc8ccec8,15,53),(0x653cf6134c0e6ebb16,15,54),(0x58cf31685e1dad91a6,16,51),(0x30d963c9d722621d68,18,24),(0x2da9a3a75a1213cde8,20,22),(0x403d5b5a9c5f5ead4,20,24),(0x21e55bf0aa1f5234d4,20,45),(0x1fd2be890993cd74f0,20,52),(0x275a9189fbc1ed313c,22,22),(0x5cb0994b9f336ae434,22,24),(0xd595163669119d9dc4,22,52),(0xc7e5b8e12ccb7ef762,22,54),(0x42a929f8eb8d33e0b8,23,29),(0x13b38234fe62d01c980,23,43),(0x8eaf2a109b893a5d5c,23,49),(0x49892f7269a3c67dd00,24,36),(0x16942dc6af9bd944c96,24,45),(0x50064201d4bce6a034,24,46),(0x5244612cb6dfe52756,24,53),(0x12751a1ca31db3c8a32,25,49),(0xac4ae63131f54e9856,26,53),(0x39e76489572d8b016c,26,54),(0x9c096932831969a090,27,45),(0x1277f581695f0c177e8,27,54),(0x2025e5372ce0a11f2f0,29,45),(0xb7369b205012956b02,29,46),(0xdfc8199d2406534146,29,50),(0x4f8426c9282d240de2,29,51),(0x14fba8e5cc0301cf3d6,29,54),(0x232cfcc9f116a02b174,29,55),(0x15b7c8464999c3b7336,31,51),(0x14311343b64b074be48,31,53),(0x6547b5f19826a219a8,32,32),(0xf3ce4564525c77c3ae,32,43),(0x646ab10ecdb583d422,32,52),(0xe885ea36d9ae18035e,32,53),(0x36791e329ffc4462666,32,54),(0x3026fc1accfb5f749b,38,49),(0x740e3c11120588bb5,38,52),(0x1d1375dbc15ab737f,38,54),(0x137e7117ecc29be3cd,39,50),(0xf433a1c0ac2b1f3d,40,48),(0x1b78358d82e714b773,40,49),(0x55e6144bb278aabe48,40,50),(0x85f4b4f3cd3c1b689c,40,51),(0xb862f58b44438476b,40,52),(0x1342da681dd9c1251e,41,51),(0x3261423b1cc5bafd1,42,50),(0xceb822f92890702b76,43,43),(0x4f2729a3ad2af439f2,43,53),(0x21fd4357bb149757c3,43,54),(0x44fbf1114bfcdd7986f,45,45),(0x406a4a1d74d72d102d,46,48),(0x12e8fbaae242a9e9b6d,47,49),(0x185d449f043a9a0df20,47,50),(0xe55f904653f34b14ce,48,53),(0x9988b8b4b22039ac58,48,54),(0x12658e786424dc7b91,50,53),(0x39efae714182293b5b1,52,52),(0xdc9599cb26f23598b4,53,53),(0x130b3c2dfa466f0c3f4,55,55)]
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
theorem conclusion : AffineWireTree.Solves t5780 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5780

namespace W113Vega13.C00.N5781
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5781
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5781.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x30b59,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2b53e,0x110101011102,[.raw 2 0x35ddd5f 8 0x133020131020c04]⟩,⟨2,73050,0x1010100210,[.raw 2 0x3f777f7 8 0x130020133020c04]⟩,⟨2,43913,0x1001010100210,[.raw 2 0x1f777f7 8 0x130020c04013302]⟩,⟨2,12579,0x1010210101100,[.raw 2 0x1df775f 23 0x137020c04053405310a2f052b0421041d02181e0c0f11]⟩,⟨2,83857,0x120111100,[.raw 2 0x3fdf55f 12 0x1360132012b06012c020c04]⟩,⟨2,72350,0x10120101100,[.raw 2 0x3ddf75f 19 0x137020a2f052b022102190218040d140c0f0f]⟩,⟨2,66672,0x1010120101100,[.raw 2 0x1ddf75f 23 0x137020c040536053405320f2f0a2b0221021a060d1411]⟩,⟨2,54121,0x1011011200011,[.raw 2 0x1d75ff5 29 0x5340f321e31142d01280a24142302210a153c0c0a0a14002d19012b02]⟩,⟨2,64595,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1fe8b,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,11843,0x101201010011,[.raw 2 0x377ddf5 23 0x53405310a2f052b0421041d02181e0c0f110137020c04]⟩,⟨2,9339,0x1101201010011,[.raw 2 0x177ddf5 21 0x53405310a2f052b0421041d02183c0c0f11013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5781.length) := [(14953,0,0),(30941,0,1),(31987,0,2),(31058,0,3),(31515,0,4),(31509,0,5),(29941,0,6),(29713,0,7),(31307,0,8),(30216,0,9),(29835,0,10),(31346,0,11),(30819,0,12),(0x8c725,0,51),(15381,1,1),(30738,1,2),(30747,1,3),(30570,1,4),(30708,1,5),(30952,1,6),(30946,1,7),(30760,1,8),(30979,1,9),(30958,1,10),(30739,1,11),(30806,1,12),(14250,2,2),(30854,2,3),(31113,2,4),(30250,2,5),(31549,2,6),(32668,2,7),(29861,2,8),(30478,2,9),(32145,2,10),(29970,2,11),(30782,2,12),(0x12fbcd,2,29),(15292,3,3),(30045,3,4),(30411,3,5),(31216,3,6),(30952,3,7),(30811,3,8),(31449,3,9),(31092,3,10),(30703,3,11),(30800,3,12),(0x1df9d,3,14),(0x24a64,3,24),(0x15b8ea,3,29),(0x30c6cd,3,43),(0x19b243,3,50),(0x1e6dfa,3,51),(14127,4,4),(29695,4,5),(32077,4,6),(31119,4,7),(30829,4,8),(32951,4,9),(31561,4,10),(30516,4,11),(30809,4,12),(15046,5,5),(31650,5,6),(31502,5,7),(30515,5,8),(31753,5,9),(31555,5,10),(30425,5,11),(30812,5,12),(14911,6,6),(29886,6,7),(31190,6,8),(29768,6,9),(29874,6,10),(31295,6,11),(30823,6,12),(14591,7,7),(31601,7,8),(30621,7,9),(29543,7,10),(31601,7,11),(30835,7,12),(15216,8,8),(30757,8,9),(31433,8,10),(30421,8,11),(30789,8,12),(14509,9,9),(30186,9,10),(31043,9,11),(30818,9,12),(14852,10,10),(31443,10,11),(30794,10,12),(87759,10,24),(0x3eaa0,10,47),(0x108e06,10,51),(0x3f8a5f,10,54),(15204,11,11),(30822,11,12),(15404,12,12),(0x147f35,12,24),(0x8620f,12,32),(0xd3a4a,12,33),(0xea5bf,12,43),(0x28a976,12,45),(0x24c0b,12,48),(0x322cb,12,52),(11709,13,52),(0x30f77,13,53),(0x20b46,14,45),(0x3fb08,14,53),(0x45393,14,54),(20705,14,55),(0x18cd2,15,53),(81895,22,24),(28393,22,33),(25181,22,36),(0x2880b,22,45),(0x2e791,22,47),(0x396b7,22,51),(0x1eca1,22,53),(0x2e4cb,22,54),(0x26569,24,33),(0x3be45,24,45),(0x61116,24,53),(0xa797b,24,55),(85372,26,53),(0x3967a,29,35),(0x27b8d,29,43),(0xa11b5,29,45),(75454,29,47),(0x1a819,29,48),(0xb7bf1,29,50),(0x98eef,29,51),(59090,31,51),(0x4f786,33,43),(0x9c619,33,53),(92769,35,52),(0x4003a7,36,51),(0x1329ff,36,52),(4717,38,53),(3947,40,50),(34946,40,52),(0xc7b01,43,43),(0x37bc8,43,45),(0x192bc9,43,52),(0x6667b,43,53),(0x1a8fa5,43,54),(98132,44,51),(0x97b84,45,45),(0xfbbe6,45,51),(51654,45,54),(0x210e10,45,55),(77418,48,53),(64346,49,50),(0x3b71c,49,51),(0xa8213,49,52),(0x26278,50,53),(0x3065b,50,54),(0x59b79,51,53),(0x60ced,51,54),(0x860f1,52,52),(0x418ab,52,54),(0x473a0,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(977,![6,2,-37,11,40,8,-7,22,-14,-34,8,-8,0]),(185,![34,-5,-38,-13,-38,-29,36,40,-18,31,38,-21,0])]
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
theorem conclusion : AffineWireTree.Solves t5781 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5781

namespace W113Vega13.C00.N5782
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5782
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5782.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3ddeb,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x18a60,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,31454,0x110101011201,[.raw 2 0x35ddd7d 8 0x133020130020c04]⟩,⟨2,24330,0x110101011102,[.raw 2 0x35ddd5f 8 0x133020131020c04]⟩,⟨2,55763,0x1001010100120,[.raw 2 0x1f777df 16 0x130020c04013601330131022402030a]⟩,⟨2,53918,0x110101010021,[.raw 2 0x35dddfd 16 0x136013301310224080130020c020306]⟩,⟨2,44153,0x110101011021,[.raw 2 0x35ddd7d 16 0x13601330131022402030a0130020c04]⟩,⟨2,0x2d6bd,0x1001010101120,[.raw 2 0x1f7775f 16 0x130020c020306013601330131022408]⟩,⟨2,36634,0x110101211001,[.raw 2 0x35ddd7d 27 0x136013501340233013104240223020a0203020002150130020c04]⟩,⟨2,22449,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,96151,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,94724,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5782.length) := [(7847,0,0),(17594,0,1),(17484,0,2),(17437,0,3),(16568,0,4),(16441,0,5),(16727,0,6),(16528,0,7),(16837,0,8),(16851,0,9),(17289,0,10),(16968,0,11),(16951,0,12),(0xbb1df,0,24),(0x1784f4,0,50),(8129,1,1),(16759,1,2),(16374,1,3),(16471,1,4),(17306,1,5),(17171,1,6),(16941,1,7),(17158,1,8),(17138,1,9),(16883,1,10),(16776,1,11),(16814,1,12),(8141,2,2),(16620,2,3),(17510,2,4),(16692,2,5),(16896,2,6),(17261,2,7),(16792,2,8),(16800,2,9),(16445,2,10),(17007,2,11),(16882,2,12),(44364,2,22),(0x2e4bf6,2,36),(8185,3,3),(16678,3,4),(17098,3,5),(17169,3,6),(17031,3,7),(17109,3,8),(17157,3,9),(0x62cf3e,3,10),(16828,3,11),(16878,3,12),(0xd7c7d,3,24),(0x13452d,3,51),(0x7a26b,3,53),(7762,4,4),(17126,4,5),(17264,4,6),(16664,4,7),(17469,4,8),(17448,4,9),(17585,4,10),(16693,4,11),(16799,4,12),(7917,5,5),(16749,5,6),(17491,5,7),(17023,5,8),(17057,5,9),(16934,5,10),(17076,5,11),(16943,5,12),(8344,6,6),(16888,6,7),(16633,6,8),(16635,6,9),(16812,6,10),(16931,6,11),(16883,6,12),(8076,7,7),(16715,7,8),(16719,7,9),(16923,7,10),(16819,7,11),(16960,7,12),(8221,8,8),(16475,8,9),(16614,8,10),(16901,8,11),(16918,8,12),(8244,9,9),(16630,9,10),(16889,9,11),(16947,9,12),(8232,10,10),(16987,10,11),(16918,10,12),(0x9bdc7,10,24),(0x278b96,10,36),(0xd4c3f,10,47),(0x4042d,10,52),(8393,11,11),(16812,11,12),(0x12235a,12,12),(0x5f0dc,12,14),(0x5ef10,12,15),(0x18fbe2,12,24),(0x1a049b,12,33),(0x1422cf,12,53),(23077,13,29),(0x2fae0,14,49),(15401,15,52),(0x47ab0,16,51),(0x49612,20,36),(43001,21,36),(0x22716,22,32),(0x3e7b6,22,36),(14925,22,43),(13384,22,45),(0x6c417,22,48),(0x3552e,22,53),(0x1bc4eb,24,35),(0x1bbbf4,24,36),(3929,24,40),(0x5d481,24,45),(0x5b827,24,49),(0x56018,24,52),(0x5d244,24,53),(0x1dca4,24,54),(0x32e06,26,53),(66254,28,51),(0x31fa7,29,36),(29549,29,43),(0x53518,29,47),(0x73516,29,50),(0x798a5,29,51),(0x1b8bc,29,52),(12781,30,51),(0x1960e,31,51),(0x103aac,32,36),(0x21b60,32,45),(0x43cae,32,51),(0x3098b,32,53),(0x11c86d,33,36),(0x5fdcc,33,51),(0x4ab13,33,53),(0xf34d3,36,43),(0x145512,36,48),(0x4a9b0,36,52),(0x16fac2,36,54),(4485,40,47),(8055,40,50),(44984,43,43),(0x25d9c,43,45),(0x16e4eb,43,49),(0xdc2cf,43,51),(0x19e1eb,43,52),(0xfcb72,43,53),(0xd0aac,45,48),(0x7ce2a,45,53),(74259,48,52),(0x53fe3,49,50),(0x5c13e,49,51),(0xbc8b6,50,52),(0x86749,50,53),(0x3e752,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1528,![8,12,-18,7,40,-10,-11,8,-16,-16,-19,6,2]),(3540,![4,-3,11,4,3,40,-3,-31,-17,-17,-7,-6,0]),(1312,![40,-27,-18,-24,2,14,10,11,7,7,-10,-3,-2]),(390,![21,-1,18,27,-8,8,-22,40,-12,-12,21,-28,-18])]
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
theorem conclusion : AffineWireTree.Solves t5782 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5782

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve5782 : AffineWireTree.Solves t5782 goal := N5782.conclusion
theorem solve5781 : AffineWireTree.Solves t5781 goal := N5781.conclusion
theorem solve5780 : AffineWireTree.Solves t5780 goal := N5780.conclusion
theorem solve5779 : AffineWireTree.Solves t5779 goal := AffineWireTree.combine t5779 l5779 goal solve5780 solve5781
theorem solve5778 : AffineWireTree.Solves t5778 goal := AffineWireTree.combine t5778 l5778 goal solve5779 solve5782
theorem solve5777 : AffineWireTree.Solves t5777 goal := N5777.conclusion
theorem solve5776 : AffineWireTree.Solves t5776 goal := N5776.conclusion
theorem solve5775 : AffineWireTree.Solves t5775 goal := N5775.conclusion
theorem solve5774 : AffineWireTree.Solves t5774 goal := N5774.conclusion
theorem solve5773 : AffineWireTree.Solves t5773 goal := AffineWireTree.combine t5773 l5773 goal solve5774 solve5775
theorem solve5772 : AffineWireTree.Solves t5772 goal := AffineWireTree.combine t5772 l5772 goal solve5773 solve5776
theorem solve5771 : AffineWireTree.Solves t5771 goal := AffineWireTree.combine t5771 l5771 goal solve5772 solve5777
theorem solve5770 : AffineWireTree.Solves t5770 goal := N5770.conclusion
theorem solve5769 : AffineWireTree.Solves t5769 goal := N5769.conclusion
theorem solve5768 : AffineWireTree.Solves t5768 goal := N5768.conclusion
theorem solve5767 : AffineWireTree.Solves t5767 goal := AffineWireTree.combine t5767 l5767 goal solve5768 solve5769
theorem solve5766 : AffineWireTree.Solves t5766 goal := N5766.conclusion
theorem solve5765 : AffineWireTree.Solves t5765 goal := AffineWireTree.combine t5765 l5765 goal solve5766 solve5767
theorem solve5764 : AffineWireTree.Solves t5764 goal := AffineWireTree.combine t5764 l5764 goal solve5765 solve5770
theorem solve5763 : AffineWireTree.Solves t5763 goal := AffineWireTree.combine t5763 l5763 goal solve5764 solve5771
theorem solve5762 : AffineWireTree.Solves t5762 goal := AffineWireTree.combine t5762 l5762 goal solve5763 solve5778
theorem solve5761 : AffineWireTree.Solves t5761 goal := N5761.conclusion
theorem solve5760 : AffineWireTree.Solves t5760 goal := N5760.conclusion
theorem solve5759 : AffineWireTree.Solves t5759 goal := AffineWireTree.combine t5759 l5759 goal solve5760 solve5761
theorem solve5758 : AffineWireTree.Solves t5758 goal := N5758.conclusion
theorem solve5757 : AffineWireTree.Solves t5757 goal := N5757.conclusion
theorem solve5756 : AffineWireTree.Solves t5756 goal := N5756.conclusion
theorem solve5755 : AffineWireTree.Solves t5755 goal := AffineWireTree.combine t5755 l5755 goal solve5756 solve5757
theorem solve5754 : AffineWireTree.Solves t5754 goal := AffineWireTree.combine t5754 l5754 goal solve5755 solve5758
theorem solve5753 : AffineWireTree.Solves t5753 goal := AffineWireTree.combine t5753 l5753 goal solve5754 solve5759
theorem solve5752 : AffineWireTree.Solves t5752 goal := N5752.conclusion
theorem solve5751 : AffineWireTree.Solves t5751 goal := N5751.conclusion
theorem solve5750 : AffineWireTree.Solves t5750 goal := AffineWireTree.combine t5750 l5750 goal solve5751 solve5752
theorem solve5749 : AffineWireTree.Solves t5749 goal := N5749.conclusion
theorem solve5748 : AffineWireTree.Solves t5748 goal := N5748.conclusion
theorem solve5747 : AffineWireTree.Solves t5747 goal := AffineWireTree.combine t5747 l5747 goal solve5748 solve5749
theorem solve5746 : AffineWireTree.Solves t5746 goal := N5746.conclusion
theorem solve5745 : AffineWireTree.Solves t5745 goal := AffineWireTree.combine t5745 l5745 goal solve5746 solve5747
theorem solve5744 : AffineWireTree.Solves t5744 goal := AffineWireTree.combine t5744 l5744 goal solve5745 solve5750
theorem solve5743 : AffineWireTree.Solves t5743 goal := AffineWireTree.combine t5743 l5743 goal solve5744 solve5753
theorem solve5742 : AffineWireTree.Solves t5742 goal := N5742.conclusion
theorem solve5741 : AffineWireTree.Solves t5741 goal := N5741.conclusion
theorem solve5740 : AffineWireTree.Solves t5740 goal := N5740.conclusion
theorem solve5739 : AffineWireTree.Solves t5739 goal := AffineWireTree.combine t5739 l5739 goal solve5740 solve5741
theorem solve5738 : AffineWireTree.Solves t5738 goal := N5738.conclusion
theorem solve5737 : AffineWireTree.Solves t5737 goal := AffineWireTree.combine t5737 l5737 goal solve5738 solve5739
theorem solve5736 : AffineWireTree.Solves t5736 goal := AffineWireTree.combine t5736 l5736 goal solve5737 solve5742
theorem solve5735 : AffineWireTree.Solves t5735 goal := N5735.conclusion
theorem solve5734 : AffineWireTree.Solves t5734 goal := N5734.conclusion
theorem solve5733 : AffineWireTree.Solves t5733 goal := N5733.conclusion
theorem solve5732 : AffineWireTree.Solves t5732 goal := AffineWireTree.combine t5732 l5732 goal solve5733 solve5734
theorem solve5731 : AffineWireTree.Solves t5731 goal := AffineWireTree.combine t5731 l5731 goal solve5732 solve5735
theorem solve5730 : AffineWireTree.Solves t5730 goal := N5730.conclusion
theorem solve5729 : AffineWireTree.Solves t5729 goal := N5729.conclusion
theorem solve5728 : AffineWireTree.Solves t5728 goal := AffineWireTree.combine t5728 l5728 goal solve5729 solve5730
theorem solve5727 : AffineWireTree.Solves t5727 goal := AffineWireTree.combine t5727 l5727 goal solve5728 solve5731
theorem solve5726 : AffineWireTree.Solves t5726 goal := N5726.conclusion
theorem solve5725 : AffineWireTree.Solves t5725 goal := N5725.conclusion
theorem solve5724 : AffineWireTree.Solves t5724 goal := AffineWireTree.combine t5724 l5724 goal solve5725 solve5726
theorem solve5723 : AffineWireTree.Solves t5723 goal := AffineWireTree.combine t5723 l5723 goal solve5724 solve5727
theorem solve5722 : AffineWireTree.Solves t5722 goal := AffineWireTree.combine t5722 l5722 goal solve5723 solve5736
theorem solve5721 : AffineWireTree.Solves t5721 goal := N5721.conclusion
theorem solve5720 : AffineWireTree.Solves t5720 goal := N5720.conclusion
theorem solve5719 : AffineWireTree.Solves t5719 goal := N5719.conclusion
theorem solve5718 : AffineWireTree.Solves t5718 goal := AffineWireTree.combine t5718 l5718 goal solve5719 solve5720
theorem solve5717 : AffineWireTree.Solves t5717 goal := AffineWireTree.combine t5717 l5717 goal solve5718 solve5721
theorem solve5716 : AffineWireTree.Solves t5716 goal := N5716.conclusion
theorem solve5715 : AffineWireTree.Solves t5715 goal := N5715.conclusion
theorem solve5714 : AffineWireTree.Solves t5714 goal := AffineWireTree.combine t5714 l5714 goal solve5715 solve5716
theorem solve5713 : AffineWireTree.Solves t5713 goal := AffineWireTree.combine t5713 l5713 goal solve5714 solve5717
theorem solve5712 : AffineWireTree.Solves t5712 goal := N5712.conclusion
theorem solve5711 : AffineWireTree.Solves t5711 goal := N5711.conclusion
theorem solve5710 : AffineWireTree.Solves t5710 goal := AffineWireTree.combine t5710 l5710 goal solve5711 solve5712
theorem solve5709 : AffineWireTree.Solves t5709 goal := N5709.conclusion
theorem solve5708 : AffineWireTree.Solves t5708 goal := N5708.conclusion
theorem solve5707 : AffineWireTree.Solves t5707 goal := AffineWireTree.combine t5707 l5707 goal solve5708 solve5709
theorem solve5706 : AffineWireTree.Solves t5706 goal := AffineWireTree.combine t5706 l5706 goal solve5707 solve5710
theorem solve5705 : AffineWireTree.Solves t5705 goal := AffineWireTree.combine t5705 l5705 goal solve5706 solve5713
theorem solve5704 : AffineWireTree.Solves t5704 goal := AffineWireTree.combine t5704 l5704 goal solve5705 solve5722
theorem solve5703 : AffineWireTree.Solves t5703 goal := AffineWireTree.combine t5703 l5703 goal solve5704 solve5743
theorem solve5702 : AffineWireTree.Solves t5702 goal := AffineWireTree.combine t5702 l5702 goal solve5703 solve5762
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
    have v3090 : Valid t3090 x := by
      refine push_valid 38 t3089 ⟨l3089, false⟩ x v3089 ?_
      change 0 ≤ evalLinear l3089 x
      rw [e3089]
      exact hpos 3406 (by decide)
    have e3090 : evalLinear l3090 x = signedMass w 3357 := eval_mask w 3357 l3090 (by decide +kernel)
    have v4450 : Valid t4450 x := by
      refine push_valid 38 t3090 ⟨negLinear l3090, true⟩ x v3090 ?_
      change 0 < evalLinear (negLinear l3090) x
      rw [evalLinear_neg, e3090]
      exact neg_pos.mpr (hneg 3357 (by decide))
    have e4450 : evalLinear l4450 x = signedMass w 5436 := eval_mask w 5436 l4450 (by decide +kernel)
    have v5302 : Valid t5302 x := by
      refine push_valid 38 t4450 ⟨negLinear l4450, true⟩ x v4450 ?_
      change 0 < evalLinear (negLinear l4450) x
      rw [evalLinear_neg, e4450]
      exact neg_pos.mpr (hneg 5436 (by decide))
    have e5302 : evalLinear l5302 x = signedMass w 7513 := eval_mask w 7513 l5302 (by decide +kernel)
    have v5500 : Valid t5500 x := by
      refine push_valid 38 t5302 ⟨negLinear l5302, true⟩ x v5302 ?_
      change 0 < evalLinear (negLinear l5302) x
      rw [evalLinear_neg, e5302]
      exact neg_pos.mpr (hneg 7513 (by decide))
    have e5500 : evalLinear l5500 x = signedMass w 7516 := eval_mask w 7516 l5500 (by decide +kernel)
    have v5700 : Valid t5700 x := by
      refine push_valid 38 t5500 ⟨negLinear l5500, true⟩ x v5500 ?_
      change 0 < evalLinear (negLinear l5500) x
      rw [evalLinear_neg, e5500]
      exact neg_pos.mpr (hneg 7516 (by decide))
    have e5700 : evalLinear l5700 x = signedMass w 5842 := eval_mask w 5842 l5700 (by decide +kernel)
    have v5701 : Valid t5701 x := by
      refine push_valid 38 t5700 ⟨l5700, false⟩ x v5700 ?_
      change 0 ≤ evalLinear l5700 x
      rw [e5700]
      exact hpos 5842 (by decide)
    have e5701 : evalLinear l5701 x = signedMass w 3421 := eval_mask w 3421 l5701 (by decide +kernel)
    have v5702 : Valid t5702 x := by
      refine push_valid 38 t5701 ⟨l5701, false⟩ x v5701 ?_
      change 0 ≤ evalLinear l5701 x
      rw [e5701]
      exact hpos 3421 (by decide)
    exact solve5702 x (fun j => hw.nonneg _) (weights_mass w hw) v5702
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := W113Vega13.PhysicalCase.solution
