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
def t5783 := AffineClosure.negative t5701 l5701
def l5783 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,1,-1,1]
def t5784 := AffineClosure.positive t5783 l5783
def l5784 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5785 := AffineClosure.positive t5784 l5784
def l5785 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t5786 := AffineClosure.positive t5785 l5785
def t5787 := AffineClosure.negative t5785 l5785
def t5788 := AffineClosure.negative t5784 l5784
def l5788 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,1,-1,1]
def t5789 := AffineClosure.positive t5788 l5788
def t5790 := AffineClosure.negative t5788 l5788
def t5791 := AffineClosure.negative t5783 l5783
def l5791 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,-1]
def t5792 := AffineClosure.positive t5791 l5791
def l5792 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,-1]
def t5793 := AffineClosure.positive t5792 l5792
def l5793 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1]
def t5794 := AffineClosure.positive t5793 l5793
def l5794 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5795 := AffineClosure.positive t5794 l5794
def l5795 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,1,1,1,1]
def t5796 := AffineClosure.positive t5795 l5795
def l5796 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t5797 := AffineClosure.positive t5796 l5796
def t5798 := AffineClosure.negative t5796 l5796
def t5799 := AffineClosure.negative t5795 l5795
def t5800 := AffineClosure.negative t5794 l5794
def l5800 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5801 := AffineClosure.positive t5800 l5800
def l5801 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t5802 := AffineClosure.positive t5801 l5801
def t5803 := AffineClosure.negative t5801 l5801
def l5803 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t5804 := AffineClosure.positive t5803 l5803
def t5805 := AffineClosure.negative t5803 l5803
def t5806 := AffineClosure.negative t5800 l5800
def l5806 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,1,-1,1]
def t5807 := AffineClosure.positive t5806 l5806
def l5807 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t5808 := AffineClosure.positive t5807 l5807
def l5808 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t5809 := AffineClosure.positive t5808 l5808
def t5810 := AffineClosure.negative t5808 l5808
def t5811 := AffineClosure.negative t5807 l5807
def t5812 := AffineClosure.negative t5806 l5806
def l5812 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,1,-1,-1,1]
def t5813 := AffineClosure.positive t5812 l5812
def l5813 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t5814 := AffineClosure.positive t5813 l5813
def t5815 := AffineClosure.negative t5813 l5813
def t5816 := AffineClosure.negative t5812 l5812
def t5817 := AffineClosure.negative t5793 l5793
def l5817 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t5818 := AffineClosure.positive t5817 l5817
def l5818 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t5819 := AffineClosure.positive t5818 l5818
def t5820 := AffineClosure.negative t5818 l5818
def l5820 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,1,-1,1]
def t5821 := AffineClosure.positive t5820 l5820
def t5822 := AffineClosure.negative t5820 l5820
def t5823 := AffineClosure.negative t5817 l5817
def l5823 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,1,1,1,1]
def t5824 := AffineClosure.positive t5823 l5823
def t5825 := AffineClosure.negative t5823 l5823
def l5825 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t5826 := AffineClosure.positive t5825 l5825
def t5827 := AffineClosure.negative t5825 l5825
def t5828 := AffineClosure.negative t5792 l5792
def l5828 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t5829 := AffineClosure.positive t5828 l5828
def l5829 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t5830 := AffineClosure.positive t5829 l5829
def l5830 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,-1,1,1,1,1]
def t5831 := AffineClosure.positive t5830 l5830
def l5831 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t5832 := AffineClosure.positive t5831 l5831
def t5833 := AffineClosure.negative t5831 l5831
def t5834 := AffineClosure.negative t5830 l5830
def l5834 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,1,1]
def t5835 := AffineClosure.positive t5834 l5834
def l5835 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t5836 := AffineClosure.positive t5835 l5835
def t5837 := AffineClosure.negative t5835 l5835
def l5837 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,1]
def t5838 := AffineClosure.positive t5837 l5837
def t5839 := AffineClosure.negative t5837 l5837
def t5840 := AffineClosure.negative t5834 l5834
def l5840 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t5841 := AffineClosure.positive t5840 l5840
def l5841 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t5842 := AffineClosure.positive t5841 l5841
def l5842 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t5843 := AffineClosure.positive t5842 l5842
def t5844 := AffineClosure.negative t5842 l5842
def t5845 := AffineClosure.negative t5841 l5841
def t5846 := AffineClosure.negative t5840 l5840
def t5847 := AffineClosure.negative t5829 l5829
def l5847 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t5848 := AffineClosure.positive t5847 l5847
def l5848 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t5849 := AffineClosure.positive t5848 l5848
def l5849 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t5850 := AffineClosure.positive t5849 l5849
def l5850 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t5851 := AffineClosure.positive t5850 l5850
def t5852 := AffineClosure.negative t5850 l5850
def t5853 := AffineClosure.negative t5849 l5849
def t5854 := AffineClosure.negative t5848 l5848
def l5854 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t5855 := AffineClosure.positive t5854 l5854
def l5855 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t5856 := AffineClosure.positive t5855 l5855
def l5856 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,1,1,1,-1]
def t5857 := AffineClosure.positive t5856 l5856
def t5858 := AffineClosure.negative t5856 l5856
def t5859 := AffineClosure.negative t5855 l5855
def l5859 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t5860 := AffineClosure.positive t5859 l5859
def t5861 := AffineClosure.negative t5859 l5859
def t5862 := AffineClosure.negative t5854 l5854
def t5863 := AffineClosure.negative t5847 l5847
def t5864 := AffineClosure.negative t5828 l5828
def l5864 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,1,1]
def t5865 := AffineClosure.positive t5864 l5864
def t5866 := AffineClosure.negative t5864 l5864
def l5866 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5867 := AffineClosure.positive t5866 l5866
def t5868 := AffineClosure.negative t5866 l5866
def t5869 := AffineClosure.negative t5791 l5791
def l5869 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,1,1,1]
def t5870 := AffineClosure.positive t5869 l5869
def l5870 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,1,-1,-1]
def t5871 := AffineClosure.positive t5870 l5870
def l5871 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t5872 := AffineClosure.positive t5871 l5871
def t5873 := AffineClosure.negative t5871 l5871
def t5874 := AffineClosure.negative t5870 l5870
def l5874 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5875 := AffineClosure.positive t5874 l5874
def t5876 := AffineClosure.negative t5874 l5874
def t5877 := AffineClosure.negative t5869 l5869
def l5877 : Linear 13 := ![1,-1,1,-1,1,1,-1,-1,1,1,-1,-1,1]
def t5878 := AffineClosure.positive t5877 l5877
def l5878 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t5879 := AffineClosure.positive t5878 l5878
def l5879 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5880 := AffineClosure.positive t5879 l5879
def t5881 := AffineClosure.negative t5879 l5879
def t5882 := AffineClosure.negative t5878 l5878
def t5883 := AffineClosure.negative t5877 l5877
def l5883 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,1,-1,1]
def t5884 := AffineClosure.positive t5883 l5883
def l5884 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t5885 := AffineClosure.positive t5884 l5884
def t5886 := AffineClosure.negative t5884 l5884
def l5886 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t5887 := AffineClosure.positive t5886 l5886
def t5888 := AffineClosure.negative t5886 l5886
def t5889 := AffineClosure.negative t5883 l5883
def l5889 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t5890 := AffineClosure.positive t5889 l5889
def t5891 := AffineClosure.negative t5889 l5889
end W113Vega13.C00

namespace W113Vega13.C00.N5786
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5786
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5786.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2673c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,71127,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,21238,0x1001010100120,[.raw 2 0x1f777df 14 0x13302020401360224020a020308]⟩,⟨2,0x2d921,0x1001010121100,[.raw 2 0x1f7775f 10 0x1350201360224020a06]⟩,⟨2,81835,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1f16e,0x1001010200110,[.raw 2 0x1f77fd7 29 0x133020204053605340531052d01281e241e2306210420021c14002317]⟩,⟨2,70225,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b02053605340f321931142d0128142414230c15280c14002d17]⟩,⟨2,24428,0x1001010101120,[.raw 2 0x1f7775f 16 0x1350131012d020c0801360224020a06]⟩,⟨2,5062,0x1001010110021,[.raw 2 0x1f775fd 10 0x131020c020406012d02]⟩,⟨2,28250,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013302]⟩,⟨2,74402,0x111021000011,[.raw 2 0x357dff5 8 0x12c020135022404]⟩,⟨2,0x2517f,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5786.length) := [(7979,0,0),(15617,0,1),(15873,0,2),(15979,0,3),(15816,0,4),(15787,0,5),(15979,0,6),(16053,0,7),(15973,0,8),(15956,0,9),(15920,0,10),(15974,0,11),(15828,0,12),(0x2654d,0,29),(0x93860,0,32),(48764,0,40),(0x53955,0,52),(8123,1,1),(16110,1,2),(15448,1,3),(15283,1,4),(16594,1,5),(15868,1,6),(14948,1,7),(16119,1,8),(16222,1,9),(15443,1,10),(15515,1,11),(16185,1,12),(8062,2,2),(0x12dfb8,2,3),(15645,2,4),(14874,2,5),(15300,2,6),(16943,2,7),(15841,2,8),(15938,2,9),(15632,2,10),(16221,2,11),(16116,2,12),(0x5057e4,2,36),(0x3904ce,2,51),(8597,3,3),(14475,3,4),(15137,3,5),(16026,3,6),(16473,3,7),(16676,3,8),(16660,3,9),(0x280380,3,10),(16529,3,11),(15483,3,12),(0xb152f,3,14),(0x1ad167,3,36),(0x1be2c4,3,43),(0x1e3ef,3,48),(7983,4,4),(17148,4,5),(16630,4,6),(14687,4,7),(16073,4,8),(16062,4,9),(16097,4,10),(15414,4,11),(15536,4,12),(8175,5,5),(15496,5,6),(15127,5,7),(14956,5,8),(14943,5,9),(16312,5,10),(15421,5,11),(15885,5,12),(7836,6,6),(16321,6,7),(15422,6,8),(15403,6,9),(16241,6,10),(15966,6,11),(15829,6,12),(0xa962a,6,49),(0xa5a8f,6,52),(8620,7,7),(16723,7,8),(16719,7,9),(15463,7,10),(16321,7,11),(15991,7,12),(7801,8,8),(15577,8,9),(15915,8,10),(16210,8,11),(15910,8,12),(7781,9,9),(15884,9,10),(16170,9,11),(15889,9,12),(8069,10,10),(15795,10,11),(0x1cc5fb,10,12),(69726,10,23),(0x133e3d,10,45),(8131,11,11),(15701,11,12),(8192,12,12),(0x2bd81,12,13),(0xa30f3,12,14),(0xbb2ce,12,33),(0x265cb,12,43),(0x4a6be,12,52),(0x15b6c9,12,53),(0x289a42,12,54),(0x1cff0,14,22),(45704,14,23),(2191,14,24),(69278,14,31),(0x21523,14,36),(0x1c3b8,14,45),(15411,14,50),(54722,14,51),(34969,14,52),(9179,18,32),(0x8757f,18,36),(0x245b0,21,49),(51512,22,22),(79260,22,24),(0x1449bb,22,36),(0xa81f5,22,53),(1487,23,29),(67871,23,32),(1038,23,40),(93971,24,32),(0x7b43e,24,35),(0x7d882,24,36),(18525,24,40),(0x742c7,24,51),(3420,29,40),(0x2e963,29,47),(13667,32,32),(37110,32,36),(0x30611,32,45),(27642,32,52),(5796,33,40),(40530,33,51),(0xd4f67,35,52),(0x1decd0,36,45),(0x28bfa8,36,52),(0x132147,36,53),(6573,40,50),(26492,40,52),(22058,40,54),(0x5721c,43,43),(0x484ce,43,45),(0xe8c8a,47,50),(13463,49,50),(0x428af,49,54),(0x394ee,50,51),(0xc63bf,50,52),(0x23f93,51,53),(0x6510d,51,54),(0x78b9a,52,54),(0x58148,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(361,![2,26,-27,24,40,-31,-30,26,-32,-32,12,5,6]),(86704,![1,-3,4,0,0,4,-1,1,-3,-3,-1,2,0]),(1063,![4,-9,27,40,-28,-34,-3,38,16,16,-11,19,0]),(688,![8,-40,-15,-9,20,-2,19,25,3,3,17,3,-11]),(1705,![0,4,-2,-28,-7,-2,0,27,0,0,-12,-10,40])]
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
theorem conclusion : AffineWireTree.Solves t5786 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5786

namespace W113Vega13.C00.N5787
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5787
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5787.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,38369,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1aaa8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,81647,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02012e020a020006]⟩,⟨2,0x18ead,0x1001010100020,[.raw 2 0x1f777ff 20 0x13302012a01290128012701265a21141a01af0f]⟩,⟨2,58552,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13502012c022404]⟩,⟨2,10374,0x1001010110021,[.raw 2 0x1f775fd 10 0x131020c020406012d02]⟩,⟨2,0x24cea,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,18302,0x1001010200010,[.raw 2 0x1f77ff7 17 0x13302192b01280a2102200a150a001e0d]⟩,⟨2,0x25e12,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,42116,0x110101001121,[.raw 2 0x35ddf5d 10 0x12d0200040133020404]⟩,⟨2,51110,0x1010200110,[.raw 2 0x3f77fd7 27 0x130020534052d01281e24282306210220021d0212320c14002317]⟩,⟨2,0x2c838,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5787.length) := [(3278,0,0),(6758,0,1),(6410,0,2),(6470,0,3),(6803,0,4),(6452,0,5),(6573,0,6),(6358,0,7),(6579,0,8),(6539,0,9),(6350,0,10),(6680,0,11),(6402,0,12),(46161,0,16),(14631,0,17),(5043,0,18),(0x83b97,0,24),(1104,0,39),(20400,0,40),(7390,0,42),(0x327b9,0,43),(0x9a9e9,0,47),(0x1a912e,0,54),(2707,1,1),(7184,1,2),(8159,1,3),(5985,1,4),(7198,1,5),(5690,1,6),(8036,1,7),(6076,1,8),(6446,1,9),(7547,1,10),(5892,1,11),(7082,1,12),(2750,2,2),(4685,2,3),(7831,2,4),(6416,2,5),(7138,2,6),(5370,2,7),(7037,2,8),(6403,2,9),(5611,2,10),(6694,2,11),(7188,2,12),(0x32e109,2,36),(12299,2,45),(0x8c3ce,2,47),(38972,2,49),(0x113ef2,2,51),(2927,3,3),(7530,3,4),(4819,3,5),(7134,3,6),(7254,3,7),(5430,3,8),(7209,3,9),(6953,3,10),(6400,3,11),(6801,3,12),(0x801f9,3,14),(0x14b51e,3,29),(0x100437,3,36),(0x1a3c7,3,54),(3302,4,4),(6379,4,5),(5976,4,6),(7092,4,7),(6075,4,8),(5906,4,9),(7211,4,10),(6762,4,11),(8278,4,12),(0x18bbc,4,49),(2757,5,5),(8166,5,6),(4925,5,7),(8064,5,8),(6772,5,9),(6272,5,10),(7430,5,11),(6763,5,12),(3004,6,6),(6771,6,7),(6411,6,8),(6363,6,9),(6314,6,10),(6138,6,11),(5858,6,12),(3664,7,7),(5235,7,8),(7129,7,9),(6930,7,10),(6799,7,11),(5071,7,12),(3980,8,8),(6561,8,9),(5282,8,10),(6465,8,11),(6215,8,12),(3502,9,9),(6796,9,10),(6209,9,11),(5368,9,12),(3113,10,10),(6547,10,11),(5022,10,12),(0x1f0eb,10,23),(3044,11,11),(7650,11,12),(2886,12,12),(0x38d71,12,14),(0x85b77,12,22),(0x624b8,12,33),(0x4f9b21,12,53),(98875,14,22),(0x19895,14,45),(0x1c2be,14,47),(66994,14,51),(1850,18,32),(58593,18,33),(48453,18,43),(0x4ec72,21,49),(243,21,51),(56621,22,54),(0x22897,23,43),(11219,23,52),(26778,24,32),(88238,24,35),(3071,24,40),(67792,24,43),(0x6d0f8,24,45),(0x5ffd4,24,49),(0x4381c,25,52),(0x32d66,31,54),(0x3a24a,32,36),(0x278e4,32,49),(0x6708c,32,52),(97939,33,45),(65953,33,47),(0x23c35,33,52),(0x421b7,33,54),(0x55e36,36,43),(0x44c0b,36,45),(0x24b70,36,48),(0x24ee6b,36,52),(0xd1e6d,36,53),(28817,40,53),(0x97078,43,45),(0x7e9c3,43,54),(0x3f0ee,45,45),(0x8f2e6,45,54),(23551,47,52),(70688,48,49),(58863,48,51),(0x4b277,48,54),(0xae71e,49,50),(0xd3cf4,51,53),(0x15fc2d,52,53),(0x1b255,53,54),(97506,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(16403,![0,2,-2,3,3,-3,-4,3,-2,-2,1,1,0]),(829,![0,3,-2,17,34,-2,-16,15,-40,-20,3,1,22]),(653,![0,13,-17,26,-24,-33,9,40,-18,26,35,-8,-22]),(1934,![0,0,40,38,-13,9,-24,-7,-8,-7,-14,17,-37]),(399,![7,20,13,26,17,-33,-40,8,-2,1,-7,7,10]),(1373,![2,7,4,4,-34,-40,25,11,17,22,31,7,3]),(814,![2,20,-6,-31,-9,2,-4,10,-23,14,-6,-14,40]),(405,![7,-40,26,31,-24,29,-20,33,-4,-6,25,-20,28])]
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
theorem conclusion : AffineWireTree.Solves t5787 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5787

namespace W113Vega13.C00.N5789
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5789
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5789.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x6738f342fe73f7e1ba,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b020f3519330a2d0128041f04160412100e0e0d0a034b15]⟩,⟨2,0x29cff5c511946f64fa,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,0x5deba229150a7e72e2,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x3324b1c194c0eb124e,0x1001010200111,[.raw 2 0x1f77fd5 35 0x131020c020206233505341933193205311e2b02280a24142306211a2002193c03551b]⟩,⟨2,0x19593ebd26142656a0,0x110101010121,[.raw 2 0x35ddddd 25 0x5360535052b0a240421021d0219020e0a020f130133020304]⟩,⟨2,0x5698a20bcab4973ce,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013302]⟩,⟨2,0x4f2441181fe322a18,0x110101011120,[.raw 2 0x35ddd5f 17 0x1e32052d1e2b012716213c0b0131020c04]⟩,⟨2,0x2228f4f29d4c3b1bce,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110131020c04]⟩,⟨2,0x204e27ed086cf21ea8,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x29b4a76c02f8fd494,0x1011011200011,[.raw 2 0x1d75ff5 26 0x4b351932192e0129032801270a201e1928161e1501c815012b02]⟩,⟨2,0x49ed876e3d58df14de,0x1211011000011,[.raw 2 0x1d75ff5 25 0xf3519330a2d0128041f04160412100e0e0d0a034b15012b02]⟩,⟨2,0x325c2db749825b2472,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5789.length) := [(0x4e87eacab55b919410,0,25),(0x2bb8b19a426aa3193b8,0,35),(0x5fe6f3aeee35d883a,0,40),(0xfd95e0a2a53714f6d8,0,43),(0x637e886383b7a8379e,0,51),(0xdf499e5bca0edf8828,2,31),(0x2160609a35b29b339dc,2,36),(0x9bf8c7d4ed6cf273a68,2,51),(0x4ca5dbdd18b36c7d512,2,53),(0xb86dc47bb4b22708f8,3,13),(0xbd1319bc5321e97a58,3,14),(0x1e3057e48ced61209fc,3,15),(0x292fc04f4c124423a4,3,26),(0xd2537e6e340faa985c,3,33),(0x1abbebe6de48310d704,3,43),(0x5299a9236a39648f0a,3,54),(0x973fef73037a8569cc,12,13),(0xc7841e4c5b7deeed70,12,14),(0x5f50b582b04dda7ba0,12,15),(0x688c77cc1e55ec852c,12,22),(0x1966f6b328696adaf90,12,24),(0x62dba645031833cddc,12,26),(0x1b294d787dbfa2d45c8,12,33),(0xa593c1efbb2c7b54d0,12,52),(0x14fd457b7e9937382bc,12,54),(0x164237ed1db771b834,13,13),(0x1f4e34504c643e20e,13,40),(0x2f3d9cdd5644bbf85c,14,14),(0xa07745f06b1684a24,14,22),(0x4beddfa590eec4bca0,14,24),(0x2d51ec75240fcc81d8,14,31),(0x37b4d5e7358651d3a,14,40),(0x25c49c90230bdcfb50,14,50),(0x294d418986062520,15,22),(0x1c7d3c3a0bfbc2e3b0,15,33),(0x145ed06e66173c3654,17,32),(0x2731c4d1d2e9e1f60,18,23),(0x19482acd3e8dae290,21,24),(0x47cea888911ad67818,22,24),(0x67d7d08d7234ba7674,22,31),(0x37f77400a1bd992e30,22,35),(0x11f88551c0280902f8,23,29),(0x929a9575a7c3c06018,23,47),(0x8c1932f98db53617e8,23,52),(0xa751937ad06069914,23,54),(0x8b2f8be46ac66f77b4,24,32),(0x173867398649d0e64c,24,36),(0x71805f182c71af0da,24,38),(0x825199a926d9d1cbc,24,40),(0x4dbb4b8a3b721aff54,24,51),(0x1076ece8c070507778,24,53),(0x20066fd6ae71631dfc,25,49),(0x7848ee078a60d61fea,25,52),(0x32ff12a8bd960462f8,25,53),(0x725ff80c22663c2fbc,29,36),(0xa62ee43025aef0b7d0,29,47),(0x1b57a0c7afd017e9c6,31,45),(0x2c981a6f65e37bd21a,31,48),(0x8fb83d23bdf1f1ae48,32,32),(0x634d73564d50ccae8,32,45),(0x3f371176bfd28b3bf8,32,52),(0x17e578512b09da70cf8,32,53),(0x687c5365b9364a28e,33,40),(0x147eb0e804efdf40c54,33,53),(0x6cb912512064c72140,35,43),(0x11fa006599184721d58,35,49),(0xf4b0f84b98eb814be2,36,52),(0x6dd7d1d7ef50240e12,36,54),(0x77ee5568105e499f7,40,47),(0x3a50c15bdf5be79e0,40,50),(0x599d3e28c1affe631,40,54),(0x2bd69f73f5bda1b963f,47,50),(0xb5a9313209a924866c,47,52),(0x193674f594565e704b,50,50),(0x1ed79080bff14b077de,50,52),(0xc9ffa1aff10a754817,51,54),(0x1d20633055a56b6ecd,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x9a03bdf177d96c7c,![9,22,-6,-4,30,11,9,-40,-20,2,-32,2,11]),(0x37c6a533a70790e770,![0,0,0,0,2,1,0,-2,-1,-2,4,0,-2])]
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
theorem conclusion : AffineWireTree.Solves t5789 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5789

namespace W113Vega13.C00.N5790
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5790
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5790.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1008a92f1b8,0x100100211100,[.raw 2 0x37dfd5f 26 0x12b024b351932192e0129032801270a201e1928161e1501c815]⟩,⟨2,0x2f180143c090,0x200100111100,[.raw 2 0x3fdf55f 26 0x12b027d3664356433012a09280527321601820e01960d05bc13]⟩,⟨2,0x1adbda8e825a,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x1d14bf636a,0x1011011200011,[.raw 2 0x1d75ff5 26 0x4b351932192e0129032801270a201e1928161e1501c815012b02]⟩,⟨2,0x171958bea536,0x1211011000011,[.raw 2 0x1d75ff5 26 0x7d3664356433012a09280527321601820e01960d05bc13012b02]⟩,⟨2,0xbf8a5e305b8,0x110101011120,[.raw 2 0x35ddd5f 17 0x1e32052d1e2b012716213c0b0131020c04]⟩,⟨2,0x14e2d9bc59a0,0x110201000111,[.raw 2 0x35fdfd5 30 0x1350202046436323419334b323231192b012904280a1a5018140f01fa17]⟩,⟨2,0xdeab6d44f78,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x8235192d278,0x110101011021,[.raw 2 0x35ddd7d 33 0x2336053514340a330f32143101280a23222102200219080f060d501b0133020204]⟩,⟨2,0x31d4d5a2cc,0x1001010200010,[.raw 2 0x1f77ff7 17 0x13302192b01280a2102200a150a001e0d]⟩,⟨2,0x1b64a6422086,0x1001010200011,[.raw 2 0x1f77ff5 24 0x131020c04012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5790.length) := [(0x209fa080dcd8,0,18),(0x48728876ca30,0,35),(0x5ae13d35cfea,0,49),(0x2439443b6518,0,53),(0x8b3ed9592a9c,2,22),(0x6e5860e2c62,2,49),(0x3925474cb06de,2,51),(0x19a36d29a636c,2,53),(0x1130b5f2d8c4,3,13),(0x1d2d949b6f70,3,14),(0xcafec8c4213c,3,15),(0x20397bdb5c5c,3,24),(0x16363cdf22fc,4,52),(0xa02945b64b94,10,31),(0x28e9cc8b8d1c,12,24),(0x1eeee2fe0a34,12,26),(0x75a0eab6dd4c,12,33),(0x1231b077abca,12,43),(0x1f40b3f6c4b8,13,13),(0x413365f59cc,13,14),(0x1219006b528,13,33),(0x4f4bebd8dc,13,40),(0x3b829d771be4,13,52),(0x2d0b443e1260,13,54),(0x28c9f305decc,14,14),(0x5324c1bd180,14,15),(0x3a382da48220,14,24),(0xafd2d4a2fd8,14,31),(0x9aa99944a4c,14,33),(0x1900695a51e,14,40),(0x20ddd777783a,14,54),(0x41a696c000c,15,22),(0xc0ada1121b4,15,24),(0x4269cb9a6d8,15,33),(0xc205929f402,18,43),(0x32fa0348a32,18,47),(0x903f056979c,22,31),(0x2592492b0f10,23,47),(0x193cfeb1bf3a,23,52),(0x1d0d50102c6c,24,32),(0x701a8170ce6,24,38),(0x37a93e4752a,24,40),(0x11ad0759b4cc,24,50),(0xdeb4fda5870,24,51),(0x1b19b0a5b7c2,24,52),(0x3822fdafcd34,24,54),(0x20397bdb5c5c,25,35),(0xfeb5afc03aa,25,47),(0x3a370ec7a810,25,52),(0x1b3bce58aa,26,43),(0x22c7560b6360,26,54),(0xf84bc3b0128,29,32),(0x209c15fcc3d6,29,54),(0x32fa0348a32,31,48),(0x328b85d690a0,32,32),(0xe4fb0360ac,32,40),(0x10c9e130f1a4,32,43),(0xac8ea7609c2,32,49),(0x100bcd95e3ac,32,52),(0x3dbffeb9b60c,32,53),(0x190c31656ce6,32,54),(0x68cbe907e54,33,33),(0x1d980538f94,33,40),(0x8985af96c62,33,53),(0x473edb2ad922,33,54),(0x17fb996e7498,35,43),(0x1dae57fdae3,40,50),(0x5ea823b6916,43,43),(0x93556609e71a,47,50),(0x11ae025fa6ce,47,53),(0x294be3e779a0,47,54),(0x807c549bf13,50,50),(0x6fd715e0cb9c,50,52),(0x2c15832a99a4,50,54)]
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
theorem conclusion : AffineWireTree.Solves t5790 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5790

namespace W113Vega13.C00.N5797
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5797
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5797.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x268c5,0x1011011000211,[.raw 2 0x1d75ff5 10 0x137020c020a06012b02]⟩,⟨2,0x22651,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,98663,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,57709,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020c06012c02]⟩,⟨2,32084,0x1001010200011,[.raw 2 0x1f77ff5 24 0x133020004012a012901280127012614214620141a01af11]⟩,⟨2,65451,0x110101011120,[.raw 2 0x35ddd5f 17 0x1e32052d1e2b012716213c0b0133020004]⟩,⟨2,0x29ce1,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x19eef,0x1001010100020,[.raw 2 0x1f777ff 20 0x13302012a01290128012701265a21141a01af0f]⟩,⟨2,24548,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d0201330204020006]⟩,⟨2,18028,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201360224020c06]⟩,⟨2,0x1f138,0x1011010001121,[.raw 2 0x1d77f5d 27 0x13a0205341433052d0a2b142402210620041d04190212020d1417]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5797.length) := [(14304,0,0),(27901,0,1),(28196,0,2),(27786,0,3),(27949,0,4),(27848,0,5),(28270,0,6),(28043,0,7),(28103,0,8),(28123,0,9),(27279,0,10),(28133,0,11),(28429,0,12),(0x4b977,0,36),(0x18728,0,40),(0x4b5824,0,51),(13739,1,1),(27564,1,2),(27908,1,3),(27288,1,4),(27848,1,5),(28291,1,6),(29009,1,7),(27799,1,8),(27893,1,9),(28430,1,10),(28514,1,11),(27262,1,12),(13655,2,2),(27963,2,3),(27900,2,4),(28378,2,5),(28342,2,6),(28900,2,7),(27552,2,8),(27614,2,9),(28616,2,10),(27854,2,11),(27122,2,12),(14002,3,3),(27773,3,4),(27875,3,5),(27946,3,6),(28219,3,7),(28085,3,8),(28027,3,9),(0x392796,3,10),(28284,3,11),(0x2f16d4,3,12),(0xccabd,3,24),(13278,4,4),(27744,4,5),(28441,4,6),(28681,4,7),(28307,4,8),(28281,4,9),(27870,4,10),(28824,4,11),(27661,4,12),(0x34a729,4,51),(13382,5,5),(27576,5,6),(28422,5,7),(28405,5,8),(28379,5,9),(27100,5,10),(29308,5,11),(28791,5,12),(13903,6,6),(27739,6,7),(28128,6,8),(28146,6,9),(27363,6,10),(28185,6,11),(28681,6,12),(13123,7,7),(28333,7,8),(28353,7,9),(27803,7,10),(27141,7,11),(28978,7,12),(13888,8,8),(27704,8,9),(28334,8,10),(27684,8,11),(27559,8,12),(13870,9,9),(28314,9,10),(27650,9,11),(27581,9,12),(13915,10,10),(28792,10,11),(28478,10,12),(0x701ecf,10,36),(0x2d56bf,10,49),(0x2081a8,10,54),(0xbe408,10,55),(13244,11,11),(27635,11,12),(0x7709cb,12,12),(0x50605,12,18),(0x29f2d6,12,43),(0x4ca1d5,12,51),(0x12d13c,12,56),(0x1038f1,12,58),(54179,13,29),(3311,13,40),(0x3b118,13,58),(75995,14,29),(0x98887,15,36),(0x31b06,18,24),(0x38808,18,29),(65078,18,50),(0x1aa7d,18,58),(0x38b78,21,36),(60369,22,36),(0x2475f,23,29),(19209,24,29),(0x129845,24,36),(0x2327a,24,49),(0x96936,24,51),(0x55c5f,24,58),(0x3d740,26,36),(39473,28,50),(72703,29,31),(60317,29,33),(0xbc3be,29,36),(0x1a2c5,29,47),(0x8153e,29,50),(0x7ce20,29,52),(30393,29,57),(83842,29,58),(0x96643,32,36),(0xd9a87,33,36),(0x7415b,33,58),(0x175324,34,36),(0x1a4aa8,36,53),(0x73ae0,36,54),(10079,40,49),(48208,40,50),(333,40,53),(48013,40,55),(33220,40,56),(71828,40,58),(0x2d085,43,43),(0x62a85,43,50),(0x4220c,43,51),(0xc996d,43,56),(0x5e930,45,55),(0x56a25,45,58),(0x36417,49,53),(0x5b9b0,49,57),(0xae7b0,50,58),(0xd069d,51,51),(0x79d97,51,52),(0x5c06e,51,53),(0x188c4e,51,55),(0x227e17,52,58),(0x63e5a,55,55),(0xa92f4,55,57),(0x8c135,55,58),(0x12fec9,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(87292,![0,0,1,0,-4,2,2,-2,1,1,1,-1,0]),(182,![1,4,-11,1,40,-16,-18,22,-15,-15,-5,5,2]),(543,![6,16,-1,7,28,31,2,-28,-7,-7,15,-40,-1]),(41270,![4,-1,0,-1,0,1,2,0,0,0,-3,-1,1]),(2266,![40,-12,-3,-11,4,6,20,3,0,0,-32,-6,15]),(117,![6,-24,-31,-3,-13,22,19,34,-15,-15,23,-9,-40])]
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
theorem conclusion : AffineWireTree.Solves t5797 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5797

namespace W113Vega13.C00.N5798
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5798
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5798.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x9d97c051c6495c469ed859da4a21,0x1011010200111,[.raw 2 0x1d77fd5 14 0x133020a0202020008013a020304]⟩,⟨2,0x374044491142bf44c3b22f4ebd70,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x9610cce937a511a044348c97316a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xd0ef884581a8b0c37a0069d0bd6,0x1010200111,[.raw 2 0x3f77fd5 14 0x130020004013a020c020a020308]⟩,⟨2,0x6462114f84edde8dbe4e21843d43,0x1001010200111,[.raw 2 0x1f77fd5 14 0x1330202020006013a020a020306]⟩,⟨2,0x416eac32637f3bfcb6cfaebcf97f,0x1010200110,[.raw 2 0x3f77fd7 14 0x13002013a020c020a020302000a]⟩,⟨2,0x6d1dc0d0863c1a6f1607e4636d9,0x11010200110,[.raw 2 0x3d77fd7 14 0x130020a04013a020c0203020008]⟩,⟨2,0x72f6caf6d596e38275cc8a2dcbb8,0x1001010200110,[.raw 2 0x1f77fd7 14 0x130020c04013a020a0203020008]⟩,⟨2,0x1f29f6c1a6473042b4890e84bdec,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013302]⟩,⟨2,0xbe54289a3ccb8b8ab419a942a660,0x1001020111100,[.raw 2 0x1f7f55f 10 0x136020c04012c022404]⟩,⟨2,0x121101e495f4f9f244071433e4cc,0x110101211101,[.raw 2 0x35ddd5d 17 0x12a01280a2118200a1a46003c0d013302]⟩,⟨2,0x6893dd5e9b819c0df17242a04e86,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d0201330204020006]⟩,⟨2,0x646d97c2c0e05c985c101e8cfec0,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020c06012c02]⟩,⟨2,0x19addaa4feae1595ad856c6d4716,0x100101011121,[.raw 2 0x37ddd5d 17 0x53405330621021802120a0b0133020a04]⟩,⟨2,0x2f8658578f75d878ba5b2e20fae0,0x110101211001,[.raw 2 0x35ddd7d 14 0x13a020a02030200080130020c04]⟩,⟨2,0x621a1b96a17d221c4fa2c5e193e,0x211010000111,[.raw 2 0x3d77fd5 10 0x13502013a020c020306]⟩,⟨2,0x50dacdce9457bffa1da33fc5130c,0x1211010000111,[.raw 2 0x1d77fd5 10 0x135020c04013a020304]⟩,⟨2,0x8c54e128d0a7e56137fcd21e8ed0,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201360224020c06]⟩,⟨2,0x21e5389dc622677adfa2a8d5f4,0x100101211001,[.raw 2 0x37ddd7d 14 0x13a02030200060130020c020a06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5798.length) := [(0x1b9d87653eb013f0e9a1ce617a9a,0,40),(0xb088e2fcd81d725f510f13b7f940a,0,56),(0x84b3c3325975bf0280d5fd3051584,2,36),(0xd0b572ef5edc9e914e51a6be98356,2,51),(0x2ff2be88985c651091801dbdabe8,3,14),(0x9fef14ca7a68915e3a13fc01f29f4,3,24),(0x10acabec7936d5fefae6dc166370,3,40),(0xdd8b29ca7558616ccb3cd3f3bb814,3,53),(0xad7c373aa27d706bd6ea6b682080,3,55),(0x412b7bca0b96583e32381643f1dd4,10,43),(0x10136b695d1a35e983e009626d9ce2,10,56),(0xf5b121622a458ec9cae5b5ceab68,12,13),(0x3891ab429b9db2fdea8572a6e2ab0,12,14),(0x192ec513d420213c0e84bc2556e78,12,22),(0x531d1fe43fa68ff09e33039d86180,12,25),(0x6b1134c019a902edb30a3fb0330dc,12,26),(0x410ec3271de858507cbac3307ea40,12,29),(0x50e00ce0396a1357c9f6357ac67d6,12,51),(0x66be40f7e3e1fa9e25c4ab126658,13,22),(0x23562e165f7cbc8e49be880fa1f8,14,22),(0x2af6974988a1c3019a8cf5878de8,14,29),(0xeff4dea065ae8521dea46938f2f0,14,45),(0x86f60b15ebfe90e29aa081106d7e,14,51),(0x12ebc8636f56f1d9669e02605d6ec,14,56),(0x20cdd1e5de4088d66ec0bb374658,18,29),(0x638dee7796a86aeb81cccc66b9a50,22,36),(0x1d12d40ddc314a4f56cd1786902,22,40),(0x6e54544e70c67ce392a1728daab0,22,50),(0x1dfa4e8b8d651065a4c71f5fe7c80,22,51),(0x116df1f17b11af8a1f7a9da268eb8,22,55),(0x2744e10de592219c94775db5b8ec,22,56),(0x8ba99a79a40b7b1e8968bf106e04,24,33),(0x94b5cb2a6af438082cad24bc7a90,24,35),(0x73f633a3f9a381354a62943d6a70c,24,36),(0x9df99caa1fdc735a1c36d04b4da,24,43),(0x32c5ef9758012f2a471c8ac6c5f8,24,49),(0x72eb695741284afc7f0d23a1a804,24,50),(0x29071d06ad8b5e8459af60d87847c,24,51),(0x11088f5d336fe8c03f3a83a7ef226,24,58),(0x529482ed90a9b6e01f392fb82a6,28,40),(0x637194ca3d400900eed4c07cfff0,29,29),(0x2b31899ba676ee7f4a9d0c475f96,29,40),(0xcd0db490a8e4507031660c0e7af6,29,45),(0x4d4f04cb3bf5d871a6480aead4c8,29,47),(0x8dafa34eebf446ae6532e0fa67de,29,50),(0x2b704557a31f022230550b9df96e4,29,51),(0x57695b85898d0eb1b9327bc0f3e8a,29,55),(0x24a6420089ca1f59d442e5c411698,32,36),(0xa9f5c51b2330144b1468f4cb63a4,33,36),(0xbcac6efc97941aa9527ead5287ce,33,56),(0x31ace46711ba5f2d92a85a3988a9e,36,45),(0xb1faa1cf3dd3499e01b1f077ee3cc,36,53),(0x1f686329a32af5e4dfed1c812ad8c,36,55),(0x8cade8f64ad978bf3d3044c5f6854,36,57),(0x1867a8803fbdd9a9de75a31713af,40,45),(0xa7d5e6e42265fec515ddd6eb311,40,55),(0x26ad61a2be70b9eddb7eafdbcbfd1,45,45),(0xdbfbb9cb9fea8885388756730c42,45,56),(0x562071ad6f72026f6683ad716553,50,55),(0x545e090a2cc6474bdb50b63a162ca,51,53),(0x2b35403007a1a2c6d8c6e9f6159a6,51,54),(0x94fdf3bfae7753079c5d902bc9942,51,55),(0x765af9fdb6e25e4d3689fadf47e7,51,57),(0xae72a8d44f5f147584c6753aacd1,55,55),(0x75123aa123b4d3587a38a8b5af5e1,55,56),(0x252b60f3cea6be6e757b04f7d6c39,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x118aa33aecb11286c4b69ea3014,![40,-31,-11,-1,15,17,-12,31,-6,17,35,-31,0]),(0xbd8b0189d7c686552ea9248170,![0,16,-15,18,40,-15,-27,1,-1,6,-1,-16,0]),(0x69c798a0a03ac5b7d4570b7d24,![13,-12,-19,-26,28,0,20,-13,29,29,-40,-27,0]),(0x272022d1fe9a6a281c4d076a6bc,![2,-22,19,-6,-28,-5,40,15,11,-14,7,1,0]),(0x1d3ab241a9e012ca1d3e5e550ac,![8,-21,-40,3,7,-12,17,12,-13,14,-15,31,0]),(0x3ceb245e54bcd5d43bfc1a6935a8,![4,1,1,2,0,-2,-2,1,0,-2,0,2,0])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5798 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5798

namespace W113Vega13.C00.N5799
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5799
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5799.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x258cf8bd692d85616a8d4,0x200100111100,[.raw 2 0x3fdf55f 21 0x12b0205391933052d01280821021d0c0e0a0c1e11]⟩,⟨2,0xc3f19d426496333817b0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1d9a7d7fe6ad7a6173f26,0x100100111200,[.raw 2 0x37df57f 10 0x12b020137020c020a06]⟩,⟨2,0x80373e53f12f95ee0c5a,0x1001010101120,[.raw 2 0x1f7775f 36 0x5390a330a2d021a021802160211020e0f11053905330a2402210220041d020e0a0c0a11]⟩,⟨2,0x1def40f91bcf8b2e9554c,0x1010101120,[.raw 2 0x3f7775f 48 0xa390a381e3773365033413101872d142b01270e1a04181016081201d21b053905330a2402210220041d020e1e0c0a11]⟩,⟨2,0x6d96cdd0815554cc182a,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x10c31816947aa5a4c8e,0x120111100,[.raw 2 0x3fdf55f 42 0x14390538053405320f30282402210820021f021d1018321705391933052d01280821021d0c0e0a0c1e11]⟩,⟨2,0x3cf57eb29329de757408,0x1010200111,[.raw 2 0x3f77fd5 23 0x13702220405391933052d012808210c20021d460c1e11]⟩,⟨2,0x6e50d5853aa3d4d28d8c,0x1010121100,[.raw 2 0x3f7775f 21 0x13602053905330a2402210220041d020e1e0c0a11]⟩,⟨2,0x2356d0832717bd2b998be,0x1001010121100,[.raw 2 0x1f7775f 23 0x136020c04053905330a2402210220041d020e0a0c0a11]⟩,⟨2,0x49246bd3c882988a6f8e,0x1100100121100,[.raw 2 0x17df75f 28 0x12b020c0450391e37503201260a21201d0a1b0a160a150a0a018715]⟩,⟨2,0x1295f3895075401e011a0,0x1011010200110,[.raw 2 0x1d77fd7 30 0x130020c020a0678391934322d012a32241c20081f0a1d1213301201be15]⟩,⟨2,0x137aa85041d97eaf5e5e,0x11010200110,[.raw 2 0x3d77fd7 27 0x130020a040a390534052d28241423022102200e12020d280c2815]⟩,⟨2,0x619b4e5ee3049f76c0c4,0x110101211001,[.raw 2 0x35ddd7d 35 0x196394b2d032a0c2802de2402de2346215020501d32163212320c03f4190130020c04]⟩,⟨2,0x3dc0056d84e95aa26802,0x11011200011,[.raw 2 0x3d75ff5 26 0x643919324b31322d022803270a20281d3c1501af13012b020c04]⟩,⟨2,0xd9b7a72903935c534c88,0x11011020011,[.raw 2 0x3d75ff5 28 0x50391e37503201260a21201d0a1b0a160a150a0a018715012b020c04]⟩,⟨2,0x45db9d3d0733f9238c2,0x101101010021,[.raw 2 0x375ddfd 25 0x53405330221041d021802120a0d01390130012d040c020a0a]⟩,⟨2,0x2347fc175363d9e9ad27a,0x1101101010021,[.raw 2 0x175ddfd 27 0x53405330221041d02180212140c0a0f01390130012d020c020a0a]⟩,⟨2,0x20adc8b3edc6543f0c34,0x110101211000,[.raw 2 0x35ddd7f 25 0x5391933052d012808210c20021d0a0c1e1101370222020c06]⟩,⟨2,0xbb6954c2b348b0dab090,0x110101011021,[.raw 2 0x35ddd7d 21 0x5391933052d01281421021d0a0c1e0f0130020c04]⟩,⟨2,0x472627c3b941d5a039c,0x110101010021,[.raw 2 0x35dddfd 36 0x53905330a2402210220041d020e0a0c0a1105390a330a2d021a021802160211020e0f11]⟩,⟨2,0x54f34ca010ed4baa7142,0x110101020011,[.raw 2 0x35ddff5 23 0x53905330a2402210220041d020e0a0c0a110136020c04]⟩,⟨2,0xff19db77c44425ed07fc,0x110020001111,[.raw 2 0x35fff55 27 0x138020a39233723330128012632240e200e1d06190a185a0c3217]⟩,⟨2,0x79d8d4a80f6d01af86b8,0x1110101002110,[.raw 2 0x15ddfd7 10 0x12d020c040139020904]⟩,⟨2,0x69691c4804107505e72a,0x110101001120,[.raw 2 0x35ddf5f 29 0x12d020f390a350a3305300a2414220a1d061a0a190218020f3c0c3219]⟩,⟨2,0x5a56bad5dc7fb1c9a4ce,0x1110101001120,[.raw 2 0x15ddf5f 28 0x12d020c0401af391933019630012a0429501d3c1a0a190a0f02c513]⟩,⟨2,0x15e2498661fcca0079f40,0x110021000111,[.raw 2 0x35fdfd5 23 0x134020a0405391933052d01280821021d0c180a0c1e11]⟩,⟨2,0x12eed39f703f58ca676b4,0x1110021000111,[.raw 2 0x15fdfd5 37 0x53905330a2402210220060e0a0c0a0f7d3919331931322d012803270126321d3c18019613]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5799.length) := [(0x3bbffc306870aabe0fcd4,10,39),(0x1605a2f3751324be56db6,10,40),(0xeb269f3c3013c1fd6fa4,12,13),(0x31734635d1be65087eea,12,38),(0x70b80e86d7d21193cba4,12,40),(0x11d3c49d5bcd8d48b9924,13,18),(0x278e4b72c34014f3cd2f6,13,56),(0x10ec165dc97f04d42a908,14,14),(0x215a66aed15469a0a828,14,18),(0x14dab9155a0f630be0ac,14,40),(0x333c7bb1eb5184ad83f2,14,56),(0x1ef381f6f2262f45e5ffc,15,24),(0x8158b2348fca6abeb470,16,53),(0x6eb70ab67d570ccfee81c,17,43),(0x12ca6a9d85d425f5bf270,18,32),(0x888b94e159235709048,18,38),(0x9020be363e1273b9dc5a,18,50),(0x120aeb8634dc9c5cad848,20,24),(0x18384d0db32816f6cdbc,20,32),(0x1f7e21601f496322d27c8,21,22),(0x21fddf93c8d92e3925458,22,32),(0x164b2ecef818378793b24,22,36),(0x154fbddfd47325d62fbc,22,38),(0x5e929f349d7d3ee3c772,22,50),(0xabdc9656cf2a07958adfc,22,51),(0x5253d5e7f338add77a9bc,22,57),(0xcafd41b19224171a1830,24,24),(0x36670e015b03a580e09bc,24,36),(0x5d9eb763fbd6e29f51a6,24,40),(0x146dedbb068c6f6f1076,24,41),(0x7d33f9018b929d02d2442,24,51),(0x4062c7bf01786157f47ca,26,57),(0x8c69775bba664605952ec,28,36),(0x16a70ae4734021d92f426,28,45),(0x9f433919b655cc46111bc,28,57),(0x2d5f35597caec5d6fbd14,29,29),(0x821238fd795b589b636e,29,40),(0x3f08f6c0262f232290d4,29,41),(0x63165d0c149ebef636902,29,50),(0x1dbbba1d5cb47c6c2e66c,29,51),(0xec4bb2764dab30bf8be8,29,52),(0x21b8d7bd85bb122f5b3e6,30,45),(0x23c3e5f091780b43f3578,31,56),(0xe98f8c8caa9da941696c,32,32),(0xa36ca2dbc2590e3a234,32,39),(0x45a9d1bfee06829f0fbc,32,42),(0x260d37fd649db847bbc0a,32,45),(0x5c040c9c8eb4b9f55fef0,32,49),(0x199fdb086c96b4486583c,33,45),(0x2236a6ccd56672b8089e8,36,54),(0x12fef9466344eeb53a636,38,45),(0x1ad42c04cbd9f3d01eed6,38,57),(0x1309ef8ee957682437ed4,39,55),(0xb25ce0bb56e8de5aa1a8,40,55),(0xa08a510af836ea6a9a0,40,57),(0x75f36b4d0a960c7eadb4,41,55),(0x3ab5d968cb4f6dca8266,42,45),(0x6adc284b12e6f8c2e74e,42,54),(0xa468fb1cb54b96849989,46,53),(0xa7f48aa8c2865f546a81b,49,55),(0x2a9ed0da5717a4626209,51,53),(0x7bad113b660bafc7a1cdf,51,55),(0xed9aeb8cb608a52a8ce58,56,56)]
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
theorem conclusion : AffineWireTree.Solves t5799 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5799

namespace W113Vega13.C00.N5802
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5802
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5802.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x68c2632723e672,0x1011011200011,[.raw 2 0x1d75ff5 29 0x53819330f320531142d01280a24142302210a150a0a46002d19012b02]⟩,⟨2,0x43d9e39dcfe3fa0,0x1001010200110,[.raw 2 0x1f77fd7 14 0x130020c04013a02240223020a08]⟩,⟨2,0x29d338e8f5646,0x1011010200110,[.raw 2 0x1d77fd7 14 0x133020a020206013a0224022306]⟩,⟨2,0x247352e51c1e8c,0x1001011000211,[.raw 2 0x1f75ff5 10 0x137020c04012b020a04]⟩,⟨2,0x360c7af235e744,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b02053819330f320531142d01280a24142302210a150a0a46002d19]⟩,⟨2,0x3858ea5e5f762e8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1dcff8899c36b24,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x97266e62ac76dc,0x100100121100,[.raw 2 0x37df75f 8 0x12b020132020004]⟩,⟨2,0x1badf9d6427ca2,0x1001010100020,[.raw 2 0x1f777ff 20 0x13302012a01290128012701265a21141a01af0f]⟩,⟨2,0x12e7bb925c3b3b2,0x1010200110,[.raw 2 0x3f77fd7 14 0x13002013a02240223020c020a0a]⟩,⟨2,0x4bea3ae0316004,0x1020111100,[.raw 2 0x3f7f55f 10 0x13602012c0224020c06]⟩,⟨2,0x4022b8587a6869a,0x1001010112001,[.raw 2 0x1f775fd 6 0x13902012d02]⟩,⟨2,0x76a36890a8d4de,0x112101000110,[.raw 2 0x35ddfd7 10 0x1380135012d06013902]⟩,⟨2,0x376fe276fcbef0,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x6dcdf3f837ca16,0x1001010110021,[.raw 2 0x1f775fd 10 0x1330204020006012d02]⟩,⟨2,0x225d1b9b2120c36,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013302]⟩,⟨2,0x1c0279f6587b91a,0x101021000011,[.raw 2 0x377dff5 12 0x12f0201360224020c020a08]⟩,⟨2,0x1822c28c7b9fc2e,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201360224020c06]⟩,⟨2,0xfc473f412c4904,0x112101011001,[.raw 2 0x35ddd7d 10 0x13a020a040130020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5802.length) := [(0x1554be56a86b8498,3,24),(0x1520b289c5b12e16,3,43),(0x2ade49ed2a2ec10,10,31),(0x6e70cdb9d842524,10,32),(0x3e7c50c1ba2ef86,10,40),(0x13a69b6e976f0620,12,13),(0x17296862bbf3defc,12,26),(0x133247241ca838ac,13,58),(0xecd35205e590f4,14,14),(0xf74249b0d635ab0,14,36),(0xa17dc543cf0981a,14,51),(0xb1ddb29df62f4,14,52),(0x55e97daa1100082,14,55),(0x7fadc3519bac64c,15,45),(0x3448e96cf1c7654,17,51),(0x6fe3280ed66b34,18,24),(0x4c8b514bdc464a0,22,24),(0x49807ce9adb76f0,22,36),(0x1a1efc9642debe4,22,43),(0x8de72503fb74830,22,50),(0x349996232d63b0,22,52),(0x959a637f4765d6,22,54),(0x1fda1d6d5101638,24,28),(0x38556bf4199e010,24,33),(0x1fa9c8ca1d435a70,24,36),(0x2af2593505d1744,24,45),(0x70406d17a86f300,24,49),(0x52635bfb0cde67a,24,51),(0x267753025bb579a,24,56),(0x4372d2957d9f7bc,29,33),(0x10736818eb228194,29,36),(0x51ec56a34058e62,29,45),(0x600ba72fa6f24c0,29,50),(0x7b170bfac1b96c2,29,51),(0x1b2bdb78ecc31ea,29,52),(0x583b807ec376da8,29,55),(0x8723c989c8f8c84,29,57),(0x24a1e32a4d73cdc,29,58),(0x170e2e8b50d337c,32,43),(0x734e119565a9eca,32,56),(0x98b7c20dad3c00,32,58),(0x48d8ac5cfc6118,33,33),(0x4ded253183dc482,33,51),(0x1fc6702999a5f5a,36,38),(0x192b7ed2d359ff6,36,45),(0x55a71ff9a6b7306,36,53),(0x3676d87fddc7ac,38,58),(0x55f828ce0cdb2d,40,53),(0xa9eb3cc5fe34ee,40,55),(0x35c614fa8099fd,40,56),(0xee5051a18a7819,40,58),(0x78eb17bf89c45a3,43,43),(0x154b9b6f533447e8,43,51),(0x9c6a9b1b13fc465,43,56),(0x2adeca617d13459,43,57),(0x1cdae81cbe5ab274,45,45),(0xec7cb2eb3948f53,45,50),(0x1874bb36980a5110,45,52),(0xfa53dc95ce1198d,48,51),(0x284234d1b317c5e,49,54),(0xbba99d310cb09a1,49,55),(0x212ffc06d13bcc55,50,51),(0x19ffdb2a86825f,50,58),(0x3b2b7eb93a64d5b,51,54),(0xb5ee83178bf094f,51,55),(0x5f8382852f9b004,51,56),(0x25bf1fc90f8d013,52,58),(0xc9c420ccfa35dfb,54,58),(0x8008ebe230107c,55,55),(0xb40aaae4335777f,56,56),(0xa052eb4e1b7f42,56,57),(0x7d1cc0bc084947a,56,58),(0x25f4c2dfc0e4ab6,58,58)]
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
theorem conclusion : AffineWireTree.Solves t5802 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5802

namespace W113Vega13.C00.N5804
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5804
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5804.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0x70213b1c686d1b413fcc,0x11011000211,[.raw 2 0x3d75ff5 10 0x137020a04012b020c04]⟩,⟨2,0xae188f00e5b53583177a,0x1001010121100,[.raw 2 0x1f7775f 12 0x136020c04013b0224020a06]⟩,⟨2,0x1f55cdc86fca81d9faa4,0x1011010121100,[.raw 2 0x1d7775f 12 0x136020c020a06013b022404]⟩,⟨2,0x8746d6497562e91f0edc,0x1001010100120,[.raw 2 0x1f777df 29 0x53a053805370f330a2b022102180216040e1413013b0224020a020308]⟩,⟨2,0xe7d4724fad2bd5f326c,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xc2ea21158e80a901b618,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xfc6c186052eade51b42,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xaba352f3a81c031322bc,0x1001010101120,[.raw 2 0x1f7775f 29 0x53605340f330a2d021a0218041602110a0c0a031915013b0224020a06]⟩,⟨2,0x3f97d99d2c4cd8e32d1c,0x1001020111001,[.raw 2 0x1f7f57d 31 0x139020f3a05370f3519340a330a320a30192d052c02265a24041f0a1d461b]⟩,⟨2,0x390a15641a839cc49cf0,0x100100211100,[.raw 2 0x37dfd5f 31 0x12b02053b0f3a0538053205310f2e0a2d01280221021d041604152800231b]⟩,⟨2,0x869cc0d80bb0b7dccc92,0x100100111200,[.raw 2 0x37df57f 10 0x12b020137020c020a06]⟩,⟨2,0x31ea285e463c049a811a,0x1010101120,[.raw 2 0x3f7775f 31 0x537193614330a31192d052b021f021a041602122815013b0224020c020a08]⟩,⟨2,0x5dd012041cbd9bb6619a,0x112010000111,[.raw 2 0x35f7fd5 8 0x135020138020304]⟩,⟨2,0x69a5717b2a28f3e0d17e,0x101001020011,[.raw 2 0x377dff5 12 0x13b0201360224020c020a08]⟩,⟨2,0x2c572bf8cdc3f938612e,0x1101001020011,[.raw 2 0x177dff5 12 0x13b020c0401360224020a06]⟩,⟨2,0x6832f4125bf8f806a6a2,0x101001010021,[.raw 2 0x377ddfd 19 0x13b02053a0524012101170214011005030a0f]⟩,⟨2,0xa2ed7a223bcdcea4204,0x110012000111,[.raw 2 0x35f7fd5 10 0x134020a040138020304]⟩,⟨2,0x16275dda34d460b4694e,0x1001120111000,[.raw 2 0x1f5f57f 27 0x53919330532052b012814240421041d0e181e032d150134020a04]⟩,⟨2,0x4f0a87d91a36efdd95f2,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x138020134020a020306]⟩,⟨2,0x56c0db6f1682006e49a2,0x1001201110000,[.raw 2 0x1f7d5ff 10 0x1380201350224020306]⟩,⟨2,0x2b7005868c0d7141835a,0x1100100111200,[.raw 2 0x17df57f 10 0x12b020c040137020a04]⟩,⟨2,0x88660378be9df606d5e,0x1001012110001,[.raw 2 0x1f775fd 12 0x13901380134020a08012d02]⟩,⟨2,0xb93a560a6ef151c47b10,0x110021000111,[.raw 2 0x35fdfd5 27 0x134020a04053919330532052b012814240421041d0e181e032d15]⟩,⟨2,0x232fae96c7af4b7efcb6,0x112101000110,[.raw 2 0x35ddfd7 10 0x1380135012d06013902]⟩,⟨2,0x355a225b312cd9dbbcc,0x1010110021,[.raw 2 0x3f775fd 29 0xa3a0a390a3619310a2b0a240421061d04190218040d2317012d020c04]⟩,⟨2,0x344d76b080855053a7ba,0x1001101210001,[.raw 2 0x1f5ddfd 14 0x138020004013a012c012b020308]⟩,⟨2,0x9510cbac08448498dcbc,0x110201001110,[.raw 2 0x35fdf57 12 0x12d02013901380135022408]⟩,⟨2,0x135e9538434cc53c7196,0x110101001120,[.raw 2 0x35ddf5f 25 0x12d02053b0a3a0a3905310a24021d021a02180213020d1415]⟩,⟨2,0x1db127ab794ee78893a8,0x1110101001120,[.raw 2 0x15ddf5f 29 0x12d020c040a3a0a390a3619310a2b0a240421061d04190218040d2317]⟩,⟨2,0x5c42781a1df815c6b33a,0x110101010021,[.raw 2 0x35dddfd 29 0x13b0224020a06053605340f330a2d021a0218041602110a0c0a031915]⟩,⟨2,0x143d4c44e5b7bd4ac7aa,0x1010010201110,[.raw 2 0x1df7f57 36 0x13a020304323b7d3901af3819377d34193101c82b072a03280a203c1d321c640002f71b]⟩,⟨2,0xdaa97f7c80677f7f97c,0x101101210000,[.raw 2 0x375ddff 44 0x1af3b04a63801af3301c83002f72f04a62b072a01290f28072601962001961d0a1108e51b013a0203020006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5804.length) := [(0x19a4c094ae57edbb089e,0,40),(0x17d2393687f673b2658b0,10,40),(0x712030fc0d7d5dd10570,10,42),(0x4542cdc84883ff775308c,12,13),(0x76a6852590961a99a000,13,29),(0x1e34cc937daea94d19d0,14,31),(0x1cf7d85ba9222510c1040,14,36),(0x5956bd13f553d37709dc,14,51),(0x4198a3dd46ae455211778,15,43),(0x5b2c6537f305ae5e4536,17,43),(0x1b4b89ace3c7bbd35c30,17,51),(0x2f4386d45e78cad2488f4,17,58),(0x38d662b3785ddd82a6f4,18,32),(0x60768c9e7b17bb0f4722,18,43),(0xe424b0130f4f2cc08c88,18,57),(0x8516028af7ac7d6837c,18,59),(0x4a466040a2a6a9150a1c,20,55),(0x16611fe63de684e4afe3c,21,45),(0x3a5181194c3d1c8d8618,22,25),(0x52740c8036c1f8ef0f64,22,26),(0xebac0bec637db224ecc0,22,49),(0x1d16cb50563ae37d72bbe,22,51),(0xa8d11632be0c7a57794a,22,52),(0x14361c75ba0b2ddd55472,22,54),(0x286a345443042d286b53c,22,58),(0xa6c1572aa6c875b71c,24,24),(0xa950fb7e6845f23a8020,24,32),(0x13d1fb762c66989bcda00,24,36),(0x22d94a41c25a544cf1ce,24,40),(0x29c71bfb2de4b044340d0,24,49),(0xec65a3395a7728f1d0d2,24,57),(0x17aad79b66cfeabe77866,24,58),(0x7f4f7eebae33d3bd9b12,26,57),(0x1ad82047f93949cd84964,28,36),(0xde08fdab4c773c70057c,28,58),(0xe08381ba08d49f10a8d0,29,29),(0x139877c00b671bfec120,29,40),(0x850d33c112995ac23dcc,29,51),(0x70a4096b4a9f710b1bcc,29,52),(0x1c7b6f85fa00257244394,31,45),(0x110d15b8339c059393a22,31,53),(0x9b2eb14fdf56b578ec,32,42),(0x13a2ea32743e630d2b3ea,32,45),(0x2aebb2bbd62ed6c6726b0,32,49),(0x5ae1b906273a656eb7c6,32,51),(0xa475a85a18023416be6,32,56),(0xd50f1ca3b12d7710472,33,40),(0x31bf5cb985fdfb9df4aa,33,45),(0x23008a4011e2571bd319,39,55),(0x3a6f8c347ec057c94d6,39,56),(0x95321591abbac31e77d4,40,55),(0x615f086266326d694773,40,57),(0x10d3222a07179c002d0d,42,55),(0x5a197d5d2de95b054d3a3,49,55),(0x6dacc161211acc13fbe02,49,56),(0x37bfe27bcbb3dc5e246d9,52,53),(0x6ab80fcbddcb2978d0ed7,53,58),(0x525350085074aadf4011c,56,56),(0x6c69e0b2897f571bbee08,59,59)]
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
theorem conclusion : AffineWireTree.Solves t5804 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5804

namespace W113Vega13.C00.N5805
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5805
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5805.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x1d84f5650ee7e,0x1010210101100,[.raw 2 0x1df775f 17 0x13b02053405330221041d021802120a0d]⟩,⟨2,0x6fb857b678d8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x375dfbb67c90c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xb77e56639884,0x11011000211,[.raw 2 0x3d75ff5 10 0x137020a04012b020c04]⟩,⟨2,0x1072c9cfb4b74,0x1011011000211,[.raw 2 0x1d75ff5 10 0x137020c020a06012b02]⟩,⟨2,0x6ea7b917c0c2,0x1001010112001,[.raw 2 0x1f775fd 6 0x13902012d02]⟩,⟨2,0x9d621f1614a6,0x1001010110021,[.raw 2 0x1f775fd 29 0x233a32390f340f33052b1424121d081a021904180613020d4619012d02]⟩,⟨2,0x1c8751d76a03c,0x112010000111,[.raw 2 0x35f7fd5 8 0x135020138020304]⟩,⟨2,0x11b509eaf508c,0x1001010100021,[.raw 2 0x1f777fd 17 0x131020c041e32052d1e2b012716213c0b]⟩,⟨2,0xc7ecded72438,0x1001010101020,[.raw 2 0x1f7777f 23 0x133020304053a053805340421041d020f0a020a000f11]⟩,⟨2,0x11119c5eb78,0x112010001111,[.raw 2 0x35f7f55 8 0x135020304013802]⟩,⟨2,0xe1aaf651862c,0x1010010101120,[.raw 2 0x1df775f 19 0x13a020304053405330221041d021802120a0d]⟩,⟨2,0x9cc9af57e0e0,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x138020134020a020306]⟩,⟨2,0xa8e0d7e7848e,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020c06012c02]⟩,⟨2,0x26dc071f188a,0x1001020111100,[.raw 2 0x1f7f55f 10 0x136020c04012c022404]⟩,⟨2,0x1ef1a68101a6,0x1001120111000,[.raw 2 0x1f5f57f 27 0x53919330532052b012814240421041d0e181e032d150134020a04]⟩,⟨2,0xde041b03196,0x112101000110,[.raw 2 0x35ddfd7 10 0x1380135012d06013902]⟩,⟨2,0xe3d6492ddfe,0x1001010200011,[.raw 2 0x1f77ff5 24 0x131020c04012a012901280127012614214620141a01af11]⟩,⟨2,0x1368ceaabc56c,0x101201010011,[.raw 2 0x377ddf5 17 0x53405330221041d021802120a0d013b02]⟩,⟨2,0x4a654a20307e,0x110201001110,[.raw 2 0x35fdf57 12 0x12d02013901380135022408]⟩,⟨2,0x19eba3d662fa8,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013902]⟩,⟨2,0x7387687a1e54,0x110101001120,[.raw 2 0x35ddf5f 29 0x12d02233a32390f340f33052b1424121d081a021904180613020d4619]⟩,⟨2,0xd2da62dff036,0x101021010011,[.raw 2 0x377ddf5 33 0x53919361e341e32193101822f502b01281e210c1d14191418280d01d21b013b02]⟩,⟨2,0x165365d8fd4,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013302]⟩,⟨2,0xd31f4f2ede0c,0x110101211101,[.raw 2 0x35ddd5d 17 0x12a01280a2118200a1a46003c0d013302]⟩,⟨2,0x1d12fe3fcbb8,0x101101010021,[.raw 2 0x375ddfd 19 0x53405330221041d021802120a0d013a020304]⟩,⟨2,0x3337d1fd5ab2,0x1010010200111,[.raw 2 0x1df7fd5 42 0x13a02000404bf36058a337d3202c52f058a2d02f72b0d28022702842001e61d1e18641702e8120bc31b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5805.length) := [(0x2389e4b7ba9c,0,24),(0x68048d370bb2c,10,29),(0x49406a1e7bbb5c,10,57),(0x10c325aa06a218,12,12),(0xc22fb2dda0488,12,14),(0x6745befc38b4,12,26),(0x20299a9330b34,12,33),(0x2d25c55646274c,12,43),(0x28ef6cdcc6709e,12,51),(0x71686a0e776ee,12,57),(0x21c8bc62dbc64,14,53),(0x3f5473d95fefc,14,55),(0x186a273e9ac74,18,24),(0x43ee33f7b4288,18,33),(0x3055a63301ae,18,55),(0x976b5bdffe1c,22,24),(0x3a3e501ee88,22,36),(0x2cd050ed389d8,22,45),(0x9c7c9525d441c,22,51),(0x6f28dc40e8a44,22,52),(0x7853aad0e370,22,55),(0x1a5a6a107b770,22,57),(0x251ee46f8ac0,24,28),(0x556f8682e1852,28,55),(0x4386132833e0,29,29),(0x2b52d928abd0c,29,32),(0x1f788afd94a94,29,33),(0x60a004253ec72,29,55),(0x68d69fb2a05c8,32,36),(0x32b602d107294,32,45),(0xa5083c637650,32,51),(0x2e806d53addda,32,59),(0x1ad6054b7bf0,33,40),(0x2f0a05494c568,33,45),(0x39d6e79112faa,33,51),(0xa79517c3459ee,33,53),(0x335fd8c90852c,33,59),(0x1e0e17af7b29e0,35,43),(0xab7c23a915a,40,59),(0x13940dbdf600eb,43,43),(0x1cc47b5cb7fcce,43,51),(0x19110b407e089,43,56),(0x3b0dbe53eb91a,43,58),(0xacac864d07d00,43,59),(0x13634a3bbbf02a,45,45),(0x6d0b75ecdcaa7,45,50),(0xd50ad7b5a15e1,45,55),(0xbed22a7184b7a,45,56),(0x152bbc1a7f682e,45,57),(0xe2b8aa79620d3,45,58),(0xbdcb2582ea0b1,49,54),(0x154f9b9a900c46,49,56),(0x1031194dcd5715,51,55),(0xa836301a9982b,51,56),(0xafb7dc38df099,53,53),(0xa7217b51d31d1,53,59),(0x5398ed1c00,54,57),(0xaab3643b0b98e,54,59),(0x3a60d1d8b1563,55,56),(0x8720f0ddfb3d5,55,59),(0xb81dea98fcd88,56,56),(0xeb81d828cde15,56,57),(0x146471dde1ff74,57,57),(0x1911dc8b0bb72d,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t5805 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5805

namespace W113Vega13.C00.N5809
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5809
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5809.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0xa7e268435916c9801a0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x250a023bfc9d8052058,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x45e2b0ae537690ce48,0x100100211100,[.raw 2 0x37dfd5f 31 0x12b02053905380f3219310f2d01280a241423022102160815280c1400281b]⟩,⟨2,0x150c2af9edf63d02b4,0x100100111200,[.raw 2 0x37df57f 10 0x12b020137020c020a06]⟩,⟨2,0x1afa496a90eef62fb3e,0x11011000211,[.raw 2 0x3d75ff5 10 0x137020a04012b020c04]⟩,⟨2,0x893aa3088a628d42b2,0x1011011000211,[.raw 2 0x1d75ff5 10 0x137020c020a06012b02]⟩,⟨2,0xbf486a1ba4dd42b4ec,0x1010210101100,[.raw 2 0x1df775f 19 0x13c020a04053405330221041d021802120a0d]⟩,⟨2,0xb433c3dc0747240dcac,0x1000210101100,[.raw 2 0x1ff775f 22 0x13c02012a01290128012701261421461d141a01af11]⟩,⟨2,0x8b77325c1a87d2ef20,0x1011011200011,[.raw 2 0x1d75ff5 31 0x53905380f3219310f2d01280a241423022102160815280c1400281b012b02]⟩,⟨2,0x2b45fe08c3b5ca8a69a,0x1001010110200,[.raw 2 0x1f775ff 8 0x13b02012d020004]⟩,⟨2,0x43b3e03e26939d6f76,0x1100100111200,[.raw 2 0x17df57f 10 0x12b020c040137020a04]⟩,⟨2,0x24e7e87f60adf3b42de,0x110201001110,[.raw 2 0x35fdf57 23 0x12d020f3c0a3b053a05310a24061d0212020d0a000f13]⟩,⟨2,0x14b9d2feaa1f39db4ae,0x1001020110100,[.raw 2 0x1f7f5df 10 0x13b02012c0224020306]⟩,⟨2,0x23aee07981f8209b6c0,0x112010001111,[.raw 2 0x35f7f55 8 0x135020304013802]⟩,⟨2,0x3710426120153c3585c,0x1001010200010,[.raw 2 0x1f77ff7 17 0x13302192b01280a2102200a150a001e0d]⟩,⟨2,0x383da561ee0dfb1bc,0x1001010100020,[.raw 2 0x1f777ff 20 0x13302012a01290128012701265a21141a01af0f]⟩,⟨2,0x46952ca1069a31c4dcc,0x1001010101020,[.raw 2 0x1f7777f 27 0x133020304413b4139022914240a233021041d020d018200018213]⟩,⟨2,0x1d3d56e2cf4817e7ffa,0x110101010121,[.raw 2 0x35ddddd 27 0x413b4139022914240a233021041d020d0182000182130133020304]⟩,⟨2,0x361118e3ffb7fcab3cc,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013302]⟩,⟨2,0x2ad841a810d8f144a64,0x1001010200011,[.raw 2 0x1f77ff5 24 0x131020c04012a012901280127012614214620141a01af11]⟩,⟨2,0x64bebc0755d0df50da,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013c02]⟩,⟨2,0x29e76745a996874ee0,0x111021000011,[.raw 2 0x357dff5 25 0x12c02143c053b053a05320a2b0a24042102190218020d1915]⟩,⟨2,0x1f40fabe5012494a2e8,0x112010000111,[.raw 2 0x35f7fd5 8 0x135020138020304]⟩,⟨2,0xad141d5d6bcc557c3e,0x111021001011,[.raw 2 0x357df75 10 0x12c020304013b022404]⟩,⟨2,0x1648eafcd5b97d042c,0x110101001211,[.raw 2 0x35ddf75 8 0x12d020004013b02]⟩,⟨2,0x236b314c7cbac387588,0x111001210011,[.raw 2 0x357ddf5 27 0x5353c230620021e0e1d021c021a021904160413040d2d17013c02]⟩,⟨2,0xdefa4369456643ef00,0x110012000111,[.raw 2 0x35f7fd5 10 0x134020a040138020304]⟩,⟨2,0x8a4dbbc111a4dcaefc,0x110012001111,[.raw 2 0x35f7f55 10 0x13a0134012d06013802]⟩,⟨2,0x1780528c7cfa7ebd7b6,0x100101210101,[.raw 2 0x37ddddd 40 0x1963b01963902933802933402932b042901283224322364200a1d0ac60004a619013a0133012d06]⟩,⟨2,0x2a75f257d672feaf98,0x110210000111,[.raw 2 0x35f7fd5 10 0x1350224040138020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5809.length) := [(0x1ac6f94c7c777c948e90,3,13),(0x246451ef6e08334e8b6,3,38),(0x4dee6c2261b1575856,3,41),(0xde69b5b648ddcb24b34,12,13),(0x5fd09a89ce8509048b0,14,14),(0xd1d6795f7d12676e2ee,14,45),(0x52ee9119749ffccd58,14,53),(0xd1708b83f73627ed49e,15,43),(0x19941cb4eb2e2841b3e,15,60),(0x4b7f21a0e3ab6e560d4,16,22),(0x5fa95207da354f91688,17,43),(0x8b7a49712dcc5340e30,17,51),(0x14731176ecbb8943ea0,18,18),(0x82f41b7b0ee8afd7bc,18,26),(0x33a34348f56e53b2264,18,29),(0x1aef5f35b79fea61620,18,33),(0x42af47e47f3d946eb80,18,58),(0x53cc99b634eed7fb0fc,19,43),(0x398f29df687d74284dc,20,22),(0x89703ca1225ca2e7cae,21,60),(0x67b2910216a8c074,22,30),(0x2644109cb47a2d86288,22,31),(0x16f8261652bc4ae32,22,39),(0x836ad2f26107e35efa6,22,43),(0x9042a4dfbae7fda8d98,22,48),(0x381e8bf25780a858b1a,22,49),(0x25d57a5380a0881e54c,24,51),(0x4d2952fbadf96f511c2,25,58),(0x7af105160046ae469b6,27,57),(0x1993466ca80f52faccc,28,29),(0x55e419adbef48c440d8,28,32),(0xa5f495444d58a4b3974,29,29),(0xfa2c9a2b4f2908ce06c,29,32),(0x1a310f9fab66796c8c4a,29,55),(0xd9cedd203ceab1ef392,31,60),(0x24ed095b0bcdf48b9a4,32,32),(0x8a3d753a9aa5f1b79e,32,57),(0xce8dbfe358a954d78ec,32,60),(0x181b5244530e093c13e,33,40),(0x11f29d97a9259527a90,33,43),(0x111c8c503a0fa36dfed8,33,45),(0x16c440a266a3739d9a96,33,51),(0x8cc31375259ca6f7f12,33,53),(0x398ff5376e48acc1fd,38,45),(0x3ba95ad8e37072f69e4,38,60),(0x125964211f90009bce9,39,54),(0x1b4d7cdf06453ac618e,40,55),(0x2df4598eb6f6995df10,40,58),(0x117f31c7160ef8e1d01,40,59),(0x3d78dfb8cde3ef70a9,42,57),(0xcb647fe2252ba64a379,43,43),(0xfab2936f9b5cd51af03,49,54),(0x13408b0bcc5294565985,49,55),(0x271d5e6b8b6e4cb2a166,49,56),(0x3dd824cf8ba846d563b,51,55),(0x17131f75a8442091d6d0,51,56),(0x6699abbbb4cf7e8a5fb,51,59),(0xbb05bbc36ed29f5f034,52,58),(0x12794a42ac18f393cb4d,53,53),(0x1a62051d5d676a9fa42f,56,56),(0x75e4998b6457993d1ab,60,60)]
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
theorem conclusion : AffineWireTree.Solves t5809 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5809

namespace W113Vega13.C00.N5810
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5810
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5810.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x183f4f6d0d0188056f8,0x1001010100120,[.raw 2 0x1f777df 35 0x503b69391e37193401a0331e2b012a141a0a1820160a113c0c028919013c0224020306]⟩,⟨2,0x3bdf0cd1ddab458be16,0x1001010101120,[.raw 2 0x1f7775f 25 0x53b05340f330a2d021a02180416021114031913013c022404]⟩,⟨2,0x4652aa74393ddcb528,0x1011011000211,[.raw 2 0x1d75ff5 10 0x137020c020a06012b02]⟩,⟨2,0x24e425e7734348dcdae,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3a9b4595432fda3818,0x1010111200,[.raw 2 0x3f7757f 10 0x136020139020c020006]⟩,⟨2,0xbeccfdf3ebdadc78a2,0x1001010111200,[.raw 2 0x1f7757f 10 0x13b0203040139020004]⟩,⟨2,0x10125b396a93f50994,0x1001210111001,[.raw 2 0x1f7757d 25 0xa3a0531052f1424021d061802120a0c0a030a001415013902]⟩,⟨2,0x22100b383d707100e7c,0x11011000211,[.raw 2 0x3d75ff5 10 0x137020a04012b020c04]⟩,⟨2,0x13546ffcbd6aaf8697e,0x100100111200,[.raw 2 0x37df57f 10 0x12b020137020c020a06]⟩,⟨2,0x992a4a9e4a37d3d3d0,0x1001010121100,[.raw 2 0x1f7775f 10 0x13b020304013c022404]⟩,⟨2,0x8b3b9736f11777fecc,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b02053c05380f321931142d01281424142302160a15280c14002d19]⟩,⟨2,0xc66a604cf6b5c36f26,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13802013a0134012d06]⟩,⟨2,0x34700a779629d58d728,0x110201000110,[.raw 2 0x35fdfd7 25 0x139020a3a0531052f1424021d061802120a0c0a030a001415]⟩,⟨2,0x90a528f284b49ec7e6,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110131020c04]⟩,⟨2,0x4704beb8a9902c5738,0x112010001111,[.raw 2 0x35f7f55 8 0x135020304013802]⟩,⟨2,0xbfbdfdd0095e8fce38,0x110101011021,[.raw 2 0x35ddd7d 35 0x13c0224020306503b69391e37193401a0331e2b012a141a0a1820160a113c0c028919]⟩,⟨2,0x156763369e3bd7388d0,0x110101001120,[.raw 2 0x35ddf5f 29 0x12d02053c053b053a05330a31052b1424021d041a0219020d140c1919]⟩,⟨2,0x15880cb5c6aee63678c,0x1111001020011,[.raw 2 0x157dff5 10 0x13c020c040136022404]⟩,⟨2,0xd0eef183a1528e58ba,0x110101211101,[.raw 2 0x35ddd5d 17 0x192b01280a2102200a150a001e0d013302]⟩,⟨2,0xbf2433e54f1d325890,0x1001010110021,[.raw 2 0x1f775fd 29 0x53c053b053a05330a31052b1424021d041a0219020d140c1919012d02]⟩,⟨2,0x3ce44e74969026eda4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x67e05dc1f8b4c78554,0x1001010200011,[.raw 2 0x1f77ff5 24 0x131020c04012a012901280127012614214620141a01af11]⟩,⟨2,0x1189b28aa58f28b5098,0x110012000111,[.raw 2 0x35f7fd5 10 0x134020a040138020304]⟩,⟨2,0xa561a4aab299bda51c,0x112010000111,[.raw 2 0x35f7fd5 8 0x135020138020304]⟩,⟨2,0x1ecd4f5de4f7f7533de,0x120111100,[.raw 2 0x3fdf55f 10 0x136022404012c020c04]⟩,⟨2,0x84b30f25b1c2ea35a,0x100101211101,[.raw 2 0x37ddd5d 23 0x5340a2b022102200217021502120a000f110133020a04]⟩,⟨2,0x108369376750b3f87c,0x100021000111,[.raw 2 0x37fdfd5 31 0x1340201823a5a3314325a2d03286e2408201e1d3a180214080f640a01cd19]⟩,⟨2,0xb77c2ee59d5ce30658,0x1002101111000,[.raw 2 0x1fdd57f 8 0x138020304013502]⟩,⟨2,0xb8422cac99913c3fd8,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201360224020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5810.length) := [(0x1aa030b94744e5df618,0,40),(0x79d046269dbcee3844,3,38),(0x11208629566c2c1a7c0,3,39),(0x134eeb1987065abeda8,10,40),(0x7af48379f096d309b24,12,13),(0x6797a4c85d6a1731e98,12,15),(0x25d4811e813e5a84128,13,29),(0xb97ede990f5dd6e506c,14,36),(0x1f58a06ff3e4cdebca,14,40),(0x457c24d9abf3d3e4c4a,14,51),(0x28057a01ca4954cb788,15,22),(0xd91e21a0f0ce10036cc,15,43),(0x12cd18c902069ec36c,16,22),(0x4066d983f24fa27fd76,16,58),(0x87a8c915f40aeabdd6e,17,51),(0x1b869e69eaa3ffe7544,18,58),(0x4e5d3c7ca917a6b241e,21,57),(0x4f697ee271878aaaeac,22,22),(0x1ecc20c2e06745cea58,22,36),(0x65f96e65132371f198e,22,48),(0x1cb02d65c59c022e180,22,51),(0x936e76bb83e7e0a3b62,22,52),(0x64eed2ce70c69295f7e,22,59),(0x183c7a8f8c6baad7be0,24,32),(0x152e0c485ef030d246e8,24,36),(0x66182338a303f8b820,24,40),(0x2293899d06bf3a25d5a,24,43),(0x5790bc5c33b77595202,24,49),(0x140133bf8406fb0152,24,52),(0x353c6a3ef7ee82f9f50,28,36),(0x131a39098d2a55794c,28,40),(0x13f23ea4f2b4d3e482c,29,47),(0x1b05c6310cf6e17259a,29,50),(0x4c6978ece189b47f40,29,52),(0x161fd590dc9f3fa4194,31,45),(0x8d374e7f58544c692ae,31,57),(0x2f3cd5352560d3f0724,31,58),(0x2eb029934520f4497c,32,32),(0x3397f905f971abb5cbc,32,36),(0x2f9d557337cbde213c,32,40),(0x23a09a02d9f06a083c8,32,43),(0x47652c6d4f821c91e68,32,49),(0x2b7e745ca56f3866ad6,32,56),(0x67d2c83e9ff9335ad12,36,53),(0x629067bd17cc9f9d2d,40,45),(0x218169efd00c7b84b94,40,55),(0x17208ac921be803fed1,40,58),(0x296fb0547c6ca2a9ae,41,58),(0x13f58542a6602d3bdd6,42,57),(0xa03a29f0efceb869a5,42,58),(0x45395269db0df5782d5,43,43),(0x4ff7a9986e20861f88a,43,59),(0x62501d62cffcbad7267,45,45),(0x1132168302433a0f454a,49,55),(0x1f293d8b23a1f632c824,49,56),(0x62b778317c2e89d2265,49,59),(0x7ac9d2d68e42cc921ae,51,54),(0xa72d35291cfde293bfe,51,59),(0x4494540fde4aaf248fa,51,60),(0x1b383bccd28276fb9ae2,52,53),(0xa22b06b623ffd0044bf,56,56),(0x878a30c2aaa554beff1,60,60)]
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
theorem conclusion : AffineWireTree.Solves t5810 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5810

namespace W113Vega13.C00.N5811
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5811
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5811.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x1630d6f1c8fd64a74c4,0x1001010100120,[.raw 2 0x1f777df 29 0x130020c041e3b0a3a05330a32142b0a240a21021d02190217040d2d17]⟩,⟨2,0xa3b8e61d90de68cd2e,0x1211011000011,[.raw 2 0x1d75ff5 34 0x3db3b02f733322f042a11280427141728161412141002e80e02a20d0cd919012b02]⟩,⟨2,0x53aa08bb1ab5f7e24e0,0x200100111100,[.raw 2 0x3fdf55f 34 0x12b0203db3b02f733322f042a11280427141728161412141002e80e02a20d0cd919]⟩,⟨2,0xf006660b70b066200c,0x1001210111001,[.raw 2 0x1f7757d 21 0x53b053a05310a2406180212020d0a000f11013902]⟩,⟨2,0x79dffafc60029349e2,0x1001012111001,[.raw 2 0x1f7757d 12 0x13a01380134020308013902]⟩,⟨2,0x2c0ff6242863de028e,0x201011000011,[.raw 2 0x3f75ff5 12 0x12f02013a0139012b020c08]⟩,⟨2,0x3d41f5f2cb6b82e75c,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x111ff44d6d0aff36e0,0x1011011000211,[.raw 2 0x1d75ff5 12 0x13a01390137020c08012b02]⟩,⟨2,0x89ba29b15ae7f9d534,0x100100211100,[.raw 2 0x37dfd5f 24 0x12b024b3b32331932022903280a20141914163c1501e113]⟩,⟨2,0xb8259e8671368a3ef0,0x1011011200011,[.raw 2 0x1d75ff5 24 0x4b3b32331932022903280a20141914163c1501e113012b02]⟩,⟨2,0x3d1bd3f78bd309eb86,0x1020111100,[.raw 2 0x3f7f55f 29 0x1360202f73b029333042a0b281082242817281002840e01be0d08e513]⟩,⟨2,0x6ac14f6ff2a022c56c,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201360224020c06]⟩,⟨2,0x3934aacd725a76ff832,0x120111100,[.raw 2 0x3fdf55f 36 0x13602240403db3b02f733322f042a11280427141728161412141002e80e02a20d0cd919]⟩,⟨2,0xe7877561f6a32d27e6,0x11011000211,[.raw 2 0x3d75ff5 12 0x13a0139013706012b020c04]⟩,⟨2,0x6725adda905b96ad44,0x1010200111,[.raw 2 0x3f77fd5 35 0x137022204503b193a0f3832331932322b0228142438200619020f0a0d02980c019b1b]⟩,⟨2,0x3708cbc0fd39b2678d0,0x1001010200111,[.raw 2 0x1f77fd5 31 0x1370222020c06193b053a0f330f32142b01280a240a231220021d02193717]⟩,⟨2,0x5f209920ca81aef4c4,0x1012000111,[.raw 2 0x3f77fd5 33 0x13702503b193a0f3832331932322b0228142438200619020f0a0d02980c019b1b]⟩,⟨2,0x41ee7b1d6b5e417c074,0x110201000110,[.raw 2 0x35fdfd7 21 0x13902053b053a05310a2406180212020d0a000f11]⟩,⟨2,0x573df6b38aa24494fe,0x2010111100,[.raw 2 0x3ff755f 12 0x13602013b01380135020c08]⟩,⟨2,0x2c24436a5d9cead0a88,0x110101011021,[.raw 2 0x35ddd7d 29 0x1e3b0a3a05330a32142b0a240a21021d02190217040d2d170130020c04]⟩,⟨2,0x11725e4c52759bc6c8e,0x1001010101020,[.raw 2 0x1f7777f 12 0x13302030401390204020006]⟩,⟨2,0x52076adc833927f60a,0x110012001111,[.raw 2 0x35f7f55 10 0x13a0134012d06013802]⟩,⟨2,0xfb1e32b78262407c12,0x110101002011,[.raw 2 0x35ddff5 8 0x13b020136020c04]⟩,⟨2,0x3c42e07197b536c418,0x112101000011,[.raw 2 0x35ddff5 12 0x13b01380135060136020c04]⟩,⟨2,0xf862bc3404b5d93352,0x111201000011,[.raw 2 0x357dff5 14 0x13b013801350601360224020c06]⟩,⟨2,0x1e8dda38d88d572b44,0x112010000111,[.raw 2 0x35f7fd5 8 0x135020138020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5811.length) := [(0x11405bb796e182901e6,0,40),(0x1f577d9e874160f966e8,3,13),(0x2ceba192788f0f4aac,3,26),(0x80e9232555c47f6812c,12,13),(0x773e80981ded00d8660,12,14),(0x1ea5428342798952d80,13,29),(0x2ff315154f5425f51f2,13,59),(0x1a71c9d406ee7b2f198,14,14),(0x599dfa745f377be6b4,14,40),(0xbae72455b00d3637496,14,51),(0x5756cee7a50f75452e8,14,52),(0x25b7dab9c67f365254c,15,24),(0x57dfcc1ea03dbfc881a,15,43),(0x2ec715ec2cf32ca76b8,15,57),(0x7805b897d43048272ca,17,51),(0x5a5f247992ad5eff58,18,18),(0x5e49eb6689318d6a3c,18,29),(0x99a283036ff13b0eee8,21,57),(0x59bddce44739dede7bc,22,22),(0x1569d1eee55d5c3ef94,22,24),(0x7245042a0ab6a0e41dc,22,36),(0x5f1fa581611dd3ac394,22,51),(0xb2e200a3fab03d7fd42,22,52),(0xb9a7a10036bcb1e4b4,22,55),(0x24c9be199b131cda134,22,57),(0x6ef4ad07e1e0025334,23,58),(0x1f35e0af6a4cf48a1a8,24,24),(0x1b5368f031ded2d158c,24,31),(0x642ed325ad523146fc0,24,32),(0xb08ac268289b5ddc3e,24,40),(0xc6256113c5a77a4460,25,29),(0x28225cbf1cfd55e3e56,25,58),(0xd48eaa0e0ae439c1f4,26,43),(0x62c27bc321964a2354,29,29),(0x1dd3d08c8fe8c9b203a,29,47),(0x188c9a9c2a444c2f99a,29,50),(0x52ea79ef69169b0dec8,29,55),(0x4a44956d7a4860ae826,29,59),(0x194740ac4806ba872c,31,53),(0x10bbf6aaf03aaddfdf4,31,57),(0x5f521989b2768d54a80,32,32),(0xde81e1ef4e513a5d28,32,36),(0x3b18c7a2a02bc54a64,32,40),(0xc07b37156bf7d1c83e4,32,51),(0x112d16ac839287b2f54,33,51),(0x130815820f9cfd2bbe,33,58),(0xd3b7c20e74189c5ab10,33,59),(0x3b407c0795a4726afbc,36,53),(0x193df058ce09722eb2,38,58),(0x252a2b93f285d626460,38,59),(0x1124f4a05c3bfd8af6,39,54),(0x3d433112338ed5cf10,39,59),(0xdbfcf0e3f1a83d2cda,40,55),(0x1a7417f6b0ae73156d4,40,58),(0x2e63d457d258ad93dd,41,58),(0x1fb073e8232b07721b,42,57),(0x667c07334fbb06e50aa,43,43),(0x29a0df28c7055e71889,45,45),(0x286aeca90f7bcd4bf60,45,51),(0xa66782a4be0c990ddb5,49,55),(0x102400a0e7203d4317e0,49,56),(0x143adb6c6501837a08d4,51,54),(0x7dda92a5f86d80e7aff,52,53),(0x578df197156143f9a5b,54,59),(0x936cebf92630ef99454,56,56)]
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
theorem conclusion : AffineWireTree.Solves t5811 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5811

namespace W113Vega13.C00.N5814
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5814
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5814.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 33 → CachedRows.Data := ![⟨2,0x457adb66a019d945122a250,0x1001020101100,[.raw 2 0x1f7f75f 25 0x13c02193419321931012832240a21081f121d0819120f4615]⟩,⟨2,0x122b18c957a19c4a3934d7c,0x1000120101100,[.raw 2 0x1fdf75f 25 0x13c0224041e360531192c01290a210220021f021d100d4113]⟩,⟨2,0x337b19c80bf1b963fa21822,0x1000210101100,[.raw 2 0x1ff775f 24 0x13c022404012a01290128012701261421461d141a01af11]⟩,⟨2,0x1e58ca6c97265e4c3a2f86e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x45a62aca2b909661930230,0x1001010111201,[.raw 2 0x1f7757d 10 0x13c0204020006013902]⟩,⟨2,0x373a2512ba5bd7657257b7a,0x1001010100020,[.raw 2 0x1f777ff 20 0x13302012a01290128012701265a21141a01af0f]⟩,⟨2,0xf4666c54381c34fa57f720,0x1001010200010,[.raw 2 0x1f77ff7 17 0x13302192b01280a2102200a150a001e0d]⟩,⟨2,0x5e6de7d4d6f20a7827b1e8,0x100100121100,[.raw 2 0x37df75f 8 0x12b020132020004]⟩,⟨2,0x1a00041743bae408fe3a204,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x13c02240405353c230620021e0e1d021c021a021904160413040d2d17]⟩,⟨2,0x138c3dca4bf3ad5618ff28c,0x1010200011,[.raw 2 0x3f77ff5 23 0x13102053204210a200415041202110210040f280c2313]⟩,⟨2,0x2cbbe0a490cd4b7124b967a,0x1002010100010,[.raw 2 0x1ff77f7 25 0x13302643c323b19371935042801264621141d0a1c0a0e7d15]⟩,⟨2,0x540c2ff7f09c7e95d68746,0x110101000211,[.raw 2 0x35ddff5 10 0x1390200040136020c04]⟩,⟨2,0x97fab6c882ced2e6d05d0,0x1011011000211,[.raw 2 0x1d75ff5 10 0x137020c020a06012b02]⟩,⟨2,0x47867699c79062927d52e6,0x1011200011,[.raw 2 0x3f75ff5 36 0xa3a0f3841376e313c2e0f2d03281e245023182104200417041501a01b012b020c020a06]⟩,⟨2,0x9ffef3282111194b69cf66,0x1001011000211,[.raw 2 0x1f75ff5 10 0x137020c04012b020a04]⟩,⟨2,0x9fa367295396e848906b1a,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x13b020134020a020306]⟩,⟨2,0x50381a536562e3ddbbcbee,0x120111100,[.raw 2 0x3fdf55f 10 0x136022404012c020c04]⟩,⟨2,0x9d98422a65b7e49743602,0x1012100111100,[.raw 2 0x1ddf55f 10 0x13b020a020306012f02]⟩,⟨2,0xccf59b414c23af7b875f0c,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380203040134020a04]⟩,⟨2,0x35179bcd254cb517dfda2e,0x112101010010,[.raw 2 0x35dddf7 22 0x19337d32192d7d2b042701266e1d02930f013c020004]⟩,⟨2,0x71a82c2990db4d0de2e5d8,0x111201010011,[.raw 2 0x357ddf5 24 0x12a01290128012701261421461d141a01af11013c022404]⟩,⟨2,0x98e9ebae0f515ade62240e,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,0x2884d8dd36dac3194290cc,0x1100101000210,[.raw 2 0x17ddff7 12 0x13a020c040136020a020006]⟩,⟨2,0x15ce40b096c24806679298,0x1110101000211,[.raw 2 0x15ddff5 10 0x139020c020006013602]⟩,⟨2,0x117a29beea88ff587a54d76,0x1110101000120,[.raw 2 0x15ddfdf 12 0x139020c0401310204020306]⟩,⟨2,0x48f214f4c38fa7f87c295e,0x1201011000011,[.raw 2 0x1f75ff5 10 0x12f020c04012b020a04]⟩,⟨2,0x8837d4da33cc537c045986,0x111001210011,[.raw 2 0x357ddf5 29 0x5353c230620021e0e1d021c021a021904160413040d2d17013c022404]⟩,⟨2,0x582b7c547fdd12ab391b0,0x1011021010011,[.raw 2 0x1d7ddf5 31 0x132020004143c053905360a350a340a3305310a2d192b01282824021f2319]⟩,⟨2,0x38b8a43bd6dcacc06fb426,0x1001101210001,[.raw 2 0x1f5ddfd 16 0x13802000401340133012b040a02030a]⟩,⟨2,0x2983bbd87c5112755778da,0x110010201110,[.raw 2 0x35f7f57 16 0x1340133012b040a02030a0138020004]⟩,⟨2,0x3af0a326913c847cc9d218,0x1110101000121,[.raw 2 0x15ddfdd 16 0x139020c02000601320131012b020308]⟩,⟨2,0x65764945f38fb708bce0f0,0x110011000211,[.raw 2 0x35f5ff5 10 0x134020a04013b020304]⟩,⟨2,0x14c0ea6a1bc92df2b21f5e,0x110011001211,[.raw 2 0x35f5f75 10 0x134020a020306013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5814.length) := [(0x40562043f5471d01f36784c,13,13),(0x1b72949d31cbc47e38e7abc,13,18),(0xb5b9d8dfe81f1665b13540,13,22),(0x16b7c278820d8cedcd4771c,13,26),(0xfd32241a85ef797e96a5c,13,39),(0x579b733d1779495907cb4c,14,14),(0x40359c8e12a9feb0fb1d08,14,16),(0x77988ca05419260dd1d444,14,22),(0x1b72949d31cbc47e38e7abc,14,31),(0x1f7be9d802f99efed18460c,15,15),(0xd6ed88a47ab8283e21597c,15,16),(0x5aa4682ff1198e65ede7e4,15,18),(0x708587722c1b729496088c,15,22),(0x59000ff9016ee98b873344,17,18),(0x59c58c45748171b8466d4,18,38),(0x65ea35dfc798f12afb520,18,40),(0x3cb38e1e0c9ffac0c12944,21,40),(0x48d97e336deb5d4c058cd8,21,53),(0x1824a152666b0e3f6f9e02,22,38),(0xad40934143cbd06d8cf220,22,52),(0x254c2b8cd59f9abfb3bec6,23,40),(0x2acfdd665b77c0f3c976dd8,24,32),(0x1e847f478ccaaa1a603508,25,26),(0x25350984234ba3bcd3755c8,26,26),(0x326d00b50591dcb89a37ba,26,40),(0x3ee1fdc8e3eb1f74b65ea2,28,41),(0x484076b2ff59bae6fd05c6c,29,29),(0x4dc305f4a191120da9b68d0,29,32),(0x3cc26d759256b9070e653a,29,41),(0xad40934143cbd06d8cf220,29,58),(0x140eb268996d8756b878ad4,31,31),(0x2ac597e81259f09e81ef938,31,33),(0x6e464db8c87a16555816c,31,40),(0x47215fc57029f6596da,32,38),(0x6f60016986aa965145a18a,32,40),(0x2f7c32bcfeb205e6b8fbd4,32,42),(0x24062b488cd3fe34201c5c,33,39),(0xdb7e58dc0a1f53123716a,33,40),(0x2ade7e9adac14c63ede590,33,41),(0x175a65dcdb327457a3c5d74,33,52),(0x1a8879eb69fb853c1e9efdc,35,38),(0x231d3003f3d253b44142044,36,38),(0x71b8cae924a515eefbcda7,38,43),(0x8e6725f90619853b98ff9,38,49),(0x31bb520ab8e52179f5a069,38,51),(0x22e0bc3dcf09e123d71dc6,38,58),(0x507217e965f5fbced12db2,38,60),(0x60f9764e4e2e5cbae07169,39,50),(0x30fdf8c912870249489632,39,60),(0xbdafadd55bf7f7e32e138,40,52),(0xa2ceedc952d7bf5b08d36,40,55),(0x9dedd0738a65bd35d67aec,41,49),(0x77a6c2088b1079af0ae607,41,55),(0x1e67968747602b660a8d21b,41,60),(0x79415e335f08caa646caba,42,49),(0x57364eac4953b36060f98,42,53),(0x13b2819024eb3653ccf378,42,54),(0x25835d950f6686c152c575,42,55),(0x5ef2030664de3fe38fa703,42,59)]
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
theorem conclusion : AffineWireTree.Solves t5814 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5814

namespace W113Vega13.C00.N5815
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5815
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5815.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x70e8230ea2b35174062f92,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xb031ae166de122d18ac5d86,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xc450d50d116649aa863324,0x1010111200,[.raw 2 0x3f7757f 10 0x136020139020c020006]⟩,⟨2,0x866b6ca2556b800ebb15ac,0x1001010111200,[.raw 2 0x1f7757f 10 0x136020c040139020004]⟩,⟨2,0x39eb425534c8e750118604e,0x1001010121100,[.raw 2 0x1f7775f 8 0x136020c04013c02]⟩,⟨2,0x8a7ab839e35974ddf6d868,0x1001010111201,[.raw 2 0x1f7757d 10 0x136020c020006013902]⟩,⟨2,0x5548e0212c690db6cca31ae,0x1001010100120,[.raw 2 0x1f777df 25 0x53b0a3a05360f33021a02160215020f020e1913013c020304]⟩,⟨2,0x6f8b4da09b6d0354e6df464,0x1001010101120,[.raw 2 0x1f7775f 25 0x53605340f330a2d021a0218041602110a0c0a031915013c02]⟩,⟨2,0x2ea81f671e74eeaa5748b58,0x11011000211,[.raw 2 0x3d75ff5 10 0x137020a04012b020c04]⟩,⟨2,0x1ff25a363c354a35acacb3a,0x1011011000211,[.raw 2 0x1d75ff5 10 0x137020c020a06012b02]⟩,⟨2,0x6cbcd80220d0c5747a12878,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,0xcabd254f08b6c2cfe28f9e,0x110101000210,[.raw 2 0x35ddff7 10 0x139020136020c020006]⟩,⟨2,0x8474a58b83cf8c48dad2aa,0x1110101000210,[.raw 2 0x15ddff7 10 0x139020c040136020004]⟩,⟨2,0x22301b38e4df32449b3b930,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x13b020134020a020306]⟩,⟨2,0x86ed9758731032bbe62294,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380203040134020a04]⟩,⟨2,0x248871c0728f516e9699fde,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201360224020c06]⟩,⟨2,0x27cffcc358cf1c7d1395e5c,0x1111021000011,[.raw 2 0x157dff5 10 0x12c020c040136022404]⟩,⟨2,0x1536331932c2ef9814c1a88,0x112010000111,[.raw 2 0x35f7fd5 8 0x135020138020304]⟩,⟨2,0xbee05f9bcde0d57dbd1770,0x1110101000211,[.raw 2 0x15ddff5 10 0x139020c020006013602]⟩,⟨2,0x4b00067a39b143537d48e2,0x1110101010021,[.raw 2 0x15dddfd 26 0x13c020c041e3a55361e333731372d01270a1a0c163c03018c13]⟩,⟨2,0x27f8b3f7730f62029b7b540,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110131020c04]⟩,⟨2,0x119260ff7e76277fc9e35da,0x1002101110000,[.raw 2 0x1fdd5ff 8 0x138020135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5815.length) := [(0x13566a6dece52cf37886a4a,3,38),(0x2a59f43c5a1e1f446c4057c,10,31),(0xdc0a7c191526601ba82086,10,40),(0x5102cd9b8832773c0ed5d2,12,38),(0x57ed6ee6ef3fcf2cbe8b5cc,13,13),(0x2990eae728582d3c28154c0,13,51),(0x4b84c65e651efbed80c70,14,14),(0x233bf0588b8903f5dbe8cec,14,51),(0x99b0d3caa2a2131369d15e8,14,58),(0xe8eb0ef021e8f991f61c74,15,15),(0x81b855dfb8d1685a9c62288,15,22),(0x4d2a3ef416adc9b05248fb8,15,36),(0x1847623d0b60961c02f3c248,15,43),(0x96fb2c04486452a6cc7dade,17,51),(0x503f48e00e8216b5c7132b8,20,36),(0x1982ebc430817ebfc60e558,21,22),(0x33f702e4b813c7bb002880a,21,49),(0x1b7e0c2de90879db566f660,21,59),(0xa15740c7ab96d8e5f45309c,22,22),(0x64b3dbff0c20325def2090,22,23),(0xb1a4f5e87af75fc8278b2d0,22,24),(0x112a7520907d419ca029470,22,31),(0xbcd587f1f5faceba1b95410,22,32),(0xee2984f7a7962024ecfcef0,22,36),(0x92cca4b6c30696d4f77a84,22,40),(0x47d5ee76c44c87dacd494ee,22,51),(0x207f70cddf2bd1fa48e95054,22,52),(0x1d4a854deb544776812c68c,23,49),(0x34c36930302501a8e08818c,24,32),(0x15ece4dfbadf7bcc763548bc,24,36),(0x2d864135a5a6d0f7db966c,24,40),(0x2a3702bef99ccc281ebd954,24,43),(0x36288c9e0fcc4f0de9b7ce0,25,49),(0xc05535ab05ef3f94085c900,25,59),(0x971dfca001e3be048ac1456,26,51),(0xc9b3a370e59892d4d545fcc,27,36),(0xaab1ac31d69b0b30562ed0e,28,51),(0x1dd4b75aab5ec75eb9531b8,29,29),(0xfee6c1b809eefd8457b360,29,40),(0xa3d211591c64446ff5b68e0,29,50),(0x485731f4668a8d292a4bf7c,29,55),(0xb19574f9613a5095a5d26b8,31,45),(0x88266730375536f8fd29644,32,32),(0x5f5b15ad7e7cba79552cb80,32,36),(0x83495f73110e97aca06510,32,40),(0xc1b201c0b314a896041c584,32,49),(0xd546bcabbf925515745ed48,32,58),(0xb397dbf596c97741350e1c6,32,59),(0xb9d2b948a24d15be7b1482,33,40),(0x3894c376c2584186e2eb0b0,36,38),(0x7f7d4226d5489e5466d70c8,36,53),(0x23096f4a4b4213d0d25d3d,38,40),(0x1372a8aaad2fd155cf3c68e,38,51),(0x53d95d627431868359c89,40,40),(0x6f3fc69d1a92bbeb8eedc6,40,53),(0x17c1f89f8ecef9ecacae21,40,54),(0x4369e1d173fa34f989b254e,40,55),(0x3995d642a31000e6196bad,42,59),(0x841609c0bf40ab4f9793f9d,43,43),(0x86221d18f3418f66c47e0d6,49,54),(0x192272651329b3842c079a5f,49,55),(0xf208a6a99b28dabb3275fa3,49,56),(0x232ebd23e1d0b4da01a2691f,49,59),(0x38021c04a59fd7d5a0e7097b,51,54),(0xda0cfc6b1deafb27282a010,51,59),(0x1672f18601aeddc4b966081b,52,53),(0x31a3dcf46c2ceafb7ec19ae,54,54),(0x316d75d6aaa630d99858feab,55,57),(0x357739c9943d58b02322e9f,56,56),(0x14a36616c747495df921b73e,57,57)]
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
theorem conclusion : AffineWireTree.Solves t5815 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5815

namespace W113Vega13.C00.N5816
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5816
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5816.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xa37647b3c4256,0x1010111200,[.raw 2 0x3f7757f 10 0x136020139020c020006]⟩,⟨2,0x6aae3757052a18,0x1001010111200,[.raw 2 0x1f7757f 10 0x136020c040139020004]⟩,⟨2,0x9429f3c0071012,0x1010200110,[.raw 2 0x3f77fd7 16 0x13002013b0138012b020c020a02000c]⟩,⟨2,0x340c7a65e6c28e,0x1001010200110,[.raw 2 0x1f77fd7 16 0x130020c04013b0138012b020a02000a]⟩,⟨2,0x62bc21e79c5068,0x1001010200111,[.raw 2 0x1f77fd5 16 0x1370222020c06013b0138012b020a08]⟩,⟨2,0x2b0a06c004df94,0x1011010200111,[.raw 2 0x1d77fd5 16 0x1370222020c020a08013b0138012b06]⟩,⟨2,0xb7edc0717f09b2,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201360224020c06]⟩,⟨2,0xafa5914b7fb398,0x200100111100,[.raw 2 0x3fdf55f 30 0x12b0202f73b029333042a0b286e1d2814281202840e500d04a60c08e515]⟩,⟨2,0x59bccbfcf2efd6,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020c06012c02]⟩,⟨2,0x426663dd6c070f,0x110101010121,[.raw 2 0x35ddddd 12 0x13902040200060133020304]⟩,⟨2,0x390c6d508eaa45,0x110101000120,[.raw 2 0x35ddfdf 12 0x139020131020c0204020308]⟩,⟨2,0xdbb2aca884dd3,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013302]⟩,⟨2,0x2b4e328100a56e,0x110101000210,[.raw 2 0x35ddff7 10 0x139020136020c020006]⟩,⟨2,0x5906e2b4df167,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,0x2eda0c8b6f46e,0x112010001111,[.raw 2 0x35f7f55 8 0x135020304013802]⟩,⟨2,0x1abf733e9b478,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380203040134020a04]⟩,⟨2,0x3876cee7865e30,0x110101000211,[.raw 2 0x35ddff5 10 0x1390200040136020c04]⟩,⟨2,0xb625830a7f0ca,0x211010000111,[.raw 2 0x3d77fd5 12 0x13502013b0138012b020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5816.length) := [(0x54774598cafb58,0,40),(0x2892beb06ec4728,3,13),(0x5c8cc49e609248,3,17),(0x2a5d14eb4d49a8c,3,18),(0x8175fb0f2ccb6c8,3,50),(0x555531937188410,3,54),(0x2e2e6638882aebc,10,24),(0x7284aca76e3750,10,32),(0x263f2ba44f8b30,10,40),(0x3812feaae39fdf8,12,13),(0x10061794bd65db8,12,19),(0x89dbe41937dc60,12,22),(0x1d49563cbeeb110,12,29),(0x561cecd26fbef18,12,51),(0x7fa105e4acc37fa,12,53),(0x87c667ea9c8b54,13,29),(0x9c87b28b50e008,14,36),(0x7b7eb0e2c07e2,14,40),(0x17b03d0ea41e82c,14,51),(0x19604e2ef967e04,14,58),(0x217141d5d1d8d1c,14,59),(0x5cb1e660778c38,15,22),(0x1119ddd5dfe4652,17,51),(0x15eb96888428ad8,22,22),(0x236fd18fcfefe0,22,26),(0x2f788b28951ad0,22,32),(0xca9c46559b12c,22,33),(0x365ecea8ff0e770,22,36),(0xd8de8cafbc1530,22,50),(0x1c0b67d05e20a54,22,52),(0xd3adc033c052cc,22,54),(0x2c1763623bbbc9e,22,58),(0x7110d915585638,24,24),(0x4ee663e0aa01990,24,36),(0x1eec58c9d035a4,24,59),(0x28e3ee3d380028,26,29),(0xb98d2e8546050,26,43),(0x16128c6bcb1402,28,40),(0xbfbe8e382191da,28,58),(0x28de4672f8f98e,29,50),(0x25ce607a3717a9c,29,51),(0x11e2577129f4c5a,29,54),(0x2550339ff7bf9b0,29,55),(0xd33d7d07aa4110,32,36),(0x190b2bad1aa6c4,32,40),(0x23ae2e3cd7043a8,32,57),(0x166a35a14ef4ce0,33,43),(0x30906f9d33dd8,33,51),(0x317fd9becf7972,33,53),(0x580eee912cd4a4,33,54),(0x1a4ccf5e1cbd190,35,43),(0x34999ebc397a320,36,53),(0x92127ef3c9a5b46,36,57),(0xcb66f8d412743,39,58),(0x1107556e6550c8,40,45),(0x1fb1dc5c6436b5,40,55),(0x41dcc125a54c2,40,57),(0x249a59cceeef5f,43,43),(0x33b18de181eef4f,43,54),(0x212b3b077a82a29,45,55),(0xb6b0324606bffa,45,59),(0x59abdd7d7c9ad8,49,55),(0x9fca8204ac00dfa,51,54),(0x275902c2b57554e,51,55),(0x66b1b0f86e6056,51,56),(0x22b13b409aa467,52,53),(0x1ee27093de44e38,53,59),(0x46ba6eb6e38bbf,55,58),(0xf53d15f3bb2b19,55,59),(0x68da69766b0e1d,57,57),(0x28c9f8d706253fa,58,58),(0x95b80ef25fcf13,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t5816 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5816

namespace W113Vega13.C00.N5819
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5819
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5819.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,53677,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1a60b,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1b496,0x1001020111100,[.raw 2 0x1f7f55f 10 0x136020c04012c022404]⟩,⟨2,75054,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13902012c02]⟩,⟨2,22648,0x1001100111200,[.raw 2 0x1f5f57f 8 0x139020134020a04]⟩,⟨2,35087,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013302]⟩,⟨2,57589,0x110101211101,[.raw 2 0x35ddd5d 17 0x192b01280a2102200a150a001e0d013302]⟩,⟨2,95505,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020c06012c02]⟩,⟨2,5749,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020134020a04]⟩,⟨2,97510,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x24806,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,41279,0x1010200110,[.raw 2 0x3f77fd7 31 0x130020a380f370a2d0228322446230c210420041d021502125a0c3c004b1b]⟩,⟨2,92760,0x1010200111,[.raw 2 0x3f77fd5 10 0x1300200040137020604]⟩,⟨2,21291,0x11010200111,[.raw 2 0x3d77fd5 14 0x130020a02000601380137013406]⟩,⟨2,12052,0x112010000111,[.raw 2 0x35f7fd5 6 0x13502013802]⟩,⟨2,20482,0x110012000111,[.raw 2 0x35f7fd5 8 0x134020a04013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5819.length) := [(3739,0,0),(7298,0,1),(6326,0,2),(6773,0,3),(7567,0,4),(6777,0,5),(7599,0,6),(7777,0,7),(7678,0,8),(7967,0,9),(7618,0,10),(7339,0,11),(7029,0,12),(0x40dc7,0,24),(0x5e768,0,36),(11162,0,40),(28392,0,51),(0x2c1422,0,55),(3518,1,1),(8065,1,2),(7502,1,3),(6832,1,4),(8278,1,5),(7399,1,6),(7068,1,7),(6739,1,8),(6710,1,9),(7132,1,10),(7427,1,11),(8264,1,12),(4232,2,2),(7213,2,3),(6546,2,4),(8341,2,5),(6703,2,6),(6175,2,7),(6616,2,8),(6948,2,9),(6085,2,10),(7747,2,11),(7525,2,12),(0x1751c7,2,49),(3432,3,3),(7037,3,4),(7404,3,5),(7746,3,6),(6540,3,7),(7433,3,8),(7763,3,9),(0x47fe36,3,10),(7872,3,11),(6796,3,12),(0xa3758,3,54),(0x21f135,3,57),(3910,4,4),(6705,4,5),(7936,4,6),(7633,4,7),(8285,4,8),(8297,4,9),(7238,4,10),(7000,4,11),(6789,4,12),(0x32872,4,55),(3758,5,5),(5880,5,6),(7820,5,7),(7439,5,8),(7125,5,9),(7820,5,10),(6484,5,11),(7444,5,12),(3963,6,6),(7422,6,7),(7915,6,8),(7830,6,9),(7791,6,10),(7792,6,11),(6238,6,12),(3881,7,7),(6912,7,8),(7382,7,9),(7384,7,10),(7348,7,11),(7998,7,12),(3734,8,8),(7454,8,9),(6828,8,10),(7685,8,11),(6876,8,12),(3643,9,9),(7339,9,10),(7346,9,11),(7366,9,12),(3666,10,10),(7961,10,11),(7492,10,12),(0xe347a,10,36),(0xe65db,10,45),(0x3fddc,10,47),(0x777fe,10,49),(0x58130,10,52),(3836,11,11),(6718,11,12),(4388,12,12),(0x4b5d3,12,55),(0x18e76,13,55),(25475,18,55),(2481,22,22),(37159,22,24),(0x45ebd,22,36),(7924,22,52),(0x3a368,22,53),(72099,22,54),(11742,29,40),(0x6742a,29,49),(0x3e67d,29,56),(0xc4d41,32,36),(1694,32,40),(0x37ba7,32,45),(91820,32,49),(0x5aaad,32,55),(0x7a3a7,32,57),(2733,33,40),(0x1d34e,33,49),(0x1cb58,33,55),(20239,35,57),(0x123be4,36,36),(54656,36,40),(0x500e7c,36,45),(0x54a2a,36,49),(0x741c8,36,53),(0x223aad,36,54),(0x2b4f24,36,57),(21368,40,50),(12395,40,55),(0x69e3b,43,56),(0x2da36,45,45),(0x11fb37,45,53),(0x2b06b,45,54),(0x40e34,45,57),(0x21a43,48,49),(0x50d28,49,50),(0xdaaf6,49,52),(0xcbfee,49,54),(0x8cbff,50,51),(0x1cc99,50,55),(37278,51,52),(26649,51,54),(0x172eb2,51,57),(0x7dd57,52,55),(0x20756,52,57),(0x16b8f7,54,55),(0x5a320,54,56),(0x9a599,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(566,![3,28,-19,12,40,-15,-24,-11,-26,-9,-17,17,14]),(74,![5,-22,-20,-20,0,40,20,-19,-18,-8,-23,17,7]),(338,![21,-24,-40,-7,37,-16,15,16,23,24,1,-12,-14]),(0x19143,![4,1,0,-1,-1,2,-3,2,1,-2,-2,-2,0]),(56,![26,-29,19,40,19,7,12,4,-4,-30,20,-1,15]),(0x2359a,![0,0,3,2,-4,-1,-1,2,0,-1,1,2,0]),(1043,![1,-21,-4,-15,-18,40,6,-1,2,-10,9,-1,-27]),(869,![21,-7,-40,-11,-3,-16,21,24,-9,-1,35,17,10]),(33484,![0,1,0,-2,-1,2,-3,2,-1,0,0,-2,4]),(1195,![0,10,-4,-20,-7,25,-32,21,-14,-5,3,-23,40])]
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
theorem conclusion : AffineWireTree.Solves t5819 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5819

namespace W113Vega13.C00.N5821
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5821
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5821.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,95537,0x200100111100,[.raw 2 0x3fdf55f 30 0x12b02193928330a2f192d0228061f0a1d0a1606121a0e100d460c018c19]⟩,⟨2,74812,0x1001010200110,[.raw 2 0x1f77fd7 27 0x130020c040f3914370a3106210a20041c0617021502121e002d15]⟩,⟨2,20899,0x1001010100120,[.raw 2 0x1f777df 21 0x130020c040539053705330621021d02170a030f0f]⟩,⟨2,44392,0x110101011021,[.raw 2 0x35ddd7d 21 0x539053705330621021d02170a030f0f0130020c04]⟩,⟨2,35050,0x1011010200110,[.raw 2 0x1d77fd7 16 0x133020a02020601390138012b020008]⟩,⟨2,0x19f44,0x1011010200111,[.raw 2 0x1d77fd5 16 0x130020c020a02000801390138012b06]⟩,⟨2,2738,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013302]⟩,⟨2,99184,0x1001020111100,[.raw 2 0x1f7f55f 26 0x136020c040196394b330229032802ac24321f1e1d1e1b02de11]⟩,⟨2,32102,0x110101211101,[.raw 2 0x35ddd5d 17 0x12a01280a2118200a1a46003c0d013302]⟩,⟨2,13792,0x100100211100,[.raw 2 0x37dfd5f 32 0x12b0203a939039038193732330d2902283224141d0a1901a01601be1506eb17]⟩,⟨2,68568,0x1211011000011,[.raw 2 0x1d75ff5 30 0x193928330a2f192d0228061f0a1d0a1606121a0e100d460c018c19012b02]⟩,⟨2,98137,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d0201330204020006]⟩,⟨2,0x1a155,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020c06012c02]⟩,⟨2,59607,0x1001120111000,[.raw 2 0x1f5f57f 21 0x53905370533021d061802170a030f0f0139020204]⟩,⟨2,10746,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,61743,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020139020204]⟩,⟨2,10871,0x1211010000111,[.raw 2 0x1d77fd5 12 0x135020c0401390138012b06]⟩,⟨2,58678,0x110021000111,[.raw 2 0x35fdfd5 21 0x139020204053905370533021d061802170a030f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5821.length) := [(17073,0,0),(32099,0,1),(32891,0,2),(33008,0,3),(32851,0,4),(32804,0,5),(32426,0,6),(32528,0,7),(32671,0,8),(32205,0,9),(32578,0,10),(32750,0,11),(33329,0,12),(0x296491,0,36),(50986,0,50),(0x230c14,0,51),(0xb8b55,0,53),(0x151a42,0,55),(0x1ef6aa,0,57),(16676,1,1),(32434,1,2),(31665,1,3),(32034,1,4),(33155,1,5),(32493,1,6),(31965,1,7),(31917,1,8),(32943,1,9),(31809,1,10),(32869,1,11),(32636,1,12),(16442,2,2),(32981,2,3),(32888,2,4),(32814,2,5),(32275,2,6),(32260,2,7),(32564,2,8),(32423,2,9),(32337,2,10),(32631,2,11),(32984,2,12),(0x30ed05,2,51),(16652,3,3),(32879,3,4),(32758,3,5),(32668,3,6),(32480,3,7),(33193,3,8),(32223,3,9),(32898,3,10),(32598,3,11),(0x2252ca,3,12),(0x1b39a,3,29),(29251,3,33),(16344,4,4),(33010,4,5),(32663,4,6),(32042,4,7),(32945,4,8),(32462,4,9),(32547,4,10),(32837,4,11),(32767,4,12),(16288,5,5),(32182,5,6),(31924,5,7),(32410,5,8),(32441,5,9),(32202,5,10),(32738,5,11),(32782,5,12),(16349,6,6),(33118,6,7),(32678,6,8),(32638,6,9),(32956,6,10),(32388,6,11),(32341,6,12),(17088,7,7),(32829,7,8),(32612,7,9),(33530,7,10),(31990,7,11),(32134,7,12),(16545,8,8),(32407,8,9),(33017,8,10),(32470,8,11),(32532,8,12),(16364,9,9),(32537,9,10),(32552,9,11),(32339,9,12),(16652,10,10),(32260,10,11),(32351,10,12),(0x7031f,10,58),(16424,11,11),(32731,11,12),(0x7e1bdc,12,12),(0x415fc,12,13),(0xd650d,12,29),(0xd5ac8,12,33),(0x2238d5,12,50),(0x3b381d,12,51),(41836,12,53),(0x315f0d,12,54),(0x10c043,12,55),(24846,14,22),(68100,14,45),(67152,14,55),(4514,22,29),(0x56c4f,22,36),(66583,22,50),(0x43b88,22,53),(0x1b104,22,58),(83553,24,33),(7270,24,35),(0x9a618,24,36),(3907,24,43),(0x726d5,24,49),(30137,24,51),(0x43224,24,55),(0x4cc70,24,56),(30469,29,29),(2883,29,40),(7219,29,45),(0x246e2,29,51),(0x739ed,32,36),(10781,33,40),(0x7c84b,33,58),(0x520f0,35,58),(0x1e556,36,36),(0x72fec,36,43),(0x235164,36,45),(0x1dc837,36,58),(9026,40,55),(0x5cf54,43,43),(0x2e822,43,56),(0xa92a8,45,57),(51546,48,49),(0xf5de0,49,50),(0x50f51,49,51),(0x45707,49,58),(11632,50,55),(22233,50,58),(0x55216,51,54),(0x58add,51,58),(0x6b4e7,53,56),(0xcae4a,53,57),(0x10824c,54,55),(0x62326,54,58),(0x8ddd5,55,56),(0x86ac5,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(798,![1,32,-14,23,40,-34,-26,12,-10,-3,0,-12,2]),(792,![1,28,7,-11,4,16,-13,-40,-15,2,-28,15,9]),(0x4baed,![1,-2,-4,-1,3,1,2,-1,0,2,-2,-1,0]),(61530,![0,0,0,0,0,4,-2,0,0,-1,1,-4,-1]),(0x1cebd,![4,1,-1,-2,-2,0,0,2,-2,0,0,0,1]),(637,![40,12,-7,-20,-16,-3,-1,21,-19,-1,-2,-1,13]),(1442,![40,-25,20,30,19,10,-8,-13,14,-16,1,5,23])]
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
theorem conclusion : AffineWireTree.Solves t5821 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5821

namespace W113Vega13.C00.N5822
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5822
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5822.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x4a00a339146dfc,0x1001010100120,[.raw 2 0x1f777df 21 0x130020c040539053705330621021d02170a030f0f]⟩,⟨2,0x4c64fefa626f4f6,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b027d3a3233322d07280327321d3216460e320d01fa0c03a915]⟩,⟨2,0x49c67d7a9a4ecc4,0x1001020111100,[.raw 2 0x1f7f55f 26 0x136020c040196394b330229032802ac24321f1e1d1e1b02de11]⟩,⟨2,0x390fa823f2f5242,0x1011010200110,[.raw 2 0x1d77fd7 29 0x133020a0202060a3a053805370531052b022104200217021214001415]⟩,⟨2,0x10d691936b233cc,0x1001010200111,[.raw 2 0x1f77fd5 31 0x130020c0200060f3a0f381e370f3219310a2d012806211620021e021c4b17]⟩,⟨2,0x3ed71837c9629c6,0x1011010200111,[.raw 2 0x1d77fd5 42 0x133020a020202000802e83a02e338019b3732363731052d01c82b022814215420121e141d021804b01b]⟩,⟨2,0x2b5600d3fd13942,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201360224020c06]⟩,⟨2,0x78f54a91f0072a,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013302]⟩,⟨2,0x393babecb64c6e0,0x110101011021,[.raw 2 0x35ddd7d 21 0x539053705330621021d02170a030f0f0130020c04]⟩,⟨2,0x131ecdf8c6c1cf6,0x110101011120,[.raw 2 0x35ddd5f 17 0x1e32052d1e2b012716213c0b0133020004]⟩,⟨2,0x260bec0e6b7f652,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020c06012c02]⟩,⟨2,0x1a84e16225dc112,0x1001120111000,[.raw 2 0x1f5f57f 32 0x143a373728331432143101280a24061f101d38180e175a0301a0190139020204]⟩,⟨2,0x2f68a01fcdd751c,0x110021000111,[.raw 2 0x35fdfd5 32 0x139020204143a373728331432143101280a24061f101d38180e175a0301a019]⟩,⟨2,0x21333bc5f9c252,0x201100111100,[.raw 2 0x3f5f55f 12 0x1380135012b060139020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5822.length) := [(0x105e389dc0b8522c,0,0),(0x22e93e5f497c6d8c,0,33),(0x2fbee128080d43a,0,40),(0x2cb2df47e6b938d0,0,50),(0x17fb6abaf2353b8c,2,22),(0x1a9c7cbb6d565ca0,2,36),(0x5f28fde31954739c,2,51),(0x8616fa7c842d044,3,24),(0xca6d68616c63e98,3,29),(0x58572af04cea8,3,40),(0xdf11881073d3a48,3,55),(0x15ea28e70a3a04c,10,31),(0x827be1403ad97b3c,10,36),(0xbd358712e0018c,10,40),(0x16335f59d688ba34,10,45),(0x79a00a19b99fe7cc,12,12),(0x891c4fc220c3f28,12,17),(0x13055dc433c27820,12,18),(0x58d0dbeff99dca8,12,19),(0xb5e5992339d200,12,22),(0x1cc8eab96c269120,12,26),(0x25ff648e4a4fbcdc,12,29),(0x39350e7f41fa838,12,33),(0x2a4db80b8ac4375c,12,35),(0xcc3203b0254d3e6,12,51),(0xffe0fcdccb15352,12,56),(0x1570f7c9b287f704,14,45),(0x8ba6cacad7cc5a2,14,55),(0x15c8a2496b3ddbf2,14,58),(0x500957c0f452420,17,58),(0x178091f4f50fe18,18,33),(0x323c793f8dc6390,18,54),(0x8b8f988741f37ba,18,58),(0x24adf328f1ea580,22,22),(0x1218b742b9a016c,22,33),(0x22eab25a95c4fae0,22,36),(0xa9b340ea1ac68a2,22,50),(0xb97ed3d33a0b850,22,51),(0x11de3ff87a0ec2a0,22,53),(0x73dc62afe484380,24,29),(0xf512f078b203f0,24,33),(0x2617a85353222388,24,36),(0x77dfc50eafde01e,24,45),(0xe0b26bcc5c3430,24,49),(0x316de0af8a606da,24,50),(0xcb5fa8cbc489cec,24,55),(0xc3e25c1ea2f3ff2,24,56),(0x46ca3f033863c,24,57),(0xb9a0a636c15875c,24,58),(0x4d3183090fbc038,28,58),(0x4920502718e1018,29,29),(0x1fd1615a01e336,29,40),(0x4e17a81b7d8a6d2,29,49),(0x64d710f14abf95e,29,51),(0x5dfbf27576ace8,29,55),(0x114e7b522c0dd924,29,56),(0xaddc69753c5bf04,29,58),(0x159698ff56331b8,32,36),(0x95e9d40887bae80,32,45),(0xa5f9d0ba73c4510,33,45),(0x25a3e00c4067b06,33,53),(0x12a0129afc717936,33,55),(0x50f1c6fef0558cca,36,45),(0x7ea5fa37aa54dc,40,55),(0xed6d62cb787fa88,43,43),(0x2010b509aee78e5,43,51),(0x4e17e449d72164f,43,56),(0x4f0044d019d5129,45,50),(0xc3a2a3b4ec57804,45,57),(0x4aeb0e479d4db29,53,57),(0x16c5e930f9a41c36,54,55),(0x23c3002c18e8badb,54,56),(0x10c1af0231f883c9,55,56),(0x4481e73b8c4d38a,56,56),(0x928fa182b16fc5a,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x385be50dfe35838,![0,2,-2,3,4,-4,-2,2,-1,0,0,-1,0]),(0x9e97e284fa4e0,![2,-40,19,39,20,36,-33,9,23,-13,-37,-20,0])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5822 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5822

namespace W113Vega13.C00.N5824
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5824
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5824.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1dcb7,0x110101001120,[.raw 2 0x35ddf5f 21 0x12d02053805370531021d021a041902180a0c0f11]⟩,⟨2,42007,0x1010111200,[.raw 2 0x3f7757f 8 0x136020139022404]⟩,⟨2,59000,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b021439053814330532052f01280221061f040d0a0c2815]⟩,⟨2,0x1c50a,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013302]⟩,⟨2,44379,0x110101211101,[.raw 2 0x35ddd5d 17 0x192b01280a2102200a150a001e0d013302]⟩,⟨2,7664,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,64109,0x1010200111,[.raw 2 0x3f77fd5 10 0x1300200040137020604]⟩,⟨2,53502,0x1010200110,[.raw 2 0x3f77fd7 10 0x1300201370206020006]⟩,⟨2,0x281a0,0x1001020111100,[.raw 2 0x1f7f55f 29 0x136020c040a380a340a33053205310a2d01282824041f061d02152317]⟩,⟨2,27703,0x100101211100,[.raw 2 0x37ddd5f 23 0x534052e0a2b0221042002170211140f0131020c020a06]⟩,⟨2,11676,0x1001010200011,[.raw 2 0x1f77ff5 24 0x131020c04012a012901280127012614214620141a01af11]⟩,⟨2,49265,0x1111001000211,[.raw 2 0x157dff5 8 0x139020136022404]⟩,⟨2,20443,0x1011010200011,[.raw 2 0x1d77ff5 23 0x131020c020a060534052e0a2b0221042002170211140f]⟩,⟨2,28517,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020c06012c02]⟩,⟨2,37815,0x210010000111,[.raw 2 0x3df7fd5 22 0x1380219337d32192d7d2b0128042764120a11029311]⟩,⟨2,0x1c350,0x1210010000111,[.raw 2 0x1df7fd5 42 0x138020c0404bf36058a337d3202c52f058a2d02f72b0d28022702842001e61d1e18641702e8120bc31b]⟩,⟨2,36111,0x110020000111,[.raw 2 0x35fffd5 20 0x1380219337d32192d7d2b042701266e1702930f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5824.length) := [(13746,0,0),(27346,0,1),(27291,0,2),(27223,0,3),(27478,0,4),(27393,0,5),(27408,0,6),(27239,0,7),(27175,0,8),(27389,0,9),(27311,0,10),(27533,0,11),(27297,0,12),(62879,0,40),(0x26ccea,0,45),(0x37a02,0,51),(0x3a314f,0,55),(0x21ada,0,56),(13928,1,1),(27451,1,2),(27561,1,3),(27786,1,4),(27073,1,5),(27118,1,6),(27139,1,7),(27255,1,8),(27121,1,9),(27217,1,10),(27365,1,11),(27489,1,12),(13724,2,2),(27467,2,3),(27273,2,4),(27246,2,5),(27358,2,6),(27489,2,7),(27663,2,8),(27259,2,9),(27504,2,10),(27244,2,11),(27441,2,12),(13805,3,3),(27483,3,4),(27297,3,5),(27100,3,6),(27436,3,7),(27359,3,8),(27251,3,9),(27242,3,10),(27184,3,11),(27602,3,12),(0x627c0,3,24),(0x8f00d,3,29),(0x20467,3,55),(0x9c17d,3,56),(14010,4,4),(27251,4,5),(27074,4,6),(26934,4,7),(26884,4,8),(27212,4,9),(27045,4,10),(27535,4,11),(27426,4,12),(13775,5,5),(27558,5,6),(27383,5,7),(27421,5,8),(27543,5,9),(27432,5,10),(27438,5,11),(27217,5,12),(13847,6,6),(27322,6,7),(27410,6,8),(27644,6,9),(0xe6141,6,10),(27463,6,11),(26964,6,12),(0x1b1ef,6,29),(13963,7,7),(27703,7,8),(27273,7,9),(27568,7,10),(27094,7,11),(27762,7,12),(13841,8,8),(27387,8,9),(27501,8,10),(27101,8,11),(27367,8,12),(13795,9,9),(27425,9,10),(27485,9,11),(27059,9,12),(13723,10,10),(27294,10,11),(27378,10,12),(0x196a4,10,40),(0x13b326,10,45),(86681,10,47),(0x3a6dd,10,50),(0x290c3,10,52),(13805,11,11),(27108,11,12),(14021,12,12),(0x2be84,12,24),(0x9dc7f,12,57),(0x21314,18,56),(0x45de1,21,49),(60220,21,51),(0x9d0bb,22,56),(0x1ec52,24,32),(15759,24,33),(33289,24,35),(0x362ed,24,36),(0x8e7bc,24,45),(0x75e4c,24,51),(13218,24,52),(0x30a4d,24,55),(0x795a1,24,56),(43636,28,29),(31278,29,29),(1220,29,40),(0x1a74c,29,47),(43189,29,49),(65624,29,57),(0x8a3b9,32,36),(0x8a1f0,32,45),(0x61025,32,51),(0x3a857,32,55),(15265,33,40),(92947,33,55),(68186,36,40),(0x5e2b8,36,43),(0x29ba14,36,45),(0x19311,36,49),(0x1dc639,36,51),(62167,36,52),(0x4e48c,36,56),(0x185917,36,57),(37075,40,45),(960,40,56),(15387,40,57),(14757,43,55),(0xe4ea9,45,45),(0x7cb1b,45,55),(0x23f859,45,56),(0x1439a9,45,57),(0x192ef,47,57),(0x36fa3,49,49),(0xa095f,49,50),(0x93ccd,49,56),(0x2ca81,50,57),(0x3e4c8,51,56),(0x19a971,51,57),(0xdaba7,52,56),(40884,52,57),(0x1bd862,54,55),(0x53cea,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1126,![4,27,-7,13,40,-11,-23,-19,-25,-13,-18,5,15]),(16088,![2,0,-2,3,2,-4,2,3,0,1,0,-1,-2]),(1670,![15,-14,-20,-17,16,13,25,-35,-17,21,-4,29,-40]),(1917,![40,-12,-11,-31,0,-10,1,19,-17,-18,22,20,29])]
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
theorem conclusion : AffineWireTree.Solves t5824 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5824

namespace W113Vega13.C00.N5826
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5826
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5826.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x16d37c84ddb26285844,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13a02012b02]⟩,⟨2,0x17078d376351d4534d4,0x1010200111,[.raw 2 0x3f77fd5 10 0x1300200040137020604]⟩,⟨2,0xea3bb088ea9ab00128,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013302]⟩,⟨2,0xced12b9b7bd3aecbc8,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b020a3a0a380a330f2f0f2d01280a23041d0216020e040d320c2d19]⟩,⟨2,0xa814d264bb919a1444,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x64ce0a5e1b9dbe1796,0x1010200110,[.raw 2 0x3f77fd7 10 0x1300201370206020006]⟩,⟨2,0xf69b6f5cdec45ffcae,0x110101001120,[.raw 2 0x35ddf5f 21 0x12d02053805370533021d021a041902180a000f11]⟩,⟨2,0x11caefacb272626c9a8,0x1001020111100,[.raw 2 0x1f7f55f 31 0x136020c04053a23380a34053305320a31192e0f2d02285a240a1f0e1d5019]⟩,⟨2,0x846683ee08204c3f32,0x1001120111000,[.raw 2 0x1f5f57f 51 0x1939283741330128081f121d34181017080d0a0c5a0301af171e3a283828340a3205310f2d012814241e2302210820021d5519]⟩,⟨2,0x8d987a7cb16ca9220e,0x1110021000111,[.raw 2 0x15fdfd5 33 0x13a01370134062d3914360f330a310a2f142d01280e1d041c141804160a035519]⟩,⟨2,0x77e9a877b866c95374,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110133020004]⟩,⟨2,0xafd04ad144c7ce5e2e,0x1001010101020,[.raw 2 0x1f7777f 23 0x13302030405380a2402210220041d02190a0c14020f11]⟩,⟨2,0xd07c292d41a24fbe6c,0x110101211101,[.raw 2 0x35ddd5d 17 0x12a01280a2118200a1a46003c0d013302]⟩,⟨2,0xd98db757369897920a,0x111021000111,[.raw 2 0x357dfd5 27 0x5360535052f0a2c02210420041b021a0215060e23150139020c04]⟩,⟨2,0x19bd17102da107f3d6,0x1111021000111,[.raw 2 0x157dfd5 22 0x12a01290128012701261421141a460e01af11013902]⟩,⟨2,0x15c7b4f08b267024d58,0x1210010000111,[.raw 2 0x1df7fd5 31 0x138020c04193905372d3619330532192f192d01271220121d201204116e19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5826.length) := [(0x1703a06194bd13c863c,0,33),(0xb772581ca17b94c5bc,0,40),(0x2ba35c488391c0f62a4,0,45),(0x13d501121e2235e2d670,0,50),(0x50476d65ff44ca5c0de,0,55),(0xf5215c2882401b92f8,2,45),(0x3ac84b3329db37eea594,2,51),(0x88de357d79fd1b5b25a,3,22),(0x783cf3501e7ca3cab84,3,33),(0x1227e2bd6b16cc0e54c,3,40),(0x131d67db6d17e715f70e,3,58),(0x6738c80ddb59219a42c,10,18),(0x2c30757acbacd17756,10,40),(0x3991da4599ed45eda00,12,14),(0xa63a0c2846d2d7efcd0,12,24),(0x769f15565de01ec02,12,54),(0x4c7ebb23034c62228e8,14,56),(0x609555b7503bec9558,17,56),(0x20b01687fdab2500db0,18,55),(0x12e223d92ec342d546e,18,56),(0x2a199e8059eb804fe7a,20,56),(0x15148cf2f6156772148,22,24),(0x54d408a6e361fccde4,22,33),(0x7bb860fd37e3dd52d1a,22,36),(0x1c75f5d7ddb764cfcb1,22,45),(0x21e07196269ccaf7aed,22,49),(0x41d79012de5773b017f,22,51),(0x2c1f5ccffcfe48688ba,22,52),(0x286d832a6fe5ad9aa5b,22,57),(0x38917710b6fd9398d98,23,29),(0xfdaf94488d1b27d0c4,24,24),(0x10ef1c3003d5226dd20,24,33),(0x7944bddfbeffbfed3bc,24,36),(0x99cb9a71af52bcc92fe,24,45),(0x11a747731986272c51c,24,50),(0x1ab4bdf0514716924ba,24,51),(0x57ba23bd31933c8cafc,24,55),(0x37141a44e9a990aa726,24,56),(0x4356c4d3faf427e7916,24,57),(0x142c7113dc1ec2f2200,29,29),(0xcd7ecceb9c16115024,29,32),(0x7f72326c5ca8d329bc,29,33),(0x6cadb817c978374d3a6,29,45),(0x3cbf4ef15ca5a6a8482,29,46),(0x35a58a4e114f65ffcca,29,47),(0x13465dca79811a8b8bc,29,49),(0x4515d06569f688caac,29,52),(0xfcfbb821fc880365ee,29,54),(0xd11d489b3e2ac6383e,29,57),(0x2fcc3c8b29360a13cea,29,58),(0x529e2fa9e5916139236,31,56),(0x1b41a9b91f0edbff8c,32,36),(0x9db3d288254b17cd59e,32,45),(0x4103aec0e0cd73a5b60,32,55),(0x2da45d408d185af4ca,33,40),(0x41eba7539a256b85432,33,55),(0x8281cd4e6835c8251f8,33,56),(0x64ab16acde94612dc92,36,45),(0x65d369b35fe33b69d,38,56),(0x5501623e338fd2741d,40,58),(0x1176c4e5160708ef0e,42,45),(0x157be84a3409e2cdc6,42,56),(0x2b9c5221e92291c0188,43,43),(0x9a086288a7fd1679a9c,45,45),(0x5ba1c58e50674dee8a3,45,56),(0x56166e51368ed4aeeb9,45,58),(0x1ac3681afdef1047e29,51,54),(0x2a2cf4d4fdd76bf841a,51,58),(0x6c8e17ed117e670d330,54,55),(0x1a918f7ad21bedbf18f,54,57),(0xc877b2795ba761092ce,55,56),(0x7f2022e7469b08a835c,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4693e0930e50e5158,![0,40,0,7,20,-22,-26,-11,-13,7,-38,5,23]),(0x10ed6fc87cf43f63394,![0,1,2,1,-3,-2,4,-1,2,-1,0,1,4]),(0xa3f8cc327f381e26f4,![0,2,0,-1,-1,0,1,1,-2,4,1,-4,0])]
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
theorem conclusion : AffineWireTree.Solves t5826 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5826

namespace W113Vega13.C00.N5827
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5827
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5827.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x6d05a0f0b290,0x110101011120,[.raw 2 0x35ddd5f 17 0x1e32052d1e2b012716213c0b0133020004]⟩,⟨2,0x47212dcf5e5,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x477cb82d951f,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x5e821a4f7d0d,0x1011010200110,[.raw 2 0x1d77fd7 14 0x130020c020a06013a0206020006]⟩,⟨2,0x4f98edcd36cc,0x1011010200111,[.raw 2 0x1d77fd5 21 0x5380a22021d0218021604150a0c0f0f013a020604]⟩,⟨2,0xc389da9cc4,0x1001010200110,[.raw 2 0x1f77fd7 14 0x130020c04013a020a0206020008]⟩,⟨2,0x6cf9f94601f6,0x1001010200111,[.raw 2 0x1f77fd5 14 0x1330202020006013a020a020606]⟩,⟨2,0x5f1d46f2055f,0x200100111000,[.raw 2 0x3fdf57f 22 0x13a02012a01290128012701261421141a460e01af11]⟩,⟨2,0xa9207113ead,0x1200100111000,[.raw 2 0x1fdf57f 27 0x13a020c0405360535052f0a2c02210420041b021a0215060e2315]⟩,⟨2,0x14eed2bf61ab,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110133020004]⟩,⟨2,0x1fcbf977292f,0x1001010101020,[.raw 2 0x1f7777f 23 0x13302030405380a2402210220041d02190a0c14020f11]⟩,⟨2,0x8649dcf2cbdf,0x110101011021,[.raw 2 0x35ddd7d 14 0x13a0132012d0400080130020c04]⟩,⟨2,0x99fe67162555,0x1001120111000,[.raw 2 0x1f5f57f 30 0x1939283741330128081f121d34181017080d0a0c5a0301af170138020604]⟩,⟨2,0x34a1ae1da1ca,0x1211010000111,[.raw 2 0x1d77fd5 10 0x135020c04013a020604]⟩,⟨2,0xa4bcd5e06b5c,0x110021000111,[.raw 2 0x35fdfd5 30 0x1380206041939283741330128081f121d34181017080d0a0c5a0301af17]⟩,⟨2,0x3aa629b1ed9d,0x1020111100,[.raw 2 0x3f7f55f 29 0x1360205380534143305320a2d012832240421021d060e140c14001e19]⟩,⟨2,0x1cfcc1b707a3,0x1001020111100,[.raw 2 0x1f7f55f 29 0x136020c040a380a340a33053205310a2d01282824041f061d02152317]⟩,⟨2,0xa1728f46538,0x110101001120,[.raw 2 0x35ddf5f 21 0x12d02053805370533021d021a041902180a000f11]⟩,⟨2,0x38634097a662,0x1000120111100,[.raw 2 0x1fdf55f 10 0x139020c020206012c02]⟩,⟨2,0x11f2de4c3895,0x1210010000111,[.raw 2 0x1df7fd5 34 0x138020c043c3a2d392d360f322d2f2d2e232d01270421121d241c0c122a1101e11b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5827.length) := [(0x245ee2d404efe,0,33),(0x582e99ad8a84,0,40),(0x758b2b6e9471f,0,57),(0x2083013e149ff,0,58),(0x108908967de1e0,2,51),(0xe8323d4a713c,3,29),(0x95dff025f68b6,3,33),(0x3e8b640049a1,3,40),(0x8e6aec288c650,3,50),(0x70eb26194803a,3,56),(0xbf4351ecddfe,10,22),(0x21d2a92246914,10,31),(0x26a9092bfa1b4,10,36),(0x4a24c7bf75f3,10,40),(0x55fd205a31cc7,10,45),(0x9e58c3dda78d,10,57),(0x5c271c907f14,12,15),(0x3c020a016b6cc,12,17),(0x7ebf144b571aa,12,26),(0x73d973ca6069a,12,33),(0x124e4dff104c,12,38),(0x905e37bf2e,12,53),(0x6bde9244d362,14,14),(0x599af67d79d2,14,45),(0x732103ea1acc,14,47),(0xb7abfc9dadc2,14,52),(0xfc30dce06820,14,56),(0xdd1a02cbee28,14,58),(0x39d92fa675d3,17,58),(0x49addb3e3541,18,50),(0x2ccfb517e2d6,18,52),(0x18d9ff1495be,18,56),(0x1d0458c2f7ff8,18,58),(0x572c2a8b2b9e,22,22),(0x932b3e333ab2,22,24),(0x17054bba31dea,22,36),(0x3fb67f8d83d3,22,50),(0x1ff2944cb9f94,22,51),(0x219015f39da1b,22,56),(0x4b241a91ef66,23,29),(0x3f8df42cd94a,24,24),(0xa19930951bf0,24,29),(0x181dddad0c854,24,33),(0x3fc8bd0a54d6,24,36),(0x19ec76a61c3db,24,45),(0x7d83bf8aa370,24,50),(0x24e31cac18b2,24,51),(0x20ed99edc2bec,24,55),(0x47f5005acdcc,24,56),(0x3a81be8185664,24,57),(0x6086c6f9102e,29,29),(0xfb3f0247fe4a,29,33),(0x8d5311c0485,29,45),(0xd4c073a515be,29,49),(0x11d709d3f7fc9,29,50),(0xe7f67b91d0ed,29,51),(0x51e8e5c514f6,29,57),(0x710f1c4114e4,32,32),(0x2301a0b065f52,32,36),(0x1e403ce5e607a,32,45),(0x12ada601186,33,40),(0x1c8432ca2ea2f,33,56),(0x1ea5292b5c261,33,58),(0x69bea258279ac,36,45),(0x41cbb1086c9,42,45),(0x110d2a7308465,45,45),(0x512b441ff5624,45,56),(0x512b441ff5624,54,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t5827 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5827

namespace W113Vega13.C00.N5832
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5832.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1a296,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13702012b02]⟩,⟨2,0x514bd,0x1211011000011,[.raw 2 0x1d75ff5 28 0x1939323619331931192f032802270a1f0a16280e320d029317012b02]⟩,⟨2,80170,0x1210111100,[.raw 2 0x3f7755f 23 0x53505320f31052f04210620021f021c10181e13013602]⟩,⟨2,99065,0x200100111100,[.raw 2 0x3fdf55f 28 0x12b021939323619331931192f032802270a1f0a16280e320d029317]⟩,⟨2,78941,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x206ab,0x110101011120,[.raw 2 0x35ddd5f 17 0x1e32052d1e2b012716213c0b0133020004]⟩,⟨2,0x1a97e,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d0201330204020006]⟩,⟨2,15510,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013302]⟩,⟨2,44464,0x1011010001121,[.raw 2 0x1d77f5d 31 0x13a023c3678331e323c2f372d01af2b012978240c213020181d3a1901cd19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5832.length) := [(27670,0,0),(55383,0,1),(55136,0,2),(55331,0,3),(55520,0,4),(55193,0,5),(55107,0,6),(55347,0,7),(55098,0,8),(55067,0,9),(55319,0,10),(55383,0,11),(55297,0,12),(0x2293a,0,40),(0x15330a,0,51),(0x1edfa,0,54),(27775,1,1),(54794,1,2),(55465,1,3),(55969,1,4),(55189,1,5),(54572,1,6),(55495,1,7),(54801,1,8),(54722,1,9),(55336,1,10),(55600,1,11),(55401,1,12),(27765,2,2),(55072,2,3),(54499,2,4),(55510,2,5),(55805,2,6),(55113,2,7),(55750,2,8),(55983,2,9),(55192,2,10),(54930,2,11),(55262,2,12),(0x1c68a8,2,49),(0x127bf4,2,54),(27721,3,3),(55700,3,4),(55182,3,5),(54898,3,6),(55363,3,7),(55069,3,8),(54874,3,9),(55347,3,10),(55507,3,11),(55302,3,12),(0xc5157,3,43),(28309,4,4),(55015,4,5),(54085,4,6),(55643,4,7),(54422,4,8),(54058,4,9),(55391,4,10),(55923,4,11),(55461,4,12),(4687,4,40),(0x3ad22,4,49),(27670,5,5),(55483,5,6),(55142,5,7),(55422,5,8),(55430,5,9),(55204,5,10),(55122,5,11),(55221,5,12),(28226,6,6),(54951,6,7),(56087,6,8),(56397,6,9),(55170,6,10),(54694,6,11),(55119,6,12),(0x3b3da,6,29),(27676,7,7),(55022,7,8),(54919,7,9),(55346,7,10),(55470,7,11),(55257,7,12),(0x3531b,7,49),(0x329aa,7,58),(27938,8,8),(55988,8,9),(55210,8,10),(54901,8,11),(55126,8,12),(28152,9,9),(55170,9,10),(54705,9,11),(55077,9,12),(27654,10,10),(55332,10,11),(55278,10,12),(0x3db86,10,33),(0x8bfe4b,10,36),(0x3b496,10,52),(0xf522f,10,56),(27785,11,11),(55348,11,12),(27639,12,12),(0x1732de,12,51),(0x13cdf1,12,54),(0x10a6ec,12,58),(6825,14,58),(0x4815c,15,49),(0x69bef,15,58),(0x27202,17,58),(0x5f0d3,21,49),(20010,23,24),(74167,23,29),(30137,23,58),(0x1b904,24,24),(0x85119,24,47),(0x406f6,24,50),(88516,24,52),(0xcd159,24,54),(0x1b006,24,56),(0x52c76,24,58),(0x1d1be,25,29),(0x42389,25,51),(0x2445e,25,58),(0x235aa,26,54),(97067,26,58),(0x23857,29,31),(0x22b70,29,33),(4616,29,40),(0x44ba9,29,46),(0x7fdd3,29,47),(0x2e435,29,50),(0x2825c,29,54),(0x42a8c,29,56),(0xda9d3,31,58),(0x360af,32,32),(0x40677,32,33),(0x15504a,32,36),(0x2989f,32,45),(0xc1e73,32,49),(17377,32,50),(13479,32,56),(2950,33,40),(0x364c4,33,54),(0x31d643,36,43),(0x3d0b5,36,49),(8386,36,57),(50925,40,50),(25332,40,52),(0x15c969,43,43),(0xaef9c,43,50),(0x275de,43,54),(17831,46,58),(0x5c573,47,55),(0x1b304,49,50),(0x4399f,49,52),(0x26ecd,49,53),(0x5b603,49,55),(51141,50,51),(0x28b6b,50,53),(6225,50,58),(0x918d3,51,52),(0x5dde2,51,55),(0x483b3,52,53),(0x174cc0,52,54),(0x958c5,52,58),(0x84ca8,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(767,![7,22,-21,12,40,-8,-37,11,-26,-36,4,19,5]),(0x1d654,![2,1,1,-1,2,1,1,-4,-1,0,-3,-1,3]),(32471,![0,3,1,0,-1,-3,2,1,-4,2,3,-1,1])]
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
theorem conclusion : AffineWireTree.Solves t5832 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5832

namespace W113Vega13.C00.N5833
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5833
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5833.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,56504,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13702012b02]⟩,⟨2,0x3ed45,0x1211011000011,[.raw 2 0x1d75ff5 28 0x1939323619331931192f032802270a1f0a16280e320d029317012b02]⟩,⟨2,0x2a452,0x1001010200110,[.raw 2 0x1f77fd7 18 0x1370133012b06013a0138012b020a02000a]⟩,⟨2,3681,0x200100111100,[.raw 2 0x3fdf55f 28 0x12b021939323619331931192f032802270a1f0a16280e320d029317]⟩,⟨2,0x3512d,0x1210111100,[.raw 2 0x3f7755f 23 0x53505320f31052f04210620021f021c10181e13013602]⟩,⟨2,55149,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,89840,0x1011010200111,[.raw 2 0x1d77fd5 12 0x137022204013a0138012b06]⟩,⟨2,0x23e06,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5833.length) := [(7755,0,0),(16374,0,1),(16556,0,2),(15614,0,3),(15492,0,4),(16211,0,5),(16225,0,6),(15126,0,7),(16606,0,8),(15464,0,9),(15540,0,10),(16158,0,11),(16629,0,12),(0x3e474,0,29),(0x85450,0,50),(0x213dfd,0,51),(0x23c46e,0,56),(6999,1,1),(15507,1,2),(16137,1,3),(15693,1,4),(16878,1,5),(17521,1,6),(16249,1,7),(16383,1,8),(16967,1,9),(16092,1,10),(15808,1,11),(14570,1,12),(6916,2,2),(17305,2,3),(18260,2,4),(16385,2,5),(16427,2,6),(15529,2,7),(16306,2,8),(15592,2,9),(15763,2,10),(15721,2,11),(15380,2,12),(0x3ea38,2,51),(0x953aa,2,54),(7796,3,3),(14691,3,4),(16070,3,5),(16165,3,6),(16072,3,7),(16157,3,8),(16085,3,9),(16149,3,10),(16093,3,11),(16155,3,12),(0x23c296,3,24),(0x104c51,3,53),(6477,4,4),(15969,4,5),(17009,4,6),(16637,4,7),(16097,4,8),(16881,4,9),(16195,4,10),(15923,4,11),(16700,4,12),(0x3db75,4,56),(7699,5,5),(15302,5,6),(16898,5,7),(15259,5,8),(16269,5,9),(16381,5,10),(16070,5,11),(16731,5,12),(6952,6,6),(16713,6,7),(15206,6,8),(15842,6,9),(16559,6,10),(16649,6,11),(16356,6,12),(6735,7,7),(17745,7,8),(14217,7,9),(14968,7,10),(15961,7,11),(16003,7,12),(0xace06,7,24),(7427,8,8),(17001,8,9),(16877,8,10),(16178,8,11),(16186,8,12),(7264,9,9),(15202,9,10),(16150,9,11),(16792,9,12),(7846,10,10),(15910,10,11),(16177,10,12),(0x64a89,10,33),(0xeff0e,10,43),(0x21fb0e,10,52),(7923,11,11),(16414,11,12),(6977,12,12),(0x157271,12,56),(0x44e1d,13,24),(0x2ac63,13,57),(0x8c40a,14,49),(0xb6d8d,22,36),(42058,22,43),(99791,22,45),(0x21d9f,22,54),(11399,23,24),(5462,24,24),(42934,24,29),(593,24,33),(0x6e33f,24,36),(0x40c54,24,47),(0xdc382,24,49),(0x50c5a,24,50),(0x813eb,24,51),(0x367ef,24,56),(26446,25,53),(0x252fd,26,53),(0x23eb9,26,54),(43327,29,29),(17408,29,40),(87170,29,47),(0x385ea,29,49),(0x44d1f,29,50),(0x24b4e,29,52),(0x2fc77,29,56),(45997,32,53),(8153,32,54),(88870,33,33),(0x322b6,33,54),(0x1a7474,35,49),(0xa0582,35,51),(0x59789,35,53),(0x11698e,35,56),(0x2b0c37,36,53),(0x14b31b,36,55),(0x3da6d,36,57),(10642,40,55),(33786,40,57),(0x5ce93,43,54),(0x2e38f,49,49),(0x116181,49,50),(0xabd4a,49,53),(0xf73d3,49,57),(0xe149d,49,58),(0x4f05a,50,53),(0x66520,50,54),(0x40d85,50,56),(0x14360d,50,57),(1032,51,52),(0xbcf7a,51,53),(0x19a252,51,55),(0x28f29,51,57),(0x9a930,52,53),(0xf4f38,52,57),(0x1591eb,53,56),(0x8b58a,55,56),(0x2c095,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(97,![4,37,-12,14,38,-14,-40,-3,-11,-21,0,7,20]),(925,![1,0,-2,-2,1,-1,1,-2,0,3,-4,1,2]),(2024,![14,0,-17,-17,10,-5,10,-21,0,25,-40,11,17]),(784,![24,-27,-37,20,38,2,0,24,-15,25,13,1,-40]),(48,![11,7,-2,2,-16,-22,10,40,-26,22,10,-15,37]),(2057,![20,14,2,4,4,1,-27,-13,-10,-15,-11,13,40]),(2176,![40,-32,-6,9,6,16,-5,9,3,-1,21,-2,-3]),(1283,![5,-7,-11,-40,7,-7,12,12,3,11,-3,-8,22]),(6864,![0,0,3,-1,1,-2,0,-1,4,-2,2,0,0]),(1561,![4,8,39,-13,-26,-13,-30,40,-27,25,21,11,-5])]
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
theorem conclusion : AffineWireTree.Solves t5833 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5833

namespace W113Vega13.C00.N5836
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5836
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5836.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xfa5c1bc4db51b6c6a8,0x200100111100,[.raw 2 0x3fdf55f 24 0x12b027d3632337d2f322d072803273216460e640d04a613]⟩,⟨2,0x12975f39bde126780a8,0x1211011000011,[.raw 2 0x1d75ff5 24 0x7d3632337d2f322d072803273216460e640d04a613012b02]⟩,⟨2,0x1b6191834b3d9375ce8,0x1001010200110,[.raw 2 0x1f77fd7 36 0xa3b053905341433022102200216040e1411053b05360a3101280a241423082104201911]⟩,⟨2,0x16b659f1f795ba48a0,0x1011011020011,[.raw 2 0x1d75ff5 8 0x132020004012b02]⟩,⟨2,0x102692d18fe150d4980,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,0x4019b0405f2fb6c0f8,0x110101010121,[.raw 2 0x35ddddd 25 0x53b14390f36142b1021061d0815040e060d32130133020304]⟩,⟨2,0x830cc395a73342faa0,0x1210111100,[.raw 2 0x3f7755f 15 0x531052c0221022006180a0b013602]⟩,⟨2,0x189c81af99290c3f18,0x111021000011,[.raw 2 0x357dff5 10 0x12c020139020c020306]⟩,⟨2,0x426f8665861558aee8,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13b020134020a04]⟩,⟨2,0x4edec54ded97ba8a28,0x1001200111100,[.raw 2 0x1f7f55f 8 0x13b02012c022404]⟩,⟨2,0x7bd08a1e9275c9bb20,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13b02012c02]⟩,⟨2,0x6086f5e4ebff61d618,0x1000120111100,[.raw 2 0x1fdf55f 10 0x139020c020306012c02]⟩,⟨2,0x12e69fc37762a3f1f8,0x1001010101020,[.raw 2 0x1f7777f 25 0x133020304053b14390f36142b1021061d0815040e060d3213]⟩,⟨2,0x25c100cf7669b3a748,0x1111201000011,[.raw 2 0x157dff5 34 0x1c83b323802ac36323519331931322f02280327321d141c280e02f7190139020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5836.length) := [(0x8efb7ab1d828eb1dd0,3,15),(0xe5440f5c8a4768aa30,3,24),(0x650ef402e68c9eaea20,3,53),(0x10c79f69339f6939360,13,13),(0x1cd6d063fb47f9244c8,14,49),(0x17810ac47844c2c2470,14,51),(0x57d1296d036abd80f8,14,54),(0x6e46288e79377d2880,15,22),(0x1fd4cf45228f9f53b0,15,24),(0x5d96fcfeaa52326580,15,43),(0x1a384b4b0c67c39900,15,53),(0x26d04602a565ed12bc8,15,58),(0x15a759141c4bd2b8b50,18,59),(0xa0a109ac1086aee370,19,59),(0x17093a23516e4431476,20,57),(0xf59bc2c912001f8250,22,22),(0x4203328a958c03b0f00,22,36),(0x107f9582c065c406800,22,43),(0x18016a0a73d124c15d8,22,45),(0x253608b75916f5b49a8,22,52),(0xa818ab2844c974f692,22,57),(0x2758dc578d63270a0e8,22,58),(0x909f76b7c372dd900,23,29),(0xe1b54130a2dac3630,24,24),(0x267150a7442c4b02ff8,24,45),(0x5bf98f2db0e3f18d98,24,50),(0x49f371f93409ac8510,24,51),(0xd44669e536a5ad7348,24,53),(0x2170ca38ce1e32439c8,24,56),(0x5a5c0c0751f13293a0,25,49),(0x1d09aa24cc856df8020,25,59),(0x40b32403b63f1c8fc,26,50),(0x499be533d7c066be008,26,51),(0x1b63635ee1aa8209f0,28,40),(0x88c1691b97deaaf40,29,29),(0x6d3a35f574d36a0d8,29,40),(0x10445cb3f320b7b4458,29,49),(0xcbba3770dd91062ac8,29,50),(0x4aa2dc286cab47ccc8,29,57),(0x3c4d3358217f8e558e,31,57),(0xce7f4a64cc9ca9ea40,32,32),(0xb019473678652d950,32,40),(0x488176d087737203498,32,49),(0x16f4e7733e6c8eaffd8,32,54),(0x14f6faf8c9d7fbd58c6,32,57),(0x6966c4725123dd0dbc,33,50),(0x624fd71e52f3cc3d8,33,57),(0x1a3802c3f72f4d3b510,33,58),(0x14a9d03dc340cf4bfb0,33,59),(0x641ab0223a84f7d2110,36,53),(0x296597acb5d5284658,38,56),(0x23b111d646f17f9924,40,49),(0x5b86fb2f7a7ead4c,40,53),(0x1ede6c96c22758dc40,40,55),(0x1f73313129bd364524,40,56),(0x37256b047645460acd,40,57),(0x4cbadfa7e6ddb522c,40,58),(0x3024e8bc8b6bf051b44,43,57),(0x6a365a40416292392bc,45,45),(0x36ef1bd5c8a28983930,45,54),(0x3c79a9296db2a4ae6da,45,57),(0xf7dcd08580cf32ec38,47,49),(0x28e7f968aee4ba348b2,49,50),(0x6512012eca28d55a90,49,52),(0x4eb967f0bcde461f1c0,49,55),(0x6164f0ce6bd261550bc,50,51),(0x40c4af060f7098c84ba,50,54),(0x3813a9bfbe1cbd8d980,50,56),(0x182dd3d8783f0d0b278,51,51),(0x87f24fafd79b3c53588,51,53),(0x5e59b149d2275e24df0,51,59),(0x3215f5e78d98897f1f0,52,53),(0x8e80cea62f5f15a2dc8,52,54),(0x4acc0d0b42a9cbfd5c0,53,56),(0x6277398b06338d3664,53,57),(0x29fe12a4d5363e75bc4,54,55),(0x6a9c9642e20d9e4b884,54,59),(0x3eaf1520bcd8d68c22d,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5836 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5836

namespace W113Vega13.C00.N5838
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5838
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5838.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x18dfb,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13702012b02]⟩,⟨2,0x2f683,0x111021000011,[.raw 2 0x357dff5 12 0x12c0201390138012b020c08]⟩,⟨2,49787,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013302]⟩,⟨2,79232,0x110101011120,[.raw 2 0x35ddd5f 17 0x1e32052d1e2b012716213c0b0131020c04]⟩,⟨2,0x2ef97,0x1000010101120,[.raw 2 0x1ff775f 28 0x13c01380133022b08012a01290128012701261421461d141a01af11]⟩,⟨2,24237,0x1010010200111,[.raw 2 0x1df7fd5 23 0x13c02220405380533052f052b0420021d021802120a11]⟩,⟨2,6674,0x1010010200110,[.raw 2 0x1df7fd7 33 0x13c0133012b020a080a310f2f0f2b0421021f0e1c021a06170213041206113c17]⟩,⟨2,0x211ab,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b020a3b0a3819360a350a330f2f01280127061604120e0e140d7819]⟩,⟨2,53602,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,16729,0x1010100120,[.raw 2 0x3f777df 12 0x1300201380136012b020408]⟩,⟨2,17606,0x1010101120,[.raw 2 0x3f7775f 12 0x1380130012b060136020404]⟩,⟨2,7588,0x111101010021,[.raw 2 0x355ddfd 28 0x12a01290128012701261421461d141a01af11013c01380133022b08]⟩,⟨2,0x1d6a1,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5838.length) := [(3511,0,0),(7494,0,1),(7397,0,2),(8250,0,3),(8154,0,4),(8736,0,5),(7696,0,6),(8788,0,7),(7681,0,8),(8535,0,9),(8216,0,10),(6947,0,11),(8493,0,12),(0x14b911,0,51),(4023,1,1),(7444,1,2),(8223,1,3),(8608,1,4),(8285,1,5),(7432,1,6),(8523,1,7),(7503,1,8),(8067,1,9),(7958,1,10),(7493,1,11),(8646,1,12),(3657,2,2),(7196,2,3),(7701,2,4),(8035,2,5),(9161,2,6),(7906,2,7),(8268,2,8),(8635,2,9),(8711,2,10),(7948,2,11),(7072,2,12),(3649,3,3),(9171,3,4),(7061,3,5),(9315,3,6),(7284,3,7),(7930,3,8),(8022,3,9),(0x96b6aa,3,10),(8610,3,11),(7258,3,12),(0x82f67,3,22),(0x57604c,3,43),(4233,4,4),(7717,4,5),(6198,4,6),(9111,4,7),(7665,4,8),(6764,4,9),(8457,4,10),(7985,4,11),(8322,4,12),(3439,5,5),(9360,5,6),(6921,5,7),(8922,5,8),(7559,5,9),(8356,5,10),(9179,5,11),(6375,5,12),(3345,6,6),(8850,6,7),(7807,6,8),(8283,6,9),(7952,6,10),(7205,6,11),(8933,6,12),(3486,7,7),(8000,7,8),(7693,7,9),(7576,7,10),(8955,7,11),(7584,7,12),(2993,8,8),(8985,8,9),(7788,8,10),(9106,8,11),(8811,8,12),(3704,9,9),(8586,9,10),(8582,9,11),(6874,9,12),(3359,10,10),(7279,10,11),(9221,10,12),(0x159fd5,10,24),(0xb6d591,10,43),(0x41d4be,10,60),(2330,11,11),(9344,11,12),(2895,12,12),(0x14d767,12,49),(0x86f22,12,56),(0x2053c,14,49),(19089,14,56),(19620,17,56),(13881,18,29),(21354,22,24),(9826,22,40),(41505,22,43),(0x24493,22,49),(0x43b95,22,51),(0x383c8,22,57),(0x7a6e7,22,59),(0x93c05,22,60),(0x236a8,24,24),(64366,24,29),(0x58259,24,33),(0x7759c,24,43),(0x2e262,24,51),(86947,24,54),(0x41b2c,28,60),(0x22763,29,29),(13839,29,40),(65224,29,47),(59159,29,51),(25976,29,54),(0x31cca,29,56),(0x5afbb,29,60),(2592,32,40),(0x7e200,32,49),(18978,32,53),(0x8d1b0,32,54),(0x1cf86,33,54),(0x10f9da,34,60),(0x149b11,36,43),(9897,38,49),(5849,40,58),(29561,40,60),(0x1f978b,43,43),(0x1546d8,43,54),(0xdf8cc,43,60),(0x463b2,45,45),(0x2e268,45,53),(0x32aba,45,56),(0x2c81d,45,59),(0x102b80,45,60),(0x55485,47,53),(56724,49,60),(0x10bfb4,50,54),(0x18bd9,51,53),(74316,51,58),(0x2e35e,51,60),(53276,52,54),(0x126a5b,53,54),(75887,53,59),(0x5ae4e,53,60),(0xedfe1,54,58),(0x87463,54,60),(0x1a346,55,56),(0xfb3c6,56,58),(0x7a27e,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(559,![3,19,-22,7,40,-17,-21,11,-10,-20,-3,1,9]),(435,![3,-2,6,-13,15,8,11,-19,-40,21,-21,26,21]),(194,![4,5,-1,-29,30,-12,27,-24,36,10,-31,-40,7]),(1037,![33,20,17,-9,-5,-31,11,-26,13,-25,1,40,-26]),(350,![24,13,-8,0,38,-33,-14,8,-27,6,-40,39,26]),(14937,![1,-2,0,0,4,-2,-1,2,3,0,2,-2,0]),(732,![9,-22,2,-1,40,-19,-9,19,30,1,17,-25,3]),(1359,![2,9,8,-40,-2,0,-4,-16,17,5,-15,-7,7]),(8908,![2,-3,-4,-1,2,4,3,-1,-2,-1,-1,-2,3]),(2298,![5,-2,31,26,-16,23,-36,10,1,1,-23,-26,40])]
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
theorem conclusion : AffineWireTree.Solves t5838 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5838

namespace W113Vega13.C00.N5839
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5839
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5839.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x4467771,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13702012b02]⟩,⟨2,0x5a08835,0x1211011000011,[.raw 2 0x1d75ff5 32 0x323c323b3238029336323301e12f0b2809275a1601960e01c80d08fe17012b02]⟩,⟨2,0x1075abc,0x110021000111,[.raw 2 0x35fdfd5 25 0xa3b05390534022102200216040e140f013c01390138020c08]⟩,⟨2,0x1863643,0x1110201000111,[.raw 2 0x15fdfd5 14 0x1370136012b06013c0139013806]⟩,⟨2,0x36333b7,0x200100111100,[.raw 2 0x3fdf55f 32 0x12b02323c323b3238029336323301e12f0b2809275a1601960e01c80d08fe17]⟩,⟨2,0x475dcf1,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013302]⟩,⟨2,0x32b3068,0x110101011120,[.raw 2 0x35ddd5f 17 0x1e32052d1e2b012716213c0b0131020c04]⟩,⟨2,0x158acd7,0x1001010200011,[.raw 2 0x1f77ff5 24 0x131020c04012a012901280127012614214620141a01af11]⟩,⟨2,0x6dd2cdb,0x110101010121,[.raw 2 0x35ddddd 23 0x539053602210220021d021a020e0a0f01380133012b06]⟩,⟨2,0x4e1d0b2,0x1011010200011,[.raw 2 0x1d77ff5 23 0x131020c020a060534052e0a2b0221042002170211140f]⟩,⟨2,0x549078f,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0x470ce30,0x111021000011,[.raw 2 0x357dff5 12 0x12c0201390138012b020c08]⟩,⟨2,0x343f6f3,0x1010101120,[.raw 2 0x3f7775f 12 0x1380130012b060136020404]⟩,⟨2,0x157b892,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,0x8b4c8a5,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1390138012b020c08012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5839.length) := [(0x83696,0,0),(0x10701d,0,1),(0x107658,0,2),(0x107368,0,3),(0x106cc5,0,4),(0x106f54,0,5),(0x106b47,0,6),(0x10715f,0,7),(0x107089,0,8),(0x106cb7,0,9),(0xd6bbba06,0,10),(0x106f16,0,11),(0x107072,0,12),(0x6e0ecfe,0,50),(0x4d3a3292,0,51),(0x8359f,1,1),(0x106fb7,1,2),(0x106ffd,1,3),(0x107234,1,4),(0x1071a5,1,5),(0x1070ae,1,6),(0x106da2,1,7),(0x107134,1,8),(0x106c9a,1,9),(0x107081,1,10),(0x107121,1,11),(0x106ea1,1,12),(0x835cf,2,2),(0x106f38,2,3),(0x107277,2,4),(0x106e24,2,5),(0x107087,2,6),(0x106fb9,2,7),(0x106e3d,2,8),(0x1070ff,2,9),(0x10701d,2,10),(0x106edc,2,11),(0x107148,2,12),(0x2fb6aaa3,2,54),(0x83788,3,3),(0x107703,3,4),(0x106cb4,3,5),(0x106ee1,3,6),(0x106d5d,3,7),(0x107429,3,8),(0x106e95,3,9),(0x9b9a3b41,3,10),(0x106c72,3,11),(0x1071f8,3,12),(0x475df295,3,53),(0x3d9088ad,3,58),(0x83667,4,4),(0x107021,4,5),(0x106d6c,4,6),(0x10728c,4,7),(0x1071a0,4,8),(0x106f82,4,9),(0x1072cf,4,10),(0x1066c1,4,11),(0x107005,4,12),(0x8358c,5,5),(0x1070f9,5,6),(0x106f19,5,7),(0x106f09,5,8),(0x106fff,5,9),(0x106ecb,5,10),(0x1073de,5,11),(0x106d9a,5,12),(0x83696,6,6),(0x1070a2,6,7),(0x106ece,6,8),(0x10711e,6,9),(0x106c09,6,10),(0x106e29,6,11),(0x107111,6,12),(0x8366e,7,7),(0x10711e,7,8),(0x106dac,7,9),(0x106f17,7,10),(0x107233,7,11),(0x106f1b,7,12),(0x838de,8,8),(0x1070ac,8,9),(0x107057,8,10),(0x1067f5,8,11),(0x1070f7,8,12),(0x83615,9,9),(0x1070f3,9,10),(0x10749b,9,11),(0x106c17,9,12),(0x834ba,10,10),(0x106e94,10,11),(0x107410,10,12),(0x1288729d,10,22),(0x84dd291,10,32),(0xc1ac654a,10,43),(0x180b30ab,10,45),(0x5fc9e421,10,52),(0xb252c3db,10,57),(0x66647ce,10,58),(0x83818,11,11),(0x107178,11,12),(0x83628,12,12),(0x137aaf49,14,49),(0xf57e9ed,22,51),(0xa2b504c,22,54),(0xbab3ca8,22,57),(0xd7a4fa9,22,59),(0x6e4e548,24,24),(0x82d1d76,24,29),(0x150903c,24,33),(0x9c57767,24,43),(0x29a22f9,24,45),(0x62e9fa,24,54),(0x105c094c,25,60),(0xf2b15dc,26,54),(0x82e3a2e,26,60),(0x1be34ec,29,32),(0xe6ab84,29,40),(0xba54c21,29,52),(0x12e86607,29,54),(0x531f153,29,56),(0x8444a28,29,57),(0x438e48f,32,49),(0x28cb4074,32,54),(0x161197fa,32,60),(0x1032ed95,33,54),(0x12550db,33,58),(0x1adb3ab0,33,60),(0x4f8e337e,35,49),(0xabe00bdd,35,56),(0x132e03a1,35,60),(0x7fc7274,36,53),(0x280697,40,49),(0x1ac297,40,56),(0x4566c9e3,43,43),(0x18ecad5b,43,45),(0x30418b01,43,57),(0x27f1992,45,53),(0x4ce6d71,45,58),(0xeaa18c6,49,50),(0x1094d6b1,49,55),(0x2052a518,50,54),(0xf817ce9,50,56),(0x32f107b5,51,58),(0x7908d9d,52,60),(0x3112c2c7,53,54),(0x42ba1608,53,56),(0x2b7e5882,54,55),(0xce76978,54,58),(0x11736e98,55,60),(0x42952075,56,58),(0x1b64d210,56,60),(0x7a374cd,57,60),(0x14cf8d5b,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x333be0,![0,1,1,1,1,-2,-2,2,4,-2,1,-3,-2]),(0x2ecca,![29,-40,-26,37,7,26,7,32,-29,-12,37,3,-27]),(0x1be0e6,![14,0,40,8,-19,2,-32,13,-13,-12,3,15,16]),(0xfb4ad,![24,-2,-25,0,32,-3,-14,-5,-24,-7,-24,26,40]),(0x18258c,![11,-4,9,39,40,-13,-9,-1,37,-20,8,-34,8]),(0xcfe54,![15,-2,-32,-10,20,-25,40,-15,9,-4,23,20,-30]),(0x5b8d7,![16,11,-40,21,-12,9,11,17,-19,31,15,-38,10]),(0x2e4ec,![8,-19,-7,-14,-15,40,19,-15,-8,5,12,-11,-5]),(0x16c3e9,![26,-4,-32,-33,40,-4,5,-15,3,16,-35,1,19]),(0x1916bb,![4,-35,6,24,40,6,5,-18,33,-36,13,7,-7])]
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
theorem conclusion : AffineWireTree.Solves t5839 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5839

namespace W113Vega13.C00.N5843
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5843
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5843.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xb5bb08ae43a50d9ed6a8,0x1011011020011,[.raw 2 0x1d75ff5 8 0x132020004012b02]⟩,⟨2,0x3767da689018c9e8412c64,0x1211011000011,[.raw 2 0x1d75ff5 24 0x7d3632337d2f322d072803273216460e640d04a613012b02]⟩,⟨2,0x30b66a1676dbd7e060fc12,0x1010101120,[.raw 2 0x3f7775f 10 0x1300203040136020404]⟩,⟨2,0x1ca10b88e44903073ebb40,0x1012010000111,[.raw 2 0x1df7fd5 29 0x13d02233a05320a2f052d052b012608210820041d0418121214033719]⟩,⟨2,0x526d6a9682fd7a4bbadcac,0x1011020000111,[.raw 2 0x1d7ffd5 38 0x13d02019b3a028e3401fa32732e142d03e02b142802b624262110201e1e2e1702b60303f41b]⟩,⟨2,0x5e50bce76dd0bf74a90306,0x1011010000211,[.raw 2 0x1d77ff5 19 0x13d020534052e0a2b0221042002170211140f]⟩,⟨2,0xeb946b19f0024e13742a8,0x1210110100,[.raw 2 0x3f775df 19 0xa390530021d021c0418020e0f0d0136020304]⟩,⟨2,0x1e836b881d56b14d45b746,0x1210111100,[.raw 2 0x3f7755f 34 0x4b3c02933a7d394b354b2f012804266e212820321f641c321a02b61805ee1b013602]⟩,⟨2,0xd62b395bd0018a24a5ca,0x1001010110021,[.raw 2 0x1f775fd 10 0x1330204020006012d02]⟩,⟨2,0x3ea2f90ac7025e46c51400,0x200100111100,[.raw 2 0x3fdf55f 24 0x12b027d3632337d2f322d072803273216460e640d04a613]⟩,⟨2,0x46c22b2d721cd6a113cdf2,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d0201330204020006]⟩,⟨2,0x7b0dcfa2318d2a78da8c,0x1110101000120,[.raw 2 0x15ddfdf 14 0x13b0136012b0601310204020306]⟩,⟨2,0x3a72a3bc944306bea6b22a,0x1001010200010,[.raw 2 0x1f77ff7 17 0x13302012a01280a2118200a1a46003c0d]⟩,⟨2,0x3f31766783a06d8ea7137c,0x1001010201010,[.raw 2 0x1f77f77 31 0x133020304143d23390f3614231a20021d041c06130212080e020d5a003c19]⟩,⟨2,0xd5c007b3838b872d526b0,0x1001010100021,[.raw 2 0x1f777fd 17 0x131020c041e32052d1e2b012716213c0b]⟩,⟨2,0x1b95f3a354a1ca9fb39b8,0x1001010101021,[.raw 2 0x1f7777d 29 0x1330203020006053b05390536053305320a2b04210220021d020e0f15]⟩,⟨2,0x157e00e419b119ff97a03e,0x1001011200011,[.raw 2 0x1f75ff5 25 0x536053405310a2e021902170216021502121913012b020a04]⟩,⟨2,0xa9f7e3cf6371dce3c99d8,0x110101210100,[.raw 2 0x35ddddf 36 0x733d01af393c363c3301293c2301b820181d161318122e0e0c0d02d91901330203020006]⟩,⟨2,0xc2bafe004eca1b455a8b6,0x1110201000011,[.raw 2 0x15fdff5 34 0x136024b3c02933a7d394b354b2f012804266e212820321f641c321a02b61805ee1b]⟩,⟨2,0xf4abe0166c15d67f3dda,0x110121011101,[.raw 2 0x35ddd5d 30 0x323d193c3239323819357d34092801265a2114202818140f01e119013302]⟩,⟨2,0x49d37de69b5c6b8205e706,0x210110100,[.raw 2 0x3ff75df 25 0x13902463d143819361933462d0128121d2412081064037315]⟩,⟨2,0x16f58c7c12b9e8c94a7552,0x120111100,[.raw 2 0x3fdf55f 26 0x1390203047d3632337d2f322d072803273216460e640d04a613]⟩,⟨2,0xf400847d53f9ab5783170,0x111001200011,[.raw 2 0x357dff5 31 0x53d053a05360531052d14230220021d021c0212020e0f170139020c020306]⟩,⟨2,0x6401631acd464190d2a00,0x1111001200011,[.raw 2 0x157dff5 23 0x53605330a230220021d02160212020e0a110139020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5843.length) := [(0x1aa8913f1736e4ffcf21ee,3,39),(0x3e5ee435d0df4fc1a9d5bc,13,13),(0x71faa89a0b8ef3a6f6f1d8,13,18),(0x248005b12253320d4be870,13,47),(0x29908bb6d6dae9e3f1932c,15,15),(0x14a597256035ae8f4890a0,15,31),(0xc50728c7aea47cae45778,15,32),(0x6e9ae8788c41ca9268bd8,16,32),(0x1de6dc293d8719a5b4aaf4,16,33),(0xf129891cd9f3a15a17400,17,18),(0x41f9525fb2321a1dec9df8,17,24),(0x113a3bc100fc1bf84a3629c,17,51),(0x199173f446b66e7a351f6e8,17,54),(0x465e405f3209047b303640,18,18),(0x225dd5f9299eaca5774598,18,24),(0x928017a0ef6a3e89f47f0,18,40),(0x325b2c28f27623006646e4,22,22),(0x337cd2a7552cda6bd6bd4c,22,31),(0xbb6b60af1afae3e7f6630,22,40),(0xc0cc2be9008cab82b80152,22,52),(0x7a336594e6de093c7c752e,22,57),(0x28d518c37e0b0d422c687c,23,29),(0x61e7f97591f2597f68252,23,38),(0x4565926214816dfd36d04,23,40),(0xbf2d5d4e49b3835710868,24,24),(0x37333d47424a1ef2774ec,24,38),(0x72541047f19a1105f298e,24,39),(0x38ca72b675239441a3148,25,50),(0x2f76c3f66f060c43069ddc,25,51),(0x372aa108d7d86daa4f9ad8,25,58),(0x1650ee7c1b453d962cde8aa,26,51),(0x217a0262e493eceadc8fca,27,58),(0x279820a441da72228002c,28,40),(0xdbc5f2c3cbae50068114aa,28,58),(0x43fbfd45c3c030ec7f6182,29,47),(0x82786e867d6d06907a79b8,29,50),(0x8a1b6534c6d45f299bc8b0,29,54),(0x1ef9756a22899cb36fad58,30,61),(0xbd126c8ad1a3b89540dc94,32,32),(0x192bd04ae837d52d333694,32,40),(0x4d38dbd5df05e0a65454c2,32,57),(0xb1100269948f3a303e58e,33,40),(0xdc624b065fb1734ec1242,33,51),(0x886bd6c595dee5018b6b0e,33,54),(0x17eb1eecd57bac100b8ee0,36,38),(0xb6d1c32b4554463f01cc5,38,43),(0x7e2e7d32f1e8f0b394ef9,38,49),(0x2173ebf5d7f516a20d6a13,38,52),(0x2bec8cf942b1dc1897ec21,38,58),(0x7b0532d2e35fc2bc23139,39,45),(0xeb279c220cc0ceef50c55,39,52),(0x9487f8ff512cfe3b2478,39,56),(0x417c1d0877298ec27e4f3,39,61),(0xb4302917a8dccd878903,40,40),(0x94c84f36e429050c6c500,40,52),(0x150c2d95654863b04f5c27,40,57),(0x35b1156d00494bd2453a1e,40,61),(0x62bd6db26156f29cac242,41,52),(0x74f816f6ad081c32f8943,41,56),(0x47e232768cd007fcc084e,41,57),(0x22b6cccf7086055b7156d4,41,58),(0x123c67018bfa2c4a506ed8,41,61),(0x95e817eb6f16b8e19a00f,42,52),(0xc66c85c3e7f9007dc9528,42,54),(0x54a98d906ffe3b335d658,42,56),(0x6fc9c211eac9e0af0fd0a,42,57),(0xd0a8ccb5318e3ca985b55,42,61)]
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
theorem conclusion : AffineWireTree.Solves t5843 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5843

namespace W113Vega13.C00.N5844
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5844
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5844.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x99799cc70026701f5385c8,0x11011000211,[.raw 2 0x3d75ff5 8 0x13c02012b020c04]⟩,⟨2,0x5760982b537a589ebcd76e,0x200100111100,[.raw 2 0x3fdf55f 24 0x12b027d3632337d2f322d072803273216460e640d04a613]⟩,⟨2,0x25dc951272fdff234776a6,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x11f8198e8283288930fbf,0x1001010200110,[.raw 2 0x1f77fd7 12 0x133020204013d020a020006]⟩,⟨2,0xb3d313789dfa31a5235553,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5390a22021d04160215020e0a0c0f0f013d02]⟩,⟨2,0x47296620e70795656ec8e3,0x1001010200111,[.raw 2 0x1f77fd5 12 0x131020c020206013d020a04]⟩,⟨2,0x8c27585d86432aec46aaba,0x1010101120,[.raw 2 0x3f7775f 10 0x1300203040136020404]⟩,⟨2,0x2639d5296a8275444f1e25,0x1011010200110,[.raw 2 0x1d77fd7 10 0x13b022204013d020004]⟩,⟨2,0x51fc8c963b93a76a28e14c,0x110101011120,[.raw 2 0x35ddd5f 17 0x1e32052d1e2b012716213c0b0133020004]⟩,⟨2,0x6950a0c46abee7662285f2,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013302]⟩,⟨2,0x13025c74ab5fad7ba739d16,0x111021000011,[.raw 2 0x357dff5 10 0x12c020139020c020306]⟩,⟨2,0x507b9bc37c0619ddd0ba24,0x1210111100,[.raw 2 0x3f7755f 34 0x4b3c02933a7d394b354b2f012804266e212820321f641c321a02b61805ee1b013602]⟩,⟨2,0x4bc7383e9fa472289ce726,0x110101010120,[.raw 2 0x35ddddf 29 0x53b05390536053305320a2b04210220021d020e0f1501330203020006]⟩,⟨2,0xa8c5511bd547d819bed902,0x1000120111100,[.raw 2 0x1fdf55f 10 0x139020c020306012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5844.length) := [(0x11d54dedf5b99fa1e1af894,0,29),(0x72b8c1fb149947f0366d34,0,38),(0x136a5a870ac67bea9fc35a,0,40),(0x9f7b1c50c0be3901f81f81c,2,54),(0x414a1cb23e4c847d93ecea8,10,36),(0x466c890830e973aa8fdd502,10,54),(0x9717e0cb16223393574649a,10,57),(0x537897de8f298502b50c0c,12,26),(0x3a27498a71e546e2a1ede20,12,33),(0x3c3f7a0d88c367a5f3591a,12,52),(0xbe8a318449cccaca397d44,13,43),(0x15bfbb98cb17c16f424f7d4,13,56),(0x71d5b1520bb2ef5953220,14,33),(0x22d78a1c06a30431842702,14,43),(0x1b5de22082ccb999f7ad32,14,52),(0x2797ba74d2e58553e30abdc,14,56),(0x1d142d86e5c01fd50ab39cc,14,58),(0x1225d1f7f9ef71a4f2a9a62,15,43),(0x2c0a5f6e7405ec8bf5453f8,17,58),(0x258b2109d47672436d4fe8,18,26),(0x92b00adec3ee6c74d45494,18,29),(0x6653ab60d6ee16bf74ca0a,18,50),(0x3adfea8d65417b8b265332,18,58),(0x1dab7691a0fcdfa8191d494,22,22),(0x110dacc7c7b66d8b27ff5c4,22,45),(0x348a59b3d86964c3a9d3f38,22,52),(0x79d78050b1919fabfed8e0,22,54),(0x3827a5fa01bbd3bb11e4dd8,22,57),(0xdad3e8076362a778d4022c,22,58),(0x1c485388e9379eee126a564,24,24),(0x2c47ffa424ce59990e6c24,24,25),(0x103669a0312fc4a506018,24,29),(0x26003619e81a290dbd5f2f8,24,33),(0x1f9664be788fc585d22dcfe,24,54),(0x307771557ae76d42599b382,24,58),(0x1aa8665f202e10a407f298,24,59),(0x3572045838fbe258533c5c,25,29),(0x1d0bcd97c7d43c6ce56400,26,29),(0xfcf120187d84ae576767b6,26,56),(0x2958c05c40011ac3e9ac51a,28,56),(0x48bc08d8088c8930e91db0,28,57),(0x6bfd3acd40930d6fa1b4e2,28,58),(0x8d2f1562673aa90903b500,29,29),(0x133ed14e89df5eef45f740,29,33),(0x17d15783a84b2fbf4f9174e,29,49),(0x33d2b4c278cbdda84150666,29,52),(0x2a8a2243393af73b76ffec4,31,43),(0xea33a28b28528262a8978c,32,36),(0xda33ccc8494850885d82c,32,40),(0x32fcaf838921b0104fb0a14,32,45),(0xf89d523f7524410dbabd36,32,53),(0x34af4e159dc2e2eeb4593c,32,54),(0x27c9899a83477e4387b10c,33,33),(0x258ecd9a52f00c54b8c5f8a,33,54),(0x13c5ea6dc6ce3eba2cb0e28,33,56),(0x2663f996172628f8a1134ce,35,53),(0x8f8ff3f34db180d485c4d20,36,53),(0x16627649019c551465ad67,40,43),(0xca28447d8ac78bf44936d,40,56),(0x30ac6b295f044bbc0ab67b,40,60),(0x5f08bcee29fe284bc382ab,43,59),(0x3e95c847bdad06c47206388,45,60),(0x56a4202d85a4ad338fc46d4,52,53),(0x2583a58995e9c7f18bd37a1,52,59),(0x915ded173c126e0d177871,53,54),(0x5bab0330fc997a69e79fece,53,56),(0x10c75bf93d3bbfcf82a0629,53,61),(0x75ef41bb096ba8aba6375dd,54,55),(0x339f91ea7ad1ac978a05dce,54,59),(0xda50ec4f77e1d410ddb2ba,55,58),(0x62c44e93baf9d95b3d15600,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x7b083b19762ce6f4ce4ce8,![1,1,1,0,3,-2,-3,1,3,-2,4,-3,-1]),(0x414c3317723a2158863ca8,![3,2,-3,3,-3,-2,2,4,-3,4,2,-4,3]),(0x1ac03083d2192ba38b4a4,![7,-30,-15,-6,7,15,40,2,7,22,-27,-28,-23]),(0xb8c16b67c76da8cfe614,![35,-8,-22,-37,-28,20,4,-6,-28,2,-23,40,27])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t5844 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5844

namespace W113Vega13.C00.N5845
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5845
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5845.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2789a4b158aa,0x1001010200111,[.raw 2 0x1f77fd5 36 0x13c02370131012b087d3c019b3a5f381e361432032907283a21019a2004190416038b17]⟩,⟨2,0x131d4fd1345a,0x1001010200110,[.raw 2 0x1f77fd7 33 0x1370133012b060f3c05391436233103280a2318211a2006190816021214005a19]⟩,⟨2,0x1208aa8ad43a,0x1001010100120,[.raw 2 0x1f777df 32 0x1370133012b0602933c02933a01e13832363232323107290d2803b82106b913]⟩,⟨2,0xc6de450ee58,0x2011011000110,[.raw 2 0x3d75fd7 8 0x13b02013c020004]⟩,⟨2,0x1b13cd7d5a62,0x1211011000011,[.raw 2 0x1d75ff5 32 0x323c3238029336323301e12f642c0b2809275a1601960e01c80d09b017012b02]⟩,⟨2,0x1e9f65ae3bc4,0x1001010101020,[.raw 2 0x1f7777f 36 0x193c053b193a14380534052d021a0218041602112315053c05390421021d0215020e0a0d]⟩,⟨2,0x2fc7931fc26a,0x200100111100,[.raw 2 0x3fdf55f 32 0x12b02323c3238029336323301e12f642c0b2809275a1601960e01c80d09b017]⟩,⟨2,0xfdb5845483e,0x100100111200,[.raw 2 0x37df57f 6 0x12b02013702]⟩,⟨2,0xe8028e13c52,0x1210111100,[.raw 2 0x3f7755f 32 0x413a4139233823351e30232f0126262110200c1f261c0c1a6a1802841b013602]⟩,⟨2,0x1651e503fc9c,0x110101011021,[.raw 2 0x35ddd7d 32 0x2933c02933a01e13832363232323107290d2803b82106b91301370133012b06]⟩,⟨2,0x317d39809ce,0x110101010120,[.raw 2 0x35ddddf 44 0xa3b0539053605330a2b04210220021d020d0f13283c283805360f3405332d310a2d061a06180c1606125017]⟩,⟨2,0x32f8b1059ec2,0x110101011120,[.raw 2 0x35ddd5f 19 0x1e32052d1e2b012716213c0b013c0137013106]⟩,⟨2,0x3485ef6cd40e,0x110021000111,[.raw 2 0x35fdfd5 35 0x134020a0401a03c2d3a23385032463105280e21121f121d041a6e181217121402ed1b]⟩,⟨2,0xed1df354392,0x111021000011,[.raw 2 0x357dff5 23 0x12c02143c0f390a380a37053402210220041802161413]⟩,⟨2,0x571f583db60,0x111021000111,[.raw 2 0x357dfd5 25 0x53b1e350534192f01260a21021c0a153c11013c0139013806]⟩,⟨2,0x12b7050725b0,0x1001120111000,[.raw 2 0x1f5f57f 35 0x1a03c2d3a23385032463105280e21121f121d041a6e181217121402ed1b0134020a04]⟩,⟨2,0x25633cd77400,0x1000120111100,[.raw 2 0x1fdf55f 23 0x143c0f390a380a37053402210220041802161413012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5845.length) := [(0x1b267ad57044,0,40),(0x3ed59269cdf4,0,50),(0x1e1dc9650022,0,58),(0xc06f55f7e9fc,2,52),(0x57b56ec1578d6,2,54),(0xd6b61c1f0c8,2,58),(0x1d7b11b2a907c,10,24),(0x2bcb58e0f2b4,10,40),(0x5171030465332,10,45),(0x91657564214a,13,56),(0x35a35a359208,14,14),(0x4804e1194908,14,22),(0xc7191f0e543e,14,60),(0x60cbf0cec7b0,17,58),(0x160961828838,17,59),(0x4a6a882f658,18,18),(0xee197ed6824,18,29),(0x6c72bbff8d8c,18,35),(0x21376a0003d0,18,59),(0x1be20a8fe104,20,24),(0x55f6d53224ac,22,22),(0x261bb069e418,22,24),(0x3685682c983a,22,43),(0x5ac7eae9cc46,22,52),(0x218aedd9fe06,22,54),(0x998681893c84,22,57),(0x683f70c3f81c,22,58),(0x5f726fdd596e,22,59),(0x7a25ff1b5ae,22,60),(0x3be37569ced0,24,24),(0x3debaefa06e8,24,29),(0xab1ac133f688,24,33),(0x242a2c8db484,24,50),(0x1a3231d8098c,24,53),(0xe2f77b9f07b2,24,56),(0xb55e5f1dad12,24,57),(0x1387bfad5548,24,58),(0xf5349f1f21fa,24,60),(0x16f1cf7aa588,25,29),(0xc0befd7f3ba4,26,60),(0x265903377b74,29,29),(0x367e00d78570,29,50),(0x63d538691ac4,29,52),(0x2cddf0ba8614,29,57),(0x2d4804371d32,29,60),(0x4be452ce37b8,31,43),(0x1db7374334a0,32,32),(0x692c253865de,32,45),(0xf047dd53672,32,53),(0x1023147b5cf4,32,54),(0x2cddf0ba8614,32,57),(0x3e46210d97fc,33,33),(0x25d59c920bca,33,52),(0x8e93a85d639c,33,53),(0x91657564214a,33,54),(0x1490c6f6788b8,33,56),(0x1c1b7f2356b6,33,57),(0x17202cbbc3cc,33,59),(0x141ff4cec136c,33,60),(0x8565994c62e,40,56),(0x5a8ad42607b9,43,52),(0x68d823c5d136,43,53),(0xbc204beef22d,43,57),(0x53db52a0fb0f,45,53),(0x1536486636a2a,52,53),(0x16d35a8f54cb7,52,59),(0xb9c763f4354b,53,56),(0x5ac19859c7fc,53,60),(0xf166a2454dcc,54,55),(0x70057a7d7db5,54,59),(0x2321d0a50e95b,55,58),(0x918b4dc83f65,60,60)]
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
theorem conclusion : AffineWireTree.Solves t5845 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5845

namespace W113Vega13.C00.N5846
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5846
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5846.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xa5c22c719cd20,0x1211011000011,[.raw 2 0x1d75ff5 27 0xa3b0a3819360a330f2f0a2c012801270616120e140d7817012b02]⟩,⟨2,0x8522d2237a438,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b020a3b0a3819360a330f2f0a2c012801270616120e140d7817]⟩,⟨2,0x836c488dc03a0,0x110021000111,[.raw 2 0x35fdfd5 32 0x134020a044b3b053a193805362d333232192d0228081d3c180817081001aa19]⟩,⟨2,0x38c46789d0da0,0x110101011021,[.raw 2 0x35ddd7d 25 0xf3b053a053805362d330a32052d02282c2146130130020c04]⟩,⟨2,0xaf860ac4c514,0x100100111200,[.raw 2 0x37df57f 6 0x12b02013702]⟩,⟨2,0x9e32f7576b800,0x1001010101120,[.raw 2 0x1f7775f 27 0x130020c020306053b05390a360532053104210220021d020d1413]⟩,⟨2,0x3c386a3aa5638,0x1001010200111,[.raw 2 0x1f77fd5 29 0x131020c0202060f3b053a053805362d330a32052d022810211c204615]⟩,⟨2,0x4870e1c6f0494,0x110101010021,[.raw 2 0x35dddfd 27 0x53b05390a360532053104210220021d020d14130130020c020306]⟩,⟨2,0x2eebeac2bf606,0x1210111100,[.raw 2 0x3f7755f 32 0x413a4139233823351e30232f0126262110200c1f261c0c1a6a1802841b013602]⟩,⟨2,0x1c4ed679ffc1e,0x110101011120,[.raw 2 0x35ddd5f 17 0x1e32052d1e2b012716213c0b0131020c04]⟩,⟨2,0x37d2a773a4a8c,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110131020c04]⟩,⟨2,0x59745ca050ed0,0x1000120111100,[.raw 2 0x1fdf55f 10 0x139020c020306012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5846.length) := [(0x28cc83fed8e8a8,0,32),(0xa990e6e2acff4,10,24),(0x253a4d0d153c7c,10,31),(0x397d343a36824,10,40),(0x2c8ddae7c61e80,12,14),(0x1fa41d1af6f860,12,26),(0x4546c78e95e674,12,33),(0x4d90116b07209c,12,54),(0x1bd5199be859ea,13,56),(0xad18133d56462,13,59),(0x4bfbc0496b58c,14,14),(0x16007223dc5cc,14,51),(0x4bffd563fd4a0,15,24),(0xde1519254318,15,33),(0x977a39f93d668,15,53),(0x6cb445f88dcac,16,43),(0x5c2933395f900,17,51),(0xc0916b3bf026e,17,58),(0x1b80d69127a1c,18,18),(0xeffd8dc2a8a0,18,29),(0xe7a24d492af00,18,35),(0x77f896b8fbd46,18,55),(0x756aa3735ce9c,20,24),(0xd65bc2f92546c,22,22),(0xd2b8be617aef4,22,24),(0x990d8b7df52a0,22,32),(0x807eff90e731c,22,36),(0x7703eedba90f2,22,45),(0x1edb87ea488ca,22,51),(0x1d2997f2e75df8,22,52),(0x8f43bbf1418cc,22,54),(0x2cc99d07e7e7e,22,56),(0x122866ff4f321a,22,58),(0x98f3e197d4322,22,59),(0x3b2f9a6737f4c,24,29),(0x99f0dc2bf2d44,24,33),(0x172deb9846ede4,24,50),(0x193db4b7964caa,24,54),(0x23a366559d6782,24,56),(0x14b5b05e9d9508,24,57),(0x3101bac435cf9e,24,59),(0xaf8211f86b6e8,26,59),(0x70dd0a4e8b6f4,28,59),(0x9316afe82fe80,29,29),(0x3e9a57dd8b60,29,40),(0xa9500520e70da,29,50),(0xd4e4117697234,29,52),(0x328595f7bfa3c,29,54),(0x105165cdf2e0e2,29,57),(0x4458a101510d8,29,59),(0x809dbe59112a4,32,32),(0x300df7bcf51e18,32,45),(0x1cc5089a4937a,32,52),(0x6665e6935fea6,32,57),(0xd9ae5e5f5a104,32,59),(0xb84357776648e,33,50),(0x144f9fe1431c34,33,52),(0x27594f135ebe78,33,54),(0x148f86a5b7c6c0,33,56),(0x44afe87bee5e,33,57),(0x10d9c4e44edfd4,33,59),(0x2e161bd8f988c,38,55),(0x82bb62475d12,40,55),(0x30c04c8b4939,40,56),(0x645cf08697f03,43,51),(0x1ab82ffbb48ca2,43,52),(0x17008120ed7e35,45,53),(0x1c73ecd34bf46,45,55),(0x13ec49929d7c55,46,55),(0x1c60dd6cf94491,50,59),(0x2d3d4929b537ea,52,53),(0x1c049d86693a09,53,54),(0x2fee9fbd515448,53,56),(0x3d87e317f9181f,54,55),(0x63f40f95813f8d,55,58),(0xfbbef99e55cd2,56,56)]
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
theorem conclusion : AffineWireTree.Solves t5846 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5846

namespace W113Vega13.C00.N5851
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5851
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5851.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xa89aaf1172319caa7e902,0x1211011000011,[.raw 2 0x1d75ff5 24 0x7d3632337d2f322d072803273216460e640d04a613012b02]⟩,⟨2,0x146768ad9c25796b686ce8,0x1011010001211,[.raw 2 0x1d77f75 8 0x13c020138020604]⟩,⟨2,0x625c83951e1e381a8571c,0x1001020111100,[.raw 2 0x1f7f55f 10 0x13b020304012c022404]⟩,⟨2,0x14baf70edbd4c37c69378,0x1001010101020,[.raw 2 0x1f7777f 23 0x13302030423381e3701290a241a21021d0215020d4611]⟩,⟨2,0xd99c7a849e0835716e04c,0x1001010110200,[.raw 2 0x1f775ff 8 0x13b02012d020004]⟩,⟨2,0x15f35319050edb791cbdca,0x200100111100,[.raw 2 0x3fdf55f 24 0x12b027d3632337d2f322d072803273216460e640d04a613]⟩,⟨2,0x3a0abe08f9f775b2d8c82,0x110101010120,[.raw 2 0x35ddddf 27 0xa394b38053641321e2d012a1c21021e021d6e130131020c020306]⟩,⟨2,0x238e5686fab5e096c5970,0x110101011120,[.raw 2 0x35ddd5f 17 0x1e32052d1e2b012716213c0b0131020c04]⟩,⟨2,0xe41edae126a72a0c1eb72,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,0x397e0e1ff192763b0a21a,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13b0224020306012c02]⟩,⟨2,0x4a0473002d97ad226bc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x6bd72c7cf116f0967f1e0,0x2001010110100,[.raw 2 0x3f775df 8 0x13b020136020304]⟩,⟨2,0x465bc0a061c16d2b13920,0x1001010200010,[.raw 2 0x1f77ff7 34 0x13302048d3801af34062a2228039a21028e203c1a461701d216018c15461209b017]⟩,⟨2,0x307bf6c63cd2b7837a05e,0x1001011200011,[.raw 2 0x1f75ff5 25 0x536053405310a2e021902170216021502121913012b020a04]⟩,⟨2,0x47f1ee2978a4e09c7d672,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013b0224020306]⟩,⟨2,0xc76915c88192a44d13884,0x1010200110,[.raw 2 0x3f77fd7 29 0x130020a3a23360532052b02281424282306210a20081a140c0a033719]⟩,⟨2,0x3431b4e7d4c6068095be0,0x1010101120,[.raw 2 0x3f7775f 10 0x1300203040136020404]⟩,⟨2,0x497ebcc2ecbf64e4b0c6a,0x1201011000011,[.raw 2 0x1f75ff5 10 0x12f020c04012b020a04]⟩,⟨2,0x1100d76f8024d1ad805b2,0x110100211100,[.raw 2 0x35dfd5f 25 0x12b020a040536053405310a2e021902170216021502121913]⟩,⟨2,0x1c76c76cff6a399b6698,0x110101211101,[.raw 2 0x35ddd5d 34 0x48d3801af34062a2228039a21028e203c1a461701d216018c15461209b017013302]⟩,⟨2,0x12dc75c42096a97b56414,0x110121011101,[.raw 2 0x35ddd5d 29 0x233c053b0a3823340a32053102281e240a210c20041d08182819013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5851.length) := [(0x2867ffb6e3facf9317600,13,13),(0x7c414adc515d21a9ca7b6,13,54),(0x118b57ed52e2d6b06d027e,13,59),(0x85a27e665b2bdd3dbcbc,14,40),(0x105d29a9bed94576282988,14,47),(0x1b8388981f50129bc14e86,14,54),(0x128733971f88434fd0110c,15,60),(0xf26bd1df301d9591621d6,16,56),(0x77a3a45a2a13e7d1159bc,17,24),(0x7f9f824f2f141809ad8fe,17,51),(0x25a8f59a348a6cf44fdcd2,17,54),(0x1efccd9ab85178f7e2d44,18,47),(0x989f2edb952a688906574,18,50),(0x10adf6227c3270e7692cb4,18,59),(0x231fe48993b987bb683a94,20,36),(0x1ce0e07df0d1eb1f567600,21,49),(0x79a26140dcd8ef9123830,21,60),(0xd3999360e256527ed5c94,23,29),(0xa326ae664879e3a5f76,23,38),(0x5f051484614eff76d02a,23,40),(0x1356ed90377f4496c6108c,23,54),(0x5504352d80b8186381c7a,23,57),(0x157461885806f3675ec4,24,24),(0x268d8cbbc6a8d90993a,24,38),(0x1d816324682db4dfa7260,24,39),(0x1465279efea35216e0002,24,40),(0x1d5af8f0b0523bd5286c0,25,29),(0x16538bd5129ac00593ad40,25,51),(0xfd4d3a9cbb7e20c5d1cda,25,59),(0x6345e889b1ca24f6ec9c,26,40),(0x24d8b0777f62889df4b776,26,51),(0xfe91724db20e552ed8024,26,54),(0x28873fad22fe5c62237dc4,26,59),(0x9cbd221a68631db2a3c46,26,60),(0x202ab032d4807e492fbb8e,27,54),(0x12acf590614da47ad6cd2,28,40),(0x664ad0f8ae780231bc082,28,51),(0x2041d196c48ebdaf4a7d3a,29,47),(0x32f36344db21d9e7f5dd90,29,50),(0x35a8ef228333cbbcfb79e2,29,51),(0xdb6e79eb88a124a364496,30,49),(0x8179854cc7c70713a9a6c,31,32),(0xce6c35ac8aa8e50d17b04,31,45),(0x50874026976084837e494a,31,60),(0x2d99822a5a17159df67eac,32,32),(0x8e05a11999c5bd91c1d2f0,32,36),(0x20698f74d7aa9e68052cee,32,49),(0x2f9a596811cee15ebcdee,33,40),(0x18e2725463de9ecaab4e8e,33,51),(0x26c8613008f98698e7a59e,33,54),(0x2e378a17da726910cc82ce,33,56),(0xa2be95128916027e372d4,36,42),(0x3b464c6794a12acf178f,38,40),(0x33a7ea2f3b75ba6b36cce,38,45),(0x1f52aaa7f1ec9f13fa21c,38,49),(0x9af241af5a680ca759a89,38,51),(0x31d7ac61d034c330da50b,38,54),(0x5c8e37f6bbfc0578eccad,39,52),(0x12a10525a52a57b11516a,39,57),(0x2d139feae6cbb5d6c74a,40,40),(0x366cf4a8cce6a6983cd1f,40,52),(0x132b79cdb6a283ea6c5dc,40,58),(0xb1bab1d84d4f20c27f14,40,59),(0x3d5e49d67ec41f9eb7761,40,60),(0x17c8ce6cc444ed4cd9b2b,41,56),(0xd0b1bafc95a40c36067f,41,60),(0x3a9771c047ab361fa10d0,42,49),(0x44505a2c36cf6c0c89c21,42,60),(0x2af39cf53881a8ff59a949,52,54)]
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
theorem conclusion : AffineWireTree.Solves t5851 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5851

namespace W113Vega13.C00.N5852
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5852
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5852.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x81fcd5a8909e490,0x1001010200110,[.raw 2 0x1f77fd7 44 0x53a0f390f380a341933021a0416021402112813053c053a05360a3101280a241423082104200a0a0a031e17]⟩,⟨2,0x2761480df779cf1a,0x1001010200111,[.raw 2 0x1f77fd5 31 0xf3b1e3a0f380f370f361e341e330f31012a0a1a0c166417013c020a020306]⟩,⟨2,0x16e74b588f81b42,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13702012b02]⟩,⟨2,0x18745554aa4832e,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013c02]⟩,⟨2,0x2c335edcc3182ad4,0x200100111100,[.raw 2 0x3fdf55f 24 0x12b027d3632337d2f322d072803273216460e640d04a613]⟩,⟨2,0x7c13011bd0c12d4,0x110101010120,[.raw 2 0x35ddddf 27 0xa394b38053641321e2d012a1c21021e021d6e130131020c020306]⟩,⟨2,0x7b7a6c78e60ed20,0x110101011120,[.raw 2 0x35ddd5f 17 0x1e32052d1e2b012716213c0b0131020c04]⟩,⟨2,0x1975cacd649b72c,0x110101010121,[.raw 2 0x35ddddd 23 0x23381e3701290a241a21021d0215020d46110133020304]⟩,⟨2,0x258ef39f15bee01c,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013b0224020306]⟩,⟨2,0x1f1d589f49925e8e,0x1001010110200,[.raw 2 0x1f775ff 8 0x13b02012d020004]⟩,⟨2,0x1b87cf471280b59a,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,0x41889028b71ffe8,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13b0224020306012c02]⟩,⟨2,0xc7e1ef9068fd648,0x1211010001111,[.raw 2 0x1d77f55 10 0x135020c020306013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5852.length) := [(0x7a460fd30b62deb0,0,29),(0x13df6707aaa968258,3,3),(0x80b17e7747a83580,3,13),(0x17bf01c5c7f913b0,3,29),(0x2b2e1ff8bf13ba862,3,53),(0x6e3565d12fee5e30,3,58),(0x7458d47c69a51a7c,10,24),(0x73e8b767839b7658,12,12),(0xa1989151bb9b435c,12,13),(0x20f7ecc1140c2008,12,51),(0xd46c4c9ff6d51e60,12,53),(0xffb9a4dc2737e70,13,29),(0x397d87474b67aa7c,13,59),(0x4767e31ed0f4cf8c,14,51),(0x19d4ec191688214c,14,54),(0x51f863ad77729a2,17,51),(0xcc499963eae5256,18,51),(0x7e6b90e38fce584,19,54),(0x1efd7f6e032cd8cc,22,22),(0x124848aee1bf0ec20,22,36),(0x12bfccf4eaf56d00,22,43),(0x52d8f689ea0a6c98,22,52),(0x39c3e6094c4de458,22,53),(0x6b18fb41d1d2acc,22,56),(0x2743a2c196b994a6,22,59),(0x1bd7dbe6636e963c,23,54),(0x168719b6f23871e6,23,58),(0x166fd8c65110e0c8,24,31),(0xbe51f22088afe834,24,36),(0x2dc03d4059c5ce6a,24,45),(0xef965a2b1cea4e8,24,54),(0x3c7a01de50e29ca8,24,58),(0x21e5efe169b10fc,26,54),(0xcac40bb6be837ce,26,58),(0x8533a286724ee4,29,40),(0x32151af85674346a,29,47),(0x18f874dee5ae965c,29,49),(0x2eefcfb7a9af7108,29,50),(0x6013f5f59675fc6,29,51),(0x534077760c3b38ae,29,59),(0x1dbc10730bdb01c4,31,54),(0x380d069ca4266740,31,57),(0x1fe179bd67f77c34,32,32),(0x6c3a47405a115124,32,36),(0xf08408c9dc345c,32,40),(0x233eae57e299bbd8,32,56),(0x63db7906c52e8522,33,51),(0xe09683890638d472,33,54),(0xb9ce86bb6763510a,33,59),(0x6729c9d4f989e80a,35,51),(0xa4c83d42154b4162,36,45),(0x192dc83f626757540,36,53),(0x873b1155f8864bc0,36,56),(0xa0a4110bcc5bea4,36,57),(0x45b8be5af058db,40,40),(0x4a02c95dcc5de90,40,45),(0x8ef13c2b8e9c551,40,57),(0xa0657b7fbaac88,40,58),(0x5e2823fc6441612,42,54),(0xc06ea75d0dc30613,45,45),(0x76e2a3c8707ef0f,45,52),(0x29495c6105bb2643,45,57),(0x5268e9dedd82cac9,47,47),(0x554fbcc5a238634,49,52),(0x574b990613e4e774,49,57),(0xba8703a6be8e972f,49,60),(0x119475f3b0ba02ce,50,58),(0x4dde282df7f1756a,51,51),(0xee111502e742e97a,51,57),(0x12dd02d8631b2f546,51,58),(0x1be3aa6d6e7e2a98c,51,59),(0xc249ba62c1fb5965,52,53),(0x9ed5b61409d758aa,52,54),(0x42946821f2777c4,52,57),(0x89f68f839e4a682,54,54),(0x11e4b2dd301d54b9,56,56),(0xd011775186b6135,56,59),(0x59bb7db82e5802c2,59,59)]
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
theorem conclusion : AffineWireTree.Solves t5852 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5852

namespace W113Vega13.C00.N5853
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5853
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5853.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x68e3d97845e3b07ee,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13702012b02]⟩,⟨2,0x1346866a98c6ea4e40,0x1211011000011,[.raw 2 0x1d75ff5 24 0x193b32361933322f032802271416280e320d029313012b02]⟩,⟨2,0x1e739d0e6d7e11052a,0x200100111100,[.raw 2 0x3fdf55f 24 0x12b02193b32361933322f032802271416280e320d029313]⟩,⟨2,0xaead7fe4706e67b52,0x1001010100120,[.raw 2 0x1f777df 27 0xa390a38053605340f330530021a0218041602111e15013b020404]⟩,⟨2,0xe8e81f223a31f72,0x1001010101120,[.raw 2 0x1f7775f 31 0x53905340f33052d052b021a02180416021114031915013b01380132020008]⟩,⟨2,0x6cb7f98f53c547fe2,0x1001010200110,[.raw 2 0x1f77fd7 51 0xa390a38053605340f330530021a0218041602111e15193b193a0a380f360a3228310528322464230a22222118200219018c1b]⟩,⟨2,0x9c9b0ace5440f242c,0x1001210110100,[.raw 2 0x1f775df 25 0x2ac380293371936193219310929012801dc1804a611013b02]⟩,⟨2,0x14f7c173b18a61120,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xe58d6fa1d9757fd36,0x110101010021,[.raw 2 0x35dddfd 31 0x13b01380132020008053905340f33052d052b021a02180416021114031915]⟩,⟨2,0x11828bda06765074a6,0x110101000120,[.raw 2 0x35ddfdf 16 0x13b01390138060131020c0204020308]⟩,⟨2,0x4953da40a203e8d5c,0x110201001011,[.raw 2 0x35fdf75 25 0x13b0202ac380293371936193219310929012801dc1804a611]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5853.length) := [(0x400d6ed13d7d49370,0,40),(0x173278a2a1e8682e1ec,3,12),(0x589c741fa381ca0fc8,3,13),(0x221ee0d8110b7730ba,3,51),(0x1b7e3dda235871c294,10,24),(0x220a44350ac1d8de2fc,10,36),(0xc1dfe81f99ee767dc,10,52),(0x1148f961a23b4a2490,12,13),(0x3a457d4deb27c20b34,12,14),(0x35985ff8df5ae3fdae,12,43),(0x8b61f6b7b1b1379d9a,12,53),(0x69ed68795f311bae8,13,13),(0x263a13f6bc3a0b8964,13,50),(0xeaf4864d4062f8f2e,14,54),(0x1268eb55b2c5b5660,18,18),(0x364a4871ae8c0c43e,18,51),(0x49d2e9b58ff2f2b64,18,58),(0x182b4db226022b40b0,22,22),(0xbfae3fb2c7f408404,22,24),(0x7a1d34742696d670c,22,32),(0x6ddededb201f328de,22,43),(0x284b8ec8f855a2de1a,22,52),(0x10d54ff5ab68031224,22,56),(0x2389a526248aaf6dc,23,29),(0x77f04c07ca1d9eb94,24,32),(0x1149566ce416427ac,24,38),(0x39936f0958bf6be02,24,40),(0x1a89693a9630457ab4,24,45),(0x1a7aa09627a3bd3c74,24,51),(0x1ce767f6546c65ae96,24,53),(0x41569460ce0b07fca4,24,54),(0xae15b6dff515e640,24,56),(0x502a91dcac627da30a,24,57),(0x26f72d8b7777d8ba2e,25,58),(0x25ffb6ca357dadbb6,26,51),(0x5d06e0283856be4c4,29,29),(0x1ddd619ce53b46fc2,29,40),(0x16b1ce2d645ecc33a6,29,47),(0x1865a173e14242fde,29,50),(0x328cdac2bde86c4b4,31,59),(0x209ede95a1e8da9eb4,32,32),(0x2dea370b21df2294c,32,36),(0x565f6422f1be612d84,32,49),(0xfebddbc779c8718a2,32,56),(0x13bc3c7b2f6a8364f6,32,58),(0x197322a0726cdeb592,32,59),(0x1fe986358b5b2289bc,33,54),(0x2ee3871672b4e13b52,33,59),(0x3f20043ac524b2575a,35,51),(0x50ddd4e480282c5f2,36,40),(0x60fff5a0ca77ed2b12,36,53),(0x18d4f825cfe9c1295a0,36,56),(0x889b09b5cd45f1e,40,40),(0xfada93b80efc63bf,40,50),(0x95b8938c200b9ed6,40,52),(0x2ef26a9eb3d91190b,40,53),(0x808ee9e3438786a68,40,55),(0x33b394f9515816bce,40,59),(0xc5b5e8a04c46d2cde,46,58),(0x6b69b6e4d82b0ec26,47,50),(0x415eef96aa60abbdc4,47,51),(0x2b3326bfa49cec095c,49,50),(0x814fcb9e9cf59f602d,49,57),(0x130234f926634f1fb,50,58),(0x19843f803d7087ebf9,51,52),(0x3cbe6dd2ca05e6d0d3,51,58),(0x5cf30f9ced970bb473,52,53),(0xc0927dc6be23f1d4b,52,54),(0x19efb6c14d71ba50eb,52,57),(0x3710a0018e55131e1b,52,58),(0x297f524d6fd9cd637e,53,53),(0x36f47a429f0ebe50c4,54,56),(0x6bb05c881a0ebff3a0,54,57),(0x709e442c8a7c0f6f1e,55,57),(0x8d9903cb4c1799ff3f,55,59),(0xaec39bc67d1b9d926c,56,57),(0x25fc9a4d6513e39a59,56,58),(0x4d2fbcec120131ac93,56,59),(0x66980732795fa2a2ef,57,57),(0xe193c4c30604b2c24b,57,59),(0x4a07e33ea35a511eb5,59,59)]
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
theorem conclusion : AffineWireTree.Solves t5853 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5853

namespace W113Vega13.C00.N5857
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5857
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5857.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x296a26597155495b2a,0x110101000120,[.raw 2 0x35ddfdf 12 0x13b02013302040203020008]⟩,⟨2,0xc6ed103a4e7463506,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d0201330204020006]⟩,⟨2,0x47fd80baca6383718c,0x110101011120,[.raw 2 0x35ddd5f 17 0x1e32052d1e2b012716213c0b0133020004]⟩,⟨2,0x396e83cf074ceb30ec,0x1010100120,[.raw 2 0x3f777df 10 0x1300201360204020306]⟩,⟨2,0xc2481313159027a3a,0x1010101120,[.raw 2 0x3f7775f 10 0x1300203040136020404]⟩,⟨2,0x313167ea26bd50ca52,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13702012b02]⟩,⟨2,0x4a3d9a88c3d691b9e4,0x1110020000111,[.raw 2 0x15fffd5 19 0x13c02053a05300220021d021804170a030a0f]⟩,⟨2,0x170a0169e11d0de0fc,0x1011010200010,[.raw 2 0x1d77ff7 21 0x133020a0405380534022102200217021602120a0f]⟩,⟨2,0x16bdd7190eb107e77a,0x1210010000111,[.raw 2 0x1df7fd5 21 0x13c02053a05310220021d0218021202110a030a11]⟩,⟨2,0xc861bdf5f9eeb1276,0x1210111100,[.raw 2 0x3f7755f 15 0x531052c0221022006180a0b013602]⟩,⟨2,0x8f7e066ba16f8ecec,0x1001010101020,[.raw 2 0x1f7777f 38 0x1330203044b3c193a0d8b380bf537193632323429032801c82409ec21501d1e19281519e41b]⟩,⟨2,0x5adc8f381f9c0da6a,0x1001120111100,[.raw 2 0x1f5f55f 24 0x12a01290128012701261421141a461801af11013a020004]⟩,⟨2,0x262e1a5e56ac27edf0,0x111001000121,[.raw 2 0x357dfdd 12 0x13d02013302240204020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5857.length) := [(0x90fd33c69bcd879938,0,29),(0x19d2d2e732cd8af920,0,40),(0x38a186f1ae3e59587da,0,54),(0x3d0988a3b6c8c2f75a8,3,33),(0x340f59809f2303e4290,3,60),(0x9085ef92dc1522b0c0,3,61),(0x3497dc83640ccad6454,10,31),(0x2b4043c6342bb116888,10,32),(0x32b6e0441a7e48b38a,13,50),(0x14f111fee1073f9554,16,24),(0x21887334c3fcfdca34,16,60),(0x446563d17bf246684,18,58),(0x389d8558e67a52b314,20,24),(0x39eee1dfde8d369b6e,21,49),(0xb38d8eb547f6cd788,22,22),(0x4c3da3dc4ed720416c,22,24),(0x4620a1bca80015edbc,22,43),(0x9b4bf8f08edeb2657c,22,49),(0x3b7bc70e0d58e664c2,22,56),(0xd7ce660a2b49292dd2,22,58),(0xcc5672006fcc852934,22,61),(0xfa23636edeb71a510,23,24),(0x33219131124d84820,24,28),(0x1d389e4392111fc70c,24,31),(0x1ea0fe144aff4b2794,24,32),(0x74d8b9705587f415b8,24,33),(0xe884c32959a3c459e4,24,36),(0x33aaefc985c40d610,24,41),(0xf40512f63a8c5e816,24,49),(0x2a0e24fa2eec21422,24,54),(0x426cbc3dc117e99a54,26,51),(0x8c70833be6dc01b326,26,60),(0x37fac1820b5d3c0abc,28,58),(0x1fe89949ae8e57c494,29,29),(0x40c8f86710da024498,29,33),(0x974bfe805a13545a,29,40),(0x234e4c0735141b8ec0,29,50),(0x90bcd163b9176e4832,29,52),(0x9d41f13ab3762e894,29,56),(0x4dd05f2bba5067c588,29,61),(0x14161861e811bc3fc0,31,58),(0x4c777b46da4a927ac,31,60),(0xc5fe8f5df6e7427c92,32,49),(0x486717e1286056bb2,33,40),(0x1bac08fce0a992b4ac,33,43),(0xeae606676c9c80fd84,33,58),(0x261d0df72fbdc99fbec,35,49),(0x2ddf43ceee80f8b4,36,40),(0x33c6b3a40e4017f5340,36,59),(0x22a711a251ab51ae0b2,36,61),(0x1e7cf7ef94957a602d,40,49),(0x4755a9bea7bef391,40,50),(0x6342e6585cddf8d08,40,55),(0x5f4198e058e1ff18,40,58),(0xf38c0e14122358a77,42,58),(0xdf96f6d4f46f4cfed1,43,43),(0xe24a17f06e0c0ffd9d,43,56),(0x40c9e93538b51d1b56,43,58),(0x247320f8609e8c90858,43,60),(0xea2ff8eaf13a6810d5,43,61),(0x212e991f291f69a9d8,45,56),(0x25a1c407bd4186335a,45,60),(0x7504f70c2273fec7ad,49,49),(0x36dd5356c9e3597cdc,49,50),(0x12d7b16cc6ea4027b01,49,55),(0x1099ce5c32b27d97955,49,57),(0x5bffbd2210b1df0b09,50,50),(0x6d1683add3417d0fa9,51,52),(0x12dcbe47df152e9237,51,56),(0x22c59b787704cb6926,51,60),(0x222d8681688d87bdce8,51,61),(0xc7fefd424953c52b98,52,60),(0x175cf6a1904731973e6,54,55),(0x41b347a218ac6efdc2,54,60),(0x1147dc3a316c3b58023,54,61),(0xb5f2d06490250a5585,56,58),(0xb5d4973066d829a536,56,59),(0x2819891ed106ae14d6,59,59),(0x14e03a32b0d2a0feb52,60,60)]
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
theorem conclusion : AffineWireTree.Solves t5857 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5857

namespace W113Vega13.C00.N5858
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5858
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5858.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xb6415ef7bd90cba2ea,0x110201000110,[.raw 2 0x35fdfd7 29 0x13b021e3d193c1931012808210c1d16180a170a160a120a0314005519]⟩,⟨2,0xb59854e64c22ec3676,0x110201000111,[.raw 2 0x35fdfd5 28 0x13b02000402933d01af330b2804276e1d281a01b41802de0305d511]⟩,⟨2,0x7a88d41f1c4ddc66f2,0x1001010200110,[.raw 2 0x1f77fd7 51 0x53b05390a38053705341433021a0218041602111e15193d0f3828363731052832232c212620041c06190c160612140001a01b]⟩,⟨2,0x223b63f9687a8ee796,0x1001010200111,[.raw 2 0x1f77fd5 42 0xa380a370536053405330531021a02180416021214150a3d053a05360a3302210a20061c020d0a031e13]⟩,⟨2,0x2764bbef3338aec8b8,0x1001010100120,[.raw 2 0x1f777df 36 0x53b05390a38053705341433021a0218041602111e15053d053a0421021d021602120a0d]⟩,⟨2,0x102b6cef8e2dc6c78d4,0x1001010101120,[.raw 2 0x1f7775f 48 0x53905340f33052d052b021a021804160211140319150a3d053c053a05380a360532053106210420081d021914002319]⟩,⟨2,0x12456fa3a5f2af8568,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13702012b02]⟩,⟨2,0x81d80fedb9f28060f2,0x110101011021,[.raw 2 0x35ddd7d 36 0x53d053a0421021d021602120a0d053b05390a38053705341433021a0218041602111e15]⟩,⟨2,0x6b5aee57cc9a47c318,0x110021000111,[.raw 2 0x35fdfd5 52 0xf3d733c463a019137233501963405325f31032824214420021f02e31902933d01af330b2804276e1d281a01b41802de0305d511]⟩,⟨2,0x13b93578cfb8b6a028,0x1211011000011,[.raw 2 0x1d75ff5 24 0x7d3632337d2f322d072803273216460e640d04a613012b02]⟩,⟨2,0x4d81c0c950a7bcea34,0x200100111100,[.raw 2 0x3fdf55f 24 0x12b027d3632337d2f322d072803273216460e640d04a613]⟩,⟨2,0x2860322026b72f1e86,0x1001010200010,[.raw 2 0x1f77ff7 34 0x13302048d3801af34062a2228039a21028e203c1a461701d216018c15461209b017]⟩,⟨2,0x17d1f3f6861a1035c8,0x1011010200011,[.raw 2 0x1d77ff5 23 0x131020c020a060534052e0a2b0221042002170211140f]⟩,⟨2,0x16bbccc3dce8bd1082,0x100100210100,[.raw 2 0x37dfddf 27 0x138020f3a05360532232e01280e210220021c0617181604123717]⟩,⟨2,0x121b9cd13bc09f0064,0x1001210111001,[.raw 2 0x1f7757d 29 0x1e3d193c1931012808210c1d16180a170a160a120a0314005519013b02]⟩,⟨2,0x9ba8da984e32a930c0,0x1210010000111,[.raw 2 0x1df7fd5 21 0x13c02053a05310220021d0218021202110a030a11]⟩,⟨2,0x6b70f76dee5675971c,0x1011010200010,[.raw 2 0x1d77ff7 21 0x133020a0405380534022102200217021602120a0f]⟩,⟨2,0x10cdade157aa835cd8,0x1210110100,[.raw 2 0x3f775df 23 0x53a0538053705310220021d06180a000a110136020304]⟩,⟨2,0x4fc23c4f36dd8b5d6,0x100100110200,[.raw 2 0x37df5ff 8 0x138020137020304]⟩,⟨2,0x465dd16a9dbac59062,0x100100111200,[.raw 2 0x37df57f 6 0x12b02013702]⟩,⟨2,0x8d3d12f8fad36bef0,0x110021000011,[.raw 2 0x35fdff5 24 0x13a020004012a01290128012701261421141a461801af11]⟩,⟨2,0x5a0796e557b900f228,0x1000120111100,[.raw 2 0x1fdf55f 23 0xf3d05380537053402210220041802160a0c1413012c02]⟩,⟨2,0x2a5700cf71a2f3e0c0,0x1121110000,[.raw 2 0x3f5d5ff 23 0x53a0539053805310220021d021804170a11013c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5858.length) := [(0x1c43d3c580d43984508,0,40),(0x6d38348c3445267e9e,3,38),(0xb9a03d0bb66f366f0,3,39),(0x3b51113beaabdbb202,10,40),(0x417bdba40829214b20,13,33),(0xcbe731ec760fc77048,14,18),(0x454ac195c1408d25ea6,14,51),(0x20305458cd6a74b9286,14,54),(0x25500918bcb2aa7fe44,14,58),(0xdf6a38ffdb72c36678,14,60),(0x6e17d6b3ecde5aaf74,15,24),(0x8ed0af87fa40d24106,15,53),(0x14b8d697cf35ac4fafa,15,60),(0xf117e3016a36b7c60c,16,57),(0xb521d9e17f28e9638c,17,26),(0xf3aad3276dc92ae146,17,43),(0x18bcd7bb226195fc68,17,49),(0x1118a510ac15f67a48,17,51),(0x228b7e8eeff1b92d7c,17,56),(0x2b807eda56af42b840,18,18),(0x6c91eeefbc848640c,18,25),(0x1c5b6e9cac020e1d80,18,26),(0x2e8e48d51e9c50ff9c,20,24),(0x30b83582fad96d74bc,20,32),(0x8bbdcf293e5c698674,22,22),(0x37282a4d2e3d50dee8,22,24),(0xb6a073abd59b134f2,22,39),(0x10e902edf4519f2a0,22,42),(0x2732bc63081f7d0565e,22,48),(0x739d42326bfc70d148,22,52),(0xf92a175c2cb04191f4,24,29),(0xd3f4e0131e91be0520,24,32),(0x1f7070f61617435e12,24,40),(0xc363133b7efb0c5e3c,24,54),(0x128da5220792b5fe1a8,24,58),(0x238a04fda2f881443fa,24,61),(0x79d0b17c26baf44bc,25,29),(0x2dc7c6bf1b7f9de65a6,26,60),(0xe266b94954a86ac22,28,40),(0x26338f00f442563fbbc,28,58),(0xffc24aa37a363bdc90,29,29),(0x1dc7577a5cfe8e029e,29,50),(0xfd9b51b671fa8f9284,29,52),(0x35d530a5a62b9c0380,31,32),(0x19acf1adc3ecf0cdcc4,31,57),(0x2113defb52cd469b062,31,60),(0x7cbdd0cb41e094d60,32,39),(0x138d72f9544f1a6700,32,40),(0x712caef03867378c50,32,43),(0xc5ee3a01784101a9c4,32,45),(0x996ffeec0bde013716,32,49),(0x4bf3ebcbef6d450fca,32,56),(0x12f3f1852fb0a1ed658,33,45),(0x1292399803d86442de,33,50),(0xef9f82e52bc2b3b40c,33,54),(0x3e4354ce419028458a,33,58),(0x2a83a720390c1769e0c,33,60),(0x5ddda29cd16269245,38,43),(0x878c1f123fee68bfa,39,43),(0x5ca7ce5e8a39e0c0f,40,55),(0x56fc7699762c1e38d5,41,57),(0x275e02e018a4500cec,42,56),(0xaa9630d84729254698,51,55),(0x1752bef97b8f6af2de5,56,56),(0x7363b78e169f308676,57,61),(0x5573868e6eb8d7f686,60,60)]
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
theorem conclusion : AffineWireTree.Solves t5858 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5858

namespace W113Vega13.C00.N5860
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5860
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5860.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x65dcf128bbc5610859c,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x23f035f835110368b54,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13702012b02]⟩,⟨2,0xbde5fc81e2964e1a24,0x11011000211,[.raw 2 0x3d75ff5 8 0x13d02012b020c04]⟩,⟨2,0x11cda49adf40f364a5e,0x1011010200110,[.raw 2 0x1d77fd7 29 0xf390a380f330220041d08160215040f1e11013c013a012b020c04000a]⟩,⟨2,0x7ecdc865f2d06ffb27e,0x1011010200111,[.raw 2 0x1d77fd5 33 0x2ac380293371936193219310929012801dc1604a611013c013a012b020c02000a]⟩,⟨2,0xcce00bfa7d613991e98,0x1001010200110,[.raw 2 0x1f77fd7 44 0x53b05390a38053705341433021a0218041602111e15053c05380536053101280a2414230821022002161915]⟩,⟨2,0x51f89cf6f11b3e9a1ae,0x200100111100,[.raw 2 0x3fdf55f 24 0x12b027d3632337d2f322d072803273216460e640d04a613]⟩,⟨2,0xb0f028348a00ae2ec0,0x1010100120,[.raw 2 0x3f777df 10 0x1300201360204020306]⟩,⟨2,0x12d15f7a121e47e47d0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3d6bee13416a8b6caf6,0x110101010120,[.raw 2 0x35ddddf 24 0x553b3c383c320129012622210a1a01910f0131020c020306]⟩,⟨2,0x3ccc10a9c6f8c3d9b18,0x110101010121,[.raw 2 0x35ddddd 23 0x23381e3701290a241a21021d0215020d46110133020304]⟩,⟨2,0x7d54475876ab82fc41c,0x110101011120,[.raw 2 0x35ddd5f 17 0x1e32052d1e2b012716213c0b0133020004]⟩,⟨2,0x19b9c7663aa7a12dc30,0x110012000111,[.raw 2 0x35f7fd5 29 0x53d0f3a053805370a34022102200216020f020e1e001e17013c020c04]⟩,⟨2,0x223f23ee3c3c926959c,0x1112010000111,[.raw 2 0x15f7fd5 8 0x135020c04013c02]⟩,⟨2,0x562c1d22f23248181a4,0x1110201000011,[.raw 2 0x15fdff5 25 0x13602053d0a3a05354631052f02261c210620041c2e185f15]⟩,⟨2,0x1040f2614bcbf39e0cc,0x1110201001011,[.raw 2 0x15fdf75 43 0x1360203040b913d02de3a0baa38193205d5310d2902283224018c2002981d07e81801821701820f13c41b]⟩,⟨2,0x4952e0c235f1486b34,0x1110101011021,[.raw 2 0x15ddd7d 10 0x1360204020306013002]⟩,⟨2,0x1f51d19c7658ef3404,0x1001120110100,[.raw 2 0x1f5f5df 29 0x2ac380293371936193219310929012801dc1804a611013a0203020006]⟩,⟨2,0x9f5d59f39eaed75dae2,0x1001120111100,[.raw 2 0x1f5f55f 24 0x12a01290128012701261421141a461801af11013a020004]⟩,⟨2,0x1850e4d0ddbda9677d0,0x1201100111100,[.raw 2 0x1f5f55f 12 0x12b020c020906013a020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5860.length) := [(0xc7433667f1fe8bfd3ac,0,29),(0x11f107c57578b5418c4,3,38),(0x934f9cc8262989db90,3,40),(0x50aacaa42d62f93fc84,3,58),(0x789d2b1185607c3ac7b2,3,61),(0x525cfa9ac60c0fe1127c,10,31),(0x1bf82878dba2e4408810,10,52),(0x1945bbe0a16157467904,12,13),(0xcf58fc5bba1eb73580,13,29),(0x318f49cc79895423a0,14,22),(0x24e943d1fa8064b839f6,14,49),(0x225957db02fc82f2c95e,14,58),(0xd460fafca5f67085ae8,15,24),(0x3eb816042faf4f4b80e,15,53),(0x5a09893c9ae1cb56aba,17,58),(0xd8fd3ce7cf49efc7340,18,50),(0x4674b8568307363eb98,21,24),(0xf001be5bf6684156534,22,51),(0x7232042583c0701ab08,22,52),(0xbb7f99c3d77686ca982,22,53),(0xc0611975163d898f72c,22,54),(0xed5e360d5768f9d1454,22,55),(0xe99b9c17acec069424,22,56),(0x57545add0e46456768,24,24),(0x2309c6a336066e249a0,24,31),(0x668a7fb0425a19f4128,24,32),(0x19455d32ffb1c516b7e8,24,33),(0x1c6ffdbed4bd69e80e4c,24,48),(0x12aa1c60587a8c0713ac,24,50),(0x7fd1a80570a4bc18346,24,58),(0x1936a6ee296d636a52c8,24,59),(0x49ad48673161529a49e,24,61),(0x7a045d238d789012a04,26,29),(0x93f9e534d883db78ca,28,56),(0x57ea784bfcf224c073c,29,49),(0x175c2be284d0e2a03f84,29,50),(0x259bf6fd1fbc502e6198,32,54),(0xb9767b8a22b6ad54ce,33,40),(0x1a2ff0a5e74a47b1aebe,33,45),(0x19f5050878474c84ee46,33,53),(0x1e4959d8625696d476bc,33,54),(0x209670048f600531cfca,33,58),(0x518d4b9cf6930118b472,36,43),(0x3d38a039dae70ea5d154,36,53),(0x45887ede801d261a975,40,43),(0x24fed4a6670e82182b3,40,61),(0x2b3b85eef79f5564b40b,43,56),(0x2e14208f356d51a69191,43,61),(0x2250e472e73cbb90ea44,45,56),(0x127ace5ab30c3898b4eb,49,53),(0x17f21c76f909452d2307,49,56),(0x64c593b6eb3df9cdedbb,49,57),(0x8d2422a1f9e9d47ebc,50,53),(0xe19d35b274bdca63c77,51,57),(0x53161882b67f1d0673c0,53,58),(0x171dde8f4628d406ce7c,53,61),(0x7f16ce8b66f50257c300,54,55),(0x373453459e981d517905,54,56),(0x112c6779e6b113942e96,54,57),(0x43c1d5ff312f346e3042,54,61),(0x33aa0283323d536cfa68,56,59),(0x201731cc07c53c44897b,56,60),(0x29ebe368b723c918473b,57,58),(0x32078a9db0ef95806393,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xcc2f59f7834300376e0,![2,1,2,1,0,-1,-2,0,0,-2,1,2,4]),(0x226a347e31c4eec3824,![1,3,4,-2,-1,-1,-3,2,-1,2,-1,-3,-1]),(0x57216a3b473897d5f2c,![3,1,0,0,-4,4,-4,0,-4,0,0,2,0]),(0xc7bb2423dd6970b3380,![0,3,-1,0,0,-2,0,-2,0,1,-4,2,4]),(0x5e703c6fa05958e304,![14,-21,-40,-8,14,1,8,-1,14,25,-10,6,-6])]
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
theorem conclusion : AffineWireTree.Solves t5860 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5860

namespace W113Vega13.C00.N5861
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5861
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5861.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x26c1fddc1d98565ea9ba,0x1001010100120,[.raw 2 0x1f777df 36 0x53b05390a38053705341433021a0218041602111e15053d053a0421021d021702160a0d]⟩,⟨2,0x99a9b870ec185f0ea26,0x1001010101120,[.raw 2 0x1f7775f 46 0x53905340f33052d052b021a02180416021114031915053d053a053805360a3205310a2404210220041d1e001917]⟩,⟨2,0x2219760aa5a3dd23032e,0x110201000110,[.raw 2 0x35fdfd7 25 0x13b020a3d19360a32233102280a21061a1c1814033c004615]⟩,⟨2,0xdb302170d3dce78c998,0x110201000111,[.raw 2 0x35fdfd5 34 0x13b0200043c3d053c0a362d32323102280221081f061d301804170614320301961b]⟩,⟨2,0x16e6fa3db8e4030d1954,0x110101010021,[.raw 2 0x35dddfd 46 0x53d053a053805360a3205310a2404210220041d1e001917053905340f33052d052b021a02180416021114031915]⟩,⟨2,0x35a2f8f46513d4d4e122,0x200100111100,[.raw 2 0x3fdf55f 24 0x12b027d3632337d2f322d072803273216460e640d04a613]⟩,⟨2,0xe93cdb4b99a99a439ba,0x1001210111000,[.raw 2 0x1f7757f 34 0x3c3d053c0a362d32323102280221081f061d301804170614320301961b013b020004]⟩,⟨2,0x1abb9069b9faf43d6ac,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13702012b02]⟩,⟨2,0x962444a2b994de4350c,0x1011012000111,[.raw 2 0x1d77fd5 30 0x13702643d553c1e3a37340f3101280a211820021f041e0619061201aa19]⟩,⟨2,0x7ac98058b88284db42a,0x1001010200010,[.raw 2 0x1f77ff7 34 0x13302048d3801af34062a2228039a21028e203c1a461701d216018c15461209b017]⟩,⟨2,0x8aa8c665f0075acbed8,0x1001010200011,[.raw 2 0x1f77ff5 26 0x13d0137013106012a012901280127012614214620141a01af11]⟩,⟨2,0x3e9297db07d15c55d24,0x1011010200010,[.raw 2 0x1d77ff7 21 0x133020a0405380534022102200217021602120a0f]⟩,⟨2,0x5c03e5d8c9970c30b52,0x1210110100,[.raw 2 0x3f775df 23 0x53a0538053705310220021d06180a000a110136020304]⟩,⟨2,0x192cd44c7dac405e7b8c,0x110021000111,[.raw 2 0x35fdfd5 51 0x143a05380f3705350f34022104200216020f280028153c3d053c0a362d32323102280221081f061d301804170614320301961b]⟩,⟨2,0x840ac0cb6b88387944,0x110100210100,[.raw 2 0x35dfddf 27 0x138020a04053c053a05360534052e021a0217041602120a030f15]⟩,⟨2,0xba932f651416984010,0x1001102111000,[.raw 2 0x1f5f57f 29 0x13d013c013706143a05380f3705350f34022104200216020f28002815]⟩,⟨2,0x706b744ceeafe16c512,0x100100110200,[.raw 2 0x37df5ff 8 0x138020137020304]⟩,⟨2,0x16f2bfaa777233da950e,0x2101111000,[.raw 2 0x3fdd57f 10 0x13c02013d0137013506]⟩,⟨2,0xb02f1d98b8a5954bda,0x102100111000,[.raw 2 0x37df57f 10 0x13d013c013506013702]⟩,⟨2,0x163eea16357df49b26,0x1011200011,[.raw 2 0x3f75ff5 38 0xa3c053a05340f31021f02190415021219110f3d053805370221022002180216020e140a0f13]⟩,⟨2,0x191dda81da8dbc2f5d2,0x201011000011,[.raw 2 0x3f75ff5 23 0x12f020f3d053805370221022002180216020e140a0f13]⟩,⟨2,0x11ce57e4f7ca83aef3a,0x1011200111,[.raw 2 0x3f75fd5 34 0x413c05385a341e311930012a0a210a1c021b0c1a0a180216241501961b013d020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5861.length) := [(0x2aeb2b0080aff61eb99c,0,40),(0x67dbdc7d2798f126440,3,40),(0x1420918ea06a8c179f58,10,31),(0x17ddb7bf1ba33626425e,10,40),(0x2f796f206b3211c53c6c,13,14),(0x1ac9861879873526efb8,13,29),(0x28239692b4f5ee2acac,13,53),(0x529745596c2a93a113c,14,22),(0x8239572a7e7810b27c,14,26),(0x43089a475424f325230,14,33),(0x2496c5944e996fa577da,14,52),(0x2128eb2c69ac7a43a804,14,54),(0x5cd5b0451136bcda6386,14,58),(0x6cb13ae74df6a40712e0,14,61),(0xd4ec67ae2c21966c050,15,24),(0xda1ef19ec75976feeb8,15,33),(0x40bb7a3be8f1d98f99c,16,22),(0x1d2a8a3f310cf5300c34,16,57),(0x13872abbba07cc210958,17,22),(0x2cb8eb4516f889c868c,18,29),(0x5cbed42e249018379d4,20,24),(0x1c40c962f76f9de35520,20,32),(0xbc6239869a2e640987e,20,57),(0x721c23b8bffafa2f5c4,21,22),(0x69f417f3a3f33e30054,21,61),(0x443c01b736c533799d58,22,22),(0xfc9cd80b787a9a065e4,22,24),(0x5b75b21469f3c27fd14c,22,52),(0xa580522e04ed4acd0c5c,22,56),(0x519aa40d65fba7c614ec,22,57),(0x6da03fb64279aa4afde,24,40),(0x4081571e9d2cff19ab6,24,41),(0x460860dd950b9ca408c,24,50),(0x2d2c72961756a887663a,24,58),(0x7487a5ec90e9ebadbac,25,29),(0x3473ca9680ccf54f046,25,53),(0x2571b1d52e71d07aa204,26,53),(0x5e5c1db105b1cc21acf2,26,61),(0x6ee2f46445c1a8dc00,28,40),(0x32dc03ef2e254c44a7e,28,50),(0x2b9770df1ee254255612,28,58),(0xab35f2296e079ee3704,29,29),(0x10ee5adf3f0fbe84d294,29,50),(0x4045b75bd28e79665a8,29,60),(0xfc84f76b923ac6a5334,31,32),(0x661d478be729ab72f98,31,33),(0x1966eeab5585a3bef2f6,31,53),(0x2287cb5696416c1f2b0a,31,57),(0x3ba49ffd951aa465f0,32,36),(0x27e11eafcac07a507698,32,49),(0x4c2d7b683fd3c0b8f322,32,56),(0x3c802456071e087340d8,32,61),(0x12db087d52b9c2b985ec,33,33),(0x25228e480dd6991e258,33,53),(0x604413f4e5cd976dc818,33,54),(0x384e533c414804ae02ba,33,58),(0x23d126ae9f2d95b84f94,33,61),(0x507bee0c52ee0aabd94,38,61),(0xe20f378e837624d3d3,39,57),(0x293f5aa3500291ffa29,40,60),(0x23a91da544de3fe3188,41,57),(0x7b581e11255506096f9,42,56),(0x2b401c2ca5962261c9e,42,57),(0x16a71dd55592440f6b94,49,57),(0x251d396ae9e9bd9ccfa3,52,53),(0x8602d142bc4616301ccb,56,56),(0xe966708485b7f823845,60,60)]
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
theorem conclusion : AffineWireTree.Solves t5861 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5861

namespace W113Vega13.C00.N5862
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5862
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5862.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xf9378a53b66d60767e40,0x1001010200111,[.raw 2 0x1f77fd5 44 0xa380a370536053405330531021a02180416021214150a3b053a05361e3301280a2408211420041d14032d15]⟩,⟨2,0x7a52f9461adb9f38f20,0x1211011000011,[.raw 2 0x1d75ff5 24 0x7d3632337d2f322d072803273216460e640d04a613012b02]⟩,⟨2,0xcda280035960b383d5ea,0x1001010101120,[.raw 2 0x1f7775f 42 0x53905340f33052d052b021a02180416021114031915053b053a053805360a240421041d02190a0a1413]⟩,⟨2,0x109d826333ce07b5d032,0x1011011020011,[.raw 2 0x1d75ff5 25 0x193b053a05380f37053614320a240421041d02152315012b02]⟩,⟨2,0x795519226c9366900c2a,0x110101010021,[.raw 2 0x35dddfd 42 0x53b053a053805360a240421041d02190a0a1413053905340f33052d052b021a02180416021114031915]⟩,⟨2,0x7738f33af1f1a6e763ce,0x110101011021,[.raw 2 0x35ddd7d 44 0xa3b053a05361e3301280a241a210220041d14032d150a390a38053605340f330530021a0218041602111e15]⟩,⟨2,0x1b02606a6f1c42f9489a4,0x200100111100,[.raw 2 0x3fdf55f 24 0x12b027d3632337d2f322d072803273216460e640d04a613]⟩,⟨2,0xab69b96b4f28fac35008,0x110121000110,[.raw 2 0x35ddfd7 27 0x1a53a14391438052d062a142438210a1f041d3e1801be15013b02]⟩,⟨2,0x346bfbd81aa7f18bf66e,0x1001010110021,[.raw 2 0x1f775fd 19 0x1e3b1e381e361e321e310129161a550f012d02]⟩,⟨2,0xc2d3f7c60c7356dec0d0,0x1001010121001,[.raw 2 0x1f7777d 23 0x13b020a394b38053641321e2d012a1c21021e021d6e13]⟩,⟨2,0x340f9944f68a4dc2c6b8,0x110201001111,[.raw 2 0x35fdf55 25 0x12d0200040a3b053a053905380a3605310220021d06180a13]⟩,⟨2,0x153ce6eba9263d0dec5c,0x110101001120,[.raw 2 0x35ddf5f 19 0x12d021e3b1e381e361e321e310129161a550f]⟩,⟨2,0x7b8ab33843a966b74270,0x1001010120100,[.raw 2 0x1f777df 29 0x13b01390138060a3b053a05361e3301280a241a210220041d14032d15]⟩,⟨2,0x5f86219b92908147b548,0x110021000111,[.raw 2 0x35fdfd5 44 0x143a05380f3705350f34022104200216020f28002815053b19330532052b012814240421041d0e181e032d15]⟩,⟨2,0xb43632743e7b11886e2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x7a5e52342f975e408600,0x110101020011,[.raw 2 0x35ddff5 27 0x53b053a053805360a240421041d02190a0a1413013b0139012b06]⟩,⟨2,0x2e76b447672c95815cd0,0x100100210100,[.raw 2 0x37dfddf 27 0x138020f3a05360532232e01280e210220021c0617181604123717]⟩,⟨2,0x8eb10543d881510e00b8,0x11010200110,[.raw 2 0x3d77fd7 27 0x130020a040a3b0a360534052b0a240420021904120a0c0a031415]⟩,⟨2,0x1a758d150c142ac44cfe,0x100101210101,[.raw 2 0x37ddddd 31 0x1e380f3705360a340531022108200219041704121e0023170133020a020306]⟩,⟨2,0x36943d935e19f9092e02,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13b0139012b022408012c02]⟩,⟨2,0xb3de6b1923cd7edc1744,0x110021000011,[.raw 2 0x35fdff5 24 0x13a020004012a01290128012701261421141a461801af11]⟩,⟨2,0x3b1a60a1f65adc96ebfc,0x110101210000,[.raw 2 0x35dddff 40 0xa3b053a053905380a3605310620021d02180a1305360f34053305310a2d061a06180c1606122813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5862.length) := [(0x66471a05f7b1ace378da,0,40),(0x84feaa8c461d5db830,10,40),(0x2a9ee59f80ee08df36c68,12,33),(0x53d2b4de70656c21ed7c,13,14),(0x323afa725eaa2123ce6a4,13,59),(0xfbc8a2cf89f5465c7b94,14,33),(0x11cb51a0d2c120e6bc240,14,47),(0x15bbaf689fab21a3c3502,14,52),(0x4c0a1378b7f5fe4c38fb0,14,54),(0x32f192c1149b9134301f4,14,58),(0x12a3922ce4a388233a860,14,59),(0x65c30e2aca02af0c89f0,15,24),(0x1cba51dabbff9287ffc84,15,45),(0x1080549c2c711d9ac3ccc,15,53),(0x292ca75f2bdd9c362da54,17,35),(0x2b9e5d3dc4c05b0a16cc,17,49),(0x4a81db1da66d57ff6f9c,17,51),(0x3df1f4745187a43fba22,17,52),(0x10241ce64fef03005011c,17,56),(0x7b2d30380b77119b3bac,18,29),(0x32d1197c09c934618956,19,59),(0x11acc4d8139f9330e65ce,20,57),(0xf581947086bd04515f8,21,22),(0xf2d6f9119918e35848a4,21,54),(0x1267ce096aa302db0ee9c,22,22),(0x11c9c97af9f47ed3604cc,22,24),(0x9d256858f55afc27d8c,22,42),(0xe641dbf3f5ff3ebf4f60,22,48),(0xd86e93f34b26850ac6e6,22,52),(0x8fac3827f717e19a2644,23,56),(0x6ff873ca33e4f374b988,23,57),(0x6b0e16244062b9748e38,24,29),(0x14f6ba770b076a1e39ef4,24,32),(0x639e5733e489d2e3ba78,24,40),(0x86bbc1f8c7c86ea754a,24,41),(0x7292cf34b97150e93de,24,42),(0x1c64aa1640f27d6f0cf6,24,56),(0x73c0d6c2322ec5ee626,24,58),(0x25c44b7b5b350d1152b70,26,43),(0x2b7082ab641fd928be2e,26,54),(0x5c9f64678aba6643094,27,54),(0x18b4b52775e4ae06c61c,28,40),(0xa9f71e0eb154a05b120,28,49),(0x13f16b1c9f42e8a76b176,28,54),(0x4b92cfb30c24fca0814f0,28,58),(0x181459609fc78b41b1728,29,29),(0x45edb243ab978fe7385c,29,50),(0x3489ab223f2bf0e73254,29,51),(0x1489687625ad08c47a9c4,29,54),(0xa7ab37bce27a1b28a3ec,31,53),(0xcd2277786dceb2f54c58,31,57),(0x18cc5e6d721985ff4bb88,32,32),(0xcf165c573ba5726914e,32,40),(0x17f8752e416e488dd32d2,32,49),(0x5d4bc304e3386128ca59c,33,54),(0x9c055a6cf7900a2bd0cc,33,58),(0x3fae4a95d4259c9e25a0,38,45),(0x949c1a21c684f5159084,38,54),(0x2deecb6aa32a3188f6e8,39,45),(0x168d568b32b5a0d5cec0,39,56),(0x1d92e26858f85d822851,39,57),(0x106fda6d0123c68acceb,40,54),(0x22db5622ba31831b737c,40,55),(0x309698ab210f6a21f467,41,57),(0x10a61d9e0434184b93b3,41,59),(0x6070eaff5adfeac0a34c,42,56),(0x12a58f195fa3bf003c5a,42,57),(0x2df88e1999e4e455fd035,49,57),(0x3da811aa9df24f2d4cb81,51,55)]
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
theorem conclusion : AffineWireTree.Solves t5862 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5862

namespace W113Vega13.C00.N5863
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5863
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5863.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3815a1c0371a,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13702012b02]⟩,⟨2,0xb348e193869e,0x200100111100,[.raw 2 0x3fdf55f 24 0x12b027d3632337d2f322d072803273216460e640d04a613]⟩,⟨2,0x9d106e9de1d2,0x1001010101120,[.raw 2 0x1f7775f 33 0x130020c0203060a3905380a3605340f3205310a2404210220041d0a0a0a001e19]⟩,⟨2,0x385b4cb1e0d6,0x1211011000011,[.raw 2 0x1d75ff5 24 0x7d3632337d2f322d072803273216460e640d04a613012b02]⟩,⟨2,0x5cc0535e86b0,0x110101010021,[.raw 2 0x35dddfd 33 0xa3905380a3605340f3205310a2404210220041d0a0a0a001e190130020c020306]⟩,⟨2,0x559a3ad597a8,0x1001010200111,[.raw 2 0x1f77fd5 46 0xa380a370536053405330531021a0218041602121415193905360a3314320531052e0f2d01280221122002163217]⟩,⟨2,0x23ffdb5fddae,0x110101011120,[.raw 2 0x35ddd5f 17 0x1e32052d1e2b012716213c0b0131020c04]⟩,⟨2,0x8c6ec3857c,0x110101010121,[.raw 2 0x35ddddd 23 0x23381e3701290a241a21021d0215020d46110133020304]⟩,⟨2,0xfe20b3cadaa,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013302]⟩,⟨2,0xa176d40bb4b4,0x110021000111,[.raw 2 0x35fdfd5 33 0x134020a041939053619331432052d01280221021f021d1618021702141403411b]⟩,⟨2,0x1ca2831f473e,0x1210111100,[.raw 2 0x3f7755f 15 0x531052c0221022006180a0b013602]⟩,⟨2,0x3c38a1d24f18,0x1001120111000,[.raw 2 0x1f5f57f 33 0x1939053619331432052d01280221021f021d1618021702141403411b0134020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5863.length) := [(0x1d00d7b4a05b0,0,50),(0x92037c045dd34,3,12),(0x17d8125b7da0c,3,15),(0x3e3212ff37d34,3,22),(0xf3f4ba678d6c,3,33),(0x3b46d883bef04,3,50),(0x68a3a8507178c,3,52),(0x99fe5511944b8,10,24),(0x17d7f5d9bcc50,10,31),(0x27c65a532b2,10,40),(0x41d6f37f97384,10,54),(0xfa3ca15b64a94,12,12),(0xe7a9b6060b10,12,26),(0x1f26aba05c9d6,12,52),(0x29712993ef16c,12,57),(0x33859ca6d2a4,14,14),(0x4f6dbf9a4b14,14,33),(0x2e12d744ad28,14,50),(0xc976625e591e,14,52),(0xa6b7d79425c4,15,53),(0x7e453d981e2,17,49),(0x127cff0860220,17,51),(0x403a27ddead6,18,57),(0xbbf6708b546c,22,22),(0x4f7b9b5b80dc,22,24),(0x1002281acee00,22,32),(0x590083e9782a,22,45),(0x176f5aaded736,22,51),(0x2440b361f8a9c,22,52),(0x3232f2ea609e,22,54),(0x13eeae0b4ee6a,22,57),(0x6c6d540d7940,24,24),(0x14837ba41d5d0,24,33),(0x2e8f3f2051064,24,36),(0x56c3dbdadee6,24,49),(0xe946822eaf6a,24,50),(0x1dd06e366caf6,24,51),(0x367e775fee12,24,56),(0x235421782196a,24,57),(0xc72fc98d9670,28,57),(0x24855dc70fe8,29,29),(0x7b075fa0882,29,40),(0x60187e28531a,29,49),(0x1dcefe616bdf4,29,50),(0x5b4d6a71a7c4,29,52),(0x20a82d5ece46,29,54),(0x1ecb8beb18554,29,55),(0x13d1a5fc66a1c,29,57),(0xd0194ad18c80,32,32),(0xd39dc5c793ea,32,45),(0x2013bf3bff18,32,49),(0x489651dde75a,32,52),(0x70dbff24cace,32,54),(0x7d48207f32c2,32,55),(0xabd299cf5c,33,40),(0xc238de3321cc,33,50),(0x130340b68298a,33,52),(0x1a6166a96a0,33,53),(0x309b40dbeea42,33,54),(0x38952e2bed90,40,55),(0x1ddecb6c66722,43,52),(0x2eeb083a0ba52,45,56),(0x1a447973ea8d,49,55),(0x427ddeb13895,49,56),(0xf76d2904c183,50,53),(0x46cc2497b101b,50,57),(0x901446864b02f,51,55),(0x2df1ca3e8e4e0,51,56),(0xeefee7c43ab2,52,53),(0x618b14b9e72b,53,53),(0x2c69cec42105b,53,54),(0x13aeaac81bc62,54,55),(0xe9ccaf1ec353,54,56),(0x124abdaa9f9e2,56,56),(0x237fb2278f328,56,57),(0x2c2402b934fc4,57,57)]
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
theorem conclusion : AffineWireTree.Solves t5863 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5863

namespace W113Vega13.C00.N5865
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5865
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5865.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3a4df1b5a6,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013302]⟩,⟨2,0x54238cd23c,0x110101011120,[.raw 2 0x35ddd5f 19 0x1e32052d1e2b012716213c0b01380133013106]⟩,⟨2,0x601ec84aa6,0x200100111100,[.raw 2 0x3fdf55f 24 0x12b027d3632337d2f322d072803273216460e640d04a613]⟩,⟨2,0x30807fb150,0x1001010100120,[.raw 2 0x1f777df 25 0x138013301300605370536143305320531012816210a032311]⟩,⟨2,0x19bb78a5d4,0x110101011021,[.raw 2 0x35ddd7d 25 0x5370536143305320531012816210a03231101380133013006]⟩,⟨2,0x67706de04c,0x1211011000111,[.raw 2 0x1d75fd5 22 0x12a01290128012701261421141a460e01af11013702]⟩,⟨2,0x13a75b74d2,0x1001010200111,[.raw 2 0x1f77fd5 39 0x2380133013101300801e1375a360187324631732d0a281221019a20081e081c2419241603ef19]⟩,⟨2,0x2fade0419a,0x110021000111,[.raw 2 0x35fdfd5 35 0x134020a040196373c365a335a320528181f181d0e1a78181817161602143c0302ed1b]⟩,⟨2,0x1ae10bb28a,0x1210111100,[.raw 2 0x3f7755f 23 0x53505320f31052f04210620021f021c10181e13013602]⟩,⟨2,0x1e73a5ef8c,0x1001120111000,[.raw 2 0x1f5f57f 35 0x196373c365a335a320528181f181d0e1a78181817161602143c0302ed1b0134020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5865.length) := [(0x2137f209402,2,51),(0x62521ba0a8,3,24),(0x2143f74f02c,3,33),(0x4bb66c7a7c4,3,36),(0x6741a011168,3,50),(0x3f418337484,3,53),(0x12d0d739958,3,55),(0x830c23ea27e,3,56),(0x4b59b11fd6e,9,55),(0x6d42ac026b4,10,10),(0xed5343e040,10,24),(0x1f1f402bb64,10,31),(0xa934c72a8,10,32),(0x3e06fcbe4d8,10,45),(0x475ea9812f0,10,49),(0x55edc707de,13,56),(0x450316c7b0,14,14),(0x60be7d2d34,14,22),(0x622e471ae,14,53),(0x1944d7007a,17,55),(0xc4fb346aa,21,53),(0xbcd6b6390,22,22),(0x8bdfc7539c,22,24),(0x36ab814a48,22,48),(0x36cffefcda,22,52),(0xad6a8a8578,22,53),(0x760f27af9e,22,56),(0x55dd6f70a4,23,29),(0x1f41635b40,23,36),(0xa5a24ea52c,24,24),(0x4dc6142e80,24,31),(0x96e2418094,24,32),(0x3fc507dbb4,24,33),(0x2961e9a54a,24,45),(0x158d9f56d8c,24,50),(0x8b5ffd2c68,24,52),(0x19146a2c5e6,24,53),(0x3ef2ee4afe,24,55),(0x170a4fefd74,24,56),(0xa24348270,26,51),(0x74d9322ad2,26,55),(0x28fab37fe0,28,36),(0x24a754ead4,29,29),(0x8aeca4ffc,29,31),(0x456570a0e,29,40),(0x37e81402b0,29,45),(0x9f343980ae,29,47),(0x1059fefd67a,29,50),(0x317000c32c,29,52),(0x1c7f0b9030,31,33),(0x6d6c45c9cc,32,32),(0x99b5105fdc,32,36),(0x6374553da4,32,45),(0x42eb59fad2,32,49),(0x28e588ae1a,32,53),(0x3d0fd50d8,32,54),(0x14d0ab94d4,33,33),(0x2ca1f47d74,33,45),(0x1f4c3c8821e,33,55),(0x228b2d9173c,35,49),(0x1fa1a8271fa,36,45),(0x1ded38fab2,40,49),(0x1206208682,40,56),(0x22976baa571,45,53),(0x22c5099af3d,47,50),(0x3831d4ed0b,47,55),(0x32f1b3c32a8,48,51),(0x7e127e03f34,48,54),(0x25f95f1b3f4,48,55),(0x191f01a73ee,49,50),(0x16c602c646f,49,55),(0x20473e838ec,49,56),(0x3f2c198131,50,50),(0x2064d95088,50,53),(0x13c395aba2e,50,54),(0x530e082d68b,50,56),(0x32750ec0d7c,52,53),(0x36c796735c,52,54),(0xb0aa537c98,52,56),(0x21ff413b869,53,56),(0xb15adec4abe,54,56),(0x73c05c1c5ad,55,56)]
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
theorem conclusion : AffineWireTree.Solves t5865 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5865

namespace W113Vega13.C00.N5867
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5867
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5867.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x162918c4c06,0x200100111100,[.raw 2 0x3fdf55f 24 0x12b027d3632337d2f322d072803273216460e640d04a613]⟩,⟨2,0x16de499a6a6,0x1211011000111,[.raw 2 0x1d75fd5 22 0x22a0128012701261421141a3c0e0a0d01af11013702]⟩,⟨2,0x5f1e1d5030,0x1211011000011,[.raw 2 0x1d75ff5 24 0x7d3632337d2f322d072803273216460e640d04a613012b02]⟩,⟨2,0x3262a3599ca,0x1001020111100,[.raw 2 0x1f7f55f 38 0x1390201e13802ac3601e13501e13401e132019631022912280784243c2001aa1f3c1d07b619]⟩,⟨2,0x1568dfdd39e,0x1011010200110,[.raw 2 0x1d77fd7 14 0x130020c020a0601370206020006]⟩,⟨2,0xd4771a0d22,0x1011010200111,[.raw 2 0x1d77fd5 14 0x130020c020a0200080137020604]⟩,⟨2,0x128928d453c,0x110101011021,[.raw 2 0x35ddd7d 27 0x5380f370a360f330a32052f01281a21021704162d150130020c04]⟩,⟨2,0x1022ba6f116,0x110101011120,[.raw 2 0x35ddd5f 17 0x1e32052d1e2b012716213c0b0131020c04]⟩,⟨2,0xa70076624e,0x100101211000,[.raw 2 0x37ddd7f 14 0x1370206040130020c020a020008]⟩,⟨2,0xc0d1eac684,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110131020c04]⟩,⟨2,0x27847fbc30c,0x110021000111,[.raw 2 0x35fdfd5 35 0x134020a040196373c365a335a320528181f181d0e1a78181817161602143c0302ed1b]⟩,⟨2,0x20fed0f920,0x1010101120,[.raw 2 0x3f7775f 12 0x1390131012d060136020404]⟩,⟨2,0x15cdf629548,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139022404012c02]⟩,⟨2,0x47e1789a6,0x110101200010,[.raw 2 0x35ddff7 28 0x1a53801a536022901270a214c200a1e0a160a1301d7130139020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5867.length) := [(0x394f07a0124,0,31),(0x16a4dc61b10,0,40),(0x36ec163e204,0,47),(0x136e9a4addc,0,49),(0x3b9158af90e,0,53),(0x225ebafac61c,0,55),(0xc44a6ef6a4,2,52),(0x83851fe55d8,2,55),(0x269a7816fc36,2,56),(0x5c9960eca80,3,14),(0xec1db9af398,3,33),(0xb89c32b90a,3,40),(0x139e3c3b76f6,3,50),(0x6e7d338150,4,22),(0xca027b7ecb4,10,22),(0x42fcda7ff84,10,24),(0xe0a9bb6313c,10,31),(0x131e7c522062,10,45),(0x24bdae04e54,14,14),(0x43ad0af95c,14,31),(0x2731f2ca044,14,45),(0x56de9407fa2,14,52),(0xe4bef86a01c,14,54),(0x35883b2233c,14,55),(0x14a38429ab0,15,24),(0x963e968a5a,17,52),(0x46653b9da30,17,54),(0x4dfb033a1d2,17,55),(0x3d015234fd6,17,56),(0x7df4d250a4,18,25),(0xbc6d5ebe48,18,29),(0x4c4873b4fc,18,50),(0x35883b2233c,21,54),(0x13c28687ee4,22,26),(0x1e498fa7c00,22,34),(0x153ae131cac8,22,36),(0x48c1dcf71c0,22,48),(0x357e18daa0e,22,50),(0xb77ff8c852,22,52),(0x5be18c28f4a,22,53),(0xb152558788,22,57),(0x27812595140,23,29),(0x103702e23ec,24,24),(0xa5a11072bc,24,31),(0x1037882c208,24,33),(0xb292dfd79cc,24,36),(0x1d957002170,24,45),(0x1ef70ba084,24,53),(0xa881df5fac8,24,54),(0xac453d3ea7e,26,54),(0x6fc453b1fbc,26,57),(0x140d2d6515a,28,52),(0x8208cae9354,29,50),(0x209eef180f2,29,51),(0x1f32948e90a,29,55),(0x12e88978508,29,57),(0x1fd5ea34f4,31,32),(0x2f15a919af8,32,32),(0x293fe7d46ca,32,45),(0x25675ffd17e,32,52),(0x779920c1832,32,54),(0x161ea163bec,33,33),(0xdae2f9f0a2,33,53),(0x12129571d2a2,33,54),(0xed731fd2804,33,55),(0x115f7f1d1150,33,57),(0x20d95f0e6088,36,45),(0x6d88cf47a34,45,52),(0xf39f8ff231e,45,53),(0x1494a4c89e0,50,57),(0xe968275c9d5,54,57),(0x825fa0e54e8,55,57),(0x2db1bcbe0cf3,57,57)]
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
theorem conclusion : AffineWireTree.Solves t5867 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5867

namespace W113Vega13.C00.N5868
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5868
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5868.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x12328884e5b,0x110201000111,[.raw 2 0x35fdfd5 35 0x1390202040196373c365a335a320528181f181d0e1a78181817161602143c0302ed1b]⟩,⟨2,0x2df362adb7a,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,0x27c7553fed4,0x1211011000011,[.raw 2 0x1d75ff5 24 0x7d3632337d2f322d072803273216460e640d04a613012b02]⟩,⟨2,0x147245a89b,0x1211011000111,[.raw 2 0x1d75fd5 22 0x22a0128012701261421141a3c0e0a0d01af11013702]⟩,⟨2,0x283ecc77df5,0x200100111100,[.raw 2 0x3fdf55f 24 0x12b027d3632337d2f322d072803273216460e640d04a613]⟩,⟨2,0x84b1410a58,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110131020c04]⟩,⟨2,0x1bfeaacb40b,0x110101010021,[.raw 2 0x35dddfd 12 0x1390204040130020c020306]⟩,⟨2,0x753c313a07,0x1001010100120,[.raw 2 0x1f777df 27 0x130020c0405380f370a360f330a32052f01281a21021704162d15]⟩,⟨2,0x11e6e163457,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x1b78c25205,0x100101211000,[.raw 2 0x37ddd7f 14 0x1370206040130020c020a020008]⟩,⟨2,0x119e297d77e,0x110101211000,[.raw 2 0x35ddd7f 30 0x323964373232192e0428012714213c200a19141601c8150130020c020006]⟩,⟨2,0x9cdac7f764,0x1001010200111,[.raw 2 0x1f77fd5 30 0x130020c020006323964373232192e0428012714213c200a19141601c815]⟩,⟨2,0xe6ac1391de,0x1001010101120,[.raw 2 0x1f7775f 12 0x130020c0203060139020404]⟩,⟨2,0x1a1013966da,0x110021000111,[.raw 2 0x35fdfd5 35 0x134020a040196373c365a335a320528181f181d0e1a78181817161602143c0302ed1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5868.length) := [(0x888a2a38bc,0,18),(0x7ec38381f4a,0,28),(0x64867e0a0,0,29),(0x13ce8c8c4e39,0,55),(0x1005068efa47,2,45),(0xa8daec63f8b,2,51),(0x16ddd0c2e0b5,2,55),(0x10bdccbba536,3,13),(0x466b253bad4,3,15),(0x49459ec4446,3,33),(0x11343b678ba,3,40),(0xab9a2c546fb,3,50),(0x87c3fd64da4,3,52),(0x2049f75d136,10,15),(0x71fa155218a,10,31),(0x16fa9a7f10b,10,40),(0x3979d4d83b5,10,50),(0x3ad3e298972,12,13),(0x343678cbdee,12,22),(0xb285f806c9e,12,26),(0x8400de563a,13,18),(0x37fd5596816,14,14),(0x105844e3100,14,24),(0x1cce42e1340,14,31),(0x22c7c5df97,14,40),(0x7eab6812df3,14,50),(0x2e6dedbdc16,14,52),(0x5f8eb394c40,14,54),(0x7a05308f949,14,55),(0x480e50773ca,14,57),(0x44f8d7bb390,17,35),(0x67664050146,18,35),(0x4445151c5e,18,50),(0x4445151c5e,18,55),(0x42bc8784ebe,22,22),(0x24b952b4760,22,24),(0x32bd3f1fbe2,22,32),(0x120731f72e,22,33),(0x6a0b1f31756,22,36),(0x4095eb16b36,22,45),(0x4a637834aa,22,50),(0x222a1db6166,22,51),(0xae6691c135d,22,52),(0x8aae08c63c,24,38),(0x4993d8511b,24,40),(0x10001b47ace,24,45),(0x1f9bcc5d2e1,24,50),(0x435b1a59df4,24,51),(0xf3a358e38b,24,53),(0x8090f441a4a,24,54),(0xbbb5f4baac,24,55),(0x2759e0dd648,25,29),(0x3f61c1c0fa5,28,50),(0x4a728df0e4,29,29),(0x1bbaa981d2,29,40),(0x2b85ec19dd2,29,50),(0xba1e62da3a,29,52),(0xba1e62da3a,29,54),(0x4af98c86fe9,29,57),(0x3b32fb57938,32,32),(0x4466c83f9e9,32,45),(0x22ff781075d,32,51),(0x41776a3075f,32,52),(0x66f10d8948,32,54),(0x3abb8a3dafb,32,55),(0xd4952be9d05,32,57),(0x36e9b0076db,33,52),(0xa8406ebad9a,33,54),(0x894066c00dc,33,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t5868 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5868

namespace W113Vega13.C00.N5872
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5872
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5872.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x26a3bdece72cd834,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138020404012c02]⟩,⟨2,0x30e5e6beb058142,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b0201963519317d2c012a0429321632150a0d320a029313]⟩,⟨2,0x4a1f7658da9a69e0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xf4ac87af549098a,0x1001010200110,[.raw 2 0x1f77fd7 29 0x130020c04053605350a31052d01280a2414230a22082104200a001e17]⟩,⟨2,0x1f70939034ad3ed2,0x1001010200111,[.raw 2 0x1f77fd5 16 0x130020c0200060135012c012b020a08]⟩,⟨2,0x9ce56d979399810,0x1010210101100,[.raw 2 0x1df775f 19 0x138020a04053405330221041d021802120a0d]⟩,⟨2,0x10b26dcd210701ba,0x1011010200111,[.raw 2 0x1d77fd5 16 0x131020c020a0202080135012c012b06]⟩,⟨2,0x8d71d61d51c95b8,0x1000210101100,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,0x1bbcfcc0662f7908,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013802]⟩,⟨2,0x28f7970890521508,0x1001010100020,[.raw 2 0x1f777ff 20 0x13302012a01290128012701265a21141a01af0f]⟩,⟨2,0xb15c5dbe0d93a8,0x1011011200011,[.raw 2 0x1d75ff5 25 0x1963519317d2c012a0429321632150a0d320a029313012b02]⟩,⟨2,0x1596ede67cf32d88,0x111021000011,[.raw 2 0x357dff5 8 0x12c020138020404]⟩,⟨2,0x54dc66d5710faa,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013302]⟩,⟨2,0xa5ffd48b9c20518,0x100100121100,[.raw 2 0x37df75f 8 0x12b020132020004]⟩,⟨2,0xd589f51a24d3822,0x111201000011,[.raw 2 0x357dff5 12 0x1360131012d060138020404]⟩,⟨2,0xa060da10b3ca340,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,0xf54d37106e29592,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1350209040134020a04]⟩,⟨2,0xdcdecc6e76762ea,0x1001120111000,[.raw 2 0x1f5f57f 29 0xf3805370536053505330531052b041d0218040d14030f170134020a04]⟩,⟨2,0x2520e44e7497d460,0x1001210110000,[.raw 2 0x1f775ff 16 0x138013601320131012b0a012d020004]⟩,⟨2,0x6249f4bb12a303c,0x1001210110001,[.raw 2 0x1f775fd 12 0x13801360131020408012d02]⟩,⟨2,0xb6f1762a546b02,0x1001120110000,[.raw 2 0x1f5f5ff 18 0x138013601320131012b0a0134020a020306]⟩,⟨2,0x106803ae4813d4,0x1011010201011,[.raw 2 0x1d77f75 22 0x131020c020a0203080136013501340130012b020a0c]⟩,⟨2,0x27b2db0a8f746542,0x110101211001,[.raw 2 0x35ddd7d 29 0x53605350a31052d01280a2414230a22082104200a001e170130020c04]⟩,⟨2,0x1107fa73767a8cc0,0x110201001111,[.raw 2 0x35fdf55 16 0x12d0200040138013601320131012b0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5872.length) := [(0x24b3dcad4c8dc01c0,3,13),(0x227267964b8267ec,3,24),(0x2ef714c0eafb13b0,12,13),(0xb0f5e555daa6168,13,13),(0x4045a763a27f100,13,14),(0x68ac6d7549563a92,13,54),(0x1fdfb4261a88cac0,14,14),(0x2d7537ca94250178,14,45),(0x5d0a540c805bde8c,14,51),(0x2bbab8a0459ff41e,14,52),(0x12bea5f04d5f6892,15,43),(0x6d4aa718f2f9e70e,15,56),(0x2d32f8a0307c1350,17,29),(0x3d0da91ca4d6a6dc,17,51),(0x732f2b226c75d5b2,17,53),(0x13680864dd53cc0,18,26),(0x56cdb514bff259e2,18,43),(0x2cdc785058190274,18,55),(0xab14ec06dd143da,19,53),(0x16b32817071bb952,20,55),(0x355bccde5f7ae5ea,20,56),(0x44148cda0df9d00e,21,49),(0x15e49724d37cee42,21,56),(0xb3d33634649ff94,22,22),(0x4184de4de384088c,22,33),(0x1d93f78fe1c0bef2,23,49),(0x12b6e915fcfc7e40,24,24),(0x25a6343e70655a28,24,33),(0x129660a383560ee1c,24,51),(0x66ade80fb6987f16,24,53),(0x8c12316ef66d585a,25,54),(0x26861ccf4792fea8,26,26),(0x6f3252d7ec794ac4,26,43),(0xaa9f5bc441d4794c,26,51),(0x5863a1e758830f48,26,54),(0x1a5628176d24b538,28,29),(0x1f8bd38dd3d4c260,28,53),(0x43589d9153a98f0,29,29),(0x2a656bb3be9f6a04,29,33),(0x110fcfd07df0a17a,29,45),(0xa7c45d97a5db45a,29,47),(0xa0bb80098317ebe8,29,48),(0x7abc83d3397cdfe,29,55),(0xcd9e31917741be8,32,32),(0x19a2ec0687a0a52e,32,48),(0xa300cd540290f700,32,56),(0x6fce5410a560dd10,33,43),(0x7c83907822ea01e8,33,45),(0x840e6d6c8a5b9928,33,54),(0x3d24d03828d60460,33,56),(0xcdf4c280a8541bf,38,43),(0x259e80459b9298,38,51),(0xcb4f1edf44d5324,38,56),(0x3ebf737f34e3574,39,55),(0x35e06d517a1e83a,40,43),(0x8cb1037cabc6a5c,40,52),(0x14c20a9ac34a11b0,40,54),(0x13303b17f3f3b402,40,55),(0x9b9eaf2995529f6,41,53),(0x366ea62a912623a,42,53),(0x3879990f8cc33c3,42,55),(0x83fd56c84d44866,45,48),(0x18869239d417eb9f,47,47),(0xa84ad96c8f17fed0,48,48),(0x3b2b91b3cf5071f4,48,53),(0x44ae8b40fba7427e,50,51),(0x908b8adc03426496,53,55),(0x4af70f9b4aa348e1,55,56)]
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
theorem conclusion : AffineWireTree.Solves t5872 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5872

namespace W113Vega13.C00.N5873
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5873
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5873.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,660,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x32768,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1cca8,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1350209040134020a04]⟩,⟨2,47389,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,28298,0x1011010200111,[.raw 2 0x1d77fd5 33 0x133020a02020200080a3819350a34053305320a31052f0f2d1e2b012802202817]⟩,⟨2,0x1ec7e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x357e6,0x1001010101120,[.raw 2 0x1f7775f 27 0x5350a330530052d052b021a02180216040e140314150138022404]⟩,⟨2,0x25909,0x110101010021,[.raw 2 0x35dddfd 27 0x13802240405350a330530052d052b021a02180216040e14031415]⟩,⟨2,12295,0x110101011021,[.raw 2 0x35ddd7d 12 0x13802240203060130020c04]⟩,⟨2,12634,0x110101211001,[.raw 2 0x35ddd7d 29 0x53605350a31052d01280a2414230a22082104200a001e170130020c04]⟩,⟨2,17707,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,28301,0x1001010110021,[.raw 2 0x1f775fd 10 0x131020c020406012d02]⟩,⟨2,29039,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5873.length) := [(0x96e4a,0,0),(69894,0,1),(69382,0,2),(69216,0,3),(69968,0,4),(69856,0,5),(69985,0,6),(69640,0,7),(69882,0,8),(69961,0,9),(69241,0,10),(69779,0,11),(0x4be956,0,12),(39343,0,40),(0x3700a,0,43),(0x129077,0,55),(34858,1,1),(69920,1,2),(69950,1,3),(69804,1,4),(69838,1,5),(69717,1,6),(69806,1,7),(69834,1,8),(69751,1,9),(69873,1,10),(69767,1,11),(69880,1,12),(34903,2,2),(69262,2,3),(70086,2,4),(69920,2,5),(69697,2,6),(69564,2,7),(70016,2,8),(69757,2,9),(69343,2,10),(69697,2,11),(69413,2,12),(34845,3,3),(69682,3,4),(69688,3,5),(70151,3,6),(69880,3,7),(69618,3,8),(70163,3,9),(69319,3,10),(69795,3,11),(0x1844c7,3,12),(0x23e96,3,22),(22839,3,40),(0xdbbc9,3,51),(0x1081a4,3,55),(34887,4,4),(69807,4,5),(69671,4,6),(69734,4,7),(69861,4,8),(69629,4,9),(69953,4,10),(69803,4,11),(69755,4,12),(0x1fb83,4,54),(34893,5,5),(69724,5,6),(69748,5,7),(69811,5,8),(69699,5,9),(69839,5,10),(69802,5,11),(69701,5,12),(34943,6,6),(69977,6,7),(69654,6,8),(69864,6,9),(69988,6,10),(69848,6,11),(70045,6,12),(34917,7,7),(69694,7,8),(69933,7,9),(69679,7,10),(69823,7,11),(69835,7,12),(34941,8,8),(69645,8,9),(69889,8,10),(69802,8,11),(69745,8,12),(34909,9,9),(69990,9,10),(69840,9,11),(70016,9,12),(34644,10,10),(69790,10,11),(69497,10,12),(34905,11,11),(69817,11,12),(34815,12,12),(0x28016,12,22),(0x13e98d,12,24),(0x25ee0,12,52),(0x17e58a,12,53),(0x28d8a,12,55),(16288,13,49),(0x24ca0,14,22),(0x246c5,14,53),(0x6da35,22,35),(1541,22,40),(0x7ec47,22,43),(0xe5d1b,22,51),(37573,22,52),(0xd52e2,22,53),(0x4beac,24,34),(0x171212,24,35),(0x4d628,24,36),(29756,24,40),(0x20a0b,24,43),(90557,24,45),(0x515d3,24,49),(0x40356,24,51),(69228,24,52),(0x48eae,24,56),(0x2aacc,26,52),(0x32710,26,53),(0xb9888,29,36),(0x75b7a,29,52),(0x21dfc,29,54),(0x378ad,32,43),(996,33,40),(0x7bd4e,35,53),(0x20475d,36,43),(0x80d0c,36,45),(0xac6cf,36,48),(0x1171b8,36,54),(0xe858b,36,55),(7584,40,43),(27817,40,56),(46236,43,43),(96466,43,49),(0x22975d,43,53),(0x145c41,43,54),(9438,45,48),(0xdd7b7,45,55),(64831,48,53),(0x224b4,49,50),(0x24b59,49,51),(0x3e1fb,49,52),(0x1758be,49,54),(0x135d28,49,55),(0x12fed1,49,56),(0x1dcfc6,50,54),(0x63e4a,51,52),(0x999c4,51,53),(0x26ca2,52,54),(0x1236c6,53,53),(0xea45b,53,54),(0x547a1,53,56),(0x4562c,54,54),(0x26cbb,54,55),(0xe5f2e,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(92139,![1,2,-1,1,4,-2,-2,1,-2,-1,-1,1,1]),(310,![7,18,-14,7,40,-19,-19,9,-16,-14,-10,6,9]),(0x25222,![0,0,1,0,0,3,-1,-4,-4,1,-2,3,3]),(324,![9,0,32,-40,21,14,-27,-22,24,-26,4,-3,-19]),(2067,![40,-7,29,31,-10,-2,-13,7,-5,-14,37,2,22])]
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
theorem conclusion : AffineWireTree.Solves t5873 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5873

namespace W113Vega13.C00.N5875
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5875
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5875.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2a6a19a719585225a746,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404012c02]⟩,⟨2,0x6a72789aaf60c0cd25d6,0x200100111100,[.raw 2 0x3fdf55f 24 0x12b027d373233322d7d2c072803273216460e640d04a613]⟩,⟨2,0x137dbe528341618cb86,0x1211011000011,[.raw 2 0x1d75ff5 24 0x7d373233322d7d2c072803273216460e640d04a613012b02]⟩,⟨2,0x42c160defb56cedfd9ae,0x111021000011,[.raw 2 0x357dff5 8 0x12c020138022404]⟩,⟨2,0x678c4886d5b7c4fdd50e,0x1002010111100,[.raw 2 0x1ff755f 10 0x1380201360131012d06]⟩,⟨2,0x34ac2c8609f699c4f732,0x1001010200110,[.raw 2 0x1f77fd7 32 0x130020c042337233546310129082846234622422134200a16140a460001eb19]⟩,⟨2,0x145f788a988ae3b998ae,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013302]⟩,⟨2,0x52b60dfe5b4c0f4d6db8,0x1001010200111,[.raw 2 0x1f77fd5 16 0x13302020200060135012c012b020a08]⟩,⟨2,0x134c821c2d48a6e5b904,0x101021000011,[.raw 2 0x377dff5 10 0x12f0201380224020a06]⟩,⟨2,0x646b41fdfe726c09aa,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d0201330204020006]⟩,⟨2,0x6c540d3a9e5ad1c3e3c,0x1001010110021,[.raw 2 0x1f775fd 10 0x1330204020006012d02]⟩,⟨2,0x1d549c71f7cdd48f532,0x1011011020011,[.raw 2 0x1d75ff5 8 0x132020004012b02]⟩,⟨2,0x8fbff358d4427e3630e,0x1001012110001,[.raw 2 0x1f775fd 16 0x1380136013501340131020a0c012d02]⟩,⟨2,0x17b2265eb136a1955552,0x1001210110001,[.raw 2 0x1f775fd 12 0x13801360131022408012d02]⟩,⟨2,0x88f6270c5b530ff9fb2,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1350209040134020a04]⟩,⟨2,0x1f30e05a6f010dec4f4c,0x110101211001,[.raw 2 0x35ddd7d 32 0x2337233546310129082846234622422134200a16140a460001eb190130020c04]⟩,⟨2,0x27dd5e9276f84d4273f6,0x111201000011,[.raw 2 0x357dff5 12 0x1360131012d060138022404]⟩,⟨2,0xb14aacc99d247d6c2d8,0x100101211001,[.raw 2 0x37ddd7d 33 0xa37193514342331192b02280a2310210820021a08120a004b190130020c020a06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5875.length) := [(0x2ebe2afb814f1071b83c,0,40),(0x3d6807fdece10cd283754,3,13),(0x8d49f760020835907504,3,26),(0x84b826e22ef8a7886c00,3,33),(0x2f666c366ba40c3cce0,10,31),(0xd0d3980e8b39fc02646,10,38),(0x1bd08b87b673065a8c98,10,42),(0xbc9be7d1ff96c65ee40,13,29),(0x1474627e7ad8721bc1cc4,13,54),(0x6bdac87de07c7b9076b6,14,45),(0xca0dd5c5369cda85752a,14,49),(0x50288c8aeb21225bcc0,14,51),(0x57f101af42b7e15877dc,14,52),(0x8df34a3f459b39ad906,14,53),(0x106d798aad34016d5674e,14,55),(0x3bc658240b78369b657c,15,22),(0x53fa63132febd532e35c,15,43),(0x119ef38d8c7949cd5c5a,15,53),(0x937750b510554dcd9f88,15,55),(0x14505e9323ae9ec4e2e4,16,24),(0xba939168567bf8fca8e2,17,53),(0x6fda2aab91cc40749406,18,49),(0xa8cea266bda4e7de4cc8,18,56),(0x3af977552e85e712b440,20,24),(0x34a08d05d3012b22f198,20,36),(0x1582dad16562a10831c0,21,22),(0x135f8082ccad250dd94,21,45),(0x41c967fca2c1c1fbc332,21,55),(0x5f716e727ef89ece9c24,22,24),(0x9528189c942c85c7c6c,22,25),(0x2f583f50772af5590e9c,22,26),(0x9e53ec4ccd26ddc92004,22,33),(0x7c03be9097ad5f2806ea,22,50),(0x39f91752c90e68f47d60,22,52),(0xeb2266b33d42d464a60,22,53),(0x104944a6552488c934110,24,36),(0x411b565a2014e395350,24,40),(0x5f727696636a0aa39254,24,49),(0xb649d372f34ed16667aa,24,53),(0x21969981efec38314588,26,29),(0xc8b856c04c81db524882,26,51),(0xcd30c7464e7ad8caab72,26,55),(0x805348b4c2e709e82a5e,26,56),(0x49d0830ce127266f1d90,27,45),(0x895ac3d879b082733f98,27,49),(0x63789720b259a765a40e,28,49),(0x8a838291421b32b21600,29,29),(0xa03db0f30846e328067c,29,51),(0x17ec0924fed0cb941eb02,29,53),(0xec1f160abd3e7403699c,29,55),(0x71f4b7b025414067ba90,29,56),(0x1ca4abc6e569572b6644,31,54),(0x29224f2c4850ae9f53a0,32,32),(0x97f4fdf3f07e181b96a,32,40),(0x133987445ec50f757f6,32,53),(0xf47ecae5a83945a32622,33,43),(0x26e25ad79cc8cabcc56c,33,51),(0xc9c8667c9b24867e9e68,33,55),(0x1a2d561274b1c2e5ea9b,38,45),(0xcba5af8b43c002cad7,40,43),(0x4c1a26b5dbc1f59777c,40,52),(0x1450a7abc249a36f0ce5,40,54),(0x730a263a9bce405b963,42,53),(0x21caa9f5d940cfb81e9,42,55),(0x60a2463de693d52f2223,43,43),(0x10686dd0bff3231acf3a8,43,53),(0xc8f2e2962354205cd4c5,45,52),(0xc05d8d964307bb499e7a,47,47),(0xcffc861d1e3ec66d04e1,48,48),(0xb6da58682a3b0c1c5908,48,51),(0xe159cecb3bb2ab455ea1,48,55),(0xe6cb8ef68c214e4febae,49,54),(0x156bfdfd0e838b33623a,50,55),(0x127cb2473d082dd2de053,52,54)]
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
theorem conclusion : AffineWireTree.Solves t5875 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5875

namespace W113Vega13.C00.N5876
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5876
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5876.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x8c78c3d3c58daa155a,0x200100111100,[.raw 2 0x3fdf55f 24 0x12b027d373233322d7d2c072803273216460e640d04a613]⟩,⟨2,0x91e00d6c7129a9548,0x1011011200011,[.raw 2 0x1d75ff5 26 0x4b381932192e0129032801270a201e1928161e1501c815012b02]⟩,⟨2,0x30d39c055eae1b27f6,0x1211011000011,[.raw 2 0x1d75ff5 24 0x7d373233322d7d2c072803273216460e640d04a613012b02]⟩,⟨2,0x4d6bd21643a247398e,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x78283418c9a1e853c,0x1001010100120,[.raw 2 0x1f777df 23 0x130020c040538053505310421021d020f020d14030f11]⟩,⟨2,0x43ea03ade49d929daa,0x110101010021,[.raw 2 0x35dddfd 27 0x13802040405350a330530052d052b021a02180216040e14031415]⟩,⟨2,0x1a656b55cd0a6f8b6,0x1001010200110,[.raw 2 0x1f77fd7 27 0x130020c0423380535053102280a230a22062110200c1a0a003715]⟩,⟨2,0x35760a7e2e7e2186fe,0x1001010200111,[.raw 2 0x1f77fd5 33 0x131020c0202061438053523330f320531142b02280a230c2116200a0a1e034619]⟩,⟨2,0xb2a4eb7141a3e4c16,0x1011011020011,[.raw 2 0x1d75ff5 8 0x132020004012b02]⟩,⟨2,0x148a08756b58f5ac3c,0x1001010101120,[.raw 2 0x1f7775f 27 0x5350a330530052d052b021a02180216040e140314150138020404]⟩,⟨2,0x88aa97119d4bdae70,0x1001010110120,[.raw 2 0x1f775df 12 0x13302040202060138020304]⟩,⟨2,0x2056f98adfda2b1c94,0x110101211000,[.raw 2 0x35ddd7f 33 0x1438053523330f320531142b02280a230c2116200a0a1e0346190131020c020206]⟩,⟨2,0x67b05032e89028db38,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x36a92f5001708e262,0x100101211000,[.raw 2 0x37ddd7f 35 0xa382835143305320531232f2d2b012806210e20020d14034b190133020a0202020008]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5876.length) := [(0x2fcfbc6daea4470283c,3,13),(0x68b65ecf055a055580,3,15),(0xc91f6647975b855668,3,26),(0xd09f9054ba8232d5ec,3,31),(0x29a53758d5b9d4edfe,3,38),(0x134a03513af1ac770f8,10,31),(0x1fbef718c581a98b90,10,40),(0x263b74edd5649b3158,13,13),(0x1f4f01046ee217dc60,13,29),(0x55fba0a17fc984daf0,13,47),(0xeafe035d518c05b946,13,54),(0x3ad8e16a43cabba40,14,14),(0x428bcf013a1d879d30,14,24),(0x6895f442692aee325c,14,31),(0x2c14ee09caf21658a,14,38),(0x301a4f54f51c02846,14,39),(0x909df10fe6025783b2,14,51),(0x4c2f896b40d3c135ca,14,53),(0x42d2eeddd25192d4b0,14,55),(0x1472cf998511615ae0,15,22),(0x72ffc61367f3ed718,15,24),(0x32e7a4586b704b134,15,33),(0x9c0dbed187b9ee8290,18,35),(0x22ae984c78f5cd44e2,20,50),(0x38e39dc5302bca37aa,21,48),(0x5ea64e695d92198c08,22,22),(0xfa5ece774a87ea7ec,22,31),(0xdeebe529131ee43e4,22,50),(0xd0e24ce4db612976f2,22,52),(0x3dc79f595ac45d5e68,22,53),(0x7598320f7317950ce8,24,32),(0x11db431e5a9665ec58,24,38),(0x15fa9d8e4a282a9aac,24,40),(0x2dc15c784100a8cdf2,24,45),(0x1649d24f76a68f07a34,24,51),(0x33cae6c1a240de16d6,24,53),(0x6d027c303bb916a524,24,55),(0xce41a3f9e9a73c94e0,24,56),(0x17ba6a7d655db65504,25,54),(0x89cd568c4bac12728a,26,43),(0x56789e2ca6dd15b6c,26,51),(0xbeacaba95fffe205b6,26,53),(0x11a0e6563d1630b294,28,49),(0x1050775f48e2ba8ff8,28,52),(0x59473ad0dfd9519770,28,53),(0x1c6855a253299a828,29,29),(0x41cd8e77945e64670,29,40),(0xc243487016df88061c,29,49),(0x5373e6a8a1bf621544,29,50),(0x417881b1f5073be842,29,53),(0x283f5834bf10b1dfa,29,54),(0x2de7f77675259f9610,29,56),(0x95c347a9ff32f4d9a,31,52),(0x8f0cafceca3cc7addc,32,32),(0x2200c2e7762da2612,32,39),(0x1db9fba0b60fbe776,32,40),(0x173c74a34ae2c7536a,32,45),(0x239ad036f68b16a868,32,49),(0x466655adf9d9467f5c,32,53),(0x1b1422bd01b6e8a2e86,32,56),(0x5d30fa648fa6cb5ce,33,40),(0x50f186724d4296a044,33,51),(0xde4ad6be6f63ca8438,33,55),(0xec760c30ac0cae4518,33,56),(0xb4d5691f6089bb7e,39,50),(0x5cb3bda8e003e8b43,40,43),(0x2eda5fbb651d111d3,40,44),(0x2ebd836fe3c037004,40,50),(0x20cc5653aea9cc8f,40,52),(0x1ccc3b1a2c3fc8d99,40,54),(0x71f70a7cb8688c4a04,43,43),(0x1333034872a3ff6183,43,52),(0x99f3df1c26312c6975,48,53),(0x324603513f4ac19313,50,54),(0x1bd100c573fd92746b,50,55),(0x56f13d108a05fa71a,51,54),(0x828d5be99651362774,54,55)]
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
theorem conclusion : AffineWireTree.Solves t5876 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5876

namespace W113Vega13.C00.N5880
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5880
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5880.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x46fc91befe27754,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139022404012c02]⟩,⟨2,0x650189bd498262,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3ebdff0badecbe4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x29adba6777bb05c,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1350209040134020a04]⟩,⟨2,0x1b5c3e4f2699c50,0x1001010200111,[.raw 2 0x1f77fd5 40 0x1e371e341e33012a0a1a0c16550d0a360f35053405330a2d0f2b01280a230420061d020d280a2319]⟩,⟨2,0x3a9b566a16e879e,0x1001010200110,[.raw 2 0x1f77fd7 50 0x193819370f36053432330a300f2b0220041a02110410080e551905350531052d01280a2414230a2206210420021d14001e17]⟩,⟨2,0x16e20354518b5a,0x1001010110021,[.raw 2 0x1f775fd 21 0x537053505330a310221021a020f040d0f11012d02]⟩,⟨2,0x31c45bfe0e71fc2,0x101101010021,[.raw 2 0x375ddfd 21 0x53405330221041d021802120a0d0136020c020a06]⟩,⟨2,0x24b1195a9774100,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13902012c022404]⟩,⟨2,0x1dea9ebf18dbd74,0x1011010200111,[.raw 2 0x1d77fd5 44 0x53705340533021d04160215020f0a0a0f110a361e35053405330f2f0a2d1e2b01280a230420061d020d3219]⟩,⟨2,0x3bd52ee99be09a0,0x111021000011,[.raw 2 0x357dff5 8 0x12c020139022404]⟩,⟨2,0x7e4d3e617451da,0x110101001120,[.raw 2 0x35ddf5f 21 0x12d020537053505330a310221021a020f040d0f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5880.length) := [(0xe492cf21f979dbc,0,24),(0x159f487753b6996,0,40),(0x2d3fb32cc849de18,3,13),(0x11712f7af3f59464,3,26),(0x106163628ac190,3,40),(0x3a08e1ecf7071bc,3,57),(0x24ebe8f397eccf1e,9,53),(0x4e354ad9b9bebc0,10,24),(0x775083c7e4ba48,10,32),(0x26fdbf1fdee36c00,10,36),(0x77f584e408616e6,10,54),(0x1d5d1a10cff29030,12,13),(0x1d08932b951de128,12,26),(0xe2863b5eb1b74e4,12,33),(0x52648ab0b75fb38,13,29),(0xc2e13572d0de04,13,43),(0x38078c7cd485ebc,14,14),(0x55ebe38e6cb8108,14,45),(0x10d5eab7db816dc,14,52),(0x1ecf0438e53796c,15,24),(0x1a4012eabc5fd0c,15,36),(0x217caa2f3f23184,15,43),(0x5542465fb6332b8,15,54),(0x427060ae725b494,16,55),(0xb73272439e7bcb2,17,53),(0x59382935f550ba,19,55),(0x58f14ce9901aade,20,54),(0x268ccda0af1a6b8,22,22),(0x86ac82d97928a88,22,53),(0x5235581b8e6ad54,22,54),(0x2975fe032d58502,22,55),(0x24b2a6e07c86c8c,24,24),(0x5296eefb87c26d4,24,29),(0x3bb23b1851e4bcc,24,33),(0x13395da51122ca1c,24,36),(0xb89757599c62e42,24,49),(0x51a6ccc25a898a,24,50),(0xe96f645ad29cc6c,24,53),(0x348a83e53f09cec,26,43),(0xdb7ba49e3e1d5a,28,53),(0x13ae6278a9e4b92,28,55),(0x1a3cc96a253eb30,29,29),(0xbc106282e2f606,29,43),(0x78e805b24dd2c56,29,49),(0x1c604373f487064,29,51),(0xbf613058b82e754,29,53),(0xdbc10ea99b1f86,29,55),(0x5fe33027246541e,29,57),(0x90c13968dbce3c,32,40),(0x412549ac69a463a,32,45),(0xc5d8dd4f963982,32,55),(0xb8fb4905c1e6770,33,36),(0xa92342f18d2c554,33,49),(0x50a7d3e8e6dad4a,33,51),(0x5472041453c0f30,33,55),(0x804406ffdbf83d0,34,55),(0x1bcd3701a9183dbc,36,45),(0x4df484479421d,40,40),(0xe1ae450bf6894e,40,54),(0xacee888d76c6d4,41,55),(0x794ed6895d4fd69,43,43),(0xcd067fff7b27933,43,53),(0x160c8f0351efdaac,45,45),(0x8ea884bb0c49790,45,49),(0x13dc4769689c8e58,45,52),(0xebab776bf49de35,45,54),(0xbb5e49f13070c3,47,47),(0x191eceb6199c9cf0,47,49),(0x19ac1aec1ca25ba,48,53),(0xa936f5758d2ff48,49,52),(0x79b7c55af67b334,49,55),(0xf409e979ddd6210,49,56),(0x55897177f53e847,49,57),(0x11005fe8886f24d0,51,51),(0x5060b3d0c3ad6e4,51,52),(0x195d9d89067cce7,51,53),(0x243f24df5b173f46,51,57),(0x21d3ac012dcafce,53,55),(0x80fd6271a2c3709,53,57),(0x15553a7a09528b22,54,55)]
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
theorem conclusion : AffineWireTree.Solves t5880 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5880

namespace W113Vega13.C00.N5881
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5881
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5881.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x217a0e86b4efc1bb3a0,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b020f3919330a2d0128041f04160412100e0e0d0a034b15]⟩,⟨2,0x67ee0fc22fed3184a0,0x1001010101120,[.raw 2 0x1f7775f 25 0x5360a33052d021a021802160211020e0a0314130139020404]⟩,⟨2,0x2578761a765ff1dffc,0x1011011000211,[.raw 2 0x1d75ff5 8 0x138020004012b02]⟩,⟨2,0x71c12e1d69afb7219e,0x1001010100120,[.raw 2 0x1f777df 44 0x193819370f36053432330a300f2b0220041a02110410080e55190539053505310421021d020f020d14030f11]⟩,⟨2,0x8d6b362dc2d6ed07d8,0x1211011000011,[.raw 2 0x1d75ff5 25 0xf3919330a2d0128041f04160412100e0e0d0a034b15012b02]⟩,⟨2,0x21a50ce621af569fca,0x1001010200110,[.raw 2 0x1f77fd7 53 0x193819370f36053432330a300f2b0220041a02110410080e551955390a3714351e31412b08283c233221222016191a16040f01d219]⟩,⟨2,0x5eb929fed7820a6834,0x1001010200111,[.raw 2 0x1f77fd5 42 0x1e371e341e33012a0a1a0c16550d0a390a360a350f33052b012802211020061d0216020f040d14032d1b]⟩,⟨2,0x4f967a1aa1cb8c9398,0x1001210110100,[.raw 2 0x1f775df 39 0x1af3902c53701af34323301af3232316430032907260a200a1d01b418460f04d81b0139020304]⟩,⟨2,0x36fe031f7fe04eb986,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,0x2cb86c281c16caf296,0x1001010110120,[.raw 2 0x1f775df 29 0x5380a370f330f320a30142b0421041a0419040f040e23170139020304]⟩,⟨2,0xa77af923359efac8c4,0x110101010021,[.raw 2 0x35dddfd 25 0x13902040405360a33052d021a021802160211020e0a031413]⟩,⟨2,0x46c382d1fdfc701d0,0x110101011021,[.raw 2 0x35ddd7d 44 0x539053505310421021d020f020d14030f11193819370f36053432330a300f2b0220041a02110410080e5519]⟩,⟨2,0x35171f4d9707993ac,0x100100121100,[.raw 2 0x37df75f 8 0x12b020132020004]⟩,⟨2,0x45667cda65663d5260,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020004]⟩,⟨2,0x3490050acc897bbe50,0x1011011200011,[.raw 2 0x1d75ff5 26 0x4b391932192e0129032801270a201e1928161e1501c815012b02]⟩,⟨2,0x1a5eb2aa4701f51c84,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1350209040134020a04]⟩,⟨2,0x420e032f53004cf10,0x100200111100,[.raw 2 0x37ff55f 17 0x12b020f390532041802170216020e0a0d]⟩,⟨2,0x1be3614cdd356623c,0x1001010110021,[.raw 2 0x1f775fd 21 0x537053505330a310221021a020f040d0f11012d02]⟩,⟨2,0x2a7a42a766fceaa73a,0x101012000111,[.raw 2 0x3777fd5 21 0x53705360f2f022102200218040e0f0f0135020a04]⟩,⟨2,0x1e6a81c2be25bb39e6,0x110101211000,[.raw 2 0x35ddd7f 42 0xa390a360a350f33052b012802211020061d0216020f040d14032d1b1e371e341e33012a0a1a0c16550d]⟩,⟨2,0x26acd6bc742ef1442,0x100101211001,[.raw 2 0x37ddd7d 39 0x5f39143702a23501fa3402a23102c52b1428782301a2211e200e1916165c1205ee1b0138022204]⟩,⟨2,0x1a2c6bf19dc81e76a2a,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5881.length) := [(0x3e74fc3be9eca50f124,3,13),(0x16ef1d564a33fae2080,3,17),(0x5bba16d612d707ef814,3,26),(0xf3bc9037fb9a56cd4,3,38),(0x3471538537b4c89f82,3,40),(0x4d5bb65d277bd9b4e4,10,16),(0x176c7fbb67254ca6c38,10,31),(0xf7dafd45c32686155a,10,40),(0x27ae89aa334ddc9c6a,10,42),(0x33c12eeb97f83e2a980,12,13),(0x5ced4479d3d442a9a4,13,13),(0xe728facdef82aada34,13,29),(0xb4fbb23d424f2d6d60,14,18),(0x48d5f8e0d6c6d87ae4,14,24),(0x1cb51943ebd01469ed4,14,31),(0x187cdfbd8108213066,14,40),(0xb61513bdebeb6d675c,14,53),(0x8bb22ec3a24168adbc,15,24),(0x582606285ed8604b84,15,33),(0x1c22a67ba4e8f24177c,15,43),(0x855b281bfbc7f56b0c,17,43),(0xa822cc4896a56226f6,18,43),(0x27038161fc95c1f648,20,52),(0xac9cc4877b17ce9316,20,54),(0xe3e846274c6e40ec06,21,55),(0xd97bf79f8dd9059f20,22,22),(0x64e8208e5168606d4,22,31),(0x43bf6a78c6d6a1e428,22,32),(0x2134a41c095780d8cb0,22,52),(0x4ea3c1a55478669c90,22,54),(0x10e5a444c4fb935e550,22,57),(0x10cab096bc3ea17f350,24,32),(0x229db4a32d2616ada2,24,38),(0x5226a95241a1eb90d2,24,40),(0x2f11088b04e05255a2c,24,51),(0xe5d494426f219b87b0,24,53),(0x404b90fa4a1153e737c,24,57),(0x186b678194ba320bb6a,26,53),(0x614592d57f3b522140,27,54),(0xb7af04c5332e535b64,28,32),(0x36ffc2e3aec6488dc9e,28,53),(0xb6442c715193ebfde8,28,54),(0x607dc36db9ef270b88,29,29),(0x25834122616e3c583a,29,40),(0xee986d359c9f4f87a4,29,47),(0x5e3be48f18ee5567c4,29,49),(0xe2d97c73349e66eea8,29,50),(0xb27c902441c3d984a4,32,32),(0x9eba8e97802e3bfdc,32,40),(0x2b16ec89e74ff187d8,32,49),(0x887f58485237b32bc6,32,53),(0x5162c7549448843a648,32,54),(0x332f66410f090041420,32,55),(0x3bacd315cc99311deb2,32,57),(0xf93b1f0d595cd61ac,33,40),(0x15919305db8b001bfa2,33,51),(0x72978ff1aac7a5083a6,33,57),(0x25b82b2dccd3f66b6c,38,54),(0x44e806082729ac4145,39,56),(0xdb1478ce811343c4e,40,43),(0x2cdb015c249b07547a,40,44),(0xcefc0d32512125a8,42,54),(0xd89680429ebf5ecaf,42,55),(0x4dd779ac64cf5addc,42,56),(0xb7f633992efdb89ef6,46,55),(0x2fcd1a1b9bf0285c8f5,49,49),(0x427c9b66a2c0968eb24,51,55),(0x936796527e24e60d4e,52,55),(0x7ec0d93a30c7316965,52,57)]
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
theorem conclusion : AffineWireTree.Solves t5881 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5881

namespace W113Vega13.C00.N5882
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5882
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5882.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x662d418f7dd93ffcc,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1350209040134020a04]⟩,⟨2,0x193f860026ed5f5130,0x1001120111000,[.raw 2 0x1f5f57f 32 0x32380f353233233202280a1f0a1d2e180614020d140c3203018c190134020a04]⟩,⟨2,0x351a36aff210b86c38,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x23863049e23554b856,0x1001010100120,[.raw 2 0x1f777df 40 0xf370f36143305320530052d0211020f060e23130a3805350532052d0221021f021d0216020d0f13]⟩,⟨2,0x68564ecf98f2ba6ee,0x101101010021,[.raw 2 0x375ddfd 21 0x53405330221041d021802120a0d0136020c020a06]⟩,⟨2,0x17efb98fa0f555b8f4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x9fe2c1f9121dadd64,0x110101010121,[.raw 2 0x35ddddd 33 0x143714340f330532142410210620081d0215040f020e020d140a321b0133020304]⟩,⟨2,0xcd41d27ea7f02b7fa,0x110101011021,[.raw 2 0x35ddd7d 40 0xa3805350532052d0221021f021d0216020d0f130f370f36143305320530052d0211020f060e2313]⟩,⟨2,0x2d75001dd7dc7bb22,0x100101211001,[.raw 2 0x37ddd7d 42 0xa38053505340220021f021c0219021214110a3705360f3305320530052d02200216020f040e1e0a1917]⟩,⟨2,0x16c60029b42617fe40,0x110021000111,[.raw 2 0x35fdfd5 32 0x134020a0432380f353233233202280a1f0a1d2e180614020d140c3203018c19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5882.length) := [(0x6077eac7853a86140c,0,29),(0x11343a5131e8aad8780,3,13),(0x548eb82b2c9e2567b4,3,33),(0xc127c782a155df2670,3,50),(0xa6c00ee43f93b51788,10,31),(0x9cca8491ba2e7bd6,10,38),(0x2898ed85ef0366822,10,39),(0xbe57fe8a391c20818,10,40),(0x1ab7edcac6647f19ac,12,13),(0x1eccdfcbac4ade6420,12,22),(0x2fcaccc07977809d14,12,26),(0xe0dd037e06c82cc6bc,12,33),(0xd443d95e1f29b926,13,56),(0x1b1ad2311639628878,14,14),(0x131120b218acbbe78,14,22),(0x15934886eec40e1386,14,51),(0x5738635733b6dc70c,15,22),(0x116a666927553fe40,17,55),(0xc6c5fae6f35e8f00,21,55),(0x3a948a59f44799728,22,22),(0x3358a43a70ba752bfc,22,24),(0xe835a479705b10c22,22,50),(0x7440a5da3f07589a0,22,52),(0x14f6abcb6da663a38,22,53),(0x40fbde4b795efee78a,22,54),(0x15bd4b94e49c4737de,22,55),(0x61440c00b0c8ae614,24,24),(0x307b0fc1eba70f0a2c,24,29),(0x121c13def46eb2ed478,24,36),(0xb6c5e31e9e521d8e,24,40),(0x545d88a81679eb2004,24,50),(0x840ba6dc6eda3ab0e,24,51),(0x2b322b46ebc860da00,24,53),(0x713e50c9c9e44decf2,24,56),(0x16b2f83c6d82645bc,25,55),(0xe867d132f697b1a8e,26,51),(0x1e5d018258e3958dce,26,53),(0x34b838533960f23480,26,56),(0x112307fa26c7294414,28,53),(0x45132e80b73bfb9a6,28,54),(0x28fdd8da2fb1fb9270,28,55),(0xc31d13e763c733d38,29,29),(0x2b1be8b4c6a5bcab2c,29,33),(0x283beb01530a1b4b00,29,36),(0x12054e53c9a6a855e,29,40),(0x7625576ad456f87c98,29,50),(0x3021e1f434c5a24a96,29,52),(0x18130bb79c29793034,29,53),(0x18696f2ad6f9c0ac6a,29,56),(0x22b701ca9a26ddc450,32,32),(0x8ceabdb2291fb9034,32,36),(0x7edaaabbeddd25b6,32,40),(0x5678c1e45496440fec,32,45),(0x46681131c0b0290d30,32,49),(0x3675e91954ce682d2a,32,51),(0x11265486bf5d3cddd4,32,53),(0x4d6f09b24bd4878398,32,54),(0x76cd3b3c263a74043e,32,55),(0x231da05a44438fdb0e,32,56),(0x65ac62f79b83cc9328,33,36),(0x1ae23e1f36006373c,33,40),(0x140f2cea4b4bd01d6e,33,45),(0x18715b62219fa0070a,33,51),(0x4f9e49a963437ef950,33,56),(0x9aa045e887394a7912,35,55),(0x4bbc42f8f071c6df18,36,43),(0x3538c147698724cdd,38,55),(0x60a54b0d7b4820b22,39,54),(0x8c3b5c85cacc9ac3b,40,50),(0xc025ae48f440817,40,54),(0x13d03192ddd2c9320,40,55),(0x66095111015de133b,40,56),(0x10ca3e8893f0cd8e4,41,55),(0xcdc85df736564290,42,43),(0x263c0817bec9929ec9,43,51),(0x57ce5bcb27ccc13d6,47,50),(0x4d1abb37ac2c6801d6,49,49),(0x923eb3ac4cf547cdd1,50,51),(0x143881066156c0381d4,51,55)]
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
theorem conclusion : AffineWireTree.Solves t5882 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5882

namespace W113Vega13.C00.N5885
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5885
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5885.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x390d8bd267eec27c2,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b02193714330531012828240a1d081608121c0e080d140c5f17]⟩,⟨2,0x5dd5fe9e2763daba,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x4f10471384e15918,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13901380134022408012c02]⟩,⟨2,0x1a5b8be89a7c3f150,0x1001010100120,[.raw 2 0x1f777df 31 0x130020c0405380a3705350f330f31052b01280a241a21061d280c0a033219]⟩,⟨2,0x2e2c2a11fa81a4d46,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013901380134022408]⟩,⟨2,0x1612f18dfd1a395de,0x1001010200110,[.raw 2 0x1f77fd7 29 0x130020c04053705350128282428230a2208210420021d081c1e003717]⟩,⟨2,0xe26e14c35fdc2354,0x1001010200111,[.raw 2 0x1f77fd5 32 0x130020c02000601e13701e1350429012801fa22018c20321d501c280f05a313]⟩,⟨2,0x51f732455488b82c,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b02193728350f31012a012901280a1d041914161a15060d7317]⟩,⟨2,0x1d4f5094cfb4e5bde,0x1001020111100,[.raw 2 0x1f7f55f 40 0x139013801340601af376434193201c831022a08280784241e1f5a1d141b0a0f460e01960a04d81b]⟩,⟨2,0x63332c2b1265bfda,0x1011010200111,[.raw 2 0x1d77fd5 32 0x130020c020a02000823370f365f350a313c2f5f2b022818200a1d0a1301b415]⟩,⟨2,0x1409dd14b0cc4b514,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13902012c02]⟩,⟨2,0xc81b50836a497646,0x101101010020,[.raw 2 0x375ddff 29 0x5390537053505340533052b061d0218020e0a130136020c020a020008]⟩,⟨2,0x20d51a7d7cffb5c84,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1350209040134020a04]⟩,⟨2,0x11bbe27e6f67c2d9e,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5885.length) := [(0x1f3e53576bc29b6b4,0,26),(0xf94cd84eb339fc30,0,40),(0x4b66a0be46aae0108,3,13),(0x9d80bd6db6301950c,3,33),(0xd8e3fb6c4a7748da,10,42),(0x8d16f4429deef51ec,12,13),(0x200a206bcc79a56f80,12,26),(0x182bcb528fa87bc5c,12,55),(0x4d315eef1f8f8c728,13,29),(0x479df3ae0d2fb80d8,13,55),(0x1218d02d78e5a07cc,13,56),(0x115c8f36f0ece403c,14,14),(0x192d08668f386ff46,14,51),(0x349a2e63de9a95b3a,14,53),(0x4cbc5d6356b1e6ba,15,43),(0x38ac04e9773e35204,16,57),(0x1d96572f5b742f986,17,53),(0x2200c5c4b0c8d25a2,18,53),(0x126d47fec0c3a200e,19,57),(0x325b32ea352551c70,20,36),(0x102b1697565512716,20,54),(0x1a5e837a8b1982544,21,49),(0xe6404e26a629d974,22,24),(0xa4db81589b2bf0c14,22,36),(0x13af0bdb10e627308,22,52),(0x34b92267b3ed0bbe4,22,54),(0x3a24b29b01070a8d4,22,57),(0x2f28ea77517f861e8,24,29),(0x132ca3021fb0bfe780,24,36),(0xa37b748a925773930,24,49),(0x1ea2e93c6410874b4,24,55),(0x198508030e65ca928,24,56),(0x199d3fb5aa6ab98dc,25,43),(0x737007930a28cedfa,25,49),(0x2c88a01d45f7e10,26,29),(0xd0eaf7d8c674ada8,26,51),(0x2c4ba1e02cafb0038,26,56),(0x2c5c29c935015bf3e,26,57),(0x2992bc0416eb5abda,28,57),(0x9988694ef28e004,29,29),(0x5a5535e962ec774c,29,43),(0x5365987035533fb2a,29,47),(0x44b7710379f2d8892,29,49),(0x8747fa9ed46dd7ae6,29,53),(0x22af6852a0322cfe2,29,56),(0x7f334bc96220eb9e8,31,36),(0x4c802e5438ef6618,32,32),(0xadb5528433869f5e4,32,36),(0x9372a97fc93f122,32,40),(0x33669416b8f6e28c,32,42),(0x54c7bb0add271d218,32,49),(0xdb2466a628ab91c4,32,57),(0xa7f14b9b3e9e62fa4,33,36),(0xfd4fe71aabb6a8aa,33,49),(0x86bea7a67ff8768c,33,51),(0xd292b7587bc0cf56,33,55),(0x5f35b81224e842ee8,35,57),(0xc6b5dce48b3c67b0,36,54),(0xb670f9ddffb870b9,38,53),(0x8557e0ff0ec822d,40,43),(0x89c72d62c4c9be09,40,52),(0x426da58fafbcb7ec,40,56),(0x9baf3c3823ff48a2,41,57),(0x9ef9c8621e9884de4,43,43),(0x2ae4f86d500eb1269,43,53),(0xb259d3e49dc7fa89b,43,56),(0x68a0cdecd4bdfa6d5,45,52),(0x1b7af5453e3d69fe5,48,49),(0x354f11dea7bdf0df0,49,52),(0x219b65c4d082ad70c,50,51),(0x721a432376b2483c,50,55),(0xd0f7f3f6f70cf8b2b,51,52),(0x17e04fc38f1e0f3f3,52,55),(0x1f3f4f7bc996b0868,53,55),(0xf262f32ac7d2ca6c1,53,56),(0x1a27e8ba2d1b95124e,53,57),(0xc927afb80ca703900,54,57),(0xd21ec2edf9d925696,56,56)]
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
theorem conclusion : AffineWireTree.Solves t5885 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5885

namespace W113Vega13.C00.N5887
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5887
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5887.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x23d3d,0x1010120111100,[.raw 2 0x1ddf55f 10 0x1380224020206012f02]⟩,⟨2,37747,0x1011020111000,[.raw 2 0x1d7f57f 25 0x138020a3a37340a33012a32240421081f061d0c1802134615]⟩,⟨2,50179,0x200100111100,[.raw 2 0x3fdf55f 33 0x12b02373937370f357d3305281c1f321d1c161c1206106a0e220d01be0c03bd1b]⟩,⟨2,17861,0x1001010100120,[.raw 2 0x1f777df 34 0x130020c04193a14390f380a370f355a3303281e241e225421081d04161e0c018c1b]⟩,⟨2,0x1cb1a,0x1001010200110,[.raw 2 0x1f77fd7 32 0x130020c04323932351931012904286422282128200a1c0a160a12640001c819]⟩,⟨2,87397,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,38035,0x1001010200111,[.raw 2 0x1f77fd5 36 0x1330202020006643964387d3701e135642b042901283222018c20321d501c281005a319]⟩,⟨2,0x1b734,0x1211011000011,[.raw 2 0x1d75ff5 33 0x373937370f357d3305281c1f321d1c161c1206106a0e220d01be0c03bd1b012b02]⟩,⟨2,0x2d627,0x110101011021,[.raw 2 0x35ddd7d 34 0x193a14390f380a370f355a3303281e241e225421081d04161e0c018c1b0130020c04]⟩,⟨2,16745,0x110101011120,[.raw 2 0x35ddd5f 17 0x1e32052d1e2b012716213c0b0133020004]⟩,⟨2,1925,0x1011010211000,[.raw 2 0x1d77d7f 23 0x138020a350a31052d0f2b0a24021d0215060e0a000a13]⟩,⟨2,44045,0x1120111000,[.raw 2 0x3f5f57f 25 0x53a053805370a310a240220021d06180f110139020c020206]⟩,⟨2,0x21860,0x1001120111000,[.raw 2 0x1f5f57f 32 0x233a1e380f370f353233022850240e1d0c1a2818021406100191190139020204]⟩,⟨2,6144,0x1011011020011,[.raw 2 0x1d75ff5 8 0x132020004012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5887.length) := [(28677,0,0),(57412,0,1),(58082,0,2),(58800,0,3),(58611,0,4),(58204,0,5),(58533,0,6),(58050,0,7),(58085,0,8),(58128,0,9),(58679,0,10),(57733,0,11),(0x9169b7,0,12),(0x8a46e,0,24),(0x7db0a,0,43),(0x53cdb,0,49),(0xd7c59,0,52),(0x950e5,0,53),(0x4efdf,0,56),(28850,1,1),(58610,1,2),(58556,1,3),(58215,1,4),(57794,1,5),(58625,1,6),(58092,1,7),(58007,1,8),(58148,1,9),(58333,1,10),(58229,1,11),(59271,1,12),(29591,2,2),(57892,2,3),(57352,2,4),(57230,2,5),(58206,2,6),(58518,2,7),(58185,2,8),(58123,2,9),(57800,2,10),(58893,2,11),(57777,2,12),(0x2e8bb2,2,36),(0x1c4e27,2,49),(0x1c4d81,2,51),(0xabbb0,2,53),(28900,3,3),(57808,3,4),(58194,3,5),(57638,3,6),(58476,3,7),(58495,3,8),(58065,3,9),(58148,3,10),(58061,3,11),(56711,3,12),(0x3bd92,3,43),(29307,4,4),(58892,4,5),(58060,4,6),(57552,4,7),(57783,4,8),(58266,4,9),(57757,4,10),(57995,4,11),(58273,4,12),(0xf21a0,4,51),(0x9ac63,4,53),(0x44ba3f,4,58),(29518,5,5),(58188,5,6),(57550,5,7),(57788,5,8),(58226,5,9),(58119,5,10),(57681,5,11),(58855,5,12),(29021,6,6),(57808,6,7),(57850,6,8),(58195,6,9),(57440,6,10),(58556,6,11),(57937,6,12),(29558,7,7),(58966,7,8),(57914,7,9),(58949,7,10),(57857,7,11),(56867,7,12),(29413,8,8),(57988,8,9),(58941,8,10),(57725,8,11),(57157,8,12),(29081,9,9),(57975,9,10),(58220,9,11),(58359,9,12),(29399,10,10),(57576,10,11),(56222,10,12),(3493,10,24),(0x1a27ad,10,33),(0x13f4a3,10,54),(0xd9cf3,10,58),(29414,11,11),(59102,11,12),(28931,12,12),(0x864f4,12,24),(0xc1cdc,12,26),(0x262a2,12,33),(0x1c9c67,12,52),(0xc286a,12,53),(0x1fad21,12,54),(0x31205f,12,56),(0x56b59,12,58),(64236,14,49),(80337,22,24),(42853,22,29),(0x37620,22,50),(0x5aa6f,22,52),(0x1cda6,22,57),(0x495d9,24,29),(64730,24,33),(0xee175,24,34),(13199,24,35),(0x9097c,24,43),(0xfe833,24,53),(0x3453a,24,56),(0x2c1b0,24,57),(53670,26,43),(0x1b0d8,26,53),(28486,29,29),(0xd59f2,29,36),(70402,29,51),(0x9ad53,29,53),(5422,29,56),(0x56066,29,58),(0x69fbe,31,43),(0xa5a59,33,36),(0x67edc,33,43),(0x1c97a,33,53),(0x3fec8,33,58),(0x1ab1eb,34,43),(0x22411,36,43),(0x10f90f,36,45),(0x20f24f,36,53),(0x3b0fe3,36,56),(9727,40,43),(0x7522f,43,49),(0x1a3df4,43,53),(24705,43,54),(0x619ea,49,49),(0x20b94,49,52),(0x11b4e4,50,51),(0x3a34f,50,58),(0xa3627,52,53),(0x346a1,53,53),(0x6eb6d,56,56),(0x13482d,56,58),(0xd70f3,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(83038,![0,4,-2,3,3,-3,-4,1,-1,-1,0,0,1]),(50439,![0,1,-1,-2,2,2,1,-4,-3,1,-3,2,4]),(1078,![5,6,-8,-16,17,18,11,-36,-30,7,-35,16,40]),(1618,![10,-12,-40,5,22,31,-8,-6,3,0,15,-29,-6]),(698,![30,24,-8,-24,-8,7,-15,-4,-1,1,-21,9,-40])]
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
theorem conclusion : AffineWireTree.Solves t5887 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5887

namespace W113Vega13.C00.N5888
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5888
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5888.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1be817ee10c84,0x1001120111000,[.raw 2 0x1f5f57f 35 0xf3805370f3546330a310f2b03286424161d041a3c180a0d01960301b91b0139020204]⟩,⟨2,0xcd47d3953344,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,0x3865e023e4420,0x111021000011,[.raw 2 0x357dff5 25 0x12c02053a0a3805350a34052b1424022108180a0c0a001915]⟩,⟨2,0x2284949994b18,0x110101010021,[.raw 2 0x35dddfd 40 0x53a05390535052b0a240221061d020d0a00141305360a33052d021a021802160211020e0a031413]⟩,⟨2,0x3e4ee6250a0a8,0x200100111100,[.raw 2 0x3fdf55f 33 0x12b02373937370f357d3305281c1f321d1c161c1206106a0e220d01be0c03bd1b]⟩,⟨2,0x5b8c876af1b88,0x1001010101120,[.raw 2 0x1f7775f 40 0x5360a33052d021a021802160211020e0a031413053a05390535052b0a240221061d020d0a001413]⟩,⟨2,0x19b8ec744f924,0x110021000111,[.raw 2 0x35fdfd5 35 0x1390202040f3805370f3546330a310f2b03286424161d041a3c180a0d01960301b91b]⟩,⟨2,0xd5ab8c186290,0x100101211000,[.raw 2 0x37ddd7f 43 0x23370f365f350a313c2f5f2b0129012818200a1d0a1201b417053a0a22021d021802160215020e0a000f11]⟩,⟨2,0xdf0545799670,0x100101211001,[.raw 2 0x37ddd7d 41 0xf3a1439463532345531462b042828210e202212280001be17053a05330220021d02180216020e0a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5888.length) := [(0x743da6ec09ea8,0,13),(0x981aaac5e1d70,0,29),(0x45510b5b0c830,0,33),(0x17a047741133c,0,38),(0x5bc482ad2120,0,40),(0x10601888ab958,2,40),(0x2fc1fef4c71ac0,2,49),(0x15f6cd757e2e4,3,43),(0x354fdbd6b48278,3,52),(0x11276edfc71a24,3,55),(0x1168a398684e66,3,56),(0x21ab919c0f5208,9,49),(0x39f5ce81abcb18,9,53),(0x8afed4b672c80,10,36),(0x10fc0ce5fa5d8,12,24),(0x90ea5853b3b24,12,29),(0x33ae81c9edac38,12,33),(0x321098289bc780,12,56),(0x12e26ede999fc,13,29),(0x55a13e4669368,14,14),(0x4d383a0dc2f70,14,18),(0x2e16c74161d8,14,22),(0x8cafe99679aec,14,45),(0x608989aab1b84,14,51),(0x15e5a9e0be700,14,53),(0x800b40f51628,14,54),(0x488fafa442064,17,43),(0x497ac482be02c,17,49),(0x3c572de337a60,17,53),(0x350084489838,18,35),(0x7c77bca89f23c,18,43),(0x4653288678fd0,18,52),(0x723f8427d72c8,18,53),(0x5b6d10eee444a,18,56),(0x59c264d5a9ff0,22,22),(0x4d04fc17fc160,22,24),(0x50b32e733fd4,22,40),(0xf5fb1c7434558,22,43),(0x8155b458e34c,22,51),(0x4e4d894a0d72c,22,52),(0xb3c4193b94ae4,22,53),(0x4e05c3fb2778c,22,54),(0x2ecf3ab9bbb88,22,58),(0xc45f599e15d8,24,24),(0xa2c67be88b7b8,24,29),(0x21197a19b3a150,24,36),(0x8a826c8ad0e18,24,43),(0x2c783bcc56afc,24,51),(0x7ea0c0205e074,24,53),(0xadb72c9ee48ba,24,56),(0x75177b42a2be4,24,58),(0x1dc5ad0d2fbf0,28,49),(0x185ee714f667c,28,52),(0xe52a154a4118,28,53),(0xde0591f65444,28,58),(0x56ecc953ceae4,29,29),(0x87f298800eb8,29,50),(0xf93c909caa1a,29,52),(0x25ea5c469e540,29,53),(0x5d29c58ce5690,29,57),(0x137228f878e00,31,43),(0x13cf7842bb538,32,32),(0xfe0e813770,32,40),(0x11563ed4f7d4,32,42),(0x1236431fef718,32,43),(0x89a0ce1aa56a0,32,45),(0x2f600eebb0ac,32,49),(0xc00b38dcb7fa8,33,36),(0x29f1fc8fc0ec,33,40),(0x3a4b32391219c,33,43),(0x3a7e32fab2418,33,57),(0x513a0a549594,40,56),(0x1f1d0e5a5b00,42,53),(0xc7eaf568306e,43,43),(0x60f107127e408,43,52),(0xc7eaf568306e,43,53),(0x893b76fe38d12,45,58),(0x4b66c71634c7b,47,56),(0x4cf5ec849b8ee,49,53),(0xa420611a641a,51,53),(0x24728cad954b3,51,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5888 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5888

namespace W113Vega13.C00.N5890
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5890
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5890.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xecb269ffec8306c1ffd11be,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x372f6963d54294f91fcc74b6,0x200100111100,[.raw 2 0x3fdf55f 32 0x12b02373837370f3546330528061f1c1d1c16061206103e0e220d500c02981b]⟩,⟨2,0x8a999ea63ffd564ca38c8d8,0x111001010021,[.raw 2 0x357ddfd 31 0x1390219380a3619351e3305321e240421081f041a0e1808160c100a0c4b1b]⟩,⟨2,0x151d6376dee2060ad4940982,0x110101010021,[.raw 2 0x35dddfd 25 0x13902240405360a33052d021a021802160211020e0a031413]⟩,⟨2,0x14c279bd337b63c53f60d25c,0x1001010100120,[.raw 2 0x1f777df 25 0x130020c04053705350a240a220421041d020d14030a001413]⟩,⟨2,0xad91090f4437d634eb2faa2,0x110101000121,[.raw 2 0x35ddfdd 25 0x138020a04053705350533052b021d021a02180216020d0a13]⟩,⟨2,0x76bd41c186d73bfd0013492,0x1001010200110,[.raw 2 0x1f77fd7 29 0x130020c04053905380535053101280a240a230a220621042002161917]⟩,⟨2,0x329131b528b7eb779b444e2,0x1011010200111,[.raw 2 0x1d77fd5 32 0x130020c020a02000823370f365f350a313c2f5f2b022818200a1d0a1301b415]⟩,⟨2,0x15b67c9a8798e82970b4d964,0x1211011000011,[.raw 2 0x1d75ff5 32 0x373837370f3546330528061f1c1d1c16061206103e0e220d500c02981b012b02]⟩,⟨2,0x4d42ff33fb2e75b7fd7ee4c,0x110101011021,[.raw 2 0x35ddd7d 25 0x53705350a240a220421041d020d14030a0014130130020c04]⟩,⟨2,0x23d283581bdc12dd5bc238fe,0x1001010101120,[.raw 2 0x1f7775f 25 0x5360a33052d021a021802160211020e0a0314130139022404]⟩,⟨2,0x107819f369c85fde03ed3696,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1350209040134020a04]⟩,⟨2,0x31ab06a56bb73283f04e28a,0x1001010111020,[.raw 2 0x1f7757f 25 0x53705350533052b021d021a02180216020d0a130138020a04]⟩,⟨2,0x31ab06a56bb73283f04e28a,0x1011011200011,[.raw 2 0x1d75ff5 30 0x1938323737351933053103290328141d081928163e15020d01e619012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5890.length) := [(0xe5d340a6c561b8e943dd2ea0,0,13),(0x160ae4d3f6afbdeb6f4100f8,0,15),(0x15d4069fb4e866c476d768,0,38),(0x32f71f6497ba4d40f70502a,0,40),(0x5b6fb2059bf18be2310864f2,0,51),(0xfa19a4fad6c15d282c0ea332,2,56),(0x7fef06c1a8c89304e45a2a74,3,13),(0x9eea85bfe7e6904cd6f2e08,3,49),(0x13aa30d53c30bc9870fc72ec8,3,52),(0x93ea96abc87534945388430a,3,55),(0x463cea97cdd58ffbe2e44870,10,27),(0x5039549cccb6e4bf6a89e100,10,31),(0x3a8bd48d4f35cf4b4a6d0d64,10,43),(0x3159b82b09f94268b204c4fe,10,56),(0x316712c3927e01fb4a861da4,12,28),(0x12bf0a63c23165fc7087f9b4,14,14),(0x39c83adcc64b32272ffec55a,14,22),(0xdb40ad1b3f51d27920875a0,14,29),(0x11acf5be46f97b3e6d244418,14,31),(0x16ba41af132f2992446d2b18,14,36),(0xbc3d04f0e0597a9bada5b8,14,40),(0x5a7b4f1fc5c10e9d96df1c32,14,51),(0xcb590ed2f7ee7b3cee6c0f0,14,53),(0x266b2bf283bf06f6ab30e9c2,14,55),(0xa92b82e3926f31a48fa5b34,15,56),(0x25fc75b27b61ebeb75bf0b5c,16,24),(0x386eabce4e9371924fb0080,17,22),(0x4a0b2d540c0ae71c943bf120,17,53),(0x15f3cd42c62169175e7a6ea,18,22),(0x2303aace29b1a91fd160919e,18,24),(0x126555b65e23fc66561dbdfc,18,53),(0x42544f18e6ece96fc0d620e,21,56),(0x304bd351d1ec29d255025c5a,22,22),(0xd659ec72152daf0338a9288,22,24),(0x5e428f726e82aabaf7384f,22,38),(0xaf802bc57843c95769a0552a,22,43),(0xc4b67b2be09c4503300e9850,22,53),(0x31ce8d6ffad2220858d6ae2d,22,54),(0x1e2b7372f090f5889160afb6,22,56),(0x23b67b13805878142059676,24,28),(0x11f9aaa6918ffe68a932adab4,24,35),(0x66e7cf0fa34ed0d7530714c,24,40),(0x30aff4921c835eb38560a2d,24,41),(0x33dc6ae1c48dd92f21fa64e,24,42),(0x722ccc50fefe50b43834c249,24,49),(0x59d32c203a26a341bd3f5b0c,24,53),(0xf9dd7f50393163be932e6ea,24,54),(0x4a8fc76af5e5269ba8667fcc,24,55),(0x1a0e8c1a4108715e443d5c58,24,56),(0x1335b87f709dd68418b74e70,28,51),(0x1a0d96b2ec8d38e54b45fde,28,54),(0x14c33d9453a5dfbd0fd20290,29,29),(0x2e222219dd38de43c987086a,29,50),(0x4bb65e571417b3cf9f80aa92,29,52),(0x8e654d0e15c8b7c9a458eb2c,32,36),(0x46960a00a352e612b1b2061a,32,43),(0x2ca299d4a7cfd7d18e920bc0,32,56),(0x611e014595604e0a005ab68,33,36),(0x50fe89b7a2d74d8960309fc,33,40),(0x107190be573871f847c67bba,33,43),(0x1ae177e8169b88a5f95acefa,33,49),(0x4d9b3a62784e3eee277a1f7a,35,53),(0x4eb8cfc1ae8e1780ea5f37f2,36,45),(0xc0e1bba948242505ec51497,40,57),(0x102e6970ae8d83c23d4098e5,43,43),(0x834d3c375a19a512548cc562,43,53),(0x29a6e07d08563cee4f8d11b4,45,54),(0xe3dbceb3dbbac9e443eef0a,48,56),(0x89e55bc6f138e15ae76a0d03,51,57),(0x55fff337d2363e6a05455150,53,57),(0x4bda91f8986c53afa51d8b17,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x676c70f6a3d191a4e15a2f8,![1,-2,4,2,-2,0,-1,1,1,-3,1,4,2]),(0xa68be060c7e21ff21d6e8,![40,-19,-22,19,1,10,2,11,-2,9,4,-5,6]),(0x1082016575798fbfb00d8c60,![0,2,0,0,2,0,-1,-2,-4,0,-4,3,3]),(0x46d415c683345d6ee129d388,![0,1,0,0,2,-4,0,1,2,0,0,0,2]),(0xc1e7bd7f55df740ecc35c08,![0,0,3,-4,1,-1,-1,-1,2,0,-3,2,-4]),(0xc9ff8a66b49660b2e88c8,![40,-5,16,5,-2,1,-31,22,-12,16,13,9,-6])]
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
theorem conclusion : AffineWireTree.Solves t5890 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5890

namespace W113Vega13.C00.N5891
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5891
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5891.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x20f72f,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139020404012c02]⟩,⟨2,0x214d40,0x200100111100,[.raw 2 0x3fdf55f 32 0x12b02373837370f3546330528061f1c1d1c16061206103e0e220d500c02981b]⟩,⟨2,0xd1336,0x1001010100120,[.raw 2 0x1f777df 25 0x130020c04053705350a240a220421041d020d14030a001413]⟩,⟨2,72093,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013902]⟩,⟨2,0x1625be,0x1001010200111,[.raw 2 0x1f77fd5 32 0x130020c02000601e13701e1350429012801fa22018c20321d501c280f05a313]⟩,⟨2,0x97823,0x111021000011,[.raw 2 0x357dff5 8 0x12c020139020404]⟩,⟨2,0xa5f02,0x110101010120,[.raw 2 0x35ddddf 16 0x1380132012b020a080131020c020306]⟩,⟨2,0x6d676,0x1011010200111,[.raw 2 0x1d77fd5 32 0x130020c020a02000823370f365f350a313c2f5f2b022818200a1d0a1301b415]⟩,⟨2,0x3ef72,0x1211011000011,[.raw 2 0x1d75ff5 32 0x373837370f3546330528061f1c1d1c16061206103e0e220d500c02981b012b02]⟩,⟨2,0x4e9b2,0x1001010101020,[.raw 2 0x1f7777f 12 0x1330203040138020a020406]⟩,⟨2,0x35bc1,0x110101011021,[.raw 2 0x35ddd7d 25 0x53705350a240a220421041d020d14030a0014130130020c04]⟩,⟨2,0x86afb,0x110101011020,[.raw 2 0x35ddd7f 27 0x5390a37053505320a2b0221061d02160a0c0f130130020c020006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5891.length) := [(0x115260,0,0),(0x22531c,0,12),(0x12d3f6,0,13),(0x196338,0,22),(0x821702,0,24),(0x164ad6,0,26),(0x1094ec,0,33),(0x8a930,0,43),(0x848c26,2,22),(0xa03372,2,29),(0x5c89d8,2,49),(0x31f3350,2,51),(0xddfc07,2,56),(0x4a7a761,2,57),(0x25712e4,3,3),(0x66801e,3,13),(0xcbe5e4,3,14),(0x8be8fe,3,24),(0x81452,3,29),(0x41e90c,3,55),(0xf1f1b2,4,12),(0x4b4e52,4,43),(0x2f42a2,9,9),(0x494c2e,9,28),(0x9bbe1e,9,48),(0x19c71be,10,10),(0x4ee0f8,10,33),(0x8805e,10,43),(0x61b467,10,57),(0x47b4f4,12,13),(0x6bbb10,12,26),(0x73067c,12,33),(0x8805e,12,50),(0x87806,13,33),(0x326cc,13,53),(0x1d4b2e,14,14),(0x12810c,14,32),(0x5535c,14,53),(0x305dd8,15,24),(0x5d204,15,33),(0x1bb70,18,50),(93214,22,22),(0x27707c,22,49),(0xe6d0c,22,54),(0xa9c90,22,56),(0x24dede,22,57),(0x4cbc8a,24,29),(0x202290,24,34),(0x421e9a,24,36),(0x5a1f4,24,43),(0x379abf,24,49),(68145,24,51),(0xc6db58,24,53),(0x369755,24,55),(0xe6c21,24,57),(0x206bc4,26,43),(0x4755e,28,32),(0x218b6,29,32),(0x291476,29,33),(0x3c4a1,29,50),(0x23dfe3,29,52),(0x4305e9,29,53),(0x1e8b1c,32,32),(0x1eb87e,32,43),(0x12030e,32,56),(0x4eaf3e,32,57),(0x147788,33,33),(12822,33,40),(0x486c1e,33,57),(0xdda72a,35,53),(0x894c7,43,43),(0x894c7,43,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5891 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5891

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve5891 : AffineWireTree.Solves t5891 goal := N5891.conclusion
theorem solve5890 : AffineWireTree.Solves t5890 goal := N5890.conclusion
theorem solve5889 : AffineWireTree.Solves t5889 goal := AffineWireTree.combine t5889 l5889 goal solve5890 solve5891
theorem solve5888 : AffineWireTree.Solves t5888 goal := N5888.conclusion
theorem solve5887 : AffineWireTree.Solves t5887 goal := N5887.conclusion
theorem solve5886 : AffineWireTree.Solves t5886 goal := AffineWireTree.combine t5886 l5886 goal solve5887 solve5888
theorem solve5885 : AffineWireTree.Solves t5885 goal := N5885.conclusion
theorem solve5884 : AffineWireTree.Solves t5884 goal := AffineWireTree.combine t5884 l5884 goal solve5885 solve5886
theorem solve5883 : AffineWireTree.Solves t5883 goal := AffineWireTree.combine t5883 l5883 goal solve5884 solve5889
theorem solve5882 : AffineWireTree.Solves t5882 goal := N5882.conclusion
theorem solve5881 : AffineWireTree.Solves t5881 goal := N5881.conclusion
theorem solve5880 : AffineWireTree.Solves t5880 goal := N5880.conclusion
theorem solve5879 : AffineWireTree.Solves t5879 goal := AffineWireTree.combine t5879 l5879 goal solve5880 solve5881
theorem solve5878 : AffineWireTree.Solves t5878 goal := AffineWireTree.combine t5878 l5878 goal solve5879 solve5882
theorem solve5877 : AffineWireTree.Solves t5877 goal := AffineWireTree.combine t5877 l5877 goal solve5878 solve5883
theorem solve5876 : AffineWireTree.Solves t5876 goal := N5876.conclusion
theorem solve5875 : AffineWireTree.Solves t5875 goal := N5875.conclusion
theorem solve5874 : AffineWireTree.Solves t5874 goal := AffineWireTree.combine t5874 l5874 goal solve5875 solve5876
theorem solve5873 : AffineWireTree.Solves t5873 goal := N5873.conclusion
theorem solve5872 : AffineWireTree.Solves t5872 goal := N5872.conclusion
theorem solve5871 : AffineWireTree.Solves t5871 goal := AffineWireTree.combine t5871 l5871 goal solve5872 solve5873
theorem solve5870 : AffineWireTree.Solves t5870 goal := AffineWireTree.combine t5870 l5870 goal solve5871 solve5874
theorem solve5869 : AffineWireTree.Solves t5869 goal := AffineWireTree.combine t5869 l5869 goal solve5870 solve5877
theorem solve5868 : AffineWireTree.Solves t5868 goal := N5868.conclusion
theorem solve5867 : AffineWireTree.Solves t5867 goal := N5867.conclusion
theorem solve5866 : AffineWireTree.Solves t5866 goal := AffineWireTree.combine t5866 l5866 goal solve5867 solve5868
theorem solve5865 : AffineWireTree.Solves t5865 goal := N5865.conclusion
theorem solve5864 : AffineWireTree.Solves t5864 goal := AffineWireTree.combine t5864 l5864 goal solve5865 solve5866
theorem solve5863 : AffineWireTree.Solves t5863 goal := N5863.conclusion
theorem solve5862 : AffineWireTree.Solves t5862 goal := N5862.conclusion
theorem solve5861 : AffineWireTree.Solves t5861 goal := N5861.conclusion
theorem solve5860 : AffineWireTree.Solves t5860 goal := N5860.conclusion
theorem solve5859 : AffineWireTree.Solves t5859 goal := AffineWireTree.combine t5859 l5859 goal solve5860 solve5861
theorem solve5858 : AffineWireTree.Solves t5858 goal := N5858.conclusion
theorem solve5857 : AffineWireTree.Solves t5857 goal := N5857.conclusion
theorem solve5856 : AffineWireTree.Solves t5856 goal := AffineWireTree.combine t5856 l5856 goal solve5857 solve5858
theorem solve5855 : AffineWireTree.Solves t5855 goal := AffineWireTree.combine t5855 l5855 goal solve5856 solve5859
theorem solve5854 : AffineWireTree.Solves t5854 goal := AffineWireTree.combine t5854 l5854 goal solve5855 solve5862
theorem solve5853 : AffineWireTree.Solves t5853 goal := N5853.conclusion
theorem solve5852 : AffineWireTree.Solves t5852 goal := N5852.conclusion
theorem solve5851 : AffineWireTree.Solves t5851 goal := N5851.conclusion
theorem solve5850 : AffineWireTree.Solves t5850 goal := AffineWireTree.combine t5850 l5850 goal solve5851 solve5852
theorem solve5849 : AffineWireTree.Solves t5849 goal := AffineWireTree.combine t5849 l5849 goal solve5850 solve5853
theorem solve5848 : AffineWireTree.Solves t5848 goal := AffineWireTree.combine t5848 l5848 goal solve5849 solve5854
theorem solve5847 : AffineWireTree.Solves t5847 goal := AffineWireTree.combine t5847 l5847 goal solve5848 solve5863
theorem solve5846 : AffineWireTree.Solves t5846 goal := N5846.conclusion
theorem solve5845 : AffineWireTree.Solves t5845 goal := N5845.conclusion
theorem solve5844 : AffineWireTree.Solves t5844 goal := N5844.conclusion
theorem solve5843 : AffineWireTree.Solves t5843 goal := N5843.conclusion
theorem solve5842 : AffineWireTree.Solves t5842 goal := AffineWireTree.combine t5842 l5842 goal solve5843 solve5844
theorem solve5841 : AffineWireTree.Solves t5841 goal := AffineWireTree.combine t5841 l5841 goal solve5842 solve5845
theorem solve5840 : AffineWireTree.Solves t5840 goal := AffineWireTree.combine t5840 l5840 goal solve5841 solve5846
theorem solve5839 : AffineWireTree.Solves t5839 goal := N5839.conclusion
theorem solve5838 : AffineWireTree.Solves t5838 goal := N5838.conclusion
theorem solve5837 : AffineWireTree.Solves t5837 goal := AffineWireTree.combine t5837 l5837 goal solve5838 solve5839
theorem solve5836 : AffineWireTree.Solves t5836 goal := N5836.conclusion
theorem solve5835 : AffineWireTree.Solves t5835 goal := AffineWireTree.combine t5835 l5835 goal solve5836 solve5837
theorem solve5834 : AffineWireTree.Solves t5834 goal := AffineWireTree.combine t5834 l5834 goal solve5835 solve5840
theorem solve5833 : AffineWireTree.Solves t5833 goal := N5833.conclusion
theorem solve5832 : AffineWireTree.Solves t5832 goal := N5832.conclusion
theorem solve5831 : AffineWireTree.Solves t5831 goal := AffineWireTree.combine t5831 l5831 goal solve5832 solve5833
theorem solve5830 : AffineWireTree.Solves t5830 goal := AffineWireTree.combine t5830 l5830 goal solve5831 solve5834
theorem solve5829 : AffineWireTree.Solves t5829 goal := AffineWireTree.combine t5829 l5829 goal solve5830 solve5847
theorem solve5828 : AffineWireTree.Solves t5828 goal := AffineWireTree.combine t5828 l5828 goal solve5829 solve5864
theorem solve5827 : AffineWireTree.Solves t5827 goal := N5827.conclusion
theorem solve5826 : AffineWireTree.Solves t5826 goal := N5826.conclusion
theorem solve5825 : AffineWireTree.Solves t5825 goal := AffineWireTree.combine t5825 l5825 goal solve5826 solve5827
theorem solve5824 : AffineWireTree.Solves t5824 goal := N5824.conclusion
theorem solve5823 : AffineWireTree.Solves t5823 goal := AffineWireTree.combine t5823 l5823 goal solve5824 solve5825
theorem solve5822 : AffineWireTree.Solves t5822 goal := N5822.conclusion
theorem solve5821 : AffineWireTree.Solves t5821 goal := N5821.conclusion
theorem solve5820 : AffineWireTree.Solves t5820 goal := AffineWireTree.combine t5820 l5820 goal solve5821 solve5822
theorem solve5819 : AffineWireTree.Solves t5819 goal := N5819.conclusion
theorem solve5818 : AffineWireTree.Solves t5818 goal := AffineWireTree.combine t5818 l5818 goal solve5819 solve5820
theorem solve5817 : AffineWireTree.Solves t5817 goal := AffineWireTree.combine t5817 l5817 goal solve5818 solve5823
theorem solve5816 : AffineWireTree.Solves t5816 goal := N5816.conclusion
theorem solve5815 : AffineWireTree.Solves t5815 goal := N5815.conclusion
theorem solve5814 : AffineWireTree.Solves t5814 goal := N5814.conclusion
theorem solve5813 : AffineWireTree.Solves t5813 goal := AffineWireTree.combine t5813 l5813 goal solve5814 solve5815
theorem solve5812 : AffineWireTree.Solves t5812 goal := AffineWireTree.combine t5812 l5812 goal solve5813 solve5816
theorem solve5811 : AffineWireTree.Solves t5811 goal := N5811.conclusion
theorem solve5810 : AffineWireTree.Solves t5810 goal := N5810.conclusion
theorem solve5809 : AffineWireTree.Solves t5809 goal := N5809.conclusion
theorem solve5808 : AffineWireTree.Solves t5808 goal := AffineWireTree.combine t5808 l5808 goal solve5809 solve5810
theorem solve5807 : AffineWireTree.Solves t5807 goal := AffineWireTree.combine t5807 l5807 goal solve5808 solve5811
theorem solve5806 : AffineWireTree.Solves t5806 goal := AffineWireTree.combine t5806 l5806 goal solve5807 solve5812
theorem solve5805 : AffineWireTree.Solves t5805 goal := N5805.conclusion
theorem solve5804 : AffineWireTree.Solves t5804 goal := N5804.conclusion
theorem solve5803 : AffineWireTree.Solves t5803 goal := AffineWireTree.combine t5803 l5803 goal solve5804 solve5805
theorem solve5802 : AffineWireTree.Solves t5802 goal := N5802.conclusion
theorem solve5801 : AffineWireTree.Solves t5801 goal := AffineWireTree.combine t5801 l5801 goal solve5802 solve5803
theorem solve5800 : AffineWireTree.Solves t5800 goal := AffineWireTree.combine t5800 l5800 goal solve5801 solve5806
theorem solve5799 : AffineWireTree.Solves t5799 goal := N5799.conclusion
theorem solve5798 : AffineWireTree.Solves t5798 goal := N5798.conclusion
theorem solve5797 : AffineWireTree.Solves t5797 goal := N5797.conclusion
theorem solve5796 : AffineWireTree.Solves t5796 goal := AffineWireTree.combine t5796 l5796 goal solve5797 solve5798
theorem solve5795 : AffineWireTree.Solves t5795 goal := AffineWireTree.combine t5795 l5795 goal solve5796 solve5799
theorem solve5794 : AffineWireTree.Solves t5794 goal := AffineWireTree.combine t5794 l5794 goal solve5795 solve5800
theorem solve5793 : AffineWireTree.Solves t5793 goal := AffineWireTree.combine t5793 l5793 goal solve5794 solve5817
theorem solve5792 : AffineWireTree.Solves t5792 goal := AffineWireTree.combine t5792 l5792 goal solve5793 solve5828
theorem solve5791 : AffineWireTree.Solves t5791 goal := AffineWireTree.combine t5791 l5791 goal solve5792 solve5869
theorem solve5790 : AffineWireTree.Solves t5790 goal := N5790.conclusion
theorem solve5789 : AffineWireTree.Solves t5789 goal := N5789.conclusion
theorem solve5788 : AffineWireTree.Solves t5788 goal := AffineWireTree.combine t5788 l5788 goal solve5789 solve5790
theorem solve5787 : AffineWireTree.Solves t5787 goal := N5787.conclusion
theorem solve5786 : AffineWireTree.Solves t5786 goal := N5786.conclusion
theorem solve5785 : AffineWireTree.Solves t5785 goal := AffineWireTree.combine t5785 l5785 goal solve5786 solve5787
theorem solve5784 : AffineWireTree.Solves t5784 goal := AffineWireTree.combine t5784 l5784 goal solve5785 solve5788
theorem solve5783 : AffineWireTree.Solves t5783 goal := AffineWireTree.combine t5783 l5783 goal solve5784 solve5791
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
    have v5783 : Valid t5783 x := by
      refine push_valid 38 t5701 ⟨negLinear l5701, true⟩ x v5701 ?_
      change 0 < evalLinear (negLinear l5701) x
      rw [evalLinear_neg, e5701]
      exact neg_pos.mpr (hneg 3421 (by decide))
    exact solve5783 x (fun j => hw.nonneg _) (weights_mass w hw) v5783
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := W113Vega13.PhysicalCase.solution
