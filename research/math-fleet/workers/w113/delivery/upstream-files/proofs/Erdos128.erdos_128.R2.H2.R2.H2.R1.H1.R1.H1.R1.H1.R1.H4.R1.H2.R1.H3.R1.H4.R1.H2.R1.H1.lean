import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
def t6962 := AffineClosure.negative t6680 l6680
def l6962 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t6963 := AffineClosure.positive t6962 l6962
def l6963 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t7059 := AffineClosure.negative t6963 l6963
def l7059 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t7060 := AffineClosure.positive t7059 l7059
def l7060 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t7061 := AffineClosure.positive t7060 l7060
def l7061 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t7062 := AffineClosure.positive t7061 l7061
def l7062 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t7063 := AffineClosure.positive t7062 l7062
def l7063 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t7064 := AffineClosure.positive t7063 l7063
def l7064 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t7065 := AffineClosure.positive t7064 l7064
def l7065 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t7066 := AffineClosure.positive t7065 l7065
def t7067 := AffineClosure.negative t7065 l7065
def l7067 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7068 := AffineClosure.positive t7067 l7067
def t7069 := AffineClosure.negative t7067 l7067
def t7070 := AffineClosure.negative t7064 l7064
def l7070 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t7071 := AffineClosure.positive t7070 l7070
def l7071 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t7072 := AffineClosure.positive t7071 l7071
def t7073 := AffineClosure.negative t7071 l7071
def t7074 := AffineClosure.negative t7070 l7070
def t7075 := AffineClosure.negative t7063 l7063
def l7075 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,1]
def t7076 := AffineClosure.positive t7075 l7075
def l7076 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t7077 := AffineClosure.positive t7076 l7076
def t7078 := AffineClosure.negative t7076 l7076
def t7079 := AffineClosure.negative t7075 l7075
def t7080 := AffineClosure.negative t7062 l7062
def l7080 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t7081 := AffineClosure.positive t7080 l7080
def t7082 := AffineClosure.negative t7080 l7080
def t7083 := AffineClosure.negative t7061 l7061
def l7083 : Linear 13 := ![-1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t7084 := AffineClosure.positive t7083 l7083
def t7085 := AffineClosure.negative t7083 l7083
def l7085 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t7086 := AffineClosure.positive t7085 l7085
def l7086 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t7087 := AffineClosure.positive t7086 l7086
def t7088 := AffineClosure.negative t7086 l7086
def t7089 := AffineClosure.negative t7085 l7085
def t7090 := AffineClosure.negative t7060 l7060
def l7090 : Linear 13 := ![1,-1,-1,1,-1,-1,1,-1,1,-1,1,1,1]
def t7091 := AffineClosure.positive t7090 l7090
def l7091 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t7092 := AffineClosure.positive t7091 l7091
def l7092 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t7093 := AffineClosure.positive t7092 l7092
def l7093 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7094 := AffineClosure.positive t7093 l7093
def t7095 := AffineClosure.negative t7093 l7093
def t7096 := AffineClosure.negative t7092 l7092
def l7096 : Linear 13 := ![1,1,1,-1,1,-1,-1,1,-1,1,1,-1,1]
def t7097 := AffineClosure.positive t7096 l7096
def l7097 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t7098 := AffineClosure.positive t7097 l7097
def l7098 : Linear 13 := ![-1,1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7099 := AffineClosure.positive t7098 l7098
def t7100 := AffineClosure.negative t7098 l7098
def t7101 := AffineClosure.negative t7097 l7097
def t7102 := AffineClosure.negative t7096 l7096
def l7102 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7103 := AffineClosure.positive t7102 l7102
def t7104 := AffineClosure.negative t7102 l7102
def t7105 := AffineClosure.negative t7091 l7091
def l7105 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t7106 := AffineClosure.positive t7105 l7105
def t7107 := AffineClosure.negative t7105 l7105
def t7108 := AffineClosure.negative t7090 l7090
def l7108 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t7109 := AffineClosure.positive t7108 l7108
def l7109 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t7110 := AffineClosure.positive t7109 l7109
def l7110 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t7111 := AffineClosure.positive t7110 l7110
def l7111 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t7112 := AffineClosure.positive t7111 l7111
def t7113 := AffineClosure.negative t7111 l7111
def t7114 := AffineClosure.negative t7110 l7110
def t7115 := AffineClosure.negative t7109 l7109
def l7115 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,1,-1,-1,1]
def t7116 := AffineClosure.positive t7115 l7115
def l7116 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t7117 := AffineClosure.positive t7116 l7116
def t7118 := AffineClosure.negative t7116 l7116
def l7118 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t7119 := AffineClosure.positive t7118 l7118
def l7119 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t7120 := AffineClosure.positive t7119 l7119
def t7121 := AffineClosure.negative t7119 l7119
def t7122 := AffineClosure.negative t7118 l7118
def t7123 := AffineClosure.negative t7115 l7115
def t7124 := AffineClosure.negative t7108 l7108
def l7124 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t7125 := AffineClosure.positive t7124 l7124
def l7125 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t7126 := AffineClosure.positive t7125 l7125
def t7127 := AffineClosure.negative t7125 l7125
def t7128 := AffineClosure.negative t7124 l7124
def l7128 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t7129 := AffineClosure.positive t7128 l7128
def l7129 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t7130 := AffineClosure.positive t7129 l7129
def l7130 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,-1]
def t7131 := AffineClosure.positive t7130 l7130
def l7131 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t7132 := AffineClosure.positive t7131 l7131
def t7133 := AffineClosure.negative t7131 l7131
def l7133 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,-1]
def t7134 := AffineClosure.positive t7133 l7133
def t7135 := AffineClosure.negative t7133 l7133
def t7136 := AffineClosure.negative t7130 l7130
def l7136 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t7137 := AffineClosure.positive t7136 l7136
def t7138 := AffineClosure.negative t7136 l7136
def l7138 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t7139 := AffineClosure.positive t7138 l7138
def t7140 := AffineClosure.negative t7138 l7138
def t7141 := AffineClosure.negative t7129 l7129
def t7142 := AffineClosure.negative t7128 l7128
end W113Vega13.C00

namespace W113Vega13.C00.N7066
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7066
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7066.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x6fbb9868bc89d70,0x1001010121100,[.raw 2 0x1f7775f 8 0x136020131020104]⟩,⟨2,0x1dbbd3b9e7a440e,0x2001010111000,[.raw 2 0x3f7757f 10 0x1390201350133013106]⟩,⟨2,0x6734b1653b7001c,0x1001010121000,[.raw 2 0x1f7777f 10 0x1390201310202020106]⟩,⟨2,0x10a402f3b73de570,0x1001010101112,[.raw 2 0x1f77757 8 0x137020104013102]⟩,⟨2,0xa7b3bd2b54d5668,0x110101011002,[.raw 2 0x35ddd7f 8 0x131020304013502]⟩,⟨2,0x87133c9607f1d10,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b0205380a320f2c14240a230219061602151411]⟩,⟨2,0x25b4b9fbd777442,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x24f5f41c55cdb5a,0x110101020001,[.raw 2 0x35ddffd 8 0x131020136020104]⟩,⟨2,0xb597f4af1a65d2e,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020134020604]⟩,⟨2,0x1e18a6db7beffb6,0x110101211000,[.raw 2 0x35ddd7f 29 0x5390f380a310a300a2f052c0a2b0a242823041e061d0a032319013502]⟩,⟨2,0xe57f6839733cd4,0x110101020101,[.raw 2 0x35ddfdd 10 0x1310202040139020104]⟩,⟨2,0xb5c74e700a8afe,0x110101020111,[.raw 2 0x35ddfd5 10 0x1310202020106013902]⟩,⟨2,0x22f61fa1b038c1a,0x110121000111,[.raw 2 0x35ddfd5 23 0x5340531052b0a24021f021b02190215020e0f13013902]⟩,⟨2,0xf1ccc104406ed44,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x811e3303dc8e3fe,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x132020134020004]⟩,⟨2,0x1aebef09c9fb864,0x1001101210000,[.raw 2 0x1f5ddff 10 0x1320201340223020006]⟩,⟨2,0x88aa0f96aada6b4,0x110210001111,[.raw 2 0x35f7f55 8 0x134020004013202]⟩,⟨2,0x248703ca2f55f4,0x110010201111,[.raw 2 0x35f7f55 10 0x1340223020006013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7066.length) := [(0x4ab27b960fd17338,1,14),(0x70b8f6d03362506,2,39),(0x285fc68c46db6200,3,14),(0x15deea6cd0e74138,13,51),(0x1001344d684413e0,14,19),(0x56d093082fabbfc,14,34),(0x2eae392d73550e,14,39),(0x1a3076d799be2fb2,14,44),(0x10d1d26c0a9630ae,14,53),(0x1d2fd5aa36693a86,15,51),(0x1ab55dc5e654900a,15,55),(0x3b5472e01a8c15c,15,57),(0x8a021c4a4e62a5c,16,29),(0x182ba361b44201e2,16,43),(0x301522d4916ce788,17,35),(0x23a525a94a1296c,17,43),(0x863bf0c41c1ef1c,17,51),(0xdf523ac5a11f440,18,52),(0x8345a7e95db252c,19,43),(0xa8c636a1c45aff8,19,51),(0x3636cba470c252ac,22,36),(0x88488846a752aac,22,46),(0x8059578c34206a6,22,51),(0x6176ea7c14c240e,22,52),(0x1956005199b816fe,22,53),(0x1e1f34118d00ae28,25,43),(0x3249aa7f0d55b9c,25,52),(0x12735c332306b78c,25,55),(0x106650f92df597ac,26,43),(0x41695d177ebbce0,26,51),(0xb0d943b926581e4,26,53),(0x222348375b8dd7fc,26,57),(0xa5257f0d9aed4a8,28,52),(0x473fdcad45aca804,29,34),(0x345cd05ad7510e80,29,35),(0x57cdefd4f0b903fe,29,49),(0x2e230bb1483f5e84,29,50),(0xd723708a9f18282,29,51),(0x78402105396a30c,30,55),(0x5209e2d7841b7ca,31,44),(0x10311583e97aa224,31,52),(0x4d6fd615293b070,32,43),(0x1c49d939ffc81856,32,51),(0x1f8be735ce567a5c,32,55),(0x1a1f97e3396ffee4,32,57),(0x85c22bf050dd6af8,33,36),(0x1b03017324c7f22a,33,44),(0xa76b09571e106bc,33,51),(0x2f5306cef569d000,33,57),(0x36e1a6cd918e6c50,35,43),(0xb726155bf1fd44e6,35,46),(0x690c49ae5fd73c4c,35,52),(0x64e654e93e650a82,35,53),(0x82bd95d2dd3f1c82,35,55),(0xbd974460bc686f26,36,47),(0x1c7a047c8da24c6c,36,55),(0x105d3b382060409,39,43),(0x6e1df16eb40a1b8,39,47),(0x2fa0253d810ba37,39,50),(0x5d56e4823ffa785,40,57),(0x457752aa50a3696,41,57),(0x90a4ea6e55090,42,57),(0x4f7257364bfe26cc,43,43),(0x1324bf5df8bfab88,43,51),(0x16cd62236ffce25b,44,46),(0x37b3e871acd4719a,44,47),(0x3c0b7f2a7ba15e89,47,55),(0xe7da4b798a5ff89,48,52),(0x4f7cba31d25a8de2,49,55),(0x1567689a548ba933,49,56),(0x561faba0ffeb0b06,50,50),(0x7c3f7fbdb511154e,53,54),(0x4cbc5ff9b6f60220,55,56),(0xe8ec67927733cb5,56,56)]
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
theorem conclusion : AffineWireTree.Solves t7066 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7066

namespace W113Vega13.C00.N7068
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7068
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7068.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,59521,0x110101021100,[.raw 2 0x35ddf5f 8 0x13a02012d020104]⟩,⟨2,44362,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,10311,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020134020604]⟩,⟨2,45052,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013902]⟩,⟨2,83317,0x110101011002,[.raw 2 0x35ddd7f 8 0x131020304013502]⟩,⟨2,94314,0x110101020001,[.raw 2 0x35ddffd 8 0x131020136020104]⟩,⟨2,11923,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b0205380a320f2c14240a230219061602151411]⟩,⟨2,34062,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404012c02]⟩,⟨2,42643,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380135012b06012c02]⟩,⟨2,69787,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304012d02]⟩,⟨2,0x1b1c2,0x1001010101112,[.raw 2 0x1f77757 8 0x137020104013102]⟩,⟨2,12256,0x1001010121100,[.raw 2 0x1f7775f 8 0x136020131020104]⟩,⟨2,4876,0x110101000112,[.raw 2 0x35ddfd7 8 0x13902012d020304]⟩,⟨2,0x268a7,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,89239,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x132020134020004]⟩,⟨2,0x1b4ac,0x110210001111,[.raw 2 0x35f7f55 8 0x134020004013202]⟩,⟨2,17645,0x1001101210000,[.raw 2 0x1f5ddff 10 0x1320201340223020006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7068.length) := [(2189,0,0),(3443,0,1),(3325,0,2),(5436,0,3),(5143,0,4),(4406,0,5),(4987,0,6),(5370,0,7),(4693,0,8),(4476,0,9),(5363,0,10),(4355,0,11),(3920,0,12),(3452,1,1),(6208,1,2),(4915,1,3),(4258,1,4),(4103,1,5),(5356,1,6),(5057,1,7),(5654,1,8),(4689,1,9),(3132,1,10),(3326,1,11),(4551,1,12),(0x7027a,1,14),(0x1e7908,1,43),(0x7ab6e,1,55),(3059,2,2),(4629,2,3),(3792,2,4),(4390,2,5),(5026,2,6),(4735,2,7),(5991,2,8),(4721,2,9),(3900,2,10),(3646,2,11),(5099,2,12),(2294,3,3),(5032,3,4),(4338,3,5),(4393,3,6),(4616,3,7),(3793,3,8),(4226,3,9),(4837,3,10),(5731,3,11),(4336,3,12),(0x568ed,3,14),(0x3a3e43,3,45),(0xa1ffb,3,52),(0x1ef08e,3,56),(3050,4,4),(4999,4,5),(4814,4,6),(5015,4,7),(3440,4,8),(5091,4,9),(3572,4,10),(4164,4,11),(4353,4,12),(2776,5,5),(4479,5,6),(4329,5,7),(4576,5,8),(5503,5,9),(4018,5,10),(3983,5,11),(5654,5,12),(2077,6,6),(4513,6,7),(4232,6,8),(4455,6,9),(4490,6,10),(5542,6,11),(5219,6,12),(2317,7,7),(3734,7,8),(4272,7,9),(4745,7,10),(5733,7,11),(4246,7,12),(2339,8,8),(4332,8,9),(5457,8,10),(6432,8,11),(5519,8,12),(2746,9,9),(3639,9,10),(4193,9,11),(5828,9,12),(3664,10,10),(5662,10,11),(3437,10,12),(0x22d17,10,55),(1347,11,11),(2591,11,12),(2543,12,12),(23924,14,29),(83350,14,51),(0x201c8,18,35),(0x271d1,18,47),(71048,18,54),(0x3f2a8,18,58),(0x5c9e1,19,35),(0x301f0,20,43),(0x86156,22,36),(8526,22,39),(0x27f0f,22,43),(70290,22,44),(34810,22,46),(3527,22,51),(62192,22,52),(0x1a42a,22,55),(0x40fdf,25,52),(14057,29,39),(0x21f50,29,44),(0x59889,29,56),(0x68129,31,52),(78101,32,52),(0x7b4a9,33,52),(26607,34,46),(0x1db72,34,51),(0x66d82,34,56),(0x7caaf,35,36),(0x42162,35,43),(0x6cb0f,35,44),(0x2df6e3,35,46),(0x1e54f,35,51),(0x2391fa,35,52),(0x3e48a4,35,55),(3391,36,47),(0xb1dfc,36,54),(0x719c8,36,58),(2799,39,43),(9407,39,47),(7544,39,50),(50019,39,54),(15111,39,58),(0xc1097,43,43),(0xa992d,43,47),(0xbcedb,43,48),(0x5d1e2,43,51),(0x2897c,44,52),(0x2bf9b,44,57),(0x3d4ca,46,52),(0xb5fa5,47,51),(0xb2a6e,47,52),(44760,49,52),(0x1cacd,50,50),(0x64a74,51,54),(0x2e49a,51,55),(0xcdfe7,51,56),(82884,52,54),(0x115ea8,52,55),(0x73475,54,55),(0x42545,55,56),(0x1c3fd,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(382,![2,25,-1,-1,27,-8,-25,6,-32,-8,-13,40,36]),(803,![8,40,8,8,31,-15,-5,14,-29,-8,-36,10,0]),(544,![40,-24,-31,20,20,-19,-16,29,10,-23,8,-22,-34]),(855,![33,21,18,-17,4,1,-15,-17,-32,-6,-5,40,5]),(268,![35,-37,-40,17,17,-18,-8,19,-12,-24,34,16,-38]),(1334,![7,-29,-31,-3,40,32,-7,-4,-32,29,-32,-16,25])]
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
theorem conclusion : AffineWireTree.Solves t7068 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7068

namespace W113Vega13.C00.N7069
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7069
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7069.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x1dde80d7ce9063d10644e,0x200100111100,[.raw 2 0x3fdf55f 19 0x12b021e3a053819331e2c01280c0e0a0d550f]⟩,⟨2,0x5b21251c5123a2d9ea3e,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b020f3a0f38052f052c021e021d021c0419021608151e15]⟩,⟨2,0x1113ba72d02d8cb401c1c,0x110101011002,[.raw 2 0x35ddd7f 8 0x131020304013502]⟩,⟨2,0x765bafc016a1fdccecc1,0x1001010101112,[.raw 2 0x1f77757 8 0x137020104013102]⟩,⟨2,0xec246e56c0426055c024,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020139020304]⟩,⟨2,0x218843d807ce05598ef9,0x1001010100112,[.raw 2 0x1f777d7 8 0x135020131020304]⟩,⟨2,0x1552ab5a4bbf247bd673c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404012c02]⟩,⟨2,0x49785e2390e9877eec90,0x1001010210001,[.raw 2 0x1f77dfd 21 0x12d02013901330130012f012c012b022302010211]⟩,⟨2,0xc37f2d6339eabb0447d8,0x110101020001,[.raw 2 0x35ddffd 8 0x131020136020104]⟩,⟨2,0x11aef5b50c161f38b2e,0x110101010002,[.raw 2 0x35dddff 8 0x131020137020104]⟩,⟨2,0xfe69bc025cfcb2e6354c,0x110201000111,[.raw 2 0x35fdfd5 10 0x1390201340130012d06]⟩,⟨2,0xb732c1be8b6cb26f21e6,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304012d02]⟩,⟨2,0x15230982eb3782f49827a,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13a02012a012901280127012614214620141a01af11]⟩,⟨2,0x76ffa0f3ae205cf83663,0x1001010100012,[.raw 2 0x1f777f7 19 0x13a0205380a3705360a3106210220021b140f]⟩,⟨2,0x2f9c303079e059c4aa4c,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x105ad4badc0399275f2d6,0x100200111100,[.raw 2 0x37ff55f 29 0x12b020a3a053805370533053205310a2f0a2e021f041d0214020e0f19]⟩,⟨2,0x7c07c506811f3f388022,0x1001210101100,[.raw 2 0x1f7775f 12 0x13701340132060131020104]⟩,⟨2,0x3a02ff4072462a1a83d0,0x1011010200011,[.raw 2 0x1d77ff5 10 0x13a020a04012b020604]⟩,⟨2,0x3a30ffc431a9f5a36164,0x110101020011,[.raw 2 0x35ddff5 8 0x131020104013602]⟩,⟨2,0x9ce14ad83af3bf81a337,0x1001010101012,[.raw 2 0x1f77777 10 0x13a0203040131020204]⟩,⟨2,0xbbd65fa53105a1e74ef0,0x110121000011,[.raw 2 0x35ddff5 8 0x12c022404013602]⟩,⟨2,0x2d5f988407c5913c4de6,0x1001210110000,[.raw 2 0x1f775ff 12 0x1340132012d060139020304]⟩,⟨2,0x402e362339683506862,0x10210101100,[.raw 2 0x3df775f 25 0x12f020a3a0539053805330a2e0a2b041d02180212020e0f15]⟩,⟨2,0x18701660fb5536d8b18,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201380135012b06]⟩,⟨2,0x1f1cff9f2d4c55792ae4,0x1000210111000,[.raw 2 0x1ff757f 16 0x13a0138012f012e012b0a0139020904]⟩,⟨2,0x452b9a84e035588c179a,0x1001201110000,[.raw 2 0x1f7d5ff 23 0x13202053a0a370f340531052d0421021f021d02101413]⟩,⟨2,0x99a9d2d66e84aa75c01c,0x1001210100110,[.raw 2 0x1f777d7 12 0x13501340132060131020304]⟩,⟨2,0xc481f0ff3eed12cd79c,0x110021010011,[.raw 2 0x35fddf5 16 0x1340131012e02230801370134013206]⟩,⟨2,0x2179974e7533b38ce4ca,0x1200100111000,[.raw 2 0x1fdf57f 12 0x13a0138012b06012c020204]⟩,⟨2,0xff180f88bc6a3b72eb8,0x110210000111,[.raw 2 0x35f7fd5 10 0x1350134013106013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7069.length) := [(0x45cafb412f31a2a1a842,3,40),(0xc0196df803934b9ae148,13,58),(0x158700edabc6b32d8f664,14,14),(0xf62ffd16e04c60b1bbd4,14,22),(0x16a5fa035765d0c574fd8,14,31),(0x25a7571f830f7580e520,14,39),(0x4a0f23024410d92eb5d8,15,55),(0x1a08701027869f9d3518c,16,51),(0x324bfc3e0ff64ba67adf4,16,54),(0x13032e16e7c4bdb2c7ebc,17,43),(0x2ef0beac9d32dc86c791c,17,52),(0x5e1997d53d4c79c18210,18,52),(0x11e5079e66ffb671e0a9e,18,54),(0x3599e9f489edc5267380a,21,58),(0x16292d61ad59543e915c,22,31),(0x35ac08ef221a5560c6cc,22,55),(0xfc1e2bf398f7bfd6af30,24,32),(0xe2973d10e2329703d738,24,43),(0xe50e7c7cb37f973dbbfe,25,50),(0x4c526ad521eb41321766,25,58),(0x363caed85cae85b3e3038,26,54),(0x40b44d7b7e18f77b8e108,26,56),(0xa548c05c238552a9805ca,26,58),(0x55f3075ffd5f2b914bae,27,56),(0x640baf767176da669df8,28,49),(0x2a2868511492a7a30ea8,29,31),(0x2a45092c9532f600c4f2,29,39),(0x36e7783230a5861df66,29,41),(0x4d351d768aa32fc3d80,29,42),(0xaf02fb86988d22e42f6a,29,46),(0x1a4535f0d3984e94f3956,29,49),(0x285957d7f2be991110d8a,31,52),(0xef3a0b710d5a293e4fe,32,39),(0x350e158f9ffec4bc29286,32,47),(0x3100e65bc490ce8954a1c,32,50),(0x35e1d43761aaad4ba1bda,32,55),(0xf6e40ca7b92f50920414,33,52),(0x660ffe9ba9482c96aa8e2,33,56),(0x6c7f4adef85820e4130e,38,43),(0x4819ae27364bb86f4705,38,48),(0x524346e3d90f2756f6ba,38,50),(0x1e86558145353659b07e,38,55),(0x7d28b1b0bf69e7b6e6b7,38,56),(0x12f831802647ce98eaafb,38,58),(0x5175b855ac4199e67f1f,39,46),(0x572583afbf6762b4f38c,39,47),(0x284b17a1dfaabec29c08,39,49),(0x4ecb7ad55de93f29d99d,39,50),(0x6f9ce0db4e1fceb0e76c,39,52),(0xf64a60d6e2a4852b0a95,39,54),(0x82846e738d11df687cf4,39,57),(0x6126331c94dc4bf8dc19,40,44),(0x473541214d90ea934886,40,47),(0x5178d04add38419a3e18,40,54),(0x77696720f56ffb2eb697,40,56),(0x369c1ec1bebecc1138d7,41,50),(0x17905fe26aec36c9e6cd,41,56),(0x9a941db957dd266d991,42,47),(0x6a2e4ed514761401a738f,47,47),(0x2367a18aa357e79899a0c,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t7069 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7069

namespace W113Vega13.C00.N7072
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7072
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7072.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xa096b3d64920dd546,0x10210101100,[.raw 2 0x3df775f 12 0x12f02013a0133012d020108]⟩,⟨2,0xc8ebe37444f3b535e,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x8641dca0b36cfe6e2,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020133012d012c06]⟩,⟨2,0xa662eb477073ef9e4,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0xee81caa14c1ddbc72,0x110101010002,[.raw 2 0x35dddff 8 0x131020137020104]⟩,⟨2,0x367c9a16193df090c,0x110101011002,[.raw 2 0x35ddd7f 8 0x131020304013502]⟩,⟨2,0x7947bd9df79165194,0x110101020001,[.raw 2 0x35ddffd 8 0x131020136020104]⟩,⟨2,0xffec779f5f246698,0x1101201010011,[.raw 2 0x177ddf5 12 0x13a0133012d020108012f02]⟩,⟨2,0x20d21fdd57e2f53de,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b020a330a320531052f052d0f2c0a240a23041906161415]⟩,⟨2,0x75f86cfe93547b132,0x110101001112,[.raw 2 0x35ddf57 12 0x13801330131020308012d02]⟩,⟨2,0x3acc307028e7367b6,0x1001210100110,[.raw 2 0x1f777d7 12 0x13501340132060131020304]⟩,⟨2,0x10d7c80242de438848,0x1001010110002,[.raw 2 0x1f775ff 12 0x12d02013801330131020308]⟩,⟨2,0x2f04f76492bb08c6a,0x1001010111002,[.raw 2 0x1f7757f 12 0x12d02030401380133013106]⟩,⟨2,0x1a0159a41fad2aeae,0x101201010001,[.raw 2 0x377ddfd 12 0x13a020133012f012d020108]⟩,⟨2,0x299a515c2e88f73ca,0x10110201100,[.raw 2 0x3dd7f5f 14 0x12f02013a0133012d022302010a]⟩,⟨2,0x4cb6e9a121c7585e,0x1011011200011,[.raw 2 0x1d75ff5 25 0xa330a320531052f052d0f2c0a240a23041906161415012b02]⟩,⟨2,0x7915ed26c68ef9fa8,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x132020134020004]⟩,⟨2,0xb66b949d6d19b2e6,0x110120101100,[.raw 2 0x35df75f 32 0x19373234323101af2f192d4b2c01af2b0328022732231e101e0e02ac19012e02]⟩,⟨2,0x79b4ccca63d2c6b2,0x1010210101100,[.raw 2 0x1df775f 12 0x133012f012d06013a020104]⟩,⟨2,0x32ee266d8693acdce,0x1010210101110,[.raw 2 0x1df7757 12 0x133012f012d020108013a02]⟩,⟨2,0x75d0315378210f44,0x110010200111,[.raw 2 0x35f7fd5 12 0x13501340131022308013002]⟩,⟨2,0x51cab6687d60b0a12,0x110210000111,[.raw 2 0x35f7fd5 10 0x1350134013106013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7072.length) := [(0x334168eec924cfd604,3,26),(0xaabffbda42e7e1cfa,3,38),(0x1a8efa702538753e4,3,40),(0xd10884d6e9ecc8a44,13,55),(0xfd89027d8d56a998,14,44),(0xdc014f4a645e8d530,14,51),(0xf1e17b3b445d170a8,14,55),(0x5b78d7809297638e8,14,56),(0xdf01a789f4431c0d8,15,51),(0x5237cd09b6a2457e0,16,35),(0x18b5afeefd552dbee,16,51),(0x4f368e43d7d9f0e8e,16,57),(0x150d6fd17d3961b57c,17,51),(0xfc4f511e543380b5e,18,54),(0x9bc042d4c6c3390c8,18,57),(0x1df6729358025e050,19,43),(0xd3d1a5fe0028753c4,19,54),(0xf2be546368d55fd1e,19,57),(0xc1d913d466b3180ea,20,51),(0x204e12294a7c6c0abe,21,52),(0x2ff25204b51c973ac,22,46),(0x35bae0bc8bb048f5d4,22,58),(0x2069784d1031433164,24,35),(0x43d7e8ec5fdfc8e82,24,51),(0x225c4200670399cfc0,25,35),(0xd8b34d5596cdf1110,25,43),(0x5e876f3bbbaa25ee68,26,35),(0xa6fc7b1297f58de3c,26,43),(0x1ab4c0744b826bb7cc,26,51),(0x48b1b8efd7e384d4a,27,51),(0xa9ab677a2f463b00e,29,48),(0xa13d718bc5329b234,29,50),(0x26046d2d0c9c537a56,29,51),(0x2d37182f5a0cca2c7e,29,58),(0x2f583dce03894fb44,30,52),(0x10e978cdf68e0ab4ee,31,44),(0x41dcfce7065d04914,31,52),(0x46321cdf5625c502d4,32,36),(0xcc0850b464d4dff4,32,39),(0x1021d83ff8f6d6608,32,52),(0x1d6a0deaef87a35100,32,55),(0x5691e290c2b40e9b60,32,58),(0x1d91868145aec92700,33,51),(0x22137c857591e65684,33,52),(0x6e56e3c14bf58461a,33,55),(0x347c695f056fb4c42a,34,54),(0x1980219a46931f408,35,39),(0x8b226b7bd7d3359144,35,46),(0x41eb537185009f0e8a,35,53),(0x111fae07c7951f2c12,36,57),(0x9afee8ffcc932917,39,46),(0x29d3eafb3d4fd212f,39,47),(0x176f27ffad9f2eda4,39,51),(0xce2ea7a9f8b85abe,39,52),(0x3239b745fe2a7666,39,56),(0x5ce4734d1146bc03f,39,57),(0x5510a1108e969ec0d2,43,43),(0x15eac7adec845a8eda,43,51),(0x43b9802f086abb50e3,43,56),(0x128314a73b90467176,44,44),(0x3f77bd77495161ce3,44,46),(0x14404d89bfa39603f,44,55),(0x4ad811dc64734b972f,46,56),(0x6ca54c6aaed670cc88,47,47),(0x22d96ad96ca2b4745,47,58),(0x393bbf153cba08436,48,48),(0x4606d6f24565e66476,50,50),(0x7be4cc79915d1b699,51,52),(0x231cf1b4294c5522f,56,56),(0x3ed323b8cb0cdab8ec,56,57)]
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
theorem conclusion : AffineWireTree.Solves t7072 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7072

namespace W113Vega13.C00.N7073
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7073
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7073.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xc83792e1e3be162bc,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0xb7dead9853ab1a754,0x120101010001,[.raw 2 0x37dddfd 8 0x13102013a020904]⟩,⟨2,0xa7cfb35889eef718,0x1001210101110,[.raw 2 0x1f77757 10 0x1350134013006013102]⟩,⟨2,0x2aa8395ddc9ba2990,0x1021010101110,[.raw 2 0x1f77757 8 0x13a020904013102]⟩,⟨2,0x4bb98a71ffd75dbe0,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020133012d012c06]⟩,⟨2,0x9b254ca61522b63a8,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x1f13891391f5eb030,0x101101210000,[.raw 2 0x375ddff 12 0x132012c012b06013a020004]⟩,⟨2,0x25069e12f3ef27500,0x1001010101112,[.raw 2 0x1f77757 8 0x137020104013102]⟩,⟨2,0x2d8a7d9fa47efc828,0x1010010201111,[.raw 2 0x1df7f55 12 0x13a0200040132012c012b06]⟩,⟨2,0x1e30a40febd24b232,0x110101000112,[.raw 2 0x35ddfd7 12 0x1380133013106012d020304]⟩,⟨2,0x2b34aac89cdad96d6,0x110101001112,[.raw 2 0x35ddf57 12 0x13801330131020308012d02]⟩,⟨2,0x1b9afbf15268033b6,0x110101021001,[.raw 2 0x35ddf7d 10 0x1310203040139020104]⟩,⟨2,0x5dec417b83bc577c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404012c02]⟩,⟨2,0x15fde6e69d870d30a,0x1001210101100,[.raw 2 0x1f7775f 12 0x13701340132060131020104]⟩,⟨2,0xc512f4359eda7b9e4,0x1001010110002,[.raw 2 0x1f775ff 12 0x12d02013801330131020308]⟩,⟨2,0x190553d2b8fdbb53a,0x1001010111002,[.raw 2 0x1f7757f 12 0x12d02030401380133013106]⟩,⟨2,0x5a9c4f558c609136,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b020a3a0537053314322331192c012714240a230e1912163717]⟩,⟨2,0x108c58f31458cc018,0x1020010101110,[.raw 2 0x1ff7757 8 0x13a020131020904]⟩,⟨2,0x247886a84127d4374,0x1010010201110,[.raw 2 0x1df7f57 32 0x13a02733841325a31412c732b012a012801260a20141d0a1b1419381201ff1b]⟩,⟨2,0x48c4eeed16c23520,0x121101010001,[.raw 2 0x375ddfd 8 0x131020904013a02]⟩,⟨2,0x26a5eead7367348dc,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x132020134020004]⟩,⟨2,0x5fc12a2c2ecfd1fd0,0x110210001111,[.raw 2 0x35f7f55 8 0x134020004013202]⟩,⟨2,0x2faa7886644fc6,0x110120001110,[.raw 2 0x35dff57 29 0x134027d371932019631192f642e192d192b0227032664233c1901fa17]⟩,⟨2,0x677f067dabc80936,0x1011011200011,[.raw 2 0x1d75ff5 27 0xa3a0537053314322331192c012714240a230e1912163717012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7073.length) := [(0x1334cbf6aad3eceec8,3,14),(0xf5d6bf970821dac70,3,40),(0x157d55e7c845d224e,3,42),(0x3389a96c43deac4a,9,39),(0x2375a03da069e6ea8,13,51),(0x563767322060e9728,14,18),(0xfe4fe1a4f0af609d0,14,44),(0xa74fc4d787864cf44,14,51),(0x1af0a6ddcadd00dd08,14,52),(0x14ca115619ef98eaa,16,55),(0x67a83c94aaba791e4,17,43),(0x3c89e9d57d58f4eba,17,51),(0x48246883c87252704,18,35),(0x84c823b6ff55b16d0,18,55),(0x384c760fe733814730,18,57),(0x59e359ccc5638f20a,19,46),(0x7b122185a3f47205c,19,57),(0xab9691b8199493dac,21,52),(0x353ac200981039c8a,22,45),(0x9ffa4a70a89cdd5be,22,52),(0x67d730d2110e6a50c,24,51),(0x77c2ac3490bcbcde6,25,43),(0x1062ba44e61701d636,26,51),(0x382bfb62c25bd7458,29,49),(0x1bc2e2a51aae29516,29,51),(0xf468b8fbf8f4a97ea,30,55),(0x13a7e844fcec38d5ac,31,52),(0x241f864300e9bcd3a,31,55),(0xc527379365142057c,32,43),(0x64d9fcd1bc53774a8,32,52),(0x20ff96d59367c48e0c,33,36),(0x102c13985325ee27c0,33,51),(0xe82fc91146493fe6c,33,52),(0x1436cf448b8d11cc8c,34,46),(0x100c656c79dd2b1930,35,43),(0xe6de451cbe1c493214,35,46),(0x3cc2f2b581d7af6cb0,35,55),(0x19544a557873f67856,36,54),(0x1111053f8cb89e4b6,39,43),(0x14f0a9d27b87c9e85,39,47),(0x47c09845d502e4b7a,39,50),(0x1bb39a12db3c20c68,39,51),(0x164a2b247d97b959a,39,52),(0x461312e8d5ddd6a8,39,55),(0x1059857ac3e5e0c73,39,56),(0x117f6badcfaa59fb9,39,57),(0x2e62546065f765c721,43,43),(0x9758c895b95e644d1,43,56),(0x28fc48321ade5cb924,44,46),(0x5a03e28c2287251db,44,49),(0x754def0508161a1d7,44,54),(0xc20ec411b0e0a935c,44,55),(0x4084901070ebc1f90f,45,58),(0x1d87097b164af80df7,46,49),(0x24765647377690ade,46,51),(0x233f5648a50be581e1,47,47),(0x4349f3f609fa2dd1d0,47,50),(0x1349181bb53d7f74b1,47,52),(0x9fee640cd84f1c60c,49,49),(0x12bbae728d39b92b83,50,50),(0x14d1b69247ad116df3,51,51),(0x3032dfffa9690c0c6a,51,54),(0x139b5ac10da087032f,52,56),(0x35703b87447ffa4e03,52,58),(0x3c56f4874af6559452,53,58),(0x217b9ba1d89596b435,55,56),(0x21a0781a25fd06e17d,55,58),(0x424b1983d30e24db49,56,57)]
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
theorem conclusion : AffineWireTree.Solves t7073 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7073

namespace W113Vega13.C00.N7074
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7074
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7074.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x32c52322babdff320e,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b020f390f320a2f052d052c0a230419041604150210020e040d1e19]⟩,⟨2,0x9455d54972ab4549c2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4cec9f3850ace8c02,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x51226701f9ec61393e,0x110201010001,[.raw 2 0x35fddfd 10 0x1310201350134013006]⟩,⟨2,0x1dc508463e07be47c4,0x110101020001,[.raw 2 0x35ddffd 8 0x131020136020104]⟩,⟨2,0xdf5fb6a9d50a7bbea,0x110101010002,[.raw 2 0x35dddff 8 0x131020137020104]⟩,⟨2,0x347ba2ba2c8a94e364,0x1001010101112,[.raw 2 0x1f77757 8 0x137020104013102]⟩,⟨2,0x83efc2deccc42652e,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x37a6a5f6382387c8d4,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x2fe917adf8038c6c50,0x120111100,[.raw 2 0x3fdf55f 12 0x12f012e012b06012c020c04]⟩,⟨2,0x28beb292bbcdd94648,0x110101001112,[.raw 2 0x35ddf57 21 0xf390a380a370f33053106210220021b2311012d02]⟩,⟨2,0x117020c9b98bddd942,0x110101020011,[.raw 2 0x35ddff5 8 0x131020104013602]⟩,⟨2,0x1c3875d5992f3d7ee0,0x1001010210001,[.raw 2 0x1f77dfd 30 0x12d025a395a38413303271e234c200a19041606140a130a10640101e619]⟩,⟨2,0x509ef9acd02ee561b0,0x1001010110002,[.raw 2 0x1f775ff 21 0x12d020f390a380a370f33053106210220021b2311]⟩,⟨2,0xfc3292907d429be30,0x110121000011,[.raw 2 0x35ddff5 8 0x12c022404013602]⟩,⟨2,0x52f3410e65ea615e,0x110201010011,[.raw 2 0x35fddf5 12 0x13102010401370134013206]⟩,⟨2,0x7a7516c7c9ad3adc8,0x110101001012,[.raw 2 0x35ddf77 10 0x1390201360135013106]⟩,⟨2,0x112a8b9d95d7102bac,0x1001201110000,[.raw 2 0x1f7d5ff 23 0x1320205390a37053514340f31021f021d041a02101913]⟩,⟨2,0x89fb05e1aefcb0a0a,0x101021010011,[.raw 2 0x377ddf5 12 0x12e012c012b06012f020c04]⟩,⟨2,0xba66de6f965768828,0x1001210100110,[.raw 2 0x1f777d7 14 0x135013401320601390136013106]⟩,⟨2,0x10027a59b6d942c7de,0x110021010011,[.raw 2 0x35fddf5 16 0x1340131012e02230801370134013206]⟩,⟨2,0x154ba0a25d9d4dbc48,0x110210001111,[.raw 2 0x35f7f55 23 0x5390a37053514340f31021f021d041a02101913013202]⟩,⟨2,0xe08e3e76d1745ed16,0x110101201110,[.raw 2 0x35ddf57 30 0x5a395a38413303271e234c200a19041606140a130a10640101e619012d02]⟩,⟨2,0x48a80cce7b931644c,0x1011011200011,[.raw 2 0x1d75ff5 29 0xf390f320a2f052d052c0a230419041604150210020e040d1e19012b02]⟩,⟨2,0x14a69fbffaf722e982,0x1010120101100,[.raw 2 0x1ddf75f 12 0x12f020c04012e012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7074.length) := [(0xe9ddd0cbf2047bfec,2,39),(0xaa824474550c0de264,13,46),(0x22cc400bb40e892522,13,55),(0x89b83403ee1a92cc00,13,57),(0x472695779d24d383a8,14,14),(0x2f442cdb3a5626f3de,14,51),(0xce9a6e77d98c73d98e,14,52),(0x6e9c771e0e74d2618a,14,55),(0x8b9bde8c99d5ee643c,14,57),(0x5cb202e1ffa839aec2,15,43),(0x43b3f7430a4c1247a,15,55),(0x7d97b75cb279834cb2,15,57),(0x58447a8dba30b28b50,16,43),(0x1809f1c1993608bc0a,16,51),(0xd6d9c5de7bc0a1fda6,16,54),(0x12be515f823236d9186,17,43),(0x2a6fa5589b5146cc22,18,52),(0x16160a56ece7070b316,18,54),(0x31c875ee0cb797a79e,19,43),(0x248f53deb90b00ff50,20,25),(0x5e8859b674ac4de7bc,20,36),(0x2a444e646774281a48,20,50),(0x109a2011b93f116db6,21,50),(0x2d0307f00f75afd050,22,31),(0x3ce263a9315e2d6d54,22,36),(0x3d246d7cd91eb3efa0,22,45),(0x6c053659fd0598860a,22,46),(0x447579405f485c0cfe,22,47),(0x57d553140f1ed79896,22,55),(0x25fa1b4451470e4d64,24,35),(0x394a2d3ddd5cc1a994,25,29),(0xb4fccda4812221263c,25,35),(0x5365ddd2e1e80bc668,25,54),(0x24af6739e0064e287e,25,56),(0xc601b5ba3a948276c8,26,35),(0x17d1afdf79c97b54c4,26,45),(0x99e06ccf2bab23432,28,45),(0x99d93e70a159d1804,29,31),(0x166c9ded656b00900a,29,39),(0x264b17f046634ad02,29,40),(0x2cffa63436b4bea7a2,29,46),(0x71ac42da1bf9ff709e,29,49),(0xb9360404b8769d7a2,32,43),(0xc5a67799f290deb4ac,32,50),(0x53d41ac8f786c749b0,32,55),(0x9aa805071d017b31cc,32,56),(0xa78ca4c4ebb7c6840,32,57),(0x1b518bb4cd189f55a50,33,57),(0x1202ebdac72d5407f7,38,45),(0x258cc2894e32275dc,38,55),(0x31cffff0a93a450260,38,57),(0x17de78bd77f9129858,39,46),(0x2ab114c61b14a7d39e,39,47),(0x266c5bcf06a3c9bc8,39,50),(0x3267cf15364066649a,39,51),(0x53f6df3f76170d64b,39,52),(0x3485de9e66d64c724f,39,54),(0x15c4b5dc97fc9ff7da,39,56),(0x1c87c4897da029652,40,47),(0xcbe9ec46a4d978b60,40,49),(0x3d77e2e07cc42d7d0,41,50),(0x1c87c4897da029652,42,47),(0x25b035bbcf371418b,42,50),(0x7aca2a94a838d9c71,42,51),(0x1c17b2b71176af773e7,47,47),(0xef1c413aae511deb5b,49,57),(0xc579f76fcf15e533f1,50,50)]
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
theorem conclusion : AffineWireTree.Solves t7074 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7074

namespace W113Vega13.C00.N7077
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7077
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7077.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x1cbfa92cdbb3cab01ceaaaa,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020134020604]⟩,⟨2,0xcc58dcd1779e8701e94270,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x113edfe4f6235ca1599ed6,0x100100121100,[.raw 2 0x37df75f 23 0x12b020a3705360a310530052f0f2e0616020e020d1413]⟩,⟨2,0x3cf00d1c5ea27f77006d8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x17c5e07347ff38ab2ffabd2,0x1002100111000,[.raw 2 0x1fdf57f 8 0x13902012c020204]⟩,⟨2,0x8647fffc9bbe0f1546265e,0x1001100211000,[.raw 2 0x1f5fd7f 25 0x13902053505340a31052b1423021f021e02190215020e0f15]⟩,⟨2,0xc205c3cfe05e2d484f15ae,0x100200111100,[.raw 2 0x37ff55f 18 0x12b020139013501330131012f012e012c0e]⟩,⟨2,0xcfef641d788be47ab5d2a,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404012c02]⟩,⟨2,0x38d9db2fa6557510d59fa,0x110101020001,[.raw 2 0x35ddffd 8 0x131020136020104]⟩,⟨2,0xe0c71fdc7852500077b720,0x110101010002,[.raw 2 0x35dddff 8 0x131020135020304]⟩,⟨2,0x51f7fecebf257676bb8d32,0x110201010001,[.raw 2 0x35fddfd 27 0x13102193919350a34052f0a2e052b01270421041f021902182317]⟩,⟨2,0x7c19924f888ac8d0d517b2,0x110101021110,[.raw 2 0x35ddf57 10 0x1370203020206012d02]⟩,⟨2,0x7014725a510259985014a,0x110101211000,[.raw 2 0x35ddd7f 31 0x4b397d3732311930192f192b0428012701fa231e201e1f640301fa19013502]⟩,⟨2,0xc84c88dc489434c7aefb48,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x132020134020004]⟩,⟨2,0xb7399841fa9d433e6d0ddc,0x1001010200111,[.raw 2 0x1f77fd5 31 0x135024b397d3732311930192f192b0428012701fa231e201e1f640301fa19]⟩,⟨2,0xa6aff2d218c907559f9eb2,0x10110201100,[.raw 2 0x3dd7f5f 12 0x12f02013801370135022308]⟩,⟨2,0x56c4a89f2587728536d82a,0x110101210000,[.raw 2 0x35dddff 30 0x64373232019631322f322d322b0129042701c8230a2001e1150135020304]⟩,⟨2,0x133d74888796e786b832fe,0x1001010101112,[.raw 2 0x1f77757 8 0x135020304013102]⟩,⟨2,0x12b18d74dcaef87fda78c4,0x1001210100110,[.raw 2 0x1f777d7 12 0x13501340132060131020304]⟩,⟨2,0x17387e8f900b0b1c1d47a8,0x110011020111,[.raw 2 0x35f5fd5 25 0x53705340a310a2f0f2e0a2b14230221021a060e0f15013902]⟩,⟨2,0x1a6c691cf27b5aaf96d064,0x110011200111,[.raw 2 0x35f5fd5 25 0x53505340a31052b1423021f021e02190215020e0f15013902]⟩,⟨2,0x5ab47a17cabfe68d88a2d0,0x112011000111,[.raw 2 0x35f5fd5 8 0x12c020204013902]⟩,⟨2,0x66bd32f901e0c824c41c,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x12e02012f020b04]⟩,⟨2,0xb7bd6764e6f41aaad5840,0x110120101100,[.raw 2 0x35df75f 8 0x12f020b04012e02]⟩,⟨2,0x38d9db2fa6557510d59fa,0x1010211000111,[.raw 2 0x1df5fd5 18 0x13501330131012f012e0a0139012c012b06]⟩,⟨2,0x878169bd53d86a1b2ca06,0x110210001110,[.raw 2 0x35f7f57 8 0x134020132020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7077.length) := [(0x3674bac6e752f71999fe9c8,3,16),(0x586ac563f187dbcf796f2e,3,40),(0x1fcc6058903d84f1b071cc,3,41),(0x15f03d7d4c7341438fc1ec8,13,45),(0x1bbc9bbd135096dd7517434,14,14),(0x296fad85debd0ade8cf540,14,16),(0x137f77d4c2e2609a9982c8,14,25),(0x52a781336434885af90bb70,14,35),(0x176b19d10bdec5fdc9c74c,14,39),(0x2911c86684275b0dd98ca,14,42),(0x1e0af273beccfef47807cf2,14,44),(0x8761ec57ca0e9730fe2964,16,26),(0x13f733b09e9c1f1ee78aa80,16,33),(0x272196de240d92035939606,16,54),(0xc19d6de0d895cedc19428c,17,55),(0xdd8f8dbc5e2e50e4e07b0c,18,46),(0x1558fcc6f7801eaf09a940e,18,51),(0x2e10d66e2a50b7154c5449a,18,54),(0xb634b054d0be117c46465c,18,55),(0x25000a34e2d77879caac,19,33),(0x116fabe0be65a993a43344c,19,43),(0x154ecd2b1ecc9fc935f19d8,19,54),(0x18794bad07f6f29c42a172a,21,44),(0x18a229a04729f504404d7d6,22,51),(0x29f68d26fe520a861bf8b76,23,57),(0x7b071afaf16bde368aa1d58,24,35),(0x1064122f6555a027253fcb6,24,45),(0x1544f346b97f49ea288441c,25,26),(0xe588a48405571426a35a24,25,29),(0x19e31710dd164f8347a39e4,26,35),(0xf81061cb99f44da17f7fc,27,43),(0x113f5655822b6ecb067a302,28,49),(0xf11866fa441a6a53bab710,28,55),(0x14380e71ecb327f96a7db66,29,43),(0x17917f56d3ff7541b2017d2,29,50),(0x23fd40f89757be803209c8,31,31),(0x25001c9307b574a01ec3bf8,31,49),(0x60c2b06d942fad252b5f70,31,52),(0x6b8af28966cec3abb64fa6,33,55),(0x4783e62955866575b20a16,35,38),(0x7fd9c6d456c4ab5065ea58,35,39),(0x1027cc8c14f42398dd446,36,38),(0x9269a82a068a77d8890e9,38,49),(0x321f4e69b863f445c90955,38,57),(0x160340ba1d0438b0744032,39,43),(0x729c5cb20f2930f0d70c5e,39,47),(0x8ebf15ea0211914d5bb7c,39,49),(0x3bc88ed5c85adcd5905f95,39,50),(0x174edc7d023aa4c64d9664,39,51),(0x60e95f486918da9b15709,39,53),(0x47e4a6c4dd50b5cf8ad842,39,55),(0x1664f6793afec54d143b01,40,46),(0x4e173e1e964de9cbbb1e39,40,49),(0x28b91a27b4132bacec2e9,40,52),(0x126ed1ec722f8a8cd15dc9,40,57),(0xb2da5e76ed99da7f0ee68,41,43),(0x14ac9d4a6584f636cf5b2e,41,46),(0x1ee399778243383031c2c,41,57),(0x257230e44e055649b835ea,42,43),(0x29fbe73c7a55e79ce93cb9,42,47),(0xc5c8acae330597741ebd0,42,52),(0xea3d4c864899c685829fa,42,54),(0x7a476f6582e7a10e5f7a43,42,55),(0x56a24802475ee5c9ca33cf3,47,47),(0x949035c3fd062e9b42627e,50,50),(0x5c05bd7b63e1b70a1f3a41,51,51)]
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
theorem conclusion : AffineWireTree.Solves t7077 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7077

namespace W113Vega13.C00.N7078
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7078
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7078.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,7162,0x110101011002,[.raw 2 0x35ddd7f 8 0x131020304013502]⟩,⟨2,0x20399,0x110101020001,[.raw 2 0x35ddffd 8 0x131020136020104]⟩,⟨2,88172,0x110101010002,[.raw 2 0x35dddff 8 0x131020135020304]⟩,⟨2,55790,0x100100121100,[.raw 2 0x37df75f 23 0x12b020a3705360a310530052f0f2e0616020e020d1413]⟩,⟨2,50695,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404012c02]⟩,⟨2,34912,0x1001010100112,[.raw 2 0x1f777d7 8 0x135020131020304]⟩,⟨2,27157,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b0205330a320531052f0f2c0a240a23041906160a0c1415]⟩,⟨2,69775,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x132020139020304]⟩,⟨2,98369,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013902]⟩,⟨2,7048,0x1001101210000,[.raw 2 0x1f5ddff 10 0x1320201390222020306]⟩,⟨2,0x1c9c4,0x1001010120001,[.raw 2 0x1f777fd 10 0x12d0201370203020206]⟩,⟨2,59636,0x110101021110,[.raw 2 0x35ddf57 10 0x1370203020206012d02]⟩,⟨2,42481,0x10210101100,[.raw 2 0x3df775f 10 0x12f0201380137013506]⟩,⟨2,2038,0x1101201010011,[.raw 2 0x177ddf5 10 0x1380137013506012f02]⟩,⟨2,4503,0x110121001110,[.raw 2 0x35ddf57 8 0x134020604012d02]⟩,⟨2,53193,0x10110201100,[.raw 2 0x3dd7f5f 12 0x12f02013801370135022308]⟩,⟨2,36745,0x110210001111,[.raw 2 0x35f7f55 8 0x134020004013202]⟩,⟨2,33470,0x110012001111,[.raw 2 0x35f7f55 8 0x139020304013202]⟩,⟨2,18343,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,61332,0x110010201111,[.raw 2 0x35f7f55 10 0x1390222020306013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7078.length) := [(7558,0,0),(16122,0,1),(15850,0,2),(15286,0,3),(15535,0,4),(16196,0,5),(16925,0,6),(15110,0,7),(16651,0,8),(16256,0,9),(16390,0,10),(16185,0,11),(15797,0,12),(8128,1,1),(16168,1,2),(16164,1,3),(15817,1,4),(15936,1,5),(15767,1,6),(15940,1,7),(15793,1,8),(16246,1,9),(16044,1,10),(16247,1,11),(15917,1,12),(7989,2,2),(16026,2,3),(15675,2,4),(16128,2,5),(15745,2,6),(16182,2,7),(16019,2,8),(16308,2,9),(16182,2,10),(16051,2,11),(15477,2,12),(0x7192b,2,44),(0x7e58a,2,52),(6601,3,3),(16233,3,4),(16730,3,5),(15941,3,6),(15674,3,7),(16843,3,8),(15202,3,9),(15644,3,10),(15281,3,11),(0x54ce4f,3,12),(0x16d8ca,3,45),(0x20bbab,3,49),(0x140563,3,54),(0x3742e,3,55),(7894,4,4),(16042,4,5),(16644,4,6),(15675,4,7),(16297,4,8),(16305,4,9),(16229,4,10),(16034,4,11),(15636,4,12),(7927,5,5),(15885,5,6),(16124,5,7),(15646,5,8),(16057,5,9),(15812,5,10),(16075,5,11),(16413,5,12),(7435,6,6),(17209,6,7),(15576,6,8),(15421,6,9),(15647,6,10),(15434,6,11),(15372,6,12),(7442,7,7),(16463,7,8),(15950,7,9),(16068,7,10),(16111,7,11),(17079,7,12),(7763,8,8),(15814,8,9),(15879,8,10),(16024,8,11),(15944,8,12),(7859,9,9),(15568,9,10),(15925,9,11),(16453,9,12),(0x295d5,9,51),(7915,10,10),(16023,10,11),(16309,10,12),(7976,11,11),(15500,11,12),(7192,12,12),(22845,15,43),(21053,17,43),(0x5ee83,18,54),(0x3efa9,18,55),(44231,19,43),(0x194fe,20,43),(7991,22,39),(0x22cfb,22,43),(0x4edef,22,44),(0x5c69e,22,51),(18851,22,56),(0x4ef07,24,35),(0x421f8,26,43),(0x64c37,29,35),(0x2afac,29,36),(2687,29,39),(0x3bba8,29,43),(0x20470,29,44),(0x35afc,29,49),(0x6402b,29,51),(0x2d150,29,57),(84585,31,55),(9269,32,43),(82728,33,44),(0x53799,33,52),(0x19058,35,51),(0xb80e0,35,52),(0x2000a8,35,53),(0x1444d7,35,56),(0x11c6ee,36,54),(0x58ba9,36,55),(16841,39,47),(9589,39,49),(23886,39,54),(0x8f7e3,43,43),(0x34ee8,43,48),(0x70764,43,50),(0x134b89,43,51),(0x32f51,44,49),(0x41a58,45,56),(0x76371,46,53),(0x917da,47,47),(42804,47,48),(0x1cc69,47,50),(0x462cb,48,49),(0x535da,48,50),(0x1bf05,48,51),(0xcde9d,48,55),(7101,50,50),(0x4f817,51,51),(0x328dd,51,54),(0x1be99,51,55),(0x7e4b8,52,57),(0xc6ad2,53,54),(0xb00a7,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(5285,![0,4,3,0,1,-1,3,1,-1,-2,-4,-2,-3]),(193,![28,37,39,-9,5,-15,-36,-28,-25,16,-15,40,32]),(11641,![1,-1,-1,4,2,0,-2,3,-1,1,-3,-3,3]),(56576,![2,-4,-4,1,1,1,-2,-1,3,-2,3,-2,3]),(123,![23,9,20,-3,16,-14,-13,-13,-15,-11,-17,15,40]),(945,![9,3,-3,-40,13,8,-27,19,3,-17,-9,-16,-14]),(1357,![26,-3,-4,40,5,-10,-26,31,-21,5,0,2,-20]),(1344,![20,5,12,-13,-13,-40,6,-8,19,-29,34,33,-29])]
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
theorem conclusion : AffineWireTree.Solves t7078 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7078

namespace W113Vega13.C00.N7079
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7079
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7079.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xd0529876ce8,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x132020134020004]⟩,⟨2,0x5dafdad639a,0x1001101210000,[.raw 2 0x1f5ddff 10 0x1320201340223020006]⟩,⟨2,0x7fb3f899f26,0x1200100111100,[.raw 2 0x1fdf55f 10 0x133012d012b06012c02]⟩,⟨2,0xf85854e16be,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020133012d012c06]⟩,⟨2,0x447dcf05546,0x110101020001,[.raw 2 0x35ddffd 8 0x131020136020104]⟩,⟨2,0xe34152027b2,0x1021010101110,[.raw 2 0x1f77757 14 0x1380133012d020902030a013102]⟩,⟨2,0x2e6f2eea724a,0x120101010001,[.raw 2 0x37dddfd 14 0x1310201380133012d020902030a]⟩,⟨2,0x8d24afae4f0,0x120101011001,[.raw 2 0x37ddd7d 14 0x13102030401380133012d020908]⟩,⟨2,0x4c70d098280,0x1001010101112,[.raw 2 0x1f77757 8 0x135020304013102]⟩,⟨2,0x148c2aacd670,0x110210001111,[.raw 2 0x35f7f55 8 0x134020004013202]⟩,⟨2,0xcb3734f4d6e,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b020a380a3305320531052d0a2c02190217041602120f15]⟩,⟨2,0x18b2c902df9c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404012c02]⟩,⟨2,0x5ce26a2794a,0x1021010100110,[.raw 2 0x1f777d7 14 0x1380133012d0209080131020304]⟩,⟨2,0x148c2359f0e6,0x110101021110,[.raw 2 0x35ddf57 23 0x5380a370a36053405330530052c082102111913012d02]⟩,⟨2,0x1839f37a8b66,0x1001010120001,[.raw 2 0x1f777fd 23 0x12d0205380a370a36053405330530052c082102111913]⟩,⟨2,0x9766101ee3c,0x1001010121001,[.raw 2 0x1f7777d 21 0x12d02030405380a370532052b04210218040e0f0f]⟩,⟨2,0x1179be4ee750,0x101101210000,[.raw 2 0x375ddff 18 0x132012c012b0601380133012d020302000a]⟩,⟨2,0x4766b340748,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0xeb52c1fcfe0,0x110120001110,[.raw 2 0x35dff57 8 0x13402012d020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7079.length) := [(0x1213e96dce974,0,52),(0x25e0f75eef0e,1,49),(0x5aef84387b14,3,14),(0xa52a524c0d98,3,24),(0x148010f7a22,3,42),(0x5b726230491f0,3,45),(0x201ca43acc89c,3,47),(0x2ea9f6e0a8c82,3,49),(0xa13acc8d42a,6,52),(0x23e4cdd4bcde,9,39),(0xef829d7bc90,14,18),(0x11931e6d9530,14,44),(0x1c856850d354,14,53),(0x59a71f078b16,16,43),(0x1148f0c11728,16,51),(0x3707f6460494,18,43),(0x17721003ddc6,18,46),(0xfbad7ed11adc,18,54),(0x4069471c1222,18,56),(0x19da3caaa3f4,19,43),(0x70a25c7b092,19,46),(0x4292bcc8283c,19,51),(0xf4348d6d5f4,20,51),(0x8cf810b6c16,20,56),(0x7b58ec753db4,22,51),(0x1242c21d8bcc,22,56),(0x5dc6485e0940,24,56),(0x3e835a008a54,26,51),(0x6d14a08c32d8,29,35),(0x62973516c644,29,43),(0x99bf9400ee0,29,46),(0x587a541c2f06,29,49),(0xf3ccd821ac2,29,51),(0x2303673dae4,31,44),(0x8fc1965dd80,31,52),(0x10f9cf25461a,32,51),(0x272bd0850c8c,33,43),(0x23d971916248,33,44),(0x7303923350a,33,51),(0x8bc566dde52,33,55),(0x2dc4f692d3ce,34,46),(0xbebae304be8a,35,52),(0xc5915e183002,36,43),(0x5dd0d4d31e2e,36,46),(0x366c9a3fcc2be,36,49),(0x14d920ff121a2,36,52),(0x30270ce08bff8,36,54),(0x275e431db19,39,43),(0x91dc2aa78f3,39,47),(0x67eac924394,39,51),(0x61900d1ae362,43,43),(0x3525670849dd,43,48),(0x1512b851c8f1,43,50),(0x67a73563c880,43,51),(0x14600cd22ea1,43,55),(0x572f2112cc65,44,46),(0x1c70d9740d9,44,53),(0xe23032358f7d,45,45),(0xb2a09aaf031e,45,53),(0x36ae03f9e263,46,52),(0x3243c67c41c4,46,55),(0x36d966f86805,47,47),(0xecc136b93bd,47,48),(0x73ef82ac642c,47,56),(0x5011b6876988,48,49),(0x3f19ac740f5e,49,55),(0xfaedc6385568,50,50),(0xf8a1595514c,50,56),(0x5ea6421ace5c,51,51),(0x39edbe0b15e5,51,55),(0x25619302ce74,52,53),(0x3a7f0426ae63,52,54),(0x138f825088809,53,56)]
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
theorem conclusion : AffineWireTree.Solves t7079 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7079

namespace W113Vega13.C00.N7081
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7081
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7081.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xb98ecde1cec,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201370130012c06]⟩,⟨2,0x72bda6a2076,0x110101010002,[.raw 2 0x35dddff 8 0x131020135020304]⟩,⟨2,0xfaaffd75e4,0x1001010101112,[.raw 2 0x1f77757 8 0x135020304013102]⟩,⟨2,0x13e933a43c4,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x4a5bd0a118e,0x110101001112,[.raw 2 0x35ddf57 10 0x1360203020206012d02]⟩,⟨2,0x3e589e2f5cc,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x10df7c090a8,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201360203020206]⟩,⟨2,0x2a31ef87978,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0203040136020204]⟩,⟨2,0xb4e92f905c,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x35c10f0f320,0x111021000011,[.raw 2 0x357dff5 14 0x12c0201370130012f012e012b0a]⟩,⟨2,0x18cfa198402,0x1001010200111,[.raw 2 0x1f77fd5 12 0x13502013401310130022308]⟩,⟨2,0x10738b1190,0x1010210101100,[.raw 2 0x1df775f 16 0x1370130012f060136012e012b020908]⟩,⟨2,0xcca5ea79de,0x1210010000111,[.raw 2 0x1df7fd5 10 0x137020130012c012b06]⟩,⟨2,0x263a02e3ef0,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13702013002]⟩,⟨2,0x1d05bc993dc,0x120111100,[.raw 2 0x3fdf55f 14 0x12f012e012b0601370130012c06]⟩,⟨2,0x178dd132c04,0x101201010011,[.raw 2 0x377ddf5 16 0x136012e012b02090801370130012f06]⟩,⟨2,0xf775afd7dc,0x101021010011,[.raw 2 0x377ddf5 14 0x12e012c012b0601370130012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7081.length) := [(0x4a7432c6d7c,2,39),(0x237874279484,3,13),(0x1374e744ee1c,3,15),(0x39050fea561c,3,33),(0x14a9eec3404,3,38),(0x1b949050420,3,40),(0x2b7678fce58a,4,45),(0xe83a179a8,6,22),(0xdd9d00a54ee,9,46),(0x19420fea654,10,23),(0x1224ba19ca4,10,39),(0xd588e1ec90,10,40),(0x272ec01cc698,10,54),(0x93bcc777a8e,13,43),(0xbd3a44b84fc,13,45),(0x739d6485942,13,48),(0x1fe2dc6c0d8,14,14),(0x1a7848af398,14,22),(0xfdbd8ad268,14,29),(0x75a68cbf7c2,14,44),(0xa4951f41c0e,14,51),(0xa28bf707d8e,14,52),(0x1df81a62144,15,43),(0x30efcda470c,16,24),(0x154f9bd59d0,17,46),(0x75cb53a71b8,18,46),(0x6a44af9764,18,55),(0xe4e716ed23c,22,43),(0x6eb8ecb000e,22,46),(0x9c01fd26764,22,47),(0x151252a28c2,24,43),(0x1510edaf2c7a,24,47),(0x14012845399e,24,48),(0x7d112f5e57a,24,49),(0x8499bb24c1e,24,51),(0x1069bf11a0a6,24,54),(0x358b45f57e6c,26,35),(0xf807b131b94,26,43),(0x8dbf53ca864,26,48),(0x81e00de1842,26,51),(0x13cbd8499582,29,43),(0x36d226d0708,29,44),(0x806c3afc5e,29,45),(0x17169eb2c49e,29,46),(0xaa6f8b5604a,29,50),(0x1083b3302f9a,29,54),(0xf3d64096f6,32,39),(0x1c12cf7c89ec,32,43),(0x103257aba222,32,45),(0xaf18775d14e,32,47),(0x188b45890c5e,32,48),(0xd9ee7d7774,32,50),(0x37556eba35b0,32,54),(0x5841cdcda0,33,39),(0x15024ac8e0c2,33,54),(0x6fd18c54b8c,33,55),(0xc1cd6ca842,39,46),(0x17790b1d155a,43,43),(0x3190798e4f5,43,48),(0xb69603ab117,43,50),(0x1c6591dc911,43,51),(0xae9bb5e46c9,46,48),(0x1b367dc7aa5,46,50),(0x1873de175ec0,49,55),(0x14a1b39c637d,51,55),(0x39ac79e7ed2,52,55),(0x1ed4e16f4da,54,55)]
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
theorem conclusion : AffineWireTree.Solves t7081 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7081

namespace W113Vega13.C00.N7082
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7082
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7082.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x8a42dd69a064,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020133012d012c06]⟩,⟨2,0x22280da2158,0x100100211100,[.raw 2 0x37dfd5f 30 0x12b025f36193214302d2f0228022728230220281928161c151c0d01d719]⟩,⟨2,0xcfc885345b6,0x1011011200011,[.raw 2 0x1d75ff5 30 0x5f36193214302d2f0228022728230220281928161c151c0d01d719012b02]⟩,⟨2,0x42a793561a50,0x1211011000011,[.raw 2 0x1d75ff5 10 0x133012d012c06012b02]⟩,⟨2,0x5d9ef761bb3a,0x110101010002,[.raw 2 0x35dddff 8 0x131020135020304]⟩,⟨2,0x1f954a35ef5c,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201360203020206]⟩,⟨2,0x2bb885c21ace,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0203040136020204]⟩,⟨2,0x469c57bc7ca4,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x19edf37d9fa4,0x110101001112,[.raw 2 0x35ddf57 10 0x1360203020206012d02]⟩,⟨2,0x15cd69231218,0x1001010200111,[.raw 2 0x1f77fd5 12 0x13502013401310130022308]⟩,⟨2,0x7a40f85d812,0x1001010101112,[.raw 2 0x1f77757 8 0x135020304013102]⟩,⟨2,0x26156844b2d4,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x646e319c55a,0x101201010011,[.raw 2 0x377ddf5 14 0x136012e012b020908012f020c04]⟩,⟨2,0x50492ca74f50,0x120111100,[.raw 2 0x3fdf55f 14 0x12f012e012b060133012d012c06]⟩,⟨2,0xe095a9a584,0x110201000111,[.raw 2 0x35fdfd5 12 0x13602020401340130012d06]⟩,⟨2,0x15fb365b87ba,0x101021010011,[.raw 2 0x377ddf5 12 0x12e012c012b06012f020c04]⟩,⟨2,0x1790a8e4dd56,0x1110010200111,[.raw 2 0x15f7fd5 16 0x135013401330131012d02230c013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7082.length) := [(0x1977f29056cc,2,39),(0x32cdf28cbf700,3,3),(0x3e8ecf908f318,3,13),(0x188ba4173228,3,22),(0x2736369cb08a8,3,33),(0x1c5982cbcd82,3,38),(0x98726a5aeb30,6,22),(0x40b07aed2ff4,10,23),(0x3124788f63a44,10,36),(0x211bbf771b52,10,39),(0x2d57a6a440,10,40),(0x95970e96d58,10,45),(0x2b98de2aaffe2,10,47),(0x15081ad3de2d2,10,54),(0x79587c0cabe0,12,26),(0x10fbb98b78d4c,13,45),(0x259cec9031bc,13,54),(0x8e39abee7110,14,14),(0x15527fbc73a8,14,22),(0x177048bd8788,14,29),(0x7cd7993bad6,14,43),(0x87ddcc5bc6a6,14,51),(0x87ddcc5bc6a6,14,52),(0x23d069d19144,14,54),(0xf9a1849ed4e4,14,55),(0xb92b747522c8,15,43),(0x2e0076bda9ee,17,43),(0x41d81b1f4fac,18,46),(0x532247439b88,22,31),(0x8271196d0be8,22,45),(0xb6461f1070,24,32),(0x1529b94975850,24,47),(0xced4e1419bc0,24,48),(0x83c6b355bc90,24,49),(0x83c6b355bc90,24,51),(0x106049b941460,24,54),(0x1555bdaa5b176,24,55),(0x1c7af4da918,25,35),(0x2d23f63ca92bc,26,35),(0x11dfc9258eb72,26,43),(0x10b85ab5a2fc,26,48),(0x8271196d0be8,26,51),(0x9ed079a0b2e6,29,43),(0x191612eeb419c,29,46),(0x3445c610fc58,29,47),(0x3445c610fc58,29,50),(0xd9f4f13a2238,29,54),(0x321104b13b8,32,39),(0x13044aee4bd8e,32,43),(0x4e3a9754ecf8,32,45),(0x2634f8e8fc5b2,32,54),(0x1153d093a1cd4,32,55),(0x455130b7a60,33,39),(0x1ebc1c758f2c,33,43),(0x6c4edc1ef360,33,45),(0x182a27dc7cbaa,33,54),(0x969f3f26b964,35,46),(0x3feadb5b1ca28,35,55),(0x19d4b1e7dc,38,43),(0x11da4ee616a,38,55),(0x641a230a162,39,46),(0x132b5415bca28,43,50),(0xf8e6b9592731,46,48),(0x8336d0e849c,46,51),(0x4e7616c222e5,55,55)]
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
theorem conclusion : AffineWireTree.Solves t7082 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7082

namespace W113Vega13.C00.N7084
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7084
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7084.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,79451,0x110101021000,[.raw 2 0x35ddf7f 10 0x13502012d0202020106]⟩,⟨2,0x1f968,0x120101010000,[.raw 2 0x37dddff 22 0x13602012a01290128012701261421141a461601af11]⟩,⟨2,48690,0x1000120111100,[.raw 2 0x1fdf55f 14 0x133012f012e012d012b0a012c02]⟩,⟨2,37937,0x1200100111100,[.raw 2 0x1fdf55f 10 0x133012d012b06012c02]⟩,⟨2,0x22d39,0x110210001111,[.raw 2 0x35f7f55 8 0x134020004013202]⟩,⟨2,19537,0x100100121100,[.raw 2 0x37df75f 25 0x12b021936142e04210219021802170a1602150214060d2315]⟩,⟨2,0x1a439,0x110101021110,[.raw 2 0x35ddf57 10 0x1350202020106012d02]⟩,⟨2,39710,0x1001010121101,[.raw 2 0x1f7775d 12 0x12d02030202060136020104]⟩,⟨2,62540,0x1001101210000,[.raw 2 0x1f5ddff 10 0x1320201340223020006]⟩,⟨2,65996,0x1021010101111,[.raw 2 0x1f77755 22 0x12a01290128012701261421141a461601af11013602]⟩,⟨2,9105,0x1001010121111,[.raw 2 0x1f77755 20 0x12a012901280127012614215a1a01af0f013602]⟩,⟨2,13572,0x110101021100,[.raw 2 0x35ddf5f 10 0x135020204012e022204]⟩,⟨2,27761,0x1001010121001,[.raw 2 0x1f7777d 12 0x12d02030401360202020106]⟩,⟨2,12661,0x1001020110001,[.raw 2 0x1f7f5fd 29 0x12d02053605350f34052f142e052b01270a2302210220081f0a022819]⟩,⟨2,47056,0x110121001110,[.raw 2 0x35ddf57 29 0x53605350f34052f142e052b01270a2302210220081f0a022819012d02]⟩,⟨2,0x1897c,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x132020134020004]⟩,⟨2,55641,0x110120001110,[.raw 2 0x35dff57 8 0x13402012d020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7084.length) := [(9032,0,0),(17039,0,1),(17149,0,2),(17662,0,3),(17587,0,4),(17093,0,5),(16948,0,6),(17601,0,7),(17579,0,8),(17169,0,9),(17614,0,10),(17676,0,11),(17704,0,12),(0x6ca0e,0,44),(0xd24d2,0,52),(9005,1,1),(17839,1,2),(16772,1,3),(17250,1,4),(17811,1,5),(17990,1,6),(17140,1,7),(17446,1,8),(17587,1,9),(16981,1,10),(17114,1,11),(16687,1,12),(0xec2cf,1,14),(0xed29f,1,43),(8878,2,2),(16891,2,3),(17291,2,4),(17715,2,5),(17838,2,6),(17203,2,7),(17398,2,8),(17559,2,9),(17062,2,10),(17174,2,11),(16887,2,12),(0x2833d,2,18),(0xddecc,2,36),(83016,2,39),(9122,3,3),(17553,3,4),(17082,3,5),(16881,3,6),(17631,3,7),(17399,3,8),(17277,3,9),(17906,3,10),(17686,3,11),(18208,3,12),(0xb49d8,3,14),(0x3d7e6,3,18),(3240,3,42),(0x63e96f,3,45),(0x21410f,3,47),(8765,4,4),(17240,4,5),(17270,4,6),(17523,4,7),(17451,4,8),(17358,4,9),(17474,4,10),(17523,4,11),(17607,4,12),(8846,5,5),(17774,5,6),(17237,5,7),(17408,5,8),(17546,5,9),(17263,5,10),(17275,5,11),(17072,5,12),(8991,6,6),(17158,6,7),(17328,6,8),(17633,6,9),(17007,6,10),(17146,6,11),(16838,6,12),(8785,7,7),(17476,7,8),(17263,7,9),(17539,7,10),(17454,7,11),(17627,7,12),(8741,8,8),(17300,8,9),(17378,8,10),(17381,8,11),(17380,8,12),(8768,9,9),(17372,9,10),(17345,9,11),(17223,9,12),(0x18c73,9,18),(29507,9,39),(83404,9,50),(0x131832,9,51),(8865,10,10),(17583,10,11),(17934,10,12),(8748,11,11),(17682,11,12),(9086,12,12),(0x1ea7fb,12,43),(24266,14,19),(0x788a7,14,34),(85663,14,35),(0x2416e,14,36),(1383,14,39),(9574,14,48),(0x19667,14,51),(19685,16,43),(82195,18,22),(29988,18,47),(0x233ba,18,53),(0x40ba8,19,43),(30488,19,54),(0x7032d,20,43),(0x46010,22,34),(0xe0c10,22,36),(32356,22,39),(32961,22,51),(0x29cff,22,54),(7795,24,39),(0x25e94,26,43),(0x20ad1,26,51),(0x8eb1b,29,35),(0x46693,29,44),(0x484d9,29,51),(0x5563e,29,54),(0xaab58,31,52),(0x8fcf8,31,54),(0x846c4,33,52),(0x1aa3a,33,54),(0x39eee,34,43),(0x1243c8,35,51),(0x22fe62,35,52),(72588,36,43),(0x7f965,36,54),(10227,39,47),(8905,39,50),(0xdfb2d,43,43),(0x39912,43,48),(0x3d6b7,43,51),(0xa6b65,43,53),(0xacc0b,43,54),(50892,45,47),(0x1cc24,47,47),(0x435cb,47,52),(0x8c6f1,47,53),(0x1c2198,48,54),(0x31dd9,50,50),(0x44494,50,54),(0xad661,51,51),(0x9a771,51,53),(0x34d08,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(43713,![1,-4,1,1,-3,0,2,1,3,2,0,-1,-2]),(15831,![2,-4,-3,4,1,-2,-4,1,0,-1,3,2,4]),(151,![25,-38,-29,40,10,-21,-35,14,2,-12,26,16,40]),(1795,![40,8,1,-17,4,-5,-12,8,16,-20,-8,-1,-18]),(236,![26,0,-5,-4,-9,25,-3,-40,-12,18,19,20,-5])]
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
theorem conclusion : AffineWireTree.Solves t7084 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7084

namespace W113Vega13.C00.N7087
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7087
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7087.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x510f3de2366f19dfdda80,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020133012d012c06]⟩,⟨2,0x10649070f88d2efd62890,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b020a380a330531052f052d0f2c0a240a230419021604151417]⟩,⟨2,0x64a39f2c0b66211fa20a,0x1001200111000,[.raw 2 0x1f7f57f 23 0x1380205340531052b0a24021f021b02190215020e0f13]⟩,⟨2,0x9a6c5021b435599bc28ec,0x1002100111000,[.raw 2 0x1fdf57f 8 0x13802012c020204]⟩,⟨2,0x20aa0644cd49eed597928,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x9af6dc6048bebcff1e644,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020134020604]⟩,⟨2,0x2640b504712a233869bb0,0x1000120111100,[.raw 2 0x1fdf55f 14 0x133012f012e012d012b0a012c02]⟩,⟨2,0x1efc9539454a6934062ea,0x1001100211000,[.raw 2 0x1f5fd7f 25 0x1380205340531052b0a241e23021f021b02190215020e0f15]⟩,⟨2,0x2e771e75eb23a04a290bc,0x110101021100,[.raw 2 0x35ddf5f 12 0x1350202040137012d012c06]⟩,⟨2,0xe488c6ff768e3bcba4de,0x120101011000,[.raw 2 0x37ddd7f 21 0x135020537052f052d0a22021d02160215040e0f11]⟩,⟨2,0x3279dd3742d26c963aaec,0x1001010102111,[.raw 2 0x1f777d5 6 0x13602013502]⟩,⟨2,0xe8dd958a160a01266a3a,0x110101020001,[.raw 2 0x35ddffd 14 0x1310201380134012e022302020a]⟩,⟨2,0x4885af2557dc1a6ced6e,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x6f8f41f540756e375ecf4,0x110101010002,[.raw 2 0x35dddff 6 0x13102013602]⟩,⟨2,0x35c3be0293ec546dd6d34,0x1001201110000,[.raw 2 0x1f7d5ff 10 0x1320201360134013106]⟩,⟨2,0x26df122c203ac8a9fdf46,0x110121001110,[.raw 2 0x35ddf57 8 0x134020604012d02]⟩,⟨2,0x14badccd618e11f164ad4,0x1001010101112,[.raw 2 0x1f77757 6 0x13602013102]⟩,⟨2,0x1816c8a2fd89c5ca272f2,0x110210001111,[.raw 2 0x35f7f55 10 0x1360134013106013202]⟩,⟨2,0xec6fcf067e05d850e9dc,0x110120101100,[.raw 2 0x35df75f 21 0x535142f052d0a2c0f2b02120410040e1911012e02]⟩,⟨2,0xc89a840c770da80d55ae,0x110011020111,[.raw 2 0x35f5fd5 14 0x1340131012e022302020a013802]⟩,⟨2,0x1c49939658af210ef2c8,0x112011000111,[.raw 2 0x35f5fd5 8 0x12c020204013802]⟩,⟨2,0x196a91e71cd531fb291a,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0xde4b50382bd8c2c88cb8,0x1010120101100,[.raw 2 0x1ddf75f 14 0x133012f012d06012e012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7087.length) := [(0x123b7b5879f700830bb9c,13,18),(0x4439b6a65b09649c39f5e,13,54),(0x10b9f673232dc183fb1034,14,14),(0x6bddc83e51d2daf090e8,14,16),(0x556af716de5635facc668,14,18),(0x26baa94cd68f13731e348,14,19),(0x2d40046d5a20349da41a70,14,35),(0xc9999ff688cdb4cd0530,14,39),(0x1a5e8a685a5a6a95f37a,14,42),(0xe7e845a46df5655202afa,14,44),(0x35e08ddb64c36c700498c,15,54),(0x6f45c31da0ff0e7144768,16,26),(0x78050387385a30763c9b0,16,33),(0x35474aa0dfe23af9443a,16,52),(0x29b45deef244c409a3898,17,34),(0x3d9e7434a8faa1028c2be,17,43),(0x20121652e2a5881c1fc08,18,22),(0x49502aa97f8d3116b14c4,18,26),(0x6247310a5e6f904e7e914,18,45),(0x36d25c2032638841149bc,18,52),(0x119a8fe5005b7f3028434a,18,53),(0x12d819e874f80382c04d6c,18,55),(0x6cb62d7a0400346c520c,19,24),(0x2821033ac3f685b400ae8,19,26),(0x6cb62d7a0400346c520c,19,29),(0x6c76e367a167bdd52cba8,19,43),(0x49f3290a19afb31201e74,21,56),(0x58fd04d02eb21e46cafa6,22,45),(0x1fd740a56fb8c20d5fc6c8,24,35),(0x703903935ecaf24dbf4c4,24,36),(0x3d021f4b880f0abea6ff4,25,25),(0x6235bc9bf2457e8cd1230,25,29),(0x12533a5eba77629a434cfc,26,35),(0x157ca91f79f923817a82b8,26,45),(0x3b6bbf6d72435b1d64206,27,43),(0x730bd90cbee509edb0eaa,27,50),(0x19826019fc7fb63ae67c6,28,45),(0x1c334a547e711372cfc8e,28,56),(0x3b5710d88bf948185184,29,42),(0x9ba1deed3ee917ff07eb0,29,43),(0x7feafcc3233bcee2cafe0,29,50),(0x5784ee090f92e0c44b2b0,30,43),(0x102c198e02eb64e31b7c8,30,52),(0xe0501464242dd0e2c2732,31,47),(0x794f078ecb11f63b1e452,31,52),(0x15b30b3c6ee835edf43be,31,53),(0xa06929dd0502008380fc,31,55),(0xab8e8cf527408e8ef686,32,43),(0x4fd1ae74250ae17576172,33,49),(0x2ce62f6b19c759267e492,35,38),(0x46e49b0e06b3b3edb8ab2,35,39),(0x327dfcce41df22cef04e6,36,38),(0x10ff90b85aa1c87c4bc18,38,43),(0x316bef00b013933b92346,38,56),(0x198e10d3cdbb425673d40,39,47),(0xf8684d4c161b1e29fc5d,39,50),(0x1b44476053b36fd35a9be,39,55),(0xf241fa3a72b12bd7ac68,40,46),(0x5f67e3f37e58ae4da250,40,52),(0x32fe02e7b91bc32569b30,40,53),(0xb15a6d8c56fc86bf7815,40,56),(0x2bb4fc272c9f11b08b60,41,46),(0x1f6f6f12dd04be892a34d,42,43),(0x25bdf65d4702f66484964,42,44),(0x2d98f85c0d673845c8ab6,42,47),(0x1a3fff2ae51408dba1a9d,42,50),(0x4d3f64f5dd882b899cc0,42,52),(0x32f9928f88a51a0a00442,42,53)]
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
theorem conclusion : AffineWireTree.Solves t7087 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7087

namespace W113Vega13.C00.N7088
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7088
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7088.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,52580,0x110101021110,[.raw 2 0x35ddf57 12 0x13801370135020908012d02]⟩,⟨2,0x205fd,0x110101010002,[.raw 2 0x35dddff 6 0x13102013602]⟩,⟨2,0x1a724,0x120101011000,[.raw 2 0x37ddd7f 21 0x135020537052f052d0a22021d02160215040e0f11]⟩,⟨2,41797,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020133012d012c06]⟩,⟨2,24110,0x1000120111100,[.raw 2 0x1fdf55f 14 0x133012f012e012d012b0a012c02]⟩,⟨2,0x374e1,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013802]⟩,⟨2,17319,0x1001120111000,[.raw 2 0x1f5f57f 10 0x1340130012d06013802]⟩,⟨2,7494,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,5866,0x1001010101112,[.raw 2 0x1f77757 6 0x13602013102]⟩,⟨2,33834,0x1001020110001,[.raw 2 0x1f7f5fd 27 0x12d020a380a350a34052f0f2e052b01270421041f021e02182817]⟩,⟨2,26377,0x1001010120001,[.raw 2 0x1f777fd 12 0x12d02013801370135020908]⟩,⟨2,44612,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,22485,0x110101021100,[.raw 2 0x35ddf5f 12 0x1350202040137012d012c06]⟩,⟨2,59413,0x110210001111,[.raw 2 0x35f7f55 10 0x1360134013106013202]⟩,⟨2,66735,0x110121001110,[.raw 2 0x35ddf57 27 0xa380a350a34052f0f2e052b01270421041f021e02182817012d02]⟩,⟨2,49967,0x110012001111,[.raw 2 0x35f7f55 10 0x1380136013506013202]⟩,⟨2,79955,0x110010201111,[.raw 2 0x35f7f55 12 0x13601340131022308013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7088.length) := [(8479,0,0),(19661,0,1),(18445,0,2),(16664,0,3),(19156,0,4),(18210,0,5),(19084,0,6),(17670,0,7),(18115,0,8),(19390,0,9),(17514,0,10),(19266,0,11),(18293,0,12),(8582,1,1),(17991,1,2),(18494,1,3),(17397,1,4),(19047,1,5),(17643,1,6),(18048,1,7),(19057,1,8),(18453,1,9),(19509,1,10),(17989,1,11),(17879,1,12),(9232,2,2),(18978,2,3),(17964,2,4),(18473,2,5),(18191,2,6),(18597,2,7),(18324,2,8),(18162,2,9),(18696,2,10),(18068,2,11),(18348,2,12),(56790,2,39),(0x8e301,2,52),(9732,3,3),(17963,3,4),(18353,3,5),(18769,3,6),(18999,3,7),(17632,3,8),(18481,3,9),(18401,3,10),(18071,3,11),(18728,3,12),(0x3d8933,3,34),(0x393f97,3,45),(40443,3,52),(8655,4,4),(19260,4,5),(17810,4,6),(17699,4,7),(19099,4,8),(19053,4,9),(19550,4,10),(18230,4,11),(17808,4,12),(8839,5,5),(18644,5,6),(18666,5,7),(17999,5,8),(17812,5,9),(17418,5,10),(18541,5,11),(18692,5,12),(8968,6,6),(18428,6,7),(18640,6,8),(18155,6,9),(18948,6,10),(17998,6,11),(18223,6,12),(9277,7,7),(18175,7,8),(18645,7,9),(18837,7,10),(18057,7,11),(18339,7,12),(9144,8,8),(18353,8,9),(17666,8,10),(18780,8,11),(18419,8,12),(8724,9,9),(17820,9,10),(18319,9,11),(18550,9,12),(0x158adb,9,51),(8544,10,10),(18668,10,11),(18868,10,12),(0x13c284,10,43),(9181,11,11),(18132,11,12),(9139,12,12),(0x3a4bdc,12,53),(28006,13,43),(44354,14,18),(0x20c25,14,29),(0x2f99b,14,44),(0x1ee68,14,51),(0xf3240,14,54),(70505,15,43),(3913,16,29),(0x24fc0,17,43),(6078,18,22),(0x52c6f,18,35),(41622,18,43),(0x2907f,18,47),(36213,18,49),(0xcc5c4,18,53),(0x66403,18,55),(19895,19,43),(0x23631,19,55),(57985,22,36),(6592,22,39),(0x2b60e,22,51),(0x63149,22,53),(0x5a6d7,24,35),(0x737de,24,53),(0x98327,29,35),(0xae5e3,29,36),(0x47bb1,29,43),(0x39bc7,29,44),(0x1de75,29,45),(0x23a48,29,50),(0x80b84,29,53),(0x9e264,29,56),(85983,33,43),(0xc6180,33,52),(0x10f7fb,34,48),(0x42a9cf,34,54),(0xbec8d,35,50),(0x100dd8,35,51),(0x151377,35,52),(0x1cb367,36,47),(0x1210cb,36,53),(3793,39,47),(9007,39,55),(0x227c6,43,48),(0x295ab,43,51),(0x32e4d,43,53),(0x2dd80,43,55),(0x3ab8e,44,47),(0xac0cf,44,49),(0x1d5512,45,54),(0x333ff,46,55),(0x6f1e4,47,50),(0x11cccf,47,52),(0x564c4,49,50),(0x8fba6,50,50),(0x59af2,51,51),(0x4af76,52,53),(0x930c7,52,56),(0x19b7ac,53,54),(0x63ad0,54,55),(63662,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(61274,![0,0,2,-2,-1,0,3,2,2,-2,-2,-3,-4]),(816,![40,-1,-4,17,18,-19,-10,17,-1,-37,-14,-7,8]),(332,![36,-40,-10,12,-35,24,-22,-7,20,4,39,-15,-13]),(1359,![26,6,-13,-40,16,0,-4,-22,16,6,-7,15,-10]),(62923,![2,2,4,-1,-2,2,-3,1,-2,1,-2,1,0])]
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
theorem conclusion : AffineWireTree.Solves t7088 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7088

namespace W113Vega13.C00.N7089
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7089
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7089.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x996db79,0x110101021100,[.raw 2 0x35ddf5f 10 0x135020204012d020104]⟩,⟨2,0x33d1a37,0x110101021110,[.raw 2 0x35ddf57 10 0x1350202020106012d02]⟩,⟨2,0x7c425aa,0x110101010002,[.raw 2 0x35dddff 6 0x13102013602]⟩,⟨2,0x38ab69e,0x110101021000,[.raw 2 0x35ddf7f 10 0x13502012d0202020106]⟩,⟨2,0x3281f2a,0x1200100111100,[.raw 2 0x1fdf55f 10 0x133012d012b06012c02]⟩,⟨2,0x5248d8a,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020134020604]⟩,⟨2,0x69fc22f,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x7217c8e,0x110210001111,[.raw 2 0x35f7f55 10 0x1360134013106013202]⟩,⟨2,0xd30130,0x1001101210000,[.raw 2 0x1f5ddff 12 0x13202013601340131022308]⟩,⟨2,0x46de178,0x1001010101112,[.raw 2 0x1f77757 6 0x13602013102]⟩,⟨2,0xe688df,0x110121001110,[.raw 2 0x35ddf57 8 0x134020604012d02]⟩,⟨2,0x272106d,0x1001210101110,[.raw 2 0x1f77757 10 0x1360134013206013102]⟩,⟨2,0x4d090a4,0x110010201111,[.raw 2 0x35f7f55 12 0x13601340131022308013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7089.length) := [(0x60109,0,0),(0xbfbf8,0,1),(0xbfb58,0,2),(0xbf8ff,0,3),(0xbfc64,0,4),(0xbfd3a,0,5),(0xbfd1c,0,6),(0xbf83b,0,7),(0xc0102,0,8),(0xbfdcb,0,9),(0xc0282,0,10),(0xc003c,0,11),(0xbf8ca,0,12),(0x5ff54,1,1),(0xbfc96,1,2),(0xbf86b,1,3),(0xbfeb2,1,4),(0xbfbfc,1,5),(0xbffd8,1,6),(0xbfaa9,1,7),(0xbfe22,1,8),(0xc00f7,1,9),(0xbfcb8,1,10),(0xc01ce,1,11),(0xbfa68,1,12),(0x335ad286,1,45),(0x5fe1a,2,2),(0xbfc11,2,3),(0xbfe9e,2,4),(0xbfcac,2,5),(0xbff4d,2,6),(0xbfba1,2,7),(0xbfd94,2,8),(0xc006e,2,9),(0xbfd28,2,10),(0xbff16,2,11),(0xbfcd8,2,12),(0x11abc73d,2,36),(0x3553cd3,2,39),(0x5ff78,3,3),(0xbfabd,3,4),(0xbff39,3,5),(0xbfd92,3,6),(0xbfda6,3,7),(0xbffb0,3,8),(0xc00da,3,9),(0xc00bf,3,10),(0xbfa43,3,11),(0xbfdc1,3,12),(0x14b6652c9,3,45),(0xc1e7b10,3,52),(0x5fd84,4,4),(0xbfdf7,4,5),(0xbfc79,4,6),(0xbff0b,4,7),(0xbfecc,4,8),(0xbfd9b,4,9),(0xbfe26,4,10),(0xbfe1c,4,11),(0xbfa9c,4,12),(0x5fe8d,5,5),(0xbfdb2,5,6),(0xbfd1d,5,7),(0xbfcfc,5,8),(0xbfdcd,5,9),(0xbfde0,5,10),(0xbfcd0,5,11),(0xbfe0f,5,12),(0x5fe26,6,6),(0xc006e,6,7),(0xbfca8,6,8),(0xbfb6e,6,9),(0xbfbb8,6,10),(0xbfcca,6,11),(0xbfd64,6,12),(0x5fdc1,7,7),(0xbfd1a,7,8),(0xc02c2,7,9),(0xbfc95,7,10),(0xbfdc1,7,11),(0xbff2d,7,12),(0x5fdec,8,8),(0xbfa64,8,9),(0xbfcbe,8,10),(0xbfcc8,8,11),(0xbff19,8,12),(0x5fc78,9,9),(0xbf933,9,10),(0xbfae7,9,11),(0xc00a1,9,12),(0x5ff29,10,10),(0xbfb02,10,11),(0xc001a,10,12),(0xbdd0b156,10,51),(0x113ed94be,10,55),(0x5fff8,11,11),(0xbfc44,11,12),(0x5fdcb,12,12),(0x644a3e93,12,43),(0x554f1208,12,53),(0x41482d8,13,51),(0x31e920b8,14,36),(0x5aa3550,14,43),(0x5bac719,14,51),(0x1600d690,14,53),(0x454b6676,14,54),(0xeb3fc9a,17,51),(0x14d2d8b2,20,43),(0xa826eb6,20,51),(0x37655a27,22,43),(0x1fa68090,22,51),(0x2ef57317,22,52),(0x341ea8f,22,55),(0x69a2c20,24,51),(0xc399818,24,53),(0x7025619,29,34),(0x9b759,29,35),(0xa607a8,29,45),(0x148b780b,29,51),(0x2c65a6f,29,53),(0x11dca347,29,55),(0xed1dbeb,31,34),(0x1c514c48,31,52),(0x826dcad,32,43),(0x512585d,32,51),(0x2cf969d3,33,52),(0xb08a6b9c,34,43),(0xacca477c,34,46),(0x55fe3d6b,34,54),(0x777f1f3,34,55),(0x1f1f51bb,35,36),(0x52764f75,35,51),(0x2c0a2686,35,52),(0xa98f405d,35,54),(0x34018693,35,55),(0x381bea41,36,47),(0x13da6934,36,49),(0x75577c54,36,53),(0x48a5b42c,43,43),(0x3a96fe3,43,47),(0x11f462a8,43,49),(0x2eb12630,43,50),(0x2866c896,43,51),(0x66d27436,43,53),(0x25d29b4e,43,55),(0x7a23e38f,45,54),(0x600ce176,47,50),(0x308fa72a,47,52),(0x2ddccfb4,47,54),(0xbbac316,47,55),(0x893fe40,50,50),(0xe0fbd2,50,53),(0x13ef80ec,51,51),(0x3f41a466,52,54),(0x126a5498,52,55),(0x505c7314,53,54),(0x2d45a21f,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x67ee7,![40,9,0,1,2,1,-4,-14,4,-27,8,-5,-10]),(0x1949a71,![2,3,0,-2,3,-2,0,-1,-2,0,-2,4,0]),(0x19e72,![16,32,-5,-15,28,-17,-4,-8,-16,-4,-22,40,4]),(0x331dc,![13,5,-4,-40,-15,5,0,-2,28,-19,15,7,-29]),(0x4e0524e,![1,4,1,-4,2,-2,2,0,-1,-1,-4,4,-1]),(59653,![6,40,8,-39,21,-15,16,-4,-11,-6,-35,38,-15]),(0x13e083e,![4,0,-1,-1,0,-1,-1,-1,1,-2,2,1,-2]),(0x103504,![40,-4,-7,-7,-4,-5,-12,-12,9,-21,25,11,-18]),(0x33d7d,![23,22,18,21,2,6,-15,22,-15,-40,-21,-20,22]),(0x82981,![40,1,-8,20,18,-20,-1,-4,-15,-30,5,10,-7]),(0x5e98d,![8,27,2,-40,8,-10,2,-15,4,12,-8,39,-23]),(53222,![10,5,13,-7,-40,5,-31,33,18,-20,31,-2,-40])]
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
theorem conclusion : AffineWireTree.Solves t7089 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7089

namespace W113Vega13.C00.N7094
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7094
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7094.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3eadfa7210fd3599d9d66,0x110101021000,[.raw 2 0x35ddf7f 10 0x13802012d0202020106]⟩,⟨2,0x818ee12a9183c06e20b268,0x200100111100,[.raw 2 0x3fdf55f 19 0x12b02053705350a2c02190210040e020d140f]⟩,⟨2,0x68e2b2e7ef2938c23d490,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b020538053705350534052f0a2c021d06190216061504101917]⟩,⟨2,0x3aa214393106f34f758aa2,0x110101021100,[.raw 2 0x35ddf5f 10 0x138020204012d020104]⟩,⟨2,0x24bb0a8bd7770fcdb00cac,0x1000120111100,[.raw 2 0x1fdf55f 14 0x133012f012e012d012b0a012c02]⟩,⟨2,0x4bad48ed2e32f7f924e85e,0x1001020110001,[.raw 2 0x1f7f5fd 14 0x12d020133012f012e012c012b0a]⟩,⟨2,0x1aee0caaf2270d9cf875d6,0x1001010210001,[.raw 2 0x1f77dfd 16 0x12d0201340133012f012c012b02010c]⟩,⟨2,0xb5b43809b5c2e544e6d06,0x1001010120011,[.raw 2 0x1f777f5 10 0x12d0201040138020204]⟩,⟨2,0x10a6220c1cc0466199226c,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0x1f47fe460991732618dc58,0x10210101100,[.raw 2 0x3df775f 23 0x12f020a370536052e052b0a24021d0213060e0a010f13]⟩,⟨2,0x23662eec1ff03dfb6b6b9c,0x1002100111000,[.raw 2 0x1fdf57f 8 0x13702012c020204]⟩,⟨2,0x338392bc4c83bca4ce1be,0x1001021010011,[.raw 2 0x1f7ddf5 27 0x12e02193502ac2f192d01af2c02ac2b042801263c10320e03c213]⟩,⟨2,0x104f45656b6e865b9749c4,0x1001010120111,[.raw 2 0x1f777d5 10 0x12d0202020106013802]⟩,⟨2,0x526fb04a69b6056a5192e,0x10210101110,[.raw 2 0x3df7757 23 0x12f0201040a370a360532052d052b0a24021d080e0f11]⟩,⟨2,0x2c1a838e4a005f3cfd2fc8,0x1001100211000,[.raw 2 0x1f5fd7f 25 0x137020531052f052b0a241e23021f021b0219040e0a010f15]⟩,⟨2,0x5ddae6add154d22411d4e,0x1101001210001,[.raw 2 0x177ddfd 10 0x134020b04012f020104]⟩,⟨2,0x12034074c3bbe8f13a441e,0x10110201110,[.raw 2 0x3dd7f57 10 0x12f0201040134020b04]⟩,⟨2,0x26d4d54a0fd443198505a,0x110011200111,[.raw 2 0x35f5fd5 25 0x531052f052b0a241e23021f021b0219040e0a010f15013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7094.length) := [(0x2c9358a255611c591a532a,1,39),(0x1cf89d8647122b6ad3806e,2,42),(0x16775131e708a6f398fb8,13,22),(0x181874bdeb10e5c471b9bc,13,53),(0x7cb823c56897287965b624,14,14),(0x74ba4e9cc0c609ad7e5da,14,39),(0x86cc210aa902157d0f49fe,14,44),(0xc374eee8ef0035da7c2fb2,14,53),(0x4d0120f6f931bbf68267e0,15,22),(0x6fee13794010ac71946e1c,15,54),(0xb1cf2d96283291365249fc,15,56),(0x527f23d987b1e64a2b5728,16,26),(0x10082ad47469072945b08,16,51),(0xe23559427131f14ad63b6,17,52),(0x37a3a1c2a5c1e490b7764,18,29),(0x15156e3fa5b0f9e9eac6aa,18,46),(0x17a45ed9742d73180182b4,19,26),(0x66fd205d990accfbf804c,19,33),(0xa02136c5cdd3bae28117d8,19,43),(0x2ad622ee6cdb0a9778fc9c,21,29),(0x5314ab92a82548c9d4aba,21,39),(0x75c4e1b5837ae5cb677830,22,24),(0x39ff6a2840cc2842efdccc,22,33),(0x38f6f526072ec2504403d4,22,46),(0x74e71f4eea03c017f8b30,22,51),(0x2e1fefa26968ebc41c56da,22,56),(0x23bcf956e3d8f744150e18,23,43),(0x58b0bbbf5942de061475bc,24,34),(0x490b77c76833a8aec01378,24,35),(0x70dc2f1f0b374803d26fc6,24,52),(0x54c1429c310f0621de9f70,24,53),(0x39c142e3ca81e5d03202ca,24,54),(0x21d85fa415cc67fb503f0c,25,25),(0x17a45ed9742d73180182b4,26,26),(0x358c819791e6632cc02a1e,26,45),(0x73ffa78c3905bfd09ee74e,26,54),(0x4ed6710899df78060d368,28,33),(0x1494562c61aae19980d4ca,28,46),(0x37ec92f32db615f364b756,28,49),(0x37a3a1c2a5c1e490b7764,29,31),(0x1a02fb6dac78643b01f784,29,33),(0x10082ad47469072945b08,29,53),(0xa82952888b1694be0ac48,29,54),(0x7de8f59f485632567d4880,30,43),(0x5cbe9323e90c6d376fc5b8,31,47),(0x4497236ebb8bc906530a96,32,50),(0x402cec6fcf6424885dcaa6,32,51),(0x2b60885d52c5f30b875374,33,34),(0xa0b3b28b18b19958616784,33,53),(0xb98ac0f994cee79bafbb54,33,55),(0x150084a8ac7346b52d2bb8,34,38),(0xff8e1da423d974c93e316,35,38),(0x1370b7bd512525316a8be,35,39),(0x1ee635fc97f627d74d5e,36,38),(0x6c25d3641fca33a6442fc,36,39),(0x14a3a2682c0c11cd76f9eb,38,43),(0x305a625f8075271dfc2cf,38,52),(0x109f1167e9f9de84c31bc9,38,55),(0x14589d3fc4ed42dee43abf,39,47),(0x4c45f5d2b607c7db05392,39,50),(0xfa8622e708b36ce24614f,40,46),(0x32ec4793e2c0555f950c,40,55),(0xba3cf9fa1bf17ddd0eaef,40,56),(0x77e401df500bc5b4aaa40,41,43),(0x15df382a81683ec0c5a82a,41,46),(0x658c4fccd5bc6e7658603,41,51),(0x1df76f725bdb36e8920a0,41,54),(0x13632a5aab010ee726d804,41,55),(0x6dfdbad15c00c46c3428,41,56),(0x20a439a9d592c31914573c,42,43),(0x14a9bf9bb27a6bbd935acb,42,46),(0x1fb8af4438cc71df797636,42,47),(0xc1aa7f53c215078cc4e46,42,56),(0xbc36665971e174d8fd9578,47,47)]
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
theorem conclusion : AffineWireTree.Solves t7094 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7094

namespace W113Vega13.C00.N7095
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7095
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7095.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x4ba05911ebd6b5de85e,0x1000120111100,[.raw 2 0x1fdf55f 14 0x133012f012e012d012b0a012c02]⟩,⟨2,0x3c02079d089d7218722,0x200100111100,[.raw 2 0x3fdf55f 19 0x12b02053705350a2c02190210040e020d140f]⟩,⟨2,0x3c8a7015d219437f618,0x100200111100,[.raw 2 0x37ff55f 25 0x12b0205380a3505320a2f0f2e052c0a24041d0414020e1415]⟩,⟨2,0x3cc69b13992d0aeb370,0x110101010002,[.raw 2 0x35dddff 8 0x131020138020304]⟩,⟨2,0x55c8b3a3c4a4036951e,0x1001010210011,[.raw 2 0x1f77df5 16 0x12d02010401340133012f012c012b0a]⟩,⟨2,0x11842338a65c78fa4da,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0x13bcce33b5bbf821278,0x1001012010011,[.raw 2 0x1f77df5 14 0x12e0201340133012f012c012b0a]⟩,⟨2,0x494c479227054e14ac,0x1001021010011,[.raw 2 0x1f7ddf5 27 0x12e02193502ac2f192d01af2c02ac2b042801263c10320e03c213]⟩,⟨2,0x288f8be790a2ab98102,0x110101211000,[.raw 2 0x35ddd7f 20 0x13701330131012f012e012c012b022310013802]⟩,⟨2,0xa23633196036de7be4,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x946c9fd8b74691bd98,0x10210101100,[.raw 2 0x3df775f 27 0x12f0205380f370a3605330f2e0a2b0a24061d04130210080e1e17]⟩,⟨2,0x5ed167d5b11565d626,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12f020538053705360533052e052b1e23021d0413020e020d1417]⟩,⟨2,0x17b5cd851f2da29434,0x1001200111000,[.raw 2 0x1f7f57f 27 0x1370205380a31052f052e052b0a24021f021e021b040e0a011417]⟩,⟨2,0x1f4dcaf17ee42effc0c,0x100101011002,[.raw 2 0x37ddd7f 8 0x136020138020a04]⟩,⟨2,0x2084717c2e97ecf2c16,0x1001100211000,[.raw 2 0x1f5fd7f 25 0x1370205380a31052f052b1423021f021e0219040e0a010f15]⟩,⟨2,0x2b2b4fa5a22db401dfe,0x1001010101112,[.raw 2 0x1f77757 8 0x138020304013102]⟩,⟨2,0x685d9d2038ba28012e,0x1011211000011,[.raw 2 0x1d75ff5 25 0x5380a3505320a2f0f2e052c0a24041d0414020e1415012b02]⟩,⟨2,0x44e5e8d72e96a817e,0x1010120101100,[.raw 2 0x1ddf75f 14 0x133012f012d06012e012c012b06]⟩,⟨2,0xdd087936b837ff7550,0x110011200111,[.raw 2 0x35f5fd5 25 0x5380a31052f052b1423021f021e0219040e0a010f15013702]⟩,⟨2,0x8737813f83b177dcf6,0x110211000111,[.raw 2 0x35f5fd5 27 0x5380a31052f052e052b0a24021f021e021b040e0a011417013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7095.length) := [(0x1f4dcaf17ee42effc0c,2,42),(0x3d20f2582d7a34b1b0,3,39),(0x19797a2e69ae237ecb8,13,13),(0x5d1e06c3decbad3ed08,13,14),(0x769301082cb290f3e8,13,16),(0x29d001c28d8ac5df1b0,13,22),(0x46af02e1b5604c7970c,13,44),(0x407146ab847f2353532,13,51),(0x102cdb5ffa0394212460,13,53),(0x1669ec21f150b8fac6ba,13,54),(0xf158dbfddcac4e8768,14,16),(0x415817afee541f1b40,14,22),(0x137ed6773701a8ae7ffc,14,35),(0xc57b7ea1ec61c0f940,14,39),(0x3c0b8ef0122aad95ef6,14,44),(0x7f7d74a5d94180afe62,15,55),(0x4db9dba58bb3465ec0,16,22),(0x1143b2794a4c33e6d6c,16,24),(0x4647db162267ebe9418,16,33),(0x16e7d65dac31a86675c,16,43),(0x14c5a1b31727a657bc,17,55),(0x15e37bd42bb01242428,18,43),(0x5bac2bc8f9b242f19a6,19,43),(0x7ea343f6dd1aa65e088,19,46),(0xed201f2a2444b434c,22,25),(0x57e664ded7deae441d8,22,35),(0x96a4e7f9a74b41f306,22,51),(0x7577bb45663c9c82276,24,51),(0x4a1c2d49c092ca85246,24,53),(0x699f17e66d9e8435a2e,24,54),(0x3bd11ff4fae67770254,25,26),(0x7269d84c21892f85ba8,25,55),(0x65a9033568cce7c3f14,26,26),(0x7d332f35de5ede5714e,26,53),(0x1b9ee1f3b8806cc9b1e,28,46),(0x85c1c4ceda79f71d84,29,29),(0x6e2281c640cb92383c,29,36),(0xce8e566907dd8074e,29,42),(0x54898aa8d7dff6c18f8,29,49),(0x5c930f4199081c9a30a,29,50),(0x49a21f3dbb84e97c93a,30,47),(0x22ec5af97d8e5c74d4e,31,47),(0x5cf3aa2becdf71a276,32,39),(0xf1c04a4e1cb8ba2e66e,32,50),(0x5215535c3d299e60b5a,32,53),(0xa6cb3ceccb09aa66394,32,54),(0x6b4552a8332303521a,33,39),(0x15c1250ff51d8f549e,33,40),(0x20fe7b5fb52ce34700,33,42),(0x4fdd0616debbccf3e16,33,43),(0x3c2cef99dfcbbaae846,33,45),(0x72da2f2b9ce68db3930,33,53),(0x996557eb48703b18a52,33,54),(0x26f8a8098b807751b2c,35,38),(0x4180e340b7a4259b7f,38,43),(0x369b5e33d01f7cbce1,38,47),(0x13a7405d252d65ae89d,38,55),(0x714a81cf4dec857815,39,43),(0x6b53bff126053abdee,39,44),(0x41de36d2d4b066fad1,39,47),(0xd7ae959d8147751e1c,40,43),(0x3892196c3e8aeaf632,40,46),(0x13ef0e043c08500f7d6,40,47),(0x13420e37ecb837555e7,41,46),(0xd925bb1a3bb000e801,41,55),(0x11e441d981ad717f15a,42,46),(0x12c4145fa7292b49e26,42,47),(0x2ba4febd5047bd1b22e,44,51),(0x9202e5a3466cac66fd,47,47)]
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
theorem conclusion : AffineWireTree.Solves t7095 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7095

namespace W113Vega13.C00.N7099
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7099
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7099.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xede8ec1b38385272c51e,0x1000120111100,[.raw 2 0x1fdf55f 14 0x133012f012e012d012b0a012c02]⟩,⟨2,0x327cdefd21328e3f0dde2,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020133012d012c06]⟩,⟨2,0x13b5f2b9a62f18634e452,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b020f3505320a2f0a2c1423041d0a190216061504140210020d2819]⟩,⟨2,0x15b58f1ba495cf38724a,0x100100121100,[.raw 2 0x37df75f 29 0x12b02143a0f3805350f340532192f1e2e021d04160215020e0a0d3719]⟩,⟨2,0x26e1886f480b871d3796a,0x110101021010,[.raw 2 0x35ddf77 8 0x13a02012d020204]⟩,⟨2,0x11bdba169dc7f66938318,0x110101021110,[.raw 2 0x35ddf57 8 0x13a020204012d02]⟩,⟨2,0x79c9ecec87776f19c0a2,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013702]⟩,⟨2,0x5e33f6f5e5423a4254a,0x111021000011,[.raw 2 0x357dff5 14 0x12c020133012f012e012d012b0a]⟩,⟨2,0x11199cea5b6e7820481c8,0x1101001210011,[.raw 2 0x177ddf5 10 0x134020b020106012f02]⟩,⟨2,0x1264538ae01995092030,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x38576f829b75be6f5e46,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f020134020b020106]⟩,⟨2,0x42f17d4c71f4b990089e,0x110012001111,[.raw 2 0x35f7f55 8 0x137020304013202]⟩,⟨2,0x725734c4cc8720251922,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7099.length) := [(0xa23983d9e1c7bf1df07c,1,25),(0x399193b59544053f7da,1,42),(0x9f8beb590e38dd9e8786,2,39),(0x1409cc9fec7b9ddaad66e,13,45),(0x3434b8a42dc27a6dd2a8a,13,58),(0x24b92848095c43c90428e,14,44),(0x3d4b2aae13f018c1f6f38,14,46),(0x22bfa9a8373e85ca582ec,14,54),(0xd41f06aa90be711a9e3c,15,43),(0x2fd9c1737a687f95c7624,15,54),(0x89ccd139af88fef65d22,16,43),(0x6c5311a406092733c5c4,16,51),(0xfafad0028954b9b2d120,16,58),(0x48323a5ef5f9bbc66b1ea,17,43),(0x3e4483597a4285ca206c2,17,54),(0x28ab10906fc68a2fec84c,18,43),(0x13594da4174ece878ccd4,19,43),(0xc5c485c07c9e058596c,19,51),(0x2408397633c00798a725a,19,52),(0x364c439b099f96e402cc8,20,32),(0x26a71ce4350ef655308,20,47),(0x6dc09d7b07d8257df5f4,20,56),(0x1262a72e650bfae3ea544,21,29),(0x53f655ab29749bd0fc00,22,22),(0x2df1559bdd8894e0cbda8,22,24),(0x133ae4b2141487565a174,22,29),(0x4b6091491a08ab7b8a4ec,22,53),(0x6aeaa96b73a663cfca50,23,43),(0xcb08d0c78d0a5cd96664,24,24),(0x378d4529099dc8931dfe8,24,44),(0xfd69781154485287f28de,24,45),(0x6a11b45f4df4b49d829a,24,47),(0x4acdcfe138f82b7a62822,24,53),(0x2c06782d749496d767ff8,25,52),(0x3148e30549bcbabc99f7c,26,34),(0x1cb55a05fb1478278fc6,26,45),(0xe105bbcb0d12142e32d8,27,27),(0xdb6514f2b77a1a1c0994,29,32),(0x16a54532f75b8b3f7d9e,29,39),(0x2fcabc4466ac23a4a70c8,29,46),(0x263295030b20398c61b2a,29,47),(0x9b8fdc587e6e744d9ea2,29,48),(0x3729d5e172dea96ff736e,29,51),(0x129fe260a042118007af8,29,57),(0x14d1fc99aa6d2f5a872bc,29,58),(0x161a1a2d9f86d03fa29ba,30,52),(0x5126053d6f7b5e94b3456,31,43),(0x4c363d93ef68675085634,32,34),(0xdb295b42602a0bef9e0c,32,50),(0x4b189304126028cb1ebe8,33,34),(0x1fd28c15ca543bb195fd4,34,58),(0x2d3bcc7bbd2dd0e475f7a,36,52),(0x218ce708dbed4f0b8d6b,38,54),(0x4fa9157c64a43e425de8,39,47),(0xb6ee837e5552ca5cebec,39,51),(0xcfa6a02969f33618226a,39,56),(0x8bf3f372af18fff961d2,40,54),(0x226a556a6596fc8a0dd2,41,52),(0x34b92eb10f3b2f0ca5cf,42,43),(0x440226e498e3f261b12c,42,46),(0x1b29f51b6bd097bb4c57,42,51),(0x40b2983eaa845115e09c,42,52),(0x4c603b6126ee73f611a3,42,54),(0xe58bdb8282c4445f3ab,42,55),(0x18d806e3e0c5318d12035,45,45),(0x208767ba232d690c7dfa7,45,57),(0x16587ecaf10b739f7e8737,45,58),(0xa35e93fec9790d6592d8e,47,47),(0xc5010c4686dfea3b3af34,47,50),(0x3dd33c1d57dd4447a9fcb,47,53),(0xc58a5f00315e7ed4d628f,49,54),(0x6259fe5c19e00dd49eb72,50,50),(0x6648d8d2158a91a6518e7,52,54),(0x13e62a26595eedbef36bb,53,53),(0x10527a9a836e27c2dc0f3e,53,56),(0x216081813ce3efe93f5c4,53,57),(0x23a805f9b61a6a65c67ee,53,58),(0x6a6a59cfa645eae9efca9,54,56),(0xfb0085ad701a06fb2c8a1,58,58)]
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
theorem conclusion : AffineWireTree.Solves t7099 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7099

namespace W113Vega13.C00.N7100
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7100.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x6905991b5f703a4ad2e48,0x100200111100,[.raw 2 0x37ff55f 29 0x12b020f3a193505330a32142f2d2e142c28240c1d02150e14020e3c19]⟩,⟨2,0xf9e0ea1319fb85f1bbd4,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x3fe1b1caff8c9651cdaac,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020133012d012c06]⟩,⟨2,0xb07d39bd17bd148a7877e,0x110101010002,[.raw 2 0x35dddff 10 0x13102013a0203020106]⟩,⟨2,0x1f2b1d9df1c5bd1251298,0x1000120111100,[.raw 2 0x1fdf55f 14 0x133012f012e012d012b0a012c02]⟩,⟨2,0x108f4ad544d0708010890,0x1011011200011,[.raw 2 0x1d75ff5 29 0xf3505320a2f0a2c1423041d0a190216061504140210020d2819012b02]⟩,⟨2,0x28f32849d3da90aa4aa48,0x111021000011,[.raw 2 0x357dff5 14 0x12c020133012f012e012d012b0a]⟩,⟨2,0x4bb118474b133a73ef3c2,0x100101011002,[.raw 2 0x37ddd7f 19 0x13602053a05380a22021d021604150210140f]⟩,⟨2,0x513918d71959f63b9b6da,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x824e17c06df35fcc8aee,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f020134020b020106]⟩,⟨2,0xc10c7e8f1b7a074792bc,0x1001010210001,[.raw 2 0x1f77dfd 40 0x12d02643a643701e13601e13402c53303c22f01e12b012a132705bc233c2101821d07840105bc1b]⟩,⟨2,0x14d54ff7fd9d41676d8d8,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0x70dbd2d27892e36f79d92,0x1001010210011,[.raw 2 0x1f77df5 16 0x12d02010401340133012f012c012b0a]⟩,⟨2,0x1fc59477502329bedc1b2,0x1001010101112,[.raw 2 0x1f77757 10 0x13a0203020106013102]⟩,⟨2,0x3788302681704a87db04,0x1001021010011,[.raw 2 0x1f7ddf5 29 0x12e02193a193502ac2f01c82c02ac2b042801263c100a0f280e03db15]⟩,⟨2,0x2e60f4418b02575f9a16,0x111001011012,[.raw 2 0x357dd77 8 0x13902013a022404]⟩,⟨2,0x43a46a273f4f1c7a9ec2,0x110012000111,[.raw 2 0x35f7fd5 6 0x13702013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7100.length) := [(0xc3207df3ffadb48d1dc,1,38),(0x258b2bbb316e88aa1b318,2,39),(0x4afef4a7291bbbec06f68,13,22),(0x6748859e37d7f47f523d0,13,54),(0xcc9a1ceb30f52eac0760,13,57),(0x6e8964124a363c707a454,14,14),(0x260d7793d663603b3c988,14,22),(0xe8e7c03389132d09b0864,14,35),(0x6d7ea68772a2df4eecc4,14,39),(0x4bc9a99f656766572c19e,14,44),(0x53b7ef6b7639bc6456bee,15,53),(0xeb35a11dd3a5c7bf35e68,15,54),(0x32a49bb926567df97cb94,16,24),(0x4ac0ca290bea0a251ce34,16,51),(0x35ca13ef37c08da740f8,16,56),(0x271ee4dddcb72a95cfe84,16,57),(0x353e7dc9a6189aca3ba04,17,43),(0xe5998fdb965f2823e8c84,18,46),(0x29100055f5cbcf6d8e908,19,24),(0x1c69d019e8850ea0a0546,19,43),(0x74b4737bd027319e55a8e,19,46),(0x3c4360a859708eec2c128,19,56),(0x1d8bc4ad0431a5dafe030,20,32),(0x6329e213db75411b3928,20,38),(0x4613334c0bdeddb6b1ad8,20,47),(0x2a5434879fa0f7766fafc,20,49),(0x143d038624000df228eca,20,50),(0x4533fe310523f82990d9c,22,46),(0x1d6a27fd50ac58882ea8,24,39),(0x6d5f3ec92b616838df8,24,41),(0x36049ff0dc5ae8bdda4f0,24,50),(0x1a5bdaabb91ac938231a,24,52),(0x69aea9db9e6b200af984a,24,53),(0x64270536608549cac71e4,25,52),(0x41423266dfe5e443aba7c,25,58),(0x549fcbf0bd0bd207a087c,26,26),(0xeaa98d73b6f7066f41604,26,35),(0x51962631efc75f42a7a7e,26,52),(0x9a96ad91de84cee688e80,26,57),(0x2b2579248173abd8b13ac,26,58),(0x9db24be0a9632a183f54,29,30),(0xe3a584dc9c2333e26d7c0,29,36),(0x1693ab72773fc6812362,29,38),(0x3f330266126c42a3672a,29,39),(0x10bcd953dfb66cbec1d8,29,41),(0x124d0a10c4070f36d8ec0,29,46),(0xf3ce200a4246deaa6ca12,29,49),(0xbc896b29524e910599d9c,29,50),(0x5871248575b02026cfbe,29,51),(0x7cdeb86c7b4b98b172a74,29,54),(0x1113338a77fad3ecebc3e,31,57),(0x14c21f80de1eaa779b588,32,39),(0x14c684ba8e0f09d96353e0,32,50),(0x3680aecd89d9534c2dc0e,32,53),(0xcd9c256b4506e2d497074,32,54),(0x19462e5cd6ade7b8b59f0a,32,58),(0x3b283cc64e63288b3fb58,33,53),(0x8836b4358c24532b71f7a,33,54),(0x14fe58f058654c2825696,34,38),(0x204080943e9449187630f,38,54),(0xd0f4c8ea5487b06937cc,39,46),(0x5e4ebfbe2ba14cc3d865,39,47),(0x2ca54fdee07b4c25e772,39,51),(0x1c14633ebc2a2639a79e6,39,57),(0xa9c6d97e1e0830947379,41,46),(0x11dd2fbef8d4337476af5,41,51),(0x2cb4b66387f1566f403a,41,54),(0xa56907852a0d114e6dd8,42,46),(0xd63407a37db9e239139d,42,47),(0xf36e72380adb3822e85ec,44,46),(0x1548a4041f1a3662000bc2,47,47),(0x11063907e3cde48dade8ed,47,50),(0xf4e3cd50b4f4f055625c,47,53),(0xd1d1decc882d8eaf73193,53,56),(0x22a310e9740da921c21c0b,54,57)]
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
theorem conclusion : AffineWireTree.Solves t7100 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7100

namespace W113Vega13.C00.N7101
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7101
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7101.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xa449816ca187c3e1e38,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0xb05942a7f05c54c04b4,0x110201010011,[.raw 2 0x35fddf5 12 0x13102010401390209020306]⟩,⟨2,0x19a52c4b91d4c598b68,0x111201010011,[.raw 2 0x357ddf5 24 0x12a01290128012701261421461d141a01af110139020304]⟩,⟨2,0xe0b88b33e85650e396c,0x111021010011,[.raw 2 0x357ddf5 23 0x52f052e0a2c052b0220021d021a040d0f110139020304]⟩,⟨2,0xa99feed574eee617cfc,0x100100211100,[.raw 2 0x37dfd5f 34 0x12b024b3902c53502c52f02290d2703902301a01d0284190182166415500d078417]⟩,⟨2,0x80b11088d19391a942c,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0xdaabb7c10a6d0cb867c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xdfab5d11644c92303a8,0x110201010001,[.raw 2 0x35fddfd 12 0x13102013902090203020108]⟩,⟨2,0xad766cf744cccb29224,0x100200111100,[.raw 2 0x37ff55f 36 0x12b0201e13903813501a52f04a62e732c0229161f01b21d141b1617421501b014068219]⟩,⟨2,0x4f5070c4d9139a46b2,0x1000210101100,[.raw 2 0x1ff775f 24 0x139020304012a01290128012701261421461d141a01af11]⟩,⟨2,0x38263e37d49754113ca,0x1001210101100,[.raw 2 0x1f7775f 12 0x13902090203060131020104]⟩,⟨2,0xae1e3d8cab6ee24a1a8,0x100101011002,[.raw 2 0x37ddd7f 21 0x1360205391938012a0a232822021d0c1608154b11]⟩,⟨2,0x38698c49b1de94f5090,0x100201011001,[.raw 2 0x37fdd7d 29 0x1360202c53902933801e12b09290b27642301821d5a1501dc1406b913]⟩,⟨2,0x19782650e3f41bfe924,0x1011010100112,[.raw 2 0x1d777d7 21 0x5391938012a0a232822021d0c1608154b11013602]⟩,⟨2,0x885f0e3aaae95c89bea,0x1011210100110,[.raw 2 0x1d777d7 29 0x2c53902933801e12b09290b27642301821d5a1501dc1406b913013602]⟩,⟨2,0x25e9d168f0b7dfa725c,0x1000210100100,[.raw 2 0x1ff77df 17 0x13902012801270a21181d0a1a46033c0d]⟩,⟨2,0xd21568e31d44f72e79c,0x1001010210001,[.raw 2 0x1f77dfd 31 0x12d02053905370a360a340a330f2f0a2b01271e230421061d02161e011e1b]⟩,⟨2,0x7dae8ec242a52985c8,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0xf079a4f3f70eec13150,0x1001010210011,[.raw 2 0x1f77df5 16 0x12e02220401340133012f012c012b0a]⟩,⟨2,0xb6f2cb720b1a240196,0x1010210100110,[.raw 2 0x1df77d7 12 0x139020a0201060136020904]⟩,⟨2,0x130ad1fa7612b9f3184,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x132020137020304]⟩,⟨2,0xf71602c357181b8bfc,0x110012000111,[.raw 2 0x35f7fd5 6 0x13702013002]⟩,⟨2,0x150839a4d60ae9e147c,0x110012001111,[.raw 2 0x35f7f55 8 0x137020304013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7101.length) := [(0x4999bbbfe6352059a52,3,39),(0x3bf38513044e4575c10,3,40),(0x9f8adf4c9f65bcc3718,13,14),(0xfabc6bfce688d09ad48,13,22),(0x1f5d7881dbd32f451a00,13,54),(0x73ad7de85270adc7630,14,14),(0xc09648f1d83f6f0668,14,44),(0x254fb520a8810fdfc130,14,55),(0x3005a96ab2e4af17dc8,15,43),(0x19bfd90daa2695d9d890,15,54),(0x13b10214f52aab1ec020,16,51),(0xca3306d8f2df31e7f28,16,56),(0x1524c31aca6e43ad91c8,17,43),(0x6054d547db1a17679d8,18,32),(0x28b8bdff4bc7bba41b14,18,43),(0x19fe71a39b6e07558bf4,18,46),(0x2bfdf2c0dae677c0cc48,18,56),(0x1fad170d8f265ba0ee8c,19,46),(0x99d2f97449eecbb528c,19,56),(0x15184bbc96b10b5a1878,21,47),(0xe9722d2f2294eb29fa8,21,57),(0xa8602da5de9dcbcda18,22,25),(0x74eaf96e1eb6e432740,22,32),(0xa84cb24048fc5c6884,22,38),(0x25fb642e0ac38b3b34d8,22,46),(0xab41d5ae70455c25458,22,55),(0x1100497a00a0c6814f0c,23,52),(0x5000004fb44f9e6c510,24,24),(0x37339782f11f1287f1e,24,39),(0x1612daba6b4a9f09c820,24,45),(0x9cc64c5466c2aa83fe0,25,29),(0x2101569208bb9674a418,25,52),(0x4b4173866cf82c87e70,27,52),(0x2a107349ac15d3c28f8,29,29),(0x1f623712f2b82c0a1b38,29,32),(0x2704b95c58a6f4a709e,29,39),(0x28effc59911fe23c1bc4,29,46),(0x2bc604d94f88e3b13ac4,29,54),(0x3a1607242f81994c01a,32,39),(0x2badf0f66c1337027bd8,32,52),(0x13d19c5a86e54c6d3d98,32,53),(0x2b0c037770f7c459e12c,32,57),(0x7dab9296fa5a5c0fa38,33,34),(0x4a540e5edcc5509ca768,33,35),(0x14e5c7b484be5a3b6744,33,43),(0x12d26f8fcf974896ec70,33,44),(0x3c2a88bda254754c921c,33,54),(0xadf77f1557c8c2e45e4,35,38),(0x3cd0b31fba11df5e02,38,43),(0x2ed238a8faf052d01e,38,52),(0x79820cde84e0ab4bc92,38,54),(0x2476615eeebea8751c4,38,57),(0x7ab2669080b1b01625,39,39),(0xe93937c19634dea71a,39,43),(0x5d8b934fe1f5597dfe4,39,46),(0x106b7a6f11b7023e677,39,47),(0xba6ab3fa1f65aa8bdf,39,51),(0x43c63c3ac490e3eba2d,39,56),(0x5038f845ab937b0fba,40,52),(0x33e605e0b07ad678c56,40,54),(0x1d3e1749fdf0067a9a8,41,46),(0xd28872748ed5239b18,41,52),(0x5e603ebc457f96982a,42,47),(0x1275f0534a4740814dc,42,56),(0x332f397780115a074c8,44,51),(0x3b22485a61e6844b7a0e,47,47),(0xcda67eeba6d25f8860,47,50),(0x1031efecc7a31850cfb6,47,57),(0x35bde1ae11042b1775fa,53,56)]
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
theorem conclusion : AffineWireTree.Solves t7101 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7101

namespace W113Vega13.C00.N7103
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7103.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xb02667c716b14e4,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x1f7e4ec37e827c4a,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b020a380535052e052d052c021d021602140210060e060d1e17]⟩,⟨2,0x1a7bd3df67e18306,0x110101021100,[.raw 2 0x35ddf5f 8 0x13902012e022204]⟩,⟨2,0x3629440f1b9ca68,0x120111100,[.raw 2 0x3fdf55f 31 0x12f012e012b060a380535052e052d052c021d021602140210060e060d1e17]⟩,⟨2,0x1660d1a89b4ed904,0x1101021010011,[.raw 2 0x177ddf5 27 0xf380536192e052d0f2b041d041a02180410080e080d2317012f02]⟩,⟨2,0x55f882fb7d01202,0x10120101100,[.raw 2 0x3ddf75f 27 0x12f020f380536192e052d0f2b041d041a02180410080e080d2317]⟩,⟨2,0xaa08a45b614e058,0x10110201100,[.raw 2 0x3dd7f5f 29 0x12f020a380f3405330a2b0a230a22021d041a0413040e060d14011e19]⟩,⟨2,0x18119d803b513934,0x110101021110,[.raw 2 0x35ddf57 8 0x139020104012d02]⟩,⟨2,0x42bae27733feee8,0x1001010210001,[.raw 2 0x1f77dfd 33 0x12d0246380a370a33232b022714211c200e1d0e16181504140a10018c0101a51b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7103.length) := [(0x7afef7d73ed1128,2,27),(0x2cb9468c5ef447c,2,42),(0x82b3891a80673180,3,13),(0x1022f53706873ea4,13,13),(0x5cc80345d4821e7c,13,46),(0x3a5c662b6e329f6,13,51),(0x2aed62cb14d2fa8,14,14),(0x13bb590f5e1522c0,14,22),(0x8e10b7a3d583b9c,14,27),(0xb89681fff8283ec,14,36),(0x1d224310230a45be,14,54),(0x9128ddc9352ff26,14,55),(0xe31f06ee521e970,15,43),(0x10c24c931b7ad2d0,15,53),(0x8ec261d0053133e,15,54),(0x1ec84ba63058b3c,16,26),(0xbb031e4719091a4,16,51),(0xebab57a1c1aaaf8,16,52),(0x80e259ab6803ad0,17,29),(0x4f6a2edc6d72ec64,18,43),(0x403ac82278e45d8,19,43),(0x3736c2dac7744410,19,46),(0x1465b8ec059fe460,20,22),(0x10ade072655c8120,20,24),(0x10003238c79d39fc,20,33),(0x1de8da41ab32bb76,20,47),(0x3e17c40db9f4032c,20,52),(0x69ef460672f7a36,20,57),(0x11e454d0d8341e74,21,29),(0x10ce2277d622a35c,22,24),(0x9cc60dc2d0807f0,22,27),(0xcec1bd205e36ccc,22,31),(0x108bc24a4fb53c20,22,36),(0x2e04593ed561e1e,22,51),(0x3010f9df64965a2c,22,53),(0x24a75227a9232a46,22,54),(0x42a28c871da8dca,23,43),(0x1ca0be8cf28c144,24,24),(0xb49badeab117268,24,29),(0x258728a3957d1d20,24,47),(0x35d01d27c8c9ee8e,24,53),(0x1fdb634898fe1fca,25,45),(0x540d4366a566587c,25,56),(0x4e82dcdddbdae70,26,26),(0x481c7a529bdc9624,26,34),(0x3827c7f7dfcab706,26,43),(0x53d73a5ced371ae,26,56),(0x9003a915fbf1dc6,27,51),(0x2491e0e445b82414,29,31),(0x19e5bc63ee84d6c0,29,32),(0xd340bf16ad7c400,29,33),(0x374328dc2d9fefc8,29,48),(0x359d84a538fdae,29,51),(0x133ca66188134900,29,53),(0x15a1834812072e36,29,57),(0x2c566c31e374b342,30,43),(0x14e107a9dea89032,30,51),(0x837164a9e8042fe,31,43),(0x3beefec233f535b0,33,43),(0x30ef436a2f0274be,33,51),(0x2253885440e11300,33,53),(0x2cbe2cfaa578d8a6,33,56),(0x179a53cc17ba85c2,34,46),(0x237658f4a577ed4,36,42),(0x50121625f65528ca,36,52),(0x1f57213556e6268,38,43),(0x14b3270b5a10683,38,51),(0x2ba1777f70b4509,39,43),(0x9aa44ba7320210,39,51),(0x307c2220ac5ced4,41,43),(0x1b0faa33aeda678,41,56),(0x1be6b5cb38ac2c6,42,56),(0x2a9331ff792ca1a6,45,46),(0xab936f3564dcf41d,45,48),(0x1b6c899fa079bb966,45,54),(0x3f05d153d6449360,46,56),(0x5d5ec0b25c8d5118,47,47),(0x2a3817957277a75a,47,53),(0x1634150e5454fe27,49,56),(0x178c7c7731ed892e,50,50),(0x9beac42792e672b,53,54),(0x75b1fbaec64ba639,53,57),(0x20ced801d7f83d42,55,56)]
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
theorem conclusion : AffineWireTree.Solves t7103 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7103

namespace W113Vega13.C00.N7104
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7104.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x3f337ed63118b0c,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0xf94696e33a056a,0x101201010011,[.raw 2 0x377ddf5 31 0xa390a38053605330f2e0f2b0c1d021b021a0218020e0a021e19012f020c04]⟩,⟨2,0xcfbc1fa69202a64,0x200100111100,[.raw 2 0x3fdf55f 31 0x12b0203a93903a93503a92c042a1527281f2816281201aa0e03cc0d0fd015]⟩,⟨2,0x8b6ba04bb5b485a,0x110101010002,[.raw 2 0x35dddff 25 0x131020a390a3805360533021b081a02180616020e0a021e15]⟩,⟨2,0x93051ca2d3e76,0x110101011002,[.raw 2 0x35ddd7f 10 0x136020a040139020204]⟩,⟨2,0x1d61838b932ee98,0x110101011102,[.raw 2 0x35ddd5f 19 0x53605310221022002180216020e0a0f013902]⟩,⟨2,0x10158f40f47e358,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013902]⟩,⟨2,0x473bd0ad1f62d0c,0x120111100,[.raw 2 0x3fdf55f 35 0x12f012e012b0603a93903a93503a92c042a1527281f2816281201aa0e03cc0d0fd015]⟩,⟨2,0x11a62d756931786,0x100101011002,[.raw 2 0x37ddd7f 10 0x136020139020a020206]⟩,⟨2,0x6898b0819280988,0x1001010101112,[.raw 2 0x1f77757 25 0xa390a3805360533021b081a02180616020e0a021e15013102]⟩,⟨2,0x119b22f4b539af2,0x1001010110002,[.raw 2 0x1f775ff 25 0x12d020539053805360533052f0421021d0216020e0a020f15]⟩,⟨2,0x70460a58b8245a,0x1011011200011,[.raw 2 0x1d75ff5 30 0x5393c381e351e2f01290c1d2419161624150c14180d460a01b419012b02]⟩,⟨2,0x1129e94d2b1edec,0x1211011000011,[.raw 2 0x1d75ff5 31 0x3a93903a93503a92c042a1527281f2816281201aa0e03cc0d0fd015012b02]⟩,⟨2,0x2224338308a5410,0x1010210101100,[.raw 2 0x1df775f 31 0x12f020c040a390a38053605330f2e0f2b0c1d021b021a0218020e0a021e19]⟩,⟨2,0x3b81feef0642840,0x101021010011,[.raw 2 0x377ddf5 12 0x12e012c012b06012f020c04]⟩,⟨2,0x4e6e86a3d22f56c,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13902012a012901280127012614214620141a01af11]⟩,⟨2,0x5cc2c9f6f4e2c,0x1001021010011,[.raw 2 0x1f7ddf5 27 0x12e02193502ac2f192d01af2c02ac2b042801263c10320e03c213]⟩,⟨2,0x5483146d3b9d50,0x1001011020011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,0x1ebaeb66a847058,0x1001012010011,[.raw 2 0x1f77df5 35 0x12e0201dc3819353c34553301912f3c2b022a018a20181d141b40160a113a0e04831b]⟩,⟨2,0x21ea76e20bb0cc8,0x110101210100,[.raw 2 0x35ddddf 14 0x1370132012b020a080139020304]⟩,⟨2,0x12c0aeff9ea800a,0x1001010201011,[.raw 2 0x1f77f75 14 0x13902030401370132012b020a08]⟩,⟨2,0x2beae03be5b2c9c,0x1011010200111,[.raw 2 0x1d77fd5 12 0x139020a0202060138020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7104.length) := [(0x250d48e8cb5aca6,2,39),(0x135ebbcefb4c340,3,13),(0x31ce768d03b1c40,3,31),(0x1b331b0bfd2b288,3,38),(0x8987b6a08fd5ce4,13,13),(0x31ce768d03b1c40,13,51),(0x25f1dddb463ecbb6,13,54),(0x803fae53268df80,13,56),(0x6dfacb301733420,14,22),(0xf52c37cc931630,14,39),(0xae3a4ff7ba684c6,14,51),(0xc7218b3e3c412e6,14,55),(0x6c038e6400264fa,14,56),(0x24e5b12d8c53c9e,15,43),(0x84b090fab24038a,16,24),(0x77b06668f2a2adc,16,33),(0x147c02034197c238,17,35),(0xefb3a8920e95c80,17,43),(0xbcb189bf9c1be3c,17,46),(0x4e76558ffe591fc,18,46),(0x82995503d9acae6,19,43),(0x4cbc27e42b2c49e,19,46),(0x48c3b3cb5ed4910,22,22),(0x4c528ee0194c00,22,38),(0x6dd1ee7c421c56,22,46),(0x8ce5d6e2509b754,22,55),(0x3305e15b0d52026,23,24),(0x3e80a1afae4560,24,25),(0x97d35dcf140e73e,24,32),(0x9f51d3a590db966,24,33),(0x446d3882b3e319,24,40),(0x151e2ce647de33c,24,41),(0x66df612dfdc26d7,24,47),(0xc4539fda6ecef62,24,48),(0x61400ec2e340b09,24,53),(0xbb72a6cdd9e419d,24,56),(0xb7382bc8d49eaa8,26,26),(0x528e2d61e9806ac,26,35),(0x6a91e5c700d4dec,26,46),(0x16f71791033693b8,26,56),(0x2b68476f9db6fd4,27,33),(0x637139e2788b2f4,29,29),(0x251f9429aa09d4c,29,32),(0x415e78a367c281c,29,33),(0xc56cd10d555c718,29,46),(0x66785958716396e,29,47),(0x1223dbda8c64d566,29,50),(0xbbc5645054e9bf8,29,55),(0x8b5e0a85fdb760c,29,56),(0x31f9932967bcee,32,42),(0xca477c6339da22a,32,47),(0x3d61a580e93ead6,32,50),(0x2e8447701c234458,32,56),(0x366c71b1f855c8,32,57),(0x472885e36cafe66,33,43),(0x12b3900065e96b26,33,53),(0x8cdac0f65c77eea,33,56),(0x1e462092459ab8,35,38),(0x629a02f457a78,35,39),(0x9a10a49dc8f5b8,35,52),(0xa7cbacb69b2a0e,39,46)]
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
theorem conclusion : AffineWireTree.Solves t7104 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7104

namespace W113Vega13.C00.N7106
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7106
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7106.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x6a716462472109e70,0x1000120111100,[.raw 2 0x1fdf55f 14 0x133012f012e012d012b0a012c02]⟩,⟨2,0xf700b13da2d37916,0x200100111100,[.raw 2 0x3fdf55f 15 0x12b0201360135012e012c020b020b]⟩,⟨2,0x182cc3074671670aa,0x100100211100,[.raw 2 0x37dfd5f 37 0x12b0202c53604d83502c52f02932c09290b2764235a2001821d03cc1901c8166e150b9119]⟩,⟨2,0x64455a099eb447c48,0x120101010001,[.raw 2 0x37dddfd 8 0x131020136020304]⟩,⟨2,0x6d3f9bb6daca6e30,0x1001010121110,[.raw 2 0x1f77757 12 0x136012e012b020308013102]⟩,⟨2,0x1da75b1782431d628,0x120101011001,[.raw 2 0x37ddd7d 8 0x131020304013602]⟩,⟨2,0x1924a6325a34db3a0,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0x152cd42a0d040acd0,0x1001010210001,[.raw 2 0x1f77dfd 16 0x12d0201340133012f012c012b02010c]⟩,⟨2,0x7a96bfb177f29c50,0x1001010210011,[.raw 2 0x1f77df5 16 0x12d02010401340133012f012c012b0a]⟩,⟨2,0x4cb4943819260ad0,0x111021000011,[.raw 2 0x357dff5 14 0x12c020133012f012e012d012b0a]⟩,⟨2,0x2d78c553741548810,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7106.length) := [(0x4e4e9a2caf49f8f0,2,39),(0x15b10684962c4fab0,2,51),(0xe7980deb5508a3e90,3,20),(0x3bfc047190cea7c5d0,3,34),(0x1a6a54a65618e3910,3,39),(0x29a20e17c72d5f2a0,3,42),(0x2f079124074d3bd68,3,44),(0x540c103d714a235e88,3,45),(0x282743e919ef0e3d98,3,53),(0x3815facc203fb7e0e8,3,55),(0x22a28b9608485b5680,9,35),(0x2da1ae59ce9380c2b0,9,47),(0x3217699eddc0afe930,9,51),(0x5c44324984d6860,13,29),(0xfff002b460a0e350,13,45),(0x4634d581571a12460,13,52),(0x19184b36976b8d580,14,14),(0x1f03661b1aa8d0f140,14,35),(0x8f2ca6c411f87c20,14,52),(0x59f40ee07d9b6c024,15,43),(0x19f7f14f8c4cf4ad0,15,52),(0xadac32b2e0a8505b4,19,43),(0x99e8266b1bc652710,19,46),(0x674e140ab931026c0,20,46),(0xde1d9f58af0135940,22,35),(0x141a76a123ee06a10,22,47),(0xd8e8ff847faa460a8,24,43),(0x55632512806f74790,24,46),(0x3937b779ac0ba8d00,24,51),(0x2bc48427c41045e00,24,55),(0x1ac24cba8efe1380,25,52),(0x70ac4caac7e62ea82,26,43),(0x7fae9f6c93ad7f9b0,26,46),(0x79380c7e7a2323da0,29,35),(0x76fbb0848ee22396a,29,43),(0x1066cbd9d5ef00de30,29,46),(0x252014093c01f5bf0,29,47),(0xc986bcab35c847c0,29,48),(0x83163f271c1473610,29,50),(0x4911f166c70e9e740,29,53),(0x3046b909d81f32b00,32,34),(0xf735ee7aeb0ee80,32,42),(0x6e65c1fefd4b29df0,32,47),(0x79ecca29c595fd420,32,50),(0xa6153a9a40a57f910,32,52),(0x50961b0752a9b4140,32,53),(0x1e2a5e1b3d4b9d99b0,32,55),(0x145bbc45d4aca5da0,33,36),(0x11473bda84eb4b90,33,39),(0x5cfa85a5ff3b9b7e0,33,45),(0x922546785eaacc090,33,53),(0x1ba4cfe711f23e460,33,55),(0x16761486bc14785d0,35,52),(0xffa02ba1d2afdec20,36,54),(0x33bd258a62bce00,38,52),(0x6347f1777e9de510,39,54),(0x17fb5b6ffc38dc774,42,54),(0x82827cb7a86b4c11a,43,43),(0xebb0a1458977668b2,43,45),(0x187e6811f15407da63,43,49),(0x1db88818896305353f,43,50),(0x25af3f827d6c787a5f,43,53),(0x1aee5a46589579befd,43,55),(0x83ecdfea13b855058,44,44),(0x19b7360cb6d013c4d8,45,46),(0x1d82c8a6bf6f461840,45,52),(0xb11c443e4d9be5040,46,50),(0x37cb5b79889c02f808,46,53),(0x312800e4b06201ba20,46,55),(0x461ce8ffb905c71c8,47,51),(0x943afc0c2c7b68590,47,52),(0x1c80570c08c112a31c,47,54),(0xd1de502757477b8c4,50,54),(0x9d8a32e2593471384,51,54),(0x12530ca4615c3c31c8,52,54),(0x1414a7d4414c20312c,53,54),(0x46d703f8abe53f5380,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x771f21a2d80144aa0,![3,1,-2,1,1,-3,3,-3,0,-2,0,4,-2]),(0x2d20015a22c2e0960,![0,2,4,0,-3,0,2,-1,-1,4,-3,1,-2]),(0x50a232765ad5020,![12,-2,1,-1,2,-10,-18,1,-19,1,-5,40,25])]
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
theorem conclusion : AffineWireTree.Solves t7106 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7106

namespace W113Vega13.C00.N7107
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7107.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x657a0d9f08aa90,0x1000120111100,[.raw 2 0x1fdf55f 14 0x133012f012e012d012b0a012c02]⟩,⟨2,0x1cb5b3e731b6e0,0x1200100111100,[.raw 2 0x1fdf55f 10 0x133012d012b06012c02]⟩,⟨2,0x914d60c11b3e0,0x1001010121100,[.raw 2 0x1f7775f 14 0x137012e012b0203080131020104]⟩,⟨2,0x95831a930544e4,0x120101010001,[.raw 2 0x37dddfd 8 0x131020136020304]⟩,⟨2,0x4a160bfc47cd70,0x110101020001,[.raw 2 0x35ddffd 12 0x131020136012e012b020308]⟩,⟨2,0x10150a59e42ec4,0x110101021001,[.raw 2 0x35ddf7d 12 0x1310203040136012e012b06]⟩,⟨2,0x462eed035cdad0,0x1001020111100,[.raw 2 0x1f7f55f 14 0x137012e012b020308012c022404]⟩,⟨2,0x295edb8b5e4b00,0x110101201100,[.raw 2 0x35ddf5f 16 0x1340133012f012c012b0a012d020104]⟩,⟨2,0x21369a7278b558,0x110101201110,[.raw 2 0x35ddf57 16 0x1340133012f012c012b02010c012d02]⟩,⟨2,0x338115ede3ccc8,0x100100211100,[.raw 2 0x37dfd5f 37 0x12b0202c53604d83502c52f02932c09290b2764235a2001821d03cc1901c8166e150b9119]⟩,⟨2,0x10528a076943d8,0x1001020110001,[.raw 2 0x1f7f5fd 14 0x12d020133012f012e012c012b0a]⟩,⟨2,0x23f3b67e7f9e50,0x1001010210001,[.raw 2 0x1f77dfd 16 0x12d0201340133012f012c012b02010c]⟩,⟨2,0x2a074315253b98,0x1001010210011,[.raw 2 0x1f77df5 16 0x12d02010401340133012f012c012b0a]⟩,⟨2,0xaf805285a2458,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f020134020b020106]⟩,⟨2,0x18fae055b7368,0x1000102111100,[.raw 2 0x1fdf55f 14 0x1340133012f012e012b0a012c02]⟩,⟨2,0x31ca7506dc68d8,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7107.length) := [(0x2d70a1d369b4d8,1,39),(0x6243a59a17afbc0,1,51),(0x5aaae861d14e0b8,1,55),(0x53bc70fcd2fed8,2,39),(0x275f21d7558208,3,16),(0xf556afaab1cc58,3,19),(0xdf34706ef2fdf8,3,25),(0xfe2bff7ccff098,3,36),(0x4a25fa57184a40,3,41),(0x267d7a40dabd9a0,3,45),(0xafc072f275b9848,3,53),(0x87f7699bb89aa0,4,53),(0x90f2f17e925b0,13,29),(0x1a80a1dcbb825d0,13,43),(0x927dbce092e390,13,46),(0x1067f7ef54292d0,13,50),(0xa22d4ae3a3be68,13,52),(0x12ad8b8949df570,13,53),(0x87cbf875df900a,15,43),(0x9ea9da8fe43010,16,52),(0x12119fd841f52e4,18,43),(0x13477efc84d127c,18,46),(0x17b39abc0dc060,19,35),(0x12700a57c55c248,19,43),(0x10e6a135297ac64,19,46),(0x648d162a22fa60,19,51),(0x16973790a02048,22,22),(0x518899fb0b2c90,22,43),(0x112c7fb0b14dc,25,46),(0x9fd8df645c3520,25,51),(0x2e8fc370bb0378,26,26),(0x1998175c340a510,27,35),(0x841f341233bfa0,27,55),(0xecac4e101ea030,29,35),(0xadab3e6b483f70,29,48),(0xda0d886606ea38,29,49),(0x11b37eb886d7a50,29,50),(0x5457355e5985c8,29,51),(0xc3887d055d768,29,53),(0x60e478c3666580,31,35),(0x68e1b08c56eb90,31,44),(0x894a8be7112e88,31,51),(0x398cd2e49b6590,31,55),(0xe12097402bdd4a,32,43),(0x2547191383d4,32,46),(0x1308ab4d11b5110,32,53),(0x73fd0eea2d8e84,33,43),(0x64caa9bf01ef58,33,44),(0x1717f0e5b3f2ea0,33,53),(0x64f7269906e2d20,35,52),(0x16d147a753d6c70,35,53),(0xa419433da67ac,38,43),(0x13c5becce9764,39,39),(0x1a583215e562a8,39,47),(0xaa31f13eaf7e0,40,43),(0x9a6ec096d8c88,42,55),(0x107dc6f794f9160,43,48),(0x42071ffef5a2b63,43,51),(0xe9fc5580e660d3,43,52),(0x393bbfbacc40414,44,44),(0x37935ecff881e4c,44,51),(0x144fdadfe39798,46,48),(0x1332a1ee22eb102,46,51),(0x2e29aa6ef7688f4,46,52),(0x1de86d4de6cf29a,46,53),(0x5ae579657d554,47,47),(0x1623b379ae4d156,47,48),(0x34239fd0aea098a,47,50),(0xbd2f1b6025aa4,49,50),(0x1b5379695eb2d54,50,50),(0x10945ce17c7c038,50,51),(0x44878c6687e484,51,52),(0x2514492545f13b4,51,53),(0x1c048b89eaa466c,52,55),(0xcb73cbe104e77c,53,54),(0x6ee2adacbdcfd00,53,55)]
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
theorem conclusion : AffineWireTree.Solves t7107 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7107

namespace W113Vega13.C00.N7112
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7112.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,67203,0x1101201010011,[.raw 2 0x177ddf5 12 0x1390133012e022208012f02]⟩,⟨2,0x1a09d,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2afba,0x110101020001,[.raw 2 0x35ddffd 12 0x1310201370135012f020c08]⟩,⟨2,0x2efae,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0x201e4,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13802012c02]⟩,⟨2,34396,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b020534053305320531052f0a2c0419041602100f13]⟩,⟨2,15399,0x1001010210001,[.raw 2 0x1f77dfd 16 0x12d0201340133012f012c012b02010c]⟩,⟨2,64521,0x1001010120001,[.raw 2 0x1f777fd 14 0x12d020137013501330131012f0a]⟩,⟨2,32111,0x1001010121001,[.raw 2 0x1f7777d 14 0x137012f012d0601350133013106]⟩,⟨2,13412,0x1001010121110,[.raw 2 0x1f77757 12 0x1370135012f020c08013102]⟩,⟨2,90532,0x101201010001,[.raw 2 0x377ddfd 12 0x139020133012f012e022208]⟩,⟨2,29846,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x12e02012f020b04]⟩,⟨2,24218,0x110101021110,[.raw 2 0x35ddf57 14 0x137013501330131012f0a012d02]⟩,⟨2,21665,0x1001002110001,[.raw 2 0x1f7f5fd 14 0x134020133012f012e012c012b0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7112.length) := [(6831,0,0),(15515,0,1),(14081,0,2),(14613,0,3),(15273,0,4),(15560,0,5),(15657,0,6),(14466,0,7),(15639,0,8),(14114,0,9),(14753,0,10),(15507,0,11),(15295,0,12),(7158,1,1),(15108,1,2),(15154,1,3),(15144,1,4),(14523,1,5),(14214,1,6),(14713,1,7),(14998,1,8),(15477,1,9),(15704,1,10),(14930,1,11),(15360,1,12),(0x918da,1,51),(6374,2,2),(15336,2,3),(15300,2,4),(15499,2,5),(14928,2,6),(15947,2,7),(14870,2,8),(15081,2,9),(15458,2,10),(15016,2,11),(14676,2,12),(0x124190,2,52),(0x184c20,2,55),(7306,3,3),(15213,3,4),(14908,3,5),(14960,3,6),(14763,3,7),(15489,3,8),(14591,3,9),(14310,3,10),(15058,3,11),(15585,3,12),(7267,4,4),(15245,4,5),(15640,4,6),(14597,4,7),(14568,4,8),(15109,4,9),(15314,4,10),(15020,4,11),(14245,4,12),(7147,5,5),(14059,5,6),(15172,5,7),(15149,5,8),(15234,5,9),(14923,5,10),(14835,5,11),(15578,5,12),(6726,6,6),(15533,6,7),(15200,6,8),(15363,6,9),(15212,6,10),(14860,6,11),(15758,6,12),(6213,7,7),(15719,7,8),(14692,7,9),(15987,7,10),(15561,7,11),(15647,7,12),(7052,8,8),(15615,8,9),(15240,8,10),(14594,8,11),(13999,8,12),(7160,9,9),(14189,9,10),(15171,9,11),(15545,9,12),(0xcd8c8,9,52),(6535,10,10),(14890,10,11),(15222,10,12),(0x35af9,10,52),(81428,10,57),(7417,11,11),(14612,11,12),(6821,12,12),(0x18276c,12,43),(0x55f2b,13,52),(0x2cf3f,13,55),(28335,14,31),(11061,14,36),(0x19493,15,55),(0x8cf83,17,55),(0x24664,19,55),(0x2ee0e,20,52),(0x51f4d,22,43),(0x5c6cf,22,46),(0x326e0,22,51),(18709,24,55),(0x3fe60,25,55),(0x1ffbb,26,43),(0x2514c,27,55),(0x88e82,29,51),(0x518fe,29,52),(0x1b91a,32,34),(0x4fab2,32,36),(0x4040a,32,57),(17326,33,39),(0x3ddcf,33,52),(18967,33,55),(0xed97d,34,43),(0x20d8c0,34,46),(0x6f49c,34,49),(0x18cf80,35,35),(0x158a3d,35,43),(0xab28d,35,44),(94312,36,38),(0x169efa,36,43),(0xe3601,36,51),(0x1d31bc,36,53),(77458,36,56),(17226,38,52),(25805,39,46),(2189,39,47),(70928,39,53),(0x7c0f6,43,43),(28248,43,45),(0x4daa1,43,49),(0x140bd1,43,55),(52704,44,44),(0x18060d,44,49),(0x6ba79,44,53),(0x1240e3,45,46),(0xb3b4d,45,49),(0x3185b,46,52),(0x1f1074,46,55),(0x89223,46,57),(0xe3263,47,50),(0x183722,47,56),(0x9564f,47,57),(0x72025,48,57),(0xdc2ab,49,49),(0x7aacc,49,54),(0x155ed5,49,55),(0x50d68,49,57),(0x49736,50,52),(0x2d047,51,54),(0x23a5f,51,57),(0x74544,52,53),(0xaa97a,52,56),(0x21dc59,53,57),(0x4219a,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(411,![37,-31,34,3,6,-32,-40,-15,3,19,21,-4,21]),(987,![17,12,40,-6,-12,-1,17,2,-9,-4,-27,-6,-12]),(385,![2,-3,7,13,-22,15,24,-40,-11,11,38,4,-20]),(343,![31,-11,-12,-38,17,-13,9,3,-13,-40,16,37,-24]),(729,![23,-3,-17,18,-7,0,-6,40,-29,23,9,-14,-30])]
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
theorem conclusion : AffineWireTree.Solves t7112 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7112

namespace W113Vega13.C00.N7113
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7113.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x19b5ac827aeb814,0x1101001210011,[.raw 2 0x177ddf5 25 0x5390f37053505340531052b28230e13040e020d3215012f02]⟩,⟨2,0x1e1ebf427325328,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13802012c02]⟩,⟨2,0x54848455b6dc,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0x17ad152c56c5680,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x11cd7efd0de4d28,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0xe7d07cd0e129de,0x110101020001,[.raw 2 0x35ddffd 28 0x13102553955376e351930012701260a211e1a22180a100a0d01f517]⟩,⟨2,0x3ec8ed87bcee3a8,0x120101010001,[.raw 2 0x37dddfd 10 0x1310201390138012c06]⟩,⟨2,0x17670205ce941a2,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x101680b50511524,0x1001101210000,[.raw 2 0x1f5ddff 12 0x132020139012c012b020008]⟩,⟨2,0x468f4935956de0,0x1101001012011,[.raw 2 0x177ddf5 6 0x13702012f02]⟩,⟨2,0xc110afba30c55a,0x1001020110001,[.raw 2 0x1f7f5fd 14 0x12d020133012f012e012c012b0a]⟩,⟨2,0x9d1cb599d1f1ec,0x1001010210001,[.raw 2 0x1f77dfd 16 0x12d0201340133012f012c012b02010c]⟩,⟨2,0x348cffd76c3bb4,0x1001010121110,[.raw 2 0x1f77757 28 0x553955376e351930012701260a211e1a22180a100a0d01f517013102]⟩,⟨2,0x660b03a7e4bbe,0x1021010101110,[.raw 2 0x1f77757 10 0x1390138012c06013102]⟩,⟨2,0x3ee7769ac2d0de,0x1001010121001,[.raw 2 0x1f7777d 14 0x137012f012d0601350133013106]⟩,⟨2,0x527c16205a2920,0x1001002110001,[.raw 2 0x1f7f5fd 14 0x134020133012f012e012c012b0a]⟩,⟨2,0xce00df4ddf3b78,0x110010201111,[.raw 2 0x35f7f55 12 0x139012c012b020008013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7113.length) := [(0x683189fd54a300,1,51),(0x4f21a27404f7b80,12,57),(0x27d77e3f63bf322,13,43),(0x3bcb9331e45b828,13,55),(0xacc6f2677a1638,14,14),(0x2d8e4b316a9b240,14,22),(0x8acbef354b446c,14,31),(0x77fdcfd8c6316c,14,35),(0x8739bc94c9dc010,14,43),(0x25376b6813fa878,14,44),(0x141fa3b545b083e,14,45),(0x5a4f4a43ee06f42,14,55),(0x138ec6705ec80aa,16,57),(0x775987a57092f7c,17,52),(0x52b021b35891a20,18,57),(0x87e302b3b08e9a0,19,55),(0x86516c79431e4,22,51),(0xc6d7804eec2c6a,22,55),(0x2ae386a39c06a3e,22,57),(0xb3291bd7ec85c70,24,36),(0xec02fa83cddfb2,24,52),(0x527ee9560a5deb0,24,54),(0xb9fba4ee88a42a0,26,43),(0x4a80e9ab6876e62,29,43),(0x147973bcb1cf2,29,52),(0x1cd9e6137b73706,31,43),(0xa1ed6725eecc4d8,31,55),(0x123613bccd8fbcb4,32,36),(0x3a66d47bbfbcaec,32,54),(0x468f349daac34,33,39),(0x1ae2868810d554,33,52),(0x6a8c4129d4d4630,34,46),(0x26a6dc4a4bd7e08,35,49),(0x1fe905fb5a97e0,36,38),(0x6a8c4129d4d4630,36,46),(0xf4b761d16a19c7c,36,49),(0x12a4c0c141e0aec8,36,51),(0x3f3efb2097128ba4,36,53),(0x908952085d84b,38,52),(0x648f87bbbbb5a4,38,54),(0x10e21ea22470f58,39,47),(0xe9818fdb8dcb3e,39,51),(0x42fca0f6576a1,39,52),(0x18d89440f1bc85b,39,53),(0x6f79a03d3f1a7b,40,49),(0x478cf9fc442a01,40,54),(0x13c1c1e79010549b,43,43),(0x8efaf7632944b93,43,44),(0x164ada60c04349d,43,45),(0x2e4c00352cf6c8f,43,49),(0x584d9fe30dbeb28,44,44),(0xe636d0aa51a00cf,44,46),(0x11357059a3fc04eb,44,49),(0xcb68b5fe8cba714,44,53),(0x1eacc8bf5bc8b5a,45,45),(0xaad28eafb5e911c,45,46),(0xb3adada13bcdd0c,45,47),(0xbbfad9472741902,45,49),(0xa51768f68410ccf,45,55),(0x1b6352d8bf7e0496,45,57),(0x559187e29d8efe1,46,52),(0x9577c3eb7dd3b0f,47,51),(0xaa9a0d1a17a4f3c,47,56),(0x95d4f415e134f70,48,54),(0xb4dada34d439b48,49,49),(0xce09545bcc372bd,49,55),(0xda27184e194e3a,50,50),(0x4e75a968be38925,50,54),(0x4cee85afa6009bc,51,51),(0x729fdc4479af00d,51,52),(0x1c79b0f06235e9fb,52,53),(0x6fc8cd6eb8f75b2,52,54),(0xd54987b10a0a7af,53,54),(0x13992519a90654a2,54,57),(0x6df0cffa65b496d,55,55)]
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
theorem conclusion : AffineWireTree.Solves t7113 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7113

namespace W113Vega13.C00.N7114
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7114.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x41d57a1a455888fba24f18,0x110101020001,[.raw 2 0x35ddffd 14 0x13102013701350133012f012d0a]⟩,⟨2,0x3d4cc67ef6cd0ff14b0de,0x100100211100,[.raw 2 0x37dfd5f 19 0x12b021e380534193001290a160a150214370f]⟩,⟨2,0x23dcaecbdbaa1bd311efa0,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020133012d012c06]⟩,⟨2,0x114445c8331e0a8f1c5be4,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x1a52db1cdb9e16fbbcaf52,0x1101001012011,[.raw 2 0x177ddf5 6 0x13702012f02]⟩,⟨2,0x1093e49bbb69a8473f924a,0x1101021010011,[.raw 2 0x177ddf5 21 0xa380537052e052b04180213020e020d0f11012f02]⟩,⟨2,0x2c1e4ec8ed3181d6d7dce,0x10120101100,[.raw 2 0x3ddf75f 21 0x12f020a380537052e052b04180213020e020d0f11]⟩,⟨2,0x1a5ef612b38eb9714d92e,0x1001010121001,[.raw 2 0x1f7777d 14 0x137012f012d0601350133013106]⟩,⟨2,0x36e37b3e75d2c9cd6ce0e,0x1001010210001,[.raw 2 0x1f77dfd 27 0x12d02193828340f33192f282b02270a21021e061d061632013717]⟩,⟨2,0x10877107ee451fead2d18a,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1320201380137012f020208]⟩,⟨2,0x1210ba67e3ffac00c38f46,0x110101021110,[.raw 2 0x35ddf57 14 0x137013501330131012f0a012d02]⟩,⟨2,0x344e74157aab08872df84,0x110012001111,[.raw 2 0x35f7f55 12 0x1380137012f020208013202]⟩,⟨2,0xb7d21af1397a8e1ffda64,0x1011010201111,[.raw 2 0x1d77f55 26 0x12a01290128012701261421141a461601af1101380132012b06]⟩,⟨2,0x9a5985e4a419da2f81bca,0x1010120101100,[.raw 2 0x1ddf75f 29 0x133012f012d06193805370f360f35052e052b04180213020e020d1e15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7114.length) := [(0xce3a8da0ebd60943ef89e,3,42),(0x24815d48f74460e11e6d0,13,36),(0x8e91ae6455e965df81f828,13,54),(0x508772aaa133193c696008,13,56),(0x17b0594431b9956d6184e4,14,22),(0x2a26a37cb1f8b71a8c8eca,14,51),(0x4be216f618253056160a04,14,55),(0x3ad04d4f13a5e682e4e214,14,56),(0x5610733dd0df0948f5d0d4,15,36),(0x2facd7943a432c6f9e65d6,16,43),(0x15ad1119d99b99cb32bea6,16,51),(0x3fa4633c95c59b58ca65f2,17,43),(0x1090386296ec2bd30e3162,17,51),(0x29caf95f228f73defe2da0,17,55),(0xa16f901dc3bdd9a4bfe0,19,43),(0x6e022cad636c1e3b2397e,19,52),(0x30f8b9a8bc0b77bcdcb1d0,19,53),(0x1b47e7f52350b25330cc9e,19,55),(0xdf325d66e645bf668447c,20,24),(0x1aac64ff4fe91e8f20e2e,20,50),(0x14fde5a5dee848f9f1348c,21,56),(0xa6e01c12787f8b638b898,22,22),(0x487840a1fe5b31d88a5f64,22,36),(0xc18145cdd1bc785e6bb0,22,42),(0x6c70016d4b77a1986c55dc,22,49),(0x253c4769a8e99f89949b2,22,51),(0x24fa8d24469e4a3b0ae692,23,55),(0x5f809fc43d946070f74b4e,24,45),(0x9398f035558d4bc76c280,24,48),(0xea6ac93e5f69aec9cb194,24,50),(0xbab51530f7e5099611ba6,24,55),(0x4ab2feacd25f95e38fa3f0,25,43),(0x9a374a21fe822c25081be,25,45),(0x28b947c9f6b58f9411e95a,25,50),(0x5880d7899b3f39b784a624,25,55),(0xd2cc4c886cf690d67ff8c,26,43),(0x136f954f6a47441c3d864,26,45),(0x794db99105c3749bb5380e,26,55),(0x24697d93c047d25603e22c,26,56),(0x3e5a90821ae193aeffb8e4,27,56),(0x382bfac78d15b37c6420,28,51),(0x58892652220c21ac34c00,29,29),(0x3882b560fbeb7bbdb08d6,29,39),(0xe5db6776da8ecc1b7821c,29,47),(0x4df6c2c5c40e568ac7c2fe,29,49),(0x8e911514c126885d77c57e,29,51),(0x3714f0fae4991724a91abe,29,52),(0x3ac520eb8f83a1e30dbca,29,56),(0x65bdfc74345dd1474ab0ac,30,43),(0x1b4840b50a020deae56fb6,31,55),(0x52da9d17faa6ecdde60c5a,32,54),(0x1bc249587d84e5dc41da,33,39),(0xe0422a16299701384dfc8,33,51),(0xb30baed0dd52500c650de,33,56),(0x4d91edbff98443c3626b70,35,54),(0xc5b714e2c41b5c9b203c2,36,38),(0x4de4a75c6612734c9b050,36,39),(0x330da2d008a9d9c0a7b822,36,53),(0x46805873c78d5fa66fb1,38,56),(0xcdb635bec4833baaa18f,39,43),(0xd8ef574b9f0525dcaaad9,39,46),(0xc15ea71903fa3bbac3a35,39,47),(0x728b2ac1b81245ecfabe,39,50),(0x25223b9e7b6c7f622ae3c,39,51),(0x4918718627fe41717927,39,53),(0xa31d70288a44a3256abc1,40,49),(0x7130ac650856bee923e5f,41,52),(0x18388e3582d61f1c13c3d,42,47),(0xbbe05cd6dcd9d9a0462a7,42,51),(0x86204f8b9d2c916f08e52,42,52),(0x11c7d46115e8e03646fb08,42,53),(0x2b7c70a5c71a09ad9f78,43,43),(0x64c94ecaf54d55c667a989,46,53),(0xd78ace71e8a3b1a83573f,48,50),(0x512adc598dc51deb12953b,49,49),(0x10d15d84b8510bf504a77b,50,53),(0xba232648dfad6ecc3f8774,53,54),(0x364af1927062a9a2f7fe35,53,56)]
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
theorem conclusion : AffineWireTree.Solves t7114 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7114

namespace W113Vega13.C00.N7117
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7117.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1e60faa,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x4e354ab,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x188d1fa,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3e86c0e,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f020134020b020106]⟩,⟨2,0x8e3e50a,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x558527b,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b020534053305320531052f0a2c0419041602100f13]⟩,⟨2,0x18dadd4,0x10210100100,[.raw 2 0x3df77df 12 0x1370201360133012e022208]⟩,⟨2,0x64285d6,0x110101020001,[.raw 2 0x35ddffd 10 0x131020135020c020306]⟩,⟨2,0x3434f5c,0x101201011001,[.raw 2 0x377dd7d 12 0x1360201370133012e022208]⟩,⟨2,0x6bbbb60,0x1101201011011,[.raw 2 0x177dd75 12 0x1360133012e022208013702]⟩,⟨2,0x24511de,0x110101021001,[.raw 2 0x35ddf7d 10 0x1310203040135020c04]⟩,⟨2,0x649df98,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020139020104]⟩,⟨2,0x2b92816,0x110101021110,[.raw 2 0x35ddf57 12 0x13501330131020308012d02]⟩,⟨2,0x34dbf84,0x1002100111100,[.raw 2 0x1fdf55f 8 0x138020304012c02]⟩,⟨2,0x22f898,0x110101001112,[.raw 2 0x35ddf57 8 0x139020104012d02]⟩,⟨2,0x9be00d,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7117.length) := [(0x9cda3,0,0),(0x1393ff,0,1),(0x1397eb,0,2),(0x1395fb,0,3),(0x13941d,0,4),(0x138d4d,0,5),(0x13909a,0,6),(0x139161,0,7),(0x13907c,0,8),(0x13932a,0,9),(0x1395dd,0,10),(0x139ece,0,11),(0x1397c5,0,12),(0x9c97a,1,1),(0x13940e,1,2),(0x139188,1,3),(0x1394e8,1,4),(0x13975e,1,5),(0x13939f,1,6),(0x1395d0,1,7),(0x1391d5,1,8),(0x1395d9,1,9),(0x138f7a,1,10),(0x13921d,1,11),(0x1393ae,1,12),(0x76ae3d80,1,51),(0x651e754c,1,52),(0x9cb95,2,2),(0x1393ea,2,3),(0x1395ba,2,4),(0x1394e0,2,5),(0x1390a1,2,6),(0x139518,2,7),(0x138ead,2,8),(0x1396c9,2,9),(0x138e0a,2,10),(0x1395b7,2,11),(0x13976c,2,12),(0x9c704,3,3),(0x13955c,3,4),(0x139466,3,5),(0x1393f7,3,6),(0x1393fa,3,7),(0x139276,3,8),(0x1393f8,3,9),(0x13927e,3,10),(0x13960f,3,11),(0x15b1ff21e,3,12),(0x12272c72,3,14),(0x7cd25842,3,36),(0xfd4550,3,42),(0x1351b5c8b,3,45),(0x8f3c2d99,3,54),(0x4fd1a627,3,56),(0x9c958,4,4),(0x1390c8,4,5),(0x1392f7,4,6),(0x1392ba,4,7),(0x1394f8,4,8),(0x139212,4,9),(0x1397a8,4,10),(0x13976f,4,11),(0x1396b6,4,12),(0x9cb02,5,5),(0x13976d,5,6),(0x139562,5,7),(0x139725,5,8),(0x139241,5,9),(0x139494,5,10),(0x138f97,5,11),(0x1393fa,5,12),(0x9cc94,6,6),(0x1395c3,6,7),(0x139590,6,8),(0x139484,6,9),(0x139255,6,10),(0x138fc2,6,11),(0x138df1,6,12),(0x9ca96,7,7),(0x1393fb,7,8),(0x139335,7,9),(0x139282,7,10),(0x13930d,7,11),(0x139416,7,12),(0x9cc66,8,8),(0x1394e4,8,9),(0x13963f,8,10),(0x138bea,8,11),(0x138fa3,8,12),(0x9c940,9,9),(0x139539,9,10),(0x139632,9,11),(0x1394e5,9,12),(0x9cbb9,10,10),(0x1390ef,10,11),(0x139116,10,12),(0x623ffffe,10,54),(0x9cf47,11,11),(0x139671,11,12),(0x9cd37,12,12),(0x5690d46,13,57),(0x4950373,14,36),(0x89737b2,16,43),(0xfc4cd8c,16,52),(0x13e2772b,18,43),(0x15da68e,20,51),(0x9963d43,22,43),(0x19ab3a0a,22,51),(0x45e65bc,22,54),(0xdd4643,24,52),(0x1011c6dd,25,43),(0x1f11831,26,43),(0x8d07a9,27,52),(0xac34bdc,29,51),(0xb0d01ec,29,54),(0x6221de1,29,57),(0x3f3e23,33,39),(0xbcb69404,34,46),(0x2e7069e4,34,53),(0xb5a93ad,35,36),(0x1759f855,35,54),(0x1de5d9d2,35,57),(0x2b05a95,36,38),(0x42864547,36,43),(0x3f67e725,36,51),(0x1df5eae8,36,52),(0x865140f6,36,53),(0x6533f2,39,43),(0x10011d,39,46),(0xfb2510,39,47),(0xe99b54,39,52),(0x4a20c1c,39,53),(0x19c6c73,39,55),(0x19c6416,39,57),(0x56253c,42,43),(0x26b1137,42,52),(0x123adf56,43,43),(0x2f05415,43,47),(0x100e048b,43,57),(0x8375c3d7,44,46),(0x54009a6,44,49),(0x64fc626,44,57),(0x5ccf232c,45,51),(0x6bd8089,46,51),(0x928557ec,46,52),(0x1a216db4,47,57),(0x21e96bee,49,57),(0x1ab1590e,50,57),(0x86212e0d,51,54),(0x1d7060,52,53),(0x180cba82,52,54),(0x3bc260a3,52,56),(0x42d91103,53,54),(0x166a3677,54,56),(0x9d014af,55,55),(0x29110613,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2127e,![39,-6,16,3,17,-24,-40,-11,-23,1,5,39,39]),(0xb030a,![23,13,40,0,-10,-10,-16,-14,-4,25,-21,0,4]),(0x19abec,![35,-13,-13,10,5,-27,10,-12,-7,1,14,40,-29]),(0x2a498e,![32,-40,-33,-30,39,34,-19,10,-26,33,-38,-28,-22]),(0x9a308,![17,36,40,-11,-1,-3,1,-12,-24,12,-27,12,-13]),(0x4782e91,![1,1,0,4,0,0,0,0,-1,1,-1,-1,1]),(49986,![6,8,-4,40,2,-1,-4,2,-6,11,-5,-7,7]),(0x1130e0,![12,17,28,8,-7,1,5,13,-37,4,-40,30,12]),(0x7dc04b,![3,-3,1,4,-2,0,1,-2,0,4,0,-1,-2])]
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
theorem conclusion : AffineWireTree.Solves t7117 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7117

namespace W113Vega13.C00.N7120
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7120.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x32c9900b4b5919501eeb80,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x75fa5bdfabf0bb9e34774,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b02053b05370a340a331e31052f0f2c012710190e1602102d17]⟩,⟨2,0x2f16b6d48fa55ec5fb3786,0x1002100111000,[.raw 2 0x1fdf57f 29 0x13b0205370a360f350534142c052b02210420041f021b04160e0e3219]⟩,⟨2,0x1019cb241bcb11a709a740,0x1001200111000,[.raw 2 0x1f7f57f 23 0x13b020f350f31052e012a142402210e1f020f040e3213]⟩,⟨2,0x237232867d803d7ef90626,0x1001020110001,[.raw 2 0x1f7f5fd 14 0x12d020133012f012e012c012b0a]⟩,⟨2,0x1ff7b23c0ffde7e815866,0x1001010120001,[.raw 2 0x1f777fd 12 0x12d02013501330131020308]⟩,⟨2,0x95ed1a6a518b66f54898,0x1001010210001,[.raw 2 0x1f77dfd 27 0x12d020f3b0a3705350a3414330a2c0a2b1e23081f021d0a011417]⟩,⟨2,0x14ed6234e9ab6f47e80fe0,0x100200111100,[.raw 2 0x37ff55f 31 0x12b02693b37370f342d331e31552e3c2c012a3224141f041d12160a0e641b]⟩,⟨2,0x35235ed913ec6a918f382e,0x1001100211000,[.raw 2 0x1f5fd7f 31 0x13b02193723353c31192b032a02c0230e21341f18190a10040f160e01be19]⟩,⟨2,0x20eeb69acce966ec39111c,0x110101021110,[.raw 2 0x35ddf57 12 0x13501330131020308012d02]⟩,⟨2,0xcfed479b7e3da5c39085e,0x110101020001,[.raw 2 0x35ddffd 21 0x131021e3a1e390535053301270a210c1a0a034111]⟩,⟨2,0xcc574dd39ec5b77845a2c,0x110101021001,[.raw 2 0x35ddf7d 29 0x1310203040f39053805370f3505340a33052e052b041a020f040e2317]⟩,⟨2,0xbd8af7b1fce5ec16e72d2,0x10210100100,[.raw 2 0x3df77df 10 0x137020136020c020106]⟩,⟨2,0xffac284d074ae21be7074,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f020134020b020106]⟩,⟨2,0x720687f85b82a0d40ed92,0x1101001210011,[.raw 2 0x177ddf5 10 0x134020b020106012f02]⟩,⟨2,0x274b713e9f6db8b940b75c,0x1001010120110,[.raw 2 0x1f777d7 29 0xf39053805370f3505340a33052e052b041a020f040e23170131020304]⟩,⟨2,0x19264645764413d9af8d4,0x1001010121100,[.raw 2 0x1f7775f 8 0x13a020131020104]⟩,⟨2,0x15288cddb76cf28027984e,0x1001002110001,[.raw 2 0x1f7f5fd 14 0x134020133012f012e012c012b0a]⟩,⟨2,0x4d8b5f8d5dbc06ab4bed6,0x1010210100100,[.raw 2 0x1df77df 10 0x137020c040136020104]⟩,⟨2,0x47e6606462f77b87e003c,0x1001001210001,[.raw 2 0x1f7ddfd 19 0x13402052f052c052b021e021d021a04100f0f]⟩,⟨2,0x10dba6f2c121f8a13dc654,0x1001010210011,[.raw 2 0x1f77df5 16 0x12e02220401340133012f012c012b0a]⟩,⟨2,0x8891421c5b76fa59c062c,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x12e02012f020b04]⟩,⟨2,0x4e377cefb903e69e22482,0x1010210100110,[.raw 2 0x1df77d7 33 0x733914385f37053446331431012a01b4240a211c16061508100a0e01b41b013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7120.length) := [(0xae91fcc3cda5854bc6f1c0,3,15),(0x30901f401df35da81e29e,3,40),(0x104916cfc9ff327b9e2058,3,41),(0x149131711aff50ec8f82c8,13,14),(0x4438308d46fe98b124820,13,22),(0x36928b94c101930f8cf0d4,14,14),(0x8ba7224c0cc5d31062a8,14,16),(0x7bc1bd582ca22696423126,14,44),(0x239cfc67ca621c0637dd4a,16,51),(0xabe32222c8a09496e3abd0,16,58),(0x288ca5492e3ca2966b45c6,17,43),(0xe9e0e28f5be4814d49f1a,18,46),(0x429ec4a3a25c28cfa20d92,18,58),(0xc80fb92c438ca20d22bd6,19,43),(0x3c7be569c0d05c4ee20822,19,51),(0x4e7bc133e5301b74de65ca,19,53),(0x9fc454733fc5b87f0ad48,19,58),(0x13aba7a17f1bbe817ca262,21,52),(0xcbba72e99a8296a8cb3d4,22,33),(0xfa13f174fa3921efb55a4,22,46),(0xb55d4ad33956c60b97684,22,49),(0x773cd7fae644776de3b8e0,22,51),(0x1d256c65e6cb3f28725d02,22,58),(0x2087a4d5e3abb6efe12dc0,23,52),(0x117bfd86413ed768318c4f4,24,35),(0x31d05306be764a0694b52a,25,46),(0x315d5815c19e265a159b40,25,53),(0x921b361a6a4058dd6dca16,26,45),(0x1d2cdac028b7e24748424,26,57),(0x1db030853843fd1a8db80c,27,35),(0x852d7ce595ad2c55133826,27,55),(0x22f670078c11cbf17a50f8,27,57),(0x15bd22aeb7b6c8e607bdb0,28,49),(0x2141fb45cf6ac23adc514c,28,51),(0xfcd18c84c1b14b8794b58,28,52),(0x128727e871a84024a2c1e4,29,29),(0x13f4ac357aeaf564c23264,29,32),(0x40f36df74f70a3eccde62,29,55),(0x1f7972d4eb1e44f690fdc,31,39),(0x443d24aee2005c6f723a0a,31,43),(0x1c079b5b67bce564f196bc,31,47),(0x344eaef3b89430c5ad4a04,32,52),(0x15afe71e7406363f1aae2c,32,59),(0x2bf7ee698fc55bfd824964,33,34),(0xba6e1ff9cca5cdc071500,33,35),(0xe0534918d49eb8f10bdc,33,43),(0x5369ad1fc006cfbfb308be,33,51),(0x140d22dfdf360ae6727470,35,38),(0x1305acbb9e60dd71938af2,35,42),(0x42685f8e2d8deed8d1368,36,38),(0x32e4a2871ee3447c81ba2,38,44),(0x291fbd128e7bfa79f6a27,38,52),(0x622583bf42c578fc4c283,38,59),(0x5a560082eb894f6f9ea67,39,46),(0x608f3d03bba2b78f21f57,39,51),(0x8e8ca43cfe25b810d4277,39,53),(0xea5539300ef276873e442,39,55),(0x1674b183a74eb04fb1f225,40,49),(0xe8ab755f11c3a17c017d1,40,59),(0x2902c5d90e32ae21355cd,41,52),(0x423efb99691a60325676,41,59),(0x15ca257ebed349b44c3cb3,42,43),(0x12ad5279816724cdce05bb,42,46),(0x48a2c562a27a0f55f3de4,42,51),(0x2bdf8a4cac00bb0492e5,42,53),(0x413ad25cc12194d8035241,45,58),(0xf85d1f57155f1114f7786f,47,55),(0x76fa719a9d6f4d4bfa230,52,56),(0x58a0be93fe03fb498d791b,54,57)]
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
theorem conclusion : AffineWireTree.Solves t7120 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7120

namespace W113Vega13.C00.N7121
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7121.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x11c890d391feaabc8,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13202013b020304]⟩,⟨2,0x2f1ebacabfcd8e48,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013b02]⟩,⟨2,0xd6bf81d5de26b54a,0x110101020001,[.raw 2 0x35ddffd 21 0x131021e3a1e390535053301270a210c1a0a034111]⟩,⟨2,0x48b110404a988ef2,0x1001010120001,[.raw 2 0x1f777fd 12 0x12d02013501330131020308]⟩,⟨2,0x3b4514bcb6bcaa16,0x110101021110,[.raw 2 0x35ddf57 12 0x13501330131020308012d02]⟩,⟨2,0x2e58441f77d6db06,0x1002100111100,[.raw 2 0x1fdf55f 8 0x138020304012c02]⟩,⟨2,0x18ce9bfe65af6dde,0x1001100111200,[.raw 2 0x1f5f57f 8 0x138020304013b02]⟩,⟨2,0x5daa3e4d1251bd52,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x28689d1fbe032e9c,0x1101201011011,[.raw 2 0x177dd75 10 0x136020c020106013702]⟩,⟨2,0x70cc42f350d9364,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f020134020b020106]⟩,⟨2,0x2d3a224668218424,0x10210100100,[.raw 2 0x3df77df 10 0x137020136020c020106]⟩,⟨2,0x473b258ffb10710c,0x1001010121100,[.raw 2 0x1f7775f 8 0x13a020131020104]⟩,⟨2,0x14b58e52ba6905de,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0x247eecc669e8bcd4,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b0205390a3405331931052f0a2c01270a240a190c162315]⟩,⟨2,0x40834a74dd6da3aa,0x110012001111,[.raw 2 0x35f7f55 8 0x13b020304013202]⟩,⟨2,0x45dbc8ee5aef9f02,0x1101001210011,[.raw 2 0x177ddf5 10 0x134020b020106012f02]⟩,⟨2,0x3dcc387d044a5c5c,0x1010210100110,[.raw 2 0x1df77d7 33 0x53b783919385f374b331931012a01be2408211e1608150810080e01be1b013602]⟩,⟨2,0xae912d3e23a1ca,0x110010201111,[.raw 2 0x35f7f55 10 0x13b0222020306013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7121.length) := [(0x17c97a2a3271289a0,1,43),(0x3c18b655c0d5d556,1,46),(0x64e83f8ddc76353a,3,40),(0x8e9e4e04a8643014c,3,45),(0x3131c903a74a2e740,3,56),(0x3144924310fc05ec,14,14),(0x171057abcc4766f6,16,51),(0x7fd5cfd73d147d98,16,52),(0x1c5287320cbb839e2,16,57),(0xdfc0515fd53865c2,18,52),(0xcfb89299357ef6b4,18,57),(0x7e0d17370101f844,19,43),(0xbe923e438f379d00,19,51),(0x18ac0e11e75050318,19,52),(0x252f156648a843178,19,57),(0xfd7d6909c7ac4170,20,43),(0x14db581fbce5a9e70,20,51),(0x796e5b791aafe08e,20,52),(0xa5672645b38667b8,20,57),(0x13192b27b72a5e280,22,51),(0x3c69c4567be147a4,22,58),(0xc85f943533654a8,23,57),(0x2397c0e921fa1cc2e,26,43),(0x3a549afac02a0514,29,36),(0xee216d47900d6eca,29,44),(0x42391839b5ae9ba6,29,49),(0x1494629394555f9f0,29,51),(0x19037f9a3ae6499ba,29,52),(0x9c72054dde6aae92,31,43),(0x180e70fd050013c10,31,53),(0x508323f268b77f08,32,34),(0xf9bd5c6332826e2e,32,51),(0x1d07fd5e800242efc,32,54),(0x30c868441c1bb540,32,57),(0x54d8d280e511520,33,39),(0xd8d041af552cc14,33,44),(0x7dbee06fae90ab24,33,51),(0x13bdcce613b273056,33,54),(0xf02c3f21ede1ebc56,34,49),(0x6b516589b0ca6fd02,35,54),(0xa0b0d2835d4421aa4,35,56),(0x60370f0369eaa701e,36,43),(0x252b97f6a7e6ad738,36,50),(0x36b16152cb0981b62,36,53),(0x418891e4d2c15616,39,43),(0x34be69f664355e0,39,47),(0x26200c4c3285860a,39,49),(0x1ae0c6db952d6f03,39,52),(0xea0d10d6c8d760e,39,53),(0xfa8aa07081e14ac,39,55),(0x152f0f2f1f5c438,42,53),(0x2ca3b199898bd1797,43,43),(0x1600e6f65ed2101c9,43,51),(0x294f9cc5baeb59557,43,56),(0x4b4612e3818a9890c,44,53),(0x53c13a3b006e627ca,45,58),(0x17f005fa5674563b0,46,59),(0xb9270e5c93036be9,47,49),(0x34104479080f3c767,47,50),(0x500c899a225c79703,47,55),(0x1404bd91d6555d118,47,57),(0x214e85d5a81cd299e,48,49),(0x11e5e8dfc47984361,48,55),(0x1d74cc3ed1a103745,48,57),(0x706a05615c8fb5491,49,49),(0x461414673490c11c,50,52),(0xf8bf5ae12bfb67f4,51,51),(0xdebcc2e6c43e39f6,51,56),(0x4a2c0341bac03d96,52,54),(0x46a43597816ccf0df,52,56),(0x494c2db76cbc43ac3,52,57),(0x14d703f4a2f79be4b,54,59),(0xbce66c8368f810e6,55,57),(0x3101b49881149a591,56,57)]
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
theorem conclusion : AffineWireTree.Solves t7121 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7121

namespace W113Vega13.C00.N7122
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7122
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7122.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x30ae22e27009b643593b64,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0x486f2fcf9bef01fd6e8ff2,0x1002100111100,[.raw 2 0x1fdf55f 8 0x138020304012c02]⟩,⟨2,0x103c4bf79472ea6ece98b3e,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020133012d012c06]⟩,⟨2,0x31d644a0ad30c2b82f03e6,0x100100211100,[.raw 2 0x37dfd5f 36 0x12b02048d3a64397d34643001e12f0c280d27282001d21901d21601a01501820d08fe19]⟩,⟨2,0x989366080d651a75c444a,0x1101201010011,[.raw 2 0x177ddf5 31 0xf3a05390a380f360a330a2e052d052b021a02130210020e020d191b012f02]⟩,⟨2,0x6b78da1c4358f39853787c,0x1000120110100,[.raw 2 0x1fdf5df 16 0x1370133012e012d012b0a012c020304]⟩,⟨2,0xd129ebc9f027988923b474,0x100200111100,[.raw 2 0x37ff55f 25 0x12b020f3a05360533053105300a2f0f2e0a2d0614040e1415]⟩,⟨2,0x664ef6a439156020a34cb4,0x1001200110100,[.raw 2 0x1f7f5df 10 0x13802013a0207020306]⟩,⟨2,0x5df47f1895b62b37895ab0,0x1211011000011,[.raw 2 0x1d75ff5 10 0x133012d012c06012b02]⟩,⟨2,0x4a92bd651b62e8d0621808,0x112011000011,[.raw 2 0x35f5ff5 8 0x12c020138020304]⟩,⟨2,0x122c97dfe4a3ee76a8cb042,0x110101020001,[.raw 2 0x35ddffd 21 0x131020a39053505330220041a0218020e14031411]⟩,⟨2,0xf499aa4da342b45201888,0x110101021001,[.raw 2 0x35ddf7d 29 0x1310203040f39053805370f3505340a33052e052b041a020f040e2317]⟩,⟨2,0x3bf23675e8db82e9236e04,0x101201010011,[.raw 2 0x377ddf5 35 0x193a0a39053819360a3505330a2e0a2b021d021b021a0213020e281b0133012f012d06]⟩,⟨2,0x2dfa137cfa155bf342baa0,0x10210100100,[.raw 2 0x3df77df 25 0x13702053a05390f360f33052e052d021d041a021202101415]⟩,⟨2,0x46d77e192038e7ffe49cba,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x12e02012f020b04]⟩,⟨2,0x616c07eabd2fa8bc7dca0a,0x110101020110,[.raw 2 0x35ddfd7 12 0x1350133013106012d020304]⟩,⟨2,0x3c8212a1d69852edd9c3cc,0x110101021110,[.raw 2 0x35ddf57 12 0x13501330131020308012d02]⟩,⟨2,0xeeef817aec22b30c2354c,0x110101000021,[.raw 2 0x35ddffd 21 0x13a020a39053505330220041a0218020e14031411]⟩,⟨2,0x1db0f29986683268d54e02,0x1001010120110,[.raw 2 0x1f777d7 29 0xf39053805370f3505340a33052e052b041a020f040e23170131020304]⟩,⟨2,0xe309a061dc6b37a8c5f19a,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d02013a0203020206]⟩,⟨2,0x44bcc89f31f04a2a4be7a4,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d020304013a020204]⟩,⟨2,0x998dddd46ac949b72d0c62,0x110101001021,[.raw 2 0x35ddf7d 29 0x13a0203040f39053805370f3505340a33052e052b041a020f040e2317]⟩,⟨2,0x78846d72164f0bc19bc8,0x1010210100110,[.raw 2 0x1df77d7 27 0x53a053905380f370a33052e052d02210219021604101417013602]⟩,⟨2,0x6f595e859ec32cff1b810,0x1001100211100,[.raw 2 0x1f5fd5f 12 0x138020304013a0223020706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7122.length) := [(0x1e30a4acc1a5008f0c7bd02,3,38),(0x94414fe572481a4c01cdbe,3,40),(0x1eab581c45d58320c6af3c,3,41),(0x4bcfdebc330124672c3e88,13,13),(0x11a8041b67e4ed10289178,13,40),(0x130e69fc782f25754bb3050,14,14),(0x199d089ce4d0a3254b929a,14,39),(0x41ed5bb87485822ab90a98,14,54),(0x13bc1453b87f46498210f0,15,15),(0x1360ab7fb8c3c0421984832,16,51),(0x90cc0c8b806f83e87d9758,17,24),(0x22e89d03c2d3596f92348e4,17,51),(0x1176ebf8b7cad31fc50544,17,56),(0x124b1dfd8946f94af66475c,18,53),(0xa8aa477b5d8fa3d5db156a,20,52),(0x12950277562e17ccdfc8c80,21,52),(0x40585879a2684d215ae18a,21,56),(0x11d620d86d1c4a55a55107c,22,31),(0x15f4799a1c13173028604c,22,33),(0xa35dd211cf778af3c04b1c,22,46),(0x12e952a7156a8f65f1955ae,22,51),(0xce4c6cad930cbb07a53678,23,57),(0x1749936b0ae0b44ac2b458,24,24),(0x19ee9ce6be991f20ff28c6,24,39),(0x177d4098b499a565e7f5dda,24,52),(0x82f992bbcc011065c1c60a,25,43),(0x183b806161ef1b978623252,25,52),(0x99d56d14e5cc12e10578fe,25,53),(0x3132d55c287399b450db52c,26,43),(0x2b23136b66a3158467660bc,26,52),(0x52f82e70125863ea555ee0,28,32),(0x24bd3a0dbde2f4155c5426,28,47),(0xab9b1ad7e560f1e6705780,28,52),(0x1a57b804f41e9bd73188a0,29,29),(0x16ac5e3dd53f944f068dcea,29,46),(0x1d3021aab6a28e155cb672,29,48),(0x3dde862b868437d6dc5dc,29,49),(0x7b269068750d9faae0171e,29,51),(0x120ae1581d1d3dada0478d0,29,52),(0x1e85a40a0900229ed5bd5be,29,58),(0x4a26f168356b0d57ae6224,30,43),(0x15722955242fdbceb325a0,32,32),(0x16183b9b5c2c6eeb69109ae,32,50),(0x11bd9a5af35bda01cd02a0,33,39),(0x1104dbfaf7903754899bada,33,57),(0x6cef0b547ca093b65768914,33,58),(0x1dd6ebf5909b750503d4c4,38,43),(0x6c0a69a3d025ca63074b60,38,45),(0x4c11fc6660b3295b021e3b,38,49),(0x16c0153a71f5d9acf281e5,38,51),(0x3c3599ff7012c803132af,38,52),(0x4d72b1dd93c39777ec1fc5,38,56),(0x11d6c64e231391c56d0ccae,38,58),(0x473414da883ead9727ff94,39,46),(0x365efdfec8991df64856fe,39,47),(0x12fb5a20d29b9ea0bee6c9,39,51),(0x7a919c2a378fabe0d797c4,39,53),(0x1552025986818b74b508b8,39,54),(0x2872a91bd5b557c3a6ff49,39,55),(0x22c89194a40492529574de,40,47),(0x7954b098861cd89ba6e77,40,57),(0x2d7e423e1c6b9d04f7095e,41,52),(0x3038118f487e8ca4a4a249,41,57),(0x657746945d9921eb05e59,42,47),(0x6455b8b50c3bba60fc24e,42,51),(0x5d706ce2eda87a56f775e,42,55),(0x2107f18793482dd4d0891c,48,56),(0x4cf770de6ed5ae84827171d,55,55)]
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
theorem conclusion : AffineWireTree.Solves t7122 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7122

namespace W113Vega13.C00.N7123
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7123
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7123.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x39572,0x110101020001,[.raw 2 0x35ddffd 12 0x1310201350133012d020308]⟩,⟨2,3564,0x1001010121110,[.raw 2 0x1f77757 12 0x1350133012d020308013102]⟩,⟨2,0x1b37a,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020133012d012c06]⟩,⟨2,21659,0x100100211100,[.raw 2 0x37dfd5f 32 0x12b0201c838323701e1341933192e082902270a1d0a191e163c153c1403a919]⟩,⟨2,0x1af09,0x1000120111100,[.raw 2 0x1fdf55f 14 0x133012f012e012d012b0a012c02]⟩,⟨2,53262,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,86745,0x1101201011011,[.raw 2 0x177dd75 12 0x1360133012d020108013702]⟩,⟨2,97043,0x110101021110,[.raw 2 0x35ddf57 12 0x13501330131020308012d02]⟩,⟨2,13771,0x101201011001,[.raw 2 0x377dd7d 12 0x1360201370133012d020108]⟩,⟨2,11127,0x110012001111,[.raw 2 0x35f7f55 8 0x138020204013202]⟩,⟨2,0x1efb8,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,10692,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f020134020b020106]⟩,⟨2,0x1a293,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x132020138020204]⟩,⟨2,11387,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7123.length) := [(17480,0,0),(33380,0,1),(34413,0,2),(34559,0,3),(33706,0,4),(34375,0,5),(34231,0,6),(34133,0,7),(34641,0,8),(34842,0,9),(35339,0,10),(34501,0,11),(34078,0,12),(17955,1,1),(34043,1,2),(34159,1,3),(35482,1,4),(34407,1,5),(34515,1,6),(34921,1,7),(34167,1,8),(33670,1,9),(33071,1,10),(34221,1,11),(35122,1,12),(0x2f31e8,1,52),(0x22180,1,53),(16874,2,2),(34536,2,3),(34669,2,4),(34278,2,5),(33974,2,6),(34522,2,7),(34855,2,8),(34062,2,9),(34980,2,10),(34282,2,11),(34783,2,12),(17226,3,3),(34153,3,4),(34384,3,5),(34414,3,6),(34222,3,7),(34413,3,8),(34510,3,9),(34602,3,10),(34448,3,11),(34259,3,12),(0x3791c,3,14),(0x84967c,3,36),(0x23b6f,3,39),(0x201524,3,45),(0xadba2,3,54),(17339,4,4),(34555,4,5),(34735,4,6),(34657,4,7),(33922,4,8),(34271,4,9),(33197,4,10),(34421,4,11),(34588,4,12),(17187,5,5),(34304,5,6),(34454,5,7),(34453,5,8),(34254,5,9),(34356,5,10),(34304,5,11),(34489,5,12),(17128,6,6),(34572,6,7),(34575,6,8),(34150,6,9),(34478,6,10),(34322,6,11),(34705,6,12),(17230,7,7),(34132,7,8),(34291,7,9),(33758,7,10),(34364,7,11),(34437,7,12),(17107,8,8),(34734,8,9),(34483,8,10),(34491,8,11),(33947,8,12),(17247,9,9),(35186,9,10),(34362,9,11),(34386,9,12),(17757,10,10),(34610,10,11),(33463,10,12),(0x40745a,10,54),(17207,11,11),(34375,11,12),(17152,12,12),(0x672ea,12,51),(0x46abec,12,52),(91283,13,54),(0x5f71b,14,51),(0x6ccef,14,56),(73914,15,51),(0x3456c,16,43),(0x2b664,16,52),(0x83926,18,43),(62217,19,52),(0x3549b,19,53),(0x52fb7,20,43),(0x6e783,20,51),(0x1fcb4,22,51),(53925,22,56),(0x3546a,24,43),(99507,24,50),(0x30aac,24,56),(55996,28,43),(13979,29,29),(0xfc1da,29,51),(0x623aa,29,52),(0x7e0ca,29,55),(0x5dc6b,29,56),(0x3711e,31,43),(0x7c9f1,32,36),(2751,33,39),(0x29fe5,33,43),(0x24678,33,56),(0xcb40b,34,46),(0xa8753,34,49),(0x161db5,34,51),(0xadcc3,34,52),(0x1705bb,34,53),(0x12572c,35,55),(21183,36,38),(0xdaf78,36,43),(0xe0c05,36,53),(15414,39,43),(58378,39,46),(14397,39,47),(6425,39,52),(6367,39,53),(16411,42,51),(23219,42,53),(0x8ab67,43,51),(24176,43,54),(0x74495,45,52),(0x1a102,46,50),(0x39ef8,47,50),(48504,48,54),(0x3cf53,49,49),(0xa3ff9,49,50),(0x20e0c,49,51),(0x26fd5,49,54),(0xc9600,49,56),(81449,50,50),(0x6ba00,50,52),(0xc47bf,50,55),(0x5d54f,51,51),(0xf43aa,51,55),(0x1393e1,52,54),(60417,52,56),(0x157c2c,53,54),(0x14eae7,55,55),(0x2aca8,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1180,![3,11,40,-6,-23,8,22,-12,-24,21,-26,7,-27]),(1018,![26,-40,4,7,-26,-2,-5,-13,9,16,38,4,-16]),(37659,![3,0,1,1,2,-4,-2,1,-2,2,-1,3,2])]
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
theorem conclusion : AffineWireTree.Solves t7123 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7123

namespace W113Vega13.C00.N7126
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7126.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x1753f0044430280e7d56896d8,0x1001020110001,[.raw 2 0x1f7f5fd 14 0x12d020133012f012e012c012b0a]⟩,⟨2,0x3bb9f7758cc47b11ceb171c8,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b020538053605341931052c0127021f0a190a161e13]⟩,⟨2,0xe15dd3a1e402d8011178c6ee,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020133012d012c06]⟩,⟨2,0x2d4b60c23526f569efffbc48,0x1000120111100,[.raw 2 0x1fdf55f 14 0x133012f012e012d012b0a012c02]⟩,⟨2,0xa1043c31c1e9999a00544d70,0x1002100111000,[.raw 2 0x1fdf57f 23 0x138020537053505340a2f0a2c052b0221021b060e1413]⟩,⟨2,0x41ae46fb60498c33b8b8cbfe,0x100200111100,[.raw 2 0x37ff55f 23 0x12b0214380a3605340531052e052c061f021b020e0a13]⟩,⟨2,0xad5ea5911c2a8baaf1d02026,0x1001200111000,[.raw 2 0x1f7f57f 25 0x138020a3605350f310f2e0a2b012a02210e1f041b020f3215]⟩,⟨2,0x130fad43658752f1a4395e476,0x1001100211000,[.raw 2 0x1f5fd7f 32 0x138024b36019b3501e6314b2b0e2a098823202101d81f3e19200f2e0e05b717]⟩,⟨2,0x245be9e2f4d4748b67de1c32,0x1001010120001,[.raw 2 0x1f777fd 14 0x12d020137013501330131012f0a]⟩,⟨2,0x66f7abd7b48082ee659feffa,0x1001010210001,[.raw 2 0x1f77dfd 16 0x12d0201340133012f012c012b02010c]⟩,⟨2,0x601310dd377493d1ef982e22,0x120101010001,[.raw 2 0x37dddfd 27 0x131022d382d37283623351e33322f232c012602201816060e6917]⟩,⟨2,0x7d954b36eaee78f9735fc720,0x120101011001,[.raw 2 0x37ddd7d 46 0x1370131012f0609c9380def3606873501e13403c22f01e12c01e12b022a14270d2602b61d02ca1604c40e16891b]⟩,⟨2,0x6e8b5235600be08495824384,0x10110201100,[.raw 2 0x3dd7f5f 25 0x12f021937053605350a340a2b502302211a13060e060d5f15]⟩,⟨2,0x3e525199bd519dfaa67a5fb6,0x110101020110,[.raw 2 0x35ddfd7 14 0x13501330131060137012f012d06]⟩,⟨2,0x2c9b3353a57627447f1c3acc,0x110101021110,[.raw 2 0x35ddf57 14 0x137013501330131012f0a012d02]⟩,⟨2,0x16bcc399c415b61a86481d52,0x20110101100,[.raw 2 0x3fd775f 27 0x12f020f381937143605340f31052b0420081d0416080e060d2d17]⟩,⟨2,0x3e7dfc571e3ea5896c0b3364,0x110011020111,[.raw 2 0x35f5fd5 29 0x537053605350a310a2f0a2e0a2b0a230221021f040e020d0f19013802]⟩,⟨2,0x7998d4ad4fba49cce814835c,0x110211000111,[.raw 2 0x35f5fd5 25 0xa3605350f310f2e0a2b012a02210e1f041b020f3215013802]⟩,⟨2,0x47546b50eec2da0ceb10b54,0x112011000111,[.raw 2 0x35f5fd5 23 0x537053505340a2f0a2c052b0221021b060e1413013802]⟩,⟨2,0x192f834cb4798f836b429cfc,0x1101001210011,[.raw 2 0x177ddf5 25 0x1937053605350a340a2b502302211a13060e060d5f15012f02]⟩,⟨2,0x331cb715480540fbfd76e104,0x1001010120110,[.raw 2 0x1f777d7 35 0x19374136323505340f2e142b061d021a161806130211080e040d6e1b01370131012f06]⟩,⟨2,0xacb5a959255de77d36ac1786,0x1001010120010,[.raw 2 0x1f777f7 29 0x1380136012e012c012b0a0a3705340a310f2f052b04210218040e0f11]⟩,⟨2,0x1691d0c6c08d299ffccc00f8,0x1001002110001,[.raw 2 0x1f7f5fd 14 0x134020133012f012e012c012b0a]⟩,⟨2,0x36f56a6423c4151f97e42fa6,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0x3a80db9a1de07d5e959f178,0x1101001021011,[.raw 2 0x177df75 25 0x137025036693501b931692f01290a212a180a150a0f01d213]⟩,⟨2,0xcef062730fdc1c5673725ac6,0x1021010100110,[.raw 2 0x1f777d7 46 0x9c9380def3606873501e13403c22f01e12c01e12b022a14270d2602b61d02ca1604c40e16891b01370131012f06]⟩,⟨2,0xad979cb9fb8491476c5a09e,0x1001001210001,[.raw 2 0x1f7ddfd 19 0x13402052f052c052b021e021d021a04100f0f]⟩,⟨2,0x109cdcc0355aaf4f6bd1afda,0x1011010200011,[.raw 2 0x1d77ff5 14 0x1380136012c020008012b020604]⟩,⟨2,0x397cd3af91cd78336ef398c0,0x1011211000011,[.raw 2 0x1d75ff5 23 0x14380a3605340531052e052c061f021b020e0a13012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7126.length) := [(0x14d4aba95387ae9c425920f8,3,40),(0x1b53ed956f1119ef63d10450,13,14),(0x156c24a5031ea323c7b9fe5e2,13,55),(0x17b79cfdd94fa4d5d322a2ab4,14,14),(0x1deedf7373910398ca5dcf1c,14,16),(0x348e7bf8f1fdd31f6efda308,14,22),(0x1878a5076a13b1ca8653537c,14,40),(0x3e90faf7dd8df8c62422e050,14,54),(0x1a746a0a115cf99bc2687bd50,14,55),(0x7a7cd11070e53cf34ccea10c,15,22),(0x11d3443793ab66b3e4f4cd8,15,31),(0x160e13645de6fd4bf5b535bfe,15,43),(0x1ca9e9989d95ad1339fbaeabc,15,55),(0x58dbaf8a89f1aaeab3254580,16,31),(0x193cf929461a2f9912ad69cf6,17,52),(0x88952213fea7724f5abbf538,18,55),(0xc89afab72285aea9a5f1d086,19,53),(0x2159c2980edbde7e9f91c9330,19,55),(0x2739e8c49a442600b19154dc,22,24),(0x1efcb780543c23ab082bb5aaa,22,46),(0xebbf749adb351e6e06dbc3e8,22,51),(0x298f218f6f7a61372cc047080,22,54),(0x1a90f22aadfa41d690d71fdec,24,34),(0x290f45b9ef564cfa29c8060ac,24,35),(0x93d4d104459a37905d49e772,25,53),(0x132254e86dfbcd9ddc7603f58,26,45),(0x1a1a1521765df52dfffb17216,26,54),(0x2159c2980edbde7e9f91c9330,26,55),(0x25404c32257d352f7bdc850d2,27,44),(0x25404c32257d352f7bdc850d2,27,54),(0x117cb12e388b1499cce2e0c20,28,49),(0x4c773a4e2c8469508734790,29,32),(0x103fa6532361d1874628491e8,29,52),(0xac4a4c16c73ee6057c756d78,31,31),(0x10046af5e0dda9996896d666c,31,54),(0x50187212066e0d131fca0dc,32,42),(0xff162df8b0582eacf79527bc,32,51),(0x144ad25836054ef988bf3a96c,33,43),(0x342bd0ab643a7b1264868dea8,33,49),(0x13274071a2f92e6b40e20a1f0,33,54),(0x1180cd852c9179dcdcf721390,34,38),(0x3fd13e50c3f19c211441f312,35,38),(0x6b167b959373652440a3bea8,36,38),(0x1dcf4779db5d82349b14201a,38,43),(0x20b429df3da0969b17c5661f,38,44),(0x2562e064270b14b38934b322,38,49),(0x5162e70d17df7aa7c806d92c,38,52),(0x4e04315b4f0cf2fae6f534cb,38,56),(0x1b0ee509fdf885af457be4f,39,39),(0x29c26f71f1dfc5411fce6741,39,47),(0x7cfd036544284c877b10e6dd,39,51),(0x2647f89f265351a0527c88a5,39,52),(0x5f0ab4680a304ab13fe9d576,39,53),(0x3fe9edb80034a04338fcc068,40,46),(0x4e90be52a1bcccb2e8187822,40,47),(0x5e214d3fdd170c9399fad9f,40,49),(0x239b4978f157b1c25ea48002,40,54),(0x40da1974ebeaa9736cffc491,41,46),(0x1575e1f59a62d0a652b7d7c4,41,52),(0x344aaa386a9139fefe8d817f,42,43),(0x232925c745b9741bb9a1ad98,42,47),(0x5f155694431498089cdd2667,42,53),(0x1ded9ce052d50dca5df7eb18,42,54)]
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
theorem conclusion : AffineWireTree.Solves t7126 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7126

namespace W113Vega13.C00.N7127
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7127
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7127.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x3f7f75272a715ab802f18,0x1000120111100,[.raw 2 0x1fdf55f 14 0x133012f012e012d012b0a012c02]⟩,⟨2,0x1ee3805b1ea2834b7f80,0x1200100111100,[.raw 2 0x1fdf55f 10 0x133012d012b06012c02]⟩,⟨2,0x244769ecfa424ff70cc70,0x120101010001,[.raw 2 0x37dddfd 12 0x1310201370136012f020908]⟩,⟨2,0x19d19ec75f65d4f78c458,0x120101011001,[.raw 2 0x37ddd7d 12 0x1370131012f060136020904]⟩,⟨2,0x22d932c518b9450fc6f98,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013802]⟩,⟨2,0x823f536b294a2ba1ec0,0x111021000011,[.raw 2 0x357dff5 14 0x12c020133012f012e012d012b0a]⟩,⟨2,0x1a544e6624f1e14fdb230,0x1121001010011,[.raw 2 0x177ddf5 12 0x13701360131020908012f02]⟩,⟨2,0xc894ce2788fe42a075e8,0x20110101100,[.raw 2 0x3fd775f 12 0x12f02013701360131020908]⟩,⟨2,0xa5d9b20f4591783e1f40,0x1021010101110,[.raw 2 0x1f77757 12 0x1370136012f020908013102]⟩,⟨2,0xa098d174c1f60d26af8,0x1001010121001,[.raw 2 0x1f7777d 14 0x137012f012d0601350133013106]⟩,⟨2,0x56ce925bfd3c7d4781d8,0x110101020110,[.raw 2 0x35ddfd7 14 0x13501330131060137012f012d06]⟩,⟨2,0xb1d2aa9fb18b4dda9388,0x110101021110,[.raw 2 0x35ddf57 14 0x137013501330131012f0a012d02]⟩,⟨2,0xe99af7bf0fd383f8f178,0x110012000111,[.raw 2 0x35f7fd5 6 0x13802013002]⟩,⟨2,0xc5654e5316a344822a38,0x110012001111,[.raw 2 0x35f7f55 10 0x1380137012f06013202]⟩,⟨2,0x58d8de190e6bf3e32e8,0x1211011000011,[.raw 2 0x1d75ff5 10 0x133012d012c06012b02]⟩,⟨2,0x202d0ce88ae07f6a5de8,0x1010010201110,[.raw 2 0x1df7f57 33 0x1370136012f06193405320a2f052d192c232b0a24041d061b0217041304122d19]⟩,⟨2,0x42fd7f63d66f5ab3c490,0x110110201110,[.raw 2 0x35d7f57 19 0x52f052c052b021e021d021a04100f0f013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7127.length) := [(0xd181e81cc2f7b681bd38,0,49),(0x4164031bc260bfd882cd8,1,51),(0x12f2df073022f3e7f9fe10,3,16),(0x587414f816298c028cb20,3,49),(0x6b0be74e56a61ef658e8,13,55),(0x3df9d58db1e69d3fe988,14,44),(0x1034f1abf07a1f7dc9ce0,14,54),(0x10e2d553ef32bf1260058,14,55),(0xb2a973d7a3328ddf2b80,15,55),(0x6d626d6117740a0eafbee,16,43),(0x3b0717703332a23815dd8,16,52),(0x2b7d3b38b71133e3d8c60,16,55),(0x4b392369345b09e38cba8,18,43),(0xfce82f2fe4e6597f31950,18,47),(0x508f805a35d4f57007618,18,48),(0x89f14b4b2ee3a48e78300,18,52),(0x311cd78f041adbec60270,18,53),(0x1124a7d18e317e88edc3d8,18,54),(0xfbe9f74fdfb0ad1fd3cb8,18,55),(0x2f758278cf9c75eb4230,22,39),(0x3f78365afe1e0994e2470,22,44),(0x36797b61c8fff3e384c60,22,51),(0x1f6b8a74c4cef961b60a8,22,54),(0x3b8bf51ed7675d3e207be,23,43),(0x7bbe0c0ea9e7b0e2f470,24,25),(0x8e6796b61ed0eaecefd0,24,29),(0xa8096e74429df73045cd0,24,36),(0xac4c57e21d0496494bf30,24,43),(0x6c612c8713b29af604258,24,47),(0x98bd250ba72576f92f80,24,48),(0x2704ba78425368dd85a40,24,49),(0x89ec9b6c372716455ce80,24,52),(0x14e383c46f3ed657e1a70,24,54),(0xe110983f8a22102c8a7e8,24,55),(0x4721b1026c636ce16dda0,27,44),(0x3d356aa256f858c3ad080,27,54),(0x17c819db0bf98c0e6e0e0,29,31),(0x3dc056c43f19a94fc520,29,39),(0xc7345ffcf116466c9a250,29,43),(0x56437b42b38451965b690,29,50),(0x32971daa45fdcdf7983d8,29,51),(0x94eda3441eb5b155f4a98,29,52),(0x1f5297dae037e1f79e770,29,55),(0x2beccfec680a38ee169b8,31,43),(0x51fc34620ee92e01d7bc0,31,44),(0x3d6c6c255d23356526d30,31,49),(0x20f9b92e640827d22680,31,51),(0xf1f57a9833bc4f5257990,32,36),(0x19a05e3d4136a6c0cbd20,33,36),(0x4c4c46faacb0bfe857730,33,43),(0x47299a3d09a89afa8cca,36,43),(0xf3a060db04051245d1f48,36,46),(0x17a75ebc09f25b0e547380,36,47),(0x19a9e338ce15f3ffe13fa0,36,49),(0x266409efbb0fd98cd249e8,36,53),(0x35c2ee13314c51e5d5d0,39,51),(0x4bc4c42a8d078139f41d,40,43),(0x3556fc23b729aef1b1bc,40,47),(0x6854672a4dbef4da9828,42,43),(0x76fab695b9dba53256b23,43,49),(0x10bf7cf15db02cdb36c370,44,52),(0x3144e4350330e5e38ce24,44,53),(0x7f319e2f5502d9dfd5c70,45,52),(0x1075dfdbda46e33b2cfc28,45,55),(0xdacba628d10570d8db70,47,47),(0xce5f2c67337d89df2a360,49,49),(0x1bf92772c5ccd455d5258,49,52),(0x2d1232c24f9d1eb729f828,49,55),(0x65148783df3ccbb382d00,51,51),(0x859ded540a36e5e7a5f50,51,53),(0x127231411383529b91f9e4,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x11e39f8483df6b5e32d20,![2,-1,-2,1,4,-1,-3,1,1,-3,2,-2,2]),(0x62609a11db0c015f0d0,![11,12,40,0,-19,-4,-5,8,-28,4,-4,22,-15]),(0x5b4c6758fe8d2292d40,![14,-25,-16,0,6,-6,13,9,-1,15,6,10,-40])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t7127 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7127

namespace W113Vega13.C00.N7132
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7132
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7132.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1a518,0x1001102110000,[.raw 2 0x1f5f5ff 16 0x13202013b0136012e012c012b04030c]⟩,⟨2,45527,0x10110200100,[.raw 2 0x3dd7fdf 12 0x137020134020b0203020108]⟩,⟨2,63613,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f020134020b020106]⟩,⟨2,13733,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1bbdc,0x1000120110100,[.raw 2 0x1fdf5df 14 0x13a012f012e020c08012c020304]⟩,⟨2,0x19749,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x262ea,0x120101010001,[.raw 2 0x37dddfd 10 0x1310201360209020306]⟩,⟨2,19826,0x120101011001,[.raw 2 0x37ddd7d 10 0x1310203040136020904]⟩,⟨2,49273,0x110101020001,[.raw 2 0x35ddffd 10 0x131020135020c020306]⟩,⟨2,20131,0x10120100100,[.raw 2 0x3ddf7df 10 0x13702012e020b020306]⟩,⟨2,13840,0x100100111200,[.raw 2 0x37df57f 14 0x12b02013b0136012e020902030a]⟩,⟨2,10144,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,39117,0x110101021110,[.raw 2 0x35ddf57 12 0x13501330131020308012d02]⟩,⟨2,9563,0x1001010120110,[.raw 2 0x1f777d7 10 0x135020c040131020304]⟩,⟨2,39307,0x1021010100110,[.raw 2 0x1f777d7 10 0x1360209040131020304]⟩,⟨2,11748,0x1001010121110,[.raw 2 0x1f77757 10 0x135020c020306013102]⟩,⟨2,11227,0x1010010201111,[.raw 2 0x1df7f55 14 0x1360203020006013a0130012c06]⟩,⟨2,55175,0x110012000111,[.raw 2 0x35f7fd5 16 0x13b0136012e012c012b02030c013002]⟩,⟨2,52400,0x110012001111,[.raw 2 0x35f7f55 16 0x13b0136012e012c012b04030c013202]⟩,⟨2,27621,0x1010010200110,[.raw 2 0x1df7fd7 25 0x13602053905350534052f0a2c0a2b021d021706120a031415]⟩,⟨2,35669,0x110210000111,[.raw 2 0x35f7fd5 6 0x13802013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7132.length) := [(9195,0,0),(18734,0,1),(19161,0,2),(18734,0,3),(17740,0,4),(19027,0,5),(18647,0,6),(18895,0,7),(18513,0,8),(19436,0,9),(18626,0,10),(18892,0,11),(17943,0,12),(9348,1,1),(18642,1,2),(18641,1,3),(18783,1,4),(18596,1,5),(18641,1,6),(18732,1,7),(18692,1,8),(18541,1,9),(18742,1,10),(18624,1,11),(18754,1,12),(0x1cee7,1,24),(9468,2,2),(18675,2,3),(18723,2,4),(18192,2,5),(18396,2,6),(19216,2,7),(18664,2,8),(18249,2,9),(18851,2,10),(18689,2,11),(18064,2,12),(9333,3,3),(18760,3,4),(18691,3,5),(18669,3,6),(18663,3,7),(18671,3,8),(18654,3,9),(18626,3,10),(18670,3,11),(18673,3,12),(0xab54a,3,37),(10140,3,40),(0x59e41,3,45),(0x10ba1b,3,49),(0x3f10f2,3,56),(8933,4,4),(19639,4,5),(18997,4,6),(18107,4,7),(18572,4,8),(19813,4,9),(18452,4,10),(18828,4,11),(18925,4,12),(9140,5,5),(18694,5,6),(18440,5,7),(18912,5,8),(17823,5,9),(18777,5,10),(18485,5,11),(19424,5,12),(9381,6,6),(18440,6,7),(18768,6,8),(18517,6,9),(18669,6,10),(18599,6,11),(19176,6,12),(9685,7,7),(18536,7,8),(18773,7,9),(18789,7,10),(18779,7,11),(17648,7,12),(9294,8,8),(19001,8,9),(18553,8,10),(18707,8,11),(18720,8,12),(8698,9,9),(18906,9,10),(18478,9,11),(19185,9,12),(9311,10,10),(18734,10,11),(18391,10,12),(9316,11,11),(18591,11,12),(9988,12,12),(0x140468,12,43),(0x87b50,12,46),(0x63484,12,51),(0x55796,14,44),(0x3ed9c,16,43),(0x7d73f,16,52),(0x30d45,18,43),(0x2ba99,18,54),(0x3fe4b,19,58),(0x3305b,20,58),(23060,22,39),(9862,22,44),(0x2d88e,23,43),(0x41b4f,24,36),(0xc8f1f,24,43),(0x2d1ed,24,44),(44394,24,51),(59710,24,52),(0x776d0,24,54),(4299,24,58),(69273,26,44),(0x1c22d,29,36),(0x26436,29,46),(70070,29,48),(0x8e366,29,58),(0x2b676,29,59),(0x865b4,34,46),(22325,36,38),(0x332e2,36,43),(0x2bbe78,36,49),(0x15aa40,36,51),(0xb9814,36,52),(0x415ecd,36,53),(93622,36,54),(1003,38,59),(21023,39,51),(4660,39,52),(33494,39,53),(9860,39,54),(955,39,58),(5011,39,59),(0xd3360,43,49),(0x7be94,43,59),(0x9b9ac,44,59),(0x2f00c,45,46),(0x13110c,45,52),(0x2e708,45,54),(0x2b21b,46,52),(0x2dbaf,47,51),(0x52d77,47,59),(0x3b1a3,49,59),(0x49601,50,50),(0x45339,50,51),(0x8069c,50,52),(0x4e1e4,51,51),(0x2f20f,51,55),(64164,51,59),(0x1fbc8e,54,56),(0x84bf8,54,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(737,![2,-1,-2,0,3,-2,-2,1,-1,-3,1,3,4]),(79624,![2,1,4,0,-1,0,0,0,-4,1,-3,3,1]),(876,![25,-4,-10,0,33,-27,-7,6,9,-40,8,-6,11]),(855,![14,40,18,0,15,-4,7,-4,-36,-5,-37,28,4]),(1796,![14,-1,19,0,-15,-15,-11,27,-3,-4,6,4,-40])]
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
theorem conclusion : AffineWireTree.Solves t7132 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7132

namespace W113Vega13.C00.N7134
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7134
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7134.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2df87ac,0x1000120110100,[.raw 2 0x1fdf5df 14 0x137012e012b020c08012c020304]⟩,⟨2,0x7e8905d,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x1806762,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1c16ca0,0x110101020110,[.raw 2 0x35ddfd7 12 0x1350133013106012d020304]⟩,⟨2,0xc9a63f8,0x120101010001,[.raw 2 0x37dddfd 10 0x13102013c0136013006]⟩,⟨2,0x14f3f0f,0x110101020001,[.raw 2 0x35ddffd 19 0x131020a3b053505330220041a0218020e140f]⟩,⟨2,0x74d3153,0x110210001111,[.raw 2 0x35f7f55 8 0x13c022404013202]⟩,⟨2,0x506ceba,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013902]⟩,⟨2,0x23c7293,0x1002101110000,[.raw 2 0x1fdd5ff 6 0x13202013c02]⟩,⟨2,0xa91db6,0x1001101211000,[.raw 2 0x1f5dd7f 8 0x130020138022304]⟩,⟨2,0x3749b79,0x101101210000,[.raw 2 0x375ddff 14 0x132012c012b0601360203020006]⟩,⟨2,0x4d30eb5,0x20110100100,[.raw 2 0x3fd77df 14 0x13702013c013b0134013301310a]⟩,⟨2,0x845f4c,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f020134020b020106]⟩,⟨2,0x1b384ce,0x1021010101110,[.raw 2 0x1f77757 10 0x13c0136013006013102]⟩,⟨2,0x3371d9e,0x112010001111,[.raw 2 0x35f7f55 6 0x13c02013202]⟩,⟨2,0xe5aaf5,0x1101001210011,[.raw 2 0x177ddf5 10 0x134020b020106012f02]⟩,⟨2,0x1d153be,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7134.length) := [(0xb789c,0,0),(0x16f8a4,0,1),(0x16f942,0,2),(0x16f875,0,3),(0x16f255,0,4),(0x16f92b,0,5),(0x16fee3,0,6),(0x16f8ff,0,7),(0x16fb1e,0,8),(0x170140,0,9),(0x16f5a5,0,10),(0x16f9d8,0,11),(0x16f204,0,12),(0xb7cc8,1,1),(0x16f9fc,1,2),(0x16f823,1,3),(0x16f76b,1,4),(0x16f827,1,5),(0x16f7bb,1,6),(0x16f87b,1,7),(0x16f6a8,1,8),(0x16f9b4,1,9),(0x16f7b3,1,10),(0x16fa40,1,11),(0x16f6f2,1,12),(0xb7e67,2,2),(0x16f837,2,3),(0x16f5e2,2,4),(0x16fb9b,2,5),(0x16f1c7,2,6),(0x16fae7,2,7),(0x16f34a,2,8),(0x16f5fc,2,9),(0x16f9f7,2,10),(0x16f7b6,2,11),(0x16f9f7,2,12),(0xb7c32,3,3),(0x16f86c,3,4),(0x16f862,3,5),(0x16f86a,3,6),(0x16f852,3,7),(0x16f880,3,8),(0x16f866,3,9),(0x16f85e,3,10),(0x16f85d,3,11),(0x16f858,3,12),(0x457e4b2,3,15),(0x84f22eb,3,24),(0xa12225a,3,40),(0x46744346,3,51),(0x11d5cf0a7,3,56),(0x26f9ec4c,3,60),(0xb7ab4,4,4),(0x16f71e,4,5),(0x1701b2,4,6),(0x16f71d,4,7),(0x16fe44,4,8),(0x17007b,4,9),(0x16f4e8,4,10),(0x16f999,4,11),(0x16f2ba,4,12),(0xb7e8d,5,5),(0x16f086,5,6),(0x16fbcc,5,7),(0x16f3f0,5,8),(0x16f2de,5,9),(0x16fada,5,10),(0x16f3ed,5,11),(0x16fd4e,5,12),(0xb7da6,6,6),(0x16f1fa,6,7),(0x16fc63,6,8),(0x16f581,6,9),(0x16f976,6,10),(0x16fb3d,6,11),(0x16f95d,6,12),(0xb7d2f,7,7),(0x16f4f3,7,8),(0x16f4bd,7,9),(0x16fad2,7,10),(0x16f597,7,11),(0x16fb74,7,12),(0xb7e21,8,8),(0x16f6c1,8,9),(0x16f7a1,8,10),(0x16f95a,8,11),(0x16f96c,8,12),(0xb78de,9,9),(0x16f9a7,9,10),(0x16fb50,9,11),(0x16fbd0,9,12),(0x1a03e838,9,51),(0xb7b61,10,10),(0x16f7c1,10,11),(0x16f77f,10,12),(0xb7e9e,11,11),(0x16f45c,11,12),(0xb7bdb,12,12),(0x2830e67,12,29),(0x2b7bad3c,12,52),(0x44623a1,14,29),(0xc1d2d4,14,44),(0x3f12285,17,51),(0x10590cc5,18,43),(0x721d1ca,18,46),(0x4e98c35,18,51),(0x2133f7ff,18,54),(0x97efcc5,19,58),(0xd16e2b,20,43),(0x50abf6,21,58),(0x14095be,23,58),(0xa0911dd,24,35),(0x1baa47c2,24,43),(0xbfd10c8,24,52),(0x12022c7,24,54),(0x612bb2f,24,59),(0x2c63683,25,58),(0x139f2c6c,28,58),(0x257cba1,29,43),(0x32619e5,29,46),(0x70448bf,29,51),(0x1803ae8a,29,58),(0x3579d5e,31,44),(0x3394f1d,31,59),(0x27e36252,34,46),(0x14c89957,35,60),(0x2f14cba2,36,43),(0x9986c46,36,46),(0xe4bc28e9,36,49),(0xd1d93c7f,36,53),(0x11d29014,36,54),(0x639382fd,36,60),(0x16e9026,38,57),(0xd32c12,39,47),(0x44aa8e,39,52),(0x1b605bd,39,54),(0x4c6e8c,39,55),(0x16b954c,40,52),(0x13196041,43,49),(0x2a351bb9,43,51),(0xeddec98,44,46),(0x5aedc28b,44,52),(0xeee7cd1,44,57),(0x6d058f89,44,60),(0x3670e37,45,52),(0x2932ab23,46,51),(0x450f32e,48,58),(0x7db124b,49,49),(0x106c6fb1,49,52),(0xe1b7db3,50,58),(0x19b818cc,51,51),(0x6cb7f2c,51,60),(0x35ef883d,52,59),(0x32b5d8c,52,60),(0x762761b6,54,56),(0x5f1ab10,55,59),(0x44329ec,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5e2b4,![40,11,10,0,23,-17,-6,4,-28,-32,-17,26,13]),(0x149b78,![13,-15,-40,0,25,-24,35,-19,25,1,2,12,-20]),(0x3ddee,![38,1,-11,0,39,-16,-34,-17,-6,-40,24,-6,28]),(0x8fe50c,![2,3,3,0,-1,-1,-1,1,-4,0,-1,4,-2]),(0xc5e2e,![22,27,28,0,-9,-9,-15,6,-36,0,-6,40,-20]),(0xd7e2c,![15,5,-23,0,27,-40,38,-28,23,16,-13,30,-16]),(0x10854a,![40,6,-16,0,27,-15,-11,-9,-17,-24,3,28,2]),(0x28bf41b,![1,1,4,0,-4,1,-2,1,-3,1,1,3,-1])]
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
theorem conclusion : AffineWireTree.Solves t7134 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7134

namespace W113Vega13.C00.N7135
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7135
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7135.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,67931,0x110101020001,[.raw 2 0x35ddffd 19 0x131020a3b053505330220041a0218020e140f]⟩,⟨2,12527,0x110101021001,[.raw 2 0x35ddf7d 27 0x131020304053b053a0a360535052e021d021a02180211020e1415]⟩,⟨2,0x38a38,0x120101010001,[.raw 2 0x37dddfd 10 0x1310201360209020306]⟩,⟨2,0x269b2,0x1000120110100,[.raw 2 0x1fdf5df 27 0xa3c05380a360531052e052d0a2b021f0618020e1415012c020304]⟩,⟨2,0x23619,0x1000120111100,[.raw 2 0x1fdf55f 25 0x53c0a360531052e052d0a2b041f06180a0c14031415012c02]⟩,⟨2,0x1c359,0x101101210000,[.raw 2 0x375ddff 14 0x132012c012b0601360203020006]⟩,⟨2,8934,0x101101210001,[.raw 2 0x375ddfd 23 0x5370534052c0a2b021d021b021904120f110136020304]⟩,⟨2,25811,0x1011010201111,[.raw 2 0x1d77f55 26 0x12a01290128012701261421141a461601af11013c012c012b06]⟩,⟨2,25986,0x1021010101110,[.raw 2 0x1f77757 10 0x1360209020306013102]⟩,⟨2,11480,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013902]⟩,⟨2,9912,0x110101001112,[.raw 2 0x35ddf57 6 0x13902012d02]⟩,⟨2,20277,0x1000102110000,[.raw 2 0x1fdf5ff 23 0x13c0205350534052f0a2c052b0221021b060e32031413]⟩,⟨2,14286,0x111021000011,[.raw 2 0x357dff5 25 0x12c02053c0a360531052e052d0a2b041f06180a0c14031415]⟩,⟨2,17939,0x111012001111,[.raw 2 0x3577f55 23 0x5350534052f0a2c052b0221021b060e32031413013c02]⟩,⟨2,12595,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1db87,0x110210000111,[.raw 2 0x35f7fd5 6 0x13802013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7135.length) := [(4820,0,0),(7030,0,1),(7316,0,2),(7817,0,3),(8435,0,4),(8199,0,5),(6868,0,6),(7901,0,7),(6801,0,8),(6697,0,9),(8545,0,10),(8121,0,11),(8461,0,12),(4674,1,1),(8064,1,2),(7876,1,3),(8699,1,4),(6195,1,5),(8336,1,6),(8217,1,7),(8741,1,8),(7845,1,9),(7051,1,10),(8621,1,11),(8295,1,12),(4070,2,2),(7906,2,3),(7534,2,4),(7688,2,5),(8478,2,6),(7811,2,7),(8196,2,8),(8097,2,9),(7617,2,10),(8043,2,11),(7629,2,12),(3954,3,3),(7822,3,4),(7859,3,5),(7855,3,6),(7869,3,7),(7856,3,8),(7805,3,9),(7891,3,10),(7882,3,11),(7876,3,12),(0xf6a67,3,18),(0x6fcf9,3,24),(0x5667e,3,37),(8356,3,40),(32317,3,42),(0x3c3aa7,3,56),(0x5d26a,3,58),(4714,4,4),(6987,4,5),(6795,4,6),(8141,4,7),(7530,4,8),(6774,4,9),(7642,4,10),(8398,4,11),(9131,4,12),(4362,5,5),(7791,5,6),(7611,5,7),(8331,5,8),(8258,5,9),(9168,5,10),(6566,5,11),(6779,5,12),(5054,6,6),(8173,6,7),(7343,6,8),(8763,6,9),(6083,6,10),(9395,6,11),(7261,6,12),(4227,7,7),(7621,7,8),(7934,7,9),(7012,7,10),(8326,7,11),(7706,7,12),(4170,8,8),(8722,8,9),(7978,8,10),(6864,8,11),(7849,8,12),(4668,9,9),(7636,9,10),(7144,9,11),(6576,9,12),(4931,10,10),(6074,10,11),(8206,10,12),(5262,11,11),(8622,11,12),(0x6d907,11,43),(4736,12,12),(0x1bbd29,12,52),(38126,13,60),(98038,14,18),(59423,14,29),(0x300f8,14,44),(0x5517f,14,56),(0x27e31,14,60),(0x22baa,17,43),(93132,17,58),(0x5e9f3,18,43),(0x33ce3,18,46),(0x761ec,18,49),(76037,18,51),(0x4f270,18,53),(0xafbeb,18,54),(33273,22,51),(0x41164,22,55),(0x9d6ad,24,43),(32692,24,44),(0x20f92,24,51),(10679,24,57),(0x260bc,24,59),(0xc8901,24,60),(0xbfef1,29,43),(6303,29,45),(0x39686,29,49),(2978,29,58),(0x9af2c,29,60),(0x1b064,31,51),(0x1ee04,31,58),(77709,33,45),(0x27c69d,36,43),(0x48cf8f,36,49),(0x5f4bb,36,53),(0x227937,36,54),(11389,38,57),(34198,38,60),(19721,39,51),(14053,39,53),(7880,39,54),(12431,40,43),(21306,43,43),(69950,43,46),(0xbae77,43,60),(0x1c9f2,44,46),(0x99715,44,52),(59650,45,52),(0x4b5e6,46,58),(5171,47,47),(0x47ca1,49,49),(0x555ea,49,60),(0x671fc,51,57),(0x27c08,51,58),(0x975fd,51,60),(0xe80b4,52,59),(0x64b1b,52,60),(0x20f42c,53,56),(0x136162,53,60),(0x11ee02,54,56),(0x85d4d,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(394,![33,2,-11,0,35,-14,-29,-2,-18,-40,9,18,39]),(39,![11,-16,11,0,-27,27,24,-10,-40,-6,-12,29,9]),(55,![0,11,-5,0,18,-37,30,29,2,-2,-40,35,-15]),(890,![39,17,-23,0,40,-7,-17,-6,-22,-29,-12,14,10]),(668,![1,-7,-13,0,20,-40,10,20,34,-1,0,-2,-24]),(2031,![18,-18,-9,0,-9,-3,33,-22,-10,14,1,40,-16]),(308,![30,-40,-15,0,-4,23,-19,8,-5,-1,21,-27,-27])]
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
theorem conclusion : AffineWireTree.Solves t7135 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7135

namespace W113Vega13.C00.N7137
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7137
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7137.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2bf9a,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x2b05c,0x120101010001,[.raw 2 0x37dddfd 10 0x1310201360209020306]⟩,⟨2,33595,0x110101020001,[.raw 2 0x35ddffd 10 0x131020135020c020306]⟩,⟨2,15678,0x110101021001,[.raw 2 0x35ddf7d 10 0x1310203040135020c04]⟩,⟨2,0x1aa54,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f020134020b020106]⟩,⟨2,13733,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1a518,0x1001102110000,[.raw 2 0x1f5f5ff 16 0x13202013b0136012e012c012b02030c]⟩,⟨2,37771,0x1000120110100,[.raw 2 0x1fdf5df 14 0x137012e012b020c08012c020304]⟩,⟨2,20131,0x10120100100,[.raw 2 0x3ddf7df 10 0x13702012e020b020306]⟩,⟨2,23983,0x100100211100,[.raw 2 0x37dfd5f 28 0x12b025f3a0a3755360f340a2c032a0a22021e1e1c1e19041301b417]⟩,⟨2,0x1a437,0x110012000111,[.raw 2 0x35f7fd5 14 0x13b0136012e012c012b0a013002]⟩,⟨2,39117,0x110101020110,[.raw 2 0x35ddfd7 12 0x1350133013106012d020304]⟩,⟨2,21311,0x1001010120110,[.raw 2 0x1f777d7 10 0x135020c040131020304]⟩,⟨2,34938,0x1021010100110,[.raw 2 0x1f777d7 10 0x1360209040131020304]⟩,⟨2,4370,0x1021010101110,[.raw 2 0x1f77757 10 0x1360209020306013102]⟩,⟨2,35669,0x110210000111,[.raw 2 0x35f7fd5 6 0x13802013002]⟩,⟨2,11227,0x1010010201111,[.raw 2 0x1df7f55 14 0x13602030200060132012c012b06]⟩,⟨2,27621,0x1010010201110,[.raw 2 0x1df7f57 23 0x13602030405370534052c0a2b021d021b021904120f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7137.length) := [(9224,0,0),(18725,0,1),(19096,0,2),(18782,0,3),(17749,0,4),(18987,0,5),(18681,0,6),(18918,0,7),(18489,0,8),(19437,0,9),(18657,0,10),(18881,0,11),(17944,0,12),(9310,1,1),(18642,1,2),(18600,1,3),(18857,1,4),(18621,1,5),(18608,1,6),(18698,1,7),(18733,1,8),(18535,1,9),(18706,1,10),(18668,1,11),(18748,1,12),(0x1cee7,1,24),(9504,2,2),(18612,2,3),(18773,2,4),(18239,2,5),(18355,2,6),(19184,2,7),(18697,2,8),(18191,2,9),(18811,2,10),(18709,2,11),(18054,2,12),(9312,3,3),(18801,3,4),(18671,3,5),(18677,3,6),(18642,3,7),(18640,3,8),(18642,3,9),(18631,3,10),(18639,3,11),(18674,3,12),(0x4a6321,3,36),(0xbe636,3,45),(0xd1f96,3,49),(0x156b96,3,56),(0xd348a,3,59),(8897,4,4),(19564,4,5),(19030,4,6),(18139,4,7),(18533,4,8),(19819,4,9),(18486,4,10),(18784,4,11),(18931,4,12),(9151,5,5),(18678,5,6),(18483,5,7),(18870,5,8),(17890,5,9),(18762,5,10),(18480,5,11),(19489,5,12),(9386,6,6),(18439,6,7),(18768,6,8),(18494,6,9),(18676,6,10),(18612,6,11),(19153,6,12),(9689,7,7),(18535,7,8),(18799,7,9),(18795,7,10),(18781,7,11),(17684,7,12),(9291,8,8),(18974,8,9),(18554,8,10),(18698,8,11),(18691,8,12),(8720,9,9),(18890,9,10),(18464,9,11),(19239,9,12),(9313,10,10),(18740,10,11),(18373,10,12),(9310,11,11),(18565,11,12),(10020,12,12),(0x215061,12,43),(0x87b50,12,46),(0x63484,12,51),(0x96d64,12,58),(0x55796,14,44),(86218,15,43),(15580,15,58),(0x7d73f,16,52),(0x5f5be,18,43),(0x2ba99,18,54),(0x318ea,19,43),(0x35f07,20,43),(23060,22,39),(79135,22,44),(0x20242,23,43),(0x1d27c,24,35),(0x41b4f,24,36),(0xa1f0d,24,43),(0x1e8af,24,44),(44394,24,51),(0x68d91,24,54),(0x276f4,26,58),(0x1c22d,29,36),(0x73aa7,29,43),(0x26436,29,46),(70070,29,50),(0x2b676,29,59),(0x865b4,34,46),(22325,36,38),(0x2bbe78,36,49),(0x15aa40,36,51),(0xb9814,36,52),(0x415ecd,36,53),(93622,36,54),(1003,38,59),(21023,39,51),(4660,39,52),(33494,39,53),(9860,39,54),(5011,39,59),(25965,40,43),(23865,40,58),(5592,42,43),(0x90c4c,43,49),(0x99b84,43,56),(0x2a47f,44,46),(0x9b9ac,44,59),(0x2f00c,45,46),(0x13110c,45,52),(0x2e708,45,54),(0x3cf59,45,58),(0x2b21b,46,52),(0x52d77,47,59),(0x45339,48,51),(0x3b1a3,49,59),(0x49601,50,50),(0x8069c,50,52),(0x4e1e4,51,51),(0x5cdbe,51,55),(64164,51,59),(0x1fbc8e,54,56),(0x84bf8,54,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(737,![2,-1,-2,0,3,-2,-2,1,-1,-3,1,3,4]),(79624,![2,1,4,0,-1,0,0,0,-4,1,-3,3,1]),(876,![25,-4,-10,0,33,-27,-7,6,9,-40,8,-6,11]),(855,![14,40,18,0,15,-4,7,-4,-36,-5,-37,28,4]),(1796,![14,-1,19,0,-15,-15,-11,27,-3,-4,6,4,-40])]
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
theorem conclusion : AffineWireTree.Solves t7137 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7137

namespace W113Vega13.C00.N7139
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7139
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7139.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x2c159f41429ba72babb08,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x6bed59c87413476a00848,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xfdb545cd8278027c8ff8,0x100100211100,[.raw 2 0x37dfd5f 39 0x12b0203903c4b3a4b370390360196344b2c03291a28102701821d02a21901a0160284150cc01b]⟩,⟨2,0x7748ea0b2193f74695eb8,0x100200111100,[.raw 2 0x37ff55f 10 0x12b02013a0138013206]⟩,⟨2,0x3bd880b075fe83e911090,0x120111100,[.raw 2 0x3fdf55f 12 0x12f012e012b06012c020c04]⟩,⟨2,0x3b232dbcbd9b0276ce80,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x964a778307c163b7d38,0x1011011002011,[.raw 2 0x1d75ff5 6 0x13a02012b02]⟩,⟨2,0x4ed120699a33bc9051d0,0x1011011200011,[.raw 2 0x1d75ff5 39 0x3903c4b3a4b370390360196344b2c03291a28102701821d02a21901a0160284150cc01b012b02]⟩,⟨2,0x303da81b7b89c1497d6e0,0x1011211000011,[.raw 2 0x1d75ff5 10 0x13a0138013206012b02]⟩,⟨2,0x6f050bf96f16807d228b0,0x120101010001,[.raw 2 0x37dddfd 12 0x13102013a0136012b020908]⟩,⟨2,0xac7c794e77a228363340,0x120101011001,[.raw 2 0x37ddd7d 12 0x13a0131012b060136020904]⟩,⟨2,0x3a87e2589dd77125078b0,0x110101020001,[.raw 2 0x35ddffd 29 0x13102233b323a0536283505342333372b0126181a0418020e020d6e19]⟩,⟨2,0xb249ea39e4ed9e97fce8,0x101201011011,[.raw 2 0x377dd75 14 0x13c012e012b0209080137020c04]⟩,⟨2,0x1debef704ec68125ae900,0x1001010121110,[.raw 2 0x1f77757 29 0x233b323a0536283505342333372b0126181a0418020e020d6e19013102]⟩,⟨2,0x69f2908ae80fa632d4d8,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x21a5be21f7e3bfd5f18c0,0x10210100100,[.raw 2 0x3df77df 14 0x13702013c012e012b020c02090a]⟩,⟨2,0x1722967063d5c76a661b0,0x110101020110,[.raw 2 0x35ddfd7 14 0x1350133013106013a012d012b06]⟩,⟨2,0x377dc6f463edc3ec6f730,0x110101021110,[.raw 2 0x35ddf57 14 0x13a013501330131012b0a012d02]⟩,⟨2,0x8fab98a908b1cfcd38598,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013902]⟩,⟨2,0x3697b066e53492c6f5688,0x110101001021,[.raw 2 0x35ddf7d 25 0x13c02053b0a360535052e052b021d021a02180211020e1415]⟩,⟨2,0xfcb1b5a4f1f820237940,0x101021010011,[.raw 2 0x377ddf5 12 0x12e012c012b06012f020c04]⟩,⟨2,0xf4d3a7631f6d6da37618,0x1021010100110,[.raw 2 0x1f777d7 12 0x136020904013a0131012b06]⟩,⟨2,0x591c93cfaf606c98d28,0x1021010101110,[.raw 2 0x1f77757 12 0x13a0136012b020908013102]⟩,⟨2,0xcb1ea7391ed0bc437ee0,0x1001021011011,[.raw 2 0x1f7dd75 12 0x13a012e012b060137020b04]⟩,⟨2,0x4338083527d4a3df4af0,0x1010010201111,[.raw 2 0x1df7f55 31 0x53c0a3a0f3605340531052d0f2b041f021a04160a0c14170132012c012b06]⟩,⟨2,0x91567273f6f1edd8f708,0x110210001111,[.raw 2 0x35f7f55 10 0x13a0138012b06013202]⟩,⟨2,0x19d23c2a93af40840b40,0x110010200111,[.raw 2 0x35f7fd5 8 0x138022304013002]⟩,⟨2,0x85a66b86b9f61fed7310,0x110010201111,[.raw 2 0x35f7f55 23 0x53c0536052d052c0f2b0a23041f0416020d0f13013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7139.length) := [(0x2785e60e355349861e880,3,42),(0x6146690303dd589a5798,13,60),(0xb4b46507a22b869fcb470,14,14),(0x1ddf46d00444eda4c0642,14,39),(0x14936270c1b9f37f3860,14,40),(0x61a5739fc0b03a51f7f0,14,51),(0x85b1cd41996f6a4933d8,14,58),(0x7a956db87fd59906477b8,14,60),(0x684b46aa2418f085b570,16,24),(0x9aa44f7750f1677d6a9f0,16,51),(0xcdfc228ba7b1e96eeef0,17,24),(0x4fe1eab1e8b27123a3d10,18,24),(0x164b0cfa872c207fb1d58,18,53),(0xabecc40539da5da068f0,20,55),(0x35fb5ca4ac878cc037498,21,55),(0x6465a8cf2127753facdc0,22,31),(0x9cc81793548a919a6cf50,23,54),(0x265f4a33c35d08afcf130,23,59),(0x2087bf90fcbf9cc29d80,24,24),(0xd47e348c1b6ce30e3380,24,38),(0x1d93b435ae70d53d549de,24,39),(0x2ac94afdc717063444a0,24,42),(0x9158f4038401455b9eb08,25,52),(0x8ed0671157287f109b988,25,59),(0xd2310c23f7656ee1b3570,26,52),(0x3214a9da6ede85c318ef0,29,32),(0xa505d67eef4fac357a0,29,39),(0x14382049015adad09589b0,29,46),(0x6be1ac1a6ddf4eb8639f8,29,49),(0x50a0a9a35b9af5e518ca8,29,50),(0xb605aad16a86a983be450,29,51),(0x193a81501652e77248f70,29,54),(0xe95e6669b85b994b86d88,29,60),(0x3001bf4aa9d38b7f82,32,39),(0x135cf292f31795922c5e98,32,50),(0x559dbee0d5eff00aa5ac0,32,55),(0x733b78fca028f5f80c6c,33,39),(0x12854d8b8d272826906488,33,60),(0x3dce091fb15f0656d9d90,38,43),(0x3c25b8f826f896db27714,38,45),(0x21171b73d61bc0702c620,38,49),(0x1f7590c03dd7edf994c4,38,50),(0xde48bcf84545b58f7b78,38,52),(0x8011e01bfcca4a19949a4,38,60),(0x147bb4b9dfbc58a738433,39,51),(0x96a043cf2dd897f884ea,39,52),(0x30143fbbf73df670f726b,39,53),(0x261a1c18200832e13b00a,39,55),(0x17cec283dd8fb5641cf8a,39,58),(0xaa01e68e044e2c181114,40,46),(0x2307650e27d28d2608250,40,58),(0x96d12768b5fc1b9f449c,40,59),(0x12bff0dc7c161851aafc8,41,43),(0x82f10c221c7dcd451fdc,41,52),(0x2dd4f3334ef4f663e30,42,51),(0x148133852ec30e27fdfa0,42,52),(0x126139307a52828948c50,42,53),(0x37a9c8ab7efcf08e6a54,42,54),(0x147c8d139092a35c8263c,42,58),(0xbb07764f4f0037a8e34c4,50,50),(0xd7de20616e553a1cbe8c8,50,53),(0x10ecf66a6b29e0b94451dc,51,51),(0xc93dec3dbfa2db13b7700,53,60),(0x15be635f0f23127e29f0c8,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t7139 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7139

namespace W113Vega13.C00.N7140
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7140
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7140.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1b451,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,86846,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13c013a012b022408012c02]⟩,⟨2,0x2fab6,0x120101010001,[.raw 2 0x37dddfd 12 0x13102013a0136012b020908]⟩,⟨2,1467,0x120101011001,[.raw 2 0x37ddd7d 12 0x13a0131012b060136020904]⟩,⟨2,92587,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f020134020b020106]⟩,⟨2,0x1a0a9,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013902]⟩,⟨2,32802,0x110101020110,[.raw 2 0x35ddfd7 14 0x1350133013106013a012d012b06]⟩,⟨2,17270,0x110101001112,[.raw 2 0x35ddf57 6 0x13902012d02]⟩,⟨2,0x18836,0x101101210000,[.raw 2 0x375ddff 16 0x132012c012b06013a0136012b020008]⟩,⟨2,35785,0x1001010121100,[.raw 2 0x1f7775f 12 0x13c013a012b060131020104]⟩,⟨2,43089,0x1021010100110,[.raw 2 0x1f777d7 12 0x136020904013a0131012b06]⟩,⟨2,541,0x10120100100,[.raw 2 0x3ddf7df 12 0x13702013a012e012b020b08]⟩,⟨2,7025,0x1101001210011,[.raw 2 0x177ddf5 10 0x134020b020106012f02]⟩,⟨2,9176,0x1010010201111,[.raw 2 0x1df7f55 16 0x13a0136012b0200080132012c012b06]⟩,⟨2,17550,0x1011011200011,[.raw 2 0x1d75ff5 25 0x413a0a3737360534052c022a0a23141c141904137815012b02]⟩,⟨2,17566,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1e573,0x110210001111,[.raw 2 0x35f7f55 10 0x13a0138012b06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7140.length) := [(602,0,0),(1080,0,1),(1553,0,2),(1978,0,3),(1724,0,4),(2757,0,5),(2617,0,6),(1786,0,7),(2325,0,8),(2846,0,9),(2409,0,10),(1390,0,11),(2287,0,12),(1021,1,1),(2343,1,2),(1992,1,3),(1446,1,4),(2877,1,5),(1705,1,6),(2184,1,7),(1875,1,8),(2276,1,9),(2147,1,10),(1408,1,11),(3003,1,12),(1011,2,2),(2087,2,3),(1943,2,4),(2155,2,5),(1778,2,6),(2299,2,7),(2272,2,8),(1758,2,9),(2072,2,10),(1691,2,11),(2172,2,12),(1026,3,3),(2026,3,4),(2046,3,5),(1987,3,6),(2037,3,7),(2041,3,8),(1986,3,9),(2024,3,10),(2032,3,11),(2021,3,12),(0x1dcb5,3,15),(0x32d05,3,18),(0x3d8df,3,23),(0x674ad,3,24),(0x61efb5,3,36),(23283,3,40),(0x293423,3,45),(0x8c5e8,3,47),(0xe4c82,3,49),(0xb3668,3,55),(0x73dfc,3,56),(986,4,4),(2406,4,5),(2511,4,6),(1516,4,7),(1925,4,8),(2597,4,9),(2003,4,10),(1972,4,11),(2423,4,12),(709,5,5),(1694,5,6),(2282,5,7),(1780,5,8),(1608,5,9),(1624,5,10),(2655,5,11),(1601,5,12),(1223,6,6),(1567,6,7),(2028,6,8),(2059,6,9),(2022,6,10),(2145,6,11),(1958,6,12),(1343,7,7),(2019,7,8),(2061,7,9),(2245,7,10),(1906,7,11),(1819,7,12),(1037,8,8),(1799,8,9),(2248,8,10),(2131,8,11),(1884,8,12),(1023,9,9),(1623,9,10),(2436,9,11),(1664,9,12),(1163,10,10),(2135,10,11),(1548,10,12),(737,11,11),(2393,11,12),(0x9144b,11,57),(1283,12,12),(0x23fad9,12,43),(0x102a98,12,52),(0x37927,14,36),(50836,14,57),(0x278ea,14,58),(0x316e9,16,58),(0x86a8b,18,43),(0x22d71,18,46),(2652,18,53),(0xa6827,18,54),(0x1b3b1,18,60),(0x9c863,20,43),(0x2dec3,22,58),(0x424d9,24,35),(0x1ca30,24,43),(0x58a8f,24,44),(0x2a74a,24,51),(0x37d73,24,52),(40874,26,51),(0xb8e3b,29,36),(188,29,39),(0x25556,29,49),(10393,33,39),(0x22b7c,33,43),(2013,33,51),(0xf000d,34,46),(0x50e2e,34,60),(0x26a389,36,43),(0x35ab0,36,44),(0x11b18e,36,49),(0x4fd6d,36,54),(0x30b014,36,60),(1715,39,53),(28534,39,60),(5367,40,52),(0xed9ca,43,49),(0x9d254,44,57),(0xabb08,45,52),(0x51a30,46,51),(18573,47,51),(0xf7128,48,51),(0x5ce1c,49,52),(0x2b025,49,57),(36754,51,53),(0x45514,51,54),(0x7517b,51,57),(0xdf22f,52,59),(0x18716a,54,56),(0x4e205,55,59),(0xcffcf,56,58),(0x91eed,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(864,![40,32,14,0,13,-28,-22,11,-14,-26,-7,25,-18]),(1215,![5,0,-23,0,14,-15,35,-19,2,33,-23,40,-14]),(52,![25,17,28,0,-9,7,-18,1,-40,-6,-15,33,13]),(39087,![4,-1,-4,0,4,-3,4,-3,0,0,-1,4,-1]),(1068,![36,-7,-36,0,40,-29,36,-33,-2,-2,-10,39,-8]),(658,![27,14,-39,0,40,-40,24,-11,25,-22,-5,14,-27]),(574,![22,-11,-5,0,-4,8,-7,20,-23,29,-15,23,-40]),(284,![6,13,16,0,-24,-14,-32,38,16,-40,37,-5,-33]),(945,![1,-40,-29,0,10,-13,37,-13,34,10,18,-15,-25]),(678,![18,7,-1,0,2,-12,19,-6,-12,23,-24,40,-20]),(39426,![4,1,-1,0,2,-2,-2,1,0,-4,1,0,-2])]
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
theorem conclusion : AffineWireTree.Solves t7140 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7140

namespace W113Vega13.C00.N7141
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7141
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7141.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x10284b5342158a6a546,0x1001020111000,[.raw 2 0x1f7f57f 32 0x1390203045038053705360a35053314315a2e0a2b042a1e202e1f020e01cd19]⟩,⟨2,0x717c1b2b7ca8f6dc78,0x1001020111001,[.raw 2 0x1f7f57d 16 0x12d02030401370133012e012c012b0a]⟩,⟨2,0x30e5866a9c1a400674,0x1000120111100,[.raw 2 0x1fdf55f 27 0xf3905340533052f052b0a240221041f021a02180a0c0f17012c02]⟩,⟨2,0x534ee50e06b1a07d6c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xc1fd8f2eda8e29cf5c,0x110121000111,[.raw 2 0x35ddfd5 32 0x5038053705360a35053314315a2e0a2b042a1e202e1f020e01cd190139020304]⟩,⟨2,0xc7c39e78f8ac28bca0,0x120101011001,[.raw 2 0x37ddd7d 31 0x131020304323919372836193505341e33052b0127121d1c1606110a0e7319]⟩,⟨2,0x1ed13bbb7b9e227def6,0x1001010120000,[.raw 2 0x1f777ff 20 0x13902012a01290128012701265a21141a01af0f]⟩,⟨2,0x8251b8ce54cd8f15c4,0x1001020110000,[.raw 2 0x1f7f5ff 22 0x13902012a01290128012701261421461f141a01af11]⟩,⟨2,0xaa4125a25dd1971b6,0x110101020001,[.raw 2 0x35ddffd 19 0x131021e390535053301270a210c1a0a03230f]⟩,⟨2,0x249faced799aae529d8,0x120101010001,[.raw 2 0x37dddfd 27 0x1310228390a351433052f052c012708210220021d141614033717]⟩,⟨2,0x1472ce2bd2d8bc29084,0x101101210000,[.raw 2 0x375ddff 14 0x132012c012b0601360203020006]⟩,⟨2,0x394ca64dc40929e482,0x110101020110,[.raw 2 0x35ddfd7 12 0x1350133013106012d020304]⟩,⟨2,0x25561d10af436713f8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5fafaa6a486cf06454,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b0205360534193105300a2c01270a240a190c162313]⟩,⟨2,0x22d8e228f5435eb96c,0x1001010121100,[.raw 2 0x1f7775f 12 0x13902030202060131020104]⟩,⟨2,0x6bfa93f0a7a33f7a56,0x1001010121110,[.raw 2 0x1f77757 19 0x1e390535053301270a210c1a0a03230f013102]⟩,⟨2,0xb7a995a3769ab713de,0x1021010100110,[.raw 2 0x1f777d7 31 0x323919372836193505341e33052b0127121d1c1606110a0e73190131020304]⟩,⟨2,0x3643052f2c8c64c344,0x1001002110001,[.raw 2 0x1f7f5fd 27 0x1340219390a3519330530052f0a2c052b0220101f021d0a032317]⟩,⟨2,0x8376f7f06c324c2990,0x110210001111,[.raw 2 0x35f7f55 8 0x138020304013202]⟩,⟨2,0x38dc20fa2f2e801cb2,0x110120000111,[.raw 2 0x35dffd5 10 0x1380201390206020306]⟩,⟨2,0xddfad8a1d4d71c4576,0x1010010201110,[.raw 2 0x1df7f57 23 0x13602030405370534052c0a2b021d021b021904120f11]⟩,⟨2,0x2c0d458f775befe350,0x1010010201111,[.raw 2 0x1df7f55 14 0x13602030200060132012c012b06]⟩,⟨2,0x821f3b6cbb9babe,0x110010201110,[.raw 2 0x35f7f57 29 0x136012c012b02030805380f340a320a24021f021d0218021602121413]⟩,⟨2,0x7cfdfa92ca7eae704e,0x110110000112,[.raw 2 0x35d7fd7 8 0x138020134020304]⟩,⟨2,0x195d4c774d02974a1c,0x2110110000110,[.raw 2 0x35d7fd7 12 0x13901380133060134020304]⟩,⟨2,0x84bc0cb2cff7fbd6b0,0x110110001112,[.raw 2 0x35d7f57 8 0x138020304013402]⟩,⟨2,0x198c466f9f6d3d0e88,0x110110201110,[.raw 2 0x35d7f57 19 0x52f052c052b021e021d021a04100f0f013402]⟩,⟨2,0x79e3add78434b7a66,0x110112001110,[.raw 2 0x35d7f57 27 0x19390a3519330530052f0a2c052b0220101f021d0a032317013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7141.length) := [(0xdebe1f2237785020ce,3,40),(0x19bd4cfeea329bac78,14,18),(0x379f594daad0b9699f8,14,19),(0x12ceb6a04c5e162044c,14,22),(0x16b03eb005dad33b920,14,31),(0x1cabbc8ff15df949856,15,43),(0xac259ff6f123f387fc,16,22),(0x27a8e48a46f8086fa46,16,51),(0x4b1b61085da6969d3e,17,43),(0x1934f57e7f7b5aa127c,18,32),(0x1b192a1b8f993dae210,18,33),(0x7e33c986eeec2c4268,18,53),(0xbb46d441447a58a62,18,54),(0x430e76277e35625eede,18,57),(0x5728bdd7e96716b2346,19,43),(0x205adc26c6caa1416bc,19,51),(0x100dbaa92eef3d10a22,19,52),(0x2583f2fc0760a9c5720,19,57),(0x3098c25fd423fdee80,20,54),(0x188d3e21eb27a47b1bc,20,57),(0xe0090883bd8f686b00,22,22),(0xdc040b53a53f6ebe40,22,26),(0x12f08806f5bd6dfddc4,22,31),(0x44f14b4e711e3bf296e,22,54),(0x305c902be56a51cf00,22,57),(0x497bdd404b54771231e,23,57),(0x3c386222193c78e918,24,35),(0x305a1310e6e1ee45a2,24,39),(0x2aa251c9559192ed93e,24,43),(0x375d2f5c0181dc3945c,24,49),(0x2152f6a4b2059dba612,24,51),(0x295677a9571306c9890,24,54),(0x22eb7b83c7053644db2,25,52),(0x15806e564e27c833a70,26,51),(0x4a5343065167f208628,26,57),(0x5225f8d72ac6921e78,27,39),(0x188b0c6717e0c86a572,27,44),(0x247b19b803fd48da6b4,27,57),(0x4eff77eb9e477772c4,29,29),(0x2fc7a86941118ba8c0,29,32),(0x10c6d4a4642c30f94c8,29,33),(0x17c10b20acb184a5898,29,49),(0x21e965c0e5e5ab13ff8,29,52),(0x2d021580798fc7bf4d8,29,54),(0x9b8e95fa1f72cd8f7e,31,55),(0xee43a303fd6d37b4e8,32,36),(0xafd27fa559a0f261f0,32,56),(0x2fa44fde21944f20074,33,43),(0x602345c081f9cad582,33,49),(0x4c6d0f81d56a5f66668,33,51),(0x10462b14f1af12a02,39,39),(0x2921fdebd9c4e7593c,39,50),(0x7dc1cda055a8fa6d64,39,51),(0x628a9113eeb68380d8,39,52),(0x7b49c7a47d8b278c99,39,55),(0x3a9bd0bb7ba07c279c,40,52),(0x3067b9b1b4866f2230,41,51),(0x2e38ef31782172339d,41,52),(0x46c32ec87aacfc3f91,42,43),(0x325214dfa574fcf61,42,44),(0x39681398ec7cd403d,42,57),(0x2aee13345abc649124f,47,55),(0x31bddeb615cfe0e7447,49,49),(0xdc2cc7f51cfbc098b3,51,53)]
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
theorem conclusion : AffineWireTree.Solves t7141 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7141

namespace W113Vega13.C00.N7142
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7142
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7142.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x130a7ef52fbb4,0x101101210001,[.raw 2 0x375ddfd 23 0x5370534052c0a2b021d021b021904120f110136020304]⟩,⟨2,0x26eb3b791ee30,0x120101010001,[.raw 2 0x37dddfd 23 0x1310205380a3605330a2c052b021d041804160a030f13]⟩,⟨2,0x5620ad192d92,0x1200100111100,[.raw 2 0x1fdf55f 10 0x133012d012b06012c02]⟩,⟨2,0x25700e1ce954a,0x1000120111100,[.raw 2 0x1fdf55f 27 0x5380a3605330531052e0a2d0a2b0a24041f06180a031417012c02]⟩,⟨2,0x4e360cb5966c,0x110101021110,[.raw 2 0x35ddf57 12 0x13501330131020308012d02]⟩,⟨2,0x603eb4518350,0x1001020111001,[.raw 2 0x1f7f57d 16 0x12d02030401370133012e012c012b0a]⟩,⟨2,0x1907998b1e7c,0x110101020110,[.raw 2 0x35ddfd7 12 0x1350133013106012d020304]⟩,⟨2,0x173c8c806760,0x1001010121001,[.raw 2 0x1f7777d 12 0x12d02030401350133013106]⟩,⟨2,0xbe82248e5808,0x1021010101110,[.raw 2 0x1f77757 23 0x5380a3605330a2c052b021d041804160a030f13013102]⟩,⟨2,0x81555490fb78,0x110112000110,[.raw 2 0x35d7fd7 16 0x1370133012e012c012b0a0138020004]⟩,⟨2,0xcac72f95d000,0x110112000111,[.raw 2 0x35d7fd5 25 0xa3605350f310f2e0a2b012a02210e1f041b020f3215013802]⟩,⟨2,0x4c23668106e8,0x110110201110,[.raw 2 0x35d7f57 19 0x52f052c052b021e021d021a04100f0f013402]⟩,⟨2,0x2479ddb51794,0x110112001110,[.raw 2 0x35d7f57 14 0x133012f012e012c012b0a013402]⟩,⟨2,0x4397ffdd8fc,0x10110201110,[.raw 2 0x3dd7f57 10 0x12f0201040134020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7142.length) := [(0x2773ff6557e838,3,3),(0x66344e0ad30c,3,40),(0x9a6588720df84,3,45),(0x1babda59a6d7e0,3,49),(0x38f59218f7868,11,33),(0x745a8b3dff284,12,33),(0x4896a1b7b2e34,13,36),(0x1ab51f8035cf4,13,45),(0x32f2d124a07b0,14,18),(0x2ae4d98b7a48,14,29),(0xaf046ad73378,14,31),(0x2aecdda3d90b0,14,44),(0x822326301b48,14,51),(0x1173c70bcaf8,16,22),(0x2f4ef2e7bceb4,16,43),(0x18aa891819ece,16,51),(0x50d7e96fafc0,18,33),(0x4d3cc42cd31d8,18,43),(0xcb7e6a9cd420,18,46),(0x28f98e72d3be4,18,49),(0x4368a3e907fc4,18,54),(0xaa0fbe6ae5014,18,56),(0x45b9d2e7468c0,19,43),(0x21bef1613a50,20,39),(0x8ca482965c40,20,54),(0x1c41a7c9067c4,20,55),(0x2486ff4a56320,20,56),(0xae30c1983b0,22,22),(0x20fb60aa4e18,22,39),(0x15c6ea38380a0,22,43),(0x1783e2df6ac2c,23,43),(0x7eb50bc817c8,24,29),(0xf816d46d042a8,24,36),(0x66239df0fd5f8,24,43),(0x105325f799f68,24,51),(0xbd7dc077c0bc,24,52),(0x1c41a7c9067c4,24,55),(0x48078358e5738,24,56),(0x4a2e0b5903796,26,45),(0x2907eaf1c2eb8,26,51),(0x533b0f823480,27,27),(0x122d5483323c,27,39),(0x1c3fd740d5f16,27,51),(0x1c41a7c9067c4,27,55),(0x4e31566098a8,29,29),(0x9c97f7b9f918,29,31),(0x570c49aa6a69c,29,43),(0x21f56b2fd8f70,29,46),(0x3e3712f8df734,29,49),(0x11c7245a7db16,29,51),(0x6a3d888273a0c,29,56),(0x904e95929448,31,31),(0x56250ececd37c,31,43),(0x2ba6dc281d67e,31,44),(0x646b9f785ed0c,33,36),(0x13cf4e42bb120,33,43),(0x62a8552dd52e,36,38),(0x6bc4f3ad7a842,36,43),(0x6dcc7fae9d70c,36,46),(0x2c1644ced9fe9a,36,49),(0xa982eb5df529c,36,53),(0x720341cd9b652,36,54),(0x27a0caec84c5fe,36,56),(0x2f53ab983ac2,42,43),(0xae508f42305e0,43,49),(0xf3c7a861b9936,44,52),(0x1a3f78ff7932,44,56),(0x15edc5291fd69,45,45),(0x249d6fcf53e93,45,49),(0x1c6db3859fca,45,56),(0x22eaea7736af,46,51),(0x158f05ec62606,51,51),(0x2c13328b5a0e9,51,53),(0x6be64f1e484da,51,54)]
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
theorem conclusion : AffineWireTree.Solves t7142 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7142

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve7142 : AffineWireTree.Solves t7142 goal := N7142.conclusion
theorem solve7141 : AffineWireTree.Solves t7141 goal := N7141.conclusion
theorem solve7140 : AffineWireTree.Solves t7140 goal := N7140.conclusion
theorem solve7139 : AffineWireTree.Solves t7139 goal := N7139.conclusion
theorem solve7138 : AffineWireTree.Solves t7138 goal := AffineWireTree.combine t7138 l7138 goal solve7139 solve7140
theorem solve7137 : AffineWireTree.Solves t7137 goal := N7137.conclusion
theorem solve7136 : AffineWireTree.Solves t7136 goal := AffineWireTree.combine t7136 l7136 goal solve7137 solve7138
theorem solve7135 : AffineWireTree.Solves t7135 goal := N7135.conclusion
theorem solve7134 : AffineWireTree.Solves t7134 goal := N7134.conclusion
theorem solve7133 : AffineWireTree.Solves t7133 goal := AffineWireTree.combine t7133 l7133 goal solve7134 solve7135
theorem solve7132 : AffineWireTree.Solves t7132 goal := N7132.conclusion
theorem solve7131 : AffineWireTree.Solves t7131 goal := AffineWireTree.combine t7131 l7131 goal solve7132 solve7133
theorem solve7130 : AffineWireTree.Solves t7130 goal := AffineWireTree.combine t7130 l7130 goal solve7131 solve7136
theorem solve7129 : AffineWireTree.Solves t7129 goal := AffineWireTree.combine t7129 l7129 goal solve7130 solve7141
theorem solve7128 : AffineWireTree.Solves t7128 goal := AffineWireTree.combine t7128 l7128 goal solve7129 solve7142
theorem solve7127 : AffineWireTree.Solves t7127 goal := N7127.conclusion
theorem solve7126 : AffineWireTree.Solves t7126 goal := N7126.conclusion
theorem solve7125 : AffineWireTree.Solves t7125 goal := AffineWireTree.combine t7125 l7125 goal solve7126 solve7127
theorem solve7124 : AffineWireTree.Solves t7124 goal := AffineWireTree.combine t7124 l7124 goal solve7125 solve7128
theorem solve7123 : AffineWireTree.Solves t7123 goal := N7123.conclusion
theorem solve7122 : AffineWireTree.Solves t7122 goal := N7122.conclusion
theorem solve7121 : AffineWireTree.Solves t7121 goal := N7121.conclusion
theorem solve7120 : AffineWireTree.Solves t7120 goal := N7120.conclusion
theorem solve7119 : AffineWireTree.Solves t7119 goal := AffineWireTree.combine t7119 l7119 goal solve7120 solve7121
theorem solve7118 : AffineWireTree.Solves t7118 goal := AffineWireTree.combine t7118 l7118 goal solve7119 solve7122
theorem solve7117 : AffineWireTree.Solves t7117 goal := N7117.conclusion
theorem solve7116 : AffineWireTree.Solves t7116 goal := AffineWireTree.combine t7116 l7116 goal solve7117 solve7118
theorem solve7115 : AffineWireTree.Solves t7115 goal := AffineWireTree.combine t7115 l7115 goal solve7116 solve7123
theorem solve7114 : AffineWireTree.Solves t7114 goal := N7114.conclusion
theorem solve7113 : AffineWireTree.Solves t7113 goal := N7113.conclusion
theorem solve7112 : AffineWireTree.Solves t7112 goal := N7112.conclusion
theorem solve7111 : AffineWireTree.Solves t7111 goal := AffineWireTree.combine t7111 l7111 goal solve7112 solve7113
theorem solve7110 : AffineWireTree.Solves t7110 goal := AffineWireTree.combine t7110 l7110 goal solve7111 solve7114
theorem solve7109 : AffineWireTree.Solves t7109 goal := AffineWireTree.combine t7109 l7109 goal solve7110 solve7115
theorem solve7108 : AffineWireTree.Solves t7108 goal := AffineWireTree.combine t7108 l7108 goal solve7109 solve7124
theorem solve7107 : AffineWireTree.Solves t7107 goal := N7107.conclusion
theorem solve7106 : AffineWireTree.Solves t7106 goal := N7106.conclusion
theorem solve7105 : AffineWireTree.Solves t7105 goal := AffineWireTree.combine t7105 l7105 goal solve7106 solve7107
theorem solve7104 : AffineWireTree.Solves t7104 goal := N7104.conclusion
theorem solve7103 : AffineWireTree.Solves t7103 goal := N7103.conclusion
theorem solve7102 : AffineWireTree.Solves t7102 goal := AffineWireTree.combine t7102 l7102 goal solve7103 solve7104
theorem solve7101 : AffineWireTree.Solves t7101 goal := N7101.conclusion
theorem solve7100 : AffineWireTree.Solves t7100 goal := N7100.conclusion
theorem solve7099 : AffineWireTree.Solves t7099 goal := N7099.conclusion
theorem solve7098 : AffineWireTree.Solves t7098 goal := AffineWireTree.combine t7098 l7098 goal solve7099 solve7100
theorem solve7097 : AffineWireTree.Solves t7097 goal := AffineWireTree.combine t7097 l7097 goal solve7098 solve7101
theorem solve7096 : AffineWireTree.Solves t7096 goal := AffineWireTree.combine t7096 l7096 goal solve7097 solve7102
theorem solve7095 : AffineWireTree.Solves t7095 goal := N7095.conclusion
theorem solve7094 : AffineWireTree.Solves t7094 goal := N7094.conclusion
theorem solve7093 : AffineWireTree.Solves t7093 goal := AffineWireTree.combine t7093 l7093 goal solve7094 solve7095
theorem solve7092 : AffineWireTree.Solves t7092 goal := AffineWireTree.combine t7092 l7092 goal solve7093 solve7096
theorem solve7091 : AffineWireTree.Solves t7091 goal := AffineWireTree.combine t7091 l7091 goal solve7092 solve7105
theorem solve7090 : AffineWireTree.Solves t7090 goal := AffineWireTree.combine t7090 l7090 goal solve7091 solve7108
theorem solve7089 : AffineWireTree.Solves t7089 goal := N7089.conclusion
theorem solve7088 : AffineWireTree.Solves t7088 goal := N7088.conclusion
theorem solve7087 : AffineWireTree.Solves t7087 goal := N7087.conclusion
theorem solve7086 : AffineWireTree.Solves t7086 goal := AffineWireTree.combine t7086 l7086 goal solve7087 solve7088
theorem solve7085 : AffineWireTree.Solves t7085 goal := AffineWireTree.combine t7085 l7085 goal solve7086 solve7089
theorem solve7084 : AffineWireTree.Solves t7084 goal := N7084.conclusion
theorem solve7083 : AffineWireTree.Solves t7083 goal := AffineWireTree.combine t7083 l7083 goal solve7084 solve7085
theorem solve7082 : AffineWireTree.Solves t7082 goal := N7082.conclusion
theorem solve7081 : AffineWireTree.Solves t7081 goal := N7081.conclusion
theorem solve7080 : AffineWireTree.Solves t7080 goal := AffineWireTree.combine t7080 l7080 goal solve7081 solve7082
theorem solve7079 : AffineWireTree.Solves t7079 goal := N7079.conclusion
theorem solve7078 : AffineWireTree.Solves t7078 goal := N7078.conclusion
theorem solve7077 : AffineWireTree.Solves t7077 goal := N7077.conclusion
theorem solve7076 : AffineWireTree.Solves t7076 goal := AffineWireTree.combine t7076 l7076 goal solve7077 solve7078
theorem solve7075 : AffineWireTree.Solves t7075 goal := AffineWireTree.combine t7075 l7075 goal solve7076 solve7079
theorem solve7074 : AffineWireTree.Solves t7074 goal := N7074.conclusion
theorem solve7073 : AffineWireTree.Solves t7073 goal := N7073.conclusion
theorem solve7072 : AffineWireTree.Solves t7072 goal := N7072.conclusion
theorem solve7071 : AffineWireTree.Solves t7071 goal := AffineWireTree.combine t7071 l7071 goal solve7072 solve7073
theorem solve7070 : AffineWireTree.Solves t7070 goal := AffineWireTree.combine t7070 l7070 goal solve7071 solve7074
theorem solve7069 : AffineWireTree.Solves t7069 goal := N7069.conclusion
theorem solve7068 : AffineWireTree.Solves t7068 goal := N7068.conclusion
theorem solve7067 : AffineWireTree.Solves t7067 goal := AffineWireTree.combine t7067 l7067 goal solve7068 solve7069
theorem solve7066 : AffineWireTree.Solves t7066 goal := N7066.conclusion
theorem solve7065 : AffineWireTree.Solves t7065 goal := AffineWireTree.combine t7065 l7065 goal solve7066 solve7067
theorem solve7064 : AffineWireTree.Solves t7064 goal := AffineWireTree.combine t7064 l7064 goal solve7065 solve7070
theorem solve7063 : AffineWireTree.Solves t7063 goal := AffineWireTree.combine t7063 l7063 goal solve7064 solve7075
theorem solve7062 : AffineWireTree.Solves t7062 goal := AffineWireTree.combine t7062 l7062 goal solve7063 solve7080
theorem solve7061 : AffineWireTree.Solves t7061 goal := AffineWireTree.combine t7061 l7061 goal solve7062 solve7083
theorem solve7060 : AffineWireTree.Solves t7060 goal := AffineWireTree.combine t7060 l7060 goal solve7061 solve7090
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
    have v6962 : Valid t6962 x := by
      refine push_valid 38 t6680 ⟨negLinear l6680, true⟩ x v6680 ?_
      change 0 < evalLinear (negLinear l6680) x
      rw [evalLinear_neg, e6680]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e6962 : evalLinear l6962 x = signedMass w 3409 := eval_mask w 3409 l6962 (by decide +kernel)
    have v6963 : Valid t6963 x := by
      refine push_valid 38 t6962 ⟨l6962, false⟩ x v6962 ?_
      change 0 ≤ evalLinear l6962 x
      rw [e6962]
      exact hpos 3409 (by decide)
    have e6963 : evalLinear l6963 x = signedMass w 3215 := eval_mask w 3215 l6963 (by decide +kernel)
    have v7059 : Valid t7059 x := by
      refine push_valid 38 t6963 ⟨negLinear l6963, true⟩ x v6963 ?_
      change 0 < evalLinear (negLinear l6963) x
      rw [evalLinear_neg, e6963]
      exact neg_pos.mpr (hneg 3215 (by decide))
    have e7059 : evalLinear l7059 x = signedMass w 7502 := eval_mask w 7502 l7059 (by decide +kernel)
    have v7060 : Valid t7060 x := by
      refine push_valid 38 t7059 ⟨l7059, false⟩ x v7059 ?_
      change 0 ≤ evalLinear l7059 x
      rw [e7059]
      exact hpos 7502 (by decide)
    exact solve7060 x (fun j => hw.nonneg _) (weights_mass w hw) v7060
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
