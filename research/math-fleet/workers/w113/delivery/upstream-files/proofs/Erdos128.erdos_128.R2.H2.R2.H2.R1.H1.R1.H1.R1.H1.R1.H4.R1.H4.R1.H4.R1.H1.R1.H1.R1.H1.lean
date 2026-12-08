import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
def t15749 := AffineClosure.positive t15748 l15748
def l15749 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t15750 := AffineClosure.positive t15749 l15749
def l15750 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t15751 := AffineClosure.positive t15750 l15750
def l15751 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t15752 := AffineClosure.positive t15751 l15751
def l15752 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t15753 := AffineClosure.positive t15752 l15752
def l15753 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t15754 := AffineClosure.positive t15753 l15753
def l15754 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t15755 := AffineClosure.positive t15754 l15754
def l15755 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t15756 := AffineClosure.positive t15755 l15755
def l15756 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t15757 := AffineClosure.positive t15756 l15756
def l15757 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,-1]
def t15758 := AffineClosure.positive t15757 l15757
def t15759 := AffineClosure.negative t15757 l15757
def l15759 : Linear 13 := ![-1,-1,1,-1,-1,-1,-1,1,1,-1,1,1,1]
def t15760 := AffineClosure.positive t15759 l15759
def t15761 := AffineClosure.negative t15759 l15759
def t15762 := AffineClosure.negative t15756 l15756
def t15763 := AffineClosure.negative t15755 l15755
def l15763 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t15764 := AffineClosure.positive t15763 l15763
def l15764 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t15765 := AffineClosure.positive t15764 l15764
def l15765 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t15766 := AffineClosure.positive t15765 l15765
def t15767 := AffineClosure.negative t15765 l15765
def t15768 := AffineClosure.negative t15764 l15764
def l15768 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t15769 := AffineClosure.positive t15768 l15768
def t15770 := AffineClosure.negative t15768 l15768
def l15770 : Linear 13 := ![1,-1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t15771 := AffineClosure.positive t15770 l15770
def t15772 := AffineClosure.negative t15770 l15770
def l15772 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t15773 := AffineClosure.positive t15772 l15772
def t15774 := AffineClosure.negative t15772 l15772
def t15775 := AffineClosure.negative t15763 l15763
def l15775 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t15776 := AffineClosure.positive t15775 l15775
def l15776 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t15777 := AffineClosure.positive t15776 l15776
def t15778 := AffineClosure.negative t15776 l15776
def t15779 := AffineClosure.negative t15775 l15775
def l15779 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t15780 := AffineClosure.positive t15779 l15779
def t15781 := AffineClosure.negative t15779 l15779
def l15781 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t15782 := AffineClosure.positive t15781 l15781
def t15783 := AffineClosure.negative t15781 l15781
def t15784 := AffineClosure.negative t15754 l15754
def l15784 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t15785 := AffineClosure.positive t15784 l15784
def l15785 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t15786 := AffineClosure.positive t15785 l15785
def t15787 := AffineClosure.negative t15785 l15785
def l15787 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t15788 := AffineClosure.positive t15787 l15787
def l15788 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t15789 := AffineClosure.positive t15788 l15788
def l15789 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t15790 := AffineClosure.positive t15789 l15789
def l15790 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t15791 := AffineClosure.positive t15790 l15790
def t15792 := AffineClosure.negative t15790 l15790
def t15793 := AffineClosure.negative t15789 l15789
def l15793 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t15794 := AffineClosure.positive t15793 l15793
def l15794 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t15795 := AffineClosure.positive t15794 l15794
def t15796 := AffineClosure.negative t15794 l15794
def l15796 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t15797 := AffineClosure.positive t15796 l15796
def t15798 := AffineClosure.negative t15796 l15796
def t15799 := AffineClosure.negative t15793 l15793
def t15800 := AffineClosure.negative t15788 l15788
def l15800 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t15801 := AffineClosure.positive t15800 l15800
def t15802 := AffineClosure.negative t15800 l15800
def t15803 := AffineClosure.negative t15787 l15787
def t15804 := AffineClosure.negative t15784 l15784
def l15804 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t15805 := AffineClosure.positive t15804 l15804
def l15805 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t15806 := AffineClosure.positive t15805 l15805
def l15806 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,-1,1,1]
def t15807 := AffineClosure.positive t15806 l15806
def l15807 : Linear 13 := ![-1,-1,1,1,-1,-1,1,1,1,-1,1,1,-1]
def t15808 := AffineClosure.positive t15807 l15807
def t15809 := AffineClosure.negative t15807 l15807
def l15809 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t15810 := AffineClosure.positive t15809 l15809
def t15811 := AffineClosure.negative t15809 l15809
def t15812 := AffineClosure.negative t15806 l15806
def l15812 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t15813 := AffineClosure.positive t15812 l15812
def t15814 := AffineClosure.negative t15812 l15812
def t15815 := AffineClosure.negative t15805 l15805
def l15815 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t15816 := AffineClosure.positive t15815 l15815
def t15817 := AffineClosure.negative t15815 l15815
def l15817 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t15818 := AffineClosure.positive t15817 l15817
def l15818 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t15819 := AffineClosure.positive t15818 l15818
def t15820 := AffineClosure.negative t15818 l15818
def t15821 := AffineClosure.negative t15817 l15817
def t15822 := AffineClosure.negative t15804 l15804
def l15822 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t15823 := AffineClosure.positive t15822 l15822
def l15823 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t15824 := AffineClosure.positive t15823 l15823
def t15825 := AffineClosure.negative t15823 l15823
def l15825 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t15826 := AffineClosure.positive t15825 l15825
def l15826 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,1,-1,-1]
def t15827 := AffineClosure.positive t15826 l15826
def l15827 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,1,-1,1,-1,-1]
def t15828 := AffineClosure.positive t15827 l15827
def l15828 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t15829 := AffineClosure.positive t15828 l15828
def t15830 := AffineClosure.negative t15828 l15828
def t15831 := AffineClosure.negative t15827 l15827
def l15831 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t15832 := AffineClosure.positive t15831 l15831
def l15832 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t15833 := AffineClosure.positive t15832 l15832
def t15834 := AffineClosure.negative t15832 l15832
def t15835 := AffineClosure.negative t15831 l15831
def l15835 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t15836 := AffineClosure.positive t15835 l15835
def t15837 := AffineClosure.negative t15835 l15835
def t15838 := AffineClosure.negative t15826 l15826
def l15838 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t15839 := AffineClosure.positive t15838 l15838
def t15840 := AffineClosure.negative t15838 l15838
def t15841 := AffineClosure.negative t15825 l15825
def l15841 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t15842 := AffineClosure.positive t15841 l15841
def l15842 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t15843 := AffineClosure.positive t15842 l15842
def l15843 : Linear 13 := ![1,1,-1,-1,1,1,-1,-1,-1,1,-1,-1,1]
def t15844 := AffineClosure.positive t15843 l15843
def t15845 := AffineClosure.negative t15843 l15843
def t15846 := AffineClosure.negative t15842 l15842
def l15846 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t15847 := AffineClosure.positive t15846 l15846
def t15848 := AffineClosure.negative t15846 l15846
def t15849 := AffineClosure.negative t15841 l15841
def t15850 := AffineClosure.negative t15822 l15822
def l15850 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t15851 := AffineClosure.positive t15850 l15850
def l15851 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t15852 := AffineClosure.positive t15851 l15851
def l15852 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t15853 := AffineClosure.positive t15852 l15852
def t15854 := AffineClosure.negative t15852 l15852
def l15854 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t15855 := AffineClosure.positive t15854 l15854
def l15855 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t15856 := AffineClosure.positive t15855 l15855
def t15857 := AffineClosure.negative t15855 l15855
def t15858 := AffineClosure.negative t15854 l15854
def t15859 := AffineClosure.negative t15851 l15851
def t15860 := AffineClosure.negative t15850 l15850
def l15860 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t15861 := AffineClosure.positive t15860 l15860
def t15862 := AffineClosure.negative t15860 l15860
def l15862 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t15863 := AffineClosure.positive t15862 l15862
def l15863 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t15864 := AffineClosure.positive t15863 l15863
def l15864 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t15865 := AffineClosure.positive t15864 l15864
def l15865 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t15866 := AffineClosure.positive t15865 l15865
def t15867 := AffineClosure.negative t15865 l15865
def l15867 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t15868 := AffineClosure.positive t15867 l15867
def t15869 := AffineClosure.negative t15867 l15867
def t15870 := AffineClosure.negative t15864 l15864
def t15871 := AffineClosure.negative t15863 l15863
def t15872 := AffineClosure.negative t15862 l15862
end W113Vega13.C00

namespace W113Vega13.C00.N15758
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15758
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15758.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x358eb1e6e3c4db6,0x11012000011,[.raw 2 0x3d77ff5 10 0x13602012c020c020306]⟩,⟨2,0x602042b3a75dac,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x9ffa8dd2276050,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x1e09c6e99c5794,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013602]⟩,⟨2,0x1551e9f457f66be,0x10010001211,[.raw 2 0x3df7f75 25 0x138020a340f30192c0a250a23041d041804131011020d3215]⟩,⟨2,0x362f93e344d6e8,0x1010010000112,[.raw 2 0x1df7fd7 21 0x134020a3605320a2c0a22021d0218061214030f11]⟩,⟨2,0x252366702976c4,0x1010010001112,[.raw 2 0x1df7f57 23 0x131020a36052f052e0a2c0a22021d021806120a0b1413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15758.length) := [(0x1a5e60c8196906d0,1,17),(0x607c5f634ce650,1,29),(0x9a60989ee1708,1,38),(0x4ca82e25514b49e,1,48),(0x8dee47fcfdd0c0,3,24),(0x9b4e5b9597b034,3,40),(0xae4f3d1c1c9b1e,3,41),(0x5d384d8ce32f94,3,42),(0x254584afbbd0c28,9,53),(0x19f9e6cd570b4f54,10,36),(0xd7152a74dde15be,12,44),(0x49c68a9356a00,13,18),(0xd6191c1d29e9e8,13,19),(0xaef7e496e51ca4,13,53),(0x1c26dd870de886e,13,55),(0x49e2b218bd6e85c,13,56),(0x3b7ff194ef358,15,56),(0x1684f3ed2cb7dd8,16,47),(0x18afdda882b9eda,16,52),(0x1efc3a28ac6f898,18,24),(0x284367b44717628,18,35),(0x13a2453f767d2f2,18,43),(0x7f60b69462fb76,18,53),(0x2343405ce6f0c32,18,54),(0x4ea2dbcc041f5e8,19,35),(0x14f9aba248ff114,20,35),(0x2cebd3435658e0,23,54),(0x177282b4ea6d8b4,24,25),(0x6871227b0067fc6,24,53),(0x21e9f8bbcb906f6,24,54),(0x977577000a76be,24,55),(0xc6e34eb9393b88,24,56),(0x7301c3939ace48,25,29),(0xf9ccc2117b40068,25,34),(0x24803d162398e70,25,52),(0x702cd8119bc86d2,25,54),(0x39afe38e4c1fa2,25,56),(0x28c4cb3fab9b548,26,56),(0x68fc5b6246872ee,29,35),(0x1a63ec4d20a40722,29,36),(0xda369ebca53e7,29,39),(0x3faa5d64ecb1d49,29,44),(0x1d43bc324efcf88,29,50),(0x78cd4fe26383e6,29,51),(0x5ab3b94e52e0bb,29,53),(0x14cc2cf93f77ef7,29,54),(0x35213aa054f03f4,29,55),(0x21a1095cbf8a06a,30,56),(0x79834b1c44199d0,32,35),(0x1c6b719d5e58d0,32,36),(0x11865c59953a36c,32,52),(0xac2cc190f84b7c,33,35),(0x1e41a7cff7905320,34,36),(0x7ac8750d265a1e,34,40),(0x122df765045caada,34,50),(0x17b5ada67a650f4a,34,53),(0xeac4ac1f1bcdb7c,34,55),(0x10e6dcd0909c18c0,35,36),(0xb415093be9648c,35,39),(0x20e41ba7a2232,35,42),(0xf8b839da84cc6ec,35,52),(0xf0f70b0f348070,36,39),(0x65ed8e9b81a0d80,36,47),(0xaa889ff156f3a0a,36,49),(0x147f0e2beb6a571c,36,52),(0x1417dad7669da,39,47),(0x380553c4365579,39,52),(0x30d18839bd4cb4,39,53),(0x46024e960a9b87,40,54),(0x6c5aab546336db,41,56),(0xbf335ab0f735732,43,55),(0xedfd2702d297e9,44,49),(0x63155a62e38b47,44,52),(0x704ee48d4e553f,46,54),(0x137f619333faf1d,47,49),(0x4440f1703955e4a,49,52),(0x820e29f88077e6,50,53),(0x6fb2b60a8f9008e,50,54),(0x150c39215a85d3e4,53,54),(0x495625177cd50ae,53,55),(0x52e67ff88c6896e,54,54),(0x132b3b611817000,54,55),(0xaa69603311f6933,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x789b773c201fe4,![1,0,2,0,-1,-2,-2,0,-2,4,-2,3,0])]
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
theorem conclusion : AffineWireTree.Solves t15758 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15758

namespace W113Vega13.C00.N15760
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15760
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15760.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x83151,0x11012000011,[.raw 2 0x3d77ff5 12 0x1360201380131012c020308]⟩,⟨2,50443,0x1001010101112,[.raw 2 0x1f77757 12 0x1380131012e020308012f02]⟩,⟨2,0x1f175,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201380131012e020308]⟩,⟨2,2203,0x1100102111100,[.raw 2 0x17df55f 12 0x1380131012c020308013602]⟩,⟨2,0x1efc8,0x210010000111,[.raw 2 0x3df7fd5 8 0x133020138020304]⟩,⟨2,4411,0x2010010000111,[.raw 2 0x3df7fd5 8 0x134020138020304]⟩,⟨2,89640,0x2010010001111,[.raw 2 0x3df7f55 6 0x13102013802]⟩,⟨2,16042,0x1010010001112,[.raw 2 0x1df7f57 25 0x1310205380a360532052f052e0a2c0a22021d021806121415]⟩,⟨2,46080,0x1110120001100,[.raw 2 0x15dff5f 23 0x1390203040a3605320a2c0a22021d0619021814030f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15760.length) := [(10945,0,0),(22338,0,1),(22119,0,2),(22017,0,3),(22102,0,4),(21777,0,5),(21865,0,6),(22134,0,7),(21748,0,8),(22309,0,9),(21689,0,10),(22306,0,11),(22148,0,12),(10335,1,1),(21478,1,2),(21986,1,3),(21449,1,4),(22780,1,5),(22455,1,6),(21565,1,7),(22674,1,8),(20769,1,9),(23103,1,10),(20740,1,11),(21663,1,12),(0x3a1b2e,1,17),(0x24c54,1,18),(0x445f1,1,24),(0x131c7c,1,35),(0x2f433a,1,44),(0x28ceeb,1,47),(0x1ff74c,1,52),(0x1be9d,1,57),(10885,2,2),(21940,2,3),(21874,2,4),(22245,2,5),(21999,2,6),(21914,2,7),(22270,2,8),(21607,2,9),(22295,2,10),(21538,2,11),(21758,2,12),(10969,3,3),(22030,3,4),(21972,3,5),(22000,3,6),(21930,3,7),(22006,3,8),(21995,3,9),(21967,3,10),(22014,3,11),(21962,3,12),(0x19b10,3,20),(0x271530,3,22),(0x2baa69,3,34),(0xb3bfa4,3,36),(16566,3,41),(0xb879f,3,46),(0x3c788e,3,51),(0x1bdd96,3,52),(10819,4,4),(22356,4,5),(22527,4,6),(21516,4,7),(22170,4,8),(21313,4,9),(22618,4,10),(21515,4,11),(22098,4,12),(10759,5,5),(21572,5,6),(22304,5,7),(21619,5,8),(22736,5,9),(21271,5,10),(22721,5,11),(22026,5,12),(10144,6,6),(23407,6,7),(22182,6,8),(23174,6,9),(20615,6,10),(22104,6,11),(21423,6,12),(10399,7,7),(21856,7,8),(20969,7,9),(23186,7,10),(21795,7,11),(22404,7,12),(0xe56e6,7,54),(10786,8,8),(22458,8,9),(21636,8,10),(22713,8,11),(22322,8,12),(10279,9,9),(23400,9,10),(20956,9,11),(22073,9,12),(10262,10,10),(22865,10,11),(21748,10,12),(10407,11,11),(21525,11,12),(10859,12,12),(52536,13,18),(0x30768,16,49),(19010,18,29),(0x73d27,19,35),(28636,20,25),(0x52273,20,36),(7196,20,50),(0x24081,23,54),(0x1efd7,24,25),(0xc97e2,24,36),(12092,24,46),(0x6b523,24,50),(0x941c5,24,51),(0x691a0,24,54),(0x6f15e,25,29),(0x315b6f,25,34),(0x168252,25,49),(0x1fcf58,25,54),(0x44867f,29,36),(17095,29,39),(0x1253c2,29,50),(0x4d3af,29,51),(63305,29,54),(0x19315,29,55),(85565,29,57),(0x49945,31,35),(53246,31,54),(49424,32,36),(16148,34,39),(0xf7a23,34,44),(0x25f336,34,50),(0x368592,34,53),(0xb1b7c,34,57),(0x88f0e5,35,36),(3829,35,39),(0x13590e,35,44),(0xd8e7c,35,46),(0x486456,35,49),(0x157519,35,50),(0xdd3b2,35,51),(22965,35,55),(0x2c0147,36,49),(0xeec0f,36,53),(0x410660,36,57),(9088,39,52),(0x2fd45,43,51),(0x12a8a1,44,52),(0x17365d,46,56),(0xb0d81,46,57),(50087,47,54),(0xf0a39,49,49),(0xd5c3d,49,50),(0x338b29,49,53),(0x394926,50,54),(0x3e07e,51,56),(0x110811,51,57),(0x261c4,52,55),(0x377735,53,54),(0x265eb,54,54),(12895,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(15516,![1,0,2,0,-1,-2,-2,0,-2,4,-2,3,0]),(62946,![4,-2,-2,0,-1,-1,0,-2,-2,-2,4,4,2]),(1080,![9,-33,-10,0,-18,21,32,-28,12,-40,40,-27,2]),(694,![8,-26,-14,0,1,11,-40,32,26,-1,-9,-34,-27]),(1934,![14,-10,-12,0,11,-15,13,-2,10,15,-20,-24,40])]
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
theorem conclusion : AffineWireTree.Solves t15760 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15760

namespace W113Vega13.C00.N15761
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15761
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15761.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x9b425,0x11012000011,[.raw 2 0x3d77ff5 12 0x1360201380131012c020308]⟩,⟨2,13609,0x1100102111100,[.raw 2 0x17df55f 12 0x1380131012c020308013602]⟩,⟨2,4256,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201380131012e020308]⟩,⟨2,65094,0x110101011002,[.raw 2 0x35ddd7f 12 0x12f02030401380131012e06]⟩,⟨2,37780,0x110110000120,[.raw 2 0x35d7fdf 10 0x1350201390138013106]⟩,⟨2,34419,0x110110001120,[.raw 2 0x35d7f5f 12 0x13502030401390138013406]⟩,⟨2,9413,0x1010010001211,[.raw 2 0x1df7f75 23 0x13102053805360533052e052c0220021d021804110f13]⟩,⟨2,0x1d80f,0x2010010000111,[.raw 2 0x3df7fd5 8 0x134020138020304]⟩,⟨2,38414,0x2010010001111,[.raw 2 0x3df7f55 6 0x13102013802]⟩,⟨2,40229,0x1010010001112,[.raw 2 0x1df7f57 27 0x1310205390a380536053505330a2f0a2e052c021c021806121917]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15761.length) := [(21595,0,0),(44012,0,1),(43902,0,2),(44079,0,3),(43078,0,4),(43991,0,5),(43931,0,6),(44419,0,7),(44159,0,8),(44365,0,9),(44029,0,10),(44189,0,11),(44069,0,12),(22104,1,1),(44679,1,2),(43791,1,3),(44072,1,4),(43604,1,5),(43881,1,6),(43366,1,7),(43460,1,8),(44280,1,9),(43415,1,10),(44241,1,11),(43978,1,12),(22806,2,2),(43849,2,3),(44060,2,4),(43397,2,5),(43973,2,6),(42774,2,7),(43093,2,8),(44748,2,9),(42919,2,10),(44682,2,11),(44111,2,12),(21937,3,3),(44115,3,4),(43829,3,5),(43814,3,6),(43835,3,7),(43826,3,8),(43821,3,9),(43828,3,10),(43841,3,11),(43818,3,12),(0xd4c58,3,27),(0x8d9a9,3,28),(0x788dd,3,46),(0x2d40d0,3,57),(21562,4,4),(44129,4,5),(44165,4,6),(44081,4,7),(44179,4,8),(44067,4,9),(44119,4,10),(44123,4,11),(44107,4,12),(22078,5,5),(44053,5,6),(43827,5,7),(44069,5,8),(43107,5,9),(44350,5,10),(43429,5,11),(43826,5,12),(22097,6,6),(43342,6,7),(43864,6,8),(43217,6,9),(44140,6,10),(43638,6,11),(43922,6,12),(22457,7,7),(44074,7,8),(44033,7,9),(43942,7,10),(43525,7,11),(43587,7,12),(0x212af3,7,49),(22101,8,8),(43135,8,9),(44358,8,10),(43394,8,11),(43686,8,12),(22802,9,9),(42592,9,10),(44678,9,11),(43809,9,12),(0x8bb66,9,25),(0x15a927,9,53),(0x1a8286,9,57),(22384,10,10),(43110,10,11),(43752,10,12),(0x32d2ef,10,36),(22176,11,11),(43889,11,12),(21941,12,12),(0x1a23e,12,51),(0x35daa8,12,57),(0x5be2f,15,49),(0x7cc74,15,52),(0x1f58e,16,24),(0x392a6,16,52),(0xbd5e8,17,52),(0x612d5,17,53),(0x12eb80,17,56),(0x7d33f,17,57),(0x25a72,18,24),(49721,18,29),(21337,18,39),(0x59812,18,52),(0x19c6a,18,56),(42543,20,36),(0x36ab8,20,50),(0x4528c,20,51),(20563,24,51),(1730,24,52),(0x120631,24,53),(0x8b22c,24,54),(0x9eb6a,24,57),(0x314d3,25,29),(0xc29bc,25,34),(0x72b4c,25,35),(0x8082d,25,48),(0x14244a,25,54),(0x3c7e74,29,36),(12010,29,39),(0x9d391,29,44),(0x1a952c,29,50),(0x78161,29,55),(0x43a68,30,49),(79540,31,49),(82914,32,47),(71300,32,53),(0x2f9ac3,34,35),(0x49900f,34,36),(21268,34,38),(23682,34,39),(0x1ebdc8,34,44),(0x170d5c,34,47),(0x1ab74e,34,55),(0x6ceff,35,35),(0x58963d,35,36),(0x94f83,35,47),(0x42351c,35,50),(0x2a8f8d,35,53),(0x16579e,35,54),(0x1f25d4,35,57),(23102,36,38),(61161,36,39),(0x1f93df,36,49),(0x2c865,36,52),(0x1e8a1,36,54),(29885,38,57),(838,39,39),(15042,39,47),(36100,39,51),(24101,39,53),(0x1dc13,43,50),(0x10b0f6,43,51),(92834,43,57),(0x133c42,47,54),(0x642c1,52,55),(0x294831,53,54),(0xaf664,54,54),(0x5257e,56,56),(0x110fa2,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(862,![1,19,40,0,-1,-17,-6,-14,-20,38,-31,25,4]),(3287,![14,-11,-25,0,-1,-10,-25,40,2,29,-12,2,-9])]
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
theorem conclusion : AffineWireTree.Solves t15761 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15761

namespace W113Vega13.C00.N15762
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15762
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15762.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x8c93d14ca9cd5737006ba,0x110010000211,[.raw 2 0x35f7ff5 17 0x133020537052b02210219021804110a0d]⟩,⟨2,0x9a889fe276aa9b3fd7450,0x110010000112,[.raw 2 0x35f7fd7 17 0x133020537052b02210219021804120a0d]⟩,⟨2,0x2f07ab4624b0773ae2aaa,0x11012000011,[.raw 2 0x3d77ff5 10 0x13602012c020c020306]⟩,⟨2,0xbeae33a06b196ddbd93a,0x1010010000211,[.raw 2 0x1df7ff5 33 0x134020537413637321e2e782c01273c23241d0a1c24183c11140b01fa0301d21b]⟩,⟨2,0x8a6f583c8fa143aed0398,0x1010010000112,[.raw 2 0x1df7fd7 21 0x134020a3605320a2c0a22021d0218061214030f11]⟩,⟨2,0x16095d1cc796fc06e32732,0x110210000110,[.raw 2 0x35f7fd7 17 0x135020537052b02210219021804120a0d]⟩,⟨2,0xd0349d06f763f4a361c82,0x21011000011,[.raw 2 0x3f75ff5 12 0x136020137020c020b020408]⟩,⟨2,0x10ae478ee3c6145ff59c6,0x1120100111100,[.raw 2 0x17df55f 12 0x137020c020b020408013602]⟩,⟨2,0x21cbd796d3eb039cc7492,0x120100111100,[.raw 2 0x37df55f 10 0x137020b020406012b02]⟩,⟨2,0x4d14cbb6e3fcc9ac8de2e,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x54f2e09d450211cb3a0b8,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x3bb0ad2fc6d84d43dd9ca,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x81a530b3746be85d6b68a,0x110100201100,[.raw 2 0x35dff5f 24 0x137020b04012a01290128012701261421141a461901af11]⟩,⟨2,0x453d1344247a24d9e1fca,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af110137020b04]⟩,⟨2,0x6c2e5fdb9982372104840,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x9b2016503e4d9f7d9996a,0x10100201100,[.raw 2 0x3ddff5f 15 0x13702193201260c190a130a0b1e0b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15762.length) := [(0x3dc2ec0650956316bbc90,1,30),(0x3151f3edb581e4a6fe3040,1,33),(0x710701629670f7c5a058c,1,38),(0x4aeedd37a1821de0da32a,1,39),(0x4628f1ae493b3f0b94326,1,42),(0x32be285131b3d9dfabab4,3,40),(0xae83896ba590b37ac49c4,13,18),(0x7304426cd6f367b745a14,13,19),(0xbe2548472a9886a465d4,13,29),(0x1f14c3e9e11e0e1b000744,13,31),(0x77c285192ebfdbe07273a,13,46),(0x8ff575daa65e742f9b374,15,24),(0xd2d16a31cffd67306dd30,15,36),(0x19177fdf58d538c1eacd62,15,49),(0x15543149502e9f0107c62,15,52),(0x3420f00f13bee9e5feba0,15,55),(0x192ee9c97bc30333d2918,16,33),(0x54def4562eaac3ea9a3e8,17,17),(0x9eb4363c823d60efc4394,17,32),(0x1f602f47569f8364698ec,17,39),(0x12a571dbcce7aed3c56368,18,18),(0x1aa956e6b85c511012c1a,19,52),(0x175ab8192009fd99ec591a,20,50),(0x127ee278ae3b8ff9c512a,20,53),(0x18a6e3a0336480675cf4,21,25),(0x314b1ae346ccc6210a63e,22,46),(0x1101471398b58fd231f11a,22,50),(0x45f5beb999670ee496d8c,23,24),(0xf52a04851909facb7782,23,49),(0x7e9e22bc9aae09a4cbf0a,23,54),(0x4f820eb400727b5aeb618,24,24),(0x13aee23b9b24cd74659eb0,24,25),(0x124a68d2fc2ef4e5e310,24,30),(0x1a58f42f95ed301eb607c,24,32),(0x4fc39658e84e01636290,24,38),(0x56a05740e7431c96900ee,24,53),(0x22b9c21ba9ff406e74791e,24,54),(0x7382dfa482c484592130,25,25),(0x1107c3cd49a309825e1574,25,26),(0xdf0c2cd74a148fd012d8c,25,54),(0x14c98e3770621ddde632c,26,26),(0xa90067f6a3851ffa75bc0,26,33),(0x1b0d0e64bc623ca82c77a,26,39),(0x5583e0470271691b19c6e,26,49),(0x40023294ea7d9cc332272,26,50),(0x2b1c720bfd7ede420d6e54,26,51),(0x18a18aa8a461120a201cc8,26,53),(0x1a529ead85d77614ab158,27,29),(0x91408d513d295fdd4d98c,27,54),(0x4e47106e208176a9372c8,29,31),(0x2676741da11f285f42ea,29,39),(0x1b81411ae4229124fedb0,29,40),(0x173608feefe873da033a,29,41),(0x186e9a0a1f7a0477aaddc8,29,53),(0xdd32e6cb7c5b904f93858,30,52),(0x163589ee77832a18cfe6a2,30,53),(0x13ebdbe46288da4ec27d96,30,55),(0x4bba1d3348c9bf492fda2,31,49),(0x2781d7b88d5c9f6824ee62,31,55),(0xbf32e390a624d953c28d6,32,44),(0xc8d2be38dcf95a4c107f6,33,49),(0x40ebe464ebec90a1bb8fc,33,52),(0xe6b9756e74293666af0c8,33,53),(0x2ede75472138f30a12243,38,49),(0x25bee3030835a19a54ac6,38,53),(0x156552b2da7d55ce240a3,38,55),(0xff221742f46ff1e21d6f,39,44),(0x170c381c822ef9ecac788,39,46),(0x5a930550411d9b1eb652,39,51),(0x229b81af9091d8e2e7bfe,39,54),(0x536d2e5b7f0ca4164aa2,40,49),(0x83c95e78df4558ac2fbfe,40,55),(0x17b3de5143d114d9e918,41,52),(0x349aa9be500708315d87d,42,52),(0x252380cf03bcbed8060de8,53,53),(0x3c2ea2d6e286132338855a,54,54)]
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
theorem conclusion : AffineWireTree.Solves t15762 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15762

namespace W113Vega13.C00.N15766
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15766
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15766.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,93625,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1dead,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x347f6,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13402012c0209020306]⟩,⟨2,85349,0x1010010001211,[.raw 2 0x1df7f75 8 0x13102012c020904]⟩,⟨2,9550,0x1010010000102,[.raw 2 0x1df7fdf 19 0x138020536052e021e041d0219021214030a0f]⟩,⟨2,0x2a085,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,22711,0x1021010101110,[.raw 2 0x1f77757 8 0x139020904012f02]⟩,⟨2,76463,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,0x31747,0x110120001110,[.raw 2 0x35dff57 19 0x1350203040537052b02200419021802120a0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15766.length) := [(22874,0,0),(46036,0,1),(46290,0,2),(45982,0,3),(46274,0,4),(45929,0,5),(46374,0,6),(46383,0,7),(45665,0,8),(46041,0,9),(45676,0,10),(46140,0,11),(45732,0,12),(23096,1,1),(46373,1,2),(45955,1,3),(45986,1,4),(45742,1,5),(45482,1,6),(45546,1,7),(45731,1,8),(46331,1,9),(45410,1,10),(0x62792a,1,11),(0x529d7,1,12),(0xb42a9,1,54),(23112,2,2),(45981,2,3),(45730,2,4),(45561,2,5),(45197,2,6),(45073,2,7),(45931,2,8),(46238,2,9),(45595,2,10),(46999,2,11),(47133,2,12),(22986,3,3),(46000,3,4),(45964,3,5),(45965,3,6),(45993,3,7),(46003,3,8),(46000,3,9),(45984,3,10),(45995,3,11),(46005,3,12),(0x9c688,3,13),(0x1bb0bc,3,15),(0x91577,3,22),(0xf7f84,3,29),(0x39e0f,3,32),(0x25e54a,3,37),(6141,3,40),(0x1833e2,3,54),(0x3593a0,3,56),(0x277d20,3,57),(22791,4,4),(46112,4,5),(45290,4,6),(44987,4,7),(46334,4,8),(46035,4,9),(46222,4,10),(46488,4,11),(46414,4,12),(152,4,39),(23117,5,5),(46680,5,6),(46726,5,7),(46147,5,8),(45600,5,9),(46560,5,10),(44736,5,11),(45052,5,12),(22424,6,6),(44762,6,7),(46791,6,8),(46081,6,9),(46764,6,10),(46092,6,11),(46025,6,12),(0x810dd,6,57),(22306,7,7),(46928,7,8),(46047,7,9),(46998,7,10),(46028,7,11),(46138,7,12),(22975,8,8),(45751,8,9),(46141,8,10),(45169,8,11),(45091,8,12),(22961,9,9),(45749,9,10),(46037,9,11),(46416,9,12),(23243,10,10),(44812,10,11),(44609,10,12),(23446,11,11),(47283,11,12),(23601,12,12),(0x223ce,13,25),(0x7b3ba,13,36),(0x5cade,13,46),(0x2e854,16,53),(0x1b966,17,25),(20074,17,39),(0x990e2,17,53),(0x3455d,18,53),(0x19cf7,18,56),(0x32404,19,56),(0x77fd2,20,53),(0x1d968,24,25),(0x63519,24,35),(7900,24,39),(65664,24,44),(0x295b4,24,53),(0x3ff2c,25,29),(0x54d91,25,48),(0x5e644,25,52),(0x2f3e1,25,54),(39965,25,56),(0xc8d55,25,57),(10666,26,39),(71735,29,30),(0xbed5f,29,35),(0x5f5f9,29,36),(12665,29,39),(0x28b62,29,47),(0x11c015,29,53),(0x2b802,31,57),(16742,32,32),(12079,32,39),(63240,32,46),(0x4a4bf,34,55),(0x19543a,34,56),(1942,35,39),(0x7cb07,35,43),(0x92093,35,46),(0x1e1d5,36,49),(0x15ce04,36,56),(91620,36,57),(2991,38,46),(13115,39,50),(19339,39,53),(1832,39,55),(66040,39,57),(0xab580,43,43),(0xf29f6,43,55),(0x132a2d,44,57),(0x1edcc6,46,57),(0x166240,47,53),(0x9a34c,49,49),(0x8fae1,49,55),(18164,50,50),(3271,50,52),(0x42212,51,55),(0x6ca1a,53,53),(0xc5197,53,54),(0xc7b50,53,55),(0xcaefe,53,56),(0x402cc,54,54),(0xecd68,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(899,![3,21,25,0,6,-26,-10,-12,-18,9,-31,38,40]),(9780,![1,-1,-2,0,-2,1,-4,-4,2,0,2,1,1]),(341,![12,-7,-17,0,-22,13,-35,-40,20,4,17,13,13]),(330,![33,32,-9,0,-6,-35,11,-8,1,-33,20,-40,26]),(23011,![3,2,-3,0,3,-2,-1,0,1,3,-1,1,-4])]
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
theorem conclusion : AffineWireTree.Solves t15766 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15766

namespace W113Vega13.C00.N15767
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15767
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15767.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x199e9,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,20946,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩,⟨2,9343,0x1021011000011,[.raw 2 0x1f75ff5 23 0x12b020538053605350a230a220420041d021814030f13]⟩,⟨2,79126,0x211011000011,[.raw 2 0x3d75ff5 14 0x1390135012b022302030a013602]⟩,⟨2,0x1b166,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,57807,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,0x18860,0x1010210101110,[.raw 2 0x1df7757 17 0x5310a2402200219041402100f0d013902]⟩,⟨2,5947,0x210110000110,[.raw 2 0x3dd7fd7 12 0x1350201390223020c020308]⟩,⟨2,0x2c2e5,0x110120001110,[.raw 2 0x35dff57 25 0x13502030405391938143701260a23081c24190a1708115f13]⟩,⟨2,0x198e1,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,88161,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x1f718,0x1010010000211,[.raw 2 0x1df7ff5 21 0x1340205390535052e0420021904110a0914030f11]⟩,⟨2,7905,0x1010010001211,[.raw 2 0x1df7f75 8 0x13102012c020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15767.length) := [(4135,0,0),(7138,0,1),(7827,0,2),(7551,0,3),(8446,0,4),(7848,0,5),(7446,0,6),(7391,0,7),(7656,0,8),(7392,0,9),(7430,0,10),(7203,0,11),(7325,0,12),(3241,1,1),(8489,1,2),(7751,1,3),(7884,1,4),(8140,1,5),(7092,1,6),(7027,1,7),(8180,1,8),(7388,1,9),(7218,1,10),(8249,1,11),(7949,1,12),(0x1066fa,1,17),(0x1f872,1,39),(0x3adb8d,1,44),(0x3df20e,1,50),(0x4a60d3,1,54),(0x5d51f,1,55),(0x14d23b,1,57),(3612,2,2),(7775,2,3),(7449,2,4),(7308,2,5),(7702,2,6),(8071,2,7),(7398,2,8),(7990,2,9),(7710,2,10),(8189,2,11),(8221,2,12),(3857,3,3),(7542,3,4),(7747,3,5),(7742,3,6),(7702,3,7),(7775,3,8),(7719,3,9),(7736,3,10),(7776,3,11),(7714,3,12),(0x1a5395,3,15),(0xf42dd,3,20),(0x72380,3,26),(0x125bd1,3,28),(0x2318d6,3,34),(0x18abb,3,38),(0x33c9d9,3,48),(4188,4,4),(7508,4,5),(7304,4,6),(7723,4,7),(7323,4,8),(7621,4,9),(7292,4,10),(7713,4,11),(7863,4,12),(3734,5,5),(7915,5,6),(7902,5,7),(7553,5,8),(7868,5,9),(7939,5,10),(7800,5,11),(7719,5,12),(4096,6,6),(7483,6,7),(7948,6,8),(7676,6,9),(8409,6,10),(7442,6,11),(6965,6,12),(3661,7,7),(7985,7,8),(7545,7,9),(7602,7,10),(7997,7,11),(7696,7,12),(3774,8,8),(7941,8,9),(7972,8,10),(7841,8,11),(7796,8,12),(3804,9,9),(7695,9,10),(7678,9,11),(7639,9,12),(4266,10,10),(7071,10,11),(6752,10,12),(3828,11,11),(8341,11,12),(4359,12,12),(0x3120b,13,46),(0x5e2f9,15,53),(0x85e12,16,56),(21219,17,53),(0x412c7,19,56),(8637,20,39),(65019,20,44),(0x8dde0,20,53),(0x34fdd,20,56),(0x36cd8,20,57),(33995,21,56),(0x33387,22,53),(0x27a25,23,35),(0xacd17,24,25),(0x92f4a,24,35),(0xb746f,24,36),(82084,24,44),(0x69cde,24,46),(8271,24,53),(0x19a04,24,55),(0xcc47e,25,29),(4269,25,32),(0x2efe2d,25,35),(31708,25,39),(0x15f1dd,25,49),(0xa73fd,25,52),(38726,26,39),(0x7a2fc,26,56),(0x2a40e,28,53),(0x89865,29,36),(0x6b92f,29,46),(0xfc8a3,29,53),(39827,30,35),(5018,30,39),(0x46b82,30,56),(0x4a292,31,35),(0x29c62,31,56),(35734,32,46),(0x26aae,32,53),(8619,34,39),(0xbcc8c,35,36),(19883,35,39),(0x15c2e6,35,44),(0x2ede75,35,46),(0x25dc2,35,54),(0x4d658,36,43),(9873,38,53),(1925,39,39),(39476,39,44),(16051,39,46),(12231,39,52),(0x55d34,44,52),(0x4587b,46,49),(0x22afc,46,54),(0x4d851,46,56),(0xc031d,49,51),(0x9b287,49,52),(0x1e739,50,52),(0x7fc8e,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(5570,![14,40,-21,0,-4,-14,12,20,-14,10,6,-9,4]),(27925,![0,0,1,0,0,0,4,0,0,-1,2,-4,-4]),(517,![20,-9,-40,0,-20,-16,15,-5,-16,14,39,31,-14]),(831,![9,-14,-20,0,-14,-1,29,-3,-1,4,40,-15,-38]),(1906,![1,2,4,0,-1,-1,0,-3,-1,2,0,-1,-1])]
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
theorem conclusion : AffineWireTree.Solves t15767 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15767

namespace W113Vega13.C00.N15769
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15769
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15769.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2f28bb9c3865418e448,0x211011000011,[.raw 2 0x3d75ff5 10 0x1380137012b06013602]⟩,⟨2,0x5bc68540770a947e754,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013602]⟩,⟨2,0x15b89c52507cec4bfbc9,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x3c5d61487654c4ae303,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩,⟨2,0x3b0737e6b5ad4b9efd4,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12b020a3905370f360220041d021c02180a0a1411]⟩,⟨2,0x2fdd8c8b6f883ace728a,0x1010010000211,[.raw 2 0x1df7ff5 23 0x1340205380537052e0220021d021804110a060a030f13]⟩,⟨2,0x1a8947390c7610c55c22,0x1010010001211,[.raw 2 0x1df7f75 8 0x13102012c020904]⟩,⟨2,0x3a2bedd1649dd2e5110,0x1010010000112,[.raw 2 0x1df7fd7 21 0x1340205380537052e0220021d021704120a030f11]⟩,⟨2,0xaaa02370d05c9ae6626,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x2a309e2147973c4409e6,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x36bc6bc841eb8fb4f3f0,0x120101010001,[.raw 2 0x37dddfd 10 0x12f020139020c020906]⟩,⟨2,0x1bedf9c4a75dc1d3aac,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,0x18b23958576132435c7d,0x110120000110,[.raw 2 0x35dffd7 19 0x135020537052b022004190218021214030a0f]⟩,⟨2,0x26202c00c0b39fe956bb,0x110120001110,[.raw 2 0x35dff57 19 0x1350203040537052b02200419021802120a0d]⟩,⟨2,0x4a49fb793eff26290be,0x210010000101,[.raw 2 0x3df7fdd 8 0x137020138020c04]⟩,⟨2,0xd43a9fef8e588e61f3a,0x110020000101,[.raw 2 0x35fffdd 23 0x1370205390a380a2b1424021904180211020d0a030f13]⟩,⟨2,0x381efa61c9d070101d38,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1360201380137012b06]⟩,⟨2,0xf4e669da53889dd3e84,0x10010201110,[.raw 2 0x3df7f57 30 0x139024b3719307d2f022a0328322214191e1814155a1332123211039019]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15769.length) := [(0x282e47e08982fb4d0752,3,38),(0x16b2d8a291e73e9273cb,3,40),(0x97ed626a016cda61d56,3,41),(0xb88fedcc691d1647848,3,42),(0x130dc44d6e8a36624c54,13,25),(0x24844c289baf7781fb98,13,31),(0x9271854d0396b31af58,13,33),(0x3bdd52545de12ed73e8,13,50),(0x73ddf95c9c72196eebee,13,55),(0x62a2e18d5bf9a69b5710,17,25),(0x16a6c0e84f44fb652b08,17,39),(0x3d5b62cbcee4fc215e4,17,52),(0xc43f05e4167eba378b14,19,52),(0x44e2035dc30368430808,19,54),(0x98011802496e14189c58,20,55),(0x66259a5e429a3e124cd4,21,57),(0xcb7d31086f7f159c99c,22,25),(0x373b7bcb7169319ed48,23,24),(0x1ab0e6387a96348f4d08,23,29),(0x50d6e1ca98c0ef11c264,23,43),(0x79a149cf64af00b6e82c,23,57),(0xb64e43d205c2c9e4960,24,24),(0xdd685cf75211c99dc34,24,30),(0xaf3b3124d85c7b61e8,24,39),(0x2d2772e89a2b8cc5752,24,40),(0x25008f53af96a5777be,24,41),(0x23a6498ac225820d8fa,24,42),(0x530600ce871ccc7a89e,24,46),(0x340af3af336df81d1516,24,57),(0x23dee91faa920e94d012,25,25),(0x1c98ffc11b2b85d4471a,25,26),(0x435d870bdab338586cdc,25,29),(0x7097545ebc8c4422db0,25,32),(0x5faef337cffb7bb585d,25,43),(0x8d2e19ad08a9a04935b1,25,48),(0x1ba185aa26ddb11c5226,25,52),(0x84c9db28d5a449b31224,26,49),(0x401dba3180ae350c215c,26,54),(0x1ba70ddbe42110c0fc4e,26,57),(0x1ccccd7dbd554bd17ea4,27,55),(0x1817398503a9ce2fa008,29,31),(0x227c550758fb12aab08,29,38),(0x7937ec0974e883ed376,29,39),(0x31420a2a3142dbcdd7c2,29,47),(0x121c5e9d73cac561fd522,29,53),(0x4f4d876868882baaf1ba,29,55),(0xea4535bcaa78626f6970,29,56),(0x9355ac610da40e29bf7e,30,57),(0x3379666fb2013d50ca8a,31,49),(0x5e67dd836aceb9c2834a,31,52),(0x4c75a940056de00f56b4,31,54),(0x28e7e99f7fe14657544,31,55),(0x1d767c1d6f5165a8ce8,32,36),(0xa8fe4df41bdf3c8e5d2,32,57),(0x211d1592630f73eded08,36,38),(0x38e0a5b3c3845ad92d2,38,44),(0xc381378d06f3c25c1e,38,53),(0xc812383e931337bf9a8,38,56),(0x186e45cc35d2fb4238,39,39),(0x1bfd4afcb10e0260f08c,39,46),(0x1f5c02e40255fbe69d2a,39,49),(0xecbfdfbaa92ae3e60ec,39,53),(0x5e35d2b9d7b40679ad8,39,54),(0x50457e8c7fc8ece5080,40,43),(0x27a179e8a100b7c273e,40,46),(0x9f9e3bbcc40aee6687,40,55),(0xa32b1c4623756ec24c9,42,57),(0x1df3b16efdf9de6c8678,44,52),(0xeabf7d30d4f4f85af008,46,54),(0x5a77453e1b62624451ee,49,50),(0x9a0135daa672c453c800,50,55),(0x3dec4e7b7b911f1fd50e,53,53),(0x1836d833191849644fb30,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t15769 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15769

namespace W113Vega13.C00.N15771
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15771
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15771.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x3e744ccd1b2977fb1c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013602]⟩,⟨2,0xc4af453979154e364,0x111021000011,[.raw 2 0x357dff5 25 0x1380137012b06053a0536053505310220041904180a030a11]⟩,⟨2,0x1b66d0ea9d891add08,0x111021001011,[.raw 2 0x357df75 25 0x1380137012b020308053a0536053505340220041904180a0f]⟩,⟨2,0xb741a6462b3dfb272,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x120ec7e8a609647e24,0x211011000011,[.raw 2 0x3d75ff5 10 0x1380137012b06013602]⟩,⟨2,0x637f7636cf50546046,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x24a374f7c7ef289f42,0x120100110100,[.raw 2 0x37df5df 23 0x53a05360535053414230220041d04180a11012b020304]⟩,⟨2,0x6c71c93833c66c866,0x110201000001,[.raw 2 0x35fdffd 30 0x13a021938193501271e21141a1419341814140a130a100a0d0a01019b19]⟩,⟨2,0x4eb2874ebb0176b950,0x110201000011,[.raw 2 0x35fdff5 24 0x13a020104012a01290128012701261421141a461801af11]⟩,⟨2,0x891a21b6abf766da4,0x1011010001211,[.raw 2 0x1d77f75 8 0x130020304012c02]⟩,⟨2,0x1b855d0e6c8b478002,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1360201380137012b06]⟩,⟨2,0x1af58d87dfe77ac956,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,0x2c50d749a7a2b25ec0,0x1000210111100,[.raw 2 0x1ff755f 25 0x53a0536053505310220041904180a030a11013a0138013006]⟩,⟨2,0x291d276305736c2e9e,0x1001010111102,[.raw 2 0x1f7755f 19 0x537052b0220041a021802120a0d013a020104]⟩,⟨2,0x9db57f46b070ca424,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af11013a020104]⟩,⟨2,0x4e710978609109bacc,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x1ff4a76086441778d4,0x210110001110,[.raw 2 0x3dd7f57 10 0x1350203040139022304]⟩,⟨2,0x1a23d59523207e5d56,0x110120001110,[.raw 2 0x35dff57 19 0x1350203040537052b02200419021802120a0d]⟩,⟨2,0x2e2f5f7391a199f274,0x1010010001211,[.raw 2 0x1df7f75 8 0x13102012c020904]⟩,⟨2,0x600cebba99f10b86c,0x210010000101,[.raw 2 0x3df7fdd 8 0x137020138020c04]⟩,⟨2,0x1963332eae936ecdd0,0x1010020000111,[.raw 2 0x1dfffd5 23 0x13402193a1e380a3705350f3201260c190a181e031e13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15771.length) := [(0x80a400c4ef99b339b8,3,38),(0x43355013d9dc1d227e,3,41),(0x1874782d6b846c620,6,39),(0x2a7c6ced4aedadf50,13,18),(0x50992043b332300bb4,13,26),(0x8efaf2af862bdd92c,13,34),(0x32137a8b9ee790fcd2,13,54),(0x7719c15dce6c7c4c2e,13,56),(0x4ba25895d576f52170,13,57),(0x5ab989661f2d9d431a,14,49),(0xc3247b84e8bcb74296,15,53),(0x41886b19a5a1a16b44,16,53),(0x25a334706140995840,17,17),(0xc96b4d274f413a210,17,39),(0x164404d0cd18be0bbca,17,52),(0x2025b285cd59af86e44,17,56),(0x3660b968b3b9d3aa38,18,52),(0x66b3e352769fb6380,20,24),(0x4b3b1aab5c5ca357dc,20,25),(0x95b959d6ba4565e580,20,32),(0x852a4bcf752445ecaa,20,53),(0x2a98b4b4c7ef59d010,22,25),(0x1e792fb9dabe514462c,23,35),(0x101e494b86a3236a9e,23,52),(0xed1eba4d583bfa2ec,23,58),(0x8622d9c86eb58535e4,24,24),(0x4f85888df9be9bd12,24,38),(0xa8893dce464396962,24,39),(0x9566af746ab61ec04,24,40),(0x2f6983470739a700be,24,53),(0xeacaab005a63a29346,24,58),(0x1402e536df0734dcb0c,25,29),(0x31129d94e9fcff9a7c,25,32),(0x1095be3c2fb90f3d6c,25,38),(0x133da99ab1b2ecb263e,25,52),(0x1706b1c0836d14dc02,25,54),(0x1f63efa943332149198,26,35),(0x2028ca71a2247050116,29,53),(0xd8c00508320729a5d8,29,56),(0x2f66d0aff38e822914c,29,58),(0x4a2db01882005023c4,30,35),(0xbc300631e642feb940,31,35),(0xdfcc07779e717ea33e,31,49),(0x125025e1376289ef7f4,32,35),(0x5bb5c3f11acebcefa,32,39),(0x272b9bf03bc5167d0,32,49),(0x10f2dc566a2cdf5e9a,32,58),(0x904e9ce0db442bfdc,33,39),(0x614d7dae6bcfb3fb44,33,49),(0x14ce4d597f7760fcbda,33,58),(0x89359d9089b343c04,35,38),(0x28457239d52356d36e,35,42),(0x1906fc14998cf4d61,38,49),(0xc3379295322787a88,38,53),(0x14fbc4216d6dd7898c,38,56),(0x381282688e43c47974,38,58),(0x3bfbcf656be4bd6e1c,39,43),(0x9c64f03050d2754eb,39,44),(0x1ecebe6df225ba190f,39,46),(0xb4cd5a5706309cc92,39,49),(0x27c7641a0f8cfd530f,39,55),(0x140864de8fdd0323a8,40,49),(0xf8ce37615da63fc5,40,53),(0x1181479990da70faec,40,58),(0x1c4f9f19c121affb7,41,58),(0xe6bb5e4ec424a59e6,42,52),(0x294f8810ff08beb0bd,43,43),(0xe32dc61dc463ea7e4c,50,50),(0x9206a9faf7ddb88252,53,56),(0x245ce44949aa2336a9f,54,54),(0xdf46f35068de456d0,55,56)]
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
theorem conclusion : AffineWireTree.Solves t15771 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15771

namespace W113Vega13.C00.N15773
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15773
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15773.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x360a2dabb32225f4c65da,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x8b698d0b7017167dfe26,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013602]⟩,⟨2,0x6492eec568ba7b706d3e8,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x1d6fc05d4a0c0ee8ccb26,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x3f21de767ed03e437fc02,0x211011000011,[.raw 2 0x3d75ff5 10 0x1380137012b06013602]⟩,⟨2,0x5f36ecb33595a99e1c00e,0x110021000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x3453350ef7b95cdd13144,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x48c211539dc11ebf1a62e,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x340ecd08ab9f5f25c136c,0x110101020001,[.raw 2 0x35ddffd 6 0x12f02013a02]⟩,⟨2,0x1317d63f48acf6152466c,0x110120001110,[.raw 2 0x35dff57 19 0x1350203040537052b02200419021802120a0d]⟩,⟨2,0x171fe0c7704d73fb33728,0x210010101110,[.raw 2 0x3df7757 10 0x1350223020306013902]⟩,⟨2,0xd7d5333b86bc83447108,0x1010010000211,[.raw 2 0x1df7ff5 23 0x1340205380537052e0220021d021804110a060a030f13]⟩,⟨2,0x17a5b1882eb797baa2100,0x1010010001211,[.raw 2 0x1df7f75 8 0x13102012c020904]⟩,⟨2,0x9af6538ca50d19455ea6,0x1010020000111,[.raw 2 0x1dfffd5 15 0x134020f3b0538021c061802110a0b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15773.length) := [(0x4a34c2df1c1e2eba4bda68,1,17),(0x1e676cbac21d8c4b53ec6,3,38),(0x22300019374b19870e194,3,40),(0xb125dd71370007dd5aac2,13,46),(0x7fba75425ce8efa4c2e9a,13,49),(0x110d5b0aeee2ab13e734c0,13,56),(0xe6cbda5315f15037fba58,13,57),(0xed5399af3e9f6e27dac98,13,59),(0x76e4c61e8150be4acec0,14,49),(0xd9c7d4fd52484d2b04466,14,52),(0x4f45216057872183a125e,15,59),(0xc9b283375c94e651557de,16,49),(0x97f4acb9d2cf111fd262,17,39),(0x38f3bc396749a3abfa2cc,17,56),(0x31b56b7302c7c339d3e85c,18,35),(0x65ad7fa50f8a62604b5c,18,39),(0x8e79e10b0537cf5c1bdc0,19,52),(0x41c2eaf97dcaec08f1880,20,20),(0x7fb926e1db096205d7fcc,20,24),(0x259554eb38b14853c14398,20,59),(0x815849fbb2a668c50ea,21,39),(0xb30291efc7d224cf8d642,22,59),(0x25ca171627981fb6af980,24,24),(0x3d4073d0b24efb60e1e78,24,29),(0x2060006f7e0418da737f34,24,34),(0x2092a992a5fe3207c368c,24,56),(0x15eae30cac9c1b4626ddb6,25,52),(0x1159aff32d6954dc95c1a,25,53),(0x2852662a1c8673246b202,25,55),(0x9f516875c51bba517b47e,25,58),(0x14d0e5b676d1ffc51baf96,26,49),(0x9f521e13b8494e70aed6,27,43),(0xdee81fd4a865dfd22770,29,29),(0x359bb910743b6e984e81fc,29,36),(0xc31e23fc1c6e558824c6,29,39),(0x5e057d1b24ae7ce54efe4,29,46),(0x1f01961a5c2162af6d654,29,53),(0x8c17150b36d91821c0104,29,56),(0x8f17189a29913b48a0be4,29,57),(0x1289f0c3a646d72790180c,29,59),(0x19510806a135e68e9c738,30,52),(0x9fbd8eaa9a8023809808,30,59),(0x6c8945f2cbbe079ed5e90,31,35),(0x9cd208cdf6d434b7cb618,32,35),(0xa1c137841197b08114bf0,32,36),(0xa6affeca2a857cff430c,32,39),(0x72720b666c1ec1ff9c1ce,32,46),(0x901170e478f860e3bb600,32,49),(0x77bfa3e997c7392dacd84,32,52),(0x7b40493feb6b923a24316,32,59),(0x6a73be5a1e2447d2edbb8,33,52),(0x546ced5b187590d6a4b6,34,40),(0x1014f26491a07aa574f5a4,34,47),(0x2b7fcbb1a056d062b14084,34,55),(0x3aca22bd96f67677d6b04,35,39),(0x32e81b00c537cd80177164,35,44),(0x5dcdf76651625c15e7a15e,35,46),(0x25887d3cd1a8a0c829bbc,36,38),(0x16c73ebf804c9d0b342bea,36,53),(0x85e7a765809c464221aa,38,56),(0x16176a0d1bdf812adda,39,39),(0x230fbe14e8c7fbfeb43,39,42),(0xd4911df24f7bf84ebbac,39,46),(0x251c77237e2f1f28cc0b2,39,52),(0x3e97f9007c390b4df5b3,39,55),(0x1f7939f82bbbb16c55c2e,40,43),(0x11ed3751a93eedd569338a,43,46),(0xaff863dea2c83715b33ce,43,55),(0x4ec73af33594250d8e892,46,53),(0x341296a28afb3024229c5a,46,58),(0x18280ed499fc7bd69f7886,49,54),(0x2305530fbe746d97cc979c,50,59),(0x158426f38cf444a08c450,53,53),(0x3211fbd20d4426886886e,53,56),(0x12a3882ef47f8f0fcd4ba3,54,54),(0xf692515336103eb77e53,56,58),(0x38f57eae9a0caab4030fa,57,58),(0x5e6722699306fa5bef358,59,59)]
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
theorem conclusion : AffineWireTree.Solves t15773 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15773

namespace W113Vega13.C00.N15774
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15774
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15774.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,44096,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013602]⟩,⟨2,1530,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,96476,0x1021010100110,[.raw 2 0x1f777d7 14 0x13b0135012b022308012f020304]⟩,⟨2,85150,0x1021011000011,[.raw 2 0x1f75ff5 14 0x12b02013b0135012f022302030a]⟩,⟨2,48686,0x1021011001011,[.raw 2 0x1f75f75 14 0x12b020304013b0135012f022308]⟩,⟨2,71176,0x110120001110,[.raw 2 0x35dff57 19 0x1350203040537052b02200419021802120a0d]⟩,⟨2,0x282e0,0x110101010002,[.raw 2 0x35dddff 29 0x12f02053b0a3a0f39053628312d2e01270a230a220419081232034119]⟩,⟨2,21619,0x211011000011,[.raw 2 0x3d75ff5 10 0x1380137012b06013602]⟩,⟨2,35365,0x120101010001,[.raw 2 0x37dddfd 14 0x12f02013b0135012b022302030a]⟩,⟨2,4164,0x210110000110,[.raw 2 0x3dd7fd7 10 0x1350201390223020306]⟩,⟨2,80507,0x110120000110,[.raw 2 0x35dffd7 19 0x135020537052b022004190218021214030a0f]⟩,⟨2,0x24fee,0x110010000211,[.raw 2 0x35f7ff5 8 0x13302013b020604]⟩,⟨2,40319,0x110010001211,[.raw 2 0x35f7f75 10 0x13202013b012c012b06]⟩,⟨2,53986,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,97478,0x1001010100112,[.raw 2 0x1f777d7 29 0x53b0f3905361e34232e01270a230a22041a041904123717012f020304]⟩,⟨2,3338,0x1010010000211,[.raw 2 0x1df7ff5 23 0x1340205380537052e0220021d021804110a060a030f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15774.length) := [(5338,0,0),(12611,0,1),(13619,0,2),(12583,0,3),(11272,0,4),(13402,0,5),(12305,0,6),(12366,0,7),(12662,0,8),(12215,0,9),(12015,0,10),(12158,0,11),(13033,0,12),(6302,1,1),(12566,1,2),(12192,1,3),(12541,1,4),(12087,1,5),(12600,1,6),(11869,1,7),(12079,1,8),(12134,1,9),(12104,1,10),(12543,1,11),(12416,1,12),(0x15e526,1,55),(0x1281d6,1,58),(5668,2,2),(12229,2,3),(12687,2,4),(10984,2,5),(12908,2,6),(12144,2,7),(11859,2,8),(12545,2,9),(12657,2,10),(13232,2,11),(11891,2,12),(6124,3,3),(12648,3,4),(12229,3,5),(12231,3,6),(12214,3,7),(12252,3,8),(12261,3,9),(12244,3,10),(12253,3,11),(12245,3,12),(0x7936a,3,15),(12158,3,30),(34257,3,32),(93196,3,36),(5623,4,4),(12682,4,5),(12525,4,6),(12676,4,7),(12590,4,8),(12573,4,9),(12521,4,10),(12590,4,11),(12621,4,12),(5725,5,5),(12482,5,6),(12636,5,7),(12200,5,8),(12582,5,9),(13012,5,10),(12475,5,11),(11625,5,12),(6399,6,6),(11741,6,7),(12224,6,8),(11892,6,9),(12050,6,10),(12119,6,11),(12328,6,12),(0x1c1ad1,6,35),(0x2d50a3,6,53),(6319,7,7),(12440,7,8),(12320,7,9),(12232,7,10),(11715,7,11),(12197,7,12),(6196,8,8),(12319,8,9),(12557,8,10),(12090,8,11),(12009,8,12),(6171,9,9),(11970,9,10),(12183,9,11),(12539,9,12),(6108,10,10),(11497,10,11),(12275,10,12),(6354,11,11),(12932,11,12),(0x320ec1,11,52),(6160,12,12),(0x546dd,13,46),(0x7702a,13,52),(0xbdae3,13,56),(59911,14,52),(60610,16,49),(0x22197,17,56),(0x2b346,18,35),(0x299e0,18,53),(41,20,49),(0x53530,20,55),(26259,22,49),(0x72fb8,23,35),(33395,24,49),(77585,25,29),(65752,25,32),(0xae29a,25,35),(0x5ea6a,25,43),(0x345e2,25,52),(0x13cf69,25,59),(0x3e753,26,52),(0x111417,29,36),(34459,29,39),(0xc02f2,29,55),(0x8338c,29,56),(0x26435,30,49),(0x66c00,32,36),(0x71baf,34,55),(0x39aa96,35,36),(0x31a9f,35,39),(0x103269,35,44),(0x2c4b91,35,46),(0x8885c,35,49),(0x287fe,35,52),(0x2090c9,35,55),(59446,35,57),(12611,36,38),(0xffeb3,36,43),(0x4cb8b7,36,53),(0xa9911,36,55),(0x1884e2,36,59),(0x495ce,37,49),(9219,38,52),(2374,39,39),(6093,39,43),(11830,39,46),(28508,39,53),(12647,39,55),(10130,39,58),(0x1fa7a,39,59),(0x17d20c,43,43),(0x1dd15,46,52),(0xaa079,46,53),(0x3a384,46,58),(95986,46,59),(0x200b3,47,53),(0x37c6e,49,55),(0x2889b,50,52),(0x202b4,52,55),(0x4e97e,53,55),(0x731b1,53,57),(0x1357cb,53,59),(0x35f35,54,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(249,![3,21,27,0,0,-19,14,-22,-18,2,-28,40,21]),(1171,![7,14,7,0,1,-6,-13,-34,-5,3,-2,40,28]),(1183,![3,19,11,0,-3,-1,40,-24,-2,-20,10,-7,-11]),(318,![31,1,-40,0,1,-35,13,9,-6,12,22,20,-17])]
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
theorem conclusion : AffineWireTree.Solves t15774 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15774

namespace W113Vega13.C00.N15777
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15777
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15777.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2865fbc,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013602]⟩,⟨2,0x6d0939e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x4ae3d70,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13402012c0209020306]⟩,⟨2,0x8270ef5,0x1010010001211,[.raw 2 0x1df7f75 8 0x13102012c020904]⟩,⟨2,0x289dece,0x110101011002,[.raw 2 0x35ddd7f 31 0x12f02030405390f38053705362334282e01270a230a22041a021906123c19]⟩,⟨2,0x3f03f9a,0x110101020001,[.raw 2 0x35ddffd 10 0x12f0201390137013206]⟩,⟨2,0x8e1a9fa,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,0x40d45f1,0x1001010100112,[.raw 2 0x1f777d7 31 0x5390f38053705362334282e01270a230a22041a021906123c19012f020304]⟩,⟨2,0x6068f57,0x1001010101112,[.raw 2 0x1f77757 31 0x5390f38053705362331282e01270a230a22041a0219061232033c1b012f02]⟩,⟨2,0xbfeec97,0x210110000110,[.raw 2 0x3dd7fd7 10 0x1350201380223020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15777.length) := [(0x8aad4,0,0),(0x115df4,0,1),(0x1160aa,0,2),(0x115d06,0,3),(0x115de8,0,4),(0x115ccd,0,5),(0x115f5f,0,6),(0x115a6c,0,7),(0x115de3,0,8),(0x115d4d,0,9),(0x115b2a,0,10),(0x116259,0,11),(0x1157ea,0,12),(0x8adb1,1,1),(0x115970,1,2),(0x115c8e,1,3),(0x115e04,1,4),(0x115d2f,1,5),(0x115bc2,1,6),(0x115c7a,1,7),(0x115de4,1,8),(0x115f07,1,9),(0x115b84,1,10),(0x115d59,1,11),(0x115d78,1,12),(0x8aa30,2,2),(0x115c40,2,3),(0x116164,2,4),(0x115e18,2,5),(0x115c2a,2,6),(0x115cbd,2,7),(0x115d01,2,8),(0x1162df,2,9),(0x1159b5,2,10),(0x115c7c,2,11),(0x115e41,2,12),(0x9d85f,2,39),(0x8ae4b,3,3),(0x115ccb,3,4),(0x115cac,3,5),(0x115cae,3,6),(0x115cc1,3,7),(0x115c87,3,8),(0x115cb1,3,9),(0x115cad,3,10),(0x115c97,3,11),(0x115cb7,3,12),(0x39d547e,3,13),(0x5c4f08bc,3,15),(0x7e45cdb,3,22),(0x4fc2201,3,37),(0x98b37a8,3,57),(0x8ad05,4,4),(0x115dd1,4,5),(0x115b75,4,6),(0x115ab4,4,7),(0x115b53,4,8),(0x115865,4,9),(0x115bdc,4,10),(0x1159ed,4,11),(0x11620e,4,12),(0x8ac57,5,5),(0x115813,5,6),(0x115fef,5,7),(0x115d47,5,8),(0x115c24,5,9),(0x115d78,5,10),(0x115ef1,5,11),(0x115a2d,5,12),(0x8aab4,6,6),(0x11649d,6,7),(0x115c1b,6,8),(0x115aea,6,9),(0x116470,6,10),(0x116003,6,11),(0x1152fd,6,12),(0xa1090e91,6,35),(0x26c965,6,39),(0x8ab58,7,7),(0x115f5e,7,8),(0x115b9f,7,9),(0x115aad,7,10),(0x11586e,7,11),(0x11616e,7,12),(0x8abb2,8,8),(0x115ca8,8,9),(0x115f44,8,10),(0x115c4d,8,11),(0x115b56,8,12),(0x8aae7,9,9),(0x115da5,9,10),(0x115940,9,11),(0x116097,9,12),(0x8af36,10,10),(0x11597d,10,11),(0x115a9f,10,12),(0x1066dd19,10,50),(0x8a820,11,11),(0x116b26,11,12),(0x8a950,12,12),(0x524f22,17,39),(0x21c21c4,18,52),(0x973c113,23,34),(0xd06fc7f,23,35),(0xe3c97bb,23,49),(0xd2794e0,23,52),(0x93afa2,23,55),(0xc3f8a,24,39),(0x19f605e5,25,29),(0x7efab3,25,39),(0x3f20fa94,25,49),(0x3d1c9442,25,57),(0x2822410e,29,36),(0x260749,29,40),(0x9b96b6b,29,50),(0xee260ec,29,51),(0x3eea7f,31,39),(0xa64504,33,39),(0x5721b9,34,40),(0x3415e67e,34,44),(0x22588982,34,57),(0xb5aadf,35,38),(0x111366,35,40),(0xf96fd77,35,43),(0xc07d65,35,44),(0x11ab3bc6,35,45),(0x948615f7,35,46),(0x144a3cf1,35,47),(0x2a372f18,35,49),(0x1f3f1e41,35,56),(0xed588b1,36,43),(0x534785cf,36,52),(0x858156f9,36,57),(0xd2503d,38,46),(0x4ee73b0,38,53),(0x17dff4a,39,44),(0x3331c02,39,46),(0x370f6af,39,49),(0x291a1bc,39,55),(0x3c4e999,39,57),(0x1f310b,40,46),(0xae7475,40,53),(0x8c27d2,40,55),(0x1b83daf8,43,43),(0x28ad5fea,44,52),(0x3a59dd16,44,55),(0x2471bc7b,46,49),(0x1649ceb5,46,52),(0x2efa160d,46,53),(0x1d37b2d6,46,54),(0xe3056e1,46,55),(0x20b7d20b,46,57),(0x35be07ef,47,53),(0x3c060f42,49,51),(0x72325aba,50,52),(0x13462a7c,50,53),(0x36678d39,50,55),(0xdcd7204,50,57),(0x21772110,51,53),(0x267235c,51,54),(0x16fc02c,53,56),(0x1658d15f,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x27b84a5,![1,-3,-2,0,-1,3,-1,1,2,-1,4,-4,-3]),(0x29b35,![2,2,14,0,-15,12,22,-34,22,-28,-13,-36,40]),(0x13155e,![9,-12,12,0,-7,3,-19,-15,6,-4,-15,11,40]),(0x4786c,![32,-1,-11,0,-33,27,12,7,-35,-16,31,-40,22]),(65772,![5,14,35,0,-10,-20,-40,23,-13,-29,16,8,-15]),(0x181a5b9,![0,0,2,0,2,0,-3,-1,0,0,-4,2,3]),(0xdd21b,![4,-5,-17,0,-17,1,33,11,-2,-4,40,-21,-33]),(0x2c965,![21,-21,-28,0,12,-4,-40,19,17,7,9,20,-25]),(0xc3706,![31,-6,-20,0,3,-10,-2,8,2,5,-3,-40,35]),(0x582cc,![6,13,36,0,-27,-29,-32,18,9,-40,25,-5,6])]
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
theorem conclusion : AffineWireTree.Solves t15777 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15777

namespace W113Vega13.C00.N15778
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15778
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15778.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,82059,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013602]⟩,⟨2,0x27ad4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,62527,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13402012c0209020306]⟩,⟨2,0x1a916,0x1010010001211,[.raw 2 0x1df7f75 8 0x13102012c020904]⟩,⟨2,27448,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩,⟨2,78892,0x110201001011,[.raw 2 0x35fdf75 33 0x13902193819354b3401af3001e12c04290126322564221e1d1e1901c81803f419]⟩,⟨2,0x1a2f1,0x110201010001,[.raw 2 0x35fddfd 29 0x12f020a390a380f3705360a350f31142e01270a2202190a180a032819]⟩,⟨2,0x2c780,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,21118,0x110010000121,[.raw 2 0x35f7fdd 6 0x13302013702]⟩,⟨2,41770,0x1001010101112,[.raw 2 0x1f77757 31 0x1438053705362331282e012714230a22041a02190218041232033c1b012f02]⟩,⟨2,0x1a7f4,0x210110000110,[.raw 2 0x3dd7fd7 10 0x1350201380223020306]⟩,⟨2,16924,0x210110001110,[.raw 2 0x3dd7f57 10 0x1350203040138022304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15778.length) := [(4469,0,0),(9351,0,1),(9598,0,2),(9379,0,3),(9516,0,4),(8906,0,5),(8751,0,6),(9408,0,7),(10142,0,8),(8944,0,9),(9669,0,10),(10680,0,11),(8519,0,12),(4617,1,1),(9175,1,2),(9366,1,3),(9419,1,4),(9733,1,5),(9706,1,6),(9195,1,7),(9251,1,8),(9507,1,9),(9342,1,10),(9259,1,11),(9390,1,12),(4731,2,2),(9353,2,3),(8912,2,4),(10357,2,5),(11055,2,6),(8474,2,7),(8478,2,8),(9680,2,9),(9154,2,10),(7733,2,11),(10466,2,12),(4704,3,3),(9323,3,4),(9387,3,5),(9360,3,6),(9431,3,7),(9330,3,8),(9379,3,9),(9353,3,10),(0x113756,3,11),(9431,3,12),(0x57162f,3,35),(0x127c73,3,37),(12254,3,38),(15534,3,40),(8974,3,54),(5021,4,4),(8821,4,5),(8313,4,6),(10030,4,7),(9760,4,8),(9474,4,9),(9412,4,10),(10061,4,11),(8743,4,12),(4383,5,5),(8815,5,6),(9228,5,7),(9954,5,8),(8428,5,9),(9668,5,10),(10597,5,11),(8815,5,12),(4797,6,6),(8643,6,7),(9757,6,8),(8219,6,9),(9698,6,10),(10031,6,11),(9300,6,12),(0xc6810,6,35),(5278,7,7),(9435,7,8),(10418,7,9),(9192,7,10),(9131,7,11),(9461,7,12),(0x12607b,7,52),(4281,8,8),(9979,8,9),(9066,8,10),(8155,8,11),(9945,8,12),(4773,9,9),(9364,9,10),(9975,9,11),(9259,9,12),(0xc6841,9,53),(4667,10,10),(9017,10,11),(9412,10,12),(0x3c527,10,50),(3989,11,11),(9717,11,12),(4800,12,12),(0x5c9b7,12,25),(0x19593,13,24),(33595,20,44),(7400,20,51),(55058,23,29),(0x48928,23,52),(33539,24,25),(0x101f4a,24,35),(3831,24,39),(71957,24,53),(0x5c330,24,54),(0x5dddc,24,55),(0x689e0,24,57),(0x8b120,25,29),(0x199216,25,35),(5739,25,38),(15650,25,39),(41776,25,43),(0xa953d,25,49),(0x4c6a7,25,52),(936,29,39),(8375,29,40),(0xcd532,29,44),(0x6f94b,29,50),(0x3dbb9,29,51),(0x131fdd,29,57),(5896,32,39),(12161,32,46),(0x493f6,32,50),(41559,32,57),(0x21835,33,35),(11604,33,39),(0x1e7b5a,34,44),(0x11b3a1,34,50),(0x35ad5,34,53),(0x1825df,35,43),(0xefb50,35,46),(0x16d6d9,35,47),(0x4b61f,35,49),(0x2a1c1,35,50),(0x18052d,35,53),(0x1b5269,35,57),(43169,38,46),(45570,38,53),(45538,38,57),(31447,39,46),(8317,39,49),(9109,39,55),(29698,40,49),(0x44497,43,52),(8087,44,55),(0xb833b,46,52),(93375,46,54),(0x1c756,46,55),(0x1bf9c5,49,51),(0x1c729b,49,57),(0xac340,51,52),(0x44367,51,53),(0x85747,51,55),(0xc5442,52,57),(0x1e400,53,53),(0x845b9,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x276c7,![0,2,1,0,0,-1,-1,-2,-1,1,-3,4,2]),(544,![16,0,-40,0,29,2,-29,21,2,11,-2,17,-24]),(350,![29,17,0,0,-5,-22,-22,33,-22,0,-4,-35,40]),(833,![40,-13,-16,0,14,4,-37,-17,12,-21,-25,18,17]),(66928,![1,-1,-1,0,0,1,-2,1,1,-1,3,-2,-4]),(610,![22,-7,-33,0,12,31,26,-8,-27,21,-9,-40,16]),(2257,![4,4,5,0,-12,23,25,-40,-5,-28,7,16,-19])]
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
theorem conclusion : AffineWireTree.Solves t15778 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15778

namespace W113Vega13.C00.N15780
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15780
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15780.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x14bb4e9ceecc49fa61818,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013602]⟩,⟨2,0xa259097a94e2aa8b79ae,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,0xa0aebf0a7fc8483d6db0,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩,⟨2,0x145494cc286c231e5ca40,0x1010010001211,[.raw 2 0x1df7f75 8 0x13102012c020904]⟩,⟨2,0xa286059a56c8c09dd5de,0x1021010101110,[.raw 2 0x1f77757 10 0x138020c020906012f02]⟩,⟨2,0x3c04afd5f154163bd960e,0x1000210101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0x2b74cb283decd22f1486,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b0201380136012f020908]⟩,⟨2,0x286c99954a00afa736faa,0x110010000121,[.raw 2 0x35f7fdd 6 0x13302013702]⟩,⟨2,0xbe1d306d7fc6ff81d03e,0x1020010101110,[.raw 2 0x1ff7757 10 0x138020c04012f020904]⟩,⟨2,0x89e365eaef80ac098028,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x102f29205f3f28854a87e,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0xd04e298f18ae0ced2b0,0x1011010001211,[.raw 2 0x1d77f75 8 0x131020904012c02]⟩,⟨2,0x587303c96f5298356ea,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x952c3a3219106b1c4ef0,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xa9cb14642784e1d544a6,0x120101010001,[.raw 2 0x37dddfd 10 0x12f020138020c020906]⟩,⟨2,0x4f8ee7191af5d1200eb6,0x110201010001,[.raw 2 0x35fddfd 21 0x12f0203390337013501320130012e020b04090411]⟩,⟨2,0x309ef44a89b5e0f20c3c,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x2818fe79ed2624fcd848,0x110201010011,[.raw 2 0x35fddf5 12 0x1370133012f060139020904]⟩,⟨2,0x6d3e8edac35aea5a59a6,0x100101211100,[.raw 2 0x37ddd5f 10 0x12c020304012b022204]⟩,⟨2,0xac22beabf0d9d04ecb66,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x139020a38052e322306200c1d041c021a02160613020e060d2d17]⟩,⟨2,0x857a5170d1056c90dee,0x111001210011,[.raw 2 0x357ddf5 27 0xa38052e322306200c1d041c021a02160613020e060d2d17013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15780.length) := [(0x2b4bfaa3f24c7fd68cd98,3,38),(0x1b354c78b1c8a59172972,3,40),(0x43bfdd660a894631ea22,3,41),(0x10af4a2e1a20ad921bdc,13,14),(0x29321b29e733e53e9d60,13,17),(0x13ca47019cb656947fd0,13,26),(0x3092b3293bb539ff1bca0,13,49),(0x63cb1e14350d959b3aa,14,49),(0x68625b85c5d76714ad704,15,57),(0xb0842c2347a639434ee,16,52),(0xb80ebc9656264f34c20,17,17),(0x1f5fbf6b69eaba427510c,17,19),(0x5618abf5c59bec244fd8,17,25),(0xa1ae334aeb052eed0a78,17,39),(0x25ee28e99caaa00d5ab0c,17,53),(0x1ce692ea4a6012298fa32,17,54),(0xba3dad50835cae452a6,18,40),(0x32fe08dd9054352587536,20,46),(0x13a7a43186d87c58a5cb6,20,56),(0x26d1ee4d370364ce0ba80,21,25),(0x3bbe2e2b83b5f07d5b946,21,56),(0xd19eb2bf1d5f92d57aa4,22,25),(0x598d4d322c322be93a06e,22,50),(0x4e389636caeebb9807f56,22,57),(0x12b93c2707540eca5c950,23,56),(0x15e81f48ba5d91f621524,24,25),(0x4992980bb65bc897c98,24,32),(0x24e62f14e83b3a92eba4,24,39),(0x1e6cc4f0ddd5ddc7a47a,24,40),(0x1299fb7aca899f15c7c2,24,41),(0x14645f23ffc9aeeec5eec,25,26),(0x11b4d1f6fe9332707c4a,25,38),(0x7b97af5fb0e50ff06474,25,43),(0x2495f2ab47a35bb81c9b0,25,48),(0x2b732384188f7a0f8d1b8,25,49),(0xa15032a154d9fd6977b7c,26,54),(0x231c5511190aeea163192,27,56),(0xf8fad8af066b8b38238,28,28),(0x9244211d6fb140674c30,28,29),(0x1369fca34820ab260ff8a,28,56),(0x3b777b5c4dd3318b33118,29,29),(0xbde76761ef137d0aa6ec,29,30),(0x29ad70f8705e2a4384c84,29,32),(0x1a81b4003e31deeb42a4,29,39),(0x5079e1ecf3dfd6edaf4ca,29,46),(0xedda4b75c63acfcc4a70,30,32),(0xbd515dedfab598363ed8,31,49),(0x401c09bb34500999586d6,31,52),(0x3017927f268596b6b1f24,31,55),(0x18ebf0889a10b8639332,32,44),(0x1bcbcf0622777cc798810,33,50),(0x1833ae6819c90460bb8d8,33,56),(0x5e2b4e141457bf59b4bc,35,40),(0xad081ca0cca8a2c06f5e,35,42),(0x6e92e164d910b052de06,38,44),(0x5a67f9b3226dff8d183d,38,46),(0xea0537488329992d27,38,55),(0x864d7e86bbeb03f30164,38,56),(0x185636411836370054b8,38,57),(0x3c908605d942d03c12fd,39,46),(0x31c06ad03a7dd969a03c,39,48),(0x39eb40464acbf143199f,39,49),(0xe39eed430dd90d4b8ef1,39,52),(0x7d8bdd50de76653f8d0f,40,43),(0x245c6c70176e54e7fc98,40,47),(0x29acea6761180aa710a1,40,49),(0x231512f8175d1871ffb4,41,46),(0x21294b15483a2d4f46b0,41,56),(0x1622b9791dad8c4d6d00,42,56),(0x158296a0b056c32e434dc,46,55),(0x7c0b2147e1d1b17161569,51,54)]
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
theorem conclusion : AffineWireTree.Solves t15780 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15780

namespace W113Vega13.C00.N15782
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15782
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15782.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x478c3,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13402012c0209020306]⟩,⟨2,93580,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013602]⟩,⟨2,0x279ef,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x22389,0x1000110121100,[.raw 2 0x1fd775f 10 0x13a0224020306013902]⟩,⟨2,15129,0x110101020001,[.raw 2 0x35ddffd 10 0x12f02013a0137013206]⟩,⟨2,0x31eea,0x110010000121,[.raw 2 0x35f7fdd 6 0x13302013702]⟩,⟨2,38911,0x1021010101110,[.raw 2 0x1f77757 10 0x138020c020906012f02]⟩,⟨2,52343,0x1020010101110,[.raw 2 0x1ff7757 10 0x138020c04012f020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15782.length) := [(2690,0,0),(4194,0,1),(3763,0,2),(4365,0,3),(5282,0,4),(4763,0,5),(3683,0,6),(4139,0,7),(4379,0,8),(4357,0,9),(4520,0,10),(4737,0,11),(4555,0,12),(2459,1,1),(4396,1,2),(4598,1,3),(3778,1,4),(4879,1,5),(4121,1,6),(4501,1,7),(4580,1,8),(4673,1,9),(4603,1,10),(4832,1,11),(4973,1,12),(2698,2,2),(4524,2,3),(4376,2,4),(4035,2,5),(5429,2,6),(4750,2,7),(4436,2,8),(4700,2,9),(4136,2,10),(4048,2,11),(4581,2,12),(2299,3,3),(4236,3,4),(4521,3,5),(4557,3,6),(4596,3,7),(4548,3,8),(4514,3,9),(4574,3,10),(4566,3,11),(4533,3,12),(0x110824,3,13),(0xf025a,3,20),(0x4a23e2,3,34),(81324,3,40),(46076,3,41),(0x31f350,3,43),(0x285d3d,3,48),(0x333643,3,52),(0x22eda1,3,54),(0x923d5d,3,55),(0xd9168,3,57),(0x68fcd,3,58),(2980,4,4),(4129,4,5),(4597,4,6),(4251,4,7),(4276,4,8),(4307,4,9),(4167,4,10),(4064,4,11),(4051,4,12),(2429,5,5),(3808,5,6),(4400,5,7),(4555,5,8),(4386,5,9),(4752,5,10),(4887,5,11),(4658,5,12),(3008,6,6),(4920,6,7),(4583,6,8),(4610,6,9),(4326,6,10),(3827,6,11),(3938,6,12),(0xef520,6,56),(2332,7,7),(4602,7,8),(4526,7,9),(4531,7,10),(4398,7,11),(4342,7,12),(2281,8,8),(4514,8,9),(4654,8,10),(4536,8,11),(4443,8,12),(2228,9,9),(4523,9,10),(4470,9,11),(4422,9,12),(2404,10,10),(4726,10,11),(4410,10,12),(2487,11,11),(4879,11,12),(2511,12,12),(0x28b0c7,12,25),(0x301ac4,12,46),(737,17,39),(0xe87d7,17,53),(0x1bcd9,18,51),(0x415b9,18,52),(0x8978b,18,53),(19621,20,25),(0x37208,20,53),(0x1b827,22,53),(91911,24,24),(0x27bdd,24,25),(11118,24,46),(0x707c2,24,53),(0x7fe4f,24,56),(0x4f576,25,29),(0x10d0e7,25,34),(0x6ebfc,25,43),(48841,25,47),(0x9b4a8,25,48),(0x2f617,25,52),(0x2d9bc,25,58),(48611,27,56),(10218,29,39),(40733,29,43),(0x9a0a2,29,47),(0x1077b1,29,53),(66043,29,55),(0x1ec85,29,56),(12053,31,40),(64906,31,43),(75870,32,53),(0x28509,32,56),(0xba72c,34,36),(38247,36,40),(0x1d797f,36,43),(0x1929fa,36,50),(0x253f19,36,52),(0xb12d6,36,58),(216,38,39),(599,39,39),(31159,39,55),(2753,39,57),(34666,39,58),(24579,40,44),(36236,40,46),(38725,40,49),(597,40,50),(0xa09c8,43,43),(0x7f2e7,43,46),(0x4a3ed,43,47),(0x1e0f1,43,50),(0x21f75a,44,55),(0x1d66a6,45,56),(0xafecd,46,53),(0x103e8c,46,55),(0x12348b,46,56),(89788,47,47),(0xe3eba,47,55),(0x1aae24,47,56),(41587,49,49),(90768,49,52),(0x2c76d,50,52),(0x307646,52,53),(0x10d037,53,56),(0x7da37,56,56),(0x21cfc,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(806,![20,12,-27,0,-8,20,-40,-9,0,-3,8,20,14]),(56453,![1,-4,1,0,0,0,-2,3,0,-1,0,-1,2]),(1918,![9,-16,-33,0,12,9,9,6,10,-2,24,-8,-40])]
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
theorem conclusion : AffineWireTree.Solves t15782 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15782

namespace W113Vega13.C00.N15783
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15783
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15783.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x14094df1c4ede23326,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13402012c0209020306]⟩,⟨2,0x10269e423bad3e34f6,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013602]⟩,⟨2,0x362cb9752bec83b22,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x15e13e31197d5acbbe,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b0201380136012f020908]⟩,⟨2,0x11b76a03d38a731d44,0x110201001011,[.raw 2 0x35fdf75 27 0x13a021e340f30052e282c142514220a1d041928180213040d5a17]⟩,⟨2,0x2770485c8171365536,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,0x12cc0e3f29377a6f02,0x120101010001,[.raw 2 0x37dddfd 10 0x12f020138020c020906]⟩,⟨2,0x7cacda901cd193fda,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x2589ce1d2cf03cbbe6,0x110010000121,[.raw 2 0x35f7fdd 6 0x13302013702]⟩,⟨2,0x1022161235383c961a,0x1021010101110,[.raw 2 0x1f77757 10 0x138020c020906012f02]⟩,⟨2,0x57144da9257364406,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15783.length) := [(0x12dbee999399f872f3c,3,29),(0xcb0aab88af66012e6,3,40),(0x884a5f852ae747472,3,41),(0x214cd1eb9aa80ec98c,7,29),(0x54f69467a2e466ca0,13,24),(0x1743f36b320aa03d2c,13,50),(0x3fc9908f36d85b3eba,13,58),(0x14718e658beb60fb1c,15,24),(0x2fe3207792f4c8a96a,15,58),(0x93eee4fd82ee16acc,16,24),(0x949e4337f0aa0294c,16,58),(0xa2c1530a5b1cb3928,17,39),(0xcf8ec43f7d81089ce,17,58),(0x1db6392dba0b5bfbf8,18,25),(0x79e93b764adc35b650,18,54),(0x14387f1f4e8c5dcb02,18,55),(0x8a837275546e8b764,18,58),(0x986e1e04c40972faa,20,58),(0x2f4156b1fe289877b4,22,25),(0x486ae69f72d1e53ea4,22,58),(0x6cecf97e77a6fa3e9a,23,56),(0x66a7fba2a836fea5c,24,24),(0x2a0ad563874c20475c,24,25),(0x3c3d4062de693d67c,24,39),(0x5758f3d74bb5e69e2,24,40),(0x30423cea4c93c51d94,24,53),(0x66f2ee6f883a9e071c,24,54),(0x985ea7b8081dd498c,25,25),(0x5366f110826929a5fc,25,29),(0x24d36c91f459f311c,25,32),(0x34895a8d77ec06b90,25,38),(0x7af4d6e4a7600332,25,40),(0x907a5db1d7a067d6fc,25,52),(0x3e6bc10485677d65de,25,54),(0x26cd352853b4fdc02e,25,55),(0x1d47ea30d2f7625a62,25,57),(0x178e4ad8536cb30cc,29,38),(0x237a34a516ee7c034,29,39),(0x278c81790e80deb02,29,40),(0x2de6aba0b048097492,29,44),(0x9e622ecb82f4d35852,29,53),(0x31a2ea4f700b00bd0e,29,58),(0x26ff50e37cc53a2090,31,34),(0x1844782011e3f0b74,31,55),(0x1a829aa7d9bede5c7a,31,56),(0x1349beb392529f453a,32,53),(0x1b9a3bd9b4d4dc6a64,32,56),(0x2851d504f4e775def8,32,58),(0xa8179c9f27eebc9a,33,40),(0xdb057dbcfab769d8e,33,53),(0x1947d87351c25788b4,33,58),(0x4350a6cb0ab3196c02,34,49),(0xf339cf104530fd70,38,46),(0x83a159e28898cc9b6,38,56),(0x723271a6616815cd,39,43),(0xb243f18ef68b4f0e4,39,46),(0x38a099cc7b43e8c3a,39,49),(0xab41dfafe2f0079ea,39,52),(0x3b22f45940c309bb4,40,43),(0x3a72d94907d02fcef,40,46),(0x853c298bcd9f5c2bd,40,47),(0x2da3791422da22be0,40,49),(0x10a829a52a0cd8262,40,57),(0xa002aa630cb3ed5f6,42,56),(0x9de347a2e309988fbb,43,43),(0xfb2bde471885b814cf,44,47),(0xb2deec8edf798b539c,44,55),(0x1549e037ba33e1f7d0,44,56),(0xb6012ec3ec73866d2,46,52),(0x6f68c430ef868c2871,47,56),(0x3593073761f9f84edd,49,53),(0x4228fc7dbb43432cd9,49,58),(0x563978f50226d0f73e,50,52),(0x148b4b71e29c01ca98b,50,54),(0x41132cdf0b2ed3eac5,50,55),(0x1c002f715a4fbc6de7,51,52),(0x100542f02b7b533c9f,52,56),(0x10580c21494ad2f1c60,53,54),(0x144ac8c965b5432f36,53,57),(0xb6012ec3ec73866d2,54,54),(0xe21870d0edbde83c02,56,56)]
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
theorem conclusion : AffineWireTree.Solves t15783 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15783

namespace W113Vega13.C00.N15786
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15786
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15786.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3fed99926cb2a7601270c,0x110010000112,[.raw 2 0x35f7fd7 19 0x133020a350a24011d011b0118011401120a0f]⟩,⟨2,0x35c5ee074689dd76b70ec,0x1010010000211,[.raw 2 0x1df7ff5 29 0x13402193719361935642e7d2c02270326321d1418281103c20301e117]⟩,⟨2,0x46bb1a0a5ba41a462061c,0x110020001101,[.raw 2 0x35fff5d 28 0x13602030401af370329112702de241e21461d01aa1901aa1803a911]⟩,⟨2,0x2fc1b16b73f484699718,0x120010000101,[.raw 2 0x37f7fdd 29 0x1360204d83703a9350329112702de241e21461d01aa1801aa1403a913]⟩,⟨2,0x46ad7f96b63c103053038,0x110110200110,[.raw 2 0x35d7fd7 37 0x2c53701af3601af2e4b2c03290c2702ac2401c8221e1e321d6e181e143c1003a91b013502]⟩,⟨2,0x720ee83f36776cc8b2ddc,0x120101010001,[.raw 2 0x37dddfd 25 0x12f02193705360a350a31052e01270a22081804140a091415]⟩,⟨2,0x1adb4b83ec0cd5b285570,0x1001110101102,[.raw 2 0x1f5775f 29 0x3c363c35143428313c2e03276424081f141d2618081420126919013702]⟩,⟨2,0x201e42107d20b15c65dec,0x1001110120100,[.raw 2 0x1f577df 36 0x19364b34643001962c032901270126192532221e1d14190196180a1302de1b0137020304]⟩,⟨2,0x474aee460c77af6d28318,0x110001020011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x269a099e2cb594eb69008,0x110001010012,[.raw 2 0x35fddf7 29 0x137023c363c35143428313c2e03276424081f141d2618081420126919]⟩,⟨2,0x10a7a6585428ef4cd833c,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x5aacccf12b242bba3d2c,0x1001001211001,[.raw 2 0x1f7dd7d 37 0x1350202c53701af3601af2e4b2c03290c2702ac2401c8221e1e321d6e181e143c1003a91b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15786.length) := [(0x1e512ff03f6465cd625f0,3,40),(0x292d45b1e6f613754d95c8,11,17),(0xf829c5e67083f3622f8,11,22),(0x7e12f84930d55ce88cd70,11,32),(0x1d102e3a75ca554a5eb8,13,54),(0xacbf97001cded5e5021d8,14,55),(0x26fb74bb12c713f8065bc,15,46),(0xd94f1b5e8efbd8ad4070,16,17),(0x2c5b892df56a4c4a819b8,16,18),(0x5bb70a6e7cb7b8b2b13c0,16,50),(0x17623dcc1b3f16fa18d00,17,17),(0x21d2ab87a47c503312e28,17,24),(0x5b50337c37c9a66f801c,17,39),(0x3d4c1d3dfb4ee1407274,17,44),(0x7c5b2ec4dfabe9d287d08,17,51),(0x14adcd26e883a173f89a8,18,20),(0x801db4cb3167b8f80c130,18,34),(0x747358399f99ac1d59890,18,52),(0x5b4efb0880f97b6faec64,18,53),(0x10a8e73869195228bd850,19,34),(0xdf129be383684176b9ba8,19,52),(0x409915bb121a4d80a8f94,19,55),(0xb20482e829f28b684f178,20,36),(0xbc823a1ccb57c8b24c52,20,39),(0x44993e01830f87d632650,20,46),(0x18630fb7fb88fe9f3c1d28,21,36),(0xe541a9c94949abde41e8,21,39),(0xe863bdb35c36b7d872854,21,54),(0xf93de70068809cb55e56,22,39),(0x114428bdcac494c4f2104c,22,54),(0x22df73f4a38d1c2fef038,23,24),(0x52ea8cb244ba5749df5e,23,39),(0x20b2c4c9454382338b6ec,23,43),(0xccac39b4bb60e400def2c,23,53),(0x36df65d194f2dcfbd6328,24,24),(0x12f8737f4197827b82fd0,24,25),(0xab7f2e4c38bd5b8f28e98,24,31),(0x18ad7aedc2b12a15355584,24,43),(0x27774a1ba62d2beb1a5ab0,24,44),(0x11d818ac9fecc8e1a52400,24,52),(0xeda344fe96dd2851c09c8,24,53),(0x69d39e1391b05a2c8b760,25,32),(0x49200e0f9400f0d476aa8,25,33),(0x160640d3c752511c9b4b34,25,43),(0x76b9e0eace045cf530248,25,46),(0x614ec798693988e06830,25,49),(0x8567669bb45dbcdd18484,25,52),(0x11e4aa7bb2091a922164c8,25,53),(0x839a8b756c1e724082530,26,46),(0x3a4fc379ef82f285cdd50,26,54),(0x52948e5bcff1bfef17d8,27,39),(0x899ca13456b3e748793c,27,55),(0xf97c84ad44fa19668f18,28,29),(0x793ba291e38b898516,28,39),(0x12aed919e587f6615b3f0,28,55),(0x171e0e54ab2fc441f8778,29,32),(0x640d99720464637842600,29,34),(0x6cae48f02690ba9ab01c,29,40),(0x24dfe91d6048285b13588,31,32),(0x703081320072716338c48,31,52),(0x196966c1e56b4b0e64fdc,31,53),(0x11cf5d6c204a91f5e92aa4,31,55),(0xd7a3e1195c5338c21cb58,32,36),(0x12a75cf292b89fdd7234a,33,39),(0x40bcd836ff0460ec14e1c,33,54),(0x146db00d1fe91261c15e60,33,55),(0x14def5f33c931ca738c8c,36,38),(0x192688a7392c40e6b242,38,44),(0x26d0162dc187e1dfd35a,38,46),(0xd94307d07bbb3c9f03f4,38,54),(0x9f0bb876d0e332e0a12,39,39),(0x2ce45429bf9fe501734,39,42),(0xe18788cb9f6c26551857,39,46),(0x71f89e275ecd3bb9e90b,39,53),(0xe82e5e1e914f5b595ba8,41,46),(0x69eaf63e85f1927ab8de,41,54),(0x2f5acddfb4a15fe517110,42,55),(0x25bb661741d5c7444ae79c,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t15786 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15786

namespace W113Vega13.C00.N15791
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15791
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15791.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2f0aa,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,52565,0x110201010001,[.raw 2 0x35fddfd 8 0x12f020137020104]⟩,⟨2,90550,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,13757,0x1001210101100,[.raw 2 0x1f7775f 8 0x137020138022404]⟩,⟨2,54247,0x1001010101112,[.raw 2 0x1f77757 17 0x13701350132012e020c0201020d012f02]⟩,⟨2,29036,0x110010001112,[.raw 2 0x35f7f57 34 0x13202503a4637018735052f372c022701822432223a1d16190a1802140c1301a51b]⟩,⟨2,0x29d22,0x110201010011,[.raw 2 0x35fddf5 8 0x138022404013702]⟩,⟨2,0x237cd,0x110120001110,[.raw 2 0x35dff57 33 0x13b0201af3a01af363235192e192c022808260a1d321c02981946173c1105ee19]⟩,⟨2,0x1d489,0x110210001110,[.raw 2 0x35f7f57 34 0x13b02503a4637018735052f372c022701822432223a1d16190a1802140c1301a51b]⟩,⟨2,11345,0x110110200110,[.raw 2 0x35d7fd7 31 0x7d3b323a1934192e4b2c0229032701c8220a200a1e141d141901af19013502]⟩,⟨2,55469,0x1001021010011,[.raw 2 0x1f7ddf5 12 0x13902013b0137012f022308]⟩,⟨2,63749,0x1010010000211,[.raw 2 0x1df7ff5 30 0x13402193819361935642e01962c02270326321d1418281103f40301fa17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15791.length) := [(23479,0,0),(46435,0,1),(45585,0,2),(46374,0,3),(46314,0,4),(46659,0,5),(46063,0,6),(46496,0,7),(46629,0,8),(46750,0,9),(46683,0,10),(46305,0,11),(46164,0,12),(23217,1,1),(46482,1,2),(46415,1,3),(46456,1,4),(46413,1,5),(46388,1,6),(46484,1,7),(46440,1,8),(46423,1,9),(46462,1,10),(46443,1,11),(46427,1,12),(0x35b89,1,14),(0x71ec8,1,17),(0xb6b55,1,19),(50436,1,39),(0x458b0,1,46),(0x2edc7,1,56),(0x280889,1,57),(23911,2,2),(46454,2,3),(47131,2,4),(46097,2,5),(46292,2,6),(47378,2,7),(45785,2,8),(46589,2,9),(45314,2,10),(46105,2,11),(46866,2,12),(23240,3,3),(46374,3,4),(46473,3,5),(46464,3,6),(46442,3,7),(46497,3,8),(46462,3,9),(46466,3,10),(46439,3,11),(46459,3,12),(31209,3,30),(0xafab2,3,49),(0x13fba1,3,52),(23558,4,4),(46005,4,5),(46793,4,6),(46430,4,7),(45991,4,8),(46346,4,9),(45921,4,10),(46547,4,11),(46656,4,12),(23577,5,5),(45866,5,6),(46519,5,7),(46738,5,8),(46186,5,9),(46663,5,10),(45959,5,11),(46437,5,12),(23096,6,6),(47385,6,7),(46138,6,8),(47555,6,9),(45980,6,10),(46462,6,11),(46187,6,12),(22588,7,7),(46475,7,8),(45047,7,9),(46720,7,10),(46800,7,11),(46922,7,12),(23387,8,8),(46644,8,9),(46852,8,10),(46373,8,11),(46243,8,12),(22821,9,9),(47074,9,10),(47194,9,11),(46517,9,12),(23485,10,10),(46425,10,11),(46002,10,12),(0x107640,10,53),(23350,11,11),(46162,11,12),(0x1e4838,11,52),(23279,12,12),(0x219945,12,46),(0x95de7,13,53),(7907,15,39),(0x59ecb,15,53),(0x42a9d,15,59),(0x29ff2,16,58),(0x97f6c,16,59),(55782,17,52),(0x1cd4e,18,58),(7452,19,39),(5981,20,25),(25632,20,39),(0xc23ac,20,54),(0x7da1d,20,57),(810,20,59),(0x44286,21,59),(2734,24,39),(15851,24,46),(36084,24,54),(45704,25,29),(1577,25,39),(9841,25,43),(0x72cab,25,49),(0x3a7df,25,56),(0xd6f5a,25,58),(5070,26,39),(0x51185,28,53),(0x3c854,28,59),(0x4383a,29,35),(0x439df,29,36),(15360,29,39),(85630,29,53),(35409,29,54),(0x2bd0b,30,59),(0x1c6f1,31,59),(10361,32,39),(0x99b85,32,46),(0x5c1a4,32,53),(53300,34,36),(28932,34,39),(0x148ab3,34,44),(0x1921c,35,39),(0x2a6ad0,35,46),(0xf04bc,35,49),(0x161f92,35,57),(0x6772de,36,56),(0x3edf79,36,58),(0x2be087,36,59),(12977,40,53),(0x51221,43,43),(0x2d695,43,57),(0x8c627,46,57),(0x3fed7,49,50),(0x1184c7,49,54),(0x41bec3,51,56),(0xfa870,52,55),(0x29d38,52,57),(0x4e76a,54,58),(81735,55,58),(0x2342f,57,57),(0xc8031,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(76092,![1,0,0,0,0,0,-4,-2,1,1,-1,4,4]),(58447,![2,0,-4,0,-2,1,-1,-1,2,1,3,0,-1]),(451,![19,0,-40,0,-21,14,-9,-10,18,5,26,1,-13]),(1851,![7,0,15,0,-4,3,27,-40,5,-36,14,13,10]),(10993,![0,0,1,0,-1,4,-3,1,1,-3,-1,-4,1]),(1999,![3,0,13,0,-10,40,-31,8,5,-32,-7,-35,14])]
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
theorem conclusion : AffineWireTree.Solves t15791 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15791

namespace W113Vega13.C00.N15792
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15792
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15792.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2ae39,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,25118,0x1001010101112,[.raw 2 0x1f77757 17 0x13701350132012e020c0201020d012f02]⟩,⟨2,0x247c7,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,47532,0x110201010001,[.raw 2 0x35fddfd 8 0x12f020137020104]⟩,⟨2,0x2f3ed,0x110201010011,[.raw 2 0x35fddf5 8 0x138022404013702]⟩,⟨2,0x4664f,0x110110201110,[.raw 2 0x35d7f57 17 0x5320a22041e021d021802100f0d013b02]⟩,⟨2,36921,0x112001010011,[.raw 2 0x35fddf5 6 0x13802013702]⟩,⟨2,696,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x13b0205320a22041e021d021802100f0d]⟩,⟨2,56322,0x110010000112,[.raw 2 0x35f7fd7 23 0x13302053b05370a350a240221021d0217021402121413]⟩,⟨2,26439,0x1010010000102,[.raw 2 0x1df7fdf 27 0x13a0205320a2e0a2c0a22041e0a1d041902180a123c031e012317]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15792.length) := [(5392,0,0),(11197,0,1),(12660,0,2),(11816,0,3),(11146,0,4),(11580,0,5),(11284,0,6),(11279,0,7),(11820,0,8),(11719,0,9),(11134,0,10),(12511,0,11),(12757,0,12),(5892,1,1),(11478,1,2),(11628,1,3),(10820,1,4),(11624,1,5),(11657,1,6),(11538,1,7),(11726,1,8),(11703,1,9),(11726,1,10),(0xf54e3,1,11),(11678,1,12),(0x75f89,1,13),(0x5d9e3,1,16),(0x172759,1,44),(0x36e7f1,1,51),(5072,2,2),(11421,2,3),(10982,2,4),(11388,2,5),(11710,2,6),(10750,2,7),(11867,2,8),(11743,2,9),(12092,2,10),(11796,2,11),(11532,2,12),(5729,3,3),(11631,3,4),(11461,3,5),(11458,3,6),(11441,3,7),(11436,3,8),(11469,3,9),(11433,3,10),(11419,3,11),(11443,3,12),(0x51284,3,13),(0x798c7,3,15),(0x13088e,3,25),(0x15aa10,3,32),(0x1c919,3,40),(0x32e7ab,3,58),(5862,4,4),(11774,4,5),(11936,4,6),(11890,4,7),(11651,4,8),(11581,4,9),(12136,4,10),(11239,4,11),(11026,4,12),(5776,5,5),(11556,5,6),(11754,5,7),(11353,5,8),(11425,5,9),(11528,5,10),(11090,5,11),(11098,5,12),(5774,6,6),(11963,6,7),(11248,6,8),(11353,6,9),(11414,6,10),(11001,6,11),(11019,6,12),(6194,7,7),(11271,7,8),(11379,7,9),(12077,7,10),(10377,7,11),(10164,7,12),(5709,8,8),(11457,8,9),(11109,8,10),(11689,8,11),(11834,8,12),(5732,9,9),(11256,9,10),(11606,9,11),(11686,9,12),(5576,10,10),(10967,10,11),(11097,10,12),(6303,11,11),(12717,11,12),(0x6be77,11,29),(0xa9238,11,52),(6402,12,12),(0x43254,12,44),(0xd21ff,12,50),(0x76d22,12,51),(0x3a1f4,12,54),(1078,13,39),(23123,16,24),(20070,16,39),(0x1ff3f,16,46),(0x496e6,16,50),(41848,16,51),(0x1a2bd,17,36),(0x41646,20,36),(26949,20,39),(0x8b917,20,54),(0x488ec,20,57),(927,21,39),(0x18ca1,24,25),(0x331db,24,35),(85908,24,46),(12929,24,54),(0x4df6e,24,58),(0x11e1e3,25,58),(14110,26,39),(0x64dd2,29,35),(91456,29,47),(96295,29,54),(26985,29,56),(0x421e4,29,57),(0x24a48,30,35),(4537,30,39),(0x1138a1,32,36),(30233,32,39),(6338,32,44),(0x83bb9,32,46),(72509,32,50),(0x2b120,32,53),(0x8aa85,32,54),(3635,34,44),(0x90a45,34,58),(16721,35,39),(0x53918,35,44),(0x2bbd30,35,46),(0x1b0a87,35,57),(0x8b5fe,36,49),(0x2e1762,36,52),(0x4d94ab,36,56),(0x1a6579,36,58),(310,38,39),(2864,39,51),(81304,39,52),(69238,39,56),(0x1584de,43,57),(0x50ab8,44,52),(0x73fa1,44,56),(0xcb90f,44,59),(0xe4914,46,57),(0x360b1,46,58),(0xed1eb,49,50),(0x4f78b,49,54),(0x4c57a,50,52),(0x2e7c87,50,56),(0x11f5f0,51,56),(0xde763,53,57),(0x181c29,54,58),(0x69fbd,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(40752,![2,0,1,0,-1,-1,-1,-3,1,0,-1,4,4]),(210,![23,2,10,0,-14,-10,-14,-34,9,5,-14,36,40]),(2402,![17,-5,-40,0,-18,1,12,-11,11,7,25,3,-8])]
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
theorem conclusion : AffineWireTree.Solves t15792 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15792

namespace W113Vega13.C00.N15795
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15795
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15795.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x276a47ccebbd9d5aa1b49e,0x111021000011,[.raw 2 0x357dff5 25 0x13a0136012b06053c053b0531052c14240a23081802101411]⟩,⟨2,0x125db028ca366728c59f76,0x110010000112,[.raw 2 0x35f7fd7 27 0x133021e37018735012a6e240a21161d0a180a170a140a1201a015]⟩,⟨2,0x1f84963c0cb727c7dd1444,0x110201010001,[.raw 2 0x35fddfd 8 0x12f020137020104]⟩,⟨2,0x374a8db73489517116110,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013c0137012c06]⟩,⟨2,0x380617eed2ddd54fc24c4,0x110201010011,[.raw 2 0x35fddf5 19 0x1e3c0f340f2c01293c240421121d550f013702]⟩,⟨2,0x2cfb1bf5a6479c344f84ac,0x1010010000211,[.raw 2 0x1df7ff5 33 0x134023c3c283b6e3a5a36323501872e03273c201e1f2c1d021c3c18641102e81b]⟩,⟨2,0x19cb78f552edeb897f54c8,0x112001010011,[.raw 2 0x35fddf5 6 0x13802013702]⟩,⟨2,0x14e6da47104e00b2ca66a,0x110010001102,[.raw 2 0x35f7f5f 35 0x13c013701360605394b3523340f2e192c01275a241a1d08190a180c1410132801641b]⟩,⟨2,0x7e130ab5f7b86bfeef116,0x210010000101,[.raw 2 0x3df7fdd 8 0x13602013a020c04]⟩,⟨2,0x12bffc0123442e273e40e,0x1001010101112,[.raw 2 0x1f77757 19 0x13a0137013501320131022e040c030f012f02]⟩,⟨2,0x1149a2233cdba20eda13ce,0x1002110101100,[.raw 2 0x1fd775f 6 0x13702013802]⟩,⟨2,0xeb571b2f79cdd493cb13c,0x1001021010001,[.raw 2 0x1f7ddfd 17 0x13b0205320a22041e021d021802100f0d]⟩,⟨2,0x38e1ac34af8737f1fc584,0x110120101110,[.raw 2 0x35df757 17 0x5320a22041e021d021802100f0d013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15795.length) := [(0x8ea9ed0f5e286d85d894c,1,19),(0x1288f4b71b3379f5bac3f4,14,25),(0x15b4864c6cef708fa4d7c6,14,44),(0x59bf8e58811d8cedae56aa,14,60),(0xc20cdbd7dd8242240b6b4,16,19),(0x54636264bf8cf34fedb36e,16,52),(0x2590fa69d779b53f194b72,16,60),(0x17be4580be24a64eaf406,17,39),(0x14f7100db87bef592625b8,17,44),(0xd83bc8db272c72bc79960,17,52),(0x3875273f7e9d0f6420be64,17,57),(0x3a96136a3f5b81e665ce2a,17,58),(0xa4532dc456154a5fa2be4,18,25),(0xd7e685f9be19c686af9ac,18,29),(0x3e37d3bd8f45958dffe700,18,34),(0x570568e305802ec3928162,18,52),(0x159390e5733d073840aa60,19,19),(0x4259bcb9452fcad092df6,19,39),(0x80748c54cec6f00e0f68a,19,51),(0x20f4e844dffd0d5cd38310,19,52),(0x180891993c8e304eee478c8,20,36),(0x1adabad75d2d47efd5f9a,20,39),(0xb24049ed6e3e1b181cc10e,20,46),(0xf81ebaa07299bd8f91700,20,53),(0x43b5485815d0bfbd592782,20,59),(0x1b3c7cfc47e6a0e60420,21,39),(0x2566cac5620b30f77de6d0,21,54),(0x2da1316ea24ecd289de4f0,21,59),(0x6604d25ae272c534ae51e,22,39),(0x2bb027145b4b432d910aa4,23,43),(0xa0d4485ab0731df662610,24,24),(0x7f10c2fb17e120e88bede,24,53),(0x410a7e61150eb52f7f7aaa,24,55),(0x2a810f75602ba3a465995c,25,29),(0x6a2e539043f2c7c28ee44,25,33),(0x23f59708d9bb4e349ee032,25,46),(0xaeb6907d79c2a34fb6880,25,49),(0xdbab71c7b7cff03f681fa,25,53),(0x3e196fb07a520f5c03f48,25,57),(0x1b1d05551457349e1a926e,26,52),(0x28cb803db5f6831b957322,26,60),(0x3aba5af00963b56acd920,27,59),(0xa8c6c4c97f19e69fdb66dc,28,36),(0x813c1fbac3b6d0409fac,28,39),(0x75fa54cd107d44836bc294,28,60),(0xa42f9d05581aff5549b2c,29,39),(0x3c201dcc1e05f586e8914,29,44),(0x514029c7bc7ae68f3d1a6e,29,47),(0x152c164f0d2f5e25286868,29,54),(0x683ae1f75c2814c15fdf8,30,53),(0x170d9170b914f42ce30494,30,60),(0x23a9578bba2dd0a2ab544,31,35),(0x3d73bcdb1dd2d162a3e932,31,52),(0x3388ad7ed494a90fbd74a,32,39),(0x3a697805cd8bbb8ff6efee,32,46),(0x540ff5d5cffe4dddc62ea,32,54),(0x1826f3e4751d68f8589ed0,33,54),(0xa6736bc0cd5bd015199ba,36,38),(0x48368ce950e27145f1fac,36,40),(0xadd6a00dbb11905778e42,36,41),(0x115b1114896cc4a03d454,36,42),(0x6a10d5c54dbc0fe92584,38,39),(0x6affb592c3599d9d92747,38,46),(0x12715144529ce08fd5593,38,53),(0xad596c05efbaf20c7db3,39,39),(0x1276d77f48b3cb9d04ae8,39,53),(0x605fcc407eaa7a91f8195,40,53),(0x4a24ca16f67e12e78aecb,40,60),(0x84bc75ec8f0d248c532aa,41,46),(0x8f093a842c2cc00daaded,41,53),(0x8f5114c04762731d69fdd,41,54),(0x35483885dbf8dc55bf337,41,60),(0xb783d9aa2166994fbefe8,42,54),(0xe786c6d8c01ac457b1517,42,60),(0x670d53c9c40b674bf4526d,43,46),(0x28a8fdd345aeade14497ee,50,52),(0x64c0e82868a235b5745cda,50,60),(0x255ecd15b270c5ccf20aaf,51,52),(0x367b3631738ff36b805351,57,57)]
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
theorem conclusion : AffineWireTree.Solves t15795 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15795

namespace W113Vega13.C00.N15797
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15797
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15797.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x8b5fc02d1a1eabccf6b92,0x101002010011,[.raw 2 0x377fdf5 25 0x13d020a3b05360a351434012714240a20021e061704141e15]⟩,⟨2,0x656dfd0fbb5d484f4a25a,0x201001010011,[.raw 2 0x3f7ddf5 28 0x13d023237323619341931012a02280226142014123c100a0f01e117]⟩,⟨2,0x50bacfe6bac3ee80dda22,0x101201010001,[.raw 2 0x377ddfd 21 0x13d0137012f0605310a2402200219041402100f0d]⟩,⟨2,0x63da0660c2f274f766884,0x110201010001,[.raw 2 0x35fddfd 27 0x12f021e3d143705350531052e01273224061a04180a1402103217]⟩,⟨2,0x4d117772527fa42183e16,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x40328b572dc24330cc9c6,0x210101010001,[.raw 2 0x3ddddfd 25 0x12f02463d0a37193619350a3102271423061a0e1818103c15]⟩,⟨2,0x230bda14001eb1a2c86f6,0x1001010121110,[.raw 2 0x1f77757 21 0xa3d053905310a2302200418021402100a11012f02]⟩,⟨2,0x1556e956fe323c3565722,0x1001010100112,[.raw 2 0x1f777d7 30 0xa3d233c0f360f3546343c2e02271423141a10130812019117012f020304]⟩,⟨2,0x16d6a800e77befb03bb48,0x210101011001,[.raw 2 0x3dddd7d 35 0x12f020304039a3d01be3c4b3623356e34062702ac23021a3a1810117810100d02d419]⟩,⟨2,0x29ea9a79838b13aa02ea,0x111021000011,[.raw 2 0x357dff5 25 0x13a0136012b06053d053b053114240a230220061802100f11]⟩,⟨2,0x73435f5e016ccb0cb3aec,0x1001010210001,[.raw 2 0x1f77dfd 29 0x13b022204373d1e3537311e2e052778240a233c22042122200c1d5f17]⟩,⟨2,0x4e2cd9f7bf5abe2fed43c,0x1001021010001,[.raw 2 0x1f7ddfd 17 0x13b0205320a22041e021d021802100f0d]⟩,⟨2,0x656c3adcc006dfe39aec,0x1002110101100,[.raw 2 0x1fd775f 6 0x13702013802]⟩,⟨2,0x33d4fcf305084b375e708,0x110101000112,[.raw 2 0x35ddfd7 39 0x1cd3d693c46364b355a3401aa313c2e082702d4240a224e20421d161201c31b013b0222020306]⟩,⟨2,0x2234db667a15a3e97faf2,0x110101001112,[.raw 2 0x35ddf57 35 0x1cd3d693746364b350284313c2e082702d4240a224e20421d161201c319013b022204]⟩,⟨2,0x70e372fc6463a49c9ed0,0x1001012010001,[.raw 2 0x1f77dfd 27 0x13b02373d1e3537311e2e052778240a233c22042122200c1d5f17]⟩,⟨2,0x1a76688a84e7b7a376746,0x1000110121100,[.raw 2 0x1fd775f 21 0x53d053b053114240a230220061802100f11013802]⟩,⟨2,0x543f1f395774577486fa,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x34047a6062c176b6da746,0x100120111100,[.raw 2 0x37df55f 25 0x53d053b0a3a0a36053214240a230220061802100f15012b02]⟩,⟨2,0x30ba4839980dd52aa985a,0x1001010000211,[.raw 2 0x1f77ff5 26 0x13d0137013406012a012901280127012614214620141a01af11]⟩,⟨2,0x2c06ab7c28a6d1aa462ee,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013002]⟩,⟨2,0x355d722dad1d96d0edd0,0x110101200110,[.raw 2 0x35ddfd7 31 0xf3d053c05350f34052e01271e240a230a220820041d1417013b0222020306]⟩,⟨2,0x129b793739585a562f12,0x1001001111002,[.raw 2 0x1f7d57f 25 0x135020a3605340533052e0a24041f061d0418021304101915]⟩,⟨2,0x1a634dcd961886e2806,0x110100121110,[.raw 2 0x35df757 21 0x53d05310a220420021d021802100a010a11013b02]⟩,⟨2,0x908341b50284a7dd192a,0x210010000101,[.raw 2 0x3df7fdd 8 0x13602013a020c04]⟩,⟨2,0x3d299772c6fdf6a6419b0,0x110020000101,[.raw 2 0x35fffdd 23 0x136020a3b0a3a05390a2402200219041402100a030f13]⟩,⟨2,0xf5c26271a1beef02f7c4,0x110010000112,[.raw 2 0x35f7fd7 21 0x13302053c0f350a240221021d0217021402121411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15797.length) := [(0xc9ea34760f2f981398f0,1,42),(0x55d4dab92a7cc025f3d4,13,14),(0x6505e4102ded520919a5c,13,18),(0xd0e470412738e8642a1de,14,49),(0x1025f5009b4bce951aed40,14,50),(0x41cc854b6e2f1f48a556c,15,17),(0x44c07894145fd389c92d8,15,18),(0xa8ecffd3a7b1f0d2ee06c,15,54),(0x13ad44fadde8c45914e6c0,16,16),(0x219fba827383f81e856f4,16,31),(0xcc3c67c41737da6c8474,16,32),(0xc6e08e69e18e8b88fef0,16,33),(0x2fa6993318d32126708a,16,42),(0xc6d3f039723b02fc8ae,16,54),(0x12106836a05094fba3254,17,17),(0x46caccd10170128148918,17,24),(0x17bb1069ec9b656095980,17,26),(0x31938166c48bfde0f79f0,17,33),(0xd6ed5f595cfddd1d2c68c,17,61),(0x51de8c1746b5ac06b5310,18,33),(0x19ae3ee3b3a5814c444c0,20,39),(0xb0fb000a83982e43356bc,20,46),(0x4ed285b234b30603ec6cc,20,60),(0x496b82ac13376bbc62a9c,21,24),(0x759d7694bc3d27279665c,22,25),(0x1912b012adaa5f8307228,22,54),(0x6d716969061112aebcb68,23,29),(0x9a6cc5c6e7c7d628e332,24,42),(0x14018f6767106b85c0460,25,39),(0x7cf17c423b9c2ee1c5b74,26,53),(0x11d4162a55e14e92060d72,26,59),(0x317d4a3f0db6280f01238,29,29),(0x1705f8d63ec64c573a9f0,29,39),(0x466b7d08254763c74baa,30,39),(0x17b2e753d6b298dd132e,30,40),(0x47279cbc059e850038ba,30,42),(0x59db603286eeeb9abc660,32,32),(0x20361acc037286b565ec8,32,39),(0xfddda5c394b625f5788a,32,42),(0xa44986f8b1cb473849c9a,36,38),(0x2c9a3162930f660a387bc,36,41),(0xb06a0c4dccccb481447c,36,42),(0x4415068dbaa2ca0de651,38,46),(0x1a149839fc2a40a1a06aa,38,53),(0x12d28f3f61ec173e9fa81,38,55),(0x18f9b116c61403352d491,38,61),(0x31596120dd3728b5943aa,39,43),(0x527b56b3787b66ef7e9b,39,52),(0x24d2f515321d7f6485162,39,59),(0x247f888babe40f088a9bc,39,60),(0x160a73deb4301a2990bb5,40,43),(0x13d89a48040bf00d3d622,40,46),(0x1728fc2ab56f7fd58af80,40,49),(0x1a9d42d659b69aaef99cd,40,53),(0x1b3e30c97358bf527ffa9,40,54),(0x2ff8da8145426fda1f4e,41,43),(0x4d4baafad7696b506bf4,41,46),(0x1d4987ff42ff3e32efe02,41,47),(0x4e699d7b96af567c0f0a7,41,53),(0x1d9a2eef05879085143a2,41,54),(0x175a1a23ba01750022f44,41,59),(0x16f127af0ead595a6bd16,41,60),(0x5d503d9269ac56a1a984,41,61),(0x41526a3d662412b1eee7e,42,52),(0x63add688a154e6d762b7c,42,61)]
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
theorem conclusion : AffineWireTree.Solves t15797 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15797

namespace W113Vega13.C00.N15798
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15798
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15798.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,30495,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,21697,0x1001010101112,[.raw 2 0x1f77757 19 0x13a0137013501320131022e040c030f012f02]⟩,⟨2,99720,0x110201010001,[.raw 2 0x35fddfd 8 0x12f020137020104]⟩,⟨2,0x27400,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x35c29,0x1020110101100,[.raw 2 0x1fd775f 6 0x13d02013802]⟩,⟨2,54220,0x110201010011,[.raw 2 0x35fddf5 8 0x138022404013702]⟩,⟨2,0x23e41,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13902013d013a013606]⟩,⟨2,53392,0x110110000112,[.raw 2 0x35d7fd7 25 0xa3605340533052e0a24041f061d0418021304101915013502]⟩,⟨2,0x1f100,0x110020000111,[.raw 2 0x35fffd5 10 0x13302013d013b013a06]⟩,⟨2,68208,0x1010010000112,[.raw 2 0x1df7fd7 23 0x134020a3a05360535052f052e021f021c021804121413]⟩,⟨2,2517,0x1010010001112,[.raw 2 0x1df7f57 30 0x13102143c193a0f360a351e2f412e372c02280a23181d02191c12019619]⟩,⟨2,1501,0x110010000112,[.raw 2 0x35f7fd7 21 0x13302053c0f350a240221021d0217021402121411]⟩,⟨2,13040,0x110010001112,[.raw 2 0x35f7f57 25 0x13202193c1e350a34052f14240420081d0219021704132815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15798.length) := [(8371,0,0),(17547,0,1),(17676,0,2),(17240,0,3),(16940,0,4),(17359,0,5),(17057,0,6),(17238,0,7),(17721,0,8),(16797,0,9),(17514,0,10),(17590,0,11),(16858,0,12),(8550,1,1),(17073,1,2),(17229,1,3),(17345,1,4),(17318,1,5),(17186,1,6),(17093,1,7),(17314,1,8),(17042,1,9),(17367,1,10),(17215,1,11),(17119,1,12),(58933,1,39),(0x10c4f4,1,59),(8547,2,2),(17286,2,3),(17483,2,4),(17120,2,5),(17297,2,6),(16609,2,7),(17072,2,8),(17003,2,9),(17483,2,10),(17713,2,11),(17671,2,12),(8637,3,3),(17263,3,4),(17245,3,5),(17262,3,6),(17261,3,7),(17262,3,8),(17263,3,9),(17267,3,10),(17255,3,11),(17273,3,12),(0x1e7941,3,34),(0xf41cc,3,35),(0x1e4e5,3,40),(8423,4,4),(17689,4,5),(16965,4,6),(16722,4,7),(17414,4,8),(16567,4,9),(17699,4,10),(18163,4,11),(17644,4,12),(8417,5,5),(17270,5,6),(17705,5,7),(16961,5,8),(18030,5,9),(16672,5,10),(16874,5,11),(17463,5,12),(9221,6,6),(18079,6,7),(17133,6,8),(17753,6,9),(17259,6,10),(15597,6,11),(16215,6,12),(8814,7,7),(16837,7,8),(17860,7,9),(17439,7,10),(16331,7,11),(17490,7,12),(8879,8,8),(16687,8,9),(17724,8,10),(17316,8,11),(16491,8,12),(9020,9,9),(16984,9,10),(16680,9,11),(18068,9,12),(8631,10,10),(16736,10,11),(15927,10,12),(9700,11,11),(18393,11,12),(9650,12,12),(0x4ff31,13,46),(99901,15,46),(0x1a03a,15,49),(25490,16,39),(0x51a3f,16,46),(0x6940b,16,49),(0x28300,16,52),(0x87e98,16,53),(0x3cf9f,16,54),(0x42bce,17,35),(529,17,39),(0x75265,17,52),(87735,18,52),(41950,20,36),(97409,20,46),(45583,24,25),(19525,24,39),(42277,24,52),(67965,24,53),(6145,25,46),(0x59d4d,25,49),(8712,25,59),(39397,29,36),(0x2ac25,29,43),(0xc758c,29,54),(0xd161b,29,58),(0x53247,30,52),(0x4ef0b,31,52),(0x41e95,32,46),(0x2907f,32,53),(56304,32,58),(0x707b8,33,58),(0x518699,34,36),(47754,34,39),(0x16717b,34,46),(80745,34,54),(0x1e3171,34,59),(0xa9a4c,35,46),(0xe244a,35,54),(0x93fb3,35,55),(0xb84ed,35,59),(0x2b855e,36,56),(62293,39,51),(9020,39,56),(88163,39,58),(0xb4fdb,43,59),(0x60dae,44,58),(0x4cfc8,46,56),(0x5a60c,46,58),(0x6f0af,49,50),(0x38582,49,54),(0x2adc4,50,53),(0x494a4,50,54),(0x1b543d,50,56),(0xe5662,52,57),(0x3fe23,52,58),(0xca3a9,53,54),(0x173a9d,53,57),(0x1e0372,53,58),(26365,54,54),(32146,54,56),(0x9aa69,56,57),(0x1ffad,56,58),(0xa6bbd,56,59),(0x71eb7,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(17031,![0,0,1,0,1,0,-3,-1,-1,0,-2,4,4]),(188,![3,0,-12,0,-13,4,26,11,9,-4,19,-40,-39]),(206,![18,-1,-40,0,-21,21,-31,7,20,2,5,4,5]),(175,![19,6,-19,0,2,-21,19,-40,1,-10,34,16,7]),(72,![40,-8,-22,0,34,-26,-2,9,-17,25,-24,-20,-1]),(1964,![7,5,5,0,-8,-21,40,-4,5,5,12,-23,-27]),(883,![20,-18,-37,0,-30,40,9,-12,-1,-19,29,-10,6]),(929,![10,7,9,0,10,-17,-17,-33,26,-40,24,32,-23])]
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
theorem conclusion : AffineWireTree.Solves t15798 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15798

namespace W113Vega13.C00.N15799
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15799
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15799.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x9b86192,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xbfe5e,0x110201010001,[.raw 2 0x35fddfd 8 0x12f020137020104]⟩,⟨2,0x933efee,0x110201010011,[.raw 2 0x35fddf5 8 0x138022404013702]⟩,⟨2,0xb8e8715,0x1002110101100,[.raw 2 0x1fd775f 6 0x13702013802]⟩,⟨2,0x78e0e40,0x110110000112,[.raw 2 0x35d7fd7 25 0xa3605340533052e0a24041f061d0418021304101915013502]⟩,⟨2,0x794e66,0x112001010011,[.raw 2 0x35fddf5 6 0x13802013702]⟩,⟨2,0x8f6f0f1,0x1001011010021,[.raw 2 0x1f75dfd 6 0x13902013b02]⟩,⟨2,0xa62ced,0x110100101120,[.raw 2 0x35df75f 6 0x13b02013902]⟩,⟨2,0x2658025,0x1010010000112,[.raw 2 0x1df7fd7 23 0x134020a3a05360535052f052e021f021c021804121413]⟩,⟨2,0x8c63329,0x110010000112,[.raw 2 0x35f7fd7 27 0x133021e37018735012a6e240a21161d0a180a170a140a1201a015]⟩,⟨2,0x43c53c,0x1010010000211,[.raw 2 0x1df7ff5 31 0x13402233a143928361435282e0a2c01271620061f121d10181e114603781b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15799.length) := [(0xc1423,0,0),(0x182934,0,1),(0x182884,0,2),(0x182c03,0,3),(0x1827db,0,4),(0x1827ea,0,5),(0x182cde,0,6),(0x182892,0,7),(0x182752,0,8),(0x1829d8,0,9),(0x182d0e,0,10),(0x182b93,0,11),(0x182c2e,0,12),(0xc156d,1,1),(0x182712,1,2),(0x182a22,1,3),(0x182979,1,4),(0x1821fe,1,5),(0x182f86,1,6),(0x1824ce,1,7),(0x182ac4,1,8),(0x18277a,1,9),(0x182f0e,1,10),(0x182eb5,1,11),(0x182d6e,1,12),(0xc15ca,2,2),(0x182b85,2,3),(0x1826e7,2,4),(0x182925,2,5),(0x182a5c,2,6),(0x182d91,2,7),(0x182c7d,2,8),(0x18286a,2,9),(0x182711,2,10),(0x182626,2,11),(0x18286d,2,12),(0xc1397,3,3),(0x182f8b,3,4),(0x182736,3,5),(0x18275a,3,6),(0x1826bb,3,7),(0x182c3c,3,8),(0x1825f2,3,9),(0x1826f0,3,10),(0x1827ac,3,11),(0x1826e1,3,12),(0xb77b8f7,3,20),(0x1002a679,3,32),(0xbfad2fb8,3,35),(0xb029966a,3,36),(0x9f0a7c9b,3,43),(0xc11c0,4,4),(0x182ae1,4,5),(0x182add,4,6),(0x182d49,4,7),(0x182410,4,8),(0x182e0a,4,9),(0x182ba7,4,10),(0x182cf8,4,11),(0x182d37,4,12),(0xc15fa,5,5),(0x182576,5,6),(0x182854,5,7),(0x182d6f,5,8),(0x18250a,5,9),(0x182a25,5,10),(0x18270e,5,11),(0x182e56,5,12),(0xc1866,6,6),(0x1826f4,6,7),(0x182b32,6,8),(0x1827f4,6,9),(0x182a3a,6,10),(0x1826ed,6,11),(0x1820d0,6,12),(0xc149f,7,7),(0x183057,7,8),(0x182446,7,9),(0x182597,7,10),(0x1824da,7,11),(0x18297a,7,12),(0xc12d0,8,8),(0x182e76,8,9),(0x182642,8,10),(0x1826b9,8,11),(0x182569,8,12),(0xc1285,9,9),(0x182ace,9,10),(0x182b9f,9,11),(0x182db0,9,12),(0xc15a0,10,10),(0x182b1f,10,11),(0x18254f,10,12),(0xc1848,11,11),(0x182b5a,11,12),(0xae14640d,11,52),(0xc1381,12,12),(0x3f13fd,13,46),(0x159804ed,13,53),(0x2a62f39,14,52),(0x9fee667,15,46),(0xff83ed1,16,46),(0x2b82e5e7,16,53),(0x2ae7d23,17,54),(0x9d32411,19,54),(0x127043cd,19,59),(0x227e793f,20,54),(0x41afc28,21,54),(0x2e2d77d3,24,36),(0x283228d,24,39),(0x5067429,24,46),(0x245b8347,24,49),(0x2743d0c,24,53),(0x13b8c677,25,29),(0x8b8b32,25,49),(0x49491b26,25,52),(0x2fbc831,25,54),(0x16e7d6e,26,54),(0x37f3dd91,29,36),(0x14577e5,29,39),(0x4daeb4f,29,53),(0x8f5b455,29,54),(0x204b2446,29,59),(0x83c1d7,30,39),(0x1b0a4e7a,32,46),(0x47b92ea,32,54),(0x1c6f1a41,33,54),(0x2d4e9efe,33,59),(0x1da68a38,34,53),(0x19b227c9,35,43),(0x134f4c4,36,39),(0xfaff25a,36,46),(0x9ac0bdb1,36,49),(0x88d7a4ef,36,56),(0x90f517b7,36,59),(0x230b7cd,39,51),(0x42f47a7,39,52),(0x4706845,39,57),(0xbb18fca,39,59),(0x11d912e5,44,59),(0x3c19fe2,46,52),(0x24d443b2,46,57),(0x74e0efc4,50,52),(0x393688b7,51,53),(0xd864240,51,56),(0x45c2329,51,59),(0xdbc2b3f,52,52),(0x3e291cbf,53,57),(0xaf1b830e,53,58),(0x56029244,54,56),(0x4dd9e04e,54,59),(0x70b7639c,56,57),(0x175a19bd,56,58),(0x360a51b7,57,59),(0x284dd709,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(84128,![24,-1,-40,2,-14,9,-21,2,15,4,10,1,1]),(7806,![21,-6,-8,1,17,10,17,-40,-21,-31,20,2,7]),(0x3f1834,![1,-4,2,2,2,0,-3,0,3,-3,-2,-3,1]),(0x820d0,![7,-40,17,20,18,-1,-26,2,28,-28,-16,-28,12]),(0x919f4,![22,-16,-27,1,-31,23,24,2,16,-12,24,-40,-24]),(0x1aa96,![17,-5,-37,2,2,40,-38,-13,-33,9,15,16,21]),(0xa4c55,![23,40,-26,-4,8,-34,38,-35,-13,2,33,29,-11]),(0xcfd7e,![8,-25,5,-4,28,-6,-2,-31,12,-40,6,-8,18]),(0x36f26,![11,-4,1,40,2,-11,-2,7,-8,-3,1,-3,1]),(0x793a8,![12,16,-27,0,0,-17,-39,-4,9,28,0,40,24]),(0xf36fa,![17,-2,-30,15,-20,30,17,-13,-40,-2,26,8,11]),(7862,![5,-32,-4,40,-6,-20,-2,4,21,-16,11,-8,24]),(0x17e4cfe,![0,1,-1,-1,1,0,-1,-2,-2,0,1,4,3]),(0x2e0b2db,![3,-3,-1,4,0,1,0,-2,-1,-3,2,-2,1]),(0x6b456,![25,24,-2,11,11,40,-38,10,-40,26,-23,-9,-33]),(0x390c7,![26,11,-1,-36,40,-8,-11,-35,24,-26,-8,-9,-20])]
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
theorem conclusion : AffineWireTree.Solves t15799 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15799

namespace W113Vega13.C00.N15801
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15801
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15801.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,7081,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020139020404]⟩,⟨2,0x19b75,0x110201010001,[.raw 2 0x35fddfd 8 0x12f020137020104]⟩,⟨2,0x1a232,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,1135,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013902]⟩,⟨2,0x2daf2,0x1021011010011,[.raw 2 0x1f75df5 19 0x531052b0220021d02190218020d0a0f013902]⟩,⟨2,10672,0x112001010011,[.raw 2 0x35fddf5 6 0x13802013702]⟩,⟨2,0x38031,0x1002110101100,[.raw 2 0x1fd775f 6 0x13702013802]⟩,⟨2,0x1d5bc,0x110110000112,[.raw 2 0x35d7fd7 25 0xa3605340533052e0a24041f061d0418021304101915013502]⟩,⟨2,4294,0x1001010211011,[.raw 2 0x1f77d75 12 0x13a0222040139012c012b06]⟩,⟨2,26444,0x110100201100,[.raw 2 0x35dff5f 22 0x13902012a01290128012701261421141a461901af11]⟩,⟨2,0x1be3a,0x110010000112,[.raw 2 0x35f7fd7 27 0x133021e37018735012a6e240a21161d0a180a170a140a1201a015]⟩,⟨2,29623,0x1010010000112,[.raw 2 0x1df7fd7 21 0x13402053905370536052c041d041902121e030a11]⟩,⟨2,20443,0x1010010001112,[.raw 2 0x1df7f57 21 0x13102053905370536052c041d041902120a030a11]⟩,⟨2,36882,0x1010010000211,[.raw 2 0x1df7ff5 33 0x134020f3a193819360a35282e4b2c02270620141d061c1418161101c80301821b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15801.length) := [(2634,0,0),(5825,0,1),(6154,0,2),(5748,0,3),(5656,0,4),(5634,0,5),(5607,0,6),(5802,0,7),(5658,0,8),(5720,0,9),(5539,0,10),(5996,0,11),(6092,0,12),(2643,1,1),(5683,1,2),(6397,1,3),(6003,1,4),(5645,1,5),(5598,1,6),(5601,1,7),(5827,1,8),(5605,1,9),(5580,1,10),(5709,1,11),(5645,1,12),(0xa544e,1,17),(0xfd2f4,1,29),(0x3036d,1,39),(0x128fe2,1,44),(0x5d9dc,1,51),(0xad38d,1,53),(0x13d75f,1,54),(2545,2,2),(5740,2,3),(5508,2,4),(5911,2,5),(5649,2,6),(5649,2,7),(5629,2,8),(5802,2,9),(6034,2,10),(5665,2,11),(5635,2,12),(2201,3,3),(5664,3,4),(5643,3,5),(5729,3,6),(5851,3,7),(5585,3,8),(5782,3,9),(5688,3,10),(5619,3,11),(5797,3,12),(3663,3,39),(2401,4,4),(5868,4,5),(6181,4,6),(5962,4,7),(5816,4,8),(5874,4,9),(6209,4,10),(5290,4,11),(5202,4,12),(2719,5,5),(5603,5,6),(5912,5,7),(6305,5,8),(5692,5,9),(5358,5,10),(5453,5,11),(5616,5,12),(2084,6,6),(5727,6,7),(6168,6,8),(5826,6,9),(5114,6,10),(6607,6,11),(7385,6,12),(2687,7,7),(5048,7,8),(5613,7,9),(5878,7,10),(6081,7,11),(5840,7,12),(0x66561,7,53),(2055,8,8),(5738,8,9),(6291,8,10),(6465,8,11),(5971,8,12),(2832,9,9),(5659,9,10),(5615,9,11),(5500,9,12),(2539,10,10),(5849,10,11),(6286,10,12),(2216,11,11),(4163,11,12),(0x165131,11,52),(1652,12,12),(0x1de03,13,46),(0x2ebe1,15,58),(0x7b0ae,16,46),(0x422c3,16,52),(0x717a2,16,53),(0x465ce,16,58),(28669,17,36),(1392,18,24),(56427,20,54),(0x2cfcd,20,58),(0x221ae,22,58),(0x5118f,24,36),(29388,24,39),(0x7288a,24,46),(0xc0b56,24,52),(0x2d602,24,53),(0x33509,24,54),(82079,24,55),(46643,24,58),(0x1f665,25,29),(93322,25,49),(0x475ba,25,52),(0x7749d,25,53),(0x8e52a,25,56),(0x986e6,29,36),(7244,29,39),(0x68323,29,51),(0x3950f,29,53),(0x474ff,30,46),(0x58952,30,52),(0xbf37f,30,57),(4916,32,39),(0x2473b,32,46),(0x36301,32,57),(2652,33,39),(0x152e2e,35,58),(0xd222a,36,46),(0x26361a,36,49),(0x89b20,36,52),(0x39ab9,36,53),(0xa4661,36,56),(0x4ba09c,36,57),(1184,39,39),(30696,39,49),(75017,39,51),(10344,39,56),(3896,39,57),(7257,40,58),(0x480c6,44,57),(0x6c390,46,54),(76469,49,54),(0x31334,49,58),(0x27052b,51,52),(0x1e3ef9,51,53),(0x47143,51,56),(0xa5924,52,54),(0xaea2c,52,58),(0x98b6d,53,58),(0x1a63db,54,56),(0x14e2cd,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(27048,![0,1,0,0,1,-1,-4,-1,0,2,-1,4,3]),(55080,![2,0,-3,0,-3,1,3,0,0,1,2,-3,-4]),(124,![20,0,-30,0,-28,11,26,-2,4,6,25,-28,-40]),(833,![7,0,-23,0,-4,24,-2,-23,-40,8,20,27,21]),(1827,![0,22,1,-40,-4,-2,1,6,-4,2,0,-3,4]),(400,![6,-3,-17,0,-1,-1,-40,5,24,7,-9,12,35]),(1137,![15,-4,-40,0,-17,25,8,-22,-17,16,22,6,1])]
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
theorem conclusion : AffineWireTree.Solves t15801 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15801

namespace W113Vega13.C00.N15802
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15802
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15802.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2d330,0x1002110101100,[.raw 2 0x1fd775f 6 0x13702013802]⟩,⟨2,0x186a2,0x110201010001,[.raw 2 0x35fddfd 8 0x12f020137020104]⟩,⟨2,79122,0x110201010011,[.raw 2 0x35fddf5 8 0x12f020104013702]⟩,⟨2,87516,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020139020404]⟩,⟨2,9093,0x1021011001011,[.raw 2 0x1f75f75 10 0x12b020304013a020404]⟩,⟨2,17923,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,49294,0x110110200110,[.raw 2 0x35d7fd7 19 0x53a0533021e021d0219021802100a0f013502]⟩,⟨2,12884,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,95485,0x110110200100,[.raw 2 0x35d7fdf 10 0x13a0207040135020104]⟩,⟨2,74544,0x1021011011011,[.raw 2 0x1f75d75 21 0x531052b0220021d02190218020d14030a11013a02]⟩,⟨2,0x343b5,0x110010000112,[.raw 2 0x35f7fd7 29 0x13302053a0f372d3505341e240421081d081704140213021202113c19]⟩,⟨2,58574,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013902]⟩,⟨2,16486,0x1010010000211,[.raw 2 0x1df7ff5 30 0x13402193819361935642e01962c02270326321d1418281103f40301fa17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15802.length) := [(7214,0,0),(14686,0,1),(15153,0,2),(15064,0,3),(14810,0,4),(15639,0,5),(14050,0,6),(15082,0,7),(14816,0,8),(15481,0,9),(14629,0,10),(15288,0,11),(15161,0,12),(0x3b006,1,1),(15082,1,2),(14983,1,3),(14803,1,4),(15352,1,5),(14365,1,6),(15123,1,7),(14828,1,8),(15346,1,9),(14783,1,10),(15029,1,11),(15119,1,12),(0x79b2b,1,13),(0x16c3c7,1,17),(0x5a083,1,29),(0x9a55b,1,51),(7448,2,2),(14950,2,3),(14981,2,4),(14667,2,5),(15405,2,6),(14920,2,7),(15068,2,8),(14728,2,9),(15119,2,10),(14834,2,11),(14887,2,12),(7472,3,3),(15003,3,4),(14949,3,5),(14907,3,6),(14981,3,7),(14944,3,8),(14975,3,9),(14931,3,10),(14894,3,11),(14974,3,12),(0xe51a3,3,32),(0x50795,3,43),(0x14c6b2,3,46),(0x46fa8,3,53),(0x1f0c94,3,57),(0x1e76fa,3,58),(7494,4,4),(15035,4,5),(15130,4,6),(14970,4,7),(15000,4,8),(14861,4,9),(15029,4,10),(14946,4,11),(14789,4,12),(6991,5,5),(16055,5,6),(14445,5,7),(15322,5,8),(14306,5,9),(15335,5,10),(15232,5,11),(15160,5,12),(7348,6,6),(16166,6,7),(14514,6,8),(15317,6,9),(14817,6,10),(13396,6,11),(13681,6,12),(7516,7,7),(15205,7,8),(14405,7,9),(15384,7,10),(14471,7,11),(14507,7,12),(7398,8,8),(15211,8,9),(14785,8,10),(14712,8,11),(14838,8,12),(7349,9,9),(15124,9,10),(15615,9,11),(15518,9,12),(7447,10,10),(14429,10,11),(14601,10,12),(7990,11,11),(15978,11,12),(0x17a294,11,52),(7963,12,12),(0x189a3,13,46),(0xc60ec,13,53),(36917,17,51),(0x2114f,19,56),(6193,20,39),(37762,24,24),(14508,24,25),(0x362ba,24,35),(24801,24,39),(57979,24,44),(51327,24,46),(0x873a7,24,49),(0x2fc87,24,52),(0xbeef5,24,54),(0x2fb1a,24,55),(0x30d27,25,29),(21590,25,32),(0x35825,25,43),(0x914dd,25,46),(0x51ee0,25,49),(0x99cae,25,52),(0x322a4,25,53),(0x84253,25,57),(0x6701e,29,36),(0x4fba2,29,43),(0x64d0c,29,58),(79545,30,46),(0x23df9,31,52),(0x4bdf2,32,36),(4877,32,39),(0x61059,32,46),(7416,35,39),(0x1057d0,36,46),(0x375bd3,36,49),(0x1228b8,36,53),(0x1bb821,36,56),(0x330b4e,36,57),(0x124dbf,36,58),(1845,39,39),(24539,39,46),(5909,39,49),(36530,39,51),(0x18891,39,52),(14805,39,54),(89167,39,56),(76307,39,57),(44,43,43),(0x57a18,44,44),(57178,44,46),(48126,44,51),(68354,44,52),(0x5b613,44,54),(0xb2fb3,44,58),(17591,46,54),(0x1d53f,49,54),(82381,49,55),(0x11f25c,50,52),(0x189608,51,52),(0x1bbb31,51,56),(0x168952,52,54),(0x846e8,53,54),(0x28a7a6,54,56),(0x28d9c8,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(496,![13,7,-6,0,-4,-2,-35,-22,-1,13,-11,40,36]),(40268,![2,-1,-4,0,-3,2,-1,-2,1,1,3,-1,-2]),(4,![23,14,-11,0,1,-36,40,-21,14,-24,14,14,9])]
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
theorem conclusion : AffineWireTree.Solves t15802 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15802

namespace W113Vega13.C00.N15803
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15803
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15803.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x55f8678afb11ac0704,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x485c653481f77dab6,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩,⟨2,0xd1bfe17ad91b88a828,0x1000210101100,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,0x1508893d370d518f92,0x110201010001,[.raw 2 0x35fddfd 8 0x12f020137020104]⟩,⟨2,0x59bbe6399a2669f91a,0x110201010011,[.raw 2 0x35fddf5 8 0x12f020104013702]⟩,⟨2,0x5831ab6264131a55d6,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x3c3142ffcd3170ee1a,0x1001010101102,[.raw 2 0x1f7775f 19 0x237013602350131012e020b030d012f020104]⟩,⟨2,0x45b15742cac059738,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0xf91cc870b0b98d37e,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xf68a8ce6a3facc90,0x100101211100,[.raw 2 0x37ddd5f 10 0x12c020304012b022204]⟩,⟨2,0xfd040006807f053e,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0xe2aa8bd80d6ae55c4,0x110010000102,[.raw 2 0x35f7fdf 21 0x1360205380a350221021d02170214021314010f11]⟩,⟨2,0x4200bb896f656d9d52,0x110010001102,[.raw 2 0x35f7f5f 25 0x1360203040a380a350534052c0221061d0419041404131413]⟩,⟨2,0xb98ecdbccd83c48,0x110010001112,[.raw 2 0x35f7f57 40 0x13202089a3832360aad3504bf3403db2c092a012901fa2501c822058a1d501901961828130adf1b]⟩,⟨2,0x2ea6cbe008bd966a76,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13802052e3c230620021e0e1d021c021a04160413060d2d15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15803.length) := [(0x12d5e450b56203e6f54,1,17),(0xb136ddc6852ebf0cf8,3,33),(0x8b6f0cee84aa413dca,3,38),(0xd768f90db304fb0e6,3,40),(0x149adb90bb7d1390e4,11,26),(0x867fc9e73ea5e7ecf8,11,52),(0x6f5b6a264fc0614c,13,17),(0x2b1b8be8747c1d968c,13,25),(0x2d35fd645f252ebda,13,39),(0x25cbb46eb3ba2b3392,13,49),(0x1235bfa78c56f3bb118,13,52),(0xf2b9bfe8ab7cf5aa64,13,53),(0x4ab25ccd5915a8a472,13,56),(0x2830ac862ee37ef700,14,25),(0xa76879945c5ea87996,14,51),(0x4554672fb2182a1c82,15,54),(0x130a6b2d2d967e224,16,39),(0xab00ffabcb7af9ebae,16,53),(0x5c79109a55cb7febc0,17,17),(0x48cd691b1cd5a95ac4,17,24),(0x11fc43b5a863b1e0528,17,35),(0x7a958b170ba87accc,17,50),(0xdf8550d065c2382094,17,51),(0x2772860d23333a0e,20,39),(0x8a6971fa6cadcfa826,20,54),(0x1ef25ee9f21bf4934c,22,25),(0xab8867491e9d415f00,22,56),(0x332b3ffd65fd9e2d44,24,24),(0xe271f8bd3fe10054e8,24,25),(0xe6f85ee995a0e3d20,24,39),(0x11b862fe5cf9f43c66,24,46),(0x98024b7bba8f6582ee,24,54),(0x45c980b5a4fa29e4c6,24,56),(0x16963d903549680db4,25,25),(0x9bf059640a38e950c,25,26),(0x64a576caa92091b6,25,39),(0x931c9142f5aa0deaf2,25,49),(0x4e67df57923d9c713a,25,52),(0xa86c67a224b6dd3854,25,53),(0x7b37690e908b918b6a,25,54),(0x3dc1a4e4cd8b705864,25,56),(0x28e0f27f0b6de1bc39c,26,35),(0x87b00676d205b827c,26,39),(0x9950aee213e1bed0f0,26,50),(0xc2696731baee83f5ae,26,51),(0x106972018ecf5a56f18,26,56),(0x16110337510e8741774,27,35),(0x20c205512878cbfc,27,39),(0x95dff9d2bc5bee4a6c,29,29),(0x10b14a15a0f787fbfe0,29,46),(0xd90fea72a2808be98,30,32),(0x3f17c4445320f60ee,30,39),(0x78219608009f146b1c,30,43),(0x25739912bff2399e7c,32,32),(0x402193ea678b0e7d38,32,44),(0x15335c4e1ebb3618292,32,46),(0x6b7155b0160060da08,33,50),(0x2188852ce0c0e12588,34,46),(0x1812255becb27e807a,35,38),(0x3de1f9323c280f37a,35,40),(0xfee24f493ffc784ea,35,41),(0x313bf7a85b5d5a4ed2,35,42),(0xbf7c157df9573af0,38,50),(0x15dd1004f9f27b3b0a,38,54),(0x308133711bbb22040c,38,56),(0xe46bda5367f39d26,39,39),(0xbd9bdcc5f4b89959,39,41),(0x4dded0db3a94b4ee5,39,44),(0x23770c2ea1150f097,39,51),(0x1c23ccf18440cb0cc4,39,52),(0x5eed1f1056f485ea5,40,53),(0x7a72c68b15bf881ad,41,46),(0x1e6504cef649cf8cc65,44,52),(0xee71574d2560ae55d5,48,56),(0x2f0d839ca0c0dedd22e,49,50),(0xa90ad6cd5a16591370,52,54),(0x3f97315b959ec5b8521,52,56)]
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
theorem conclusion : AffineWireTree.Solves t15803 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15803

namespace W113Vega13.C00.N15808
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15808
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15808.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x2ddc6,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x45d9b,0x110010000112,[.raw 2 0x35f7fd7 19 0x133020a350a24011d011b0118011401120a0f]⟩,⟨2,0x20956,0x1001010101112,[.raw 2 0x1f77757 29 0x53905360a3505322331282e0127061a02180a12021102104119012f02]⟩,⟨2,0x3acee,0x110101010002,[.raw 2 0x35dddff 29 0x12f02053905360a3505322331282e0127061a02180a12021102104119]⟩,⟨2,0x199ed,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13802013a022204]⟩,⟨2,46765,0x110121001100,[.raw 2 0x35ddf5f 17 0x13a02053905311422021d06190218140d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15808.length) := [(11910,0,0),(24259,0,1),(24635,0,2),(23919,0,3),(24247,0,4),(23940,0,5),(24260,0,6),(23995,0,7),(23840,0,8),(24262,0,9),(23666,0,10),(23971,0,11),(24029,0,12),(11896,1,1),(23598,1,2),(24290,1,3),(23898,1,4),(24105,1,5),(23889,1,6),(24168,1,7),(24205,1,8),(23897,1,9),(24339,1,10),(23976,1,11),(24122,1,12),(11413,2,2),(24185,2,3),(23676,2,4),(24496,2,5),(23439,2,6),(24089,2,7),(24461,2,8),(23940,2,9),(24666,2,10),(24203,2,11),(24137,2,12),(93252,2,39),(11825,3,3),(24232,3,4),(24144,3,5),(23985,3,6),(23685,3,7),(23988,3,8),(24000,3,9),(23845,3,10),(24440,3,11),(23957,3,12),(0x105b25,3,25),(0x59238a,3,34),(0x11b1ee,3,51),(0x1eb37,3,55),(11900,4,4),(24295,4,5),(23681,4,6),(24208,4,7),(24232,4,8),(24070,4,9),(24265,4,10),(24000,4,11),(24354,4,12),(11814,5,5),(24370,5,6),(24139,5,7),(23835,5,8),(23908,5,9),(23853,5,10),(23746,5,11),(24021,5,12),(11948,6,6),(24063,6,7),(24262,6,8),(24280,6,9),(24362,6,10),(24207,6,11),(23827,6,12),(11867,7,7),(24023,7,8),(24120,7,9),(23866,7,10),(24377,7,11),(23806,7,12),(11930,8,8),(23985,8,9),(23826,8,10),(23963,8,11),(24025,8,12),(12135,9,9),(24060,9,10),(23849,9,11),(23652,9,12),(0x10b014,9,57),(11845,10,10),(24127,10,11),(23940,10,12),(11811,11,11),(24265,11,12),(12130,12,12),(2977,14,39),(11748,15,39),(351,16,39),(3178,17,39),(0x35a52,17,51),(0xbdba2,17,55),(0x4c515,17,57),(0x58524,18,34),(10892,18,39),(0x5da46,18,55),(3599,22,39),(0x149657,24,36),(627,24,39),(9677,24,43),(0xcf1b4,24,46),(0x78d51,24,52),(0x6600e,24,53),(0x1ec92,24,56),(0xb83d7,24,57),(0x3167b,25,29),(0x1fe50,25,43),(0x41a4b,25,53),(67691,25,56),(22299,26,39),(6993,27,39),(0x1a5542,29,36),(0x1c1d6,29,44),(0x3efbf,29,46),(78726,29,47),(0xc3fff,29,51),(73813,29,55),(0x1e803,29,56),(0x78d54,29,57),(0x3a550,29,58),(43272,31,55),(0x7b188,34,36),(0x178f52,34,53),(0x16ad98,34,56),(0x14e3c5,34,58),(0xc2f69,35,36),(0x3abac5,35,46),(0x1c07a5,35,49),(0x29a07b,35,52),(50977,36,38),(0x2b69f5,36,43),(0x2ed33c,36,52),(0x234aa,36,53),(0x61ffc,36,55),(35160,38,46),(25815,39,46),(40873,39,48),(4003,39,50),(4058,40,43),(0x117d77,43,43),(0x5bf6d,43,53),(0x4730d,43,54),(0xa2648,43,57),(0xec368,44,46),(0x7e5d2,44,52),(0x50815,44,57),(0x5483d,46,51),(0x1b64ad,46,52),(0x172aea,46,55),(0x83cda,46,57),(0x22182a,49,51),(0xcd0f3,49,55),(0x73ab9,50,52),(0x2743b0,52,57),(0xa03c1,52,58),(0x155be0,53,57),(0x8fdd6,54,58),(0xc188d,55,56),(87827,55,58),(28894,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1358,![18,-15,-40,8,-18,16,-19,6,15,0,23,3,4]),(61134,![1,-1,-1,-1,-1,0,3,1,0,4,0,-1,-4]),(371,![9,-6,-8,-11,-12,-1,25,7,-3,39,0,-11,-40]),(0x2b0d6,![1,-1,1,3,0,-3,1,3,-1,-1,1,-4,1]),(342,![5,-14,6,34,-3,-25,14,29,-5,-9,9,-40,11])]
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
theorem conclusion : AffineWireTree.Solves t15808 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15808

namespace W113Vega13.C00.N15810
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15810
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15810.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x125900c4c1adb0b2f46eb2a,0x1001010101112,[.raw 2 0x1f77757 27 0x53a053905353731372e052c02270e1a0218121214036417012f02]⟩,⟨2,0x20c841e246a1b2d33cef832,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x210c691e8d33ac8e898e9ec,0x110101020001,[.raw 2 0x35ddffd 29 0x12f02053b193a0f38233705341433052e052c02270620061a16182d19]⟩,⟨2,0xd1ebb3690227d423cd6fb2,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13402012c0209020306]⟩,⟨2,0x2a352ef76bb65b7cb5f3ae,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x221935382ad0c67e4e44c6e,0x110010000121,[.raw 2 0x35f7fdd 6 0x13302013602]⟩,⟨2,0x7f35b2ceb0d3b527fb33d4,0x110010000112,[.raw 2 0x35f7fd7 19 0x133020a350a24011d011b0118011401120a0f]⟩,⟨2,0x224d0be711c2a716df17ec,0x110101010002,[.raw 2 0x35dddff 27 0x12f02053a053905353731372e052c02270e1a0218121214036417]⟩,⟨2,0x13e378361ac66f066ab235c,0x110001021011,[.raw 2 0x35fdf75 26 0x13702193a32341933322c022a01290226141d0a19501801af15]⟩,⟨2,0x48e8914e29f2565ad6984e,0x1001021010001,[.raw 2 0x1f7ddfd 17 0x13b0205320a22041e021d021802100f0d]⟩,⟨2,0x98e687320e1445adb8153e,0x1001011020001,[.raw 2 0x1f75ffd 29 0x13b02283a2337143305320f2e01270a24062116200e1d161812104619]⟩,⟨2,0x84dcbae97a432a2edbe360,0x1001000120011,[.raw 2 0x1f7f7f5 25 0x13a02193b32384b374b334b2f042701261e20141f3c187d15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15810.length) := [(0xfd0a223a66f4be769f841e,3,38),(0x14ba90a9488861e5cbdef5c,3,40),(0x20478bb83ab87602051952,13,59),(0x453a27e33ec3224f36abf5c,14,36),(0x11df9ba936c911440781e6,14,39),(0x451699f6c70a474bf796864,14,59),(0x1ca32ca4904731129c8410,15,39),(0x8a6a8b5cd2da4d1b66722a,16,49),(0x3dba43796f1cdda8723a50,16,53),(0x9e0fbf8301e2a1bf9b9958,17,24),(0x615781067d7cdaf90c5198,17,39),(0x4add19e665ab86255677f98,17,44),(0x2f9f15b95446a1ac5400282,17,55),(0x1dd8d76406b519c24a11a76,17,57),(0xab74d4f89071cf2cfe7d7e,17,58),(0x482355772b149b299867b04,18,24),(0x713312a3906fba2a757599,18,39),(0x7d9a29c265eaac7e8cb322a,18,51),(0x32bbf69762f8f0ad682b0e6,18,55),(0xd85465d94c1987607faa45e,18,58),(0x4e51493ec455fc77a717a4,19,58),(0x485d726378dd8b04d7dd6d8,19,59),(0xf4c08d39d9558b26de347b0,20,36),(0x35be177623eb2afc19563d,20,39),(0x431930f7ff9980855c572b2,20,46),(0x12c37ec679807e716bd5dfc,20,50),(0x1722cd01a889e828f58f4da,20,51),(0x34f5eb5dd63d34307d63e34,20,59),(0xb35eceecb327153df1e0a,22,39),(0x25fefc3274b98d7d25aef7c,22,51),(0x281cc1640407fa4f9035412,22,55),(0x1aa451a0040d88d6ea333d6,23,59),(0xc6a11bfcb566fe91bab3f,24,39),(0x2ddce6e32b3ecdd1725f154,24,57),(0x512f389d10663a4d0e11c9e,24,59),(0x10fc3c135147b01e81117d4,25,29),(0x493a4ae50d48a49639d46de,25,46),(0x393667da0652c96461b9a8e,25,49),(0x23dc77d44242041fb4120e,26,39),(0x1d370c3b67a1c856877eef,27,39),(0x1751e56ac300a3866b035f4,28,34),(0x34d890a02bd319722d5d98,28,35),(0x105d01eecb375bbcd58fa04,29,29),(0x15d42ee27028f4ca22ac38,29,30),(0x68516e6ef0a75246d147e20,29,36),(0x5e279a10490217852b1273,29,39),(0x480408e271fcf30c0715214,29,44),(0x1fde97ec02cb559d3092e50,29,51),(0x30cc1da313e2d481f7d9dc6,29,55),(0x3258e7b527adb3f9e3d9678,29,57),(0x254dd142df1203eb7ea4aac,30,49),(0x19e4b3fec173eae4c81b96c,30,53),(0x25590e4968d7c9dcdf6531e,30,58),(0x708a58d7a68c3bf0728438,31,52),(0x2db2655ee04b41d432256a8,31,58),(0x1565c73f7f2c03fdaee1546,31,59),(0x3cb88b762dd6a5fd4a5a80,32,32),(0x94820c25880a182dd6dd8,33,39),(0x3daed8dd56ade90e067688c,33,55),(0x3004a0bcdfb3cb9ab57cba,33,59),(0x997f1329d79c52eb1eebe8,35,53),(0xef402990820cb69491141e,36,38),(0x83720f8345375231c41250,36,42),(0x1079ff834dec6dccbb55acc,38,46),(0x78ef78f9ec4cb0381d4f6,39,40),(0x5dd1812766af3ea2c2d6a,39,42),(0x7095bf116d0015b2c148da,40,43),(0x15495fe81bebeb1b781c179,40,47),(0x1278c9b07e53c49d0e63dc,40,49),(0x3a1d225943d7826befd2a2,40,53),(0x1b13789821bcc35246d655,41,46),(0x61dd05d28281940ad05516,41,59),(0x8b011aeec3854bb48aee02,42,51),(0xb7b6d9fa6d12a162023444,42,55),(0x5d71d9b88a2d0f61b63f5d,42,58),(0x67fd82fb5c50d7006d65a6,46,46),(0x2cb6950fd037d24cec0992a,47,47),(0x8d9ac8d5a394b9fe2267be,48,57),(0xfced2eacb4b844232f31965,49,57),(0x7e6a37c40ecf65bbbd45e9c,57,58)]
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
theorem conclusion : AffineWireTree.Solves t15810 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15810

namespace W113Vega13.C00.N15811
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15811
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15811.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0xdfc9d983c5401f3c5114,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x36d36db4c613c00be034,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13402012c0209020306]⟩,⟨2,0x19f0638d0562ef088bcb8,0x110010000112,[.raw 2 0x35f7fd7 19 0x133020a350a24011d011b0118011401120a0f]⟩,⟨2,0x9f238ffcc34fd7aabf38,0x1001010101112,[.raw 2 0x1f77757 27 0x53a053905353731372e052c02270e1a0218121214036417012f02]⟩,⟨2,0xcff87282291275cf12c8,0x110101020001,[.raw 2 0x35ddffd 32 0x12f024b3a4138733714344133142e0a2c0627142312200e1a4c18041101961b]⟩,⟨2,0x3b38fde78b3fcd430f34,0x110001021011,[.raw 2 0x35fdf75 26 0x13702193a32341933322c022a01290226141d0a19501801af15]⟩,⟨2,0xc49216bf978f73c26fd8,0x1001011010021,[.raw 2 0x1f75dfd 6 0x13802013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15811.length) := [(0x110a889bd8319c9a7bb030,3,34),(0x9de86e4c1defd5ea6a54,3,40),(0x790485ebdbe6ec604d4,14,39),(0x6768b5f3f0f2ca234ba0,17,24),(0x6386f6ab64b2fb435b8,17,39),(0x602a06cb92e1d2859a3c,17,44),(0x36dfa096b13b12a6813b0,17,51),(0x37aa9a746c95198223b70,17,55),(0x1637efd6955256a3764e4,17,57),(0x15a7758b7b12b8947f8f8,18,24),(0x9969605c06294081518,18,34),(0x2ed09ad13b9205a31090,18,39),(0x9a2145020e38c620d7c,18,55),(0x4026518328f59e63a10f8,18,58),(0x72b7078280981b1397e,19,39),(0x1dfad4940c1ce895aa898,20,36),(0x1308ff18cd0cc415aa78,22,39),(0x5644d49ba3fc3d102dc0,24,31),(0xcb4abe2282bf1b642798,24,36),(0x33b614e31cc425929f018,24,46),(0x294aba8d267f38f118494,24,49),(0x3fb517642215868d5788,24,52),(0x4326c001aea803249f430,24,56),(0x9633513542ceab42cb8,24,57),(0x13e96f9c2c3921e5288a0,25,29),(0x506d3ad8122515b08660,25,43),(0x1baf202d5724e341c3e20,25,46),(0x9ead6216ce9d176ef06c,25,48),(0x32dac5c60d08e056c9348,25,49),(0xe0987e34e717eabf172c,25,52),(0x184eaabcbe13f4bdc9930,25,53),(0x19a07ea9c8ab1e85a4ac,26,39),(0xdcc567dbfdeec5042e8,27,39),(0x4a5980b66558ffa8c4e,29,39),(0xb8f6cab25d0a555d2fc0,29,44),(0x1655146d0a8d4403e84c4,29,47),(0x1f6c33bda78d78ddeb3e0,29,51),(0x1513cac52de27695fd410,29,55),(0x30517f114827afd467ed4,29,56),(0x539a6f6cc27ee75dc760,29,57),(0x7b11a296136caec6ccf0,30,46),(0x2b843e91ca4be7044e940,31,51),(0x302a437c67acfde65e714,31,55),(0x2152e50d93f2ae0e13174,31,58),(0x546234999721dad82080,32,44),(0x1b5f7fcf2fbeab0880dc,33,39),(0xe0d896d0e8458e70a818,33,51),(0xb030658884791b015132c,35,46),(0x6c2e4ab312ed049aaead8,35,52),(0xdb1da6c0bac11418d1e8,35,53),(0x1373d187fcbd92b51968,36,38),(0x1e842f36e04fcaf383a8,36,40),(0xc5b9a1ad0659fa6d98210,36,43),(0x5f7c0b5b8e32d6c8654bc,36,48),(0x67c7c09178681865828e0,36,50),(0x1cc66eb1f9668abd383a,38,46),(0x143942787beff280a44,39,39),(0x33728aecd794365b3799,39,46),(0x1a24a574341b858793fd,39,48),(0x15ec875af56951198fcc,39,54),(0x13fec9312f1506155a4,40,40),(0x4bbd6194da5864657912,40,43),(0xa1685c6a0df4bf5450a,40,46),(0x4d909cb49dcc024d96bc,40,47),(0x235adfd7c3c1b09c9dd2,40,58),(0x70b188bd75d9d644bba8,43,46),(0x16719d642ce521ccde6c8,44,44),(0x3a37f8c43fcaaf5d66ba2,44,58),(0x2b9b6f9ee0ba4ad2b2380,46,47),(0x1b3506ee61671eebdc7c2,46,51),(0x36c87b9b4277ee7e82d4c,46,55),(0x125050aad6bd98fb77d9a,47,55),(0x46c580103fd80f3265d88,47,59),(0xc1f1ee63f1d8e0b3b2bb4,48,51),(0x604917fc9868e393fb3c,48,57),(0x491a69673b1dbc32f755a,49,51),(0x18fc78f95645ccaaab3d4,50,58),(0x461f6976315bb950a58f8,51,53),(0x1dcae70b5070a93ed1f5a,51,59),(0x559439cc50b164406aea0,52,55),(0x56ff748ca79fb5112695c,52,57),(0x8533a70752983c549e768,53,55),(0x2101399ebd1c9f2c3954a,53,57),(0x52d3f6557f5f2ab04ca5a,57,58)]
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
theorem conclusion : AffineWireTree.Solves t15811 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15811

namespace W113Vega13.C00.N15813
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15813
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15813.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x228f5689ec75b15cc6fa,0x1101002010011,[.raw 2 0x177fdf5 8 0x13a020139020704]⟩,⟨2,0x1a3341e9371849c8ef54,0x1101001010012,[.raw 2 0x177ddf7 36 0x13a020196395f327831018c2f01c32e062801962428220e1c3418081404120e1002981b]⟩,⟨2,0x148d15b395d8ab7e73f2,0x110001000211,[.raw 2 0x35fdff5 26 0x13a0139013306012a01290128012701261421141a461801af11]⟩,⟨2,0x12fbb94ef4f661d2f3a8,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2c232a2cf8f058fff36,0x1001010121110,[.raw 2 0x1f77757 29 0xf3a1e370f3405330a2e01271e230220021d02191a181e012819012f02]⟩,⟨2,0x15395a23b6eab682be4,0x1001010101112,[.raw 2 0x1f77757 27 0xa3a05360f350a323c31462e02270e1a0618141204107817012f02]⟩,⟨2,0x22e921c3fefd4e3da5a4,0x110101020001,[.raw 2 0x35ddffd 29 0x12f020f3a1e370f3405330a2e01271e230220021d02191a181e012819]⟩,⟨2,0x11a29a6a1b66bde82842,0x110101010002,[.raw 2 0x35dddff 27 0x12f020a3a05360f350a323c31462e02270e1a0618141204107817]⟩,⟨2,0xd018d452b63f558e958,0x110010000112,[.raw 2 0x35f7fd7 21 0x13302053905350531021d02180217021302120f11]⟩,⟨2,0x1f6577e1ce12282bcac8,0x110010000121,[.raw 2 0x35f7fdd 6 0x13302013602]⟩,⟨2,0xe2b7ad92e6059256104,0x1001110120100,[.raw 2 0x1f577df 25 0x53a14341430052e232c01290a250a23061d24185015013702]⟩,⟨2,0x506c3d37ed204fb197a,0x1001012010011,[.raw 2 0x1f77df5 8 0x138020139020b04]⟩,⟨2,0x6eaea0e2a5267e127ce,0x110102101100,[.raw 2 0x35df75f 8 0x139020b04013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15813.length) := [(0x381c839097c04b21a8c,3,38),(0xb07109e9bdae9b00c40,13,36),(0x8a4ae8ef4c56cb61d84,16,43),(0x2ddc9512484196c12826,16,52),(0x26376f4486b7ecf684c,16,58),(0xf88fca2dc37487d7d8,17,24),(0x30c772f4caf93886359c,18,25),(0x46b6e40cf860b837974,18,29),(0x13163d76354ebb9cf6bcc,18,34),(0x3cf82c29d1ab6205732,18,39),(0x1f6d714b52dddb5bc0e8,18,52),(0xda85b9d362224195c6a4,18,55),(0x2e37f4001582cdd7d4,19,39),(0x3fe0ad085ca5edfb50,20,39),(0x48c1535aeec26a8275e8,20,51),(0x179707d8f493a8bc46c4,20,52),(0x1213175a9892c756acdc,21,51),(0xde32963a44b6183c77c,22,51),(0x3b896585642cdc966af0,23,24),(0x1f1b0b446a28cb5ca084,23,29),(0x24e2d3316688316c1c6,23,39),(0x409f72be6144f86f98c,24,24),(0xe10153f46db81b050ac,24,30),(0x10590674dba8028ce0a,24,38),(0x3bd5c36cf2acacc965e,24,39),(0x53124b79fd2e169eb3e,24,40),(0x12f39d4960c1df5a5d68,24,44),(0x1ef6c6b1f6798112b48,25,40),(0x48f698b8ecca60814e96,25,43),(0x553d427a4de520b348e8,25,46),(0x3f20b6e1178081dcbc28,25,50),(0x1df0560619a68883f6f0,27,55),(0x2eb0f4f3ed11c8e5b48,28,39),(0x13469b8225983cb1bb8a,28,51),(0x1343a2693cc4cc2acd50,29,31),(0x3b4d87c6ed62b3dd4a48,29,36),(0x34aca8901a798fbd000,29,39),(0x19fd697399d122e5d9a,29,40),(0x29333583e681e2f0e0be,29,44),(0x3549fda207895f1acaa2,29,47),(0x1035d12ed1903cd28302,29,52),(0x41e23f83c517ced6e13c,29,57),(0x5b787597580c0dc9fa,30,39),(0x2f400dcb715638f88188,30,46),(0x6cfe8a5b8129fd452ab4,30,51),(0x47a7a3ff9b0ccd943d9e,30,57),(0x798829c931e0c9961538,31,35),(0x2a8241315200d8387ba,31,39),(0x108e188aabcc409236a6,31,51),(0x41f65ca8c756d2b58c9e,31,55),(0x32b75f69c20630546054,32,44),(0x16506f696ab07d997708,32,57),(0x7024e7ad4e1a5bd4fe2,33,51),(0x22c5443fb30fb10dbf8,34,40),(0x2c3bd68c8c982379e92,36,38),(0x82ebc102cbd0840edc8,36,39),(0x9ab091dc33ab3c5fedb,38,46),(0x1bff1b665e74cd95168,38,47),(0x120d0af4d85fb27add8,38,57),(0x7f17c57fdec72544a0,39,46),(0xb0affa9f43ac7674561,39,54),(0x3ce5200a2b8ba283388,39,57),(0x4154c5df0b9916696c7,40,43),(0xb6798fd421bd4d8efa1,40,47),(0x65d7c3ed59678adbc92,40,51),(0x56adf40609768214f45,40,52),(0xc818341e2aeb21865af,40,55),(0xdfffd4bc82bae9b1583,40,57),(0x19fe41a8fb5d48a18b2,41,43),(0x2c65c2b1b22640cc5,41,58),(0xa2365426fb3dd5ba79,42,55),(0x5a99fb327ee76e47ab07,43,43),(0x115b9449d03d7da371ba,44,44),(0x45c9567b7db013a6e0ce,46,55),(0x8e6d6ab582bda41bcc80,46,57),(0x24e1ff3e16554da953ab,50,57),(0xb8341c81c6e4b19cb7f,51,57),(0x585d87de636b6d5c6b67,52,58),(0x99479d24459c0c925ec9,55,57)]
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
theorem conclusion : AffineWireTree.Solves t15813 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15813

namespace W113Vega13.C00.N15814
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15814
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15814.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x2db69,0x110010000211,[.raw 2 0x35f7ff5 25 0x133020a3905380536053505340221021d0618021508111e15]⟩,⟨2,0x21717,0x110010000112,[.raw 2 0x35f7fd7 21 0x13302053905350531021d02180217021302120f11]⟩,⟨2,0x1f825,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,28942,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,38871,0x110001021011,[.raw 2 0x35fdf75 27 0x137021e340f30052e282c142514220a1d041928180213040d5a17]⟩,⟨2,0x2b08e,0x10120101100,[.raw 2 0x3ddf75f 8 0x13a020138020b04]⟩,⟨2,0x1d074,0x1001110120100,[.raw 2 0x1f577df 27 0x1e340f30052e282c142514220a1d041928180213040d5a17013702]⟩,⟨2,0x2cdb4,0x1101021010011,[.raw 2 0x177ddf5 8 0x138020b04013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15814.length) := [(1387,0,0),(2085,0,1),(2047,0,2),(3096,0,3),(1802,0,4),(2133,0,5),(1874,0,6),(3214,0,7),(3424,0,8),(2783,0,9),(3508,0,10),(1227,0,11),(2321,0,12),(1286,1,1),(3329,1,2),(2302,1,3),(3125,1,4),(2669,1,5),(2357,1,6),(2246,1,7),(2291,1,8),(2526,1,9),(1789,1,10),(3238,1,11),(2427,1,12),(47706,1,39),(1442,2,2),(1804,2,3),(3499,2,4),(2620,2,5),(3616,2,6),(1378,2,7),(1151,2,8),(1927,2,9),(1578,2,10),(4667,2,11),(3695,2,12),(1401,3,3),(1894,3,4),(2446,3,5),(2223,3,6),(2884,3,7),(2942,3,8),(2702,3,9),(3183,3,10),(1508,3,11),(2321,3,12),(0x46942a,3,34),(0x1a666f,3,44),(1511,4,4),(3250,4,5),(3239,4,6),(1738,4,7),(1540,4,8),(2473,4,9),(1244,4,10),(4177,4,11),(2719,4,12),(897,5,5),(2765,5,6),(2281,5,7),(2278,5,8),(2078,5,9),(2528,5,10),(3368,5,11),(3507,5,12),(1307,6,6),(2496,6,7),(2349,6,8),(2520,6,9),(1514,6,10),(3216,6,11),(1934,6,12),(1466,7,7),(2956,7,8),(2548,7,9),(3547,7,10),(1366,7,11),(2417,7,12),(1501,8,8),(2593,8,9),(3760,8,10),(1153,8,11),(2551,8,12),(1170,9,9),(3115,9,10),(2212,9,11),(3031,9,12),(0x4e5e3a,9,56),(1832,10,10),(91,10,11),(1340,10,12),(2550,11,11),(2423,11,12),(0x52631,11,46),(0x2ea39e,11,52),(633,12,12),(0x1fdca,14,51),(37488,16,29),(67762,17,24),(8372,17,25),(0xd4c03,17,34),(24091,17,39),(66421,17,51),(0x2a8bf,17,55),(0x20bc1,17,56),(40580,18,25),(9181,18,29),(0xc3cac,18,34),(0x1e571,18,44),(0x38a67,18,54),(0xa5783,18,55),(37059,19,29),(89640,19,51),(3026,24,39),(0x29a3e,24,43),(0x3929b,24,46),(0x55615,24,49),(0xfd1af,24,52),(0x40d06,24,57),(35441,25,29),(0x28908,25,46),(0x59a76,25,49),(0x3666d,25,52),(67648,29,31),(0x689dc,29,35),(0x349c3,29,36),(12966,29,39),(0x7f61e,29,44),(0x23ece,29,49),(0x264b7,29,50),(0xb2b21,29,51),(0x79a4e,29,55),(27240,31,34),(0x19154,33,51),(3724,34,39),(0x193bd6,34,46),(0xb00e2,34,49),(0x9485a,34,50),(0x35d124,35,56),(0x9ec7f,36,43),(0x291225,36,46),(0x35967e,36,52),(0x4567d,36,57),(8498,38,56),(205,39,39),(0x1926c,39,46),(96118,39,49),(31308,39,52),(16518,39,54),(52328,39,55),(31758,39,57),(14626,40,46),(0x30a8d,43,56),(0x67b34,46,51),(0x423ae,46,55),(0x97390,46,58),(0xed6d9,47,54),(0x7fff0,48,56),(0x1cd077,49,55),(0x17a9f4,51,51),(0x2d820a,51,52),(0x33e9d3,51,53),(0xd7fa8,51,57),(0x7fb7f,52,55),(0xd9326,53,56),(0x40d6e,55,56),(0xa519a,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(26,![13,-15,-22,10,-20,-7,3,22,20,0,25,-40,-22]),(529,![1,4,-22,6,5,-29,6,-2,-1,-13,26,8,40]),(2082,![21,-7,-30,17,-23,-13,-22,14,21,7,36,-40,8]),(449,![24,23,-40,-10,-23,19,35,-23,-30,-7,9,9,18]),(39505,![0,0,0,1,-1,-1,1,1,2,-1,1,-4,-2]),(260,![1,-2,2,-8,6,6,-10,-10,-16,14,-14,40,24])]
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
theorem conclusion : AffineWireTree.Solves t15814 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15814

namespace W113Vega13.C00.N15816
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15816
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15816.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x29844bc98ec072f9298da340,0x1000210101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0x4b59142407c43b9a9456ba4,0x120100111100,[.raw 2 0x37df55f 25 0xa380a370534053314220620041d06180211020f1e15012b02]⟩,⟨2,0x9dfd4ca534c07092d1cd544,0x1021011000011,[.raw 2 0x1f75ff5 25 0x12b020a380a370534053314220620041d06180211020f1e15]⟩,⟨2,0x10a00c9681aaebfa2091ac36,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x139021937322e01290127028e232820401d0a1c0a1a141614131e0d01eb19]⟩,⟨2,0xbd0ae66ef3f910add98fa78,0x1011010001211,[.raw 2 0x1d77f75 8 0x131020904012c02]⟩,⟨2,0x1cff1e269a61a442195b4a44,0x110010000121,[.raw 2 0x35f7fdd 6 0x13302013602]⟩,⟨2,0x6fb9611291bdef7dcb9eaa,0x1001010101112,[.raw 2 0x1f77757 19 0x1390136013501320130012e020b020f012f02]⟩,⟨2,0xd3db9c1e3ebfa9ce758abbe,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x119aed6b176261d2e64a62fa,0x110201010001,[.raw 2 0x35fddfd 12 0x12f02013901360133020908]⟩,⟨2,0x84a6fed484ef4c8a278db0,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x3c1a50c7f0d609999dc6518,0x111001210011,[.raw 2 0x357ddf5 31 0x1937322e01290127028e232820401d0a1c0a1a141614131e0d01eb19013902]⟩,⟨2,0x1de4ca6b2952f531206482a,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013902]⟩,⟨2,0x6fbb3b407b4bcbcdf61687a,0x1001010101102,[.raw 2 0x1f7775f 25 0x139013501330209081e370f340f2c01293c240421121d550f]⟩,⟨2,0x45f12efdc582f4126b1bbc,0x120001011011,[.raw 2 0x37fdd75 23 0x137020f3805340530052c0a2b0525021d021906180f13]⟩,⟨2,0x19cba5e47bfb2100fb10dac,0x1021011010011,[.raw 2 0x1f75df5 21 0x53705341431052b01260a1d0a1902181e11013802]⟩,⟨2,0x9c45788da1aa2c96112f1d6,0x100101211100,[.raw 2 0x37ddd5f 10 0x12c020304012b022204]⟩,⟨2,0x7c8b66890b16a37ec945cb8,0x110002011011,[.raw 2 0x35ffd75 12 0x137020139012c012b020908]⟩,⟨2,0x6225f6e7af6e5e1cfdec4c6,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013802]⟩,⟨2,0xd758133ece0ff33be0966ee,0x120100101100,[.raw 2 0x37df75f 21 0x13802053705341431052b01260a1d0a1902181e11]⟩,⟨2,0x74d1c2ffabf686f307b8254,0x110200101100,[.raw 2 0x35ff75f 17 0x138020a390537041d02190218020e050d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15816.length) := [(0x11a0d44e5140626b7837ea40,13,14),(0x1a0143b4160b19dd0485d660,13,17),(0x11fa4ad8f16d688923d3be6a,13,49),(0x140848ac22dfdb9bdd597d2,13,53),(0xcbb52f1fa2ca62b30e2eef8,14,25),(0xdbd6ae498d5163046c7be50,15,50),(0x135f99c1386bd199969b33e0,15,57),(0xc2b3750ba0713d304c2fb6c,16,17),(0x220b95d4b722b03d92e9c61c,16,52),(0x5c4699e40abc51c2580ca40,17,17),(0x527a05b99ce9a7d3d00734c,17,19),(0x5757d9e3656fa63ce2df1e0,17,24),(0x1c23c72fc12fcb96c342a41c,17,26),(0x2c1cfbc14b1432ee6d76a5e,17,39),(0x11fc7861efdd4f603b70918,17,44),(0x86ce2691963bf7781b68e10,19,44),(0xfd110b1d81da9fca4005bc,20,39),(0x3f9c359bb6d81c9c04a9270e,20,46),(0x1949d9854fde130cab3dd028,20,50),(0x27d328c5b005121e02ea9b58,21,46),(0x28bc6ad3d48e5ad5ac948c80,22,57),(0x3bce9da7239fb4f90759930,23,46),(0x1999f1b70e075e3e47a5adfc,24,25),(0x6723128aa7e9eb4208887e0,24,30),(0x5200a74a268610d6aa3b4c,24,38),(0x3b988d76a3d460df00bc490,24,40),(0x39c6ba99b13dae09718a1bc,25,33),(0x4f37f77660bbcb6dee41166,25,43),(0x59232af264511be86f6a384,26,26),(0x15f934d7553915c4950d79e2,26,49),(0x27cdc5939832eafaa873a7ec,26,55),(0x6bac559b3fd0eb723219e02,26,57),(0x212b0daae296e3a5d66680e,27,53),(0x18048952b98bd5a5d4bf2d1c,28,29),(0x2962948502e66e362b66ac20,29,29),(0x8081cffefd43ff76393f7c0,29,32),(0x2ae12219f6f706e793d52e8,29,39),(0x117519f4e87a2489fcb34bfe,30,54),(0x20d87bf7d6b754c131030a10,31,35),(0xb2ceb0c7ca5564dadfffa3a,31,52),(0x4574aa2fe208563e27011dc,31,54),(0x1931fafb9961a53d58f5f09c,31,55),(0x2ad4a044f03a94cde380f52,32,39),(0x39e2453ff808c831c248101c,32,44),(0x105c9270cd841ad7b839eb3c,32,46),(0x1007b9371cd09b504878d38,33,39),(0x75fdba070ca74e7af4a9924,33,46),(0x1af2d7ac4791d43a29595cf2,33,55),(0xdfcafc4497da802a8563a4,35,40),(0x5801541e74d230fc95ae3,38,38),(0x1ce4bdc55404eaea33792f,38,39),(0x4902b1a72e7789b1caee557,38,46),(0x96e426bf8141a4b33ed88,38,53),(0x788a0212379c0e097a41e66,38,55),(0x128c3eff843e9fec26870265,38,57),(0xe155fee3a6a04a0257aad,39,39),(0x465372f8cc8eb0c6aa6158f,39,48),(0x36a0bda917a063be6792f8e,39,52),(0x12e45835b42c9c88ea87d55,39,54),(0x55c858002d9bdc1cdbc80ff,40,43),(0x44bf92aa67a901df8350120,40,48),(0x20787393ee933432dee89ba,40,53),(0xd12573600a99074d740eeac,40,55),(0x6fe40c4573d58afe4dd3435,40,56),(0x76000a3dcf1ac8fee80020a,41,46),(0x81ff8a9d5c34f3b9734ded,41,52),(0x797037c7dd8326317e52b5a,41,53),(0x89fd4a4e3092fffee5fabd2,41,57),(0x450638d7e18b3e85ba7dcc,42,52),(0x35c3a910ca0f68df9999769,42,55),(0x1df35eff03dc2a44c8331464,43,43),(0x89588bb2192991a104f51e7,46,54)]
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
theorem conclusion : AffineWireTree.Solves t15816 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15816

namespace W113Vega13.C00.N15819
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15819
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15819.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x6c67a2708ca24c9d6,0x1021011000011,[.raw 2 0x1f75ff5 27 0x12b02053914380a370534052c0a220420041d021a0618040f2317]⟩,⟨2,0x40fc822f90e270782,0x110010000112,[.raw 2 0x35f7fd7 36 0x13302193808cc353234192e072a0327078424501f01be1d01b4180a1746145a1208cc1b]⟩,⟨2,0x105057e2b9a5d6ff82,0x1010010000112,[.raw 2 0x1df7fd7 25 0x13402053a05380537052e052c021d0218021704120a030f15]⟩,⟨2,0x1faa81dd9dd0535fa,0x1010010000211,[.raw 2 0x1df7ff5 21 0x13402053a052e052c0220021d0218041114030f11]⟩,⟨2,0x2a3f6f5f25b77e12e,0x120100111100,[.raw 2 0x37df55f 27 0x53914380a370534052c0a220420041d021a0618040f2317012b02]⟩,⟨2,0x567b0d2c01e76a524,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1612dff511920c9782,0x110110002110,[.raw 2 0x35d7fd7 6 0x13b02013502]⟩,⟨2,0x83d41daa92b97a5b6,0x120101010001,[.raw 2 0x37dddfd 29 0x12f020a3905380f3705350f34052e052b01270a230a220a1802141919]⟩,⟨2,0x79e4c394496aef910,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x1db8dc05c7b22eef4,0x110001021011,[.raw 2 0x35fdf75 27 0x13702193405331430282c142514220a1d061928180213020d5a17]⟩,⟨2,0x2586c104d60a8621a,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0xb3117aae18b63596,0x1021010101110,[.raw 2 0x1f77757 29 0xa3905380f3705350f34052e052b01270a230a220a1802141919012f02]⟩,⟨2,0x21249f16344533bb6,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013802]⟩,⟨2,0x6fea449e5f716a2a,0x110100201100,[.raw 2 0x35dff5f 22 0x13802012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15819.length) := [(0x19a8b432acd4c3ffbc,6,24),(0x31f968a713c197236c,11,17),(0x58ad133d3cbd99ccd0,12,17),(0x1a52626ce2598664c,13,46),(0xaaeb9f91a0864aada,13,53),(0xafaec07d04665f5c6,13,55),(0x10d5823993358fce4,17,17),(0x16649ca63fa6d5920,17,39),(0x39a08f9c57c225f6e6,17,52),(0x16b0a09babba148264,17,55),(0x1680443463d3c6ee4,18,55),(0x25594461eeeb175ff8,18,57),(0x11e762d3448f2ad10,19,19),(0xc68b99ff21bd038f8,23,24),(0x68552f9206b552a86,23,43),(0x1b0e06aa16063d3a1a,23,56),(0x11f0daa05e3dde410,24,24),(0x9f937ad637f0b25ec,24,25),(0xec67fe8f1e82f5ca0,24,30),(0x319e89f041ff6a4f0,24,31),(0x1b9d970d63f2f68c3c,24,36),(0xa7c91c8a7a4aba7b6,24,53),(0x629d8f64016757480,25,29),(0xe629c7b4bf34eb462,25,44),(0x815c956c385e27daa,25,47),(0x281d6561d94c7c7a18,25,52),(0x17468bc4d1dcb8c19c,25,53),(0xbd5e49cae06cefde4,25,54),(0xb3a2dba0c37a70fa6,25,55),(0xe03e5af3ad5a033a2,26,55),(0x2436a788f4adbac40,29,29),(0x103577ab5cc46df414,29,36),(0x1db889af7c058e0cd4,29,44),(0xe2705fc84051e4216,29,58),(0x2c54add3072795edec,30,55),(0xf3f638a3e554b1cb4,30,56),(0x2fe5628fde2f0f1f94,31,35),(0x36d9c3490172d9d1a,31,52),(0x8cfad94cb27ecc19c,32,32),(0x1e2909407c90f8e8bc,32,43),(0x12d860d9fb80a140d6,32,44),(0x16a7f437ed42a0177e,32,59),(0xdb2b476505682f68ec,35,46),(0x14f635063f45eb2aba,36,43),(0x122b8b2c8f9bbf51a6,36,56),(0x5de5ec622368bd72f,38,46),(0xf1e28a07109d40d,39,39),(0x48172ad452ec7298e,39,46),(0x1ad746be68ea3c7,39,49),(0x2b232512b80445d6a,39,52),(0x3a58a8332f4377ef8,39,54),(0x31f4091bbfa120eca,39,59),(0x32bd6f50def735e4e,40,53),(0x34ca31bc0a74da61c,40,55),(0x1cfc03b9436a56dc8,40,56),(0x28916e894db77e3a,41,55),(0x84e446fd166b13830d,43,43),(0x560e5dce310f052cda,43,47),(0x58520f4d8cfd1af4a,44,44),(0x46618d34f0d05c1b94,44,52),(0x1183ffaa66d4d12778,44,54),(0x1bc095a0d31a692887,44,55),(0x738ce0b8d13e75509,44,59),(0x1b482a965b47411ace,46,51),(0x5185d16d86bd987d12,46,52),(0x1f2fe9796320ea8087,46,55),(0x2598eecb22040d3687,46,57),(0xea8cfcfcf0e6c1ddd,46,58),(0x97c84b209fed45b74,47,54),(0x2a73df5956cdad4e36,47,56),(0x6f3d21991ed0140a40,50,52),(0xa514d426cd1004d8cc,51,52),(0xa65b1bebba8b865ee4,51,54),(0x119049a943a16a3802,51,55),(0x241e9cfe34c68dbb6,51,57),(0x7a436f1b725268957c,52,59),(0x1c6109d85ee9fdbd79,56,56),(0xc34c76e572620c3708,57,59)]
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
theorem conclusion : AffineWireTree.Solves t15819 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15819

namespace W113Vega13.C00.N15820
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15820
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15820.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xe3b710035f360238,0x121011000011,[.raw 2 0x3775ff5 23 0x13a02053b0f3805370a360f34052f02200618020d0f13]⟩,⟨2,0x46fde17f9ac2a230,0x1021011000011,[.raw 2 0x1f75ff5 27 0x12b02053914380a370534052c0a220420041d021a0618040f2317]⟩,⟨2,0x1edb0ad85e794658,0x1020100111100,[.raw 2 0x1fdf55f 23 0x53b0f3805370a360f34052f02200618020d0f13013a02]⟩,⟨2,0xb9ecd1f74ad9cf78,0x110010000112,[.raw 2 0x35f7fd7 23 0x133020a3b053805360531021f021d0218021702120f13]⟩,⟨2,0x939f486cad49e440,0x110110001112,[.raw 2 0x35d7f57 21 0x5330a320a24021f021d0218021402120f11013b02]⟩,⟨2,0xc75bd94d3e3ed8f8,0x110110201110,[.raw 2 0x35d7f57 17 0x5320a22041e021d021802100f0d013b02]⟩,⟨2,0x5d6cefebe476b9a0,0x1010010000112,[.raw 2 0x1df7fd7 25 0x13402053a05380537052e052c021d0218021704120a030f15]⟩,⟨2,0x10b1dccf50c630458,0x120101010001,[.raw 2 0x37dddfd 31 0x12f02053b0539053814370a340530052e052b01270a230a220a180214191b]⟩,⟨2,0x590c7dbdc56d2cb0,0x110001021011,[.raw 2 0x35fdf75 24 0x13702193b193419334b30642c042901270a1d641801e113]⟩,⟨2,0x43a54d5776005ae8,0x1001110120100,[.raw 2 0x1f577df 24 0x193b193419334b30642c042901270a1d641801e113013702]⟩,⟨2,0x33572f91c0b9d298,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x4699749dc5b08c40,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15820.length) := [(0x2cd707de652ea07210,3,35),(0x15481b8dde63187b60,7,56),(0x563c115944b8f3fd0,11,17),(0x6c01dfe2a676f10c0,11,52),(0x133a0bd907a4124368,11,54),(0x4ce2d1a90526a8b8,13,54),(0x15124b170d7c9f20,14,55),(0x2aeec1f7a4a39aa9a,16,52),(0x34e2381fbc22de10,17,19),(0x3e2076a815d9a5d0,17,29),(0x2458e223fad70030,17,39),(0x4a02555d7f5f2a278,17,51),(0x10e143097103f1588,17,55),(0xabcdcd08f862c828,18,59),(0xdc22fd2fb49bbca8,19,52),(0x16b7f100f0bbed3b0,24,24),(0x71e3cfc53a655160,24,30),(0x2f3595f43aee25480,24,31),(0x5bcae91e014ad1eb0,24,36),(0x5df65703200200e80,24,43),(0x1167be2b72c487cc8,24,44),(0xa3f7712e58e2f4a8,24,46),(0x12c21e8b4b44fc40,24,47),(0x1ae39c033882d1760,24,52),(0x61a4ecff7537bb40,24,55),(0x17b1478ca02cab658,25,44),(0x2d49e0b26bde21558,25,46),(0x3c4eeada8be6f240,25,49),(0x4d51707babe994208,25,52),(0xf234dae2c6435958,25,55),(0x5314b01d2dd1c880,25,56),(0x96c271283e457118,27,55),(0xde9b1d5107e81610,29,31),(0x2bf0c38e2db9e9d40,29,36),(0x2a0802c468e74ac0,29,39),(0x121fbcf7a586e3e88,29,44),(0x5c8d5076a40beb090,29,51),(0x1d1600df0416f6838,29,55),(0x308768fccac7c4f0,31,39),(0x1c955cd2e5d397a0a,31,52),(0x68e30f5660ecc9c08,31,55),(0x29b4a643625511d30,32,36),(0x14804f4fa423fd9f8,32,44),(0x341577e9958f47c0,33,55),(0x1277c176f670ad10,36,39),(0x2df659749cd2230d0,36,43),(0x62d5b0cdb6d9e0fe6,36,52),(0x236fe3667449e9eb8,36,54),(0xd8ad96f4462266a88,36,56),(0x7c99f6fc444428108,36,57),(0xc7535fc94feef2c88,36,59),(0x354b8bc76da24ebc,38,46),(0x368220f562333ccc,38,55),(0x1660da65942f3e8,39,39),(0x208bbcfb83ed7adc,39,44),(0x4178d2458e3404b4,39,46),(0x911183836258798b,39,52),(0x3341918a4cca9054,39,54),(0xfa853d6031ba93c,39,55),(0x8bfa50e9296ab884,39,56),(0x28825273d986ca0,39,59),(0x19a1f3449c1f5d44,40,56),(0x5a572784f566c740,41,55),(0xc329331fb228418,42,55),(0xd45dd6ccfd7982738,43,43),(0x1100486d1ea7d45e4,44,44),(0x2a5d2c92ba582dda8,44,46),(0x10d6b2b555012588c0,44,52),(0xe32810404f735090,44,54),(0x1e5716d1026e8868,44,56),(0x1aa7f55ef67532140,46,51),(0xa953fd97898d81660,46,58),(0x1dc94d1d4b405244,47,54),(0x84e2568072412d2e8,49,51),(0x16bbe9c4e61c0504d7,50,52),(0x6dea71a997883a708,50,56),(0xa1cf5a736e634658,51,52),(0x225b8309841319270,51,54),(0x59c679bf566dbcc60,51,56),(0x6d7a5fdf9180b8b8,52,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t15820 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15820

namespace W113Vega13.C00.N15821
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15821
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15821.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x272d61da829e2771e4d0,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d02013a020904]⟩,⟨2,0x24f27f302c212afe8df8,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13a020139020704]⟩,⟨2,0x42f71927d814e017d9d0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13a02012b020b04]⟩,⟨2,0x14e341d25fc1ccd418a0,0x2100100111100,[.raw 2 0x37df55f 8 0x13a020b04012b02]⟩,⟨2,0x17b344b2d7ece1ec6dd8,0x110010001112,[.raw 2 0x35f7f57 25 0x132020a3a0538052f052e052c0f2b021d0219021804120f15]⟩,⟨2,0x39d7eefa067627f7c3c8,0x1020110101100,[.raw 2 0x1fd775f 12 0x13a0138012b020708013902]⟩,⟨2,0x2167af318ab05a940878,0x120101010001,[.raw 2 0x37dddfd 31 0x12f02053a0f3905380a3705340a31052e0a2b012714230a220a1802141e1b]⟩,⟨2,0x20fea4fc6806783766b0,0x110010000211,[.raw 2 0x35f7ff5 23 0x133020a3a052e0a2b0220021d021804110a060a030f13]⟩,⟨2,0x15ada358f770eb385168,0x120010000111,[.raw 2 0x37f7fd5 37 0x1330202933a03a93801af3701af366435048d2b04280b2628206e1d461964180a1404a61b]⟩,⟨2,0x96c2e2f49b502dd1868,0x110010001211,[.raw 2 0x35f7f75 23 0x132020f3a05390538052e0f2c192b021d041804111413]⟩,⟨2,0x35c0b5bf905c1aa7748,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x1a7c59f9631cd5e71f0,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x5f7aa96adb0107e9d370,0x111001020011,[.raw 2 0x357dff5 8 0x13902013a020704]⟩,⟨2,0x33331c7e010883e52a8,0x1010010001211,[.raw 2 0x1df7f75 8 0x13102012c020904]⟩,⟨2,0x4118f6760cbe29ffb990,0x110110200110,[.raw 2 0x35d7fd7 32 0x4b3a01af38323701fa33322f0129092764240a1e321d5a19461801c819013502]⟩,⟨2,0x5bea25a5ec5c9478c78,0x121001010011,[.raw 2 0x377ddf5 12 0x13902013a0138012b020708]⟩,⟨2,0xc2e906f0244ac5190,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013802]⟩,⟨2,0x688400fa6ca780fb7a8,0x120100101100,[.raw 2 0x37df75f 21 0x13802053705341431052b01260a1d0a1902181e11]⟩,⟨2,0x1cd5e0e3f1d3159fd670,0x110100201100,[.raw 2 0x35dff5f 22 0x13802012a01290128012701261421141a461901af11]⟩,⟨2,0x3ad9d187ef56b8d1558,0x1001001211001,[.raw 2 0x1f7dd7d 32 0x135024b3a01af38323701fa33322f0129092764240a1e321d5a19461801c819]⟩,⟨2,0x28314811695ba63de938,0x1001001111002,[.raw 2 0x1f7d57f 37 0x1350219384b340c8e33322e0a2a012804270a9424781f028e1d02841864140182120ca71b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15821.length) := [(0x143244cc1ceb3bd193f0,3,38),(0x5937a55bb4e090ba470,3,41),(0x12fa749f5a497bc8a970,13,53),(0xc01513eea6e63e6aecc8,13,55),(0x80459bed3734a328d5a,14,39),(0x153f92b0e06a8a243b38,16,51),(0x52a15b4a6d4fe1d98630,16,55),(0x8a33c6c872b8961e3840,16,56),(0x154f5bedd6a724502ad0,17,19),(0x48f63250dedb10cc092,17,39),(0x910a3ca0d703c0d9eab8,18,55),(0x12b311d09792149de6040,18,58),(0x147727b6e8dc75580670,19,19),(0x1185c38a0d46177521da8,19,51),(0xcb42b4d8f3a8281ca560,19,58),(0x121d13c98ae342648e50,21,36),(0x10b6d0158bbd99261d8,21,39),(0x8b1a889878687977f26,22,39),(0xdceb1cb7a0a3324eaa8,22,50),(0xc4ddc92cc68d7dfd0740,22,51),(0x237dbd5f89c44b344980,23,24),(0x246ff91f242daafdb3a0,23,25),(0x17a352180b664e04c740,23,32),(0xfdbab22e5c9cac65f808,23,46),(0x4101b0b27441c08a630,24,32),(0x36041069b91766099c88,24,58),(0x151ead5f1344317eb43b0,25,43),(0x44559f21b9d4bb95570,25,53),(0x48dd0a30e794701372,26,39),(0x2201b1483b5e4b10f570,26,55),(0xff195fa880860068bc8,26,58),(0x1823fcfd7b1fea963410,27,58),(0x199fc51d982d8d889480,28,36),(0x8df515adb3c0f63c6ca0,29,29),(0x3d3f8e1b2be5dccd5230,29,30),(0x9e78c0dcfdbdcccf930,29,31),(0xffff8e76052a9379d48,30,43),(0x2da625a34b6bb588e038,30,54),(0x31669a22d7d8a7bbb780,31,32),(0x77fbb9d4b13f76700648,31,43),(0x85e16563cfeb9dab7c30,31,53),(0x8164a4a2547a79fcebb0,31,55),(0x6f1d9c97213a102c19c0,31,56),(0x6588e644a26c9949fd10,32,36),(0xac71ae06fe437fc46c,32,39),(0x30a93935a24701863390,32,46),(0x448e44fa365a0d9941a,33,39),(0x9e78b81dae6dc92d280,33,46),(0x4d232dc8323ed83392d0,33,50),(0x95bd9b8566dd7835daf0,33,51),(0x36e9d43b12b0eeea00d8,36,38),(0x11de7a49bfe08a9769c,38,43),(0x8beff4c0e9a6282238,39,39),(0x4aac74f59b7e5aa284,39,42),(0x8e1140d32a5fa4ca82d,39,46),(0xf7ecbc913f9bda11ba,39,48),(0x20a6418818cb859d1337,39,57),(0x297e007ccea62fb0921c,39,58),(0x111d5c82ff23dc613570,40,43),(0x10283d834de431e6f990,40,53),(0x1bd29fb9c17e9bd456c,40,55),(0x268ecb54c1b68d03914,40,56),(0x1061d66c90fb9c4771b4,40,58),(0x15d2d786aa1cbd894d4,41,46),(0x9d332e4bcb40506afa8,41,55),(0x10d73289576801d338bc,41,56),(0x1013289d199dc723e774,42,51),(0xc9de794ffc305bb54d8,46,47),(0x13326e1de31d058870e90,46,54),(0xded07b9a26aa17dc09d0,50,52),(0x1120087daf38912b22528,51,52)]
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
theorem conclusion : AffineWireTree.Solves t15821 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15821

namespace W113Vega13.C00.N15824
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15824
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15824.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x8d885399c717e6960,0x11012000011,[.raw 2 0x3d77ff5 12 0x1390201380136012c020b08]⟩,⟨2,0x2e8e9f1287e0b528,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xb19173cbbb9954b0,0x1001210101100,[.raw 2 0x1f7775f 12 0x13702030401360133012f06]⟩,⟨2,0x23876177c1be57950,0x110201010001,[.raw 2 0x35fddfd 10 0x12f0201370136013206]⟩,⟨2,0x2bd0dd289dd70dad0,0x110201010011,[.raw 2 0x35fddf5 12 0x1360133012f060137020304]⟩,⟨2,0x16b01929ec2bd18a0,0x1001010101112,[.raw 2 0x1f77757 17 0x137013601350232012e020c020d012f02]⟩,⟨2,0x68ca2c7f471d1db8,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x1501f9337a2965ef0,0x1011010001211,[.raw 2 0x1d77f75 8 0x131020904012c02]⟩,⟨2,0x33900eaee67b06328,0x1010010001211,[.raw 2 0x1df7f75 27 0x131020a3905370533052e0f2c0a230220061d041808110a0b1e17]⟩,⟨2,0x6b48a55240c1a43dc,0x110110200110,[.raw 2 0x35d7fd7 19 0xa3905330a2c0a22021d021806100f0f013502]⟩,⟨2,0x696881ce1f2f3b7c,0x1100102111100,[.raw 2 0x17df55f 12 0x1380136012c020b08013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15824.length) := [(0x10bf1b528ba17c2738,3,24),(0x4803254d7bb278b4,3,38),(0x55ace8b23a2bede9c,3,57),(0x32ad0d1b1c08e50ca0,11,29),(0x59f88649958bfcd8,12,19),(0x1db119b9a6d3d5108,13,34),(0x985b9c346c78bd728,13,46),(0x216e01610a01f360b8,13,51),(0x22d1ea5c03c7a0e3c,13,52),(0x136a0a6c169d892f18,13,54),(0x7db4012ecd63a62c4,13,57),(0x1641bc97c0108952c,14,54),(0x5ce5f86c604e6f2c4,15,57),(0x26947b82ba40f98e0,16,24),(0x6aa6eea74ecc3808,16,39),(0x641da626e59ec10e8,16,51),(0x432e350ee61716280,17,17),(0x275b66d9da6e41dc,17,39),(0x2933c63005d6ba1ec,17,44),(0x66a0540aaf69e6b08,17,52),(0x726a96067ec9eecc,17,53),(0x209f4d2ee3a9e2680,17,54),(0x673dcada812fe777a,18,52),(0x84aa0c8274fc903ba,19,52),(0x4d506fe742be2b19c,19,53),(0x141c0fe9aca99ab260,20,36),(0xc86e90f01ac6f1b28,20,51),(0x41b833e0a20ec9f2c,22,51),(0x375c7618d6dc9bb88,23,56),(0x2ec7f8c85ba0f1fa0,24,24),(0x263257a37bd2bda50,24,25),(0x1399a8b6d5d4e57700,24,35),(0x1439cb99e75e75028,24,36),(0x10ec5ab02a100e4808,24,57),(0x3ec821f2600085090,25,29),(0xfbbfbef36f6527298,25,34),(0x8b62df725cff75b4c,25,54),(0x1360113e4773d836dc,25,56),(0x5562625d2a6c66108,25,57),(0x945208d4a93436e24,26,51),(0x64d412ada428806478,29,36),(0x4f90400dcaf6b878,29,39),(0xc2171e5b2d96ba330,29,44),(0xc09b7141b2900de24,29,50),(0x78666b955122447ac,29,51),(0xf5260c2bf433cd2a0,30,35),(0x7d51f852efddd010,30,56),(0x235796f9614b46110,31,35),(0x1c06236a76dd2eff78,32,36),(0x40f325583f3f8150,32,39),(0x171edbea90a83c930,32,44),(0xea5d6fa57493c4e68,32,50),(0x389f69e97392174f4,32,51),(0x2df4b955c3d55e14,33,39),(0x1125b9a4affdc2988,33,52),(0x19431e3538743e628,34,39),(0xec6858cd077a918230,35,36),(0x3bd697cbae61608634,35,44),(0x239e4cdfc0514704f0,35,50),(0x291de0ccca0900cd88,35,51),(0x1e9a331e37527f11e0,35,57),(0x431e03b9c9b999ec,36,38),(0x28840ea3e07cf27298,36,52),(0x6c85ebba5546f860cc,36,56),(0x3eb539e446027bc,39,39),(0x9c47a5302d8fe7e2,39,50),(0x373321cf5178d500,39,51),(0x130c30fa8ceceba00,39,52),(0xdd45f0e9e046e432,39,54),(0x61f61d1b90b6d2be,40,56),(0x32f6803a92cdcdd734,44,52),(0x2a88297cb5cd57df88,44,54),(0xaae80e4cb7e09ada4,47,56),(0xd02b410db05bc4fe4,49,49),(0x30a23fbfbcd9a5f74,49,52),(0x3a4692e655ee8e2cb1,50,52),(0x1c0f0ce6554c1dd3e,50,57),(0x917f438d9db582a4d,52,54),(0x14458aa4d70cf3d240,53,53),(0x6692e755779cde2b6,56,56),(0x30b79ccf439596484e,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t15824 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15824

namespace W113Vega13.C00.N15829
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15829
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15829.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x5213211926482ea232b34,0x111011020011,[.raw 2 0x3575ff5 31 0x193d323b019632192c01270426461d3c190a18140d640b320301e119013a02]⟩,⟨2,0x30449ede62b1ff6d7c2b8,0x1001210100110,[.raw 2 0x1f777d7 12 0x1370136013306012f020304]⟩,⟨2,0x499633da842c36bb119be,0x10110200100,[.raw 2 0x3dd7fdf 16 0x13d0137012f06013601350133020b08]⟩,⟨2,0xa5649cb5cf429ab792be2,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13a02012b020b04]⟩,⟨2,0x6fc1bfd563545b368af06,0x1000100111200,[.raw 2 0x1fdf57f 19 0x13a02053b0532052e021e021d0211040e0f0f]⟩,⟨2,0x2d0c5466496f00d050ece,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0xcf9dc387b2eb1bf0d7092,0x1100100121100,[.raw 2 0x17df75f 19 0x13902053d053c0a3b041d021a0219020d140f]⟩,⟨2,0x1d36d85cf985daef10450,0x110110200100,[.raw 2 0x35d7fdf 16 0x13d0137012f020b0801360135013306]⟩,⟨2,0x7f89b2949db953b072c8,0x110110000112,[.raw 2 0x35d7fd7 30 0x193a0f381e3769330f2e01292824161f1e1d0c1806120c10018719013502]⟩,⟨2,0x2bd62969a74e4134e07b8,0x110110200110,[.raw 2 0x35d7fd7 30 0x4b3d32377d334b2c0329022732246422141e281d14181e1001fa19013502]⟩,⟨2,0xb81b0afdeaf83c22bcac,0x1001210100100,[.raw 2 0x1f777df 10 0x1370201360132012f06]⟩,⟨2,0x9a9875b124bc22cb916da,0x10110200110,[.raw 2 0x3dd7fd7 37 0x48d3d4b3c7d3a02ac3732344b33192f192e4b2c022a082902ac24781d04bf1b0135020b04]⟩,⟨2,0x4b91c40f45fde9f7ade,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x1273a21bd8f40d800e7a42,0x120010000111,[.raw 2 0x37f7fd5 35 0x1330202c53d05ee3a323603a93503a92b11280d270f263c2002ac1d3c14140d078419]⟩,⟨2,0x241cba28b122e01b2ae98,0x110010000112,[.raw 2 0x35f7fd7 30 0x13302323c643a05387335052e022a0a242a1d2817101604142a12028919]⟩,⟨2,0x100b3b23a886ba89f53f6,0x1000100211100,[.raw 2 0x1fdfd5f 25 0x13a0219354b33192e0228032732230a1e141d0a1c14196415]⟩,⟨2,0x26fe5787d5a815b2a414c,0x1010010001211,[.raw 2 0x1df7f75 21 0x13102053d053b0537052e0a2c041d06110a0b1411]⟩,⟨2,0x27ea19aa680cda1f63b3e,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12b02053d053905380a220420041d02180a0b0f11]⟩,⟨2,0x1fc8ae4a89bf89036834c,0x110010001211,[.raw 2 0x35f7f75 31 0x13202143b3c3a0a3705350f300a2e232c1e2b01270c1d041902150e11461b]⟩,⟨2,0x6e221b3f9e8cd54e06b64,0x120101010001,[.raw 2 0x37dddfd 31 0x12f02143d053a053905380a350a3001270a22041d021a0218040d0a091e1b]⟩,⟨2,0x29de2caf45d3895573a10,0x110201011001,[.raw 2 0x35fdd7d 12 0x12f02030401370136013306]⟩,⟨2,0x703b34be43b8fabbbecc,0x110201011011,[.raw 2 0x35fdd75 10 0x1360132012f06013702]⟩,⟨2,0x101f3c074be17469b2d18,0x20010101110,[.raw 2 0x3ff7757 32 0x13d027d3a19397d3819371935192f0229032632256e1d2812280e140d02931b]⟩,⟨2,0x1805e509aed8ce240d0c6,0x1001001211001,[.raw 2 0x1f7dd7d 30 0x135024b3d32377d334b2c0329022732246422141e281d14181e1001fa19]⟩,⟨2,0x10ff758199b3cf4a38c16,0x1001001211011,[.raw 2 0x1f7dd75 16 0x1360135013306013d0137012f020b08]⟩,⟨2,0xad01a2ac13284599d184,0x1001001111002,[.raw 2 0x1f7d57f 30 0x13502193a0f381e3769330f2e01292824161f1e1d0c1806120c10018719]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15829.length) := [(0x24c22b913b63cc0e08288,3,40),(0x68bd7588e50641cf840a0,13,25),(0x1182eac7883a788ad709ae,13,49),(0x1a38172312154b4281e2a,13,50),(0x3f1d3f38ab7009b5b9d94,14,39),(0x463d84cc7f04bf1b72aaa,14,50),(0x5d52611ace303c5dc1b60,16,56),(0x13ce5a1dc308c1f3c15914,17,18),(0x1d3be6e9252c0cfadfad8,17,39),(0x2818231cbf81c8ce4c830,18,18),(0x2705bed91daac5fcd4428,20,24),(0xa97c3a9e657d2e40994e4,20,55),(0x1db26621fafeff52aa502a,20,61),(0x83d78b7c7937c87543bdc,21,36),(0x24627180450359ac286f6,21,51),(0xb0bed062e400fe6b16200,22,25),(0x2336ef6c87b9aef32167b0,22,36),(0x174121ec1d6ca73e23e8e6,22,51),(0x13fbd88d76527ba59365f2,23,61),(0x2818231cbf81c8ce4c830,24,28),(0x2d9e695ccc63999bd8df0,24,29),(0x107e23f72fea5c14cbac,24,41),(0x1cd40b6bb66b7b226ec004,24,54),(0x2362524e4d32bd85134a,24,58),(0x1e429dc10f1d96e60765c,24,61),(0x7841759f402e7f5b40ac0,25,25),(0xd642d7d66396599243a0a,25,43),(0x13e8f40090b655b343eedc,25,53),(0xbf04d5d484d62c9c285fe,27,58),(0x1c40cfbd5ef6f38de56030,28,36),(0x6f34abbbaa2cc51a0e152,28,55),(0x817d2ddb78f238456d77c,29,29),(0x11740e80558709c7e5f378,29,30),(0xff82b2824a757a1fc7cac,29,31),(0x15c95c12e3f6dabe598ce,29,39),(0x17e90a3309902d0f5be34,29,40),(0x1f558e6d23ce3eebb6588,29,41),(0x8382bbbb5b362256d8cc,29,60),(0x214106247622cc5894e41e,30,58),(0x27a51314f04593e625591e,31,53),(0x36b4ba27a52a25598d4814,31,61),(0x27318e2dcaa19d49d4e308,32,36),(0x4c848ca3a2dd5391f6a8,32,39),(0xd86cdaa379598b3375ec,33,39),(0x15ccb113664c47cdb910d6,33,51),(0x5ac21dff1568ef1d4a1f4,36,38),(0xd57ff719d4386290d7b7,38,55),(0xf02cc49a2ddc9025c134,38,58),(0x288acd4f30c44fd4faf26,38,61),(0x3da272913bef3caa5e74f,39,46),(0x3ce28dd1464b268bfc78,39,53),(0x1b4a444fdb96c3c0713f0,39,56),(0x21d4b2145ad53ac647ad9,39,59),(0x609598c39b8425e40017d,39,61),(0x8fb0334ad0cc21d93b37,40,43),(0x2361350f017c5c0bffb0b,40,46),(0x29e83a76b5b9d8344d703,40,53),(0x292ecf2de65cff24a8a9b,40,56),(0x302a98c5081fad417242e,40,59),(0x16d9ef4505f20e2729980,40,61),(0xa0605f73dc42fddfa2a5,41,59),(0x19c1b675ff3dd29d0a0b9,41,60),(0x44d63b2ea809f89809d9a,41,61),(0x65f6668475f758097fab,42,56),(0x74bc53d8931a33b2bbf3,42,58),(0x33a2b29194396eea7e694,49,50)]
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
theorem conclusion : AffineWireTree.Solves t15829 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15829

namespace W113Vega13.C00.N15830
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15830
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15830.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x162d868a94ade12fa8d98,0x1000100121100,[.raw 2 0x1fdf75f 23 0x13a02053c053b05320a23041d02190218020d140b0f13]⟩,⟨2,0x3af5c14322bdcb628a3c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13a02012b020b04]⟩,⟨2,0x2169f291748f58e963e98,0x1000100111200,[.raw 2 0x1fdf57f 19 0x13a02053b0532052e021e021d0211040e0f0f]⟩,⟨2,0x345f71b818fb68b28dfc6,0x10110201110,[.raw 2 0x3dd7f57 10 0x13c022204013d022304]⟩,⟨2,0x198e2440af176356befa0,0x111011020011,[.raw 2 0x3575ff5 23 0x53c053b05320a23041d02190218020d140b0f13013a02]⟩,⟨2,0x80a7456c2887d200a0a8,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0x1fb4569b93346d0ed6de,0x110201010001,[.raw 2 0x35fddfd 10 0x12f0201370136013206]⟩,⟨2,0x1bfb4cdafa633a3be152a,0x110201010011,[.raw 2 0x35fddf5 12 0x1360133012f060137020304]⟩,⟨2,0x13110cc9585bb787e61d0,0x1001010101112,[.raw 2 0x1f77757 31 0xa3d053a0a380a3605350f320a31192e01270a22061a021904122d1b012f02]⟩,⟨2,0x12427815b716a32ae8d32,0x110110000112,[.raw 2 0x35d7fd7 30 0x193a0f381e3769330f2e01292824161f1e1d0c1806120c10018719013502]⟩,⟨2,0x1327774f0f7ef5ed2b184,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13402012c0209020306]⟩,⟨2,0x540d3c13b703a49bf00e,0x10210101110,[.raw 2 0x3df7757 8 0x13c022204013d02]⟩,⟨2,0xec9105a0e23acd3d2bec,0x1101201010001,[.raw 2 0x177ddfd 8 0x13d02013c022204]⟩,⟨2,0x58b418b8d66a8b2cb140,0x110010000211,[.raw 2 0x35f7ff5 19 0x13302053c053a0535021d0218021504110f0f]⟩,⟨2,0x145d0f01b223889757a86,0x110010000112,[.raw 2 0x35f7fd7 30 0x13302323c643a05387335052e022a0a242a1d2817101604142a12028919]⟩,⟨2,0x6fc12b3f453798dd78d0,0x110010001112,[.raw 2 0x35f7f57 23 0x13202193a143723350f2f012a0a240c1d061904173c13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15830.length) := [(0x99bfa6494cc55585f6690,3,13),(0x136ed8a9b43b0e50b9ec5c,3,32),(0x1922ae33b97883b7322e6,3,40),(0xb09156eb8de5b146527c,13,25),(0x3530c56cf668d65b8edae,13,43),(0x5b1638b8ec11870a4366,13,54),(0x226835855e489ed714de,13,60),(0xedaafd1e405a38f1058,14,39),(0x1d3d49e315fa6f2946b60,15,46),(0x6537e79fff737d0a0d4d4,16,35),(0x4957b9432aeb2f81e34e,16,46),(0x139ead8cfce8c749805ba,18,47),(0xf65a70520aa0945aee8,19,39),(0x51b2ed6be40bbc428face,19,51),(0x47c41ef7afb165a48de4,20,51),(0x64a68e4727d68578f3b9c,20,60),(0x229bc98da4f61b612204,22,39),(0x37169ec140f33c47fd1b4,22,50),(0x42e8396f4147ecd7ade,22,51),(0x783b7f6e76b68259106d0,23,35),(0xbe89b4f8fb9290d7ca34,24,56),(0xcdfc28177983487be522,24,58),(0x167abce9a69d981337164,25,29),(0x119b4238c24cfb270269f4,25,35),(0x5210f6e2d7d71a27d9210,25,49),(0xae9402191589a72fa3a6,25,52),(0x1ace60419de4828761aa,25,56),(0x45c4676c9b165dc71c994,25,58),(0x17570b625827b918ea9c0,25,59),(0x1c293f52232c2fd95100c,29,29),(0x10e1c1ce30b40dba5adc8,29,35),(0x2050ab4921cb8c8aa8a5d4,29,36),(0x26dd3f2251cabaa5bd52,29,39),(0x1044b5c9b9300757f51c,29,40),(0x1634e85648350a1b44a62,29,43),(0xe0346aedeea7172fd706,29,47),(0x1394e67f3dca7f03ff184,29,60),(0xda784eba4e9f09dbc112c,31,35),(0xc88f0fb6e396933829d60,32,36),(0x5ed6204e15f729a6582e,32,39),(0x6459eed281ab85f6c3ca2,32,50),(0x3889dde9db331a039662,33,39),(0xb7782faf12d00b2f0f204,33,51),(0xff81afa681d16fa2a82cc,34,34),(0x2e4af23697b49edd1d251c,34,59),(0x283ce9c3c33e7803627ac,35,50),(0xdcf8b0bd05b61cfa786a6,35,54),(0x1b3d8070e1c2fcfcc4dc44,36,56),(0x22b742d0d309cd38d9a74,36,59),(0x3a1fcbe0fa7f76c2fad,39,39),(0x37acfc7dd0d518b49c9,39,42),(0x94aaf0d51a7b3135f49f,39,46),(0x6be34a1bb1829b97526e,39,51),(0x4a28ada8c2be3f62e092,39,52),(0xb065368aa610afd0821f,39,58),(0x6cfa8f042f3c160ebb19,40,56),(0x17695ff140b972f53b63,40,59),(0x29b7eac1629d5734543d,42,51),(0x77e9c2183cba3baf4fba0,44,58),(0x36a6e4ba48931ecd33c9a,44,61),(0x47391127aaee8d0b8e923,46,47),(0xa5969bb16e30abca432e4,49,50),(0x14e59685510c07a5b1ad8a,50,52),(0xc04bc5b1ebca1903a1c24,50,54),(0x66bb06ea77b59f727c252,51,52),(0x282bce88f1af5086b88b7,51,58),(0x57c64a1411aff62309923,52,60),(0x1ae1f08605d7dc382b4412,53,61),(0xa6bbe71daeda29403f3b3,54,60),(0xae316573293cd5f2ffa,55,55),(0x1bd7e2493a144ea1baf1f,56,61),(0x10719cbd0f2dc7136a10e7,57,58),(0x5b3055afe64a329a13de2,58,58),(0x16e9812401efa4e20b615c,59,60),(0x79803e5de6d09f51e8c4,60,60),(0xec5f55cb6c24cb5b3f9b,61,61)]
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
theorem conclusion : AffineWireTree.Solves t15830 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15830

namespace W113Vega13.C00.N15833
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15833
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15833.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3805d0eab65c6c29df38,0x1020110100100,[.raw 2 0x1fd77df 31 0x4b3d323b193819373234192f01280427322464220a1e7d17013e0136013306]⟩,⟨2,0x27f243b15134d43d0ae0,0x1000100121100,[.raw 2 0x1fdf75f 19 0x13a02053e0533021e021d02190218020d0a0f]⟩,⟨2,0x28cd2507f40580efd700,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13a02012b020b04]⟩,⟨2,0x418feccb989c60c00e8,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0xee3862a7b509a2393e0,0x1001010101112,[.raw 2 0x1f77757 29 0xa3c0f36053514324631462e02270a1a04190618141204117819012f02]⟩,⟨2,0xac1388b088768c06340,0x111011020011,[.raw 2 0x3575ff5 19 0x53e0533021e021d02190218020d0a0f013a02]⟩,⟨2,0xbbe23de571dc62a9980,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013a02]⟩,⟨2,0xced5e4afbc62ad9a9b0,0x1001210101100,[.raw 2 0x1f7775f 12 0x13702030401360133012f06]⟩,⟨2,0x443fccf3fd53109ff718,0x110110000112,[.raw 2 0x35d7fd7 29 0xa3d05380a372d33052e0a24081f0e1d04180417021208103719013502]⟩,⟨2,0x1a87be42a3a55b5121f0,0x110201010001,[.raw 2 0x35fddfd 10 0x12f0201370136013206]⟩,⟨2,0x216c877adda351d94d8,0x110011001211,[.raw 2 0x35f5f75 33 0x12d020304783e03fe3d413c053b3c357d307d2e0a27681d661804161e1104c419]⟩,⟨2,0x1addbd4822e8618b2490,0x110201010011,[.raw 2 0x35fddf5 12 0x1360133012f060137020304]⟩,⟨2,0x31cc818a5346f4aff378,0x1001001111002,[.raw 2 0x1f7d57f 29 0x135020a3d05380a372d33052e0a24081f0e1d04180417021208103719]⟩,⟨2,0x1073aac9d7cf2aa4ead8,0x1101000210001,[.raw 2 0x177fdfd 21 0x13c02053b0a3a05380536052e052b081e021d0f11]⟩,⟨2,0xbccf96d68b26c74e750,0x111001021011,[.raw 2 0x357df75 12 0x13e0136013306013d020704]⟩,⟨2,0x3a8130faf160d0b09c8,0x120010000111,[.raw 2 0x37f7fd5 30 0x13302323e193d193b643a32364b2b0328022732231420141d1414019619]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15833.length) := [(0x1992515ffc30e9b2f4f8,3,38),(0xb8de7f17385248decfa0,14,51),(0xb1b18bf2242304d6c2c0,16,35),(0x2f46c9d6e79bae424940,16,56),(0x307c6593f532d7a65270,16,58),(0x30565120355427c847d8,16,60),(0x52b6f0c6c64cc48ec158,16,61),(0x3848da2014b9feb3540,17,39),(0x4b22302fefaae5969568,17,51),(0x574e4760ce59f13fb80,18,29),(0x6d2234b1943cc55d81b0,18,35),(0x35f91ce5a94c0b8ac96a,18,51),(0xa9de01ccf2df68362040,18,61),(0xa68176c6693f25c3fc70,18,62),(0x14201e73929fd1455e60,19,51),(0x7a28577db2c897c6eb0,21,39),(0x343898304f76e778e712,21,51),(0x457c1ff3f0904f0ff8,23,39),(0x1f150a961d130e52c8e0,23,59),(0x19714393b9147934db60,23,61),(0xf52b487475523cdf70,24,30),(0x60860c3aa95548d8c0b0,24,35),(0x23b9f130c7412f860b8,24,39),(0x940bbcbaf5554390c478,24,46),(0x3ff8f07a1b8070a88a90,25,25),(0x12a5ac83ff3109c8dd960,25,35),(0x5005441e467f0e54bb0,25,39),(0x6a8a765fea6ccff24760,25,49),(0xe2ad41c07d0d3e5c20,25,52),(0x276f1fa8fb2672227db8,25,60),(0x38d17924eafcfe790840,25,61),(0xbc233bbc4560ebf58b10,25,62),(0xb252c0414d4e3aa370,26,39),(0x455ee4f428a9e8d87c0,27,39),(0x67f5d2d4908c219efc8,28,39),(0xe33d183b7b6e5541060,29,29),(0x1400845539b9a107cbf0,29,31),(0x267125126eb140279e0,29,39),(0x3a2a5cb32723258cdcf8,29,44),(0x9d2cccd1b244f4d73e68,29,46),(0xf8a178af85601e47c0b8,29,47),(0x113aa635e59e393dd7b0,29,55),(0x5861a32ab5403654f7a0,30,46),(0x23f13331d391411ac78,30,55),(0x1c0fb5f180d92a07c590,30,56),(0xeb8c40ca2e116fa532f0,31,61),(0xcdbc4aa09592bc595290,32,36),(0x8198e85a3fb73abfeff8,33,51),(0xd5e060ce1fb8344e100,35,40),(0x12d99a21e06033d81fa50,35,56),(0x1ca02b41a0cb8259dec8,35,60),(0x50a25bb2dac9bc7db100,36,46),(0x33879ab526e10da11ca68,36,62),(0x4e6e7d173cbcc98968,39,39),(0xd5e524625e181eaa88,39,46),(0xccc7323916f7cd040c,39,54),(0x16e087b85f4230e8b1c,39,59),(0x183180453c51d257700,40,46),(0x7f3f8afa49f8048048c,40,56),(0x9f84e7620527f9f494,40,62),(0x10f4bed8bb85cd3d8a0,41,46),(0xc310e21e3d614e91b6f,42,51),(0x9b1970c4073d86fb220,42,61),(0x604c3dd06d4af96a473c,44,54),(0x42b725e8919295f26edc,44,58),(0x108d4c49209d1a9976df0,46,47),(0x941982dd084d4bcea35c,49,51),(0x78c53256cc3eaa0191ff,51,53),(0x9965082fd1e51b662138,53,60),(0x18d97db125c8d2024310,54,60),(0xa3f4d55dae40cffff818,55,59),(0x30dfa14313420a287a39c,55,61),(0x4639406bfb6ecff29990,56,59),(0xcea4fa36dd99da0f39ac,57,61),(0x5885cf2e181dd1a498e4,59,59),(0x621f3840054b1f0c506c,60,60)]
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
theorem conclusion : AffineWireTree.Solves t15833 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15833

namespace W113Vega13.C00.N15834
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15834
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15834.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x85139b308d912bfe57a,0x1001210101110,[.raw 2 0x1f77757 10 0x1370136013206012f02]⟩,⟨2,0x136354ac64013d17628f0,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0x14214830de196afa028f4,0x1000100121100,[.raw 2 0x1fdf75f 12 0x13a02013b01360133020b08]⟩,⟨2,0x195b644429d6ae7a23d5c,0x1000100110200,[.raw 2 0x1fdf5ff 29 0x13d021e3b143537320a2e02270221081f0a1d061a02190c11040e4119]⟩,⟨2,0xf9ee759c5f389258a01e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13a02012b020b04]⟩,⟨2,0x7a04e4cf334ca47a335a,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013a02]⟩,⟨2,0x19f8ebf2096c6657b0dfa,0x1001010100112,[.raw 2 0x1f777d7 32 0x233e143c143714352d34502e0127101a0616081308120e0e01af19012f020304]⟩,⟨2,0x12c54533b39563e9024b8,0x1001010101112,[.raw 2 0x1f77757 29 0xa3c0f36053514324631462e02270a1a04190618141204117819012f02]⟩,⟨2,0x219e4382df6631e645694,0x110110000112,[.raw 2 0x35d7fd7 40 0x1e13e01e13d019638323706b93301962e012a092801d21f02ac1d0182183c12781008e51b013502]⟩,⟨2,0x1881d22cc9c2826013b8e,0x110201010001,[.raw 2 0x35fddfd 10 0x12f0201370136013206]⟩,⟨2,0x1b95eba1bf9189717424,0x1010010001211,[.raw 2 0x1df7f75 29 0x13102193c323b19337d2e01af2c032702260a203c1d1418461102c517]⟩,⟨2,0x331608d96050237a7052,0x1001001111002,[.raw 2 0x1f7d57f 40 0x1350201e13e01e13d019638323706b93301962e012a092801d21f02ac1d0182183c12781008e51b]⟩,⟨2,0x29017bf213e3ac53d040,0x110010001211,[.raw 2 0x35f7f75 31 0x132024b3d233b14360a350f2e052c142b01270421021d081b041518115f1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15834.length) := [(0x21c2a7917312ffbcd4f08,3,38),(0x50f3ddfd42816f53208e,3,40),(0xaef2ed27be6ef298c8e,3,41),(0x329958471d40ee1434078,13,54),(0x1aaa8a49d641a92feab44,14,35),(0xc1ceaf98c3c5a7541c44,14,60),(0x39f04d4dd76b60ebc6a12,16,50),(0x1faf7ff81a5d3d0dbf816,16,60),(0x55283b664446207547b64,17,62),(0xc3c90696ef047dd6804e0,18,35),(0x14abf9bea0c2631550754,19,50),(0x42aee4d12123e4e50a396,19,51),(0x358b3da5917a6ca91106,19,60),(0x5628107a5619411f24aa,21,39),(0x406f67007cd4f0b195f00,21,51),(0xcc86859efa5f5fb6d0c4,21,60),(0x880e7a40466e8c5f994,22,39),(0xf6362dd8f631349d3bd8,22,50),(0x2db90c3201388518f1940,24,34),(0xe7b489e3d07632af593d4,24,62),(0xb16b80d38b19863c3e4bc,25,35),(0xb92e3f0527139fe4b8d4,25,49),(0xa821430f8020cdcaf9c40,25,52),(0x4c90657ae9d6f3e152802,25,54),(0x6027cab3475e38424e68,25,60),(0xc66e1aa681d7076bd66c,26,35),(0x24d25e350366a17eb608,26,50),(0xb41f75429260a2668316c,29,36),(0x176276bace9cd15eb7bc,29,39),(0x2e04b041844d6b2308ce,29,40),(0x5bf08db034a2ccad01410,29,44),(0x2a85fd3520415e7570072,29,47),(0x1534a650bea4ae3fb7d40,29,59),(0x29c001109cb86ff34e620,29,62),(0x23acf875b161f94b79dd8,30,35),(0x726479db94bc001dc2c,30,39),(0x3e3398f126dadc612908c,30,46),(0x6a80c5b84e53428dcadd4,30,56),(0x1a5ca5ace14a2dbd9ecde,31,61),(0x15d6f0733e36bb7c7100,32,39),(0x410a832e17bd42658934,32,56),(0xf50b5df100ad74fc64c3e,32,62),(0x3b2c61e6ca68b0ca37ae,33,39),(0x30531d9f3669bcc7cc6be,33,50),(0x382d1f61de26ca7f92380,34,46),(0x4db2074b81aa93b14d9a4,34,55),(0xe0010afcae339f35b227e,34,59),(0x11376672b308629b6ffc4,35,38),(0x1f1ea2edbd1cc378bbe2,35,40),(0x75567ee554dfb09b9a5f0,35,53),(0x24fd5ed2158005f37b278,35,56),(0x1f932875c69b1499f1e,39,39),(0x1e68d5bb3bc8941a07a,39,41),(0x249ecad221008891866,39,42),(0x1a1f94d7adefc37ca77,39,49),(0x3069dfc57d5ada4fb437,39,51),(0x1f979f718a7b4cf75b38,39,52),(0xd225b2772a4836a334d,40,58),(0x7823f60a30cec45caebc,40,59),(0xbe92f69270504a31227b,44,52),(0x13520a54ab8a879044fe0,44,61),(0x10944068e4dfbff5b1f4,46,46),(0x24e04cd3004f6c21d8dbd,46,55),(0x1b222207742a81ffe042b,46,59),(0x84b4cfd679e07a7483797,47,56),(0x4e275b9c86de34759733e,47,59),(0x64f3fb383ec31cec48ff7,48,62),(0x8d0e2f9a589288787f3ae,50,58),(0x11b96d66ac4593ca698987,51,52),(0x5fc1c585a04be4fcc5d89,51,62),(0x54901346bbd398643952e,52,56),(0x59b1e50f6ca2c8de712df,53,56),(0x13f71828e2261a1fee592,53,60),(0x1a5f828e3d0a3ba6713d2,56,56),(0x3d48a013ea5a51e828b37,56,61),(0x2e6d3cc043745c81166f6,57,58),(0x943c41f2687da28df9d51,57,60),(0x12ae3d4ba01ccfa8e3b3d,59,59),(0xb049f7018e85f251376e,61,62)]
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
theorem conclusion : AffineWireTree.Solves t15834 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15834

namespace W113Vega13.C00.N15836
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15836
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15836.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x7af00407c95d0c66f176,0x1001210101110,[.raw 2 0x1f77757 10 0x1370136013206012f02]⟩,⟨2,0xe712cc4abadc8b8ac94a,0x1001010101112,[.raw 2 0x1f77757 29 0x53e053c053a053605350a323231372e02270e1a021812126419012f02]⟩,⟨2,0x8f4934f2f594c8d6e694,0x2000100111100,[.raw 2 0x3fdf55f 25 0x13a020a3e053d0a3c233305310a2f232b02270c120c0d5015]⟩,⟨2,0x129fbaca62730ad541176,0x2001011010011,[.raw 2 0x3f75df5 25 0x13e02053c0f3a05380535053305320a2f01270a22021d0f15]⟩,⟨2,0x1ff7ec16ddb824d5e6f0,0x1001210101100,[.raw 2 0x1f7775f 12 0x13702030401360133012f06]⟩,⟨2,0xd06a5fbce946b5b6b330,0x110201010001,[.raw 2 0x35fddfd 10 0x12f0201370136013206]⟩,⟨2,0x22270c8becb5c8891948,0x110201011001,[.raw 2 0x35fdd7d 12 0x12f02030401370136013306]⟩,⟨2,0x25f04432480229a53f98,0x111211000011,[.raw 2 0x3575ff5 28 0x2c53d02ac371933192f0929012764245a1f781d0a1904bf15013a02]⟩,⟨2,0xef603f7d1726f0f4a2a,0x2110100101100,[.raw 2 0x35df75f 25 0x53c0f3a05380535053305320a2f01270a22021d0f15013e02]⟩,⟨2,0xe8f4efede788179325c2,0x110110000112,[.raw 2 0x35d7fd7 35 0x4b3a64374b34048d334b2e022a032802ac245a1f01961d50181e123c1005a31b013502]⟩,⟨2,0x7925256d1e391b425fa6,0x1010010000211,[.raw 2 0x1df7ff5 21 0x13402053d052e052c0220021d021804110a030f11]⟩,⟨2,0x5ca2aa8c00c0c800ad6,0x110010001112,[.raw 2 0x35f7f57 23 0x13202193a143723350f2f012a0a240c1d061904173c13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15836.length) := [(0x138b9b0d75dd4306e40e,13,39),(0x125963bb7c4dc6790c3e8,13,46),(0x21fa6dd7b0aad28dd7790,13,53),(0x422fc8e9be0950361be0,13,56),(0x921c8e8ece4114214248,13,61),(0x37f3b4be2256779b9432,14,51),(0x1ad41a6073c230e67982c,15,58),(0x17e49e135360173306990,15,60),(0x344c2ecb508d57658324,16,39),(0x4156aad9902867760ec2e,16,46),(0x42b9e9bee1ea6699e9b76,16,56),(0x151f07258ec2dc81dea7a,16,58),(0x1a7bcff966256806485fe,16,60),(0x4483883be3c899aa0858,17,25),(0x1b28a1f691ae32911ddaa,17,51),(0x2efb7a06d7251ccd4f344,17,54),(0x4c6f6b81b6c81f06d5e6,17,58),(0x46ec8fa8544ad1ca7730c,18,35),(0x334fec7360565c3ac1ea0,18,58),(0x64781cba712bb3082d76,18,60),(0x5cfe0553e55e1d6b0f8,19,39),(0x3884f206ae7f9537e9272,19,51),(0x64781cba712bb3082d76,20,60),(0x4092c0c0069468d456a78,24,34),(0x1a429766fe4d766c97098,24,36),(0x29493dba79884e184eaa,24,39),(0x1dfbcd647eba5066f86b6,24,58),(0x4afbaf539194a6566722,24,60),(0x4cbfe152f44c087c3cb8,25,29),(0x1f6ab3e5314cb87f9e72,25,39),(0x18522020f2df2425aadd6,25,46),(0x21e2d3cefdaba349facc0,25,50),(0x42863170e87d44d31e580,25,53),(0x2c49ed330848bafd27264,25,58),(0x4c2e11b588f41421165e,26,39),(0x34fd81bbdb5787319d03e,26,51),(0x5e466aeb088238319cc4,26,58),(0x9bb8ec682c075a19cc4,27,39),(0x13efeffc38006f9ad0d4,28,60),(0x10ca07bf6916a8404894,29,29),(0x9264c026240642df616dc,29,36),(0x5400e746bcf0773a08bc,29,39),(0x1180a617f7d7819b5dac,29,40),(0x237687d0618a666df274,29,43),(0x17a51931b4b3bac67b728,29,47),(0x84950d730194d7893d4,29,55),(0x27eb15a8e868136060ff0,29,60),(0xe97d75cd28213435c348,29,62),(0x2cd0f818e342cf7b8a08,30,39),(0x195032f913f12447d5560,30,56),(0x7146da768b6938257728,31,35),(0xc3633182477ae04d28c6,31,51),(0x3c58834ecd0a64508821e,31,58),(0x299b260f7ab32c5dc4fe8,32,36),(0x114c83af2619c8f71870,32,46),(0x7a6000bd97592f5c8074,32,56),(0x10e7781e4dc53f4d37eaa,32,61),(0x38f91977d747c3ca9618e,33,51),(0x16fa1309b10d9063670e,33,60),(0x253f153be031201602628,34,59),(0x25d074339a860bd7bde88,35,53),(0x5d51a53ba5d62e22f52e2,36,59),(0x23d99f1521285334226,39,39),(0x1f7a01009ba92f59bba9,39,44),(0x2c5df42b16b4bd73d2eb,39,51),(0xf5c990680cf18774598,39,62),(0x385f35069e9a1a84f3e3,40,56),(0xf3948d8b9565ab14b70,40,60),(0x3e8c5857b2c3a5a36245,40,61),(0x18a74fdf1a7c568d3557,42,51),(0x2f06b0ceeb0e4d85439,43,61),(0x803aaa250d58df9de557,44,54),(0x8d55ab976ccf429909f4,46,51),(0x8643cc74e1174087c1ec8,46,59),(0x24001e1e86f5e023b5b09,49,50),(0x268928eb8b44f12b37d42,49,62),(0x151f8498d9daa0dbdd8ab,50,53),(0x242ee04760d96f7f072a3,53,61),(0x4e0307330a11e6d90048,56,61),(0x4cb263fd9958cd2e6004c,62,62)]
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
theorem conclusion : AffineWireTree.Solves t15836 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15836

namespace W113Vega13.C00.N15837
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15837
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15837.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x156d626f123608d9feb4,0x1000200111100,[.raw 2 0x1fff55f 28 0x13a0202c53d02ac371933192f0929012764245a1f781d0a1904bf15]⟩,⟨2,0x2ad7813eef0f02c075d4,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13a02012b020b04]⟩,⟨2,0xfbe6fd90cbb02ccbad8,0x1020100110100,[.raw 2 0x1fdf5df 35 0x3c3e4b3c01873b02d93a05370196344133032908272420381d1a19041401dc1b013d02]⟩,⟨2,0x1a726012d96ac6eb0bcc,0x1001210101100,[.raw 2 0x1f7775f 12 0x13702030401360133012f06]⟩,⟨2,0x8cfd827938e54b76cb0,0x1001010101112,[.raw 2 0x1f77757 29 0xa3c0f36053514324631462e02270a1a04190618141204117819012f02]⟩,⟨2,0x1257c6397a2d94b76600,0x110100201100,[.raw 2 0x35dff5f 22 0x13e02012a01290128012701261421141a461901af11]⟩,⟨2,0x8394b73b92eb07871f0,0x110100201110,[.raw 2 0x35dff57 44 0x13e0136013306048d3c04a63b06b938323702ac3502932e06d22c092a19281f2607e81902b617780e1c901b]⟩,⟨2,0xb0ed42d1158626c0b9c,0x120100101100,[.raw 2 0x37df75f 25 0x13e02193b053a1436143404210219021702150414100d3c15]⟩,⟨2,0x1469e1833c004aa27524,0x1001011210001,[.raw 2 0x1f75dfd 44 0x48d3c04a63b06b938323702ac3502932e06d22c092a19281f2607e81902b617780e1c901b013e0136013306]⟩,⟨2,0x3cf141db95bd0b1788c,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013e02]⟩,⟨2,0x22c58ddce86fdfb477bc,0x110110000112,[.raw 2 0x35d7fd7 35 0x4b3a64374b34048d334b2e022a032802ac245a1f01961d50181e123c1005a31b013502]⟩,⟨2,0x11eae13585cc363b7e14,0x110201010001,[.raw 2 0x35fddfd 10 0x12f0201370136013206]⟩,⟨2,0x15b64160f263eef51024,0x1021011010011,[.raw 2 0x1f75df5 25 0x193b053a1436143404210219021702150414100d3c15013e02]⟩,⟨2,0x13ac3b07ddaa0db6bec0,0x1010010001211,[.raw 2 0x1df7f75 29 0x13102193c323b19337d2e01af2c032702260a203c1d1418461102c517]⟩,⟨2,0x9808c106900e8c6548,0x1010010001112,[.raw 2 0x1df7f57 27 0x131020a3e0a3d0a3c0537052f0a2e142c081d0219061704122817]⟩,⟨2,0xcee42f36b9a47711ab4,0x110010000112,[.raw 2 0x35f7fd7 34 0x133020a3e01913a0f380537143601dc35052e032a1c1f3e1d3e1718141e1203811b]⟩,⟨2,0x11eb6ac60daca4892100,0x120010000111,[.raw 2 0x37f7fd5 36 0x13302058a3e02c53b04a63a04d83601e13504a62b09280b2646205a1d46146e0d089a19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15837.length) := [(0x1b632da48de6d29979b4,3,40),(0x8b328b3cab8b28b9361c,13,54),(0x56c04c86b33f66d010a4,13,56),(0xa9264e045513aac7de24,13,60),(0x64a366763a74db82f54,13,61),(0x2a02b8ee07079583604,14,39),(0x241e16e9be71359956a4,14,51),(0xcf3c31d2ea1941641a4,14,60),(0x4afff07af9c8373df70c,15,58),(0x8e531460d4721295380,16,29),(0x16aa50289d7301008bb0,16,46),(0xe5e737762f2c14102b20,16,58),(0x3093eef6aac63b2cc8,17,39),(0x117dbd759c0bb4be9a38,18,58),(0x4dccdcd8b1c3a79a3c,19,39),(0x67e2da0e6cef4496b0a8,19,58),(0x53f1e8152bdb5eb789c,19,60),(0x1823b4e8ea66e9931430,20,24),(0xf8beb6ae38cf9835f1c,20,61),(0x30b3483b6d8628047404,21,61),(0x1d9b45deedbe616fc558,22,36),(0x2c79211b7d635aeabbc8,22,51),(0x158599d39da51f665520,24,25),(0x3ba52dbab2f205c0f3c8,24,43),(0x257c304d30045fe1bb0,24,46),(0x535bea58f8a526895dbc,24,55),(0x63091b2bd5db5a6de0fc,25,43),(0x9a2c998aa3cf88cecebc,25,53),(0x401f4bb829ef313bae90,25,56),(0x671bc587411f24086ac,26,39),(0xb78d31a28510ce74040,29,29),(0x278f3a6a492e91018808,29,30),(0x3518aaa794edda09a68,29,39),(0xb3e55b871c38147488,29,40),(0x2a696a123ab89b87a70,29,41),(0x4e47516392f5bcd2398c,29,47),(0x15548a09bc717b4698e8,29,51),(0x3a7ef592ed0d8baaafd8,30,46),(0x24115e6fe0cab185234c,31,43),(0x1659f44728c0bada34c4,31,52),(0xf85f9f503b4c03b5e50,31,56),(0xafc9c1cc8c2b3324e378,32,36),(0x598844cfbb0b36f3d0c,32,39),(0x7316cd06ca882de2c24,32,61),(0x129a29ac7260a46aca44,32,62),(0x22180105591a3959b3ec,33,51),(0x1cb5c27e8fce3166218,33,60),(0x88c4229aa85af88e0430,36,46),(0x17959f2205d9d5a73dcf0,36,59),(0x6c9a5f4fa838c55b417,38,43),(0x4fead1edd75ce387679,38,54),(0x2ded03bd16ebe09143d,38,56),(0x6090c8cd0187cf0fcb9,38,61),(0x2247e7812bf30f7129a,38,62),(0xc54f98bdfdd7947340,39,39),(0x408943f84a26285eba,39,42),(0xc81d1a687efd1b84bc,39,44),(0x1226049e9f5910a8410,39,46),(0x1302026512001b0dc5a6,39,51),(0x1c2d55af5f7992a19fa,39,60),(0x39948b639b804719a4e,40,46),(0x5b23e8b6a467133d3aa,40,56),(0xcbacc505211fe46a28,40,61),(0xd8325f5c1a6000c35fa,40,62),(0xbd4f5ecbae7e9eff9e4,41,46),(0x10b1158cfcbcbfc53fa,41,61),(0xabde16efda24bff403e,42,51),(0xf2e9eeb0baaa408b41c,42,58),(0xaeb8e956515c509fd8a,44,54),(0x61d9b83c2566a9c969d0,48,51),(0xb63d787433452252bd9c,49,50),(0xef4e3cc1bafc5241c8a,49,60),(0x78a86b85515e70e5b78,51,56),(0x6be8e437871a1aee473e,55,59),(0x1d71788ccd57e576f04,60,60)]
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
theorem conclusion : AffineWireTree.Solves t15837 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15837

namespace W113Vega13.C00.N15839
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15839
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15839.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x27bc0,0x1001010101112,[.raw 2 0x1f77757 29 0x53c053b0a38053605320f311e2e01270a1a0217021608123c19012f02]⟩,⟨2,0x31ade,0x1000100111200,[.raw 2 0x1fdf57f 31 0x13a024b3c32381935323201962e642d192b032707260a210a1f321d01e119]⟩,⟨2,61860,0x2000100111100,[.raw 2 0x3fdf55f 21 0x13a02323c19331932322b012a022802270a0d7d11]⟩,⟨2,31127,0x1001010100112,[.raw 2 0x1f777d7 29 0x143c0a3b0a390a3814370a34282e012a061a081908165f17012f020304]⟩,⟨2,80115,0x2111011000011,[.raw 2 0x3575ff5 21 0x323c19331932322b012a022802270a0d7d11013a02]⟩,⟨2,67574,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0x23894,0x110201010001,[.raw 2 0x35fddfd 32 0x12f02643b373637324b2e4b2b03271e240a1f101d0219461808170a1401eb1b]⟩,⟨2,37763,0x110201010011,[.raw 2 0x35fddf5 10 0x12f0201040137020304]⟩,⟨2,0x33366,0x110110000112,[.raw 2 0x35d7fd7 35 0x4b3b193a4b38048d334b2e062a01290328039024461f01961d78181e1005a31b013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15839.length) := [(2014,0,0),(4108,0,1),(4872,0,2),(4373,0,3),(4302,0,4),(4530,0,5),(3862,0,6),(4753,0,7),(4405,0,8),(4100,0,9),(3969,0,10),(3717,0,11),(4177,0,12),(1808,1,1),(4514,1,2),(4181,1,3),(4336,1,4),(4292,1,5),(3590,1,6),(5059,1,7),(4383,1,8),(4070,1,9),(4345,1,10),(3487,1,11),(4469,1,12),(97189,1,39),(1505,2,2),(4167,2,3),(4160,2,4),(3737,2,5),(5469,2,6),(2934,2,7),(3921,2,8),(4428,2,9),(5048,2,10),(5412,2,11),(4316,2,12),(9856,2,39),(2106,3,3),(4358,3,4),(4219,3,5),(4234,3,6),(4242,3,7),(4259,3,8),(4233,3,9),(4256,3,10),(4250,3,11),(4226,3,12),(0x7dd73,3,13),(0x9bffb,3,15),(0x6e94e7,3,35),(0xf4fbf,3,53),(2149,4,4),(4187,4,5),(4354,4,6),(3951,4,7),(4147,4,8),(4241,4,9),(4425,4,10),(4521,4,11),(4469,4,12),(2041,5,5),(4786,5,6),(3664,5,7),(4180,5,8),(4296,5,9),(4625,5,10),(4775,5,11),(4166,5,12),(1549,6,6),(5419,6,7),(4675,6,8),(3901,6,9),(3576,6,10),(2940,6,11),(3937,6,12),(0x91330,6,51),(1122,7,7),(3648,7,8),(4431,7,9),(4781,7,10),(6173,7,11),(5046,7,12),(2090,8,8),(4302,8,9),(4520,8,10),(4754,8,11),(4094,8,12),(2092,9,9),(4249,9,10),(4143,9,11),(4389,9,12),(1713,10,10),(3676,10,11),(3865,10,12),(1286,11,11),(3761,11,12),(2313,12,12),(53748,13,46),(3094,16,50),(0x4f0ab,16,56),(1679,17,39),(56363,19,51),(37244,21,39),(0xa67de,21,51),(67027,24,25),(0x8efcb,24,35),(0x121a38,24,36),(0x7e4f0,24,59),(0x6e5c6,25,29),(55695,25,32),(0x296dd0,25,35),(126,25,39),(0x885ae,25,49),(0x90836,25,56),(0xe6f49,25,58),(0x705ae,25,60),(14302,26,39),(0xf9132,29,36),(2923,29,39),(24127,29,40),(0x21c63,29,44),(62974,29,46),(0xaf7d7,29,51),(58162,29,56),(0x202c6,29,59),(6148,30,39),(0x2f6a3,30,46),(97221,30,56),(0x2fcfe,31,51),(0x118f47,32,36),(1007,32,39),(25114,32,50),(0xa48b9,32,59),(6550,33,39),(0x3dbee,33,51),(0x119b2f,34,44),(0x41d48,34,56),(0x72d7e,35,35),(0x1f13d,35,40),(0xd94d1,35,44),(0x294934,35,50),(0x24b2df,35,55),(0x86380,35,56),(0x1ae5a,35,59),(0x18f8d7,35,60),(0x99749,36,56),(0x212cc6,36,60),(18306,38,59),(17026,39,46),(34595,40,43),(0xe0e37,43,44),(86588,43,51),(0x7c96c,46,47),(59390,46,54),(0x44aa7,47,50),(0x3c696,47,51),(0x62986,47,56),(0x22252,49,50),(0xa4788,50,52),(0x9ba19,50,53),(0x1bfac,50,54),(0xbce0c,50,56),(0xb8bfa,50,58),(0x3f59f,50,59),(0x19f203,51,59),(0x22ee9,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(314,![13,-14,-15,0,-14,-1,40,-18,-2,-9,29,3,-17]),(2060,![6,40,-12,0,1,-9,12,-31,-11,12,-18,32,12]),(270,![22,13,-23,0,-14,-27,22,39,-28,25,4,-37,40]),(1814,![8,14,-19,0,1,-6,40,16,-6,10,10,-9,-19]),(2205,![15,-3,-32,0,-12,-11,40,-40,-10,-3,34,31,3]),(198,![10,28,-13,0,-3,-18,13,18,-25,9,-12,-14,40])]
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
theorem conclusion : AffineWireTree.Solves t15839 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15839

namespace W113Vega13.C00.N15840
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15840
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15840.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x882fb80895b1dbbd4c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13a02012d020904]⟩,⟨2,0x30766b41fbd7019c4a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13a02012b020b04]⟩,⟨2,0x863100316aae722ca,0x1001210100110,[.raw 2 0x1f777d7 29 0xa3b053a0a370a3405330a2e01270a24081d061908182317012f020304]⟩,⟨2,0x60525b2efc785c467e,0x1001010101112,[.raw 2 0x1f77757 25 0x53b0a38053605320f311e2e052b01270c1a0a123c15012f02]⟩,⟨2,0x12ede05cdd41de2914,0x1001210100100,[.raw 2 0x1f777df 10 0x1370201360132012f06]⟩,⟨2,0x2493a8843e10a33562,0x1001010100112,[.raw 2 0x1f777d7 31 0xa3b0a380f3705340530192e0a23041a041902160613040e3c19012f020304]⟩,⟨2,0x1dcbcc9f5951f1b3a,0x110201011001,[.raw 2 0x35fdd7d 29 0x12f0203040a3b053a0a370a3405330a2e01270a24081d061908182317]⟩,⟨2,0x36b67e7058af402aa2,0x10110201100,[.raw 2 0x3dd7f5f 23 0x13c02053b053505330a23021d021902130211020d0f13]⟩,⟨2,0x6cfb81981de4609d1e,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013a02]⟩,⟨2,0x2ac6bb1c9b8fba6dfc,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13402012c0209020306]⟩,⟨2,0x2f70e6ddc5696adc8e,0x110201011011,[.raw 2 0x35fdd75 10 0x1360132012f06013702]⟩,⟨2,0x1d97da67dcbcf22c32,0x110110000112,[.raw 2 0x35d7fd7 39 0x4b3c01e13b323a0196380784334b2e092a0829032803f424018c1f01f01d01d21808e51b013502]⟩,⟨2,0x1c8eb27d115ea60ce4,0x110010000121,[.raw 2 0x35f7fdd 6 0x13302013602]⟩,⟨2,0x2c55ba3028b44cc252,0x110010000112,[.raw 2 0x35f7fd7 39 0x13302193c323b05d53a1938193708fe350e2a0127018c1f02c01d02b6170182140182120ed31b]⟩,⟨2,0x360c263099e41a4066,0x1101001210011,[.raw 2 0x177ddf5 23 0x53b053505330a23021d021902130211020d0f13013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15840.length) := [(0x4d6f693f306f1b2a7e,3,38),(0x1ab341231cc9442dd0,3,40),(0xfa5191d478d8e930,13,13),(0x3e9661379025ae3a44,13,25),(0x126957d7ebeee83ce,13,40),(0x121742ede8f0d9251e,13,56),(0x60f443bc0e5d7894fa,13,59),(0x106dc0054f07d8903a,14,39),(0x21975f758402ce8920,14,59),(0x10409d51198651a890,16,24),(0x12d6acf2c6bcfc484,16,49),(0xdb551449ae5020e7b0,17,25),(0x13696ff117cd2f56742,17,59),(0xb600705a823fdec3b0,18,35),(0x701d17f27aff70c38c,18,50),(0x1313838f14080e9476,19,51),(0x1b774a0da2e1a9aa4c,20,24),(0x42b0cafd145c8a7376,20,56),(0x4d014efb81a7482094,20,60),(0x3b0f013e5d4b9b36ec,21,25),(0x302d9e9940d1a1f520,21,50),(0x102f0074c2bc0eeea5c,21,51),(0xad39571d27fc903754,22,25),(0x19a89b2450e471122,22,50),(0x29c80985ceef203bb0,22,51),(0x1cd721b6323bf7095c,22,56),(0x4bb2e70a1419fc1e2c,23,29),(0x1674ca74a6c912b44,24,24),(0x637dcc29f7dbf8b916,24,54),(0xaa79df3a5e424d1370,24,58),(0x26073d7b1969a20f856,24,60),(0x71a88b4d30bad719a4,25,26),(0x214d43e063b701ca90,25,29),(0x26e077486bcdc61614,25,33),(0x68ff3dcb29db5d404,25,38),(0x42cc567af77c440a3a,25,48),(0x42f5c8861e0d7e6e9c,26,56),(0xe346266950698afebc,26,59),(0x1f47835468c8c4e75c,29,29),(0x7e83d0a19633ec681c,29,31),(0x9ec0664464c3780dd4,29,36),(0x196836165a167b809a,29,39),(0xa0e8bc58efc436c3a,29,40),(0x8c6be328c2d45389b4,29,47),(0x556817d33560a8a24e,30,56),(0x1e63af6ea3e8ba53110,31,35),(0xe741987e4b26d741ee,31,43),(0x2f59893999c1f757c8,31,54),(0x80d07236e4b88ecadc,32,36),(0x189af980b57a01bc52,32,39),(0xd77ef2cf214bc882,32,40),(0x101335e92520e3745fc,32,51),(0x4320c944173ac23b8,32,60),(0xbd8c52570d293fe524,33,50),(0xabfe4c2c81322c5c96,33,59),(0xf46de53afe1d85702,35,39),(0x4b226301a17434ee4a,35,40),(0x10f950504cc09ea9e6,38,56),(0x25b60f1129d9895d6,39,39),(0x366cd079a7c4e10ffb,39,46),(0x56b018c773299a9b,39,48),(0x46ccbc359456d0a7b,39,49),(0x152e63ba8c54a3efd4,39,51),(0xa822c50e88cd97f4b,39,52),(0x25d40e79a3287e7041,39,53),(0x5baa05d60c5ef3ccc,39,56),(0x11ef66b73a520dca36,39,58),(0x953637dab2b636a73,40,43),(0xa82ecb5b8414583a9,40,54),(0xf7abab0784b87fccc,40,56),(0xb74fcde93c22d9c98,42,50),(0x57f43bf3d2157f98c,42,51),(0x2a1b8bdc590040d1979,49,50),(0xc623c3750fc36ee4ac,50,56),(0x532441db3544e96179,50,58),(0x18eac56f7c855e01773,50,59),(0x97b076fb2b830cae40,60,60)]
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
theorem conclusion : AffineWireTree.Solves t15840 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15840

namespace W113Vega13.C00.N15844
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15844
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15844.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x88d6a27758acb3fd304,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0x5c72a0d28b2351eb180,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xe1fe315a7192ed166f8,0x110201010001,[.raw 2 0x35fddfd 10 0x12f0201370136013206]⟩,⟨2,0x32cb693ebe730e45ef8,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013a02]⟩,⟨2,0x194d14895ec62c083b8,0x1001210101110,[.raw 2 0x1f77757 10 0x1370136013206012f02]⟩,⟨2,0xc46038fb109524ed4cc,0x1001010101112,[.raw 2 0x1f77757 27 0x53d053b05390a38053605322831372e0227101a12126417012f02]⟩,⟨2,0x16daae35c61d329d8b00,0x211011000011,[.raw 2 0x3d75ff5 6 0x13a02013902]⟩,⟨2,0x21cd3e236619cbbaf4,0x111012000011,[.raw 2 0x3577ff5 10 0x13a0201380136012c06]⟩,⟨2,0x1295ce713b1ca41d7534,0x1001000210011,[.raw 2 0x1f7fdf5 32 0x13d0201fa3801fa2e01e12c012a132808270c266420641f01dc1e0a12088117]⟩,⟨2,0x5cc0a82f58da5a73dc,0x110111201100,[.raw 2 0x35d5f5f 32 0x1fa3801fa2e01e12c012a132808270c266420641f01dc1e0a12088117013d02]⟩,⟨2,0x6683f9b2d03465a7b38,0x110111001102,[.raw 2 0x35d5f5f 34 0x1e13a03db383237322f02ac2c0328072602ca1f461c1e1b4618461207b619013d02]⟩,⟨2,0x14d25a8523346daa0b0,0x110010000112,[.raw 2 0x35f7fd7 21 0x1330205370f350a240221021d0217021402121411]⟩,⟨2,0x3553e22b89b6d230abc,0x110010001211,[.raw 2 0x35f7f75 29 0x132020f3d053c1e380a360535052e282c0f2b012702200a1d0a181e19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15844.length) := [(0xcbda2f42d31595adc14,3,38),(0x100f9534ade05bf3520,3,40),(0x3bc14bcfba3f72fff148,13,36),(0x79df3acc35bd315850,13,46),(0x88034874ec55582f020,13,56),(0x1817cd9ddd30035b6034,16,50),(0x3fc43b7b028037397b90,16,56),(0x2b4ff1538ee73d8547b0,16,61),(0x1078944b858f3387284,18,56),(0xcb6a9fe0e485a0167d0,18,60),(0x24f1143b6ecc589810f4,18,61),(0xbb1803d941999d7368,19,56),(0x41579b3daab039bcd6c,19,60),(0xbc97db84fd9f7a30ee,20,39),(0xbd03c40cc3716a729e4,20,51),(0xde910c66bb03a1dc4b8,20,59),(0x38af7504053666c5dc,21,39),(0xc6ecb2e3b6052a9f10c,21,56),(0x504dea076561cbc09a0,23,59),(0xa0e347ba01d21d34db0,24,24),(0x1e0822be22ab136a6b10,24,25),(0x1c2d78e5d88403abc450,24,36),(0x5897b5e369bc666de0,24,39),(0xcdc086be36d0feb39f0,24,46),(0xaa95f780822735093ac,24,50),(0x1075f52b9aa8866b5100,24,51),(0x2bbe77d1c123733d6af4,24,58),(0x1c0ceaa62e8e82669100,25,29),(0x9aa1b128e4c84826c08,25,32),(0xe83041e4ffd8b402e0,25,38),(0x10818f1553355dd9e42,25,39),(0x7a90b03775704a8d1f8,25,43),(0x64c1fc87470c6f5ae368,25,56),(0x1977fb07aeda34d05dbc,25,58),(0x8a4232ac221d3de6648c,25,61),(0x14e751231f0487c9e12,26,39),(0x99d7914354b967f2484,26,51),(0xa5dea0241f313dc14d88,29,36),(0x1f07b7488e504504be20,29,46),(0x1c2c601acc77ed74ecb8,29,58),(0xddb7bfff73ad442c5c8,29,59),(0x8e7c93fb20285c6db20,31,54),(0x298904b660f13fc2753c,31,61),(0x6690d80e273e86026ab0,32,36),(0x32f50eb42ed0ce9b2fe0,32,44),(0x177c4dd2e6e933d08bf0,32,46),(0x1e0bf82ca0081ec9d35c,32,53),(0x1f631029b7a87b1ded30,32,56),(0x2254bb5928ed892ee570,32,58),(0x2a0fcba155c160285a,33,39),(0x2e9181e92355ce265968,33,56),(0x3ebf88159545836d5750,33,60),(0x2541114854754745d690,35,35),(0x7f844284dd52032f26c,36,38),(0x77308df87d583176e0dc,36,49),(0x27f3db49445ca5c181b8,36,52),(0x537b5c9a2ad68623d28,38,58),(0x1a8a5e30b8309931ce,39,39),(0x8bf67a3e930bb8229,39,42),(0x9b4d776025356bf5902,39,44),(0xbaf8d1217f2bb5da69,39,46),(0x30908e1cc1d863b209d,39,52),(0x77db79fff473fbbb0db,39,54),(0x182b726c4788d019056,39,61),(0xe37ec6ce8de7e87f5c,40,56),(0x1a072f3fc2cc9d0a21e,42,51),(0x895181b738cb951172ba,43,58),(0x8086ca2e633645e46464,44,61),(0x51adbf8caf2df28fab7c,46,51),(0x832cfbca9bbb41eed7f2,46,59),(0x171a2b500910ee7e842a,49,60),(0x1dee80ac77f68d0da112,51,61),(0x20d5590ab0bcd1424cce,53,56),(0xef964c8c21e10bd3834,57,57),(0x3132dd54cbd2733eff6,57,60),(0x13d264173fa6469368a8,57,61),(0x82ba4b70cc06e4704404,58,58),(0x2b4885a448adca9008cc,60,60),(0x3722e1cd2547b195bee8,60,61)]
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
theorem conclusion : AffineWireTree.Solves t15844 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15844

namespace W113Vega13.C00.N15845
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15845
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15845.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1e499a3c1428e85f04a2254,0x110201010001,[.raw 2 0x35fddfd 10 0x12f0201370136013206]⟩,⟨2,0x46f0bad3edc91777cd8860,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0xbce704e801983bcc0c9f3c,0x210110101100,[.raw 2 0x3dd775f 8 0x13d022204013c02]⟩,⟨2,0x34dec0cd1c0c5459380b4c,0x110201011001,[.raw 2 0x35fdd7d 12 0x12f02030401370136013306]⟩,⟨2,0x7b2e292173ece65fd79c20,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xac355d7afa47da2f256e58,0x1001010101112,[.raw 2 0x1f77757 25 0x53c0f380a3605320f31232e01270a1a0a1202103c15012f02]⟩,⟨2,0xa4bf6099da9890fb611450,0x1001210101100,[.raw 2 0x1f7775f 12 0x13702030401360133012f06]⟩,⟨2,0x38243ebc7b80effb116426,0x1001210100100,[.raw 2 0x1f777df 10 0x1370201360132012f06]⟩,⟨2,0x8302476dfd2ee209adde6c,0x211011000011,[.raw 2 0x3d75ff5 6 0x13a02013902]⟩,⟨2,0x2cb2df5a5c84442cf839c4,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x2573d10637cd6b54c7746ae,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13c02013d022204]⟩,⟨2,0x6bba721cc50d80bc07a3ba,0x1001010100112,[.raw 2 0x1f777d7 33 0x4b3c4b394b384b374b3401e12e022a0327141a1e191e161e1303a919012f020304]⟩,⟨2,0x2cd013e456823aad0e7e8a,0x1001010101102,[.raw 2 0x1f7775f 14 0x137013501320601360133012f06]⟩,⟨2,0xd04888b0f7d34595128b5a,0x110110000112,[.raw 2 0x35d7fd7 28 0xf38053769330f2e012a5a240c1f1e1d161806120c10018717013502]⟩,⟨2,0x57f7fefd0c9ce1e26cba76,0x10110101102,[.raw 2 0x3dd775f 16 0x13d01380136012f012e02220c013c02]⟩,⟨2,0x46ebd4fbc989f0b509b42a,0x110010000211,[.raw 2 0x35f7ff5 23 0x133020a380a36052e052c052b0220021d021804110f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15845.length) := [(0x635d461541bd9198e5b6e6,1,39),(0x1dffcdc1cd5e4983290bb4,3,38),(0xaecd1e5a2c6895c744264c,3,40),(0x37238097dc57e5c1f9cdf12,13,46),(0x54c60006f4fb04b2895d82,13,53),(0x436082763df314b732f6452,13,56),(0x17f30ba200075fd0b613f0,14,54),(0x2c7d2184c6528b0e884ce2,14,59),(0xba4dbfc709ebe0fe1f23a4,15,36),(0x15a19004cf64beaf1b358e6,15,46),(0x1f3231486e1a31681b075a,15,56),(0x22314395012c7e6c5e19882,16,56),(0x1976fd75e444294d5019058,17,51),(0x1460dc0909dede2476cfb82,17,52),(0x14ce18ff6c62dd506c9f738,18,29),(0x1469548fcfe812673b7b7e4,18,32),(0x5ea70f09372dc4dd0e0ce80,18,35),(0x16e4ef505b29295d515bb8e,19,52),(0x3fd0292384e8f7a07153150,20,36),(0x2b4722616621922c00e9692,20,46),(0x448e15c46262b21776fb58e,20,60),(0x1431e3f3d841573faf64596,20,61),(0x28f94bc21715420666ee5c,22,25),(0x71cc2850cf37ad8c32c54c,22,36),(0x122f054dcc609935975df9e,22,59),(0xf7a7bb9a121fc8cdc4deda,23,50),(0x21b5d6aada77c24f3107b0,23,59),(0xcb9fd76818d7e5a418f09c,24,24),(0x1727eaf2050147321b270b0,24,25),(0x64e3c64b27313d060eaffc,24,39),(0x15673a0e261ed1c1d9041c,24,46),(0x14467dc81e77584d4fc23dc,24,57),(0xec4431f32397cbd21d027c,24,60),(0x32a9ebaed3e4cedef6620c,25,26),(0x172e5ad9a89013c32746780,25,28),(0x3aaaf76828f267f48c4964,25,38),(0x3a3e2eca0f5b4063d264b0c,25,46),(0x1bd18744bafe85709f9bb2e,25,58),(0x2a2059149e5095509123e9c,26,44),(0xa2d89d23861976cb430440,26,46),(0x392f02d7e9c79110cf7c35c,26,56),(0x4835dc778db380d6692cfa,26,60),(0x415025452a8ac453ddedb88,29,36),(0x3eb28cc3c211ab3c492342,29,39),(0x35e90578889e4cc20feb398,29,47),(0x2370dccd51dc6d8f8a5bec0,29,55),(0x42f286f878054ad1578fe1c,29,60),(0x25fa6bbdd58e7f4e99a43fc,29,61),(0x1649d972b4e2d2844491748,30,32),(0x3ba2ef7e46df83bdd373140,30,46),(0x376b80329dde96c3fa5257c,30,50),(0x2527ba0e4526f6c46bb0f34,31,35),(0x1216e394dde723c49ad4dd0,31,51),(0xfa49c77d9dce7f0d1d85d0,31,52),(0x89d7bd1b7d2bac33cd70f2c,32,36),(0x437929bd129063083313c4c,32,46),(0x10febe5f6e3d0fb122f1cd2,32,50),(0x55a5e4d246ab055a956ea2a,32,61),(0x9ce47df80d283850421aca,33,56),(0xee4c8fa6401954c9d45146,34,44),(0xcf6aa08958bc710310f368,35,39),(0x19852fd0a59730bda8fbf0,38,59),(0x4b441d7604210a0e46a50,39,39),(0x696478ea3993617f77ad39,39,52),(0x89a28174bdf5358f70d234,39,54),(0x1285d8add24cffbff26366,40,47),(0x38da6565a7bafd23134233,41,56),(0x2adf76cf3564aa9396e67b,42,51),(0x14cf6f495914dae758a9eb,42,52),(0x1773b8c5d9a58ad98639df0,49,49),(0x22d6004eb43519732850c4,49,56),(0x4c978f729bab75943a4512f,54,60),(0x6b87b20243a354ea669e208,57,57),(0x1c022802c946bfc89fb76e9,58,61),(0x103dea37471b5bb21afb2a3,59,59),(0xecc0b871940b0e3cb903991,60,60)]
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
theorem conclusion : AffineWireTree.Solves t15845 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15845

namespace W113Vega13.C00.N15847
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15847
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15847.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xa596bd83a148c71ed2,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0x96f350ca3c51830de,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2dc36d01dfc6fa28eea,0x20110101100,[.raw 2 0x3fd775f 10 0x13c02013d0139012b06]⟩,⟨2,0xc6096dc96d595b354e,0x1001010101112,[.raw 2 0x1f77757 31 0xa3b0a39053805360535053214310530232e01270a22041a0812371b012f02]⟩,⟨2,0xb10da9b49c982f6e5a,0x211011000011,[.raw 2 0x3d75ff5 6 0x13a02013902]⟩,⟨2,0xc00de03a4b68103b72,0x1001010100112,[.raw 2 0x1f777d7 33 0xa3b143905380f3714351e3405330530372e01270a220813040d501b012f020304]⟩,⟨2,0x53b233cd466437b16c,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x9a09f61b65c78b209c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013a02]⟩,⟨2,0x12dff796e89e8873e4e,0x110201010001,[.raw 2 0x35fddfd 10 0x12f0201370136013206]⟩,⟨2,0x48afaace8f1229c8,0x110110000112,[.raw 2 0x35d7fd7 28 0xf38053769330f2e012a5a240c1f1e1d161806120c10018717013502]⟩,⟨2,0x5e90372890ad45a986,0x1121001010011,[.raw 2 0x177ddf5 10 0x13d0139012b06013c02]⟩,⟨2,0x127d1267b5e6b7253c6,0x110010000211,[.raw 2 0x35f7ff5 23 0x133020a380a36052e052c052b0220021d021804110f13]⟩,⟨2,0x1a6ef47e73aac4b220,0x110010001112,[.raw 2 0x35f7f57 25 0x13202053c0f37053614350a340a2f052c041d021704131e15]⟩,⟨2,0x107993c3240a990ec34,0x110010000121,[.raw 2 0x35f7fdd 6 0x13302013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15847.length) := [(0x102904ff155f4b717e4,1,19),(0x2024364528a5280b54e,1,57),(0xa2ddf91b5f7bf4b404,3,30),(0x11d7a6054a294274802,3,40),(0x1b383f2c78d5b84f04,13,46),(0x22461d3f2604cb8c7ac,13,52),(0x865e990553fa4747ae,13,54),(0xced26deed03ec21110,13,56),(0x175e058448a3f7736f8,15,46),(0x186de109a3c4d0e5d22,16,46),(0x1222e1f0c9be31f76a0,16,50),(0x24bf185877ec9058176,16,56),(0x7090692ad010351acca,17,51),(0xe427ea995b80165fdc,17,54),(0x49f863dfe40d2a73f4,17,59),(0xd892c58eb47ded35f4,18,54),(0xdd71c084f2d171ec48,19,54),(0x3ca1daa1684a2f23e24,22,36),(0x4db19a7e7f0e21bc9dc,23,35),(0x72187301c281c8f2d44,24,35),(0x2fe2872cb191f49d6e,24,39),(0x1b20302452e7a45a3f2,24,44),(0x178a3c370ff14943fda,24,46),(0x5d3b4b4f707ec606958,24,54),(0x7e8afb81cd3cda1552,24,59),(0xd98157810b1872db0,25,25),(0x2c742b1184ee554128,25,32),(0x7cb311138e6996a0cc,25,35),(0x3008f561497212f13bc,25,46),(0x610c73018efdb375ea,25,53),(0xa4205700f8f9a20f30,25,56),(0x5cef5592b817304a70c,25,60),(0x109478a581b9b1336e4,26,51),(0x1035bc09fb98de53934,26,59),(0x6e513b30ae91cc5a90,29,29),(0xa661a00e720ad8515fc,29,36),(0x4865ceccbafab24a07c,29,58),(0x1e8053a644b7ef37670,30,35),(0x199f528659fa2e42de2,30,46),(0x1d4a5489c93b9b5c39c,30,50),(0x4e70637981464285f98,30,56),(0x3a1989113a6cd286ae4,31,35),(0x45e8483218e6589e066,31,54),(0x88c0b672e8a00f78694,32,36),(0x57daa2c67561a18214,32,39),(0x282737ced1189ed35a8,33,51),(0x58858a936048042b66c,34,36),(0xb09b1f04ebdff7e49a2,35,44),(0x89090b1f88bc7e738fe,35,46),(0x339724f3b03c85b3218,35,60),(0x51c491a4e9cb805640,38,59),(0x4ff416c03a2e6cef0,39,39),(0x3b33b8ebbe51a1a6a8,39,44),(0x85650cf72ffb355164,39,46),(0x81fcad86394fc0d673,39,52),(0xf8e43fd11b55b9993e,39,54),(0x3a472fdbfe70b7da32,39,56),(0xa987f2984627517be0,39,61),(0x2969897a6deb072cf8,40,56),(0x7611ad54ade49dcff3a,44,54),(0x1529c8a2de516e17a0a,44,61),(0x4715fea7a4164c37d1b,46,50),(0xc6d7c09dccee05772f,46,58),(0x499958c4c8dbca1712d,46,60),(0x13076f8d4aac378021,48,59),(0x2000619b258b084eac2,49,57),(0x24b5a78fafeaabc5be6,50,60),(0x3e75f3338dfa766183f,52,52),(0x2a12b6f0ae0f2c70b02,52,57),(0xc7aeab5e6039d29aa55,52,59),(0xeabdb50b4625660f51,54,55),(0x9cd3194ba013b4d41a6,54,57),(0x7475308bd087b30ddfc,54,59),(0x9a9ee19fb8a94a0980,56,60),(0x7937b88a1d97a7238ac,57,57),(0x30169d87c9bb07f2920,59,59),(0x13e5c6998f90c4fafabc,59,61),(0x4b7c7b3b617ca9ac660,60,60)]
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
theorem conclusion : AffineWireTree.Solves t15847 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15847

namespace W113Vega13.C00.N15848
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15848
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15848.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x386eaa14457f59d3f9dd62,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x4a8230b30dae175adc976a2,0x1000210101100,[.raw 2 0x1ff775f 22 0x13d02012a01290128012701261421461d141a01af11]⟩,⟨2,0x4b31fb5491087a9c2f45b8,0x1000210101110,[.raw 2 0x1ff7757 27 0x13d01360133060a3a0a3805370f2f0a230a1d021c041804111e13]⟩,⟨2,0x21bcf81fe6086c380eb0878,0x1001010101102,[.raw 2 0x1f7775f 14 0x137013501320601360133012f06]⟩,⟨2,0x21dcc2c74998da0124a8c7c,0x110201010001,[.raw 2 0x35fddfd 25 0x12f020f3d0a3b0a3905360a310f2e01270a22081d04181e15]⟩,⟨2,0xb2e6f5eff03853ab69d6a4,0x110201010011,[.raw 2 0x35fddf5 12 0x1360133012f060137020304]⟩,⟨2,0x8d93981e08ea14a5a8ef06,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x737fc01212f378969281ca,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013a02]⟩,⟨2,0x145fa8f555ab9a4641d1eae,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x1c21f53fcff9261c2b8f6fc,0x111021000011,[.raw 2 0x357dff5 8 0x13a02013d020404]⟩,⟨2,0x51d81e438b3adc1d5ef84e,0x211011000011,[.raw 2 0x3d75ff5 6 0x13a02013902]⟩,⟨2,0x17c5e2e06a7059a86514b12,0x1001010100112,[.raw 2 0x1f777d7 33 0xa3b143905380f3714351e3405330530372e01270a220813040d501b012f020304]⟩,⟨2,0x79f9ccb446af0abd0996a8,0x1001010100102,[.raw 2 0x1f777df 14 0x137013501330601360132012f06]⟩,⟨2,0x7bd690c5a6a6302674b25a,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x143e5d3971eb7d56097083c,0x1011010001211,[.raw 2 0x1d77f75 8 0x130020304012c02]⟩,⟨2,0x4cb22c932ae99ea0e47926,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013d02]⟩,⟨2,0xba7189d38d659ffab5644c,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13d02052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x5aedd442929d336e1c9932,0x11211000011,[.raw 2 0x3d75ff5 21 0x33d023c013b013a012e022b021d02060411013902]⟩,⟨2,0x2722bc1bcf7f3326e7210fa,0x110010000121,[.raw 2 0x35f7fdd 6 0x13302013602]⟩,⟨2,0x342f51fc2728a05ef34990,0x110012000101,[.raw 2 0x35f7fdd 10 0x13a0138012c06013602]⟩,⟨2,0x4ddc6ae2cf708990b38860,0x110210000101,[.raw 2 0x35f7fdd 10 0x1370132012f06013602]⟩,⟨2,0xf89174da2a3fbff6af182a,0x1001011011012,[.raw 2 0x1f75d77 17 0x13b020f3d053805331423081d0211050d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15848.length) := [(0xb666f327f2c531d61e4404,1,38),(0x1639216f137b62dd117791a,1,39),(0x212ae9123537e4df7c825ba,3,40),(0xbfd29f2bdea153bd096b6a,13,50),(0x2f3d0c11dccb165831cb760,13,53),(0x265eb0fe978f0e2f2c4dda4,13,56),(0x319a1f502e679862586ae4,14,25),(0x1b86c68d31af3cb27dd56e,14,52),(0x50a7b4fe780f4689bff3dc8,16,49),(0x244403c78ee72d2cb6f15e,16,50),(0x1a939d28c156079ce1042ac,16,56),(0x3811327b6409d655240528,17,25),(0x79bce4ba549aec01da39d8,17,39),(0xba75ad0b7c73ed9666963c,17,44),(0x1379fb5593fe81e79cb97a,18,52),(0x28d452af2e87f8708a1574,19,57),(0x11f12bf302d5caf47023940,20,35),(0x3a747b2691aa55ff555b928,20,46),(0x7591f026e3069a88db1296a,20,61),(0xc66e304f55cb11a99340e6,21,61),(0x37b696b7f97433bdcc172b0,22,25),(0x154f3b736fa743980164418,22,50),(0xe0526e87ea717ecbd327da,22,61),(0x1ae432c133df9d846989f1c,23,35),(0x10b5f87453e8be4d060fb64,24,25),(0xb6c396a3b8f5112bd3712,24,39),(0x22ee90464861229d971fb38,24,46),(0x36bcba7816dc5fd7ce8330,25,26),(0x6706c3976b234ee19736ab4,26,35),(0x23ac0e08dc41f5b85e864be,26,59),(0x29bee3706952f5974c81674,26,61),(0x3b84bcd29ce2a91920535a,27,44),(0x6b530fd1466585634c9bfac,29,29),(0xa34caf31ab1a380bb27d38,29,39),(0x9e0f0237aa91da9a4c5928,29,40),(0x67a77088f7fa89837f034ee,29,44),(0x22f30186a1930b08ab5e448,29,46),(0x2817022841926f1d27ac616,29,60),(0x1146da82db2609e0ac98eac,30,56),(0x2efd833d815505246d3f872,31,52),(0x4f33e63744c5b7298beda0,31,53),(0x1f4ed40fa23c4bf722b8ffc,31,56),(0x51faef3bb3f253d5c928d4,32,39),(0x9999ca2d500415757344bb0,33,35),(0x7d4c6b25f8dfa1142b74cc,33,44),(0x1398dcb3795122382dc79fa,33,50),(0x2aa2e50fe5aa8c87ace57dc,35,38),(0xb11b9f7bf976dd71672256,35,40),(0x2a784f8f4769339a41ce9dc,35,42),(0x424ffb7e11a599f40b7547,38,46),(0xb195b4cbb71178b947d11,38,51),(0x4ad4e73c9070dc86e7b20e,38,59),(0x2c6e6a3b0d1fb750591afa4,38,61),(0x3c52c81765e57d9f6008f,39,39),(0x1c5a9325a1c7f7b3df91a4,39,44),(0x34fd873f0171d1d8aafbcf,39,46),(0x5185f1e69ef6ecd8e38702,39,48),(0x87e661056847c7051e439d,39,51),(0x25828dd7ef1cc84a965876,39,52),(0x87efc3fabb0f06b13f7a47,39,59),(0x8efdf881828d839435,40,53),(0x918caf4d6d69d9f630b04d,40,56),(0x530f9015f1ad32ac35239e,41,46),(0x2f562a05dd29ac6f8c27c9,41,53),(0xa686d6c23f31cd1852eae1,41,61),(0x69909aa3f07874ca12611,42,44),(0x267da1d426acb3ba8c2b4c,42,51),(0x545c1cecc4f14771e98490,42,52),(0xf9011f63808ce95f3a2a414,57,57),(0x53cd6ebed9b3678b83729af,60,60)]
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
theorem conclusion : AffineWireTree.Solves t15848 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15848

namespace W113Vega13.C00.N15849
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15849
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15849.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1c153,0x1001210101100,[.raw 2 0x1f7775f 12 0x13702030401360133012f06]⟩,⟨2,86389,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,1814,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩,⟨2,14840,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,47356,0x1001010101112,[.raw 2 0x1f77757 17 0x137013601350232012e020c020d012f02]⟩,⟨2,46340,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013a02]⟩,⟨2,0x19aec,0x211011000011,[.raw 2 0x3d75ff5 6 0x13a02013902]⟩,⟨2,22324,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af11013b020304]⟩,⟨2,54462,0x1001011211011,[.raw 2 0x1f75d75 21 0x53605350532021e021a02190217020d0f11013b02]⟩,⟨2,56400,0x110201010001,[.raw 2 0x35fddfd 10 0x12f0201370136013206]⟩,⟨2,96043,0x110100201100,[.raw 2 0x35dff5f 24 0x13b020304012a01290128012701261421141a461901af11]⟩,⟨2,61792,0x110201010011,[.raw 2 0x35fddf5 12 0x1360133012f060137020304]⟩,⟨2,0x1e701,0x110110200110,[.raw 2 0x35d7fd7 19 0x53b0533021e021d0219021802100a0f013502]⟩,⟨2,2776,0x1021011010011,[.raw 2 0x1f75df5 21 0x531052b0220021d02190218020d0a0f013b020304]⟩,⟨2,0x23f21,0x110010000211,[.raw 2 0x35f7ff5 23 0x133020a380a36052e052c052b0220021d021804110f13]⟩,⟨2,17336,0x1010010001211,[.raw 2 0x1df7f75 8 0x13102012c020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15849.length) := [(8520,0,0),(16984,0,1),(17040,0,2),(16787,0,3),(16881,0,4),(16861,0,5),(17025,0,6),(16728,0,7),(16503,0,8),(16747,0,9),(16655,0,10),(16995,0,11),(17128,0,12),(8448,1,1),(16900,1,2),(16843,1,3),(16847,1,4),(16859,1,5),(16897,1,6),(16834,1,7),(16745,1,8),(16847,1,9),(16737,1,10),(16825,1,11),(16934,1,12),(61235,1,39),(0x15fa73,1,50),(0xaaa40,1,57),(8666,2,2),(16821,2,3),(16920,2,4),(16698,2,5),(17350,2,6),(16044,2,7),(16116,2,8),(16705,2,9),(16464,2,10),(17797,2,11),(17805,2,12),(8419,3,3),(16869,3,4),(16865,3,5),(16859,3,6),(16879,3,7),(16889,3,8),(16862,3,9),(16889,3,10),(16894,3,11),(16868,3,12),(0x2843e,3,20),(80546,3,24),(8481,4,4),(16988,4,5),(16856,4,6),(16899,4,7),(16731,4,8),(16772,4,9),(16727,4,10),(16761,4,11),(16875,4,12),(8471,5,5),(16516,5,6),(17067,5,7),(17038,5,8),(16843,5,9),(16843,5,10),(16603,5,11),(16599,5,12),(8676,6,6),(15639,6,7),(15904,6,8),(16927,6,9),(16503,6,10),(18399,6,11),(18385,6,12),(8920,7,7),(17845,7,8),(17187,7,9),(17253,7,10),(15849,7,11),(15840,7,12),(0xc0662,7,46),(0x4d6a6,7,56),(8949,8,8),(17245,8,9),(17427,8,10),(15897,8,11),(15791,8,12),(8425,9,9),(17083,9,10),(16348,9,11),(16316,9,12),(8632,10,10),(16441,10,11),(16324,10,12),(8842,11,11),(17694,11,12),(0xb3e94,11,52),(0xa1932,11,59),(8906,12,12),(0x67d2f,13,46),(0x2108e,13,52),(0x47918,13,54),(0x29b90,14,51),(93010,15,56),(73813,16,56),(8439,17,25),(0x3750d,17,36),(95139,19,51),(26994,20,39),(84215,21,50),(0x1afb6,21,51),(0x23348,22,50),(22360,24,24),(0x25bb6,24,25),(0x3b6af,24,36),(20747,24,39),(0x26b5b,24,46),(0x78eb6,24,56),(0x6075e,24,59),(0x23cc6,25,29),(0xc37a5,25,46),(0x94bdf,25,54),(0xe85d9,25,56),(0x23d769,29,36),(10364,29,39),(58971,29,44),(0x2a8c3,29,51),(0x57d2e,29,58),(13950,30,46),(0x2915b,30,56),(0x3889c,31,35),(56688,32,46),(0x29ddb,32,50),(0x32d50,33,50),(0x32d4c,33,51),(6248,34,39),(0x5537bc,35,36),(42997,35,39),(0x790c1,35,51),(0x3675d4,36,49),(0x607ec,36,54),(0x11211c,36,56),(0x5ef75,36,59),(3350,38,46),(5470,39,43),(20618,39,52),(1282,39,58),(9547,40,56),(10532,41,56),(0x23feb7,44,54),(0xe52dc,44,59),(34861,46,58),(439,49,50),(0x79bc5,50,52),(44387,50,54),(0x494f3,50,59),(0x929c9,51,59),(0x642c0,52,57),(0x73989,54,57),(0x2f62c,57,57),(0x48047,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(508,![8,2,28,0,0,-8,38,-37,-36,-12,-17,38,40]),(1025,![0,0,14,0,-3,1,40,6,0,-19,-1,-25,-25]),(0x2a25f,![1,3,-2,0,0,-2,2,3,-2,4,-1,-2,2]),(52,![14,10,12,0,33,26,-24,10,-20,-19,-40,-13,-3])]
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
theorem conclusion : AffineWireTree.Solves t15849 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15849

namespace W113Vega13.C00.N15853
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15853
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15853.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x774d001ea7f76782804,0x1000100121100,[.raw 2 0x1fdf75f 16 0x13902013a01380132012f012b02030c]⟩,⟨2,0x220022552f727117ab4,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12b02053b053905320a220420041d02180a0b0f11]⟩,⟨2,0x1c4ccc528cd8acd0b76,0x1001210100100,[.raw 2 0x1f777df 10 0x1370201360132012f06]⟩,⟨2,0x3a5935439562da760a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13902012d020904]⟩,⟨2,0x14e447fb78b2c7b11aa,0x1021011001011,[.raw 2 0x1f75f75 29 0x12b0203040a3b053a0a39053805370a33052f0a220420061d0a0b1417]⟩,⟨2,0x80b6e5c574e3dd02512,0x110010000211,[.raw 2 0x35f7ff5 23 0x133020a39052e0a2b0220021d021804110a060a030f13]⟩,⟨2,0x1082dbf68cc633370fa,0x110010001211,[.raw 2 0x35f7f75 25 0x13202053a193905370a2e0f2c232b0420061d021808112315]⟩,⟨2,0x321b97ddd16b76a6c7c,0x110010001112,[.raw 2 0x35f7f57 23 0x132021939143723350f2f012a0a240c1d061904173c13]⟩,⟨2,0x25ca00a918897cd0b3a,0x1010010001112,[.raw 2 0x1df7f57 19 0x13102013801370135022f012e020b0203020f]⟩,⟨2,0xcfc240c0e041fc9939c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13902012b020b04]⟩,⟨2,0xd0ec50614eeb653264,0x2100100111100,[.raw 2 0x37df55f 8 0x139020b04012b02]⟩,⟨2,0x3dc005fb8de00b1921c,0x1010010001211,[.raw 2 0x1df7f75 8 0x13102012c020904]⟩,⟨2,0x6c2bb6dea299420a2a2,0x110201010001,[.raw 2 0x35fddfd 10 0x12f0201370136013206]⟩,⟨2,0x27c739e11b4d42e7d6,0x1001210100110,[.raw 2 0x1f777d7 12 0x1370136013306012f020304]⟩,⟨2,0x119a8bb5f90a1bbc370,0x1021010101110,[.raw 2 0x1f77757 29 0x233b143a1e3605351e320a30052e01270a220a1d02160a093219012f02]⟩,⟨2,0x927c8709bbe5dbfa4ac,0x110110200110,[.raw 2 0x35d7fd7 29 0x233b193923381e374b3301290a241e22161e121d061806106919013502]⟩,⟨2,0x299b329558c328d0388,0x1001010101112,[.raw 2 0x1f77757 17 0x137013601350232012e020c020d012f02]⟩,⟨2,0x602f419a97590931b4,0x110101020001,[.raw 2 0x35ddffd 10 0x12f02013a0136013206]⟩,⟨2,0x18b1056305cf326cea6,0x110101020011,[.raw 2 0x35ddff5 12 0x1360133012f06013a020304]⟩,⟨2,0x3a0362f48ee3529fd0e,0x110101021001,[.raw 2 0x35ddf7d 12 0x12f020304013a0136013306]⟩,⟨2,0x288075739d34d824446,0x1001010120100,[.raw 2 0x1f777df 10 0x13a0201360132012f06]⟩,⟨2,0x14e0562333564ff892a,0x1001001210011,[.raw 2 0x1f7ddf5 20 0x1380135013406013b013801370132012f02030c]⟩,⟨2,0x7e3824a5040347e98bc,0x110110201100,[.raw 2 0x35d7f5f 20 0x13b013801370132012f02030c01380135013406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15853.length) := [(0xe5c47564db2273f014,1,39),(0x8361eecabfe305f3b64,3,38),(0x1c9cc0ffe0eea516bd6,3,40),(0x339b1d86b20f572ed0c,3,41),(0x6646d36d3944b15ba3c,11,18),(0xf94402b623b70af291e,13,50),(0xa920115839cd10c5450,13,51),(0x21aab160eec98a51e62,14,39),(0xc855f590886aae55708,16,35),(0xf6c820c8ce48028ab58,16,50),(0xec42bc27743c0540f2e,16,57),(0x746cb3a909fb4487730,17,18),(0x19fb7b5598dfe31003a0,17,36),(0x56d5d454b1ef69dbc4,17,39),(0x23af2924386cd0ccc0,17,56),(0xe10f033a25f2301a042,18,53),(0x2e5c0dbd51785b668da,18,57),(0x35ac119d77f54441b8a0,19,51),(0x15cfbd3b087ade5a5494,19,57),(0x1172444511073c16d7e2,20,56),(0x340ea0b599cb11295a86,22,51),(0xa59c7cf7789330d6612,23,46),(0x286eec33b648417f91c,24,24),(0x7ff19979bd8b248268,24,25),(0x7102232bbc0fca8838,24,30),(0x12736bdab50b08ccf47c,24,46),(0x20751e134bc112f875d8,24,54),(0x3255d8837315390c5be8,24,59),(0xd75ee550b3411d153b4,25,25),(0x116a83d4277ffc525cf2,25,43),(0x18ac67b1410b074cb752,25,53),(0x4a8ecbcf11cbcdbcbf0,25,54),(0xdc9479f2f04d884e620,25,57),(0x6df9745738c16b4b4a4,25,58),(0x7576ee63f5b544d950c,26,36),(0x172a754e9e8098266044,27,59),(0x55d8e0fc019fb2258,29,30),(0xaf3a978b822b067941c,29,31),(0x510e096c22c4ec240998,29,36),(0x280d121fb143da9f5d8,29,39),(0x3c2481c2ed3843bdbb6,29,40),(0x4efdc048f648ba10cbc,29,50),(0x30ed4e42389f4de455e2,29,56),(0x13038b62abda2d16fbc2,30,46),(0xbf062ce0fe39fdac9a0,30,59),(0x8e054d7e9a875015d52,31,43),(0x177ba261ef2481a92c8,31,46),(0x17c69e483c57fab75d92,31,54),(0x36a611500facebbb8fd8,31,59),(0x5fde0dc800c87692e8e0,32,36),(0xeaeffb928ecae5c18f6,32,50),(0xacda2f2ac608729462,32,55),(0xbec48bb0b1ae82f2e4,33,39),(0x48987f050255c2e84ac,33,50),(0x1753cf291cbb5b2a734e,33,51),(0x98ae3997eb27508ad06,35,39),(0x1b2909ebf74e93b2bc46,36,58),(0x317c2019c7f071a90e,38,46),(0x22611f4b7ac67593d10,38,56),(0x1dafd76b0aa1475a2c,39,39),(0x1191c266d5aed2b8b3c,39,46),(0x185e08f67d9f14cc915,39,50),(0x1895ed594b344dd5ed2,39,54),(0x657dfbe4277cec720b1,39,57),(0x31c823ee9f8195a2419,39,58),(0x7cecb62ea9883f14b71,40,59),(0x1bc1bfe7fe76984f5f,42,59),(0x4a66967aa445c5c9ace,43,46),(0x418b0fc9503ce154ebf1,46,47)]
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
theorem conclusion : AffineWireTree.Solves t15853 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15853

namespace W113Vega13.C00.N15856
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15856
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15856.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1b47f,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13902012d020904]⟩,⟨2,0x19b86,0x1000100121100,[.raw 2 0x1fdf75f 16 0x13902013a01380132012f012b02030c]⟩,⟨2,36631,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020139020b04]⟩,⟨2,23325,0x1001010101112,[.raw 2 0x1f77757 29 0x53c053b053905370a350a321431142e01270a22061a06122d19012f02]⟩,⟨2,75862,0x1021010101110,[.raw 2 0x1f77757 8 0x13d020904012f02]⟩,⟨2,22373,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,34370,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013902]⟩,⟨2,18542,0x120101010001,[.raw 2 0x37dddfd 8 0x12f02013d020904]⟩,⟨2,28852,0x110010000112,[.raw 2 0x35f7fd7 26 0x13302373905375f35012a0a240c1f181d16170c140c12019615]⟩,⟨2,45970,0x110010001112,[.raw 2 0x35f7f57 23 0x132021939143723350f2f012a0a240c1d061904173c13]⟩,⟨2,23810,0x110010000211,[.raw 2 0x35f7ff5 21 0x13302053b0a39052e0f2b0420021804110a030f11]⟩,⟨2,96358,0x1010010000112,[.raw 2 0x1df7fd7 19 0x13402013801370135022f012e020b0603020f]⟩,⟨2,47699,0x1010010001112,[.raw 2 0x1df7f57 19 0x13102013801370135022f012e020b0203020f]⟩,⟨2,24075,0x110201010011,[.raw 2 0x35fddf5 12 0x1360133012f060137020304]⟩,⟨2,0x18817,0x110201011011,[.raw 2 0x35fdd75 10 0x1360132012f06013702]⟩,⟨2,0x30226,0x110110200110,[.raw 2 0x35d7fd7 25 0xa3d0f380a3714330f2f0a22041e0218021402101e15013502]⟩,⟨2,7506,0x1001001211001,[.raw 2 0x1f7dd7d 25 0x135020a3d0f380a3714330f2f0a22041e0218021402101e15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15856.length) := [(12402,0,0),(23989,0,1),(23730,0,2),(23929,0,3),(24977,0,4),(23886,0,5),(23541,0,6),(23892,0,7),(23863,0,8),(23796,0,9),(23913,0,10),(23987,0,11),(23875,0,12),(11756,1,1),(24049,1,2),(24102,1,3),(23704,1,4),(24373,1,5),(24222,1,6),(24637,1,7),(24402,1,8),(24243,1,9),(24536,1,10),(23418,1,11),(23488,1,12),(45184,1,39),(0x164acc,1,51),(11913,2,2),(24133,2,3),(24031,2,4),(24255,2,5),(23873,2,6),(24336,2,7),(24279,2,8),(24327,2,9),(24347,2,10),(24205,2,11),(24037,2,12),(12061,3,3),(23936,3,4),(24148,3,5),(24162,3,6),(24119,3,7),(24120,3,8),(24152,3,9),(24094,3,10),(24116,3,11),(24164,3,12),(0x55904,3,13),(41422,3,40),(0x1a6628,3,47),(0x3bd0d,3,61),(12321,4,4),(23945,4,5),(23918,4,6),(24031,4,7),(23895,4,8),(23668,4,9),(23976,4,10),(23422,4,11),(23620,4,12),(12002,5,5),(24235,5,6),(23840,5,7),(23971,5,8),(24101,5,9),(23858,5,10),(24424,5,11),(24517,5,12),(11907,6,6),(24329,6,7),(24273,6,8),(24384,6,9),(24340,6,10),(24444,6,11),(24120,6,12),(11739,7,7),(23837,7,8),(23988,7,9),(23557,7,10),(24781,7,11),(24843,7,12),(0xb03f1,7,61),(11997,8,8),(24076,8,9),(23852,8,10),(24420,8,11),(24476,8,12),(12056,9,9),(24022,9,10),(24216,9,11),(24345,9,12),(11801,10,10),(24580,10,11),(24734,10,12),(11603,11,11),(23366,11,12),(11644,12,12),(0x1337c9,12,51),(54339,13,46),(0x4af37,13,56),(22266,14,39),(1869,16,39),(0x49a94,16,51),(1165,17,39),(0x45baa,19,51),(4762,22,39),(0x73b5d,24,61),(0xc8a7d,25,35),(0x3610f,25,57),(0x1e4cda,29,36),(30547,29,39),(0x1a8d7,29,50),(0x7dd67,29,51),(0x5fde8,29,56),(21319,29,60),(0x4de11,30,43),(30867,30,61),(0x107a45,32,36),(7761,33,39),(0xbe629,33,51),(0xb2924,34,35),(19603,34,56),(0x48410,35,36),(0x192de,35,39),(0x21e9e,35,46),(0xefdae,35,49),(0x179cfb,35,52),(0x7bf80,35,53),(0xeb2f2,35,57),(0x1cfe18,35,59),(0x1a6934,36,53),(0xe2325,36,58),(4735,38,46),(23003,38,61),(1862,39,39),(30465,39,46),(34855,39,51),(0x22741,39,57),(84215,39,61),(13487,40,46),(0x5d71c,43,47),(0x1ba44b,43,60),(31897,44,49),(80047,44,57),(0x3d03a,44,61),(0x4e1dd,46,47),(52080,46,57),(0x30559,46,58),(0x28f88,46,60),(0xe0769,46,61),(84599,47,50),(0x1a673e,47,61),(0xc8e90,49,60),(0x17b4d4,50,57),(0x21ab26,50,61),(0x111db7,51,52),(0x39882,51,57),(0x25703,56,57),(0x27242,56,58),(0x224f8e,57,57),(30517,57,59),(0x242da1,57,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(695,![4,-32,-7,0,-10,16,-2,33,16,7,27,-38,-40]),(195,![18,-9,34,0,-24,-6,40,-12,-8,-19,-17,-28,3])]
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
theorem conclusion : AffineWireTree.Solves t15856 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15856

namespace W113Vega13.C00.N15857
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15857
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15857.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,77321,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020139020b04]⟩,⟨2,8192,0x110201010011,[.raw 2 0x35fddf5 12 0x1360133012f060137020304]⟩,⟨2,86002,0x110201011011,[.raw 2 0x35fdd75 10 0x1360132012f06013702]⟩,⟨2,78389,0x110201011001,[.raw 2 0x35fdd7d 12 0x12f02030401370136013306]⟩,⟨2,55828,0x1000100111200,[.raw 2 0x1fdf57f 32 0x13902193d323c19356432642e192d192b022703261e201e1d0a1b280e01e11b]⟩,⟨2,0x32851,0x1000100121100,[.raw 2 0x1fdf75f 16 0x13902013a01380132012f012b02030c]⟩,⟨2,11534,0x110101020001,[.raw 2 0x35ddffd 10 0x12f02013a0136013206]⟩,⟨2,27713,0x1001010100112,[.raw 2 0x1f777d7 33 0xa3d0a3c0f3a0a390a3537340a33372e02271422061a06130c125f1b012f020304]⟩,⟨2,46805,0x1001010101112,[.raw 2 0x1f77757 27 0x53d053c0539053505321431142e01270a22061a06122817012f02]⟩,⟨2,68867,0x1010210101110,[.raw 2 0x1df7757 17 0x5310a2402200219041402100f0d013d02]⟩,⟨2,0x2c14e,0x110110201110,[.raw 2 0x35d7f57 23 0x5320a22041e021d021802100f0d013d0139012b022308]⟩,⟨2,22435,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x13d0139012b02230805320a22041e021d021802100f0d]⟩,⟨2,71174,0x110010000211,[.raw 2 0x35f7ff5 31 0x133020f3d053c32390a3614351e2e462b01270c211220021d12181611691b]⟩,⟨2,25108,0x1010010000211,[.raw 2 0x1df7ff5 31 0x13402193d053c053805350a320a2e01270e20021d061a041806110a032d1b]⟩,⟨2,33146,0x1010010000112,[.raw 2 0x1df7fd7 23 0x13402053d05380532052e0220021c021704120a031413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15857.length) := [(5708,0,0),(10924,0,1),(11321,0,2),(11330,0,3),(11114,0,4),(11290,0,5),(11315,0,6),(11335,0,7),(11381,0,8),(11271,0,9),(11471,0,10),(10879,0,11),(10943,0,12),(6064,1,1),(11023,1,2),(11200,1,3),(11948,1,4),(10915,1,5),(11039,1,6),(10721,1,7),(10936,1,8),(11181,1,9),(10813,1,10),(12237,1,11),(12073,1,12),(5640,2,2),(11241,2,3),(11208,2,4),(11325,2,5),(11233,2,6),(11346,2,7),(11294,2,8),(11205,2,9),(11248,2,10),(11046,2,11),(11118,2,12),(5610,3,3),(11299,3,4),(11267,3,5),(11202,3,6),(11271,3,7),(11190,3,8),(11206,3,9),(11179,3,10),(11227,3,11),(11241,3,12),(0x1f55f8,3,15),(0x77e2f,3,37),(22868,3,40),(0x12851f,3,47),(5768,4,4),(11034,4,5),(11147,4,6),(10865,4,7),(11094,4,8),(11293,4,9),(11062,4,10),(11790,4,11),(11647,4,12),(5685,5,5),(11313,5,6),(11452,5,7),(11331,5,8),(11258,5,9),(11313,5,10),(10952,5,11),(11037,5,12),(5629,6,6),(11348,6,7),(11279,6,8),(11242,6,9),(11309,6,10),(11059,6,11),(11098,6,12),(0xfa02a,6,43),(5801,7,7),(11394,7,8),(11249,7,9),(11464,7,10),(10724,7,11),(10884,7,12),(5651,8,8),(11220,8,9),(11341,8,10),(10932,8,11),(10953,8,12),(5624,9,9),(11196,9,10),(11238,9,11),(11245,9,12),(5699,10,10),(10838,10,11),(10886,10,12),(6153,11,11),(12034,11,12),(5953,12,12),(7488,13,46),(9752,14,50),(6398,16,39),(43817,16,50),(0xb55e8,16,51),(24145,17,39),(0xdd523,18,35),(0x3b911,18,57),(0x464b3,19,50),(0x24da3,19,51),(16271,20,39),(2883,22,39),(0x458d3,22,50),(51367,25,32),(0x675c9,25,57),(0x3db16,25,58),(0x179959,29,36),(19377,29,39),(0x75161,29,50),(8545,29,60),(0x3f9c0,29,61),(0x75526,31,35),(0x86272,32,34),(0xfc348,32,36),(12679,32,39),(10946,33,39),(0x3027a,33,51),(0x7a297,34,60),(0x96536,34,61),(0x13b308,35,36),(0x41554,35,46),(0x13681b,35,52),(0x1301c6,35,55),(0x50751,35,59),(0x1cbd7c,35,60),(90898,35,61),(0x293dbb,36,43),(0x9f677,36,49),(0x195133,36,58),(29858,38,46),(615,39,44),(21090,39,51),(6788,39,56),(83125,39,57),(34709,39,58),(3947,40,57),(0x4f607,43,55),(0x5a765,43,60),(73601,44,49),(0xaa549,44,52),(0xc3f07,44,57),(0x28587,46,47),(0xae659,47,61),(0x6a05e,49,60),(0x342f6,50,50),(0xa20ed,50,52),(0x237339,50,57),(0x5a316,51,54),(0x7dfcd,51,57),(0x387f4,52,60),(0x67612,53,61),(0x5e95d,54,60),(0xa1bf8,55,57),(0x532eb,56,56),(0x296575,57,57),(0xa1963,57,58),(0x63950,57,60),(0x21bfee,57,61),(0xb16b2,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(777,![13,-39,7,0,-23,12,7,21,12,0,16,-40,-31]),(60944,![2,0,3,0,-2,-1,4,-3,-1,-1,-2,0,1])]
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
theorem conclusion : AffineWireTree.Solves t15857 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15857

namespace W113Vega13.C00.N15858
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15858
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15858.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x29f0e3f3b2febc6b2,0x1000100121100,[.raw 2 0x1fdf75f 16 0x13902013a01380132012f012b02030c]⟩,⟨2,0xf2b341242acb2af1a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13902012d020904]⟩,⟨2,0x32625f2c2b58b37dbc,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13902012b020b04]⟩,⟨2,0x7406cfeade081c978,0x111211000011,[.raw 2 0x3575ff5 12 0x13c013b012b020708013902]⟩,⟨2,0x42202fa80cf8698f4,0x1001010101112,[.raw 2 0x1f77757 29 0xa3b05390a370f350f3214310f2e01270a22061a021904122d19012f02]⟩,⟨2,0x70b9ee29312b150c4,0x110201010001,[.raw 2 0x35fddfd 10 0x12f0201370136013206]⟩,⟨2,0x1799b15128abf51eaa,0x110201011001,[.raw 2 0x35fdd7d 10 0x12f0203040137020104]⟩,⟨2,0x25913e3664d47f45ea,0x1021011010011,[.raw 2 0x1f75df5 19 0x531052b0220021d02190218020d0a0f013c02]⟩,⟨2,0x93c9a8a38b7881e86,0x110101000211,[.raw 2 0x35ddff5 14 0x13c013b0134020608013a020304]⟩,⟨2,0x1b2edbccad1e4d1e54,0x1001010120100,[.raw 2 0x1f777df 10 0x13a0201360132012f06]⟩,⟨2,0x9f17691f78b10b0c2,0x110110000112,[.raw 2 0x35d7fd7 35 0x4b3964374b34048d334b2e022a032802ac245a1f01961d50181e123c1005a31b013502]⟩,⟨2,0x159e10251a8290562a,0x110110200110,[.raw 2 0x35d7fd7 29 0xa3c053a0a380f33052f052b0a24021e02190218021402101419013502]⟩,⟨2,0x1f0ad3f0d07a94e38,0x1001010111200,[.raw 2 0x1f7757f 14 0x13a020304013c013b0134020608]⟩,⟨2,0xb448b855e6a68d638,0x120100101100,[.raw 2 0x37df75f 19 0x13c020531052b0220021d02190218020d0a0f]⟩,⟨2,0x4c4477d6a9f904dda,0x110100200110,[.raw 2 0x35dffd7 12 0x13c01380134060135020704]⟩,⟨2,0x63393dca56e71481a,0x110010000211,[.raw 2 0x35f7ff5 21 0x13302053b0a39052e0f2b0420021804110a030f11]⟩,⟨2,0x8ce1ba18d3dc7cb7c,0x110010000112,[.raw 2 0x35f7fd7 34 0x133020a3c01af390537053601fa35052e0f2b032a221f441d44171e14241203ae1b]⟩,⟨2,0x724ea3fda48d97e7a,0x110010001112,[.raw 2 0x35f7f57 23 0x132021939143723350f2f012a0a240c1d061904173c13]⟩,⟨2,0x2c6cf18a5dca5f31c8,0x110100201100,[.raw 2 0x35dff5f 22 0x13c02012a01290128012701261421141a461901af11]⟩,⟨2,0x1675c9866690bb3dc,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13402012c0209020306]⟩,⟨2,0x7e55509aa42350fce,0x1010010000112,[.raw 2 0x1df7fd7 32 0x13402463c7d3b19385f354b321e2e142c032801270e200a181417041201b41b]⟩,⟨2,0x1c1cc891a97092bb8c,0x1010010001211,[.raw 2 0x1df7f75 8 0x13102012c020904]⟩,⟨2,0x9167ae64e43d7f9da,0x120010000111,[.raw 2 0x37f7fd5 16 0x13302013c013a0136012f012b02030c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15858.length) := [(0xa09c0b7076fc2ea0a,1,39),(0x23dba1b22e94be8456,3,40),(0x2956c807bafd50de0,12,13),(0x15d5a9e99887280778,13,18),(0x1b1ca7a1143724e98,13,39),(0xb396839179d4a1ae84,13,49),(0xe5b2b1ce17923284e,13,52),(0xaeac89132e610601da,13,59),(0x7b9e3922f3e5de651c,14,51),(0x840eedb1acc11935c,14,53),(0xb4c33e8f57f093d6c,16,50),(0x6d77baf3e932cb23fc,16,57),(0x5a67800619c150410,17,39),(0x28862f69d370b1f360,18,51),(0xe2d41b30a0bdfa760,18,52),(0x2513292ce5b94fb4d8,18,53),(0x56bf3b6328d661ca34,18,57),(0x492a0e4accd0dc3ffc,19,51),(0x2313f144d69c652914,19,57),(0xe2d41b30a0bdfa760,19,59),(0xc6667c5c3517d75a8,20,24),(0x4e976ed81ebf5093c,20,50),(0x25d7ba94612fcdc35a,20,51),(0x2656c679a0152e02c6,22,50),(0x4dd1e11c9ccb8c09f8,22,51),(0x79235b60205c8a429a,23,43),(0x3805ed1ef30f11af34,24,24),(0x3a44248941bb791610,24,25),(0x2f64543962e2ce38ec,24,43),(0x140612e45463631078,24,60),(0x4d3ebb333ea5172434,25,43),(0x905e23641a1dd488c2,25,53),(0x23b8933f436c3f7862,25,55),(0x304963d9bccae145e0,25,59),(0x3650c7df57cd306562,27,43),(0x24e7f5b48e5860bc4,29,29),(0x3810f85b6ac972c3d0,29,36),(0x71692195dee1b43bc,29,39),(0x51ad30494f3bf8e8e,29,40),(0x13c9303f076d9dbf78,29,56),(0x61c64f70253c2a68ba,29,60),(0x923e4ed994a4da8496,30,43),(0x83f55807bcfcadc3f6,30,46),(0x2b1d46a1dc5f80a41e,30,57),(0x5dee21486175cdd264,30,60),(0x2220f7f0497a0a688a,31,43),(0x61cc088cc0252ca544,31,57),(0xb7ce834a159fcf6d82,31,60),(0xdd3292afc1646cf91c,32,36),(0x26bc348fec660c8a6,32,55),(0x2761cf711f4385d078,32,59),(0x4d843c8dea798fb9c,33,39),(0x1fe480f6a0f40f5abc,33,59),(0x13a35a3e103478315e,35,39),(0x161a4be303c72cc6e16,36,46),(0x19b1c0e71f4b90afa,38,57),(0xc00dd4f0c7676c4e,39,39),(0x1a2f089e0e0b28466,39,49),(0xcd6bcc04b0b0f1a4d,39,50),(0x1087c0c68ace0889a,39,54),(0x349247ca515e6ee46,39,57),(0x129ced2389b0281c08,39,58),(0x4a21fef6b2d372e1,40,43),(0xca0929bfbe596af7,40,58),(0xf31003b8baac66847,40,60),(0x253f6a56c4e1f7c03,42,57),(0x4cc38cd1cecdf3b726,43,46),(0x33a9253b4a221277ea,46,47),(0xa97dd36717e6446f4b,54,59)]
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
theorem conclusion : AffineWireTree.Solves t15858 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15858

namespace W113Vega13.C00.N15859
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15859
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15859.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xcc661dc9c28def4a380,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013902]⟩,⟨2,0x6d54d8d631ee3eb606f0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13902012b020b04]⟩,⟨2,0x1cb59c75c1badd2cd5f6,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13902012d020904]⟩,⟨2,0x66075fef6e5127e2ef2,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020139020b04]⟩,⟨2,0x1285a60311f7657209f2,0x111211000011,[.raw 2 0x3575ff5 21 0x13a013801370132012f012b020902070211013902]⟩,⟨2,0xaf133008dbd97cb6f58,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020139020904]⟩,⟨2,0x326222494d59b0db8efc,0x110201010011,[.raw 2 0x35fddf5 23 0x53a0a390533052f021e041d0219020d0f110137020304]⟩,⟨2,0x4f4e31f918ece28ee76,0x110201011011,[.raw 2 0x35fdd75 8 0x13a020404013702]⟩,⟨2,0x1531d3d47eb3939a41f6,0x1001010101112,[.raw 2 0x1f77757 19 0x1370136013501320131012e020b020f012f02]⟩,⟨2,0x258e833baf4104dfb080,0x110110000112,[.raw 2 0x35d7fd7 25 0x4b3a4b39193701e133022a03291e1f1e1d321801e113013502]⟩,⟨2,0x527d190c573c86625a2,0x1001010110102,[.raw 2 0x1f775df 25 0xa370a350a3305300a2f052c0a23041a0418020d1415013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15859.length) := [(0x104225e356f534d562aa,3,40),(0x1560e235ec8507b1ba64,3,41),(0x81cb78b286ac5e341a2,3,42),(0x3fa8a0547e0a0cc9f0c4,11,13),(0x222789ce6213704e0494,11,29),(0x655accd5008e0548a80,13,13),(0x895e62d483405bcd2bc8,13,35),(0x4633878849230223c920,13,51),(0x4aa9e8362199e0741748,13,53),(0x55c14eb891c255572e8,13,56),(0x35f90ff97b2f08d86388,14,35),(0x94d3e906b6138caaea4,14,39),(0x76caf052f8d468175f6,14,51),(0xe5f61ca823ccb43034,14,53),(0x5322064daef576246b8c,15,35),(0x493568c759934745ef4c,16,57),(0x309bd89e7a21f5cbd00,17,39),(0x177ca9c65e08868f366c,17,51),(0x97238d64814132a1d14a,17,53),(0x2da963db86235c098924,17,56),(0x28579b7fefb1eb88e26c,17,57),(0x375b9c49ae64e451c9d8,18,35),(0xd3c6e4fee063caf2d7e8,18,51),(0x2a4b4af6fe3d34672f6,18,53),(0xcc0448ac5f3e745957e,18,57),(0x96697d2a260e42ab00e,19,57),(0xf37250d18713e2755e26,21,51),(0x15fe0fa3c32662142eaa,22,58),(0x9df48a3325971ea809a0,23,43),(0x9bd3e2259c935a753120,24,24),(0x24c2c7d7e3e3b3be7344,24,30),(0xd276a027457a9789b94,24,32),(0x9b97bca5b940dbcc839e,24,47),(0x7f81f25d4d0af4b23c,25,26),(0x2f73d0078d56fd9b404,25,28),(0x55079672cdfb17cbc974,25,29),(0x2203e6474c974b814304,25,32),(0x14f18db5915b5d9a0f54,25,34),(0x1294cabc0829edd1162b4,25,35),(0x20fcfbd5f74584c2ba4,25,40),(0x43c715e2b92831215fe6,25,49),(0x623f109d444cc2418ffa,25,53),(0x13796dddb2fac68a10c08,26,35),(0x146aee18c9709e9dab134,26,58),(0x13f92944674ffea2f8d4,28,51),(0x228864eff3a2e2069d0,29,39),(0x642100d7a1be68a5ea0,29,40),(0x92471337787e6305da92,29,44),(0x69d7272ef671480398b8,29,55),(0xd4a002bc9191fdb81c08,29,58),(0xa3a6bb9046a4f79431c,30,32),(0x1ce2f2db80575e3858c,30,43),(0x51ff480c96be830b1ce6,30,46),(0x6ca71fb75db2d6f4066,30,52),(0x3537d0787d1d6c716684,31,35),(0x38121a32c24c2ff9a0b8,32,36),(0x5fab4f492e0da0b1f54,32,39),(0x4ef19e6df9dd87fd3b4,32,40),(0x13ba2cf0fb8b4b588c5bc,32,55),(0x1cc4952ac084ae43d5dae,32,58),(0x67dbf25ae3ae20323af0,33,35),(0x91043d8815056b07339e,33,51),(0x422dce4f927e29140ab0,33,58),(0x2b281a2beb9542da5f78,35,38),(0xccaae0cb7b3b6558f58,35,40),(0xee0da6a3167b23a690a,38,58),(0x5acff8f128610dcd8b,39,39),(0x8cf91c3b901cc5d995e,39,46),(0x70723573e9868fbeef7,39,49),(0xa175130464ecc1fa424,39,52),(0xf17e9efa9ff216bb230,39,53),(0x185088b66e5e0f70610,40,49),(0x4fdc61d020576359ea,40,50),(0xbaec2f0f06cb1dc3d5a,40,57),(0x5f9bb5c4e87b91341a,42,50),(0x52f2cbe5c1cd40d1321c,44,49),(0x17c5dc8ca5a97238d351e,44,57),(0x11765c795a6689d775795,46,55),(0x1a82c59f711ddeb78783,50,53),(0x648340b83df77ebed0db,53,53),(0x3081153400a441e2a613,56,56)]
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
theorem conclusion : AffineWireTree.Solves t15859 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15859

namespace W113Vega13.C00.N15861
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15861
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15861.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x724e1,0x11012000011,[.raw 2 0x3d77ff5 10 0x13a02012c020c020306]⟩,⟨2,53740,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,7934,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩,⟨2,0x1aba8,0x110201010011,[.raw 2 0x35fddf5 10 0x12f0201040137020304]⟩,⟨2,74970,0x1010010000112,[.raw 2 0x1df7fd7 23 0x13402053a05380532052f052e0220021806120a030f13]⟩,⟨2,0x2a1e6,0x1010010000211,[.raw 2 0x1df7ff5 27 0x134020a3a05380a32052e052c0420021d0418021208110a031917]⟩,⟨2,0x1ba0d,0x110110200110,[.raw 2 0x35d7fd7 37 0x1a03a01d7387d37233402c533142e032901b424018c225e20241808146c1003f91b013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15861.length) := [(11405,0,0),(22444,0,1),(22571,0,2),(22777,0,3),(22400,0,4),(22634,0,5),(22834,0,6),(22829,0,7),(23061,0,8),(22660,0,9),(22727,0,10),(22831,0,11),(22846,0,12),(11446,1,1),(23327,1,2),(22750,1,3),(23208,1,4),(23150,1,5),(22284,1,6),(22781,1,7),(22107,1,8),(22808,1,9),(22383,1,10),(22771,1,11),(22638,1,12),(36703,1,38),(11255,2,2),(22683,2,3),(22913,2,4),(22477,2,5),(22921,2,6),(22560,2,7),(22780,2,8),(22903,2,9),(23046,2,10),(22581,2,11),(22621,2,12),(11356,3,3),(22727,3,4),(22686,3,5),(22714,3,6),(22733,3,7),(22677,3,8),(22725,3,9),(22729,3,10),(22714,3,11),(22743,3,12),(0xef407,3,30),(2238,3,32),(0xb3a82,3,34),(0x2e894,3,46),(0x3620f4,3,52),(0x1e6c77,3,58),(11628,4,4),(22781,4,5),(22598,4,6),(22629,4,7),(22508,4,8),(22970,4,9),(22705,4,10),(22673,4,11),(22610,4,12),(9077,4,39),(11254,5,5),(22982,5,6),(22542,5,7),(22867,5,8),(22784,5,9),(23090,5,10),(22552,5,11),(22608,5,12),(11295,6,6),(22769,6,7),(22604,6,8),(22516,6,9),(22546,6,10),(22734,6,11),(22704,6,12),(0x32fd1,6,52),(11391,7,7),(22815,7,8),(22811,7,9),(22746,7,10),(22791,7,11),(22853,7,12),(0x499ae,7,52),(11354,8,8),(22479,8,9),(22466,8,10),(22781,8,11),(22767,8,12),(11450,9,9),(22493,9,10),(22861,9,11),(22822,9,12),(11272,10,10),(22670,10,11),(22623,10,12),(0x1a4f8,10,50),(11411,11,11),(22856,11,12),(0x2eb31,11,29),(0x37d886,11,52),(0x1c1020,11,54),(11453,12,12),(0x19b2a,13,29),(0x25c45,13,34),(0x55ccc,13,46),(0x34b49,13,51),(0x56da4,13,53),(79389,13,56),(0x7801d,13,58),(56546,16,53),(0x441fa,16,58),(0x230b7,17,35),(0x1172ad,17,54),(48649,17,56),(75475,24,24),(2783,24,39),(0xc2199,24,51),(33043,24,55),(0xb913a,24,58),(0x478dc,25,29),(0x1b46e5,25,34),(0x1a2d3,25,48),(0xe018b,25,49),(0x28f70,25,52),(0xcf9fc,25,58),(0x5d86d,29,35),(0x3d832a,29,36),(1070,29,39),(0xd15c8,29,44),(0x1d1541,29,50),(0x99f89,29,51),(7153,29,56),(0x2d534,32,36),(8450,32,39),(69469,32,44),(9761,32,50),(0x6a9afc,34,36),(53068,34,39),(0x70288,34,44),(0x2b0347,34,50),(0x50dd0b,35,36),(0x253edd,35,44),(0x49fec,35,47),(0x3fa8bc,35,50),(0x1a6ac,36,38),(80667,36,39),(0x46652,36,47),(0x578fd8,36,49),(0x1efff6,36,52),(0x1852fd,36,53),(0x161c51,36,58),(54480,38,50),(18111,38,51),(6738,38,56),(0x216e7,39,51),(22095,39,52),(38717,39,56),(18806,39,58),(0x22e607,44,52),(0x134b27,49,49),(0x8c6e3,49,50),(0x231164,49,51),(0x38b94,50,50),(0x229fa,50,52),(0x578af,50,58),(70693,53,54),(0x109f5a,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1ff89,![1,1,3,0,-1,-1,2,-4,-1,0,-1,2,2]),(22234,![2,1,-1,0,1,-3,-2,2,0,4,-4,4,4]),(524,![21,6,-15,0,13,-33,-19,25,-1,40,-36,39,38]),(296,![24,-40,-18,0,-36,-7,11,6,25,-16,0,4,9]),(633,![5,-40,35,0,5,34,-28,10,-28,-14,-33,7,-1])]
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
theorem conclusion : AffineWireTree.Solves t15861 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15861

namespace W113Vega13.C00.N15866
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15866
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15866.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1b540,0x1001010101112,[.raw 2 0x1f77757 27 0xa3b05360f350a323c31462e02270e1a0618141204107817012f02]⟩,⟨2,0x18858,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013a02]⟩,⟨2,74580,0x211011000011,[.raw 2 0x3d75ff5 6 0x13902013a02]⟩,⟨2,0x4ded4,0x110201010001,[.raw 2 0x35fddfd 10 0x12f0201370136013206]⟩,⟨2,28985,0x1001010100112,[.raw 2 0x1f777d7 32 0x4b3b4b3a4b3701963401e12e022a0327141a1e191e161e1203a917012f020304]⟩,⟨2,30575,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,1541,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩,⟨2,31818,0x112001010011,[.raw 2 0x35fddf5 8 0x13d020137020304]⟩,⟨2,0x1e543,0x1001021010001,[.raw 2 0x1f7ddfd 17 0x13e0205320a22041e021d021802100f0d]⟩,⟨2,82060,0x110110000112,[.raw 2 0x35d7fd7 27 0x53705341433052f052e0a24041f061d0418021204101e17013502]⟩,⟨2,94650,0x110010000112,[.raw 2 0x35f7fd7 21 0x1330205370f350a240221021d0217021402121411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15866.length) := [(5473,0,0),(10973,0,1),(10778,0,2),(10998,0,3),(10632,0,4),(11138,0,5),(10768,0,6),(11028,0,7),(11288,0,8),(10908,0,9),(11345,0,10),(11234,0,11),(11026,0,12),(5304,1,1),(11551,1,2),(10959,1,3),(11119,1,4),(11233,1,5),(10331,1,6),(11367,1,7),(11319,1,8),(10491,1,9),(10880,1,10),(10381,1,11),(10443,1,12),(0x396fe,1,39),(0x4fa03,1,52),(5549,2,2),(11006,2,3),(11356,2,4),(10367,2,5),(12386,2,6),(10836,2,7),(10115,2,8),(11834,2,9),(10307,2,10),(10956,2,11),(11104,2,12),(5497,3,3),(11016,3,4),(10990,3,5),(10948,3,6),(10992,3,7),(10996,3,8),(10966,3,9),(10977,3,10),(10952,3,11),(11000,3,12),(0xc1a5c,3,25),(0x603cf5,3,35),(0x5aae3,3,46),(0x3dbeb,3,53),(0x274c72,3,61),(5366,4,4),(10984,4,5),(11174,4,6),(11128,4,7),(11084,4,8),(10882,4,9),(11017,4,10),(10958,4,11),(10698,4,12),(5365,5,5),(11440,5,6),(10911,5,7),(10689,5,8),(11742,5,9),(10953,5,10),(11252,5,11),(11361,5,12),(5179,6,6),(11062,6,7),(11388,6,8),(9404,6,9),(11015,6,10),(10226,6,11),(10158,6,12),(5239,7,7),(10821,7,8),(10958,7,9),(10885,7,10),(11564,7,11),(11598,7,12),(5315,8,8),(11868,8,9),(10909,8,10),(11382,8,11),(11519,8,12),(4706,9,9),(11227,9,10),(10826,9,11),(10750,9,12),(5621,10,10),(11181,10,11),(11271,10,12),(5160,11,11),(10418,11,12),(5250,12,12),(74435,13,46),(91579,13,53),(0x23940,15,59),(0x19a94d,16,53),(60684,20,39),(67318,20,50),(0xe942e,20,51),(0x45e2b,20,62),(0x18f9dc,24,36),(14906,24,39),(73219,24,52),(0x35206,24,62),(16965,25,52),(0xb2535,29,35),(0x170800,29,36),(6543,29,39),(0x6cbee,29,50),(26590,29,57),(0x4c524,32,36),(0x6ff5a,32,46),(0x61d9f,32,50),(0xb13f3,32,59),(0x7889d,34,50),(0x14adc8,34,51),(0x104d62,34,52),(0x103c64,34,62),(0x3111b1,35,46),(0x182225,35,55),(0x9401e,35,59),(62726,35,62),(0x554e2,36,48),(0x3170e2,36,51),(0x2c1422,36,52),(0x4b029,36,55),(0x16d144,36,58),(0x358881,36,61),(117,39,39),(9065,39,46),(0x29b38,39,51),(13836,39,52),(10977,39,60),(30117,39,62),(0xec72e,43,47),(0x93dee,43,61),(0xbb2b4,46,49),(0x2cce3,46,50),(65517,46,60),(0x2e66b1,46,61),(0x2a147d,46,62),(60209,47,47),(0xa5e73,47,53),(0x275e3f,47,57),(0x711d2,47,59),(0x62689,49,60),(0x23636d,49,62),(0x18c904,50,51),(0x2412a,50,52),(0x1fcab0,51,52),(88172,51,55),(0x2191b7,51,58),(0xa4849,52,56),(0x2a2c8,52,59),(0x34a84,53,62),(0x165152,55,56),(0x8ab84,58,59),(0x25ab8f,59,61),(0x11744d,59,62),(0x1779c9,61,62),(0xb1776,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(628,![17,-8,-40,0,-13,10,-31,3,17,11,22,14,15]),(2741,![8,-30,-10,0,-11,3,40,-12,-10,-23,39,-3,-5]),(360,![3,-16,-10,0,-8,-5,6,40,0,34,2,-36,-31]),(1096,![6,20,-28,0,6,-20,37,-10,-24,40,-9,17,20])]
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
theorem conclusion : AffineWireTree.Solves t15866 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15866

namespace W113Vega13.C00.N15868
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15868
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15868.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x1339fe7deb165cbe99ef0e0,0x110010000112,[.raw 2 0x35f7fd7 21 0x1330205370f350a240221021d0217021402121411]⟩,⟨2,0x5458a25cf2a3068a620598,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013a02]⟩,⟨2,0x520a03f782d8ee7a6ac9c1c,0x211011000011,[.raw 2 0x3d75ff5 6 0x13902013a02]⟩,⟨2,0x17fe17d087dd737ed87f6a6,0x1001021011011,[.raw 2 0x1f7dd75 12 0x13c02013f0137012f022308]⟩,⟨2,0x85b5d028ffd2487975110b0,0x110201010001,[.raw 2 0x35fddfd 27 0x12f02233f053b193728361e31232e01270a180213081202105517]⟩,⟨2,0xe71e6d32923e9fc2c00a2a,0x110201011001,[.raw 2 0x35fdd7d 32 0x13f0135012f06233f053b2338503728364134232e01270a180a130210018c17]⟩,⟨2,0x5de98b00689d6cb596cb0c,0x110101010002,[.raw 2 0x35dddff 27 0x12f020a3b05360f350a323c31462e02270e1a0618141204107817]⟩,⟨2,0x45f019aeb12214531cc56f2,0x1010010000211,[.raw 2 0x1df7ff5 23 0x134020a3f05390a35052e052c0220021d021804110f13]⟩,⟨2,0x63558df477556a1f66c4f84,0x1010010000121,[.raw 2 0x1df7fdd 10 0x13402013f0138013506]⟩,⟨2,0x16b6485086eda523541cd9e,0x112001010011,[.raw 2 0x35fddf5 10 0x13d02013f0137013506]⟩,⟨2,0x743c083cb8c269a9ed9094a,0x1201001010011,[.raw 2 0x1f7ddf5 14 0x13b02023f01370135012f02230a]⟩,⟨2,0x4c7341cb868d02b040d7892,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0x25a82d0288393a3e2e41b8a,0x1001010101112,[.raw 2 0x1f77757 27 0xa3b05360f350a323c31462e02270e1a0618141204107817012f02]⟩,⟨2,0x527585938c8c4ad8e1a2d9c,0x1001010100112,[.raw 2 0x1f777d7 34 0x4b3b4b3a4b3701963401e12e022a0327141a1e191e161e1203a917013f0135012f06]⟩,⟨2,0x11404c61dca7a9b06d303cc,0x110110001120,[.raw 2 0x35d7f5f 10 0x13f0201380135013406]⟩,⟨2,0x2d1a5d4f3f2d0cc02fe86,0x210110001110,[.raw 2 0x3dd7f57 19 0x13f02013b013a013901370135012f0223020f]⟩,⟨2,0x77db6536cad2386c8c64dbc,0x110110002110,[.raw 2 0x35d7fd7 6 0x13f02013502]⟩,⟨2,0x4444938fdf75e3e16ac8a6,0x110112000110,[.raw 2 0x35d7fd7 10 0x13f012c012b06013502]⟩,⟨2,0x2dde1ba27c7421238816a8,0x110110001210,[.raw 2 0x35d7f77 10 0x13f0201350130012c06]⟩,⟨2,0x4e59db0cd25621c69c0fb8,0x100102111100,[.raw 2 0x37df55f 10 0x13f0135012c06012b02]⟩,⟨2,0x3cda536a8d570716e9b5cf0,0x1001011210001,[.raw 2 0x1f75dfd 12 0x13c0137012f022308013e02]⟩,⟨2,0x4a24db734002cd0b560b52,0x1011010200011,[.raw 2 0x1d77ff5 12 0x12b022204013f0135012c06]⟩,⟨2,0x16b4c302e118a455f85410,0x110100201110,[.raw 2 0x35dff57 12 0x13e02013c0137012f022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15868.length) := [(0xdcd07b1e71996b6244c602,3,38),(0x5161aca14142292c5f696b6,3,40),(0x5113a4e7c10bae09c5fd3e6,13,46),(0x586a9c0ae924a54b3f33db8,14,52),(0x46dd7b7df0799e0304776f0,16,50),(0x69a2234def590b2e8b23458,16,51),(0x20218b784056f44545447d6,17,52),(0x637b5e0bfeed04c65c7bff0,17,54),(0xf16776b8635c1c20a195530,17,59),(0x133f5d49773aba10da581830,18,52),(0xbf4f2e80140b52b0337c03e,20,51),(0xa045544aa81b8aa8a13af62,20,59),(0x4a7452786005702cd8d7564,22,51),(0x2f6be5b7caca40e7e47f438,22,63),(0x1e6a0d656385a08c97fe6c0,24,25),(0x14d32cadfbd9b25c6015df4,24,30),(0x53bc3fae1d0630c84092c5c,24,36),(0x16982074db2a25bb4fc0a20,24,39),(0x123637414dc599185a93b4,25,28),(0xc38ee4c9e3dcd1ca447de4,25,32),(0x47db5890b9486bf51391c4,25,38),(0x143406a28d42be7932c08c1e,25,46),(0x12cedfef89e412906dfe04,25,47),(0x1f69c6992f93c8064ee675c6,25,48),(0xcaf8442acf95ff62b5ef42a,25,50),(0x1b2b2a84b0d3a58d4b38e40e,25,53),(0x3ef67a4182b5f5a96e0d4ee,26,50),(0xf0f8277842ad452e3dc968,29,40),(0xfba229894cbd774865c76c,29,44),(0x6d4b78ab9d55d873c4fa06,29,47),(0x5376ba3a1cbc92fd03caf78,29,55),(0x20bfb7750b07b8bd06587c8,29,56),(0x13f37467e196b9c74748bb46,29,59),(0x120a63bc5f8693260a25fea,30,53),(0x3bdedcbdedcb169c5c708a0,31,32),(0xa341151be1c98884905a3da,31,52),(0x32af4bfe3d60ca873098408,31,60),(0x1c1c588e7253f39bf47e1f6c,31,61),(0x115e730a8f75e6781e3df78,32,39),(0xa5ef014436a4f7d2a6b4dc6,32,44),(0xddae199504fd5a0e7d4e246,32,46),(0x8467131dfa8df939838d9cc,32,57),(0x1796facd66a88fd0d664700,35,42),(0x130302c9fb2d51b8a5990f6,36,38),(0x2a80df5a3867e5d93112267,38,46),(0xad6a647fd782dfd17a820,38,49),(0x25df788c6f8957de0cd1bce,38,53),(0x9c259dd5c26d9b0c4ead74,38,54),(0x115fc1c9df6f954fbd98c0e,38,60),(0x11035b3aeff57ff935d3f7,39,39),(0x1c711114455924b522fcc68,39,46),(0x14d685d42291f9b866f8fd1,39,52),(0x1b1eedbf31b97fd88bb84ba,39,54),(0x2391c2bbea852c1bd9a70bb,39,61),(0x91f686a2f5954b28413547,39,62),(0x19212a4dba96792d870ac0e,39,63),(0x3f0c36d4accd359bf2e7ba,40,46),(0x2ac507abda93f7e0eb23ea3,40,47),(0x24386dfdd3f915adbcad82b,40,53),(0x7942d5665ad28b30265693,41,46),(0x8f3924b27fe8e9e2f77257,42,52),(0x1063006a495018a2a22081cf,43,46),(0xc6f8fb47a64d550ba01aef3,49,50),(0x1366fc797cb4209ad4d89ee6,54,55),(0x3af9de6f148045721a6fcbea,58,58),(0x237b3c2661e2ee79b473142,58,59),(0x2ebbeb7b7fd71f2f010f0aee,59,59),(0x5e71bfb73ea28a1d1925a01,59,62),(0x87a57bc5e6af5dafe4a88d0,60,60)]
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
theorem conclusion : AffineWireTree.Solves t15868 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15868

namespace W113Vega13.C00.N15869
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15869
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15869.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x6626da9a3466286a12,0x211011000011,[.raw 2 0x3d75ff5 6 0x13902013a02]⟩,⟨2,0x2a819e37363170bfc26,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013a02]⟩,⟨2,0x36e2ab290815e77539e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x4c48177b726071bb042,0x110201010001,[.raw 2 0x35fddfd 10 0x12f0201370136013206]⟩,⟨2,0x2443f20e96e9dd6678,0x110201011001,[.raw 2 0x35fdd7d 17 0x12f02030401380237013601340132020b]⟩,⟨2,0x80b53c96f2f7ccb3630,0x112001010011,[.raw 2 0x35fddf5 8 0x13d020137020304]⟩,⟨2,0x341bbc0cadf21b6b674,0x110201011011,[.raw 2 0x35fdd75 10 0x1360132012f06013702]⟩,⟨2,0x3f53d1d89627951672,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x5a6e00448caadbb8482,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13a02013902]⟩,⟨2,0x5db750f19e2fd33d36c,0x1001010101112,[.raw 2 0x1f77757 27 0xa3b05360f350a323c31462e02270e1a0618141204107817012f02]⟩,⟨2,0xa49d2d19edc6bd085d4,0x110110201110,[.raw 2 0x35d7f57 17 0x5320a22041e021d021802100f0d013f02]⟩,⟨2,0x37fd247ae687d98606c,0x1001011210001,[.raw 2 0x1f75dfd 8 0x13f020704013e02]⟩,⟨2,0x84e8aec4818eebc63cc,0x110010000112,[.raw 2 0x35f7fd7 21 0x1330205370f350a240221021d0217021402121411]⟩,⟨2,0x412a2da71515c7403b2,0x1010010000112,[.raw 2 0x1df7fd7 23 0x13402053905380a2f0a2e052c021c0218061228031913]⟩,⟨2,0x132097378a33a9afce4,0x1001011011012,[.raw 2 0x1f75d77 14 0x13c02013f013e01370132012f0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15869.length) := [(0x524ee0f758569b7f954,3,38),(0x913e888ad6822c940b2,3,40),(0x8cbeca4b273f19aaaa6,16,62),(0x8e09611a28c73f1838e,20,51),(0x12e6c52fde545ba34a4,24,36),(0xd6be49f2a8e3077f66,24,39),(0xf05a1f0dcca000d3ba,24,46),(0xcba5d4a368d4827ae8c,24,59),(0xb7a3fe7b18c2cb6e862,24,63),(0x37c4c1d1007b7f745d8,25,32),(0x725144158155b0f9908,25,49),(0x82b68678eb92d16155c,25,52),(0x26f975126025ca4bd014,25,53),(0x1b1fe7922c4dda7d38d2,25,55),(0x206a056965973a41f926,26,51),(0x3bf58b8af0c2cc101e0,28,35),(0xf46eb5914961bcba8e4,29,35),(0x240d92efa4bf5a9b437c,29,36),(0x1858109b6dc7bab9c0,29,39),(0x2765bceecacb915d4bec,29,57),(0x456be474bb5d2734dba,29,59),(0xf76eae25922e1e1ce8,30,50),(0x1760ff44865729537e84,31,35),(0x5662bced6729a9fc420,31,52),(0x15adc9ebf0bf905246a,32,39),(0x76d82912525d2b33ba2,32,44),(0x110166c197e748a2a04c,32,46),(0x12a956da8492c6996dec,32,50),(0xa7eb7d8398bd8b100ec,32,59),(0x1f5288b477b413c97fa,32,60),(0x883449ebcca0203342,33,39),(0x2a5eefd5473542c7b2a,35,46),(0x6d616440d589bc73d9a,35,47),(0x221afeb188454d68d28,36,38),(0xa4e3654490d83a535e,36,40),(0x47454ba6cc58bfde17f6,36,48),(0x8872ae3d6ae287481e9c,36,61),(0x7b5e7efceb89a48b190,36,62),(0x172e61041a83944cbe4,38,46),(0x1dc3dd2f944879722b,39,39),(0x186bf07548f54f5ffc9,39,46),(0x166e87198e0a45ccd05,39,50),(0x1fb2c0f1e57455b23d9,39,51),(0x480831e1a3b028a4d7d,39,52),(0x226b83eaf3d28d30881,39,54),(0x1645b699d6323d334e,39,60),(0x415c7b95ab10878af4c,39,61),(0x1e1a7b9e16d2cc29cef,40,49),(0x8658dd8e34b4c053c1,40,53),(0xcbe2d28e075d29c5ec,40,62),(0x1f6ea12eadeab78d6c99,44,49),(0x16c51ad80ed5333fc821,44,61),(0x35acedb6f3181b341c11,45,52),(0x25c916eafbf1ff74b67e,46,60),(0x3dcd1e25b343fcb3d0b1,47,47),(0x1e429171b1c5d642f584,47,53),(0x18af0b534a77b1d2e7b,48,60),(0x19da600cf89a9f30751c,49,50),(0x1753f719cc05b1f39bcb,49,58),(0xbf53c60b3b00b3877b6,49,59),(0x2442057d00607f631834,49,60),(0x473e463bbec2c48e6195,50,52),(0x179f401e359ec99906e9,50,54),(0x5114ee651cfe262fde88,50,61),(0x107ce87021d408650fa7,51,52),(0x31596f762d145e06b16,51,54),(0x24e47720fc77531da6fb,51,61),(0x218f0391360dceea0d10,51,62),(0xbf55c81e7f460296703,52,55),(0x36315f6ad77eb824d93,53,60),(0x36234b95da45333fc103,57,61),(0xcf789a7b78d1ceaaf47,58,58),(0x36e53e847bae28233b16,58,59),(0x3eeb92f3b710e817433f,58,62),(0x201050181cbbcfc16598,59,59),(0x2bd81d540c9e2dd135fb,59,61),(0x5af7194e85de7309330,59,62)]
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
theorem conclusion : AffineWireTree.Solves t15869 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15869

namespace W113Vega13.C00.N15870
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15870
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15870.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x558c08b6157bffd955f72,0x211011000011,[.raw 2 0x3d75ff5 6 0x13902013a02]⟩,⟨2,0xae7114a92b531ebf438246,0x111021000011,[.raw 2 0x357dff5 8 0x13902013d020404]⟩,⟨2,0x85cdaef6b8f223da88782,0x110201010011,[.raw 2 0x35fddf5 12 0x1360133012f060137020304]⟩,⟨2,0x4d5dcbe089075028c7efba,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013d02]⟩,⟨2,0xbdce96902b26cf668909f0,0x1001010100112,[.raw 2 0x1f777d7 27 0xf3d1e3b0f3a0f370f342d2e012a041a06190c166415012f020304]⟩,⟨2,0x2043964301f5940e0fe2a,0x1001210100110,[.raw 2 0x1f777d7 29 0x143d053b143805371e340f2e0127061d0a18021404133217012f020304]⟩,⟨2,0x1795ef1b4edf280052b6890,0x110201010001,[.raw 2 0x35fddfd 25 0x12f021e3d053b05360532052e01270a1d081a021802142315]⟩,⟨2,0xc06863b4e4cb7447903924,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x54821347f015b5493f2d26,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13d02053b0a380a33282308200a1d041c041908160213040d2d17]⟩,⟨2,0x531f7d66685a9c58395464,0x1000120101100,[.raw 2 0x1fdf75f 19 0x13d02053905320220021d02190218020d0a0f]⟩,⟨2,0xd3fb662cd349e698c60f6c,0x1000210101100,[.raw 2 0x1ff775f 22 0x13d02012a01290128012701261421461d141a01af11]⟩,⟨2,0x471a7f8d1b4e89663fdc4e,0x110101011002,[.raw 2 0x35ddd7f 27 0x12f0203040f3d1e3b0f3a0f370f342d2e012a041a06190c166415]⟩,⟨2,0x751866651a5302702a02e,0x1000210100110,[.raw 2 0x1ff77d7 14 0x13d0138013406012f0209020306]⟩,⟨2,0xe1e9b1ac5c11716306d99a,0x1001010100102,[.raw 2 0x1f777df 14 0x137013501330601360132012f06]⟩,⟨2,0x58a9bd4088b18669c42032,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x795100b1fee62d15635584,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13d020404013902]⟩,⟨2,0x3a3e2f5586bbf86b73c4ba,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x6f495e3a159642e07c1832,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0x1907581ee7a8cdc0bf5eb8,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13a02013902]⟩,⟨2,0xa46f1c7eac1c1b0052bc36,0x1011010001211,[.raw 2 0x1d77f75 8 0x130020304012c02]⟩,⟨2,0x10b2fecda1a14bdaa291668,0x1101001010012,[.raw 2 0x177ddf7 29 0x13b020f3d05390a31142f0f2e052b0a220420021c0218021414031419]⟩,⟨2,0x7438d0e7cc5802e4f9710,0x110110200110,[.raw 2 0x35d7fd7 25 0xf3d0a3914380a340f33052f0a2204200414020f1915013502]⟩,⟨2,0xd14675b6e7742be2b7206a,0x110010000121,[.raw 2 0x35f7fdd 6 0x13302013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15870.length) := [(0xb9c3a17d544c762fb77568,3,40),(0x619d02edca3597d8a21304,13,50),(0x102e9d9d73649c5f00a2f2e,13,60),(0x5b4ebffaaacf2bd9f55990,14,25),(0x5dbfc9cefa68b1ced80ce,14,49),(0x76ae116725a6de09984daa,14,52),(0x15e6e542888007ba3055202,14,60),(0x1983057ad609e1f950511ee,16,49),(0x10662e75b672f47ce71ecde,16,50),(0x494a0652ebc705802b3a2a,17,44),(0x14ba338cd0cdb0c7913a5c,17,51),(0x231c5d7583c1c504993ed5e,17,56),(0x7ecbc57ddf89aa7950e2c,18,24),(0x89b46d39a5e8b839e0de76,18,51),(0x4c1a5a0f36ede9caae3d70,19,24),(0xfa1874162862afecb28ac6,20,46),(0x49fe4e453956c8d56a7ec1a,20,61),(0x1156f23b732b20cd5e5995e,21,46),(0x2251faaa7ae8112df97300,21,50),(0xf0e01f8b352f90175971e8,22,25),(0xd8500460eb0ee02a8114aa,22,50),(0x119b1bde743bf2b2382f11e,22,60),(0x731fa744fc014900e0199a,22,61),(0x309c937c3b9eed8be8e114,23,24),(0x163ccff1c166a63b9504340,23,29),(0x19dba2c4243a9a6c45d5b4,24,24),(0x1aab96ee58da18fc4a214d4,24,54),(0x12acb2cc01fd72c527271a4,25,26),(0x15ee38ad8bba6661502740,25,27),(0x2a8cf31bfde1af8438ce2,25,38),(0x116a58ea80c7db3ad261590,26,61),(0x728e9c1317f1b899b5dd60,27,32),(0xbe3380fe56f3cabedabc,28,32),(0x158ef3a7901139f9b2e52d8,29,29),(0xa6283c1e0f62c9c4f9ad98,29,30),(0x5dc33a17b8a8d6669044e2,29,39),(0x404a0e03d9d0a2d8ee5e7e,29,40),(0x4fe95d7f68efbd93f0df9c,29,55),(0xcf0140f8b74807b773cdf0,30,32),(0x36608fa00bca6af06822c8,30,53),(0x10da3864882d08381ecef4,31,49),(0x1ca7b6dcef27722f1e24bc,32,39),(0x93da391551d56536446e8,32,42),(0xf9e8ce02a1ef56449c7b08,33,50),(0xb9ef8bb3561ba300efb8cc,33,51),(0x10e38e3e7059779e9434b68,35,38),(0xb0e0a257e20af4487c7f58,35,40),(0x1200d09fe05495e612e8a80,35,42),(0x3180312172a0ac5ef6d980,38,46),(0x3e8f5c5285445f67a1ee3,38,53),(0x131e505ff0fae770f76415,38,56),(0x2e1397f09203df869e7102,38,57),(0x2192d0ccb9f41d0abca0c6,38,60),(0x17e7c5541bc6ac913ea7040,38,61),(0x432a5895baf2333a4ef4a,39,39),(0x4bc4b04aacee9b80def53b,39,46),(0x3cce08b98e1b4f841dc51e,39,49),(0x127022b7b5cea4a8eb8a47,39,52),(0x8ad41974df3bc41dfa84,39,54),(0x2a04e1a05578a22e491fcf,39,59),(0x3988b87f852ed40d50deaa,39,60),(0x60ef2f205b3f3d49b39352,40,47),(0x68151818c825f439a81159,40,49),(0x3a4f4f00e4ad8c55ba58ae,40,60),(0x30660d5a3807ace3a642a3,41,46),(0x5450aba181a44b70bdd313,41,61),(0xb3473c1bd7571f733ed96,42,51),(0x5a37919d80bbcc9941e64c,42,52),(0x38fb72d50d6c8fda7c4de0e,58,58)]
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
theorem conclusion : AffineWireTree.Solves t15870 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15870

namespace W113Vega13.C00.N15871
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15871
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15871.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x27feec0b7ae3058263fc,0x211011000011,[.raw 2 0x3d75ff5 6 0x13902013a02]⟩,⟨2,0x457fac632d0e2091366c,0x110201011001,[.raw 2 0x35fdd7d 10 0x12f0203040137020104]⟩,⟨2,0x104f14c20deb39a5b1b8,0x110101010002,[.raw 2 0x35dddff 25 0x12f02053b05351e31232e0127081a02180a1202100a033c15]⟩,⟨2,0x1699e43f8c45e5b65130,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af11013c020304]⟩,⟨2,0x1cbbdc4761dbb31a530a,0x1021011010011,[.raw 2 0x1f75df5 21 0x531052b0220021d02190218020d0a0f013c020304]⟩,⟨2,0x1bc68ed562f746ad97e2,0x1201011010011,[.raw 2 0x1f75df5 10 0x13b020704013c020304]⟩,⟨2,0x35d51c84e967e8fe304,0x120100111100,[.raw 2 0x37df55f 10 0x13c0204020306012b02]⟩,⟨2,0x218237850b7a16ead232,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0x1744b41c7b3eefc88630,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13a02013902]⟩,⟨2,0x3e9bf8d1f14006d9e888,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x13b02013c0207020306]⟩,⟨2,0xea240f79b9e5c11ea2,0x1001210100100,[.raw 2 0x1f777df 10 0x1370201360132012f06]⟩,⟨2,0x38311f336c374d9227da,0x1001210101100,[.raw 2 0x1f7775f 10 0x137020304012f020104]⟩,⟨2,0x29b9c4d36775d57f570a,0x1001010100112,[.raw 2 0x1f777d7 32 0x4b3b4b3a4b3701963401e12e022a0327141a1e191e161e1203a917012f020304]⟩,⟨2,0x1dd4e05259fc78d2a7be,0x1001010101112,[.raw 2 0x1f77757 25 0x53b05351e31232e0127081a02180a1202100a033c15012f02]⟩,⟨2,0xf42c2e08a257e717d70,0x1001011211001,[.raw 2 0x1f75d7d 10 0x135020704013c020104]⟩,⟨2,0x374d6fb73909ec154ca,0x210110101100,[.raw 2 0x3dd775f 10 0x13c0207020306013b02]⟩,⟨2,0x402e7a048e3cacbeb6ee,0x110110200110,[.raw 2 0x35d7fd7 19 0x53c0533021e021d0219021802100a0f013502]⟩,⟨2,0xcdfc3ec1fab02ba3e34,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x13ce82195acdd8b29b38,0x110100200110,[.raw 2 0x35dffd7 10 0x13c0201040135020704]⟩,⟨2,0x8eecd4319ac2db88c24,0x110010000121,[.raw 2 0x35f7fdd 6 0x13302013602]⟩,⟨2,0x5147a5c6d8b9c519b56,0x110010000112,[.raw 2 0x35f7fd7 23 0x13302053c053705360a3505310221021d041702121413]⟩,⟨2,0x30995f9a1d3f9f3bdd18,0x110010001112,[.raw 2 0x35f7f57 27 0x13202053c0f3705360f3505340a2f0221021d0219021702131917]⟩,⟨2,0x1325ab2aa5ccc4f465d8,0x1010010000211,[.raw 2 0x1df7ff5 21 0x134020539052e052c0220021d0218041114030f11]⟩,⟨2,0x133b620ca855303325e4,0x10110101102,[.raw 2 0x3dd775f 25 0xf3c0a310f2f0a2e052b021e02190418021728030f15013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15871.length) := [(0x43d67794d5f0aeb301b4,1,39),(0x3adba2e8fb855505b72,3,38),(0x2367d7ccf0d3f530183c,3,40),(0x67f77b8731a46c55aede,13,59),(0xb56cf2de580c8c9b3a4,14,24),(0x72eeb04caed9ef3a9c66,15,49),(0x80f8011f834cbb320b70,16,49),(0x2ea28374e82ada6905da,16,52),(0x710aa2979613bb804862,16,59),(0xb8a531f0648f48b51fa0,16,60),(0x212127ecf33e88b92600,17,52),(0x5ae865a5ddf433364a44,18,24),(0x7590da896130fd3cdee0,20,51),(0xdc9ff06ffcb97bf157fc,20,59),(0x7083118101cf056aecce,23,49),(0x3b414025a8a7fad4858c,24,24),(0x9fc252510922f9038ed4,24,25),(0x16ea90baeb5a0f103968,24,39),(0xb2a46e17e5481fb0338,24,40),(0x1315edbbe9067e3ff8dfc,24,49),(0x47d6ed4a8246f9f7828,24,58),(0xabf52dfb8e27b2f5e5a0,25,46),(0x88c7711405784cbfff64,25,48),(0x202c206bac7955e4330ee,25,53),(0xc45addab90da070437cc,25,55),(0xc13d83f9bbb87b1e9daa,25,60),(0x6e15ce3adeafcc5b55a8,26,51),(0xe4833f79c48901ca68d4,26,52),(0x578478f2d1313367f200,26,59),(0x2d76e01c5cf5d0e7f1210,29,36),(0x3b6bf6bf4184f09494,29,39),(0x9df20a7817e83f3c8e,29,40),(0x21681cf81f630ce7ef78,29,44),(0x106fb473afff2414b6e10,29,55),(0x151b308ba15cb07c2e5b0,29,57),(0xba683d349b03dab6527a,30,46),(0x62407bc8eeddbdb522f2,30,50),(0x1f7f4cfc399787f2b4cfc,31,35),(0x87851a0ca4d7d3b9d7e0,31,49),(0x34dcd56a8a01ec3cff54,31,52),(0x1795567a9c69b12c2c400,32,36),(0xef40e55efb2edde5af2,32,39),(0x3ef49188a9f7e1244142,32,44),(0x26aeccde6ca0951d6cc6,32,46),(0xf513d3511210bf030ec,32,59),(0x48bb8506f16a4d0bdd7e,33,44),(0x42863615938c9d49e4b4,33,51),(0x2b6556d04e573f0d0c86,33,59),(0x18c4ededa2e9ef952cc70,35,55),(0x860f57ca7fade4075cf0,36,53),(0x1df2ddc00918560f5d72,38,46),(0x806c06357db8aa5f1af,38,54),(0x8fc4c2b38a6961b953,39,39),(0x8b107ad716056ad45df,39,46),(0x134f768f09c63606be45,39,52),(0x1bd686fbd052fe57599,39,54),(0x6244f9bbc246b859fd8,39,56),(0x8d1049632f295c7a2a7,40,60),(0x10a360611e168b505a2f,42,52),(0x9444c9e64f3d96f1364e,43,43),(0x216db9964b0078059ce0d,43,57),(0x350aea7cd24a647f4586,44,54),(0x10040a814be6a909e542d,47,47),(0x1c914e6f3f8623a43d5f6,47,53),(0x81803a26cf956cc9d54a,58,58),(0x32d5b13e0e1ca7e3fee4,58,59),(0x18ecee6bd50d69516124a,58,60),(0x2d4a3bd9c3a727e8273eb,59,59)]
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
theorem conclusion : AffineWireTree.Solves t15871 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15871

namespace W113Vega13.C00.N15872
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15872
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15872.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x22b43f7,0x211011000011,[.raw 2 0x3d75ff5 6 0x13902013a02]⟩,⟨2,0x1f3f500,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013a02]⟩,⟨2,0x6714ba4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xc23978,0x1011010001211,[.raw 2 0x1d77f75 8 0x130020304012c02]⟩,⟨2,0x77bf4a7,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13a02013902]⟩,⟨2,0x95ae754,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13b02013801350133020c08]⟩,⟨2,0xe004a,0x110201010001,[.raw 2 0x35fddfd 10 0x12f0201370136013206]⟩,⟨2,0x9991715,0x110201010011,[.raw 2 0x35fddf5 12 0x1360133012f060137020304]⟩,⟨2,0x63c44d,0x1001210101110,[.raw 2 0x1f77757 10 0x1370136013206012f02]⟩,⟨2,0x80335a3,0x110010000112,[.raw 2 0x35f7fd7 21 0x1330205370f350a240221021d0217021402121411]⟩,⟨2,0x4c95904,0x110010001112,[.raw 2 0x35f7f57 25 0x13202053b14370536143505340f2f0221021d021904131e15]⟩,⟨2,0x44e6955,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x3559781,0x110110200110,[.raw 2 0x35d7fd7 25 0x1e3b2338053705343733142c0129022008140c105515013502]⟩,⟨2,0xf5c4c9,0x1101001210011,[.raw 2 0x177ddf5 12 0x13801350133020c08013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15872.length) := [(0x12c3c9,0,0),(0x2583ac,0,1),(0x258189,0,2),(0x258248,0,3),(0x258317,0,4),(0x257de2,0,5),(0x2582bf,0,6),(0x2583a9,0,7),(0x257f23,0,8),(0x258205,0,9),(0x25847b,0,10),(0x258236,0,11),(0x258169,0,12),(0x12c3a9,1,1),(0x25846d,1,2),(0x2582a8,1,3),(0x2580e7,1,4),(0x258052,1,5),(0x258391,1,6),(0x25822b,1,7),(0x258277,1,8),(0x258291,1,9),(0x258219,1,10),(0x258396,1,11),(0x257edb,1,12),(0x33eb06,1,39),(0x12c3c7,2,2),(0x258253,2,3),(0x257dc3,2,4),(0x2582f7,2,5),(0x25803a,2,6),(0x258479,2,7),(0x258077,2,8),(0x258085,2,9),(0x258425,2,10),(0x258496,2,11),(0x257e57,2,12),(0x12c138,3,3),(0x25820d,3,4),(0x25826c,3,5),(0x258275,3,6),(0x258270,3,7),(0x258269,3,8),(0x25827c,3,9),(0x258294,3,10),(0x25828a,3,11),(0x258268,3,12),(0x170ec8ae,3,13),(0xf2bd6f7,3,21),(0x2cf2b3dc,3,32),(0x93ba571e,3,34),(0x1ecc341,3,40),(0xd1094de5,3,52),(0x5ad2e47b,3,53),(0x12c2b8,4,4),(0x257fff,4,5),(0x2585b4,4,6),(0x25815c,4,7),(0x2584f1,4,8),(0x2585b2,4,9),(0x258243,4,10),(0x258004,4,11),(0x2583f2,4,12),(0x12c23f,5,5),(0x2582c1,5,6),(0x25854d,5,7),(0x258401,5,8),(0x25841b,5,9),(0x258377,5,10),(0x257fde,5,11),(0x258233,5,12),(0x12c1b3,6,6),(0x257ed0,6,7),(0x2584ae,6,8),(0x2582bc,6,9),(0x257f20,6,10),(0x258317,6,11),(0x2584c8,6,12),(0x12c263,7,7),(0x257bf3,7,8),(0x258072,7,9),(0x2581ff,7,10),(0x25841a,7,11),(0x2582da,7,12),(0x12c448,8,8),(0x258321,8,9),(0x257ed6,8,10),(0x25850f,8,11),(0x258569,8,12),(0x12c17b,9,9),(0x257eb5,9,10),(0x25820a,9,11),(0x25853c,9,12),(0x12c120,10,10),(0x258535,10,11),(0x2583f9,10,12),(0x12c080,11,11),(0x257c90,11,12),(0x12c1d0,12,12),(0x1870213c,13,46),(0x8f05fa7,13,49),(0x158350,17,39),(0x1ce6d955,17,51),(0x4460703,17,56),(0x92360,18,54),(0x3919189,24,25),(0x2a0d4740,24,36),(0x9a4a5b,24,39),(0xe2818de,25,29),(0x11baeca9,25,35),(0x1c9bf228,25,49),(0xcd64bb7,25,52),(0x2cf3c48,25,58),(0x8fbe2216,29,36),(0x197cdb0,29,39),(0x84e6991,29,44),(0xfa63528,29,50),(0x411d778b,29,51),(0x191fc71,29,57),(0x151a2132,31,35),(0x1f248400,32,36),(0x2847cb,32,39),(0x4b91ab4,32,46),(0x1cb1683e,32,50),(0x78fc813,32,57),(0x13b6771,33,39),(0x3b32987,33,50),(0x3f2382d,33,51),(0x17a19d8f8,35,36),(0x55647646,35,44),(0x779ca324,35,55),(0xbd86e7eb,36,52),(0x4398cf90,36,53),(0x28ae47ce,36,54),(0x2254cf,38,49),(0x6261e7,38,52),(0x21cf4,39,39),(0x10f7cae,39,52),(0x173b20a,39,54),(0x1044954,40,49),(0xc6eec1e,43,50),(0x398b08a8,44,52),(0x1ed10fec,44,54),(0x8dba314,44,56),(0x295b863b,46,51),(0x299fbff0,47,49),(0xc55bd7d,47,54),(0x614b5774,49,50),(0x31260d3f,50,54),(0x49d55444,52,57),(0x6a578032,53,56),(0x25e43eb9,54,55),(0x213bc49d,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1db6964,![4,1,-2,0,3,0,0,0,-4,1,-2,0,0]),(0x14e9c8,![3,-18,-28,0,31,-3,33,-40,31,0,-2,25,-39]),(0xcbb65,![3,19,11,0,8,-4,-11,-23,2,-21,-27,29,40]),(0x5390d7,![1,-4,-3,0,2,0,-3,0,2,-2,2,-3,3]),(0xcd4c52,![0,2,2,0,0,-1,2,-3,-1,-1,-1,4,1]),(0xf8a9d3,![3,-2,-4,0,2,-3,3,-3,2,-1,2,-2,3]),(0xe9f6e,![20,-3,5,0,9,12,-2,1,-40,-11,-10,-12,25]),(0xe8815,![3,40,15,0,1,-5,3,-32,12,-7,-25,30,4]),(0x1608ac,![16,30,-21,0,1,-15,29,20,-35,40,-2,8,-21]),(0xbd1aa,![2,-14,-40,0,32,-13,25,-24,32,18,-9,-13,21]),(0x69807,![8,24,17,0,9,26,-21,-34,-17,-20,-33,40,12]),(0x1f956,![14,-33,7,0,32,8,-36,-8,29,-40,-10,-38,-4]),(0x2356e4,![9,2,-8,0,4,10,0,9,-27,8,-11,-26,40]),(0x4b09a7,![19,-8,-40,0,37,-9,25,-28,8,20,-14,8,-5]),(0x18e11,![40,8,1,0,0,-32,-6,2,-22,-19,20,6,-4])]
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
theorem conclusion : AffineWireTree.Solves t15872 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15872

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve15872 : AffineWireTree.Solves t15872 goal := N15872.conclusion
theorem solve15871 : AffineWireTree.Solves t15871 goal := N15871.conclusion
theorem solve15870 : AffineWireTree.Solves t15870 goal := N15870.conclusion
theorem solve15869 : AffineWireTree.Solves t15869 goal := N15869.conclusion
theorem solve15868 : AffineWireTree.Solves t15868 goal := N15868.conclusion
theorem solve15867 : AffineWireTree.Solves t15867 goal := AffineWireTree.combine t15867 l15867 goal solve15868 solve15869
theorem solve15866 : AffineWireTree.Solves t15866 goal := N15866.conclusion
theorem solve15865 : AffineWireTree.Solves t15865 goal := AffineWireTree.combine t15865 l15865 goal solve15866 solve15867
theorem solve15864 : AffineWireTree.Solves t15864 goal := AffineWireTree.combine t15864 l15864 goal solve15865 solve15870
theorem solve15863 : AffineWireTree.Solves t15863 goal := AffineWireTree.combine t15863 l15863 goal solve15864 solve15871
theorem solve15862 : AffineWireTree.Solves t15862 goal := AffineWireTree.combine t15862 l15862 goal solve15863 solve15872
theorem solve15861 : AffineWireTree.Solves t15861 goal := N15861.conclusion
theorem solve15860 : AffineWireTree.Solves t15860 goal := AffineWireTree.combine t15860 l15860 goal solve15861 solve15862
theorem solve15859 : AffineWireTree.Solves t15859 goal := N15859.conclusion
theorem solve15858 : AffineWireTree.Solves t15858 goal := N15858.conclusion
theorem solve15857 : AffineWireTree.Solves t15857 goal := N15857.conclusion
theorem solve15856 : AffineWireTree.Solves t15856 goal := N15856.conclusion
theorem solve15855 : AffineWireTree.Solves t15855 goal := AffineWireTree.combine t15855 l15855 goal solve15856 solve15857
theorem solve15854 : AffineWireTree.Solves t15854 goal := AffineWireTree.combine t15854 l15854 goal solve15855 solve15858
theorem solve15853 : AffineWireTree.Solves t15853 goal := N15853.conclusion
theorem solve15852 : AffineWireTree.Solves t15852 goal := AffineWireTree.combine t15852 l15852 goal solve15853 solve15854
theorem solve15851 : AffineWireTree.Solves t15851 goal := AffineWireTree.combine t15851 l15851 goal solve15852 solve15859
theorem solve15850 : AffineWireTree.Solves t15850 goal := AffineWireTree.combine t15850 l15850 goal solve15851 solve15860
theorem solve15849 : AffineWireTree.Solves t15849 goal := N15849.conclusion
theorem solve15848 : AffineWireTree.Solves t15848 goal := N15848.conclusion
theorem solve15847 : AffineWireTree.Solves t15847 goal := N15847.conclusion
theorem solve15846 : AffineWireTree.Solves t15846 goal := AffineWireTree.combine t15846 l15846 goal solve15847 solve15848
theorem solve15845 : AffineWireTree.Solves t15845 goal := N15845.conclusion
theorem solve15844 : AffineWireTree.Solves t15844 goal := N15844.conclusion
theorem solve15843 : AffineWireTree.Solves t15843 goal := AffineWireTree.combine t15843 l15843 goal solve15844 solve15845
theorem solve15842 : AffineWireTree.Solves t15842 goal := AffineWireTree.combine t15842 l15842 goal solve15843 solve15846
theorem solve15841 : AffineWireTree.Solves t15841 goal := AffineWireTree.combine t15841 l15841 goal solve15842 solve15849
theorem solve15840 : AffineWireTree.Solves t15840 goal := N15840.conclusion
theorem solve15839 : AffineWireTree.Solves t15839 goal := N15839.conclusion
theorem solve15838 : AffineWireTree.Solves t15838 goal := AffineWireTree.combine t15838 l15838 goal solve15839 solve15840
theorem solve15837 : AffineWireTree.Solves t15837 goal := N15837.conclusion
theorem solve15836 : AffineWireTree.Solves t15836 goal := N15836.conclusion
theorem solve15835 : AffineWireTree.Solves t15835 goal := AffineWireTree.combine t15835 l15835 goal solve15836 solve15837
theorem solve15834 : AffineWireTree.Solves t15834 goal := N15834.conclusion
theorem solve15833 : AffineWireTree.Solves t15833 goal := N15833.conclusion
theorem solve15832 : AffineWireTree.Solves t15832 goal := AffineWireTree.combine t15832 l15832 goal solve15833 solve15834
theorem solve15831 : AffineWireTree.Solves t15831 goal := AffineWireTree.combine t15831 l15831 goal solve15832 solve15835
theorem solve15830 : AffineWireTree.Solves t15830 goal := N15830.conclusion
theorem solve15829 : AffineWireTree.Solves t15829 goal := N15829.conclusion
theorem solve15828 : AffineWireTree.Solves t15828 goal := AffineWireTree.combine t15828 l15828 goal solve15829 solve15830
theorem solve15827 : AffineWireTree.Solves t15827 goal := AffineWireTree.combine t15827 l15827 goal solve15828 solve15831
theorem solve15826 : AffineWireTree.Solves t15826 goal := AffineWireTree.combine t15826 l15826 goal solve15827 solve15838
theorem solve15825 : AffineWireTree.Solves t15825 goal := AffineWireTree.combine t15825 l15825 goal solve15826 solve15841
theorem solve15824 : AffineWireTree.Solves t15824 goal := N15824.conclusion
theorem solve15823 : AffineWireTree.Solves t15823 goal := AffineWireTree.combine t15823 l15823 goal solve15824 solve15825
theorem solve15822 : AffineWireTree.Solves t15822 goal := AffineWireTree.combine t15822 l15822 goal solve15823 solve15850
theorem solve15821 : AffineWireTree.Solves t15821 goal := N15821.conclusion
theorem solve15820 : AffineWireTree.Solves t15820 goal := N15820.conclusion
theorem solve15819 : AffineWireTree.Solves t15819 goal := N15819.conclusion
theorem solve15818 : AffineWireTree.Solves t15818 goal := AffineWireTree.combine t15818 l15818 goal solve15819 solve15820
theorem solve15817 : AffineWireTree.Solves t15817 goal := AffineWireTree.combine t15817 l15817 goal solve15818 solve15821
theorem solve15816 : AffineWireTree.Solves t15816 goal := N15816.conclusion
theorem solve15815 : AffineWireTree.Solves t15815 goal := AffineWireTree.combine t15815 l15815 goal solve15816 solve15817
theorem solve15814 : AffineWireTree.Solves t15814 goal := N15814.conclusion
theorem solve15813 : AffineWireTree.Solves t15813 goal := N15813.conclusion
theorem solve15812 : AffineWireTree.Solves t15812 goal := AffineWireTree.combine t15812 l15812 goal solve15813 solve15814
theorem solve15811 : AffineWireTree.Solves t15811 goal := N15811.conclusion
theorem solve15810 : AffineWireTree.Solves t15810 goal := N15810.conclusion
theorem solve15809 : AffineWireTree.Solves t15809 goal := AffineWireTree.combine t15809 l15809 goal solve15810 solve15811
theorem solve15808 : AffineWireTree.Solves t15808 goal := N15808.conclusion
theorem solve15807 : AffineWireTree.Solves t15807 goal := AffineWireTree.combine t15807 l15807 goal solve15808 solve15809
theorem solve15806 : AffineWireTree.Solves t15806 goal := AffineWireTree.combine t15806 l15806 goal solve15807 solve15812
theorem solve15805 : AffineWireTree.Solves t15805 goal := AffineWireTree.combine t15805 l15805 goal solve15806 solve15815
theorem solve15804 : AffineWireTree.Solves t15804 goal := AffineWireTree.combine t15804 l15804 goal solve15805 solve15822
theorem solve15803 : AffineWireTree.Solves t15803 goal := N15803.conclusion
theorem solve15802 : AffineWireTree.Solves t15802 goal := N15802.conclusion
theorem solve15801 : AffineWireTree.Solves t15801 goal := N15801.conclusion
theorem solve15800 : AffineWireTree.Solves t15800 goal := AffineWireTree.combine t15800 l15800 goal solve15801 solve15802
theorem solve15799 : AffineWireTree.Solves t15799 goal := N15799.conclusion
theorem solve15798 : AffineWireTree.Solves t15798 goal := N15798.conclusion
theorem solve15797 : AffineWireTree.Solves t15797 goal := N15797.conclusion
theorem solve15796 : AffineWireTree.Solves t15796 goal := AffineWireTree.combine t15796 l15796 goal solve15797 solve15798
theorem solve15795 : AffineWireTree.Solves t15795 goal := N15795.conclusion
theorem solve15794 : AffineWireTree.Solves t15794 goal := AffineWireTree.combine t15794 l15794 goal solve15795 solve15796
theorem solve15793 : AffineWireTree.Solves t15793 goal := AffineWireTree.combine t15793 l15793 goal solve15794 solve15799
theorem solve15792 : AffineWireTree.Solves t15792 goal := N15792.conclusion
theorem solve15791 : AffineWireTree.Solves t15791 goal := N15791.conclusion
theorem solve15790 : AffineWireTree.Solves t15790 goal := AffineWireTree.combine t15790 l15790 goal solve15791 solve15792
theorem solve15789 : AffineWireTree.Solves t15789 goal := AffineWireTree.combine t15789 l15789 goal solve15790 solve15793
theorem solve15788 : AffineWireTree.Solves t15788 goal := AffineWireTree.combine t15788 l15788 goal solve15789 solve15800
theorem solve15787 : AffineWireTree.Solves t15787 goal := AffineWireTree.combine t15787 l15787 goal solve15788 solve15803
theorem solve15786 : AffineWireTree.Solves t15786 goal := N15786.conclusion
theorem solve15785 : AffineWireTree.Solves t15785 goal := AffineWireTree.combine t15785 l15785 goal solve15786 solve15787
theorem solve15784 : AffineWireTree.Solves t15784 goal := AffineWireTree.combine t15784 l15784 goal solve15785 solve15804
theorem solve15783 : AffineWireTree.Solves t15783 goal := N15783.conclusion
theorem solve15782 : AffineWireTree.Solves t15782 goal := N15782.conclusion
theorem solve15781 : AffineWireTree.Solves t15781 goal := AffineWireTree.combine t15781 l15781 goal solve15782 solve15783
theorem solve15780 : AffineWireTree.Solves t15780 goal := N15780.conclusion
theorem solve15779 : AffineWireTree.Solves t15779 goal := AffineWireTree.combine t15779 l15779 goal solve15780 solve15781
theorem solve15778 : AffineWireTree.Solves t15778 goal := N15778.conclusion
theorem solve15777 : AffineWireTree.Solves t15777 goal := N15777.conclusion
theorem solve15776 : AffineWireTree.Solves t15776 goal := AffineWireTree.combine t15776 l15776 goal solve15777 solve15778
theorem solve15775 : AffineWireTree.Solves t15775 goal := AffineWireTree.combine t15775 l15775 goal solve15776 solve15779
theorem solve15774 : AffineWireTree.Solves t15774 goal := N15774.conclusion
theorem solve15773 : AffineWireTree.Solves t15773 goal := N15773.conclusion
theorem solve15772 : AffineWireTree.Solves t15772 goal := AffineWireTree.combine t15772 l15772 goal solve15773 solve15774
theorem solve15771 : AffineWireTree.Solves t15771 goal := N15771.conclusion
theorem solve15770 : AffineWireTree.Solves t15770 goal := AffineWireTree.combine t15770 l15770 goal solve15771 solve15772
theorem solve15769 : AffineWireTree.Solves t15769 goal := N15769.conclusion
theorem solve15768 : AffineWireTree.Solves t15768 goal := AffineWireTree.combine t15768 l15768 goal solve15769 solve15770
theorem solve15767 : AffineWireTree.Solves t15767 goal := N15767.conclusion
theorem solve15766 : AffineWireTree.Solves t15766 goal := N15766.conclusion
theorem solve15765 : AffineWireTree.Solves t15765 goal := AffineWireTree.combine t15765 l15765 goal solve15766 solve15767
theorem solve15764 : AffineWireTree.Solves t15764 goal := AffineWireTree.combine t15764 l15764 goal solve15765 solve15768
theorem solve15763 : AffineWireTree.Solves t15763 goal := AffineWireTree.combine t15763 l15763 goal solve15764 solve15775
theorem solve15762 : AffineWireTree.Solves t15762 goal := N15762.conclusion
theorem solve15761 : AffineWireTree.Solves t15761 goal := N15761.conclusion
theorem solve15760 : AffineWireTree.Solves t15760 goal := N15760.conclusion
theorem solve15759 : AffineWireTree.Solves t15759 goal := AffineWireTree.combine t15759 l15759 goal solve15760 solve15761
theorem solve15758 : AffineWireTree.Solves t15758 goal := N15758.conclusion
theorem solve15757 : AffineWireTree.Solves t15757 goal := AffineWireTree.combine t15757 l15757 goal solve15758 solve15759
theorem solve15756 : AffineWireTree.Solves t15756 goal := AffineWireTree.combine t15756 l15756 goal solve15757 solve15762
theorem solve15755 : AffineWireTree.Solves t15755 goal := AffineWireTree.combine t15755 l15755 goal solve15756 solve15763
theorem solve15754 : AffineWireTree.Solves t15754 goal := AffineWireTree.combine t15754 l15754 goal solve15755 solve15784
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
    have v15749 : Valid t15749 x := by
      refine push_valid 38 t15748 ⟨l15748, false⟩ x v15748 ?_
      change 0 ≤ evalLinear l15748 x
      rw [e15748]
      exact hpos 3409 (by decide)
    have e15749 : evalLinear l15749 x = signedMass w 5767 := eval_mask w 5767 l15749 (by decide +kernel)
    have v15750 : Valid t15750 x := by
      refine push_valid 38 t15749 ⟨l15749, false⟩ x v15749 ?_
      change 0 ≤ evalLinear l15749 x
      rw [e15749]
      exact hpos 5767 (by decide)
    have e15750 : evalLinear l15750 x = signedMass w 5263 := eval_mask w 5263 l15750 (by decide +kernel)
    have v15751 : Valid t15751 x := by
      refine push_valid 38 t15750 ⟨l15750, false⟩ x v15750 ?_
      change 0 ≤ evalLinear l15750 x
      rw [e15750]
      exact hpos 5263 (by decide)
    have e15751 : evalLinear l15751 x = signedMass w 3215 := eval_mask w 3215 l15751 (by decide +kernel)
    have v15752 : Valid t15752 x := by
      refine push_valid 38 t15751 ⟨l15751, false⟩ x v15751 ?_
      change 0 ≤ evalLinear l15751 x
      rw [e15751]
      exact hpos 3215 (by decide)
    have e15752 : evalLinear l15752 x = signedMass w 3207 := eval_mask w 3207 l15752 (by decide +kernel)
    have v15753 : Valid t15753 x := by
      refine push_valid 38 t15752 ⟨l15752, false⟩ x v15752 ?_
      change 0 ≤ evalLinear l15752 x
      rw [e15752]
      exact hpos 3207 (by decide)
    have e15753 : evalLinear l15753 x = signedMass w 5255 := eval_mask w 5255 l15753 (by decide +kernel)
    have v15754 : Valid t15754 x := by
      refine push_valid 38 t15753 ⟨l15753, false⟩ x v15753 ?_
      change 0 ≤ evalLinear l15753 x
      rw [e15753]
      exact hpos 5255 (by decide)
    exact solve15754 x (fun j => hw.nonneg _) (weights_mass w hw) v15754
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := W113Vega13.PhysicalCase.solution
