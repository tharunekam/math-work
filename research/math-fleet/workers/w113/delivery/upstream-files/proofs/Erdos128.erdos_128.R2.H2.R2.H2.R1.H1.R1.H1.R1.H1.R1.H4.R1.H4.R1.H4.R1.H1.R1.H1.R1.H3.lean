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
def t15930 := AffineClosure.negative t15752 l15752
def l15930 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t15931 := AffineClosure.positive t15930 l15930
def l15931 : Linear 13 := ![-1,1,-1,1,1,-1,1,1,-1,1,-1,1,1]
def t15932 := AffineClosure.positive t15931 l15931
def l15932 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t15933 := AffineClosure.positive t15932 l15932
def l15933 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t15934 := AffineClosure.positive t15933 l15933
def l15934 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t15935 := AffineClosure.positive t15934 l15934
def t15936 := AffineClosure.negative t15934 l15934
def l15936 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t15937 := AffineClosure.positive t15936 l15936
def t15938 := AffineClosure.negative t15936 l15936
def t15939 := AffineClosure.negative t15933 l15933
def l15939 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t15940 := AffineClosure.positive t15939 l15939
def t15941 := AffineClosure.negative t15939 l15939
def l15941 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t15942 := AffineClosure.positive t15941 l15941
def t15943 := AffineClosure.negative t15941 l15941
def l15943 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t15944 := AffineClosure.positive t15943 l15943
def t15945 := AffineClosure.negative t15943 l15943
def t15946 := AffineClosure.negative t15932 l15932
def t15947 := AffineClosure.negative t15931 l15931
def l15947 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,1,-1,1]
def t15948 := AffineClosure.positive t15947 l15947
def l15948 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t15949 := AffineClosure.positive t15948 l15948
def l15949 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t15950 := AffineClosure.positive t15949 l15949
def l15950 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t15951 := AffineClosure.positive t15950 l15950
def l15951 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t15952 := AffineClosure.positive t15951 l15951
def t15953 := AffineClosure.negative t15951 l15951
def t15954 := AffineClosure.negative t15950 l15950
def t15955 := AffineClosure.negative t15949 l15949
def l15955 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t15956 := AffineClosure.positive t15955 l15955
def l15956 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t15957 := AffineClosure.positive t15956 l15956
def l15957 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t15958 := AffineClosure.positive t15957 l15957
def l15958 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t15959 := AffineClosure.positive t15958 l15958
def t15960 := AffineClosure.negative t15958 l15958
def t15961 := AffineClosure.negative t15957 l15957
def t15962 := AffineClosure.negative t15956 l15956
def l15962 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t15963 := AffineClosure.positive t15962 l15962
def l15963 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t15964 := AffineClosure.positive t15963 l15963
def l15964 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t15965 := AffineClosure.positive t15964 l15964
def t15966 := AffineClosure.negative t15964 l15964
def t15967 := AffineClosure.negative t15963 l15963
def t15968 := AffineClosure.negative t15962 l15962
def l15968 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t15969 := AffineClosure.positive t15968 l15968
def t15970 := AffineClosure.negative t15968 l15968
def t15971 := AffineClosure.negative t15955 l15955
def t15972 := AffineClosure.negative t15948 l15948
def t15973 := AffineClosure.negative t15947 l15947
def t15974 := AffineClosure.negative t15930 l15930
def l15974 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t15975 := AffineClosure.positive t15974 l15974
def l15975 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t15976 := AffineClosure.positive t15975 l15975
def l15976 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t15977 := AffineClosure.positive t15976 l15976
def t15978 := AffineClosure.negative t15976 l15976
def t15979 := AffineClosure.negative t15975 l15975
def l15979 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,1]
def t15980 := AffineClosure.positive t15979 l15979
def t15981 := AffineClosure.negative t15979 l15979
def l15981 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t15982 := AffineClosure.positive t15981 l15981
def t15983 := AffineClosure.negative t15981 l15981
def t15984 := AffineClosure.negative t15974 l15974
def l15984 : Linear 13 := ![-1,-1,-1,1,-1,1,-1,1,1,-1,1,1,-1]
def t15985 := AffineClosure.positive t15984 l15984
def l15985 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t15986 := AffineClosure.positive t15985 l15985
def l15986 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,1,-1,-1,1]
def t15987 := AffineClosure.positive t15986 l15986
def t15988 := AffineClosure.negative t15986 l15986
def t15989 := AffineClosure.negative t15985 l15985
def l15989 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t15990 := AffineClosure.positive t15989 l15989
def l15990 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t15991 := AffineClosure.positive t15990 l15990
def t15992 := AffineClosure.negative t15990 l15990
def t15993 := AffineClosure.negative t15989 l15989
def l15993 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t15994 := AffineClosure.positive t15993 l15993
def t15995 := AffineClosure.negative t15993 l15993
def t15996 := AffineClosure.negative t15984 l15984
def l15996 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t15997 := AffineClosure.positive t15996 l15996
def l15997 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t15998 := AffineClosure.positive t15997 l15997
def t15999 := AffineClosure.negative t15997 l15997
def l15999 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t16000 := AffineClosure.positive t15999 l15999
def t16001 := AffineClosure.negative t15999 l15999
def l16001 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t16002 := AffineClosure.positive t16001 l16001
def t16003 := AffineClosure.negative t16001 l16001
def l16003 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t16004 := AffineClosure.positive t16003 l16003
def t16005 := AffineClosure.negative t16003 l16003
def t16006 := AffineClosure.negative t15996 l15996
def l16006 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t16007 := AffineClosure.positive t16006 l16006
def l16007 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t16008 := AffineClosure.positive t16007 l16007
def t16009 := AffineClosure.negative t16007 l16007
def t16010 := AffineClosure.negative t16006 l16006
def l16010 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t16011 := AffineClosure.positive t16010 l16010
def t16012 := AffineClosure.negative t16010 l16010
def l16012 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t16013 := AffineClosure.positive t16012 l16012
def t16014 := AffineClosure.negative t16012 l16012
def l16014 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t16015 := AffineClosure.positive t16014 l16014
def t16016 := AffineClosure.negative t16014 l16014
def l16016 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t16017 := AffineClosure.positive t16016 l16016
def t16018 := AffineClosure.negative t16016 l16016
def l16018 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,1]
def t16019 := AffineClosure.positive t16018 l16018
def l16019 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t16020 := AffineClosure.positive t16019 l16019
def t16021 := AffineClosure.negative t16019 l16019
def t16022 := AffineClosure.negative t16018 l16018
end W113Vega13.C00

namespace W113Vega13.C00.N15935
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15935
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15935.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1f1ac3c181d4f2b127d44,0x1010010001112,[.raw 2 0x1df7f57 12 0x131020133012f012e020b08]⟩,⟨2,0x1ab1f0ee97624a90cab72,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,0x1cd62dc47cde5ee9c88f6,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013302]⟩,⟨2,0x1e58f8973a67cded17854,0x2110010000111,[.raw 2 0x35f7fd5 8 0x137020b04013302]⟩,⟨2,0x88ab876fca0cd8b66a5e,0x2010010000111,[.raw 2 0x3df7fd5 8 0x137020133020b04]⟩,⟨2,0xeffabc0a7959d744128e,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330132012c06]⟩,⟨2,0x17c90bcfd67dca4982d7e,0x110101020001,[.raw 2 0x35ddffd 27 0x12f021e380534053305320531052e01270a23061a10180a011e17]⟩,⟨2,0x219af2000658031a4b79c,0x110101010002,[.raw 2 0x35dddff 27 0x12f020a340f330a324131462e02270a23101a0418161202107817]⟩,⟨2,0x32d375488667b7320281e,0x111001020011,[.raw 2 0x357dff5 19 0x1360201350231012f012c062404230218050f]⟩,⟨2,0x82f029fed6b2e998cd94,0x1110010001112,[.raw 2 0x15f7f57 12 0x131020b040133012f012e06]⟩,⟨2,0xed39cc73586e210c78e0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13302012d02]⟩,⟨2,0x1034fcc189e26a0934124,0x1000110121100,[.raw 2 0x1fd775f 19 0x1350231012f012c062404230218050f013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15935.length) := [(0x6aef7b5210d1ea515a0,13,46),(0x72761a4d394800e573c0,13,55),(0x12a28953a3580b40fada6,14,55),(0x5dee4878b31079ef4c22c,15,50),(0x2a0e8b1781e8f11956810,16,44),(0x3d0a95aeaf1577860f016,16,52),(0x21165acd74777ea6516ec,16,55),(0x24edcb54cd62a6bba80c4,16,56),(0x2cfb6971b43dc8fbe56c,17,39),(0x4b348530aaf1672b908a8,17,53),(0x14395bf18ace41355c532c,18,34),(0x464df0b2508106134dbe4,18,35),(0x593d0d1b72e2405beff6,18,39),(0x7d0266b339c85f36b574,20,39),(0xb27462715155a1cccb150,20,46),(0xa5b00f291497362810336,20,47),(0xdab9820005481b46ec7a,20,53),(0x459be9615408f620f1fc8,21,46),(0x2242a1f38c269804b6848,21,50),(0x3aa3a85eaf1f754766664,21,53),(0x82a8f84e06996904d2c,22,39),(0x8c8f0162a303937590d4c,22,50),(0x119d268e0aa417f5b6a7a,22,56),(0x7a4aa899f6a77f5fa0e4,23,24),(0xe9dd80acb0d1ade8b2b2,23,53),(0x34aab2594ed103cc03860,24,31),(0x117d76e9600bb201b5a4,24,39),(0x21a28070445bfe82d437a,24,43),(0xa3de7418cd8e7ea20a03c,24,44),(0x719dc0416c25a363f02c2,24,51),(0x5dd06e470b60e2e78e16,24,53),(0xa3ed626df1ca03368e38,25,25),(0x10457e3a965dc7fc423da,25,43),(0x2fa1f9e71222c9055478a,25,51),(0x1f336ff741827e301524e,26,53),(0x55e9c3b0d86dfac37af7c,26,55),(0x4afa55b7256ec5ebc4b84,28,36),(0x84d64fce576af75e56c48,28,56),(0x5e720aa4ea831f6e92998,29,36),(0x5929265ebbecb65c978e,29,39),(0x339fd56093817406da3a2,29,46),(0x410abb3145e3989f73656,29,47),(0x7f7cca9bb38f9bdd3905c,29,56),(0x4b7eff6b8cf31b77845c4,30,43),(0x3d570cf94de0a978a5d76,30,47),(0xa5270d50968b63ccc9744,30,50),(0x16e9777f9e026ec0086da,30,56),(0x1a819d92aa4c38ed0a882,31,43),(0x19a3027a35501977bbae0,31,55),(0x1c8d6021f0767e7149e08,32,35),(0xa7ece29488957abeb386,32,39),(0x42032fe9ad98c8259ef6a,32,44),(0x18539c34ec87a9243d670,33,36),(0x36021e59c5cb8161bd10e,33,53),(0x89f482c0d0beff80a2a9a,33,56),(0x236fa26cf861c3e3b470,35,40),(0x17b74e233ec18109bf016,36,38),(0x6a008e553522ca41a774,36,41),(0x12c5e326df74bb9f98972,36,42),(0x5b5f2c370525ac9498,38,39),(0x100ef4af19fbfd1287e82,38,46),(0x1b53503139f58fd58f8c,38,50),(0xca47029b37156d976c2e,38,55),(0x5ccd7c061ce6e311624,39,42),(0xb4675193a6e03bbcec5b,39,48),(0x1016e7c983c55b0eb11ea,39,51),(0x9ea430558306e7e39862,39,55),(0x82b567958fc933b5ce19,40,43),(0x11354cce670a7da87fc8f,40,47),(0x5a53d56905596cd29017,40,49),(0x167599850b7c9cc615bef,40,51),(0x3f8466606531f0be93af,40,55),(0x12aa6cbb3e8cc5b53b38c,41,46),(0x42d4cfc7860786d7b53c,41,50),(0xbb9586ad43bc539518b,42,50),(0x2345054125164f2669c26,42,56),(0x29763998c36a56a957d8d,43,46),(0x1b005027fb603c60fb7a3,48,53),(0x65f9c4e61148583e7a08,50,50),(0x7e89263a5c80ad382a2c1,52,52)]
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
theorem conclusion : AffineWireTree.Solves t15935 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15935

namespace W113Vega13.C00.N15937
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15937
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15937.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x19e1becd34fc48a010378,0x1001002010011,[.raw 2 0x1f7fdf5 23 0x13902193805350532142f052d052b14230420061e1913]⟩,⟨2,0xad72c60d9ac268d198ea,0x1001001020011,[.raw 2 0x1f7dff5 32 0x13902193719350196324b2f032902260196223220141e0a1d0a19461801c819]⟩,⟨2,0x3ecf3dc7fcbb892cf9e8,0x1001001010012,[.raw 2 0x1f7ddf7 29 0x13902193819320a31282f282e01280a20021f021606120a10020f3719]⟩,⟨2,0xacbce2312017af3b452,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330132012c06]⟩,⟨2,0xcdb0a394225d6b7e670,0x110101020001,[.raw 2 0x35ddffd 23 0x12f02053905370a35052e0a220420021a021802140f13]⟩,⟨2,0x123b2d8bb1538c084ab2e,0x110201010001,[.raw 2 0x35fddfd 27 0x12f022839143828331932282e01270a24061f081d101816105017]⟩,⟨2,0x6efb0b45ca8e900b8426,0x1001010101112,[.raw 2 0x1f77757 27 0xa390a3805330a3237313c2e02270a23141a161202107817012f02]⟩,⟨2,0x17139b6c6fab9aebe6b8,0x1001010121110,[.raw 2 0x1f77757 23 0x53905370a35052e0a220420021a021802140f13012f02]⟩,⟨2,0x846b972f07de4fe00b14,0x110101011002,[.raw 2 0x35ddd7f 37 0x1330132012f063c386e37373401872e012a0a23322214190a1602130a1214110a1001f51b]⟩,⟨2,0x52d0a966fd1f7278e19c,0x1110010001112,[.raw 2 0x15f7f57 12 0x132020c040133012f012e06]⟩,⟨2,0xc61971249cdfea6ed21e,0x1010010000211,[.raw 2 0x1df7ff5 23 0x137020538053505330532052f0a2e0420021d04110f13]⟩,⟨2,0x19b90274a5c8f81abac8c,0x2010010000111,[.raw 2 0x3df7fd5 8 0x137020133020b04]⟩,⟨2,0x2c795d967ac9801f5c76,0x1110010000112,[.raw 2 0x15f7fd7 14 0x137020b0402330132012f012e08]⟩,⟨2,0x13f6022889348a5e0a2,0x1001010100112,[.raw 2 0x1f777d7 37 0x3c386e37373401872e012a0a23322214190a1602130a1214110a1001f51b01330132012f06]⟩,⟨2,0xe49b2f5251c9837c8026,0x1000110121100,[.raw 2 0x1fd775f 19 0x1350231012f012c062404230218050f013602]⟩,⟨2,0x8ec748f5e4c581ff056c,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x1390138012f02230805320a22041e021d021802100f0d]⟩,⟨2,0xfb4918a2016833d1564,0x110110201110,[.raw 2 0x35d7f57 23 0x5320a22041e021d021802100f0d01390138012f022308]⟩,⟨2,0x4346181927181fceb102,0x110011000112,[.raw 2 0x35f5fd7 16 0x12d020139013801330132012f02220c]⟩,⟨2,0x60ef28b65bc351fc6dc8,0x1001010001211,[.raw 2 0x1f77f75 28 0x1390138013206323732307d2c0329022632225020141d0a1501fa13]⟩,⟨2,0x1deb3731f02d859c4608,0x100102111100,[.raw 2 0x37df55f 10 0x1330132012c06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15937.length) := [(0x52da8254dd9e4957956c,3,40),(0x367fbbd8a66a9988f64,14,24),(0x883f559da00a7fd667a,14,53),(0x1239736cf2b485f6dbb74,14,55),(0x2cd121c9a4e559e7d304,15,24),(0x1093d5a63e2211dbfa614,15,50),(0x6da3c1340990c98a6a64,16,16),(0x7a89a43846f9eb626828,16,17),(0x75b5db6b0b82ad3805b0,16,24),(0x18bede36575fac586e620,17,24),(0x1731300858e0635a1b36,17,44),(0x4c2b3c0f661f910bded3e,17,53),(0x4c36051c48b9d9aa9f5f4,18,34),(0x1b249c16bdc314430d50a,18,52),(0x17da2120937c2d011813e,18,53),(0x9a4ea8f6798d1a0c5022,19,57),(0xdf05341ac271047d686,20,39),(0x16412b178ecfd6917869e,20,46),(0x7c2e00450890363f7a96,21,50),(0x27d8b9a337522497f34a6,22,50),(0x898395d63327e4338bb0,23,25),(0x16af97c4b619fcac4892,24,38),(0x2588381703504fb2ad2c,24,40),(0xd4293cfd8c8e228bc4,24,42),(0xd63d3830f923353c7c0,25,25),(0x15774726a0343796a00c,25,40),(0x1bd4c3c9e03cf798708d4,25,46),(0x1741d15d6c53206fb22e2,26,53),(0x353549fbd9e9b5635d3a4,26,55),(0x7a21c6c1fddd08bc8290,27,30),(0x11219630217e9f7da09fa,27,55),(0x10aa0aceef9c9db9b0cd0,28,47),(0x543e95add4bbfcf37114,29,31),(0x43b8a9aebb55b2eed504,29,39),(0x1df181fe949230bf129a,29,40),(0x215dbc95c886dd89e1866,29,47),(0xd4d2223a9f5ec0f8eaa4,30,31),(0x75f23b91020667381cc,30,32),(0x375c0429efbf909dd086,30,38),(0x638bb39a9a1983789eec,30,43),(0x284916f46b002db825b2a,30,46),(0x3ed24628805a0cf45590,31,32),(0xfc7e299b36b24bab29c,31,43),(0x2ce0006cbb76b342f0d2,32,39),(0x44467d73297bd0081d20,32,40),(0x3a1585c909280884c3a,32,42),(0x2e218d25e763aaf533372,32,44),(0x2a07727476003a5ec1efe,32,46),(0x16557f9277ce6eae58b66,34,42),(0x3c9067dea28d06db4806,36,38),(0x1cc450edd7e73e3837e6,38,44),(0x95e021543c7a530d0b88,38,46),(0xca6a1ad0527a4a5e4fc,38,50),(0x5e370d2e998e9a5e485c,38,55),(0x2684267e0a4db4cd3597,38,56),(0x3013b0b334e3b00a014,39,39),(0x5606b36ff7054d33556c,39,46),(0x2c00edc3a0d5ccfb8021,39,55),(0x268573d5c31f93761a1,40,40),(0x5534f157156a6db49b59,40,43),(0x212578dae604d5eb6a2c,40,46),(0x329041826394876d6ad1,40,47),(0x55630ef4b66d4a6432a3,40,50),(0x3a718b2b1376f2078a9e,41,46),(0x267221e36285d8c10e9f,41,47),(0x56731fc6d03e4a87bd2a,41,50),(0x65d9f5c39e0165cab702,41,56),(0x6e9de531413a1c8ec4dd,41,57),(0x446ef834ef974d2282e2,42,47),(0x263d9cab974d95572990,42,50),(0x27a48f736700e2781cb1,42,53),(0xde07fffe64ee086f88e5,42,57)]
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
theorem conclusion : AffineWireTree.Solves t15937 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15937

namespace W113Vega13.C00.N15938
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15938
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15938.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x276676ab0b7dc5afe60b308,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330132012c06]⟩,⟨2,0x2e9e4d8c0646816291029da,0x1001010101112,[.raw 2 0x1f77757 28 0xa380a340f330a324131462e02270a23141a16120210018217012f02]⟩,⟨2,0x156a3bcb44d97f9c5fb79e4,0x1001210101110,[.raw 2 0x1f77757 8 0x138020104012f02]⟩,⟨2,0x4073a84ef91a0e6c2b0defa,0x110101011002,[.raw 2 0x35ddd7f 37 0x1330132012f063c386e37373401872e012a0a23322214190a1602130a1214110a1001f51b]⟩,⟨2,0xbb1c0a0790efc1bce89474e,0x110201010001,[.raw 2 0x35fddfd 8 0x12f020138020104]⟩,⟨2,0xb4a83ade955b89b79b5d682,0x2010010000111,[.raw 2 0x3df7fd5 8 0x137020133020b04]⟩,⟨2,0x536a9c9c1f17c375e4f454,0x2110010000111,[.raw 2 0x35f7fd5 8 0x137020b04013302]⟩,⟨2,0x4631a0fd3bcd3a448f23c76,0x1020010000111,[.raw 2 0x1ff7fd5 10 0x1370201390136013306]⟩,⟨2,0x5b8d45ff83d8b79c8eea80,0x1010010000211,[.raw 2 0x1df7ff5 23 0x137020538053505330532052f0a2e0420021d04110f13]⟩,⟨2,0x699dbb20554e95c04b21fec,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013302]⟩,⟨2,0x326f1192be349ea42f724c4,0x110010001112,[.raw 2 0x35f7f57 34 0x1320273370a34028e33373001b42f732e282c022a322210190a1806132a12029d1b]⟩,⟨2,0x2d09c0ca0dfbdcbd38622a6,0x1020110101100,[.raw 2 0x1fd775f 10 0x1390137013306013602]⟩,⟨2,0x29d7071757da972c940be32,0x2101001010011,[.raw 2 0x377ddf5 10 0x1340201390137013306]⟩,⟨2,0x564ea5b5e1916a1ad92ca30,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13402013902]⟩,⟨2,0x5020fa6bbf7f966152229b2,0x1000110121100,[.raw 2 0x1fd775f 19 0x1350231012f012c062404230218050f013602]⟩,⟨2,0x9440e01f6f0037877cdd536,0x1001021010011,[.raw 2 0x1f7ddf5 14 0x13701350133012f012e0a013902]⟩,⟨2,0x1c3c4ddcb50f52e21432c68,0x100102111100,[.raw 2 0x37df55f 10 0x1330132012c06012b02]⟩,⟨2,0x199baa2cf6a6a2cc8e268e0,0x1011010200011,[.raw 2 0x1d77ff5 12 0x12b02220401330132012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15938.length) := [(0x3c506385a1b5568a9a6cbe0,1,39),(0x7d711f891f70de247461cd6,3,40),(0xdfff0b589e144909a7fd828,13,46),(0x1488d56b1595b42b87a81660,13,55),(0xb26ad33cec65315da1f730,14,34),(0xbe693d69cee11793c25ea14,14,35),(0x70e5d28e6203f8bb0256ac6,14,53),(0x9fcfb452496e08aaafecffa,14,55),(0x4172c0e2c37b75a8fdf8eb4,15,50),(0x35872b90063c0ba5d37c0da,15,55),(0xee8169063dee783265a82c,16,50),(0x20aa1bd546ab167631221ab2,16,55),(0x11c0b65b8830f133765c2348,16,56),(0x141d47ce5ca48ba0290dc9e0,17,36),(0xa7c062c220f1cd0f62c4fc0,17,44),(0x36d0410d8e0d7f4b9f027b5e,17,53),(0x936c576d23e99681d492004,18,29),(0x54f5a6f11e4bfb650dc9042c,18,34),(0x150915d16d9a0d25cbfc672c,18,35),(0xc6f090ac307bcb233b49438,18,36),(0x665d54e4a245d32cceb79a4,19,52),(0x11bbdcc74cbeb6533d1936e,20,39),(0x1ea2d5d4afaf31e76d525c0,20,44),(0x15a8b57bfecc43f43eec505a,20,46),(0x1792b9d58bb107b5deb004c,21,53),(0x260203ae0696f5002c845c4,22,50),(0x8e1e8f4b9ead6b1d8d4594,22,53),(0x720a2966795a11e2f20e2e0,23,25),(0x1205684b5155bf20b39256bc,23,53),(0x831c118b7da8f87caed120,24,24),(0x98ae90cbb09c0d2468ff8,24,39),(0x194dcb284f362208f7a9080,25,28),(0x3cd5e4c88aedfc8098b6a14,25,31),(0x107599a4ee146defce7533aa,25,43),(0x100caf0a3adb1fbcf6c855e6,25,46),(0xd1b59f101e54205255def64,25,47),(0x336fef30249b51e8b78097a,26,44),(0xf9708a294d2da73acf28718,26,53),(0x174cab9c9ee4f1565681a650,26,55),(0xfbeb04a152cb5b10a26fcfc,29,31),(0xdb90b0e9c9e9c06d4caa28,29,39),(0x122b4991f8b582e81ac472cc,29,43),(0x119777a662502a0934b279a2,29,47),(0x72bafa9fb2c3cc6e0488f9a,29,51),(0x794edfaa8b0a681999a3144,29,52),(0x534365f74b41a04fc7dd9a4,30,46),(0x1def90439a397242488dd68a,30,50),(0x70f52bf2b3532203711e044,31,32),(0xfae7ce50ab27196ecdca344,31,35),(0x70f9e73ba5403971a32ae4c,31,49),(0xdb05f832921e25cd190816,31,53),(0x645a82649d422049bdd7e8,32,39),(0xd949e2f7c8f0d8d48bc4540,32,44),(0x18329c57ee4f7a4062b9bc72,32,46),(0x877f8a519ecbb70db208d8a,32,51),(0xcf236fe0e4e40dc099c2a50,32,56),(0x6a1e4be6c4d340f98c7e08,33,53),(0x31296b748a0b5cacf68cc4,35,40),(0x1d842c8d499b5b55d04e6be,35,42),(0x1f0407bc1a5f0f0be13b17a,36,38),(0xfc31df59467c6955b3a1ea,36,39),(0x7e91d4b415c10397997608,36,42),(0x3a64582ec91fca3f761f8a5,38,46),(0x6598ca777305caeb9a0cbf,38,51),(0x12ce7b13ac26791ddb228b2,38,55),(0x5db9f7a77d4cfa6848d75,39,51),(0x3a9abce00f832c31f71ac5c,40,47),(0x28c5debfa7b228df0dbe80b,40,49),(0x5ab7d264c7ce24f053de49,40,50),(0x1b181628a71dc04164dc3fa,41,46),(0x728f83dc784139361f01fe,42,53),(0x2a5ea0d2d3b55ce3ed19984,44,51),(0x15a539cbd57c740a0adb42ec,50,50),(0x18736c0026b5c427fc9842e5,52,52)]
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
theorem conclusion : AffineWireTree.Solves t15938 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15938

namespace W113Vega13.C00.N15940
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15940
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15940.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xed6e6b7a61119f4dc9904,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201370131012c06]⟩,⟨2,0x3e397fa3c86eb907ab8f0,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1300201370131012c06]⟩,⟨2,0xd7ce8bda5eed104681646,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013702]⟩,⟨2,0x2081d9e1be156e8cdf2d8,0x1020010001111,[.raw 2 0x1ff7f55 38 0x1310204a6384b337d3002c52f642e642c0c2a0d2701962301962201aa2001dc1d0a11058a1b]⟩,⟨2,0xd2dc1bc74392dc25db302,0x1010020001111,[.raw 2 0x1dfff55 36 0x1310206d23801e13701af35048d2f02de2e03c22c0b290e2702de24141f01b41b06d217]⟩,⟨2,0x503dc1d688feb9cd99324,0x1001010101112,[.raw 2 0x1f77757 27 0x5380537053405334631462e0227121a1612021102107817012f02]⟩,⟨2,0xd28b04f2fd5cc688ae66,0x1001010121110,[.raw 2 0x1f77757 29 0xa380535053405310530052e052c0420021a0218021414011419012f02]⟩,⟨2,0x5d56f87a80f4f0186c9bc,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,0x94a3858bf5c9693aafe5e,0x110010001112,[.raw 2 0x35f7f57 12 0x132020133012f012e020c08]⟩,⟨2,0xca669ea731681c962c2e0,0x1101001020011,[.raw 2 0x177dff5 25 0x134020a380a310a2f052e052c0220021e021d021802140a15]⟩,⟨2,0x5259ae994d734e06d66f6,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13302012d02]⟩,⟨2,0xaa77008255c05af1cce0,0x110101010002,[.raw 2 0x35dddff 27 0x12f0205380537053405334631462e0227121a1612021102107817]⟩,⟨2,0x18d4ec88ebf5bb849f31be,0x120101010001,[.raw 2 0x37dddfd 27 0x12f02233819360a34233119300a2e022732230e20061a18146e17]⟩,⟨2,0xb3e0a8503782f3ac9f654,0x1001010121000,[.raw 2 0x1f7777f 17 0x13802053119301e2c01291421021d370d]⟩,⟨2,0x12d8ef84ee10478aa2726,0x100101111200,[.raw 2 0x37dd57f 10 0x1370131012c06013002]⟩,⟨2,0x777dc538c55e0bd981d02,0x1001020111000,[.raw 2 0x1f7f57f 21 0x138023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x5849e8f5b98ed0d4cd910,0x100102111100,[.raw 2 0x37df55f 10 0x1370131012c06012b02]⟩,⟨2,0x238cea80727caa721abd6,0x10110121100,[.raw 2 0x3dd775f 25 0xa380a310a2f052e052c0220021e021d021802140a15013402]⟩,⟨2,0x6ad0b68626d00d33c30a0,0x1000110121100,[.raw 2 0x1fd775f 29 0x1e38053532312d2c64240420041a04191a1804170210060f7819013602]⟩,⟨2,0x9e17921b5e6f395647b42,0x1010120001,[.raw 2 0x3f777fd 41 0x138012f012e0632384b3501fa3401963304d83102932c072703266424642001a01d32183c1003901b]⟩,⟨2,0x42dc54f2a35f826b7abf0,0x1020110001,[.raw 2 0x3f7f5fd 35 0x138012f012e065f355f310827042602fc242e2102190218041706102a0e020d02ac19]⟩,⟨2,0xc27c5bb9c8557553a506,0x111001020011,[.raw 2 0x357dff5 29 0x136021e38053532312d2c64240420041a04191a1804170210060f7819]⟩,⟨2,0x312a5522631f43256654,0x1000110121000,[.raw 2 0x1fd777f 23 0x1380224040a3605340530052e022104200218020e0f11]⟩,⟨2,0x1ac258885821ba89427f4,0x100120111100,[.raw 2 0x37df55f 27 0x28382337053564320f2f0a2e462c012946241c1804106e17012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15940.length) := [(0x38e1901d000996467f51e,1,42),(0xf00243f1d196d68fcea8a,14,49),(0x3584b110b043751284fe8,16,16),(0x49139524a422246390308,16,17),(0x988796eff4dd98867153c,16,18),(0xc6f4b8536030f63f7f984,16,26),(0x9d4f2b614ccdadeeaad68,16,33),(0x1cbd86befdc284120f674,16,49),(0x124f7553b8bb08f9d4fa,17,39),(0x1f9d939eddaeecc3f95a02,17,44),(0x343a93f91aef9fee52244,18,25),(0xfa8e965a0315d3ccc0d4,18,29),(0x5b009f1ced98716fc195c,18,53),(0x12582c5b06ac0d6e879b30,18,56),(0x1f94d521e3178c74740e4,19,19),(0x986757ff6e409250f0698,19,29),(0x4456ee8a189e673a460232,19,52),(0x17aa7cc113a6f462d8057a,20,44),(0x11af1b8f1f3cd29add3202,21,46),(0x1c0cbbfe33da428c67097a,22,50),(0xc73fee557876f334dc0a2,22,56),(0x6a6920be5bd209291c42,23,39),(0x407109d8b8e62c9bbcf4c6,23,56),(0x10fe8a0ce983a8e398102,24,39),(0x894f093dab438e7cd14c,24,56),(0xd97292184b3e480ab64b8,25,48),(0x9d1c7a6f58869375b7788,26,56),(0x53160a198a654212b82ec,27,35),(0x1ed8140e9a2c24c7c84f80,27,43),(0x829843e136847a78f808c,27,56),(0x113d5b52a28cb945e96590,28,30),(0x10e2238600f07eec005d4,28,32),(0x28c85f1760de4f1761fd66,28,44),(0x22b42a2045044ce5cd2b60,28,47),(0xe171068637bcdc88479a,29,40),(0x31300f2e765596f59e0ec,29,42),(0x194d325ae649597d0cd010,29,47),(0x4b2c211c951878467e66,30,40),(0x11dfdfc9888100cedaf5c,31,32),(0x177f9001100b0ce2df56b0,31,35),(0xcf93da93563aa6449a1da,31,45),(0x1222d5e9af91adbfb1178,31,49),(0x42b93b6394b15a11f6814,32,32),(0xaa291fe1a48026b08b52,32,39),(0x9504fdf2b5a65da344a6a,36,38),(0x801728e1c7777a94bb4a,36,41),(0x9c8f8c6a92e17a7aa44e8,36,42),(0x6aca995f4aacbc155d8da,38,46),(0x1af51013c114e72114d7,39,39),(0x7e11628437b70bee125c,39,42),(0xa485820b0e9c335b9cdb,39,51),(0x261b17a82ab88107e27db,40,43),(0x16fcc9080cfb9b5e3c37,40,46),(0x281de7caf48d7926f0cf7,40,47),(0x4134868d12682c482acfb,40,49),(0xce16a345d1c28c6f6f91,40,50),(0x7ce737a350f548866680b,40,56),(0x9f12568cf713c3a10788c,41,46),(0x740c97e9542d8b30dbc42,41,47),(0x208c8f9d6b03ed9ba7ced,41,49),(0x42e781fe9a39f92745a11,41,51),(0x3ddee78752fc1a85d69a,42,43),(0x15cded400ef1cd4d11a18,42,44),(0x4fd0139d759067ee1d7ef,42,46),(0xad066efe452711c8fb44d,42,49),(0xa78ba8e873e129ad4cefa,42,56)]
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
theorem conclusion : AffineWireTree.Solves t15940 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15940

namespace W113Vega13.C00.N15942
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15942
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15942.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x154c6fbe6db546ac6e0,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330132012c06]⟩,⟨2,0x14d1516870bdcacedb8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013302]⟩,⟨2,0x5be7229a981a2bab58,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13302012d02]⟩,⟨2,0x1989f85e08b3ca6a60,0x110101020001,[.raw 2 0x35ddffd 27 0x12f021e390535053405330a310a2e01270a220220061a0e181e17]⟩,⟨2,0xbf38f97d81f6ebae3c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,0x31f81023a6422801f4,0x110010001112,[.raw 2 0x35f7f57 12 0x132020133012f012e020c08]⟩,⟨2,0xf1f1562bb6d7d076b0,0x110101010002,[.raw 2 0x35dddff 27 0x12f020a340f330a324131462e02270a23101a0418161202107817]⟩,⟨2,0x1fd0a16a11f5f9a490,0x1110010001112,[.raw 2 0x15f7f57 12 0x132020c040133012f012e06]⟩,⟨2,0x8251cf2d4bb41c8538,0x1010010001112,[.raw 2 0x1df7f57 30 0x1310214370a340533282f5a2e3c2c02280a250a22161d02181e1201a519]⟩,⟨2,0xa69fdc6a949cb40488,0x1000110121100,[.raw 2 0x1fd775f 19 0x1350231012f012c062404230218050f013602]⟩,⟨2,0x128013c3c212a7542a0,0x111001020011,[.raw 2 0x357dff5 19 0x1360201350231012f012c062404230218050f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15942.length) := [(0x2b3630147a22f125e70,13,36),(0x21ee744ab4e1b5aa12,13,46),(0x15eec7bcbdea3836628,15,50),(0x15380e876d6c7fd1240,16,35),(0x174dd9da9cbfbf2de08,16,49),(0x388cbeb3344c762688,16,52),(0x192f0dcf5b2c929d50,17,39),(0x7a1c5cd507ca0bc0f8,17,53),(0xab166dcc9a97a149500,18,34),(0x95eac55622b79722c,19,39),(0xab8f3391e68f36bf20,19,57),(0x223266dd4126bcdcbb0,20,36),(0x209877c4f841d7e04,20,39),(0x76c53e8e752e35def8,20,44),(0x4d1de1ffbf477d6f5d8,20,46),(0x1d82cc6a58a1632b690,20,47),(0x165d79ced88a8440648,20,50),(0x13a1957b203d3278f0,20,53),(0xa1e10c4a89cb3fb2f2,21,46),(0x24e669e824afb534620,21,50),(0x364f72f146f08402a8,21,53),(0x158cb406901a32cd120,22,53),(0x109d15fe19ca660fcd8,22,57),(0x27d2dc1fcd4003fc10,24,25),(0x145c4d9571b20194318,24,43),(0x1f70a205876dd3f90d8,24,44),(0x3ac2dea28a533c063b8,24,45),(0x3afd6640248a1ead38,25,43),(0x573ad8129fdd2787c0,26,53),(0x1fa4034a7aaffe68cb0,27,36),(0x8ecc5b3aeab903aa1c,27,50),(0x2c551a17a0a6bcce958,28,57),(0x77013dec7267739d9f0,29,36),(0xe0a9fdc239152a320,29,39),(0x2d452fe4961eea3158,29,47),(0x1446d4d9e8cda2b6078,29,55),(0x16bfae97b2571d16858,29,57),(0xa14583278e9ae8fd7c,30,50),(0x4527ffed046cb5c8098,30,57),(0xca99970bf66ea7c62a,31,46),(0x1991bcfbf3eb673712c,31,50),(0x29eadb7cf69b245c1c,32,39),(0x1fb6588a14766c22ec0,32,50),(0x40996745c80348572c,33,50),(0x1e49dd7045f972e8258,33,57),(0x18c45a8f8848a30c04,34,39),(0x4ec4dddf50a4d9a060,34,44),(0xc13249bcb6b8aa19c8,36,38),(0x73cbe7d37089e8d150,36,40),(0x8edcade7fe48433d0,36,41),(0x6287aab3794eeb41b8,36,42),(0x364f19a2fefe1334880,36,48),(0x45d80ff802731eaac8,38,46),(0x1edaf00056f9cdd0a,39,39),(0x159c9aed403e17142,39,42),(0x80ccb3310e7b4e474,39,47),(0x967e89a38560c28288,39,48),(0x868d8e70759507ab48,39,51),(0x26f331b57a50ccb8fe,39,56),(0x8b604ed445a2ba1dcc,40,43),(0x2aa96b94729b41ca1c,40,49),(0x492ed8daec3f05c204,40,51),(0x13469b556ac61adc24,41,43),(0x72a422ec14d1c9b52e,41,46),(0x2323420e8bae05f430,41,49),(0x1a5e15d3b03107888c,42,50),(0xcdd85d39001ccfee4c,42,57),(0x1c337d727b3823afee0,43,43),(0xe752c57444f3fe4e65,43,46),(0x5898f375496b8a55df9,45,46),(0x1a873543e5bd6946b50,45,49),(0x6e95926b27eea9363d2,46,48),(0xd000695fc1ab976e70,46,49),(0x69abf076f08945e4930,48,53),(0x3cde5be296f14ada5bc,49,50),(0x416ed2e6a172eed8934,49,53),(0xeffa1156d1cb1f8318,51,55),(0x6454f65ddb6a65a6dfc,52,52),(0xf1f3adc363b6239ddc,52,53),(0x65b2a6c1a9c96a0e2f0,54,57),(0x5c5ae35756969345278,55,55)]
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
theorem conclusion : AffineWireTree.Solves t15942 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15942

namespace W113Vega13.C00.N15944
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15944
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15944.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x76c987db516a7492a3c6e,0x110101010002,[.raw 2 0x35dddff 28 0x12f020a390a340f330a324131462e02270a23141a16120210018217]⟩,⟨2,0x2fd6013c8a3936c448ac4,0x110201010001,[.raw 2 0x35fddfd 29 0x12f021e3a05390a3423331931232e01270a240a180214081302104119]⟩,⟨2,0x6a076251fd6475b832ab8,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330132012c06]⟩,⟨2,0x2b00e19575c1a79099dd2,0x100102111100,[.raw 2 0x37df55f 10 0x1330132012c06012b02]⟩,⟨2,0x4d168fca6501ea720b06e,0x1201001010011,[.raw 2 0x1f7ddf5 12 0x13402013a0139012f022308]⟩,⟨2,0x1769136ef3db0075a2956,0x210110101100,[.raw 2 0x3dd775f 12 0x13a0139012f022308013402]⟩,⟨2,0x3fc8b3f349e070bba5372,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013302]⟩,⟨2,0x63279d5f557acdab4268,0x111001020011,[.raw 2 0x357dff5 19 0x1360201350231012f012c062404230218050f]⟩,⟨2,0x57405acef870c08e0078e,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013702]⟩,⟨2,0x592b98320ec8389be40,0x1101001010012,[.raw 2 0x177ddf7 18 0x13402013a013901330131022f012e02230e]⟩,⟨2,0x5008f06c97b7c6fa5a7e8,0x1000110121100,[.raw 2 0x1fd775f 19 0x1350231012f012c062404230218050f013602]⟩,⟨2,0x48907cd2b352fc80a73c0,0x110210001110,[.raw 2 0x35f7f57 12 0x13a020133012f012e020c08]⟩,⟨2,0xfecf3561a5aa76ee3ff2,0x120110001110,[.raw 2 0x37d7f57 12 0x13a0201330130012f022308]⟩,⟨2,0xa50e426166a94c19441a,0x10110101102,[.raw 2 0x3dd775f 18 0x13a013901330131022f012e02230e013402]⟩,⟨2,0x7373ea96a2857bfd1a22,0x1010010001112,[.raw 2 0x1df7f57 30 0x1310214370a340533282f5a2e3c2c02280a250a22161d02181e1201a519]⟩,⟨2,0x4510073a02cbac85e32b2,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13102013702]⟩,⟨2,0x1810410b5020b15fbda9a,0x1001010101112,[.raw 2 0x1f77757 28 0xa390a340f330a324131462e02270a23141a16120210018217012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15944.length) := [(0x11b3fdfd9b9902518edf4,1,39),(0xd90c1bc4dbd8e28adae98,13,46),(0x720d8561c3bc1c4f073e4,15,36),(0xf8fac128a219b30143ea6,15,46),(0x2395f2dca7b01380a98a52,15,49),(0x6a64d93dce24bdfbab12,16,49),(0x757caf589ac62ba51e718,16,52),(0x5092668ae427d679e0ae4,18,34),(0x7ff208164441382cf0fbc,18,35),(0xb4d4e50f061ad71dab818,18,51),(0x13f0aec2cbad8c2ac6b236,20,44),(0xd967b39706dbb706b2292,20,46),(0x32e7281c780fc788c933e,20,52),(0xb6d285fa5c2b980376c0,21,46),(0x4ee2e7417f8deeff8464c,21,58),(0xb2f4264da977449b098,22,53),(0x7b5dbd3068551e46010d4,23,35),(0xec1c6d3a73b1b3961dff4,23,47),(0x48497323522815af549a,24,39),(0xd4434bba78ef9993cae,24,44),(0x4f8cb132ad4f8f065dc4e,24,45),(0x4a0f7309854b0c0414e4a,24,49),(0x261b6f1ad25c6d35fff4,24,52),(0x1307f47d1baf577fb695c6,24,53),(0x8f4d5dc5e2fd21ab34366,25,43),(0x143eddbd54fc7b150734d6,25,46),(0x8cdae1a89e46b2b856616,25,47),(0xc5c86b3ce5d0691e82eaa,25,49),(0x8a1f36cb0aaa8224e9226,25,50),(0x2357d3c569095da8088ea,25,58),(0xf29d61026b08ff96f6934,26,35),(0x5e776257b40ca6d8ec99e,26,49),(0x9c52b550215a5dded41a,26,50),(0x2f03a616feff17446d1f70,29,36),(0x71718ef9d040ca9007e8,29,39),(0x172a7f4e757ad0fec7b612,29,47),(0xc9753993aecd09264e66c,29,50),(0x170401dec48e8ace1feaa8,30,35),(0x2c255d192593b989127fa,30,49),(0xdd8bfda94214157a8f8a8,30,58),(0x244a3af7d8f8613b4c1cb0,31,35),(0x1805355aecc2bfafdb169c,31,49),(0x840cb8e6a38c3522a1600,31,54),(0xe13cadd78de29c5906a90,31,58),(0xa662e6a1cb89e8b3043fc,32,44),(0xbef4b65e8f248fc09a714,32,46),(0xd0b16b11264c4e82dde2c,32,50),(0x29a98c3975d02119295e96,34,52),(0x368b36a3642d5e681c91c,35,40),(0x54f3b847dabf0da2e1978,36,38),(0x177feb0e4e5c740bbc06a,38,46),(0x198e523af1c045b0ec63e,38,53),(0x167686bec2fc7f8299db3,39,44),(0xd3a5e652516524aba643,39,48),(0x10dfd8edf47c95875d47c,39,51),(0x22dac8dc83bbd0d78d5be,39,54),(0x17523b99a9edf64e91e5c,40,47),(0xd1e37401f0ea6034e466,40,51),(0x3a38fb8486a83c8385a0,40,53),(0x62dec98eb36280f5c69f,40,55),(0xe197688ef8407c1872ea,40,58),(0x2061cfdb2649ca48c4ea,41,46),(0x27f4fb6daeb53d9353023,42,49),(0x92ab4e0a42f45a7f21af,42,58),(0x1e13ea4c0aa337a44cce5c,43,43),(0xd09f32a28187c971a8375,43,58),(0x20476f80a2e707b5021d4c,44,44),(0xf100409204f58b07a23e,45,58),(0xbd553d7bda03ae3c97eed,46,49),(0x8f092fe91d7096cffa2c1,47,55),(0x60fc5be26ab4dc0a00121,48,53),(0x1ad672844d21f9f8d286f8,49,53),(0xf4f672876da48efbe339b,51,55),(0x5607c6c86fc511eb61757d,52,52),(0xa9727f074acdd1ebaec81,55,55)]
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
theorem conclusion : AffineWireTree.Solves t15944 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15944

namespace W113Vega13.C00.N15945
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15945
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15945.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xa7d3260,0x110101010002,[.raw 2 0x35dddff 28 0x12f020a390a340f330a324131462e02270a23141a16120210018217]⟩,⟨2,0x2580e2f,0x110201010001,[.raw 2 0x35fddfd 8 0x12f020139020104]⟩,⟨2,0x2c175d,0x111001020011,[.raw 2 0x357dff5 19 0x1360201350231012f012c062404230218050f]⟩,⟨2,0xcc17d2b,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330132012c06]⟩,⟨2,0x2257cdb,0x112001010011,[.raw 2 0x35fddf5 6 0x13602013902]⟩,⟨2,0x3c480c8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013302]⟩,⟨2,0x3086957,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013702]⟩,⟨2,0x18557c2,0x1001010101112,[.raw 2 0x1f77757 28 0xa390a340f330a324131462e02270a23141a16120210018217012f02]⟩,⟨2,0x8e3e912,0x1000110121100,[.raw 2 0x1fd775f 19 0x1350231012f012c062404230218050f013602]⟩,⟨2,0x65ab316,0x110110201110,[.raw 2 0x35d7f57 17 0x5320a22041e021d021802100f0d013a02]⟩,⟨2,0x525bf5c,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x13a0205320a22041e021d021802100f0d]⟩,⟨2,0x141fd93,0x110010001112,[.raw 2 0x35f7f57 27 0x1320201873a05391938012a6e24161d14180a170a140a1201a015]⟩,⟨2,0x1b9dd14,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13102013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15945.length) := [(10069,0,0),(19112,0,1),(19414,0,2),(19364,0,3),(20229,0,4),(19157,0,5),(19245,0,6),(19248,0,7),(19216,0,8),(19260,0,9),(19158,0,10),(19190,0,11),(19362,0,12),(9837,1,1),(19016,1,2),(19268,1,3),(19201,1,4),(19785,1,5),(19473,1,6),(19498,1,7),(19696,1,8),(19428,1,9),(19780,1,10),(19706,1,11),(19330,1,12),(0x2be73c7b,1,44),(0x4f23f76,1,50),(10286,2,2),(20346,2,3),(19255,2,4),(19012,2,5),(20165,2,6),(18918,2,7),(19221,2,8),(19918,2,9),(18880,2,10),(19004,2,11),(19328,2,12),(10097,3,3),(19163,3,4),(19160,3,5),(20157,3,6),(18848,3,7),(19303,3,8),(19884,3,9),(19084,3,10),(19168,3,11),(19150,3,12),(0x8493ad14,3,47),(10149,4,4),(19163,4,5),(18974,4,6),(19521,4,7),(19184,4,8),(19121,4,9),(19217,4,10),(19189,4,11),(19541,4,12),(9896,5,5),(19335,5,6),(19596,5,7),(19656,5,8),(19388,5,9),(19859,5,10),(19747,5,11),(19382,5,12),(10207,6,6),(18563,6,7),(19399,6,8),(19972,6,9),(19363,6,10),(19347,6,11),(18715,6,12),(10234,7,7),(19591,7,8),(19068,7,9),(19510,7,10),(19658,7,11),(20402,7,12),(9790,8,8),(19440,8,9),(19682,8,10),(19612,8,11),(19439,8,12),(9876,9,9),(19384,9,10),(19432,9,11),(19174,9,12),(9927,10,10),(19734,10,11),(19280,10,12),(9830,11,11),(19422,11,12),(10208,12,12),(0xb7c5c3,14,49),(0x6f40232,15,49),(0x64bf1b0,15,50),(0xe36f1db,16,50),(0xf28ffc8,20,50),(0x16784b71,24,35),(0x1ccce750,24,36),(0x186a630c,24,46),(0xd3e0c8b,24,52),(0x27c53cc,24,53),(0x2a84303,24,58),(0x2007bf96,29,35),(0x1bb386d4,29,50),(0xf6ecd27,29,52),(0x1169124,32,36),(0x116bedb,32,39),(0xa5db6c9,32,44),(0x12c8ea30,32,46),(0x4fe2041,32,50),(0x13c74272,32,55),(0x8b0a6ab,34,35),(0x12daf29d,34,36),(0x66e893a,34,39),(0x4d1843d,34,43),(0x1c7a7e8f,34,50),(0xba23f38,34,52),(0x4411f9d9,34,58),(0xb8f87d2b,35,36),(0x97926726,35,46),(0xb3c361ee,35,49),(0x70ed99b3,35,50),(0xa0cf1879,35,53),(0x1bfa298,35,57),(0x29216365,36,47),(0xc64ab51c,36,48),(0xe42d007a,36,54),(0xf0af8b6,37,49),(0x20b4ce8,38,46),(38711,39,39),(0x157a75e,39,44),(0x1247f53,39,48),(0x2d8568,39,53),(0x20f6854,39,54),(0x38fa3ad4,43,43),(0xf5a2637,43,58),(0x304f900,44,46),(0x3715c336,44,49),(0x258e66bd,45,49),(0x107e6013,46,47),(0x3bfe30e4,46,48),(0x17a780a0,46,52),(0x609272d,46,53),(0x5143da9,47,55),(0x14f8c7a2,48,50),(0x2f6f030a,48,53),(0x3210b9d,49,49),(0x61b4897c,49,50),(0x4be9e69d,49,53),(0x75404541,49,57),(0x507a0b21,50,54),(0x7174a2fe,50,58),(0x14a676ed,52,52),(0x1e5a0b4a,52,53),(0x210f46f8,52,54),(0x26d8b675,52,55),(0x99cb2f8,53,53),(0x47511eab,53,57),(0x24ff5bd4,55,55),(0xa33b748,57,58),(0x7379b345,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x487f2,![2,-10,40,36,-8,-14,39,-38,-8,21,-14,-13,-26]),(0x2ad83ac,![2,-3,-3,2,1,0,2,4,-1,0,1,-4,-3]),(0xaf37e2,![4,-4,-4,3,-1,0,-2,-3,-2,3,2,3,3]),(0x6c888,![8,-24,28,11,15,-22,-17,25,-12,-4,-31,-18,40]),(0x6fd114f,![1,-1,0,1,2,-1,0,-2,2,-4,1,0,0])]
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
theorem conclusion : AffineWireTree.Solves t15945 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15945

namespace W113Vega13.C00.N15946
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15946
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15946.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x21cf6b2dee937891066315c,0x1001010101112,[.raw 2 0x1f77757 25 0x53605340533053219311e2e01270a1a02160a123c15012f02]⟩,⟨2,0x12f1a6d17af5d11036465d02,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330132012c06]⟩,⟨2,0x1c41fc8df5965f8a69d08d2,0x1011021000011,[.raw 2 0x1d7dff5 25 0x12b020f360f350a320f2f0a2e052c14220420021d04181415]⟩,⟨2,0x2377556a3af6d157892af308,0x110201010001,[.raw 2 0x35fddfd 31 0x12f0237360a350a340a330532142e01270221101d0a1a0a1402110210411b]⟩,⟨2,0x9a5cdfe565c76945e7d2192,0x1000210101100,[.raw 2 0x1ff775f 22 0x13602012a01290128012701261421461d141a01af11]⟩,⟨2,0x1500c8e14b648922094d3a4,0x1001210101100,[.raw 2 0x1f7775f 10 0x136020904012f020104]⟩,⟨2,0x1cb8dab8341e1f201929857a,0x1000120101100,[.raw 2 0x1fdf75f 27 0x1360205350532052f052e052b0a230220041d0218020d0a070f17]⟩,⟨2,0x4251109f5c1097440b65f4a,0x100102111100,[.raw 2 0x37df55f 10 0x1330132012c06012b02]⟩,⟨2,0xadb5492bbab6a79653e036e,0x1001010100112,[.raw 2 0x1f777d7 26 0x3c363c341e303c2e012a3c220a1a0c1501911101330132012f06]⟩,⟨2,0x951968660f1c42ddff79112,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1300201330132012c06]⟩,⟨2,0x34b073b1f54d3e794abc79c,0x100101110200,[.raw 2 0x37dd5ff 8 0x12c020131020904]⟩,⟨2,0xb455f57261b578eccd0cc8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013302]⟩,⟨2,0x337d6c54cbd61997738d7ce,0x1011010001211,[.raw 2 0x1d77f75 8 0x131020904012c02]⟩,⟨2,0x188854a0ddfb8db6d0bfd4,0x100101211100,[.raw 2 0x37ddd5f 12 0x1330132012c06012b022204]⟩,⟨2,0x977922d0ccf8f7ad4989608,0x1011010200011,[.raw 2 0x1d77ff5 12 0x12b02220401330132012c06]⟩,⟨2,0x1051799910164604e03bb5c6,0x1101001010012,[.raw 2 0x177ddf7 29 0x134020f360a330f320531142f0f2e0a2b0a220420021c021802141419]⟩,⟨2,0x45f2cab464d5f9d96841a0e,0x110020001111,[.raw 2 0x35fff55 21 0x132020f360535052f052c0a2b1423061d04180a11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15946.length) := [(0x57bee068a88def60f270aa2,3,40),(0x87f48e9c756a12c21b077c,13,25),(0x77bd0ba8bf821096388aa02,13,50),(0x12f800caf4be64a9cee251d8,14,25),(0x425bf3bbb5dbf08f43fa94a,14,49),(0x2a7fea8ca47d268763a162de,14,50),(0x80dc059d883b40dd45e9d0,14,53),(0x226daf28cba8d05e9408152a,15,50),(0xeb44aa71c5366e2eadaa162,15,52),(0x1b12df65a4571ca2b2ca9358,15,54),(0x9a3f2188d6e1e9b5f6fcdfa,16,52),(0x4bcd81504ff9d97501f4c70,17,34),(0x25956eac1ba2415f34cfa18a,17,44),(0x11de0f2607cf3f6170efb7dc,18,24),(0x24e5584babf39e5e55fccde,18,53),(0x385adcb3be88b5ca0013fe8,19,52),(0x1f6f512495febb3daa9d440,20,39),(0x20d1241130847056ccd4468e,20,46),(0x5ef10f22f11c38824556e1ce,20,54),(0x51734452b00e0d909b81260,21,46),(0x3bd30e40f66f46f626266ca,21,50),(0x5c8c70a9a9f357f7cc4cb78,22,25),(0xa75a6fe9740967c91254da,22,46),(0x232f7492c75c005332183938,22,50),(0x9881808d41238d6ed79ff3c,23,29),(0xfac14ba73080b936040114,24,28),(0x9d1979c6faf0c2773d5968,24,39),(0x17000a0e9473c8ff5ebb4c,24,40),(0xfa36bf552e60dd785bf462e,24,51),(0xbbacf783c7ab9d224d02350,25,26),(0x1a8b54d8dbc05d9c4611d78,25,38),(0xd16c3f9e28dac56feebcfaa,25,48),(0x11d5eca9b005933ca6c7994,25,52),(0x26c20aef8682387411b89e4,26,26),(0x1eb9e94fb68ed818f1203648,26,35),(0x4208e322e872fcca8d8b9a6,26,50),(0x34d069848a13ab26309ca62,26,52),(0x1f4d14f59965b34e2b987c0c,26,53),(0x87742a0d162e1b475760834,27,29),(0xd508da6bc7ca942f250a68c,29,32),(0xb1b631020bdb643a1fffe,29,38),(0x3dda02d4f58aa618b9f4e26,29,39),(0x2a73dfd3a3e5480e742f9e6,29,40),(0x5761a62f883e40d5331e6a,29,42),(0x1ab2e8715df83f5aa2c2b3d4,30,32),(0x13e47485c1743fab983e82fc,31,35),(0xb14b428e98fe962dbe96eb4,31,49),(0x72ce87c3a2186c70cf76914,32,32),(0x33597b116796ccbb3af1fa2,32,44),(0x127ec77875d8bda3978bb380,32,46),(0x16bbfbb196e4bc033bd754c4,33,46),(0x12014332d2b5fb837157f06a,33,50),(0x5119ba1151b42350c8c2f56,35,38),(0xffb4e8d05b487783d8d6f8e,35,40),(0x8d7cf62928397c46dac4de6,35,42),(0x6b553e1bdc8c99443b8591b,38,46),(0x249938540058a2ee06cebb9,38,50),(0x3d44e5d43726afb9178dec2,38,53),(0xcca7f2bd2d740265d522b83,38,54),(0x743d6066d8484193a8d5e,39,39),(0x11a27828254131a36693346,39,43),(0x12fb359303705d26d92b6d1,39,51),(0x397d9233a7cfdf390fe0256,39,53),(0x33070c14cc32f15f73677a5,40,43),(0xa37d1e8be0d99306aa47bb6,40,47),(0x59074d893851855461e564f,40,49),(0xe695e59a381629533a8d8e,40,50),(0x1e8b16bf586c54a39606a59,40,53),(0x87b1d17521a79573567971d,41,46),(0x8e0307258744e54dc47c75,41,47),(0x2a63afed4b129d854a43b07,41,49),(0xf2b959a0453be0bd1ff8f4,41,51),(0x2b7c8bf20b1ca97b3b9ec1b,41,54),(0x50a683c1444dd2462ed8cdd,42,49),(0xb01ae5ecd4039567d2afd76,53,53)]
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
theorem conclusion : AffineWireTree.Solves t15946 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15946

namespace W113Vega13.C00.N15952
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15952
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15952.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1e68f4d6aa99ad941ae83a6c,0x1001010101112,[.raw 2 0x1f77757 27 0xa340f330a324131462e02270a23101a0418161202107817012f02]⟩,⟨2,0x6ac7efa93b2ae11421417196,0x110101010002,[.raw 2 0x35dddff 27 0x12f020a340f330a324131462e02270a23101a0418161202107817]⟩,⟨2,0x54c6de96dd3329189a8968e,0x110101020001,[.raw 2 0x35ddffd 12 0x12f02013801330132020108]⟩,⟨2,0x1fce05e7f1d973928e60a0fa,0x110101011002,[.raw 2 0x35ddd7f 38 0x1330132012f06323a7d3801af3502ac3401fa3103a92e032a0727321932183212461005a319]⟩,⟨2,0x110a060f2a19e47ab67a54c,0x110101020011,[.raw 2 0x35ddff5 12 0x12f02010401380133013206]⟩,⟨2,0x2b420ac739e0254550134afc,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330132012c06]⟩,⟨2,0xca8b6bb757dbce4d9fc13aa,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1300201330132012c06]⟩,⟨2,0x150f737bcec69b7f88c8ad4c,0x111001020011,[.raw 2 0x357dff5 12 0x13702013801330132022408]⟩,⟨2,0x14b0802140dd2b58ec3d722e,0x1000110121100,[.raw 2 0x1fd775f 12 0x13801330132022408013702]⟩,⟨2,0x3d632f0b90e9c6faadd812,0x1001010121100,[.raw 2 0x1f7775f 12 0x1380133013206012f020104]⟩,⟨2,0x1a3d63665371a4c684396306,0x110110201110,[.raw 2 0x35d7f57 26 0x5320a22041e021d021802100f0d013a0135013401330223020b]⟩,⟨2,0x3a128ffaed11904930a3bd46,0x1101001010012,[.raw 2 0x177ddf7 27 0x13402193a1436643532336932052e01280a24181e10180c177817]⟩,⟨2,0xf703bb97f24097c13816c2a,0x1010010001112,[.raw 2 0x1df7f57 12 0x131020133012f012e020b08]⟩,⟨2,0x11f8265985e31d164f0e17b0,0x1001021010001,[.raw 2 0x1f7ddfd 17 0x13a0205320a22041e021d021802100f0d]⟩,⟨2,0xfd85b5e821408b3cdcff5b4,0x1001001210001,[.raw 2 0x1f7ddfd 26 0x13a0135013401330223020b05320a22041e021d021802100f0d]⟩,⟨2,0x2500fd990d580849bf449f20,0x1001011010002,[.raw 2 0x1f75dff 29 0x13a0237350a3414334632052c02270a2464221021021d10125a016419]⟩,⟨2,0x30bee4761612653dc5c8fe1c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013302]⟩,⟨2,0x9b29f95af23868f38f32610,0x10110101102,[.raw 2 0x3dd775f 27 0x193a1436643532336932052e01280a24181e10180c177817013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15952.length) := [(0x2458703edb5bfbcf1111f3fc,1,39),(0x3fb20b2ec6f146a1fbfaa9548,1,52),(0x41a9c069aad37557b99bc14c,3,32),(0x1ec629db73899f8391b1922,3,38),(0x1c732c1d752cf1b1c975b92,3,40),(0x2bae7b32eb886e60f4bb776c,13,46),(0x44c4e21e95c64d599e51ac2e,13,50),(0x349ceee76a6fca8beb811744,15,49),(0x3a6dfcae3383950e97a2b5a8,15,50),(0x25e3f01717fe996118698f18,16,16),(0x4ae8175618e04fe79d86b0a0,16,34),(0x356f32e9431fdb93e797331a,16,53),(0x2d24e39543bd3814318195e,16,56),(0x110d9421c5d4f43363c145950,18,35),(0xa658a0f1d1a12dd0118dd8e4,18,54),(0xb2dd5ea8ea7f53730847da30,20,58),(0x40fbee8830fafadc3474f0aa,21,46),(0x94d98c1048ce546f27cc7a38,21,50),(0x1155023a3831dbe7df8fe3a0,22,35),(0x56122ff4fb2b29596e8aeef0,22,50),(0x465a401029a2951c5e060,24,24),(0x55b32da33007f854a2e7f4fe,24,44),(0x3abfd30f4735b73378bcde8e,24,49),(0x1452c24c2c9b2df4ce009ece,24,52),(0x188a68e5d4d6d035b937527e,24,56),(0x82a8014c9da06e2f87b33cf2,25,46),(0x2e20b68261ebfcc29b4cbe38,25,52),(0x498c2905db492ecb01931ea2,25,53),(0xbf2b9ec04f13bd96ac62fc20,25,58),(0x6145ce5ba6007859c0ed0bb6,26,50),(0x39a8b5fa6f8577b83d8b9526,26,52),(0xd82af65e24ccd1cf63ac551e,28,51),(0x1de99cafdeaab3ed6b8d9b894,29,36),(0x9a176f92e89609a992ef5ec,29,39),(0x14eaa4afe446c1ff4b0e4b28c,29,47),(0x21ad18e21f5e9a0e4d690a2,30,39),(0xf3ba764e6e5bfa34dcecf68c,30,50),(0x8b98ef6ade8c0540cab7a4a4,30,53),(0x3cbad99ec61ce8b2be7c298,30,58),(0x9e032a75d0c7bba2ede5850,31,32),(0x4e4b5078365a46cf59d49a4c,31,35),(0x4f305408451538b4aa37f096,31,55),(0x100b468b6c196fbe5362ad5a,32,39),(0x93923c0b16d41951d55dc954,32,44),(0x13985f960f9404d10ad5be41a,32,46),(0xbfcec3551d6adf875075842e,32,51),(0x31b612c37c6daa3aac0cd3dc,32,52),(0x5946b99e669c50556a982546,32,58),(0xebf1e3228ffd6238bed57c6,33,44),(0x74db46afce2f02d595b3abee,33,50),(0x8a2771a8e43cfaf28771978,35,39),(0x3b878d61f16a76c69fd56476,36,38),(0x9941a6b20ce0f2d0b2efc26,38,50),(0x3fd5d35df69e736321b3feb,38,58),(0xc9625383503aad620b0cab,39,39),(0x1c85e87bffb4d504f3173765,39,46),(0xdbc179a27bb33a1bf4214ac,39,51),(0x221ef0fa045b464929155312,39,54),(0xa468973ed84577fd4b6c5b8,40,50),(0x280289864e165957de13ad7,40,53),(0x3899475901efd628ac67921,40,58),(0xa99f0aaeec4638e2e40200,41,50),(0x558b6a880802cafc8418aae,41,53),(0x1b37558ef8e28e7c6978b0,42,49),(0xa85acfd3f117c6083999d727,43,43),(0x373cce2755523316793a89e,44,44),(0x77181cb732f92c9ed7badff1,44,52),(0x1257506ae000a5015b2e74c4,46,49),(0x11b077c408146d96ac1e034c4,46,54),(0xf83e9c556547fa911ce822fd,46,55),(0x154d664dfedb342141dbc33df,46,56),(0x7cf6d8eef2acdcafb2fa3e84,49,53),(0xb7235bb2d8da69ccae6e3355,49,56),(0xaa35fd4219d706d60a24afd4,52,56)]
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
theorem conclusion : AffineWireTree.Solves t15952 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15952

namespace W113Vega13.C00.N15953
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15953
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15953.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xa5f630e,0x1000110121100,[.raw 2 0x1fd775f 12 0x13801330132022408013702]⟩,⟨2,0x4add399,0x1021011000011,[.raw 2 0x1f75ff5 14 0x12b02013a013801330132012f0a]⟩,⟨2,0x4cf8efd,0x1001011020011,[.raw 2 0x1f75ff5 14 0x13902013a013801330132012f0a]⟩,⟨2,0x1382fcf,0x110101020001,[.raw 2 0x35ddffd 12 0x12f02013801330132020108]⟩,⟨2,0x3c25876,0x120101010001,[.raw 2 0x37dddfd 14 0x12f02013a013801330132012b0a]⟩,⟨2,0x2c2bb5b,0x110101010002,[.raw 2 0x35dddff 27 0x12f020a340f330a324131462e02270a23101a0418161202107817]⟩,⟨2,0x6419f6b,0x1010010001112,[.raw 2 0x1df7f57 12 0x131020133012f012e020b08]⟩,⟨2,0x2c128c,0x111001020011,[.raw 2 0x357dff5 12 0x13702013801330132022408]⟩,⟨2,0x21d9d7,0x1021010101110,[.raw 2 0x1f77757 14 0x13a013801330132012b0a012f02]⟩,⟨2,0x6f085c7,0x1001011010021,[.raw 2 0x1f75dfd 6 0x13902013a02]⟩,⟨2,0x42bcde0,0x1101001010012,[.raw 2 0x177ddf7 12 0x13402013501330132020708]⟩,⟨2,0x3b78c33,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,0x7afbff2,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013302]⟩,⟨2,0xc4ad18,0x110010001112,[.raw 2 0x35f7f57 31 0x13202643901fa35019634019633192f012a04290a190a1832172811039017]⟩,⟨2,0x228e80a,0x110100101120,[.raw 2 0x35df75f 6 0x13a02013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15953.length) := [(0xc08d4,0,0),(0x1814e3,0,1),(0x181258,0,2),(0x1812ee,0,3),(0x18100a,0,4),(0x1812b2,0,5),(0x1813c7,0,6),(0x1816ab,0,7),(0x181372,0,8),(0x18154e,0,9),(0x1814a6,0,10),(0x18109b,0,11),(0x18157e,0,12),(0xc0a81,1,1),(0x1811f1,1,2),(0x18156f,1,3),(0x1814bd,1,4),(0x181369,1,5),(0x181500,1,6),(0x1810d2,1,7),(0x180f05,1,8),(0x1814bb,1,9),(0x1811d1,1,10),(0x181474,1,11),(0x1813ed,1,12),(0xc0c6f,2,2),(0x1811be,2,3),(0x18177c,2,4),(0x181269,2,5),(0x180fa3,2,6),(0x1810b7,2,7),(0x181359,2,8),(0x180f78,2,9),(0x180e92,2,10),(0x181633,2,11),(0x1814b0,2,12),(0xc09dc,3,3),(0x1811a8,3,4),(0x1812b9,3,5),(0x1814a1,3,6),(0x181541,3,7),(0x18113d,3,8),(0x1815c6,3,9),(0x18138c,3,10),(0x18119f,3,11),(0x1815ee,3,12),(0x9a3fa0c8,3,36),(0x9d98199,3,39),(0x4e0aaa05,3,47),(0x9819733,3,51),(0x55b4376,3,53),(0xc098c,4,4),(0x181191,4,5),(0x1810a5,4,6),(0x181597,4,7),(0x181307,4,8),(0x1812bc,4,9),(0x181052,4,10),(0x1812fb,4,11),(0x18187c,4,12),(0xc0988,5,5),(0x181385,5,6),(0x18153a,5,7),(0x181413,5,8),(0x18140a,5,9),(0x18146a,5,10),(0x1811bf,5,11),(0x1813af,5,12),(0xc0b0d,6,6),(0x1814c6,6,7),(0x1811ab,6,8),(0x181657,6,9),(0x18158b,6,10),(0x181188,6,11),(0x181395,6,12),(0xe884cfb,6,50),(0xe95948b,6,58),(0xc0753,7,7),(0x18130a,7,8),(0x181239,7,9),(0x18140d,7,10),(0x181540,7,11),(0x180da7,7,12),(0x69e19fc7,7,46),(0xc0c8f,8,8),(0x181016,8,9),(0x1815e0,8,10),(0x181329,8,11),(0x180deb,8,12),(0xc0afe,9,9),(0x181440,9,10),(0x1812cd,9,11),(0x1812a6,9,12),(0xc0c19,10,10),(0x18116d,10,11),(0x180e8c,10,12),(0xc0993,11,11),(0x181719,11,12),(0xc0a08,12,12),(0x2a440c05,12,50),(0xca1a367,15,50),(0xfcf0ccf,16,46),(0x2b3da2c,18,34),(0xf69743c,18,35),(0x1b23821f,18,54),(0xca02809,18,58),(0xdffc46c,21,50),(0x9f51aa,23,35),(0x11f22a2f,23,50),(0x153170f7,24,35),(0x141e40,24,39),(0x2b4e2b2,24,44),(0x1cf5c3f2,24,49),(0xbe384f1,24,56),(0x102b910c,25,43),(0x3a6a400,25,46),(0x1f4b2b3,25,49),(0x6d3d723,25,50),(0x13835d15,25,52),(0xa4a82ac,25,53),(0x153e798c,29,43),(0x36ff37d,29,53),(0x3fa597b,30,46),(0x14a2a2db,30,53),(0x101d6c0,31,54),(0x19b0347e,31,58),(0x241666c,34,46),(0x1dbc0316,34,52),(0x15fd156b,35,36),(0x14c6dd98,35,46),(0x331f598,35,47),(0x176bb97d,35,49),(0x1345612e,35,53),(0x2973063,36,46),(0x186d4a4e,36,50),(0x6ac1ae85,36,56),(0x23ebed6,39,46),(0x30bfd15,39,49),(0xe39614,39,51),(0xf7c64c,39,52),(0x3d9853,39,55),(0x280d7b2,39,56),(0x4edf8cb,39,58),(0x15963fe,40,51),(0x68e1326,43,50),(0x6cf6bc2,43,52),(0x3533a06,43,54),(0x145f4632,43,58),(0xa7faccb,44,58),(0xca6c837,46,54),(0xe4778dd,46,56),(0x3915a912,47,58),(0x7fb206d5,49,50),(0xe1626c4,49,54),(0x3639f462,49,56),(0x15e68fdc,51,51),(0x19fe6b8f,51,53),(0x6345e2,52,52),(0xd8e73c0,52,54),(0x3e04f3dd,52,58),(0x1c5d846d,53,54),(0x1e20d51a,53,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3ba5aab,![2,-1,-3,-1,0,2,-4,0,0,-1,0,1,3]),(0x76d67,![12,-3,-40,7,-26,9,22,12,11,17,37,-19,-27]),(0x15b4a8,![25,-14,-9,17,26,13,7,-40,-9,-10,-5,21,-33]),(0x28a294a,![3,3,-2,-3,1,-4,1,-1,2,-1,-1,1,0]),(0xf606a,![7,25,-13,19,1,-1,18,-4,-40,24,-10,0,23])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t15953 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15953

namespace W113Vega13.C00.N15954
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15954
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15954.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x2b5a3bcfcb305656722e8,0x2011011000011,[.raw 2 0x3d75ff5 16 0x12b020139013801340133013202240c]⟩,⟨2,0x42173a7558e46975dbe6e,0x1021011000011,[.raw 2 0x1f75ff5 23 0x12b020f390a360a340a320a2414220c20021d06182313]⟩,⟨2,0x9ce1f2c596082392ce352,0x1000110121100,[.raw 2 0x1fd775f 12 0x13801330132022408013702]⟩,⟨2,0x63fe7551c1cc362759744,0x110101020011,[.raw 2 0x35ddff5 12 0x12f02010401380133013206]⟩,⟨2,0x268c8d00b2eec1df55a18,0x110101001211,[.raw 2 0x35ddf75 25 0xf390a340a330a31052e052c052b0221061f021d1415013802]⟩,⟨2,0x7bd98edf2fc3ca858be0,0x110101021011,[.raw 2 0x35ddf75 12 0x1330132012f020108013802]⟩,⟨2,0x431796c6ccc8bb4f6a1b4,0x1020110101100,[.raw 2 0x1fd775f 19 0x239013801330131012b02240207020f013702]⟩,⟨2,0x28ca27bfbbf4a5040a4c2,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013902]⟩,⟨2,0xec74e6a1ec5c2065556,0x2100100111100,[.raw 2 0x37df55f 16 0x139013801340133013202240c012b02]⟩,⟨2,0x308fbbe8aca4a9389c2ce,0x110011000211,[.raw 2 0x35f5ff5 23 0x12d020f3905380a340f330f31052e052c041d06181413]⟩,⟨2,0x4306dc0d5bf33bac6b610,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x134020139020704]⟩,⟨2,0x40cf84d968e64c19f5db6,0x2101001010011,[.raw 2 0x377ddf5 19 0x134020239013801330131012b02240207020f]⟩,⟨2,0x8e207cd3850bb4cd58cc,0x210110101100,[.raw 2 0x3dd775f 8 0x139020704013402]⟩,⟨2,0xaf8e7ad2d21ae3d4d6f2,0x1010010001112,[.raw 2 0x1df7f57 12 0x131020133012f012e020b08]⟩,⟨2,0x16dcc97c40c383e08600a,0x110101010002,[.raw 2 0x35dddff 27 0x12f0205390534053305321e311e2e0127081a021902180a123717]⟩,⟨2,0xaa348b09936a4029aacf0,0x1001010110200,[.raw 2 0x1f775ff 25 0x138020f390a340a330a31052e052c052b0221061f021d1415]⟩,⟨2,0x31b468538bf7636972c8,0x1101001010012,[.raw 2 0x177ddf7 25 0x1340205390a3505330f32052f052b021e0219041802170f15]⟩,⟨2,0x593087c301c8ff7e7f50e,0x210100101100,[.raw 2 0x3ddf75f 8 0x139020134020704]⟩,⟨2,0x114f3bce2b8aea6c98fc2,0x110010001112,[.raw 2 0x35f7f57 26 0x132024635463446332d2f012a0a19121812170815081301a015]⟩,⟨2,0x93ea7e08d9271bc7471d8,0x110100201100,[.raw 2 0x35dff5f 22 0x13902012a01290128012701261421141a461901af11]⟩,⟨2,0x186628a9c34267905d180,0x120010001111,[.raw 2 0x37f7f55 14 0x13202013901360133012c012b0a]⟩,⟨2,0x39445adb54cc270cbf09c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,0x4d757baf0418d18bc9880,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013302]⟩,⟨2,0x3625fab98fe975d0d09f6,0x2110010000111,[.raw 2 0x35f7fd5 16 0x139013801340132012b02240c013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15954.length) := [(0xcfbbb5760454d33feb474,1,18),(0x3e6db6b3f4cd0cd6e9168,3,40),(0xff53527c3dd5a74351cfa,13,49),(0x8cd5c5b91168231b71a40,13,52),(0x4c415c6850ca5349bfb1c,14,25),(0x9384d8757e99b142d0544,14,49),(0x2ba8078c1b30616b6bec96,15,57),(0xd248c450336b5bc7a6ee,16,44),(0xa3a6925eaf2352d974664,16,46),(0x1f31c8440af0efb6686ee8,16,49),(0x129c006f8649dbaeebc7c4,16,52),(0x4032495ebea0617a962d0,16,53),(0x62725b1dc3829e90ab94c,16,56),(0xa4d8ca5c4e9d475f13060,16,57),(0x224630ade4f0435392c4,17,25),(0x602f521aa1e23406ebd10,18,57),(0xe71ddc4fc9134a0502f00,19,52),(0x2a890203a7ff0ea212064,21,36),(0x466c17fadf36571f88ae4,21,50),(0x395902000382f56104c88,22,36),(0x60dcdf902b017298228b4,23,25),(0x3d59f3a0477104c6ed810,24,24),(0x15b9c103f96bd69b08e,24,39),(0x2da748d2d68e4f7917d0,24,40),(0x478d84c622786a74d5cac,24,43),(0x5f68867db3baf9ab71b9e,24,49),(0x2a7bc1feb8e91ab6b42f88,24,56),(0x1cc7f3bf370626a126498,25,33),(0xac8d326d19c4d03c5a02c,25,46),(0x1062bb5fe911771e015004,25,49),(0x190913c0f4cb8e7ec40432,25,51),(0x14a37e686d2292ca6c91b2,25,53),(0xa91b8c1c6dd994243f79c,26,52),(0x1c1f4509628afb228b06c,29,39),(0x1a9dcacd3bf27b51530de0,29,43),(0x25d90ad86b4b73afe8ca7c,29,47),(0xd0289dd5c255f9f84b3a8,29,51),(0x18ff7c7e86292fdfb29ac2,29,57),(0x9cc0a549218f7700fc124,30,31),(0x596dca7aac9cc229bb1de,30,44),(0xfbcddd916394872b5dd7a,30,46),(0xebfcbe689de2ebb5625ca,30,51),(0x10a567798b5af4259cbf26,30,53),(0x21de90d26ab5a1543dd884,31,35),(0x20ac9d848c5f19f572e040,31,49),(0x1f9443344c5356e3652908,32,36),(0x1359e01704dfcd67b6be08,32,52),(0x55327fed5dd55d68ebc24,33,50),(0xd37b6b6ab1d028fb92fd8,33,57),(0x1573892460970de582c852,36,53),(0x1bcd391190cc6b5b69f8,39,39),(0x327e4572c7b403468e449,39,44),(0x13d450bec09dd7c016dad,39,46),(0x3bc89512d1b70059d5e15,39,49),(0x2bf9fd0f242859b22028f,39,51),(0x8610a47252829d5dc526,39,52),(0x6808ff9a44f65d7ae772,40,46),(0x1fca02c0e71af6edb6a1a,40,49),(0x186883449f0f51b8bb9b2,40,51),(0x1aaf71218a029638198e,40,54),(0xe8460666f7dd35af00f4,40,57),(0x15958e3441876f427daae,41,46),(0x2d8ede67022ae84a8852,42,49),(0x24225113086e2ccf0eb4c,42,50),(0xcdf3262cc50f61dacd931,43,54),(0x103c5a4103d8aee2552f94,46,51),(0x12baf1555ec11eb9aaa9cc,49,56),(0x243d7d091b765d32ab23b9,52,52)]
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
theorem conclusion : AffineWireTree.Solves t15954 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15954

namespace W113Vega13.C00.N15959
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15959
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15959.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x11baf869e4e0218baa1e4eb178,0x110201010001,[.raw 2 0x35fddfd 29 0x12f020f380a3405330a31142e01270a24101802140213021014012d19]⟩,⟨2,0x577e6a6387b3c22cde931f5a,0x110101010002,[.raw 2 0x35dddff 23 0x12f02053805341e311e2e01270a23081a04180a123713]⟩,⟨2,0x418168a6276010d73f7dc6c3e,0x1001010110002,[.raw 2 0x1f775ff 31 0x13c022204053c2d381435053405320f310f2e01271421061f0c11040e5f19]⟩,⟨2,0x1b5831ea2a09a7d7d1ecf7032c,0x1001010210001,[.raw 2 0x1f77dfd 35 0x13c02220478383c35052e372c0a2778231c213420181a02190213021001e60102b61b]⟩,⟨2,0x2380028942962c93824113c,0x1001021010001,[.raw 2 0x1f7ddfd 17 0x13c0205320a22041e021d021802100f0d]⟩,⟨2,0xaadfc01ab456a458d63d4b0d8,0x112001010001,[.raw 2 0x35fddfd 29 0x13a020f380a3405330a31142e01270a24101802140213021014012d19]⟩,⟨2,0x71b94db8825f5e44e722d2194,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330132012c06]⟩,⟨2,0xc07f7186780be094dd7eb5b7a,0x110201001011,[.raw 2 0x35fdf75 34 0x1380201af3c193a048d367d354b344b2e04bf2c0e2a06271e1d03b818461008e519]⟩,⟨2,0x4827307b07924e05e36a013e6,0x1001010101112,[.raw 2 0x1f77757 23 0x53805341e311e2e01270a23081a04180a123713012f02]⟩,⟨2,0x462bdab6eee21a40d66f9836c,0x1001011010002,[.raw 2 0x1f75dff 33 0x13c024b382d352d32232e01962218210420041d021c0e160a131611141001aa1b]⟩,⟨2,0x4a064d4bb174eb6f5b2f72db8,0x1011010020011,[.raw 2 0x1d77ff5 10 0x1360201330132012c06]⟩,⟨2,0x185d8bfbe9ad95edb1e26f584,0x110101001112,[.raw 2 0x35ddf57 31 0x53c2d381435053405320f310f2e01271421061f0c11040e5f19013c022204]⟩,⟨2,0xb2833464f1564aa4989affc56,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1300201330132012c06]⟩,⟨2,0x107d2fe07b2d1cc224249a160,0x111012000011,[.raw 2 0x3577ff5 10 0x1390201330131012c06]⟩,⟨2,0x31dcf1f343c6f6fd6d9b8e05c,0x1001001210001,[.raw 2 0x1f7ddfd 26 0x13c0135013401330223020b05320a22041e021d021802100f0d]⟩,⟨2,0xb20ae538959f2d23de9c69f2e,0x1101001010012,[.raw 2 0x177ddf7 31 0x134020a3c14380536233514320f310f2e01280620081e02190e180217371b]⟩,⟨2,0x41e012761bbb8aa52f83aebdc,0x110010001112,[.raw 2 0x35f7f57 29 0x1320201823c1936019b3501823301260a2114170a1548130a1102cf15]⟩,⟨2,0x28eb5477e6c519d2d3c033cea,0x1000102111100,[.raw 2 0x1fdf55f 10 0x1330131012c06013902]⟩,⟨2,0x83526ad0a491b12ea6abd97fa,0x10110101102,[.raw 2 0x3dd775f 31 0xa3c14380536233514320f310f2e01280620081e02190e180217371b013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15959.length) := [(0x8c02c7f5fb0392ea2b3a374,13,46),(0x1637c4a0878faa95d0c7667bd0,13,52),(0x826d9fec0f98b966f33a0d530,15,18),(0x1470c1664c3510040ef2b3ea0,15,26),(0x2140c4ad7daca3db1ad0c4dfc,15,49),(0xbea3b585d17fcf5234a51f42e,15,50),(0x44898d7734debee79cc67f43c,16,16),(0xf1426a0beb51c04dbddba83ac,17,44),(0x185555325edb3dcf7993b36f98,18,54),(0xde1e65cea26b4f8b975a74d4a,19,44),(0x3368b9781dabfbc74d40e7008,19,52),(0x47d1182b2224bebcde84dc68c,20,24),(0x6ba5c35b73a33bf495c2e29da,20,49),(0x668f3523d8832cd8baabff53a,20,53),(0x16d0a2c6710a501f252419ecc,20,60),(0x337e59dea9f83d8ebc3ea9594,21,24),(0xad3c4d676291afe3361df9cc6,21,46),(0x6ff95d62d47ceac3370051ecc,21,50),(0x227653ce6d6d01b66e428f41e,22,49),(0x1035a5ac62e4350daef5f6cfc8,22,50),(0x3b7e999d6d99f9789d8ff5c2a,22,60),(0x583ea5260ca609f53996a79fc,23,24),(0x4dceabc25f4c46ac85dd61878,24,24),(0x38bcab9e746dbd3ea44d85dac,24,39),(0x807bbee26ba2fd753c3921d6,24,42),(0x1ca4350bb87d22f031e7d11c90,24,51),(0x1ddd263ddc09dc7b91bf00b5c,25,39),(0x942b02d94f616925c0d3e79b8,25,46),(0x3cccf5b8535399fe194ad35e,25,52),(0x32eb394fb384a71f17141f010,25,58),(0x65a8b119d3a335c2e8b7caae2,26,49),(0x7afd09755c7e627a259da028c,26,52),(0x165a06d5b447754ff732247e08,26,60),(0x1d6a6aac7485547bd3221d9da,29,39),(0x2040eea8fe394db9b368f2d28c,29,56),(0x27a9f21c54299c8b8d62bb7df6,29,60),(0x54d43b70635c096cacff397ee,30,39),(0xdf0dd699a3b425e34c1021154,30,53),(0x115f8de8190158a922e2d48da4,30,58),(0x18afacd7d7309953918dd3100c,31,49),(0xeba1dc41cc0f15218a371e76a,31,50),(0xfed7e725372f774769468a0ee,31,53),(0x80bbe0aca8ec99e4d69ca75f2,31,54),(0x1d936d0c4f90a9c7eb97cee9a2,31,58),(0x10ec31b8ed27a9638eb72facc,32,32),(0x2cfece9c4e1d65a9e0f610a6,32,39),(0x25cee00854b1e5a1b71e414318,32,44),(0x52e489f2d3cb2fbe900efb100,33,50),(0x3c9efa42a5a11ac66e80e36d2,33,53),(0x55f33ff8906c23cce6557c75e,34,38),(0x46ebbc9f8b01ab4913f21f692,34,40),(0x28d31a1c21245a410ba66effe,35,40),(0x34629cc9cfe73481ed5e9c994,35,41),(0x363f0c68f0b4a4a2dd0741f58,36,39),(0x163810549a7dd1314d454aa0,38,46),(0x1a70bc9a10ae049d45360fe5c,38,53),(0x4229c0488a797f7a7409046a6,38,56),(0x208e1a7ece0eb88dbd1f876b,39,39),(0x9812cefde320f6326047d713,39,44),(0x6c005b067f144c6b1bb718ab,39,54),(0xb4f5ddcdd035e7baac35edd1,40,49),(0x403b90b8661bd53e36c9cbab1,40,50),(0x1815d5e16dc60c7026a688326,40,53),(0x6c30157171de13fd470559df,40,56),(0x9a282ed6d9c6edc9ab9c3756,40,58),(0x86604c554929a1cb4f980fc62,40,60),(0x23e262d915e1522a7de0813e4,41,46),(0x2f6fd434b802a6c87b4955528,41,52),(0x46710417d35b9383bfff6f2f1,41,53),(0x675827d50db4435dfa1dc68c7,41,56),(0x22428173bf49b7a56f104f7ce,42,50),(0x5d1643ca046c3954512dd68d2,42,54),(0x6fa44a72e5376bde1ca499de2,42,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 123
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t15959 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15959

namespace W113Vega13.C00.N15960
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15960
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15960.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x27ed9,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330132012c06]⟩,⟨2,0x1de65,0x111012000011,[.raw 2 0x3577ff5 10 0x1390201330131012c06]⟩,⟨2,28137,0x1000102111100,[.raw 2 0x1fdf55f 10 0x1330131012c06013902]⟩,⟨2,0x2d3c1,0x1001011010021,[.raw 2 0x1f75dfd 6 0x13b02013c02]⟩,⟨2,82245,0x110201001011,[.raw 2 0x35fdf75 21 0x1380205390536053505340a2c052b081802100f11]⟩,⟨2,95736,0x110101010002,[.raw 2 0x35dddff 23 0x12f02053805341e311e2e01270a23081a04180a123713]⟩,⟨2,40099,0x110201010001,[.raw 2 0x35fddfd 29 0x12f020a3c053b0f380a340a310f2e01270a2402191018021402132819]⟩,⟨2,4330,0x1000100111102,[.raw 2 0x1fdf55f 25 0x4350534053305320231012f012c0624042302180515013902]⟩,⟨2,37100,0x110100101120,[.raw 2 0x35df75f 6 0x13c02013b02]⟩,⟨2,41912,0x10110101102,[.raw 2 0x3dd775f 23 0x5380a350a32052f052b0a23021e061802170f13013402]⟩,⟨2,0x309ea,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15960.length) := [(4244,0,0),(8846,0,1),(8815,0,2),(8788,0,3),(8375,0,4),(8711,0,5),(8512,0,6),(8804,0,7),(8854,0,8),(8485,0,9),(8722,0,10),(8668,0,11),(8774,0,12),(4119,1,1),(8467,1,2),(8604,1,3),(9023,1,4),(8507,1,5),(8754,1,6),(8650,1,7),(8618,1,8),(8839,1,9),(8816,1,10),(8488,1,11),(8520,1,12),(4263,2,2),(8407,2,3),(8934,2,4),(8556,2,5),(8809,2,6),(8631,2,7),(8517,2,8),(8864,2,9),(8693,2,10),(8629,2,11),(8565,2,12),(3849,3,3),(8941,3,4),(8439,3,5),(9044,3,6),(8710,3,7),(8334,3,8),(9169,3,9),(8694,3,10),(8800,3,11),(8664,3,12),(0x9ee8c,3,53),(0x694eb,3,58),(4082,4,4),(8768,4,5),(8405,4,6),(8867,4,7),(9027,4,8),(8316,4,9),(8709,4,10),(8689,4,11),(8801,4,12),(4268,5,5),(8733,5,6),(8749,5,7),(8691,5,8),(8784,5,9),(8809,5,10),(8595,5,11),(8611,5,12),(4264,6,6),(8746,6,7),(8914,6,8),(8441,6,9),(8724,6,10),(8614,6,11),(8712,6,12),(4248,7,7),(8444,7,8),(8727,7,9),(8490,7,10),(8724,7,11),(8660,7,12),(0xc0553,7,53),(4116,8,8),(8985,8,9),(8462,8,10),(8830,8,11),(8608,8,12),(4152,9,9),(8695,9,10),(8631,9,11),(8737,9,12),(4211,10,10),(8826,10,11),(8688,10,12),(4270,11,11),(8598,11,12),(0xc6e66,11,53),(4312,12,12),(18736,13,46),(41939,14,54),(6669,15,46),(0x1e403,16,46),(0x40a52,16,49),(0x3aa7f,18,54),(0x5beef,18,60),(0x306f7,23,60),(0x1e6c2,24,35),(42844,24,50),(0x5b5d8,24,58),(0x3daea,25,58),(0x601b5,30,46),(0x40916,32,56),(0xf35cb,34,49),(0x5ceff,34,50),(0x8c7f1,34,56),(0x22af0,35,44),(0xdb808,35,46),(0x1371ba,35,49),(0xc696d,35,52),(0x96d8a,35,53),(0xf6803,35,56),(0xfbd45,35,58),(0x36b16,35,59),(0xfdc4d,36,43),(0x14b937,36,52),(0x1395c5,36,53),(0x31fa3c,36,54),(0x64080,36,58),(11175,39,50),(7667,39,54),(45640,39,56),(53091,39,60),(0x26678,44,46),(0xbdadf,44,49),(0x377d1,44,52),(0x99f0f,44,53),(0xf8627,44,55),(0xb396e,44,56),(0x10e5b9,44,58),(0x23eb50,44,60),(33903,45,54),(0x4470b,46,47),(0x6e712,46,50),(0x5539f,46,54),(0xd852c,46,57),(0x33f3b,47,51),(0x14950e,47,56),(0xd2d3d,49,50),(48785,49,52),(0x12ba05,49,54),(0x835ae,49,57),(0x98038,49,58),(0x159b5a,49,60),(0x5f9e1,50,51),(0x1401cc,50,52),(0x871d5,50,53),(0x10eb15,50,54),(0x1fa784,50,56),(15396,50,60),(0x2735a,51,58),(0x119717,52,52),(0x4ed36,52,54),(0x4e4da,53,56),(0x8119d,53,59),(0x1d1b78,54,57),(0x203f5,54,59),(0x1ac1f,56,56),(0xf141f,56,57),(0xa6480,56,58),(0x1a506,56,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(66439,![2,-1,-4,-1,-1,3,-4,0,0,-1,1,2,2]),(488,![16,-14,0,40,23,13,-5,-21,-17,-3,-15,-4,-10]),(146,![4,-40,-11,9,11,-20,-6,15,25,-1,33,-28,-13]),(1034,![17,-16,-18,-40,31,-10,20,-7,-28,30,-3,4,-6])]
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
theorem conclusion : AffineWireTree.Solves t15960 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15960

namespace W113Vega13.C00.N15961
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15961
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15961.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x5cedf5255b6698da4a48,0x1021011000011,[.raw 2 0x1f75ff5 23 0x12b020f3b0a360a340a320a2414220c20021d06182313]⟩,⟨2,0xf71eda22dd33cf54256,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x4ec7d3af91f3c0667d0,0x120100111100,[.raw 2 0x37df55f 23 0xf3b0a360a340a320a2414220c20021d06182313012b02]⟩,⟨2,0x15f27cc11c99498e97da,0x1201011010011,[.raw 2 0x1f75df5 8 0x134020704013b02]⟩,⟨2,0x32db89f39e3313f49334,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013b02]⟩,⟨2,0x34784547f53eb37e261c,0x210110101100,[.raw 2 0x3dd775f 8 0x13b020704013402]⟩,⟨2,0x2d47ce646722ff89d0ce,0x110100201100,[.raw 2 0x35dff5f 22 0x13b02012a01290128012701261421141a461901af11]⟩,⟨2,0x4f87f81c9a33432de770,0x110201001011,[.raw 2 0x35fdf75 25 0x13802013b023601340130012e032c012b0125022402180515]⟩,⟨2,0x24bb506086ec46a42eba,0x1020100111100,[.raw 2 0x1fdf55f 14 0x13b013601330131012c0a013902]⟩,⟨2,0x379823bc7c899054ac4,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13402013b020704]⟩,⟨2,0x34212a8bcf9335d9a7a8,0x110201010001,[.raw 2 0x35fddfd 29 0x12f020f380a3405330a31142e01270a24101802140213021014012d19]⟩,⟨2,0x78cefd6e7abf83e1818,0x210100101100,[.raw 2 0x3ddf75f 8 0x13b020134020704]⟩,⟨2,0x1d2a3ab36978b9bf5f42,0x110101001012,[.raw 2 0x35ddf77 21 0x13802053505340532052f0a2302190618020e0a11]⟩,⟨2,0x53aca2a3e6289237f90,0x10110101102,[.raw 2 0x3dd775f 29 0xa3b0a3905380f350a320a31052f0220021e0419081804171919013402]⟩,⟨2,0xea0bd21331f716aa0bc,0x1011010020011,[.raw 2 0x1d77ff5 8 0x13602012c020304]⟩,⟨2,0xe2e24af75ea84cc1a10,0x1000100111102,[.raw 2 0x1fdf55f 23 0x43505340231012f012c0624042302180a030513013902]⟩,⟨2,0x2caba20974278c484742,0x110010001112,[.raw 2 0x35f7f57 28 0x1320246353234463314302d2f012a12190a1812170813081101a017]⟩,⟨2,0xfe0be2b98ca4d4e0734,0x1001010110102,[.raw 2 0x1f775df 21 0x53505340532052f0a2302190618020e0a11013802]⟩,⟨2,0x14df47634484d98a9b8e,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,0x22a29bef8bb4298c73be,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15961.length) := [(0x1dd74a55384671ed70a4,13,46),(0x15d1db4d6596871ac951a,13,49),(0xfe32b6de784883af70b6,15,59),(0xb9b376876f9069091936,16,49),(0x2b3a76182a9e54713700,16,52),(0x3a79ee302ad5ed4378b0,18,54),(0x484d95cec58061674354,19,52),(0x50aa80987fc0b6ef2bde,20,44),(0x23ef481982aaafeb27e6,21,44),(0x6be71739d87f9004f042,21,52),(0x4a1742bc673ae5c183b4,22,36),(0x16806f35e8a6a7b1b9cc,22,44),(0xae55b93e1677290ebf02,22,50),(0x9c9ac7aa3ebae74ed2c2,23,54),(0x86d8d6cc7fd43a116854,24,35),(0x1c4ce26bb246fc3e9cc,24,38),(0xf295a9f8ddf67f57188,24,39),(0x1c7fcbb2a2f924b3064,24,40),(0xa5f5eeb57a93e85ffe60,24,54),(0x70db3cf0865b304ff016,24,58),(0x3ba3bb0b50caacdd44c0,24,59),(0x912d249efec19268324,25,25),(0xc2adeecad3f9f8aeac7c,25,46),(0xa337e3179de0b2dd0e26,25,51),(0xf62cadeb627206924fe0,25,53),(0x5ddbe666cdb34bc2dec4,26,36),(0x240b3b367ce69162010c,28,50),(0x9c01ee6491f779fc2a94,28,56),(0x9e0d9a53d38fb0c17ca,29,39),(0xc8eef582bd19989e6728,29,43),(0x13062913493ff6ee59aec,29,45),(0x3cf99e253ed6140eb1cc,29,47),(0x619c221043b7d9f4c612,29,52),(0x8dae34e6db8be8d4a506,29,56),(0x6224c5a814530b51263a,30,46),(0x21ba9ef7e1463118d78,30,56),(0x12f904fefc1286947a24,30,59),(0x2e551d0537960e7c078c,31,58),(0x5ff693e559bbd82c0c32,31,59),(0x12751a411be8788bac0fe,32,44),(0x73176682a832932788,32,50),(0x8b2d1d7f3197700efa72,32,56),(0x2644330eca9f5c001b5e,32,59),(0x5818cfbcb35f78aeaaa,33,50),(0x1619eba3743656d3d50c8,34,36),(0x1594cf8f2105c5a03fe4,36,41),(0x31a26f2b578360fceee2,36,53),(0x1022721717227a8aca18,38,46),(0x36919f9362b24144b73,38,58),(0xc3020e67da573481fa,39,39),(0x12d26b497aa5085a8991,39,43),(0xe689b33c8487dbd8c,39,44),(0x13eea8469b884d72bba6,39,46),(0xd181ef48ceaacc50c81,39,49),(0x6d8e6080771ce81c3ff,39,52),(0x25f0ad6a255f3203540,40,54),(0x4604f5e65ec26faf584,40,58),(0x39693aab291609df6d0,42,52),(0x6579ad16efc94e1bf152,43,43),(0x1c09614b0fe0556a05c9,43,46),(0xf2a0a7c2d5df56cd73f,44,52),(0x588a2d0c16f9803937c4,44,55),(0x2041ebbdabafc76c0d959,45,46),(0x25ae8e032143e85238275,45,49),(0xbcab3e0a002091c16bd9,46,47),(0x52be6ccef3fcd75973aa,46,49),(0x2bec6f728fdaefa29d7a,47,59),(0x3a4941a22a1234f1e9c9,50,53),(0x28927a753c823b03d1090,52,52),(0x51f9a5f879844f877706,56,59),(0xb8462c2d10bd8599a42,57,58),(0x421ece7022916b6d6276,58,58)]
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
theorem conclusion : AffineWireTree.Solves t15961 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15961

namespace W113Vega13.C00.N15965
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15965
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15965.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x7351769327052f9dbdb8,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013b013a012c06]⟩,⟨2,0x31db4ebdb8c73d7ccc20,0x110201010001,[.raw 2 0x35fddfd 27 0x12f02193a0f380f340f2e0127021d021b041a0e18081402124117]⟩,⟨2,0x2f30ee826b82caaf7500,0x110101010002,[.raw 2 0x35dddff 27 0x12f020a3b0f3a0a343c31412e02270a23101a0418021616127817]⟩,⟨2,0x1f77e6d1136f37ae3bf8,0x1101001010012,[.raw 2 0x177ddf7 32 0x134024b3d6e38053601f03501c83206281020221e1c196a181617101602e819]⟩,⟨2,0x5b2ca950bb2ddfcc5880,0x111012000011,[.raw 2 0x3577ff5 10 0x1390201330131012c06]⟩,⟨2,0x1a196055f60bf1d3eea0,0x1110010001112,[.raw 2 0x15f7f57 12 0x132020c040133012f012e06]⟩,⟨2,0x53f7f47e43694cfbe70,0x1010010001112,[.raw 2 0x1df7f57 23 0x131020a3905330a2f0a2e0a2c0a22021d021806121913]⟩,⟨2,0xba64b346ebd3423acc8,0x1011010020011,[.raw 2 0x1d77ff5 10 0x13602013b013a012c06]⟩,⟨2,0x27318d9708be93b4af48,0x110201001011,[.raw 2 0x35fdf75 23 0x13802013a01390236013501340130032c012502180513]⟩,⟨2,0x155e930065f6d97f7690,0x10110101102,[.raw 2 0x3dd775f 32 0x4b3d6e38053601f03501c83206281020221e1c196a181617101602e819013402]⟩,⟨2,0x15ce9deef6a7f5176600,0x1001011010012,[.raw 2 0x1f75df7 25 0x13c02053b0a3814350a320a230418021202110210140b1915]⟩,⟨2,0x2a7a4d51eaee8f6e4140,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013302]⟩,⟨2,0x559c3e57d04ed6d6760,0x110010001112,[.raw 2 0x35f7f57 31 0x1320201e13c01fa351934019633192f012a04290a190a1832122811039017]⟩,⟨2,0x2211d68bc2319ecd7450,0x1001210101110,[.raw 2 0x1f77757 27 0x193a0f380f340f2e0127021d021b041a0e18081402124117012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15965.length) := [(0x2d452832881eba20fc50,13,46),(0xcc1286d1a32d62b90d56,13,50),(0x764dac716960a726c4a8,13,61),(0xa336c2874ab725f525f8,14,58),(0x93c10988b8974e8c0f98,16,58),(0x44d7de14554e65e08040,16,61),(0xa35ad27a48343dd7d200,17,35),(0x17fc939793503ec020a90,18,35),(0x6b263efffba493218ff0,18,56),(0x23dea06223ddeaa45330,20,44),(0x47615c8e31b876264992,22,50),(0x2f9827fce9a5275dbd60,22,58),(0x32e889b28d0b2c05f9d0,22,61),(0x7b866495bcb7c96fbe0,24,24),(0x3f0b5b9d43ca04769e8,24,39),(0xa11224e1b052d87f50,25,39),(0xf12c15b24e5fe9d5d90,25,46),(0x382d1b58cddb3ee4df48,25,50),(0x1197ad0b73465dd138758,25,53),(0x7b6fcd8ee072f10df598,25,57),(0x8df8f76c7a192ba54fc,26,50),(0x6623f29a50453cb40058,29,52),(0x34829b236fdee76fcda8,29,58),(0x204fb6cf8763e2678068,29,60),(0x14834d7868b459b71690,29,61),(0xc18aabbab6fe624803d0,30,46),(0x3a4f1dcc171b2fff4e50,31,56),(0xf63275ce4daf95894ec8,32,44),(0x157dcf3c253de33d9bb0,32,46),(0xa9e310b217b445beb55c,32,50),(0x177a4c93d71c5ce57dc88,32,56),(0x6a36ffb595ab8426036,33,50),(0x105d86b3550bc49a4ec0,34,39),(0x7e7437c1a5eabb7c278,34,40),(0xedd38422d2cb463daed0,35,35),(0x46df924b7376871b808,35,39),(0x1817c7b68482e6dae6980,35,49),(0x10a270f28195497166ac,38,46),(0xa4757573f4338b989c0,39,47),(0x66ea7cbb4c332b03cd0,39,56),(0x165689ab7e1ade14b658,39,58),(0x1acfb6525108cb45c11c,39,61),(0x36293d52af0391e38108,40,54),(0x11074ba72e915d2b0b9c,40,56),(0x2af2c93e304bd8afd34,40,61),(0xa140df2aac52e89dc28,42,56),(0x55c9a7da61cb477f4354,43,47),(0x13b07347667597126427c,44,49),(0x1ffce90656f8b0bba63d4,44,53),(0x34941c117960f9ed8cc78,44,55),(0x17c792ff22601c335e7c,44,56),(0x6c1dff4adb400b13419c,44,59),(0x1aebf63eeb3fb654f0e8,46,57),(0x1795f71620fcf59fb2c60,46,60),(0x20da8128e65e4b6871a78,47,53),(0x864ad8451fa1faee6420,47,56),(0x10500af982bd6b005d628,48,58),(0x1a6dbe2f855f2febf7501,49,50),(0x41d44731fa29a6f97348,49,52),(0x12b193eb1ac5ccf5b003c,50,50),(0x2e47f5c5dda712253e650,50,53),(0x758899fb4d80d59dbe26,50,54),(0x1108065283b7cdafcb4a1,50,55),(0xd7330df2b8b4c926e98,51,51),(0x241b6d452fba8bd37944c,52,52),(0x151a43acd7c9b0cf3bd1c,52,54),(0xf76b2281fddbce4e3cd4,52,58),(0x93724287d5475f2c76d4,53,58),(0x133c8a3f73166b7efec4,53,60),(0x1718dcd0b16061d5deb04,54,57),(0x31cc35facfbf5de8c8eac,54,58),(0x14a0a8514578bea33ec0,54,60),(0x2f89d574eb34c5be0119c,54,61),(0x216a52db7b523a14a1a10,55,58),(0x4d1728e915ac263aef4,55,61),(0x22509b143772afdd75e0,56,56),(0x10d9d237b9416e92e8450,57,57),(0x10f394d3e84d85b0048ac,59,61)]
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
theorem conclusion : AffineWireTree.Solves t15965 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15965

namespace W113Vega13.C00.N15966
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15966
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15966.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x52d51c752d1d28a17488,0x211011000011,[.raw 2 0x3d75ff5 10 0x13902013d0131012c06]⟩,⟨2,0x15c5439caedf27616d252,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013b013a012c06]⟩,⟨2,0x94633ea65fbb78e2b91a,0x110101010002,[.raw 2 0x35dddff 32 0x12f02053d0f3b143a0f340533019631019b2e052714232a1a06183412029819]⟩,⟨2,0x98994c8d281a9472a80,0x110010001112,[.raw 2 0x35f7f57 31 0x1320201e13c01fa351934019633192f012a04290a190a1832122811039017]⟩,⟨2,0xa158f386acf778ffc336,0x1010010001112,[.raw 2 0x1df7f57 23 0x13102053d053905330a2f232e1e2c01280a1d0c124113]⟩,⟨2,0xbdb98f91320c8ad2b1d6,0x2100100111100,[.raw 2 0x37df55f 10 0x13d0131012c06012b02]⟩,⟨2,0x6e394b5b382289163e82,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13d0131012c06013902]⟩,⟨2,0x816b87c6b5494d873e12,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013302]⟩,⟨2,0x162abdeaedad7808a056,0x1101001010012,[.raw 2 0x177ddf7 25 0x13402053905380a3505320531052f0a23021e061802170f15]⟩,⟨2,0x931523f63522c7b77b3c,0x110201010001,[.raw 2 0x35fddfd 27 0x12f02193a0f380f340f2e0127021d021b041a0e18081402124117]⟩,⟨2,0x923d905dbdd3f6e402a6,0x1001011010012,[.raw 2 0x1f75df7 24 0x13c02193d7335733201270a20081c1c120811081001a013]⟩,⟨2,0x366df68533b883690422,0x110101001012,[.raw 2 0x35ddf77 21 0x13802053505340532052f0a2302190618020e0a11]⟩,⟨2,0x1542923e0e096d679a90,0x210010001111,[.raw 2 0x3df7f55 10 0x13202013d012c012b06]⟩,⟨2,0x53a7f89183dcb6a4494e,0x1001210101110,[.raw 2 0x1f77757 27 0x193a0f380f340f2e0127021d021b041a0e18081402124117012f02]⟩,⟨2,0x38f11bdf10e3ba2c108,0x10110101102,[.raw 2 0x3dd775f 25 0x53905380a3505320531052f0a23021e061802170f15013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15966.length) := [(0x201cc1057ed0bb2260d3a,13,46),(0x761abecfc32482da0a78,14,50),(0x7e95ae075807dfec4fd8,14,58),(0x15ea9bdd7aecf80203bca,15,50),(0x31130ed3ff19ef20aace,15,56),(0xb03815aa597514371532,16,49),(0x1222d2e1b8eba9c83e2ec,16,58),(0x24ba5238ee633a09afee8,17,35),(0xd8923afeb4b7824cb0c4,17,58),(0x42f28df5d858ebb2a3ba,18,61),(0xc3a398703a3edbda65e6,19,58),(0x1ae2a0791427043a0e8ae,20,44),(0x846c7b299503fd26bde0,20,58),(0x19384f479f6b9554e588,21,35),(0x15c0b959446a31e64252c,22,35),(0x24faed639ce99ac7155f0,23,35),(0xbf0f6d5b7e1f8ed6f0a6,23,54),(0x5fa4c28057fd89418b8,24,39),(0x1804c9573d88d85b13ed4,24,56),(0x1edc05451e2602a65fcd0,24,57),(0x26f9e345116008d3a3926,24,61),(0x597d2e5f1a77f2c4874c,25,25),(0x2d582fc75408889834eaa,25,53),(0xf411938d190e84d20a28,26,35),(0x21b87bbe5cacaccc17b06,28,56),(0x33bc0a6b95b128a7acfcc,29,44),(0x840b508d96430d083f82,29,46),(0x74e7108b8855d4d6227a,29,56),(0x417d427507423fa80491e,29,57),(0x2a8fcb491f8583fad018c,29,58),(0x10b310a63672913c8c50,29,60),(0x146a8c6a63acd23761a96,30,46),(0x46f1866adebabb0de9c6,30,49),(0x19d516fa421b9a70de2c,30,53),(0x42d6517888a29f380f6a,31,50),(0xb6d43ff27dfca45cc0ec,32,35),(0x5e0cc8e3a8d200ae044,32,39),(0x2937ef06e6b29d72ba20c,32,44),(0x433d313de9a416baac1f4,32,56),(0x9b37d8a1f73c3e268a08,33,50),(0x140186302f3d151f28908,35,49),(0x391b5ada0766e7e2ae1d,38,46),(0x7200f6b1a3bd18ccc1f,38,56),(0x18c3b74d52cc350bfcb,39,39),(0x4526ab5b2ee7aff6e77,39,44),(0x15d1125d2a29cae10cad,39,46),(0x15fdb6f29647e6f2dff6,39,49),(0x148b22f61f2d8f791c71,39,51),(0x27ec26056e43443e5429,39,60),(0x498a8fe0187ed4c88dc,40,46),(0x25534728a68832f6d16,40,50),(0x5e027e321f757ec10164,40,54),(0x24fa3c518c603952710f,40,56),(0x40a5ced2970ce50d5682,42,50),(0x1deb599b01401d76005a,44,52),(0x4cb29708a5efa44d3d90c,44,53),(0x6b8fa6a4aae605e4d0004,44,61),(0x7754d407c7873feed320,46,54),(0x1d66da9ccf2c423880441,47,47),(0x1c685a4dbef5531be6f51,47,53),(0x5a62cff10d0017b64622c,47,61),(0x2485055eb3c1d50c9d68e,48,50),(0x46dec6e4ccf92ecf7e005,48,58),(0x879766e71241c10f4060,49,50),(0x1650a4be690dd30a19064,50,50),(0x7374e295313a9250cb3,50,53),(0x765bed6c30b891fc26b62,52,52),(0x216f5f6020c41cc730bfb,52,58),(0x13c409ac892ff20c09854,52,61),(0x4fa7e50d02a4982cc7a6,53,56),(0x20b00c8e3aa27d600b2e,53,61),(0x19d8ba00446cbf40d3fec,54,57),(0x478eb01cfdd75e17d5af5,54,58),(0x12255edd8577b1e36facb,54,60),(0xec508faf3738b383c76f,57,60),(0x2ac32920548a78ca1bd97,58,61),(0x2428e7a42c64b290b3b7b,61,61)]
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
theorem conclusion : AffineWireTree.Solves t15966 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15966

namespace W113Vega13.C00.N15967
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15967
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15967.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x3baec6d8664620477211a2,0x1021011000011,[.raw 2 0x1f75ff5 23 0x12b020f3c0a360a340a320a2414220c20021d06182313]⟩,⟨2,0xd8da67c811ae539723198,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330132012c06]⟩,⟨2,0x2ce6687c23c43a96f3452a,0x210110101100,[.raw 2 0x3dd775f 8 0x13c020704013402]⟩,⟨2,0xa6e6ae2e1b39112793426,0x120100111100,[.raw 2 0x37df55f 23 0xf3c0a360a340a320a2414220c20021d06182313012b02]⟩,⟨2,0x1d8b0772a70cbbdaaec56,0x1021011010011,[.raw 2 0x1f75df5 19 0x5360a2b0221022002190218020d0f0f013c02]⟩,⟨2,0x22a5ab1f3f2f7b8efe189c,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013c02]⟩,⟨2,0xa420f13a82631c54f3cb8,0x1201011010011,[.raw 2 0x1f75df5 8 0x134020704013c02]⟩,⟨2,0x14ade7a3104f3991536f2a,0x110101010002,[.raw 2 0x35dddff 29 0x12f02053a0a340a330a323c31412e02270a23101a0418021616127819]⟩,⟨2,0x8a9e49d89a985dba22330,0x110201010001,[.raw 2 0x35fddfd 25 0x12f02143a14380f340f2e0127021b041a1018081402134115]⟩,⟨2,0xca1b7fb0d8a8e5b93cfa0,0x1020100111100,[.raw 2 0x1fdf55f 14 0x13c013601330131012c0a013902]⟩,⟨2,0x20631eb965e6f8db87fd8,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13402013c020704]⟩,⟨2,0x2eb9af8e7bae498ecf7e3e,0x110201001011,[.raw 2 0x35fdf75 23 0x13802013a01390236013501340130032c012502180513]⟩,⟨2,0xf65f7c3bab8b384138ee6,0x110101001012,[.raw 2 0x35ddf77 21 0x13802053505340532052f0a2302190618020e0a11]⟩,⟨2,0x1ffbb08d1312b77cafc53c,0x110100201100,[.raw 2 0x35dff5f 22 0x13c02012a01290128012701261421141a461901af11]⟩,⟨2,0x1aa440eeb2a85ae61fa42,0x1011010020011,[.raw 2 0x1d77ff5 10 0x1360201330132012c06]⟩,⟨2,0x2b591d9235a4ce86057e,0x10110101102,[.raw 2 0x3dd775f 29 0xf3c053b05381935193205310a2f0a2b061e06190c1806172819013402]⟩,⟨2,0x11c1b179b992bc59219cdc,0x1000100111102,[.raw 2 0x1fdf55f 23 0x13b0238023503340231012c0424042302180313013902]⟩,⟨2,0x8a7e5b2e4e9f492a1a646,0x110010001211,[.raw 2 0x35f7f75 10 0x1320201330130012c06]⟩,⟨2,0x21bec4b23bd3b3838f938a,0x110010001112,[.raw 2 0x35f7f57 28 0x1320246353234463314302d2f012a12190a1812170813081101a017]⟩,⟨2,0x10715b63440638f48af2ac,0x1001010110102,[.raw 2 0x1f775df 21 0x53505340532052f0a2302190618020e0a11013802]⟩,⟨2,0x1a8aadb3706c59e9a8c408,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013302]⟩,⟨2,0xb3d55d3ab8da431af7136,0x1001210101110,[.raw 2 0x1f77757 25 0x143a14380f340f2e0127021b041a1018081402134115012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15967.length) := [(0x1b9070b7f854581b75e952,13,46),(0x1038d2ee7d13ff10506bed6,13,49),(0x346bb721ebaeeb22533a56,14,49),(0xbc7be8ee5095b9c918a014,15,60),(0x49c5a3ad5ffacbf8eb8b86,16,49),(0x1a94e2fd5673f128c705d8,18,54),(0x57612a734adf3b0ae753b8,19,52),(0x16e2e36e97699169e97ea0,19,58),(0x57ab490205aac2cf566338,20,44),(0xf2149577dcec5f97e5b3a,20,52),(0x2205388cccd440ae79db74,21,52),(0x191185898969b4ef33925a,22,44),(0x724e11bc11dc28f3db6ce2,22,50),(0x2ca53a1882a0793c0becc4,22,58),(0x602f38b6244a347c706c8,23,25),(0x13b51f9a2eafcf5a6cd6b4,23,35),(0x6c29fae6effe9449607568,23,54),(0xc3b581d5bac0fc4043c180,24,35),(0x880d133d68eb60d006de4,24,39),(0x4008ed6246119e8162048,24,40),(0x710c18901b1ea15aa126e6,24,54),(0x30776e09fd5f0538268ea0,24,60),(0x11624cd9a28b96c3008fbc,25,25),(0x5c058b6b400332850cfa82,25,46),(0x562dc072beacb45659bcda,25,51),(0xa99bd27fb2e87dd902574e,25,53),(0x1314cd69769854659c4ff6,25,56),(0xc50a1b55a8c9f6516f464,26,44),(0x2ead9e800faa2278841e86,26,58),(0x104ae4c9543c5905437e28,27,49),(0x5e1c322dbbed442cdeb14e,28,56),(0x6b429ba1ad19d0a01d3ee,29,39),(0x836e1e40f4b0715a51a47a,29,43),(0x4c2e5be9530812d67327b6,29,45),(0x8904743b5ab8e952ef0b64,29,47),(0x3e5cf7f1970ae66ecbf018,29,52),(0x1fec6d4c9cb19ceb0a48c0,29,56),(0x1c5ca5de5cbf895a9e80f2,29,58),(0x25bec475ef5d69608a0ee6,30,46),(0x275bee90d54d655d342b40,31,54),(0x56eeb917894fbee58588c2,31,60),(0xcb0d4e10e1f837a3eabe32,32,44),(0x349ce5381950d0c601b75c,32,50),(0x53471d0a49ede8faa9d382,32,56),(0x1c13be06a1208b36b7060c,33,44),(0x1844400461d505fc40a086,33,58),(0x5c5e55f35877b4759f405e,34,47),(0xb49c7cf75c45d7a313a9b,38,46),(0x538984898779d4e579d5,39,39),(0xf85c121f3b2da05e73cf6,39,43),(0x8436d1e284b21b31162a4,39,46),(0x36dfb4f1f7702f64099a8,39,48),(0x560bc49af63c7a1303e0e,39,49),(0x88a992c344884d705dd23,39,52),(0x25d758c3b4ebadfc5a960,40,54),(0x390dbbf5beeb29a083c86,40,60),(0x31a647c9ea8e627d3a92,42,58),(0x30ac5f3b1c55f252bb4c6f,43,46),(0x61b3c81ac66ea4218eb5be,44,55),(0x16de68ae8d267f02754bd55,45,46),(0x66b60122f979f7c2fe9fcf,45,49),(0x362baa6c832e5d300646dd,46,47),(0x36b2c2d7861a6945b19a81,47,53),(0x7bf837baa06e10a92abc44,48,52),(0x5cc9f3f0dab994e301085c,49,50),(0x2e663aa81fdc126ed3e5c5,50,53),(0x18d8220e5d9401af7e8206d,52,52),(0x5ef56218246ff7dd9410cd,53,58),(0x2b81c51b519d29bad9a92b,56,56),(0x551a3d33f3c6ab7a1fc442,59,59)]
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
theorem conclusion : AffineWireTree.Solves t15967 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15967

namespace W113Vega13.C00.N15969
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15969
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15969.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xb4a810b,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330132012c06]⟩,⟨2,0x77cec70,0x1001010101112,[.raw 2 0x1f77757 29 0x53a0a340a330a323c31412e02270a23101a0418021616127819012f02]⟩,⟨2,0x1006e3df,0x111012000011,[.raw 2 0x3577ff5 10 0x1390201330131012c06]⟩,⟨2,0x21bbe84,0x1010010001211,[.raw 2 0x1df7f75 8 0x13102012c020904]⟩,⟨2,0x700ba3e,0x110201010001,[.raw 2 0x35fddfd 25 0x12f02143a14380f340f2e0127021b041a1018081402134115]⟩,⟨2,0x8359ae,0x1101001010012,[.raw 2 0x177ddf7 23 0x1340205380a350a32052f052b0a23021e061802170f13]⟩,⟨2,0x2655f90,0x1001210101110,[.raw 2 0x1f77757 25 0x143a14380f340f2e0127021b041a1018081402134115012f02]⟩,⟨2,0x1526a68,0x110201001011,[.raw 2 0x35fdf75 28 0x13802323b4b3632351934192e642c032a02260a1d78181e0d02ac17]⟩,⟨2,0x10fdff8,0x10110101102,[.raw 2 0x3dd775f 23 0x5380a350a32052f052b0a23021e061802170f13013402]⟩,⟨2,0x5c10158,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,0x29c12a3,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013302]⟩,⟨2,0x207e84c,0x1001011011012,[.raw 2 0x1f75d77 8 0x13c020135020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15969.length) := [(0x4e851,0,0),(0x9d4b5,0,1),(0x9d6ac,0,2),(0x9d53d,0,3),(0x9d39a,0,4),(0x9d2ba,0,5),(0x9d56d,0,6),(0x9d1a4,0,7),(0x9d2b3,0,8),(0x9d3a0,0,9),(0x9d1dc,0,10),(0x9d39a,0,11),(0x9d289,0,12),(0x4e932,1,1),(0x9d17b,1,2),(0x9d228,1,3),(0x9d2e9,1,4),(0x9d3a6,1,5),(0x9d1fc,1,6),(0x9d439,1,7),(0x9d373,1,8),(0x9d32d,1,9),(0x9d3bf,1,10),(0x9d2f5,1,11),(0x9d3a6,1,12),(0x4e799,2,2),(0x9d0a1,2,3),(0x9d29a,2,4),(0x9d409,2,5),(0x9d005,2,6),(0x9d564,2,7),(0x9d3d0,2,8),(0x9d29a,2,9),(0x9d4ce,2,10),(0x9d2c0,2,11),(0x9d41d,2,12),(0x4e8ee,3,3),(0x9d2c5,3,4),(0x9d3c6,3,5),(0x9d170,3,6),(0x9d485,3,7),(0x9d3b9,3,8),(0x9d2eb,3,9),(0x9d455,3,10),(0x9d2fb,3,11),(0x9d3c8,3,12),(0x4e983,4,4),(0x9d338,4,5),(0x9d2c5,4,6),(0x9d366,4,7),(0x9d351,4,8),(0x9d31a,4,9),(0x9d3c2,4,10),(0x9d372,4,11),(0x9d361,4,12),(0x4e99d,5,5),(0x9d3a6,5,6),(0x9d2de,5,7),(0x9d327,5,8),(0x9d350,5,9),(0x9d2df,5,10),(0x9d32a,5,11),(0x9d314,5,12),(0x4e8b4,6,6),(0x9d4b1,6,7),(0x9d3c5,6,8),(0x9d313,6,9),(0x9d48f,6,10),(0x9d2f7,6,11),(0x9d3b0,6,12),(0x4e943,7,7),(0x9d2d5,7,8),(0x9d37c,7,9),(0x9d294,7,10),(0x9d33e,7,11),(0x9d2c1,7,12),(0x3f5c36d1,7,46),(0x840b72,7,49),(0x4e9a6,8,8),(0x9d353,8,9),(0x9d30a,8,10),(0x9d347,8,11),(0x9d31b,8,12),(0x4e9a1,9,9),(0x9d364,9,10),(0x9d314,9,11),(0x9d353,9,12),(0x4e955,10,10),(0x9d354,10,11),(0x9d2dd,10,12),(0x4e9a3,11,11),(0x9d351,11,12),(0x5d660a14,11,35),(0x986640f6,11,59),(0x4e9a2,12,12),(0x61c203c,14,56),(0x1bd720a9,15,49),(0x5068e5d,15,59),(0x2085fba1,16,35),(0xa8ddb90,16,49),(0xca3a27b,16,59),(0x2d5afda7,17,35),(0x1603a94,17,59),(0xca96fda,23,54),(0x13bd3b81,24,35),(0xe1ecc2,24,39),(0x610480b,24,56),(0x258b6d7b,24,59),(0x18339cc,25,39),(0x1b85520c,25,43),(0x838aed,25,54),(0x433b738,25,57),(0x16016f2f,29,59),(0x1cfdb994,30,49),(0x5a794d2,32,44),(0xbad381c,32,50),(0x57b4340,32,52),(0x19e02012,34,35),(0x65043549,34,44),(0x940adbd0,34,60),(0x17bb6361,35,35),(0x5dfce9e2,35,50),(0x93f5cba,35,52),(0xb7977084,35,53),(0x1284bc2,38,46),(0x1054eff,38,56),(0x11665b8,39,50),(0x467a4aa,39,56),(0x23b3d6d,39,59),(0x2315ed,40,54),(0x2070a4a,40,55),(0x15c9111,40,56),(0x425b8b5d,43,50),(0x9c21c260,44,55),(0x46e4bce9,44,56),(0x1a7b0cd1,44,59),(0xce0a1d7,46,47),(0x2f8fe759,46,50),(0xaa9cf3e,46,57),(0xc8b628c,46,59),(0x350b3aa7,46,60),(0x1e8c4a35,47,49),(0x3047621e,47,53),(0x3b1b685a,47,54),(0x45ceb9de,47,56),(0x6b196a76,48,59),(0x7111cd5,49,50),(0xb2a294c,49,51),(0x53a79bdc,49,52),(0x1e6b1e47,49,60),(0x17cce327,50,50),(0x26234f99,50,53),(0x59ef0d9d,50,54),(0x325a226d,50,55),(0x56a0e5b4,50,56),(0xfcb481c,50,59),(0x1242fbb7,51,52),(0x2f4454cb,52,52),(0x8c2e94a,52,55),(0x2904c811,52,56),(0xde0cae7,52,60),(0x1516824e,53,56),(0x450ab4b9,53,59),(0x257b1ca9,53,60),(0x5bcee4d5,54,57),(0x36fa865a,54,60),(0x717a9d16,55,59),(0x4913a53,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xa00aa,![19,3,7,-3,18,-4,-30,-40,-4,-19,-24,30,29]),(0x166b78,![31,-16,-40,-24,-6,6,-27,19,6,-4,16,-3,8])]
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
theorem conclusion : AffineWireTree.Solves t15969 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15969

namespace W113Vega13.C00.N15970
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15970
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15970.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x9ba70b1cc12d4ac19c87bfc,0x112011000011,[.raw 2 0x35f5ff5 23 0x139020f3c05370a34143305320a31052e022108181413]⟩,⟨2,0xc0962ae66ae997cf24fcd8a,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12b02053c05380536053405320a22062004180f11]⟩,⟨2,0x2f42d04a7923678c9e4b7f6,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330132012c06]⟩,⟨2,0x6eac95ad4268c81a8a34136,0x120100111100,[.raw 2 0x37df55f 21 0x53c05380536053405320a22062004180f11012b02]⟩,⟨2,0x10361a4589f97efe7a51ec82,0x1002100111100,[.raw 2 0x1fdf55f 23 0xf3c05370a34143305320a31052e022108181413013902]⟩,⟨2,0x74d8fff8aed43932f2567c,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1300201330132012c06]⟩,⟨2,0x8d65fb360e02d909750278c,0x1101001010012,[.raw 2 0x177ddf7 23 0x1340205380a350a32052f052b0a23021e061802170f13]⟩,⟨2,0x16aaf58d51479c9a3a93fc6c,0x110201001011,[.raw 2 0x35fdf75 27 0x13802053c053b1436053505301e2c012a021d02192018060d4b17]⟩,⟨2,0x5d49253e8c3e124d2138f7c,0x110101001012,[.raw 2 0x35ddf77 21 0x13802053505340532052f0a2302190618020e0a11]⟩,⟨2,0x119139358a461c7508bc9028,0x1001010210011,[.raw 2 0x1f77df5 27 0x53c05380536053405320a22061904180f11013c01330132020608]⟩,⟨2,0xeb8c03228055d3cb1b3b00,0x1001010110102,[.raw 2 0x1f775df 21 0x53505340532052f0a2302190618020e0a11013802]⟩,⟨2,0x5678531ee6e1a79e9f8a536,0x1001210110100,[.raw 2 0x1f775df 27 0x53c053b1436053505301e2c012a021d02192018060d4b17013802]⟩,⟨2,0x21b546300a5bc5ccc537e1e,0x110101010002,[.raw 2 0x35dddff 29 0x12f02053a0a340a330a323c31412e02270a23101a0418021616127819]⟩,⟨2,0x61175d3696dd22feec90e0,0x100102111100,[.raw 2 0x37df55f 10 0x1330132012c06012b02]⟩,⟨2,0xfb5628ee5fb95e0bee3473a,0x110011000211,[.raw 2 0x35f5ff5 23 0x12d020f3c05370a34143305320a31052e022108181413]⟩,⟨2,0x427e37bfcff6786ad5ed6f2,0x1001010101112,[.raw 2 0x1f77757 29 0x53a0a340a330a323c31412e02270a23101a0418021616127819012f02]⟩,⟨2,0x3cfe4edf30a95b985d61d2,0x110201010001,[.raw 2 0x35fddfd 25 0x12f02143a14380f340f2e0127021b041a1018081402134115]⟩,⟨2,0x28aefbac338b6309aaaa442,0x100101111200,[.raw 2 0x37dd57f 10 0x1330132012c06013002]⟩,⟨2,0x9502f38a1344218b4d0620e,0x121001010011,[.raw 2 0x377ddf5 12 0x13702013c01330131020708]⟩,⟨2,0x438bc03f386c20f46b4eaea,0x1011010200011,[.raw 2 0x1d77ff5 12 0x12b02220401330132012c06]⟩,⟨2,0x1e467c09166dba19885978,0x1000210100110,[.raw 2 0x1ff77d7 12 0x13b0201330132012f020908]⟩,⟨2,0xb53593903e9f43d68f5366,0x110100200100,[.raw 2 0x35dffdf 17 0x13c0219380533053201260a1a0c191e0d]⟩,⟨2,0xf6b1eb787520f7fbbc220ee,0x110100201100,[.raw 2 0x35dff5f 26 0x13c0133013206012a01290128012701261421141a461901af11]⟩,⟨2,0x7f2f3b178c172eb94061a5e,0x210010001111,[.raw 2 0x3df7f55 12 0x13202013c01340133020708]⟩,⟨2,0x3ba37ad853ab0dc4d512f74,0x2010010001111,[.raw 2 0x3df7f55 12 0x13102013c01340133020708]⟩,⟨2,0x5c9f27856166ff923ae9646,0x210100101100,[.raw 2 0x3ddf75f 12 0x13c01330132060134020704]⟩,⟨2,0xdfb77b5c49a01df36d93ee,0x110200100100,[.raw 2 0x35ff7df 21 0x13c020f380534052b0221021f04190a18020d0f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15970.length) := [(0xd42d33b7bdec4cb1554601a,13,52),(0x52cd76d0850eb7798284158,14,25),(0x2810dc7ea1dfd0bce18460be,14,49),(0x1f2fcb5bbaee4434b1b057e,14,50),(0xef319e97567545dfa66cb8a,14,55),(0x277a86ec0f6cabf72ee2c7c,14,57),(0x9d6d1fb8a9b09c0454d7636,15,56),(0xd6319849ee8d72150ed8e86,15,60),(0x9604ca69a2653a346510144,16,24),(0x2f284c8753756f1e07bba99e,16,49),(0x158eb89856888c78f11ab812,16,50),(0x3b0bf348d1ee99244bc5e8a,17,59),(0x8dfc44ad9939dbe723a4958,18,25),(0xef94f4bbbb536ab2583b100,18,32),(0x98197d9316bbbb337a0aa70,18,59),(0x27bec2775bc73e99e41e83d6,19,52),(0xfbeb831200df5de1402e18,21,25),(0x28ae3522e4d32dab5f87b26,21,57),(0x159c5969d4eee883bb869e0c,22,50),(0x1868da958c008dfbd5ed9efa,22,59),(0x11cb5b2ad1a3b1828f43a828,24,24),(0x592b596fe66fe75815cd20,24,32),(0x78778cbd010989ede3e280,24,39),(0x14200057751b3d78f2af91a,24,40),(0x219765af2eafb6d9061366da,24,51),(0x12fe5af10588e789aa83219a,24,59),(0x4aa77587354233e02f37b0,25,29),(0x2b3a0692d35fd7cce66e8bd0,25,43),(0x1638cac23a68c8eecf67600a,25,46),(0x208d8eabf7d7ccd341efcab0,25,53),(0x4ecff2f09e95ff53b1e49ea,26,59),(0x2b5748a5882d39bbb897dd16,27,43),(0x2a2aa25585827185d807ad4,29,31),(0x1c5b82d3b2185768afc7c06,29,45),(0x208dda782bc3114d0ce65c44,30,53),(0x211771c8bed34d2f01e49e4,31,32),(0x36a5077cfa46d819b1545454,31,60),(0x69d469f5c6c43521b9838e,32,39),(0x1205d07aedb983ce0713de6,32,40),(0x2540404a451f6b0b378b84fc,32,44),(0x113f23f49cc63e0169f40334,32,60),(0xfd43b3885b5f2bdae9712c8,33,50),(0x228610ccba4c92b7b692a29c,33,56),(0x382268255358bf6e06737a4,38,51),(0x6629073bc8cc1e2d31b1e93,38,60),(0x2087ca9358e7b279a29799,39,39),(0x10f4f8d6e57527496e9669f,39,44),(0x103409d5299e47958932770,39,45),(0x15531b7d99cb14fa285cbbe,39,46),(0x2514b4aea8fc29520baa415,39,51),(0x269f51b89885bf90107faa,39,52),(0xeabcb69c8849be5a0c6189,39,55),(0x1351e3eccf999369885f6c6,40,47),(0x165a9f3b75f2928feb4f92c,40,49),(0x7b0668aa341857b1966be74,40,50),(0x260866f35fc57b298782986,40,51),(0x6b67e543f4d0cdc6535c1c6,40,54),(0x51922b460df3bb266a39b64,41,46),(0x2becda6fa31f047ccfc5146,41,47),(0x489c0ad85dacdd7e21c40f,41,52),(0xa4493de90825c47fef46e3,41,53),(0x82cf953dd4380f89c7e16cb,41,56),(0x16e9fa4bf4bc084dccdffb5,42,49),(0x2c8bb6dfaf96f9dc4748d25,42,52),(0x1f2e4b86e3089c2087c1990,42,59)]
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
theorem conclusion : AffineWireTree.Solves t15970 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15970

namespace W113Vega13.C00.N15971
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15971
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15971.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x7b854e812980a23b303ec0,0x2111011000011,[.raw 2 0x3575ff5 13 0x1340132012b01250209013902]⟩,⟨2,0x164722f2c714953e2ee52b8,0x1000100121100,[.raw 2 0x1fdf75f 8 0x139020137020704]⟩,⟨2,0x2fbc0c05f735656e6173e60,0x2000100111100,[.raw 2 0x3fdf55f 13 0x1390201340132012b01250209]⟩,⟨2,0x58e9106aef847666600348,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020139020b04]⟩,⟨2,0x12413a6ab23629ed16f3918,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330132012c06]⟩,⟨2,0x16e4163931e4d81a93bb8,0x1000110121100,[.raw 2 0x1fd775f 8 0x139020704013702]⟩,⟨2,0x1f1765a7e8278a2abefcdc0,0x111001020011,[.raw 2 0x357dff5 8 0x137020139020704]⟩,⟨2,0x13acb0fa58c8fefbda47150,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020139020904]⟩,⟨2,0x13b513e941538f1d70a5f38,0x110201010001,[.raw 2 0x35fddfd 32 0x12f0223395a3850340a315a2e042714240a1f0e1948181c140e10140101d71b]⟩,⟨2,0x2334ac0ef6662531d71e30,0x1010010001112,[.raw 2 0x1df7f57 12 0x131020133012f012e020b08]⟩,⟨2,0x1b1a25b70f926585320a750,0x1101001010012,[.raw 2 0x177ddf7 23 0x1340205380a350a32052f052b0a23021e061802170f13]⟩,⟨2,0x315713df13c365727b988,0x1110010001112,[.raw 2 0x15f7f57 19 0x1390134023201310125020b0133012f012e06]⟩,⟨2,0x7c038720ba05dceab42248,0x1001010101112,[.raw 2 0x1f77757 32 0x5390f34143314327331782e04270a230a221e1a02190618281201d71b012f02]⟩,⟨2,0xffae7425192699b68b2ce8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15971.length) := [(0xe8cdf609b057d7efe92e02,13,25),(0x2f314f58a168fbbb8f5bf0,13,56),(0x3160a628127e1ea6736008,14,25),(0x7655435c8ac24f06e276a70,14,35),(0x25e2a8fa18f04fa9ce43d60,14,49),(0x382da63821cd228b299f060,15,35),(0x70f9becceb24d372926188,15,56),(0x544ed527b899ae730457f90,16,50),(0xf5b61841e46ba2ae858a20,16,57),(0x57273e34e8ed1c0c67a1f70,17,35),(0x2a3fe409ad9848cf924e00,18,50),(0x3c013905934bf3075ed4310,18,57),(0x122d604040e065d2756a550,19,35),(0x124f3941d1e9c6bda7ef830,20,44),(0x5cb0b9f782c9f51016672b0,21,50),(0x2b834f44294ebb70ad652a0,22,25),(0x257c6911512de18656be2b8,23,46),(0x4bef552cd490b25d2629a10,24,24),(0x969d5709df7871ded2720,24,39),(0x5712443b74bd66a799160,24,40),(0x18386523c735ef79ce0e548,24,46),(0xdc536a54cabf73c556bc30,24,53),(0xe6c897370afa60ec5eb61a,25,28),(0x1459ee3b5fc55387026c810,25,29),(0x6c0458177df146fbfda94,25,38),(0xec5b9c571374ec30eaf0c,25,39),(0x773b6ee7aa1d4ef1893a5b,25,40),(0x2281c73de76e940ff918898,25,46),(0x3aa1b9441deb1ce15f54e67,25,55),(0x88953b3b0f714798397e08,26,44),(0x5fad884a6f1fd822edbee90,26,56),(0x3703566b540130d4956e50,27,30),(0xf2e14f1276ad9cc7c93b28,27,53),(0x1eb6c3083c8d7455d0b1440,28,36),(0x4f8b62f21e3db68a44f9c48,28,56),(0xbe0d61bf0cab44240c9e20,29,30),(0x3a9e399f8cf18ca2cbe4e0,29,51),(0x3778cbb34a826e4622cce70,29,56),(0x1166df24b5d4dc2ca9ade0,30,42),(0x95e61155676a0dc440ddb0,30,46),(0xba7a9c29ad406a16323db8,30,53),(0x32a4b55c2daf0a7f362410,32,39),(0x6328c383690c74eca49648,32,40),(0xb7166a0052275c740e46d8,32,44),(0x21fe9cee744f607887b2a78,32,46),(0x1b5fa695fabaf8c5e536450,33,35),(0x1443c0ef9aea9b8b2bbaf60,33,44),(0x5c6c346f35bccf07ec0d6e8,33,46),(0xf9304f79e3fe9cfc85a0b0,33,50),(0x6a587802aff0eedbcffa3c0,33,56),(0x236670e9ced8172fb7d000,35,42),(0x3c2b5ce938ad1019a93078,36,41),(0x142ca9b23011ec10748440,38,43),(0x1e0fc2a9f6cc9fccf02408,38,46),(0x4b0ed95d2345a388f381b0,38,47),(0x193ff8528b5257715c4c08,38,53),(0x13b822113d7b69c793ea87c,38,56),(0x4e798a39b7107e013b220,39,39),(0x2cec113de38631772b4290,39,43),(0xd329a36478deb4899f66b4,39,46),(0x8f754915f67ae9735343c8,39,49),(0xab680dd1746cbe7383f274,39,51),(0xb2455eba311f991eb0c7dc,39,55),(0x6ee035de9ba8b31a2ce0dc,39,57),(0x25ce7303fb238b3e1469c0,40,47),(0x6a8db8dda78f99b0518b4,40,49),(0xe92f3d05c23e1f01798cf0,40,50),(0x8b4e8af3f513ba539226c8,40,54),(0x12f940559b476213e15a74,40,57),(0x33e040d44235acd8c9a0ec,41,46),(0x327e2b27dd0a92d0b60f50,41,56),(0x1cf0133432b6d7a108d264,41,57),(0xd0f968b5954e671670ae0,42,46),(0x1f508fb1cae681e4851178,42,57),(0x5a6ad0db04982d08a8288d4,43,43),(0xb6df759498f0aaaea03100,45,45),(0x58be522fb1445b49ccde850,49,50),(0x18d1531d134fc05176b0ca8,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t15971 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15971

namespace W113Vega13.C00.N15972
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15972
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15972.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xb72ac74bd39616ce93db24,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330132012c06]⟩,⟨2,0x3cfec5076acf2eaa2ccaf2,0x1001010101112,[.raw 2 0x1f77757 25 0x53705340533053219311e2e01270a1a02160a123c15012f02]⟩,⟨2,0x9e67ef987e3418315d3b78,0x1101001010012,[.raw 2 0x177ddf7 32 0x134021e3719365a35373378321e2f1e2e192b01280a20121e12181017018c1b]⟩,⟨2,0x600f7979a564a4c2b613da,0x1000210101100,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,0x120be4ad6b003c978842ab4,0x110201010001,[.raw 2 0x35fddfd 27 0x12f021e37053405330532052e01270a1d081a021802140a012317]⟩,⟨2,0x228b9139e0f10896b308d2,0x110101010002,[.raw 2 0x35dddff 25 0x12f02053705340533053219311e2e01270a1a02160a123c15]⟩,⟨2,0x123bc2d335c5ef07cc013b8,0x2000110101100,[.raw 2 0x3fd775f 34 0x1370201c836643503f43401af310428082703260196235a20461d0a160a0d03f419]⟩,⟨2,0x4b259420ba55ba032ba32,0x110101011002,[.raw 2 0x35ddd7f 33 0x1330132012f061e370a3528341430282e012a1423061a04190418041604105f19]⟩,⟨2,0x777484dab2c76923ba1f7e,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1300201330132012c06]⟩,⟨2,0x2c7fa778a7de815bb3ec6c,0x1011010020011,[.raw 2 0x1d77ff5 10 0x1360201330132012c06]⟩,⟨2,0x453577b58e5bd66b43c6e,0x1011012001011,[.raw 2 0x1d77f75 10 0x1330132012b06012c02]⟩,⟨2,0x323e50f99ec0d20e5a0942,0x1011010001211,[.raw 2 0x1d77f75 10 0x1330132013006012c02]⟩,⟨2,0x68e7cc59e3eeb7bbc44a7a,0x1001010100112,[.raw 2 0x1f777d7 33 0x1e370a3528341430282e012a1423061a04190418041604105f1901330132012f06]⟩,⟨2,0x2e5928b7fff49573b576,0x110201010011,[.raw 2 0x35fddf5 10 0x12f0201040137020904]⟩,⟨2,0x1c2bb1b7b440a4a4aa1204,0x1011010201011,[.raw 2 0x1d77f75 12 0x1330132012b022208012c02]⟩,⟨2,0x15fcd31f3552f272d4d41e,0x1011010200011,[.raw 2 0x1d77ff5 12 0x12b02220401330132012c06]⟩,⟨2,0x1109e8cebeb869608ea996,0x100101211100,[.raw 2 0x37ddd5f 12 0x1330132012c06012b022204]⟩,⟨2,0x47a9de7b993d2d545512e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013302]⟩,⟨2,0x1ca5a4b4ec34198ac30304,0x110010001211,[.raw 2 0x35f7f75 10 0x1320201330130012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15972.length) := [(0x276ae1f383528a531243e4,1,38),(0x2daff57c5267827acdb062,1,39),(0x28b66e111b942aafed109c,3,38),(0x69eb5edf7fc8257a0f4f26,3,40),(0x18a5b7f0c4bd65152f6e2c0,13,50),(0x10dd28c2c82c7817f59b6d8,14,25),(0xcb7a78b6e1f8863cf88d8e,14,50),(0x11ab7af5f31506540312e60,15,50),(0x1eaf11bec52c1c04ca47bc4,15,55),(0xaa3bc8c17ca887f161882,16,46),(0x10fd87bd1ef3eac0e7234e4,16,52),(0x276f4c2ef6e990e25c7938,17,24),(0x2f30364bb0f974bd6b9eec,17,25),(0x12f71cb736be0dee42421d8,17,44),(0x166515869fe31e2a5a95e6,17,52),(0x6257b6b7e8256bd5a24898,20,43),(0x17ac8bfd1c88fbf0e2c04ce,20,46),(0x256d8bbe592520792dbc148,20,55),(0x11ab7af5f31506540312e60,21,50),(0xc9f7c0c897c3a487ddcbc4,22,25),(0x47dc2548118fa9a9401cb4,22,49),(0x292e7b5fca55d617eec02cc,22,50),(0xfc89bb65210889d5ef6c00,22,55),(0x5c84c50cde6681453480,23,29),(0xb87c5899be503760eb4394,23,54),(0x3f439612ceafb67ee68384,24,24),(0x1c6a9fee6eac09011d1a20,24,39),(0xc579500e9481949700d716,24,51),(0x9c13c58316da801cb23e88,24,52),(0x9e8f66b8209e2eb3ee2a94,25,26),(0x16b706ad5a1d1763cc0e6c,25,38),(0x9d3bb5c8b4b4046ca748c,26,26),(0x77219704c8283cb32c3bb0,26,35),(0x55c1f1e208fc4b8cad9b7a,26,50),(0x17e0fd1be8b7f2c76d2e700,26,52),(0x15a9285fd1b7124afc3dbc,28,32),(0x44775bba38c22d63e70aec,29,31),(0x1ee600ba66c97bad1a1540,29,39),(0x7667f2437435daca85c34,29,40),(0x1c1b534e6a90dba5e59476,29,43),(0x9b89a0e25bc8f73f83d1ba,29,53),(0x1104e5d28409fd686038ec4,30,32),(0xe55a0fb2e4f9add6c8824,31,32),(0x95a7753834092fc8ec8950,31,49),(0x2509f820db9ca229976b30,31,54),(0x3d3b86d93c0e95f3e3f38,32,32),(0x7e7bda552cc347f9211960,32,46),(0x40ef80b0710d90345ef84,32,53),(0xbe78c82d5698e9e333a808,33,46),(0xa5b5d043353ce69e759502,33,50),(0x42b7f61fbfe0afc4bff7fa,33,55),(0x4778d628688401829ebcde,35,38),(0x3f36c7de9a3e9de823537c,35,40),(0x3ffab5ee4c17653f6e4524,35,42),(0x250b4da6aa009bb9e3eb48,38,46),(0x2b5cf1cdfc5a751042d005,38,50),(0x1886cdc5ca9cf60d4cc811,38,52),(0x445117f6e1df293ba25a7f,38,55),(0x250d479599324da07e797,39,39),(0x9fb5af44cb9310f4f25a0,39,46),(0x202400e3188a69b5fd9b59,39,49),(0x1627082f6bd7125df76b02,39,51),(0x1d536b31885962f92ebd,39,52),(0x16bd1f7d19f96a8738fbb,39,54),(0x1f7599dcb0ea8b9b2e2efd,40,43),(0x39640cc3ae4ccb2524fdd9,40,47),(0xdcbd1c223f694d3a1a4a1,40,50),(0x104d3da8f9bbee37d2bd32,40,54),(0x17a1e3cc672b7cd075aa14,41,43),(0x407411bf6bafe960cefa50,41,46),(0xdd6f306982a2aef7d7ade,41,55),(0x1df0ba6c2b912034eda517,42,49),(0x9c172f89dc64a8757fc729,53,53)]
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
theorem conclusion : AffineWireTree.Solves t15972 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15972

namespace W113Vega13.C00.N15973
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15973
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15973.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x62c96,0x110101010002,[.raw 2 0x35dddff 31 0x12f0205360a340a330a323c313c2e02270a22101a0219041802161412731b]⟩,⟨2,0x4c3af,0x1011012000011,[.raw 2 0x1d77ff5 21 0x12b020f360a340a320a240820021d041906181911]⟩,⟨2,24094,0x100102111100,[.raw 2 0x37df55f 21 0xf360a340a320a240820021d041906181911012b02]⟩,⟨2,8198,0x110101011002,[.raw 2 0x35ddd7f 33 0x1330132012f060f361e3541342331412e0f2b0f251423061914180c10020e6419]⟩,⟨2,0x296af,0x1101001010012,[.raw 2 0x177ddf7 31 0x1340205364b3532336932192f052e192b01280a240e1e0a191a1802175f1b]⟩,⟨2,81192,0x1001010101112,[.raw 2 0x1f77757 31 0x5360a340a330a323c313c2e02270a22101a0219041802161412731b012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15973.length) := [(10839,0,0),(20175,0,1),(20303,0,2),(21440,0,3),(21183,0,4),(20569,0,5),(21253,0,6),(21160,0,7),(20507,0,8),(20998,0,9),(21197,0,10),(20387,0,11),(20748,0,12),(10794,1,1),(21349,1,2),(20276,1,3),(20660,1,4),(20741,1,5),(20892,1,6),(20842,1,7),(21524,1,8),(20923,1,9),(20712,1,10),(21584,1,11),(20628,1,12),(0x26a9d,1,46),(0x7748f,1,52),(0x1c63a8,1,54),(10638,2,2),(20495,2,3),(20741,2,4),(20901,2,5),(20819,2,6),(20795,2,7),(21264,2,8),(20871,2,9),(20727,2,10),(21323,2,11),(20807,2,12),(10690,3,3),(21080,3,4),(20858,3,5),(21022,3,6),(20996,3,7),(20443,3,8),(20904,3,9),(21084,3,10),(20382,3,11),(20976,3,12),(3298,3,38),(0x122321,3,43),(0x154a6e,3,52),(10452,4,4),(21041,4,5),(20823,4,6),(20778,4,7),(20529,4,8),(20775,4,9),(20952,4,10),(20604,4,11),(21044,4,12),(10074,5,5),(21346,5,6),(21560,5,7),(21619,5,8),(21403,5,9),(20906,5,10),(21142,5,11),(20368,5,12),(10274,6,6),(20466,6,7),(20274,6,8),(20565,6,9),(20869,6,10),(20525,6,11),(21244,6,12),(10213,7,7),(20240,7,8),(20516,7,9),(20868,7,10),(20602,7,11),(21438,7,12),(0x6d005,7,29),(0x3eec03,7,36),(0x30229c,7,43),(0x195ec,7,47),(10321,8,8),(20487,8,9),(20610,8,10),(21038,8,11),(21401,8,12),(10308,9,9),(20850,9,10),(20752,9,11),(21265,9,12),(0x21aa6b,9,25),(10475,10,10),(20596,10,11),(20950,10,12),(10597,11,11),(21028,11,12),(0x24366,11,24),(10253,12,12),(0x2064d,13,29),(78905,13,34),(0xdcaf4,13,36),(0x53b2d,13,46),(0x5e681,13,50),(0x4c0b0,13,51),(0x51ac7,14,50),(74181,15,50),(0x3f1a4,17,50),(0x2453f,23,50),(0x340bb,24,24),(0x4c742,24,25),(31868,24,26),(0x3e1f5,24,29),(51052,24,30),(0xe0b5d,24,35),(1957,24,38),(7998,24,40),(75249,24,46),(0x516c1,24,50),(0x54610,24,52),(0xe2ec6,24,54),(0x182e9c,25,35),(687,25,40),(51065,25,43),(0x35589,25,47),(0x25553,25,48),(0x27e66,25,50),(0x23923,25,51),(0xb78d2,25,52),(0x46224,25,53),(0x5e9e6,26,50),(0x3c8ee,28,50),(41720,29,29),(0x28aed,29,30),(13206,29,32),(0x37747,29,44),(0xa5afb,29,47),(0x130bbd,29,54),(91924,30,43),(1741,30,47),(0x420dd,30,50),(0x3c2c1,32,34),(0xb4c3e,32,36),(5586,32,40),(0xe1ebd,32,46),(0x7415c,32,50),(0xd7997,32,51),(0xfc1f8,32,54),(4225,34,39),(0xa6a8f,34,43),(0x197590,35,43),(0x7e0be,35,46),(0x41e247,35,50),(0x6507f,35,51),(0x49c3f5,35,54),(501,36,38),(0x112fc6,36,43),(677,36,44),(23735,36,47),(38770,39,43),(22977,39,46),(5608,39,53),(0x36d63,43,43),(98633,43,51),(0xa62d1,46,49),(0x674bc,46,52),(47888,49,52),(0x9af44,49,54),(0x1fbed,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(69477,![1,1,3,2,0,-2,2,-3,-2,3,-4,0,-1]),(90,![40,-40,-28,33,15,-5,12,7,-26,0,16,-30,0]),(188,![9,11,3,-2,-11,40,-27,-34,-35,-25,-4,-11,30])]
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
theorem conclusion : AffineWireTree.Solves t15973 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15973

namespace W113Vega13.C00.N15977
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15977
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15977.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x179c873fd04c8102668,0x11012000011,[.raw 2 0x3d77ff5 12 0x1350201330131012c020b08]⟩,⟨2,0x61a7c646e1172f3c6c,0x111012000011,[.raw 2 0x3577ff5 12 0x135020b0401330131012c06]⟩,⟨2,0x1320e6d79e4b5d9b3d4,0x20110101100,[.raw 2 0x3fd775f 10 0x134020137020c020b06]⟩,⟨2,0x3a8816e095df69218a,0x1020110101100,[.raw 2 0x1fd775f 10 0x134020c040137020b04]⟩,⟨2,0x6603a1d4bcde94aae4,0x1010010001211,[.raw 2 0x1df7f75 8 0x13102012c020904]⟩,⟨2,0x5da83e426282d5396,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201330132012e020c08]⟩,⟨2,0x2b9ec9f6a072143d4e,0x121001010011,[.raw 2 0x377ddf5 10 0x137020b040134020c04]⟩,⟨2,0x2841a1c46d38ff400a,0x110010001211,[.raw 2 0x35f7f75 10 0x1320201330130012c06]⟩,⟨2,0x6f358981712b445f3c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,0xa475e8410952a300e4,0x2110010000111,[.raw 2 0x35f7fd5 8 0x136020b04013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15977.length) := [(0x1fbca52b8c79c12b9fc,1,14),(0x87a5d1f14df22f67de4,1,17),(0x25eafb7c035bae3493c,1,27),(0x2237b0fd450201dcc94,1,29),(0x7e9ed956fad10790d0,1,33),(0x75c43ebb8febf1fc2,3,38),(0x1369ed2846ae537b7fc,11,14),(0x66eb00ed15e2cfd554,11,17),(0x53fe8a1799915bd9484,11,46),(0x10d8716040397d02574,13,49),(0x1fd8561c75d7891ebe0,13,54),(0x31d484376153bef5264,13,55),(0x112179444375cb4ab54,15,50),(0x4753de295c64e966024,16,36),(0x2ea9c5fd3d6e3416e24,16,44),(0x6a9a7fceec686d2f74,16,46),(0x254b75a1bb76c5ee1e0,16,49),(0x12e53b719c6e93dec2c,16,53),(0xa272c0d46e00dbec78,17,17),(0x597353f87a36f5a36,17,39),(0xe303196249a8a24a46,17,51),(0x218338f53fb94dc4a4,20,51),(0x16d849ce890edceb1d8,21,51),(0x5c84fd6819de567e60,22,25),(0x718fa6e7925a02477b0,22,36),(0x37505ecb2e3b9afac2,22,44),(0x463be192f728bda2818,22,50),(0x32de356af39377e9e8,23,35),(0xad04fdf6fe17b84804,24,24),(0xf8d2098a6acd3d3048,24,25),(0x167671939433812a424,24,34),(0x15c159bbe4244d3031c,24,35),(0x1778918f7befd1bb3c,24,39),(0xbee6c4a9d6e44b8d34,24,46),(0x23b2836c6da3d9d0ce0,24,53),(0x3dfcebac3bd535cb854,24,55),(0x4eb0521094b8ef7d5ac,25,34),(0xd2f04b9c5c8109fb2,25,40),(0x8ba5ee4c93a6dd42d4,25,46),(0x2043c36cdfbcbb000a,25,52),(0x2e910823e047ec21110,25,53),(0x645dad21a0e82d42da,25,54),(0x189578af6337431c472,25,55),(0x2d1149532db078e53cc,28,36),(0xf190a91a4afd7d484c,29,36),(0x18d4b1e2444ca5f4da,29,44),(0xe125514bf0f94a40b4,30,35),(0x79eac9bf99d35d697e,30,53),(0x5c55d6029532ecd0a4,31,35),(0x129fa5e74264b6eb824,31,55),(0x1280b4f1834911ab380,32,44),(0xecad49370e9783942c,32,51),(0xaed917a866d2d5cd300,34,36),(0x235245d9ed5a0ac594,34,39),(0xdd3a3d586844037460,34,44),(0x2307b352c9805385ff2,34,46),(0x462a5e9c8c7cfa7f3e,34,50),(0x2a4ec17f8eee39f8be,35,39),(0x6711b9705a0030b50e,35,44),(0x66c57a18c4af9a5fc12,35,52),(0x256ac00af752615d62,36,41),(0x10869d30b0eca3d4b0,36,42),(0x17e912b2d02902e2ce0,36,47),(0xb1c5678c88fb761495e,36,55),(0x46f0e059c068cbe673,38,50),(0xef2cd6ced3ab9fe61,39,44),(0x164c7f088a0351d74b,39,46),(0x2207636dc139b56d33,39,54),(0x18f8ed0af2184a75d1,39,55),(0x7be1b7dd441fb5e967,41,50),(0x5bcf8826dfcf0940a4b,44,54),(0x8329254a5be21a50aef,44,55),(0x2c6092a964957faff3b,46,50),(0x1f96e211d6a561dfc7d,49,49),(0x43edda5e04a2030db60,50,50),(0xa99d5d988cfcf24fb,50,52),(0xb39f8efb8ba0a182b7b,50,55),(0xbf679861fb73035161,51,51),(0x2ea94928a8e11129f10,51,54),(0x22b853c2b878eb955fc,52,52),(0x5dced706eb1e182e50f,53,53)]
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
theorem conclusion : AffineWireTree.Solves t15977 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15977

namespace W113Vega13.C00.N15978
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15978
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15978.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x37741,0x11012000011,[.raw 2 0x3d77ff5 12 0x1350201330132012c020c08]⟩,⟨2,0x41bb0,0x11021000011,[.raw 2 0x3d7dff5 8 0x135020137020404]⟩,⟨2,90569,0x1001010101112,[.raw 2 0x1f77757 12 0x1330132012e020c08012f02]⟩,⟨2,67795,0x1010010000211,[.raw 2 0x1df7ff5 25 0x1360205350a330a32052e052c0220021d021804110a0b0f15]⟩,⟨2,85285,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201330132012e020c08]⟩,⟨2,2184,0x110101011002,[.raw 2 0x35ddd7f 12 0x1330132012f06012e020c04]⟩,⟨2,44919,0x1100210101100,[.raw 2 0x17f775f 27 0x1370214360a350a341933052e04210220121d021a021902182817]⟩,⟨2,47419,0x1100120101100,[.raw 2 0x17df75f 8 0x137020135020404]⟩,⟨2,68786,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013302]⟩,⟨2,96674,0x110010001112,[.raw 2 0x35f7f57 29 0x1320237366e331930462f372e142c0a250a2204190218061312127319]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15978.length) := [(4986,0,0),(11125,0,1),(11718,0,2),(11169,0,3),(11521,0,4),(11963,0,5),(10517,0,6),(11308,0,7),(11421,0,8),(10582,0,9),(11602,0,10),(10057,0,11),(10085,0,12),(6352,1,1),(11127,1,2),(11128,1,3),(11556,1,4),(11429,1,5),(10942,1,6),(11055,1,7),(10033,1,8),(0x47cdb,1,9),(10677,1,10),(11148,1,11),(11774,1,12),(0x3056d2,1,17),(65022,1,24),(0x90b7c,1,29),(0x11efc2,1,32),(0x121495,1,35),(29490,1,38),(0x1200d2,1,47),(0xbfefa,1,48),(0x3fad5,1,53),(4584,2,2),(11087,2,3),(11965,2,4),(10955,2,5),(10156,2,6),(12175,2,7),(11402,2,8),(11710,2,9),(11319,2,10),(11740,2,11),(10930,2,12),(5554,3,3),(11150,3,4),(11110,3,5),(11107,3,6),(11112,3,7),(11141,3,8),(11099,3,9),(11118,3,10),(11089,3,11),(11137,3,12),(0x15886e,3,52),(0x1eb45b,3,53),(5564,4,4),(11331,4,5),(12219,4,6),(9263,4,7),(10305,4,8),(10664,4,9),(10853,4,10),(12040,4,11),(11916,4,12),(5369,5,5),(11199,5,6),(10782,5,7),(10693,5,8),(11459,5,9),(10464,5,10),(11925,5,11),(12115,5,12),(4196,6,6),(13818,6,7),(12142,6,8),(11643,6,9),(11033,6,10),(9526,6,11),(10439,6,12),(0xd8ed0,6,51),(4573,7,7),(10447,7,8),(10615,7,9),(11561,7,10),(11902,7,11),(11963,7,12),(5775,8,8),(10473,8,9),(11370,8,10),(11573,8,11),(11024,8,12),(5460,9,9),(11701,9,10),(10338,9,11),(11778,9,12),(5055,10,10),(11493,10,11),(11254,10,12),(0x2de293,10,50),(4710,11,11),(10271,11,12),(4453,12,12),(16244,13,25),(0x5ae26,13,46),(17936,13,53),(44433,16,50),(57741,16,54),(0x25d43,18,44),(44581,18,51),(0x2bd8f,20,50),(0x3cd6f,24,34),(0xed9a4,24,35),(0x1b0016,24,36),(0x41547,24,54),(32672,24,55),(0x69abf,25,29),(0x24fa08,25,34),(4610,25,39),(0x1c0364,25,49),(0x3765a,25,51),(0x128b2b,25,53),(0x6e8b1,25,54),(0x2cfc6,26,55),(11580,28,50),(35430,29,35),(0x2a66ab,29,36),(0x4714b,29,50),(0x48c58,29,55),(0x493c2,31,50),(0x53f31,32,36),(0x2a90b,32,49),(42779,32,53),(0x80edb,32,54),(0x68666,33,35),(0x2d9c30,34,36),(0x998c6,34,44),(0x2d56e5,34,50),(0x1f5c0d,34,55),(0x109323,35,36),(0x245887,35,44),(0x8735d,35,46),(0x1f826d,35,51),(0xbd139,35,55),(0x1984d,36,39),(0x66830,36,49),(0x1123d6,36,53),(0x3a697b,36,54),(47028,39,46),(39025,39,49),(26351,39,53),(23901,39,54),(23248,40,51),(0x185c8b,44,53),(0x205cdf,49,50),(0x660c4,49,55),(0x1b80e,50,52),(0x1c876,50,53),(0xda403,50,54),(0xd2b54,51,55),(0xa2d6a,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(122,![18,1,26,0,-25,-15,40,-34,-15,5,-21,24,24]),(0x2b78d,![0,1,2,0,1,-1,-2,2,-1,3,-4,0,0]),(1225,![1,-8,-19,0,-7,6,16,-20,6,-27,40,3,3]),(149,![18,8,-2,0,40,10,-27,-19,-8,-20,-9,22,22]),(21516,![3,4,-4,0,2,-3,3,0,-1,2,1,-1,-1]),(781,![21,0,-12,0,-15,-8,40,-40,-15,-14,16,38,35]),(244,![33,-6,-40,0,21,-20,-30,25,8,19,-20,28,23]),(700,![3,-40,-5,0,-7,-8,-1,3,28,-24,12,4,-12]),(698,![1,0,-18,0,-4,2,21,1,-3,23,-1,17,-40])]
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
theorem conclusion : AffineWireTree.Solves t15978 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15978

namespace W113Vega13.C00.N15980
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15980
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15980.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x82f0c,0x11012000011,[.raw 2 0x3d77ff5 12 0x1350201330131012c020b08]⟩,⟨2,695,0x110010001211,[.raw 2 0x35f7f75 10 0x1320201330130012c06]⟩,⟨2,51870,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,84763,0x1010010001211,[.raw 2 0x1df7f75 10 0x1310201360130012c06]⟩,⟨2,83237,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13102013602]⟩,⟨2,29294,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013602]⟩,⟨2,22316,0x110201010001,[.raw 2 0x35fddfd 12 0x12f02013702330132012e08]⟩,⟨2,37461,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201330132012e020c08]⟩,⟨2,34135,0x110101011002,[.raw 2 0x35ddd7f 12 0x1330132012f06012e020c04]⟩,⟨2,18482,0x1100102111100,[.raw 2 0x17df55f 12 0x1330131012c020b08013502]⟩,⟨2,36293,0x1001010101112,[.raw 2 0x1f77757 12 0x1330132012e020c08012f02]⟩,⟨2,65121,0x1110210001110,[.raw 2 0x15f7f57 14 0x13701330132060133012f012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15980.length) := [(8376,0,0),(14875,0,1),(16843,0,2),(16878,0,3),(15785,0,4),(17108,0,5),(16016,0,6),(15062,0,7),(17065,0,8),(14919,0,9),(16293,0,10),(16987,0,11),(17175,0,12),(8517,1,1),(18267,1,2),(16722,1,3),(16695,1,4),(15819,1,5),(16046,1,6),(16165,1,7),(17168,1,8),(16337,1,9),(15404,1,10),(16407,1,11),(0x6496f3,1,12),(0x6e4ae,1,13),(0x14678b,1,17),(0x1d5d9,1,38),(1288,1,39),(0x1c70d6,1,44),(0x64977,1,55),(8448,2,2),(15695,2,3),(16327,2,4),(15117,2,5),(18036,2,6),(15729,2,7),(14799,2,8),(17772,2,9),(15536,2,10),(16705,2,11),(16492,2,12),(7357,3,3),(15664,3,4),(16801,3,5),(17101,3,6),(16374,3,7),(15347,3,8),(16197,3,9),(16959,3,10),(15806,3,11),(16127,3,12),(0x13cc4a,3,35),(61302,3,49),(8325,4,4),(16598,4,5),(16208,4,6),(16603,4,7),(16205,4,8),(16120,4,9),(16791,4,10),(15751,4,11),(15756,4,12),(7750,5,5),(15857,5,6),(16950,5,7),(16804,5,8),(16948,5,9),(16460,5,10),(16622,5,11),(16452,5,12),(7904,6,6),(15745,6,7),(17192,6,8),(16402,6,9),(14771,6,10),(17167,6,11),(17238,6,12),(8678,7,7),(17033,7,8),(15620,7,9),(17615,7,10),(15282,7,11),(15195,7,12),(7147,8,8),(17274,8,9),(16920,8,10),(15583,8,11),(15745,8,12),(7355,9,9),(16707,9,10),(15955,9,11),(16015,9,12),(8097,10,10),(16158,10,11),(16294,10,12),(76207,10,50),(8321,11,11),(16847,11,12),(0x53987,11,29),(0x306ec2,11,49),(8447,12,12),(0x6bcb3,16,49),(0xc1022,17,35),(14825,17,51),(0x1cbd1,18,35),(0x3147a,20,50),(30641,24,25),(0x4c087,24,34),(0x2baf9,24,49),(0x74265,24,50),(0xd470a,24,53),(25247,24,54),(0x57d51,25,29),(0x215cfe,25,34),(0x6f245,25,48),(0xcb7f0,25,49),(0x144dc6,25,53),(2526,25,55),(58220,26,49),(0x35e569,29,36),(13830,29,39),(0x46144,29,44),(0x17b534,29,50),(87708,31,35),(19426,32,36),(0x44c318,34,36),(0x1f6bea,34,44),(0x4008d9,34,50),(0x429c89,35,36),(0x75d71,35,44),(0xd89f6,35,46),(0x3ce71c,35,50),(0x20420,36,38),(36321,36,39),(0x3e18b,36,48),(0x63bd2d,36,49),(0x54421,36,53),(742,40,53),(0x139556,44,49),(0x3a16a,44,51),(0x34a5b,44,53),(0x105c8d,46,51),(0x5773a,46,53),(0x3b2f3,46,54),(0x18ec5d,46,55),(24878,47,47),(85850,47,51),(0xc3d69,47,53),(38950,47,54),(0x94089,48,50),(0x9bd14,48,54),(0x168ff1,49,49),(0x14ca14,49,50),(0x40980,50,50),(0x52a00,50,52),(0x41e1d8,50,53),(0x789a2,50,55),(0xaab8d,53,53),(0xb6206,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(341,![17,9,32,1,-21,-10,32,-40,-12,2,-27,25,25]),(348,![40,-38,-38,19,-7,8,0,-16,2,-18,19,15,15]),(1016,![19,-1,-11,15,12,-15,-25,24,-1,34,-40,15,15]),(517,![28,25,-35,-40,-4,-14,29,10,-34,25,14,-9,-9]),(37243,![1,1,3,0,2,-1,1,-4,-1,0,-2,2,2]),(1068,![13,12,34,-2,20,-9,7,-40,-15,-4,-19,21,22]),(646,![9,-5,-14,-3,-12,25,30,-30,-14,-40,35,-5,-6]),(218,![37,-19,-40,40,11,-26,4,-7,5,12,9,22,10]),(417,![7,14,-10,1,0,13,11,7,-40,24,-6,-5,-3])]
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
theorem conclusion : AffineWireTree.Solves t15980 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15980

namespace W113Vega13.C00.N15982
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15982
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15982.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2686dda7d1fc6fa7c2,0x11012000011,[.raw 2 0x3d77ff5 12 0x1350201330131012c020b08]⟩,⟨2,0x85885e4c502aa4e7e,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201330131012e020b08]⟩,⟨2,0xb1f44da43f642d740,0x1101021010011,[.raw 2 0x177ddf5 8 0x138020b04013402]⟩,⟨2,0x23973807f12810590,0x1100102111100,[.raw 2 0x17df55f 12 0x1330131012c020b08013502]⟩,⟨2,0x372816428ba0901d4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013602]⟩,⟨2,0x94e73657124b1998c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,0x2d5616623250ac68a,0x110010001211,[.raw 2 0x35f7f75 10 0x1320201330130012c06]⟩,⟨2,0x316038c96229c98b6,0x110010001112,[.raw 2 0x35f7f57 12 0x132020133012f012e020c08]⟩,⟨2,0x11d7157cacbcbdb048,0x10120101100,[.raw 2 0x3ddf75f 8 0x134020138020b04]⟩,⟨2,0xd196ab5583f24c9ee,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13102013602]⟩,⟨2,0x579fb0d5e7be19c4e,0x1001010101112,[.raw 2 0x1f77757 12 0x1330131012e020b08012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15982.length) := [(0xb800f8c9f404191d8c,1,14),(0x6f9fb1017f528b21d8,1,17),(0x2e559392a6c1425b78,1,24),(0x27a28b965e178e3cd8,1,32),(0xbc5f3b4a9b1c14c4,1,38),(0xc94c8872032e4cebc6,1,44),(0x29cb3951de33f41a14,1,48),(0x6e6ab1efb0072d86ec,11,29),(0x5d0a66a4abd074fa06,11,55),(0x6e13c8749b1e86a24,13,19),(0x4d5a3fcd7a4d9113c,13,36),(0x78c862f5811f1c554,13,46),(0x3fe93fe8f993b636d4,13,50),(0xc16bafed370e8b230,13,55),(0x31196d13e050b2700e,13,56),(0x125b39a137be811350,15,49),(0x9385701c67e22cc08,16,29),(0x25cd4b33fb5b4ab708,16,46),(0x5750e7f8af2618a49e,16,49),(0xd29ea9fefda7e3d0e,16,53),(0x558a0697699564eb6,16,55),(0xde9553e68d4d88974,17,17),(0xbc265992f3e271d9a,17,44),(0x1282bfe7b56c1d91b6,17,49),(0x209932536bd7721c94,18,34),(0x519ab9a612d341384,18,49),(0x8ec9b2386b3ceb966,18,51),(0x6775c232474df5a8dc,19,35),(0xdaf979375c15cb6a0,19,49),(0x659d4d9cd25269000c,20,36),(0x2abe68b4efc399d66c,22,50),(0x29ad3a5648c2f0ed4,23,49),(0xabd0f2d835cdf08a0,24,24),(0x5738cb2bb601361aa8,24,34),(0xc02574200b62fe78,24,39),(0x10c7fb3caaefb7bce,24,51),(0x6ab3db5555975619cc,24,53),(0x4d54491a953d4a6dc,24,54),(0x213ef664ae5b9e464,25,29),(0x18356e5af2ce1108d2,25,49),(0x35acc7c5c2312752a,25,56),(0xf136b1eadeb5ad0bc,26,50),(0x36a034d91d5db492e,26,56),(0xdec900e42114211bec,29,36),(0xe704abb2ee75d154,29,39),(0x1df6bb4352183b2a54,29,44),(0x16fc1dc027937dcaca,29,50),(0x7751f5b5438ae682e,29,54),(0x2d25f165b13d3060d6,29,56),(0xc09c75d171ed65230,31,34),(0x91fd4ad24a511ca64,31,35),(0x9ed160022ea5f714c,31,49),(0x1adf3a87051c8550,32,39),(0x263aee2c1d95bf0670,33,49),(0x249198c2b016c192f4c,34,36),(0x1118af62b4fd51a52,34,39),(0x63320af930196b408a,34,46),(0x90e74847b253a3c362,34,50),(0x636769209dd0721542,34,53),(0xa80e1554b18d079d6a,34,56),(0x1713aea4cf72c8fe46,35,50),(0x1716fd50ec5441baec,35,56),(0x3cb146a3683cc3b96,36,40),(0x3f6b88c7bfb101934,36,43),(0xb3e41171442b63b480,36,49),(0x109e0bec37504bc7352,36,53),(0x6ec86043616bc8,39,39),(0x19ad9dd0b894c2713,39,44),(0x12e3024a0216b790d,39,55),(0xc3194a935275304b,40,53),(0x4cd5d732bd3772c3,41,53),(0x14c7cd8b2c53ebc75b,44,44),(0x603c16272a1918a2f0,44,49),(0x1e6424f2c9882c2428,46,53),(0x29d1cd684741fe73c4,47,47),(0x8cb8a1351198e7faa2,48,56),(0x13e53fa651060854f4,49,49),(0x9b2b0cf376cee4c71f,50,53),(0x1a8fb65d11e26241d2,50,55),(0xd692ebf2d4efe160a6,53,53),(0x70d7822771f8705574,55,56)]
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
theorem conclusion : AffineWireTree.Solves t15982 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15982

namespace W113Vega13.C00.N15983
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15983
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15983.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x146e97485ec84b0fe,0x11012000011,[.raw 2 0x3d77ff5 12 0x1350201330131012c020b08]⟩,⟨2,0x1d7be5b5fff800e6,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201360131012c06]⟩,⟨2,0x56fe7562ae978314,0x21011000011,[.raw 2 0x3f75ff5 10 0x135020138020c020406]⟩,⟨2,0x482581b33079937c,0x1120100111100,[.raw 2 0x17df55f 10 0x138020c020406013502]⟩,⟨2,0x7c153f348699cca0,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201330131012e020b08]⟩,⟨2,0xe64f1c2b783d7916,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,0x314c848fa1df9486,0x110010001112,[.raw 2 0x35f7f57 12 0x132020133012f012e020c08]⟩,⟨2,0x150da80e9e021806,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013602]⟩,⟨2,0x67e26d4ec8acb848,0x120100101100,[.raw 2 0x37df75f 19 0x138020531052b0220021d02190218020d0a0f]⟩,⟨2,0x773e04b21d65a590,0x110100201100,[.raw 2 0x35dff5f 22 0x13802012a01290128012701261421141a461901af11]⟩,⟨2,0x15a97a7a53782880,0x1001010101112,[.raw 2 0x1f77757 12 0x1330131012e020b08012f02]⟩,⟨2,0x27139b5cd87b5f8a,0x1010010001211,[.raw 2 0x1df7f75 25 0x13102053805360535052e142c0a23061d06180411040e1e15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15983.length) := [(0x1fd4f43e9124e9de0,1,13),(0x38a675384d7398cf4,1,14),(0x2c846ff4a86b1dbb8,1,17),(0x55f9e82b5c459bba4,1,24),(0x2bb58f888ac55857c,1,25),(0xbd2f548db46a8af0,1,26),(0x20a6ac2de96749b8c,1,33),(0x19f2c374c44c6898,1,38),(0x1e5afde3dce4a5b0,1,39),(0xdab4d97d6463870c4,1,44),(0x25c80dc019a78c330,11,24),(0x8f1df994ad9fa8754,11,29),(0xf2bf46f20c45fcfc,11,55),(0x184d31f98d99e691c,12,17),(0x7df64c7bfc21ee5c,12,51),(0x384ecdbd03366fb0,13,29),(0x287ac9752252e438,13,36),(0x10341819ac642d56a,13,46),(0x215744ef05c2e433a,13,49),(0x1698798d261dfcbc2,13,51),(0x63b5016d757e9fbe8,15,36),(0x469cef719c48b428,16,24),(0xf6f29660d7c69824,16,46),(0x38f70fdef504bc5bc,16,49),(0x170f7fa33bb50cb7c,16,55),(0x100e57bd4bf6ae784,16,56),(0xc8c7e0108fb76b8,17,39),(0x111888401863e2762,17,44),(0x188b2c0f94402b8be,18,49),(0x2836b33c67579daa,18,55),(0x182f35dd382fce678,20,36),(0x216f394bbee0959c,20,50),(0x3e1508e35a3db1be4,22,50),(0xdf58d17d31901408,24,24),(0x182128bfe0e62bb4,24,25),(0xcf57689fc96fa0,24,29),(0xa0b6a6040d748a6,24,46),(0xe72471e2bfb89b7c,24,50),(0x4bbcd8d4f27d137e2,24,53),(0xdbe59771fcef14f2,24,54),(0x7cdfde799b7554ac,25,29),(0x26895bf1cd16e7c1c,25,46),(0x2ff87a7c81da20c8,25,49),(0x14ee5fce599543d8a,25,56),(0xa69bbd6c1a6f36f74,29,36),(0x173e715fd86d67b8,29,39),(0x17a513f78669991e4,29,44),(0x4c4277fb69ded3d2a,29,50),(0x80635560060cf996,29,53),(0x277fd7027139b560,29,54),(0x5540337f2390773c,32,44),(0x1c0125b81df09acf0,32,49),(0x167a164e94f9e565cc,34,36),(0x322f2aed3a14dd00,34,46),(0x664c73efa724737bc,35,36),(0x4e41e5e0230de4df0,35,49),(0x3b2037f51ac56b1bc,35,51),(0x3848662e0920ca9a2,35,56),(0x9bb9ffd05347ad0f0,36,49),(0x144e7d151c454eb816,36,53),(0x4f109a1920686306,36,55),(0xb539ab893ae345,39,39),(0x6b70ef3d004bb91,39,44),(0x25baacafdf9f102f,39,49),(0x2da2a3b9e05ee43b,39,56),(0x23e2a29f2f6d3a4,40,50),(0x106f60b7a14632e22,44,44),(0x74cb5d0ecd903f598,44,49),(0x314937a2506572b73,44,51),(0x7f74c3c820b902832,44,56),(0xea6a843ad4485227,46,53),(0x3a13a593018e07d0d,47,51),(0x206bfad79f48b436b,48,54),(0x25099f2a187c03bf6,49,49),(0x328d0b9ce58bd2031,50,50),(0x2e1bcb0bd8eb011b9,50,53),(0x235463bd8ddac72b7,51,51),(0x82cf9cd6d42f1669c,53,53),(0x281b8d4ebbd91f027,54,55),(0x37a3e4764449598b2,54,56)]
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
theorem conclusion : AffineWireTree.Solves t15983 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15983

namespace W113Vega13.C00.N15987
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15987
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15987.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,46361,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0x3bda8,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,66946,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330132012c06]⟩,⟨2,0x1e91a,0x1001010101112,[.raw 2 0x1f77757 12 0x1330131012e020b08012f02]⟩,⟨2,77780,0x1001210101100,[.raw 2 0x1f7775f 12 0x1380133013206012f020104]⟩,⟨2,36911,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,70766,0x110010001211,[.raw 2 0x35f7f75 10 0x1320201330130012c06]⟩,⟨2,0x2a956,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013302]⟩,⟨2,11803,0x1100100111200,[.raw 2 0x17df57f 10 0x135020137012e012b06]⟩,⟨2,0x23501,0x110201010001,[.raw 2 0x35fddfd 12 0x12f02013801330132020108]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15987.length) := [(1649,0,0),(4934,0,1),(6131,0,2),(5643,0,3),(3476,0,4),(5917,0,5),(5590,0,6),(6040,0,7),(5566,0,8),(5925,0,9),(5534,0,10),(5448,0,11),(5794,0,12),(1832,1,1),(5269,1,2),(0x2837ab,1,3),(5409,1,4),(6018,1,5),(4994,1,6),(5380,1,7),(4887,1,8),(5091,1,9),(5156,1,10),(4630,1,11),(5705,1,12),(0xe95fa,1,29),(0x55855,1,31),(0x569a7,1,36),(0x1ade1,1,39),(0x17e05e,1,44),(0x13a44f,1,53),(0x364d46,1,56),(2267,2,2),(5567,2,3),(6134,2,4),(5113,2,5),(5061,2,6),(4745,2,7),(5208,2,8),(4846,2,9),(5237,2,10),(5281,2,11),(5259,2,12),(1783,3,3),(4558,3,4),(4960,3,5),(6001,3,6),(5073,3,7),(4993,3,8),(5466,3,9),(5853,3,10),(5123,3,11),(4457,3,12),(79645,3,13),(0x809400,3,35),(0x27225,3,48),(0x49388,3,53),(0x159cb4,3,54),(1330,4,4),(6004,4,5),(6488,4,6),(5654,4,7),(5188,4,8),(5873,4,9),(6469,4,10),(5213,4,11),(5154,4,12),(2248,5,5),(4681,5,6),(5299,5,7),(5627,5,8),(5411,5,9),(4688,5,10),(5748,5,11),(5288,5,12),(1896,6,6),(5602,6,7),(5794,6,8),(5535,6,9),(4058,6,10),(5844,6,11),(6070,6,12),(2329,7,7),(4915,7,8),(4816,7,9),(5654,7,10),(4966,7,11),(4888,7,12),(2380,8,8),(4894,8,9),(5756,8,10),(4682,8,11),(4796,8,12),(2339,9,9),(5464,9,10),(4830,9,11),(4926,9,12),(2030,10,10),(5724,10,11),(5804,10,12),(2257,11,11),(4776,11,12),(2230,12,12),(0x3c9ca,13,46),(35385,13,51),(0x24a51,18,54),(0x3bb4b,24,25),(31973,24,39),(64452,24,44),(0x4cd6c,24,46),(0xa87e4,24,49),(0x7480b,24,54),(0x2090a,25,25),(0x6a4c1,25,29),(0xf0ee1,25,35),(5275,25,44),(79461,25,47),(0x114b4c,25,49),(0x91ec1,25,52),(0xbf929,29,36),(77819,29,44),(0xd100c,29,50),(93117,29,51),(0x53891,29,54),(12905,31,35),(0x20d4b,31,49),(46926,33,54),(2775,34,39),(0x414c99,35,36),(0x1d90d,35,39),(0x244b9d,35,43),(0xb7055,35,46),(0x11b852,35,50),(0x11525b,36,49),(37728,36,53),(0x2de77b,36,55),(306,39,39),(18796,39,46),(51410,39,49),(11922,39,52),(1387,39,53),(60068,39,55),(0xf0a03,43,49),(0x1a6fcc,44,46),(0x11c8ea,44,50),(0xef53f,45,49),(0x5a422,46,48),(0xd6423,46,49),(0x2cdfe,46,53),(0x1d0b12,46,54),(0x2fb5a,46,55),(0x1599cc,47,54),(0x9a1c9,48,50),(0x2b4a5,49,49),(0x17fde2,49,50),(0xa6e93,49,52),(0x13ac62,49,54),(0x8a30f,50,50),(0x97bf9,50,53),(0x2d856,50,55),(0x60169,51,54),(0x6c9d6,52,54),(0x101fcc,53,53),(0x5e094,53,54),(0x1d345,53,56),(0x96cf2,54,55),(0x993eb,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(133,![1,6,-6,7,12,-20,-40,9,21,20,-24,29,28]),(148,![18,40,-2,-27,3,-20,8,-7,5,0,3,11,-17]),(1680,![15,1,-16,33,40,-8,-18,-3,9,-13,-20,8,8]),(486,![32,-2,-38,0,3,12,22,-40,-19,-25,40,-11,-11])]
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
theorem conclusion : AffineWireTree.Solves t15987 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15987

namespace W113Vega13.C00.N15988
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15988
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15988.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x29f31,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x1c162,0x120100111100,[.raw 2 0x37df55f 8 0x137022204012b02]⟩,⟨2,71062,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,32011,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330132012c06]⟩,⟨2,5510,0x1100100111200,[.raw 2 0x17df57f 10 0x135020137012e012b06]⟩,⟨2,8912,0x11011000211,[.raw 2 0x3d75ff5 10 0x137012e012b06013502]⟩,⟨2,0x3a11f,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013302]⟩,⟨2,89982,0x110010001211,[.raw 2 0x35f7f75 10 0x1320201330130012c06]⟩,⟨2,68680,0x1001010101112,[.raw 2 0x1f77757 12 0x1330131012e020b08012f02]⟩,⟨2,0x309d2,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201330131012e020b08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15988.length) := [(2780,0,0),(4485,0,1),(3656,0,2),(4753,0,3),(4834,0,4),(3468,0,5),(4225,0,6),(4715,0,7),(4748,0,8),(3636,0,9),(5933,0,10),(5258,0,11),(3920,0,12),(2245,1,1),(4392,1,2),(4453,1,3),(4653,1,4),(4631,1,5),(4942,1,6),(4397,1,7),(4756,1,8),(4781,1,9),(4582,1,10),(0x40f5d,1,11),(4745,1,12),(0xb6228,1,18),(0x172ba1,1,24),(0x92b48,1,25),(0x67f42,1,29),(0x18c87,1,31),(10018,1,36),(0x4d0960,1,44),(0x103093,1,47),(0x18011b,1,50),(2332,2,2),(5177,2,3),(4260,2,4),(4796,2,5),(5185,2,6),(3756,2,7),(4834,2,8),(5607,2,9),(4489,2,10),(4625,2,11),(5982,2,12),(2301,3,3),(4767,3,4),(4433,3,5),(4446,3,6),(4303,3,7),(4671,3,8),(4522,3,9),(4438,3,10),(5170,3,11),(3935,3,12),(0x57f5a,3,44),(0x3a72a,3,56),(2687,4,4),(4930,4,5),(3897,4,6),(4866,4,7),(5078,4,8),(3247,4,9),(4405,4,10),(4407,4,11),(4438,4,12),(2909,5,5),(4761,5,6),(4612,5,7),(5030,5,8),(5341,5,9),(3257,5,10),(3901,5,11),(5486,5,12),(2348,6,6),(4918,6,7),(4165,6,8),(5509,6,9),(4350,6,10),(4593,6,11),(4751,6,12),(2387,7,7),(4642,7,8),(4717,7,9),(4736,7,10),(4114,7,11),(4722,7,12),(2295,8,8),(4057,8,9),(3995,8,10),(4241,8,11),(4772,8,12),(2905,9,9),(4181,9,10),(4031,9,11),(5099,9,12),(2884,10,10),(5411,10,11),(3303,10,12),(2428,11,11),(4633,11,12),(1915,12,12),(0x49159,13,46),(0x1df82,18,54),(0x232e4,18,56),(37719,19,24),(0x623d7,19,56),(63625,24,25),(38254,24,29),(0x77bbd,24,36),(0x48267,24,46),(12110,24,50),(0x6c40b,24,54),(50934,24,56),(0x46182,25,29),(0x131fee,25,49),(0x21110,25,52),(0x215c0,26,54),(8084,29,29),(0x8a9a8,29,36),(0x36e0a,29,43),(0x1dc9a,29,50),(0x89582,29,51),(0x3b345,29,56),(0x7e0da,33,54),(0x3c3e7c,34,36),(74861,34,39),(0x51348,34,54),(0x283b3f,35,46),(0x3203e0,35,51),(0xe4196,36,44),(0x2bca96,36,48),(0xfad21,36,54),(0x2510d8,36,55),(527,39,39),(62034,39,48),(77490,39,49),(49105,39,52),(16078,39,55),(79037,39,56),(0x9ac49,43,49),(0x8eb3a,43,52),(0x36d43,43,56),(0x699cd,44,46),(0x147f64,44,50),(0xfa3d2,46,48),(0x959f0,46,49),(40734,46,53),(0x158528,46,54),(0xcb529,46,56),(0xf7569,47,54),(0x30345e,48,50),(0x2d018,49,54),(0x13d88b,49,56),(0xa6c58,50,52),(0xbfbc5,50,55),(0x1223b9,50,56),(29117,51,53),(0x6a651,51,54),(9214,52,54),(0x380c1,53,54),(0x75296,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(965,![5,-9,-8,-5,-16,16,31,5,-11,-21,11,-40,-5]),(61,![7,-2,28,-13,-3,-6,-8,-4,15,-40,-1,8,-5]),(3243,![6,-12,2,40,14,11,-28,12,-18,-19,-8,-12,11]),(1311,![7,-1,-31,-26,-14,10,24,35,-17,5,12,-40,-13]),(8046,![1,1,3,-2,-1,1,-1,1,0,0,-2,1,-4]),(1147,![5,7,32,-18,-5,7,-7,13,-5,-5,-16,8,-40]),(247,![1,0,15,9,-40,-24,16,-5,-21,26,31,19,-5]),(38,![15,18,21,36,-16,9,-35,26,-40,-22,-1,-23,28]),(1653,![40,-4,-23,2,18,-32,-16,0,-3,-33,29,14,-23])]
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
theorem conclusion : AffineWireTree.Solves t15988 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15988

namespace W113Vega13.C00.N15991
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15991
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15991.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x382b43fbd465a283277d58,0x2110010000111,[.raw 2 0x35f7fd5 8 0x138020b04013302]⟩,⟨2,0x159cef68117bd51bf760976,0x110010001211,[.raw 2 0x35f7f75 10 0x1320201330130012c06]⟩,⟨2,0x93bf9f30d2d9bc025dcb5c,0x110210000111,[.raw 2 0x35f7fd5 25 0xa380537053605350a32052c0a24041d041b02181415013302]⟩,⟨2,0x11e3ed42b1784a3b7524f0a,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x1d4ce770a816b63269fef6,0x1011010001211,[.raw 2 0x1d77f75 10 0x1330132013006012c02]⟩,⟨2,0xbcff36d8a781625ef974ae,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330132012c06]⟩,⟨2,0x27a6d16a851cc2ae47ee3f4,0x1001010121100,[.raw 2 0x1f7775f 8 0x13902012f020104]⟩,⟨2,0x18512f1550a56ee619cd66,0x100102111100,[.raw 2 0x37df55f 10 0x1330132012c06012b02]⟩,⟨2,0x6be28f27a23942800fff3e,0x100101210100,[.raw 2 0x37ddddf 29 0x12c021e3728363733143223311e23101d04191c1602120210080d6419]⟩,⟨2,0x186ff959309a7d9e131a84,0x100101110200,[.raw 2 0x37dd5ff 10 0x12c0201330132013006]⟩,⟨2,0x65cdd5ba6d7be0fb142c54,0x1020010000111,[.raw 2 0x1ff7fd5 28 0x1380273395036733323320527462332204e1d321c041a120d02c017]⟩,⟨2,0x1a2628f2eee7b68e531c14,0x1001010101112,[.raw 2 0x1f77757 23 0x537053305321e311e2e01270a1a0a1202113c13012f02]⟩,⟨2,0x9728998303c65af354652e,0x1001010121110,[.raw 2 0x1f77757 8 0x139020104012f02]⟩,⟨2,0x16c940fa263f726ed8f9da,0x110101010002,[.raw 2 0x35dddff 23 0x12f020537053305321e311e2e01270a1a0a1202113c13]⟩,⟨2,0x125437a76cab557613ef38,0x1100100211100,[.raw 2 0x17dfd5f 23 0x135020a3605330f2e142b0a2302210420021d02191413]⟩,⟨2,0x8f1bbbb689c7cec678f808,0x110101011102,[.raw 2 0x35ddd5f 25 0x5390a330a320a31142f052e02210220021b04111415013702]⟩,⟨2,0x8af427a8a5daf47ffd3240,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013702]⟩,⟨2,0x1d2ce00cd5084280cc9c6a,0x1001010101012,[.raw 2 0x1f77777 25 0x137013301320605380f2f052e0221022002180211020e0f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15991.length) := [(0xd4e95cf1d4a09663a9ba9c,1,19),(0x251a95d6b914ef838fe8db0,1,29),(0x8ccf0e31a408ad5bbf669c,1,31),(0x1f8dfb4a49ca7b0da077b34,1,33),(0x7b2556f426fe6b7d6adac,1,41),(0x1422065d858be7bb10d0ee,1,42),(0x1c92efb3ce4712a9043cc8,13,13),(0x44afc9764c9ff16d6da39c,13,29),(0x18ac9a457c59a601f8fa0f8,13,55),(0x1cd1d7ec56dbd2a66b55be,14,39),(0x3d4893a9efbf4ef3b59c648,15,50),(0x53b411332b53df984a6454,16,29),(0x16bd00fa0a251a728b696c,16,50),(0xb8f7978ae0246545704270,17,50),(0x30fe8ac22880601590aa084,17,53),(0x23cd12be42aab482b1a4c8,18,53),(0x1ac317829ea5a49560d5b14,19,29),(0xac34b86935ea5d5cb2782,19,53),(0x1513434540ddc3b365516ac,20,44),(0xcb7d1b9023bc5f0e2894ec,20,56),(0x16ebafd45d84d332dfffb6,21,54),(0x169de02560febd442416d48,22,25),(0x11a7a653913c33b051725d2,22,44),(0x50296a5cc4aacf3cf5f3140,22,54),(0x38b2ed2b81c88dea4a553be,22,56),(0x2186c921c037523bfc6d5aa,23,56),(0x4b15d4d563eb236028ed84,24,24),(0x39a5b2e17e3ab045e59c2e,24,39),(0x243f8ee44e32e66dc219776,24,54),(0x5896c3a317b3336f0c30e06,24,55),(0x6110ff33243500ff961c540,24,57),(0x6839c416f77c72362de878,25,43),(0xe60870c74865619c2af94a,25,52),(0x3796b50da7d266f3ecb4422,25,57),(0x25c4f82a1fa0c2213c1d168,26,50),(0x274f2072d47408f9935d506,26,55),(0x3d9b970433b09b5b8a953ec,26,56),(0x2ca20a0a8cecfcac4d4cd62,27,54),(0x2ace34f329598f0103f3c28,28,54),(0x7665a893f1cd93e7337fe0,29,29),(0x73b486726c35378d39f1c,29,39),(0x128da0cf9e79f3f9f7378c6,29,53),(0x15ddd07cef014ac3d7a94fe,29,55),(0x41ac0059951ce68232fbd44,30,51),(0x2c5e43698a42273dfb7c24,31,32),(0x4ccaeb8da0267655719b70,31,35),(0x1dd28bd42fd21c04192536a,31,49),(0x136f999b82004b43c4d5c36,31,53),(0x4a2467381f4a73d5680e5be,31,57),(0x1605e0b13a7274cd16a7c30,32,51),(0xd058ad251b50efa711b396,32,54),(0x1c54e1b93da75f33633ea0,33,39),(0x1295b0b48641ba7c244a116,33,49),(0xf02abcbcc374f3a1c14406,33,51),(0x1c3c8d58dabf615792021a6,33,53),(0x4c6c69242650df5fe508c3c,33,54),(0x7a9c3b205d72c47238253d,38,51),(0x306b6018e28417cf5138a,38,54),(0x305ee9719aced56c95e2f,39,39),(0xa2a2e865574dfc708f4913,39,44),(0x4806335843c8a1d31f2f6f,39,46),(0x2c7ad648be5b13dd84fd43,39,48),(0xc28428427b8164b6d8651b,39,56),(0x63c6d57bffca3f7a39a65c,39,57),(0x1f74234441f6f5a3a4d59,40,51),(0x10ee3601f47a61c780d72e,40,56),(0xa58d777040e2320fac5173,41,51),(0x44cba3e825d74e07e917ba,41,55),(0x3fe29ae24f60be724137c,41,56),(0x81c68c89cc2cbf11cb5520,42,50),(0x1d7d01284d953b1a30c65d,42,56),(0x5c10f93478db0328934ba66,44,46),(0x363e0572653c9dae135671,52,52),(0x705d81dee4321f463ebebde,53,53)]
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
theorem conclusion : AffineWireTree.Solves t15991 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15991

namespace W113Vega13.C00.N15992
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15992
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15992.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x13a39750adf85290c94,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330132012c06]⟩,⟨2,0xfb24fa6a0b18906638,0x1011010001211,[.raw 2 0x1d77f75 10 0x1330132013006012c02]⟩,⟨2,0x8e8fbc11c432873f24,0x110010001211,[.raw 2 0x35f7f75 10 0x1320201330130012c06]⟩,⟨2,0x837b1fc54df0aa4f34,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013302]⟩,⟨2,0xe1304b42be8fe59dc0,0x110210000111,[.raw 2 0x35f7fd5 32 0x191397d380f372336373501b432142e462c03291c1d241b4818028e19013302]⟩,⟨2,0xa366a676b67f7a869c,0x2110010000111,[.raw 2 0x35f7fd5 8 0x138020b04013302]⟩,⟨2,0x21c12cd7fcb0dc34104,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,0x6e0ea6b3e54cc7d810,0x1011010200011,[.raw 2 0x1d77ff5 31 0x196380196374b364b33022903260196233c1d321602931301330132012c06]⟩,⟨2,0x2ce4d59e65fb63429ec,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x16f8eda4c5068c8b34,0x110201010001,[.raw 2 0x35fddfd 27 0x12f020a391437053305320531052e012706210e18021114012317]⟩,⟨2,0x5316b9249ce81c515c,0x1001210100110,[.raw 2 0x1f777d7 31 0x233937383237142e232c03270e1d2c180213061146016e1701330132012f06]⟩,⟨2,0x97b8e041b1b701fa50,0x1001210101110,[.raw 2 0x1f77757 27 0xa391437053305320531052e012706210e18021114012317012f02]⟩,⟨2,0x357431ce08d8b8a918,0x110101210100,[.raw 2 0x35ddddf 28 0x323832307d2c0329022632225020141d0a1501fa1301370133013206]⟩,⟨2,0xadca683d606e37fc48,0x110101011102,[.raw 2 0x35ddd5f 25 0x5330a3205310f2f052e052b02210220021804110f15013702]⟩,⟨2,0xb8496c019d74edc764,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013702]⟩,⟨2,0x12e23d7eb64d53b0a4c,0x100102111100,[.raw 2 0x37df55f 10 0x1330132012c06012b02]⟩,⟨2,0x1f3ebc0ba00cbb6092c,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x80466d8bddae6ff698,0x1001010101112,[.raw 2 0x1f77757 23 0x537053305321e311e2e01270a1a0a1202113c13012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15992.length) := [(0x2035530e597a81d1ae0,1,29),(0x37bc7e639ed0329f48,1,33),(0x1e4476e8cf615e14860,3,38),(0xe0f485afeb544b8278,13,13),(0xa24be1057f829e1a48,13,24),(0x796b0a64e344de86b0,13,25),(0x1ba108f9d0d7078b2e0,13,29),(0x7ec255a01e2ae06bac,13,50),(0x3c77b68b9d2e2c13964,13,51),(0x3409f23f8b974aba4,14,39),(0x54932d0c0aaaef85ed8,14,50),(0x4e49d6d8d89ab3288c,15,50),(0x5bd6522db1f1483cea4,16,50),(0x4646adc592500c9bd4,17,39),(0x3e937629afce5034810,17,53),(0x2714764cc575c66568,19,50),(0x2704ab70675d4d64b78,20,25),(0x299367bbe80de5dd7a0,21,35),(0x2c6dd51602536ae61f0,21,54),(0x4cde99ebc5ef283a85c,21,56),(0x993787361af1316c18,22,25),(0x1bcc29919f510d7c880,22,50),(0xadc75b949d368f3c50,23,54),(0x1ba8592ab5616093800,23,56),(0x5ba18a5aaed74d5acc,24,38),(0x6a5da1f533c885ce64,24,39),(0x3c14a7655d734f5c350,24,54),(0x98e52e33cfa6ce3370,25,29),(0x2a832d6ea78c0028c8,25,32),(0x6718da9b57481a16f08,25,35),(0xf42d696657a8b781c,25,38),(0x3d2eea807ca8ff8e69c,25,43),(0x3ebc1f25efefd2da510,25,51),(0x178d6b68565530ea638,25,56),(0x41884896c01dd972be0,26,53),(0x1f37a818162b1c3d0bc,26,54),(0x11305c66f8514fede84,26,55),(0x1ae7b0302354a13e3cc,26,57),(0x2d8767d12278d46b3c0,28,54),(0x343779aed51e9a816e,29,39),(0x3303c0353ca2383b248,29,44),(0x1edf1c1d16838fe120c,29,53),(0x6595d9555afa943d180,29,55),(0x381afdbc8130b065b48,29,57),(0x4e7812b1414ba7cad0,30,32),(0x188304cfa6684756bec,30,51),(0x80eeada7274b6ab9ea0,31,35),(0x354e002c6c26be5eeec,31,56),(0x22f14f2ae6189b8b600,32,32),(0x417bf6b5b98f6b7e90,32,49),(0x3eba78571428b6d86d8,32,51),(0x196557e973ebd720534,32,54),(0xb50439a87fc5f6208b4,32,57),(0x6a3546c5095708232,33,39),(0x5fea2bcb57fe91872ac,33,50),(0x17777c802a52ed95aec,33,53),(0x3e88597c17e53efc328,33,54),(0x85ccff987467f4e8434,33,57),(0x527d9bda95a5a74f0,39,39),(0xfec7a279648d67fd75,39,44),(0x139e04ac5052e9f2b4,39,46),(0x80f8e05f067b04d84c,39,48),(0x49adc34bdc7d49e9b2,39,50),(0xdc2d85fe021d3b639f,39,56),(0x6620ce5b98290ceaa,40,50),(0x68c6491df3825592ca,41,50),(0x11ab4d60edf46cae6,42,56),(0x2e20bed244a2821740a,44,46),(0x1ba5663767197941ca0,46,56),(0x7db665cbb0655637f4c,48,54),(0x15a6d25e48c39325648,48,55),(0x171b4c181607144dca2,52,52),(0x3da98a20fbb64c042b4,52,54),(0x68d32c801f6260f49be,53,53)]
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
theorem conclusion : AffineWireTree.Solves t15992 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15992

namespace W113Vega13.C00.N15994
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15994
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15994.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1f0211d1fd61c02668e,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330132012c06]⟩,⟨2,0x2b8255a1d1ff18529c4,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x47ef2d641cb7f41c55a,0x1001010121100,[.raw 2 0x1f7775f 8 0x13902012f020104]⟩,⟨2,0x1216284d8dc9af33618,0x100102111100,[.raw 2 0x37df55f 10 0x1330132012c06012b02]⟩,⟨2,0x70997434f97fdf2d62,0x1001010101112,[.raw 2 0x1f77757 23 0x537053305321e311e2e01270a1a0a1202113c13012f02]⟩,⟨2,0x112530955718e87d40c,0x1001010121110,[.raw 2 0x1f77757 8 0x139020104012f02]⟩,⟨2,0x1159de8045094bd5c96,0x110101010002,[.raw 2 0x35dddff 23 0x12f020537053305321e311e2e01270a1a0a1202113c13]⟩,⟨2,0x1675b52bf2392158e50,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,0xe7c59af46cc325b478,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013302]⟩,⟨2,0x17ec1d8a5958b3b135a,0x110010001211,[.raw 2 0x35f7f75 10 0x1320201330130012c06]⟩,⟨2,0x9f0714fce1a67d9648,0x110101011102,[.raw 2 0x35ddd5f 25 0x5390a330a320a31142f052e02210220021b04111415013702]⟩,⟨2,0xaf7c15a00194f49e62,0x1001010100012,[.raw 2 0x1f777f7 25 0x1370205390a330a320a31142f052e02210220021b04111415]⟩,⟨2,0x203d4b2dba0cf584ca,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13702012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15994.length) := [(0x143fc7e3405cec104cc,1,19),(0x6ed99d821013396634,1,31),(0x709653f54d831099f58,1,33),(0x15e46b919c5a5b0a8c,13,13),(0x2c7288dbdf1dc92cdfc,13,29),(0x8418cf9d6e74f1d0ca8,13,51),(0x6b78dc648b7feb40ada,13,55),(0x8d8d18646d29820f40,13,56),(0x45bd6ea310d62a22c4c,14,50),(0x2d1d7d8c28f56460960,14,57),(0x1364aa3bd311b79503e,15,50),(0x1f4542a3c10a838be4,15,55),(0x5ab93154655b2f01606,16,50),(0x5c4e7f544b0f1609de6,17,53),(0x2161037a55d44cab650,17,54),(0x73e0a612aa4b61d6bc,19,29),(0x1697ae1717c0e15d4ee,20,44),(0x2a9dea405453bdbaf60,20,55),(0x2042a979c2a1776ba60,21,49),(0x2c56d7fd17f1ec220da,21,54),(0x206315ebddb1146ed48,22,25),(0x903f96a7fce2b7c21c8,22,44),(0x47c8998d0cb56124450,22,49),(0x5902ad095b630d41e14,22,54),(0x58bd09c25abb69ecde,23,54),(0xeba738f50572451d28,24,24),(0x6b834324b238a0b40e,24,39),(0x2a25b50b0352301fc8a,24,53),(0x7e5373bc7c6f18b1872,24,54),(0x1d7de4c4fcb3ca4172a,24,55),(0xa0f9e3c5e7c12076b02,24,57),(0x22bd1e0ab592f9b23a,25,43),(0x593b218768b5efbc46c,25,48),(0x3a5da0269c8b51924a0,25,51),(0x383b6b960280b2e8f4e,25,52),(0x779cc764910ed8fc7d4,25,57),(0x5f55a669fe6279623d2,26,49),(0x27f9d52b355390b61ee,26,50),(0x25c189ee0dea260cee,26,54),(0x60ede63cc6a935a77bc,26,55),(0x5b9c42b21d36c426f66,28,54),(0x1aeac9fbef1415ff7b4,29,29),(0x50ab1c2b27def91c0f0,29,36),(0x34976af70b08746bc6,29,39),(0x7012fef9ed7792fe434,29,53),(0x35ee82785f89b71f12a,29,54),(0x41b9ba2917a4bc276e4,29,55),(0x3805f24911c1ee90552,30,49),(0x2a58ac1ecd9e365e16a,30,51),(0x24d220e648d9dacc8e4,31,35),(0x3c60533e374bd48f252,31,49),(0x29dac8d328a8506f04c,31,53),(0x4c1cc6481cecd9b638c,31,57),(0x7b5b5c261eabf4e534,32,44),(0x834c8976d259849e450,32,51),(0x37e35a52501df404734,33,53),(0x59ff93b23f291a2c08e,33,54),(0xd3a112b517fb79aa32,38,49),(0x63adcd0b7ad45f9cd6,38,55),(0x57c8a6d3a9754a2f6,39,39),(0x7154d5c4ec2333b8e9,39,43),(0x1bb17be0c8084ba25b8,39,44),(0x227cd3bb7f53d6f90b,39,46),(0xd82472ca062ab1d577,39,48),(0x7a831d56b8ef41d8cd,39,49),(0x7c6a98b854251fdcbb,39,57),(0x2e2edb7354095f1fa8,40,49),(0xa440b3976b0783099e,41,51),(0x5e442ea415c4db8e26,41,55),(0x33a7232b87454c688b,42,49),(0x36f6faabf9ba4906f5,42,50),(0x1005f7fbfa0789c50357,44,46),(0xca031bf33271b851318,44,56),(0xb5f7c34eb0c1caf153e,45,57),(0x55517086467d3234ec,46,54),(0x6d5cc766a39b59d1fca,48,55),(0x1d279faaecef261f40a,50,53),(0x3749e62d52d904a38c1,52,52),(0xd4c9f2402d441d61f89,53,53)]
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
theorem conclusion : AffineWireTree.Solves t15994 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15994

namespace W113Vega13.C00.N15995
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15995
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15995.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x78c572fd435ed8a711a,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0x2d5d8a80b9bf01bc5aa6a,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330132012c06]⟩,⟨2,0x27be2451f6af3cc44a792,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,0x128e9b535f56eb179c700,0x1001210101110,[.raw 2 0x1f77757 27 0xa391437053305320531052e012706210e18021114012317012f02]⟩,⟨2,0x1511e6a15dede03f8732e,0x1001010101112,[.raw 2 0x1f77757 23 0x537053305321e311e2e01270a1a0a1202113c13012f02]⟩,⟨2,0x1134b49c8fd96080cec1c,0x110201010001,[.raw 2 0x35fddfd 27 0x12f020a391437053305320531052e012706210e18021114012317]⟩,⟨2,0x3fedf4c4afe1a9bbf4d5c,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x523e0cf0526666a39358,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013702]⟩,⟨2,0xdf96d89f886d4c534d74,0x110101011102,[.raw 2 0x35ddd5f 25 0x5330a3205310f2f052e052b02210220021804110f15013702]⟩,⟨2,0x177d8ba28c69f89e937f6,0x100102111100,[.raw 2 0x37df55f 10 0x1330132012c06012b02]⟩,⟨2,0x41e3d6aab3b317f2a18ac,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x2aa7a429c1258d74d6e06,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013302]⟩,⟨2,0x6c9dfe8840a21a44fee2,0x1011010001211,[.raw 2 0x1d77f75 10 0x1330132013006012c02]⟩,⟨2,0xd869118fc84c9af384cc,0x110010001211,[.raw 2 0x35f7f75 10 0x1320201330130012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15995.length) := [(0x11e16be91a5404fc02884,1,13),(0x19a4d240c812114da8aac,1,39),(0x105b8417c31ef0a6e4c2,3,38),(0xd4ac5e65fbd48bd6107c,13,13),(0x4305dfe7a178b3f3b7b0c,13,24),(0x814b61abbdd9536e5d88,13,25),(0x96fda5b895637cabda84,13,50),(0xa89d4f682784caff8a42,13,51),(0x260e494b8689e6ac16bf4,13,56),(0xd41bb96633234520854,14,39),(0x91660a20938c373ed0fc2,14,50),(0x41f1e4ba5b37b772d992e,16,50),(0x2649513a4dc61b0dfa5a,17,39),(0x4ea1ed26b0cb88239d766,17,53),(0xb8419cf2424b9503fadc,18,53),(0x1573314607193f10b3460,19,50),(0xd21cfff1a05b0a619fe0,20,25),(0x15cd7d75e7d988c1eb500,20,44),(0x37c0d441d0464f089d48c,21,35),(0x5a0c2339226af11c085ae,21,49),(0x69d74dd6aaaf1febe1c6,21,54),(0x1afecd02d6dc7b96b1914,22,25),(0x9c0d1230f51e5c1625388,23,35),(0x1cba940b4d374b8281c7c,23,54),(0x22fd7b10f53bf76bc0dd8,24,24),(0x23ebfb3eafb0ea36c86,24,38),(0xa7731669f4e8d23da4ac,24,39),(0xa5318f493b013a2c943c0,24,54),(0x831f03033e1c96da77fb4,25,29),(0xbf05f554e6635cdbc698,25,32),(0x5a9d5abdd93b7a2acbf24,25,35),(0x7c7fddce84c52c301f0a0,25,43),(0x7fea9013278d450fa8fb8,25,49),(0x7a430ef1f68279f16b4ca,25,51),(0x32c48d11071df112f1cc6,26,53),(0x4db40f328d4f81beaebe0,26,54),(0x48a72140836c311931c64,28,54),(0x51210b66df2493b7694,29,39),(0x872920248c15555fd084,29,44),(0x35a6865a5242917f20474,29,50),(0x4535774d5e6359145d7dc,29,53),(0x1cf3e6eb418e50d4fd458,29,54),(0x62607e1ef6c0ff5e6601a,29,56),(0xb77429d1050646874f39e,29,57),(0x92174ce5fb261326505c8,30,35),(0x6dc48bb972d30f3cd6778,30,49),(0x238d65e93a3c9254c5f0,31,35),(0x6048d0e215bf7dbc7420,32,32),(0x3800da76b379b78cd323e,32,49),(0x5194866865207028f5148,32,51),(0x61c6aad6d1fabe4ae4582,32,52),(0x920cfdafd5e4a8a8db7ec,32,56),(0x118f0b09cd220239d4fe6a,32,57),(0xc19d46977fbabb3958e,33,39),(0x82366ff3e1567ef97a4dc,33,50),(0x998ce977d3329aedceec6,33,53),(0x405622694728510e7198a,33,54),(0x6befa967978386abb025c,33,57),(0x3076773984a31ce97e8d,38,51),(0x46229f2ebfe1224b1a50,38,56),(0x33cf504d9515a555cf8,39,39),(0x115b78029bfe6a7402025,39,44),(0x6561ee4e6afc9a357bd,39,46),(0x12a24f97034911a0ad8ba,39,48),(0x1bc80eef10b4b08b4dc0,39,50),(0x8a30a0c9eabca25c2447,40,49),(0x15010ccd333758bde865,41,49),(0x1c78c6489deba6454eb6,42,44),(0x259e9b8eb4818eb41fab,42,50),(0x13a9c8f3d81e4010c9bd0d,44,46),(0x127bf99fd660acae4dd46,44,57),(0x88efb93fc2e15a48c1fb2,45,52),(0xd058f21fc0960ab06a1b,47,54),(0x7f3bad65c33008f9b815a,48,54),(0x40674b4cb9f3e1cce9a11,51,56),(0x58630a8cd15a8b36a1b90,52,52),(0x881daa05d77ffcbd31954,53,53),(0xd1093b11d46a1c7646def,53,56)]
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
theorem conclusion : AffineWireTree.Solves t15995 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15995

namespace W113Vega13.C00.N15998
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15998
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15998.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1470f316d82504812a1c9bb10,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330132012c06]⟩,⟨2,0x342ea2db0171053f693e933ac,0x1000210101100,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,0x1d6cb0f38d9f20c55529f8ef2,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13802052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0xe3a7e339bcd6aa321c22cb3c,0x1000210101110,[.raw 2 0x1ff7757 10 0x138020104012f020904]⟩,⟨2,0x199428bbe3e6a71c371c3c50,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1300201330132012c06]⟩,⟨2,0x1354fa75249a7be87d9d12898,0x1001010100112,[.raw 2 0x1f777d7 14 0x135012e012b0601330132012f06]⟩,⟨2,0x1552c6130b53b3e382a6773a2,0x1001010101112,[.raw 2 0x1f77757 12 0x1330131012e020b08012f02]⟩,⟨2,0xddc1fb7306883a0e18bf74,0x100102111100,[.raw 2 0x37df55f 10 0x1330132012c06012b02]⟩,⟨2,0x1659b5ce730fbf560db6b9c62,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x1802111672eb3227ccfbbbc30,0x110201010001,[.raw 2 0x35fddfd 10 0x12f0201380209020106]⟩,⟨2,0x73efb36e044c1eadda8cfe5c,0x1010010000112,[.raw 2 0x1df7fd7 14 0x1370202330132012f012e020b0a]⟩,⟨2,0x854629b548b508a5d086111e,0x110201010011,[.raw 2 0x35fddf5 10 0x12f0201040138020904]⟩,⟨2,0x22669981f96464f8308fad1a,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013802]⟩,⟨2,0x97959cd4a168ff05478591f8,0x1011010200011,[.raw 2 0x1d77ff5 12 0x12b02220401330132012c06]⟩,⟨2,0x2cd2f25665af8ea6a5997306,0x111001210011,[.raw 2 0x357ddf5 25 0x52e3c230620021e0e1d021c021a04160413060d2d15013802]⟩,⟨2,0x460803ed32a226a192145faa,0x110010001211,[.raw 2 0x35f7f75 10 0x1320201330130012c06]⟩,⟨2,0x3f9c5e3f79fba1a1f641450a,0x100101211100,[.raw 2 0x37ddd5f 12 0x1330132012c06012b022204]⟩,⟨2,0xcdb0522364ec872639d45202,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013302]⟩,⟨2,0xc67439dbcdb6264727d54cec,0x2110010000111,[.raw 2 0x35f7fd5 8 0x137020b04013302]⟩,⟨2,0x25987b80527bf8645916de5e,0x1101001010211,[.raw 2 0x177ddf5 8 0x136020b04013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15998.length) := [(0x17470fbf8bb1967263f353d34,1,17),(0x100bc712e97e6034ea8b44558,1,39),(0x1e6724120a126b48840cba10,1,42),(0x17b73e8cabe18a20fe8cc934e,3,40),(0x1611c40d5efd6ce8b8bb9fa,13,39),(0x26c013349bffeaeb57d52db18,13,50),(0x338b157ca16a7c0020e8c8eb0,13,56),(0x20627b9be1f5196f0dfbe90d6,14,50),(0x3e13c8a175911bed586d37b2c,15,50),(0x1ea48d2ca1aeecfbbb2443298,15,56),(0x87644477f177883fcd876a9e,16,46),(0x698948d73f69c837b39144880,16,50),(0x3397ac690bddb501abaef3d4c,16,54),(0x18d078c7b62c2e91de27af15a,17,50),(0x328d27b7f997116df93758bbc,17,53),(0x521b9ad66163dc7c9b1b3c74,19,24),(0x187f8c53e2a12261079f40da0,20,46),(0x3c8d8a84b9cc367e6f5a5ed7a,20,56),(0x26312a74e63a18957a54d87dc,21,35),(0x480e6f6a60d9ffdb62f869176,21,50),(0x65efa00f2d030be60adec0f70,23,35),(0x27b8ef9919256ef3b22468ee4,24,25),(0x5d58d262ae63d08fd221018e,24,39),(0x2324d22084556bea9873b6d2,24,44),(0x1f46a579f5047221378a18dde,24,46),(0x350197dd9edae47eb165f5bbe,24,53),(0x7806663decc871959b40b97c,25,25),(0x1694181d5bd6ed867c83c3a74,25,26),(0x489e5d1570b6308cf73a694e,25,38),(0x816ca1fb749e01d19ef54924a,25,49),(0x47a414586265d3232dadc4382,25,54),(0x2cf2791b0e3e1a3c854723988,26,35),(0x31f474dd2cdd11f18aea76d8,26,39),(0x574407ba15deec8a226a47bf8,26,50),(0x1dcec0e8b06fb8fe0d7f6b86,26,53),(0x26d43c57bf9f23bdec99311b4,26,54),(0x290d4d24a713362f06bd018fc,27,35),(0x20af06092d7bf38b1bfa189e4,28,29),(0x192bcb87ca2994a4412d30d58,28,51),(0x3cd08fc2bcfc04be24481f084,29,29),(0x16b50a4329474d2d424bf2ec,29,39),(0x3a6f53d546413fa876732ce44,29,44),(0x34beaa6e5779120592efdad60,29,46),(0x259a406e9f2b679baff345378,30,54),(0x601b083f541fab10ff8b1a68,31,32),(0xd4d8cfdf153ab0c56dd42908,31,35),(0x54dc906a3f76501906cf157e,31,49),(0x40d94b8dcbf7604552986d34,32,39),(0x28b8f3c7272e79c2cf62a1fee,32,46),(0x30996a1a0a9ac92a54ee2e156,33,50),(0xe07b6e2568d59b01d7d3f85e,35,38),(0x587e2386133bebaf1b3636c2,35,40),(0x1394e7f119217ac81fe810af2,35,41),(0x1308309289f9f358813608bc8,35,42),(0x5bcc77c4fa9ce52e98eb5377,38,50),(0xb7f91251da97ed75ac1a1e8,38,54),(0xbc7d055c84d643b493480904,38,56),(0x719d9ab3f1ce0300157e29a,39,39),(0x459801e01d2c19543b5c34e0,39,44),(0x725745975857dbcb0fbe1812,39,54),(0x6d8a6e7ac79357348d5a6f8b,39,55),(0xf51036c035b5013f10b0cfb,40,43),(0x269323d7531bb3105b78540,40,50),(0x1ff3f53f3e4a7fd3f4e5a71d,41,46),(0x6ddc0133f1d3c0c136031eb9,41,56),(0x12491ec37c40b281257a589d,42,55),(0x76ac73da9d539d193e702498d,43,43),(0x2e2fd1ac9ef87210d6e1ad98b,44,54),(0x751e98fcb892671b936e477d1,52,52),(0x1a8b59f71915323872f0d6f36,53,53),(0x2eb1b8f3ba927c20cb07c68c9,53,54),(0x3ac922a1f4b693361fd5c9478,55,55)]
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
theorem conclusion : AffineWireTree.Solves t15998 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15998

namespace W113Vega13.C00.N16000
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16000.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xb8e59cf1e00520a1264,0x1010010000211,[.raw 2 0x1df7ff5 12 0x1370201330132012c020908]⟩,⟨2,0x72ad90829a9f09476e6,0x1010010000112,[.raw 2 0x1df7fd7 14 0x1370202330132012f012e020b0a]⟩,⟨2,0xfcc46954fbd51af52ae,0x2010010000111,[.raw 2 0x3df7fd5 8 0x137020133020b04]⟩,⟨2,0x1ef69a22b18af884ab48,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013302]⟩,⟨2,0x9abb547b17c2c00122e,0x2110010000111,[.raw 2 0x35f7fd5 8 0x137020b04013302]⟩,⟨2,0x7f58a28b9e8ac66d726,0x1020110101100,[.raw 2 0x1fd775f 32 0x3a93701af3503a93401fa334b31032a0a2807271e201e181e1005ee17013802]⟩,⟨2,0xd38f5f75c42830901a8,0x20110101100,[.raw 2 0x3fd775f 8 0x134020138020c04]⟩,⟨2,0x883b8bee4fa3e12c724,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201380135013406]⟩,⟨2,0x1413fb840cd4ca899096,0x120100111100,[.raw 2 0x37df55f 10 0x1380135013406012b02]⟩,⟨2,0xe4c11d0b2581e4a2670,0x1010010201110,[.raw 2 0x1df7f57 18 0x139013701330223080133012f012e020b08]⟩,⟨2,0x105492444747ecc8c592,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x8c79200ae32e05f8b96,0x1001210101110,[.raw 2 0x1f77757 12 0x1390133012e020c08012f02]⟩,⟨2,0x3b0a48add1307f2b456,0x120101010001,[.raw 2 0x37dddfd 12 0x12f02013901330130022308]⟩,⟨2,0x9ac906b1821a992a058,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201330132012e020c08]⟩,⟨2,0x97dfe590b1dedab3ace,0x110101011002,[.raw 2 0x35ddd7f 12 0x1330132012f06012e020c04]⟩,⟨2,0x75f5ef68c0cca90e902,0x1001010101112,[.raw 2 0x1f77757 12 0x1330132012e020c08012f02]⟩,⟨2,0xa4850dfbae22e5aed96,0x110210001110,[.raw 2 0x35f7f57 29 0x1390237376e331930462f372e142c0a250a2204190218061312127319]⟩,⟨2,0x3cd664072f6ff0854f8,0x1001010100112,[.raw 2 0x1f777d7 12 0x12e020c0401330132012f06]⟩,⟨2,0x6dc10d8a1ab6bea39f4,0x1121001010011,[.raw 2 0x177ddf5 8 0x138020c04013402]⟩,⟨2,0x609c9d83a193a5506a2,0x121001010011,[.raw 2 0x377ddf5 32 0x1380203a93701af3503a93401fa334b31032a0a2807271e201e181e1005ee17]⟩,⟨2,0x82dee5673b36496270e,0x1021001110001,[.raw 2 0x1f7d5fd 12 0x1330130012f022308013902]⟩,⟨2,0xc9245c9302d221ff8d6,0x120110001110,[.raw 2 0x37d7f57 12 0x1390201330130012f022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16000.length) := [(0x633c7453c8c43a3d66b4,1,24),(0x14b3cbb14c04cebee3b2,3,40),(0x1d2ab2febd396b1ea31a,13,46),(0x3ef02456e4d80cbbc056,13,50),(0x487409076093dd1e4652,13,54),(0x1600020edb14a4652394,14,57),(0x30e4065c62dc066f135c,15,50),(0x706371f948aec9e5e52,15,57),(0x2ca6167e230465789b8e,16,46),(0x28fcab126d3b37513e8,18,29),(0x536db7605eddd2148bf0,18,51),(0x183b93d32c207c65ff8a,19,53),(0x5339c3726110f30b6aa8,21,35),(0x3e5c6ab81f91c982450,22,35),(0x1f9e4a2399fc3631aaea,22,50),(0x1bffa59ec1176fa10318,22,55),(0x7ce973688b5fdb66af4,23,47),(0x2870afe955b50f0e2454,24,25),(0xaa1e1819c396200e25a8,24,35),(0xbe4f115953d24b6286,24,39),(0x1a1208b069d0a4d86116,24,54),(0x11a8e25a019f5180a38e,24,55),(0x17b77b8d9395aff78c24,25,26),(0x17742bfb3354d6a0ade4,25,32),(0x2e68b2be9d62b804cf8,25,33),(0x959dd7572162ef61cbc,25,49),(0x65e7a427346da70f200,25,50),(0xc5c0f55d6778310e4d0,25,52),(0x474a3d7cb79253e6d8c0,25,55),(0x383782bfc6189c06f48c,25,56),(0x4e445e3a6a7f7c021c0,26,44),(0x1f2e662135efdac418e4,26,50),(0x420e2074806939f9968,27,35),(0x215ed18bd878dde2938,29,29),(0x1639ff7714d804546034,29,47),(0x221f0404c69d82dd750,30,32),(0x335a8cefff7b4554e690,30,35),(0x166ec90765e94574a448,30,52),(0x7082c1085dfd36a526f4,31,35),(0x1ce00033e58e1bf70106,31,49),(0x2c3ffbc31073e0c1a78e,31,55),(0x222485730580b36039e8,31,56),(0x1eb0a28325a492525156,32,44),(0xe067f02b72d43a073d8,32,46),(0x2b1435fc5ee87ffed48,32,52),(0x1acb23c5e0266e7963e8,33,44),(0x8ea33b6099c1e3998d1c,33,57),(0x2b0a810af725c86c142,35,38),(0x6d5263dd9084d6bf64c,35,39),(0x37cbd88f72ed0c84b31,38,46),(0x1399c4e891b5b1826c,38,51),(0xd5b4d2259508d575ee1,38,57),(0x28ae2044add02a3997,39,39),(0x449aad9375858f1b9e2,39,46),(0x539c0f4ff1c2be65511,39,51),(0x241347d5690491041c,39,53),(0xef4e9f94b7b0e55772c,39,54),(0x9637005c310185e236f,39,55),(0x8cb0824d950c80a528b,39,57),(0x322152124f3e0f952d2,40,47),(0x2f8bf2254800be078e9,40,49),(0x690442c067ea529ca42,40,51),(0x14f3da925f30bdff11f,41,46),(0x2c9ab77a9c79cdc738,41,57),(0x11bdd364ab8b58a5afb,42,57),(0x3c88c950f07a6b16f97b,49,55),(0xb02f9d4722efae3d317a,52,52),(0xc9a4daeb1a42f631ea1f,53,53),(0x7ec4a53efffdeaa072,53,54),(0xb602430965629e473ef,55,55)]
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
theorem conclusion : AffineWireTree.Solves t16000 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16000

namespace W113Vega13.C00.N16002
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16002
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16002.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x45fd4f44d1ae1836c7b1e,0x110110201100,[.raw 2 0x35d7f5f 10 0x134020b040139020104]⟩,⟨2,0x3d52f9c17f99207fedda38,0x10110201100,[.raw 2 0x3dd7f5f 10 0x134020139020b020106]⟩,⟨2,0x1212e5e3bf9bc40b1debd8,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0x5d67db335fb6cc31addaa8,0x1020110101100,[.raw 2 0x1fd775f 24 0x643732355534233302280227062006170614019613013802]⟩,⟨2,0x49c408d8e7c7aabe09e86a,0x110102001110,[.raw 2 0x35dff57 8 0x13a020139020704]⟩,⟨2,0x2b609ed8a686db2aa1a00,0x10110201110,[.raw 2 0x3dd7f57 10 0x1340201040139020b04]⟩,⟨2,0x4b8d25b890a34d7d7e47de,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x253ed28664143f753f2d04,0x1121001010011,[.raw 2 0x177ddf5 10 0x1380135012b06013402]⟩,⟨2,0xd1fe9e05071feb8a88dc2,0x110100201110,[.raw 2 0x35dff57 10 0x13a0222040139020704]⟩,⟨2,0x894870c7353f36a0adf2a,0x1021001010011,[.raw 2 0x1f7ddf5 12 0x13801370133060134020b04]⟩,⟨2,0x148d203051ffd3d2a682ec,0x1110010000112,[.raw 2 0x15f7fd7 14 0x137020b0402330132012f012e08]⟩,⟨2,0x2b08c25b1caf35d5906d84,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201330131012e020b08]⟩,⟨2,0x7143fb6fc53a6688b0892,0x110101011002,[.raw 2 0x35ddd7f 14 0x1330132012f060135012e012b06]⟩,⟨2,0x2f47c5e243a6bbca734a1c,0x120100111100,[.raw 2 0x37df55f 10 0x1380135013406012b02]⟩,⟨2,0x3388820b35c88be797dfa,0x1010010001112,[.raw 2 0x1df7f57 12 0x131020133012f012e020b08]⟩,⟨2,0x2c15f901b72c76d0a093be,0x2110010000111,[.raw 2 0x35f7fd5 8 0x137020b04013302]⟩,⟨2,0x147863fc4396d3708adef4,0x121001010011,[.raw 2 0x377ddf5 24 0x13802643732355534233302280227062006170614019613]⟩,⟨2,0x3280cb60711813e4a0e640,0x1001010110201,[.raw 2 0x1f775fd 31 0x413905380f370a3519321e2f322e052c041a1c180c0f0a0e060d5f1b013a02]⟩,⟨2,0x2e8a6b2ab44c5026119af2,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013302]⟩,⟨2,0x2709c7a90bf6d27c747c1c,0x110010001211,[.raw 2 0x35f7f75 28 0x13202193a64394b37323632334b2c022a032714201e1d3c1801c817]⟩,⟨2,0x356440d173077027f6744,0x1001012110001,[.raw 2 0x1f775fd 8 0x139020704013a02]⟩,⟨2,0x78e44c20d39d334d1df40,0x1001011210001,[.raw 2 0x1f75dfd 10 0x139020704013a022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16002.length) := [(0x10882565d50957949f504,13,13),(0x17aa30d1733b505c82a270,13,24),(0x2b045b422d1942ed6b7414,13,46),(0x9400e73ea2e7d8b435b2fe,13,50),(0x108271bd896a779e9557bc8,14,50),(0x22dcb9c026e92256d6d416,15,46),(0x90de5c3d4dd6d2f954767c,16,46),(0x955f20d554b20fa2f5af2a,16,53),(0x37c6a0b1134b273e41dffc,16,55),(0x878d240b48e2d236be3fc,17,24),(0x8c54588b936a4128035d64,17,29),(0x4d8d1bbc91d89e8d8df72c,17,50),(0x166a751dc8b2c8d76bc680,17,58),(0x97f6cedf3ac74fa115a72c,18,53),(0x13ffcf5fbb0cb090fe1294,19,24),(0x2ce8280aadd9f3f5c1a990,19,50),(0x3165f2674317a50e779dd2,20,46),(0x171f939b7f7a93a854329c,22,24),(0xb39f10a49427c524aa7d0c,22,36),(0x98cba9c02b22efab12d8b2,22,50),(0x14d45245766c646b0ec864,23,34),(0x3b428e48a6a61e9dbed39c,24,26),(0xae4f7c5d01a7d1a41aac38,24,35),(0x22b1fa4a6c717a9bed2602,24,39),(0x955f370be57b7aa482f25a,24,53),(0x103b718c176aa7f2adcd1c8,24,56),(0x192dcbf1a794cf30857ef0c,24,57),(0xe7f26df8222062c7f59530,25,35),(0x1bbd6023684c53ac185c8,25,39),(0x1b381aae57eea51db8697c,25,56),(0x13a5b6bcc98a2e3493a3f90,25,57),(0x38429116ad73b7ad0a5b24,28,29),(0x3ab3cca170be5c0f6939c,28,36),(0xbccf20e5d8f4f0d7d89e5a,28,50),(0x355a04c567510685748054,29,29),(0x359b58e8150336ab049ac,29,38),(0x11a9c3d8130b16fd892ea,29,40),(0x6682aa3ac21911b2607a4e,29,44),(0xb6bd69a47b2ecd533df20,29,46),(0x2081974b73bd8bcd49433c,29,50),(0x185b58f920b2ba4bb0be10,30,46),(0xfe03d0ff64896d9a6dc7c0,31,34),(0xa7e0dbca75b06cde8362b0,31,35),(0x1e58e2e740ab150c75e222,31,56),(0x22fb2cc74d05a3d4f870910,32,36),(0x6757f07d0ab2745e44ccc,32,39),(0x2983eaaeb812ca43095230,32,46),(0xa142687ab7b6f1ecaddd4c,33,50),(0x367f50c58054be97e84e0e,35,39),(0x1f678d568dfe84fb23cfe,36,42),(0x5191f35ddb964f2aaed902,36,57),(0x1fcddbe5e8a3dbb3056dea,38,50),(0xb96a19b1ac5bba4cda626,39,44),(0x10233751e98a4228ef197,39,45),(0x90f42836be6f6eafd4b13,39,50),(0x16a45eeeb7d366f2c507a,39,52),(0x2a3eda29e6041d8fd217f8,39,55),(0x39183e4fe9ce7fde942465,39,57),(0x5a8e2110c16b4bfd62ae72,39,58),(0x37c9f3754f95da3942c94,40,47),(0xa9a095360c9d61984e30e,40,49),(0x2a46d20d41406b7c5b696d,40,51),(0xfd3f4dfc06a9b8fa10d61,40,52),(0x686d8ecc33015a212ecd0,40,55),(0xa20af7cdd15718302da3f,41,46),(0x5130f171bdac1ace2ae2b,42,51),(0x19aabc972bec5e1052edc0b,43,43),(0x2114e3cb4957c92aa66e175,52,52),(0x1ea9da461f7612890e9dc5b,53,53),(0xa0408f768991e950d63756,55,55)]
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
theorem conclusion : AffineWireTree.Solves t16002 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16002

namespace W113Vega13.C00.N16004
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16004
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16004.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,74864,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,10534,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201380135013406]⟩,⟨2,48284,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,91634,0x1001010101112,[.raw 2 0x1f77757 27 0x53b053a0536053519311e2e01270a22041a081214033217012f02]⟩,⟨2,46885,0x1020110101100,[.raw 2 0x1fd775f 32 0x3a93701af3503a93401fa334b31032a0a2807271e201e181e1005ee17013802]⟩,⟨2,0x18b90,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,58830,0x1121001010011,[.raw 2 0x177ddf5 8 0x138020c04013402]⟩,⟨2,0x22e70,0x110101010002,[.raw 2 0x35dddff 27 0x12f02053b053a0536053519311e2e01270a22041a081214033217]⟩,⟨2,37,0x120100111100,[.raw 2 0x37df55f 10 0x1380135013406012b02]⟩,⟨2,2509,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13702012c0209020306]⟩,⟨2,99265,0x10110201110,[.raw 2 0x3dd7f57 10 0x1340201040139020b04]⟩,⟨2,73469,0x110110201110,[.raw 2 0x35d7f57 17 0x5320a22041e021d021802100f0d013902]⟩,⟨2,53665,0x1101001210011,[.raw 2 0x177ddf5 10 0x139020b020106013402]⟩,⟨2,0x2fcd8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16004.length) := [(5394,0,0),(10919,0,1),(11123,0,2),(10616,0,3),(10841,0,4),(11023,0,5),(10857,0,6),(10999,0,7),(11112,0,8),(10725,0,9),(10987,0,10),(10826,0,11),(11119,0,12),(5308,1,1),(10808,1,2),(10987,1,3),(10620,1,4),(11090,1,5),(10626,1,6),(11226,1,7),(11217,1,8),(10758,1,9),(11284,1,10),(10527,1,11),(11044,1,12),(0x6afaa,1,24),(0x31a32,1,39),(0x281e42,1,47),(4920,2,2),(11797,2,3),(11001,2,4),(10357,2,5),(11442,2,6),(11057,2,7),(11102,2,8),(11638,2,9),(11723,2,10),(10728,2,11),(10477,2,12),(4612,3,3),(10608,3,4),(11640,3,5),(11151,3,6),(10692,3,7),(11113,3,8),(10109,3,9),(11046,3,10),(11275,3,11),(10010,3,12),(0x2023d,3,44),(5348,4,4),(11180,4,5),(10704,4,6),(11066,4,7),(11237,4,8),(10603,4,9),(11245,4,10),(10616,4,11),(10978,4,12),(56315,4,46),(0x2fd0f1,4,50),(5123,5,5),(11334,5,6),(10936,5,7),(10950,5,8),(11284,5,9),(11321,5,10),(10824,5,11),(11190,5,12),(5153,6,6),(11584,6,7),(10705,6,8),(10316,6,9),(10696,6,10),(10083,6,11),(12006,6,12),(4891,7,7),(11211,7,8),(10629,7,9),(10719,7,10),(12480,7,11),(10382,7,12),(5217,8,8),(11573,8,9),(10364,8,10),(10841,8,11),(11009,8,12),(4954,9,9),(10993,9,10),(11146,9,11),(11315,9,12),(4846,10,10),(11557,10,11),(11487,10,12),(4445,11,11),(11734,11,12),(4346,12,12),(0x2845a,13,46),(6422,14,50),(0x63073,15,50),(1409,21,50),(0x232fd,24,25),(0x1e57c,24,34),(0x3acd4,24,35),(0x64a6f,24,36),(0x2be16,24,50),(11947,24,53),(76933,25,46),(0x3279a,25,50),(7947,25,52),(0x2347c,25,54),(0xbadd8,25,55),(70353,25,57),(0x1bb8a,26,50),(0x35613,27,50),(0x27fdb,29,44),(52254,29,47),(0x435bc,29,55),(0x38026,30,50),(0x25b88,32,36),(3493,32,39),(0x32065,32,46),(17413,35,36),(70643,35,39),(0x1bb49c,35,46),(0x151614,35,59),(0x178c4d,36,51),(0xa5bf9,36,52),(0x8d851,36,53),(0x31cde5,36,56),(0xa7b7b,36,57),(55907,39,49),(2208,39,51),(89447,39,52),(68016,39,54),(65839,39,56),(1755,39,59),(0x24ca0,43,55),(0x42edf,44,50),(0x3d27b,44,52),(7377,44,53),(21072,45,50),(30569,46,47),(0x6e08b,46,50),(14796,46,52),(0x76fff,46,56),(27110,46,58),(0x1aa22,46,59),(0xae97b,47,56),(0x674da,49,59),(0x2460db,50,55),(0x132df7,51,58),(0x103934,52,55),(0x1dc83,52,59),(599,53,53),(0x48616,54,58),(0x19f87,54,59),(0x31d8a,55,59),(0x1cc4c0,56,59),(0x82806,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(364,![6,-28,-18,23,-12,27,40,16,-23,-24,18,-29,-20]),(28753,![2,-1,-2,-3,1,-2,-2,0,3,-4,3,-2,1]),(363,![3,3,-20,40,8,-27,-6,16,-4,21,5,-22,34]),(1541,![1,-18,-30,2,-12,1,15,21,5,6,40,-33,-33]),(2416,![11,-21,-14,40,-5,16,-4,-7,0,-7,-7,5,8]),(60282,![1,1,-2,1,1,-1,3,-3,0,2,0,4,-3]),(773,![8,13,-20,8,14,-14,33,-29,0,21,1,40,-33]),(418,![9,8,4,10,11,14,1,25,-40,37,-30,-16,-14])]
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
theorem conclusion : AffineWireTree.Solves t16004 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16004

namespace W113Vega13.C00.N16005
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16005
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16005.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x539fbd3e5cb4055cf8,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0x44beb73cd11e94da8d4,0x110110201110,[.raw 2 0x35d7f57 17 0x5320a22041e021d021802100f0d013902]⟩,⟨2,0xf60d46f0d6030af2a8,0x110101201110,[.raw 2 0x35ddf57 12 0x13b02060203020108013a02]⟩,⟨2,0x9c3f1b61ed9ce2fdca0,0x1020110101100,[.raw 2 0x1fd775f 32 0x3a93701af3503a93401fa334b31032a0a2807271e201e181e1005ee17013802]⟩,⟨2,0x13208825b93bacfb6ac,0x120100111100,[.raw 2 0x37df55f 10 0x1380135013406012b02]⟩,⟨2,0xaab355a9d3e1f584870,0x1001010210001,[.raw 2 0x1f77dfd 12 0x13a02013b02060203020108]⟩,⟨2,0x89b8aa47751a9fba04c,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x190be29bba2b603ca04,0x1121001010011,[.raw 2 0x177ddf5 8 0x138020c04013402]⟩,⟨2,0x27d1537665f4bc6cc60,0x1001010101112,[.raw 2 0x1f77757 25 0xa3a0536053519311e2e0127041a0213061228033215012f02]⟩,⟨2,0x29acdd189d0ddf3e350,0x110101010002,[.raw 2 0x35dddff 25 0x12f020a3a0536053519311e2e0127041a0213061228033215]⟩,⟨2,0x4c4553fb7b492f304b4,0x121001010011,[.raw 2 0x377ddf5 32 0x1380203a93701af3503a93401fa334b31032a0a2807271e201e181e1005ee17]⟩,⟨2,0x14be7230a8df2e9c7a4,0x1021011010011,[.raw 2 0x1f75df5 21 0x531052b0220021d02190218020d0a0f013b020304]⟩,⟨2,0x54cef96512853a9380,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af11013b020304]⟩,⟨2,0x10a8f966596f8bc8f78,0x1101001210011,[.raw 2 0x177ddf5 10 0x139020b020106013402]⟩,⟨2,0x4db67371e1bf795f522,0x120010001111,[.raw 2 0x37f7f55 31 0x13202323b143a0538323705346433142b01261020121d0a1908140a0d5f1b]⟩,⟨2,0xb5eb30005db20d2676,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,0x7e4bd41f72d8e271720,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16005.length) := [(0x327ab76fa3f7de0cda48,1,17),(0x7d61da46861dc554344,1,39),(0x6b52089fb98c92e2b9c,1,54),(0x2be3a6058d3fb5251920,3,13),(0x23ca0b4d52f13b37e38,3,41),(0xa32c6f0ab9b1aff9f10,13,46),(0x15f9b299b98421e83248,13,54),(0xcead35d5a8593c8e330,14,50),(0x13cba28d6d50d71552f8,15,50),(0x5b089f4e4df6452d90,18,24),(0xd5ef58ccd6876626e8,18,51),(0xb1cbe0cf3fd4f38620,18,53),(0x752bb1893761bc4c190,18,58),(0x245797733640ad4fe18,19,24),(0x114fdd729b290ee03c00,20,50),(0x1318b9b8cf0121ca2d78,22,36),(0x30a037e7f4416f57310,23,51),(0x6faa68a0fed42f83c20,24,29),(0x42934c2dd374bdd1da0,24,33),(0x161bbd4a1c687a4ef88,24,39),(0x12869f00b496f0c5d6d0,24,46),(0x62ae8eece49f465d118,24,49),(0x2ef304c48b0d151898e8,24,50),(0x2cd86a918670522264d4,24,51),(0x8b6de0261e27efd7fd4,24,54),(0x23ce7378706e5f44237c,24,57),(0x2874a73e32e18a0458f0,24,59),(0x13d6f15e3f42c08b32ac,25,46),(0x1a004d839f51e0997aac,25,51),(0x12ede4392052b52312e8,25,52),(0x15739e229a0759d5748,25,54),(0x263cf4bd39680bb9b68c,25,55),(0x3d7af424a1c78ef233c,25,59),(0xf9f454c0458c25a2648,27,50),(0xda4bb66445135104448,29,29),(0xfc00160622dccd11d88,29,44),(0x6f616a363762117355c,29,50),(0x59cd550ef0e58a2c6f0,29,53),(0x1c88a38a4a12e6be0f8,29,56),(0x1dfc630a09e0aa2c1520,31,35),(0x1b62373633a76e26f00,32,36),(0x17066a764fe1c16ce30,32,39),(0x32624cda46171f031dc,35,39),(0x2d4859033d71fd75ac,36,40),(0x9dcf7ffe94be9080a3c,36,49),(0x323522a6e1fc020e6210,36,53),(0x4eca691cc868eac866c,36,57),(0x72e9edec67fb68e12b54,36,59),(0x5ee335d64c84cb1a24,38,50),(0x13966814f7e6ef9520,39,39),(0x254a3c5e8a49050d29,39,49),(0x15dbef1e3867f5bb965,39,51),(0x1773fc8052c009b5ca6,39,52),(0x2dfd92d8404fcb8e278,39,54),(0x359844c716ece2f297b,39,55),(0x212e8cc806bccc934a2,39,59),(0xa9dcd0b014e912f7d3,40,49),(0x3fe96fe681350e8249b,40,51),(0xf0ca910b1c57fd2d43,40,55),(0x1dce2e6615dd71e481,41,50),(0x179b9d4f49d764038d,42,50),(0x11d13f93c3b2ece17526,43,52),(0x121196df29f3e6be148,44,54),(0x3e2027c797d592ef428,46,59),(0x273b5aea2e22202a2d4,47,58),(0xe9b55818ae927b08f76,49,55),(0x1bc992f7512802340356,49,58),(0x15aa14d064d586f141ee,52,52),(0x78e305c02d58d817a2c,52,55),(0x35b0f0a3c54000652c0c,53,53),(0x79f4c05d33bfe76a31c,55,55),(0xd1566862178faba621c,55,58),(0x10a7fc4046a23bbb341a,57,58),(0xfe393bc4f2ddde48a3e,58,58),(0x2d0187295ea7391e794,58,59)]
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
theorem conclusion : AffineWireTree.Solves t16005 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16005

namespace W113Vega13.C00.N16008
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16008
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16008.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x32bd3f9e426792dbcf0,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x2eb3bb312f949c252a,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b0201380135012f020908]⟩,⟨2,0x84bc242362f08a81b4,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0x10f550b9c17e19022cc,0x1010010001112,[.raw 2 0x1df7f57 30 0x131022337462f552e232c14250a230a220e1d021906182212040d019b19]⟩,⟨2,0x4f47e0de5a4d98d564,0x100102111100,[.raw 2 0x37df55f 10 0x1330132012c06012b02]⟩,⟨2,0x18d15c33ac7b2f3152e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013302]⟩,⟨2,0x208e3a5723e6507432,0x110010001112,[.raw 2 0x35f7f57 12 0x132020133012f012e020c08]⟩,⟨2,0x100d964a006b102d55a,0x110010001211,[.raw 2 0x35f7f75 10 0x1320201330130012c06]⟩,⟨2,0x17e1da9a35efe8b762,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,0x4b37ad1b99d1108132,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013702]⟩,⟨2,0x2769c0ea2e82022dcc,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13302012d02]⟩,⟨2,0xee57515ec024153328,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201330132012e020c08]⟩,⟨2,0x2bc1963c90e12a525e,0x120101010001,[.raw 2 0x37dddfd 27 0x12f022d38143519330a31193001270a230a220416080d3c094617]⟩,⟨2,0x1809cd020bce0e73dc4,0x1000210101110,[.raw 2 0x1ff7757 8 0x13902012f020904]⟩,⟨2,0x133125e36bffc218f0e,0x10110101200,[.raw 2 0x3dd777f 8 0x134020136020b04]⟩,⟨2,0x52cd4aea938a13872c,0x1101001010211,[.raw 2 0x177ddf5 8 0x136020b04013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16008.length) := [(0x44ab08c18d0f977b708,11,24),(0x3b3443cda0add6a03c0,11,29),(0x16920ede53c48716ccd8,11,54),(0x4376b9fe7c083a6474,13,29),(0xa2443bd3fe31cb14ea,13,50),(0x129cf64f359b0287fce,13,54),(0x1c8f8d15b33ffd6b7f8,13,57),(0x4843d6ed4effdba2470,14,50),(0x7924759ea7df3742d22,15,50),(0x11d5e25fb1973e129d4,15,57),(0x543212a8de2a302820,16,24),(0x175cc22c9d84c889952,16,50),(0xe7cc7d1420dad7f1c2,16,57),(0x49cf7c648b20f4f8e22,18,50),(0x9a7075354d2f8482d8,19,24),(0xa0110f1feda30f5c0,19,47),(0xc85ea396aa396d36ee,23,56),(0xee3c61d378f33a9774,24,25),(0x494149e578dc2531b8,24,29),(0xae7fc2ae1db2e91708,24,34),(0x25f759ae650865cabb4,24,50),(0x7d459f2493935ac622,24,53),(0x46e6eba375fb1b13f76,24,56),(0x268b81d0d4c236b4470,25,25),(0xe3a14b8e6e821092a0,25,29),(0xaa85732774cb51c24,25,47),(0x58734087340b5bd56a0,25,49),(0x1c67dc242512ac86110,25,56),(0x14872dcd8939c202eba,25,57),(0x13c10352a39c9bae442,27,50),(0x2f0efa96eaded6f9528,28,47),(0xe3b1bf1ac60ba9b490,29,29),(0x3978effda25946fddf4,29,44),(0x14c67342402f293e7fa,29,47),(0x1ed409ce384cd23d762,29,53),(0x1b025ce8c894a78a216,29,55),(0x47c0a6fe09e98b97f50,29,57),(0x12396a1f351805abca8,31,50),(0x4f1854ad7a486a43abc,31,56),(0xa5ac6f20f6b8377daa,32,47),(0x75349422957c403e8c,33,47),(0xd9fe8c051e45a64e06,33,50),(0x1bc85dc6e78f2b235a0,34,44),(0x5a0769de124c1a23d4e,34,46),(0xa82c80874af89aca322,34,55),(0x22f0499cc9485a6547c,36,56),(0x1cdfb16bdbebe5b5b,39,39),(0x388180c848c3c45905,39,44),(0x126e1c8cf5f6565922,39,46),(0x768071b9c4432fe629,39,52),(0xf9dc06550286e8b7a9,39,54),(0x2b04dd2dad7866e2e2,39,55),(0x14d945a46b690ff9e0,39,56),(0x59fddd389a64cc1f7,40,49),(0xed5510e85a5d9439c5,40,51),(0x292ee4f9806cc1439,41,46),(0x5811938c1b1fb691c1,41,47),(0x17ef72d14643fa22a9,41,57),(0x686d55534b8284d2ac5,43,46),(0x75c03373b5dfef346ae,43,49),(0x89c3f27be5484284a22,43,51),(0x846f5be5752db02c0d7,43,54),(0x1b36f59d574b4870fa24,43,56),(0xbda7e276b9291199f4,44,56),(0xb6e087556259a1a1f14,44,57),(0x1cf2340f63527ce6fe9,46,46),(0x965b7e26e943687bc9c,46,47),(0x40d21c654b1c64e4894,46,56),(0x2074a053c858472958b,47,47),(0x7610f4552c4b501575f,48,57),(0x2e22c931c7d10890e97,50,50),(0x5cf4574376733ca3c57,52,56),(0xa26ab04e3e10cb07abe,53,55),(0x1c520b87047e96f4e4f2,53,57),(0x17e18e0c5106b2c0ec,54,57),(0x2a65a8d7a9c2069b686,56,57)]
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
theorem conclusion : AffineWireTree.Solves t16008 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16008

namespace W113Vega13.C00.N16009
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16009
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16009.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x20934f31dcc60452d261e2,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x3398f5f8d056f0b55fede,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0x5941bfa068d562df263da,0x20110101100,[.raw 2 0x3fd775f 10 0x134020139020c020106]⟩,⟨2,0x270b082b74473c42a571ba,0x1020110101100,[.raw 2 0x1fd775f 10 0x134020c040139020104]⟩,⟨2,0x39428445e332776c071e2,0x100102111100,[.raw 2 0x37df55f 10 0x1330132012c06012b02]⟩,⟨2,0x176dbe932141fc5a975dd6,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013302]⟩,⟨2,0x1ff80b383e62cf26f01ec4,0x110010001211,[.raw 2 0x35f7f75 10 0x1320201330130012c06]⟩,⟨2,0x1794ecf128453d5e3e63da,0x1010010001112,[.raw 2 0x1df7f57 29 0x1310219394b37642f01af2e642c012a04281e1d0a181413321202de17]⟩,⟨2,0x480534aca3086f752ef7e,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,0xf4b6ebe6b0e45df5f3dc6,0x120101010001,[.raw 2 0x37dddfd 29 0x12f02193928380f3519330a311930022714220a1a02160614060d5019]⟩,⟨2,0x16bea160732a6813074a3c,0x1121001010011,[.raw 2 0x177ddf5 10 0x139020c020106013402]⟩,⟨2,0x114169ba27d8e51268152,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201330132012e020c08]⟩,⟨2,0x12110903d2f692296289bc,0x120100111100,[.raw 2 0x37df55f 27 0xa390a3819350a3405320a220620081d02180216020f2817012b02]⟩,⟨2,0x4e17255876067454fb88,0x1101101210001,[.raw 2 0x175ddfd 30 0x4b3919364b354b2f192c072a03280a1a14191e1832133c1202f719013802]⟩,⟨2,0x2e425d9a7c1600eeb6d7c,0x1000110121110,[.raw 2 0x1fd7757 27 0xf3805360f35053305322824021f04190a18040d28012317013902]⟩,⟨2,0x11e74cbc91686c23a050,0x1001101210001,[.raw 2 0x1f5ddfd 14 0x133012f012e020c080138020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16009.length) := [(0x90c309a03489698223516,3,40),(0x70077c5c620aeb23a5fe0,13,24),(0x143c951231dbb9c6f69d5e,13,50),(0x4d73e1f9af28f2bac90c6c,13,54),(0x5c30146ea8f8bf16fbbc2,13,57),(0x382bb9acc1ba410468d5ea,14,50),(0x2ddc68be0641f693c944bc,15,50),(0x92a13507d2e629d273ec,18,18),(0x1a9f7c7759c6d62c3f8344,18,34),(0x24a216206331fc9fe0672,18,53),(0xc89a0c25e929b9ca09518,19,24),(0x6964cf256ad1255e3befd4,19,36),(0x161bdd07fb9a824c91c302,19,46),(0x20cd763f9634be81094256,19,53),(0xfdaf015071095bb8b907c,20,46),(0xfcf7a01ac8c148f80ee54,22,36),(0x9c968b036e77e3d48a31c,22,46),(0x320bb9d586a644255ae84,23,34),(0x46cba8c03b4c89d2309b34,23,56),(0xc2249b27ca82e7bb80d7c,24,25),(0x1eff28cb57702cf169c8d0,24,33),(0x79bc2f6c4493431dcb16f0,24,35),(0x19f1ffaaa7cf4325d6b9fc,24,53),(0x82ead57bd03b047313cbc,24,57),(0x1c12f47ef57ce2c3d7372c,25,25),(0x8cf87ff1718dded49ecd8,25,46),(0x469a5d24b78e3e9e32caf0,25,47),(0x6885b1cde80c8c3b8cfa9e,25,49),(0x22614d8a357d1de2d041ee,25,52),(0x13da938befcd673a292900,25,54),(0x17c63174629430a37000d2,25,57),(0x52aed96577dbb755da0aac,26,36),(0x7e9533712dca0b5d5cc38,26,50),(0x1cd1a4dfaf76a165fdd8c,27,56),(0x2339a7695887ae936f55a4,29,29),(0x3b7682555626936245a870,29,44),(0x2666e2bae6a2834ae404d6,29,55),(0x1c73660c601d8df41e0968,31,34),(0x20b0ca68d68c5cffe2730e,31,56),(0x451be0a093361a184334e6,31,57),(0xec6aa18af04cad3a832090,32,36),(0x40d448f957bd78204d8046,32,55),(0x2e2e6d499434d4dd0cca4,33,46),(0x944ca833d168ca8b7ca78e,33,50),(0x47db58ce42873b771f4a8,36,41),(0x169c4f5cb820410bbc092e,36,42),(0x1f6e473ff16c616448e98,38,50),(0x465d00e294eef7af2e967,38,55),(0x603b4f21cea7d3ad103c,39,39),(0x2e9253a7c4bd23f187327,39,44),(0x54f6c9147d954d1abbbd2,39,46),(0x8caabcd541c1600a1b4f1,39,49),(0x8fdeaf8740668fb4af5c8,39,51),(0x958732617e89d8fe4bff5,39,52),(0x46ce8f5aac9d385a0edc7,39,53),(0x175ba28cc27960823db821,39,54),(0xf9f4074b43395feee46c,39,57),(0x6e38825a1c305ad44dadd,40,49),(0x49761c5d75c5723421d07,40,51),(0x1a3854a0c1f6ce92a9ac8,40,52),(0x25f0d26d3f5e364a9291,40,57),(0x24bc2b67d5c183d34041c,41,46),(0xa91095a3f67a7bbdee8e7,41,55),(0x2ce8a521e0b60ae6fad7f,42,46),(0x616c0a4c9b70727450e9e,42,50),(0x96cb9f509f30baa65a1ee,42,56),(0x18ad7736ee5501142944cf,43,52),(0xa96beae2bc4732d98629d5,43,57),(0x8c50f3871599a01079e39,44,55),(0x2364dd1ee3df36f28c7c31,44,56),(0x5cf24613a820acbd8b3838,45,56),(0x15eb419a84bd0e16af1f48,47,55),(0xaf69128192fbf991fd621,52,52),(0xee73b54946aebfe1a33dd1,52,56),(0x7089a50b289ac4e8c1fc44,53,53),(0x3b56b3ee5af96103a02df9,55,57)]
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
theorem conclusion : AffineWireTree.Solves t16009 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16009

namespace W113Vega13.C00.N16011
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16011
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16011.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x4b40298cf80210c22199e0,0x10110201100,[.raw 2 0x3dd7f5f 10 0x1340201380223020106]⟩,⟨2,0x1570fc1acea820f6cdd4dc,0x10210101100,[.raw 2 0x3df775f 8 0x134020138020104]⟩,⟨2,0x3443e0a2ad7295d3cf3b70,0x1000100211100,[.raw 2 0x1fdfd5f 31 0x1390201af324b2f01af2e322d022a0b280c2703c223141e6e1d461903c217]⟩,⟨2,0x3cd0020d6d5f6a002a48e4,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13902012b020b04]⟩,⟨2,0x6dabe07e10e662e1f67f8,0x1000100111200,[.raw 2 0x1fdf57f 37 0x139020196377d3602933202932e01fa2d01962b02270d260a20501d141c1e1b5a0e05ee1b]⟩,⟨2,0xa7fd5e1828849fb0474a0,0x1101201010011,[.raw 2 0x177ddf5 8 0x138020104013402]⟩,⟨2,0x3a3d5cb8f32e7832e82048,0x110101010002,[.raw 2 0x35dddff 29 0x12f0205390f381433143219311e2e01270a230a22061a021904123219]⟩,⟨2,0x143d5e501a3f938baf424,0x110101011002,[.raw 2 0x35ddd7f 12 0x1330132012f06012e020c04]⟩,⟨2,0x133043abc8d5c9b2a15b60,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13302012d02]⟩,⟨2,0x115adfbb2254cf2c7e47c0,0x1001010101112,[.raw 2 0x1f77757 29 0x5390f381433143219311e2e01270a230a22061a021904123219012f02]⟩,⟨2,0x10bb30d55c6b5c62a10204,0x10110201110,[.raw 2 0x3dd7f57 10 0x1340201040138022304]⟩,⟨2,0x684a8b52403d2fad87e20,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013302]⟩,⟨2,0xe861655a426d88a686658,0x110010001112,[.raw 2 0x35f7f57 38 0x1320206873902933804a63304a62f04a62e02c52b0b2a092864235a1d5a1946155a1209fb1b]⟩,⟨2,0x2b34fa6efb8bf45d22b684,0x110010001211,[.raw 2 0x35f7f75 10 0x1320201330130012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16011.length) := [(0xc10e7068236b7f8b2abad8,1,24),(0x1b213f340e625112c0908,3,40),(0xc7c652548be7cd953fde8,13,46),(0x17037054912f0e23589398,13,49),(0x2862620be75d13182fde34,13,50),(0x4da1ecbe78276514cc5480,13,52),(0xf4ba84bcea5d66a4203e08,14,50),(0x241cdfb7ae0859e7c274f8,16,35),(0x294e6c6be20ffe2fbaab2,16,39),(0x4f3c4f72cba2f1ab13930,16,50),(0x130ebf9eeca56d3a3fabb0,16,57),(0x2500b148aa4e821e6b9348,18,35),(0x2e1d308ac401b34a9159a0,18,50),(0x2549f39af1753a0050e42c,18,54),(0x35655acfbfa88ad21aefc,19,54),(0x6d4ee7988a3952eb170154,19,55),(0x2de0bba4462867570f8b74,19,56),(0x29cfe7d1c381868ac2fb38,19,57),(0x3d1b1d44b0490c1424878,22,36),(0xbff04428fbebb0b6f6108c,22,50),(0x754a9984f9c430273e4588,23,35),(0x2aa0535d51525278829300,24,32),(0xc23c884ef220e23c16fe38,24,35),(0x4cd9f786b77c4cd4e9ae18,25,25),(0x15ae93b337e5364add5c9c8,25,35),(0x95e9c1db1f953ad8154714,25,49),(0xd8decb48f282c80231e488,25,50),(0x118fa4ed181705be619290,25,54),(0x62748b236ae6795a840e18,26,50),(0x963f44ed3a34e7939f438,26,55),(0x41da7073aeb765461a5e20,26,57),(0x2e49b8ab8f3c80c3282e68,28,55),(0x19290f241c6a36bebba2b0,29,29),(0x1fa3d6f81d87c0120f84b70,29,36),(0x3ea1439b11900f6b0bc0e,29,39),(0xc6cfaa85bea0246655e7bc,29,43),(0x622a36b0e73b2db2728fdc,29,46),(0x1728df7dfd3827c5d89824,29,52),(0xf0e5e653b6344c6b4744c,29,56),(0x16a75fd71e285a103a6a60,30,55),(0x19c4c3ef5378082579fc7e8,32,36),(0x740bb6ca272a93875ea98,32,39),(0xbbe850e9a249dd1c0af04,32,49),(0x156962056f3d3ff0c07f124,32,50),(0x1324305595d247658139c8,33,34),(0x2a3f90592af2ae5ae06144,33,55),(0x4bfe03aaeb83438a1977e4,34,54),(0x3e832ccf6fe740405ef4a8,35,39),(0x1c783934a1f466088d080e0,35,46),(0xc3f71733d2e30112064490,35,50),(0x4f63327a37ff557687b2e28,35,56),(0x16e66574beb2799985eb330,36,54),(0x27bddbf4649e54c665531e,38,43),(0x13509cbaae55a443d18656,38,51),(0x19ef21348e7286e14c90b0,38,55),(0x1392dbe9b72ad1ac9d0d,39,39),(0x1c8b44d68f09328cf123,39,42),(0xa2e8a82c24882aae5ec41,39,45),(0xd6c870117aa828512c54d,39,46),(0xa446034221668875b6f8e,39,48),(0x866cb7f87ff01654fc534,39,49),(0x56b70d77d2186577d3428,39,50),(0x16a13e82f796be565a5fa7,39,54),(0x13c815266954ad89504d15,39,57),(0x87bb5910de332c0dd918c,40,49),(0xf70ca50309ba5706078aa,40,50),(0xdbfb27ef8626124bee180,40,57),(0xecac9f5d73ffdf7658e66,41,55),(0x5735b4dd8b9f0e8b0bdae,41,57),(0x2b912a472d34b17925f9d0,43,43),(0xa2277b90482c0be550498,43,47),(0x769628e4cf4e9b510c180c,43,52),(0x5e82930cc20750a06885d6,44,46),(0x7dbf57ea2e0a40ab7aba7c,46,47),(0x842c0c0708311ad5eb3d94,46,54),(0x214e2073cf4a5cfd26e8e34,52,52),(0x726079d79b4cb11ef3042c,54,56),(0x42c5774c253a66097f9c9e,55,55)]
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
theorem conclusion : AffineWireTree.Solves t16011 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16011

namespace W113Vega13.C00.N16013
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16013
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16013.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,45489,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x2fcc5,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13502013902]⟩,⟨2,26725,0x1101201010011,[.raw 2 0x177ddf5 8 0x138020104013402]⟩,⟨2,0x37fce,0x10110201100,[.raw 2 0x3dd7f5f 10 0x1340201380223020106]⟩,⟨2,4298,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330132012c06]⟩,⟨2,44477,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,30060,0x211011000011,[.raw 2 0x3d75ff5 6 0x13902013502]⟩,⟨2,74361,0x110101010002,[.raw 2 0x35dddff 29 0x12f020f380535193314321e31232e01270a230a22061a021904123719]⟩,⟨2,62257,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013302]⟩,⟨2,89937,0x110010001112,[.raw 2 0x35f7f57 14 0x1320201350133012f012e012b0a]⟩,⟨2,27629,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,79315,0x110010001211,[.raw 2 0x35f7f75 10 0x1320201330130012c06]⟩,⟨2,33572,0x1101001210011,[.raw 2 0x177ddf5 10 0x1380223020106013402]⟩,⟨2,56772,0x1001010101112,[.raw 2 0x1f77757 29 0xf380535193314321e31232e01270a230a22061a021904123719012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16013.length) := [(5966,0,0),(10365,0,1),(12284,0,2),(12846,0,3),(11137,0,4),(13123,0,5),(11918,0,6),(12723,0,7),(11615,0,8),(11841,0,9),(12202,0,10),(12096,0,11),(12845,0,12),(6232,1,1),(12623,1,2),(11993,1,3),(10700,1,4),(11620,1,5),(12819,1,6),(11702,1,7),(13892,1,8),(11938,1,9),(13807,1,10),(12303,1,11),(12110,1,12),(6199,2,2),(11978,2,3),(11949,2,4),(11943,2,5),(12344,2,6),(11456,2,7),(12367,2,8),(12112,2,9),(11956,2,10),(12452,2,11),(12280,2,12),(6540,3,3),(13191,3,4),(12955,3,5),(11462,3,6),(12772,3,7),(10957,3,8),(12142,3,9),(11120,3,10),(11346,3,11),(12290,3,12),(5817,4,4),(13329,4,5),(11631,4,6),(13924,4,7),(11688,4,8),(12205,4,9),(12711,4,10),(11093,4,11),(12190,4,12),(6242,5,5),(11603,5,6),(12208,5,7),(11211,5,8),(11580,5,9),(11344,5,10),(11876,5,11),(12676,5,12),(6303,6,6),(11513,6,7),(12794,6,8),(12336,6,9),(12438,6,10),(12608,6,11),(11899,6,12),(6550,7,7),(11378,7,8),(11762,7,9),(11903,7,10),(11481,7,11),(12096,7,12),(6656,8,8),(12824,8,9),(12585,8,10),(12507,8,11),(11300,8,12),(5775,9,9),(12850,9,10),(12444,9,11),(12398,9,12),(0x443ca,9,55),(6042,10,10),(12234,10,11),(11199,10,12),(6463,11,11),(12123,11,12),(6125,12,12),(25835,13,29),(0x31c6c,13,46),(0xcb974,13,49),(0x4b867,13,51),(0x3b60b,13,52),(0x5f5e3,14,50),(17005,17,58),(0x36b65,18,50),(0x4caaa,18,58),(0x19f0c,24,29),(0xf6e6d,24,35),(0x4f76a,24,36),(0x1ba21,24,43),(0x7f2f2,24,49),(403,24,55),(0x9da9f,25,35),(28192,25,46),(0x2ea5c,25,54),(0x1ab89,28,50),(0x1cd392,29,36),(0x4dd93,29,52),(0x345f0,29,55),(0x6162a,29,57),(46409,31,50),(167,32,36),(11263,32,39),(0x3ffb2,32,49),(0x327a6,33,50),(0x21228,34,44),(0x7e527,34,54),(0xc0c97,34,55),(0x638168,35,36),(45635,35,39),(3085,35,44),(0x61313,35,46),(0x1f3887,35,50),(0x1263eb,35,51),(0x8fd7b,35,53),(21960,35,54),(0xba7c5,35,56),(30116,35,58),(0x71fd6,36,54),(52010,38,55),(41389,39,50),(61022,39,52),(3755,39,53),(83897,39,54),(41037,39,58),(0x8bf0c,44,58),(0x3f3a3,45,50),(0x54882,46,50),(0xb6a12,46,58),(0x7c8eb,47,49),(0x45031,47,51),(76886,47,58),(0x111657,49,52),(0xd86e6,49,58),(0x67f07,50,50),(0x2f56a,50,57),(0x142fc6,52,52),(0x1356e3,53,58),(0x1bfe5a,54,57),(0x3282a,54,58),(0x19193,55,55),(0xb9864,55,56),(0xdc64a,55,57),(0xf9a0b,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(25585,![3,-2,2,0,-3,1,1,-4,-1,-1,-3,3,3]),(127,![27,-19,19,-2,-34,10,8,-40,-12,-10,-26,30,28]),(176,![23,-36,-12,23,25,24,-20,29,-40,-6,-21,-14,9]),(2394,![2,-4,-1,2,1,-4,-2,-1,4,-2,3,-1,1]),(689,![32,26,-10,-17,40,-22,-1,-17,-6,0,-20,10,-7]),(287,![5,0,15,-2,-23,12,-24,-27,-10,15,-24,40,38]),(51237,![4,-1,-2,1,3,0,0,0,-2,-2,-2,0,1]),(507,![9,27,0,-15,-3,18,-5,19,-25,40,-29,-12,-27]),(2058,![15,2,-12,-40,4,-27,12,-9,7,7,6,27,-13])]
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
theorem conclusion : AffineWireTree.Solves t16013 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16013

namespace W113Vega13.C00.N16015
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16015
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16015.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,95787,0x1101201010011,[.raw 2 0x177ddf5 8 0x138020104013402]⟩,⟨2,12280,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0x2985f,0x110101010002,[.raw 2 0x35dddff 25 0x12f020a3b05334131462e02270a23101a0418161202107815]⟩,⟨2,0x2ede2,0x10110201100,[.raw 2 0x3dd7f5f 27 0x134021e3b0a360a35052e052c018223021d2213040e0a0d018215]⟩,⟨2,0x21910,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13502013902]⟩,⟨2,31992,0x1101001210011,[.raw 2 0x177ddf5 27 0x1e3b0a360a35052e052c018223021d2213040e0a0d018215013402]⟩,⟨2,0x1939b,0x211011000011,[.raw 2 0x3d75ff5 6 0x13902013502]⟩,⟨2,0x1d2ea,0x1001010101112,[.raw 2 0x1f77757 25 0xa3b05334131462e02270a23101a0418161202107815012f02]⟩,⟨2,65807,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013302]⟩,⟨2,71744,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16015.length) := [(7563,0,0),(15685,0,1),(15975,0,2),(15447,0,3),(15084,0,4),(15747,0,5),(15473,0,6),(15337,0,7),(14933,0,8),(16181,0,9),(15056,0,10),(15263,0,11),(15332,0,12),(7296,1,1),(14844,1,2),(15670,1,3),(15571,1,4),(15842,1,5),(15502,1,6),(15872,1,7),(14706,1,8),(15222,1,9),(15567,1,10),(15386,1,11),(15415,1,12),(0x6c2a4,1,24),(0x32b634,1,36),(91335,1,39),(0x232a8f,1,46),(0x21c456,1,49),(0x15ce0f,1,53),(0x3d0d1f,1,58),(0x127ebe,1,59),(7486,2,2),(15076,2,3),(15712,2,4),(15600,2,5),(15416,2,6),(16014,2,7),(14719,2,8),(15154,2,9),(15440,2,10),(15473,2,11),(15201,2,12),(7728,3,3),(15680,3,4),(14686,3,5),(15296,3,6),(15050,3,7),(16707,3,8),(14594,3,9),(15778,3,10),(15595,3,11),(15703,3,12),(0x745a2,3,13),(0xb678f,3,54),(7576,4,4),(15590,4,5),(15463,4,6),(15285,4,7),(15338,4,8),(15876,4,9),(15245,4,10),(15320,4,11),(15488,4,12),(0x26af16,4,36),(0x3d111,4,49),(7463,5,5),(15320,5,6),(15439,5,7),(15708,5,8),(15212,5,9),(15326,5,10),(15571,5,11),(15152,5,12),(7704,6,6),(15394,6,7),(15528,6,8),(15306,6,9),(15421,6,10),(15476,6,11),(15415,6,12),(7627,7,7),(15248,7,8),(15827,7,9),(15129,7,10),(15414,7,11),(15209,7,12),(7896,8,8),(15092,8,9),(15955,8,10),(15302,8,11),(16029,8,12),(7472,9,9),(15346,9,10),(15591,9,11),(15070,9,12),(7795,10,10),(15403,10,11),(15672,10,12),(7682,11,11),(15467,11,12),(7788,12,12),(32517,13,25),(1388,13,36),(0x3aba7,13,46),(70764,13,49),(17620,13,51),(77952,13,52),(0x4e111,19,59),(67455,24,25),(0x174667,24,35),(0x34d1b,24,36),(0x21c26,24,46),(0x1d71c,24,49),(37171,24,50),(0x20aa5,25,29),(0x1f57c,25,48),(0x3d7b6,25,54),(0x23a12,25,58),(0x49cfc,25,59),(50591,26,49),(0x29fce,26,59),(0xc6e0a,29,36),(6478,29,39),(55131,29,44),(0x41564,29,58),(0x6842c,29,59),(0x7628f,30,50),(0xaa3c8,32,36),(16122,32,39),(0x1d193,32,46),(23922,32,58),(0x18347c,34,44),(64093,34,49),(0x556c52,35,36),(90700,35,39),(0x267042,35,44),(0x2ca51f,35,46),(0x3a1216,35,49),(0xe96d8,35,51),(0x2a7fb4,35,59),(0x5ada9,36,53),(0x17529f,36,54),(20031,39,51),(33453,39,52),(77286,39,54),(4072,39,55),(0x734fe,43,50),(0x2c22e,44,50),(0x9646b,44,53),(0x44880,44,54),(0x3ffbe,44,59),(0x1fcc1,46,54),(0x5464b,46,59),(0xb013b,48,49),(0x3e296,49,49),(0x44692,49,50),(0x1991ae,49,53),(0x33e41,50,54),(0xffdb0,50,58),(0x9e3db,50,59),(0x8fbed,51,53),(0x1367b1,53,59),(0x831d3,54,58),(0xc4a62,54,59),(88848,55,58),(38560,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(78343,![0,1,0,-1,-1,4,-3,-3,-1,-3,-2,3,3]),(2011,![3,40,22,-32,3,-31,-6,-17,36,-5,-7,7,-7]),(149,![36,-20,-35,-25,26,-17,-4,20,3,-40,9,10,-5]),(955,![17,5,18,-35,1,8,-1,17,-40,19,-18,0,-22])]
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
theorem conclusion : AffineWireTree.Solves t16015 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16015

namespace W113Vega13.C00.N16017
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16017
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16017.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x252a6,0x110101010002,[.raw 2 0x35dddff 29 0x12f020f381437053505333231232e01270a230a22061a021904123719]⟩,⟨2,0x2cc6a,0x10110201100,[.raw 2 0x3dd7f5f 10 0x1340201380223020106]⟩,⟨2,79657,0x120101010001,[.raw 2 0x37dddfd 8 0x12f02013c020904]⟩,⟨2,27763,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0x1e017,0x110010001211,[.raw 2 0x35f7f75 34 0x1320204a63b3238048d3632350293330729022701263223141d141901b41106a019]⟩,⟨2,0x20c9e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013302]⟩,⟨2,0x26ec1,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13502013902]⟩,⟨2,50303,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,90015,0x1001010101112,[.raw 2 0x1f77757 29 0xf381437053505333231232e01270a230a22061a021904123719012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16017.length) := [(3709,0,0),(6552,0,1),(6318,0,2),(6113,0,3),(6353,0,4),(6838,0,5),(6266,0,6),(5881,0,7),(5892,0,8),(5829,0,9),(5566,0,10),(7147,0,11),(6892,0,12),(3426,1,1),(6352,1,2),(5909,1,3),(6985,1,4),(5908,1,5),(6588,1,6),(6573,1,7),(6620,1,8),(6707,1,9),(6338,1,10),(0x72eab,1,11),(5852,1,12),(0x4d04c,1,34),(0x64034,1,53),(0xee58f,1,58),(3352,2,2),(6287,2,3),(5966,2,4),(6513,2,5),(6448,2,6),(6057,2,7),(6239,2,8),(6661,2,9),(6236,2,10),(6863,2,11),(6734,2,12),(0x19fcfa,2,50),(3522,3,3),(6371,3,4),(6740,3,5),(6231,3,6),(6628,3,7),(6450,3,8),(6070,3,9),(6757,3,10),(5968,3,11),(6601,3,12),(3712,4,4),(5822,4,5),(6485,4,6),(7379,4,7),(6855,4,8),(6284,4,9),(6875,4,10),(5404,4,11),(5386,4,12),(3628,5,5),(6168,5,6),(5743,5,7),(5853,5,8),(5865,5,9),(5831,5,10),(7108,5,11),(7390,5,12),(3267,6,6),(6489,6,7),(6566,6,8),(6669,6,9),(6472,6,10),(6381,6,11),(6184,6,12),(3701,7,7),(7077,7,8),(6594,7,9),(7297,7,10),(5126,7,11),(5359,7,12),(3443,8,8),(6739,8,9),(7051,8,10),(5642,8,11),(5716,8,12),(3594,9,9),(6749,9,10),(6348,9,11),(5991,9,12),(3736,10,10),(5261,10,11),(5620,10,12),(3992,11,11),(7579,11,12),(3861,12,12),(19090,13,25),(98586,13,46),(0x2e241,13,49),(0x58a6c,13,50),(0x3f854,13,51),(0x57061,14,50),(0x1c086,15,50),(0x2cbfb,16,54),(0x55735,18,55),(0x23a19,19,55),(0x19a9b,20,55),(0x18dcc,21,50),(0x20152,22,55),(17895,23,55),(65545,24,29),(0x10e87c,24,35),(0xdd318,24,36),(17282,24,39),(37288,24,46),(11347,24,50),(27698,25,25),(0x256a1,25,35),(0x4b7bc,25,44),(0x7dc91,25,54),(60193,26,50),(0x1aba13,29,36),(26146,29,39),(88936,29,57),(8614,29,58),(0x1937e,29,59),(0x35934,30,50),(0x1d092,31,58),(0xc8eca,32,36),(22505,32,39),(0x54cfd,34,44),(0xb6a27,34,60),(35038,35,39),(0xdc830,35,50),(85661,36,51),(0x109513,36,53),(0x88760,36,54),(0x71625,36,58),(0x531697,36,60),(29402,39,44),(5103,39,50),(13952,39,53),(73331,39,54),(9336,39,55),(25400,39,59),(85468,39,60),(0x2977d,43,58),(65626,44,46),(0x53bda,44,50),(0x73281,46,50),(0x29658,46,53),(0x222a82,46,60),(0x474f3,47,49),(51660,47,51),(0x3bd56,49,53),(0x8678f,49,55),(0x9caef,49,58),(0x228db,49,59),(0x30edd7,49,60),(0xaf6e2,51,53),(0x2648d,51,55),(0xfc686,51,58),(0x35e736,51,60),(0xce342,52,58),(0xb20dc,53,53),(0x5a4c1,53,54),(0x17d317,53,60),(72191,56,60),(0x1e3c8c,58,60),(0x22519,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(576,![21,-10,10,-3,-28,26,-5,-34,-23,-11,-30,40,37]),(947,![34,1,-24,9,38,14,-8,6,-5,-40,-17,-12,-3]),(246,![21,33,3,-40,18,-23,12,-8,0,18,-24,20,-20])]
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
theorem conclusion : AffineWireTree.Solves t16017 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16017

namespace W113Vega13.C00.N16020
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16020
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16020.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3ed772b48ba21d073d0,0x20110101100,[.raw 2 0x3fd775f 8 0x13402013e020c04]⟩,⟨2,0x5fb026f4afa3607860,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x1f0729fae1258cc2f98,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13502013902]⟩,⟨2,0x818059b6ddd89c7300,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b02013e0135013406]⟩,⟨2,0x1869d7bfd42c6800ff8,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0x17e582393285bd5c5e8,0x1121001010011,[.raw 2 0x177ddf5 8 0x13e020c04013402]⟩,⟨2,0x2ed9b91859045c750e4,0x110101010002,[.raw 2 0x35dddff 29 0x12f020f3c0537053505332331142e01270a230a22061a021904122819]⟩,⟨2,0x250191acf2df91e1bec,0x110101011002,[.raw 2 0x35ddd7f 31 0x1370131012f06143d0f3805331e310f30322e01270a230a22081904124617]⟩,⟨2,0x19c04184a84fcc500,0x1121001010001,[.raw 2 0x177ddfd 16 0x13e013d013a013301310a0134020104]⟩,⟨2,0x11060f4dd0f0053c020,0x120100111100,[.raw 2 0x37df55f 10 0x13e0135013406012b02]⟩,⟨2,0x1cc06a7098bddd6e6b4,0x1001010101112,[.raw 2 0x1f77757 29 0xf3c0537053505332331142e01270a230a22061a021904122819012f02]⟩,⟨2,0x2980972b7ce339e4a50,0x110010001211,[.raw 2 0x35f7f75 31 0x13202323d01af3b01c836019633032a02260a20141d14190a18321102de17]⟩,⟨2,0x1b82730b5b1e8d73210,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013302]⟩,⟨2,0x59d22aebdc14308c1c,0x1001010100112,[.raw 2 0x1f777d7 31 0x143d0f3805331e310f30322e01270a230a2208190412461701370131012f06]⟩,⟨2,0x1474470989d42ee8ab0,0x110110200100,[.raw 2 0x35d7fdf 33 0xa3d143b0f3a05370532052e052c021d0610020f2315013c01330131022302010a]⟩,⟨2,0xe47fcbd465316bf800,0x1101001210011,[.raw 2 0x177ddf5 10 0x1380223020106013402]⟩,⟨2,0xd490966e75e65b9fc8,0x1101001210001,[.raw 2 0x177ddfd 10 0x1380223040134020104]⟩,⟨2,0x7910a2f23ad4ae7538,0x1001001211011,[.raw 2 0x1f7dd75 33 0x13c01330131022302010a0a3d143b0f3a05370532052e052c021d0610020f2315]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16020.length) := [(0x577b3c217897fad7650,1,24),(0x79fe051fa1474a5fd0,1,29),(0x148f55f3df9021e0fa0,1,39),(0x115ebce85eaf8a797590,1,54),(0x23541d9aead97a4b8188,1,56),(0xa8e7b2f052923a9c448,1,61),(0x33862cde1733fc8f3e8,13,49),(0x85fee9b491af5ff5dc0,13,50),(0x7f0cc2629e0778abf58,13,54),(0x67d6826ffa285cb0db0,13,60),(0x16a65a959c1b3453d70,14,50),(0x6026d9c2e4f4eb4dd8,17,51),(0x1073a82dc576ac88c38,18,51),(0x3f4b5e735c4eb1ecd98,22,50),(0x322d477c4b53cbd20c0,24,25),(0xc188b2e7d89dd9b84e0,24,35),(0x2339b3ea7d4269ae258,24,51),(0x24e4c9c34a6b8062940,24,55),(0x668b5746b0059daf70,25,25),(0x221a2b69daf320d8030,25,26),(0x24fd5b8fceb6ce9fbc0,25,32),(0xaedd3aeb940f3b55640,25,35),(0xd7fced1ba037c7b860,25,46),(0x2245e71aa5602bc1828,25,47),(0x2cfb25ca1d9020d4f18,25,54),(0x5ff561cddeb7251cd0,25,59),(0x7178e7b1fb0c7c773c8,25,62),(0x8a91c9642a7fc5be5a0,26,50),(0x112c2136f26339394620,29,36),(0x2ecfd67db222f9f840,31,35),(0x11a38892bbad47be318,31,55),(0x102c1be790e6ea87d240,32,36),(0x454deccbea28aa0e68,32,39),(0x16d5349d27d7477d3a8,32,44),(0xa9ca5abde7d69037d58,32,50),(0x76e2921ad0c8f024a50,32,55),(0x2354309f73837a05600,32,58),(0x195e65b005ff3bfaeb0,32,60),(0x3bd3576ea8e8fd0410,33,44),(0x8f2cb40321ab42f7f8,34,39),(0x822e72529df06b5860,35,39),(0x5f60bb1444db6c136e8,35,44),(0x1e3d5bf439d8aa04cc30,35,46),(0x146e213966a1e783b680,35,49),(0x26c5b13652e0f4a4488,36,47),(0x1c33860f258b63d03330,36,62),(0x31bdadab641cd1a2f8,38,49),(0x4e84c9818616fe238,39,39),(0x1ba4990b58850c488c,39,46),(0xbcb983889d56f61f28,39,52),(0x1b128fdfed0f5afa3f4,39,54),(0xd5a0deef5980ff903c,39,59),(0x1ddc38e5e331ba6508,39,61),(0x24af54845b469fb0d2c,39,62),(0x1d87367ee511738d54,40,51),(0x2106d4c7cae2fcd114,41,49),(0x73ea06242b2fabb8c4,42,49),(0x199430fe4a9796730460,44,46),(0x1ec004076a2d61827fc,44,49),(0x5e76b37e6d82eb2861c,45,50),(0x8be94a04ef8e4d81544,46,49),(0x1b9e773c31bf962c84,49,58),(0xf6152ce6dcca259f77c,49,62),(0xc24eefd4bf2306a9a6,50,50),(0x4a446b61c0008d644a2,51,51),(0x355133c378793ae81e4,51,55),(0x44c008450e706d69b2f,52,52),(0x1d966494afc6cb772cc7,53,53),(0x5266bf8d8477f9e3bd8,54,54),(0x4beae5aaf5b0c3e2910,54,61),(0x52ce5a3902c47149f8d,59,59),(0x76eb77db9cb51b926f8,60,61),(0x3d2c48e0049c9cc00c90,60,62),(0xb6154740063fb22b11,61,61)]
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
theorem conclusion : AffineWireTree.Solves t16020 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16020

namespace W113Vega13.C00.N16021
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16021
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16021.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x297e920ac4c4a276af50e10,0x211011000011,[.raw 2 0x3d75ff5 6 0x13902013502]⟩,⟨2,0x4ae0bc4224445365aba8614,0x111021000011,[.raw 2 0x357dff5 8 0x13902013e020404]⟩,⟨2,0x2f6067f1cc99b3f6894e6bf4,0x1000210101100,[.raw 2 0x1ff775f 22 0x13e02012a01290128012701261421461d141a01af11]⟩,⟨2,0xba8185c95445f1c27e50a2a,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201370131012c06]⟩,⟨2,0x11474d4e9debc8ca1dca00c,0x10210101100,[.raw 2 0x3df775f 8 0x134020138020104]⟩,⟨2,0x1b28ca83eb1750a58aa8e70,0x10210101110,[.raw 2 0x3df7757 8 0x134020104013802]⟩,⟨2,0x2b05bdb32a32150878ea888,0x10210100110,[.raw 2 0x3df77d7 12 0x13b02010401380133013206]⟩,⟨2,0x1b27eb508af290bc04b316c,0x110101010002,[.raw 2 0x35dddff 29 0x12f020f3c05350a3305321e31142e01270a230a22061a021904122819]⟩,⟨2,0x6879e43084554548e77b85e,0x110101011002,[.raw 2 0x35ddd7f 31 0x1330132012f06143d0f3805331e310f30322e01270a230a22081904124617]⟩,⟨2,0x11af6fd10ba3f283b834fdfc,0x110201010001,[.raw 2 0x35fddfd 27 0x12f020f3e143c05330a31052e01270a22041a0418041432012817]⟩,⟨2,0x38f5118ef863376abcb5008,0x110201010011,[.raw 2 0x35fddf5 10 0x12f020104013e020904]⟩,⟨2,0x2b4dd927ad28d1de04c46d6,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013e02]⟩,⟨2,0x4e07c97c67b0f19af84e64,0x100102111100,[.raw 2 0x37df55f 10 0x1370131012c06012b02]⟩,⟨2,0xa50190cccd291514610454e,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x9a47956181a7c20aff18078,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13502013902]⟩,⟨2,0x4749c52f725d6c96ad85a88,0x1000120111110,[.raw 2 0x1fdf557 10 0x13e0204020106013a02]⟩,⟨2,0x7354b70c647ba0f3f5fb6f8,0x1001010100102,[.raw 2 0x1f777df 20 0x13d013a01330131012e0a01330132012f020108]⟩,⟨2,0xd489ae5bed8225c0dbf89a4,0x1001010100112,[.raw 2 0x1f777d7 31 0x143d0f3805331e310f30322e01270a230a2208190412461701330132012f06]⟩,⟨2,0xc18321d68396be4b3f40cc2,0x1001010101102,[.raw 2 0x1f7775f 16 0x13a013501330131012e0a012f020104]⟩,⟨2,0x83c69209d142c5ca8e0c99a,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1300201370131012c06]⟩,⟨2,0x79a7c7f787d653b8a2a6890,0x1101201010011,[.raw 2 0x177ddf5 8 0x138020104013402]⟩,⟨2,0x799b50b274a26247cc7ec98,0x2010010001111,[.raw 2 0x3df7f55 10 0x13102013d0139013306]⟩,⟨2,0x158dc7cf57496734b06820,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13102013702]⟩,⟨2,0x30238cd42982bb6ab14cddc,0x110010001211,[.raw 2 0x35f7f75 31 0x13202323d01af3b01c836019633032a02260a20141d14190a18321102de17]⟩,⟨2,0x675a77284837a3fe7eaa206,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13d0139013106013302]⟩,⟨2,0x1a799627c9c08dc35fc533c,0x1101001210001,[.raw 2 0x177ddfd 10 0x1380223040134020104]⟩,⟨2,0x1c03497246d633334495af4,0x1101001210011,[.raw 2 0x177ddf5 10 0x1380223020106013402]⟩,⟨2,0x7ea78bae1fdd6c5cae544a,0x1100100110200,[.raw 2 0x17df5ff 14 0x13d02013901370136013401310a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16021.length) := [(0x8a9c7056927b260456ce24e,1,39),(0x50901d52c4abb2824db5f48,3,38),(0xe68352153966ab4414dd19c,13,58),(0x33af7e712c67e74072cf638,14,25),(0x1a1a17c688ac9dd20ed8edfa,14,49),(0x1254cd86a7db31a4ef1d2564,14,50),(0xac096ea1a8c36163e640bcc,15,49),(0x100275909fea6478e5ab2e7a,15,50),(0x2654b323944d6c834c5267ea,16,50),(0x19a57135aa3568442dc176a8,17,61),(0x18e4fb1c4aa4d113e37ad83a,19,61),(0x18e6368ee7141c48d835240e,20,62),(0x35878ec9c14a23bda26ff78,21,25),(0xafc41ad9a89509b985f6c7c,22,25),(0x9dd38c29bcd7fe078d80cec,22,50),(0x2ec423e250d619d0d1f0a3a,24,39),(0x63554237d8111bf40866efc,24,46),(0x63554237d8111bf40866efc,24,55),(0x8eec1f4ac4838695fda16c,25,25),(0x222c0bfea4b64260cc0768e0,25,26),(0x387f924d68114eb83abc432,25,38),(0x112d77e04c0651b39642386,25,54),(0x2b3759a472301568b867014,26,26),(0x679021bb24fc23373b7aa7c,26,35),(0x120519eb227691336039f5f6,26,53),(0x1c6fe7e4debe64c5fff22b8,26,62),(0x1a7191f5adf4f45365ccfd54,27,35),(0x19156fbf53dd445e184c240,28,29),(0x225b9d1bd1d559b3041dfe90,28,55),(0x25da48dcc0d5188b3a0975ec,29,29),(0xeb507ab8e571d72fc80eb14,29,32),(0x18b56136ad28c4f65d23a92,29,39),(0x54b05fb53ebcd12cfd824c66,29,55),(0x408e5ee1ac3a4e752f752aea,29,58),(0x1839aacb05f8bd4f39fb3ce8,29,59),(0x13ef21310eb6c67de22ca61e,30,50),(0xb49a1658d9e837cac6bc388,31,32),(0xb302c6e37df7443427049c,32,39),(0x142914fd3f92d4f654e5660e,35,38),(0x536efce7f0d098833feb618,35,40),(0x1566f29df2463ee961cd15da,35,42),(0x7fcd323015974abb0fcd4b7,38,50),(0x25f0aacab696b8d26022f28,38,54),(0x71c436af02294f0f8c78acd,38,55),(0x1b69e9cb4e4a019bb60342cb,38,62),(0x31bc4eab0484790d66ae2f,39,39),(0x1cea0ae50a25c7bc3ca3c,39,44),(0x812838e423b753551d94dec,39,54),(0x42db5d2e57947263cf97dc,39,55),(0x2eb4f951b44fb225fc87729,39,57),(0x4f81749a9231f8190e6b9c7,39,59),(0x86823ede120cd69467a9a6c,40,49),(0xbdd1ebf7088d7377a898ca,40,51),(0x2acb1aa14c57fdaf577d05a,40,58),(0x3afd7f228018cab25c50b8,41,46),(0x947d5d49bfe817222d98ef,41,51),(0x14db6e8b10ab58dc6700eb9,41,54),(0x371e04eaddb22c15ef50e41,41,60),(0xa27de721db49205b228ebd4,41,62),(0x4a6d102e2b20b34c188cfe2,42,50),(0x59169bbe14d41c4a93d7dc3,42,54),(0x2dfef2b929c0e80110c2b3d6,53,53),(0x5d6961df5cc14f4793779e9e,59,59),(0xb9bb765db8f55be4a4596a,61,61)]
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
theorem conclusion : AffineWireTree.Solves t16021 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16021

namespace W113Vega13.C00.N16022
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16022
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16022.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x4afa3d6e7a20358c1b00fa,0x211011000011,[.raw 2 0x3d75ff5 6 0x13902013502]⟩,⟨2,0x31ee9b3431a5da7b60a34c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0x15cc05fcc245061342290,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xac7820a26834b3b673defa,0x10110201100,[.raw 2 0x3dd7f5f 10 0x1340201380223020106]⟩,⟨2,0xd23088208444fd4931e5c,0x10210101100,[.raw 2 0x3df775f 8 0x134020138020104]⟩,⟨2,0xb30fdc3a71479f28c8cf38,0x110101010002,[.raw 2 0x35dddff 29 0x12f020f3c053505331e31142e01270a230a22061a021904120a032819]⟩,⟨2,0x1bf123a7cb9c1d559d39a,0x110101010012,[.raw 2 0x35dddf7 16 0x12f020104013a013501330131012e0a]⟩,⟨2,0x1a61cc92fce774a986240,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x25e8c029a348e12f1196ec,0x211011000001,[.raw 2 0x3d75ffd 8 0x13a020135020104]⟩,⟨2,0x457bc7eb3a6d02b77f1fca,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x15e0e65813b0fae26417be,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13502013902]⟩,⟨2,0x240638dde9f257f02c8f80,0x1100100111200,[.raw 2 0x17df57f 29 0x13502413d2d3b373605320530192e142d01260420061d041b080e7319]⟩,⟨2,0x400931e21e3e57bc63f32,0x10110201110,[.raw 2 0x3dd7f57 10 0x1340201040138022304]⟩,⟨2,0x1b7139bed1ae40e992d3fa,0x1001010101112,[.raw 2 0x1f77757 29 0xf3c053505331e31142e01270a230a22061a021904120a032819012f02]⟩,⟨2,0x555f38aab0192279d475de,0x110010001211,[.raw 2 0x35f7f75 34 0x1320204a63b3238048d3632350293330729022701263223141d141901b41106a019]⟩,⟨2,0xc059ed1b7c1e9bb25ffda,0x110010001112,[.raw 2 0x35f7f57 29 0x132020f3b05380a360f3305310a2f052e052b0a220219021306121e19]⟩,⟨2,0x3315a63da0ebb9102c1b8,0x110012000101,[.raw 2 0x35f7fdd 12 0x13a0131012c060133020104]⟩,⟨2,0x19f84b11eee71213dccebc,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,0x4cd21d75692189e0db9f0,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013302]⟩,⟨2,0x35fb8552aa6f811aa258c6,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x724782db48a64cebb54e4,0x1101201010001,[.raw 2 0x177ddfd 8 0x138020134020104]⟩,⟨2,0x8822308eecd0a4f687168,0x1101001210011,[.raw 2 0x177ddf5 10 0x1380223020106013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16022.length) := [(0xa8b8a89fdde3d5b6592598,1,25),(0x46d8f8b85c796ab3bc1784,13,24),(0x178c121868e10b6448100fc,13,36),(0xcf533b55aa111d06e36560,13,46),(0x2cde755d377db26209a4a,13,59),(0x59a0d2983feda01fb6d0a8,13,60),(0x53e2b6401f76957bb762a8,13,61),(0x4d62bbb99a1d21e8fcfc88,14,50),(0xf8d365050decd405a75c0,15,36),(0x83e17555e6648125ab990c,16,49),(0x5802a6d611b8672621f5e6,18,50),(0xd996eb20423bdfbf483de,19,54),(0xd4037f767d63d35feebc2c,20,36),(0x2a407d0ff7f7af20671888,21,61),(0x73ac4b198362ae90fb438a,22,61),(0x68d7ef289d099cce30658,24,32),(0x570d1ce564d76a871e9abc,24,35),(0x2ad3a9ef1cac68a2bb2b08,24,47),(0x3f5a9f823ab65df15cb9b6,24,55),(0x2f3ded3bdb79b04ee1fdfc,25,26),(0x178ef71cdfca8640e74cd4,25,29),(0x129f3d55cc6135a950badc8,25,34),(0x1cff00511e0e159a89d0480,25,35),(0x65c7fdaa4273bd40c6fbf4,25,51),(0x1d8c2bb6cf780143627010,25,53),(0x14ae59b6047e51f771b027e,25,54),(0x17ca0edb83d1c61f65ef116,26,50),(0xa88af6bcd7ff20e1860de2,27,50),(0x2e387cb92966f51be64ba4,27,61),(0x70f9e587f3f42e11ff439a4,29,36),(0x13abc3d6a17b71fda6e554,29,39),(0x19b7ba63cf9035adc5c1172,29,44),(0x18566b52ed06249de047a64,29,50),(0x29efc4751b61e87435cf1d6,29,60),(0xec2572067f002f662fa284,29,61),(0xe4d0dd9d0defd7fa4218c2,30,49),(0x7ed606afb49f3f533bb054,30,51),(0x41daf6227ef11331f469940,31,35),(0x37f88ad615c766c791bb638,32,36),(0x1296452a706eede7277650,32,39),(0x94dc96d6d797029842eb2a,33,49),(0x13fc62496fe9938ba905f4,34,39),(0x3f31e9353ebd5576581f54,34,44),(0x132c5b10ad6ef4f473dd76,35,39),(0x170a8cbe94a8265ad8e57c4,35,46),(0x2d7fef2b968616eb2205be6,35,60),(0x1b81496a9b05cb881bf3b0,36,38),(0x3ed4392701794213e45ff3,38,61),(0xedbb97a0476bd7405d7f,39,39),(0x1d7411b02bbc744e85d06,39,46),(0x13b11ba03275a3808e472e,39,50),(0xc18d826538bb825ce5916,39,53),(0x4abfabd2b10949a4bd9981,39,54),(0x1835d56a3f9e6a2996c0c7,39,59),(0x11a4cc28bbc262e008575c,39,60),(0x41a12931cc6147b5e6a12,41,61),(0xd372f80ea420fdc9ff995,42,49),(0x45ef09779d59afa418cdaaf,44,53),(0x41b3965a3baa746da6a4c5,46,50),(0x90797fbd6ba3916bc3ab15,46,54),(0x4532528d483a12aaaa7b84f,47,49),(0x2d983a89f351bb3128fa71,48,61),(0x17de11157a772e1e64d7258,49,49),(0x2a6c6a47827e1fc387ead7c,53,53),(0x48e7334b5784a7897c5108,54,54),(0x166b23bc1ba0dfef6494c36,54,60),(0x490f889e5565fae906c65,55,58),(0x925831192ece46efe80d8d,58,61),(0x2a57024294d420ba3673e61,59,59),(0x1fb80b37a943cbf5ffdefcb,59,61)]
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
theorem conclusion : AffineWireTree.Solves t16022 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16022

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve16022 : AffineWireTree.Solves t16022 goal := N16022.conclusion
theorem solve16021 : AffineWireTree.Solves t16021 goal := N16021.conclusion
theorem solve16020 : AffineWireTree.Solves t16020 goal := N16020.conclusion
theorem solve16019 : AffineWireTree.Solves t16019 goal := AffineWireTree.combine t16019 l16019 goal solve16020 solve16021
theorem solve16018 : AffineWireTree.Solves t16018 goal := AffineWireTree.combine t16018 l16018 goal solve16019 solve16022
theorem solve16017 : AffineWireTree.Solves t16017 goal := N16017.conclusion
theorem solve16016 : AffineWireTree.Solves t16016 goal := AffineWireTree.combine t16016 l16016 goal solve16017 solve16018
theorem solve16015 : AffineWireTree.Solves t16015 goal := N16015.conclusion
theorem solve16014 : AffineWireTree.Solves t16014 goal := AffineWireTree.combine t16014 l16014 goal solve16015 solve16016
theorem solve16013 : AffineWireTree.Solves t16013 goal := N16013.conclusion
theorem solve16012 : AffineWireTree.Solves t16012 goal := AffineWireTree.combine t16012 l16012 goal solve16013 solve16014
theorem solve16011 : AffineWireTree.Solves t16011 goal := N16011.conclusion
theorem solve16010 : AffineWireTree.Solves t16010 goal := AffineWireTree.combine t16010 l16010 goal solve16011 solve16012
theorem solve16009 : AffineWireTree.Solves t16009 goal := N16009.conclusion
theorem solve16008 : AffineWireTree.Solves t16008 goal := N16008.conclusion
theorem solve16007 : AffineWireTree.Solves t16007 goal := AffineWireTree.combine t16007 l16007 goal solve16008 solve16009
theorem solve16006 : AffineWireTree.Solves t16006 goal := AffineWireTree.combine t16006 l16006 goal solve16007 solve16010
theorem solve16005 : AffineWireTree.Solves t16005 goal := N16005.conclusion
theorem solve16004 : AffineWireTree.Solves t16004 goal := N16004.conclusion
theorem solve16003 : AffineWireTree.Solves t16003 goal := AffineWireTree.combine t16003 l16003 goal solve16004 solve16005
theorem solve16002 : AffineWireTree.Solves t16002 goal := N16002.conclusion
theorem solve16001 : AffineWireTree.Solves t16001 goal := AffineWireTree.combine t16001 l16001 goal solve16002 solve16003
theorem solve16000 : AffineWireTree.Solves t16000 goal := N16000.conclusion
theorem solve15999 : AffineWireTree.Solves t15999 goal := AffineWireTree.combine t15999 l15999 goal solve16000 solve16001
theorem solve15998 : AffineWireTree.Solves t15998 goal := N15998.conclusion
theorem solve15997 : AffineWireTree.Solves t15997 goal := AffineWireTree.combine t15997 l15997 goal solve15998 solve15999
theorem solve15996 : AffineWireTree.Solves t15996 goal := AffineWireTree.combine t15996 l15996 goal solve15997 solve16006
theorem solve15995 : AffineWireTree.Solves t15995 goal := N15995.conclusion
theorem solve15994 : AffineWireTree.Solves t15994 goal := N15994.conclusion
theorem solve15993 : AffineWireTree.Solves t15993 goal := AffineWireTree.combine t15993 l15993 goal solve15994 solve15995
theorem solve15992 : AffineWireTree.Solves t15992 goal := N15992.conclusion
theorem solve15991 : AffineWireTree.Solves t15991 goal := N15991.conclusion
theorem solve15990 : AffineWireTree.Solves t15990 goal := AffineWireTree.combine t15990 l15990 goal solve15991 solve15992
theorem solve15989 : AffineWireTree.Solves t15989 goal := AffineWireTree.combine t15989 l15989 goal solve15990 solve15993
theorem solve15988 : AffineWireTree.Solves t15988 goal := N15988.conclusion
theorem solve15987 : AffineWireTree.Solves t15987 goal := N15987.conclusion
theorem solve15986 : AffineWireTree.Solves t15986 goal := AffineWireTree.combine t15986 l15986 goal solve15987 solve15988
theorem solve15985 : AffineWireTree.Solves t15985 goal := AffineWireTree.combine t15985 l15985 goal solve15986 solve15989
theorem solve15984 : AffineWireTree.Solves t15984 goal := AffineWireTree.combine t15984 l15984 goal solve15985 solve15996
theorem solve15983 : AffineWireTree.Solves t15983 goal := N15983.conclusion
theorem solve15982 : AffineWireTree.Solves t15982 goal := N15982.conclusion
theorem solve15981 : AffineWireTree.Solves t15981 goal := AffineWireTree.combine t15981 l15981 goal solve15982 solve15983
theorem solve15980 : AffineWireTree.Solves t15980 goal := N15980.conclusion
theorem solve15979 : AffineWireTree.Solves t15979 goal := AffineWireTree.combine t15979 l15979 goal solve15980 solve15981
theorem solve15978 : AffineWireTree.Solves t15978 goal := N15978.conclusion
theorem solve15977 : AffineWireTree.Solves t15977 goal := N15977.conclusion
theorem solve15976 : AffineWireTree.Solves t15976 goal := AffineWireTree.combine t15976 l15976 goal solve15977 solve15978
theorem solve15975 : AffineWireTree.Solves t15975 goal := AffineWireTree.combine t15975 l15975 goal solve15976 solve15979
theorem solve15974 : AffineWireTree.Solves t15974 goal := AffineWireTree.combine t15974 l15974 goal solve15975 solve15984
theorem solve15973 : AffineWireTree.Solves t15973 goal := N15973.conclusion
theorem solve15972 : AffineWireTree.Solves t15972 goal := N15972.conclusion
theorem solve15971 : AffineWireTree.Solves t15971 goal := N15971.conclusion
theorem solve15970 : AffineWireTree.Solves t15970 goal := N15970.conclusion
theorem solve15969 : AffineWireTree.Solves t15969 goal := N15969.conclusion
theorem solve15968 : AffineWireTree.Solves t15968 goal := AffineWireTree.combine t15968 l15968 goal solve15969 solve15970
theorem solve15967 : AffineWireTree.Solves t15967 goal := N15967.conclusion
theorem solve15966 : AffineWireTree.Solves t15966 goal := N15966.conclusion
theorem solve15965 : AffineWireTree.Solves t15965 goal := N15965.conclusion
theorem solve15964 : AffineWireTree.Solves t15964 goal := AffineWireTree.combine t15964 l15964 goal solve15965 solve15966
theorem solve15963 : AffineWireTree.Solves t15963 goal := AffineWireTree.combine t15963 l15963 goal solve15964 solve15967
theorem solve15962 : AffineWireTree.Solves t15962 goal := AffineWireTree.combine t15962 l15962 goal solve15963 solve15968
theorem solve15961 : AffineWireTree.Solves t15961 goal := N15961.conclusion
theorem solve15960 : AffineWireTree.Solves t15960 goal := N15960.conclusion
theorem solve15959 : AffineWireTree.Solves t15959 goal := N15959.conclusion
theorem solve15958 : AffineWireTree.Solves t15958 goal := AffineWireTree.combine t15958 l15958 goal solve15959 solve15960
theorem solve15957 : AffineWireTree.Solves t15957 goal := AffineWireTree.combine t15957 l15957 goal solve15958 solve15961
theorem solve15956 : AffineWireTree.Solves t15956 goal := AffineWireTree.combine t15956 l15956 goal solve15957 solve15962
theorem solve15955 : AffineWireTree.Solves t15955 goal := AffineWireTree.combine t15955 l15955 goal solve15956 solve15971
theorem solve15954 : AffineWireTree.Solves t15954 goal := N15954.conclusion
theorem solve15953 : AffineWireTree.Solves t15953 goal := N15953.conclusion
theorem solve15952 : AffineWireTree.Solves t15952 goal := N15952.conclusion
theorem solve15951 : AffineWireTree.Solves t15951 goal := AffineWireTree.combine t15951 l15951 goal solve15952 solve15953
theorem solve15950 : AffineWireTree.Solves t15950 goal := AffineWireTree.combine t15950 l15950 goal solve15951 solve15954
theorem solve15949 : AffineWireTree.Solves t15949 goal := AffineWireTree.combine t15949 l15949 goal solve15950 solve15955
theorem solve15948 : AffineWireTree.Solves t15948 goal := AffineWireTree.combine t15948 l15948 goal solve15949 solve15972
theorem solve15947 : AffineWireTree.Solves t15947 goal := AffineWireTree.combine t15947 l15947 goal solve15948 solve15973
theorem solve15946 : AffineWireTree.Solves t15946 goal := N15946.conclusion
theorem solve15945 : AffineWireTree.Solves t15945 goal := N15945.conclusion
theorem solve15944 : AffineWireTree.Solves t15944 goal := N15944.conclusion
theorem solve15943 : AffineWireTree.Solves t15943 goal := AffineWireTree.combine t15943 l15943 goal solve15944 solve15945
theorem solve15942 : AffineWireTree.Solves t15942 goal := N15942.conclusion
theorem solve15941 : AffineWireTree.Solves t15941 goal := AffineWireTree.combine t15941 l15941 goal solve15942 solve15943
theorem solve15940 : AffineWireTree.Solves t15940 goal := N15940.conclusion
theorem solve15939 : AffineWireTree.Solves t15939 goal := AffineWireTree.combine t15939 l15939 goal solve15940 solve15941
theorem solve15938 : AffineWireTree.Solves t15938 goal := N15938.conclusion
theorem solve15937 : AffineWireTree.Solves t15937 goal := N15937.conclusion
theorem solve15936 : AffineWireTree.Solves t15936 goal := AffineWireTree.combine t15936 l15936 goal solve15937 solve15938
theorem solve15935 : AffineWireTree.Solves t15935 goal := N15935.conclusion
theorem solve15934 : AffineWireTree.Solves t15934 goal := AffineWireTree.combine t15934 l15934 goal solve15935 solve15936
theorem solve15933 : AffineWireTree.Solves t15933 goal := AffineWireTree.combine t15933 l15933 goal solve15934 solve15939
theorem solve15932 : AffineWireTree.Solves t15932 goal := AffineWireTree.combine t15932 l15932 goal solve15933 solve15946
theorem solve15931 : AffineWireTree.Solves t15931 goal := AffineWireTree.combine t15931 l15931 goal solve15932 solve15947
theorem solve15930 : AffineWireTree.Solves t15930 goal := AffineWireTree.combine t15930 l15930 goal solve15931 solve15974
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
    have v15930 : Valid t15930 x := by
      refine push_valid 38 t15752 ⟨negLinear l15752, true⟩ x v15752 ?_
      change 0 < evalLinear (negLinear l15752) x
      rw [evalLinear_neg, e15752]
      exact neg_pos.mpr (hneg 3207 (by decide))
    exact solve15930 x (fun j => hw.nonneg _) (weights_mass w hw) v15930
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1.H3 := W113Vega13.PhysicalCase.solution
