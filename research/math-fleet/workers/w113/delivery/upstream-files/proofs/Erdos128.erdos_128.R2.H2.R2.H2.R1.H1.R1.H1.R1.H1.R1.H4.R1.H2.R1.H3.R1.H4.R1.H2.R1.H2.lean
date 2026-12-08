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
def t7143 := AffineClosure.negative t7059 l7059
def l7143 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t7144 := AffineClosure.positive t7143 l7143
def l7144 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t7145 := AffineClosure.positive t7144 l7144
def l7145 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,1,-1,-1,-1]
def t7146 := AffineClosure.positive t7145 l7145
def l7146 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t7147 := AffineClosure.positive t7146 l7146
def l7147 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t7148 := AffineClosure.positive t7147 l7147
def l7148 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t7149 := AffineClosure.positive t7148 l7148
def l7149 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t7150 := AffineClosure.positive t7149 l7149
def l7150 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t7151 := AffineClosure.positive t7150 l7150
def t7152 := AffineClosure.negative t7150 l7150
def t7153 := AffineClosure.negative t7149 l7149
def t7154 := AffineClosure.negative t7148 l7148
def t7155 := AffineClosure.negative t7147 l7147
def l7155 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t7156 := AffineClosure.positive t7155 l7155
def t7157 := AffineClosure.negative t7155 l7155
def t7158 := AffineClosure.negative t7146 l7146
def t7159 := AffineClosure.negative t7145 l7145
def l7159 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t7160 := AffineClosure.positive t7159 l7159
def l7160 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t7161 := AffineClosure.positive t7160 l7160
def l7161 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,-1]
def t7162 := AffineClosure.positive t7161 l7161
def t7163 := AffineClosure.negative t7161 l7161
def t7164 := AffineClosure.negative t7160 l7160
def l7164 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,1]
def t7165 := AffineClosure.positive t7164 l7164
def l7165 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t7166 := AffineClosure.positive t7165 l7165
def l7166 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t7167 := AffineClosure.positive t7166 l7166
def t7168 := AffineClosure.negative t7166 l7166
def t7169 := AffineClosure.negative t7165 l7165
def l7169 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t7170 := AffineClosure.positive t7169 l7169
def l7170 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t7171 := AffineClosure.positive t7170 l7170
def l7171 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t7172 := AffineClosure.positive t7171 l7171
def t7173 := AffineClosure.negative t7171 l7171
def t7174 := AffineClosure.negative t7170 l7170
def t7175 := AffineClosure.negative t7169 l7169
def t7176 := AffineClosure.negative t7164 l7164
def l7176 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,-1]
def t7177 := AffineClosure.positive t7176 l7176
def l7177 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t7178 := AffineClosure.positive t7177 l7177
def t7179 := AffineClosure.negative t7177 l7177
def t7180 := AffineClosure.negative t7176 l7176
def t7181 := AffineClosure.negative t7159 l7159
def t7182 := AffineClosure.negative t7144 l7144
def l7182 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t7183 := AffineClosure.positive t7182 l7182
def t7184 := AffineClosure.negative t7182 l7182
def l7184 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,1]
def t7185 := AffineClosure.positive t7184 l7184
def t7186 := AffineClosure.negative t7184 l7184
def l7186 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t7187 := AffineClosure.positive t7186 l7186
def l7187 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,-1]
def t7188 := AffineClosure.positive t7187 l7187
def t7189 := AffineClosure.negative t7187 l7187
def t7190 := AffineClosure.negative t7186 l7186
def t7191 := AffineClosure.negative t7143 l7143
def l7191 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t7192 := AffineClosure.positive t7191 l7191
def l7192 : Linear 13 := ![1,-1,1,1,-1,1,-1,-1,1,1,-1,-1,1]
def t7193 := AffineClosure.positive t7192 l7192
def l7193 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t7194 := AffineClosure.positive t7193 l7193
def l7194 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t7195 := AffineClosure.positive t7194 l7194
def t7196 := AffineClosure.negative t7194 l7194
def l7196 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t7197 := AffineClosure.positive t7196 l7196
def t7198 := AffineClosure.negative t7196 l7196
def l7198 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,-1]
def t7199 := AffineClosure.positive t7198 l7198
def l7199 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t7200 := AffineClosure.positive t7199 l7199
def t7201 := AffineClosure.negative t7199 l7199
def t7202 := AffineClosure.negative t7198 l7198
def l7202 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t7203 := AffineClosure.positive t7202 l7202
def t7204 := AffineClosure.negative t7202 l7202
def t7205 := AffineClosure.negative t7193 l7193
def t7206 := AffineClosure.negative t7192 l7192
def l7206 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t7207 := AffineClosure.positive t7206 l7206
def l7207 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7208 := AffineClosure.positive t7207 l7207
def t7209 := AffineClosure.negative t7207 l7207
def l7209 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7210 := AffineClosure.positive t7209 l7209
def t7211 := AffineClosure.negative t7209 l7209
def t7212 := AffineClosure.negative t7206 l7206
def l7212 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t7213 := AffineClosure.positive t7212 l7212
def l7213 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t7214 := AffineClosure.positive t7213 l7213
def t7215 := AffineClosure.negative t7213 l7213
def l7215 : Linear 13 := ![-1,1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t7216 := AffineClosure.positive t7215 l7215
def l7216 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,1]
def t7217 := AffineClosure.positive t7216 l7216
def t7218 := AffineClosure.negative t7216 l7216
def t7219 := AffineClosure.negative t7215 l7215
def t7220 := AffineClosure.negative t7212 l7212
def l7220 : Linear 13 := ![-1,1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7221 := AffineClosure.positive t7220 l7220
def l7221 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t7222 := AffineClosure.positive t7221 l7221
def l7222 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7223 := AffineClosure.positive t7222 l7222
def l7223 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t7224 := AffineClosure.positive t7223 l7223
def t7225 := AffineClosure.negative t7223 l7223
def t7226 := AffineClosure.negative t7222 l7222
def l7226 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t7227 := AffineClosure.positive t7226 l7226
def t7228 := AffineClosure.negative t7226 l7226
def t7229 := AffineClosure.negative t7221 l7221
def l7229 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t7230 := AffineClosure.positive t7229 l7229
def t7231 := AffineClosure.negative t7229 l7229
def l7231 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t7232 := AffineClosure.positive t7231 l7231
def t7233 := AffineClosure.negative t7231 l7231
def t7234 := AffineClosure.negative t7220 l7220
def l7234 : Linear 13 := ![1,-1,-1,1,1,1,1,-1,-1,1,-1,-1,1]
def t7235 := AffineClosure.positive t7234 l7234
def l7235 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t7236 := AffineClosure.positive t7235 l7235
def t7237 := AffineClosure.negative t7235 l7235
def l7237 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t7238 := AffineClosure.positive t7237 l7237
def t7239 := AffineClosure.negative t7237 l7237
def t7240 := AffineClosure.negative t7234 l7234
def t7241 := AffineClosure.negative t7191 l7191
def l7241 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t7242 := AffineClosure.positive t7241 l7241
def t7243 := AffineClosure.negative t7241 l7241
end W113Vega13.C00

namespace W113Vega13.C00.N7151
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7151
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7151.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1da2f,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,53308,0x1101210000,[.raw 2 0x3f5ddff 10 0x139020134020b020006]⟩,⟨2,70975,0x1101211000,[.raw 2 0x3f5dd7f 14 0x139020304013501340131020b08]⟩,⟨2,0x2bc34,0x110101020001,[.raw 2 0x35ddffd 10 0x1310201370203020106]⟩,⟨2,69408,0x120101010001,[.raw 2 0x37dddfd 8 0x131020134020904]⟩,⟨2,27248,0x1001210101110,[.raw 2 0x1f77757 15 0x13b0136013501300201020b013102]⟩,⟨2,0x1c9bc,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224020306012c02]⟩,⟨2,23898,0x1020110001,[.raw 2 0x3f7f5fd 8 0x13302013b020604]⟩,⟨2,0x2bb3d,0x1201110000,[.raw 2 0x3f7d5ff 8 0x13902013b020004]⟩,⟨2,92521,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,40310,0x100100121100,[.raw 2 0x37df75f 25 0x12b02053805340a3105300a2e021d02180216020e020d0f15]⟩,⟨2,25506,0x1110210001111,[.raw 2 0x15f7f55 8 0x13b020004013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7151.length) := [(4734,0,0),(9657,0,1),(9938,0,2),(9647,0,3),(9425,0,4),(9412,0,5),(10143,0,6),(9623,0,7),(9680,0,8),(10001,0,9),(9505,0,10),(9899,0,11),(9461,0,12),(0x23078,0,46),(4609,1,1),(10215,1,2),(9614,1,3),(9296,1,4),(9826,1,5),(10034,1,6),(9715,1,7),(9717,1,8),(9531,1,9),(9520,1,10),(9102,1,11),(9927,1,12),(4642,2,2),(9683,2,3),(10263,2,4),(9584,2,5),(8833,2,6),(9828,2,7),(8814,2,8),(9977,2,9),(9521,2,10),(10845,2,11),(9432,2,12),(4853,3,3),(9692,3,4),(9694,3,5),(9656,3,6),(9636,3,7),(9707,3,8),(9643,3,9),(9634,3,10),(9684,3,11),(9640,3,12),(0x966c0,3,18),(0x36fd0,3,29),(0x3a928,3,31),(8729,3,40),(0x77ba0,3,44),(0x1f488c,3,46),(0xff8f2,3,48),(0x2afc52,3,49),(0x8dc91,3,54),(0x11a824,3,57),(0x1a4a5d,3,59),(4592,4,4),(9609,4,5),(10336,4,6),(9602,4,7),(9930,4,8),(9761,4,9),(9472,4,10),(9286,4,11),(9688,4,12),(4704,5,5),(9953,5,6),(9531,5,7),(9922,5,8),(9918,5,9),(9636,5,10),(9881,5,11),(9360,5,12),(4244,6,6),(9838,6,7),(9193,6,8),(9290,6,9),(9990,6,10),(9862,6,11),(9930,6,12),(4848,7,7),(9463,7,8),(9946,7,9),(9477,7,10),(9974,7,11),(9529,7,12),(5197,8,8),(8967,8,9),(10245,8,10),(8901,8,11),(9839,8,12),(4809,9,9),(9475,9,10),(9712,9,11),(9987,9,12),(4923,10,10),(9190,10,11),(9651,10,12),(4756,11,11),(10052,11,12),(4652,12,12),(0x88836,12,46),(0x2cf85,12,53),(0x93051,12,58),(0x24067,13,46),(6353,14,39),(0x769db,14,56),(0x465ab,16,43),(0x2a6e5,18,33),(0xa5224,18,55),(41548,18,56),(48986,20,43),(0x24d86,23,43),(0x56975,24,36),(0x4d11b,25,43),(0x23008,25,46),(0x7c23a,26,43),(13281,26,46),(81105,29,35),(0x43a73,29,43),(36260,29,49),(67110,29,51),(0x39ba1,31,56),(0x1033aa,33,36),(17091,33,39),(31956,33,46),(57862,33,57),(0x37d83,34,46),(0xc764f,35,46),(0x3e50bc,35,58),(0x257bbc,35,59),(0xd10f8,36,43),(0x141583,36,52),(0x1cf184,36,55),(0xb12e0,36,56),(0x19d663,36,58),(0x3a7bcf,36,59),(25129,39,55),(7523,39,59),(6482,41,43),(0x2f181,43,43),(0x8fd13,43,52),(3859,43,56),(0x23970,43,58),(13178,45,58),(0xb9165,46,46),(0x36c4d,46,52),(0x4a4ec,46,58),(0x34aa7,48,54),(0xa918c,48,59),(0x143b74,49,49),(59970,49,51),(30771,49,57),(0x44a07,49,58),(67230,51,51),(0xc97a2,51,56),(0x4f026,51,59),(97166,52,53),(0xacce4,52,58),(7045,54,54),(0x5ab67,54,57),(696,54,59),(0x4790f,56,59),(0x179851,57,57),(0x7f51f,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(247,![12,22,-37,0,28,3,-40,3,-14,-5,11,21,-1]),(939,![8,-1,29,0,-1,-2,-2,12,-40,19,-20,30,0]),(79,![24,-25,18,0,2,32,-29,15,-22,-33,1,-40,38])]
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
theorem conclusion : AffineWireTree.Solves t7151 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7151

namespace W113Vega13.C00.N7152
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7152
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7152.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,93716,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224020306012c02]⟩,⟨2,58730,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,27780,0x120111100,[.raw 2 0x3fdf55f 12 0x12f012e012b06012c020c04]⟩,⟨2,40334,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b02193b193a32346431192e192c012a04271e191e167d15]⟩,⟨2,0x200f7,0x1101210000,[.raw 2 0x3f5ddff 10 0x139020134020b020006]⟩,⟨2,65160,0x120101010001,[.raw 2 0x37dddfd 8 0x131020134020904]⟩,⟨2,0x19b20,0x110101020001,[.raw 2 0x35ddffd 10 0x1310201370203020106]⟩,⟨2,14000,0x110101010002,[.raw 2 0x35dddff 8 0x131020135020304]⟩,⟨2,11471,0x110201010001,[.raw 2 0x35fddfd 10 0x131020136020c020106]⟩,⟨2,13879,0x1210101100,[.raw 2 0x3f7775f 10 0x136020131020c020106]⟩,⟨2,0x1acd7,0x10110201100,[.raw 2 0x3dd7f5f 12 0x12f02013b020c020b020108]⟩,⟨2,7710,0x101101210000,[.raw 2 0x375ddff 10 0x139020b040134020004]⟩,⟨2,79441,0x1000120110100,[.raw 2 0x1fdf5df 10 0x137022404012c020304]⟩,⟨2,96368,0x1101211000,[.raw 2 0x3f5dd7f 14 0x139020304013501340131020b08]⟩,⟨2,8868,0x110101021001,[.raw 2 0x35ddf7d 10 0x1310203040137020104]⟩,⟨2,8880,0x1210101110,[.raw 2 0x3f77757 10 0x1360201040131020c04]⟩,⟨2,4452,0x1110201010001,[.raw 2 0x15fddfd 10 0x131020c040136020104]⟩,⟨2,21290,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,1953,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201370224020306]⟩,⟨2,8526,0x11011200011,[.raw 2 0x3d75ff5 42 0x2de3b01fa3801af3101af2f02932c032a03280e2701c8241e1f641d01aa19018c1606871b012b020c04]⟩,⟨2,4775,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,31761,0x1101101210001,[.raw 2 0x175ddfd 24 0x1af3102932d0b2a0429282146136e126e1105d511013802]⟩,⟨2,1173,0x100100121100,[.raw 2 0x37df75f 25 0x12b02053805340a3105300a2e021d02180216020e020d0f15]⟩,⟨2,27349,0x1100100121100,[.raw 2 0x17df75f 27 0x12b020c04053b0a380531052f0a2e041d0218020e020d0a030f15]⟩,⟨2,26035,0x111021001011,[.raw 2 0x357df75 10 0x12c0203040137022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7152.length) := [(9530,0,0),(18157,0,1),(17991,0,2),(18494,0,3),(19256,0,4),(18496,0,5),(19181,0,6),(18071,0,7),(18349,0,8),(19471,0,9),(17678,0,10),(18694,0,11),(18588,0,12),(0x421a2,0,43),(9410,1,1),(19028,1,2),(18531,1,3),(17771,1,4),(18631,1,5),(18088,1,6),(18996,1,7),(18840,1,8),(17694,1,9),(19585,1,10),(18373,1,11),(18531,1,12),(7540,1,46),(9436,2,2),(18580,2,3),(18141,2,4),(18591,2,5),(17802,2,6),(19222,2,7),(18666,2,8),(17580,2,9),(19441,2,10),(18401,2,11),(18523,2,12),(9293,3,3),(18539,3,4),(18566,3,5),(18525,3,6),(18548,3,7),(18563,3,8),(18488,3,9),(18558,3,10),(18588,3,11),(18546,3,12),(95820,3,13),(0x68271,3,29),(0x2edf3,3,31),(0xf81f3,3,45),(0x18e795,3,46),(0x189cfa,3,49),(14684,3,58),(9428,4,4),(18564,4,5),(19473,4,6),(17719,4,7),(18599,4,8),(19439,4,9),(17824,4,10),(18658,4,11),(18588,4,12),(9267,5,5),(18411,5,6),(18655,5,7),(18537,5,8),(18401,5,9),(18644,5,10),(18560,5,11),(18546,5,12),(9597,6,6),(17972,6,7),(18466,6,8),(19310,6,9),(17805,6,10),(18659,6,11),(18539,6,12),(9528,7,7),(18726,7,8),(17808,7,9),(19399,7,10),(18413,7,11),(18513,7,12),(9159,8,8),(18750,8,9),(18299,8,10),(18641,8,11),(18603,8,12),(9488,9,9),(18159,9,10),(18545,9,11),(18523,9,12),(9426,10,10),(18640,10,11),(18512,10,12),(9255,11,11),(18580,11,12),(0x12c5b9,11,46),(9296,12,12),(0x3678a,12,19),(0x64ffc,12,26),(45174,12,29),(0x1622ee,12,46),(0x5a582,12,50),(0x95fac,12,57),(0x2fca8,14,58),(0x35998,14,59),(0x42225,15,43),(0x55387,17,59),(79641,18,43),(0x19e33,18,52),(25520,18,55),(41366,18,56),(0x42c9d,19,43),(44795,19,46),(0x2db85,23,43),(0x60308,24,36),(7305,24,39),(0x1bea5,24,59),(49461,25,43),(0x173e8e,29,36),(0xcc773,29,59),(38353,31,56),(0x138760,33,36),(29341,33,39),(0x2ccea,33,43),(11701,33,59),(0x25c7f6,36,43),(0x214dae,36,46),(0x260501,36,52),(0x26df7b,36,55),(0x26b5d0,36,57),(25027,39,54),(0x1a263,43,43),(0x23beae,43,58),(0x31d01,44,55),(0x2282d,44,56),(99673,46,46),(0x150711,46,58),(0x1b6ca6,46,59),(0xc3039,49,58),(0x347e0,50,50),(0x488ab,50,54),(0x5fa7b,51,56),(0x8fb5c,52,53),(0x7a0c7,52,54),(0x269fb7,52,58),(86587,54,56),(0x128dfd,54,59),(0x584da,58,59),(67292,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x33d93,![4,0,1,0,-1,0,-3,0,-1,0,0,2,0]),(755,![3,-10,31,0,-40,8,21,-20,6,16,-2,2,0]),(2125,![18,-31,-17,0,-5,0,7,-14,24,-31,40,-11,0]),(487,![37,-34,-36,0,40,-5,39,-37,-1,40,-40,6,0])]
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
theorem conclusion : AffineWireTree.Solves t7152 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7152

namespace W113Vega13.C00.N7153
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7153
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7153.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0x5241ccc1701ec5cea8,0x120101010001,[.raw 2 0x37dddfd 8 0x131020134020904]⟩,⟨2,0xae42757a4d97d4764,0x110101020001,[.raw 2 0x35ddffd 10 0x1310201370203020106]⟩,⟨2,0x54d92744dd80cecfa,0x110101021001,[.raw 2 0x35ddf7d 10 0x1310203040137020104]⟩,⟨2,0xd3bc08b1da4c2d51a,0x1001210101110,[.raw 2 0x1f77757 10 0x136020c020106013102]⟩,⟨2,0x6ea732ca194bc995e,0x1210101110,[.raw 2 0x3f77757 10 0x1360201040131020c04]⟩,⟨2,0x4098812a4b74009c2,0x110201010001,[.raw 2 0x35fddfd 10 0x131020136020c020106]⟩,⟨2,0x23e253fd79a417201a,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13202013a0203020006]⟩,⟨2,0x10333dd07026e754f2,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13002013a020004]⟩,⟨2,0x2087e3b989dba8c64a,0x1102111000,[.raw 2 0x3f5f57f 12 0x139020304013a020c020006]⟩,⟨2,0x9f65b593fc2d8eb5e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1a28fadef34a035978,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xc1b1858bc89ce9ed6,0x1101210000,[.raw 2 0x3f5ddff 10 0x139020134020b020006]⟩,⟨2,0x143c755ce3e600cd92,0x110101021110,[.raw 2 0x35ddf57 23 0xa3a05340530052b0421041d02180a0c0a030f13012d02]⟩,⟨2,0xb0ff1085f0414d09a,0x1001010100112,[.raw 2 0x1f777d7 8 0x135020131020304]⟩,⟨2,0x84d7d3aefb6592b8e,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xb3eed3dc2d6de67e6,0x1001010120100,[.raw 2 0x1f777df 10 0x1370201310203020106]⟩,⟨2,0x8e32ce2010fac87ce,0x1001010121100,[.raw 2 0x1f7775f 10 0x1370203040131020104]⟩,⟨2,0x191bbeb78dd3bc6d82,0x20010101110,[.raw 2 0x3ff7757 10 0x138020131020c020906]⟩,⟨2,0x27fe4a20abce775b3c,0x10010201110,[.raw 2 0x3df7f57 24 0x1380201af3102932d0b2a0429282146136e126e1105d511]⟩,⟨2,0x45453e05d598d0056,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x3606a4e4e09b552b4,0x121101010001,[.raw 2 0x375ddfd 8 0x131020904013402]⟩,⟨2,0xaf51afddced0c6bca,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0xf846e6d75c7dc3f52,0x1001210101100,[.raw 2 0x1f7775f 10 0x136020c040131020104]⟩,⟨2,0x98146c04779778604,0x1121101010001,[.raw 2 0x175ddfd 10 0x131020c020906013802]⟩,⟨2,0x228d8a8fc6f5715a92,0x1001020111001,[.raw 2 0x1f7f57d 30 0x12d02030408813a0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x15358b92dae45545a8,0x111021000011,[.raw 2 0x357dff5 12 0x12c02012f012e012b020c08]⟩,⟨2,0x3bf8d082a49d79bd6,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x1011bace9e00b1edb2,0x110121000110,[.raw 2 0x35ddfd7 30 0x8813a0b2a03290b2707b6241e216e1f01be1d01dc180a9413012d020304]⟩,⟨2,0x8866e788e0194cdd6,0x1110010201111,[.raw 2 0x15f7f55 10 0x134020b020006013902]⟩,⟨2,0x8ab6603e19128cf3e,0x110121000011,[.raw 2 0x35ddff5 10 0x12c0224040137020304]⟩,⟨2,0x6303aae4370285808,0x1011011200011,[.raw 2 0x1d75ff5 23 0xa340a3205310f2c0a2402190416021502121413012b02]⟩,⟨2,0x59a30639ab5ebc6ae,0x1110010200111,[.raw 2 0x15f7fd5 14 0x13501340131020b080139020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7153.length) := [(0x17e144d771b95c093e,3,38),(0x3e41dcb255fcf950da,3,40),(0x76ce25f162142ffac,3,42),(0xcb20fbc5638cbd3b2,12,39),(0x1e363c9d79c87459f4,14,14),(0x43d0553e8fbf687a08,14,44),(0x2a164f27b53be58d08,14,51),(0x138464a9e3a36ceecc,15,36),(0x8ff74a3f7850515ac,15,43),(0x10269fb4e1badfaa8a,16,52),(0x14208c106fe94050f4,16,58),(0xe4e2ae63194b9c66a,17,43),(0x473d9c314f6ffd69c,18,24),(0x1e6ff6eb165508b67c,18,29),(0xafeeb03d71fabce8c,18,43),(0x11bed7186b0135b61fa,18,55),(0x82588c09a69542098,18,57),(0x70f08ef619ff4d688,19,29),(0x58012660f147af18f6,19,43),(0x14f73ebc63290feb8a,19,46),(0x46760815fa3792163c,20,36),(0x673dec08bbcc64379c,20,52),(0x88abc4351693874ba,20,56),(0x842c441cfa747ca648,20,58),(0xf27feee6fd2429c9c,23,43),(0x158187e9b57ba59d9e8,24,36),(0xaa729a9e895f681930,24,45),(0x2a5842768fea3e7046,24,53),(0x44a09745d5183c226a,24,58),(0x18c6a8e458b9168d98,25,29),(0x18b4d7d09ed456cf28,26,43),(0x2903382a808176e662,26,45),(0x1bd8e22a8952b1d28,26,46),(0x6674743de95f49338,26,58),(0xa8acedb4e08f89cd68,27,58),(0x181262d03267c54cf0,29,31),(0x4fc19fbab94899830c,29,36),(0x9d004fe45eab294150,29,58),(0x4010e8bd8c807050d6,30,43),(0x2844abb22c0732c3c,31,49),(0x406dc85e5a4c4e0f7c,31,58),(0x115b16cbcacbf65bd0c,32,36),(0x6caca82ddfa352b01c,33,36),(0x3182a4b5e8b73a3820,33,43),(0x52cb4e667a41dac3a,36,38),(0x4f3e2acfd2194496c,38,43),(0x12148088159a22978e,39,50),(0xf7ff28a373fd4f44a,39,53),(0x1022bdeef87f8627a6,39,54),(0x9676c7953c993c5e2,40,49),(0xf3c76e400f984bd8,40,54),(0x9d8a1ccc3d756ca94,40,57),(0xa26d80e763eef68aa4,46,46),(0xe8c40a11c9290df2d,47,56),(0x778330b6579e39c68c,51,51),(0x5507410f5f04bc2afe,51,54),(0x46e3bbe220bca4d229,52,54),(0x12de5134d0bbb376127,53,55),(0x11ac6cc44b6aac7e4f4,54,56),(0x1023d286a457c7994fd,57,57)]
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
theorem conclusion : AffineWireTree.Solves t7153 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7153

namespace W113Vega13.C00.N7154
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7154
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7154.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x28765e06f52d8,0x1001210101110,[.raw 2 0x1f77757 10 0x136020c020106013102]⟩,⟨2,0x220e65bec2d21c,0x1001010101112,[.raw 2 0x1f77757 8 0x135020304013102]⟩,⟨2,0x9489cefa0ef80,0x201101110000,[.raw 2 0x3f5d5ff 10 0x132012c012b06013902]⟩,⟨2,0x24c71fc8d247ca,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13202013902]⟩,⟨2,0x71d3a44e57bc0,0x2110010001111,[.raw 2 0x35f7f55 6 0x13902013202]⟩,⟨2,0x12668d688c5410,0x1210010001111,[.raw 2 0x1df7f55 10 0x139020132012c012b06]⟩,⟨2,0x122211686135d2,0x1001201110000,[.raw 2 0x1f7d5ff 21 0x132020f390a3605330a240221021f041d02101411]⟩,⟨2,0x28a114d0955a4e,0x110101020001,[.raw 2 0x35ddffd 12 0x131020134012e012b020908]⟩,⟨2,0x3ae61abfd77796,0x120101010001,[.raw 2 0x37dddfd 8 0x131020134020904]⟩,⟨2,0xdfd043f369104,0x110101021001,[.raw 2 0x35ddf7d 10 0x1310203040137020104]⟩,⟨2,0x201d20d32fc20e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x28a74f40407394,0x110210001111,[.raw 2 0x35f7f55 21 0xf390a3605330a240221021f041d02101411013202]⟩,⟨2,0x3827a8d6a837c0,0x1000120111100,[.raw 2 0x1fdf55f 19 0x13901370130012f012e012b0224020f012c02]⟩,⟨2,0x13067fe9f28f4,0x110101011002,[.raw 2 0x35ddd7f 8 0x131020304013502]⟩,⟨2,0x10b6cbc6f3573a,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b020a340a3205310f2c0a2402190416021502121413]⟩,⟨2,0x820aa5e91d204,0x1010010201111,[.raw 2 0x1df7f55 12 0x1340200040132012c012b06]⟩,⟨2,0x2cbeeadcb1f428,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x3ddaefae5dd14,0x10010201110,[.raw 2 0x3df7f57 25 0x1380201af370293310b2a0428281a6e13018c12281105d511]⟩,⟨2,0x1f6f083433d40,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7154.length) := [(0xf46d68e09c812c,0,51),(0x2e3dc85a23b4d0,2,39),(0x458ebcaf196cb4,3,38),(0x4981c6948e0e4,3,40),(0x3c8aebe2fb344e0,3,49),(0xf6cc4312952cac,3,51),(0x19ed674663bc9e,14,46),(0xb392951e4df0e,14,56),(0x1e8c4c7ae1dafe,15,43),(0xba5ae770bd6ec,18,43),(0x8202f03675acb4,18,55),(0x4a90c7f377ba96,18,56),(0xa1f927b8a09008,18,57),(0xa7a149cc3f04c6,19,43),(0x16c4473282f56,19,50),(0x2387216d939660,22,44),(0x27aaf983eeb2cf8,24,36),(0x2120bca3642138,24,43),(0x25dd925f93b7a6,25,46),(0x1707c7d1ab57a4,25,53),(0x8d9ac076489fa4,25,57),(0x926ec0e757f130,26,35),(0x56b5d4ff280768,26,36),(0x8ed7ca552773ac,26,43),(0x5f6946689f558e,26,46),(0x9de442e20ec728,29,35),(0x11fc88cc1eadee0,29,36),(0x466f174a14d144,29,49),(0x360cd8928ee736,29,56),(0x2722fb53eacee4,31,46),(0x10e2ec98df04bc,31,56),(0x20018e08736e0c,32,46),(0x16d8913622f62d8,33,36),(0xbf6e21ee22fd0,33,39),(0x5c67a0b6f04e3c,33,43),(0x202c8e928d7e18,33,44),(0x66dc279f632932,33,46),(0x50637e3efe0838,33,51),(0xfe36b741da1780,35,53),(0x1940299f14b9fb0,35,54),(0x3e1ea8f8591fd4,35,57),(0x1101eaba7163816,36,43),(0x2db92780fe3c7c0,36,49),(0x1d9fd82be598156,36,50),(0x136e649d33d74b8,36,52),(0x144bab8afa63b4c,36,55),(0x549a95ec7864430,36,56),(0xda14410b28c86,39,50),(0x65dd240346f68,39,53),(0x110911c2eea5e6,39,54),(0x6110d74da9fc3b,43,43),(0x7663a2703370a6,43,48),(0x23c01bb51157b,43,50),(0x761bd0e0184aff,46,46),(0xdb4a625364ca4,46,51),(0x4fd02c0720d903,46,55),(0x626e4f9c05b11e,46,56),(0x11a770952dcb48a,48,48),(0xa9c1b3881c190,48,49),(0xa8e373afbe0424,48,51),(0x11d78336f40d510,49,49),(0xc7429571349d4,49,51),(0xf25c6f2d495aed,49,56),(0x684d0426d1f607,50,50),(0x687fcbd65a0a25,50,54),(0x5892d68cfb24f0,51,51),(0x285ca5e03806c,51,54),(0x3c280c6f321f24,52,53),(0x64ddccfce816cc,53,56),(0x6de01ab27c6f30,54,55),(0x29effc29fe8d421,54,56),(0x2a806d7a72e593e,56,57),(0x1cb3c7b6bfe0368,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t7154 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7154

namespace W113Vega13.C00.N7156
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7156
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7156.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,66727,0x100100121100,[.raw 2 0x37df75f 25 0x12b020539053405320531052f0f2e0220021d0216040d1415]⟩,⟨2,21212,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b020a340a3205310f2c0a2402190416021502121413]⟩,⟨2,0x18e8f,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201380134012c06]⟩,⟨2,92331,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1390132012b06012c02]⟩,⟨2,0x3271c,0x120101010001,[.raw 2 0x37dddfd 38 0x13102048d3901af3704bf3401af3301af3001af2b1727022602de2301a01d141a141607cf19]⟩,⟨2,21142,0x1002101110000,[.raw 2 0x1fdd5ff 10 0x132020139012c012b06]⟩,⟨2,71147,0x1001201110000,[.raw 2 0x1f7d5ff 12 0x132020139012c012b022408]⟩,⟨2,85088,0x110210001111,[.raw 2 0x35f7f55 12 0x139012c012b022408013202]⟩,⟨2,13308,0x10210101100,[.raw 2 0x3df775f 8 0x12f020138020104]⟩,⟨2,10248,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x1d15f,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f0201380223020106]⟩,⟨2,65025,0x1001010120110,[.raw 2 0x1f777d7 10 0x1370201040131020304]⟩,⟨2,44084,0x1012010001111,[.raw 2 0x1df7f55 10 0x139020132012c012b06]⟩,⟨2,36901,0x102101110000,[.raw 2 0x37dd5ff 10 0x132012c012b06013902]⟩,⟨2,5103,0x1011011200011,[.raw 2 0x1d75ff5 23 0xa340a3205310f2c0a2402190416021502121413012b02]⟩,⟨2,10496,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1380134012c06012b02]⟩,⟨2,17384,0x1010010201110,[.raw 2 0x1df7f57 29 0x134020f3805361e331e320f2c1e2b012a28230621081f081d0a124619]⟩,⟨2,12018,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x12e02012f020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7156.length) := [(5069,0,0),(9804,0,1),(10037,0,2),(9791,0,3),(9594,0,4),(9791,0,5),(9548,0,6),(9960,0,7),(9667,0,8),(9742,0,9),(9859,0,10),(9698,0,11),(9670,0,12),(5539,1,1),(9713,1,2),(9821,1,3),(10264,1,4),(9303,1,5),(10250,1,6),(9954,1,7),(9755,1,8),(9494,1,9),(9437,1,10),(10526,1,11),(8994,1,12),(31452,1,51),(5128,2,2),(9800,2,3),(9301,2,4),(9764,2,5),(9603,2,6),(9911,2,7),(9894,2,8),(9709,2,9),(9886,2,10),(9777,2,11),(9541,2,12),(0x16f97f,3,3),(9783,3,4),(9824,3,5),(0x171d2b,3,6),(9777,3,7),(9810,3,8),(9807,3,9),(9804,3,10),(9841,3,11),(9785,3,12),(0x149695,3,43),(0xa23bc,3,45),(0x24b5d0,3,46),(0x144070,3,47),(0x132863,3,48),(0x5d27b2,3,49),(0x2f9054,3,52),(0x15b935,3,55),(0x134b1d,3,56),(0x279fc5,3,57),(5235,4,4),(9827,4,5),(10036,4,6),(9806,4,7),(9489,4,8),(9884,4,9),(9533,4,10),(10042,4,11),(10030,4,12),(5204,5,5),(9243,5,6),(9727,5,7),(9476,5,8),(10155,5,9),(9766,5,10),(9355,5,11),(10373,5,12),(5320,6,6),(9646,6,7),(10263,6,8),(9648,6,9),(9709,6,10),(10234,6,11),(9582,6,12),(5024,7,7),(9661,7,8),(9528,7,9),(9921,7,10),(9922,7,11),(9312,7,12),(5195,8,8),(9791,8,9),(9946,8,10),(9831,8,11),(9665,8,12),(5108,9,9),(9585,9,10),(9490,9,11),(10336,9,12),(5107,10,10),(9707,10,11),(9545,10,12),(5207,11,11),(9404,11,12),(5546,12,12),(0x301ff,12,52),(67888,16,35),(0x20c92,17,43),(0x5804a,18,43),(0x27571,18,46),(0x4ab39,19,43),(0x1f5cc,25,43),(0x128d4e,29,36),(33957,29,44),(9445,29,51),(73869,29,54),(0x5ba6b,31,43),(17854,31,51),(0x7b3c8,31,52),(0x41984,32,36),(0xc6c0a,33,36),(9667,33,39),(0x34af0,33,44),(0x20349,33,51),(0x23471,33,54),(3780,35,46),(0x11ee9f,35,54),(0xa63b1,35,56),(0x173ba0,35,57),(0x4f441,36,43),(0x812ce,36,46),(0x8636b,36,51),(0x1dda2a,36,52),(77779,36,54),(0x294dc1,36,55),(5399,39,43),(833,39,46),(38956,39,54),(37711,39,57),(0x2c84f,43,53),(0x6a753,43,54),(0x519bf,44,44),(0x13f0f5,44,46),(0x41940,44,51),(49074,44,57),(80924,46,46),(0x91c03,46,53),(0x7bb33,46,56),(0x6ae01,50,50),(0x710d3,50,54),(0x5e8cf,51,51),(69113,51,53),(0x12ba68,52,53),(0xc8f9e,52,54),(34478,52,56),(2496,52,57),(0x2006c,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(35,![40,29,17,0,-10,8,-38,-26,-4,21,-23,6,14]),(73,![4,-8,-5,0,24,-4,-5,4,-39,-20,6,40,35]),(41954,![4,-2,-1,0,1,1,-2,1,-1,-3,2,-2,-3]),(16,![1,40,0,0,10,-12,4,14,-8,-11,-4,19,-36]),(913,![21,28,37,0,-13,-2,-3,1,-15,3,-40,12,10]),(505,![16,21,-16,0,34,-2,-14,25,-36,-40,9,19,-19]),(718,![20,-13,30,0,-40,-15,-11,18,13,-20,27,-4,-35]),(455,![8,-21,4,0,-4,31,-40,8,-26,12,2,-24,12])]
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
theorem conclusion : AffineWireTree.Solves t7156 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7156

namespace W113Vega13.C00.N7157
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7157
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7157.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xfae2dc327b3e30,0x120101010001,[.raw 2 0x37dddfd 8 0x131020134020904]⟩,⟨2,0x170c8d156b84d0,0x110101010002,[.raw 2 0x35dddff 8 0x131020135020304]⟩,⟨2,0x1993e6d8508ea0,0x110101011002,[.raw 2 0x35ddd7f 8 0x131020304013502]⟩,⟨2,0xff02f2115a236,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x3370d776d11036,0x1001101210000,[.raw 2 0x1f5ddff 12 0x132020134012c012b020008]⟩,⟨2,0x4da7109703372e,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201380134012c06]⟩,⟨2,0xff6250ef7bb80,0x1001010120110,[.raw 2 0x1f777d7 10 0x1370201040131020304]⟩,⟨2,0x4d892ac7476262,0x1000120110100,[.raw 2 0x1fdf5df 10 0x137022404012c020304]⟩,⟨2,0x23e3e0c53f0468,0x1000120111100,[.raw 2 0x1fdf55f 14 0x1380134012f012e012b0a012c02]⟩,⟨2,0x20a34fca8177f8,0x1001010101112,[.raw 2 0x1f77757 8 0x135020304013102]⟩,⟨2,0x33df2ffb46ca5e,0x1001010120100,[.raw 2 0x1f777df 10 0x1370201310203020106]⟩,⟨2,0xcdd5ec518cd6e,0x10210101100,[.raw 2 0x3df775f 8 0x12f020138020104]⟩,⟨2,0x20be9d2c1538e2,0x1001210101100,[.raw 2 0x1f7775f 12 0x13801360134060131020104]⟩,⟨2,0x79e53106e32988,0x100101211000,[.raw 2 0x37ddd7f 31 0x13902030402933701af3501af3401af310b2a04292821461d01dc1605d513]⟩,⟨2,0x55414fbc37fda,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1380134012c06012b02]⟩,⟨2,0xfd10ee3323d6,0x1011010200111,[.raw 2 0x1d77fd5 31 0x2933701af3501af3401af310b2a04292821461d01dc1605d5130139020304]⟩,⟨2,0x253f817a265f4a,0x110010200111,[.raw 2 0x35f7fd5 14 0x13501340131012c012b0a013002]⟩,⟨2,0x29c58c9c64ca,0x110010201111,[.raw 2 0x35f7f55 12 0x134012c012b020008013202]⟩,⟨2,0xa2a2e9550efaa,0x111021000011,[.raw 2 0x357dff5 14 0x12c0201380134012f012e012b0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7157.length) := [(0x1e60382d7b1040,3,13),(0x29910182286e0e4,3,14),(0x1cc94ab618806e8,3,15),(0x15109724521d938,3,26),(0x24224398bf85fc,3,33),(0x36393822781e18,3,40),(0x1c6ab85555c8ea8,13,56),(0x7b284492b73d48,14,14),(0x11117f72872ea7c,14,54),(0x6324e70b516ba,15,46),(0xb0ab3762fbe636,15,52),(0x3c9d1a0d076d7c,16,29),(0xf9c6bc8f664952,16,43),(0x3e3ea676208f70,16,46),(0x1604332cfc5e3a,17,46),(0x16d17a0302a8306,18,43),(0x1163ab12402d38,18,46),(0x347b808a26ea34,22,35),(0xb1c160357745da,22,51),(0x54911e08623b6a,23,46),(0x5049a761421be6,23,52),(0x1f8c5ceabbb81b0,24,36),(0x4a1023834937b0,24,46),(0x18d03576e50e4,24,54),(0x1118d785585ce48,24,57),(0x497b0988bbfab6,26,43),(0xa10adf33ebc8d2,27,57),(0x1f43866339a9f0,29,29),(0x347e6f8dadc3b60,29,36),(0x3ea39233f28cba,29,54),(0x23040335ce1b84,29,57),(0xaddc4d4c734de8,31,43),(0x28d1556aebe448,31,46),(0x9aaa1397a11d7e,31,52),(0x32185f39ad0880,31,57),(0x268d65721b9898,32,36),(0x18d1ae5b14b3f12,32,56),(0x2b7181b138b680c,33,36),(0xa194ac4558eb7a,33,53),(0x59dc85383f2624,33,54),(0x259d39177420058,33,57),(0x1bb7642f2a3bed0,35,53),(0x1799f96fe3486e,36,38),(0x116f2c062b92da,36,43),(0x1fd7892812b833e,36,52),(0xaf47a13b3e5e3d2,36,55),(0x24fd9f2bc89014,38,57),(0x616adef9278,39,39),(0x2ea9ed763538a1,39,54),(0x94ca0748783d,39,56),(0xb30e21437416,40,52),(0x39f7baaa64a0ae,42,52),(0x1701f9ea6adeca8,43,45),(0x36fb651e25df68,43,53),(0x622a3c573ad408,44,44),(0x1795a56e2af959d,44,56),(0x110765c60e9637d,45,55),(0x6aee2d1cf08af0,46,46),(0x13c2e9919036425,46,56),(0x37185bb237ec452,46,57),(0x6c146637ecd5a1,47,47),(0xdf4f724a747ff2,47,54),(0x118e4bba6494aa2,49,51),(0x124b06b73a8e891,49,57),(0x152f711ca682640,50,50),(0x20080c387534dc3,50,54),(0x1107c3d769e0e80,51,51),(0x87fd4a1ee3ee80,52,56),(0x22770a0774e6216,53,55),(0x9a8d6ef168ce4,54,54),(0x2027e060a74eae0,54,55),(0x15d4f48ef86abbf,55,56),(0x28b3a0be6239867,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t7157 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7157

namespace W113Vega13.C00.N7158
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7158
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7158.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xa8f0d1508513e852c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2085f061d758e3940,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b022337233423320a2d232c012901280a190a1618157815]⟩,⟨2,0x1b945e41404c79e60,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x45008298cc1908066,0x120101010001,[.raw 2 0x37dddfd 8 0x131020134020904]⟩,⟨2,0x166609da378251ddc,0x110201010001,[.raw 2 0x35fddfd 10 0x131020136020c020106]⟩,⟨2,0x328e21a08f1ae17ea,0x110101010002,[.raw 2 0x35dddff 8 0x131020135020304]⟩,⟨2,0xc620502b3a779aa6,0x110101001112,[.raw 2 0x35ddf57 8 0x137020204012d02]⟩,⟨2,0x18442a16c21c0d892,0x110201001011,[.raw 2 0x35fdf75 21 0x13702053405330532052b0a24021d0418040e0a11]⟩,⟨2,0x8cac4fb2e8b4e3b6,0x1001010101112,[.raw 2 0x1f77757 8 0x135020304013102]⟩,⟨2,0xb2d71e1fe100bcd0,0x1001010121110,[.raw 2 0x1f77757 12 0x134012e012b020908013102]⟩,⟨2,0xb9a47b6298e71c9a,0x1021010101110,[.raw 2 0x1f77757 8 0x134020904013102]⟩,⟨2,0x5108705c5a7e78dbc,0x120111100,[.raw 2 0x3fdf55f 12 0x12f012e012b06012c020c04]⟩,⟨2,0x723b1ed2b8ffbce6,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0xca77b75c4c25dda,0x1001210101100,[.raw 2 0x1f7775f 10 0x136020c040131020104]⟩,⟨2,0x72e51da35ab58520e,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020137020204]⟩,⟨2,0x112cac481fc3e204e,0x1011011200011,[.raw 2 0x1d75ff5 25 0x2337233423320a2d232c012901280a190a1618157815012b02]⟩,⟨2,0x40ba2782d1d1bae8,0x110201010011,[.raw 2 0x35fddf5 10 0x1310201040136020c04]⟩,⟨2,0x861c94263f0813a2,0x101021010011,[.raw 2 0x377ddf5 12 0x12e012c012b06012f020c04]⟩,⟨2,0x14cfa77105cab91a,0x1001010200111,[.raw 2 0x1f77fd5 14 0x13502013401310130012c012b0a]⟩,⟨2,0x1063b1428fd7bd064,0x1010010200111,[.raw 2 0x1df7fd5 14 0x13501340131060130012c012b06]⟩,⟨2,0x1e0dbe830d3abc9bc,0x1010010201111,[.raw 2 0x1df7f55 12 0x1340200040132012c012b06]⟩,⟨2,0xf4393615da9618ac,0x110010200111,[.raw 2 0x35f7fd5 14 0x13501340131012c012b0a013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7158.length) := [(0x17b1dc359a18d8be8,2,39),(0xcb709473209c4be50,3,13),(0x3cc8dcb6c80ddc06e,3,40),(0x88aad1d5b3dc20d58,12,13),(0x4a17fd6cee37905dc,12,26),(0x937b0fe3819d8352e,13,43),(0x2cdabaeb7212b36dc,13,46),(0x19f06e080e3f60112,13,55),(0x1068d07ee19cdde80c,14,14),(0x68ae9d2d66f873d2,14,46),(0x105a75123da3f71f5c,14,48),(0x1005baa22cca1b5cce,14,54),(0x2baa592414e88866e8,14,55),(0xc634058c917fa68b8,15,43),(0x22108ebd573b6eb48,15,49),(0x23c3fd3da7d8d021c,16,52),(0x1109724953eeca37c2,17,43),(0xdf2f496bba719d3b0,18,46),(0x29e31870cf6be2196,18,52),(0x29b8ce1f0db6ced5e,19,43),(0x2091ea7d3e72bff2a,19,46),(0x2f43b4aac1c6b40a0,21,51),(0x784005a24fb92734e,21,52),(0x151459a7a5acbf578,22,46),(0x81f04c940bae0adb8,22,52),(0x3896cacc90872bf74,23,24),(0xa8687810d5c7c8578,23,52),(0x2e373b37d4d7e950,24,25),(0x12b10b0e4d02bec90,24,31),(0x12aec8930255f4280,24,36),(0x11e27a033454ed088,24,39),(0xad52ccd341cc7052,24,42),(0xcd86d2c9458ba3180,24,50),(0x4062b0039c9fa595a,24,54),(0x1f2e1b5386efdb6f28,24,55),(0xa05c6a7d77d2ff9fe,25,50),(0x80037f5e7b324c4d2,26,43),(0xab5a84489f74cdcee,26,45),(0x681a411f8782bae4,26,50),(0x717fd51068829b868,28,51),(0x19f983c3d27915b174,29,36),(0x5517b2afc23c8308,29,39),(0xed6fe39b366f9ca,29,40),(0x16683341f723a7cc,29,43),(0xdaa9f197872e2a49a,29,46),(0x230f039f95d0d2c90,29,50),(0x25bfd49a8293edeb2,29,54),(0xa305d1f0348734630,29,55),(0xe08a62f513340554,30,52),(0xa4d38f82d457ac650,31,52),(0xa4d6cbec74fb8e3e2,32,43),(0x1aacf0bc5838b739be,32,50),(0x52035f00e0f87090c,32,51),(0xc6e0fefeba431a920,32,53),(0xe5328f2f06de3e966,32,54),(0x1c46123bbbed4c869c,32,55),(0x15ddbb5d371fbab0,33,39),(0x49c2c36b007a836ac,33,45),(0x7a8d5e4dd9e7da14a,33,52),(0x1856d9bae58a57e234,33,55),(0x6d709c2a6b024fd,39,50),(0x92a5526dea712bbc,40,49),(0x7272d8a453c29f6f,42,51),(0x1133001e03ab52092,42,52),(0x5463bf8b73a1b62f2,43,50),(0x15a7c0f4b2084dfd,47,49),(0x10019cbe88651e8b47,49,49),(0x33f52a07021f51eca,50,51),(0x33f52a07021f51eca,51,51)]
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
theorem conclusion : AffineWireTree.Solves t7158 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7158

namespace W113Vega13.C00.N7162
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7162
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7162.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xb33a0ba5a3b51fdf297af56e80,0x1101211000,[.raw 2 0x3f5dd7f 29 0x139020a361435053405331431052d0a2b1423021f02160a10060e2319]⟩,⟨2,0x8a64609f5bf704cf1d4aa7baa0,0x1110210000111,[.raw 2 0x15f7fd5 10 0x138020c020006013902]⟩,⟨2,0xc17e2dda264648edabb12b5f3c,0x120101010001,[.raw 2 0x37dddfd 8 0x131020134020904]⟩,⟨2,0x53f3abefbd1b17ff03bd57f604,0x110101020001,[.raw 2 0x35ddffd 12 0x131020134012e012b020908]⟩,⟨2,0x44f259de8f7325e2587477ff34,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x54f8d402dfb22e150775709400,0x110101021110,[.raw 2 0x35ddf57 23 0xf390a380a360534052b04210218040e0a030f13012d02]⟩,⟨2,0x8ab4c791f8276737e0467105c0,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x6909dca432f97a73bc67a069e0,0x110210001111,[.raw 2 0x35f7f55 10 0x1380203020006013202]⟩,⟨2,0x4234fe9c0a3edc86a001cf9500,0x101101210000,[.raw 2 0x375ddff 12 0x132012c012b060134020004]⟩,⟨2,0x7739ed5fdad56a1714dfa51060,0x1001010100112,[.raw 2 0x1f777d7 8 0x135020131020304]⟩,⟨2,0x463b256f2c0aa023135bd2080,0x1001210101110,[.raw 2 0x1f77757 12 0x13801350130020308013102]⟩,⟨2,0x9d6661611a600cd070fe265e0,0x110121100,[.raw 2 0x3fd775f 12 0x12f012e012b060137020c04]⟩,⟨2,0x5d1f231f798995f926930b440,0x1001010200111,[.raw 2 0x1f77fd5 27 0x1350201c83964367d347d31642c7d2b042801271e201e1002ac15]⟩,⟨2,0x227b166758ae28f8456ef49d00,0x1001020111001,[.raw 2 0x1f7f57d 10 0x12d0203040138020604]⟩,⟨2,0x3056c4ffc1f7857aa0aac08f80,0x1001010120001,[.raw 2 0x1f777fd 23 0x12d020f390a380a360534052b04210218040e0a030f13]⟩,⟨2,0x3b161871d6358427c1df3d54a0,0x1001010121001,[.raw 2 0x1f7777d 14 0x12d020304013901380136020208]⟩,⟨2,0x2f0b7cd1d3219c84bd524acfac,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b020a340a3205310f2c0a2402190416021502121413]⟩,⟨2,0x1a41eb93d708f86da42f4e9b20,0x1121001010011,[.raw 2 0x177ddf5 8 0x137020c04012f02]⟩,⟨2,0x372198a5a8af3b441fe5879020,0x110121001110,[.raw 2 0x35ddf57 10 0x1380206020306012d02]⟩,⟨2,0x1a9a3d481d280567560702cd60,0x111001020011,[.raw 2 0x357dff5 12 0x13702012f012e012b020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7162.length) := [(0x61c03a595d659640413dce1ab20,0,51),(0x420fc36c12a04da27e1c896b060,0,52),(0x1daa359a1cb3402e3d445f2d2b00,0,54),(0xb9cc1745879a19af5d7a2f9a900,0,56),(0x72049fcddff43cf1a9fb70d80c0,2,36),(0x2212c798748e5680fa26f8ac20,2,39),(0x11a0b3b3356d638b3a23d913ce0,2,56),(0x5cc41386ebe954aa78e677e3ec0,3,35),(0xac0e31bc0960e7b3ceb42e7c060,3,45),(0x33c1664fc73e8495db07d47e400,3,47),(0x13e7c724b42f6361ea65d8e15420,3,49),(0xa8807d0a6fac25ece97eebd2900,3,52),(0xf59d8db5dca93250486b62e240,12,32),(0x59e90ceeb4f298df1a14263040,12,35),(0x8ba669a9f0c3888ce74ea997420,12,51),(0x90cd333dd603f5eeb9c464b7aa0,12,52),(0x652bca1957005501f9f011d6ec0,12,54),(0x13f028409946daa176f8f533080,12,57),(0x12366145ee4511273c8b73051c0,14,18),(0x42d355380d87f47dc39c43c100,14,20),(0xafce306d4d50d329af75f62180,14,29),(0x46bbc308024cc5b0a280b23440,14,36),(0x4e1a103e55a526dc5d84fdf60,14,39),(0xde5d946dd37062e9c0ba348b00,14,48),(0x30a7d9314f48d56209208f2240,14,50),(0x2d587d25a593e2953de26b5ed20,14,53),(0x1850239e47fd8847fc4dce921a0,14,56),(0x98c7c1fe676b153b8679724400,14,57),(0x4e4fc7cb0fb99e522a72e749c0,18,24),(0x95d90d820846cf424c52c802a0,18,47),(0x1dd95c851a6975b6206b8dabee0,18,52),(0x1235da71ab35bd46fe1d1102274,19,43),(0xfbe614ad6ee17c9ee85ffec93e,20,43),(0x1c146b335f0796f724d4c38f80,22,31),(0xc317ac09cfa1d7f0dc181cec50,22,43),(0xee7d20c6132035ca598ea0a640,22,56),(0x1d1ae28a6d9776319aa97ce74c0,24,35),(0x8e83316de2dd7b8a291c28d2980,24,36),(0xbeac08b9710973a82fa4f2c40,24,39),(0x19ffb9fb81266ca18788496f300,29,35),(0x242822e03180afc0f205ed65070,29,43),(0x173b8906942cc93f2a63caa0920,29,54),(0x23926afcb6f3cd2ef701a0a8c20,31,56),(0x24a53df3c0e3c28a2e87fcd640,33,39),(0x3ed2decdb86daf047612cb0aa,33,43),(0x230ce2b66d5d3225329cd83e7a0,35,56),(0x214300c289a6feeffe6a74a4316,36,43),(0x5dc20b073c14a3372c0689ec7c0,36,49),(0x29b6ff997e707c0340eb22f04c0,36,55),(0x18cc48cfd48fa8333364e9dd4f,39,43),(0x64592cd73e56f06687bc52340,39,49),(0x6a94fa924569a0891cbb3334db7,43,43),(0x2d25749a8490ecfeadd76e0b391,43,50),(0x1957d8262843eca94b51f97bd3d,43,54),(0x11562396724dc38c64d96554bee,46,49),(0x64568cbd08260a4fe1683fbfed0,47,56),(0x28929d579414b271ddf3fb7d10,49,51),(0x48ec4e98f6d15c3a06804c8a400,49,54),(0x7989d4254f0e2b70fe8c6cb1f60,49,57),(0x17544b579d632092dfb6860adf0,51,53),(0x87e54afda92974caf124d393ba0,52,53),(0xa7626cb363139b847fbebcfda0,52,56),(0x3bc6b02a7bf5af03213a87374e0,53,56),(0xa95124ed58598bc29d501c83e70,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x14d8e8e24ace1a93acbdbc0a40,![1,-4,-1,-1,-2,3,-3,2,-1,1,2,-1,-2]),(0x513179660697169a94383c140,![40,-3,1,14,16,-13,-23,15,-11,-8,-15,5,5]),(0x1ba0444c2db6463b4aff78040,![10,-23,2,-1,-29,27,-23,25,-8,10,16,-16,-40]),(0xda5497a66d435b6b7ddfb5ea40,![0,3,2,3,-3,-2,-1,1,0,-4,4,2,0]),(0x3058c494d9c8730adf44f97600,![1,3,3,1,-1,-1,-1,0,-4,2,-2,4,1]),(0x27ac12d1b2c9a2d6f1823080,![2,-1,-2,30,-10,-22,16,-10,9,-29,40,29,15]),(0xa1204a72d21644a6773fb00,![40,14,-17,-39,34,-34,-3,-14,4,-20,-10,27,-30])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 129
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t7162 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7162

namespace W113Vega13.C00.N7163
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7163
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7163.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x156493d961f2390c22afa,0x2001101110000,[.raw 2 0x3f5d5ff 8 0x132020139020304]⟩,⟨2,0x10e9cf6de26cc1f23af82,0x201101111000,[.raw 2 0x3f5d57f 10 0x130012c012b06013902]⟩,⟨2,0xef85112d22260aa2a82e,0x2110010001111,[.raw 2 0x35f7f55 8 0x139020304013202]⟩,⟨2,0x1d22fe9eda980fb87c08a,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13902013002]⟩,⟨2,0x2469ae6161578f0db9848,0x1210010000111,[.raw 2 0x1df7fd5 10 0x139020130012c012b06]⟩,⟨2,0x1a0e7db6e68b8448f2f92,0x1001010100112,[.raw 2 0x1f777d7 8 0x135020131020304]⟩,⟨2,0x95e7901d5c9862e84f62,0x1001201110000,[.raw 2 0x1f7d5ff 10 0x1320201380203020006]⟩,⟨2,0x494b7d2d7a59f803a246,0x1001010121110,[.raw 2 0x1f77757 12 0x134012e012b020908013102]⟩,⟨2,0x31bf8c5a2501d616f8796,0x120101010001,[.raw 2 0x37dddfd 8 0x131020134020904]⟩,⟨2,0x1c54572f449c9e6daac88,0x110101020001,[.raw 2 0x35ddffd 12 0x131020134012e012b020908]⟩,⟨2,0xd73295f95e6be625e490,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1363bcd65d5602a02385a,0x110101010002,[.raw 2 0x35dddff 8 0x131020135020304]⟩,⟨2,0xb2849ee7ee18dcf80e12,0x110210001111,[.raw 2 0x35f7f55 10 0x1380203020006013202]⟩,⟨2,0x1150f19b2f42c0eee503e,0x1001010200111,[.raw 2 0x1f77fd5 14 0x13502013401310130012c012b0a]⟩,⟨2,0x199c21344ca4bef4aa0e4,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x12d0201380206020306]⟩,⟨2,0x902f63d26bff15ba0eb0,0x1001020111001,[.raw 2 0x1f7f57d 10 0x12d0203040138020604]⟩,⟨2,0x926a05fe54525b266306,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013702]⟩,⟨2,0x10358039f3ccce739f8e0,0x1010010201111,[.raw 2 0x1df7f55 12 0x1340200040132012c012b06]⟩,⟨2,0x28bea0a1ffee9895317c2,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x224dc8a20116b0eed4a6,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b020a340a3205310f2c0a2402190416021502121413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7163.length) := [(0x13a12122f27c609c220538,0,52),(0x2d277570412eaf9573c58c,0,54),(0x34c7bbf89a4ef371483ec,2,39),(0x4349b4cea508247557a6,2,48),(0x7c031507dbd24f2437bb4,3,22),(0x1392cccc6952f64ea8b228,3,24),(0xdb9204da42e9331dfaec8,3,33),(0xf9e044460a2cf905bf0,3,40),(0x657dc57144c2a87543a1e,3,47),(0x3a21ac8847378c58c92e0a,3,49),(0xea1e0c8a20131ac72c4d4,3,57),(0xc130a40770eb02471868,14,48),(0xee7ad618dea9c71ea994,17,43),(0x2c07923948ff59403e4d2,18,46),(0x1738df32bc410a91df232,18,51),(0x6d74b3068e471f42ca710,18,52),(0x48e9412c69614aef35f80,18,55),(0x21a444d41be5401d8a81c,19,43),(0x45ea547bb61ad07d4c0bc,20,43),(0xa45dd00b39136f9816e8,22,39),(0x1a6419a3b28b7e9e472de,22,43),(0xf8d6ce80a8ba9f280cc84,22,51),(0x78129612108048e817da,22,56),(0x177b0e658e42f3cf9d4f28,24,35),(0x240400036becabdb04afb4,24,36),(0x67cc27a0d0fd3a88e6892,24,43),(0xf08c050667b48983e996a,24,46),(0x23eb0e67bedcfaaa1ce60,24,54),(0x44e2421cea16c65697524,29,35),(0xea31092fe03fae63330,29,39),(0x1c171e986a45a3e60b76,29,44),(0x63071d06d7cb0d070bf0,29,46),(0x20b8c904a303e47f0128c,29,51),(0x3aa29fbf674716aeafece,31,52),(0x73b2a10fe0953eeffe260,31,54),(0x2a78cef24dff6dff5400,32,36),(0x1f95ab4039a2441ee64e0,33,36),(0x412192abb8df713a9cd2,33,39),(0x24ead56021d1d55e66122,33,43),(0x2d785c2d33b83ef820cae,33,46),(0x7930e8e568e8fd854ce3a,33,48),(0x8bea2b4e8abb84ad3e662,33,51),(0x9b81133701fce05e3f4ea,33,54),(0xce2e12354bdbc227981a2,33,56),(0xc2172226c31426f8aacbc,36,47),(0x20ab775e3cd4afffbd81ea,36,55),(0x3a9dc7655005436ca7d5,38,53),(0x875738a86c5ac5aed223,39,47),(0x88dd35be20db5caf804f,42,56),(0x14533092efb3d690e6c221,43,43),(0x1cd8949758fd6eed6bf70f,43,50),(0xed80423a62791ae72c533,43,53),(0x51d7f57684e4b49238cfc,43,57),(0x3d76600c6d0490c7fd35b,46,50),(0x23d9272343b9777f99fc6f,46,53),(0x82a337d78e006ebaed2d7,47,47),(0x9fbddc0fc177e9fc2c83f,47,56),(0x1b9046af543e3633623016,49,51),(0x6e391adbb2d559525e37c,49,56),(0x161be407b617fab265c983,50,50),(0x19a8c4ca7062156d4434e,50,53),(0x5f6a8245f1201319dc1f2,50,56),(0x9cf97f16a337c2f11412,51,57),(0x19c21de185d70e4426534c,52,53),(0x111d322998159bc845ba87,52,57),(0x435e66f5068d626bfbee6,53,54),(0xa7a18c38fabcb1d79eae9,53,56),(0x10941b9559ba140ddc067e,54,57),(0x47a332906e3fb3413b8d5,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x35e902fcb72d8a69784,![31,-6,-11,0,37,-14,-40,0,-6,-40,9,-9,31]),(0x5fb75d6877004e99dfc,![19,2,6,0,-12,11,-34,1,-40,25,-4,36,-6])]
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
theorem conclusion : AffineWireTree.Solves t7163 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7163

namespace W113Vega13.C00.N7167
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7167
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7167.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x3be4c2fe6248ed31591d6,0x1001020111000,[.raw 2 0x1f7f57f 17 0x13b02053314240221021e021b040e0f0d]⟩,⟨2,0x2114590013e5188e183fc,0x1001010121000,[.raw 2 0x1f7777f 27 0x13b020f3605340533052b1e2404210220081d041b02193c022817]⟩,⟨2,0x1c6702193bb1d310e305c,0x1001101210000,[.raw 2 0x1f5ddff 21 0x1320205360533052c0a2b0a23041f041602100f11]⟩,⟨2,0x99b78eb8e52c6d8c7ea,0x110101020111,[.raw 2 0x35ddfd5 27 0xf3605340533052b1e2404210220081d041b02193c022817013b02]⟩,⟨2,0x1942cc7387c60dfdd100c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xdd4542a0b04edf3df240,0x20110101100,[.raw 2 0x3fd775f 17 0x12f02053b0a36041d02160211020e0f0d]⟩,⟨2,0x10ddc3a02a0cce589b1fe,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013702]⟩,⟨2,0x95631ae673efb41df49a,0x1101001210011,[.raw 2 0x177ddf5 32 0x193b4b38323764364135322c7d2b03271423041a141930130e0e01f51b012f02]⟩,⟨2,0xca57136992ca991fe100,0x1001010100112,[.raw 2 0x1f777d7 8 0x135020131020304]⟩,⟨2,0x2aea570dbc32f47d36724,0x120101010001,[.raw 2 0x37dddfd 8 0x131020134020904]⟩,⟨2,0x251f44af03fe45267bfc,0x100100211100,[.raw 2 0x37dfd5f 28 0x12b021938323632324b31322f4b2c012a0427322432193c1601c817]⟩,⟨2,0xc37fcf8499d142a78984,0x110101010002,[.raw 2 0x35dddff 8 0x131020135020304]⟩,⟨2,0x81c22867a13e91b02300,0x101101210000,[.raw 2 0x375ddff 29 0x132012c012b0605380a3605350a34052f052d052b0a24041f06161915]⟩,⟨2,0x16ae0e62ee211a5dcd264,0x1001010200111,[.raw 2 0x1f77fd5 14 0x1350201360130012f012c012b0a]⟩,⟨2,0x977cbd2536125dd39ac2,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x194cb81a8e735923f5c88,0x101101210001,[.raw 2 0x375ddfd 32 0x3c3a0f383c330a320a310a2c1e2b032a1220021e041d02191413018c1b013402]⟩,⟨2,0xdca09d63888f31813c02,0x110121000111,[.raw 2 0x35ddfd5 17 0x53314240221021e021b040e0f0d013b02]⟩,⟨2,0xb854b08ca8a9ea0bcd22,0x100100121100,[.raw 2 0x37df75f 27 0x12b02053b053823360534282f412e0126101d02180a16040e4617]⟩,⟨2,0x10e2a87a9b906030c3794,0x1010010201111,[.raw 2 0x1df7f55 29 0x5380a3605350a34052f052d052b0a24041f061619150132012c012b06]⟩,⟨2,0x711709e8df27b7544532,0x110010201111,[.raw 2 0x35f7f55 21 0x5360533052c0a2b0a23041f041602100f11013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7167.length) := [(0x29afdd33c48948d2f1592,2,39),(0x7f9096d1f35be0c59b8c,13,56),(0x643f8ee9f78eadad1d08,13,58),(0x20c6c329bac1965f0d2,13,59),(0x26b30b201e921143e0c04,14,18),(0x13240e73fd0bc10b17348,14,19),(0x4119fb521d57f0107b48,14,22),(0xee93c02e3804c188e2c0,14,29),(0x353a9ab6baca15b1d510,14,39),(0x79785161afeeb450b8554,14,44),(0x3d90975f1a3a4b1580a6,14,54),(0x2858dfbf3a21042814a8a,15,43),(0x4a79d2718db1367da9a10,15,59),(0xed9451836e7ee81e3160,16,31),(0x171f67ea8b70ea9978182,16,43),(0x5454d220d24007bb079f6,16,52),(0x73a5644a8bb6669303238,17,43),(0x3e57f357fe27b67d09a34,18,31),(0x13a93e6563c1f26fa5a7c,18,43),(0x1710e072549241d722cf2,18,47),(0x1b92ec8f1a36793c81d82,18,51),(0x38f1d7c42a00d771990c2,19,43),(0xde6f6bedf47368cfb2dc,22,36),(0x4bc3c2745b3997325ef48,22,47),(0x40cef0f2c9d004448e6ae,22,52),(0x4768b6458bfb15460ff4e,22,54),(0x19ca3a9717fe29fd324e0,23,43),(0x1580cc003b4997a1a468,23,51),(0x47aa824e80d96adb3c09c,23,59),(0x7266e17a766c8888cd874,24,35),(0x189b46c8b6ac9b387d3e4,24,52),(0x1b67811128a2d22efcc2,24,54),(0x52ab40f4aa2bd6f9e5ebe,24,56),(0x6f37b5f6fa39b467d96e,25,46),(0x2b783e6790a513ab33408,25,50),(0x2be33e36e2c64cb731ca,25,51),(0x35f9fc059c29cff21fe,25,53),(0x1fe4f5f8a70f4ce644d86,25,56),(0x7a662a78924e0245872d4,25,58),(0x4868dce2a4abf8d1ae4bc,26,53),(0x920509f7bc38777a5b656,26,54),(0x3a4d10448b20bd5c193ec,26,59),(0x7619dd718ce8e3813c0,27,39),(0x14d2972a3c273608e3cfc,27,56),(0x745cc2e43c8ccffa272c,28,49),(0xd18322dfbe4860aadb6a,29,50),(0x84cccd2bd443e1992bd8,29,56),(0x26e114f346be6a0622f80,30,58),(0xf25f3262c727dbf7e64,31,39),(0x64ef0deaff55b88b24898,32,36),(0x48e12d162cb7eda4e1030,32,50),(0x2c9e76efa8afd2b178e98,32,58),(0x25411b2084e06c1803cc4,33,36),(0x2fd73e30df56efc34128,33,50),(0x15fec145a5fa6aec420e6,33,54),(0x6ee1f76f18ae23148c22,33,56),(0x11efc86cd7e21b79d845c,36,39),(0x50d0a68dc139c03de7e7,38,58),(0xc89c51a73f9b280a5d28,39,46),(0xb451e81ed6e8012337cd,39,47),(0xcd3010adbff255d190a7,39,50),(0xd76d634dc2408c14ecb,40,51),(0x3e3d5dc6ee406b63e789,40,59),(0x999911a8a27716b7e59,41,59),(0x4748bff52e2918c69adf,42,43),(0x34e0c8de852777817fd2,42,52),(0x80003a21d4c96be7c760,49,58),(0xac652f943f571a0c345d9,50,50),(0xefeec2485bb37d076d65,50,55),(0x531a044bee573c4920a93,51,56),(0xb718d4c9c0edb3088a515,53,53),(0x1df02800aced03191bdb17,54,57)]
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
theorem conclusion : AffineWireTree.Solves t7167 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7167

namespace W113Vega13.C00.N7168
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7168.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,38689,0x1121001010011,[.raw 2 0x177ddf5 8 0x137020c04012f02]⟩,⟨2,37114,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,3062,0x100100211100,[.raw 2 0x37dfd5f 28 0x12b021938323632324b31322f4b2c012a0427322432193c1601c817]⟩,⟨2,58045,0x1101001210011,[.raw 2 0x177ddf5 31 0xf3a233819374b36283519330a2c3c2b0327041a0a191213040e781b012f02]⟩,⟨2,0x31f2f,0x120101010001,[.raw 2 0x37dddfd 8 0x131020134020904]⟩,⟨2,37846,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,41256,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013b02]⟩,⟨2,49160,0x101101210000,[.raw 2 0x375ddff 27 0x132012c012b06053b053805360f340a2d052b0a24041f06161913]⟩,⟨2,82151,0x1001101210000,[.raw 2 0x1f5ddff 21 0x1320205360533052c0a2b0a23041f041602100f11]⟩,⟨2,0x20b2a,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d02013b020304]⟩,⟨2,203,0x101101210001,[.raw 2 0x375ddfd 25 0x53b193a1e330532052c052b012a0a200a1302123c15013402]⟩,⟨2,76378,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020137020c04]⟩,⟨2,15124,0x10110201100,[.raw 2 0x3dd7f5f 31 0x12f020f3a233819374b36283519330a2c3c2b0327041a0a191213040e781b]⟩,⟨2,48683,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013702]⟩,⟨2,21628,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1b1aa,0x100100121100,[.raw 2 0x37df75f 25 0x12b0205380a370a3605310f2f142e02180414020e020d1915]⟩,⟨2,21020,0x1010010201111,[.raw 2 0x1df7f55 27 0x53b053805360f340a2d052b0a24041f061619130132012c012b06]⟩,⟨2,20102,0x110010201111,[.raw 2 0x35f7f55 21 0x5360533052c0a2b0a23041f041602100f11013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7168.length) := [(3245,0,0),(6278,0,1),(6253,0,2),(6172,0,3),(6480,0,4),(6417,0,5),(6084,0,6),(6577,0,7),(6359,0,8),(6456,0,9),(6243,0,10),(6208,0,11),(6082,0,12),(3209,1,1),(6593,1,2),(7044,1,3),(6018,1,4),(6351,1,5),(6834,1,6),(5989,1,7),(6213,1,8),(6186,1,9),(6829,1,10),(6696,1,11),(6596,1,12),(34374,1,14),(3228,2,2),(6335,2,3),(6455,2,4),(6222,2,5),(6693,2,6),(5998,2,7),(6513,2,8),(6106,2,9),(6386,2,10),(6473,2,11),(6833,2,12),(2686,3,3),(7230,3,4),(5782,3,5),(6813,3,6),(5619,3,7),(7076,3,8),(5585,3,9),(5899,3,10),(6214,3,11),(7568,3,12),(15489,3,39),(0x2ca79,3,53),(0x94f5e,3,57),(2741,4,4),(6758,4,5),(6299,4,6),(6769,4,7),(5802,4,8),(6817,4,9),(6997,4,10),(6648,4,11),(5594,4,12),(3183,5,5),(6008,5,6),(6608,5,7),(6562,5,8),(6464,5,9),(5908,5,10),(6071,5,11),(6307,5,12),(3649,6,6),(5375,6,7),(6534,6,8),(5606,6,9),(6829,6,10),(6808,6,11),(7344,6,12),(3669,7,7),(6417,7,8),(7030,7,9),(5648,7,10),(5787,7,11),(5607,7,12),(3016,8,8),(6565,8,9),(6848,8,10),(6643,8,11),(6150,8,12),(3374,9,9),(5669,9,10),(5904,9,11),(5935,9,12),(3085,10,10),(6329,10,11),(7289,10,12),(0x5c68c,10,56),(3228,11,11),(7084,11,12),(3456,12,12),(0x2a68e,12,52),(0x21839,13,58),(0x403b3,14,34),(0x25114,14,44),(33187,14,53),(0x3a122,14,54),(0x31f0e,14,58),(18697,14,59),(7730,15,43),(14433,15,56),(0x53b32,17,58),(0x4e744,18,43),(0x89149,18,46),(0x7aca7,18,52),(77377,19,43),(62752,20,56),(78667,23,43),(0x8a21a,24,35),(0x6adb1,24,36),(10658,24,39),(0x18dc6,24,43),(0x63c0c,24,56),(0x648e5,24,59),(0x318d8,25,58),(74612,27,56),(0x21cbc,29,56),(0x22c76,33,58),(0x6a62e,34,46),(0x1ad66f,34,52),(0x14e7c9,36,43),(0x6c4a5,36,46),(65677,36,51),(0x1fcc49,36,55),(48383,36,56),(8793,38,58),(45887,39,46),(33239,39,47),(15197,39,51),(4996,39,55),(5465,40,56),(10150,42,43),(0x9260d,43,43),(0x3d78a,43,45),(0x13bc86,43,49),(0x2d26f,43,50),(0x689e6,45,51),(22031,45,56),(0x55410,46,51),(0xd3a65,46,54),(0x285e4,46,58),(0x48de5,46,59),(16834,49,50),(77742,49,56),(0x71a66,50,50),(35508,51,51),(0x5d460,51,54),(0xfa2d9,51,56),(0xb2a67,52,53),(0x5e730,52,57),(0x2be5f,54,54),(0x3f506,54,55),(0x65e5b,54,58),(0xf3bfe,55,58),(0x6977c,55,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(97741,![3,0,0,2,1,-2,-4,0,-1,-1,1,1,3]),(82296,![0,2,4,-1,-1,0,0,-1,-2,4,-4,3,1]),(407,![2,-13,7,40,-32,13,3,8,-21,14,25,13,-21]),(680,![10,-18,-13,-21,7,13,-39,40,-4,29,-22,-20,-37])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t7168 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7168

namespace W113Vega13.C00.N7172
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7172
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7172.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x184f7a8e6f8d0ed06436,0x1001200111000,[.raw 2 0x1f7f57f 26 0x13d02373a3731372e372b032a0821341f1e1b0819080f01cd15]⟩,⟨2,0x116f7406e99b0a70c260,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b02013a0139012c06]⟩,⟨2,0xcf7dd9c7430b8a299e2,0x1000120111100,[.raw 2 0x1fdf55f 14 0x13a0139012f012e012b0a012c02]⟩,⟨2,0x1577d453b1b641ac01bc,0x1002100111000,[.raw 2 0x1fdf57f 8 0x13d02012c020204]⟩,⟨2,0x1c737d53e1c26a2941bc,0x1001100211000,[.raw 2 0x1f5fd7f 34 0x13d02413a5a36019b33412b082a02de231a212420581f241e0a1a1a192c0e02f71b]⟩,⟨2,0x4584593c296b53ab968,0x1101001210011,[.raw 2 0x177ddf5 32 0x193d323819374b362335322c642b02271e23061a14192013100e01b41b012f02]⟩,⟨2,0x7dbda5fc8f2db87b0f4,0x120101010001,[.raw 2 0x37dddfd 10 0x13102013c0134012c06]⟩,⟨2,0x3dd5a56cacbf1a715d8,0x110101010002,[.raw 2 0x35dddff 8 0x131020135020304]⟩,⟨2,0x91bae8a46e17f21a0c,0x112011000111,[.raw 2 0x35f5fd5 8 0x12c020204013d02]⟩,⟨2,0xe58c9da31db14ff268a,0x110211000111,[.raw 2 0x35f5fd5 26 0x373a3731372e372b032a0821341f1e1b0819080f01cd15013d02]⟩,⟨2,0x9be91bc603eb0f1993c,0x20110101100,[.raw 2 0x3fd775f 21 0x12f02053d05370a36021d02160211020e020d1411]⟩,⟨2,0x281bb75a03a0fbef0de,0x1001010100112,[.raw 2 0x1f777d7 8 0x135020131020304]⟩,⟨2,0x1b14618afb0587d708e,0x110011020111,[.raw 2 0x35f5fd5 23 0x53a0533052e052b02210220021f020e020d0a13013d02]⟩,⟨2,0xb0d046a8caef1b8c82,0x110101021101,[.raw 2 0x35ddf5d 29 0x5380a31052f052b04210218040e0a030f11013d013a012e012c012b0a]⟩,⟨2,0x12d9f7f76208e61017b0,0x1001010120010,[.raw 2 0x1f777f7 29 0x13d013a012e012c012b0a05380a31052f052b04210218040e0a030f11]⟩,⟨2,0x735059c6f7efb87f3b2,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x12e02012f020b04]⟩,⟨2,0xcbc58f20e7bc6df8798,0x1010210001,[.raw 2 0x3f77dfd 28 0x13302193b4b3a4b383236322b022a0827322432210a120a1001af17]⟩,⟨2,0x72c21136da0378617ec,0x1010010201111,[.raw 2 0x1df7f55 27 0x53b0a3a053805360534052d052b061f041614130132012c012b06]⟩,⟨2,0x296f15510d0a87c9dd6,0x111001020011,[.raw 2 0x357dff5 14 0x13702013a0139012f012e012b0a]⟩,⟨2,0xc628901f8237c95bc08,0x1001010200111,[.raw 2 0x1f77fd5 14 0x1350201360130012f012c012b0a]⟩,⟨2,0x4ad9c242c157a462ac0,0x1011010200011,[.raw 2 0x1d77ff5 12 0x13b013a012c06012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7172.length) := [(0x6e7e53f1e9ede41bc8,2,39),(0xc199312f85214054d9c,3,40),(0xe86ea892db60e0bb08,3,41),(0xcf81753b21fbf319cc2,3,42),(0x1b0b541a6d769dc05ac4,14,14),(0x912a386b0533a18280,14,22),(0x106f03bb02d5c00fa4d4,14,35),(0x52a5f3550f449da8a60,14,39),(0x27c9da0f9db8bb3422ee,14,44),(0x3140e65785b8c9c3c3f2,14,54),(0x2626aecbe07f6c2cd24a,14,55),(0x2c48791bd16516dc734,16,26),(0x129dcb84bce003f5dea8,16,33),(0x17aa0e0b161e55284a6a,16,43),(0x473fc0358b5b9434556,16,52),(0x2545a4e3dd1f431b08a4,17,43),(0x1c87963e630249e3e97e,17,56),(0x1eccc7386dac0cd6a676,19,46),(0x19d30d61a5f6fe0d1442,22,45),(0x2e9d04f03b943245c2c6,22,54),(0x1074030095148b38ee26,22,58),(0x2d8a68b362677ba823c,23,47),(0x48bba7a6cfb4455b75f4,24,35),(0xbc3530b9eab59a57136,24,51),(0xcb81e6a31c4616a11b2,24,52),(0x1066f015f3abcbf511e8,25,26),(0x68bc498361a74ddcdf0,25,31),(0xc5f0e03175c947f7810,25,46),(0x1d97040db85ec379b058,26,43),(0x49007a0851065797c604,26,52),(0x2624696bfb7762ec00f0,26,54),(0x3459b08f0e9db2c57bb0,27,51),(0x38cdac9267536c08c106,27,58),(0xfb2f075c720ca2320,29,39),(0x2a97248bdfabafd0e6f0,29,50),(0x1f76e64914f4c2ffe790,30,31),(0x126e85b95772b60a47a,31,41),(0xef4c7ee142c5488cad6,31,47),(0x54e8fffd63c49b14f6a,31,58),(0x3de1849c251be402d6,32,42),(0x45ee5e9c1a45cee2bf46,32,49),(0x21307582f75471ed403e,32,50),(0xccbc5f4fa9c69cb76ac,33,36),(0x3554069169fe463f8c,33,39),(0xd2ade728c8199509d2,33,42),(0xdbaf169d4329c48f5c8,33,54),(0x28a362073cf71176424,35,38),(0x6ec09565bf61b26eabb,38,43),(0x26f00976800c6bc4381,38,51),(0x2be79e185dce61e83c6,38,54),(0x4bfc7fa3f39d660322e,38,56),(0x1671b4f5ad453e24ad2,38,58),(0x926265c61ecaac9e410,38,61),(0x2f4b3439d0459a48e6,39,39),(0x69e30fc0cbacef18936,39,43),(0xa6637c98319b6e612f1,39,50),(0xc9532eb85d587a9d01f,39,58),(0x332973d6fe2671da524,40,51),(0x60532670a2843d1465f,40,52),(0x4faa434358da91ee922,40,54),(0xf838ff3816801cfb5b,40,56),(0x2451a46bbe8428a73a,40,61),(0x2f6b94a23316d088536,41,43),(0x397faa8d8e858db14df,41,46),(0xfaacd22dc435495d3a,41,51),(0x79e89e2dd1d4e936a3d,42,43),(0x1c2fec23cda98e8f857,42,47),(0xe5137e6dd01339b7645,42,51),(0x2b0394bb02e44adc0e1,42,52),(0x2227d9784c453f7f924,42,55),(0x4420ff32e43984056601,47,47)]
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
theorem conclusion : AffineWireTree.Solves t7172 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7172

namespace W113Vega13.C00.N7173
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7173
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7173.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xa1bd0aab197a1c27499ac,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13202013d020304]⟩,⟨2,0xae12be2b189e58a2e4d0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013d02]⟩,⟨2,0x6b9d1f09985ed0c6c2614,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13c02013d02]⟩,⟨2,0xbbf2ec6b154fb7e9ee88,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b02013a0139012c06]⟩,⟨2,0x91c99a5ade3d79419ab54,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13c02012c02]⟩,⟨2,0xdbf12cd5b2859d42e9d0,0x120101011001,[.raw 2 0x37ddd7d 12 0x131020304013c013a012c06]⟩,⟨2,0x492b6f3dd71175906a364,0x110101010002,[.raw 2 0x35dddff 8 0x131020135020304]⟩,⟨2,0xe4246e92c180b6047fe44,0x120101010001,[.raw 2 0x37dddfd 10 0x13102013c0134012c06]⟩,⟨2,0x647663ccd0a9928f408a0,0x1001010120110,[.raw 2 0x1f777d7 16 0x13c013a012e012c012b0a0131020304]⟩,⟨2,0x24f8a13033aebfcd03230,0x1020110101100,[.raw 2 0x1fd775f 10 0x13a0139012f06013702]⟩,⟨2,0x1ad1baea1e147d4799458,0x10110201100,[.raw 2 0x3dd7f5f 32 0x12f02323819374b36283519330f2e192c4b2b0327041a04191813040e01871b]⟩,⟨2,0xab5ad4871678bd4109a54,0x20110101100,[.raw 2 0x3fd775f 10 0x12f02013a0139013706]⟩,⟨2,0x1dd36d385a9042ef9d7c8,0x121001010011,[.raw 2 0x377ddf5 10 0x13702013a0139012f06]⟩,⟨2,0x195e16ba0c45e097ce40,0x101101211001,[.raw 2 0x375dd7d 27 0x19382333192b01270e1f041e0e1d041c041a121204115017013a02]⟩,⟨2,0xa77508837edfa07b0082c,0x110012000111,[.raw 2 0x35f7fd5 6 0x13d02013002]⟩,⟨2,0x3f8b13cf6757ab727755c,0x1101001210011,[.raw 2 0x177ddf5 32 0x323819374b36283519330f2e192c4b2b0327041a04191813040e01871b012f02]⟩,⟨2,0x1342ea0639d43028da408,0x1001001211001,[.raw 2 0x1f7dd7d 30 0x13802323d01963a7d3301962b0129042764240a1e321d281b3c1002ac17]⟩,⟨2,0x2386b7edde27c11cabe40,0x1010010200111,[.raw 2 0x1df7fd5 29 0x53b1e3a053805360f350f31052d052b061f041623150130012c012b06]⟩,⟨2,0xd707825ff35a264cce34,0x1010010201111,[.raw 2 0x1df7f55 27 0x53b0a3a053805360534052d052b061f041614130132012c012b06]⟩,⟨2,0x9c33b72162f4be6ba1b8,0x110010201111,[.raw 2 0x35f7f55 21 0x5360533052c0a2b0a23041f041602100f11013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7173.length) := [(0x347f519c4d7e830747a20,2,39),(0x41e8eed8818bdc60a5078,14,14),(0x1cb79507afb18c36a81c88,14,35),(0xc60fc966e8d5dd9122bf8,14,46),(0x19ddf31d124ea37ec0d98,14,53),(0x42682358a25baa5d4267c,15,43),(0x2c24d94d76570f4bad058,16,46),(0x287f48f5ad997b5d12d44,16,56),(0x15b99bb2754b351482bc6c,16,58),(0xb6b990ccd055f9a0a0d78,17,43),(0x3140d81b3bef162539064,18,58),(0x1dab507eead37eaa600d7c,19,43),(0x9dfc880be48ac60fbb1c0,21,51),(0x131d00bb7d6b3be5f7e2d4,22,58),(0x1783d00eccb363d5bb8504,23,43),(0x254fdfc3a511637a940dfc,24,43),(0xdd01240ea8706c75a164c,24,52),(0x93f742d2f316d320f5f5c,24,54),(0xc08039f614158aa6e029c,24,56),(0x144e2b6f75be5a97e6d5d4,25,46),(0xafc4170c0ff1eb5b212c,25,51),(0x140a6aaa5b79eb197924a0,26,43),(0x16617ff1dbd1023308234a,26,46),(0x855676c9a8c68651a8864,26,54),(0x2420fcdfa36a10ef469d8,29,29),(0x32d533c2e41beae8a3a008,29,36),(0x102c97907513a9e8629a8,29,39),(0xfb7ffef2099ccfca266bc,29,44),(0x3a63cbfee3cc5313d2e54,29,48),(0xde9593a558bff8fefd8,29,49),(0xc099bc7cf3913a079702c,29,50),(0x3339b3d97141198bbd618,29,51),(0xf7ba3f1d70f0aedb68b28,31,43),(0x116fee3272da1b56d5e3f4,31,46),(0x17d8190a86a1f63006310c,31,52),(0x430ee31823290ebe00d9b0,32,36),(0x36324d3fd32d0cce4d168,32,44),(0x498a1e53984d61921e4dc,32,51),(0x48d98ec86c78ff0af0bc8,33,36),(0xfe6627b2b0d18cec05038,33,43),(0x37b3dcf2a479143d51000c,36,48),(0x646eebb82800046191ea,38,43),(0x16d614deb7cdb94b091a,39,39),(0x3125089efa5ebd1a7fd6,39,43),(0xd39e80492540dbf8ff7a,39,47),(0x6cd46e746b6c417a6dda,39,50),(0x222f80576d951cf4101c0,39,53),(0x3d72abe7deebb0c3b0030,39,56),(0x1724942c9a208b001d2bc,39,60),(0x1bddced9af984f8c694d2,40,51),(0x23208a2234cf22c91dbb2,40,56),(0xfabf8b61b9aaa355e02,40,58),(0x1220111635307660ba4b4,41,51),(0x37d097f11659be1fcddb8,42,43),(0x1d6e8fc99052bc16fe42b,42,46),(0x4f608e5692c5f4045588,42,51),(0x35b38161297cadd1ac0f8,42,52),(0x3aeb74c01b870193ce8,42,56),(0x5a578f62893a553ac6f0,42,58),(0x8fcac1a2c00271b7d7992,44,61),(0x16efc7df7ccbf87b07250,45,56),(0x8653a1bf53a2ba4805517,46,53),(0x171cd8097a36d0038d2298,47,47),(0x218c48a8fc2693128b37a8,50,50),(0x37d5c8cab33cd6f1c44cfe,52,57),(0x14fea605c3e9a7bc98d6ec,52,59),(0xadbc0e037e996ade47ea0,53,53),(0xaa7b1b73721f0611bde04,53,58),(0x57a5eb532eb7b3a33e0ed0,54,57),(0x54250996f99dcd29a8533e,55,57),(0x493e330eb5ca3592253288,56,59),(0x27251e16fada634bc4fe0a,61,61)]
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
theorem conclusion : AffineWireTree.Solves t7173 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7173

namespace W113Vega13.C00.N7174
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7174
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7174.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xec875f44c07c2cb5a851330,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013c02]⟩,⟨2,0x1076aeb0bfd2a8b2b9fd967e,0x120101010001,[.raw 2 0x37dddfd 8 0x131020134020904]⟩,⟨2,0x19a6ebf50afb8eebb1338e6,0x120101011001,[.raw 2 0x37ddd7d 10 0x131020304013a020904]⟩,⟨2,0xe67be85372db412c02dbf2c,0x110101020001,[.raw 2 0x35ddffd 12 0x131020134012e012b020908]⟩,⟨2,0xb925528f2858f31f2048f20,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x304f441d1a98ab08950d458,0x100100211100,[.raw 2 0x37dfd5f 19 0x12b021e3c19380532012902160a150a14370f]⟩,⟨2,0x19fc2824a588ffbb98851616,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13202013c0203020206]⟩,⟨2,0x87779ae351311a4bb2dba52,0x110101011002,[.raw 2 0x35ddd7f 8 0x131020304013502]⟩,⟨2,0x6cc85e20caad24a928b0dac,0x110101010002,[.raw 2 0x35dddff 8 0x131020135020304]⟩,⟨2,0x71d79b51f8531f2e6ee4faa,0x121001010011,[.raw 2 0x377ddf5 8 0x13702012f020c04]⟩,⟨2,0x1dc66ee4eaf7499a1b3dc12e,0x110021000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0xfc571404bc4a2acd3347c18,0x110012000111,[.raw 2 0x35f7fd5 8 0x13c020204013002]⟩,⟨2,0xc15b4fccebc1084485700fe,0x1001010101112,[.raw 2 0x1f77757 8 0x135020304013102]⟩,⟨2,0x3e976a875053482f1a6076e,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020137020c04]⟩,⟨2,0x11b11f5f569ada3416344aac,0x111001020011,[.raw 2 0x357dff5 21 0x13702053c053a05380536052b0a24021f08180f11]⟩,⟨2,0x5e3eb1f67d553f970879d6e,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013702]⟩,⟨2,0xe3160c0043535572ae73b0,0x1001010120110,[.raw 2 0x1f777d7 14 0x13a012e012b0209080131020304]⟩,⟨2,0x4964b78a680fbffd9c4b192,0x1001010121110,[.raw 2 0x1f77757 12 0x134012e012b020908013102]⟩,⟨2,0xde40087dd7ff2bc32714644,0x1001010200111,[.raw 2 0x1f77fd5 30 0x135027d3c32377d343231019630192f01962b042801271e201e1d01fa17]⟩,⟨2,0x53bc7fb59d8282ee6abcc78,0x1010010201110,[.raw 2 0x1df7f57 27 0x13402193c19382d331932322b012a08200a1d121b081312127317]⟩,⟨2,0x2585333a4a718dfe285c4b2,0x110121001001,[.raw 2 0x35ddf7d 16 0x13c0139012f06013a012e012b020908]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7174.length) := [(0x8183412536a142121a49406,2,39),(0x898425e1f3c19deeb76342,3,40),(0x58ef18f90cca0d23ff979bc,14,14),(0x48356a2111941cd17af228,14,33),(0x153bc831815da8a924607ea,14,39),(0x1754074cff2d9f43d708338c,14,52),(0x7b86efe8e4ba7db1684010c,14,55),(0x14b37c850ee3a60dd52ad02e,14,56),(0x3bdfc3bafffe345a08e7cd84,14,60),(0x1bb743924e35f8a33302dd4c,15,43),(0xa1328451a68ed2b44115ad4,16,33),(0x2549056fa7665820d2a6dfd8,17,43),(0x1e660a5fc6df1146774f1e52,18,58),(0xdcd5716c47c3b30fe6e01d8,19,43),(0x3490db4abc413330ea292c,20,20),(0xedd0f31d59a5f2df788301c,20,47),(0x1957f3465281f47ddbafc12,22,39),(0x1a5305e7f23537ca7fd7830,22,52),(0xdad53a2c83268ecbf3f37dc,23,29),(0x280517e5cbc352b494b6f99a,23,43),(0xb2f947ca82ea691c924f8a,23,51),(0x9577ad01b845d139250bd58,24,24),(0x4a2f114109fcfad7dfff544,24,25),(0x32b6e49393ae1e0c46827760,24,36),(0x16544619491cf426161c2fea,24,43),(0x3b3b45cc5ac7ba1dbfee70e,24,47),(0x824d645424497f7348e6f24,25,43),(0x72275b7b713663ddaa0ace,25,57),(0xf7765576240cc32e9e4d7ec,25,59),(0x419bb1eff42c56adade303a4,26,46),(0x48ccc617026dd90b81e21bfc,26,53),(0x233716a8578fd3d2639513d4,27,46),(0x63cb87b696b0026a63e55716,27,60),(0x812651e9a3e395fdc5c04ea,28,60),(0x16e313c37c0f5d27773bcd6c,29,29),(0x1673ae680a6b799300e6886,29,39),(0x1a3658cce9d97f946064b75e,29,50),(0x494ad8c36d2100ad0d7322,29,51),(0x11c62aa1d8fdfec659f706cc,31,33),(0x9eb68302bfc41a99f7e9236,32,57),(0x12af739c3bac4bb3e65d350,33,39),(0x614a12cbb662699b94bab6,33,42),(0x2c4546eadd5ad6c6324fb1fe,33,43),(0x1075535952238b44c40bf1bc,33,46),(0x2554f3074c3386016f093f04,33,60),(0xc87cc910ac4b99acf58fd1a,36,38),(0x5321ea3d27070b274e05f,38,43),(0x4b0c0e2a29db1be19bc43c4,38,59),(0x8c70fe3f034279642185a96,38,60),(0x17be93f71dd928009b1b37,39,39),(0xf203e848c85390f124e805,39,47),(0x34f1e8f9304756df109ef31,39,50),(0xdddad86fbb0aad36c68234,39,53),(0x18218fb600316db278ce871,39,56),(0x7287955a9c8fcdb2a3f6b91,40,56),(0x2fe1b30dc89c6df0c7bfb64,40,59),(0x1f84b17561c49dcfc482c03,40,60),(0x1b90ec577033af2187637d1,41,59),(0x6e1a1b5acc887a7710dcf2d,42,43),(0x2010169ee80a96cdb8a44bc,42,50),(0x244dfa47dcab44a84df6600,42,52),(0x30b5e4581261db4cf71ed7d,42,55),(0x25ae22e9bbc9a793528146e,42,56),(0x95a676a840b8505ee038b1f,42,58),(0x4c1aeb0c3e8f0d761cf646a1,47,47),(0x58dc97b49c5422b42c18bae9,50,50),(0x26dbaf93673e3088b50e66b4,52,57),(0x12cef5bcebfab151eb6aaff4,54,54),(0x58b0b1a788b486931458980a,54,57),(0x4befa324673693ec8ab2b62c,55,57),(0x1c5d00203af73c4b51061441,57,58)]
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
theorem conclusion : AffineWireTree.Solves t7174 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7174

namespace W113Vega13.C00.N7175
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7175
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7175.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x49186072d3a1242d34f8,0x121101011001,[.raw 2 0x375dd7d 10 0x1390137012f06013a02]⟩,⟨2,0x2f39af4754795a5611cb4,0x101101210001,[.raw 2 0x375ddfd 30 0x193b193841331932322b022a06200a1f141d061b06131a12018219013402]⟩,⟨2,0x8893b532c41a09770cf4,0x121101010001,[.raw 2 0x375ddfd 8 0x131020904013402]⟩,⟨2,0x6c69ecbb72daf394c8b0,0x100101211001,[.raw 2 0x37ddd7d 14 0x138012c012b022408013a020904]⟩,⟨2,0x16bd1b0be0f14838816f8,0x1000110121100,[.raw 2 0x1fd775f 23 0x53b053805360534052d052b1424021f08181413013702]⟩,⟨2,0x8b57e88ac336a1d8375bc,0x120101010001,[.raw 2 0x37dddfd 8 0x131020134020904]⟩,⟨2,0x106f52e373053ee572a7c,0x110101020001,[.raw 2 0x35ddffd 12 0x131020134012e012b020908]⟩,⟨2,0x2c0da8c3d6ebed704245c,0x110101010002,[.raw 2 0x35dddff 8 0x131020135020304]⟩,⟨2,0x28972b883e0bf800f46a4,0x1001102110000,[.raw 2 0x1f5f5ff 23 0x132020a3b053805360533052b061f0216020e14031413]⟩,⟨2,0x3fe9feefe9bee4be46820,0x1001102111000,[.raw 2 0x1f5f57f 25 0x13002143b053805360a3505330a31052b061f0216020e1e15]⟩,⟨2,0x229731c512857556f42f4,0x1021010100110,[.raw 2 0x1f777d7 10 0x13a0209040131020304]⟩,⟨2,0x2ea40a8deb3adbf74af7e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x97614b9007ac81bd286,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b02053a0538053219310a2c01270a240a190c162313]⟩,⟨2,0x1a70c9ad14bf40e496140,0x1001010120110,[.raw 2 0x1f777d7 14 0x13a012e012b0209080131020304]⟩,⟨2,0x1401a180f9b4d958276b0,0x1001010121110,[.raw 2 0x1f77757 12 0x134012e012b020908013102]⟩,⟨2,0x20a02c9fffb139d5a88c0,0x121001010011,[.raw 2 0x377ddf5 8 0x13702012f020c04]⟩,⟨2,0x6e700af2431972aaccf4c,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020137020c04]⟩,⟨2,0x45b22d7d5359e241d7564,0x110012000111,[.raw 2 0x35f7fd5 25 0x143b053805360a3505330a31052b061f0216020e1e15013002]⟩,⟨2,0x6c10ed0025f89a61c628,0x1000120111100,[.raw 2 0x1fdf55f 23 0x53b053805360534052d052b1424021f08181413012c02]⟩,⟨2,0x3cc404b1c29f0cb4ce5e8,0x1001020110001,[.raw 2 0x1f7f5fd 19 0x12d020a3b0530041f021d021802100a030f0f]⟩,⟨2,0x299b774de74443a0762d4,0x1001020111001,[.raw 2 0x1f7f57d 30 0x12d02030408813b0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x3ec3f428e8a333aea1990,0x1001010120001,[.raw 2 0x1f777fd 23 0x12d020a3b05360530052b0421021d021802140a030f13]⟩,⟨2,0x1ef8484a86cd624cb6538,0x110101021110,[.raw 2 0x35ddf57 23 0xa3b05360530052b0421021d021802140a030f13012d02]⟩,⟨2,0x533811b3f7cebf61cbc4,0x111021000011,[.raw 2 0x357dff5 23 0x12c02053b053805360534052d052b1424021f08181413]⟩,⟨2,0x1d159e9314ce8caaa5eb4,0x1010010201110,[.raw 2 0x1df7f57 30 0x13402193b193841331932322b022a06200a1f141d061b06131a12018219]⟩,⟨2,0x74419282a25f640e16dc,0x110010201111,[.raw 2 0x35f7f55 21 0x5360533052c0a2b0a23041f041602100f11013202]⟩,⟨2,0x2d3800f74e96170414fc,0x110121000110,[.raw 2 0x35ddfd7 30 0x8813b0b2a03290b2707b6241e216e1f01be1d01dc180a9413012d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7175.length) := [(0x19ca3260a1f20476fe24c,3,42),(0xa7f5082acfa7aa48a3d24,13,53),(0x1cba894eacba9b26c90338,13,57),(0x25bbf4fced8cc19149b60,14,14),(0xd123dfeae70d0e832990,14,22),(0xba43f8783ae0a648b993c,14,44),(0x66918be4831d10dce8a44,14,55),(0x234be573b7b1d528c4e8,14,57),(0x667402a7a4771070bf3e4,16,43),(0x21ce25729401f6b583f44,16,52),(0xc985c92bd33d280025f8,17,19),(0xf795495b1522d88d9b756,17,43),(0x67b51fe973e2e8e6a4c80,18,24),(0xdcc4be2172bd272d108,19,33),(0xe34ac2046990f8b059180,19,50),(0x5347ed16e6982f877ffc,20,39),(0xb57dc15b3adff6e0ca020,20,58),(0x11a43b1ebfcedd741aacc,22,39),(0x62186b219897a27a0a8d0,22,57),(0x530697981bba3c871a13a,23,43),(0x605474172ffba1c62fb24,23,51),(0x125e23f50d387ea86a658,24,31),(0x1f4d21c3aa990cb0c9e8a0,24,35),(0x15315480ea133052b07624,24,53),(0x706e053e9b360692e077c,24,54),(0x76ec873d5d0d85d1b29f0,24,56),(0x3b34461d2fec82fcf4c54,24,58),(0x1f4b4800c65de9c85d654,25,51),(0xe98907fcf4c7021c7330,26,43),(0x1027db7a2a5592b348a898,26,53),(0x56dc46c0cdfd69de33e70,26,54),(0x95c417fb577d039a99b30,26,57),(0x1509104c6cc92606816f14,26,59),(0xf47179b772a88b42f5aac,27,59),(0x110c5e7f2c73c23dc4118,29,29),(0x39346c75c301fca1a62e0,29,33),(0x21036c72b43228e2ea14c,29,49),(0x911ddd31fe0e76c30f078,29,50),(0x51c8d66c74cef574a8a9c,29,56),(0x6c3251086d9cb7a4e7ece,30,43),(0x34f0a9e78e9838017c5e4,31,59),(0xadfc0ec7e8b8f911db8f8,32,57),(0x96a293f2aff8a609278ae,33,43),(0x4c5722d58b5c927096e98,33,57),(0x42f74d7e5ac2448e58a70,36,38),(0x52716690f99e522cf718,38,43),(0x12e2f52c6c3367b1bee04,38,51),(0x53eccb7f50e5e20d42f2,38,56),(0x4317a6b1e2435ffd088,39,39),(0x20054abb3f2085f9a956,39,43),(0x10b7d173a401fc47714d4,39,47),(0x1237d3f2f099f9675d146,39,48),(0x21dd92542d62f1d0bd910,39,50),(0x15e05accc68f6b8ca828,40,51),(0x152d4ea4c3926176a372e,40,56),(0x83e287dfacfa60d653be,40,59),(0xe00f6732a897a3482787,41,43),(0x246eeaa9abd79c433158,41,56),(0x5a64e57a75e999a84cc0,41,59),(0x11b6eb47645465b1db8e7,42,43),(0x2e542ae7703a8f61d7746,42,59),(0x8bcb7cc4350dee27ff8ca,47,47),(0x31a5eeffc16260b8a16a0,50,50),(0x17c8ff28012d927cf3b066,51,51),(0xd917ec8ad071a3597d9ae,54,57)]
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
theorem conclusion : AffineWireTree.Solves t7175 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7175

namespace W113Vega13.C00.N7178
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7178.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xd63aa1db793f6884a,0x101101210000,[.raw 2 0x375ddff 29 0x132012c012b0605380a3605350a34052f052d052b0a24041f06161915]⟩,⟨2,0x1b2174589b6b23f32,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x41f94a72bc5fe663b5e,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13b02012c02]⟩,⟨2,0x622c8f8fe373c233f0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xbae93be7f790378488,0x110101021001,[.raw 2 0x35ddf7d 33 0x1310203041e3b053a23390a360a35282e0a2d232b0127021d0218020e060d321b]⟩,⟨2,0x1ae3064cccc5a1c21d6,0x120101010001,[.raw 2 0x37dddfd 8 0x131020134020904]⟩,⟨2,0x7d56984c6d5e10a53a,0x120101011001,[.raw 2 0x37ddd7d 12 0x1310203040139020c020906]⟩,⟨2,0xf823d36e0bd77954c8,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x13202013a022404]⟩,⟨2,0x1a06692404ed853605c,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020137020c04]⟩,⟨2,0xe07bbe633a0145aba,0x1101001210011,[.raw 2 0x177ddf5 32 0x323819374b36283519330f2e192c4b2b0327041a04191813040e01871b012f02]⟩,⟨2,0x253c55cbcba509f4cc4,0x110210001111,[.raw 2 0x35f7f55 8 0x13a022404013202]⟩,⟨2,0xb0cc8564a01995fa7a,0x112010001111,[.raw 2 0x35f7f55 6 0x13a02013202]⟩,⟨2,0x462ff47d37298388ce,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xeeddb201e4e1fec8e,0x112011000011,[.raw 2 0x35f5ff5 6 0x12c02013b02]⟩,⟨2,0x579c8fe1dac67de632,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1579387a95dd536b70,0x1001010120110,[.raw 2 0x1f777d7 33 0x1e3b053a23390a360a35282e0a2d232b0127021d0218020e060d321b0131020304]⟩,⟨2,0x6ef2d6960d7748ca3c,0x1001010101112,[.raw 2 0x1f77757 8 0x135020304013102]⟩,⟨2,0x10a314d7d568d8d5d58,0x101101210001,[.raw 2 0x375ddfd 33 0x4638733346322331462c01b42b062a02201e1f2e1d10192012101102ac1b013402]⟩,⟨2,0x3c302fd2d17df332c0,0x101101211001,[.raw 2 0x375dd7d 29 0x19382333192b01270e1f041e0e1d041c041a1212041150170139020c04]⟩,⟨2,0x540114d132af036422,0x1021010100110,[.raw 2 0x1f777d7 12 0x139020c0209060131020304]⟩,⟨2,0x64c40281cc569dd3b8,0x1010210001,[.raw 2 0x3f77dfd 31 0x133024b3b4b3901e13801c8367d2b062a132701fa245a211416281003a917]⟩,⟨2,0x4dd5267e1dd17dcac4,0x1001001211001,[.raw 2 0x1f7dd7d 28 0x138027d3919337d2b012a0329012732240a1d281b32100a0d01fa17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7178.length) := [(0x3baf14bdfbe30ee4f98,3,14),(0x151f68dc34ead737a0e4,3,15),(0x1127ee334e28fbbf9484,3,24),(0xbb1344cbabe284d28b0,3,33),(0xab31c03494d59d4a50,3,40),(0x16cb522001d0adbdc0,3,41),(0x91207b8c805405b13a,3,42),(0xaf1fb40be02d9e8f8c8,13,36),(0x19067ea6ed366eba94,14,39),(0x77d7eb870613467987a,14,53),(0x45e3e95d0b4d65b8406,14,56),(0x2f66e63064e6f87a314,15,36),(0x283ba1618f7746f48e0,16,43),(0x703c72e46e796be6e4,16,46),(0x1299f9093e0064ff18a,16,51),(0x15a550b945659fc48d8,16,58),(0x791821df53d65c2e568,18,43),(0x24a5ea619acb691f4e2,18,54),(0x25a0db79459268979d6,18,57),(0x1b18c0a437bfe7fd3fa,20,57),(0x5efa5252c6dd73a9662,22,51),(0x4e9083f92f17daf540,24,29),(0x31669a8274dacaa01d0,24,36),(0x3790398190d82dbb026,24,43),(0x3a01796491c800186,24,53),(0x53051673e5cf5ab3212,24,56),(0x29d7b44b96bce42a222,24,57),(0xcb3233a27cf320fd0c,25,51),(0x88363b7b3f10921246,25,58),(0xc0b68cbdf5fefc8bed0,26,36),(0x6aef9223936a49589ce,29,43),(0x4bd11e2b044c59c0318,29,46),(0x2f0c0535d0c1950a3c8,29,49),(0x1414f9e4479dd236056,29,51),(0x467b57041a1357d5146,31,43),(0x321077cf54d28c6b610,31,51),(0x57280139736aac686c,31,58),(0xe7835880ed780b53c54,33,36),(0x141ed6df168378ae72,33,39),(0x68c60f7f9b0747ff698,33,43),(0x91d0f7786cbfc7b60a,36,38),(0x46b404c00451173a5b16,36,57),(0x8c44874747891a9fd5,39,49),(0x1e6d1f1c8ba15a709b,39,53),(0x1373fe8c9baec5eead,39,56),(0xead0b72b57e8425450,39,57),(0x14ffa2f28ec141180b1,39,59),(0x23add09f349281098b,40,56),(0x1ab534fd1baa5502c0,40,57),(0x4ba2ed5fd95c807cf0,42,43),(0x10c2642acf5c30bd4d,42,57),(0x6954d8c2553a5cbefbf,43,45),(0x15655b933d269d0e0d2,43,49),(0xfcd3ae47c835d44ee55,43,53),(0x1aa0b4998448316763f1,44,44),(0x353508d6002edea7534,44,51),(0xd5c34e4d4bf098130a6,44,54),(0xfc8f2ddeb7aa5fa5820,45,54),(0x32ab77e66aab8025404,46,46),(0x601d28355f6a7220a69,46,58),(0x7b177dd26c27244d1ad,49,49),(0x11afcd0c713e5ad15b1,49,54),(0x807f8c93f813e84da89,50,50),(0xe5adf9a1b776f753313,51,51),(0x6937291b1c3690e7d75,52,53),(0xe3acd10b22a594b2ef2,52,58),(0x68c5be80a15dce373d,53,58),(0x72bc2350e1f857480c9,54,54),(0x10388e0ef1b6c70ae0dd,54,58),(0xafa49717159c83244c2,57,58)]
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
theorem conclusion : AffineWireTree.Solves t7178 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7178

namespace W113Vega13.C00.N7179
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7179.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xc3f2a7c53e9dc2208,0x1001102110000,[.raw 2 0x1f5f5ff 23 0x132020a3b05390538052b0221021f0218040e14030f13]⟩,⟨2,0x1c14e6161a70db22a2,0x1001102111000,[.raw 2 0x1f5f57f 21 0x13002053b0a3905380531052e0a2b041f060e1411]⟩,⟨2,0x15fa8734a7f3a2b732,0x120101010001,[.raw 2 0x37dddfd 8 0x131020134020904]⟩,⟨2,0x167ba56c9df6e76630,0x110101020001,[.raw 2 0x35ddffd 12 0x131020134012e012b020908]⟩,⟨2,0xd6b787c74e05e58de,0x110012000111,[.raw 2 0x35f7fd5 21 0x53b0a3905380531052e0a2b041f060e1411013002]⟩,⟨2,0xb48601cfa9c0f4474,0x1021010100110,[.raw 2 0x1f777d7 12 0x139020c0209060131020304]⟩,⟨2,0xfa6b213c54db657e,0x1110121100,[.raw 2 0x3f5775f 27 0x53a0a390a330a30052c052b0221041f021d0a1802111917013602]⟩,⟨2,0x1bbea8645d415f4404,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0x717d732e25342eba2,0x1110120100,[.raw 2 0x3f577df 29 0x193914330f3205310a2e192b0220041d0c1b1418020e3c170136020304]⟩,⟨2,0x159dd53e1f478b5c94,0x111001020011,[.raw 2 0x357dff5 25 0x137020a3b05390a380a3605340a2b1e24021f1018020e1e15]⟩,⟨2,0x842509e7e0b65594,0x1001010101112,[.raw 2 0x1f77757 8 0x135020304013102]⟩,⟨2,0x4c86b30315a2478c,0x1120111100,[.raw 2 0x3f5f55f 29 0x53a0a390a330a30052c052b0221041f021d0a1802111917013b020c04]⟩,⟨2,0x42af2e0f3b41e24de,0x1001120110100,[.raw 2 0x1f5f5df 17 0x539053106180213020e0a0b013b020304]⟩,⟨2,0x179674f4bfbdce75b8,0x110021000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x11b38ac0b0414c6566,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020137020c04]⟩,⟨2,0xa731811f4b89f5bc8,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013702]⟩,⟨2,0x6eaac5942132fa9ca,0x1211010001111,[.raw 2 0x1d77f55 12 0x13a020c04013b0132012b06]⟩,⟨2,0xa9414203e66236362,0x110210001111,[.raw 2 0x35f7f55 8 0x13a022404013202]⟩,⟨2,0x1c85aafe28673de06,0x110101010002,[.raw 2 0x35dddff 8 0x131020135020304]⟩,⟨2,0x9f7c9d2aadb4ee282,0x1001010120110,[.raw 2 0x1f777d7 16 0x139012e012b020c02090a0131020304]⟩,⟨2,0x158b0250e3f2cf6fe,0x121001010011,[.raw 2 0x377ddf5 8 0x13702012f020c04]⟩,⟨2,0x231cacc8a9b4cc88,0x1110021000011,[.raw 2 0x15fdff5 29 0x13b020c04053a0a390a330a30052c052b0221041f021d0a1802111917]⟩,⟨2,0x1085774884828f6e8c,0x10010201110,[.raw 2 0x3df7f57 26 0x13902030401af3102932d0b2a0429282146136e126e1105d511]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7179.length) := [(0x12569931e257dd29c,3,38),(0x4527e302e9d61b560,3,40),(0x4aca732c3e5010c64,12,16),(0x1231484da1a857490,12,26),(0x1c2340aca5cccb3924,14,14),(0x7271ee2b4fdd3e8c4,14,31),(0x845e9d1668a1b4e6,14,53),(0x39c78dc75c0907fec,14,56),(0x1923f1178ee7cf3634,14,58),(0x1b6173007387cbd8a2,14,59),(0xe7fd859d24d38f1b4,15,43),(0x2931d64f43d8d784bc,16,22),(0x1061c7d3beae88a7f0,16,43),(0x157af6e2220384e66,17,43),(0x3aa7446d6fbe3bb854,18,43),(0x24823e872548854114,18,54),(0x11bc6a11249630a508,18,56),(0x383ae20fbf6872aea2,18,57),(0x94fefed402e4e515c,19,24),(0x1916bce022fdf7073c,19,43),(0x6707f834c75b6b54,20,20),(0x4c1b0ee085c1ec944,20,50),(0x3aa8d0b752b1990c4,21,53),(0x294f11a328729d6,22,39),(0x777fae39652fbf32e,22,59),(0x2041f0224165f7de8,24,25),(0x1be432fda5eb487b44,24,26),(0x190e5b982e75552198,24,36),(0x69fe2c50b8404ad052,24,43),(0x22e769afc613463e88,24,46),(0x2c77f6164f05bc73c0,24,51),(0x45eb966ba10f0f20d8,24,53),(0x6af3cc82a468767392,25,53),(0x1ee1a02d90fbc199a4,25,58),(0x28e6de7aa8c28bad2,26,53),(0x905d72a7fb1014beaa,27,57),(0x5883dc02b20c63c67a,27,59),(0x197690bab44f662ebc,29,29),(0x456cb2d42dfc3374c,29,33),(0x167ac14658fbe3ef3a,29,48),(0x591e0a355702cbd6c,29,50),(0x33a32621225347c28,31,31),(0x10cf1b884e102b3380,31,33),(0x373cca05da4f520748,31,43),(0xb48d30232c44ab54e,31,46),(0xc2e472bf07fa4a16a,31,57),(0xa754c1464e7a042fb4,32,36),(0x406effa253f01f0320,33,36),(0x3c46d667261b8208,33,39),(0x3b3173c46a416c1cc2,33,43),(0x33d8ea78c25a1660f2,33,46),(0x8b038b9ca078e0a36,33,59),(0xafda4bb3d8c161804,36,38),(0x89579f2e40745682f,39,50),(0x3866cebfaca4c46fc,39,53),(0xb0dea731e0bdccc3,39,56),(0xd2180884b74227b8f,40,56),(0xed47958d105bf48d,40,58),(0xb323101da2cabbb27,42,43),(0x3b0815809c4a03f31,42,56),(0x272069cd8487c72c68,44,56),(0x83dd5c8d48e01898b7,47,47),(0x3b6c2f5dff68cecbf,47,59),(0x71d6190589e02f9c77,49,51),(0x30ecc9540c3f9d40,49,59),(0x118992deb6b505e8e9,54,58),(0x26d063a9868049c27,56,59),(0xc8a02b7978cc76ba71,58,59)]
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
theorem conclusion : AffineWireTree.Solves t7179 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7179

namespace W113Vega13.C00.N7180
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7180
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7180.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x8f3bddcd2c7ddb5bdc5c,0x1000120111100,[.raw 2 0x1fdf55f 19 0x53a05360534052d052b041f06180f0f012c02]⟩,⟨2,0x2014391538d990631b08,0x121101010001,[.raw 2 0x375ddfd 8 0x131020904013402]⟩,⟨2,0x5c45d5c08b25d438a998,0x120101010001,[.raw 2 0x37dddfd 8 0x131020134020904]⟩,⟨2,0x7c87df08a40958a170c,0x1001101210000,[.raw 2 0x1f5ddff 21 0x1320205360533052c0a2b0a23041f041602100f11]⟩,⟨2,0x175568cfdaf1dc1f2320,0x101101210000,[.raw 2 0x375ddff 23 0x132012c012b06053a05360534052d052b041f06160f0f]⟩,⟨2,0x11baa818a51138ade80,0x1000120110100,[.raw 2 0x1fdf5df 27 0xa3a0f3905360531052e0a2d0f2b28240c18080e2315012c020304]⟩,⟨2,0x1bdddc2fb883d94632fc,0x111021001011,[.raw 2 0x357df75 27 0x12c0203040a3a0f3905360531052e0a2d0f2b28240c18080e2315]⟩,⟨2,0x2576c8a367b58a370844,0x1110121100,[.raw 2 0x3f5775f 19 0x5390538052c052b021f021d06180a0f013602]⟩,⟨2,0x16c6978a6816f624070a,0x1001010121110,[.raw 2 0x1f77757 12 0x134012e012b020908013102]⟩,⟨2,0x313cf3ea76f9148fc24a,0x101101210001,[.raw 2 0x375ddfd 27 0x193a19382d33192c322b012a08200a1d121b081312127317013402]⟩,⟨2,0x9246a890ddd9a42610e,0x111012000111,[.raw 2 0x3577fd5 23 0x53905380a2c052b0221021b0218040e0f11013a020304]⟩,⟨2,0x22502c435c47ef4b3706,0x111012001111,[.raw 2 0x3577f55 23 0x53905380a2c052b0221021b0218040e1e030f13013a02]⟩,⟨2,0xe6bb6d9b4ddbec1b184,0x1000102111000,[.raw 2 0x1fdf57f 23 0x13a020304053905380a2c052b0221021b0218040e0f11]⟩,⟨2,0x1510c6f196218e5934a4,0x1021010101110,[.raw 2 0x1f77757 8 0x134020904013102]⟩,⟨2,0xf4ff423fb4b7752f0f0,0x1011010201111,[.raw 2 0x1d77f55 26 0x12a01290128012701261421141a461601af11013a012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7180.length) := [(0x2371c9e7f78130ed3d58,0,51),(0xf982889247cb1247ddf0,3,16),(0x1e824ccdaa422f89e8340,3,22),(0x622ce0c10f53d784508e4,3,24),(0xddd4a8a4f5dacd758598,3,29),(0x1119e4085768c2f305770,3,31),(0x41d6fce8a25053e59c2a,3,40),(0xbae290a27de87d95da8,3,42),(0x453a22ba46bb7d10c13a4,3,45),(0x917f6344238962fdd08f2,3,49),(0x76067a098b0be721e980,9,31),(0x208b37b475f31354ffa6,11,49),(0x64ea95414ac7ffcff160,11,56),(0x2c515642fb2a1f026e084,12,51),(0x7177a9a6ab2de443f12c,14,18),(0x2bd82d9b1c2394a157f0,14,31),(0x4acd4102d8f38586ac74,14,36),(0x1ebe21bf95deff3a0ac,14,47),(0xcb47ad7705e284d012,14,53),(0x89ffee4e681574dcb7a8,14,58),(0x531fce4d2764509261f6,16,43),(0xd90fed91e7d4aa8fa4c,18,31),(0x22c62dba1df3bc097a006,18,43),(0x1327b2819faf53e936088,18,46),(0xdfb034a45db9504eab76,18,54),(0x9d58d03c46145ff708b6,18,56),(0xe07cc94457d9cdbed650,18,57),(0x1784a8c5b943588bb2c7e,18,58),(0xb85a139d5fcdd3c338,20,31),(0x11ffc73b1ed3b7e46a5c,20,43),(0xde29ba48da84e98ace84,20,58),(0x284dc774ddca2f92cfa,22,39),(0x781982ec25a7d3e1e55a,22,53),(0x3010abd66bedc15aaa734,24,36),(0x144fa2aa808c018f07dca,24,43),(0xc7dd98e0bb6c419ed08,24,46),(0xa968a514e0f148dd72dc,24,51),(0x184193b3b0a6855698f2a,24,53),(0xb76598f07f6cb4c7c72e,24,57),(0x1e5c50faea87f81cbafac,24,58),(0xdcba31a1adf8fc558526,29,43),(0x395ca846259ea69dd458,29,44),(0xe27625af5f3a6bfecc6,29,46),(0x5ad7935e60129ad99e42,29,51),(0x207d8e0dc8705de16aa7a,29,58),(0x7696b1ea88332ceffb4,31,39),(0xe5238aab731d1d786378,31,43),(0x1568d5b22a6febf57fe28,32,36),(0x2033b487b99a24104d7fc,33,36),(0x365e282d5eafe82b4162,33,43),(0x31ce3323fd1823724923a,36,43),(0x49132685b2dd89a2a540,36,46),(0x5c992a0b7616174a724a2,36,54),(0x79a8189d1688fc7d6d1a,36,56),(0x56b3876c29e37ebf2c724,36,57),(0x1b4ada6d27417463a71,39,47),(0xe203c7e1621a59bf3f,39,53),(0xa36bef2f3e0d7ce9c6e,40,43),(0x1cf778c1b80123c5a32f,43,54),(0xb37d5429e12ccb08ff6a,43,58),(0xd1d689f1c341fe1cac78,44,49),(0x31ba40e0ef5d59e1bb18a,44,53),(0x18b71ec1bc949ea43d434,44,56),(0x335c6d92bda8febe506a,45,49),(0x1a4396d012a20668c6ba,47,47),(0x1b1b34ac6274e8b89b16,47,53),(0x8a34928b906ff93a73a8,47,58),(0x32bd5e77afe535ebeba38,49,51),(0x27a5b807b1355f0d7113,49,58),(0x73d0223782bceee0a0a8,51,53),(0x1d2aa02300c1e4da8a4b2,53,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x10cc9e14182d0b937198,![1,1,2,0,0,3,-3,0,-3,4,-3,-1,1]),(0x203cd58d656cc3075454,![2,1,1,0,2,-4,2,1,1,4,-3,2,-4]),(0x3661d11eba605fcab550,![1,2,0,0,4,-1,-3,-2,0,-2,0,-1,4]),(0x43c4c08eaba1bb0324,![38,-12,-4,0,-14,19,13,-31,-38,-25,11,40,10])]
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
theorem conclusion : AffineWireTree.Solves t7180 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7180

namespace W113Vega13.C00.N7181
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7181
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7181.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xf42e76030fdbd26e,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b020a370a360f321931052f0f2c01270a23021f021d0c1910162d19]⟩,⟨2,0x2c7d6367e4be9c3c0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2970a26d8ee53c074,0x110101010002,[.raw 2 0x35dddff 8 0x131020135020304]⟩,⟨2,0x790ecb51885fcdf82,0x110101011002,[.raw 2 0x35ddd7f 8 0x131020304013502]⟩,⟨2,0x26ef8cc73b0174548,0x1001010121110,[.raw 2 0x1f77757 12 0x134012e012b020908013102]⟩,⟨2,0x6aaeea20747d81d4,0x110201010001,[.raw 2 0x35fddfd 10 0x1310201370209020106]⟩,⟨2,0x42f3e6fe904674412,0x120101010001,[.raw 2 0x37dddfd 8 0x131020134020904]⟩,⟨2,0xfc2a5488ba2890ab2,0x1000120111100,[.raw 2 0x1fdf55f 23 0xa370536052f052e052b022102190418020f1413012c02]⟩,⟨2,0x216488901eb90dea0,0x1001210101100,[.raw 2 0x1f7775f 19 0x1370209040a36053314240221021e061d190d]⟩,⟨2,0x7f68f666843eb0d10,0x1001010101112,[.raw 2 0x1f77757 8 0x135020304013102]⟩,⟨2,0x10295ff389c1989f6,0x1011011200011,[.raw 2 0x1d75ff5 29 0xa370a360f321931052f0f2c01270a23021f021d0c1910162d19012b02]⟩,⟨2,0x264e504613184290c,0x101101210001,[.raw 2 0x375ddfd 25 0x53505330a3205310a2c0f2b021f021d021504121415013402]⟩,⟨2,0x1c7b0e014fd8061e4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x42942160379387e,0x1001010200111,[.raw 2 0x1f77fd5 14 0x1350201360130012f012c012b0a]⟩,⟨2,0x62585fd80b2056022,0x1001010201111,[.raw 2 0x1f77f55 16 0x13502030401360132012f012c012b0a]⟩,⟨2,0x6133a455c0b24d7e,0x1011211000011,[.raw 2 0x1d75ff5 23 0xf3705360530052f052e052c061d0216020e0a13012b02]⟩,⟨2,0x582694f648fce35b0,0x1010010200111,[.raw 2 0x1df7fd5 14 0x1360135012f060130012c012b06]⟩,⟨2,0x898d21c3a1a02c64,0x1010010201111,[.raw 2 0x1df7f55 23 0x5370a36052f052b021f021906160f0f0132012c012b06]⟩,⟨2,0x1a9449b8e952e1fe2,0x1101001210011,[.raw 2 0x177ddf5 14 0x13601350130012c012b0a012f02]⟩,⟨2,0x8670b35c2c3234e68,0x110201010011,[.raw 2 0x35fddf5 19 0xa36053314240221021e061d190d0137020904]⟩,⟨2,0x15351a1d0e1349376,0x110010200111,[.raw 2 0x35f7fd5 14 0x1360135012f012c012b0a013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7181.length) := [(0xd801dffaccb861f3c,1,33),(0x102df38a01c8f4954,2,19),(0x228231159783ea8b38,2,25),(0x91f9d1eab9ce569e8,2,39),(0x70588ffcb64694b7c,3,13),(0x3a9b19896f628651a,3,38),(0x5ed2ca5627a532fee,3,40),(0x42edf12f358933afc,14,19),(0x73b7395cb677979b0,14,22),(0x4cf3c279bb9ab2670,14,25),(0x2f4697f088800cfec0,14,35),(0xd0ffc79b5355fb18,14,39),(0x1a9282efcee3bdd78e,14,44),(0x832c04e8e3a506de4,14,53),(0x1d50d3c4a61c9fdecc,14,54),(0x18a24bdddb80a21940,15,43),(0x5b2f88ffe500c2800,15,54),(0x6312a341b8acbe054,17,35),(0x33e02f22f696e9ea6a,17,43),(0xf5249fada352a5cbe,17,44),(0xd12c62f53fe9bb4c,17,46),(0x775c6d9771530eb3a,18,46),(0x11eddc519388cb4c76,18,51),(0x7cc231cd0da42a284,18,52),(0x1bdc69e09f08fe506c,18,54),(0x14ecaebcfa82adf90a,19,46),(0x407add1ae97dc8bd0,21,51),(0x26dcb453ff236e9000,22,35),(0x9145e0e53c2c327d4,22,44),(0x10406a997c77c6dd18,22,52),(0xf54fdda1bc76b4eb8,22,55),(0x9629f4c0c3af941c2,23,43),(0x7a5e7959d23ff6f60,24,29),(0x6fca7a10abb8c00e8,24,43),(0x68e0762c22e861c8c,24,46),(0x1cc166f7b3e487b732,24,54),(0x186abd4d4779ee1b7a,24,55),(0x12488d270a4d348670,25,43),(0x140182fcf78777d94,25,51),(0xab4574e3ec34f23b8,26,43),(0x1bf6dc7f528b847c30,26,46),(0x101ff9dc298a37b90a,26,54),(0x2fc7062ee0e552488c,26,55),(0x64ee7e90d70aeafc4,29,32),(0xfade51922fe97a09a,29,47),(0x12c3df53f597306e70,29,55),(0x44ec323e62fe38390,31,33),(0xe97176b4be5c47a8,31,52),(0x3a40f66e7a0655fe,32,39),(0x16a9212e81a1c4144,32,48),(0xe0e2fa3db9707d34,32,50),(0x14b3dbe6c6a61d898e,32,55),(0x19200e1d6c7f0e7c,33,33),(0x299438c3d9fedace78,33,54),(0x2c9bd55597039effba,33,55),(0x41ea4b83925984841,38,44),(0x48390588adbdac362,38,48),(0xb6ddc3f9f566e345,38,51),(0xac238ccf81968de75,38,55),(0x17beff2635895c62,39,48),(0x4b43629842506f2d,39,50),(0x17bb687da11d3c57a,40,51),(0x1307fb0d1f9277176,40,54),(0x44af1d697386f260,42,51),(0x5ff3218379b13bf4c,46,46),(0x2ab5137cf8dc55ac36,50,50),(0x147e9a65369e7a1d1,50,51),(0x324bcd8c84233c82d,51,51),(0x2f1ae4bf565a5d24c1,52,53),(0x3c9e13b30adfde5c89,52,55),(0x3a9660741c4b29a42,54,54)]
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
theorem conclusion : AffineWireTree.Solves t7181 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7181

namespace W113Vega13.C00.N7183
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7183.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,65403,0x100100121100,[.raw 2 0x37df75f 23 0x12b020535053405310a2e021d021802160215020d0f13]⟩,⟨2,86583,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,55733,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,28412,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b020a340a3205310f2c0a2402190416021502121413]⟩,⟨2,0x2584f,0x120101010001,[.raw 2 0x37dddfd 8 0x131020134020904]⟩,⟨2,26011,0x110101021110,[.raw 2 0x35ddf57 10 0x1350202020106012d02]⟩,⟨2,0x279a8,0x1001101210000,[.raw 2 0x1f5ddff 12 0x132020134012c012b020008]⟩,⟨2,7499,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,98786,0x101101210001,[.raw 2 0x375ddfd 27 0x32362d330a3205310a2b022a14230e20021f021d10136417013402]⟩,⟨2,73280,0x121101010001,[.raw 2 0x375ddfd 8 0x131020904013402]⟩,⟨2,0x24466,0x1001010120001,[.raw 2 0x1f777fd 10 0x12d0201350202020106]⟩,⟨2,45438,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,12723,0x1010010201111,[.raw 2 0x1df7f55 12 0x1340200040132012c012b06]⟩,⟨2,23304,0x1001010121110,[.raw 2 0x1f77757 12 0x134012e012b020908013102]⟩,⟨2,12352,0x1010010201110,[.raw 2 0x1df7f57 27 0x1340232362d330a3205310a2b022a14230e20021f021d10136417]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7183.length) := [(7123,0,0),(14746,0,1),(14820,0,2),(14690,0,3),(14396,0,4),(14871,0,5),(14934,0,6),(14727,0,7),(15013,0,8),(14965,0,9),(14569,0,10),(14161,0,11),(14190,0,12),(0x6bf95,0,53),(7109,1,1),(14511,1,2),(14778,1,3),(14612,1,4),(14425,1,5),(14336,1,6),(15525,1,7),(14683,1,8),(14553,1,9),(14549,1,10),(14783,1,11),(14866,1,12),(7290,2,2),(14756,2,3),(14734,2,4),(14530,2,5),(14450,2,6),(14980,2,7),(14649,2,8),(14538,2,9),(14682,2,10),(14831,2,11),(14842,2,12),(0x1c2ed,2,18),(76958,2,19),(0x13adab,2,36),(0x89a39,2,44),(0x2d135d,2,54),(7267,3,3),(14716,3,4),(14728,3,5),(14802,3,6),(14471,3,7),(14637,3,8),(14774,3,9),(14713,3,10),(14649,3,11),(14619,3,12),(0x9e635,3,45),(7243,4,4),(14751,4,5),(14768,4,6),(14877,4,7),(14896,4,8),(14798,4,9),(14569,4,10),(14367,4,11),(14420,4,12),(7261,5,5),(14447,5,6),(15007,5,7),(14616,5,8),(14533,5,9),(14600,5,10),(14857,5,11),(14910,5,12),(7139,6,6),(15149,6,7),(14507,6,8),(14357,6,9),(14687,6,10),(15063,6,11),(15112,6,12),(0xda4bf,6,50),(6618,7,7),(14411,7,8),(14766,7,9),(15022,7,10),(14775,7,11),(14597,7,12),(7215,8,8),(14437,8,9),(14818,8,10),(15070,8,11),(15001,8,12),(7162,9,9),(14788,9,10),(15169,9,11),(15158,9,12),(7290,10,10),(14490,10,11),(14507,10,12),(6986,11,11),(14052,11,12),(38291,11,33),(0x1c31e,11,46),(7056,12,12),(0x3353b,12,14),(0x3756f,12,31),(53876,12,33),(0x2183cd,12,46),(0x1635cd,12,52),(0xcbb29,12,53),(41700,14,19),(0x3c0d5,14,36),(0x99ba3,14,54),(0x286bc,16,43),(858,17,54),(0x50f48,18,43),(10060,18,51),(0x47fa2,19,43),(0x23465,19,46),(85884,19,53),(78057,22,53),(0x17b442,24,35),(0x7100a,24,36),(0x1cc33,24,54),(0x66481,26,54),(80744,29,31),(0x9d063,29,35),(0x8c2e2,29,36),(0x27ded,29,43),(0x7a9c8,29,53),(0x330ec,31,50),(49563,32,43),(3300,33,39),(0x1f4a1e,34,46),(0x108724,34,52),(0xb9c9e,34,53),(0xe7382,35,49),(0x195595,35,54),(1412,36,39),(0x3d6904,36,43),(0x3262c8,36,46),(0x168ec4,36,47),(0x109957,36,51),(0x9e8a6,36,52),(0x2b0ef7,36,53),(7353,39,43),(1275,39,46),(49481,39,47),(5042,39,50),(27531,42,43),(6755,42,46),(0x28d1d,43,50),(7078,43,53),(0x18d385,44,46),(0x54fbf,44,49),(0x7a37f,45,51),(17341,45,52),(0x54f6e,45,53),(0x122fdb,46,50),(0xf5dc6,46,54),(0xa8b3c,50,50),(26306,50,51),(0xd059e,50,53),(41595,50,54),(87311,51,51),(0xd54c4,51,54),(0x29b919,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(576,![30,-27,-17,9,14,-20,-36,31,-18,-31,3,40,40]),(1168,![12,20,5,-5,11,5,4,-40,-15,-8,13,17,11]),(412,![1,-21,17,-40,3,4,9,3,-16,13,-18,18,-4])]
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
theorem conclusion : AffineWireTree.Solves t7183 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7183

namespace W113Vega13.C00.N7185
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7185
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7185.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x308ff,0x120101010001,[.raw 2 0x37dddfd 8 0x131020134020904]⟩,⟨2,0x2c379,0x1001101210000,[.raw 2 0x1f5ddff 12 0x132020134012c012b020008]⟩,⟨2,5815,0x110101020001,[.raw 2 0x35ddffd 12 0x131020134012e012b020908]⟩,⟨2,0x1fb33,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370136012b06012c02]⟩,⟨2,19517,0x1000120111100,[.raw 2 0x1fdf55f 14 0x1370136012f012e012b0a012c02]⟩,⟨2,33222,0x110101021110,[.raw 2 0x35ddf57 10 0x1350202020106012d02]⟩,⟨2,15167,0x100100121100,[.raw 2 0x37df75f 29 0x12b02373655351e31018c2e01280a21161d161822161615160d01c317]⟩,⟨2,0x2357c,0x1001010120001,[.raw 2 0x1f777fd 10 0x12d0201350202020106]⟩,⟨2,48808,0x101101210000,[.raw 2 0x375ddff 12 0x132012c012b060134020004]⟩,⟨2,0x1cc30,0x101101210001,[.raw 2 0x375ddfd 12 0x132012c012b020008013402]⟩,⟨2,36961,0x1021010101110,[.raw 2 0x1f77757 8 0x134020904013102]⟩,⟨2,5013,0x1001010121110,[.raw 2 0x1f77757 12 0x134012e012b020908013102]⟩,⟨2,15551,0x1010010201111,[.raw 2 0x1df7f55 12 0x1340200040132012c012b06]⟩,⟨2,47506,0x110010201111,[.raw 2 0x35f7f55 12 0x134012c012b020008013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7185.length) := [(1847,0,0),(7241,0,1),(6073,0,2),(4969,0,3),(5115,0,4),(6533,0,5),(5639,0,6),(5874,0,7),(6210,0,8),(5474,0,9),(5471,0,10),(4252,0,11),(5003,0,12),(0x1364a7,0,53),(2198,1,1),(4255,1,2),(5150,1,3),(7282,1,4),(5116,1,5),(5782,1,6),(5260,1,7),(4997,1,8),(6198,1,9),(5042,1,10),(6217,1,11),(4853,1,12),(0xb5f88,1,54),(2086,2,2),(5585,2,3),(6782,2,4),(5061,2,5),(6692,2,6),(5475,2,7),(5632,2,8),(6412,2,9),(5001,2,10),(5753,2,11),(4890,2,12),(11543,2,39),(0x645b9,2,44),(2807,3,3),(5092,3,4),(6785,3,5),(5180,3,6),(6485,3,7),(5218,3,8),(6450,3,9),(5013,3,10),(4826,3,11),(5537,3,12),(0xacb50,3,24),(29006,3,29),(0x816b8,3,45),(0x2418da,3,54),(51525,3,55),(2485,4,4),(5735,4,5),(5522,4,6),(4928,4,7),(6036,4,8),(4831,4,9),(6173,4,10),(5684,4,11),(5777,4,12),(2025,5,5),(6450,5,6),(4621,5,7),(6091,5,8),(5264,5,9),(6657,5,10),(6988,5,11),(5861,5,12),(2260,6,6),(5715,6,7),(4761,6,8),(5293,6,9),(5454,6,10),(5269,6,11),(6962,6,12),(3686,7,7),(6548,7,8),(5209,7,9),(5508,7,10),(5844,7,11),(4737,7,12),(2494,8,8),(5669,8,9),(4818,8,10),(5249,8,11),(5825,8,12),(2445,9,9),(6706,9,10),(6028,9,11),(6701,9,12),(2480,10,10),(5027,10,11),(5375,10,12),(0x435e4,10,43),(2152,11,11),(5475,11,12),(2789,12,12),(93501,13,43),(84835,14,18),(34420,14,19),(61131,14,25),(0x2ddff,14,36),(45274,17,43),(31781,18,24),(0x1db0a,18,43),(50396,18,46),(0x7b379,19,43),(38039,19,46),(0x24179,19,53),(0x246e5,19,54),(4428,22,39),(0x14a504,24,35),(0x936e3,24,36),(0x58d15,29,31),(0x110269,29,35),(0x6f22f,29,46),(0x69b3e,29,53),(67760,31,51),(0x6893c,31,53),(0x6a0e5,31,55),(1571,33,39),(0x3bd6b,33,43),(15891,33,44),(20762,33,55),(0xdb023,35,51),(0x29abf0,35,55),(0x36b5eb,36,43),(0x27dd29,36,46),(0xcf83e,36,47),(0x1fd614,36,51),(0xbb7f6,36,52),(0x18b382,36,53),(0x2ab2c2,36,54),(0x43b40,37,43),(24017,39,47),(14392,39,51),(982,39,54),(35194,42,43),(45739,42,46),(0x2ce03,43,48),(0x469d7,43,49),(0x8aba5,43,53),(0x9dc1a,43,55),(38772,44,46),(0x4fd47,44,49),(24797,44,51),(0x96f46,44,54),(0xa8b0a,46,50),(0x100ab3,46,51),(0x1dcb1c,46,55),(0x79c6d,50,50),(0x19c218,50,53),(0x4269f,51,51),(0x6929f,51,53),(0xf25fb,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(39740,![2,2,-2,1,2,-1,-4,0,-1,-3,1,2,3]),(477,![40,-9,-1,-10,3,-30,20,-8,11,-3,-2,37,-20]),(826,![40,-15,2,21,11,-11,-39,5,-28,-16,16,20,24]),(105,![1,0,12,-19,8,5,16,-40,-21,10,6,18,10]),(582,![17,-40,-37,-9,34,2,10,7,-13,27,-26,-3,-22]),(146,![2,-3,-22,28,8,-40,30,-18,25,-11,21,17,-5]),(806,![26,17,-11,7,17,3,-40,-18,-30,-7,25,12,-4]),(1601,![7,-15,0,17,-12,-2,-18,40,-6,0,-4,2,-12]),(428,![32,11,0,-32,17,-26,12,8,15,-14,-17,19,-40])]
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
theorem conclusion : AffineWireTree.Solves t7185 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7185

namespace W113Vega13.C00.N7188
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7188
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7188.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x4f15ca0de555e5302,0x1002101110000,[.raw 2 0x1fdd5ff 8 0x132020139020304]⟩,⟨2,0x72ce7b321b0a700,0x1002101111000,[.raw 2 0x1fdd57f 6 0x13002013902]⟩,⟨2,0x27bdee440441d2e26,0x1001201110000,[.raw 2 0x1f7d5ff 10 0x1320201390224020306]⟩,⟨2,0x5be927383a983e4ba,0x1001020110001,[.raw 2 0x1f7f5fd 30 0x12d020f3950376e356e2e502b09271a215a1f1a180610060e0e0d02c019]⟩,⟨2,0x3d98369b11b45c6f8,0x120101010001,[.raw 2 0x37dddfd 31 0x13102143923380537193528340a33142e02271423041d021a1016020d551b]⟩,⟨2,0x905330036193012d0,0x110101020001,[.raw 2 0x35ddffd 31 0x131020a39143805370f350f3405331e2e142b01270a230a1a020d0a012d1b]⟩,⟨2,0x108c385908b53741a,0x101101210000,[.raw 2 0x375ddff 12 0x132012c012b060134020004]⟩,⟨2,0x51fe409ce4ffcff52,0x101101210001,[.raw 2 0x375ddfd 21 0x53705330532052b021f021d0412020e0a11013402]⟩,⟨2,0x4152ebe331531ff94,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2e8526ceb9e0543fa,0x110210000111,[.raw 2 0x35f7fd5 8 0x139022404013002]⟩,⟨2,0x63fcef88b1c58da0e,0x110210001111,[.raw 2 0x35f7f55 10 0x1390224020306013202]⟩,⟨2,0x49410b2bb5d2f0f04,0x110101021110,[.raw 2 0x35ddf57 29 0xa380a37053614350f2e0f2b01270e21021d021a020e020d2819012d02]⟩,⟨2,0x2bd7a9ac555b4e46a,0x110121001110,[.raw 2 0x35ddf57 30 0xf3950376e356e2e502b09271a215a1f1a180610060e0e0d02c019012d02]⟩,⟨2,0x59b911d4eb7fd875c,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13802012c02]⟩,⟨2,0x1fdd44dcd5c51b91a,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b020a340a3205310f2c0a2402190416021502121413]⟩,⟨2,0x78279918a5d7cadd2,0x1021010100110,[.raw 2 0x1f777d7 33 0x1e391438053728360a35053314320a2e01270a23021d0816020d411b0131020304]⟩,⟨2,0x1b5f3bbb971780096,0x121101010001,[.raw 2 0x375ddfd 21 0x538053505330531052f041d0212040e0f11013402]⟩,⟨2,0xfc6e9c12b79a3826,0x1100100121100,[.raw 2 0x17df75f 23 0x12b020c0405370a3505330f2e0220021d021b04160f11]⟩,⟨2,0x310af10da1dc7e3fe,0x10010201110,[.raw 2 0x3df7f57 26 0x13702030402933101af2d0b2a0428281a6e1346126e1105d511]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7188.length) := [(0xf1989e7e82766a400,3,24),(0x4b08d85975a5dc672,3,38),(0x4a006a84830d4244b4,3,45),(0x4709bc6977d758cd0,12,16),(0x3bc7be0023522308c,12,22),(0x33b596043cc881558c,12,26),(0x173806891dcd85a9d4,13,36),(0x458774993f5a6ca98,14,16),(0xe27818884789d0e18,14,18),(0x7c2d8e943b5c3404,14,19),(0xc4baa26c0bffe53c4,14,29),(0x41e30b8ff98e69364,14,36),(0x13017649ea0c3ad06,14,39),(0x18d2799b128aed32c,14,44),(0xb117ae71afd16d622,14,57),(0x61073182bfc810154,15,36),(0x6b2f53e75f3659e,16,43),(0x1414b2b3f465ddc6a4,18,43),(0x1ee8be9d3ee5961e,18,46),(0x74cd4005650dd1b60,18,50),(0x491d9e5e1ef4a8d56,18,51),(0x143cdc478ef6d1e38c,18,53),(0x8cd56a17c3e512394,18,54),(0x3a50c597888cddb88,18,55),(0x27105cffef00057372,19,43),(0x183a2da8910d176558,19,46),(0x8bb41c0da145214ee,20,43),(0xbec7f1f2fb284f4e0,20,55),(0x3ca227457d08d7fac,22,45),(0x10ea5c14918cadc31e,23,51),(0xe49a7c02c348c28e4,23,53),(0x146810e4de76e1e850,24,43),(0x5220a6614c8ff17ec,24,55),(0x2128db61e0e99edbb6,25,57),(0x6e3dee8e737b3f724,28,53),(0x7e118fecae35ffd44,29,35),(0x89368669aa0cedc22,29,44),(0x2034340db094a337c2,29,53),(0xfe39bd4756e9bfe8c,29,55),(0x51d2d27ae2ec8a81c,31,31),(0xdab1247c696fc6934,31,36),(0x15af1c56f9157ab16,31,39),(0xcf01b7793f71c48bc,31,43),(0xfaab79cd935296c52,31,46),(0xd15a134c250ad12da,31,53),(0x25a20947c246b9214,31,55),(0xa605c011bc29fa7c2,31,57),(0x32e62649948386cb8,32,36),(0x3238fc91b64c078e8c,33,36),(0xe2549f41b24c2b658,33,43),(0x86b6a0c7347f8e5f4,33,53),(0x139751c15bddf887d8,33,57),(0x7e702da17fccc4d858,35,57),(0x48e5de582f33a8abc,36,38),(0xac4d480e9b85962f8c,36,55),(0x20506dad62f4163,39,39),(0x27f1b374a53b0ecc8,39,50),(0x37e334758d0003514,39,55),(0x5358d6c8b2126320d,39,56),(0x4a347fd71d27947,40,53),(0x8018d1095bff70fc,42,43),(0x16bfe110e15ed558a,42,53),(0xf77cf652493440b24,43,43),(0xaf6e5e839bb2aeb2a,44,46),(0x14a00e5d9fc8931baf,46,46),(0x4d183b3c065df8ec2,47,53),(0x1c0e9dcf7fcf395a8,48,51),(0x91059fdd742dc0192,49,53),(0x47a2651958c7530a2e,50,50),(0xef0ea86ba2d19d3e7,51,51),(0x44f9612fd6e3a84f6,52,57),(0x17d0c560259efc9fa0,54,57),(0xcfc63a1d8e61f9b9,55,56)]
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
theorem conclusion : AffineWireTree.Solves t7188 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7188

namespace W113Vega13.C00.N7189
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7189
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7189.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xea18f6b6c90,0x120101010001,[.raw 2 0x37dddfd 10 0x1310201380134012c06]⟩,⟨2,0xccf3aef94c,0x101101211001,[.raw 2 0x375dd7d 27 0x5370a330a300a2c0a2b0221041f021d0216081202111917013602]⟩,⟨2,0xa0a717fc3c6,0x121101010001,[.raw 2 0x375ddfd 21 0x538053505330531052f041d0212040e0f11013402]⟩,⟨2,0x1d9145d0e8bc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1599b1017104,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13802012c02]⟩,⟨2,0x2351ab4c74d0,0x101101210001,[.raw 2 0x375ddfd 21 0x53705330532052b021f021d0412020e0a11013402]⟩,⟨2,0x45e82010484,0x110121001110,[.raw 2 0x35ddf57 31 0x14371e35192e142b02270421161f021d021a06180210040e020d4b1b012d02]⟩,⟨2,0x577d4952dea,0x110101020110,[.raw 2 0x35ddfd7 33 0xf3923384137143637350f32372e552b01273c2412211a1d260e6e1b012d020304]⟩,⟨2,0x1c98179a8222,0x1021010101110,[.raw 2 0x1f77757 10 0x1380134012c06013102]⟩,⟨2,0x25313cc18dc,0x1001020110001,[.raw 2 0x1f7f5fd 31 0x12d0214371e35192e142b02270421161f021d021a06180210040e020d4b1b]⟩,⟨2,0xf0818acc260,0x110211000011,[.raw 2 0x35f5ff5 8 0x12c022404013802]⟩,⟨2,0x5482a62c22a,0x1010010201111,[.raw 2 0x1df7f55 12 0x1340200040132012c012b06]⟩,⟨2,0x2727699c7f0,0x110010201111,[.raw 2 0x35f7f55 12 0x134012c012b020008013202]⟩,⟨2,0x204ab40a40c,0x111012000111,[.raw 2 0x3577fd5 21 0x538053705330a2c0221021f0211040e0f11013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7189.length) := [(0x1cb7a1f8f6e0,1,24),(0x6f52ff9645d0,3,22),(0x1dd348a6d9c8,3,24),(0x3ba3a3f57b886,3,45),(0x4be35c2219a2,3,47),(0x1501abb2b8fdc,3,49),(0x25d50a18bf942,3,53),(0xdf923a099e56,11,46),(0xdf49ca62018,11,53),(0xc57aaa97bdec,12,26),(0x11a6e9154d1d2,12,52),(0xadd7b1e4d84c,13,36),(0x5671ac525ea4,14,18),(0x5be53983160,14,19),(0x1e6a379160d8,14,29),(0xf6af07cb36c,14,31),(0x29d29d3c15d8,14,36),(0xc3c5100e7b0,14,43),(0x2058f1eb2afc,14,44),(0x8f954a325e0,14,51),(0x474efa65b5fe,16,43),(0xe5bd0fc7b70,16,46),(0xbb73383c3bc,18,31),(0x19c645c54930,18,33),(0xc07b96fc4e14,18,43),(0x12cd4b7aba04,18,46),(0x47c6b21554a8,18,51),(0x4717a7e3e94,18,53),(0x24ef61fc8436,18,55),(0xd8d3746b1b35,18,57),(0x218d2722082,20,39),(0x3375b9d72780,20,55),(0x108d06ec2405,20,57),(0x4aeacbfe302,24,43),(0x2512e70fdf56,24,51),(0x303302e389aa,24,55),(0x8629a6cadb0d,24,57),(0x2c0793b3fd0,26,36),(0xd30be83b6c4,27,31),(0x21b7a6d68b1e,27,43),(0x1b8e3c2170c4,27,51),(0x33daff410105,27,57),(0x52c83766678,29,29),(0x4e5527eedaa2,29,43),(0x1e966d820826,29,44),(0x5f132880448c,29,46),(0x4d85e28f65fa,29,51),(0x50b75783c91c,29,53),(0xbebc40f6a3e,29,55),(0x3bfb50b831c5,29,57),(0xb2242512ad8,31,31),(0x4ef115ca349c,31,36),(0x74902559f2,31,42),(0x3e8e3f72ac20,31,43),(0x728ee56921c,31,51),(0x2e2dfa63c170,33,36),(0x16b84956b921c,36,43),(0x163ecaf5edd68,36,46),(0x2a887680c52de,36,53),(0x26855e1cbb4ba,36,55),(0xb653c54656c,39,56),(0x1a2fe6b10a,40,43),(0x59f658d0e276,43,45),(0x8a25aba1a9bd,43,49),(0x74740aedb6a4,44,44),(0xd6f9dfd6ab3b,44,46),(0x23dad7c50500,44,49),(0x3ee4805ae30,44,50),(0x5c803589fc35,44,51),(0x83ee2ccb1c42,44,53),(0x126dc31b11ae,44,55),(0x78028cc0a0c9,45,45),(0x15ce75794bfa,45,46),(0x15ce75794bfa,45,53),(0x35061e1a21e8,51,51)]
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
theorem conclusion : AffineWireTree.Solves t7189 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7189

namespace W113Vega13.C00.N7190
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7190
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7190.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x23abbc66d795a,0x120101010001,[.raw 2 0x37dddfd 8 0x131020134020904]⟩,⟨2,0x24c18b31da92,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1320201380203020206]⟩,⟨2,0x7256311a5c78,0x1001102111000,[.raw 2 0x1f5f57f 8 0x130020138020204]⟩,⟨2,0x3c1901261b6,0x1001101210000,[.raw 2 0x1f5ddff 30 0x1320201cd3801b42b012a0a210a1e141c1e1a48160a100a0f0a0e01e617]⟩,⟨2,0x54b7ad2d68b6,0x120101011000,[.raw 2 0x37ddd7f 29 0x135021436142d052b012a04210220081d021a041810160215040e3c19]⟩,⟨2,0x1485f3a51545c,0x110012000111,[.raw 2 0x35f7fd5 8 0x138020204013002]⟩,⟨2,0x77e6128f4eb4,0x110101021010,[.raw 2 0x35ddf77 10 0x135020104012d020204]⟩,⟨2,0x22a47193478,0x21010101110,[.raw 2 0x3f77757 12 0x13702090203060131020c04]⟩,⟨2,0x3e4aec840dac,0x1021010101110,[.raw 2 0x1f77757 8 0x134020904013102]⟩,⟨2,0x4ee1469d3c82,0x10010201110,[.raw 2 0x3df7f57 26 0x13702030401af3102932d0b2a0429282146136e126e1105d511]⟩,⟨2,0x74622ceb052c,0x1010010201111,[.raw 2 0x1df7f55 12 0x1340200040132012c012b06]⟩,⟨2,0x9b80c12b4ac,0x110121001110,[.raw 2 0x35ddf57 31 0x14371e35192e142b02270421161f021d021a06180210040e020d4b1b012d02]⟩,⟨2,0x3a392cd9e104,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x25a61ded36f42,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x45db2c05ca20,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x785b589f0b72,0x10010200110,[.raw 2 0x3df7fd7 22 0x13702012a01290128012701261421141a461201af11]⟩,⟨2,0x54df7896f920,0x110010201110,[.raw 2 0x35f7f57 12 0x134012c012b060132020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7190.length) := [(0x3175d3f120fa0,0,46),(0xffa104fe0a218,0,51),(0x3175d3f120fa0,0,53),(0x7bb5f986debd2,0,56),(0xb2bf94d3c85c,1,20),(0x407caedae0cf4,3,15),(0xe019425ca731c,3,22),(0x7ebaa2285448,3,33),(0x2215f930c9c3ac,3,49),(0x88396d8e92e88,12,26),(0x2815722da38a4,12,33),(0x13d1f2c2fbf88,14,14),(0x9ee9d8d423e0,14,18),(0x3d2592bb1708,14,19),(0x4dd00bccbc00,14,29),(0xd3aef0338b4c,14,31),(0x5f1a406899e,14,39),(0x1b0b2aedc65dc,14,43),(0x3fc434057d72,14,56),(0x1523ae3830e64,16,22),(0x6d39b90ffdb8,16,33),(0x1bb252b4ec62e,16,43),(0x591a0a034bbc,17,18),(0x3e36761252da8,17,36),(0x27f4b42336f6c,17,43),(0x3c0e73e3ec954,18,35),(0x2448e820676d6,18,43),(0xed0d98e3f682,18,45),(0x1dbc92e55cc0e,18,46),(0x320fcd85f5f84,18,50),(0x60858a2c762e,18,51),(0x1826963ebe7e0,18,53),(0x1668e1a17020,20,20),(0x1491ab30cb30,20,39),(0x815bcbff5b1a,20,43),(0x24cb61bf37e36,20,50),(0xd0d4b76e20d2,20,55),(0x35f2af2eae8c0,22,56),(0x59c1dc19b8f4,24,29),(0xa436febe86f0,24,33),(0xf1df085202e3c,24,36),(0x2762ae1b087ca,24,43),(0x25da06921a2a0,24,46),(0x410d6f08279c8,24,51),(0x204409eb7be72,24,53),(0x98f590bf2f5c,26,29),(0x3e33796516580,26,36),(0x2e79c608e4fe,27,46),(0x5979c64c98720,27,55),(0x13d60884d3f74,27,56),(0xa6abba021960,29,29),(0x491a1ed1aebac,29,43),(0xdf17c19e8ffa,29,45),(0x39101e4602f8c,29,46),(0x19fbc27aaf0e4,29,50),(0x4b60803d441c4,29,53),(0x72bc0d45d404,29,54),(0xad0775406238,29,55),(0x6df7ea72ba64,31,53),(0x16add9759124,31,56),(0x4bdeff39e0624,32,36),(0xb4920bf6da450,33,36),(0x2ecde824a7a90,33,43),(0x2ebc4081f9248,33,56),(0x47c6057efd2,36,39),(0xb070c52930cae,36,53),(0xab6765faa66b2,36,55),(0x5393e393029,42,43),(0x1a1e371df0cd,50,51)]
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
theorem conclusion : AffineWireTree.Solves t7190 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7190

namespace W113Vega13.C00.N7195
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7195
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7195.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x21d1bb907e5c27a03c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x7a35271a1cb19167c,0x1001010121000,[.raw 2 0x1f7777f 30 0x13802463705360533012a4624462228210c1d0a1a0e19100e1401018719]⟩,⟨2,0x2d566acf756d14a62c,0x1001020111000,[.raw 2 0x1f7f57f 27 0x1380219371933012a32240821141f081b081908100a0e0a015f17]⟩,⟨2,0x9cdc3d635e9666bc0,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x744c949f731fa9826,0x1001010121110,[.raw 2 0x1f77757 10 0x1380202020106013102]⟩,⟨2,0x20d5164b3419da896,0x1001010121100,[.raw 2 0x1f7775f 10 0x1380202040131020104]⟩,⟨2,0x9ad82f630eec3abdc,0x110101020001,[.raw 2 0x35ddffd 10 0x1310201380202020106]⟩,⟨2,0x5605052fcfb9209cc,0x1101001210001,[.raw 2 0x177ddfd 12 0x1340223020c06012f020104]⟩,⟨2,0x7056dd3ba223eb2b2,0x1101001210011,[.raw 2 0x177ddf5 12 0x1340223020c020108012f02]⟩,⟨2,0xef68651fa0e4124a,0x101201010001,[.raw 2 0x377ddfd 10 0x13402012f020c020106]⟩,⟨2,0xfd5731a65d87f8874,0x1001010120001,[.raw 2 0x1f777fd 10 0x12d0201370203020106]⟩,⟨2,0xd7f82ae89863889fc,0x1001010120011,[.raw 2 0x1f777f5 10 0x12d0201040137020304]⟩,⟨2,0x173f337a8457e3bcc,0x1002100111100,[.raw 2 0x1fdf55f 12 0x13801370136020108012c02]⟩,⟨2,0xefec7546a0eb7ade4,0x10210101100,[.raw 2 0x3df775f 10 0x12f020134020c020106]⟩,⟨2,0x123df362736823707c,0x1010210101100,[.raw 2 0x1df775f 10 0x12f020c040134020104]⟩,⟨2,0x2ecbbfcd0d9a21de8,0x1010210101110,[.raw 2 0x1df7757 10 0x12f020c020106013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7195.length) := [(0x22b367bd7d1ee38dfac,1,1),(0xfe4152f2b1800a3ae,1,39),(0x6eda9b726784465ddc,1,43),(0x62b0950c868acd88ac,1,50),(0x8f0b7ace7e6aa47be,2,39),(0x15fc72cb26bea45227c,3,12),(0x791dd81921ad104850,3,18),(0x626624009c456fa648,3,33),(0x78a37d7e7516f7a3e8,3,46),(0x1dde8eba4cd1dd7c100,3,49),(0x67af46ceb7547e7998,6,35),(0x119a8fdbf36cc3ce78,6,36),(0x2042b4ab106d557ee9c,12,12),(0x64178528a6e628a558,12,14),(0x969546e23a8aed6d8,12,17),(0x11e3f42b3ad8ae03a1c,12,33),(0x628ccebaa88ad48e64,12,46),(0xa8b143539f294b5758,14,36),(0x62f3ace824e5823cc,14,39),(0x8700a80e1efbb9d8d8,14,44),(0x22b3f97417f2b70504,14,54),(0x20c759ce5d94b6a4c0,15,54),(0x8ae6f3a4928b9eeeea,15,56),(0x26e5e10c76cd254584,16,46),(0x46e9c679e007c4290,16,54),(0x290385d1bba15cfd92,16,56),(0x6e9cf0ae5915df9da,17,54),(0x25a77462bfcedd838,18,46),(0x198bf6600d97db4d4,18,55),(0x2aecb0efa7a7f138c4,19,43),(0x4ce66543d9b32e374,19,54),(0x66b1a51bf9b578e9ec,21,56),(0x94ea82e246e9d7162,22,56),(0x115c54e9ccb3b5b180,23,56),(0x4361c7c53722a796b8,25,35),(0x1e081c24149264186,25,39),(0x2a20b0083f537dbadc,25,46),(0x5408d6a74a753371a2,25,54),(0x5ad7e84a787b4dd0c4,25,56),(0x54da7ba75bd29833f4,26,54),(0xa083555ce376e92e8,29,29),(0x4c56e7ddf89156afe8,29,50),(0x21d003a0ef33cc82ac,29,53),(0x2d85052f46915d755a,30,54),(0xdfb606072c8ea105f0,31,35),(0x8035d42a08c37534a8,31,36),(0x2e18fbfa4797159b4c,31,54),(0x105ae6f7e4e2086248,32,35),(0xa7b34684bed4e45c0,35,39),(0x29e40e497e823372c9c,35,43),(0x237d632f9b62effebfc,35,46),(0x270e740b3911d38728,35,48),(0x1c9f440cb192775581c,35,55),(0xfa97b08eda2bb3fe2,36,39),(0x2bd43fbeb11be0408c,36,46),(0xea439a5bd397ac2030,36,47),(0x73aea3ee60bbb25e96,36,56),(0x9a9dc2816a72faa60,39,43),(0x62e3ca6cc4b49db51,39,46),(0xd1d41f0b16e6ef23b,39,47),(0x40008386c7ebf237,39,51),(0x4dce0227b46174a44,39,55),(0x1ccad66423ebb79d6,40,56),(0x8d4a5faf6769f8897,42,54),(0x3efe32db01400d8c8e,43,48),(0x266f5d4cb3eb7ae4d0,43,50),(0x18a9191cd41cd6c67,43,54),(0x94a4fbfbe193e3e9e0,44,46),(0x695e23a43d38fb838a,44,47),(0x4117c75a1d935bccd4,44,55),(0x2fa80e8ccdd0d6263d,47,47),(0x34f0f137bfc3f0017d,47,56),(0x14f0e9e0906b7f10d6,48,48),(0xb08b11e6e2b5fe174a,49,55),(0x4869a0d1af702c3b2c,50,50),(0x121b983c917658ed127,54,55)]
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
theorem conclusion : AffineWireTree.Solves t7195 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7195

namespace W113Vega13.C00.N7197
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7197
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7197.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,51246,0x1121001010011,[.raw 2 0x177ddf5 8 0x135020c04012f02]⟩,⟨2,0x221d6,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2c224,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x2a314,0x101201010001,[.raw 2 0x377ddfd 10 0x13402012f020c020106]⟩,⟨2,4225,0x101201010011,[.raw 2 0x377ddf5 10 0x134020104012f020c04]⟩,⟨2,25390,0x121001010011,[.raw 2 0x377ddf5 8 0x13502012f020c04]⟩,⟨2,7117,0x110101020100,[.raw 2 0x35ddfdf 10 0x13702012e0222020306]⟩,⟨2,51562,0x110101021100,[.raw 2 0x35ddf5f 10 0x137020304012e022204]⟩,⟨2,5577,0x110101020110,[.raw 2 0x35ddfd7 10 0x137020104012d020304]⟩,⟨2,62301,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0x1a483,0x1001010121001,[.raw 2 0x1f7777d 10 0x12d0203040137020104]⟩,⟨2,1859,0x10210101100,[.raw 2 0x3df775f 10 0x12f020134020c020106]⟩,⟨2,0x20633,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020138020304]⟩,⟨2,14801,0x110101001112,[.raw 2 0x35ddf57 8 0x138020304012d02]⟩,⟨2,42287,0x1010210101100,[.raw 2 0x1df775f 10 0x12f020c040134020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7197.length) := [(11048,0,0),(23984,0,1),(22718,0,2),(22761,0,3),(23089,0,4),(23439,0,5),(22785,0,6),(22875,0,7),(22120,0,8),(22731,0,9),(22307,0,10),(23167,0,11),(23265,0,12),(10661,1,1),(22514,1,2),(22792,1,3),(22725,1,4),(21921,1,5),(22465,1,6),(22611,1,7),(23920,1,8),(22185,1,9),(23255,1,10),(21957,1,11),(23121,1,12),(0x1bf48,1,46),(0x1af5f3,1,48),(11069,2,2),(22821,2,3),(23137,2,4),(22960,2,5),(22829,2,6),(22701,2,7),(22945,2,8),(22157,2,9),(23205,2,10),(22543,2,11),(23211,2,12),(11413,3,3),(22748,3,4),(22791,3,5),(22780,3,6),(22818,3,7),(22816,3,8),(22790,3,9),(22821,3,10),(22802,3,11),(22799,3,12),(0x1bd65,3,19),(5990,3,21),(0x206f7,3,28),(0xb86ce,3,34),(27013,3,40),(0x1c52c9,3,49),(0x48323,3,54),(0x72269,3,57),(11333,4,4),(22425,4,5),(22762,4,6),(22410,4,7),(23038,4,8),(23118,4,9),(22758,4,10),(22752,4,11),(22776,4,12),(11103,5,5),(22716,5,6),(22895,5,7),(23295,5,8),(22873,5,9),(22962,5,10),(22488,5,11),(22447,5,12),(11444,6,6),(22658,6,7),(22851,6,8),(22950,6,9),(23018,6,10),(22766,6,11),(22406,6,12),(11943,7,7),(22488,7,8),(22554,7,9),(22404,7,10),(22858,7,11),(22458,7,12),(11152,8,8),(23000,8,9),(22453,8,10),(23177,8,11),(23126,8,12),(11152,9,9),(23500,9,10),(22512,9,11),(22842,9,12),(11416,10,10),(23136,10,11),(22342,10,12),(11234,11,11),(22614,11,12),(11740,12,12),(0x6accd,13,57),(43402,14,44),(19057,14,52),(64618,14,57),(0x3bae7,20,48),(15681,20,50),(0x18eae,22,48),(13656,22,51),(9145,22,52),(0x8be11,24,35),(0x6dcbb,24,57),(90340,29,43),(0x9a4b9,29,46),(0x8f6f0,29,55),(0x2bd5f,29,57),(0x27454,31,57),(13580,33,39),(0x9c2a4,34,46),(0xa0ec8,34,48),(0x1fd188,35,43),(0x1be57c,35,46),(0x34a52,35,47),(0xeeaa2,35,48),(0xfa7c9,35,52),(0x25460,35,54),(0x10c7a2,35,55),(12320,39,43),(0x2a1cc,39,46),(67792,39,47),(32569,39,55),(6556,39,56),(0x63835,43,43),(0x2c460,43,48),(0x353df,43,50),(0x5d5dc,43,54),(0xc183a,43,56),(0xc28ae,43,57),(36907,44,46),(0x2a25e,44,54),(0x2f1b2,44,57),(0x23eecd,46,51),(0x183ec7,46,53),(0x1151c2,46,54),(0x28644a,46,57),(0x1f096,47,50),(0x91913,47,51),(0xe0218,47,52),(97681,48,48),(57229,48,51),(0x3aaf8,49,51),(0x6d6fb,50,50),(0x86dd5,50,51),(0x47952,51,51),(0x23b8f,51,53),(0x209a8,51,55),(0x13e40d,52,53),(0x119a4f,52,54),(0x244e8,52,55),(0xa92aa,53,53),(0xc5993,54,55),(0xfe67d,55,57),(85506,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1092,![17,3,40,0,-22,-21,-6,-3,6,34,-19,6,-18]),(373,![10,20,9,0,12,-9,-10,-35,17,-2,-5,-8,40]),(341,![27,-40,-7,0,-5,-21,-4,0,25,-12,15,-18,-2]),(608,![17,8,-2,0,-9,-3,-18,40,-2,-22,-35,-2,20])]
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
theorem conclusion : AffineWireTree.Solves t7197 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7197

namespace W113Vega13.C00.N7200
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7200
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7200.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x36e123b69076ff64,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xc399c1bb25c7c38,0x100100120100,[.raw 2 0x37df7df 10 0x13a02012e020a020306]⟩,⟨2,0x165d5dc3ff09ab5c,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x2fc44d2e86ad6c68,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020135020c04]⟩,⟨2,0x4383958458d74924,0x120101010001,[.raw 2 0x37dddfd 10 0x131020139020c020306]⟩,⟨2,0x1512fa981d6c8260,0x120101011001,[.raw 2 0x37ddd7d 10 0x1310203040139020c04]⟩,⟨2,0x106c4b445e8193f8,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013502]⟩,⟨2,0x38edbef8e6dea3d6,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013802]⟩,⟨2,0x2cc1d175fce0c4a,0x101201010011,[.raw 2 0x377ddf5 10 0x134020104012f020c04]⟩,⟨2,0x267c7b24ccb018a,0x1100100120100,[.raw 2 0x17df7df 14 0x13a020c040135012f012e020308]⟩,⟨2,0x9438d1d1247b806,0x102101010001,[.raw 2 0x37dddfd 10 0x134020139020c020306]⟩,⟨2,0xea803eb91f44eb2,0x10110201100,[.raw 2 0x3dd7f5f 12 0x12f0201340223020c020108]⟩,⟨2,0x83b43d3b702cdf0,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0x30a7602a3078ce2,0x1011011021011,[.raw 2 0x1d75f75 10 0x12e020a020306013a02]⟩,⟨2,0x48192a8245952d8,0x110101021100,[.raw 2 0x35ddf5f 10 0x137020304012e022204]⟩,⟨2,0xc39ab9cca800720,0x110101001112,[.raw 2 0x35ddf57 8 0x138020304012d02]⟩,⟨2,0xa8fab0abcd3dbda,0x1001010120001,[.raw 2 0x1f777fd 10 0x12d0201370203020106]⟩,⟨2,0x2f4859ca54867604,0x1001102110000,[.raw 2 0x1f5f5ff 6 0x13202013b02]⟩,⟨2,0x1464dbdabe614bb0,0x1001101210000,[.raw 2 0x1f5ddff 8 0x13202013b022204]⟩,⟨2,0xa977a1201bac5ec,0x1211011001011,[.raw 2 0x1d75f75 10 0x12c020c020306013a02]⟩,⟨2,0xa0d11e447bd4698,0x1021010101110,[.raw 2 0x1f77757 10 0x139020c020306013102]⟩,⟨2,0x262d9fcb76e12c8,0x211011001011,[.raw 2 0x3d75f75 10 0x12c020304013a020c04]⟩,⟨2,0xf4781aa20ce282a,0x110012001111,[.raw 2 0x35f7f55 6 0x13b02013202]⟩,⟨2,0x2c7dca78d886926,0x1001010120011,[.raw 2 0x1f777f5 10 0x12e0222040137020304]⟩,⟨2,0x61147d7874e99c,0x1001010121011,[.raw 2 0x1f77775 10 0x12e0222020306013702]⟩,⟨2,0x212ae410f50f92a,0x110010201111,[.raw 2 0x35f7f55 8 0x13b022204013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7200.length) := [(0x1e18ad3254811658,3,13),(0x591bbcfc35fc88f8,3,31),(0x4a7b6ada240dfc44,3,33),(0x482d696028dce302,3,38),(0x72af1caf165ab0c,3,40),(0x3198ac8bf4d42998,3,41),(0x69cb8739eeb2f566c,12,12),(0x18633eaaac49f9d62,12,52),(0x7353e97f8ed66fdc,12,54),(0x2a9b255934887070,14,14),(0x8b274bb359aa4a,14,39),(0x41d1c658c4071736,16,43),(0x22ac8445ae4772a4,16,48),(0x3faff8bc90b7976c,16,58),(0xfd6343c9b709f12a,18,43),(0x5cab2666b0ed3a56,18,46),(0x13a4bfeb30630cc0,19,43),(0x578bd061f4f00d8e,19,46),(0x966853ac6bf93d40,20,35),(0x21d576b7e8dd8c5a0,24,35),(0x2932220b21673424,25,35),(0x78033221072ed3be,25,43),(0x2b326ac44468fd50,29,46),(0x4ecbd4af62c6174e,29,55),(0x1cc019869d24c10,31,43),(0x341c21aa42a1d2f0,32,58),(0x7157c67c5ac380d2,33,43),(0x5a1fdbe7a73c6510,35,36),(0xfc62f8a79f139f8,35,39),(0xa59021ed51be3f7a,35,46),(0xabc60f667f369e96,35,50),(0x3ff1053bc20502790,35,51),(0x4188344f3b96e5be,35,54),(0x166b419c1c0c972a2,36,47),(0x1d9c6fa13d6d96a26,36,48),(0x17da4ea0e962cfc7e,36,50),(0xf9c7644d38820c98,36,55),(0x30788f83949c6682c,36,57),(0x4c99c11dbaa7697e,36,58),(0x2536354182240,39,39),(0x13db8c729c8e857,39,46),(0x8ca2a4f333d3cca,39,54),(0x1d9a49718504eeba,39,57),(0x15a4d529bbdd3c8,39,59),(0x267dd28e6dde4eb,42,58),(0x13167a450b8dc8f88,43,56),(0x1dfc6ed61294e9b32,44,46),(0xdbcd6a9692e89562,44,55),(0x68cea151d7e36974,46,53),(0x3aed16c563c651e9,46,54),(0x100a9dd374ec40636,46,56),(0x5f2183347ae06570,47,47),(0xb5322c96fab0122e,49,53),(0x1bdc1024c086f64fa,50,50),(0x16b3fa2ab633272d,50,51),(0x65f7d9a50b700cf5,50,58),(0x47d9c275eb077052,51,51),(0x141dead0ce21dddb,52,53),(0x12b11b1a1d4573dba,52,55),(0x151cd649553011cfc,52,57),(0x1040cfdbae3725206,54,57),(0x27b1f618f09bf2d4,54,58),(0xf744503b3e9a7e59,55,56),(0xbda06c822b1b4b8a,56,57),(0x29916523f41fe644,56,58),(0x1067a4e5898d4f1,57,59)]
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
theorem conclusion : AffineWireTree.Solves t7200 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7200

namespace W113Vega13.C00.N7201
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7201
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7201.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 33 → CachedRows.Data := ![⟨2,0x1cd440a399fedee57112,0x200100110100,[.raw 2 0x3fdf5df 10 0x13a02012c020c020306]⟩,⟨2,0x2c860036b9b9d702a5a0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xc7eaf85958f019fb6b8,0x100100120100,[.raw 2 0x37df7df 10 0x13a02012e020a020306]⟩,⟨2,0x3ab81640aec3750008c,0x100100210100,[.raw 2 0x37dfddf 20 0x13a02013b0138012f012e012c0223020c040310]⟩,⟨2,0x1784a7ad8c6c65567e,0x1001210110000,[.raw 2 0x1f775ff 10 0x13b0207040138020304]⟩,⟨2,0x937af203ae2697e60efa,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020138020304]⟩,⟨2,0x5c4b26869a7983ca8b8,0x1101001210011,[.raw 2 0x177ddf5 12 0x1340223020c020108012f02]⟩,⟨2,0x6d6143f027f27b8fbc58,0x1001200110000,[.raw 2 0x1f7f5ff 22 0x13b02012a01290128012701261421461f141a01af11]⟩,⟨2,0x4df4567e60de85c1cd9a,0x1002100111000,[.raw 2 0x1fdf57f 21 0x13b02030405390533052c0221021f0211040e0f0f]⟩,⟨2,0xcbe8c8182e11c2bc81fa,0x1001100210000,[.raw 2 0x1f5fdff 23 0x13b02012a022802982314212e1f141e141a0a0e01a511]⟩,⟨2,0x9a7e126b83ee125f272,0x1101001210001,[.raw 2 0x177ddfd 12 0x1340223020c06012f020104]⟩,⟨2,0x53f1da43e20360f6ca54,0x100200110100,[.raw 2 0x37ff5df 18 0x13a02013b0138012f012e012c020c04030e]⟩,⟨2,0x19e7ac8e5e5d7edbc24,0x110101020110,[.raw 2 0x35ddfd7 10 0x137020104012d020304]⟩,⟨2,0x365c2572726efeb8718a,0x120101010001,[.raw 2 0x37dddfd 10 0x131020139020c020306]⟩,⟨2,0xde4d270df9854ab2fe,0x101001210011,[.raw 2 0x377ddf5 12 0x1340223020106012f020c04]⟩,⟨2,0xa2be206dada2c365bb0,0x101201010011,[.raw 2 0x377ddf5 10 0x134020104012f020c04]⟩,⟨2,0x197d7389e71d1d81d336,0x1001010120011,[.raw 2 0x1f777f5 10 0x12e0222040137020304]⟩,⟨2,0x1be6e7dc5210cf9cb20a,0x1001010121011,[.raw 2 0x1f77775 10 0x12e0222020306013702]⟩,⟨2,0x485e9d486a8c3e1a173c,0x1001010120110,[.raw 2 0x1f777d7 14 0x139012e012b020c080131020304]⟩,⟨2,0x4165b629aec840fd372c,0x110101020100,[.raw 2 0x35ddfdf 10 0x13702012e0222020306]⟩,⟨2,0x5a1238d5d24cbc5c77c8,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020135020c04]⟩,⟨2,0xaa72b7c512cd87ab1c0,0x110120100100,[.raw 2 0x35df7df 14 0x13a012f012c020c08012e020304]⟩,⟨2,0x3a8a3396267fcd0f130,0x100101210001,[.raw 2 0x37dddfd 14 0x13402240223060139020c020306]⟩,⟨2,0x31237b22ffe08cb2572e,0x110101001112,[.raw 2 0x35ddf57 8 0x138020304012d02]⟩,⟨2,0x29e6e2a36dfcbdad33a2,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x12e02012f020b04]⟩,⟨2,0x2afdd6b2c2347030038e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x799484fc2540a08869c,0x12010101110,[.raw 2 0x3df7757 10 0x1390203040134020c04]⟩,⟨2,0x20e0d188e30d21c4dd8,0x110110200100,[.raw 2 0x35d7fdf 20 0x13a012f012c020c08013b0138012e022304030a]⟩,⟨2,0x17a489465ce686e4b59e,0x10110201110,[.raw 2 0x3dd7f57 12 0x12f02010401340223020c06]⟩,⟨2,0xe0f4340a4ad4eac616a,0x1010210100110,[.raw 2 0x1df77d7 12 0x1390224020c060134020304]⟩,⟨2,0x6ac823c461e4f434ff4,0x112011000111,[.raw 2 0x35f5fd5 21 0x5390533052c0221021f0211040e0f0f013b020304]⟩,⟨2,0x41203f1c5d525aa3914,0x1011211000011,[.raw 2 0x1d75ff5 18 0x13b0138012f012e012c020c02030e012b02]⟩,⟨2,0xbac4578366c37af340c,0x110011200111,[.raw 2 0x35f5fd5 37 0x2ac3a193819331931012a042907b62301f01f0a1e0a1978150a10460d058a1b013b020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7201.length) := [(0xcb5f1315b5d4937f5f36,3,38),(0x385fda9f9716df167864,3,40),(0x134b9986bb3010e21f46,3,41),(0x7ccd9d0b0c320e80812c,13,14),(0xe61f0275130893089a0,13,22),(0xd96ba7d27f577d8d35c4,14,14),(0x39be2095da80a932d6c0,14,16),(0x12a67e1471724be7dba,14,39),(0x2c077d643664ac4c05d0,16,16),(0x3349bcbf18b04e61bd84,16,24),(0x49e10f0c2b3667118820,16,26),(0x4f9c2f77c8542d89ac,16,31),(0x785f5d18db8a466dc3b6,18,43),(0x189e0c6b11dd4fd25606,18,46),(0x1086be10252dca1b04e6e,19,46),(0x2ddb5a03779fd86358a2,21,59),(0x102a177aa8c4a0e9a5ef6,22,46),(0x37d100e28da1462eba6dc,24,35),(0x4887bbd47a2892dc61bc,25,25),(0x6e2603db4798c17aa9c,25,26),(0xb5ee65a14dacc99981ca,25,51),(0x1474302df743ad5c477f4,26,35),(0x6135ebc634226f4f9fac,27,35),(0x9be8f9d765ed7c57ea92,28,46),(0xd514e9ef5577ff317a0,28,59),(0x773a6531225efa402d24,29,49),(0x1326adab4030d4a9f920,29,50),(0x44749f27c193082c2536,29,55),(0x4bbf55328d6df8100c74,30,31),(0xb0ac9c07316dcb34a9f2,30,47),(0xb1500eaf5a9b7afa2fa,30,51),(0x4c08b5d76c8b6d6f5d0,31,47),(0x29ad3e6fe46dc5de9d82,32,49),(0x1458a182bd93bd8a0a602,32,56),(0x6a608ec081ca7bcadad2,32,59),(0x458623d56a78995f069c,33,33),(0x77286839d248b876aa4a,35,38),(0x2fdaff32932240ba35f4,35,40),(0xb2bd0bcbd959ba40eb4,35,41),(0x347887eb2f541a77b89c,35,42),(0x183c2bf4b41e29828f7a,38,49),(0x189fade22ee1e61a176c,38,56),(0x44f1b4d7ecb2bbcb35a1,38,59),(0x305167845b9afbf058b6,39,46),(0x14fc6c0ddf52b2de6981,39,57),(0x21840f129041ddb55f0,39,58),(0x3f308a0738608d5e226,39,59),(0x1e826915496a86d67c10,40,49),(0x1b3aa029ea06aa741e6e,41,46),(0x44557bee13d502cb3aa,41,47),(0x2de4bbd500a213c31acb,42,43),(0x13bc74857f1015d63303,42,46),(0x327f877984709cd1c59d,42,47),(0x48fe7d0b3361ffe019b,42,55),(0x114dc0bd81ec5a944f10,42,57),(0xdd8ab6afd5f4d54151b,42,58),(0x180da15ab8e8ede952630,47,47),(0x1bb4824b66284b371771,51,51)]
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
theorem conclusion : AffineWireTree.Solves t7201 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7201

namespace W113Vega13.C00.N7203
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7203
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7203.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0xd5258fb9d56df1e3ac,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x22424092040cd94fe8,0x100200111100,[.raw 2 0x37ff55f 14 0x12b02013a013901340224020c0a]⟩,⟨2,0x1396b84f8105032b340,0x120101010001,[.raw 2 0x37dddfd 10 0x131020139020c020306]⟩,⟨2,0xa086a5515d8adad18e,0x120101011001,[.raw 2 0x37ddd7d 10 0x1310203040139020c04]⟩,⟨2,0x1a04b9d261784595f4,0x1101001210011,[.raw 2 0x177ddf5 12 0x1340223020c020108012f02]⟩,⟨2,0x4e2f8fce58a0d52606,0x120100110100,[.raw 2 0x37df5df 8 0x137022204013a02]⟩,⟨2,0xfa7f1b6aa4e98a6f42,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020135020c04]⟩,⟨2,0xa7e684cd83174fcff2,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x3ae9af41a2c0a64fc4,0x10110201100,[.raw 2 0x3dd7f5f 12 0x12f0201340223020c020108]⟩,⟨2,0x27f587c401a98e6ca,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x4d32eaaee2d273df54,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013502]⟩,⟨2,0x2ed5dfcb272485b2ee,0x1011011200011,[.raw 2 0x1d75ff5 31 0x7d3a1939193832323231192f032a02290196231e1914160a1001e119012b02]⟩,⟨2,0x1d854dd5dd005ca62a,0x1100100121100,[.raw 2 0x17df75f 12 0x12b020c040135012f012e06]⟩,⟨2,0x40ae8052539870628c,0x110101001112,[.raw 2 0x35ddf57 8 0x138020304012d02]⟩,⟨2,0xf045e76d4391382f6,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0x312c5d476b28d36c5c,0x102101010001,[.raw 2 0x37dddfd 10 0x134020139020c020306]⟩,⟨2,0x12a85f74b18d2724a0,0x110101021100,[.raw 2 0x35ddf5f 10 0x137020304012e022204]⟩,⟨2,0x33b25046070ecb6b48,0x1001010120001,[.raw 2 0x1f777fd 10 0x12d0201370203020106]⟩,⟨2,0x124f97a929cc6a33ca2,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013802]⟩,⟨2,0x6020947c54f24e9370,0x1001101210000,[.raw 2 0x1f5ddff 10 0x13202013b0222020306]⟩,⟨2,0xf034dc0d9a3de37d96,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13202013b020304]⟩,⟨2,0x29b2c157300cde5cce,0x1021010101110,[.raw 2 0x1f77757 10 0x139020c020306013102]⟩,⟨2,0x2a74da9e466cf3fed8,0x1012011001011,[.raw 2 0x1df5f75 12 0x13a0201390134012b020c08]⟩,⟨2,0xb5d3a188793b97ef4,0x1021011001011,[.raw 2 0x1f75f75 8 0x13a020137022204]⟩,⟨2,0x9845b1e956313d132,0x110010200111,[.raw 2 0x35f7fd5 8 0x13b022204013002]⟩,⟨2,0x34228b7910bfa0b160,0x110012000111,[.raw 2 0x35f7fd5 6 0x13b02013002]⟩,⟨2,0x227ca90d96e97882da,0x110012001111,[.raw 2 0x35f7f55 8 0x13b020304013202]⟩,⟨2,0x22cde4f02e62d7348c,0x1001010120011,[.raw 2 0x1f777f5 10 0x12e0222040137020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7203.length) := [(0x18a59bbe93119c77f2,1,55),(0x17618c3e1f263b2a2ec,3,13),(0x1d685be9118aee568dbc,12,12),(0x756d21c9413206a5572,12,52),(0x41ed6fe011ff037c46e,12,54),(0x15d6f6e216bedb782e6,13,58),(0xfa5bfd5927a45e41bc,14,14),(0x3fb2bfb1fc3568fb06,15,43),(0x30c8d6594b7589ee34,16,43),(0x954573ff6875089ebe,16,46),(0x42b401ed533f594020,16,48),(0x1893884cd1616382b42,18,46),(0x6888f48b6bcb7e37ab0,19,43),(0x1d1518488eef2802358,19,46),(0x2e0cbb59b5d242b8e74,20,35),(0x99a923627dd8a3c5d38,24,35),(0x9bc8af9e594f7d66,24,39),(0x22efe6eee5a66545fe,26,58),(0x94be04d710bd10c79e,29,46),(0x1d9eb78719d84a72498,29,55),(0x284f6b0975a984cfa82,29,58),(0xc2857306f79556f924,31,43),(0x2f9b9fbd2e32f504190,33,43),(0x67150a712b6d783828,35,39),(0x88436e49a89ee67a68c,35,46),(0x40a21845f51394d40a2,35,50),(0x1532525c49dbc875b24e,35,51),(0x1a3ed30104900dfdc68,35,54),(0x5c53383110cc8de708a,36,47),(0xdf2f35fca4fb49fb718,36,48),(0x4d6d1671759c4b5b384,36,50),(0x4e93b577f2c223c404e,36,55),(0x11e693bc3853aafd4214,36,57),(0xa763c525108442b5ce,38,43),(0x78d4524f9ff933c264,38,58),(0x50a7758f40b8bab8,39,39),(0x2b7fc3cda9029e6a0,39,46),(0x116fb8718d1b6e93a,39,47),(0x3401f5101d2f1ba0b2,39,54),(0x9d880e4015cc47d0eb,39,57),(0xd26cf7464b607c3db,39,58),(0x1adc7beed468abe25,39,59),(0x5bd5b6deb57d58fd53,40,43),(0x21d5eedba7356bc474,40,58),(0x6ea5949b08d7fc867,41,43),(0x146371a59336f8bc3f,42,43),(0x9c71b8b7835d58eb3f4,44,46),(0x42f48395c734123a32d,44,55),(0x2a5cd1f65d788278f30,46,53),(0x2159b99bec790807092,46,54),(0x4ca395c3db98a605924,46,56),(0x242f17af01829fdf5bf,47,47),(0xaa9d556e472895e3e2,48,48),(0x2c55e1c1d14c78e6085,49,53),(0x7ca1c7ac13562d4a8c0,50,50),(0x856287cff137c0663e,50,51),(0x1887e8341026e5699af,51,51),(0xac256c2d3982ed27cd,52,53),(0x60e22ad9a9b668cddb5,52,55),(0x6f42c4a4ec94bfa134f,52,57),(0x5a75384a43d7ead1729,54,57),(0x517b37d9b615a851d59,55,56),(0x328027c4536ef81f609,56,57),(0x979c661cfdf2cacf36,57,59)]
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
theorem conclusion : AffineWireTree.Solves t7203 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7203

namespace W113Vega13.C00.N7204
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7204
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7204.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x361916cae2fe8b3a7cd42a2,0x100200111100,[.raw 2 0x37ff55f 29 0x12b022d3b1e3a05390a3805311e2f232e0a2c012a4624081d0e0e4119]⟩,⟨2,0x8d501f00218820de7e51864,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x87f6d4d42810b9cfe725ed2,0x100100121100,[.raw 2 0x37df75f 29 0x12b020a3b0a3a05390f370531052f0f2e0a24022104190616080d2319]⟩,⟨2,0x14568833252ebfcd114b798c,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020138020304]⟩,⟨2,0x6a63f212141f79ce2b91c2,0x1010111002,[.raw 2 0x3f7757f 10 0x1330203040138020c04]⟩,⟨2,0x65bface732744dc7d14b6f8,0x1002100111000,[.raw 2 0x1fdf57f 19 0x13b0205390533052c0221021f0211040e0f0f]⟩,⟨2,0xc58d1cc53a49332caef53e,0x1001200111000,[.raw 2 0x1f7f57f 29 0x13b0201af3802933701af3301af2e0b2a042901dc1f281a461005d513]⟩,⟨2,0xf6652e3434e432a433b1648,0x1001100211000,[.raw 2 0x1f5fd7f 21 0x13b020a3805331423021f021e0219020f020e0f11]⟩,⟨2,0x3845327b5a02d56f541b8f2,0x1001010120001,[.raw 2 0x1f777fd 10 0x12d0201370203020106]⟩,⟨2,0x4507634a9308127debbd45,0x1101201010011,[.raw 2 0x177ddf5 10 0x134020c020106012f02]⟩,⟨2,0x1d02e5bfff3e9449574e36c,0x120101010001,[.raw 2 0x37dddfd 10 0x131020139020c020306]⟩,⟨2,0xb6ca4b354d454209712327,0x101201010011,[.raw 2 0x377ddf5 10 0x134020104012f020c04]⟩,⟨2,0x130584c724c8e5a79689b00,0x110101021001,[.raw 2 0x35ddf7d 14 0x1310203040139012e012b020c08]⟩,⟨2,0xe6d8932bbc01278a1050e8,0x101001210001,[.raw 2 0x377ddfd 12 0x134022304012f020c020106]⟩,⟨2,0x246fca32d7984f1ed00274e,0x101001210011,[.raw 2 0x377ddf5 12 0x1340223020106012f020c04]⟩,⟨2,0x2c70691b746458eab80e830,0x110101020100,[.raw 2 0x35ddfdf 10 0x13702012e0222020306]⟩,⟨2,0x9845683b351e2ea218e4da,0x110101021100,[.raw 2 0x35ddf5f 10 0x137020304012e022204]⟩,⟨2,0x67827a97346d76dea91319,0x101201010001,[.raw 2 0x377ddfd 10 0x13402012f020c020106]⟩,⟨2,0x150876771cbae91abe526e9,0x1101201010001,[.raw 2 0x177ddfd 10 0x134020c04012f020104]⟩,⟨2,0x328fbb60b7a0900d56b5570,0x10110201100,[.raw 2 0x3dd7f5f 12 0x12f0201340223020c020108]⟩,⟨2,0x48f69b983d68e59e8140ffa,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020135020c04]⟩,⟨2,0x359f9b3d9a247e9fd760128,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x12e02012f020b04]⟩,⟨2,0xa9c36071ac69feb61e13fa,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x4cf9674d9f7d88b83e8fda8,0x1001010120110,[.raw 2 0x1f777d7 14 0x139012e012b020c080131020304]⟩,⟨2,0x23fd6d358a9c1eabbe8857c,0x1021010100110,[.raw 2 0x1f777d7 10 0x139020c040131020304]⟩,⟨2,0x2b1aae1e35de45917c8a9c0,0x12010101110,[.raw 2 0x3df7757 10 0x1390203040134020c04]⟩,⟨2,0x1bbcdafd329f092b248e99c,0x110011200111,[.raw 2 0x35f5fd5 21 0xa3805331423021f021e0219020f020e0f11013b02]⟩,⟨2,0x10a693f52be9e4ad3d389c6,0x112011000111,[.raw 2 0x35f5fd5 19 0x5390533052c0221021f0211040e0f0f013b02]⟩,⟨2,0x1555bec7c950c70776b523e,0x1010210100110,[.raw 2 0x1df77d7 12 0x1390224020c060134020304]⟩,⟨2,0x97077af47711c8dffe5d46,0x1001010120011,[.raw 2 0x1f777f5 10 0x12e0222040137020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7204.length) := [(0x1c0b86393fffa364c5381fb4,12,33),(0xa5eb68cfdac9bac5258a778,13,58),(0x1691dce9c9ad03b6b786d8bc,14,14),(0x7037bc2a49aa5e9ae13a144,14,16),(0x79127341b14bf400f905ec,14,31),(0xd26286df1fca010ce218b0,14,39),(0xb3650463a94e8aaa1acc278,14,44),(0xaef750915d9d3d01b305f8,15,16),(0xb6dfd3bf217de7d5779aa8,15,43),(0x2c5eaa09fbaeddce5e260f4,15,54),(0x4356625e6cf22cddd0ea7ec,15,58),(0x2a13b6a7931f332b04b4cc,16,16),(0x64c37fa21edb310f9e9b4c4,16,24),(0x7e2120b1acc9fb79414d5a0,16,26),(0x7e812070f81292f1c990c74,17,43),(0x96d01927358bc8a037c3a10,18,43),(0x13bd0c74c56b29e1c2fab0fe,18,46),(0x5dd0abe923eb05ab3427814,18,55),(0x5f7548cb4cd465bb5b408fe,19,43),(0x1d9a87cf07e5c4ee13cc58cc,19,46),(0x8964952ac8cbd8e819205fe,22,46),(0x44a1ce2cc105e2c88e875744,24,35),(0x72b5391d0618414e3503f28,24,54),(0x740b7b48a32e22637a3e674,25,25),(0xdac50183bdb553709ead0f2,25,51),(0x108e85f4f47041e198f3ea0a,25,54),(0x522ef558f121d5e18682ec2,25,57),(0x1d4a609a715f8295f0679bac,26,35),(0x36679d700887c0b93ef8a90,26,59),(0xe1cbb40a14b1e47c5e11bce,28,46),(0x39e6855ee19154aa9743ea0,29,53),(0x1b22d423b056df5ac03daf22,29,55),(0x87164b4a52031c01ba99d58,32,54),(0x60ce989a36551dc5c2cacf4,33,33),(0x5f725135bcd2b8f740db6e,33,58),(0xe4407ddaa695b9ac0f28044,35,38),(0x23901dea7b81b32a6eb60ee,35,41),(0x37b2bd557a787851f0b6814,36,38),(0x62e5fe24b963d89301f72c4,36,39),(0xa53891c693895b89d314c6,38,49),(0xc13de0fb58252354274eb4,38,54),(0xf9947e8e9029f4d602d2e1,38,56),(0x3a945b7fed02fdfbad78cfd,38,59),(0x53c0439f0b16550ffce8d,39,39),(0x4199904942dd739a2d35605,39,46),(0x18a678b99e99445fe08576b,39,47),(0xb4b7b219a163b2c76176a7,39,55),(0x17ba2868c8ef25094d97351,39,57),(0x21391cc0cf6900aab58e915,40,49),(0xc0fd49aa22ec0986f4e902,40,58),(0x18311b1fbeb9a27659b8b14,41,58),(0x138f0d274a93e212aaf1f2d,41,59),(0x68c9ad9cf7baa22add79516,42,43),(0x2084b7d3be17456919be2c1,42,46),(0x18559f42e7a067214fc77a4,42,47),(0x2677ab25ef52a8041e3b341,42,51),(0x1d004f4977d38f7a3da27bd,42,57),(0x34aeda4ffdc8d73962da4e76,47,47),(0x27893072c44d5fc314826efe,50,57),(0x98d10063308480343f2dc64,51,51),(0x4c3f6076bb760d53aed22aa,51,57),(0x1fc2ce2fbbd5db4ec063f40,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t7204 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7204

namespace W113Vega13.C00.N7205
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7205
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7205.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3f986,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,48417,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,79347,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,72766,0x1101001210011,[.raw 2 0x177ddf5 12 0x1340223020c020108012f02]⟩,⟨2,34775,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0x27c1c,0x110101010002,[.raw 2 0x35dddff 8 0x131020137020204]⟩,⟨2,9331,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x1f1fa,0x1001010101112,[.raw 2 0x1f77757 8 0x137020204013102]⟩,⟨2,22302,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,37165,0x121001010011,[.raw 2 0x377ddf5 8 0x13502012f020c04]⟩,⟨2,0x21f54,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,1992,0x1001010101012,[.raw 2 0x1f77777 8 0x137020131020204]⟩,⟨2,4001,0x1101001210001,[.raw 2 0x177ddfd 12 0x1340223020c06012f020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7205.length) := [(2999,0,0),(5868,0,1),(5446,0,2),(6122,0,3),(6149,0,4),(6711,0,5),(5636,0,6),(5119,0,7),(5033,0,8),(5554,0,9),(6577,0,10),(5343,0,11),(6370,0,12),(2924,1,1),(5684,1,2),(6034,1,3),(6139,1,4),(6099,1,5),(5718,1,6),(5741,1,7),(5597,1,8),(5726,1,9),(5855,1,10),(5921,1,11),(5890,1,12),(0x5919c,1,35),(2196,2,2),(5772,2,3),(6259,2,4),(6041,2,5),(5036,2,6),(6159,2,7),(5765,2,8),(5314,2,9),(7167,2,10),(5831,2,11),(6848,2,12),(0x359c80,2,55),(0x208403,3,3),(6883,3,4),(6656,3,5),(5624,3,6),(5495,3,7),(5002,3,8),(5544,3,9),(4989,3,10),(6145,3,11),(5410,3,12),(0x3c366,3,13),(0x816ba,3,14),(60883,3,35),(9376,3,38),(0x7b292,3,44),(0x1c8371,3,45),(0x11f2ef,3,49),(0x6677d,3,51),(0x56add,3,52),(3389,4,4),(6960,4,5),(6061,4,6),(5186,4,7),(4783,4,8),(5864,4,9),(4498,4,10),(5972,4,11),(4871,4,12),(2898,5,5),(4936,5,6),(5654,5,7),(5376,5,8),(5055,5,9),(4758,5,10),(7006,5,11),(5964,5,12),(2579,6,6),(6832,6,7),(6655,6,8),(5555,6,9),(6089,6,10),(6533,6,11),(6283,6,12),(0xe6500,6,20),(0x11d6e5,6,33),(0xb93f7,6,43),(3170,7,7),(6346,7,8),(6833,7,9),(5742,7,10),(5558,7,11),(4950,7,12),(3336,8,8),(6747,8,9),(6878,8,10),(5240,8,11),(5705,8,12),(2887,9,9),(5815,9,10),(6297,9,11),(5889,9,12),(3104,10,10),(5656,10,11),(6723,10,12),(2532,11,11),(5087,11,12),(3328,12,12),(0x60a1f,12,33),(0xd65ba,12,43),(0x341e68,12,46),(0x167cf6,12,55),(53450,13,46),(63711,19,43),(0x2cc04,20,55),(0x172b5b,24,36),(85784,24,50),(0xade14,24,55),(4093,26,39),(0x1ed73,29,36),(0x313d7,29,52),(0x74b8e,32,43),(0x31b8b,32,54),(49074,32,55),(0x6eb1e,33,36),(24127,33,39),(19316,33,47),(95179,33,52),(0x7d7a5,33,55),(0x988fb,35,43),(0x12ebde,35,46),(17429,35,47),(0x6fc13,35,48),(0x1e726f,35,54),(0x158246,36,43),(0x1332c7,36,49),(0x2fae19,36,53),(909,39,43),(58961,39,46),(10195,39,51),(7229,39,54),(17663,40,46),(9367,42,43),(0xae831,43,49),(0xf1c88,43,50),(0x45039,43,54),(0xdcb7d,45,46),(0xc2953,46,49),(0x2fa51,46,50),(0x19a10e,46,52),(0x14ff07,46,53),(0x8616a,46,55),(0x35c2e,47,47),(0x725ec,47,49),(0xb65a2,47,50),(0x81252,47,51),(42391,47,52),(0x19b62,47,53),(0x1b391,47,54),(75474,48,51),(0x1a6c2,49,52),(0x67797,50,50),(0x4b206,50,54),(0x165b64,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(329,![5,4,40,-1,-20,14,31,-20,-9,18,-15,-20,-20]),(34,![38,6,23,1,-3,5,-18,-29,-9,-32,5,-6,40]),(454,![11,0,24,-5,-12,-40,-4,8,16,9,-10,32,0]),(21817,![1,-1,-4,0,1,0,-2,0,2,-1,1,0,1]),(1584,![8,-7,-40,2,13,-3,-17,-4,17,-12,14,-2,8]),(896,![40,7,28,-1,-1,-13,-19,-10,11,-33,-20,7,28]),(1751,![6,6,-9,31,40,34,-9,-14,-34,-12,-32,8,-19])]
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
theorem conclusion : AffineWireTree.Solves t7205 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7205

namespace W113Vega13.C00.N7208
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7208
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7208.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2c7a31206930d8afafe,0x100100121100,[.raw 2 0x37df75f 27 0x12b0205380a360a320f31142e022102180a160214020e020d1e17]⟩,⟨2,0x2642142893f81cca394,0x110101021100,[.raw 2 0x35ddf5f 10 0x138020204012d020104]⟩,⟨2,0x20dd946f6b383829f80,0x110101021000,[.raw 2 0x35ddf7f 10 0x13802012d0202020106]⟩,⟨2,0x96dfd0dfbc73a42ac0,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201370132012c06]⟩,⟨2,0x95811165d1c7293034,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13202013702]⟩,⟨2,0x12f5ce74c05eb14d960,0x1001201110000,[.raw 2 0x1f7d5ff 12 0x1320201370134012f020108]⟩,⟨2,0x175b00e4d6f772ebb7a,0x1001101210000,[.raw 2 0x1f5ddff 21 0x1320205370533052b1423041f021d021602100f11]⟩,⟨2,0x18c04154587e4f40896,0x2110010001111,[.raw 2 0x35f7f55 6 0x13702013202]⟩,⟨2,0x263a2a8a83f1f19145c,0x1001010120111,[.raw 2 0x1f777d5 10 0x12d0202020106013802]⟩,⟨2,0x1aaae28a6adc4075f12,0x1001010120001,[.raw 2 0x1f777fd 10 0x12d0201380202020106]⟩,⟨2,0x136e6314c5778b427cc,0x1020110001,[.raw 2 0x3f7f5fd 29 0x133024b3801af3701af2e0e27012602de2428211e201e181e0e02de15]⟩,⟨2,0x25329db290e1280b26a,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b02053805370f320f2c14240a230219061602151413]⟩,⟨2,0x5193ef78ccf12ad772c,0x101201010001,[.raw 2 0x377ddfd 12 0x1340201370132012f020108]⟩,⟨2,0x72022ba764b278881e,0x1101201010011,[.raw 2 0x177ddf5 12 0x13701340132020108012f02]⟩,⟨2,0x5bfb40f143b68b012c,0x10210101100,[.raw 2 0x3df775f 12 0x12f02013701340132020108]⟩,⟨2,0x272da50e3d31980e06,0x10120101100,[.raw 2 0x3ddf75f 31 0x12f0219370a3605351434232e0a2d142b0127041902130212020e020d321b]⟩,⟨2,0xc65085f41a53becc48,0x10110201100,[.raw 2 0x3dd7f5f 14 0x12f02013701340132022302010a]⟩,⟨2,0xedc944caa03cc4fc4,0x1110121001110,[.raw 2 0x15ddf57 29 0x4b3801af3701af2e0e27012602de2428211e201e181e0e02de15013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7208.length) := [(0x52545eeba8ae13c7f3c,1,1),(0x1767a4b270330869524,1,33),(0x385771912cc064fef7c,2,31),(0x3f61bdefc8206779862,2,39),(0x23186cd18d62c010138,3,14),(0x173c4bbc0a1a98db4350,3,24),(0x2a8b0a1f725303723560,3,29),(0x536d97df73f4fad3393e,3,45),(0x2124c56a648f060dbe6,3,54),(0x2c54c58c85ff3cf6038,6,29),(0x1242af6a9433533488aa,12,56),(0x1812c39b5ce08d9f840,14,22),(0x1ab9a6357f315bf4a22,14,47),(0x5d2a7a9181eff2c5826,14,51),(0x72ee8a4184929abfcc8,14,52),(0x90b104a741ed7cb9214,16,36),(0xd94c8a8e3e54d0c790,18,43),(0xc73d6b7dcb6743a42e,18,51),(0x3cedc01b7c20b96066,18,55),(0xacfebf7e94ea7e13e6,18,56),(0x21c9e7d60c1cb4f345e,19,43),(0x100ee85cc5caa1c3fb78,19,46),(0x13b54cadab0e6782544,20,25),(0xc93e0ea735609b591fc,20,35),(0x8ce55376bafe1a6ce34,20,36),(0x5d60816b57fdb87688c,21,36),(0x309cf87b21d5e39170,21,47),(0x221902000282a17004,22,39),(0x27483495a8eac9bfc52,22,43),(0x28f24902d478723b1f2,22,46),(0x40f65319f43ca92451c,22,52),(0x2f764401499dedc1fce,22,54),(0x12781d5765baa20bdbfc,22,56),(0x1fbb2e91d9a37bfa5c6,23,51),(0x19250ec6fbbf902d5dc,24,25),(0xeadc8453fdb14f06178,24,35),(0xbae4e760beb23c5c34c,24,36),(0x31487c88ce03df54936,24,48),(0x4c47daf854bf2253e2e,25,55),(0x47f1d52bc2fb0da1e04,26,55),(0x3e6e0e2cc3b572f6694,29,35),(0xaf3fcd4b7468f87e0,33,39),(0xafcd2068dfda6fde8,33,42),(0xd51050a0154e3f67ace,33,52),(0x1c589806e8a179cee2,34,56),(0xdb2fe2f6640657e2634,35,54),(0xf6385cee9054d4d5fbe,35,56),(0x193c03c9a737f4e33d70,36,36),(0xa31c5b6b915def03970,36,50),(0x38fd272fde60b112e1ac,36,54),(0x134df97d24471ad667f,39,46),(0x4f5232f78c29917513,39,47),(0x93e11bc9e01f80d90,39,50),(0x14c5140981e360c11d,39,54),(0xb8673e9e2f816e2a3c,39,56),(0x97c600142367f3abc7,40,56),(0x90fc18c2ada10fe189,42,43),(0x203f8843339f000c3a7f,43,43),(0x13275300bb5dc7d752d0,43,55),(0x122fb77cbfcd01d54b21,45,52),(0x12e1d66639a947fef1e,46,46),(0x22b5f63843d325829bad,46,51),(0x1d013be656c608ee82b,46,52),(0xa71fb34aa1725fc610a,47,47),(0x360193b64a8c3b2c298,48,50),(0x127dcee8854d85a77ce6,49,52),(0x10b4aac289ab1c16f10b,49,56),(0x9f3240d209e6f54955,50,50),(0xc5fbbf48435ccb57ec9,51,51),(0x476677875fc1afbd650,52,52),(0xa6af3b0fe108c40cfd6,53,56),(0x1d489a59eaf5f6cfb698,55,55),(0x5b09f35756cca4105fa,55,56),(0x101886dbe2374ab3c7d6,56,56)]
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
theorem conclusion : AffineWireTree.Solves t7208 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7208

namespace W113Vega13.C00.N7210
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7210.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xe64c62bff5f78f7190,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4eb21e0e5cfa7323d2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1334ab7f4a6fcb3e7fc,0x110101010002,[.raw 2 0x35dddff 8 0x131020138020304]⟩,⟨2,0x27f9d874bff92aca72,0x110101011002,[.raw 2 0x35ddd7f 8 0x131020304013802]⟩,⟨2,0xd709b61da798c5dca,0x100100121100,[.raw 2 0x37df75f 21 0x12b020539053605320a310f2e06160214020d1411]⟩,⟨2,0x1156398ac5f3f1a55a2,0x101201010001,[.raw 2 0x377ddfd 10 0x13402012f020c020106]⟩,⟨2,0x4d3eaa986c1f6bcec,0x1001010100112,[.raw 2 0x1f777d7 8 0x138020131020304]⟩,⟨2,0xd767bb5cd11093ce86,0x1001010101112,[.raw 2 0x1f77757 8 0x138020304013102]⟩,⟨2,0x24eb595ccd4ca69050,0x201101110000,[.raw 2 0x3f5d5ff 30 0x19365534283341320531412b04270a245a23021e0e1d0213019b19013702]⟩,⟨2,0xcb65f8058891cdd422,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13202013702]⟩,⟨2,0xc7502f1202fb4fcfe,0x1001201110000,[.raw 2 0x1f7d5ff 12 0x1320201370134012f020108]⟩,⟨2,0xb46055677781a7ffd4,0x110101021100,[.raw 2 0x35ddf5f 8 0x13902012e022204]⟩,⟨2,0x9a344ed781251c3d7e,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020139020104]⟩,⟨2,0xc75e1605fcb06b25e4,0x110210001111,[.raw 2 0x35f7f55 12 0x1370134012f020108013202]⟩,⟨2,0x286174a3f414ed8b3c,0x2110010001111,[.raw 2 0x35f7f55 6 0x13702013202]⟩,⟨2,0x61c5caa28b397b920c,0x1210010001111,[.raw 2 0x1df7f55 30 0x1370219365534283341320531412b04270a245a23021e0e1d0213019b19]⟩,⟨2,0x26b4a06cf745758aa,0x1101021010011,[.raw 2 0x177ddf5 27 0x193705361934232e052d142b01270a2304190213060d3217012f02]⟩,⟨2,0x3c936e9c40590d4bbe,0x1020110001,[.raw 2 0x3f7f5fd 19 0x1330219393237322e0427012664240a21640f]⟩,⟨2,0x61463f8ff104bbe538,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020135020c04]⟩,⟨2,0x5db0bb3ec51647042,0x1121001010011,[.raw 2 0x177ddf5 8 0x135020c04012f02]⟩,⟨2,0x185edd210ce3d06400,0x1001010100211,[.raw 2 0x1f777f5 6 0x13802013902]⟩,⟨2,0x21705e04107d4cc33c,0x1001010120011,[.raw 2 0x1f777f5 8 0x12e022204013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7210.length) := [(0x90a8843cf424d5b2a,1,54),(0xd7bfa4a7da40aff394,2,39),(0x3931fc13006f368654,3,13),(0x7ab8dbc5ea3ca8a5b0,3,14),(0x535c829a6384986994,3,22),(0xddf3c8c068241b0e9e,3,38),(0x179227e9d48a6df8dc98,3,45),(0x2b497fdf7f5bd8826ea,3,49),(0x818142b24ac7be411c2,3,51),(0x53aa357d93e1e03b5b8,3,57),(0x35049963da2a0fe29c4,6,20),(0x114630aa929ebef3436,13,46),(0xe813e0bd25cd05604e,14,51),(0x22605db192abc890464,16,36),(0x545fe828f717e3b48e,16,54),(0x793ebb4c0d650f45ba,18,55),(0x1de3087e59b1c830c0e,19,43),(0x14757a5dcc17b58eff8,19,54),(0xf8ee80202275e2a124,20,35),(0x2b6ec78d8465bb34c30,20,36),(0x133d0e9d9c7391f800,20,54),(0x1984c79c129d71a028,21,43),(0x19b3b3ea3d1182f940,22,39),(0x3e18518cf4874741f4e,22,52),(0x2fa59e90229ff28a6fc,22,54),(0x25995d2a5a9311c978,22,55),(0x87eb82104d1f3fa8b54,24,35),(0x6cf91d4573d8868f1c4,24,36),(0x109b310e49369f3d9a0,24,48),(0x20fa2b6adf8f8f08e26,25,43),(0x1054f4a56fa96490c78,25,55),(0x1cc3a73d4e98dbcf058,26,43),(0x194c305b9ce4254b644,26,55),(0x86152127e6cd73118,29,31),(0x16770a85049a3b3bb4,29,46),(0x24baadc974972ecbefe,29,52),(0xf861acf883d29c5404,29,54),(0x7a704943bc7f7b8ece,31,51),(0x19acc18cb87e4bd2852,31,54),(0x7d4ebddac45185781e,32,43),(0x134c15e5f0c349b3c2,33,39),(0x6357b2fd3a0b81b090,33,43),(0x851ed700970bcad870,35,51),(0x4b28ab642f4e6c7ef8c,36,36),(0xdcef1ee7f5eebdf0fc6,36,49),(0x2800be0c8e673152c1e,36,50),(0xe30618c06c33120dd44,36,54),(0x869dc6ad0c3a49b518,36,57),(0xea41c7ffcd9047fd4,39,46),(0x48232be827e16ad9b5,39,50),(0x46e1b3e185c93184bf,39,51),(0xd302c6bc4321ebdd5,39,54),(0x65afa690a9c3189be7,39,57),(0x3b2062b0cdf0c3f5f,40,55),(0x37bc8299c8214ade573,43,43),(0x1a8c4e3aef53dba35ef,43,50),(0xe0ea5f8c6b268c3a0e,45,46),(0x5bca958074c04f0ebb7,46,46),(0x32c67dcce1e592139f0,46,51),(0x76711f7508703c13a7f,46,52),(0x1ea945106feff0caf5e,47,47),(0xc892bf9596686fd6d02,49,52),(0x4ee699209678f87fc78,50,50),(0x1e1fd84598a83cddf4e,50,52),(0x59cf9887ecf50d45149,51,51),(0x163176ad1e49e2c0831,52,53),(0x2ddfaba84f6c4110825,52,57),(0x1c7d863b977bd64981e,54,56),(0x75d4f93dae52865a353,55,55),(0x2c97319b1d8eef5eb33,56,56)]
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
theorem conclusion : AffineWireTree.Solves t7210 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7210

namespace W113Vega13.C00.N7211
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7211
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7211.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x43069ce35bdc28da,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3760dd1ce074fbc8,0x100100211100,[.raw 2 0x37dfd5f 30 0x12b022d39053719367d312830052c04270a23041f20192e161015019b19]⟩,⟨2,0xaa70d2d922fe8dc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x16d73ccd52464dac8,0x110101010002,[.raw 2 0x35dddff 8 0x131020138020304]⟩,⟨2,0x8b2cfca0b265608,0x110101011002,[.raw 2 0x35ddd7f 8 0x131020304013802]⟩,⟨2,0x5b1a0a947c63c3b8,0x1001010101112,[.raw 2 0x1f77757 8 0x138020304013102]⟩,⟨2,0x46dcc7152d836886,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x237b4f417a316608,0x1001201110000,[.raw 2 0x1f7d5ff 19 0x1320205390a37052f052b041f041d02180f0f]⟩,⟨2,0x557fb0ee141ca41e,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x29f09a13ba36fc6e,0x1001101210000,[.raw 2 0x1f5ddff 25 0x132020a370533052c052b142314220221041f021e02161915]⟩,⟨2,0x24fa86248da5cf6c,0x1101201010011,[.raw 2 0x177ddf5 10 0x134020c020106012f02]⟩,⟨2,0x7357ee70fb0d09b4,0x100101211100,[.raw 2 0x37ddd5f 10 0x12b0206040139020a04]⟩,⟨2,0x387cd1085f5c76e8,0x1210010001111,[.raw 2 0x1df7f55 25 0x1370219390f360f352d3414331e321e2b02270c2002135015]⟩,⟨2,0x2f1a696d583a9bec,0x110210001111,[.raw 2 0x35f7f55 19 0x5390a37052f052b041f041d02180f0f013202]⟩,⟨2,0x5bfdaf2b143f41fc,0x2110010001111,[.raw 2 0x35f7f55 6 0x13702013202]⟩,⟨2,0x3786a11f2eb252fc,0x111021000011,[.raw 2 0x357dff5 12 0x12c02012f012e012b020c08]⟩,⟨2,0x10f77f4639fc9826,0x21101110000,[.raw 2 0x3f5d5ff 10 0x1350132012f06013702]⟩,⟨2,0x13bc68421fd906d6,0x121001010011,[.raw 2 0x377ddf5 8 0x13502012f020c04]⟩,⟨2,0x2f79c954da462a58,0x1000110121100,[.raw 2 0x1fd775f 12 0x12f012e012b020c08013502]⟩,⟨2,0x1334e3909aa7d428,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13902012a012901280127012614214620141a01af11]⟩,⟨2,0x745f79e2f8709092,0x1001010100012,[.raw 2 0x1f777f7 10 0x1390201310203020206]⟩,⟨2,0x2663170ee7df88f8,0x1001010101012,[.raw 2 0x1f77777 10 0x1390203040131020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7211.length) := [(0x11b9c4a49169ef6d0,2,39),(0x214504aed5e595860,3,22),(0xef545b13c7a04c70,3,32),(0x11e8da8b6a5cf54c0,3,38),(0x1a7c51da08b34d70,3,40),(0xc691ccdd52db4930,3,51),(0x1edecfd5873767f0,13,46),(0x898c7e13142f847c,13,52),(0x1ff2bcc8e9adb62a4,13,57),(0x293329fdd4a52320,14,14),(0xdeaa1684776cfe08,14,47),(0x21899be210b41f84,15,43),(0x91dc0ec1718e99b4,16,36),(0x89f2b376c3618af4,16,49),(0x6f71fc85eab2ee56,16,55),(0xa5b8af2fee740a14,17,43),(0x5a6656021a1add98,17,46),(0x2b7e0ef237bfae28,18,43),(0x5bab8cb11d54b70,18,51),(0xb1389b26bb6bd728,18,54),(0x436d015ee19b6260,19,46),(0x3414b6bbce8dbd8,19,54),(0xe2c00d2d966b5f2a,20,54),(0x77e8e21b9cf9579a,22,51),(0x9554dc067f97ac92,22,52),(0x3cb42d4cb9d593720,22,57),(0xdd6b308f46980444,24,25),(0x5a38be9b6d9ccbaec,24,36),(0x14ba864d8d584b04,24,46),(0xcc734724f3f587b0,24,49),(0x270633712b482b30,24,50),(0x8e8b5cfd2d923474,25,43),(0x13116a0b78b2f482,25,46),(0xd388b840e648ae04,26,35),(0xb1d6aee95e904118,26,43),(0x12d9ecccab0b562a0,26,46),(0x15304bc86e948e420,26,55),(0x10b584139b43ceb8,26,57),(0x4d123a4a620551798,29,36),(0x3f5048f451dfae4e,29,49),(0xad214009788ee316,29,50),(0x6d5ccb4293254f84,29,54),(0x1837eab316a833692,31,49),(0x89b5e6404a41e97e,31,53),(0x18e1a681ee09b786c,31,54),(0x3639443bf5e510c0,32,52),(0x2b87750db57478bae,32,57),(0xc46c3e9782bafa8,33,39),(0x13a2ba510adbda564,33,52),(0x736d4586e4802b54,33,54),(0x16443a51fa02339a4,33,55),(0x918b642b8f08c8174,36,49),(0x13d74b52631e6d402,36,54),(0xa11f8862bd3a2e6,39,47),(0xb4f0340891b9433,39,50),(0x1cd80198686f3dd9,39,53),(0x3b8c0ecf8a01abc85,43,43),(0x18fdbce97bb121a7c,46,46),(0x21bf7edd3efa8b49,46,52),(0x407904e2f77386ae0,47,47),(0x24c91c597ddc9638,48,49),(0xb69bc25dfc928393,49,52),(0x2a46debae91434e6,50,50),(0x15740e16137dccf8b,50,52),(0x181d933e1bcd4732,51,51),(0x59cb271148c4ca9ee,52,53),(0xfb3da1d054a088e,53,57),(0x2beac36d181142de,54,55),(0x130115b1f3383fc12,54,57),(0x395b5a78715e7c8c6,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t7211 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7211

namespace W113Vega13.C00.N7214
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7214
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7214.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0xaca30850b0a13de,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x429667fe9306babc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x324c42e96c6144fc,0x1001200111000,[.raw 2 0x1f7f57f 25 0x139020a360a33012a1e240621081f021b0218040e0a022d15]⟩,⟨2,0x8fcbc8762ee6f28,0x1002100111000,[.raw 2 0x1fdf57f 25 0x139020a3805360533052f052b0220061b02160215080e1e15]⟩,⟨2,0x3228473ebf36e742,0x100100121100,[.raw 2 0x37df75f 28 0x12b0223393c361e325531052f732e01260c212e160a140e0e019117]⟩,⟨2,0x1de4124eeb986900,0x1101001210011,[.raw 2 0x177ddf5 21 0x5380535052b142302190613020e140c1911012f02]⟩,⟨2,0x7ed8ffecafdda60,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7214.length) := [(0x39d6978b871ae1f8,2,31),(0x13f12473a07cdc,2,42),(0x39d2c6fe7fd8d7d64,2,56),(0x5fd2c9d46c99a128,3,54),(0x6a32760e6524c4e,12,40),(0x5542901a83f3d96c,12,56),(0xa802f5ae07311090,13,57),(0x13798c4e87a6c752,14,51),(0x34befb7c1aeae39c,15,47),(0xba0d8c9204dfa30,15,49),(0x22f37dc66fc4b110,15,57),(0x95b2ef8f8357f1ca,16,46),(0x4c4c681bf2ff9f38,16,47),(0xd19a5181f0b8468,16,54),(0x522a0173e8ea2930,17,35),(0x64629a24d0e78a3c,18,33),(0x1728b18332de4a44,18,43),(0x2192e80b1681c640,18,46),(0x6b9fb06e2074a3c,21,51),(0x20b2fc4f959a2f04,22,22),(0x659a20c29617678,22,24),(0x148e24e93a79bb12,22,25),(0xc43e24f1661e058,22,29),(0xe83df80a30c820e,22,32),(0x208f1adea6911fbe,22,33),(0xb0ae613ce8d497,22,38),(0xbf565f18959b735,22,46),(0x452b764a0c3ee238,22,49),(0x420d250ec92fac64,22,54),(0x79c3ed3d70ce0576,22,55),(0x28e5e9f8c7903108,22,57),(0x4ec1baf7ade670d8,24,35),(0xb4ad6209fa02594,25,36),(0x414d282e13cf8eb8,25,46),(0x18275212fac97ae,25,47),(0x2d2086ccd515e0d4,25,57),(0x114616dfe4967f738,26,35),(0x19fdd6d65ec069ea4,26,36),(0x124deb1eb13fa028,26,47),(0xe4b91b27fba0bc2,26,56),(0x982d938b204bb0e0,26,57),(0x7e5a14ea8c87b18,30,36),(0x1223bb207e3cafe8,31,43),(0x678ebe2d94f7e592,31,51),(0x3cd3314bdb2661c4,31,54),(0x4c2901463242a600,32,35),(0xaf35e18e425f20e8,32,36),(0xbdcb6359638fee,32,43),(0x46639cabdfd7b28a,32,47),(0x17a42b69bf561638,32,51),(0x7d914e5d491bf0f4,33,35),(0x1f2b3bc7752bc11cc,33,36),(0x3a54039f06c2a2e,33,39),(0xf3f0f7d949a8be,33,42),(0x8bfd208eb3f45f60,33,44),(0x303dffbb343c5de,33,51),(0x2a0548f4d2bf4a52,33,56),(0x28c79898433d0d4c,33,57),(0x2a372d1261fdcc4c,35,48),(0x51e16ad084c15334,35,55),(0x31e7f26251e5bac2,36,54),(0x19091243ab5b12c90,36,55),(0x1aa7baaeeae7de0,38,51),(0x107196cf9df4cd8,39,43),(0xc14b1f19938a9b1,40,46),(0x31dee8408bda493,40,49),(0xeb27c03774bb22c,40,57),(0xa4a3d2859be4bb5,42,43),(0x24635a0582cd3f7,42,46),(0x57d1c4c93325810,42,47),(0x75e7da2a3a28a707,43,55),(0x1f8ac2ed5b82e1bf3,44,46),(0x588c313f114298a,45,49),(0x28813b09efb6246,45,51),(0x3c2da9d96fa92e6c,45,56),(0x6f5e80211ac1c0fd,47,47),(0x49133ecc820d5982,48,57),(0x8e7f049e16c053f2,49,51),(0x1ad952f5d9036e910,49,54),(0x30e2ec0bd5d2dca1,51,51),(0x7776004deb724f4e,54,54),(0x102842f9d8acd34e2,54,56),(0x8599aa37a74575ba,54,57),(0x148e64c9dd0fd9eb4,55,55),(0x8572cb2585a3539a,57,57)]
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
theorem conclusion : AffineWireTree.Solves t7214 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7214

namespace W113Vega13.C00.N7217
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7217
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7217.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x819df9e3d3c69184,0x1102111000,[.raw 2 0x3f5f57f 15 0x13801370130012f02090139020c04]⟩,⟨2,0x57922906388eaf06,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013902]⟩,⟨2,0x17dd090ffd3c03b06,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x132020139020304]⟩,⟨2,0xd8db737e07386a6e,0x1102110000,[.raw 2 0x3f5f5ff 10 0x137020139020c020306]⟩,⟨2,0x134613934b921c816,0x100100121100,[.raw 2 0x37df75f 25 0x12b020a3b053505300f2f0f2e021d02180216020e020d1415]⟩,⟨2,0x22e9ec386d055508a,0x1101210000,[.raw 2 0x3f5ddff 21 0x13702053b0a39052d052b0416021204100a030f11]⟩,⟨2,0xc7944737ac38ffb2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x65cddf7db6a16eca,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1d1374e3d6005280e,0x1001010120001,[.raw 2 0x1f777fd 10 0x12d02013a0203020206]⟩,⟨2,0x8f99adbf7adf46e6,0x110101021110,[.raw 2 0x35ddf57 10 0x13a0203020206012d02]⟩,⟨2,0x276cb26712dac908,0x110012001111,[.raw 2 0x35f7f55 8 0x139020304013202]⟩,⟨2,0x2abd176c10ef5561e,0x121001010011,[.raw 2 0x377ddf5 8 0x13502012f020c04]⟩,⟨2,0xb0d5c284bc814946,0x1101201010011,[.raw 2 0x177ddf5 10 0x134020c020106012f02]⟩,⟨2,0xa8c304de83ce0388,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b02053b0a320530052f142c14240a230219061602150a0c1917]⟩,⟨2,0x71450ea2370dd13a,0x1001010121101,[.raw 2 0x1f7775d 10 0x12d0203020206013a02]⟩,⟨2,0x1820c07735d5a0f0e,0x110101020010,[.raw 2 0x35ddff7 10 0x13a02012d0203020206]⟩,⟨2,0x14c4eda93015dc688,0x101201010001,[.raw 2 0x377ddfd 10 0x13402012f020c020106]⟩,⟨2,0x59a0bfe78354924,0x1011011200011,[.raw 2 0x1d75ff5 27 0x53b0a320530052f142c14240a230219061602150a0c1917012b02]⟩,⟨2,0x7a194cb5bb97ce32,0x1110010201111,[.raw 2 0x15f7f55 21 0x53b0a39052d052b0416021204100a030f11013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7217.length) := [(0x48d0d34ac0e406a68,2,14),(0xcd15a7b12f317ee04,3,24),(0x1674ed940c738365c,14,22),(0xc949900482fd2260,14,24),(0x2367ecbd52066698,14,52),(0x494e5e07ca9062950,14,56),(0xbadbbe633a6657ce8,16,36),(0x2770a0a21f5b08714,16,47),(0x2b4f88faf19fa968e,16,59),(0x198b494f147fef288,17,55),(0x12dbfdb4be9e05584,17,59),(0x4c8cf20cf89d2b090,18,24),(0x4033d92d3f1d0a52e,18,43),(0x9f3f69450b26fa2b2,18,59),(0x1c4321db85118c24c,20,47),(0x3bd0035a4c1db4f64,20,55),(0x8df7a7039e5c6b8fc,20,59),(0x113498052bcb1406,22,39),(0x3cbe955c0c90a7f74,22,43),(0x3250ba50ea8d890c,22,54),(0x4e1f5e5b8f408ff6a,22,55),(0x46d2ecd7d7b5b3090,22,56),(0x30a131c676133ef0,23,47),(0x27f1fd72235304c86,23,52),(0x101193d54f28c15848,24,35),(0x184867f1e588489b8,24,49),(0x4d0ae3c891d1d54b4,24,52),(0x6befad891e1e354b6,24,57),(0xe3cf8ce36feed2,26,56),(0xac5c2fd49b9600c64,29,35),(0x32ac745c2e1fb35c2,29,56),(0x31a6bb0595b3d7302,29,57),(0x65f506ceae0d2cefc,29,59),(0x3b36d3ff26084fc18,31,47),(0x53219aeb1f9070f8,32,52),(0x42085ba570f3cc78,33,39),(0x3bc5b7a792bbc57d4,33,49),(0x4573f8cf16bfe8da8,33,52),(0x284c7a3518c21812e,33,55),(0x3af21d0014b7b895a,33,56),(0x147cea8693bb4c66b0,35,58),(0xebb52dd76191008cc,36,36),(0x35e0456281d7bfb0,36,40),(0x4eec330985aed34,38,56),(0x1d2a911f8bfe7c40,38,59),(0x142a3d48b5e17754,39,46),(0x3b7e8053759ef060,39,47),(0x9d337b53f41e8da,39,51),(0x9f220f9fbd8e6bc3,39,55),(0x54485bf3d2582b42,39,59),(0x735b922982e144aa,40,46),(0x821e6f90b60bfaff,40,47),(0x426f9c4a57d589ac,40,51),(0x798857673e695294,40,56),(0xc1bfe79f27b18b830,43,43),(0xae7266e36785781fb,45,45),(0x3510322281420986e,46,46),(0xd06efd85bd462af5f,46,52),(0xb3f4054a56e2b6fe,46,54),(0x561727f93a27158c,46,56),(0x480775ab9169f788f,48,48),(0x1643243205971c628,48,49),(0x5aa1f01cbe330de3a,48,51),(0x47be216abb74a26c2,48,55),(0xfe1b62839a76efd1f,49,49),(0x362f0f17015ac153e,51,52),(0x258e10e3ff0adbe5,52,52),(0x25e23e6b0d7bc5faa,52,56),(0x124a86ad38a26e63c7,52,57),(0xbc74ea7e9b11099b5,53,56),(0x11572d103fc61a4ea5,55,55),(0xfebca0f70e3cb61e,57,58),(0x287eca49ff9383e2a,59,59)]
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
theorem conclusion : AffineWireTree.Solves t7217 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7217

namespace W113Vega13.C00.N7218
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7218
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7218.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x992c2fa457c9ce5db176,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x213f54c89c31c08bf464,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1580f3d635ce6232aa84a,0x1101210000,[.raw 2 0x3f5ddff 25 0x13702053905380531052d052b0a23021f04160410140c0f15]⟩,⟨2,0xace5c43ad02460f90506,0x1102110000,[.raw 2 0x3f5f5ff 10 0x137020139020c020306]⟩,⟨2,0x20ce64be3751c8c01e4c8,0x110201010001,[.raw 2 0x35fddfd 10 0x13102013b020c020106]⟩,⟨2,0xb4a6f0d67c2b672547d4,0x101201010011,[.raw 2 0x377ddf5 10 0x134020104012f020c04]⟩,⟨2,0x594e8cbdc3c5960f9602,0x1101201010011,[.raw 2 0x177ddf5 10 0x134020c020106012f02]⟩,⟨2,0xda254ee36e264e3b64,0x1001210101110,[.raw 2 0x1f77757 10 0x13b020c020106013102]⟩,⟨2,0x23e0660c6215ee86c072,0x11011020011,[.raw 2 0x3d75ff5 12 0x135012f012e06012b020c04]⟩,⟨2,0x4f859c82d663f831a85e,0x100100121100,[.raw 2 0x37df75f 21 0x12b02053a05360a3105300a2e02180616020e0f11]⟩,⟨2,0x754d95d7a80ba3b5d2d6,0x1100100121100,[.raw 2 0x17df75f 12 0x12b020c040135012f012e06]⟩,⟨2,0x27bc621d467557c9f42,0x1101001210011,[.raw 2 0x177ddf5 21 0x5380535052b142302190613020e140c1911012f02]⟩,⟨2,0x4d933be08c648a41d6d8,0x121001010011,[.raw 2 0x377ddf5 8 0x13502012f020c04]⟩,⟨2,0x7c40412b0c5ef2488d44,0x110101021110,[.raw 2 0x35ddf57 10 0x13a0203020206012d02]⟩,⟨2,0x41f4166e66ee47f33d9a,0x1010120001,[.raw 2 0x3f777fd 12 0x13302013a020c0203020208]⟩,⟨2,0x886aa6eab4e1b4c183e,0x1001010120001,[.raw 2 0x1f777fd 10 0x12d02013a0203020206]⟩,⟨2,0x6481739b91a48ba667e0,0x1020110001,[.raw 2 0x3f7f5fd 14 0x13302013b013a0139040c02030a]⟩,⟨2,0xa607667f806d641a5bfe,0x1120111000,[.raw 2 0x3f5f57f 14 0x13b013a012d0203080139020c04]⟩,⟨2,0x306924c56f9810f52ab2,0x1110012001111,[.raw 2 0x15f7f55 10 0x139020c020306013702]⟩,⟨2,0x1606f50d5a5e5b76ef52,0x1001010120101,[.raw 2 0x1f777dd 10 0x12d020204013a020304]⟩,⟨2,0x24f2af35ce291d806f4,0x1001010121101,[.raw 2 0x1f7775d 10 0x12d0203020206013a02]⟩,⟨2,0x4d3572ca40ebd649cc7c,0x110121001110,[.raw 2 0x35ddf57 14 0x13b013a0139020c02030a012d02]⟩,⟨2,0x30994b37860c9f093b24,0x1110121001110,[.raw 2 0x15ddf57 14 0x13b013a0139040c02030a013302]⟩,⟨2,0xf69eaecdc7b4e0146ee,0x1110012000111,[.raw 2 0x15f7fd5 15 0x139020c04013801370130012f0209]⟩,⟨2,0x43a399f9bb1ad18e8eca,0x1110021000111,[.raw 2 0x15fdfd5 14 0x139020c04013b013a012d020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7218.length) := [(0x14b36f7c7513248ddedf8,2,39),(0x2d006ab61687a724a28c,2,42),(0x51ca08269432c37e00fd4,13,56),(0x8c7b1fc38459d2da82c0,14,14),(0x2ff01cd55ba3e93d85ec,14,22),(0xf36d061bed5945043fa8,15,36),(0x779eb1c61bd0e835cca4,18,24),(0xc8c8d83a1d288df50a60,18,32),(0x160baf664f28c483314ba,18,46),(0xa05e761248a34347b948,18,49),(0x51a45cac1b937a3821b0,20,35),(0x7f66bbddf5b2558c7b48,20,55),(0xb20752c0629e99944140,21,51),(0x1b1822b27fe13ed495250,21,56),(0x162a9c2e7c3b108c193de,21,58),(0xd0d4e166d1034d93e01c,22,32),(0xb121d2988848e64d94c,22,39),(0xbc03916879243fedb00,22,42),(0xa4c9a9c712dd45b5e298,22,54),(0x2d68ed5f3105f44c1df6,22,55),(0xc3121fecc320b244bf4c,22,57),(0x298ec966abc0d6f2053c,24,25),(0x22e4735d3e78b72c6ba68,24,35),(0xfb7a13a8e1f0f9cb4d74,25,50),(0x1cf3cf9595ffad625d78,25,56),(0x1f28143d6e6301729a280,25,58),(0x2f02b2f303e343499f38a,26,43),(0x1e55b7f0b5cb187e9130,26,50),(0x121c02f5b274c960b4fd8,26,56),(0xac987add0e6c2da721e84,29,35),(0xa620309c022b56fdb0da,29,46),(0x315ac9a6589dfd04c5956,29,56),(0x9d7e3941026d360601a8,29,57),(0x2479f17a23c4f578b8f5a,31,49),(0x5d46e50102114c032cb4,31,58),(0x4cde891758509a355a98,32,34),(0x87bb650b5af123a5a4ec,32,36),(0x11f675e977f7e85e6db5a,32,43),(0xe48c9e6ade39309097f6,32,59),(0x57d035e9e58ded548c5d0,33,34),(0x18aa0293cb123dbc7ad70,33,36),(0x575e1b003baabcd37d1da,33,52),(0xf35b183ecf1214340b70,33,56),(0x596e8a65e833c67bd834,36,38),(0x6578f13691ca802a60fba,36,54),(0xb78339d070432b585b9ba,36,58),(0x325722a00ee37657a5b7,38,56),(0x1bfa5de2426f4bfcca21,39,47),(0x222b6160d89533d7a1bc,39,55),(0x76138d5e18d3d67656c8,39,58),(0x1fcb52a10286a122e9f4,40,46),(0x58ac8d628a0b2ca577c7,40,47),(0x1a277bec74383c5d0e1b,41,56),(0x11b99c781d432a5a4811,42,43),(0xe552d1961fb97356981,42,54),(0x26847ef9b4c45b8c636d,42,58),(0x572edaa11c89a61b721f0,43,43),(0x6f04d4d61e612e081ff98,45,45),(0x26e3ca8334758e674ad88,45,51),(0x2df7324cb575f9f4a7225,46,52),(0xa857ea13dbb541aa5822,47,47),(0x6f419f319401887652e2,48,48),(0x8ef985e0b9c81ed0f4de8,49,49),(0x592a243177f0e43569ae,50,50),(0x56116c908132bbacb434,51,51),(0x92df87d07176df98a60ab,54,59),(0x81cb3e0beffd578b6177b,55,55)]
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
theorem conclusion : AffineWireTree.Solves t7218 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7218

namespace W113Vega13.C00.N7219
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7219
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7219.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x86cbd2b56bd9cb7970060,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013902]⟩,⟨2,0x721926970ebbbc1a1b998a,0x110101010002,[.raw 2 0x35dddff 8 0x13102013a020104]⟩,⟨2,0x10faed19d2f7d6378cd94,0x101201010011,[.raw 2 0x377ddf5 10 0x134020104012f020c04]⟩,⟨2,0xdf17352b520fa0dac4a64,0x1102110000,[.raw 2 0x3f5f5ff 10 0x137020139020c020306]⟩,⟨2,0x83cd7580e54373a9eb862,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x132020139020304]⟩,⟨2,0x2eabcae0092fb9c908830,0x1101210000,[.raw 2 0x3f5ddff 25 0x13702053a053905380531052d0a230221021606100a0c0f15]⟩,⟨2,0x15ebf8a9504de33326327e,0x1001101210000,[.raw 2 0x1f5ddff 23 0x132020539053805330531052b0a23021f041604100f13]⟩,⟨2,0x3650f311cd3dc3ff478a42,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2fd5c304e7892bf85863f6,0x121001010011,[.raw 2 0x377ddf5 8 0x13502012f020c04]⟩,⟨2,0xeea273530ef232454f2ae,0x1101001210011,[.raw 2 0x177ddf5 21 0x5380535052b142302190613020e140c1911012f02]⟩,⟨2,0x1b174dae123db53e4bc596,0x1001010101112,[.raw 2 0x1f77757 8 0x13a020104013102]⟩,⟨2,0xfd9f5e6bed269bef6b018,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020135020c04]⟩,⟨2,0x12688f9ace2180bd16b4b4,0x10120101100,[.raw 2 0x3ddf75f 23 0x12f020538053605340f2e052d052b02120410040e1413]⟩,⟨2,0xf2cf350497761101215dc,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013502]⟩,⟨2,0x141be31f19f00942c72f1e,0x110012001111,[.raw 2 0x35f7f55 8 0x139020304013202]⟩,⟨2,0x2f7c0565d029d3baacf16,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0xbfc46fa2b0f587fe6c63e,0x1100100121100,[.raw 2 0x17df75f 12 0x12b020c040135012f012e06]⟩,⟨2,0x8c869d292fc78e184fc24,0x11011020011,[.raw 2 0x3d75ff5 12 0x135012f012e06012b020c04]⟩,⟨2,0x697c2ce339cc4c4193fb2,0x1001011020011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7219.length) := [(0x2871ad90a8005977ba3d98,2,39),(0xc86a1e0f556c370cb3924,12,38),(0x5581457eaf3b339f8afd60,13,46),(0x49d50b237137f88270cb2a,13,56),(0x1b5af9bae4c67482f71ae8,14,14),(0xb9e79b3baa547174c3be5c,15,36),(0x30c639f4d19c1f4c06d1a6,15,58),(0x178c1d93c301d26489da28,17,43),(0x138c75ac4a4f791654fcaa,18,46),(0x9db03ecb0a77dc051f692,18,54),(0x31de7f3c9eb998d2104520,19,43),(0x1d2f2f74d56e4e5c1e734e,19,46),(0x33a58c8b173a866f2a500c,19,50),(0xdd15c623dc317bf09f824,20,49),(0x1985fa4e9efc138fec470a,20,55),(0x3090df795e07d7e3d76ba4,20,58),(0xb53bc2305da83b377bdf2,21,55),(0x1a43be7a8a3c13b176c164,21,56),(0xa55ebd53d697f731867624,22,36),(0x883722a1e7ea9b8f0f12a,22,39),(0x2095ff1fe8193ef29f32a8,22,56),(0x36200052629dc0387aeb98,22,57),(0x52d8a9e767ff2b9913b8b4,22,58),(0x2f35591cfdd3b17987192e,23,55),(0x100510de5689093f388a14c,24,35),(0x81a26fb5af99ff4b38024c,24,49),(0x1d82b7e88f069c72445928,24,50),(0x738f55bb35702cf9e560c0,24,54),(0x2d2944bad2cd242c49b3ec,25,26),(0x611cfecfeba5b52ec86024,25,43),(0x2610dfb940dc8bf6dc610c,26,35),(0x492027fa54bd3c954fdba6,26,43),(0xc8a6a1cf1ab3234e57a268,26,56),(0x9be70dcc8e0a0b6338c58e,26,57),(0x9e5acf33dcdb4761e00cf6,26,58),(0x274ea4f970da1cfd63e8bc,27,54),(0x16cc5b0cb0c79da90a02f8,28,55),(0x510d042f1a2b5a2e76d946,29,49),(0x2f98baf6c41113312c8c40,29,55),(0xc1e70ce221129d1049308,29,56),(0x33ef254d1a0c644ac8ad2e,29,57),(0x5b768be8f3319336f92b0,29,58),(0x68311c399d16b5a00c80ca,31,49),(0x1489b819b6d86644768d8e,31,51),(0x64ea620faa19674cd4fa70,31,54),(0xec4b4168b3b9ba899aa194,32,36),(0x16a8d3e6f2e028bfb1082,32,39),(0x37df28cd0c0e3d2838fbd0,32,43),(0x5d3fadbb9826171c4ae0,32,56),(0x78ec5f7fb71d353e6847b4,32,58),(0x11e784fbc6da97031085870,33,36),(0x8a596540bf14516631296,33,39),(0x3229aa27f489de50f922a,33,42),(0x9d4ef128617566f09f5504,33,52),(0x7415de6f47f7ac16b8d4ac,33,56),(0x3f11f93b0e0d566d810ce0,33,58),(0x17cefc84029d56f6e59af8,36,38),(0x1a6bbe6a70868c52ca6a2d,38,56),(0xf68d14c3f8427b1f3e59e,38,58),(0x7bfb44176497cd2abba19,39,47),(0x936aedf0a881428e76abb,39,50),(0xfec73da26298e88ca4121,39,54),(0xf227f000e0c20d08be4d,40,49),(0x835cd3053585db449490,40,54),(0x7914754873f6ce140b2bc,41,49),(0x460aa7b34a3d0a7ad69ae,42,43),(0x759ab3de388de9c2ebb71,42,55),(0xc4c19805e6840cdb55947b,43,43),(0x3f0c4ed453fdd3ff8428b0,47,47),(0xa9aa84339033511186d53,52,53),(0xe45006ad8ea9babfe80dcd,52,54),(0x8d74ea65f9c18867e9ac07,53,56),(0xd22c0aa55061944d8e5f8e,55,55)]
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
theorem conclusion : AffineWireTree.Solves t7219 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7219

namespace W113Vega13.C00.N7224
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7224.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x23d47dac5330107b9930,0x1101201010011,[.raw 2 0x177ddf5 10 0x134020c020106012f02]⟩,⟨2,0x4dc6def1f5e3a5b741ef8,0x101201010001,[.raw 2 0x377ddfd 10 0x1340201380203020106]⟩,⟨2,0x17b53a1de013192214674,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x15020600b664e159f53c0,0x100100121100,[.raw 2 0x37df75f 29 0x12b02053c193b0f380536232e0421061d021904180c160415080d3719]⟩,⟨2,0x118be6d5b818eef9f54c0,0x100100211100,[.raw 2 0x37dfd5f 26 0x12b02323c643b19391938322c042a0127322432193c1601af15]⟩,⟨2,0xebee966a0b0f67dfad6a,0x120101011000,[.raw 2 0x37ddd7f 19 0x13b0205380a22021d021a02160215020e0f0f]⟩,⟨2,0xf06bc4b9588a402e5222,0x110101021000,[.raw 2 0x35ddf7f 17 0x13b020538052b021d041a0219020e0a0d]⟩,⟨2,0x8138b3c2ea1b283c4c28,0x101001211011,[.raw 2 0x377dd75 12 0x13402230203020108013802]⟩,⟨2,0x162014a7786fca5a5e0d4,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020139020204]⟩,⟨2,0x10de83928b0d1cea31598,0x110101021100,[.raw 2 0x35ddf5f 10 0x13b020204012e022204]⟩,⟨2,0x504caa70ba7cf6eac00,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f02013c020b020106]⟩,⟨2,0x52d44b8861a70295f140,0x1001010120111,[.raw 2 0x1f777d5 17 0x538052b021d041a0219020e0a0d013b02]⟩,⟨2,0x9ea4ee079981fcc19c,0x1000120110100,[.raw 2 0x1fdf5df 12 0x138012e012b06012c020304]⟩,⟨2,0x50454c4167066e7f3fb0,0x1021010100111,[.raw 2 0x1f777d5 19 0x5380a22021d021a02160215020e0f0f013b02]⟩,⟨2,0x15cb1751daead1d5011c4,0x1001001211001,[.raw 2 0x1f7dd7d 14 0x13c0203040138012c012b020108]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7224.length) := [(0x19a4190a00fd63fd5f7a4,1,39),(0xad763c7a17b2a43a8704,2,39),(0x7529046cb8eca6e128220,3,13),(0x6a1c262e26b4c798a2498,3,24),(0x713c8986af5a029e5ac18,3,29),(0x11939c9e0e485aa45c618,14,18),(0x1005905fe4ef783f622f0,14,22),(0x2429ad3d464c88650a808,14,31),(0x11a78248f0154b4443e40,14,51),(0xa62d533f3713dedd9e56c,14,52),(0x467b17ca9992a9d0ff9c,14,60),(0xac507cc66989ff273e120,15,36),(0x7c224560c0f9ac9df6d8,15,43),(0x2e2a2bf5d3aea5c309730,15,59),(0x1e2af259f102f361f2ae8,16,36),(0xb848eaba2f282be65e8fc,16,43),(0x76a73ab7d389c567b49ac,16,46),(0x131a3359725b14ba2f6ec,16,54),(0xd8c3d08e22042be37450,16,58),(0x9a3fd1df80ef1ef0f0a4,17,60),(0x50f964fa66b22a0eb928,18,26),(0x7fd87fa274ff11f252c68,18,43),(0x9988e2748618e93692d3c,18,46),(0xca9fb5a33dc0e2389d1c,19,46),(0x2b143c490d48769f3114,22,39),(0x827bda2c3158831607134,22,52),(0x1b28a988f55e47ab1b334,22,58),(0x4ce1f19ebc1219e52e8ce,22,59),(0x48976b3c14e7c453d59bc,22,60),(0x18512627618ed820f63c,23,46),(0x22f86cc4d0c4ef90ff688,23,51),(0x4aac55c5c3c892849708,24,31),(0x16c796174ebd3836fa810,24,35),(0x2269bbfbd08d14f648740,24,44),(0x20b8b673db229aab24df0,24,51),(0x23693d4c3dd7aefc9d414,25,46),(0xb45018e23b3f9420f4c,26,39),(0x1f67347c49b1b2aa55624,26,52),(0x265c101337a9497e4db04,27,60),(0x22d575bb8d59f683b2c34,28,60),(0x7c674c8f9f11501430c8,29,31),(0x4674392687c0cfefb93f8,29,59),(0x1e015364091b29cbfe6c4,29,60),(0x2e9dec0b7d58f5b42fc6c,31,43),(0x11afa117e9fc4f9c1de60,31,46),(0x977e56c29a95b7a4ed74,31,51),(0x28f4f9b927f9d735901b0,31,53),(0x5c72ce8fae79f9ded2f4,31,54),(0x2d7df135ca255c8fa3220,32,43),(0x35680a9717b75e919be8,33,39),(0x24bffbf450573b6321384,33,43),(0x65bc10a9780104058f648,33,52),(0x107c6439fa965905e8818,33,57),(0x676121ef1cd28109728,33,59),(0x4c717e29f720d9a68dd58,33,60),(0x5fbff8b12a550156998e,38,60),(0xfef9ff535864c3c09b4,39,43),(0x1221fee0dafd779c24d6,39,51),(0x1df09b60dd286feef3e8,39,54),(0xdfaab86c04f87076850,39,55),(0x17d6d658bb46c601a69d2,39,56),(0x18943b370f81053fe6f2,40,43),(0xbda6c08c8a080f666d1a,40,59),(0xc67c26ef5985490e7938,41,46),(0x9d346608a6591552c0c9,42,59),(0x2d731cd2602aef9167f2,42,60),(0x1d7eee5c022df08c10efd,45,45),(0x16df4f47dc7337e4f6a38,46,51),(0x150402abc2ecf75703eba,49,58),(0x289373e033411f5394ce5,51,51),(0x3696cecb9e98ed8bf5100,51,52),(0x14acd328a9c17978b4ed52,52,52),(0x66f0c2a635536ac81e4b6,52,60),(0xd7f20edce8a25fa901046,55,55),(0x163a6b5fd334e8a155eee,56,58),(0x7cff1bf173ae5db47d1dc,57,57),(0x15190fdeb153d4b6816df,58,58)]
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
theorem conclusion : AffineWireTree.Solves t7224 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7224

namespace W113Vega13.C00.N7225
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7225
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7225.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x437b09cccfaa0607d4,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b02053a0a320f2c14240a230219061602151411]⟩,⟨2,0x6c58580c4767f99d5e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x73e5a0d105b9c98132,0x100100121100,[.raw 2 0x37df75f 19 0x12b02053b05380f2e0220021d0416020d0f0f]⟩,⟨2,0x3b4fac5cff063e759c,0x1101210000,[.raw 2 0x3f5ddff 12 0x13702013c0223020c020008]⟩,⟨2,0x3aaf6cc7c100730d3e,0x1001101210000,[.raw 2 0x1f5ddff 10 0x13202013c0223020006]⟩,⟨2,0x45d77a32d27b8606e,0x1100100121100,[.raw 2 0x17df75f 27 0x12b020c04053b053705360533052f0a2e0221021d0416020e0f15]⟩,⟨2,0xccc935427d7a5df5f6,0x120101011000,[.raw 2 0x37ddd7f 19 0x13b0205380a22021d021a02160215020e0f0f]⟩,⟨2,0x5a5eff6def8614d14,0x110101021000,[.raw 2 0x35ddf7f 17 0x13b020538052b021d041a0219020e0a0d]⟩,⟨2,0x3303c9dd73b1a93366,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020139020204]⟩,⟨2,0x38c99eddc36970910c,0x1001010120111,[.raw 2 0x1f777d5 17 0x538052b021d041a0219020e0a0d013b02]⟩,⟨2,0x4bbc4c4e74357c1ed8,0x1021010100111,[.raw 2 0x1f777d5 19 0x5380a22021d021a02160215020e0f0f013b02]⟩,⟨2,0x4c26cbce73dec2e824,0x110101021100,[.raw 2 0x35ddf5f 10 0x13b020204012e022204]⟩,⟨2,0x2208fb6c453e8d5bd8,0x201101010001,[.raw 2 0x3f5ddfd 10 0x13402013c0223020c06]⟩,⟨2,0x94676d615883dc99f6,0x101201010001,[.raw 2 0x377ddfd 10 0x1340201380203020106]⟩,⟨2,0xf28f0a2e1b3f4f386,0x101201010011,[.raw 2 0x377ddf5 10 0x1340201040138020304]⟩,⟨2,0x1792975c24c6a3215a,0x1020110001,[.raw 2 0x3f7f5fd 29 0x13302053c0a3a053805360a2e052b01270221081f021a280c0a022319]⟩,⟨2,0x73e4f01b1ddd90c782,0x1001020110001,[.raw 2 0x1f7f5fd 27 0x12d020a3c0a3b0f360a2f142e0a2b02270621101f021814024b17]⟩,⟨2,0x2c4494a89d3cbd078e,0x110121001110,[.raw 2 0x35ddf57 27 0xa3c0a3b0f360a2f142e0a2b02270621101f021814024b17012d02]⟩,⟨2,0xca9b058ddf98c367c,0x1101201010001,[.raw 2 0x177ddfd 10 0x134020c04012f020104]⟩,⟨2,0x60351767364e94f054,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020135020c04]⟩,⟨2,0x1f86b73aa131b578e4,0x110210001111,[.raw 2 0x35f7f55 8 0x13c020004013202]⟩,⟨2,0x1a63ffe6aefbb9f9a,0x1010210101100,[.raw 2 0x1df775f 10 0x1380203040134020104]⟩,⟨2,0x6e3a9caf4b59080244,0x1201110000,[.raw 2 0x3f7d5ff 10 0x13702013c020c020006]⟩,⟨2,0x47eee313d9c0a9af76,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x13202013c020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7225.length) := [(0x39745959b977c856b8,1,39),(0x9c7d7113fd58dc8a44,2,39),(0x25a7a4e01a7b2e62794,3,13),(0x3080ebea70e3cf836ac,3,24),(0x5966cd720bd78599670,3,29),(0x170d99c57fe9898c4e,12,41),(0x295a16c97d2758c6f6,13,46),(0x359520d05d48dc0878,14,18),(0x36dd9b435d6a01cfb0,14,35),(0x5135ed981b2ff82512,14,44),(0x219b8e1eaf4ceee1c72,14,52),(0xf6331da6d39a40a518,14,55),(0x1b6f6c079617a682e04,15,36),(0xade1a378b657081eac,15,59),(0x1a3d2f7ae0e2254c4,16,26),(0x57a0204e87d75fbe68,16,33),(0xab691201623320d088,16,36),(0x2c392d47d47289999e4,16,43),(0xba3d18472bc677a89c,18,24),(0x44a4ab04c66133d9e0,18,26),(0x312c603b7ac3001144,18,46),(0x866c2362f481b08bde,18,51),(0xaacd98f6b3ecdeb914,18,53),(0x1837ea18d1f050a28b8,19,46),(0x275c50795b80978db74,20,35),(0x15c33015f0fd4ba98,20,58),(0x61e78554bf7390562,22,39),(0x147d749af35eb4bd2c,22,54),(0xcdb47e799761390be8,22,60),(0x7e724d706618d977f4,23,51),(0x14f250cab7abf2a974,24,25),(0x4549df9c858d40fc8ec,24,35),(0x83b3530f4acbed3aa0,24,48),(0x147d749af35eb4bd2c,25,46),(0x2e6e48a5a93e10bb10c,25,60),(0x158dc56232f973f4e60,26,45),(0xe86ce443d795b3968e,26,58),(0x5e9c221a9237f31c30,26,60),(0x3db84de9d23db19ba2,28,43),(0x18f7bec6d5f47c187e0,29,35),(0xb1f747d5e53aa7a9d6,29,48),(0x14e333349cc996a6228,29,59),(0x2cd5b6238bae97dae,30,60),(0xfc20c81d311c0dab6,31,43),(0x57a17ecae52e2c8958,31,56),(0x1c45bb470e9692a7aa8,31,60),(0x2620bca19356d48044,32,43),(0x18fd77c17c7edcada8,32,52),(0x1b09c8e609ac7237fe0,33,36),(0xa655ff4a07eaa6b642,33,43),(0x2a2f26bcf8326c069f4,33,52),(0xcdf35812da9ab011f6,35,60),(0x46d8cb39db26870a1e2,36,56),(0x764071bf78f5a72c8,39,55),(0x3f483f2f406fda036d,39,56),(0x23914681e66617eacd,40,59),(0x20b55440ad71f93fa1,41,46),(0xe2980c0fb795eef7a,41,58),(0x2e3375be75e4958b9ae,43,43),(0x165d7ce07a87b6e7f7,45,46),(0x290dd856c0197004b5,48,54),(0x2d94ea9dd4098d7e58,48,56),(0x213af799764ecc285a9,51,51),(0x684a9e98c583f2a82c,52,52),(0x7f603a8461c3ad10e2,52,53),(0x65051fc0a0537f6ecc7,55,55),(0x2a142205e522e2c904,57,58),(0x9f0d34d2c09bb31153,58,58)]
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
theorem conclusion : AffineWireTree.Solves t7225 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7225

namespace W113Vega13.C00.N7227
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7227
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7227.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,86462,0x1101201010011,[.raw 2 0x177ddf5 10 0x134020c020106012f02]⟩,⟨2,0x3828f,0x101201010001,[.raw 2 0x377ddfd 10 0x1340201380203020106]⟩,⟨2,43390,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b020a3c0539053814310a2c01270a240a190c162313]⟩,⟨2,83919,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,51475,0x110101010002,[.raw 2 0x35dddff 8 0x13102013b020304]⟩,⟨2,55599,0x110101011002,[.raw 2 0x35ddd7f 8 0x131020304013b02]⟩,⟨2,0x229e1,0x100100121100,[.raw 2 0x37df75f 21 0x12b02053a053605310a2e021d0218041602150f11]⟩,⟨2,48243,0x1101001210011,[.raw 2 0x177ddf5 10 0x13c020b020106012f02]⟩,⟨2,0x35b3f,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020139020204]⟩,⟨2,11873,0x1001001210001,[.raw 2 0x1f7ddfd 31 0x13c020f3619330a2c322b0a1f101e0a1d021c021b021a0a160a141c10781b]⟩,⟨2,27248,0x1001001211001,[.raw 2 0x1f7dd7d 14 0x13c0203040138012c012b020108]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7227.length) := [(12455,0,0),(23920,0,1),(24456,0,2),(24176,0,3),(24054,0,4),(23778,0,5),(24100,0,6),(23982,0,7),(23885,0,8),(24194,0,9),(24069,0,10),(24694,0,11),(24217,0,12),(0x10d172,0,43),(11831,1,1),(23836,1,2),(24164,1,3),(24072,1,4),(24110,1,5),(24020,1,6),(24696,1,7),(24071,1,8),(24178,1,9),(24149,1,10),(24058,1,11),(23957,1,12),(0x14eaf0,1,58),(12126,2,2),(24213,2,3),(24072,2,4),(23928,2,5),(24096,2,6),(24194,2,7),(23990,2,8),(24133,2,9),(24127,2,10),(24404,2,11),(24099,2,12),(98755,2,39),(0x13286c,2,60),(12077,3,3),(24075,3,4),(24086,3,5),(24150,3,6),(24021,3,7),(24132,3,8),(24108,3,9),(24129,3,10),(24200,3,11),(24140,3,12),(0x9e664,3,24),(0x6b089,3,26),(0x2a9d5,3,32),(0xd2b0d,3,33),(0x12cb26,3,50),(0x2818f8,3,53),(0x116d9d,3,54),(91449,3,56),(0x35155,3,58),(0x8820b,3,60),(12083,4,4),(24202,4,5),(24100,4,6),(24136,4,7),(24102,4,8),(24177,4,9),(24079,4,10),(24040,4,11),(24139,4,12),(12122,5,5),(24108,5,6),(24266,5,7),(24200,5,8),(24105,5,9),(24139,5,10),(23860,5,11),(24061,5,12),(12063,6,6),(24218,6,7),(24109,6,8),(24136,6,9),(24141,6,10),(24160,6,11),(24089,6,12),(11845,7,7),(24282,7,8),(24061,7,9),(24121,7,10),(23942,7,11),(24243,7,12),(12073,8,8),(24125,8,9),(24132,8,10),(23961,8,11),(24067,8,12),(12053,9,9),(24119,9,10),(24108,9,11),(24152,9,12),(0x218c75,9,60),(12069,10,10),(24129,10,11),(24122,10,12),(12268,11,11),(24175,11,12),(12058,12,12),(0x29004,14,34),(0x62586,14,36),(45103,14,44),(0x6d0a1,14,52),(0x7dc1d,14,57),(73331,14,60),(0x55878,16,43),(52868,16,46),(0x1f7df,16,54),(0xa01e7,18,46),(0x31d1b,18,58),(0x2cf05,20,58),(29292,22,43),(0x31ddb,22,52),(86507,22,54),(0x21043,22,60),(0x6eeaf,24,36),(2939,24,39),(12076,24,51),(91593,24,52),(0x2c568,24,60),(0x38e82,26,52),(0x1cff4,27,60),(0x248d7,29,58),(80084,31,43),(14881,33,39),(79018,33,43),(0xc6019,33,52),(0x6f6af,33,60),(0x1ec3f4,34,46),(0x9c298,34,55),(0x1206fb,35,43),(0xb8a67,35,55),(0x12742f,36,43),(0x1af2f6,36,54),(0xa3647,36,55),(0x276f76,36,58),(5108,38,60),(42712,39,47),(5624,39,51),(14122,39,55),(2833,42,43),(0x7c9fb,43,43),(0x1a61a,43,51),(0x58cf8,43,59),(0x194bd3,44,46),(0xb41ce,45,46),(0x6d969,45,58),(0x1d272,46,58),(0x193df9,46,59),(0xc2ebd,47,51),(0x72d90,48,58),(0x8a49a,51,52),(0x6d690,51,55),(0xd541b,51,58),(52486,51,60),(0xe48e1,52,52),(0x4e406,52,53),(0x651e3,54,59),(0x9d7d1,54,60),(0xc1765,55,55),(0xa6f50,57,57),(30367,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2023,![0,40,14,-4,-1,5,8,-36,9,-3,0,-2,11]),(1247,![40,-10,19,5,-3,-18,0,-10,-11,0,-1,29,3])]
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
theorem conclusion : AffineWireTree.Solves t7227 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7227

namespace W113Vega13.C00.N7228
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7228
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7228.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x1e2b3de1daa5eb3cb102,0x1101210000,[.raw 2 0x3f5ddff 12 0x13702013c0223020c020008]⟩,⟨2,0x129200a58c67ad80c414,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3b3777a1535d3d029df8,0x110101010002,[.raw 2 0x35dddff 8 0x13102013b020304]⟩,⟨2,0x11ef12bb3e7319b6ed2,0x110101011020,[.raw 2 0x35ddd7f 6 0x13902013b02]⟩,⟨2,0x15729ceaf47e8151ff08,0x110101211000,[.raw 2 0x35ddd7f 34 0x193a02f7397d3701963101962f192b0928012704a62350203212281005ee19013b02]⟩,⟨2,0x971ad6c2270db581d08,0x110101021110,[.raw 2 0x35ddf57 8 0x139020204012d02]⟩,⟨2,0xb2151f07d71ec0b741a,0x1101211000,[.raw 2 0x3f5dd7f 16 0x137020304013c013b01310223020c0a]⟩,⟨2,0xcce7b0cbf87b24a238e,0x100100121100,[.raw 2 0x37df75f 21 0x12b02053a053605310a2e021d0218041602150f11]⟩,⟨2,0xe3572318a1993c8d084,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b02053a0a320f2c14240a230219061602151411]⟩,⟨2,0x32efdbfc24ece15aa14a,0x1001020110001,[.raw 2 0x1f7f5fd 29 0x12d020a3c053a05370a36052f0a2e052b012702210a1f0a0314022d19]⟩,⟨2,0x45413068931bbf6c76e,0x1110101021100,[.raw 2 0x15ddf5f 10 0x13a0202040133020104]⟩,⟨2,0xae4d0312bcd7aafa228,0x1001010100121,[.raw 2 0x1f777dd 6 0x13b02013902]⟩,⟨2,0x549fe5ece313c696598,0x1001010101112,[.raw 2 0x1f77757 8 0x13b020304013102]⟩,⟨2,0x1a0f75424af9d8287b4,0x1101201010011,[.raw 2 0x177ddf5 10 0x134020c020106012f02]⟩,⟨2,0x177fef28b9ad2ba73e42,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020135020c04]⟩,⟨2,0x972251b88a8fc19510,0x1001010201111,[.raw 2 0x1f77f55 35 0x13b0203044b3a4b3801e1374b3602ac314b2b0229032703c22314201e1d3c1003f419]⟩,⟨2,0x6734f700d52327d5d76,0x1001210101110,[.raw 2 0x1f77757 10 0x13c013b013006013102]⟩,⟨2,0x9078eb7ac1b7cb8eb4,0x110210001111,[.raw 2 0x35f7f55 8 0x13c020004013202]⟩,⟨2,0x2b32ee8f06a923bd1384,0x1201110000,[.raw 2 0x3f7d5ff 10 0x13702013c020c020006]⟩,⟨2,0x2bbce35a2115bbbe0bc,0x1020110101100,[.raw 2 0x1fd775f 8 0x138020304013502]⟩,⟨2,0xadeae6f73e4b7581d2,0x101201010011,[.raw 2 0x377ddf5 10 0x1340201040138020304]⟩,⟨2,0x15dd3406f4e4e99272f2,0x101201010001,[.raw 2 0x377ddfd 10 0x1340201380203020106]⟩,⟨2,0x8fb518a6f8d8fef4740,0x110121001110,[.raw 2 0x35ddf57 29 0xa3c053a05370a36052f0a2e052b012702210a1f0a0314022d19012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7228.length) := [(0x39b30ef07a39c4d28624,2,18),(0xb7c36e59a571cdb4a46,2,39),(0x13f40a6d41f9b323a6e0,3,13),(0x169f55c6de87aeaab4d2,3,38),(0x38bb3c05ff362315abc4,13,46),(0x14f4dff162bd5996690,14,31),(0x3bb2a096eb45193b1dc,14,39),(0x41ecfcd90d3ba9117f32,14,48),(0x3ddc907a544756261710,14,52),(0x32eaa95954a47a8248ba,15,43),(0x9a2d0e5e15a075a561e4,16,43),(0x5ff6186da1f830a93bf6,16,58),(0x215941712890e785f008,18,24),(0xd4c49b4ed88ac1f1786,18,43),(0x3e957d862eacf64b2978,18,51),(0x3bbca5e4d131e1d65a62,18,53),(0x294d7d19679f95bfff1e,18,54),(0x1a648ed3dbbcd61fac5c,18,58),(0x3ece8a1213447173970,19,33),(0x39fa9434d9b493b05742,19,43),(0x53496529951fcd95042c,19,46),(0x2382998b06e67edee866,19,58),(0xf0994803b168f8059a7c,20,35),(0x301d0e305bc41d9af696,20,58),(0xcc77cff77704e74c580,22,35),(0x16c497207886a632448,22,39),(0x46099c3bdc4758502c12,23,58),(0x2141649cadeeddce334c,24,25),(0x8d1cf0ddd378e9c761f0,24,35),(0x1ac7971bab5f1b29394c,24,36),(0x830cf1d7e6054c7f148,24,45),(0x196d60ee4ace6d02c702,24,58),(0x84dcc8f1ee739b1a6f2,24,59),(0x1f6f65cd1ddd8beba904,25,46),(0x53f1b09f632d1902e1fa,25,60),(0x4085b0ab2257a1e42d88,26,35),(0x6af3528a2fca963e14b4,26,43),(0x16a531457b094d49c844,26,46),(0x49c4b0f6b64662933f7c,26,59),(0x800a95d8e2288acffa0,29,31),(0xb6dbe633a87363b29f4,29,46),(0x21c7c624843f3082bb9a,29,58),(0x51b74c8a5ab9fbfe0494,31,58),(0x61dba5915afb63965c7a,31,60),(0xa05ec94d367d952a7498,32,52),(0xbc9fa69d531befa6819c,33,36),(0x4847871c0908893951c,33,39),(0x51cd7a56fe7a5d87629a,33,52),(0x339747db927179a3f726,33,58),(0x2e1bd83375c87854504a,33,59),(0x15389e3abb5643147f78a,35,60),(0x2510fc3fd3f88a828951c,36,56),(0x1f9486991d60e7b61d7,39,47),(0x44153040d54669b109a,39,53),(0x45bb5ae91ab6c408a09,39,54),(0xfd4934ccdc920c0b9aa,39,55),(0xd8b0435626fb6af18ab,39,56),(0x444c59e326a9b3c694e,39,60),(0x3bdd3433b79f0951780,41,58),(0x597c4d6285880651d61,42,60),(0x70a89c5dcff7c6bad5,43,43),(0x105bff991a95fff2157,43,56),(0x135d00610b8339bc2782,45,46),(0x7f586393b46d16e72c80,46,52),(0x653707967242625e8ad9,49,52),(0x5c04aa2b898c30f2ade7,51,51),(0x66ffdde9a3a6b9ca693f,54,59),(0x137f2e05751344ae42757,55,55),(0x9dfa5c6369cd4b231d8,57,57)]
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
theorem conclusion : AffineWireTree.Solves t7228 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7228

namespace W113Vega13.C00.N7230
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7230
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7230.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x16be0fbbd6c10,0x1101210000,[.raw 2 0x3f5ddff 27 0x137020f3b0f2d0f2b1423081f081602120810040e1e0c0a032317]⟩,⟨2,0x10fcd08d49bc,0x1100100121100,[.raw 2 0x17df75f 12 0x12b020c040135012f012e06]⟩,⟨2,0x2a88863b51f6,0x1101211000,[.raw 2 0x3f5dd7f 29 0x1370203040f3b053a05380a2d0a2b14240a23041602120610080e1917]⟩,⟨2,0xfc678aa3ebec,0x110101010002,[.raw 2 0x35dddff 10 0x13102013a020c020306]⟩,⟨2,0x2cf16581ea22,0x110101011002,[.raw 2 0x35ddd7f 10 0x131020304013a020c04]⟩,⟨2,0x12a4272057396,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5f1c850f0f46,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x4f105daec8ae,0x110101021110,[.raw 2 0x35ddf57 8 0x139020204012d02]⟩,⟨2,0x6f3729571ac6,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020139020204]⟩,⟨2,0xa7cee590be70,0x101201010011,[.raw 2 0x377ddf5 10 0x1340201040138020304]⟩,⟨2,0x485b7a04a000,0x101201010001,[.raw 2 0x377ddfd 10 0x1340201380203020106]⟩,⟨2,0xac21063dfd6,0x1101101011002,[.raw 2 0x175dd7f 16 0x134020c020306013b013a0138020308]⟩,⟨2,0x1b8a8db17fda,0x101001210001,[.raw 2 0x377ddfd 12 0x13402230401380203020106]⟩,⟨2,0x282defed553a,0x101001211001,[.raw 2 0x377dd7d 12 0x13402230203060138020104]⟩,⟨2,0x36802d53172,0x1101001210001,[.raw 2 0x177ddfd 12 0x1340223020c06012f020104]⟩,⟨2,0x8b1553ae9d4,0x1110010201111,[.raw 2 0x15f7f55 27 0xf3b0f2d0f2b1423081f081602120810040e1e0c0a032317013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7230.length) := [(0x48cdfb4926524,1,46),(0xc82fbd88062,2,39),(0x182e6252f762a,2,58),(0x2d1bca2616650,3,13),(0x34508eb2b3cac,3,15),(0x78c4837d78634,3,24),(0x47646c1fc4608,3,26),(0x8becc0eeb76ec,3,29),(0x1b95fba37b66,3,41),(0x7b33b3e614e8a,3,51),(0x2baf15ad6750,12,13),(0x475bcac741e8,12,18),(0x8d043cefda94,12,19),(0x2379c7bb56fc,12,25),(0x56be9a560e938,12,26),(0x11f04cba642e0,14,20),(0x49eadf4fc390,14,22),(0xa83e8295e3ea,14,48),(0x37ecef46103ce,14,52),(0x9266074b32aa,14,55),(0x26de471cb3b38,15,36),(0xbf0c878ad628,15,52),(0x2493b96295d66,16,43),(0x6462d13e3b52,16,54),(0x2835f3b710244,16,59),(0x1a35307fbbb44,18,43),(0x173e1b772ffc0,19,43),(0x4d613aa317a2,19,46),(0x28ee5a1b79996,19,59),(0x2b89d8762beea,20,59),(0x30e8c9a079882,22,43),(0x436e908dce2,22,46),(0x42447ce2e692,22,59),(0x8ee35db23d2c0,24,35),(0xbab71d4f21de8,24,36),(0x34193496237c,24,39),(0x14577db68b872,24,45),(0x10e730df6d97c,24,51),(0x1dfa53b4b6d1c,24,52),(0x1faa1bc769490,26,52),(0x745f6d8486ae,26,59),(0x1879e1f72428,29,31),(0x5de9834a7d54,29,46),(0x2df8d2dab590e,31,52),(0x140747ca585e8,31,57),(0xff04e2c19a76,31,59),(0x29f9eec4ee5c6,32,52),(0x3ab4f6d2a5a10,33,35),(0x1ae027815b64,33,39),(0x147f2e38527de,33,48),(0x6f780b2d6df4,33,50),(0x4a9bf544b70,33,52),(0x54a467730720,33,55),(0x3429a3b2f8436,34,43),(0x820b54e2ea2da,35,57),(0x4e18c5d450afe,36,43),(0x8b49f558384f0,36,49),(0x1be4642e5a39c,36,51),(0xbfa2901a82638,36,56),(0xda56b7efe57e4,36,57),(0x2dd8e442cd82,39,46),(0x1a3fcc2b6ee5,39,55),(0x3774bb73f09d,39,56),(0x36371e8287b46,43,52),(0x282c448737549,43,58),(0xc1731297bb15,44,46),(0x5450ef1a0fad8,45,45),(0x28a096f5dfb6a,45,54),(0x18e4ad3190381,46,46),(0xbf82de18301a9,46,52),(0x4e4488041b6e7,48,55),(0x727ddc08e5a4f,49,52),(0x8af4d007174c4,52,59),(0x679da19abcc23,55,55),(0x39b6c75975b50,58,58),(0x4e85d0ff1214d,58,59)]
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
theorem conclusion : AffineWireTree.Solves t7230 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7230

namespace W113Vega13.C00.N7232
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7232
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7232.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x355a5,0x110101010002,[.raw 2 0x35dddff 10 0x13102013a020c020306]⟩,⟨2,23569,0x110101011002,[.raw 2 0x35ddd7f 10 0x131020304013a020c04]⟩,⟨2,0x2ec4b,0x1102110000,[.raw 2 0x3f5f5ff 8 0x13702013c020c04]⟩,⟨2,56968,0x1001102110000,[.raw 2 0x1f5f5ff 6 0x13202013c02]⟩,⟨2,18985,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,56692,0x1101210000,[.raw 2 0x3f5ddff 10 0x13702013c0222020c06]⟩,⟨2,91561,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,34209,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020135020c04]⟩,⟨2,23445,0x1020110101100,[.raw 2 0x1fd775f 8 0x138020304013502]⟩,⟨2,4227,0x1210101110,[.raw 2 0x3f77757 12 0x13b013a0139060131020c04]⟩,⟨2,10123,0x1001210101110,[.raw 2 0x1f77757 8 0x13b020104013102]⟩,⟨2,3231,0x110101021110,[.raw 2 0x35ddf57 8 0x139020204012d02]⟩,⟨2,0x1e858,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020139020204]⟩,⟨2,84872,0x101201010011,[.raw 2 0x377ddf5 10 0x1340201040138020304]⟩,⟨2,22396,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,23335,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,11276,0x1110010201111,[.raw 2 0x15f7f55 10 0x13c0222020c06013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7232.length) := [(6206,0,0),(11995,0,1),(12595,0,2),(12546,0,3),(12099,0,4),(12544,0,5),(12533,0,6),(12489,0,7),(12939,0,8),(12402,0,9),(12702,0,10),(12240,0,11),(12486,0,12),(5402,1,1),(12176,1,2),(12293,1,3),(11300,1,4),(13337,1,5),(12774,1,6),(12510,1,7),(12930,1,8),(13021,1,9),(12985,1,10),(11789,1,11),(12445,1,12),(0x1516f9,1,46),(5978,2,2),(0x2a51d1,2,3),(12780,2,4),(12075,2,5),(12158,2,6),(13138,2,7),(12694,2,8),(12009,2,9),(12561,2,10),(12433,2,11),(12421,2,12),(6198,3,3),(12249,3,4),(12558,3,5),(12573,3,6),(12351,3,7),(12579,3,8),(12518,3,9),(12580,3,10),(12350,3,11),(12446,3,12),(0xddafc,3,24),(0x1274ad,3,46),(0x1facde,3,53),(0x77308,3,54),(0x284bb,3,57),(5725,4,4),(13631,4,5),(12958,4,6),(11776,4,7),(12630,4,8),(13361,4,9),(12743,4,10),(11897,4,11),(12507,4,12),(6093,5,5),(12130,5,6),(12775,5,7),(11737,5,8),(12421,5,9),(11946,5,10),(12999,5,11),(12454,5,12),(6118,6,6),(12922,6,7),(12337,6,8),(12219,6,9),(12357,6,10),(12689,6,11),(12500,6,12),(5852,7,7),(12676,7,8),(12769,7,9),(12635,7,10),(12343,7,11),(12428,7,12),(6446,8,8),(11748,8,9),(12589,8,10),(12566,8,11),(12477,8,12),(6302,9,9),(12036,9,10),(12870,9,11),(12472,9,12),(0x14194d,9,46),(6236,10,10),(12682,10,11),(12480,10,12),(6093,11,11),(12501,11,12),(6226,12,12),(0x4e4fd,12,17),(99793,12,24),(34012,12,43),(0x167c67,12,46),(0xc1d14,12,48),(0x2a5338,12,54),(19830,14,22),(0x1bf47,14,46),(95789,18,43),(0x35164,19,43),(0x92e5a,20,35),(0x472bb,22,35),(0x1a6fd,22,43),(0x29bdf,22,46),(0x2cefc,22,52),(0x1a7049,24,35),(0x1332e0,24,36),(13722,24,39),(0x5fe26,24,52),(99286,26,43),(0xbf663,29,35),(1954,33,39),(0xc7ae5,33,52),(0xadc35,34,43),(0x1005a8,35,43),(0x13493e,35,51),(0x10a0c7,35,55),(0x90cfb,35,57),(0x14c61f,36,43),(0x1eb83c,36,49),(0xd95bf,36,50),(0x106832,36,53),(0x775a8,36,54),(0x7c818,36,55),(0x15543a,36,56),(0x1c699d,36,57),(40055,39,49),(4777,39,50),(47470,39,53),(19592,39,55),(2600,39,56),(0x71a3c,43,50),(0x24174,43,58),(24070,44,46),(0xbf8f5,45,46),(0xdd35c,45,52),(0xc4575,46,52),(99150,46,53),(0x18715,46,58),(0x534cc,49,52),(0x18b4e,51,52),(50581,51,55),(0xae277,52,53),(0xbdc85,52,54),(0x35f07,52,56),(29660,53,58),(0x116e72,54,58),(0x3f6fb,54,59),(0xe53b5,55,55),(0x71dda,56,59),(0x680db,57,57),(0x685af,57,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1017,![9,37,39,-4,-11,2,16,-40,-5,9,-4,8,0]),(41849,![1,2,-4,-4,1,3,-1,-3,2,-3,2,-1,0]),(4,![11,40,-7,7,40,-29,-15,16,-13,-20,-14,20,0]),(236,![15,0,16,6,-20,-29,0,6,40,-33,18,-7,0])]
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
theorem conclusion : AffineWireTree.Solves t7232 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7232

namespace W113Vega13.C00.N7233
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7233
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7233.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0xb9f057725aaaed849a9a7d5c,0x1002100111000,[.raw 2 0x1fdf57f 21 0x13c020304053a0535052c0220021f0218040e0f0f]⟩,⟨2,0xd9ce722e63f78d4ad19865e,0x1002100110000,[.raw 2 0x1fdf5ff 21 0x13c02053a0535052c0220021f0218040e1e030f11]⟩,⟨2,0x1b0e081d86ddb3ecf85f5e6ae,0x1001200110000,[.raw 2 0x1f7f5ff 22 0x13c02012a01290128012701261421461f141a01af11]⟩,⟨2,0x1a6e241cbcba521d4a556d11a,0x1001100210000,[.raw 2 0x1f5fdff 23 0x13c02012a022802982314212e1f141e141a0a0e01a511]⟩,⟨2,0xee164476f9aa1e551107a9de,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x16633d7480c811972b5f2da26,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020139020204]⟩,⟨2,0x8cb88dac70c711be4a775fc,0x100100121100,[.raw 2 0x37df75f 33 0x12b021e3c2d390f380a371e364b31018c2e02260621021d361602150a0e019b1b]⟩,⟨2,0x2ddce931df8b852edb2b3c50,0x110101210000,[.raw 2 0x35dddff 29 0x1e13c4b3602ac310229032702ac2332203c1e03a911013a020c020306]⟩,⟨2,0x425f19d2a529f8226047428,0x1001010121110,[.raw 2 0x1f77757 16 0x13c013a0136020c040302020c013102]⟩,⟨2,0x681927d89c1f7bda138d16d8,0x1110101010002,[.raw 2 0x15dddff 10 0x131020c04013a020304]⟩,⟨2,0x6443b3fc4bc703e27fe6dfe,0x110101021101,[.raw 2 0x35ddf5d 18 0x1310203020206013c013a0136020c02030a]⟩,⟨2,0x9e812cf9a85d3977de229f58,0x1001010120010,[.raw 2 0x1f777f7 18 0x13c013a0136020c02030a01310203020206]⟩,⟨2,0x16a421202d119eed843a7d02,0x1001010100112,[.raw 2 0x1f777d7 10 0x13a020c040131020304]⟩,⟨2,0x5ab91affb871468a5990ffec,0x1001010101112,[.raw 2 0x1f77757 10 0x13a020c020306013102]⟩,⟨2,0x5d6e955281b962fec9fc992c,0x1001010200111,[.raw 2 0x1f77fd5 39 0x13a020c047d3c04f139323701e13101e12f322b102804276424078423018c201e1e461209b01b]⟩,⟨2,0x1bcc44c53ef80608557a18f4,0x110201010001,[.raw 2 0x35fddfd 8 0x13102013b020104]⟩,⟨2,0x3e9b77ba204e657dfeecabe2,0x10110201100,[.raw 2 0x3dd7f5f 12 0x12f0201340223020c020108]⟩,⟨2,0x4100443675ba9cb212f37a76,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020135020c04]⟩,⟨2,0x1c42cd121d372fc1c407f83a,0x1020110100100,[.raw 2 0x1fd77df 8 0x138020135020304]⟩,⟨2,0x666c32137ace8e56a2ee7f8,0x1101001210001,[.raw 2 0x177ddfd 12 0x1340223020c06012f020104]⟩,⟨2,0x232af376b1ef68b7265f3b2,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c02013c0203020206]⟩,⟨2,0x58356f53acbf537273ce8312,0x110011020111,[.raw 2 0x35f5fd5 29 0x5380a3605330531052b04210220021f041a0219060e1417013c020304]⟩,⟨2,0xcc86093a375b531aef9005c,0x112011000111,[.raw 2 0x35f5fd5 21 0x53a0535052c0220021f0218040e0f0f013c020304]⟩,⟨2,0x50b23c9ba93dc898c8f15ea,0x110011021111,[.raw 2 0x35f5f55 21 0x536052d02210220021f021a020e0a030a11013c02]⟩,⟨2,0x47880af99e4e8dfa03c099e,0x1010210100110,[.raw 2 0x1df77d7 10 0x1380201040134020304]⟩,⟨2,0x3b40b1b6eaf378cc269c2a6,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1ba3bc79c00c514f18d6f95a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x3035c6c28040eec6b21f57c6,0x111021000011,[.raw 2 0x357dff5 12 0x12c02012f012e012b020c08]⟩,⟨2,0x1a712b4ab1be3dae737e43e,0x1011011020011,[.raw 2 0x1d75ff5 33 0x1e3c2d390f380a371e364b31018c2e02260621021d361602150a0e019b1b012b02]⟩,⟨2,0x262189c558831c5a0664258c,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x12e02012f020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7233.length) := [(0x12f2b4ab112bef60b8d490536,3,38),(0x157ec5256a4b4cd33f9838fa,3,40),(0x18361ea569b24087893b7ea8,12,39),(0x9c823c2ccfe7eef5dd94d854,13,14),(0x1cd0a4bbe42eee032eb6af6e0,14,14),(0x7be09d55cf2c0ddc101f8598,14,22),(0x1488e4bcb079d05cb04e0110,16,24),(0x153460598ad2ab4ed612b6574,16,26),(0x8fe970f0ba04c26cd49af6c6,16,43),(0x5a2c7799ea9783ff70f8100c,16,47),(0x7aed8294eb99d0ee39e24d0e,16,54),(0x176843784c4da129e15a4ac0,17,18),(0x68650a8bceb080cefb8f6f8c,18,33),(0xa08f981947f36a3ee1e9def8,19,33),(0x2d799bcf77e1cb26df8b7184,19,46),(0x6c260293b96309a35dbc4c48,20,35),(0x49f8337df3d65ac44c152204,20,54),(0x33748017a155a924f147f1594,24,35),(0x15eac0f183d21b05ca3b9ae28,24,51),(0x13454e00e47a4bdcb68756e0c,25,26),(0xffdc38921be1c507987d8976,25,58),(0x90952023d4370ea55777d8ac,26,26),(0x29414df2e5e0031f436b41ce8,26,35),(0x2849e95c07286bdba70807228,27,35),(0x1d0667baec51ef4b60be11f7a,27,54),(0x876e7c67bc6dc591760b1180,29,55),(0xef297ba158509ce49626ac2c,30,31),(0x3f05c60e3d916c73ee41496e,30,43),(0x36331d7e97d3e4dba35d9da8,31,32),(0x7a9f45e5d10da8e66450d1a,31,40),(0xe6cdf581991fea4299c07a,31,43),(0x3e7b7f89d0ce209bd183e8148,31,47),(0x13c4b8ea2c4d4d1c187c78224,31,51),(0xd4533fa7a0f2d4609508bf5c,31,54),(0x5e77c4927e246ef29e45334e,31,56),(0x1c2714af79447d44dd5b70624,32,33),(0xd7631629b13397d624725c0,33,39),(0x19e192ae473045ee5476e8488,35,38),(0xd0fa1d002f098d2d4a6a7f5e,35,39),(0x17db31e224dfed940c7bc30e,36,38),(0xa2a27bb69eda756944a5de8,36,40),(0xa95ef4b991b850a97f038804,38,60),(0x1155be01915865791408f63f,39,46),(0x1cd3d73b6eba027e8ec69414,39,50),(0x4c1d2b94da61d426ef496a1,39,56),(0x490c0bc39f3ca7d86dee4321,39,60),(0x2f93d5fa43f7ed19634a761a,40,45),(0xc5992ed7a32dc757c53bd47,40,46),(0x18eb762b027cc258456e2a92,40,49),(0x1ad66503e21d0298b2352adb,40,51),(0x125cefc7cd4cde054fe6e137,40,54),(0x2d003fed06e2402f3298435d,41,46),(0xb0f7e159239aa3f846c7ecd,41,51),(0x89502df217cc6cea36d3bb5,41,54),(0x6f16e260f56a58b986c6c020,42,43),(0x47fbe407858331aac737d4c7,42,47),(0x3cda91eb65b56c3493088773,42,54),(0x249192fb5c44a39bcbd9f2c5,42,55),(0xc8323786d69fba3daf0d472,42,56),(0x10440b4238ad7070eb36903f,42,58),(0x2e0f8a3d849bcc4c52b9f09fc,47,56),(0x74db9fc9015afc553c606c67,55,55)]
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
theorem conclusion : AffineWireTree.Solves t7233 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7233

namespace W113Vega13.C00.N7236
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7236
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7236.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0xebc9048d4ff9b1550f4d95774,0x110101010002,[.raw 2 0x35dddff 10 0x1310201390203020106]⟩,⟨2,0x518b6a15801ef267c4e9af916,0x100101011002,[.raw 2 0x37ddd7f 19 0x13b0205391e381e35012a0a1a0c160a013c0f]⟩,⟨2,0x7ab3e4d85d67644bce09152ba,0x100201011001,[.raw 2 0x37fdd7d 30 0x13b0205395a381e371e361e2b012a181d161a3c140c13180e0a0101b419]⟩,⟨2,0xd9ca583bfa52455012979604,0x1100201011001,[.raw 2 0x17fdd7d 25 0x13b020c040a39053705360a2f052b041d0414020e14010f13]⟩,⟨2,0x7ed5bb7131985ad2ec8ac573e,0x121001010011,[.raw 2 0x377ddf5 8 0x135020138020304]⟩,⟨2,0x82a8777b497c632b1dd769994,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x34cbe8b4380bab37b47e65620,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b02053a05360f32142c1e240a23081602150a0c1913]⟩,⟨2,0x47b09f03c229caa8ad7c6ef86,0x1101210000,[.raw 2 0x3f5ddff 19 0x13702053b052d0a23022102160410020e0a0f]⟩,⟨2,0xb72e634cb60cfe6eb70ce5e,0x110101211010,[.raw 2 0x35ddd77 23 0x53b053a053705360220021d021604100a010a13013902]⟩,⟨2,0x7be788857f07fc362701f7f0,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020135020c04]⟩,⟨2,0xe182d1a19c2a9ed6af18707c,0x10210101100,[.raw 2 0x3df775f 10 0x12f020134020c020106]⟩,⟨2,0x1d9f67a2e904f5a9085c7726e,0x1000110121100,[.raw 2 0x1fd775f 12 0x138012e012b020308013502]⟩,⟨2,0x1256f0aa6676e0be7c0fa0bde,0x1020110101100,[.raw 2 0x1fd775f 8 0x138020304013502]⟩,⟨2,0x9e1b8005ec04727a362e9110,0x11011020011,[.raw 2 0x3d75ff5 12 0x135012f012e06012b020c04]⟩,⟨2,0x18ea4d29b07a0465825cc9efe,0x1001010101112,[.raw 2 0x1f77757 10 0x1390203020106013102]⟩,⟨2,0x28cfe1d932685c65fe2d7d050,0x1010210101110,[.raw 2 0x1df7757 10 0x1380203020106013402]⟩,⟨2,0x2664af2612b8b45c3a377259e,0x111001020011,[.raw 2 0x357dff5 12 0x135020138012e012b020308]⟩,⟨2,0x64cd1092504b1d6871ac80e8a,0x1001020100101,[.raw 2 0x1f7f7dd 32 0x1390202843b0381360328042732210a1f1e1d1e1a14181e1768141e10039a19]⟩,⟨2,0x5af24e50a3047b81e9f1d2a2,0x1101001210001,[.raw 2 0x177ddfd 12 0x1340223020c06012f020104]⟩,⟨2,0x5d424130d5daef0c97c2cc142,0x111021000011,[.raw 2 0x357dff5 12 0x12c020138012e012b020308]⟩,⟨2,0x90f5f996d687c51e4563443c,0x1110010201111,[.raw 2 0x15f7f55 19 0x53b052d0a23022102160410020e0a0f013702]⟩,⟨2,0xf4cd83eff3937e73c00b5ca,0x1111021000011,[.raw 2 0x157dff5 12 0x12c020c04012f012e012b06]⟩,⟨2,0xc359da5b56b40664da3b4d6a,0x110100121100,[.raw 2 0x35df75f 8 0x12b020a04012e02]⟩,⟨2,0xb2f737c83ca0074a72f76a48,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x12e02012f020b04]⟩,⟨2,0x130a9ab1123a13bdbffde81b8,0x1001011020011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,0x32943c9c72f245560e38a80b6,0x1100100121100,[.raw 2 0x17df75f 12 0x12b020c040135012f012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7236.length) := [(0x3923d0ba45de61fb936742388,1,38),(0x61ae0f0f639ceda95148fbc16,2,39),(0x21c5e28db963832e2a3fdbe68,13,22),(0x6ea64dd3052695d7565157ca8,14,14),(0x34115f4f41dc59b72c5c2708c,14,19),(0x53111ac7986ccd955ad9f50f4,14,25),(0x1077ece2dfb912ce3face672,14,39),(0x4a65cb4c6b062eeed4b4424d4,15,16),(0x97f7f908113cec27e769ab1dc,15,43),(0x1aeae5b04f11d79aaf3f9bee18,15,59),(0x27703cde49ec34b20eb98c3b0,16,43),(0x5934b7e44c1088f88f6dfd110,17,25),(0x6a188eea45fefb8cb2a39e9d4,17,26),(0x7540d59ef1008ddc3621fd682,17,43),(0x1647daba7e957b891d7dbca38,18,26),(0x5692a76139760ce33d2380c18,19,33),(0x1b8af8f1c5b1ae35e37971dc0,20,39),(0x13e5041ed6686d25596762ebf4,20,54),(0xfab451ca66f00f7d306e3c16,20,59),(0x63ca2d012981e1092f48eec4,22,40),(0x1cbc8d2819427196129041728,24,25),(0x4ade128ec60d1fc1fd1b74a6,24,39),(0x9d9621338d97068e277f21262,24,58),(0x2d95e9a74182db886bc451dcc,25,26),(0x13e844f0b2b462250bbee1b6,25,53),(0x35c77d826034881019e054578,26,26),(0xe509876d00daa26147a9e9e7c,26,35),(0x8878843c0c75b0ad27722b9f4,26,51),(0x11fb9ce4da2658c577751e0db2,26,54),(0x1113396cf2882c24d8c8ddc9d0,27,54),(0x5542e1b80fba573b3f184d400,27,58),(0x7fd7d50e6cf1fdfd55fef5a7a,27,59),(0x562cc19ba16987f502fb59f90,29,29),(0xab01532f17c59b9d201000d78,29,46),(0x20b21b2c11b15477381bdb10e,29,48),(0xa1341b886cda79fe57c28a54,29,55),(0x1a21dd9e3da8b017964c9941a,29,58),(0x21d032e253903f185d42408990,29,59),(0x89301535262a86a395cd11ad0,30,43),(0x1320ba3881d2201995bb7c8ea,32,42),(0x8dba66b835b6df62a4315034,33,39),(0x50cfc46b28f70f69ed9d97d4,33,41),(0xb03c21d8ab35f2430e77a464,33,42),(0x1df609bb3cc8db3c8ac5183bc,33,54),(0x14467f58af527c08b177a1d236,33,59),(0x515b5f595a44b9910d81f59f,38,50),(0xb72aa8eb2811d729685f6b21,38,55),(0x4cd7c7ea30dd1a335c56a476a,38,59),(0x60270409914cadb50d9b127e,39,46),(0x9167abc790e222df38d8e388,39,50),(0x3a0fd471d3e33dd9a02da792d,39,53),(0x8b0eb6b338ce74ab75d88920,39,54),(0x25a962034b45ad6f02f741e89,39,56),(0x7711c82fefe7a1698aee31c9,40,46),(0x100cacea7b6aac7c2309f84dc,40,54),(0x2c5f2e7baafba18300ca91a2,40,56),(0x200647cddb1fa6827b1be95a2,41,46),(0x1089fbeb1ceeb46bfbd640bbc,41,54),(0xbc51abbfa0e1c271ea23eae0,41,55),(0x2858bda04895ddb80f336e9c,41,58),(0x1a6cc86895e944bc536508a89,41,59),(0xd196c904905303a085cc97b7,42,54),(0xcf95a6df98fb2f2c38ba87f9,42,55),(0xd2bb8d1c9b0d433cdb1fe631,42,56),(0x361a531b07dc5e1b100078e002,55,55),(0x25891bcbaa1e4f5ea5181810b3,56,56)]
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
theorem conclusion : AffineWireTree.Solves t7236 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7236

namespace W113Vega13.C00.N7238
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7238
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7238.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x78c172646fb69b4b2b78,0x1001010100112,[.raw 2 0x1f777d7 10 0x1390201040131020304]⟩,⟨2,0x11304b81a59b406d2f16c,0x1001010121100,[.raw 2 0x1f7775f 10 0x13c0202040131020104]⟩,⟨2,0x1214a7ebc9245f190ef80,0x120101010001,[.raw 2 0x37dddfd 8 0x13102013b020304]⟩,⟨2,0x213278569ec8f20cfc60e,0x120101011001,[.raw 2 0x37ddd7d 8 0x131020304013b02]⟩,⟨2,0x4656c2acd5100c4733320,0x1001020111000,[.raw 2 0x1f7f57f 32 0x13c0201af39643801af36642e642b0b2a04290196246e2101961f461b05d517]⟩,⟨2,0x17e36569d8f380340956a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5ad1a4d63f28ac9a484c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xaa20f353c0eb78fba328,0x1001010121000,[.raw 2 0x1f7777f 17 0x13c020538052b0421021d0219020e0a0d]⟩,⟨2,0x9a0f86dffa06406c8588,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b02053a05360f32142c1e240a23081602150a0c1913]⟩,⟨2,0x64647f255f3aedd30d46,0x1101001210011,[.raw 2 0x177ddf5 12 0x1340223020c020108012f02]⟩,⟨2,0x38cc9fcf6497de2676074,0x102101010001,[.raw 2 0x37dddfd 8 0x13402013b020304]⟩,⟨2,0x115643c802f40a4fe4474,0x101201010001,[.raw 2 0x377ddfd 10 0x13402013b0224020306]⟩,⟨2,0x89aa9e212f9827957a,0x1020110100100,[.raw 2 0x1fd77df 8 0x138020135020304]⟩,⟨2,0xb5edfb68f42e4454f6ee,0x1020110101100,[.raw 2 0x1fd775f 8 0x138020304013502]⟩,⟨2,0x57225380b4300d5435b2,0x1010210100100,[.raw 2 0x1df77df 10 0x1380201340203020106]⟩,⟨2,0x1656273418c092b570f6a,0x1010210101100,[.raw 2 0x1df775f 10 0x1380203040134020104]⟩,⟨2,0x7ce587ec6411218920a4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xc397ac4c9eff0bd95814,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x33bab5362dcf2bfba52c,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x198f62559a873122f0a4c,0x1001001211001,[.raw 2 0x1f7dd7d 12 0x13a020138012c012b020108]⟩,⟨2,0x11a88acae02368aa2048c,0x1100100121100,[.raw 2 0x17df75f 12 0x12b020c040135012f012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7238.length) := [(0x18575f50721c62971f200,1,39),(0x1783910f5b831513e6f68,2,39),(0x16a326ae693a086212ed4,3,54),(0x10e79e5bfbb5e0e9b5b634,3,56),(0xd78f1be0cf74d039bdf4,12,13),(0x37702ed5e8d8310662dc8,12,17),(0x13e6f8a9549a70f4eb6bd0,12,33),(0x31fa441d507a6c2a59774,13,52),(0x1f9bb79841d747fc109cc,14,18),(0x899fc3ace32149646250,14,31),(0x1c50169cfa8b4dd06e9c,14,39),(0x3f3edfe49313a2bd8531a,14,44),(0x5209980152e3910c6d1f0,14,57),(0x4af925e315982c855d2e4,15,58),(0x58e129ae1c91aec923a36,15,60),(0xb42fd0547077389d7ccec,17,36),(0x5a7df4c6b104e9df5970,18,33),(0x78612b08b20a9bbb93d20,18,43),(0x62ee9244ac6084f60e4ec,18,46),(0x4a67e226164b65e88c644,18,54),(0x5918a48d599fb93a1c382,19,43),(0x1f5f67bbadc26a51f425e,19,46),(0xac91f157b2cce008f2d6,19,55),(0x11f84669945a3ff737b56,20,54),(0x34553df54f2488a3ed5f6,21,57),(0x6676e56cc9ada7b135a70,21,58),(0x1ff09994eacf8a8b35a48,22,46),(0x84656f23d890b68a4aa48,22,54),(0x43a24d2042bc44ec5faf4,22,55),(0x27e9e582b6b56ee68076a,23,43),(0x7e29730f5b2401dcad188,24,35),(0x54ea12d208240307506e,25,58),(0x1b35ed50066d37079fde0,26,57),(0x8b0c3f65b5d11d4331f6e,26,58),(0x54e5adf683025f1849f12,29,46),(0x6f788f580badc800e83e0,29,55),(0x2c5f853cf3bbe4c31658,31,39),(0x218f5615290139ef6702e,31,43),(0xf72a8d52c0909091ced4,31,49),(0x4d320c5d3d3171b306b72,31,54),(0x4b6d54a75e1dc438cb034,32,52),(0x15bd6efce61dc2a49d37f4,33,35),(0x205b0680d348336a6520,33,39),(0xff8b2e112833a0080952,36,38),(0xb4f3e6fd656572c1ba2,36,39),(0x520b08ca9ed96de530e2,39,46),(0x23c8307e74441b1f0455,39,54),(0x1353e5cad513d39f4c4dc,39,55),(0xacca5d9afc0de7a4c048,39,56),(0xfb87450c4f115c0e44fd,39,57),(0x1a996600dd2eaedc2c45,40,54),(0x23e8fb1f4cdde6711b11,40,58),(0xa499620b6241d165c27,40,60),(0x227aab433250c0bb945b,41,58),(0xbb37c3c7db73c6d9e6d84,43,43),(0x135dfb4ccdc1c8580970e,45,58),(0x19bec7c40aecb2cce8929,46,53),(0xba47ca6251b0b5b7bf902,46,60),(0x7b38b22126494cc1864f2,49,52),(0x1ec294ff18937e968f733,50,60),(0x452d007172e4a86e3384f,51,55),(0xc5e027959e87a9c24f1a0,52,52),(0x105a169cc9735362456342,52,53),(0x41e4f8139f3b0baeea2a1,52,54),(0xff2c1d547c55513dd92b2,54,60),(0x7af1d374e7839530f906b,55,55),(0x29585f8e77407a7381677,55,57),(0xcbc1fcd49fdd3a6a1514f,56,60),(0x11189313c0dc203adb77ad,57,57),(0x937ca34df941ad5827e83,58,58),(0x39ea9bb3e7bb796a7ecb1,60,60)]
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
theorem conclusion : AffineWireTree.Solves t7238 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7238

namespace W113Vega13.C00.N7239
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7239
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7239.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 35 → CachedRows.Data := ![⟨2,0x5c49b16bca4d0a0b4f7cae,0x101201010011,[.raw 2 0x377ddf5 10 0x1340201040138020304]⟩,⟨2,0x14c73e98b773d1f27e97d2,0x101201011011,[.raw 2 0x377dd75 10 0x1340203020106013802]⟩,⟨2,0xd51ea206b9bc82c78afdf6,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xa1c685680e47b9a76cfc7e,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13002013c01390136020308]⟩,⟨2,0xf8baa6387f05f9f407e252,0x1102111000,[.raw 2 0x3f5f57f 16 0x137020304013c01390136020c02030a]⟩,⟨2,0x237742bfc46449ce6199128,0x120101010001,[.raw 2 0x37dddfd 8 0x13102013b020304]⟩,⟨2,0x52d76ddb63dc2265735936,0x1001010121110,[.raw 2 0x1f77757 12 0x13b012e012b020308013102]⟩,⟨2,0x489df5079b8240e25322c,0x110101020001,[.raw 2 0x35ddffd 12 0x13102013b012e012b020308]⟩,⟨2,0x27fc4bdd7225c8f12d0e0,0x1101210000,[.raw 2 0x3f5ddff 16 0x13702013c013901360222020c04030c]⟩,⟨2,0x304bd73be847edd0341308,0x110101010002,[.raw 2 0x35dddff 10 0x1310201390203020106]⟩,⟨2,0x1e28675f2c03dfbc244576,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x9d3de6491e209e698f4d42,0x100101210001,[.raw 2 0x37dddfd 12 0x1340224022306013b020304]⟩,⟨2,0x3f08bc87b01f35e56a90ba,0x1101201010001,[.raw 2 0x177ddfd 10 0x134020c04012f020104]⟩,⟨2,0x64008730109e5885e87a6,0x110101210010,[.raw 2 0x35dddf7 23 0x537053605320a2414230221041d04100f110139020304]⟩,⟨2,0x30c5e16604b1533b6fd6ba,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020135020c04]⟩,⟨2,0x1814f81f5893024de90192,0x10210101100,[.raw 2 0x3df775f 10 0x12f020134020c020106]⟩,⟨2,0x55b9da91931358343ca3c0,0x1001010200101,[.raw 2 0x1f77fdd 23 0x139020a3a0f370a360a2414230421061d0a101e031913]⟩,⟨2,0x12ba51f3e790f076782fc3a,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d02013c020304]⟩,⟨2,0x1217091d09e00f7d328178,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013c02]⟩,⟨2,0x1cadd15eee8596baf10cca,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x1bba4821b48081e4eb8fae,0x121001010011,[.raw 2 0x377ddf5 8 0x135020138020304]⟩,⟨2,0x14df89c86ceeb7feb0e7da,0x1021010101110,[.raw 2 0x1f77757 8 0x13b020304013102]⟩,⟨2,0x38afe68fcf16a754f583e8,0x110101001112,[.raw 2 0x35ddf57 8 0x13c020304012d02]⟩,⟨2,0xe8c2c7e3f885bbf5b26c3e,0x1020110101100,[.raw 2 0x1fd775f 8 0x138020304013502]⟩,⟨2,0x3e8d287613d1c1c1c9a5f2,0x111021000011,[.raw 2 0x357dff5 12 0x12c020138012e012b020308]⟩,⟨2,0x2f929bc02c399d13f52116,0x1100100121100,[.raw 2 0x17df75f 12 0x12b020c040135012f012e06]⟩,⟨2,0x3f6d61e1dd7683e5eae478,0x110012000111,[.raw 2 0x35f7fd5 12 0x13c01390136020308013002]⟩,⟨2,0x9c85860fc51b9a31d710,0x111001020011,[.raw 2 0x357dff5 12 0x135020138012e012b020308]⟩,⟨2,0x2c39ba52cfa51308e8cc64,0x1011011200011,[.raw 2 0x1d75ff5 25 0x53c0a3a053805360a320f2c0a240219061602101415012b02]⟩,⟨2,0x39925c9a3592e505203a76,0x1110010200111,[.raw 2 0x15f7fd5 18 0x13c013901360222020c02030c0137020304]⟩,⟨2,0x262e76282d61d525c19e54,0x1110010201111,[.raw 2 0x15f7f55 16 0x13c013901360222020c04030c013702]⟩,⟨2,0xaa683357f023b1a21c95c,0x10210101110,[.raw 2 0x3df7757 10 0x12f0201040134020c04]⟩,⟨2,0x1c24164f5ec09684ecbfc8,0x1012010100110,[.raw 2 0x1df77d7 8 0x13b020134020304]⟩,⟨2,0x3ef845d3fd41e0d46284e8,0x1012010101110,[.raw 2 0x1df7757 8 0x13b020304013402]⟩,⟨2,0xd6290e9028f3e5c64ccdc,0x1001001211001,[.raw 2 0x1f7dd7d 21 0x13a020a3c053b053705360a33052b021b08101411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7239.length) := [(0x1f1f659997293b6fb4b614,3,38),(0x1be10d5b3ad5175323a3b48,14,14),(0x257b24e96a7a7cef59de60,14,31),(0x381436fbe689753d3288b2,14,44),(0x130259f7305d3df324ea47c,14,46),(0x291424bacb6003b07b28448,14,52),(0x1495e2850d3dafd44b73aec,15,43),(0x1e72ac156b2e6b3ae493a0,16,24),(0x3b035da0d976c7acf1a6de,17,43),(0xe630e914c7886339243a5e,17,46),(0x1cf6a1866aa46d781e22e22,18,43),(0x50426ed705fc44039aee9a,18,54),(0x373e2824542fd149e166a16,19,43),(0x3b1a73a82327b94090686d2,19,46),(0x27c70b6509d58fa35001cc,20,39),(0x60baf76bd6174df47c71ea,20,54),(0x26aeba7acafcd879b15eb2,22,39),(0x111fd98f627de6aee66935c,22,54),(0x192f249d43308c884960a82,22,57),(0x7594b5ca841efb765ebcea,23,43),(0x9208d0ee38034cd19cddfb8,24,35),(0x329267bffc1dbb121812aac,24,36),(0x114bee77ea08c1802bdd26,24,39),(0x14cd220744ba7ed9833bd9a,24,58),(0x9c5555c2f4557c5ba83a00,24,60),(0x4a319048c5e8ca1d512f6c,25,57),(0x43fdb8d88217c98443e5bc,26,43),(0x1db8139a627d88965b2a4a8,26,58),(0xa0e7c6822556c06e504a48,26,60),(0x29cb55190209932ef332fe0,27,54),(0x1868f3e2a87a33e5d20b8f4,29,54),(0x1918c334b9de84d24a32e0c,30,43),(0x63dc775ddfe409e38834c8,31,33),(0x1dfb872213997bf64d7c928,31,54),(0x130aaad31a23027b67ae4d0,32,52),(0x2b66b20dd11bfd5f7bd628,33,33),(0x698cd92ee621e8b99f01fc,33,46),(0x164c30b1eb72abe839eecda,33,52),(0x3e3cb1f9b6dd97f9608dc0,33,54),(0x11a33f2d4cc479836205776,36,38),(0x3da6d179f04df854906f3f,38,43),(0x12bbc0900a6b041ca31407,39,46),(0x22861738570a440e924b03,39,47),(0x62df6f13f32ddc57cfe8dc,39,55),(0x2fd4a2657f01195a2620f4,39,57),(0x3857aa3b279df08fc02129,40,54),(0x8d84419cae03cb2fdf7181,40,58),(0x1788de5753848c1c70c464,41,58),(0x2b647faf91b5fe553d3205,42,43),(0x10f5b73231e17bafc0c76f,42,54),(0x70c5f6dd05a46455181f1,42,57),(0x8d71ea9729733c72f27d7c,47,47),(0x537ad735ceea20fc5f729a,50,50),(0x475c46f71d83891769b6b8e,51,51),(0x27c7be7f1816ee2494de140,51,57),(0x89053f4646d11c1942bcaea,52,53),(0x537569ca9036e70067f96ce,55,55)]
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
theorem conclusion : AffineWireTree.Solves t7239 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7239

namespace W113Vega13.C00.N7240
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7240.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,6942,0x1001210101110,[.raw 2 0x1f77757 14 0x13a01390130020302010a013102]⟩,⟨2,69086,0x1001010101112,[.raw 2 0x1f77757 10 0x1390203020106013102]⟩,⟨2,0x2ebfd,0x110101010002,[.raw 2 0x35dddff 10 0x1310201390203020106]⟩,⟨2,25593,0x110101011002,[.raw 2 0x35ddd7f 10 0x1310203040139020104]⟩,⟨2,28096,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,64212,0x101201010011,[.raw 2 0x377ddf5 10 0x134020104012f020c04]⟩,⟨2,8054,0x1101201010011,[.raw 2 0x177ddf5 10 0x134020c020106012f02]⟩,⟨2,58700,0x1101210000,[.raw 2 0x3f5ddff 14 0x13702013a0223020c020302000a]⟩,⟨2,2664,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,22068,0x110210001111,[.raw 2 0x35f7f55 10 0x13a0203020006013202]⟩,⟨2,94972,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x12d02013a0206020306]⟩,⟨2,0x1bd10,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020135020c04]⟩,⟨2,70854,0x2101110000,[.raw 2 0x3fdd5ff 14 0x13702013a01390135020c04030a]⟩,⟨2,0x1d026,0x2101111000,[.raw 2 0x3fdd57f 16 0x137020304013a01390135020c02030a]⟩,⟨2,32350,0x1201110000,[.raw 2 0x3f7d5ff 12 0x13702013a020c0203020008]⟩,⟨2,16152,0x1001201110000,[.raw 2 0x1f7d5ff 10 0x13202013a0203020006]⟩,⟨2,7613,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,68401,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7240.length) := [(8284,0,0),(16927,0,1),(15805,0,2),(15865,0,3),(16270,0,4),(16258,0,5),(15167,0,6),(15515,0,7),(15365,0,8),(15787,0,9),(15910,0,10),(16358,0,11),(15931,0,12),(8746,1,1),(15792,1,2),(15864,1,3),(16549,1,4),(16275,1,5),(14872,1,6),(15002,1,7),(15564,1,8),(15342,1,9),(15927,1,10),(16671,1,11),(15848,1,12),(0x689b8,1,33),(0x10356c,1,54),(8020,2,2),(15941,2,3),(15861,2,4),(15879,2,5),(16030,2,6),(15946,2,7),(15979,2,8),(15981,2,9),(15859,2,10),(15899,2,11),(15910,2,12),(7984,3,3),(15906,3,4),(15924,3,5),(15956,3,6),(15954,3,7),(15907,3,8),(15985,3,9),(15877,3,10),(15907,3,11),(15911,3,12),(0xa78c5,3,26),(0x75e95,3,32),(0x1605a5,3,46),(0x10cc51,3,49),(0x1390ec,3,51),(0x13c7fe,3,53),(0x16c49a,3,54),(8050,4,4),(16239,4,5),(15441,4,6),(15735,4,7),(15345,4,8),(16004,4,9),(15896,4,10),(16206,4,11),(15964,4,12),(8100,5,5),(15466,5,6),(15733,5,7),(15323,5,8),(16076,5,9),(15706,5,10),(16195,5,11),(15903,5,12),(8416,6,6),(16432,6,7),(16639,6,8),(16050,6,9),(16053,6,10),(15351,6,11),(15936,6,12),(8209,7,7),(15993,7,8),(16265,7,9),(15821,7,10),(15535,7,11),(15889,7,12),(8692,8,8),(15330,8,9),(16463,8,10),(15534,8,11),(15979,8,12),(8220,9,9),(15587,9,10),(15797,9,11),(15847,9,12),(8057,10,10),(15838,10,11),(15910,10,12),(8163,11,11),(15941,11,12),(7937,12,12),(0x3abfd,12,13),(0x7593b,12,14),(0x21f7d,12,19),(0x79cd0,12,26),(0x7548b,12,46),(0x146c53,12,54),(0x74613,12,57),(73446,14,46),(0x23649,14,58),(8821,17,46),(0x3fc07,18,43),(0x1072a1,22,35),(7398,22,39),(0x21d85,22,52),(0x3440a,22,54),(0x2626d,22,57),(0x128bbe,24,35),(0x138e91,24,36),(8215,24,39),(0x490b2,24,46),(51358,24,48),(88119,24,57),(0x2a667,25,43),(0x6f04c,26,43),(0x35e32,26,57),(9086,33,39),(0x4e3bf,33,52),(0x2fc43,33,58),(0x5ef80,34,54),(0xb1224,35,43),(0x17a565,35,53),(0x2fb3d9,35,58),(0x1c1ab8,36,49),(0x439ce,36,53),(0xe2ae7,36,54),(14270,39,53),(5886,39,54),(73019,43,43),(55456,43,45),(20319,43,46),(0x77a33,43,49),(5166,43,53),(0x305c7,44,54),(0x7db81,46,46),(0x25841f,46,53),(0xd768d,46,57),(0x88623,48,48),(0x47d7b,48,55),(0x88049,50,52),(0x5c0e7,50,58),(0x151664,52,53),(0xc7869,52,54),(0x22d0a,52,55),(0x98a95,52,56),(0xf8f1c,53,57),(0xd0009,54,57),(0x95884,54,58),(0x4d394,55,55),(0xb11d7,55,58),(0x47258,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(821,![1,-18,-40,0,5,13,-20,7,5,-4,14,-1,0]),(480,![26,40,-3,-1,17,15,-31,-20,-24,-5,-5,21,0]),(972,![4,19,-3,-4,-4,-14,2,-17,40,-30,18,1,0]),(21517,![1,3,-3,4,1,-3,3,3,-2,0,1,-2,0])]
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
theorem conclusion : AffineWireTree.Solves t7240 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7240

namespace W113Vega13.C00.N7242
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7242
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7242.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x29b2cb2caa2f8784,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x26c4acb58fe0421c,0x1001010121100,[.raw 2 0x1f7775f 8 0x136020131020104]⟩,⟨2,0x62ee9e9c6f74cb0,0x1010210101110,[.raw 2 0x1df7757 10 0x135020a020106013402]⟩,⟨2,0x1e6c11849e262248,0x110201010001,[.raw 2 0x35fddfd 10 0x1310201350209020106]⟩,⟨2,0x7f1e84192d7928,0x110101020001,[.raw 2 0x35ddffd 8 0x131020136020104]⟩,⟨2,0x8e622bc23c5ca44,0x1010210101100,[.raw 2 0x1df775f 10 0x135020a040134020104]⟩,⟨2,0xffc625b4afd9bfc,0x10210101100,[.raw 2 0x3df775f 10 0x12f020134020c020106]⟩,⟨2,0x7c76f51cbb0ef0,0x1000120101100,[.raw 2 0x1fdf75f 19 0x1350205360533052c0221021e021d040d0f0f]⟩,⟨2,0x2ea0b6a9ebf7e60,0x110201010011,[.raw 2 0x35fddf5 10 0x1310201040135020904]⟩,⟨2,0x197970e61cfaa68,0x1101201010011,[.raw 2 0x177ddf5 10 0x134020c020106012f02]⟩,⟨2,0xaa5086bc73db320,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0xf8f838fb83856c,0x101201010001,[.raw 2 0x377ddfd 10 0x134020135020a020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7242.length) := [(0x945e791b7bb4ac0,1,33),(0x109c5ca3d392ac68,1,39),(0x25071e60188bcfc8,1,46),(0xb8ca7b585f91bcc8,1,50),(0x15d8049597d97bd38,2,35),(0x89b15d84c1821ac,2,39),(0x67794303f2745148,3,13),(0x6815f585cd61c8c8,3,14),(0xc1015a689114f4d0,3,15),(0x1b86d528b7fd5dc0,3,21),(0xc3c0be520c602d80,3,25),(0x108f37d1f83e78520,3,33),(0x8517274478f51dc,3,38),(0x7842b4a07020b64,3,41),(0x40a20bb0d2b48374,3,46),(0x83e17c1eca588c28,3,49),(0x4c1349b4541f339c,12,12),(0x34b95041f0fbdab8,12,13),(0x73e226d379ae5a0,12,14),(0x37f5c3b4a7cecc8,12,17),(0x7356cd97cc275460,12,46),(0x1d5d52ad0ffafd28,13,54),(0x1a528eefb4463ae8,14,14),(0x22ee042852163c0,14,44),(0x2775bf868835d0c0,14,52),(0x4efa9168fed13e58,14,53),(0x7744a5c60c5954,16,54),(0x2114c3dbc6f99390,17,35),(0xe625eb8aad2c980,18,33),(0x27c084c1f14a54f0,19,43),(0x298042f344b007b0,19,50),(0x6b07cf2cc30b94,20,39),(0x34ad6bee7dab98c0,21,35),(0x181fb3202563c04c,21,53),(0xb0093cb211725d8,22,33),(0x480836177e31148,22,43),(0x1f3753a60ec7b5c4,22,46),(0x3e26d5aa4952811c,22,49),(0x2371c7553cbad270,22,52),(0x3c0dd98923dc24e8,22,53),(0x14b4b0441f14e858,25,48),(0x33422e0c328e85c8,26,35),(0x47e6a5285de7d660,26,43),(0x309b8fc6208eea8,26,46),(0x72e3a7031857a3e6,26,53),(0x12c6f921d61d0e78,27,35),(0xb3ab7b1775a7730,29,33),(0x146e873a65c0f38,29,39),(0x1e735f65cfc5b1a8,29,48),(0x2885f16bb663ef4,29,50),(0x2146402be17b4724,31,53),(0x345e6edbfad9a788,32,35),(0x5644e1a8a26831d0,32,52),(0xfb1cdb96b72c6aa4,32,53),(0x3fb136f1c2a04fc,33,33),(0x12d6e6d8ff8e45268,33,35),(0xf4b1652082977a08,35,51),(0x7a6f88f7402d62d4,35,54),(0x3817af228c39131,38,53),(0x5b4864db59749,39,39),(0x67828cefe4df8e,39,46),(0x45d62c9e83ad60a,39,47),(0xb3fede9cd4267c,39,50),(0x43db206c856b5e,39,51),(0xd20686bb7769c70,39,54),(0x7c6ee3e850e4f4,43,43),(0x3f628af7f95f263e,43,50),(0x75763a08023086f0,44,47),(0xe49cd5665170ccae,44,54),(0x470426fc03f15600,45,46),(0x2a133fe7420e4fb0,45,54),(0x51c6d6c1b6bf948,46,48),(0x605f5fda7ee0326,48,50),(0x26d7b9b6f3fdd7e,48,51),(0xbffb07f1f80aee2c,49,52),(0x4126cdc586ef29c4,50,51),(0x24ad19ecde3a64f5,51,51),(0x78831e94b5cf9b80,51,54),(0x90fd50884ae570d4,53,53),(0x13970fbd21a3e21fd,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t7242 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7242

namespace W113Vega13.C00.N7243
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7243
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7243.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x114d45dd197a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x62418a6774c,0x110201010011,[.raw 2 0x35fddf5 10 0x1310201040135020904]⟩,⟨2,0x27422e9e73a,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013502]⟩,⟨2,0x26f9324b322,0x111021000011,[.raw 2 0x357dff5 8 0x12c020135020404]⟩,⟨2,0x2de3b6705a0,0x1001010110102,[.raw 2 0x1f775df 10 0x12d0202040136020304]⟩,⟨2,0x1537c26555c,0x1001010111102,[.raw 2 0x1f7755f 10 0x12d0203020206013602]⟩,⟨2,0x379b0eb9cd0,0x1011011200011,[.raw 2 0x1d75ff5 30 0x5f36193214302d2f0228022728230220281928161c151c0d01d719012b02]⟩,⟨2,0x6a2cafc3286,0x1001210101100,[.raw 2 0x1f7775f 10 0x1350209040131020104]⟩,⟨2,0x41c37ea5bb6,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x13766bd13dc,0x110101000112,[.raw 2 0x35ddfd7 10 0x136020204012d020304]⟩,⟨2,0x163329739ca,0x110101001112,[.raw 2 0x35ddf57 10 0x1360203020206012d02]⟩,⟨2,0x54441ae37e,0x110101001012,[.raw 2 0x35ddf77 10 0x136020304012d020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7243.length) := [(0x2262d81adda,2,39),(0x72c89255d23c,3,13),(0x1c9ceed97a4,3,20),(0x335c624c5274,3,24),(0x5792a1a5ead4,3,33),(0x3820b17081e,3,38),(0x332d6f8901a,9,39),(0x34d0f1cfbb0,9,47),(0x48c363a3df8,10,18),(0x12c93573eedc,10,52),(0x859b09ba200,12,33),(0x162e61d6b92e,12,43),(0xa90305cbf0,13,48),(0x13aebef91a2a,13,49),(0x5f5dec6cf8,13,52),(0x957281c2626,13,53),(0x8d3cc7df9f4,14,14),(0x144676e5dec,14,20),(0x296712c7d98,14,24),(0xf67ab5aa40,14,29),(0x5154baf75a0,14,33),(0xfb306987664,14,53),(0x19739efacb4,15,43),(0x1c6454460bc,18,24),(0x5b8fc91e54,18,33),(0x2393d9ed36c,21,32),(0x427bddd56e0,22,25),(0x14336bc5d68,22,31),(0x5e94cbeabb8,22,32),(0x44c5b035bb4,22,33),(0xaffacb8bf58,22,46),(0xc0ed9b553b2,22,47),(0x1269ee93d2f2,22,53),(0x107427b7eab6,22,54),(0x10f00ff0de48,24,35),(0xb7ba26d44,24,39),(0x19b7691ff4,24,40),(0x14b159f76ec,24,48),(0xb0f96bf374e,24,52),(0x25b161d7b116,24,53),(0xd82bdf9aea,24,54),(0x53fd536fc33c,26,35),(0x2fb67530128,26,43),(0xace25cd6c54,26,48),(0x10e31a519c54,26,49),(0x18e9baaf271c,29,35),(0xc6e258cfe16,29,46),(0x10c5530cf5c,29,48),(0xb652dee1fb8,29,50),(0xbc880192324,29,51),(0x435b2c1ad5e,29,52),(0x3b984494c60,29,53),(0x5fac32f16ce,29,54),(0x6c13dba3e88,32,32),(0x5ebd555dcac,32,35),(0x8633860d5e,32,39),(0x9795ef2027a,32,43),(0x991ebefb98e,32,48),(0xe39f124f73c,32,50),(0x1c3499d381ac,32,51),(0x1c9889568d6,32,52),(0x2fc5a11d4e4e,32,53),(0x287db64a3c7c,32,54),(0x33dd2c33c768,33,35),(0x38391b5f596,33,43),(0x42df5a49c380,33,54),(0x1958bed7101a,35,50),(0x7d400cfb80,39,46),(0x1c5fe1be9bcf,43,43),(0xf13de82c4e4,43,49),(0xb1730eb5c97,46,48),(0x1b4f1fc75464,46,52),(0x20bdb2d2deea,46,54)]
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
theorem conclusion : AffineWireTree.Solves t7243 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7243

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve7243 : AffineWireTree.Solves t7243 goal := N7243.conclusion
theorem solve7242 : AffineWireTree.Solves t7242 goal := N7242.conclusion
theorem solve7241 : AffineWireTree.Solves t7241 goal := AffineWireTree.combine t7241 l7241 goal solve7242 solve7243
theorem solve7240 : AffineWireTree.Solves t7240 goal := N7240.conclusion
theorem solve7239 : AffineWireTree.Solves t7239 goal := N7239.conclusion
theorem solve7238 : AffineWireTree.Solves t7238 goal := N7238.conclusion
theorem solve7237 : AffineWireTree.Solves t7237 goal := AffineWireTree.combine t7237 l7237 goal solve7238 solve7239
theorem solve7236 : AffineWireTree.Solves t7236 goal := N7236.conclusion
theorem solve7235 : AffineWireTree.Solves t7235 goal := AffineWireTree.combine t7235 l7235 goal solve7236 solve7237
theorem solve7234 : AffineWireTree.Solves t7234 goal := AffineWireTree.combine t7234 l7234 goal solve7235 solve7240
theorem solve7233 : AffineWireTree.Solves t7233 goal := N7233.conclusion
theorem solve7232 : AffineWireTree.Solves t7232 goal := N7232.conclusion
theorem solve7231 : AffineWireTree.Solves t7231 goal := AffineWireTree.combine t7231 l7231 goal solve7232 solve7233
theorem solve7230 : AffineWireTree.Solves t7230 goal := N7230.conclusion
theorem solve7229 : AffineWireTree.Solves t7229 goal := AffineWireTree.combine t7229 l7229 goal solve7230 solve7231
theorem solve7228 : AffineWireTree.Solves t7228 goal := N7228.conclusion
theorem solve7227 : AffineWireTree.Solves t7227 goal := N7227.conclusion
theorem solve7226 : AffineWireTree.Solves t7226 goal := AffineWireTree.combine t7226 l7226 goal solve7227 solve7228
theorem solve7225 : AffineWireTree.Solves t7225 goal := N7225.conclusion
theorem solve7224 : AffineWireTree.Solves t7224 goal := N7224.conclusion
theorem solve7223 : AffineWireTree.Solves t7223 goal := AffineWireTree.combine t7223 l7223 goal solve7224 solve7225
theorem solve7222 : AffineWireTree.Solves t7222 goal := AffineWireTree.combine t7222 l7222 goal solve7223 solve7226
theorem solve7221 : AffineWireTree.Solves t7221 goal := AffineWireTree.combine t7221 l7221 goal solve7222 solve7229
theorem solve7220 : AffineWireTree.Solves t7220 goal := AffineWireTree.combine t7220 l7220 goal solve7221 solve7234
theorem solve7219 : AffineWireTree.Solves t7219 goal := N7219.conclusion
theorem solve7218 : AffineWireTree.Solves t7218 goal := N7218.conclusion
theorem solve7217 : AffineWireTree.Solves t7217 goal := N7217.conclusion
theorem solve7216 : AffineWireTree.Solves t7216 goal := AffineWireTree.combine t7216 l7216 goal solve7217 solve7218
theorem solve7215 : AffineWireTree.Solves t7215 goal := AffineWireTree.combine t7215 l7215 goal solve7216 solve7219
theorem solve7214 : AffineWireTree.Solves t7214 goal := N7214.conclusion
theorem solve7213 : AffineWireTree.Solves t7213 goal := AffineWireTree.combine t7213 l7213 goal solve7214 solve7215
theorem solve7212 : AffineWireTree.Solves t7212 goal := AffineWireTree.combine t7212 l7212 goal solve7213 solve7220
theorem solve7211 : AffineWireTree.Solves t7211 goal := N7211.conclusion
theorem solve7210 : AffineWireTree.Solves t7210 goal := N7210.conclusion
theorem solve7209 : AffineWireTree.Solves t7209 goal := AffineWireTree.combine t7209 l7209 goal solve7210 solve7211
theorem solve7208 : AffineWireTree.Solves t7208 goal := N7208.conclusion
theorem solve7207 : AffineWireTree.Solves t7207 goal := AffineWireTree.combine t7207 l7207 goal solve7208 solve7209
theorem solve7206 : AffineWireTree.Solves t7206 goal := AffineWireTree.combine t7206 l7206 goal solve7207 solve7212
theorem solve7205 : AffineWireTree.Solves t7205 goal := N7205.conclusion
theorem solve7204 : AffineWireTree.Solves t7204 goal := N7204.conclusion
theorem solve7203 : AffineWireTree.Solves t7203 goal := N7203.conclusion
theorem solve7202 : AffineWireTree.Solves t7202 goal := AffineWireTree.combine t7202 l7202 goal solve7203 solve7204
theorem solve7201 : AffineWireTree.Solves t7201 goal := N7201.conclusion
theorem solve7200 : AffineWireTree.Solves t7200 goal := N7200.conclusion
theorem solve7199 : AffineWireTree.Solves t7199 goal := AffineWireTree.combine t7199 l7199 goal solve7200 solve7201
theorem solve7198 : AffineWireTree.Solves t7198 goal := AffineWireTree.combine t7198 l7198 goal solve7199 solve7202
theorem solve7197 : AffineWireTree.Solves t7197 goal := N7197.conclusion
theorem solve7196 : AffineWireTree.Solves t7196 goal := AffineWireTree.combine t7196 l7196 goal solve7197 solve7198
theorem solve7195 : AffineWireTree.Solves t7195 goal := N7195.conclusion
theorem solve7194 : AffineWireTree.Solves t7194 goal := AffineWireTree.combine t7194 l7194 goal solve7195 solve7196
theorem solve7193 : AffineWireTree.Solves t7193 goal := AffineWireTree.combine t7193 l7193 goal solve7194 solve7205
theorem solve7192 : AffineWireTree.Solves t7192 goal := AffineWireTree.combine t7192 l7192 goal solve7193 solve7206
theorem solve7191 : AffineWireTree.Solves t7191 goal := AffineWireTree.combine t7191 l7191 goal solve7192 solve7241
theorem solve7190 : AffineWireTree.Solves t7190 goal := N7190.conclusion
theorem solve7189 : AffineWireTree.Solves t7189 goal := N7189.conclusion
theorem solve7188 : AffineWireTree.Solves t7188 goal := N7188.conclusion
theorem solve7187 : AffineWireTree.Solves t7187 goal := AffineWireTree.combine t7187 l7187 goal solve7188 solve7189
theorem solve7186 : AffineWireTree.Solves t7186 goal := AffineWireTree.combine t7186 l7186 goal solve7187 solve7190
theorem solve7185 : AffineWireTree.Solves t7185 goal := N7185.conclusion
theorem solve7184 : AffineWireTree.Solves t7184 goal := AffineWireTree.combine t7184 l7184 goal solve7185 solve7186
theorem solve7183 : AffineWireTree.Solves t7183 goal := N7183.conclusion
theorem solve7182 : AffineWireTree.Solves t7182 goal := AffineWireTree.combine t7182 l7182 goal solve7183 solve7184
theorem solve7181 : AffineWireTree.Solves t7181 goal := N7181.conclusion
theorem solve7180 : AffineWireTree.Solves t7180 goal := N7180.conclusion
theorem solve7179 : AffineWireTree.Solves t7179 goal := N7179.conclusion
theorem solve7178 : AffineWireTree.Solves t7178 goal := N7178.conclusion
theorem solve7177 : AffineWireTree.Solves t7177 goal := AffineWireTree.combine t7177 l7177 goal solve7178 solve7179
theorem solve7176 : AffineWireTree.Solves t7176 goal := AffineWireTree.combine t7176 l7176 goal solve7177 solve7180
theorem solve7175 : AffineWireTree.Solves t7175 goal := N7175.conclusion
theorem solve7174 : AffineWireTree.Solves t7174 goal := N7174.conclusion
theorem solve7173 : AffineWireTree.Solves t7173 goal := N7173.conclusion
theorem solve7172 : AffineWireTree.Solves t7172 goal := N7172.conclusion
theorem solve7171 : AffineWireTree.Solves t7171 goal := AffineWireTree.combine t7171 l7171 goal solve7172 solve7173
theorem solve7170 : AffineWireTree.Solves t7170 goal := AffineWireTree.combine t7170 l7170 goal solve7171 solve7174
theorem solve7169 : AffineWireTree.Solves t7169 goal := AffineWireTree.combine t7169 l7169 goal solve7170 solve7175
theorem solve7168 : AffineWireTree.Solves t7168 goal := N7168.conclusion
theorem solve7167 : AffineWireTree.Solves t7167 goal := N7167.conclusion
theorem solve7166 : AffineWireTree.Solves t7166 goal := AffineWireTree.combine t7166 l7166 goal solve7167 solve7168
theorem solve7165 : AffineWireTree.Solves t7165 goal := AffineWireTree.combine t7165 l7165 goal solve7166 solve7169
theorem solve7164 : AffineWireTree.Solves t7164 goal := AffineWireTree.combine t7164 l7164 goal solve7165 solve7176
theorem solve7163 : AffineWireTree.Solves t7163 goal := N7163.conclusion
theorem solve7162 : AffineWireTree.Solves t7162 goal := N7162.conclusion
theorem solve7161 : AffineWireTree.Solves t7161 goal := AffineWireTree.combine t7161 l7161 goal solve7162 solve7163
theorem solve7160 : AffineWireTree.Solves t7160 goal := AffineWireTree.combine t7160 l7160 goal solve7161 solve7164
theorem solve7159 : AffineWireTree.Solves t7159 goal := AffineWireTree.combine t7159 l7159 goal solve7160 solve7181
theorem solve7158 : AffineWireTree.Solves t7158 goal := N7158.conclusion
theorem solve7157 : AffineWireTree.Solves t7157 goal := N7157.conclusion
theorem solve7156 : AffineWireTree.Solves t7156 goal := N7156.conclusion
theorem solve7155 : AffineWireTree.Solves t7155 goal := AffineWireTree.combine t7155 l7155 goal solve7156 solve7157
theorem solve7154 : AffineWireTree.Solves t7154 goal := N7154.conclusion
theorem solve7153 : AffineWireTree.Solves t7153 goal := N7153.conclusion
theorem solve7152 : AffineWireTree.Solves t7152 goal := N7152.conclusion
theorem solve7151 : AffineWireTree.Solves t7151 goal := N7151.conclusion
theorem solve7150 : AffineWireTree.Solves t7150 goal := AffineWireTree.combine t7150 l7150 goal solve7151 solve7152
theorem solve7149 : AffineWireTree.Solves t7149 goal := AffineWireTree.combine t7149 l7149 goal solve7150 solve7153
theorem solve7148 : AffineWireTree.Solves t7148 goal := AffineWireTree.combine t7148 l7148 goal solve7149 solve7154
theorem solve7147 : AffineWireTree.Solves t7147 goal := AffineWireTree.combine t7147 l7147 goal solve7148 solve7155
theorem solve7146 : AffineWireTree.Solves t7146 goal := AffineWireTree.combine t7146 l7146 goal solve7147 solve7158
theorem solve7145 : AffineWireTree.Solves t7145 goal := AffineWireTree.combine t7145 l7145 goal solve7146 solve7159
theorem solve7144 : AffineWireTree.Solves t7144 goal := AffineWireTree.combine t7144 l7144 goal solve7145 solve7182
theorem solve7143 : AffineWireTree.Solves t7143 goal := AffineWireTree.combine t7143 l7143 goal solve7144 solve7191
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
    have v7143 : Valid t7143 x := by
      refine push_valid 38 t7059 ⟨negLinear l7059, true⟩ x v7059 ?_
      change 0 < evalLinear (negLinear l7059) x
      rw [evalLinear_neg, e7059]
      exact neg_pos.mpr (hneg 7502 (by decide))
    exact solve7143 x (fun j => hw.nonneg _) (weights_mass w hw) v7143
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
