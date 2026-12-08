import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
def t8833 := AffineClosure.positive t8832 l8832
def l8833 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8834 := AffineClosure.positive t8833 l8833
def l8834 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t8835 := AffineClosure.positive t8834 l8834
def l8835 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t9031 := AffineClosure.negative t8835 l8835
def l9031 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t9703 := AffineClosure.negative t9031 l9031
def l9703 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t9881 := AffineClosure.negative t9703 l9703
def l9881 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t10047 := AffineClosure.negative t9881 l9881
def l10047 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t10157 := AffineClosure.negative t10047 l10047
def l10157 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t10158 := AffineClosure.positive t10157 l10157
def l10158 : Linear 13 := ![-1,-1,1,-1,-1,1,1,1,1,-1,-1,1,-1]
def t10159 := AffineClosure.positive t10158 l10158
def l10159 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t10160 := AffineClosure.positive t10159 l10159
def l10160 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t10161 := AffineClosure.positive t10160 l10160
def l10161 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t10162 := AffineClosure.positive t10161 l10161
def l10162 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t10163 := AffineClosure.positive t10162 l10162
def l10163 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t10164 := AffineClosure.positive t10163 l10163
def l10164 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t10165 := AffineClosure.positive t10164 l10164
def t10166 := AffineClosure.negative t10164 l10164
def t10167 := AffineClosure.negative t10163 l10163
def l10167 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t10168 := AffineClosure.positive t10167 l10167
def l10168 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t10169 := AffineClosure.positive t10168 l10168
def l10169 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t10170 := AffineClosure.positive t10169 l10169
def l10170 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,-1]
def t10171 := AffineClosure.positive t10170 l10170
def l10171 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,1]
def t10172 := AffineClosure.positive t10171 l10171
def t10173 := AffineClosure.negative t10171 l10171
def t10174 := AffineClosure.negative t10170 l10170
def t10175 := AffineClosure.negative t10169 l10169
def t10176 := AffineClosure.negative t10168 l10168
def t10177 := AffineClosure.negative t10167 l10167
def l10177 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t10178 := AffineClosure.positive t10177 l10177
def l10178 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,-1]
def t10179 := AffineClosure.positive t10178 l10178
def l10179 : Linear 13 := ![1,-1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t10180 := AffineClosure.positive t10179 l10179
def t10181 := AffineClosure.negative t10179 l10179
def t10182 := AffineClosure.negative t10178 l10178
def t10183 := AffineClosure.negative t10177 l10177
def l10183 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t10184 := AffineClosure.positive t10183 l10183
def l10184 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t10185 := AffineClosure.positive t10184 l10184
def t10186 := AffineClosure.negative t10184 l10184
def t10187 := AffineClosure.negative t10183 l10183
def l10187 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t10188 := AffineClosure.positive t10187 l10187
def t10189 := AffineClosure.negative t10187 l10187
def t10190 := AffineClosure.negative t10162 l10162
def l10190 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t10191 := AffineClosure.positive t10190 l10190
def l10191 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t10192 := AffineClosure.positive t10191 l10191
def t10193 := AffineClosure.negative t10191 l10191
def t10194 := AffineClosure.negative t10190 l10190
def l10194 : Linear 13 := ![1,-1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t10195 := AffineClosure.positive t10194 l10194
def l10195 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,-1,1,-1]
def t10196 := AffineClosure.positive t10195 l10195
def l10196 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t10197 := AffineClosure.positive t10196 l10196
def t10198 := AffineClosure.negative t10196 l10196
def t10199 := AffineClosure.negative t10195 l10195
def t10200 := AffineClosure.negative t10194 l10194
def t10201 := AffineClosure.negative t10161 l10161
def l10201 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t10202 := AffineClosure.positive t10201 l10201
def l10202 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t10203 := AffineClosure.positive t10202 l10202
def t10204 := AffineClosure.negative t10202 l10202
def l10204 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t10205 := AffineClosure.positive t10204 l10204
def t10206 := AffineClosure.negative t10204 l10204
def t10207 := AffineClosure.negative t10201 l10201
def l10207 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t10208 := AffineClosure.positive t10207 l10207
def l10208 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t10209 := AffineClosure.positive t10208 l10208
def l10209 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t10210 := AffineClosure.positive t10209 l10209
def t10211 := AffineClosure.negative t10209 l10209
def l10211 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t10212 := AffineClosure.positive t10211 l10211
def l10212 : Linear 13 := ![1,-1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t10213 := AffineClosure.positive t10212 l10212
def t10214 := AffineClosure.negative t10212 l10212
def t10215 := AffineClosure.negative t10211 l10211
def t10216 := AffineClosure.negative t10208 l10208
def l10216 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t10217 := AffineClosure.positive t10216 l10216
def l10217 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,-1]
def t10218 := AffineClosure.positive t10217 l10217
def l10218 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,-1,-1,1]
def t10219 := AffineClosure.positive t10218 l10218
def t10220 := AffineClosure.negative t10218 l10218
def t10221 := AffineClosure.negative t10217 l10217
def l10221 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t10222 := AffineClosure.positive t10221 l10221
def l10222 : Linear 13 := ![1,-1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t10223 := AffineClosure.positive t10222 l10222
def l10223 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t10224 := AffineClosure.positive t10223 l10223
def l10224 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t10225 := AffineClosure.positive t10224 l10224
def t10226 := AffineClosure.negative t10224 l10224
def t10227 := AffineClosure.negative t10223 l10223
def l10227 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10228 := AffineClosure.positive t10227 l10227
def t10229 := AffineClosure.negative t10227 l10227
def t10230 := AffineClosure.negative t10222 l10222
def l10230 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t10231 := AffineClosure.positive t10230 l10230
def t10232 := AffineClosure.negative t10230 l10230
def t10233 := AffineClosure.negative t10221 l10221
def t10234 := AffineClosure.negative t10216 l10216
def t10235 := AffineClosure.negative t10207 l10207
def t10236 := AffineClosure.negative t10160 l10160
def l10236 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t10237 := AffineClosure.positive t10236 l10236
def l10237 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t10238 := AffineClosure.positive t10237 l10237
def l10238 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t10239 := AffineClosure.positive t10238 l10238
def l10239 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t10240 := AffineClosure.positive t10239 l10239
def l10240 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,-1]
def t10241 := AffineClosure.positive t10240 l10240
def t10242 := AffineClosure.negative t10240 l10240
def l10242 : Linear 13 := ![1,-1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t10243 := AffineClosure.positive t10242 l10242
def l10243 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t10244 := AffineClosure.positive t10243 l10243
def t10245 := AffineClosure.negative t10243 l10243
def t10246 := AffineClosure.negative t10242 l10242
def l10246 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t10247 := AffineClosure.positive t10246 l10246
def l10247 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t10248 := AffineClosure.positive t10247 l10247
def t10249 := AffineClosure.negative t10247 l10247
def t10250 := AffineClosure.negative t10246 l10246
def t10251 := AffineClosure.negative t10239 l10239
def t10252 := AffineClosure.negative t10238 l10238
def t10253 := AffineClosure.negative t10237 l10237
def t10254 := AffineClosure.negative t10236 l10236
def t10255 := AffineClosure.negative t10159 l10159
def l10255 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10256 := AffineClosure.positive t10255 l10255
def l10256 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t10257 := AffineClosure.positive t10256 l10256
def t10258 := AffineClosure.negative t10256 l10256
def t10259 := AffineClosure.negative t10255 l10255
end W113Vega13.C00

namespace W113Vega13.C00.N10165
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10165
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10165.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2ba1ca71400,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x2a988903340,0x1021010000011,[.raw 2 0x1f77ff5 22 0x13b02012a012901280127012614214620141a01af11]⟩,⟨2,0x3289625f040,0x1001021010011,[.raw 2 0x1f7ddf5 23 0x13602053a0a350a2c0a220420021d021802100a030f13]⟩,⟨2,0x47e2b22a80,0x1010010001112,[.raw 2 0x1df7f57 27 0x139020304053a0a35053105300a230220081d0219021806121915]⟩,⟨2,0x36f183e780,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x3af15183c0,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0x4eeebef380,0x110120101100,[.raw 2 0x35df75f 23 0x53a0a350a2c0a220420021d021802100a030f13013602]⟩,⟨2,0x3a22fc2140,0x110010000211,[.raw 2 0x35f7ff5 17 0x138020533052c02200219021804110a0d]⟩,⟨2,0x44c02f2620,0x110010000112,[.raw 2 0x35f7fd7 21 0x1380205330531052c022002190217021202110f11]⟩,⟨2,0x118edee1540,0x110010001102,[.raw 2 0x35f7f5f 21 0x13a02030405360533053102200219021404130f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10165.length) := [(0x1ad267b7080,1,17),(0x6e33df07cc0,1,18),(0x818e170600,1,32),(0x283a290e940,1,39),(0x2d23c66960,1,40),(0x342b43738,3,15),(0xb571c1e9640,3,25),(0x77a2e0f1a90,3,30),(0x12f22398f1c0,11,17),(0x277365ccd80,11,19),(0xfc4cab53bc0,11,48),(0x5f3dd8e2160,11,49),(0x2b580c48640,11,51),(0xdcc6ac0c0,13,29),(0x27720926780,13,49),(0xac6ca0dbc0,14,29),(0x820d035a9a,14,59),(0x1ddd67abec0,15,48),(0x17ed52272c0,15,49),(0x154b8f68fc0,16,36),(0x7e3dbcee20,16,48),(0x4ee9af4f000,16,49),(0x1d961067200,16,52),(0x35040075100,16,58),(0x2bbd38b3b00,17,24),(0x7c2aa97ddc0,17,54),(0x90ee5bfd860,17,56),(0x276a81c0380,18,24),(0xbb410eb6d8,18,29),(0x48ec66a1e00,18,36),(0x94dca36b02,18,59),(0x23bc30b0fe8,19,29),(0x11e3aca32e0,19,58),(0xc1f578ee626,19,59),(0x11db85eb60,22,58),(0xc669e03280,24,35),(0x1dc8b22531c,24,44),(0x3000ae34240,24,48),(0x3bc34eb8e0,24,49),(0x68bb355f420,24,51),(0xe91c037d8ee,24,59),(0xc396a06d40,25,29),(0x749f69cc880,25,35),(0x2168e639f10,25,44),(0x4aaf91e8c20,25,49),(0x201f561d39a,27,59),(0x44e43b9ec00,29,35),(0x931fc6dd44,29,43),(0x70492ab9bc,29,46),(0xb0a42c0600,29,50),(0x71141d9b8a0,29,51),(0x5dc131ad37c,29,54),(0x7a6efa2b564,29,58),(0x2840a1f6ea0,32,48),(0x6db225f524,33,54),(0xb350f7d8c60,35,45),(0x816f3a9e040,35,48),(0x1f397f2f01c0,35,54),(0x792d42c880,36,39),(0xb71bc86720,36,52),(0x2248c5d6d0,39,53),(0x2542351c10,39,56),(0x15d16b5f3d7,39,59),(0xb0e13f3c7e,44,44),(0xc41ab5a3dce,44,45),(0xc29378e1fe0,44,52),(0x8972989be76,44,53),(0x1064c39aa0a,44,54),(0xd79cdc8c586,44,58),(0xa56d7a40280,48,53),(0x3b25a883695,48,59),(0x282b0e8ed80,50,50),(0x11d01a8416f0,51,54),(0x8da1ca23830,51,56),(0x3b986da50f0,52,58),(0x7553f4a234c,52,59),(0x8ddc1f1db30,53,53),(0x10967547dd50,54,54),(0x93116d4d596,54,57),(0x15624571b940,56,57),(0x121a612ef76,58,59),(0x2df67dc983c,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 66
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t10165 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10165

namespace W113Vega13.C00.N10166
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10166
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10166.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x529426b02ecd7fad8,0x11012000011,[.raw 2 0x3d77ff5 8 0x13202013b020c04]⟩,⟨2,0x25c184cfc0278912e,0x1001021010011,[.raw 2 0x1f7ddf5 23 0x13602053a0a350a2c0a220420021d021802100a030f13]⟩,⟨2,0x3f3481234feb80c,0x1011010200011,[.raw 2 0x1d77ff5 8 0x12b022204013b02]⟩,⟨2,0x15f7dcc0c2574764a,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x12b1e068b840aa120,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0x3bd15e2952468c70,0x1010010001112,[.raw 2 0x1df7f57 27 0x139020304053a0a35053105300a230220081d0219021806121915]⟩,⟨2,0x1f2885e867b2471c0,0x1010010000211,[.raw 2 0x1df7ff5 30 0x139025f3b053a28342d321930012732231e1d081c1c182e11140301a519]⟩,⟨2,0x1234bf82bea65fe9e,0x110120101100,[.raw 2 0x35df75f 23 0x53a0a350a2c0a220420021d021802100a030f13013602]⟩,⟨2,0x3e08234bdcddd310,0x110010000201,[.raw 2 0x35f7ffd 19 0x13a020533052c022002190218041114010a0f]⟩,⟨2,0xd9c95ba68a59c08a,0x110010000102,[.raw 2 0x35f7fdf 25 0x13a02053605331e310127082102200a1902120a0314012315]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10166.length) := [(0x91788007a3af7fe9c,1,14),(0xce384c6c2bf26b91c,1,17),(0xb2b79a7373da217c,1,18),(0x4a5f7c4e293d6cc98,1,28),(0x17bbbb5664d3856c4,1,38),(0x1cd12de9a447d1f56,1,39),(0x5d8accfd1d87640,1,42),(0x8a7669faa0764b9c,4,33),(0xf5a156fd9e6cdce1e,11,51),(0xa8d2bc78b29ae014,13,29),(0x13cbcabf654f644d8,13,49),(0x3f6f47e26a76cd0,14,56),(0x3fb75a981eb5248c,15,29),(0x148d65b1432946bc,15,44),(0x1ea67c7f06d69b3e6,15,49),(0xf63c3f5b5757543e,15,57),(0x5b6547884ea1c9f10,16,48),(0x5de347e58a1ea6a6a,16,49),(0x19351e780f90ea090,16,58),(0x38f4c449993fe4f9c,17,17),(0xb88ad6a5ea12e5c4,17,29),(0x3a58acca6115aca0,17,57),(0x31e6c481d6058fb8,19,24),(0xf3dba4494d41e2f0,19,29),(0x1bcae51e58bea264c,19,49),(0x2b6113e7364c718f4,20,36),(0x5b6cdaee458fb0db8,22,36),(0x3214f961dadda52da,22,56),(0xc3329cc12c6739a8,24,29),(0xea280ee1c83462c,24,35),(0x232a610a42198e82,24,39),(0x196dbb0bd3b07595a,24,44),(0x37238416ca075681c,24,48),(0x1afcb92ef437df3ec,24,49),(0x85d92f805befe29aa,24,50),(0x3f7c119e88f90bcfa,24,58),(0xf845ad94873485e0,25,25),(0x27ff3bd35c5036bf8,25,29),(0x3750d482604f0ee4,25,32),(0xc99089a9ad5441034,25,35),(0x7e1e0c9fd1b9092da,25,44),(0x457446c743a36839a,25,45),(0x24ab0f29c0693dd38,25,50),(0x566d731d67e2a800,26,29),(0x4aeb382519451ccc2,26,54),(0x34ed5be0aa3713610,27,58),(0x249faf67b73665784,28,36),(0x2bfcf66bfdc424870,29,31),(0x2479871f31824439c,29,33),(0x3f0575dd8d0d69d5c,29,53),(0x2982a5e765da2956c,29,54),(0x7404eff0f6ffd449a,30,44),(0x670b3310ac3e7600c,31,34),(0xc3e3d9eab90893c0,31,44),(0xba6e5dd3f44c26e4,32,32),(0x9e6fb4a120229cd3c,32,36),(0xf82d8b1ca4fdc3f8,32,54),(0x446e6b824e3c56bb4,32,59),(0x94f46e54e50e707e8,33,35),(0x906c786c19521201e,33,57),(0x282694da81f4328,34,41),(0x70a5f38d7a812a16e,35,59),(0xe4c5546cabbafcf6,36,39),(0x61d2e068babb8f3e,36,41),(0x1042a0e573c4e739dc,36,51),(0x513bb41f32754e81,39,53),(0xb87715ef48d3d9ae,39,56),(0xe03864c6a1c0d088,40,44),(0x71624ed082556bd1,41,58),(0x900107b2f2a24d4,42,56),(0xf3bee764256187c14,44,52),(0x43715228df96252ce,44,54),(0xab2d6f9f8a8b65f51,44,59),(0x33c5f3472f18b3ea9,48,53),(0xd2611c0f5531f641,49,55),(0xd3225d1cdf15022a6,50,50),(0x76a2d4e53dc91fa29,50,53),(0x8e474c976cc702786,50,59),(0x10a9ea97f1c911bf14,51,54),(0x1f02d61c620206806,54,57),(0x318ca676b0dc92a37,55,57),(0x5cea510777dc48b9f,58,58)]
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
theorem conclusion : AffineWireTree.Solves t10166 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10166

namespace W113Vega13.C00.N10172
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10172
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10172.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xddc8ebfa23f1976048,0x1001010110021,[.raw 2 0x1f775fd 8 0x136022204013b02]⟩,⟨2,0x7b894960a8de7b0c04,0x110101002110,[.raw 2 0x35ddfd7 6 0x13b02012d02]⟩,⟨2,0x5305cf41c385ed3428,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013b02]⟩,⟨2,0x72aeedfac0278920dc,0x1001011010021,[.raw 2 0x1f75dfd 8 0x13602013b022204]⟩,⟨2,0xde5d11cdd27bc921d4,0x110100101120,[.raw 2 0x35df75f 8 0x13b022204013602]⟩,⟨2,0xa6d5bdfd972167bd2c,0x1112001000011,[.raw 2 0x15fdff5 15 0x13f02053c05300220021d06180a0b]⟩,⟨2,0x8fe1678b043ac66a40,0x1121001000011,[.raw 2 0x177dff5 23 0x13f02053e0532052405220320011d01190318020f0a13]⟩,⟨2,0x74f17d06fa829d20c0,0x110021001011,[.raw 2 0x35fdf75 27 0x13c02143f0a3d1e391935142206200a1d061922180213020f3717]⟩,⟨2,0x56c083c396055cfd04,0x110010000121,[.raw 2 0x35f7fdd 6 0x13802013a02]⟩,⟨2,0x108399186101bf3779c,0x110010000112,[.raw 2 0x35f7fd7 21 0x1380205330531052c022002190217021202110f11]⟩,⟨2,0x9b74a908ab56544a50,0x1010010000211,[.raw 2 0x1df7ff5 17 0x13902053c05300220021d021804110a0d]⟩,⟨2,0xba14548f7b56164728,0x111001010012,[.raw 2 0x357ddf7 25 0x13d020a3e053b0f390f350a31052c0a240a23041806121415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10172.length) := [(0xccd0e172c00f8fee74,13,48),(0x18dda306615e54131ec,13,63),(0x304db3ef1843ade3d8,15,48),(0x1c384fde31558942a44,15,49),(0x6d94326c06993a23a8,16,48),(0x2c290d8422bde738f8c,16,49),(0xaac3cf3a9c54374d1c,16,51),(0x75d87d581aaaca6d0c,16,53),(0xe942296c263d21215c,16,57),(0xcbdb5bdf16c0dd8d4e,16,62),(0x3033f799c9ca39b3868,16,63),(0xf099ad0b5692d09530,17,29),(0x12d627680ac03e50780,18,29),(0x23de94a8432dddbd62c,18,44),(0xfeb2077f8cca4656d8,18,56),(0x823ce3e48c1b247258,20,36),(0x28e159a84567c8beb0,20,53),(0x2bf7980213d9edf51c,20,62),(0x2e71b80342ad8c05ac8,21,34),(0x3b43acda77745110c0,22,36),(0x200e9979877fe57218,23,24),(0x200c79ec86989ed78c0,23,34),(0xc7e896a54e2c781484,23,50),(0xe96538ac9a9672b6c8,24,24),(0x133a6df9c92159064a8,24,25),(0x67056161d254c0a87c,24,44),(0x14b71dffd0df4d58d90,24,48),(0x6255af249db8181fb4,24,50),(0x29ea044b49b81fd9218,24,51),(0x155f9cff0587a3aa7a8,24,54),(0x15fd7ad50ed1e38493c,24,57),(0x1db7fc5e90a216631e,24,62),(0xe6a89d5d01649a3f38,25,29),(0x3e31fde7d951c81ab8,25,32),(0x9fbf435f10696ac40,25,34),(0x196a7f11ddba101dd28,25,35),(0xcbcaaeb2b7902226a4,25,48),(0x22aab1ecb444252858,25,51),(0xc5dee892bae6a1d08,25,53),(0x5308e422c79fee9300,29,32),(0x2fae0539f8610f4a8dc,29,51),(0x117974d202425a141d4,29,57),(0x113491d4e95ba40c022,29,62),(0xd5198a887ca50f7430,29,63),(0x112459a4a3fa563278,30,53),(0x51de10ca1a0ee4bb54,31,56),(0x14faa657b53f79f61a0,32,34),(0x25ca0b8331365e708e8,32,36),(0x8645152952f95455f0,32,50),(0x6996449e6a1507a708,32,53),(0x194a4d7417e7fd44558,32,60),(0x1a8651f75103df7b4a8,33,56),(0x71d03443e6c4e6ef9c,34,39),(0x944ac3463f7943150,34,40),(0x48929dd3251339d34,36,38),(0x5cc35b380048ea269c,36,40),(0x28f6dfb37dabdff7a8,36,42),(0x208c0908cad9d94bcc,38,59),(0x26348f4acfb0e896d0,39,48),(0x1c31697eafd79b190c,39,53),(0xadefa1f16dc872e1a4,39,59),(0x328fb0bd37df33e636,39,62),(0x2eb8608cfe03a332fe,40,44),(0x1ee77edbfbc473465c,40,53),(0x24ddf8fe8a0edeb5dc,40,62),(0x219d1246de7e648d12,41,53),(0x40a8687a074e41e658e,44,49),(0x3e5b80f9fa196d20ae,44,51),(0x3a1c0b34a688bb59a8,44,53),(0x596fad7645cf400b297,47,62),(0x30e6aa8853fdb5c52c8,48,57),(0x50cf441ab07c8e0b6b4,50,50),(0x81dbe6f99fb3b611a6,50,51),(0x3b1d7c155a32d74a26a,51,60),(0x3452e4d765f19bebcb8,53,58),(0x56bcc20f843a23c613a,54,57),(0xb05c8afb5fbf9b09fbc,54,63),(0x4e10d0411a86f7dad28,55,59),(0x893ebd40be02aa09e1c,56,57),(0x12cf7cb5ab41e2a0a2b,56,62)]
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
theorem conclusion : AffineWireTree.Solves t10172 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10172

namespace W113Vega13.C00.N10173
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10173
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10173.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x211ce36d97d01da3566916e,0x11021000011,[.raw 2 0x3d7dff5 10 0x13202013f020c020b06]⟩,⟨2,0xa191f8241f0f69e5d72986,0x111021000011,[.raw 2 0x357dff5 12 0x13d0135012c06013f020c04]⟩,⟨2,0x1f2c18801c5f05de53726be,0x1010010000211,[.raw 2 0x1df7ff5 17 0x13902053c05300220021d021804110a0d]⟩,⟨2,0x6eaa02209322c157a52e72,0x1010010000112,[.raw 2 0x1df7fd7 19 0x13902053f053c0530021d021c041202110f0f]⟩,⟨2,0x21fb4234d03076c32b25ad6,0x111001020011,[.raw 2 0x357dff5 8 0x13d02013f020c04]⟩,⟨2,0x972e2b46954606a3d69680,0x10010001112,[.raw 2 0x3df7f57 23 0x13e0205390a350a310a23041d02120211020d0a0c0f13]⟩,⟨2,0x57a741d2fe90b7e4fb3d0a,0x110010000112,[.raw 2 0x35f7fd7 21 0x1380205330531052c022002190217021202110f11]⟩,⟨2,0xef9432fc398777bae3c208,0x10010001211,[.raw 2 0x3df7f75 19 0x13e02053905350a23041d021804110a0c0a0f]⟩,⟨2,0x1db45baf334c1e24e053d7a,0x1001010110021,[.raw 2 0x1f775fd 8 0x136022204013b02]⟩,⟨2,0x36080b4c2686062caf1760,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013b02]⟩,⟨2,0x3c7b9444e550e480e733a4,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13f020c04013d0135012c06]⟩,⟨2,0x462853f56135def2da3994,0x110121100,[.raw 2 0x3fd775f 8 0x13f02013d020c04]⟩,⟨2,0x15f157f504d9d3154795710,0x1000110121100,[.raw 2 0x1fd775f 8 0x13f020c04013d02]⟩,⟨2,0x2e51f56c91cef2c56e5730,0x1021010001011,[.raw 2 0x1f77f75 19 0x12c02053905350a230420041d02180a0c0a0f]⟩,⟨2,0x6cacf148a4aaac0aebac18,0x110010000121,[.raw 2 0x35f7fdd 6 0x13802013a02]⟩,⟨2,0x98063614ef3984812e5d8e,0x110101002110,[.raw 2 0x35ddfd7 6 0x13b02012d02]⟩,⟨2,0x72a2a6e026803e17b6fc9a,0x110101001120,[.raw 2 0x35ddf5f 8 0x13b020136022204]⟩,⟨2,0x6c9f47df58fc0080dc2180,0x110021001011,[.raw 2 0x35fdf75 17 0x13c02053905350a23041d06180a0c0a0d]⟩,⟨2,0xf8a03ea7bedb65629250e,0x110100101120,[.raw 2 0x35df75f 8 0x13b022204013602]⟩,⟨2,0x442b33502db647f62f4fbc,0x1000110101102,[.raw 2 0x1fd775f 25 0xa3e053b0f390f350a31052c0a240a23041806121415013d02]⟩,⟨2,0x7f82c3d2203387224e95f4,0x111001010012,[.raw 2 0x357ddf7 25 0x13d020a3e053b0f390f350a31052c0a240a23041806121415]⟩,⟨2,0x42e42b06c5ee50a33fbd8e,0x1011020001011,[.raw 2 0x1d7ff75 25 0x12c02143f0539053814350420021d021902130411060d1e15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10173.length) := [(0x205c2f0324b86fc608825cc,13,18),(0x4805a3dae87bdcd47acdd0,13,19),(0x98cc31d96264421163af44,14,25),(0x5415111999bb18f7f181110,15,34),(0x20d2d463c31f768cef21ce,15,49),(0x16213ac31f8e42a3f3e3a28,16,17),(0xf87c882f5f419c794af8d8,16,18),(0xe9a0e10e1d9d24137f2094,16,52),(0x1a55f6872fe386b38cc65da,16,55),(0x4e7dc0cc8d57a54f152ec78,16,56),(0xc3824e4a33ffc0e9956d2c,17,25),(0x677a17a8a0b7b01804bb32,17,39),(0x278976b236dd414dee78da0,18,24),(0xb274bb30159aea5ea8fdc,19,19),(0x29cd61f7185c10d25e0214c,19,29),(0x1af69d4e87c8082752c1b32,20,53),(0x1d0f10347f7dd530d5c8a20,22,25),(0x3a4e56a97990b76d8982654,24,24),(0x4dd8fae550e95e01be2dbd6,24,48),(0x23bba4e6cf913e24c71564e,24,53),(0x53960ea25e50eafc1cb8cc,25,29),(0x12261aa94c95bfae70ac0a,25,39),(0x1eec9d20db2b59726a4446,25,42),(0xb37bc883ffcbe0c1f6252c,25,48),(0x3d25280f82bce1259d61fda,25,61),(0x38fb3c1e77e04a21bfb4778,26,34),(0x112a9feedded3726df1202,26,44),(0x6fe693b9e6b769979e151e4,26,57),(0x1363230d7ad611a1c5a48ce,27,57),(0x364293c4d6708ee77d5aa94,28,36),(0x1150fa5ea62e644ce9a9220,28,58),(0x1e144f89e43649eff71f8cc,28,60),(0xef9a3e8c64f51e1c1b67e8,28,63),(0xa60be0178f9a2994cb8414,29,32),(0x27d43fa4ae9e47c88b5e2,29,39),(0x955859289aa730b6a882a,29,41),(0x59dcb14d5290406a4b96880,29,51),(0xb0bc2e8ae2e8dc21a8218c,30,51),(0x58423b2e3d515a7d4396854,31,44),(0x3907ec4f53f826e8cac6a96,31,57),(0x1be0a675f317462bf0ceec,32,32),(0x512f314393996b1c530bff2,32,62),(0x99f471943ecd35463f34ac,33,34),(0x1a0a1eb72a58609f95152ea,33,56),(0xf411061e7dfc22a9b07cd0,35,38),(0x23a2808501610825b93ee6c,35,41),(0x1555e170e99bdca38be263c,36,38),(0x7ec0cc6e667bcc7f570b2c,36,40),(0x13fe6624109ad3f17186794,36,42),(0x2fd3fbb6a29c5cfcb7153a,38,59),(0x34c7180ec1f288cda57d96,38,60),(0x8299133ec16da857a1fc8d,39,48),(0x70467fe8fb656ae1a4c735,39,50),(0x420096cda1218ebffa5a9d,39,51),(0xc0db0687062d99bd1dba7d,39,59),(0x634873b016196747a295b0,39,61),(0xdbe9e41b066e45400404b,40,44),(0xbec4771ddf935107dcbfc,40,50),(0x56fa026dfd1890810cd03a,40,62),(0x2239f7b3480d31f810a64,40,63),(0x27f06f4c7b0b8775df7c6a,41,49),(0x7fccde312922dbf89aacf,41,59),(0x1764602301366ee7fde931,42,44),(0x12ae699c3e2284477ea5d9,42,54),(0x52de9d7519292934e7bc2c,42,57),(0x72b7d863a89774147ee1e3,42,60),(0x5c2c7dfceaad4c4d7c604d,42,63),(0x32742805c76b0df4eadcc9b,50,50),(0xc9907ac9f81fe349467443,50,51),(0x34d0d7b40b21f48f55c5b92,51,56)]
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
theorem conclusion : AffineWireTree.Solves t10173 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10173

namespace W113Vega13.C00.N10174
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10174
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10174.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2b18327ad4e24885c0,0x1121010000011,[.raw 2 0x1777ff5 19 0x13e0138012c060533052c0620021902180a0b]⟩,⟨2,0x4c1866011c15d92c40,0x110101001120,[.raw 2 0x35ddf5f 8 0x13b020136022204]⟩,⟨2,0x5c2bf15710cba38b4,0x110101002110,[.raw 2 0x35ddfd7 6 0x13b02012d02]⟩,⟨2,0x1e8bd20e5ea5e7b6c4,0x1001010110021,[.raw 2 0x1f775fd 8 0x136022204013b02]⟩,⟨2,0x1a3ba50c3fc7b8c6c0,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013b02]⟩,⟨2,0x2f6bfc7a2a7de13e50,0x1110021000011,[.raw 2 0x15fdff5 19 0x13e013c013906053c05300220021d06180a0b]⟩,⟨2,0xa9e2d1f3f07e8938c,0x210010000111,[.raw 2 0x3df7fd5 10 0x13802013e013b012d06]⟩,⟨2,0x1e5d5525ef1c5226ae,0x2010010000111,[.raw 2 0x3df7fd5 10 0x13902013e013b012d06]⟩,⟨2,0xaee12cac66b4c382a,0x110020000111,[.raw 2 0x35fffd5 25 0x13802143e193c0a3a05320f2b0a2406200219121804172d15]⟩,⟨2,0x33f79227de86f324,0x1010010000112,[.raw 2 0x1df7fd7 17 0x13902053c05300220021d021804120a0d]⟩,⟨2,0x355dd41b7fd85decc,0x110100101120,[.raw 2 0x35df75f 8 0x13b022204013602]⟩,⟨2,0x10c991011c8655edb8,0x1000110101102,[.raw 2 0x1fd775f 14 0x13b013901350131012d0a013d02]⟩,⟨2,0x166475ca8f2dab2162,0x111001010012,[.raw 2 0x357ddf7 14 0x13d02013b013901350131012d0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10174.length) := [(0x2ac99edde73520ba10,13,49),(0x1a375fbe2119bd0048,14,36),(0x1ccdbb6b353fa31b84,16,48),(0x4efa0f1152791e7f00,16,53),(0x18c6988d43bb1c2f1a,16,57),(0xf628961a42edf36a4,17,29),(0x27a0ec75e838542e00,17,34),(0x9e1da335c88b4b556c,17,36),(0x27f8e6ab07810e0df4,17,62),(0x100e895aea25c198e8,18,29),(0x10a49e703162bbd330c,18,36),(0x6e170014e61f94b66a,18,44),(0x3fdff50bf80600428,18,59),(0x79a52c7082f6060b14,18,62),(0x3935846f303cb9fd2e,19,44),(0x855a8831d787884e80,21,34),(0x18240db4c5cbc5a546,21,56),(0x52729fc82a4cae05fc,24,24),(0x3f37a204155636b1a4,24,32),(0xd0825002c3a4c39f5c,24,35),(0xb9cd23b9879260883e,24,44),(0x7b60f798194442ecc0,24,48),(0xbd1c0da2c92cba5f02,24,49),(0x5a922ba856e1a532c0,24,50),(0x11f3c534696bcefc90c,24,51),(0x56f73cb7daa53a4658,24,57),(0x12cfafaa6c21734c328,25,35),(0x5e43e491cd7ca74bf0,25,50),(0xea3fbeac52c6f5ba5a,25,57),(0x2557a6b1f2803dbf56,25,62),(0x62b918e32cd1a2478c,26,34),(0x150536531740f5ceae,26,44),(0xa827aeae54207cebf0,26,56),(0x9609cd7d7b90452f0,29,32),(0x93afce8e99d2758660,29,35),(0x11dcd04d783c4ba44a,29,45),(0x93396fa16631c7af4,29,49),(0x8de7d40643ef5820e0,29,51),(0x231809ef19aeaa20e8,29,56),(0x533b5b875afa428878,29,57),(0xb20ba298a4f6f3806a,31,44),(0x13abe3c91cfca045fbc,32,34),(0x147cc6fc7bcdb5124c8,32,36),(0x6f43d0a8f67b0a90ee,32,50),(0x11952614b47ae81b82,32,53),(0x625a9c74e575698984,32,60),(0x33344796237c244dfe,33,56),(0xf6dce9608ba23075e,34,38),(0x626a8db9d0dc101d2,35,41),(0x12cc09af7abc10a70e,36,38),(0xdd64b63073c362aa8,36,39),(0x2bb2977b9ad9ff11570,36,51),(0x56435165c78d7b3784,36,53),(0x47f55074fc18eb719,39,44),(0x762fa9583083c0c37,39,57),(0x10656532852a4319be,39,59),(0x5ced49df6806165e0,40,50),(0x8b03428af06be823a,40,56),(0x43e04fd56c46b9837,41,50),(0x41015913b7a05a5ca,41,56),(0xd9069f195a71bd16,42,56),(0x4e1837999680e51796,44,44),(0x93f901c7a4ab2799e3,44,48),(0x1206ef91da268c1ad2,44,54),(0x7471186e126656b375,44,55),(0x869373d35c4a068314,44,57),(0x382d97da60aedca2a8,48,57),(0x21b21d2bfa4d439c782,48,62),(0xec7c5ad51969550a84,49,60),(0x11253d3d79febd446dd,50,50),(0x148d9391d1d71963fe,50,51),(0x71ca4ef6d9eec3df9e,50,53),(0xa6dfeb6d07567eab57,51,56),(0x138c4523da652b0e141,51,60),(0x234ecb3487a76fa176,53,59),(0x742e0f07fe1c1fa14d,53,60),(0x25eb3bb32d5272609f4,54,62),(0x99474033023f741d6f,56,57)]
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
theorem conclusion : AffineWireTree.Solves t10174 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10174

namespace W113Vega13.C00.N10175
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10175
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10175.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x9b638962fafe6be1e3ba0c,0x11021000011,[.raw 2 0x3d7dff5 10 0x13202013d020b020406]⟩,⟨2,0x3a8a154d87e0993ce4f812,0x111021000011,[.raw 2 0x357dff5 10 0x132020b04013d020404]⟩,⟨2,0x26ffe8e337c1aaa8cebfa46,0x1000210101100,[.raw 2 0x1ff775f 22 0x13d02012a01290128012701261421461d141a01af11]⟩,⟨2,0x40488b65d882fc36450c6,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13d0204040132020b04]⟩,⟨2,0x1c4d8060e664a050662070,0x10120101100,[.raw 2 0x3ddf75f 23 0xf3d05380a32052c0a220620021d02180f110136020b04]⟩,⟨2,0x797534de08106bd8e85c2,0x111021010011,[.raw 2 0x357ddf5 17 0x53c05300220021d0218040d0a0d013d02]⟩,⟨2,0x102f0c0605719d11053694,0x1001021010011,[.raw 2 0x1f7ddf5 23 0x13602053d05380a350f2c0a220620021d02180a0b0f13]⟩,⟨2,0x7c78f73ae2883848efff84,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013d02]⟩,⟨2,0xd4bff96cc8bdcd64c72a46,0x1021010001011,[.raw 2 0x1f77f75 19 0x12c02053905350a230420041d02180a0c0a0f]⟩,⟨2,0x40f15bf4ea59818b2630b2,0x110101001120,[.raw 2 0x35ddf5f 8 0x13b020136022204]⟩,⟨2,0x2b16e00fd670183c4d0162,0x1001010211001,[.raw 2 0x1f77d7d 19 0x12d020f3d053b0539052f1e23081d02110a0f]⟩,⟨2,0x717f98b58ee4255dabdec2,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013b02]⟩,⟨2,0x1ac074bce0084c9a49bff2,0x110020000111,[.raw 2 0x35fffd5 33 0x13802283d2d3c01823a503628352832052f05280226102002193418041702891b]⟩,⟨2,0xe447e8be9bb6761bae9946,0x1010010000211,[.raw 2 0x1df7ff5 17 0x13902053c05300220021d021804110a0d]⟩,⟨2,0x5beac4d2e94fcad4d8fa0c,0x110010000121,[.raw 2 0x35f7fdd 6 0x13802013a02]⟩,⟨2,0x6a4c1a89917cb72b205292,0x1010010000112,[.raw 2 0x1df7fd7 17 0x13902053c05300220021d021804120a0d]⟩,⟨2,0x9db994b6fb799764f77e8e,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13d0205303c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0xa3caa0a5a48d3b50b7015c,0x110101200110,[.raw 2 0x35ddfd7 19 0xf3d053b0539052f1e23081d02110a0f012d02]⟩,⟨2,0xa69ee08e214848627f68f4,0x1001010110021,[.raw 2 0x1f775fd 8 0x136022204013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10175.length) := [(0x18724791d9669e41e47fa4,13,14),(0x1bf415428905ce5e903364,13,17),(0x1826320499def20b1ebb630,13,18),(0x5e913d6d0f241ff78e438,14,25),(0x80682fbdcb6539416cdd0c,14,54),(0xad599fd540793c93d78cae,14,60),(0x856d053eba91b27dbd594,15,26),(0x1d2fbb181070dd892b6d8c,15,32),(0xd5a2a93b388c01f83be5c2,15,52),(0x20688dff34f88d1ed55bd00,15,57),(0x133c541bf4aa12860b4aea,15,61),(0x1808916b1e8a93fc2658cec,16,17),(0x610bf976b501857d0c71fa,16,55),(0x17174efc4c82279372c4b7e,16,56),(0xb34d9bd8a2461d4310eba4,16,57),(0xf2bdc1d444784f0ea85596,16,61),(0x635151e6a54869d5fdddb4,17,24),(0x1042f547793921f8faf7fd8,17,26),(0x3904cc0c7aaa2c0e16608c,17,29),(0x1fe5138e8ecc0ba262926,17,39),(0x172766b0c6cd255e114760c,20,48),(0x24f05649718f47907163c0,20,53),(0x1128b49fd3b1a6385176be0,21,54),(0x7760bcee677c2d0c46bae,21,60),(0x34ba86215dbc60495429f0,22,25),(0xe0e631848e2bce44a857ec,22,26),(0x893b8267821f8237547734,22,56),(0x94a8079de9ac33991ad6c4,24,24),(0x20c24ffe40dfd47e096a24,24,32),(0x11a2b5b7173af07e804914,24,42),(0x13e81a611589661350863a,24,49),(0x13030f6326cd90911540548,25,44),(0xf5a0fed80ba1e2e92b8f8,26,26),(0x1a23e631d07bccd099633c0,26,35),(0xf8490e17562b0e216fc792,26,55),(0x13df4af3136f9d5ebe1f388,27,29),(0x25151c1bd68b04a058a1830,28,29),(0x942372ef969accffa8a850,29,29),(0x1fef820f91c2e34090e5a20,29,32),(0x14731c4dfe71d618a8650,29,42),(0x1d240fef35480cc725fd2d0,30,32),(0x24f05649718f47907163c0,30,49),(0x16aab114d5d5d313a67c32a,30,57),(0x4861c7cd05f1d32899acc30,31,35),(0x19209683cc7990aedd09342,31,44),(0x2e5cc72de21812ac78da2da,31,57),(0x1c81068dd12a9345ae5e24,32,32),(0xa36439f12b25701db258e8,32,33),(0xf7fde49061e9d01b11919c,35,38),(0x157e190087f53de0e7b0ba,35,40),(0x1812b25a02017ee3a0f8bdc,35,41),(0x3ce66f6f025f8ea577f677,38,45),(0x102d004fddab1cf5642bc5,38,48),(0x151bfecaefd24465ce721c,38,50),(0xfa2a917e79469859e664a,38,60),(0x5a4a0fb0431dd3073a76a0,38,61),(0x25356465e199b29596376d,39,53),(0x2ea67db9261d331205ac8c,39,54),(0xbfeab3dca1bd7468649b3d,39,59),(0xb618f74d190b5ada47159,39,60),(0x1a5154bb2062f1012f6c37,40,44),(0x1c0884ec9171973167ba1d,40,59),(0x11c53060b96d90dba3680d,40,60),(0x100d9cb6455031c31333023,40,61),(0x55ee2043f7df845ebe5af7,41,48),(0x2584a8b6617a82da538bbb,41,49),(0x44380fa88e4b62b66a6f9,41,51),(0x56e3b8103f573037cc51cc,41,59),(0xc5f887006829d00cbb832,42,44),(0x3211e9d6fbfb3eb4a59a8f,42,54),(0x2783d4f62c88904398a60d,42,56),(0xe9a584dc32026ad0c5ce6,42,59),(0x5c58d7b79be632e91b7960,50,50)]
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
theorem conclusion : AffineWireTree.Solves t10175 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10175

namespace W113Vega13.C00.N10176
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10176.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1099a00b82b03a5ff434a,0x12011000011,[.raw 2 0x3df5ff5 12 0x13202013c013b012d020b08]⟩,⟨2,0x15094b04ca6cea07481f2,0x112011000011,[.raw 2 0x35f5ff5 12 0x132020b04013c013b012d06]⟩,⟨2,0x4d765d698ae86cd5498a,0x110211001011,[.raw 2 0x35f5f75 14 0x13b0132012d0224020b0a013c02]⟩,⟨2,0x166d2031690af83821f9c,0x1001010110021,[.raw 2 0x1f775fd 8 0x136022204013b02]⟩,⟨2,0x4bc22582c528b77a291a,0x1021010001011,[.raw 2 0x1f77f75 27 0x12c027d3c323819351933322e012a04290182200a19140d02ac15]⟩,⟨2,0xa252beb59669de72b76,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013b02]⟩,⟨2,0x968bf055819c7f919afa,0x110201001110,[.raw 2 0x35fdf57 36 0x13b0201963c01e13819366435193201c8314b2c0229082801c8241e1d4619461803901b]⟩,⟨2,0x60e6e5c60e65e71f012c,0x1001011010021,[.raw 2 0x1f75dfd 8 0x13602013b022204]⟩,⟨2,0x173145c2655b34806142,0x110101000112,[.raw 2 0x35ddfd7 30 0x2d3b3c381e370f355a33012a042106200c1d06131212061101af19012d02]⟩,⟨2,0x38a91b513f1c3786732a,0x1010010000112,[.raw 2 0x1df7fd7 19 0x139020a3b053505300f2d0220041d04120f0f]⟩,⟨2,0x9648731ea80506cd798,0x112101000110,[.raw 2 0x35ddfd7 12 0x13c013b0132020b08012d02]⟩,⟨2,0x118ef35f79f3777b4f8,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0xe70de1bf713e7908df44,0x110100101120,[.raw 2 0x35df75f 8 0x13b022204013602]⟩,⟨2,0xa0fb9f15a12ce3b0b2b2,0x110010000121,[.raw 2 0x35f7fdd 6 0x13802013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10176.length) := [(0x4051109b04d268e9ece8,13,13),(0x176a80d15ac8188ffe620,13,18),(0x8f8bc79150496a698a0c,13,29),(0x43846a030491448ac17fc,13,57),(0xd20f27973e4c7c9ccd20,14,29),(0x750eee64cb67d578cd98,15,49),(0x24914490621ab76b40fe,16,48),(0x8e9c2758fd063310118e,16,52),(0x163c1ee0f7e36adb10310,17,18),(0x5fd2e08cb80a980dd2ac,17,19),(0x2d274ad6d7e84b301ebc,18,19),(0x50be62a457a6e5e08edc,19,19),(0x4a348c8ff7c993f4f5c,20,50),(0xe0d849144607cd0fcb70,20,53),(0x285b15a1e4c118590698,20,56),(0xaba48d19f8f09741f0,21,29),(0x67b98fdde3a49de8d8c,22,24),(0x3f94a73c3cfb019861c4,22,25),(0xe2414cfcbcf54994ec6,22,56),(0x36ec0b3ef4467316f40c,23,32),(0x1ee41ea053834f7ac2b84,23,34),(0x124b8d580f563188ed622,23,44),(0x222b33dcebba6630dd0f0,24,34),(0x67c15cd7a416ece6084,24,40),(0x1444aa1357487184cd98,24,42),(0x24ce692f11b3d3da8db18,24,49),(0xe273cc0815b87df2d160,24,57),(0x3cd914aac7f7ef6ade4f6,24,60),(0x700417c0f2c8b75a453c,25,29),(0xb3056a7812ff94eb3484,25,32),(0x68c072342b2cba74e053c,25,35),(0x25cde7a560b2c3625de76,25,44),(0x70495800b0faad71a50a,25,57),(0x7684ac23212ca67a0a184,25,60),(0x227abcee5ff619c34dfe6,26,44),(0x329da4df5c8be20233326,26,56),(0xd8c83b4047e60da8e1e,26,57),(0x10a77940813b6b12b7754,29,33),(0xb18b19a6b11e465a88a,29,40),(0x43f389193cf9915ac336,29,57),(0x18470c9a921e6d5124dcc,30,34),(0x1736fc4b024e7ca87629a,30,49),(0x92eb1dceaa6f7c898374,30,57),(0x38bfcc33a90d5ab03a02,30,60),(0xb9d3fef036972ebba69c,31,32),(0x20ccea0e7f3d9305e2f78,31,34),(0x34a121477af9298dd9b3e,31,44),(0x267acaa23f35cf02be0f6,31,60),(0x624707d3bb58af0aa5a8,32,32),(0x1ba5ff570b22096417e,32,41),(0x372ca12d64e63e33499a,32,50),(0x211a10e15aaffe0f162a2,33,57),(0x6cfe0c67074d41b345f6,34,40),(0x61304497daa5753886ec,35,38),(0xb0d74c394a1df4d5b820,35,41),(0xce8720d7a964f10db076,36,40),(0x66719e8bc29b6270bbd4,36,42),(0x47c82dd42fcbcbbb3b67,38,44),(0x99bd7d66b854a774627,38,49),(0x1c5e941962d8cfb28c56,38,50),(0x4214f109b58af8c98d,38,56),(0x18bbe1fc0432c30d2279,38,60),(0x1ccb6af9ffaeb9cb9bb1,39,44),(0x2fd0e6083b19d6940f38,39,56),(0x4a537a42d0015458eeba,39,59),(0xdeb2be1d56e0bd1adb2,40,44),(0x2b29dabc0797683dcb27,40,49),(0x51bada2a9c6103d87810,40,50),(0x47308229795a0c19acf0,40,56),(0x50d43ca378d6f53c83b4,41,50),(0x29fab2e74f6d57ab68aa,41,56),(0x45c5f4ca28b7d1b0d34,41,59),(0x1e56c2f7cf98e3d22c5d,42,44),(0x368c1002e096aa78ea82,42,56),(0x7051063b2972535c9a76,42,59),(0x50ae4d2776a3d6d2ed53,49,53),(0x1054c02280db2b5ef0a82,50,50),(0xd3ed195827bf3fca40d2,53,60)]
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
theorem conclusion : AffineWireTree.Solves t10176 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10176

namespace W113Vega13.C00.N10180
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10180
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10180.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x57dff,0x1001021010011,[.raw 2 0x1f7ddf5 23 0x13602053e053c05350a220220021d021804100a030f13]⟩,⟨2,4765,0x1010010000211,[.raw 2 0x1df7ff5 19 0x13902053d05350a23041d021804110a030a0f]⟩,⟨2,0x22785,0x1010010000112,[.raw 2 0x1df7fd7 19 0x1390205350530052d0220041d041214030f0f]⟩,⟨2,12164,0x1010010001112,[.raw 2 0x1df7f57 19 0x13d020c04053b053505300220041d04120f0d]⟩,⟨2,0x21c44,0x1021010001011,[.raw 2 0x1f77f75 19 0x12c02053905350a230420041d02180a0c0a0f]⟩,⟨2,32869,0x110120101100,[.raw 2 0x35df75f 23 0x53e053c05350a220220021d021804100a030f13013602]⟩,⟨2,0x1f6ab,0x110121001110,[.raw 2 0x35ddf57 8 0x12f020304013b02]⟩,⟨2,70693,0x110101001112,[.raw 2 0x35ddf57 10 0x133020b020306013b02]⟩,⟨2,37968,0x110010000211,[.raw 2 0x35f7ff5 28 0x13802413e5f3a41393c330f3101261a20181a141806174c1101eb17]⟩,⟨2,73428,0x110010001112,[.raw 2 0x35f7f57 25 0x134020a3e0f3b053a0a3305310a240220041304110a0c1915]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10180.length) := [(1625,0,0),(1948,0,1),(2095,0,2),(1476,0,3),(2640,0,4),(3180,0,5),(1661,0,6),(2405,0,7),(2273,0,8),(2225,0,9),(2341,0,10),(1639,0,11),(1863,0,12),(0xa00f1,0,29),(1419,1,1),(2712,1,2),(2857,1,3),(2662,1,4),(1919,1,5),(3039,1,6),(2322,1,7),(2237,1,8),(2671,1,9),(2355,1,10),(2645,1,11),(2842,1,12),(0x13ef60,1,17),(0x5113a4,1,57),(0x80b16,1,62),(1063,2,2),(2664,2,3),(1399,2,4),(2772,2,5),(2189,2,6),(2470,2,7),(3091,2,8),(2220,2,9),(2759,2,10),(3193,2,11),(2513,2,12),(1065,3,3),(1824,3,4),(2790,3,5),(3666,3,6),(2726,3,7),(1944,3,8),(3277,3,9),(1842,3,10),(2562,3,11),(2105,3,12),(510,4,4),(3956,4,5),(1461,4,6),(2423,4,7),(3379,4,8),(2127,4,9),(2737,4,10),(3049,4,11),(2243,4,12),(721,5,5),(2024,5,6),(2070,5,7),(1901,5,8),(1852,5,9),(2476,5,10),(1646,5,11),(2753,5,12),(890,6,6),(2167,6,7),(3880,6,8),(2202,6,9),(3452,6,10),(3748,6,11),(3123,6,12),(0x13dce8,6,29),(1199,7,7),(2709,7,8),(2344,7,9),(2643,7,10),(2573,7,11),(2551,7,12),(458,8,8),(3145,8,9),(1490,8,10),(1532,8,11),(2043,8,12),(1002,9,9),(2844,9,10),(3384,9,11),(3184,9,12),(889,10,10),(1850,10,11),(1901,10,12),(1060,11,11),(2385,11,12),(0x1505e8,11,44),(1173,12,12),(0x3c6be,12,44),(0x11e36e,12,58),(8490,13,29),(0x472c6,13,48),(67708,13,61),(27073,15,44),(0x245da,16,17),(26394,16,19),(0x76b11,16,48),(0x6bfaf,16,49),(0x2599b,16,51),(0x34086,17,24),(0x830f3,17,44),(62545,17,47),(0x2b58a,17,54),(0x70466,17,56),(72175,19,29),(47743,19,47),(99575,19,58),(51073,21,29),(0x1d645,24,44),(0x591db,24,51),(0x55b6d,24,57),(64368,24,62),(77437,25,29),(88174,25,57),(93663,29,33),(62,29,41),(67001,29,43),(0x6e7d1,29,46),(65175,29,50),(78191,29,51),(0x3f410,29,54),(0x59bde,32,56),(0x191a3b,34,44),(0x59fd4,34,51),(0x131401,34,56),(0x61a89,35,36),(0x8dc3e,35,48),(0x160dba,35,54),(0x3d708,35,58),(0x67933,35,61),(48103,36,39),(0xfd7f5,36,44),(0x129eaf,36,60),(0x627ea,36,62),(23885,38,44),(19771,39,49),(0x20ff0,39,56),(58238,39,61),(0x114112,44,59),(0x8f6c1,44,60),(0x27724,47,49),(0xe824b,49,56),(0x9d5b3,51,56),(0xece0b,52,57),(0x30ff6,53,57),(0x4928f,54,54),(0x17dd86,54,57),(0x697fd,54,58),(0xa5134,54,62),(0x13fda5,56,57),(0x105563,56,60),(0x505f6,57,61),(0x15d712,58,62),(0x14b1c2,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(169,![40,4,-4,-24,37,25,8,-20,-39,-38,-15,-37,-4]),(521,![0,8,-22,2,-40,23,-17,1,30,-15,14,29,4]),(1010,![29,-22,-16,-40,-2,31,-19,7,-7,-3,-7,-30,-23]),(560,![26,-6,4,7,40,-23,15,-6,-29,-25,-14,-6,19]),(904,![3,2,-5,-40,-3,32,30,10,-32,18,-30,-20,-18]),(1831,![14,-16,-11,-3,6,-12,-32,12,-17,40,6,-8,10]),(3138,![30,-15,-3,-18,40,-1,-11,-1,-26,-2,-20,-17,8]),(1082,![2,-3,1,1,0,-2,-4,0,2,-3,3,0,-3]),(803,![21,-33,12,14,-1,-21,-40,-2,20,-32,31,-3,-28])]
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
theorem conclusion : AffineWireTree.Solves t10180 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10180

namespace W113Vega13.C00.N10181
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10181
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10181.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x17237b690bf8b3f01d75e10a,0x11011000021,[.raw 2 0x3d75ffd 6 0x13202013e02]⟩,⟨2,0x5b9b81f12c7878861848ef6,0x110120101100,[.raw 2 0x35df75f 21 0x53c0a350a2c0a220420021d021802100f11013602]⟩,⟨2,0x378cb1f544bd63644f728d8,0x1021010001011,[.raw 2 0x1f77f75 37 0x12c027d3e03c23b04d83902933532300d270226322303d620028e1d32190a185011079d1b]⟩,⟨2,0x491ecb8bcdb5090eb7827e2,0x1100100111120,[.raw 2 0x17df55f 6 0x13e02013202]⟩,⟨2,0x4d02d2f888768677d899a7a,0x110121001110,[.raw 2 0x35ddf57 8 0x12f020304013b02]⟩,⟨2,0x34d170784edb5e16a954ed4,0x110101001112,[.raw 2 0x35ddf57 10 0x133020b020306013b02]⟩,⟨2,0x22f03f1ef8091a1523b932e,0x1001010110002,[.raw 2 0x1f775ff 10 0x13b020133020b020306]⟩,⟨2,0x130893b36a96d4e38c3b5a1c,0x1001021010011,[.raw 2 0x1f7ddf5 21 0x13602053c0a350a2c0a220420021d021802100f11]⟩,⟨2,0x101bf138531c87c4034c642c,0x1010010000211,[.raw 2 0x1df7ff5 19 0x13902053d05350a23041d021804110a030a0f]⟩,⟨2,0x5a57a914bb623e893394934,0x1010010000112,[.raw 2 0x1df7fd7 19 0x1390205350530052d0220041d041214030f0f]⟩,⟨2,0x649e3fd5692ecd606c0fd58,0x110010000211,[.raw 2 0x35f7ff5 17 0x138020533052c02200219021804110a0d]⟩,⟨2,0x3d6743279c5e29b4e408f3a,0x10010001112,[.raw 2 0x3df7f57 38 0x13d0205d53b02de3701af3502de33082a16280a214620018c1d02a21301d21202a2110e8819]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10181.length) := [(0x2c15e6c2e3b80dc9350ae72,13,62),(0xcf98730e213275eade1ece0,14,29),(0x8287578c3bbd7a4f1e4a1e0,14,62),(0x9afbeac2fe8ac0786e394ac,15,49),(0x120a4cafdf7b791c241454ec,15,56),(0x3b6b20d68fb8e31b2ce3b4a6,16,49),(0x1a133295c46419524709e536,16,56),(0x1ce6b4a82da7f8847eb11102,16,60),(0x52ce5d434f5a5b352c6f612,16,62),(0x277971ceeeabc9fc9300520,17,24),(0x4dd1d2f9e49eba232ac81a,17,39),(0x100a49a9c0d6e85aac54e86,17,44),(0x3b5658d49c8fb6cc51cf363a,17,54),(0xe4467fb833deaacf8da668a,17,58),(0x1c2815eb2c2c723bbfa2b60,18,29),(0x9fce1b9ae4575c894a0f3b2,18,44),(0x1b1b4d17004779412af60c4,19,44),(0xc32b8a7c4317c1cbce603e,20,53),(0x5f65fcfddff07379866696e,21,54),(0x83414f704498a0d3724a04,22,24),(0x1d1948cf712abb826e51068,22,36),(0x473f40afcfed05bbd396afa,22,53),(0xb7da7176ba98869f13777ca,22,54),(0x133a1be2c78e284c6297130,23,29),(0x24a43294ba8173923f3904c,23,35),(0x70f268f136e8d3141c410d8,24,24),(0x16203dfdf2bab01a733d75f4,24,34),(0x5945b88abf45638accc1e2,24,39),(0xd6af0212319e0b8e40fda68,24,55),(0x6fcdc2590af0e538f494630,24,59),(0xb1d2a9117d39899200752ee,24,60),(0xca50f108c12941dbf3e6fbc,25,25),(0x160d25b6e8020bff281fbba8,25,29),(0x445e22837a75eaacafaf65c,25,32),(0x21fc48d074c2a422d067ffb0,25,35),(0x46a5aad2e4a90c81ea07b410,25,57),(0x226bb141ec7b375d85069b74,26,44),(0x1474797a02f055a6f6adcd68,26,62),(0xa59cba869eb4b66a58dec24,28,36),(0x14ab9f6dda11329efdefbadc,29,31),(0xdac9fcdf895dd790c68dc4,29,38),(0x9d26bc57db7e38533587fe,29,39),(0x3f66b843d3ae912902fabc,29,40),(0x30ae4a8a5bb089c9814732,29,42),(0xbbb6b1e98f2d6244a4f5cf6,29,53),(0x176fb7d5aac777baac387ce,29,54),(0x55711a97496f56692f35c94,30,32),(0x789f01d51c229da6383ac88,30,49),(0x4f27668186a3bbd82607772,30,57),(0x3fd90a03e868342c896494,31,32),(0x137dd75f8782631b1baa3cd0,31,34),(0x238b076ed89b7f4eb64a421a,31,44),(0x256cf68a52430cfe2e765246,31,57),(0x6e6a8085093807d0f7b4204,32,33),(0x2f169d6bbed0c426c7b5e60,32,36),(0xb7ae00f519fa26c3918cbae,32,47),(0x883085bc9126bc30bb9901a,32,51),(0xe7855420669f793ce5921fc,32,58),(0x21756e8af2b29e7515a7e410,33,62),(0x32c99ee698f73cb62fea86,34,39),(0x1b9d19c449b0686391ae798,34,40),(0x2cc7c951841c1a7e1b234d18,34,53),(0xbdddd14296f3f80bcf39f4,36,41),(0x15614e0542d2840f3d61d3c,36,42),(0x3299e214205b19c85e0b3f5,38,61),(0x3ce45401908e802afd077fc,38,62),(0x3399d100f21863b8b8d268,39,39),(0x1f3637f10515098226ed707,39,48),(0x5caec68b4cce4ad2527f5ac,39,53),(0x2ea342a79e5e3660077aaf5,39,62),(0x5dd9a36ebc9d64bd8b1bb1,40,60),(0xe1f9fef46dc8c4097dabb,40,62),(0x3b78f12e1ca5a0f1a2bdc3e,41,49),(0x39ac81ec6b67fbc7d1b8f3,42,44),(0x38681fe576a050969aad285,42,56),(0x4152d6176e0c9bc78673501,42,61),(0x3ec3baafdb321d513062ed1,42,62),(0x24e4915e74263bef1179cd75,49,53),(0x2cbfe2d400ff29ffa3c99382,57,61),(0x141265b2f870d9e09c20fc70,60,60)]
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
theorem conclusion : AffineWireTree.Solves t10181 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10181

namespace W113Vega13.C00.N10182
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10182
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10182.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xa24f5ce,0x1021010001011,[.raw 2 0x1f77f75 34 0x12c0202ac3d02c53901e13819353230082a0129012603ae206e1d5a195a1806b919]⟩,⟨2,0x5fc6853,0x1001010110002,[.raw 2 0x1f775ff 12 0x13b02013c013a0133020b08]⟩,⟨2,0x2958743,0x1121010000011,[.raw 2 0x1777ff5 19 0x13d0138012c060533052c0620021902180a0b]⟩,⟨2,0x412f456,0x110121001110,[.raw 2 0x35ddf57 10 0x13c013a012f06013b02]⟩,⟨2,0x11cf48eb,0x1001021010011,[.raw 2 0x1f7ddf5 21 0x13602053c0a350a2c0a220420021d021802100f11]⟩,⟨2,0x124b46a,0x110120101100,[.raw 2 0x35df75f 21 0x53c0a350a2c0a220420021d021802100f11013602]⟩,⟨2,0x51b9393,0x110101001112,[.raw 2 0x35ddf57 12 0x13c013a0133020b08013b02]⟩,⟨2,0x6194b7f,0x1010010000112,[.raw 2 0x1df7fd7 21 0x139020a3c0a3a05350530052d0220041d04120f11]⟩,⟨2,0xd8fde1,0x1010010001112,[.raw 2 0x1df7f57 21 0x13c013a013906053b053505300220041d04120f0d]⟩,⟨2,0x5cf15ff,0x210010000111,[.raw 2 0x3df7fd5 10 0x13802013d013c013a06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10182.length) := [(0x86e82,0,0),(0x10da18,0,1),(0x10daf8,0,2),(0x10dafe,0,3),(0x10de2e,0,4),(0x10d7eb,0,5),(0x10daa0,0,6),(0x10dac3,0,7),(0x10daf6,0,8),(0x10db21,0,9),(0x10d94e,0,10),(0x10db99,0,11),(0x10daeb,0,12),(0x86d8c,1,1),(0x10db48,1,2),(0x10dac4,1,3),(0x10da28,1,4),(0x10dbb3,1,5),(0x10da48,1,6),(0x10db2d,1,7),(0x10db3d,1,8),(0x10db50,1,9),(0x10db54,1,10),(0x10db53,1,11),(0x10db8d,1,12),(0x42ae275c,1,17),(0x80475c,1,39),(0xf0cbb04a,1,51),(0x304e3b80,1,57),(0x720dc1ab,1,60),(0x14463a8c1,1,61),(0x86d1d,2,2),(0x10daa0,2,3),(0x10d9d9,2,4),(0x10dcee,2,5),(0x10db73,2,6),(0x10dab2,2,7),(0x10da78,2,8),(0x10da35,2,9),(0x10dbcd,2,10),(0x10d9b8,2,11),(0x10da24,2,12),(0x86d28,3,3),(0x10da95,3,4),(0x10dcaa,3,5),(0x10d9a7,3,6),(0x10da9e,3,7),(0x10db03,3,8),(0x10daa0,3,9),(0x10db97,3,10),(0x10da72,3,11),(0x10db0e,3,12),(0x34a6d1d1,3,44),(0xc01c757,3,61),(0x86efe,4,4),(0x10d982,4,5),(0x10db55,4,6),(0x10da43,4,7),(0x10da11,4,8),(0x10d9fb,4,9),(0x10d9c5,4,10),(0x10d9e2,4,11),(0x10d993,4,12),(0x86bf3,5,5),(0x10dc82,5,6),(0x10dc56,5,7),(0x10dc50,5,8),(0x10dcef,5,9),(0x10da7e,5,10),(0x10ddc1,5,11),(0x10dc4e,5,12),(0x86b6a,6,6),(0x10dac8,6,7),(0x10dbad,6,8),(0x10db38,6,9),(0x10db56,6,10),(0x10db8f,6,11),(0x10dc96,6,12),(0x86d64,7,7),(0x10dab0,7,8),(0x10dab7,7,9),(0x10db8e,7,10),(0x10da5b,7,11),(0x10dae2,7,12),(0x86d41,8,8),(0x10da3e,8,9),(0x10dbb8,8,10),(0x10da00,8,11),(0x10da59,8,12),(0x86d2e,9,9),(0x10dbaf,9,10),(0x10d9a3,9,11),(0x10da68,9,12),(0x5c28ddfa,9,44),(0x86d93,10,10),(0x10dc15,10,11),(0x10db9e,10,12),(0x86c7d,11,11),(0x10d9bd,11,12),(0x86cfa,12,12),(0x30cd0c5,15,48),(0x4a67dcd,17,24),(0xbaaa5d7,17,44),(0x10e64f8f,17,56),(0x113c8e15,17,61),(0x1ad95c0b,18,36),(0x2419a73b,18,44),(0x1d00c1f,19,24),(0x58ffff6,19,44),(0x141dcfe7,20,44),(0x5b079fe,24,34),(0xf3a2dd,24,35),(0x161aad40,24,44),(0x1868b577,24,49),(0x25e060bd,24,51),(0xf583717,24,57),(0x23390c2,25,44),(0x16958b07,25,54),(0x4dc49bf,26,44),(0xd4171c9,29,29),(0x73b777c,29,32),(0x399703a,29,33),(0x597d86c3,29,35),(0x413df602,29,36),(0x1b8fa9f,29,39),(0x263df49f,29,51),(0x5e1e3077,29,54),(0xa5fc923,29,57),(0x4cdc8eb4,29,60),(0x159bd5c2,29,61),(0xaf497d8,32,48),(0x3a49d70,32,58),(0x4d01c03a,34,34),(0x4faa0da,34,36),(0x4c16de63,34,44),(0x93160dd2,34,56),(0xe5e2212,34,58),(0x13d7810d,34,61),(0x6f3ca02c,35,36),(0x6d160817,35,48),(0x8f0837e0,35,54),(0x5037f15,36,36),(0x7ab7b04,36,39),(0x4d09dcd2,36,51),(0x7bf1075d,36,60),(0x8dc20,39,39),(0x2173ead,39,44),(0x8ebdb56,39,56),(0x3492f8d8,44,48),(0x2196c24c,44,58),(0x5696e0e2,47,48),(0x8eddfc,47,49),(0x8f88bfb,48,50),(0x643851b,48,54),(0x3afbd2b2,48,61),(0xc08485c,49,50),(0xd7be764,49,54),(0xa9d3207b,49,56),(0x77404854,49,61),(0x187030a8,51,58),(0x385b1ed,51,61),(0x6b840929,52,57),(0xf4326a7,54,54),(0x7f221429,54,57),(0x4d2c754,56,56),(0x4039c943,56,57),(0xb66abe7,56,60),(0x3ef50b32,58,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x148958,![27,-4,-22,-17,6,40,-11,-14,-17,-22,10,-33,-16]),(0xb398d,![11,6,16,13,40,-19,8,-19,-30,-12,-1,-3,13]),(0xbb252,![1,-9,7,-11,13,4,-40,-2,7,5,-2,9,17]),(0x99773,![15,-16,-20,18,1,-25,-2,-16,40,-33,28,5,4])]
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
theorem conclusion : AffineWireTree.Solves t10182 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10182

namespace W113Vega13.C00.N10185
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10185
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10185.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x10d9cec6ed44075540121ae4,0x110010000211,[.raw 2 0x35f7ff5 17 0x138020533052c02200219021804110a0d]⟩,⟨2,0xba3fa77765caea32b5834de,0x110010000112,[.raw 2 0x35f7fd7 21 0x1380205330531052c022002190217021202110f11]⟩,⟨2,0x712d2763e6032b65bd6864e,0x1010010000112,[.raw 2 0x1df7fd7 19 0x1390205350530052d0220041d041214030f0f]⟩,⟨2,0x232ef281bf7a710cb4efdfa8,0x1021010000011,[.raw 2 0x1f77ff5 22 0x13e02012a012901280127012614214620141a01af11]⟩,⟨2,0x1efcbcd851c900920127c356,0x1001010110002,[.raw 2 0x1f775ff 10 0x13b020133020b020306]⟩,⟨2,0x138629383a64975c8de41c02,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13b02012f020304]⟩,⟨2,0xce6caf80972c1523b481512,0x120010000111,[.raw 2 0x37f7fd5 15 0x138020f3e053a0620021702110a0b]⟩,⟨2,0x1bd69ec91eabcae521de80e6,0x1001021010011,[.raw 2 0x1f7ddf5 23 0x136020a3e053d0a350534052c0a220620021802120f13]⟩,⟨2,0x71e7740f91762d3fd1a7080,0x110120101100,[.raw 2 0x35df75f 23 0xa3e053d0a350534052c0a220620021802120f13013602]⟩,⟨2,0x53c0abf2a2bba1a9f5cb0e6,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0xd7397e12cf4a4b32332064a,0x110101001112,[.raw 2 0x35ddf57 10 0x133020b020306013b02]⟩,⟨2,0x222cbe423f783cd29e8c233c,0x110210001110,[.raw 2 0x35f7f57 25 0x13d020f3e0a3c143b053605351433062002180a1202112315]⟩,⟨2,0x2467b9599dccbf9174e7dc9e,0x1011020000011,[.raw 2 0x1d7fff5 21 0x13e020a3d05360a350a2d02210420021902110f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10185.length) := [(0x1238d6f5a4ce3bd9065a47ae,3,38),(0x9988347a4d4bdc163849b6c,3,39),(0x1caead17d19b5988a8b2037c,13,26),(0x7ee6a0e54aba9816377de34,13,29),(0x24c08895c90defb4d9feb8e,13,48),(0x2eb50b79f12e87617ccda404,13,51),(0x10f91845b1f5e5b71c51e3d4,14,17),(0x55847fb880d0b517f657ab8,14,29),(0x1063f7feaf3950f17084c92e,14,54),(0x224d70cde0ba5e8f13ce794,15,48),(0x452be6ea744da506ae960c4,16,16),(0x54062c5fa3218a68fe898b8,16,26),(0x7203f8b05f5a8b3338be666,16,56),(0x4806eaa69c9d7d3841c12404,17,19),(0x6bf44cdfd24242aba59bf6,17,39),(0xb70687d71b9cd94bfc04334,17,44),(0x961da204792ff9283802488,18,18),(0x9257723b12b2feefe29a94c,18,29),(0x2022c0711eed4671a030f538,19,55),(0x184d5f46f26c0950bf6f5260,19,56),(0x6c895b74e20648dea462389a,19,62),(0xbb2541d306e207dca0b4308,20,24),(0xaf92b81bdcc8dfa38eb081a,20,56),(0x3b3d799ea5884ae2ae68ae76,21,54),(0xe6cd6ae17810c29e844f62c,21,61),(0x742fa5aad110a2aed28a0e4,22,24),(0x3b77b991ccd200ae94bac9c2,22,56),(0xb31197ea3844cd563d2cdec,22,61),(0xaed85676ea9c743c4e01c40,23,50),(0x6439f7cc4f4e28a8506e1b0,24,32),(0x26531e8703da9bbf4ae8b3c,24,33),(0xad12a020a2e3485cf82a34,24,39),(0x1c7064b2b5e7c4213c9c848a,24,51),(0xe9a0f916a669b6ba8f9a0,25,29),(0x1cc5faa1082864c3d271b2a0,25,32),(0x498824e59e4fe1efdfd09c08,25,50),(0x1b94055533ad3234f134ee1c,25,60),(0x187594220afefe11a84863a8,26,26),(0xa3ccdda61d1519dc618ba8c,26,57),(0x1d73e4ae838d551b3e33dcca,26,62),(0xfc205d29ec06270be36dfb8,29,33),(0xa6c76522eccc697742d8fc,29,40),(0x116f00af8fbf33138c5d4736,29,51),(0xa8ecd22a4d5d3519246324a,29,54),(0x8aa0507c4207be01a0a8a56,29,57),(0x155ae5e7c4a9dc8c376f9ec8,30,32),(0x7c8189f7e34a85f13c1a9fbc,31,44),(0x1401462b62796219c36bd84c,31,51),(0x187ea750749cc2a2ada8acd4,32,32),(0x38da6ed94b6098252256ee10,32,48),(0xdc1606ce0d54f36fd36dc12,32,53),(0xfefb88d112ba0d7a89c2136,32,56),(0x21b3a6e21c1d7f65057cee18,33,33),(0x15df028222a0be3226dada10,33,56),(0x33e3e5bb123d7172ce0efd98,33,61),(0x1bd55011de09a7de1a6e30cc,35,41),(0x5fe9fec0bf4098217b885b6,36,38),(0x51cdf9daf6a0ab3197be0be,36,40),(0x1c6c45ac6866a2d40d91f00,38,44),(0x1dd9476f08b16990505954,38,48),(0x131a593fd49ea2ea2c9392a,38,51),(0xcad00c5f4a65e288adbe49,38,54),(0xfe939edd5d0b4d8471dbe6,38,58),(0x8b7a58e1338d2fa1cfc6c2c,39,48),(0x21e8cba1d6cd583c0e4157d,39,52),(0x2ac0b7e560296c5c5df784,39,53),(0x54bba13b4098e1c8f29c276,39,54),(0x853059f40bc59c2b3f0ae1b,39,61),(0x6ca674b0ae4612464e4ba54,40,49),(0x41aa5557bd2d907aa1753c0,40,50),(0x17433ece79a92f68529b824,40,61),(0x26d46e39ad67c419a43d3b2,41,49),(0x4bf87f24368dc917e9a0723,41,51),(0x41369c28a1c9a556965205,42,60),(0x10fdca5059034f222f75829b,42,61),(0x3993f05fad74d885da7f17,42,62),(0x3a86381e49aabd13e8401040,44,53),(0x96582bdef72416beee41bfa8,51,53),(0x14de156d9ac1fc60b469ff0d,53,58)]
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
theorem conclusion : AffineWireTree.Solves t10185 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10185

namespace W113Vega13.C00.N10186
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10186
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10186.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x96015aff74c9e3d03483e,0x11012000011,[.raw 2 0x3d77ff5 8 0x13202013e020c04]⟩,⟨2,0x2e3098a75423ae31860a6,0x1010010000112,[.raw 2 0x1df7fd7 21 0x139020a3e053d05320530052d021d021c06121411]⟩,⟨2,0x4669df5c5f8ce69a6d3d6,0x11021000011,[.raw 2 0x3d7dff5 12 0x13202013e013d013b020c08]⟩,⟨2,0xa9b336deda12c80ca38a2,0x1010010000211,[.raw 2 0x1df7ff5 25 0x139020f3e053d05340a3205300a23041d021c04180a111e15]⟩,⟨2,0x521fe4f106f7dd770317e,0x110010000211,[.raw 2 0x35f7ff5 17 0x138020533052c02200219021804110a0d]⟩,⟨2,0x1bf87ae447090f4532718,0x1021010001011,[.raw 2 0x1f77f75 39 0x12c0202de3c02de3b03a93903a93801af350a2a0329072604e22001aa1d1e191e18641109fb1b]⟩,⟨2,0x9b7a9d5de20a646a62a8,0x1011010000211,[.raw 2 0x1d77ff5 8 0x139020904013e02]⟩,⟨2,0x7d2cd4f6680cc9855d56e,0x1011012000011,[.raw 2 0x1d77ff5 6 0x12b02013e02]⟩,⟨2,0xc443b9df1130163b93ce,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x73dc6f80ebddf4cf4b568,0x1001010110002,[.raw 2 0x1f775ff 10 0x13b020133020b020306]⟩,⟨2,0x8a6b31aa38b031340742a,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13b02012f020304]⟩,⟨2,0xbe43882b778460ff4724,0x110010000121,[.raw 2 0x35f7fdd 6 0x13802013a02]⟩,⟨2,0x29e7e92290c2e1336b69a,0x110101001112,[.raw 2 0x35ddf57 10 0x133020b020306013b02]⟩,⟨2,0x15ee3648b91de38300094,0x1100120111100,[.raw 2 0x17df55f 12 0x13e013d013b020c08013202]⟩,⟨2,0x390f8963ec4ee2c25f63e,0x110120001110,[.raw 2 0x35dff57 27 0x13d020a3b0539053605350532052d052b04200219021202111417]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10186.length) := [(0x89663100bd2010ce944c,13,26),(0x13a012c5c129ecedc12f4,13,44),(0x272acd77bc91becac298e,13,48),(0x4890a8e45cb78bcdaed20,13,49),(0x4890a8e45cb78bcdaed20,13,52),(0x7f7835f26a0e9c760cbb0,14,44),(0x2ce2d643800019a65c940,15,34),(0x1964f25f2b82c2379b31c,15,48),(0x1afcff7073398f1839ff36,15,49),(0x1ba14a9de3654c965986d6,15,56),(0xaddc71314fd1919021370,17,17),(0x8aa2477d61e431cdb0964,17,19),(0x8e666ba74b09d5da55408,17,44),(0xee3337c3b91dc1b935f7e,17,54),(0x1b387c065710031c839c6,17,58),(0x1b3bc26394449a0910507e,17,61),(0x176dc6f8c339326e849cc,18,29),(0x12d44e2325840c23c7e576,18,44),(0x294879aecd67014cac690,19,29),(0xd75dd4ff25d194ec7588c,19,55),(0x41c5a09d8d09a5fa0b1cc,20,25),(0x13f607396771237a7b1824,20,61),(0x203bd49d5d36db4125142,21,60),(0xb2822cd4799e0aa3bd668,22,25),(0x56f00070d44f25f6c69f6,22,54),(0x478f50b2d1d13cb754396,22,56),(0x1db3bea64c856076cdce3e,22,61),(0x112cc42ba54f260922b5a4,25,29),(0xff776a18cf0f06a719038,25,32),(0x1382fe5b80c5857fdc9bc4,25,35),(0x22b2b20bd7791b89eba9f0,25,44),(0xe1bf7ddf4a149f5558f5a,25,57),(0x15e16d48874ee5a0e18b34,25,59),(0xc3f9248fdffc05c4ae386,25,60),(0x14f5c4fa8b10d1acc815e8,26,35),(0x233f27346fbb73c3e0662,26,55),(0x36989f0e4591973c2d1fa,26,57),(0xb7d44353f49289006a2a0,26,60),(0x2a86ad3761bb9e0b6cfe6,27,61),(0x140c7a6501c1f295493342,28,61),(0x8cc3410abfdb76cce548c,29,31),(0x36bf9e4e7ecad5b74bbe0,29,33),(0x39cc354173abcdd1943dc,29,36),(0x43ebe853f717caacc40c,29,41),(0x12596b53dc4316ff5e72d8,29,61),(0x1e19f51e6c5605a02092a8,29,62),(0x54cf9759bcc2ca6ef3b9c,30,44),(0x61d0388f9d7f7ce21266c,30,57),(0x238e6291d0f6409788fd02,31,44),(0x237f4bd3d46c41d11e6ba6,31,57),(0x1502b8e5f56037d11ea4a0,32,32),(0xa32619a262afcc726d728,33,55),(0x5b005b15cbbe950ed1598,33,57),(0x1595da873356ed6730444,34,41),(0x34a15bc83887129d9b97e,35,38),(0x27d7c774342ec23116d8c,35,41),(0x2bb5bef83f7758dfb56d0,36,38),(0x3553108b7618f92fa2c34,36,40),(0x3c055a2acda6ba0548a4a,38,44),(0x1fc8040a4ab019cd41afa,38,48),(0x45ce98dff999aec511f,38,50),(0x49b3c8f03c988fd9a826,38,56),(0x17d5dd949b27cb75325a1,38,60),(0x6aea1616d9d375384de9,38,61),(0x16fd1a379e86404ffb,39,39),(0x242a53b9126753f49b89e,39,53),(0x478dc550408ec3cdad854,39,62),(0x230b5bd166055d2836f37,40,50),(0x31782bb303d69492500d,41,57),(0x18b1bb22c7ff2290cd10,42,44),(0x2561defb341e711390ebf,42,54),(0xd3818fd4c319be0d5688,42,57),(0x53793c798b2808808f93,42,60),(0x1e50fda6500e8d8e3b582,42,61),(0x87bba07fbd5da6d0fd499,50,50),(0x2bd35c72a7c88f255e6f4e,50,53),(0x44ff26bf554a166e4283,51,53)]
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
theorem conclusion : AffineWireTree.Solves t10186 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10186

namespace W113Vega13.C00.N10188
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10188
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10188.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x6007d,0x1021010000011,[.raw 2 0x1f77ff5 22 0x13e02012a012901280127012614214620141a01af11]⟩,⟨2,0x3420b,0x1001010110002,[.raw 2 0x1f775ff 10 0x13b020133020b020306]⟩,⟨2,0x1c524,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,17795,0x110101001112,[.raw 2 0x35ddf57 10 0x133020b020306013b02]⟩,⟨2,83652,0x110110200110,[.raw 2 0x35d7fd7 25 0x53c0a38053505320a220220021d021804100f13013d020304]⟩,⟨2,0x22628,0x110110201110,[.raw 2 0x35d7f57 17 0x5340a22041e021d021802100f0d013d02]⟩,⟨2,34853,0x110010000211,[.raw 2 0x35f7ff5 39 0x1380203db3d01fa3a02de3606d23303db2c0e27062602ca2001961a02ca183217049211108219]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10188.length) := [(7232,0,0),(12979,0,1),(13061,0,2),(13887,0,3),(13809,0,4),(14832,0,5),(14199,0,6),(14763,0,7),(13618,0,8),(13561,0,9),(14251,0,10),(13344,0,11),(12895,0,12),(7442,1,1),(14947,1,2),(13965,1,3),(13789,1,4),(13184,1,5),(14744,1,6),(13927,1,7),(13832,1,8),(14326,1,9),(13647,1,10),(14192,1,11),(14875,1,12),(0x72735,1,15),(0xcc85e,1,47),(6994,2,2),(14046,2,3),(14699,2,4),(14077,2,5),(13796,2,6),(14004,2,7),(13900,2,8),(14003,2,9),(14394,2,10),(14344,2,11),(14290,2,12),(6999,3,3),(13905,3,4),(13951,3,5),(13970,3,6),(13972,3,7),(14022,3,8),(13993,3,9),(14006,3,10),(14012,3,11),(13968,3,12),(17554,3,38),(60606,3,39),(38113,3,40),(0xb5247,3,54),(6439,4,4),(13346,4,5),(15143,4,6),(14272,4,7),(13753,4,8),(14134,4,9),(13448,4,10),(13703,4,11),(14215,4,12),(6887,5,5),(13867,5,6),(13657,5,7),(14196,5,8),(14021,5,9),(13517,5,10),(13807,5,11),(13859,5,12),(6265,6,6),(12880,6,7),(14444,6,8),(14061,6,9),(14202,6,10),(14698,6,11),(14450,6,12),(6435,7,7),(14539,7,8),(14116,7,9),(13778,7,10),(14425,7,11),(14300,7,12),(6885,8,8),(13859,8,9),(14114,8,10),(13706,8,11),(13697,8,12),(6986,9,9),(14107,9,10),(14053,9,11),(14060,9,12),(6782,10,10),(13861,10,11),(14146,10,12),(6915,11,11),(14142,11,12),(0x137ffd,11,17),(0x79fd8,11,48),(0xcb274,11,51),(0x1abd59,11,60),(0xd8e00,11,62),(7185,12,12),(0x2700ee,12,53),(0x6eb69,13,48),(56129,13,58),(0x499f0,15,52),(0xc4d3d,16,56),(0x41f6e,16,60),(0x4c97c,16,62),(38359,17,24),(0x49ae3,17,29),(0x13470f,17,36),(0x74b3f,17,44),(7580,17,53),(0xa35ed,17,54),(0x5226a,17,56),(0x9983d,17,62),(0x92121,19,62),(0x2802c,20,52),(0x2e49c,20,56),(0x16d36c,24,35),(48669,24,39),(0x2fb11,24,48),(0xd5558,24,49),(0x7b891,24,51),(0x1fc77,24,56),(95263,24,57),(0x7b011,24,61),(34701,24,62),(0xa3c22,29,36),(11328,29,39),(0x2f07a,29,51),(0xbd8f3,29,56),(0x43cdf,29,62),(0x200c79,32,36),(0x2b2db,32,52),(0x359e9,32,58),(0x32e39,33,52),(0x7bc64,33,56),(0x242e93,35,35),(0x7bb8b,35,36),(0x18f30b,35,50),(0x41d14,35,53),(0x393903,36,44),(0x23510,36,50),(10828,36,54),(0x1eb7c,36,57),(0x217165,36,61),(31866,38,52),(6896,39,53),(11112,39,54),(0x18e0e1,44,44),(32488,44,52),(0x15c968,44,53),(0x11cc56,44,54),(0x1c3896,44,55),(46631,47,51),(74878,48,54),(0xd8e69,49,54),(0x23335,49,56),(0xb8c8b,50,50),(0x112f20,51,54),(0x7d3ad,51,56),(0x1deeb,52,57),(0xd2b3a,53,53),(0xf6684,53,57),(0xfb0db,54,57),(0x5d11e,54,61),(67240,55,56),(9211,55,62),(0x16aa9e,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(497,![35,-21,34,0,-38,-40,3,-34,18,14,-36,2,22]),(910,![36,-40,-23,0,-9,18,-12,4,3,-9,0,-14,-28]),(64,![14,11,-9,0,27,1,-40,-29,14,1,6,17,7]),(1209,![15,10,-1,0,1,30,-1,2,-40,9,-37,20,10])]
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
theorem conclusion : AffineWireTree.Solves t10188 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10188

namespace W113Vega13.C00.N10189
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10189
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10189.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xb677bf774d0165f524,0x11012000011,[.raw 2 0x3d77ff5 8 0x13202013e020c04]⟩,⟨2,0xca9f1effabb75b31e,0x1021010001011,[.raw 2 0x1f77f75 40 0x12c0202de3d02de3c02f73905d53801af35082a0f290726059e2001961d0a1901961850110bc31b]⟩,⟨2,0x19075648cef7b66338,0x1011010000211,[.raw 2 0x1d77ff5 32 0x323d0293394b381932643001962c022703260a203c1d1e183c1102ac19013e02]⟩,⟨2,0x34fcb2f2364ddc668,0x1011010200011,[.raw 2 0x1d77ff5 23 0x323d32393232322c0329022701c8220a1601af11013e02]⟩,⟨2,0x2b4a0ae9c167ce4828,0x1001010110002,[.raw 2 0x1f775ff 10 0x13b020133020b020306]⟩,⟨2,0x31cf581390b133a62a,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x130bb2816b08026cd4,0x1010010000112,[.raw 2 0x1df7fd7 21 0x13902053e05350530052d041d021c041214031411]⟩,⟨2,0xc8c3bc24fa0261492,0x11011000012,[.raw 2 0x3d75ff7 10 0x13202013e0137013106]⟩,⟨2,0x18e59435fb13de05bc,0x1010010000211,[.raw 2 0x1df7ff5 8 0x13902013e020904]⟩,⟨2,0x2f2c6f6af80cc0980,0x110121001110,[.raw 2 0x35ddf57 8 0x12f020304013b02]⟩,⟨2,0x1a409a850d5d24c4ce,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13b02012f020304]⟩,⟨2,0x2c9c837d877d9b1696,0x110110201110,[.raw 2 0x35d7f57 17 0x5340a22041e021d021802100f0d013d02]⟩,⟨2,0xc34e7bb2b6cfbf3ec,0x10110001112,[.raw 2 0x3dd7f57 27 0xf340a33053205300a2c1e240220021d06180a031915013d020b04]⟩,⟨2,0xfea337988527bbc20,0x120010000111,[.raw 2 0x37f7fd5 36 0x1380201c83d03f43c323a193901af3301af3105bc2c0828162602a2200a1d0a14079d19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10189.length) := [(0x20e52be587751f54b0,1,38),(0xa7ee8029a95bd72392,11,48),(0x118968798ad318a5044,11,51),(0x9f5975247e137f7b18,13,48),(0x49a2c64e467e3d9670,15,34),(0x3bec9162e50a2739fc,15,58),(0x1d83a241e7024fbe24,16,26),(0x3a09f2c418b9d6ee0,16,29),(0x72361464572c2fc08,16,32),(0x3403785c91129774c,16,33),(0xb0eb5870eb7e76aa7c,17,17),(0x65438bc1c3455608c,17,19),(0xb4743778d3c50d2a74,17,36),(0x3b6aed8c31ebef6cd4,17,58),(0x1505f26257ac331fd0,17,60),(0x1c12fec3f3bd02f04c,18,60),(0x48e07a04856cb1320,19,29),(0x82fd77133684c26dbe,20,62),(0x26a242e848bc4979f8,21,56),(0x107f98dfad3d4154180,22,36),(0xdbe2756d3b93a9d3da,22,54),(0x2af8f9506416bf7326,23,44),(0xb28fa69eec56a0908,24,25),(0xbe41410f232e828,24,28),(0x24518c09e7d326a3d4,24,30),(0x193c46b854229a2c8c,24,35),(0x12df7187f65ee2b0568,24,48),(0xb4af8b2d7d47020742,24,50),(0x91c7ba349843c1e7dc,24,61),(0x1304860c490885f1c,25,29),(0x644e1f36f762e15c14,25,32),(0xf0dae7936176f1080,25,34),(0x163b1c1ebcd63622b8c,25,35),(0x94ff849224832ac0c6,25,44),(0xf6bc0c38203a8fbc8e,26,44),(0x101e1dab3c2b5ab148c,26,56),(0x59d10d1d5a9d526668,26,60),(0x24d4e4af2f10467cf4,29,29),(0x1825b66c8ec4f17e914,29,36),(0x11feda1a8c8dd588fc8,29,52),(0x6c1ff3b4f4f2b5435e,29,53),(0x191494760951b4af37e,29,54),(0x49526f77fe8a4db9a6,29,58),(0x1a6090a58d236e05a8,29,62),(0x1b4fbdde9593a23bd8,30,34),(0x623db467a12b656c8c,30,35),(0xfbf375d87f1f8dcc8c,30,44),(0x1c557b31bbc5ec636a,30,56),(0xe7b6edb57b79c65714,31,44),(0xa4bcc49d82febbfad0,32,32),(0x11f00eb5dfe78c63dc,32,36),(0x6d59ff8bab6c1bc0fa,32,52),(0x1a7f3dbf2d4f3111d2,32,58),(0x952394e8f6b6db7142,33,55),(0x842d36a8570c38f7f4,33,56),(0x96fb0ebdffc0c6bafa,33,57),(0x9bbca254d63a7f82f2,33,60),(0x210672d7ec5616189a,34,41),(0x4aa8a408fabd238478,36,38),(0x7073fd6ae6177fb42c,36,49),(0x21863dc41d71526dd82,36,51),(0x1898de0e248e723eeaa,36,57),(0x18da25fc7ec073e72ee,36,61),(0x253753e79402dce458,38,44),(0x432bde3f5c6ffd061,38,52),(0xfb588e02534300e3e,38,56),(0x7b20865bd343c5154,39,53),(0xcdaa8eb201acdd5f6,39,54),(0x2cef1ea4aa714ae169,39,56),(0x191cf4d25c1e8109b9,39,60),(0x153bf4a4bfa43d00,39,62),(0xf9b18409857004f92,40,44),(0x3566c4d7ff79ecfec,41,56),(0xaa94d6aa10a19d56a,42,56),(0x4ea49d97b6722b5407,50,50),(0x2cac78fa78d3e272e68,50,53),(0xb050cfcc5244fe2c73,51,54),(0x26824f6fb097345dc71,54,61)]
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
theorem conclusion : AffineWireTree.Solves t10189 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10189

namespace W113Vega13.C00.N10192
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10192.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4741764e89c974fba54cc,0x1012010000011,[.raw 2 0x1df7ff5 23 0x13b022339053805321e3001260c210220021810114613]⟩,⟨2,0x31d6ca67045162c1f1528,0x1021010000011,[.raw 2 0x1f77ff5 22 0x13b02012a012901280127012614214620141a01af11]⟩,⟨2,0x5beb6aa1d203fec2c4dac,0x210010000111,[.raw 2 0x3df7fd5 8 0x138020139020c04]⟩,⟨2,0x507659c38a73e94a5e478,0x1001021010011,[.raw 2 0x1f7ddf5 23 0x13602053b05390a380a3505310a2c0620021802100f13]⟩,⟨2,0x323a9bdbc62d30dc8f4b4,0x1011020000011,[.raw 2 0x1d7fff5 31 0x13b0214391e3623350f34052d0a2404210a20021e041a0418060f1403371b]⟩,⟨2,0x2aa8dc77df86a539c2634,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0x3a880e2c7c042d661fed0,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x586931f93a0beb98c970,0x110020001111,[.raw 2 0x35fff55 23 0x134020f3b0539053605350a2404200219021802110a13]⟩,⟨2,0x9eeb1dc680707142d94,0x1020010001111,[.raw 2 0x1ff7f55 25 0x13a022d3b0f390f3514221220081d041902180611020d2315]⟩,⟨2,0xb65158d470a16e0e7800,0x110120101100,[.raw 2 0x35df75f 23 0x53b05390a380a3505310a2c0620021802100f13013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10192.length) := [(0x42b8ac467880776ae2180,1,14),(0x62213c0cfb6c7932bbf28,1,17),(0x9b4d7dc12abd3da70d8c8,1,18),(0xf66f2187070716ca23c0,1,38),(0xf87bfc684461fc3e7c14,1,39),(0x1ff161bc6a9a7d2b7e0a4,1,42),(0x2cf867a6b2e284b3e783c,13,49),(0xef093d388f83a7f0848a4,14,54),(0x15c8927a1e965747e476c,16,48),(0x6d331a965e27396908aec,16,52),(0x555a04a8b9db94d8bca70,16,58),(0x1f3c4b0bbf34301c61e08,17,17),(0x7b00305466ef13bccae10,17,19),(0x27e6ab85f6e30289cffa8,17,24),(0x2ebb121fd060d048ed34,17,39),(0x1a942800e8aea9d13d9fc,17,54),(0x45a001bb174a8a3302e10,21,36),(0x887c5b4ff37a87e405c28,21,57),(0x569e6cae82943e8766520,21,59),(0x8c307652acd1ff96562d0,22,36),(0x1221ccd23909674b50060,24,24),(0x82d86706eb3336141180,24,32),(0x22526ebca6b9ca3aa5e8,24,39),(0x5c0af5e7d70cea5b18f4,24,42),(0x35a72cacdeb0fec7447e4,24,51),(0x2c4794167a2cb62c10f84,24,55),(0x51b5a112b2e29812feba0,25,25),(0x48448347e3b40547f7e90,25,26),(0x1a762449d11319f4fa938,25,28),(0x1b7ef2e135c9aa34d1870,25,29),(0x54094c704fe4c64e245a0,25,32),(0x1cb28fd27958a1605d958,25,33),(0x657a88ec515bbdb332c6c,25,44),(0x2be6d3e417b88460d9664,25,49),(0x49c68f4dcde740026bc94,25,50),(0x20dc33820e862805ef488,26,35),(0x40f46652cda03a216529a,26,44),(0x7e2d2554189902bdd3f68,26,52),(0xa74f7d6f49954f69e418,26,59),(0xa209c8a6fa80e804e7fd0,28,36),(0x1d87737009ae8d274820c,28,52),(0x435b724d88c95cfdf2584,28,56),(0x31e9a65046e00d6f57cc8,29,33),(0xca9d1ec237480898f528,29,51),(0x1807e7c0d032d0341fc50,29,54),(0x3db75701f2378da3c08e8,29,56),(0x3f978217e7db57d847b58,30,35),(0x238ea85e5653f40ad373c,30,52),(0x41a00b8dac6a863193bcc,30,58),(0x12d63d26d93a87552ce10,32,32),(0x6e644f06b29562dcb108,32,33),(0x3e7da167fba8a44d6065c,32,45),(0x7150949d1f9cf143ebcc8,32,50),(0xf44d1a04d6ae78b25788,33,33),(0x1fab2029d6bed05124e20,33,54),(0xcbc9249da51b67b7aeec,35,40),(0x3f3f0f555656744b5ccc,35,41),(0x269db81a7b075b4ff654,36,38),(0x193b73d82331755870dec,36,40),(0x23cd42e399d0ba6efde58,36,42),(0x7e0c3259b7e1864f007a,38,48),(0x907424468639e8829b06,38,51),(0x1a9977f5f50f1bc3fb00e,38,56),(0xa47788545d5f347eb6a4,39,48),(0x2ba8d3b7af8b3bf4fe90,39,53),(0x60a1b9b283dd9953ca00,39,57),(0x9079a04f6b1735a74449,40,44),(0x181e0b820507cc5c947b6,40,57),(0x9c44587b8cabe189a0ca,40,59),(0x6d7a9d0dee16570fdd60,41,49),(0x54b66dc53d55aad5073e,41,51),(0x593d59eede60c066886e,41,56),(0xdce6498b9d4fdbe432d2,41,58),(0x2af94788fc8d3cb514bca,42,56),(0x1c673fc3a7743e22e259c,42,57),(0x21650f04ead6c525f26fc,42,59),(0xbabe6d0adf5c1a6ae1067,44,45),(0x4df2a6b1657a094129500,44,52),(0x18ad09d916b0cd571d1c14,47,51),(0x33631850663985a3c91f4,50,50),(0x9909ba2ba8d045ceb6132,51,54),(0x2cbcf49194ca20b66b346,52,52)]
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
theorem conclusion : AffineWireTree.Solves t10192 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10192

namespace W113Vega13.C00.N10193
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10193.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0xfdb72f97e63effd8,0x11012000011,[.raw 2 0x3d77ff5 8 0x13202013b020c04]⟩,⟨2,0x545c9c8b90adb564,0x1011012000011,[.raw 2 0x1d77ff5 6 0x12b02013b02]⟩,⟨2,0x4fed1755f82e6a78,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x333efb9930cc278c,0x110010000211,[.raw 2 0x35f7ff5 17 0x138020533052c02200219021804110a0d]⟩,⟨2,0x53369c33f0679478,0x110020000111,[.raw 2 0x35fffd5 25 0x138020a39053605350a2c052b0a240420021904180a0c0f15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10193.length) := [(0x3492bd1fe0282af24,1,17),(0x1278176ff00866a58,1,26),(0x188c077138d88d648,1,32),(0x218b35d3aa0d3e04,1,38),(0xfc3df73f4a396212,1,55),(0x4b816c86fb84542,1,58),(0x9c478b3003bfb1f3c,10,36),(0x4496907583095830,13,51),(0x4d58e4a1f01ca30,13,56),(0x1ef053682dca4318,14,56),(0x8bd2a0849dcfc900,15,25),(0xe6a68baba13dc9ec,15,34),(0x1657c4c58b0ee908e,15,44),(0x50599dd37a2f7110,15,51),(0xa4f6cce3e48f8050,16,34),(0x13673c6e6739c5ee8,16,51),(0x2633c5a25e5d6d08,17,17),(0x30b7e979599d46f0,17,19),(0xe51528ea0456da0,18,29),(0x48ee7f90386220f8,19,19),(0x8a3493a1324fce7a,20,54),(0x5df0e25192d3b084,20,56),(0xc51a46c6abdae5c4,22,36),(0x14ed8fb2e45826256,22,54),(0x208cd352ad6c1390,24,24),(0x22ba6049d0497506c,24,36),(0x4470e88f14e9564,24,39),(0x160a69955cb4370c,24,44),(0xc060f653218f2942,24,48),(0x121e7ace6e590d138,24,50),(0xe6e07231bd456f0e,24,57),(0x2c88e4a1bba268c8,25,25),(0x207216b669f28517c,25,34),(0x88318efa932a4e,25,40),(0x254b8ae78a0120670,25,44),(0x2bdc3a7d7195a02,25,45),(0x19cb51f8700a90f2a,25,50),(0x17e7a96389ff13de,25,57),(0xe7dfce1d69ae3158,27,56),(0x2833141ac331b434c,29,36),(0x11834030559a77df4,29,52),(0xfa2a4417211dc30,29,53),(0x1831992fee83abf98,29,54),(0x5a148e8ecd3dbeaa,29,57),(0x150bd28523e31e558,29,59),(0xf9107d80290173b4,30,34),(0x12653718306b672d4,30,44),(0x2d629d1da22980c8,31,44),(0x72369793e3d91184,32,32),(0x193babfbdb1986c54,32,35),(0x2da0839a92e7664fc,32,36),(0xab315f7fa656d80,32,58),(0x12e7641e3ce925bf0,33,35),(0x1831be8913a834d8,33,58),(0x18aba1df41b1a66c,34,40),(0x8b824b07ca3242a6,34,45),(0x3cc0f384b8fb4241c,34,52),(0x40cd504a4e3d73c6,34,57),(0x3a4cab7180e46eb78,35,59),(0xa28e2781331bbb8,36,41),(0x3b1267e5c9dd7be34,36,44),(0x53dc069129211b0a,36,49),(0x6209c5e26e42a01d0,36,50),(0x1838349e53e3f596a,36,51),(0x70a9c77f2a4e355,39,48),(0x26058bf6c591f30,39,54),(0x12837e28418a8d9a,40,44),(0x482c17494d970d9,41,44),(0x1f129f7941102b6b,41,56),(0x15a756bc7ac402,42,54),(0x14fd3f0c383ad218e,43,57),(0x3b38c3289cfa50e05,44,52),(0x5446c015390f2789,44,53),(0x15fad8abcffa25f9e,44,57),(0x8f0b05727c92da59,48,56),(0x1ffdd387a35c754db,48,57),(0x25290427155ec0999,50,50),(0x15c3f24d08bdc0da8,50,53),(0x2643fb2a255016c1,50,54),(0x11b750ac13ad882d5,50,56),(0xd0492ad55ae02efe,50,57),(0x2a49337e66c8cf955,51,54),(0xf2bfce22ceb7dd3e,51,57),(0x46f543ca4ca6a4c8,51,59),(0xdf5f3478fe685b65,56,56),(0x3061b704ca492aec,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t10193 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10193

namespace W113Vega13.C00.N10197
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10197
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10197.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x828cbbebbf21b6dc18da0,0x210010000111,[.raw 2 0x3df7fd5 8 0x138020139020c04]⟩,⟨2,0x1e15329c74c8d9c89f628,0x110020001111,[.raw 2 0x35fff55 25 0x13402323d193b4b3a19330127042601962428191418019613]⟩,⟨2,0x472c143c07a1be62544f6,0x1021010000011,[.raw 2 0x1f77ff5 22 0x13d02012a012901280127012614214620141a01af11]⟩,⟨2,0x3405455f491bc818eb1b8,0x1021010001011,[.raw 2 0x1f77f75 27 0x12c021e3d6e3a018737373301296c200a1d161920180a1501d715]⟩,⟨2,0x7dc3e6e8caa98e3af0084,0x1011020000011,[.raw 2 0x1d7fff5 31 0x13d02143c0a3b05390f350a2406210a20021e041a041906180210060f281b]⟩,⟨2,0x10ed004419eca11f13f3b8,0x1012010000011,[.raw 2 0x1df7ff5 28 0x13d02053c3c39053405323c30022616210620021d04181e11018717]⟩,⟨2,0x8559eb111957eb5721a9a,0x1001010111002,[.raw 2 0x1f7757f 23 0x12d02053c053805370f330220021d0212021102101413]⟩,⟨2,0x8d6698ef9161f4ff508b6,0x1001021010011,[.raw 2 0x1f7ddf5 21 0x13602053a0a380a3505310f2c0620021802100f11]⟩,⟨2,0x14141fc4fe75b9a39d8b8,0x120010001111,[.raw 2 0x37f7f55 23 0x13402283d0a3a0533052c14240e200619021808111413]⟩,⟨2,0x1ec43a99798fce72b59d6,0x110101000112,[.raw 2 0x35ddfd7 23 0x53c053805370f330220021d0212021102101413012d02]⟩,⟨2,0x53ec04062a74d465b1b34,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x1e922a0065eca098aeefa,0x110120101100,[.raw 2 0x35df75f 21 0x53a0a380a3505310f2c0620021802100f11013602]⟩,⟨2,0x2f17f2b281504ef817192,0x10120111100,[.raw 2 0x3ddf55f 25 0xa3805320a2c0f2405220920011d031907180f13013c020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10197.length) := [(0xad7379239e4322fbfb8fc,1,42),(0x3fcee1e8810af96d22a6c,13,26),(0xc70b65205b23ede01ebd6,14,60),(0xc82fe5f6bff41a4d8fac,15,33),(0x49a7dda7078a1cf0564a4,16,17),(0x644f00b092405561bc6b8,16,26),(0x9240dcc2fe49af54bc05c,16,44),(0x15b7f907057059aeac7970,16,52),(0x5ead7b187ed90cd148820,17,17),(0x147befaa1f455f29d73284,17,19),(0x67f71973ce918e702998c,17,24),(0x5af71967f23ac26d8962c,17,54),(0x1ac8950248f873221d45c4,17,60),(0x2eab9653c72d19148dbe0,21,60),(0x8c46c56638bc490aa327c,22,24),(0x7b0ea830c79676844b6fc,22,52),(0x35a949cb9d3d13625e544,22,56),(0x6d16a047f99783c55b130,22,60),(0x5b378f6758f82ef6c71c8,23,32),(0x4abc222a948a58c160ab8,24,24),(0xab526060b1c63ab98aa4,24,28),(0x1ac69442539494374cb2c,24,42),(0xb9e115ad3a6644ee907f4,25,25),(0x38944f6548e89e43fed8c,25,26),(0x6542c2593af7350762e80,25,28),(0x1ef77846e09a303e559092,25,44),(0x7ec7e9eb48bcd0614239e,25,50),(0x5cf675c9d99d2fae6560c,25,57),(0x2e11c5c43f78cf692bcfe,25,59),(0x21ce66f24d6c5a2e477e4,26,26),(0x1097bfe158c029ab757740,28,36),(0xc1992709c0b8cb99e8764,28,56),(0x1da31b5d25501e8ecc014,28,58),(0x1366c5821686764dd623c,28,60),(0x17641d18f2c6944238d9c,29,29),(0xe97a822f1f95056d7b132,29,51),(0x148719f0d25ffb7190eb66,29,56),(0x4e0d2962f3a201eda3b58,29,59),(0x9a7d947af0382629a27d4,30,32),(0x22e2c94475e46bcf25262,30,44),(0xeb9524dc01745e9e2dd8,30,51),(0x4b4885764905f7e65d3e2,31,44),(0x4f882922707a3748200ca,31,51),(0x2ee2cae5eff1888b00e4,32,40),(0x83ff0d809a175a88d49e,32,41),(0xb8e8b48eb556da694400e,32,48),(0x3213c62dd664b3d73c014,32,53),(0x1afd840008a8c7bd47c20,33,33),(0x940738a319228fe0e7f04,33,36),(0x6c005678f9f3c2828422,33,41),(0x1ba9919162d50b886929c8,33,54),(0x3bbda392b114e9ae1def6,34,40),(0xc1487e47379bb4eb8938,35,39),(0x2230821fa4b95526683a8,35,41),(0x31d10ed1f8fbeedb223ec,36,38),(0xf18c39607b7558aa114c,36,39),(0x1c77002305bded67d4caa,36,40),(0x80627d6725c310cdfc2cc,36,42),(0x2bb1a080a6fd5053cacfb,38,51),(0xe4bcbeb1304d5ef028f8,38,56),(0x1ea5591d24f23759c5b52,38,60),(0xf2fc8bbfbaca24f6412e,38,61),(0xf470fe8917fe5bf821f4,39,60),(0x3af13caceeff3a073841a,40,44),(0x2bae129fd89a4dbc0ab0,40,52),(0x7956152120df5c1932e3,40,56),(0x1686e0431f90dd8972f6f,40,58),(0x4c4b031d79ebf0e894e2,41,44),(0xe3f700edee9e871499c3,41,49),(0x25ee2396ef71e8faeb673,41,51),(0x139a8e7bc6c9d836dced1,41,56),(0x20b1619fe0b025a6b777,41,59),(0x5288002388de7901228a,41,61),(0x2e676f61309b197f97174,42,56),(0x31dbce966775307506942,42,60),(0x36f571dd73687f230a4d9,42,61),(0x5b656c0f3b696718e7f3f,47,51),(0x3f109590ec11ae9fb4a39,50,50)]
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
theorem conclusion : AffineWireTree.Solves t10197 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10197

namespace W113Vega13.C00.N10198
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10198
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10198.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x22db962c1ea699b533f7a,0x11012000011,[.raw 2 0x3d77ff5 8 0x13202013d020c04]⟩,⟨2,0x250fc342f87a40d528ffa,0x1011012000011,[.raw 2 0x1d77ff5 6 0x12b02013d02]⟩,⟨2,0x12b0a2ff0ffa8da53a4ec,0x1011010200011,[.raw 2 0x1d77ff5 8 0x12b022204013d02]⟩,⟨2,0x177786026361e36e55626,0x1001021010011,[.raw 2 0x1f7ddf5 21 0x13602053a0a380a3505310f2c0620021802100f11]⟩,⟨2,0xfe87acb0e136691aa684,0x110120101100,[.raw 2 0x35df75f 21 0x53a0a380a3505310f2c0620021802100f11013602]⟩,⟨2,0x156648ee89acabaea91f8,0x120010000111,[.raw 2 0x37f7fd5 19 0x138020a3a05330f2c062002190218140c0a0f]⟩,⟨2,0x7707c560f9236bff06ea,0x110010000211,[.raw 2 0x35f7ff5 17 0x138020533052c02200219021804110a0d]⟩,⟨2,0x1027a0c369cfb0c4cc7a0,0x110101000112,[.raw 2 0x35ddfd7 23 0x53c053805370f330220021d0212021102101413012d02]⟩,⟨2,0x1b25e24e60b3fb5ab94de,0x1001010111002,[.raw 2 0x1f7757f 23 0x12d02053c053805370f330220021d0212021102101413]⟩,⟨2,0x2a997c6a6ad4a295614,0x101021010001,[.raw 2 0x377ddfd 21 0x13b013a0138060533052c02200219021804100a0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10198.length) := [(0x13dd30db1f638c44154a0,1,14),(0x122bfecd7c9ecc4f5266c4,1,17),(0x20166164f992821660e98,1,21),(0x53dfe517c4940472d0d4,1,42),(0x156a5e86ff43c541f678,12,39),(0x24b41de09e48300da2c6,13,51),(0x7480fab295309b9dd448,14,24),(0x9d826d893eacb24e16c44,15,44),(0x1ef7cc04dfcd5342e05cc,15,51),(0x6385113af43580d6bf0f8,16,34),(0x438ff238eafa03f396372,16,44),(0x2d6dd666a67e118d5c4fe,16,51),(0xf55d2c217440e157fc9c,16,55),(0x2430c3a24cfddab90b330,17,17),(0x37330220b9413a306ecc,17,19),(0x179bc1a951f74f2e4abac,17,55),(0x75925993efa2ca0cf466,18,58),(0x87c57f88193405befd14,19,29),(0x2a6bcb110ec0d7ef49ae4,19,49),(0x3ca0ea2faafe9ceec2d2c,19,55),(0x4a7f99df3980c6450b00,20,24),(0x7a51c4a01b6272b5903e,20,56),(0x3fa25d05906fce7133e8,21,24),(0x50b3224e10590f6f584d8,21,36),(0x4f2ec62e540bf7911a2d8,21,54),(0xbd42e42c6666db69843a,21,60),(0x99430105d3d4f169fd48,22,24),(0x25faa097a259bc2c3d634,22,54),(0xfef518c26ae540a6c24,22,56),(0x12d34c21740eec34862bc,22,60),(0x54716c2a6e614128ab3f2,23,58),(0x357b681ef901eecb43e8,24,24),(0x5d521664b3a94c248e38,24,25),(0x22e69a85b8679ccbcc5a,24,39),(0x451fc9795e8b69957ec,24,41),(0x1f0eda835e2fe66b8af2,24,42),(0x1a40337788630c6bc80ec,24,48),(0x230fe0605046d0da34534,25,25),(0x3419d0541c7ca20466f4c,25,32),(0x1128b8db3e32ad5732928e,25,44),(0x9fa73a218b561e7f2b30,25,50),(0x166213dba7a8a75591b22,25,59),(0x16298bd4baade21ab0b8,26,29),(0x8bff669c72510cf25d10,26,34),(0x301dc37e38f8a7d153d4c,26,35),(0x8b06df76aa7da1c62a94,26,44),(0x20c44260ad1354b48cd88,27,56),(0xa5fa3fe46b08a0ae4718,28,36),(0x538e8cab1ac259e563c,29,33),(0x5f253791d401b39208d4,29,36),(0x6a06608fd70ce0faa23ee,29,54),(0x10272378b467b8d2b837e,29,55),(0x1ad3febf767236b2e9b50,29,56),(0x559eaec3edfd55a08fe74,29,61),(0x59c91c5863b9bb06810d0,30,34),(0x43ab510d993bce8fdb38c,30,35),(0x268c6f1dfd08fb76c1504,31,34),(0xe9e8f7ebb6aad88ef39ec,31,44),(0x47eb5e8ec63c96056ee6a,31,51),(0x288861a079a691c0f6430,31,58),(0x1fa577c0044e187b47db4,32,32),(0x12da0497bcec32d3374,32,36),(0x94c3731931ff2c88bc0,33,51),(0xa83dba012c2afdd01e98,34,40),(0x191b3fe9c9ae67819b28a,36,38),(0x59463c2c3cf213ff998a,38,56),(0x3a6e1f30e0611d4454e7,38,60),(0x461fe839c437d52875f9,39,58),(0x67afcb14570f3207c567,39,60),(0x7284709d2908c0c3dd5d,40,44),(0x21ac1a70a6ed8f07685,41,44),(0xf0e5024dda8080a2fab,41,49),(0x6787e60e91a2bf2a83d4,41,51),(0x5f5eb0be189abbb211cd,41,56),(0x222aecd9e16d5401f1ba,42,44),(0x6237c0091d34f9ef2bf4,42,56),(0x3ef72ea8ee6b349b1388,42,58),(0x3078e5483ed5b3e5472,42,60),(0x9de9875f8f71f9e3dff78,47,51),(0x2e379477c5172bfbf8b81,53,58),(0x1671bf1dc5c5f96e1351c,55,55)]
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
theorem conclusion : AffineWireTree.Solves t10198 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10198

namespace W113Vega13.C00.N10199
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10199
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10199.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xebdc20cadaaca3c38d8,0x21011000011,[.raw 2 0x3f75ff5 10 0x13202013c0139013706]⟩,⟨2,0x9327bd8afdbb53acdec,0x210010000111,[.raw 2 0x3df7fd5 8 0x138020139020c04]⟩,⟨2,0x2e8722543d1c670ebb4,0x120010000111,[.raw 2 0x37f7fd5 10 0x13802013c0139012b06]⟩,⟨2,0x2d5067a49ddafaa085e,0x110010000112,[.raw 2 0x35f7fd7 33 0x13802143c413b4b33018231032708211220081c22190c1704162212081101ff1b]⟩,⟨2,0x1fd432151ef817b5268,0x1001011020011,[.raw 2 0x1f75ff5 10 0x13602013c0139013806]⟩,⟨2,0x8dccb1b752d8a0ff066,0x1001021010011,[.raw 2 0x1f7ddf5 21 0x13602053a0a380a3505310f2c0620021802100f11]⟩,⟨2,0x425206bdb314474ac14,0x1012010001011,[.raw 2 0x1df7f75 25 0x12c020f3a0a38053305300420021d021904180611020e1915]⟩,⟨2,0x45ded4da1707b9841f0,0x1021010001011,[.raw 2 0x1f77f75 29 0x12c024b3c01963a4b387d374b33022a03267820141d3219141802c517]⟩,⟨2,0x77ba5bb3003625caf72,0x110010001112,[.raw 2 0x35f7f57 36 0x134024b3c733b01f53a55372d3501a53301cd31322b012a5a231e19021801aa0c02c01b]⟩,⟨2,0x4eddbb26357fb7eeabe,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0201390137013306]⟩,⟨2,0x2b1a7b54074be8c470,0x1012010001111,[.raw 2 0x1df7f55 21 0x53805330f2c0220021a02180211020e0f11013a02]⟩,⟨2,0x18b84ea8811f403ef56,0x110101000112,[.raw 2 0x35ddfd7 10 0x1390137013306012d02]⟩,⟨2,0x6c7392b45603179f67c,0x110100121100,[.raw 2 0x35df75f 10 0x13c0139013806013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10199.length) := [(0x46d75e5dfddefd268fcc,1,14),(0x241e0b898d5a90ef98,1,21),(0x111407d797c31828ab8c,1,33),(0x29d10d4fcf05b1892ea,1,38),(0x2b8f19c9d61f132b7ce,1,39),(0x5d82610d6cf34648da0,1,42),(0x6dbd9770a9b1863e3e0,15,34),(0x4c1965ab8ff5b0aa260,15,51),(0xc4966b79ac2162e55e0,15,60),(0x591bb45c22a57b1bbd8,16,26),(0x290d8ec3292115d0e48,16,36),(0xd9cb80f12e9b5fd9706,16,49),(0x14ac3a4a4e8cd82852fa,16,56),(0x492fb114752363d1ff0,17,17),(0x2d17ac4c550a918a040,17,29),(0x368b0d00a9e6b57bdc,17,39),(0x681a4602141f6e1fc90,17,55),(0x22e710594c9f9382f94,17,58),(0xb4009c4415518486558,18,58),(0x238b09fa1ad6a8afb94,19,36),(0x6caa2e20348f55e837c,19,54),(0x6ad328365c4f929f300,20,56),(0x7ad226fe9ca36ad0134,21,58),(0xbaa03cc5003c93f5dc,22,36),(0xbdbdd6e39b4870c2530,22,44),(0xfb2a2fc6b0622e926d2,23,44),(0x2e8dddfd60d2c9b16f4,23,58),(0x4e286d0ec7bacd4f2d0,24,24),(0xa01401ff208c213f4e,24,39),(0xbfed71a8a8f9079c54c,24,48),(0x8043bc0e3c6f5bd5f30,24,50),(0x7e0bc7300733db6ea40,24,53),(0xf524a8ed0c8d0bbea82,24,56),(0x6c58fbf98930146d880,25,25),(0x46520e93a61fd40d758,25,26),(0xe48bb489f7c4c254f32,25,49),(0x3e50694cfd75fb2f8c4,25,57),(0xd82e3e38f738c186c08,25,60),(0x158585416ff1fe737d2,26,44),(0x5f05d484d6a5f800964,26,54),(0x1e28c573dc2a0c864f60,27,56),(0x108dd8acb5e74212400,28,58),(0x287cf667890dd38504c,29,33),(0xc47b9c5b44d51cda57a,29,51),(0x1fad7971661cb6268f2c,29,54),(0xa8d527e28bfa31b72e2,29,58),(0xd2cb0f3d75e6f878e5c,29,59),(0x9f2a4c960c11ce6052,30,60),(0x11f30150a894eeb0eb22,31,44),(0xbad1f96c8862378d29c,31,60),(0x5f1272297654d066924,32,32),(0x2a0a32cff5caa6d95d8,32,60),(0xdbb72b8420338d66890,33,35),(0x54da859ece6936c33cc,33,55),(0x1a943b77ef685b36f64,33,60),(0x11a83b2b4830f725de2,36,41),(0x1bc5666d2283e4bb05a,36,42),(0x1f62366b4ad03727480c,36,49),(0x467973fc87b0e4b54ab2,36,60),(0x3453d4fb3f86df33da9,38,44),(0x161b9dd5a7ca1b8eb6f,38,51),(0xc0ea2d5ed1b73d2978,39,44),(0x12e73f9eb78e7a6ec7c,39,51),(0x2365108edc28f67a70e,40,44),(0x3df1f4febb8e8b945d,40,51),(0x1d13ebba03c0fbdd85d,40,56),(0x331be2afe78ae9e6d15,41,49),(0x1c88ec1c6262f33d560,41,51),(0x11d88a25e0d25480387,42,44),(0x1092ce0b37ee2174f16,42,56),(0x3a766cfa436dbe22cea,42,58),(0x53b06e6c8a61951106b,44,48),(0x19f638e232f2450919b6,47,48),(0x19d266d67220e6cb99d9,47,51),(0x420b78d9969887d121f2,48,50),(0xefaf178466a466e45c3,51,57),(0x2e8ea5de22e1ebe7eab0,52,60),(0x3b9d5de482bf4af11ab,53,60),(0x1417bebdfbfede855d82,55,55)]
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
theorem conclusion : AffineWireTree.Solves t10199 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10199

namespace W113Vega13.C00.N10200
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10200
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10200.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1151831e7ffb07ad878,0x112010000011,[.raw 2 0x35f7ff5 21 0x13a0138012c060533052c02200219021804110a0d]⟩,⟨2,0x5909fea5f9d65cf0bc,0x110020000111,[.raw 2 0x35fffd5 25 0x138020a39053605350a2c052b0a240420021904180a0c0f15]⟩,⟨2,0x9f4356a0f8d55e8ac8,0x110010000211,[.raw 2 0x35f7ff5 17 0x138020533052c02200219021804110a0d]⟩,⟨2,0xefbf6e6a678b47b44c,0x210010000111,[.raw 2 0x3df7fd5 8 0x138020139020c04]⟩,⟨2,0x173a8bc8599213f0d08,0x1001021010011,[.raw 2 0x1f7ddf5 23 0x13602053b05390a380f350531142c06200218020f1413]⟩,⟨2,0x49523683ce5172d218,0x121010000011,[.raw 2 0x3777ff5 21 0x13a0138012c060533052c062002190218140c0a0d]⟩,⟨2,0x3a62d2f7d436d9d3bc,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13702013902]⟩,⟨2,0xa3a29afe8b9b631a08,0x1021010001011,[.raw 2 0x1f77f75 23 0x12c020f3a0f370a33052b0a220c2002190418020d1913]⟩,⟨2,0xd22353e8a67a560a60,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x49d583c130f721fcc8,0x110120101100,[.raw 2 0x35df75f 23 0x53b05390a380f350531142c06200218020f1413013602]⟩,⟨2,0xb430925a6909d721e0,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10200.length) := [(0x1a81b046f2c056fdc4,3,39),(0x722957c58106921658,12,26),(0x50ef1efd74db6d037e0,12,33),(0x2d78fedf6704b8c78,13,26),(0x160dd258e96db1ae93c,13,44),(0x18b336cb2360a509d34,13,49),(0x2b645138045ab9da670,13,54),(0x182917f0399e48ddc20,14,54),(0x170d650700377924054,14,59),(0x1e7d6a4bba9205a5d18,15,44),(0x13aab718a5690e85bc4,15,51),(0x13c6e0753d86440e384,15,56),(0x9e3eaf10d8629c0c20,16,44),(0x4fd2fbae83047f0360,17,17),(0x745cddee5ecc72f0a10,17,54),(0xfb8ce4fdaeb12acea4,17,58),(0x56d6a23763b743159a4,17,59),(0x1622eeb58f41492d2ac,18,44),(0x2df9757942e52ab6aa4,18,58),(0x1046a09ad8c24c2d40,21,44),(0x163adcf86a25fa090dc,21,54),(0xbcd83f4d9c9ffdd03c,21,58),(0x398bd412518ee178268,22,36),(0xd59f33a980d48bdde4,24,24),(0x15196517283c592b47c,24,25),(0xf8748703a386bac40,24,38),(0x1994a14f10d17a8074,24,39),(0x35a0c946b296df866,24,47),(0x18cf33ca59e179d6d18,24,50),(0x328abe2fe4c4dfc5e8e,24,51),(0x8179dc8e9ae1885e4a,24,53),(0x119c507cd64b6452c82,24,59),(0x19837a77b06e939ee1c,25,25),(0x1211132f8c1ed157e54,25,32),(0x1a105d6e7cf37263866,25,44),(0x363bd455226ec82360,25,45),(0xb660d9050a2733ff0,25,49),(0x119e5111045318a2144,25,50),(0x5a973b9ff1329f13e8,26,32),(0x4e1aa91e4bdb629b3c,26,43),(0x2e06c2741785f175874,26,44),(0xcc68c47fbfd08651f0,29,29),(0x104bd96830957b7dd50,29,32),(0x415a18bbb78c7ce8c8,29,51),(0x21d87316a17d18e2f58,29,55),(0x12418694ef31bd9f7fc,29,56),(0x242d98731a8815a6030,30,35),(0x705d58a70a4ef859dc,30,44),(0x223271b14450cdad96,30,51),(0x5465ff9f0240a9b898,31,59),(0x41a1e1e573113b6350,32,45),(0xb6476819c2da136920,32,50),(0x33996aa47646907688,32,57),(0x39d9814e36acb62df10,33,35),(0x4745142ab83bfc9d60,33,43),(0x1ad419561b88aa210,35,40),(0x5a705e572947d219c8,35,41),(0x931e44b73c76ef1554,36,40),(0x1b5f867112e8b15db0,36,42),(0xb31063623e64ecab6a8,36,51),(0x723ce3894f26156f8,38,54),(0x22d91da9c0f5302310,38,56),(0x12b9508f222e6a220e,40,44),(0x1464bf8b857a8642,41,44),(0x2b017a3a27a26a7746,41,49),(0x4de6006005793286d4,41,56),(0xb5cf09ea01ea1b474c,42,44),(0x5059708ca4bd1a5190,42,56),(0x1824c4a9ee4737cec8,42,58),(0x5fe79e311332fd6536,42,59),(0x39a3cb540f93196b3e2,43,52),(0x3f80fb750d81615b9ac,43,57),(0xadf9cf551bdf5c5afc7,47,51),(0x6ba9a25f43c5c5a0f1a,50,50),(0xe79b1d7d015b06ec565,51,54),(0x5357827abcb18df8dfb,51,57),(0x3fef22a49a8b56b059b,51,58),(0x2ca3ca1f322a995a2b2,52,59),(0x22d83fccac5ec1fa928,53,59),(0x30758193b1f148c6984,56,56)]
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
theorem conclusion : AffineWireTree.Solves t10200 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10200

namespace W113Vega13.C00.N10203
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10203
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10203.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x7c77706cac7b40eb2444,0x11021000011,[.raw 2 0x3d7dff5 10 0x13202013a020b020406]⟩,⟨2,0x742177517612781fea6,0x111021000011,[.raw 2 0x357dff5 10 0x132020b04013a020404]⟩,⟨2,0x19f6c7190b0d915b1c516,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x11ded95c55d699213c6,0x1000120101100,[.raw 2 0x1fdf75f 29 0x13a0205380a360a3519340a32052d1e230420021e0e1d08180c0d2d19]⟩,⟨2,0x6e2ac150ef2679ccef80,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0xa2b5e82d6e115230737a,0x1021010001011,[.raw 2 0x1f77f75 23 0x12c020f3905380a3514230620081d02180211020f1413]⟩,⟨2,0xbee10c0a12eda980d8e,0x1010010000112,[.raw 2 0x1df7fd7 21 0x139020a3805350a340530052d0220041d04120f11]⟩,⟨2,0x4e1070575f13544ec0ca,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x6d3b48643d5a25ad3262,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13a0205303c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x553418a7fcc3506ff2c0,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013a02]⟩,⟨2,0x7b016244f8258811d898,0x2010010000111,[.raw 2 0x3df7fd5 8 0x139020138020b04]⟩,⟨2,0x2dc79a8b045267135d80,0x110010002111,[.raw 2 0x35f7fd5 6 0x13402013802]⟩,⟨2,0x357a9a05e651380a6cea,0x1020010000111,[.raw 2 0x1ff7fd5 21 0x13902053805350a2c0a230420041d02180a0b0a11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10203.length) := [(0x2962fab263b697ec29fa4,1,17),(0x3dd6fe73f7031a418d90,1,38),(0x3e9988898deb89c37d2c,1,42),(0x15ce80c03d94d93205d4,3,40),(0x31db053ae05a26f009d0,11,17),(0x564c738f6602dde3cf98,13,17),(0x29e019364fb8d5645c1c,13,52),(0x15974abf8c08ef01523f0,14,54),(0x101ea0c999527adf3302,14,57),(0x197f08c8b4ec7fc0f08c,15,26),(0x18f39c1039cef72b1dac,15,33),(0x9295fd9782fc9882f5e8,15,58),(0xb77f4dfdbdea24548d4,16,33),(0xd38cc4530197cd8651f8,16,51),(0x20d4df03e159110f0253e,16,52),(0x11a6b284e3ba436d3508,17,19),(0x132e8298c532ad2c3204,17,24),(0x8da369443db7b629c520,17,29),(0x11f6425d64481767345c,17,39),(0x757ecf879e2861afbe32,17,47),(0xcba9585f710f827f7fc6,17,48),(0xd076f2bb0d179f1440,18,25),(0x5fb901e4ce8f03eb68c0,18,29),(0x3ecd7508da4a0e244a98,18,54),(0x5a94b801f7f9f1ae290,19,49),(0xdded62000e37e9cd42a6,21,52),(0xa202fe33e28ef9d29c8a,22,54),(0xce459ef4b11975353256,22,57),(0x912757d4bf1281105a62,24,48),(0x3120c9d7d30565a0338c,24,53),(0xb9b0f5f56367b7df8bc,25,26),(0x4822702ab1afcb78f4e4,25,32),(0xfe4f5f13cd1fc99ca76c,25,44),(0x1f20395006ce44089166,25,49),(0xbece5cb9da8373e0258e,25,56),(0x851de00dc073492955e8,26,26),(0x5c503bf975a5a872ab34,26,32),(0x8c1a26d1b442dd0a71d4,26,34),(0x33517cb5029396ee0ec8c,26,35),(0x152a47ed7dfd5b8e1d0e,26,55),(0x20041017e0eee04085d40,29,29),(0x16b8e940b6413efa430e4,29,32),(0x438549b119c08c6df9910,29,48),(0x514f129e3ca173dd1b00,29,51),(0xd3eac5cafe5e1984708,30,32),(0x5bfaf3865c38b599c468,30,35),(0x38838544075331d27f790,31,35),(0x49510421a134aa67977a,31,44),(0x18e9fb5f4cd393ef7746,31,57),(0xbc60d90fba63fb968ea8,32,32),(0x798c87829b2b2c6ce80c,32,33),(0x653fb3e6cf337d5944c0,32,48),(0x1798dd96b81be679f0b06,32,50),(0xa14b4481741fe4e05e36,33,52),(0x6ee5af7d92a59ac29b16,35,38),(0x694ff9d949ec4e79296,35,39),(0xd797d2443b56856c1c,35,40),(0xe4fe0b7795a4944259ae,35,41),(0xb686a60b29d579e493,38,48),(0x2949c15f0f92e0440d13,38,52),(0x7d6c74ff813f583dd1a9,38,58),(0xd9516b8ba919caae306,39,48),(0x410fcc678c03e2d1677,39,50),(0x424a4b4c729f7adb5ba,39,52),(0x1ecfb0b79bbbe07e1a6f,39,54),(0x2b2320d8f4d68a5abc,40,44),(0xee011d85a800ce3544e,40,56),(0x6482cfa0051e622e0b3,40,58),(0x5ef99fcaecf349a78b1,41,48),(0x2067fa5fc6d2eb9398d0,41,51),(0x3b6f69a5f21b99957211,41,52),(0x3800a41a1c31020fdd01,41,58),(0x191b9e1d8097f36832b,42,48),(0x273d0eb8f3f393d0d290c,47,51),(0x95375a5df2c39bedc8a9,48,48),(0x14f8cd2f39c355cb39ee,48,53),(0x1fc3b23b59b79958f567b,50,50),(0x1550478fc9fdf14342764,50,51)]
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
theorem conclusion : AffineWireTree.Solves t10203 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10203

namespace W113Vega13.C00.N10205
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10205
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10205.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1425f6f1623e1fa,0x1021010000011,[.raw 2 0x1f77ff5 22 0x13b02012a012901280127012614214620141a01af11]⟩,⟨2,0xf78fa70f2ed540,0x1012010000011,[.raw 2 0x1df7ff5 21 0x13b02053a053505300220021d0218041114030f11]⟩,⟨2,0x2519037bea9b0a8,0x1020110101100,[.raw 2 0x1fd775f 23 0x53b0a3905380a3505310a2c0620021802100f13013a02]⟩,⟨2,0xa83e3df56d8eac,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0x18021303ac6ed68,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x156d2e9972ec944,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x1cfc01aa840680e,0x121001010011,[.raw 2 0x377ddf5 23 0x13a02053b0a3905380a3505310a2c0620021802100f13]⟩,⟨2,0x14d3a6a07b99bc6,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13702013802]⟩,⟨2,0xac77a84585ffdc,0x110010001112,[.raw 2 0x35f7f57 14 0x13402013a01390138013501310a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10205.length) := [(0x70ac77c8611f48c,1,14),(0x18d29a237387438c,1,17),(0x7064ba43133bd4,1,18),(0x1101897d61d0dd4,1,24),(0x3146c322b0970,1,27),(0x22b01acf1428a0c,1,29),(0x46ed504baabac,1,38),(0xb3d45d381ec62,1,39),(0x2280b89f6ab97fc,3,16),(0x53e593d0d5e9cb4,11,17),(0x419e3162118b7b10,11,57),(0x1dd33648c1e33c4,13,52),(0x51abc1bdcf244e,13,57),(0x2239baa77da60b4,15,52),(0x2df784d434c2be8,16,35),(0x183da922bb251ac,16,53),(0x2cec8e28ab164f6,16,56),(0x133f991ee41c2ca,16,57),(0x1934b558eedf774,17,54),(0x233c99ec7d86f48,18,36),(0x61771b1e7cf33c,18,53),(0x4b4ad90c48e488,19,24),(0x54c13ada89f0e06,19,53),(0x2688af04bb19320,20,52),(0xd04a8748aa1a82,22,52),(0xd7131b67c3f2b6c,24,35),(0x270efdba1da7de0,24,48),(0x43af8049cc8b324,24,51),(0xf2574b10d4d8de,24,54),(0x92b4cd37905208,24,56),(0xbda539d14a65eb0,25,35),(0x23dde876207baea,25,44),(0x162a5c9d4b9e734,25,52),(0x3d0242952badf1a,25,56),(0x281556c4f37f7c8,29,29),(0x86511f9502b44e,29,53),(0xfe17794d992050,29,58),(0x423e4910c322338,30,35),(0x685a87270f7aaa0,30,52),(0x42f021fe128f164,32,35),(0x3e3aa0a04cad484,32,36),(0x2a9a51d6f3bf0fa,32,50),(0x8deaf0097f0932,32,52),(0x5b09a5cf97360a8,32,53),(0x44cf9b3e88b2180,34,48),(0x694a6a8c605fe82,34,51),(0x137e93d2325607f0,35,35),(0x664ed8c68e772e04,35,36),(0x2c06a0aa593f29a2,35,44),(0x29718684acbcb04,35,57),(0x17fed78fe0b1a3c4,36,36),(0x5132eeaba16a98,36,39),(0x1e9b4643c12ae0,36,40),(0x2325847df1df4bca,36,44),(0x14434d52c6870402,36,51),(0xb63105f7ad2b038,36,56),(0x9dc70be6274c51c,36,57),(0x8cf32719b981e0,39,53),(0x2376a825d55d6,39,54),(0x8511c4a4b4b1d5,39,59),(0x2f70898424f3d5,41,52),(0x16aafe04900d94,41,53),(0x6d681f20fe0788c,44,44),(0x5f2d71bce4cc8e5,44,56),(0xf1720d9c1ce3c13,47,51),(0x78c3ae9c2d1b23d,48,58),(0xba802712c6b8abb,48,59),(0x585cadbb836585,49,53),(0x195f994b50c69cd,50,50),(0xbd79492764ece12,50,54),(0x828f358e4ca3b2,51,53),(0x746c2ac742a2921,51,59),(0xb9c840a0fbe12ee,52,58),(0x4ded220735fcb40,53,56),(0xfd85085af9dd01,53,57),(0x605e5a65c3d448a,53,59),(0x376966bb1d61e6,54,54),(0xd4698052e554e1,54,58),(0x23e083c7b380211,55,57),(0x184eb1151319f8d,56,56),(0xe89b7b53ea3ba72,56,59),(0xff88d88107f99e5,57,59),(0x82cc086e53046e6,58,58)]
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
theorem conclusion : AffineWireTree.Solves t10205 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10205

namespace W113Vega13.C00.N10206
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10206
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10206.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x92abd,0x11012000011,[.raw 2 0x3d77ff5 8 0x13202013b020c04]⟩,⟨2,75346,0x1010010001112,[.raw 2 0x1df7f57 12 0x139020304013a0135013106]⟩,⟨2,23239,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,51785,0x1010010000211,[.raw 2 0x1df7ff5 21 0x13902053a053505300220021d0218041114030f11]⟩,⟨2,4706,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,81789,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,94484,0x110010002111,[.raw 2 0x35f7fd5 6 0x13402013802]⟩,⟨2,7365,0x110010001112,[.raw 2 0x35f7f57 14 0x13402013a01390138013501310a]⟩,⟨2,60521,0x1000110101102,[.raw 2 0x1fd775f 12 0x13901350131020308013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10206.length) := [(22567,0,0),(45507,0,1),(45665,0,2),(44926,0,3),(45580,0,4),(45421,0,5),(45393,0,6),(45340,0,7),(45249,0,8),(45300,0,9),(45612,0,10),(45023,0,11),(45385,0,12),(22665,1,1),(45183,1,2),(0x123f63,1,3),(45407,1,4),(45360,1,5),(45368,1,6),(45462,1,7),(45371,1,8),(45408,1,9),(45372,1,10),(45516,1,11),(0xa7306,1,12),(0xece94,1,13),(24014,1,14),(0x2d109c,1,17),(0x2c181,1,18),(0x70d20,1,32),(0x7b77e,1,46),(0x12ef6d,1,57),(91827,1,58),(22375,2,2),(46317,2,3),(45387,2,4),(45368,2,5),(45360,2,6),(45715,2,7),(45480,2,8),(45435,2,9),(45313,2,10),(45749,2,11),(45134,2,12),(21856,3,3),(44852,3,4),(45419,3,5),(45381,3,6),(45246,3,7),(45661,3,8),(45596,3,9),(45188,3,10),(44988,3,11),(45577,3,12),(22212,4,4),(45239,4,5),(45355,4,6),(45652,4,7),(45935,4,8),(45950,4,9),(44658,4,10),(45869,4,11),(45341,4,12),(0x85a61,4,35),(0x122621,4,52),(0x16f3c7,4,57),(22691,5,5),(45379,5,6),(45440,5,7),(45502,5,8),(45452,5,9),(45280,5,10),(45493,5,11),(45369,5,12),(22685,6,6),(45445,6,7),(45407,6,8),(45425,6,9),(45351,6,10),(45400,6,11),(45340,6,12),(22482,7,7),(45170,7,8),(45154,7,9),(45552,7,10),(45208,7,11),(45719,7,12),(22521,8,8),(45044,8,9),(45797,8,10),(45077,8,11),(45493,8,12),(22518,9,9),(45805,9,10),(45097,9,11),(45485,9,12),(22399,10,10),(45856,10,11),(45387,10,12),(0xbf3dc,10,52),(22404,11,11),(45436,11,12),(32743,11,19),(0x4fda8,11,29),(0xd53af,11,48),(20506,11,49),(22544,12,12),(67979,13,52),(0x333e6,15,35),(0x5ddf2,16,48),(0x5c590,16,51),(0x4be11,16,52),(35680,19,59),(0x77617,20,36),(0x2996d,20,52),(88530,24,35),(0xe7d21,24,44),(0x4f93c,24,48),(98216,24,57),(0x21bccc,25,34),(0x2d30f,25,50),(0x9f164,29,34),(0x56905,29,35),(0x1dd2db,29,36),(0x9f98f,29,52),(0x580cc,29,53),(0xa054c,29,54),(0x168871,32,35),(0x2c6e44,32,36),(0x146b88,34,36),(0xd94a1,34,50),(61262,34,51),(0x358d07,34,52),(0x14d4e4,34,54),(0x5f3db,34,57),(0xb0b1f,35,36),(0x4bfff8,35,44),(0xbfc5a,35,47),(0x18393b,35,57),(0x14a733,36,37),(20302,36,38),(30874,36,41),(0x6a1720,36,44),(0x165e5f,36,48),(0x9e406,36,50),(0x3fcadc,36,57),(1969,39,54),(53606,44,47),(0x22983d,44,52),(0xfe449,44,53),(0x106082,44,54),(0xf2f69,48,53),(92547,48,54),(0xc2743,50,50),(0x231231,50,52),(0x2c2035,50,54),(0x3e131,51,54),(0x1a19d,52,52),(0x11d4c5,52,57),(9264,52,58),(0x236c4,53,57),(0x12ed43,54,57),(0x2e21d,57,57),(0x1b612f,57,59),(0xfe1a9,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x28805,![2,0,1,1,0,0,1,-4,-1,-1,-1,2,4]),(390,![20,0,13,10,-4,-1,6,-40,-7,-7,-14,20,39]),(210,![5,2,4,-27,-40,-5,-2,10,23,23,-29,17,-2]),(21,![16,-9,-28,40,-4,-3,-1,12,5,5,-8,21,-9]),(91623,![0,0,3,2,3,0,-2,0,1,1,-4,-1,-1]),(7637,![0,3,3,0,0,-2,1,-1,-1,-1,1,4,-4])]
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
theorem conclusion : AffineWireTree.Solves t10206 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10206

namespace W113Vega13.C00.N10210
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10210.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x24c18,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13702013802]⟩,⟨2,62173,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13702013902]⟩,⟨2,0x496bc,0x1010010201110,[.raw 2 0x1df7f57 23 0x13c0138013706053b0a350a310a23061d021902110f0f]⟩,⟨2,0x3712f,0x110010002111,[.raw 2 0x35f7fd5 6 0x13402013802]⟩,⟨2,0x3fb60,0x1001021010011,[.raw 2 0x1f7ddf5 41 0x1360202de3c06873b03c23564310e28102702ac24058a22018c2001d21d01aa1828140196100bc31b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10210.length) := [(3472,0,0),(5696,0,1),(4843,0,2),(5560,0,3),(5154,0,4),(7058,0,5),(5502,0,6),(6439,0,7),(6402,0,8),(5095,0,9),(5096,0,10),(5667,0,11),(5568,0,12),(3073,1,1),(6178,1,2),(5953,1,3),(5970,1,4),(5665,1,5),(6122,1,6),(5767,1,7),(5877,1,8),(6113,1,9),(6160,1,10),(6099,1,11),(5928,1,12),(0x74475,1,13),(0x5ea817,1,55),(3576,2,2),(6339,2,3),(6943,2,4),(4658,2,5),(6401,2,6),(5530,2,7),(5524,2,8),(6652,2,9),(6833,2,10),(6014,2,11),(6303,2,12),(3064,3,3),(6256,3,4),(5581,3,5),(6056,3,6),(5787,3,7),(5751,3,8),(6289,3,9),(6202,3,10),(6029,3,11),(6130,3,12),(3518,4,4),(4921,4,5),(6136,4,6),(6183,4,7),(5911,4,8),(5763,4,9),(6382,4,10),(5095,4,11),(6202,4,12),(3602,5,5),(5562,5,6),(5936,5,7),(6092,5,8),(5780,5,9),(5248,5,10),(6485,5,11),(5621,5,12),(3037,6,6),(5875,6,7),(5848,6,8),(6085,6,9),(6180,6,10),(5875,6,11),(6056,6,12),(3110,7,7),(6174,7,8),(5428,7,9),(5763,7,10),(5444,7,11),(5781,7,12),(3067,8,8),(5490,8,9),(5740,8,10),(5637,8,11),(5767,8,12),(3477,9,9),(6347,9,10),(6728,9,11),(6297,9,12),(3197,10,10),(5931,10,11),(6222,10,12),(3484,11,11),(6059,11,12),(0x3f6d23,11,51),(3058,12,12),(0x2d46e,12,24),(0xd2a2b,12,44),(0x475ab,13,48),(20459,13,51),(0x12417a,13,52),(51574,16,44),(0x41e02,17,24),(11863,17,44),(0x20ef3,17,55),(0x3d594,17,60),(0x1cbb0,22,24),(57342,22,29),(11120,24,28),(3438,24,32),(37817,24,35),(0x398bd,24,37),(11525,24,39),(646,24,40),(0x65a04,24,44),(15680,24,49),(0x4f959,24,55),(82460,24,59),(63463,26,53),(17122,26,59),(0x52ed5,28,59),(0x5ef2c,29,35),(9783,29,38),(1917,29,39),(119,29,40),(0x1da48,29,43),(20547,29,44),(28342,29,55),(0xa9738,29,56),(0xa0697,29,58),(0x2154d,29,59),(0x1a1ec,29,60),(53037,32,44),(0x4195a,32,54),(0x48955,32,60),(6257,33,55),(0x376183,34,44),(0x9cd11,34,48),(0xaa037,34,59),(0x13de9b,34,60),(0x2a5bf5,35,54),(0xf4c77,35,59),(0x2f4914,36,44),(0x231efc,36,48),(0x6d07d,36,55),(0x826a7,36,58),(24833,39,44),(72063,39,60),(0x171361,44,51),(0x4558c,44,56),(0x1ddf57,44,59),(32609,45,59),(67931,47,49),(0x126082,47,51),(0x4f4a5,47,58),(0x3aedf,48,53),(0x4e837,48,57),(0x51e2d,48,59),(0x8ec90,49,53),(0x1ca4d,49,55),(0x27105,49,59),(0xe6a69,50,52),(0x17fd22,50,54),(0x3675a,51,53),(14018,51,54),(0xfb86c,51,57),(0x12cc55,51,60),(0x25de1,54,54),(0x46ae38,54,56),(0x282dcb,54,58),(0x11d6e3,55,55),(0xd044a,56,59),(0x1759ef,56,60),(0x2947e3,58,60),(0x7ef57,59,60),(0x10a4cf,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(710,![37,-7,-40,-14,-26,34,-11,8,11,-19,-23,2,-13]),(0x41bed,![1,0,0,-1,3,-2,0,2,1,-3,0,-4,-1]),(50,![10,-2,-2,-5,28,-20,2,19,13,-33,0,-40,-6])]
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
theorem conclusion : AffineWireTree.Solves t10210 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10210

namespace W113Vega13.C00.N10213
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10213
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10213.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x6358a74b5dd9264ab550ea,0x110021000011,[.raw 2 0x35fdff5 24 0x13e020104012a01290128012701261421141a461801af11]⟩,⟨2,0xeec94887d1dcf40dc22758,0x110012000011,[.raw 2 0x35f7ff5 34 0x13e020104193b323a029338323601c833012704262820461a1e180a156e11048d19]⟩,⟨2,0x4e7b27c102d511e55b5f06,0x110101010012,[.raw 2 0x35dddf7 14 0x13d022404013b01380130020c08]⟩,⟨2,0x683a5c308acc98db4ea21e,0x1020110101100,[.raw 2 0x1fd775f 25 0xf3e05380f330a2c0a230a2204200a180610140c1915013d02]⟩,⟨2,0xa2118a2a96283fa552af08,0x1001021010011,[.raw 2 0x1f7ddf5 29 0x136021e3e2d3b0a3914350a3132220c20081e0a1d0e180c140e106919]⟩,⟨2,0xbec10e3bf251b38e195c1a,0x121001010011,[.raw 2 0x377ddf5 25 0x13d020f3e05380f330a2c0a230a2204200a180610140c1915]⟩,⟨2,0x9fd45f6307d25a6c99ce0,0x110120101100,[.raw 2 0x35df75f 29 0x1e3e2d3b0a3914350a3132220c20081e0a1d0e180c140e106919013602]⟩,⟨2,0x20fd0fa65d37050df0e9c6,0x1001010110012,[.raw 2 0x1f775f7 29 0x1360222040a3e1e3b05390a381e33052c0221021d0412081104102817]⟩,⟨2,0xee9a586eb650422c35e4ac,0x1001010101102,[.raw 2 0x1f7775f 14 0x13b01380130020c08013d022404]⟩,⟨2,0x43d87db241c59234e703f4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13a02013902]⟩,⟨2,0x9d4313d879b1202eb5503c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13402013802]⟩,⟨2,0x2179af3988ae681d486d0,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013802]⟩,⟨2,0x59337898e0c93d9212ff6,0x110101011002,[.raw 2 0x35ddd7f 14 0x13d013b01380224080130020c04]⟩,⟨2,0xb73261b9d4221d854e728,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0201390137013306]⟩,⟨2,0x16f4beb828d0c0dd4d75d6,0x1010101102,[.raw 2 0x3f7775f 14 0x13b0138013006013d0224020c06]⟩,⟨2,0xbe4af6ff4b8d136c6a6366,0x110101001102,[.raw 2 0x35ddf5f 29 0xa3e1e3b05390a381e33052c0221021d04120811041028170136022204]⟩,⟨2,0x63e2a8ea449d120d9bedc6,0x1011020001011,[.raw 2 0x1d7ff75 8 0x12c020135020404]⟩,⟨2,0x6ead651f3a9ccf0dec66a,0x111001010012,[.raw 2 0x357ddf7 14 0x13d02013b013801300224020c0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10213.length) := [(0x610e852a3a7463b72b3036,1,39),(0x7baf185f9a0b313d6e1ee2,1,42),(0x94fe5cf5ae6d0db4dd9834,13,60),(0x11a6528b4dcbedcadca3450,14,55),(0x936a7f06ce35b99a5aed4,14,61),(0x9dd8d2727b86c8ac254bfc,15,44),(0x114565d16185d0dcda69bb6,15,49),(0x290662c3b41fe94a0d9924,15,55),(0x9f6bac6bb6a41871ce44e4,16,16),(0x72c8bd2a464ce48530db44,16,17),(0x56803cee901d21619eee98,16,18),(0xd7a40489198e5aed9405e,16,39),(0xb0773b08f488d5a4e7440c,16,49),(0x14c0500083d8615572932a6,16,51),(0x241f30a220cc2470756b14,16,55),(0x16576c545812e25e988b17e,16,59),(0x7eaf847d7d48f356d88750,17,17),(0x347c43b3960567caca7364,17,19),(0x4e9fa03b74c90f2c378ef8,17,32),(0xfc94d1e56de66852b99508,17,56),(0x99ef4edd9cc7d4c2fb5e1c,17,61),(0x1bf8458c85d00c92a2ed54,19,19),(0x19796b371f57ecc59a5b4c,19,56),(0x49f44c8d278597448cb86,19,60),(0x6bdba71d156c1d9287fdf0,20,24),(0xfadcf80ea7a12945ad8a18,20,48),(0x42baaa2a114a3bc26fb596,20,62),(0x4b844b8c1899c4a8f8ddc,21,24),(0x65f97c0d0fee41abce6434,22,24),(0xb4fcef0e05a69547422d8,23,34),(0x6cdd42e3dc2e7e2d305bf4,24,25),(0x51874b2d9267eda0808f28,24,32),(0x234fc34e7577902366c2c,24,51),(0x91ebc691934a54b226f244,25,25),(0x13aa7fc2820b3e09c8b06b0,25,58),(0xd4b1d0fce9e39e0b7afae6,25,61),(0x64db71c878983969b30a564,26,35),(0x44fbb75bd3af30656abd34,26,44),(0x1a969578196aff04c2193e4,26,55),(0x14c6750d75024ce2a75cac,26,58),(0x391771a22ab333529f32c,26,61),(0x205579409fa325cc8c9c432,26,62),(0x1167e137ac1b3c8ff99a5a0,27,35),(0x144f747327e1576e2727f8c,29,29),(0xbacc1fad18db8a01e307c8,29,48),(0x2612a0e7a041a7c698e3d1a,29,54),(0x6e4647f469d585406b2600,29,60),(0xeb57481255fabfe837495c,30,44),(0x193dccd29b58492fea5e6da,30,62),(0xae0c8573f6ec2ac41e928,31,32),(0x1305c511e03613c272cc198,31,44),(0x1d1d05c3f49f329b7d1da96,31,51),(0xe7201b3ed30395a4ea7d66,32,53),(0xd06379dd7cab0722218f40,32,59),(0x8125ac96b3b87a1e63378a,32,60),(0x1963dc78bcb3de422d2694a,33,55),(0x7ec2edf4703c39526963a4,33,59),(0x109410c85915531e75c828,33,62),(0x13c5d768c0641b3d0803a8,34,39),(0x5c55f5a4619f4aeedd9ea8,34,42),(0x6e6b9ab5bbd0c1eaa641de,35,39),(0x3b54200b259390bdc9c214,35,40),(0x9c6ffff127b594a926fa,36,40),(0x129a6dec08d21351e80c6c,36,42),(0x430865d167ffe5ee8c7aba,38,51),(0xc93cd364685dc8d54d901,38,54),(0x20e0495da1cf22ca33485d,39,51),(0x1a6f0a0a2d5d8c0567f999,40,44),(0x6a57ddfc74efa6336b7b2,40,51),(0x5c85511e1cd4663bd8dfa,41,54),(0x66d1ebc8ae6a9e39b2475f,41,62),(0xb6282f662ad3ed7a176a3,42,51),(0x264f369cb3e573a571f8e,42,55),(0x1ca1d5ea2d5054434233597,44,53)]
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
theorem conclusion : AffineWireTree.Solves t10213 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10213

namespace W113Vega13.C00.N10214
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10214
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10214.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xcfd61c7,0x1001021010011,[.raw 2 0x1f7ddf5 41 0x1360206b93b01963902ac3503903206280e2703f424089a2201dc206e1d01d218141401e6100bf51b]⟩,⟨2,0x615cb3a,0x110120101100,[.raw 2 0x35df75f 41 0x6b93b01963902ac3503903206280e2703f424089a2201dc206e1d01d218141401e6100bf51b013602]⟩,⟨2,0x9c41680,0x110101010012,[.raw 2 0x35dddf7 14 0x13d022404013b01380130020c08]⟩,⟨2,0xa43b3c,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1370201390133012d06]⟩,⟨2,0x7d12ce0,0x11011000012,[.raw 2 0x3d75ff7 14 0x13202013e013c013b022402230a]⟩,⟨2,0xd648e7,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13a02013902]⟩,⟨2,0x571397f,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13702013902]⟩,⟨2,0x5d2a969,0x110010002111,[.raw 2 0x35f7fd5 6 0x13402013802]⟩,⟨2,0x6176564,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13702013802]⟩,⟨2,0x310b8d4,0x1001010101102,[.raw 2 0x1f7775f 14 0x13b01380130020c08013d022404]⟩,⟨2,0x10bd45d,0x1011020001011,[.raw 2 0x1d7ff75 8 0x12c020135020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10214.length) := [(0x784ea,0,0),(0xf0609,0,1),(0xf05a1,0,2),(0xf0642,0,3),(0xf0993,0,4),(0xf0627,0,5),(0xf0682,0,6),(0xf05cb,0,7),(0xf05bf,0,8),(0xf0383,0,9),(0xf06df,0,10),(0xf0594,0,11),(0xf0959,0,12),(0x78479,1,1),(0xf06b0,1,2),(0xf0471,1,3),(0xf03ec,1,4),(0xf0625,1,5),(0xf04cd,1,6),(0xf07c2,1,7),(0xf0851,1,8),(0xf0732,1,9),(0xf0792,1,10),(0xf0759,1,11),(0xf0712,1,12),(0xe8219c9d,1,35),(0xb3e2e40,1,39),(0x5003703e,1,60),(0x783e1,2,2),(0xf06bf,2,3),(0xf0666,2,4),(0xf05f6,2,5),(0xf06ff,2,6),(0xf07a4,2,7),(0xf0665,2,8),(0xf0713,2,9),(0xf0634,2,10),(0xf05f7,2,11),(0xf06fc,2,12),(0x7845c,3,3),(0xf07e1,3,4),(0xf06e5,3,5),(0xf067e,3,6),(0xf05cf,3,7),(0xf0764,3,8),(0xf05f6,3,9),(0xf05e3,3,10),(0xf0746,3,11),(0xf07d3,3,12),(0x785c9,4,4),(0xf0570,4,5),(0xf0715,4,6),(0xf05bc,4,7),(0xf05f4,4,8),(0xf028a,4,9),(0xf05d8,4,10),(0xf04ed,4,11),(0xf0b1c,4,12),(0x370022ab,4,60),(0x78409,5,5),(0xf0591,5,6),(0xf064e,5,7),(0xf07e4,5,8),(0xf06e0,5,9),(0xf06ea,5,10),(0xf06ef,5,11),(0xf0592,5,12),(0x782d4,6,6),(0xf07df,6,7),(0xf09d0,6,8),(0xf0400,6,9),(0xf0699,6,10),(0xf0434,6,11),(0xf087d,6,12),(0x78403,7,7),(0xf04f3,7,8),(0xf07c7,7,9),(0xf0696,7,10),(0xf0551,7,11),(0xf04f2,7,12),(0x4ad41fec,7,44),(0x780f4,8,8),(0xf0b28,8,9),(0xf0654,8,10),(0xf092f,8,11),(0xf018d,8,12),(0x78463,9,9),(0xf06be,9,10),(0xf081d,9,11),(0xf0583,9,12),(0x78394,10,10),(0xf06c7,10,11),(0xf0600,10,12),(0x78595,11,11),(0xf0845,11,12),(0x78518,12,12),(0x9069d1c,13,51),(0x4153183,13,59),(0x1fb409b,13,62),(0x1feccf3,15,48),(0x122ee8da,16,34),(0x10c1fe,16,39),(0x1a64b14b,16,51),(0x361a629,16,55),(0x36ddb1b7,16,59),(0x1a44cb6c,16,60),(0x12df97f1,16,62),(0x4a93b58,24,24),(0x15d49e42,24,54),(0x1530ea3b,24,55),(0x9ef185,24,60),(0x9efd869,25,44),(0x14c11f7,29,29),(0x39f29f69,29,36),(0x2b45b7c,29,44),(0x9ae33ee,29,52),(0x14ada7a6,29,59),(0x375cf4d,30,44),(0x19ded95,31,44),(0x1710532e,32,48),(0x2f2f8df,33,59),(0x825ad3ff,34,36),(0x10d6aea,34,39),(0xd7222a3a,34,44),(0xb311f060,34,53),(0x1c42608e,34,55),(0x38057edd,34,60),(0x24563952,35,48),(0x2d39422c,35,51),(0xa8722761,35,52),(0xa50b2b4e,35,54),(0x15933db9,35,55),(0x10927fa2,35,60),(0x44c8018d,35,62),(0x19dfd0dd,36,44),(0x13d5eb34,36,51),(0xdb08653,36,58),(0x1103b8da,36,59),(0x4f563b,39,52),(0x1044b09f,44,46),(0x1086de7d,44,48),(0xc577fd,44,50),(0x16bb709d,44,51),(0x3cb53fac,44,52),(0x75610b0,44,55),(0x3aa8397a,47,51),(0x1e78069e,47,55),(0x2b08548,47,62),(0x27f6a88f,48,61),(0x23378911,49,54),(0xf2d3829,51,52),(0x616c3653,51,54),(0x358ea71c,51,57),(0x12ba58fc,52,55),(0x79b2f6,52,59),(0x1898a180,52,60),(0x97129ff,53,62),(0x4b80a546,54,54),(0xf11df07,54,56),(0x2a495f10,54,59),(0x2a87b2f,55,59),(0xc4e26f7,57,60),(0x112fd5f1,57,62),(0x9056c4b,59,61),(0x6128eea6,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xbd344,![26,-15,-1,9,40,-8,9,-7,-18,-32,-4,-13,33]),(0x9caf9,![3,3,-7,11,3,3,-13,-20,4,8,-1,40,18]),(0x97318,![34,3,-40,-15,-6,33,-13,-21,5,-21,21,-6,-26]),(0x10237b,![5,10,0,4,9,4,23,-10,-40,18,-3,9,-20]),(0xf10e0,![6,1,-13,-4,3,-40,29,-11,23,-4,11,9,-12]),(0x1b1c63,![13,40,3,-33,-9,-15,-9,12,-14,-3,12,3,21])]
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
theorem conclusion : AffineWireTree.Solves t10214 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10214

namespace W113Vega13.C00.N10215
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10215
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10215.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xef2f19e0034792de2805960,0x1000210101100,[.raw 2 0x1ff775f 22 0x13d02012a01290128012701261421461d141a01af11]⟩,⟨2,0x6fc365c659f3081a15d80fe,0x11021000011,[.raw 2 0x3d7dff5 12 0x13202013d01390137020408]⟩,⟨2,0x3656a79053a99f4571c04c0,0x1000120101100,[.raw 2 0x1fdf75f 27 0x13d02053b05390a34053205300420021e061d041904180a0d1e17]⟩,⟨2,0x2efd237efa125d820018168,0x1000210101110,[.raw 2 0x1ff7757 27 0x13d020104193c0a3b053a0538143214220820081d0218020f2315]⟩,⟨2,0xc7ee83183d4d0101238bd8,0x1001021010011,[.raw 2 0x1f7ddf5 38 0x136027d3d03a93b643901c83501e1320428012703c2220182205a1d5a181e1401aa1006d21b]⟩,⟨2,0xd49eb6475e2ea52f96e438,0x111021000011,[.raw 2 0x357dff5 12 0x1390137013206013d020404]⟩,⟨2,0x3f18eb15936798794c6c6be,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13a02013902]⟩,⟨2,0x12a80d6f48928a732013fbe,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13702013902]⟩,⟨2,0x159ec171a5f92875612dcce,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13702013802]⟩,⟨2,0x249c387d05df4a36141f104,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0201390137013306]⟩,⟨2,0x33d2ea4d8b57a771b009c5c,0x111021010011,[.raw 2 0x357ddf5 27 0x53b05390a34053205300420021e061d041904180a0d1e17013d02]⟩,⟨2,0x4ead1b4c1e4799cf2f0c7d6,0x110010002111,[.raw 2 0x35f7fd5 6 0x13402013802]⟩,⟨2,0x2de8dc79a61d48c21556704,0x111201010001,[.raw 2 0x357ddfd 27 0x193c0a3b053a0538143214220820081d0218020f2315013d020104]⟩,⟨2,0x56a3ffc4f4a171c6cba113c,0x1001010110012,[.raw 2 0x1f775f7 16 0x136022204013b01390138013701330a]⟩,⟨2,0x15454978d9b7197bff5115c,0x110210000111,[.raw 2 0x35f7fd5 27 0xa3d0a3b0f370f30052f1424021f0c1d02180210020f2317013802]⟩,⟨2,0x399b8827e18e39071e2006,0x110121001100,[.raw 2 0x35ddf5f 12 0x13b0138012f060136022204]⟩,⟨2,0x4dc53efa88b59df29094f7a,0x110101001102,[.raw 2 0x35ddf5f 16 0x13b01390138013701330a0136022204]⟩,⟨2,0xc03da5bba7a53b7389df28,0x110020001101,[.raw 2 0x35fff5d 17 0x13b020538052f021d0419021802100a0d]⟩,⟨2,0x1c61caff36637ae973db99e,0x1011020001011,[.raw 2 0x1d7ff75 8 0x12c020135020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10215.length) := [(0x1868e09a74bbfb854b7bf66,1,39),(0x240519d3bf1852b497f2414,1,42),(0x379522d289b6c4268ed7b6c,13,17),(0xf10d3d06413a948d1218140,13,35),(0x1ba43e80e329ea0583e7eec,15,44),(0xdda1d43c501f595bd6263d2,15,61),(0x1066e4bb07c0706aa353e49c,16,55),(0x294508b8cf35c1eddcae05c,17,17),(0x3e0496d2d76617f1a0e3074,17,24),(0x1e25b74797d567e0a1fa9dc,17,26),(0x19e697badb4e6a6e1018c88,17,32),(0x9c361688e6e5fc7418f496,17,39),(0x4d1110dc98f26c5773b8d90,17,52),(0xb33fd7f9ab46c2eb8937260,18,29),(0x14b7f8b2c169e511082dd0c,19,29),(0x10ba95d8e6e76880febc83c,20,51),(0x1b8fab59b507faac8550e404,20,61),(0xf7a32a968094c34db5bb5f2,21,54),(0x6213d5fb094296296d4b5d8,22,32),(0x14db6d89f5242e35c148d142,22,52),(0x5f2ea475a5a65f0ba0763f0,23,35),(0x34ca9068377c4f728a624c4,24,24),(0x2b41e782b36bec0bedc82c,24,39),(0x630a39e332a09fe917b4f70,25,35),(0x13dd3c9702b2d2eebcf27298,25,44),(0x2dd1f8edef0f6ac5f8dfa76,25,60),(0x163d1aaf3bc53205b433bf6c,26,35),(0xedc6950def67a3405a404ec,26,55),(0x225a30ebfba21bac95008a4,27,35),(0x10ed5285ba9efc213e9c9360,29,29),(0x9932f69d0cbc951adda0398,29,32),(0x23e6b7a728a737a8b353a14,29,33),(0x1536db4d968ba9615da45fa2,29,48),(0x370b58a8e4182771eae68b6,29,51),(0x201a746cb966718dce26ff8,30,51),(0x10cafdcc32373fcb805b262a,31,44),(0xb2b0a963763e61374ef852c,32,33),(0x3a0696d699922d5ecc2e3a,32,39),(0x3e67dc0495217e83e9d6e56,32,44),(0x5e11222914fe2f3ab794608,32,48),(0x7befce40204ba5c7fcfad48,33,34),(0x6ff729206b703eb38702d4,33,44),(0x125e60747ccb038d7640e4d2,33,55),(0xcdb9ff87c3bb2cd9cdc308e,33,59),(0x62e79100d6470af9aadd254,35,38),(0xa1099cff1a6d8c6a173862,35,40),(0xcbfa158fb68433c952e29d8,35,41),(0x26c1b7e2bcc09540b317f0,38,48),(0x291e9ec876021b960764f12,38,51),(0x18a6c26e2ea7d90a176630,38,52),(0x47c91f33229231090ea1d9,38,59),(0x6bc1113bb13abd3b8b1ec9,38,61),(0xacdebb2095a488db91662f,39,47),(0xad0f2fc4e66b41c14bd612,39,51),(0x14cd42c43ce204b70f1b6b8,39,52),(0x14054e5dce27f5fd7eb9686,39,54),(0xf55670af412df71e6d57a,39,61),(0x103de90c2a372eff07974e4,40,56),(0x1770a3fd0c5f8cd1abe2e54,40,59),(0x1736996474bd7d5fc5eddb6,40,61),(0x18c66b45d8e3b86d516f4a,41,44),(0x135a4032306684a60bfd29a,41,51),(0x20dad3a546d5e3fb68003d9,41,59),(0x2e50f910a318901c9417988,41,61),(0x16b9ce7430cd5196bef506,42,52),(0xa1bdc7e60459d7b176ff4ef,44,53),(0x16fe71d2fa82140b4be7a7cf,47,51),(0xb8eb7bf615f4c308f3f02b3,48,48),(0xfb1ce14faca0e510193df4,50,50),(0x1a9c93cf964920578d3f968f,50,51),(0x1107586d1767f76d55503cc,51,51),(0xefff5ef49b9c1a1980f7344,55,55),(0xc030f1d6efd23d156756212,57,57)]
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
theorem conclusion : AffineWireTree.Solves t10215 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10215

namespace W113Vega13.C00.N10219
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10219
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10219.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2569d707ca47dce55b8,0x1001012000011,[.raw 2 0x1f77ff5 22 0x13e02012a012901280127012614214620141a01af11]⟩,⟨2,0x4b5441894ef8f8baa22,0x1001021000011,[.raw 2 0x1f7dff5 29 0x13e020f3d0f3905351e3405320a3001290e20061d02190c18120f4119]⟩,⟨2,0x8ebd54813765039a846,0x1002011000011,[.raw 2 0x1ff5ff5 23 0x13e02053c05390537052c0a220420021d021802110a13]⟩,⟨2,0x32eb7feb01fe3bd9034,0x1101021000011,[.raw 2 0x177dff5 27 0x13e0139013706053d0532052405220320011d01190318020f0a13]⟩,⟨2,0x3114561377f44c9b1f6,0x1001010100012,[.raw 2 0x1f777f7 21 0x13e022204053e053d05370420021d02180212050f]⟩,⟨2,0x17fdb29a0334905b41c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13a02013902]⟩,⟨2,0x157112ae85c753a2c5a,0x1120010000111,[.raw 2 0x17f7fd5 19 0x137020a380a32052c0a220620021d02180f0f]⟩,⟨2,0x4daf098cecb36f9de3e,0x1110010000121,[.raw 2 0x15f7fdd 10 0x13702013d013b013906]⟩,⟨2,0x625eed088c369daabce,0x1021010001011,[.raw 2 0x1f77f75 17 0x12c020a3e05370a220620021d0218050d]⟩,⟨2,0x1ff3197ade6f5dda01e,0x110102111100,[.raw 2 0x35df55f 22 0x12a012901280127012614214620141a01af11013e02]⟩,⟨2,0x790e94d39bf5635ea8,0x10102111100,[.raw 2 0x3ddf55f 19 0x533052c0620021902180a0b013e0139013706]⟩,⟨2,0x1ac0340f8b9d11c71f2,0x10010001211,[.raw 2 0x3df7f75 19 0x13d020a3e05370a220420021d02180211050f]⟩,⟨2,0x5cd46726a0a05097360,0x1001020100011,[.raw 2 0x1f7f7f5 19 0x13e0222040a3e05340420021d0218020f050d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10219.length) := [(0x87e018515cd610a435c,1,26),(0x6fd1e7840dc11b8fd1c,13,17),(0x16b3d36e68a94945eb8,13,24),(0x2480aea4632e52fda58,13,29),(0x207b97ad06bfc415eee,13,49),(0x15b1bcdf18a5289f864,13,52),(0x14770ee33ec752c2bac,14,24),(0x15deee50a641ae8063c,15,16),(0x9af47cb3178b04b36bc,15,24),(0x20868a7f3824303eda4,15,29),(0x1c348c570e3d83ad2fc,15,52),(0x2d84be7e910c245f270,16,33),(0x6414aef864de9d93dcc,16,49),(0xfd6909881ac6111326e,16,55),(0xc0e5c7c73fb4e24dbe,17,39),(0x42c942d444495792efc,17,57),(0x1d6f182c0983cfb9f5a,17,59),(0xb77e52ee4af705a721a,17,62),(0x295c835067e84b64cb8,18,24),(0xffa20b9a732180adfe,18,44),(0x562d5aa38476ec3f5c,19,24),(0x8059362cea8008b6094,20,24),(0x4822113e15e38839cd4,20,55),(0x248c4547b7c6da85e08,21,24),(0x379154d42411f31eb20,21,29),(0x12d6331ad8cc5fbe1e42,21,61),(0x14de4ec745a6a6d893c,22,24),(0x1053b55522679e46ffa,22,52),(0x165ba8d0f020c19b650,22,61),(0x31d3d732c285e617ec4,23,24),(0x3d9d847723ecc270478,24,26),(0x70eca76e923feab9944,24,33),(0x4f649bc16406f3b80a,24,41),(0x596a8f2b6db8d1f2208,25,29),(0x322cb05e420caa3c756,25,48),(0x285a5e05c23512a3daa,25,59),(0x3f140d62f000dd05b7c,26,29),(0x7fdacda2926842abcd6,26,55),(0x1894ba1b0c5791dba70,26,59),(0x7790a5ab112b2a89228,27,55),(0x64638c9c7637e8bbada,27,59),(0x7204d1d7e06270d9e6c,29,31),(0xb694c093b3cd5d0eb04,29,33),(0x15002ea33deed3e243e,29,38),(0x2a6ec401cc97253e62,29,40),(0x88fe5f5bd43d466ab8,29,41),(0x6d50c9d1914653e782,29,42),(0x155ff6fcd72be0e6806,30,60),(0x104720a6cd0fe4c0bea,30,61),(0x343e292730833183f0c,31,34),(0x7c4fcba099cf1e03920,31,44),(0x11a6b0823eaa5b42cb4,31,55),(0xafab6b288690f8c5630,32,32),(0xd51db0e0111eb9f40c,32,39),(0xa6c7b9ba174154ec6c8,32,48),(0xcf036c04317e808061a,32,53),(0xaabd8dff2d1c47f3ae4,32,57),(0x1b365dfec0726c52812,33,44),(0x85795fd8a7d97583a8a,33,52),(0x8e237694bb11fe110fc,34,38),(0x22e475162ae7fbf5be,34,40),(0x58bfa30abdcacf626f6,34,41),(0x130efc37f74c7eab924,34,42),(0x9a9ecebbb08c886d77,38,57),(0x39d05eb33a5fbf097bb,38,61),(0x2ca1bd8c51feb0b923f,38,62),(0x297757d268f7df053b,39,48),(0xa02117f3d49762862e,39,59),(0x13ff969a340523d8b03,39,60),(0xdcadaef691e276286c,39,62),(0x93d901e0e53f05db78,40,44),(0x373da588a0e4edded3,40,57),(0xe98655939f74152bc,40,62),(0x222a5ff3e84d37eedc4,41,61),(0x216b873c7f04de86864,41,62),(0x1194fb14f076ec72a9c,42,57),(0x15958de8df6974a6818,42,62),(0x534167fff52cd0622e8,47,60)]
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
theorem conclusion : AffineWireTree.Solves t10219 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10219

namespace W113Vega13.C00.N10220
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10220
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10220.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x614b6750c744195fe85344,0x21011000011,[.raw 2 0x3f75ff5 8 0x13202013e020c04]⟩,⟨2,0x1e0ad022fd310ddc7ae4e4,0x110120101100,[.raw 2 0x35df75f 10 0x13e0135012c06013602]⟩,⟨2,0x57d240d7c4353a68881c4,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1370201390133012d06]⟩,⟨2,0x1e6260c70a3d40e10c6644,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13a02013902]⟩,⟨2,0x6171f72af915e885d119c,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13702013902]⟩,⟨2,0x59b358024c210060a5b60,0x1120010000111,[.raw 2 0x17f7fd5 10 0x13702013e0138013206]⟩,⟨2,0x25e03cd234dff6329e7d28,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13602013e0135012c06]⟩,⟨2,0xd224cf11cc445631cd0bc,0x1001011020011,[.raw 2 0x1f75ff5 6 0x13602013e02]⟩,⟨2,0x12e0c23decad93fdc337b8,0x1010010002111,[.raw 2 0x1df7fd5 8 0x13d020c04013902]⟩,⟨2,0x1f5132713c8049217bb728,0x1110010000121,[.raw 2 0x15f7fdd 10 0x13702013d013b013906]⟩,⟨2,0x247da664fe29f340123bcc,0x110100121100,[.raw 2 0x35df75f 6 0x13e02013602]⟩,⟨2,0x3974e2c84d38481f4390f4,0x10010001121,[.raw 2 0x3df7f5d 10 0x13d02013b0139013706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10220.length) := [(0x29e2067f06ff79d40667c0,13,17),(0x1b9bb0dc2bcd067d398af8,13,24),(0x2bd89a3ce149998fc9d978,13,29),(0x1b86a167c388a5df30bb88,13,48),(0x326bf5b34023ce155088a2,14,59),(0x8ec78028bf921404c1390,15,36),(0x1331b582d69e6565e6200,15,55),(0x21a9591996eec350fa8648,16,24),(0x7b6d8769dad04e428c70b0,16,36),(0x6f9885e01d06cc1068c68,16,49),(0x8bc13150345a5aaa0db904,16,51),(0xd12ad0b337940936289f0c,16,55),(0xf1f7eb4c5688c207171748,17,47),(0x41390224a459267298572e,17,59),(0x401338c70312b6207dfe8,19,25),(0x690155b813eedff126a38,19,54),(0x9b1f35f7d3480e961d06c,20,61),(0x5c0be86670918a76be57b2,21,59),(0x8d220fc4833962498d6c38,22,61),(0x3d2ada0cec6d3c8d49ae18,23,44),(0x1bc87dd0421e6a1ebad9c8,24,24),(0xe0df361b810828e1006888,24,34),(0x1a3f21167db460f2688e0,24,39),(0x20a0914b4542f94d48324,24,41),(0x193d1472afa34ba02cdf00,24,44),(0x13142108c6b8df9e153558,25,48),(0x468d5f787e5c3b305e05a0,25,49),(0x5b5caf599b6ec6e8428be4,25,54),(0x543067a26bc1c74ae94774,25,59),(0x1487fc88e50fb3dce3ffac,26,54),(0xc219c8edceb733ce0c790,27,29),(0x8d84559a07fb6bb8b3118,29,31),(0x4671867b1bdb6636e83e0,29,40),(0x2223f46acdcf3c8f7c764,29,41),(0x9db98989110690f4be8410,29,50),(0x26c79fa405ced462ede468,29,52),(0x4a1f232fe4f41961f8f5ec,29,53),(0x9f2165dfe587aea8070240,31,34),(0x5f28a9d0435573b304f47c,31,44),(0x65bfc96e08cdaa39f8090,32,32),(0x18e59bf61ca06dcb6d1e48,32,33),(0x511ecbada185d24a144d58,32,36),(0x634d7b043d0fe496d3228,32,61),(0x1d6749736cc588037f4aa0,33,55),(0x7ed8cdde0c57fd40ec052c,33,59),(0x9856a9bc7dc7730deaaeb4,33,61),(0x23a101e813a78d035567f8,33,62),(0x4356ce5f9de6caed978ec,34,40),(0xccbd114b004ccba791e28,34,41),(0x1b5bc9a2c4190a14fd46f28,34,53),(0x55bf6b17aa00fe6f35614,36,40),(0x10488b0b85e35aa917dc8c,36,41),(0xf3042937900ca74c38fe30,36,49),(0xc16fdee4311b6ed4b386,38,59),(0x1e239a8007ad0708c944cc,38,61),(0x72462ae16567375c944,39,39),(0x5f57becdad5e350eec882,39,48),(0x1ece8c06f06c44c32fce4,39,53),(0x1525308f74eb21b28c4870,39,57),(0x6c3cce456ab2ee66e023e,39,60),(0x4f8a6cfce3079ea084ff4,39,61),(0x1868709ef834fef0893b2,40,57),(0x140c31b4546dd92d8a0f6,41,48),(0x8c5f80898f9cf1cd71a0c,41,49),(0xc2e1e909c5957b21c82b4,41,55),(0x1476b820f7d864e8f8e11c,41,61),(0x68b9b373c0959a7b106ca,42,57),(0x456f82cbe091d78a90efc,42,59),(0x5dd8b9298bbf5f08e044f0,44,44),(0xbcecd4882ff3eaf04f3084,44,48),(0xefb791b422bb254885c86e,44,52),(0x54783524c7fcc6a6a8917c,44,53),(0x7a7bfb6efd7b3077d0ea7c,44,54),(0x6a4d226c4d7a56472ccbc,44,57),(0xffd078f04fc91b6584b560,47,60),(0x141da8d4de3da4f630eb5a,48,48),(0xb4c8d0c0ae61e1497aa66c,48,50),(0x13df7304434a00913ef6e1a,49,57),(0x373d0aeccd680ddc4a9e9,51,59),(0xed9aba29ef19cb1f366e5,53,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t10220 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10220

namespace W113Vega13.C00.N10225
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10225
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10225.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xe9f17293c85e7ccfa5e88e,0x1021010000011,[.raw 2 0x1f77ff5 22 0x14102012a012901280127012614214620141a01af11]⟩,⟨2,0x1d99c0bdb23f5dcecc2798a,0x1012010000011,[.raw 2 0x1df7ff5 23 0x141020a3c28390535193001260c210220021a10114b13]⟩,⟨2,0x5391048b90075ad6f4536c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13a02013902]⟩,⟨2,0x2122e2d336ac2f98276046,0x1010010002111,[.raw 2 0x1df7fd5 6 0x14002013902]⟩,⟨2,0xc1fa102eb152192bf553fc,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13702013902]⟩,⟨2,0x1304d3ee512c74bee58e2fe,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x118663d392850843d17cbfe,0x1010010001112,[.raw 2 0x1df7f57 10 0x14002013e0135013106]⟩,⟨2,0x25099f8df6c025dd7174124,0x1001021010011,[.raw 2 0x1f7ddf5 21 0x136020f4105390a350a3405310620021802100f11]⟩,⟨2,0x20f0e6b6d5684fa715bfe26,0x1020110101100,[.raw 2 0x1fd775f 21 0xf410a4005380a3505310620021802100f11013e02]⟩,⟨2,0x1474c6ba04ab62786cd3b94,0x210010001111,[.raw 2 0x3df7f55 6 0x13402013d02]⟩,⟨2,0x1df5ca96fbd3a13b08d6422,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0x10c2cc2cce3efbddc594a82,0x121001010011,[.raw 2 0x377ddf5 21 0x13e020f410a4005380a3505310620021802100f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10225.length) := [(0x29dd9908e47e02ceef3f9a4,1,17),(0x1564d95a0d998fde64ef840,14,24),(0x4e719472da216877221cb14,14,52),(0x1014096a594acd92bd1e358,15,48),(0x49c491b67bbe30aae052d68,16,48),(0x493172ba375f6c0527345e,16,53),(0x65128e53cb51425abcd014a,16,64),(0x1c64a448eb98c0d4d17a190,17,24),(0x266306f13df248156a5712e,17,53),(0x67fa195b2a05402b5a189b8,17,54),(0x198112fdaca983aa5cd92fc,17,55),(0x882b060a4ce7b0013330d5e,17,59),(0x2b4058c242d559cb9505038,18,36),(0x2b6901a8978c78a2156c89e,18,57),(0x1201f65589612dc7e69bba6,18,59),(0x332c88fd83a2eb99c1fe170,19,53),(0x39a986ca189596a58031148,19,55),(0x470fefde2bc8d62f02b298c,21,52),(0x34d484d42b29e7d0c1cbfbc,22,36),(0x157be425f72167457e5b0ca,22,57),(0x19c1e9d91519d1a6cad1244,22,65),(0x85a3ca89d372d822793c2c0,23,35),(0x40bf6c1347bc7b91a291374,23,65),(0x6f8d5eb06922ff6c937352c,24,35),(0x1204c54d0ecde82c4407e0,24,39),(0x4398e6cccbad39eb91601b6,24,51),(0x1ef3a068db4c411673a28a6,24,62),(0x1089c3e51e3e667dedbfe5c,24,63),(0x2752783cadd14f85e3a91b2,24,65),(0xbe9ca57facd26ccf64f5dc,25,25),(0x41aee45d7c820fe6d67bac,25,32),(0x94cb46169c4c4dcca3ea8e0,25,35),(0x55cb5468a8a562da7bac15e,25,44),(0x1af94fbbedde4aab099403a,25,45),(0x6a0fbe1304a3b0939f716c,25,56),(0x364fa4cd25e5f2d716bebb6,25,63),(0x3c23e95a308616efe665d46,25,64),(0x256ff92124caf8b45455b4,26,54),(0xede27338cce30f35826646,28,52),(0xcbe9042e72706e06e59024,29,32),(0x5039e72318eb2f0e57a7f4e,29,48),(0x3457440d1478146d92b3d26,29,51),(0x8542bab614a01485afe3b7a,29,62),(0x1d4c138d407a2dffa776e82,29,63),(0x4a2703b0a9b4a9aa05f9344,30,35),(0x19519180453313350ec5332,31,52),(0x1e03b72423b0364129ddab0,32,36),(0x53cd70b256654d119abb14,32,48),(0x34232c62fd229761f20a6e4,32,50),(0x47d0340083fc84bf2e0e3b4,33,54),(0x16fb94e4b823081b9088ac,34,42),(0x158fbb759d00522d4f66e8,34,51),(0x17f922e2938f9649f90c33e,36,40),(0x3300b6351bc2eb0fc2a1a2,36,42),(0x4127e6df7be5ba23ae40a48,36,51),(0xd6e03c9b9b9e1cfbbb7fb3,38,52),(0x7e72015f4c69a527ba7,39,39),(0x9921d6c5f993064a19697f,39,52),(0x37c94f1637b4ecb3f98af6,39,53),(0x274f07df580aec41878eb4,39,57),(0x3428b4d9f97ff29a080af8,39,59),(0x390fe16be215309fb5f02d,39,65),(0x575aa72d1b4c97e109d0d4,40,52),(0x70704c355c42f56b69607f,40,57),(0x21113363bb4f4825957c75,40,65),(0x1947ca66f35864a6f3dbfb,41,48),(0x6dd52890639ffaa13d81b7,42,59),(0x78354da61396db516ec4f5,42,65),(0x761455d4e9133fc361d71c,44,63),(0x39af1277edc7348f7807edb,47,48),(0x103e3f0f22764e16dd8bf3ea,47,51),(0x36f4c09596186011e68f6f,48,53),(0x9a8202ca425e104ee99ab0,48,55),(0x54cd7538c44b66d64d27320,50,63),(0x39410d3c8b36b8b4a5298f9,51,59),(0x4d5e336c19c82541e7cf0dc,53,59),(0xac1a55dc2ae920756f0a737,54,54),(0xc9b69aa8e3d304926766679,54,62),(0x3ea59e365d4b879baac8d00,55,55),(0x25af6714180e86892209fd0,59,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t10225 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10225

namespace W113Vega13.C00.N10226
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10226
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10226.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x9201f,0x11012000011,[.raw 2 0x3d77ff5 8 0x132020141020c04]⟩,⟨2,49397,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,368,0x1010010001211,[.raw 2 0x1df7f75 10 0x140020141013d013c06]⟩,⟨2,0x1c9d7,0x1010010002111,[.raw 2 0x1df7fd5 6 0x14002013902]⟩,⟨2,4359,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,54289,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0x1d10e,0x110010002111,[.raw 2 0x35f7fd5 6 0x13402013802]⟩,⟨2,57279,0x1000110101102,[.raw 2 0x1fd775f 10 0x1400135013106013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10226.length) := [(17809,0,0),(35638,0,1),(35634,0,2),(35823,0,3),(35885,0,4),(35684,0,5),(35729,0,6),(35447,0,7),(35389,0,8),(35378,0,9),(35823,0,10),(35516,0,11),(35802,0,12),(17826,1,1),(35630,1,2),(35615,1,3),(35609,1,4),(35614,1,5),(35617,1,6),(35637,1,7),(35617,1,8),(35618,1,9),(35633,1,10),(35630,1,11),(35638,1,12),(0x4ed801,1,55),(0xb9a12,1,63),(17572,2,2),(36243,2,3),(35537,2,4),(35646,2,5),(35993,2,6),(35667,2,7),(35608,2,8),(35617,2,9),(35651,2,10),(35592,2,11),(35568,2,12),(17415,3,3),(35492,3,4),(35483,3,5),(35096,3,6),(35512,3,7),(35881,3,8),(35852,3,9),(35228,3,10),(35939,3,11),(35775,3,12),(94246,3,52),(17383,4,4),(35399,4,5),(35498,4,6),(35806,4,7),(36313,4,8),(36310,4,9),(34882,4,10),(36131,4,11),(35393,4,12),(17781,5,5),(35520,5,6),(35718,5,7),(35821,5,8),(35859,5,9),(35404,5,10),(35757,5,11),(35543,5,12),(17660,6,6),(35589,6,7),(35797,6,8),(35799,6,9),(35391,6,10),(35834,6,11),(35672,6,12),(17875,7,7),(35519,7,8),(35504,7,9),(35850,7,10),(35403,7,11),(35535,7,12),(17509,8,8),(35054,8,9),(36277,8,10),(35182,8,11),(35768,8,12),(17525,9,9),(36298,9,10),(35169,9,11),(35773,9,12),(17475,10,10),(36073,10,11),(35387,10,12),(17686,11,11),(35828,11,12),(17846,12,12),(0xc5bb6,13,35),(87134,14,52),(0x93ad7,15,36),(0x60c82,15,52),(0x80d78,16,44),(0x9463b,16,48),(0x4647d,16,51),(0x5e83c,17,59),(58816,19,34),(0x1eb0a,19,55),(0x30630,24,44),(0x2aec1,24,48),(89871,24,51),(0x93e77,24,52),(0x63acd,24,59),(0x1cafbf,25,34),(0x38fa0,25,47),(16328,25,57),(0x612e3,28,52),(0x660cd,29,34),(0x2da04,29,52),(0x614c6,29,53),(0x3dede,29,54),(0x151cae,32,35),(0x1996fa,32,36),(0x19982,32,59),(0xcaa2a,33,52),(0xb514e,33,59),(0x20159a,34,36),(0x38f651,34,44),(0xc5062,34,48),(0xbc53f,34,57),(0x146ff9,34,63),(0x2b478,35,35),(0x283d39,35,44),(0x1cc59,35,47),(55423,35,54),(0x11e204,35,62),(58275,35,63),(0x2cb500,35,64),(0x247cc,36,41),(0x29c46b,36,44),(0x40ba9,36,51),(0x1e781,36,55),(0x1414a6,36,58),(0xb9acd,36,59),(0x3d51f,36,60),(0x37f11e,36,62),(0x2ef384,36,63),(0x4ce3db,36,64),(0xda29a,44,47),(0x70b6c,44,52),(0x93672,44,53),(0x419ab6,44,54),(0xc34eb,44,57),(25087,47,51),(77376,47,59),(0x1134df,48,53),(0x13b61e,48,54),(0x41ed1,48,57),(80149,50,54),(0xac4b5,50,63),(86293,51,54),(48513,51,55),(0x1676de,52,60),(0xde1bd,52,63),(0x10f6c3,54,59),(0xffedb,54,60),(0x1324b6,54,62),(0x1cc925,54,63),(0x4f957,55,55),(0xa5ecc,55,59),(0x6fe69,55,62),(0xebeb0,55,65),(0x280771,59,65),(97694,62,62),(21726,65,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1659,![27,0,10,21,2,-7,6,-40,-6,-6,-17,23,35]),(9,![14,0,6,-23,-40,-13,-15,8,35,35,-39,27,-9]),(500,![0,0,34,-40,17,0,-24,-7,-7,-7,4,-1,10])]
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
theorem conclusion : AffineWireTree.Solves t10226 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10226

namespace W113Vega13.C00.N10228
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10228
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10228.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x24aad9edb0491c1e6d2,0x1021010001011,[.raw 2 0x1f77f75 31 0x12c0278400a3f0a3b323a0187373c3302290a227a20021d18191a1801f519]⟩,⟨2,0x13a8a247b3a645764c2e,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201410224020b06]⟩,⟨2,0x195e650225ffc41c2c50,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x65279b0c00052d75684,0x111021000011,[.raw 2 0x357dff5 33 0x1940193f0a3e0537053628340a32052c01270a2402190613040d3c1b0141022404]⟩,⟨2,0x162eb6f50c247836b580,0x1001021010011,[.raw 2 0x1f7ddf5 23 0x1360205400a3f0a340a240a2202200218021104100f13]⟩,⟨2,0xd17fb3a12f46fb8be10,0x11021000001,[.raw 2 0x3d7dffd 14 0x13f020141013b01340224020b0a]⟩,⟨2,0x81ac19b2109a3d84f06,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13702013902]⟩,⟨2,0xbe1956d0064bbefa656,0x1110010000211,[.raw 2 0x15f7ff5 10 0x1370201410139013306]⟩,⟨2,0x2fcbe10772eaf0878a,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0xe7fbc9c5f5ecfe95a80,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013802]⟩,⟨2,0xc5aeb3494c9a4135670,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13a02013902]⟩,⟨2,0x798c5b9c39cb4e6fce6,0x110101000211,[.raw 2 0x35ddff5 8 0x133020b04014102]⟩,⟨2,0xa49be3b85d5f5949e38,0x210010001111,[.raw 2 0x3df7f55 6 0x13402013d02]⟩,⟨2,0x8650768fb000a41667e,0x1000110121100,[.raw 2 0x1fd775f 8 0x141022404013e02]⟩,⟨2,0x1245a6efdf0d188954a0,0x110120101100,[.raw 2 0x35df75f 23 0x5400a3f0a340a240a2202200218021104100f13013602]⟩,⟨2,0x13f5616e642599405cf0,0x110101020011,[.raw 2 0x35ddff5 8 0x13e022404014102]⟩,⟨2,0x5c73af41eb19c6fbe18,0x111001020011,[.raw 2 0x357dff5 8 0x13e020141022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10228.length) := [(0x88e71314cfeb7bef834,13,35),(0x701a2462ce066ebb831c,13,51),(0x4ca953bbde3f4d6fe4e,13,52),(0x90888d97eee62a05f44,14,54),(0xc88eaadc13d9ca10ba8,15,55),(0x52632f5ba36cb8d0a878,16,34),(0x13a4b133833dc5947492,16,48),(0x23daa4c82049b487cbfa,16,49),(0x2c212997a0347f11b978,16,55),(0x42861bb6d9251016446,17,47),(0x24e95247bc8bdf3c99b4,17,54),(0x3f373450c5d91188fe2c,17,59),(0x4ed9e44e7713adcaba,18,60),(0x30bcc00e6e4a5d5e54a8,18,62),(0x2e64eabdd3f6561bcc98,18,64),(0x176247153b5cc36cf94,19,34),(0x93d7bfab73370c71722,19,55),(0x21aa7300287f7ea3902,19,62),(0x10dcc2481d8db18a80dc,19,64),(0xbc289f7d46760c720c2,21,44),(0x137ad40d2da9a5817342,21,54),(0x40f07ae10b7ecbb2aa4c,23,35),(0x146037a99037a898d17a,23,44),(0x13348241e2b1aa542874,24,24),(0x165c48b1bd1e0624ecb4,24,48),(0x25930d658133781e7078,24,55),(0x4e1f367a181b76240fc,25,25),(0xb8307f129b4f0d660f04,25,35),(0x6ea6cadac1c825d5ce8c,25,44),(0xb238ee88496a12a26ac,25,51),(0x76fd0b06f797b1ed21c,25,54),(0x1cf50b277fae46293476,25,56),(0xef1f059bbbd4d17ca8a,25,59),(0x22774b97e47dd7e71038,25,62),(0x2296a18d3efb12ac3f1c,25,63),(0xb9642eb55e6681f87b2,25,65),(0x6d65e4a12addb74d6ac,26,35),(0x32c1d40899a0f2b623aa,26,55),(0x123413f9faaa5100d594,27,55),(0x860e9d381c757dc46660,28,36),(0x262fe3fbfb7fcd3d0350,29,35),(0x169d259b8882effbea72,29,55),(0x6b597d2fb41e92341a6c,31,35),(0x4086505401f0465eb674,31,44),(0x72a9acb1cd1266e9578,32,44),(0x214cdc04f0f8a2d5b90e,32,51),(0x332127fc7fdcd6985714,33,35),(0x2829ba2e5d6cf21257a4,33,44),(0x1ed494f6e28a74bcc716,33,55),(0x19aec146b195248f2506,33,62),(0xa3b5376a55c48d82bf2,34,49),(0x74744fb4413b695d7c2,36,40),(0x18f6d61c8b6e48e6490,36,42),(0x44d7d0e99dc9eabb503e,36,51),(0x51264a64a3c4ad5ec4f,38,52),(0x24b6ee5e564f91f381,39,39),(0x9b086c6c197b1f3fe48,39,52),(0x6e51377c705856ab1b5,39,64),(0x8bbd56078c8c0ce19d,39,65),(0x36daf1e0b5b55e475a2,40,44),(0x14ce33971b30e3c7106,40,52),(0xe788b2bd9b005a9e52,41,44),(0x46cb2d0c9a14809d9fe,41,52),(0x1e5c486126bd5138c21,42,44),(0x29ac55d798784209556,42,64),(0x26f53a0cd7d54f546f37,43,51),(0x10b7bb4d0f03e2c29fd20,47,51),(0x4bd0644728221b0d1df3,50,51),(0x12e8f96c78742dbd6dd6,51,54),(0x5ec1a3f73690b455d782,51,59),(0xa2f691d0188c74861f0e,53,60),(0xfb62386e9f8e3d34808,54,65),(0x781f21e0c7dc3402ad29,55,55),(0x8e632833e352bb3793a0,62,62),(0xfdc06cdb1cab93731a6,64,64)]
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
theorem conclusion : AffineWireTree.Solves t10228 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10228

namespace W113Vega13.C00.N10229
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10229
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10229.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xa02b67f24ad72551dacf64,0x110201000011,[.raw 2 0x35fdff5 22 0x14102012a01290128012701261421141a461801af11]⟩,⟨2,0xcfcd081044eb0b8f1b68c4,0x1001021010011,[.raw 2 0x1f7ddf5 29 0x136020a410f401e3f0a3523340a3114220a200a1802111010020f3c19]⟩,⟨2,0x5647f2bff4b23dd3aa0204,0x1021010001011,[.raw 2 0x1f77f75 31 0x12c0278400a3f0a3b323a0187373c3302290a227a20021d18191a1801f519]⟩,⟨2,0x4746e95f797b669e0b0998,0x1012010001011,[.raw 2 0x1df7f75 27 0x12c022840143c0f3705350533053004210620041904180c113217]⟩,⟨2,0x13dccb6b560d40046e77be,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013802]⟩,⟨2,0x41ce3ca4198f1bedaa2466,0x110120101100,[.raw 2 0x35df75f 29 0xa410f401e3f0a3523340a3114220a200a1802111010020f3c19013602]⟩,⟨2,0x4dfbea655f86b35bb630da,0x1121010000011,[.raw 2 0x1777ff5 19 0x1400137012c060533052c0620021902180a0b]⟩,⟨2,0x10e5b0cf572b83ea4ca0e2,0x1210111100,[.raw 2 0x3f7755f 25 0xa390f340a320a300a240620041d0219121823130141020c04]⟩,⟨2,0x2315514a93791430ef2052,0x1001010111102,[.raw 2 0x1f7755f 17 0x53f05370220041a021802120a0d014102]⟩,⟨2,0xb1fd02d10a9f906d6c2d04,0x120101000011,[.raw 2 0x37ddff5 17 0x14102053a052c0a2304200418020d0a0d]⟩,⟨2,0x35304de5972ed2ab0686aa,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13a02013902]⟩,⟨2,0x17906ea497847d10335982,0x210010001111,[.raw 2 0x3df7f55 6 0x13402013d02]⟩,⟨2,0xf80fbf1d09ed791500aea,0x1011020001011,[.raw 2 0x1d7ff75 8 0x12c020135020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10229.length) := [(0x275c9677a6b9ddfeb92ca,1,39),(0x26fbd8a92208a29b44b4a4,13,33),(0xff3d2b92864b38f6ce58a0,13,44),(0x650feb72e7eddd8a5bacf0,13,51),(0xa3a965d4933bd4ca68af6,13,54),(0x69b746418bb2e2d140920a,14,44),(0x3898c10ab11226ce2f4e46,14,55),(0x78fe21179de5bbda388aa,14,59),(0x76e2cdfa01f6f3fe85e8e8,15,49),(0x375a8e2ad684715495534c,15,63),(0x1c8e6f477fdce96a902c4,16,39),(0x32e9f30423e5f7781d9f6a,16,53),(0x5b99cd8d98a263b060503c,16,55),(0xcff8b19a790954f22f2f0e,17,52),(0x22586e7dc372b3219d1d01a,17,54),(0x1413a984b1720865f63a7b8,17,59),(0x20b603ac505b94e70c5158,17,62),(0x17fedb45047730199cdcfc6,17,64),(0x5bce26a614c9c78b595a9c,18,55),(0x1acfdecccc34b269c7d866,18,62),(0x337d210547bc73f4349f20,19,55),(0x3e09dd38ed56cc51e88cc,20,63),(0x1f22eb48ef76f659acd862,21,54),(0x32be38ffed47157ca85fc6,23,44),(0x3f3dda54c39543f0f5178c,24,24),(0x12fa9cc6beadd4fa6b396a,24,38),(0x121a1c6f1309cfe4e14c38,24,39),(0x1c86a339c5aecde1f1441c,24,53),(0x4b9338cfb55a5cf0fd3aec,24,61),(0x2124698a9cc0ff73be5e948,24,63),(0x50b266a0aae8ff55156d80,25,32),(0x2af4b29a786c5d2fccc73a8,25,35),(0x8329fdf4d2954c920c7bbe,25,51),(0x15859de3aaf23bacc7deb2,25,54),(0x10aa482b87cada4e51fdcc8,25,59),(0x15ced5184cacabd1941a702,25,62),(0x27075a595b31085ef35cf08,25,63),(0x2229cab49edb2d240c88bc4,26,35),(0x3401b2ffdab0f63353c088c,26,55),(0x8d96caec7cb2a6689deab2,26,56),(0x1108db9b7dbfb63b4489b94,26,59),(0x8ee5f61b086bef2b8aa722,26,63),(0xc549d718b035f75d147dd4,27,35),(0x9a34afaf57f2d0f34e6e74,27,55),(0x4b0ec20dd28927c6be7508,28,65),(0x15c6a613df62cf3aa6737ac,29,55),(0x48b71f6c7ef8dd3ff68d6,29,61),(0x12dbd55e433ca9ed011a632,29,63),(0xd92e592697f23210ea378e,29,65),(0xa1f743db5a417bad7dc184,30,63),(0x1c3915e7bf08da2fb52452,30,65),(0x394e3e1fd08938260cc0644,31,35),(0xb4ec4b0f24bf5a28bb0834,32,33),(0x14607d6383a775dfc4a88b4,33,35),(0x1e701f69b9d753425a9375e,33,54),(0x12a88182da06043c550537c,33,63),(0x693bef0c327e4007651c4,35,41),(0x158e7c8b6b5713d9e475e0,36,38),(0x2ab6aa0f0576a72d0f9fac,38,52),(0x6f899e80d22068d169a1,39,39),(0x19d1a0e02e77cf64e2f397,39,44),(0xd56648ce7105127eaf6ef,39,48),(0x112dfb18fbd09bce4b3249,39,52),(0x62d01488204d32d27bbc8,39,55),(0x211212b618f06465cb0d8a,39,65),(0x1203ccdd02d54a34a7cad6,40,44),(0x1234b31c04661bb5a95bcc,42,52),(0x122d2f6fcbaa705ce69c10,42,55),(0x20cd9ea7b325de3c9c57fc,42,64),(0x2e341e60f02f5bcddf9dfe9,47,51),(0xb93994aa15bc34bd2bd595,48,59),(0x11bb23cb41a2536e9012bf,50,51),(0x1209353dcf52af4435391d3,51,52),(0x1ed7b709be9a530600467d,52,56),(0x2b9586cbec9dbe5d68d1453,54,54),(0xf67e801d581b76264770de,54,56),(0x11a0ed93cc2b68373131d48,60,63),(0x363a158527318cd7dfc777,62,62),(0x11e84687db441e142697dc5,64,64)]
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
theorem conclusion : AffineWireTree.Solves t10229 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10229

namespace W113Vega13.C00.N10231
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10231
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10231.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2abe25e696e5b0776ed4,0x11021000011,[.raw 2 0x3d7dff5 17 0x132020a40053f05370220061802120a0d]⟩,⟨2,0x4b4ae58dd5036caf3ec,0x110010002111,[.raw 2 0x35f7fd5 6 0x13402013802]⟩,⟨2,0xab289d5bb8f825b7568,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13702013902]⟩,⟨2,0x98ab7ff2ed5401959c8,0x110012000011,[.raw 2 0x35f7ff5 19 0x1400205380533052b0220021a021804110f0f]⟩,⟨2,0x16753d93faeb4221bfba,0x110021000011,[.raw 2 0x35fdff5 22 0x14002012a01290128012701261421141a461801af11]⟩,⟨2,0x50bd100ae5c68894ee2,0x110010001112,[.raw 2 0x35f7f57 10 0x13402013d0133012d06]⟩,⟨2,0x581961c7c42f8a83650,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0x1b6f6f1361938118dae,0x210010001111,[.raw 2 0x3df7f55 6 0x13402013d02]⟩,⟨2,0x170ee194c4e80a738324,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x1e6466a126a8423a92,0x1110020000111,[.raw 2 0x15fffd5 21 0x1370205400a390a320a240220021906180a030f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10231.length) := [(0x3a24362ff7a623d86dc,4,15),(0xd467468190927801a64,4,32),(0x13dcbe586ca6925a7722,14,55),(0x11acf97ca1c00a3a622c,14,59),(0x86b6dc5e0013222fea6,14,63),(0x2e79b55316604217118,15,24),(0x44ac7db5fdd3a774ca50,15,34),(0x4d797f4ed5fc56d7b690,15,36),(0x2892a9f8d41d6b9ad48a,15,44),(0x5abcd44045c649c6288,15,49),(0x18210ae8d1b580626ef0,15,55),(0x16ebd2b7dc7f7747012,15,60),(0x22cc1ea4c7336bb10496,15,63),(0x2e29674cafec93ab78,16,52),(0xdaaa78bc074e95280e6,16,55),(0xa5b2d1c81476bb913f0,16,60),(0x8cc629d1bcc8f6d23c8,16,63),(0x82a231bf51cb791274e,17,59),(0x503ec15fcf37df0127a,17,61),(0x19b16c6c3fdf5c60551c,17,62),(0x18c0340bb8b959b04b16,18,61),(0xe1768f155815fd5d690,19,29),(0x12e12f163f0388903a4a,19,62),(0x3f6bc3f6153b1617a54,20,63),(0x390ab246edb7fe04ab92,22,54),(0x2305f0f748489cba94d6,22,63),(0x347232df0760ff06c118,22,64),(0x40838258145d864253ec,23,44),(0xcc31edc7d2040ce9e1c,23,59),(0x10c9c8d8ad4b682cb130,24,24),(0x5b8007750f0082ccf7c,24,29),(0x8309d0c69ac4f1ec8dec,24,34),(0x1235932cc3e696b25d0c,24,49),(0xe6fe0fb8b53cec8c2d0,24,51),(0x7987b6db8a8a8674822,24,60),(0x25d6459733d3e354860,25,25),(0x1b5ac7e1a1ac9d3fe9c,25,29),(0x16364bd4518462e8326c,25,32),(0x339fad702ce49ed075b4,25,35),(0x3a944fba56945278d708,25,44),(0x58a7cdf64d387a286d0,25,50),(0x19dd6d5bf8606923bd42,25,51),(0x365c186bad463b366ce,25,59),(0x1e928da9a5a1c5013958,25,62),(0x75203bf877888e1781a,25,64),(0x90780dfe124551fa37ec,26,34),(0x6c2647355da409f07f2,26,55),(0xf4aafa90a45f9674ae8,27,55),(0x396bde36e0011c51854e,29,53),(0x19f0eb212cda6d461406,29,55),(0x1191484478c07aa60ce2,29,63),(0x1455ada5ce01c6c8fcb4,30,35),(0x1eb9fff08065e768dd14,31,44),(0x2668d5a701013bf55958,31,51),(0x203c750503f261047ca0,32,32),(0x1aea4f9666a4908c5a0,32,33),(0x3deb35abcc503b193a4a,32,44),(0x2c310756283780535224,33,34),(0x2aef2d4fb1e06a90bf3a,33,44),(0x6d80bacabfbf90263d0,33,51),(0xa214f06094b025ab88e,33,55),(0x34dd33a7f5af47b17b8,33,59),(0x41173b5f30367b1f3d56,33,62),(0x22980cafb260dd59c24,33,63),(0xc19204cd4410441ce3a,34,40),(0x70764919dae617b70bc,35,39),(0x70f6fe95675f1e4de78,35,40),(0x4c2d4e3a7b1a747eea3,38,44),(0x85af98a4b3e065e06f1,38,51),(0x292a7fc34004389b920,39,48),(0xe71f057b2d46257c73,39,64),(0x7421044c05a8e9d7392,40,64),(0x5946935688f7d7052e5,41,51),(0x12b064b340abb6c7cd1,41,54),(0x19d21f05606029155f0,47,51),(0x18a80ff7f16bbcd5abab,47,60),(0x111b42bb37f5afc3657,48,48),(0x2f66291b1fa821412f9f,51,51),(0x3602275aebe60b7a4ea4,51,54),(0x16403372edc9acab495a,53,60),(0xae53ca5c9fd9180a658,55,55),(0x21894f3d007cc60aa44,60,63)]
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
theorem conclusion : AffineWireTree.Solves t10231 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10231

namespace W113Vega13.C00.N10232
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10232
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10232.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2431a07d8ac43d02f1a,0x12011000011,[.raw 2 0x3df5ff5 8 0x132020140020b04]⟩,⟨2,0x188acdf1cda69452bee,0x11011000021,[.raw 2 0x3d75ffd 6 0x13202013f02]⟩,⟨2,0x10c700237dc02b9e108,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13702013802]⟩,⟨2,0x159184ad955a420914,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13702013902]⟩,⟨2,0x19aa2f166f9cdbf2b5e,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x1d54168af76efbd98c,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1370201390133012d06]⟩,⟨2,0x7fb998c6776ab73eb4,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0x10984a010ef5777f2a0,0x1002110101100,[.raw 2 0x1fd775f 10 0x1400135012c06013e02]⟩,⟨2,0x10920a378eec32fd24c,0x110010001112,[.raw 2 0x35f7f57 10 0x13402013d0133012d06]⟩,⟨2,0x6595861e32ccb148e,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0xc97d9003fa670a0148,0x112001010011,[.raw 2 0x35fddf5 10 0x13e0201400135012c06]⟩,⟨2,0xb86d092ecbe3f5248,0x210010001111,[.raw 2 0x3df7f55 6 0x13402013d02]⟩,⟨2,0x9b2a801b72ad8dc7e4,0x110201010011,[.raw 2 0x35fddf5 12 0x13e02240401400135012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10232.length) := [(0xcc584272748f43071b8,13,35),(0x285b1b6e048b0df5c72,13,51),(0xde75239ad860dbf074,13,55),(0x21bc20514a058b9ac20,15,36),(0x103aabb62ed2b5d883e,15,44),(0x4a630b57bc0af6645e6,15,52),(0x16bdd9b6d4e7d388d16,15,63),(0x102bb41b46e0f830e96,16,48),(0x279a07a202009446a4e,16,51),(0x219950c1a9d497ea0aa,16,52),(0x28e725bbfd7876456a4,17,54),(0x6d08d477c069eb2cc4a,17,63),(0x136be6decb8372e8656,18,54),(0x116adb714cb6f3ae78a,18,57),(0x1dc0fef6799163b3550,18,62),(0x15bf3aa2a9aa35bc27e,19,55),(0x2d22e9d92357be2c,19,61),(0xb788ccf742eecc4d28,19,62),(0x199f658acb1668b8838,20,36),(0x29ceed165d202077b84,20,44),(0xf937533d6c8c55f464,21,35),(0x891f8ca6ff91e60a60,21,44),(0x36628ec5ae5f3196894,22,36),(0x134bb864e29ff99e21c,23,44),(0x8a14a421b1b7877a88,24,24),(0xc55102233cebd919b2,24,44),(0x15af04dd2ef38d046ea,24,48),(0x1a7e0222545a195dbfe,24,53),(0xea0000913bb99f222c,24,63),(0x8114ffdd4ec44d5cac,25,29),(0x14ce11b01da977c980,25,32),(0xc555b91ba0a1811742c,25,34),(0x1a1c4529024ab2d7ad4,25,35),(0x3ef0eec5a4d60100c20,25,44),(0xa89eaa357c70eee346,25,51),(0x1a5fa3c8b2400803116,25,61),(0x23bfa0dc97e06bff944,26,44),(0x19fe0c7a598a4e404d6,26,63),(0x201b5984d27bbcee4f4,29,29),(0x4fef856e6c5ed818f34,29,53),(0x6db2116f21925babc16,29,55),(0x6c04a9242a88a7fe6f8,30,35),(0x37c12797afe576da5c,31,63),(0x267de24939ed2b959f8,32,35),(0x132762f268fd829ae98,32,36),(0x27992558c7fe4cf7f2,32,44),(0x3e46ce620b861c9bba0,32,51),(0x41b2300f5bfa34e109c,33,35),(0x178085b10e762de76b4,33,36),(0x349b8bde0ab048a031a,33,44),(0x128b993183ab72895a8,34,48),(0xbffd304da7ed357570,34,53),(0x3b39111d4fcf8ad8e8,35,38),(0xc330643a46f0a7975a,35,40),(0xab7a81c7af805643a,35,41),(0x15aa3b58423b44db7d0,36,40),(0x36e944c19ff86482618,36,51),(0x4d519cd028567a21d8,38,44),(0x485b2c93f382339d19,39,53),(0x33eb189bea1a898217,39,55),(0xbb4618980884a1db3,41,44),(0xb2641bbde95288038ef,46,55),(0x74e34348992861465f8,47,51),(0x174e5065cd7964256c2,47,55),(0x377cd7117e10eda23aa,48,52),(0xd795943a1aacc89e4f,48,53),(0xac4433a24f80f83bf3,48,57),(0x660f8ac80f531f5c2a2,51,54),(0x54a68e09d8ecf9827f1,51,59),(0x86dce892d32b4b990b,52,52),(0x6b59233d2344694a74,52,63),(0x1e6ca0dee28810c4524,53,60),(0x13af50f8551751e04ce,53,63),(0x150b14d91d25303fb521,53,64),(0x2f883691eb8d53011a2,54,61),(0x4afc4f6366ac670248a,54,64),(0x5ff1835ba2472b07e,56,56),(0x150f221aa886e992161,57,57)]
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
theorem conclusion : AffineWireTree.Solves t10232 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10232

namespace W113Vega13.C00.N10233
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10233
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10233.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x189d24e3d148969006a5a,0x11021000011,[.raw 2 0x3d7dff5 12 0x13202013e01390137020408]⟩,⟨2,0x7a4989f0d7216c70d30a,0x111021000011,[.raw 2 0x357dff5 12 0x1390137013206013e020404]⟩,⟨2,0x1960605c67c0b4aa65798,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13702013902]⟩,⟨2,0x41a427ad1e13636817012,0x1000210101100,[.raw 2 0x1ff775f 22 0x13e02012a01290128012701261421461d141a01af11]⟩,⟨2,0x1556508021cf715c67504,0x1000120101100,[.raw 2 0x1fdf75f 31 0x13e024b39193502ac3464323230012904263c20641d50193218780d03db19]⟩,⟨2,0xb2c7b4536ab94e5b3388,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13a02013902]⟩,⟨2,0x1f39fe39c71530da593ca,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13e0205303c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x25a0debc0c82a884b0e9c,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0201390137013306]⟩,⟨2,0x22fb69f469b672a53c8a6,0x1021010001011,[.raw 2 0x1f77f75 17 0x12c020a3d0a3c05370a24082002190f0d]⟩,⟨2,0x11ecf19e792fa61224afa,0x210010001111,[.raw 2 0x3df7f55 6 0x13402013d02]⟩,⟨2,0x8c6ca9689b1ef9f983c2,0x110101000112,[.raw 2 0x35ddfd7 10 0x1390137013306012d02]⟩,⟨2,0x1764b788ff0a9d3137d40,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013e02]⟩,⟨2,0x1bb85cdb3f3328e7311e,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10233.length) := [(0x88e2e4e4fa0661d947e4,1,38),(0x2cabd45c403905eb3320,1,42),(0xbbce4fef401915fed2f8,13,17),(0x1e2285fcbfe0661f48cc,13,33),(0x19db3d668af9a8715d3e0,14,52),(0x6c97b9e40ebbbb9ca46cc,14,54),(0x9b6625952d668005efb2,14,55),(0x1d962a753124c18befc4,14,59),(0xf6481d0b5fad898ead1c,15,33),(0xafce20cb2d0ca766dbb8,15,49),(0x1382a63b6e56092efc9b8,15,51),(0x43427153a28f2fe3c5c3a,15,52),(0x507be544c2cdea2d82a20,15,62),(0x1749cd5abc1626ffcf4a,16,51),(0x161b9d3353bd4ec2e59b0,17,29),(0x22223003c7b7957cb2e4,17,39),(0x132033e4ef60a0b909a4c,17,47),(0x1a9447e9b5595da79e5ea,17,48),(0x127db30c6596bac499794,17,55),(0x7aae5c4ec610810916b54,17,59),(0x5d5c48607823af558d7e,17,61),(0x1e3c4881595bfd2550f48,19,29),(0x3367c13048e3c3f40395a,20,62),(0x3cadf661644add754800,21,35),(0x106c440a8daf07d7856ba,21,52),(0x9c76de82dc65c746a2e8,21,54),(0x49eccbb3e36919716abde,22,54),(0x1df0b69987c639fff30bc,22,59),(0x338feb9264f885a1701be,24,48),(0xafcbcb1e4f815956cfd6,24,59),(0x4d3260dfc8bb1ecbaf22,24,62),(0x30916d3addd48e4589e8,25,26),(0x5962e4937c22182595aaa,25,44),(0x1bdf438bb6fdca13b9f4e,25,56),(0x176883a04ac99fe699358,26,26),(0x235d18680e4c31dfabafc,26,32),(0xf1771b008d520653e0188,26,35),(0x63718bc67ec08db104f24,26,55),(0x55c3f6c0390d8ae683c38,29,29),(0x39f81a399f3db72404c48,29,32),(0x274be23b40884cda999c,29,33),(0xd4dd775849398459e3214,29,48),(0x2ccaf3ce549ca6aaa64c2,29,49),(0x546a9a4d891cb66b6476c,30,35),(0x8ed9a47ffd37972e20530,31,35),(0x26da0bf257b960be3f0fa,31,44),(0x18b8c09c7011e39e763f4,32,32),(0x19c316b2411a9d35caae0,32,33),(0x50804deac1b264fdc820,32,48),(0x46b3cdb42306fc41f88de,32,50),(0xa26ab6b2f3b25d499f2e,32,57),(0x403660914d7bd1872477c,33,35),(0xaabc5f0b9a5624a1e578,33,44),(0x9f50ef4defdd5e77b74a,33,52),(0x18e04793f841089f1a282,35,38),(0x647185a3900c174ed3bc,35,39),(0xc8fd8dd10b3ee773201c,35,40),(0x3417e595b9ca56a36523e,35,41),(0xcaaf710538379991360b,38,52),(0xea1e3f07244e75211e86,38,62),(0x6c8a09bb93fdd510b401,39,52),(0x461a78d542b58ec46ef0,39,54),(0x3600a07fac02c33d9c08,39,55),(0x7a1265e54e3f2afa6038,39,60),(0x2f52e70a0e3cb6c47beb,40,44),(0x28dc646ccc8de00e8881,40,54),(0x3bfe612bfdcf209d373a,40,56),(0x2ea597c152e8c0a3f483,40,62),(0x9fb58613517ec587960d,41,51),(0xd2f884be5dc8e03c9b7a,41,52),(0x7ead7997659eae6aae5f,41,62),(0x172e1e32111a7e9eff27,42,52),(0x10ee964b82b891fb3c092f,47,51),(0x32d2bd7d7062c325cd82e,48,48),(0x21c80dcfebad014d75c7f,48,59),(0x1cf59881ff55446d7d644,50,51),(0x602001101945ed6464c25,51,60),(0x6de8af7009d5de354a65f,55,55)]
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
theorem conclusion : AffineWireTree.Solves t10233 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10233

namespace W113Vega13.C00.N10234
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10234
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10234.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0xaad44f92d664427172,0x11021000011,[.raw 2 0x3d7dff5 21 0x132020a3c053705350534021d021a0418020f0f11]⟩,⟨2,0x3d5c0d0681fbb6b7b4,0x11012000011,[.raw 2 0x3d77ff5 21 0x132020f3c05370533052e0220021a021804111411]⟩,⟨2,0x199fd6acc838f9daea,0x110101000112,[.raw 2 0x35ddfd7 10 0x1390137013306012d02]⟩,⟨2,0x586bc2a92048c46a9a,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0201390137013306]⟩,⟨2,0x64abef698a2896282,0x1100120111100,[.raw 2 0x17df55f 21 0xa3c053705350534021d021a0418020f0f11013202]⟩,⟨2,0x1ca13f28a6ee8a4566,0x110010002111,[.raw 2 0x35f7fd5 6 0x13402013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10234.length) := [(0xd05103b6c4faa1a34c,1,24),(0x2e0f0461486e19e52,1,38),(0xb1f3ed884c2557163c,13,51),(0x5285d9d174bde3caa,13,60),(0x2f003ccab1d7522a78,14,48),(0x963383869e121e3852,14,55),(0x2973bfc6534875cb94c,15,34),(0x505543cf82c04cd398,15,36),(0x60fcc1123d599258e8,15,44),(0x679bcdd8c8d5335476,15,51),(0xdb415370cd08a4c8e,15,52),(0x5ad79522284dcb178,16,24),(0x19d12cfcaa14fc5fa8,16,55),(0xb216173802affeee8,17,17),(0x2051a1fae9c38cbe28,17,29),(0xb565e65a19efd40c32,17,48),(0x5728cdcdbd210280b0,17,54),(0x671976ad9059ca9610,17,59),(0x6e8a70e97aa1d7bf8,18,29),(0x1309a57fef5e53633c,18,48),(0x39ff178eefa1766b3c,19,29),(0x2efcc90a9134bbbba0,19,48),(0x3b975b7c40dedecb18,20,55),(0x2927d335da19c1bbc6,22,52),(0x6c0905ed9e32963d8e,22,54),(0xe89ccd22fc0ba12aa2,22,60),(0x2e460fb53e64db3874,23,44),(0xe59d9158a4cf480cc,24,24),(0x454ae956af570f920c,24,29),(0x6605e6abeb1a87c04,24,44),(0xf76d727e06af99152c,24,48),(0x3e475b07a471e990a0,24,49),(0x972d4cbac958603cd4,24,55),(0x21ab2a700a067782c,24,59),(0xe0f89e4839aa13d1a8,25,34),(0x2c522cdd8383360f288,25,35),(0x1a5c798cf70e766ced2,25,44),(0x430aefcab743e20164,25,51),(0x185aa210400238d198,26,34),(0x5580e148ab320a4384,26,44),(0x71c24497cecb6a0086,26,52),(0x2868575be236630ea,27,55),(0x36f0a3ea145ac751d4,29,33),(0xec15ede5d435738392,29,48),(0x8455783e8de6bf9514,29,52),(0x792cedb04acae469d0,29,53),(0x1256f304af8a7851fd2,29,54),(0xc829d9f80aff251fd8,29,55),(0x144927986501b1c4ace,29,60),(0x38a6ba51c3741bedce,30,44),(0x146d079f8b5b4a338c,31,34),(0x8a805d81b102685eb4,31,44),(0x49ef6d19e48a6d76b4,32,32),(0xc1ad8b501862f2b35c,32,44),(0x9e8a278126b2879ae2,32,51),(0x6cf641810128de7d68,32,52),(0x6677a5b9313a39936c,32,54),(0x745b119029efece9bc,32,59),(0x1f6f7aa88c48d2c3d8,32,60),(0xe4b7fdba1a3b6ccfc8,33,35),(0xbd265e0bd2f0aa7510,33,55),(0x3e318f89f68b1dd71e,33,59),(0x98a42ea367bd1c2ff8,34,45),(0x3a6328dc0fb69c1c4a8,34,52),(0x74eb4f636e780dbdcc,35,60),(0xa549cefbd18092d4a,36,41),(0x59eba085f9cca2d15e,36,44),(0x272dd7e14255f3e5d,38,52),(0x24c8ce6e2be8273880,38,60),(0xc36b6048cc59c98ee,39,48),(0x934be9470e1e1877c,39,54),(0xabadb376c76f88a,39,55),(0x27a399f6ee1e985d9,42,55),(0xc336193cddb9dad356,44,52),(0x87175c20d5fb21f105,44,53),(0xc31ef304f51378747b,44,60),(0xa2ae3f881bacfea598,47,58),(0x128fc8dccd3b22c2bf6,48,53),(0xa4810303aa9c0f27dd,49,54),(0x232fac6689fefab4459,50,50),(0x11798d4b0c2837b35c8,50,51),(0xc645d9139d8292674c,50,53),(0x114863ff00f1e0ef76f,51,51),(0x451fbea2808d5a0c2f,51,59),(0x37a2527251a62f8f0,54,59)]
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
theorem conclusion : AffineWireTree.Solves t10234 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10234

namespace W113Vega13.C00.N10235
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10235
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10235.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1a24d20016ed4f8aa6fd08,0x11012000011,[.raw 2 0x3d77ff5 27 0x13202193a1e3828370536053505340a330620041a021808112817]⟩,⟨2,0x4ad4408ddee959ac897b3c,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b020f3a053705360534053305300420021804111413]⟩,⟨2,0x3651baa10c353b5e9bcf30,0x11021000011,[.raw 2 0x3d7dff5 30 0x132025f3a5a370a350c1f0c1a2a180813021206110210140f060d019119]⟩,⟨2,0x54009a88878523899cc984,0x110021000011,[.raw 2 0x35fdff5 26 0x13a0137013206012a01290128012701261421141a461801af11]⟩,⟨2,0x15f0682143df6060d747dc,0x1000120111100,[.raw 2 0x1fdf55f 21 0xa3a0a370533052c0220021906180a0f0132020b04]⟩,⟨2,0x9e314c4fbdd2423cbdb3c,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5370a22021d0218021604150f0d013a02]⟩,⟨2,0x1e526ac6210aa7762b4070,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x463aa6d29242729a0fc7a8,0x110101211000,[.raw 2 0x35ddd7f 23 0xf3a052c0a2b0a220620021d020f140f01380137013006]⟩,⟨2,0xe8d55ae9e29d04dde2bb4,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0x7bb7f9563309499c80794,0x1110020001011,[.raw 2 0x15fff75 32 0x13a0137012c063236323519331932323002262420141d061b10192e18018c17]⟩,⟨2,0x3c29d7988a7716faab9a8,0x1001010200111,[.raw 2 0x1f77fd5 23 0x13801370130060f3a052c0a2b0a220620021d020f140f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10235.length) := [(0x127bfd011450777fe783e8,1,18),(0x18499b4e23ead3f39117b8,1,19),(0xdb258ca615be6480d5f8a8,1,33),(0x203954569f0c3a50468978,13,58),(0x1dd1c55c4c6a85a41fe124,15,15),(0x2fe55dd59364d8025a54a8,15,29),(0xd26a23b5abca2422395968,15,34),(0x31a02d7ad8cee2d3f51c0c,15,44),(0x75d8338f4dfcc6387526b4,15,51),(0x22360b86e6e04cb713868c,17,17),(0x5b49a3faf4c566efb63148,17,29),(0x82ecc7a587adc85360f28,18,29),(0x145cd44038f0b46225e8e8,19,29),(0x1c9d44559177726314f94c,19,54),(0x28f5a45f0ebb1651b18718,20,24),(0x5f951abed15585477bde0c,21,51),(0x1fce47525cd9ee52d40950,22,24),(0x3befe0a8ec1f1aaec87268,22,54),(0xd1c70dc87fe338bc034ef0,22,58),(0x1e4c294f35beeb545dfe80,23,29),(0x9ef0486756e06ee10e7f38,23,35),(0x2e77fe1c3c4b6359da1c68,23,51),(0x8b524ebf03314dac97a834,24,24),(0x438a8125190b36023e1d10,24,34),(0x525793fd68d5545a6efac,24,42),(0x6a1880baa8e3cfb29d5284,24,49),(0x1cc225bbf06b99bc873058,24,51),(0x450eaf57fe3e1be0f3b70,25,25),(0x26a96f0f2485a0110bd8f8,25,29),(0x3491380a68cd51f6345194,25,44),(0x1167350bc001308cae013c,25,56),(0xf4547df9705834725a824,26,26),(0x114141b16f8fb1814e13fe0,26,34),(0x73034c2a8a30d0327c88f0,26,44),(0x1a22ce34a5f2dfe6c1d81c,26,49),(0x6e6e502f0478f071d60ebc,26,55),(0xb81e1e447aea8951f326bc,28,58),(0xa995d5236d9590a112fd0,29,30),(0x4299dde392ee0125dde6c0,29,31),(0x22b1a72f73e00369eb4420,29,33),(0x6b3e762a8e4eee9c974,29,41),(0x9f4877ff705c3fa79a6e70,29,53),(0x9d2baa27e99b2a08d594c,29,58),(0x2e9f8019720c5d397e0d98,30,44),(0x109264cae22c5f71c506f28,31,34),(0x403d2321777290b97561b0,31,35),(0xb853a87747972ad566d70c,31,44),(0x6c7a86a02692e1d171e8d0,31,51),(0xc5d409e099543a7a40fe8,31,55),(0x4844a69e49cce763443814,32,32),(0x1cadf836ba7349c2d4a2a0,32,51),(0x3f33a1ec85ea016a0dc2e4,32,58),(0x98d97777ff4051ce7221c,33,33),(0x3bf5835057e1ea402382a0,33,44),(0x725e19a82aff3c56ca1594,33,55),(0x9f818926ad18090475794,34,41),(0xf863042a1e1a24c447fd8,35,39),(0xc3035835800803a60f2b0,35,41),(0x1b6e6a0522f392ecdb36ea,38,44),(0x284e3e81c2d3794aa58e10,38,50),(0x11682654b39473ac6ac2a6,38,51),(0x2b9b42cd496371eb919ba4,38,55),(0x4c1b68a7a3cc3b00a8de3e,38,58),(0x976c72b8f855be76002,39,39),(0x252ccb49c9d5e914ae7d2,39,48),(0x16162fa1743a667b90c5c,39,50),(0x12261344c84d795e9c11fa,39,55),(0x3d64ba8939154f96d628c,39,58),(0xc4444762e48d993d6d1a0,40,44),(0x190b4ddf11141333dec66,40,50),(0x16fafe91db55d14cb6c1a8,40,55),(0x13bfacadf0f594b357b3d4,41,44),(0xa4b93c003dfc6f03c3786,41,51),(0x7849915c22ec0693c461e,41,54),(0x914e326efa2e4802b638a,41,58),(0x35d85ad20c9efed9cb110,42,50),(0x5befde4510816af3516d6,42,55),(0x3e81c82dbdce5ac2b55789,48,48),(0x3278b0c83dce280a37fa70,50,50),(0x69407eb7330eb0bdd96a22,50,51),(0x27886babecd7cc227b612b,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t10235 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10235

namespace W113Vega13.C00.N10241
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10241
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10241.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x255d2e4a51323a044c47a,0x110012000011,[.raw 2 0x35f7ff5 17 0x13b020533052c02200219021804110a0d]⟩,⟨2,0x34b425a044c6673779d92,0x1110012000011,[.raw 2 0x15f7ff5 27 0x13b020c040f3c19370f3302210220021b021a0218021508112d15]⟩,⟨2,0x430702aa9e5fe0619439c,0x110021000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x9ac0ff40dc5631b15c520,0x11021000011,[.raw 2 0x3d7dff5 12 0x13202013c0224020c020b08]⟩,⟨2,0x5c7df7a24f15477dd187e,0x111001020011,[.raw 2 0x357dff5 10 0x13a02013c0224020c06]⟩,⟨2,0x787f245c31b4cddd2e06,0x1111001020011,[.raw 2 0x157dff5 10 0x13a020c04013c022404]⟩,⟨2,0x23605d852a51d5511ea50,0x1001010111200,[.raw 2 0x1f7757f 10 0x13c020c040133020b04]⟩,⟨2,0x6b2afeb60bbc823cf9438,0x110010002111,[.raw 2 0x35f7fd5 8 0x134020137020c04]⟩,⟨2,0x1f28f1044111db77b586,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020137020c04]⟩,⟨2,0x440ec3b69c13a4af4900e,0x112010000111,[.raw 2 0x35f7fd5 10 0x138020b040137020c04]⟩,⟨2,0x22ccf5fab8c6efc23d810,0x1010111002,[.raw 2 0x3f7757f 14 0x13c013b0131060133020c020b06]⟩,⟨2,0x24c4536d0b42c4c50b6ce,0x12010000111,[.raw 2 0x3df7fd5 10 0x138020137020c020b06]⟩,⟨2,0x58f63b1ddab4b15835ed2,0x110101020011,[.raw 2 0x35ddff5 10 0x13a022404013c020c04]⟩,⟨2,0x435dc45b94ab2157d03e6,0x110101000211,[.raw 2 0x35ddff5 10 0x133020b04013c020c04]⟩,⟨2,0xbff2cbbff4b9f118845a,0x1110101000211,[.raw 2 0x15ddff5 10 0x133020c020b06013c02]⟩,⟨2,0x7acbb5efcfc09adf7c26,0x1000120111100,[.raw 2 0x1fdf55f 25 0x13c0224020c06053c193b053805300a2c0525041d06111911]⟩,⟨2,0x3ef8fc29915fe5481fbbc,0x1000110121100,[.raw 2 0x1fd775f 10 0x13c0224020c06013a02]⟩,⟨2,0x11707976e1e79d749a754,0x1011020001011,[.raw 2 0x1d7ff75 8 0x12c020135020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10241.length) := [(0x24d9648bb28d6d78b0309c,1,14),(0x20fa797182b50379bcb50,1,17),(0x21983e941715b1b129d1c,1,18),(0x21e150ca68693a9b1c9e2,1,42),(0x39c4fad05f15d8ea51142,13,44),(0x5e4a33e938cb7f25ce5d6,13,51),(0x8caefb0cdd9093331f108,13,59),(0x175315aeeac8cf0c687e88,15,34),(0x1cadc00cdd45cb0dba5378,15,36),(0x4ef8d7d266e5b1de99d30,15,52),(0x115dfc088427a1a5950d4,16,17),(0x16d91e56566b0218a29f8,16,33),(0x19e3f710689894a0a8f468,16,52),(0xfb70950d066cb864e2e48,16,58),(0x337b38491a4e95ec7c748,17,19),(0x60d3e3fde4fa996a2,17,39),(0x6d26d0a31ee206274b27c,18,58),(0x295d94c1fe3439a1422ec,19,29),(0x991c4dc26f84777c5f16a,19,58),(0x1612f3a60736dfbd7aca0e,21,59),(0xde4ebe149737b25bbd59c,22,59),(0x13d6f28a0e970a3be7264,23,44),(0x98c02d2264ea870cf5e30,24,24),(0xf9ec1a76fadd39018e1c2,24,56),(0x1bd5f6d8e85b58c0a0c45e,25,44),(0x120600b5df9cf52cc182e,25,56),(0x27184d51a69d51d174758,25,59),(0x17167934241db416850cdc,26,34),(0x183ef68403f10a919d68ec,26,35),(0x3e6247d1d96ee902ba32c,26,52),(0xbc7d6c0ae50596eec06f4,27,34),(0x40b0c1eaeb5ffd7887848,27,35),(0x3d4260372c59bcc5b92a2,27,51),(0x112fd8f4f34542c7730554,28,35),(0x13b2d85ee0183e3dba10aa,28,59),(0x87208835a879410f306ba,29,59),(0x40bf56238f8f542fe54a4,30,51),(0x53cf4abdf6a7cbbf2c6c8,31,44),(0x9c72fe4c777f706d64364,31,51),(0x1303e2328c23a9742a228,32,33),(0x22f0953883730a286b8a,32,58),(0x17cfd6756fdb321296848,33,33),(0x1c0122c36c6b006ef862b0,33,34),(0x25f3906ecd8be4aad4df54,33,35),(0x13aebc479faca25b1725a4,33,44),(0xfe0dec9de78fe062525ac,33,51),(0x2ceceb9b89a72a03419ac,33,52),(0x2029af182154b4f75c0e94,33,58),(0xefb0b40c95412e51761f8,33,59),(0xaf6e3645824d704d75ec,34,41),(0x7f88e99bf8d5904a6700,34,42),(0x6cb71cef9d4bdd7f49d4,35,38),(0x1e2420ef0da1765e207e2,35,39),(0x4f720879cab6eabb3f00e,35,41),(0xe4d6706ffde0292f4bb4,35,42),(0xdfdfa296b90278f66d16,36,38),(0x45a40a136efe85096c85e,36,40),(0xf3baa5cac158325045c,38,44),(0x14ae26aef3a577eddba61,38,51),(0x1133533d7c759a77613,39,39),(0x180c64af13d2f23b93b5d,39,51),(0x1ae032101277c15a87db,39,54),(0x3eb1581169a3f707d10c,39,55),(0x1ae448efa97ea3d75d547,40,44),(0xb91bffd7aa20807bffd,40,55),(0x1cbcde97d5f45448cddc0,41,51),(0x561bab483048d3c317a0,41,59),(0xe9f4604fe5c1e840e120d,44,53),(0x96aac2463f091b43ad47b,47,51),(0xca25b436a8babb34b0a1c,51,57),(0x7dc68942b5bcd774721a9,53,55),(0x2c9d249f2a24bfa1f1bcff,55,55),(0xa9a29f23655e9fa53577e,57,57)]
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
theorem conclusion : AffineWireTree.Solves t10241 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10241

namespace W113Vega13.C00.N10244
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10244
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10244.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x145391941a2a3269aae796,0x110012000011,[.raw 2 0x35f7ff5 17 0x13b020533052c02200219021804110a0d]⟩,⟨2,0xf3576fef9463f61f9e6c,0x110010002111,[.raw 2 0x35f7fd5 8 0x134020137020c04]⟩,⟨2,0x1393eca09e44949f576b6,0x1021010000011,[.raw 2 0x1f77ff5 22 0x13e02012a012901280127012614214620141a01af11]⟩,⟨2,0x155ade4d17f7d9da13aec0,0x1012010000011,[.raw 2 0x1df7ff5 33 0x13e0201e6377d3501e634693005263220081e641d081c081b421a01c81104f119]⟩,⟨2,0xdf38107bf3231694fa90,0x1210111100,[.raw 2 0x3f7755f 33 0x3c3b6e3701a0340187300128012636200a1f0a1e401d141901ce18039519013c02]⟩,⟨2,0x807ca3d6d190a5446e50,0x1011020000011,[.raw 2 0x1d7fff5 21 0x13e020a3705360a350a34022102190211040f0f11]⟩,⟨2,0x505fe499c2196f3fb4bb4,0x1001021010011,[.raw 2 0x1f7ddf5 23 0x136020f3e05370a350a3405310620021802100a0b0f13]⟩,⟨2,0x1576facb2676568483724,0x120011000011,[.raw 2 0x37f5ff5 23 0x13b021e3e053305310c20021d041a0418061102101413]⟩,⟨2,0x459aeec747240456e58c4,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x1c96fc10cafb1052dc148,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0x13284215d9a1626c8c564,0x110120101100,[.raw 2 0x35df75f 23 0xf3e05370a350a3405310620021802100a0b0f13013602]⟩,⟨2,0x4efc0b8fa0b87b9afd39a,0x110020001111,[.raw 2 0x35fff55 21 0x13402053e053c05370535022002190418020d0a11]⟩,⟨2,0x24ccbf632f4c7e0aaf1a,0x110020011111,[.raw 2 0x35ffd55 14 0x134020404013e01370135020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10244.length) := [(0x3344f5a46f4fd630cfa6c,1,22),(0x20ffaa8ae702493da8082,1,42),(0x25117fe4a43f7a526540,4,40),(0x4f64fc4dd76b06dbfcdf0,13,33),(0x4ad30292e0a0b15b0370,13,58),(0x2baea0ff4f258c33a4a48,14,29),(0x67ec23b648196ef5a9e54,16,26),(0x95becdf403c6496804348,16,52),(0x1506562dfd1c6a5a3dd9d4,17,17),(0xfaf6b1edb0e66c5042c44,17,19),(0xd34ca3da21ca38855f94,17,60),(0x2a70b92bee39e5b9907a8,19,19),(0x54850e5740b749cef308,19,29),(0x395af1a862de9b62d9d60,20,25),(0x35b7241c62ef74f0d3ac4,20,51),(0x818fe9d0d264132cb2a6a,21,54),(0x1975005a9904fb82e8ef4,22,26),(0xc58684df951952cf8b20,22,33),(0xfeb8065f274539a713550,22,52),(0xd9a4e7addd2003f3d9e00,23,62),(0xd04b548ff409f0e81324,24,24),(0x2e4c734b433e312d2e1a8,24,32),(0xd34ca3da21ca38855f94,24,48),(0x111b67c3083d5c207416d4,24,51),(0x1530affbfc10283be78cc,24,53),(0xae576bb63a93b2a78fee4,25,25),(0x395ae9a3cdd2e9b711e50,25,29),(0x34d83e40b4058b9229190,25,32),(0x17c2ebcdc8ac8f57e4c10,25,33),(0x344192927fa7fea1677f2,25,44),(0x6cbd60f344299a8cd6b74,25,55),(0x45787d6168d358f962234,26,26),(0x1ef9488d7700aa3f47d5c,26,29),(0x1ef157beeaabcc7fa0524,26,33),(0x5683e87522ccbf297496,26,41),(0x45c18526bbfaf70e8e4d0,27,48),(0x2bc9bb255c4edbe9c398,29,42),(0x3111d58a31fb03598e5b8,29,46),(0x2cbaa4d4b50cb4b0eabdc,30,51),(0x64acf869d1cb460e75d90,30,55),(0xffe23845c91027a16b96,30,62),(0xd34ca3da21ca38855f94,32,55),(0x5c441894eda8f9b4b0350,33,33),(0x87f75ef01058e89c8a28,33,41),(0x720279da4ed1aaa1e3410,33,57),(0x34b91ab3ce58cce4ab7d6,34,38),(0x5a8c9350a7fa206035be,34,39),(0x5771d97866e0eee0e4d72,34,40),(0x5106397a65ca9a0934254,34,41),(0x1ad1cbefc00e0e0a9ef3c,35,38),(0xbb20a58e8c828909b8a4,35,39),(0x255d7e0db330b0f41ec5c,35,40),(0x60bcbbff5ff6cce98a62,35,41),(0x4ab4d60282678016ce5a6,36,38),(0x37fd761193c1235d9a7da,36,39),(0x636da972a4a74c8bbb6b4,36,40),(0x13ab40b2aef465982867e,36,41),(0xf2af3d395d9cef2779d4,36,42),(0x5def87ea4a74eaac821c,38,48),(0x3333075e28a2f212e9449,38,55),(0x35bb93317230c7be8184c,38,59),(0x76bf90b8ef88db79fc0d3,38,62),(0xc295b2a680188312d4c3,39,48),(0xd5067f17905fd052d991,39,52),(0x766897df8b9ad60473a8,39,62),(0x27043812655e01b94233f,40,52),(0x347b208212bf8ac74e3b0,40,54),(0x21bf430df6deb5536e0ae,40,55),(0xa337dd78e90a1a9751aa,40,58),(0x16f060848d6f13ab2b69,40,59),(0x47d6fc42e42d4d4a4d6f0,41,51),(0x4054cfacbc7790fa3b927,41,52),(0x3df05e2b17d354d260f3,41,55),(0x492887984da7b7ce0f34a,41,62),(0x180e1ea9cf27a885590de,42,52),(0x8ead3b2302961781390a,47,51),(0x686e0fd9669bc44ca1595,51,51),(0x6005bac35a0c3dbb1c9f1,57,57)]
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
theorem conclusion : AffineWireTree.Solves t10244 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10244

namespace W113Vega13.C00.N10245
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10245.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x27704005b0c137562,0x11012000011,[.raw 2 0x3d77ff5 8 0x13202013e020c04]⟩,⟨2,0x17aafd87f8f423bf8,0x1011012000011,[.raw 2 0x1d77ff5 6 0x12b02013e02]⟩,⟨2,0x30fe145381f38079e,0x110021000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x1554349f3b5a238ae,0x1210111100,[.raw 2 0x3f7755f 33 0x3c3b6e3701a0340187300128012636200a1f0a1e401d141901ce18039519013c02]⟩,⟨2,0x536c3b93b042d1b0,0x1110201000011,[.raw 2 0x15fdff5 33 0x13c023c3b6e3701a0340187300128012636200a1f0a1e401d141901ce18039519]⟩,⟨2,0xb9744eacf3a5cb34,0x110010002111,[.raw 2 0x35f7fd5 8 0x134020137020c04]⟩,⟨2,0x1abdcf532045c3c70,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x117d2f124b3ec2c6a,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0x4738b27954cc575a,0x1110101000012,[.raw 2 0x15ddff7 10 0x13c02013e0138012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10245.length) := [(0x701b74462bbf77700,1,22),(0x3ad0b4bf2d3159a78,1,33),(0x5e1abacb7b82290c,1,38),(0x1e33eeacc52cfaa8,1,42),(0x1451218e18890aa8,13,58),(0x758ebf68e683c7d8,14,60),(0xb2e1e5af165f6fdc,15,34),(0x4bc1fc2aae25960c0,15,36),(0x6fb657f65690fee38,15,44),(0x5f9b1f1e47a4281a8,15,51),(0x16c2ea77bd4195c6a,16,52),(0x2ba26e5125010bf28,17,60),(0x1722e025861cc420c,19,58),(0x1c3a8396391501dc4,19,60),(0x693fdb5dcdf5e4a2,20,54),(0x5a2dfde44ff8a7c30,22,59),(0xbb5d68f18349da80,23,34),(0x3774e0bb156a2072,23,44),(0x43945e5c9e8470f98,24,34),(0x62d40f7441aef1036,24,44),(0x3f31455a5a2e72ebe,24,51),(0x84a70cefa4783a2ce,24,55),(0xc6b6decc0e4020f5e,24,56),(0x2f47e72fce2eede4c,25,35),(0x4ca5b8fa87145d5de,25,44),(0x662011ad170de9de,25,55),(0xcf4da34daf284fb9c,26,34),(0x803d2f32387156c0c,26,35),(0x25c15d5a19390ae1a,26,44),(0x13b6c1456ee0a6f2,26,58),(0x5462e6d8fc3fcaa1e,28,59),(0x3295e8fea7ad4f0f6,29,48),(0x177667a95ee85f59c,29,52),(0x27a24d64750164194,29,54),(0x1859257d6159d2b44,29,56),(0x60d8f609bf9496ea,29,59),(0x487251d7e8622132,29,60),(0x1d38d0929c081178,30,59),(0xab7a93465b928284,32,32),(0x3900bb346ba3d900c,32,35),(0x584d8f831d2c6c294,32,36),(0x1fb32c4601440c74e,32,55),(0xba72844c20320c94,32,59),(0x33b0441e3872f08fc,33,34),(0x653e201c452eea7b0,33,35),(0xfbcd10668c3632ac,33,44),(0x32174d275a41193e4,33,51),(0x43e4d5ee59a78550,33,52),(0x5c95d508c9473c754,33,58),(0x199a7e6edc18e6bfa,33,60),(0x218eecd7c6eda3f44,34,38),(0x826ea744f3b12e98,34,40),(0xb89f42d556300c34,34,41),(0x4c2ebf9bd08cae8e8,35,62),(0x9c92aef6c0ec612e2,36,44),(0x4c08cd4c3a8aff3c,38,55),(0x10ddeebbed7a039e,38,59),(0x1ff3660f5b2a9732,39,48),(0x22c8787205a250bf,39,54),(0x99d82a93de8fbaf,39,55),(0x55f4f5b13897d0f6,39,59),(0x2b8bf6367132213f,40,59),(0x121d7b5069a7bb42,41,54),(0x1f551cc3e18ee1fd,42,54),(0xa4c6c5eeda6f92d78,44,45),(0x3b05cbdddd3905c2f,44,52),(0xbb22e60446720d157,44,57),(0x62412354ce47681ce,45,55),(0x214eb7b45f18d29d5,47,56),(0x35bba46953a95b265,48,48),(0x43dd52c7e538e541c,48,60),(0x1463b2f03e67d3b100,50,59),(0x30df2ebaa8962a0de,51,51),(0x777a85181a346e536,51,60),(0x10bcc2448ce002a8f,52,52),(0x101340eb021c9b7bb7,53,56),(0x1c83023fc4f4b5c67,54,56),(0x2f32a401d6f0e6108,54,61),(0x3602921d72777ed48,55,55),(0x1531f9f132c180982,56,56),(0x28a4ea74163482935,58,62)]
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
theorem conclusion : AffineWireTree.Solves t10245 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10245

namespace W113Vega13.C00.N10248
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10248
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10248.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x7e5e2a9e5e061a1e20a0c,0x110021000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x4a759b24befa06174d78fc,0x110012000011,[.raw 2 0x35f7ff5 17 0x13b020533052c02200219021804110a0d]⟩,⟨2,0x8babd62d28b9bcbe4b6de,0x1021010000011,[.raw 2 0x1f77ff5 22 0x13f02012a012901280127012614214620141a01af11]⟩,⟨2,0x464d2aa62b5b8fbf9bb8b2,0x1012010000011,[.raw 2 0x1df7ff5 33 0x13f02283d283a0196374b356e346e3006261e211c1d101c021b101a7811039f1b]⟩,⟨2,0x51c3be76abf714b2818bc,0x1012010000111,[.raw 2 0x1df7fd5 10 0x138020c040137020b04]⟩,⟨2,0xe8032919e42eb5049da8,0x21010000111,[.raw 2 0x3f77fd5 25 0x13802053f053e053d053c0a3b0f37052d0820020f320c1415]⟩,⟨2,0x55f53405e471e30e1d250,0x120011000011,[.raw 2 0x37f5ff5 27 0x13b02553f053d0f330f312020041d0a1a081804141211040f3c17]⟩,⟨2,0x1c5625b0f40073f9fe61a4,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0x17c2e1b558248fad72e126,0x1001010200111,[.raw 2 0x1f77fd5 27 0x130020c04053f053e053d053c0a3b0f37052d0820020f0a0c1415]⟩,⟨2,0x16c8460338af9dbe5b66e0,0x1001021010011,[.raw 2 0x1f7ddf5 23 0x136020a3f053e05370a350a3405310620021802100f13]⟩,⟨2,0x2927605b272ce14699fb6,0x1010200111,[.raw 2 0x3f77fd5 25 0x13002053f053e053d053c0a3b0f37052d0820020f320c1415]⟩,⟨2,0x49a1532049d8f0ae06156,0x110020001111,[.raw 2 0x35fff55 21 0x13402053f053c05370535022002190418020d0a11]⟩,⟨2,0xfeb8700c2d3f8c5f59a10,0x1001210111000,[.raw 2 0x1f7757f 27 0x53f053e053d053c0a3b0f37052d0818020f0a0c14150133020b04]⟩,⟨2,0x8c56746ed33d72422284,0x1120101000011,[.raw 2 0x17ddff5 19 0x13c02053f053a053405320a23042006180a0f]⟩,⟨2,0x8b384d28150210c5f480a,0x100101111120,[.raw 2 0x37dd55f 29 0x463d143b14390a37012714240a210620021f1019121114035f19013f02]⟩,⟨2,0x24b4c6d6162d7f89a4f3e,0x1001100111102,[.raw 2 0x1f5f55f 8 0x131020204013b02]⟩,⟨2,0xa013eabcb459e310f980,0x110101200110,[.raw 2 0x35ddfd7 31 0x733f463d143c143a3c35373302273c232820061906130a11020e781b012d02]⟩,⟨2,0x71284cb862d7c6f879782,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0xd090bf19a20d1800f27c2,0x110101211000,[.raw 2 0x35ddd7f 27 0x53f053e053d053c0a3b0f37052d0820020f0a0c14150130020c04]⟩,⟨2,0x27060ad7e1bf97f06dfd6,0x11020001011,[.raw 2 0x3d7ff75 14 0x13f01370134060135020c020406]⟩,⟨2,0x20b8a0458f5596ed32a46,0x1101100111002,[.raw 2 0x175f57f 8 0x131020b04013902]⟩,⟨2,0x1d40999792c71819b012,0x1101100111020,[.raw 2 0x175f57f 12 0x13e013d0137020c08013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10248.length) := [(0x1d85c05e143530c1c1db38,13,13),(0x8b0df1591e4b3a63a45c,15,15),(0x25da549b8508d1429dbfc,15,16),(0x4adf44a2aa462d10bf380,16,22),(0x23a362e476bbbfa73c8500,16,26),(0xd20de7143353164798b60,16,33),(0x1adca041d76396f4691b90,16,52),(0x42ef07aceb1cfcc35b2030,17,17),(0x42fcb37d27d890e1608c94,17,19),(0x5f51c19ae8a6445132474,18,18),(0x3839fee2efbd41af483f4,18,19),(0x437cd46cdfb3e66cf55b8,19,19),(0x312aff8f3c4e3fc117784,21,25),(0x8085596125d7a28e46bec,21,51),(0xacbf515b2a8a2a2a043b8,21,54),(0x2b57420f973a802f403bc,22,31),(0x7c838a00b3ec21736e7c,22,33),(0x29f48348def1566b0114,23,51),(0x4615d7c2b318535f98f6,24,40),(0x43c12a1ab185575bc400,24,42),(0x1e71c6a2e67cc1a54ead40,25,25),(0x1d007f0f91f34e7dd82870,25,29),(0x14809f089ef9e78b7bef9c,26,26),(0x4ab57abee36ef5afaf0c5e,26,44),(0xae145db7d62b7928b2900,26,62),(0x1adca041d76396f4691b90,28,59),(0x1fe8cc0e9b9659c06bde4,29,30),(0x13f18d99280eed38a8b5c,29,42),(0x7f00aa0bf0e870847e6e,29,53),(0x979867695b253d8350cc,31,31),(0x1010ab2c24baf451c8d7d8,31,51),(0x4880fcd8174e989171448,31,56),(0x66f70f57128c3d34a67a0,32,32),(0x42a1fe40d66e89592d3d4,32,38),(0x1f0b8b6e23c61a81e800cc,33,33),(0x15ee71cafd25a590392f0,33,41),(0x1c6fa33b462308ac767518,34,38),(0xbd5dd851090f349204a0,34,39),(0x46c81af551ffa534703b0,35,41),(0x11e4f369c0a9c5ef577682,36,38),(0x3dfe76ccbbb75f7b38f54,36,40),(0xcd2337e2f42b033c4c738,36,42),(0x9803ab0586775b6131e14,38,53),(0xf2e5096372686f00922f9,38,55),(0x6cda53cda1795a414296d,38,59),(0x99f1b1d2f8a89ed8aeb81,38,60),(0x1fc7cefe991ede481f00e8,38,63),(0xc128d9fdbc284677f3ca,39,52),(0x757f95ec2f86db2f7aa66,39,59),(0x5160d49094aff5e8ef08a,40,45),(0x1d82d943237f11dd10024,40,55),(0xbf4984123b8bd22b65167,40,59),(0x6434a5a16936b7e4b3ce7,40,61),(0xb460b67e35d933997067c,40,63),(0x47634cd93e3942671574c,41,44),(0xd0437d100b9611450807c,41,45),(0x1b3ae80e2332383b039e3,41,49),(0xf6ea5275fd0087252f4ff,41,51),(0xc618c853c3ae6c996f667,41,52),(0x43236be478705aa5534a9,41,55),(0x13ed2dcc940a4fc32bac3,41,61),(0x6dd8cda665bda5b1997a7,42,51),(0x23de2e0324cd638f9eef9,42,52),(0x2f4cb350211acec00f727,42,53),(0x1954c3009267043b8f5b,42,54),(0x139b3f3627bb536f4f5b9,42,55),(0x49b3d2cefec1c00df4394,42,59),(0x14b4569afa9350c0495e13,42,61),(0x1ae631568dbe4f45476864,42,63)]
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
theorem conclusion : AffineWireTree.Solves t10248 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10248

namespace W113Vega13.C00.N10249
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10249
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10249.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xbbfe262f80eae698cab560,0x11012000011,[.raw 2 0x3d77ff5 8 0x13202013f020c04]⟩,⟨2,0x500cdb23930f6fc269b286,0x1011012000011,[.raw 2 0x1d77ff5 6 0x12b02013f02]⟩,⟨2,0x26c1623071e054acf937b4,0x1011010200011,[.raw 2 0x1d77ff5 8 0x12b022204013f02]⟩,⟨2,0xb8fd46841cf9cd39397ffa,0x110021000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x2259cc6435929b6e54a836,0x1010111102,[.raw 2 0x3f7755f 10 0x13f0138012d06013c02]⟩,⟨2,0x18ce56b5c4ccbd9ff19910,0x1210111100,[.raw 2 0x3f7755f 33 0x3c3b6e3701a0340187300128012636200a1f0a1e401d141901ce18039519013c02]⟩,⟨2,0x11296cb3fceed5bf6addea,0x1012010000111,[.raw 2 0x1df7fd5 12 0x138020c04013f013e013706]⟩,⟨2,0x3d8faec0e80e93d951334c,0x110010002111,[.raw 2 0x35f7fd5 8 0x134020137020c04]⟩,⟨2,0x59c0933ea1b817c39e546,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013702]⟩,⟨2,0x3487d06f27ce61691bfb42,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d02013f013c013806]⟩,⟨2,0x6297b4b04968ef318a554,0x1011010000211,[.raw 2 0x1d77ff5 8 0x138020c04013f02]⟩,⟨2,0x52b0746000d2551c408780,0x110101000112,[.raw 2 0x35ddfd7 10 0x13f013c013806012d02]⟩,⟨2,0x4ee1f1d2e66b191fee9f12,0x1110101000012,[.raw 2 0x15ddff7 10 0x13c02013f0138012d06]⟩,⟨2,0x238679a839736bf3cd92c,0x1100102111100,[.raw 2 0x17df55f 8 0x13f020c04013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10249.length) := [(0xb2f9dcb7e9a95f604b2e38,4,15),(0x1a15be5284b5cd31e37f212,13,59),(0xf490de12b32e13cf67fa8,13,61),(0x27cc53dadc9af9cecbb706,14,61),(0x108a4e46af4a231cd06f5c,14,62),(0x1ab86637c639550d89ebc4,15,15),(0x1002ea890a15770aef774cc,15,34),(0x852e5a0294ea09b62319ec,15,36),(0x26f1d1444cfce8ef1155f6c,15,44),(0x1ccfeaadbb99fbd9b2bc5ae,15,51),(0x45114b9e30d7e0b05a478c,17,17),(0x938e8eb8e0c085ea1bff14,17,60),(0x2ae5f6189e91aa3593d0da,17,61),(0x1206404476192830e7a8c2,18,55),(0x416b3bc9605b6d91d1bfb6,18,60),(0xadae7645cdfca9ed5d4736,19,62),(0x191d2fd76199f261f26bd8,20,24),(0x8a87a838e39ebe5c4fd748,20,54),(0xd8b108deb623e6aa9e3130,20,57),(0x61d3f2a9c5a138bd4c3d88,22,54),(0x1aff78b2615723cca4b664c,22,59),(0xe5ae6e971aacfdc6c882de,22,61),(0x15f1a35d61f5a261e59d9ec,23,44),(0x383db66bd6062ed8c4d832,23,51),(0x7ad256c97d0c6c549a4de2,23,55),(0x3963322d71cb5960236034,24,24),(0x64ef52a6dac70461e82bbe,24,44),(0x69bb2ae432aa3350817a42,24,49),(0x15ee0107639a78bcfdcc1b8,24,56),(0xc088b01a5d3e58b516438,25,32),(0x10162a3a7f2eb171401a806,25,58),(0x318825d9d260e51b61a4cec,26,34),(0x2eb2b68768596825a1f3ac4,26,35),(0xdb47d23c90620464cac47e,26,44),(0xfc76e2d2e6f94a658ccada,26,58),(0x498f15a3efd45c84d27a8,27,56),(0x63ff182450731fa750a896,27,62),(0xf087305ce24393a6922fba,28,59),(0x937fb7d1e0240c9c5e69d4,28,61),(0xa13831267cb1267edae34,29,29),(0x10b509605bcf616ca6f9dde,29,53),(0x18b2d272b9975b22d768b8,30,35),(0x63933908ddbc3aff2546aa,30,59),(0xdbf92ccd983c57f8ab4cf4,31,35),(0x1b00095cac68ba66ac1794,31,44),(0x2ab5c64ea850e462c03cdc,31,51),(0x1e834edf33fdc853e54f08a,31,56),(0x6d274a4a5e83c0a3b8991c,32,32),(0xc51a2f6855d060a75cc998,32,36),(0x306e441fc62b642dd35e5c,32,45),(0x317a3a172b01a96c4fefea,32,59),(0x8c3056afc61d0b7ba2bec6,32,61),(0x22f1a0f202c17e6e4d71ac,33,44),(0x1577e0e987271dc7a162ed0,33,58),(0x401e8c792f36b51df68abe,33,59),(0xfaea16ab2aea31bf0b6d8e,33,60),(0x7f918bbd628dd759fc4006,33,61),(0x74c8f680f66ece5bf1ade2,34,38),(0xcb42e6214031b91c93366,34,40),(0x99bc8d19f63fd6e459f72,34,41),(0x2174117504554f65d1edd2,35,40),(0x2adce76cfe592a97473838,36,41),(0x18633c6f2c5f354f949086,38,55),(0x230fb1ff580966d7c2a81,38,61),(0xc4398240ebfaefbabf600,39,48),(0x1b265b14659730191bfee9,39,59),(0xebff8c830039adc6fd762,39,61),(0x2b1b2f50861919a04bdf9,40,51),(0x1378a1656348ac5956fb17,40,55),(0x313d6257ffe11a6b1fe0cf,40,59),(0xcc613c0b855df887286d1,41,49),(0x2627c887b71f0ddba17e93,41,56),(0x87b18ad0b1c7acf83b080,42,51),(0x5c6f7e809430acb729349,42,60),(0xb70ba087efe6d4fc39abbe,44,54),(0x19141ff4790a4f66052a5b,53,56),(0x12db8a5caeb38cdb8ffeae,53,62),(0xd999b88e9fcd35a32c3b79,57,57)]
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
theorem conclusion : AffineWireTree.Solves t10249 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10249

namespace W113Vega13.C00.N10250
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10250
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10250.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x247c103e655e640f008e6,0x11012000011,[.raw 2 0x3d77ff5 10 0x13202013e020c020b06]⟩,⟨2,0x53bc1312a1ef015c0ca2,0x110012000011,[.raw 2 0x35f7ff5 17 0x13b020533052c02200219021804110a0d]⟩,⟨2,0x2f9d82770f3c8d8f10116,0x110021000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x3be1f64c346ddbdcc9e0,0x110011000021,[.raw 2 0x35f5ffd 12 0x13b02013d01380137040c08]⟩,⟨2,0x2aab4d3a65a4014cc674,0x1010111102,[.raw 2 0x3f7755f 12 0x13e0138012d020b08013c02]⟩,⟨2,0x17511d73da5277b2849b2,0x1110101000012,[.raw 2 0x15ddff7 12 0x13c02013e0138012d020b08]⟩,⟨2,0x14150a71b2578c299d07a,0x110010002111,[.raw 2 0x35f7fd5 8 0x134020137020c04]⟩,⟨2,0x105c6f02b33e8e05e352,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020137020c04]⟩,⟨2,0x529f80c45189e559c92e,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013702]⟩,⟨2,0xe5c57234f2643a6314f2,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x7973a9d008d6166e650a,0x11010000211,[.raw 2 0x3d77ff5 10 0x13802013e020c020b06]⟩,⟨2,0x3aaddd2a8ac0870ae30c,0x1011010000211,[.raw 2 0x1d77ff5 10 0x138020c04013e020b04]⟩,⟨2,0x7f4d5e7ca3566a02f3ca,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204013e020b04]⟩,⟨2,0xf310c689020b268959b2,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0x19f6537ed0ba3b0adb412,0x111002010011,[.raw 2 0x357fdf5 12 0x13a02013e0135012c020c08]⟩,⟨2,0xf3317179aba814e601bc,0x100102111100,[.raw 2 0x37df55f 8 0x13e020b04012b02]⟩,⟨2,0x18a101611ce07575002e,0x1012111100,[.raw 2 0x3f7755f 21 0xa3e0f3b053a0538052c0a23061804110a11013c02]⟩,⟨2,0x221f492909b589a894ce,0x1000112101100,[.raw 2 0x1fd775f 12 0x13e0135012c020c08013a02]⟩,⟨2,0x43a1ce721b3cd460f88,0x1100100111120,[.raw 2 0x17df55f 8 0x13d020c04013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10250.length) := [(0x19a15ff5b0d5e5178a32,13,52),(0xbec9d8f8902dd9f831e4,15,15),(0x3a0c494b11dc09b5436e8,15,34),(0x20c43116ea94ee76be828,15,44),(0xea89b928277575450804,15,49),(0x45bc733bc7a4ddfa4b14a,15,51),(0xae6c4af682faf10e191c,15,52),(0x24c1837415ba33c7c09b0,16,35),(0x1d214fb5a845b312e45c,17,17),(0xe9fed11c8de74c9767ae,17,60),(0x1e58384a6f978597f908e,17,61),(0x4f9cc8fc9b5f165873e22,18,58),(0x8e2cec9704b58385210,18,61),(0x216d138667c95f3179fd0,20,24),(0x14efe0dfabf9fb333f540,20,51),(0x512c57fdbac6a847dd42,20,57),(0xc6405944fc81a716b69a,22,57),(0x5ddd03548f48833d182d8,22,59),(0x3f1a2e212518ea6e5193e,22,61),(0x20ebd20836dfbd12501c8,23,44),(0x137b1ad96a26a11713d6c,24,24),(0x39167e86fe7bf16676be8,24,49),(0x1a2ea2fdb9d3782abf0fe,24,51),(0x3d63f08dddc4fc665326c,24,56),(0x2259d937ea99f238c0f9e,25,56),(0x6309ed59af7b8b529f5d0,26,34),(0xcf258a8639c0b3b58c064,26,35),(0x378cb44e5d523a096db5a,26,44),(0x711951349523136d61f0,26,56),(0x2ca03a4458bf8fa475264,27,56),(0xa0de81d7de9b7ce115de,28,59),(0xfaf65230cb2c85564504,28,62),(0x4792f53295d76831922f8,29,53),(0x139c9a273378c623d2fc6,29,54),(0x24b8f7b4580d665860f4c,30,35),(0x272c749c30f9b3603b7ac,30,59),(0x3b5d89fc5c694dbe60194,31,35),(0x385bc9452811d4af47526,31,44),(0x10cdfd55de16ac2dae06,31,51),(0x596463dd71cb6db56faf4,31,56),(0x3b4c52d4539d2407490,32,52),(0x4236d7b9ab1f0a04c426,32,59),(0x1dcf89e6d6872a0ec7cba,32,61),(0x3afdb95fe8a85dc020e58,32,62),(0x25078249339753acdbe58,33,52),(0x4a5577100d015fd79c592,33,59),(0x5706868325d1f37fb131a,33,60),(0x513a74d31c5cfdae03e82,33,61),(0x12901057500c51e95d9ba,34,38),(0xc4878c9935613efc3f14,34,40),(0x53e48790032415a5e4a2,36,40),(0x16fd4d59fe3d359444b2,38,49),(0xacfbf2dae44158219e93,38,59),(0x6176a2a231267fd6ec2c,38,60),(0x805def3236f9f9335920,38,62),(0x140fcc6884281fc7a2d,39,48),(0x282a0a26422997a0e74c,39,53),(0xe37b1424d4559f3b68,39,61),(0x25deca7f00bb78ab09cd,39,62),(0x5a5e1b595340aa428a48,40,44),(0x6b6989e0dbd76999a3a3,40,59),(0xb01bf216ca7d9fb3d1e4,40,62),(0x65eda419e25402618512,41,44),(0x7981cdb2d8175a3fd38d,41,49),(0x10224944ae4da5749c86,41,51),(0x8914903073171bbef8e2,41,56),(0x111002ab0093cbd18b16b,41,59),(0x3a97ae7ffcdeaec70b9f,41,62),(0x19045b93b7124b0c7584,42,51),(0x9443b0868af1c18f42aa,42,60),(0x6a7ead440610bb8a3f5c,42,61),(0x194001347056673a5bb,42,62),(0x489437161b83bec7185e8,56,57)]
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
theorem conclusion : AffineWireTree.Solves t10250 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10250

namespace W113Vega13.C00.N10251
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10251
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10251.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x85789,0x12011000011,[.raw 2 0x3df5ff5 8 0x13202013b020b04]⟩,⟨2,47648,0x1001210101100,[.raw 2 0x1f7775f 12 0x13b0135012c06013a022404]⟩,⟨2,66133,0x1002110101100,[.raw 2 0x1fd775f 10 0x13b0135012c06013a02]⟩,⟨2,0x3500b,0x110010002111,[.raw 2 0x35f7fd5 8 0x134020137020c04]⟩,⟨2,31892,0x112001010011,[.raw 2 0x35fddf5 10 0x13a02013b0135012c06]⟩,⟨2,50948,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,39583,0x110201010011,[.raw 2 0x35fddf5 12 0x13a022404013b0135012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10251.length) := [(8560,0,0),(17085,0,1),(17108,0,2),(17212,0,3),(17047,0,4),(17064,0,5),(17082,0,6),(16954,0,7),(17119,0,8),(17122,0,9),(16941,0,10),(17139,0,11),(17148,0,12),(8529,1,1),(17099,1,2),(17181,1,3),(17074,1,4),(17082,1,5),(17096,1,6),(16961,1,7),(17114,1,8),(17119,1,9),(16950,1,10),(0x3e6520,1,11),(0x465e3b,1,12),(0x8168f,1,34),(0x6b53e,1,49),(0x253619,1,52),(0x1546c4,1,53),(0xff11a,1,56),(0x240db3,1,59),(8582,2,2),(17094,2,3),(17171,2,4),(17026,2,5),(16994,2,6),(17122,2,7),(17048,2,8),(17129,2,9),(16855,2,10),(17085,2,11),(17005,2,12),(0xec238,2,52),(8642,3,3),(17007,3,4),(17052,3,5),(17124,3,6),(16868,3,7),(17098,3,8),(17115,3,9),(16875,3,10),(17189,3,11),(17187,3,12),(8635,4,4),(17005,4,5),(16869,4,6),(17303,4,7),(17033,4,8),(17136,4,9),(16890,4,10),(17012,4,11),(16911,4,12),(0x7b2c7,4,48),(0x9bff6,4,52),(8555,5,5),(17118,5,6),(17035,5,7),(17063,5,8),(17033,5,9),(17163,5,10),(17043,5,11),(17112,5,12),(8628,6,6),(16794,6,7),(17109,6,8),(16988,6,9),(17279,6,10),(17131,6,11),(17204,6,12),(8765,7,7),(17003,7,8),(17115,7,9),(17023,7,10),(16899,7,11),(16853,7,12),(8534,8,8),(17072,8,9),(17059,8,10),(17095,8,11),(17108,8,12),(8563,9,9),(16898,9,10),(17078,9,11),(17047,9,12),(8800,10,10),(16978,10,11),(17126,10,12),(8590,11,11),(17139,11,12),(0x1de7e9,11,52),(0x9d272,11,54),(8611,12,12),(0x104ce9,12,19),(0x5a49a5,12,35),(0x2d0005,12,52),(0x104f5e,12,53),(0x1f9fa3,12,54),(0x14d290,12,55),(0x74d6f,13,35),(0x649cc,13,51),(0x7d303,15,36),(0x7cb96,15,44),(0x2c32e,15,48),(0x35e90,15,54),(0x301e7,16,54),(67068,19,58),(0x150998,25,34),(0x2aa1d,25,58),(0x5cdad,29,35),(32036,29,36),(0x4d059,29,58),(0x246438,32,35),(0x24bc58,32,36),(0x4f9ff,32,44),(0x1a8f9,32,54),(0x2a3120,34,36),(0x53bd8d,34,44),(0x9aa8c,34,48),(0x471a19,34,52),(0x4d41e4,34,53),(0x1aac53,34,54),(0x1475e9,34,55),(0x115f8a,35,44),(0x7a26c,35,47),(0x224524,35,51),(0x11f6ed,35,56),(0x26cebd,35,58),(0x10b0bf,36,36),(17648,36,40),(0x2e2990,36,44),(0x2f860,36,45),(0x53eea,36,49),(0x2fdff0,36,51),(0x17cbb0,36,52),(0x259ccf,36,56),(0x3216e6,36,58),(20982,40,44),(0xe28f0,44,44),(0xbbd0c,44,50),(0x2e4234,44,57),(0x2170d,44,58),(0x1189d6,47,51),(39292,47,52),(39543,48,58),(0x30233,48,59),(0x4f7c5,50,51),(0x33f96,50,56),(0x1ad777,50,58),(0x7997e,51,53),(0x975d7,51,58),(0x878cf,52,53),(0x5719d,52,54),(0x133cc1,52,58),(0x5aaff,52,59),(0x11c85b,53,59),(0xb386c,54,59),(0x2030b,55,56),(0x19449,55,59),(0x82578,57,57),(0x42429,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1657,![17,14,13,26,4,-8,-5,-16,3,12,-40,16,5]),(95966,![4,1,-3,-3,2,0,-2,0,0,-1,0,3,0]),(617,![6,5,-12,13,-29,8,28,-40,6,-9,22,12,23])]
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
theorem conclusion : AffineWireTree.Solves t10251 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10251

namespace W113Vega13.C00.N10252
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10252
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10252.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x17ce6a623a2d75514f84,0x11021000011,[.raw 2 0x3d7dff5 10 0x13202013a020b020406]⟩,⟨2,0x68d16cf159207ab5662,0x111021000011,[.raw 2 0x357dff5 10 0x132020b04013a020404]⟩,⟨2,0x32dc76b806547bd44a86,0x1000120101100,[.raw 2 0x1fdf75f 31 0x13a024b37193501e13419323230012904261e20461d321914185a0d02c519]⟩,⟨2,0x18d88a27b8139901ba0,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a0204040132020b04]⟩,⟨2,0x1e0d84be6b7722e0e64c,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x1fca604b5b72902072d8,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x9c04580e181963987ec,0x1012010000111,[.raw 2 0x1df7fd5 10 0x138020c040137020b04]⟩,⟨2,0xe8c979623b5ca894c86,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020137020c04]⟩,⟨2,0xf58b6aaf5a0490008b8,0x1110010002111,[.raw 2 0x15f7fd5 8 0x134020c04013702]⟩,⟨2,0xf21df25ffd698d699e0,0x110010002111,[.raw 2 0x35f7fd5 8 0x134020137020c04]⟩,⟨2,0xb75dc187c68764e90,0x12010000111,[.raw 2 0x3df7fd5 10 0x138020137020c020b06]⟩,⟨2,0x10027cf27b0ea9309e18,0x111021010011,[.raw 2 0x357ddf5 31 0x4b37193501e13419323230012904261e20461d321914185a0d02c519013a02]⟩,⟨2,0xaad97fb94d8e2e6a2f8,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10252.length) := [(0xdf7658385226a91d8f40,1,17),(0x2baa9698a23db20cb218,1,22),(0x294297651e7115545a8,1,38),(0x5f2887a0ec05809efa8,1,42),(0x17b48b25b26cf7cda120,13,17),(0x22481319b7642d916718,13,33),(0xfff01d496f8bf5fbebac,13,35),(0x86c5e477b99b31897ae,13,44),(0xf29c28005e2a4cd2aaa,13,51),(0x2086445dfbba23873c60,14,35),(0x50193ba72808b5ffa9f6,14,54),(0xda128b8f27a9c026f4,15,33),(0x4e2f5aa83915523304c,15,49),(0x2328ca09aa62b996a88,15,52),(0x243a337fc4623ee907f2,15,58),(0x2e2dad0d954800fdf68,16,17),(0x387bb37aebb729a66b8,16,26),(0x465063f2a34a90804e3e,16,52),(0xe29ece0bca2231f3038,17,17),(0x8460b80b9f8fe6e801c,17,24),(0x2187913b0ccbd80dbad0,17,29),(0xfefdd1143c798feda30,17,47),(0xae136b02bb837468ffa,17,56),(0x2e67f5a431a2c6ead4c,18,36),(0xd78835c51c6317bcb3c,19,29),(0x3dc1a0436f1b361e4bac,19,34),(0x7d2356b2f49faf261b26,20,58),(0xe33d09c7a13a1dbdd54,21,35),(0xfa853dba044bb534f6c,22,33),(0x1bc624af5b3693eca088,22,52),(0x77ab6761d559967290,22,54),(0x27d5caacb4aa02681624,23,35),(0x4de47e05d1d6b2a0648,24,24),(0x76bcd6d18bc648a840,24,48),(0x2ffb5568adf8d954f06,24,56),(0xdedf1c6b3a22e399bac,24,58),(0x56aaba742e0076333626,25,44),(0x228424cfa9818185bc8,25,55),(0xc5b8eae3c39c9443764,26,26),(0x7eb0cde7ca1d5cf2b38,26,34),(0xbc5a53a45dcd98e32038,26,35),(0x2306760d4b4ee31e32da,26,56),(0x1d262486158abae6fd50,29,29),(0x93583971d30780f6f8,29,33),(0x22b3374adff63e8e0244,29,48),(0x27a54f94f5943b17f8f6,31,44),(0x9d86a3a8c39d1c35ba4,32,33),(0x80ae693e455cad37084,33,33),(0xc8f422580c8d44512b2c,33,35),(0x11263d9a69f9ebc3f312,33,44),(0x4b3746bde0c6010f69c6,33,52),(0x122b14a3eb5c11357df2,35,38),(0x11867e900f509b332306,35,39),(0xe6b8cd6c20051cfe0fc,35,40),(0x192f42357ea01d7eb832,35,41),(0x15e9d5ebfb9799c24c472,36,49),(0x45436667d978ed08462,38,51),(0x32f569f1d876df64c55,38,58),(0x290d01c63e91abd4f98,39,54),(0x31503147f41575f6f8,39,55),(0x2bef5af72fef6d11d1,39,56),(0x16b4fc56b8e512881c0,39,57),(0x47f30a0d1bad77509af,40,44),(0x2a5c2c033cc90d664e0,40,54),(0x4550896ba653aca1c3f,40,55),(0x3f83824271c27dce4e9,40,58),(0x6f0374d15bf515a3d35,41,51),(0xdbc2ea26c8e01cbdb8a,41,52),(0x1eb241b0dcb5c1835d3,41,55),(0x314aaa13b8ff18b4b68,41,58),(0x26f1a23d65f9bd053df8,44,57),(0xe99f7d5448ac551ed714,47,51),(0x79a74a82a1a4ba691c0e,47,56),(0x152fcf4b165953af6663,48,48),(0x118af5ee022c82c65625,48,56),(0x162e0408a144613e35a9,51,56),(0x72df7564cc61d7cb903,53,55),(0x6ee8329b49e227fb2e8f,55,55)]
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
theorem conclusion : AffineWireTree.Solves t10252 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10252

namespace W113Vega13.C00.N10253
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10253
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10253.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x1c03d8946b8eab3d094,0x12011000011,[.raw 2 0x3df5ff5 8 0x132020139020204]⟩,⟨2,0xe8d1c2427ff0271480,0x110120101100,[.raw 2 0x35df75f 23 0xa390a3814350534142c0a240a220820020f1913013602]⟩,⟨2,0x9c4495cdc2051c2c26,0x1001021010011,[.raw 2 0x1f7ddf5 23 0x136020a390a3814350534142c0a240a220820020f1913]⟩,⟨2,0x96d96271c54bb54e72,0x110010002111,[.raw 2 0x35f7fd5 8 0x134020137020c04]⟩,⟨2,0x38023cd42a839c6df2,0x1012010000111,[.raw 2 0x1df7fd5 10 0x138020c040137020b04]⟩,⟨2,0x725286829db78e7b86,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x1fbf43895d216bea84,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10253.length) := [(0x2ce450e47b6b1ac59d0,1,14),(0xab0d77da2b216a7370,1,17),(0xf9e3172feb2fb79578,12,26),(0x62a20126e53733ff38,12,29),(0x99002d8651017edf34,12,33),(0x1a35ecdc246b278ddae,12,54),(0x49aa8c88c096372968,13,13),(0x30f6739dd754267b2c,13,29),(0xaf5eba0d54a43c7ed0,13,56),(0x9a177b3c2d54c85240,14,51),(0xbe0e3606fd04ddf904,14,54),(0x70980230be3b93d020,15,36),(0x317d05cd0ba9c51eebe,15,44),(0x1f6d2986b11c9af416,15,52),(0xb0f22036bc9303eb9c,16,24),(0x561c6eba5d4d9b1edc,16,48),(0x299accaa582897fc7f8,16,52),(0x1110618697e0b3b0e0c,16,53),(0x94fe8e3f65077a512a,16,57),(0x6d436431cf7da60374,17,17),(0x1370cf9f33ab5fc47e4,17,54),(0x132d564957237cc1eea,17,57),(0x241dc57d6412b94b834,19,57),(0x1662ede8eabe8a6b1b0,22,36),(0x3a9451b3a5a87824b4,22,52),(0x20f272ea85b07167120,23,35),(0x19b27931fa77ba9cb4,24,26),(0x194b054cdaa42925018,24,36),(0x1a4c4a922817c46529c,24,48),(0x3a7c36674fb1ff9b2f8,25,35),(0x221a9a1f318aa5b23a2,25,44),(0x315d27f07b08255b7c6,25,51),(0x20bcee1d9d14fdb4c8,26,26),(0x281a9c7a2cbe6c0595a,26,54),(0x15dd70563f2d99695b8,26,57),(0x2d86572234530413fc,27,51),(0x511662be9617509a98,28,52),(0xbe4ba72496be2078,29,40),(0x60ff15e60cdc01ec7c,29,44),(0x11f6a772025a20de32a,29,45),(0x1b433d80f025ec7868,29,52),(0x22944f129aecce4b348,30,35),(0x127921f2e612c28e28c,30,51),(0x1effb0fed8f51099f14,31,35),(0xe597f877340cf70cf0,31,51),(0xe390add026f470f5f4,31,56),(0x41ffbf5d930c2f955b0,31,57),(0x7bb501e10bcc8972b8,32,50),(0x3266ae3f9b20b73d35c,32,54),(0xbdddc14721779636e6,32,55),(0x2503a1e08627ccac092,33,51),(0x201dddeade4413d9f8a,33,52),(0x3683f1709711de034,35,39),(0x518bcf5e6356b45cd9a,35,54),(0x869086dc4078e6151c,35,55),(0x6f93b2a4e1fa4e2994,36,40),(0x27f8beb4c2d799c304,36,41),(0x1635ba337e0fc9c08ec,36,48),(0x380551f74c7b5188aa,36,49),(0x1c9f6d2891036ac4f8,38,51),(0xdfebc1ec622643b2f,39,51),(0x1c15b583bcddb06a99,39,57),(0x174cadc42ba74eea4e,40,56),(0x65e65fd27fbe7de26,41,44),(0x1e291e4fe754ffd93a,41,51),(0xcd0f6951ad79e77ea,41,56),(0x16f655414cecbfd3d3,42,51),(0x3c38e964f3f95a26c9,42,52),(0x136767c5c74693193e,42,56),(0x25cbdc92c5c72d4e44c,44,44),(0x51c1f812f6ccabdaa3d,44,50),(0x20a5fbb468c30e8084e,44,55),(0x122835c9387ff3b1262,45,55),(0x5b8aa7b87564b49caed,47,51),(0xcf45f6a029988f0723,48,48),(0xdf0a5dddaf73867502,48,52),(0xd3e91e8267d808f194,48,57),(0x1e8656a260c02273bf0,49,52),(0xd74714d1e94203cd26,49,54),(0xa83b6e8160e24b0557,50,50),(0x25d905aa9a09fb2b649,52,52),(0x3ab22adf50422ea07e1,53,56),(0x8da859823639c37d22c,53,57),(0x179e1599bbcaf3ad816,54,56)]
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
theorem conclusion : AffineWireTree.Solves t10253 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10253

namespace W113Vega13.C00.N10254
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10254
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10254.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 4 → CachedRows.Data := ![⟨2,0xacabe,0x11012000011,[.raw 2 0x3d77ff5 8 0x132020138020204]⟩,⟨2,0x23477,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x1c462,0x110010002111,[.raw 2 0x35f7fd5 8 0x134020137020c04]⟩,⟨2,32425,0x1100102111100,[.raw 2 0x17df55f 8 0x138020204013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10254.length) := [(8855,0,0),(17707,0,1),(17798,0,2),(17774,0,3),(17619,0,4),(17638,0,5),(17598,0,6),(17348,0,7),(17632,0,8),(17711,0,9),(17466,0,10),(17767,0,11),(17689,0,12),(8864,1,1),(17811,1,2),(17842,1,3),(17687,1,4),(17682,1,5),(17607,1,6),(17301,1,7),(17586,1,8),(17658,1,9),(17493,1,10),(17722,1,11),(17688,1,12),(0x288f1,1,14),(0xd2ab0,1,15),(0x35908,1,45),(0x7903f,1,50),(8925,2,2),(17800,2,3),(17616,2,4),(17566,2,5),(17582,2,6),(17280,2,7),(17577,2,8),(17758,2,9),(17382,2,10),(17801,2,11),(17695,2,12),(0x97beb,2,56),(8972,3,3),(17786,3,4),(17614,3,5),(17670,3,6),(17194,3,7),(17449,3,8),(17592,3,9),(17544,3,10),(17645,3,11),(17653,3,12),(0x4e7866,3,34),(8916,4,4),(17667,4,5),(17730,4,6),(17456,4,7),(17494,4,8),(17509,4,9),(17699,4,10),(17508,4,11),(17629,4,12),(0x20ad60,4,34),(0x316eeb,4,51),(8809,5,5),(17674,5,6),(17585,5,7),(17572,5,8),(17578,5,9),(17677,5,10),(17568,5,11),(17596,5,12),(8842,6,6),(17577,6,7),(17588,6,8),(17580,6,9),(17669,6,10),(17570,6,11),(17638,6,12),(9212,7,7),(17720,7,8),(17493,7,9),(17982,7,10),(17353,7,11),(17447,7,12),(8855,8,8),(17718,8,9),(17569,8,10),(17696,8,11),(17637,8,12),(8919,9,9),(17368,9,10),(17825,9,11),(17734,9,12),(8962,10,10),(17347,10,11),(17499,10,12),(0x3330f4,10,52),(0xb6f53,10,56),(8930,11,11),(17726,11,12),(0xa289a,11,29),(0x11a086,11,54),(0x2c86e5,12,12),(6488,12,33),(0x31834,12,49),(0x3765c0,12,51),(0x2c16c2,12,56),(0x150f82,13,34),(0x4abca,13,51),(0x6de8a,13,52),(0x47034,14,54),(0x25926,14,56),(0x10b419,15,34),(29170,15,44),(0x71e2f,15,51),(0x1fcf2,15,52),(0x1a26a,16,51),(18507,24,29),(0x68900,24,44),(0x90823,24,48),(0x8ba37,24,54),(0xd85c8,24,56),(0x3e9e7,25,34),(0x26ba9,25,52),(31099,26,34),(0x192f6d,29,36),(0xa1285,29,48),(71662,29,49),(45801,29,52),(0x7425f,29,53),(0x14e6ac,29,54),(0x8c88f,29,56),(0x40e77,32,36),(0x50d7d,32,56),(0x348f6e,34,35),(87012,34,38),(7375,34,39),(0x41547d,34,44),(0x185339,34,45),(0xb7de7,34,52),(0x63dbc,34,56),(0xc6a0a,35,35),(0xe5f5c,35,36),(0x26e24,35,44),(0x2dd409,35,51),(0x3da7c5,35,54),(0x3cf7aa,35,56),(0x337f54,36,44),(0x14f7ab,36,48),(0x189fd3,36,50),(0x211a6c,36,51),(0x9994e,36,52),(80678,38,54),(3333,41,52),(38266,43,52),(0x31520,44,45),(0xebd1c,44,50),(0x22bb6a,44,52),(0x2364b4,44,53),(0x3e6a16,44,54),(0xd011d,44,55),(98571,44,56),(0x4da63,45,52),(0x26d65,45,54),(0x2804d,45,56),(0x94137,47,48),(0x1369de,48,48),(0x14298d,48,53),(0x2f0dc,48,54),(0x2de4a,49,56),(0xff2a2,50,52),(0xe77f3,50,54),(0x3f3aa,50,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5de13,![1,2,2,2,1,0,0,-4,0,1,-2,2,1]),(193,![15,16,21,20,5,0,0,-40,-3,12,-23,16,11]),(2050,![1,-1,1,-3,-4,-1,-1,2,3,3,-3,3,1]),(234,![5,-9,9,-34,-40,-15,-15,18,27,33,-26,32,5])]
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
theorem conclusion : AffineWireTree.Solves t10254 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10254

namespace W113Vega13.C00.N10257
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10257
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10257.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3f3b3,0x21011000011,[.raw 2 0x3f75ff5 10 0x132020136020c020406]⟩,⟨2,55747,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020136020404]⟩,⟨2,0x1ad78,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224040132020b04]⟩,⟨2,28568,0x1100120111100,[.raw 2 0x17df55f 10 0x1370224020b06013202]⟩,⟨2,47000,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,2326,0x120100101100,[.raw 2 0x37df75f 17 0x136020533052c022002190218040d0a0d]⟩,⟨2,8426,0x110100201100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩,⟨2,0x1dbaf,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x28b7b,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,55983,0x110101000211,[.raw 2 0x35ddff5 8 0x133020b04013702]⟩,⟨2,0x20813,0x10010201100,[.raw 2 0x3df7f5f 22 0x13802012a032901271421141a32130a120a1101af11]⟩,⟨2,11319,0x1020010101100,[.raw 2 0x1ff775f 24 0x138020c04012a01290128012701261421461d141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10257.length) := [(2804,0,0),(5337,0,1),(4160,0,2),(5069,0,3),(3912,0,4),(2864,0,5),(3107,0,6),(4403,0,7),(3988,0,8),(2726,0,9),(5239,0,10),(4047,0,11),(4013,0,12),(2579,1,1),(4138,1,2),(4563,1,3),(3484,1,4),(2837,1,5),(0x102949,1,6),(4644,1,7),(3996,1,8),(3556,1,9),(5005,1,10),(3906,1,11),(0x31053,1,12),(0x1aa2f,1,13),(0x7c17f,1,17),(0x7038d,1,25),(0x6326c,1,33),(0x8b330,1,36),(0x10bfd3,1,45),(0x14786b,1,46),(0x2e3ea,1,51),(0x34bfd5,1,55),(2783,2,2),(2280,2,3),(3396,2,4),(3797,2,5),(3463,2,6),(5291,2,7),(3698,2,8),(4882,2,9),(3662,2,10),(3861,2,11),(4349,2,12),(3202,3,3),(4795,3,4),(4090,3,5),(4578,3,6),(3139,3,7),(3981,3,8),(3351,3,9),(4648,3,10),(0x19bd98,3,11),(4056,3,12),(0xba84f,3,19),(0x1d63e7,3,54),(2753,4,4),(5551,4,5),(3609,4,6),(4189,4,7),(3822,4,8),(3624,4,9),(3144,4,10),(4141,4,11),(4179,4,12),(3296,5,5),(4268,5,6),(4241,5,7),(3281,5,8),(4685,5,9),(2280,5,10),(4412,5,11),(4309,5,12),(3062,6,6),(2314,6,7),(4529,6,8),(5229,6,9),(4693,6,10),(4324,6,11),(3596,6,12),(0xc6e14,6,54),(3102,7,7),(3577,7,8),(3587,7,9),(3312,7,10),(4026,7,11),(4393,7,12),(2719,8,8),(4076,8,9),(4752,8,10),(3753,8,11),(4091,8,12),(2548,9,9),(3956,9,10),(4503,9,11),(3944,9,12),(2799,10,10),(3975,10,11),(4096,10,12),(2044,11,11),(0x1b4311,11,12),(53687,11,17),(0x31d00,11,51),(0xfd8eb,11,52),(0xd2151,11,56),(1915,12,12),(56550,12,13),(0x116f25,12,25),(61119,12,29),(39922,12,33),(0x69632d,12,36),(0x8b56d,12,46),(0x3d225,12,47),(0x3ed8ac,12,52),(0x1a1e9,13,17),(0x529fa,13,44),(72808,13,48),(45207,17,25),(0xd2d28,17,36),(0x60b3b,17,44),(39296,19,25),(0x24ff3,19,53),(9914,24,52),(0x628e8,25,44),(0x27945,25,54),(0x11178a,29,36),(0x25feb,29,51),(0x73ae5,29,52),(0x4284b,29,53),(48644,33,36),(0x3cebe,34,56),(0x54ad6,36,47),(0x61d8a,36,51),(0xa53fb,36,52),(0x34a5f6,36,54),(0x1677dd,36,55),(0x1fc584,36,56),(76019,44,44),(0x7d410,44,50),(0xc99f8,44,52),(66618,44,53),(0x502ab,44,55),(0x14c65c,44,56),(0x76096,45,56),(0x16b1f0,46,54),(0x3c5b0,47,48),(0x46335,47,51),(0x8b1fc,47,52),(0xaecd3,47,54),(0x76b5f,48,52),(4451,48,53),(0x3299d,49,53),(0x30f93,52,53),(0x20c73f,54,55),(0x50805,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1093,![0,0,20,-28,-40,-18,-2,14,26,33,-18,3,0]),(982,![34,-5,-39,3,4,5,-3,18,-33,40,-23,-21,2]),(394,![40,34,3,14,-18,-40,-25,18,-4,-22,27,-6,-5]),(1009,![12,-2,-28,27,40,19,-30,12,5,-36,-15,-5,6]),(363,![5,-3,40,-39,4,4,-35,28,-12,-7,-15,-5,10]),(57029,![1,0,3,0,1,-2,0,-3,2,-4,2,1,2]),(326,![1,-5,6,13,-16,-11,-24,8,4,-9,24,-18,-40]),(513,![20,-1,-25,40,19,17,16,-31,-33,-3,4,9,-1]),(869,![5,0,-7,6,-12,-35,18,-39,40,-14,39,-7,-1]),(0x24923,![2,3,-1,-3,-2,-1,3,-1,-2,4,0,0,-2])]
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
theorem conclusion : AffineWireTree.Solves t10257 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10257

namespace W113Vega13.C00.N10258
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10258
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10258.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xcb42d8df4f6ba,0x12011000011,[.raw 2 0x3df5ff5 10 0x1320201380137013606]⟩,⟨2,0x42a5870a93bec,0x21011000011,[.raw 2 0x3f75ff5 10 0x132020136020c020406]⟩,⟨2,0x332ca36432adc,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224040132020b04]⟩,⟨2,0x43ef4f174ca44,0x1001010111200,[.raw 2 0x1f7757f 13 0x13702013801360133012e0209]⟩,⟨2,0x23fe19ce3c312,0x10110201100,[.raw 2 0x3dd7f5f 14 0x137013601320224080138022304]⟩,⟨2,0xe7f9fd6287a,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020136020404]⟩,⟨2,0x1005bbedd3528,0x1100120111100,[.raw 2 0x17df55f 10 0x1370224020b06013202]⟩,⟨2,0x60d09e9e2238e,0x110101000112,[.raw 2 0x35ddfd7 13 0x13801360133012e0209012d02]⟩,⟨2,0x33128e95b7b0c,0x120100101100,[.raw 2 0x37df75f 17 0x136020533052c022002190218040d0a0d]⟩,⟨2,0x4a9dc02ff35f0,0x110100201100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩,⟨2,0x4f2ff77876834,0x1001010111002,[.raw 2 0x1f7757f 13 0x12d02013801360133012e0209]⟩,⟨2,0x1525aa56a3a10,0x110101000211,[.raw 2 0x35ddff5 13 0x13801360133012e0209013702]⟩,⟨2,0x2e3624e0c66a6,0x10210101100,[.raw 2 0x3df775f 12 0x13701360132022408013802]⟩,⟨2,0x118fde7c1ed9e,0x110121000011,[.raw 2 0x35ddff5 10 0x1320224020b06013702]⟩,⟨2,0x14d6e6b3c292,0x112101000011,[.raw 2 0x35ddff5 10 0x1380136013206013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10258.length) := [(0x2502dca3e901f4,1,17),(0xba4a48857af08,1,25),(0xdb9939339a3e4,1,26),(0xf98452fde9538,1,33),(0x186edf4d3eda42,1,45),(0x10cb117b642ba8,1,55),(0xb950a6ab757a4,3,33),(0x164983e3a0f5fac,3,35),(0x5c872799c684e2,3,49),(0x3f3a0a786e630,12,16),(0xb921ae05e95b4,12,19),(0x20932f57d26f9c,12,31),(0x1862a76559d648,12,51),(0x3b0f2d864a9cc0,12,52),(0x19c3c45a44e6f6,12,53),(0x83cfa0db267a8,13,44),(0x1cacb006ad3f52,13,51),(0x218f8b6afea8c,13,52),(0x9b8e886c54d2,14,51),(0x4cfa3b3f3a392,14,52),(0x2e032f1a7d6c0,14,53),(0xebacbe002b528,15,44),(0x103ea0fb7dec8c,16,36),(0xab54bba05365e,16,52),(0xdf540a9378326,16,55),(0x24cd3d4a31368,17,17),(0x1c73cf3158134,17,25),(0x160c954afcf7fe,17,56),(0xfd7c67b9a8c0,19,36),(0x44e52f06b2642,19,51),(0x20fcfff561bbc,22,36),(0x189c8a9981e8c,24,24),(0x60c1d253dc5d0,24,34),(0xa48bde9382fe4,24,48),(0x5cee655afd11e,24,52),(0x1deccf89e4468,24,54),(0x140120593d1b4,25,25),(0x204321f428a888,25,35),(0x12e1f76b1c06cc,25,44),(0x5c1ef71bb8be0,26,36),(0x9b4e65a9294b6,29,52),(0x5c0119397b084,29,53),(0x48f7ac7085fe,30,44),(0x80f83dcbdf6f6,31,44),(0xdd7b44a031cde,31,54),(0x3b9d35c2a4928,32,32),(0x3a2f20d1584980,32,36),(0xb01e29afe5f9a,32,44),(0x6b82d48878a00,33,35),(0x742b4b1804a1c,33,36),(0x2dfc9b1887694,33,51),(0x327da4178c0ed6,36,49),(0x2438529c7fb2dc,36,54),(0x144b60160ddbf,39,51),(0x79641beebc1f,40,44),(0xc1d23b616b9,41,44),(0xbd8516cae972c,43,54),(0x19b22935a4aad6,44,47),(0x28472c20e70665,44,50),(0x3042195ac2da4,44,52),(0x5cd2eb76c16b0,44,53),(0x2aac6b516c84cb,46,54),(0xc376fa69f6d21,47,47),(0x137e567bd63a86,47,54),(0xa9b5b0d1007f8,48,48),(0x1d8f298feae605,48,53),(0x5c369543d1135,48,56),(0x103724676d5da3,50,50),(0x2ad9f7d9bf2c84,50,54),(0x31ca1ab2b7aafc,51,51),(0xde0cc58eb119,51,54),(0x19c921f531c046,52,52),(0x1b97e560be8a95,52,56),(0x3607366a5c3842,53,54),(0x20fccbea6c2d10,53,56),(0x200adfacdd921f,54,55),(0x73b5e27ee3fe6,56,56)]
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
theorem conclusion : AffineWireTree.Solves t10258 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10258

namespace W113Vega13.C00.N10259
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10259
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10259.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xfd6b8eef1ea,0x21011000011,[.raw 2 0x3f75ff5 10 0x132020136020c020406]⟩,⟨2,0xc7444734ed8,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020136020404]⟩,⟨2,0x12333ad462a,0x1001010111102,[.raw 2 0x1f7755f 8 0x12d020204013702]⟩,⟨2,0xd1fcf40fb84,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x6163dc824ca,0x120100101100,[.raw 2 0x37df75f 17 0x136020533052c022002190218040d0a0d]⟩,⟨2,0xecd7a42d4d6,0x110100201100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩,⟨2,0x5263fe6d55a,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0x11d3e729b5e,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x7ae2c65534,0x1021011010011,[.raw 2 0x1f75df5 17 0x533052c022002190218040d0a0d013602]⟩,⟨2,0x80cfe781224,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0xe83f0182200,0x110101000012,[.raw 2 0x35ddff7 8 0x13702012d020204]⟩,⟨2,0x15c093a948,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x9a5b5bcb8f8,0x1011020001011,[.raw 2 0x1d7ff75 8 0x12c020135020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10259.length) := [(0x3592836cdb3a,1,46),(0x2d83d47504e2,1,51),(0x12f078b03198,3,32),(0x60ee3f96849c,3,35),(0x161050b214a4,6,17),(0x13a3a7ad66ec,11,13),(0x1234bb6201f4,12,16),(0x26e24330342c,12,24),(0x6c3a200ddfb0,12,26),(0x69557ba217c,12,31),(0xeed14ffd7f40,12,36),(0x53f1e0bb005a,12,51),(0x2781d0b08cf8,12,52),(0xd1c9eec6ba76,12,53),(0x126581dc244,13,17),(0x1cff98db0d2c,13,24),(0x1660141150,13,29),(0x774251ca9c6,13,44),(0xc654de1938,13,54),(0x350eae3ee0b2,13,55),(0x41d13060124,14,14),(0xb39cac7303c,14,17),(0x137ba05a18,14,24),(0x162be88661c,14,44),(0x167c26cfdfc4,14,52),(0x47338e1355c,14,55),(0x3079b3a7ad3e,15,52),(0x3f44fbe08ba,16,52),(0x42bb62c8fe4,17,17),(0x12493816a764,17,25),(0x8897f9fd3da,17,46),(0x8bf33cae34c,17,47),(0x6f94c125c72,17,50),(0xcd4315625fe,17,53),(0x230feb8b9ca,17,55),(0x9e24a796d10,18,55),(0x34a4bae65a,24,39),(0xcbe704e2e8e,24,44),(0x380b00862692,24,53),(0x781d41ecee4,25,26),(0x2a37c87c0658,25,35),(0x262440e114c,25,44),(0x1f9aafd5b9c,25,49),(0xc82b950781c,25,51),(0x7659336ca0e,25,55),(0x1dbbf49e6bb4,26,35),(0x96a38a79404,26,52),(0x3f44fbe08ba,29,47),(0x72960c189a6,29,50),(0x1fa1b5065da8,29,53),(0xca1b55ac54a,29,55),(0xbe52b15901c,32,32),(0x627faeacfd74,32,36),(0x1981e54b3aae,32,54),(0x4b43f80e334,33,33),(0x3e21d4867138,33,35),(0x386675effa6,33,52),(0x1b906c5f87f6,33,55),(0x4b66d4cc1628,35,35),(0x5792838efa72,35,52),(0xe10d7badaa56,36,54),(0x2db79993921,38,44),(0x6df10304396,44,45),(0x3425d4554ee2,44,53),(0x1544a4e28049,46,54),(0x4791dc9b5883,46,55),(0xcdf22df6ca0,47,48),(0x7eef766079a,47,54),(0x619e578d158d,48,50),(0x51ee4db8f979,48,53),(0x4eb403b355f,49,53),(0xb71649553b3,51,51),(0xadc12061c30,51,52),(0x22ca4fa760f7,51,55),(0xc064cf393f1,52,52),(0xa1300f925cd,52,54),(0x6e0a11093461,53,54),(0x4c74f1b302b,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 69
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t10259 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10259

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve10259 : AffineWireTree.Solves t10259 goal := N10259.conclusion
theorem solve10258 : AffineWireTree.Solves t10258 goal := N10258.conclusion
theorem solve10257 : AffineWireTree.Solves t10257 goal := N10257.conclusion
theorem solve10256 : AffineWireTree.Solves t10256 goal := AffineWireTree.combine t10256 l10256 goal solve10257 solve10258
theorem solve10255 : AffineWireTree.Solves t10255 goal := AffineWireTree.combine t10255 l10255 goal solve10256 solve10259
theorem solve10254 : AffineWireTree.Solves t10254 goal := N10254.conclusion
theorem solve10253 : AffineWireTree.Solves t10253 goal := N10253.conclusion
theorem solve10252 : AffineWireTree.Solves t10252 goal := N10252.conclusion
theorem solve10251 : AffineWireTree.Solves t10251 goal := N10251.conclusion
theorem solve10250 : AffineWireTree.Solves t10250 goal := N10250.conclusion
theorem solve10249 : AffineWireTree.Solves t10249 goal := N10249.conclusion
theorem solve10248 : AffineWireTree.Solves t10248 goal := N10248.conclusion
theorem solve10247 : AffineWireTree.Solves t10247 goal := AffineWireTree.combine t10247 l10247 goal solve10248 solve10249
theorem solve10246 : AffineWireTree.Solves t10246 goal := AffineWireTree.combine t10246 l10246 goal solve10247 solve10250
theorem solve10245 : AffineWireTree.Solves t10245 goal := N10245.conclusion
theorem solve10244 : AffineWireTree.Solves t10244 goal := N10244.conclusion
theorem solve10243 : AffineWireTree.Solves t10243 goal := AffineWireTree.combine t10243 l10243 goal solve10244 solve10245
theorem solve10242 : AffineWireTree.Solves t10242 goal := AffineWireTree.combine t10242 l10242 goal solve10243 solve10246
theorem solve10241 : AffineWireTree.Solves t10241 goal := N10241.conclusion
theorem solve10240 : AffineWireTree.Solves t10240 goal := AffineWireTree.combine t10240 l10240 goal solve10241 solve10242
theorem solve10239 : AffineWireTree.Solves t10239 goal := AffineWireTree.combine t10239 l10239 goal solve10240 solve10251
theorem solve10238 : AffineWireTree.Solves t10238 goal := AffineWireTree.combine t10238 l10238 goal solve10239 solve10252
theorem solve10237 : AffineWireTree.Solves t10237 goal := AffineWireTree.combine t10237 l10237 goal solve10238 solve10253
theorem solve10236 : AffineWireTree.Solves t10236 goal := AffineWireTree.combine t10236 l10236 goal solve10237 solve10254
theorem solve10235 : AffineWireTree.Solves t10235 goal := N10235.conclusion
theorem solve10234 : AffineWireTree.Solves t10234 goal := N10234.conclusion
theorem solve10233 : AffineWireTree.Solves t10233 goal := N10233.conclusion
theorem solve10232 : AffineWireTree.Solves t10232 goal := N10232.conclusion
theorem solve10231 : AffineWireTree.Solves t10231 goal := N10231.conclusion
theorem solve10230 : AffineWireTree.Solves t10230 goal := AffineWireTree.combine t10230 l10230 goal solve10231 solve10232
theorem solve10229 : AffineWireTree.Solves t10229 goal := N10229.conclusion
theorem solve10228 : AffineWireTree.Solves t10228 goal := N10228.conclusion
theorem solve10227 : AffineWireTree.Solves t10227 goal := AffineWireTree.combine t10227 l10227 goal solve10228 solve10229
theorem solve10226 : AffineWireTree.Solves t10226 goal := N10226.conclusion
theorem solve10225 : AffineWireTree.Solves t10225 goal := N10225.conclusion
theorem solve10224 : AffineWireTree.Solves t10224 goal := AffineWireTree.combine t10224 l10224 goal solve10225 solve10226
theorem solve10223 : AffineWireTree.Solves t10223 goal := AffineWireTree.combine t10223 l10223 goal solve10224 solve10227
theorem solve10222 : AffineWireTree.Solves t10222 goal := AffineWireTree.combine t10222 l10222 goal solve10223 solve10230
theorem solve10221 : AffineWireTree.Solves t10221 goal := AffineWireTree.combine t10221 l10221 goal solve10222 solve10233
theorem solve10220 : AffineWireTree.Solves t10220 goal := N10220.conclusion
theorem solve10219 : AffineWireTree.Solves t10219 goal := N10219.conclusion
theorem solve10218 : AffineWireTree.Solves t10218 goal := AffineWireTree.combine t10218 l10218 goal solve10219 solve10220
theorem solve10217 : AffineWireTree.Solves t10217 goal := AffineWireTree.combine t10217 l10217 goal solve10218 solve10221
theorem solve10216 : AffineWireTree.Solves t10216 goal := AffineWireTree.combine t10216 l10216 goal solve10217 solve10234
theorem solve10215 : AffineWireTree.Solves t10215 goal := N10215.conclusion
theorem solve10214 : AffineWireTree.Solves t10214 goal := N10214.conclusion
theorem solve10213 : AffineWireTree.Solves t10213 goal := N10213.conclusion
theorem solve10212 : AffineWireTree.Solves t10212 goal := AffineWireTree.combine t10212 l10212 goal solve10213 solve10214
theorem solve10211 : AffineWireTree.Solves t10211 goal := AffineWireTree.combine t10211 l10211 goal solve10212 solve10215
theorem solve10210 : AffineWireTree.Solves t10210 goal := N10210.conclusion
theorem solve10209 : AffineWireTree.Solves t10209 goal := AffineWireTree.combine t10209 l10209 goal solve10210 solve10211
theorem solve10208 : AffineWireTree.Solves t10208 goal := AffineWireTree.combine t10208 l10208 goal solve10209 solve10216
theorem solve10207 : AffineWireTree.Solves t10207 goal := AffineWireTree.combine t10207 l10207 goal solve10208 solve10235
theorem solve10206 : AffineWireTree.Solves t10206 goal := N10206.conclusion
theorem solve10205 : AffineWireTree.Solves t10205 goal := N10205.conclusion
theorem solve10204 : AffineWireTree.Solves t10204 goal := AffineWireTree.combine t10204 l10204 goal solve10205 solve10206
theorem solve10203 : AffineWireTree.Solves t10203 goal := N10203.conclusion
theorem solve10202 : AffineWireTree.Solves t10202 goal := AffineWireTree.combine t10202 l10202 goal solve10203 solve10204
theorem solve10201 : AffineWireTree.Solves t10201 goal := AffineWireTree.combine t10201 l10201 goal solve10202 solve10207
theorem solve10200 : AffineWireTree.Solves t10200 goal := N10200.conclusion
theorem solve10199 : AffineWireTree.Solves t10199 goal := N10199.conclusion
theorem solve10198 : AffineWireTree.Solves t10198 goal := N10198.conclusion
theorem solve10197 : AffineWireTree.Solves t10197 goal := N10197.conclusion
theorem solve10196 : AffineWireTree.Solves t10196 goal := AffineWireTree.combine t10196 l10196 goal solve10197 solve10198
theorem solve10195 : AffineWireTree.Solves t10195 goal := AffineWireTree.combine t10195 l10195 goal solve10196 solve10199
theorem solve10194 : AffineWireTree.Solves t10194 goal := AffineWireTree.combine t10194 l10194 goal solve10195 solve10200
theorem solve10193 : AffineWireTree.Solves t10193 goal := N10193.conclusion
theorem solve10192 : AffineWireTree.Solves t10192 goal := N10192.conclusion
theorem solve10191 : AffineWireTree.Solves t10191 goal := AffineWireTree.combine t10191 l10191 goal solve10192 solve10193
theorem solve10190 : AffineWireTree.Solves t10190 goal := AffineWireTree.combine t10190 l10190 goal solve10191 solve10194
theorem solve10189 : AffineWireTree.Solves t10189 goal := N10189.conclusion
theorem solve10188 : AffineWireTree.Solves t10188 goal := N10188.conclusion
theorem solve10187 : AffineWireTree.Solves t10187 goal := AffineWireTree.combine t10187 l10187 goal solve10188 solve10189
theorem solve10186 : AffineWireTree.Solves t10186 goal := N10186.conclusion
theorem solve10185 : AffineWireTree.Solves t10185 goal := N10185.conclusion
theorem solve10184 : AffineWireTree.Solves t10184 goal := AffineWireTree.combine t10184 l10184 goal solve10185 solve10186
theorem solve10183 : AffineWireTree.Solves t10183 goal := AffineWireTree.combine t10183 l10183 goal solve10184 solve10187
theorem solve10182 : AffineWireTree.Solves t10182 goal := N10182.conclusion
theorem solve10181 : AffineWireTree.Solves t10181 goal := N10181.conclusion
theorem solve10180 : AffineWireTree.Solves t10180 goal := N10180.conclusion
theorem solve10179 : AffineWireTree.Solves t10179 goal := AffineWireTree.combine t10179 l10179 goal solve10180 solve10181
theorem solve10178 : AffineWireTree.Solves t10178 goal := AffineWireTree.combine t10178 l10178 goal solve10179 solve10182
theorem solve10177 : AffineWireTree.Solves t10177 goal := AffineWireTree.combine t10177 l10177 goal solve10178 solve10183
theorem solve10176 : AffineWireTree.Solves t10176 goal := N10176.conclusion
theorem solve10175 : AffineWireTree.Solves t10175 goal := N10175.conclusion
theorem solve10174 : AffineWireTree.Solves t10174 goal := N10174.conclusion
theorem solve10173 : AffineWireTree.Solves t10173 goal := N10173.conclusion
theorem solve10172 : AffineWireTree.Solves t10172 goal := N10172.conclusion
theorem solve10171 : AffineWireTree.Solves t10171 goal := AffineWireTree.combine t10171 l10171 goal solve10172 solve10173
theorem solve10170 : AffineWireTree.Solves t10170 goal := AffineWireTree.combine t10170 l10170 goal solve10171 solve10174
theorem solve10169 : AffineWireTree.Solves t10169 goal := AffineWireTree.combine t10169 l10169 goal solve10170 solve10175
theorem solve10168 : AffineWireTree.Solves t10168 goal := AffineWireTree.combine t10168 l10168 goal solve10169 solve10176
theorem solve10167 : AffineWireTree.Solves t10167 goal := AffineWireTree.combine t10167 l10167 goal solve10168 solve10177
theorem solve10166 : AffineWireTree.Solves t10166 goal := N10166.conclusion
theorem solve10165 : AffineWireTree.Solves t10165 goal := N10165.conclusion
theorem solve10164 : AffineWireTree.Solves t10164 goal := AffineWireTree.combine t10164 l10164 goal solve10165 solve10166
theorem solve10163 : AffineWireTree.Solves t10163 goal := AffineWireTree.combine t10163 l10163 goal solve10164 solve10167
theorem solve10162 : AffineWireTree.Solves t10162 goal := AffineWireTree.combine t10162 l10162 goal solve10163 solve10190
theorem solve10161 : AffineWireTree.Solves t10161 goal := AffineWireTree.combine t10161 l10161 goal solve10162 solve10201
theorem solve10160 : AffineWireTree.Solves t10160 goal := AffineWireTree.combine t10160 l10160 goal solve10161 solve10236
theorem solve10159 : AffineWireTree.Solves t10159 goal := AffineWireTree.combine t10159 l10159 goal solve10160 solve10255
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
    have v8833 : Valid t8833 x := by
      refine push_valid 38 t8832 ⟨l8832, false⟩ x v8832 ?_
      change 0 ≤ evalLinear l8832 x
      rw [e8832]
      exact hpos 5771 (by decide)
    have e8833 : evalLinear l8833 x = signedMass w 4793 := eval_mask w 4793 l8833 (by decide +kernel)
    have v8834 : Valid t8834 x := by
      refine push_valid 38 t8833 ⟨l8833, false⟩ x v8833 ?_
      change 0 ≤ evalLinear l8833 x
      rw [e8833]
      exact hpos 4793 (by decide)
    have e8834 : evalLinear l8834 x = signedMass w 3271 := eval_mask w 3271 l8834 (by decide +kernel)
    have v8835 : Valid t8835 x := by
      refine push_valid 38 t8834 ⟨l8834, false⟩ x v8834 ?_
      change 0 ≤ evalLinear l8834 x
      rw [e8834]
      exact hpos 3271 (by decide)
    have e8835 : evalLinear l8835 x = signedMass w 4665 := eval_mask w 4665 l8835 (by decide +kernel)
    have v9031 : Valid t9031 x := by
      refine push_valid 38 t8835 ⟨negLinear l8835, true⟩ x v8835 ?_
      change 0 < evalLinear (negLinear l8835) x
      rw [evalLinear_neg, e8835]
      exact neg_pos.mpr (hneg 4665 (by decide))
    have e9031 : evalLinear l9031 x = signedMass w 7512 := eval_mask w 7512 l9031 (by decide +kernel)
    have v9703 : Valid t9703 x := by
      refine push_valid 38 t9031 ⟨negLinear l9031, true⟩ x v9031 ?_
      change 0 < evalLinear (negLinear l9031) x
      rw [evalLinear_neg, e9031]
      exact neg_pos.mpr (hneg 7512 (by decide))
    have e9703 : evalLinear l9703 x = signedMass w 3270 := eval_mask w 3270 l9703 (by decide +kernel)
    have v9881 : Valid t9881 x := by
      refine push_valid 38 t9703 ⟨negLinear l9703, true⟩ x v9703 ?_
      change 0 < evalLinear (negLinear l9703) x
      rw [evalLinear_neg, e9703]
      exact neg_pos.mpr (hneg 3270 (by decide))
    have e9881 : evalLinear l9881 x = signedMass w 6460 := eval_mask w 6460 l9881 (by decide +kernel)
    have v10047 : Valid t10047 x := by
      refine push_valid 38 t9881 ⟨negLinear l9881, true⟩ x v9881 ?_
      change 0 < evalLinear (negLinear l9881) x
      rw [evalLinear_neg, e9881]
      exact neg_pos.mpr (hneg 6460 (by decide))
    have e10047 : evalLinear l10047 x = signedMass w 6840 := eval_mask w 6840 l10047 (by decide +kernel)
    have v10157 : Valid t10157 x := by
      refine push_valid 38 t10047 ⟨negLinear l10047, true⟩ x v10047 ?_
      change 0 < evalLinear (negLinear l10047) x
      rw [evalLinear_neg, e10047]
      exact neg_pos.mpr (hneg 6840 (by decide))
    have e10157 : evalLinear l10157 x = signedMass w 3215 := eval_mask w 3215 l10157 (by decide +kernel)
    have v10158 : Valid t10158 x := by
      refine push_valid 38 t10157 ⟨l10157, false⟩ x v10157 ?_
      change 0 ≤ evalLinear l10157 x
      rw [e10157]
      exact hpos 3215 (by decide)
    have e10158 : evalLinear l10158 x = signedMass w 2532 := eval_mask w 2532 l10158 (by decide +kernel)
    have v10159 : Valid t10159 x := by
      refine push_valid 38 t10158 ⟨l10158, false⟩ x v10158 ?_
      change 0 ≤ evalLinear l10158 x
      rw [e10158]
      exact hpos 2532 (by decide)
    exact solve10159 x (fun j => hw.nonneg _) (weights_mass w hw) v10159
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
