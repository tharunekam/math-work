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
def t10260 := AffineClosure.negative t10158 l10158
def l10260 : Linear 13 := ![1,-1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t10261 := AffineClosure.positive t10260 l10260
def l10261 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,-1]
def t10262 := AffineClosure.positive t10261 l10261
def l10262 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t10263 := AffineClosure.positive t10262 l10262
def t10264 := AffineClosure.negative t10262 l10262
def l10264 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t10265 := AffineClosure.positive t10264 l10264
def t10266 := AffineClosure.negative t10264 l10264
def t10267 := AffineClosure.negative t10261 l10261
def l10267 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t10268 := AffineClosure.positive t10267 l10267
def l10268 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,-1]
def t10269 := AffineClosure.positive t10268 l10268
def l10269 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,-1,-1]
def t10270 := AffineClosure.positive t10269 l10269
def l10270 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t10271 := AffineClosure.positive t10270 l10270
def t10272 := AffineClosure.negative t10270 l10270
def t10273 := AffineClosure.negative t10269 l10269
def t10274 := AffineClosure.negative t10268 l10268
def t10275 := AffineClosure.negative t10267 l10267
def t10276 := AffineClosure.negative t10260 l10260
def l10276 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t10277 := AffineClosure.positive t10276 l10276
def t10278 := AffineClosure.negative t10276 l10276
def l10278 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t10279 := AffineClosure.positive t10278 l10278
def t10280 := AffineClosure.negative t10278 l10278
def l10280 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,-1]
def t10281 := AffineClosure.positive t10280 l10280
def l10281 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,-1,-1]
def t10282 := AffineClosure.positive t10281 l10281
def t10283 := AffineClosure.negative t10281 l10281
def l10283 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t10284 := AffineClosure.positive t10283 l10283
def l10284 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,-1,1,1,1]
def t10285 := AffineClosure.positive t10284 l10284
def t10286 := AffineClosure.negative t10284 l10284
def l10286 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t10287 := AffineClosure.positive t10286 l10286
def t10288 := AffineClosure.negative t10286 l10286
def t10289 := AffineClosure.negative t10283 l10283
def t10290 := AffineClosure.negative t10280 l10280
def l10290 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t10291 := AffineClosure.positive t10290 l10290
def l10291 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t10292 := AffineClosure.positive t10291 l10291
def l10292 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t10293 := AffineClosure.positive t10292 l10292
def l10293 : Linear 13 := ![1,1,-1,-1,1,1,-1,-1,-1,1,-1,-1,1]
def t10294 := AffineClosure.positive t10293 l10293
def t10295 := AffineClosure.negative t10293 l10293
def t10296 := AffineClosure.negative t10292 l10292
def t10297 := AffineClosure.negative t10291 l10291
def t10298 := AffineClosure.negative t10290 l10290
end W113Vega13.C00

namespace W113Vega13.C00.N10263
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10263
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10263.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x18cbc3a8a624d13109597000,0x110021000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x74aa21be729ec077f08df7a,0x110012000011,[.raw 2 0x35f7ff5 30 0x138020f361e35413301271220021a16191c18041702162e113203019119]⟩,⟨2,0x285ec508abb791ab2ccc162e,0x120011000011,[.raw 2 0x37f5ff5 21 0x1380264353233022a0326642214201e180a117d11]⟩,⟨2,0x26eefae2c6be5e150f7b50c,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x3c353c40b7e665c588d5558,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0x1481ca4dea7a1a618fd7f64,0x1001100111102,[.raw 2 0x1f5f55f 8 0x131020204013802]⟩,⟨2,0x326c49e6483914c9edc19c8,0x120010100011,[.raw 2 0x37f77f5 23 0x138022204053805360a350533052f0220041804110a11]⟩,⟨2,0x1180508a7940ff1455f593a,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x193aee289fe5b92db60e3ca,0x110020100011,[.raw 2 0x35ff7f5 17 0x1380222040f380535053306180411050b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10263.length) := [(0x62ef6c4233ee6a8d5820210,11,42),(0x13ffcb113d293abd845e830,12,39),(0x18c51d73d3a6d1cd81aa730,13,32),(0x1a06280116cc1720bcba8a4,13,51),(0xaa5761cf8f16bcd7f87cf68,13,53),(0x2bb62a5a94f67fba6491b3c,14,14),(0x17814a9901c1e8eb87a0cf80,14,17),(0x15693842903d282fcd9ef34,14,19),(0x3b326747549241595acc040,14,29),(0x8ef8d132125d1b4a5bbae9e,14,53),(0x994358fb801b3e57fe7a38,15,20),(0x141a8b8211fe3ad74205eb64,15,24),(0x7589abf497602cd2818170,15,28),(0x1583570f1eeb652b6efe24c,15,31),(0x3e87893f7b0fdcc260929a0,16,26),(0x23b9ad06e8bb11857cf8c8,16,27),(0x4385380f159de22f197bd34,16,33),(0xa4e6c46c208d1bc630cbb34,17,18),(0x701ee252e9d82c0719ddfcc,17,19),(0x2019cf66df403ff2345abd10,17,32),(0x11f8f1188c3b8b6288c29e0,17,39),(0x242e2b651313e7536fb76d9a,17,53),(0x2da766f0dc401d281a12248,17,54),(0x388f256ce9264dd4841c8e4,18,19),(0x273a812fba088f9bd1fafec,18,32),(0x3034ca6e43378aa5b4ac880,18,35),(0x1139c88915cdfba3a128d3e8,18,53),(0x1a7aa95bd09a229b7475da0,19,19),(0x70c46577f53b58b0848ac0c,19,32),(0x2f0c8e739d32b76ae4eea4,19,39),(0x88959da5c9ba7edafe9746c,20,24),(0x481a82ed7a02769501b960c,22,25),(0x2cb0efaceb6fa718438e8d5c,24,24),(0xd6a5f815c334acfdd2b40c,24,40),(0x3f3812b3404d08cab24ed0cc,24,50),(0x4e5dd769759a14145c414c0,24,54),(0x3275dc513fcb725b6c1c794,25,25),(0x17f3fc79f545942fceb4b28,25,32),(0x108cc533f718258a68ca702,25,49),(0xf7e4c5196bad455e3ccfa8,25,53),(0x7ea8a0d566dbd16b38efb8d4,26,34),(0x429ee962d3a99532c8c57a34,26,51),(0xa7e36f7b22ecbaa6288d1e4,26,52),(0x3e0fb8e74325b65a2856218a,26,53),(0xfa91b72374c8fb61fa92354,26,56),(0x17f285e74c0441bdbfc318c,27,51),(0x3b5d5caee1a9b7a971023b2,28,56),(0x994358fb801b3e57fe7a38,29,29),(0x1a1837a0104f511d904d798,29,32),(0x8127e83b581083b8cf6670,29,42),(0x6c8d61c31b9da300e6b1f3c,30,53),(0x5dbce8b29cdb686ce42e44dc,31,34),(0x45b2206524fb1384cde22e6e,31,51),(0x426c5da3a9fc516b19ca28ae,31,53),(0x849dfa89ae7d839f5c0724,32,33),(0x5b01c3179ceb264da89bf2,32,38),(0x68d698b6c9534b75244fe8,32,39),(0x651efa00624e5f965e7893c,32,55),(0x206157373b791b52d4f63cc,33,33),(0x82c22e2d5580381c18e844e,33,53),(0x178d7e2f5eabcd23dacafb8e,34,38),(0xdb078326b58c8ff7b9519e,34,39),(0x5c67c828b675471b6aa1ec0,34,41),(0x21401006b06e783136b57a4,35,39),(0x210ff56b0cc094df77c734a,35,40),(0x2c897a91cf62d5b6ed5cd78,36,38),(0x13ffcb113d293abd845e830,36,40),(0x3550fe422d9c1c47f76bdaa,36,41),(0x28dec6997c6e2a37b53bbaa,36,42),(0xad581ecccaf47407607c385,38,51),(0xa665a0e3474466def02709a,38,53),(0x9003c7f5712d40d2cf28cd,38,54),(0x963cbc9bd2dd19fb5d74547,38,56),(0x5cc0a517b25f8a83c4d7e,39,39),(0x90ed01f506b5486de3914e,39,54),(0x28a8751e53b40d7998d4ee6,39,56),(0x31a257dbdd39ad548bd8ea9,40,56),(0x2b200d3a975cf899ce71b87,41,48),(0x48ab5856341b9798a6891d9,41,51),(0x54f67f113749c700223f0c,41,52),(0x80f31ab0c05c73b37027a4e,41,53),(0x416d812638f918ccbe60ff,42,47),(0x12e5192e744480608e754b5,42,51)]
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
theorem conclusion : AffineWireTree.Solves t10263 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10263

namespace W113Vega13.C00.N10265
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10265
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10265.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x171880b65cff68c1432453f8,0x112011000011,[.raw 2 0x35f5ff5 8 0x132020b04013802]⟩,⟨2,0xd098bfe23d1fa9e7f81956d4,0x12011000011,[.raw 2 0x3df5ff5 8 0x132020138020b04]⟩,⟨2,0x6c6d5e4a3669140538fd2f0,0x110211000011,[.raw 2 0x35f5ff5 10 0x1320224020b06013802]⟩,⟨2,0x3f287d6c370874e86bb357d2,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x49ef701c6b801fe211ed809a,0x110010000211,[.raw 2 0x35f7ff5 29 0x1390205380f361935373301271020041a121916180417261128037d19]⟩,⟨2,0x35aabba848b0095ce03892b6,0x110010000112,[.raw 2 0x35f7fd7 30 0x1390205362d354b333c31012728230c200e192e171e121411140301e619]⟩,⟨2,0x48ae7f265b87b71ca2c3032,0x110211000110,[.raw 2 0x35f5fd7 6 0x12f02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10265.length) := [(0xc0e1b1cf6b841c7372d4efc,13,19),(0x4988bce8bb1a024937ff3e24,13,35),(0xbf762521bef80b8ae3b68e6c,13,51),(0x68ace719615983133a17e336,13,53),(0x77cbdacdb9a13683e25fb16,13,57),(0x79f92070b1348b45db362a4,15,53),(0x49829964e8e922bce65f3d60,16,26),(0x2735664111eeb2fb7a224854,16,30),(0x3e8bd0f611c663f9d61308e2,16,52),(0x9f0dde6c4c7976d4a9d73a5e,16,55),(0x92c2e97b69b5e890048da9a8,17,19),(0x7ad1d693d51b068f9008eee,17,39),(0x2b27a48be00e7a0c6825823e,17,55),(0x544d238c83be127222fa2a50,18,55),(0x41fedf2c658016ec454e64,19,19),(0xbc6f0f0d1339af16295ae03c,19,55),(0x4e581d415dc1ed6d3135d6d4,20,25),(0x20a5332f79a3b3b0747a35528,20,36),(0x39616233ada61cb52475ffd8,20,50),(0x8f12adb14fc5bf129d0102cc,21,35),(0x31d6e8ec5222210ae27222f6,21,53),(0x35b38cd694e1419c781c2a5a,21,57),(0x8021d0af90f86d4234b769a4,22,50),(0x922f6a31d3fe8e3dfdfcadd8,22,57),(0xe4ae5b1a5f6b3ed1a4e67ae8,23,34),(0x49c3624cbcfed94d8de2d0fc,24,24),(0x55dfc62a254a5dc388f66b7c,24,44),(0x4af7bb741c168f144eb50374,24,48),(0xb226bf2f1646983e9cb0a95e,24,55),(0x4623271f95aafca27464574,25,29),(0x6f88fc6637609352b53a1b80,25,32),(0xa5c67f5b5498c74e1190242c,25,34),(0x36740abdf4b755a207d4d1e,25,42),(0x8eb769a3c8364af72b24314,25,48),(0x4030a187aa89fb62eeef4438,25,51),(0x15ba6546c4e42b0acc033ef4c,25,53),(0xe909e49dc8a27877fc5e2090,27,57),(0x5857adafa59925f5125ed9bc,28,36),(0x6de178657a0dd3049d2d940,28,55),(0xbd19ba2b21e096e86bf2e0,29,39),(0x4cd2e3bc008ed6bba7e11d46,29,54),(0x2079aeb49c79307424a668b0,30,32),(0x3ae5ea1266d14c19186e5f50,30,34),(0xa91290c565014ac729836a40,30,53),(0x3f7cf2e0f949b7bc70401bd8,31,34),(0xfaa6e6a3c563431f3c65e066,31,53),(0x1d9ae24a3bfc67d7ccc6a790,32,33),(0x2eeb434e74e7be301901134,32,39),(0x6bb24f8cf480690ce4df67b2,32,47),(0x8dd59c2b61cc924d3c6d7124,32,50),(0x127f2f203c8bcef3536e730a,32,51),(0x599ca5d2542c52cd4c84c2e4,33,53),(0x714b65e39c1ac836b994b86,34,39),(0xa61e11344a708a0aa43bee0,35,38),(0x99ad59bf19f111985413f60,35,39),(0x2da26460ef1dc4ccb1ac9e02,35,40),(0x7a5be41a5e6535e7f5d345e,35,41),(0x9a45cf1b8855331e7b710e6,36,38),(0x48d0dcbbe44f5e24b6668afe,36,40),(0xbe5dd305db2e73d3c614cd2,36,41),(0x396fe621e651428d3fa73bde,36,42),(0xd77bca066b38d21d4df354d,38,50),(0x7756c3edc5a7bf080e9f75a,38,53),(0x2bfd2e3c67b637303c29dc9,38,57),(0x6e2970a548e6882572767f,39,39),(0x35075bf347f6b76c93cf2a,39,42),(0x1401e3d1325751b2e34353a,39,48),(0x1310e44456749b3a787d6710,39,54),(0x1a587a5ab84a5ec43db89089,39,56),(0xb1418b9973a8d8fd21a83f,39,57),(0x7c520f6c79a105ff077be8c,40,44),(0xcd9167a49d63c5e996c7765,40,50),(0xc5716bac5f6487461fbd844,40,53),(0xc7e7dffa88095a5f6fe802c,41,44),(0x1506f13fe248b12e4d35ec84,41,50),(0x32bf92d64262a1397f88856,41,53),(0x1481a467c7352bc8e6ce8735,41,57),(0x2719062a3e78c3d82838608,42,53),(0xb1a25ff727986e0ee9c3be6,42,55),(0x2b1c8717114d9694e2ac010f,44,48),(0x1d582248e5fdfc7a4dc2aed49,47,51),(0xc7d6ea51668431035eca6de2,48,55),(0x1230e20090c98be89e8371514,50,50),(0x136db2e831d67ebcfb9ddae5,54,54),(0xbd568b68d4f5466696ba0e8,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t10265 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10265

namespace W113Vega13.C00.N10266
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10266
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10266.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x79358c53f15ae27c,0x12011000011,[.raw 2 0x3df5ff5 8 0x132020138020b04]⟩,⟨2,0x5fce8c11b155a5c,0x112011000011,[.raw 2 0x35f5ff5 8 0x132020b04013802]⟩,⟨2,0xf67cc1b0563a28,0x1102100111100,[.raw 2 0x17df55f 8 0x138020b04013202]⟩,⟨2,0x1c466c798abd2de4,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x2878bd2d73f9b486,0x110010002111,[.raw 2 0x35f7fd5 6 0x13402013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10266.length) := [(0x97c648fd4e67fd70,1,17),(0x26ef49ce98d1bf5c,4,16),(0x7bd2c109d6887c24,11,19),(0x1291ec4d5e0eae11a,11,48),(0x227fd1b69041a6f8,12,14),(0x271448dbac27ba44,12,17),(0xf78f230c3bf4878c,12,19),(0x898a29a102e0e260,13,35),(0x376b67dfc1462c50,13,47),(0xf62fdd166a31dec,13,48),(0x1343d7026916e6a,13,51),(0x74cd6a7d9199488,13,52),(0x3c11b1e7c1e2d8a,13,53),(0x7ed7428acdb075c,14,48),(0x1158225763be09d8,14,51),(0x1e7db66ce034465e,14,55),(0x15b0f57352989410,15,34),(0x15081762679b78ac0,15,36),(0x535b6cc1f17adfb8,15,44),(0x3cf3e1a9824d77fc,15,53),(0x2652f9094fa89d04,16,24),(0x2de3fcc3e4fb386a,16,46),(0x325b60ee93570de4,16,48),(0x2cb8bcd0fbd367ec,16,52),(0x9a0d2a7783efd30,17,19),(0x6a480cadad7ed14,17,55),(0x225955976953d56e,19,48),(0x223966a54d751a02,19,52),(0x9d9a690ca028b68c,22,36),(0x107bc8fb1dd3e94,24,24),(0x869cd36d34395cd6,24,48),(0x1a8597e9a6328a28,25,32),(0x176f914a62ccc3f3c,25,34),(0x1222b9fa2141ee,25,39),(0x5fee73d7282864c0,25,52),(0x8cbb185ceb40b6e2,25,53),(0x204c6a2819a45962,25,54),(0x2c67e758c197d2be,25,56),(0x226dec441da9db38,29,35),(0x10d45ab0ce72e08e0,29,36),(0x1c8c8fe5db93dd76,29,46),(0x5cb6089a894512,29,47),(0x1be3c6bc1f9e7bf8,29,50),(0x12a9820b7d00f82c,29,51),(0x538a35011e15ff40,29,55),(0x5d186cbbf5b42308,30,35),(0x2d4110d579f883b0,30,53),(0x2087e4ef1531f088,31,53),(0xc553ab59b9a68e5c,32,35),(0x1a961e6a70f5d88c,32,36),(0x35ee0b59e779780c,32,50),(0x3ab51d6558a79926,33,53),(0x200e8c63ae19e2ba4,34,36),(0x724c73c7e3b422,34,41),(0x53be3d4dcd13c26dc,34,50),(0x215e90a214dc0a94e,34,52),(0x454cd92f3a735b5c,34,54),(0x7a7828341211a8e,35,39),(0x662cca2e52596bc,35,41),(0x354f1dbbab3e8dc6,35,46),(0x6d89d300e659efc8,35,47),(0x1133f39244de5038c,35,50),(0x1358420f4623f163c,35,51),(0x10b621d7950a0745e,35,54),(0x308565bad2242b6,36,38),(0x8483182ecd9bcd0,36,41),(0x5e56e883897bfd8,36,42),(0x31ab7d38551353a0c,36,50),(0x2a80fedb3b1d2872,36,54),(0x11e8c309a83032b,39,56),(0x90e8a9e0135849b,41,52),(0x51546a738f5c478,42,55),(0x2fcb5b89ff672570,43,51),(0x134285104ebe5f8f,43,53),(0xb17856374ed6aff0,46,51),(0xda244a2377df00dc,46,53),(0x3192e357c15d5be0,47,47),(0x19acd297a0a6c1cbf,47,50),(0xfbf2cfef563524ba,47,51),(0x3192e357c15d5be0,47,54),(0xa0a2a8de0785295c,48,55),(0x23362792799127a01,50,53),(0x22ed9e2519aab805f,50,54),(0x1d6894542e33e2f2,51,51),(0x12e807e657260e93c,52,52),(0x4ce3c948963e6966,53,54),(0xb1f55d44746ec734,55,56)]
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
theorem conclusion : AffineWireTree.Solves t10266 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10266

namespace W113Vega13.C00.N10271
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10271
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10271.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x61f9bd4a4a65c3bf27da6c,0x110021000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0xe109cf82991fdcc26735aa,0x110012000011,[.raw 2 0x35f7ff5 39 0x13b0201a5391937373602b13503d63319320a2701902001b01901d2184e170c1503ae1109bf1b]⟩,⟨2,0x130fbe8447818b5de96d29e,0x120011000011,[.raw 2 0x37f5ff5 29 0x13b0232370196351930042a01263220141d3c180a150a110a0f01c817]⟩,⟨2,0x330d10df7a182277e7477e,0x21011000011,[.raw 2 0x3f75ff5 10 0x132020137020b020406]⟩,⟨2,0x5e873234358bf2094c1d56,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0xe03f32158ab6a4bcc20a2e,0x1010100201100,[.raw 2 0x1ddff5f 23 0x13702053b05380530052d0220021d041902110a0b0a13]⟩,⟨2,0x1838710a4383f2eb7f7c10,0x120011010011,[.raw 2 0x37f5df5 10 0x13b0204040137020904]⟩,⟨2,0x24a11d171384e509fd478a,0x1011210011,[.raw 2 0x3f75df5 21 0x53b05300220021d041902180a030a0f0137020b04]⟩,⟨2,0x26ea4af5e3c77134d19104,0x101011210011,[.raw 2 0x3775df5 23 0x53b05380530052d0220021d041902110a0b0a13013702]⟩,⟨2,0xd4be0f468e6483473db8e,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x190c904192dab841fdfc42,0x20010100111,[.raw 2 0x3ff77d5 23 0x13b013701300204080f3b05370535021d04180411050d]⟩,⟨2,0xc1b2c271e5fcb6d0e09db4,0x20010001111,[.raw 2 0x3ff7f55 23 0x13902193b14370a230a22081d021908180811040d0f13]⟩,⟨2,0x2f74143b885f34c4ffc3a4,0x1021010111000,[.raw 2 0x1f7757f 21 0xf3b053705350a23021d06180211050f0133020b04]⟩,⟨2,0x319ba1eb4fb01afc309d5c,0x1110121011000,[.raw 2 0x15ddd7f 23 0x323b0a370f3514240220021d0e180a11020d0f13013002]⟩,⟨2,0x9d001dec3b3e6753341ee,0x1020100111,[.raw 2 0x3f7f7d5 23 0x13002323b0a370f3514240220021d0e180a11020d0f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10271.length) := [(0x5d2546f27ecf24bb4afb5c,13,17),(0xb5c505ab1a80c5df1d051c,13,19),(0x3219208325b57083fbf884,14,14),(0x5fa4fd612d3628796f41a0,14,17),(0x2066eedf2d45875c617550,15,16),(0x6cd0f22b22f666991840a6,15,58),(0x1686c168ad6f7a86e3d7f0,16,26),(0x66243c45706aa6cafec06a,16,52),(0x45d67a599176f9193aa768,17,17),(0xf5d085f09a7814a1278a5c,17,19),(0x73e70e02408428808a180c,17,32),(0x253332717606a662ea63454,17,35),(0x6d23d6b5d47a8b6b05506,17,39),(0x15df149ba74a28d7833704,18,25),(0xb0bc86de2edeb0b2ef130,18,32),(0x77eeed4a4bb081bad14ddc,19,19),(0x385d83b5755e1c3de59a4c,19,32),(0x6ad393ba8a171c0679ab44,20,24),(0x46e9b1237510bc9b87b486,20,48),(0xe2d89f45fd678712e148ea,20,57),(0x189637614155f8a98b23bc,21,29),(0x4165dbe01bacb847f350e0,22,25),(0x5d3963a20ef76d076075a4,23,29),(0x3ea76ebd613278a62a138,24,24),(0x2ab7bf57a9e4cb8d70018,24,25),(0x4d80eb5dfccea4e7f441f0,24,32),(0x18e1e8a53f010e14fdec66,24,40),(0x25775a5ebb4a2670d4312ec,24,48),(0x11a5a3d591832c68fc26cb0,24,58),(0x3d21e70fabd9d2cb90a8e8,25,26),(0x199128581ceb843c66c6ac,25,29),(0x17bb82051b8f061a2671c,25,42),(0x47a92b7a1adf37c7872654,26,26),(0xc9030a70f112f6c016f7a8,26,53),(0xe2e581633a25b8c9149a80,26,55),(0x45b332dfc6eabd936d19ac,27,29),(0xa618d985321c7275aa524,27,51),(0xd6185294c5dd7c1b4d2072,27,58),(0x1e57995b1b4e6e992a1198,29,31),(0x2a514f3efb8e87946c4d0,29,32),(0xb27d35d462da0f43ed6ac4,29,33),(0x1a14d107c4e8a6a8ac19bc,29,38),(0x4c8249033d81f7ef0867c,29,39),(0x16edc1bf2a95d04082fc9e,29,42),(0x69cb461d74e452f30ec08,30,55),(0x8d390a37613cbb7c0a942e,31,48),(0xb3e148a0edba62251e2d1a,31,53),(0x8499242f8f81271c054e3c,31,55),(0xa75d0f034ecebb9cdc85c0,32,33),(0x396866ec35a138f0e55ea,32,39),(0x21f8344e98d31a53262b8,32,40),(0xbd45c91a939e1f60f9d380,33,53),(0x1f74d38d3046dabf183b92,33,55),(0x25c12feb1131da43736bf0,34,40),(0x593e382297eafb376bb50,35,38),(0x2d58ae2ee197a7b3ceb33c,35,39),(0x2396b8597ae52c4a685112,35,40),(0x3520fdcf8048d4240bea5c,35,42),(0x10980362d83c4da250e7a,38,48),(0xacb8228c4afff183e17e8,38,49),(0x40b23d8635d2497ea68dd1,38,53),(0x77397303d1fec97e3d8499,38,55),(0x27e7cb37a2ec6aa22cce6,39,48),(0xfc96d8e0814b37541c205,39,51),(0x193720d2c102c3ecaf117d,40,49),(0x3832c06a7974f13e268a5,40,53),(0x193720d2c102c3ecaf117d,40,58),(0x31b1137780b7f34c3ff936,40,59),(0x2be8f213c5a7ea85bbf27c,41,48),(0x2c888477085eccaf1711fd,41,49),(0x3cd29f75b4e8aa0bc8296e,41,57),(0x13d094f0e99e6ccf55567b,41,58),(0x7757ae6cc0297b9ef6f20,42,48),(0x27c3822eb943b5ac94fa2,42,53),(0x26c53f9bc71d17f830cf99,42,58),(0x1f7db7f3b3055e5286b5a3,42,59)]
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
theorem conclusion : AffineWireTree.Solves t10271 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10271

namespace W113Vega13.C00.N10272
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10272
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10272.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,55136,0x110011000211,[.raw 2 0x35f5ff5 6 0x12e02013b02]⟩,⟨2,0x6472b,0x12011000011,[.raw 2 0x3df5ff5 8 0x13202013b020b04]⟩,⟨2,18571,0x112011000011,[.raw 2 0x35f5ff5 8 0x132020b04013b02]⟩,⟨2,0x1fc8a,0x21011000011,[.raw 2 0x3f75ff5 10 0x132020137020b020406]⟩,⟨2,0x2227f,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x2abc8,0x1020100101100,[.raw 2 0x1fdf75f 21 0x13702053405320220021d02190218020d0a0b0a11]⟩,⟨2,61015,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,8705,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10272.length) := [(7861,0,0),(16097,0,1),(15901,0,2),(16472,0,3),(16098,0,4),(16314,0,5),(16356,0,6),(15840,0,7),(15777,0,8),(15750,0,9),(16496,0,10),(16053,0,11),(16152,0,12),(7774,1,1),(15468,1,2),(16279,1,3),(16247,1,4),(16407,1,5),(15661,1,6),(16439,1,7),(16061,1,8),(16106,1,9),(16199,1,10),(16066,1,11),(15761,1,12),(7538,2,2),(16629,2,3),(16362,2,4),(16699,2,5),(15843,2,6),(16337,2,7),(15840,2,8),(15887,2,9),(16631,2,10),(16131,2,11),(15605,2,12),(0x1e3385,2,57),(7855,3,3),(16063,3,4),(15593,3,5),(15890,3,6),(16098,3,7),(16505,3,8),(16445,3,9),(15288,3,10),(16080,3,11),(15972,3,12),(0xdb411,3,35),(0x1bb83f,3,53),(0x2a443,3,55),(7972,4,4),(15922,4,5),(16154,4,6),(15981,4,7),(16114,4,8),(16087,4,9),(15831,4,10),(15935,4,11),(16446,4,12),(0x18017b,4,57),(7798,5,5),(16076,5,6),(15993,5,7),(16342,5,8),(16342,5,9),(15512,5,10),(16056,5,11),(16237,5,12),(7681,6,6),(16654,6,7),(16387,6,8),(16378,6,9),(15712,6,10),(15991,6,11),(15744,6,12),(0xfd076,6,55),(7808,7,7),(15825,7,8),(15836,7,9),(16327,7,10),(16158,7,11),(16291,7,12),(7886,8,8),(15785,8,9),(16477,8,10),(16061,8,11),(16169,8,12),(7873,9,9),(16513,9,10),(16076,9,11),(16171,9,12),(7710,10,10),(15989,10,11),(16295,10,12),(7953,11,11),(16412,11,12),(0x3b1b3,11,29),(0x1c1972,11,44),(0x35533,11,50),(91852,11,51),(7408,12,12),(0xf8714,12,57),(22605,13,19),(36117,13,29),(0x88a12,13,52),(0x3d7bd,13,57),(0x64771,15,57),(0x860e6,17,19),(0x2fa18,17,35),(0x8240a,17,57),(0x54a9e,18,34),(0x2d6fe,18,52),(21386,18,53),(36189,18,56),(66020,18,58),(0x2dbf7,19,24),(0x3b210,19,25),(0x2e664,19,32),(0x7ea1a,19,46),(0x4d738,19,52),(9550,19,54),(0x3d613,22,36),(0x1e0d2,25,29),(0x19c462,25,34),(64288,25,44),(34148,25,52),(0x42f51,25,53),(0x62fa9,25,55),(53123,28,36),(0x144b92,29,36),(0x7afe6,29,46),(0x1daa3,29,47),(0xa45b8,29,50),(0x2f94a,32,57),(70693,32,58),(0x22805,34,36),(0x5bae0,35,35),(0x1b62f1,35,36),(74330,35,39),(0x1ebc9b,35,54),(0x1ae0e,35,55),(0x3e93c2,35,57),(0x48172,36,37),(2396,36,39),(52110,36,41),(4692,36,42),(0xaf022,36,44),(0x3b0cf0,36,52),(0x150a03,36,53),(0x3cfc79,36,55),(7314,39,55),(15419,40,58),(0x47ab9,44,48),(0xfa1b5,45,48),(69869,45,56),(0xb7580,45,58),(0x40d8c,46,51),(0xcd745,46,55),(0x6e96f,48,48),(0x8af84,48,54),(0x25ad7f,48,56),(0x1463c9,50,51),(0x17213e,50,53),(0xeca9b,50,54),(0x3d1e2,50,56),(0x2342d,52,54),(0x5a366,54,56),(43047,54,57),(0x7133e,56,56),(0xdfb8d,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(687,![18,-27,-22,-11,12,3,-40,32,18,18,-13,4,-39]),(789,![4,2,7,40,13,4,1,-9,4,4,-29,-4,-7]),(693,![20,17,40,-33,-11,-31,-6,1,20,20,-40,-4,17]),(2067,![0,14,10,-11,11,-6,15,-18,0,0,5,19,-40])]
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
theorem conclusion : AffineWireTree.Solves t10272 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10272

namespace W113Vega13.C00.N10273
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10273
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10273.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x82870d5313422c,0x21011000011,[.raw 2 0x3f75ff5 10 0x132020137020b020406]⟩,⟨2,0x6ae1d8d9d91c,0x121011000011,[.raw 2 0x3775ff5 10 0x132020b040137020404]⟩,⟨2,0x226753ffc3c004,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0xaa0f3b6d7870e,0x10010001112,[.raw 2 0x3df7f57 30 0x1390201fa3a3233032a02290196241e1d141b321814134612140f03a917]⟩,⟨2,0x4da44b483c22e8,0x110010001112,[.raw 2 0x35f7f57 23 0x134020a3a0537053305320a24021d0219041802120f13]⟩,⟨2,0x29badf97e38a7c,0x21011010011,[.raw 2 0x3f75df5 21 0x53905320220021d02190218020d0a0f0137020b04]⟩,⟨2,0x55a77c205c7de,0x121011010011,[.raw 2 0x3775df5 21 0x53405320220021d02190218020d0a0b0a11013702]⟩,⟨2,0x396d7fd470b84,0x120110001110,[.raw 2 0x37d7f57 32 0x13802413a3c374b363735053328302620141d2019021804150c0f020d018c1b]⟩,⟨2,0x18ac742137651e,0x110210001110,[.raw 2 0x35f7f57 23 0x138020a3a0537053305320a24021d0219041802120f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10273.length) := [(0x11b6ae9c9d2110,1,13),(0x12b4133775530a8,1,14),(0x138621e6f2a5e30,1,47),(0x42859973f445dc,2,46),(0x5906b0085e5f20,12,15),(0x4bdc4b6927f8d0,12,46),(0x6587899b78fbc4,13,36),(0x3a1b30ea3f687e,13,51),(0x8eccc1395fb94,13,55),(0x1196316604f33c,14,48),(0xd5585ef2754ae8,15,35),(0x1380e2e7eceeb60,15,36),(0x5259bff3fd9ff8,15,52),(0x33e9400cf05992,15,53),(0x370c5d0b420e7c,15,57),(0x57df6c48b3132,15,58),(0x28f717bc562a4,16,58),(0xce9f13d7471c8,17,17),(0xa4b4eb4bdeeaf0,17,35),(0x7284f5ce090270,17,57),(0x1de0a66ea9f7f8,18,29),(0x69a3d2f337c7dc,18,34),(0xf90af0d0c095c,18,35),(0x1a5272a0a1d176,18,50),(0x509f4d24759232,18,54),(0x15d1e870b890c6,19,47),(0x33960ca814ae32,22,56),(0x2b9ca6ff886f7c,24,24),(0x522f71bd2868e4,24,25),(0x351f035940b0a0,24,29),(0x33cdd9bdbd296c,24,48),(0xcd4149ee9ca5b2,24,50),(0x628c3f1bf798d0,24,52),(0x7f63092355fe6,24,56),(0x5b53157700fdc0,25,29),(0x18f0677225ac35c,25,34),(0xd8d079421351ea,25,48),(0xea11b1a7602034,25,53),(0xaec6b64c406af0,25,55),(0x130fd75433b2850,25,58),(0x2980d55063197c,26,52),(0xb2c14eafd01dea,26,56),(0xa3f1e4a23bd72,27,56),(0x135f039983c066,28,56),(0x346008b2fee200,29,29),(0x29071b9bfbe3f2,29,48),(0xeab7c97aded32,29,50),(0x87a76071ad6a0,31,48),(0x579ea757cbdb2c,31,53),(0x65922b63664e60,32,35),(0x3ea297193cbe96,32,53),(0xcc08d7171d149c,32,57),(0x6a1b5b65b15e9a,32,58),(0x6af11f9ecb58c6,33,58),(0x598470abc759238,34,36),(0xba78e0216ff8c6,34,54),(0x1dcfedb38c5f0,35,38),(0x11d3b23924fcb6,35,39),(0x9af8a65ba73dd0,35,55),(0x4aee5fb4d01aaae,36,55),(0x39eb2baf0c12a,38,53),(0x179f94615a9f4,39,54),(0xe62d59090d08,39,56),(0x736a44855ef1d,40,56),(0x9415edb54e1b4,42,56),(0xeae3d0794587b,42,58),(0x5cc30e7e3679df,44,50),(0xe04935ad0de811,44,54),(0x1b0eb5767c4fd4a,46,53),(0xa03f3581b31582,47,47),(0x21bbba9e6240b0d,47,51),(0x55c1c9c3f639e9,48,48),(0x16d7308c7ccc23c,48,50),(0x10933f8a691beeb,48,52),(0xbeda312a857b5a,48,54),(0x15d378695d4289c,48,56),(0x28063ff69cc25a,49,54),(0xcec2584dda5c73,50,50),(0x10ae84b91dd906b,51,58),(0xb361cccbd50437,52,52),(0xa6273d2ce1b018,52,55),(0x2fa2e0cc1db058,53,54),(0xa869707c5a59ca,53,57)]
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
theorem conclusion : AffineWireTree.Solves t10273 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10273

namespace W113Vega13.C00.N10274
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10274
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10274.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x2134fd82f9f50bbe,0x21011000011,[.raw 2 0x3f75ff5 10 0x132020137020b020406]⟩,⟨2,0x75a67d5007027ee,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x1172cbef45969cc8,0x110010001112,[.raw 2 0x35f7f57 10 0x1340201390133012d06]⟩,⟨2,0xc5771acc2c9ed2,0x210010001111,[.raw 2 0x3df7f55 6 0x13402013902]⟩,⟨2,0x75f9c596aed6f6e,0x110210001110,[.raw 2 0x35f7f57 10 0x1380201390133012d06]⟩,⟨2,0x269a4bf3d64d70a,0x21011010011,[.raw 2 0x3f75df5 10 0x1320204040137020b04]⟩,⟨2,0x3f1039543c45068,0x121011010011,[.raw 2 0x3775df5 21 0x53405320220021d02190218020d0a0b0a11013702]⟩,⟨2,0x271621ace5294ee,0x1101210111000,[.raw 2 0x177757f 10 0x1390138012d06013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10274.length) := [(0x1151c37329899f00,1,13),(0x25c3519b7c364a8c,1,14),(0x75bfb255c336dbe2,1,46),(0x26e36e7dd26149dc,2,25),(0x69f3ddd59bfecc78,2,46),(0x119a3501d0959388,12,15),(0xfae872d03b4ca4c,12,32),(0x6988072b19de96c,13,48),(0x5af881265ba4cc6,13,51),(0x5a3e3043d7ea36,13,53),(0x3436efa55b02912,14,47),(0xc626f2cfb582aea,14,57),(0x2c96f7e3a0d358a8,15,35),(0x8352c87165922384,15,36),(0x121c392526e0662e,15,52),(0x146d5ab43371a73c,15,53),(0x13b8d6dde4a6db7c,16,52),(0x6823bf87b7bd18,17,17),(0xbb0675597e175c,17,24),(0x29f44d30c93ee08,17,32),(0x25537c574d1a022c,17,35),(0x5ef7152cd08f05c,18,29),(0x72ee52c16580dec,18,34),(0xa630e7615743bc6,18,48),(0x144cdc7e1d01213c,18,54),(0xa00b98d7f89906,18,56),(0x838d5cf5e07ae42,19,57),(0xb1316b072855f14,22,56),(0xbded54c8c3c1c0,23,56),(0x6fd7d820827dcec,24,24),(0x4180f86ac96358c,24,25),(0xf12d89443f9e224,24,48),(0x31633abb9b16f83e,24,50),(0x24779290080e3668,24,56),(0x71fddc698b75f40,25,29),(0x74b21cd5c787fd94,25,34),(0x30a7202ca1765974,25,48),(0x37834218c9c09598,25,53),(0x240ab07ca045b518,25,55),(0x4641e0947f66a9f0,25,57),(0x117439120cbadec,26,47),(0x24313e49eb4e9724,26,52),(0x296f91633f19a42,26,56),(0x1416d330dff8f8a,27,48),(0x4713795d97519b4,27,56),(0xc6470a69266f02,27,57),(0x7d1c66738740618,29,29),(0x2e146e4a1a626708,29,36),(0x150022546462e87e,29,48),(0x1a7380ac4912aef4,31,35),(0x3499d152fadab28,31,48),(0x16ea54604bf4998e,31,53),(0x58d8fb73f948040,31,57),(0x1adf40301d5fdea8,32,35),(0x1990561e678c3e5a,32,52),(0x6c341e6d959e9a,32,53),(0x1a934d19ce1c6e6,32,55),(0xa080452c7f95558,33,53),(0x338573572be93de8,34,36),(0x276def22d9815b66,34,54),(0x1bdeaa295d4d528,35,38),(0x63bc993186705460,35,55),(0x1e9b8494f1e1e64,36,53),(0xfb33e00dda5be04e,36,55),(0x270d0ba2fd25c5d,38,53),(0xcb4ac73ddbed9b,39,56),(0x2685602b96cef4,40,48),(0x1b15be455785384,42,56),(0x20137f896544fec,44,50),(0x364f4d1f7a83b519,44,54),(0x22b6d46dd0d096c,44,56),(0x18fb9bff7771cc95,45,45),(0x639ea313a68cb59,45,50),(0x5c4ce893c0f77674,46,51),(0x363abce2b296e4b7,46,53),(0x1d66e4c7541e5e63,47,53),(0x17b7c42c83ec0ab1,48,48),(0x27446e1df11ba3ee,48,50),(0x37a2d90c4d5fe102,48,54),(0x7594e717e0f8959b,48,56),(0x48dbc4e8ff41eae3,50,50),(0x62adcf31c18584cd,51,57),(0xce837191da5b457,52,55),(0x2d7498781612980,54,57)]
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
theorem conclusion : AffineWireTree.Solves t10274 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10274

namespace W113Vega13.C00.N10275
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10275
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10275.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0xdfa1d7c085736,0x21011000011,[.raw 2 0x3f75ff5 10 0x132020137020b020406]⟩,⟨2,0x1fc3a5f036688,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x22ee3dea86950,0x110110201110,[.raw 2 0x35d7f57 17 0x5340a22041e021d021802100f0d013802]⟩,⟨2,0x336f18189d24,0x121011010011,[.raw 2 0x3775df5 21 0x53405320220021d02190218020d0a0b0a11013702]⟩,⟨2,0x70d5484b5ce78,0x110010001112,[.raw 2 0x35f7f57 29 0x1340201e13819376433022a032964241e1d3c1814170a13281202f717]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10275.length) := [(0x337221a1d2024,1,11),(0x178bdc16f1139c,1,24),(0x5d8f6675a5de8a,1,46),(0x2d089836eb711c,1,47),(0x20bd008ce30340,2,47),(0x281bb62054334,3,32),(0x2df03c9ddaa424,3,35),(0x1ec8f521268cd6,3,54),(0x11d27878ef2fa2,3,55),(0x3eb07f11788fd2,4,47),(0x9fd5fe5167898,11,16),(0x928c723d6a7c4,11,19),(0x38accd7d95bb10,11,25),(0x59f7984cbb978,11,26),(0x84815b057c784,11,29),(0x19d5c84786520,11,39),(0xd83ee5af993e8,11,44),(0x1b8e64b6fb9630,11,47),(0x29ada4c782d2ee,11,48),(0x4d2da8f3cf8ec6,11,51),(0x65650b4b6faf10,12,35),(0x1ca4fc594c88,12,46),(0x1ca854f370fd70,12,47),(0x4a24bd43f2bd6c,12,53),(0x4d5726f6e7218,13,34),(0xc1c61298fb5f8,13,36),(0x2a60de10e18e2,13,53),(0xe6a2cfbd9bae8,15,35),(0x31f654b04ffab0,15,36),(0xc2a5fbe22bce0,15,52),(0x1e6dc20e4df60,16,35),(0x12e4ce1847e310,17,52),(0x39f7cfbbba722,17,53),(0x12631b095035e,17,56),(0x3138a379bc90c,18,29),(0x3d5c58bb71be4,24,24),(0x5280a42e17954,24,25),(0x11d4e4cffe6628,24,34),(0x74dc7c184bdbc,24,44),(0x3361880ac9dc,24,48),(0xcd44b438c5158,24,50),(0x109fc973040b90,24,52),(0x456ec6f0e6808,25,29),(0x13bf9edc0fba74,25,34),(0x112e9e132bc096,25,48),(0x1a9d9615fe5e76,25,53),(0x112e9e132bc096,25,55),(0x6fd721ddb3e84,25,56),(0x1c0450ae295fc,29,29),(0x60a4436675824,29,36),(0xc4dfaa9081aee,29,44),(0x3fe9140fe2aee,29,48),(0x53adf58d2fe98,29,50),(0x1b214e2c19422,29,52),(0x14ff34d5fb1ea4,32,35),(0x4245fb81f776a,32,52),(0xe66e0c4e1d79a,32,53),(0xf5f7cf41f4c0,33,56),(0x7b05ee6d751f5c,34,36),(0x1a7e1c7455e29e,34,47),(0x29257b379525a8,34,52),(0x3db912f99454,35,38),(0xe788f80d1868e,35,53),(0x14b44abc5358ac,36,36),(0x1e6e25b29a628,36,46),(0xe0410a3a5819a,36,47),(0x3c68fd0415c628,36,53),(0x3c085e58109136,36,55),(0x5b3602efd508a8,36,56),(0x419ca7fd3894,38,52),(0x381e0ae72b7d,38,53),(0x1ea61195d86,39,39),(0xbd534fc9a80,39,55),(0xbce1e697a8616,44,48),(0x14fb3a32d7499e,44,50),(0x107f2694275b88,44,54),(0x7e91ed1ee3aeb,46,56),(0x260b15446b6b71,47,51),(0x11ca9d7db7e557,47,53),(0x3e2dca42685c4,47,55),(0xe74b8dc205d51,47,56),(0x2fa5935a9a36e9,48,50),(0x57a2a68eebc51,50,50),(0x3c6df9af28ef4e,52,52),(0x3017b757615ef8,52,53),(0x175a1778842190,52,55),(0xe8d5610f67505,56,56)]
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
theorem conclusion : AffineWireTree.Solves t10275 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10275

namespace W113Vega13.C00.N10277
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10277
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10277.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x45b653b269e040aeb456,0x11011000021,[.raw 2 0x3d75ffd 8 0x132020136020c04]⟩,⟨2,0x2df23b48299f10afc9aa,0x110010000211,[.raw 2 0x35f7ff5 17 0x137020533052c02200219021804110a0d]⟩,⟨2,0xa9b77a33d3d29fe0a42,0x110010000112,[.raw 2 0x35f7fd7 21 0x1370205330531052c022002190217021202110f11]⟩,⟨2,0x137289998219259d0f8,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x53732d5360e024c84e0,0x1100100111120,[.raw 2 0x17df55f 8 0x136020c04013202]⟩,⟨2,0x1587678de84bb0d15e9a,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x3e506750e84ec69ac2e,0x1011011000021,[.raw 2 0x1d75ffd 6 0x12b02013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10277.length) := [(0x242503e5e1901536860c,3,19),(0x6440361bac5d17675b30,3,29),(0x7300204a73db6c57b5e,3,39),(0x13e29fc3ccb9575cdfc8,6,39),(0x257846ca5e5ccd97377c,11,17),(0xf9c2542ebdfc234e670,11,19),(0x2cc966479c03f5e70980,11,29),(0x125afd97195b1c180db6,11,42),(0x2818f388cc1f927000a4,11,51),(0x71fcf27f0d352ee446ce,11,53),(0x29410bc157c7fb335750,12,13),(0x76a479b156d301df836c,12,32),(0x71ad3a241d3643d944,12,33),(0x1c2703ce299478937d8,12,39),(0x1c401d32aaf5ebff9c30,13,17),(0x7cba70128ee78aa8ccc,13,24),(0xdeaaa42e28edccb44f8,13,34),(0x1d3da12a470ce808548c,13,35),(0x6b53c35211a59c524b6c,13,51),(0x217cdcab3ea668fb6d32,13,53),(0x9ae72f1c52ed48bb408,15,15),(0x1a69d2c581852815c19c,15,53),(0x4e4f7791d4d425cf18c,16,44),(0x1b037d200bd920ca0858,17,29),(0x5c42861209ebbb6ab58,17,39),(0x3f807f353c4e33e2a89c,17,53),(0x56dce1b05209fdd41cae,17,54),(0x1edb13724d625224082,19,52),(0x6153d228bc5b34f0770,20,25),(0x67b85a6552e462e04e98,20,36),(0x1aaf1471a0562357d514,21,35),(0x13156a8028fc519374be,21,54),(0xdb3c5983b6d00768d944,22,36),(0x22ea27c0ddfd9916ec6,23,55),(0x2c2464b99ce56e310ac4,24,24),(0x68dc1339f8500e956a8,24,25),(0x328fbe75218beb29004,24,39),(0x3a8e0cbe26c1ddc9c4,24,40),(0x1f7148bc54a5b0b4f088,24,44),(0xac97d70bf6bb0f5a26a,24,50),(0x2f42b5467c067f851b72,24,55),(0x46a020a7a1b72a71994,25,29),(0xa6a90753635d04bd81d8,25,34),(0x1718c761a6fd755d1fe,25,38),(0x30d27c9f40151fa2ba,25,39),(0x199b556bc22a31d8a56,25,41),(0x726bbe4716600a9ef48,25,50),(0xb3494f4524c7e2b29a98,25,53),(0x183702d117896f9eaa38,25,54),(0x40367b786b6c64af9ec4,26,35),(0xeb29a6bf032d37f9942,26,54),(0x3694bb6390b28aec059c,26,55),(0x2a8f15a2181f0c20de1a,27,54),(0x30683eb8d9ea26ba8428,29,36),(0xcdd450ed0a8b588f88,29,54),(0x7ae0515c9b838b5e980a,31,55),(0xcbe7fac07761b59e298,32,32),(0x354aee6adec1bf2adf44,32,35),(0xce59c2dc9dac67efecb8,32,36),(0x1fb8b6602c5b2731b080,32,53),(0x1d2fc74ab3ffe95d94d0,33,35),(0x7360acf552a4398177d8,33,36),(0x201f0053115a32136124,33,54),(0x20f608c9774bcbff79320,34,52),(0xa20b0c64ae939640b68,35,38),(0x9ad808efcc19a32b4cc,35,39),(0xbc33ad21a6c09df78be,36,38),(0x3757db0037499875cfa,36,40),(0x1276f1a9f539cd9cb8c0,36,41),(0x253642872b7125256e62,36,51),(0xcd9a7e350c805170a040,36,53),(0x6571809760040cbadbf,38,53),(0x5e386d3183e0ebf7906,38,54),(0x67d778c9927b03231e4,38,55),(0x3d3590782e0615851,39,43),(0x6cf35884a7c7598f97,39,46),(0x6784e87a13a97f81c2d,39,51),(0x5e7966eb4c790a7a0db,39,53),(0x2732d91322467f0b940,40,53),(0x6a8c7527c6a582bbd0,41,45),(0x2d7a4a82c4554b187c,41,52),(0x687eb640d1892ded105,41,55),(0x3adff99a0548bfcf2a4,42,55),(0x1cd1fce62bf75014d805a,52,53)]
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
theorem conclusion : AffineWireTree.Solves t10277 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10277

namespace W113Vega13.C00.N10279
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10279
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10279.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x84d10,0x11011000021,[.raw 2 0x3d75ffd 10 0x1320201380137013606]⟩,⟨2,51840,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13802013702]⟩,⟨2,0x23c1b,0x110010002111,[.raw 2 0x35f7fd5 6 0x13402013702]⟩,⟨2,94845,0x1110010000121,[.raw 2 0x15f7fdd 10 0x1380201370136013206]⟩,⟨2,0x27c19,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10279.length) := [(10256,0,0),(20322,0,1),(20373,0,2),(20618,0,3),(20689,0,4),(20593,0,5),(20477,0,6),(20501,0,7),(20582,0,8),(20623,0,9),(20607,0,10),(20713,0,11),(20527,0,12),(10376,1,1),(20502,1,2),(20075,1,3),(20516,1,4),(20694,1,5),(19758,1,6),(21585,1,7),(20811,1,8),(20807,1,9),(20106,1,10),(20000,1,11),(20219,1,12),(10262,2,2),(20347,2,3),(20520,2,4),(20645,2,5),(20126,2,6),(21092,2,7),(20673,2,8),(20662,2,9),(20407,2,10),(20371,2,11),(20349,2,12),(10271,3,3),(20755,3,4),(20548,3,5),(20117,3,6),(20799,3,7),(20527,3,8),(20510,3,9),(20812,3,10),(20836,3,11),(20248,3,12),(10305,4,4),(20504,4,5),(21031,4,6),(19900,4,7),(20423,4,8),(20470,4,9),(20573,4,10),(20709,4,11),(20786,4,12),(10245,5,5),(20695,5,6),(20375,5,7),(20516,5,8),(20470,5,9),(20469,5,10),(20436,5,11),(20603,5,12),(9602,6,6),(21840,6,7),(20774,6,8),(20761,6,9),(20623,6,10),(20635,6,11),(19770,6,12),(9726,7,7),(20370,7,8),(20363,7,9),(20275,7,10),(20143,7,11),(21323,7,12),(0x17de1e,7,54),(0x1c42f6,7,56),(10248,8,8),(20486,8,9),(20389,8,10),(20341,8,11),(20675,8,12),(10237,9,9),(20389,9,10),(20354,9,11),(20661,9,12),(10558,10,10),(21154,10,11),(20489,10,12),(10599,11,11),(20469,11,12),(0x4312e,11,18),(69450,11,19),(0x81415,11,29),(0x3811cf,11,51),(0x5f660,11,53),(0xe2bbf,11,54),(0x9c76a,11,56),(10051,12,12),(20625,13,25),(84030,13,32),(31187,13,48),(0x5ef5d,13,51),(0x3465e,13,56),(0x79d5c,14,54),(0xb505f,15,36),(0x4b3b1,15,56),(96631,16,32),(67111,16,45),(0x43093,17,29),(4534,17,34),(0x48973,17,35),(17515,17,39),(61945,17,44),(0x27a21,17,53),(0x54f52,17,54),(96406,17,56),(6754,18,39),(0x42ea7,20,36),(0x2f08d,24,24),(0x51f70,24,35),(0x30928,24,44),(74140,24,53),(11817,25,25),(0x1e3e4,25,29),(0x1f4e19,25,34),(1315,25,39),(61103,25,44),(6705,25,47),(37012,25,50),(0xd598a,25,53),(0x35af7,25,56),(0x2d515,27,54),(0x4ed63,28,36),(86933,29,35),(0x91039,29,36),(0x59386,29,52),(32660,30,54),(27382,30,56),(40634,31,56),(19549,32,34),(0x1228d2,32,35),(0x12cee1,32,36),(0x67a5c,32,53),(0x45b10e,34,36),(0x513f38,34,52),(0xa6ad0,35,47),(0xcc60e,35,51),(0x96e91,35,55),(55161,36,38),(0x3a42a,36,48),(0x154bfe,36,50),(0x32806a,36,51),(0xc1bd8,36,52),(0x2a04cf,36,53),(6654,38,53),(60053,38,54),(6706,39,45),(29321,39,46),(8215,39,51),(334,39,54),(42353,39,56),(0x1d6d0,45,47),(0x822e1,45,56),(0x5abb6,46,53),(0xdd5c0,47,51),(20248,47,54),(0x314a5,48,54),(0x10a302,50,52),(0x20a95d,52,53),(0x98368,52,54),(0x89bcc,52,56),(0x65118,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1025,![4,22,12,12,-13,-6,40,-40,-8,-8,-1,-2,22]),(33594,![2,0,-1,-2,-3,1,1,-1,1,1,-3,4,-1]),(490,![9,-35,-12,18,13,-5,2,-21,-9,-9,35,40,-5])]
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
theorem conclusion : AffineWireTree.Solves t10279 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10279

namespace W113Vega13.C00.N10282
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10282
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10282.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x24c666d52174a823459196,0x21011000011,[.raw 2 0x3f75ff5 12 0x13202013a020c020b020408]⟩,⟨2,0x1da3449477cf8c9f3fd006,0x20100111100,[.raw 2 0x3fdf55f 10 0x13a020404012b020b04]⟩,⟨2,0x29d2c96287458b8968f6be,0x120100111100,[.raw 2 0x37df55f 10 0x13a020b020406012b02]⟩,⟨2,0x134ef9b4e6fa2c6f5dbb86,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b02013a020b020406]⟩,⟨2,0x18d9f582b2e709c5e24cde,0x1110010002111,[.raw 2 0x15f7fd5 8 0x134020c04013802]⟩,⟨2,0x149b45a6023d3248071f98,0x110010002111,[.raw 2 0x35f7fd5 6 0x13402013702]⟩,⟨2,0x38e1ea658892a0e6fa127c,0x10010002111,[.raw 2 0x3df7fd5 8 0x139020137020b04]⟩,⟨2,0x273343c57f031b70d1f058,0x10100201100,[.raw 2 0x3ddff5f 15 0x13a02193401290c190a110a0b1e0b]⟩,⟨2,0x18025d0b897efec5465272,0x110100201100,[.raw 2 0x35dff5f 24 0x13a020b04012a01290128012701261421141a461901af11]⟩,⟨2,0x3389735d0187d8f3aca106,0x20100101100,[.raw 2 0x3fdf75f 22 0x13a0202290128012701261421141a0a0e3c0d01af11]⟩,⟨2,0x2a53914ba7745787bc7370,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013702]⟩,⟨2,0x212376642aaacacda217d2,0x11011000021,[.raw 2 0x3d75ffd 8 0x132020136020c04]⟩,⟨2,0x128b245d586bcddf2a48c0,0x1101010111002,[.raw 2 0x177757f 8 0x12d020b04013302]⟩,⟨2,0x1640b2a84492b2e1ab80c0,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x9aa9b9f469b93d44cb290,0x110211000110,[.raw 2 0x35f5fd7 6 0x12f02013102]⟩,⟨2,0x414c619a6f5fbdf409938,0x10101000112,[.raw 2 0x3dddfd7 8 0x13302012d020b04]⟩,⟨2,0xc865668a0d72badff3b04,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af11013a020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10282.length) := [(0x4a494c1772960b194bad10,13,17),(0xb5daa8c3854e177b0b3ac,13,18),(0x2b616bcf91c049412d5c7c,13,24),(0x1075ae12af0b148fec454c,13,29),(0x1baf7529e98aea0a290810,14,14),(0x40ac371e716e20b53b900,14,24),(0xfcb791f37864c3db399c0,14,29),(0x11b42cdd2cc048dc9d328,14,39),(0xecf84da748aa58198fe528,14,44),(0xfc67a296a457fa8778e0f8,14,47),(0x3d976609f254e6f9bac2c,15,33),(0x2e93357f69ec25e656f9b8,15,36),(0xa499953a8434ce94eed976,15,52),(0x7daaeddcf9f6da40cd416a,15,54),(0x255ed8e7fa504c556db1f0,16,24),(0x51a8cff0a84f3d85ad34b2,16,51),(0x65c05040772067f45fe4b6,16,57),(0x15e83922b4eb505395ae0,17,38),(0xc7c638a49b52f78827420,17,39),(0x9862d66f0659ebb53b16,17,41),(0xa2b24c74dfe496166bb2,18,40),(0xc29a6ef7909ffc6808d8,18,41),(0x680abd6f772a722eee2f0,19,19),(0x9b85f19fce0ea115aa7e4,19,25),(0x7d55a11b78229267ae038e,20,57),(0x16334fac1cd111a70bf374,21,36),(0x1893ed3765a425afa546a,21,54),(0xcd9f9af0a962c408834bb4,22,36),(0x1c996733eb1d0941edb1d0,24,24),(0x1b6343f87f43b10290d748,24,25),(0x13bb5121081d20bd9837c8,24,26),(0x2c4687787eae004fed6f4,24,38),(0x165d72d3cabfc50ea7a38,24,39),(0x7d6f952fa105874596750,24,41),(0x1b463b4e4a676a9b5609c6,24,48),(0x1bfd246a2bc08a2b31ce2,24,52),(0x6ee95a193a810a7fa5a4,25,39),(0x217455e19f425f024b45a,25,49),(0x2548a55a05cb1cb3cfa752,25,53),(0x23712ca2c04b8ecb572a8c,25,54),(0xb0a399434783a169e5c16,25,56),(0x53462504c4e00b321ea7c6,25,58),(0x4893f30f521999c3e9e4b6,26,54),(0x9df234d974816cc5e6dd10,26,57),(0x15c82175b167130887c154,27,29),(0x5f657adb33cc00cdd0078,27,44),(0xd0d1874e1075f20919d1c,27,52),(0x2a13d80a99fdade1490df8,29,31),(0x33624428ea8b0eddcab3a,29,38),(0x1e510d36f2da253f6fde4,29,41),(0x181218b05c9e899ca42a72,29,46),(0x29309f373adba7e430d8ce,29,47),(0x477cb553be72c2f9065648,31,53),(0x8c10791e53a43d555f7cd8,31,57),(0xb950b83868da55b3b0862c,32,54),(0x71e6a8a055c416abfbb954,32,58),(0x3ea7c85e117293473f6cc0,33,36),(0x51a2946a0332d474d0225a,33,54),(0x1ea931a948e24929963fd0,36,38),(0x272b78d0c7b2577aa71650,36,41),(0x1ed2237a423edcae6e8742,36,42),(0x6b24ef4d98818c96eaa5b,38,56),(0x200cb65ec2d26f35b42758,38,58),(0xb0a4c2fdc52cd1eab8cd0,39,48),(0x26be28675d66a6edb8476,39,51),(0x444d0d0aeddf8d6f05064,40,44),(0x33e90107f1e0e72ee4c0b,40,49),(0x24c9589e752da6f8c578e,40,53),(0x297aab8e2d014e235825a,40,56),(0x861cd9bd5a48e6938acc1,40,58),(0x267308c112ba609ca12f7,41,53),(0x23498ef8c0e33e5ebbe79f,41,57),(0xa97ab54b51a7d53e1b00d,42,54),(0x1095531694906cf63a86b60,48,48),(0x8bdda77124a57a4829fc16,57,57)]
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
theorem conclusion : AffineWireTree.Solves t10282 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10282

namespace W113Vega13.C00.N10285
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10285
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10285.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,35568,0x1110010002111,[.raw 2 0x15f7fd5 8 0x134020c04013802]⟩,⟨2,0x2867f,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013702]⟩,⟨2,0x3769c,0x11011000021,[.raw 2 0x3d75ffd 8 0x132020136020c04]⟩,⟨2,0x2871f,0x110010002111,[.raw 2 0x35f7fd5 6 0x13402013702]⟩,⟨2,63555,0x1120010101100,[.raw 2 0x17f775f 29 0x13c020a381e352d331e320129062108201c1d08191218021702146e19]⟩,⟨2,0x33eb8,0x1110010201100,[.raw 2 0x15f7f5f 30 0x13c027838463678331431463003291c1d0a1c0c1a24190a171413029d19]⟩,⟨2,0x1fc1b,0x1101012010011,[.raw 2 0x1777df5 10 0x13a02013c0138013306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10285.length) := [(4259,0,0),(9102,0,1),(9474,0,2),(9723,0,3),(8742,0,4),(9191,0,5),(9675,0,6),(8983,0,7),(9035,0,8),(9162,0,9),(8498,0,10),(8191,0,11),(9470,0,12),(0x24239,0,57),(4622,1,1),(9026,1,2),(9339,1,3),(8616,1,4),(9127,1,5),(9249,1,6),(9055,1,7),(9149,1,8),(9084,1,9),(8710,1,10),(9023,1,11),(9336,1,12),(4406,2,2),(8613,2,3),(9336,2,4),(8980,2,5),(8576,2,6),(9135,2,7),(9067,2,8),(9018,2,9),(9508,2,10),(9731,2,11),(8734,2,12),(0x198653,2,47),(0x26a7d,2,50),(0x66bb9,2,60),(4733,3,3),(8473,3,4),(9045,3,5),(8731,3,6),(8288,3,7),(8991,3,8),(9324,3,9),(9163,3,10),(10410,3,11),(8599,3,12),(5085,4,4),(9002,4,5),(8798,4,6),(9277,4,7),(8955,4,8),(9022,4,9),(9826,4,10),(8859,4,11),(8628,4,12),(4538,5,5),(9061,5,6),(9131,5,7),(9116,5,8),(9037,5,9),(8955,5,10),(9068,5,11),(9182,5,12),(4289,6,6),(9123,6,7),(9242,6,8),(9057,6,9),(9229,6,10),(10032,6,11),(8962,6,12),(5254,7,7),(9452,7,8),(8563,7,9),(8513,7,10),(7810,7,11),(10085,7,12),(4601,8,8),(8934,8,9),(8709,8,10),(8587,8,11),(9529,8,12),(4606,9,9),(9214,9,10),(9502,9,11),(8730,9,12),(4942,10,10),(9031,10,11),(8340,10,12),(4298,11,11),(8671,11,12),(0x9256c,11,46),(0xc28eb,11,51),(0x1cbe8a,11,54),(37475,11,60),(5000,12,12),(3326,12,39),(45052,12,44),(0x1601fa,12,48),(0x19d0d0,12,50),(0xeb0cc,12,58),(0x12aebf,12,60),(0x52a30,13,60),(0x4dcf8,14,54),(0x6704f,15,57),(0x1f9fc,15,60),(27649,16,48),(0x75edc,17,34),(49058,17,44),(17288,17,50),(0x7a855,17,53),(0x3a86c,17,54),(65266,18,54),(0x24402,20,57),(0x1876b,21,36),(26698,22,36),(0x22c0e,22,57),(0x232a5,24,24),(68936,24,25),(0x68977,24,34),(5858,24,39),(0x46853,24,47),(0x1fa3a,24,53),(58012,24,57),(0x514bb,25,36),(0x72d97,25,48),(0x26e28,25,49),(0x203bf,26,57),(0x34f4f,27,57),(0x3fbce,28,36),(0x97aa1,29,57),(41580,30,36),(2123,32,36),(0x1fc55,33,60),(0x1ab670,34,57),(0xa691c,35,36),(75222,35,44),(0xaa343,35,52),(0x71042,35,56),(0x7ee8b,35,60),(20282,36,41),(0x10fc18,36,49),(0x393638,36,53),(0xf2e9c,36,54),(6573,39,48),(73549,41,57),(0x5b408,44,48),(0x2aa73,44,51),(0x43846,44,57),(0x9490e,45,50),(0x74f37,46,54),(0x59bd4,47,48),(0x1101f2,47,51),(0x2ea6f,48,53),(0x6b392,48,54),(0x28012,49,50),(0x4b27d,50,51),(0x88137,51,54),(0x6b206,51,56),(0xdd048,51,58),(0x11539f,51,60),(0x8f2f5,53,56),(0x19b37a,53,58),(0xeecde,53,60),(0x8a74b,54,60),(0x1952fb,57,57),(0x93ca0,57,59),(0xef1da,58,59),(0x9acc0,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(606,![13,16,-10,25,-40,4,7,-12,4,5,-28,12,13]),(1032,![29,4,-22,-24,-2,-1,-28,10,8,-3,10,40,-6]),(2427,![5,4,-5,-21,-4,3,-2,40,14,-13,-20,-25,31])]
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
theorem conclusion : AffineWireTree.Solves t10285 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10285

namespace W113Vega13.C00.N10287
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10287.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x5f36770113ddedd883fac46,0x110012000011,[.raw 2 0x35f7ff5 28 0x13d020a393c3705353c3302260220121a0419061802152011018717]⟩,⟨2,0x6c867a0a16e2a4af29e6666,0x110021000011,[.raw 2 0x35fdff5 22 0x13d02012a01290128012701261421141a461801af11]⟩,⟨2,0xe060da5d59f9ea632d06c0,0x1110012000011,[.raw 2 0x15f7ff5 27 0x13d020c04053c05391438053305300620021a04180411040e1e15]⟩,⟨2,0x9cc9d2fffdd9fd4a44b3d24,0x120011000011,[.raw 2 0x37f5ff5 21 0x13d0264353233022a0326642214201e180a117d11]⟩,⟨2,0x3818457951d720146ac36fa,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13b020138020b04]⟩,⟨2,0x4a806248dd0a0eba5982dc8,0x1110011000021,[.raw 2 0x15f5ffd 12 0x13d020c04013b0138013606]⟩,⟨2,0x1d20a0f91af724985f16a5c,0x10010002111,[.raw 2 0x3df7fd5 8 0x139020137020b04]⟩,⟨2,0x6ad37c492df87f834bb4d2,0x1010010002111,[.raw 2 0x1df7fd5 10 0x139020c040138020b04]⟩,⟨2,0x3a7f4245b6783c7191d39d2,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x3d0bfcd672678bc9d5abd8,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0x3adc9b98920c484c74dae74,0x11011000021,[.raw 2 0x3d75ffd 8 0x132020136020c04]⟩,⟨2,0x1a62ead6f7d5f477cacab8c,0x100121111000,[.raw 2 0x37dd57f 17 0x143d053705360220061802120a0d013b02]⟩,⟨2,0xb8c1a2fd3aa49f823bec48,0x1100100111120,[.raw 2 0x17df55f 8 0x136020c04013202]⟩,⟨2,0x833d7c078f0e4663654fc4,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10287.length) := [(0xf5f1f7213562c817cd8ff2,11,39),(0x1d8fa3a31bf45a7315e61e,12,42),(0x20e00631edfd09196fe0320,13,19),(0x2683a3840ff5b1744c0f48,13,29),(0x1683390b3bd257dfc895024,13,32),(0x5f7afccfb6fa2bf1eeb8e8,13,42),(0x37309b16a3a94e60e44c668,14,29),(0x282bccb03027bea95f9844,15,41),(0x2e8d04cf6430ad5d2f2c728,15,51),(0x106fa693ab54591b85f7c21e,15,57),(0x719cdfb4a4cbd87f68e6cc,16,24),(0xeae275c21f86a7b0255ab8,16,26),(0x2ca69b949d0887672b718c8,16,33),(0x2716d40bd2f5d0fd3dd1bcc,17,17),(0x5d973703d7c759f1dde4dfc,17,19),(0x6e361da0405a5b133e7a004,17,32),(0x1e4b4a55ee8b22b74b0638,17,39),(0x75a03ef2436d2a75aa3777a,17,53),(0x1ce5bd1d13f68156016bf20,18,18),(0xe21bdfa9ac5f1d020f118,18,39),(0x46821f65b906b3dbfc7d548,19,19),(0x50f026fbb9a2b4a05108a8c,19,32),(0x2f23f3f0e828a7842b8001c,20,24),(0x864379689d2abdf14adbdf4,20,36),(0x452f32cb07fb2f0bc44c0ee,20,48),(0xffe66645d07d66850ef1c4,21,25),(0x2c47bb41b9c54eda3ec36fc,21,32),(0x49cd7795e6c442405e9c684,21,51),(0x182a593334b857066295238,22,25),(0x7bfc0a005e47a16068adde4,22,54),(0x7520b58489699958886b11a,22,61),(0x8678e582d64e59cff38b78c,23,34),(0x8f0eb4a7f2fa7bdd195404c,24,24),(0x729379ea0dc950c50c5fe4,24,40),(0xb8ee273d4a859df8d0edc4,24,41),(0x1050b6f268ccb84289eb661c,24,57),(0xb982a9e3bdd4ea60795302c,25,53),(0x361a8ba371e70cc5330c4508,26,34),(0x13a6c8492a362c597ea89802,26,51),(0x1a8906362737476d0390812a,26,53),(0x888697636ea3dc1be2127e0,26,57),(0x26fa21d161f035064c87c38,27,51),(0x32299ff12012f981d015278,28,54),(0x106fa693ab54591b85f7c21e,28,61),(0x1c0c1b4bab3f3d4c65a0d80,29,29),(0x468831262097c5ecbffc3f0,29,32),(0x1b2b0c8dbe94b2bc9988f1a8,31,34),(0x112cfc8d1093f01a05d8e93a,31,51),(0x103fff380f1abb36a399ed3c,31,53),(0x263944a5e6423ddc633d7a8,31,57),(0x1e7eadf673d6caf84160974,32,32),(0x1c53b62987ff836b7fcfaf4,32,33),(0x38eeeeaf3af891bf1e65a,32,39),(0xad5a14c88208a5179c911fe,33,53),(0x437972990b06285f8c36df6,33,54),(0x7b1c908ca022a9fdb83520a,34,38),(0x79153f1ae952d2a73e95e2,34,39),(0x1836acf11966184d616fdfa,34,40),(0x521d54f5dd56aa9e8b50e84,34,41),(0x107b18e2c2acff5fcefa9aa,35,38),(0xda0efe9dc9436c8676ba94,35,39),(0xe4f9f4914a16acc02dbd50,36,40),(0x2a75d8fbb839fdb11abe44e,36,41),(0x2710814da50830041c9029b,38,51),(0x296ec8e935edd45fb94c96d,38,53),(0x39318768542170dd0c6d95,38,61),(0x113c70211117c1e5524b225,40,53),(0xc60850bb9a9965b4c863e6,40,56),(0x55d2657dab080b04dd0db5,40,61),(0x5f912d26c579844fb0f70f,41,53),(0x1fce390684dbdf4823054a,41,54),(0x336112b61157dba37b49dbb,41,57),(0x1423835e95e1ef78c452c39,41,60),(0x1f52bad8d43c1d7f6b6a68,42,51),(0xc33dfdb20d8b960c7d8f38,42,53),(0x15554a8f011877402104d09,42,59),(0x42e669cc4f2c7fd81f073d,42,60),(0x1bc46d5e266afb77418976,42,61)]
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
theorem conclusion : AffineWireTree.Solves t10287 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10287

namespace W113Vega13.C00.N10288
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10288.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xdcb54c4a66cbd3ed592,0x112011000011,[.raw 2 0x35f5ff5 8 0x132020b04013d02]⟩,⟨2,0x1aba9dbfa54e31eaf62e,0x12011000011,[.raw 2 0x3df5ff5 8 0x13202013d020b04]⟩,⟨2,0x5999d099599dd339e1e,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x11434d4d8d6dade9b6c,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13b020138020b04]⟩,⟨2,0x503503c6d7c93e0d8da,0x11011000021,[.raw 2 0x3d75ffd 8 0x132020136020c04]⟩,⟨2,0x4a498f21fd48a2a602c,0x1102100111100,[.raw 2 0x17df55f 8 0x13d020b04013202]⟩,⟨2,0x9415d7c57c3e42c7cec,0x110010002111,[.raw 2 0x35f7fd5 6 0x13402013702]⟩,⟨2,0x76bbe4e134d8d75a3ca,0x10010002111,[.raw 2 0x3df7fd5 8 0x139020137020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10288.length) := [(0x44445347c3b143335d0c,11,19),(0x54599af10e479d25a8a0,12,17),(0x6e0ecc550a2e290d9d0,12,25),(0x193e1c3737c8656d760,13,13),(0x3f6f03dd505ca637550,13,16),(0x4dcae0c8e4ecf45fd30,13,29),(0x383ecb47cf2bf03927d4,13,35),(0x9c23b0c5786cbc48a1c,13,52),(0x82447627892ea250e88,13,53),(0x1b24f8e405b196d606fe,14,58),(0x6fef4dc49abba03490,15,16),(0x83e8ecf9c2ec6728a054,15,36),(0xc7c60474d9081cd0c00,15,44),(0x1937a29b94533e20a6f2,15,50),(0x15a5827f99b8e7c368a,15,54),(0x8e70c2a5edb77af48c6,15,57),(0x1c35ef193306cee448c,16,45),(0x14dcdca0226a3e562df2,16,46),(0xa3b74dff14d2f015434,16,57),(0x2e4ac01935003af8a108,17,54),(0x12d64cb773b221e9193c,17,60),(0xbe2de1d16250573dc30,21,35),(0x8aee548d838f0d20e10,21,36),(0x4330385b170acf3f5398,22,36),(0x6fd9c6abefa6152678c,24,24),(0x130f87cf48b21f62fc94,24,34),(0xdf3a6d957f4be493252,24,44),(0x1780a29a0894d1cc87d6,24,48),(0x201bd5383676426532e4,24,54),(0x206d942bec03ed67c08,25,32),(0x798350dc2ed2c0cb9df0,25,34),(0x16a0fb60b26099d411d2,25,51),(0x2e9b42efad74733f3f9a,25,53),(0x18b1b389920af2332dea,25,59),(0x29b9860f260ae9e41870,26,36),(0x4a3a2d3bb9bec3159b8,29,29),(0x895530d7f375e75734f0,29,36),(0x273546589b5f496f16b8,29,46),(0xaecf78d1edf69e7566,29,47),(0xacb1ae89c3193e0ade6,29,50),(0x5a0004bd8adfa9495ae,29,52),(0x22d25600f78313759804,31,35),(0x1909374db470ae73bffc,31,53),(0x575557783f24c02d6964,32,35),(0xf6943775d603da7ae,32,39),(0x2996780316c39df72ad0,32,43),(0x1147e072b1cb4fca3cda,32,53),(0xcb3d69bf7cd40835558,33,35),(0xec3d2204937f3e2be0c,33,36),(0x269544376fbaa4ef94c,33,54),(0xd5dcdfddb99be12720,34,40),(0x4ab24b5d95b3796ce42,34,41),(0x2a539f3b53d274da23e6,34,47),(0x523c05a91aa11db67388,34,50),(0xed4f74ef91d08dcc9818,34,52),(0x5af091f9bb273e93d300,34,58),(0x3991870e371c336bb04,35,39),(0x1217c4e562e4e086f80,35,40),(0x23b0d4b311a7d0e6036,36,41),(0x8f6fc62fe8f3cbf604,36,42),(0x56f9b1857cbfc473e,39,45),(0x2c8c0024f354248aee6,39,51),(0x2a107b11ff3423a938,39,53),(0x2b5f5ba0ad36a3db6d3,39,59),(0x3c17d9dee84f8577c85,41,50),(0x47bd86e1f2e5021258c,41,57),(0xafaed7352d9bf28b755,43,53),(0x29747857c26d5ac3f49f,44,45),(0x164fdc3624c250cba75,46,46),(0x4fbae751d2396b7433a2,46,51),(0x3233f4d45a1c5f5d8298,46,53),(0xb1c56c3c7aa70fc6f1f,48,48),(0x3a4d6949e421be059c82,50,53),(0x1b427914845fb490bfef,50,59),(0x3646aa52807d80a726f3,51,57),(0x508233f0bc67a33d2395,52,52),(0x2f4c8bd9b7ef7ab1053c,52,54),(0xc3e476a1e86fbd8cdad,52,59),(0x1b5b21c4b6dfec30e0e1,53,57),(0x4f05381508bfbf6a06c,54,54),(0x532db5622cd6122b18f,54,61),(0x322283c848c9547ba730,57,59),(0x1cacfb788e7c378ddbee,58,59),(0x2ddc7b5b939629efe294,58,61)]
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
theorem conclusion : AffineWireTree.Solves t10288 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10288

namespace W113Vega13.C00.N10289
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10289
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10289.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x78de11111960f57bb89c,0x11012000011,[.raw 2 0x3d77ff5 10 0x13202013b020c020206]⟩,⟨2,0xdf15a8b1bf59014e6838,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02013b020204]⟩,⟨2,0x2ff4ecbd4bcf7bfac2e4,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x301ec2282879a20d3a5c,0x11011000021,[.raw 2 0x3d75ffd 8 0x132020136020c04]⟩,⟨2,0x4e6db7a740b13306a56c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013702]⟩,⟨2,0x11be5f8cf9a9f30e9348,0x1010010002111,[.raw 2 0x1df7fd5 10 0x139020c040138020b04]⟩,⟨2,0x35741e5641034ba95ba8,0x100102111100,[.raw 2 0x37df55f 8 0x13b020204012b02]⟩,⟨2,0x19f6f101d3ba946f6f74,0x1100102111100,[.raw 2 0x17df55f 10 0x13b020c020206013202]⟩,⟨2,0xc4f636f72eab74b2070,0x1101010111002,[.raw 2 0x177757f 8 0x12d020b04013302]⟩,⟨2,0x3a250416a940d7eb4fb8,0x10010002111,[.raw 2 0x3df7fd5 21 0x13902193b05350f2c0a25021804130c11020d2d11]⟩,⟨2,0x2619a1f15dedbf73bff4,0x110101011020,[.raw 2 0x35ddd7f 12 0x13b0135012f060130020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10289.length) := [(0x352dac18e8885ba94f16c,2,54),(0xce70775058e589630aa0,11,17),(0x11e0f2816ba16241d4c30,11,24),(0x251de8a4c5084a393500,13,16),(0xcbd987188bb07b46762,13,41),(0xb56407f72caf5ec2724,13,47),(0xf721b76e556ecfd34078,13,50),(0x1ea4d29c516a64fdaef8,14,14),(0x205d3da9bc6f08bdac,14,39),(0x45b5237f24c4797820d0,14,54),(0x4ec56683f240d8046a64,14,58),(0xa7f260f0c7ceee84688,15,16),(0x3d1c9f26acc579c08e28,15,34),(0x1632b0d4be19d40ec5304,15,57),(0x6f406460414a6174af70,16,57),(0x1602eb50421125483c3d8,17,54),(0x1244d44209c53cbc270,18,29),(0xde9534e90b537e612488,19,53),(0xc2ebd2a2938c30f6efb8,20,36),(0x12b8f5cd8b58d855bcef8,22,36),(0x5316609eaa40a9b62cc0,23,34),(0xc3751fba07f5e5f60160,24,29),(0xfd57b0d40cad1225b0,24,39),(0x139a4f73b3c7a8fceb12c,24,44),(0x3e173a2e8d8b5aa40a0c,24,48),(0xa569eb579b10409a0d60,24,50),(0xa641bb7a83c6a8a442f8,24,58),(0x84e08bf17845b8ee9914,24,59),(0x17cca32c34336ed23ea0,25,25),(0x106650f03f87840209df8,25,34),(0x123275faaea1b0abb110,25,35),(0x1f314446b2ee08611c58,25,53),(0x1c76baf7a333e08f53d90,26,34),(0x20b7476b42ced7d185e0,27,29),(0x8e3625b0f38df65c872c,27,48),(0xf0356db101055735d3cc,28,59),(0x9c71d2a480825647790,29,29),(0x1d12d56d4ef09d5b63358,29,36),(0x25cb27a73dccac92026d0,29,46),(0x15251aba9b40b9bf323c,29,48),(0x1093c9d603ce1855cfd4,29,52),(0x4ba980d420ce34ca8a10,29,58),(0x20f93984fa29b9b27a324,29,59),(0xbe3cf0be4db40828c288,30,34),(0x6bb4aa388fa91cd1d258,30,57),(0x17785e9217ce339a18ea0,32,35),(0xd0fbadbcbfa39fb23754,32,51),(0xc08a2163a48f36c25814,32,54),(0x3194384f7ca39f192064,32,57),(0x13161fc7fb8e33f586858,32,59),(0x66054b0688f2cc125750,33,34),(0x64a58e7d3251aaca8ae8,33,52),(0xadcdab6d1bd15fd724b4,33,53),(0x5b58254a30da2facc30,33,54),(0x253d885dde148590183c,34,38),(0x1772f703e055a98bc1d4,34,40),(0x2fa3bb51e63efffd2722,34,41),(0x25283dc1056332ab46f8,36,38),(0x15cfd7e4e43484cf1a14,36,39),(0xada48e2df4c847fc470,36,40),(0x6170e516b8ef9f9152f6,36,41),(0x298ed3cbf49e5ab7b708,36,42),(0x3bd55b43cbecece85d500,36,53),(0xf3b5fa678469fb1eb40,39,48),(0x3be2ac964df6dec7afe,40,50),(0x8e7f321e8b9b309108b,41,50),(0x5b9ca48be4372fcfdf19,41,57),(0x272599220c8f4be67190,42,58),(0x12634f82367c290b5d696,44,45),(0x2f7ee98e50755d14ee63a,44,58),(0x70e628ccf5a10a76605e,46,53),(0xa672ad8f6a974e923906,48,48),(0xa627aa156a8d45b19bc4,48,54),(0x866112dd6ab9c3e1c656,48,59),(0x22f0e5b76ebba62d7ab8,51,51),(0x6a2bf53130665c2090c2,52,52),(0x7851b3a007540a606d0e,53,54),(0x18d7914926a7f939526d6,53,58),(0x32e0d659d4dd667a6c030,53,59),(0x5c2c98b9532c82dab6406,57,57)]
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
theorem conclusion : AffineWireTree.Solves t10289 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10289

namespace W113Vega13.C00.N10294
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10294
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10294.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x13fff2a6d730e2a624,0x11011000021,[.raw 2 0x3d75ffd 8 0x132020136020c04]⟩,⟨2,0x35ad23bea4a96ba08,0x1110010002111,[.raw 2 0x15f7fd5 8 0x134020c04013802]⟩,⟨2,0x1b3ca1f711b86a328,0x1010012000111,[.raw 2 0x1df7fd5 12 0x13c020c0401390138013406]⟩,⟨2,0x1b80fc60bc7749528,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0201390134013306]⟩,⟨2,0x5567e7e10ed56a5c,0x10012000111,[.raw 2 0x3df7fd5 8 0x13c020139020304]⟩,⟨2,0x71478e640ae98209c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013702]⟩,⟨2,0xa3b1f5aeedc3ed04,0x210010001111,[.raw 2 0x3df7f55 6 0x13402013902]⟩,⟨2,0x1b02eb33620b99be0,0x1011011000021,[.raw 2 0x1d75ffd 6 0x12b02013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10294.length) := [(0x343acb2fb517e2c9e0,11,26),(0x524931a0c4e10474,11,40),(0x73dec976001b8dd08,12,32),(0x29dc546510159a040,13,17),(0x1ef8612a8c79b6668,13,24),(0x1ef93967b1f9d8705c,14,47),(0x3124c6966fc62257c,14,54),(0x3444246c462b3eb0,14,59),(0x3c62f7737b8ba8c1c,14,60),(0xf215b816721af7180,14,61),(0x33365b99889a04dd2,15,15),(0x6627bbf1d59187346,15,36),(0x1a714f8765323206a,15,46),(0x17a72f92136de7a053,15,52),(0x282a39934c5dff2bc,15,54),(0x8466c2aeeefd25fdc,15,59),(0x10bce7899f228ad3ba,15,60),(0x4a3a0d5b43ae23891,15,61),(0x16236318f6126c3e0,16,17),(0x331dc9d3701799a28,16,24),(0x3c560f00c0d95b3a0,16,32),(0x2e556c6f5b077fc8,16,36),(0x64cc9c6ffdfd66c7c,16,51),(0x64464c385d5b4f38e,16,52),(0x3b76a8923fad5bf34,16,60),(0x4f1918711ff042d72,16,61),(0xf226cc84a22ca1ac,17,39),(0x10f6997c78c5bb728,17,53),(0x390dcedfb65b1304,17,54),(0xbb0954825b1f94ce4,17,58),(0x13c51e319c3ea23fb6,17,61),(0x43b1e3a29b16dcb54,18,44),(0x46c5a76970d84c642,18,52),(0x102220da5ebc851b6c,18,57),(0x279cd3a5c53649ca30,20,36),(0xdb205588eb3e5dd8c,20,52),(0x8ff02751f69343238,24,24),(0x16169d13380ccf1e0,24,44),(0x19395064f1c8850590,24,47),(0x2624d95a062b04f9c,24,54),(0x1195d7037ca0b32754,24,61),(0x3e5075854008d51d68,25,34),(0x1322eb297940e79330,25,53),(0x585091f5f9efc8d60,25,57),(0x17dd5ca084db55b2a0,25,61),(0x17bd997358932a6cf0,26,52),(0xa6f955e7c6231de44,27,52),(0xb3031e5568e3d0ae0,28,57),(0x58be8911c50ff1898,29,36),(0x34edfab027943b7fc,29,52),(0xb46d1c1e31c80a680,29,54),(0x41b04fb917fa0c8c,29,57),(0x1072c0dfa0b36127aa,31,61),(0x95b447887c86dd9b8,32,32),(0x2f4ff65235c4f0fa5c,32,36),(0x3082872646f58138,32,39),(0x269fe4f9f12a11830,32,58),(0x650c594aaf49e1204,32,60),(0x4233a3942669e1d74,33,52),(0x4f4a020aad8627d38,34,59),(0xfe3cc02283b8e30,35,38),(0x1823d0f8232ceaab4,35,39),(0x42199fec133b4902c4,35,51),(0x56113324ab08906010,35,53),(0x239e1467bfd34c9d8,36,40),(0x3a88a78c139817f9e,36,41),(0x5914bb938538d8cc6,36,42),(0xb76e6982921a845b7a,36,53),(0x3bdef1ed643b9f1d0,38,61),(0x28188fc57c6e0840,39,58),(0x41dc0d747e0708c2,40,52),(0x323f82b7905afa44e,41,52),(0xa6705c12eda96f73,41,61),(0x2ad6f78da582a389,42,52),(0x87a89b67e5e05d26,42,54),(0x3f33e9daa4793cc7,42,61),(0x182df1e6a02fcfc3ec,44,45),(0x9a22d17aa168bfa1e,47,51),(0x1969c2fe31723e4dcd,47,61),(0x1a5af4a32d96740b50,51,58),(0x42dcef65a5d3f1daa4,51,59),(0x1e91546b189c20e71a,53,58),(0x932bfa6f0ed044e,53,60)]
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
theorem conclusion : AffineWireTree.Solves t10294 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10294

namespace W113Vega13.C00.N10295
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10295
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10295.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xc2261170ac43dd88,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13b02013d022204]⟩,⟨2,0x41d344f25ed8af562,0x110120101100,[.raw 2 0x35df75f 8 0x13d022204013b02]⟩,⟨2,0xea46b158484124ca,0x1021001010011,[.raw 2 0x1f7ddf5 12 0x13c0139013506013d022204]⟩,⟨2,0x3eb83316e2d3fffd6,0x11011000021,[.raw 2 0x3d75ffd 8 0x132020136020c04]⟩,⟨2,0x37b905a78a9387a8,0x110010001112,[.raw 2 0x35f7f57 10 0x1340201390133012d06]⟩,⟨2,0xea8f5ed729b4c982,0x110010002111,[.raw 2 0x35f7fd5 6 0x13402013702]⟩,⟨2,0x2ad7152286e6c2a9a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013702]⟩,⟨2,0x2876bde1b352c9ab6,0x1110010002111,[.raw 2 0x15f7fd5 8 0x134020c04013802]⟩,⟨2,0x6ca78026181d15da,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0201390134013306]⟩,⟨2,0xfa52677ca7659806,0x210010001111,[.raw 2 0x3df7f55 6 0x13402013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10295.length) := [(0x1c6896eddb4178e58,2,13),(0x1da2beeb37afe3b38,2,54),(0x4b7b8ec8eb045d2d8,4,53),(0x14fbd1c1e7b1e90ba0,11,51),(0x31ceeaf5cce8ad354,12,16),(0xb9de0ca43d18d22a,12,39),(0x61179dc0b7b015902,12,44),(0x26ebd1260fbcece7a,12,47),(0x5f1b10f725a852dc8,12,54),(0x3a94ad6f107d10e7de,12,59),(0x3e04abd1afe310d0,13,24),(0x57865cda247821e6,13,48),(0x50ade9666fe673e16,13,51),(0x16ba5535fa03a1fdc,14,48),(0x39657ca3beb14eeba,14,52),(0x998fbf604f4d37ac4,14,54),(0x25ea781015e34d67a,14,57),(0x5dbe8bef28a9185c,15,24),(0x8ff7b51952c877e2c,15,52),(0x38a9438f34df38a0e,15,53),(0x521845c150055a3b8,16,34),(0x18e7757ae674569aa,16,48),(0xe2370d9bca716986c,16,51),(0xe22bd412a5561266a,16,52),(0x144535a4d47e9500,17,39),(0x3598716ba91802c4e,17,47),(0x5ae69d9e782a473fe,17,53),(0x430f511b65874d192,17,54),(0x1a42abbde460eecf4,17,57),(0x32b37759590708dd8,19,34),(0x111fa2a47c761ac4c,23,34),(0x1b9da12e2d01528f0,24,24),(0x8f2dac170e913fd84,24,34),(0xad90306ee7bfe8f10,24,35),(0xf95f053e7a726f7be,24,47),(0x28ce7b35f24d42170,24,53),(0x130bc780a97a464c6,24,54),(0x17bdb08424c015baa,24,59),(0x12c44f3c5f94fed52,24,60),(0x825b54a8c55f5234,29,32),(0x40936f43d2029d1a6,29,51),(0x12bab595467819595c,29,52),(0x2391a01846943aed8,29,57),(0x20c8d2efa71f8e0a4,31,34),(0x9f62efdf5c822a44,32,32),(0xe2daf865cd26ae870,32,36),(0x3352a95e54c90b116,32,53),(0x18e7757ae674569aa,32,54),(0x874040368b016fc668,34,36),(0x27c255feb9ca55b0,34,41),(0x1268727954fac22c4c,34,48),(0x43dd72e44a023c73ae,34,59),(0x48cd4ba584e7a3c0,35,39),(0x40ae9e77c269965c4,35,44),(0x5513ec7f3c6cd9fb2,35,48),(0xc6823e91c37d9d332,35,54),(0x1f8ceeaac0e093152,35,56),(0x6f5d11181ca2aad48,35,58),(0x26b7b53a63317f0,35,59),(0x974ebd301957f764,36,40),(0xa202f0f7d6fc29f34,36,44),(0x1086613d03e47a773c,36,49),(0xb06c17a54c6c7e792,36,51),(0x61c7c0c68e142a4f6,36,53),(0xf3bab9c352937e38,42,52),(0x1056b5132b1a725717,44,49),(0x231a043384de3b718,45,53),(0xf7b5294bbce00c3c7,46,53),(0x8c9b620be4927a154,47,51),(0x262fa2c6c88288ed2,49,50),(0x961b3f922f6a59cf,49,57),(0x45c77177301deacb6,50,51),(0x204e37705318a71fbc,51,57),(0x2c45605183b1bc478,51,61),(0x2257574c767557ae0,52,52),(0x15510337f0613ba40,52,54),(0xcbf0c5c8f909737dc,53,57),(0x1f1c2c0cb20c252b19,53,59),(0x1b6b8ea3321d008c16,57,57),(0x2e8acf2bf1a580ac46,59,60),(0x17626012009da56a48,60,60)]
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
theorem conclusion : AffineWireTree.Solves t10295 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10295

namespace W113Vega13.C00.N10296
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10296
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10296.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x60290d81020f2fe32f8,0x12011000011,[.raw 2 0x3df5ff5 8 0x13202013c020204]⟩,⟨2,0x94b4fe2fdd35f5c18,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013702]⟩,⟨2,0x4793a7ae8bfcb7e724,0x210011000111,[.raw 2 0x3df5fd5 6 0x12e02013c02]⟩,⟨2,0xecfde1d5760c14db0e,0x11011000021,[.raw 2 0x3d75ffd 8 0x132020136020c04]⟩,⟨2,0x10e592fd4a28e6b041e,0x110010001112,[.raw 2 0x35f7f57 10 0x1340201390133012d06]⟩,⟨2,0x18bb29d2a79f1f07622,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d02013c0133012e06]⟩,⟨2,0x50def79189d017433c,0x1102100111100,[.raw 2 0x17df55f 8 0x13c020204013202]⟩,⟨2,0x213b84895e8a078b9c,0x210010001111,[.raw 2 0x3df7f55 6 0x13402013902]⟩,⟨2,0x93d62cb4163e55d5e,0x1011011000021,[.raw 2 0x1d75ffd 6 0x12b02013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10296.length) := [(0x6691520dedc123d34d0,2,54),(0xf7862de392294baa64a,11,48),(0x155fc09e09c8aacfdc8,12,23),(0x9a774f88b2a5590438,12,31),(0x3688d9a7e2552906e40,12,33),(0x65762ba12ea3059338,12,39),(0xf1cbeb280184fc970,13,35),(0xab371a888fee5dd76c,13,53),(0x309bad191078b800202,14,48),(0x23f8018107d6368c7b4,14,54),(0x1365bf57d0561d677fe,14,59),(0x7cb6b6d48ee1c3f2268,15,36),(0x6e8c5ebb59c95e27592,15,44),(0x1dabe5d27fbbfc5420e,15,47),(0x13a3f86406c01527eb2,15,50),(0x4161d16537a69fbc0,15,52),(0x16757edb66c66cf01a2,15,59),(0x12ff04f175d6f0f62f8,16,45),(0x531979ebb600d8ce16,16,52),(0x2bea728a84f92de696,17,54),(0x789d158116f532afc0e,17,58),(0x5aee478d52348384346,17,59),(0xd3de2df9d0cb476352,18,60),(0x204e0df255fbabc9b24,19,57),(0x37679e9f0ef7bf9eaa,19,59),(0x15178f1e762a3241972,20,46),(0x5a7f0feaf049fdec480,21,36),(0x157b55cf3a78de65fbc,22,36),(0x1b1929235190ba3b91c,24,36),(0x8b9773bffae8d427c5e,24,48),(0x30371cfea792bd588a2,24,54),(0x693fe6e31c5e162bf1c,24,60),(0x170969ab3d7356e0fb00,25,34),(0x52bd8fdf9b386c8c824,25,35),(0x2e3e8f322b875450e8a,25,51),(0xb71d172596eed5ad662,25,53),(0x5d615cee4355821acb4,26,36),(0x6f285333a499182e896,26,52),(0x40707b899c1edb229d8,28,36),(0x50364b3a83c5cf17e8,29,29),(0xd4d8e33fef8ed3bacd4,29,36),(0x62fa62d024ec04221a0,29,46),(0x589fae657668c3add0,29,57),(0xaba6090d28549974f8,30,53),(0xf4e9005d75d01e06b30,31,34),(0x94b46a2be7f2d24d8,31,51),(0x8674dd19c288434382,31,53),(0xbc30ab5d0b6c137a8ac,32,35),(0x3bda204c1e512c3afde,32,51),(0x35fb80cac9a5f6e32aa,32,53),(0x35aef783e670731034,34,40),(0x112317efedf02c44f8fe,34,50),(0x2b56787ae5b15d504ce,34,59),(0xaf96ae7ccb50291202,35,38),(0x85d83d746799953096,35,39),(0x4e7b7a88c60375c2a8,35,40),(0xdc2708885034ccc27e,36,38),(0xd8ac4fa9c7a0d54a4,36,42),(0x8bef11f96b0b7d5f1f2,36,53),(0x6e774b80816816be9e,39,51),(0xd6e5b3dd92d62edd,40,50),(0x2167e968b64a7e8cbe,40,53),(0x5f70941298a1f465e0,42,46),(0x4bed0f4635357947aa,42,59),(0x208f1b7010dae57b51e,43,50),(0x25a3a57605d2fd6fda,43,53),(0x1e16b8c1701505705fb,44,53),(0xa3fad5ecbaa32e6b9e3,46,53),(0xd1d50b6568713b8c028,48,57),(0x38c71b4118c827e9ae3,48,60),(0x14cd5a290ddcbdfc9b5,49,59),(0xd07c09897165d5a48a8,50,50),(0x130f40bda493f592b109,50,53),(0x1527a701f33a6ca7c81,51,51),(0x431aa98fc71158e37de,51,58),(0x70a870a29fbc32c02dc,51,59),(0x3fa03607e3499ad97cb,52,52),(0xdb43725c44c7a8aa80,52,54),(0x5a712e00364da412ee,53,58),(0x2f7d8c5ba6995a6776c,54,54),(0x4d2d3058481c264b8b5,54,60),(0x6d9380bdd1345a856e8,58,60),(0x51d7dc908b072bf3567,60,60)]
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
theorem conclusion : AffineWireTree.Solves t10296 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10296

namespace W113Vega13.C00.N10297
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10297
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10297.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x9b22e2605020b981c6f709cf2,0x21011000011,[.raw 2 0x3f75ff5 10 0x13202013b020c020406]⟩,⟨2,0x42d5c3802ab5c2c33253a468,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b02013b020404]⟩,⟨2,0xc06d043453e3f120e1a78c9a4,0x120100111100,[.raw 2 0x37df55f 8 0x13b020404012b02]⟩,⟨2,0x9b2fad77fb6bb2409585dee1c,0x110010001112,[.raw 2 0x35f7f57 10 0x1340201390133012d06]⟩,⟨2,0x1c4ae62bfc35d6e1f4b84f734,0x1110010002111,[.raw 2 0x15f7fd5 8 0x134020c04013802]⟩,⟨2,0xf3469fecebeab0ce10f9c8ec,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x62746299b9fc3f9fb8593ebd2,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0xa7ab120d425f9f2c8ffe5d368,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013702]⟩,⟨2,0x854e81a598933d95889d93704,0x110100201100,[.raw 2 0x35dff5f 22 0x13b02012a01290128012701261421141a461901af11]⟩,⟨2,0x5c52056feefb11373707c6d60,0x120100101100,[.raw 2 0x37df75f 25 0x13b020535053305320a2b0221022004190418020f060d1915]⟩,⟨2,0x519b83841a8fabf45c66daff0,0x11011000021,[.raw 2 0x3d75ffd 8 0x132020136020c04]⟩,⟨2,0x73e5a2c1b36371c79bfea832e,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013b02]⟩,⟨2,0x8d330b85c14b4b1314225ef4,0x1021011010011,[.raw 2 0x1f75df5 25 0x535053305320a2b0221022004190418020f060d1915013b02]⟩,⟨2,0x16f832743c2aae93678e9354,0x110211000110,[.raw 2 0x35f5fd7 6 0x12f02013102]⟩,⟨2,0x61ad1cf86c74d65201296f42,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13102012e02]⟩,⟨2,0x776e600702f4e13edcb0f090,0x1102111000,[.raw 2 0x3f5f57f 8 0x13802012e020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10297.length) := [(0x1f62c6393c8142b27f299e930,12,39),(0xcf61d72b4076b900b1e9dfe2c,13,24),(0x1e5c0d0af054a9b55db403942,13,58),(0x13ff2ae218a110056405ddc4,14,14),(0x6539977e0f8334efcf3089eac,14,29),(0x350fa25270ad9b9378d88492,14,39),(0x72493bb0a5fafe46dc6703d46,14,44),(0x289847a39c579633be903bd504,14,47),(0x13ba7a87b1cffa4d038ff085a8,14,58),(0x2a6bc039ee8ccab194abd8cd78,15,36),(0x14915a8b9d7c010de174c0a62a,15,52),(0xc374041b9e69e331fef67258c,15,53),(0xb47ffdaa8fcdb5378b3e839d2,15,54),(0x3e381a2218b35a9f990850a7c,15,59),(0x4ee9a5caf99d69f7e585026b8,16,24),(0x197e8b11589b114c2eb86ad26,16,53),(0x55c8f2313a5674e6d40509846,16,59),(0x492e856533240f858b28b78a2,17,53),(0x74392d5e1bca6bf971df999c8,18,29),(0x341eea0d1200a99dd7f115d66,18,53),(0x17ad25f3cf77caa9a1bc709ca,18,58),(0x9e4e01abffbb57b4754002d2,19,51),(0x5878f47ead1a85f0e54a56b3c,19,58),(0x1f826f4514fd1907609917d22,21,58),(0xf7e74d88ccb7acf756dc2899e,22,52),(0x52edd21c9ac0c43723faad01c,24,27),(0x6a9185eafb76d4d9d59927ee,24,39),(0x11a1145353745dfdff01ae7fa,24,41),(0x7c6258ec71f929b6dec5c8,24,42),(0x12de952262caf7921490bdb438,24,44),(0x1998a1c6da9dd9021abff938f8,24,47),(0x10241c68bf6336ee38d9a7a05e,24,48),(0x3ce538ca49f55b0499c0161ac,25,25),(0x1d36d5e9c9b26dcb96bdffdbca,25,49),(0x142661df25869cf9f3947e838,25,51),(0x339c987e564ed0de481f3451a,25,53),(0x57345aacba64d7c711ebecae2,25,56),(0xc11d077d92b993e07d185adc0,26,36),(0x6652c6729bdff87f54ff73e30,26,52),(0x1082881658c92d8e95739b879c,26,54),(0x24a7958e7dadbe8fbbb09fbbc4,27,52),(0x233ffad3746802b1548101e888,28,36),(0x3452ef97ee38c15e0d39da1b0,29,29),(0xa53978132aa4c58a1560ac84c,29,46),(0x158a8d4d33f0825d20f189cffc,29,57),(0x71b82186c5165837b38626e68,29,58),(0x5c05c537ef67e91c4b6e93772,30,51),(0x1cf7dac5adac6f6c9f2f0884,31,52),(0x14edcd319897f6520e1ea34cfa,31,53),(0x2483123bb802564cc660081fd2,32,54),(0xcb6d13e2b2d8418f09c89d898,33,52),(0x29c746d03ebfdb65500f03718,33,58),(0x35a136945731c7eaad5470024,36,41),(0x40cd80bb25e393241370ac36c,36,42),(0x7bf208416c29d0bc0dd3e0eaf,38,59),(0x2aab0cb94c7fc895872736dc0,39,48),(0x2b0341deaabe55ea22784c4f9,39,51),(0x35c880245251e3180ac37e968,39,58),(0x12bca88632f14d66b5d291b1e,40,44),(0x347745c14d1c284e0023b2ab,40,52),(0xfeb59b7453b7d95a62a35613,40,53),(0x12a47499062d847ae664f8c86,40,56),(0x608f6a4b95bf4a1cd8ecda12,41,48),(0x357e46e7803875732e8d38150,41,51),(0xbd6474d7d991de9d90d9cc54,41,58),(0xe50a99fbf303b7d46bef3359,41,59),(0x451ab8d6a855dc6054b3f401,42,54),(0x214f7c9b1d92372223d63a520b,46,53),(0x108538fd6135a4d24cc4dd1333,47,48),(0x308bd7531d46dc4aae84d73422,47,51),(0x1ec7959bbe2254dc84b56a3b15,48,48),(0x1dcaf219ff701cb58c0aacc20a,50,50),(0xac2347f9d5ac43996aaace13c,51,54),(0xba192621e67ad685b4e716001,53,58),(0x11f1e76acf01586328e76319a,54,54),(0x1f399cce0f4af9d24550c2dbfa,56,56)]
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
theorem conclusion : AffineWireTree.Solves t10297 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10297

namespace W113Vega13.C00.N10298
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10298
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10298.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x177a4aad0548e7ab40,0x1110010002111,[.raw 2 0x15f7fd5 8 0x134020c04013802]⟩,⟨2,0x1e6f8c9b86eb1e0b60,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013702]⟩,⟨2,0x994fc4e5413e296f2,0x110010002111,[.raw 2 0x35f7fd5 6 0x13402013702]⟩,⟨2,0x2435f23563f0f5f76e,0x110010001112,[.raw 2 0x35f7f57 10 0x1340201390133012d06]⟩,⟨2,0x49dc00b63b4080fea0,0x20110101100,[.raw 2 0x3fd775f 12 0x13a02030401390135012e06]⟩,⟨2,0x4a634085e9a3a4e70,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x2f5e9b68781f1ede80,0x11011000021,[.raw 2 0x3d75ffd 8 0x132020136020c04]⟩,⟨2,0x7b631f16a0c932f20,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x5c7a344077c9b5840,0x1121001010011,[.raw 2 0x177ddf5 12 0x1390135012e06013a020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10298.length) := [(0x262f404de0d47372130,2,47),(0xad063d2dd4eff29e90,11,48),(0x62a6e2aadf7e6a19a0,12,13),(0x18f73a3ed5bb00fae0,12,24),(0xebb373fa3825188060,12,25),(0x5331f3a6e1c574600,12,39),(0x14abf0885ddfd46700,13,14),(0x2eda54dacf55b1da0,13,25),(0x4ba5f1e4f95b3a8a0,13,26),(0x69d9c29839adce4a70,13,46),(0x38eea66e034b4aca10,13,51),(0x791ea7b0aa1762e740,13,53),(0x1cba74620535bacd80,13,54),(0x4a3344a1be6295ca0,14,24),(0x63be5225ab70fbf440,14,54),(0x1cb4f56be9626eecf8,15,52),(0x4469309906488e9160,15,54),(0x292e0d8f19e1374648,16,35),(0x619811f3ddba79dbe0,16,51),(0x3d96105f9a51d5e394,16,52),(0x35a31e9fcc3520a00,17,39),(0x1c82bd958c7ac235f0,17,47),(0x2366ced755c85789d0,17,53),(0x1bc7a66818023d8d60,17,54),(0x2bba1b223f33c3e390,17,57),(0x362ddf0d0301bf00f0,18,44),(0x1b34511e3ba40ea580,18,53),(0x2b92f0aab0dc2ffc60,18,57),(0x42694aed7bf3644b20,19,54),(0x75272ab99021b0db46,21,52),(0xa071af1e44cb475780,22,36),(0x2a2acb05dd40105e6c,22,52),(0x7c49cbc9d5d31cc960,23,35),(0x272c5be58185a89c10,23,58),(0x27e61261ac23b2c000,24,24),(0x1941d6a4b6cad20ef40,24,35),(0x104ea5162d9f3e00,24,38),(0xef8fef38c1c7c9e0,24,39),(0x8c8467aa4c19aa4eb0,24,47),(0xd0a802b8a9f2c29040,24,53),(0x2224500c2fb4e2ffa0,24,58),(0x12b5e3056a61f2bb20,25,25),(0x12cd5e1dc437ba92b0,25,53),(0x7d849c2c612116bdc0,25,58),(0x875c674e24b16a954a,26,52),(0x5154c69763a280bba0,28,36),(0x8f4bbd5ccebf84160,29,51),(0x4b4ab9ad65d09a550,29,54),(0x603180d739be81f920,30,35),(0x2ad5ec6e8d4d352d1c,30,52),(0x1138e7594861770ba8,31,35),(0x36187615ed474b6090,31,53),(0x7e06961cd2ed17140,31,58),(0xc868b47afa60f8660,32,32),(0x33fe96f3a07022fa60,32,36),(0x7fe508860f461feab6,32,52),(0x1825c01069017ebd50,32,56),(0xd93ee230e659863b0,33,54),(0xe4f15dc5d42c4c4aa0,34,36),(0x1a11e652054ff2d100,34,48),(0x413bae435d897eeed8,35,36),(0x8d53057063d3d644c,35,39),(0x131d7439a7d675bb3b0,35,56),(0x16a0dc49617caf4ae60,35,58),(0x112391fa14f2d5080,36,41),(0xf530b5313747dc9d40,36,49),(0x5bb26c17342134fd50,36,51),(0x5ed7f0b0e21e437500,36,53),(0x16ab90bc0011d099a20,36,58),(0x3b7a56c3251a63bc8,39,58),(0x3cf32ceaebfc3065a8,44,49),(0x66c52adb2670907248,44,51),(0xd25fa510018c6241a0,46,53),(0xbc18c4a04870cf6f78,47,51),(0x65a9f83d3c8b20ea88,48,48),(0x1d66efaa331159e86,48,52),(0x94450cf98eb175f150,49,57),(0x11e714127aad59d4cd8,51,57),(0x172ac4d460ca2d4389,52,52),(0x473164b58372d2a12b,52,58),(0x1fe961f6a0d6c959b8,56,58),(0x15e79afcad6a738618,58,58)]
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
theorem conclusion : AffineWireTree.Solves t10298 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10298

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve10298 : AffineWireTree.Solves t10298 goal := N10298.conclusion
theorem solve10297 : AffineWireTree.Solves t10297 goal := N10297.conclusion
theorem solve10296 : AffineWireTree.Solves t10296 goal := N10296.conclusion
theorem solve10295 : AffineWireTree.Solves t10295 goal := N10295.conclusion
theorem solve10294 : AffineWireTree.Solves t10294 goal := N10294.conclusion
theorem solve10293 : AffineWireTree.Solves t10293 goal := AffineWireTree.combine t10293 l10293 goal solve10294 solve10295
theorem solve10292 : AffineWireTree.Solves t10292 goal := AffineWireTree.combine t10292 l10292 goal solve10293 solve10296
theorem solve10291 : AffineWireTree.Solves t10291 goal := AffineWireTree.combine t10291 l10291 goal solve10292 solve10297
theorem solve10290 : AffineWireTree.Solves t10290 goal := AffineWireTree.combine t10290 l10290 goal solve10291 solve10298
theorem solve10289 : AffineWireTree.Solves t10289 goal := N10289.conclusion
theorem solve10288 : AffineWireTree.Solves t10288 goal := N10288.conclusion
theorem solve10287 : AffineWireTree.Solves t10287 goal := N10287.conclusion
theorem solve10286 : AffineWireTree.Solves t10286 goal := AffineWireTree.combine t10286 l10286 goal solve10287 solve10288
theorem solve10285 : AffineWireTree.Solves t10285 goal := N10285.conclusion
theorem solve10284 : AffineWireTree.Solves t10284 goal := AffineWireTree.combine t10284 l10284 goal solve10285 solve10286
theorem solve10283 : AffineWireTree.Solves t10283 goal := AffineWireTree.combine t10283 l10283 goal solve10284 solve10289
theorem solve10282 : AffineWireTree.Solves t10282 goal := N10282.conclusion
theorem solve10281 : AffineWireTree.Solves t10281 goal := AffineWireTree.combine t10281 l10281 goal solve10282 solve10283
theorem solve10280 : AffineWireTree.Solves t10280 goal := AffineWireTree.combine t10280 l10280 goal solve10281 solve10290
theorem solve10279 : AffineWireTree.Solves t10279 goal := N10279.conclusion
theorem solve10278 : AffineWireTree.Solves t10278 goal := AffineWireTree.combine t10278 l10278 goal solve10279 solve10280
theorem solve10277 : AffineWireTree.Solves t10277 goal := N10277.conclusion
theorem solve10276 : AffineWireTree.Solves t10276 goal := AffineWireTree.combine t10276 l10276 goal solve10277 solve10278
theorem solve10275 : AffineWireTree.Solves t10275 goal := N10275.conclusion
theorem solve10274 : AffineWireTree.Solves t10274 goal := N10274.conclusion
theorem solve10273 : AffineWireTree.Solves t10273 goal := N10273.conclusion
theorem solve10272 : AffineWireTree.Solves t10272 goal := N10272.conclusion
theorem solve10271 : AffineWireTree.Solves t10271 goal := N10271.conclusion
theorem solve10270 : AffineWireTree.Solves t10270 goal := AffineWireTree.combine t10270 l10270 goal solve10271 solve10272
theorem solve10269 : AffineWireTree.Solves t10269 goal := AffineWireTree.combine t10269 l10269 goal solve10270 solve10273
theorem solve10268 : AffineWireTree.Solves t10268 goal := AffineWireTree.combine t10268 l10268 goal solve10269 solve10274
theorem solve10267 : AffineWireTree.Solves t10267 goal := AffineWireTree.combine t10267 l10267 goal solve10268 solve10275
theorem solve10266 : AffineWireTree.Solves t10266 goal := N10266.conclusion
theorem solve10265 : AffineWireTree.Solves t10265 goal := N10265.conclusion
theorem solve10264 : AffineWireTree.Solves t10264 goal := AffineWireTree.combine t10264 l10264 goal solve10265 solve10266
theorem solve10263 : AffineWireTree.Solves t10263 goal := N10263.conclusion
theorem solve10262 : AffineWireTree.Solves t10262 goal := AffineWireTree.combine t10262 l10262 goal solve10263 solve10264
theorem solve10261 : AffineWireTree.Solves t10261 goal := AffineWireTree.combine t10261 l10261 goal solve10262 solve10267
theorem solve10260 : AffineWireTree.Solves t10260 goal := AffineWireTree.combine t10260 l10260 goal solve10261 solve10276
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
    have v10260 : Valid t10260 x := by
      refine push_valid 38 t10158 ⟨negLinear l10158, true⟩ x v10158 ?_
      change 0 < evalLinear (negLinear l10158) x
      rw [evalLinear_neg, e10158]
      exact neg_pos.mpr (hneg 2532 (by decide))
    exact solve10260 x (fun j => hw.nonneg _) (weights_mass w hw) v10260
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
