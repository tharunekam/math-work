import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
def t12105 := AffineClosure.positive t12104 l12104
def l12105 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t12106 := AffineClosure.positive t12105 l12105
def l12106 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,1,-1,1,-1,-1]
def t12107 := AffineClosure.positive t12106 l12106
def l12107 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t12108 := AffineClosure.positive t12107 l12107
def l12108 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t12736 := AffineClosure.negative t12108 l12108
def l12736 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t13472 := AffineClosure.negative t12736 l12736
def l13472 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t13574 := AffineClosure.negative t13472 l13472
def l13574 : Linear 13 := ![1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t13575 := AffineClosure.positive t13574 l13574
def l13575 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,-1,-1]
def t13576 := AffineClosure.positive t13575 l13575
def l13576 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t13577 := AffineClosure.positive t13576 l13576
def l13577 : Linear 13 := ![-1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t13578 := AffineClosure.positive t13577 l13577
def l13578 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t13579 := AffineClosure.positive t13578 l13578
def l13579 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t13580 := AffineClosure.positive t13579 l13579
def l13580 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t13581 := AffineClosure.positive t13580 l13580
def t13582 := AffineClosure.negative t13580 l13580
def t13583 := AffineClosure.negative t13579 l13579
def t13584 := AffineClosure.negative t13578 l13578
def l13584 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t13585 := AffineClosure.positive t13584 l13584
def l13585 : Linear 13 := ![1,1,1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t13586 := AffineClosure.positive t13585 l13585
def l13586 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t13587 := AffineClosure.positive t13586 l13586
def t13588 := AffineClosure.negative t13586 l13586
def t13589 := AffineClosure.negative t13585 l13585
def t13590 := AffineClosure.negative t13584 l13584
def t13591 := AffineClosure.negative t13577 l13577
def l13591 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t13592 := AffineClosure.positive t13591 l13591
def l13592 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t13593 := AffineClosure.positive t13592 l13592
def t13594 := AffineClosure.negative t13592 l13592
def t13595 := AffineClosure.negative t13591 l13591
def l13595 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t13596 := AffineClosure.positive t13595 l13595
def t13597 := AffineClosure.negative t13595 l13595
def l13597 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,1,-1,-1]
def t13598 := AffineClosure.positive t13597 l13597
def l13598 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t13599 := AffineClosure.positive t13598 l13598
def l13599 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t13600 := AffineClosure.positive t13599 l13599
def t13601 := AffineClosure.negative t13599 l13599
def t13602 := AffineClosure.negative t13598 l13598
def t13603 := AffineClosure.negative t13597 l13597
def l13603 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t13604 := AffineClosure.positive t13603 l13603
def l13604 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t13605 := AffineClosure.positive t13604 l13604
def t13606 := AffineClosure.negative t13604 l13604
def t13607 := AffineClosure.negative t13603 l13603
def t13608 := AffineClosure.negative t13576 l13576
def l13608 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t13609 := AffineClosure.positive t13608 l13608
def l13609 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t13610 := AffineClosure.positive t13609 l13609
def l13610 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t13611 := AffineClosure.positive t13610 l13610
def t13612 := AffineClosure.negative t13610 l13610
def l13612 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t13613 := AffineClosure.positive t13612 l13612
def l13613 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t13614 := AffineClosure.positive t13613 l13613
def t13615 := AffineClosure.negative t13613 l13613
def t13616 := AffineClosure.negative t13612 l13612
def l13616 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t13617 := AffineClosure.positive t13616 l13616
def l13617 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t13618 := AffineClosure.positive t13617 l13617
def l13618 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t13619 := AffineClosure.positive t13618 l13618
def t13620 := AffineClosure.negative t13618 l13618
def t13621 := AffineClosure.negative t13617 l13617
def l13621 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,1,-1,-1,1]
def t13622 := AffineClosure.positive t13621 l13621
def l13622 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t13623 := AffineClosure.positive t13622 l13622
def t13624 := AffineClosure.negative t13622 l13622
def t13625 := AffineClosure.negative t13621 l13621
def t13626 := AffineClosure.negative t13616 l13616
def t13627 := AffineClosure.negative t13609 l13609
def l13627 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t13628 := AffineClosure.positive t13627 l13627
def l13628 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t13629 := AffineClosure.positive t13628 l13628
def t13630 := AffineClosure.negative t13628 l13628
def l13630 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t13631 := AffineClosure.positive t13630 l13630
def t13632 := AffineClosure.negative t13630 l13630
def t13633 := AffineClosure.negative t13627 l13627
def l13633 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t13634 := AffineClosure.positive t13633 l13633
def l13634 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t13635 := AffineClosure.positive t13634 l13634
def t13636 := AffineClosure.negative t13634 l13634
def l13636 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t13637 := AffineClosure.positive t13636 l13636
def t13638 := AffineClosure.negative t13636 l13636
def t13639 := AffineClosure.negative t13633 l13633
def t13640 := AffineClosure.negative t13608 l13608
def l13640 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t13641 := AffineClosure.positive t13640 l13640
def l13641 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t13642 := AffineClosure.positive t13641 l13641
def l13642 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t13643 := AffineClosure.positive t13642 l13642
def t13644 := AffineClosure.negative t13642 l13642
def l13644 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t13645 := AffineClosure.positive t13644 l13644
def l13645 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t13646 := AffineClosure.positive t13645 l13645
def t13647 := AffineClosure.negative t13645 l13645
def t13648 := AffineClosure.negative t13644 l13644
def t13649 := AffineClosure.negative t13641 l13641
def l13649 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t13650 := AffineClosure.positive t13649 l13649
def t13651 := AffineClosure.negative t13649 l13649
def l13651 : Linear 13 := ![-1,1,-1,1,1,-1,1,-1,-1,1,1,-1,-1]
def t13652 := AffineClosure.positive t13651 l13651
def t13653 := AffineClosure.negative t13651 l13651
def l13653 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t13654 := AffineClosure.positive t13653 l13653
def t13655 := AffineClosure.negative t13653 l13653
def t13656 := AffineClosure.negative t13640 l13640
def l13656 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,-1,-1]
def t13657 := AffineClosure.positive t13656 l13656
def t13658 := AffineClosure.negative t13656 l13656
def l13658 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t13659 := AffineClosure.positive t13658 l13658
def l13659 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t13660 := AffineClosure.positive t13659 l13659
def t13661 := AffineClosure.negative t13659 l13659
def t13662 := AffineClosure.negative t13658 l13658
def t13663 := AffineClosure.negative t13575 l13575
def l13663 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t13664 := AffineClosure.positive t13663 l13663
def l13664 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t13665 := AffineClosure.positive t13664 l13664
def l13665 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t13666 := AffineClosure.positive t13665 l13665
def l13666 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,1]
def t13667 := AffineClosure.positive t13666 l13666
def l13667 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t13668 := AffineClosure.positive t13667 l13667
def t13669 := AffineClosure.negative t13667 l13667
def l13669 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t13670 := AffineClosure.positive t13669 l13669
def t13671 := AffineClosure.negative t13669 l13669
def t13672 := AffineClosure.negative t13666 l13666
def t13673 := AffineClosure.negative t13665 l13665
def t13674 := AffineClosure.negative t13664 l13664
def l13674 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t13675 := AffineClosure.positive t13674 l13674
def t13676 := AffineClosure.negative t13674 l13674
def l13676 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t13677 := AffineClosure.positive t13676 l13676
def t13678 := AffineClosure.negative t13676 l13676
def t13679 := AffineClosure.negative t13663 l13663
end W113Vega13.C00

namespace W113Vega13.C00.N13581
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13581
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13581.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x37d51e7b996764044b82aba,0x1001020110001,[.raw 2 0x1f7f5fd 29 0x13b020a3a0f3805370a3319300f2e052d142c012702210a1f14033219]⟩,⟨2,0x791c2258c69807c5058f1a,0x1001020111001,[.raw 2 0x1f7f57d 31 0x13b0203040a392d3805370f333730142e0a2d3c2c0127322402180a0e5519]⟩,⟨2,0xbd1fe11fa6800816cd960,0x1112010001111,[.raw 2 0x15f7f55 10 0x139020b020306013402]⟩,⟨2,0x143c78f6369adf578ba2c68,0x1012010001111,[.raw 2 0x1df7f55 12 0x1390203040138012f012c06]⟩,⟨2,0xb06d5b8340d9f98ce247f6,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13902012c020304]⟩,⟨2,0x1dd3277208ae73f8fb7d6da,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x119e60142a672d5f8c3b396,0x1101210000,[.raw 2 0x3f5ddff 12 0x13402012d0222020c020308]⟩,⟨2,0x1e786c839d7e334d617f6e4,0x1001010200111,[.raw 2 0x1f77fd5 29 0x131020a3b19380a3605340f2e3c2414231e220e20021c04121e033719]⟩,⟨2,0x341a2278cb96bed7371a1c,0x1201110000,[.raw 2 0x3f7d5ff 10 0x134020130020c020b06]⟩,⟨2,0x18bb19f11f20d5191454cfe,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d020134020c020306]⟩,⟨2,0x5d2d7fee5181d5711dbe52,0x102101110000,[.raw 2 0x37dd5ff 12 0x138012f012c060139020304]⟩,⟨2,0x808ccf4c377a5e606f89ec,0x110012001111,[.raw 2 0x35f7f55 10 0x12d0203040134020c04]⟩,⟨2,0x173024ce0e5aeeddc04d6ce,0x1001120111000,[.raw 2 0x1f5f57f 27 0xf3b2d3805341e33282f052e012850241e1802105a037317012d02]⟩,⟨2,0xc34cafc4b02f1ccb87966,0x1001010121010,[.raw 2 0x1f77777 8 0x133020304013502]⟩,⟨2,0xf900e36effcb0518ee4750,0x110101211000,[.raw 2 0x35ddd7f 29 0xa3b19380a3605340f2e3c2414231e220e20021c04121e033719013102]⟩,⟨2,0x1609a8d14c0227a284e88fc,0x110101020011,[.raw 2 0x35ddff5 17 0x13801370136013504240222020d013a02]⟩,⟨2,0x236045c1cc569103d1c8b62,0x1101001020011,[.raw 2 0x177dff5 21 0x137020f3b05380a331930052b0e200418020f1e11]⟩,⟨2,0x84d0901f50499b0015775e,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13581.length) := [(0x76dccac6b8f213c4942312,13,47),(0x639cd92ebf7729b46caf6b6,14,48),(0x3e2d953e5873e2ef5a7778,15,35),(0xbe62a6e54f49c12e5e9bc4,16,22),(0x3ad8208cdd8538fe218e3e8,16,49),(0x19b47f91000f6d610e6c8e8,17,36),(0x6b29670c8f206f15894eaa,17,46),(0x58377dafc1ba9ba31a03ae2,18,51),(0xb9936babbe01babe191f3e,18,52),(0x23308d83b6000138e5fab56,18,56),(0x74fba3115c94f7412360b86,19,55),(0x833953b62f7a10dc8be7f34,20,36),(0x4650836559634eedda4896,20,55),(0x3fa7391088b9c7cfae80d28,21,56),(0xb2c6f10311314f0b1e77a,22,46),(0x5a557cf0cf2d6295e17ee48,22,48),(0x902ae099b64fd8f8dd232e,22,51),(0x4311696301e6316869f6f70,22,55),(0x5a381bbe30f79fea250214,23,55),(0xcc60fced40bcfc3d91dfe4,24,35),(0x295a446c20a5390042b852c,24,46),(0x2c783448cff381151259532,24,59),(0x1c918ca211a27400503445e,25,47),(0x1c066fced89d350f5f1a0fc,25,55),(0x57320f8813081fc91a83e84,25,57),(0x123d13ea51e263d67b741e4,26,34),(0x137a7c140190c3ac2f56dfc,26,47),(0x44ead7716de8310afeedea,26,55),(0x528aa4a876896463af06a26,26,57),(0x264eeac9774c7ecfa40a3ae,26,59),(0x47e05523b3d42d6c909a9e0,28,46),(0x16c94d8d91b65dc65b0738c,28,56),(0x6dd3cf7f5d4538125b8af88,29,35),(0xbb53627a564d6b91eefac50,29,36),(0x124b99d7d9d4cab6dbf88f6,29,54),(0x2ff5aada7339ae6e3857b32,29,55),(0x2ffadf1632fe1ab7ed0ca56,29,59),(0xa79ff729ef7603047c234e,31,56),(0x9fdcf4705332ff59ea8388,32,32),(0x9c420d1c2c7274e75bf0ab0,32,34),(0x1889b95b3089f4cea1b920,32,44),(0x10bf3a20ad60e6f06080e4c,33,46),(0xf0df97666c5676c4188f9a,33,59),(0x178649cbb894100c492ee4,34,38),(0x72b31541ecc067eca0537e,34,41),(0x16ab4909005abff49f9bd44,35,38),(0x6f2fcf516290d52cbb4525c,35,56),(0xa53c0c527784d5baaaec0,36,38),(0x894d5c804d6f3b21c9c800,36,42),(0xcb5f5f7b1f79326c45bb1,38,46),(0xfd75ed1d6a75df1aa5c82,39,44),(0x45e0e8364d4fc8ff0658e0,39,52),(0x52a94f293c3f11cb1bc5f,39,56),(0x78ddc6a5e822f92c6b15b0,40,46),(0x12af381a638c3b42e3900a5,40,48),(0x54ddfe33676d3f43cacc54,40,52),(0x93def6fc0ec9441a02066f,40,59),(0xe14949b9236a6ee16ba65,41,47),(0x26057f560ed632ab163361,42,46),(0x9a28cd1bbb216b7fe31db8,42,48),(0x21358f52f6367973d7a6ac,42,55),(0x99da9298a46499adfa3b63,42,56),(0xde3400e38718a38a87ae5f,43,55),(0x2f8add8d00560d4ef6ec3b5,44,52),(0x4f19165dc3d32bb9a746208,45,56),(0x50299b24a6ce7de9632891e,47,51),(0xcb02c8c1dc4eefd6ea05205,49,51),(0x23d572140463c2569dc7027,50,54),(0x530c83412862ecd283a8f01,50,56),(0xe577bf7a1daaf78f75ee203,52,52),(0x37f8393b533712c566ae02,52,56),(0x583a35a30946812eb9099bf,53,59),(0x26cb3779906f74b99b48f8c,54,59),(0x7fd5175471c0191304eb726,59,59)]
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
theorem conclusion : AffineWireTree.Solves t13581 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13581

namespace W113Vega13.C00.N13582
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13582
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13582.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x26b8694,0x1110012001111,[.raw 2 0x15f7f55 10 0x12d020c020306013402]⟩,⟨2,0x2fad99d,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d020134020c020306]⟩,⟨2,0x8b46c60,0x110101001120,[.raw 2 0x35ddf5f 10 0x13b020133012f012d06]⟩,⟨2,0x31b066,0x1001102111000,[.raw 2 0x1f5f57f 10 0x134020c020306012d02]⟩,⟨2,0x1e6918e,0x1012010000111,[.raw 2 0x1df7fd5 12 0x139020138012f012c020308]⟩,⟨2,0x130b904,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13402012d020c020306]⟩,⟨2,0x58fcb00,0x1101210000,[.raw 2 0x3f5ddff 12 0x13402012d0222020c020308]⟩,⟨2,0x1bd62ce,0x110101020011,[.raw 2 0x35ddff5 17 0x13801370136013504240222020d013a02]⟩,⟨2,0x61499b3,0x1001010200111,[.raw 2 0x1f77fd5 21 0x13102013401320130022e012c0223022202030211]⟩,⟨2,0x2e8feb9,0x111021000011,[.raw 2 0x357dff5 8 0x13202013a022404]⟩,⟨2,0x6a51e23,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404013202]⟩,⟨2,0x85e837,0x1110010201111,[.raw 2 0x15f7f55 12 0x12d0222020c020308013402]⟩,⟨2,0x104a640,0x1110210001111,[.raw 2 0x15f7f55 10 0x130020c020b06013402]⟩,⟨2,0x1894710,0x1001010110021,[.raw 2 0x1f775fd 10 0x133012f012d06013b02]⟩,⟨2,0x24fbf0d,0x1001010121100,[.raw 2 0x1f7775f 17 0x13a02013801370136013504240222020d]⟩,⟨2,0x5349e44,0x1101001020011,[.raw 2 0x177dff5 16 0x13702013a01340130012e012d02220c]⟩,⟨2,0x1dff776,0x1101001010021,[.raw 2 0x177ddfd 34 0x137020f3b0f3a05390a384b342333019b30052e01270a240182230c201e1001a01b]⟩,⟨2,0x1db296c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x4f3ca5f,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13582.length) := [(0x36f33,0,0),(0x6e24f,0,1),(0x6e1ef,0,2),(0x6dc3b,0,3),(0x6db28,0,4),(0x6ddc8,0,5),(0x6db51,0,6),(0x6e1a0,0,7),(0x6dc50,0,8),(0x6dc31,0,9),(0x6dcda,0,10),(0x6ddab,0,11),(0x6e128,0,12),(0xa97fc51,0,34),(0x9d899671,0,56),(0x37016,1,1),(0x6dfd0,1,2),(0x6de0c,1,3),(0x6dd25,1,4),(0x6ddd6,1,5),(0x6daf3,1,6),(0x6e0b1,1,7),(0x6dc73,1,8),(0x6dca8,1,9),(0x6de11,1,10),(0x6dd44,1,11),(0x6e0f5,1,12),(0x36dc9,2,2),(0x6ddd4,2,3),(0x6dc69,2,4),(0x6dd1c,2,5),(0x6df33,2,6),(0x6deef,2,7),(0x6dcad,2,8),(0x6ddb2,2,9),(0x6dfb3,2,10),(0x6de4e,2,11),(0x6dedb,2,12),(0x36e3e,3,3),(0x6dce1,3,4),(0x6ddc7,3,5),(0x6dfde,3,6),(0x6ded3,3,7),(0x6de55,3,8),(0x6dea2,3,9),(0x6de51,3,10),(0x6ddaa,3,11),(0x6dc8b,3,12),(0x1191a2de7,3,34),(0x152743e,3,46),(0x36f9a,4,4),(0x6de6b,4,5),(0x6e09c,4,6),(0x6dc14,4,7),(0x6df00,4,8),(0x6deb7,4,9),(0x6dd12,4,10),(0x6deb3,4,11),(0x6dce4,4,12),(0x36ee9,5,5),(0x6df47,5,6),(0x6dda9,5,7),(0x6de2a,5,8),(0x6de14,5,9),(0x6de29,5,10),(0x6de8c,5,11),(0x6dd99,5,12),(0x36ed5,6,6),(0x6da86,6,7),(0x6e038,6,8),(0x6df5e,6,9),(0x6dcd4,6,10),(0x6de8b,6,11),(0x6db52,6,12),(0x4dd87547,6,34),(0x370c9,7,7),(0x6dc06,7,8),(0x6dc8f,7,9),(0x6df58,7,10),(0x6dc5b,7,11),(0x6e29c,7,12),(0x36f98,8,8),(0x6def0,8,9),(0x6de0e,8,10),(0x6dee1,8,11),(0x6db78,8,12),(0x36f54,9,9),(0x6de13,9,10),(0x6deea,9,11),(0x6dbe1,9,12),(0x36f1e,10,10),(0x6dd3d,10,11),(0x6de4e,10,12),(0x36f2f,11,11),(0x6dc6d,11,12),(0x45b17f6c,11,35),(0x60de4587,11,46),(0x8742fc51,11,48),(0x37249,12,12),(0x4b6e3b67,12,48),(0x26a3c575,12,55),(0x2fdbf6dc,12,56),(0x32b28900,14,48),(0x5b8c4a,14,55),(0x73f1db5,18,48),(0x2a4b74d,18,55),(0x2687d64e,24,35),(0x331b64a,24,46),(0x15c429dc7,34,35),(0x16d6290c5,34,36),(0x64e10bb3,34,44),(0x5f5104bd,34,45),(0x1e46e611,34,49),(0x25e4f5c6,34,55),(0x27698ed1,34,58),(0xa747f8d,35,36),(0x2855957,35,40),(0x183a0a7c,35,47),(0x67e34aa9,35,53),(0xb735f7c4,35,55),(0x9ce5b613,35,56),(0x7ebbaae1,35,57),(0x757d7deb,36,47),(0x1a349cd3,36,48),(0x7ce8586a,36,53),(0x4f9b9d18,36,54),(0x20e89786,36,55),(0x64c285b2,36,57),(0x2788ff81,36,58),(0x58173115,36,59),(0xd9cbe1,40,55),(0xb6ba0e,40,57),(0xd8fcd7,42,55),(0x38336cc,43,56),(0x235981b2,44,46),(0x48fcf3f,45,47),(0x17955b89,45,56),(0x32b12c2,45,57),(0x7320c08,46,46),(0x1d20099a,46,48),(0x4b7647,46,51),(0x122ba62,46,52),(0x872e2eb,46,56),(0x14e557f2,46,58),(0x1d3c215d,47,51),(0x3d18aff,48,59),(0x65da70f,49,55),(0x79e84ff,51,53),(0x39fad154,51,57),(0x5034a813,55,55),(0x2bd18a32,55,57),(0xe8c31e5,56,57),(0x12f727ed,56,59),(0xeadc3ef,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x28dd8,![40,-39,-27,-14,29,-1,6,37,-2,-2,11,-29,7]),(0xb5339,![3,6,0,-11,8,1,-7,11,-10,-10,-8,-1,40]),(0x2170f7,![24,-17,10,38,11,6,-40,-7,5,5,13,-15,9]),(0x6d730b,![0,2,2,0,-3,1,0,-4,2,1,-1,2,-3]),(0xf349f,![1,9,-3,-40,-7,12,5,8,4,9,-15,-21,-3]),(0x1922e3,![12,-6,-40,-3,5,-3,28,-15,1,7,10,3,-11]),(0xec8be,![16,-18,-40,-20,18,5,9,27,-2,0,6,-34,16]),(21812,![13,28,-2,-40,-5,4,16,-3,-4,-3,-24,9,-5]),(0x1cfd63,![27,27,31,3,-22,-4,-40,38,-17,-15,5,-14,33])]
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
theorem conclusion : AffineWireTree.Solves t13582 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13582

namespace W113Vega13.C00.N13583
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13583
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13583.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xe356609ff3e6f232dcfa16,0x110101000021,[.raw 2 0x35ddffd 10 0x13a0201330203020206]⟩,⟨2,0x944398451b28a50ca88162,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x7d241a4b0e6c94aaab08e0,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d0201340131012e020308]⟩,⟨2,0x11e6d06441ef611954c774,0x120101000011,[.raw 2 0x37ddff5 33 0x13a0201fa39323801af361935322e0128042603f42314207818460f320303a919]⟩,⟨2,0x34c36e00b4377354c27328,0x1012010000111,[.raw 2 0x1df7fd5 12 0x139020138012f012c020308]⟩,⟨2,0x688b88ee291a88b67aa10,0x1012010001111,[.raw 2 0x1df7f55 12 0x1390203040138012f012c06]⟩,⟨2,0x4034ac317a9d16317c4d20,0x110101211000,[.raw 2 0x35ddd7f 31 0x143a0a3805360a340f330f30192e142c01281e231e220c203c03411b013102]⟩,⟨2,0x190fe1abac010147381da4,0x1102110000,[.raw 2 0x3f5f5ff 12 0x134020131012e012d020308]⟩,⟨2,0xc9e3adce927e9311994,0x1101210000,[.raw 2 0x3f5ddff 14 0x1340201310130012e0223020b0a]⟩,⟨2,0x2b8e00539fdcda746d99c,0x1001010110120,[.raw 2 0x1f775df 10 0x133020204013a020304]⟩,⟨2,0x46ef7f1969b60e558d3964,0x1001010111120,[.raw 2 0x1f7755f 10 0x1330203020206013a02]⟩,⟨2,0x271a8b6f035af77f38799c,0x1001010120010,[.raw 2 0x1f777f7 8 0x133020135020304]⟩,⟨2,0x1020dc299164dd8e03198c,0x102101110000,[.raw 2 0x37dd5ff 12 0x138012f012c060139020304]⟩,⟨2,0xf88ef97dc99040b36df04,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13902012c020304]⟩,⟨2,0x2e32447a88db927f8d80c0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x792f18a1e83cc6dce0bc,0x120011000111,[.raw 2 0x37f5fd5 14 0x12d0201390134012e022202030a]⟩,⟨2,0x2eb86cdf5f271875f13488,0x112011000010,[.raw 2 0x35f5ff7 8 0x13802012f020204]⟩,⟨2,0xb4031949a272af78fa684,0x121011000010,[.raw 2 0x3775ff7 16 0x1380201390130012f012e012c02230c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13583.length) := [(0x1c3e00adf267f8b399a2168,3,26),(0x7e21262ee14fcb6ea2af6c,13,48),(0x257896758c4067476d1558,15,32),(0xcc5da9760dc7217680b0f4,15,45),(0x37beb10a1433581d8d2afc,15,57),(0x1e99f0b5547fcddc4715bc,16,46),(0xd96a6193eb51139e1e2e40,16,57),(0xa90497d1f2fa3884f53e00,17,34),(0x803feaf02b9e80eca96bb8,17,46),(0x2bea98fe039730754000a4,18,55),(0x833dce85b213dc25636c44,18,58),(0x1122ef2ec9b0d5b3c4b8b90,22,45),(0xb1592875d8ffa377e7c614,23,58),(0x3d8d96ac4c115c3bc20760,24,24),(0x38d786dfbe52a055fc3c08,24,46),(0x17dadd632561be3d24d2ef4,24,57),(0x12f18844fc41cc221812014,25,57),(0x7b5a7d7ee1b89793714a4bc,26,35),(0x1509ab94e01fc44adf8433a,26,46),(0x82c12603bd66a6999b7edc,26,55),(0x11fe6a0b160066f56a308c4,26,56),(0x6014d2686aed28200a3d68,27,35),(0x6212d2e6fbbbfc5d0f6cf8,27,56),(0x55312e88deabc167a0b568,28,35),(0x6212d2e6fbbbfc5d0f6cf8,28,46),(0xe3b4b988f411fcadb0f078,29,35),(0xd3ec82c1653ec5b7e08a82,29,58),(0x12cdf35b786314a89860bc,30,56),(0x1027965f4708db6e75b59a0,31,34),(0x9aef00c74516e188291e78,31,57),(0x4d2151e8adea5f880cb916,31,58),(0x2c81fdd097bb696942b308,32,44),(0x1d042e7d2c6cd14530a418,32,56),(0x44c09eb544e8381230e500,33,34),(0x237d3e68b90ebffa369efc0,33,35),(0x13eedffc0fff4611906aad8,33,45),(0x219d2a7c976a5070fb39b10,33,46),(0xfca648375ac26992c05e04,33,56),(0x22ef4c105adcab58453dc4,33,58),(0xa56c770267d04c6c80da0,34,39),(0x7f07b038d48f4719d856c4,34,54),(0x16e216bbb8bafa97818cc6,35,38),(0x1b33bb49244f809e37cba8,35,39),(0x2ac11c8ac0fffe7c5d950c,35,40),(0x25dcb3da04a2843b22a014,35,41),(0x1d911250d249d2836a8d1,38,46),(0x107361c89ee00c6672249c,38,56),(0x1215f4609f935b49c5a400,39,44),(0x20be4f4553d131c0148dfa,39,46),(0xa1fd2fe60a49bbc550bb0,39,56),(0xc16d207b7b98ab0a4e90,40,40),(0x36fba7f332da9d9d9ef96,40,43),(0x18904fa473780523038f52,40,46),(0x2f6dde7ec838d9ff92bce,40,47),(0x8aa35a9bef42a1472f4ec,40,48),(0xe4e787d99c9b1fb294a06,40,51),(0xec1183869275ffdbaa3de,40,52),(0x250712505f8a8a0a9d726,40,57),(0x857616cb694c9b4970700,41,46),(0x114ea620a2f14b1193ef74,41,56),(0x1329bda530fa3a6cded1b4,42,46),(0x112ad1a34b7e7c7d360410,42,56),(0x21648f9566983d28cf232b,42,58),(0x136a8b4f3c8d3426c71af10,44,44),(0x62831f94de67a7a265208c,45,45),(0xbf629f6310c0ac292f825a,45,48),(0x3a98ed6e738fa34265aece0,45,57),(0x22fbc74a4ac34892340184,48,53),(0x6a4c0c6f0b3deb22af8088,48,54),(0x37bd723e02cba9e1514006,52,52),(0x8641fbe30de6c8e80ab16,54,54),(0x90120dca447bede866ea98,54,55),(0x227c15038acd10886da3ae2,55,55),(0x765e77b69b5ef01a36ff94,58,58)]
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
theorem conclusion : AffineWireTree.Solves t13583 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13583

namespace W113Vega13.C00.N13587
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13587
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13587.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x14150b8201ed984480336,0x11012000011,[.raw 2 0x3d77ff5 12 0x13a0201390131012e020208]⟩,⟨2,0x147723ca3580eaa3de206,0x110101020001,[.raw 2 0x35ddffd 10 0x13c0201330203020206]⟩,⟨2,0x358d611c6b2d5d25c2b08,0x110101010002,[.raw 2 0x35dddff 8 0x13c020131020304]⟩,⟨2,0x1aec75ec73281df476b86,0x100101211000,[.raw 2 0x37ddd7f 23 0x13902053c0535053305310a22041602150214020e1413]⟩,⟨2,0xaeb708979afb7418e9c6,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020139020204]⟩,⟨2,0x87bca1f3429c32757764,0x1102110000,[.raw 2 0x3f5f5ff 12 0x134020131012e012d020308]⟩,⟨2,0x7e409ecf36fdbd13d748,0x21011000011,[.raw 2 0x3f75ff5 10 0x13a02012e0222020206]⟩,⟨2,0x13a971e30d30ecab878ee,0x1001102111000,[.raw 2 0x1f5f57f 10 0x134020c020306012d02]⟩,⟨2,0x161edb5694250b1a0c3e,0x1120100111100,[.raw 2 0x17df55f 10 0x12e0222020206013a02]⟩,⟨2,0xa2f34d7e5744202ddee,0x1110012001111,[.raw 2 0x15f7f55 12 0x131012e012d020308013402]⟩,⟨2,0xd0ec3ed04361247f02b0,0x1011010200111,[.raw 2 0x1d77fd5 23 0x53c0535053305310a22041602150214020e1413013902]⟩,⟨2,0x1c6b5f2fffda58b07486e,0x1101001020011,[.raw 2 0x177dff5 21 0x13702053c053a05330a300a2304200418020f0f11]⟩,⟨2,0xcc8bfd369f10ae3e5af6,0x1001010121110,[.raw 2 0x1f77757 10 0x1330203020206013c02]⟩,⟨2,0x995e19c6049d1aeae93c,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x5648adfd187af145668e,0x1110010201111,[.raw 2 0x15f7f55 14 0x131012e012d022202030a013402]⟩,⟨2,0x12ead574928629234fc4c,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d020134020c020306]⟩,⟨2,0x2edf3390d2617389785e,0x1110012000111,[.raw 2 0x15f7fd5 12 0x131012e012d060134020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13587.length) := [(0x9be9eaabeaa60d1f212a8,11,26),(0x60faa7ccbab0305641ac0,13,48),(0x34b4d4ec08fd88d9c2052,13,49),(0x915ddcffaf4e82e43b02,13,55),(0x25c5ee1aad578c2d2f0a,14,48),(0x533428f2b241a9aadf382,14,51),(0x2625d03bfbd94fadc38,14,56),(0x155092b7153d470c2f99a,14,59),(0x289c394997d356d1ad270,14,60),(0x2793f3d4b5a7ad82f30be,15,45),(0x61e68f99e713e833ea62c,15,48),(0x1ea6fd3bf650a893958fe,15,49),(0x1456c9f2a41e6ed7cc3be,15,57),(0x21180e4cb59c6f9f42bc,16,16),(0x1c57af282368104742b34,16,44),(0x478a891d85143ad06bcc,16,59),(0x1d3fc575846b1dce1e8b6,17,57),(0x893c5439d02743e58fe0c,18,35),(0x6a4c444233a816b43ca76,18,46),(0x48fb93daeb57309dfc062,18,51),(0x2689e4b76b1f8f0887bb8,18,54),(0x30192ef81a1c390351e22,19,55),(0x7ecd7fd6f4362362b58bc,20,36),(0x3328b44466d66388e155a,21,48),(0xa44f168421169e54c594,22,22),(0x8a15278635ce10e2b3dd2,22,49),(0x42dafdfd2bedcef94e188,23,34),(0x6b320db39de4428b506,23,51),(0xf65bb17a0951fd1c4d38,24,24),(0x297e747e4f9f707b5cdd0,24,25),(0xe0e2265e8f36f31a08dc,24,26),(0x285fe1ad9ca426aa406fe,24,45),(0x19bc25d9d5767390e3010,24,51),(0x521f7b6cc1ce6291d61c2,24,57),(0xbf66786a9397f37fd032,25,47),(0x1855f134533a46251bcf6,25,48),(0x2bb29f7d9c4f903f11132,25,55),(0x413d4b673d89a470d2746,25,56),(0x4e19a91dc95a6d62690ce,26,55),(0x1496cc21953758f041f38,26,57),(0x3261375c5f7f4ec6f5076,27,56),(0x325606f0f921df863365c,28,57),(0x85562b5e23a7a32f46d54,29,36),(0x1060b349e9f26d69aa70a,29,44),(0x31b42a973534d06ffb5d0,29,57),(0x146b8403462cf2bbdd720,31,48),(0x207aa5c5c4b056f4e06c0,31,56),(0x51faa41a2597a492cde5c,31,59),(0x1a52e179a132c98a38d34,32,49),(0x6601d06926f273f130fdc,33,36),(0x3262cbf2d6fae4253b892,33,55),(0xaf852c9e50011b2daa24,34,39),(0x53fe167c2693d41a452e,34,40),(0x5abb6e94db0f0577db08,35,40),(0x8ae5e17516c7df6946a2,39,46),(0x2129f7aa67f7dd914149,39,55),(0x211c03326dfe5523cadd,39,59),(0x7b8f8b1829cd7f50e716,40,48),(0xf6cbaeae1b6f48c45de,40,58),(0xc7878eb3872193bafa1d,40,60),(0x59eb078eb22859050041,42,52),(0x50f62c4c211acfd9d2ab,42,60),(0x40df62eba92d8ad7de6a0,44,44),(0x44a1a0679ad6c75a8416c,44,59),(0x1762dc2f029fc08283107,45,56),(0x2eea66fc15ea92e00cb8f,45,59),(0x23220891c669235deda14,47,57),(0x67854f349cbfb8bcdc3f6,49,51),(0x82e45a7b249d1c2b105ae,49,54),(0x3c7a45796ae332030240b,51,55),(0x49b080004156f1d9d7338,52,52),(0x129d1809bf9429e3ac89b,56,56),(0x1e002b8dc7879480fad4e,56,59),(0x405c9fd3f9c141c1cc78a,58,58),(0xccc6138f7cb84d940dff,59,59)]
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
theorem conclusion : AffineWireTree.Solves t13587 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13587

namespace W113Vega13.C00.N13588
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13588
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13588.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,97606,0x110101211000,[.raw 2 0x35ddd7f 24 0x233a3c391936232e01290128462222200a10019113013102]⟩,⟨2,87476,0x11012000011,[.raw 2 0x3d77ff5 14 0x13a02013c013901350131012e0a]⟩,⟨2,0x2974f,0x21011000011,[.raw 2 0x3f75ff5 12 0x13a02013c0135012e022208]⟩,⟨2,72371,0x1011012000111,[.raw 2 0x1d77fd5 10 0x13c0135012b06013902]⟩,⟨2,36524,0x1120100111100,[.raw 2 0x17df55f 12 0x13c0135012e022208013a02]⟩,⟨2,0x19c37,0x1001102111000,[.raw 2 0x1f5f57f 15 0x13c0134012f012e0206020b012d02]⟩,⟨2,15196,0x1011010200111,[.raw 2 0x1d77fd5 23 0xa3505330531052b1422041602150214020e1913013902]⟩,⟨2,86230,0x110101010021,[.raw 2 0x35dddfd 17 0x13801370136013504240222020d013c02]⟩,⟨2,83919,0x1110012001111,[.raw 2 0x15f7f55 12 0x13c012e012d020008013402]⟩,⟨2,0x22d81,0x1101001010021,[.raw 2 0x177ddfd 21 0x13702053c053a0a34053314300a23042006101911]⟩,⟨2,59691,0x1001010200111,[.raw 2 0x1f77fd5 24 0x13102233a3c391936232e01290128462222200a10019113]⟩,⟨2,25824,0x1001010101120,[.raw 2 0x1f7775f 17 0x13c02013801370136013504240222020d]⟩,⟨2,17108,0x110012000111,[.raw 2 0x35f7fd5 15 0x12d02013c0134012f012e0206020b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13588.length) := [(9599,0,0),(19381,0,1),(19389,0,2),(19306,0,3),(19199,0,4),(19280,0,5),(19273,0,6),(19095,0,7),(19213,0,8),(19195,0,9),(19230,0,10),(19199,0,11),(19385,0,12),(0x1ba8e2,0,34),(0x2f0747,0,46),(9603,1,1),(19414,1,2),(19415,1,3),(19484,1,4),(19049,1,5),(18952,1,6),(19606,1,7),(19180,1,8),(19082,1,9),(19199,1,10),(19390,1,11),(19488,1,12),(9942,2,2),(19833,2,3),(19658,2,4),(18908,2,5),(18681,2,6),(19538,2,7),(19027,2,8),(18785,2,9),(19173,2,10),(19430,2,11),(20094,2,12),(0x156cf1,2,36),(9884,3,3),(19567,3,4),(18989,3,5),(18832,3,6),(19369,3,7),(19033,3,8),(18851,3,9),(19182,3,10),(19381,3,11),(20055,3,12),(9648,4,4),(19224,4,5),(19147,4,6),(18954,4,7),(19125,4,8),(19033,4,9),(19251,4,10),(19196,4,11),(19774,4,12),(9630,5,5),(19362,5,6),(19418,5,7),(19331,5,8),(19435,5,9),(19260,5,10),(19305,5,11),(18856,5,12),(9737,6,6),(19433,6,7),(19393,6,8),(19587,6,9),(19265,6,10),(19250,6,11),(18589,6,12),(9338,7,7),(19208,7,8),(19176,7,9),(19321,7,10),(19030,7,11),(19468,7,12),(9654,8,8),(19411,8,9),(19245,8,10),(19207,8,11),(18938,8,12),(9785,9,9),(19299,9,10),(19157,9,11),(18648,9,12),(9605,10,10),(19255,10,11),(19153,10,12),(9582,11,11),(19438,11,12),(81577,11,51),(0x180a14,11,54),(10243,12,12),(0xdb181,12,48),(0x11ab0a,14,35),(0xab61a,14,48),(0x7abf4,14,51),(7637,14,53),(0x3cca8,14,55),(28390,14,57),(0x779d9,22,36),(0x3047a,22,57),(0xda937,24,34),(0x37e5a,24,36),(93755,24,45),(0x27832,24,48),(0x2dcf8,24,53),(0x1022c9,24,55),(0x329c9,24,58),(0x7d72a,29,36),(0x5abfb,29,45),(0x595c9,29,57),(0x5fbded,34,36),(20876,34,40),(0x338228,34,45),(0x8bc7f,34,49),(0x7125f,34,51),(0x1e71fa,34,55),(0x3fa07c,34,57),(0xa5f92,34,58),(0x6183c,35,46),(0x20b284,35,47),(0x29c042,36,46),(0x166585,36,48),(0x1b0bf6,36,52),(0xa8997,36,53),(0x226763,36,59),(73229,40,48),(3607,40,53),(0x81dc0,45,46),(0x6843b,45,48),(0x3d7f4,45,53),(0x5c910,45,59),(0x6cc14,46,46),(12559,46,53),(0x19808f,46,57),(0xcc453,47,47),(0x131ec9,47,51),(0x1c87b,47,54),(0x751f6,47,55),(0x70e07,47,57),(0x156489,47,58),(0xeb91f,48,48),(0x18d060,48,49),(0x203c8,48,51),(0xa4eb8,48,55),(0xabdd5,48,56),(0x3bc2d,49,51),(0xcf6cf,49,55),(54242,52,52),(0x24118,52,57),(0x5b9a2,52,58),(0x67253,53,53),(0x1bf81d,53,55),(0x6182c,53,56),(0xb0c47,53,58),(0x17b0d7,55,55),(0xb2c6d,55,56),(0x149ed1,55,58),(0x6b0af,56,57),(0x14f6ff,56,58),(0x16d60f,57,59),(0xa3320,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(51270,![1,-2,-1,0,2,-1,-2,4,0,0,0,2,-1]),(670,![11,-20,-14,-4,20,-14,-15,40,-1,2,-5,15,-7]),(2191,![3,10,29,26,15,-11,-20,3,-10,-20,-3,5,40])]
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
theorem conclusion : AffineWireTree.Solves t13588 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13588

namespace W113Vega13.C00.N13589
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13589
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13589.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x337b0,0x11012000011,[.raw 2 0x3d77ff5 10 0x13a02012c020c020306]⟩,⟨2,54889,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013902]⟩,⟨2,48593,0x1011010200111,[.raw 2 0x1d77fd5 25 0x53b0f350a330a311422021d081604150214040e2815013902]⟩,⟨2,0x28d3e,0x1001010200111,[.raw 2 0x1f77fd5 27 0x13102733b01aa39373601293c235a20181d161c1610220d038b15]⟩,⟨2,28390,0x21011000011,[.raw 2 0x3f75ff5 10 0x13a02012e0222020206]⟩,⟨2,0x24f08,0x110101211000,[.raw 2 0x35ddd7f 27 0x733b01aa39373601293c235a20181d161c1610220d038b15013102]⟩,⟨2,16055,0x110101020101,[.raw 2 0x35ddfdd 8 0x135020133020304]⟩,⟨2,0x1a8da,0x1001120111000,[.raw 2 0x1f5f57f 27 0xf3b0f39193805372d3323300f2f0a2e01281e180c126e17012d02]⟩,⟨2,40961,0x110021000111,[.raw 2 0x35fdfd5 27 0x12d020f3b0f39193805372d3323300f2f0a2e01281e180c126e17]⟩,⟨2,0x25c9a,0x2101001010011,[.raw 2 0x377ddf5 8 0x13702013b020204]⟩,⟨2,18176,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d020134020c020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13589.length) := [(8020,0,0),(16412,0,1),(16482,0,2),(16837,0,3),(16902,0,4),(16037,0,5),(16566,0,6),(16447,0,7),(16814,0,8),(16679,0,9),(16046,0,10),(16332,0,11),(16254,0,12),(8116,1,1),(16450,1,2),(16463,1,3),(16552,1,4),(16319,1,5),(16626,1,6),(16409,1,7),(16548,1,8),(16363,1,9),(16504,1,10),(16348,1,11),(16568,1,12),(8229,2,2),(16365,2,3),(16306,2,4),(16576,2,5),(16365,2,6),(16451,2,7),(16344,2,8),(16409,2,9),(16516,2,10),(16500,2,11),(16452,2,12),(0x9082f,2,46),(8048,3,3),(16045,3,4),(16820,3,5),(16326,3,6),(16458,3,7),(16097,3,8),(16221,3,9),(16803,3,10),(16571,3,11),(16619,3,12),(0xbf6dd,3,46),(7975,4,4),(16982,4,5),(16208,4,6),(16467,4,7),(16000,4,8),(16276,4,9),(16802,4,10),(16618,4,11),(16602,4,12),(7919,5,5),(16725,5,6),(16359,5,7),(16931,5,8),(16543,5,9),(16135,5,10),(16213,5,11),(16353,5,12),(8130,6,6),(16444,6,7),(16239,6,8),(16469,6,9),(16514,6,10),(16592,6,11),(16380,6,12),(8237,7,7),(16459,7,8),(16456,7,9),(16439,7,10),(16397,7,11),(16447,7,12),(8028,8,8),(16282,8,9),(16762,8,10),(16612,8,11),(16552,8,12),(8155,9,9),(16649,9,10),(16431,9,11),(16597,9,12),(0x4043d0,9,55),(8025,10,10),(16426,10,11),(16206,10,12),(8184,11,11),(16452,11,12),(0x3fb41,11,52),(0x18134d,11,54),(0xfe07c,11,55),(74141,11,59),(8132,12,12),(0x1ef87,13,48),(0x2945b,13,55),(0x26d63,14,35),(0x69851,14,36),(0xe665a,14,48),(0xb20d3,14,51),(0x40393,14,53),(0x287cd,14,55),(0x561df,14,57),(84122,16,48),(92024,18,53),(0x189c6,20,48),(73947,22,48),(27218,22,53),(0x632c8,22,55),(0x6cc31,22,59),(0x210c2d,24,34),(0x1da39,24,48),(0x2f873,24,51),(0x636d7,24,52),(25083,24,55),(0x8a1c8,24,58),(0x49b73,24,59),(0x2e111,27,55),(0x2a175,29,44),(0x3152c,29,45),(57834,29,55),(0x95697,29,57),(0xd1893,31,34),(11305,32,46),(0x284ee,32,53),(0x80d19,34,45),(0xbbbcb,34,49),(0x1a1f9a,34,57),(0xbb7ed,34,58),(0x1e7fe3,34,59),(91359,36,56),(30828,40,48),(49292,40,55),(0x6aa69,44,54),(13274,45,47),(0x8ab7b,45,54),(0x1a6441,45,56),(0x58d8d,46,46),(0x4f2fc,46,53),(0x68625,46,57),(0x1af91d,47,48),(0x14639b,47,51),(0x2b187,47,53),(0x11439d,47,55),(0x1c3708,47,57),(0x20056d,47,58),(0x12d7c2,47,59),(0x1149a6,48,48),(0x13fa3a,48,49),(0x2ce85,48,50),(0xde2ac,48,51),(90864,49,51),(0x23102,49,52),(0x1e03f9,49,55),(0x3e4f6,49,56),(63303,50,55),(82738,51,55),(0x77e53,53,58),(0x1a2b89,53,59),(0x96b55,54,59),(0x1241c3,56,57),(0x150105,56,58),(0x1c9807,56,59),(0xd6da5,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(648,![28,-39,-14,9,24,-12,-18,40,-12,11,3,21,-13]),(4,![14,-40,5,-11,7,-26,36,-9,10,-30,33,-20,35]),(887,![35,5,-8,-32,-40,40,-15,3,-35,-15,30,13,13])]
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
theorem conclusion : AffineWireTree.Solves t13589 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13589

namespace W113Vega13.C00.N13590
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13590
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13590.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x35c3d,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,99658,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013a02]⟩,⟨2,0x27380,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013a02]⟩,⟨2,16745,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,10576,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013902]⟩,⟨2,63197,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1340131012e020308012d02]⟩,⟨2,73220,0x110101211000,[.raw 2 0x35ddd7f 30 0x19b39233832362330462e462b0229022801d2225220061002c517013102]⟩,⟨2,0x1ac1b,0x110101011020,[.raw 2 0x35ddd7f 12 0x13a01380136022408013102]⟩,⟨2,82827,0x1001010200111,[.raw 2 0x1f77fd5 30 0x13102019b39233832362330462e462b0229022801d2225220061002c517]⟩,⟨2,78928,0x1101001010021,[.raw 2 0x177ddfd 18 0x13702013a0138013401310230012e02230e]⟩,⟨2,50180,0x1110012001111,[.raw 2 0x15f7f55 12 0x131012e012d020308013402]⟩,⟨2,34214,0x1011010200111,[.raw 2 0x1d77fd5 23 0xa3505330531052b1422041602150214020e1913013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13590.length) := [(13168,0,0),(27287,0,1),(26298,0,2),(26603,0,3),(26837,0,4),(26767,0,5),(26624,0,6),(27517,0,7),(26941,0,8),(26420,0,9),(26375,0,10),(26052,0,11),(27753,0,12),(0xb67c2,0,52),(13133,1,1),(27011,1,2),(26966,1,3),(26778,1,4),(26702,1,5),(26825,1,6),(26292,1,7),(26666,1,8),(27109,1,9),(27242,1,10),(27253,1,11),(25842,1,12),(13636,2,2),(26549,2,3),(26723,2,4),(26551,2,5),(26503,2,6),(27279,2,7),(26796,2,8),(26316,2,9),(26455,2,10),(27700,2,11),(26941,2,12),(13404,3,3),(26842,3,4),(26830,3,5),(26650,3,6),(27034,3,7),(26817,3,8),(26657,3,9),(26548,3,10),(26469,3,11),(27186,3,12),(5802,3,51),(13353,4,4),(26918,4,5),(26966,4,6),(26444,4,7),(26785,4,8),(26875,4,9),(26862,4,10),(26515,4,11),(26780,4,12),(13424,5,5),(26680,5,6),(26958,5,7),(26823,5,8),(26799,5,9),(26666,5,10),(26549,5,11),(26974,5,12),(13263,6,6),(27440,6,7),(26798,6,8),(26657,6,9),(26513,6,10),(26714,6,11),(27218,6,12),(12504,7,7),(26601,7,8),(27405,7,9),(27590,7,10),(26953,7,11),(25322,7,12),(13369,8,8),(26860,8,9),(26842,8,10),(26759,8,11),(26591,8,12),(13294,9,9),(26423,9,10),(26216,9,11),(27567,9,12),(13170,10,10),(26447,10,11),(27602,10,12),(13998,11,11),(26931,11,12),(0x2dc9d4,11,48),(0x29cf76,11,55),(12652,12,12),(95969,13,48),(0x3ba3e,14,48),(0x89030,15,48),(40841,16,48),(0x1df5d,18,48),(0x3eb41,19,48),(0x19015,23,48),(0xbb611,24,34),(0x1b3b1,24,35),(0x23d27,24,46),(0x5cfe1,24,47),(0x9b108,24,55),(0xa85e5,24,56),(0x850d5,24,57),(0x394bc,26,48),(0x34092,26,55),(0x47917,27,48),(17663,29,45),(39022,29,57),(0x462ee,33,48),(39354,34,40),(0x2dfbbb,34,45),(0x53944,34,49),(0xc6ff6,34,55),(0x33cfc8,34,57),(0xcd46d,34,58),(0x42b54d,35,43),(0x2b6a0,35,46),(23655,35,51),(0x288b4,36,52),(0x179b85,36,54),(13574,38,48),(30261,40,46),(21547,40,48),(18577,40,55),(2401,40,56),(33602,42,52),(0x73647,43,51),(0x9b17d,43,52),(0x102864,43,53),(0x17cf33,43,54),(0xc6a8e,45,46),(0x119f2a,45,52),(0x54e3d,45,55),(0x101377,45,56),(0x3c903,46,46),(0x32fcd,46,53),(68463,46,54),(0x35364,46,56),(0x120cfc,47,51),(38521,47,53),(0x7bfe8,47,54),(0x1c9e2e,47,57),(18409,47,58),(0x3eca3,49,52),(0x1d62f,50,54),(0x6a1d2,51,56),(0x4078d,52,52),(0xc3c86,52,57),(0xd6842,53,55),(0x8aada,53,56),(0x2b67ce,53,57),(0xbc133,54,56),(0x1f0624,54,57),(0xf97c1,55,55),(0x757f0,55,56),(0x4283c,55,58),(0x457fa,56,56),(0x3afa9a,56,57),(0x3b00fa,57,58),(0xb05a9,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(649,![23,-35,-17,4,27,-12,-28,40,-6,11,0,25,-14]),(508,![24,-20,11,9,-4,4,13,-40,-5,19,22,8,-40]),(296,![20,-22,14,-40,1,-2,17,6,7,-20,8,-11,7]),(1454,![13,-6,-27,7,6,7,2,-1,2,11,4,-40,6])]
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
theorem conclusion : AffineWireTree.Solves t13590 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13590

namespace W113Vega13.C00.N13593
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13593
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13593.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,48575,0x1120100111100,[.raw 2 0x17df55f 12 0x13a0135012e022208013902]⟩,⟨2,0x1dd16,0x11012000011,[.raw 2 0x3d77ff5 27 0x13902193a1438232e142d1e2c021e021a02190612061102103c17]⟩,⟨2,86072,0x110101010021,[.raw 2 0x35dddfd 16 0x13701340130012e012d02220c013a02]⟩,⟨2,89263,0x21011000011,[.raw 2 0x3f75ff5 12 0x13902013a0135012e022208]⟩,⟨2,0x2ec30,0x1101001010021,[.raw 2 0x177ddfd 21 0x13702053a05390a34053314300a23042006101911]⟩,⟨2,62983,0x1110012001111,[.raw 2 0x15f7f55 12 0x13a012f012e022d08013402]⟩,⟨2,61779,0x1110010201111,[.raw 2 0x15f7f55 14 0x1310130012e0223020b0a013402]⟩,⟨2,0x1e593,0x1001102111000,[.raw 2 0x1f5f57f 33 0x1a03a5a38373601d734142f01b42e232b0327081916171c12081102fc19012d02]⟩,⟨2,0x1f448,0x1001010101120,[.raw 2 0x1f7775f 16 0x13a02013701340130012e012d02220c]⟩,⟨2,62682,0x110012000111,[.raw 2 0x35f7fd5 33 0x12d0201a03a5a38373601d734142f01b42e232b0327081916171c12081102fc19]⟩,⟨2,22598,0x1110012000111,[.raw 2 0x15f7fd5 12 0x131012e012d060134020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13593.length) := [(5618,0,0),(10864,0,1),(11019,0,2),(10939,0,3),(11323,0,4),(11106,0,5),(11035,0,6),(11142,0,7),(11223,0,8),(11121,0,9),(11002,0,10),(11064,0,11),(10924,0,12),(5921,1,1),(10951,1,2),(12165,1,3),(10431,1,4),(10577,1,5),(11092,1,6),(11394,1,7),(10205,1,8),(10715,1,9),(11836,1,10),(11190,1,11),(12238,1,12),(5765,2,2),(10340,2,3),(11310,2,4),(11555,2,5),(10996,2,6),(10601,2,7),(11600,2,8),(11172,2,9),(10419,2,10),(11431,2,11),(10413,2,12),(0x474d8,2,44),(5713,3,3),(9650,3,4),(10431,3,5),(11280,3,6),(12665,3,7),(9374,3,8),(11792,3,9),(12357,3,10),(10379,3,11),(11269,3,12),(0x1685af,3,34),(0x399e2,3,46),(5848,4,4),(11607,4,5),(11005,4,6),(10903,4,7),(11855,4,8),(11598,4,9),(10195,4,10),(11171,4,11),(9647,4,12),(5775,5,5),(11029,5,6),(10344,5,7),(11934,5,8),(11006,5,9),(10313,5,10),(11302,5,11),(10507,5,12),(5602,6,6),(10971,6,7),(11077,6,8),(11002,6,9),(11240,6,10),(10939,6,11),(11346,6,12),(5894,7,7),(10195,7,8),(10611,7,9),(11984,7,10),(11170,7,11),(12386,7,12),(6242,8,8),(11460,8,9),(9831,8,10),(11091,8,11),(9563,8,12),(5235,9,9),(10973,9,10),(11283,9,11),(11799,9,12),(0x15f833,9,35),(0x1c336f,9,36),(6177,10,10),(10722,10,11),(12254,10,12),(5830,11,11),(10228,11,12),(0x65b9e,11,34),(0x28bbef,11,35),(0xc7606,11,46),(0x121ea1,11,48),(0x10fa40,11,54),(0x83d3d,11,56),(5607,12,12),(25813,13,55),(0x108abe,14,35),(21565,14,44),(0x457fd,14,45),(0xeb884,14,48),(0x8cb4d,14,51),(61238,14,55),(37928,17,35),(0x58c6f,18,34),(0x480ff,22,35),(0xff52f,24,34),(28626,24,36),(0x6ce73,24,45),(0x2fb57,24,46),(14660,24,48),(0x3fba6,24,55),(0x8486e,24,56),(0x88774,24,57),(0x19e86c,34,35),(0x84b43b,34,36),(26515,34,40),(0x2e5d74,34,45),(0x196798,34,56),(0xa455a,34,58),(0x289ed,35,46),(0xf5642,35,47),(0xeafd0,35,58),(0x1c5b5c,36,48),(0x1d5f18,36,53),(0x18fc74,36,54),(0xc2637,36,55),(3128,40,47),(28204,40,48),(8056,40,53),(30144,40,54),(2114,40,55),(0x2c107,44,46),(0x22d6f,44,53),(14149,44,54),(0x57eaa,45,46),(0x1535f6,45,48),(0x10d53c,45,53),(0x753ea,45,54),(0x22765e,46,56),(0x69ea7,46,58),(0xed3bd,47,51),(49736,47,55),(0xa9b0d,47,56),(0x1263f5,47,57),(0x58520,48,49),(0x41b45,48,51),(0x2ca34,48,55),(0x1bfed,49,55),(0x70790,50,55),(0xee126,51,55),(0x37fbf,52,52),(0x1fe6c5,53,55),(0x7fc2c,55,55),(0x306b7,55,57),(0x1641da,56,58),(0x6fd25,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(322,![20,-24,-16,9,30,-11,-17,40,-6,3,-2,15,-13]),(310,![4,-25,19,-36,28,23,-4,-29,40,1,-37,11,-33]),(805,![0,13,-9,-40,-23,5,6,24,-15,34,4,-20,-39]),(70091,![2,-1,-1,-2,4,-2,-3,3,-1,0,1,1,1]),(20074,![1,-2,-2,-1,0,0,1,0,1,1,0,-4,0]),(538,![9,-17,-20,-7,1,1,9,0,13,11,5,-40,-1]),(0x1a260,![3,-1,0,0,3,2,1,-4,-3,1,-2,1,1]),(1001,![3,12,7,37,-9,-6,-13,12,-17,2,-3,-24,40])]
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
theorem conclusion : AffineWireTree.Solves t13593 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13593

namespace W113Vega13.C00.N13594
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13594
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13594.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x371600d58b4cb17d6c,0x11012000011,[.raw 2 0x3d77ff5 12 0x139020131012e012c020308]⟩,⟨2,0x2405454315a0738f18,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1340131012e020308012d02]⟩,⟨2,0x5aec58212e6f1ab04,0x1102111000,[.raw 2 0x3f5f57f 12 0x1340203040131012e012d06]⟩,⟨2,0x748a9abac826d5924,0x1101210000,[.raw 2 0x3f5ddff 14 0x1340201310130012e0223020b0a]⟩,⟨2,0x385f3291fe2db59294,0x1102110000,[.raw 2 0x3f5f5ff 12 0x134020131012e012d020308]⟩,⟨2,0x3187b11b36a08331bc,0x110101020001,[.raw 2 0x35ddffd 10 0x13a0201330203020206]⟩,⟨2,0x173cd9646bd7049ed8,0x1110012001111,[.raw 2 0x15f7f55 12 0x131012e012d020308013402]⟩,⟨2,0x39f61fdf9f9ffd4044,0x1101001020011,[.raw 2 0x177dff5 21 0x13702053a053905330a300a2304200418020f0f11]⟩,⟨2,0x32f6b0d03bdd5de030,0x110101010002,[.raw 2 0x35dddff 8 0x13a020131020304]⟩,⟨2,0x89e96e70d580185d0,0x1001010100112,[.raw 2 0x1f777d7 8 0x13102013a020304]⟩,⟨2,0x1c583e6c10dcfb4d0,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013a02]⟩,⟨2,0x174eb5ae382b43d0,0x1001010121010,[.raw 2 0x1f77777 8 0x133020304013502]⟩,⟨2,0xc671ff93008ce2308,0x1110010201111,[.raw 2 0x15f7f55 14 0x1310130012e0223020b0a013402]⟩,⟨2,0x216e1710bfff352c28,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d0201340131012e020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13594.length) := [(0x1b1268a1ef101092918,3,24),(0x2f352a721f86f1f88c,3,52),(0xbb6aa877cda3a73548,9,35),(0xbeda59e1cce31ca3b0,11,32),(0x12eae27e7b836e08130,11,45),(0x1738ac70cdf97519dd0,11,54),(0x741b9ebe3cbe2961b0,14,35),(0x2335debb24ec6e53f8,14,45),(0x6c511bfcd9efe11ca8,14,48),(0x10019c0d1d5e5d238,16,39),(0x1faa9fee0f357dd420,16,44),(0x63faee1e635219c3ac,16,48),(0x5436201cfa21de570,16,56),(0x13e9e018da84e04f570,18,34),(0x56a6dfc891e6c45e28,18,51),(0x73d676cd5bc5110490,18,54),(0x2ac7d75a61b702ed0,20,36),(0x48adbcaa7e03bd9618,22,35),(0x70a9cd76c1a08e538,24,24),(0x27339bf47ca0fd7f70,24,26),(0x187bfe4601fb45e25c0,24,45),(0x16f8b55e787a2db37c,24,48),(0x73ba47ad1faf042210,24,51),(0x38b328362f9407205c,24,55),(0x2ae8aac29e6f51b5d8,24,56),(0x349cabae364a492bf8,24,57),(0x7c3d4ef9cffe5820e8,24,58),(0x2648b8241450c43074,26,55),(0xbc254fd5800b64cb10,29,35),(0x1d686173ee0553e3750,29,36),(0xbf8b302349657a2d9c,29,45),(0x6956dd25ef1ccd04f0,31,54),(0x2788e9c4578896b160,31,55),(0x1ad34838633948294,32,39),(0xf1d1dde5a56e5818,33,39),(0x3b1246ed70d681a1f0,33,44),(0x9f8fb1afbca82ed164,33,55),(0xc80ae97641df2da60,34,35),(0x2b99716eca7c2134f00,34,36),(0x94134fb3bb9e95d8,34,40),(0x48913df3180941e70,34,42),(0x2e9617c8d31c41dcbb0,34,44),(0x3133033d1cd7b55f764,35,47),(0x25aa15554eead1a919c,35,50),(0x20a3e382047b87b21d4,36,46),(0x128b84beb03981044b0,36,48),(0x4e00e9c0b1fbb222c,39,46),(0x5865802f8a08ca576,39,52),(0x10db17da72f23479a0,39,55),(0x12af9230d9b4708be6,40,48),(0xb633c3db46d3005b6,40,58),(0x80119e0b58c9d5d60f,44,44),(0x820114f45b59c5512,44,55),(0x17ca6a1645628a475fb,45,45),(0x1b2a36578e508ad78fc,45,48),(0x7e38974ce1246c9616,45,50),(0x513752fd14aafd3f8,45,54),(0x46a39578243a0ef046,45,55),(0xe9b62c3307fb80fb1c,46,47),(0xaf48d9e32b960d184,46,48),(0x6d339abd251d09db4e,46,52),(0xb55e49578bdfcaa628,46,56),(0x9daab6656a375ed4ee,47,51),(0x536b1ba2ac6db630,47,56),(0xcd6f1126905a159ea6,48,51),(0x72a9bef38645d814aa,48,55),(0x1a496f4069cca5b8ee0,49,51),(0x4410c70e26006cc988,49,54),(0x127a2c7e9a3ce7a2c92,50,51),(0x3b4622aab260f6d856,50,54),(0xf942ee379bf4801da6,50,58),(0x786f873e02aba8f9c0,51,55),(0x2ecc75551e8b45ae4c,51,57),(0x19160026b7e9419eb55,52,52),(0x1a75ae27906fac2d020,55,55),(0x290d1c08e3bcf735f0,56,56),(0x1e7ab9a7b603f673b9,57,57),(0xfb758364a633caba2e,57,58)]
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
theorem conclusion : AffineWireTree.Solves t13594 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13594

namespace W113Vega13.C00.N13596
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13596
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13596.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,87240,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x3792b,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x24207,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩,⟨2,0x282f4,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,30916,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1340131012e020308012d02]⟩,⟨2,41203,0x1101210000,[.raw 2 0x3f5ddff 34 0x1340202933a03f4393238323702c52d082902283223642201dc1628100a0d058a19]⟩,⟨2,64106,0x1011010200111,[.raw 2 0x1d77fd5 27 0xa3505330531052b1422041602150214020e1913013a0139013406]⟩,⟨2,0x2b5b4,0x110101211000,[.raw 2 0x35ddd7f 26 0x503a37341933192f372e01293c2234200a1c0a1001b915013102]⟩,⟨2,58750,0x1110010201111,[.raw 2 0x15f7f55 34 0x2933a03f4393238323702c52d082902283223642201dc1628100a0d058a19013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13596.length) := [(1896,0,0),(2708,0,1),(3018,0,2),(3079,0,3),(2863,0,4),(3071,0,5),(3529,0,6),(2134,0,7),(3047,0,8),(3146,0,9),(3091,0,10),(2901,0,11),(2268,0,12),(1558,1,1),(3044,1,2),(2729,1,3),(3099,1,4),(3143,1,5),(2619,1,6),(3096,1,7),(3263,1,8),(2778,1,9),(2963,1,10),(3161,1,11),(2994,1,12),(1372,2,2),(3143,2,3),(2797,2,4),(2870,2,5),(3380,2,6),(3160,2,7),(2443,2,8),(2968,2,9),(3439,2,10),(2645,2,11),(3296,2,12),(0x74838,2,55),(1826,3,3),(2900,3,4),(3081,3,5),(3057,3,6),(2867,3,7),(2902,3,8),(3165,3,9),(2822,3,10),(2450,3,11),(3519,3,12),(1443,4,4),(2793,4,5),(3177,4,6),(3347,4,7),(2698,4,8),(3043,4,9),(3176,4,10),(3112,4,11),(3013,4,12),(1333,5,5),(3398,5,6),(3277,5,7),(2347,5,8),(3103,5,9),(3254,5,10),(2684,5,11),(3433,5,12),(1481,6,6),(1937,6,7),(3673,6,8),(2973,6,9),(2554,6,10),(2890,6,11),(2493,6,12),(1768,7,7),(3639,7,8),(2700,7,9),(2527,7,10),(3295,7,11),(3358,7,12),(995,8,8),(3211,8,9),(3664,8,10),(3094,8,11),(2987,8,12),(1545,9,9),(2907,9,10),(3039,9,11),(2652,9,12),(1244,10,10),(3180,10,11),(2789,10,12),(1963,11,11),(2075,11,12),(2266,12,12),(56667,12,51),(0x3ba2c,13,48),(15718,14,51),(0x10acdd,14,52),(0x237b4,15,46),(0x9b04e,15,48),(0x5c13d,21,48),(98571,22,51),(0x1bb137,24,34),(0x2d887,24,46),(0x68df4,24,48),(58634,24,51),(0x11de58,24,52),(0xe2eb1,24,55),(0x120a20,24,58),(91962,25,48),(0xafc79,27,48),(0x516bc,29,52),(0x63365,29,55),(0x173dbe,29,58),(0x342b4,32,48),(0x820e7,32,52),(0x4ef56,32,55),(0x5444f,33,34),(0x147adc,34,36),(0x29039e,34,44),(0x19b92a,34,45),(0x629c8,34,48),(0x98d5a,34,53),(0xd4ad0,34,54),(0x30b46,34,55),(0x29da9a,34,56),(0x211c15,34,58),(0x1acf8a,35,46),(0xae6b8,35,48),(0x2c1b29,36,54),(12197,38,48),(12581,39,44),(22883,39,45),(8657,39,51),(7578,39,53),(60093,39,54),(88342,39,57),(0xb7d32,43,54),(0x110654,44,46),(0x1c455,44,48),(78129,45,46),(0xc28cf,45,55),(0xbbc48,46,53),(0x75ba6,46,56),(0x9b0b4,46,57),(0x79170,46,58),(0x17ce9c,47,51),(0xbf045,47,54),(0x87c30,47,56),(0xdbcc6,47,57),(0x8be88,48,52),(0x3417e,48,53),(0x726b7,49,51),(0x704ef,50,54),(0x6a558,51,51),(0xcc5cf,51,55),(97355,51,57),(0x1af187,52,52),(0xa9e58,52,53),(45311,52,57),(0x11e4cf,53,55),(0xaac93,53,58),(0x6ce08,54,55),(0xb415c,54,58),(0xc4467,55,57),(0x7f845,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(16364,![1,-4,-2,1,2,-2,-3,4,0,2,-1,3,-2]),(82814,![2,0,3,0,0,-1,-1,-1,1,2,-4,0,1]),(1422,![22,4,30,3,2,-11,-6,-13,8,17,-40,-3,14]),(74169,![3,2,-1,0,-1,0,1,0,-4,2,0,1,-2]),(88134,![1,1,1,-2,0,2,2,-2,-1,-4,0,-3,2]),(303,![10,-18,5,40,-1,0,2,-5,-5,15,-15,-25,20]),(3309,![10,9,-17,0,-13,-25,30,18,-40,11,23,-3,3]),(818,![15,-3,15,12,-8,11,17,-25,-9,-5,1,-40,31]),(208,![36,-7,-4,-3,-5,-8,27,-29,-4,13,6,9,-40])]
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
theorem conclusion : AffineWireTree.Solves t13596 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13596

namespace W113Vega13.C00.N13600
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13600
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13600.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4f45117bd1c3aa46a,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13a020304012d02]⟩,⟨2,0x359fb8ded7f676718,0x1102110000,[.raw 2 0x3f5f5ff 12 0x134020131012e012d020308]⟩,⟨2,0x93177884a2c751e72,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x181b1f37e8d40cf32,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x994fa61fdac460a5c,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩,⟨2,0x495f5984a06949098,0x1110010201111,[.raw 2 0x15f7f55 27 0x53c0a3805370532052e0a2d0a230a22021f041604101417013402]⟩,⟨2,0x2979df398353536c4,0x1110012001111,[.raw 2 0x15f7f55 12 0x131012e012d020308013402]⟩,⟨2,0x4ef70a7c993725b74,0x1101001020011,[.raw 2 0x177dff5 14 0x13702013b01330130012e012c0a]⟩,⟨2,0x7316ff672106f0eb8,0x1101001010021,[.raw 2 0x177ddfd 25 0x137020a3d053b14340a331e30052e052d1e23021808102315]⟩,⟨2,0x706388ffc75d0041c,0x110101001120,[.raw 2 0x35ddf5f 10 0x13d0201380133013206]⟩,⟨2,0x4348324696e28e524,0x1001010110021,[.raw 2 0x1f775fd 10 0x1380133013206013d02]⟩,⟨2,0x344dec1a492a7b2e8,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x84d3f2f8683687d28,0x1001010200111,[.raw 2 0x1f77fd5 29 0x131020f3d193c0a361e3419320f30282e502446231e220e20061c5a19]⟩,⟨2,0x3184ddb59324f4f72,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d0201340131012e020308]⟩,⟨2,0x2aba46058cf7aee86,0x10110121100,[.raw 2 0x3dd775f 14 0x13b01330130012e012c0a013702]⟩,⟨2,0x13cc3569a0b50acbe,0x110101211000,[.raw 2 0x35ddd7f 29 0xf3d193c0a361e3419320f30282e502446231e220e20061c5a19013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13600.length) := [(0x1423f968b557a43908,3,58),(0x475b20f88f6fd00bb4,14,35),(0x40a7f1250069688450,14,48),(0xcdebc00718d05360,14,52),(0x123c3e34d1d3a1200,14,54),(0x259877ad426702e0e,16,56),(0x11251213a9007b8f18,18,48),(0xe19627674fa4f92e,18,52),(0x1d1baaaf4975f9fb40,22,48),(0x17d4a8322ab77ff8fc,25,34),(0x1506bc33fd6dccc2e,25,46),(0x31d9d8e7d3dae914,25,58),(0x18c5970031b8d591ac,26,34),(0x1f61123f08025e9bc,27,52),(0x1b37da0e3b5ef3a8ac,29,48),(0x54884e444bfd819f8,29,55),(0xee1ed1c8de037bcb2,29,60),(0x2a3b53f494c3db7e4,31,34),(0x164ad58a09237dca66,31,48),(0x12d0aa4ead5679448,31,59),(0xf9fcbb6fda1d2cd02,32,60),(0x181300d88672c48428,33,34),(0x9cf3e13643778548c4,34,44),(0x20f879c7c2cd4ce3d0,34,45),(0x3b02adb92ec62b39a2,34,48),(0x7328ed1c49a1d1ca64,34,56),(0xa61850555aa789192e,34,60),(0x60a8b6b80d823f2c,35,42),(0xc08fb6fa84d95f522,35,46),(0x74e685ad678df47cc4,35,58),(0xa1c65cccb02ab16cca,36,53),(0x977dd0720a71c9896,36,54),(0x10a005a1ab01b3cc12,36,59),(0x96b2e05d87e5589e,40,46),(0x741e9af5667acc9d,40,52),(0x314861eabdbb7bc3e,40,54),(0x10d9368fead7e0da4,42,48),(0x86f8316f8a0a11b2a,43,45),(0x9b8585ff3a5a9c4f83,43,51),(0x19100427f86443d2e7,43,54),(0x21f0ec8cc4525c5b5a,43,56),(0x1459a1e1184f526a68,43,58),(0x30d1c59441f783a72b,43,59),(0x15ff5a3f9d1723f3f8,44,47),(0x11c913c9a6e3fb2277,45,46),(0xc72b1747da7be7f98,45,47),(0x55427748dd595f1b38,45,50),(0xebadd00bb298bd37e,46,46),(0x17d63bc28ff12cef35,46,53),(0x22f277fb1d4f6403a3,46,56),(0x28b488045f3036d0e6,46,59),(0x12d3512f6d69f52273,47,51),(0x1595ca6d96f8d16dd,47,54),(0x171ea72d585aecbb4a,47,56),(0x1622475f30e3c0f06f,48,49),(0x226adbb5201029013c,48,57),(0xee732f27887ce93f,48,59),(0x3a3984bcf84e452d82,48,60),(0xd5f7ec01e44c0dc7c,49,51),(0x33c951b0a196b2bb7d,50,52),(0x7cd38e268a20901f,50,53),(0xe0dfe876a5f8cc51f,50,54),(0x2f0fe10a87dde3ae0b,51,56),(0x3e5371a5398476fce9,52,52),(0x1270495957f7f3d7a1,52,58),(0x242405843ad8b03f1c,52,59),(0x1a1fead823b150ed36,52,61),(0x2527186da967a5085b,53,60),(0xcb7ea316fb5944ec2,54,60),(0x6e3c1c697990b28f60,55,55),(0x1effe0bf7afe1b6d03,55,58),(0x4d1052a0d3ea504fa1,57,61),(0xda46aaa1e3bc6f442,58,61),(0x59ba1e9f195e5d70c,59,60),(0x2c4ef28f825c6df593,60,60),(0x30a45dbfaf4d048857,61,61)]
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
theorem conclusion : AffineWireTree.Solves t13600 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13600

namespace W113Vega13.C00.N13601
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13601
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13601.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,18316,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13a020304012d02]⟩,⟨2,55120,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1340131012e020308012d02]⟩,⟨2,64719,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,61501,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,97829,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,57752,0x1110012001111,[.raw 2 0x15f7f55 12 0x131012e012d020308013402]⟩,⟨2,0x4ffe0,0x1101001020011,[.raw 2 0x177dff5 25 0x13702053d053b05340a330f30052e052d06200218020f1415]⟩,⟨2,90459,0x1110010201111,[.raw 2 0x15f7f55 29 0x53d0f3c14381437142e282d1e2332220a1f101602120c104619013402]⟩,⟨2,0x1e00e,0x1001010200111,[.raw 2 0x1f77fd5 25 0x13102053c05360f340532142e0a2414231e220420061f1e15]⟩,⟨2,70086,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d0201340131012e020308]⟩,⟨2,27326,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d02013a020304]⟩,⟨2,6351,0x1001010121010,[.raw 2 0x1f77777 8 0x133020304013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13601.length) := [(1619,0,0),(3690,0,1),(2564,0,2),(2022,0,3),(2466,0,4),(2834,0,5),(2926,0,6),(2321,0,7),(2855,0,8),(2714,0,9),(2244,0,10),(2791,0,11),(2394,0,12),(0x1a36af,0,48),(1146,1,1),(1636,1,2),(2930,1,3),(4186,1,4),(3340,1,5),(1464,1,6),(2629,1,7),(4093,1,8),(1418,1,9),(1788,1,10),(2789,1,11),(2968,1,12),(1104,2,2),(4152,2,3),(3574,2,4),(2862,2,5),(2172,2,6),(2427,2,7),(3433,2,8),(2844,2,9),(2828,2,10),(1919,2,11),(3096,2,12),(686,3,3),(1498,3,4),(2411,3,5),(3641,3,6),(3909,3,7),(1293,3,8),(2638,3,9),(3406,3,10),(4199,3,11),(2048,3,12),(0x42382d,3,34),(0xc3575,3,58),(902,4,4),(2440,4,5),(3466,4,6),(2657,4,7),(2103,4,8),(2376,4,9),(2646,4,10),(4007,4,11),(2454,4,12),(1562,5,5),(2596,5,6),(2461,5,7),(2777,5,8),(2916,5,9),(2218,5,10),(2493,5,11),(2728,5,12),(888,6,6),(3387,6,7),(2717,6,8),(3234,6,9),(2988,6,10),(1643,6,11),(3864,6,12),(823,7,7),(3098,7,8),(3559,7,9),(3143,7,10),(1798,7,11),(2479,7,12),(1092,8,8),(1881,8,9),(2279,8,10),(4088,8,11),(2965,8,12),(1896,9,9),(3508,9,10),(1773,9,11),(1842,9,12),(1796,10,10),(2273,10,11),(2884,10,12),(1461,11,11),(4131,11,12),(511,12,12),(0x21bbf2,14,35),(0x1f7175,14,48),(0x2baff,14,51),(0x8a417,16,48),(82766,18,35),(0x7220e,18,48),(1769,18,51),(0x690d2,22,61),(71802,24,35),(0x3ca2d,31,48),(0x663bb,31,54),(0x1f6b66,34,36),(0x1e981a,34,45),(0x1c0bc0,34,55),(0x3c5fb,34,56),(0x5042c,34,61),(17688,35,39),(0x1218b2,35,46),(0x2035df,35,47),(0x7878f,35,57),(0x1ae5d6,35,59),(0x81cb7,35,60),(0xf1c47,36,54),(0xca6f2,36,55),(0xa9fa7,36,57),(0x86b4c,36,58),(15109,39,54),(16261,39,55),(0xa969c,43,48),(0xa2d2c,43,51),(0xd2d5b,43,52),(0xb20e2,43,54),(0xfc622,43,55),(0x21170,43,61),(0x14eda4,45,50),(0xe0055,46,48),(0x82913,46,52),(0x3e47d,46,54),(85560,46,56),(0x40f22,46,57),(0x1384f6,46,59),(0x19cf4e,46,61),(0x673a5,47,51),(18009,47,61),(0x1e63a,48,48),(0x83fee,48,56),(0xb067c,48,59),(0x9c10b,48,60),(0x14c545,48,61),(0x9741e,49,51),(0x252c4,49,55),(0xaf55a,50,52),(0x5082e,50,54),(0x7d6ce,50,55),(0xbca33,50,56),(0x6bf70,51,55),(0x6074e,51,56),(0xb1ee0,51,59),(0x46986,52,52),(0x1273cf,52,59),(0x4db82,54,60),(0x16ae9a,55,55),(42159,55,60),(0x459ad,56,60),(58517,56,61),(0x51862,58,61),(0x393e6,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(819,![12,-7,-20,7,16,6,-19,9,1,-6,-4,40,-39]),(697,![33,40,-3,-6,-9,18,-8,-36,12,-2,-35,3,5]),(321,![39,-5,-37,-32,-3,-4,25,10,-10,30,10,-40,-32]),(609,![9,-25,-22,20,30,11,-40,9,22,5,-16,-34,25]),(2146,![5,-30,-10,-8,14,9,9,12,11,-17,5,9,-40]),(304,![14,32,-12,-17,17,6,-18,-13,27,-40,-29,26,10]),(919,![1,-8,-21,40,17,-2,3,-35,25,4,2,-20,1]),(180,![19,-33,-9,16,22,3,-31,28,-15,-18,12,0,40]),(2328,![11,-1,-3,-15,0,31,-23,8,6,18,-27,-40,-8])]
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
theorem conclusion : AffineWireTree.Solves t13601 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13601

namespace W113Vega13.C00.N13602
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13602
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13602.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x21bb8,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩,⟨2,22381,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,55670,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13a020304013202]⟩,⟨2,43882,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,39798,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x4dbe0,0x1101001020011,[.raw 2 0x177dff5 14 0x13702013b01330130012e012c0a]⟩,⟨2,0x1a703,0x1110012001111,[.raw 2 0x15f7f55 12 0x131012e012d020308013402]⟩,⟨2,50431,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1340131012e020308012d02]⟩,⟨2,0x1f734,0x110101000121,[.raw 2 0x35ddfdd 12 0x13c01390132060133020304]⟩,⟨2,74724,0x1110010201111,[.raw 2 0x15f7f55 16 0x139013201310130012e02230c013402]⟩,⟨2,19401,0x1001010200111,[.raw 2 0x1f77fd5 21 0x13102013401320130022e012c0223022202030211]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13602.length) := [(2906,0,0),(7215,0,1),(6978,0,2),(5741,0,3),(5782,0,4),(6616,0,5),(6945,0,6),(4728,0,7),(6767,0,8),(6405,0,9),(5549,0,10),(6893,0,11),(6580,0,12),(3016,1,1),(5565,1,2),(6134,1,3),(7245,1,4),(7091,1,5),(5758,1,6),(6309,1,7),(7142,1,8),(6140,1,9),(5202,1,10),(6402,1,11),(5841,1,12),(2768,2,2),(6649,2,3),(7430,2,4),(6583,2,5),(6051,2,6),(6836,2,7),(6596,2,8),(5861,2,9),(6199,2,10),(7013,2,11),(5762,2,12),(2662,3,3),(5981,3,4),(6648,3,5),(7103,3,6),(6493,3,7),(6288,3,8),(6318,3,9),(6660,3,10),(6006,3,11),(5903,3,12),(0x584f41,3,34),(0x158da9,3,45),(82439,3,51),(0xbfc9d,3,52),(0xc2179,3,59),(0x11acb7,3,60),(2742,4,4),(5724,4,5),(6593,4,6),(6070,4,7),(6555,4,8),(6351,4,9),(6593,4,10),(5611,4,11),(6990,4,12),(3040,5,5),(6459,5,6),(6625,5,7),(6100,5,8),(6475,5,9),(6565,5,10),(6649,5,11),(5977,5,12),(3020,6,6),(6887,6,7),(6071,6,8),(6843,6,9),(6516,6,10),(6208,6,11),(6087,6,12),(3161,7,7),(5194,7,8),(7007,7,9),(6777,7,10),(5791,7,11),(7382,7,12),(3737,8,8),(6081,8,9),(5294,8,10),(6492,8,11),(6788,8,12),(3317,9,9),(6590,9,10),(6628,9,11),(5225,9,12),(3774,10,10),(6268,10,11),(7079,10,12),(2798,11,11),(6971,11,12),(0x2b06d8,11,35),(0x33675,11,54),(2953,12,12),(0x274bfc,12,48),(21467,12,51),(0x145103,14,35),(0x16a66c,14,48),(59354,16,35),(0x32fba,18,48),(0x37429,18,54),(21815,22,51),(0x1dd7f,24,35),(0x318c3,24,60),(0x19705,31,54),(0x3a4be9,34,36),(0x4d9e27,34,45),(0x1bf24,34,55),(0x20b7a4,34,56),(0x89671,34,60),(0xcc8c2,35,43),(0xe5c38,35,46),(0x20e5ce,35,47),(0x9c710,35,51),(0x169688,35,55),(0xb0462,35,57),(0x178045,35,59),(0x1f76e2,36,54),(0xcf29e,36,55),(15407,39,54),(61472,40,48),(0x10ae59,43,51),(0xce35b,43,55),(0x22dde,43,59),(38926,44,46),(0xa6966,45,46),(0x9a074,45,48),(0x14ad33,45,50),(10655,46,48),(0x4928b,46,51),(0x8e4a2,46,52),(0x32422,46,55),(0x1682c6,46,56),(0x75a62,46,59),(71976,48,56),(0x9018a,48,57),(0x55e0f,48,59),(10810,49,54),(0x15ef4e,50,52),(0xe3901,50,54),(0x14409b,50,55),(0x655cf,50,56),(0x4322e,50,60),(0x13525f,51,55),(14364,51,56),(0x19aed1,51,59),(0x31386,51,60),(0x109d1e,52,59),(0x72d5f,52,60),(0x7536f,55,55),(0x9451c,55,60),(0x2c0e3,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(31,![40,-40,-40,-11,39,0,-16,32,6,-26,15,8,-7]),(59,![26,-6,-17,-11,-16,15,19,-13,5,32,-14,6,-40]),(201,![14,10,7,-17,9,-16,1,-32,40,-25,-20,12,4]),(2103,![22,20,20,-2,-34,-40,8,27,4,-19,37,6,-29]),(331,![14,-12,-29,5,15,8,-9,13,11,-6,0,36,-40]),(1020,![8,21,-11,25,12,-6,-40,25,-21,5,-2,9,31]),(1347,![5,18,-18,-33,8,24,-24,-10,29,6,-40,-18,6]),(218,![5,-40,-24,-5,16,-5,-5,24,-1,-12,38,0,1]),(621,![10,1,-5,-6,-8,6,7,-15,10,-17,6,40,-26]),(177,![24,17,3,1,4,-8,-18,2,-20,-22,2,22,40]),(2122,![0,40,24,10,-8,-12,-3,-21,-14,3,-21,4,34]),(1628,![5,-6,-4,40,10,-17,2,7,-18,-10,19,28,1]),(0x2d16a,![1,-1,0,2,0,0,-2,2,-1,2,0,-4,2]),(1462,![15,-12,0,23,2,3,-24,20,-11,24,1,-40,18])]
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
theorem conclusion : AffineWireTree.Solves t13602 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13602

namespace W113Vega13.C00.N13605
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13605
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13605.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3c777,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,1027,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13a020304013202]⟩,⟨2,0x33836,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,62051,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,3991,0x1100100111200,[.raw 2 0x17df57f 10 0x13902013c0134012d06]⟩,⟨2,5718,0x1110012001111,[.raw 2 0x15f7f55 12 0x131012e012d020308013402]⟩,⟨2,32298,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩,⟨2,70188,0x1112010001111,[.raw 2 0x15f7f55 10 0x13c0139013206013402]⟩,⟨2,35126,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13a020304012d02]⟩,⟨2,18778,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1340131012e020308012d02]⟩,⟨2,32475,0x1102110000,[.raw 2 0x3f5f5ff 12 0x134020131012e012d020308]⟩,⟨2,18706,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d02013a020304]⟩,⟨2,0x190e2,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d0201340131012e020308]⟩,⟨2,45221,0x110101211000,[.raw 2 0x35ddd7f 12 0x13d012e012c022208013102]⟩,⟨2,0x1b9e6,0x1001010200111,[.raw 2 0x1f77fd5 12 0x13102013d012e012c022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13605.length) := [(8559,0,0),(17264,0,1),(17180,0,2),(17312,0,3),(16629,0,4),(16149,0,5),(16910,0,6),(17167,0,7),(16291,0,8),(16539,0,9),(17498,0,10),(17412,0,11),(17145,0,12),(8862,1,1),(17414,1,2),(18054,1,3),(16575,1,4),(15715,1,5),(16266,1,6),(17291,1,7),(16129,1,8),(16293,1,9),(17654,1,10),(17850,1,11),(17687,1,12),(9011,2,2),(16476,2,3),(16371,2,4),(15644,2,5),(16349,2,6),(17527,2,7),(16945,2,8),(16391,2,9),(17304,2,10),(17522,2,11),(17153,2,12),(9001,3,3),(17029,3,4),(17778,3,5),(15541,3,6),(16421,3,7),(16817,3,8),(16231,3,9),(16152,3,10),(17060,3,11),(17363,3,12),(0x1717e7,3,55),(8679,4,4),(17889,4,5),(16436,4,6),(16386,4,7),(17394,4,8),(17064,4,9),(16119,4,10),(16153,4,11),(16982,4,12),(9847,5,5),(16435,5,6),(15284,5,7),(18178,5,8),(16435,5,9),(15691,5,10),(15839,5,11),(16505,5,12),(9664,6,6),(17051,6,7),(15969,6,8),(17746,6,9),(17682,6,10),(16974,6,11),(15362,6,12),(8974,7,7),(16186,7,8),(16866,7,9),(17759,7,10),(17179,7,11),(17458,7,12),(0x192f2b,7,34),(9185,8,8),(16592,8,9),(15823,8,10),(16171,8,11),(16862,8,12),(9496,9,9),(16367,9,10),(16527,9,11),(16394,9,12),(8981,10,10),(17460,10,11),(16713,10,12),(9070,11,11),(16651,11,12),(9188,12,12),(0x3566c,14,48),(0x794a3,14,59),(0x63133,15,59),(0xfb742,16,48),(0x1631bd,24,34),(0x7bffc,24,48),(92516,24,54),(26352,24,55),(0x25100,24,59),(0x2a402,24,60),(0x2c8d5,26,59),(0x3a250,29,61),(0x42b75,34,35),(0x4f2fd1,34,44),(0x258da3,34,45),(0x225f8b,34,51),(0x27047d,34,55),(0x24ebcd,34,56),(0x225f5d,34,57),(0xb4b4e,34,61),(37785,35,39),(0x2a38ff,35,43),(0x24e2a9,35,46),(0x205702,35,50),(0x2ee2e0,35,58),(0x400b44,35,60),(0x1ab14b,36,52),(0x4ecaf6,36,54),(7975,39,54),(1402,39,56),(38899,40,48),(11346,40,54),(0xdee4c,43,48),(0xa4cb3,43,52),(0x89d61,44,59),(0xfaee2,45,48),(14753,45,59),(0x722be,45,60),(0x32675,46,61),(0x783c2,47,51),(0x5999a,47,56),(39428,47,57),(0x1e88a,48,49),(0x194bf5,48,50),(0x3177e,49,54),(0x27fb3,49,55),(0x1bb11,49,56),(0x1c099,49,59),(0x155bd9,50,54),(0x26796,50,55),(0x1c17b,51,51),(0x1b5c4e,51,61),(0x8f3e6,53,59),(0x13098d,53,61),(0xde3a1,54,61),(0x101566,55,59),(0xefc97,55,61),(0x4a578,56,59),(0xda2c2,56,60),(0x205b3,57,59),(0x16261f,58,59),(0x194f81,58,61),(30077,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(21703,![3,-2,-4,-1,3,0,-3,3,1,-1,0,3,-2]),(214,![5,23,5,31,-5,1,-17,-26,-1,22,-25,40,-22]),(1075,![3,-7,-8,1,-9,31,32,-20,-1,-40,19,15,-39]),(1490,![12,20,5,-40,-11,1,3,7,2,8,-16,-3,-20]),(1305,![13,17,-7,6,-12,-30,25,16,-40,9,27,17,2]),(89148,![2,-2,-4,-2,2,0,-3,2,1,0,3,2,-1]),(0x1e3b0,![1,0,0,-3,0,1,1,1,-1,-3,1,-4,2]),(65669,![4,0,0,-1,0,-1,-2,0,2,3,-3,-1,2]),(30214,![1,1,3,-4,-2,-4,2,2,-1,1,1,2,-2]),(1344,![7,6,29,-39,-20,-40,18,21,-5,6,15,16,-16]),(736,![12,28,23,26,-7,-16,-38,12,-3,-40,13,18,31])]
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
theorem conclusion : AffineWireTree.Solves t13605 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13605

namespace W113Vega13.C00.N13606
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13606
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13606.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x5219748,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13a020304013202]⟩,⟨2,0x2dfee5a,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x5e59cec,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0xcda6a8,0x1110012001111,[.raw 2 0x15f7f55 12 0x131012e012d020308013402]⟩,⟨2,0x36779e2,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0x8b8f138,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩,⟨2,0x3403d1f,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202013a020304]⟩,⟨2,0x4d05f19,0x1112010001111,[.raw 2 0x15f7f55 10 0x13c0139013206013402]⟩,⟨2,0x32cb687,0x1101210000,[.raw 2 0x3f5ddff 14 0x13402013c01390132022402230a]⟩,⟨2,0x4cb57bd,0x1102110000,[.raw 2 0x3f5f5ff 12 0x134020131012e012d020308]⟩,⟨2,0x562e910,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d0201340131012e020308]⟩,⟨2,0x59f068b,0x1001010200111,[.raw 2 0x1f77fd5 21 0x13102013401320130022e012c0223022202030211]⟩,⟨2,0x37c01dc,0x110101211000,[.raw 2 0x35ddd7f 21 0x13401320130022e012c0223022202030211013102]⟩,⟨2,0x23ef9bc,0x1110010201111,[.raw 2 0x15f7f55 14 0x13c01390132022402230a013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13606.length) := [(0x8d6f6,0,0),(0x11a80b,0,1),(0x11a9e9,0,2),(0x11ac8e,0,3),(0x11aab4,0,4),(0x11abb6,0,5),(0x11a532,0,6),(0x11a6ae,0,7),(0x11ae9a,0,8),(0x11ab2d,0,9),(0x11a3d8,0,10),(0x11a822,0,11),(0x11ad44,0,12),(0x8d1fa,1,1),(0x11add8,1,2),(0x11ad93,1,3),(0x11aaa5,1,4),(0x11af4f,1,5),(0x11a873,1,6),(0x11a379,1,7),(0x11b243,1,8),(0x11a754,1,9),(0x11a417,1,10),(0x11a4cd,1,11),(0x11a9c1,1,12),(0x8d70f,2,2),(0x11ab41,2,3),(0x11a81b,2,4),(0x11a590,2,5),(0x11adda,2,6),(0x11a99d,2,7),(0x11a42d,2,8),(0x11aca6,2,9),(0x11a789,2,10),(0x11a871,2,11),(0x11aca5,2,12),(0x8d5b9,3,3),(0x11a91c,3,4),(0x11a3cd,3,5),(0x11af41,3,6),(0x11aa62,3,7),(0x11a32a,3,8),(0x11acc5,3,9),(0x11a908,3,10),(0x11a6d6,3,11),(0x11adf2,3,12),(0x28dfc32e2,3,34),(0x504b9aa1,3,43),(0x42a9a341,3,46),(0x188b02a8,3,51),(0x16c7e4597,3,54),(0x36a67393,3,60),(0x1222f7e3a,3,61),(0x8d4f7,4,4),(0x11a861,4,5),(0x11aacd,4,6),(0x11ab14,4,7),(0x11a824,4,8),(0x11aa2d,4,9),(0x11ab42,4,10),(0x11a954,4,11),(0x11aa0a,4,12),(0x8d358,5,5),(0x11a8d5,5,6),(0x11af3f,5,7),(0x11a49f,5,8),(0x11ace2,5,9),(0x11ad5e,5,10),(0x11afce,5,11),(0x11a717,5,12),(0x8d61f,6,6),(0x11a8a1,6,7),(0x11a8dd,6,8),(0x11a890,6,9),(0x11a91a,6,10),(0x11a508,6,11),(0x11ad9f,6,12),(0x8d367,7,7),(0x11b0a4,7,8),(0x11a527,7,9),(0x11aabe,7,10),(0x11a8b2,7,11),(0x11a676,7,12),(0x9cab9998,7,48),(0x1a93915e,7,54),(0x8d0d1,8,8),(0x11af21,8,9),(0x11acae,8,10),(0x11aff2,8,11),(0x11a870,8,12),(0x8d4d1,9,9),(0x11a34f,9,10),(0x11a4fd,9,11),(0x11ab67,9,12),(0x8d8e3,10,10),(0x11ad3e,10,11),(0x11a57c,10,12),(0x8d8b7,11,11),(0x11a396,11,12),(0x8d793,12,12),(0x3b29d167,14,48),(0x5483111,14,59),(0x47bd674,15,48),(0xea13045,15,59),(0x1f745ed9,16,48),(0x3c476ea,16,54),(0x401c8a5,17,48),(0x1200e3ed,17,59),(0x15b9d99,19,59),(0x47eb58d,22,59),(0x269f2c99,24,34),(0x2c969ea,24,43),(0x10f10904,24,48),(0x9deb151,27,59),(0x5251f40,28,59),(0x55b252c,29,35),(0x5433d04,33,59),(0x37fbae44,34,44),(0x175bd66f2,34,45),(0xe14c2978,34,56),(0x311fb52,35,39),(0x6a03a559,35,46),(0xee35cdd2,35,50),(0x64921eb4,35,51),(0xa6546bd,35,54),(0xe00d3f2a,35,58),(0x6564b835,35,60),(0xddc8a9b9,35,61),(0x137555b3c,36,54),(0xb620e9,38,48),(0xf6e44,39,55),(0x373a73,39,61),(0x425e3a8f,43,45),(0x2f075cf4,43,51),(0x1a4fd28f,43,52),(0x51c3979,43,54),(0x30993b99,43,56),(0x36f6b932,45,46),(0x42e51d92,45,48),(0x9e11109,45,60),(0x1ef3805b,47,51),(0x8b9d610,48,50),(0xcd3aed3,48,51),(0x3dd861d4,48,57),(0x437ca80a,48,61),(0x3fe594f,49,54),(0x14260f68,49,59),(0x7f0e9c9d,50,54),(0x490ff154,50,61),(0x75ab0f6,51,54),(0x205a5f57,51,60),(0xabb9942,53,59),(0x132519ba,55,60),(0xe334a16,56,59),(0x1197d323,58,59),(0x88300378,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x28499,![3,16,5,-23,-2,-22,-27,13,9,40,-24,4,5]),(0x4f8dc31,![2,-1,-4,-1,1,1,-2,1,2,0,1,1,-1]),(86452,![20,-10,-40,-9,8,9,-20,11,15,-3,12,14,-8]),(0x8f4ff,![32,15,3,2,-5,-6,-19,-8,8,29,-40,1,13]),(21999,![1,34,-11,-10,1,-10,-5,25,-40,3,10,4,16]),(0xb0a99,![20,10,17,23,2,-15,14,-13,-14,11,-29,-38,40]),(0x341bd7,![2,14,-30,-26,11,12,-12,14,12,13,-11,-40,-10]),(0xca3f2,![13,40,-17,-10,-5,-33,-18,34,-38,35,5,34,14]),(0x259cd35,![4,1,-2,-2,0,1,-1,-1,2,2,-3,-4,0]),(0x78836,![34,-26,-40,20,23,-16,-12,4,-4,-14,37,4,40]),(0xd7f87,![9,3,-12,-26,-5,16,-33,7,11,-3,7,40,-17]),(0x37376d,![22,30,-13,-27,-11,-29,29,18,-40,18,15,8,-10])]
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
theorem conclusion : AffineWireTree.Solves t13606 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13606

namespace W113Vega13.C00.N13607
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13607
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13607.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1e3d3c3ba6675249a0,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0xde19320663c3936c2,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0xdb35aca7fa0499d00,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13a020304013202]⟩,⟨2,0xdd255163ae07c7d2e,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0x3f4639f892d2bc06e4,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩,⟨2,0x169e07c81380b67caa,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13a020304012d02]⟩,⟨2,0x326540e87664aaff6e,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1340131012e020308012d02]⟩,⟨2,0x215e4826764f6a9f4,0x1102110000,[.raw 2 0x3f5f5ff 12 0x134020131012e012d020308]⟩,⟨2,0x1300f507332af13bc2,0x1110012001111,[.raw 2 0x15f7f55 12 0x131012e012d020308013402]⟩,⟨2,0x64540dda4f58a3f28,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202013a020304]⟩,⟨2,0x3c071d479ef2bb87de,0x110101211000,[.raw 2 0x35ddd7f 39 0x58a3c048d36193332327d3001af2e1528042701962301fa2201f02001a010640309fb1b013102]⟩,⟨2,0x309dafbb366f67dac,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d0201340131012e020308]⟩,⟨2,0x301727e86b091490a4,0x1011010200111,[.raw 2 0x1d77fd5 23 0x53a19351933052d052b012a0a2216163c11013c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13607.length) := [(0x2bfdf1a7d82e446140,3,29),(0x17529b032f707ce70bc,3,34),(0x1a660360731009bd130,3,51),(0x5c6a9f66c3c98c75f3a,3,57),(0xe6459f29183bd7c146,3,58),(0x3ec9ad06dde07e49f4,13,48),(0x6aed7d54b90e1e4d2a,13,50),(0x4ec319091f2964b992,13,54),(0x7b62db75859448c47c,15,48),(0xa864e4ffe044567748,16,35),(0x708e6463624b916b2,16,46),(0x436a92fb69981b09c,18,46),(0x58ab9b70896f8b5d4a,18,54),(0xf360e6131dcc0ce26,19,54),(0x55249db86cfe6f3c1e,20,48),(0x94fc5808e9bb06f44,20,60),(0x194b96196fb41c4bb0,21,48),(0x123f5d26ba524f0fa38,22,35),(0x434183ee88eed8a2c,22,46),(0x13df4da4dc4536e1b8,22,54),(0xc97958a041406cb340,22,56),(0x138f76bf686f7e616,22,59),(0x2bf75100e60bb609c0,22,60),(0x73399598e1ea6d0748,23,51),(0xb1a5ab11fb3efb25ea,24,47),(0x7419fb5b7a55d4832,24,50),(0xb6b4a1fb32e6c32fe,24,51),(0x17c96ad5b49a8f02a8,25,54),(0x1672d54f49f7ff8930c,26,34),(0x1339c78892fde207e8,26,47),(0x4ccb0a7851c60fcf64,26,59),(0xdf623e1b3de1e2ec2a,28,60),(0x1fb25c44d816b18760,29,48),(0x58ab1d09aa5e970ec2,29,60),(0x4648c753f8bb896c10,31,34),(0x855732dd1295bad7d8,31,46),(0x438bf38c348d9c438c,31,54),(0x342b9d23bf62f2246a,32,48),(0x170447b01df958a852,32,59),(0x6977aa9d6d1b4c2adc,32,60),(0x8abff14080bce9cf5a,33,48),(0x1529598e5e057be5b0,34,40),(0x9838d50c5188018006,34,45),(0x2834f1e038a9e80ce,35,39),(0x6c0fe6017adfe5bcc0c,35,46),(0x695444072fa08b7fe04,35,58),(0x1abd814b1543cc341ba,35,59),(0x58cdca452924e6fb2,38,48),(0x250df5bdde92b822b,38,60),(0xa6cac329c6c59e6d5,39,54),(0x5b020bb7c66b0dae6,39,58),(0x78dff1703f42c9dd8,40,46),(0xbb5adb97066a20a77,40,55),(0x58c923cb15a750085,40,60),(0x17c5915484ea2277e0,41,48),(0x30f4c9a71490fcc5b,41,54),(0x34e82434ab9c46d48,42,48),(0x6215fbdc6034cb140,42,60),(0xf8295f23847d29bc96,43,54),(0x4ccd02dd1347fe7df2,43,56),(0x858f5755c80ba975b4,43,58),(0x260fb557c76b26c3af,45,46),(0xd1a79cc3800d9b6858,45,59),(0x16963e04f4524292d42,46,46),(0x7b415d5dfb99b8fbf2,46,57),(0x5082ccbf9ddeeffceb,47,55),(0x9ddc9ea8681c9deb08,47,56),(0x92b86dff1f1d8dc378,50,50),(0x17949836068d38ef9a7,50,51),(0x5d287d07b692f5640c,51,51),(0x312cd0d8755a164ea1,51,55),(0x178cb3d6b628164a9c,52,58),(0x26a7ec7115e75005fe,54,54),(0x5f7796ba4963b17a27,55,55),(0x538c75af87f8723efb,56,59),(0x202b79eeca7c489ecee,57,59),(0x2d350ba15062bcb9b8a,58,59),(0xbc07f7b9dc133eebe8,58,60),(0x78974ffd9e12ef821b,59,59)]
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
theorem conclusion : AffineWireTree.Solves t13607 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13607

namespace W113Vega13.C00.N13611
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13611
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13611.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x30fbe0a5c62f37035fdb30,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x2b9b34fb51191eb2456f60,0x1001010111021,[.raw 2 0x1f7757d 12 0x133012f012d020308013a02]⟩,⟨2,0x4f8d13efeeb721fd097210,0x110201000110,[.raw 2 0x35fdfd7 33 0x13a0201af383235323101af3001c82f0329022832240a1b14191e18321703a919]⟩,⟨2,0x59b50cebed1766de323c7c,0x110101000120,[.raw 2 0x35ddfdf 12 0x13a020133012f012d020308]⟩,⟨2,0x132746bdddd0f23a9fb96a,0x1001210111000,[.raw 2 0x1f7757f 45 0x79d38048d3402c53304f13003902f01e12e02ac2b04280b2705bc24141d028e1828170dd61b013a012f012d06]⟩,⟨2,0x11dd775d03172101533d6c,0x1102110000,[.raw 2 0x3f5f5ff 12 0x134020131012e012d020308]⟩,⟨2,0x25851c8c66a1a7756fc06a,0x1001120111000,[.raw 2 0x1f5f57f 41 0x79d38048d3402c53304f13003902f01e12e02ac2b04280b2705bc24141d028e1828170dd61b012d02]⟩,⟨2,0x1b28c328c92301112aba9c,0x1101210000,[.raw 2 0x3f5ddff 14 0x1340201310130012e0223020b0a]⟩,⟨2,0x22f3e29476be45b00a95d8,0x110101211000,[.raw 2 0x35ddd7f 29 0x143a1e380f370f360f34192e462446230420041f041d081c4619013102]⟩,⟨2,0xd2e5cb35e9391b65f99b6,0x1001010200111,[.raw 2 0x1f77fd5 29 0x13102143a1e380f370f360f34192e462446230420041f041d081c4619]⟩,⟨2,0x1cdaba27f58e27b32bd870,0x1001010100121,[.raw 2 0x1f777dd 12 0x13102013a01380136022408]⟩,⟨2,0x1137422800b9c84db58066,0x1201110000,[.raw 2 0x3f7d5ff 12 0x1340201310130012e020b08]⟩,⟨2,0x87be140b1000875928a58,0x1102111000,[.raw 2 0x3f5f57f 12 0x1340203040131012e012d06]⟩,⟨2,0x4336e3f1599a1fe6bf030,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩,⟨2,0x195ce194f7ee1e5eda9e54,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0x8d4973e7e95f009d01cae,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x133d628aeb161c0279c184,0x1110010201111,[.raw 2 0x15f7f55 14 0x1310130012e0223020b0a013402]⟩,⟨2,0x8ca0b8b4e6d0b373ca44e,0x11011020011,[.raw 2 0x3d75ff5 21 0x13801360135013401330130012d012b0211013902]⟩,⟨2,0x1c460989ff4bdfec7c0008,0x120100111100,[.raw 2 0x37df55f 19 0x13a013901380137013601350222020f012b02]⟩,⟨2,0xf9e201b5652bf937448,0x110101020101,[.raw 2 0x35ddfdd 8 0x135020133020304]⟩,⟨2,0xd67549b9cd305b670df6a,0x1001010110021,[.raw 2 0x1f775fd 12 0x133012f012d06013a020304]⟩,⟨2,0x28e7f66099c6a8dadd2fa,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b02013a013901380137013601350222020f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13611.length) := [(0x45e839e84aaea18d2e8ba,13,50),(0x1a3cb06cf66a1b429516a4,13,54),(0x8d372632515ebfde566290,13,56),(0x37990fc3162046cb2dfc58,14,48),(0xef3138d2bc8054dffb0e8,14,50),(0x3ee29ddb46ee511e0ead3c,15,47),(0x6fe4c3b05d5abc54ab2aac,15,58),(0x4b5376fb17d0e7f018fe58,16,53),(0x24000ef4be980a9ce2d52c,16,54),(0x48b4a4cbadc496d99d27e0,17,34),(0x604ce632731cc5f985759a,17,51),(0x1ca5350f78bad2783772c2,17,56),(0x15334acbaffafe8da92e60,18,46),(0x4f8c73cc6c83189d94d376,18,51),(0x1a9895da6319d7fe8e713e,18,53),(0x27cc163d56bff6ef14494a,18,54),(0x47172aea221abbc309e2a8,20,35),(0x3b57526b37f3c44679aea6,22,46),(0xced96d1cbc61676b12ca1e,22,51),(0x434da0ed3a897ea67f7b84,23,46),(0x4efbc281ab550dfc02c21a,23,56),(0xb1d9518693284752cb1c28,24,34),(0x734ab1a3da96195c46d468,24,35),(0x90aa985771867b309a87a0,24,36),(0x1e9856dd98c25aabcdb26,24,58),(0xaf5278aed336e88b16fcea,25,46),(0x35accf668d8ba812de37bc,25,47),(0x5a85c19a608cd63822d12e,25,54),(0x16efaf6f6dc05058a69a22,25,56),(0x2df41f89ad3cfb96bee8034,26,34),(0x1acdd9aa74c3d8547d02f4,26,35),(0xa00532a1e26ced3b0eca8,26,46),(0x28987f77c18e78691cffc2,26,56),(0xca0025a654c9647b29358,28,46),(0xa30475c962590135027794,28,56),(0x125aa19b7781f10fce30c88,29,45),(0xa7b41cec54f26a1895237c,29,58),(0x18619856603f54b147efe2,31,54),(0x7c8e6cbd0205296a195418,31,55),(0x1e9b4b68782d998fec9ed94,32,34),(0xb43f3fb74304878ad5c462,32,46),(0xe9f192fc6a4c80476d54e,32,47),(0x8dbc6c0ac4913f03ffb398,32,48),(0x1127ad41243ff7e829714,33,34),(0xadc2ddadb9ff1b47c85e0c,33,46),(0x7778642f6a5fd42cd37f54,33,56),(0x7c1ed8c9990420715b830,34,38),(0xe41a1facd32a552899602e,35,51),(0xc835a3fd4368de6eae5d6,38,56),(0x7ea467c7b022108cf70f9,39,46),(0x45efe738c2b8f6e2c9e50,39,53),(0x6de210201557e401019e6,40,43),(0x79f0580e0288a9a80b7cd,40,46),(0x1882eec6bdd7c751153d4,40,47),(0x4d45c9a7b47b385a59490,40,48),(0x9d284b221fd7b4b436239,40,52),(0xd84c7e09594659031ff1d,40,55),(0xa62af688d0814ba1ccea1,42,55),(0x184c81b6c406850a38661a,43,43),(0x2ae77109eae6c1d580fac5,45,48),(0x3b69aad4c5d46fec5258fd,46,54),(0x3ff8a70dc5de0c416d5b8dc,47,53),(0x44cb49ed8f6e335a527268,50,50),(0x16d9bf5e3ddac5ba399df19,50,53),(0x267cd8bc3ee9d8d777ef1b3,52,52),(0x84de4a5e04faf098247c66,54,54),(0xf8e9bb86cd5e52c1c9e9,54,56),(0x37111980f7621a8e0d8fb5,55,55),(0xf384cb2be0ea311fa230f1,57,57),(0x16a85a0ddc4c1a47d991070,58,58)]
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
theorem conclusion : AffineWireTree.Solves t13611 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13611

namespace W113Vega13.C00.N13614
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13614
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13614.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x152f4c3a295a25cbfb31e0,0x1102111000,[.raw 2 0x3f5f57f 12 0x1340203040131012e012d06]⟩,⟨2,0xcf4a71aa40b5b6070a564,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1340131012e020308012d02]⟩,⟨2,0x10be2fbadc31e1282f05b2,0x1001120111000,[.raw 2 0x1f5f57f 29 0x143b19380f3405330f300a2f052e0a2b01271424081d0e183c19012d02]⟩,⟨2,0xf20dcd14df9e906a27f7e,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0xbf5dc60d437cf90b47bd2,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x14121963922523f5f18648,0x1101210000,[.raw 2 0x3f5ddff 27 0x134020a3b05390532052d0a230a220421041602120610040e1917]⟩,⟨2,0x1cc972b5923c973bec6712,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013c02]⟩,⟨2,0x1ab774180e4fb551883538,0x110101020001,[.raw 2 0x35ddffd 10 0x13c0201330203020206]⟩,⟨2,0x157493962dc542c8b3afa,0x1201110000,[.raw 2 0x3f7d5ff 14 0x134020139013201310130012e0a]⟩,⟨2,0xfd4eb8b78f2c4fa48b7e,0x1010010201111,[.raw 2 0x1df7f55 16 0x1310130012e02230801390134013206]⟩,⟨2,0x29badda9d6b98e4afde80,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xe4d5484c8930387d2727e,0x1110012001111,[.raw 2 0x15f7f55 12 0x131012e012d020308013402]⟩,⟨2,0x3887782139ac58df6ac26,0x11011200011,[.raw 2 0x3d75ff5 31 0xf3b0a370a3623341e321430142b012a4623061e061d041906164b1b013902]⟩,⟨2,0x11ca3c7e70742c90903edc,0x11211000011,[.raw 2 0x3d75ff5 35 0x1fa3401fa3202ac30192f01fa2b022a032701c824321d0a1b1e18141704a619013902]⟩,⟨2,0x255bb71470767029dd20,0x101101210000,[.raw 2 0x375ddff 16 0x139013401320601310130012e022308]⟩,⟨2,0x3e5f6f198a8815033fa4,0x1110010201111,[.raw 2 0x15f7f55 27 0xa3b05390532052d0a230a220421041602120610040e1917013402]⟩,⟨2,0x2cf54f27fffa19ff13cea,0x1001010200111,[.raw 2 0x1f77fd5 27 0x13102053c053b0a3405320f2e0a2314220420041e021d14031e17]⟩,⟨2,0x172a249c08d537064477a,0x110101010002,[.raw 2 0x35dddff 8 0x13c020131020304]⟩,⟨2,0x10190ec0e32016e0ea8fe,0x110101011002,[.raw 2 0x35ddd7f 8 0x13c020304013102]⟩,⟨2,0x15127b9da49fe8d545e3e,0x110101020101,[.raw 2 0x35ddfdd 8 0x135020133020304]⟩,⟨2,0x688d69975fd50dbd3c08,0x1001010120010,[.raw 2 0x1f777f7 8 0x133020135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13614.length) := [(0x1431e8b7b9ee753b965ee68,1,24),(0x20527ec9d4a584cb199986,2,39),(0x928e0c68f3902d068f83c,14,14),(0x147902f487f638801b5240,14,45),(0x3662729e195934f30938e8,14,49),(0xa706cdc0caa023f371570,14,51),(0x1b31ca2bcfbe0cabde7014,14,54),(0x208a7b9a73140c17e0cd04,15,59),(0x84dad31c5f19a260d1478,16,48),(0x93c36b773648aeadf3880,17,57),(0xf923d586fa3c743b09faa,18,51),(0xa37a9b800427acf69a8d6,18,52),(0x56ba5517435dede1225c7a,19,51),(0x27bd9e696df27f412da7e0,19,54),(0x235de85b9c964180f103e2,19,57),(0x9e078b5d47eb9c8ddf584,20,51),(0x3b269d4ff3f1b6aea4261e,20,59),(0x1849929f1b316a80285738,22,35),(0xc2718634a6fb3b01c2d26,22,59),(0x287e20fff41a24e35bcbf0,24,35),(0x207133f53981e7d9f637e0,24,45),(0x76f57f19dd48653bb5952a,24,59),(0xaeb3036b9f40d6b5a3c90,25,48),(0x3c54f9b80c5f313e8e2ad8,25,54),(0x4f0be6c4f5d48ad7d6ece,26,51),(0x56b37974a813904c0316f6,27,51),(0x724ae053884cc0c1204ac,28,52),(0x1e91d4d563278fb4dcb33c,29,50),(0x20bd7daabd4898fd1031da,29,51),(0x4843ed7b3f10a5d7ae268c,29,55),(0x4c13f27ee276bb51f71c,29,59),(0x76cdf73c4b89c4c5a90538,29,60),(0x2e2da61171dca1b18a8996,30,48),(0x10ade9e00527db21d8746,30,57),(0x3c3375f504cd38f560a2e,31,46),(0x12c1abede3c9d6dbbec166,31,48),(0x28d1d8d0ae11c788b4cae,31,54),(0x2a2853fd3dc709ab7ca4f4,32,47),(0x2e09e429c0c72115b9d76,32,52),(0x134aceaf8bebce14281136,32,56),(0x1e7925efa5b9ce5c90a0c4,33,36),(0xf5620b9aaf611e5e9517e,33,48),(0x60be43a8abb577dcd87d2,33,59),(0x7bac2e3a2dac8513ff0494,34,55),(0x3c72ba47253d9bd968f8c,35,39),(0x1412dc893f50a52cbee1e5e,35,47),(0x1228a36a8dbc396a5f100,35,56),(0xaa3bac3798faaa55219280,36,46),(0x21c482179ae334415df7f,38,59),(0xef14aace456e94fea856,39,51),(0x96652084c990006d8bc01,39,52),(0x720c7b04de2623681ac96,39,54),(0x6bc340933aa7e9defba03,39,55),(0xe4615060bf7502a4fcbf2,39,57),(0xf9e7b205acd7cb8cdc9d,40,52),(0x1ec2668e95e675846b793,40,55),(0x4317ba2b9a4799da459ac,41,48),(0x1a76b1b855ecb4ee84800,42,52),(0x4d739fd6d7cde84e05b,42,55),(0x4a76b8958d6539c042bf34,43,43),(0x32e902179e97b569e984ed,44,47),(0x464e8a5e26718f147b7bf5,46,46),(0x328639639657139d5996d,46,59),(0x8fded7d8251f05068806a8,47,59),(0xa434848a3fdc674033823f,50,50),(0x183f84c10efc3ee86528c,50,55),(0x902b9309026c1ebe69cc08,52,52),(0x434a022b6df663d4fabd5e,54,59),(0x2b1c2dd9202ce4c4d73590,55,55),(0x2dacf683821e5728f0359c,56,56),(0x20754c6f82fe83c44ef1ae,57,57)]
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
theorem conclusion : AffineWireTree.Solves t13614 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13614

namespace W113Vega13.C00.N13615
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13615
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13615.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xcd350d689795110acf7e,0x1102111000,[.raw 2 0x3f5f57f 12 0x1340203040131012e012d06]⟩,⟨2,0x187c63b6792ac2739eace,0x1001102111000,[.raw 2 0x1f5f57f 27 0x143c053b19340a2f142e052b0221021f0215021202112317012d02]⟩,⟨2,0x39e82544f3aa8125a18ee,0x1001120111000,[.raw 2 0x1f5f57f 29 0x143b19380f3405330f300a2f052e0a2b01271424081d0e183c19012d02]⟩,⟨2,0xece56a54c778ee381a16,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x9f757b55386176ad90b2,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x17d66d1457fe42879d040,0x1001010201110,[.raw 2 0x1f77f57 29 0x13c021e3b19371e3519341e2e1e2d012a282450233222161d0a125519]⟩,⟨2,0x1372bd65cbce8c088b928,0x1001010200111,[.raw 2 0x1f77fd5 27 0x13102053b0a3405320f2e0a2314220420021f021e021d0a031917]⟩,⟨2,0x14f13ea4608eb9ede4472,0x1000120111100,[.raw 2 0x1fdf55f 27 0x53c0a3b053905330a300a2e052d0a2c0a24081802151e17013202]⟩,⟨2,0xaa8ba613ce7a35780d8c,0x11011200011,[.raw 2 0x3d75ff5 31 0xf3b0a370a3623341e321430142b012a4623061e061d041906164b1b013902]⟩,⟨2,0x291a1d4e4921828985da,0x1110010201111,[.raw 2 0x15f7f55 27 0xa3b05390532052d0a230a220421041602120610040e1917013402]⟩,⟨2,0xc3b30ab926ddb62a4a44,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x5d3ef8aa6393cd38d98,0x11211000011,[.raw 2 0x3d75ff5 35 0x1fa3401fa3202ac30192f01fa2b022a032701c824321d0a1b1e18141704a619013902]⟩,⟨2,0x6d15f121d6f89eca8d66,0x1110012001111,[.raw 2 0x15f7f55 21 0x53c053b05310a2e0a230221041f040e0f11013402]⟩,⟨2,0x860b60ac429f9c10794c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x19b521f3293ecd7dc268c,0x1001010101210,[.raw 2 0x1f77777 6 0x13c02013502]⟩,⟨2,0x6acb04bbc2f9eedcc67e,0x1110210001111,[.raw 2 0x15f7f55 27 0x53c053b0f390a320f30052f052e0a24021d0210060e1417013402]⟩,⟨2,0x1d20f5043596896b59288,0x110101010201,[.raw 2 0x35dddfd 6 0x13502013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13615.length) := [(0x11b11b20e03d8d36e9f4a0,14,35),(0x72edb587481e0df9500fe,14,50),(0x5ad23b922275eed60412,16,48),(0x275d21d38f3f03fcd2ddc,16,57),(0x20645eec5558feb30ccbc,17,57),(0x32bd98a7c2ace4033878e,18,53),(0x40766deb6b59845c31a0a,18,57),(0x180238993fdfaa7175798,19,48),(0x2e416a45fac6c35a17d00,19,51),(0x3ca5795100e8ee043ca90,19,53),(0x4e4e36ebef82f7bb92c4,20,51),(0x7a19d84aecd48a285426,20,57),(0x558c0584715dd8524a14,20,59),(0xa08cb7b1648cca79ef4e,21,59),(0x30a24f686fbe7a78b049a,22,49),(0x784c006250e407a5b9a6,22,57),(0x35f8b7bdb11f54c99b34c,22,59),(0xfa5fa76cbc624f0299cc,24,29),(0x687a59e920bfb3eafabdc,24,34),(0x91e0f0a08856f0f16b7e0,24,35),(0x170383e55969e34088ffa8,24,36),(0x839e7d0e00b915b5b91d6,24,51),(0xc2685d81edc4a86ef996,24,52),(0x29ef536fe3ae3af9d3b4c,25,46),(0xee89783e7a5531db1e3a,25,52),(0xb4f8b3aabb07d9f0624,26,29),(0x280fa4cf2044fb0c54980,26,36),(0x4c12dd9f83366f8df13f0,26,46),(0x25a79d3f58b0349f95084,27,34),(0x5a517d4eec38468c5764c,28,34),(0x8020fa6cbb381fb823590,28,52),(0x2084f7e9fea3e81cbfa64,29,29),(0x3037f471f9d943acccea8,29,31),(0x17d4cbe7e3ddca917662c,29,32),(0x12560730effe660673bd6,29,44),(0x853a2b3a2910852396b16,29,51),(0x5a17e51bd447eaf08eac,29,52),(0x347bac291db64e6ee5a7c,29,59),(0x12849fd23b928113e57fc,30,46),(0x6c17b7f1d77580961ba8,30,52),(0x516914866405e80e5c2fa,30,55),(0x7679744d2997c98383c6,31,53),(0x3d298d0240febc65830de,31,55),(0x2652777b6ff2c8d474930,32,46),(0x7df3065bd2e37a4b68b1a,32,47),(0x34d83ef9d2dfed71faf62,32,52),(0x42ab72d52f3f546590a84,32,55),(0x570fe8a4d98c00cf0a1ac,33,36),(0x29cf1c1be5aabef5158d6,33,46),(0x15ab8437bd777d382ef2e,33,48),(0x41791c00d3c0baf403564,33,57),(0xdc959f2110b4b6ff1d7b4,33,59),(0x64aab95d6c4f61b9e988,34,38),(0x5ac407f3d170e6dfbd88,34,40),(0xc53f1879b165c1a2d26,34,42),(0x3d9eb8136dcdb862c1892,36,54),(0xa7ceb00044299138f51f,38,46),(0x4aa977d1fcb809749c5f,38,59),(0x5059508c9030d056ad2f,39,53),(0xac23155052ddfb638489,39,57),(0x1174f20d78d087688e1c2,40,59),(0x4f748e89c6d6aad2711,41,54),(0xc337ed398ccc973f3384,42,54),(0x48fd2eba63d9f32acaf,42,55),(0x596e3bb84e0c95fad6609,43,43),(0x5e55d5591917dff3cfad,43,51),(0xbf56daf45413eb2c235a9,46,54),(0x1f770dc61976e5c98e8c4,46,59),(0x169e59b448de2025656353,47,51),(0xeffd0437e29c0e07b0ed8,47,59),(0x37335bb2e9d3a4bf3b75,50,50),(0x99f21d2e5cccfe31fec0,51,51),(0x151c5549bf1c61f2997d89,51,60),(0x28aba04bb0519afb68e63,52,52),(0x18251da08ee4c1c049089,56,56)]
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
theorem conclusion : AffineWireTree.Solves t13615 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13615

namespace W113Vega13.C00.N13619
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13619
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13619.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x2c9c06f7ddf0c8d5aea2,0x1110210001111,[.raw 2 0x15f7f55 14 0x139013201310130012e0a013402]⟩,⟨2,0x1e3f1e6a0cc1e88ca566,0x1110010201111,[.raw 2 0x15f7f55 14 0x131012e012d022202030a013402]⟩,⟨2,0x8d43df60806d5d447044,0x1001020111001,[.raw 2 0x1f7f57d 12 0x13a02013e013c0132022408]⟩,⟨2,0xfe93eb86c4b2d2f217c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x275e33879d964baba67a,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x2727b896bd5b6df5f490,0x1100100111200,[.raw 2 0x17df57f 12 0x13902013d0134012d020308]⟩,⟨2,0x34f5a69149621d8de9c4,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13402013d01390132020308]⟩,⟨2,0x4c18dd76011c5c09c080,0x1201110000,[.raw 2 0x3f7d5ff 14 0x134020139013201310130012e0a]⟩,⟨2,0x348a2cd16edf86372bf0,0x1101210000,[.raw 2 0x3f5ddff 14 0x134020131012e012d022202030a]⟩,⟨2,0x3175f407c903abedde02,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1340131012e020308012d02]⟩,⟨2,0x6d8226444ba519accfba,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13c0224020306013202]⟩,⟨2,0x37811acc5900730ebcca,0x1001010112001,[.raw 2 0x1f775fd 6 0x13a02013e02]⟩,⟨2,0x141c794afeaf7eba4842,0x110101002110,[.raw 2 0x35ddfd7 6 0x13e02013a02]⟩,⟨2,0x8c94697ba99a3034ad3a,0x110101001120,[.raw 2 0x35ddf5f 8 0x13e020133020004]⟩,⟨2,0x2c2e2ebfdef1165bc06e,0x1001012110001,[.raw 2 0x1f775fd 10 0x13a012c012b06013e02]⟩,⟨2,0x3bacc9658d6e95e47ac2,0x1001010200111,[.raw 2 0x1f77fd5 29 0x131020f3e19380f370a360f340a32192e502446230820061d061c4b19]⟩,⟨2,0x39302fd3d3641552df3c,0x11011020011,[.raw 2 0x3d75ff5 23 0x13c013a01370336043401330330032d020d0713013902]⟩,⟨2,0xfc40bfd72faa60da5f0,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩,⟨2,0x26ef8412ddc4c2b3396,0x111021000011,[.raw 2 0x357dff5 10 0x13202013c0224020306]⟩,⟨2,0x214b4386f4eb95581a12,0x1021010000111,[.raw 2 0x1f77fd5 29 0x13d020f3e19380f370a360f340a32192e502446230820061d061c4b19]⟩,⟨2,0x3301772ef586b866c40,0x1001010120100,[.raw 2 0x1f777df 12 0x13c02013901360132022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13619.length) := [(0x2411dfc9eb0634d1315c,13,34),(0x55e89fb40af9d00ae1d4,13,47),(0x408f16fa05615691795c,14,61),(0xd40c6ecfdb156a154b0c,15,34),(0x3d44e2055b469cb83efc,15,47),(0x922d49e03563d34cf918,16,48),(0x765f86077299a8ae31bc,18,51),(0xadc782912106fc7fd228,18,60),(0x382ead7b5b9faa535a90,19,48),(0x2087c4fbeac3337046ae,19,61),(0x15793a6926bf82e33ee3a,21,51),(0xfe0a8f07836cc565a400,22,46),(0x1a2e0dafdedf0cdfbe3c,22,51),(0x6ec1c7da275c67638540,22,61),(0xb069bb39649367318698,23,36),(0xc1a5d04401a51b9200ca,23,46),(0xcdf3269f110418f7a990,24,35),(0x17e3b34a3cbc7c39d79e,24,62),(0xc376c239e9c98210f1fa,25,46),(0x1dc7950922eb33408e10c,25,61),(0x2cfeea579660ba34d980c,26,34),(0x16c2ae80e9dcd4b292fb2,26,46),(0xff5f8f22df9a808025b2,26,51),(0xcd231cb06bde3c576c34,26,61),(0x26fbb63251d06a2b363cc,29,35),(0x4a1b4f8f474ca7fdbfe,29,58),(0xd4338ffa9fb93890062c,32,34),(0x128343a53d8486b02d114,32,46),(0x7ead26708581f21fd544,32,51),(0x535d3dd58bff619dbeb6,32,62),(0x279865bce3c1e83ede0cc,33,34),(0x1d6f3a8ff3a622e3abfa8,33,36),(0x7c36a58399aa2c7c03e8,33,46),(0xe293ff0fd99fb1190f18,33,47),(0x608694066d8a1abbfa6,33,51),(0x2c112f7cb1fb059ca928,33,61),(0x2c59bb7c7998b44e607a,34,38),(0xda8ecf25af36749e7c6,34,41),(0xd0d6a8a3f222f358b90,35,39),(0x6150fbb55b827bd492f86,35,51),(0x41272be81ab7700935e9a,35,56),(0x40c710c3c4aa8eb87d018,35,61),(0x3a3685194a54ed726fe6,36,48),(0x94eb02fa4a59f44eb72,39,45),(0x97652b83e243b39f698,39,52),(0xef619572ef08a3ed51d,39,55),(0x10cddadd029cb7e1ff81,39,60),(0xda5a71c604df69bbb01,39,62),(0x1a38f7621ceb119e21,40,48),(0x121d11f0a64d4c3cd63,40,52),(0x2a1375ecfceb2c66bc7,41,48),(0x720702fcc8d97add04c4,43,55),(0x107e8ba0f20e3f6b9b1c5,44,62),(0x4a6e96a090522fe058db2,45,61),(0x1a8970b4672f4ba8ee621,46,46),(0x14146b9577606ff15846e,46,54),(0x847cca47719dc62ede69,47,48),(0xd394214be019dcf41955,47,51),(0x17e4fad2c181cf642e0fe,47,53),(0x48537300c7116e40e2c84,47,60),(0x1d3d3280cf5afb0be1cd3,50,50),(0xcd0dd5ba239a15686c51,50,53),(0xbaf4230b31453d601f30,51,57),(0x3723a00d4aa6595088c00,52,52),(0x15ffeae0927c3996de11,53,56),(0x47c9ad3fef11db526f90,54,56),(0x2922c5c54c9f828b298c1,55,55),(0x1c36dd26e2e0a1c209f69,57,57),(0x592b83459f103e6ac86e,57,62),(0x190ce7d5924b9da6c631d,60,62),(0x2d937ac90c6f7458030aa,62,62)]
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
theorem conclusion : AffineWireTree.Solves t13619 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13619

namespace W113Vega13.C00.N13620
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13620
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13620.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x296f1f8079e8d6c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x14f7e8163ac24fe6,0x1102110000,[.raw 2 0x3f5f5ff 12 0x134020131012e012d020308]⟩,⟨2,0x33faf4b69d9ae4fe,0x1100100111200,[.raw 2 0x17df57f 12 0x13902013d0134012d020308]⟩,⟨2,0x2d275c96463a8108,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1340131012e020308012d02]⟩,⟨2,0x4194e2155f4d071a,0x1101210000,[.raw 2 0x3f5ddff 14 0x134020131012e012d022202030a]⟩,⟨2,0x36816dd403c17d34,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13402013d01390132020308]⟩,⟨2,0x16f059ebdb337ae2,0x1201110000,[.raw 2 0x3f7d5ff 14 0x134020139013201310130012e0a]⟩,⟨2,0x233599d5981f69c4,0x1110210001111,[.raw 2 0x15f7f55 14 0x139013201310130012e0a013402]⟩,⟨2,0xabdcbb3f5806b84,0x1110010201111,[.raw 2 0x15f7f55 14 0x131012e012d022202030a013402]⟩,⟨2,0x1d4a9f7e6906f1ca,0x1001100111200,[.raw 2 0x1f5f57f 12 0x13d01390134020308012d02]⟩,⟨2,0xa5cc374f1d2b6480,0x1001010120001,[.raw 2 0x1f777fd 23 0x13e02013b0139013601330130012e012d012c02030213]⟩,⟨2,0xa92b9ce8bc59184,0x1001010200111,[.raw 2 0x1f77fd5 25 0x13102053805360f340532142e0a2414231e220420061f1e15]⟩,⟨2,0xb9bdd84fb198d84,0x11011020011,[.raw 2 0x3d75ff5 23 0x53e05370f360f3405330a300f2d0218080d1e13013902]⟩,⟨2,0x26a3ebc424ddffd8,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0x25c155e5f6f74c0,0x1010010201111,[.raw 2 0x1df7f55 16 0x1310130012e02230801390134013206]⟩,⟨2,0x1b5cf859bdd59d24,0x1110012001111,[.raw 2 0x15f7f55 12 0x131012e012d020308013402]⟩,⟨2,0x2081f12dcac0eb48,0x110101021011,[.raw 2 0x35ddf75 12 0x13901360132022408013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13620.length) := [(0x5a3c4a648b5ca348,1,29),(0x15e8fba22fa179898,1,54),(0x6d4ece4d09d9c25a,1,57),(0x70661a399d401ed72,3,61),(0x41e61b07d5c573ac4,3,62),(0x98f01d12b392830,16,48),(0x1a3c46d2cef2133e,16,56),(0x7a1ace8ea690ad74,19,46),(0x7abd10822b6575c0,19,48),(0x402820d904ecc7bc,19,51),(0xdf1e73ed29da164,19,57),(0x7010e3d586b6741e,22,46),(0x755ba195967d516,22,51),(0xc4f87e46c8455646,25,46),(0xb0cdfa6c56734178,25,61),(0x911684187960a1d6,26,61),(0x36928d760c298924,29,29),(0x10482df2d919ea48c,29,34),(0x947c783192d2ebbc,29,35),(0xe3c9717ca6c9e9a0,29,45),(0x5b9e155aadbeac6e,29,57),(0xb060cbd0ba7f568,30,46),(0x1f12d7f080c842e8,32,51),(0xe8412cf9c487cf5c,33,34),(0x29b20e4be67f776a,33,51),(0x27bc4226443c86ba6,34,48),(0xfddb18b955bc1528,34,51),(0x1729192a00af39e62,34,54),(0x41951d0e20d769e5c,34,55),(0x8a05b80153ad1974,35,46),(0x8db0681666cffc6a,35,47),(0x414673cd13bd4ebbc,35,48),(0x62b04f077c76351ea,35,51),(0x3f424e760a6c84c76,35,56),(0x5971be2301df3d918,35,59),(0x1d72d5a13533f3b3c,36,46),(0x65d51cb0b57480642,36,48),(0x1939dc9b72d0f1708,36,51),(0xb4ae504dbe8bfaa,36,56),(0x1de9360e4a8878e4c,36,62),(0x19f03f4e5335793e,39,54),(0xa18d7886b0fd816,39,55),(0x12df75c4ae2a587a,39,57),(0x7867f3548a47619,39,60),(0x176a43f41602b4c9,42,51),(0x14c4dc6711bd053de,43,48),(0x155d05077a81128e8,43,60),(0x24a471cf84ed1b5ea,45,47),(0x3e45f385080e92faa,45,61),(0xd0c5e964691fea7a,46,47),(0x903e7bc343698add,46,48),(0xb2aaa1e3951972b,46,52),(0x27766537bbc52ee5d,46,54),(0xee9ceeaa72643560,46,55),(0x1e1463b4a2a70720d,47,51),(0x104f392ca4b24112e,47,54),(0x19b9b55cab02d8940,47,60),(0x5eebfa0d5fa6a804,47,62),(0xbd30da3d1da2c79,48,50),(0x173003f0e3f17ff15,48,56),(0x105321c5adeacaa93,48,62),(0x1d5c747cb88a53b2b,49,51),(0x10f9fdc99157fe726,51,57),(0x2d732bea65a10c504,52,52),(0x16a579f2dac9b4f3d,54,54),(0x433789a1d75d5f6b0,54,57),(0xd7fc265f0be4c770,54,59),(0x8ac0e5f022d7e7a6,55,55),(0xc4b2fff7ced1bc56,56,56),(0x22587df36e6d32f0b,56,62),(0x541f7d3fb1153dbf2,57,57),(0xc0942c24b54e78c9,57,59),(0x17596e9674b73d634,58,62),(0xcc357d57f55f3d5,59,59),(0x82e714f767d3120,60,61)]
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
theorem conclusion : AffineWireTree.Solves t13620 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13620

namespace W113Vega13.C00.N13623
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13623
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13623.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x2cea4b16f76e02015948,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13f013c012f06013202]⟩,⟨2,0x5181b23271ef0e9b04bf8,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x1e8d0326c1830e3ac98a8,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x193822722ca02f7ff08c4,0x1100100121100,[.raw 2 0x17df75f 23 0x13902013c013a01370336043401330330032d020d0713]⟩,⟨2,0x80840c4be24c29056ba10,0x1001020111001,[.raw 2 0x1f7f57d 12 0x13a02013f013c0132022408]⟩,⟨2,0x2668b8e39ec4374f97e84,0x100102111100,[.raw 2 0x37df55f 10 0x13f013a012c06012b02]⟩,⟨2,0x337957a0141f34c386328,0x1001010112001,[.raw 2 0x1f775fd 6 0x13a02013f02]⟩,⟨2,0x2aba8cd0298bdccc19012,0x1001010110021,[.raw 2 0x1f775fd 10 0x133012f012d06013f02]⟩,⟨2,0x19368942ec834369de438,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13f013c012f06012d02]⟩,⟨2,0x451887edb9966d9f22ab4,0x1101210000,[.raw 2 0x3f5ddff 21 0x13402013f01380130012f022d02230222040c0211]⟩,⟨2,0x5320b8859e223fc382b3c,0x1201110000,[.raw 2 0x3f7d5ff 12 0x13402013901320130020c08]⟩,⟨2,0x3f8a0ee595503091e0cc4,0x110101211000,[.raw 2 0x35ddd7f 26 0x3c3d23371936232e01290128462314200e1d0a10019115013102]⟩,⟨2,0x30ca747ea7818eb073bca,0x110101001120,[.raw 2 0x35ddf5f 10 0x13f020133012f012d06]⟩,⟨2,0x381023e078195016203c,0x1001010200111,[.raw 2 0x1f77fd5 26 0x131023c3d23371936232e01290128462314200e1d0a10019115]⟩,⟨2,0x99c77bfe4807e68565c,0x1110210001111,[.raw 2 0x15f7f55 12 0x13901320130020c08013402]⟩,⟨2,0x37a26ebb898168f9e409c,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩,⟨2,0x648200721a1974cae16f6,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13d013c0130020c08013202]⟩,⟨2,0xd22d4165f4579010513e,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013f013a012c06]⟩,⟨2,0x8d35c9ada894b21ddda8,0x1110012001111,[.raw 2 0x15f7f55 12 0x13f013a012d020c08013402]⟩,⟨2,0xa1ec525a5fbf75720d34,0x1011010200111,[.raw 2 0x1d77fd5 17 0x1e3e1e2d052b01290a2216163c0d013d02]⟩,⟨2,0x21dc205e018b6e6770160,0x1110010201111,[.raw 2 0x15f7f55 21 0x13f01380130012f022d02230222040c0211013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13623.length) := [(0xdeacdb2c34f086d64c994,15,34),(0x1ed1787b868cc75b61c046,16,48),(0x8c7c62d5178283cb49f5a,16,54),(0x1347cbc151ecd9d4562974,16,57),(0x735e9a54267dec1ebab66,16,61),(0x325c2fec316ce6e9fc724,16,63),(0x29842e7efab1e928f8624,18,51),(0x72ccb12a49c17bc6ddee2,19,48),(0x21713ced826ecf77d6462,19,51),(0x16f787720b1d703d81a14a,22,46),(0xe74a604fc7d4bbe97c816,22,51),(0xb876b609f26a65636cc4,22,55),(0x5472f9a8805e57c2bb32,22,62),(0x8143a11b6f91036f62f80,24,35),(0x1c779a8ec295d66b87ac74,24,61),(0xb74ee2396786cfa370d4,25,36),(0x1ab960ff02527f04bdcfb6,25,46),(0x10b9ef22afb61192afc40,25,47),(0xcc42b1b984dd4cea394a4,25,48),(0xec27318ae4d85827615be,25,51),(0xcc2760c326fca5e2bf252,25,62),(0xbf3eef9e82b1ae7a7be50,26,34),(0xa00ce35b035f7d75affb4,29,35),(0xbb5fd9e22e796ca45996c,29,56),(0x74d7ed3af2a0bec1d2fe,29,58),(0x10e06c2f854a2941fafa66,29,61),(0xb627cd1cc40bf986abbe0,32,34),(0x8421bbbb8d0332354cd82,32,46),(0x892699299fba2fb63ebe,32,47),(0x4bcee3a57a81c3c3f629e,32,63),(0x189351c319638978dc2de8,33,34),(0xd3f44476cff7332248440,33,46),(0x2d7b4df96b3302bde0d910,33,47),(0x4a26d091049c427643432,33,51),(0x1dc02f1ed905c4d9ba7fc,34,38),(0x620ca9419a98aa9c33dc,34,40),(0xc5e30d9d2b48aa7d8e40,35,39),(0x875d87f97d71b447688048,35,51),(0x12540b39ca2b706b325f1a,35,56),(0x7c065e54c8f22f2192b08,36,48),(0x7faa7b9dfd2afa1a45c6,39,52),(0xa294077072b6f558f115,39,55),(0x257392c8ebef4795b89b4,39,60),(0x1c2690b83c0c65871180d,39,63),(0x2fb1647c6e15a64a91d3,42,48),(0x305563d1b46d3d5637fd,42,54),(0x25fc22ed22899dea954f0,43,48),(0x5458f959588bb040e8d62,43,54),(0x1e4306355dac4b3c59721f,43,60),(0x2dcfb11ef8a11b35f93c08,44,63),(0x23c18dc5c29313ecd4416a,46,46),(0xa6f611dd2c073b1e133e9,46,54),(0x28e39c2ad6848e4c0f8f94,46,61),(0x42f092d91eb9e55b227735,47,51),(0xc64e698d59599b55d69de,47,52),(0x261077aefba914a8620016,47,53),(0xd5f455afb61c032f6aa7,47,54),(0x163be65583d6c4c4387086,47,55),(0x164abc16179b8e8909a689,47,58),(0x5c4959a97f476426cb2754,47,60),(0x217423363d62791d57664,48,48),(0x1e25040e9507a48955ca5b,49,62),(0x133cbd6546e85a07f7f32,50,54),(0x4310658fbea8c003cf8af,51,57),(0x25df2f627629122d01a007,52,52),(0xa5df235cc7a538b2aef3,52,55),(0x14a9738377936df0ddc548,55,55),(0x8537928c6410fcc711d7c,56,56),(0x30feaf804bfbd3cceb3c77,57,57),(0xd9b909998e351002c5ecf,61,62),(0x16e29302ccd0d1943ac45,63,63)]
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
theorem conclusion : AffineWireTree.Solves t13623 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13623

namespace W113Vega13.C00.N13624
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13624
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13624.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x11d2ebb2805d52ac1c8,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x1c929c5654793406308,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x60ad8786fef68a4c7c,0x1100100121100,[.raw 2 0x17df75f 23 0x13902053f05370f360f3405330a300f2d0218080d1e13]⟩,⟨2,0x33b611e6f724b09d6fc,0x1001010120001,[.raw 2 0x1f777fd 23 0x13f02013b0139013601330130012e012d012c02030213]⟩,⟨2,0x3482e3864af01c5268,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13e020304013202]⟩,⟨2,0x34b064a1006dad8c904,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13402012d020c020306]⟩,⟨2,0xa6ad6b30cb1979b378,0x1101210000,[.raw 2 0x3f5ddff 14 0x134020139013201300223020c0a]⟩,⟨2,0x220e3d9e9ddbb81328,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13e020304012d02]⟩,⟨2,0x18e4e9b3c2a3e5a5abc,0x1201110000,[.raw 2 0x3f7d5ff 12 0x13402013901320130020c08]⟩,⟨2,0xa4de2533ef69979224,0x1110010201111,[.raw 2 0x15f7f55 14 0x139013201300223020c0a013402]⟩,⟨2,0xcdba8e7b7dc93577d8,0x1001010200111,[.raw 2 0x1f77fd5 26 0x131023c3d23371936232e01290128462314200e1d0a10019115]⟩,⟨2,0x107b3f7419d85628b88,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0x1dd00130078093c63c,0x1011010200111,[.raw 2 0x1d77fd5 17 0x1e3e1e2d052b01290a2216163c0d013d02]⟩,⟨2,0x1771d5df5c7159dcff4,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13d013c0130020c08013202]⟩,⟨2,0x3f46c2a2d6bbb4c75c,0x1110210001111,[.raw 2 0x15f7f55 12 0x13901320130020c08013402]⟩,⟨2,0x16390098d51fbf53928,0x110101021011,[.raw 2 0x35ddf75 12 0x13901360132022408013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13624.length) := [(0x4148a37cb4a9cc7f254,16,48),(0x558b533206c3dc56b50,16,54),(0x8ccc42d1e41a339ac14,16,57),(0xe801e5eec0450164da,19,46),(0xa087f4325cce1ba1a3c,19,48),(0x754437989df1f208f0,19,51),(0x1b697703565eae34820,19,57),(0x2711bc4a504c9a894c4,21,46),(0x1de6172a0d6e8c37418,21,51),(0x126b5279fede8635888,22,46),(0x2554b8d83632f826c70,22,48),(0x1a11ec79d261c4bbe06,25,46),(0xc73a5a5fbaf898f48,29,29),(0xcec7d1a46523a792940,29,34),(0x5fd3155d675cd3b3014,29,61),(0x4b7b97a496408e2a57c,32,34),(0xf5d05e9c30bf22f162,32,46),(0x4d0c5bb8d2267a4aac,32,51),(0x568fe5690e2ad2eb768,33,46),(0x16cfd9c9ff24b947e2fa,34,48),(0x18015caa50e90aee85e,34,51),(0xda167d1afd24841b10,34,55),(0x8fd7c38f934bca43846,34,61),(0x109a486c605bbe7628,35,39),(0x656c4292ee848b28d48,35,46),(0x1e2e7c321183af00601a,35,47),(0x391829b95e34bb623040,35,51),(0x27e56dd9fc035f07acac,35,59),(0x85619dffbebd0bd4b00,35,62),(0xbcc2ed47a88cb4d6148,36,36),(0x188d44aba95a7c4d4c14,36,46),(0x6bd989c92d77023a608,36,48),(0x15caa92d06fe4683f14c,36,51),(0x11eb11e2681b2934cfe0,36,62),(0x27823c286b6813d328,39,52),(0x207837d138a8669e1e,39,57),(0x8c7beae698068a63f8,39,60),(0x35e52fa03afc707ec6,39,62),(0x3ec05e997096a940e0,41,51),(0x2f5f04302c1afc11782,43,48),(0xac9a09a79fa4033cf8e,43,54),(0x38b6d314bd92971ace8,43,55),(0xbda1d2c871e3e6c5b20,43,60),(0x612f94e0d409de68714,43,63),(0xb96ea2336b1e4339f01,45,47),(0xb1e94f40ee5c53e924,45,56),(0x6889c3ba92af1a2725,46,46),(0xbc68fc86a3a1224d2eb,46,47),(0x8345fbbd9b795056661,46,54),(0x1f6cab8560e8df992a6,46,62),(0x3eaeaee293700c351a4,47,48),(0x86229bb7f397ae059a7,47,51),(0x14102f2939e3835ba41f,47,54),(0xc5dd6ec2d9ad5f7d9ea,47,57),(0x2259b3a2659fe6750c5c,47,60),(0xea3734529cff2309acf,47,61),(0x1983ac257d8fdbc786f,47,63),(0x2ca20962556e137b398,48,48),(0x104f98ad9f5376798114,48,63),(0x121a673544f3c872f88e,49,62),(0x294293374ec80cb07ee,51,53),(0xd97ba84ec8e28832c3c,52,52),(0x23b89545ee87c31d2cc,54,54),(0xdc246cb716221684260,54,59),(0xfc2f88469c6bd8b5ae6,55,55),(0xcc96d502edb74b3b4e4,55,61),(0x15f60b44f5aeda63aee,55,63),(0x7be585e538eefb2bc06,56,56),(0xa30b4e6b6127615f620,56,61),(0x73859c510e837eb3a14,56,63),(0x32f0cba31b245e1e548,57,59),(0xb4c49ba1e748e3de290,57,62),(0x21806ff2e3f54598364,59,59),(0x1afdc27ffcb7fc13c2d2,61,62),(0x103ef050f5ba933d616,61,63),(0x746112d6e0da99565c2,63,63)]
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
theorem conclusion : AffineWireTree.Solves t13624 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13624

namespace W113Vega13.C00.N13625
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13625
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13625.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x573cf,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,50341,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13402013e0131012e020208]⟩,⟨2,0x1ced1,0x1101210000,[.raw 2 0x3f5ddff 21 0x134021e3e37390531052e1e2d01290a2216163c11]⟩,⟨2,55490,0x110101211000,[.raw 2 0x35ddd7f 33 0x193e01aa3d78373236193301912e042901be233c201c1d1e1c141003d119013102]⟩,⟨2,0x224b9,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩,⟨2,18307,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,22118,0x1001020111001,[.raw 2 0x1f7f57d 12 0x13a02013e013c013b022408]⟩,⟨2,0x1c4de,0x1001010200111,[.raw 2 0x1f77fd5 33 0x13102193e01aa3d78373236193301912e042901be233c201c1d1e1c141003d119]⟩,⟨2,62469,0x1110010201111,[.raw 2 0x15f7f55 21 0x1e3e37390531052e1e2d01290a2216163c11013402]⟩,⟨2,10224,0x1110210001111,[.raw 2 0x15f7f55 27 0xf3e1e390a3805332830142f052e1e24041d0610140e3717013402]⟩,⟨2,48836,0x110101021011,[.raw 2 0x35ddf75 32 0x373e193d0f360f330a30282f192e01290a242a21101d04190a1001a01b013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13625.length) := [(1625,0,0),(3082,0,1),(3096,0,2),(3074,0,3),(3345,0,4),(2924,0,5),(3038,0,6),(3086,0,7),(3365,0,8),(3426,0,9),(3010,0,10),(3215,0,11),(2870,0,12),(0x34da8d,0,51),(2104,1,1),(3766,1,2),(3156,1,3),(2829,1,4),(3530,1,5),(4156,1,6),(1878,1,7),(3119,1,8),(2738,1,9),(3176,1,10),(2045,1,11),(3830,1,12),(1779,2,2),(3122,2,3),(3049,2,4),(3290,2,5),(3772,2,6),(2270,2,7),(3305,2,8),(3034,2,9),(3086,2,10),(2481,2,11),(3436,2,12),(1643,3,3),(2935,3,4),(3370,3,5),(3162,3,6),(3368,3,7),(2817,3,8),(2834,3,9),(3328,3,10),(3137,3,11),(3434,3,12),(1818,4,4),(2559,4,5),(2811,4,6),(3131,4,7),(3822,4,8),(3845,4,9),(2861,4,10),(3450,4,11),(2369,4,12),(1936,5,5),(3580,5,6),(3130,5,7),(2417,5,8),(2348,5,9),(3512,5,10),(2727,5,11),(4076,5,12),(2076,6,6),(1920,6,7),(3121,6,8),(2702,6,9),(3178,6,10),(2079,6,11),(3874,6,12),(2596,7,7),(2433,7,8),(3016,7,9),(3432,7,10),(4543,7,11),(2894,7,12),(2115,8,8),(4095,8,9),(2617,8,10),(3120,8,11),(2235,8,12),(2079,9,9),(2668,9,10),(3541,9,11),(2082,9,12),(1694,10,10),(3159,10,11),(3616,10,12),(2183,11,11),(2447,11,12),(2199,12,12),(0x3c3cb6,12,57),(69601,13,51),(0x12ea31,14,48),(0x3c335,14,52),(0x1efae,16,48),(85490,16,54),(0x107fe7,16,57),(0x19258,25,46),(70061,29,29),(62422,29,34),(0x2930f,29,51),(61511,29,52),(0x4a372,29,59),(0x15a68f,29,62),(0x2d6f9,32,46),(45965,33,46),(0x482c04,34,48),(0x49bf7,34,51),(0x460974,34,57),(0x127882,34,60),(0x76f78,34,61),(0x174a6e,35,46),(72816,35,55),(9465,36,47),(0x4b105f,36,48),(0x5e194d,36,52),(0x31b7a0,36,54),(0x7b9bf,36,55),(0x31aff9,36,57),(0x7e659,36,60),(32682,39,54),(16378,39,60),(9719,40,48),(1181,42,48),(0x137e9e,43,48),(0xc1bf2,43,51),(0x11bcbc,43,57),(34808,44,46),(0x293e6,45,46),(0x8a55d,46,46),(0x2e2a7,46,53),(0xe7558,46,60),(0x10266c,46,62),(67365,47,51),(0x88204,47,53),(0x1a19c0,47,54),(0x283c3,47,57),(0x1ce674,47,60),(0x83cc0,47,61),(0x78e65,47,62),(0x391f7,48,50),(0x692b0,48,51),(0xaf198,48,55),(0x11186d,48,56),(0x2f7422,48,62),(0x2e8c7,49,51),(0x3a399,49,57),(0x4b44d,51,51),(0x613ee,51,54),(81637,51,58),(0x1410ac,51,60),(0x17b031,52,55),(0x18c33a,52,56),(0xd4078,52,59),(0xc4b08,52,60),(0x8758c,54,55),(0x8ae0e,54,56),(0x4917b,54,59),(0x2d11c,55,55),(0x65a55,55,59),(0x1856c5,56,62),(0x1d123,57,62),(0x141c14,59,60),(2667,59,61),(0x16a1ce,59,62),(0x274dda,60,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(557,![6,-38,-21,-4,19,-23,-38,39,12,25,-7,40,-35]),(0x1cfbb,![4,-1,-2,-1,1,1,-1,-1,1,-1,0,-1,2]),(1476,![8,11,13,-12,20,-22,10,-40,39,30,-19,-14,-25])]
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
theorem conclusion : AffineWireTree.Solves t13625 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13625

namespace W113Vega13.C00.N13626
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13626
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13626.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2bdf6,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x1c291,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x27500,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩,⟨2,71499,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,33754,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,39588,0x1110010201111,[.raw 2 0x15f7f55 30 0x3c3c3c3a73390531052e782d01293c230a222e1618100c0d01b419013402]⟩,⟨2,0x18e50,0x1001010211001,[.raw 2 0x1f77d7d 10 0x13a02013b0224022306]⟩,⟨2,32054,0x1001210110100,[.raw 2 0x1f775df 19 0x535053405330a240a220618040e0f0f013c02]⟩,⟨2,39700,0x1110012001111,[.raw 2 0x15f7f55 12 0x131012e012d020308013402]⟩,⟨2,0x18ba8,0x110101211000,[.raw 2 0x35ddd7f 25 0x233c05380537053505341e33052e01280a2316204115013102]⟩,⟨2,59113,0x110201001011,[.raw 2 0x35fdf75 19 0x13c020535053405330a240a220618040e0f0f]⟩,⟨2,64964,0x110101020101,[.raw 2 0x35ddfdd 8 0x135020133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13626.length) := [(3993,0,0),(9118,0,1),(9486,0,2),(8109,0,3),(8159,0,4),(9300,0,5),(9470,0,6),(8062,0,7),(8414,0,8),(8057,0,9),(9408,0,10),(7973,0,11),(9308,0,12),(4236,1,1),(8236,1,2),(8897,1,3),(8903,1,4),(8382,1,5),(8434,1,6),(8996,1,7),(8764,1,8),(8949,1,9),(8452,1,10),(8977,1,11),(8404,1,12),(4238,2,2),(9017,2,3),(9161,2,4),(8764,2,5),(8112,2,6),(8696,2,7),(8928,2,8),(8559,2,9),(8166,2,10),(8647,2,11),(8812,2,12),(4460,3,3),(8630,3,4),(8613,3,5),(8405,3,6),(8657,3,7),(8903,3,8),(8978,3,9),(8447,3,10),(9074,3,11),(8501,3,12),(0x49d888,3,34),(69901,3,51),(0x144650,3,55),(0xfa565,3,59),(4258,4,4),(8865,4,5),(8745,4,6),(8481,4,7),(8717,4,8),(8592,4,9),(8761,4,10),(8640,4,11),(8787,4,12),(4545,5,5),(8592,5,6),(8396,5,7),(8692,5,8),(8161,5,9),(8618,5,10),(8167,5,11),(9180,5,12),(4501,6,6),(8864,6,7),(8378,6,8),(8531,6,9),(8956,6,10),(8319,6,11),(8786,6,12),(4426,7,7),(8626,7,8),(9045,7,9),(8866,7,10),(9047,7,11),(8306,7,12),(4445,8,8),(8813,8,9),(8414,8,10),(8929,8,11),(8618,8,12),(4686,9,9),(8521,9,10),(9468,9,11),(7995,9,12),(4453,10,10),(8335,10,11),(8796,10,12),(4800,11,11),(7973,11,12),(0x138f22,11,48),(4647,12,12),(0xa2961,12,57),(0x9b211,14,48),(23244,21,52),(0x277dc,22,52),(0x202cb,24,55),(45904,24,60),(34574,25,51),(51811,25,55),(0x1e336,26,51),(24157,26,52),(0x5eaf6,29,45),(0x83a62,29,52),(0x811dd,29,56),(18351,33,52),(0x235f03,34,44),(0x248d42,34,45),(0x10dadf,34,46),(0x2ff0b7,34,48),(0x3af1a,34,51),(0xee6a8,34,54),(0x8099e,34,58),(0xc3e34,35,46),(78860,35,47),(0xb5b1b,35,51),(0x8a121,36,46),(0x12af78,36,47),(0xadaa7,36,48),(0x29459f,36,51),(0x1ed9ab,36,54),(0x1cfb79,36,55),(0xfacfb,36,59),(0x18466d,43,54),(0x7cfb3,44,46),(0x2b220,44,47),(0xd9a8d,44,59),(0xe205e,44,60),(0x1550d3,45,46),(0x1d406,45,59),(0x509cb,45,60),(0x6b847,46,46),(0x1a41f,46,53),(0x5d7bf,46,54),(0x60168,46,55),(0x7015f,46,56),(40541,46,57),(0x95b24,46,60),(0xc010d,47,51),(0x2d55f,47,54),(0xbc3e7,47,57),(0xc5815,48,50),(74105,48,52),(0x233f9,48,56),(41939,48,59),(0x13d384,48,60),(0x30bae,51,51),(0x6f4fc,51,57),(0x2697c,51,58),(0x111135,51,60),(0x6a51d,52,52),(0x1daba,52,53),(0x23af1,52,54),(0x3889e,52,55),(0x1477c8,53,60),(0x9fd9f,54,56),(41157,54,59),(0x1bee5e,54,60),(0x76bcd,55,55),(0x24c39,56,60),(0x1881f9,57,57),(0x2468a6,57,60),(0x3896f,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1072,![29,-11,4,-17,1,24,15,-17,-10,-34,14,-40,32]),(1768,![40,-20,-26,9,17,-8,-15,12,3,2,-14,2,-4]),(5,![6,5,-37,-26,-14,-24,40,23,-28,12,34,-4,-16])]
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
theorem conclusion : AffineWireTree.Solves t13626 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13626

namespace W113Vega13.C00.N13629
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13629
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13629.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,68780,0x1001102111000,[.raw 2 0x1f5f57f 10 0x134020c020306012d02]⟩,⟨2,0x3557c,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13402012d020c020306]⟩,⟨2,22789,0x2101110000,[.raw 2 0x3fdd5ff 10 0x13402013b020b020306]⟩,⟨2,0x226d5,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13a021930052d192c012a0a240a1f021b0a0d3c11]⟩,⟨2,0x26028,0x1001010121000,[.raw 2 0x1f7777f 29 0x13a020a3b28352333052d0a2c012a0a242021041d0215021302105f19]⟩,⟨2,67080,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13b020134020b020306]⟩,⟨2,40308,0x11021000011,[.raw 2 0x3d7dff5 10 0x1390201380224020206]⟩,⟨2,3162,0x11012000011,[.raw 2 0x3d77ff5 10 0x13902012c020c020306]⟩,⟨2,23258,0x1110010201111,[.raw 2 0x15f7f55 12 0x12d0222020c020308013402]⟩,⟨2,0x21fe1,0x1010010201111,[.raw 2 0x1df7f55 12 0x1300223020c060134020b04]⟩,⟨2,80035,0x110101211000,[.raw 2 0x35ddd7f 25 0x53805360f340532142e0a2414231e220420061f1e15013102]⟩,⟨2,40161,0x110101021011,[.raw 2 0x35ddf75 14 0x1360224020b06013b013a012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13629.length) := [(13188,0,0),(25610,0,1),(24965,0,2),(25716,0,3),(25704,0,4),(24936,0,5),(24999,0,6),(25446,0,7),(25317,0,8),(25330,0,9),(24612,0,10),(25795,0,11),(25588,0,12),(0xb663c,0,59),(12297,1,1),(24267,1,2),(24840,1,3),(24526,1,4),(25332,1,5),(25249,1,6),(25964,1,7),(25841,1,8),(25574,1,9),(25444,1,10),(25531,1,11),(25116,1,12),(0x1383a6,1,44),(0x13f663,1,46),(0x2dc5a5,1,59),(12140,2,2),(24483,2,3),(24069,2,4),(25546,2,5),(25494,2,6),(26027,2,7),(25967,2,8),(25641,2,9),(25861,2,10),(25288,2,11),(24949,2,12),(12498,3,3),(24730,3,4),(25200,3,5),(25312,3,6),(25836,3,7),(25729,3,8),(25539,3,9),(25314,3,10),(25631,3,11),(25208,3,12),(0x698d9,3,34),(0x166969,3,36),(0xd6db8,3,44),(0x1a7971,3,46),(0x570c5,3,51),(0x318eaa,3,59),(12146,4,4),(25262,4,5),(25303,4,6),(26156,4,7),(25959,4,8),(25636,4,9),(25464,4,10),(25685,4,11),(25174,4,12),(12650,5,5),(25479,5,6),(25293,5,7),(25282,5,8),(25260,5,9),(25352,5,10),(25125,5,11),(25279,5,12),(12650,6,6),(25125,6,7),(25242,6,8),(25283,6,9),(25593,6,10),(25180,6,11),(25225,6,12),(12334,7,7),(24808,7,8),(25070,7,9),(25164,7,10),(25207,7,11),(25412,7,12),(12477,8,8),(25131,8,9),(25137,8,10),(25254,8,11),(25450,8,12),(12603,9,9),(25196,9,10),(25263,9,11),(25364,9,12),(12631,10,10),(24959,10,11),(25340,10,12),(12794,11,11),(25465,11,12),(0xca960,11,59),(12626,12,12),(81669,14,46),(41346,15,58),(0x30712,16,34),(48239,16,45),(0x1e61a,16,58),(19277,17,46),(0x2ac62,17,51),(0x688c1,17,58),(0x29dea,18,51),(42861,19,46),(0x2a32e,24,35),(75298,25,51),(0x41cb8,26,46),(71262,26,51),(0x148783,29,35),(0x64e8e,29,36),(51671,29,46),(81649,29,57),(0x69685,31,46),(0x5f6b6,32,34),(0x6e724,33,34),(1314,33,39),(0x36e76,33,46),(7353,33,49),(0xc6c03,34,34),(37909,34,39),(47261,34,48),(0xac913,34,54),(0x20be44,35,47),(0x2af9b8,35,48),(0x1057ba,35,58),(0x23598,35,59),(89981,36,39),(0x3ee267,36,47),(0x264093,36,48),(0x2348e,36,54),(31983,39,44),(42241,39,45),(14620,40,58),(22169,42,58),(52619,44,51),(0x5c828,44,52),(0x457c0,45,47),(0x7c961,45,59),(0x5f956,46,46),(0x4aa40,46,54),(0x2b525,46,59),(0x87a72,47,51),(37494,47,52),(0x2aa5a,47,57),(0x1bb50,47,58),(0x33f2a,48,49),(0xdd410,48,59),(0x10919d,49,51),(80955,50,59),(6980,51,54),(58101,52,52),(0x5dce6,54,59),(0x8a94e,55,58),(0x43916,56,58),(0x47066,57,57),(0x8dae4,58,58),(0x93997,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(599,![4,-31,-40,-23,-36,2,2,27,22,11,10,7,-8]),(42598,![4,1,-2,1,1,-1,-1,0,0,0,-2,2,1]),(836,![40,7,-17,12,11,-12,-11,4,3,1,-19,21,7]),(0x1bddd,![1,-3,2,-4,1,1,1,-4,1,3,-2,1,3]),(124,![17,-9,-8,9,3,27,-31,-27,-9,2,40,2,-13])]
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
theorem conclusion : AffineWireTree.Solves t13629 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13629

namespace W113Vega13.C00.N13631
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13631
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13631.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x3acf9c7bf82117548e,0x1000120111100,[.raw 2 0x1fdf55f 21 0x53c053a052e052d052c1e24041a06181911013202]⟩,⟨2,0x66df2a973f7051fda,0x1100120111100,[.raw 2 0x17df55f 23 0x53c0f380531052c1e2404210418020e0a0b1413013902]⟩,⟨2,0x14cf48af5d43e58dc,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1340131012e020308012d02]⟩,⟨2,0x13387f874f790aa8ba,0x1102111000,[.raw 2 0x3f5f57f 12 0x1340203040131012e012d06]⟩,⟨2,0x7467e94e4d43d1a99a,0x1001020111000,[.raw 2 0x1f7f57f 19 0x13a0219351933052d012a0a24141f021b3c0f]⟩,⟨2,0x28702fecb30e2fbf20,0x1001010121000,[.raw 2 0x1f7777f 25 0x13a02053c1e351e330531052c012a0a241a21041d020e4615]⟩,⟨2,0x2324e87e2fab09549e,0x1102110000,[.raw 2 0x3f5f5ff 12 0x134020131012e012d020308]⟩,⟨2,0x5fdce9dc171b85d82,0x1101210000,[.raw 2 0x3f5ddff 14 0x1340201310130012e0223020b0a]⟩,⟨2,0x2d44e794e2720e34bc,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1340131012e06012d020304]⟩,⟨2,0xda0e8386e740b3e0c,0x1001010200111,[.raw 2 0x1f77fd5 21 0x13102233c3c3b19360129012814200e1d0a106e11]⟩,⟨2,0x4657341d7827b94ec,0x110121000111,[.raw 2 0x35ddfd5 19 0x19351933052d012a0a24141f021b3c0f013a02]⟩,⟨2,0x18d7d06f43a538d52c,0x1010010201111,[.raw 2 0x1df7f55 14 0x1310130012e0223080134020b04]⟩,⟨2,0x4d2cca9fa0d0b0eac,0x11021000011,[.raw 2 0x3d7dff5 23 0x13902053c0f380531052c1e2404210418020e0a0b1413]⟩,⟨2,0x4ce65229b66bea95a,0x11012000011,[.raw 2 0x3d77ff5 23 0x13902053c0a3b1431142e0a2c0221021f021a04111913]⟩,⟨2,0x46324a6be5cf3bb64,0x1101210001,[.raw 2 0x3f5ddfd 21 0x13b0139013501340131012f020d013c020b020106]⟩,⟨2,0x2c701707fc7d6fbe6,0x1011010200111,[.raw 2 0x1d77fd5 19 0x53c193519330531012a021d1416370f013b02]⟩,⟨2,0x2504fb0b2101ebb602,0x1011012000111,[.raw 2 0x1d77fd5 19 0x53c053405310a2b04210218040e0f0f013b02]⟩,⟨2,0x158e7a9b0060808ac8,0x110012001111,[.raw 2 0x35f7f55 12 0x12d02030401340131012e06]⟩,⟨2,0x7cc2a6be27d274ef2,0x110101021101,[.raw 2 0x35ddf5d 8 0x135020304013302]⟩,⟨2,0x26598305e8caa24f56,0x110101211000,[.raw 2 0x35ddd7f 21 0x233c3c3b19360129012814200e1d0a106e11013102]⟩,⟨2,0x4139b206da5e217152,0x121101010011,[.raw 2 0x375ddf5 22 0x12a01290128012701261421461d141a01af11013c02]⟩,⟨2,0x21c31a524eef9dd676,0x1020010101100,[.raw 2 0x1ff775f 22 0x13c02012a01290128012701261421461d141a01af11]⟩,⟨2,0x2d30ae564c32c42a6,0x1010010201100,[.raw 2 0x1df7f5f 28 0x13c0201b43b019b31192c0129141e521d141c141b281a281302b115]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13631.length) := [(0x9e678e7925573acc,1,26),(0x807fa3d9799100bb0c,3,13),(0xf23a9a1d6b114dbf0a,13,58),(0x400bf2bbf8588bc094,14,14),(0x121b351e32c29baea4,14,54),(0x1ec98b4a4c48be5d50,14,57),(0xad7f3ba43f8f2d33e6,15,47),(0x3beb5a1391e6e21a8,16,33),(0x38967ff7a1e13f84ea,16,48),(0x207b5ea8c97369ba6,16,51),(0x7d1cd5b8a69346d4f0,16,60),(0x30b63a71b5ee5f2548,17,33),(0x5d852f3428f6ccad66,17,44),(0x2af6bb7c4d27c0ab2a,17,46),(0x11f37e13e5b59a5b5d2,17,51),(0x26695ca46e4d9b531a,18,46),(0x1a0a15381a14500ce0,18,60),(0x876d347d24c86ff84,19,46),(0x1426ffc93853034492,19,47),(0x38ead10db9b54f329e,20,51),(0x9006d089d9f3180b3c,20,60),(0x690b0f5aef90155b68,23,60),(0x282a578d2abafe0a80,24,44),(0x164b99957bbc443680,24,60),(0x25a794108642537f2,25,46),(0xe4ee0818da1514c0f6,25,47),(0x1eae92d1132427a18,26,26),(0x4e6ab612fc94ca2f66,26,47),(0x6f225c82860e04ff56,26,51),(0xfaf97322207d5a5f0,26,56),(0x7c0f4a47db74b0,29,32),(0x5b2e72be181a288524,29,34),(0xc766db506c75e1c83c,29,35),(0x4986b43c445179e52c,29,44),(0x598ad8646abdd1324e,29,52),(0x3e3dd4c2b38896d120,29,54),(0x8db5457365d19b728c,29,59),(0x503f94b4b099595e0c,31,48),(0x2c839e2511370a752e,32,47),(0x3e3c184bbd0087cc60,32,60),(0x2a88a63bb0b04451e4,33,33),(0x787455d907d6c5c3e0,33,46),(0x1c253f80cb048ddecc,33,47),(0x83a7a79bcb716de038,33,56),(0x43f3634a9569fc3206,34,47),(0x17a73aeec21b92ffc,35,47),(0x13735e3d4f9d543cba,36,39),(0x148c47e8778728f049,39,44),(0x14e8620e5ceec1130e,39,45),(0x2ddb74138b7bbc3b7,39,49),(0x42c973c2a619a8181,40,59),(0x5dd4b0e7c6e7efa190,44,46),(0x1203852784dfbfa4dc2,44,47),(0x17c8fced97e34f1028,45,48),(0x47563dc5ca2cefdbf1,46,46),(0x5c870748643567dd48,47,51),(0x47275f1ce2a17dfd93,47,59),(0x8bcde256dabb9300c,47,60),(0x58f97550be9e3458b2,48,48),(0x7ed5ff78c4600755fc,48,60),(0x27539d89a77bab1cb9,49,49),(0xce7632ecd65f519948,49,51),(0xfbf5bc8be147409fcb,50,57),(0xddce38d96cb771689d,52,52),(0x21eb3638191b5212b4a,55,59),(0x2e3d314dad58237a0e,55,60),(0x3096ff91b012c01429,56,56),(0x13b7e618b06d824a77b,56,59),(0x9745cd1a7bb76761da,59,60)]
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
theorem conclusion : AffineWireTree.Solves t13631 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13631

namespace W113Vega13.C00.N13632
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13632
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13632.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1c398,0x1001010121000,[.raw 2 0x1f7777f 25 0x13a020f350a330531052c0a240a21041d02150210020e2315]⟩,⟨2,0x25076,0x1001020111000,[.raw 2 0x1f7f57f 19 0x13a0219351933052d012a0a24141f021b3c0f]⟩,⟨2,0x1958a,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1340131012e020308012d02]⟩,⟨2,31290,0x1102110000,[.raw 2 0x3f5f5ff 12 0x134020131012e012d020308]⟩,⟨2,49873,0x100102111000,[.raw 2 0x37df57f 8 0x13b02012b020204]⟩,⟨2,18828,0x1102111000,[.raw 2 0x3f5f57f 12 0x1340203040131012e012d06]⟩,⟨2,35704,0x1110010201111,[.raw 2 0x15f7f55 14 0x1310130012e0223020b0a013402]⟩,⟨2,0x20e44,0x110101211000,[.raw 2 0x35ddd7f 26 0x3c3b23371936232e01290128462314200e1d0a10019115013102]⟩,⟨2,2137,0x11021000011,[.raw 2 0x3d7dff5 10 0x1390201380224020206]⟩,⟨2,26560,0x11012000011,[.raw 2 0x3d77ff5 12 0x13902013b0131012e020208]⟩,⟨2,67684,0x1010010201111,[.raw 2 0x1df7f55 14 0x1310130012e0223080134020b04]⟩,⟨2,42499,0x1011010200111,[.raw 2 0x1d77fd5 23 0xa3505330531052b1422041602150214020e1913013b02]⟩,⟨2,45157,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013b02]⟩,⟨2,14023,0x110101020111,[.raw 2 0x35ddfd5 25 0xf350a330531052c0a240a21041d02150210020e2315013a02]⟩,⟨2,51630,0x1100120111100,[.raw 2 0x17df55f 10 0x1380224020206013902]⟩,⟨2,4120,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a0224020206013202]⟩,⟨2,93503,0x101201010011,[.raw 2 0x377ddf5 10 0x13c0201370131012e06]⟩,⟨2,11172,0x1010210101100,[.raw 2 0x1df775f 10 0x1370131012e06013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13632.length) := [(2977,0,0),(4644,0,1),(5052,0,2),(4516,0,3),(5317,0,4),(4667,0,5),(6046,0,6),(5671,0,7),(5476,0,8),(6004,0,9),(4493,0,10),(5970,0,11),(5552,0,12),(66647,0,34),(0x28d59,0,47),(3445,1,1),(6100,1,2),(6188,1,3),(6145,1,4),(5512,1,5),(4679,1,6),(4435,1,7),(4974,1,8),(5072,1,9),(5361,1,10),(5226,1,11),(5446,1,12),(2972,2,2),(5516,2,3),(5927,2,4),(5260,2,5),(5299,2,6),(4523,2,7),(5228,2,8),(5514,2,9),(5017,2,10),(4914,2,11),(5748,2,12),(0x27b6da,2,34),(0xee12e,2,46),(3070,3,3),(5229,3,4),(5883,3,5),(4360,3,6),(5473,3,7),(4918,3,8),(4352,3,9),(6285,3,10),(5560,3,11),(4732,3,12),(0x34c561,3,34),(0x38ff0e,3,36),(0x4d6bf2,3,46),(0x6d4fa,3,51),(3022,4,4),(4819,4,5),(5524,4,6),(4700,4,7),(5233,4,8),(5785,4,9),(4724,4,10),(5389,4,11),(5999,4,12),(3008,5,5),(4640,5,6),(5614,5,7),(5088,5,8),(4367,5,9),(6453,5,10),(5132,5,11),(4679,5,12),(3229,6,6),(4989,6,7),(5667,6,8),(6424,6,9),(4296,6,10),(5049,6,11),(6064,6,12),(3042,7,7),(5485,7,8),(4933,7,9),(5694,7,10),(5537,7,11),(4749,7,12),(2689,8,8),(5590,8,9),(5117,8,10),(5466,8,11),(5438,8,12),(3317,9,9),(3951,9,10),(5406,9,11),(6254,9,12),(3381,10,10),(5217,10,11),(4177,10,12),(2717,11,11),(5454,11,12),(0x52148,11,54),(2958,12,12),(0x2d253e,12,58),(0x4a9d5,14,51),(0x28d5a,17,44),(0x3de97,17,51),(56400,24,59),(0x4e4ca,29,35),(0x1f8ce,29,45),(0x1ef44,29,57),(87290,29,59),(46365,33,34),(0x19590,33,46),(0x29500,33,47),(0x753f7,33,49),(0xdffbb,34,46),(0x6a6fa,34,47),(0x75251,34,48),(0x1c499,34,53),(0x1bb8ff,34,59),(0x597ba,35,46),(0x140603,35,47),(0x1192c1,35,48),(0x2bb94,35,54),(85528,35,58),(0x829f5,35,60),(86440,36,39),(0x183a6a,36,47),(0xaa2ea,36,48),(22510,39,44),(25423,39,45),(6932,39,53),(0x602af,43,58),(0x560aa,44,58),(0x447e5,45,47),(0x891f8,45,48),(71372,45,54),(0x19066,46,47),(0x42d7b,46,48),(0x149ee8,46,53),(0x4d675,46,54),(0x4dbcb,46,56),(0x12bae5,46,59),(0xad4a2,47,49),(0x10810e,47,51),(0x22f66,47,53),(0x8da84,47,60),(0x365f6,48,49),(0x7c33a,49,51),(0x12b067,49,58),(0x31b3e,52,52),(37697,52,58),(0x4a6e1,52,59),(0x282fb,53,59),(0x536da,54,56),(78019,54,60),(0x4862b,55,55),(0x111596,55,58),(0x4bf9c,57,57),(0xf87b2,58,58),(0x1089e6,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(665,![17,-40,-26,-13,-24,1,7,27,8,-1,5,6,-12]),(776,![27,18,-14,18,14,-19,-27,19,-3,1,-11,40,2]),(631,![21,-10,5,-28,14,-27,32,-11,8,37,-40,2,27]),(1604,![5,16,0,-8,-23,-19,-3,14,-6,-1,27,-11,40]),(616,![34,-8,-17,28,7,8,-18,-16,20,4,-2,-40,10])]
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
theorem conclusion : AffineWireTree.Solves t13632 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13632

namespace W113Vega13.C00.N13635
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13635
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13635.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x25b0f,0x110101000211,[.raw 2 0x35ddff5 6 0x13a02013b02]⟩,⟨2,67936,0x1100120111100,[.raw 2 0x17df55f 17 0x13c013b0238013501310424020d013902]⟩,⟨2,5447,0x1120100111100,[.raw 2 0x17df55f 17 0x13c013b01350131022e0422020d013902]⟩,⟨2,0x1c529,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1340131012e020308012d02]⟩,⟨2,73994,0x1102110000,[.raw 2 0x3f5f5ff 12 0x134020131012e012d020308]⟩,⟨2,0x338f5,0x1001010111200,[.raw 2 0x1f7757f 6 0x13b02013a02]⟩,⟨2,50178,0x1110010201111,[.raw 2 0x15f7f55 23 0x13c013802310130022e012d0223022202000213013402]⟩,⟨2,35325,0x1101210000,[.raw 2 0x3f5ddff 23 0x13402013c013802310130022e012d0223022202000213]⟩,⟨2,78445,0x110101211000,[.raw 2 0x35ddd7f 29 0xf3c0a3919380a3705360a34142e46243c230820061d061c4119013102]⟩,⟨2,37644,0x110101001120,[.raw 2 0x35ddf5f 8 0x13c020133020004]⟩,⟨2,99964,0x21011000011,[.raw 2 0x3f75ff5 17 0x13902013c013b01350131022e0422020d]⟩,⟨2,43832,0x11012000011,[.raw 2 0x3d77ff5 12 0x139020131012e012c020308]⟩,⟨2,18402,0x1110012001111,[.raw 2 0x15f7f55 12 0x131012e012d020308013402]⟩,⟨2,1808,0x1001010110021,[.raw 2 0x1f775fd 8 0x133020004013c02]⟩,⟨2,5445,0x1110210001111,[.raw 2 0x15f7f55 14 0x13a013801310130012e0a013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13635.length) := [(3315,0,0),(6666,0,1),(5040,0,2),(4934,0,3),(6024,0,4),(5488,0,5),(5500,0,6),(4977,0,7),(5459,0,8),(5486,0,9),(5730,0,10),(7027,0,11),(5229,0,12),(3001,1,1),(5324,1,2),(5912,1,3),(6202,1,4),(5297,1,5),(5331,1,6),(5393,1,7),(5587,1,8),(5830,1,9),(4908,1,10),(6373,1,11),(5795,1,12),(0xaea06,1,46),(3220,2,2),(6926,2,3),(5642,2,4),(5515,2,5),(5537,2,6),(5877,2,7),(5329,2,8),(5802,2,9),(5132,2,10),(4393,2,11),(6661,2,12),(3625,3,3),(5836,3,4),(5428,3,5),(5404,3,6),(5565,3,7),(5263,3,8),(5668,3,9),(4758,3,10),(4923,3,11),(6713,3,12),(0x7b8d7e,3,34),(0x1b60b3,3,46),(2808,4,4),(5542,4,5),(5494,4,6),(5359,4,7),(5427,4,8),(5344,4,9),(5896,4,10),(6055,4,11),(5559,4,12),(2870,5,5),(5662,5,6),(5755,5,7),(5871,5,8),(5652,5,9),(5627,5,10),(5600,5,11),(5379,5,12),(2830,6,6),(5799,6,7),(5809,6,8),(5620,6,9),(5665,6,10),(5628,6,11),(5357,6,12),(2884,7,7),(5578,7,8),(5585,7,9),(5887,7,10),(4992,7,11),(5770,7,12),(2598,8,8),(5545,8,9),(6527,8,10),(4824,8,11),(5892,8,12),(2662,9,9),(6048,9,10),(5675,9,11),(5443,9,12),(2324,10,10),(6601,10,11),(4763,10,12),(2886,11,11),(5950,11,12),(2799,12,12),(45986,12,51),(0x16e521,12,54),(59131,14,51),(0x22a56,16,46),(99401,17,46),(43367,17,51),(83123,18,46),(56030,18,48),(96815,23,34),(0x36186,23,46),(45688,24,46),(0x3ae8f,24,56),(0x60e90,26,46),(0xf3312,29,35),(84066,29,56),(0x5a84c,32,46),(0x125482,34,35),(0x7efc62,34,36),(0x4e793,34,44),(0x18fbc7,34,45),(0x823b0,34,49),(0xab920,34,55),(0x17ce8f,34,56),(0x55b6a4,34,59),(0xc8e3b,35,43),(0x31c905,35,47),(21631,35,49),(0x15b39a,35,51),(0x739f0,35,52),(0x248f2c,35,58),(0x2033fc,35,60),(0x1671ee,36,46),(0x14f53f,36,47),(0x5636f,36,55),(0xb6e3f,36,57),(0x27a372,36,58),(0x18ed65,36,60),(0x56d61,44,47),(0x870f9,44,60),(0x3056f,45,60),(0x4f8c1,46,46),(0x26913,46,47),(20637,47,48),(0x1016c0,47,51),(0x48737,47,53),(22451,47,54),(89372,47,55),(0x5288a,48,57),(0x21294,48,58),(0x74273,48,60),(0x49775,49,51),(0x25b75,51,51),(0x37a87,51,56),(0x1565e3,51,59),(0xb49b1,51,60),(0xb938c,52,52),(0x3068d,52,56),(0xe40c1,53,56),(0xe2468,53,60),(0x73746,54,56),(0x3798b,55,57),(0x3ebf8,55,60),(0xa5cf2,56,60),(0x4e568,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(17230,![1,4,2,2,4,-2,-2,-2,-1,0,-2,0,1]),(678,![33,9,-30,-16,4,-10,-10,7,6,3,4,40,-15]),(481,![24,-7,2,40,-15,-12,-12,19,0,-11,12,-9,-1]),(67,![13,18,-17,-12,-1,5,5,-14,-27,-5,40,-20,16]),(41190,![4,-1,1,-1,0,1,1,-4,4,-2,0,-3,-2]),(17,![31,-36,-36,2,35,-1,-1,6,-6,39,-36,-33,40]),(413,![37,40,7,36,21,-14,-14,-21,-22,-2,-15,18,24]),(1319,![28,14,-35,-40,6,5,5,-15,-7,-1,25,20,-13]),(48963,![3,-1,0,-2,1,0,0,-1,4,-1,-3,-2,1])]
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
theorem conclusion : AffineWireTree.Solves t13635 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13635

namespace W113Vega13.C00.N13637
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13637
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13637.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xb36f4ec245aead692c2,0x1102111000,[.raw 2 0x3f5f57f 12 0x1340203040131012e012d06]⟩,⟨2,0x1a33564a5c306a6342ea,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1340131012e020308012d02]⟩,⟨2,0xfe6f2e00dbcb9a4f23c,0x1102110000,[.raw 2 0x3f5f5ff 12 0x134020131012e012d020308]⟩,⟨2,0x26f90c43df8d40caf424,0x110101020001,[.raw 2 0x35ddffd 8 0x13d02013b020104]⟩,⟨2,0xc9a5737e69456e5e382,0x1101210000,[.raw 2 0x3f5ddff 14 0x134020131012e012d022202030a]⟩,⟨2,0xa436e3f2ce09cfdb9fa,0x110101020011,[.raw 2 0x35ddff5 8 0x13d020104013b02]⟩,⟨2,0x2decf19cb293aceea0,0x1001010111002,[.raw 2 0x1f7757f 8 0x13c020304013a02]⟩,⟨2,0x424359fb6fbae867eee,0x1001010111020,[.raw 2 0x1f7757f 8 0x133020304013a02]⟩,⟨2,0x2341361a5c0249e20e00,0x1001010111200,[.raw 2 0x1f7757f 6 0x13b02013a02]⟩,⟨2,0xcdaf3094f52d3bfb650,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1340131012e06012d020304]⟩,⟨2,0x5d628d4a0bcb1d2cdf8,0x1001010100112,[.raw 2 0x1f777d7 8 0x13102013d020304]⟩,⟨2,0x86b32c67ce7a69bc476,0x1001010110002,[.raw 2 0x1f775ff 8 0x13c02013a020304]⟩,⟨2,0x5891c35d97f282a4b52,0x11021000011,[.raw 2 0x3d7dff5 10 0x1390201380224020206]⟩,⟨2,0xc7f4535db7172dc374a,0x110101000211,[.raw 2 0x35ddff5 6 0x13a02013b02]⟩,⟨2,0x2facf5f5974404dd6c6,0x110101001112,[.raw 2 0x35ddf57 8 0x13a020304013c02]⟩,⟨2,0x16e000262f40aada33e,0x101101210000,[.raw 2 0x375ddff 16 0x13a013801340601310130012e022308]⟩,⟨2,0x8410e2ba406ad7b62e0,0x111021000011,[.raw 2 0x357dff5 8 0x13202013b022404]⟩,⟨2,0x107e3e6e3c5a671a169e,0x1010010201111,[.raw 2 0x1df7f55 16 0x1310130012e022308013a0138013406]⟩,⟨2,0xa30ea560336d05cd556,0x110101010002,[.raw 2 0x35dddff 8 0x13d020131020304]⟩,⟨2,0x204206e69a55b9d7de4,0x110101011002,[.raw 2 0x35ddd7f 8 0x13d020304013102]⟩,⟨2,0x147a908d7095eb1bda,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d0201340131012e020308]⟩,⟨2,0x87902ebd28a26d3a916,0x1110012000111,[.raw 2 0x15f7fd5 12 0x131012e012d060134020304]⟩,⟨2,0x7b0568f3a41fa81f084,0x1110012001111,[.raw 2 0x15f7f55 12 0x131012e012d020308013402]⟩,⟨2,0x111921ab90a527be252,0x1201110000,[.raw 2 0x3f7d5ff 14 0x13402013a013801310130012e0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13637.length) := [(0x23b10d3a66189b06d398,14,14),(0x33aadbd1e19d2813fd70,14,51),(0x54f5d0a647fd10e7e34,16,36),(0x1b397c721f759e6f2108,16,45),(0x1d34da6c7051f8864702,16,51),(0x47fd68f857f16c24458,16,55),(0x1562deeb7c603c89bf42,16,57),(0x1c3b2f9571aa63f2d8de,17,44),(0x5ff09d4bed41e1d166b4,17,51),(0x15ecf46aaf13c644413a,19,46),(0x33c5536fb8b4ac9c1a14,19,51),(0x43caa86a01f970927908,20,35),(0x4daedb5a2e571bb0273c,20,36),(0x1be9cd1e63c442347320,23,46),(0x1cffded378c08b0d1702,24,35),(0x8053510f9107e5083b0,24,56),(0x1379103c96c502dc5f2c,26,26),(0x63161bfe00fb270a68e,26,49),(0x289f1302a7ac31baba00,26,51),(0xb7b81d9f744a7c47334,26,56),(0x359442c5f88b2c69d3ae,27,35),(0xc412ddc9ea2491488ae,27,56),(0x1024cbd7677af6350bc76,29,35),(0x49c3996cc525836f8278,29,36),(0x4a829b151e549bcccbe,29,44),(0x3816a9bc4f1ea0a79528,29,45),(0x241823880de1a1e12e9a,31,46),(0x187a555f960e31c66886,32,56),(0x1fbd284a8b986b1c64,33,33),(0x4f956131650b7321b046,33,46),(0x9e8ef08aee094a87f06,33,58),(0x43a61fe0bed7319efa64,34,34),(0x51a13323f50afa46ad0,34,40),(0x71c247fad3b9df2118,34,41),(0xdb05c4815099cc721b44,34,55),(0x694d6c6ad7f3be8cfa42,34,60),(0x8cc60cf012d056060fca,34,61),(0x1d5e7b8196641634dfd,35,39),(0x33bfb345a149fbcf01c,35,42),(0x345d3293457a477ec186d,35,47),(0x4e7ab39a860492470ac,36,39),(0x17b11980ed70efc83183e,36,48),(0x5078fa697ba5adb0b52,39,44),(0x658e6e0367a39ce4b0d,39,46),(0xf812820f3065ebb45a,39,51),(0x2590bb4b59dc198f654,39,52),(0x5f1d039edd20e1886aa,39,55),(0x1f05830022c5ae1ad81,39,56),(0x23d437b823cbf1e8120,39,60),(0x6acc7971e962fee45da,39,61),(0xaf1c946c7a8ff193fda,43,46),(0x147b88f2aee218b3389b,44,47),(0x73794a8acb146fcae0c,46,46),(0x1884abdd91f42f79ece3c,46,47),(0x36ab58157bf5acc4d953,46,48),(0x90fd3dbb25528350542e,47,51),(0x6af7d22c21ae826bff95,47,60),(0x102a779cdd9aa389c81b,49,54),(0xaa5e17094761c821332a,52,52),(0x399626470a173e5458ac,52,56),(0x40014a274ed971c4b584,54,56),(0x2f43e1c00469ef366ab,55,55),(0x25aed3af9518184474a2,56,56),(0x6a0f61f574af3ce476b4,56,59),(0xb0d34de5e4a54eee4f4a,57,57),(0x1ba7b27809740773f1a5,57,60),(0x95d48d5ca795484b93c4,57,61),(0xa3a28f9e23b677cf74b4,61,61)]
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
theorem conclusion : AffineWireTree.Solves t13637 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13637

namespace W113Vega13.C00.N13638
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13638
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13638.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x302479640a8a6cec5a,0x1001102111000,[.raw 2 0x1f5f57f 15 0x13d0134012f012e0206020b012d02]⟩,⟨2,0x7f8f1c1ee1a09e3fc,0x1001010201110,[.raw 2 0x1f77f57 27 0x13d02283c1e3a05340f320f2e3c2428230a220a20041d061c3717]⟩,⟨2,0x1c484b6a233d1582a6,0x1102110000,[.raw 2 0x3f5f5ff 12 0x134020131012e012d020308]⟩,⟨2,0x1aa3fff9c1fdf0d09c,0x1101210000,[.raw 2 0x3f5ddff 14 0x134020131012e012d022202030a]⟩,⟨2,0x5bfa6bb057e0bb100c,0x1001010111200,[.raw 2 0x1f7757f 6 0x13b02013a02]⟩,⟨2,0xfc85646dba7603bfe,0x1001010111002,[.raw 2 0x1f7757f 8 0x13c020304013a02]⟩,⟨2,0x11ec162c77c775bba4,0x1001010110002,[.raw 2 0x1f775ff 8 0x13c02013a020304]⟩,⟨2,0x583fbeac1b00cdd4a,0x1001010200111,[.raw 2 0x1f77fd5 25 0x13102053805360f340532142e0a2414231e220420061f1e15]⟩,⟨2,0x72d34ab783bd33f42,0x110101000112,[.raw 2 0x35ddfd7 8 0x13a02013c020304]⟩,⟨2,0x380d745e39baa32d20,0x110101010201,[.raw 2 0x35dddfd 6 0x13502013d02]⟩,⟨2,0x6a3f1dd4fc7c9d702,0x1110010201111,[.raw 2 0x15f7f55 14 0x131012e012d022202030a013402]⟩,⟨2,0x1078a3d3a623483c4,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x2c4d5a3dd02ef5e34,0x21011000011,[.raw 2 0x3f75ff5 10 0x13902012e0222020206]⟩,⟨2,0xc2c012622ab51bc0,0x11012000011,[.raw 2 0x3d77ff5 12 0x139020131012e012c020308]⟩,⟨2,0xbfbb9ec5d297be16e,0x1010010201111,[.raw 2 0x1df7f55 16 0x1310130012e022308013a0138013406]⟩,⟨2,0x101b10b083d8ef127e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b022404013202]⟩,⟨2,0x188e526f1392a3abc4,0x1110012001111,[.raw 2 0x15f7f55 12 0x131012e012d020308013402]⟩,⟨2,0x1bab35627043deee52,0x11021000011,[.raw 2 0x3d7dff5 10 0x1390201380224020206]⟩,⟨2,0xeaf43421c9c645c80,0x1201110000,[.raw 2 0x3f7d5ff 14 0x13402013a013801310130012e0a]⟩,⟨2,0x3bd8408a48f4b1354,0x110012000111,[.raw 2 0x35f7fd5 15 0x12d02013d0134012f012e0206020b]⟩,⟨2,0x292afb9c1870618fa,0x110121010001,[.raw 2 0x35dddfd 12 0x13901380135022408013d02]⟩,⟨2,0x1884575e6ed452fe8,0x2110101010001,[.raw 2 0x35dddfd 10 0x13c013a012e06013d02]⟩,⟨2,0xb475701cb4de1642,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13638.length) := [(0xac0df6c581b64bc2c,12,33),(0x17425cc62e21f22d4c,14,14),(0x1b8f9aec4fa23b5b2c,14,45),(0x4b240ac4721a7c1800,14,51),(0x8396220ac8d763bfa,14,61),(0x180f0890db414c0a0e,15,61),(0xb66a00546c7779ac6c,16,34),(0x18927b3e13f950822,17,44),(0x497a6a97587f2d1516,17,51),(0x51282be653f151510,17,56),(0x4fe763677e0e4a9c30,18,46),(0x2da992892f99d40ef2,18,55),(0x4cb2b51402a8b8421e,18,60),(0x51a524b885520896a6,19,46),(0x574f911e6c58cb5ba4,20,46),(0x5567d9346c1b90345c,22,35),(0x170c38ca970d8e04f2,22,60),(0x9b6e7f630974cad37e,23,46),(0x301186f40774b322ec,23,60),(0x1535ab2fdfdd8303154,24,35),(0x6da7b6913c1ffaf39e,24,61),(0x7c7fc031e329d4b8e0,25,58),(0xe9cd060918bb9ae18,26,26),(0x1078e15f4aecb8b3c54,26,34),(0x8d117952a78f014c98,26,46),(0x77c571c3f97c9ed2a0,26,60),(0x5fffd29815eac746b8,28,35),(0xa5b4357df768e72120,28,60),(0x18629bd5ee6e2a4ecc8,29,35),(0xab4572fb977c6976e8,29,44),(0x1bf8a9749d7522fdb8,29,49),(0x51043f167d551fc1d8,29,51),(0x70de59931a86119694,29,60),(0x7504cfb16cf331a258,30,34),(0x7bc2be79243b30504a,31,58),(0x4708eaefb20c71d96c,32,46),(0x140f4208e7090d6cb0,33,33),(0xaf827dcbb56d6d2092,33,46),(0x6c830b7faca5dd9ae2,33,47),(0x2a1c8a90cd4c20aa,33,58),(0x2268a1f26ce14313a,33,60),(0x6f9f93629028ef982,34,38),(0x6cdf4f48be5e07bc2,34,39),(0x3c0b9f27287b30d8,34,40),(0x2170418cfec21294,34,41),(0x2072b7eaba2019cbcea,35,47),(0x9cd86cfab4a254266,36,40),(0x180461971f93613f6,36,42),(0x650a30ad9fac55339c,36,47),(0x315bf23f76b193b8f40,36,48),(0x639502640b08fb3f8e,36,55),(0x5b4295affef27f8a3,38,56),(0x781450526b2c3bba2,39,55),(0x482ff845d2ae799f46,44,47),(0x5a681ef72d95e38be5,44,52),(0x646c99ac8a53db6e02,45,47),(0x4ad7c2ce8696586ea4,46,47),(0x9b380593a3cc36d819,46,54),(0x1fb44a3d7482fb1fe57,47,51),(0x514525258e2714ad93,47,60),(0x49c513c7dd9f0d9136,50,57),(0x1873b7597b282bd799,51,51),(0x1dbaea81b2cf3167fa0,51,61),(0x1420ff0307bfe5efd92,52,52),(0x4a165cd0db8173defe,54,56),(0x3fec5f1adfd13178bd,54,60),(0x23a25e8efd662ca120,55,55),(0x160174342465dd1f0,56,56),(0x11c813f426f1f5eca2d,57,57)]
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
theorem conclusion : AffineWireTree.Solves t13638 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13638

namespace W113Vega13.C00.N13639
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13639
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13639.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x206d6fe489f2261e8dbc64,0x110201000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x1bb348b9dd0eb4bb326fb2,0x110101000021,[.raw 2 0x35ddffd 10 0x13b0201330203020206]⟩,⟨2,0xd7e6f8d6dff55fcdb1cc2,0x11021000011,[.raw 2 0x3d7dff5 10 0x1390201380224020206]⟩,⟨2,0xa6cee3b06f9310e38e82c,0x1102111000,[.raw 2 0x3f5f57f 10 0x134020304012d020c04]⟩,⟨2,0x288dc21e2736e2b0aecb4,0x1001102111000,[.raw 2 0x1f5f57f 10 0x134020c020306012d02]⟩,⟨2,0x6fb9af4e844a650358190,0x110101020101,[.raw 2 0x35ddfdd 8 0x135020133020304]⟩,⟨2,0x5423b254162c3b581eaa4,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x91e4ff65e578afe706ca,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013902]⟩,⟨2,0x59dab3f715c7ff6b4cf22,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13402012d020c020306]⟩,⟨2,0x8d57697dd4fa72b238280,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d020134020c020306]⟩,⟨2,0x21fe3b2ef07364b96c29a,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c040134020304]⟩,⟨2,0x19c31b7b8593d08802c954,0x1001010111120,[.raw 2 0x1f7755f 10 0x1330203020206013b02]⟩,⟨2,0x2f4565e390a1a98dc8592,0x110101210000,[.raw 2 0x35dddff 29 0x1e3b0a380a370f3514340f330a2e1e230420040f020e28170131020304]⟩,⟨2,0x17c42c160073121089b2a0,0x110101211000,[.raw 2 0x35ddd7f 40 0x4e73b03a43801dc3701c8360a3401b93301c32f01d22e07280a23038c204a1e541909b01b013102]⟩,⟨2,0xaf580458a49087b1b3ad2,0x1001120111000,[.raw 2 0x1f5f57f 35 0x7d3b193901c83819374b3401af33019630642f642e022803277818281704a61b012d02]⟩,⟨2,0xa67dc9c7a54e15de81ee4,0x1001010200111,[.raw 2 0x1f77fd5 40 0x1310204e73b03a43801dc3701c8360a3401b93301c32f01d22e07280a23038c204a1e541909b01b]⟩,⟨2,0x75fd0147546165823d30c,0x1120100111100,[.raw 2 0x17df55f 10 0x12e0222020206013902]⟩,⟨2,0xb36ee7eed2f37e6a608a0,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x2e01a2f41935515b41d7a,0x1101001210011,[.raw 2 0x177ddf5 16 0x13b013801360131012c020c0c013702]⟩,⟨2,0x24164cd774e41c2d54176,0x1100120111100,[.raw 2 0x17df55f 10 0x1380224020206013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13639.length) := [(0x42d926618019b452ee87c,14,14),(0x281244211104e4910ef60,14,25),(0x44dc7f9f420f2057880e,14,39),(0x450c49b6b67d0ed1472858,14,45),(0x378652242cbb7a90948a8c,14,52),(0x6e75ef135a25ff8e8b5f2,14,57),(0x521707534c276b4365f00,16,54),(0x10663d4d8d814a79a6c2f8,17,32),(0xb88287d2628729a36e91e,17,44),(0x413150c0fe18c0dfbd4f8a,17,46),(0x27bc2acfb2b4d5656946c0,17,51),(0x8ae8bee5d93fb8528d6bc,17,56),(0x2420f3291365f7c46f630,18,34),(0x48ad788181e9b33115faa,18,51),(0x147bc8ca1b7930519b86a4,18,53),(0xd87425021e621e61a7b60,20,35),(0x2378b5224a721b31ef408,20,46),(0x4db13c256865af4fc4e0,21,46),(0x22128aafd1f3607c3c1b88,22,35),(0x1bb64575c5e8528935bef4,22,36),(0x2a0aa2d8d810b3d317ae1a,22,46),(0x4f264f2791723f08da5ac,22,59),(0x42654cd87148bae081f2f0,23,34),(0xb7ca938cbc184fe274ec4,23,46),(0x183479634093b84c10fb1a,23,56),(0x1c2a06171ff0819cc3fc44,24,44),(0x7c9a0bac30d5b7b6c23f6,24,56),(0x314342a33a23f5ff3ed610,25,54),(0x33eaedbcf7c60bbe41cb38,26,34),(0x891f55d7278fd56af24b40,26,35),(0x12bd29933cd4094f49da4,26,54),(0x56422af45cc1fd96722526,26,56),(0x40adcd309b5e0dd4bd5ba6,27,59),(0x6666e551493153430bf1c,28,46),(0x1c86bf3fda43d556803b8,28,56),(0x69dd799185a397d2912950,29,35),(0x1131fef4dd6def221744d4,29,45),(0x43549ff8ec9a564c453620,29,56),(0x5afb1945af071bf7a8d27e,29,59),(0x8d8e46a0638953f76abae,30,56),(0xa99a56fc79b9b60bbbe40,31,34),(0xedf29f3d3b1893cd6569a,31,54),(0xd42e47466db654254c7a8,32,32),(0x1ddb997ed23dad4f0039c6,32,55),(0x2924582abdb815848aef78,32,56),(0x2fd4a10788135c9853bdfc,33,35),(0x5aabce856d92a67e0dedb2,33,46),(0x12895a9f962fd61c4155a2,33,56),(0x8766adca443ada6308a598,35,47),(0x2b8a9df4c88bbe88e93fe,38,46),(0x71cf3d63db05e3c4b6e51,38,55),(0x8b986a20e40474c267c9f,38,56),(0x6708f010d87bb67c01dae,38,59),(0x1c84a1339a33d1dc50ff6,39,44),(0x27e0f37bb16612a9ad127,39,45),(0x5a735f0a02c545918ce35,39,51),(0x38b55b1e51195e2dce2d1,39,53),(0x1a7c40437fd916655ecca,39,55),(0x39469df195b5881b7c496,40,46),(0x2729c89abf9204e418ad3,40,52),(0x3364d00b8a09cebce2c3f,40,57),(0x9260ec0615d0e8afbea0,40,59),(0x603b0a57195f91cab2780,41,46),(0xa8c88ae5a8d2a9d59b0,42,46),(0x1ede404f8de727ddeccac8,43,43),(0x32352447346fec8e6670a,45,54),(0x5c9341454dff0e58335e35,47,51),(0x407605ed4b0505fb710723,48,59),(0x9aafa2ae96d0805a65eebe,52,52),(0x4f25335b3a8281300d2e8,54,59),(0x4e6d17a79569246a72ca24,55,55),(0x2c7d3d85af2ab8bf0199fb,56,56)]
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
theorem conclusion : AffineWireTree.Solves t13639 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13639

namespace W113Vega13.C00.N13643
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13643
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13643.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x8283aa0d8034814619c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13a02013202]⟩,⟨2,0x30a98129a8403ad92ac,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13b0139012f06013202]⟩,⟨2,0xdf53a0481f934333054,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139022404013202]⟩,⟨2,0x6317390e44e82516f0,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013b02]⟩,⟨2,0x4681473d8ba2881585a,0x110101000210,[.raw 2 0x35ddff7 10 0x13b020139012f012d06]⟩,⟨2,0x2489f981fa139ffcee0,0x110101000211,[.raw 2 0x35ddff5 8 0x138020b04013902]⟩,⟨2,0xb75d96577453cbc43ee,0x110101000120,[.raw 2 0x35ddfdf 12 0x13b020133012f012d020308]⟩,⟨2,0xd2a5a2f7070da1d62d4,0x110201000110,[.raw 2 0x35fdfd7 8 0x13b02012f020704]⟩,⟨2,0x4310aa939ced801edb2,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13b0139012f06012d02]⟩,⟨2,0x37e853ec78ef556ed40,0x1001010111200,[.raw 2 0x1f7757f 8 0x139020138020b04]⟩,⟨2,0x9739ed90f9584213134,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13402012d020c020306]⟩,⟨2,0x72cbd405109423fea20,0x1101210000,[.raw 2 0x3f5ddff 12 0x13402012d0222020c020308]⟩,⟨2,0x717502fabd7fad8f604,0x1001010111021,[.raw 2 0x1f7757d 12 0x133012f012d020308013b02]⟩,⟨2,0x4ae4e925b7fa4fecd32,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013a02]⟩,⟨2,0x460e842f091f7c57c7a,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013a02]⟩,⟨2,0x5f73387d2cb8212ad74,0x112011000011,[.raw 2 0x35f5ff5 10 0x13202013b0139012f06]⟩,⟨2,0x898c6cf847cd7fefb6,0x111021000011,[.raw 2 0x357dff5 8 0x132020139022404]⟩,⟨2,0x275ef44a911a770b7dc,0x110101001120,[.raw 2 0x35ddf5f 12 0x13b0203040133012f012d06]⟩,⟨2,0x26fda53051052397356,0x110101211000,[.raw 2 0x35ddd7f 25 0x137013601340232032e022c02240223042204030415013102]⟩,⟨2,0x2723b739fde5bf74e9c,0x1201110000,[.raw 2 0x3f7d5ff 10 0x134020130020c020b06]⟩,⟨2,0x5f8bc1d13fad8dfff18,0x1001010110021,[.raw 2 0x1f775fd 12 0x133012f012d06013b020304]⟩,⟨2,0xcdc2a4ec8683b4f7a2,0x1110210001111,[.raw 2 0x15f7f55 10 0x130020c020b06013402]⟩,⟨2,0x58b3379a986dc4ab80,0x1001010121010,[.raw 2 0x1f77777 8 0x133020304013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13643.length) := [(0x575beac0a3027a5a1544,3,54),(0x2fe8e9612a1636d4cf40,13,35),(0x2d6c393949cc0a3446e,13,43),(0x29763ba99d48f94a22c,14,43),(0x27fcdc5448d1f3db6344,15,34),(0x4341bec1b9f755ee35c,15,46),(0xbe7e8645ae3000374be,15,47),(0x10a1467a49e6201b3f7e,16,53),(0xffdac435493d770e9d4,16,54),(0x140567d2d280d57733ba,16,55),(0x275d9f19163712ddeed2,16,58),(0x154345d407d485c83be6,18,54),(0x778b90b737b856b31e6,20,46),(0x184b158729980fe7e64c,22,35),(0x11c46e8ce7f03a079462,22,45),(0x1d27659c4fb3834085c2,22,51),(0xaf89dc4975bf87e79d4,22,57),(0x315700224e3571318860,23,34),(0x242b47da4118de73cd4c,25,34),(0x3e6446d69b9eca9b659e,25,46),(0xf5536a3600ada285f54,25,47),(0x781b00bed0ceb5f1016,25,51),(0x5648cb8271f91bc4d68c,26,34),(0xc8542e7efc7d8cc8304,26,35),(0xce738647915f537b6d4,26,46),(0x1728be90863c9200fe2c,26,47),(0xc784943c803cf18318c,26,51),(0x693aefa522169785682c,29,35),(0x1445a73c6a9c407ce2a8,29,36),(0xda3700ecd9880b3570c,29,45),(0x114114994ecc44ba953c,31,55),(0x3c768bad9088ca47f02,31,59),(0x12f4c6c89daad597add8,32,34),(0x1233f1b4a2a58435f210,32,36),(0xbfabd160e9ed8d8c0de,32,46),(0x1f04989e86fb0289155a,32,47),(0x186a9d71394ed2fcfd82,32,51),(0x2d3f172a1137166dd308,33,46),(0x5990d340eed574b3d8,34,38),(0x400d549f23756d49c5ae,34,44),(0x328be8cd7857756bc60a,34,53),(0x559c26d2ffe3bca7680,35,39),(0x4e89ecf0e477c739f772,35,51),(0x4c599a0d722fc9d11bb4,36,52),(0xba4b99a4577d764725e,36,56),(0xeefbc950f4b75277c2,38,50),(0x33e1c4addabeea8f311,40,46),(0x9eac6224978a3f515b,40,50),(0x832f228855a0cd7d0c,40,52),(0x290e7c6f590aca87077,40,55),(0xf040060801f089b75b5,43,54),(0x20d50363d99986826da0,44,47),(0x16bbc6a0965722da1df0,45,47),(0x8338d5a03834cfc4b21,45,48),(0x142c0f12cd13ea9867f0,46,46),(0x7ea875b3dc7e87d8a49,46,54),(0x8a9e6c82be438f14d6d9,47,53),(0x750a4b67b69b8aac0bd4,47,57),(0x14ca234f7f04b2b37e50,48,53),(0x24b8ac668ab05a0c438a,48,56),(0x378c50a4bcc14df14e63,50,50),(0x22973aae88ec47d9170a,50,53),(0x2395aac5b831497ca4,51,53),(0x28c3ce6c42b48dddded3,51,54),(0x1fe2fbd32dee9da51e1f,51,57),(0x6422e6f5984dfadc5efd,52,52),(0x1c6c44013839d4f9e01b,55,55),(0x1bba950e8faaaff7905a,58,58),(0x4cd5232afc854ad21658,59,59)]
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
theorem conclusion : AffineWireTree.Solves t13643 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13643

namespace W113Vega13.C00.N13646
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13646
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13646.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,90214,0x1001010111002,[.raw 2 0x1f7757f 10 0x13b02013a0138013206]⟩,⟨2,47061,0x1110010201111,[.raw 2 0x15f7f55 12 0x13c02240223020308013402]⟩,⟨2,81893,0x1100100111200,[.raw 2 0x17df57f 10 0x13a0201390138013206]⟩,⟨2,25989,0x110101000211,[.raw 2 0x35ddff5 10 0x13a0138013206013902]⟩,⟨2,25751,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13a02013202]⟩,⟨2,53055,0x1001010111200,[.raw 2 0x1f7757f 10 0x13902013a0138013206]⟩,⟨2,43746,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13a0134012b020308012d02]⟩,⟨2,39168,0x110101000112,[.raw 2 0x35ddfd7 10 0x13a0138013206013b02]⟩,⟨2,0x1becb,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13402013a012d012b020308]⟩,⟨2,80394,0x2101110000,[.raw 2 0x3fdd5ff 8 0x13402013c020304]⟩,⟨2,7016,0x1001010200111,[.raw 2 0x1f77fd5 25 0x131020137013601340232032e022c02240223042204030415]⟩,⟨2,49124,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013a02]⟩,⟨2,37402,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013a02]⟩,⟨2,35330,0x1112010001111,[.raw 2 0x15f7f55 8 0x13c020304013402]⟩,⟨2,20694,0x1001010121100,[.raw 2 0x1f7775f 8 0x13902013d022404]⟩,⟨2,83775,0x110101020011,[.raw 2 0x35ddff5 8 0x13d022404013902]⟩,⟨2,0x217ea,0x20110101100,[.raw 2 0x3fd775f 10 0x13702013d013a012b06]⟩,⟨2,20985,0x121001010011,[.raw 2 0x377ddf5 10 0x13d0201370131012e06]⟩,⟨2,6832,0x1121001010011,[.raw 2 0x177ddf5 10 0x13d013a012b06013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13646.length) := [(6977,0,0),(13266,0,1),(15077,0,2),(14777,0,3),(12560,0,4),(14251,0,5),(15316,0,6),(15415,0,7),(15047,0,8),(14087,0,9),(15055,0,10),(13703,0,11),(13985,0,12),(0x62692,0,46),(6801,1,1),(14197,1,2),(14047,1,3),(13910,1,4),(15195,1,5),(15024,1,6),(14757,1,7),(14783,1,8),(14603,1,9),(14209,1,10),(13725,1,11),(14277,1,12),(0xa34a9,1,46),(7156,2,2),(15086,2,3),(13411,2,4),(14247,2,5),(14125,2,6),(15204,2,7),(15031,2,8),(13610,2,9),(15398,2,10),(15014,2,11),(12980,2,12),(7440,3,3),(13369,3,4),(13818,3,5),(14763,3,6),(14944,3,7),(14604,3,8),(14060,3,9),(15004,3,10),(14380,3,11),(14252,3,12),(0x5e22b,3,35),(0x91dd8,3,44),(0x90ae7,3,45),(0xeec0f,3,46),(0xf002f,3,51),(0x1a82e0,3,55),(0x166a6e,3,56),(0x1d6362,3,57),(0x18eec7,3,58),(0x184b1b,3,59),(7701,4,4),(16098,4,5),(14792,4,6),(13959,4,7),(14514,4,8),(15193,4,9),(13195,4,10),(13507,4,11),(14887,4,12),(7299,5,5),(14191,5,6),(13363,5,7),(13675,5,8),(15188,5,9),(13424,5,10),(14370,5,11),(15769,5,12),(6847,6,6),(14393,6,7),(14464,6,8),(14126,6,9),(14821,6,10),(15251,6,11),(13763,6,12),(7290,7,7),(14259,7,8),(14162,7,9),(14966,7,10),(14790,7,11),(14594,7,12),(7023,8,8),(14437,8,9),(14500,8,10),(14532,8,11),(15013,8,12),(7308,9,9),(14026,9,10),(14536,9,11),(14164,9,12),(7586,10,10),(14462,10,11),(14398,10,12),(6862,11,11),(14772,11,12),(0x317cb1,11,54),(6468,12,12),(9313,18,54),(9896,18,55),(0x49927,22,51),(0x94d35,24,35),(80549,29,56),(62851,29,58),(0x346bc,34,34),(0x112e0b,34,36),(0x12959c,34,44),(0x1530eb,34,45),(0x12b086,34,55),(0xd0501,34,58),(0x19eddd,35,47),(0x226d29,35,48),(0xe420e,35,51),(0xe3156,35,54),(0xe4f24,36,46),(32692,36,47),(0xc85d8,36,54),(0xa63d0,36,55),(0x95063,36,56),(36446,39,45),(4470,39,48),(15614,39,51),(6119,39,54),(11998,39,55),(8915,39,56),(20860,39,58),(11446,39,59),(0xb7c6b,43,54),(0x1a52e,45,46),(0xb8982,45,60),(57701,46,46),(0x54a3f,46,48),(0xaa0c9,46,54),(0x5fc9d,46,56),(0xcbb44,46,58),(0x4c57b,46,59),(0xc357a,47,51),(0x216ef,47,52),(0x88d45,47,55),(0x469a6,47,56),(0xa6253,47,59),(0xbafb1,48,56),(0x7135b,50,54),(0x6262e,50,55),(0x94171,51,52),(2824,51,54),(87277,51,56),(0x425ae,51,58),(0x9ece7,52,52),(0x8b4af,52,56),(0xaf078,52,58),(0x3c254,56,56),(0x46628,56,58),(0x74192,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(822,![10,6,-28,5,8,16,-23,5,13,-13,10,21,-40]),(1088,![40,36,9,7,31,-28,-21,-20,-20,2,0,24,19]),(28,![26,-7,25,22,-40,-30,6,20,7,-18,28,6,-13])]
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
theorem conclusion : AffineWireTree.Solves t13646 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13646

namespace W113Vega13.C00.N13647
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13647
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13647.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xf4847a611b76caa1fcb1a2,0x1000120111100,[.raw 2 0x1fdf55f 29 0x143d053b053905350a330530052e052c042102190218020f1e19013202]⟩,⟨2,0x8779bbbfec2099ed28decc,0x1100100112100,[.raw 2 0x17df5df 10 0x13a02013d0136013206]⟩,⟨2,0x64c5e042df576bd2acdea0,0x1001102111000,[.raw 2 0x1f5f57f 32 0x733d0a38693664341e33462f5a2e0f2b03270a2318190e12261102a21b012d02]⟩,⟨2,0x11e7656b33c2b10507aac7e,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13402013a012d012b020308]⟩,⟨2,0x98ebcbcfa895db1fc9ac96,0x1101210000,[.raw 2 0x3f5ddff 12 0x13402013c02240223020308]⟩,⟨2,0xfa3f9ed3073af5c63edbf4,0x1001010200111,[.raw 2 0x1f77fd5 25 0x131020137013601340232032e022c02240223042204030415]⟩,⟨2,0x16d85e756f410e441b4801e,0x1001010111200,[.raw 2 0x1f7757f 10 0x13902013a0138013206]⟩,⟨2,0x114c519e5a77727ddbbf46c,0x1001010111002,[.raw 2 0x1f7757f 10 0x13b02013a0138013206]⟩,⟨2,0x5f8978145666c40ce6bb12,0x1110010201111,[.raw 2 0x15f7f55 12 0x13c02240223020308013402]⟩,⟨2,0x64352c239fc8f15d74f4e2,0x101101210000,[.raw 2 0x375ddff 16 0x13a0134013206013a0130012b022308]⟩,⟨2,0x83b6d30e2f835e3a58d58,0x100101110200,[.raw 2 0x37dd5ff 10 0x12c02013d013c013606]⟩,⟨2,0x59f08baa9bf5c58a100e7a,0x110101211000,[.raw 2 0x35ddd7f 25 0x137013601340232032e022c02240223042204030415013102]⟩,⟨2,0x16f2c86451a4c0e9b774cc,0x110101020101,[.raw 2 0x35ddfdd 8 0x135020133020304]⟩,⟨2,0x421edd4286cd06a3f45a4c,0x110101000112,[.raw 2 0x35ddfd7 10 0x13a0138013206013b02]⟩,⟨2,0xad356a25f61312a179e60,0x11011020011,[.raw 2 0x3d75ff5 27 0x13b0139023602350234033302320230012e022d012b0517013a02]⟩,⟨2,0x85486c50c1db16514001a4,0x11011200011,[.raw 2 0x3d75ff5 33 0x7d38643732364b3401e132032802270196230196220a1e46191e1602de19013a02]⟩,⟨2,0x254ac9b5f4ae3740681440,0x110012000111,[.raw 2 0x35f7fd5 32 0x12d02733d0a38693664341e33462f5a2e0f2b03270a2318190e12261102a21b]⟩,⟨2,0x512b89cffe8a1f4671f14c,0x111021000011,[.raw 2 0x357dff5 29 0x13202143d053b053905350a330530052e052c042102190218020f1e19]⟩,⟨2,0x8904bc96fa4007524cc706,0x1000210101100,[.raw 2 0x1ff775f 22 0x13d02012a01290128012701261421461d141a01af11]⟩,⟨2,0x23560994043d104799b2890,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13d023232012902842328203e1d141a141614130a0d01cd13]⟩,⟨2,0x9ecab44bef2cd9be322bb6,0x1112010000111,[.raw 2 0x15f7fd5 8 0x13c020134020304]⟩,⟨2,0x2b5d7e3a8d3dcf59dba13e,0x111001010211,[.raw 2 0x357ddf5 10 0x13c0136012c06013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13647.length) := [(0x3e8c61431fdbf2bae62ee9c,13,35),(0x1e1c3c950c54cb5f2bd9c66,13,54),(0x157d9bdb1a6fea210ae1a44,14,14),(0x340859ad4731d66966644f8,14,35),(0x5b65bb1fda869c3f2e121f4,15,34),(0x5daaf277172668da425f7a,15,58),(0x124db16a727c88e12a548c2,16,48),(0x176bde5ebe5ec7e4134c6ac,16,54),(0x13ad31753f2dd6a2dc37422,17,46),(0x49721aea9a38a14f7280a42,17,51),(0x14bd83bad3c377d505862d2,17,58),(0x46b9cdcfd0b7bfc8e73610,18,45),(0x1289d16271733bd9647b452,18,59),(0xdb888cefbcd1530a8cff10,20,35),(0x1d30c48c5a697629b866d7c,20,58),(0x1f49433fb83c402628adea8,22,48),(0x5167e0d4924fd8e15bdfbb8,22,51),(0x9f1f924c24fdd596d49ab4,22,54),(0x196d7e4f54d361a22ce3a56,23,61),(0xee04cda8a4d119d142dcb24,24,35),(0x1e8943956f3a0145dec97f8,24,61),(0x176e41e7e2e3b90d7f4e2e4,25,47),(0x3bf910bca117801ada6c8a6,25,54),(0x3ee5afc47a16695ae4c54,26,34),(0x1677111dc1323f6404a225e,26,47),(0x3b215c481295de814bdbd4,26,49),(0x20bd6fc4192cc0e2fbe3034,26,51),(0x2d2f71404c43152db8c787e,26,54),(0x13cf75f6a499f04b320cbd8,26,58),(0xcb914efeececc687262c08,27,34),(0x416ad58d54a4a1466c163bc,28,34),(0x1d6c994640034e154ba7d40,29,35),(0x3500aee3b4c425501d864b0,29,44),(0x1b837687f0d9882f07f5afc,30,34),(0x101ec2a8199024dd3510e44,30,61),(0x9c27567eaf9c63f7bd197a,31,56),(0x1e646122c0dd364bd3dcf06,32,46),(0x350f725f5b41a1481db996,33,47),(0x2411348ffbb29484bfb4854,33,54),(0x6b8a06ba1466b769e0b486,33,56),(0x1f7988f0ca4b5153ea21694,33,58),(0x214f95125b6849cee0779a,34,41),(0x75756a7ee433a286fe27a,35,38),(0x8df42ecd6e853d3fd0500a,35,40),(0x65f567a665d6dcf73d96fc,35,42),(0x5e34f29edbbe8b703f4dfc,38,54),(0x16bb9c6197fb340a639359,38,58),(0x5aaec40eb64dc83d90a3f9,38,61),(0x14e05fdafd2f4416c739c4,39,44),(0xa892e13a0e847422e84278,39,45),(0x457262ea73ab5da81d2ebd,39,52),(0x12c830c86043c59d1b7d5a,39,53),(0x48abda0247ff6cdc1f0f09,39,54),(0x27e3310417a5f0ca241b12,39,57),(0xae11e3b88749a251ee17b,39,59),(0x2bbda2645a3ac3515c51ae,40,50),(0x784f03e3dd85a0b0131474,40,54),(0x38593226776661bc2cab89,41,54),(0x1e2b97bd93a41e623d8b13,41,61),(0x11e76cbe25544fc5f43fe,42,61),(0xb0ea6ad6cd4b10a9dd8e39,45,47),(0x60706f75b6f5967e547fe29,45,60),(0x1cc8ad1b56135439cca35fe,46,46),(0x6ebc2fd6d971a36bf26a78d,46,57),(0xebae2e2471aab26519750,48,48),(0x36583eb1fb081139afdcda8,48,56),(0x502a30eb5179a6606668663,49,51),(0x9c0f06e29c15eed4c8ce351,52,52),(0x7aeaf0d7bb979b9e6b4651,55,55),(0x2df8a9ecc9d990d82c70535,56,56)]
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
theorem conclusion : AffineWireTree.Solves t13647 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13647

namespace W113Vega13.C00.N13648
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13648
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13648.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xbe4e28c077e002bc01b3b2,0x1100100211100,[.raw 2 0x17dfd5f 34 0x13a0201e13c193801e137193402f732042a012901fa23501d5a196416281504d819]⟩,⟨2,0x1c7ae2bcce7c887721b55e0,0x1001102111000,[.raw 2 0x1f5f57f 31 0x1913c1936193423336e2f322e782b022706190a180a14441102ca19012d02]⟩,⟨2,0x4217de764b1a546f673a332,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13a02013202]⟩,⟨2,0x8779e2f808634f8ddf10d96,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139022404013202]⟩,⟨2,0x9c2d46b5a5d821fa6231ee,0x1102111000,[.raw 2 0x3f5f57f 12 0x13c0209040131012e012d06]⟩,⟨2,0x19b8017e7970ae82ffdfcd4,0x110101000211,[.raw 2 0x35ddff5 10 0x13a0138013206013902]⟩,⟨2,0x34d7fadba14a8058fb3fc66,0x1102110000,[.raw 2 0x3f5f5ff 12 0x134020131012e012d020308]⟩,⟨2,0x5f8f3c4941105166f40b48,0x1001010111002,[.raw 2 0x1f7757f 10 0x13b02013a0138013206]⟩,⟨2,0x38669fbe9ed02668cd39bcc,0x1001010111200,[.raw 2 0x1f7757f 10 0x13902013a0138013206]⟩,⟨2,0x36c366f2ae09ebf834323a6,0x1101210000,[.raw 2 0x3f5ddff 16 0x13402013a013201310130012e02230c]⟩,⟨2,0x3a208a838e478787618812,0x100102111000,[.raw 2 0x37df57f 21 0x13c013a01320605391e381e2b01260a1a0c0e3c0d]⟩,⟨2,0xf756e51cf2b96e0b5669be,0x1110210001111,[.raw 2 0x15f7f55 14 0x13a013201310130012e0a013402]⟩,⟨2,0x133677873a210a61c80a872,0x11011020011,[.raw 2 0x3d75ff5 21 0x13c013901360235023302320130012b0311013a02]⟩,⟨2,0x2c970a500dcf22a5c5649c6,0x111021000011,[.raw 2 0x357dff5 8 0x132020139022404]⟩,⟨2,0x1352c37008e6ca77b92ee84,0x1011010200111,[.raw 2 0x1d77fd5 29 0x5381e351e33052b012a1e22021818160215040e4b15013c013a013206]⟩,⟨2,0xe883e59a2070f447c280e0,0x1111010200111,[.raw 2 0x1577fd5 25 0x32a322302ca22141d141c281a1410140f600e028913013c02]⟩,⟨2,0x3a35829142271205cc294f8,0x110101211000,[.raw 2 0x35ddd7f 23 0xa3c0532052e0a230220021d021c0210020f1413013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13648.length) := [(0xe95d7bf2e3a4ae4b86d2230,13,46),(0x41f790b0af5b30485e93ccc,13,54),(0x43c171b4fa8bce88d4ccc,14,39),(0x78e1bac2c4658c0878d2726,15,47),(0x4ed96b9fc5fcda7b51cb60e,15,48),(0x3f5c3842a269da193025d14,16,48),(0x1a915e39d06668ea9d63fd6,16,53),(0x15ff9db8bad85c3efd284186,16,54),(0xb85526c17da3e7569691cbc,16,55),(0xcfb82c7418e39c9473edfc,16,56),(0x9a87aa6cebb5a7a94abeca,16,57),(0x179b1c43eb40db2cce90d34a,16,58),(0xe13dfaf08d30da68651e7a,17,51),(0x59bc90e6d5fca87f0866658,18,54),(0x394c567e7c7c473fb579510,19,51),(0x622eab8a1252ee8723bdf64,19,58),(0x1d181ff53074d58c0514dba,20,60),(0x30afed66d886d52a5a76e4c,21,51),(0x6edff7c7cbc9988a9a20290,22,51),(0x1f383d86ee47de29fb331da,23,56),(0xcfd2d4102bb9b19962efc44,24,34),(0x8288973e87c304e6b400c0a,24,51),(0x1fee2bcbdc9e4cca79825f62,24,60),(0x755c882ea318dfe56634aa6,25,46),(0x22e936cb739fb05abb6853c,25,48),(0xe0246939c55d19d92982d2,25,54),(0x3192101e011b51ca6353e2a,25,56),(0x5ccdaaa5a82450c0ef676e0,26,46),(0x1bfb16aaff019917ba7646a4,26,47),(0xf54634b95d0f932589cd2e8,26,51),(0x12956e02923a74178314bd94,29,35),(0x9f341c0961e7cba0f2873c4,29,45),(0x6d17abe01959d2451e3e9fe,29,50),(0x1c7d7dbe75ac5359a77d13aa,29,60),(0x345375b328e671125775428,31,34),(0x47ddc2c40ad280de8e2d420,31,58),(0x95691c13b5bc670ec65299a,32,46),(0xd0924b76cfcc126485dd442,32,47),(0xdbcfff286abdf451e456988,32,60),(0xf277e61ab36919bddbbbf4,33,34),(0x41a8cfb7f869c53b5ee046,33,46),(0x1af1c83fcd01e6099bec57c,33,47),(0x31e2ec26ff286fa05180254,33,48),(0x75d7d528fedc4b8e582e154,33,58),(0x19ad724faff99e9dd60aede,33,60),(0x1022d2c15970ab0edbff82e,34,38),(0x88c56a527cc96c701903ce,34,40),(0x27512287ac4135ec8deb5d4,34,41),(0x190748cc2d4d9b4c057fa8e,36,48),(0x845972a87ce1b3f1b54475,39,44),(0x18ff600e7b3f9bc3ed9365c,39,45),(0x6682bd3576fc8a1cb4af89,39,52),(0x46e24a9966b3bc60207f9e,39,53),(0x13ee43f8d0f9a703c744243,39,57),(0x257293ca08309035eb66d6,40,48),(0xa3a806236b9b26c11f0deb,40,60),(0xe9adb20a9cd18b7c00a716,41,48),(0x705e36c59c1387ecc8ae21,41,51),(0x1849bd3227972d5e50fe8ff,41,58),(0x128d79bf420019ec691deaa,41,60),(0x435b31784aa79a84e1a08d,42,55),(0xdcf9ba4d6b803d7636fabe,42,56),(0xda8a5cb1a5dc2e93d2092b5,43,54),(0x5bfc6937de14a2223ec4ae7,43,57),(0x1807f2d68d39c869af887403,45,48),(0x7b113ced90ccb746400bdfe,46,46),(0xc876354f0656a3d67619d5,47,51),(0xbdb4637529de46de23a2fda,47,53),(0x138ac37ce13215db0a63e740,48,48),(0x22662998d166886edc577aa,49,56),(0x2184c5d058c2f1d509f7ad87,50,50),(0x1701b2625bb9c5fd02600ce,52,52),(0x4e0c99d153b3ab68f3ffca1,56,56),(0x136b8f686631c116ab1c6862,56,60),(0x73b69149c456cc96a285dab,60,60)]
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
theorem conclusion : AffineWireTree.Solves t13648 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13648

namespace W113Vega13.C00.N13650
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13650
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13650.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x11513666731cce68e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139022404013202]⟩,⟨2,0x47ed23df594f5cb4,0x1120100111100,[.raw 2 0x17df55f 10 0x12e0222020206013a02]⟩,⟨2,0x4ea2aaa24471672a,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13b0139012f06013202]⟩,⟨2,0xc10ca75d09c7454,0x1020100111100,[.raw 2 0x1fdf55f 12 0x1390138012e022208013202]⟩,⟨2,0x29c83fa601c2199c,0x110201000110,[.raw 2 0x35fdfd7 8 0x13b02012f020704]⟩,⟨2,0x29b06dee060ec47f4,0x110101000120,[.raw 2 0x35ddfdf 12 0x13b020133012f012d020308]⟩,⟨2,0x96e8af317d81a15e,0x110101000210,[.raw 2 0x35ddff7 10 0x13b020139012f012d06]⟩,⟨2,0x1603b4eb1dbcb7ee,0x110101000211,[.raw 2 0x35ddff5 8 0x138020b04013902]⟩,⟨2,0x3670367d5318c984,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013b02]⟩,⟨2,0x920fd72ebaf64c10,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13b0139012f06012d02]⟩,⟨2,0xaabc77e77f64210a,0x1101210000,[.raw 2 0x3f5ddff 12 0x13402012d0222020c020308]⟩,⟨2,0x1aa51597076d6225a,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13402012d020c020306]⟩,⟨2,0xf289b082d9b6472e,0x21011000011,[.raw 2 0x3f75ff5 10 0x13a02012e0222020206]⟩,⟨2,0x7a511f9ba68f00f2,0x12011000011,[.raw 2 0x3df5ff5 12 0x13a02013b0139012f020b08]⟩,⟨2,0x2142d67202ca7c82,0x11021000011,[.raw 2 0x3d7dff5 10 0x13a0201390224020b06]⟩,⟨2,0x8c7ab2ccfe09a272,0x11012000011,[.raw 2 0x3d77ff5 10 0x13a02012c020c020306]⟩,⟨2,0x1272a2b124a1274,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d020134020c020306]⟩,⟨2,0x6785a0d45c5e6c48,0x112011000011,[.raw 2 0x35f5ff5 10 0x13202013b0139012f06]⟩,⟨2,0x409eff942a02d284,0x1001010111021,[.raw 2 0x1f7757d 12 0x133012f012d020308013b02]⟩,⟨2,0xf8900f8b6ce193fe,0x1001010111200,[.raw 2 0x1f7757f 8 0x139020138020b04]⟩,⟨2,0x3350a141f4eb2a2,0x110101001120,[.raw 2 0x35ddf5f 12 0x13b0203040133012f012d06]⟩,⟨2,0x505e819218fc7740,0x110101211000,[.raw 2 0x35ddd7f 25 0x137013601340232032e022c02240223042204030415013102]⟩,⟨2,0x344dcb2da9cd5b2,0x110101020101,[.raw 2 0x35ddfdd 8 0x135020133020304]⟩,⟨2,0x910c8fed9cf052b6,0x1001010110021,[.raw 2 0x1f775fd 12 0x133012f012d06013b020304]⟩,⟨2,0x7be7cc0dd7f0496,0x1001010200111,[.raw 2 0x1f77fd5 25 0x131020137013601340232032e022c02240223042204030415]⟩,⟨2,0x33611f09d36bccd4,0x1110210001111,[.raw 2 0x15f7f55 10 0x130020c020b06013402]⟩,⟨2,0xc2be68acc4f137c,0x101201110000,[.raw 2 0x377d5ff 10 0x134020b040130020c04]⟩,⟨2,0x146eed52ddb53962,0x1001010121010,[.raw 2 0x1f77777 8 0x133020304013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13650.length) := [(0x5e065e65480a63ae,11,38),(0x5109d150ba5995d4,13,35),(0x1ab749fcc745675b4,14,45),(0x17b7ba8c34b213ef0,14,51),(0xbbfaacbaaf801c25c,15,34),(0x21ddc4177b3becfe,15,46),(0xf2196405b68e221e,15,47),(0x64336703edd1a5a2,16,46),(0x246e522a8af3d4476,16,53),(0x2a80afe7270e7c2a,16,59),(0x13ab7df0750d92874,17,51),(0x4e5a59a381810dc2,18,52),(0x1e9f5c6922a29d45c,18,54),(0xe67d08960c12db44,20,46),(0x2c3b4967b0356434,22,45),(0xf7ee5b4ce3e508c2,22,46),(0x6dc754a0b8a2cd8e,22,51),(0x812e62e7c72760b9c,23,34),(0x38396107d9b17c35c,23,46),(0x789425a60158f116c,25,34),(0x4ef139bb2c539df62,25,46),(0x2b86a87a306974e5a,25,47),(0x1e44348bac112d0fc,26,26),(0x9c667e7d9cd10e674,26,34),(0x3c4b6f981f6c3a654,26,46),(0xd2543d87f3aa5bc4,26,47),(0xc7616ed9959e3a764,29,35),(0x1b669d6c6863d6b1c,29,36),(0x1d4395f41b62f7bbc,31,34),(0x8cfd5ba2abbb8044,31,59),(0x4b92245689d9e4730,32,34),(0x22868444e3f59f59c,32,36),(0x1933d70bf9efacb20,32,46),(0x35b620b044cd4a50,33,34),(0x5c5f8a898d67f1abc,33,46),(0x28a13aa795a2e7c0,33,47),(0x3c2e6594a81f898a6,34,44),(0xa0839f1b20d36db0,35,39),(0x1195766e73d7236500,35,51),(0x830c738a24b0d3b14,35,54),(0x25b0c1de04213aa98,36,53),(0xa1dc5b73ecae0eee6,36,55),(0x18d8e6feb42367355a,36,59),(0x10842b2bede5b38d,40,46),(0x21f9990fd627e9db,40,58),(0xc6e5fa4658659e52e,44,47),(0x783d25aa30ac25785,44,59),(0xa173762d2f9c87878,45,47),(0x59fa1918be3ad8f30,45,50),(0x693942166d8e3cf68,46,46),(0x20d6c081173e4315f,46,54),(0x935ad0f6dfa409a1c,47,53),(0x70d6bb5f6e860b052,47,57),(0xfb37b72a71ec4821,48,48),(0x467f248af4dd886c,48,53),(0x26aac2d30dcfd73e0,48,56),(0x22968680edc662c8b,49,54),(0x911ececf66ea7928,50,50),(0x54db4d1069c73d81a,51,54),(0x528c7d73b9e2e88cf,51,57),(0xa5ce342af6542d80c,52,52),(0x2ef4759fe52725815,55,55),(0x46cb13d2d6a080aa1,58,58),(0x1c37a6abb523dbefb,59,59)]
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
theorem conclusion : AffineWireTree.Solves t13650 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13650

namespace W113Vega13.C00.N13652
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13652
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13652.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,22827,0x1001010111002,[.raw 2 0x1f7757f 8 0x13b020138020b04]⟩,⟨2,0x3d807,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1340131012e020308012d02]⟩,⟨2,0x2e143,0x1001010111200,[.raw 2 0x1f7757f 8 0x139020138020b04]⟩,⟨2,2061,0x110101000211,[.raw 2 0x35ddff5 8 0x138020b04013902]⟩,⟨2,0x23df7,0x110101000112,[.raw 2 0x35ddfd7 8 0x138020b04013b02]⟩,⟨2,2458,0x1100120111100,[.raw 2 0x17df55f 10 0x1390224020b06013a02]⟩,⟨2,50597,0x1102110000,[.raw 2 0x3f5f5ff 12 0x134020131012e012d020308]⟩,⟨2,21486,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139022404013202]⟩,⟨2,64704,0x1110010201111,[.raw 2 0x15f7f55 14 0x1310130012e0223020b0a013402]⟩,⟨2,88632,0x21011000011,[.raw 2 0x3f75ff5 10 0x13a02012e0222020206]⟩,⟨2,16946,0x11012000011,[.raw 2 0x3d77ff5 12 0x13a020131012e012c020308]⟩,⟨2,81158,0x11021000011,[.raw 2 0x3d7dff5 10 0x13a0201390224020b06]⟩,⟨2,8947,0x111021000011,[.raw 2 0x357dff5 8 0x132020139022404]⟩,⟨2,32420,0x110101011020,[.raw 2 0x35ddd7f 10 0x13c0224020b06013102]⟩,⟨2,20179,0x1110210001111,[.raw 2 0x15f7f55 12 0x1310130012e020b08013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13652.length) := [(2096,0,0),(3670,0,1),(2749,0,2),(3516,0,3),(3514,0,4),(3656,0,5),(3779,0,6),(4666,0,7),(3835,0,8),(3477,0,9),(4070,0,10),(4065,0,11),(3370,0,12),(2257,1,1),(5381,1,2),(5746,1,3),(4216,1,4),(3484,1,5),(3437,1,6),(2850,1,7),(3739,1,8),(4025,1,9),(2678,1,10),(2821,1,11),(5104,1,12),(3283,2,2),(5335,2,3),(4237,2,4),(3373,2,5),(3091,2,6),(2625,2,7),(3298,2,8),(3589,2,9),(3241,2,10),(3800,2,11),(5167,2,12),(0x2fc98a,2,34),(2328,3,3),(4044,3,4),(3098,3,5),(2880,3,6),(3642,3,7),(3257,3,8),(3030,3,9),(3946,3,10),(4901,3,11),(4484,3,12),(0x4f4cf2,3,34),(0x514edb,3,46),(0x3f219,3,51),(0x12abda,3,56),(1918,4,4),(3648,4,5),(3655,4,6),(3704,4,7),(3693,4,8),(3607,4,9),(3688,4,10),(3947,4,11),(3938,4,12),(1953,5,5),(3930,5,6),(3967,5,7),(3734,5,8),(3780,5,9),(4088,5,10),(4018,5,11),(3367,5,12),(1995,6,6),(4041,6,7),(3879,6,8),(3742,6,9),(4035,6,10),(4107,6,11),(3179,6,12),(1942,7,7),(4063,7,8),(4130,7,9),(3672,7,10),(3199,7,11),(3518,7,12),(1835,8,8),(3752,8,9),(4017,8,10),(4196,8,11),(3467,8,12),(1701,9,9),(4239,9,10),(4532,9,11),(3300,9,12),(1768,10,10),(2683,10,11),(3810,10,12),(978,11,11),(4363,11,12),(0x267e64,11,34),(0x47f67,11,45),(0x66d33,11,53),(0x2af233,11,56),(0x293038,11,59),(2178,12,12),(21564,12,46),(0x64252,12,60),(0x27684,14,35),(0x8a6dc,14,51),(85312,14,56),(0x55ca0,16,35),(0x400da,16,44),(0x3b7c9,16,46),(49242,16,56),(0x2189c,16,59),(0x5e973,17,34),(0x25a9f,17,46),(0x332a0,17,51),(0x1fe54,22,51),(0x44d25,26,46),(0x8df0b,29,35),(51161,29,36),(0x54653,31,34),(0x7dc844,34,36),(38055,34,44),(0xe22dc,34,45),(0x4e411,34,55),(0x329ec5,34,57),(15071,34,59),(69348,35,39),(0x60dbe8,35,47),(0x1b64ca,35,51),(0x12f0a8,35,60),(23956,36,39),(0x10b569,36,46),(0x2a68c9,36,47),(0x45d86,36,48),(0xdb0d9,36,60),(1319,39,44),(2191,39,51),(906,39,59),(0xbdd17,44,46),(35706,44,47),(0xa1e01,44,60),(0x77070,45,56),(0x6175f,45,60),(0x555c4,46,46),(0x129f82,46,47),(0xd95d6,46,56),(0x33776,46,57),(0x7ce7e,46,60),(0x1dce88,47,51),(0xbe2c3,47,59),(0x2aa0b,48,56),(0x4ce15,51,55),(0x49dd2,51,57),(0x124535,51,60),(0x1f3bd,52,52),(0x55206,55,56),(0x49029,55,60),(0x7c9a0,56,56),(0x1a5d8,56,60),(0x11268d,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(10683,![0,2,4,1,3,-2,-2,-2,-1,0,0,0,1]),(63663,![4,2,-2,0,-1,-1,-1,0,-3,0,4,2,3]),(755,![6,-37,-40,-32,-11,12,12,16,5,5,16,-6,-23]),(973,![20,-23,1,4,17,10,10,-40,13,26,-27,-27,5]),(464,![25,-8,-40,-10,-1,-2,9,15,9,2,-5,4,-15]),(1158,![19,17,-6,40,-12,-16,-24,36,-11,-21,19,-2,18]),(2265,![2,-23,-3,25,-2,5,8,-2,6,13,-17,-40,12]),(1908,![4,-7,-8,1,9,-7,9,1,-40,30,2,14,18])]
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
theorem conclusion : AffineWireTree.Solves t13652 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13652

namespace W113Vega13.C00.N13654
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13654
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13654.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x46480d86fe7e2ba4560,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1340131012e020308012d02]⟩,⟨2,0x10bf73fb2064c4f4928,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139022404013202]⟩,⟨2,0x620824a1b27143a518,0x1100120111100,[.raw 2 0x17df55f 21 0x13c013901330130012e012c020b02030211013a02]⟩,⟨2,0x7bee326700ddd523510,0x1102110000,[.raw 2 0x3f5f5ff 12 0x134020131012e012d020308]⟩,⟨2,0x4ef015875e39ede17d8,0x1101210000,[.raw 2 0x3f5ddff 14 0x134020131012e012d022202030a]⟩,⟨2,0xdba86048152e3f48d0,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1340131012e06012d020304]⟩,⟨2,0x18fdf0d7d2de0215d28,0x101101210000,[.raw 2 0x375ddff 14 0x134020b0401310130012e022308]⟩,⟨2,0x2f7678dea7d02b97b40,0x1001010111002,[.raw 2 0x1f7757f 8 0x13b020138020b04]⟩,⟨2,0x86c34d0ce2a84703950,0x110101020001,[.raw 2 0x35ddffd 8 0x13d020139020104]⟩,⟨2,0x16b879169ce9a1c8960,0x110101020011,[.raw 2 0x35ddff5 8 0x13d020104013902]⟩,⟨2,0x22da3005a837d717220,0x110101021001,[.raw 2 0x35ddf7d 10 0x13d0203040133020204]⟩,⟨2,0x9b7cb726b95b6b42f0,0x1001010100112,[.raw 2 0x1f777d7 8 0x13102013d020304]⟩,⟨2,0x5f7d71b698642610dd0,0x110101000211,[.raw 2 0x35ddff5 8 0x138020b04013902]⟩,⟨2,0x13c10bfbd04c79360c0,0x110101000112,[.raw 2 0x35ddfd7 8 0x138020b04013b02]⟩,⟨2,0x26fa0865d93a9df92e0,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013d02]⟩,⟨2,0x711963debf2e0300420,0x1001010111200,[.raw 2 0x1f7757f 8 0x139020138020b04]⟩,⟨2,0x321d3a8ef9921b1efd0,0x11012000011,[.raw 2 0x3d77ff5 12 0x13a020131012e012c020308]⟩,⟨2,0x6198a51ac502d2e610,0x1110012001111,[.raw 2 0x15f7f55 12 0x131012e012d020308013402]⟩,⟨2,0x3c143977f7c375b88b0,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d0201340131012e020308]⟩,⟨2,0x1b0d70d937e8fa31140,0x1110010201111,[.raw 2 0x15f7f55 14 0x131012e012d022202030a013402]⟩,⟨2,0xc2437dd3a849649a30,0x111021000011,[.raw 2 0x357dff5 8 0x132020139022404]⟩,⟨2,0xb0b00d2daa601e5930,0x1010010201111,[.raw 2 0x1df7f55 14 0x1310130012e0223080134020b04]⟩,⟨2,0xeb9289c38d4861c3d0,0x110101010002,[.raw 2 0x35dddff 8 0x13d020131020304]⟩,⟨2,0x4989fced550da005e0,0x1110210001111,[.raw 2 0x15f7f55 12 0x1310130012e020b08013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13654.length) := [(0x865735623f7b18583c0,3,24),(0x106b96237a3ada10d0a0,3,26),(0x1d09977d1836d0c830c0,11,14),(0x47f7f3f5445cbc15f00,11,21),(0x30d1ffd765af13b421f0,11,26),(0x1a3a3de82272f8230b10,11,32),(0x33d29ac5fb3bda763c0,14,14),(0x501dc3a6e961e4709b0,14,35),(0x26e50140f159161910,14,45),(0x73fe3144c85bd3d2cf0,16,45),(0x484e0356d0e41187df0,16,48),(0x5c7b637909ccc239c40,16,51),(0xa37c8881a9685d340f0,16,55),(0x1e7347c43342a9d56f8,16,56),(0x3d6113d8dc12b449bf0,16,61),(0x13c22a9a3d9a6e4ecaec,17,51),(0x292c0e91c720bcab308,18,46),(0x5a842f0c66f486bcc4,19,51),(0x2a5be98be50f129dc68,19,56),(0x2011cf60c2b3c678890,20,51),(0x10b970e2f0cf9b4c0300,22,35),(0xc1b78c506abf63d8fe8,23,46),(0x12a872b7a4b790ea0200,24,35),(0x2aaae2782568c7e36d6,24,51),(0xc9ecf5e885fad18920,26,26),(0x1aa61d77980664b5ddb4,26,51),(0x34ea0eadca67ac4f60a,27,51),(0x4d7d73920ebb84bd52d0,29,35),(0x18b85a05cd9cbe4ecc40,29,45),(0x1f06a6475c5244e880e0,29,46),(0x9367868ce271a98ac4e,29,51),(0xe592273ceef224e920,29,56),(0xb37184f948c6d426b60,29,60),(0x8dfcaf37a3762d8fdf0,29,61),(0x1117c15c789cb9b1e350,31,46),(0x73150654508aaa76fe4,33,51),(0xa0e677d0603389a4000,33,56),(0x4805d32c388b87e27a0,34,40),(0xedf49e737f91090dde0,34,60),(0x15b9180a0ae08ede1240,34,61),(0x156685c34ef39113dd0,35,39),(0x3be7501c7d2042b880,35,40),(0xb9207e78e31f1a712b98,35,47),(0x188a530ebb80dca6d8e0,36,48),(0xaa9157be877421a6eb8,36,56),(0x23b713f3ffa7e434378,39,44),(0x1e7b7f9cda26a77b51c,39,46),(0x1ad5b4d33b7d0e2ca5d,39,51),(0x354dda4635962ac9d8,39,55),(0x447aade97dfaa3c2c0,39,60),(0x2af2edb13c7dcccb0,39,61),(0x111b31faae98434fd98,40,46),(0x1113ef2e984ce9852d64,46,46),(0x4093e6d04f83d0914108,46,47),(0x700198bc9341f889b04,46,54),(0x2152ec1f8989443f68f4,46,56),(0x207c6eadbe3112573b8,46,58),(0x2cd9b8d3004890c81755,47,51),(0x2344d83bd8a51bd2fe0,50,58),(0x39d868a04eb0f0ffb940,52,52),(0x4e8dfe7443f9f62bce0,52,60),(0x1044ff4eab0d861dd288,55,55),(0x8b08c88ee93de0b3400,55,60),(0x4b23f3a8d6fe3bd6300,56,56),(0x11de3c4a0c43762235bc,56,60),(0x59ebcb245a4b5f4dcf30,58,58),(0x272622b6560a30774640,58,60),(0x5d96ad55a9c6a420268,58,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t13654 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13654

namespace W113Vega13.C00.N13655
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13655
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13655.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xc798f89204c9bb5b87c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139022404013202]⟩,⟨2,0x359e91796534a1a4710,0x1100120111100,[.raw 2 0x17df55f 21 0x13c013901330130012e012c020b02030211013a02]⟩,⟨2,0xb12b91148cf1faa9080,0x1001010201110,[.raw 2 0x1f77f57 29 0x13d020a3c053b0a3a0a3505340a2e1e2428230a220220061d021c1e19]⟩,⟨2,0x2ccfaa247456f786e0dc,0x1001010111200,[.raw 2 0x1f7757f 8 0x139020138020b04]⟩,⟨2,0xdead562f3d42bc1b1fa,0x1001010111002,[.raw 2 0x1f7757f 8 0x13b020138020b04]⟩,⟨2,0x3bdf50790febc2ae96e,0x1100102111100,[.raw 2 0x17df55f 25 0xa3d053c0538142e0f2c0a23021f041a021202111915013a02]⟩,⟨2,0x568918dc641d42b5e1a,0x1110010201111,[.raw 2 0x15f7f55 14 0x131012e012d022202030a013402]⟩,⟨2,0x17897d57e9eab0ca402c,0x1102110000,[.raw 2 0x3f5f5ff 14 0x13402013d013c0136012e012d0a]⟩,⟨2,0xc170bb4149e7597cc64,0x1101210000,[.raw 2 0x3f5ddff 14 0x134020131012e012d022202030a]⟩,⟨2,0x3da52865f6a53dc2f5e,0x1001010101210,[.raw 2 0x1f77777 6 0x13d02013502]⟩,⟨2,0x12187607cf818927b26c,0x110101010201,[.raw 2 0x35dddfd 6 0x13502013d02]⟩,⟨2,0xb2c2047c3c1adf3e420,0x11021000011,[.raw 2 0x3d7dff5 21 0x13a02013c013901330130012e012c020b02030211]⟩,⟨2,0x4c3fb49a596e719739e,0x11012000011,[.raw 2 0x3d77ff5 25 0x13a020a3d053c0538142e0f2c0a23021f041a021202111915]⟩,⟨2,0x313106d748319cca9c8,0x111021000011,[.raw 2 0x357dff5 8 0x132020139022404]⟩,⟨2,0xa4cc958f3817c50fc04,0x110101000112,[.raw 2 0x35ddfd7 8 0x138020b04013b02]⟩,⟨2,0x41057a8aacf343ff902,0x1110012001111,[.raw 2 0x15f7f55 14 0x13d013c0136012e012d0a013402]⟩,⟨2,0x5fef789b1624863a368,0x110101211000,[.raw 2 0x35ddd7f 25 0x137013601340232032e022c02240223042204030415013102]⟩,⟨2,0x7ef8bfad056b2a59e14,0x110012000111,[.raw 2 0x35f7fd5 29 0x12d02373d0f38053637340f2f3c2e0220041908170416081204116919]⟩,⟨2,0xed44d2c1f9e8d3ffa8,0x110101200110,[.raw 2 0x35ddfd7 16 0x13d01380132012e012c02220c013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13655.length) := [(0x812ac2ab0453e203e7c,14,14),(0xccba3514bf49879c0ca,14,51),(0x20e2cc4987a132b3faa0,14,61),(0x31793d50641211922664,15,34),(0x17f6e26784933047b5ee,15,61),(0x89bca1c2efaeff4312c,16,56),(0xae7530dc06d9705e656,17,46),(0x555465ddde0baf83d5e8,17,51),(0x55f3e4c121231f94608,18,45),(0x3cefc3697798c17b942e,18,53),(0x3a6a0cbb595f1f90f58,18,55),(0x92488d97952200e62c8,18,59),(0xeec061bc3916a8fcc90,20,46),(0x12141f988a8e1b178b00,21,46),(0x1af9bee7282473c85530,22,35),(0x2b90210917ef32fa7ffc,22,36),(0x24bcf356b2db9a2c986e,22,51),(0xc5b256c8dabfe8432fe,22,60),(0x23ab1a8b7f8ee6cb4f6c,23,34),(0x462c903280aa40fe80f8,23,46),(0x4238ac30909aaeb70bac,24,34),(0x4096ea726ce3521a5be0,24,35),(0x14fc3b1ca49c3c5b024e,24,46),(0x85af04ba629dd7b8e36,24,51),(0x87aa937cf02668637f6,25,56),(0x80f3033e59b005883b04,26,34),(0x59d3bfcea3e34f1524c,26,35),(0x55e7718bbe8889635f0,26,51),(0x292cffa5fc14ed9208c,27,35),(0x41a3f6108953cd4f448,27,60),(0x6c3aa73922f5820c900,28,35),(0x1045c74b311379aa51c4,28,46),(0x6d3ceae0f29653a5dfa,28,60),(0xc8d58731321c8b2c4864,29,35),(0x1308c5ae26dcbd9d9efa,29,46),(0x562d6c049f7ef6d78850,29,51),(0x459da48429ab8e351f64,29,60),(0x77614e467bc5d749c24,30,34),(0x1e4ba1c08e23acc18fb6,31,60),(0x634c52999c7281b79ef0,32,34),(0x6e868c7f4dd117f26e8,32,46),(0x220f12df302c9664d94,33,33),(0x14298b3657dbef421cfc,33,35),(0x81e7ed1d1c04a5e10c32,33,46),(0x191b0d15c83b0823ddf6,33,56),(0xeb9a17d50ebd1be1316,35,40),(0xce6de92457423ce92e68,36,48),(0x1953b74c8a4d8ffc85f0,36,56),(0x15a57555206f59542fe,38,46),(0x3a1323cf1636961fe8c,39,55),(0x27b0f7b57d4049814c2,39,60),(0x2d20a5f4e431d44036c,40,58),(0x30ba5c8d4ca8f5199d2,41,46),(0x18cbf44472aefeb8b20,42,60),(0x88377d15fd661df31262,44,47),(0x1e2ed2ceda01b9250809,44,56),(0x5477c10ae11bb350bba6,45,47),(0x5762669bc76dfcffc114,46,47),(0xbf610c67089928e5219f,47,51),(0x33e42c8afd2f566207d,47,55),(0xc69d9c09e78c81af55f0,47,59),(0xade3f202fd971abaf9b5,51,61),(0xbe7906b3ce5c95369dc9,52,52),(0x2717daa21c5865b1bc1a,52,58),(0x21583f1a579cc6d0c68f,54,59),(0x14210d8a89e9ec470f04,55,55),(0x3dd0d1d62e40598b2049,55,60),(0x19f0d33c3bf4268ff866,55,61),(0x2eff75c61500f14d6518,56,56),(0x32dc099c97ae1891583a,56,60),(0xb5097f7ca83351abe4b4,58,58),(0x1766035827f80c7d3a25,58,60),(0x40d1670f5f9b6b0844ce,59,59)]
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
theorem conclusion : AffineWireTree.Solves t13655 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13655

namespace W113Vega13.C00.N13657
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13657
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13657.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x18b25,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x2c5c0,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d0201340131012e020308]⟩,⟨2,90083,0x1110012000111,[.raw 2 0x15f7fd5 12 0x131012e012d060134020304]⟩,⟨2,0x389c3,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1340131012e020308012d02]⟩,⟨2,2843,0x101101210000,[.raw 2 0x375ddff 14 0x134020b0401310130012e022308]⟩,⟨2,16984,0x110101021001,[.raw 2 0x35ddf7d 10 0x13a020b040133020204]⟩,⟨2,0x2664a,0x110101011002,[.raw 2 0x35ddd7f 8 0x13a020b04013102]⟩,⟨2,0x26037,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,48422,0x1001010111120,[.raw 2 0x1f7755f 10 0x1330203020206013902]⟩,⟨2,13979,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13657.length) := [(1312,0,0),(2829,0,1),(2811,0,2),(2226,0,3),(2254,0,4),(2143,0,5),(2483,0,6),(2324,0,7),(2248,0,8),(1915,0,9),(2816,0,10),(2062,0,11),(3060,0,12),(1531,1,1),(2758,1,2),(2647,1,3),(2223,1,4),(1858,1,5),(2278,1,6),(2831,1,7),(2079,1,8),(1872,1,9),(2837,1,10),(2075,1,11),(3031,1,12),(1525,2,2),(2363,2,3),(1985,2,4),(1828,2,5),(2224,2,6),(3711,2,7),(1933,2,8),(2786,2,9),(2607,2,10),(2925,2,11),(2387,2,12),(1316,3,3),(2678,3,4),(2496,3,5),(2602,3,6),(1856,3,7),(2466,3,8),(1475,3,9),(2814,3,10),(1666,3,11),(3354,3,12),(0x770c6d,3,34),(74958,3,45),(0x7f49cf,3,46),(0x35c914,3,58),(1455,4,4),(3005,4,5),(2531,4,6),(1596,4,7),(2838,4,8),(2409,4,9),(2072,4,10),(2448,4,11),(2274,4,12),(1794,5,5),(2721,5,6),(1104,5,7),(2864,5,8),(2897,5,9),(1678,5,10),(2905,5,11),(2011,5,12),(1276,6,6),(2157,6,7),(2401,6,8),(2605,6,9),(2287,6,10),(2713,6,11),(2415,6,12),(2403,7,7),(1953,7,8),(2619,7,9),(3302,7,10),(2570,7,11),(2460,7,12),(1721,8,8),(2779,8,9),(1783,8,10),(2096,8,11),(1394,8,12),(1854,9,9),(1847,9,10),(3519,9,11),(1181,9,12),(0x4f197e,9,35),(1683,10,10),(1834,10,11),(3502,10,12),(2210,11,11),(1772,11,12),(6192,11,33),(0x6e5ac6,11,34),(0x3eba5,11,45),(0xc2f7b,11,46),(0x8bb64,11,48),(0x20977e,11,54),(0x2ccb7b,11,56),(2249,12,12),(59434,12,51),(0x47c6b,14,51),(31667,16,55),(0x1fca7,17,35),(0x4fb0a,17,46),(46937,17,51),(0x496de,18,34),(0x69fea,18,51),(68956,18,58),(79291,20,51),(0x7c07c,22,51),(0x5e1e6,23,34),(0x2a0f3,23,51),(0x2092ed,24,35),(0x8f189,24,46),(0x2fa6c,24,51),(0x630f5,26,35),(0x3d1ce,26,46),(45608,26,55),(73364,29,35),(0x2d6ec,29,51),(29470,32,57),(50120,33,51),(0x26425,33,55),(0x24c6e5,34,35),(0x2a825b,34,36),(62412,34,39),(40454,34,44),(0x161123,34,46),(0xfd4b9,34,52),(0xb33af,35,47),(0x1fcd24,35,49),(0x19c00c,35,54),(0x2b7ea6,35,57),(0x436d7,36,54),(1217,39,58),(5584,40,54),(0x8b46a,43,58),(0x7d2fe,44,46),(0x835de,44,50),(0x34550,44,54),(0x3c388,44,55),(0xd70d8,44,57),(0x43789,45,55),(0x8ebd0,45,57),(0xda914,46,47),(0x7d075,46,49),(0xe5525,46,52),(0x12facd,46,57),(0xd154b,48,55),(0x3fd5b,49,58),(0x345a8,50,53),(58555,50,58),(0xaf4a4,51,54),(37301,51,56),(0x2f314,51,58),(0x680a2,53,57),(0x1b2f28,54,57),(0x19f62,55,56),(47242,56,57),(0x57711,57,57),(0x6dbdf,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(219,![38,6,-27,40,4,-3,-14,0,-5,1,-8,-10,7]),(621,![8,-4,-5,-6,3,29,9,-40,-7,10,-20,18,1]),(2205,![10,9,15,1,-5,-8,1,14,-37,0,9,40,31]),(1184,![26,-35,-30,-5,-17,1,4,6,-3,40,22,-16,4]),(624,![22,16,-12,28,-1,-11,-5,-7,-12,-33,18,-34,40]),(3794,![3,11,28,-16,-21,-23,-4,40,-15,2,16,0,4]),(1357,![40,21,-1,9,3,-16,-23,7,19,12,-30,-12,-24])]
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
theorem conclusion : AffineWireTree.Solves t13657 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13657

namespace W113Vega13.C00.N13660
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13660
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13660.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x240e6f39afcc87e70813a,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x97ade0505f7d0a6403de,0x110101000021,[.raw 2 0x35ddffd 25 0x13902283b0a3a0a38323301270a231a1a0418020e32035515]⟩,⟨2,0x1cc0532ee1ff8af6fc88c,0x110101020001,[.raw 2 0x35ddffd 25 0x13c02283b0a3a0a38323301270a231a1a0418020e32035515]⟩,⟨2,0x153ec0ed07424f29d3950,0x1102110000,[.raw 2 0x3f5f5ff 12 0x134020131012e012d020308]⟩,⟨2,0xd8217f21d14271017ef8,0x1101210000,[.raw 2 0x3f5ddff 14 0x1340201310130012e0223020b0a]⟩,⟨2,0x185277b0be78325a1a040,0x110101010002,[.raw 2 0x35dddff 8 0x13c020131020304]⟩,⟨2,0x3ee8a21d0d8d55ad8e8e,0x120101010001,[.raw 2 0x37dddfd 31 0x13c02143b1e3a0a38143714361e33142e01270a2304181a16020e0a03551b]⟩,⟨2,0x837f3d4554391db8026e,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1340131012e020308012d02]⟩,⟨2,0x26422d58da3f482f6b012,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d0201340131012e020308]⟩,⟨2,0x2a9aa2b27004207ad012,0x1110012000111,[.raw 2 0x15f7fd5 12 0x131012e012d060134020304]⟩,⟨2,0xaa36294196df255906c6,0x110101021100,[.raw 2 0x35ddf5f 8 0x13b020133020004]⟩,⟨2,0x5a3b662412d5263b65c4,0x101101210000,[.raw 2 0x375ddff 14 0x134020b0401310130012e022308]⟩,⟨2,0x56928b7be94f1b91570c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,0x4e85bafe54674a642c94,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1340131012e06012d020304]⟩,⟨2,0x1678e4e0cc01a88ff313a,0x1001010111120,[.raw 2 0x1f7755f 25 0x283b0a3a0a38323301270a231a1a0418020e32035515013902]⟩,⟨2,0x1515682e4369e1114421a,0x1001010110120,[.raw 2 0x1f775df 25 0xa3b0a3a0a38053519330a23041a0418020e1e130139020304]⟩,⟨2,0x88cb9d2fc1071436ef2,0x1001200111001,[.raw 2 0x1f7f57d 14 0x12f02013a01340130012e012d0a]⟩,⟨2,0x16fddacf131a3e8d55246,0x20110101100,[.raw 2 0x3fd775f 14 0x13702013c013a01360131012e0a]⟩,⟨2,0x1763728ffeb4e1361794,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b02013b022204]⟩,⟨2,0x5c3a01c5dacc714781e0,0x1121001010011,[.raw 2 0x177ddf5 14 0x13c013a01360131012e0a013702]⟩,⟨2,0x63504837ce03cee68512,0x1010010201111,[.raw 2 0x1df7f55 14 0x1310130012e0223080134020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13660.length) := [(0xc0b263765445ed06bc4,13,54),(0x26952077b1eb44b895450,14,45),(0xaa864db58694ee239da6,14,46),(0x64e0cb6955124b4232fa4,14,50),(0x4186058880ec8ca3f724,15,44),(0x5b0e971a69d39c20af798,17,46),(0x278708223b601a644a7a2,17,51),(0x1d9d2a9477ca83e927118,18,34),(0x83df8a271600ced9cb38,18,35),(0x21f45c44854c5357ab594,18,46),(0x34f8bbc48b0e466b44bd0,18,51),(0x1fa212959621b87ce924a,18,54),(0x20f876a8146c14460ff6,18,60),(0x16ceb8bf06f1f19e3dffa,20,46),(0x842f30bb88b314e1100a,21,50),(0x17c7e8293979ed9f1794,21,57),(0x86f3a2d16c4850f06100,21,58),(0x13c23a40deeffafc8d254,22,45),(0x43af15fb0c9bcb8b41638,22,46),(0x7ee7feb47d3f9b401768,23,46),(0x74919b1bb57e3d681a04,23,51),(0x61ce1a780920d095413a,23,55),(0xf0b31656ad3b07807e168,24,35),(0x136b04924c83ac754a62,24,38),(0x4671c26a803b3867138e,24,44),(0x1da109234f9b6e47b7ec2,24,45),(0x4d664ff46e933bc9ff682,24,46),(0x14e7d32d63c712ed19dca,24,51),(0x171ca8053b4b802cb8d94,24,58),(0x12517a29ef651f6e4d5dc,25,50),(0x16e3459e877d6cfab620c,25,51),(0x8281c4b500693bfe5a74,25,54),(0xd3e35b5e0ab669db7255c,26,35),(0xb00cf35f543443b59114,26,50),(0xcd13b71c10f40e39bb16,26,51),(0x50cc6c49fd151b67c2c5a,26,58),(0x950fffb3aaaaecfb0918c,27,35),(0xf3e6573860a73ea42bde,27,58),(0x9fd889f398df82f633c38,28,35),(0x2ed6f9177d925eefc2c94,29,46),(0x4a2bf1ffbfff476171622,29,57),(0x33607a5d480f46db915e8,31,59),(0x1497a8db5231b4e76c764,32,44),(0x624f53848c643fb76b7da,32,58),(0xfedeb9c4fcb6874dd680,32,60),(0x1041a35f68c59be377996,33,45),(0x5027511135aa7d3ee1616,33,46),(0x10dbf0cf208fc65cd6234,33,58),(0x1d6b6ca3b585138c9420,35,42),(0xc6479ed6865ae66649a3c,35,47),(0x116b6cfe84eb1051b901,38,55),(0x46fc9fa1bbda5c5b3ad6,38,60),(0x2d84feca4ead0c90e3e8,39,52),(0x15bfe2079616e0ed56d3,39,55),(0x979e1a6a4346fd47a0d,39,60),(0x37d189f87ff0e4bc0008,40,47),(0x1435d47c16209faf5824,40,52),(0x3c28f1049dee9f07cc19,40,54),(0x330bfe4410e46bb606e1,40,60),(0x8e8c7306280652378ff1,42,46),(0x702590eec612afe3a190,42,55),(0x2017a1a68027218ec059,42,57),(0xa364f7bc226cab806a5f,42,58),(0x41ab30510ef98d8f9982,42,60),(0x1329b830bae59cd7a2b27,43,43),(0x27ec668a4c5a9d6f48d51,44,44),(0xab9d9ad1ee087da42dec3,45,48),(0x2fbb1eb8372fb538cf7d6,46,47),(0x96623dd6217126b759853,52,52),(0xbd2a416370a8df1969f34,55,55),(0x7764ad325de1737f6ca3c,56,57)]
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
theorem conclusion : AffineWireTree.Solves t13660 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13660

namespace W113Vega13.C00.N13661
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13661
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13661.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x31cc3,0x110101010021,[.raw 2 0x35dddfd 8 0x139020404013c02]⟩,⟨2,0x431c6,0x110012000111,[.raw 2 0x35f7fd5 29 0x12d02373c0f38053637340f2f3c2e0220041908170416081204116919]⟩,⟨2,72953,0x110101000021,[.raw 2 0x35ddffd 17 0x139021e3c053b1e3301260a210c1a3c0d]⟩,⟨2,0x2dc66,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,22177,0x1110012000111,[.raw 2 0x15f7fd5 12 0x131012e012d060134020304]⟩,⟨2,40486,0x1001010111120,[.raw 2 0x1f7755f 17 0x1e3c053b1e3301260a210c1a3c0d013902]⟩,⟨2,32382,0x110101001120,[.raw 2 0x35ddf5f 12 0x13c013b0139060133020004]⟩,⟨2,44940,0x1001102111000,[.raw 2 0x1f5f57f 29 0x373c0f38053637340f2f3c2e0220041908170416081204116919012d02]⟩,⟨2,7721,0x10101211001,[.raw 2 0x3dddd7d 19 0x13701360134012e022402230400020f013a02]⟩,⟨2,79287,0x120100111100,[.raw 2 0x37df55f 8 0x13b022204012b02]⟩,⟨2,33704,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b02013b022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13661.length) := [(2726,0,0),(6097,0,1),(6626,0,2),(5002,0,3),(6209,0,4),(5882,0,5),(6064,0,6),(6938,0,7),(5897,0,8),(6109,0,9),(6719,0,10),(6876,0,11),(6490,0,12),(3253,1,1),(5989,1,2),(6625,1,3),(6004,1,4),(6348,1,5),(6270,1,6),(5923,1,7),(6332,1,8),(6150,1,9),(5752,1,10),(5933,1,11),(6139,1,12),(2678,2,2),(6568,2,3),(5977,2,4),(6355,2,5),(6273,2,6),(6260,2,7),(6305,2,8),(6539,2,9),(6241,2,10),(5596,2,11),(6208,2,12),(2844,3,3),(6031,3,4),(6257,3,5),(6271,3,6),(6038,3,7),(6231,3,8),(6129,3,9),(5865,3,10),(6609,3,11),(6150,3,12),(0x2e39ff,3,34),(3286,4,4),(6129,4,5),(6099,4,6),(6507,4,7),(6096,4,8),(6268,4,9),(6410,4,10),(6268,4,11),(5859,4,12),(3128,5,5),(6202,5,6),(5857,5,7),(6251,5,8),(6211,5,9),(6000,5,10),(6224,5,11),(6060,5,12),(3116,6,6),(5925,6,7),(6237,6,8),(6223,6,9),(6084,6,10),(6207,6,11),(6146,6,12),(3453,7,7),(5879,7,8),(5823,7,9),(6709,7,10),(6292,7,11),(6408,7,12),(3127,8,8),(6246,8,9),(6016,8,10),(6246,8,11),(6095,8,12),(3078,9,9),(6032,9,10),(6301,9,11),(6005,9,12),(3308,10,10),(6255,10,11),(6363,10,12),(2869,11,11),(6120,11,12),(29775,11,14),(0x682a79,11,34),(0x2459db,11,45),(0xc2082,11,51),(0x274710,11,53),(0x24ccb3,11,54),(0x140619,11,56),(3381,12,12),(37179,14,51),(0x1ac34,14,55),(0x52760,14,58),(0x89bbe,17,35),(0x41064,17,46),(0x8d8b5,18,34),(75309,18,46),(36768,19,46),(0x24c54,22,35),(0x2bd22,22,55),(430,24,35),(0xdfce0,26,35),(50152,27,46),(0x514b3,28,46),(0x37238,30,46),(0x4aa21,31,46),(0x4cff7a,34,36),(36781,34,40),(0xb4c3b,34,44),(0x250864,34,52),(0xc4a84,34,55),(0xd5df8,34,58),(0x1e26d8,35,47),(0x2192e,35,51),(54654,35,52),(0x101cac,35,54),(0x7cc3a,35,56),(0x5f140,35,59),(0x257b50,35,60),(76917,36,50),(0x6bf76,36,54),(39075,40,54),(2529,40,59),(0x7e897,44,46),(86904,44,50),(0x2035ca,44,57),(7583,44,59),(0x991af,45,45),(0x199d92,45,55),(0x14a288,46,47),(0x39fba,46,52),(0x1ea30,46,56),(11969,46,57),(0x97f5f,46,58),(0x41250,47,50),(0xb39c2,47,51),(0x7d4f0,47,57),(0x5f473,48,55),(0x186888,49,50),(0xae88d,51,53),(0x92b14,51,54),(0x1e2b7,51,57),(39659,51,58),(0x58f4b,51,59),(0x23c19,52,52),(0x21c38f,54,57),(0x3c573,55,55),(0x92fc9,55,56),(0xca670,55,58),(0x46569,55,59),(0x90a3a,56,57),(59339,57,58),(0x89f5a,57,59),(10444,57,60),(0x7b48a,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(93,![18,24,7,33,40,-7,-11,7,-7,-35,-18,8,-30]),(11415,![2,-4,-1,-3,3,0,0,2,0,1,2,0,-3]),(23,![18,-40,-11,-30,35,1,1,20,1,10,16,2,-27]),(828,![36,1,-2,7,-10,-19,-14,37,-19,-17,31,0,40]),(1007,![0,40,35,26,-17,-18,-16,-2,-18,-27,5,17,31]),(1050,![17,-5,29,6,40,3,-1,-15,3,-27,-23,11,-33]),(208,![40,-3,-19,32,1,-1,-3,2,-1,-3,3,-20,4])]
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
theorem conclusion : AffineWireTree.Solves t13661 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13661

namespace W113Vega13.C00.N13662
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13662
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13662.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x27c7fac4416157e,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x90308211f8345d0,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,0x2a1f1797a6c4c86,0x110101011120,[.raw 2 0x35ddd5f 14 0x13a01360130012e012c0a013b02]⟩,⟨2,0x56e0969920af2ec,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013b02]⟩,⟨2,0x6e72a51d761b44e,0x1001010111120,[.raw 2 0x1f7755f 25 0xa3a053805360a33052e052d0220041a041814031415013902]⟩,⟨2,0xd4652df999711f8,0x110012000111,[.raw 2 0x35f7fd5 23 0x12d020a3b05380f340f2e02190218021604111e031913]⟩,⟨2,0x11ee724fb04a044,0x110101211000,[.raw 2 0x35ddd7f 31 0x1e3914370f3605341933142e142c012814230a220c201e0b3c03461b013102]⟩,⟨2,0x1532614d55c5d38,0x1001010200111,[.raw 2 0x1f77fd5 31 0x131021e3914370f3605341933142e142c012814230a220c201e0b3c03461b]⟩,⟨2,0x69be9b1e371b1c2,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x28762b11a335e4a,0x1001102111000,[.raw 2 0x1f5f57f 23 0xa3b05380f340f2e02190218021604111e031913012d02]⟩,⟨2,0xacee2eeed3d53c,0x1110010201111,[.raw 2 0x15f7f55 12 0x12d0222020c020308013402]⟩,⟨2,0x17e06e2847b4032,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x12191ff164ebd74,0x10101211001,[.raw 2 0x3dddd7d 21 0x13701360134022f012e022d022402230211013a02]⟩,⟨2,0x3be07c5998e411e,0x1121001010011,[.raw 2 0x177ddf5 14 0x13b013a01360135012e0a013702]⟩,⟨2,0x3d17449eda2f60c,0x10101011021,[.raw 2 0x3dddd7d 8 0x136022404013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13662.length) := [(0x368766775533b620,3,15),(0x1d783b90bf4ce2438,3,34),(0x1ce754f148988a54,3,35),(0x1e1c7e1b36c40cc,3,45),(0x22fcb966b7c6fdee,3,48),(0x67177ea6ae85d048,3,51),(0x606fa3c0d8c1bce2,3,53),(0xff215246b1feed16,3,54),(0xb138e2d11df102,9,51),(0x2c541b3bd619ed00,11,35),(0x1195836ca1bb5d9a,11,53),(0x2576251f7d96a138,11,54),(0x4b530ca3629c0f76,11,56),(0x1c69620596f3a92,13,50),(0x27ece9c6919c15fc,13,59),(0x1554771277627144,14,45),(0x28c11df205a23a6,14,50),(0x1d08ef55578a3a7e,14,51),(0x1600efd7119400c2,14,55),(0x275790e0004657e,15,55),(0x63e73a67c1edf9a,16,55),(0x15866153ac77ae64,17,34),(0x12b0384c98b647d6,17,46),(0x1671e30bf1a43388,18,34),(0x2b777898d000c60,21,46),(0x236c45b23c5b73e,22,45),(0x3ae10c5aea74802,22,46),(0x56186374bbeb53a,22,55),(0x153e52d710b6eb34,22,59),(0xa0948b88a2d4210,23,34),(0xc4335ff755d14b2,23,46),(0x3fc78a88ae5c8,24,40),(0x2be457902768e2e,24,46),(0x12b854477e333198,24,50),(0x1690d3de1995fa2,24,53),(0x451ac70b1260cc02,24,59),(0x30f7586f70e9448,25,55),(0x156d0d4d00ef22e8,26,46),(0x36d233d020acd14,26,55),(0x11089874089783fc,29,35),(0x186c2b8f3eb900fa,29,46),(0x81a247b5ca4f4c,31,54),(0x94b23627ec8c49c,33,46),(0xa879106be00581c8,34,44),(0x2272d6c36cbbc416,35,47),(0x26c1a5ba8be84170,35,57),(0x2167cf293f6bae16,35,58),(0x3be51a008d6d69b,38,46),(0x1fb2ca20a80f8a6,40,54),(0x13bb0b61c271c48,40,59),(0x4d4647894d7b2d5,43,50),(0x3da4aeab7976f821,44,54),(0x3b97929e4dce8fe1,45,55),(0x234377be20a840a,45,58),(0x2a73d323cc18e97e,46,47),(0x100a74a329efcbf7,46,54),(0x312772bbbf6e09a6,47,51),(0xf8fd8d26ba98b60,47,53),(0xdcfb099f33258d2,48,48),(0xfa46a8bdb4dd499,50,50),(0x8bdb843fda2893c,50,52),(0x52526e6a9a8d75fd,50,53),(0x3a6553a9c7152877,51,54),(0x18fdd5956478a3fd,51,55),(0x8510e1e8fb7a55b,51,57),(0x34b6beb96dcdf093,52,52),(0x23453b8d6aae857b,53,59),(0x235bca295d905ba3,54,57),(0x4ffbf33d7deab79a,54,59),(0x421ab10f60a54ecf,55,55),(0x36b7dd4dfd683be,55,59),(0x2df14f4dbdadea6b,56,57),(0x8ec838ffb689a80,56,58),(0x26bae0bbc1bd9199,57,57),(0x9fea8a075402a79,57,58),(0x2fbb3addea9cbe70,58,58),(0x3f4e18a89cba3809,59,59)]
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
theorem conclusion : AffineWireTree.Solves t13662 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13662

namespace W113Vega13.C00.N13668
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13668
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13668.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x37cb6f2c9fbda17ecee6,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13b0139012f06013202]⟩,⟨2,0x1ea19410f136518ac46c,0x110201000110,[.raw 2 0x35fdfd7 8 0x13802012f020704]⟩,⟨2,0x49da13fdd9d3cc908404,0x110101000120,[.raw 2 0x35ddfdf 12 0x138020133012f012d020308]⟩,⟨2,0x15511e2fdbc26590423e,0x1001010200110,[.raw 2 0x1f77fd7 16 0x1390201320130012f012e012c02230c]⟩,⟨2,0x504d06a8814a9c495c,0x1002010100110,[.raw 2 0x1ff77d7 10 0x13902013b0132012f06]⟩,⟨2,0x342c499ce6d01868875a,0x1001010100210,[.raw 2 0x1f777f7 8 0x139020135020304]⟩,⟨2,0x11c2086e71d1c3b7f214,0x110101021100,[.raw 2 0x35ddf5f 10 0x13b020133012f012d06]⟩,⟨2,0x8290af4768c3b56f9cc,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013802]⟩,⟨2,0x997bc3aa5150cd141de,0x1102111000,[.raw 2 0x3f5f57f 10 0x134020304012d020c04]⟩,⟨2,0x827e6f108ac4463d306,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13b0139012f06012d02]⟩,⟨2,0x7e675bc9a44c58b9d62,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xab8d83d79a43af9ec1e,0x112101011001,[.raw 2 0x35ddd7d 10 0x13b0132012f06013902]⟩,⟨2,0x538042ba2b470399572,0x120100111100,[.raw 2 0x37df55f 8 0x13b022204012b02]⟩,⟨2,0x72dcac386c01f49070e,0x110012000111,[.raw 2 0x35f7fd5 15 0x12d0201370134012f012e0206020b]⟩,⟨2,0x125da139a4a4766da2d0,0x112011000011,[.raw 2 0x35f5ff5 10 0x13202013b0139012f06]⟩,⟨2,0xc5ed395d8108dd9e23e,0x1112010001111,[.raw 2 0x15f7f55 6 0x13a02013402]⟩,⟨2,0x26ff8daf62adec9adb8,0x101101210001,[.raw 2 0x375ddfd 16 0x132012f012c0601390130012e022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13668.length) := [(0x1a141cdfc01e31799278,3,24),(0x713e3e98fb8a5f44f734,13,35),(0x410a8707b292bcb58c78,13,46),(0xbf89e5708b33822125ec,13,50),(0x15b0bd68b67892133e1f0,14,34),(0x63c78837626fbe8e3304,14,46),(0x7470db607492a3cc79c,14,47),(0x126e76f314236c926bf0,15,35),(0xf12e67a0e9c700961412,16,59),(0xb006c74d4286bad4845c,17,34),(0x47e4465baec9af795180,17,46),(0x54f2d835db2ecbd0cf48,18,35),(0x48ddfeaae16caefb1784,18,53),(0x14ef250957df8228c76,21,54),(0x43bc3dc021db28e2d358,22,48),(0x4a61072f3b6a7c3ebd8c,22,54),(0x2042197a76f3a542620,22,56),(0x18e9d20ca0d6db93eb10,23,34),(0x819c938cd6a8f685fa84,23,46),(0x1c95b2b6348bd02a557a,23,54),(0x2f2e130392da392ad644,24,36),(0x37e454e755f91185fd5a,24,47),(0x847ada834d9bcf49f64,24,54),(0x2345ae4672543aafd5ee,25,46),(0x24ccd7d3449988e10f4c,26,26),(0xa53c19dec573c0638b74,26,34),(0x208fc93d87596283495c,26,35),(0x59785fa05cb1080a89de,26,46),(0x66417915e155fc5068a,26,47),(0x58c86728f975c65f7d0,26,54),(0xca42910f81c8a73563e,26,58),(0x3099cb0214a44ca764e8,27,34),(0x5143a1240add4574afa4,27,54),(0x1004dee82d6bfcc0eefc,28,34),(0x332e291904712843d924,28,46),(0x1ac60764e87ee18a0198,29,35),(0x8a8231c933e6db26af18,31,34),(0x1e3df6b6f049b6904558,31,46),(0x2a35627ac58d0b30072e,31,53),(0x10887c4c2004029df669c,32,34),(0x532ed37dab71316a36fc,32,48),(0xad46f86d4b5fe1061bc,33,34),(0x587d6edacf0eacf27840,33,46),(0xf04900c5cb2138671e,34,38),(0x39ae8d46764cb4ec2ec0,35,40),(0xaf16f34eddde77bf04aa,35,58),(0x91e8a7869c064a90a700,36,53),(0x94b986c8a4df17c45a16,36,59),(0x817c6c7adfe9bc9b6f7,38,46),(0xa0ba16a3081f9d893f5,38,47),(0x6927f7b8b0df629eaab,38,48),(0x772755d5211faea0b,40,40),(0x16a79c449f7064cc582,40,47),(0xdbbe3318fbca3012741,40,48),(0x211789189adea13b4fd,40,50),(0xd5e6f4e743954005dd1,40,52),(0x75f9d632f1cf65fe59d,40,54),(0x317a38d8a45ad3ace5,42,48),(0x28ff5e022cede79e00cc,43,43),(0xfab9fb88da1cbaf9dd8d,43,50),(0x5257aa3b1cbbc390f7ab,45,47),(0x17e2f3b697686066f94a,47,58),(0x43f449ab54dd5c5b3176,48,48),(0x4809f7ac206eedfc47d5,48,52),(0xb01ef02e736c40e374d0,48,53),(0x3a9aab9d471226640e1d,48,54),(0x8ac64201ddca36f91267,50,51),(0x6f9a9fa9043e058eb00d,50,52),(0x3147f3ccf4ca6f6ea78b,50,53),(0x10f04ced2e509756918cd,52,52),(0x3382f4e3430368aa72e6,52,54),(0x89657f4a13b08ea4e501,53,54),(0x103eb0a402152f3a83fd5,55,57),(0xbe36839f1a500b459461,56,56),(0x5ff1848c53657ff3c3b2,57,57)]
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
theorem conclusion : AffineWireTree.Solves t13668 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13668

namespace W113Vega13.C00.N13670
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13670
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13670.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0x11d6febe6dfe3b6045e7f86,0x1001010200110,[.raw 2 0x1f77fd7 16 0x1390201320130012f012e012c02230c]⟩,⟨2,0x2eed189c41997fb3019c374,0x1001010111200,[.raw 2 0x1f7757f 8 0x13c020138020004]⟩,⟨2,0x35a2a27f7c5b36520b97c36,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13c0138012f06013202]⟩,⟨2,0x18a53f6c7a3584d430d0c5a,0x1001010100210,[.raw 2 0x1f777f7 8 0x139020135020304]⟩,⟨2,0xae35efeda649aca1861f3e,0x1001010200111,[.raw 2 0x1f77fd5 21 0x13102013401320130022e012c0223022202030211]⟩,⟨2,0x13c54a28f16e780c982c51e,0x1001010110201,[.raw 2 0x1f775fd 12 0x13c013b0135060138020304]⟩,⟨2,0x1933fc0a8257828ef5f199e,0x110101010201,[.raw 2 0x35dddfd 6 0x13502013702]⟩,⟨2,0x14333f7efded7cdbc571162,0x1001200111100,[.raw 2 0x1f7f55f 12 0x13c0138012f060132022404]⟩,⟨2,0x2643b9d07cfcf01e7937942,0x110201000110,[.raw 2 0x35fdfd7 8 0x13802012f020704]⟩,⟨2,0x3ca58a4993e79992918e80,0x110101000210,[.raw 2 0x35ddff7 8 0x13802013c020004]⟩,⟨2,0x73d38b162ce276a4963c18,0x1002010111100,[.raw 2 0x1ff755f 10 0x13c0201380132012f06]⟩,⟨2,0x6707499c6bd2413d12fb8,0x110101020101,[.raw 2 0x35ddfdd 8 0x135020133020304]⟩,⟨2,0x13d80cbc7cf0799549f6afa,0x1112010001111,[.raw 2 0x15f7f55 6 0x13a02013402]⟩,⟨2,0x2349eac6598bedd29030aac,0x2001010100110,[.raw 2 0x3f777d7 8 0x13902012e020004]⟩,⟨2,0x6cd980bed3e3f6ebb3fc82e,0x1001010100021,[.raw 2 0x1f777fd 23 0x13b02053c053805370533052e04210220021f021d0f13]⟩,⟨2,0x3c39afdb3f52b2da469b4a,0x110101001120,[.raw 2 0x35ddf5f 10 0x138020304013b020404]⟩,⟨2,0xc05c058d51da6c6207cae0,0x1001010101021,[.raw 2 0x1f7777d 21 0x13b0203040f3805350a33042102200218020d140f]⟩,⟨2,0x733713d5599c146d96b8c2,0x1001010110021,[.raw 2 0x1f775fd 10 0x13b0204040138020304]⟩,⟨2,0x4ecfd92ebb70e2c9ab9768,0x1102111000,[.raw 2 0x3f5f57f 12 0x1340203040131012e012d06]⟩,⟨2,0x8013e0f51817abf12542fa,0x1101210000,[.raw 2 0x3f5ddff 23 0x134020a3b053a0536052e14230421021f0216020f0f13]⟩,⟨2,0x5e465ebfc86943fa776a76,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13c0138012f06012d02]⟩,⟨2,0x37d63e00fcf4d47eec636a,0x1001102111000,[.raw 2 0x1f5f57f 15 0x1370134012f012e0206020b012d02]⟩,⟨2,0x1d5076fd13cdebd02cdd34a,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x4db8282f6962341097d3f14,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13c022404013202]⟩,⟨2,0x5c4a833d3d8ed1730109c8,0x1010010200111,[.raw 2 0x1df7fd5 20 0x13b013901350130012e02230c0134020b020306]⟩,⟨2,0x100cca36dd3861ed2a6a37e,0x110012000111,[.raw 2 0x35f7fd5 15 0x12d0201370134012f012e0206020b]⟩,⟨2,0x114d6ad3ba304523e5c2e8,0x1110012000111,[.raw 2 0x15f7fd5 12 0x131012e012d060134020304]⟩,⟨2,0x140e3981cf1af9c75b589f8,0x110101210000,[.raw 2 0x35dddff 14 0x134012e012d0222080137020004]⟩,⟨2,0x10df44be6dcdd404369fbf6,0x110101200011,[.raw 2 0x35ddff5 21 0x193b0a38052e052d0a2402210420041c0f11013c02]⟩,⟨2,0x1e2405cc056b973b6fcd5be,0x111021000011,[.raw 2 0x357dff5 8 0x13202013c022404]⟩,⟨2,0x18650be73b559cb41d46272,0x111201000011,[.raw 2 0x357dff5 12 0x1380132012f06013c022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13670.length) := [(0xb66ff9b3e36f72a1354c34,3,38),(0x68a74abdac41cfd45efb2f8,13,46),(0xe6ccd2d065b69bedbb2e44c,13,59),(0xa6869322004c2d8bef216c4,14,35),(0x703168b6761d0246334ad7e,14,45),(0x305e389d6cb9c4f573b4eb6,14,50),(0x7848eec54ab7704e0d6b132,15,47),(0xc6be19ab5f97aedd7a5981a,16,60),(0x4147b9d9be695a27cd4fd38,17,54),(0x171762947e95a3a657c23fa,18,53),(0x2a87db5e49614b5e95c68e2,18,58),(0x824021343004d3ccc4ed74,18,60),(0x192f9f409a5e21e6a9db7a4,19,60),(0x4ed6e55e9acd7e9c775e1fa,21,48),(0x3146e4342aa12116ee27a10,21,59),(0x487156a63cf91573bf6d292,22,54),(0x24b18c260e62d28a0fa860a,22,59),(0x325e4e33c9d2456800d2c9c,23,46),(0x661bb661a72f9c18591e4,23,48),(0x79e561c316a27b57446d658,24,24),(0x2a3b32d334a769dbd076b54,24,32),(0x2a76decf870592e01e12ee0,24,52),(0x20a0dfcc346ade90b115e38,25,29),(0x3931173083898eee4e7f050,25,47),(0xff9010a737278d6e8dd6a8,25,58),(0xfd1825edda6601112b3218,26,26),(0x8f858ed8c337b2073280fbc,26,46),(0xbe726c486fa66f03643d518,26,47),(0x572f0abb8ddb57085fbd56e,27,46),(0x1cef4088d543fa920984ff6,28,54),(0x29a2e814e47fb0ef408030a,29,51),(0x7dd4ad6c1c11deb09d57f78,31,48),(0x1506dd7f4d2c7904b477456,31,53),(0x552ae0073a54b16b7d866d8,31,54),(0xc98fc36e70b2735bed30cb2,32,48),(0xd7285e43e4cfc428797259e,32,54),(0x23d6d026219e011c4440f18e,33,46),(0x2920799921771089c51ef2e,33,54),(0x3e04952c5106f7d3c718d28,35,38),(0xc8f49ff80ce0b643ed04ac,35,39),(0x2e180fb1af6c998d825e5ee,35,40),(0x399bdb4d69e8594ab55ebbd,38,46),(0x9ff1d7d67e0d8675d0aab1,38,48),(0x1385f94bb1d19088d49d3a,38,52),(0x2fa721659a10cb4babded1d,38,59),(0x1219aade29de0479ac609a1,39,56),(0x5185466790727b8bf3c8ae,39,57),(0x4548100d895b81d10203a0,39,60),(0xa30d27aedb02f40047274,40,40),(0x27a275208170514668a3ab,40,43),(0x534125b75c206715ac6dd6,40,48),(0x18006b3881424ddda4caab4,40,52),(0x91c93c7393c597611ae886,40,53),(0x2274cc03156f3bfe219d3c,41,46),(0x7ab1f93da5a2bb0c87cbc,41,59),(0x785d34a2e5df3d2720ddfd,42,54),(0xb36d203b83acc7148c1ed33,48,48),(0x11e841f20f22f9bbc007127f,48,54),(0xdcb4a2dd11c38c99b8c1951,50,50),(0x1840aa98db52e9c37c7d170e,52,52),(0x39ea7457c9704759af2abff,53,54)]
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
theorem conclusion : AffineWireTree.Solves t13670 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13670

namespace W113Vega13.C00.N13671
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13671
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13671.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x6da9cca640db72e74,0x110101010021,[.raw 2 0x35dddfd 8 0x13c020404013702]⟩,⟨2,0x4dbe8bfe31d32bcc4,0x110101011021,[.raw 2 0x35ddd7d 10 0x13c0204020306013902]⟩,⟨2,0x7f097df6a30b92068,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x3e9bdc3c7604837d8,0x110101000120,[.raw 2 0x35ddfdf 10 0x13802013b0204020306]⟩,⟨2,0x14d67008c563313ba0,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013c02]⟩,⟨2,0xb60e0d7322e03cb46,0x1001010100120,[.raw 2 0x1f777df 10 0x13902013c0204020306]⟩,⟨2,0x18b1020524f497edc,0x1001010200110,[.raw 2 0x1f77fd7 31 0x139020a3c0f3b05340530052f052c02280a2428230a22102108200a03371b]⟩,⟨2,0x568f1433b4dee3902,0x1001010101120,[.raw 2 0x1f7775f 8 0x13702013c020404]⟩,⟨2,0x4831a99d886092992,0x1112010001111,[.raw 2 0x15f7f55 6 0x13a02013402]⟩,⟨2,0x39c992534810bfb44,0x110101020101,[.raw 2 0x35ddfdd 8 0x135020133020304]⟩,⟨2,0x5e2b03fdffa5fb4be,0x110012000111,[.raw 2 0x35f7fd5 15 0x12d0201370134012f012e0206020b]⟩,⟨2,0x22261848786d9986a,0x110101210100,[.raw 2 0x35ddddf 23 0x5381e3505341933012a0a231420020f3c11013b020304]⟩,⟨2,0x240eeca0a7b2bbc90,0x1102111000,[.raw 2 0x3f5f57f 12 0x1340203040131012e012d06]⟩,⟨2,0x716b779740004dcde,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x8fe45b9ade222b77c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13671.length) := [(0x572693d853017d8f14,3,15),(0x10b4ef3b315090f7d8,3,22),(0x6ec49038d436eb80,10,40),(0x4f644767553e82c56c,11,26),(0x32e0ec9a59a0e18bd0,11,29),(0xe757f14aeb107e3c,11,33),(0x10ae1cee3a1803258,13,13),(0x3d36d95f6b7ce66e2,13,46),(0xb7735622a415e676e,13,47),(0x131c00052c373d29de,13,50),(0x15efeeee9a87312b76,13,59),(0x1cfda9795bc1c8d4,14,40),(0x17affd34d546002de,14,45),(0x18f6bb0d10cb3031e,14,46),(0x5b22515c4af0fd14a,14,48),(0x3344887a8ded7fd690,14,51),(0x40179e1ba2b7317e94,14,54),(0x2fe09af9b0389f1ef0,17,35),(0x183d204caab33ef29a,17,46),(0x20d62e0c94dbaabf80,18,35),(0x63f71c9a3e10d5c04,21,50),(0x71b8a5e2ab4f5dc50,22,24),(0x5f6dc18203ef17ab34,22,35),(0x28906a912b879126,22,40),(0x2e9405f43d8adbe460,22,45),(0xe513aa6eaddb3db6c,22,46),(0x13d1808a18a8df6ca8,22,48),(0x537d7ac43ef4bc08c,22,50),(0x2b5ab34c8d4a7f4678,22,54),(0xefafd8b96211f889a,23,46),(0x4a476de3a783ff10c,24,40),(0x19a2c629533e68e9de,24,46),(0x1cd8cefd128b324b82,24,54),(0x4b945bfe53a9665d6e,24,57),(0x215dfb3806778b3334,24,59),(0x29b6cdda896fd86cc,26,35),(0x1faa20a84a168f317e,26,46),(0x1de48b62f7b9e349b8,28,35),(0x1ed938d67e0d3682aa,29,46),(0x953dddb19ef4d0ac,29,52),(0x1afe3139dd7d37ea40,29,60),(0x7ad3143a22b99d5bc,31,57),(0x1561dfcf9dbc19dc5c,32,48),(0x35b4076c8dbcae40be,32,54),(0x174cc8138d934f0c26,32,56),(0x3a16538d0bb14172e,33,45),(0x195e0c9b2d3c8c0838,33,46),(0x4bc27d482d80b5e6a,33,53),(0x63f7e967f470722ec,33,54),(0x7372689fe03e1e0c00,34,52),(0x1a2cb3f486ae6bce,35,39),(0xd08c9ff53858eea,35,40),(0x375362973fcff8dd6,35,42),(0x36ef0d60d7116bb12,38,46),(0x172b234c6a2476c4c,38,48),(0x360414ae889a0ea3e,38,50),(0x1569d23c27d4436a7,40,50),(0x1d69055c4d73f6641,40,53),(0x31007ac12345b47a,40,58),(0x3631601fb09d1f1816,43,43),(0x6198aaa3099eba807,43,50),(0x78840fa6ea7f54b9c,45,48),(0xcaea9de35aa920b8,46,47),(0x308e4e602695236b16,47,51),(0x4a59ec672f6f08872,48,48),(0x1894473a34b65434d6,48,56),(0xfbb52baad0641c770,50,52),(0x2cd372c51d0800eca6,51,52),(0xb30229c2a9e118222,51,59),(0x3beea0b3520d62758b,52,52),(0x4cd67ba140c52fd91,52,57),(0x46ba695c48e8ea7ed,52,59),(0x7f75959be3298cca2,53,53),(0x3d9da40254b7f7c44c,53,60),(0x3669e67c0d86228a21,54,56),(0xded263a343c7053d9,55,55)]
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
theorem conclusion : AffineWireTree.Solves t13671 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13671

namespace W113Vega13.C00.N13672
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13672
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13672.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x1be4980ff50c0938,0x110101211001,[.raw 2 0x35ddd7d 29 0x1e3a0a2e0f2d02281e2332221421041f061c0616061202104b19013902]⟩,⟨2,0xa06124e37b59bf2e,0x1000120111100,[.raw 2 0x1fdf55f 25 0xf3a0a3605300f2e052d021f081a06180216020f1e15013202]⟩,⟨2,0xb6855d0ee85ba6c,0x1001010200111,[.raw 2 0x1f77fd5 32 0x1310201873a32336e326e2e022832237822142140201e1c1e1001dc0302d919]⟩,⟨2,0x40a5a383ea600ab2,0x110101000120,[.raw 2 0x35ddfdf 12 0x138020133012f012d020308]⟩,⟨2,0x30e8c265e04e4c3e,0x110101211000,[.raw 2 0x35ddd7f 32 0x1873a32336e326e2e022832237822142140201e1c1e1001dc0302d919013102]⟩,⟨2,0x2d5becd7f6a4984,0x1001210111000,[.raw 2 0x1f7757f 37 0x373a05371e3650336e321e30502f3c2e01280a224018081001a00301d71b0138012f012d06]⟩,⟨2,0x9e546a8d6d05e3a,0x110101020101,[.raw 2 0x35ddfdd 8 0x135020133020304]⟩,⟨2,0x11ff437c98cd7b1a,0x1001010201110,[.raw 2 0x1f77f57 38 0x1370204a63a02c53501e12e03c22d042a0429112801c82308cc2250215a1d5a165a1207cf1b]⟩,⟨2,0x34d0e30a35aaeef4,0x1001010201111,[.raw 2 0x1f77f55 31 0x137012f012d062d3a19380a320a2e012832231e2204200c1d0c0f040e4b17]⟩,⟨2,0x186cb74cebe901f8,0x1001010111021,[.raw 2 0x1f7757d 12 0x133012f012d020308013802]⟩,⟨2,0x1c5b999936e771d2,0x1102110000,[.raw 2 0x3f5f5ff 12 0x134020137012f012e022d08]⟩,⟨2,0x62ae56dc98cd1ec,0x1102111000,[.raw 2 0x3f5f57f 12 0x1340203040131012e012d06]⟩,⟨2,0x2fd7e0de1ad5b138,0x100101210000,[.raw 2 0x37dddff 24 0x13a020b04012a01290128012701261421141a461601af11]⟩,⟨2,0x3d1d3a51f1e1160,0x1001120111000,[.raw 2 0x1f5f57f 33 0x373a05371e3650336e321e30502f3c2e01280a224018081001a00301d71b012d02]⟩,⟨2,0x778b8cfc6724018,0x1000102111100,[.raw 2 0x1fdf55f 27 0x143a0f3705360a35052f0a2e0221021a0216040e14030f17013202]⟩,⟨2,0x2a3fefb1d9b733e0,0x2001010100110,[.raw 2 0x3f777d7 10 0x13902012f012e012d06]⟩,⟨2,0x6260a8b8433b7d2,0x1010010201110,[.raw 2 0x1df7f57 16 0x1390130012e0223080132012f012c06]⟩,⟨2,0x2dfb4ad713c9934,0x1001102111000,[.raw 2 0x1f5f57f 27 0x53a0f370f34052f0f2e052b022102170216021202111e17012d02]⟩,⟨2,0x37b56f957fd79efa,0x111021000011,[.raw 2 0x357dff5 25 0x132020f3a0a3605300f2e052d021f081a06180216020f1e15]⟩,⟨2,0x127db4e5df932758,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x151d139339f9d5ba,0x1011012001111,[.raw 2 0x1d77f55 21 0x53a052b022102180216040e14030a0f013a020b04]⟩,⟨2,0x36c7890f23c1d0b4,0x111201000011,[.raw 2 0x357dff5 29 0x1380132012f060f3a0a3605300f2e052d021f081a06180216020f1e15]⟩,⟨2,0x12937761dfec5184,0x111012000011,[.raw 2 0x3577ff5 27 0x13202143a0f3705360a35052f0a2e0221021a0216040e14030f17]⟩,⟨2,0x5c015efbc6fbedc,0x1001010121010,[.raw 2 0x1f77777 8 0x133020304013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13672.length) := [(0x532dd1ecaeab3748,3,38),(0x51a9e04d26014b5a,13,46),(0xa1558402ce9701f2,13,47),(0xe2ed00ca8094f68,14,29),(0x6846dafd01f1e91e,14,45),(0x1d59d5e47284f6fe,14,50),(0x32aa5a6f86612eb6,14,51),(0x10d0c4848e947bfaa,15,46),(0xd59136d4e1018804,15,48),(0x2fbe34fe85d792a8,15,56),(0x51d89b0394bafe68,16,24),(0x770998bae35d2246,16,53),(0x21e02c1061da79ac,17,46),(0x3a213d6af77bb376,17,51),(0x717e0511682732f0,18,29),(0x242c5f9b0b47a31e,18,53),(0x10df599101b2f0d32,22,48),(0x3a29507e7cb3cc8a,22,56),(0xd59136d4e1018804,22,58),(0x1152f52f82be15c88,24,47),(0xc8c02bcdc24cc008,24,48),(0xa6846970b91ac444,24,54),(0x2b37bbf38fe708c4e,24,58),(0xa243acde78c6fba8,25,46),(0x8db3a7bb5fb01e40,26,26),(0x1cfc4382721737d30,26,34),(0x170169047ccc411ee,26,46),(0x719babb857cd316a,26,47),(0x7497a0201665bd5e,26,51),(0x1d6d4fbfd61f5c14,26,54),(0x23b4c1d41a710510,26,57),(0x11cfaedff757992a,27,48),(0x1c4f6447bb465898,27,50),(0x18326a87988c6520,28,48),(0x399ed3c505e4d3f4,29,31),(0x37271a408b51fcd6,29,54),(0xcbe6ad01052c97d0,29,55),(0x10f92ea106aba9b6,29,56),(0x1e6e8138c3bed3acc,29,58),(0x2a09207b3a7956fe,31,53),(0x1696f19cc38c97758,32,34),(0xed4dc69b47ac2170,32,46),(0x24ec1ed5a35cee8e,32,47),(0x10fa3cd6cdb6866d0,32,54),(0x1844335bafb61b3e,32,56),(0x15992bee8874c5e7a,32,58),(0x1b781b4808291994,33,33),(0x7f51e41bb282be90,33,34),(0x9935f4b27c540f5e,33,46),(0x37aa2303e71504c4,33,48),(0x8acdda486cd8e4aa,33,56),(0x2c645b34b15015a,35,39),(0x5bcb1505f2f34bd2,35,40),(0xbbeeb77f0afd521,38,46),(0x695a7961ebebc9b,38,48),(0x5c3c197fb40872d,40,46),(0x9aecbefa10d2b44,40,50),(0x1fed3727dd9a764,40,53),(0x723e0da97f718c8,42,53),(0x1864e1ad2c2815724,47,53),(0xa1868ed873e68a95,50,50),(0xb193ac1bc8e02d3,50,52),(0xffdc49c85cb3e732,50,58),(0xb23c7956e9cde70b,53,58),(0x1e9551c30248d4f7c,57,57)]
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
theorem conclusion : AffineWireTree.Solves t13672 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13672

namespace W113Vega13.C00.N13673
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13673
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13673.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4845bef1e42e27bd012,0x110101010021,[.raw 2 0x35dddfd 12 0x23901380133013108013702]⟩,⟨2,0x220665291dbaf825ea2,0x1001102111000,[.raw 2 0x1f5f57f 15 0x1370134012f012e0206020b012d02]⟩,⟨2,0xea2ffed37fb9ba4046,0x1001010100112,[.raw 2 0x1f777d7 6 0x13102013902]⟩,⟨2,0x36e88db868cf105640,0x1001010102110,[.raw 2 0x1f777d7 6 0x13702013902]⟩,⟨2,0x390bbd31a09bca89e76,0x1001010101120,[.raw 2 0x1f7775f 12 0x13702023901380133013108]⟩,⟨2,0x418132ea4ec812753c,0x1001010120110,[.raw 2 0x1f777d7 19 0xa3805350f330a23041a0418020e140f013902]⟩,⟨2,0x23d5ca5c58b947d922,0x1001010200111,[.raw 2 0x1f77fd5 25 0x13102193905370f3405330532142e14231e220420061e2d15]⟩,⟨2,0xb3dd99ca88e2a7c7d4,0x110012000111,[.raw 2 0x35f7fd5 15 0x12d0201370134012f012e0206020b]⟩,⟨2,0xcaccd9b2ce66728374,0x1110012000111,[.raw 2 0x15f7fd5 14 0x131012e012d0601390137013406]⟩,⟨2,0xafd2ee544420df2c,0x1001010111021,[.raw 2 0x1f7757d 12 0x23901370133013108013802]⟩,⟨2,0x230e049ce47e4bee90c,0x100102111100,[.raw 2 0x37df55f 10 0x1390137012c06012b02]⟩,⟨2,0x997333631b0e41754,0x1010010201111,[.raw 2 0x1df7f55 14 0x1310130012e0223080134020b04]⟩,⟨2,0xf0a0154a73e8ab8cc8,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201390137012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13673.length) := [(0x1868e489133aa7478126,10,52),(0xab2c3ff9573986eba78,11,26),(0x1c7e3a57565e84da6e6,13,54),(0x758460ac1f3e342b4ce,14,45),(0x167c3525c047bd435e6,14,46),(0xe20a8de7b4c4fd9b990,14,51),(0x4d1c682f4d538f06c26,14,54),(0x16faecdec409fb5f702,15,57),(0x1a5d20dde10080908f8,17,51),(0x152dd719d876dc0fd0c,18,35),(0x60b0f25336d6c73c4c,18,46),(0x13b6005dd8a5e991da4,18,51),(0xd3c2db8fba376d94fa,19,53),(0x13473075609daf9e8ba,22,52),(0x6163a55f37bfc6e9c28,22,54),(0x25bfd80cd41f92b0ef0,23,35),(0x1cd55d0682872f7d1458,24,35),(0x2822df7f112e2cb6e29c,24,36),(0x164329d8ca58638262c,24,47),(0x4b3196ddc77ffa37374,24,50),(0x93126ed7f263f662dde,24,54),(0x77ccb7b05a703ad27b0,24,55),(0x2eeee4361bf56ce8dcc,24,56),(0x4f3bfa69154588f754,24,57),(0x3a51646876e6d1009f6,25,53),(0x3c52c39f8e5ffa2776,26,54),(0x2cea8aae879f7da6172,26,57),(0x75ded5247495b770106,29,51),(0x2a8b26d138d9ed06be6,29,52),(0x1e380736654b92c4b2c,29,53),(0xbd9d95a92b3de3699c4,29,54),(0x97f2dcb878ec1a9ba56,29,57),(0x62b43d57fc2f51787c0,31,46),(0x85061d7cc418a20cd7e,32,54),(0x146ab8789205ae3d82e,32,56),(0x5dad11bcf599d9ddc56,32,57),(0x24419d34d0d9d9e4212,33,56),(0x5fe5745b6d89debfd2,33,57),(0x2df5c2a37bbf3cfee556,34,45),(0x1f764005fb2104405e1a,34,55),(0x1ba2cf18393c9a46eed8,35,47),(0x2d8a5a32e81fdb2496e,35,48),(0xb346254641d49bfa69c,35,52),(0x134c48cca47dfdd8bce4,35,54),(0x424e4716e82fc5b7f2f2,35,55),(0x8691008088241c864a,38,57),(0xf97884577f791e605ad,43,50),(0x3b14d8b4990fc352091,44,56),(0xb816acb5e70d83784f7,44,57),(0x50319f35385c9315a8f,45,45),(0x1f320adb35e5fc07dd8,45,48),(0x8ff16a518d7d00cb93d,45,56),(0x1d3a078c9ce1326a2ead,46,47),(0x10b095b1b1226ea0ebb,46,49),(0xce3ecac5266b9eaf85c,46,50),(0x561c19194ade8cd8a95,46,54),(0xcb27438f68f9350fb4c,46,55),(0xab6998957a6cf696039,47,51),(0x6930eb5011aaf5a9a79,47,53),(0x8c30fd93ffda2613e26,48,50),(0x201977ab13a23cbe269,50,52),(0x91c4723d529a8adabe7,50,53),(0x1382f3614ed115d4a574,51,52),(0x8a396e8152c1040109c,51,56),(0x1b6d0efed7787789c2b0,51,57),(0x1bdaf4f32b1edacb8fb,53,54),(0x88714116dc0bb2c21b9,53,56),(0x16925a7392fc211af212,53,57),(0x3a4fde75773c64ea22c,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x216cec561a0454254c,![4,-1,1,-2,-1,1,0,-4,-2,2,3,0,3]),(0x524cbeda2ebcebe4c,![20,23,-21,-31,27,-40,-15,40,5,-18,11,-15,17]),(0x197487083206fe70c20,![1,1,2,-1,4,-2,1,1,-1,-1,-4,1,1]),(0x383642e951a9fda1dcc,![1,0,-3,-3,1,-1,0,0,1,4,-1,0,-1]),(0x1fe56860e525c6f6ac8,![0,1,-2,0,-1,-2,1,-1,-1,0,2,1,4]),(0xc0b1b6ffe2eb075830,![4,1,2,-1,-2,-1,0,0,-1,0,1,0,-1]),(0x1f351251df0bf19c7b8,![4,-2,-2,4,2,3,-2,1,-3,2,-1,-2,1])]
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
theorem conclusion : AffineWireTree.Solves t13673 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13673

namespace W113Vega13.C00.N13675
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13675
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13675.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x39bd025ec8ee11a,0x1001020111001,[.raw 2 0x1f7f57d 14 0x13802013901320130012e012c0a]⟩,⟨2,0x42fa32e12049296,0x1001010200110,[.raw 2 0x1f77fd7 19 0x139020538052e052d1e2414230221081c190f]⟩,⟨2,0x1a9deaa9d5f0508,0x1001010100210,[.raw 2 0x1f777f7 8 0x139020135020304]⟩,⟨2,0xfda0c7dadc0782,0x110101011201,[.raw 2 0x35ddd7d 8 0x135020304013902]⟩,⟨2,0xcbd1a23c5061c8,0x110121011001,[.raw 2 0x35ddd7d 14 0x13801320130012e012c0a013902]⟩,⟨2,0x1dc6b0eaf43e4c2,0x1102110000,[.raw 2 0x3f5f5ff 12 0x134020137012e012d020008]⟩,⟨2,0xf5cadba81790fa,0x1001120111000,[.raw 2 0x1f5f57f 41 0x643801e13601fa3402f73301fa3201e13001c82f02932e04280127322201a01805ee0306b91b012d02]⟩,⟨2,0x312c609a40f9d8,0x1110012001111,[.raw 2 0x15f7f55 12 0x137012e012d020008013402]⟩,⟨2,0x20024510091a76,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x63ae46c97128ca,0x1010010201111,[.raw 2 0x1df7f55 14 0x1310130012e0223080134020b04]⟩,⟨2,0x4540c116255873c,0x1000120111100,[.raw 2 0x1fdf55f 14 0x13901380130012e012c0a013202]⟩,⟨2,0xc95f1c1fc78978,0x110021000111,[.raw 2 0x35fdfd5 41 0x12d02643801e13601fa3402f73301fa3201e13001c82f02932e04280127322201a01805ee0306b91b]⟩,⟨2,0x4cd9d2a3180866,0x110101020101,[.raw 2 0x35ddfdd 8 0x135020133020304]⟩,⟨2,0xbee21866de7b54,0x1001102111000,[.raw 2 0x1f5f57f 15 0x1370134012f012e0206020b012d02]⟩,⟨2,0x2a7fa2f1eabc8e,0x111021000011,[.raw 2 0x357dff5 14 0x13202013901380130012e012c0a]⟩,⟨2,0xf99d7cce3a3aa0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13675.length) := [(0xc3907d8b622cf3c,3,15),(0x4a5394c2a52ce94,3,32),(0xf68909c419a84,3,38),(0xa4fb00e475c8b4,9,52),(0x5c42f3647cb8ba0,9,54),(0x172e3faefb8e362,13,56),(0x55691cd6e70b88,14,34),(0x886d3e66598c0c,14,35),(0x8337a65e851ceae,14,45),(0x3a4ce458cc2c7f0,14,54),(0x454a03105527b8,18,46),(0x5d155c09ca43e2,21,48),(0x2f33141eb286a3c,22,43),(0x61baed878fa2e24,22,50),(0x2f33141eb286a3c,22,54),(0x7d410b5cdce3820,24,34),(0x4e4df9d8d13d848,24,35),(0x2ba0897ffce61ce4,24,36),(0x3a5e8a4c6c032d8,24,47),(0x328811500552988,24,52),(0x1263a2415893452,24,54),(0x70bbbc867bc5b4e,24,55),(0x2d93947901578c,25,29),(0x1e7c169fc1b26da,25,46),(0x8cfa2ad3280b74,25,53),(0x1e7542f38fc4d54,26,26),(0xed5c9bd249768f2,26,46),(0x1d4e91d992113c8,26,51),(0xc740debe8fbdb2,28,46),(0x38958660f236504,29,35),(0x165d6b76e3fe464,29,46),(0x37912940fbf3092,29,52),(0x476860c184fa4a0,29,54),(0x684f01c097e2b6a,29,56),(0x88bfa646a8dbaaa,29,57),(0x895924ef5e9bac8,32,34),(0xa94eb38964c666c,32,47),(0x89260b6e37d3a44,32,48),(0xc9661bc6e2ce2a8,32,52),(0xa3359feef532c1e,32,54),(0x2b0f8e8c653990c,33,33),(0xd305027939d601e,33,46),(0xff434bf69f4e3c,33,51),(0x15c3ee5220e0daa,33,54),(0x3d8e7d60f9bd580,33,57),(0xbff37b74583aaba,34,45),(0x1603d0ae3fb4826e,34,55),(0x303a769400bed5a,35,38),(0x211db04cfc1a8d34,35,53),(0x1eb5e1e18277ea74,36,53),(0x10cfd2bdf18d04e,38,46),(0x3994183e37db5f,38,50),(0x6867225e1b703d,39,46),(0x30a0544f9de8f5,39,48),(0x5157836d116266,40,46),(0x2954286105512d,41,46),(0x1969957a00ce017,45,53),(0x3eb4cb936a3db0,46,46),(0x3367c7ec2e7e28cc,47,51),(0x25360029b3a916b2,47,53),(0x93672c82460b15e,47,56),(0x687301836c68cf0,48,48),(0x1a92da360c00f13,48,52),(0x291e3097939b8c8,48,54),(0x173716734d49d5c,48,57),(0x1deec4592d757ae,50,50),(0x12a5c2520d0e8a38,50,52),(0x7e2c2ed7408d3ba,50,54),(0x134972d4eb546066,51,55),(0xc1a5016948bc6d2,53,56),(0xe6789eab83dc6e,55,55),(0x1a3d4b5a1fc3b858,55,57),(0xb299f981c442aea,56,56)]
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
theorem conclusion : AffineWireTree.Solves t13675 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13675

namespace W113Vega13.C00.N13677
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13677
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13677.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x15529f3071a0,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13a02013202]⟩,⟨2,0x15dad1e9ac9a,0x110101011002,[.raw 2 0x35ddd7f 6 0x13902013102]⟩,⟨2,0x58b5875ef60,0x110101012001,[.raw 2 0x35dddfd 6 0x13902013702]⟩,⟨2,0x1ea26b387b32,0x1001010100112,[.raw 2 0x1f777d7 6 0x13102013902]⟩,⟨2,0x19665ba3a6ba,0x1001010102110,[.raw 2 0x1f777d7 6 0x13702013902]⟩,⟨2,0x65846f6bca8,0x1001102111000,[.raw 2 0x1f5f57f 15 0x1370134012f012e0206020b012d02]⟩,⟨2,0x1bfe0f952034,0x1001120111000,[.raw 2 0x1f5f57f 32 0x143928382d3632344b3332322d30282f372e01270a2220186e0301a51b012d02]⟩,⟨2,0x1dab3e51e2e,0x110101020101,[.raw 2 0x35ddfdd 8 0x135020133020304]⟩,⟨2,0x391a96366bc,0x1110012000111,[.raw 2 0x15f7fd5 12 0x131012e012d060134020304]⟩,⟨2,0x5164fe80d20,0x110021000111,[.raw 2 0x35fdfd5 32 0x12d02143928382d3632344b3332322d30282f372e01270a2220186e0301a51b]⟩,⟨2,0x9b8b9237cd0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13677.length) := [(0x44a6fcae348a,3,51),(0x83e34c2c0642,3,53),(0xfe9c8cb4d5de,3,58),(0x72e6d9e7986,13,56),(0x874d331d6520,14,35),(0x1b1304b2462a,14,45),(0x1908546b1c08,14,50),(0x310959571aa0,14,51),(0x343d21a993d0,14,55),(0x5f0efaaa06a,15,46),(0x43b61e7474f4,15,55),(0x10aeda360274,16,46),(0xfdd9f339208,17,51),(0x4435b5f1ca5a,18,51),(0x19b80c61d8c4,18,53),(0xf2264453a66c,22,35),(0xe6592d3f3fa,22,43),(0x104a31736492,22,45),(0x1a192d06b0d4,22,46),(0x9f6e93f50fe,22,48),(0x1f8c2b4165b4,22,52),(0x2df1be1559ae,22,54),(0x18bbafc2ad52,23,46),(0xff01541dc0c,24,29),(0x20938f5b5fe8,24,34),(0xf4f34b6b6794,24,35),(0x1377eaae529d0,24,36),(0x189e3aea1c26,24,43),(0x643bbf62cf78,24,47),(0x1d048960e050,24,50),(0x3fd863d54da2,24,51),(0xeb4ce7bd2ac,24,52),(0x1eab833416fe,24,54),(0x2c13e2c1e662,26,46),(0x2dd3a5d36548,26,51),(0x3bcf311130a,29,45),(0x34e55b382a00,29,51),(0x1f3e58c90ed6,29,52),(0x1f3e58c90ed6,29,54),(0xe3c06a36484,32,46),(0x1371af493368,32,48),(0x3b947c2da0ae,32,52),(0x33f23ab1c88e,32,54),(0x1cd6e0630000,32,55),(0x175130f5c2e,33,46),(0x2333adb5fcee,33,51),(0x149ed3a883dcc,34,57),(0x4e18c551429a,35,43),(0xbe9552d2043c,35,47),(0x2c221acd0862,35,48),(0x18f7edb594026,35,52),(0x3db880a58446,35,53),(0x203c2e815bb60,35,54),(0x88f29d994f8a,35,57),(0x5942eda61696,36,46),(0xf74a2cb2724e,36,53),(0x5bdb425c3676,43,53),(0x27456256ea2c,43,56),(0x39189cd50352,46,46),(0x1d60878891e5,46,47),(0xfc4c3ade3d1,46,48),(0x545beb51a22,46,58),(0x1d472f91b1f6,47,51),(0x31dba33cf18a,48,48),(0x1320a2f357c5,48,50),(0xa31a856a6d12,48,55),(0x17d325a793a,50,53),(0x1ed8e1cbe408,50,56),(0x9ae2b601a4c1,51,55),(0xdf3cb73b57f3,53,54),(0x764becfeb902,53,55),(0x142fbea14ddc,54,56),(0xb148f40cafe1,55,58),(0xf43bfaa993b,56,56),(0x1b18e8a018913,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1066072108f4,![3,0,4,0,1,2,1,-4,-4,-3,0,1,3])]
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
theorem conclusion : AffineWireTree.Solves t13677 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13677

namespace W113Vega13.C00.N13678
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13678
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13678.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x17ed3421b7292,0x1001010100112,[.raw 2 0x1f777d7 6 0x13102013902]⟩,⟨2,0x1cbb58f3a3af2,0x1001010102110,[.raw 2 0x1f777d7 6 0x13702013902]⟩,⟨2,0x22ebb998d2346,0x1001120111000,[.raw 2 0x1f5f57f 32 0x143928382d3632344b3332322d30282f372e01270a2220186e0301a51b012d02]⟩,⟨2,0xf5e04d1493ba,0x110101012001,[.raw 2 0x35dddfd 6 0x13902013702]⟩,⟨2,0x8fa0f6301798,0x110101011002,[.raw 2 0x35ddd7f 6 0x13902013102]⟩,⟨2,0x3e33405bd8ea,0x1001102111000,[.raw 2 0x1f5f57f 15 0x1370134012f012e0206020b012d02]⟩,⟨2,0xacb27faaef28,0x1100102111100,[.raw 2 0x17df55f 14 0x137012f012e012d012c0a013a02]⟩,⟨2,0x6e45f26d7da,0x1100120111100,[.raw 2 0x17df55f 27 0xa3805370a360533052e052c0421021f0218020f0a0b1417013a02]⟩,⟨2,0x16ffc0133470,0x1120100111100,[.raw 2 0x17df55f 12 0x1370135012e022208013a02]⟩,⟨2,0x914952c8c998,0x110101020101,[.raw 2 0x35ddfdd 8 0x135020133020304]⟩,⟨2,0x2ed17d800d82,0x1110010201111,[.raw 2 0x15f7f55 14 0x1310130012e0223020b0a013402]⟩,⟨2,0x1013c7c00b8c,0x1010010201111,[.raw 2 0x1df7f55 14 0x1310130012e0223080134020b04]⟩,⟨2,0x6e9b8e3b7888,0x11021000011,[.raw 2 0x3d7dff5 27 0x13a020a3805370a360533052e052c0421021f0218020f0a0b1417]⟩,⟨2,0x5125f0c80,0x1110012001111,[.raw 2 0x15f7f55 12 0x137012f012e022d08013402]⟩,⟨2,0x94b534243cca,0x110021000111,[.raw 2 0x35fdfd5 32 0x12d02143928382d3632344b3332322d30282f372e01270a2220186e0301a51b]⟩,⟨2,0x72a7e2e2dbbe,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13678.length) := [(0x6fae711693be8,3,51),(0x7a2a125b5f732,9,54),(0x7f3869e55f6c,14,14),(0x4a9fd9067f138,14,35),(0x26c398e320506,14,45),(0x157cdd8c09744,14,51),(0x10572620eddd4,14,54),(0x7f284cc184de,14,55),(0x162209d1d1c28,15,46),(0x38b49bd55119a,15,55),(0x43f5ffc8dcf8,17,34),(0x23ecf477b5460,17,35),(0x643fe9d222be,17,51),(0x4a280a9e986c8,18,51),(0x456bc58e6cd4,18,53),(0x15bfb1953491a,18,56),(0x6c062ad0bf46,19,53),(0x10b41eba8bccf0,22,35),(0x2bb613c696d78,22,46),(0x2b19fdf537a40,22,54),(0x22f02448c4d0e,23,46),(0xd6912218b478,24,29),(0xbdac002e1492c,24,34),(0xb5b06a9d08c,24,35),(0xeaaf895bcafc4,24,36),(0x28c4a99f72e62,24,47),(0x46428a96062c6,24,51),(0x5847de7d96f4,24,52),(0x3f5ac39686fda,24,55),(0x162aac2c98562,25,46),(0x81135181aeda,25,56),(0x15a54518f5326,26,46),(0x1880f86c07758,26,51),(0x8561f432a388,29,29),(0x54ed7f90e57c,29,47),(0x5fa7def18e5e4,29,51),(0x444cd6a1f826,29,52),(0x33125d0725ae0,29,54),(0x15a8874017450,29,55),(0x861d914dd6c2c,31,34),(0x1987fb7d302e0,32,46),(0x4ecd241931624,32,52),(0x7a3f466ad8062,32,54),(0x370c627c0a7d6,33,46),(0x5582c2f520d7e,33,55),(0x16f21de8748f6,34,54),(0xd5507fc032bf2,34,58),(0x157138ab97182c,35,47),(0x1a21dcc28a098c,35,53),(0xb89826248a656,35,54),(0x1b1e0590756c4,35,56),(0xd5b2d1b1438c6,36,53),(0x1705b0227f0e,40,46),(0x29023e1ef03c,40,58),(0x168106ef00e1,42,46),(0x3a4931285057d,45,45),(0x14e3850f5f915,46,47),(0x4100e1eb0012c,46,48),(0x2df96e43fc3cc,47,51),(0x9699dd7902918,47,53),(0xafeddf066da0,47,58),(0x36725615c4d65,48,48),(0xd391f77e69ecf,51,55),(0x3620c4f0e8cc7,51,56),(0x239c76cb18054,52,56),(0x984e49391086a,52,58),(0x33aac68b2d8f4,53,55),(0x8753e9835af76,54,56),(0x489b7c6e97878,54,58),(0x18106cfc61d96,56,56),(0x4869ea19a2b79,56,57),(0x2f5e2ad854a7a,56,58),(0x16c87e9896ba18,57,57),(0x76f9ac5b569f,57,58),(0x8fdbffa23f72e,58,58)]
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
theorem conclusion : AffineWireTree.Solves t13678 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13678

namespace W113Vega13.C00.N13679
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13679
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13679.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x7fca9bbc96fe95640543,0x1102110000,[.raw 2 0x3f5f5ff 12 0x134020131012e012d020308]⟩,⟨2,0x731d6dd944490239e075,0x1102111000,[.raw 2 0x3f5f57f 12 0x1340203040131012e012d06]⟩,⟨2,0x21f07d232d15720815917,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1340131012e020308012d02]⟩,⟨2,0x29c53120f0499b3018906,0x110101020001,[.raw 2 0x35ddffd 10 0x1370201330203020206]⟩,⟨2,0x21e1a82e1f9221e47e35,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1340131012e06012d020304]⟩,⟨2,0x13ae1f80d0cc327ad3d7a,0x1001010100112,[.raw 2 0x1f777d7 8 0x131020137020304]⟩,⟨2,0x24195897d307ca247e04,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013702]⟩,⟨2,0x6642c3c19828518fbf5e,0x1001010121110,[.raw 2 0x1f77757 10 0x1330203020206013702]⟩,⟨2,0xff51da244d4999ba296,0x1001010200111,[.raw 2 0x1f77fd5 25 0x1310214370f3405330532142e14231e220420061e32032d15]⟩,⟨2,0x3f516694bb60d0394d04,0x1001010201111,[.raw 2 0x1f77f55 14 0x1310203040134012e012d022208]⟩,⟨2,0x33e1d65895451c34cb82,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x1bad935b98ef9612c6de4,0x110101010002,[.raw 2 0x35dddff 8 0x137020131020304]⟩,⟨2,0x4a25e7a0b1865cbe84,0x110101011002,[.raw 2 0x35ddd7f 8 0x137020304013102]⟩,⟨2,0xb4176f983699d33ae866,0x1010010201111,[.raw 2 0x1df7f55 14 0x1310130012e0223080134020b04]⟩,⟨2,0x3cac3e432a3423d200c4,0x1001010121010,[.raw 2 0x1f77777 8 0x133020304013502]⟩,⟨2,0x13ac962f26673be8ba7b4,0x1110012000111,[.raw 2 0x15f7fd5 12 0x131012e012d060134020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13679.length) := [(0xb7d7db8157db9570d84c0,1,24),(0x4afeb725193343063db88,2,54),(0xe261db75aee0ccd0bc8,3,18),(0xb3eb4c6893c6f501895d0,3,26),(0x9be9e722f9d3c1db9ec50,3,32),(0xb6bf8257abe6e83a638,3,38),(0x45d089f0d37d796762f0,3,40),(0x6d0d68bbba2e89b22024,14,14),(0xcfb6e37c1d83ff9fa808,14,35),(0x7db5a0ef678b23b6323da,14,45),(0x40f40418387969f963e,14,50),(0x4c9b29bda5e1a02061726,14,51),(0x4254653849344ac723d0c,14,54),(0xdc10ad56db616377f1a0,17,35),(0xad1d20b16900f5a24076,17,51),(0x1acd5a86d4794e8979bdc,18,35),(0x59831fdeaac6a02a96f16,18,51),(0xa26605866441fc9ed374,19,51),(0xba8a140086c814b85576,22,45),(0xfca4d75c3f650caff9e8,22,52),(0xfd206bde4b37974a8cc4,22,54),(0xe293e321ec270b352056,23,46),(0x1d7a09ffc9db110e8eac,23,51),(0x140f9c04902a504dd3038,24,25),(0x46ae35e32c0c977f6c3d8,24,35),(0x56c92c7bee41628c8019c,24,36),(0x5cae3464f13a1eff13a,24,39),(0x2f380517542f0d7a4feaa,24,45),(0xe1ee65f3d9cf3c5dc86a,24,46),(0x2272a441a8c1ba89eea38,24,51),(0x5360ab37ce7e3f7973cca,24,54),(0x1ca18e35bf331b8938270,25,51),(0x34afe3871ded5eb7261c,26,26),(0x6e2ba0593f3c375333f10,27,35),(0x5353840adbc25a506b228,29,45),(0x327fdc0a7152c49fd9362,29,46),(0x17e472714717b8ce7f81c,29,50),(0x1212dac9d09e0f9281658,29,52),(0x120b2181afe0e6e8d837c,29,54),(0x2f833f298913afda613f4,29,55),(0x2730985f5ea1e682fe20,31,32),(0x6f8628647a7056909c442,31,46),(0x439a61d11336f376014a4,31,51),(0xef740cd929f8ac7cf95c,32,50),(0x61e2f25e16d11ee42befa,32,52),(0x830d24fa3b6b4447bdd80,32,54),(0x162c6f7c3ea7b49161e5e,33,51),(0x21415e7486d19f608d71a,33,54),(0x10f81f7daa2a8cbef8ed8a,35,47),(0x6025068931d83f46d6138,36,48),(0x12a55335f5f3643f8855,39,46),(0x2cc566a4da812a459939,39,55),(0x12e579003ddbd42ed343,40,46),(0x1bab1f470e8366146c37a,43,48),(0x12c33ce064a1901428cd3f,45,48),(0x6dac28911dc7133b238,46,46),(0xc587c05837b5b3bc52b89,46,47),(0xe8e028a3bd0f38ed480c,46,48),(0x18a885e3e3ba3445ccd2,46,50),(0x2f8263090e9b43b89fb78,46,52),(0x80621965ec39d3f14892,48,48),(0x7bf46749eade6bb3734b,48,52),(0x235716875b5867277c79f,48,54),(0x28e0c85b369fca43c41bf,48,55),(0xaf74a6ab7f1a52cf31d7b,49,51),(0x52d62f5209a877d0c5d29,50,52),(0x517d5faf776efac6708ca,50,53),(0x4c1ba5e203b119d92bba0,51,54),(0x134f3451d8e5a826f26,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2040d809abeb4405bf360,![2,-3,-4,0,-1,1,-1,1,1,1,1,-1,-2]),(0x3a42504160d32b9caf0,![35,-27,4,8,-1,8,10,-8,-38,4,-1,10,40]),(0x38952fd916a677c5f48,![9,15,14,2,30,-22,8,14,-7,-10,-40,8,4]),(0xd725c05bbe77b133e43c,![0,1,0,-3,0,3,-1,1,-2,4,-3,-1,-2])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t13679 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13679

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve13679 : AffineWireTree.Solves t13679 goal := N13679.conclusion
theorem solve13678 : AffineWireTree.Solves t13678 goal := N13678.conclusion
theorem solve13677 : AffineWireTree.Solves t13677 goal := N13677.conclusion
theorem solve13676 : AffineWireTree.Solves t13676 goal := AffineWireTree.combine t13676 l13676 goal solve13677 solve13678
theorem solve13675 : AffineWireTree.Solves t13675 goal := N13675.conclusion
theorem solve13674 : AffineWireTree.Solves t13674 goal := AffineWireTree.combine t13674 l13674 goal solve13675 solve13676
theorem solve13673 : AffineWireTree.Solves t13673 goal := N13673.conclusion
theorem solve13672 : AffineWireTree.Solves t13672 goal := N13672.conclusion
theorem solve13671 : AffineWireTree.Solves t13671 goal := N13671.conclusion
theorem solve13670 : AffineWireTree.Solves t13670 goal := N13670.conclusion
theorem solve13669 : AffineWireTree.Solves t13669 goal := AffineWireTree.combine t13669 l13669 goal solve13670 solve13671
theorem solve13668 : AffineWireTree.Solves t13668 goal := N13668.conclusion
theorem solve13667 : AffineWireTree.Solves t13667 goal := AffineWireTree.combine t13667 l13667 goal solve13668 solve13669
theorem solve13666 : AffineWireTree.Solves t13666 goal := AffineWireTree.combine t13666 l13666 goal solve13667 solve13672
theorem solve13665 : AffineWireTree.Solves t13665 goal := AffineWireTree.combine t13665 l13665 goal solve13666 solve13673
theorem solve13664 : AffineWireTree.Solves t13664 goal := AffineWireTree.combine t13664 l13664 goal solve13665 solve13674
theorem solve13663 : AffineWireTree.Solves t13663 goal := AffineWireTree.combine t13663 l13663 goal solve13664 solve13679
theorem solve13662 : AffineWireTree.Solves t13662 goal := N13662.conclusion
theorem solve13661 : AffineWireTree.Solves t13661 goal := N13661.conclusion
theorem solve13660 : AffineWireTree.Solves t13660 goal := N13660.conclusion
theorem solve13659 : AffineWireTree.Solves t13659 goal := AffineWireTree.combine t13659 l13659 goal solve13660 solve13661
theorem solve13658 : AffineWireTree.Solves t13658 goal := AffineWireTree.combine t13658 l13658 goal solve13659 solve13662
theorem solve13657 : AffineWireTree.Solves t13657 goal := N13657.conclusion
theorem solve13656 : AffineWireTree.Solves t13656 goal := AffineWireTree.combine t13656 l13656 goal solve13657 solve13658
theorem solve13655 : AffineWireTree.Solves t13655 goal := N13655.conclusion
theorem solve13654 : AffineWireTree.Solves t13654 goal := N13654.conclusion
theorem solve13653 : AffineWireTree.Solves t13653 goal := AffineWireTree.combine t13653 l13653 goal solve13654 solve13655
theorem solve13652 : AffineWireTree.Solves t13652 goal := N13652.conclusion
theorem solve13651 : AffineWireTree.Solves t13651 goal := AffineWireTree.combine t13651 l13651 goal solve13652 solve13653
theorem solve13650 : AffineWireTree.Solves t13650 goal := N13650.conclusion
theorem solve13649 : AffineWireTree.Solves t13649 goal := AffineWireTree.combine t13649 l13649 goal solve13650 solve13651
theorem solve13648 : AffineWireTree.Solves t13648 goal := N13648.conclusion
theorem solve13647 : AffineWireTree.Solves t13647 goal := N13647.conclusion
theorem solve13646 : AffineWireTree.Solves t13646 goal := N13646.conclusion
theorem solve13645 : AffineWireTree.Solves t13645 goal := AffineWireTree.combine t13645 l13645 goal solve13646 solve13647
theorem solve13644 : AffineWireTree.Solves t13644 goal := AffineWireTree.combine t13644 l13644 goal solve13645 solve13648
theorem solve13643 : AffineWireTree.Solves t13643 goal := N13643.conclusion
theorem solve13642 : AffineWireTree.Solves t13642 goal := AffineWireTree.combine t13642 l13642 goal solve13643 solve13644
theorem solve13641 : AffineWireTree.Solves t13641 goal := AffineWireTree.combine t13641 l13641 goal solve13642 solve13649
theorem solve13640 : AffineWireTree.Solves t13640 goal := AffineWireTree.combine t13640 l13640 goal solve13641 solve13656
theorem solve13639 : AffineWireTree.Solves t13639 goal := N13639.conclusion
theorem solve13638 : AffineWireTree.Solves t13638 goal := N13638.conclusion
theorem solve13637 : AffineWireTree.Solves t13637 goal := N13637.conclusion
theorem solve13636 : AffineWireTree.Solves t13636 goal := AffineWireTree.combine t13636 l13636 goal solve13637 solve13638
theorem solve13635 : AffineWireTree.Solves t13635 goal := N13635.conclusion
theorem solve13634 : AffineWireTree.Solves t13634 goal := AffineWireTree.combine t13634 l13634 goal solve13635 solve13636
theorem solve13633 : AffineWireTree.Solves t13633 goal := AffineWireTree.combine t13633 l13633 goal solve13634 solve13639
theorem solve13632 : AffineWireTree.Solves t13632 goal := N13632.conclusion
theorem solve13631 : AffineWireTree.Solves t13631 goal := N13631.conclusion
theorem solve13630 : AffineWireTree.Solves t13630 goal := AffineWireTree.combine t13630 l13630 goal solve13631 solve13632
theorem solve13629 : AffineWireTree.Solves t13629 goal := N13629.conclusion
theorem solve13628 : AffineWireTree.Solves t13628 goal := AffineWireTree.combine t13628 l13628 goal solve13629 solve13630
theorem solve13627 : AffineWireTree.Solves t13627 goal := AffineWireTree.combine t13627 l13627 goal solve13628 solve13633
theorem solve13626 : AffineWireTree.Solves t13626 goal := N13626.conclusion
theorem solve13625 : AffineWireTree.Solves t13625 goal := N13625.conclusion
theorem solve13624 : AffineWireTree.Solves t13624 goal := N13624.conclusion
theorem solve13623 : AffineWireTree.Solves t13623 goal := N13623.conclusion
theorem solve13622 : AffineWireTree.Solves t13622 goal := AffineWireTree.combine t13622 l13622 goal solve13623 solve13624
theorem solve13621 : AffineWireTree.Solves t13621 goal := AffineWireTree.combine t13621 l13621 goal solve13622 solve13625
theorem solve13620 : AffineWireTree.Solves t13620 goal := N13620.conclusion
theorem solve13619 : AffineWireTree.Solves t13619 goal := N13619.conclusion
theorem solve13618 : AffineWireTree.Solves t13618 goal := AffineWireTree.combine t13618 l13618 goal solve13619 solve13620
theorem solve13617 : AffineWireTree.Solves t13617 goal := AffineWireTree.combine t13617 l13617 goal solve13618 solve13621
theorem solve13616 : AffineWireTree.Solves t13616 goal := AffineWireTree.combine t13616 l13616 goal solve13617 solve13626
theorem solve13615 : AffineWireTree.Solves t13615 goal := N13615.conclusion
theorem solve13614 : AffineWireTree.Solves t13614 goal := N13614.conclusion
theorem solve13613 : AffineWireTree.Solves t13613 goal := AffineWireTree.combine t13613 l13613 goal solve13614 solve13615
theorem solve13612 : AffineWireTree.Solves t13612 goal := AffineWireTree.combine t13612 l13612 goal solve13613 solve13616
theorem solve13611 : AffineWireTree.Solves t13611 goal := N13611.conclusion
theorem solve13610 : AffineWireTree.Solves t13610 goal := AffineWireTree.combine t13610 l13610 goal solve13611 solve13612
theorem solve13609 : AffineWireTree.Solves t13609 goal := AffineWireTree.combine t13609 l13609 goal solve13610 solve13627
theorem solve13608 : AffineWireTree.Solves t13608 goal := AffineWireTree.combine t13608 l13608 goal solve13609 solve13640
theorem solve13607 : AffineWireTree.Solves t13607 goal := N13607.conclusion
theorem solve13606 : AffineWireTree.Solves t13606 goal := N13606.conclusion
theorem solve13605 : AffineWireTree.Solves t13605 goal := N13605.conclusion
theorem solve13604 : AffineWireTree.Solves t13604 goal := AffineWireTree.combine t13604 l13604 goal solve13605 solve13606
theorem solve13603 : AffineWireTree.Solves t13603 goal := AffineWireTree.combine t13603 l13603 goal solve13604 solve13607
theorem solve13602 : AffineWireTree.Solves t13602 goal := N13602.conclusion
theorem solve13601 : AffineWireTree.Solves t13601 goal := N13601.conclusion
theorem solve13600 : AffineWireTree.Solves t13600 goal := N13600.conclusion
theorem solve13599 : AffineWireTree.Solves t13599 goal := AffineWireTree.combine t13599 l13599 goal solve13600 solve13601
theorem solve13598 : AffineWireTree.Solves t13598 goal := AffineWireTree.combine t13598 l13598 goal solve13599 solve13602
theorem solve13597 : AffineWireTree.Solves t13597 goal := AffineWireTree.combine t13597 l13597 goal solve13598 solve13603
theorem solve13596 : AffineWireTree.Solves t13596 goal := N13596.conclusion
theorem solve13595 : AffineWireTree.Solves t13595 goal := AffineWireTree.combine t13595 l13595 goal solve13596 solve13597
theorem solve13594 : AffineWireTree.Solves t13594 goal := N13594.conclusion
theorem solve13593 : AffineWireTree.Solves t13593 goal := N13593.conclusion
theorem solve13592 : AffineWireTree.Solves t13592 goal := AffineWireTree.combine t13592 l13592 goal solve13593 solve13594
theorem solve13591 : AffineWireTree.Solves t13591 goal := AffineWireTree.combine t13591 l13591 goal solve13592 solve13595
theorem solve13590 : AffineWireTree.Solves t13590 goal := N13590.conclusion
theorem solve13589 : AffineWireTree.Solves t13589 goal := N13589.conclusion
theorem solve13588 : AffineWireTree.Solves t13588 goal := N13588.conclusion
theorem solve13587 : AffineWireTree.Solves t13587 goal := N13587.conclusion
theorem solve13586 : AffineWireTree.Solves t13586 goal := AffineWireTree.combine t13586 l13586 goal solve13587 solve13588
theorem solve13585 : AffineWireTree.Solves t13585 goal := AffineWireTree.combine t13585 l13585 goal solve13586 solve13589
theorem solve13584 : AffineWireTree.Solves t13584 goal := AffineWireTree.combine t13584 l13584 goal solve13585 solve13590
theorem solve13583 : AffineWireTree.Solves t13583 goal := N13583.conclusion
theorem solve13582 : AffineWireTree.Solves t13582 goal := N13582.conclusion
theorem solve13581 : AffineWireTree.Solves t13581 goal := N13581.conclusion
theorem solve13580 : AffineWireTree.Solves t13580 goal := AffineWireTree.combine t13580 l13580 goal solve13581 solve13582
theorem solve13579 : AffineWireTree.Solves t13579 goal := AffineWireTree.combine t13579 l13579 goal solve13580 solve13583
theorem solve13578 : AffineWireTree.Solves t13578 goal := AffineWireTree.combine t13578 l13578 goal solve13579 solve13584
theorem solve13577 : AffineWireTree.Solves t13577 goal := AffineWireTree.combine t13577 l13577 goal solve13578 solve13591
theorem solve13576 : AffineWireTree.Solves t13576 goal := AffineWireTree.combine t13576 l13576 goal solve13577 solve13608
theorem solve13575 : AffineWireTree.Solves t13575 goal := AffineWireTree.combine t13575 l13575 goal solve13576 solve13663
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
    have v12105 : Valid t12105 x := by
      refine push_valid 38 t12104 ⟨l12104, false⟩ x v12104 ?_
      change 0 ≤ evalLinear l12104 x
      rw [e12104]
      exact hpos 7512 (by decide)
    have e12105 : evalLinear l12105 x = signedMass w 4921 := eval_mask w 4921 l12105 (by decide +kernel)
    have v12106 : Valid t12106 x := by
      refine push_valid 38 t12105 ⟨l12105, false⟩ x v12105 ?_
      change 0 ≤ evalLinear l12105 x
      rw [e12105]
      exact hpos 4921 (by decide)
    have e12106 : evalLinear l12106 x = signedMass w 1423 := eval_mask w 1423 l12106 (by decide +kernel)
    have v12107 : Valid t12107 x := by
      refine push_valid 38 t12106 ⟨l12106, false⟩ x v12106 ?_
      change 0 ≤ evalLinear l12106 x
      rw [e12106]
      exact hpos 1423 (by decide)
    have e12107 : evalLinear l12107 x = signedMass w 4775 := eval_mask w 4775 l12107 (by decide +kernel)
    have v12108 : Valid t12108 x := by
      refine push_valid 38 t12107 ⟨l12107, false⟩ x v12107 ?_
      change 0 ≤ evalLinear l12107 x
      rw [e12107]
      exact hpos 4775 (by decide)
    have e12108 : evalLinear l12108 x = signedMass w 4412 := eval_mask w 4412 l12108 (by decide +kernel)
    have v12736 : Valid t12736 x := by
      refine push_valid 38 t12108 ⟨negLinear l12108, true⟩ x v12108 ?_
      change 0 < evalLinear (negLinear l12108) x
      rw [evalLinear_neg, e12108]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e12736 : evalLinear l12736 x = signedMass w 3405 := eval_mask w 3405 l12736 (by decide +kernel)
    have v13472 : Valid t13472 x := by
      refine push_valid 38 t12736 ⟨negLinear l12736, true⟩ x v12736 ?_
      change 0 < evalLinear (negLinear l12736) x
      rw [evalLinear_neg, e12736]
      exact neg_pos.mpr (hneg 3405 (by decide))
    have e13472 : evalLinear l13472 x = signedMass w 7311 := eval_mask w 7311 l13472 (by decide +kernel)
    have v13574 : Valid t13574 x := by
      refine push_valid 38 t13472 ⟨negLinear l13472, true⟩ x v13472 ?_
      change 0 < evalLinear (negLinear l13472) x
      rw [evalLinear_neg, e13472]
      exact neg_pos.mpr (hneg 7311 (by decide))
    have e13574 : evalLinear l13574 x = signedMass w 3413 := eval_mask w 3413 l13574 (by decide +kernel)
    have v13575 : Valid t13575 x := by
      refine push_valid 38 t13574 ⟨l13574, false⟩ x v13574 ?_
      change 0 ≤ evalLinear l13574 x
      rw [e13574]
      exact hpos 3413 (by decide)
    exact solve13575 x (fun j => hw.nonneg _) (weights_mass w hw) v13575
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := W113Vega13.PhysicalCase.solution
