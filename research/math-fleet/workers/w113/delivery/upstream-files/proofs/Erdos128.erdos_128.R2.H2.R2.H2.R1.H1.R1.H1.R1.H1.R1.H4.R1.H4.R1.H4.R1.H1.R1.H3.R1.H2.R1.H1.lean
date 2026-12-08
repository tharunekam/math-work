import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
def t16282 := AffineClosure.negative t15750 l15750
def l16282 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t16283 := AffineClosure.positive t16282 l16282
def l16283 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t16284 := AffineClosure.positive t16283 l16283
def l16284 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t16602 := AffineClosure.negative t16284 l16284
def l16602 : Linear 13 := ![-1,1,1,-1,1,-1,1,-1,1,1,-1,-1,1]
def t16603 := AffineClosure.positive t16602 l16602
def l16603 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,-1,1,-1,-1]
def t16604 := AffineClosure.positive t16603 l16603
def l16604 : Linear 13 := ![-1,1,-1,-1,1,1,-1,-1,1,1,-1,-1,-1]
def t16605 := AffineClosure.positive t16604 l16604
def l16605 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,-1,-1]
def t16606 := AffineClosure.positive t16605 l16605
def l16606 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t16607 := AffineClosure.positive t16606 l16606
def t16608 := AffineClosure.negative t16606 l16606
def l16608 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,1]
def t16609 := AffineClosure.positive t16608 l16608
def l16609 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,-1,-1]
def t16610 := AffineClosure.positive t16609 l16609
def l16610 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t16611 := AffineClosure.positive t16610 l16610
def t16612 := AffineClosure.negative t16610 l16610
def t16613 := AffineClosure.negative t16609 l16609
def l16613 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t16614 := AffineClosure.positive t16613 l16613
def t16615 := AffineClosure.negative t16613 l16613
def t16616 := AffineClosure.negative t16608 l16608
def l16616 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t16617 := AffineClosure.positive t16616 l16616
def t16618 := AffineClosure.negative t16616 l16616
def l16618 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t16619 := AffineClosure.positive t16618 l16618
def t16620 := AffineClosure.negative t16618 l16618
def t16621 := AffineClosure.negative t16605 l16605
def l16621 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t16622 := AffineClosure.positive t16621 l16621
def t16623 := AffineClosure.negative t16621 l16621
def t16624 := AffineClosure.negative t16604 l16604
def l16624 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t16625 := AffineClosure.positive t16624 l16624
def l16625 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,-1,1,1,-1]
def t16626 := AffineClosure.positive t16625 l16625
def l16626 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t16627 := AffineClosure.positive t16626 l16626
def l16627 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t16628 := AffineClosure.positive t16627 l16627
def t16629 := AffineClosure.negative t16627 l16627
def t16630 := AffineClosure.negative t16626 l16626
def l16630 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,-1,-1]
def t16631 := AffineClosure.positive t16630 l16630
def t16632 := AffineClosure.negative t16630 l16630
def l16632 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t16633 := AffineClosure.positive t16632 l16632
def t16634 := AffineClosure.negative t16632 l16632
def t16635 := AffineClosure.negative t16625 l16625
def l16635 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t16636 := AffineClosure.positive t16635 l16635
def t16637 := AffineClosure.negative t16635 l16635
def t16638 := AffineClosure.negative t16624 l16624
def l16638 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t16639 := AffineClosure.positive t16638 l16638
def t16640 := AffineClosure.negative t16638 l16638
def l16640 : Linear 13 := ![1,-1,-1,-1,-1,-1,1,1,1,-1,1,1,-1]
def t16641 := AffineClosure.positive t16640 l16640
def l16641 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t16642 := AffineClosure.positive t16641 l16641
def l16642 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t16643 := AffineClosure.positive t16642 l16642
def t16644 := AffineClosure.negative t16642 l16642
def l16644 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t16645 := AffineClosure.positive t16644 l16644
def t16646 := AffineClosure.negative t16644 l16644
def t16647 := AffineClosure.negative t16641 l16641
def l16647 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t16648 := AffineClosure.positive t16647 l16647
def t16649 := AffineClosure.negative t16647 l16647
def t16650 := AffineClosure.negative t16640 l16640
def l16650 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t16651 := AffineClosure.positive t16650 l16650
def t16652 := AffineClosure.negative t16650 l16650
def t16653 := AffineClosure.negative t16603 l16603
def l16653 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,1,-1,-1,-1,1]
def t16654 := AffineClosure.positive t16653 l16653
def l16654 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t16655 := AffineClosure.positive t16654 l16654
def l16655 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t16656 := AffineClosure.positive t16655 l16655
def t16657 := AffineClosure.negative t16655 l16655
def l16657 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t16658 := AffineClosure.positive t16657 l16657
def l16658 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t16659 := AffineClosure.positive t16658 l16658
def t16660 := AffineClosure.negative t16658 l16658
def t16661 := AffineClosure.negative t16657 l16657
def l16661 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t16662 := AffineClosure.positive t16661 l16661
def l16662 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t16663 := AffineClosure.positive t16662 l16662
def t16664 := AffineClosure.negative t16662 l16662
def t16665 := AffineClosure.negative t16661 l16661
def l16665 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t16666 := AffineClosure.positive t16665 l16665
def l16666 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t16667 := AffineClosure.positive t16666 l16666
def t16668 := AffineClosure.negative t16666 l16666
def t16669 := AffineClosure.negative t16665 l16665
def t16670 := AffineClosure.negative t16654 l16654
def l16670 : Linear 13 := ![1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t16671 := AffineClosure.positive t16670 l16670
def l16671 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,1,1]
def t16672 := AffineClosure.positive t16671 l16671
def t16673 := AffineClosure.negative t16671 l16671
def t16674 := AffineClosure.negative t16670 l16670
def l16674 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t16675 := AffineClosure.positive t16674 l16674
def t16676 := AffineClosure.negative t16674 l16674
def t16677 := AffineClosure.negative t16653 l16653
def l16677 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t16678 := AffineClosure.positive t16677 l16677
def l16678 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t16679 := AffineClosure.positive t16678 l16678
def t16680 := AffineClosure.negative t16678 l16678
def l16680 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t16681 := AffineClosure.positive t16680 l16680
def l16681 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t16682 := AffineClosure.positive t16681 l16681
def t16683 := AffineClosure.negative t16681 l16681
def l16683 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t16684 := AffineClosure.positive t16683 l16683
def l16684 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t16685 := AffineClosure.positive t16684 l16684
def t16686 := AffineClosure.negative t16684 l16684
def t16687 := AffineClosure.negative t16683 l16683
def t16688 := AffineClosure.negative t16680 l16680
def l16688 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,1,-1]
def t16689 := AffineClosure.positive t16688 l16688
def t16690 := AffineClosure.negative t16688 l16688
def t16691 := AffineClosure.negative t16677 l16677
end W113Vega13.C00

namespace W113Vega13.C00.N16607
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16607
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16607.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xb982a866194d068edb06ff0,0x1021011000011,[.raw 2 0x1f75ff5 23 0x12b02053905370a340532052f0220021a0211040f1413]⟩,⟨2,0x778d544e99b9f0439e2670,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x4cc7b01e386ad3edf2f6290,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1db567d412c248bc4a6f350,0x120100111100,[.raw 2 0x37df55f 23 0x53905370a340532052f0220021a0211040f1413012b02]⟩,⟨2,0x179d7b6a7f090975f7db7b0,0x1021101110000,[.raw 2 0x1f5d5ff 25 0x5370a3405320531052f0f2b0420021904181e0c0f15013902]⟩,⟨2,0x1cf2068b3614d09ae481d90,0x1001101110020,[.raw 2 0x1f5d5ff 10 0x137020c020606013902]⟩,⟨2,0x377169f74c6fca113df8730,0x102101110000,[.raw 2 0x37dd5ff 8 0x131020130020304]⟩,⟨2,0xf01233527578420eef3b40,0x102101111000,[.raw 2 0x37dd57f 8 0x131020304013002]⟩,⟨2,0x7bc7677d5ecf7ecea6fd940,0x120010001111,[.raw 2 0x37f7f55 25 0x1390205370a3405320531052f0f2b0420021904181e0c0f15]⟩,⟨2,0x7656eeda1e8f070b6275a40,0x210010001111,[.raw 2 0x3df7f55 8 0x139020131020c04]⟩,⟨2,0x23fa51d9f0e16b78f2cba50,0x110010001121,[.raw 2 0x35f7f5d 10 0x139020137020c020606]⟩,⟨2,0x85a212e95018ebd61490160,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,0x3640ff616b08ca9ecba0c50,0x1012010001111,[.raw 2 0x1df7f55 8 0x130020304013102]⟩,⟨2,0x3b0bf5e7f2af4766c554f30,0x120101010001,[.raw 2 0x37dddfd 29 0x12f02233905380a370a342d320a2b02273c23161806160610500c4b19]⟩,⟨2,0x468e5bc199795ea58c0b1e0,0x110201010001,[.raw 2 0x35fddfd 36 0x12f0264395f37323501872e322b082701c824041a3a180216161202840c02840302a21b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16607.length) := [(0xaa616017516500af8b64ee0,3,38),(0x4cd447ae4b3a72cd50de350,12,42),(0x5e3437c7459d297fd1760e0,13,18),(0x14b4335a2ad3f666591c28b0,13,53),(0x2f05d8bd7d348fcc473dd40,14,14),(0x1b5b3bac64f98baa1f0ea30,14,43),(0xc059b50540f4f1a77342a60,15,36),(0x205314729248cef3c542b0,15,52),(0xf1564388ad4fdb407069d46,15,55),(0xbb78e7ac98024603e017150,15,57),(0x22eb260e0305974c8ceb860,16,24),(0xe0d87125f74ab4c51d0da0,17,17),(0x145748a34560dc41ac45520,17,53),(0x13c00e7b3be0ba4c832e70,18,38),(0x53f9bb79af6d1529153620,18,39),(0x5d54b6ce34adb2ce5ddd160,18,44),(0x18abd1623cb82b1e92118000,18,49),(0x1684336e0798fa79dee9000,21,25),(0x3505fd06ccd5e90ee997e60,21,46),(0x31611302dc818b9a2913b00,22,25),(0x2b906fc31c855f6d6861ba0,23,25),(0xb24541eccf928886a311680,23,54),(0xc674d5f17329bf506af9af0,23,55),(0x2b05c6ac588214f6f18cf20,24,24),(0xac5077851c50e307dcedfc0,24,25),(0x28a338728a148a38cbbdbc0,24,26),(0x3b196552d30c8318eba3840,24,32),(0xb520bb8af0fa2235ab64c0,24,38),(0x5b15897dab4f46e57b5d80,24,39),(0xfe80592864c4ce2d692690,24,55),(0x7533784ce59b8ba38e6b2e0,25,48),(0x4914ce78a892fc73a8420b0,25,53),(0x10acd2c698a671bf03aba954,25,55),(0x2d212fabed8b4fa0c8b4a2c0,26,36),(0x60bee0be4082545c1837f60,26,55),(0x16b2966293b5751737d0006,27,55),(0xdc1074ac8a97f5bb4002a40,29,57),(0x20e0b0d4e252720e4dac0ab0,30,52),(0xeb83b12f43df60a34bf3d0,31,53),(0xa5018feeb8cca3de951b950,31,54),(0x1e2d12f6e604d0e9491f638,31,55),(0x5aa9e79b140a0558fab5ce0,32,36),(0xeb3dc7b481998d97a44e900,32,44),(0x43111bdbdb8baed02d673e0,32,52),(0xb82c51865bbe94c45591cbe,32,55),(0x16dcc744a5a03b40f5e56da0,33,36),(0x11a66c5c755eb182103a0410,33,44),(0x10080162477ecf54c64dc340,33,54),(0x3d64dfd5c4646c6f6ddb4a6,33,55),(0x3a63502384acab211e4fa60,36,38),(0x4a1da058c0b04493d8537f0,36,41),(0x19ba067be6cc2cdc22cf2b8,38,52),(0x27c3301e537ba9cc5c28e08,38,56),(0x2c168acf4cb439fe9b33e98,38,57),(0xd1b6741dee5a2d8e675da8,39,46),(0xa888088ddcc8bbff7d7328,39,47),(0x2f758b0d476bff357c90c30,39,51),(0x40d048c2fc8e17111e73a58,39,53),(0x8f25274a4527bdb9061940,39,56),(0xfbc8b908a0604ffd866c60,39,57),(0x22348bbb942a3c535b67da8,40,43),(0xd973c30587303edc761400,40,47),(0x16ab236c9c465caf43fce8,40,51),(0x131ada4346081a90f55ab38,40,52),(0x162d7eb543c97e9903aa7b8,41,47),(0x746ea7760de468fbe275c8,41,51),(0x2d60d6a419a9205fdd8dd64,42,55),(0x2332517422c4e5bef83a8f7d,44,55),(0x278566a36a1611d3ea407c78,46,54),(0x11da6d111a93e9227f1f1618,49,50),(0x226d9bcb352e637e11a42908,49,53),(0x14823d8705913f2dcb7be10,51,51),(0x1c3e3e999654f73d35a6b968,51,54),(0x957a7bd4f759ae19f101e8,53,53),(0xc6c99d4f2f11feeea570115,54,55),(0x4003fa4eca74eaf3322d668,54,56),(0x51f0e7061e5070682edbc40,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t16607 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16607

namespace W113Vega13.C00.N16611
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16611
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16611.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x2d3a718600e1884014842e2,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304012d02]⟩,⟨2,0xc53e75743a88cafb4d54aa,0x1010210000111,[.raw 2 0x1df7fd5 10 0x1300224040131020304]⟩,⟨2,0x17022c4d4008491787e70a,0x1100200111100,[.raw 2 0x17ff55f 25 0x13c020f3b053a193719330a311e2b01280e1f061702123715]⟩,⟨2,0x5368e9214f69d1196cca6ee,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,0xa3cb2fd40c989b96bc80b4,0x110210001111,[.raw 2 0x35f7f55 12 0x1330224020b020308013902]⟩,⟨2,0x8b7d1f433735bcfbb94a02,0x101101211000,[.raw 2 0x375dd7f 12 0x13102030401300224022306]⟩,⟨2,0x58bbaf92bff6129b4dd7296,0x20101000110,[.raw 2 0x3fddfd7 23 0x13b020a3c0a340a3301280a230a22041a080d14031913]⟩,⟨2,0x14711fb828123f8575847c0,0x120100110100,[.raw 2 0x37df5df 34 0x413c143b053a3c37373441331930552f2d2c01266e23160f0a0d01a01b012b020304]⟩,⟨2,0x178942b12f24e430d18d9d6,0x120101010001,[.raw 2 0x37dddfd 32 0x12f02053b503a0a370a34463219300f2b032701c8232218161601dc0301aa19]⟩,⟨2,0x13558337f198965cbc33ace,0x120101011001,[.raw 2 0x37ddd7d 34 0x12f0203044b3b01963a01963701e130322b0327072604a6230a191418281603c217]⟩,⟨2,0x195a70e0e32ba08b202ec5a,0x120110101100,[.raw 2 0x37d775f 12 0x134020704013c0132012b06]⟩,⟨2,0x33a521c61ea673c789091f6,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x13c01390133060138020b04]⟩,⟨2,0x1c11b8598194d851b8b0116,0x101102110000,[.raw 2 0x375f5ff 10 0x13102013c0138012b06]⟩,⟨2,0x24fda4a041337630aa15fae,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013c012e012b020308]⟩,⟨2,0xa1ca5c2ab2b3ac3f26563e,0x110101011002,[.raw 2 0x35ddd7f 12 0x12f020304013c012e012b06]⟩,⟨2,0x17a4156b443d6de6d492d88,0x1110210000110,[.raw 2 0x15f7fd7 12 0x13a020139012f012e040308]⟩,⟨2,0x1b00645c4dd4deeb0e8105c,0x10012001111,[.raw 2 0x3df7f55 10 0x13802013c0131012b06]⟩,⟨2,0x316bb1464a17b16a07a81a6,0x11011020011,[.raw 2 0x3d75ff5 31 0x196384b374b3619334b321931322e03280226141d1e183c0d02ac19013c02]⟩,⟨2,0x1716b5dab43170815cd8116,0x11211000011,[.raw 2 0x3d75ff5 25 0xf3b053a193719330a311e2b01280e1f061702123715013c02]⟩,⟨2,0x25471c7c8a92bf0f8e823be,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020139020304]⟩,⟨2,0x7067eb100083005a66ea66,0x110012001111,[.raw 2 0x35f7f55 8 0x138020b04013902]⟩,⟨2,0x432b54a430bad63218fde8,0x110201010001,[.raw 2 0x35fddfd 33 0x12f021e3c233b463a2337552e322b032728240a1a06191c181612028e0301a01b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16611.length) := [(0x1147382c4db7e8254242d80,3,38),(0x11d87f5450955882fb1c14a,3,39),(0x1c6d3ee21b36b9e238575e6,3,40),(0x5ae2a96249acf62b1df53c4,11,14),(0x16c1d5a6a5288832076555ac,11,33),(0xc1c68119cdcfc69bf45890e,13,51),(0xb0d7d934c52928a35ce3bcc,15,36),(0x5c8d0affa9613c09c056464,15,51),(0x5d1557a76b0b643db91b39e,15,60),(0x21dcd130db886bdcc90af34,16,51),(0x7639a1fa78f31fd1b49ce7e,16,56),(0x1ca2ef992980e1d6f96ee48,17,60),(0x15e4ab04d7aab33d5064f10,18,18),(0xd1cd42fa7ef13f6d7d0b0c8,18,35),(0x13bd4fec682be0e29263c12,18,49),(0x2faa1b1c936f8a1e65f8d8c,18,57),(0x37822021c536c1a8c765698,20,52),(0x7731108a14c3c0dccc69d4,22,35),(0x3e903c4b44b8b44f637c64a,22,54),(0x810355ec60263fb48ac8b9c,23,35),(0x33bbc103530fdc15ee8ab6,23,40),(0xf6886cf3fa625ea61b6522c,23,54),(0x5dbb1258ef4d5aed6bf43c,24,24),(0xa693f98429b6fbe6bff88f0,24,34),(0x2926db3eff70b48219500c,24,40),(0x5e2ec8078a84fda709a84fc,24,46),(0x46b1b6725d88e8f9d8b956,24,55),(0x27462503d558507800e0380,25,25),(0x8cd2c0a86ec59edc030228,25,36),(0x61790e7c0b39a940fde029a,25,43),(0xe5a35b4ebd91d7d0c95700e,25,55),(0x48d3ef4fcab2ce402d57de,26,58),(0x41833649545c9f3dfbc0152,28,52),(0x1bcff4466cbf2e9e9c1d19e,29,47),(0xadecfdca27a88eaae6b4124,30,51),(0x9fe870fd4a4887d5bd15244,30,52),(0xfbf98ce39bda7a56269fc8,31,47),(0x2224777edcbf238a4766a3a,31,51),(0x4da9cc6059c779965a2b9d0,31,52),(0x1a52a59d747d5c0fd569fdc4,31,54),(0x2582ab14acd094017f6b694,31,60),(0x665997d3d7efff63bc8feb8,32,36),(0x1570b565c5da77763f87cd0,32,47),(0xbf4346f9d4f87d0bc0eceaa,32,55),(0x96bfa7c7b348cd2096abe,35,42),(0xf75bbe909ce010b12a182c,36,40),(0x97daf4cd6c879baceab4472,36,54),(0x3670ddbb49e386740c8ede,38,55),(0x6a25d766a6b9f27dd4e858,38,60),(0x14403a62f387415addab050,39,43),(0x1d840909c7e9ea3dbbad63,40,46),(0x84bbf75a51011d93199c32,40,47),(0xac525135e0fa15539c6075,40,51),(0xc749895d5bb2ce92caf2df,40,52),(0x5ad72f0114683beaf8c3a2,40,55),(0x674b790dd5a1b35906d485,40,59),(0x9d206ae686f92f64feff47,42,52),(0x29a81cc9885be78091e1a6,42,54),(0xc60a133569b50bc98934689,44,55),(0x31787ce998f9fa7a3c1c026,45,51),(0x1104ed4647f9075692c7f045,45,58),(0x852a8080f845970e4fd5820,46,46),(0x1534f5aab1ef98c441f2ffe2,46,51),(0x2223f892b3b7101275f9bcc,46,54),(0x6902c32409cec8cc09c6e52,47,47),(0x13d2eadd31cc45bd8dcaa264,47,49),(0x175f356e813b36303023009c,48,54),(0xcf62dce7ca760e530c514d7,49,59),(0x91fd0bf27c2446cc85dbe31,51,51),(0x6caa17096a0527aa2090013,54,55)]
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
theorem conclusion : AffineWireTree.Solves t16611 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16611

namespace W113Vega13.C00.N16612
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16612
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16612.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x4c8943c,0x1120100111100,[.raw 2 0x17df55f 10 0x134020c020406013c02]⟩,⟨2,0xa8531f0,0x120110101100,[.raw 2 0x37d775f 10 0x1340207040132020c04]⟩,⟨2,0x295ee43,0x101102110000,[.raw 2 0x375f5ff 8 0x131020138020c04]⟩,⟨2,0x3acf2d1,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x139020138020b04]⟩,⟨2,0x30d183a,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304012d02]⟩,⟨2,0x4415c3a,0x110210001111,[.raw 2 0x35f7f55 12 0x1330224020b020308013902]⟩,⟨2,0x1d21990,0x1010210001111,[.raw 2 0x1df7f55 10 0x1300224020306013102]⟩,⟨2,0xdd9925,0x120101010001,[.raw 2 0x37dddfd 32 0x12f02053b503a0a370a34463219300f2b032701c8232218161601dc0301aa19]⟩,⟨2,0xb853401,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020139020304]⟩,⟨2,0x8753430,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x2ad4e58,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x2e12a20,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,0x229e8db,0x110201010001,[.raw 2 0x35fddfd 33 0x12f02233b463a2337552e142b032728240a1a06191c1816123c0c028e0301a01b]⟩,⟨2,0x593213,0x110201011001,[.raw 2 0x35fdd7d 31 0x12f020304193b2d3a0f372d2e052b01270819101802160e120210140c5019]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16612.length) := [(0x134361,0,0),(0x26868a,0,1),(0x26853f,0,2),(0x268430,0,3),(0x268708,0,4),(0x268063,0,5),(0x26851a,0,6),(0x2688d2,0,7),(0x268181,0,8),(0x26847e,0,9),(0x268282,0,10),(0x268558,0,11),(0x26846b,0,12),(0x134206,1,1),(0x2682b1,1,2),(0x268464,1,3),(0x268184,1,4),(0x268328,1,5),(0x26843c,1,6),(0x2685a0,1,7),(0x268274,1,8),(0x268564,1,9),(0x268726,1,10),(0x268346,1,11),(0x2681c9,1,12),(0x1340fe,2,2),(0x26844e,2,3),(0x267e75,2,4),(0x2685f9,2,5),(0x2681f1,2,6),(0x268417,2,7),(0x268368,2,8),(0x2685be,2,9),(0x268901,2,10),(0x26810d,2,11),(0x268130,2,12),(0x13420b,3,3),(0x2683f9,3,4),(0x268425,3,5),(0x26842a,3,6),(0x268460,3,7),(0x2683fb,3,8),(0x26845b,3,9),(0x26842d,3,10),(0x268420,3,11),(0x268440,3,12),(0x1a76841f,3,18),(0x51c6767d,3,26),(0xfccb695,3,28),(0x1f5db959,3,32),(0x92b5456,3,33),(0xc9dcd9f1,3,35),(0x2f840ba,3,40),(0x406aa1c7,3,50),(0xeb47332,3,54),(0x22f5756,3,56),(0x134180,4,4),(0x2687dd,4,5),(0x268372,4,6),(0x2684ee,4,7),(0x268192,4,8),(0x26854d,4,9),(0x268602,4,10),(0x267eb4,4,11),(0x268655,4,12),(0x1343fe,5,5),(0x26817d,5,6),(0x2682dc,5,7),(0x2687ce,5,8),(0x268247,5,9),(0x267f68,5,10),(0x2682c5,5,11),(0x2688ca,5,12),(0x1342c7,6,6),(0x26836c,6,7),(0x2684f1,6,8),(0x268410,6,9),(0x268704,6,10),(0x2686bc,6,11),(0x2682e5,6,12),(0x134542,7,7),(0x267ecb,7,8),(0x268607,7,9),(0x26837c,7,10),(0x2680a0,7,11),(0x268423,7,12),(0x3801c35,7,52),(0x1342a1,8,8),(0x268468,8,9),(0x268590,8,10),(0x2684c7,8,11),(0x268471,8,12),(0x1341d4,9,9),(0x268338,9,10),(0x26846e,9,11),(0x268352,9,12),(0x134146,10,10),(0x268a8c,10,11),(0x268209,10,12),(0x13429d,11,11),(0x113f8d7bd,11,12),(0x6f1cfed8,11,26),(0x137406630,11,47),(0x1378ebed,11,48),(0x7f36293d,11,52),(0x16ee1e7e2,11,59),(0x13446d,12,12),(0x5f3bd76,12,54),(0xde4c50f,12,55),(0x59be93b,18,35),(0x1aaf05bd,18,54),(0x191ff937,18,55),(0x3615ca0,23,52),(0x4536eea6,24,35),(0x48ba2c5,24,36),(0x1ce22f8,24,46),(0x1a41d14f,24,52),(0xba13116,24,54),(0x3a18623,24,55),(0xf07ddec,24,59),(0x9f8de0,26,39),(0xb84926d,26,44),(0x98c3600,26,49),(0x2aa7b0ad,26,58),(0x15afb15,31,52),(0x1381ec20,31,54),(0x4f76721,35,36),(0x441a09e7,35,46),(0x242082c6,35,48),(0x4d53b1e,35,51),(0x31da677,35,59),(0xffa867d,36,44),(0x501d73d6,36,50),(0x14360d541,36,52),(0x4db37848,36,54),(0x1a1c6aa6,36,55),(0x1f74956,38,59),(0x7c94e6,39,47),(0x2998612,39,52),(0xffa955b,44,55),(0xa0ce4d6,46,52),(0x87d7e87d,46,54),(0x6285875,47,49),(0x2b8bd5d8,49,52),(0x184d8314,49,59),(0xb6b8603,51,58),(0xae4c89d,51,60),(0xa1b63fa,52,52),(0x36e7169b,52,60),(0x6599f30,54,56),(0x26e44883,54,59),(0xffe7ecd,55,59),(0x423379d4,56,58),(0x181eceb9,58,59),(0x164d84ea,59,59),(0x27d84697,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x96c65,![5,-3,11,0,-31,33,10,-13,-40,21,2,-20,-16]),(0x1188e5,![4,-1,-1,0,-1,-3,2,3,-3,-2,4,1,0]),(0x3eb724,![14,1,-10,0,11,-5,0,21,-3,-13,1,-40,2]),(0x541ba,![0,2,33,0,27,-9,16,1,11,-9,-40,15,-14]),(0x1ca6f0,![20,12,15,0,-22,-21,5,17,-24,16,13,11,-40]),(0x60b6bf8,![0,2,-2,0,0,-3,4,-2,1,0,1,-3,0]),(10479,![15,7,4,0,17,-3,-12,38,-19,-3,-11,-40,14]),(0x3793e,![23,-24,-40,0,-36,16,-6,-7,-5,12,36,-24,-21]),(0x157fc2,![4,29,35,0,-29,-11,-28,40,-27,14,8,-9,-20]),(0x25247b,![17,11,-17,0,7,-40,21,12,-2,-5,19,18,-6]),(0x1a152,![37,-5,-25,0,36,8,-4,40,-26,3,-28,-35,25])]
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
theorem conclusion : AffineWireTree.Solves t16612 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16612

namespace W113Vega13.C00.N16614
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16614
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16614.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x5075a68762a4a3e5131648,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020139020304]⟩,⟨2,0xbd43556a4733ae1e765a6,0x110012001111,[.raw 2 0x35f7f55 10 0x13c0138013106013902]⟩,⟨2,0x43c691e4e9f2c56de2484,0x2110010001111,[.raw 2 0x35f7f55 6 0x13c02013902]⟩,⟨2,0x39703682e42e4747395aa0,0x1110010001121,[.raw 2 0x15f7f5d 29 0x13c020a3914382d370a36053505320a310a2c01270221041906123c19]⟩,⟨2,0x1eb8e7cd3e225f337a7440,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0xf56cf8f66963d2325c4a0,0x110210001111,[.raw 2 0x35f7f55 34 0x1e63c0a3b053a0182373c341433412f2d2e0228641f101d2c18041202b11b013902]⟩,⟨2,0xa8915fd5835c91344a2ec,0x1012010001111,[.raw 2 0x1df7f55 8 0x130020304013102]⟩,⟨2,0xd019a6ee7cd17b5ebdf5e,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1ad31c355691c7181b81ca,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13902013c0138013106]⟩,⟨2,0xb5d8ebe9d4fcd8de89d10,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304012d02]⟩,⟨2,0x719cd3e1c49a9268d2124,0x1101110020,[.raw 2 0x3f5d5ff 29 0xa3914382d370a36053505320a310a2c01270221041906123c19013c02]⟩,⟨2,0x33b3a3b56f79ea8e32c490,0x1101110200,[.raw 2 0x3f5d5ff 27 0x14390f3805370534143305320531142c0418021204112317013c02]⟩,⟨2,0xd81b60822eb79b980508,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13902013c02]⟩,⟨2,0x2011f5fa46a0ceb72ce8a0,0x1021011000011,[.raw 2 0x1f75ff5 25 0x12b02053c053b05370f340a32052c022102200218040f1915]⟩,⟨2,0xf2ce8cb697a8d731d53cc,0x10101200110,[.raw 2 0x3dddfd7 21 0x138013701350234012c022b022402230211013b02]⟩,⟨2,0x358b21f051e353c0e5b532,0x120100111100,[.raw 2 0x37df55f 25 0x53c053b05370f340a32052c022102200218040f1915012b02]⟩,⟨2,0x684c9f4aa273dbb4987b0,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x2512ef2535482b5968af66,0x120101010001,[.raw 2 0x37dddfd 25 0x12f020f3c0537053605340f3201271423081804160a0c1e15]⟩,⟨2,0x22695f8dce6b62ad98140,0x1110210001110,[.raw 2 0x15f7f57 14 0x13a0203040139012f012e020308]⟩,⟨2,0x620cd8abb7b1ac7ad63ca,0x10101020110,[.raw 2 0x3dddfd7 10 0x1360135013406013b02]⟩,⟨2,0x1086bb3a9699d1977949d2,0x1021011010011,[.raw 2 0x1f75df5 23 0x1936193505320a2b0128021a0816020f0a0d3c13013402]⟩,⟨2,0x1c2727c9d2eb0d23514d62,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16614.length) := [(0x2706c8cebf20f8fed50452,14,60),(0xc489591f6ecdb877692214,15,52),(0x48e5db1b754b726387afd0,15,55),(0x226fc079f86dbe0458e5ea,15,60),(0xcfc116621b05641c381bc0,16,36),(0x3bc945f0771786c44d2b2c,16,60),(0xea59a0b99ab0a11a51d970,17,49),(0x179228df4b300a527a7c54,18,25),(0x5b049ea0acdb667789c8f8,18,55),(0x2b6c577cfd161f91e1db94,18,59),(0x18dd77c6ffd2d9948ad66a,19,55),(0x253ff335d0702068df6522,22,54),(0x11b35f0be26a7ceaf4a41e,23,54),(0x5a10679794303def995ee8,23,55),(0x25a9cdd9630d55dd680670,24,24),(0xd325eb0fd9facea625d468,24,35),(0x12648421e7e501ee58b914,24,46),(0x6aaef3d01452726ed8a46c,24,52),(0x14e7497dee9cbf620a8056e,24,54),(0x63c6fe870a303fb2c36a9a,24,58),(0x57226f2e69f585b3491222,24,59),(0x7bdb94d6b6e910b2efe950,25,36),(0xf3621261b17f961e3e293e,25,43),(0x8e74655b9791295f9422c4,25,55),(0x18926e4b92a72a25527040,26,35),(0x63b65bf1ee5e066fe1a102,26,55),(0x706f0d1ad7d33813c848be,30,52),(0x23e13d3a3af653d7176352,31,52),(0x11b3fc4daacd567398a20,31,58),(0x1b67f82d8a4290309bb078,31,60),(0x2e16094131782f514fc550,32,52),(0x156e86a9905e46bf5dc45da,32,55),(0x7599e654aa7608aa1f540,33,44),(0xc35d8a67b2232b0dbf09fc,33,49),(0x18bece74c2ae922f028db90,33,54),(0xf944acfb83f8e23f42a614,33,60),(0x3a841218ed13ca44e504cc,35,46),(0x99d88c2a61a8379b462a34,36,36),(0x19b3fe9abe39f42c22d13c,36,40),(0x1d18e487491ead80198291a,36,54),(0x358033092edfc8dfea184,38,52),(0x17b3e2eb34f3e3272c9522,38,56),(0x12abbb83ceb53ea45cde35,39,47),(0x1d794444043b1adb9e9f95,39,51),(0xdb329e5cb831fb4f4a0db,39,53),(0x1a3dcb9eb31bb503d9006d,39,56),(0xfe8f135b6405892664e3e,40,47),(0xda080e8c981c6ad6600f,40,55),(0x5af96bd95457c982d4dff,40,59),(0x1b45b0bd2926668843543c,42,55),(0x116fe614ab7001637d63203,44,44),(0x6528e5ad47a7f3417bd532,44,53),(0x3c73fc9ea78956953d800c,44,55),(0x969eef981ac2f293d9cae4,44,60),(0x1b4e5405de52e5e0a58a466,45,51),(0x616dc18b5af455f42aa0e3,45,52),(0xad101fbee3cfcc353af9c5,46,51),(0x17c361080a28ad8f7a91090,46,52),(0x335fd9bacf4c1c77d96ba75,46,54),(0x2184bd277bb7cec07cffe82,46,58),(0x1706e96e26c648ace235e78,46,59),(0x2d3faa4c1fbc5858a681c59,47,54),(0x27ddb874fc2c38380083948,49,50),(0x263fb17b6f751116c4c3a1,51,51),(0x13b12f393bd11d7cff81abe,51,54),(0x2f690387f30a42947ab091,52,54),(0x45a57b9f3c6efee99ccd92,52,59),(0x257316e8593d4465df7195,53,53),(0xc4bb33395e2e130f7de0d8,53,58),(0x8d0dfa5b46b0b3dfdd010,58,58)]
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
theorem conclusion : AffineWireTree.Solves t16614 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16614

namespace W113Vega13.C00.N16615
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16615
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16615.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x18995,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020139020304]⟩,⟨2,41414,0x110012001111,[.raw 2 0x35f7f55 8 0x138020b04013902]⟩,⟨2,0x19d59,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13c020138020c020b06]⟩,⟨2,0x1b12e,0x1102111000,[.raw 2 0x3f5f57f 10 0x13c020304012d020c04]⟩,⟨2,11782,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x139020138020b04]⟩,⟨2,3255,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304012d02]⟩,⟨2,37686,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,71758,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,75242,0x1110210001111,[.raw 2 0x15f7f55 10 0x13a0203020006013c02]⟩,⟨2,41315,0x120101010001,[.raw 2 0x37dddfd 33 0x12f02323a05380a370a342d3214300a2b022701822316180c160a0c018c036e1b]⟩,⟨2,76399,0x10121000110,[.raw 2 0x3dddfd7 10 0x13c013a013806013b02]⟩,⟨2,77816,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,21996,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,52369,0x110101201100,[.raw 2 0x35ddf5f 34 0xa39193823340a2f0a2c01270a2304200612020e3715013b01370136012e040c020b]⟩,⟨2,23831,0x10101020110,[.raw 2 0x3dddfd7 10 0x1360135013406013b02]⟩,⟨2,35668,0x1001210101110,[.raw 2 0x1f77757 36 0x463a46372335053001aa2e232b0627019624041a2a18101201be0c03e003029d1b012f02]⟩,⟨2,35128,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,37778,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,39097,0x1021011010011,[.raw 2 0x1f75df5 23 0x1936193505320a2b0128021a0816020f0a0d3c13013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16615.length) := [(1534,0,0),(2944,0,1),(2969,0,2),(2690,0,3),(2599,0,4),(2136,0,5),(2100,0,6),(3182,0,7),(3026,0,8),(2451,0,9),(3269,0,10),(3873,0,11),(2726,0,12),(1629,1,1),(2391,1,2),(3090,1,3),(3421,1,4),(2584,1,5),(3224,1,6),(2016,1,7),(2796,1,8),(3373,1,9),(2257,1,10),(2629,1,11),(2588,1,12),(722,2,2),(3343,2,3),(4572,2,4),(3757,2,5),(3439,2,6),(1557,2,7),(3018,2,8),(3181,2,9),(1258,2,10),(1916,2,11),(2969,2,12),(2272,3,3),(3157,3,4),(3588,3,5),(1003,3,6),(4196,3,7),(2220,3,8),(2742,3,9),(1794,3,10),(2536,3,11),(3664,3,12),(22911,3,26),(0x62356,3,50),(0x6e4e49,3,52),(0x1eeac6,3,54),(1265,4,4),(2209,4,5),(1291,4,6),(4621,4,7),(2451,4,8),(1764,4,9),(2882,4,10),(4888,4,11),(2943,4,12),(1372,5,5),(1260,5,6),(4596,5,7),(3391,5,8),(1212,5,9),(3009,5,10),(3449,5,11),(5472,5,12),(2707,6,6),(1494,6,7),(2942,6,8),(2871,6,9),(4475,6,10),(2887,6,11),(1228,6,12),(1557,7,7),(2730,7,8),(2871,7,9),(799,7,10),(1771,7,11),(4014,7,12),(0xb4e7f,7,52),(785,8,8),(3762,8,9),(2753,8,10),(2145,8,11),(700,8,12),(1085,9,9),(3928,9,10),(3624,9,11),(4425,9,12),(1583,10,10),(1358,10,11),(657,10,12),(1821,11,11),(0x484f53,11,12),(26581,11,48),(0x113d3a,11,50),(0x19c819,11,53),(1670,12,12),(0x19654,12,49),(0x172d7b,12,55),(0x6221a,12,59),(0x28985,13,36),(3629,13,56),(0x4abdb,18,54),(0x2fdaa,18,58),(0x2640c,24,35),(0x1d07f,24,54),(0x352bf,24,55),(0x4f8bd,24,56),(49798,24,58),(0x2f1f8,31,50),(0x668ee,31,54),(0x1fdd2,31,58),(0x38c563,35,51),(0x4c5d9,35,53),(0x176610,35,55),(0xc3540,36,50),(0x20ed8b,36,52),(0xab7d9,36,54),(0x132f8c,36,58),(0x752e7,36,60),(1602,38,55),(10775,39,50),(20821,39,52),(0x16c349,44,52),(0x99a6d,44,55),(0x75b66,46,54),(0xbe3e6,46,58),(0x7bf5e,47,54),(0x2f398,47,55),(79238,47,58),(0x5d23f,49,50),(0x4faa6,49,52),(0x1bdcc,49,56),(0x4ff3d,51,54),(0x15e915,51,58),(0x93d91,52,52),(0x879a1,52,54),(0x1156b3,52,58),(0x1033c5,52,59),(0x15cb3e,52,60),(0x990b0,53,54),(0xc8020,53,58),(42243,54,55),(0x42c38,55,56),(0x10f763,55,57),(0x313e1,55,59),(0x11c6c4,56,58),(0x58eec,56,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(716,![17,-22,-14,1,14,18,-40,28,5,-18,-7,1,5]),(1114,![4,-21,-10,-7,14,-4,14,-17,16,-25,17,20,-40]),(1294,![20,12,4,12,0,-2,-40,16,-14,17,-3,17,-12]),(404,![9,-6,-18,-16,-40,-2,-3,-1,-10,20,39,-31,-18]),(697,![7,15,5,-22,7,-27,24,-19,-2,5,9,35,-40]),(25222,![0,0,4,2,3,2,-4,3,-3,0,-4,2,0]),(619,![2,-15,-24,20,18,5,-10,2,29,-25,-6,-12,40]),(729,![0,22,5,40,-11,-15,-14,15,2,0,11,-27,-13]),(730,![1,2,-4,-40,-36,-25,39,-32,6,19,37,-15,-33]),(3467,![1,1,2,0,-3,1,-4,3,-4,3,1,-2,-4]),(351,![15,13,19,2,-29,9,-40,35,-38,26,8,-17,-35]),(1131,![14,-16,-37,1,35,40,12,-30,-16,32,-36,-38,-31])]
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
theorem conclusion : AffineWireTree.Solves t16615 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16615

namespace W113Vega13.C00.N16617
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16617
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16617.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1408b9a6bf037d0,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020139020304]⟩,⟨2,0x59e73d96708208,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0x410e483a09e808,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x32b531adfc1ba0,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x139020138020b04]⟩,⟨2,0x46c7dd57e39b68,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304012d02]⟩,⟨2,0x38f315fe842c88,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xad16e8700e7bd0,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,0x4d7928ffe330d8,0x120110101100,[.raw 2 0x37d775f 10 0x1340207040132020c04]⟩,⟨2,0x44aeef41571718,0x110110201100,[.raw 2 0x35d7f5f 14 0x134020704013a0137012d040c08]⟩,⟨2,0xb286848c43c360,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x8bcec09dff11d8,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,0x116a0bff61fb8a0,0x110201001011,[.raw 2 0x35fdf75 27 0x13b020539053705300a2f052e052c02190a180210020f040e1917]⟩,⟨2,0x3e8a8508572cf8,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16617.length) := [(0x21f27174e9ea450,3,26),(0x1138d06b0eb8900,3,33),(0x2322ae92ba2a378,3,52),(0x65ae646a1d33950,11,12),(0x58a3e63d847b8f0,11,26),(0x90fa7c9b1454fd0,11,33),(0x3a748e0e70f3668,11,48),(0x3b2b4b9309384e8,11,50),(0x16147260929de240,11,52),(0x2674319935a1c08,11,53),(0xa9e7c70bb5ea00,12,16),(0xa45c75372d3c20,12,18),(0x3c7acb42eb93ac0,12,25),(0x752eb664b9c7236,12,59),(0xea472b6bdafe8,15,52),(0x18bc71b39700f00,16,52),(0x7be8753a1c0db8,16,55),(0x14c92f630dcbed0,17,55),(0x103ae86ba8ff310,18,55),(0x110994b3a3d261c,19,59),(0x5debea21426a62,21,59),(0x20b5b93b65b4fc0,24,35),(0x1f39b47c5efb288,24,47),(0x6fcd64fbd4f2bf8,24,52),(0x3437d98caf625a8,24,54),(0x153bebbb3e5b9b0,25,55),(0x88533e7aa89de8,26,54),(0x1228610e940d6b8,30,52),(0x64c7188f46400,31,52),(0x124e23951b1db80,33,54),(0xc2b60c1cf69306,33,59),(0x11fad7a4b199f590,35,36),(0x462b6a0d27fc4a8,35,44),(0x1149cc81eff6868,35,53),(0x25c20419ce0dda8,35,55),(0xc71cf316143e5d8,35,58),(0x76d3e9802260ece,35,59),(0x1a2d6e97935d30,36,48),(0xdacf3c9e9cb258,36,50),(0xf1da1a66317ed50,36,54),(0x42a8a03ec75ffa0,36,55),(0x328bc55aafa4cb2,36,59),(0x18bcb473760fe4,39,47),(0x1559270a608cb4,39,48),(0x3a38fa4e51ade0,39,51),(0x16671d39521380,39,53),(0x3048430569fbc,39,55),(0x56140d5f63fc,39,58),(0x381fa8a82d158,40,47),(0xdd96ea1bd31150,43,46),(0xa80923f8cc5ac4,44,44),(0x43a193377ca1410,44,52),(0x404af7f54a56c08,44,53),(0x1e5329cc2743bb4,44,55),(0x172cd016037984c,44,58),(0x2512eea784cf2e,44,59),(0x7e3a37181bad250,45,45),(0x8f0be2a977ce24,45,46),(0x49e00e8ce875f3c,45,51),(0x3dd7ce7b6ee2220,46,54),(0x65fe39a16a563c,46,55),(0x29c4c729e7a62a4,47,47),(0x2e6779b2cbdb744,47,49),(0xb3fd83992f1d08,47,54),(0x4b78d5565352c90,47,59),(0x9ad91e9812c1d8,49,50),(0x39fcc72deeb7d8,49,51),(0x122778af0e0c200,49,53),(0x529bad306fcb9cc,50,59),(0x3d9cb8ed9067c94,51,54),(0x66bf27d7eb2ff60,52,52),(0x6817dab34c23474,52,54),(0xb5b910bb08ab3e,52,59),(0x1522799463b68fc,54,58),(0x5513295103e4a3,54,59),(0x3f03a2ac744b270,55,56),(0x1a93bed20c046dc,55,58),(0x2e9ff81cbcc1882,57,59),(0x3e0d832238e7b2f,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t16617 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16617

namespace W113Vega13.C00.N16619
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16619
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16619.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x300f229ff5e6d8dd041620,0x1000110121100,[.raw 2 0x1fd775f 12 0x13b02240203060132020b04]⟩,⟨2,0x3ec1586ad57e965f124e2c,0x110102000110,[.raw 2 0x35dffd7 10 0x13c02013a020c020706]⟩,⟨2,0x18193cc87c720021eb1a1c,0x110101000210,[.raw 2 0x35ddff7 10 0x13c02013b0203020006]⟩,⟨2,0x56b16174295adc4a92480,0x110102001110,[.raw 2 0x35dff57 16 0x13c020304013b013a012b0224020b0a]⟩,⟨2,0x14da2848ebae42798f4b0c,0x110101001210,[.raw 2 0x35ddf77 10 0x13c020304013b020004]⟩,⟨2,0x1975ce9d827fe4ab94424,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x139020138020b04]⟩,⟨2,0x51220f8d25cc9db7dcf0c,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304012d02]⟩,⟨2,0x633437059ceda03c548c,0x1110102000110,[.raw 2 0x15dffd7 10 0x13c020c04013a020704]⟩,⟨2,0x236075a05bcd17e81555e4,0x101102110000,[.raw 2 0x375f5ff 8 0x131020138020c04]⟩,⟨2,0x10209696f39de0a9b4f784,0x110101000211,[.raw 2 0x35ddff5 10 0x13c020004013b020304]⟩,⟨2,0x1f14797b44748c6b609850,0x102111100,[.raw 2 0x3fdf55f 16 0x13c013b013a022402030a012b020b04]⟩,⟨2,0x17075e38082086ad261dd4,0x110101020001,[.raw 2 0x35ddffd 21 0x12f020a3c0f3b0537041a02190210020d32031411]⟩,⟨2,0x2ad754bf7f3cfe6d7324a0,0x1020110101100,[.raw 2 0x1fd775f 16 0x13b0134012b022402030a0132020b04]⟩,⟨2,0x2811cd76ffd4aeb184415c,0x120101010001,[.raw 2 0x37dddfd 32 0x12f02373b05380a370a342d320f300a2b022714230e1614100a0c018c036e1b]⟩,⟨2,0x1335f2b773917c9bb7ab20,0x10110200110,[.raw 2 0x3dd7fd7 37 0x143c3c3b283769365a341433322e052b012a022701b4241214081001af1b013a020c020b06]⟩,⟨2,0x68edfd312ad2a274a733c,0x20100111100,[.raw 2 0x3fdf55f 16 0x13b01340132022402030a012b020b04]⟩,⟨2,0x1eee200986c2fb623bd90,0x101110200,[.raw 2 0x3fdd5ff 16 0x13c013b013a0224080130020b020306]⟩,⟨2,0x1aa0f23027bc8ccc852fc,0x1000101110200,[.raw 2 0x1fdd5ff 18 0x13c013b013a0224020c0a0133020b020306]⟩,⟨2,0x7815ff69135b55b75779c,0x1002101111000,[.raw 2 0x1fdd57f 10 0x1390203040133020b04]⟩,⟨2,0x322ed3bb63e3433544d1c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x134bfbd2b1b8605f262760,0x10012001111,[.raw 2 0x3df7f55 8 0x138020131020c04]⟩,⟨2,0x1688634b16c2e4113ea8c4,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020139020304]⟩,⟨2,0x1cad4da784879d868df60c,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b02053b053a05370f340421040f020d140f]⟩,⟨2,0x667f7a00f976db838838,0x1010012001111,[.raw 2 0x1df7f55 8 0x138020c04013102]⟩,⟨2,0x4ad1fdf183d3c975d804,0x1001010110200,[.raw 2 0x1f775ff 10 0x13b02013c0203020006]⟩,⟨2,0xe102955ac211a0a062238,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x29408208133e95cba79bdc,0x1001010110201,[.raw 2 0x1f775fd 10 0x13b020004013c020304]⟩,⟨2,0xbd7564fe2f1ca69c3f960,0x11001020011,[.raw 2 0x3d7dff5 12 0x13202013b0224020b020308]⟩,⟨2,0x17760e3bc2086832be30a8,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16619.length) := [(0x26783fe22e12fc49c18ae4,3,38),(0x2d6805bf728f2b73ca6f48,11,26),(0x48042bbc291d0d804315e0,11,33),(0x49e4ba5344997d84e3348,12,40),(0x2f1a1be761b6d0903ca38,13,13),(0x18de51e9fc64aed587da10,13,14),(0xa89222f2b92dac8112bdc,14,55),(0x208873856fd32a25a62880,15,26),(0x4adc0cc96ecbb2659d50cc,15,46),(0x24679a1312938c7c9159c8,15,52),(0xe75f65593f91395243aa8,16,26),(0x19116d96de2ab71c7f03cc,16,45),(0x5b1a5c205958d3a03b480,16,46),(0x17aed0e92f86bccbafe6a0,16,59),(0x316d407ef71f2a558b24c,19,58),(0xfb411eaeeb8b45dab1b10,19,59),(0x6460f9be35fb87ba5ea768,20,52),(0x922684efd901b22cfc2c4,20,58),(0x61e06d27deb597e9613360,21,36),(0x3dcb82a9f83e239aa3585c,21,55),(0x270d1e2d548fa6af4a1208,23,52),(0x17ff1f8c7a3e376427fd78,23,58),(0x2aefbe4a3941c036013198,24,35),(0x8408f63f843615c85f6094,24,52),(0x5b2e652fe4806255357524,24,59),(0x6bb58c0a1cfea89e56ea90,25,55),(0x12187163fe46165ed6720c,26,26),(0xea4368149d1587f93c378,26,45),(0x994487ec2708e7161578d4,29,47),(0x59bd20e59e7280b694c11c,29,58),(0x2627f2479c5800967761dc,30,52),(0x7b48d907c8367db9b00268,31,35),(0x57b95a8f8aeaabc930b0d4,31,52),(0x9764cf1ce2dd83ac49254,31,54),(0x9c71a682279dd162e80974,31,56),(0x690ea7d09b4fc8a7f8e1fc,31,59),(0x135c6ce8d87599788010248,32,36),(0x5b8aa89f85169b028c311c,32,52),(0x7577fa4eb283f2c682e01c,32,55),(0xad360672c1078a945cf8,33,33),(0x483141e8b37b09dca832d0,33,47),(0x52fada91503d84a238b800,33,52),(0x22fb09757599d8362f6e8c,36,38),(0x3234dc1eb5d412d2b98ec,36,40),(0x915792232fce518cd5420,38,52),(0x24470f6ac014b22d2ca30,38,55),(0xd6d79d6b4ed161e51f98e,39,43),(0x8e849f64ff1c3ea645352,39,58),(0x10086672455aa0f7962700,39,60),(0x5a991edba8f328499f7b,40,40),(0x3eaf025f462d0b389a534,40,43),(0x6db8d02d1d9df3125bdda,40,47),(0x2779a668e44daa5caee86,40,58),(0x1ead469df81a0154ad844,41,58),(0xbe11b0f484cf93b0c310e,42,52),(0x12198567462d52d73bc6d4,42,59),(0xbfec9a483c3be8212a5344,43,43),(0x24b2f5259e63c14bda020e,44,55),(0xc43976937d2d0fa35f34fc,51,51),(0x1462cdf09a27a22063d06de,55,58),(0x150898ec76a757d9478fdc,55,59),(0x5ceed94240db87c20faeba,57,58),(0x19c5c528e5e385fcbea8ec1,60,60)]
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
theorem conclusion : AffineWireTree.Solves t16619 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16619

namespace W113Vega13.C00.N16620
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16620
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16620.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1446cbd651e46c,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13c0135013406012d02]⟩,⟨2,0x7fd13071a585c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1f742a1c7d54f0,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x139020138020b04]⟩,⟨2,0x97e40f2f7afec,0x1001010211001,[.raw 2 0x1f77d7d 31 0x13c020a37193550342832322d192c0a2b02274624282308190a130610641b]⟩,⟨2,0xd5294eed45f74,0x1001010121001,[.raw 2 0x1f7777d 12 0x13c02013601350134020b08]⟩,⟨2,0x5334248cb8efc,0x110210001111,[.raw 2 0x35f7f55 12 0x1330224020b020308013902]⟩,⟨2,0xa86c9803f45a4,0x110101020110,[.raw 2 0x35ddfd7 12 0x13601350134020b08013c02]⟩,⟨2,0xcbce5f34a036c,0x120100111100,[.raw 2 0x37df55f 21 0x53c053b05370f3404210220020f020d1411012b02]⟩,⟨2,0xc1fafff99c180,0x1020110101100,[.raw 2 0x1fd775f 16 0x13b0134012b022402030a0132020b04]⟩,⟨2,0xabcb42d5a9da4,0x110101020011,[.raw 2 0x35ddff5 10 0x12f020104013b020304]⟩,⟨2,0x18220a56aa8e68,0x110110201100,[.raw 2 0x35d7f5f 14 0x134020704013a0137012d040c08]⟩,⟨2,0xab0f99e1ae6ec,0x110101020001,[.raw 2 0x35ddffd 10 0x12f02013b0203020106]⟩,⟨2,0x417b984aa8258,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x4a8818aae69b0,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020139020304]⟩,⟨2,0x832c6c3f1b76c,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d02013c0135013406]⟩,⟨2,0x215fbebf983c7c,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12b02053c053b05370f3404210220020f020d1411]⟩,⟨2,0x5de6518c7c7b8,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x5f3acc3890944,0x1001010121100,[.raw 2 0x1f7775f 10 0x13b020304012f020104]⟩,⟨2,0x2ac9b3ceae508,0x1021011010011,[.raw 2 0x1f75df5 23 0x53c3736373505320a2b02281416020f160d7813013402]⟩,⟨2,0x76d8ecfacb96c,0x1001010210011,[.raw 2 0x1f77df5 36 0x13c01370136012e040c020b020d0a39193823340a2f0a2c01270a2304200612020e3715]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16620.length) := [(0x30476487dc7798,3,26),(0xe56eeb8d7ef978,3,33),(0x5e834ac511278,3,35),(0xa242edd4769d80,3,36),(0xdb242925349538,3,44),(0x3ab63b9b24ff0,3,52),(0x1948fdff70b2870,3,54),(0x5e224c605bd808,11,26),(0xe89ca4375dded0,11,33),(0xc03b764e1c5320,11,52),(0x64ac4e1c1df38c,11,59),(0x1ae4277f2913000,12,12),(0x166855de4ce1038,12,44),(0x1a5b858f5779a4,12,53),(0x9195c402a87698,12,57),(0x27c6b583cb98c4,14,45),(0x75302f92936f4,15,52),(0x19c27c4be7617c,15,55),(0x2c1305086f3354,16,52),(0x1e123e50f9e20,18,54),(0x28f2b12b2cdb46,21,55),(0x65c8c31a2fd580,24,35),(0xcfe3801a416f4,24,52),(0xb25848cc02b50,24,54),(0x248f092a009d6c,25,55),(0xb95f75561bc1c0,26,36),(0x5f44d068482ba,26,55),(0x7b4b5941782dac,31,52),(0x5d5973c17a1994,31,54),(0x22868f9a33a8b0,32,55),(0xf0a38ccdd151c,33,44),(0x407124ac141c34,33,55),(0x17123f10b3b3f70,35,36),(0x57b020f2e5cafc,35,53),(0x9e983334528ac,35,55),(0xb1f96f58c68e78,36,36),(0x1f07cde81359c00,36,52),(0x16e9507a58f20e4,36,54),(0x12582fe3aa6b94,36,55),(0x4150e1182c340,36,58),(0xe1638ea4847bb4,36,59),(0xcd8eae62abbce,38,52),(0x8d55878c1710,39,47),(0x1064a87850c18,39,50),(0x33cc93a491ae0,39,58),(0x3bc88227c7592c,43,43),(0x1d6c60cd7a050,44,50),(0x13f6ef3a517ce72,44,52),(0x78116ccaf30fc8,44,53),(0x3ec98f4742570f,44,55),(0x353ee25e48ad8c,44,56),(0xcdb89fa93b3eac,44,58),(0x6371ace55e85a,45,47),(0xb7f4827adb661e,45,51),(0x437aceea98f284,45,53),(0x382db0212166dc,46,59),(0xa22ffa7dd64bfc,47,47),(0x6f68935600106,47,53),(0x66d87aa9fad166,47,54),(0x29ca565eff0b92,47,55),(0x760041df580150,52,52),(0xec0ff585d5760,52,53),(0x12d79b82a3c087c,52,54),(0x3920efcd7099d9,52,55),(0x1effd4a91b09d0,53,53),(0x3548746e78ac0c,53,54),(0x62a61f3c0459b6,54,58),(0x2a89b6a85a57a4,55,55),(0x6d26cc3e3fce4e,55,57),(0x20903d382ab69e,58,58),(0xd30887d2c47b3e,59,60),(0x7d73201ae98682,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 78
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t16620 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16620

namespace W113Vega13.C00.N16622
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16622
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16622.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2be4737f2415f67c9a8,0x110101001120,[.raw 2 0x35ddf5f 14 0x1390201380136012e020c02030a]⟩,⟨2,0x2520c16fd963eabee2,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x8e68ab120d9a696a0a,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x57631099f18dd8f2d8,0x102101110000,[.raw 2 0x37dd5ff 8 0x131020130020304]⟩,⟨2,0xcb6e8c88aa18224a4a,0x1201100111000,[.raw 2 0x1f5f57f 8 0x138020304012d02]⟩,⟨2,0x1f1e97a25a59511f88,0x120100111100,[.raw 2 0x37df55f 21 0x53805360f3402210220021a0218020d0f11012b02]⟩,⟨2,0xe6dea3d19028d318ca,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x5012c640bebbe7ae84,0x1012011000011,[.raw 2 0x1df5ff5 12 0x12b0201380133012c040308]⟩,⟨2,0xd636bc8827df5bd68,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x9a4e285beb3d0fe1fe,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x93f05eb1494105d8ee,0x12011000111,[.raw 2 0x3df5fd5 10 0x1330206040138020304]⟩,⟨2,0x1078c0e3247bc03b4a,0x210011001111,[.raw 2 0x3df5f55 8 0x12d020304013802]⟩,⟨2,0x3e8a963b1d12d745f4,0x120011000111,[.raw 2 0x37f5fd5 25 0x12d02143805370f36233414320f2b08180217320c32031e15]⟩,⟨2,0x6ffb37633a545cc87c,0x1001010110021,[.raw 2 0x1f775fd 14 0x1380136012e020c02030a013902]⟩,⟨2,0x4fc121277c1d9c0ce4,0x110201010001,[.raw 2 0x35fddfd 25 0x12f020f390a380f2e0a2b0a240219061802100a0c1e031415]⟩,⟨2,0x4b009f3867690b8c62,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,0x28963ccd22b617fc16,0x10011021111,[.raw 2 0x3df5f55 10 0x1360203020206013802]⟩,⟨2,0x239ed1bdf83c0666ca,0x120110101100,[.raw 2 0x37d775f 10 0x1340207040132020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16622.length) := [(0x2f9327cbbf3e392df68,3,33),(0x1d235fcbb259a0d56fc,3,38),(0x2bc5b9e6c31c40fe04,11,15),(0x374948693e40ac97f38,11,26),(0x55985e2be43ccb438,12,13),(0x905e3ba27e8429d4,13,24),(0x486137e5f3b92746be,13,45),(0xbc6465635acdbfacae,13,48),(0x623541463047f264b2,14,45),(0xc7bd4e86e1b51ca826,14,51),(0x3fde4ccd543b4cd15f6,14,56),(0x447341c22a59e65d08,15,26),(0x134233d3a8ec2b42b9a,15,45),(0x442122d065c064ab18,16,26),(0x588dc41672106f4ae4,16,48),(0x15436f1ffefe71b77b8,17,52),(0xc9f272e5784867f9aa,17,55),(0x6bc140d8e0ff046fe98,17,56),(0xc3109e18bb794f8b74,18,47),(0x21fc0ec11a69a92718,18,49),(0x1380e9ef7b06fdc2d2,18,54),(0x2137d6952a6300f8bae,18,57),(0x486fe4b65919c6eba,19,47),(0x2e700993bb68a5073d2,20,52),(0x132fa0002ce88db3972,21,54),(0x6862231b4a435fef4c,21,56),(0xd8b18b8a6f04caafda,23,43),(0x5c7d130db9ba330d7e,23,49),(0xf2cd710707ca46bdaa,23,52),(0x447290b8bab0414112,24,43),(0x14884395cb7feaf1b66,24,45),(0x11816829b89d1ed54a6,24,51),(0x25328c692f791885d28,24,52),(0x4c0559ce3073013aac,24,55),(0x9c1da80848934dca10,24,57),(0x3d83f27bcc9b19b335c,25,35),(0x250c14e7865c4d3e794,25,43),(0x1a5b7c963cc255697ee,25,47),(0x15dcacf086178a4d820,25,50),(0x192584553ac6a7d2d8c,25,54),(0x5f0f62a8efee63cc3a6,25,56),(0x164900973ca28db626c,26,26),(0xc8cb227728855496fc,26,35),(0x29c87ea287fc5e014a0,26,45),(0x16bde03373d9a06fdb2,26,52),(0x763ea37a9527f98244,26,56),(0x1462702c6f9227605cc,30,47),(0x35198d7204c66722cec,31,47),(0x40582815a79b3089dac,31,56),(0x7b431b5cc8af5ca7444,31,57),(0xa44742dd51a4ca2568,32,36),(0x233e5a79cf5d5f429a2,32,52),(0x21b14648016086ff354,32,55),(0x8c33a191a93cd9a354,32,56),(0x20d550c2844ab964c12,33,47),(0xbb6fbbe9c167e5611e,35,46),(0x10314e53fb59bcf83a0,36,38),(0x577ddd780da86435d,38,43),(0x31401b866136a71683,38,46),(0x2bc32dbfe091a05e9b,38,51),(0x3ce840fd45ba16f888,38,56),(0x5c80855d6ef2bcebd6,39,43),(0x450c7fbef6fb2f579,39,51),(0x52ebd831958a4b8693,40,47),(0x4475f4dc69fab22254,42,52),(0x75eb7c2b1fd823c04d,42,54),(0x239bc49e7f47a46da05,43,49),(0x371c726a7a819721e6c,43,53),(0x626b2f92279cc1dd3be,44,55),(0x62077aa1d841519c98c,45,51),(0xa6ae390fd4a811712b,48,54),(0xd04b4ceab0712c8aa6,53,55),(0x1740c37ad7e1e990130,57,57)]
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
theorem conclusion : AffineWireTree.Solves t16622 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16622

namespace W113Vega13.C00.N16623
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16623
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16623.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2ea60175d8daa0,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x1390135013406012d020304]⟩,⟨2,0x1bfce4fa20b548,0x1001100111200,[.raw 2 0x1f5f57f 12 0x13901350134020308012d02]⟩,⟨2,0x3d421e79be4f0,0x102100111100,[.raw 2 0x37df55f 12 0x1380133012c040308012b02]⟩,⟨2,0x40fcb67fcdfd70,0x1001010210001,[.raw 2 0x1f77dfd 25 0x13902053705350a3405320127142428230621041f02121e15]⟩,⟨2,0x27a8b0be42f10,0x102101110000,[.raw 2 0x37dd5ff 8 0x131020130020304]⟩,⟨2,0x16355fc4cd1240,0x102101111000,[.raw 2 0x37dd57f 8 0x131020304013002]⟩,⟨2,0x1568f2a3667aa8,0x110101021110,[.raw 2 0x35ddf57 14 0x13601350134020b02030a013902]⟩,⟨2,0x2653af49048980,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xfc1166cd5f7d0,0x120100111100,[.raw 2 0x37df55f 21 0x53805360f3402210220021a0218020d0f11012b02]⟩,⟨2,0x97d7bc7217488,0x1001010120001,[.raw 2 0x1f777fd 14 0x13902013601350134020b02030a]⟩,⟨2,0xedc9969c37dc0,0x210011001111,[.raw 2 0x3df5f55 8 0x12d020304013802]⟩,⟨2,0x213da903a8d4f0,0x110011000211,[.raw 2 0x35f5ff5 12 0x12d02013901350134020308]⟩,⟨2,0x1aa70f1580a778,0x1012011000011,[.raw 2 0x1df5ff5 12 0x12b0201380133012c040308]⟩,⟨2,0xffb265be95500,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12b02053805360f3402210220021a0218020d0f11]⟩,⟨2,0xdd0634033c5e8,0x120101010001,[.raw 2 0x37dddfd 32 0x12f020f380a371e360a35143405323c3002275a230a1804100a0c018c03501b]⟩,⟨2,0x77193900be240,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x4166542fbe010,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16623.length) := [(0x88370dbc116500,3,15),(0xd98936e21acf80,3,18),(0x524fdf6a2c2ef0,3,25),(0x1e4ec14f95ab460,3,26),(0x2067598513d72c0,3,32),(0xd32ea4360e7bd0,3,33),(0x53b329f96d3f650,3,36),(0xf9b7cbe73630e8,3,54),(0x46556da6d24ae98,3,56),(0x12a78b8c93222d0,3,57),(0x59b04deee6c6de0,11,12),(0x2b41fb82d2a7720,11,36),(0xa95f5e5fed0eb0,12,13),(0x204867d1f2aca0,12,15),(0x692190af052470,12,16),(0xadf43773b2ca30,12,24),(0x1f385dbb593d8,12,39),(0x15d1dd843c8bc10,12,53),(0x4415978df61c6b8,12,54),(0x8c41e059f866e8,15,52),(0x617809ae6985ac,15,55),(0x6920fa3fbc6010,16,35),(0x60e7dbd94e5c20,16,52),(0x27bf8860be46f8,18,44),(0xe29643d8de2160,18,54),(0x10f859cf141d8d0,18,56),(0x1c5aa386c52da8,19,54),(0x518d86f07d22a,21,55),(0x1ae0ab13b30b730,24,36),(0x25c1c77dd8c0f8,24,52),(0x850be56cc7aa28,24,55),(0x1284482c5823bf0,25,52),(0x1174d69bfff6c8,26,26),(0x15d1bed049e0f0,26,52),(0x126d0e462fb736,26,55),(0x4e8cec826dc280,26,56),(0x4db91172cdfca,27,55),(0x38f556e1953718,30,55),(0x6bcf78d9b49c80,31,36),(0xb0705de2051a48,32,52),(0x76faed0e27e90e,32,55),(0x8305be723fa68,33,33),(0x6a2694fb48910,33,35),(0x40af62feb70ab0,33,36),(0x386078ba56d558,33,44),(0x707d7992b9c950,33,56),(0x3daae4d146cb90,35,44),(0x16be93db388edb0,35,45),(0x3e1303be629dc68,35,53),(0x70da163a152a70,35,54),(0x6b04217b857198,36,44),(0x4a1eeb383d1bd40,36,45),(0x37f176f8ef46f68,36,54),(0x54b70ba97f218,38,52),(0x106bb4d7721fa,38,55),(0x503da90e61e3c,39,43),(0x509c6eff807a4,39,50),(0x82c5c046c0b9b,41,55),(0x14fbe40d22b41d0,43,54),(0x41f7009fc66523,44,55),(0x349ea8bb74fab8,45,53),(0x4512e66922da4c,46,54),(0x7d9bf8a60ef20,46,56),(0x4ac62f0a97e1fa,47,47),(0x4a390c2a1ca854,50,53),(0x1af57641c5192d4,50,54),(0xda4d643fd85308,50,56),(0x3723ab015c0b64,52,53),(0x49798cac5ef2bc,52,54),(0x6787c67d15083c,53,53),(0x63cbd73211fe7f,53,55),(0x1924d436b69d810,53,56),(0xb9e2fa817a55c6,54,55),(0x3bc2b6d8e1d961,55,55),(0x257b4e5717a115a,57,57)]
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
theorem conclusion : AffineWireTree.Solves t16623 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16623

namespace W113Vega13.C00.N16628
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16628
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16628.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x155d833e,0x110101000210,[.raw 2 0x35ddff7 19 0x13b0205370533052f0a23041a041802120f0f]⟩,⟨2,0x5bac9db,0x11211000011,[.raw 2 0x3d75ff5 14 0x1330131012b022402030a013a02]⟩,⟨2,0x3bab0f5,0x120110101100,[.raw 2 0x37d775f 10 0x1340207040132020c04]⟩,⟨2,0x371ddc6,0x1100110121100,[.raw 2 0x17d775f 8 0x13a020704013202]⟩,⟨2,0x7e2394b,0x1120110101100,[.raw 2 0x17d775f 19 0xa370534052f05250a2204180610190f013202]⟩,⟨2,0x4805133,0x1010210001111,[.raw 2 0x1df7f55 10 0x1300224020306013102]⟩,⟨2,0x84c643b,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x1ba1c53,0x1010010201111,[.raw 2 0x1df7f55 12 0x13002240223020308013102]⟩,⟨2,0x2ece322,0x1021001010011,[.raw 2 0x1f7ddf5 10 0x132020c040134020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16628.length) := [(0x73a23,0,0),(0xe7540,0,1),(0xe726c,0,2),(0xe7470,0,3),(0xe74a1,0,4),(0xe76d4,0,5),(0xe760f,0,6),(0xe75c5,0,7),(0xe75bb,0,8),(0xe76c9,0,9),(0xe747c,0,10),(0xe71bc,0,11),(0xe71a4,0,12),(0x73b33,1,1),(0xe7619,1,2),(0xe74d1,1,3),(0xe7454,1,4),(0xe73b5,1,5),(0xe75c9,1,6),(0xe73dc,1,7),(0xe733a,1,8),(0xe7444,1,9),(0xe74a4,1,10),(0xe76b6,1,11),(0xe74f1,1,12),(0x86dbda6,1,54),(0x3c90d4cd,1,55),(0x73a8b,2,2),(0xe74ad,2,3),(0xe73a8,2,4),(0xe7552,2,5),(0xe7725,2,6),(0xe744b,2,7),(0xe7563,2,8),(0xe7498,2,9),(0xe747f,2,10),(0xe74d2,2,11),(0xe73ee,2,12),(0x73a84,3,3),(0xe74dc,3,4),(0xe7527,3,5),(0xe74bd,3,6),(0xe74ef,3,7),(0xe74e2,3,8),(0xe754e,3,9),(0xe74db,3,10),(0xe7456,3,11),(0x1c5a365e,3,12),(0x18cf07b5,3,13),(0x1d98c4d0,3,24),(0x13a735eac,3,35),(0x16294d0f,3,43),(0x4169fca8,3,47),(0x2ebeb334,3,48),(0x78bc1632,3,50),(0x13d6d72f,3,52),(0x6e8a9e94,3,55),(0x73ab0,4,4),(0xe754a,4,5),(0xe74be,4,6),(0xe7577,4,7),(0xe7555,4,8),(0xe75a6,4,9),(0xe74e8,4,10),(0xe735b,4,11),(0xe740a,4,12),(0x73a62,5,5),(0xe722b,5,6),(0xe74ff,5,7),(0xe73e6,5,8),(0xe7509,5,9),(0xe750b,5,10),(0xe755c,5,11),(0xe75a2,5,12),(0x73a75,6,6),(0xe7378,6,7),(0xe72fc,6,8),(0xe72be,6,9),(0xe74d3,6,10),(0xe7889,6,11),(0xe7797,6,12),(0x73aaf,7,7),(0xe7522,7,8),(0xe74fd,7,9),(0xe7532,7,10),(0xe7413,7,11),(0xe74f7,7,12),(0x2eff7efb,7,52),(0x73ad5,8,8),(0xe732e,8,9),(0xe756a,8,10),(0xe7573,8,11),(0xe7773,8,12),(0x73b5a,9,9),(0xe74e4,9,10),(0xe74a5,9,11),(0xe73f0,9,12),(0x73a81,10,10),(0xe740e,10,11),(0xe7479,10,12),(0x73a3d,11,11),(0xe735e,11,12),(0x25f5d9b1,11,24),(0x76a55c93,11,43),(0x76dada2e,11,50),(0x6e10efe5,11,52),(0x73a71,12,12),(0x10254297,13,46),(0x2226d1b1,16,24),(0x2b3f7449,16,43),(0x14196d20,16,46),(0x1c4baa6,16,55),(0x55f697a3,16,57),(0xa53435c,18,59),(0x18dff5c8,24,34),(0x3b67a098,24,36),(0xedcb41b,24,51),(0x10d54e4f,25,43),(0xab54b14,25,51),(0x75c0ec4,29,43),(0x7824733,29,47),(0xc45027f,29,54),(0xaa32519,29,55),(0xa4d40f1,29,57),(0xd82a52b,31,43),(0x46655d7,31,52),(0x20ae9ab3,34,46),(0x2a7738cf,34,55),(0x1936ab097,35,36),(0x1a70155,35,39),(0x2b2ef6fe,35,51),(0x86dbbc9e,36,43),(0x7ea3daad,36,47),(0x2c4377cc,36,50),(0x11360dd4c,36,52),(0x60a52c1f,36,54),(0x4cf2e39d,36,55),(0x2962212c,36,59),(0x606c2e,39,43),(0x137dd72,39,50),(0x26deba5,39,52),(0x276037e,39,54),(0x1cd155e,39,57),(0x785ae5,40,52),(0xaba9af7,43,43),(0xc6e491,43,46),(0x1c1f8afe,43,54),(0x8778f31,43,56),(0x126bbcd1,43,57),(0x18227d57,46,50),(0x19052cf0,46,51),(0x2af9209a,46,52),(0x150c6794,46,54),(0x41d3600d,47,56),(0x146c046,49,49),(0x2d0bb0d8,49,52),(0x2f582e9c,49,56),(0x1d921648,49,59),(0x400620df,50,51),(0x2f7a8f9,51,51),(0x35add40,51,54),(0x39c0e3fc,51,55),(0x898c39f,51,57),(0x74f0794,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x16e7852,![2,-3,3,0,0,-4,-1,-2,1,1,0,2,4]),(0xb260bd7,![0,2,1,0,0,2,-3,2,-3,-4,0,1,3]),(0x165f7a,![38,-24,-19,2,13,16,-40,13,3,15,4,-22,-13]),(0xd6b89,![32,32,2,16,36,-39,6,-11,-20,-12,-5,8,-40]),(0x82ee7,![40,-11,18,5,12,-22,-38,-3,-22,-10,6,28,30]),(0x1e23dc5,![0,0,1,0,2,-4,1,-1,1,1,0,0,-1]),(75698,![2,32,16,-16,-25,-9,40,-19,-5,-35,-14,32,12]),(0x99eef,![13,20,6,5,-5,8,0,-10,-40,32,-8,8,-32])]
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
theorem conclusion : AffineWireTree.Solves t16628 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16628

namespace W113Vega13.C00.N16629
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16629
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16629.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x5b5e4,0x110101002110,[.raw 2 0x35ddfd7 6 0x13802013b02]⟩,⟨2,48079,0x11011020011,[.raw 2 0x3d75ff5 30 0x193b0196364b330196324b31022803271e1f141a1e181e0d02ac17013a02]⟩,⟨2,15262,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013a02]⟩,⟨2,20912,0x1010010201111,[.raw 2 0x1df7f55 25 0x53b0a39053605301e2414230218061602100a0c1915013102]⟩,⟨2,0x1e671,0x120110101100,[.raw 2 0x37d775f 10 0x1340207040132020c04]⟩,⟨2,75461,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d02013b0135013406]⟩,⟨2,87766,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,11641,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,67156,0x1100110121100,[.raw 2 0x17d775f 8 0x13a020704013202]⟩,⟨2,0x253b8,0x1120110101100,[.raw 2 0x17d775f 29 0xa3b053a1937193405300a2f052e14250a2408181210040f5519013202]⟩,⟨2,22445,0x1021001010011,[.raw 2 0x1f7ddf5 10 0x132020c040134020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16629.length) := [(1756,0,0),(1932,0,1),(1940,0,2),(2719,0,3),(2516,0,4),(2090,0,5),(2880,0,6),(1807,0,7),(2256,0,8),(2895,0,9),(2900,0,10),(2840,0,11),(1992,0,12),(2038,1,1),(2885,1,2),(1626,1,3),(2379,1,4),(2959,1,5),(2936,1,6),(2806,1,7),(1943,1,8),(1412,1,9),(1728,1,10),(2988,1,11),(2793,1,12),(33756,1,44),(0x357d3,1,52),(0x544c1,1,55),(1780,2,2),(2289,2,3),(2841,2,4),(2695,2,5),(1785,2,6),(2527,2,7),(2547,2,8),(2463,2,9),(1707,2,10),(2545,2,11),(2476,2,12),(1110,3,3),(2516,3,4),(2666,3,5),(1814,3,6),(2720,3,7),(2970,3,8),(2754,3,9),(2770,3,10),(1978,3,11),(2757,3,12),(0x208729,3,44),(0x2bc344,3,47),(0x358a1,3,54),(1538,4,4),(1650,4,5),(2557,4,6),(2060,4,7),(3014,4,8),(3070,4,9),(2325,4,10),(2393,4,11),(2071,4,12),(2071,5,5),(1961,5,6),(3128,5,7),(1373,5,8),(1743,5,9),(2299,5,10),(2873,5,11),(2609,5,12),(1747,6,6),(2280,6,7),(2609,6,8),(2264,6,9),(2682,6,10),(2620,6,11),(2455,6,12),(1676,7,7),(2292,7,8),(1832,7,9),(2540,7,10),(2154,7,11),(3343,7,12),(0x2747a,7,43),(0x148a4b,7,52),(1779,8,8),(3267,8,9),(2709,8,10),(1883,8,11),(2545,8,12),(1787,9,9),(2690,9,10),(2212,9,11),(1749,9,12),(1592,10,10),(2184,10,11),(2719,10,12),(1575,11,11),(2147,11,12),(0x283578,11,43),(0xc76a6,11,46),(0x145d8c,11,50),(0x2f9957,11,52),(0x3779fd,11,53),(1904,12,12),(64959,13,51),(0x3dd07,16,24),(0x3416d,16,52),(0x183090,16,57),(0x1a8c5,19,52),(0x1e7c6f,24,34),(0x887d3,24,36),(0x1dcd9,26,51),(0x37c11,29,47),(0x27fe7,29,52),(0x23239,29,54),(0x97825,29,57),(0x72a91,31,52),(0x112d90,34,55),(0x34629b,35,36),(2035,35,39),(0x62f5f,35,56),(0x4febb7,36,43),(0x43d3b9,36,44),(0x8048c,36,47),(0x23e9df,36,50),(0x3b81cd,36,52),(0x8af58,36,54),(0xe43de,36,58),(75734,39,43),(39935,39,46),(44151,39,50),(96090,39,52),(51396,39,53),(21395,39,54),(829,39,57),(0x56211,43,45),(0x12d8bc,43,46),(0x3a018,43,49),(0xc78d4,43,52),(0x15951f,43,54),(0x13d236,43,56),(0x2117b,44,51),(0x164521,44,56),(0x40e4e,46,49),(0x17b360,46,52),(0x114e92,46,54),(22745,46,55),(97029,47,51),(0x34fca,47,56),(0x22c2a,48,51),(0x63d45,49,50),(0x9e99c,49,52),(0x69e69,50,51),(0xc10e5,50,56),(0x2aaf9,51,51),(0xec902,51,53),(0xfdef3,51,54),(0x119d59,51,57),(0x1076b6,51,58),(0x1d2428,51,59),(0x12fe6c,52,59),(57495,54,56),(0x1360ab,55,59),(0x2476a,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(51040,![4,-3,2,0,-1,-2,0,-3,1,2,-1,2,1]),(528,![11,22,27,0,-10,6,-14,3,-27,-32,-12,24,40]),(1876,![0,26,-13,-7,4,-30,40,-5,7,-10,3,4,9]),(849,![23,-39,-6,12,21,-40,-1,-26,29,36,13,-9,-14]),(447,![35,-15,-40,2,-24,17,16,-6,-25,-5,27,14,-6]),(1873,![13,18,14,-20,12,2,6,-30,-16,7,-23,29,-40]),(2127,![11,-18,-3,-40,3,20,-28,6,10,1,-3,-9,-1])]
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
theorem conclusion : AffineWireTree.Solves t16629 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16629

namespace W113Vega13.C00.N16631
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16631
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16631.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x79b401ee2ee5ca5402e,0x1120100111100,[.raw 2 0x17df55f 10 0x134020c020406013a02]⟩,⟨2,0x10b321b2954bc64393f6,0x21011000011,[.raw 2 0x3f75ff5 10 0x13a020134020c020406]⟩,⟨2,0x68ba2c34a3a5b805fc8,0x11012000011,[.raw 2 0x3d77ff5 10 0x13a02012c020c020306]⟩,⟨2,0x2a6fbcfbe3b974f1ffc0,0x110101000210,[.raw 2 0x35ddff7 21 0x13b020b0405370533052f0a23041a041802120f0f]⟩,⟨2,0x320ad62e9cf26a8d912,0x110102000110,[.raw 2 0x35dffd7 23 0x13b020b04053a053705360a230219041804120a030f11]⟩,⟨2,0xccf17a7c9df0aa300aa,0x10210000111,[.raw 2 0x3df7fd5 12 0x1330224040131020c020306]⟩,⟨2,0x1243c18724ddeb5ff3e,0x10210001111,[.raw 2 0x3df7f55 12 0x13302240203060131020c04]⟩,⟨2,0x113b62e7bc4df6173aa,0x1021001010011,[.raw 2 0x1f7ddf5 10 0x132020c040134020704]⟩,⟨2,0x68e7e46d614cd51244,0x1010210001111,[.raw 2 0x1df7f55 10 0x1300224020306013102]⟩,⟨2,0x1a937692f9f20ae74468,0x120110101100,[.raw 2 0x37d775f 10 0x1340207040132020c04]⟩,⟨2,0x4f9116cbce406d4bdd2,0x1120110101100,[.raw 2 0x17d775f 19 0xa370534052f05250a2204180610190f013202]⟩,⟨2,0xe14cd8126435367648e,0x21001010011,[.raw 2 0x3f7ddf5 19 0x132020a370534052f05250a2204180610190f]⟩,⟨2,0xa6fb4aee50c402f5814,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0xa80a57f34a5bc68d6a8,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x2bde422c1f57dfc5da4,0x10012000111,[.raw 2 0x3df7fd5 17 0x13b01370136012e02090131020c020306]⟩,⟨2,0x2e261f1e570d68ddc44,0x1101102111000,[.raw 2 0x175f57f 17 0x131020c020306013b01370136012e0209]⟩,⟨2,0x5a68a745be89a1a9bbe,0x1010010200111,[.raw 2 0x1df7fd5 12 0x13002240223060131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16631.length) := [(0x28f4e786ec34c2e4f68c,3,13),(0xa66b163203a29bb44d8,3,33),(0xc67fa73867dc778554c,3,38),(0xf438ab6e6c57693908,3,40),(0x4c3090a62177f553c6e4,11,50),(0xe611e97ba6ce8cf8a0c,13,18),(0x1cfa9a9fc1b35eb5b80,13,29),(0x3df0c431b80ed35fbb08,13,51),(0x2fbba8d96f0b05aecbac,13,53),(0x8d37f9c54cb008c1d8e,13,57),(0x8d7f3e722dd44437522c,15,36),(0x108c2b0067a0daf3a50c,15,46),(0x1f1b37f1179d48b6ae0,16,24),(0x1628b8b65ec29d9c620,16,26),(0xa8b77f167304c4e7c8a4,16,35),(0x1f805fae5a7c3e9f9846,16,46),(0x12fddbeca0f2218c0c7a,16,52),(0xa5d71e43e424a2d7278,16,54),(0x4c027708a94b14036c50,16,55),(0x3d082d867a7e9d070fdc,16,57),(0x50b3f27f68e728cc4c,17,18),(0x349b667aee07b2ad3a0,17,56),(0x820008d6595259473e0,18,18),(0x59c075f13ba3517320,18,39),(0x240d649d02ddc996065e,18,49),(0x21e42fe8fc2244a97302,18,52),(0x221ab4940383b5cb5216,18,59),(0xdb2d0217c4be8b92a46,19,55),(0x512bee65cd6cdcf22b4,19,57),(0x902ff96eb8592b2f3ff4,22,36),(0x12b4a9c307f2e14d19c,22,46),(0x1dccc5c9e1cc8d0ad484,23,34),(0x2842775e6caaf01d3a10,23,52),(0x1a5cb3ac5e4035c77970,24,29),(0x5db66c3a91637dee230c,24,34),(0x8f65dcff3db5ade26ea,24,48),(0x28ff510fdd236df1b354,24,52),(0x68d6f3641853a1917e,25,58),(0xd8d4f92c4bec543818c,26,26),(0xcc008ef7bc5ef4cb4f4,26,51),(0x14a099c29190903c6f54,29,47),(0x229d5dd60db1f005e94,29,49),(0x1557e193394d317d9594,29,55),(0x53132a4138b5ea4e08fe,29,57),(0x3de0de840d568978be64,31,50),(0x318ff8d9f60739350aa,31,51),(0x25154a25186c038310ea,31,52),(0x74cfbcb042938bfd7c4,31,57),(0x7c21405c3be73ab054e,33,57),(0x359f57c5aefa206aa1ba,35,46),(0xbee2f1b1f9d7037cbf4,36,40),(0xd810df021915e47f6cb8,36,47),(0x4aaf7fbd52341d9b45d0,36,54),(0xa2c9ecba807c239e20f8,36,59),(0x99b6488327e8b0a190,39,50),(0x9986209ae24b4f35324,39,59),(0x2a4b44f24f47f35c49a,40,51),(0x21b50a7b3feed797114,40,58),(0x217ddbac0fe9df8a82,40,59),(0x1de34f21de142ecc717,42,52),(0x11308643bcc4651f32a,42,59),(0x8385888b1ae52aed7f0f,44,59),(0x25c9f18e9c71dc48a931,46,46),(0x5f55a0b51df99f65f6eb,46,51),(0x3d92ad9c6d1f65cf0d71,46,52),(0x5514b2b32e44139cdbe6,46,54),(0x61152da5b39a2ee978a,47,59),(0x1b9e3acc823c02e1d8c8,48,55),(0x3ef6579260f3abc002dc,49,49),(0x2c46a9baa981486b7b24,49,59),(0x193c7c864e97d186512c,51,51),(0xa8c80d082e3d21c87c2,52,52),(0x4267dbcb9f14fb3f920,53,53),(0x7efb55fa056cca9be6ee,58,58),(0xbb8f2fec770ab53a9af,59,59)]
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
theorem conclusion : AffineWireTree.Solves t16631 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16631

namespace W113Vega13.C00.N16633
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16633
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16633.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2cddf69d48b736bc8154,0x12011000011,[.raw 2 0x3df5ff5 10 0x13a02013b0135013406]⟩,⟨2,0x11bf4106a43e43fcc6896,0x21011000011,[.raw 2 0x3f75ff5 10 0x13a020134020c020406]⟩,⟨2,0x35a8de3bdd3af9ac5568,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0x127f89e8b5c8b88392296,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0xc540979d561052ef03ba,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,0x3737eb0320aa33eb1966,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x191989f2697e59ff3e24,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,0x3164c4dfd747865655ac,0x1120100111100,[.raw 2 0x17df55f 10 0x134020c020406013a02]⟩,⟨2,0x23b13c9f750ff512bdc4,0x120110101100,[.raw 2 0x37d775f 10 0x1340207040132020c04]⟩,⟨2,0x12e80a5220109d9662704,0x210010001111,[.raw 2 0x3df7f55 8 0x13c020131020c04]⟩,⟨2,0x4bbd2d79b1a8f804ef70,0x1210010001111,[.raw 2 0x1df7f55 8 0x13c020c04013102]⟩,⟨2,0x5ecfeff56102c5d4f838,0x120010001111,[.raw 2 0x37f7f55 25 0x13c02053614340f320f310f2b0a24022002190618320c1415]⟩,⟨2,0x55a223fdddc48c989288,0x101101210000,[.raw 2 0x375ddff 21 0x13102053c053905361e24142302180816140c1911]⟩,⟨2,0x561698e7d8a2130f9bc4,0x1021001010011,[.raw 2 0x1f7ddf5 10 0x132020c040134020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16633.length) := [(0x1eaa24856d58c42a02748,1,14),(0x1ff212102f55c2dea7ed6,1,44),(0xae0338e3ec4f40605c16,3,38),(0xa551d94d8cc41de77742,3,39),(0x7d40d81b4a54034bb2b8,3,44),(0x4809f1acec0249186ce0e,3,54),(0x10e3ab2dfdd31157533c0,12,18),(0x30cb9c5d4c64d912504c8,12,19),(0x79ee2cec710d1f721614,13,18),(0x6a5ef1b69865b2435f4a,13,46),(0x1ae14996c945c5bdc30b4,13,53),(0x48c5d75f29d7507961f2,13,57),(0x38ea2a4b6539f3f803c36,13,60),(0x1a59f21a9965c4c5e21a8,14,34),(0x3c381e4587f81972dadc,14,53),(0x7972722ab106c9032e420,15,36),(0x36aa4bb095976c19a7190,16,36),(0xd7e942f29c5e99330672,16,46),(0x1876097cbd4449568d1c,16,51),(0x1d19d6d483503bdd47134,16,57),(0x27976d93c1450b48b8b4,16,60),(0x107aeee59a8fdb94d4630,17,53),(0x441d0003695f19911c7be,18,49),(0xbc70904b2dfa12fb2ffa,18,50),(0x125535ae5dee1fd7aca38,18,54),(0x5724406df0b24c4a6064,19,53),(0x500e0837de36e9511e8,20,36),(0xaae5a9fec3614e71683c,22,25),(0x6c25d7eeed934e6473f0,24,24),(0x1b3645dda1171727d700,24,25),(0xb7c2dc35d62fab661c8,24,39),(0x22d3167d5d1e5684272b0,24,54),(0x289cf447d51a8741f852,24,58),(0x3d32074fdd19a9c16ef64,24,60),(0x7e49e72b00d02ae36848,25,26),(0x414ddcfb0ae013acc53c,25,46),(0x21166cedffed85cffdfb4,25,52),(0x2aed9c577458cc14ad17e,25,53),(0x47f89991589a7cadcff70,29,36),(0xa3c378f38819642bcb0c,29,47),(0x13159731f011177cad1c,29,49),(0x273f8764c4b47eae11474,29,58),(0x149d4ebe82302d6f46c40,29,60),(0xaa7dc34c8fd63adea282,31,50),(0xcc459ef560bbcf4f6838,31,52),(0x57b6b7c9a59cd3fd5584,33,36),(0x1e5a297753a1fe2b6e54,34,42),(0x8ea4d32b72a99ae01d41a,34,44),(0x2ce344e06da2102a7806,36,40),(0x5cf7a3a987d9f5e09948,36,41),(0x918622d96a1e59d6bfdde,36,50),(0x35321f66d3610cb79d1da,36,54),(0x275eeb07f211a68a86f0,38,56),(0x16c663727d5696d38b2e,39,50),(0x5d91000ee50e428f3af5,39,51),(0x5faf1f77ed97f5418a8c,39,52),(0x2a7c137ea3887de8e223,39,53),(0x15a22e23e7a0dbaf60d7,39,57),(0x1421ca299c2a020cd552,39,60),(0xebff2c38dd7974dc6da,40,52),(0x5ad56ccf2a9846ae313,40,58),(0x7bba039539ab93e491b,42,52),(0x4d03df1f2335c7d5cc147,43,43),(0x4570febe7a94fba0b6b1,44,53),(0x71ee1088aed12121c7d88,44,56),(0x4286d3e1325d91964b42a,46,49),(0xdcc8c276691584afd66,46,50),(0x8289bbc22cbdd2007593a,46,54),(0x63afc02a6674c9b1ed26b,47,56),(0x4e59e38bbf0502ecc6447,49,50),(0x24220b6a9994b26f0609d,49,51),(0x3708daefcc4c931de25f8,49,53),(0xac8117f641336df75a08,49,57),(0x1ba604e29f1d574875526,50,55),(0x1f6b2b5f0630c6384f3ea,51,58),(0x2ad3f0eeee9183a8433e3,51,60),(0x214de1b486ef84f60bd00,53,53),(0xcff15f887d87a8fd0613,58,58)]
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
theorem conclusion : AffineWireTree.Solves t16633 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16633

namespace W113Vega13.C00.N16634
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16634
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16634.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x47beff9ae8e92bc7a508,0x12011000011,[.raw 2 0x3df5ff5 10 0x13a02013b0135013406]⟩,⟨2,0xa04a7a33ef9897f7792e,0x21011000011,[.raw 2 0x3f75ff5 10 0x13a020134020c020406]⟩,⟨2,0x82804b3a41494a0f9054,0x110102001110,[.raw 2 0x35dff57 23 0x138020a3c053b053a0a370a2f052e0a23061904181913]⟩,⟨2,0x19b9b07db65c0796c366,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013c020304]⟩,⟨2,0xaaf1806ccb2d5e9c2e94,0x110201001110,[.raw 2 0x35fdf57 12 0x13802013c013b0133022408]⟩,⟨2,0x8d99e8208af62e21cf32,0x110210001111,[.raw 2 0x35f7f55 12 0x13b01380133022408013c02]⟩,⟨2,0x48334b57436b98312322,0x1120100111100,[.raw 2 0x17df55f 10 0x134020c020406013a02]⟩,⟨2,0xece7b5eb428e7fe5b6a8,0x120110101100,[.raw 2 0x37d775f 10 0x1340207040132020c04]⟩,⟨2,0x393fc47eab04450dd970,0x21001010011,[.raw 2 0x3f7ddf5 25 0x13202053b1437143405300f2514240a2206180a10040f4115]⟩,⟨2,0x54592828e1af69331be,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,0x456a1e9953353bb7fa9e,0x1021001010011,[.raw 2 0x1f7ddf5 10 0x132020c040134020704]⟩,⟨2,0xc33bf993d99eb2b8b1a8,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x1a320082d81b83a4974a,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x32d64bd082178aa9b19a,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13c020304012d02]⟩,⟨2,0x9e18d298eb17a687f00,0x10110000112,[.raw 2 0x3dd7fd7 12 0x133022404013c013b013906]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16634.length) := [(0xc8eb7cae38a47349ea64,1,14),(0x4a0cc4ac9cad617d7251a,1,44),(0x7f3e5adadd5a701ebac2,1,55),(0x8eed6259ef5fdfff9418,3,13),(0x65ff100939ce5b5da9a8,3,38),(0x58b940c9ff5e4e4a2735e,3,55),(0x1f18d507ac3d953576520,11,26),(0x2b3f7a0b5992096067418,11,29),(0x749ae020b0b16e1fe561e,11,53),(0x3f294626af3410ecb5e68,11,57),(0x1d4dec41a080dfb5aeaf2,13,48),(0x44d70cea4c861d8ad498,13,51),(0x5e6182a00bfd1bfbef58,13,53),(0x74fbe70233816a54ecb08,15,36),(0x15fb0beae366fcd4bc3b8,16,35),(0x10b5a5e46efaa0c8f6900,16,46),(0x58695fe5d688d2fb1236,16,48),(0x10934ee05e07f4252650,16,54),(0x4ca9cc388a346d176a39a,16,57),(0x2b09f820e8af999481452,18,47),(0x5953d4920187ce3407a4,18,49),(0x3775bf55eef10f1a7abe,19,57),(0x795ada48b3a84d80b8f8,21,36),(0x3561909d68d61e0bbe64,22,36),(0x1c8324f81fff6f3c447dc,23,52),(0x3cc2dc71eacdd5531c0dc,24,34),(0x85b38c391b479c77db4a,24,50),(0x21bc614e27dc0789ec50,24,58),(0x38db96ce6bacd0fcbd74,25,34),(0xacaae904f2945195b3b6,25,43),(0x1d5e58341b56779089f0e,26,59),(0x7e398d881c83c764729e,29,47),(0x66377699fafe3c9447f4,29,49),(0x2e2204fd67a32f446038,29,53),(0x1e814b5a4a1909085bd06,29,57),(0x16cc35f2aff4a666163e8,31,50),(0x27d606c84c89d2478c3f4,31,51),(0xa3c57045bc8eb0c72160,31,52),(0xcc31ea89796121a652c,31,57),(0xe4fb0704ed4a8d37ce98,32,36),(0x2af21f452759eb8b37b8,32,46),(0x31d31f1ad213b644b45e,33,57),(0x10669cd201eb80424f02,33,59),(0x4aa04326517b8002763c,34,39),(0x3c9dd98282cc41a7676,34,42),(0x3460c4f509dcac3d8c266,34,44),(0x5ba129bdccb0a063037ea,34,55),(0x211708109859ebfcc4f4c,35,36),(0x2126e0fd30ff0202ad836,35,46),(0x17962d405f0698abcca6,36,40),(0x3285e776bb3a5e910b02,36,41),(0x854353c801b79c737841c,36,52),(0x40b8a735ea5e7bda1f836,36,54),(0x4ca3b976df3a0dd186b,39,50),(0xe37d9d17f6109e58622,39,51),(0x2c77d4089ff8eb23e8a8,39,52),(0x1bcba1db0cab1e2af929,39,60),(0x18545465292c3a2b1a32,40,58),(0x54ab35162e78ddbfe03f,43,43),(0xf05478a7340d17ba2634,44,46),(0x1086036c79a77e04e586d,44,56),(0x1e83aae1ca217219cb048,46,46),(0x28701813ed952b12d1d5b,46,50),(0x384359790132a573f7653,46,52),(0x33070a62f584bd4ba716e,46,54),(0x78a6a52be4824974a16c,47,56),(0x15703647eec3c5ab45304,47,58),(0x4feb43340d0c31826467,51,51),(0x4e83a711c280c61b5ebf,52,52),(0x23a59655beff17ea2bdc0,53,53),(0x2b4cff1c328ce4d79deae,53,57),(0xadee10c87bcf9fc995a4,56,57),(0x1e9537aa65e3dbc99b814,57,59),(0x1dfc301f02c84ee2de2aa,58,58),(0x364379f21df9fbb67602,58,60),(0x1d286d68f385224d547a,59,59),(0x20b5abf81ea0fc98cadea,60,60)]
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
theorem conclusion : AffineWireTree.Solves t16634 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16634

namespace W113Vega13.C00.N16636
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16636
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16636.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x19bf5,0x110201000110,[.raw 2 0x35fdfd7 10 0x13a0201390203020006]⟩,⟨2,0x5ccf4,0x110101000210,[.raw 2 0x35ddff7 19 0x13a0205370533052f0a23041a041802120f0f]⟩,⟨2,14024,0x110201001110,[.raw 2 0x35fdf57 8 0x138020139020004]⟩,⟨2,0x1f01a,0x120101010001,[.raw 2 0x37dddfd 14 0x12f02013901380130022302030a]⟩,⟨2,11829,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩,⟨2,30423,0x1010210001111,[.raw 2 0x1df7f55 10 0x1300224020306013102]⟩,⟨2,11296,0x1001210101110,[.raw 2 0x1f77757 14 0x1390138012e020c02030a012f02]⟩,⟨2,0x1ba38,0x120110101100,[.raw 2 0x37d775f 10 0x1340207040132020c04]⟩,⟨2,80173,0x120100101100,[.raw 2 0x37df75f 23 0x134021936193505320a2b0128021a0816020f0a0d3c13]⟩,⟨2,847,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,29913,0x1120110100100,[.raw 2 0x17d77df 14 0x1390134012d020c080132020304]⟩,⟨2,81935,0x1120110101100,[.raw 2 0x17d775f 21 0xa3923372334012a01280a1818100a0f7811013202]⟩,⟨2,6607,0x1021010101110,[.raw 2 0x1f77757 14 0x13901380130022302030a012f02]⟩,⟨2,7134,0x1010010200111,[.raw 2 0x1df7fd5 12 0x13002240223060131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16636.length) := [(20221,0,0),(40452,0,1),(40793,0,2),(40129,0,3),(40693,0,4),(39786,0,5),(39326,0,6),(39979,0,7),(39746,0,8),(40210,0,9),(39988,0,10),(40768,0,11),(40240,0,12),(19961,1,1),(40595,1,2),(40119,1,3),(40083,1,4),(39693,1,5),(39738,1,6),(40045,1,7),(40169,1,8),(40628,1,9),(40086,1,10),(40322,1,11),(40470,1,12),(20850,2,2),(40127,2,3),(41233,2,4),(39339,2,5),(38418,2,6),(39792,2,7),(39384,2,8),(40603,2,9),(39773,2,10),(41502,2,11),(40475,2,12),(20064,3,3),(40129,3,4),(40124,3,5),(40128,3,6),(40136,3,7),(40133,3,8),(40105,3,9),(40097,3,10),(40110,3,11),(40145,3,12),(0xf19b5,3,13),(0x12236c,3,17),(0x19528,3,33),(32113,3,38),(0x2ecf35,3,50),(0x3e97c1,3,55),(21068,4,4),(38603,4,5),(39024,4,6),(39077,4,7),(40830,4,8),(39656,4,9),(39633,4,10),(41310,4,11),(41118,4,12),(20420,5,5),(41091,5,6),(40689,5,7),(40203,5,8),(40621,5,9),(40461,5,10),(39122,5,11),(39838,5,12),(20993,6,6),(40518,6,7),(40801,6,8),(39453,6,9),(40526,6,10),(38708,6,11),(39615,6,12),(20296,7,7),(39854,7,8),(40617,7,9),(40365,7,10),(39582,7,11),(39855,7,12),(20390,8,8),(38974,8,9),(40073,8,10),(39876,8,11),(40087,8,12),(20390,9,9),(40140,9,10),(40397,9,11),(39736,9,12),(20134,10,10),(39746,10,11),(39888,10,12),(20657,11,11),(40647,11,12),(0x8df11,11,24),(0x19244e,11,35),(0x39538b,11,50),(0x2419e3,11,53),(0x1111ee,11,55),(20164,12,12),(0x12d96c,12,46),(0x43713,12,55),(0x86215,12,56),(0xd9c4c,12,58),(6952,13,18),(0x4ea09,13,46),(0x45e4d,16,35),(0x50f5a,16,52),(0x71f7e,16,55),(0x47169,17,57),(12653,18,51),(0x613b0,18,52),(0x277fd,18,57),(0x1e537,18,58),(0x45a83,19,52),(0x1f8b5,24,29),(0x95485,24,34),(0x1e6b5f,24,36),(0x38526,24,43),(0x65f26,24,51),(0x1055f3,24,52),(0x6a389,24,57),(0x2c3d0,25,58),(0x52864,26,51),(0x2fc21,27,52),(16950,28,52),(55160,29,50),(0x868dd,29,55),(0x541ac,31,52),(0x9998e,34,46),(0xafdc1,34,52),(0xc4ee0,34,55),(0x5ec350,35,36),(0x11c4c5,35,51),(0x125d82,35,56),(0x1ce4e3,36,50),(41223,36,54),(0x16add2,36,55),(0x24e8a,43,55),(0x45802,43,57),(0x14cd0c,43,58),(0x12950a,46,52),(0x284a3,46,54),(0x147f9d,47,47),(99015,47,50),(0x629d0,47,56),(0x41266,47,58),(0x10705a,48,55),(44189,49,52),(0xf05d3,49,58),(0x168311,50,51),(0xef92b,50,56),(0x1bfe23,50,57),(3365,51,51),(0x709d1,52,52),(0x55959,53,57),(0x623ab,54,56),(0x4b67a,54,58),(0x13223b,55,57),(25548,56,56),(0x20f284,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(35222,![2,1,4,0,4,-3,-4,-2,-1,0,-1,3,2]),(685,![17,8,37,0,39,-28,-40,-16,-6,3,-11,35,15]),(161,![15,-40,12,0,-29,-32,6,-11,35,37,2,-11,29]),(836,![10,-13,-22,0,19,-4,6,-18,1,28,5,12,-40]),(38,![8,7,21,0,-35,14,-22,19,-39,40,4,5,-13])]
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
theorem conclusion : AffineWireTree.Solves t16636 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16636

namespace W113Vega13.C00.N16637
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16637
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16637.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x36cdf,0x110102001110,[.raw 2 0x35dff57 10 0x13802013a012c012b06]⟩,⟨2,0x2a44a,0x110101002110,[.raw 2 0x35ddfd7 6 0x13802013a02]⟩,⟨2,20445,0x110101001210,[.raw 2 0x35ddf77 10 0x13802013a0130012c06]⟩,⟨2,0x1e2e4,0x120101010001,[.raw 2 0x37dddfd 14 0x12f02013a01390238013002230a]⟩,⟨2,18715,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,20014,0x1001010112001,[.raw 2 0x1f775fd 6 0x13a02013802]⟩,⟨2,0x31fbc,0x120110101100,[.raw 2 0x37d775f 10 0x1340207040132020c04]⟩,⟨2,14777,0x1010010201111,[.raw 2 0x1df7f55 14 0x13a01380130022402230a013102]⟩,⟨2,7394,0x1001210101110,[.raw 2 0x1f77757 14 0x13a01390238012e020c0a012f02]⟩,⟨2,97839,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,53331,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13a0135013406012d02]⟩,⟨2,942,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,34967,0x1120110101100,[.raw 2 0x17d775f 21 0xa3923372334012a01280a1818100a0f7811013202]⟩,⟨2,5615,0x100102111100,[.raw 2 0x37df55f 10 0x13a0138012c06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16637.length) := [(9187,0,0),(17750,0,1),(17708,0,2),(19052,0,3),(18843,0,4),(18341,0,5),(18832,0,6),(18200,0,7),(18318,0,8),(18185,0,9),(18142,0,10),(18988,0,11),(18593,0,12),(9177,1,1),(18248,1,2),(18552,1,3),(18545,1,4),(18607,1,5),(18620,1,6),(18128,1,7),(18618,1,8),(18331,1,9),(17824,1,10),(18406,1,11),(18821,1,12),(0xe1990,1,44),(54316,1,52),(0x10498a,1,55),(9068,2,2),(18738,2,3),(18525,2,4),(18629,2,5),(18796,2,6),(18088,2,7),(18614,2,8),(18297,2,9),(17710,2,10),(18628,2,11),(19241,2,12),(8825,3,3),(17621,3,4),(17953,3,5),(17762,3,6),(18730,3,7),(17878,3,8),(18411,3,9),(19128,3,10),(0x47e9c,3,11),(17515,3,12),(0x2cacc,3,44),(0xb29dd,3,51),(0x23f75a,3,53),(9170,4,4),(18000,4,5),(17707,4,6),(18531,4,7),(18259,4,8),(18422,4,9),(18941,4,10),(17543,4,11),(16774,4,12),(9157,5,5),(18103,5,6),(18399,5,7),(18245,5,8),(18436,5,9),(18409,5,10),(18087,5,11),(18374,5,12),(8932,6,6),(18612,6,7),(17982,6,8),(18369,6,9),(18912,6,10),(18020,6,11),(17905,6,12),(9111,7,7),(18404,7,8),(18277,7,9),(18080,7,10),(18736,7,11),(18763,7,12),(9187,8,8),(18423,8,9),(18464,8,10),(17854,8,11),(17885,8,12),(9172,9,9),(18177,9,10),(18355,9,11),(18496,9,12),(8989,10,10),(19058,10,11),(18831,10,12),(9051,11,11),(17883,11,12),(0x2363da,11,50),(0x38061e,11,53),(0x151f0d,11,58),(9338,12,12),(0x363fb,12,49),(0x1c672d,12,51),(0x465e3,12,56),(0x28821,13,46),(0x5c8a3,13,58),(0x1de3a,14,56),(0xa27f4,16,52),(0x68882,16,55),(18967,18,51),(0x2cab3,18,52),(21105,23,52),(0xf9d78,24,36),(0xff90d,24,52),(0x8ec22,24,58),(0x6edb4,25,57),(0x65c62,26,51),(0x47248,29,44),(31859,29,47),(96068,29,53),(0x887d9,29,55),(0x24017,30,52),(0xd9c3d,31,52),(0x39e65,33,52),(0x455e7,34,52),(0x2efb0e,35,36),(0x2514f5,35,46),(0xa3857,35,51),(0x2d20ba,35,56),(39564,35,57),(0x1fce20,36,44),(0x12044a,36,50),(0xb5276,36,52),(0x67a29,36,53),(0x8989a,36,54),(0x157e94,36,55),(3948,39,43),(0x514be,43,43),(98481,43,44),(75385,43,46),(0xd90c8,43,57),(0x6a708,44,56),(0x72c0b,44,57),(0xce4a6,45,56),(0x73f9c,46,50),(77705,46,54),(0x9078a,46,57),(0x126b12,47,50),(0xc0005,47,58),(0x121fa3,48,56),(0x1ac2d1,49,52),(0x25558,50,51),(0x27280e,50,56),(0x193fe9,50,57),(0xab0c7,50,58),(0x59e6d,51,53),(0x200394,52,58),(0xca7d8,53,56),(0xc76f5,53,57),(0x61304,54,56),(0x463dc,54,58),(0xe5d27,55,58),(0xab175,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(711,![19,21,29,-2,34,-19,-40,-19,-8,-7,-3,30,19]),(75720,![1,-3,1,1,-1,-3,-1,-1,3,4,0,-1,1]),(1081,![12,-10,-19,7,31,-11,-2,-2,3,-2,8,-1,-40]),(376,![40,-26,-14,19,-24,-13,13,14,-31,-8,27,36,15]),(722,![26,19,29,-40,-38,-12,-31,18,-17,6,34,-31,-37])]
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
theorem conclusion : AffineWireTree.Solves t16637 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16637

namespace W113Vega13.C00.N16639
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16639
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16639.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1c576,0x112011000011,[.raw 2 0x35f5ff5 16 0x1390131012b06013801350134020308]⟩,⟨2,53670,0x1012011000011,[.raw 2 0x1df5ff5 16 0x12b020139013801350134013102030c]⟩,⟨2,0x2975c,0x110010001211,[.raw 2 0x35f7f75 27 0x139020a3805371435193405320a2c0a2b04190218021702111917]⟩,⟨2,0x30a64,0x210010001111,[.raw 2 0x3df7f55 8 0x139020131020c04]⟩,⟨2,37506,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,15358,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,1363,0x110100201110,[.raw 2 0x35dff57 27 0x1340201040f380a37053205310a2c0a2b0a230419021804172315]⟩,⟨2,0x3137d,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,22543,0x1002100111100,[.raw 2 0x1fdf55f 16 0x1380135013402030801390131012b06]⟩,⟨2,81906,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,36318,0x120100101100,[.raw 2 0x37df75f 23 0x134021936193505320a2b0128021a0816020f0a0d3c13]⟩,⟨2,26387,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,38177,0x1120110101100,[.raw 2 0x17d775f 26 0x19384b374b34192f022a022801261e1846100a0f029315013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16639.length) := [(500,0,0),(1347,0,1),(1403,0,2),(1106,0,3),(1250,0,4),(1340,0,5),(1189,0,6),(1296,0,7),(1729,0,8),(1185,0,9),(1131,0,10),(1130,0,11),(1132,0,12),(607,1,1),(1244,1,2),(1323,1,3),(1315,1,4),(1225,1,5),(1242,1,6),(1323,1,7),(1142,1,8),(1296,1,9),(1310,1,10),(1229,1,11),(1191,1,12),(0x3b225e,1,44),(0x80efd,1,51),(0x251129,1,53),(0xa5fe5,1,55),(0x103017,1,56),(629,2,2),(1389,2,3),(1375,2,4),(1171,2,5),(1378,2,6),(1177,2,7),(1050,2,8),(1242,2,9),(1346,2,10),(1339,2,11),(1355,2,12),(618,3,3),(1600,3,4),(1158,3,5),(1519,3,6),(1012,3,7),(1583,3,8),(1047,3,9),(1083,3,10),(1270,3,11),(1550,3,12),(0x6aac6,3,13),(0x55344,3,16),(0xe1c8a,3,24),(0x2d8ea,3,39),(0x2f280,3,44),(0x6b46d,3,47),(0xefe16,3,49),(0x1e2a26,3,52),(0x57937,3,53),(0x5ed969,3,54),(0x10cfd9,3,56),(494,4,4),(1206,4,5),(1299,4,6),(1360,4,7),(732,4,8),(1320,4,9),(1653,4,10),(1434,4,11),(1120,4,12),(688,5,5),(1147,5,6),(1384,5,7),(1375,5,8),(1373,5,9),(1229,5,10),(1204,5,11),(1218,5,12),(739,6,6),(1261,6,7),(1002,6,8),(1228,6,9),(1366,6,10),(1339,6,11),(1421,6,12),(546,7,7),(1636,7,8),(1240,7,9),(1039,7,10),(1330,7,11),(1452,7,12),(171,8,8),(1703,8,9),(1760,8,10),(1411,8,11),(956,8,12),(620,9,9),(1058,9,10),(1209,9,11),(1354,9,12),(0x7cd71,9,57),(473,10,10),(1197,10,11),(1459,10,12),(552,11,11),(1240,11,12),(0x20e5be,11,50),(0x228e0,11,57),(644,12,12),(29876,12,39),(0x5a18c,12,49),(0x1c7741,13,36),(0x7f445,13,57),(0x346ac,14,50),(0x93812,16,36),(0xb2548,16,43),(0x7d0f3,16,46),(0x29e79,17,57),(9667,18,39),(0x2acc0,18,49),(0x3e143,19,49),(42390,20,57),(0x94509,24,36),(9014,24,46),(0x22ed8,24,53),(33288,28,57),(0xc3d1e,29,36),(0x94f0e,29,43),(0x21ebf,29,49),(0xab1d9,29,57),(41718,35,39),(0xbe771,35,57),(0x10f989,36,47),(0x39ed3,36,49),(0x5d33ea,36,52),(0x2d5ffa,36,54),(0xb9239,36,56),(15970,39,46),(37774,39,48),(48477,39,50),(0x22750,39,52),(68992,39,53),(29133,39,55),(40071,39,56),(18551,39,57),(0x5dc20,43,43),(0x9d575,43,49),(0x1c26c,43,50),(0x1c5d3c,43,54),(0x1ebfc1,46,54),(0xccd32,46,56),(0x9cfef,47,50),(0x7e188,48,57),(0x19f9c0,49,50),(0x2fda5a,49,52),(0x13e262,49,53),(0x3f203,50,55),(0xda652,50,56),(0x54a79,52,53),(0x169447,52,54),(0x623a8,52,55),(0x1d6d7a,52,57),(0x2e2d8,53,53),(0xcf884,53,54),(0x4a444,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1492,![23,17,-12,-9,-9,9,-1,-33,-3,-1,-1,40,28]),(212,![24,-1,-24,-34,-20,26,-40,16,24,20,-10,-8,-24]),(646,![13,-4,-5,17,-20,0,-5,13,-40,14,22,7,-11])]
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
theorem conclusion : AffineWireTree.Solves t16639 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16639

namespace W113Vega13.C00.N16643
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16643
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16643.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,38516,0x110121001110,[.raw 2 0x35ddf57 12 0x13c013b012c020308013802]⟩,⟨2,23860,0x110210001111,[.raw 2 0x35f7f55 12 0x13b012f012e020308013902]⟩,⟨2,0x2581f,0x110101021110,[.raw 2 0x35ddf57 12 0x13b0132012c020308013802]⟩,⟨2,10037,0x1100120111100,[.raw 2 0x17df55f 12 0x13b0138012c020308013c02]⟩,⟨2,77125,0x1010210001111,[.raw 2 0x1df7f55 10 0x1300224020306013102]⟩,⟨2,55563,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,14359,0x1001010120001,[.raw 2 0x1f777fd 12 0x13802013b0132012c020308]⟩,⟨2,0x245e9,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x13802013c013b012c020308]⟩,⟨2,1848,0x1110120001110,[.raw 2 0x15dff57 12 0x13b02013c0138012c020308]⟩,⟨2,29292,0x1001210101110,[.raw 2 0x1f77757 12 0x13b0139012e020308012f02]⟩,⟨2,0x19757,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020139020304]⟩,⟨2,42279,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013902]⟩,⟨2,77742,0x12011000011,[.raw 2 0x3df5ff5 14 0x13c02013801350134020b02030a]⟩,⟨2,16688,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304012d02]⟩,⟨2,49800,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013c02]⟩,⟨2,95912,0x1102100111100,[.raw 2 0x17df55f 14 0x13801350134020b02030a013c02]⟩,⟨2,14827,0x1001010210011,[.raw 2 0x1f77df5 10 0x1380201040134020604]⟩,⟨2,45273,0x120110101100,[.raw 2 0x37d775f 10 0x1340207040132020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16643.length) := [(4903,0,0),(9596,0,1),(9941,0,2),(9625,0,3),(9481,0,4),(10234,0,5),(9728,0,6),(10520,0,7),(10272,0,8),(10083,0,9),(9843,0,10),(9620,0,11),(10055,0,12),(4929,1,1),(10005,1,2),(11017,1,3),(10993,1,4),(10340,1,5),(9740,1,6),(9488,1,7),(10198,1,8),(10119,1,9),(9273,1,10),(10130,1,11),(10957,1,12),(0x1f69c,1,24),(0x2984c6,1,35),(38015,1,38),(0x10aaef,1,50),(0x41000e,1,53),(0xc96b0,1,54),(0x1e4870,1,55),(4724,2,2),(10831,2,3),(11002,2,4),(9973,2,5),(10033,2,6),(9483,2,7),(10084,2,8),(9529,2,9),(10322,2,10),(9635,2,11),(10476,2,12),(0xb6a5e,3,3),(9545,3,4),(10562,3,5),(9641,3,6),(9866,3,7),(9153,3,8),(10790,3,9),(9628,3,10),(10361,3,11),(0x2ff4d3,3,12),(0xfd122,3,13),(50884,3,17),(0x31441,3,24),(0xe008a,3,47),(0x301ae8,3,52),(0x43fc0c,3,56),(0x44d72,3,57),(4616,4,4),(10711,4,5),(9389,4,6),(10245,4,7),(8983,4,8),(11158,4,9),(9472,4,10),(10257,4,11),(9476,4,12),(4952,5,5),(10010,5,6),(9464,5,7),(9587,5,8),(9628,5,9),(10281,5,10),(10112,5,11),(10045,5,12),(5212,6,6),(10154,6,7),(10192,6,8),(10109,6,9),(9949,6,10),(9890,6,11),(10079,6,12),(4997,7,7),(10478,7,8),(9269,7,9),(10423,7,10),(9946,7,11),(9899,7,12),(4921,8,8),(10254,8,9),(10391,8,10),(10111,8,11),(8929,8,12),(4834,9,9),(10186,9,10),(10268,9,11),(10178,9,12),(4540,10,10),(9999,10,11),(10652,10,12),(4846,11,11),(10099,11,12),(0xccebb,11,36),(0x29748b,11,50),(0xca551,11,53),(4573,12,12),(0x108702,12,49),(0x4b3b3,12,53),(0x58d9b,13,36),(88189,13,52),(0x294e8,14,59),(0x5c050,16,59),(0x35e42,17,52),(0x25e9d,19,54),(22177,19,59),(30094,21,59),(85099,22,59),(0x2385f,23,52),(0x20b7f,24,52),(0x441c9,26,59),(0x621e3,29,52),(0xdc1ce,30,52),(0x4251a,31,52),(0x6dc53,31,59),(0x2e2b9,33,52),(0x5655b,33,59),(0xf66c6,35,46),(0x240fd,35,53),(0x13b4fa,35,59),(0xbf744,36,49),(0x4dafd,36,50),(0xdf9ec,36,54),(5520,38,52),(43797,39,50),(0x5a2eb,43,53),(0xe7806,43,54),(0x6311b,45,50),(0xe8bf2,46,54),(0x192b2,46,56),(0x187c43,46,59),(0xb109c,47,50),(0x342d6,49,52),(0x53e8c,49,53),(0x32c79,50,53),(0x36369,50,58),(0x104de9,52,53),(0x6182d,52,59),(0x8640d,53,59),(0x728b4,54,60),(0x151da9,55,59),(0x94912,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(949,![13,2,-8,-1,18,-3,-40,13,8,6,-7,4,-18]),(1186,![20,5,21,-5,1,-17,11,-13,-6,3,-15,40,-10]),(574,![8,-14,-23,8,40,-13,8,-25,33,-30,1,7,26]),(43038,![4,-1,2,0,2,-2,-4,2,0,-1,-2,1,-2]),(730,![4,-5,8,1,-4,28,-19,15,-31,-26,17,-40,18]),(420,![18,-40,-20,-34,-34,-22,15,30,32,-22,15,-15,-12]),(47153,![1,-2,-2,4,4,-2,1,-1,1,-2,1,-1,1]),(454,![10,-19,-25,40,37,-16,8,-11,13,-23,12,-8,14]),(580,![13,29,-6,-5,2,-15,7,-10,-20,-11,40,2,-34])]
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
theorem conclusion : AffineWireTree.Solves t16643 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16643

namespace W113Vega13.C00.N16645
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16645
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16645.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x12dfd1c1d51684b9167740,0x110210001111,[.raw 2 0x35f7f55 8 0x13d020004013902]⟩,⟨2,0x24bbeff8aa34259726f294,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304012d02]⟩,⟨2,0x3e331adaa3ec87edfa4eb2,0x1100100121100,[.raw 2 0x17df75f 32 0x13c02643d01af364b3301e13232314b2e012704260a1a3217320d320303a919]⟩,⟨2,0x364b7051d9aa4391f06608,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x23f7ecf95d2c5009ab1a90,0x120100111100,[.raw 2 0x37df55f 23 0x53d053c05380a3405320420021d021a020f1413012b02]⟩,⟨2,0x331b9f9d18991bebbbf04,0x1002101111000,[.raw 2 0x1fdd57f 10 0x1390203040133020b04]⟩,⟨2,0x170ed7f94b7fc8bd70faf4,0x110210001110,[.raw 2 0x35f7f57 27 0x13d0219390538053705320530052f0a2e14240221021606121e17]⟩,⟨2,0x2a513c97c2cd3ab43e8b48,0x110120001110,[.raw 2 0x35dff57 35 0x13d02193a7d3902933801fa3764323231642e322c012804261420018c19321705bc1b]⟩,⟨2,0x30341252f513ba9bacf75e,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x13902013d020004]⟩,⟨2,0x2418e93e5c56a09c4dc45c,0x110101021110,[.raw 2 0x35ddf57 29 0x193d1e3c0537143605351e320531052c01270821041114033219013802]⟩,⟨2,0x3973ddbfeb1464730e8892,0x120110001110,[.raw 2 0x37d7f57 25 0x13d02053c193905380a3705340f320f2f14230816020d1e15]⟩,⟨2,0x45f206fd2424185686588e,0x110101020001,[.raw 2 0x35ddffd 14 0x12f02013d01380135022302030a]⟩,⟨2,0x1238c351e45db5728aa342,0x120101010001,[.raw 2 0x37dddfd 14 0x12f02013b01390133022302030a]⟩,⟨2,0x495f4022e973d9a63bf4d4,0x1001020110001,[.raw 2 0x1f7f5fd 25 0x13802193d0537143605350531052c0127081f041114033215]⟩,⟨2,0x737fa1cef2f6cacaac816,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013c012e012b020308]⟩,⟨2,0x623cf62070599f36c552c,0x110101011002,[.raw 2 0x35ddd7f 12 0x12f020304013c012e012b06]⟩,⟨2,0x173c9594a9c0efa34c6818,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,0xf5185df2aaf2e167147a8,0x110121000110,[.raw 2 0x35ddfd7 12 0x13d0139012d060138020304]⟩,⟨2,0x12c486befe64731c606cf4,0x1001100111200,[.raw 2 0x1f5f57f 12 0x13c01390133020308012d02]⟩,⟨2,0xa7180a7182da1144c4806,0x11211000011,[.raw 2 0x3d75ff5 31 0xf3d0f3a143905330a320f2e0f2b0a24021f041d021702141e03231b013c02]⟩,⟨2,0x523bc92eb15af369da4e12,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020139020304]⟩,⟨2,0xc62ba011aa6888490437c,0x1021011000011,[.raw 2 0x1f75ff5 23 0x12b02053d053c05380a3405320420021d021a020f1413]⟩,⟨2,0x18713402e4ce4081727630,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0x74452d7725fbfd7b28472,0x1012010001111,[.raw 2 0x1df7f55 8 0x130020304013102]⟩,⟨2,0x1090fc8820955df4589d00,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x24176e41f24785fe34567e,0x1001010210011,[.raw 2 0x1f77df5 10 0x1380201040134020604]⟩,⟨2,0xee2ace940db9c7ca328a,0x1001010211011,[.raw 2 0x1f77d75 14 0x138020302010601390134012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16645.length) := [(0x3ab28d6f1c5698d64e3002,3,38),(0x49d539eeeaac619a26a8f0,3,40),(0x44e069d3c481a12c64c38e,13,50),(0x19cb132eaf05005130efe0,13,51),(0x12354fb2b4987e8ec8c0a,13,60),(0x5530e859039959fce18f84,14,14),(0x607763a4756de77d7223f6,14,53),(0x216771a4ebf471a00e306c,14,61),(0x3bfa8b7c33bc78f59a1838,15,52),(0xa9de08adb61f7e27fc7024,16,52),(0x5e1cdb4a744602e5198abe,17,60),(0x15328f72959006427116a34,18,50),(0x20875284d4f76da62b490e,19,55),(0xc2152f1d9f7227f4c6c5d0,19,60),(0x59770249c78ea256be5db4,20,35),(0x782e8e55257851c3c48c62,22,54),(0x56694a39d775efbe3fd128,22,56),(0x1632a52ee11e87b2c6b744,22,60),(0x7243d0e8e4cdc6013c20fa,23,52),(0x929ccc83269969ab805332,23,56),(0x2ace511be33e12235194c6,24,56),(0x19bb44f8cbcaa1aeafe076,25,51),(0x166116c7ac98274d3a3f2ac,26,35),(0x3ff7c1b8e3b32db4df8dc6,26,51),(0x1984367f322ac345801235c,26,60),(0x29ee9a40c19272e8e4a942,26,61),(0x8f3697151f512d150bea30,27,50),(0x480c1e6221fa6df893714e,27,61),(0x3b4e49fdf7fe74c5300d84,29,49),(0x26adff3ae3f7186909fa36,29,50),(0x5464fc1ffcf1707fe1e4f8,29,55),(0xff3669ff146f4491abb8f2,29,60),(0x3d63abedac452fe4a202de,31,54),(0xe875a1116c47c48992bb58,32,52),(0x2948379c682c95a45d2032,33,50),(0xc2eaa0d91a03488fe5dde2,33,52),(0x2ee4d572f9c0b7ec9b2e94,33,60),(0x12fd4f6222ba52681439dd8,33,61),(0x375142c53aa8f2dc66838ac,35,53),(0x3f60bf7802a6bf5c19156c,36,38),(0x377e2fa135e64447e993e78,36,54),(0x1975c7cde826cd7851b5d,38,46),(0x205674fd466669ab7d4699,38,52),(0x12eca11e8e365c1ea506eb,39,46),(0xf567a423cd70c84156fc3,39,53),(0x926e19e2c99af1f3b4162,39,57),(0x643a25b5ca45b1ab8d860,40,43),(0x364a050b63c1b1602c24c,40,50),(0x438d700bf3f80f4b97354,40,56),(0x2fde708b68c01e10726be7,41,50),(0x175d74b191a5acae4a66b5,42,52),(0x204daac48d09e207b998af,42,61),(0x535dd8f9b8471dd6adcadd,43,43),(0x3503b51c20d3e6f328432a,45,51),(0xaa2ba43ee8781f370d4835,45,61),(0x9fc39afe253ca0f170cc09,46,46),(0x1ac2d67ddcf88445f4ac70e,46,54),(0x17eac116423c97965f07b0d,46,61),(0x12c680876e0d1515553f03,48,55),(0x335cfe4b9ccb53de500699,49,49),(0x6bd06ec3c6b0ad76267c17,49,53),(0x9015c7676f00a8bbd096c7,54,54),(0xa56f7d69a3735bb1abdfa9,55,59),(0x12f053aa79905cfece87e17,57,57),(0x31597dced6b8279a8739d5,58,58)]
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
theorem conclusion : AffineWireTree.Solves t16645 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16645

namespace W113Vega13.C00.N16646
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16646
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16646.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x564839e0acc30cee,0x1100100121100,[.raw 2 0x17df75f 36 0x13c02058a3602f73304a63202c53109280b275a1f5a1a6e18141701820d01c80309e219]⟩,⟨2,0x1f7265efa649e7eb4,0x110110201100,[.raw 2 0x35d7f5f 10 0x134020704013d020104]⟩,⟨2,0xc79ed0a62fb741a8,0x120101010001,[.raw 2 0x37dddfd 14 0x12f02013b01390133022302030a]⟩,⟨2,0x10541e01659be1858,0x1001100111200,[.raw 2 0x1f5f57f 12 0x13c01390133020308012d02]⟩,⟨2,0x1e66a6302fd03c74,0x110110200110,[.raw 2 0x35d7fd7 27 0x53a05380f360534193314310a2e142c041d1a103715013d020304]⟩,⟨2,0x757e51cdc5ae23b6,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13902012d020304]⟩,⟨2,0x107c45b53e71e92,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304012d02]⟩,⟨2,0x2389758d83d19064,0x110210001111,[.raw 2 0x35f7f55 12 0x13b012f012e020308013902]⟩,⟨2,0x5880fd4c9b4bed68,0x110101021110,[.raw 2 0x35ddf57 12 0x13b0132012c020308013802]⟩,⟨2,0x11448f00409adb07c,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013c012e012b020308]⟩,⟨2,0xba664d4353b072b6,0x1001010210001,[.raw 2 0x1f77dfd 29 0x138020f3d14340532052c01270a240a230621021f041e0a0328012819]⟩,⟨2,0x37d321b162276adc,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x13c0139013306012d020304]⟩,⟨2,0x1a40555786518670,0x11011020011,[.raw 2 0x3d75ff5 36 0x58a3602f73304a63202c53109280b275a1f5a1a6e18141701820d01c80309e219013c02]⟩,⟨2,0x125026ca5d72436ea,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013c02]⟩,⟨2,0xc33c2a9efa9f7d66,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020139020304]⟩,⟨2,0x44f27d98b4ebc3c4,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013902]⟩,⟨2,0x1ee647f2104bbfe4,0x1001210101110,[.raw 2 0x1f77757 12 0x13b0139012e020308012f02]⟩,⟨2,0x2a8ee969c2b1334c,0x1001010210011,[.raw 2 0x1f77df5 31 0x1380201042d3d053a05370a360535413405320f2c02270a200e1f28035f19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16646.length) := [(0x1055c767f4a7df940,1,24),(0x14baba55ab252f051c,1,53),(0x56b2227befa7a7f38,1,60),(0xe384a961e65675b38,3,13),(0x4609e3ce364d00520,3,16),(0x5a106d70de62e7020,3,22),(0x2300fdbe6f4c2d050,3,26),(0x292ef579de648a84,3,28),(0x1c130d80eb1fdfd14,3,30),(0x32b37e94275bdfe64,3,33),(0xbfd70930907e39870,3,35),(0x1abcd462ad2ee0a04e,3,54),(0x70b0ec3468a14e380,11,51),(0x21eab6c7619f8b8c2,11,53),(0x600566a14fce97a3c,11,58),(0x9e5c30a62da143ec2,11,59),(0x11639ab5533b30220,13,51),(0x96c55554f7e8d1ce,18,50),(0x57a2a2826e38b458,20,54),(0xfc433fa54db3958,24,36),(0x78c5add2f5d1ce6e,24,50),(0x254f9ddbd8990efa,24,52),(0x81ab843969169122,29,49),(0x2ba47d97440871c6,29,50),(0x1e53c9bd9f8deca4c,29,52),(0x303f064c9dfe9025a,29,60),(0x2a74b771bc1ab3fbc,30,52),(0x2478f325ee9073c5a,31,50),(0x27041bdba220aa87c,31,52),(0x5fcf091e879bfd808,35,36),(0x7a1fd89b0bfc2eef8,35,43),(0xf728a44478a052d24,35,46),(0x6f72157c623f39048,35,51),(0x59560ecdb2a00413a,35,53),(0xfe41d7b092813bb46,36,49),(0x1e51180c2fc8a0c40,36,50),(0x21b473d8817c098e2a,36,54),(0x9cbf2158a2afbae0,36,60),(0x46fc5803c124f888,38,52),(0x1fe2e4f43edcda4,39,39),(0x6f34914d5ff3dd88,39,43),(0xbffb91460c8256f,39,46),(0x3ada9a5c352e8d3,39,51),(0x64f6103b33180c14,39,52),(0x2329a61d58df9621,39,53),(0x2b3f7e7f4e88196b,39,54),(0x3a01b3c8dc6cf6a9,40,52),(0x5957354692da489e7,43,43),(0x11ac0c358d0bd95d4f,43,54),(0x569e4bc9279b2586,43,55),(0x2273c720a1a2b65a0,44,59),(0x5458d1029d65a6b52,45,45),(0x71e7c262b8494d5b4,45,59),(0x29deae6c5dc1883c8,46,54),(0x4136ae8f23b2ed3a1,47,59),(0x1043e089c14f342c94,49,50),(0x35a41d9711bba5f86,50,53),(0xa3ca10d3f0b83b758,50,58),(0x41c496836a93a8525,51,51),(0x17c2234e03bfdd5ff,51,52),(0x80e36c73dfb2927bc,51,54),(0x11434239d5b2159a7,51,58),(0xa363e7c2589a3a099,51,59),(0x2c5902b86d2fb8e2,52,52),(0x65e79c7ba2314a658,52,54),(0x42f72a032e794fd08,52,58),(0xc399c16a97d87d475,52,59),(0x920169e71ed512c9,54,54),(0x790af8f00b3f717c,54,59),(0xd5a097796c7a7b61,55,58),(0x889b5525a0f6b3f7,55,59),(0x209345c70df8150ab,56,56),(0x823f64573b25f9dc,58,59),(0x3bc4219b0b02e3fd9,59,60)]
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
theorem conclusion : AffineWireTree.Solves t16646 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16646

namespace W113Vega13.C00.N16648
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16648
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16648.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x5fa9d6cf6b3a0a18,0x21001010011,[.raw 2 0x3f7ddf5 32 0x13202323a3239323802c53702f734092a0b280182180298106e0f140e0a9417]⟩,⟨2,0x486d43b80b533bf8,0x110110201100,[.raw 2 0x35d7f5f 12 0x134020704013b020c020106]⟩,⟨2,0x1fd1408b3e9a18e2,0x1021001010011,[.raw 2 0x1f7ddf5 10 0x132020c040134020704]⟩,⟨2,0x3ca4ddecfe45149a,0x110211000011,[.raw 2 0x35f5ff5 14 0x13a020104013801350134020308]⟩,⟨2,0xe383ff7aae1e96c2,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0xf627cf3615e3b514,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0x14053a4c155d0448,0x110011001211,[.raw 2 0x35f5f75 12 0x12d02030401380135013406]⟩,⟨2,0x75c70564301deb1e,0x110011000211,[.raw 2 0x35f5ff5 12 0x12d02013801350134020308]⟩,⟨2,0x1c51e2f841007d00,0x110110201110,[.raw 2 0x35d7f57 23 0x536053405330a31021f021a06100a030f11013b020c04]⟩,⟨2,0xf16d53a04f682364,0x110101001112,[.raw 2 0x35ddf57 27 0x1873c373737353734372e012a2a210a1f0a160a1101f015013802]⟩,⟨2,0x8cab690446afac8,0x110101201110,[.raw 2 0x35ddf57 23 0xa3c143b0535052e01270a23082104200a102313013802]⟩,⟨2,0x142bffe4fb26f3fc,0x110201001011,[.raw 2 0x35fdf75 36 0x13c02323a323903a93802f73502f733323102c52c0b2a092902f218281001820f0ac619]⟩,⟨2,0x4933e57cfa85fb48,0x110101201100,[.raw 2 0x35ddf5f 37 0x463c019b3b55370f3501d2340f2c0927018c244e20161f06161015101103db1b0138020104]⟩,⟨2,0x9424716ef3f67eba,0x1001010110002,[.raw 2 0x1f775ff 27 0x1380201873c373737353734372e012a2a210a1f0a160a1101f015]⟩,⟨2,0x1d00e15de4b76afc,0x1001010111002,[.raw 2 0x1f7757f 12 0x138020304013c0130012c06]⟩,⟨2,0x6e27bca601cd3b0c,0x1001210110100,[.raw 2 0x1f775df 36 0x323a323903a93802f73502f733323102c52c0b2a092902f218281001820f0ac619013c02]⟩,⟨2,0x43a71260b92b125c,0x1021011010011,[.raw 2 0x1f75df5 23 0x1936193505320a2b0128021a0816020f0a0d3c13013402]⟩,⟨2,0xdfacb4196d35f72,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x1380135013406012d020304]⟩,⟨2,0x203a7c35ab71b59c,0x1001100111200,[.raw 2 0x1f5f57f 12 0x13801350134020308012d02]⟩,⟨2,0x7f52e7ffe24a8240,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,0x74cbf14c442299ac,0x120110101100,[.raw 2 0x37d775f 10 0x1340207040132020c04]⟩,⟨2,0x23c3e1887292ac4c,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304012d02]⟩,⟨2,0x6fde84d04d59da4,0x120100101100,[.raw 2 0x37df75f 23 0x134021936193505320a2b0128021a0816020f0a0d3c13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16648.length) := [(0x210468f0dedb06228,1,55),(0x4cf0de7a718a27082,3,50),(0x2d219aa600017ff04,11,14),(0xab5bb47a1efedc20,11,17),(0x15ae1a56651f5d8f0,11,18),(0x2c9e27c9be435bb2c,11,26),(0x3ce2b1f1786aecd38,11,33),(0x165820b55f1ae53ea,13,53),(0x2283247c86ddf0dc,13,55),(0x62ce0014f9b8f03a,13,56),(0x11eb2afc91f2503f4,13,59),(0xa0c7d6641d3ea5ba,14,48),(0x1566614201e8336b8,14,51),(0x367e80e0d84703602,14,60),(0x42eb603c9a22d48,16,39),(0x5d80de02c07b1c5c,16,44),(0x5677cba6c8a0c04,16,52),(0x6c4b2c2a7112c56c,16,55),(0x11c554e40937e3378,17,53),(0x123885bf401dc01c,24,24),(0x1fa37cb5f1e330370,24,50),(0x4d91fa1ab7fe1a4be,24,52),(0x89088c541d0cf2d0,24,54),(0x25b40d8a376b4dc8,25,25),(0x118aef86eb54fd1d6,25,46),(0xd533a7004086e70,25,59),(0x11b2555030543b838,26,35),(0x1a7a3a556b542600,26,53),(0xc983b53636bb16b4,29,53),(0x49cbc0ca641e0064,29,55),(0x13af7011dfeb5b698,29,60),(0x36ea63160266a45da,30,52),(0xb6c233750fa2d1d2,31,50),(0x3a29ce67b66e9ad3a,31,52),(0x138192881776dee8a,31,53),(0x4f2191f26edf0a6c,31,60),(0x4ffdb5a8b43ce06e0,32,60),(0x21d049d30cc47d502,33,60),(0x4e38ec56c9a12258a,35,46),(0x83c4e0e399ad52ae0,36,54),(0x3dfd4833c34eeeb6,39,43),(0x15d694e7b99eac9c,39,46),(0x11ac0db0dfe092a4,39,48),(0x67b16776931b19f,39,51),(0x187ab771a7ea1bf0,39,56),(0x2ce384eb715a1ea6d,43,58),(0x11ccefe06294113af,44,44),(0xa5740324d06c0cb38,44,52),(0x1685f50787ebd74e5,44,54),(0x67e42224b3e7090,45,46),(0x21e90ad4d418676d4,45,51),(0x3409379434ea0d566,45,53),(0x113cd9f34a831b024,45,60),(0x38bfcc7b64e0aa8e,46,53),(0x4a970275f54eb037c,46,54),(0xcd22d9fd92621c68,47,47),(0x23c3c5de637b5811e,49,50),(0x1db8b05b0e3468492,49,53),(0x32ee450c82706570b,49,57),(0x3b43ca8c58122f469,49,59),(0xae41979c8cbddc50,50,60),(0x19aec95fb1ce6e3ef,51,55),(0x153861868d155a58c,51,60),(0x278d00fe4f7ddd123,52,54),(0x26f8f617f88d1dd95,53,53),(0x3da1df3773555a366,54,59),(0x1452384b011f0fcd5,55,56),(0xc3836f1b13e62d70,58,58),(0x26eeebcdba2a6254e,58,60)]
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
theorem conclusion : AffineWireTree.Solves t16648 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16648

namespace W113Vega13.C00.N16649
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16649
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16649.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x1e452,0x110110201100,[.raw 2 0x35d7f5f 12 0x134020704013b020c020106]⟩,⟨2,0x1c324,0x1020110101100,[.raw 2 0x1fd775f 16 0x13c0134012b022402030a0132020b04]⟩,⟨2,93135,0x110101020001,[.raw 2 0x35ddffd 10 0x12f02013c0203020106]⟩,⟨2,38466,0x110101020011,[.raw 2 0x35ddff5 10 0x12f020104013c020304]⟩,⟨2,6509,0x110110200100,[.raw 2 0x35d7fdf 31 0x143c143a0536143405330531052e052c021d08102315013b020c0203020108]⟩,⟨2,28715,0x110101021011,[.raw 2 0x35ddf75 10 0x12f0203020106013c02]⟩,⟨2,9614,0x1000110121100,[.raw 2 0x1fd775f 12 0x13c02240203060132020b04]⟩,⟨2,0x1d2f8,0x1001010210001,[.raw 2 0x1f77dfd 21 0x138020f3b053401270a240a23082104100a011911]⟩,⟨2,3692,0x1001010211001,[.raw 2 0x1f77d7d 14 0x1380203040134012c012b020108]⟩,⟨2,57368,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x1380135013406012d020304]⟩,⟨2,29151,0x120100110100,[.raw 2 0x37df5df 14 0x13c0134012f020108012b020304]⟩,⟨2,75048,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13902012d020304]⟩,⟨2,23324,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304012d02]⟩,⟨2,38044,0x110101020110,[.raw 2 0x35ddfd7 14 0x13601350134020b080138020304]⟩,⟨2,9137,0x110101021110,[.raw 2 0x35ddf57 14 0x13601350134020b02030a013802]⟩,⟨2,273,0x1001010120100,[.raw 2 0x1f777df 10 0x13c02012f0203020106]⟩,⟨2,34609,0x1001010121100,[.raw 2 0x1f7775f 10 0x13c020304012f020104]⟩,⟨2,1189,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020139020304]⟩,⟨2,46006,0x110011000211,[.raw 2 0x35f5ff5 12 0x12d02013801350134020308]⟩,⟨2,18592,0x110011001211,[.raw 2 0x35f5f75 12 0x12d02030401380135013406]⟩,⟨2,0x1e6f6,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,2255,0x1021011001011,[.raw 2 0x1f75f75 14 0x12b020304013c0134012f020108]⟩,⟨2,1192,0x1021011010011,[.raw 2 0x1f75df5 23 0x1936193505320a2b0128021a0816020f0a0d3c13013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16649.length) := [(3114,0,0),(7765,0,1),(7389,0,2),(7514,0,3),(6396,0,4),(7451,0,5),(8147,0,6),(7323,0,7),(7708,0,8),(7463,0,9),(7701,0,10),(7429,0,11),(7314,0,12),(3699,1,1),(7240,1,2),(7165,1,3),(7551,1,4),(6330,1,5),(7802,1,6),(6672,1,7),(7299,1,8),(7292,1,9),(7930,1,10),(7742,1,11),(7121,1,12),(35946,1,39),(0x1942b,1,44),(0x45ec2,1,49),(0x21705b,1,53),(0x6ffa9,1,59),(3604,2,2),(7269,2,3),(7539,2,4),(7288,2,5),(7472,2,6),(7080,2,7),(7375,2,8),(7236,2,9),(7248,2,10),(7164,2,11),(7329,2,12),(3627,3,3),(7586,3,4),(7249,3,5),(7176,3,6),(7275,3,7),(7251,3,8),(7195,3,9),(7244,3,10),(7250,3,11),(7304,3,12),(5832,3,17),(89307,3,26),(0x10f204,3,34),(0x35fa68,3,35),(0xfcc63,3,44),(3386,4,4),(7789,4,5),(7347,4,6),(7529,4,7),(7684,4,8),(7487,4,9),(7293,4,10),(7623,4,11),(7490,4,12),(4024,5,5),(6620,5,6),(7398,5,7),(7303,5,8),(7400,5,9),(6472,5,10),(7022,5,11),(8333,5,12),(3347,6,6),(7734,6,7),(6797,6,8),(7294,6,9),(7768,6,10),(7720,6,11),(6571,6,12),(3401,7,7),(7499,7,8),(7328,7,9),(7096,7,10),(7096,7,11),(7969,7,12),(3546,8,8),(7225,8,9),(7207,8,10),(7365,8,11),(7094,8,12),(3600,9,9),(7162,9,10),(7082,9,11),(7119,9,12),(3995,10,10),(7480,10,11),(6451,10,12),(3582,11,11),(6655,11,12),(0x3e14e,11,36),(0xbf4ae,11,45),(0x1a1798,11,52),(0x5da17,11,55),(3650,12,12),(12278,12,39),(0x792ee,12,60),(0xabc2a,16,52),(27374,18,54),(0x5b6d1,24,52),(40812,24,59),(95845,29,54),(44554,29,59),(62002,31,52),(0x20973,31,54),(0x25765,32,52),(0x48ade,33,52),(0x3df3e2,35,36),(0x1090cf,35,46),(17474,35,49),(0xb5bee,35,53),(0x6e895,35,58),(0xa64c2,36,50),(0xb6d43,36,52),(0xaa6ad,36,53),(0x17fa15,36,54),(14575,36,55),(361,39,39),(4103,39,50),(1712,39,53),(154,39,57),(60513,43,60),(0x6c2a3,44,53),(0x664a1,45,51),(12057,46,51),(68269,46,54),(0x57a23,46,60),(0x80130,49,50),(0x16581d,49,52),(0x4454f,49,53),(0x5ef6b,49,59),(0x9fe4b,50,58),(26763,50,59),(58494,51,51),(0x36d5e,51,55),(0xb9b82,52,52),(0xda01b,52,53),(0x18cc06,52,54),(0x109a39,52,58),(99185,53,54),(37032,53,57),(0x1fb26,54,59),(30327,55,55),(47357,55,58),(0x39b06,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(217,![33,-31,11,0,3,-31,-32,-6,-12,19,15,40,39]),(1503,![4,4,-3,0,40,-1,-9,-15,11,-9,-14,12,-12]),(3408,![10,27,-1,0,-6,-40,22,-12,-2,-1,34,17,-32]),(30,![15,20,10,0,-4,6,-40,35,-19,-2,-4,3,-28])]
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
theorem conclusion : AffineWireTree.Solves t16649 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16649

namespace W113Vega13.C00.N16651
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16651
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16651.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xa4e3fc5,0x1002100111100,[.raw 2 0x1fdf55f 12 0x13801350134020308013b02]⟩,⟨2,0x3f7d4f2,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13902012d020304]⟩,⟨2,0x3156bf5,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304012d02]⟩,⟨2,0x30b893c,0x1001010210001,[.raw 2 0x1f77dfd 31 0x138020f3a193419320a2c02273224322306210a1f021e041302120a03411b]⟩,⟨2,0xa15dd02,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013a020704]⟩,⟨2,0x566caa4,0x120110101100,[.raw 2 0x37d775f 10 0x1340207040132020c04]⟩,⟨2,0x6365c49,0x110210001111,[.raw 2 0x35f7f55 12 0x1330224020b020308013902]⟩,⟨2,0x79391b,0x110101201110,[.raw 2 0x35ddf57 31 0xf3a193419320a2c02273224322306210a1f021e041302120a03411b013802]⟩,⟨2,0x2fd9fb2,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020139020304]⟩,⟨2,0x4205355,0x110011000211,[.raw 2 0x35f5ff5 12 0x12d02013801350134020308]⟩,⟨2,0x3b0cc88,0x112011000011,[.raw 2 0x35f5ff5 12 0x13b02013801350134020308]⟩,⟨2,0x1e08555,0x1001010120001,[.raw 2 0x1f777fd 14 0x13802013601350134020b02030a]⟩,⟨2,0x4583e2a,0x120100101100,[.raw 2 0x37df75f 21 0x13402053a32362d350530052b02281016120d6411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16651.length) := [(0x9713d,0,0),(0x12e3b4,0,1),(0x12e7bf,0,2),(0x12e808,0,3),(0x12e762,0,4),(0x12e5ee,0,5),(0x12ec46,0,6),(0x12e680,0,7),(0x12ea94,0,8),(0x12ea72,0,9),(0x12eaa1,0,10),(0x12e1da,0,11),(0x12e93a,0,12),(0x970c5,1,1),(0x12e9c7,1,2),(0x12e801,1,3),(0x12e51e,1,4),(0x12e447,1,5),(0x12e9b2,1,6),(0x12e82e,1,7),(0x12eb78,1,8),(0x12eb59,1,9),(0x12eab9,1,10),(0x12e021,1,11),(0x12ebc9,1,12),(0x9755c,2,2),(0x12e7d1,2,3),(0x12e663,2,4),(0x12e367,2,5),(0x12e7ad,2,6),(0x12e6f5,2,7),(0x12e869,2,8),(0x12e87d,2,9),(0x12ea70,2,10),(0x12e89c,2,11),(0x12eae6,2,12),(0x86c1ac80,3,3),(0x12e804,3,4),(0x12e7ee,3,5),(0x12e800,3,6),(0x12e7ef,3,7),(0x12e7e2,3,8),(0x12e7f0,3,9),(0x12e7c6,3,10),(0x30a08e,3,11),(0x12e808,3,12),(0x17e3fcb,3,13),(0x2d67128e,3,15),(0x12db575c,3,33),(0x184768918,3,36),(0x3261cb29,3,47),(0x66274ca6,3,54),(0x1e35fdeb,3,55),(0x775a93ce,3,56),(0xf363be94,3,58),(0x9747f,4,4),(0x12eac4,4,5),(0x12e924,4,6),(0x12e8b2,4,7),(0x12e96e,4,8),(0x12e966,4,9),(0x12e413,4,10),(0x12e628,4,11),(0x12e436,4,12),(0xec4d3cd,4,36),(0x97587,5,5),(0x12ea66,5,6),(0x12e658,5,7),(0x12e789,5,8),(0x12e7a0,5,9),(0x12e8ce,5,10),(0x12e60e,5,11),(0x12e813,5,12),(0x9725a,6,6),(0x12e8ae,6,7),(0x12e6fb,6,8),(0x12e711,6,9),(0x12e385,6,10),(0x12ecf6,6,11),(0x12e5a0,6,12),(0x972e0,7,7),(0x12e66f,7,8),(0x12e685,7,9),(0x12ed11,7,10),(0x12e7c3,7,11),(0x12ebef,7,12),(0x972bf,8,8),(0x12e574,8,9),(0x12e7f4,8,10),(0x12ed15,8,11),(0x12e83a,8,12),(0x972c3,9,9),(0x12e7eb,9,10),(0x12ed2b,9,11),(0x12e84d,9,12),(0x972be,10,10),(0x12e7f2,10,11),(0x12e60c,10,12),(0x96e98,11,11),(0x12e680,11,12),(0xb6394ba9,11,36),(0x6047cdb2,11,43),(0x11ff9d359,11,50),(0x9723a,12,12),(0x34cd9ef,16,18),(0x2099ed81,16,36),(0x18ec0eea,16,46),(0x1696a688,16,52),(0x3460286,16,55),(0x40e188,17,58),(0x200462,18,39),(0xe481845,18,54),(0x3f36494c,24,36),(0xb15916e,24,43),(0x4a6f059,24,46),(0x11c0205a,24,52),(0x2356b096,24,58),(0x5c8bf1e,27,52),(0x9c67583,29,35),(0x17ebf9c,29,36),(0x66545ff,29,52),(0xa293082,29,54),(0x73423e0,30,36),(0x9060e,30,52),(0x2d1cd88f,31,52),(0x1c72e77d,32,36),(0x8b389f0,35,49),(0xa65358,36,38),(0x6a143686,36,49),(0x467801f6,36,53),(0x1145e6bbc,36,54),(0x846799a4,36,58),(0x190bff,39,47),(0xfd87dd,39,50),(0xe0c41f,39,55),(0x1e34e63,39,58),(0x162dc43,41,52),(0x3206e51,43,44),(0x834d49f,43,49),(0x57af67d9,43,54),(0xd2e0e3d,44,52),(0x626ebf0,44,58),(0xe76e815,46,54),(0x24c29dff,46,58),(0xdef3f74,47,52),(0x854ec54,49,50),(0x1ac63de,49,52),(0x398cc72c,49,58),(0x63164ab4,51,54),(0x111b3ad9,52,52),(0x50641c5c,52,57),(0xfc958d0,53,58),(0x1505ad4d,55,58),(0x51e6291,55,59),(0x3e68a3,57,57),(0x802d291,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(58632,![31,36,2,0,-2,23,-27,21,-5,-5,-38,32,-40]),(0xd6c32,![7,-19,7,0,-13,14,-13,26,0,0,-10,-40,-18]),(0x4f57f05,![0,4,3,0,-2,-2,0,2,0,0,-1,1,-2]),(0xb33b1,![37,-2,-3,0,9,11,-40,13,-13,-13,-12,24,3]),(0xc1d8a,![4,31,32,0,-15,-40,-3,-9,-7,-7,24,22,29]),(0x22a3abc,![2,2,0,0,0,-1,-2,-1,-2,-2,2,4,4]),(0x1ebad,![22,19,5,0,3,-12,-16,-13,-21,-21,19,40,38]),(0x3f618,![16,23,29,0,8,-12,-10,11,-3,-3,-29,21,-40]),(0x5ff54,![10,-1,13,0,-24,6,-31,40,-11,-11,8,-25,8]),(0x89226,![11,40,19,0,5,-16,1,-9,-21,-21,10,31,-4]),(0x171b15,![9,2,22,0,-22,4,-23,40,-6,-6,-15,-4,0])]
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
theorem conclusion : AffineWireTree.Solves t16651 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16651

namespace W113Vega13.C00.N16652
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16652
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16652.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x8e7f644f88bcdee9f678,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13b02012b020b04]⟩,⟨2,0x1f177852cd532bca21bf8,0x1000100121100,[.raw 2 0x1fdf75f 21 0x13b020536053405330a31021f021a060d0a030f11]⟩,⟨2,0x7220d53fa76c5fbecdf8,0x1000110121100,[.raw 2 0x1fd775f 10 0x13b0207040132020b04]⟩,⟨2,0x9c73a9423cfa73f54124,0x101102110000,[.raw 2 0x375f5ff 12 0x13102013b012d012b020308]⟩,⟨2,0x100a394d5bf307e999634,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13902012d020304]⟩,⟨2,0x10ef40e2664d4a993c310,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304012d02]⟩,⟨2,0x192b4cd7a05848bff6ec,0x1001010121110,[.raw 2 0x1f77757 8 0x13a020704012f02]⟩,⟨2,0x69602ef7eb40256d8308,0x120110101100,[.raw 2 0x37d775f 10 0x1340207040132020c04]⟩,⟨2,0x273457b2b86eccde48fe0,0x1020110101100,[.raw 2 0x1fd775f 38 0x1c83b64384b3701963602de3402932b012a04276424141f5a180a17281003a91b0132020b04]⟩,⟨2,0xf533e1fa3491e8d2a54c,0x1001010120001,[.raw 2 0x1f777fd 14 0x13802013601350134020b02030a]⟩,⟨2,0xd35412942ccaf76b7d78,0x1001010210001,[.raw 2 0x1f77dfd 31 0x138020f3a193419320a2c02273224322306210a1f021e021304120a01411b]⟩,⟨2,0xbd6e9b514f543f192a8,0x110210000111,[.raw 2 0x35f7fd5 12 0x1330224020b060139020304]⟩,⟨2,0x97b08e3f845687cab8a8,0x1001010211001,[.raw 2 0x1f77d7d 14 0x1380203040134012c012b020108]⟩,⟨2,0xd74a21d693c612288bec,0x110101200110,[.raw 2 0x35ddfd7 14 0x134012c012b0201080138020304]⟩,⟨2,0x7dca4289b2150b538330,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x13b0131013006012d020304]⟩,⟨2,0x19db494c7b13e4bc837ac,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013a020704]⟩,⟨2,0x178a0410bc5bb7af57e0,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b02013b020b04]⟩,⟨2,0x8b8a364d335f6091cd04,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020139020304]⟩,⟨2,0x844e8fd2b9f06c357098,0x110011001211,[.raw 2 0x35f5f75 12 0x12d020304013b0131013006]⟩,⟨2,0xa9e07e5d60300c6d4b60,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013b02]⟩,⟨2,0x6f8087517b85db981ba8,0x1010010201111,[.raw 2 0x1df7f55 23 0x23a023701360134012e022b0424042202030313013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16652.length) := [(0x17aa95ac5ef0733e8d310,3,13),(0x1e4a0f8e8ad8b0f212978,3,15),(0x3ec750f1c1f5f4f15cbc0,3,30),(0x32357d06da87e0260a80,3,38),(0x185e21d831bcbaebc1064,3,40),(0x70b11197a49fd6be2050,3,41),(0xa98530036c0bb9c4574,6,39),(0x947827df7e15748dc3f38,11,14),(0x10c0c0915362c7ce3eda4,13,43),(0x2da6c69aa1e6359a57958,15,59),(0x4fcfa1a21b7aaaf8ecbc0,16,35),(0xf7eddeba39aaa9ef4770,16,43),(0xb3fdfec5209b5ef3c358,16,46),(0x142d8e830ef7c5eed210,16,54),(0xc702605f2b089535d50c,16,55),(0x49f1948037bab0957375c,16,58),(0x29d43a2991265cf71f71c,18,49),(0x2fd698f4bd06376e405b8,18,54),(0x54969170b88bb7d433ab4,18,58),(0x9cb71c8839220b691928,20,52),(0x7e932c6403ef9ae778d8,23,52),(0x37d7b5f9c36136332c968,24,25),(0x3f4c3fda3c3184fba5580,24,35),(0x602301b0dde3c81aa1110,24,46),(0xda0fbebc6f7c48c776ff0,24,52),(0x3245bc963dd5cb713b310,24,59),(0x3b3ddf19f033ff5086d68,25,36),(0x1e89c1067d81c80bb1fe,25,39),(0x71efc744dd734d2c9ed44,25,56),(0x1b5ebe81f7fd405dcec50,25,59),(0xc0b75fc3a7ca4be270a8,29,31),(0xc8256b5ac53056ba7bc4,29,46),(0x779ebd5cc3dfd9fd8b1e0,29,49),(0x1c6008900f4ccbab17d44,29,50),(0x5adb0d693e9052a41e0c4,29,52),(0xaff5ab524e0f343eb8eac,29,54),(0x6c5b558f4cc0c70bf0a0,29,58),(0xd0fc685d5c1e66c03b9b8,30,36),(0x39acb1e651d88faa2b628,31,51),(0x2ed20b6988c720cf84f0c,31,58),(0x8b8c7092527ac66c4ce80,32,36),(0x2275ec204016bd3506458,32,52),(0xca18d469098b24b65cc2,35,39),(0x709b9a475bdbf11269f90,36,46),(0x5c522bb12286793bbfac,38,43),(0xc0f77310565d6b2066e,38,52),(0x44dc8d3218e666e6d78,39,39),(0x21a2fa82af2d6cc7436e,39,43),(0x6754fb49a74bb35f21e9,39,44),(0x3b8821949295f0d045ed,39,46),(0x500e259fbfb4c60828b3,39,49),(0x5358ffac551a259b0e00,39,50),(0x6d4b9926852df0d21a4c,39,54),(0x1f26d37f7603ad81d187,39,57),(0x611acf49afd2167715f6,40,59),(0x84d95b2ab224bfb8a16a,41,52),(0x73304833eaf205f919de,42,52),(0x3d1db87084e833dbcd0fa,43,45),(0x663ae06431cdaf9f15926,43,54),(0x529697fb883baa51cabf2,43,55),(0x7b095f85486053f18505a,43,56),(0x1019fe6be131876a6bc18,46,46),(0x79331ce64ed81264ab30e,46,54),(0x124b497c778a2d9a8ef84,51,54),(0x162bc535eaaf366f3a0da,52,53),(0xdb02fa662ad3fe57f6f66,53,58),(0x3a47d51ecd9a58e8a48c,55,56),(0x71778afb17a64a78b2efe,56,56),(0x1e7d1fbe322bb42b6534,56,59),(0x18eebc1b1dbf5c3c8202e,58,58),(0xbe5af98e905afca7133e,59,59)]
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
theorem conclusion : AffineWireTree.Solves t16652 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16652

namespace W113Vega13.C00.N16656
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16656
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16656.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xd6d37454cabcd94,0x1000100121100,[.raw 2 0x1fdf75f 12 0x1390203040132020b020706]⟩,⟨2,0x1818c72429a63c5c,0x1000100110200,[.raw 2 0x1fdf5ff 29 0x1390250331e31192e502d01270a1f0a1c14110c0e140d02fc0301a017]⟩,⟨2,0x189b3f88fb7cbddc,0x2000100110100,[.raw 2 0x3fdf5df 10 0x13902012b020b020306]⟩,⟨2,0x6cca71a68c57d4,0x2000100111100,[.raw 2 0x3fdf55f 10 0x139020304012b020b04]⟩,⟨2,0x59a16ab1f3db0b8,0x1000110120100,[.raw 2 0x1fd77df 10 0x137020132020b020306]⟩,⟨2,0x24f0c149875bd350,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,0x392c6b22fb40340,0x120100101100,[.raw 2 0x37df75f 19 0x1340205320a2b022102190218020f020d0f0f]⟩,⟨2,0x88287bd9bbb2008,0x1020110100100,[.raw 2 0x1fd77df 14 0x1370134012b060132020b020306]⟩,⟨2,0x5964bfb0d992d0c,0x1020110101100,[.raw 2 0x1fd775f 14 0x1370134012b0203080132020b04]⟩,⟨2,0x702ed9683027c44,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0xa5d84a1d05fdbec,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x7bd99f90ea899d8,0x120101010001,[.raw 2 0x37dddfd 29 0x12f020f3905361433143205300a2b0127322308180a10040d50033219]⟩,⟨2,0x593fcc698b2118,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,0x94e140eef1d1120,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x1390131012b020308012d020304]⟩,⟨2,0x1cfe825e734227c,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1390131012b040308012d02]⟩,⟨2,0x569553a1302e6a4,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d0201390131012b040308]⟩,⟨2,0x1376322b534b52c8,0x110012001111,[.raw 2 0x35f7f55 14 0x12d02030401390131012b020308]⟩,⟨2,0x185d7dcc2ca92f8,0x110210000111,[.raw 2 0x35f7fd5 16 0x1330224020b0601390131012b040308]⟩,⟨2,0xe737de8280fdbe0,0x1021011010011,[.raw 2 0x1f75df5 19 0x5320a2b022102190218020f020d0f0f013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16656.length) := [(0x3f0edfe9f27b5cf0,1,31),(0x5ff01dae92aa0c04,1,47),(0x4231b379979d82d4,1,54),(0x6cd9a36d6ab31818,3,19),(0x33ee697503b66d0,3,26),(0xf6e936b79e84c9d0,3,30),(0xc7655658953b3a4,3,38),(0x162334bdb108888,3,39),(0x4d09543f64e71ac,3,40),(0x6aa83fb0f97c948,3,41),(0x3b7af4b6937c9bd4,13,54),(0xc8aba911ca7df88,15,52),(0x120cc07bcaf5d938,16,47),(0x247d26ed95c63c84,16,57),(0xd6787e6357a12a6,19,46),(0xf09b510ec07e5c,19,51),(0x6840a8a8e1d78da,20,46),(0x1911d9ce5375d336,23,46),(0x150ccc47d13986c,23,49),(0x14349aefdb3c4818,24,36),(0x25c02de7fd2d404e,24,46),(0x1ca60185cc52d918,24,52),(0x151984b3fc9459d8,25,25),(0x1b83107596c402f6,25,46),(0x93346869d79b3d4c,25,57),(0x3b11f94783b1e05c,27,52),(0x9b0a5e9dd1423ec0,29,36),(0x7064d4e5dfca34a,29,46),(0x8d26b67e545a464,29,50),(0x4893baf37ad1704,29,51),(0xd29b1b788d4c60,29,52),(0x1cad47b47fdee5c8,30,36),(0x1f10179b2da68114,30,43),(0x3ef4a7a1371f22ec,30,46),(0x1e170b0d3792a48,30,57),(0x23b1d91bf9995278,31,46),(0x42db77466305430,31,50),(0x1e514cf96d0c1a98,31,51),(0x1034bf60d6369cda8,32,36),(0x11f6d58de1e12ac4,32,52),(0x7b57fc9cc800e080,34,36),(0x15f858b1649649db4,35,43),(0x170a1866dc3b6dad0,35,54),(0x6a17ea05c831dc94,36,46),(0x24b1a316bad5c4480,36,49),(0xb73b50ab3052ea58,36,50),(0x12de73f132698b244,36,55),(0x26218fca3f60ee,39,39),(0x709abfc6d05fa52,39,45),(0x2e030c54ee4b196,39,51),(0x6b55e3655a083ae,39,54),(0x5a32639b03bfe46,39,57),(0x1783e746d69d243,41,46),(0x2c724b64fad5a82,42,51),(0x1761edd61f9b362,42,57),(0x7b9d1c9eceed16e,43,44),(0x1f3b9a5949249b8a,43,49),(0x5fba60c9ad7e5378,43,50),(0xc6757836ccd910f4,44,54),(0x637bfe2444b13a82,45,45),(0xd6fcb23da4153ca,46,46),(0x24456b0bfd07c84d,46,57),(0x1e0ee1fa719fb5a8,47,52),(0x8dc9b56ea20a6338,49,49),(0x166f16c14e1622a6c,49,50),(0xbb5d961c90efcb6,49,54),(0x2ff80ed749550602,50,53),(0x78a3f679f14975fe,50,54),(0x2e76ccbc6820bbf6,51,54),(0xa0288cb35b29ea5a,52,52),(0x96ac94ae72878fe,52,55),(0x77abb7e8305040e4,54,56),(0x25331d633f68a156,57,57)]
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
theorem conclusion : AffineWireTree.Solves t16656 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16656

namespace W113Vega13.C00.N16659
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16659
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16659.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xad6a6dcac5ffbec8,0x1021011000011,[.raw 2 0x1f75ff5 23 0x12b02053b05380f340a320531052f0220041a040f1913]⟩,⟨2,0x7c8721dd56c4ddf2,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0xb3614581189059d2,0x120101010001,[.raw 2 0x37dddfd 25 0x12f020a3b053a05350a3405320f2b1e230618021602101415]⟩,⟨2,0x2266b337613e5646,0x110201010001,[.raw 2 0x35fddfd 27 0x12f020a3b0a3605350534052e052b0a2406190218021414031417]⟩,⟨2,0xd89bd2171c4ce81a,0x110101020001,[.raw 2 0x35ddffd 27 0x12f02193b0f3a05370a350a32052b3c23041a02190c1802102817]⟩,⟨2,0x6214fd17ed79c83a,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0xf8bd5e19aa18e188,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x19f3970f8952e69f4,0x110011000211,[.raw 2 0x35f5ff5 12 0x12d02013701360132020308]⟩,⟨2,0x97e5e5c5ac6fb526,0x1100100121100,[.raw 2 0x17df75f 8 0x138020132020704]⟩,⟨2,0xf4afbef85087514,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,0x75128227ccfa52d8,0x1012010001111,[.raw 2 0x1df7f55 8 0x130020304013102]⟩,⟨2,0x13b611a120176d0e,0x120100101100,[.raw 2 0x37df75f 19 0x1340205320a2b022102190218020f020d0f0f]⟩,⟨2,0x2cb7656b81da94aa,0x110200001111,[.raw 2 0x35fff55 18 0x13a0134013302240801370131012b020308]⟩,⟨2,0xe4ebc12a6a447168,0x120110001110,[.raw 2 0x37d7f57 18 0x13b02013701360132012f012b022302030e]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16659.length) := [(0x7d97f870e9c693a24,0,59),(0xcbeaf6b1818cbbf4,3,40),(0xf7d01917a556e750,3,59),(0x5d709cd3ec3d9a962,11,50),(0xcb6e283fa1ef04e38,13,36),(0x1426ebd76f842d34c,13,52),(0x1b59c48dd59d9e400,13,58),(0x3f86a3072272ca1c,14,43),(0x18dc34f1441a65738,14,52),(0x4e3fcf542d1a6164a,14,58),(0x7e78b0488339d21c,15,46),(0x252142d29928d378a,16,46),(0x70f54ce67e3b3ca2,16,50),(0x82489d700d09550c,16,51),(0x1bf9d23c3d2af7414,18,35),(0x3c17c1d92f73a52f8,22,35),(0x6134d41498a3a1c38,23,35),(0x1709c4299a4070c72,23,59),(0x6691502d35e580f8,24,25),(0xb86a348eb871bb0,24,40),(0x73a1a2e25307ccd4,24,49),(0x55a3a531dfb7256c2,24,59),(0x2042b83ecbdd826ce,25,44),(0xf4b66e2e1f16e72c,25,46),(0x105470d86f14abb9a,25,47),(0x40966aa9b45bf5ef6,25,50),(0x160651f9d551fa8,26,52),(0x1e539253729d344d8,26,58),(0x1a33fdd3eade157f0,29,47),(0x30567cbc2278e2ef0,30,36),(0x356c556c12592ec10,31,35),(0x1f4bd5d1086c7516c,31,45),(0xb24b22c7d72c09448,32,36),(0x1b2efb8da29854c96,32,46),(0x43ff88a5048da07c8,32,52),(0x2fa7f9464b7b20d9a,32,58),(0x29fa6383121442fb4,33,35),(0x3a661df37dfaa6cb4,33,36),(0x31f4d3e8e28766ab0,33,52),(0xa59d77d03504e1fe,33,58),(0x1e0b46767e115396,33,59),(0x20aa88aacc0835d36,35,46),(0x2a8b9642e607c7142,36,50),(0x286b8b3b39ddcfb2,38,52),(0x56b3838712f70b1,39,50),(0x530cfdce7050c0b8,39,52),(0x2eb8337f2b7d650d,39,53),(0x2f883497b2434d9d,40,47),(0x3280000b7852b875,40,50),(0xd98e19b8f904a3b,40,51),(0x71cd9b393181d21ba,43,43),(0x4ea3331e82db19806,43,45),(0x2e63f35827cf24b51,43,48),(0x3c4aa9dc33501f0,43,55),(0xc8f7d5905112ef35,44,46),(0x593bb0d4bb4b6441c,44,58),(0x2c05bc90a9f192fc6,45,45),(0x1786b1e5b7a2c1707,45,46),(0x74047d99791d29498,45,50),(0x30932ac2aeb619f2b,45,51),(0xbaf7090a5f6425ec0,45,52),(0x18d54e630f5641546,45,58),(0x2bcc6571e2ac4160a,46,56),(0x8618358018fb4200,46,59),(0xff3f1902fec8448,47,50),(0x18950cade150e5f3,47,51),(0x2c8336344e3f03a28,47,57),(0x7a891e45991ac36d4,49,50),(0x2a746900650cd92b4,49,53),(0x396bf00b6383b30e2,49,54),(0x5d20c18515bf31c29,50,57),(0x72b62d8a4da81d0ed,50,59),(0x235724a21cd888cda,52,53),(0x4a43282c356acc7f5,54,59),(0x83786a191e363d12,56,58),(0x1fb7b83cc7dfb1fdf,56,59),(0x2af0bec089237ce47,58,58),(0x4f4a643fd2a326bbb,58,59)]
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
theorem conclusion : AffineWireTree.Solves t16659 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16659

namespace W113Vega13.C00.N16660
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16660
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16660.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x14cf8031e3501ea58c,0x1000110121100,[.raw 2 0x1fd775f 10 0x1370203040132020b04]⟩,⟨2,0x3194a6a70cc785e47a,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,0x3862560e28cbf1914,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x164aa17c78252d722e,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,0x39f51a5cd8ce608186,0x1021011010011,[.raw 2 0x1f75df5 19 0x5320a2b022102190218020f020d0f0f013402]⟩,⟨2,0x410b3b72e673cbe6f0,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0xb506254ee4995d9f8,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0xbe9e6cd4266e75c30,0x121001010011,[.raw 2 0x377ddf5 14 0x132020b0401370134012b020308]⟩,⟨2,0xab992ff55c3628be0,0x110110201100,[.raw 2 0x35d7f5f 10 0x134020704013b020104]⟩,⟨2,0x1d2632bcb2c5477e5e,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x13b0201340207020106]⟩,⟨2,0x133be521b69ecf8b4c,0x11011020011,[.raw 2 0x3d75ff5 8 0x132020704013802]⟩,⟨2,0x96d72d2e8cdfa7b7a,0x112011001011,[.raw 2 0x35f5f75 10 0x1390201370136013206]⟩,⟨2,0x1fc1eaf3dbf19cde74,0x1101001011012,[.raw 2 0x177dd77 14 0x13a02013b01340133022402070a]⟩,⟨2,0x24ecba0634784e2324,0x1100100121100,[.raw 2 0x17df75f 8 0x138020132020704]⟩,⟨2,0x2022c3c4b6631c0d7e,0x110110201110,[.raw 2 0x35d7f57 10 0x1340207020106013b02]⟩,⟨2,0x3caba1f8c5e924315c,0x110011000211,[.raw 2 0x35f5ff5 25 0x12d02053b053a0538053605350a340a320a24081802161915]⟩,⟨2,0x2489d6d538db8d0f2e,0x110110001112,[.raw 2 0x35d7f57 12 0x13901380133022408013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16660.length) := [(0x156a13963893dfbe3a0,3,13),(0x36a9b21431035f0304,3,40),(0x18eda393a8f35711ff4,13,36),(0xb8f665f964732a954a,13,54),(0x2c115e7016bfa5ed12,13,58),(0x60588aca771cd97140,14,50),(0xdd6c48cfd0335b9ae4,14,51),(0x7c5314100061d35478,14,58),(0x161051c1cdd0c49802,15,52),(0x11c0981ede84be63d26,16,51),(0x36c9f723f02a844712,23,47),(0xa27293d4046e48291c,23,51),(0x2758590ea7b0f78418,24,24),(0x5037eb9fba40b8be0c,24,47),(0x8b04223a67ccc12814,24,51),(0xe2e3f57762ac97a16,24,58),(0xdbb8bbe72161f861e,24,59),(0x3c3c55a91b01fa0bc0,25,35),(0x9602945db4abf10d2,25,51),(0xde7d1a1a9ec9f0d4c8,25,59),(0x2fb35d6839d741b414,26,58),(0x6b229d9a9217e71930,27,36),(0x4baf73ef7e8e2fa326,27,58),(0x725a1bf1213128f808,29,36),(0x1d9f85de1470bfd4de,29,52),(0x721c9ab2e75a356d8,30,52),(0x4c1b936ba06e19ce8,31,31),(0x9d25bfbf678db300b0,31,44),(0x3c9e5b9c2d5578a460,31,45),(0xc6140591216330ba9c,31,50),(0x14bf7dd9c01afec8df2,31,52),(0x257999bb5c382be7fa,31,58),(0x1083c8f4dcc1a6a8728,32,36),(0x913f28be1a4a25790e,32,46),(0x6104f6eeb0aef7b282,32,52),(0xa54a5c638a614eedc8,33,58),(0xc48c5205fab9e226c,36,38),(0x1e2e3fd29571a7a6fa,36,39),(0x347f05499efd4d118,36,41),(0x1b0491d1ca0a856b6e,36,42),(0xa96f2532ab1714f2ac,36,45),(0x81658518d682cdaea,38,52),(0x99d52c35228dd3884,38,58),(0x5e5dd5d14b04dae4,39,39),(0x1fdb5a484cb451010,39,43),(0x832e803b46fb85510,39,51),(0x134339b70d8209c91f,39,52),(0x5046417ef206581e9,39,58),(0x50759d52ef9f9e445,40,50),(0x9e80feae4bd746a0,40,51),(0xa4d44166c898883a2,41,51),(0x344843d4c12065214,42,51),(0x9ea05382707e587df8,43,43),(0x181f6e1324735238331,43,45),(0x18b1f56355baf0b5bd9,43,50),(0x56c9712642ce42737c,43,51),(0xe900d3c89ebc608998,44,52),(0x14edcca68dba24c47d9,44,54),(0xb39f541e566ca5cccd,44,59),(0x143f3e682968f4ffb88,45,46),(0x106230d2d03da13263e,45,50),(0x4328a0d350ec283260,45,58),(0x70a02f6f70576585e3,45,59),(0x18e40fa98804d9f84be,47,47),(0x3bdd6edb1f7a41102,47,53),(0x430e4c90391bbc831,47,59),(0x79a517717d39e8eaff,49,49),(0x37806ae8997cbf85558,49,50),(0xd80e5fc26b419aab90,49,53),(0x6b2f8464b6f4a55422,50,54),(0xf3cd7dddadb5c0622,53,54),(0x35e8e5afe87992777b,54,56),(0x21e0d13e8eca98f88f,55,59),(0x7e33abcc0dd97e6e66,56,56),(0x288281a6b36284a24,58,58)]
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
theorem conclusion : AffineWireTree.Solves t16660 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16660

namespace W113Vega13.C00.N16663
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16663
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16663.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,45058,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x1ee3c,0x1100100121100,[.raw 2 0x17df75f 8 0x138020132020704]⟩,⟨2,0x288af,0x20110100100,[.raw 2 0x3fd77df 12 0x13a02013902380132012b08]⟩,⟨2,66939,0x20110101100,[.raw 2 0x3fd775f 14 0x13a02030401380132012b020b08]⟩,⟨2,66226,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,3050,0x1002100110100,[.raw 2 0x1fdf5df 10 0x1370136013206013902]⟩,⟨2,59622,0x1000110120100,[.raw 2 0x1fd77df 10 0x1370201390138013206]⟩,⟨2,10351,0x1000110121100,[.raw 2 0x1fd775f 10 0x1370203040132020b04]⟩,⟨2,0x344fb,0x110101010002,[.raw 2 0x35dddff 12 0x12f020138012e012b020308]⟩,⟨2,26455,0x110101011002,[.raw 2 0x35ddd7f 12 0x12f0203040138012e012b06]⟩,⟨2,975,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,0x1e39e,0x110011000211,[.raw 2 0x35f5ff5 25 0x12d02053b0f380f3605341432052b0a24021908180a031915]⟩,⟨2,79741,0x110011001211,[.raw 2 0x35f5f75 14 0x13b013901380601370136013206]⟩,⟨2,6490,0x1121001010011,[.raw 2 0x177ddf5 14 0x1380132012b020b08013a020304]⟩,⟨2,4433,0x1121001011011,[.raw 2 0x177dd75 12 0x13902380132012b08013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16663.length) := [(5561,0,0),(9759,0,1),(10321,0,2),(9859,0,3),(9935,0,4),(9472,0,5),(10157,0,6),(9787,0,7),(9569,0,8),(9620,0,9),(9335,0,10),(10844,0,11),(10138,0,12),(4938,1,1),(9776,1,2),(9871,1,3),(9962,1,4),(9911,1,5),(9706,1,6),(9904,1,7),(9978,1,8),(10031,1,9),(10070,1,10),(9827,1,11),(9661,1,12),(4956,2,2),(9871,2,3),(10042,2,4),(9680,2,5),(9710,2,6),(9778,2,7),(9915,2,8),(9929,2,9),(9810,2,10),(10303,2,11),(9647,2,12),(4963,3,3),(9894,3,4),(9893,3,5),(9870,3,6),(9893,3,7),(9906,3,8),(9885,3,9),(9881,3,10),(0x7c9974,3,11),(9910,3,12),(0x9af16,3,13),(0x1c282,3,14),(82143,3,16),(0xa8908,3,30),(33184,3,39),(4998,4,4),(9798,4,5),(9968,4,6),(9928,4,7),(9847,4,8),(9851,4,9),(9748,4,10),(9939,4,11),(10079,4,12),(5056,5,5),(9841,5,6),(9920,5,7),(10022,5,8),(9990,5,9),(10149,5,10),(9578,5,11),(9803,5,12),(4798,6,6),(9818,6,7),(10014,6,8),(10051,6,9),(10072,6,10),(10171,6,11),(9405,6,12),(4932,7,7),(9955,7,8),(9969,7,9),(10022,7,10),(9825,7,11),(9757,7,12),(4964,8,8),(9831,8,9),(9890,8,10),(9621,8,11),(10128,8,12),(4947,9,9),(9915,9,10),(9614,9,11),(10122,9,12),(5016,10,10),(9341,10,11),(10087,10,12),(5317,11,11),(10238,11,12),(0xdd121,11,59),(0xa2135,11,60),(4657,12,12),(0x2b7d9,13,54),(0x2476f,13,60),(0x44c63,15,54),(83533,16,46),(0x34c38,16,54),(0x41560,16,59),(0x1bcd5,18,60),(0x59581,24,35),(0x483ae,24,52),(0x34f11,24,56),(50067,24,60),(64221,25,46),(0x54128,25,49),(14123,29,46),(79376,29,60),(0x958ce,30,36),(0x43054,30,46),(50402,31,60),(0x1553ee,32,36),(0x3d23f,32,54),(64310,33,36),(46086,34,46),(0x1a9221,35,36),(0x185061,35,54),(0x5f71e,35,57),(0x6715d,35,58),(0x4ab1bd,35,59),(0x3323f,36,45),(0xbed76,36,46),(0x26dc88,36,47),(0x2fac45,36,50),(0x89e77,36,52),(0xabeec,36,58),(0x615d2,36,59),(1169,39,54),(0x5f0c2,43,52),(0x1c0376,43,59),(0x7a327,44,46),(9036,45,59),(81219,46,49),(0x880ca,46,55),(18917,46,56),(7392,46,58),(0x1cf15,47,49),(0x12e348,47,57),(0x17664d,47,60),(67854,49,49),(0x905f2,49,50),(0xfb662,49,52),(0x10fa01,50,54),(0x1cbc5a,50,57),(23239,50,58),(0x329c3,51,54),(0x577dc,51,60),(0x13f1b0,52,54),(0xa1835,52,57),(0x7074d,52,58),(0xdb421,52,59),(0xc5903,53,60),(0xe149f,54,57),(86684,54,59),(0x10c64e,54,60),(0x57740,56,57),(0xb811e,56,60),(0xce0a0,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1660,![40,-6,13,0,3,-15,4,-5,-8,-8,-18,33,4]),(222,![19,-16,-26,0,-40,26,24,-5,-2,-2,14,3,-2]),(518,![8,-14,-17,0,9,-3,-30,-6,14,14,16,14,-40])]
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
theorem conclusion : AffineWireTree.Solves t16663 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16663

namespace W113Vega13.C00.N16664
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16664
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16664.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x98b4a3e35437a1d71c20,0x20110101100,[.raw 2 0x3fd775f 14 0x13a02030401380132012b020b08]⟩,⟨2,0x88814f082885fd0ae94,0x1020110101100,[.raw 2 0x1fd775f 14 0x13a0138012b0203080132020b04]⟩,⟨2,0x3df74260f2bd686e3524,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x9f6329d78c00c941c6c,0x1100100111200,[.raw 2 0x17df57f 39 0x1380207e83b01af3906b93303f43201962e0d270726501b0a1a0182170a1501c8113c0e0eba1b]⟩,⟨2,0x2e415983c43da63fbe40,0x1020110100100,[.raw 2 0x1fd77df 14 0x13a0138012b0601390138013206]⟩,⟨2,0x2ce70b4f0fa7d9b41ec,0x20110100100,[.raw 2 0x3fd77df 12 0x13a02013902380132012b08]⟩,⟨2,0x26957ed2beeacd72c8fc,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013c013b0136020108]⟩,⟨2,0x4c6274109aba6ffe18e8,0x110101011002,[.raw 2 0x35ddd7f 12 0x12f0203040138012e012b06]⟩,⟨2,0x4cada62569ee91f35758,0x1001010111002,[.raw 2 0x1f7757f 12 0x13c02013b0136012f020108]⟩,⟨2,0x74ec3889a33adc5c3150,0x1000110121100,[.raw 2 0x1fd775f 10 0x1370203040132020b04]⟩,⟨2,0x1149ec6f3b546eba55e0,0x1001100110200,[.raw 2 0x1f5f5ff 14 0x1370136013206013b0139013806]⟩,⟨2,0x59f40d296d0a0e8ef68c,0x1001010211001,[.raw 2 0x1f77d7d 12 0x13c020134012c012b020108]⟩,⟨2,0x612a777a92d1bd52719c,0x110101000112,[.raw 2 0x35ddfd7 12 0x13b0136012f020108013c02]⟩,⟨2,0x17c5251d9601f9125e90,0x120100110100,[.raw 2 0x37df5df 14 0x13a01380132020b08012b020304]⟩,⟨2,0x30e2d4c4f4d75f9b335c,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,0x1bed979d493ca56e3db0,0x11011020011,[.raw 2 0x3d75ff5 8 0x132020704013802]⟩,⟨2,0x1a91b56b87ce40a7df18,0x11211000011,[.raw 2 0x3d75ff5 14 0x1330131012b022402030a013802]⟩,⟨2,0xddc58e06eab2b474b70,0x1001010211011,[.raw 2 0x1f77d75 12 0x13c0201040134012c012b06]⟩,⟨2,0x7ea49bc8e24e6abeb5c,0x110101200100,[.raw 2 0x35ddfdf 12 0x134012c012b06013c020104]⟩,⟨2,0x18bf6b6d175a65cf3b18,0x110011001211,[.raw 2 0x35f5f75 14 0x13b013901380601370136013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16664.length) := [(0x3deece0226f79e9b5d20,3,15),(0x182dd5597f381bb216798,3,32),(0xc9f2826dc3809f4f75c,3,38),(0x17b4644fb60d95c59ba0,3,39),(0x9e9d307de44851a62f1c,13,43),(0xbe75545ea60afd96b8f2,13,54),(0x430f982f06ee742cb540,14,54),(0xa413fc1aae97628b6d1c,14,56),(0x863309606fb053c5c7e0,14,59),(0x1193be3d76fe03f22f1be,15,54),(0x4421284438bd3c93fb30,16,35),(0x561f8b597c4cc8e5aec,23,50),(0x114018cb7d4f7ed3058d0,24,25),(0x212aba59884a8b684adf0,24,35),(0xa69e41153fdcc48140d0,24,36),(0x5e79a4b51ee2207c12c8,24,43),(0x3e1c006762b5a2f847df4,24,52),(0x36d0c5906cba4d092180,25,25),(0x17eac8df9d6ca0c9e6798,25,35),(0x8a66dc56977ca767d60,25,46),(0xa66cb4fdf7c470118a08,25,58),(0x32c8fc63d6f0959ec434,25,60),(0xd40a629c4be9a593fe32,27,54),(0x2c61c9b79ab38a05dad4,29,29),(0x284e6b84452e566d62f0,29,36),(0x8b0df9b0b843fac9ba28,29,47),(0xa6b5634a741eb74447d4,29,50),(0xafd4e449769cd13e6c2c,29,53),(0x206923607081df3cfeb26,29,54),(0x5cdcd01bfad5f08537408,32,36),(0x38502de726d3b03cfcd8,32,50),(0x31f538fb164a4b8a535c,35,39),(0x1cc23a22edd5f7979750c,35,60),(0x39ed5e7990c0ae4eec55c,36,49),(0x14d36b8756c0e197c8fa8,36,50),(0x144df9e87dd218c24f53c,36,51),(0x19214f14c74a51d971e,38,43),(0x1237593d871f6b70f8d1,38,54),(0x1100468be7698ef58af,39,39),(0x737447b879d7d3d52a2,39,46),(0x2e7faf713fcbd9fa3f8,39,49),(0x168f1b2e314fba8432b0,39,50),(0x1cb6dd83300717e777dc,39,52),(0x2113f7f0623fef045bd4,39,59),(0x27e1a2224f7577a26ea3,41,59),(0x172334410c9a99b3bc21,42,59),(0x1525d4fbd8d08b2397c08,43,60),(0x17411421ac5280c6760ab,44,54),(0x144a6b49be6748d068a4,45,45),(0x7eda2e3d530b15d27070,46,46),(0x5d28b14a7120eeaff86e,46,49),(0x1d2cc0bdea157dc0ff27a,47,50),(0x6bbe2def4ab2b6660e9a,47,51),(0x712d643b630d38f88108,48,56),(0x1109776fa9884fa673b8a,48,59),(0x15a3fa1a6c0f16fa3c38e,49,49),(0x1cbb4b1ca1b9bbbc6fe2e,49,50),(0x1d5f851a63e63c00946a4,49,52),(0x1c20ea901c35971b2236,50,53),(0x932ffa8bcd931ec5b6c4,50,58),(0xea6e82714824ea1375d2,51,54),(0x22d2c7f309b418fcf03ec,51,59),(0x7c7d3f9b071de73126f4,52,53),(0x21a4b70c2b38f5d6f99ac,52,58),(0x18a74d42a0963bbedda10,53,53),(0x46efe7ec099948e4a660,53,54),(0x4fdfe700a86acedb8eeed,54,55),(0x2580423bbfe759650b3d6,55,59),(0x635a0fff7f38a2ce1a45,56,56),(0x28517e304e33e9c605b4,57,57),(0x885e58e8add7c4415baa,58,59),(0x41db0ca2ca0e99b5ac87,60,60)]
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
theorem conclusion : AffineWireTree.Solves t16664 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16664

namespace W113Vega13.C00.N16667
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16667
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16667.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x14fd78d7c969fccbfdc,0x110201001110,[.raw 2 0x35fdf57 16 0x13d02013b0137012f012e012b02030c]⟩,⟨2,0x25cf66c9183f2bde382,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0xd3a1a3bab2780fa4fe,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,0xcc7adf4a586700239a,0x120101010001,[.raw 2 0x37dddfd 25 0x12f020a3d053b0533053205300a2b1e23061804100a031415]⟩,⟨2,0x25ae9bf4da6dd54b944,0x110201010001,[.raw 2 0x35fddfd 27 0x12f02193d0f3b0536142e142b1424021a04190a1804100a032317]⟩,⟨2,0x1cb2ab537f32549b2f6,0x110101010002,[.raw 2 0x35dddff 12 0x12f020138012e012b020308]⟩,⟨2,0x391ac3094ce161ce53e,0x120101001110,[.raw 2 0x37ddf57 18 0x13d02013b01370133012f012b022302030e]⟩,⟨2,0x11306d11a31820e262,0x1001210110001,[.raw 2 0x1f775fd 16 0x13b0137012f012e012b02030c013d02]⟩,⟨2,0x69734de40ff478982a,0x1002100110100,[.raw 2 0x1fdf5df 10 0x1370136013206013902]⟩,⟨2,0x2005c181ea96c4ff70e,0x20110101100,[.raw 2 0x3fd775f 16 0x13a020304013c013801340132012b0a]⟩,⟨2,0x1ccb3278b155284e258,0x10120101100,[.raw 2 0x3ddf75f 8 0x13a020304013c02]⟩,⟨2,0x6193ed78f348f30ff4,0x10110200100,[.raw 2 0x3dd7fdf 16 0x13a02013c013601320224022302030c]⟩,⟨2,0x12fcfabd5344409e08c,0x10110201100,[.raw 2 0x3dd7f5f 16 0x13a020304013c01360132022402230a]⟩,⟨2,0xc42b23edbd4bf82e68,0x11011020011,[.raw 2 0x3d75ff5 10 0x1390137013206013802]⟩,⟨2,0x1808b1df567e42c6964,0x11211000011,[.raw 2 0x3d75ff5 14 0x1330131012b022402030a013802]⟩,⟨2,0xe7fc0f6ee0f826b10,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013802]⟩,⟨2,0x18b2674290160c6b5e8,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x981c0648b0f3f3dd3a,0x102101110000,[.raw 2 0x37dd5ff 8 0x131020130020304]⟩,⟨2,0x44abd5d4837a4f67da,0x1000110121100,[.raw 2 0x1fd775f 12 0x137020304013c0134013206]⟩,⟨2,0x1564000042dcc5b5e26,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x1370136013206012d020304]⟩,⟨2,0x1998ebc235d004cd22,0x1001100111200,[.raw 2 0x1f5f57f 12 0x13701360132020308012d02]⟩,⟨2,0x8d649749c16e8e89c6,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13b02012d02]⟩,⟨2,0x4cb615b9d78e69634c,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,0x264fe975993dab093f0,0x110011000211,[.raw 2 0x35f5ff5 12 0x12d02013701360132020308]⟩,⟨2,0x32e59b4ca840edae74,0x1021010110001,[.raw 2 0x1f775fd 18 0x13b01370133012f012b022302030e013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16667.length) := [(0x137a4dc784a0bd7aed44,3,15),(0x3071aed880eabc78c58,3,40),(0x1148575146af1e36f58,3,41),(0xe811f6d2a1f640f60,14,14),(0x3743f980cc8fb8ab0f4,14,56),(0x7fed88a5c237732978,15,54),(0x4da30f985205044512,17,46),(0x74506c18a896e79785e,17,52),(0x286eeb7697dc28dbe94,17,59),(0x1259a75834b29a388b4,18,35),(0x4480de015031e7c04b4,18,47),(0xe48f67e83402ae90fc,19,44),(0xfdf456f0ee9f38c070,19,45),(0x402a4cab999d715b33c,19,47),(0xa80faf996df378ad40,22,35),(0x287df2d11c0f21529ac,22,52),(0x9711a76a45c648b5b8,23,25),(0x1fb70d7d1beeb04d85c,23,34),(0x7eb366023992399a4a8,23,35),(0x5c6906c6bb58c71bf8,23,47),(0x3affa0836fc636e2b4c,23,58),(0xb2896dfa0c6eb0426d8,24,34),(0x207ca46bb99a9349630,24,46),(0x1d57c6e8af28e6cab24,24,52),(0x136fb7076c20724039aa,24,59),(0x32def0d75e5ca022d64,25,25),(0xdf6e36ebac6475ed98,25,53),(0x14f20f000df8385c108,26,45),(0x36682cfd92ff35f39b8,26,46),(0x2538124699ffe6f67da,26,51),(0x1b9ec7b2b20ddc1381e,26,52),(0x1be35653c71d2f5ee36,26,57),(0x19b710e2102f2eea124,29,47),(0x6fbc4b0ebbffc81ad6a,30,46),(0xfb0b7b13e80d2511f20,31,35),(0xed1874651b325f8d8ce,31,47),(0x7161b0ddf6fe95d8e4,31,50),(0x88007e583071999ee36,31,51),(0x42a881dd5d62a2c3d78,31,56),(0x343a4c44956bb08ac978,32,36),(0x8c5e1808d4733c3e456,32,46),(0x2624d552b3f2331dc8,32,54),(0x5a3898d8bbd5293a76e,32,59),(0x26cee734818d44b66ac,33,46),(0x304b44d6fa720b36074,33,59),(0x830d9ef69f7a3a5f27e,35,54),(0x4d325d9e3cbce62bfb,38,43),(0x61609f69a80aa2f1a7,39,50),(0xe0e2cb59fd2381e2b9,39,61),(0x863d60e4601b322e2a,40,47),(0xa39010b1dd27cb4440,40,51),(0x97acc8d1e216a7478b3,43,43),(0x9cbf1c3b51ad28131a7,43,58),(0x1ff72f34de6c21bf3939,44,59),(0x37b469e4100ead85cbd,45,54),(0x63bf7149f6e98ae0fd5,45,56),(0x14c8dad39176b76542d,46,46),(0xf34e81ff4d870f651b,47,60),(0xcf6ad02fe87c8ae455,49,49),(0xf89b707545a41295f35,49,50),(0x27f87243a1be206fb25,49,53),(0x1a6515f3f99497bb31,49,61),(0x32f7e15d56b8391da4,50,57),(0xee239060e1c2c77007,51,57),(0x62e8d72dca490c4c6a6,53,58),(0x118de40b256a8c2c5894,58,58),(0x43bdb1d24040a2a9d9b,60,60)]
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
theorem conclusion : AffineWireTree.Solves t16667 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16667

namespace W113Vega13.C00.N16668
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16668
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16668.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x69ea38d0d756cc688b4,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0xbba98446bfe0ae0fe2,0x1100100121100,[.raw 2 0x17df75f 10 0x1380201390137013206]⟩,⟨2,0xbf0a2351a3002e63726,0x1001010110002,[.raw 2 0x1f775ff 14 0x13d0201360132012d022402030a]⟩,⟨2,0x175805a300e817fe840,0x1001010111002,[.raw 2 0x1f7757f 14 0x13d02030401360132012d022408]⟩,⟨2,0x7a3ecddb319e5a9492a,0x110101010002,[.raw 2 0x35dddff 12 0x12f020138012e012b020308]⟩,⟨2,0x2ab62cad43c99819164,0x1001010211001,[.raw 2 0x1f77d7d 14 0x13d0203040134012c012b020108]⟩,⟨2,0x60ea367d3efe8d6205e,0x110101001112,[.raw 2 0x35ddf57 14 0x1360132012d022402030a013d02]⟩,⟨2,0x5b5e9ee4a7aade852e4,0x1002100110100,[.raw 2 0x1fdf5df 10 0x1370136013206013902]⟩,⟨2,0x21c00c3c51772364a2,0x110100201110,[.raw 2 0x35dff57 10 0x134020104013d020604]⟩,⟨2,0x393c73a65f0a2bd5e30,0x20110101100,[.raw 2 0x3fd775f 16 0x13a020304013c013801340132012b0a]⟩,⟨2,0x1753359dba199d3e2e,0x10120101100,[.raw 2 0x3ddf75f 8 0x13a020304013c02]⟩,⟨2,0x1f9728d5931d7335072,0x10110200100,[.raw 2 0x3dd7fdf 16 0x13a02013c013601320224022302030c]⟩,⟨2,0x4e58944c89684a2e8ee,0x10110201100,[.raw 2 0x3dd7f5f 16 0x13a020304013c01360132022402230a]⟩,⟨2,0x36768c06859c41ded2a,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1b272448acb0cb65b8e,0x11011000211,[.raw 2 0x3d75ff5 8 0x133020604013802]⟩,⟨2,0x34b35aa70b24c251fba,0x11211000011,[.raw 2 0x3d75ff5 14 0x1330131012b022402030a013802]⟩,⟨2,0x7de777475a67e99e7c,0x1000110121100,[.raw 2 0x1fd775f 12 0x137020304013c0134013206]⟩,⟨2,0x28bb36bd9660b870c1c,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,0xc09324e6ec8a2c4a2a,0x1201011010011,[.raw 2 0x1f75df5 6 0x13c02013402]⟩,⟨2,0x160708d5177ec5487ca,0x110011001211,[.raw 2 0x35f5f75 12 0x12d02030401370136013206]⟩,⟨2,0xb6a951e81e5f211dea,0x1101201010011,[.raw 2 0x177ddf5 14 0x13c01360132022408013a020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16668.length) := [(0xa2562014c241473d978,1,44),(0x2acc23f0c33e0f5a6790,3,13),(0x8558326662d58a4dbc8,3,26),(0x3d4bbde225271a9a4a4,3,38),(0xcd7518a63603d6eb3e,3,40),(0xc4a0738c10cc327b65a,3,57),(0x27f482765ac80b52092,13,46),(0x10eb5cc4346ba938b038,13,54),(0x1240a00e05cfd81841c,18,51),(0x4fc61c8ee1a306a2070,20,50),(0x1271082c211955014392,23,50),(0x163d2ad8ac680caaf154,24,25),(0x395c55c265fbb564838,24,36),(0x1fc31a50360cf8e7846,24,43),(0x6095150112109f4bb8ba,24,52),(0x2bb1aec7c19eae49e1d6,24,54),(0x1f0892fb9a727e8a21e,24,59),(0x85138ffaba557b9a660,25,25),(0x12a74dcbb565ba58f5e0,25,35),(0x9e445ca6f3bcfe2041e,25,50),(0x5d88ce62e4d188bc416,25,51),(0x6c3570305da96564cea,25,55),(0xfba11ad79ebc1d3a75c,25,61),(0x9915bee0fc5682928a,29,44),(0xe02337b2db8e0cf4fb0,29,47),(0x9fb9e80fa48881c0012,29,53),(0x38bf22259417ba03978,31,31),(0x248d45ee9e836aefa3e,31,51),(0xcec4a9abd5a2fd906c8,31,53),(0x4ee2b953a557e1e4d5a,31,54),(0x29406199201865a7e188,32,36),(0x524d25c69956ca1a3c4,32,52),(0x888dff0bcf9d69efc20,32,54),(0x8fb010e40c7edfeb48,33,33),(0xed30d43a602e8b24990,33,36),(0xa93601d8a4ff6f4d300,33,50),(0x16c379bf291400b7cf32,33,54),(0x4300bd138cf4252f7e6,33,56),(0x4c69cad5810686302c8,35,39),(0x5e0a4b946084a019e2e,36,38),(0x1c7ef538e9b7af6f0d8c,36,47),(0x1e085919022e969a6546,36,53),(0x1ed081e142995b14662,38,43),(0x1310b5fd53843a9fff1,38,50),(0x922d631a3afbcd5ccb,38,54),(0x82e3ab23ac45dcaa0a,39,43),(0x6108a5411c74fa359e,39,46),(0xa74e037013207d2e7c,39,50),(0x2ea3c59a91ed12ae92,39,58),(0x346e4f39a99dd17011,41,50),(0x300ad35d04f3391e8ab,43,43),(0xaeb31dbe2b334cafb07,43,45),(0x2d533b233599d107b190,43,51),(0x3460bc2701c5173ceafa,43,55),(0x419ab08f4599f229043,43,58),(0xf3a2bb75f50579cef5e,44,46),(0x13d408ba865ebe42baf0,44,59),(0x18495831e03cf9f4fe8c,45,51),(0x2fa8be0c856c294dbfa3,45,54),(0x395fa0bcfbe5cec9a62,46,55),(0xdf5988af93dd01a733,47,47),(0x17ed7cca78b14fd36916,49,49),(0x4bd489a8aaef03560a,50,53),(0x23a314a630998127145c,52,53),(0x3b249648be5eadbbfe41,52,58),(0x2224d9f79f5bf30c5c18,53,53),(0xd9ed7401f0dd40c70fa,53,54),(0x21258aea12be0ae612a2,54,60),(0x1a6d5d21dc4ecefd0df9,56,56),(0xf9dd34ac25d14d3a857,57,57),(0x3436bbec3cbc0ac8409,58,58)]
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
theorem conclusion : AffineWireTree.Solves t16668 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16668

namespace W113Vega13.C00.N16669
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16669
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16669.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x5b039c7c70b372,0x1000110121100,[.raw 2 0x1fd775f 12 0x137020304013b0132012d06]⟩,⟨2,0xa18d7c4bdfbca,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x1cb29866c4a2ae0,0x1100100121100,[.raw 2 0x17df75f 8 0x138020132020704]⟩,⟨2,0x1fd484a6d5deca2,0x1100100111200,[.raw 2 0x17df57f 8 0x138020133020604]⟩,⟨2,0x19044bae448f02a,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,0x43c2284d249c25e,0x20110101100,[.raw 2 0x3fd775f 16 0x13c020704013b01380132012d012b0a]⟩,⟨2,0x353d5245bbe0abc,0x1000120110100,[.raw 2 0x1fdf5df 6 0x13702013902]⟩,⟨2,0x1198dfb6abc14da,0x110101010002,[.raw 2 0x35dddff 12 0x12f020138012e012b020308]⟩,⟨2,0x194c5a51872d8ac,0x110101011002,[.raw 2 0x35ddd7f 12 0x12f0203040138012e012b06]⟩,⟨2,0x158888bf7cbe63c,0x1002100110100,[.raw 2 0x1fdf5df 10 0x1370136013206013902]⟩,⟨2,0x9189affb97cb2a,0x110211001011,[.raw 2 0x35f5f75 12 0x13902240401370136013206]⟩,⟨2,0x94f62c58a86a54,0x1001100111200,[.raw 2 0x1f5f57f 25 0xa3c053b0538053505320530021a0418021202111915012d02]⟩,⟨2,0x2e5549b83ab282,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xf6c4e35c9941e,0x110011001211,[.raw 2 0x35f5f75 12 0x12d02030401370136013206]⟩,⟨2,0x1dfb5ae1ca48a1a,0x110011000211,[.raw 2 0x35f5ff5 25 0x12d020a3c053b0538053505320530021a0418021202111915]⟩,⟨2,0xcb092b3a0b9772,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,0x13d2eef6c28ab50,0x210011000111,[.raw 2 0x3df5fd5 6 0x12d02013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16669.length) := [(0xafd4b64605c1e04,1,24),(0x1447f62550208bbe,1,47),(0x15ac35d3c457550,1,53),(0xb947797a22cdda4,3,16),(0x17e30adb4eadb018,3,19),(0x82dd63a32f46ca58,3,35),(0x111bd213f33d9c2,3,41),(0x26371d17ddfff824,3,57),(0x8c39ce482af9324,4,36),(0x16b6b10bb5bc356,15,60),(0x9ee8919aaa2a86,16,46),(0x210ac45e5ba38aa,16,53),(0x1c28bf2ce66b00a,16,55),(0x13aec90a4c44106,16,56),(0x2a09990bf36b104,16,60),(0x67949a53eb80ad6,21,60),(0x12e6045b1ca4668,23,60),(0x8e0d82ec5aa5090,24,36),(0x871fe507d3229c2,24,56),(0xa5685dcb60b8898,24,59),(0xd0d1633d6bb1aea,24,60),(0x75bf21d50df0288,25,25),(0x17c5ee9ec4aa850,25,26),(0x2062143bed5fd10,25,43),(0x76dc541c42f342a,25,45),(0x5b67e48f83055fe,25,51),(0xb4242beb9ad851a,25,55),(0x5fb52a39bb72f40,25,60),(0x1a59445d82bf0b2,29,46),(0x4861b9fccd130,29,50),(0x2d83768e9158d44,30,36),(0x2e3b8a436821f58,30,46),(0x550ce9e50855e9a,30,60),(0xd337edbcb572338,31,35),(0x6b17fd98739b1c2,31,46),(0x2cb45bdb8ca36fc,32,36),(0x253f5602032ede74,33,36),(0x397ea3130f48c06,33,59),(0xf6f825609bbd504,35,53),(0x23670b51af8742fe,35,54),(0x314f942367a6aeba,36,44),(0x2a5ced9983fc9194,36,49),(0x39dd7fe3fd842b46,36,50),(0x7c196c43610eb4a,36,51),(0x14015dcd27aba56a,36,58),(0x2833dec441cc02,39,53),(0x28f994a796db25,39,56),(0xb04f5e1c81c4cf,40,60),(0x603434dbf10875,41,60),(0x3f5d0ad444fc30,42,60),(0x1a3151a15914d3c6,43,45),(0x13513b6c8ed598c9,44,54),(0x82875287658006d,45,45),(0x1d560d109027ec8e,45,54),(0x96073c78f0490a,46,46),(0x710ed27758babf4,46,49),(0x82c42e4fb23ff0d,46,52),(0x2c13cd5145332cc,46,55),(0xfe14eb391543957,46,58),(0xbb556b145847d9f,46,59),(0x5aa52c168bd8ac2,47,49),(0xa17cdd04be31745,47,59),(0x96748d03944b3b8,49,49),(0x13ba9f8b1b8dba30,49,50),(0xb119469ea96bbd,49,59),(0x1115c079bd22119a,50,53),(0xf864ef53e3a6ad9,50,54),(0x90cdf7391c58d08,51,54),(0x6391262ba920649,51,56),(0x5fd9f4212f115c,53,53),(0x16629bf7694737ed,53,54),(0x31169bcb105b158,53,59),(0x1019cac91e2fd533,55,56),(0xeb9fd9a15af21f,58,60),(0x480a1659c7bbe43,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t16669 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16669

namespace W113Vega13.C00.N16672
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16672
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16672.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2adc4,0x112011000011,[.raw 2 0x35f5ff5 14 0x138020b04013701360132020308]⟩,⟨2,35189,0x21011000011,[.raw 2 0x3f75ff5 10 0x138020134020c020406]⟩,⟨2,0x21451,0x1120100111100,[.raw 2 0x17df55f 10 0x134020c020406013802]⟩,⟨2,71743,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013802]⟩,⟨2,19034,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x2961c,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x2a94f,0x10110200100,[.raw 2 0x3dd7fdf 18 0x1380137013406013a01360132022402230a]⟩,⟨2,162,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,76176,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,74911,0x110011000211,[.raw 2 0x35f5ff5 12 0x12d02013701360132020308]⟩,⟨2,65679,0x110011001211,[.raw 2 0x35f5f75 12 0x12d02030401370136013206]⟩,⟨2,1363,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16672.length) := [(3655,0,0),(8288,0,1),(8437,0,2),(9636,0,3),(7892,0,4),(7846,0,5),(9553,0,6),(9100,0,7),(9348,0,8),(9193,0,9),(9730,0,10),(7835,0,11),(7748,0,12),(0x130437,0,35),(4437,1,1),(8339,1,2),(8722,1,3),(8080,1,4),(7955,1,5),(9439,1,6),(8952,1,7),(9100,1,8),(8920,1,9),(9404,1,10),(7895,1,11),(7784,1,12),(0x1c459,1,44),(0xaea94,1,46),(0x15d24b,1,47),(0x653a0,1,54),(4229,2,2),(8200,2,3),(9785,2,4),(8673,2,5),(8564,2,6),(7033,2,7),(9499,2,8),(9442,2,9),(7951,2,10),(9330,2,11),(8039,2,12),(0xe7fe5,2,35),(3281,3,3),(8030,3,4),(8121,3,5),(9333,3,6),(9290,3,7),(7723,3,8),(7852,3,9),(10275,3,10),(9274,3,11),(0x4383d8,3,12),(0x90bc1,3,25),(0x771b96,3,35),(0x6829f,3,53),(0x266960,3,54),(0xe922e,3,55),(3394,4,4),(8949,4,5),(8403,4,6),(9484,4,7),(7966,4,8),(8146,4,9),(10116,4,10),(8907,4,11),(9516,4,12),(4192,5,5),(8921,5,6),(7631,5,7),(9297,5,8),(9235,5,9),(8991,5,10),(9278,5,11),(8051,5,12),(4071,6,6),(10099,6,7),(8045,6,8),(8084,6,9),(8611,6,10),(7582,6,11),(9221,6,12),(0x5c5ab,6,35),(0xa206f,6,57),(4325,7,7),(9075,7,8),(9027,7,9),(9058,7,10),(8113,7,11),(7000,7,12),(3863,8,8),(7865,8,9),(8772,8,10),(9095,8,11),(9885,8,12),(3976,9,9),(8680,9,10),(9155,9,11),(9825,9,12),(3433,10,10),(8225,10,11),(8846,10,12),(4400,11,11),(9057,11,12),(3524,12,12),(0x1a5ee8,12,35),(0x7ae4f,12,44),(69542,12,46),(0x7f0f3,15,36),(0x304ac,16,36),(0x2648f,16,46),(39357,16,52),(14538,22,36),(33746,23,57),(40074,25,25),(0x77cc1,25,44),(7334,25,53),(0x5681b,28,36),(0x47453,31,57),(0x51d04,32,36),(0x25b60,33,36),(65796,35,44),(0x128282,35,45),(0x72932,35,47),(0x11dce7,35,53),(0x830b6,35,54),(0xfc350,35,55),(15071,36,38),(18629,36,40),(0x13f148,36,47),(0x3c3d4f,36,50),(0x1522d9,36,52),(0x234042,36,53),(42378,36,54),(28713,38,57),(6295,39,50),(11097,39,57),(5826,40,57),(0x87d08,43,45),(0x14ded5,44,50),(0xfb814,44,54),(0xa7db1,45,47),(0x4398b,45,52),(0xc3666,45,54),(0xf9a12,45,56),(0xe5c19,45,57),(77426,46,58),(0x29565,47,57),(0x97407,49,57),(0x1946b3,50,54),(0x22fe87,50,56),(0x117e3b,50,58),(0x8df33,52,52),(0x5fb6f,52,55),(0xb78c4,53,54),(55153,54,55),(0x40844,56,56),(0x34bae,56,57),(0xeb482,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(101,![34,18,-36,0,-3,-21,29,40,-17,-17,23,-20,-26]),(93199,![1,-1,-1,0,0,0,-4,2,0,0,1,-1,0]),(142,![34,34,-4,15,40,14,-21,-16,-8,-8,-39,4,27]),(115,![3,4,28,-11,-28,11,-5,29,-26,-26,6,17,40]),(164,![0,32,5,-11,-14,-7,-1,4,6,6,1,-40,4]),(151,![36,9,-24,-40,10,-12,13,11,-15,-15,13,8,-20]),(725,![40,17,12,5,-12,30,-30,29,-31,-25,-18,-10,35]),(1943,![4,-1,-9,26,32,6,-3,-2,13,9,-40,0,-1]),(26844,![1,-1,-2,0,1,0,4,-2,0,0,-1,4,-1]),(2164,![13,-8,-16,0,12,-4,35,-22,-3,-3,-7,40,-13]),(2129,![7,25,14,0,19,5,8,-4,-11,-13,-24,1,40])]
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
theorem conclusion : AffineWireTree.Solves t16672 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16672

namespace W113Vega13.C00.N16673
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16673
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16673.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,21785,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370203040138020b04]⟩,⟨2,17888,0x1100120111100,[.raw 2 0x17df55f 10 0x137020b020306013802]⟩,⟨2,48874,0x1120100111100,[.raw 2 0x17df55f 10 0x134020c020406013802]⟩,⟨2,0x189c8,0x112011000011,[.raw 2 0x35f5ff5 14 0x138020b04013701360132020308]⟩,⟨2,27515,0x112011001011,[.raw 2 0x35f5f75 14 0x138020b02030601370136013206]⟩,⟨2,0x262e9,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,0x22cf7,0x20110100100,[.raw 2 0x3fd77df 14 0x13a0207040132020c020b020308]⟩,⟨2,677,0x110211000011,[.raw 2 0x35f5ff5 16 0x1380224020b06013701360132020308]⟩,⟨2,16866,0x110011000211,[.raw 2 0x35f5ff5 12 0x12d02013701360132020308]⟩,⟨2,0x26cce,0x110011001211,[.raw 2 0x35f5f75 12 0x12d02030401370136013206]⟩,⟨2,96142,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,36623,0x1102100111100,[.raw 2 0x17df55f 8 0x136020404013802]⟩,⟨2,26946,0x1002100110100,[.raw 2 0x1fdf5df 14 0x13701360132060138020b020306]⟩,⟨2,69084,0x1002100111100,[.raw 2 0x1fdf55f 14 0x137013601320203080138020b04]⟩,⟨2,78890,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16673.length) := [(2639,0,0),(4855,0,1),(4385,0,2),(4707,0,3),(4394,0,4),(4521,0,5),(4795,0,6),(5143,0,7),(4226,0,8),(4645,0,9),(4958,0,10),(4805,0,11),(4223,0,12),(2855,1,1),(4532,1,2),(4717,1,3),(5057,1,4),(4482,1,5),(5192,1,6),(4928,1,7),(4573,1,8),(5064,1,9),(3957,1,10),(3806,1,11),(5404,1,12),(0xe5808,1,36),(0x18ce86,1,47),(0x110975,1,53),(0x2b807c,1,54),(0x1af5ce,1,55),(2404,2,2),(4667,2,3),(4867,2,4),(4740,2,5),(4324,2,6),(4486,2,7),(4985,2,8),(4730,2,9),(4603,2,10),(4700,2,11),(4800,2,12),(2327,3,3),(4697,3,4),(4703,3,5),(4694,3,6),(4697,3,7),(4653,3,8),(4703,3,9),(4664,3,10),(4645,3,11),(4701,3,12),(0x83625,3,16),(0xad35c,3,18),(0x15047a,3,24),(0x63edb,3,36),(75819,3,41),(72561,3,46),(0x8457f,3,54),(0x300ee5,3,55),(0x22c81e,3,57),(0x3e53a,3,58),(2510,4,4),(4500,4,5),(5119,4,6),(4185,4,7),(4949,4,8),(4929,4,9),(4304,4,10),(4329,4,11),(5491,4,12),(3080,5,5),(5054,5,6),(5568,5,7),(4334,5,8),(4141,5,9),(3845,5,10),(3954,5,11),(4549,5,12),(2061,6,6),(5746,6,7),(4609,6,8),(4884,6,9),(3955,6,10),(3966,6,11),(4612,6,12),(2807,7,7),(3881,7,8),(4268,7,9),(4183,7,10),(4082,7,11),(4460,7,12),(2597,8,8),(4848,8,9),(4760,8,10),(4845,8,11),(5154,8,12),(2506,9,9),(4683,9,10),(4620,9,11),(5180,9,12),(3003,10,10),(5995,10,11),(3847,10,12),(3015,11,11),(3892,11,12),(0x1a1a18,11,57),(0x22d0a6,11,58),(2857,12,12),(0x3b493,13,57),(0x46896,14,57),(63697,16,55),(0x5a179,16,58),(73302,17,57),(72084,18,45),(16939,24,57),(0xa2f72,24,58),(54504,25,26),(0x2d8e8,25,45),(0x6912c,25,46),(34594,25,50),(0x18cdb,25,51),(0x26e55,25,53),(0x2279b,25,56),(49440,26,26),(0x95333,31,35),(0xa166f,31,57),(37594,31,58),(0x2ff608,35,36),(0x179c1d,35,45),(59061,35,53),(0x22c2b3,36,36),(0x13818d,36,44),(0x52675,36,45),(0x1d1e5c,36,46),(0x2833aa,36,47),(0x46eb04,36,50),(0x251a92,36,55),(28061,38,57),(16387,39,57),(0x85741,43,45),(0x908df,44,47),(27252,44,49),(0xe9d09,44,50),(0x1c302,44,53),(0x1972db,44,54),(93461,45,54),(0x5c23b,45,56),(0x4120b,46,55),(0x9a5ea,46,58),(55030,50,53),(0xada31,50,54),(0xcbdb4,50,56),(0x3430d,51,54),(0x793d0,52,58),(29881,53,57),(0x135d1a,54,55),(0x2cebc,54,57),(0x8649d,55,55),(88439,56,56),(91425,56,57),(0xfae4e,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(93365,![0,0,1,0,-2,0,4,-2,-1,-1,1,0,1]),(666,![1,-3,9,0,-15,0,40,-20,-8,-8,6,3,10]),(73141,![0,1,-2,0,1,1,2,-2,1,1,-1,0,-4]),(118,![21,-17,-10,0,-28,33,8,39,-29,-24,7,5,-40]),(1047,![3,-24,2,0,-10,-24,-19,-22,6,-1,39,40,-20]),(311,![35,36,-21,0,0,-40,12,15,-19,18,13,-1,-2])]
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
theorem conclusion : AffineWireTree.Solves t16673 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16673

namespace W113Vega13.C00.N16675
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16675
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16675.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x3b4466ef49db5b4ac,0x110201010001,[.raw 2 0x35fddfd 23 0x12f02053a0a380a360a24021a0219041802100a010f13]⟩,⟨2,0x1aa9ead0b1cfbecf24,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x105413acf377e23e44,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x1e58c28adff9c3e69c,0x120101010001,[.raw 2 0x37dddfd 27 0x12f02053a0a39053605330a3205300a2302180216061014031417]⟩,⟨2,0x356760060d29b6f248,0x110102001110,[.raw 2 0x35dff57 8 0x13a020139020004]⟩,⟨2,0xd82cc6bc2cefc44ac,0x1002100111100,[.raw 2 0x1fdf55f 14 0x137013601320203080138020b04]⟩,⟨2,0x1f089a295ff924bf0,0x120101001110,[.raw 2 0x37ddf57 14 0x13a0201390130012f022202030a]⟩,⟨2,0x3b5ce05f978aecbc0,0x110211000011,[.raw 2 0x35f5ff5 16 0x1380224020b06013701360132020308]⟩,⟨2,0x1fd968c474282df88,0x1100102110100,[.raw 2 0x17df5df 10 0x12c020c040138020304]⟩,⟨2,0x4f0e47f305895f130,0x1001012110001,[.raw 2 0x1f775fd 8 0x139020004013a02]⟩,⟨2,0x13e4e9ddc6e4cbd31c,0x20110101100,[.raw 2 0x3fd775f 16 0x138013701340203080132020c020b06]⟩,⟨2,0x317fe98a00fa842fc,0x21011000011,[.raw 2 0x3f75ff5 10 0x138020134020c020406]⟩,⟨2,0x84c5d49aca51d4e70,0x11021000011,[.raw 2 0x3d7dff5 10 0x138020137020b020306]⟩,⟨2,0x333fdba70ceb32c04,0x11012000011,[.raw 2 0x3d77ff5 10 0x13802012c020c020306]⟩,⟨2,0xb149a24e0f8492664,0x110011000211,[.raw 2 0x35f5ff5 12 0x12d02013701360132020308]⟩,⟨2,0x3cd3ea215468e1b78,0x112011000011,[.raw 2 0x35f5ff5 14 0x138020b04013701360132020308]⟩,⟨2,0x1b874496b349d3d998,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,0x137fa8842064b24170,0x1000110121100,[.raw 2 0x1fd775f 10 0x1370203040132020b04]⟩,⟨2,0x212e42daf549a0e74,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x13901360132022408012d020304]⟩,⟨2,0x637a85465edf0ee48,0x1001102111000,[.raw 2 0x1f5f57f 14 0x13901360132022402030a012d02]⟩,⟨2,0x1ef0cdac5f0bbe7f0,0x1001011210001,[.raw 2 0x1f75dfd 10 0x1390200040134020104]⟩,⟨2,0x951d8fdfae014fa20,0x1001210100110,[.raw 2 0x1f777d7 14 0x13801370136020108012f020304]⟩,⟨2,0x9460e94c3e6e6950,0x110012000111,[.raw 2 0x35f7fd5 14 0x12d02013901360132022402030a]⟩,⟨2,0x4ff700cfc26301f4,0x110100201110,[.raw 2 0x35dff57 10 0x1340201040139020004]⟩,⟨2,0x2eafb1699f32350cc,0x1011210001,[.raw 2 0x3f75dfd 16 0x139012f012e0203080134020c020106]⟩,⟨2,0xb6309ed7ca090c9fc,0x1021010110001,[.raw 2 0x1f775fd 14 0x1390130012f022202030a013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16675.length) := [(0x46039528f33a46fde0,3,15),(0x1883afc25a76c5ad7c,3,38),(0x719f39677721856b0,3,40),(0xd91453244ca42956e8,11,26),(0x131708cb813779edf8,13,14),(0x16389d20c651b1a968,13,18),(0x56408ba52783c8c14e,13,54),(0xc057b41a792a61820,14,48),(0x535552c326139e834,14,58),(0x7aa2645d24a70bdc4,15,54),(0x6e7cde0d8c565b60,16,26),(0x5c064580a30df7da40,16,45),(0x213b7376b81922be0c,16,48),(0x1cfd6793d30545578e,16,54),(0xe0612375fe1f446a8,17,58),(0xf1f67dc49e27db40c,19,57),(0x35c32418d5cd75f48a,20,54),(0x16d8dfd225d4f4b35c,22,52),(0x33ec7240b39fc250bc,24,52),(0x187c8f8626530fa644,24,55),(0x12e3cec6d7919c6c28,25,25),(0x37a95aaaea2e67ba48,25,55),(0x5d7f45ecd97172b8c,25,57),(0x3791d64476c6db1f0,26,26),(0x8755c58fab84d01d0,26,36),(0x10aca76505eb659874,26,54),(0x1536437131c6aa097c,29,44),(0x6462884eafa4ac8004,29,47),(0x15b0d5e45fa4ad00c8,29,54),(0x23550c995d85e67ac,30,52),(0x34c1f1d5bf4dbe03a0,31,35),(0x5b681ad416371bcb78,31,47),(0x1373da435eff4d5820,31,50),(0x34d5ed58dff60e33d8,31,51),(0x2fbe2f3baada682850,31,52),(0xb1806c5dc6bd7056e0,32,36),(0xc00597438b85b61c8,32,46),(0x6dae9f3aef1bb863e2,32,54),(0xec6337f18cb3baa30,33,33),(0x96274ab103ac6327c,33,45),(0x2e46c17e01fadaec8,35,39),(0xf5b51f9887d249be0,35,42),(0x249a9a097cf65a8be4,36,38),(0x8506b31f68bc2ef6,38,52),(0x897386a9225f516a9,38,54),(0xb754fdc7723d488f0,39,51),(0x5353b13b259e49d00,39,52),(0x285d52df07b75e32,39,57),(0x2c87964e3780d1ac6,40,47),(0x6880b9e72d705f24,40,51),(0xabb0fccc553e4ef2e,40,52),(0x30d0297898bf33d36,41,47),(0xce794c51aed3061fc,41,57),(0x496164e2d59e2d8bb8,43,43),(0x35c94ba7cd269b8792,44,53),(0x48a95478bb4cde253a,45,48),(0x2b01eff2de9d675e68,46,55),(0x2c317d629ec1380778,49,49),(0x9a8167f239a28b36f,50,54),(0xa6253bc830b5f54c8,52,56),(0x3f9b04a6f8644c7998,53,54),(0x4e4e2fd4ba8a4c672,53,58),(0x23e12c65c5a2e082ca,55,55),(0x1a7d0e77c5bc6a0398,56,56),(0x10fdac3e823e92c7e56,56,57),(0x98e0bdcd82e0b502c6,58,58)]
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
theorem conclusion : AffineWireTree.Solves t16675 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16675

namespace W113Vega13.C00.N16676
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16676
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16676.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x172755915b4df5a5c,0x1100120111100,[.raw 2 0x17df55f 10 0x137020b020306013802]⟩,⟨2,0x1d7b56063e2619c8e,0x1002100111100,[.raw 2 0x1fdf55f 14 0x13a013501340203080138020b04]⟩,⟨2,0x2fb34a224e1d13dd2,0x1001010210001,[.raw 2 0x1f77dfd 29 0x13a02053805360f340532052c012714241423082104190a030a011e19]⟩,⟨2,0x17b67b5180f273d6ae,0x1001010110002,[.raw 2 0x1f775ff 14 0x13a0201360132012d022402030a]⟩,⟨2,0xf951b0cbfe73358b2,0x1001010111002,[.raw 2 0x1f7757f 14 0x13a02030401360132012d022408]⟩,⟨2,0x144f560ec61f4a12e0,0x110101001112,[.raw 2 0x35ddf57 14 0x1360132012d022402030a013a02]⟩,⟨2,0xa4cfdabf8865a8b8,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x844719f32ddb05064,0x120101010001,[.raw 2 0x37dddfd 27 0x12f020f390536053505340a330a3205300a230216081028031917]⟩,⟨2,0x3420936bb7be3a91a,0x110201010001,[.raw 2 0x35fddfd 25 0x12f020a380a360535052e0a2402190418041014030a011415]⟩,⟨2,0x119f3ab1febb85f658,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x4caa38d74c01f529a,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0xca9d331cb13c1a814,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x13a0135013406012d020304]⟩,⟨2,0x1533c9b67ce8e81d44,0x20110101100,[.raw 2 0x3fd775f 16 0x138013701340203080132020c020b06]⟩,⟨2,0x95e2d8f2eb6faa64e,0x21011000011,[.raw 2 0x3f75ff5 10 0x138020134020c020406]⟩,⟨2,0x54e1eccc3d366ce66,0x12011000011,[.raw 2 0x3df5ff5 8 0x138020136020404]⟩,⟨2,0x7001778249d02b3d8,0x11021000011,[.raw 2 0x3d7dff5 10 0x138020137020b020306]⟩,⟨2,0xc4d27cfaf4a5378e,0x11012000011,[.raw 2 0x3d77ff5 10 0x13802012c020c020306]⟩,⟨2,0xeabc6062f2805952e,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,0x149e5d0afd4e4f100,0x1020110100100,[.raw 2 0x1fd77df 14 0x1370134012b060132020b020306]⟩,⟨2,0x4602aac3bee09a9c8,0x1000110121100,[.raw 2 0x1fd775f 10 0x1370203040132020b04]⟩,⟨2,0x149b55925a04a1008,0x1020110101100,[.raw 2 0x1fd775f 14 0x1370134012b0203080132020b04]⟩,⟨2,0x3445203ff10e86f9c,0x1001210100100,[.raw 2 0x1f777df 14 0x1380137013606012f0203020106]⟩,⟨2,0x90f8fe2fc52abacf0,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0xad643f872e15b5c8,0x1001011210001,[.raw 2 0x1f75dfd 10 0x1390200040134020104]⟩,⟨2,0x4556c0bf340dda7ae,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,0x559951df4fb352ec,0x1001210100110,[.raw 2 0x1f777d7 14 0x13801370136020108012f020304]⟩,⟨2,0x53393ce405a0731f2,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x13901360132022408012d020304]⟩,⟨2,0x314843cc8a861caf2,0x110100201110,[.raw 2 0x35dff57 10 0x1340201040139020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16676.length) := [(0x2c23b651fe1e6e3f4c,1,26),(0x3ac0704dc6f503d5ac,3,13),(0x41da8d1d5a1049bd54,3,33),(0xe02b91342d1c6cf46,3,38),(0x5a0c72aa2143a5ae,3,40),(0x387e4fb465badb99dc,12,13),(0x2e0aa4e375e1c4874,13,14),(0x6398d037101ef12408,13,54),(0x434220328922d6104,14,14),(0x12c23e3efc1bc4e172,14,45),(0x1622c2e1aad270123c,15,36),(0x797ee76a304de2fc8,15,54),(0x44ac6ed717429d214,16,16),(0x51da96553edf62b0,16,26),(0x2f08fff7113d4e0cf0,16,35),(0x1ce24709979133bc42,16,45),(0x15286f18875c3db96,16,55),(0x8404bc4552cfd35d4,20,36),(0xbb24813b2125f49a10,24,35),(0x3aafbf0ac22a652264,24,36),(0x2821878c348be01100,24,52),(0x4d13aac2a6f0acc08c,24,54),(0xfa6c68deea959b450,25,26),(0x606c20f94c107f8ee,25,55),(0x98d183a8ebe301f26e,25,57),(0x704482220003764ba,25,58),(0x39760a691529872fd8,26,35),(0x283d01b6d0310bdb36,26,54),(0x35e3a2158eb2edf974,29,44),(0x11a91c9160a6f9e312,29,47),(0x1866113977c43920ba,29,53),(0x2be8a483fffe95657e,30,52),(0x18f525cf0a43b47bd4,30,54),(0x7d17d04f95fed4fa3c,32,36),(0x1f02e6d67fdfcc833a,32,54),(0x10ee69cf8134e43380,33,33),(0x1394fd0843ba85b9ba,33,53),(0x129910b568a26712fa,33,54),(0x13828bb56b5824bb8,34,57),(0xef376cd4836043cdc,36,38),(0x67f3aaea372d0b4c,38,50),(0x675a9a93e4981effb,38,54),(0x30bd7f8c5dcd5f28b,38,56),(0x149affc588bfd9686,39,51),(0x29bdf9227fee18cc4,39,52),(0xcea0639d5b6cfe82,39,53),(0x5b2887db9276d1c75,39,56),(0x32f761325956e18d8,40,50),(0xe945da96c346baff4,43,48),(0xbf7db8089a7b0657c,43,53),(0x9c8b95f90663c8395,44,46),(0x51ae08246723f9c7,44,54),(0x4e9517d8fb1397e17b,45,48),(0x69b9ae2a54e1d2ebf,46,46),(0xf6461bc908a930c77,46,49),(0x22e56eafb6f08702c1,46,57),(0x2c91f907feec183d55,47,50),(0x1539447a13c60e869d,49,49),(0x4a163074e28d7296bd,50,57),(0x196a05018b16e4dc68,52,55),(0xe317df3c060dabbe70,52,57),(0x522256a1deecc26072,53,53),(0x1a80a71a11c18508a7,54,57),(0x3047ebad7ac5cecd21,56,56)]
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
theorem conclusion : AffineWireTree.Solves t16676 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16676

namespace W113Vega13.C00.N16679
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16679
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16679.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x38d006db60ca0a956,0x110101000120,[.raw 2 0x35ddfdf 8 0x138020139022204]⟩,⟨2,0x105420c2e664c7cbe,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,0x1ec0cda9f238ae680,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0x8527c68d668f478,0x120101010001,[.raw 2 0x37dddfd 25 0x12f02053905380537053405320530052b1423061804100f15]⟩,⟨2,0x3fed83f12fd77b9a,0x110201010001,[.raw 2 0x35fddfd 25 0x12f020539053805370536052e0a2402190418021402100f15]⟩,⟨2,0x2281e953f45850ab0,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201390134012e020c08]⟩,⟨2,0xc44c1fb5c67c33a0,0x110201001011,[.raw 2 0x35fdf75 21 0x13702240405310a30052f052c0219061802100f0f]⟩,⟨2,0x56dc68e7e7633ac6,0x120100101100,[.raw 2 0x37df75f 19 0x1340205320a2b022102190218020f020d0f0f]⟩,⟨2,0x91133fa7caadf6de,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,0x1726d86557e55b6ee,0x1002110110100,[.raw 2 0x1fd75df 19 0x5310a30052f052c0219061802100f0f013702]⟩,⟨2,0x92b5ecedf3cc52b6,0x1001211010011,[.raw 2 0x1f75df5 27 0xf39053605350531052f0a2e0a2b2824021d0418040d1917013402]⟩,⟨2,0x9dbb78d4ce3b9fe6,0x1012010001111,[.raw 2 0x1df7f55 10 0x1390134013006013102]⟩,⟨2,0x6fbb5b5fd06fe0f8,0x21011010011,[.raw 2 0x3f75df5 10 0x1320207040134020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16679.length) := [(0x43b8904972e218f8,11,33),(0x7437a71ad303ba15a,11,57),(0x366eb21978bd99c54,12,16),(0x12b38b19d57b85f6cc,12,46),(0x4f0810dd62d2e10a8,13,45),(0x6e6cdfc715c0c4e48,13,54),(0xa9115c59100077490,13,57),(0xfabf5b5b500383a80,14,36),(0x4be7a5014361957d0,14,51),(0x408ee09cfe8b7c98a,14,54),(0x345e28f0f4cd5636,15,52),(0x356027c6ebdcceb02,15,54),(0x2593f54b2e8babbf4,16,45),(0x7f845c5a8abf3796,16,52),(0x4d2362e048e17fc,18,35),(0x193085681e56f87c2,19,47),(0x986f6bd395906c58,21,36),(0x1c6d2b41a68070158,23,49),(0x12f2dde43984f345a,23,56),(0x355ee185bf3c392c,24,24),(0xbfbc527f2135e278,24,43),(0x25b494fddae3765e,24,44),(0x217849649feb4aff6,24,45),(0x1fab1aad4ef9c92cc,24,46),(0x3f9c420f4fda258ee,24,49),(0x84b60e79598577b4,24,51),(0x3ec75c4e6c886cb38,24,52),(0x1ef9c7406d00e67c,24,56),(0xa56fae78b02ab748,25,25),(0xd3d66c572f97b358,25,49),(0xd31363f65c1f516,25,54),(0x5534ba5d8e6c2ccda,25,55),(0xf72ba3724228135f8,26,35),(0x1b3e1e666c6be93d0,26,57),(0x1ae04812ddb360766,29,44),(0x2678088b85ff9716e,29,47),(0x2cdf6965d7aaff318,29,56),(0x31640e90c013c7436,30,52),(0x35d594261353f21ee,31,47),(0x33abc08f69bcfef74,31,51),(0x18a354013f8d6dd73c,32,36),(0x1b2df9797355d596a,32,46),(0x52a1a5e8a337c2666,32,55),(0x7542decd8f39cbb6,33,47),(0x21ca6e71c1b159620,34,35),(0xe0e772fe73353b73a,34,44),(0x25870273d4bab506d8,34,45),(0x120f0ba421f306a38e,35,55),(0x2461e016efc3c398,36,42),(0x27ea651ec50117db6,36,44),(0x10a0288bb6fc8a329e,36,53),(0x67c7b4240d1a10f70,36,56),(0x1b62961a565d27b5,38,51),(0xb72d622b7a7e790,38,55),(0x37bd566a093420c6,39,55),(0x4ac95c108b8cd6bf,39,56),(0x758bcf32fbd28094,40,52),(0xc8137113132c6e9,40,56),(0x472214978eb76d6e,41,47),(0xcf66b2cc9b60d4213,43,43),(0x8b9ba8899660f0b09,43,49),(0x1569feeddcd592dc9,43,51),(0x2b10b3ae714385f0f,43,54),(0x73c9bc983c6aea1df,44,49),(0xd724062aea9a6a20,44,50),(0x3df6ada4a0864b34,45,51),(0x24c5ed57f482910a4,45,54),(0x50a337331b681e870,45,55),(0x224d51bc6568179a3,46,53),(0x39e3cfff8d176ee92,46,56),(0x59ebd79fdca744f2,48,54),(0x24560afba436bf698,49,49),(0x168ee6e925b39f058,49,50),(0x578e362b40a341d81,49,56),(0x2169c1ea3ded4b016,50,54),(0x2926c82507eeb2a97,51,56),(0x57a2cba23365f63d7,53,54),(0x5ff24c3b8f70a3361,54,57),(0x6df767ace5dc38d29,55,55)]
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
theorem conclusion : AffineWireTree.Solves t16679 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16679

namespace W113Vega13.C00.N16682
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16682
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16682.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x47a26,0x110201001011,[.raw 2 0x35fdf75 25 0x137022404053a0a3905383730052f322c0229041932187813]⟩,⟨2,95844,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0x2df79,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,32565,0x1002110110100,[.raw 2 0x1fd75df 23 0x53a0a3905383730052f322c0229041932187813013702]⟩,⟨2,0x1df32,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13b020134020704]⟩,⟨2,85626,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,61640,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,7777,0x1201011010011,[.raw 2 0x1f75df5 6 0x13a02013402]⟩,⟨2,0x1b632,0x1012010001111,[.raw 2 0x1df7f55 8 0x130020304013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16682.length) := [(1572,0,0),(3425,0,1),(3585,0,2),(3092,0,3),(3240,0,4),(3262,0,5),(3254,0,6),(2982,0,7),(3386,0,8),(3380,0,9),(3414,0,10),(3814,0,11),(3085,0,12),(2346,1,1),(3688,1,2),(3039,1,3),(1837,1,4),(1379,1,5),(2931,1,6),(3849,1,7),(4103,1,8),(4099,1,9),(3489,1,10),(3095,1,11),(4580,1,12),(0x913ca,1,47),(1471,2,2),(3515,2,3),(2979,2,4),(2867,2,5),(3069,2,6),(3267,2,7),(3482,2,8),(3534,2,9),(3729,2,10),(3235,2,11),(3728,2,12),(2418,3,3),(4142,3,4),(4255,3,5),(3878,3,6),(0x5446fe,3,7),(2910,3,8),(2901,3,9),(3002,3,10),(3952,3,11),(2327,3,12),(0xecd775,3,35),(0x19f41b,3,47),(0xd60ce,3,50),(0x2dde8,3,52),(0x30681a,3,55),(0x6610d,3,56),(0x7e47ae,3,57),(2719,4,4),(5834,4,5),(3784,4,6),(2826,4,7),(2350,4,8),(2384,4,9),(2848,4,10),(4064,4,11),(1791,4,12),(2578,5,5),(3932,5,6),(4208,5,7),(2948,5,8),(2956,5,9),(2130,5,10),(4156,5,11),(1965,5,12),(0x20182b,5,36),(2180,6,6),(3384,6,7),(3250,6,8),(3212,6,9),(3480,6,10),(2680,6,11),(2209,6,12),(1229,7,7),(3311,7,8),(3281,7,9),(3468,7,10),(2350,7,11),(3531,7,12),(1801,8,8),(3642,8,9),(3557,8,10),(2135,8,11),(4400,8,12),(1773,9,9),(3577,9,10),(2143,9,11),(4310,9,12),(1958,10,10),(4082,10,11),(3021,10,12),(2589,11,11),(2697,11,12),(2835,12,12),(0x252f1,16,47),(0x425f8,19,36),(0x38922,23,56),(0x4bc82,23,59),(0x24e5d,24,45),(0x1ec56,24,47),(0x2c7e1,24,55),(0x44fd3,25,36),(0x7a03b,25,47),(0x54cf7,25,55),(0x41229,25,59),(0x1e10a,28,36),(62963,31,55),(0x8f6fd,33,36),(0x47af34,34,36),(0xa65bc,34,47),(0x27640e,35,36),(0x2ad6c,35,44),(0x254072,35,46),(0x175761,35,50),(0x29402a,35,51),(0xbcc28,35,56),(0xe3f0e,35,59),(47249,36,44),(0x4228cd,36,45),(0x1156d9,36,46),(0x149169,36,47),(0x23be22,36,50),(0x47ccc0,36,55),(23386,39,46),(14977,40,51),(12692,40,59),(49484,43,45),(0x122ecd,43,46),(0x504f5,43,51),(77597,43,55),(0x14a64f,43,59),(0x92d42,44,46),(0xa6991,44,49),(0xa1edb,44,50),(0xda772,44,57),(0x9b1c9,45,48),(0x8a732,45,51),(0x502f9,45,55),(0xdea6d,45,56),(0x1034fd,45,57),(0xc87cf,45,59),(4816,46,56),(51463,46,59),(0x68d8c,47,51),(0x1b388,47,58),(0x3e2b9,47,59),(0xb2f90,50,54),(0x10f7a9,50,55),(92668,51,54),(0x1ed3cf,51,55),(55027,54,56),(0x92412,55,56),(0xed12a,55,58),(0x1bb97e,55,59),(0x1238f4,57,59),(0xb831c,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(16080,![0,0,1,-1,0,0,1,-3,0,0,1,-4,1]),(65,![13,-3,-7,-22,-10,-30,-30,2,11,11,14,3,40]),(2561,![16,-9,-13,15,-4,-28,12,-2,-1,-1,40,3,-26]),(95,![9,-7,-3,6,14,12,-30,4,-17,-17,3,40,3]),(655,![10,-7,10,12,7,-30,1,40,9,9,-15,6,16]),(1313,![7,40,14,-8,-39,-31,-16,-12,-5,-5,19,12,20]),(1552,![5,-22,-6,12,33,31,-2,-20,-25,-25,6,40,-31]),(162,![11,40,24,-2,-26,20,-9,-27,-35,-35,13,-11,24]),(330,![29,-8,-30,13,-1,-20,-12,3,-5,-5,40,-7,6]),(5480,![2,5,8,40,6,-8,-5,5,0,0,-14,9,15])]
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
theorem conclusion : AffineWireTree.Solves t16682 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16682

namespace W113Vega13.C00.N16685
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16685
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16685.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x6dbfb2c0755316c561c67fb8,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,0x9b2264e2377241472dc2830,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13b02013a01360132022402230a]⟩,⟨2,0x30de6db47cc247a44707d98,0x120100101100,[.raw 2 0x37df75f 19 0x1340205320a2b022102190218020f020d0f0f]⟩,⟨2,0x58e6a2d675df95fa50b2f4d2,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0xd35cd36597a0d99466c74e,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,0x2ed472c65ea06f3cfa0b0f18,0x110210001110,[.raw 2 0x35f7f57 21 0x13c02053d05390532052b0a240219041804120a11]⟩,⟨2,0x8297d2de384bf77a4266ac2a,0x110201001011,[.raw 2 0x35fdf75 25 0x137022404053a0a3905383730052f322c0229041932187813]⟩,⟨2,0x603ed7e7188c8a5f99297116,0x110100200100,[.raw 2 0x35dffdf 17 0x13902012801270a210a1a181946033c0d]⟩,⟨2,0x7eb2ee5b6c87e23d9849fca,0x1101021010011,[.raw 2 0x177ddf5 6 0x13a02013b02]⟩,⟨2,0x21df8c3f6c98c2aa7630054c,0x1020110101100,[.raw 2 0x1fd775f 17 0x13b020c04013a0139013701320204020b]⟩,⟨2,0x5ec28146f1af15bb847c7ba,0x121001010011,[.raw 2 0x377ddf5 17 0x13a0139013701320204020b013b020c04]⟩,⟨2,0xdfdbd9ec968804bfbfd2878,0x121001001011,[.raw 2 0x377df75 21 0x13702053d05390532052b0a2402190418040f0a11]⟩,⟨2,0x2e6b10853e685eee037e12e4,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x72963389c3fba0be1d940d2,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0xc402024ae2e8342180db128,0x110201010001,[.raw 2 0x35fddfd 27 0x12f02143c053b19360a350a2e052b14240c190218061428032d17]⟩,⟨2,0x191db3961738628dbee81434,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,0x1eec6934389d909a0fac0ffe,0x1002110110100,[.raw 2 0x1fd75df 23 0x53a0a3905383730052f322c0229041932187813013702]⟩,⟨2,0x4b12c5dda23df3c14a9b8846,0x120110001110,[.raw 2 0x37d7f57 25 0x13c02053d053b05390f320a2f0a2b1e23061804121e0c1415]⟩,⟨2,0x5efdbfef531e2343370382,0x1110110001210,[.raw 2 0x15d7f77 19 0x13c020c040a3d05370534052f04190618050d]⟩,⟨2,0x8ec601d2f330e9ab2ba8b0ac,0x110001000211,[.raw 2 0x35fdff5 22 0x13d02012a01290128012701261421141a461801af11]⟩,⟨2,0x9b2efc91d94d73eb691e6f2,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x87457f86e1f08c2bddc48ac,0x1012010001111,[.raw 2 0x1df7f55 8 0x130020304013102]⟩,⟨2,0x1f49137830b59b6537529f2e,0x12001010011,[.raw 2 0x3dfddf5 10 0x13202013b013a013606]⟩,⟨2,0x1715e2599ff5bca1e6832c58,0x1201110001,[.raw 2 0x3f7d5fd 21 0x53d05390a37052f0a2404190618050f013c020c04]⟩,⟨2,0x5e1c6f375e733a611acb7ca,0x1021001110001,[.raw 2 0x1f7d5fd 25 0x53d053b05390f320a2f0a2b1e23061804121e0c1415013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16685.length) := [(0x240c73ebbe377dab0d3e484a,12,40),(0x284faf7a3e07200a38ece4b2,12,42),(0x71f019b384bb8123e9607e5a,13,48),(0xacc933cb977670d12f4869cc,13,54),(0x43e48ee3d146f4613e515c92,13,55),(0x3dd823fae057c8d004c9b9f4,14,55),(0x160da070a1b67694e4fc0e14,15,15),(0x78d41ba7e2c3dbb501d085e2,15,54),(0x15c50eaef645433483ddc714e,15,60),(0x29523d01578c9f215dc90e8,16,16),(0x61ba17141e18be21f3c3eb04,17,54),(0x2e8f00906ca230de0b8c46d8,18,18),(0x31b3eaf0c28b38a8c0cc3d4,19,54),(0x3c851631a15974744d7f7c06,19,56),(0x6e6adaa5f6a070e83ceac690,20,57),(0xad3be35a3786f1be66670e2,22,60),(0x13b82844f8ebcb6298c2ff7c,23,25),(0x587dd7056a095e79b54646ba,23,50),(0x741fe78d2a01d91dec6bbf8,24,24),(0x11a3c7143874541d6854fb5c,24,38),(0x17e98ae57ceed640bd5a5fc8,24,41),(0x11ba5eae8612f2788512e794,24,49),(0xa0db6e8351e20453860d9c80,25,25),(0x6d42d855a9d3e41117e14,25,39),(0x35d2d4b27a7f3e53f162b76a,25,53),(0xa907093158aec024ff663f42,26,61),(0x93dfe079ec1f4272c13fbad8,27,50),(0x8f6d11127e7569df6373fe4,27,55),(0x8f170b8ebf2110fff93dba0,28,57),(0x6fa8c56cbbbf0ad6225183f8,29,49),(0x44d9eb3392fa122042118a52,30,57),(0x1d554426b598766064d46bf4,30,61),(0x11d6195066571513fca9dee58,31,35),(0x5e704ab1683e44ff0570c550,31,50),(0xb20ede840db109b4cd0d6df8,31,55),(0x4b3d5c91a782191c276601b4,32,44),(0x80cf6f4b42239bcfd666433a,32,57),(0xd62317ce40a1b4e4ab9e389a,33,47),(0x1be7fd57431923f0aea4e968,33,57),(0x252890c89003ef66885c1b92a,33,61),(0x17951b6a5e87989081452834,36,38),(0x13ba1ef3b711e54bf0ff85fa,36,40),(0x5b1f307942fa93f91206ac9c,36,41),(0x1610f514728794bc6e77f94,36,42),(0x484c675c8c7b3e3f116519b,38,50),(0x893cb0514b24cd70e775f46,38,60),(0x6e5a5cfe2e2b9bd972481f6,39,46),(0x19239aa52bf9451b178db21,39,50),(0x125367bbbe6386e20f38330d,39,51),(0x47dcf0e8b365d29c2c801ee,39,53),(0x2b9e0c2ecf123ca880d8ecd,39,55),(0x64674c80f1ca7b8878f910b,39,56),(0xeecc3f88dd8b42ac3bcabc2,40,47),(0x94085531e9f60c9a92d1609,40,48),(0x15b507b995e3a1008f709c71,40,50),(0x110ffb5aea7298fbf9222588,40,55),(0x23f5c458ca985603fa875db9,40,57),(0x421b55e22312f351418fbbe,40,61),(0x2a6ec405634b89e096751d1,41,54),(0x23a38a031d153d85c286b120,41,55),(0x42ee65da6ad7083ff0c5b75,41,56),(0x47158d20893aeeced707339e,41,61),(0x2c8da3cd47c4a4c5ce20a795,42,61),(0x87afa9b95f0ad6de13de888a,49,49),(0x51344395c78867287d6ee446,49,53),(0x4da71344562cdb40f2d3a8b9,53,53),(0x262ba45ff9d94b3a17ef1d6e,59,59)]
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
theorem conclusion : AffineWireTree.Solves t16685 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16685

namespace W113Vega13.C00.N16686
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16686
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16686.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x4d8acc902e3c6b893316,0x110201000110,[.raw 2 0x35fdfd7 8 0x13802013d020004]⟩,⟨2,0x8dbe1cf751bd1a5bbf2c,0x110201001011,[.raw 2 0x35fdf75 25 0x137022404053a0a3905383730052f322c0229041932187813]⟩,⟨2,0x8f8ffeb0d158f753f6a2,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0x3074203119c138f71180,0x120100110100,[.raw 2 0x37df5df 10 0x139020404012b020304]⟩,⟨2,0x1dd494e352be5b60ef58,0x120101010001,[.raw 2 0x37dddfd 25 0x12f02053c053805370532052b14230618021602100a0c0f15]⟩,⟨2,0xa6660fbb5322e32a190c,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0xef850bb9328831063c4,0x110201010001,[.raw 2 0x35fddfd 27 0x12f02143c053b19360a350a2e052b14240c190218061428032d17]⟩,⟨2,0x8361ba644b2b717e12cc,0x110021000111,[.raw 2 0x35fdfd5 6 0x12d02013d02]⟩,⟨2,0x7d6c8cdf32552c376bd4,0x120101000110,[.raw 2 0x37ddfd7 14 0x13802013d0130012f022302030a]⟩,⟨2,0xcf19e153c6cfb191b42,0x1012010001111,[.raw 2 0x1df7f55 8 0x130020304013102]⟩,⟨2,0x86f78fa22294906cee0,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13d02012d02]⟩,⟨2,0xdeee67edcc0ab7042ee,0x20110101100,[.raw 2 0x3fd775f 17 0x13b02013a013901370132040c0204020d]⟩,⟨2,0x2f78195055497143ff2a,0x110100200100,[.raw 2 0x35dffdf 17 0x13902012801270a210a1a181946033c0d]⟩,⟨2,0x71ab03beb101a86339ea,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,0x1729ff875234baca7bc0,0x1020110101100,[.raw 2 0x1fd775f 17 0x13b020c04013a0139013701320204020b]⟩,⟨2,0x2c18e1a4d00076425f18,0x1002110110100,[.raw 2 0x1fd75df 23 0x53a0a3905383730052f322c0229041932187813013702]⟩,⟨2,0x6a734615530bbb934c4,0x1011210011,[.raw 2 0x3f75df5 21 0x53c0537052f052e0220061902180a0f0134020c04]⟩,⟨2,0x3df0f9714bd5d65586a,0x10120101100,[.raw 2 0x3ddf75f 6 0x13b02013a02]⟩,⟨2,0x839e0d2e64b7ed406d2,0x121001010011,[.raw 2 0x377ddf5 17 0x13a0139013701320204020b013b020c04]⟩,⟨2,0x367c75e6eb94111769d2,0x102101110000,[.raw 2 0x37dd5ff 8 0x131020130020304]⟩,⟨2,0xe0dd1d0c309e1148864,0x1210111001,[.raw 2 0x3f7757d 14 0x13d012f012e0203080138020c04]⟩,⟨2,0x1686f3ba5adeb2cdcbb4,0x1021010111001,[.raw 2 0x1f7757d 14 0x13d0130012f022302030a013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16686.length) := [(0x1521beceb7101ac92962,3,41),(0x51bd4d79cecad5ad4f2c,12,14),(0x1fb0cfd6aa24376c78b2,12,42),(0x270f658b64d03d26482c,13,24),(0x70d5f89d3072e28723a0,13,31),(0xf631bac2f7c515d652a4,13,45),(0x232117124c35c41c92052,13,54),(0x1116534054646bfe2d72,14,54),(0x1388772b88de7854f30a8,14,60),(0x16e7eb95449932e94024,15,26),(0xc0309b58d443d78fff28,15,54),(0xa2dc412cb8b403981a04,17,57),(0xb16f807e3ec2ddd4b4f4,18,35),(0x106da9cf37b7f4d0bbd4,19,35),(0xc08204a2f1a4a7a38e0,19,44),(0xdd55ff41f134c6634fd2,19,47),(0xbf6a2c6f9ec668504720,21,55),(0x4fca52a6f1f58d146d96,21,57),(0x59ba2457f5a0db6ba058,23,25),(0x8840775b0987627b4c22,23,55),(0x6546ce114c71860e83da,23,61),(0xa5626655c01698c44784,24,24),(0x49fafd3815e40c5464,24,38),(0xe71c1bac1ba1243cd1a,24,40),(0x7c320bcf10f13e8e9620,24,57),(0x5d63934c526153c075fc,25,25),(0x3b38f23f8180ee9b6d4c,25,44),(0x59c6f34d8a75eb80caf8,25,55),(0x157550cb8f180e517fc62,25,56),(0x38e30324faadb89a8269c,26,35),(0x5a6de60d3b9cc732fa72,26,47),(0xe880e0fd63e0e5bd656a,29,44),(0x86bc8950a213dbb463de,29,47),(0x1070ba26c788178f2bba8,31,35),(0xafcfbc607c75e9e95566,31,47),(0xcbd568d9ee1afcb637a,31,50),(0x8b42c860561182cd1d8e,31,55),(0x124ef38f998b42d2698ac,31,57),(0x3bad3beed2456fd293a4,32,34),(0x53397247630fe3b4ebe8c,32,36),(0x130ad20b673b79f9b00b6,32,55),(0x106f076f27211d51a9b58,32,57),(0x12355df533889e636fbe6,32,60),(0xc78c6c2daeb5789294b8,33,35),(0x48290a9270623df3a462,33,47),(0x7f9c0a4cb21ab23c040,33,55),(0xe38cc5dfa3b84844c23e,33,58),(0x12dab0789856a632beda6,33,60),(0x72bbaaa9d811ccf33d9a0,34,45),(0x6f8778f9547ed537a2,36,41),(0xe2865fc2f53f9717086,38,46),(0x2b521a669bf8e45cd15,38,54),(0x110fb88e98f40574ac5d,39,55),(0xd323a9e38dd677134f6,39,57),(0x3693ed2ff9f0226d936e,40,47),(0xd133850cb136d472f2b,40,51),(0x6e73d479017e1940d9f,41,47),(0x8677ce8476e07f0ec13,42,57),(0x3179c53c176ddb8a1fb8e,43,43),(0x77b4cb4477232e7515fc,43,54),(0x179c0c0fba5e76157322b,44,49),(0x160931f0bb60ca006757,44,57),(0xafacbeb185fb7d80a8e2,45,60),(0x205e7ccaf10a38b2df37,47,60),(0xecdca06227568d572673,49,50),(0xdb935a32677f7f80e3d4,49,53),(0x6e3240e9e9ec483c886,49,56),(0x14b3092b720e7c066e290,55,55),(0x3006c819d6b086a8a192c,57,59),(0x2ba8ec63213d264a34263,59,61)]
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
theorem conclusion : AffineWireTree.Solves t16686 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16686

namespace W113Vega13.C00.N16687
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16687
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16687.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x32d681aeefe585d4f501bb2,0x110102000110,[.raw 2 0x35dffd7 10 0x13802013c0207020306]⟩,⟨2,0x291145644f50e6bc74729ac,0x110102001110,[.raw 2 0x35dff57 10 0x138020304013c020704]⟩,⟨2,0x155b2be987e6445f0717c66,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0x3802be28f7b871d6553da76,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,0x27f7c9eb30f15f604b05788,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,0xd5fb51e2cde73a0aa30e08,0x1021011010011,[.raw 2 0x1f75df5 19 0x5320a2b022102190218020f020d0f0f013402]⟩,⟨2,0x3fb5eff57df5292ec1db22e,0x110201001011,[.raw 2 0x35fdf75 25 0x137022404053a0a3905383730052f322c0229041932187813]⟩,⟨2,0x1197da06a3839618a15cb10,0x20110101100,[.raw 2 0x3fd775f 17 0x13b02013a013901370132040c0204020d]⟩,⟨2,0x10d6b4a333b282c9f41afe8,0x120101010001,[.raw 2 0x37dddfd 23 0x12f020538053705320530052b1423061804100a030f13]⟩,⟨2,0x17b003af3f0b4c7738b661e,0x110201010001,[.raw 2 0x35fddfd 27 0x12f0205380f37053605350a2e052b142404190a1806100a031917]⟩,⟨2,0x1d3af0d4a762ca5957f7bf0,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0xbcef2e548d1f928fd54be,0x1001012111001,[.raw 2 0x1f7757d 10 0x13c0207020306013802]⟩,⟨2,0x219f41584080794464dbb7c,0x21011010011,[.raw 2 0x3f75df5 10 0x1320207040134020c04]⟩,⟨2,0x4c15e0db019a7443471abe,0x10110201100,[.raw 2 0x3dd7f5f 17 0x13b02013c013a0136012f02230401020d]⟩,⟨2,0x33fec2655ac8b0e6d8d3f3e,0x1002110110100,[.raw 2 0x1fd75df 23 0x53a0a3905383730052f322c0229041932187813013702]⟩,⟨2,0x1a83314237912852ce1a68,0x110100200100,[.raw 2 0x35dffdf 17 0x13902012801270a210a1a181946033c0d]⟩,⟨2,0x606ebb5c421d4d914a6bde,0x12100101100,[.raw 2 0x3ddf75f 10 0x13b0136013206013a02]⟩,⟨2,0x19d52d9125bdc33abdc5d4,0x10110201110,[.raw 2 0x3dd7f57 17 0x13b020104013c013a0136012f0223020b]⟩,⟨2,0xe43be779ad8a34b6739a20,0x110110200110,[.raw 2 0x35d7fd7 12 0x1380222020706013c020304]⟩,⟨2,0x19842317b51375e85f5deea,0x110110001112,[.raw 2 0x35d7f57 12 0x1330224020b020308013c02]⟩,⟨2,0x38dec49ecfb316d18aa710,0x110112001110,[.raw 2 0x35d7f57 10 0x1380207020306013c02]⟩,⟨2,0x1475f0ac579a4acae74121a,0x102101110000,[.raw 2 0x37dd5ff 8 0x131020130020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16687.length) := [(0x53d6daa009b4b2cf1b09668,12,16),(0x4623900fcfcdeba3764f9dc,13,54),(0x7bb0e72628356fbd49ed1f8,13,55),(0x6cd0ce2fbfe439c3873b98e,13,58),(0x8a7b83624a22b007af8446c,14,36),(0x539c73982152752f935a1de,14,48),(0x120805856ae1273f15f6362,14,51),(0x520855277c8ab86effdc500,14,56),(0xd1bf3242ac8887996f8f7c,14,58),(0x85e269465e87b946d184c90,15,36),(0xac9cd08116dc2d602ce76c4,15,54),(0x4ee294eea2fdd36a2d3f348,15,57),(0x4e2d92c11b55faf74e82768,16,35),(0xbfde66a1305a659b7b27990,16,45),(0x61683d1c76dd1d861e599dc,19,45),(0x21502f63179badec0d8ee96,21,56),(0xea9a0550afbeaff1dae16a,24,38),(0x1cf617e194f7b6c8b3b626,24,39),(0x22a8ae475718a22755c45e,24,40),(0x3a93bc26c821e50bbc52556,24,49),(0x98cdc8e74a3d322a593bc64,24,57),(0x247e96ee70785102adba9c,24,60),(0x1ca9486aec2288869925c1c,25,45),(0xd196956ca7d5be52165a46,25,46),(0x81c738a4a9f211f3e7b487a,25,60),(0x6c7865c97f506a047aa25fe,26,45),(0x2a3fcf0843806c7b33400b8,26,55),(0x6295eeaa4ad5a04ca347314,29,44),(0x251054f417780a23fb96b90,29,47),(0xa8433a37e739cc3098444c6,29,60),(0xa25ccd32a4057716d958cd6,30,55),(0x6d337a6b7cf540bdf9eebce,30,57),(0x9dc441f8ce9ceee369c3d4,30,60),(0x419e22babfcb4df6898413c,31,50),(0x64afe524f1efbfcfe1f2a46,31,51),(0x8dc5ec21a57938007b78364,31,57),(0x51af8d75929263b40acb8e,31,60),(0x4e9fa39b06cc3af32d30358,32,36),(0xf9f1ba59401e791df0822e,32,46),(0x2b7e5f2c1b23ed614cb8a60,32,57),(0x19642a68f6910dc67da4abc,33,33),(0x50e3357ab42b7c4feb2fe6,33,44),(0x8c635caef0508c84684682e,33,47),(0x53938030770c2c0e627f6fe,33,54),(0x661bcc6d261fd86f012860,33,58),(0x3576cad4380757e00759186,36,38),(0xa571cb6d6b9744bbe1138f,38,51),(0x1a7b17bf7d83517ae6c7ebe,38,55),(0x2af1eae7a8dc12c501f805,38,57),(0x2b0d206c66e3f607d0c1ab,39,43),(0x771716c8996f8a5d05b16d,39,51),(0x297ee9b5fe93896a461ea,39,55),(0x9785bb9891a6566a9818bc,40,47),(0x47df90939e98d5d09c3a,40,55),(0x10750022a41633703fc7228,41,60),(0x370f0d96c39a0a9a7841a4,42,56),(0x3900f35ac236ae95168b12f,43,43),(0x98cdbff0244e0d34b14bc2c,43,51),(0x85b217bac0c2972f03d8eee,44,44),(0xb93a0b4ce8593c95921cc04,44,53),(0xa089f18a46cc78292f57af,45,46),(0x4f2b84439f9ff2c089f3c46,46,56),(0x2f6d8b635eddfc49f3c2612,46,60),(0x69cfceea6793b2379926928,47,47),(0x43379b09322523e374f2174,49,49),(0x6f09ea3ad835edca5657417,53,54),(0xb0ab6cc51e3e619c15341ef,53,56),(0x50e780e5f1d540d81016a64,55,55),(0xcb6fbe76be14261e9f7827c,55,58),(0x925179f65a4a0a871b82514,57,59)]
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
theorem conclusion : AffineWireTree.Solves t16687 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16687

namespace W113Vega13.C00.N16689
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16689
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16689.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x68cd2ce,0x1012011000011,[.raw 2 0x1df5ff5 10 0x12b02013b0136013206]⟩,⟨2,0x77b404a,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,0x99c83a8,0x1002110110100,[.raw 2 0x1fd75df 33 0x4b39193501fa30192f192e01fa2c012a092932241419028e181e0d058a19013702]⟩,⟨2,0x5edc9,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,0xa57ae2e,0x20110101100,[.raw 2 0x3fd775f 12 0x13a0207040132020c020b06]⟩,⟨2,0x10e2f071,0x110201001011,[.raw 2 0x35fdf75 35 0x1370224044b39193501fa30192f192e01fa2c012a092932241419028e181e0d058a19]⟩,⟨2,0x38ca89b,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x3516b72,0x10210001111,[.raw 2 0x3df7f55 12 0x13302240203060131020c04]⟩,⟨2,0x1d792cb,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16689.length) := [(0x4a95a,0,0),(0x94da6,0,1),(0x94da3,0,2),(0x94a53,0,3),(0x953e6,0,4),(0x9537a,0,5),(0x95178,0,6),(0x94e6f,0,7),(0x952fa,0,8),(0x95381,0,9),(0x95044,0,10),(0x94cd2,0,11),(0x94e49,0,12),(0x4a5dd,1,1),(0x954e7,1,2),(0x94abb,1,3),(0x950a8,1,4),(0x95070,1,5),(0x95006,1,6),(0x9510d,1,7),(0x95750,1,8),(0x9561b,1,9),(0x94c96,1,10),(0x94fe2,1,11),(0x95673,1,12),(0x4a6fe,2,2),(0x95d16,2,3),(0x956cf,2,4),(0x95271,2,5),(0x9555b,2,6),(0x94d26,2,7),(0x94e6f,2,8),(0x94e92,2,9),(0x950ef,2,10),(0x9569f,2,11),(0x94ff8,2,12),(0x4aca8,3,3),(0x94e0f,3,4),(0x947c2,3,5),(0x94865,3,6),(0x95afc,3,7),(0x95820,3,8),(0x95828,3,9),(0x94cc7,3,10),(0x95f57,3,11),(0x959c6,3,12),(0x1f034dc7,3,35),(0x17d81e287,3,57),(0x56f6f436,3,59),(0x4a519,4,4),(0x94b98,4,5),(0x94caa,4,6),(0x95835,4,7),(0x951f2,4,8),(0x9525d,4,9),(0x9543c,4,10),(0x95230,4,11),(0x953b5,4,12),(0x4a742,5,5),(0x950b4,5,6),(0x9510f,5,7),(0x95324,5,8),(0x953e3,5,9),(0x953cc,5,10),(0x94c4e,5,11),(0x95213,5,12),(0x4a7a5,6,6),(0x9538b,6,7),(0x9540d,6,8),(0x9530a,6,9),(0x94fe4,6,10),(0x94cf0,6,11),(0x954b9,6,12),(0x4a5c9,7,7),(0x95207,7,8),(0x94f16,7,9),(0x950bf,7,10),(0x95913,7,11),(0x950c2,7,12),(0x78c6f8f4,7,58),(0x4a527,8,8),(0x94d08,8,9),(0x954bd,8,10),(0x9509b,8,11),(0x94c05,8,12),(0x4a5d5,9,9),(0x9529a,9,10),(0x952ce,9,11),(0x9510a,9,12),(0x4a6b6,10,10),(0x9505c,10,11),(0x951bb,10,12),(0x4ae71,11,11),(0x951af,11,12),(0x4a643,12,12),(0x1c05a6f5,12,59),(0x416e07c,14,58),(0xfd7312,16,44),(0x98955ea,16,58),(0x2206dcb,20,44),(0x56a6e3,21,58),(0xcb78856,23,58),(0x388166bb,24,44),(0x25ef0920,24,58),(0x16c81fa9,25,44),(0x39ae6918,25,45),(0x6097508,25,47),(0x186cd09,25,56),(0x21097c71,25,58),(0xaa2293af,26,36),(0x5571f5,26,39),(0x82775,26,40),(0xf30b54,26,49),(0x22c0b276,26,55),(0x1560e2,26,57),(0x156799de,29,44),(0x596f163,30,58),(0x1a349a0,31,58),(0x4a8f912b,35,46),(0x6749ef45,35,47),(0x1ce5bd0,35,51),(0x6078f178,35,53),(0x37d17dfd,35,58),(0xb79a03df,35,59),(0x6be9d3cd,36,44),(0xea604a16,36,47),(0x23f08811,36,50),(0x4161ef02,36,51),(0x5df21638,36,55),(0x1102c1518,36,56),(0x48946d35,36,57),(0x3ceb7a,38,59),(0x19ae7e,39,46),(0x220fc2,40,51),(0x10f2a4,40,59),(0x21b695,41,44),(0xcad235,42,58),(0x1e13368,43,44),(0xc92beec,44,49),(0x17a52a8f,44,53),(0x2ecc43ed,44,54),(0x10cb8e14,44,57),(0x2b32d78b,44,58),(0x4758b2f5,45,45),(0x6939ffa,45,46),(0x4419ede,45,47),(0x3f69e43e,45,54),(0xd161eea,45,55),(0x1001cd52,45,56),(0x62449098,45,57),(0x36d97c4,46,56),(0xef9fb92,47,47),(0x24d86bb6,47,55),(0x3092c8af,47,56),(0x13818677,47,57),(0x48250d7,47,59),(0x4be8488a,50,55),(0x22672027,53,57),(0x3c644b9b,55,56),(0xf763cfb,55,59),(0x5f664bfa,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x53f90,![26,40,-26,1,-17,36,5,-31,-2,-25,-17,-5,-1]),(60739,![8,-16,-14,-40,14,-2,12,-8,9,-9,14,-21,-12]),(44601,![6,39,-40,31,21,29,14,-22,-24,-24,2,-2,-35]),(0x5590c,![14,-29,-3,34,18,-2,-27,25,-1,-2,-3,40,-13]),(0x785e7,![18,-3,-40,20,40,2,3,1,-1,-39,20,-2,-16]),(0x3792a,![11,-4,22,32,-1,20,-24,40,-14,-19,-20,18,18]),(0xb22db,![39,11,-40,29,10,25,14,-30,-16,-24,3,9,-29]),(0x90d4f,![15,-3,-4,-40,-12,11,9,-17,-5,6,3,-33,0]),(90149,![15,11,-4,-8,-14,-4,0,-32,17,-28,7,16,40]),(0x4fed5,![24,7,-36,-40,1,18,2,-19,1,-5,8,-33,-27]),(0x39b82,![3,-9,19,-40,-28,-11,-28,23,23,18,-8,-6,10]),(0xf71d4,![19,36,11,11,-40,-17,2,22,-32,-12,35,-11,-9])]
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
theorem conclusion : AffineWireTree.Solves t16689 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16689

namespace W113Vega13.C00.N16690
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16690
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16690.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3ed663c,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,0xa34f2ae,0x20110101100,[.raw 2 0x3fd775f 12 0x13a0207040132020c020b06]⟩,⟨2,0x49b3fc,0x1020110110100,[.raw 2 0x1fd75df 19 0x53a05380530052f04190218040f0a0f013702]⟩,⟨2,0x11d93f2f,0x110201001011,[.raw 2 0x35fdf75 35 0x1370224044b39193501fa30192f192e01fa2c012a092932241419028e181e0d058a19]⟩,⟨2,0x8f3daec,0x1002110110100,[.raw 2 0x1fd75df 33 0x4b39193501fa30192f192e01fa2c012a092932241419028e181e0d058a19013702]⟩,⟨2,0x7777e73,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0x3bc2815,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,0x169d227,0x1121011010011,[.raw 2 0x1775df5 22 0x12a01290128012701261421141a460d01af11013a02]⟩,⟨2,0x31a5d92,0x1010210001111,[.raw 2 0x1df7f55 10 0x1300224020306013102]⟩,⟨2,0x132352e,0x10210001111,[.raw 2 0x3df7f55 12 0x13302240203060131020c04]⟩,⟨2,0x1779790,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16690.length) := [(2865,0,0),(6164,0,1),(7538,0,2),(6300,0,3),(6033,0,4),(6262,0,5),(6303,0,6),(6811,0,7),(6120,0,8),(6972,0,9),(6204,0,10),(6332,0,11),(7225,0,12),(3192,1,1),(6834,1,2),(6282,1,3),(6425,1,4),(6152,1,5),(6673,1,6),(6437,1,7),(6220,1,8),(6768,1,9),(6174,1,10),(6378,1,11),(7153,1,12),(0x399e5835,1,44),(0x1055c6b2,1,45),(0xb0dbf56,1,59),(2415,2,2),(6225,2,3),(6757,2,4),(6632,2,5),(6297,2,6),(5921,2,7),(6880,2,8),(5466,2,9),(6718,2,10),(6062,2,11),(5239,2,12),(3595,3,3),(7283,3,4),(5760,3,5),(6981,3,6),(6245,3,7),(6083,3,8),(6108,3,9),(6761,3,10),(7089,3,11),(6889,3,12),(0x65449cf,3,25),(0xf9542d4e,3,35),(0x33287c7d,3,56),(0x13f34e535,3,57),(3436,4,4),(5909,4,5),(6716,4,6),(6460,4,7),(5919,4,8),(6465,4,9),(6541,4,10),(7305,4,11),(6748,4,12),(3288,5,5),(5989,5,6),(6503,5,7),(6706,5,8),(6314,5,9),(6570,5,10),(5580,5,11),(6323,5,12),(3495,6,6),(6058,6,7),(6289,6,8),(6407,6,9),(6301,6,10),(7201,6,11),(6882,6,12),(3169,7,7),(6741,7,8),(5825,7,9),(6785,7,10),(5907,7,11),(5862,7,12),(0xa53a65d1,7,58),(3066,8,8),(7148,8,9),(5908,8,10),(6320,8,11),(6475,8,12),(2748,9,9),(6814,9,10),(5988,9,11),(6011,9,12),(3120,10,10),(6778,10,11),(6237,10,12),(3560,11,11),(7197,11,12),(0xa96b61b6,11,45),(2944,12,12),(0xec77a38,13,59),(0x3514f92e,24,44),(0x11d54b75,24,57),(0xa6e72dd,24,58),(0x17002bf5,25,44),(0x1ee4b6f1,25,45),(0x920a97,25,46),(0x11c83964,25,54),(0x5b73347,25,55),(0x15fbf338,25,58),(0x8ad3b24,25,59),(0x950f1aa0,26,36),(0x5bab73,26,40),(0x158938f6,26,45),(0x41911a,26,49),(0x130b4e29,26,55),(0x5337e77,26,59),(0x10104ff,29,59),(0x14b030b,30,44),(0x34b9c58c,35,45),(0x301c8903,35,46),(0x5a05e32d,35,47),(0x2e53fe84,35,51),(0xd512392,35,53),(0x7c5dba72,36,44),(0x91232823,36,45),(0xb155a6d0,36,47),(0xd00b75d,36,51),(0x6f6f45e9,36,56),(0x9891e90f,36,57),(0x7e50fd1,36,58),(0xdd65976d,36,59),(0x15980e6,39,46),(0x17ac8a,39,51),(0x11b3cb,40,46),(0xd07a73,40,51),(0x3c6728d,44,44),(0x7ba4a44,44,46),(0x2fcee4bb,44,49),(0x36993f0b,44,50),(0x205e3a5,44,53),(0x81a796d,44,56),(0x54530f05,44,57),(0x196a5ac3,44,58),(0x3ca855c0,45,46),(0x96bae9b,45,47),(0x3c976a40,45,56),(0x2bb270db,45,57),(0x4b2de8af,46,59),(0x10cea130,47,47),(0x50029fd8,47,55),(0x4942411c,47,56),(0x292f8106,49,58),(0x1965925e,50,55),(0x14128425,51,59),(0x162003c2,53,59),(0x2164c45a,54,56),(0xeec9d,54,57),(0x27987790,55,56),(0x17fbd00,56,58),(0x3b5c0dde,56,59),(0x220ef0d0,57,58),(0x21c1337e,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xdb6a7,![4,40,-27,32,9,16,0,-15,1,-25,-4,0,-33]),(26335,![15,12,-6,-36,-40,24,-10,-5,20,6,-20,-27,-11]),(8590,![1,-10,-12,-12,10,-18,-3,-14,29,-40,36,-32,13]),(0x1ccf98,![27,-6,-40,-24,33,-7,30,-12,-12,20,-13,-7,4]),(0x2eee097,![4,1,-3,1,1,1,-1,-2,0,-4,1,2,0]),(0x2df23,![9,24,-26,-20,12,-16,40,-21,-4,30,-28,16,20]),(0xaaa58,![29,19,-40,1,2,9,-1,-15,14,-23,3,1,-32]),(0x3716c,![6,13,-8,28,17,-19,31,-15,-10,-1,-8,40,24])]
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
theorem conclusion : AffineWireTree.Solves t16690 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16690

namespace W113Vega13.C00.N16691
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16691
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16691.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3275a,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,0x2198a,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,61544,0x110201001011,[.raw 2 0x35fdf75 21 0x13702240405310a30052f052c0219061802100f0f]⟩,⟨2,87599,0x1001010111002,[.raw 2 0x1f7757f 25 0x1380202370136023501340130022f012e022d062402230415]⟩,⟨2,89372,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0x21c13,0x110101000112,[.raw 2 0x35ddfd7 25 0x2370136023501340130022f012e022d062402230415013802]⟩,⟨2,78520,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,64389,0x1021011010011,[.raw 2 0x1f75df5 19 0x5320a2b022102190218020f020d0f0f013402]⟩,⟨2,8942,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1380135013406012d02]⟩,⟨2,5007,0x1002110110100,[.raw 2 0x1fd75df 19 0x5310a30052f052c0219061802100f0f013702]⟩,⟨2,38743,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201380135013406]⟩,⟨2,28838,0x110100201110,[.raw 2 0x35dff57 12 0x1340201040138012c012b06]⟩,⟨2,13722,0x1102110101100,[.raw 2 0x17d775f 8 0x136020704013202]⟩,⟨2,40773,0x1120110101100,[.raw 2 0x17d775f 10 0x134020c020706013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16691.length) := [(6291,0,0),(12977,0,1),(12101,0,2),(12131,0,3),(11584,0,4),(13269,0,5),(13988,0,6),(13797,0,7),(12475,0,8),(12915,0,9),(13055,0,10),(12196,0,11),(12455,0,12),(6408,1,1),(12360,1,2),(11734,1,3),(11809,1,4),(12674,1,5),(13675,1,6),(13844,1,7),(12450,1,8),(13188,1,9),(13054,1,10),(12625,1,11),(13000,1,12),(0x24b340,1,44),(6434,2,2),(13300,2,3),(12103,2,4),(13116,2,5),(12453,2,6),(12862,2,7),(13276,2,8),(13212,2,9),(13246,2,10),(12387,2,11),(12518,2,12),(6010,3,3),(12357,3,4),(12446,3,5),(12777,3,6),(12984,3,7),(13283,3,8),(13855,3,9),(13090,3,10),(13253,3,11),(12594,3,12),(0x4a4a20,3,34),(0x11eaad,3,36),(0x391e8a,3,49),(0x211870,3,55),(5691,4,4),(12885,4,5),(13818,4,6),(13157,4,7),(14152,4,8),(13382,4,9),(13401,4,10),(12146,4,11),(12187,4,12),(5597,5,5),(12489,5,6),(13066,5,7),(13610,5,8),(13220,5,9),(13128,5,10),(13341,5,11),(14034,5,12),(6604,6,6),(12671,6,7),(12581,6,8),(12169,6,9),(12307,6,10),(12948,6,11),(13655,6,12),(6607,7,7),(11595,7,8),(12311,7,9),(12616,7,10),(12829,7,11),(13270,7,12),(0x76be4,7,47),(0x28608,7,54),(6500,8,8),(12738,8,9),(12185,8,10),(13154,8,11),(12064,8,12),(6014,9,9),(12827,9,10),(13156,9,11),(12636,9,12),(6307,10,10),(13045,10,11),(12720,10,12),(5981,11,11),(12439,11,12),(0x429e0,11,47),(0xcbb5f,11,53),(6006,12,12),(0x25448,12,24),(0x146755,12,36),(0xd4cd6,12,46),(71139,12,51),(0x1257cd,12,55),(0x18ceb,13,36),(52806,13,46),(73192,13,51),(27746,13,53),(0x66b80,13,54),(70481,13,55),(0x43e7b,14,53),(0x7df73,15,36),(0x44898,15,55),(11298,16,24),(34118,16,55),(0xb130c,24,35),(41261,24,49),(0x603a2,24,52),(0x4af02,30,54),(1395,33,55),(80208,34,44),(0x71c06,35,46),(82310,36,38),(0x45e2a4,36,45),(0x1a9dcf,36,47),(0x3528c,36,48),(0x19effe,36,50),(0x220bc8,36,52),(0x1d81e7,36,53),(47121,39,51),(6503,39,54),(65294,43,45),(0xca4ce,43,55),(0x2051a,44,44),(0x5200e,44,46),(0x33b0b,44,49),(0xe743d,44,50),(0x11f303,44,52),(0x3a089,45,47),(0x106bc6,45,51),(0xc9391,45,54),(0x1b977f,45,55),(0x3d1a4,46,47),(0x428e6,46,50),(0x15a819,47,49),(0x4087e,47,51),(0x2453c,47,53),(0x4f84c,47,55),(0x2340d,48,55),(0x817ea,49,53),(42862,49,54),(0x3f0f8,49,56),(0xe8716,50,55),(0x1c3cc,51,53),(0x68193,52,52),(0x220ac,53,53),(0x4f3d9,53,54),(0x647af,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(243,![28,25,13,22,40,4,-23,-17,-22,-22,-14,13,11]),(1178,![19,-11,6,-16,2,-40,-15,4,14,14,7,14,33]),(612,![21,20,-29,-21,10,-4,40,7,-5,-5,-17,-16,15]),(7615,![1,-3,0,-4,4,0,0,-1,0,0,0,1,-4]),(0x24029,![1,0,-1,4,4,1,0,-1,-2,-2,-1,2,1]),(168,![7,7,13,-9,15,-40,0,4,13,0,0,23,21]),(558,![15,11,-29,-21,25,-7,27,-5,-6,33,-29,-40,19]),(492,![3,19,-25,40,-18,-15,-6,1,32,-18,17,-31,23]),(1378,![24,27,1,-5,-19,1,-5,31,-40,-8,7,0,14])]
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
theorem conclusion : AffineWireTree.Solves t16691 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16691

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve16691 : AffineWireTree.Solves t16691 goal := N16691.conclusion
theorem solve16690 : AffineWireTree.Solves t16690 goal := N16690.conclusion
theorem solve16689 : AffineWireTree.Solves t16689 goal := N16689.conclusion
theorem solve16688 : AffineWireTree.Solves t16688 goal := AffineWireTree.combine t16688 l16688 goal solve16689 solve16690
theorem solve16687 : AffineWireTree.Solves t16687 goal := N16687.conclusion
theorem solve16686 : AffineWireTree.Solves t16686 goal := N16686.conclusion
theorem solve16685 : AffineWireTree.Solves t16685 goal := N16685.conclusion
theorem solve16684 : AffineWireTree.Solves t16684 goal := AffineWireTree.combine t16684 l16684 goal solve16685 solve16686
theorem solve16683 : AffineWireTree.Solves t16683 goal := AffineWireTree.combine t16683 l16683 goal solve16684 solve16687
theorem solve16682 : AffineWireTree.Solves t16682 goal := N16682.conclusion
theorem solve16681 : AffineWireTree.Solves t16681 goal := AffineWireTree.combine t16681 l16681 goal solve16682 solve16683
theorem solve16680 : AffineWireTree.Solves t16680 goal := AffineWireTree.combine t16680 l16680 goal solve16681 solve16688
theorem solve16679 : AffineWireTree.Solves t16679 goal := N16679.conclusion
theorem solve16678 : AffineWireTree.Solves t16678 goal := AffineWireTree.combine t16678 l16678 goal solve16679 solve16680
theorem solve16677 : AffineWireTree.Solves t16677 goal := AffineWireTree.combine t16677 l16677 goal solve16678 solve16691
theorem solve16676 : AffineWireTree.Solves t16676 goal := N16676.conclusion
theorem solve16675 : AffineWireTree.Solves t16675 goal := N16675.conclusion
theorem solve16674 : AffineWireTree.Solves t16674 goal := AffineWireTree.combine t16674 l16674 goal solve16675 solve16676
theorem solve16673 : AffineWireTree.Solves t16673 goal := N16673.conclusion
theorem solve16672 : AffineWireTree.Solves t16672 goal := N16672.conclusion
theorem solve16671 : AffineWireTree.Solves t16671 goal := AffineWireTree.combine t16671 l16671 goal solve16672 solve16673
theorem solve16670 : AffineWireTree.Solves t16670 goal := AffineWireTree.combine t16670 l16670 goal solve16671 solve16674
theorem solve16669 : AffineWireTree.Solves t16669 goal := N16669.conclusion
theorem solve16668 : AffineWireTree.Solves t16668 goal := N16668.conclusion
theorem solve16667 : AffineWireTree.Solves t16667 goal := N16667.conclusion
theorem solve16666 : AffineWireTree.Solves t16666 goal := AffineWireTree.combine t16666 l16666 goal solve16667 solve16668
theorem solve16665 : AffineWireTree.Solves t16665 goal := AffineWireTree.combine t16665 l16665 goal solve16666 solve16669
theorem solve16664 : AffineWireTree.Solves t16664 goal := N16664.conclusion
theorem solve16663 : AffineWireTree.Solves t16663 goal := N16663.conclusion
theorem solve16662 : AffineWireTree.Solves t16662 goal := AffineWireTree.combine t16662 l16662 goal solve16663 solve16664
theorem solve16661 : AffineWireTree.Solves t16661 goal := AffineWireTree.combine t16661 l16661 goal solve16662 solve16665
theorem solve16660 : AffineWireTree.Solves t16660 goal := N16660.conclusion
theorem solve16659 : AffineWireTree.Solves t16659 goal := N16659.conclusion
theorem solve16658 : AffineWireTree.Solves t16658 goal := AffineWireTree.combine t16658 l16658 goal solve16659 solve16660
theorem solve16657 : AffineWireTree.Solves t16657 goal := AffineWireTree.combine t16657 l16657 goal solve16658 solve16661
theorem solve16656 : AffineWireTree.Solves t16656 goal := N16656.conclusion
theorem solve16655 : AffineWireTree.Solves t16655 goal := AffineWireTree.combine t16655 l16655 goal solve16656 solve16657
theorem solve16654 : AffineWireTree.Solves t16654 goal := AffineWireTree.combine t16654 l16654 goal solve16655 solve16670
theorem solve16653 : AffineWireTree.Solves t16653 goal := AffineWireTree.combine t16653 l16653 goal solve16654 solve16677
theorem solve16652 : AffineWireTree.Solves t16652 goal := N16652.conclusion
theorem solve16651 : AffineWireTree.Solves t16651 goal := N16651.conclusion
theorem solve16650 : AffineWireTree.Solves t16650 goal := AffineWireTree.combine t16650 l16650 goal solve16651 solve16652
theorem solve16649 : AffineWireTree.Solves t16649 goal := N16649.conclusion
theorem solve16648 : AffineWireTree.Solves t16648 goal := N16648.conclusion
theorem solve16647 : AffineWireTree.Solves t16647 goal := AffineWireTree.combine t16647 l16647 goal solve16648 solve16649
theorem solve16646 : AffineWireTree.Solves t16646 goal := N16646.conclusion
theorem solve16645 : AffineWireTree.Solves t16645 goal := N16645.conclusion
theorem solve16644 : AffineWireTree.Solves t16644 goal := AffineWireTree.combine t16644 l16644 goal solve16645 solve16646
theorem solve16643 : AffineWireTree.Solves t16643 goal := N16643.conclusion
theorem solve16642 : AffineWireTree.Solves t16642 goal := AffineWireTree.combine t16642 l16642 goal solve16643 solve16644
theorem solve16641 : AffineWireTree.Solves t16641 goal := AffineWireTree.combine t16641 l16641 goal solve16642 solve16647
theorem solve16640 : AffineWireTree.Solves t16640 goal := AffineWireTree.combine t16640 l16640 goal solve16641 solve16650
theorem solve16639 : AffineWireTree.Solves t16639 goal := N16639.conclusion
theorem solve16638 : AffineWireTree.Solves t16638 goal := AffineWireTree.combine t16638 l16638 goal solve16639 solve16640
theorem solve16637 : AffineWireTree.Solves t16637 goal := N16637.conclusion
theorem solve16636 : AffineWireTree.Solves t16636 goal := N16636.conclusion
theorem solve16635 : AffineWireTree.Solves t16635 goal := AffineWireTree.combine t16635 l16635 goal solve16636 solve16637
theorem solve16634 : AffineWireTree.Solves t16634 goal := N16634.conclusion
theorem solve16633 : AffineWireTree.Solves t16633 goal := N16633.conclusion
theorem solve16632 : AffineWireTree.Solves t16632 goal := AffineWireTree.combine t16632 l16632 goal solve16633 solve16634
theorem solve16631 : AffineWireTree.Solves t16631 goal := N16631.conclusion
theorem solve16630 : AffineWireTree.Solves t16630 goal := AffineWireTree.combine t16630 l16630 goal solve16631 solve16632
theorem solve16629 : AffineWireTree.Solves t16629 goal := N16629.conclusion
theorem solve16628 : AffineWireTree.Solves t16628 goal := N16628.conclusion
theorem solve16627 : AffineWireTree.Solves t16627 goal := AffineWireTree.combine t16627 l16627 goal solve16628 solve16629
theorem solve16626 : AffineWireTree.Solves t16626 goal := AffineWireTree.combine t16626 l16626 goal solve16627 solve16630
theorem solve16625 : AffineWireTree.Solves t16625 goal := AffineWireTree.combine t16625 l16625 goal solve16626 solve16635
theorem solve16624 : AffineWireTree.Solves t16624 goal := AffineWireTree.combine t16624 l16624 goal solve16625 solve16638
theorem solve16623 : AffineWireTree.Solves t16623 goal := N16623.conclusion
theorem solve16622 : AffineWireTree.Solves t16622 goal := N16622.conclusion
theorem solve16621 : AffineWireTree.Solves t16621 goal := AffineWireTree.combine t16621 l16621 goal solve16622 solve16623
theorem solve16620 : AffineWireTree.Solves t16620 goal := N16620.conclusion
theorem solve16619 : AffineWireTree.Solves t16619 goal := N16619.conclusion
theorem solve16618 : AffineWireTree.Solves t16618 goal := AffineWireTree.combine t16618 l16618 goal solve16619 solve16620
theorem solve16617 : AffineWireTree.Solves t16617 goal := N16617.conclusion
theorem solve16616 : AffineWireTree.Solves t16616 goal := AffineWireTree.combine t16616 l16616 goal solve16617 solve16618
theorem solve16615 : AffineWireTree.Solves t16615 goal := N16615.conclusion
theorem solve16614 : AffineWireTree.Solves t16614 goal := N16614.conclusion
theorem solve16613 : AffineWireTree.Solves t16613 goal := AffineWireTree.combine t16613 l16613 goal solve16614 solve16615
theorem solve16612 : AffineWireTree.Solves t16612 goal := N16612.conclusion
theorem solve16611 : AffineWireTree.Solves t16611 goal := N16611.conclusion
theorem solve16610 : AffineWireTree.Solves t16610 goal := AffineWireTree.combine t16610 l16610 goal solve16611 solve16612
theorem solve16609 : AffineWireTree.Solves t16609 goal := AffineWireTree.combine t16609 l16609 goal solve16610 solve16613
theorem solve16608 : AffineWireTree.Solves t16608 goal := AffineWireTree.combine t16608 l16608 goal solve16609 solve16616
theorem solve16607 : AffineWireTree.Solves t16607 goal := N16607.conclusion
theorem solve16606 : AffineWireTree.Solves t16606 goal := AffineWireTree.combine t16606 l16606 goal solve16607 solve16608
theorem solve16605 : AffineWireTree.Solves t16605 goal := AffineWireTree.combine t16605 l16605 goal solve16606 solve16621
theorem solve16604 : AffineWireTree.Solves t16604 goal := AffineWireTree.combine t16604 l16604 goal solve16605 solve16624
theorem solve16603 : AffineWireTree.Solves t16603 goal := AffineWireTree.combine t16603 l16603 goal solve16604 solve16653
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
    have v16282 : Valid t16282 x := by
      refine push_valid 38 t15750 ⟨negLinear l15750, true⟩ x v15750 ?_
      change 0 < evalLinear (negLinear l15750) x
      rw [evalLinear_neg, e15750]
      exact neg_pos.mpr (hneg 5263 (by decide))
    have e16282 : evalLinear l16282 x = signedMass w 1619 := eval_mask w 1619 l16282 (by decide +kernel)
    have v16283 : Valid t16283 x := by
      refine push_valid 38 t16282 ⟨l16282, false⟩ x v16282 ?_
      change 0 ≤ evalLinear l16282 x
      rw [e16282]
      exact hpos 1619 (by decide)
    have e16283 : evalLinear l16283 x = signedMass w 1671 := eval_mask w 1671 l16283 (by decide +kernel)
    have v16284 : Valid t16284 x := by
      refine push_valid 38 t16283 ⟨l16283, false⟩ x v16283 ?_
      change 0 ≤ evalLinear l16283 x
      rw [e16283]
      exact hpos 1671 (by decide)
    have e16284 : evalLinear l16284 x = signedMass w 4819 := eval_mask w 4819 l16284 (by decide +kernel)
    have v16602 : Valid t16602 x := by
      refine push_valid 38 t16284 ⟨negLinear l16284, true⟩ x v16284 ?_
      change 0 < evalLinear (negLinear l16284) x
      rw [evalLinear_neg, e16284]
      exact neg_pos.mpr (hneg 4819 (by decide))
    have e16602 : evalLinear l16602 x = signedMass w 4950 := eval_mask w 4950 l16602 (by decide +kernel)
    have v16603 : Valid t16603 x := by
      refine push_valid 38 t16602 ⟨l16602, false⟩ x v16602 ?_
      change 0 ≤ evalLinear l16602 x
      rw [e16602]
      exact hpos 4950 (by decide)
    exact solve16603 x (fun j => hw.nonneg _) (weights_mass w hw) v16603
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
