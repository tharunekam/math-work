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
def t16692 := AffineClosure.negative t16602 l16602
def l16692 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,-1,-1]
def t16693 := AffineClosure.positive t16692 l16692
def l16693 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t16694 := AffineClosure.positive t16693 l16693
def l16694 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t16695 := AffineClosure.positive t16694 l16694
def l16695 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t16696 := AffineClosure.positive t16695 l16695
def l16696 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t16697 := AffineClosure.positive t16696 l16696
def l16697 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t16698 := AffineClosure.positive t16697 l16697
def t16699 := AffineClosure.negative t16697 l16697
def t16700 := AffineClosure.negative t16696 l16696
def l16700 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t16701 := AffineClosure.positive t16700 l16700
def t16702 := AffineClosure.negative t16700 l16700
def t16703 := AffineClosure.negative t16695 l16695
def t16704 := AffineClosure.negative t16694 l16694
def l16704 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t16705 := AffineClosure.positive t16704 l16704
def l16705 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t16706 := AffineClosure.positive t16705 l16705
def t16707 := AffineClosure.negative t16705 l16705
def t16708 := AffineClosure.negative t16704 l16704
def l16708 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t16709 := AffineClosure.positive t16708 l16708
def t16710 := AffineClosure.negative t16708 l16708
def t16711 := AffineClosure.negative t16693 l16693
def l16711 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t16712 := AffineClosure.positive t16711 l16711
def l16712 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t16713 := AffineClosure.positive t16712 l16712
def l16713 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t16714 := AffineClosure.positive t16713 l16713
def l16714 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t16715 := AffineClosure.positive t16714 l16714
def l16715 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t16716 := AffineClosure.positive t16715 l16715
def l16716 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t16717 := AffineClosure.positive t16716 l16716
def l16717 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t16718 := AffineClosure.positive t16717 l16717
def t16719 := AffineClosure.negative t16717 l16717
def l16719 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t16720 := AffineClosure.positive t16719 l16719
def t16721 := AffineClosure.negative t16719 l16719
def t16722 := AffineClosure.negative t16716 l16716
def l16722 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t16723 := AffineClosure.positive t16722 l16722
def t16724 := AffineClosure.negative t16722 l16722
def t16725 := AffineClosure.negative t16715 l16715
def t16726 := AffineClosure.negative t16714 l16714
def l16726 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,1]
def t16727 := AffineClosure.positive t16726 l16726
def t16728 := AffineClosure.negative t16726 l16726
def l16728 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t16729 := AffineClosure.positive t16728 l16728
def l16729 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t16730 := AffineClosure.positive t16729 l16729
def t16731 := AffineClosure.negative t16729 l16729
def t16732 := AffineClosure.negative t16728 l16728
def t16733 := AffineClosure.negative t16713 l16713
def l16733 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t16734 := AffineClosure.positive t16733 l16733
def t16735 := AffineClosure.negative t16733 l16733
def l16735 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t16736 := AffineClosure.positive t16735 l16735
def l16736 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t16737 := AffineClosure.positive t16736 l16736
def t16738 := AffineClosure.negative t16736 l16736
def t16739 := AffineClosure.negative t16735 l16735
def l16739 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t16740 := AffineClosure.positive t16739 l16739
def t16741 := AffineClosure.negative t16739 l16739
def t16742 := AffineClosure.negative t16712 l16712
def l16742 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t16743 := AffineClosure.positive t16742 l16742
def l16743 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t16744 := AffineClosure.positive t16743 l16743
def l16744 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t16745 := AffineClosure.positive t16744 l16744
def t16746 := AffineClosure.negative t16744 l16744
def l16746 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t16747 := AffineClosure.positive t16746 l16746
def l16747 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,-1]
def t16748 := AffineClosure.positive t16747 l16747
def t16749 := AffineClosure.negative t16747 l16747
def t16750 := AffineClosure.negative t16746 l16746
def l16750 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,-1]
def t16751 := AffineClosure.positive t16750 l16750
def l16751 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t16752 := AffineClosure.positive t16751 l16751
def t16753 := AffineClosure.negative t16751 l16751
def t16754 := AffineClosure.negative t16750 l16750
def l16754 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t16755 := AffineClosure.positive t16754 l16754
def l16755 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t16756 := AffineClosure.positive t16755 l16755
def t16757 := AffineClosure.negative t16755 l16755
def t16758 := AffineClosure.negative t16754 l16754
def t16759 := AffineClosure.negative t16743 l16743
def t16760 := AffineClosure.negative t16742 l16742
def l16760 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t16761 := AffineClosure.positive t16760 l16760
def l16761 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t16762 := AffineClosure.positive t16761 l16761
def t16763 := AffineClosure.negative t16761 l16761
def l16763 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t16764 := AffineClosure.positive t16763 l16763
def t16765 := AffineClosure.negative t16763 l16763
def t16766 := AffineClosure.negative t16760 l16760
def t16767 := AffineClosure.negative t16711 l16711
def l16767 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t16768 := AffineClosure.positive t16767 l16767
def t16769 := AffineClosure.negative t16767 l16767
def l16769 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t16770 := AffineClosure.positive t16769 l16769
def t16771 := AffineClosure.negative t16769 l16769
def l16771 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t16772 := AffineClosure.positive t16771 l16771
def l16772 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t16773 := AffineClosure.positive t16772 l16772
def t16774 := AffineClosure.negative t16772 l16772
def t16775 := AffineClosure.negative t16771 l16771
def l16775 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t16776 := AffineClosure.positive t16775 l16775
def t16777 := AffineClosure.negative t16775 l16775
def l16777 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t16778 := AffineClosure.positive t16777 l16777
def t16779 := AffineClosure.negative t16777 l16777
def l16779 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t16780 := AffineClosure.positive t16779 l16779
def t16781 := AffineClosure.negative t16779 l16779
end W113Vega13.C00

namespace W113Vega13.C00.N16698
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16698
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16698.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x26b9a21d8909a4983d509e,0x110021000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x21bd710bc2c994063532c4,0x210010000111,[.raw 2 0x3df7fd5 10 0x138020131020c020306]⟩,⟨2,0x92756babaa8749e716a6c,0x210010001111,[.raw 2 0x3df7f55 8 0x137020131020c04]⟩,⟨2,0xb8874f3c7d9924687362,0x1110021000011,[.raw 2 0x15fdff5 27 0x13b020c0405370536053505320a31052e0221021e021d0e181915]⟩,⟨2,0x8ac95c9ec752d6ff0e6d0,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0x47872cf66c2029060a630,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xdefdfa30570fe43a34be,0x120010000111,[.raw 2 0x37f7fd5 27 0x13802053b0f340f320a310a2b0a24022002190618280c1e030f17]⟩,⟨2,0x49229939f4d30c058e9d4,0x1010010201111,[.raw 2 0x1df7f55 29 0xa3819360a350a340f3250243223081a0218101604105a0c5019013102]⟩,⟨2,0x162002c36dc1fe81ba866,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0x195f34d46580c0d88b6870,0x20110101100,[.raw 2 0x3fd775f 25 0xa3b053614340532052b0a24021908180f110132020c020b06]⟩,⟨2,0x79b6a25fb4285f90692ba,0x1020110101100,[.raw 2 0x1fd775f 25 0x23b013604340132022b042402230218060c04130132020b04]⟩,⟨2,0x29947752df84bbac718f8e,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0xb5e8e8464f0ffe9f8a5fc,0x120011001011,[.raw 2 0x37f5f75 32 0x13b020304053b05384b344b320a3123301e2c01290a2402191e1801a00c4619]⟩,⟨2,0xfca026423236ee9f2fd20,0x121001010011,[.raw 2 0x377ddf5 25 0x132020b04023b013604340132022b042402230218060c0413]⟩,⟨2,0x25aff6167ffcd5be73ab2,0x201101111000,[.raw 2 0x3f5d57f 10 0x1310203040138020c04]⟩,⟨2,0x117f4b749bd92644b7282,0x1110101011002,[.raw 2 0x15ddd7f 10 0x12f020c020306012e02]⟩,⟨2,0x26d9f98955c2ec0c93aa0,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x7d599951ababa90d1516,0x21101110000,[.raw 2 0x3f5d5ff 27 0x53b0f340f320a310a2b0a240220021906180a0c0f150137020c04]⟩,⟨2,0x709c3e2a8d338c9386074,0x1021101110000,[.raw 2 0x1f5d5ff 25 0x53b0f340f320a310a2b0a24022002190618280c0f15013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16698.length) := [(0xe09fa2950ec11d451733c,1,17),(0x51d9bcaaf00e09cba391a,1,42),(0x534efc134108d1215614c,12,14),(0x1ff4002481c0d3a8bdc5c2,12,39),(0x180f89861675fe2506fdb0,12,40),(0x980fef39c12eb3f3c024c,12,42),(0x622183adb2834017ed04c,13,18),(0x2a59aef0b507bba28d1dee,13,55),(0xd24a0e40ec9ebabba3030,13,56),(0x5ae6c9c3d968ead035fb34,13,58),(0x10a4ef8df0d33e453917a8,14,56),(0x36fd8174ff6a70dbe34b7c,15,36),(0x33488ea8538173b2e5b89a,15,46),(0x13e8db3b8a25eb443d41c,16,17),(0x516dad2e415e1ee2325cc,16,18),(0xc507dcf2b1be8aae3854,16,26),(0xd39ce12c37dba6d80ae40,16,33),(0xe00a929db4cd969f07e8a,16,46),(0x44e2a209be67dc8bd98526,16,48),(0x40ae7987b63569f40e4d24,16,54),(0x18c9c6a34d15aa3898e07c,17,19),(0x84cfc846f69b2c81f2164,17,29),(0x2a54ad397e5c5b308338a,17,39),(0x15ce345e9964254a16a14,18,29),(0x2217f1576349e55bcbcc92,18,50),(0x7be80bf6630f2ef69454a,18,59),(0x8d4a7fd32ac361e2475e4,19,19),(0x8ef06f46db9597ff1a04c,19,29),(0xaa6a21fd0f8acedec0db4,20,24),(0x284ff53b1341bdbf8948b8,20,36),(0x29cc0141047bbdf0c16f36,20,46),(0x188d3f7a7a99893183cef2,21,58),(0x678569cd74f6383ca59a4,22,25),(0x57164907a85c89ab2fd9e,22,53),(0x1a5f89de37593338cada9a,22,58),(0x410fcfebdf3c2d2fd6f18,22,59),(0x48083363b976e276f4924e,23,50),(0x46ce67c9bf81402c428d78,23,52),(0x4e2ab3a95d273a05b101c,24,24),(0x6abe615cc457d409dc41b0,24,36),(0x39927e0ddb06c1ed4e960,24,48),(0x29a94ec7a8bc3ba8253708,24,51),(0x1ba16de2f89580281e0476,24,54),(0x5ab18bff747da2b1c10308,25,46),(0x1a2e4b64076f89a4809ade,25,54),(0x5895934052275e037fd08,26,26),(0xa5f95cd0b5382f0f725dbe,27,50),(0xe2309eb090a6eb1e1e430,27,56),(0x135958c7a7cd142d63a54,29,29),(0xc4971cfa0faff5f389db6,30,46),(0x2fef8116b2eeebae44e68c,30,52),(0x2dc2a451b274f027bfc2b2,31,52),(0x5dd9ef41c78b263c7835ac,31,59),(0xc71b44a6d5897c982fbac,33,33),(0x320a8cd3ad52406e0aace4,33,44),(0xa35c4f8640acee124bf52,36,40),(0x146abe93d37df9c41b110a,36,41),(0x84294afae9e8b17989bf7,38,46),(0x1a484282c9414d58a5b46,38,58),(0x39035ee93f20c736a3c00,39,44),(0xae8eb76562ff9ef349477,39,50),(0xcee2b6027603cab0e493c,39,52),(0x27f84eb162ea2eab272bc,39,54),(0x46cf90d363c56bd781bb4,39,56),(0x3251a91edfcf01befb84b,40,50),(0x8831821bd8d7b41a271d4,40,52),(0x360f3953396e3800213dd,40,58),(0x407441ade2369b2b2405f,41,52),(0x16b03dd8631136f5de99f,41,56),(0x7ff4e8c9125975e3f73dc,42,59),(0x64e4fd1891ee204380bcbb,46,53),(0x141c033f663e44151d5bc6,50,57),(0x1fced7a61188c4105bac3b,53,53)]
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
theorem conclusion : AffineWireTree.Solves t16698 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16698

namespace W113Vega13.C00.N16699
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16699
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16699.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x385b4,0x112011000011,[.raw 2 0x35f5ff5 10 0x1370131012b06013b02]⟩,⟨2,97246,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0x2eaec,0x210010000111,[.raw 2 0x3df7fd5 10 0x138020131020c020306]⟩,⟨2,0x29408,0x110010000211,[.raw 2 0x35f7ff5 21 0x13802143b0a3605310a2b0a240220021906111911]⟩,⟨2,31062,0x110010000112,[.raw 2 0x35f7fd7 23 0x138020a3b053605340532052b0a240219021706121413]⟩,⟨2,0x22a8d,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,37848,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,9309,0x120110101100,[.raw 2 0x37d775f 26 0x19382d352d34192f0127121e081b1c18080f0187130132020c04]⟩,⟨2,10720,0x1120110101100,[.raw 2 0x17d775f 25 0x19352d34012732240a1808170810120f120e320c7315013202]⟩,⟨2,80835,0x210100101100,[.raw 2 0x3ddf75f 6 0x13402013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16699.length) := [(11880,0,0),(24484,0,1),(24580,0,2),(24726,0,3),(23695,0,4),(24416,0,5),(25227,0,6),(24788,0,7),(24623,0,8),(24617,0,9),(24455,0,10),(24876,0,11),(24231,0,12),(11808,1,1),(24194,1,2),(25670,1,3),(23773,1,4),(23494,1,5),(24779,1,6),(24584,1,7),(24441,1,8),(24437,1,9),(25991,1,10),(24098,1,11),(24509,1,12),(0xa4a5a,1,17),(0x3cfa5b,1,44),(0x3fb786,1,47),(0xc53a0,1,49),(0xa42b9,1,57),(0x94fa9,1,59),(12196,2,2),(25160,2,3),(24351,2,4),(24125,2,5),(23893,2,6),(24203,2,7),(24332,2,8),(24289,2,9),(25460,2,10),(23933,2,11),(24832,2,12),(12560,3,3),(25615,3,4),(25249,3,5),(22895,3,6),(23151,3,7),(23834,3,8),(23815,3,9),(24438,3,10),(23803,3,11),(24856,3,12),(0x2f6590,3,36),(0xc0092,3,44),(0x1ef56d,3,53),(0x2d0ae5,3,56),(11606,4,4),(23811,4,5),(25262,4,6),(24839,4,7),(24713,4,8),(24717,4,9),(25690,4,10),(24483,4,11),(24562,4,12),(11754,5,5),(25143,5,6),(24746,5,7),(24528,5,8),(24567,5,9),(25506,5,10),(24365,5,11),(24223,5,12),(11212,6,6),(24249,6,7),(24492,6,8),(24536,6,9),(24232,6,10),(23721,6,11),(25852,6,12),(12325,7,7),(24552,7,8),(24561,7,9),(23508,7,10),(24621,7,11),(24419,7,12),(12239,8,8),(24459,8,9),(23877,8,10),(24582,8,11),(24276,8,12),(12268,9,9),(23893,9,10),(24594,9,11),(24323,9,12),(11391,10,10),(24753,10,11),(23699,10,12),(12019,11,11),(25116,11,12),(11551,12,12),(0x2fc39b,12,36),(0x7a00f,12,39),(0x49059c,12,53),(0xecfee,13,36),(0x4bb94,13,52),(0x2eb9c,13,55),(0x72b5e,14,50),(0x8fea9,15,36),(0x1a315,15,56),(21205,15,58),(0x13c19e,16,36),(0x37544,16,43),(0x12c0a6,16,46),(0x97c8f,16,50),(0x6a444,16,55),(0x485ff,16,58),(0x71b63,18,50),(0x20ba8,18,53),(5850,19,49),(0x6bbda,19,58),(0x4aad4,20,56),(0xe2dfa,20,58),(29899,21,58),(0x33dc1,22,50),(0x6cac6,24,36),(2102,24,39),(32782,24,43),(60453,25,29),(0x5d6e8,27,50),(0xab4df,29,36),(0x2afda,29,50),(55054,29,54),(0x51651,29,58),(0x38089,31,50),(9359,36,38),(81466,36,40),(0x2da9ec,36,43),(81935,36,47),(0x7fd997,36,52),(1160,36,55),(3350,38,56),(2035,39,39),(31094,39,48),(0x1d174,39,50),(0x2485a,39,52),(6921,39,54),(0x189b0,39,55),(62667,39,59),(19584,40,50),(1378,41,58),(0x212996,43,49),(0xa3add,43,53),(0x8f5e3,43,56),(0xc5f09,44,52),(0x4137d,46,49),(0xd4cba,46,53),(0x3b2a1,47,55),(0x14e5b5,47,56),(0x1d15c,48,53),(0x15d600,48,56),(44347,48,58),(0x433517,49,52),(0x1816d6,50,53),(0x6b896,50,57),(0x16b479,52,53),(0x7a585,52,57),(0x16c5a6,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x86524,![1,0,-1,0,0,-1,1,-2,0,0,0,4,2]),(672,![12,-11,-18,-11,-3,-2,-40,2,5,5,30,-23,39]),(2638,![3,-15,-17,-40,-8,-2,10,22,12,12,-17,10,1]),(209,![8,36,11,-31,33,34,-33,-17,-7,-7,-40,-1,8])]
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
theorem conclusion : AffineWireTree.Solves t16699 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16699

namespace W113Vega13.C00.N16701
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16701
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16701.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3ed62,0x11012000011,[.raw 2 0x3d77ff5 10 0x13b02012c020c020306]⟩,⟨2,17418,0x11012001011,[.raw 2 0x3d77f75 10 0x13b020304012c020c04]⟩,⟨2,75945,0x21011000011,[.raw 2 0x3f75ff5 10 0x13b020134020c020406]⟩,⟨2,0x18eba,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0x2f1c2,0x210010000111,[.raw 2 0x3df7fd5 10 0x138020131020c020306]⟩,⟨2,0x22efa,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x1cb88,0x210010001111,[.raw 2 0x3df7f55 8 0x137020131020c04]⟩,⟨2,21375,0x120100110100,[.raw 2 0x37df5df 10 0x13a020404012b020304]⟩,⟨2,11815,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,4145,0x110100200100,[.raw 2 0x35dffdf 17 0x13a02012801270a210a1a181946033c0d]⟩,⟨2,56151,0x120110100100,[.raw 2 0x37d77df 39 0x643b02933a0293384b35642c042903280427042601c824141e0a19641803f41b0132020c020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16701.length) := [(3088,0,0),(5288,0,1),(4454,0,2),(5236,0,3),(5930,0,4),(6092,0,5),(4682,0,6),(5330,0,7),(4754,0,8),(4776,0,9),(4773,0,10),(5704,0,11),(5293,0,12),(2631,1,1),(5238,1,2),(5224,1,3),(5294,1,4),(5250,1,5),(5260,1,6),(5268,1,7),(5261,1,8),(5273,1,9),(5265,1,10),(5258,1,11),(0x1b7d4b,1,12),(0x16c740,1,17),(0xc3874,1,24),(52139,1,38),(0xe126a,1,44),(0xc6bba,1,47),(0x2571e2,1,54),(0x18383a,1,57),(3246,2,2),(5260,2,3),(4966,2,4),(4095,2,5),(5807,2,6),(5406,2,7),(5870,2,8),(5812,2,9),(4975,2,10),(5126,2,11),(4311,2,12),(2631,3,3),(5258,3,4),(5249,3,5),(5259,3,6),(5244,3,7),(5285,3,8),(5231,3,9),(5273,3,10),(5264,3,11),(5253,3,12),(0x1c43e0,3,37),(0x667f7,3,46),(0x37c66,3,49),(0x4f8a5,3,58),(2953,4,4),(5682,4,5),(4858,4,6),(5378,4,7),(4953,4,8),(4975,4,9),(4501,4,10),(5782,4,11),(4763,4,12),(3214,5,5),(4696,5,6),(5070,5,7),(4682,5,8),(4657,5,9),(5366,5,10),(5477,5,11),(5989,5,12),(2817,6,6),(5214,6,7),(5575,6,8),(5602,6,9),(5508,6,10),(5021,6,11),(5171,6,12),(2676,7,7),(5286,7,8),(5320,7,9),(5069,7,10),(5320,7,11),(4907,7,12),(2783,8,8),(5591,8,9),(5294,8,10),(5086,8,11),(4972,8,12),(2810,9,9),(5290,9,10),(5104,9,11),(4964,9,12),(3240,10,10),(4627,10,11),(6538,10,12),(2794,11,11),(4781,11,12),(0x6e421,12,12),(0x311ee,12,16),(0x398d64,12,35),(0x269bb,12,39),(0x178c00,12,49),(0x373453,12,57),(0xbfadd,13,36),(0x5838c,13,46),(0x58922,13,56),(0x11859b,16,36),(0x631b4,16,46),(0x93d91,16,55),(35032,18,25),(0x19cbe,18,50),(0x1c1f4,18,53),(47997,19,36),(0x818ad,19,50),(52465,21,36),(0xf396f,22,36),(0x9adb7,24,55),(0x9523e,24,56),(0xcbcb5,24,59),(5876,25,29),(0xbfeaf,25,34),(0x1b20f,25,46),(0x8344c,25,51),(0x4c8fc,25,52),(74843,25,55),(74672,25,58),(0xcdb98,29,36),(0x7b133,32,36),(0x13eec9,35,50),(0xd5ac3,35,52),(0x1abc3,36,41),(0x5baad,36,47),(0x284075,36,50),(0xbb889,36,53),(0x17d19d,36,56),(0xcbef2,36,58),(48067,39,46),(0x1cf40,39,50),(43634,39,52),(36868,39,55),(40228,39,56),(0x89b23,43,53),(39335,43,57),(0xed174,44,50),(0x1d8ee8,44,52),(0x112919,46,49),(0x34127,46,53),(0xd4bd4,46,57),(0x4406d,47,50),(0x8332e,50,50),(0xa8eac,50,53),(0x4f191,50,54),(0x2ad6d5,50,55),(0x1b90ed,50,57),(0x17a8b5,53,55),(0x3d4cf,53,56),(57890,53,59),(0xfcc98,55,56),(0x6a93f,56,56),(0x13f157,56,59),(0x125304,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(36066,![0,0,4,0,0,2,3,-3,-3,-3,-1,-1,0]),(0x5eb27,![0,0,1,0,1,1,-2,2,-1,-1,0,-4,-1]),(214,![28,0,-40,0,13,39,-19,-5,-20,-20,5,6,27]),(853,![19,0,4,0,27,2,-10,7,-4,-4,-40,21,-38])]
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
theorem conclusion : AffineWireTree.Solves t16701 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16701

namespace W113Vega13.C00.N16702
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16702
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16702.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x13b06adb,0x211011000011,[.raw 2 0x3d75ff5 10 0x1370131012b06013b02]⟩,⟨2,0x6b42e6b,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13b0201370131012b06]⟩,⟨2,0xd306174,0x210010000111,[.raw 2 0x3df7fd5 10 0x138020131020c020306]⟩,⟨2,0x7e35517,0x210010001111,[.raw 2 0x3df7f55 8 0x137020131020c04]⟩,⟨2,0x73f5e29,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x1f3233,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x4c3e9d3,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16702.length) := [(0x565b6,0,0),(0xacbdc,0,1),(0xacaba,0,2),(0xaccb0,0,3),(0xacf65,0,4),(0xace70,0,5),(0xace6e,0,6),(0xac903,0,7),(0xacdfa,0,8),(0xacdc7,0,9),(0xac9e3,0,10),(0xacee5,0,11),(0xacdea,0,12),(0x56651,1,1),(0xacce7,1,2),(0xacc93,1,3),(0xacc94,1,4),(0xacd43,1,5),(0xacc84,1,6),(0xacc04,1,7),(0xacc86,1,8),(0xaccaf,1,9),(0xaccf1,1,10),(0xacb55,1,11),(0xaccb5,1,12),(0xfaf83a0,1,18),(0x5208f121,1,24),(0x4c6992b4,1,25),(0x6eab1e93,1,44),(0x4ab95e59,1,47),(0x130200004,1,54),(0xeef87f03,1,57),(0x150ba9863,1,59),(0x5654c,2,2),(0xacc7f,2,3),(0xace09,2,4),(0xaceb8,2,5),(0xacd00,2,6),(0xacbcb,2,7),(0xaced0,2,8),(0xaced7,2,9),(0xaca65,2,10),(0xaca49,2,11),(0xacd1c,2,12),(0x56643,3,3),(0xaccc8,3,4),(0xacc78,3,5),(0xacc79,3,6),(0xacc5d,3,7),(0xacc9a,3,8),(0xacc7d,3,9),(0xacc92,3,10),(0xacc8e,3,11),(0x1d570e70a,3,12),(0x121d5533,3,32),(0x567e755d,3,35),(0x42b78878,3,37),(0x108c7c0e,3,39),(0x57262a1,3,40),(0x8f4fa251,3,47),(0x49b4fa0a,3,50),(0x2ebe107e,3,58),(0x564ac,4,4),(0xac8b3,4,5),(0xacb31,4,6),(0xacfba,4,7),(0xacaaf,4,8),(0xaca58,4,9),(0xacfe2,4,10),(0xacf96,4,11),(0xaca91,4,12),(0x56439,5,5),(0xacb0a,5,6),(0xacfdd,5,7),(0xacaf4,5,8),(0xacaff,5,9),(0xad06f,5,10),(0xace7b,5,11),(0xaca46,5,12),(0x565da,6,6),(0xace95,6,7),(0xacb50,6,8),(0xacb75,6,9),(0xacded,6,10),(0xacd1d,6,11),(0xacbae,6,12),(0x5635a,7,7),(0xace29,7,8),(0xace56,7,9),(0xacaa0,7,10),(0xacce4,7,11),(0xace87,7,12),(0x56536,8,8),(0xaca6a,8,9),(0xacf51,8,10),(0xacbea,8,11),(0xacbc2,8,12),(0x5654e,9,9),(0xacf6a,9,10),(0xacbfd,9,11),(0xacbd1,9,12),(0x56415,10,10),(0xac90c,10,11),(0xace77,10,12),(0x137073ab3,10,36),(0x5660a,11,11),(0xace75,11,12),(0x5659e,12,12),(0x58dc5480,13,36),(0x227bcccd,13,43),(0x1a178381,13,46),(0x1c0f7a8f,16,36),(0x1840be41,16,55),(0x2ac4518,16,56),(0x179f410f,18,50),(0x2b21875,18,53),(0x16eecb1c,21,36),(0xa560910,24,43),(0x76bbb91,24,46),(0x2e39c05f,24,50),(0xee4b96b,24,54),(0x4217ffe8,24,56),(0x4fbb976e,25,43),(0x3fa4674,25,51),(0x537471ab,25,52),(0x29506f15,29,36),(0x45606f,29,39),(0xa8143f8,29,50),(0x1c7426,31,39),(0x2be9846,33,53),(0x99238f,36,39),(0x901e41cb,36,43),(0x237d01e,36,46),(0x221a9c57,36,48),(0x101f99df6,36,50),(0x1b77353e6,36,52),(0x370651c1,36,56),(0x78ba4190,36,58),(0xc9b9d7,39,43),(0xfa906b,39,47),(0x1794b3d,39,48),(0xd405531,39,51),(0x470c778,39,52),(0x130fe04,39,55),(0x92f2caca,43,49),(0x69911159,43,50),(0x6fd61c32,43,55),(0xce84277,43,57),(0xd77fa0a,43,59),(0x163292dc,46,49),(0x5b408a4,46,50),(0xa42e1997,49,50),(0x7d3cfb71,49,52),(0xb1814c49,50,51),(0x1a0eeb26,50,53),(0x123d635f3,50,55),(0x3d4d4aa8,50,57),(0x77c2dc17,51,53),(0x5b8f57b,53,54),(0x5040d12f,53,55),(0x53c80bf3,53,59),(0x1bec2849,55,58),(0x18b55507,56,56),(0x4bcab91e,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x168d16,![1,0,-10,0,-2,-3,17,-14,3,3,-6,40,-3]),(0x92dadd4,![2,1,-1,0,0,-1,-1,4,1,1,-3,1,-3]),(0xffd94,![19,10,-10,0,2,-11,-10,40,11,11,-29,7,-33]),(0xf25bda1,![1,0,1,0,-1,-2,-1,4,0,0,0,-2,-1]),(0x112840,![1,5,-24,0,22,23,11,5,14,14,-40,-19,15]),(58151,![28,-10,-25,0,6,-14,-2,13,-2,-2,-10,40,-2]),(0x12d3a0,![17,-15,-14,0,6,25,-17,17,-15,-15,3,-40,5]),(0x2027d1,![33,1,10,0,-31,-38,-17,40,-20,-20,30,21,-19]),(0x367e3,![6,-4,-34,0,3,-7,4,2,17,17,-12,40,-6]),(0x291eca,![21,2,-19,0,12,1,-10,40,7,7,-29,-34,6])]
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
theorem conclusion : AffineWireTree.Solves t16702 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16702

namespace W113Vega13.C00.N16703
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16703
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16703.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x384d9a9a3ad1238fec4a4,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0x57b67cca71c0ccef90684,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xdb7686b3645c3eef91fc,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩,⟨2,0xa6ffb2daee21ad139bb18,0x120100110100,[.raw 2 0x37df5df 16 0x13901380131020c02040a012b020304]⟩,⟨2,0x184ad9def66d26f6cc5d70,0x20110101100,[.raw 2 0x3fd775f 31 0x19390f380a360f350a320f2f01271424021e041910182d170132020c020b06]⟩,⟨2,0xc231939685cf7a4a0400a,0x1020110101100,[.raw 2 0x1fd775f 37 0x1a03923363235462b022601aa240e19301802171610100f160e01aa0c02891b0132020b04]⟩,⟨2,0x7ea5b4368177584fcb30e,0x121011000011,[.raw 2 0x3775ff5 14 0x1370131012b060139020c020406]⟩,⟨2,0x1be873d6c95976fde6be6,0x210010000111,[.raw 2 0x3df7fd5 10 0x138020131020c020306]⟩,⟨2,0x6c8eeb244562823581500,0x210010001111,[.raw 2 0x3df7f55 8 0x137020131020c04]⟩,⟨2,0xf8419bce35bcf7fc4b61e,0x110010000211,[.raw 2 0x35f7ff5 17 0x138020539052b02210219021804110a0d]⟩,⟨2,0x42137ab78b912c0f5a822,0x110010000112,[.raw 2 0x35f7fd7 17 0x138020539052b02210219021804120a0d]⟩,⟨2,0xf1b5b42996b3d53c0a5a0,0x120010000111,[.raw 2 0x37f7fd5 40 0x1380204bf390cd93202c5312128202704a62401d2206e1902c0185a12641016a20c09b0030cf21b]⟩,⟨2,0x1933cb4b282e99272b596,0x120101010001,[.raw 2 0x37dddfd 27 0x12f020539053805370535143201270a23041a061802101e0c1917]⟩,⟨2,0x554a6a13d69aa996f03f6,0x120101011001,[.raw 2 0x37ddd7d 27 0x12f0203040a3919381432053101270a230a2204190818320c1915]⟩,⟨2,0xb3efdc8714fbc8536a7a,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x4ef07ab28e01487ee2a82,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x5b0baab7b876cb73aa582,0x110100200100,[.raw 2 0x35dffdf 23 0x13901380131020c08012801270a210a1a181946033c0d]⟩,⟨2,0x37e9cf55ce27c143124e4,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,0xf89d37425a19688afbb0,0x1101011210001,[.raw 2 0x1775dfd 21 0x535052c021902180212020e020d0a0f0139020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16703.length) := [(0x7c4458b580d681e3a02e8c,1,17),(0x1266a18d4bae13aa2283a0,1,19),(0x31a63dca0dde30b6e5c36c,1,27),(0x4c0f6bc98a5ba482500698,1,33),(0x6cf2cf454d333cdb92330,3,38),(0x11f2998414a4265ba4ac2,3,39),(0x575c35c30ae8a7b686a94,3,40),(0xc7c792419a0d090d41584,12,39),(0x5c759ea69874a0a4a9330,13,17),(0xd822ee62582a312a5eb80,13,46),(0x1deb652c3018974704c7cc,13,54),(0xdae7fbda619c3913b822,15,55),(0x3e080c870c01c771420d4,16,17),(0x4a5fce5ea755127cede2a4,16,36),(0x1263879afe93f3a804b96c,16,54),(0x28c7b796fb2ebbcbb4f50,17,39),(0x10797f02a8ed58be55bdd4,17,49),(0x204552e0123059fc7f9c8,18,49),(0x113fd6c276b13110c008c,19,24),(0x1de511a5ba4ab11ad55a90,19,36),(0x171c96f610a311431796c0,19,49),(0x720284e49b792e4c6120c,21,24),(0x21585d68f3c5243b3ee934,21,56),(0x5f7449e632f1a4e2b768d0,22,36),(0x663bc37413161afc6caba,22,56),(0x17346b5fad14407a472ec0,24,25),(0x1ac79464b5c8f1f4982958,24,26),(0xe81b0fe9750aae53b4338,24,32),(0x1a6654687ad94e4c664f14,24,35),(0x2259b0f0f3e92dafdd2ec,24,39),(0xe1d2885813aeaa04220fa,24,44),(0x278222f2c570811651dd8,24,46),(0x2f6ab1473e84a5501be978,24,50),(0x3f9b2de5a828a7f721351e,24,57),(0x1a57b14916f21c866e2108,25,25),(0x6d087b087df048cad15cc,25,26),(0x10916be44d6cb44375ac8,25,44),(0x1728b25d727fc4358bc7a8,25,46),(0x22ec1ad211e7919a5210f4,25,54),(0x3c9f478f0e79fdd7ed6e5c,25,57),(0x63a2982d208e27b9f8b190,26,36),(0x1981e139659810a0fafad2,26,49),(0x3ab1b240e67878f99158c4,26,55),(0xfb808be7f72797d7efa64,26,56),(0x1270e7748d1638e99dbe4,29,29),(0x4226e94c19cc758a1808d8,30,57),(0x5c4a9c83e3f4915a7ed318,31,50),(0x4524942224fd21f34e0000,32,36),(0xf14e2daf4907013b6594c,32,44),(0x1398805ee43708da17f3c,32,54),(0x1845778b04ddcd18fa79b8,32,55),(0x2321aaa6191b249dfcef32,33,49),(0x3b1575334b8871142eac0,33,55),(0x44c4b42b54ab9cddbf136,36,41),(0x6d616d7ff51ad68fc07ef2,36,53),(0x1f742823f2e77a1ebf5b88,36,57),(0xe21f1fb37b0d9626e596,38,55),(0x4f8e78153b8d402c798,39,39),(0x83c717f2aa6f5455dcfa,39,43),(0x83b114d2ecf924ef278a0,39,46),(0x233c7539b2977cd35ac96,39,48),(0x12137fcefc8ff6f20b970,39,50),(0x4ac10834eb1a8bf878c35,39,54),(0x1aa400fc054d20be8ecb4,39,57),(0x451298d4d8db9e0582ed31,44,44),(0x48ff8e260fc4d46c97ac4a,44,57),(0x10c7637c96e664a8ed81b7,46,49),(0x60ad2b0cf46d4f7e66fe9d,46,53),(0x52067750d3e3dac55ef3da,49,50),(0x39996af6f52b580e3ab658,49,57),(0x33ae78eaea9e0fc2726f7d,50,51),(0x9f017272f158b31c24c9e,53,54),(0x4ae9b95acc561637094625,53,57)]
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
theorem conclusion : AffineWireTree.Solves t16703 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16703

namespace W113Vega13.C00.N16706
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16706
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16706.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x376e3,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201380137012c06]⟩,⟨2,0x40165,0x110201001011,[.raw 2 0x35fdf75 27 0x13a020a39053405320a311e301e2c052b01290a2402191e184617]⟩,⟨2,19079,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201380137012e020c08]⟩,⟨2,65797,0x110010002111,[.raw 2 0x35f7fd5 6 0x13702013802]⟩,⟨2,0x2307e,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,62731,0x210010001111,[.raw 2 0x3df7f55 8 0x137020131020c04]⟩,⟨2,76546,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,22707,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,90832,0x1021011010011,[.raw 2 0x1f75df5 19 0x5320a2b022102190218020f020d0f0f013402]⟩,⟨2,29277,0x1120110101100,[.raw 2 0x17d775f 28 0x1e139193501e1340127092632240a1850175010320c03db15013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16706.length) := [(7880,0,0),(15967,0,1),(15547,0,2),(15828,0,3),(14927,0,4),(15866,0,5),(15720,0,6),(15955,0,7),(15212,0,8),(15674,0,9),(15582,0,10),(15315,0,11),(15934,0,12),(8463,1,1),(15428,1,2),(16547,1,3),(15186,1,4),(15989,1,5),(15761,1,6),(15714,1,7),(14481,1,8),(15637,1,9),(15325,1,10),(15594,1,11),(16833,1,12),(0x245ca5,1,44),(0x4ce61,1,47),(0x42402,1,54),(0x1c22cc,1,58),(7826,2,2),(16045,2,3),(15720,2,4),(15525,2,5),(15015,2,6),(15606,2,7),(15469,2,8),(15611,2,9),(16173,2,10),(15454,2,11),(15191,2,12),(8467,3,3),(15843,3,4),(14476,3,5),(14732,3,6),(15893,3,7),(14682,3,8),(16092,3,9),(16096,3,10),(16185,3,11),(16498,3,12),(0x58898,3,49),(0x62144,3,55),(9003,4,4),(15923,4,5),(15211,4,6),(14064,4,7),(16117,4,8),(15159,4,9),(15307,4,10),(16566,4,11),(15263,4,12),(7759,5,5),(17008,5,6),(15339,5,7),(16112,5,8),(15582,5,9),(14196,5,10),(16253,5,11),(16532,5,12),(8462,6,6),(15263,6,7),(15818,6,8),(15092,6,9),(14580,6,10),(15225,6,11),(15846,6,12),(8359,7,7),(15133,7,8),(15937,7,9),(16379,7,10),(14812,7,11),(15445,7,12),(8317,8,8),(15240,8,9),(15560,8,10),(15451,8,11),(14492,8,12),(7835,9,9),(16206,9,10),(15241,9,11),(15374,9,12),(8334,10,10),(15717,10,11),(15294,10,12),(7863,11,11),(15373,11,12),(8275,12,12),(0x149a1f,12,49),(0x1df3d,12,55),(63110,13,46),(0x5b5ee,13,51),(0x327ab,14,57),(0x31697,14,58),(24674,16,24),(0x2334f,17,49),(0x6df2d,18,49),(87685,19,58),(0xe54d2,24,36),(15395,24,39),(0x3ecac,24,49),(0xcb74f,24,50),(0x74496,24,53),(0x216cc,24,55),(0x7a955,24,57),(0x59313,25,46),(0x6bd5f,25,50),(0x1c4f0,25,51),(0x116239,25,57),(0x4994e,25,58),(0x4b2c4,29,55),(0x35c4f,29,58),(47458,31,50),(0x1a94cb,34,55),(0x1e7f00,35,58),(0x2b2b6,36,36),(64606,36,39),(0x193cd3,36,43),(0x21e75b,36,47),(80186,36,50),(0x1a9a78,36,52),(0x1c39ec,36,53),(7469,36,54),(0x234c1c,36,56),(15306,39,44),(5357,39,46),(66192,39,51),(7305,39,52),(19900,39,58),(0x3b512,44,44),(0xc0b50,44,46),(0x253658,44,50),(0x24c82f,44,52),(0x77a3c,44,57),(0x381b2,45,58),(0x65079,46,54),(0xa4d62,46,58),(0x1d45d,47,49),(0xd7fa7,47,50),(0x18b3bc,47,55),(0x7559b,49,50),(0x5822f,49,52),(0x74d21,49,54),(0xc8fc8,49,56),(0x2a769,49,58),(0xb700c,50,53),(0x39ecc,50,54),(0x1d2440,50,58),(0x3d1a1,51,54),(0x29842,51,57),(0x3ef61,52,53),(0x63a74,52,54),(0x1f7eb3,52,55),(83499,53,55),(0x55417,55,56),(0x9bb92,57,57),(0x302283,57,58),(0xed499,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1309,![5,4,14,-18,4,-40,12,11,13,15,-15,24,21]),(562,![5,-19,-3,-31,-40,1,15,24,16,3,3,-22,-18]),(6517,![4,-1,-4,0,2,0,-2,3,0,-1,-2,1,-1]),(23,![15,37,-16,-5,-23,33,40,-1,-20,-8,-36,-6,40]),(1305,![15,25,8,37,-40,-27,-27,36,-37,18,30,-12,16])]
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
theorem conclusion : AffineWireTree.Solves t16706 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16706

namespace W113Vega13.C00.N16707
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16707
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16707.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x15f94939f97702450aebe,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201380137012c06]⟩,⟨2,0x5e31067f2bd9f2d1f9b4e,0x1020110101100,[.raw 2 0x1fd775f 18 0x13a013801370134012b02240c0132020b04]⟩,⟨2,0x3acb9ba54739bd14e1212,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0x1192854afa176b60145a0,0x210010001111,[.raw 2 0x3df7f55 8 0x137020131020c04]⟩,⟨2,0x220ebe176fa67128a1418,0x120010001111,[.raw 2 0x37f7f55 34 0x1370201c83a0293387d3401c83201af2f642b032a0129012732243c10320c02ac19]⟩,⟨2,0x10d7bab06d8553b6e8246,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13902013802]⟩,⟨2,0x2eb2e54e53e59a4dd3900,0x110101020011,[.raw 2 0x35ddff5 12 0x12f020104013a0138013706]⟩,⟨2,0x3441bf7c7b015c1d00466,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013802]⟩,⟨2,0xa65358608733a662c9a0,0x1000120111100,[.raw 2 0x1fdf55f 16 0x13a0138013702240801370131012b06]⟩,⟨2,0x3dd1dd75752e869dde22,0x110101020001,[.raw 2 0x35ddffd 12 0x12f02013a01380137020108]⟩,⟨2,0xb2f71c748722c917fac0,0x110101021001,[.raw 2 0x35ddf7d 12 0x1380137012f06013a020104]⟩,⟨2,0x12546366242db16fc871e,0x110101011002,[.raw 2 0x35ddd7f 12 0x1380137012f06012e020c04]⟩,⟨2,0x6d4df71881a276baeab6,0x121001010011,[.raw 2 0x377ddf5 18 0x132020b04013a013801370134012b02240c]⟩,⟨2,0xa6f14b7a535e74eac1d0,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,0x411f3bf32bbb5affa9d6,0x1021011010011,[.raw 2 0x1f75df5 19 0x5320a2b022102190218020f020d0f0f013402]⟩,⟨2,0xda4bf771cf1ab6fc666,0x120100101100,[.raw 2 0x37df75f 19 0x1340205320a2b022102190218020f020d0f0f]⟩,⟨2,0xeaa70305ffcdcc8fce60,0x1001011210001,[.raw 2 0x1f75dfd 25 0xf3a05360535052f052c0a2b04190217041219130134020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16707.length) := [(0x67002b40af7ae7a6bc6fc,1,33),(0x3b7b2d270d7bf8bb809c4,1,44),(0x7415d80e29480732fd230,13,46),(0x5c3eeab0544d78128162,13,50),(0x1c420f6f1cf3ddcc48020,13,52),(0xf65b12293988982b800,14,39),(0x8ab49895f3cac07cabc84,14,55),(0x3f6d33ad11af057e2e384,15,55),(0xe5df101000050ba3bcd24,16,36),(0x4e5fa8782bda291ffa9e8,16,54),(0x733bfe9ac6bd9147e3b4,17,39),(0x2d23623bd5c5817b7d236,17,56),(0x18b6775329363ad93f368,18,25),(0x46b0bf30280d2921876c,18,39),(0x32eaca3864e1ae6aa7682,18,53),(0x4f43e77117ecaca2dc0b6,18,56),(0x10b4f405560aeab850c68,18,57),(0x11b25bb37d2c0e70587aa,19,57),(0x2ed12070cbcbb3f63a73c,21,36),(0x1c1620ead297e97d0ae4c,22,25),(0x138966d43010135d57e850,22,36),(0x2eaa11802a96d3ab3b13c,22,53),(0x326f16a2254079ffd59c4,24,35),(0x670ce591500438529b04,24,44),(0x2540b41fc8e42498aa836,24,52),(0x14361e50a56340c5faf4c,24,53),(0xc00f9ca7e70236ac6c8,24,54),(0x140614674c693f385ea20,24,58),(0x1fbeb4aba3129cad57c7c,25,26),(0x2ff09df71524d09e8e590,25,36),(0x17bd714584526176fea4e,25,46),(0x7274d24b1368d97ea27d2,25,48),(0x9d166c86e29194b071e2,25,52),(0x82fbf423214db4fb2026e,25,56),(0x72c988047e78dafa61054,25,57),(0x513d6bd21516ddeddd798,26,44),(0x9c03321d1a401716f5336,26,55),(0x20d390bc4b9b7f4f9cda,26,58),(0x50f9a542ab4df64cef786,27,55),(0xcd070bfa9a1bd12fb1ee,29,50),(0xf04217f76293b16d179c4,30,36),(0x126d1effe3110862f98ce,30,46),(0x2fb8e13f139f22680fe7e,30,50),(0xb995207e6bfc31ad822f0,30,52),(0x22c52e0fa2d74fd9c33ce6,31,50),(0x15274e460f21fca3b017a0,32,36),(0x261885b8d6e18367cee4,33,39),(0xe804541235a7c4fd527ea,33,49),(0xbd71e5c8b2fdef2b57aae,33,55),(0x161babda063a175603cd56,36,46),(0x8b8dee8d1a5a6d7638624,36,52),(0x17e4d65851a7aac10a2342,36,53),(0xfc04a3dc364c2c6704fd,38,55),(0x61492a8074a40aeb850,39,39),(0x175834fae4eafcacc3be6,39,46),(0x84f9a409beb17717a8ae,39,48),(0x1f6cb8f7dba50c3ee53,39,50),(0x97f48fdc00c24eb43674,39,54),(0x3a667e576e5ef4f489,39,55),(0xa4d720959efb260145d5,39,57),(0x5f611a66f85269c87840b,43,43),(0xb3d555985e721e8926148,44,44),(0x1117531ad95eeac93af02,44,46),(0xb9dbbc87ea578faf192e8,46,49),(0x8bbf4b0ad8cf7f2aee005,46,53),(0x13cd5804211134f7d0ab4c,46,58),(0x1d8ec80b1fdc825503d3c6,49,50),(0x1e0008045e71b3cac64f8,49,51),(0x88110d90fec659f7af764,49,52),(0xe3b618b7057550c96536b,50,50),(0x5ea64ae033537dc7afff9,53,53),(0xce3f9c88719c04afe0d72,53,54),(0x1a76a927673261ba5c4e34,54,58),(0x49cd9bfcc59f68c494c2c,56,58),(0xcbc8cd28871aa1e33558c,57,57)]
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
theorem conclusion : AffineWireTree.Solves t16707 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16707

namespace W113Vega13.C00.N16709
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16709
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16709.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2f030,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201380137012c06]⟩,⟨2,0x262a0,0x1110210001110,[.raw 2 0x15f7f57 10 0x13a020138012f012e06]⟩,⟨2,0x2603c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13702013802]⟩,⟨2,38277,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,41488,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013902]⟩,⟨2,0x19331,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,0x1f813,0x120101010001,[.raw 2 0x37dddfd 12 0x12f02013a01380133022308]⟩,⟨2,108,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201380137012e020c08]⟩,⟨2,89865,0x110201010001,[.raw 2 0x35fddfd 10 0x12f02013a0138012e06]⟩,⟨2,35278,0x210010001111,[.raw 2 0x3df7f55 8 0x137020131020c04]⟩,⟨2,13252,0x100102111100,[.raw 2 0x37df55f 10 0x1380137012c06012b02]⟩,⟨2,171,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,9953,0x1021011010011,[.raw 2 0x1f75df5 19 0x5320a2b022102190218020f020d0f0f013402]⟩,⟨2,34759,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16709.length) := [(7556,0,0),(15315,0,1),(15286,0,2),(15197,0,3),(14567,0,4),(15301,0,5),(15587,0,6),(15167,0,7),(15207,0,8),(15462,0,9),(15317,0,10),(14900,0,11),(15196,0,12),(7565,1,1),(15011,1,2),(15340,1,3),(15352,1,4),(15292,1,5),(15174,1,6),(15152,1,7),(15154,1,8),(15081,1,9),(15206,1,10),(15191,1,11),(15299,1,12),(0x2f0dc6,1,44),(0x57a0a,1,49),(0x483dca,1,58),(7680,2,2),(14931,2,3),(16373,2,4),(14833,2,5),(14534,2,6),(15235,2,7),(15414,2,8),(15116,2,9),(14774,2,10),(15671,2,11),(14922,2,12),(7771,3,3),(14340,3,4),(15600,3,5),(15687,3,6),(15196,3,7),(14991,3,8),(15135,3,9),(15599,3,10),(14890,3,11),(15551,3,12),(0xb5675,3,49),(0x2c407,3,53),(7589,4,4),(14412,4,5),(15170,4,6),(15252,4,7),(15906,4,8),(16059,4,9),(14696,4,10),(15447,4,11),(14247,4,12),(7833,5,5),(15666,5,6),(15188,5,7),(14908,5,8),(15039,5,9),(15616,5,10),(14813,5,11),(15631,5,12),(7621,6,6),(15192,6,7),(14751,6,8),(14751,6,9),(15507,6,10),(15040,6,11),(15817,6,12),(7575,7,7),(15268,7,8),(15227,7,9),(15156,7,10),(15259,7,11),(15125,7,12),(7688,8,8),(15169,8,9),(14908,8,10),(15547,8,11),(14987,8,12),(7500,9,9),(15005,9,10),(15442,9,11),(15202,9,12),(7780,10,10),(14945,10,11),(15633,10,12),(7737,11,11),(14796,11,12),(7764,12,12),(0xf6cea,12,25),(0x30ca88,12,49),(0x96a2e,13,36),(0x962bd,13,55),(0x1ff2b,14,55),(40790,14,57),(79426,17,49),(0xdf66c,17,55),(59409,17,57),(0x462c2,18,49),(0x35aa1,18,50),(0x4e43c,19,44),(0x25bdb,19,50),(0x4dfae,21,55),(0x1154de,24,36),(4993,25,26),(0x53cc4,25,46),(0x7ea29,25,48),(0x4fb2e,25,50),(0x2a933,26,55),(0x33a3f,28,55),(0x2897a,32,55),(0x3d7d22,34,55),(0x37a6c,35,46),(0x1cb7d1,35,57),(30658,36,38),(0x1b3158,36,44),(0x3fbc97,36,50),(0x42386d,36,53),(0x3d83b,36,54),(0x20e1b4,36,58),(58884,38,57),(4536,39,46),(43187,39,48),(40751,39,51),(9207,39,52),(13516,39,54),(26724,39,58),(0x7e34b,43,58),(0x916fb,44,44),(0xd7ab8,44,46),(0x116cf9,44,50),(0x20a712,44,52),(0xbc302,44,57),(0x658e5,46,49),(0x14ce96,46,50),(0x1025de,46,53),(0x15a1ea,46,58),(0x123d0f,47,50),(0x13c665,47,55),(0x2325b6,49,50),(0x86002,49,52),(0x12f84b,49,56),(0x9b3b5,50,53),(0xa611a,50,54),(0x1f30dc,50,55),(0xa1667,50,57),(0x48f57,51,51),(0x1caf1,51,53),(33238,51,54),(0xb64dd,51,57),(0x64da1,52,53),(0x89be0,52,57),(7929,53,54),(0x8fc88,53,55),(0x90536,53,57),(0x3e8be,54,54),(0x96207,54,58),(0x6b36a,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(60740,![1,1,0,1,0,-1,2,-3,0,1,-2,4,1]),(448,![11,3,-30,26,-40,30,24,-2,-22,-13,25,-22,30]),(178,![20,-8,-23,10,40,7,-23,1,-13,-22,-2,8,16])]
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
theorem conclusion : AffineWireTree.Solves t16709 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16709

namespace W113Vega13.C00.N16710
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16710
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16710.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2dbd0,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201380137012c06]⟩,⟨2,0x2161c,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,58234,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,38730,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013802]⟩,⟨2,0x1a209,0x110110201110,[.raw 2 0x35d7f57 31 0x5390f370a3505320a2e052c02200a1e0a1d021a081812103c19013a020c04]⟩,⟨2,51172,0x1110010001112,[.raw 2 0x15f7f57 36 0x137020c0401cd3a2d390a3423330a2e032a01dc240821221d1e180c1704141212028e1b]⟩,⟨2,0x25d63,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201380137012e020c08]⟩,⟨2,6183,0x110010001211,[.raw 2 0x35f7f75 10 0x1370201380130012c06]⟩,⟨2,0x1924b,0x110110201100,[.raw 2 0x35d7f5f 41 0x323702c53501c83401c8334b3101af2f7d2c042706263c1f321e0196186e1006d21b013a020c020106]⟩,⟨2,34075,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13802012d02]⟩,⟨2,0x1deb2,0x210010001111,[.raw 2 0x3df7f55 8 0x137020131020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16710.length) := [(9808,0,0),(20313,0,1),(20415,0,2),(20482,0,3),(19416,0,4),(20119,0,5),(20531,0,6),(20531,0,7),(20814,0,8),(20857,0,9),(20576,0,10),(20735,0,11),(20465,0,12),(0x1b4241,1,1),(21109,1,2),(20660,1,3),(21079,1,4),(21459,1,5),(21130,1,6),(19664,1,7),(19212,1,8),(19262,1,9),(19243,1,10),(0x2bbac4,1,11),(0x1cccc8,1,12),(0x90965,1,13),(0x29600,1,24),(25546,1,39),(0x4793a5,1,44),(10503,2,2),(20589,2,3),(20926,2,4),(21007,2,5),(21054,2,6),(19739,2,7),(19531,2,8),(19499,2,9),(19340,2,10),(20695,2,11),(20585,2,12),(10204,3,3),(20665,3,4),(20552,3,5),(20625,3,6),(20010,3,7),(19942,3,8),(19914,3,9),(19823,3,10),(20474,3,11),(20400,3,12),(9864,4,4),(21133,4,5),(20829,4,6),(20325,4,7),(19993,4,8),(19983,4,9),(20181,4,10),(20592,4,11),(20659,4,12),(11073,5,5),(20662,5,6),(19936,5,7),(18784,5,8),(18776,5,9),(19644,5,10),(19799,5,11),(20574,5,12),(10652,6,6),(19598,6,7),(19735,6,8),(19748,6,9),(19161,6,10),(21142,6,11),(20640,6,12),(10311,7,7),(20626,7,8),(20592,7,9),(20890,7,10),(19759,7,11),(20010,7,12),(10692,8,8),(21386,8,9),(20887,8,10),(20378,8,11),(19954,8,12),(10694,9,9),(20908,9,10),(20389,9,11),(19948,9,12),(10677,10,10),(19391,10,11),(19840,10,12),(10654,11,11),(20479,11,12),(10206,12,12),(41304,12,39),(0x170f1e,12,49),(1553,13,48),(0x8894b,13,51),(0x21585,13,52),(0xa01ba,13,55),(0xb6d4a,15,36),(0x4c569,15,55),(0x40ed7,15,57),(0x2c60e,16,24),(0x42bf8,16,36),(0x487ef,16,43),(0x261e9,16,51),(0x92aaa,16,55),(0x1a0f6,17,49),(3666,17,50),(6148,20,36),(0x80978,20,55),(64795,22,55),(0x20e3d,24,25),(0x29cec,24,35),(0x3e8c5,24,50),(0x2389e,24,51),(7150,25,26),(0x3382b,25,46),(37519,25,48),(0x43154,25,50),(61627,25,58),(20195,26,55),(41707,29,29),(0x5f695,31,50),(0x40878,32,36),(0x10d754,32,55),(0x7c568,32,57),(0x30ff5,33,49),(0xd96e5,35,57),(16234,36,38),(81156,36,41),(0x10a046,36,43),(0x4b770,36,44),(0x7080e,36,47),(0x7564e,36,48),(0x3cdffb,36,50),(0x34949c,36,52),(17721,38,57),(584,39,39),(47687,39,48),(55267,39,50),(46314,39,52),(12184,39,56),(0x27007,43,43),(0x610b1,43,57),(0x3d986,44,50),(0x5605a,44,51),(0x1bc053,44,52),(0x59d20,46,50),(0x21dd8,47,57),(0x157917,49,50),(0x1bb36f,49,52),(0xb506e,50,55),(0x2203c,50,57),(0x86a0e,51,53),(0x9f841,51,54),(0x802e8,51,55),(63927,51,57),(0x13fbcc,52,55),(0x5761d,52,57),(0x56b19,53,54),(0x1c863,55,55),(56225,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(886,![10,1,9,5,-4,-31,26,-14,17,17,-22,40,5]),(0x1f804,![2,0,-4,2,-1,1,-1,0,0,0,0,1,2]),(129,![7,-37,-29,-13,-17,-40,-28,18,34,34,32,-10,-13])]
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
theorem conclusion : AffineWireTree.Solves t16710 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16710

namespace W113Vega13.C00.N16718
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16718
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16718.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x119f8212743f858870180b4,0x110021001011,[.raw 2 0x35fdf75 19 0x13e02053a053705331430192c01291618370f]⟩,⟨2,0x39e070a524bf578da927f8,0x110012001011,[.raw 2 0x35f7f75 25 0x13e0232370a3605341e30192c0421021a0418021508113c15]⟩,⟨2,0x1c2498c5a6a793ba83f94,0x1110021000011,[.raw 2 0x15fdff5 19 0x13e013a013706053e052e0220021d06180a0b]⟩,⟨2,0x396bf547b7ed1c55153090,0x1110012000011,[.raw 2 0x15f7ff5 16 0x13e013a01370601370133012c040308]⟩,⟨2,0x82800ab75dadbbaa99e8e,0x11012000011,[.raw 2 0x3d77ff5 10 0x13b02012c020c020306]⟩,⟨2,0x9b068ab5ccdd545c29ca30,0x110012000101,[.raw 2 0x35f7fdd 14 0x13d013b012c0601370203020106]⟩,⟨2,0x154721b1ad5cb670e4ff460,0x2110010000111,[.raw 2 0x35f7fd5 8 0x13a020137020304]⟩,⟨2,0x9adc2c5513f3ad3b9dfc38,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13a020131020304]⟩,⟨2,0x6bb646603ea70c52c0fe8,0x1110010000211,[.raw 2 0x15f7ff5 12 0x13a0201370133012c040308]⟩,⟨2,0xf74a154000cd2d0a7daa04,0x1020110101100,[.raw 2 0x1fd775f 33 0xf3d053b0a3a233714360a350f340a3214240a1802140810281901390132013106]⟩,⟨2,0x1852a6a84985357b4f6f982,0x21011000011,[.raw 2 0x3f75ff5 10 0x13b020134020c020406]⟩,⟨2,0x23a3ba3911da0e9e9e0a1a,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0x6013a8667cfba3398e656e,0x1012010001111,[.raw 2 0x1df7f55 8 0x130020304013102]⟩,⟨2,0x7d509359b0a2b4866bccfa,0x121001010011,[.raw 2 0x377ddf5 33 0x13901320131060f3d053b0a3a233714360a350f340a3214240a18021408102819]⟩,⟨2,0x1998df762d73713e0617622,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x2bd5da215f4e2a0701de3a,0x121001010001,[.raw 2 0x377ddfd 23 0x13d01320131060537053605320a240218021606100f0f]⟩,⟨2,0x42caa9b09ed9efb552816,0x1101111200,[.raw 2 0x3f5d57f 12 0x1370133012c040308013a02]⟩,⟨2,0x8c4a98db6e88b44cba1794,0x110101010012,[.raw 2 0x35dddf7 14 0x12f020104013d0137012e020308]⟩,⟨2,0xa5677a5d27f261c2b6ad4,0x1001201110000,[.raw 2 0x1f7d5ff 21 0x13702053e0a390534052e0a24021f041d04180f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16718.length) := [(0x48108ee93c99d3a6ed8fa98,1,17),(0x19a83b8274802d03029dc,3,38),(0x471478c84ab0bae8823684a,13,46),(0x63a4fee12a704a09758c536,13,57),(0x27068263ccd5385bb5bc97c,14,62),(0x7668e9d85c8fc133e1e626c,15,36),(0x21a5143d0faea6e4e2e07e2,15,61),(0x17ed78ef315fd3e5ec63e80,16,46),(0x2b9a6d071b8be0dad792030,16,54),(0x659291dab51aaa6176ada0,16,60),(0xd99e01679cd5812500097a,16,61),(0x2fd4db665185f20773bf20,17,17),(0x18d1a2be88f0bf2d797bd0,17,39),(0x10ddde2751e78be43dfd7ca,18,55),(0x2d36de550c6296fbaf7524,19,19),(0x424a0a4f0f4c46bffda2324,20,36),(0xa0e8517782c9586309188e,21,58),(0x285b5744b9a67aa3dc70e8,22,25),(0x4310ebe57fc68eebd6acd02,22,62),(0x180631d3d5079d2fa12a684,23,50),(0xe7047f086617a7121b70f6,23,55),(0x1d3af52069951cbc51d23c,24,50),(0x7599f3c950e8e01aa194d7a,24,51),(0x18d9c1bd1a7b68eb357b28,25,26),(0x1f6b412fdb8beaa12ab013a,25,48),(0x2b86139c0e0d7ddcc3a790,25,50),(0x4d9894eeedba801b371ce14,25,55),(0x6271ff0153596754c11ed8,25,57),(0xf59bb8671b228ba82a5742,25,60),(0x751cfdc93a9e162a382ea4,25,61),(0x64c2cf895e37c9a48a7e3d8,26,35),(0x745400fb089c6d558f5116,26,46),(0x12085ce65faf91aa8f79f76,26,49),(0x487ae6144a8071a0cb3e10,26,58),(0x750f4409cdc9ec386d9a14a,27,50),(0x79758eabe87645bff1c56,27,52),(0x3151697e1cfc0b42b38bcd4,28,62),(0xd1b7ca053cf8cf0a4bc770,29,29),(0x478eae6f718ec9dd0972188,29,49),(0x34912afea0e91f108c45b52,29,62),(0x291e8c99a6f92d17bf6f2a4,30,52),(0x8bbf217602bef5fb080fd0,30,58),(0xb2bb289ab2ceaacfab6dc8,31,50),(0x2f7cc41fbaeb118cdd06ae8,33,44),(0x11a4bb2f0bc1ccdf9e018de,33,49),(0x327b6cebec1e123b5f00d12,33,58),(0x107ead1ac2b8dc253f9e08,33,62),(0x349023402d1d4d52365aa08,35,46),(0x3e6f9823fb024e88dd6094,36,40),(0x1256ff8097bc9896179bc32,36,41),(0x36d68fead28c19a3f0f840,38,46),(0x6854c1fe0c2df4c9c0c0a,38,52),(0x19f45ee2f7854e1f0b3157,38,62),(0xd16db46a1129d3f6b4fb,39,39),(0x560912f9ebc94e68071c,39,44),(0x31d55f3b3d0a062b0435b3,39,46),(0x343d94fe33403b499a642f,39,50),(0x150b0b3972d0113075059a,39,52),(0x281b6fe48db03f66b26198,39,54),(0x61c5d9470c0870681a65a5,39,55),(0x6fec78405ec8cd5ad02de9,39,58),(0x12dd3e3737b220019b3de3,39,60),(0x621fa2053239b398fea42e,41,46),(0x30bfe555b7c80b1e9e0f64,41,61),(0x256d9dbc3651414fe176cc,42,50),(0x7ab386dcc60d1a071061a9,42,52),(0x4d0424309583334c6276bf,42,58),(0x14d46f174e7d598b62efcc2,44,57),(0x25e8b2932e0b95eeac8f54d,46,53),(0x26b6c702e0f5c1ffbd7ed36,51,51),(0x5afa71904954afab1edb5b,51,53),(0x20be2e0c142ea45f303ee6,53,61),(0x13f4e1bffc406195928683d,55,55)]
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
theorem conclusion : AffineWireTree.Solves t16718 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16718

namespace W113Vega13.C00.N16720
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16720
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16720.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0xaf4ebd6b4f66529ac377e2,0x12011001011,[.raw 2 0x3df5f75 12 0x13b020304013e0139013106]⟩,⟨2,0x620b1d505db6bd60a42f88,0x11012000011,[.raw 2 0x3d77ff5 10 0x13b02012c020c020306]⟩,⟨2,0x8f226e86c67d612102df96,0x21011000011,[.raw 2 0x3f75ff5 10 0x13b020134020c020406]⟩,⟨2,0x220fe89401be6fceca762a0,0x20110101100,[.raw 2 0x3fd775f 20 0x13f013b0134022402030a013901320131020c08]⟩,⟨2,0x4d6f45d7b8fa72ac3a2556,0x1120100111100,[.raw 2 0x17df55f 10 0x134020c020406013b02]⟩,⟨2,0x6493a74c1a64ba52af950c,0x110101020001,[.raw 2 0x35ddffd 10 0x12f02013f0203020106]⟩,⟨2,0x2ecfc9d32ea524bd727a90,0x110101021001,[.raw 2 0x35ddf7d 10 0x12f020304013f020104]⟩,⟨2,0x20285283ecc459bea969e,0x1100120111100,[.raw 2 0x17df55f 14 0x13f01390131022402030a013b02]⟩,⟨2,0x124606a38ebfa8043152a8c,0x110101020011,[.raw 2 0x35ddff5 10 0x12f020104013f020304]⟩,⟨2,0xd0d56a0129252691965e4,0x120101010001,[.raw 2 0x37dddfd 14 0x12f02013f0134012b020302010a]⟩,⟨2,0xb901dc55a09edaff07580,0x110101001211,[.raw 2 0x35ddf75 8 0x13c020304013f02]⟩,⟨2,0x3dee3efd7800a20799c9a0,0x20110101110,[.raw 2 0x3fd7757 22 0x13f013b01340224020302010c013d01320131020c08]⟩,⟨2,0x46696563484819f6843e34,0x2110010001111,[.raw 2 0x35f7f55 6 0x13902013702]⟩,⟨2,0x4735d63764ae31efebd8fa,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13a020131020304]⟩,⟨2,0x6d888d9efed4885e2cfb8c,0x1110010000211,[.raw 2 0x15f7ff5 12 0x13a02013e01360131020308]⟩,⟨2,0x20f4f52b2c647519b1b59e,0x1110010001211,[.raw 2 0x15f7f75 10 0x13902013e0136013106]⟩,⟨2,0xd52a58152ef46d79a1d7e8,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,0xad065e59d000cd1e92c38,0x2110010001101,[.raw 2 0x35f7f5d 8 0x13d020137020104]⟩,⟨2,0x404ec54bb2cc90e3033480,0x1001010110200,[.raw 2 0x1f775ff 8 0x13f02013c020304]⟩,⟨2,0x66d568878257c510196b84,0x1001010111200,[.raw 2 0x1f7757f 8 0x13f020304013c02]⟩,⟨2,0x88aaed352bd638054c9280,0x1002100111100,[.raw 2 0x1fdf55f 12 0x13e020304013b0139013106]⟩,⟨2,0x2516d2d148a885bf718642,0x1001201110000,[.raw 2 0x1f7d5ff 14 0x13702013901330131022402030a]⟩,⟨2,0x5d4d639f94e9190f0b32,0x2001101111000,[.raw 2 0x3f5d57f 8 0x137020304013a02]⟩,⟨2,0x2338214fa8665b08c8fce,0x1001201110010,[.raw 2 0x1f7d5f7 16 0x137020104013d01330131022402030a]⟩,⟨2,0x3f9537ae1ea865f4474054,0x1001011210001,[.raw 2 0x1f75dfd 36 0x1aa3f01cd3d783b46372335553201aa2c042801881944171415221204d3190134020104]⟩,⟨2,0x3aa028aef74685099b86d2,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,0x2f5cc9548b5508b350d416,0x1201011010011,[.raw 2 0x1f75df5 6 0x13802013402]⟩,⟨2,0x40ff03b39ac45b48aaddb4,0x110210000101,[.raw 2 0x35f7fdd 16 0x13d0133013102240801370203020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16720.length) := [(0x496c714c6cb5f320d775400,1,19),(0xf4581338b4ec66f33efba4,3,38),(0x1cb80ab19298c33a7849142,13,50),(0x145e5195cddeaca46ea81c2,13,58),(0x275b07481965a0dbd26c4cc,13,61),(0x13006857a02218f5dff48d4,16,36),(0x7a1191f09c85b84cd94d62,16,46),(0x21d620ba96df6c978239696,16,54),(0x7668aab6f058b9fcbbda0,17,39),(0x1504bc255956ecda3826412,17,56),(0x3c850c2669f784af37404,18,25),(0xb9dead43cef25d1895b576,20,54),(0xb053755b132ba0d669da40,21,36),(0x45de6dfccf2489a1a1c4,21,54),(0x7db8c25a27917dd45db9eb8,22,36),(0x3f3320957ff56e56444a78,22,53),(0x90a849e90f39d380a2d6b4,22,54),(0x3b7742ea93510f803c70298,23,35),(0x5b1473c6fc0a7d9b03a6b4,23,53),(0x2102c3b93b721c22f263b94,24,35),(0xb19f6efb871933022aa2a6,24,61),(0xa8c56d1ecaaef3af668e30,24,63),(0xd4c3ebb292c5f308604326,25,46),(0x16dbf59964753461577fc18,25,54),(0x16ae017e7a4521a9e2e0cd4,26,53),(0x82897589eef9b3ff940dfc,26,61),(0x21cdc1190b14963f11228e2,29,50),(0xdda9aa8b5746734eb4d468,30,46),(0x5427cd9a5857fbef94c28ee,30,52),(0x1f986ac944edff932d37968,31,35),(0x5a8cc30d6a8b9d27a57ab58,31,50),(0x1ee47aeb47f224a99c72de0,31,52),(0x40058d2609fd148f3f1833e,31,58),(0x4dab69f88f3b9c367af6f04,32,36),(0x35737aaeaf85828d0c4c89c,33,35),(0x24b2cc58cd9d9e28bd926,33,39),(0x51e73896ef0f9371007fba,36,41),(0x5f42fa5dee5ff30e831fdb0,36,53),(0x59740989fb5e65653d9bd8,39,46),(0x349d76afc840888211c30d,39,50),(0x142b3cf75c6b88e2f704df,39,51),(0x1a2bb5e7614be6e81c5557,39,56),(0x1d684402c5900202a7481c,39,60),(0x2bda85e0423316ec7f684,41,50),(0x5f1b65ae8edcc34eda77e7,44,46),(0xd220028546535441b56225,44,52),(0x2ff54d66ca3d2d69c2babcd,44,60),(0x15a7655174030e81873d6fb,44,62),(0x1c9b4590fb029675a927d12,45,58),(0x317cda5df086778afa35b7e,46,53),(0x5952d6f02d4bb58aa911b77,46,56),(0xd374efc9d11e9ba300da9fe,46,63),(0x2345f6116ec1c78cb468ddb,47,50),(0x89215dd5ebca89661e90ae,47,53),(0x2b18dd687139606e84108e2,50,53),(0x5f056f4f200bbc66f6bef7e,50,56),(0x5cae2de2b64fcc2474aec50,51,53),(0x496a574a9283eb8af32357,52,56),(0x4efb6104d1c37ebaecb842d,53,53),(0x1bc5283ce88b240f440cf9f,54,54),(0x519bde333f6fc44384ec9f2,56,57),(0x24d46f832d18cd2b571e67d,58,58),(0x658beb57ed0789d36c3681f,59,59),(0x63630b74b42b7803c4756,61,61)]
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
theorem conclusion : AffineWireTree.Solves t16720 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16720

namespace W113Vega13.C00.N16721
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16721
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16721.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x4e01159c29e45afcff998fc,0x12011000011,[.raw 2 0x3df5ff5 12 0x13b02013e01390131020308]⟩,⟨2,0x558380e4c8a0b60cb1bd576,0x112011000011,[.raw 2 0x35f5ff5 12 0x13b0139013106013e020304]⟩,⟨2,0x108b5cacf4c9c8b898d4bc,0x21011000011,[.raw 2 0x3f75ff5 10 0x13b020134020c020406]⟩,⟨2,0x4d5f77e1f62611c3a30b496,0x1020110101100,[.raw 2 0x1fd775f 33 0x33d013b013a073704360235033402320130042402180210081901390132013106]⟩,⟨2,0x4cf8117bf98597e76d1fcfa,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0xb46f8d811e786a7b50e4c,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0xaecf84acd159c401b00b9e,0x121001010011,[.raw 2 0x377ddf5 33 0x1390132013106033d013b013a0737043602350334023201300424021802100819]⟩,⟨2,0x2976865dc938ee2efa6a82c,0x110201001011,[.raw 2 0x35fdf75 19 0x13f02053a053705331430192c01291618370f]⟩,⟨2,0x5d9275fa2efe2be3ae2ad8c,0x110101001012,[.raw 2 0x35ddf77 38 0x13f0204d83e058a3d19354b3203f42f04bf2e4b2c0128132601c81a01f01928180a0d09b01b]⟩,⟨2,0x4039842b7e859ac8ec1e212,0x1002100111100,[.raw 2 0x1fdf55f 12 0x13e020304013b0139013106]⟩,⟨2,0x28b6710ca13b144fc3d69ce,0x1001011210001,[.raw 2 0x1f75dfd 41 0x5bc3d323b02f737323502c532323102932e02c52c09280b2603861914180182170a941b0134020104]⟩,⟨2,0x1556fe9ad1ae437e0fb0ee0,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,0x1b42e09ca231c1ef55e28d2,0x1201011010011,[.raw 2 0x1f75df5 6 0x13802013402]⟩,⟨2,0x7a9d28ca5f0f11dae8abf6,0x1011010001211,[.raw 2 0x1d77f75 8 0x130020304012c02]⟩,⟨2,0x10f4dab32acd825f7b76df2,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,0x8624a196b1b3aa080b34070,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,0x36bcb191d8714b35c6de8e2,0x1101012010011,[.raw 2 0x1777df5 10 0x1380201370136013406]⟩,⟨2,0x5b54ffafc33d5f562312154,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013702]⟩,⟨2,0x103c91f3efb38120f2efba,0x1021001010011,[.raw 2 0x1f7ddf5 25 0x132020c04053b05350a340531052d021f04180210020f1413]⟩,⟨2,0x75e70e3a50bbfbf513f80a,0x1120010000111,[.raw 2 0x17f7fd5 29 0x13a02643f4b374b3501c8320128042732200a1c0a1950180a1401e117]⟩,⟨2,0x581c50f0e64cb851a38eee,0x1011010201011,[.raw 2 0x1d77f75 10 0x12b0222020306012c02]⟩,⟨2,0x3ea4f1906509e7e4024eb40,0x120101001011,[.raw 2 0x37ddf75 29 0x13f02193b553a2d37143414334b320531052c02266e232618100f6e19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16721.length) := [(0x29095074428584833dffc36,1,39),(0xdded73cb6cfe9e6acdc8d0,13,46),(0x2ca7486cb91dc343a7ef2,13,51),(0xa154c1e289279759d63a27e,13,61),(0x2f3f7dd7d375a3aa7ac22d8,14,58),(0x323a2518109e49e971d57c6,15,52),(0x5ea2094c8a5d7c0e995b1b4,15,61),(0x29eda1782ba4f4acf45bd64,15,63),(0x54a4a56cc54671286b7652c,17,17),(0x5058b26e8a16da8dafd0200,17,57),(0x7abd13f1439b29810b557d6,18,50),(0xe2d6d7377db42bddfea3f72,19,44),(0x28ceac8707f7ecc3f351a08,20,36),(0x19e5d062674310162cdc08,20,53),(0x10792b73fe9c3664b286a18,21,25),(0x4c9a359e487d1bd0e2bba5e,21,44),(0x41cc88c2ccf740d75d1a3c2,21,54),(0xe5084938ff387271e6d364,22,25),(0x161ec7ea139367d0d3334ca,22,44),(0x86c55947813de612d9fae6e,22,54),(0x8ac85554f132a2f62c43170,24,24),(0x3b5b3268d5ef6ad657b036,24,39),(0x78d989688783c4615afdb68,24,53),(0x1513b560a074d05cf687a7e,24,55),(0xab9b6b8ae1ea64cf18400f0,25,25),(0x9886f7e6cb6405adf23c20c,25,46),(0x7daee096ca1cb6e1c47d22a,25,48),(0x24b0d922357a2b2fd9d1d30,25,50),(0x166e468f36c300ac9cdc6728,25,62),(0x400ec2629028a274c165e14,26,35),(0x26103a2eabd377ff438cce,26,39),(0x3ac35bce622a5104f645f78,26,56),(0xc2e0ddad92d0aa3f5a90610,26,58),(0xf8fe8efab14e1c735864d84,26,61),(0x16dbc11419e88f274d08c44c,27,50),(0x898334a4903768657c083c,29,29),(0x1a7578036751cb5b6f364c,29,49),(0x6ca5a5dd9f4c2ca1b2703da,29,63),(0x44216ca27b97f49bb75bd04,30,51),(0x15ef83c4cd7a0c2b59458cc6,30,52),(0x102dc72d95d7b2487b479d0,30,58),(0x5739f99998974bd609cff2e,30,62),(0x67e6c714e0330943f00cb68,31,50),(0x783547808d0c473821bc5d4,31,52),(0x381c9278e916a701d064932,31,58),(0x46a7437759e653ea0138004,32,62),(0xc68b7091df3f37ff487aad8,33,44),(0x17754c7e8a9208a3aad4c7c,36,40),(0x2a605f697839f779ec371a,36,42),(0x209960fba34919cd6258dc6,38,51),(0x8ff030013d889a58724eed,38,52),(0x203d4149cab7c41c503093,38,62),(0x2c553ae1f74b81b81c09c4a,38,63),(0x919f7e23e268783798dfff,39,46),(0x367fdf49980e6ba6d5b609,39,54),(0x138f3e305942c6963176e1d,39,58),(0x9250a3f83f8e21f9c98bb0,39,62),(0x109254bcc5e587a084de3d,40,51),(0xf20c04c730b071763e8f26,40,52),(0x16c2255318c39222174e5b8,41,59),(0x13bb1a42fe81f8559f4df96,41,61),(0x1c14aa822b385a1f7a495b6,41,63),(0x28a281514eea0273b9fdd8,42,44),(0x771511099fa64896b4d4a,42,50),(0x11415820892a0d9ebde816,42,54),(0x1716b3c1fbd4fe052d8a652,42,58),(0x103b293fc261fa2fa3cfcb78,44,62),(0xe7ce585ce792b7c1b24f4e,51,53),(0x292913f17c4d04fef87872f7,55,55),(0x1acaee89415b090ad0998ad,56,57)]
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
theorem conclusion : AffineWireTree.Solves t16721 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16721

namespace W113Vega13.C00.N16723
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16723
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16723.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xe436c6ed5c6f81acd3a9a6,0x11012000011,[.raw 2 0x3d77ff5 10 0x13b02012c020c020306]⟩,⟨2,0xe177f7cdae8b98e7b3b588,0x120101001110,[.raw 2 0x37ddf57 23 0x13e0214370f35053305320a30052f041a040f020d1413]⟩,⟨2,0xa486464fcc45513d3257e2,0x110201001110,[.raw 2 0x35fdf57 23 0x13e02053a0537053505330a24021d0219041802120a13]⟩,⟨2,0xd69654cd42f672284308d0,0x2110010000111,[.raw 2 0x35f7fd5 8 0x13a020137020304]⟩,⟨2,0x14bf064b6512e5baeac9da,0x110210001111,[.raw 2 0x35f7f55 21 0x53e0a390535052e0a24021f041d04180f11013702]⟩,⟨2,0x22e664e433122abb2002ca,0x1110020000111,[.raw 2 0x15fffd5 21 0x13a020a3e053b05350531052f041906180a030a11]⟩,⟨2,0x16fc0cb2be5804495cc864a,0x1110010000121,[.raw 2 0x15f7fdd 8 0x13a02013d020304]⟩,⟨2,0xd2281135577617c8309dc,0x1110010000211,[.raw 2 0x15f7ff5 29 0x13a02053e05370a3605340a320531052e052c0618021202110a031419]⟩,⟨2,0x160ddba747d624ca73e002c,0x1020110101100,[.raw 2 0x1fd775f 33 0x53e0a3a0f370a360a350a340532052b0a24081802100a0c141901390132013106]⟩,⟨2,0xf48e2738c8dadb56006f08,0x21011000011,[.raw 2 0x3f75ff5 10 0x13b020134020c020406]⟩,⟨2,0x70685e151292ff90c2341a,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0x20dd71c091a78c10f727dc6,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x2939c7c6dfa02ee4a06bbc,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0xa09014cc7b39e409508eb0,0x1021010110001,[.raw 2 0x1f775fd 23 0x14370f35053305320a30052f041a040f020d1413013e02]⟩,⟨2,0x1ae92dbbb3d65f9913c7a2,0x1101111020,[.raw 2 0x3f5d57f 8 0x13d020304013a02]⟩,⟨2,0xeb81ef4b33e38a82f196a,0x1121111000,[.raw 2 0x3f5d57f 21 0xa3e053b05350531052f041906180a030a11013a02]⟩,⟨2,0x6e3b11ddbb13d1e17aa8c0,0x1012010001111,[.raw 2 0x1df7f55 8 0x130020304013102]⟩,⟨2,0x2dbfbf78f43048cbc80af4,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,0x8dd632cb404b0e7b4b5478,0x1021001010011,[.raw 2 0x1f7ddf5 33 0x132020c04053e2835143419330a310f2f0f2c0127081f041e10180610080f5f1b]⟩,⟨2,0x2a6b19b9851e29b30ddd3c,0x1001011211001,[.raw 2 0x1f75d7d 29 0x53805370a360a35053202190418021202110a0c0f15013d013a013406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16723.length) := [(0x128770acc5f32e6c7cda77e,3,38),(0x4110815e99cfdacc98c376,3,40),(0xa081d928b5aaa1dfd3e960,13,18),(0x45ad3374d1f12755e44df34,13,46),(0x1b378100e5c9b054b9face8,13,51),(0x1f4980221f97ffa75219b0c,14,56),(0x37a7cf4fd867bfb285a9f5c,15,36),(0x55cec3f5d0c661ff558588,16,17),(0x255bf685abdacb76e06a620,16,44),(0x1c852be259e117143c972f0,16,46),(0x58274c09e51739a45787468,16,54),(0x1f74c9e3082be7537c9a50c,16,58),(0x7d8f9bb54078a7bd82fbd2,16,60),(0xfc987ea55b94d2502775f0,17,56),(0x205e6f2c71a5cc8efdedd2,17,61),(0x185998edfcfe138882dce30,18,56),(0x9f70531c9be9211ea77014,21,24),(0x3c2825e8af8020765f7a0c,22,24),(0x18c80b9e0ad12eac2a12808,22,25),(0x258d76509687eb50505dc18,22,53),(0x8408eb1c2385a0726a2908,22,56),(0x3169ec8d267a1ce417b5a0,23,24),(0x33f754e6677e0c707e0be22,23,55),(0xd994a4d6badfa50cd83ff4,24,27),(0x2791594399ee7f802db1d0,24,28),(0x6275ae1a3db6044082492,24,38),(0x7f7b905fbbc4e92532027e,24,50),(0x1a7f47da248d5fe907e1826,24,59),(0x102cb44aad28c69c8d91a8,25,48),(0x3ebb2e09957ae581a387392,25,55),(0x1365365756fb4ab35f1f328,26,26),(0x127f171cdf259c0160964c,26,49),(0x1079a4c943a57ac26da69ec,26,53),(0x1e9fd420917b0c963248334,26,56),(0x21955dfd692c2a14a599b02,27,50),(0x1816c44d9f4eec076465334,27,53),(0x10718d923c34e0e811e0938,28,53),(0x2108ff3d0bf11e2ebcb4a84,29,31),(0x2d2c1e5bf11ff4c2fdfe08,29,33),(0xa00ed210b21eb54d42ed4c,29,44),(0x55305f4f21d58516e0ad82,29,47),(0x3f28042f2299cb97f541014,29,49),(0x1bca1f932ea5eb603454a8c,30,52),(0x162a5507a0d4149ed20a3b0,30,58),(0x640f9daeff4f38e337471aa,31,50),(0xa39c0f5fec9b0fe3cf9778,31,52),(0x1c865c10f1ac03102910fe2,31,53),(0x1b015c6692f8095475ecabc,32,36),(0x1536f57a17da2d3a3e82cf0,32,46),(0x133bbc701ef216e70fc0780,32,61),(0x3681002221c495264c4460,36,38),(0x1151a2adffb85dccedb313a,36,40),(0x835f1523c959ab5dd273c,36,42),(0x4e68222d008c36fe50cc02,38,46),(0x16522f133eb0de4f7946d3,38,51),(0x36d54f63840536dc2296b4,39,46),(0xc2e7a0d070b53ad0510e7,39,48),(0x19b6bdb92413b2d5588b06,39,52),(0x24b439ebbc7a4a0e326ab3,39,55),(0x38c5c4988f9b1917f806a7,39,58),(0x152e9b712efe8ac3258296,39,62),(0x37facba97fc4fe0e77970d,40,53),(0x1f2742db534d18a78384ef,41,58),(0x95197fe88a9691cbc2961,42,53),(0x1a66975e776223cf438085,42,61),(0x22c8087a3e772fa3c96cd3,42,62),(0x7e91f0e473d235f7bce94b,43,43),(0x4a6fc51d72f0c47e6adb260,44,61),(0x3364ed2a8f4fc0890920602,46,53),(0x199862ce578ebafb99ab7f7,46,61),(0x7be308659df8a5dcb59358a,50,56),(0x7a61a1ec27a56dd574dc5e3,59,59)]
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
theorem conclusion : AffineWireTree.Solves t16723 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16723

namespace W113Vega13.C00.N16724
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16724
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16724.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x927f0a5,0x11012000011,[.raw 2 0x3d77ff5 10 0x13b02012c020c020306]⟩,⟨2,0xc74fb22,0x21011000011,[.raw 2 0x3f75ff5 10 0x13b020134020c020406]⟩,⟨2,0x7a29aa5,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0xb99c9f,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x4a42de,0x1110010000211,[.raw 2 0x15f7ff5 12 0x13a0201370133012c040308]⟩,⟨2,0x6de7071,0x1110010001211,[.raw 2 0x15f7f75 12 0x1390201370133012c020308]⟩,⟨2,0x59c6275,0x1001010110002,[.raw 2 0x1f775ff 8 0x13e02013c020304]⟩,⟨2,0x51339fe,0x2110010000111,[.raw 2 0x35f7fd5 8 0x13a020137020304]⟩,⟨2,0x542e18,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13a020131020304]⟩,⟨2,0x1f71dfc,0x1110010000121,[.raw 2 0x15f7fdd 8 0x13a02013d020304]⟩,⟨2,0x21337b6,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,0x3b13af,0x110012001111,[.raw 2 0x35f7f55 10 0x1390136013106013702]⟩,⟨2,0x10b9cf7,0x110101001112,[.raw 2 0x35ddf57 8 0x13c020304013e02]⟩,⟨2,0x255b7c2,0x1120100110100,[.raw 2 0x17df5df 14 0x13a01370134020408013b020304]⟩,⟨2,0x37ce175,0x120110101100,[.raw 2 0x37d775f 25 0x53b053a05350a340531021f021e0418020f14130132020c04]⟩,⟨2,0x51898c,0x110101201100,[.raw 2 0x35ddf5f 29 0xa37193623340a2f0a2c01270a2304200612020e3715013e013d013906]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16724.length) := [(0x8a867,0,0),(0x114e40,0,1),(0x114ee0,0,2),(0x114e06,0,3),(0x114cad,0,4),(0x114b56,0,5),(0x114c5e,0,6),(0x115036,0,7),(0x114f38,0,8),(0x114f75,0,9),(0x1150f2,0,10),(0x114bae,0,11),(0x114467,0,12),(0x8a711,1,1),(0x114e36,1,2),(0x114e24,1,3),(0x114e53,1,4),(0x114e54,1,5),(0x114e46,1,6),(0x114e1e,1,7),(0x114e39,1,8),(0x114e3c,1,9),(0x114e3c,1,10),(0x114e3e,1,11),(0x114e31,1,12),(0x8a574,2,2),(0x114e6c,2,3),(0x115015,2,4),(0x114c7e,2,5),(0x115164,2,6),(0x114f0c,2,7),(0x114edf,2,8),(0x114fcc,2,9),(0x114aee,2,10),(0x1151be,2,11),(0x115539,2,12),(0x8a739,3,3),(0x114e33,3,4),(0x114e28,3,5),(0x114e2e,3,6),(0x114e48,3,7),(0x114e79,3,8),(0x114e38,3,9),(0x114e58,3,10),(0x114e62,3,11),(0x114e37,3,12),(0x1b3d52d0,3,30),(0x61fc5d,3,40),(0xeb881f7,3,54),(0x4003d5ee,3,56),(0x8a75a,4,4),(0x115047,4,5),(0x114c61,4,6),(0x1148f7,4,7),(0x114daa,4,8),(0x114d3d,4,9),(0x115127,4,10),(0x1151a3,4,11),(0x114bb8,4,12),(0x8adfb,5,5),(0x114c9a,5,6),(0x1146aa,5,7),(0x114870,5,8),(0x1146cf,5,9),(0x114e40,5,10),(0x1151e2,5,11),(0x115825,5,12),(0x8a6d3,6,6),(0x114fc6,6,7),(0x114f85,6,8),(0x114f6e,6,9),(0x114f38,6,10),(0x114b92,6,11),(0x114bcb,6,12),(0x8aa1c,7,7),(0x1152d0,7,8),(0x1150eb,7,9),(0x11514c,7,10),(0x11493c,7,11),(0x11425b,7,12),(0x8a85e,8,8),(0x115184,8,9),(0x114d0a,8,10),(0x114bd6,8,11),(0x114c36,8,12),(0x8a8e9,9,9),(0x114ec5,9,10),(0x114d4b,9,11),(0x114915,9,12),(0x8a4ec,10,10),(0x114dbc,10,11),(0x115445,10,12),(0x8a810,11,11),(0x11527b,11,12),(0x8a843,12,12),(0xb480f5b7,12,36),(0x81b77,12,39),(0x6c47aa08,12,44),(0x47a2b36a,12,54),(0x21d688fb,12,56),(0x449f66a5,13,36),(0x1e820144,13,46),(0x231a5994,13,57),(0x14e5542,13,61),(0xd6c9c00,14,58),(0x923073a,14,61),(0x1cd9fb6d,15,36),(0x3a921af3,16,36),(0x2ac96487,16,46),(0x983c186,16,52),(0xab95647,17,57),(0x6af7d4,17,58),(0xc0a6e4b,21,61),(0xc192b4a,23,57),(0x2dd3e3b,23,61),(0x33fde90,24,53),(0x1aaae97c,24,58),(0xb63f724,24,59),(0x2f13076f,24,61),(0x1ae1c3f,27,58),(0x9d93c89,27,61),(0x7f44f35,28,61),(0x9ea3957,29,58),(0x10762ca4,32,57),(0xfaf78d,32,61),(0x1703587,33,58),(0x7cae496,33,61),(0x21565d,34,36),(0x2725a213,34,54),(0x62b4fb61,36,47),(0xfe622e1e,36,50),(0xa1a03797,36,52),(0x36f20275,36,53),(0x8947048c,36,57),(0x1805292,38,57),(0x31e378d,39,50),(0x83952a4,44,50),(0x1adfa61e,44,52),(0x3015be09,44,61),(0x53cdfb9d,46,56),(0x31115726,47,61),(0x3223bcfe,48,54),(0x3ead21eb,50,53),(0x27bcbb4c,50,54),(0xd5af4445,50,56),(0xbd5e30b,50,61),(0x4e6c121a,51,53),(0x132e64e3,51,59),(0x57e8620c,52,53),(0x6f7eec8c,52,54),(0x93eba593,52,56),(0x1496189c,53,55),(0x2834d4f4,53,62),(0x1420ad3c,55,61),(0x3acc8b73,56,57),(0x1a4e29e1,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x65870f1,![1,0,-1,0,0,-3,3,-2,1,1,0,4,0]),(42366,![10,0,-7,0,-1,-30,27,-24,11,11,3,40,-4]),(0xc77b4,![3,0,-4,0,21,37,-15,-40,-21,-21,4,26,13]),(0x5c6ce,![40,0,-32,0,30,-8,10,21,-6,-6,-35,-6,33]),(0x4130c,![19,0,2,0,11,-36,-6,6,12,12,6,-1,-40]),(0xfcce4,![10,0,-40,0,-12,-9,23,12,11,11,-4,35,10]),(72425,![25,0,-26,0,-3,17,-6,40,-11,-11,-12,-36,-5]),(0xa32e0,![28,0,-10,0,-3,-40,8,21,12,23,-4,1,-36]),(0xc6067,![13,0,-25,0,17,-12,21,-23,5,-8,0,40,18]),(0x292a3f,![17,0,-27,0,10,6,6,40,-11,5,-33,-21,40])]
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
theorem conclusion : AffineWireTree.Solves t16724 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16724

namespace W113Vega13.C00.N16725
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16725
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16725.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x272a15790fc82099042b5230,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,0x1121ff8ccfb792752ea68a34,0x2110010000111,[.raw 2 0x35f7fd5 8 0x13a020137020304]⟩,⟨2,0x1477589b9aceaec37ef06dd6,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13a020131020304]⟩,⟨2,0x23f96b873ac95cc2d429dda,0x11012000011,[.raw 2 0x3d77ff5 10 0x13b02012c020c020306]⟩,⟨2,0x2a84817a5a9eacc69d6b148,0x110210000111,[.raw 2 0x35f7fd5 27 0x53c0f3a053405330531052e1424041f041d021814150137020304]⟩,⟨2,0x53313e932e55cac910a3a42a,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13c023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x32cfbdff91a619238abc31da,0x1001010121000,[.raw 2 0x1f7777f 22 0x13c02053a05325030552c03290a244021021d01aa11]⟩,⟨2,0x9f48be411ddbd343a0f07ce,0x11021000011,[.raw 2 0x3d7dff5 27 0x13b020a3c0f390a380535052f142c0a2402210a18021206102317]⟩,⟨2,0x22ed3c25151f4882ce34c7c4,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1370201380136013406]⟩,⟨2,0x84237be19094c7cc3e265c8,0x1001201110000,[.raw 2 0x1f7d5ff 21 0x13702053c0a390534052e0a24041f041d02180f11]⟩,⟨2,0xdf25dcc0c4af39c06035720,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0xba3d2b4f110b56f3215716c,0x1011010001211,[.raw 2 0x1d77f75 8 0x130020304012c02]⟩,⟨2,0xdacab97cff5ecb9b03d9a68,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0xb4618263eca21cb79d086c2,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12b02053c0f340532052c0221021d021a040f1411]⟩,⟨2,0xb33668ab397bf26ad2a52c0,0x1002101111000,[.raw 2 0x1fdd57f 12 0x13702030401380134013306]⟩,⟨2,0xb9ffe60f47121de1762cd2,0x10120001111,[.raw 2 0x3ddff55 35 0x13302240203062d3c053a14380a370a3505310f2f1e2c01270a230219080e020d371b]⟩,⟨2,0x6260c59a18a6838641951b9a,0x120101010001,[.raw 2 0x37dddfd 28 0x12f02373c373a0a370a361434373204270e20161a0e161214019117]⟩,⟨2,0xc0151541fd4e407e74c03e,0x1000120111100,[.raw 2 0x1fdf55f 27 0xa3c053a0536052c1e240220021a06180a0c1913013b0138013406]⟩,⟨2,0xb4792c784da971f20f79012,0x1000110121100,[.raw 2 0x1fd775f 27 0xa3c053a0536052c1e240220021a06180a0c191301380134013206]⟩,⟨2,0xd22164cd0ee8b11757fa16c,0x1001010121010,[.raw 2 0x1f77777 27 0x13c020104053a053605330530192f0a2c02210218021604111915]⟩,⟨2,0x211c2a18f76652e7d93f1be,0x20011001111,[.raw 2 0x3ff5f55 23 0x136020a3c053a0a370f340530041d0213020f020d0f13]⟩,⟨2,0xb5b82a6eb3a4bc2158454b2,0x100101110200,[.raw 2 0x37dd5ff 8 0x12c020130020304]⟩,⟨2,0x19067429ce448fcfcb9ef8d6,0x1001010210001,[.raw 2 0x1f77dfd 48 0x373c1e3a1e37053605350a30282f232e0a24041a06123c17053614340532052c01270a240a2306210419021214011e17]⟩,⟨2,0xaade482bbb08c4d05e47568,0x1020010101100,[.raw 2 0x1ff775f 30 0x13c013a0137013601340a012a01290128012701261421461d141a01af11]⟩,⟨2,0x39f12913c79a41c9f071779c,0x1010010201100,[.raw 2 0x1df7f5f 31 0x13c013a0137013601340a05350f310a2e0421041e061d041a02170a132813]⟩,⟨2,0x1025c1d8f8f6f752a81f0056,0x1010010201110,[.raw 2 0x1df7f57 29 0x13c013a01370136013402010c0531052f1e2e192c01280a1d0c123c0f]⟩,⟨2,0x6d17bab365a002802ffc3f0,0x110101021011,[.raw 2 0x35ddf75 14 0x12f0203020106013c0130012c06]⟩,⟨2,0x205bbd2095a8ac7ef34be9a,0x1010200111,[.raw 2 0x3f77fd5 31 0x12e02323c05350a340f32282f0227322428230c21062004130212640c3c1b]⟩,⟨2,0x60499b3b68e4f812be2c910,0x1120100110100,[.raw 2 0x17df5df 27 0x53c143a14370f340532052c0221021d021a040f1415013b020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16725.length) := [(0xb39adc6ccb685aa0e76730,1,39),(0x2f8eebbbaa0e821efd45970c,13,18),(0x3b9ef625a92763f477779408,14,14),(0x1670a93acefb1a001c831150,14,29),(0x2b8d45ceca9c91d9df2688f4,15,52),(0x151dfcea2202c475ea4dc84,16,17),(0x20de5d4a20af9a812f7020bc,16,26),(0x10b9887d85a77c6b0242d100,16,31),(0x1a5b54fb804ea73d40ca3794,16,33),(0x29878524ac21326bd4da7498,17,19),(0x2d1fb59ccb3071af7ab4bbc,17,39),(0x9e41c59923ff889c5485a1fc,17,44),(0x54c813dc2d6c7b1574fdf628,18,25),(0xe1c93d6497541e27aaa3498,18,58),(0x266a4e9ecb428676255e6994,19,19),(0xa26cb534bc6ba88fcb89984,20,25),(0x4f8f33c7a8f0b5b777a6c6c6,20,44),(0x157c2b1f2af4a47c3942a536,22,53),(0x352108d1453abaeeba7760a,22,58),(0x56f5c5351f8c46eb7520824,23,60),(0x50c7fff55a470d99183634cc,24,25),(0x404c096c75e38f4c5fb476,24,39),(0x4d6c417fdaa00b484b2d091c,24,60),(0xa5000a25e774a2fc861014c,25,26),(0x1c30e747593365fdb834706e,25,48),(0xcd9b14b41cea6de81813ecee,26,58),(0x59f90202015fe557cfecd708,26,60),(0x1e1d65ed7162c86025c74c90,27,58),(0x1f3cf72c3c93f983966bf0fe,27,59),(0x4f086a442ae05ac5b17f3770,29,44),(0x702cf9a1c83c6da052ab28c,29,45),(0x5328610abfaaee582572931e,29,49),(0x573ca3a23ec4f4322f84a3f4,30,54),(0x157c2b1f2af4a47c3942a536,31,53),(0x3adce51ec4906ff32f9bc2,33,39),(0x484e687f9eff2a857403d554,36,39),(0x10818b8d98bff9f1003fa0cc,36,40),(0x12f4aa8a84bb89e4ae204a6,36,42),(0x3ffa1cf0865f96bdc898b8a,38,46),(0xe04d3f68bc987088d69d8af,38,52),(0x11274306225bbb78bafcdd4,39,39),(0xe323445c4d2876ed4381bd6,39,46),(0x167b09d0816e52336637d42a,39,48),(0xa3e3677ab803c67241418d,39,55),(0x2d35d0e574b1af1368a57fc,39,58),(0x906cf6885f3d8f8230920f8,40,52),(0x7dd3c24168dd14b58c671a0,40,54),(0x855105058c55614ad595f3a,40,57),(0x136a2a83f31bdbd8cece2f8,40,58),(0x1090a92f88c0a1d24dc24069,40,60),(0x34b3c78cb55840868ef425f,41,46),(0x11aa393e5c3b283ac95f7ed,41,50),(0x91b2318863c8e307cfb21d,41,51),(0x1eb9301e0a05b3674aac0ae,41,54),(0xf5e08c22dc968a4f90be43e,42,46),(0x82fa920ef52e41bc3bd40af,42,51),(0x90d136d09a5ac70098ccfce,42,52),(0xd3e1bcfb26ee7b5af132753,42,58),(0x6be4e4e3bb5bfc9469afb2e,42,59),(0x23a40b9ef56c849b36edfcb8,42,60),(0x181e7f0bbebffe433ac0943a,46,46),(0x3e861d8f1af8e0cbd7ed0e37,51,53),(0xe5b8a07e0942f724eefd4ab7,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t16725 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16725

namespace W113Vega13.C00.N16727
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16727
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16727.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x4259f,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,0x19eea,0x1100100111200,[.raw 2 0x17df57f 23 0x13b021e373c36233319320531192e01260a1b0c0e7313]⟩,⟨2,90118,0x2100100111100,[.raw 2 0x37df55f 6 0x13b02012b02]⟩,⟨2,60472,0x2110010000111,[.raw 2 0x35f7fd5 8 0x13a020137020304]⟩,⟨2,42891,0x2110010001111,[.raw 2 0x35f7f55 6 0x13902013702]⟩,⟨2,0x1d3e1,0x1020110101100,[.raw 2 0x1fd775f 33 0x53c0a3b053a0f370f360a350f3405320f2b0a2408180210191901380134013206]⟩,⟨2,22901,0x1110010001211,[.raw 2 0x15f7f75 14 0x13902013b01370136013301310a]⟩,⟨2,17163,0x1001102111000,[.raw 2 0x1f5f57f 8 0x137020304012d02]⟩,⟨2,3790,0x1001210101110,[.raw 2 0x1f77757 12 0x13c0137012e040308012f02]⟩,⟨2,0x2d6d6,0x110201010001,[.raw 2 0x35fddfd 12 0x12f02013c0137012e040308]⟩,⟨2,19082,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,24936,0x1001011210001,[.raw 2 0x1f75dfd 18 0x13b013802370136013501330c0134020104]⟩,⟨2,9906,0x1021011010011,[.raw 2 0x1f75df5 19 0x5320a2b022102190218020f020d0f0f013402]⟩,⟨2,24899,0x1201011010011,[.raw 2 0x1f75df5 6 0x13802013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16727.length) := [(5390,0,0),(9206,0,1),(9658,0,2),(9251,0,3),(10743,0,4),(9224,0,5),(9292,0,6),(9109,0,7),(9267,0,8),(9219,0,9),(9202,0,10),(9837,0,11),(9118,0,12),(4805,1,1),(9976,1,2),(0x2a3b74,1,3),(9097,1,4),(9745,1,5),(9752,1,6),(9645,1,7),(9717,1,8),(9575,1,9),(9779,1,10),(10041,1,11),(9655,1,12),(42902,1,17),(0xbc0bf,1,18),(0x11a62a,1,24),(0x9a9d5,1,29),(0x3fd8c,1,46),(0x11cccd,1,50),(0x76ce9,1,51),(0x52d4d8,1,55),(0x22b080,1,59),(4838,2,2),(9739,2,3),(9737,2,4),(9300,2,5),(9880,2,6),(9863,2,7),(9973,2,8),(9963,2,9),(9134,2,10),(10075,2,11),(9164,2,12),(4879,3,3),(9286,3,4),(9732,3,5),(9733,3,6),(9739,3,7),(9740,3,8),(9747,3,9),(9737,3,10),(9722,3,11),(9758,3,12),(0x1d2392,3,16),(0x77b53,3,33),(0x9343c,3,44),(0x1b9696,3,45),(0x22428f,3,46),(0x1f319f,3,52),(0xd90c2,3,60),(5337,4,4),(9311,4,5),(9261,4,6),(9034,4,7),(9142,4,8),(9132,4,9),(9369,4,10),(9948,4,11),(9237,4,12),(4972,5,5),(9622,5,6),(9889,5,7),(9763,5,8),(9741,5,9),(9928,5,10),(8911,5,11),(10072,5,12),(4851,6,6),(9937,6,7),(9961,6,8),(9617,6,9),(9512,6,10),(9959,6,11),(9502,6,12),(4530,7,7),(9040,7,8),(9872,7,9),(10305,7,10),(9944,7,11),(10161,7,12),(4453,8,8),(10006,8,9),(10187,8,10),(10162,8,11),(10093,8,12),(4718,9,9),(9631,9,10),(9934,9,11),(9497,9,12),(4849,10,10),(8645,10,11),(9920,10,12),(5468,11,11),(8557,11,12),(0x17d9bb,11,50),(0x3e3805,11,60),(4995,12,12),(0x7b04a,16,54),(0xb0c7b,18,53),(0x4c1cd,24,46),(0x55aee,24,54),(0x1c754,25,46),(0x20128,25,58),(0x44b15,26,53),(5982,31,49),(0x183845,31,50),(0x32d4e,31,54),(0x250cc5,35,46),(0xf286e,35,60),(0x2a10db,36,36),(0x1070cb,36,44),(0x1d2b33,36,49),(0x309c2d,36,53),(0x20b37,36,54),(0x117567,36,56),(158,39,39),(65456,39,54),(14388,43,59),(0x32d24,44,54),(0x16f1c1,46,49),(0x1095df,46,50),(0x79acb,46,53),(0x1f0c35,46,54),(0x6d86b,46,55),(0x3cce70,46,60),(0x1f31a,47,53),(0x9b610,49,51),(0x294d33,49,52),(0x136cea,49,57),(40209,49,58),(0x8ea5b,50,53),(0x45e43,50,56),(0x2fbcb,50,57),(0xc5968,50,58),(0x1acb6c,51,53),(0x10fe33,51,60),(0x2c016,52,52),(0x145283,52,60),(0x10fbf4,53,54),(58505,53,56),(0xb127f,53,57),(0x59659,53,58),(0x8c517,53,59),(44534,54,54),(68563,54,56),(0x1edc1d,54,58),(0x2d716,54,59),(0x12de36,54,60),(0xe3c6b,57,59),(0xd9d21,57,60),(0x17a83f,59,60),(0x180379,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(3707,![10,4,17,0,9,-17,7,-5,2,4,-19,40,-24]),(218,![10,8,-20,0,19,-8,-8,37,40,-6,-30,-26,-23]),(855,![26,30,-33,0,35,-15,18,-20,-31,40,-4,-17,5])]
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
theorem conclusion : AffineWireTree.Solves t16727 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16727

namespace W113Vega13.C00.N16730
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16730
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16730.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,52864,0x11011020011,[.raw 2 0x3d75ff5 8 0x132020704013b02]⟩,⟨2,58051,0x2100100111100,[.raw 2 0x37df55f 6 0x13b02012b02]⟩,⟨2,96239,0x1100100111200,[.raw 2 0x17df57f 34 0x13b02323c553701c83601eb334132322c022702262e1b141906180615280e03d11b]⟩,⟨2,0x1b5a4,0x110110201110,[.raw 2 0x35d7f57 25 0x535053305310221021e021804100a010f11013c013a013706]⟩,⟨2,29845,0x110011000211,[.raw 2 0x35f5ff5 12 0x12d02013b01370133020308]⟩,⟨2,33906,0x2110010000111,[.raw 2 0x35f7fd5 8 0x13a020137020304]⟩,⟨2,75265,0x1020110101110,[.raw 2 0x1fd7757 23 0x537053605320a240218021606100f0f013e0134013206]⟩,⟨2,75705,0x1001100111200,[.raw 2 0x1f5f57f 12 0x13b01370133020308012d02]⟩,⟨2,0x202a5,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,45637,0x1001001210001,[.raw 2 0x1f7ddfd 25 0x13c013a0137060535053305310221021e021804100a010f11]⟩,⟨2,62585,0x1001001210011,[.raw 2 0x1f7ddf5 37 0x13c013a0137020108053d2835143419330a310f2f0f2c0127081f041e10180810060f5f1b]⟩,⟨2,2690,0x110012001111,[.raw 2 0x35f7f55 10 0x1390136013106013702]⟩,⟨2,0x2547f,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,14960,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,47962,0x121001010001,[.raw 2 0x377ddfd 23 0x13e01340132060537053605320a240218021606100f0f]⟩,⟨2,7801,0x1201011010011,[.raw 2 0x1f75df5 6 0x13802013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16730.length) := [(1210,0,0),(1446,0,1),(1229,0,2),(2003,0,3),(1968,0,4),(2188,0,5),(2408,0,6),(1798,0,7),(1702,0,8),(1939,0,9),(2055,0,10),(1920,0,11),(2145,0,12),(906,1,1),(2465,1,2),(1751,1,3),(1480,1,4),(2130,1,5),(1262,1,6),(2418,1,7),(1306,1,8),(2861,1,9),(2449,1,10),(2122,1,11),(1575,1,12),(0x1b9a5,1,39),(0x57d1c,1,53),(0x74346,1,54),(0x2111b9,1,58),(0x11c319,1,59),(0x9181d,1,62),(1551,2,2),(1846,2,3),(1889,2,4),(1867,2,5),(1037,2,6),(2445,2,7),(2429,2,8),(1964,2,9),(2046,2,10),(1855,2,11),(1786,2,12),(953,3,3),(1743,3,4),(2098,3,5),(2043,3,6),(1999,3,7),(1638,3,8),(2230,3,9),(2144,3,10),(2083,3,11),(1902,3,12),(0xdc677,3,35),(0x26dca,3,44),(0x6c9668,3,50),(0x4fc884,3,53),(0x1aa44,3,54),(0x3c3910,3,55),(0x5d6356,3,59),(904,3,60),(0x26c506,3,61),(0xfd863,3,62),(896,4,4),(1964,4,5),(1670,4,6),(2120,4,7),(1500,4,8),(2489,4,9),(2321,4,10),(2308,4,11),(1679,4,12),(1080,5,5),(2502,5,6),(1736,5,7),(1954,5,8),(1751,5,9),(1731,5,10),(1796,5,11),(2205,5,12),(1052,6,6),(2236,6,7),(1260,6,8),(2101,6,9),(2263,6,10),(1612,6,11),(2261,6,12),(798,7,7),(2368,7,8),(1913,7,9),(1781,7,10),(2200,7,11),(1903,7,12),(762,8,8),(2459,8,9),(2481,8,10),(2572,8,11),(1471,8,12),(887,9,9),(1698,9,10),(1625,9,11),(2214,9,12),(823,10,10),(2111,10,11),(2058,10,12),(888,11,11),(2111,11,12),(975,12,12),(1242,17,53),(0x23379,24,46),(14551,24,58),(0x5dc73,29,50),(0x191d4,29,52),(24383,31,53),(12242,33,53),(0xcc2a0,35,51),(0xb5360,36,47),(0x1af450,36,49),(0x3df0c3,36,50),(0x28d054,36,52),(0x225459,36,53),(0x14bb9e,36,54),(0xa7cea,36,60),(0x1c4c41,36,61),(0x666a2,36,62),(33453,39,50),(55935,39,51),(40996,39,52),(24638,39,53),(63786,39,54),(4979,39,58),(24493,39,59),(0x621cc,43,50),(0x982fc,43,54),(0x32409,43,60),(0x1e16f1,46,50),(0x252c5,46,53),(0xb13dc,46,54),(0xa28dd,46,59),(0x2264d,46,62),(0x2a062,48,53),(0xa5e8c,49,52),(0xe50a5,50,62),(0x19d4c5,51,53),(0x2be57,51,54),(0xe869e,51,61),(1176,52,52),(0x1a251,52,58),(0x518a6,52,61),(0x6bac9,52,62),(0x2b5ac,53,54),(0x89563,53,59),(0x7d9ea,54,56),(0xc4a96,54,57),(4013,57,59),(0x18b97,57,61),(0x2df0c,60,60),(0xc1e82,60,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(478,![8,7,12,0,3,-16,17,-11,3,3,-18,40,-14]),(2400,![1,-3,1,0,-18,32,4,9,-16,-9,-8,-40,21]),(406,![26,-40,-22,0,1,4,14,-10,4,-26,-1,12,4]),(250,![7,40,-6,16,30,-11,23,-15,40,-31,-24,-19,19]),(81172,![2,1,3,-1,-1,-2,-4,4,-1,-4,0,3,4]),(1578,![4,0,-13,4,-4,16,-27,40,-4,-7,-4,-30,15]),(758,![20,-3,-40,8,4,7,30,-10,-15,4,-2,-10,12]),(30650,![1,0,0,-4,3,1,1,-1,4,-2,-4,-3,-2]),(14442,![0,2,2,-1,2,2,-1,-1,-3,1,-4,2,3])]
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
theorem conclusion : AffineWireTree.Solves t16730 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16730

namespace W113Vega13.C00.N16731
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16731
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16731.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xa55d0e177b34dec886,0x11011020011,[.raw 2 0x3d75ff5 8 0x132020704013b02]⟩,⟨2,0x734fb72ecb16b8d868,0x110110200110,[.raw 2 0x35d7fd7 14 0x13e013a0131020708013c020c04]⟩,⟨2,0x8728ccaa7811d395c4,0x110110201110,[.raw 2 0x35d7f57 27 0x53e05380535053305310221021e021804100f13013c013a013706]⟩,⟨2,0xd79c64b2c3986cfa50,0x1100100111200,[.raw 2 0x17df57f 34 0x13b02323c553701c83601eb334132322c022702262e1b141906180615280e03d11b]⟩,⟨2,0x8647e7926c9ff21fb4,0x2100100111100,[.raw 2 0x37df55f 6 0x13b02012b02]⟩,⟨2,0x4a1b35abae3bad7732,0x110011000211,[.raw 2 0x35f5ff5 12 0x12d02013b01370133020308]⟩,⟨2,0x3231c3ca05267bcbc8,0x110011001211,[.raw 2 0x35f5f75 14 0x1390136013106013b0137013306]⟩,⟨2,0xc334f685f6e52b2048,0x1020110101100,[.raw 2 0x1fd775f 33 0x53e053d0a3a0f370a360a350a340a2b0a24081802100a0c191901390132013106]⟩,⟨2,0xfa6d48ad27fb3dbff,0x1001100111200,[.raw 2 0x1f5f57f 12 0x13b01370133020308012d02]⟩,⟨2,0x87cc76c00046cfe41c,0x120101010001,[.raw 2 0x37dddfd 27 0x12f02053e053b053a0a390535143201270a230219081802161917]⟩,⟨2,0xa563d918502f5b9999,0x1001100110200,[.raw 2 0x1f5f5ff 14 0x13b013701330601390136013106]⟩,⟨2,0x55b49e8e778fa4552b,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x1204e91c2eb86ab73b,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x413e4c329443446a3c,0x110110201100,[.raw 2 0x35d7f5f 39 0x53d2835143419330a310f2f0f2c0127081f041e10180810060f5f1b013e013c013a013801370a]⟩,⟨2,0x117a3e2b99493d96825,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,0x3ea3584acecd247a25,0x110012001111,[.raw 2 0x35f7f55 10 0x1390136013106013702]⟩,⟨2,0x6e034a6c22ef691bec,0x121001010011,[.raw 2 0x377ddf5 33 0x1390132013106053e053d0a3a0f370a360a350a340a2b0a24081802100a0c1919]⟩,⟨2,0x785eadb849e78b8d0,0x110110001112,[.raw 2 0x35d7f57 18 0x13901330131022402030a013c013a013706]⟩,⟨2,0xa529c74a596987cfaa,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16731.length) := [(0x171070f40fe4e1a8004,1,31),(0x295a171624adf043ea4,1,46),(0x8f357151ca92853920,3,13),(0x39b482fa3736269d4c8,3,29),(0x42c15378b036d0e17bc,3,32),(0x987b0478b9ec25d62c,3,53),(0xc55f4dc46c94e5eaa74,3,60),(0x17e6f4e5b6351cb3aca,13,51),(0x27f7ad37f563c2af80a,16,51),(0x17962ac1ed7d4819abc,16,58),(0x431a7f16cd3d548906,16,62),(0xfe5c1f1364d3a08262,19,54),(0xf0c2730b8407940c88,23,53),(0x5b94fe22b27dbca0d0,24,24),(0xce45692718ede9dbbc,24,25),(0x13f8a9aec24f8cd8eac,24,50),(0x3261ad22faf32e0b88a,24,53),(0x159ead9e6e596b07f3e,24,58),(0x3277b7a0299d7213de0,24,62),(0x6a04764bebec180c708,25,36),(0x59c9b84a54182d502a2,25,43),(0x35edbfd57cf946274c8,25,60),(0x19c1b6b4d2624d3eb48,27,62),(0x6d2551bbf1227656ac,29,29),(0x32e801947403656c2d6,29,49),(0x9a2af20e059adfc4aa,29,51),(0x3a910139aea85e311c6,29,56),(0x1d63fddae59f21caf62,29,61),(0x1e7e924fc2d27390f42,30,58),(0x97eab495a477b4da,30,62),(0x63d7be244f082d588c,31,45),(0xc181dd7ed04793628e,31,49),(0x9c6639b00231845722,31,50),(0xcbd07c96c819cd8d2c,31,53),(0x152c66b7a1364a68ac,31,58),(0x3c5620069990670222a,31,61),(0x32f11bde7f51e22d13c,31,62),(0x5ea2922fd7373dc63ae,36,44),(0x153c72a4da87793d43e,36,47),(0x18df428e547fcfc49ae8,36,50),(0x1077096cfa37a407ef94,36,53),(0x6d0635fab7edf195818,36,54),(0xc754130f68df26867b6,36,59),(0x13ba6a32db0bde81c,39,39),(0xeb2c0cfdbc9426cf,39,46),(0x623bca58c300228ab,39,50),(0x32f8817ced77084ecf,39,54),(0x4354d212686f5caa95,39,58),(0x34f6bdef0fb97666ae,39,60),(0x66c182675e20f3b9a0,39,62),(0x59d2be1b9648a720bf,41,62),(0x2de99e2945c74b4e70f,43,53),(0xc17220a36a563479cc9,43,54),(0x3e97ac2443a4a5d2e09,44,46),(0x6d15f14e1e3b2458463,46,54),(0x6f834fc83db0969da6e,46,56),(0x392fa16c56dbf63acb5,47,53),(0x2717d94f07946f291cc,49,51),(0xe83964c9fa7acdff49,50,53),(0x5f90418a5a4b83e4db0,51,51),(0x5e791d898884b643ae3,51,53),(0x2904af898bbec959ffe,51,56),(0x1e93337383bedb6ede0,51,62),(0x1575b85c36f08590d34,52,56),(0xc170ad629bc0023a7a,53,53),(0x2b4fe194576f7ea2126,53,54),(0x44cb203fb53d8cf15f6,53,57),(0x3f75db48742f8c1b347,53,62),(0x78b5a306e9b46575612,54,58),(0xa9f9c221c5111237da5,56,57),(0x2285b72428a5e34aca1,57,61),(0x225e37ff0fd1f8ff63b,59,59),(0xfb42343f8b11e5ad3c,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t16731 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16731

namespace W113Vega13.C00.N16732
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16732
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16732.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1665626bb3426b1499f6f2,0x11011020011,[.raw 2 0x3d75ff5 8 0x132020704013b02]⟩,⟨2,0x1a35f9e15b40044f9de30,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013b02]⟩,⟨2,0x274a9b267ba4e593e63ff0,0x2100100111100,[.raw 2 0x37df55f 6 0x13b02012b02]⟩,⟨2,0x814dbb22d9fe8417f50c8,0x1100100121100,[.raw 2 0x17df75f 8 0x13b020132020704]⟩,⟨2,0x18b86a08e178b48fcff70a,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12b020a3b0535053305320420021d021802100f11]⟩,⟨2,0x1717913adf5bfde1f90ede,0x11011000211,[.raw 2 0x3d75ff5 34 0x323c553701c83601eb334132322c022702262e1b141906180615280e03d11b013b02]⟩,⟨2,0x1fa56ead15a32a67f42786,0x110110201110,[.raw 2 0x35d7f57 25 0x53b05350533041e021d021802100a010f11013c013a013706]⟩,⟨2,0x733d5e87b72dc6dea96cc,0x120100111100,[.raw 2 0x37df55f 21 0xa3b0535053305320420021d021802100f11012b02]⟩,⟨2,0xaa60614bca57b18ea5154,0x110101010002,[.raw 2 0x35dddff 33 0x12f0201aa3d193c323932361934193301271421081f121a14180816261101be1b]⟩,⟨2,0x1c615fcf655a7234fb2b44,0x110101011002,[.raw 2 0x35ddd7f 28 0x12f0203043c3d1e3b1e3a1e371e361e303c2e012a0a1a0c11019115]⟩,⟨2,0x1cd6438a981d31c0e95dce,0x1001100110200,[.raw 2 0x1f5f5ff 14 0x13b013701330601390136013106]⟩,⟨2,0x35dfc93078e6136af622,0x2110010000111,[.raw 2 0x35f7fd5 8 0x13a020137020304]⟩,⟨2,0x8868bf1f78e0c62026b9a,0x1110010001211,[.raw 2 0x15f7f75 12 0x1390201370133012c020308]⟩,⟨2,0x88d67e09e8a7c1bc2785e,0x110011001211,[.raw 2 0x35f5f75 14 0x1390136013106013b0137013306]⟩,⟨2,0x172a160ebfb4d3716e993a,0x1001010101112,[.raw 2 0x1f77757 33 0x1aa3d193c323932361934193301271421081f121a14180816261101be1b012f02]⟩,⟨2,0x259ce3f9eae12e284880,0x1120110100100,[.raw 2 0x17d77df 35 0x1963a7d374b3519343233322f322c012a0227022632241e181e1001c81b0132020304]⟩,⟨2,0x1acfbbbcdd8533ede3442c,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,0xf9991e761cca20dfc45e,0x1001010100112,[.raw 2 0x1f777d7 28 0x3c3d1e3b1e3a1e371e361e303c2e012a0a1a0c11019115012f020304]⟩,⟨2,0x468ad107b6ea2d457f9fc,0x1021001010011,[.raw 2 0x1f7ddf5 12 0x13901370132060134020704]⟩,⟨2,0x9611270864973e7a9f366,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,0x1ab8c088a3b387d20e5586,0x1201011010011,[.raw 2 0x1f75df5 6 0x13802013402]⟩,⟨2,0xa144f7651013ee7cc16fa,0x1101012010011,[.raw 2 0x1777df5 10 0x1380201370136013406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16732.length) := [(0xbe3a65abbebc3f2ff0084,1,31),(0x67c74abbcaf167aede2db4,1,33),(0x1bb22f2428f2765a2a9a60,3,30),(0x2fcf9f97125ba06354f4ba,3,40),(0x682d8a0f5a9a698cbd310,3,41),(0x25ce87cd6cafe8ef6031c0,13,24),(0x1e64e464f9e44163dac81c,13,51),(0x6a5bdaec4a503dbd39fb16,14,61),(0x995d838790f2e304cfc124,15,36),(0x22aff735a12b80fee81502,16,51),(0x72f0b10a275b520342d83e,17,44),(0x8ccd7b7ddf5e0651aeac2,18,49),(0x9ed96ee6f26530e7cf02e,18,56),(0x16dc90cdf4caf95f73386c,19,54),(0x98a5022ed951ba18871ba,20,56),(0x972dae8b2ea779b89329f0,21,54),(0x42c28655bc8ed0786ce952,23,50),(0x285c74b09c248eb6883fd0,24,24),(0x9b74e19fdd6da960406c,24,39),(0x3eb5d694c1fef4ef672280,24,53),(0xa952eba0119dfde344a2a,24,58),(0xc20ee7e04f4fe080df0ea,24,61),(0x4541d105b8631705d93a10,25,50),(0xbf7d2475e0e597cc06f3d6,25,61),(0x760e197802f1ffd94bcccc,26,61),(0x264c2f41dcf7a506e47808,28,36),(0x82382c5ed8322f4fed87ac,29,36),(0x65c1dc617e46fd7902688,29,47),(0x46644170195a7c4ecad268,29,49),(0x622ebf29882fe61155a5a4,29,56),(0x676307768aba1a2cbc6294,30,36),(0x9db41dbc8aebe1d08a6bd2,30,51),(0xc9024f3a826c61731d47d2,30,52),(0xfc167ecc8849799df0f90,31,50),(0xc5f7c4eed7e23cd36a356,31,53),(0x324f081abe5bcf173878a,33,44),(0x363cdc84b7ffeee7f2986c,33,49),(0x2162b4ce253aaded31f6ee,33,54),(0x24122985b9d5279d991dc4,33,56),(0x12fd1cd01bebf2aaa6a800,36,41),(0x159e1785987b02a6a431a18,36,53),(0x68cea2e65cace28295d3b,38,50),(0x1ecdf9f446527b0a38b285,38,61),(0x822106628761ab7cd953,39,39),(0x31b55d9b466fb21960665,39,44),(0x1382e4bd376086af7193ce,39,50),(0x9b7340ada43de7b472c5,39,51),(0xb4c92c8bf1c45cfe5348d,39,54),(0xda98e8617e78cbfb1fec9,39,56),(0x3e88e7d9ba92821b14e1,39,58),(0x142796c429d80b633e6da7,39,59),(0x277408967d232fbe8e5de,39,61),(0x852e5270bef37f3b66ded,40,50),(0x6cbe1eeec93c220d5b821,41,51),(0x81b0b906b4aaa68db97fb,42,50),(0x6b776d698d50e7ef8ab74,42,61),(0x688b3a9d4a2406374afb8d,43,50),(0x3f59d540ea9e0f4300e233,46,61),(0x3224df45c86b226f060db0,47,53),(0x8ecad8e7ef3009d918fd2c,48,56),(0x13e474c2126189f2fd8350,49,55),(0x4cb61fde69532a7c8c47c2,51,58),(0xb08f7b6d9bef1b4a0f18,53,57),(0x7c3383a0832bfd86cd570b,55,55),(0x476affd6e1c6676e11640b,55,60),(0x969f67acc1ec802d59f3b6,56,57),(0x14bd885c505792eb4d61b0,56,59),(0x5b2cfbc74024b151888bf2,57,57),(0xb1f7518ecc6c9adad927e4,59,59),(0x1bbc67973986fbf8974cb8,60,60)]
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
theorem conclusion : AffineWireTree.Solves t16732 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16732

namespace W113Vega13.C00.N16734
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16734
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16734.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x47f5f18d0ee73ce63710,0x110210001111,[.raw 2 0x35f7f55 23 0x53b0a390534052e0a24021f041d04180a030f13013702]⟩,⟨2,0x4860acb936817922a62a,0x1120010001111,[.raw 2 0x17f7f55 33 0x13902463b323a01aa37193546344b337832192f0329012628201c18141401f51b]⟩,⟨2,0x1ccf5e85848dd28fbe34e,0x1110010001211,[.raw 2 0x15f7f75 25 0x139020a3a193705361933052e142c02210220021804112815]⟩,⟨2,0x163a009e3ee1cc891e31a,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,0x2b945576b74865859e24e,0x110021000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x3c3ed0721846706f108d2,0x110012000011,[.raw 2 0x35f7ff5 17 0x13b020a37053602210218021604110f0d]⟩,⟨2,0x2f048a1400b75ccb8b5bc,0x21011000011,[.raw 2 0x3f75ff5 17 0x13b013a0133012b02090134020c020406]⟩,⟨2,0x2d9695c24a537af42434e,0x20110101100,[.raw 2 0x3fd775f 29 0xa3b0a370a3605350f34053305320a240818021014150132020c020b06]⟩,⟨2,0x12f691510014a4d6c984e,0x1020110101100,[.raw 2 0x1fd775f 29 0xa3b0a370a3605350f34053205300a24081802101e0c14170132020b04]⟩,⟨2,0x9cdff5f817aab359be40,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0x45d4cc12c31185ef05004,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0xa99f35cbd3a6b3830a90,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x137d40092fb9942aa3154,0x1101110200,[.raw 2 0x3f5d5ff 25 0xa3a193705361933052e142c02210220021804112815013902]⟩,⟨2,0x611118b86b2f34535e08,0x1001201110000,[.raw 2 0x1f7d5ff 23 0x13702053b0a390534052e0a24021f041d04180a030f13]⟩,⟨2,0x6b0241a6e33cc2631be4,0x1001102110000,[.raw 2 0x1f5f5ff 30 0x137027d3b1e393c36193505341e33012716210c1a0c1824110a03019619]⟩,⟨2,0x196652b95f91cba0285cc,0x1121001010011,[.raw 2 0x177ddf5 29 0x132020c020b060a3b0a370a3605350f34053305320a24081802101415]⟩,⟨2,0x540a7374c94aff25bcb4,0x110010200101,[.raw 2 0x35f7fdd 14 0x1350130012c06013a020c020106]⟩,⟨2,0x866a14cba6eee822d996,0x1110101210000,[.raw 2 0x15dddff 16 0x13b01370134020c02040a012e020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16734.length) := [(0x912004bce881ea6764db4,1,17),(0x6d753ac117b1a6a026b8,1,38),(0x116e2533287d3c111d370,3,40),(0x12ae7201fcb9660c3e096,3,41),(0x145e549c1c3b83e827d7c,13,46),(0xae846fba6cb615dd0c54e,13,57),(0x12af7c43263f051723c370,15,36),(0x78164cfa60cd85af5cf10,15,46),(0xdcd6a6f183e61cf4bcd8,16,18),(0x6c223ae5ec833a24bfaf4,16,36),(0x379b8f5ee5b11c0bce25a,16,46),(0x7d6e9f6307d26b175425e,16,54),(0x1909a4c014340ac1f3ea4,17,17),(0x2df56bcff646ac6c601a0,17,19),(0x114adea69d92e14976b6,17,39),(0x1412c01b28292c1fed8d4,17,50),(0x4af782d9e758e1091ff4,18,19),(0x2f35cc0ca2d4ef049188,18,29),(0x29b0cca504e5b967c6d16,18,50),(0x31535a3494df13f8edc9a,18,57),(0x841cf915ae21ee5c17dc,18,59),(0xa674d1b7348848e7f76c,19,19),(0x20a832c55b765a4878bc,19,33),(0x34087d1e5cfba28ae560,20,24),(0x1e47550d9a0250068df8,22,46),(0x17cbbe959213fa632158,23,36),(0xbc5f557b39d65b66460e6,23,50),(0x48633048e4a2931c1c10,24,50),(0x3fb6b280301aadad69a9a,24,51),(0x1fbf1d9f31abbdc63cf62,24,52),(0x5ade1249d09d57497eb50,25,46),(0x136aff5ebba9a7a75509c,25,51),(0xeace63c6bccf054a363c,26,26),(0x3f26b436228feeffc894c,26,46),(0x176340bed8e34710de3b8,26,51),(0x3f8a6467e138f11f71032,26,57),(0x3cdca725e894493337ffc,26,59),(0x1054bbc9cc4263ac7e6b44,27,50),(0x17ffa96a28518a100de,27,52),(0xe01df186800deca6cb402,27,59),(0x4de99bf88aafd609cbc6,28,52),(0x12ecfd1f116d0c422f604,29,29),(0x28ef49a573d7b5ecd0710,29,44),(0x3c4b6907de97e36994834,29,49),(0x432975baa8935697b21a8,30,46),(0x30844c904de8b21f66492,30,52),(0x796fdd391e9bb5c50e1c0,31,52),(0x1caf1a5b2bfcb267af144,32,58),(0x233aa40981e382aee7a94,33,33),(0x31ae67349033485074cac,33,44),(0x281c26e3b66ea3feb08c2,33,52),(0x3461aad942adf071a63bc,33,57),(0xb9fdcb5d7470ac36d45e,36,40),(0x279c0814587ebb1192874,36,41),(0x62a7699aae06d0ba70d5,38,46),(0x4397d8046daa5065e5,38,50),(0x186f7c9363c533d160ca,38,52),(0x15fd5d1c0d30b82cf768,39,44),(0x162b1c6f3b31ed891024,39,48),(0x139f15362369df665ddb3,39,50),(0x145c828d6c0455c6336c,39,51),(0x8e178b196bb35912be6f,39,52),(0x1cb9cef64be66554ab31,39,54),(0x3f4eb801cc5d7a33a9a5,39,55),(0x28b55fbad605a080ef4d,40,58),(0x6d58f173f7ff944e60eb,41,46),(0x4e32953c42c64ae62cd,41,58),(0xd0c16cab86dbe190a8ac,42,52),(0x5bc1c756bb9ba2792704,42,55),(0xed697b2e5b8a6a80b62b,42,57),(0x850519b5190244e30206b,46,51),(0x2184f1c6f472e4190400b,46,53),(0x10510a082ad4053525aad8,50,56),(0x97ec036994c87aa515310,53,53)]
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
theorem conclusion : AffineWireTree.Solves t16734 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16734

namespace W113Vega13.C00.N16737
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16737
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16737.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xc1e532426bb1ec921f394,0x12011000011,[.raw 2 0x3df5ff5 10 0x13c02013b0139013106]⟩,⟨2,0x5d9a83fbf50a4f567cb0a,0x11012000011,[.raw 2 0x3d77ff5 12 0x13c02013a02390137012c08]⟩,⟨2,0xbd419048b0aa2cf399a08,0x21011000011,[.raw 2 0x3f75ff5 12 0x13c02013901370134020408]⟩,⟨2,0x3132d964c7fb875f05e146,0x20110101100,[.raw 2 0x3fd775f 22 0x13d013c013a0139013402240c023901370132013108]⟩,⟨2,0x48d66d85111ab0e895032,0x1120100111100,[.raw 2 0x17df55f 12 0x13901370134020408013c02]⟩,⟨2,0x455dbf41460afd49ff444,0x110101020001,[.raw 2 0x35ddffd 12 0x12f02013d013a0139020108]⟩,⟨2,0x19c1a51cffa35a965a5bbc,0x110101020011,[.raw 2 0x35ddff5 12 0x12f020104013d013a013906]⟩,⟨2,0x4d6cc3bd1aad1dbad3a40,0x110012001111,[.raw 2 0x35f7f55 10 0x13a0139012d06013702]⟩,⟨2,0xa1f5ab46393f82086b4d4,0x2110010001111,[.raw 2 0x35f7f55 6 0x13902013702]⟩,⟨2,0x110a27dd679c4df920f25c,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13b02013c0139013106]⟩,⟨2,0x38dedffeb6d5f3b125a8c,0x1001010121100,[.raw 2 0x1f7775f 12 0x13d013a013906012f020104]⟩,⟨2,0x13504b5577a4fcd5188c2,0x1001010121110,[.raw 2 0x1f77757 12 0x13d013a0139020108012f02]⟩,⟨2,0xbf6f6165fd0952d97ab40,0x1110010001211,[.raw 2 0x15f7f75 25 0x13902053b143a193705362333232c02210218021504113715]⟩,⟨2,0x11f1d65fbd4baaeae7a644,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013a0139013706]⟩,⟨2,0x88fa38a18211201c61614,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1390137012d06013a02]⟩,⟨2,0x66589d27ac668eea1d5ae,0x110101021001,[.raw 2 0x35ddf7d 12 0x13a0139012f06013d020104]⟩,⟨2,0x2eb640e492be9d6004e2e,0x1001010100112,[.raw 2 0x1f777d7 14 0x1390137012e06013a0139012f06]⟩,⟨2,0x17952b529307b40c9ad48,0x110101011002,[.raw 2 0x35ddd7f 14 0x13a0139012f0601390137012e06]⟩,⟨2,0x1878d32658c71f0c05a3e,0x1101021010011,[.raw 2 0x177ddf5 16 0x13802013d013c013a0139013402240c]⟩,⟨2,0x50aa96ab96698e75faa12,0x1201011010011,[.raw 2 0x1f75df5 6 0x13802013402]⟩,⟨2,0xa1dfcc21c87fed7d4e45c,0x1001011210001,[.raw 2 0x1f75dfd 25 0xa3d053705360535052f041902170212020e14130134020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16737.length) := [(0x182a11efa7f143c29c3ed8,1,19),(0x2b8312ebbbe999032c0cec,1,29),(0x565ba878cacbbfe045de40,1,33),(0x6785294822f895b4f9e20,1,42),(0x32c644b6512c6c2d600f94,13,57),(0xa477bf6ead49d4d9e084a,14,56),(0x4af33ac0bfb2a24d5b60c6,14,57),(0x23c77f454130c2ff7f0fb0,15,36),(0x56ad53da3a58ca0e1445e,15,54),(0x2447920bc3b28dbc7a2078,16,36),(0x38519287468fc2e12ff580,16,46),(0x26ac41d842307381313400,16,54),(0x6261bb0c3b9a28043f58,17,39),(0x136d642e733491ef86480e,17,56),(0x2c60df4dc0b82b035f15f2,17,58),(0x401a3ab5d161a5baf86eec,18,35),(0x9084b0be977e22043ab0e,18,56),(0xd71122c7ab804359f2058,18,58),(0x26c41b21f9d7ccea11822,19,50),(0x374ec2738453222d0ba62,19,56),(0x12bd70482784b96dfa6936,21,54),(0xb512865adc9211aa6c68fc,22,36),(0x149acfe114bc7f01ea98f2,22,58),(0xc2a14916b6f410ab410ac,23,53),(0x41257b5acd6f11fb2a8984,24,35),(0x7b470065901754a4d6d12,24,54),(0x478122c6ada0bbceb84874,24,57),(0x387998222521a2ff11c33a,24,58),(0x619f0e84b64e4cbb7ddc0,24,61),(0x4582c2b6b23d15aa671a4,25,25),(0x23a6db1efc2b2d4871fb68,25,36),(0x12142f0ba0dfa9a59bec92,25,46),(0x324c751913db0705b8e27a,25,54),(0x28077c193d29dea77c1fd0,26,53),(0x1badeff2961c602dc6cef6,26,57),(0x4188ca8696f482bdc14f58,29,50),(0x71cca9063f4bb3a61fa7a2,30,52),(0x5f7d130277d8cc897127ec,31,35),(0x77b90feebdd67058451618,31,50),(0x4297bbf4c9a226e56a1280,31,52),(0x333ffaf34f1aef9f477f02,31,57),(0x5af45d8e3cfb7e1fb42c68,32,36),(0x13b685fbc5cd4098814dc,33,39),(0x150ad251b8e599df9f3d9a,33,44),(0x232f53416aed9fdcfe21b0,33,57),(0x62d69e94a843576558498,35,46),(0x4c16bccd214f2af199a10,36,41),(0x6a0f1f543e5cab9111534a,36,53),(0x58f31bd1fbf38295eeb83,38,57),(0x144a05156c7ae1547cb33,39,44),(0x7b7732dc59ccb02fa6bb4,39,46),(0x5a3f89c74d3d4674fd9a5,39,50),(0xe814f29a85e79123c768,39,51),(0x1ec627d2343f3125dd5a0b,44,46),(0x1ca88a939e79e51c29126d,44,51),(0x9aef9ab7bfeaa5bd17887,44,52),(0xe2fc91dc27221e9cd2044,44,59),(0x2d21af20cf1c370e52e19f,46,53),(0x5c35e75f8bec6ee47b125a,46,56),(0x11ab32db46f5d013b035c7d,46,61),(0x5c63a3ae24c05377244511,47,50),(0x98db5ce76f05430264cf09,50,53),(0x77fcd300ee0ceab4f9c440,50,56),(0x1a0649f05144ae52007aa3,50,60),(0x55eb1047ce9098d9cc929a,51,53),(0x141b1c568cf63b38c1b7e3,52,56),(0x6f245ee99d86b4759e2a49,53,53),(0x9107cf323eec281461b7bc,54,61),(0x24ef86038e12d92d91cbb7,55,58),(0x49016376c2294e4e64ba8e,56,57),(0xaca30ef30ca27b85cd2c5e,60,60)]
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
theorem conclusion : AffineWireTree.Solves t16737 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16737

namespace W113Vega13.C00.N16738
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16738
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16738.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x30c8056fedcb0b6638506c,0x112011000011,[.raw 2 0x35f5ff5 10 0x13c0139013106013b02]⟩,⟨2,0x11827b5184ccf43e442d80,0x12011000011,[.raw 2 0x3df5ff5 10 0x13c02013b0139013106]⟩,⟨2,0x63cee5d26be9db687eba8,0x11012000011,[.raw 2 0x3d77ff5 12 0x13c02013a02390137012c08]⟩,⟨2,0x1054068587ecfd2afcaf30,0x21011000011,[.raw 2 0x3f75ff5 12 0x13c02013901370134020408]⟩,⟨2,0x3790344fd375c9531a2476,0x110201001011,[.raw 2 0x35fdf75 31 0x13d020a38143705350f332830052f2d2c01290a240a2224180410020d5f1b]⟩,⟨2,0x10576be7f3f2967cdc1716,0x1110010001211,[.raw 2 0x15f7f75 25 0x13902053b143a193705362333232c02210218021504113715]⟩,⟨2,0xd5ddfcb67c919f4ae760a,0x1210010001111,[.raw 2 0x1df7f55 6 0x13902013102]⟩,⟨2,0x1cfe520639cd4b60b33cb8,0x110012001111,[.raw 2 0x35f7f55 10 0x13a0139012d06013702]⟩,⟨2,0x154de6a5b115e62a4b0bc4,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,0x19fc505e2cb3f921acdf92,0x1120100111100,[.raw 2 0x17df55f 12 0x13901370134020408013c02]⟩,⟨2,0x33408427a6c8ff085907e8,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013a02390137012e08]⟩,⟨2,0xe37e4940bfafdb81ed3dc,0x120110101100,[.raw 2 0x37d775f 27 0x53c05350a340531052d021f04180210020f141301390137013206]⟩,⟨2,0xa4367ea563796df400a40,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13b02013c0139013106]⟩,⟨2,0x1cefbbaa2c80e07d52fd6,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,0x1311aee51719ec277d0920,0x210100101100,[.raw 2 0x3ddf75f 6 0x13402013802]⟩,⟨2,0x2239ece978e7904a865a50,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,0x89e9b60a59db7b3a908fc,0x1201011010011,[.raw 2 0x1f75df5 6 0x13802013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16738.length) := [(0x372186e5d951297db23a2c,1,18),(0x148a459b5ae2b69ce00956,13,46),(0x9b7cccc685593da1cc72a2,13,51),(0x2269fa69b918bece7957c6,13,61),(0x30e13643eb45eec006c5e,14,39),(0x127fa9d727151241c982de,14,44),(0x7140c3c20ab5d994bd68a0,14,57),(0x63c53b5b2d5dd538c352a0,14,61),(0x8f6f48339c2eb27005dd8c,15,36),(0x97c064faac197935fd328,16,47),(0x42e999c110fb7bbbbfe922,16,51),(0x48b093bf6d048cfd1beb38,16,54),(0x45fa416c629e0a338da40,17,17),(0x9864e3f4cd39a2355624,17,39),(0x21216e68be0535877b4488,17,56),(0xbc270997f469d3ab1977bc,18,50),(0x66067e8a954a42f916ab70,18,57),(0x15e44010a64cb34ab511e4,19,35),(0xa1478d712151561594ad52,19,44),(0x129f7d7db5d72ad199de38,20,36),(0x29e822fa86d65fe82f17bc,21,36),(0x126bf92d5953561d118d9c,22,36),(0x3f0b459cd4088ae123b1f6,22,44),(0x3d1039a6ad160ab1280c20,24,24),(0x7201af560e78b388008340,24,53),(0x29ff86b2d0f1f6cad6cd74,25,35),(0x77a2f11f0a65a02e52c088,25,46),(0x8c8ea5e77729a8a9226e10,25,50),(0x1274f84db293b720b556068,25,55),(0x1468951598d014ed0ff6a62,25,57),(0x259bf4565aba554567b98c,26,35),(0x10274e7497bb0425e4f144,26,53),(0x59d8c669d02968a0ae2f76,26,57),(0x79a762fe89c915fbb5860,26,61),(0x98d107ff76a311ae3ee5e,27,61),(0x333b5c68aea1a373075cca,29,53),(0x74688f127aafa166b5775e,29,56),(0x6c05308eba9d64feb43534,30,52),(0x3228ee349baaf7c1d4f1e8,30,57),(0xa402cbb9f6d5e08aa3eaa8,31,50),(0x1cffe4f9bbcbe6d80a606c,31,52),(0x34b99a1d25aa464f5d96ec,33,44),(0x2c6a1d728955fd2fd37b10,33,61),(0xc23bcfa4706bbff4a0107e,34,53),(0x1613ae3bea5d6bd5a32040,36,41),(0x846f23011a38fe25c7e686,36,51),(0xe699c8a59d1d67a2ffa56,36,54),(0x3f6cfe0c008ee53504b86,38,52),(0x386cad704368702f0b0f,39,44),(0x8b65eecdf7e39483cd239,39,46),(0x9caddee09d73d56b173f7,39,50),(0x12d34d3714972fb805971,39,51),(0x211cb8cb51f7de13fce16,39,55),(0x96e1f26abf4a59fe6b38b,39,59),(0xf43c0cc6fef0f3155c97,40,61),(0x15f074d1d8dc1df4a69433,41,61),(0x33aa341ef7abab197669f,42,50),(0x69f646f08ec1049d3782c1,44,46),(0xf4b31fc670a35b94fe681,44,48),(0xc164d369e779e1b942fbfc,44,50),(0x7314a645027bf9cbb19881,44,52),(0x8036e93e8b6de7520e91ad,44,59),(0x5fe5fab473daab4370639,45,48),(0x16d3aa64e5209527ac30ee,45,52),(0x566524942d910fbe356c58,46,54),(0xb35fbcee7d13d3e2b486,47,51),(0x17da0e82b91df680eb65b0,50,53),(0x10ab19342c387968b87785,51,53),(0x21e3099b63ac5d7d6b4d2c9,51,60),(0x459e42727564c2fa8c96ed,52,54),(0x5c9ff8667a896ecd8e589b,53,53),(0x3689951e5929bfc2d6de1d,53,57),(0x4e1031b2ffdc09e9b7bc0b,56,57),(0x623aea05b1dcac452332b1,56,59),(0xd00589795cbec8b653ce56,57,57)]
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
theorem conclusion : AffineWireTree.Solves t16738 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16738

namespace W113Vega13.C00.N16740
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16740
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16740.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x27eeedeca4e68d028e4304,0x1100200111100,[.raw 2 0x17ff55f 27 0x13c020a3d0f3a053705350a33052e192b1e24041d041b02172317]⟩,⟨2,0x1b02b87171d7ff144f95b0,0x1100100111200,[.raw 2 0x17df57f 33 0x13c0201c83a643703903603f4336432642c012a0426461b28191e15780e07cf19]⟩,⟨2,0x52e9ccd3bd638ffcd24c56,0x1100100121100,[.raw 2 0x17df75f 30 0x13c023c3d0a3a3236193523335532232f0226101d2c1914180e0d01aa19]⟩,⟨2,0x21438cdd13b9949aac0f72,0x11011000211,[.raw 2 0x3d75ff5 33 0x1c83a643703903603f4336432642c012a0426461b28191e15780e07cf19013c02]⟩,⟨2,0x22fb39758a8231fd96f94c,0x11211000011,[.raw 2 0x3d75ff5 27 0xa3d0f3a053705350a33052e192b1e24041d041b02172317013c02]⟩,⟨2,0x2f4e3b5b821cc739562ee0,0x11011200011,[.raw 2 0x3d75ff5 35 0x1963a193601c835643301c832192b082a01290127321e50191415141403c21b013c02]⟩,⟨2,0x197619e2749bf7b773292c,0x100102111100,[.raw 2 0x37df55f 10 0x13a0139012c06012b02]⟩,⟨2,0x153336d865a1fa703d0e1a,0x1110010001211,[.raw 2 0x15f7f75 25 0x13902053b143a193705362333232c02210218021504113715]⟩,⟨2,0x22445d89dbb8fbd512eee4,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13902013a02]⟩,⟨2,0xba0dda4b5582b513a0eaa,0x110012001111,[.raw 2 0x35f7f55 10 0x13a0139012d06013702]⟩,⟨2,0x17a18dc071bd9f6d2952bc,0x2100111100,[.raw 2 0x3fdf55f 14 0x13c013a01330601390131012b06]⟩,⟨2,0x3938bf19cc2b796a2545f6,0x20110101100,[.raw 2 0x3fd775f 22 0x13d013c02370136013501330c023901370132013108]⟩,⟨2,0x219792c36421ff2cedec64,0x110120001110,[.raw 2 0x35dff57 16 0x13d02013c013802370136013501330c]⟩,⟨2,0x1dbb349db34320b3c30928,0x110210001110,[.raw 2 0x35f7f57 27 0x13d02053c2d370a360f30192f0f2e1424021a021904160c123717]⟩,⟨2,0x9290d77197ffcf480117e,0x2101111000,[.raw 2 0x3fdd57f 10 0x13a0201390131013006]⟩,⟨2,0xc733bdfab2c2b4e25da7e,0x1102111000,[.raw 2 0x3f5f57f 10 0x13a0201390137012d06]⟩,⟨2,0x7afd8c12c979c99780072a,0x120101010001,[.raw 2 0x37dddfd 12 0x12f02013d013b012b022308]⟩,⟨2,0x662798fe2f1d21b93b6ea4,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013a0139013706]⟩,⟨2,0xc4085427675ce2c2bff62,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1390137012d06013a02]⟩,⟨2,0x418ebec338c95febdaf42,0x1011010000211,[.raw 2 0x1d77ff5 10 0x13002013a0139012c06]⟩,⟨2,0x47350ce42e4efd8a65c8e6,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013a02390137012e08]⟩,⟨2,0x2cdc61133aa8eb773d509c,0x1201111000,[.raw 2 0x3f7d57f 25 0x13a020f3d0f3c05380a3505312330052f3c240413060e2815]⟩,⟨2,0x4979079b09671ccc6b5a8e,0x120110001110,[.raw 2 0x37d7f57 23 0x13d02553c5a371e363c3555321e3001280a150c0e5513]⟩,⟨2,0x10a7b56cf9f3a914ec78d2,0x1001010101112,[.raw 2 0x1f77757 12 0x13a02390137012e08012f02]⟩,⟨2,0xae55a81cbc710c852fec8,0x1121001010011,[.raw 2 0x177ddf5 22 0x23901370132013108013d013c02370136013501330c]⟩,⟨2,0x28faed78eb739e0dc4f316,0x1001021110001,[.raw 2 0x1f7d5fd 16 0x13c013802370136013501330c013d02]⟩,⟨2,0x109e806fad9f9898cbc1ee,0x10120101100,[.raw 2 0x3ddf75f 16 0x13d013c02370136013501330c013802]⟩,⟨2,0x85a572f24b35972e877d6,0x1021001110001,[.raw 2 0x1f7d5fd 23 0x553c5a371e363c3555321e3001280a150c0e5513013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16740.length) := [(0x497d240fabe7a3e33de84c,3,38),(0x23ca5578200069ca7341e,13,46),(0x1fb98beb5a8755048f7b40,14,14),(0x1d8bcd7ed3f27656129534,14,56),(0xdb1a8303c3ad66e78bdb20,14,57),(0x4e32bad487e5918d68302,14,61),(0x3b8fb0a36c5eda78803123c,15,36),(0x7ddd925846dd268ca51f8c,15,46),(0x50faf0887a01bc8bba7790,17,17),(0x380825c23beb8055cdf4e,17,60),(0x91d77ea1faaab340de8a,18,39),(0xa2e6127251ca4f0424e942,18,50),(0x8e00e80181b90f9c277d24,19,35),(0xb22336ce71cdcab9dd0a24,20,53),(0x7bb7abb052c978320a68c8,21,54),(0x6d5754e3c8c81c4e4d068,22,25),(0x63a3cd39eae5c3d0e8bcbe,23,50),(0x1299ebdd55e5356ce869dbc,23,53),(0x3d0baa43563703c0c8c346,23,54),(0x90a177a4f98ac0913f1a4,23,55),(0x610e657bdca8b871c9c00,24,25),(0x6a2173ac84266736403da2,24,53),(0x57469eb9d73b29f8209094,25,25),(0xa6df78328da33916311fc,25,26),(0x19e0fca9013ff27b301c7a8,25,48),(0xa6171034109991aacbf07e,25,51),(0xe9136a21e17901675a9280,26,35),(0xadc9868cd53c2e84bb6b02,27,61),(0x27a099b4f0ebeac0e260c8,29,35),(0x1499ab18834a1647742f790,29,49),(0x9fc9ea39efca02d8a7dfaa,29,56),(0x86d35bbd1b5f81cc21747e,30,46),(0xe1311937a3af80c3e59a2,30,52),(0x143b695a52cd30f21beee0,30,54),(0x257a8c910d7f00930559f1e,31,50),(0xf6c60e462451de0fc0e8e,31,54),(0x9b3295b7017831284171dc,32,61),(0xb4d55144155a6f89e5a9c,36,38),(0xc9b3c05e634399c086e04,36,39),(0x102e71aac30fb3d2a987a7,38,46),(0x4c450bfaff6ac8a9abce9,38,57),(0x3cbe50f3dfc398afbfc93,38,60),(0x18440996992aaf7d17b0c8,39,46),(0x106df5738bf2e6e2410a63,39,48),(0xed83bcd05029e0950e94c,39,51),(0x1a96444fc8357697899032,39,52),(0x1700f3cfcaa0cb873b7fbc,39,54),(0x265927dc2d873045e13b28,39,55),(0x8fc66ba24cd29d7db4c9d,39,59),(0x22c0b191efaf461d228ba1,40,50),(0x24bdcfe47b779037daecf,40,53),(0x56dbc3167aae2d5bf03bc,40,54),(0x8b1a1140ad4143cdadddd,40,58),(0x277f621b87b30270cc10a3,41,50),(0x1a0d9f625e97a1f42176d4,41,54),(0x1296009ac71fc8f2d96b0f,42,50),(0x171786181e26ff47d443f2,42,52),(0x8ed98e39aea5e41b85dc9,42,54),(0x16ec71cbe6db524ed1c501,42,61),(0xae6441a184022ce341f19a,43,43),(0x426d80c51f3b26f6736faa,44,46),(0x16d91f189a35979554e280b,46,51),(0x3321c7b77c4115ff6e43f2,53,53),(0x49ab7e8446563ab8aa51f8b,55,55)]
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
theorem conclusion : AffineWireTree.Solves t16740 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16740

namespace W113Vega13.C00.N16741
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16741
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16741.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3682d43,0x11011020011,[.raw 2 0x3d75ff5 8 0x132020704013c02]⟩,⟨2,0x86b5d23,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013c02]⟩,⟨2,0x70ee1e8,0x1100100111200,[.raw 2 0x17df57f 33 0x13c0201c83a643703903603f4336432642c012a0426461b28191e15780e07cf19]⟩,⟨2,0x7723fc0,0x110110201110,[.raw 2 0x35d7f57 21 0x53c05350533041e021d021802100a010f11013d02]⟩,⟨2,0x6e2703a,0x110110201100,[.raw 2 0x35d7f5f 10 0x134020704013d020104]⟩,⟨2,0xaa235f8,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13a0139013706012d02]⟩,⟨2,0x126b6f2,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13b02012d02]⟩,⟨2,0x302b699,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1390137012d06013a02]⟩,⟨2,0xb3107cc,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013a02390137012e08]⟩,⟨2,0x696c1,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x13d0201040134020704]⟩,⟨2,0x606ba7,0x1201011010011,[.raw 2 0x1f75df5 6 0x13802013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16741.length) := [(0xa36f7,0,0),(0x146f2c,0,1),(0x146dd6,0,2),(0x146f03,0,3),(0x146d44,0,4),(0x146eb3,0,5),(0x146e41,0,6),(0x146ff7,0,7),(0x146f89,0,8),(0x14707b,0,9),(0x1470db,0,10),(0x146d42,0,11),(0x146f22,0,12),(0xa365f,1,1),(0x14721c,1,2),(0x146f95,1,3),(0x146ecc,1,4),(0x146e81,1,5),(0x146e85,1,6),(0x146c4f,1,7),(0x146d9f,1,8),(0x146ed3,1,9),(0x146e65,1,10),(0x147104,1,11),(0x146d62,1,12),(0x437dfcc6,1,24),(0x48c72d7,1,39),(0x3ef70ee,1,47),(0x19615b48,1,55),(0x6087685f,1,56),(0xa38c9,2,2),(0x146ef7,2,3),(0x146f2a,2,4),(0x146f6f,2,5),(0x1470bb,2,6),(0x146acb,2,7),(0x146d6e,2,8),(0x1470da,2,9),(0x146bd9,2,10),(0x147212,2,11),(0x14706e,2,12),(0xa3750,3,3),(0x146fab,3,4),(0x146ec6,3,5),(0x146f7c,3,6),(0x146dc8,3,7),(0x146ebb,3,8),(0x146e7b,3,9),(0x146e1a,3,10),(0x146ff7,3,11),(0x146efd,3,12),(0x24f7fe2e,3,36),(0x15cb0deb4,3,50),(0x1a7c4c1a9,3,60),(0xa371e,4,4),(0x146d71,4,5),(0x146d57,4,6),(0x146ee9,4,7),(0x147156,4,8),(0x146f02,4,9),(0x1471d9,4,10),(0x146f5a,4,11),(0x146cfc,4,12),(0xa3865,5,5),(0x147068,5,6),(0x146c60,5,7),(0x146b37,5,8),(0x147057,5,9),(0x146e7a,5,10),(0x146eef,5,11),(0x14717d,5,12),(0xa3767,6,6),(0x14705c,6,7),(0x146d8d,6,8),(0x14701b,6,9),(0x146c98,6,10),(0x146db1,6,11),(0x14708b,6,12),(0xa367d,7,7),(0x146f1e,7,8),(0x146e32,7,9),(0x1474c6,7,10),(0x147019,7,11),(0x146b99,7,12),(0xa397f,8,8),(0x146c14,8,9),(0x1471f4,8,10),(0x1470e0,8,11),(0x146a20,8,12),(0xa37a2,9,9),(0x146ad6,9,10),(0x146f0a,9,11),(0x14708a,9,12),(0xa36b5,10,10),(0x146b63,10,11),(0x146dd7,10,12),(0xa37f3,11,11),(0x146f26,11,12),(0xa38a2,12,12),(0x186d954,15,58),(0x9d4107a,16,53),(0x3b9a0d5,17,36),(0xdb10b3,18,54),(0xc24222b,24,51),(0x8f9e46a,24,53),(0x12ea9e,24,54),(0x388ab7aa,24,57),(0xc0526a1,24,58),(0x1843d6c1,25,58),(0x6fe9d5e,29,52),(0x221be104,29,54),(0x18ad6ad,31,60),(0x4316f64,32,51),(0x1ce9c240,32,58),(0x6ccacf32,35,57),(0x9d57701,35,58),(0x22a081a,36,38),(0x359fb80,36,39),(0x28f6f2d6,36,44),(0x4600a1e0,36,45),(0x68dbf825,36,47),(0x1ade39bb0,36,50),(0xa7f855f7,36,52),(0xa8477ea4,36,53),(0x68b85476,36,54),(0xd63396a1,36,60),(0xdcd7bc,38,51),(0x31ccaa0,39,50),(0x44d68fe,39,51),(0x27f2fb7,39,52),(0x1b88a14,39,53),(0x4d47a27,39,54),(0x1e504c1,39,60),(0x40040cf,43,50),(0xfb313d4,43,53),(0x57e7f2c8,43,54),(0x726bf1b1,44,51),(0x36ba7634,44,57),(0x1a12d753,44,58),(0x5f067466,46,50),(0x73e96c3,46,54),(0x2b12fe17,46,60),(0x1c58463c,49,52),(0x64445e78,50,51),(0x1bc1f88e,50,53),(0x4865fa43,50,56),(0x405827d2,50,57),(0x826384c4,51,53),(0x374be5af,51,54),(0x2ee799d9,51,55),(0x37d07d1,52,53),(0x2b11d5d0,52,56),(0x9bc17c1e,53,57),(0xbcf40d4f,53,58),(0x4ca161b7,54,57),(0x554f1980,54,58),(0x8abc08c6,55,58),(0x304c94d2,58,60),(0x41bff2c3,58,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(66303,![7,1,30,-4,-6,-22,32,-14,4,10,-26,40,-24]),(0x2aa181,![12,-5,1,-1,4,24,-14,12,-13,-11,-17,-40,25]),(0x3b117,![24,-36,-38,-10,-10,-15,1,21,-2,3,40,-23,-20]),(0x3539d,![3,-3,13,-1,-17,21,16,-14,-40,23,-20,-5,30]),(0xcbdf82,![3,0,4,0,3,-2,0,-4,0,0,-3,4,-3]),(0x2d484,![33,-1,37,-3,29,-19,-3,-40,-1,2,-34,36,-27]),(0xbf4948,![4,0,-4,0,2,-2,2,1,-2,0,0,-1,1]),(0x176850,![6,0,18,5,11,14,-20,32,8,-17,-40,-22,8]),(0x166759,![6,-4,0,-1,6,-4,-8,-3,4,-8,5,25,-40]),(29099,![17,36,-9,-16,35,-1,17,-8,2,-17,-40,14,10]),(0x1fbbb1,![11,-22,5,1,-2,16,2,11,-40,16,-23,-22,33]),(0x5dcad,![40,-39,18,-8,17,-16,11,-36,-21,-11,-8,27,-31])]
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
theorem conclusion : AffineWireTree.Solves t16741 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16741

namespace W113Vega13.C00.N16745
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16745
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16745.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x29afadbcd0c0957e32e90,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x603282658c4e733f396b8,0x110101000211,[.raw 2 0x35ddff5 10 0x13c012f012e06013b02]⟩,⟨2,0x1303d59445ea9ebbc66b22,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013b02]⟩,⟨2,0x5f8a278d5bd27c84b7d70,0x110121000011,[.raw 2 0x35ddff5 16 0x13c013901380135013302240c013b02]⟩,⟨2,0x69e88e67a322758b8c792,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0x6c4ba50f059570e0ac2a6,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013b020104]⟩,⟨2,0x1a29bd37db626e32ec9c84,0x20110101100,[.raw 2 0x3fd775f 22 0x13c013b01390135013302240c013801340132020c08]⟩,⟨2,0x1b22c13cbc887a3662ad2,0x1020110101100,[.raw 2 0x1fd775f 16 0x13b0134012b02240801380134013206]⟩,⟨2,0xfbe1e15770a1866b110c4,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,0x17676836fc68e635512e0,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c040139020304]⟩,⟨2,0x2112622ae8bef75dac978,0x1112010001111,[.raw 2 0x15f7f55 12 0x13801340130020308013902]⟩,⟨2,0x74448921f4853df0d6abe,0x1001010111200,[.raw 2 0x1f7757f 10 0x13b02013c012f012e06]⟩,⟨2,0xd74a7fcac802a75e874ee,0x1000120111100,[.raw 2 0x1fdf55f 16 0x13b022404013c01390138013501330a]⟩,⟨2,0x7961a583319a1d8668014,0x1001010121110,[.raw 2 0x1f77757 8 0x13b020104012f02]⟩,⟨2,0xd285900b75a460ce8d94,0x11012001011,[.raw 2 0x3d77f75 16 0x13c013a0139013501330a012c020c04]⟩,⟨2,0xfa28c21a5153e4811d46,0x1102110000,[.raw 2 0x3f5f5ff 29 0x13902143c0a3b0a380f360f350f2d0221021f021a0212020e320c2d19]⟩,⟨2,0x1123f0eaf9a30201dcb5e,0x111001020011,[.raw 2 0x357dff5 12 0x1380134013206013b022404]⟩,⟨2,0x3b068faa5a717f1de9de,0x1201011010011,[.raw 2 0x1f75df5 6 0x13802013402]⟩,⟨2,0x119c751f31f90e100f054,0x1110102001110,[.raw 2 0x15dff57 27 0x13c020a3b0a3a143905360f350f2f0a2e052c04190218040e1e17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16745.length) := [(0x491f868aa770e37e3bb34,12,39),(0x42cb141186d838eb14670,13,46),(0x13b794c8e35bd887b9a6,13,58),(0x236b7a5fbc0ed53b9a68,14,39),(0x95f9b7bd3baeb333816f2,14,51),(0x4ab90450917b9ca263b10,14,53),(0x1465d09c5b5f110d8a9f34,14,56),(0xe073c6c84c0599da653e8,14,60),(0x2178a2744fc9201d90004,15,46),(0xaa73e428e4bf7fdaaddac,16,44),(0x15ec7cd036d0a8fdd0ce22,16,46),(0x15aaf2e70d83277cb1183a,16,54),(0x14dcdbe3ca1f9b3c321820,17,56),(0xd40630b1e90b3348b6404,18,50),(0xfdfbb288cceccc5343544,18,57),(0x1b05c429f2fc319a3408f4,19,35),(0xb5662badf241d22fdda42,19,50),(0x21201719874df6d898c69e,19,60),(0x123036fa60094bc0ad37d2,21,53),(0x28ad492e5cae8a3b70a4cc,22,36),(0xd1afeccebb78b78c1dc62,22,57),(0x66160fd76165337ae29c,24,24),(0x2ec55e1bb4e8f7d1a051e8,24,52),(0x62648edf135fde8dceb70,25,26),(0xaab4e51f9c378e5ff8db0,25,46),(0x9ee8b923a36a250a6c8bc,26,35),(0x15c41fd9501139710504ae,26,44),(0xe9c3f031e902b4b8de1ec,26,53),(0x68ba1d8303b48cc580b88,26,56),(0x2ffe2c271a82700301b058,26,59),(0x27a1a2775c28ac10562fa6,28,53),(0x68c6ee0f89250044f218c,28,57),(0x199629c01210af1687a8d0,29,50),(0x2419b732142dded1268662,29,60),(0xde5be3476170263dfc6da,30,52),(0x31a5fc4266a31930b163e,30,54),(0x9c75b5aff63d8f928b01f0,31,35),(0x5d5135996183e56bf3756,31,44),(0x1e4a43d3145164352036da,31,50),(0x15013e681711e557626318,31,60),(0x7c5ecc91def0c542d288d4,32,36),(0x2445f3665400f2547a850,33,44),(0x1cf0a48d439a0e1d27cf2a,33,53),(0x373adffb1d9d1b7ad56b8a,33,60),(0x20ef05812cca7ed01a0fb8,35,58),(0x178f7c16c05c471d57e73,38,60),(0x15f1d1c5ec703b84d40c9,39,44),(0x3e430511e2fac02c9abcf,39,46),(0x28085b02d374be0d83efe,39,48),(0x1d1e62ca3fa3736a29bb5,39,52),(0x2364db71186e01182aaac,39,54),(0x1a875c9a9aae51159feac,39,60),(0x1a02a59f85c84ed471c36,40,53),(0x375c58cd09ce77637f033,40,60),(0x9c4d7173723d177e3da0,41,52),(0xddc28882b3a1d6ed74e,41,60),(0x25ef8d197aea2f80d5b7c,42,53),(0x1561cbd13d8659e9718fc,42,57),(0x22c9afe412b14032cdfba,42,60),(0xd83d89e7255574b22a4d5,43,43),(0x19429eda4e779ea0703882,44,46),(0x58dcafebc119e311989306,44,52),(0x37a04d31cd0114a0359727,45,46),(0x67904103dbf29bfa98dc2f,45,51),(0x5d5e52304de20e452e80d,45,53),(0x1193de2cf2e1d7f29d4cd5,45,54),(0x10127db574cd06fcce74a9,46,59),(0x2a0d5e7baacf3a057bd2f0,47,50),(0x1db5412186bb211820809a,49,52),(0x4330fe8f1605286c8c576,50,56),(0xb12c287ca907572438050,52,57),(0x7b092f4e6fef6f81bb79f5,57,57),(0x28da69a4f3f995e49ec4,60,60)]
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
theorem conclusion : AffineWireTree.Solves t16745 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16745

namespace W113Vega13.C00.N16748
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16748
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16748.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1bcf9,0x1012011000011,[.raw 2 0x1df5ff5 14 0x12b02013d013a01340133012c0a]⟩,⟨2,23475,0x1021011000011,[.raw 2 0x1f75ff5 25 0x12b02053e0a3d053c1e3414320a2c0621021a02100a0f3215]⟩,⟨2,0x1b47e,0x1001010210001,[.raw 2 0x1f77dfd 27 0x13c020c04053905360f3401270a2414230821021902130a011e15]⟩,⟨2,0x28142,0x20110101100,[.raw 2 0x3fd775f 18 0x13e0134012b022408013801340132020c08]⟩,⟨2,74463,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013b020104]⟩,⟨2,29226,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13a0137013406012d02]⟩,⟨2,0x190a4,0x1001010121100,[.raw 2 0x1f7775f 8 0x13b02012f020104]⟩,⟨2,69729,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013a0137013406]⟩,⟨2,11068,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13902013a01380234013008]⟩,⟨2,77113,0x1201110000,[.raw 2 0x3f7d5ff 14 0x13902013a01380234013002240a]⟩,⟨2,10650,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13902013a0134012d020c08]⟩,⟨2,62646,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13702013a0134012d06]⟩,⟨2,63687,0x120100111100,[.raw 2 0x37df55f 25 0x53e0a3d053c1e3414320a2c0621021a02100a0f3215012b02]⟩,⟨2,151,0x110210001111,[.raw 2 0x35f7f55 14 0x13a01380234013302240a013702]⟩,⟨2,47534,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013b02]⟩,⟨2,3208,0x1001010210011,[.raw 2 0x1f77df5 29 0x13c020c0201060a37193623340a2f0a2c01270a2304200612020e3715]⟩,⟨2,34670,0x110101201100,[.raw 2 0x35ddf5f 29 0xa37193623340a2f0a2c01270a2304200612020e3715013c020c020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16748.length) := [(3483,0,0),(9002,0,1),(8885,0,2),(7958,0,3),(7934,0,4),(7400,0,5),(8114,0,6),(7787,0,7),(8358,0,8),(8083,0,9),(7799,0,10),(8556,0,11),(8144,0,12),(3386,1,1),(7236,1,2),(8399,1,3),(7987,1,4),(8103,1,5),(7591,1,6),(8333,1,7),(7419,1,8),(7450,1,9),(8039,1,10),(7801,1,11),(7959,1,12),(0x2a657,1,17),(29878,1,36),(11701,1,39),(0xfb0bc,1,47),(0x1ca26,1,55),(0xa7f47,1,57),(0x8b093,1,61),(4314,2,2),(8011,2,3),(8847,2,4),(7701,2,5),(7765,2,6),(7750,2,7),(6849,2,8),(7800,2,9),(7522,2,10),(8715,2,11),(7727,2,12),(4612,3,3),(7502,3,4),(7204,3,5),(7434,3,6),(9205,3,7),(8457,3,8),(7122,3,9),(7961,3,10),(8582,3,11),(9002,3,12),(0x27178d,3,36),(0xcf384,3,44),(26749,3,50),(0xa9c91,3,61),(4398,4,4),(7774,4,5),(8116,4,6),(7153,4,7),(7380,4,8),(8297,4,9),(7487,4,10),(8614,4,11),(7544,4,12),(4189,5,5),(8210,5,6),(7380,5,7),(8122,5,8),(8413,5,9),(7927,5,10),(7246,5,11),(7521,5,12),(4035,6,6),(7431,6,7),(7625,6,8),(8168,6,9),(7923,6,10),(7630,6,11),(7471,6,12),(4679,7,7),(8636,7,8),(7080,7,9),(8120,7,10),(8231,7,11),(8991,7,12),(4086,8,8),(7454,8,9),(8232,8,10),(7385,8,11),(8248,8,12),(4186,9,9),(7839,9,10),(7542,9,11),(7207,9,12),(4090,10,10),(7613,10,11),(8024,10,12),(4540,11,11),(8273,11,12),(4342,12,12),(41111,12,26),(0x3c897,12,58),(0x151d7a,12,61),(0xae714,12,62),(0x86bf9,13,52),(0x1915d,13,54),(0x315b5,16,46),(0x8ef73,16,52),(0x6f1a6,16,54),(64524,17,53),(0x2e632,18,50),(0x38e3a,18,62),(215,19,50),(87962,24,53),(0xe96bd,26,36),(9600,26,58),(0x360af,26,61),(0x27069,33,35),(42483,33,58),(0x635b9f,35,36),(0xcb574,35,46),(0x259608,35,51),(0x182536,35,58),(0x3d2696,35,61),(0xd8e0f,35,62),(0x2c372e,36,36),(0x23cc6a,36,50),(0x3aa214,36,52),(0x1c0bd,36,55),(0x55489,36,59),(0x2084b9,36,61),(835,39,50),(3382,39,53),(0xd583b,44,52),(9513,46,50),(0x61dc8,46,59),(42208,46,61),(0xd2796,46,62),(46884,47,53),(0x272b7,48,53),(0xdf278,50,54),(0x817bd,50,56),(0x23500,50,58),(0x462e0,51,53),(0x4229f,52,53),(0x134541,52,57),(0xd9e7b,52,58),(0x4fa1e,53,54),(68725,53,55),(0x38f36,54,62),(0x337db,55,61),(0x46e46,57,57),(0x1a89f,58,61),(0x2db7d,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(218,![14,1,36,11,28,-20,-4,-2,-20,-5,-13,40,4]),(26740,![2,-2,4,-3,-1,3,-4,2,0,-1,-4,-3,3]),(23799,![4,-3,-3,-4,-1,-2,-2,-1,-2,2,3,3,2]),(143,![11,-1,-14,38,-17,-13,-16,40,13,-26,7,8,28]),(87986,![1,1,1,3,2,-4,0,0,0,0,0,4,0]),(1601,![12,3,-40,-15,6,-15,12,-40,10,10,35,4,-25]),(847,![40,-39,-26,17,2,6,-13,17,-17,-17,4,-5,3]),(0x226f6,![3,4,-3,-3,1,-3,0,3,1,1,-2,-1,4]),(784,![15,13,27,-13,-40,-18,6,17,-20,-20,38,-6,-15])]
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
theorem conclusion : AffineWireTree.Solves t16748 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16748

namespace W113Vega13.C00.N16749
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16749
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16749.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x6cdb14a80fe44fc3c8201a,0x1001010110002,[.raw 2 0x1f775ff 16 0x13c020c04013e023a02340133012c0a]⟩,⟨2,0x18b711ba5ea0e1a08ec09e,0x1001010111002,[.raw 2 0x1f7757f 20 0x13c013a0134020c08013e013a01340133012c0a]⟩,⟨2,0xc695d85253847a3ea0f022,0x1021011000011,[.raw 2 0x1f75ff5 23 0x12b02053d053c053b0f340a32052c04210210040f1913]⟩,⟨2,0x38aab1a758dfccf3ad8ec6,0x1012011000011,[.raw 2 0x1df5ff5 14 0x12b02013d013a01340133012c0a]⟩,⟨2,0x21e128318ceb3a17f9cd26,0x1001010210001,[.raw 2 0x1f77dfd 29 0x13c020c04053e053a053905363734052c02270a231221101914013c17]⟩,⟨2,0x757f342311789f28939694,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013b020104]⟩,⟨2,0x1c274229be75e8b31c18b0,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13a0137013406012d02]⟩,⟨2,0x42536a9c6ac543d486e7a0,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13902013a01380234013008]⟩,⟨2,0x68ce70520444614d482eaa,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013a0137013406]⟩,⟨2,0x5f2fc061f1eb917a34bacc,0x1001010111200,[.raw 2 0x1f7757f 14 0x13b02013e013a01340133012c0a]⟩,⟨2,0xa4e13cbd2290407bd2468,0x1102111000,[.raw 2 0x3f5f57f 12 0x13a0139013406012d020c04]⟩,⟨2,0x2702bb752f826d47398622,0x1020110101100,[.raw 2 0x1fd775f 16 0x13b0134012b02240801380134013206]⟩,⟨2,0x4e82c6106e28f35b306648,0x120100111100,[.raw 2 0x37df55f 23 0x53d053c053b0f340a32052c04210210040f1913012b02]⟩,⟨2,0x60bba578eaf66bc341cc10,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013a0134012e020c08]⟩,⟨2,0x2e8e6de6452f74812ab954,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013b02]⟩,⟨2,0xae67fdc9d23b356d5e6cc,0x121001010011,[.raw 2 0x377ddf5 16 0x1380134013206013b0134012b022408]⟩,⟨2,0x97f91f3991375832f0b29a,0x110101001112,[.raw 2 0x35ddf57 16 0x13e023a02340133012c0a013c020c04]⟩,⟨2,0x1288b754469e446fa0ff82,0x1001010121110,[.raw 2 0x1f77757 8 0x13b020104012f02]⟩,⟨2,0x62cb7ceaa73265265d4b9c,0x1000110121100,[.raw 2 0x1fd775f 12 0x13b02240401380134013206]⟩,⟨2,0x7d6f2455fae1837356c37c,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,0x39248fd9d31576602f600,0x1201011010011,[.raw 2 0x1f75df5 6 0x13802013402]⟩,⟨2,0x1e78fad20b26d209747b24,0x10102101100,[.raw 2 0x3ddf75f 10 0x1370136013406013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16749.length) := [(0x2e81398b9c124a54aead988,1,17),(0x26863ac23eda066e7ffb1d8,13,46),(0x37fb02048f5e7693522e44,13,53),(0xfa4a670558006901d359f4,13,58),(0x2b2223436408174d01a636c,13,61),(0x27dd19af64a34bfefd5c846,13,62),(0x6aa129360c6322f3b4db2,14,39),(0x1af1d619a567f8ad640497a,14,51),(0x8e71c460da650fc60558bc,14,56),(0xa1d0485e4587f9b0280c5e,14,58),(0x1d171407357d9c63d107ac,15,46),(0x20d272f90a2b6eef15219e6,15,52),(0x1408c0e2ddaa2efe0c8c88,15,61),(0x150101ff8bf5008ec405384,16,46),(0x14aaf357ba7d36fbfa2110,17,56),(0x1ef6a6d17513431572fd8b4,17,61),(0x12809d99c8c479ddaf6544c,18,50),(0x2f876bf6fa2d798950bd4e,18,61),(0x16fc28fa96b0141c8013b4,20,53),(0x564426071fc53a6a44aa38,20,62),(0x11da8de5ac5e38b8f5c2e06,22,58),(0xc5c36ba4052f06509a994,24,39),(0xea25b171efe71467f96498,24,53),(0x59ec7b5f6cbc3b31c9fa9c,25,26),(0x2cbc94be7173678bf0f2b5c,25,35),(0xddfb39639670bbdbd6bcc0,25,46),(0x284b67a1e2ab6bf6e419da,25,60),(0xf564d761a5b45ef5e7cd62,25,61),(0x1afb4a0eaa910ed399b07e,26,58),(0x8927928985f0e7e287cefa,26,61),(0x1cd09980d3d63083b25114a,29,54),(0x17429cbc4f9afc5ed4a5fa6,29,57),(0xa47506368f75088a013cde,29,62),(0x2bba1e5eccf237de57feab2,30,52),(0x1e45ebf2f1335d6d150d74,30,62),(0x33837baaff78fdfbdc1e8,31,39),(0xd451e4cd67a636eeab981e,31,52),(0x176965ccbd33946736d68,32,52),(0x8e9e526f8def91df82e8c,32,57),(0x18a7cfa0f753ec5c65bdc2a,32,61),(0x396c8704d537ce59609cf4,33,33),(0x1dc8b77146d4cd0fe9e11c2,33,44),(0xbf63d91aa0f4a6afeefe00,33,54),(0x15316827e8de3edbc5ba37e,33,58),(0x758231472a70b6ccd58ed,38,52),(0x15c6707f1e842bf670cb30,38,62),(0x20b13cb1d86b2f8204bbad,39,44),(0x2ab333c3ed55831531622,39,47),(0x5218896220570ef629664d,39,51),(0x12da3f18333380709e70b4,39,54),(0x23bf98bb96c807fd8fbd53,39,57),(0x4134258d2e6440ff2538a7,39,58),(0x3770ccd91e83dd63131648,39,62),(0x1a42270b1c3e43d8fbbd85,40,53),(0xff2b0a8386c8739ae2ef,41,53),(0x110714677904a21149b9c5,41,62),(0xf05d6936bae2218129d43d,44,46),(0x1b42597c7ec1e22d3cc91b6,44,51),(0x1016d64fef2f4fedd81cfb7,45,51),(0x36e59ca735c64bbf9980128,46,59),(0x2e1cef6b0f11090cc938a46,47,50),(0x1405de5713a6c747705a11c,48,53),(0x183ee0eda37a660b7c3a39b,50,50),(0x1fc1adeaf9d8fc1dda59f65,50,53),(0x6adf1d2b03d3a595e048,50,57),(0x15aaedb1208d13e220f4fce,50,62),(0x7ae40147adafdc86d6d6cb,53,60),(0x579dd6a1db6b19fe376fd7,56,61),(0x3cfd766b4feb2e54c6b2a8e,57,57),(0x25a3ee76a67a4a1a0ba21c,58,61)]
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
theorem conclusion : AffineWireTree.Solves t16749 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16749

namespace W113Vega13.C00.N16752
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16752
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16752.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x36bec,0x1020110101100,[.raw 2 0x1fd775f 16 0x13b0134012b02240801380134013206]⟩,⟨2,0x1c2a2,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,94342,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013b020104]⟩,⟨2,2299,0x1001010121100,[.raw 2 0x1f7775f 8 0x13b02012f020104]⟩,⟨2,8355,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,0x211b2,0x1001010110002,[.raw 2 0x1f775ff 12 0x13c020c04013f0203020106]⟩,⟨2,39554,0x1001010111002,[.raw 2 0x1f7757f 12 0x13c020c020306013f020104]⟩,⟨2,0x1a520,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,72363,0x1102111000,[.raw 2 0x3f5f57f 10 0x139020304012d020c04]⟩,⟨2,265,0x1001102111000,[.raw 2 0x1f5f57f 8 0x137020304012d02]⟩,⟨2,35042,0x110101001112,[.raw 2 0x35ddf57 12 0x13f0203020106013c020c04]⟩,⟨2,56129,0x110210001111,[.raw 2 0x35f7f55 14 0x13e01340130022402030a013702]⟩,⟨2,84636,0x110101000211,[.raw 2 0x35ddff5 8 0x13f020104013b02]⟩,⟨2,24007,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13902013801340130020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16752.length) := [(5182,0,0),(10808,0,1),(11018,0,2),(10486,0,3),(10419,0,4),(10255,0,5),(10792,0,6),(10890,0,7),(11096,0,8),(9810,0,9),(10198,0,10),(10262,0,11),(11233,0,12),(5015,1,1),(9836,1,2),(0xd9f5a,1,3),(10691,1,4),(10783,1,5),(10132,1,6),(10070,1,7),(9858,1,8),(11400,1,9),(10864,1,10),(10732,1,11),(9704,1,12),(0x4ce7c,1,32),(0x32d590,1,36),(62099,1,47),(0x125f62,1,50),(0x38e59,1,54),(0x10db8d,1,57),(0x358e4d,1,59),(0x41d5cd,1,62),(5151,2,2),(10544,2,3),(11131,2,4),(10515,2,5),(10158,2,6),(9664,2,7),(9328,2,8),(12076,2,9),(10598,2,10),(11444,2,11),(9194,2,12),(5270,3,3),(10481,3,4),(10541,3,5),(10544,3,6),(10536,3,7),(10534,3,8),(10518,3,9),(10522,3,10),(10524,3,11),(10504,3,12),(0x2f42a,3,13),(20102,3,39),(4958,4,4),(10130,4,5),(10913,4,6),(10893,4,7),(10711,4,8),(10701,4,9),(10173,4,10),(10709,4,11),(10922,4,12),(5372,5,5),(10673,5,6),(10921,5,7),(10950,5,8),(10038,5,9),(10441,5,10),(10131,5,11),(11007,5,12),(5093,6,6),(10070,6,7),(9896,6,8),(11226,6,9),(10684,6,10),(10828,6,11),(9809,6,12),(5033,7,7),(9952,7,8),(10992,7,9),(10920,7,10),(10490,7,11),(9796,7,12),(4739,8,8),(11745,8,9),(11126,8,10),(10708,8,11),(9315,8,12),(4476,9,9),(9744,9,10),(10438,9,11),(11864,9,12),(5333,10,10),(10058,10,11),(11180,10,12),(5481,11,11),(10762,11,12),(0x27e16c,12,12),(0xc3e11,12,16),(0x237501,12,36),(63626,12,39),(0x24c743,12,46),(0x20eef,12,53),(0xa765a,12,61),(0x39a43,13,52),(0x1c72a,14,62),(38201,15,52),(0x5e30b,16,46),(0x4ca73,16,52),(0x46341,16,53),(9962,16,54),(70126,17,58),(13714,18,58),(0x9cd22,24,35),(0x48450,24,52),(90504,24,53),(0x1b792,26,58),(9770,29,58),(0x39878,29,61),(28077,29,62),(77361,32,52),(0x4c5a6,32,58),(0x179d31,33,52),(0x3081a,33,62),(0x19ac37,35,36),(0x3d128,35,51),(0x155efe,35,60),(0x1c613d,36,50),(0x6dbd3,36,52),(0x14fe88,36,54),(0x1a0d2,36,61),(249,39,39),(18668,39,46),(5089,39,52),(5115,39,53),(0x327b0,43,53),(0x63c4a,43,61),(0x2dccb,46,53),(0x9bd81,46,59),(0x9d784,48,61),(80010,50,52),(0x7e5df,50,54),(0x985c7,50,58),(0x115855,50,62),(0xc15e6,50,63),(0xe305f,51,62),(0x284a0a,52,57),(0x17e3c7,52,61),(0xbb460,52,62),(0x9c910,53,53),(0x2d2ec,53,55),(0x43327,53,59),(0xab2c2,57,57),(0x49422,57,60),(0x27bbc,58,58),(0xb3aea,58,62),(0x1cf88,61,63),(0x284ca,62,62),(0x154a71,62,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(632,![2,1,3,0,1,-40,1,-1,-1,-4,39,0,0]),(602,![7,1,-1,0,40,2,-7,-14,3,-28,-3,-5,-3]),(116,![2,0,-40,0,-16,19,-10,12,9,-19,22,-33,7]),(163,![20,-23,-33,0,13,11,-19,-21,-34,38,15,9,-40])]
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
theorem conclusion : AffineWireTree.Solves t16752 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16752

namespace W113Vega13.C00.N16753
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16753
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16753.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x42664397b2d36cc18d6,0x1001010121100,[.raw 2 0x1f7775f 8 0x13b02012f020104]⟩,⟨2,0x91bc1525dd70861c57e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xbcace41e6a30596680,0x11010000211,[.raw 2 0x3d77ff5 10 0x13302012c020c020306]⟩,⟨2,0xa1fda54e47926aae1da,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,0x94a3f8465089e50578,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13b022404013e0134012b06]⟩,⟨2,0x90da9490bf583ebd97e,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13702012d020304]⟩,⟨2,0x6ea4d0d22e1b04d2dbe,0x1001102111000,[.raw 2 0x1f5f57f 8 0x137020304012d02]⟩,⟨2,0x5a55a7f8725720397d6,0x120101010001,[.raw 2 0x37dddfd 25 0x12f02323f053d053b0a3405322d300227102012160a0c6415]⟩,⟨2,0x72833580304ae771820,0x110101020001,[.raw 2 0x35ddffd 25 0x12f02143f053d053b05330530052c0221021a041102101915]⟩,⟨2,0x44cd5c2e3871bcfc6,0x1110101020001,[.raw 2 0x15ddffd 14 0x12f020c04013f0133012c020308]⟩,⟨2,0x2aa707e975717ea6c5a,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013b02]⟩,⟨2,0xdbf87556a39f2c5dcae,0x20110101100,[.raw 2 0x3fd775f 38 0x283f3c3d19391936233569340f33232f1e2b012750242818021401871b013801340132020c08]⟩,⟨2,0x3ec27252d8760abc84a,0x1020110101100,[.raw 2 0x1fd775f 31 0x53f0a3d05370536053519340f2b14240818020f1e0c1e1701380134013206]⟩,⟨2,0x78e7ca93f71f87feeb0,0x110210001111,[.raw 2 0x35f7f55 14 0x13e01340130022402030a013702]⟩,⟨2,0x4cb0bbb25d7dfde38c2,0x120100111100,[.raw 2 0x37df55f 25 0x53f053b14340532052f052c0221021d021a040f1915012b02]⟩,⟨2,0x28c51375340ca600620,0x2101111000,[.raw 2 0x3fdd57f 12 0x13902030401380134013006]⟩,⟨2,0x26f9b08a8b7dd851944,0x110121000011,[.raw 2 0x35ddff5 12 0x13e0134012b022408013b02]⟩,⟨2,0x2116581c1e89c6bf03a,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x443249defd7ac633e36,0x1010210001,[.raw 2 0x3f77dfd 27 0x13c020f370f361934022714243223102106130210640c14014117]⟩,⟨2,0x85712d350916eefd16,0x1001010210001,[.raw 2 0x1f77dfd 29 0x13c020c04053f0a3614340532052c01270a240a230621021904131e17]⟩,⟨2,0xfd8e44cc46859ed682,0x1001010200111,[.raw 2 0x1f77fd5 33 0x12e020c04503f0a371e36053528340532642f0a2c02270a2414230e200a12641b]⟩,⟨2,0x4e8dea3fdd48ed97584,0x1001010121010,[.raw 2 0x1f77777 25 0x13f02053d05340530142f052c0221021a02180211020e1415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16753.length) := [(0x2239eeebb2d45234232,12,40),(0x47ec86beb361cde8326,13,58),(0x6c3500cbe882ec11ab8,14,14),(0x38594f0856838b747ae,14,46),(0x50eba685ff4b962bd1e,14,56),(0x199d23038a502c494c68,14,62),(0x17f73acf245125a38f0,15,36),(0x5ad7876dad9824a2dd2,15,52),(0x105f58b70bc932d1a1b0,16,46),(0x3129cac961c97963fc8,17,17),(0x28c742c9a3d6dddcc68,17,44),(0x1d900eaa42eb8c16839a,17,52),(0xbcc8ac44b7671ec377c,18,35),(0x15e826ab2f6785e1942,18,44),(0x1ff1daeed5c47d2c2c0,18,47),(0x29b44811329d11683a4,18,50),(0x21b642dec1106fba1f0,18,53),(0x7c7c65fb959635b746,18,61),(0x5ae52ecf937364d1e80,19,57),(0x183f386ffa83f6884d74,19,63),(0x1be731a253c04e94c4e,20,63),(0x357672767f0c914f4384,22,36),(0x55730030f8dedc421aa,23,52),(0x118a2f9863aee1d25012,23,53),(0x13c7b0c2a4a18f13398,24,26),(0x59f06ef9d16d42fe14a4,24,35),(0x14834bd2d825bb1b78fc,24,52),(0x1f2400c195a7eb07ed14,24,61),(0x15dee6333f3af8e7f754,24,63),(0x11522c14949a5c546418,26,59),(0x1b7953065b4f4bef6382,26,63),(0x39e2bea5a480387a6ce,27,63),(0x236db40e4199a76a88aa,30,52),(0x3b9207128cd56ba77b0,31,35),(0x2e737cbd20dbab310442,31,61),(0x41698fa19769eb3071d6,31,63),(0x3840b666f98ecc06d354,32,36),(0xf70618020768111b7f4,32,52),(0xfb07ce3468cf99852d2,32,58),(0x12545a814e98bf362b9c,33,36),(0xa7d6f3782109984402c,33,44),(0x220acc3331118ccb3b08,33,47),(0x330714691ab868e59546,33,52),(0x39f1574a4f8afd4a8310,33,62),(0x19f8a2ab3531de59556,36,41),(0x8bd89049a1dfc6af3,38,52),(0x3da5a886f8c0a2365b,39,44),(0xa78f4195f2955aeff1,39,50),(0x24c797e9f74c3273d0e,39,61),(0x5f9954869c162b4df7,40,61),(0x198232961951bbb58a7,41,52),(0x25a3afa42417941c8f2,42,52),(0x1b031136349d67f516f,42,63),(0x3070bd91c03a70b81e14,44,46),(0x527aa1157ece11c8933,44,51),(0x40f2b720d3cc67460b0,44,52),(0x95c2cac33edf9bb87b8a,45,51),(0xfe631de8589981d2b8c,46,51),(0x14042346ba26243ae54,46,59),(0x1776eb622fd038a2102a,46,60),(0x22937b16886c0bfd36ed,47,50),(0x133f9999b1fda28d39c,47,53),(0x101caf5dee690fa5b04f,48,56),(0xb2d8e7637440031dba8,48,60),(0x14256e6d329d7fc49339,50,53),(0x1bdebe2d1dacea1b94b0,51,53),(0x127f5245df84972899e6,53,53),(0xd486c621e8142423717,53,54),(0x2aff082741598bf7b1fe,53,60),(0x39f04a64ee926c1cda33,57,57)]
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
theorem conclusion : AffineWireTree.Solves t16753 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16753

namespace W113Vega13.C00.N16756
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16756
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16756.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,61028,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,13006,0x1000110121100,[.raw 2 0x1fd775f 10 0x13b0224040132020b04]⟩,⟨2,48309,0x1001010121100,[.raw 2 0x1f7775f 8 0x13b02012f020104]⟩,⟨2,0x1a16f,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013b020104]⟩,⟨2,0x1d5ec,0x120110101100,[.raw 2 0x37d775f 25 0x53f053905350a34041f02180210020d0f11013e0138013206]⟩,⟨2,0x1cd43,0x1020110101100,[.raw 2 0x1fd775f 29 0x1963e7d3d1935192b0428012732243c1828100a0f02ac150132020b04]⟩,⟨2,82186,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,53904,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13902013e0138012d020308]⟩,⟨2,43753,0x1102111000,[.raw 2 0x3f5f57f 12 0x139020304013e0138012d06]⟩,⟨2,2361,0x1110210001111,[.raw 2 0x15f7f55 12 0x1300224020b020308013902]⟩,⟨2,66098,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0x2c66a,0x1001010110002,[.raw 2 0x1f775ff 12 0x13e013c0138060140020104]⟩,⟨2,57574,0x110101001211,[.raw 2 0x35ddf75 8 0x140020104013f02]⟩,⟨2,15201,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,2119,0x1021011010011,[.raw 2 0x1f75df5 19 0x5320a2b022102190218020f020d0f0f013402]⟩,⟨2,24494,0x2101110000,[.raw 2 0x3fdd5ff 10 0x139020130020b020306]⟩,⟨2,2856,0x1001010110012,[.raw 2 0x1f775f7 12 0x13e013c0138020108014002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16756.length) := [(2141,0,0),(4862,0,1),(5268,0,2),(4791,0,3),(5264,0,4),(4268,0,5),(4315,0,6),(5040,0,7),(4822,0,8),(3952,0,9),(3869,0,10),(4817,0,11),(4675,0,12),(2288,1,1),(3810,1,2),(0x7b1bd,1,3),(3903,1,4),(4864,1,5),(4608,1,6),(4310,1,7),(4134,1,8),(5088,1,9),(5010,1,10),(4392,1,11),(3777,1,12),(95329,1,13),(0x276c1,1,32),(0x5b509,1,47),(0x893c2,1,49),(0x6d196,1,50),(0xaf794,1,52),(0x477da,1,53),(0x24f906,1,57),(0x8df67,1,59),(1602,2,2),(4025,2,3),(3898,2,4),(5128,2,5),(4659,2,6),(3608,2,7),(4058,2,8),(5324,2,9),(5179,2,10),(3947,2,11),(4323,2,12),(2302,3,3),(4143,3,4),(4757,3,5),(4540,3,6),(4383,3,7),(4233,3,8),(4903,3,9),(4864,3,10),(4448,3,11),(3904,3,12),(65584,3,33),(0xd01a4,3,44),(0x180ba4,3,52),(2426,4,4),(4612,4,5),(4419,4,6),(3972,4,7),(4304,4,8),(4634,4,9),(4615,4,10),(4091,4,11),(4527,4,12),(1564,5,5),(4831,5,6),(4924,5,7),(4605,5,8),(4063,5,9),(5543,5,10),(4757,5,11),(4383,5,12),(2281,6,6),(4607,6,7),(4645,6,8),(4585,6,9),(4242,6,10),(4612,6,11),(4760,6,12),(2022,7,7),(4112,7,8),(5120,7,9),(5069,7,10),(4229,7,11),(3979,7,12),(2170,8,8),(4805,8,9),(4935,8,10),(4259,8,11),(4675,8,12),(2059,9,9),(4477,9,10),(4953,9,11),(4545,9,12),(1537,10,10),(4968,10,11),(4822,10,12),(2174,11,11),(4148,11,12),(0xa5460,11,51),(2787,12,12),(40719,12,39),(1062,14,39),(0x8fa22,16,46),(0x315d6,16,58),(0x8ae65,16,62),(0x338e5,18,58),(18268,19,63),(8793,20,58),(12051,22,58),(0x12dc36,24,35),(0x43264,24,62),(0x21f8d,26,58),(65348,29,50),(0x191de,30,58),(0x34b31,33,52),(0x33196d,35,36),(0x2f4cb,35,53),(0x1ce399,35,56),(0x11693f,35,60),(0x1278cb,36,62),(130,39,39),(7490,39,46),(22386,39,53),(8522,39,61),(4532,39,62),(8180,39,63),(0x2e725,44,51),(0x194239,44,52),(0x5909e,45,51),(0x48e71,46,53),(0x1ab65,46,56),(0x75c0f,46,57),(0x900d2,46,58),(0x121b7d,46,63),(0x464dd,49,52),(0x18cf1,50,52),(0x34435,50,53),(0xd28bb,50,64),(0x5d30e,51,53),(0x4d726,51,54),(0x2e316,52,56),(0x27d1f,52,58),(0xb79a8,53,53),(0xcf5e6,53,57),(68339,53,58),(0x16fcd6,53,62),(0x249ee,53,63),(33689,54,54),(0x47735,56,62),(0xfe203,57,57),(0x47907,57,60),(0x11ddfa,57,62),(0x21312,58,62),(0x38585,61,61),(0x97332,62,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(604,![1,1,5,0,0,-40,10,2,-2,-9,37,0,-4]),(656,![9,9,-14,5,40,1,-1,-23,12,-22,-3,2,-17]),(752,![1,-1,2,1,1,-2,0,-3,0,4,-1,4,0]),(58,![26,-21,-40,-14,-15,12,3,-27,-16,21,22,-18,-12]),(205,![1,-22,4,-19,12,-6,4,-12,9,-7,-4,-9,40])]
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
theorem conclusion : AffineWireTree.Solves t16756 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16756

namespace W113Vega13.C00.N16757
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16757
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16757.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x4d0276929804115ac609d56,0x10012000111,[.raw 2 0x3df7fd5 12 0x13d02013e01380131020308]⟩,⟨2,0x1709bf3291696030b3437f4,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,0x18f0b9f8dbecf2ba473e2a6,0x1001010121100,[.raw 2 0x1f7775f 8 0x13b02012f020104]⟩,⟨2,0xbda6d2981eb381492152b2,0x1012010001111,[.raw 2 0x1df7f55 8 0x130020304013102]⟩,⟨2,0x41bb579dc2157e9c5b48350,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13702012d020304]⟩,⟨2,0x141e4391ed410dc81ba0916,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13902013e0138012d020308]⟩,⟨2,0x2446afc94d01f6c52be879a,0x1102111000,[.raw 2 0x3f5f57f 12 0x139020304013e0138012d06]⟩,⟨2,0x193788c5fb008ac9ed2c1ae,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x25c5d62abd5f62674da5b2,0x1000110121100,[.raw 2 0x1fd775f 10 0x13b0224040132020b04]⟩,⟨2,0xfa0fb24702c45790590b6a,0x20110101100,[.raw 2 0x3fd775f 38 0x3c40373e193d283923362d3532341433282f01271a1f2218020f01871b013e01380132020b08]⟩,⟨2,0x35690303479f310d5be14da,0x1020110101100,[.raw 2 0x1fd775f 29 0x1963e7d3d1935192b0428012732243c1828100a0f02ac150132020b04]⟩,⟨2,0x4ba094d924a1ae65c3640,0x2101110000,[.raw 2 0x3fdd5ff 10 0x139020130020b020306]⟩,⟨2,0x10347687f9cb14174e95378,0x1001010210001,[.raw 2 0x1f77dfd 32 0x13e013c013806053e1939193632340427282464232021041e0c133201018717]⟩,⟨2,0x5be3d2771409a59d1b796a,0x1010210001,[.raw 2 0x3f77dfd 27 0x13c02503e32380535052c04271e245023202104190a1302106417]⟩,⟨2,0x109a7d60dd6d8fd25e55d40,0x120101010001,[.raw 2 0x37dddfd 30 0x12f020f40053e463b05360a344632053003271c161a10020e1403019b19]⟩,⟨2,0x1cf756cd1e3bfce6a885fe2,0x110210001111,[.raw 2 0x35f7f55 12 0x1330224020b020308013702]⟩,⟨2,0x59d94448615e11755656a2,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013e0138012e020308]⟩,⟨2,0x337bceea5ffc8dbe93a4a72,0x1001010101112,[.raw 2 0x1f77757 12 0x13e0138012e020308012f02]⟩,⟨2,0x63f6f7eb176ae1667f1ecc,0x1021010101110,[.raw 2 0x1f77757 30 0xf40053e463b05360a344632053003271c161a10020e1403019b19012f02]⟩,⟨2,0x75b480bcfce018bd61d8d8,0x20011000111,[.raw 2 0x3ff5fd5 21 0x13d020540053e0a34021d02180212040d0a030a11]⟩,⟨2,0x13d789e6bf55620af13b5bc,0x120100111100,[.raw 2 0x37df55f 23 0x540053b0f34052f02210220021d021a020f1413012b02]⟩,⟨2,0x6e55d4acc3a1e6d47da35c,0x1010010201111,[.raw 2 0x1df7f55 23 0xf3e053d0a35052b0421061a04190410020e1913013102]⟩,⟨2,0x2d3d7c841c4f8ff10a0c1ce,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013b02]⟩,⟨2,0x7757cf6335358c2f63e61a,0x1101021010011,[.raw 2 0x177ddf5 32 0x138023c40373e193d283923362d3532341433282f01271a1f2218020f01871b]⟩,⟨2,0x29c3665f64735c5e967e20,0x111001020011,[.raw 2 0x357dff5 10 0x132020b04013b022404]⟩,⟨2,0x3f0551a3d1ae754e66f5b2e,0x1001010120010,[.raw 2 0x1f777f7 27 0x14002053e053b0a360a350533192f0c21061802120611040e2817]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16757.length) := [(0x4452e04921b7d2f9a7a56,1,39),(0x1e5fc4a2e9f7607764c53a0,3,39),(0xa5e3dc6e3a28e2710d781d4,13,58),(0x45565d81ea0017fcaac9568,14,14),(0x1edc6b98991df450884e970,14,56),(0x1b05bfa723c5ab30bc52b76,15,62),(0x1cfaad64e4e2bc8593ed14c,16,16),(0x202a4daf01f0bc11dad359c,16,24),(0x14f8df7861c9b2ae4c942a8,16,33),(0xcef6f2b28656a3acfd6f22,16,51),(0x1c74d436efdcde447631a7c,17,17),(0x18d8d6550429373378ac73c,18,18),(0x237c5495ab3c953c446784,18,50),(0x4ea96747ec6a9c99d301bbe,18,53),(0x3a9115be9e3a71444f38b08,18,55),(0x67579fd5d92d1287a474b52,18,57),(0x1aadb71485fcdfd1d8720e2,18,64),(0xd8dfdb6312318c2a8093d6,19,64),(0xdbd0166bede2527ef686da,20,64),(0x920121fb51252255016e13c,23,53),(0xa2a0fe776fad3f20718b504,23,62),(0x1a254dba0618fc461aa209a,23,64),(0x5c64f6e2c65247e6a43cd34,24,26),(0x1ab3ab951033b0f135d87af0,24,35),(0x29ffb1f8d59f2c5a3833d80,24,45),(0x6408ccef6b62e169e58b88,24,54),(0xfad158e53289cd9b3d69880,24,61),(0x4702b722316c311ffbbe7f0,24,63),(0x2d16cc7720a73f0544b74b2,25,51),(0x7cd5f125a65efca93fab14a,26,53),(0x8e30d1d872d9e423b271d16,26,64),(0x44a67393d6f35fbafe61ce4,27,45),(0x22ce1f6c5a1b746f099a8f6,27,53),(0x207bf811686d4832e20fba8,27,61),(0xb5dbbbd173499fb2a01e806,27,64),(0x258fcdca209a57ea8e87dd0,29,29),(0xb6de91e118784ac706806d6,29,47),(0x2686954d5b56f89a4783f4c,29,53),(0x427e48581b9fe3ee2cd4d94,30,51),(0x16a95c029e34eca5426ffd4,30,52),(0x6c4a316f17c414c5c4900e8,31,45),(0x57779d9624eb1837217d2e8,31,51),(0x807a133e9aa8f67e547928a,31,61),(0x5af950fa0d3931e71d82b10,32,52),(0x25acaa6b2611eae7d2c30e,32,62),(0x160ba21392f65bcfa24fec,33,39),(0x705791c0eacab3de7eb974,36,38),(0x6479d164797a99b286bd56,38,46),(0x77dfe44d481dc296ecf498,38,52),(0x80242baf6fb976e7409b24,38,62),(0xa9ca982327b2aab22cb5c,39,44),(0x81ebfeddebafafdd4986b4,39,46),(0xb4bbb9dc904f3dac0bfca9,39,57),(0x2ed735de61acb0d75bca3e,39,58),(0x6f51b745462b2a9b6589e8,40,53),(0x9109fe76cb76921ab5366,40,60),(0x34a3af2d4224cd375352a,40,62),(0x2cd6d3214380e17314d831,42,52),(0x58f414384375bd2cd41b07,42,53),(0x149febece639efcc0f640ec,42,62),(0x26d5c3574a69dfa3cc6a359,42,64),(0x22eb2a24ab8cc5c76f0f333b,45,51),(0xcdbcd54fec2dcc82ace107b,51,53),(0x25ac07290fd4af823825760,53,60),(0xb7e4193db453bb91a7096fb,57,57),(0x20a3414f7433c771aee6869,60,60)]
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
theorem conclusion : AffineWireTree.Solves t16757 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16757

namespace W113Vega13.C00.N16758
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16758
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16758.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x54c893f0744cd9c6353dc8,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x789578c39a79f0a451b784,0x1000110121100,[.raw 2 0x1fd775f 12 0x13b02240401380134013206]⟩,⟨2,0x5b756002bb94bade9dbb10,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x95c59cd39b9f4b4fd7e996,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0x65fa02a9d40cb34425c66a,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013b02]⟩,⟨2,0x3cc7705f4cf35a585ab9ac,0x1001010111200,[.raw 2 0x1f7757f 10 0x13b02013f0130012c06]⟩,⟨2,0x1a8f3b8fbf4552239b73aa,0x1001010121110,[.raw 2 0x1f77757 8 0x13b020104012f02]⟩,⟨2,0x46feff753ad837bf252076,0x110201001011,[.raw 2 0x35fdf75 25 0x13f02053c053705312830232c01290a241c180210020d4b15]⟩,⟨2,0x3f61f2f57fdb9af19678c,0x110101000211,[.raw 2 0x35ddff5 10 0x13f0130012c06013b02]⟩,⟨2,0x48319e0a0f87af9af81238,0x1020110101100,[.raw 2 0x1fd775f 29 0x1963e7d3d1935192b0428012632243c18321002ac1301380134013206]⟩,⟨2,0x192c476ea991941ba81e8,0x1011010201011,[.raw 2 0x1d77f75 29 0x53f143e2d3a2335143214300a2b012750220614041302124619012c02]⟩,⟨2,0x17d798ed8c7f6f33439ed2,0x1012010001111,[.raw 2 0x1df7f55 8 0x130020304013102]⟩,⟨2,0x7682d520aa588229552f6,0x1112010001111,[.raw 2 0x15f7f55 12 0x13801340130020308013902]⟩,⟨2,0x1d43f052a4ccddfb09c544,0x110101000112,[.raw 2 0x35ddfd7 14 0x13f0130012c06013c020c020306]⟩,⟨2,0x70f7339f5ce1b286d0d4e,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,0x4535f1086ef491e2256a6c,0x1001010110002,[.raw 2 0x1f775ff 21 0x13c020c040a3f053e052e0421021f0211020e140f]⟩,⟨2,0x1c8721f6c5ec3f302e3a56,0x1001010111002,[.raw 2 0x1f7757f 14 0x13c020c020306013f0130012c06]⟩,⟨2,0x29c2244c412f0451bdd5ec,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,0x85dc6522f4c686d3e67b0,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x194076eb9f287daa3bcf3a,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13902012d020c020306]⟩,⟨2,0xb2313df98fa34f5ea85bc,0x1001102111000,[.raw 2 0x1f5f57f 8 0x137020304012d02]⟩,⟨2,0x5569e083ff936e23215b5e,0x110101201100,[.raw 2 0x35ddf5f 34 0xf3f0a3e503d0a390f354b34052c03271e2018120a11020e01af19013c020c020106]⟩,⟨2,0x7ae0747280e95c8e9e9ee,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,0xcd8ef6f81720da1ff118e,0x110101201110,[.raw 2 0x35ddf57 32 0x413f323e32343232412c062764232221221e141a0e131e0101fa19013c020c04]⟩,⟨2,0x694d571fa23cde7200d34,0x1101011020011,[.raw 2 0x1775ff5 12 0x13802013b01340132022408]⟩,⟨2,0x216465461c53e983945fc0,0x1101012010011,[.raw 2 0x1777df5 27 0x13802053f3c3e1e3d3c3937360535193401270a20081204117317]⟩,⟨2,0xa0a33531eefc8f1827a5c,0x110210001111,[.raw 2 0x35f7f55 14 0x13801340133022402030a013702]⟩,⟨2,0x176741f121b83d4b316776,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13902013801340130020308]⟩,⟨2,0x202f7f32a54d605b039f94,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16758.length) := [(0x937d7ec9563f9c4bbc266e,13,46),(0x2bcb1f6684d9f8db007a940,13,63),(0x5084593be87c1b9f6e0134,14,24),(0xcd1001682813d369d7266,14,39),(0x66e3c87e9f51b0a634e50c,14,43),(0x4915defef1a90d87f1ed0e,14,51),(0xda994e2dd12a4dbf90d424,14,56),(0x658f614fe4124b07407880,14,57),(0x28755154cb66711a54109a,16,44),(0xed9d5623bd91571c5414ca,16,46),(0xc4ffea0ad9d64f340fa9cc,16,54),(0x13bd12028d2ea9a75f7192,16,61),(0x5841255dd9214b4520f588,16,62),(0xc96a6dcec11e124780f314,19,35),(0x112d3a64a04b721eff48cc,20,53),(0x329f0f251f888d121c78dc,22,53),(0x3db9e8b5305c6ae262395e,22,56),(0x8cd9bfa02e5e048ad6f7d6,23,53),(0x1b543817e3bb5a2c0d88f8,24,35),(0x47fc8bcc31ad5d642df06,24,39),(0x59e8c58595856be8d851ba,24,52),(0x74c08af44f19be71b966a6,24,53),(0xffced86c36e10aa10501d6,24,59),(0x9be4dd92788966594b1ccc,25,46),(0x52f3b9c05009241f91b5b0,25,62),(0x16fcf7be3bdfbe2b1bde21c,26,35),(0x924bd7ed6ccd7b474571d0,26,56),(0xac4bd55ce53d0c4cfd299c,26,58),(0xd939da16954afe2c89774,26,59),(0x211dbb222dfea10de94ee4,27,61),(0x402b98ad109a6f43ee9bc,29,35),(0xa1474d2261b0b30b17ef2a,29,44),(0xf8067380b0cd500a6c190e,29,63),(0x1ed184cbafc30825f24fc9e,30,52),(0x1973eb2569a96270b6e31b8,31,52),(0x689daafc07d48e5c03d3d2,31,61),(0x791b054bf25bfff9b21844,31,62),(0x15c85942d38f4c8e004076a,32,52),(0xb3b6646bacfe4d1c62f5a8,32,63),(0x14e139846e63646e534aa78,33,44),(0x3589bc0d018f722e5342e2,33,52),(0xc35f92fc514b1af1e5dbc4,33,63),(0x33349dabde73fb7a58b690,36,39),(0x6e3b2f386d7025795a8b7,38,51),(0x7b950f8600f870cf124b9,39,43),(0x46793875c84b9c6846029,39,46),(0x59a962b4ca62944b34a39,39,51),(0x88bf12ca3646bc3c9bfdd,39,55),(0x22e0d94bfd038416d0930a,39,56),(0x2c1ce7ae2f0c9f6390449,39,57),(0x144d98494e94bc634c3e2f,39,63),(0xd5786dac5d8d493a3acb,40,53),(0x978861e4618045d3de628,41,62),(0x857c11685a34b02d10e860,43,43),(0xe2e9e13d738a5be7587744,44,50),(0x3479b57850efc2b62f4f2d,44,51),(0x4e69ffce70952977ee776d4,50,63),(0x269e9da7a33df235cd50691,51,61),(0x4abdefae400d469082dfb4,53,53),(0x57d019fdb095ac613dae1c,53,60),(0x2284ac5db96374942f4163,53,62),(0x4fca61b8f67482d337f2bca,57,57),(0xd36a22ea0ffc886279e9,60,62)]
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
theorem conclusion : AffineWireTree.Solves t16758 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16758

namespace W113Vega13.C00.N16759
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16759
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16759.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x2418a9b2dd19c558b074,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0x3babf27b25d794437916,0x110201000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x2176996d2dd84d3da620,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x12b0f5735a6cf2d29d9a,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x12c09d136e5ebaf14752,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x14ceee22a9dff641e3d4,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,0x1f058bd0eb0b1de90e14,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,0x11b2143a0649645c588,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0xa94ff2f4e879d2b50a2,0x2101110000,[.raw 2 0x3fdd5ff 10 0x139020130020b020306]⟩,⟨2,0x1a20b8be64cf191a4ea2,0x1021010111100,[.raw 2 0x1f7755f 19 0x5360a3405320a230618040d0a0c0a0f013b02]⟩,⟨2,0xdb7a4f09e6865a56ba,0x1001102111000,[.raw 2 0x1f5f57f 8 0x137020304012d02]⟩,⟨2,0x10658be0f9b09061d72c,0x21001010011,[.raw 2 0x3f7ddf5 25 0x1320219352d34012732240a1808170810120f120e320c7315]⟩,⟨2,0x1a88721cb7c73aa97be,0x10101201100,[.raw 2 0x3dddf5f 12 0x13701360134060138022204]⟩,⟨2,0xe326b302ae658271452,0x110101200100,[.raw 2 0x35ddfdf 12 0x1370134012d06013a022204]⟩,⟨2,0x4697acee97f117ea5f0,0x1120110101100,[.raw 2 0x17d775f 25 0x19352d34012732240a1808170810120f120e320c7315013202]⟩,⟨2,0x175a62649f992861af0,0x1001011210001,[.raw 2 0x1f75dfd 16 0x13a013701350130012c0a0134020104]⟩,⟨2,0x22088a04cbdfc83c44ac,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,0x44cb71ee5aa5af201dc,0x11010001211,[.raw 2 0x3d77f75 10 0x133020304012c020c04]⟩,⟨2,0x17f3a928fc41d4f0470,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,0x12f48feca38a20b7724,0x10102101100,[.raw 2 0x3ddf75f 10 0x1370136013406013802]⟩,⟨2,0x202c360abaeb3266a08e,0x120101000011,[.raw 2 0x37ddff5 19 0x13b0205360a3405320a230618040d0a0c0a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16759.length) := [(0x42b78957381a78ecee88,1,17),(0x6b0b05e595baf6c81d08,3,32),(0x21c99629ecf1a730c5d8,3,33),(0x31dcef5e5f0daf5ea8f8,11,54),(0x1222a39719eab0b3a064,13,24),(0x172eef4f9e1d372796fc,13,51),(0x9784f1711169d4ac034,13,58),(0x77277ad6c7847211095a,13,59),(0x193800044a0d58a6c16,14,39),(0x4d5ea1fb56b7bfce725c,14,51),(0x3145de9334e6166acb96,14,56),(0x1144dfb8bf78bcdacc84,14,59),(0xfdf4c1f4d77cc55247c,15,24),(0x161d1b16e0d5c7bf13ae,15,53),(0x1db8e35b7f2da14e68e,16,54),(0x1bfa4dbc79d960b10ca,17,39),(0x2a5277ee2dcda3ec9240,17,44),(0x6b39cd955dd5a128837c,17,56),(0x1021e08d97604ee83f6a,17,57),(0x4e21b4ddd96439293a64,17,58),(0x137e56c46dbdb3139b20,18,35),(0x24c88be31f91ed36a966,18,50),(0x431b18ac1653252cb6e8,18,56),(0x121ce08b6f5959bc6468,19,58),(0x4903fc2e9707dfc4d146,22,58),(0x51295c53a680c36e350,24,38),(0x6a7c8ef5d0b0c13aea,24,39),(0x3a60391644609414de9e,24,53),(0x141c538af140c0af18d70,26,35),(0x354bbcaf32357af258a4,26,44),(0xe44306a61be90770a5e,26,53),(0x2003220a442badd30506,29,58),(0x94e67289947de5c3a86,30,52),(0x11d3f3c611ab15dc740ba,32,52),(0x1e1454b99b3548b9c568,32,57),(0x7a420485ce35b9434280,33,35),(0x8bbcb30eddceaf3b2b42,33,44),(0x3e8060171c4b66f846c6,33,50),(0x58c378ba219577cc9c96,33,53),(0x6eedcb0032d11e9a797e,33,58),(0x4b8ebc3cff734b87c652,33,59),(0x337e6da777084ae182ec,35,46),(0x200eb08f9da69ab449a0,35,58),(0x2b7686814c076dd35e4,38,51),(0x4838e3ce29085e5bf37,39,46),(0x49307f79b3790e0b2ea,39,48),(0xf83134c1e6675ed017,39,51),(0x49aeede7c3e6745244e,39,54),(0xe20dba71e97c0109dc,39,58),(0x8f61ee1f36c6d05872e,39,59),(0x681ea3d29fc138e3cb,40,53),(0x63c298ed0a6036a640d,41,53),(0x13587ebe6ac67e59d0d2,44,49),(0x18682a015824d397f9b53,44,50),(0x1a13f475c0f06b727cbd3,44,52),(0x18bb167b6cfa9626f78d,45,46),(0x54f05b6b755b284e4477,45,51),(0xae5cb557849c9d865d54,45,59),(0x3d79957e8f3f641bd241,46,54),(0x67a37ef018f88ef350dd,50,53),(0x4305fe20b60145bc83bf,50,57),(0x1a4a7bbc23fd5e7edab7a,50,58),(0x6869c105f5364a4d74ca,50,59),(0x32848a2c909fafe4ceb3,51,53),(0x99f14178b230d37f8c2f,52,58),(0x8139edf0b15c8fe11e5,53,53),(0x2914e91c39e67a2ced12,53,54),(0x20d9db928f59fff25057,54,56),(0xb824fea24103ba402cac,54,59),(0xd7871303a92dba088ac,55,57),(0xf6d4c67818a3928aaf5d,57,57)]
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
theorem conclusion : AffineWireTree.Solves t16759 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16759

namespace W113Vega13.C00.N16762
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16762
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16762.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1d80f08c2a30f0fc694,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x7972ee088f842b0309c,0x120101001110,[.raw 2 0x37ddf57 30 0x13c021e3a6937693541326430232f01281a1a0c190e181a0f0e0d01a519]⟩,⟨2,0x80127f415bd5e4640e4,0x20110101100,[.raw 2 0x3fd775f 31 0x53c0a3a05390a360a350532052b0a24081802101415013801340132020c08]⟩,⟨2,0x33c6881cae1ff78cb28,0x1020110101100,[.raw 2 0x1fd775f 31 0x53c0a3a05370a360a350532052b0a24081802101e0c141701380134013206]⟩,⟨2,0x3ff07820cc0e0235a5c,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0x91898e6342565c19e58,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x76604c2de0026a1bf0,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x3deb1a3ab92f0904db0,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,0x225698af6e141aafdf4,0x110210001111,[.raw 2 0x35f7f55 14 0x13801340133022402030a013702]⟩,⟨2,0x5eddecc08a36086154,0x1121001010011,[.raw 2 0x177ddf5 31 0x13801340132020c08053c0a3a05390a360a350532052b0a24081802101415]⟩,⟨2,0x1267be4bfdcfc32b388,0x1112010000111,[.raw 2 0x15f7fd5 12 0x13801340130060139020304]⟩,⟨2,0xa144c5a562a0ba5774,0x1001102111000,[.raw 2 0x1f5f57f 8 0x137020304012d02]⟩,⟨2,0x33075d0ae4ff7d8b4ec,0x1021010110001,[.raw 2 0x1f775fd 30 0x1e3a6937693541326430232f01281a1a0c190e181a0f0e0d01a519013c02]⟩,⟨2,0x2fcd176698272b6e68,0x1021001010011,[.raw 2 0x1f7ddf5 21 0x132020c04053c053a0a35021e021b0418020f140f]⟩,⟨2,0x2e3a1f72172ff29030,0x1021011010011,[.raw 2 0x1f75df5 19 0x5320a2b022102190218020f020d0f0f013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16762.length) := [(0x2a953aeca8b787d5a88,1,14),(0xe43a42d23e3007c04,3,38),(0x41121fc1c7844dd6f4,12,39),(0x4ad41b9be4f1b74b840,12,40),(0x121ce668cbddf2367f8,13,18),(0x1706cc8694736a849c0,13,24),(0x1200ab8f4b5cb2beec70,13,46),(0x59a3834cb4953c59aa8,13,56),(0x329ea9022b331d04308,14,16),(0x5655ae94d95de22e3c2,14,24),(0x26caf04ac21e7de547c,14,51),(0xbf88ee1d30771c05e34,14,56),(0x555d3404ab9876f8c50,14,60),(0x5538ae72105684ee090,15,36),(0x5294bbc308973b1dac4,15,46),(0x223035995422c0b8a18,16,25),(0x105f3192db15e94e83d4,16,44),(0x2ecf8b43260abd3d3dc,16,46),(0xb0d4fc7e530c4298358,16,48),(0x55742b146e147b9ab08,16,54),(0x146ad529ff4ddd89ce4,16,59),(0x3878e8bda7c06c18de0,17,29),(0x3e1f83d8f4f89a6a6a6,18,24),(0xf9ac393ef6589b8df0,18,55),(0xdd56ea8623a83f6f34,19,24),(0x4627fe8e8726964ccf2,22,24),(0x58de0b0512eb53f5a1c,22,53),(0x18ee5d35935d2882520,22,56),(0xb94307dd0375db35954,23,53),(0xffb6181c26adcc6690,23,58),(0x7598012b5014f8d9272,24,26),(0x65daa3758f9fc14117e,24,32),(0x41bb506d88dd636a42e,24,33),(0xf3e3601bbd1580e14,24,35),(0x67da33dd9e4a11dd2a0,24,50),(0x43dcda88c8087f4f1bd,24,53),(0x4d37394091a9943354f,24,58),(0x2f2834b14abe20344,25,39),(0x87ecf489437a68bfa7c,25,46),(0x1f485bbe3891aba0310,26,26),(0x70e99aa3e84131bb938,26,45),(0x85a2c4746eaccf840ac,26,53),(0xdcb8b73d9254c36a59c,26,56),(0x86683e5436a895f8674,26,58),(0xcfd32fc0b8214d075fc,29,47),(0x10eaa809c159fe6dca9c,29,59),(0x5f09a6c8745b0199e00,30,53),(0x493b7aac5da45603f44,30,58),(0x142f49d72fb7ccd41d8c,31,50),(0x33ca73e80d419a47354,31,51),(0x83140ce1813dabdafd0,31,53),(0x11147bc8e906daf8639c,31,58),(0x23df650ef06187d03068,32,36),(0x11b76780474e01550eb4,32,46),(0xb4e6ec54ac62fc8ef24,32,53),(0xf33730cd81c4a67fba0,32,60),(0x6c6c908ff6d37d41f64,33,53),(0x15e07111c8e589ac3bf8,33,56),(0x277b918b5c8f58ce320,33,58),(0x3353dd2470009b43fb90,35,46),(0x4e8322cb3c68ca19d64,36,47),(0x151ca1d1836ca79baa,38,46),(0x35bc9863aad733f47e,38,53),(0x8c8d8982f5b0460d6c,38,56),(0x4e4b3fc73a4504158,38,60),(0x7fdb2d61cf1540f62c,39,48),(0xf8f2ce29d30b1a0702,39,53),(0x8941ee4c202986b72a,40,53),(0x13bd84a04fe98b5deeda,43,43),(0x52d4057d088d4e30c18,44,60),(0xf95b96c602b3bc65b7e,45,51),(0x7a5c6a353cd20d663b8,46,51),(0x171ab6b8ed001da4ef38,50,56),(0x686186243ce3035b8b4,50,60),(0x74270a8fc1d209b5d2e,51,51),(0xdb023aacd3b6413b944,55,55),(0x271a20822621445fc66a,57,57)]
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
theorem conclusion : AffineWireTree.Solves t16762 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16762

namespace W113Vega13.C00.N16764
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16764
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16764.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x8b391347c21cad109c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xe9ec827f4d6500f07c,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0xb28fc84f2e42739ba6,0x110201001011,[.raw 2 0x35fdf75 27 0x13d020a3a0538053705333730372c02290a2402193218020d7d17]⟩,⟨2,0x5e74323eda75e25eee,0x110101001012,[.raw 2 0x35ddf77 21 0x13d02143c053b0a300a2c0220041a0218020e1911]⟩,⟨2,0xacdd1eab38ace6fbd4,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0xcc4435d982ee164184,0x1001010110002,[.raw 2 0x1f775ff 27 0x13c021e3d053b053a0a360a300a2e0a24082108110210020e3217]⟩,⟨2,0x4cd6a7107e303d9016,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,0x5f77487bb28048c60c,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,0x507896e3431a9fccfa,0x1001210110100,[.raw 2 0x1f775df 27 0xa3a0538053705333730372c02290a2402193218020d7d17013d02]⟩,⟨2,0x3d575422d95dd2e146,0x110101201100,[.raw 2 0x35ddf5f 32 0x53d143b323a0f373c36053514340a2c032714231a20141201a019013c020104]⟩,⟨2,0x2813446554b6c8620c,0x110101201110,[.raw 2 0x35ddf57 29 0x1e3d193a05370536052c02270a2308210a200a1a061914013c19013c02]⟩,⟨2,0x2920851ca61f510636,0x1001102111000,[.raw 2 0x1f5f57f 8 0x137020304012d02]⟩,⟨2,0x290df7486e0a3a33a8,0x120110101100,[.raw 2 0x37d775f 21 0x53a05350534021f021e0418020d0f0f0132020c04]⟩,⟨2,0x560ab7d94389c155ec,0x1120110101100,[.raw 2 0x17d775f 25 0x283c2d3b053a0a3502260a2404182610020e140c6e15013202]⟩,⟨2,0x53e96bee696987e31e,0x1021011010011,[.raw 2 0x1f75df5 19 0x5320a2b022102190218020f020d0f0f013402]⟩,⟨2,0x1b4b31d2d00b42083c,0x1201011010011,[.raw 2 0x1f75df5 6 0x13802013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16764.length) := [(0xedcbdb014241d427a8,1,17),(0x2c2f66a9fd4ad6cb748,1,35),(0x5c0d67650888e89c37e,1,44),(0x23f4115434e68e98c84,3,32),(0xa8d13702892d8235b0,3,33),(0x131abd3eb575b61830c,12,16),(0x316b2acb1aa268c974,12,24),(0x6b617a893cf88c5ebc,13,24),(0x1c9cb58fb496a79ce5a,13,46),(0x30247c56843bf01d45c,13,61),(0x2e238c421d449e56ca,14,51),(0x1fb4193f80156a1157c,14,56),(0xe58e2437c9754efcc8,16,35),(0x2ebd3a0d8b8de3ed0a,16,60),(0x2128895a57b35155eea,17,56),(0xab6f13c90950769796,17,57),(0x856f430db011c3804,24,39),(0xf80ac0f2d1b106e020,24,43),(0xf8131e8545f7f58f42,24,53),(0x126a6554a7259baebfc,24,58),(0x6e738a9eca0777cb28,25,25),(0x91ace29de8e62a33a0,25,58),(0x1e4c9a8a9cd283ef420,26,35),(0x9b2052b82e7b80f528,26,53),(0x3a02bcd4b6d48c36ca,29,54),(0x21706daeacbd01f6b58,29,61),(0x511895ac80a9863546,30,58),(0x1bc9ab908b495107ca,30,61),(0x16c343bfb75d117c6e8,31,58),(0x20c980620385929e538,32,61),(0x1e550aa58eefcf7a6e,33,44),(0x6b950c9b12dd6b056,33,50),(0xcc02a1c956fc7e1e6c,33,56),(0xbf363f713365942912,33,61),(0x2ff3459528887009d84,34,53),(0x2813ffa9b2300b1ee88,35,46),(0x18d449d9bf5c8fb19ac,36,53),(0x50af713a1a8d54129c4,36,58),(0xe7c0db5df62bf6ea4,38,51),(0x932d02435b49e42a7,38,57),(0x25efef103424baa80d,38,58),(0x930a7ef7adaaa1a3,39,39),(0x19817b2b019965a8ca,39,43),(0x15eefc0346cfcb3a21,39,46),(0x10dc018442ac3cb2d7,39,48),(0x53be86677de6a6317,39,51),(0x114ed542fa262f7711,39,61),(0xf7f0e111cfa9fe5b3,40,57),(0x15a7490fed03b13da5,42,58),(0x2c9260fe1d18d277553,43,43),(0x13efb18443b7f3f8d81,43,48),(0x19c908985fb9f2c836d,43,60),(0x2a7ca5c475101d881f9,44,44),(0x96223c26a930d32155c,44,50),(0x7799bdb749a307abb5b,44,52),(0x2e142ba68738a14063a,45,58),(0x73df9197149570b4dc,47,51),(0x786580bccc5563a9c6d,48,56),(0x9080d1f0ab2c19176f,49,54),(0x279d34cc135cc2136d5,49,57),(0x1688ab70a89914202b3,50,56),(0x143604162be6e92d261,50,61),(0x703465ca77b0dd2d9d5,51,54),(0xfa10554ba19078d696,51,55),(0x260234b17b177a3659,52,53),(0x2cf798da67f005ccbb5,52,54),(0xa23382947a4da875fa,53,53),(0x33edb7b6e3a7dac62f,53,58),(0x3f727ee2b81882136ee,54,58),(0x301750c7ceb2ce06423,54,61),(0x1b86be3142a32085bb9,55,60),(0x1741f48e787c8ecaba2,56,59),(0x3b9be474693b959762,57,57),(0x6d4cf41a60892bb0c1,57,59),(0x6099c5855684458542,60,60),(0x2c0141b4134d2fb05c4,61,61)]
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
theorem conclusion : AffineWireTree.Solves t16764 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16764

namespace W113Vega13.C00.N16765
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16765
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16765.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x22e56,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,29639,0x110101020001,[.raw 2 0x35ddffd 10 0x12f02013d0203020106]⟩,⟨2,6049,0x110101021001,[.raw 2 0x35ddf7d 10 0x12f020304013d020104]⟩,⟨2,84168,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,18241,0x110012001111,[.raw 2 0x35f7f55 10 0x1380136013406013702]⟩,⟨2,14113,0x1020110100100,[.raw 2 0x1fd77df 18 0x13d0134012b022408013801340132020308]⟩,⟨2,0x3373f,0x1020110101100,[.raw 2 0x1fd775f 18 0x13d0134012b022402030a01380134013206]⟩,⟨2,20395,0x1001010110200,[.raw 2 0x1f775ff 8 0x13d02013b020104]⟩,⟨2,9647,0x1001010120100,[.raw 2 0x1f777df 10 0x13d02012f0203020106]⟩,⟨2,10653,0x1001010121100,[.raw 2 0x1f7775f 10 0x13d020304012f020104]⟩,⟨2,0x28daf,0x1001010110002,[.raw 2 0x1f775ff 8 0x13c02013b020104]⟩,⟨2,22035,0x110101001112,[.raw 2 0x35ddf57 8 0x13b020104013c02]⟩,⟨2,21512,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13902013801340130020308]⟩,⟨2,55246,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13902013801360134020c08]⟩,⟨2,11667,0x1102111000,[.raw 2 0x3f5f57f 10 0x139020304012d020c04]⟩,⟨2,13751,0x1101210000,[.raw 2 0x3f5ddff 29 0x13902053b053a2d35052d1e230e21121a0415041314100a0e500c5a19]⟩,⟨2,71507,0x110101020011,[.raw 2 0x35ddff5 10 0x12f020104013d020304]⟩,⟨2,66199,0x110101001211,[.raw 2 0x35ddf75 8 0x13b020104013d02]⟩,⟨2,7718,0x1201011010011,[.raw 2 0x1f75df5 6 0x13802013402]⟩,⟨2,948,0x1201011011011,[.raw 2 0x1f75d75 8 0x138020304013a02]⟩,⟨2,15483,0x1001010210011,[.raw 2 0x1f77df5 31 0x13c0201040f3b053a0a370f3605350f34052c01270a230820021302123719]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16765.length) := [(2608,0,0),(5493,0,1),(3859,0,2),(4180,0,3),(5494,0,4),(3345,0,5),(4724,0,6),(4570,0,7),(3254,0,8),(4674,0,9),(3093,0,10),(4012,0,11),(5041,0,12),(2845,1,1),(3524,1,2),(4161,1,3),(5421,1,4),(3060,1,5),(5109,1,6),(4631,1,7),(3085,1,8),(4779,1,9),(3202,1,10),(3833,1,11),(5196,1,12),(0x115835,1,44),(0x11353e,1,45),(0xc1d3c,1,47),(0x77211,1,50),(0x22dbe,1,54),(0x150dd7,1,56),(0x39dbb,1,57),(0x51583,1,59),(0x126832,1,61),(2663,2,2),(4133,2,3),(3613,2,4),(3858,2,5),(3687,2,6),(4487,2,7),(4799,2,8),(2903,2,9),(4624,2,10),(4049,2,11),(4436,2,12),(2068,3,3),(4210,3,4),(4197,3,5),(4150,3,6),(4138,3,7),(4160,3,8),(4142,3,9),(4119,3,10),(4126,3,11),(4153,3,12),(0x23340,3,32),(71313,3,39),(18049,3,40),(2290,4,4),(2701,4,5),(5412,4,6),(4774,4,7),(3336,4,8),(4362,4,9),(3975,4,10),(3538,4,11),(5187,4,12),(2501,5,5),(3963,5,6),(3787,5,7),(4864,5,8),(3940,5,9),(5286,5,10),(3939,5,11),(3466,5,12),(2251,6,6),(4070,6,7),(3376,6,8),(5178,6,9),(3141,6,10),(4504,6,11),(4215,6,12),(2317,7,7),(3902,7,8),(3854,7,9),(3571,7,10),(3952,7,11),(5011,7,12),(2483,8,8),(3531,8,9),(4763,8,10),(4360,8,11),(3590,8,12),(2699,9,9),(4109,9,10),(4166,9,11),(3794,9,12),(2115,10,10),(4795,10,11),(3196,10,12),(2118,11,11),(3655,11,12),(0x93d67,11,53),(2833,12,12),(14310,12,25),(0x18b643,12,36),(96924,12,39),(0x1168d7,12,56),(0x28bee4,12,61),(0x26271,13,46),(0x5edec,13,52),(0x35843,13,58),(0x27de6,14,53),(0x309fb,16,46),(0x45967,16,52),(65811,16,54),(8961,17,53),(21598,19,57),(0x10a562,24,35),(30173,24,58),(0x2c054,26,53),(0x37ccb,29,50),(0x27654,29,54),(0x25b5b,30,52),(0x39a13,31,50),(57132,32,52),(0x1dcd1,33,50),(0x2a2071,35,36),(0x611cc,35,60),(0x374055,36,52),(32941,39,46),(17390,39,48),(6336,39,54),(94385,43,54),(0x15022e,43,56),(0x31495,44,53),(0x28b46,46,53),(0x2490a,46,56),(0xec160,46,61),(11787,49,53),(0x42f7b,49,57),(0x69f37,50,53),(0x20cc8,50,56),(0x1c9dc,50,57),(0x657ad,51,54),(0xae024,52,56),(0x4024d,52,57),(0x3f4ef,53,53),(0x1dc19,53,54),(92242,53,56),(0x3e2e4,53,59),(0x7cdf1,53,61),(0xab108,54,58),(0x5d4e6,57,57),(0xc0b34,57,58),(0x35efe,58,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(67873,![0,0,3,0,1,-4,2,-1,0,0,1,3,-3]),(1795,![1,1,32,0,8,-40,17,-7,1,2,6,34,-29]),(714,![3,0,37,0,4,-14,-18,22,9,-40,-6,-9,31]),(503,![15,-3,-16,0,-40,-29,33,8,3,-13,39,-25,7]),(801,![34,40,-15,0,33,-27,23,13,-28,16,-26,-8,27])]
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
theorem conclusion : AffineWireTree.Solves t16765 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16765

namespace W113Vega13.C00.N16766
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16766
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16766.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x71778d31b833ab34978,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,0x3148e682b8ef117df42,0x10012001111,[.raw 2 0x3df7f55 8 0x136020131020c04]⟩,⟨2,0x28a0515902411bc842e,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13902012d020c020306]⟩,⟨2,0x72081b6931a338c345c,0x1102111000,[.raw 2 0x3f5f57f 10 0x139020304012d020c04]⟩,⟨2,0x69dd7391f17fe2eb420,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x137020136020b04]⟩,⟨2,0x77882ed1d74c15f61ca,0x1001102111000,[.raw 2 0x1f5f57f 8 0x137020304012d02]⟩,⟨2,0x5c7961975c8a5e5e26e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x19c46942d19546bd344,0x11010000211,[.raw 2 0x3d77ff5 10 0x13302012c020c020306]⟩,⟨2,0xf316e633c43006a27a,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0x3736db9cdda20b8827c,0x1012010001111,[.raw 2 0x1df7f55 8 0x130020304013102]⟩,⟨2,0xf9306ed6281d619cc0,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x1e20825728c5b91d5be,0x120101011001,[.raw 2 0x37ddd7d 30 0x12f02030401913b373a0a370a36019b3004271423242012160e1501f515]⟩,⟨2,0x4cf58cc8623e8fa9546,0x120101010001,[.raw 2 0x37dddfd 33 0x12f0202933b32364b34193201e1300927012646205a160a11320c03c20303f419]⟩,⟨2,0x7d0797443dcca491b22,0x110101020001,[.raw 2 0x35ddffd 23 0x12f020f3b053605340221021a02180211020e0a030f13]⟩,⟨2,0x52f735adfde166014d2,0x20110101100,[.raw 2 0x3fd775f 36 0x283b143a19395536233555340f33232f1e2b012750242818021401871b0132020c020b06]⟩,⟨2,0x18c19f11741952d2544,0x1020110101100,[.raw 2 0x1fd775f 29 0x53b053a05370f36053514340f2b14240818020f1e0c1e170132020b04]⟩,⟨2,0x99dab44a2b08c3a3ca,0x110210000111,[.raw 2 0x35f7fd5 12 0x1330224020b060137020304]⟩,⟨2,0x74f40f7d20938354418,0x110210001111,[.raw 2 0x35f7f55 12 0x1330224020b020308013702]⟩,⟨2,0x32d0b91b10d8b75962c,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x27c3b729f3cfc7eefb2,0x1001010121110,[.raw 2 0x1f77757 23 0xf3b053605340221021a02180211020e0a030f13012f02]⟩,⟨2,0x41cef7f5d23c62ff66c,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x1d56e457d26a55d8a7a,0x1001010120110,[.raw 2 0x1f777d7 27 0x143b053a05360530052c0221021a02180211020e1415012f020304]⟩,⟨2,0x5aad7a9912286eebe6a,0x1001010120010,[.raw 2 0x1f777f7 19 0x13b020536053505300a2f0421021804110f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16766.length) := [(0x3c53d9954ed01c6c4,3,38),(0x6a15f166de596b603a,3,39),(0x18b74d9946844839014,3,40),(0x362c220a243f14362ee,12,40),(0x4bf819a8401f78420dc,14,14),(0x19c8e151e0bd769bfa0,14,26),(0x137460d590b1018ad9e,14,51),(0x1401f0ab012f6cd57f0c,14,56),(0xd7a51798b6d04086070,15,36),(0x7daa0faa5ca4a2e0c42,15,51),(0xbcdd537be93c6cee098,16,24),(0x22b1e574ee6b9c78aac,16,31),(0x4ea69e340872357e744,16,36),(0xf09939358228bf0fec,16,54),(0x9303661fe1e452827b0,17,17),(0xe48b57248ebb3644144,18,50),(0xbf5a9d9a99f078f181a,18,53),(0x63df87b4906090b030,18,55),(0xa4b258db20c12c1faec,18,58),(0xac7d712387eb105b24c,18,59),(0xeb64777b642e131064c,19,59),(0xec94d69b9edb975004,20,36),(0x4c531a84d0ae516350,22,24),(0x2f6c31f48db30890bb8,22,53),(0x1e1d0f6644e0a5541f20,23,53),(0x199495e01ea94938056,23,58),(0x3bf81728a8ee76e9ae0,24,26),(0x369b0e4ba6f5dd8a758,24,33),(0x3e366799b44b4b1f7d20,24,35),(0x3450e969a17f160d96e8,24,54),(0xeb96168052141f5ae4e,24,59),(0x3c993c8592e160a3b9e,26,56),(0xa1949131d253a61145c,26,58),(0x38f7e2c65a569106e688,26,59),(0x297e16c55a4ea5c34a8e,27,59),(0xc94313b8f5e66c5a7cc,28,53),(0x70691fbcb301ab89ca4,28,58),(0x7f0f5c6f93bb871f3de,29,44),(0x4a4108ec5765dcc166e,29,47),(0x43b2ff9226373e40adc,29,53),(0x77333834d20a1f99cec,29,54),(0x17e87564fea45934a586,30,58),(0x112059fd467f0feadf54,31,33),(0x10a84dc0e57a23376b18,31,45),(0x20aa06e783968c222e00,31,54),(0x2e048c9389bf19e56104,31,59),(0xf974ccc374c059e0,32,58),(0x1dc083623d37643eec6,33,44),(0x133319a4cf3938d42d4,33,45),(0x1229f394e0e2bb9efe38,33,47),(0x11121105d0d11ebb2dcc,33,56),(0x436ddb524389baac27c,33,58),(0x38115d7587d5f68d5f6,36,38),(0x7049d82ffd1e12b87c,36,40),(0x1f1770c06de4ee83ca8,36,41),(0xae3aa1677f87a89066,38,46),(0x5e0df83f388205c48a,39,46),(0x12752a2a3167c490351,39,54),(0x213e41ac2b3e3ea1ccb,40,50),(0x57b9fc3aa99cd51167,40,53),(0x1d4c7cca7b769bc07f9,42,58),(0x1d91069101dd566f1fa,42,59),(0x155c0f205f0315445a30,43,43),(0xc1e3475286af51f2d561,45,51),(0x695771c110e3685a073,47,47),(0x2045b7024f18a1c7a48e,51,53),(0x1827ef18e1c57129749d,55,55),(0xbeddc68f747ec509ef1,56,56),(0x241d5ec075f8f032e7a8,57,57)]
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
theorem conclusion : AffineWireTree.Solves t16766 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16766

namespace W113Vega13.C00.N16768
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16768.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xbb97506142e000,0x120101001110,[.raw 2 0x37ddf57 25 0x1390223371e350f3219300a2f052e061a0218080f040d2815]⟩,⟨2,0x4b40b869480960,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,0x94fcbd299d120,0x110012001111,[.raw 2 0x35f7f55 8 0x136020b04013702]⟩,⟨2,0x8ee8f1eb9fec50,0x20110101100,[.raw 2 0x3fd775f 12 0x1380207040132020c020b06]⟩,⟨2,0x893712a3869400,0x1020110101100,[.raw 2 0x1fd775f 37 0x1a03823363235462b022601aa240e19301802171610100f160e01aa0c02891b0132020b04]⟩,⟨2,0x297910500716d0,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0x14529a109b46d0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x5116012658d8e0,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,0xa56508f8bfc780,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x1c79ea97aeb470,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x137020136020b04]⟩,⟨2,0x44d79a306d51f0,0x10012001111,[.raw 2 0x3df7f55 8 0x136020131020c04]⟩,⟨2,0x29882f2c1e2820,0x1001102111000,[.raw 2 0x1f5f57f 8 0x137020304012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16768.length) := [(0xfd4ec39fad9b20,1,26),(0xc96957e36032f90,1,44),(0x69e51f3e99c2b0,1,45),(0x38306a2eb9e52d0,1,54),(0x37583d70a515440,3,34),(0x76c5b6a54f41e0,11,13),(0x170a24ed3c690e0,11,14),(0x1c9753e00d61cc0,11,26),(0x3f5d015068f4dc0,11,33),(0x5157d97b38e890,11,45),(0x2b2575653ee9020,12,12),(0x23dee62dfdefb00,12,16),(0x2c4994ddd4f750,12,39),(0xf734479a6eb140,12,43),(0x87479bed5be4ee,13,24),(0x7246d464edec60,13,31),(0x2fdf8a0675661b0,13,46),(0x143636ce2e9f880,13,57),(0x2a7364cbcc6be0,14,16),(0x4d7dc7d97e437c,15,53),(0x12e2c7aef06e08,16,24),(0x1a22b725856dd0,16,46),(0x391f532f4f7a9c,16,53),(0x2fc9a422a7d220,16,54),(0xe1a7a20a209e60,17,36),(0x3d006f43f2aa18,17,53),(0x4400329fdd8d60,18,29),(0x820af89cfcd60,18,49),(0xa08cd2c443a7f0,18,55),(0x18a665a8df584b0,18,56),(0x4d22b76cbd057c,21,53),(0xdb7f6b3aa2be0c,23,53),(0xeadf4305d9f5f4,24,26),(0x6a6721cf18cba4,24,32),(0xb20ac478269450,24,33),(0x142b0889d08376a,24,35),(0x159261253f1c6,24,41),(0x3877aeb789b16,24,42),(0x10cabbe50cb2ea7,24,44),(0x7055e50eb5561c,24,45),(0x3593a1120d83bb,24,48),(0x14a039196991d8c,24,50),(0x32bc208ccdc20c4,24,52),(0x143f944914dc7e0,25,36),(0x2ad82f4fbc3000,26,26),(0x168a97743a102c0,26,36),(0xdec2894ebccce8,26,53),(0x22de70afdf69bd0,29,47),(0x65e8bf42f75fd0,31,51),(0x77bf9dfaa34448,31,53),(0x136bf183d9245e0,32,36),(0x1bc6597723e5c9c,32,53),(0x3e1058029a9144,33,53),(0x2efa87a37b296b0,34,46),(0x1b97a7a2bb94440,34,57),(0x995a7f29f2ab6a0,35,36),(0x3efb989b9a3f9e0,35,46),(0x6175a6a86773428,36,44),(0x4df1f20b4ab4208,36,47),(0xff4a9c74c651c8,36,54),(0xd943b399f6ff710,36,56),(0x2987c397208440,39,56),(0x35f64d7611b76,42,53),(0x2a589a98acd1ad0,44,46),(0xb00587766686f0,44,49),(0x6491e6f811bcf2,44,53),(0x3bb733fbbb6ba48,44,57),(0xc16643d68b3188,45,51),(0x176c1cb6bbf4788,46,49),(0x1976da7f55c1298,46,51),(0x610f0724b4193e8,46,56),(0x195f03c1c502898,47,57),(0x61eb365959eac0,49,49),(0x5467c143b9fd028,50,57),(0xa6cb7f29829e0,51,51),(0x2a950b5c805aeb8,51,54),(0x2df2b1d1d9028c8,51,57),(0x5123ddd176fdbe8,52,57),(0xdcb4bf18d0d608,53,56),(0x20c84ad63109ae8,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t16768 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16768

namespace W113Vega13.C00.N16770
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16770
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16770.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x1dd3172debb3e0eac4b9e,0x1000100111200,[.raw 2 0x1fdf57f 34 0x13a024b3501af334b3219317d2e01962d032702263c1f141d5a111e0e3c0d03c21b]⟩,⟨2,0x3a7e0789e83e8c06609c78,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13a02012b020b04]⟩,⟨2,0x12c9aac08d53765a41b600,0x1000200111100,[.raw 2 0x1fff55f 16 0x13a0201330131012b0224020b02030c]⟩,⟨2,0x32abb06aa3f756be060a82,0x1000100121100,[.raw 2 0x1fdf75f 21 0x13a020536053505330a3102210218060d0a010f11]⟩,⟨2,0x2c12a57f94d1a0af280126,0x20110101100,[.raw 2 0x3fd775f 12 0x1380207040132020c020b06]⟩,⟨2,0x29085fc7543479fd752936,0x1000110121100,[.raw 2 0x1fd775f 10 0x13a0207040132020b04]⟩,⟨2,0x23728de6ad036f97cedf44,0x1020110101100,[.raw 2 0x1fd775f 39 0x2ac3a01e1381936019635322d02f72b042a06260196241e1f5a183c10280f04f11b0132020b04]⟩,⟨2,0x1807469b339f297d61fa56,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x137020136020b04]⟩,⟨2,0x9a963c330ea242ba2fa5a,0x120101010001,[.raw 2 0x37dddfd 21 0x12f020a3a0a380535053305320127061a060d1411]⟩,⟨2,0xc96fcf01c934a9cc5d43e,0x111211000011,[.raw 2 0x3575ff5 16 0x1330131012b0224020b02030c013a02]⟩,⟨2,0x1435c516491ad298f619ec,0x1001010210001,[.raw 2 0x1f77dfd 23 0x139020a380535052c01270a230821021902130a011913]⟩,⟨2,0x1e0e18106a36fd60956b60,0x1001010211001,[.raw 2 0x1f77d7d 14 0x1390203040134012c012b020108]⟩,⟨2,0x11ff4b2d329260988efb2e,0x1100110200,[.raw 2 0x3f5f5ff 14 0x13a01330131060136020c020b06]⟩,⟨2,0x28e2ffded670285a72ade,0x120100110100,[.raw 2 0x37df5df 27 0xf3a0538053505340a3305310a2c021d0210060d0f15012b020304]⟩,⟨2,0x27eda076f6ba10889c5cea,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,0x3d224f402768f6f4b5ae4,0x1012011001011,[.raw 2 0x1df5f75 14 0x12b020304013a01330131020b08]⟩,⟨2,0x1010791610480f3db232e4,0x1110011001211,[.raw 2 0x15f5f75 14 0x136020c020b06013a0133013106]⟩,⟨2,0x111efcdc21a08fefa6ac9e,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0x10fa2db20a6d99c95d5e6,0x1010010201111,[.raw 2 0x1df7f55 21 0xa3a0535052d052b02210219041602100f11013102]⟩,⟨2,0x14f5c9f86661c8091772e2,0x10012001111,[.raw 2 0x3df7f55 8 0x136020131020c04]⟩,⟨2,0x61b8b570b87f41d5562ea,0x1021010101110,[.raw 2 0x1f77757 21 0xa3a0a380535053305320127061a060d1411012f02]⟩,⟨2,0x1b13dfe99027d9c72791c8,0x110101200110,[.raw 2 0x35ddfd7 14 0x134012c012b0201080139020304]⟩,⟨2,0x14dd2a3501722c005614e,0x10100201110,[.raw 2 0x3ddff57 21 0x1380201040535052c021902180212020e020d0a0f]⟩,⟨2,0xac70d06f5508c37927cf2,0x110101200100,[.raw 2 0x35ddfdf 14 0x134012c012b0601390203020106]⟩,⟨2,0xf138ebb2d2755fd551536,0x121001010011,[.raw 2 0x377ddf5 39 0x132020b0402ac3a01e1381936019635322d02f72b042a06260196241e1f5a183c10280f04f11b]⟩,⟨2,0x13702a9a6f481c3bc7f0a4,0x110210000111,[.raw 2 0x35f7fd5 12 0x1330224020b060137020304]⟩,⟨2,0x294b5caffe5eaaead3f22,0x1021011001011,[.raw 2 0x1f75f75 27 0x12b0203040f3a0538053505340a3305310a2c021d0210060d0f15]⟩,⟨2,0x36cdbedd712d67f6393bc,0x11001020011,[.raw 2 0x3d7dff5 10 0x13202013a020b020706]⟩,⟨2,0x103dc73cbb84aba359b18c,0x1000100211110,[.raw 2 0x1fdfd57 25 0x13a0201040a3819364b3519336431022804191015180e7d13]⟩,⟨2,0x16ca97f7446c85787116e,0x111011200001,[.raw 2 0x3575ffd 25 0xa3819364b3519336431022804191015180e7d13013a020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16770.length) := [(0x19b48acf37bdcb88949f78,3,38),(0x1cb21b3b844dd7b215db7e,3,40),(0x452490c640afa173537d0,3,41),(0x5ad4c381918f80f8319f0,13,39),(0x3fc0c67ef78a389d5a0116,13,43),(0x203363b166b87418874b28,14,14),(0x2779e63d93cd66b8aacdc,14,39),(0xb71abd139a8e5cbb9009a,14,43),(0x11e419fe410bc86dd43d6c,16,16),(0x3c0db8ee300fecc52e0ae4,16,26),(0x1f32aa57bd5641cf535b24,16,31),(0xa171de363a0443a4a9968,16,33),(0x537bf151f2f494b8b07358,16,45),(0x1ca9caa01d7e3d81c32cfc,16,54),(0x4ccfacdeaf7d6c14ee386,17,39),(0x133836fb235d03325f7c,18,25),(0x385f05fcfee536f6aa520c,18,49),(0xaea7983f048cc04ec9a388,19,58),(0x13669b973384b23311b53a,21,53),(0x22c29fe33ba3738005f722,23,53),(0x1ec705d5125ded68007450,24,25),(0xfb17105a32ce59579e02e4,24,46),(0x1e3edd9bfbc7931106b524,24,53),(0x11c16797285388a2940d5e0,24,56),(0x547b772a048a55e63d7a0c,25,43),(0x2e62b20b1a8167c3f53a42,25,53),(0x2afb9e0d9bc1827cde1e20,25,57),(0x65be5a2c9fa27ac5432a,26,39),(0x5b0b629d7534eed9b0724,27,56),(0x2ae49a9180c771a4069a20,29,29),(0x4854fa242d8f26de5b01f8,29,30),(0x12d1998a80148ae081664c,29,32),(0x15f82fced72f8bd132df8c,29,33),(0xe1945eff3bd02c66980396,29,49),(0x79f42b17f0d3462469430a,29,50),(0x356281a45fa3cd9ea862f4,30,46),(0x215a8b59903982fbea2e2,30,53),(0x702adcb5fc93a32cab9e82,30,56),(0x869d78917e6aaac294532a,31,46),(0x6d053c867558b8f87a5008,31,51),(0x69c5b45c0d9ea6c3b57c0e,31,53),(0x6321649f52fb2bad859076,31,54),(0x2a1d7e0f1e1c73c204d22b4,32,36),(0xa24483c7bacb26aa5d4a,32,39),(0x5d093f04e4c38f0eeedfa,35,39),(0x12dc3715e20157466bbf63,38,53),(0x1347d0b11272695f5f249d,38,58),(0x19ddbf1afa98928fd12ab,39,39),(0x1a5dbf865440ed0bac63d6,39,44),(0x14b06122457e99a79b5c4c,39,45),(0x202d821b7117b8eb6d9887,39,50),(0xa87572d229bfa6d0a9ce,39,51),(0x40ceb8636d1a44e7205fb,39,52),(0x1f8809edc38478ad39f8a2,39,58),(0x93b3964187fd52efc9e8c,40,50),(0x10863ad8aaca97160366c9,41,46),(0x61a0144852677b13b1368,41,53),(0x1b52f27a313d83de06b7f,41,56),(0xa91a83a5a885a8f520bde,42,46),(0xca0dfb02dc826c709c3e4,42,53),(0xef9b1993c721da07623f1,42,58),(0x14c9c744dcc0bcbb8af444,49,56)]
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
theorem conclusion : AffineWireTree.Solves t16770 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16770

namespace W113Vega13.C00.N16773
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16773
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16773.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1436a26d925cb08a8,0x1020110101100,[.raw 2 0x1fd775f 41 0x4d83b01e139079d3802c52b022a0b27162608cc240182190182181417280f09e219013b0132013106]⟩,⟨2,0x2c1785a5700cb7850,0x111021000011,[.raw 2 0x357dff5 10 0x13a02013c013b013706]⟩,⟨2,0x673b1bf54beffb3d8,0x20110101100,[.raw 2 0x3fd775f 42 0x8813c07843802933501fa3301962f048d2b052a04281527321f0a18640f0d8b19023b01370132013108]⟩,⟨2,0x72e83955bd65dd348,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13c013b013706013a02]⟩,⟨2,0x135d7c1940d8b22e0,0x1000110121100,[.raw 2 0x1fd775f 14 0x13c013b013706013b0132013106]⟩,⟨2,0x18f922db2ed76dea2,0x1110010001211,[.raw 2 0x15f7f75 27 0x13b0205380f3705360a330a320531052e0f2c021f041804111e17]⟩,⟨2,0x22f17836905964ce0,0x121011000011,[.raw 2 0x3775ff5 12 0x13a02013b01380137020408]⟩,⟨2,0x4e051578f04f14722,0x2110010001111,[.raw 2 0x35f7f55 6 0x13b02013702]⟩,⟨2,0x41470f6c98b1b6ab8,0x110012001111,[.raw 2 0x35f7f55 10 0x13b0136013106013702]⟩,⟨2,0x18453ff78e3995248,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,0x31104e11718ad4d58,0x1001010210001,[.raw 2 0x1f77dfd 23 0x139020a380535052c01270a230821021902130a011913]⟩,⟨2,0x114794cce10a5e1e0,0x110210001111,[.raw 2 0x35f7f55 14 0x13b01330131022402030a013702]⟩,⟨2,0x570f65b760d73660,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0x12d072ef0e4695bfc,0x1120010001111,[.raw 2 0x17f7f55 30 0x13b02323c01e1384b3701fa3264310729012707260a1b0a190a1702f717]⟩,⟨2,0x3b6e652d9b0675518,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013b0137012e020308]⟩,⟨2,0x6ab0b6f678c7a0e8,0x110101201110,[.raw 2 0x35ddf57 23 0xa380535052c01270a230821021902130a011913013902]⟩,⟨2,0x2a1677b49435a2190,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16773.length) := [(0xf2e2d6c8c25379460,1,15),(0x1ca31d6ecb775fb840,1,17),(0xffb65223ac8eb6d70,1,19),(0xfaf0a05a5e26a8410,1,24),(0x165a024b4833396f0,1,29),(0x183e22f0d1a31bc360,1,33),(0x35aa6b18aa0847b10,1,42),(0x254101fb4f466497b0,1,44),(0x445b2f5a46da57e910,3,13),(0x47a979a97cc9c9ea0,3,24),(0x592bf9c821fcebec8,3,38),(0x1144ac1c18807a9fe8,13,46),(0x4d8d226a1735bbdd8,13,54),(0x1113d37a031e22f400,13,56),(0x9953859a540769650,13,59),(0x1d5d56b32f6cf9400,15,36),(0x118cb3bcf964685418,15,59),(0xea309fb37d1b4798,16,44),(0x10de74ec53b962dad8,16,56),(0x6012e87098235b842,16,59),(0x5eaa9b4eda85c9ba0,17,49),(0x1ac6cf11b2f37afe0,17,60),(0x9052c2cec3681c548,18,53),(0x1116ef8e2f28fccbd0,19,36),(0x18fc4858ce3d051ba,22,59),(0x37ec1574a35d683e0,24,25),(0x4af67ea4689a075b0,24,26),(0xe42533a52d5a706b0,24,56),(0x5aab3b239489ebd50,25,25),(0x6dfafffe26e385018,25,43),(0x7b0e9ca43f41bd5b0,25,51),(0x32205e9ce46df0dd0,25,57),(0x5957f0429ce653978,25,60),(0x8248d91917c39e46,26,59),(0xc90277102c5679d58,26,60),(0x172a648921140da48,29,44),(0x2bf9a7d83f971b400,29,49),(0x4965e5ce02616c40,29,50),(0x95f9e8d6a22df1ef4,30,59),(0xa42a0b287280c8998,31,50),(0xa002bfe9997ec5800,31,56),(0x2599499b55feb65d8,31,59),(0xaf45336ae2934ee40,33,36),(0x5da62552d21202818,33,49),(0x1c5beb57375cedd4f8,34,36),(0x4497f97eb49b2ab08,35,51),(0x20c513958537040ee8,36,36),(0x10e9e92da64d1b5a08,36,44),(0x37dde4f1e37824ffc,36,47),(0x6699c7479f427de22c,36,50),(0x14ff19de69f437e7e4,36,56),(0x6cbef0a16766ea384c,36,57),(0x3f37923f6006f53468,36,60),(0x5e73c4bdd720250,39,39),(0x1bb07f7b875e588d4,39,44),(0x227f915cd2ca7c984,39,46),(0x2bc38c77801828358,39,54),(0x1383986e4a4bed104,39,56),(0xf9050f0c9dfe96b4,40,56),(0xb993dba9eac6b2bb8,44,49),(0x986cbd61cb3eb60d4,44,60),(0x383b89556bf0ccd54,45,46),(0x1ae860d356e36b80ed,45,59),(0x14c0cca3e9cc224c90,46,51),(0x226f3ef74b65109230,46,53),(0x2653c0184f8db52564,49,56),(0x672719d587016a1c,50,53),(0xe418283940b7d6dd4,50,58),(0xbefda195ebc62749c,51,54),(0x2e1033665295a8a97,51,59),(0x693e547236e998f9c,53,53),(0x12ebb1e0e76f7fe0f8,53,54),(0x4e856c47a4a61ae28,54,59),(0xe0e539f6b2b80d590,54,60),(0x547998ab1235fce12c,56,60)]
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
theorem conclusion : AffineWireTree.Solves t16773 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16773

namespace W113Vega13.C00.N16774
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16774
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16774.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,3241,0x1001010110002,[.raw 2 0x1f775ff 21 0x139020a3c0538052e0a240421041f02110a031411]⟩,⟨2,0x24ae8,0x1001010111002,[.raw 2 0x1f7757f 25 0x139020304193c05380f33052e0f2c28240421041f02112313]⟩,⟨2,0x3027c,0x121011000011,[.raw 2 0x3775ff5 12 0x13a02013b01380137020408]⟩,⟨2,0x26837,0x1020110101100,[.raw 2 0x1fd775f 41 0x4d83b01e139079d3802c52b022a0b27162608cc240182190182181417280f09e219013b0132013106]⟩,⟨2,37598,0x10110201100,[.raw 2 0x3dd7f5f 16 0x138020704013c0139012c020302010a]⟩,⟨2,2763,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,79899,0x2110111100,[.raw 2 0x3fd755f 19 0x536053505330a31022108180a010f0f013c02]⟩,⟨2,5607,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,0x43553,0x110101001112,[.raw 2 0x35ddf57 21 0xa3c0538052e0a240421041f02110a031411013902]⟩,⟨2,38575,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,51280,0x1021011010011,[.raw 2 0x1f75df5 19 0x5320a2b022102190218020f020d0f0f013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16774.length) := [(22449,0,0),(45742,0,1),(46180,0,2),(45726,0,3),(44658,0,4),(46373,0,5),(45927,0,6),(45971,0,7),(45566,0,8),(45722,0,9),(45647,0,10),(46209,0,11),(45603,0,12),(22485,1,1),(45659,1,2),(45691,1,3),(45568,1,4),(45615,1,5),(45745,1,6),(45637,1,7),(46491,1,8),(44910,1,9),(45904,1,10),(45648,1,11),(45585,1,12),(0x24b32,1,14),(0x153a8a,1,24),(0x1a91c,1,33),(0x3eb1ef,1,44),(0xdc54a,1,47),(7734,1,50),(0xa1387,1,51),(0x2dd306,1,54),(0x344e06,1,60),(22290,2,2),(45670,2,3),(46272,2,4),(46346,2,5),(45389,2,6),(45701,2,7),(44968,2,8),(44868,2,9),(45977,2,10),(45003,2,11),(46687,2,12),(0x47a83f,3,3),(45736,3,4),(45720,3,5),(45697,3,6),(45699,3,7),(45686,3,8),(45694,3,9),(45715,3,10),(0x2fd537,3,11),(45721,3,12),(0x8b3e6,3,15),(0x2f88a,3,16),(12352,3,17),(0xc7c02,3,24),(0xc920e,3,32),(0x97725,3,49),(22159,4,4),(46678,4,5),(45963,4,6),(45959,4,7),(45581,4,8),(45538,4,9),(45673,4,10),(46347,4,11),(45603,4,12),(22028,5,5),(45704,5,6),(45399,5,7),(46784,5,8),(46627,5,9),(45361,5,10),(45707,5,11),(44741,5,12),(22830,6,6),(45688,6,7),(45559,6,8),(45563,6,9),(45768,6,10),(45484,6,11),(45954,6,12),(22800,7,7),(45878,7,8),(45729,7,9),(45707,7,10),(45621,7,11),(45576,7,12),(22053,8,8),(45763,8,9),(45799,8,10),(45509,8,11),(46680,8,12),(22028,9,9),(46163,9,10),(45279,9,11),(46421,9,12),(22831,10,10),(45868,10,11),(45475,10,12),(22583,11,11),(46225,11,12),(4664,11,44),(0x4216a,11,54),(22339,12,12),(92719,13,36),(0x20857,13,46),(0x4c671,13,56),(0x9a092,13,60),(73623,16,25),(0x4221d,16,56),(0x36f27,16,59),(0x170324,17,36),(0x17c59b,24,35),(0xd8522,24,36),(20567,24,39),(55064,24,44),(0x301d2,24,54),(0xa8182,24,56),(30958,24,59),(0x61ef8,24,60),(94710,25,46),(0x2f1aa,25,53),(0x2d038,25,57),(1132,26,39),(40831,29,33),(0x227d4,29,44),(0x4455b,29,54),(0xe07d5,31,56),(0x1933f,31,59),(0x2be31,31,60),(56783,32,56),(0x54bfd,33,36),(0x256f7,33,56),(65736,33,59),(45944,35,46),(77535,36,39),(0x12fe8d,36,44),(0x194787,36,50),(79025,36,55),(21419,36,56),(0x1e17f3,36,59),(0x6ba0d,36,60),(41299,39,46),(25202,39,56),(11131,39,59),(32640,39,60),(7377,44,49),(0xf99a6,44,52),(0x359c5,44,60),(33291,45,46),(14341,45,60),(0x3dee7,46,59),(0xa47ab,47,56),(0x2a140,49,54),(0x1c027e,49,60),(74302,51,54),(0x1417c3,54,60),(0x2d7c4,56,56),(0x505c8,56,59),(0xdb44d,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x26692,![0,0,3,0,1,-4,1,0,3,3,-1,1,-3]),(828,![3,0,31,0,6,-40,6,-5,31,31,-10,13,-34]),(74938,![1,0,-3,0,-3,1,-1,4,0,1,0,-3,-4]),(279,![30,-1,-19,0,40,-20,-9,-7,3,-3,0,-22,7]),(1063,![1,38,0,0,7,1,0,3,-39,40,-9,3,6])]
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
theorem conclusion : AffineWireTree.Solves t16774 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16774

namespace W113Vega13.C00.N16776
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16776
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16776.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x5062cf2a40e36b002e5ac8,0x1002100111100,[.raw 2 0x1fdf55f 12 0x13c01370133020308013a02]⟩,⟨2,0x6aaaf5ff981d6db8c3f628,0x20110101100,[.raw 2 0x3fd775f 14 0x138020704023c013a0132012b08]⟩,⟨2,0x5fc78b7e660f38c1be048,0x120100110100,[.raw 2 0x37df5df 27 0x143c0a3b0a3805350f330532052f0a2c0410060d1415012b020304]⟩,⟨2,0xb1ec4745fd3a9e9bbbd80,0x110211001011,[.raw 2 0x35f5f75 14 0x13a0224020306013c0137013306]⟩,⟨2,0x4ac07e17834f9e15b0620,0x1001102111000,[.raw 2 0x1f5f57f 8 0x137020304012d02]⟩,⟨2,0x16c3d6ae6fcb1f77316ed0,0x1001100110200,[.raw 2 0x1f5f5ff 14 0x13c0137013306013c013a013606]⟩,⟨2,0x168ee658b228a4e7502ff0,0x11011000211,[.raw 2 0x3d75ff5 26 0x373b6936693319320126141b0a190a150a11160e01eb15013c02]⟩,⟨2,0x29c47606996bf069b25548,0x11211000011,[.raw 2 0x3d75ff5 33 0x373b0f3a14352833142e5f2b0127018224101f1a1d12180212460301821b013c02]⟩,⟨2,0x1586526276d0ce6b9d43e0,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,0x249dfc677f6da46dde1f68,0x110012001111,[.raw 2 0x35f7f55 10 0x13c013a013606013702]⟩,⟨2,0x704fa2fa36cfca5a8fde8,0x112011000011,[.raw 2 0x35f5ff5 12 0x13a02013c01370133020308]⟩,⟨2,0x66a3799c9f710110f0708,0x1110210001111,[.raw 2 0x15f7f55 14 0x13c013a0130022402030a013b02]⟩,⟨2,0x16a20f85afb65f8e758ec8,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13702013c013a013606]⟩,⟨2,0xb8e394a0d9f6f38747ad0,0x110101011002,[.raw 2 0x35ddd7f 12 0x12f020304013c012e012b06]⟩,⟨2,0x18659b0af337d0f3841418,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013c012e012b020308]⟩,⟨2,0x38c8c47c9c9e9324b3d68,0x1110210000111,[.raw 2 0x15f7fd5 14 0x13c013a0130022408013b020304]⟩,⟨2,0x17e397b906b48a02ac0620,0x110101201110,[.raw 2 0x35ddf57 23 0xa380535052c01270a230821021902130a011913013902]⟩,⟨2,0x178866f77581f7d4e1b108,0x1001010210011,[.raw 2 0x1f77df5 29 0x1390201040f380a360a340a2f0a2d052c01270a230420061202112d17]⟩,⟨2,0x88437a7eac582411dc188,0x1101210010,[.raw 2 0x3f5ddf7 29 0x13b02010401a53c0539053837366e353230052b02281415180e01a515]⟩,⟨2,0xc6aed2f21187281b5f918,0x1100100211110,[.raw 2 0x17dfd57 30 0x13c02010401ff3b23392338553601aa353233232b04282815300e02b115]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16776.length) := [(0xe931844207ab78a51920,1,15),(0x3118fd696fe62968830840,1,24),(0x308c64e0dde8d56c092b70,1,26),(0x42f8ec388f5df49b2b3c10,1,31),(0xde420e40677698ea85f18,1,41),(0x601e1eddbfedb47e47c2e0,3,13),(0x4ac87e5918effda0e17c10,3,26),(0xc0383e48479212ddda8240,3,33),(0x374eec65fd692687a5ca48,3,38),(0x595db6480ec19e8cb15e8,13,43),(0x510ffcfce52b7b563deb58,13,51),(0x32aed8df10ec1bb8ff5ec8,16,46),(0x92771ee0bec5f2a47a4610,16,54),(0x1c42c68ab93ba1d23a020,16,56),(0x4d88ba40d270dc63c3b4ce,16,60),(0x45a35aa0eb09dcf67f38e6,17,60),(0x4db036070fa8350fade8f0,18,50),(0x352b513f55eac15cc2d3b0,18,54),(0x6e2c7bc0ef22e1f90bc38,19,54),(0x8f8f03d64683b04f762948,19,59),(0x6fa2afa9e45aae5ff9da40,23,56),(0x1a9b8f64713d6272736830,24,25),(0x3a5f1ecad9e44fe7338bd0,24,26),(0x43b8cbaf6f0d2ea2c748d0,24,46),(0x457b4214a4204381f48d50,24,50),(0xc3fdbf8dec2fe503545088,24,53),(0xfef5145c5bbaa0df001580,24,56),(0x15c58a7e7409afd117bc58,24,60),(0xb5824857be72ecf1abc5d8,25,43),(0x270db3e20181570aba59b0,25,46),(0x58fab4ac6e6f63a3f1a128,25,51),(0x6fad054210a1d96cb4c880,25,53),(0x2a702bc14b11b716c15c58,25,57),(0x9ac880a10dae963bf65140,26,36),(0x6131ebdf227062503ea60,29,29),(0x1d4d05a6da521b789fd1a8,29,50),(0x5c79585dcd739824d96ed8,30,46),(0x96eca1efa5214b4da1b48,30,53),(0x374055c15597f1a535d000,30,56),(0x13482586298895f8b731c0,31,45),(0x54edf20f4c20038e8fea20,31,46),(0xcca26980b4315f2fd44db0,31,50),(0x98392e5722ac05d9e33898,31,53),(0x16401671f3e45d61f72400,31,56),(0x1a633b5650de7c6ca392250,32,36),(0x15b3cb21e70392b7a600c30,33,36),(0xd5df2c2d56109064083d0,33,60),(0x17334310c1eadc28afdfa8,36,41),(0x49cb15e739f287ff93d288,36,53),(0x28d7852dc121aac90c1188,36,56),(0x9f27f251074a33d1b9c4,39,39),(0x1c4ce1b0e5830c2886f40,39,44),(0x19b2fd8ca6524ca3ae3140,39,45),(0x14cfe0e8ba0901e62b7010,39,50),(0xfb945ee7e9e96e2dfe88,39,54),(0x4dc110c576f5c5cd2347c,39,56),(0x1c4e036d323ec54fcd81a5,39,60),(0x45d51b345f1221ba7bde8,40,56),(0x77a5b4d8373e444e91390,41,53),(0x595bc055b86617dcd44c4,42,56),(0xebccbf31a184b00b18cb54,44,56),(0x104a3c28425da450062d060,45,51),(0x7a6c981e67ac5debdf357c,46,46),(0xb9c07391147d9f2c2ec1c4,48,54),(0xef346264553471cdd4bf6c,50,58),(0x6a77cdf23e9da8ce4a0fc4,51,53),(0xc34ea7be87283be5d7a610,53,53),(0x2a8d1eff9f4b4e06b8c800,53,59),(0xfb006472f0c5f067f858a4,56,56),(0xeab2ce0cddc67552b630c,56,59),(0x1081cf800ea18af02e70d4c,59,59),(0x7c87deee91a6eac219fa75,60,60)]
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
theorem conclusion : AffineWireTree.Solves t16776 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16776

namespace W113Vega13.C00.N16778
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16778
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16778.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x194e5b7741f022,0x20110101100,[.raw 2 0x3fd775f 27 0xa3c0f380535052d0a24021e0618020f1911013d01390132020b08]⟩,⟨2,0x144646e388e690,0x21011000011,[.raw 2 0x3f75ff5 12 0x13c02013d01390134020408]⟩,⟨2,0x18e2217cfb9706,0x11012000011,[.raw 2 0x3d77ff5 12 0x13c02013d0139012c020308]⟩,⟨2,0xec1d19a727296,0x1020110101100,[.raw 2 0x1fd775f 34 0x323d55395a3823360f35232b02266424141802171610020f080e01a01b0132020b04]⟩,⟨2,0x487ef460074fc,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13702012d020304]⟩,⟨2,0x2c82dffe85a6c,0x110101201110,[.raw 2 0x35ddf57 29 0xf3d053b1e3805350531052e02273c2316210c1e0a130a015f19013902]⟩,⟨2,0x6bfd0a388afad,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,0x264391c959d2f,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013702]⟩,⟨2,0x8b8b9fbb30c6f,0x110101000112,[.raw 2 0x35ddfd7 12 0x13d012f012e060139020304]⟩,⟨2,0x14eae285ff4395,0x110101001112,[.raw 2 0x35ddf57 12 0x13d012f012e020308013902]⟩,⟨2,0x614e3f769b3f2,0x1001010110002,[.raw 2 0x1f775ff 12 0x13902013d012f012e020308]⟩,⟨2,0x103e439d884e92,0x1001010111002,[.raw 2 0x1f7757f 12 0x139020304013d012f012e06]⟩,⟨2,0x136c2996e8ef2,0x1001010210001,[.raw 2 0x1f77dfd 29 0x139020f3d053b1e3805350531052e02273c2316210c1e0a130a015f19]⟩,⟨2,0x36c0dbc83079e,0x110101200110,[.raw 2 0x35ddfd7 29 0xf3d0f3c0a3a14380f32052e232c0a2306130c10020e2d170139020304]⟩,⟨2,0xcd20b7a6b4b34,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013d0139012e020308]⟩,⟨2,0x28bb464db6ca,0x10012001111,[.raw 2 0x3df7f55 8 0x136020137020b04]⟩,⟨2,0x52700010621a6,0x1121001010011,[.raw 2 0x177ddf5 27 0x13d01390132020b080a3c0f380535052d0a24021e0618020f1911]⟩,⟨2,0x598957ddd6098,0x110210001111,[.raw 2 0x35f7f55 12 0x1330224020b020308013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16778.length) := [(0x7e25e83312f628,1,14),(0x79e402df53ee0,1,24),(0xdb0ffc3f43d60,1,26),(0x11b8b5cdc64793c,1,44),(0x13cb76a15686842,1,54),(0x6e87ffe7f2e08,3,28),(0x5dbc93d5436d8,3,32),(0x24f0db988445d4,3,33),(0x1bc776ab1ea8d4,3,50),(0x2560fb75c717d4,3,56),(0x4fbc87a235e52c,4,26),(0x613b22f6ecc7cc,11,14),(0x36e2716325394,11,24),(0x19a88300e01d08,11,27),(0x1c4aabe103476c,11,31),(0xc93580563f0338,11,33),(0x2d58be4463258,11,51),(0x534709b0874d68,13,36),(0x26c31d4bbfed8c,13,46),(0x4923b80e38cda8,14,36),(0x2567f5534bdb08,15,36),(0x5378b0dd1393cc,15,61),(0x94eaed4508a7c,16,26),(0x71a96ea125b7fc,16,35),(0x41faf559cba9e,16,44),(0x1b72c152ef7968,16,46),(0xc3eb08972c5d4,16,56),(0x129a5ea3acfc34,16,61),(0x206e804d3bd16e,18,59),(0x1981aa5b2551f2,19,44),(0x4dfd3a754c76ce,23,61),(0x8fad7fbad9694,24,26),(0x2349d6e75c0730,24,35),(0x4debda6c03ef00,24,46),(0x313fb385760bca,24,50),(0x5cc386f3f6802,24,51),(0x363d4e42bfd2b4,24,52),(0x8af1224a8a53f2,24,53),(0x6dc529759578b6,25,53),(0x22f58d6ca64976,25,57),(0x16bae1d75cd1c,26,26),(0x1ac530bc4c161c,29,31),(0xa8a34137d0402,29,44),(0x14fbdb75eb3f0,29,45),(0x1103e0c41a005e,29,47),(0x2a2b0379bc2a24,31,51),(0x4ca6c52bf7ad12,31,52),(0x3fd7824c7ed66,31,61),(0x27fde67965144c,32,36),(0x4729e8f703ba8,33,33),(0x10f138e92a7ee2,33,61),(0x389c28ab2a31e2,34,44),(0x5b0cdb6a50e92c,35,36),(0x424fa0642a17be,36,47),(0x28c930cc5290f6,36,55),(0x1f4e356a9d9e372,36,56),(0x78c7d54b36a7a2,36,57),(0xed4d66182d6c2,36,61),(0xe322afbaaf7,39,39),(0x24c41233cc762,39,46),(0x513ee30ca648,39,53),(0x144b94b6df8e,39,56),(0xb9c17584a558,39,59),(0x980319fb53b9dd,44,56),(0xbf73ecf2ecffd2,45,51),(0x3cf1cd69bfbe17,46,59),(0x1220b4f27c42ad,47,47),(0xc4568506868c23,53,53),(0x3a1fe0d22c04f9,53,54),(0x21f76dbfe15050,53,56),(0xcbda821eb0f3a,54,56),(0x3538636e186ce1,56,61),(0x3b4a3589ecafab,59,59),(0x4cec0de7ae76f2,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t16778 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16778

namespace W113Vega13.C00.N16780
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16780
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16780.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x52b71af9897835f3cab54,0x120011000011,[.raw 2 0x37f5ff5 21 0x13e0205380532021d021802160211020f0a0c0a11]⟩,⟨2,0x606bce216fb66e8dc7528,0x110021000011,[.raw 2 0x35fdff5 22 0x13e02012a01290128012701261421141a461801af11]⟩,⟨2,0x1aae755d50ea7632dcd1e,0x110012000011,[.raw 2 0x35f7ff5 17 0x13e020a37053602210218021604110f0d]⟩,⟨2,0x248b7c08025604734715e,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0xa359677007a38b1d898,0x1120111100,[.raw 2 0x3f5f55f 21 0x53d053305310221021e06180a030f0f013e020c04]⟩,⟨2,0x1401831768afcca5ecf6,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013e02]⟩,⟨2,0x145ff29c29b3828a4168,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x212f3a812685e14f39902,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x3b2dfa33e943211722,0x1120110100,[.raw 2 0x3f5f5df 30 0x1e3e373d1e3b6e336e2c01290a1e161d58180c1001dc15013e020c020306]⟩,⟨2,0x501ed1bd358e453814ce6,0x20110101100,[.raw 2 0x3fd775f 35 0x733e193d323c02893832361935012a0229141f141e60181e0f02ed190132020c020b06]⟩,⟨2,0x3028c103efb7fd6c84b0,0x1020110100100,[.raw 2 0x1fd77df 33 0xf3e05390f380a370a30052c0a2404180210020f020e0a0c14190132020b020306]⟩,⟨2,0x1d579f3c675bd5b4c1be0,0x1020110101100,[.raw 2 0x1fd775f 31 0x143e323805360a2b0a2402190c1806170610080f060e320c41190132020b04]⟩,⟨2,0x13f50828c5d21d749eb0c,0x12010000111,[.raw 2 0x3df7fd5 10 0x133020131020c020306]⟩,⟨2,0x1a9d8548ad67f5bfd908,0x110210001111,[.raw 2 0x35f7f55 12 0x1330224020b020308013702]⟩,⟨2,0x73d818a4f088e43588a8,0x11010000211,[.raw 2 0x3d77ff5 10 0x13302012c020c020306]⟩,⟨2,0x8b459d640563e7a7d4ce,0x1010210001,[.raw 2 0x3f77dfd 30 0x13d020f3e28380a36032732231a21042006190e1306110a1001960c6419]⟩,⟨2,0x1247ff744f252f1f7ae50,0x1001010210001,[.raw 2 0x1f77dfd 23 0x139020a3e23380227322314210a1e0a13041114015513]⟩,⟨2,0xb5ad4994e1f1b06b088,0x121001010011,[.raw 2 0x377ddf5 31 0x132020b04143e323805360a2b0a2402190c1806170610080f060e320c4119]⟩,⟨2,0x3b198e1206fbf6daf7e4,0x1121001010011,[.raw 2 0x177ddf5 35 0x132020c020b06733e193d323c02893832361935012a0229141f141e60181e0f02ed19]⟩,⟨2,0x6d0c94c7a36d43d9d7ec,0x10010200111,[.raw 2 0x3df7fd5 33 0xa3e0a390f3805320530052e052d052c0221021a0219041014190131020c020306]⟩,⟨2,0x2ab1603f93a36f4ea526a,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13702012d020304]⟩,⟨2,0x2f2d79ed85e74506df80,0x1001101210000,[.raw 2 0x1f5ddff 30 0x137025f350534462e052d0127322326210820141a1c10080e0a0d01aa19]⟩,⟨2,0x600462043221752ef4bc,0x21010000111,[.raw 2 0x3f77fd5 16 0x13302013e01370134020c020402030c]⟩,⟨2,0x462751bb76ed7b6f7a3e,0x1010210011,[.raw 2 0x3f77df5 31 0x13d0201043c3e55381936012a01271e20141218110a100a0e028e0c01a017]⟩,⟨2,0x1301ab813ff5fe896b856,0x1110101210000,[.raw 2 0x15dddff 16 0x13e01370134020c02040a012e020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16780.length) := [(0x2a976d88a3e51a8721c9a,1,38),(0x17b06e64d7aeb483f128a,1,42),(0xe1a98e81c4c3c2cfa9c2,3,40),(0x1781a8d8f11693c2dda4,3,41),(0x21afb053f577eaa3b458e,12,38),(0xa1a7ff07ef3c80e99b96,12,39),(0x355db316877610cdbb7c8,13,18),(0x3468cec5c322f3a99614,13,31),(0xd1d5ec2417d09b46089e4,13,48),(0x5573f7b39cae8104c9bc2,13,51),(0x4378e3bde5ac69e4b070,14,14),(0xf63c051fe1d9d6c9973c,15,46),(0x13ab3c0b5ea31a7e0adb6,15,48),(0x6b97827e78c5a764aae8,16,24),(0x22c771d1802fc7df041e4,16,26),(0xd0fdbdaa983e48e0648c,16,31),(0x68a65e6f5690ffae63e8,16,33),(0x47927958266eabf730578,16,36),(0x77ae59f01acdddbd6d8,17,17),(0x2e049b805f3ffdb8a249c,17,19),(0x4a510c2bf0903d822df4,17,39),(0x4d6beda78b3160838496,17,50),(0x22c88cede705a3f6a428,18,19),(0x84932c525c550a0128d4,18,29),(0x4aac5be1a6ae191c8e6,18,41),(0x3d486980dc7c60def354,18,53),(0x6d24fcbe8f4c65ec4e90,19,19),(0xb0c03f972bf26a01e91c,19,55),(0x4f2c7b03d56ec940e13dc,20,26),(0x1cdbe13d066c777cc5c42,22,61),(0xd090f985245060b3071c,23,34),(0x1fb978473c4d911872814,23,56),(0x45403bf93e9213627f890,23,57),(0x3f089da60f3246c7c9894,24,26),(0xf4c3a5faba34280e19f4,24,29),(0x1274e4ddb397378d324df4,24,34),(0x2c1d32d2510f6a7baced8,24,48),(0x9343d9cfd3879adcb4bd8,24,50),(0x1ac17a33e947ae52ebd6fe,24,56),(0x1cded7e337fef8a2cfe44,25,26),(0x22b5d014af6d5b2ecf054,26,26),(0x5d2abbbea55f79f9f88ac,26,31),(0x40b167641dd742bd790e,26,42),(0x3452734ab3d9b25028ec2,26,46),(0x9b710020d150aaec27ec,27,29),(0x105d1895af570299abc1c,27,50),(0xa5e412b3303e3bd0ec55c,27,62),(0x33f3dc20ccb0b68194a8c,29,29),(0xb59356f6a156e079ce84,29,47),(0x88d8497a693340d9a7144,30,56),(0xe3507485bd4fef878c48a,31,50),(0x8d0e6f1e231f9187ab192,31,52),(0x302c5d7f128a797250048,33,33),(0x1f193ccdab74f0d381868,36,41),(0x3286eaae8678a2030bbc,38,48),(0x2f8977683771e07f2697,39,44),(0xbfb5061d3c79902a7eb9,39,50),(0xa57f1cdcd35c67f81ec4,39,52),(0x15a8a23d3f38ac192004b,39,62),(0x9924aa523e0cee4ee90b,40,56),(0x4682671b204d8d1142fc,40,62),(0x54f844b5e64010e462fd,41,46),(0x3979da319e081efe0195,41,56),(0x2c7dddc0d0b013715750,42,52),(0x218bc48fc8b6ed8d63cad,42,56),(0x3526dabff772f57b5b2a3,53,53),(0x65779af8cb3344f02e69a,61,61)]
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
theorem conclusion : AffineWireTree.Solves t16780 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16780

namespace W113Vega13.C00.N16781
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16781
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16781.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,49185,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13e02013a02]⟩,⟨2,398,0x1102100111100,[.raw 2 0x17df55f 8 0x13e020b04013c02]⟩,⟨2,0x2e11f,0x20110101100,[.raw 2 0x3fd775f 25 0xa3c0f380535052d0a24021e0618020f19110132020c020b06]⟩,⟨2,0x30544,0x12011000011,[.raw 2 0x3df5ff5 8 0x13c02013e020b04]⟩,⟨2,9343,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,54035,0x110011000211,[.raw 2 0x35f5ff5 6 0x12d02013e02]⟩,⟨2,13684,0x112011000011,[.raw 2 0x35f5ff5 6 0x13a02013e02]⟩,⟨2,19738,0x1020110101100,[.raw 2 0x1fd775f 34 0x23395a3823360f35232b02276424141802170210160f080e640c01a01b0132020b04]⟩,⟨2,19022,0x1120100111100,[.raw 2 0x17df55f 10 0x134020c020406013c02]⟩,⟨2,87368,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13702012d020304]⟩,⟨2,21647,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13e02012d02]⟩,⟨2,40285,0x1001010210001,[.raw 2 0x1f77dfd 23 0x139020a380535052c01270a230821021902130a011913]⟩,⟨2,86798,0x110101201110,[.raw 2 0x35ddf57 23 0xa380535052c01270a230821021902130a011913013902]⟩,⟨2,74661,0x1001010210011,[.raw 2 0x1f77df5 29 0x1390201040f380a360a340a2f0a2d052c01270a230420061202112d17]⟩,⟨2,26107,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,57245,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,53825,0x110210001111,[.raw 2 0x35f7f55 12 0x1330224020b020308013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16781.length) := [(666,0,0),(3914,0,1),(3728,0,2),(1915,0,3),(1987,0,4),(4424,0,5),(3974,0,6),(2331,0,7),(3324,0,8),(3910,0,9),(3626,0,10),(4350,0,11),(2720,0,12),(1090,1,1),(3529,1,2),(4159,1,3),(3186,1,4),(3596,1,5),(2696,1,6),(4228,1,7),(2990,1,8),(2881,1,9),(3106,1,10),(3422,1,11),(3729,1,12),(0x80632,1,14),(0xea043,1,24),(0x360744,1,36),(18335,1,39),(0x16954e,1,43),(0x1e503,1,44),(0x1879e3,1,45),(0x9c4a5,1,48),(0x10e06e,1,51),(0xa3062,1,54),(2015,2,2),(4829,2,3),(3585,2,4),(2727,2,5),(2957,2,6),(4015,2,7),(2730,2,8),(3630,2,9),(3091,2,10),(3203,2,11),(4256,2,12),(1974,3,3),(2413,3,4),(3337,3,5),(3745,3,6),(3230,3,7),(2445,3,8),(4359,3,9),(3285,3,10),(0x1ade6f,3,11),(4293,3,12),(0x85ea1,3,15),(0x21f91,3,16),(0x75d8d,3,26),(0x24b403,3,35),(0x19f3d0,3,44),(0x76c30,3,52),(0xa3c1e,3,53),(0xc7563,3,61),(1120,4,4),(4125,4,5),(3676,4,6),(2504,4,7),(3256,4,8),(3595,4,9),(3848,4,10),(4922,4,11),(2295,4,12),(0xda0e0,4,46),(1161,5,5),(3221,5,6),(3324,5,7),(3480,5,8),(3183,5,9),(3680,5,10),(2778,5,11),(2955,5,12),(1613,6,6),(3690,6,7),(3511,6,8),(2813,6,9),(3182,6,10),(2832,6,11),(3467,6,12),(1460,7,7),(2846,7,8),(3984,7,9),(3788,7,10),(3712,7,11),(3397,7,12),(0x100ca6,7,56),(1838,8,8),(3070,8,9),(3682,8,10),(3859,8,11),(2322,8,12),(1591,9,9),(3013,9,10),(3186,9,11),(3856,9,12),(1233,10,10),(2308,10,11),(4175,10,12),(890,11,11),(4001,11,12),(0x3acf95,11,36),(1719,12,12),(0x14cb90,12,24),(0x173f65,12,36),(0x3e6c8,12,44),(0xf5bc0,12,54),(93471,12,61),(16059,16,35),(73130,16,53),(80023,16,54),(14651,24,26),(41004,24,35),(0x3bdaa,24,46),(0x2a9f1,24,53),(0x94279,24,56),(0x449aa,25,56),(31876,29,45),(65605,29,54),(1139,31,56),(0x83aeb,33,36),(11080,33,39),(0x2d35ac,35,36),(64800,35,39),(0x29fcf,35,51),(0x1bc2d,36,45),(0x1aae9d,36,50),(0x2ec405,36,52),(89869,36,53),(7232,39,52),(41527,39,56),(0x778f6,44,56),(0x2b937,45,48),(0x8b2cf,45,51),(56840,46,50),(0x250d2,46,61),(0x4818c,48,54),(0xc5d79,51,53),(0x8f46c,52,54),(0x3b731,53,54),(0x62c84,53,60),(0x2a4cb,54,56),(0x518ae,56,59),(0x26afb,56,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(71731,![3,-2,-2,-3,-2,1,-2,4,-2,-2,1,-4,2]),(92,![32,-16,-19,-31,-20,11,-22,40,-20,-18,8,-38,17]),(186,![1,-8,-30,-40,7,7,10,-23,27,-15,8,-3,-38]),(56,![1,18,1,-40,4,-10,14,4,0,8,-11,23,32]),(2395,![3,-5,11,2,19,29,-35,8,8,6,-40,0,4]),(310,![26,-40,-4,5,-17,2,-16,29,-20,-17,13,19,1]),(2758,![21,12,-14,6,8,-40,13,-8,-1,-2,31,-5,-18]),(672,![40,-10,-8,26,34,-9,-22,28,5,-11,-26,-40,27]),(8804,![1,-2,-1,0,-3,2,-2,3,-4,0,2,-2,-2]),(51459,![0,3,2,2,0,-2,0,1,-4,4,0,2,3]),(160,![0,34,21,17,-3,-15,-3,11,-40,36,1,15,34])]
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
theorem conclusion : AffineWireTree.Solves t16781 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16781

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve16781 : AffineWireTree.Solves t16781 goal := N16781.conclusion
theorem solve16780 : AffineWireTree.Solves t16780 goal := N16780.conclusion
theorem solve16779 : AffineWireTree.Solves t16779 goal := AffineWireTree.combine t16779 l16779 goal solve16780 solve16781
theorem solve16778 : AffineWireTree.Solves t16778 goal := N16778.conclusion
theorem solve16777 : AffineWireTree.Solves t16777 goal := AffineWireTree.combine t16777 l16777 goal solve16778 solve16779
theorem solve16776 : AffineWireTree.Solves t16776 goal := N16776.conclusion
theorem solve16775 : AffineWireTree.Solves t16775 goal := AffineWireTree.combine t16775 l16775 goal solve16776 solve16777
theorem solve16774 : AffineWireTree.Solves t16774 goal := N16774.conclusion
theorem solve16773 : AffineWireTree.Solves t16773 goal := N16773.conclusion
theorem solve16772 : AffineWireTree.Solves t16772 goal := AffineWireTree.combine t16772 l16772 goal solve16773 solve16774
theorem solve16771 : AffineWireTree.Solves t16771 goal := AffineWireTree.combine t16771 l16771 goal solve16772 solve16775
theorem solve16770 : AffineWireTree.Solves t16770 goal := N16770.conclusion
theorem solve16769 : AffineWireTree.Solves t16769 goal := AffineWireTree.combine t16769 l16769 goal solve16770 solve16771
theorem solve16768 : AffineWireTree.Solves t16768 goal := N16768.conclusion
theorem solve16767 : AffineWireTree.Solves t16767 goal := AffineWireTree.combine t16767 l16767 goal solve16768 solve16769
theorem solve16766 : AffineWireTree.Solves t16766 goal := N16766.conclusion
theorem solve16765 : AffineWireTree.Solves t16765 goal := N16765.conclusion
theorem solve16764 : AffineWireTree.Solves t16764 goal := N16764.conclusion
theorem solve16763 : AffineWireTree.Solves t16763 goal := AffineWireTree.combine t16763 l16763 goal solve16764 solve16765
theorem solve16762 : AffineWireTree.Solves t16762 goal := N16762.conclusion
theorem solve16761 : AffineWireTree.Solves t16761 goal := AffineWireTree.combine t16761 l16761 goal solve16762 solve16763
theorem solve16760 : AffineWireTree.Solves t16760 goal := AffineWireTree.combine t16760 l16760 goal solve16761 solve16766
theorem solve16759 : AffineWireTree.Solves t16759 goal := N16759.conclusion
theorem solve16758 : AffineWireTree.Solves t16758 goal := N16758.conclusion
theorem solve16757 : AffineWireTree.Solves t16757 goal := N16757.conclusion
theorem solve16756 : AffineWireTree.Solves t16756 goal := N16756.conclusion
theorem solve16755 : AffineWireTree.Solves t16755 goal := AffineWireTree.combine t16755 l16755 goal solve16756 solve16757
theorem solve16754 : AffineWireTree.Solves t16754 goal := AffineWireTree.combine t16754 l16754 goal solve16755 solve16758
theorem solve16753 : AffineWireTree.Solves t16753 goal := N16753.conclusion
theorem solve16752 : AffineWireTree.Solves t16752 goal := N16752.conclusion
theorem solve16751 : AffineWireTree.Solves t16751 goal := AffineWireTree.combine t16751 l16751 goal solve16752 solve16753
theorem solve16750 : AffineWireTree.Solves t16750 goal := AffineWireTree.combine t16750 l16750 goal solve16751 solve16754
theorem solve16749 : AffineWireTree.Solves t16749 goal := N16749.conclusion
theorem solve16748 : AffineWireTree.Solves t16748 goal := N16748.conclusion
theorem solve16747 : AffineWireTree.Solves t16747 goal := AffineWireTree.combine t16747 l16747 goal solve16748 solve16749
theorem solve16746 : AffineWireTree.Solves t16746 goal := AffineWireTree.combine t16746 l16746 goal solve16747 solve16750
theorem solve16745 : AffineWireTree.Solves t16745 goal := N16745.conclusion
theorem solve16744 : AffineWireTree.Solves t16744 goal := AffineWireTree.combine t16744 l16744 goal solve16745 solve16746
theorem solve16743 : AffineWireTree.Solves t16743 goal := AffineWireTree.combine t16743 l16743 goal solve16744 solve16759
theorem solve16742 : AffineWireTree.Solves t16742 goal := AffineWireTree.combine t16742 l16742 goal solve16743 solve16760
theorem solve16741 : AffineWireTree.Solves t16741 goal := N16741.conclusion
theorem solve16740 : AffineWireTree.Solves t16740 goal := N16740.conclusion
theorem solve16739 : AffineWireTree.Solves t16739 goal := AffineWireTree.combine t16739 l16739 goal solve16740 solve16741
theorem solve16738 : AffineWireTree.Solves t16738 goal := N16738.conclusion
theorem solve16737 : AffineWireTree.Solves t16737 goal := N16737.conclusion
theorem solve16736 : AffineWireTree.Solves t16736 goal := AffineWireTree.combine t16736 l16736 goal solve16737 solve16738
theorem solve16735 : AffineWireTree.Solves t16735 goal := AffineWireTree.combine t16735 l16735 goal solve16736 solve16739
theorem solve16734 : AffineWireTree.Solves t16734 goal := N16734.conclusion
theorem solve16733 : AffineWireTree.Solves t16733 goal := AffineWireTree.combine t16733 l16733 goal solve16734 solve16735
theorem solve16732 : AffineWireTree.Solves t16732 goal := N16732.conclusion
theorem solve16731 : AffineWireTree.Solves t16731 goal := N16731.conclusion
theorem solve16730 : AffineWireTree.Solves t16730 goal := N16730.conclusion
theorem solve16729 : AffineWireTree.Solves t16729 goal := AffineWireTree.combine t16729 l16729 goal solve16730 solve16731
theorem solve16728 : AffineWireTree.Solves t16728 goal := AffineWireTree.combine t16728 l16728 goal solve16729 solve16732
theorem solve16727 : AffineWireTree.Solves t16727 goal := N16727.conclusion
theorem solve16726 : AffineWireTree.Solves t16726 goal := AffineWireTree.combine t16726 l16726 goal solve16727 solve16728
theorem solve16725 : AffineWireTree.Solves t16725 goal := N16725.conclusion
theorem solve16724 : AffineWireTree.Solves t16724 goal := N16724.conclusion
theorem solve16723 : AffineWireTree.Solves t16723 goal := N16723.conclusion
theorem solve16722 : AffineWireTree.Solves t16722 goal := AffineWireTree.combine t16722 l16722 goal solve16723 solve16724
theorem solve16721 : AffineWireTree.Solves t16721 goal := N16721.conclusion
theorem solve16720 : AffineWireTree.Solves t16720 goal := N16720.conclusion
theorem solve16719 : AffineWireTree.Solves t16719 goal := AffineWireTree.combine t16719 l16719 goal solve16720 solve16721
theorem solve16718 : AffineWireTree.Solves t16718 goal := N16718.conclusion
theorem solve16717 : AffineWireTree.Solves t16717 goal := AffineWireTree.combine t16717 l16717 goal solve16718 solve16719
theorem solve16716 : AffineWireTree.Solves t16716 goal := AffineWireTree.combine t16716 l16716 goal solve16717 solve16722
theorem solve16715 : AffineWireTree.Solves t16715 goal := AffineWireTree.combine t16715 l16715 goal solve16716 solve16725
theorem solve16714 : AffineWireTree.Solves t16714 goal := AffineWireTree.combine t16714 l16714 goal solve16715 solve16726
theorem solve16713 : AffineWireTree.Solves t16713 goal := AffineWireTree.combine t16713 l16713 goal solve16714 solve16733
theorem solve16712 : AffineWireTree.Solves t16712 goal := AffineWireTree.combine t16712 l16712 goal solve16713 solve16742
theorem solve16711 : AffineWireTree.Solves t16711 goal := AffineWireTree.combine t16711 l16711 goal solve16712 solve16767
theorem solve16710 : AffineWireTree.Solves t16710 goal := N16710.conclusion
theorem solve16709 : AffineWireTree.Solves t16709 goal := N16709.conclusion
theorem solve16708 : AffineWireTree.Solves t16708 goal := AffineWireTree.combine t16708 l16708 goal solve16709 solve16710
theorem solve16707 : AffineWireTree.Solves t16707 goal := N16707.conclusion
theorem solve16706 : AffineWireTree.Solves t16706 goal := N16706.conclusion
theorem solve16705 : AffineWireTree.Solves t16705 goal := AffineWireTree.combine t16705 l16705 goal solve16706 solve16707
theorem solve16704 : AffineWireTree.Solves t16704 goal := AffineWireTree.combine t16704 l16704 goal solve16705 solve16708
theorem solve16703 : AffineWireTree.Solves t16703 goal := N16703.conclusion
theorem solve16702 : AffineWireTree.Solves t16702 goal := N16702.conclusion
theorem solve16701 : AffineWireTree.Solves t16701 goal := N16701.conclusion
theorem solve16700 : AffineWireTree.Solves t16700 goal := AffineWireTree.combine t16700 l16700 goal solve16701 solve16702
theorem solve16699 : AffineWireTree.Solves t16699 goal := N16699.conclusion
theorem solve16698 : AffineWireTree.Solves t16698 goal := N16698.conclusion
theorem solve16697 : AffineWireTree.Solves t16697 goal := AffineWireTree.combine t16697 l16697 goal solve16698 solve16699
theorem solve16696 : AffineWireTree.Solves t16696 goal := AffineWireTree.combine t16696 l16696 goal solve16697 solve16700
theorem solve16695 : AffineWireTree.Solves t16695 goal := AffineWireTree.combine t16695 l16695 goal solve16696 solve16703
theorem solve16694 : AffineWireTree.Solves t16694 goal := AffineWireTree.combine t16694 l16694 goal solve16695 solve16704
theorem solve16693 : AffineWireTree.Solves t16693 goal := AffineWireTree.combine t16693 l16693 goal solve16694 solve16711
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
    have v16692 : Valid t16692 x := by
      refine push_valid 38 t16602 ⟨negLinear l16602, true⟩ x v16602 ?_
      change 0 < evalLinear (negLinear l16602) x
      rw [evalLinear_neg, e16602]
      exact neg_pos.mpr (hneg 4950 (by decide))
    have e16692 : evalLinear l16692 x = signedMass w 1231 := eval_mask w 1231 l16692 (by decide +kernel)
    have v16693 : Valid t16693 x := by
      refine push_valid 38 t16692 ⟨l16692, false⟩ x v16692 ?_
      change 0 ≤ evalLinear l16692 x
      rw [e16692]
      exact hpos 1231 (by decide)
    exact solve16693 x (fun j => hw.nonneg _) (weights_mass w hw) v16693
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
