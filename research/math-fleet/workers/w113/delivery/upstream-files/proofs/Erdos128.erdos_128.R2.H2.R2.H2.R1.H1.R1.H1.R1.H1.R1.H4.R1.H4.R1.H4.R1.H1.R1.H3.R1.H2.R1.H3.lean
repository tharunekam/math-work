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
def t16782 := AffineClosure.negative t16692 l16692
def l16782 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t16783 := AffineClosure.positive t16782 l16782
def l16783 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t16784 := AffineClosure.positive t16783 l16783
def l16784 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t16785 := AffineClosure.positive t16784 l16784
def t16786 := AffineClosure.negative t16784 l16784
def t16787 := AffineClosure.negative t16783 l16783
def l16787 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t16788 := AffineClosure.positive t16787 l16787
def l16788 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t16789 := AffineClosure.positive t16788 l16788
def t16790 := AffineClosure.negative t16788 l16788
def t16791 := AffineClosure.negative t16787 l16787
def l16791 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,1]
def t16792 := AffineClosure.positive t16791 l16791
def l16792 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t16793 := AffineClosure.positive t16792 l16792
def t16794 := AffineClosure.negative t16792 l16792
def l16794 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t16795 := AffineClosure.positive t16794 l16794
def t16796 := AffineClosure.negative t16794 l16794
def t16797 := AffineClosure.negative t16791 l16791
def t16798 := AffineClosure.negative t16782 l16782
def l16798 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t16799 := AffineClosure.positive t16798 l16798
def l16799 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t16800 := AffineClosure.positive t16799 l16799
def l16800 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t16801 := AffineClosure.positive t16800 l16800
def t16802 := AffineClosure.negative t16800 l16800
def t16803 := AffineClosure.negative t16799 l16799
def l16803 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t16804 := AffineClosure.positive t16803 l16803
def t16805 := AffineClosure.negative t16803 l16803
def t16806 := AffineClosure.negative t16798 l16798
def l16806 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t16807 := AffineClosure.positive t16806 l16806
def l16807 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t16808 := AffineClosure.positive t16807 l16807
def t16809 := AffineClosure.negative t16807 l16807
def l16809 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t16810 := AffineClosure.positive t16809 l16809
def l16810 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t16811 := AffineClosure.positive t16810 l16810
def t16812 := AffineClosure.negative t16810 l16810
def t16813 := AffineClosure.negative t16809 l16809
def t16814 := AffineClosure.negative t16806 l16806
def l16814 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t16815 := AffineClosure.positive t16814 l16814
def l16815 : Linear 13 := ![-1,1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t16816 := AffineClosure.positive t16815 l16815
def t16817 := AffineClosure.negative t16815 l16815
def l16817 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t16818 := AffineClosure.positive t16817 l16817
def t16819 := AffineClosure.negative t16817 l16817
def l16819 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t16820 := AffineClosure.positive t16819 l16819
def l16820 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t16821 := AffineClosure.positive t16820 l16820
def t16822 := AffineClosure.negative t16820 l16820
def t16823 := AffineClosure.negative t16819 l16819
def t16824 := AffineClosure.negative t16814 l16814
def l16824 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t16825 := AffineClosure.positive t16824 l16824
def l16825 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t16826 := AffineClosure.positive t16825 l16825
def t16827 := AffineClosure.negative t16825 l16825
def t16828 := AffineClosure.negative t16824 l16824
end W113Vega13.C00

namespace W113Vega13.C00.N16785
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16785
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16785.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x5f554586515792052a34f8,0x1012011000011,[.raw 2 0x1df5ff5 27 0x12b0205390f380a3605340a320531052e052c0618041128031417]⟩,⟨2,0x8147b706c4c94ed3e030d6,0x110201001011,[.raw 2 0x35fdf75 26 0x139020a360a333730412c0a2b02290a2402193218020f018215]⟩,⟨2,0x32b90aa4abf16fb5963102,0x120010000111,[.raw 2 0x37f7fd5 25 0x138020a370536053505340a32052b02200219041802170a15]⟩,⟨2,0x50b579be4308fef62a9fa,0x210010000111,[.raw 2 0x3df7fd5 25 0x138020a370a3605350a31052f052b04190218041128031915]⟩,⟨2,0x3b26cf7c1543f8df54fea4,0x210010001111,[.raw 2 0x3df7f55 27 0x1380203040a370f3605350a31052f052c0a2b0419021804111e15]⟩,⟨2,0x41b309e98fe3bad2e5cc74,0x120100111100,[.raw 2 0x37df55f 27 0x5380a3605350a340a3204210620021a04180210020f1e17012b02]⟩,⟨2,0x20b6f7952ed28153f4a77c,0x100101210100,[.raw 2 0x37ddddf 25 0x12c020539053605350532052b02190218041602100a030f15]⟩,⟨2,0x19557f5687bac957965618,0x102100110100,[.raw 2 0x37df5df 27 0x5390f380a3605340a320531052e052c061804111415012b020304]⟩,⟨2,0x8ac630288a5d72b7cc4ca,0x1120101001110,[.raw 2 0x17ddf57 39 0x1370201e13604bf35323403db3303db3201fa2f04290126502001a01901e6182815320f06b91b]⟩,⟨2,0xa7131dbca8ca8ee102e14,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x1cad4cf13214295fd1236,0x1001210110100,[.raw 2 0x1f775df 26 0xa360a333730412c0a2b02290a2402193218020f018215013902]⟩,⟨2,0x3beae81d737fd8a2d0ef8,0x120101001011,[.raw 2 0x37ddf75 21 0x139020a38053605320a2b0a23042006180a0c0a11]⟩,⟨2,0x3361e1cec69cad93f9bd7a,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,0x28bedd39d57d0ed95580a0,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,0xb19fef4c5918bfbf16650,0x110101200100,[.raw 2 0x35ddfdf 31 0x134012c012b060a390a380a3605350a32041a0819061802100a0c28031917]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16785.length) := [(0x10b3fced60f21403730f0,2,39),(0xd52a9f362775abc198c9cc,3,16),(0x1379abb92daa47cfd7a2c0,3,41),(0x144256c4df8948e1a220b8,13,18),(0x1b7add5de24f9290a127fc,13,48),(0x1350b09e598111703bfd1c,13,54),(0x152e01270506e6d2551df8,13,56),(0x1762ea695bf7110fcc6104,13,57),(0x2bd974e941bbca79a0ba,14,49),(0x4f0eca7705cd752396f8ce,14,54),(0x81eff290a4afa8256cf388,14,56),(0x2b04ff1d7b4de81b97b260,14,57),(0x3052b1d6206478355f2f70,15,53),(0x2476994bbdd65754af91e,16,56),(0xbe80fb6693aac41d0bb776,17,49),(0x443ef75456ec1ac02576f4,17,54),(0x88f22026ea9884552965ac,17,55),(0x2b040f7c9c2e0e445bc434,18,25),(0x89999fee090a8fb41d5606,18,49),(0x2296a625bb0bf564631f96,18,54),(0x1ae7743d3386d8acdfd61a,19,55),(0x38d0fe9a4cb7156f748922,20,53),(0xbd3978e1aff65b843d769c,21,36),(0xa4e867b60343f1acfc91cc,21,50),(0x567622bbda2946c7bd0576,21,57),(0x9b09f045d06391994cd648,22,36),(0x4b34c914f7c5de69fd3244,22,56),(0x1c098ecd9549decb319ec,23,50),(0x359e7567a8ad05f4f35d14,24,24),(0x15cf9ea28b95235f5b7eea,24,38),(0xe4591aa082b0086cadf110,24,53),(0x62eb2e4f8d2e812bd8e80,25,36),(0xf60d3d62d75e0eed256964,25,46),(0x12930f7307882c83a360792,25,50),(0x8779b0e8885c0884c17fc6,25,52),(0x5aa814cfead835e0bb006,25,57),(0x25c7b1586aeb20916e6988,26,36),(0x5d4d551adaa75581b42706,26,54),(0x5f04e20f81bcb9ca04aa8e,26,55),(0x9411f0e54cebf7810c390,27,50),(0x342edae2cc54bfcce3a1c0,27,56),(0xb976cbf0555f0c371a7b8,29,47),(0x2d752d2ae86b455913ccc4,30,36),(0x178c5cd2b0d778ec645a1c,30,44),(0x3eff6a5d73925270aa2228,30,50),(0x43bd1273cff019433d93fe,30,52),(0x9a678cf802ba5a34045a1a,31,50),(0x74627246ef1f477469c88c,32,36),(0xc9abbdbf840f302f55f39e,32,50),(0xab3e49b5028a707b71e0f6,33,49),(0x8f4a6b412d7e79d84cacbe,33,54),(0x12f1adc868577e1b0fd6eec,33,56),(0xafd3bbf3e4aacbc66257c8,33,57),(0x3c8570bb520da1d551c218,36,41),(0x479a80d6f1cf2bcb28a0c,38,50),(0x10a293f101baca81c6f23,38,51),(0x1a948b29b75bcaa7da97c6,38,52),(0xa9ab8cbe9329aa26eabbe,38,57),(0x78b52662e76292ae4ca02,39,43),(0x1f64e81e085ad39e37192d,39,44),(0x32b77cdfdbe26e3d2a237,39,47),(0xe187b4a83979f64a731da,39,48),(0x269eebdc422ac70bcb5304,39,51),(0x8a42f18e1767b100249b0,39,55),(0x19a924bf94470205f0b748,40,50),(0x35c8915726c79228cca4,40,53),(0x168aa15169d160081f7e31,40,56),(0xd0ac5c37e916f57fc8d16,40,57),(0x13cf91156878d3ce84daf,42,56),(0xd42f90017dacefca58a91f,43,43),(0x13eebf93c6e2db71c6a4a7a,44,44),(0x436f1974f0c847ffb5399d,44,46),(0x3c815e092ee35296d0efe7,47,49),(0xbcbb6ef41e1d59500b3545,48,49),(0x554807fbd81422f36db2f5,50,50),(0xdf5c7dd1c39c84eeeb7a30,52,53),(0x71b29e68e33b3f56e9b56c,54,55)]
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
theorem conclusion : AffineWireTree.Solves t16785 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16785

namespace W113Vega13.C00.N16786
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16786
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16786.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x442c65367d286683ba26c,0x210010000111,[.raw 2 0x3df7fd5 25 0x138020a370a3605350a31052f052b04190218041128031915]⟩,⟨2,0xa640d6c2d54554c012934,0x120010000111,[.raw 2 0x37f7fd5 25 0x138020a370536053505340a32052b02200219041802170a15]⟩,⟨2,0x496058d0ddab5e743055a,0x1021011000011,[.raw 2 0x1f75ff5 27 0x12b0205380a3605350a340a3204210620021a04180210020f1e17]⟩,⟨2,0x1134f22618406a6d33fc8,0x1012011000011,[.raw 2 0x1df5ff5 12 0x12b0201360133012c040308]⟩,⟨2,0x28f321d309f7fc60b0b44,0x1012011001011,[.raw 2 0x1df5f75 14 0x12b02030401360133012c020308]⟩,⟨2,0x274c73b5a84e642988fce,0x110101000211,[.raw 2 0x35ddff5 12 0x137012f012e060139020304]⟩,⟨2,0x2176f0ffa434afd30e5d2,0x110101001211,[.raw 2 0x35ddf75 12 0x137012f012e020308013902]⟩,⟨2,0xb3a748b5eba59180ceeac,0x110101020011,[.raw 2 0x35ddff5 10 0x12f0201040139020304]⟩,⟨2,0x89433ffb92c2d6209834,0x1120101001110,[.raw 2 0x17ddf57 30 0x1370237396e350f3423336e32372f142e0329082006192c18081601a519]⟩,⟨2,0x5eab5d7f4b0c2e4b60ac,0x120100110100,[.raw 2 0x37df5df 29 0x139023803360534013306320130052c04240222020f0a17012b020304]⟩,⟨2,0x3b458cdfb615a1834bdfe,0x120100111100,[.raw 2 0x37df55f 27 0x5380a3605350a340a3204210620021a04180210020f1e17012b02]⟩,⟨2,0x2413e4189a531826067b8,0x1001010120110,[.raw 2 0x1f777d7 10 0x139020104012f020304]⟩,⟨2,0xe41dcacaf34aa08196a0,0x1011010021011,[.raw 2 0x1d77f75 18 0x139013801360132012b022406030e012c02]⟩,⟨2,0x17beaefea374cee458e4e,0x1011010201011,[.raw 2 0x1d77f75 25 0xa360a3505320a2b0a240219061602141e030a011915012c02]⟩,⟨2,0xc970040b2f63ac9b1130,0x1001010110200,[.raw 2 0x1f775ff 12 0x139020137012f012e020308]⟩,⟨2,0xecca75e33bca4b7ab8be,0x1001010111200,[.raw 2 0x1f7757f 12 0x1390203040137012f012e06]⟩,⟨2,0x285156740ace993f13562,0x1000120111100,[.raw 2 0x1fdf55f 16 0x139022402030601380131012b020308]⟩,⟨2,0xe0469bd6d8a4c6c86ada,0x1001010120100,[.raw 2 0x1f777df 10 0x13902012f0203020106]⟩,⟨2,0x41a5030432fb1aacfeb6e,0x1020110100100,[.raw 2 0x1fd77df 16 0x1390134012b0224080132020b020306]⟩,⟨2,0x468c574015ff68a425508,0x1020110101100,[.raw 2 0x1fd775f 16 0x1390134012b022402030a0132020b04]⟩,⟨2,0x1a381ccb6d075c8f0c40,0x1000110120100,[.raw 2 0x1fd77df 12 0x1390224040132020b020306]⟩,⟨2,0x20d66db7ddc4b3cda132c,0x110101201100,[.raw 2 0x35ddf5f 27 0x13402060405380a3605350532052b0a24041a041902180a011415]⟩,⟨2,0x1d27a74ba5424a91c68e2,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,0x1d112f914f6df9bbe73bc,0x110101200100,[.raw 2 0x35ddfdf 31 0x134012c012b0605380a3605350532052b0a24041a0419021828030a011417]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16786.length) := [(0x2f8378095e098e2c43b4c,0,39),(0x28c1fa165922594bc8634,3,38),(0x687a67378e14c128fa966,6,39),(0xe4c04286c471711f72b34,13,46),(0xc6faf39c574007212e182,13,55),(0x186e012ee0544d00682c6,13,56),(0x94c4e74f36ac9c459448,14,54),(0xf07a0e4968539df9bb5d8,14,55),(0xf1a3cd06106101b13847c,16,36),(0x5648e38cebebb6182ade,16,56),(0x179182f5f2642de32ec0f0,17,49),(0xeb6ec3b7644f7e7e6e24,17,55),(0x24492d157936c372fba6e,18,53),(0x43822a31246a85b53cc9a,18,54),(0x3412cf050886c452d8e9e,18,55),(0x419fc24cad9fd63ccc80,19,25),(0x99cdb966d76108b9c34f6,19,55),(0x23fc047b563425068c32a0,21,36),(0x5e716ac53b4a47bc2ae52,21,49),(0xc41ecc19f6957ee00e7e,21,55),(0x84db268105a4907992c30,22,25),(0x5f9628e90695f35fc7230,22,36),(0x8e674b87a244618d19868,22,53),(0xd830857055cf2d4959b38,23,53),(0x364400348fa40ee6ad386,23,54),(0x7400ca217e499e8511f1c,24,24),(0x9fa0e78c24b71fcfbeeb8,24,57),(0x73b0af0ead0ca51200a8,25,25),(0x35ca42fcb6838b5855a5c,25,26),(0x2c28bcf6fa07958206870,25,36),(0x10a7ac1be298914bbe6eaa,25,46),(0xb6b7028172f4fbab0564e,25,50),(0x17459a377fc9085276abd4,26,55),(0x9b03a48054cb9d9cc577e,26,56),(0x2067a113380c1a93ccb464,29,50),(0x46faa445971a2e68c5c6a,29,53),(0x101b39cf9883f32ee3b1c,29,56),(0x1da6c93e5366c6116149ac,30,52),(0x30537da360be4f11f7d220,31,50),(0x50506c1bb1330ad571d3a,31,53),(0x422250224ae78c8237a5c4,32,36),(0x32e4adb8256e68872e558,32,44),(0x8c1fb99d674a202f1c512,32,50),(0x25cc1ba44651b6a09ee1c,33,49),(0x10c98a5c3c9b55e075f46c,33,53),(0x1ffdb00293a9f30d93d42,33,56),(0x1aabd939fee4061f92bfc,36,39),(0x1e9542d3951c0bb275638,36,41),(0x97da89b5854eea015859,38,52),(0x1dab24d768ef25fbc09b,38,55),(0x1293d5b1bb8631b735e8c,39,46),(0x215d5753199daf7a5979f,39,47),(0x5276c4b442de193581482,39,51),(0x2bf88266a97caebb449f7,39,55),(0xb7e507ff80ed98739631,40,50),(0xb26390a25429c4413e76,40,53),(0x3a08f7338d9c26344f42,42,53),(0x10ac2f71d9804f2f0c96e5,43,43),(0x78d8f70b0a666e4556bad,44,49),(0x33fa69e80d9241ebc685c,44,52),(0x8144c383eecd41f196bf2,45,54),(0x96610f6d30aa7c7f5b2cf,46,49),(0x29fad30055eb9ac6f456d3,46,57),(0x233f694aeb0c7220a0b919,47,50),(0x28567face3ecbe4b3219c,47,54),(0x24eba47cd85ea5e95270ea,48,53),(0x3d06779c93dbbb0adb8e9,49,50),(0x1025a13fcd77d8d8b1d5f7,56,56)]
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
theorem conclusion : AffineWireTree.Solves t16786 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16786

namespace W113Vega13.C00.N16789
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16789
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16789.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x17e496f2d070a9a8d1e,0x1012011000011,[.raw 2 0x1df5ff5 14 0x12b020239023801360133012c0a]⟩,⟨2,0x3c2367469f48cf8cba,0x1021011000011,[.raw 2 0x1f75ff5 23 0x12b0205390536053405320a22022104200218020f1413]⟩,⟨2,0xb77ec29423598fb900,0x120100111100,[.raw 2 0x37df55f 23 0x5390536053405320a22022104200218020f1413012b02]⟩,⟨2,0x52c8662593db31fcce,0x1100102110100,[.raw 2 0x17df5df 8 0x12c020c04013a02]⟩,⟨2,0x123e63fbc9bf5cc0454,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013802]⟩,⟨2,0x16958e20bc5cca0804,0x210010001111,[.raw 2 0x3df7f55 27 0x139020f380a37193605350a310f2c052b02190217040e020d2d17]⟩,⟨2,0xe1256b1171962717cc,0x120010001111,[.raw 2 0x37f7f55 25 0x1390205380a360534053205300f2b0a240620021902180f15]⟩,⟨2,0x29b8804fbafbbf1542,0x1120101001110,[.raw 2 0x17ddf57 39 0x1370201e13604bf35323403db3303db3201fa2f04290126502001a01901e6182815320f06b91b]⟩,⟨2,0x557e48497108b21da6,0x120101010001,[.raw 2 0x37dddfd 27 0x12f02053a05390a37053605330532052b1e230618021402101417]⟩,⟨2,0x77df7b2e89c99850bc,0x110201010001,[.raw 2 0x35fddfd 25 0x12f020a3a053905380f370a360f2e0a240219061802101415]⟩,⟨2,0x8298fef8fa038f78c,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,0x5f6c2ba34667eda0fc,0x110101201100,[.raw 2 0x35ddf5f 31 0x1380134012d060a391436053505330a32052b1424061a0a19021802102317]⟩,⟨2,0x89d74b9b3ca07d8244,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,0x181dfd3aca1db16a44,0x1021011010011,[.raw 2 0x1f75df5 19 0x5320a2b022102190218020f020d0f0f013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16789.length) := [(0xb432368e5f8b8285fc,1,24),(0x2a14c1ace4ac7fcdf1a,13,46),(0x4690bbc4005aaa5f62,13,55),(0x45ed312c8d3b8e66f20,14,54),(0x351aa66f021c68a5cda,14,57),(0x3c1d2971d67c6f4cc,15,36),(0x88aa87e119af9fbfbc,17,25),(0x2a9daa79625b9637394,17,49),(0xce646803efc2938e00,17,54),(0x40e2765b893d71dd392,17,55),(0xffa78649cc04cba594,18,25),(0x85c91a100c785e8dd4,18,49),(0x6cf5b36d6ffc24f2b2,18,50),(0x2dbb14f098dd4a8605c,18,54),(0x12ffa28d0dbe834dff8,18,58),(0xf3d0ad0504f41a113c,20,36),(0x97538dfac9260f26ee,23,50),(0xe31c26044b98811a24,23,54),(0x1413590813c827e2ac8,23,57),(0x641994876cdf4d8bd2,23,58),(0xbe14629cc8b5d54c94,24,24),(0x175d49e7898ccc693ec,24,36),(0x31d999fe9f958a83a5a,24,46),(0xa3c1c84e013a2c6408,24,53),(0x1d8dcad82cb54e88058,24,54),(0x47cb8aa67a8b0e56010,24,57),(0xf3294f5493d6466cdc,25,26),(0x2d054b9e2043943a94e,25,46),(0x156cb114d2790698aa,25,48),(0x50d9d0faa92f2d82932,25,50),(0x19f4e2d5b82d27b7272,25,51),(0x2a7afa7721358df88c2,25,52),(0x1f0c67e1d8cd6eb0e58,25,55),(0x68e04cd01ab933a97a,25,56),(0x70f165811d14d6ffff4,26,36),(0x31bf6853f3068e7169e,26,54),(0x1fc5252fb8d54551c04,26,57),(0x20a63c48a400b51db1e,27,50),(0x2f32bce6280780fd52,27,57),(0x392f6e37b5185b2cc4,28,36),(0x126ffeb90e119066398,30,52),(0x1d77a67231db5c0881a,31,50),(0x12ea9bc20700c0c1f16,32,50),(0x465e6e1a3b76503924,33,44),(0x330cd34436b08640686,33,49),(0xa38b705a55c8863aae,33,50),(0x4e4372f4c42d86030d6,33,57),(0x8b1004f43d932516d4,36,38),(0x12655e35fd089439f34,36,41),(0x81177a2de9c136ae60,36,42),(0x144b9a23af7052cfc6,38,46),(0xed5783d810f8715b7,38,50),(0x26e075bc4079ca28b2,38,52),(0x44d382b2ac597c533e,39,46),(0xabb35c581d8e359845,39,51),(0x26e2ae85a78866890,39,52),(0x34ba5fcbf82054397b,39,55),(0x2ba21607f79497d1bf,39,56),(0x307b72f26db17ccb32,40,50),(0xb28de09401359d7f5,40,57),(0x389d180b55cf9e8658,40,58),(0x2040b079ef4d04d42c,42,50),(0x58d959c3b39b1899ce,42,57),(0x1e45c79e9d492882d51,43,43),(0x3405ddffa1404186dfa,43,51),(0x1857f6afb2e969a723,44,44),(0x667413fe60e5ec1bf6f,44,46),(0x335919153506945700,44,50),(0x5b2a132074dff8d3c6f,44,52),(0x32c48a7bd9931330e08,45,51),(0x50fec831242ebce2ba,48,53),(0x2375f3964df5cb978e7,48,57),(0x207d0a35c887e96fe5c,49,56),(0x88e4af0ef7cf7bafc8,51,58),(0x3a3ea89f1492329262d,52,53),(0x286031e215926a0ac31,52,58),(0x3b4d143daf74953be5,54,55),(0xb43628da7f2fb6542b,55,55)]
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
theorem conclusion : AffineWireTree.Solves t16789 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16789

namespace W113Vega13.C00.N16790
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16790
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16790.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x44fc535340d99b6a214,0x110211001011,[.raw 2 0x35f5f75 18 0x23901380131012b02240a013a0138013306]⟩,⟨2,0x16318637b19de27104e6,0x1200100111100,[.raw 2 0x1fdf55f 14 0x13a013901380601390131012b06]⟩,⟨2,0x165f18fac26542560192,0x2100100111100,[.raw 2 0x37df55f 10 0x13a0139013806012b02]⟩,⟨2,0x2ebbd54d1f8cb8cabd5e,0x112011000011,[.raw 2 0x35f5ff5 16 0x1390131012b06013a01390238013308]⟩,⟨2,0xbb01e0d9e7fcc6daa78,0x2011011000011,[.raw 2 0x3d75ff5 10 0x12b02013a0139013806]⟩,⟨2,0x162d4c17edf8838dae36,0x1002100111100,[.raw 2 0x1fdf55f 16 0x13a0139023801330801390131012b06]⟩,⟨2,0x1542797765a4e94c4d64,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013802]⟩,⟨2,0x428b6f2bfb384c24effc,0x210010001111,[.raw 2 0x3df7f55 27 0x139020f380a37193605350a310f2c052b02190217040e020d2d17]⟩,⟨2,0x123d69119966458d13a6,0x120010001111,[.raw 2 0x37f7f55 27 0x13902053a0538053605340532052f0f2b04200219021802140f17]⟩,⟨2,0x16cd66d69b6789beb036,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201390138012e020c08]⟩,⟨2,0xe5c7baf11745f4f5860,0x120100111100,[.raw 2 0x37df55f 31 0x53a0539053605350a340a3202210620021d021a04180210020f1e1b012b02]⟩,⟨2,0x12a383097b3836c38be2,0x110101201100,[.raw 2 0x35ddf5f 31 0x1380134012d060a391436053505330a32052b1424061a0a19021802102317]⟩,⟨2,0xfc1a39300cfb95a76a0,0x1001010210011,[.raw 2 0x1f77df5 31 0xa391436053505330a32052b1424061a0a1902180210231701380134012d06]⟩,⟨2,0x10a37b2f59677b95628e,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16790.length) := [(0xd904bac8dd5b5e96dba,3,38),(0x3c4c878556fe4f0b010,3,40),(0x3255a7d5265d9912310e,13,51),(0x5687f30e17d4a602fb62,13,57),(0x126bce7f703e6224ec8a,14,43),(0x3093b1de73dbc9338ec6,14,53),(0x1815825a4ccca09168f6,14,55),(0x6bb66c2d5397d4796dc,17,39),(0x4645ef31d6caebc6d7ae,17,54),(0x6d27551d3c886dce4558,17,55),(0xeb6eb8a8ef6e0e8f13c,18,25),(0x67066251e9e877a264,18,39),(0xb69d88feac077ddf16d4,18,54),(0x7eaa7f47fb8ac00a217a,19,50),(0x830d11f99a41fbc5170,19,54),(0x305f7db0769240a4f752,19,58),(0xb64668aa26ee1e13f888,20,36),(0x88a18a50ec03345e55e6,20,57),(0x36b855538bb78a50716a,21,54),(0x55cb71c241749d7b72b0,22,25),(0x24343a5d008cd494eea8,23,36),(0x28a66737a21d5a2eef28,23,56),(0x49fb4ce2171609f593ec,24,24),(0x5532785434f80b1935e8,24,36),(0x89a7cd7d1fc2266a05c,24,46),(0x78e3679b22e1b25e2d18,24,51),(0x4b4ffb780cfb61a9d3dc,24,53),(0x17991761f4761098f324,25,46),(0x6c9a70dfd48b02b4e9de,25,48),(0x6126c7c21b84d2d065cc,25,50),(0xf2afa141e5c929fb9ec,25,54),(0x484f63ec199e74b58948,25,55),(0x8da148c969164118555e,25,56),(0xa6503c3691c5b4c67904,26,36),(0x480f906851917da3ca86,26,54),(0x748537c3cafff40e07ea,27,50),(0x6ba4cca3f8fc660a50a0,28,36),(0x3044cda4a993ab2c38e4,29,49),(0x539979c699190681f20,29,57),(0x4f54f462cc6cf00c80d0,30,36),(0x69d3657725adef946704,30,46),(0x32b30014491edfcc826,30,51),(0x10375e6273b02a79793e,30,52),(0x2d7fe66e9d130d722530,32,55),(0x5c6fcad976eabc8c5d96,32,56),(0x3ec9a0e1a6dacb0949f8,33,36),(0x21c788ca6f768588304a,33,54),(0x38b9adc002c240d771a6,33,57),(0xd19b50cf08ce6c63482,36,38),(0xa46f44c8fc4f405a3aa,36,40),(0x2a6f9efdda950a053560,36,41),(0xd3869c53275780e04ca,36,42),(0x2f9e0996613729d6428,38,43),(0xc2d053d14374ecdee92,38,46),(0x110cbb761f19585e5f98,38,50),(0xbc001e9049ed5037b97,38,52),(0x1292ab9997410666fb94,38,53),(0x183c9b99e0df799d7942,38,55),(0xc92e32dffd103a13e66,38,56),(0x63092c52effc46f3723,39,47),(0x12cd1ec169dc23e9d080,39,48),(0x6ea9b5b6a718085bb9f,39,50),(0xa6e52ae7145966ebbdc,39,51),(0x62135c6e3ebb0853a4d,39,52),(0x22f960acac52ed2d518,39,55),(0x3480a7deaf684e7a0c7,39,56),(0x45268de7b3e98aa842c,39,58),(0x14fd5a524eeb4841fea9,40,50),(0x5028cb031035ac77805,40,53),(0xdc4f19d9e38fd4f5b3e,40,57),(0x1ad7e065c0dc78f9cb8,41,50),(0x8997c0da6f40033691d,41,57),(0x53a4e6f403707c4ddf8,42,50),(0x67d5404b9b62d4a7765,42,57),(0x13efd7476dcce4a252dd,44,46),(0x6993d1ec1dbef95e4b8d,44,54),(0x1099043ac14fec8ec6ab,48,53),(0x6dddced3e121f67678f6,56,56)]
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
theorem conclusion : AffineWireTree.Solves t16790 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16790

namespace W113Vega13.C00.N16793
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16793
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16793.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x1600ff561e7add27364f12e14,0x1000200111100,[.raw 2 0x1fff55f 27 0x13b021e361935053305311e2b0127181f141d081b0a190a185017]⟩,⟨2,0x2a632b79ef286d40ea92f3b4,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13b02012b020b04]⟩,⟨2,0x724d911e90f8d62511e177be,0x1000100211100,[.raw 2 0x1fdfd5f 29 0x13b021935142e01270420041e081d041c081902150213040e060d3219]⟩,⟨2,0x137d8010480ec07a4b3b024c,0x1100100110200,[.raw 2 0x17df5ff 14 0x13b0136012d0601330206020306]⟩,⟨2,0xa973c27b4e32a9ad920936a,0x2100100110100,[.raw 2 0x37df5df 12 0x13b0136012d06012b020304]⟩,⟨2,0xdcb1fdd73232e71fedf75e46,0x1000110121100,[.raw 2 0x1fd775f 8 0x13a020132020b04]⟩,⟨2,0x1a9f4493daedf48ff86e1748,0x120100111100,[.raw 2 0x37df55f 23 0x53b0a3605350a3302210620020f0a030a011413012b02]⟩,⟨2,0x8dcc44257a01b71b08c97dda,0x120100110100,[.raw 2 0x37df5df 29 0xa3b0f3605350a340f331432052f052d142c0410060f2317012b020304]⟩,⟨2,0x361f33ed222f5ab8299f3af4,0x1020110101100,[.raw 2 0x1fd775f 12 0x13a0134012b060132020b04]⟩,⟨2,0x1841008ad98cd37fff440fd2,0x1110011001211,[.raw 2 0x15f5f75 27 0xa3b05370535052d021f0219040e020d14030f13013b0133013106]⟩,⟨2,0x460e4f38d97c815ae6fc590,0x1021011001011,[.raw 2 0x1f75f75 29 0x12b0203040a3b0f3605350a340f331432052f052d142c0410060f2317]⟩,⟨2,0xc8e8bd0548d564fd5f97fe9c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013802]⟩,⟨2,0xb4169beb8c6f38e4bcb4669e,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013902]⟩,⟨2,0x31630166d37a232ac0021ab8,0x1001201110000,[.raw 2 0x1f7d5ff 21 0x139020a3b0a3605350a33081f020d0a030a010f11]⟩,⟨2,0x379e5334d8f10565ba8176ba,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,0x297c9dc2a1bccaf81d0e3874,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,0x556db8f14f29ef20bacc9ad8,0x1001010211011,[.raw 2 0x1f77d75 29 0x53b0a3605350a330a24021a0619020d32030a0114150134012c012b06]⟩,⟨2,0x1861af5f1585819b0d9b0d0a,0x110101200100,[.raw 2 0x35ddfdf 29 0x134012c012b06053b0a3605350a330a24021a0619020d32030a011415]⟩,⟨2,0x28279c4067462b8c360df76,0x10011021111,[.raw 2 0x3df5f55 12 0x13a0132012d020308013602]⟩,⟨2,0x69c0d947f2d0a77575307bee,0x121001010011,[.raw 2 0x377ddf5 12 0x132020b04013a0134012b06]⟩,⟨2,0x7cd31ed32065bf4ac7805fe,0x111001020011,[.raw 2 0x357dff5 8 0x132020b04013a02]⟩,⟨2,0x13cbcac9380ed48a063e9738,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x22702145d17a5ed1f0d80534,0x1010010201101,[.raw 2 0x1df7f5d 25 0x193b0f350533052d0a2b022002170216040e14130131020104]⟩,⟨2,0x18957eabc08b20e749d73190,0x1000100211110,[.raw 2 0x1fdfd57 23 0x13b0201040f3505330f31052b022002170215040e1411]⟩,⟨2,0x8ec3bc8fbebab7f408859a4,0x101101210010,[.raw 2 0x375ddf7 25 0x131020104193b0f350533052d0a2b022002170216040e1413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16793.length) := [(0x3311a70b30c8a0dce94725a14,1,18),(0x1d150794e99de4ea0bb74dfe8,1,19),(0x182b0ee12c598104cc4cf864,1,41),(0x808fe97f29c4518b0058a5cc,3,40),(0x21cfe58758a854d2878274dc,13,43),(0x1b01922211d92340bba124e60,13,55),(0x7e4759eff12dda21a8e923d4,14,14),(0xbc4e9cd7913db39a424c372,14,39),(0x9ebc95839307fe2d458c90f8,14,53),(0xbc6853715baa308c2d83db6c,16,26),(0x5fe670e97062724f1c6faa8,17,39),(0x46c05f11952854f40b986a64,17,53),(0x26971a79a8702b306c8cfa6d6,17,55),(0x1b7d76fbd426567bcfbd5158,18,25),(0x3bb4f949dfa981f2f46881c2,19,54),(0x561435bdabba9ddc62fc99aa,20,51),(0x15525fd116780b983b09e4408,23,49),(0xdfbc7f1470c0a93aaddd5714,23,50),(0xab162bfc4393a72344675e88,24,31),(0x24bf93c21bfc97302143fb166,24,46),(0x1067f1cf9c2307d3cd6f4a806,24,53),(0x383e56d2e30d0826c6203750,25,25),(0x5dea2b4211441e3a5588d0c,25,42),(0xae2289784573a93fd6436b9c,25,43),(0x124d69990fe2165fc73791f0,26,26),(0xabb29926bc3bba5fffec510a,26,53),(0xadcab7863e61373074111dcc,26,54),(0x693df3cc7476e05a64a3be24,26,55),(0xd92d68e6a9375149d9825450,27,46),(0x9d72d30e5841ba87a345d780,27,51),(0x1044e4dd76a60808bd3dae288,29,29),(0x3fe135af0fe1a2c6171971256,29,49),(0x177b383954590d72be4be0728,29,50),(0x1c354f27b582788d92d7812c0,30,31),(0x689a21868e3040559df1bc78,30,46),(0x1f131f2ae4282a2cd6fd47c80,30,51),(0x4ce4c8a7dd857447f4bd8084,30,57),(0x7d50c2b433d2ae54e84c01e4,31,31),(0x2cf4370876210ccae4b8ce4c0,31,51),(0x101f870a0ec381dc94dbb089a,31,53),(0x3e606ab56ce20a1abbe2731d8,32,36),(0x6902b1d6a80fb2bf9d2aad8,32,39),(0x2e108f5f59b14ff3c498149be,32,54),(0x11edd3952e8c0d49497306906,32,59),(0x282bee04f84e105c28c8ef412,33,53),(0x1417ed38f871b2be00691e0,36,38),(0x2e873d62f9b2d57c03eb5b70,36,41),(0x1905b86eb67d3480849f6d3,38,39),(0x70b29a0c91d97d3c2dace4bb,38,53),(0x28b8e44ec46f43acb6ee0d06,38,59),(0x2244cb947ccdcb662299115,39,39),(0x56a3ee3162287932937d3569,39,44),(0x54f0f65e2eff2522fa231cab,39,50),(0x46823a2f7829a69aa7cd8621,39,51),(0xfb3bfeb794bc009f2bd08c7,39,52),(0x15485bce37cabbb0955f21a8,39,55),(0xc83b6736e491488745e6dc,39,57),(0x49d735850df6c2efeb0690b8,39,59),(0x2f35ab614c0176e78cef6e07,40,50),(0x3d66754144f05056e80d1e97,41,46),(0x1e285ed5a2747ecd0ac577f8,41,50),(0x4875480180a4c76455de11cb,41,53),(0x532f5bf41ba2088592275992,41,59),(0x13db331f3f77d947c7e1be6f,42,46),(0x24d763b050dfaddaa19bea78,42,53),(0x3887041788da3f9f0cd1e231,42,59),(0x1554cf7a8d0c79805b309f8ee,49,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t16793 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16793

namespace W113Vega13.C00.N16795
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16795
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16795.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x2fadb20a10f47ce7e306a2,0x110201001110,[.raw 2 0x35fdf57 32 0x13c0201b4363c3541337330732f372e022901f024161a1a192e18461702de19]⟩,⟨2,0x7e2f1bb10a0056fc9e627c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013802]⟩,⟨2,0x8e99cdf693769c0405a99c,0x120101001110,[.raw 2 0x37ddf57 32 0x13c0237391936503541325f30282f01281e230a1a1019101804151a0f01911b]⟩,⟨2,0x26ef415ed2f2e1b8825d5e,0x1021010110001,[.raw 2 0x1f775fd 32 0x37391936503541325f30282f01281e230a1a1019101804151a0f01911b013c02]⟩,⟨2,0x997bed9482e9314b609bc,0x12011000111,[.raw 2 0x3df5fd5 10 0x1330206040136020304]⟩,⟨2,0x5a97f36c15656ff7b6638c,0x120100111100,[.raw 2 0x37df55f 27 0x53c053a0a36053505340533053202210420021a020f1417012b02]⟩,⟨2,0x4b013454cd0ca66df6531a,0x120101010001,[.raw 2 0x37dddfd 25 0x12f02053c053705360a3305320a2b1e230618041014031415]⟩,⟨2,0xb213c5ba381e1e1354822,0x110210001111,[.raw 2 0x35f7f55 12 0x1330224020b020308013902]⟩,⟨2,0x484e9f740318491d4136c6,0x1012011000011,[.raw 2 0x1df5ff5 12 0x12b0201360133012c040308]⟩,⟨2,0x1b6b775cec35c4ab3ed1e6,0x1001201110000,[.raw 2 0x1f7d5ff 12 0x1390201330224020b020308]⟩,⟨2,0x9517390b61645af268230,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x3e6dd0e6eeca4ed3cdb0d2,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13a02013b02]⟩,⟨2,0x1a887fa72f7201ed09eed0,0x1000110121100,[.raw 2 0x1fd775f 8 0x13a020132020b04]⟩,⟨2,0xf163f9891523d1a53f74,0x20110101100,[.raw 2 0x3fd775f 18 0x13c013a0139013501330a0132020c020b06]⟩,⟨2,0x141d55c3548e330ad043a6,0x1020110101100,[.raw 2 0x1fd775f 12 0x13a0134012b060132020b04]⟩,⟨2,0x32894ed4e06f59c3e5f6b6,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x322e9c1b63ca63a35190ea,0x1001210101110,[.raw 2 0x1f77757 25 0xa3c05370a360f2e0a2b0a240219061802101e031415012f02]⟩,⟨2,0x28bc8b5a2d9e20269774ae,0x110201010001,[.raw 2 0x35fddfd 25 0x12f020a3c05370a360f2e0a2b0a240219061802101e031415]⟩,⟨2,0x15364cc6becebfec307e0e,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x6912150a3d8fe08ed1a5e,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0x35c71b297d675ecafcefd0,0x111201000011,[.raw 2 0x357dff5 16 0x13c0136012f012e012b02030c013a02]⟩,⟨2,0x14f7c9c53d10bf141f3faa,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,0xd64fece605852e0c2003e,0x110101211000,[.raw 2 0x35ddd7f 31 0xf3c053a0a3805360f350a3205310a2404200219020f020d1919012e020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16795.length) := [(0x2fbe33ad12e3e110e5cbc7c,3,17),(0x1f592e077099a6b4938e4,3,38),(0x21ab42d9c197bd5079cd08,12,40),(0x3b1289be3a20030280c940,13,14),(0x373259259e72201a9606e0,13,18),(0x31f16b2ff0e0779705b3d0,13,46),(0x61edc786803ad2327a69b4,13,55),(0x32eee28a61a09c9edaea10,14,16),(0x75fdf20dffde8f07979064,14,26),(0x7967c6bf36160f5ad41f8,14,51),(0x247e73ea76e77a2bfa92d0,15,26),(0xe33a4aa47a34b141c7ec74,15,36),(0x6d7889ee5790a5092f5072,15,58),(0x8ded36e52dbc1beb7f95f4,16,26),(0xadc738eb340644ba9be6be,16,44),(0x2d14aa9687809ebd06ee24,16,45),(0x142c010650e0f72053f7c4,16,55),(0xbfd53de709c41b750da6c,17,24),(0x257fb4d70cfc2807f3ecf2e,17,54),(0x466e61a46a8a3bfb8c7562,17,60),(0x9da5cf5b24233d58c908ce,18,50),(0xe5db728b231e482e7f8ede,18,53),(0xe5648ce5d115599c464486,20,53),(0xaa6b320a58c23dcf9a46f4,22,53),(0x46b610308974b7e22cde56,23,47),(0x8ef06ca96a59e75b534584,23,50),(0xc4e1f7394950fc82bae546,23,53),(0x496a310a62d5e32071f612,23,54),(0x5f8b6f13eac621997ba6e4,24,24),(0x96443f4d7583fb68766f1e,25,46),(0x68db194d25e162f0a5247c,25,50),(0x12e2d9226356b8de1df636,25,52),(0xd309e8058def52d562e1e6,25,54),(0x563a9bad66ad7b343023a,25,57),(0x6ed2d1cf5c3694e9388c80,26,26),(0xd2e9975ab5d64707a3c968,26,44),(0x469c114847ad117ed1ef5a,26,54),(0x8e55ede94422ebc46da0ce,29,44),(0x7e348459343fe4629ac2de,29,50),(0xb908692c5ec9ea080c1f6c,30,44),(0x9676a778144fda8a5ba75c,31,51),(0x30cc1fe22876a3e9ccfea4,31,54),(0x230114a7430d0251bb0b8d0,32,36),(0x7b92d8f1275ff330c7ed80,32,46),(0x735345aac0ab54821eac68,32,54),(0x20bb40b821e7c726a51314,33,33),(0x3b764c10f8cd6056e12ebe,33,44),(0x8e22363e67a2e9e4ca880e,33,47),(0x10c4a8504b6402039893268,33,53),(0xad649b46d7768c1a20a038,33,54),(0x1d78dae1a026a15a58ad76,35,39),(0x53c8f32f2985f22c890f1e,36,38),(0x17cf90c44581062a7914fd,38,46),(0x2c692708f169f2a4b1a705,38,53),(0x10ed5837786af0c0f239c4,38,60),(0xb17d1ab64605dfb0ef6ab,39,43),(0x364905dc15f7e4bca0b1b4,39,48),(0x11423194d73a7009d6b945,39,51),(0x18e69c2d9d5782828a3b50,39,57),(0x262a91a9db213e09bdd520,39,60),(0x24f29ad6a487fb33616d1,40,53),(0x68b45454067f996d0b1ff,40,56),(0x10eb4cb7c99dfb72db1c91,42,51),(0xba05450c55edf4331036,42,53),(0x9e40ac469a6cfc992d1d,42,58),(0x2fdd65df74803c037c638,42,60),(0x43553cd0ec940d8ddcf9da,56,56),(0x29c111a642b8b6da9c0eecc,56,57),(0x904b533dec22d09e866538,57,57)]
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
theorem conclusion : AffineWireTree.Solves t16795 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16795

namespace W113Vega13.C00.N16796
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16796
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16796.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3898bb9ab41c,0x1001010210001,[.raw 2 0x1f77dfd 23 0x13c0205380a370a340532052e0a230221061e02131913]⟩,⟨2,0x215792656b0ec,0x1001010110002,[.raw 2 0x1f775ff 12 0x13c020137012f012e020308]⟩,⟨2,0x991d7e5a2bbc,0x1001010111002,[.raw 2 0x1f7757f 12 0x13c0203040137012f012e06]⟩,⟨2,0x2056644eb36e,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,0x15a94f2b7ee56,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013802]⟩,⟨2,0x5f5cc62bac88,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013902]⟩,⟨2,0x104c8624a8ba8,0x110101000112,[.raw 2 0x35ddfd7 12 0x137012f012e06013c020304]⟩,⟨2,0x7c8c5eceb6e4,0x110101001112,[.raw 2 0x35ddf57 12 0x137012f012e020308013c02]⟩,⟨2,0x92e5cb05b6e6,0x1012011000011,[.raw 2 0x1df5ff5 12 0x12b0201360133012c040308]⟩,⟨2,0x914a85b3ca7c,0x1012011001011,[.raw 2 0x1df5f75 14 0x12b02030401360133012c020308]⟩,⟨2,0x17f65b21ce330,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0x120d313f425fe,0x110101200110,[.raw 2 0x35ddfd7 39 0x1af37323602de34029332642e7d2d01e12c022a082701fa24141d6419321003f41b013c020304]⟩,⟨2,0x9107f487412c,0x110101201110,[.raw 2 0x35ddf57 23 0x5380a370a340532052e0a230221061e02131913013c02]⟩,⟨2,0x1e53dc71a11e6,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013c0137012e020308]⟩,⟨2,0x2536e916de5e2,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13a02013b02]⟩,⟨2,0x12ff91caba5fc,0x1000110121100,[.raw 2 0x1fd775f 8 0x13a020132020b04]⟩,⟨2,0x34c2c7014f4,0x1020110101100,[.raw 2 0x1fd775f 12 0x13a0134012b060132020b04]⟩,⟨2,0x9f26891a4306,0x121001010011,[.raw 2 0x377ddf5 12 0x132020b04013a0134012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16796.length) := [(0x2f6373a41f89c,0,54),(0x1c2ad6ef21cc,1,26),(0x53c3b479846e04,1,35),(0x15c12d11fde7aa,1,44),(0x9a8392f5d76f8,1,52),(0x1166cdfc68a9e2,1,60),(0x7546e6fdee70,3,17),(0x1397059b476a8,3,29),(0xb6e2232a58afc,3,33),(0x1491a267ac284e,3,54),(0xdb3aedc1d9cb8,13,46),(0x411e995e613ee,13,53),(0x167ebae4f2e430,13,55),(0x6ca8ecc933d4e,16,55),(0x324e4a3412e4a,17,54),(0x123130325e740,18,54),(0x398c6f2fc2e5c,19,50),(0x12373bc39ca41c,24,36),(0x83ccab9b169bc,24,46),(0x64a641220f88e,24,53),(0x27e9f80a8c29e,24,55),(0x2a63d7f4f9de4,25,50),(0x5bfc6058ac72c,25,53),(0x986c4cb569a8,26,53),(0x14b5bf7466208,26,54),(0x37c7a15362522,26,58),(0xbbe0eb1e0388,29,50),(0x2eafa9e8fd2a8,29,55),(0x4622d1b36e4d6,30,52),(0x285e993a76f16,30,55),(0x5e9501957e70e,31,49),(0x1b189afeb77b0,31,51),(0x852b222fbdf86,31,52),(0x6e11daef06082,31,55),(0x224bb1e711efc,32,36),(0x9811550e86e4,32,50),(0x24035fcc8400,33,36),(0x13a49531205fc,33,54),(0x11aa26a6d54d4,33,55),(0x441275b7dd1e8,35,35),(0x34f704aca4d6c,35,53),(0x20edf2bc9caa14,36,44),(0x290c0becfcb6c4,36,47),(0x804da6283457a,36,50),(0x14d296c366b336,36,51),(0xad94a7d3e7668,36,58),(0x34c5e52596c3,38,53),(0x7fd5dbf1563b,39,46),(0x2998db74d586,39,51),(0x11601694a7235,39,57),(0x113392a7d0fb,41,50),(0x111544b1c31880,43,53),(0xaf57ca9bb5c03,44,52),(0x150187a12633d5,44,54),(0x371ca68a73a99,44,55),(0x18fbed1b94b746,45,46),(0x13bca615f1497,45,54),(0x336f042041ed0,46,51),(0x4b550dd8a02e0,46,55),(0x8f77dfba7a732,47,50),(0xcc4e302b558ef,47,59),(0xc775b591b2938,49,50),(0x3823ad1d7660d,50,54),(0x6d49b6d5c99df,50,56),(0x61ca7edd9399e,50,57),(0x4f377c087891e,50,58),(0x78670ba4feac6,51,51),(0x26869854dd0e7,51,52),(0x822eb449a2d6a,51,55),(0x6e53cb693d87d,52,52),(0x880d4c164b9c7,53,53),(0x4ca6e605b6835,53,58),(0xdc0c5f51411b,53,60),(0x17d97fc70e2832,54,60)]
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
theorem conclusion : AffineWireTree.Solves t16796 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16796

namespace W113Vega13.C00.N16797
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16797
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16797.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xedd781be296809800c,0x110201000011,[.raw 2 0x35fdff5 24 0x13a022404012a01290128012701261421141a461801af11]⟩,⟨2,0x3fa0c6519bc34f20de,0x110201001011,[.raw 2 0x35fdf75 30 0x13a02240203060a360a333730412c0a2b02290a2402193218020f018215]⟩,⟨2,0x99616aeeab7e3dddc,0x110201010001,[.raw 2 0x35fddfd 21 0x12f020a3a0537052e0a240219061802100a030a11]⟩,⟨2,0x8c2171b86e82f46b4,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x7be940bb7e57688d00,0x1002110111100,[.raw 2 0x1fd755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x3c1af326f729fb979e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013802]⟩,⟨2,0xef03d48b9914359de,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013902]⟩,⟨2,0x2d0035acfe9e5b2c9e,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,0x17c6e83407df7fde56,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x9ecd69a6f4cbb5274,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x963be195cfbccec4b4,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0x1ba1abf69a2ef15338,0x100101210100,[.raw 2 0x37ddddf 29 0x12c02053a053805360a3505320a2b0a24041a0216021402100a031419]⟩,⟨2,0x2eee6a50ed31c48078,0x1001210101110,[.raw 2 0x1f77757 21 0xa3a0537052e0a240219061802100a030a11012f02]⟩,⟨2,0xa19dd5aded657ed40,0x1021010111100,[.raw 2 0x1f7755f 23 0x5370535053205300a2302200618020d0a11013a022404]⟩,⟨2,0x3621836fd455bdd066,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,0x208fa2b469177e86fa,0x120101000011,[.raw 2 0x37ddff5 23 0x13a02240405370535053205300a2302200618020d0a11]⟩,⟨2,0x28266bb88e2a78cf50,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,0xa60ab5074310c8d1e,0x1120101001110,[.raw 2 0x17ddf57 31 0x1370205393736018c3573336e32372f01291620221936180a150c0f01c319]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16797.length) := [(0x1cc2d2ac0b1e6ddc7cc,3,32),(0x2002520b6347870e04,3,33),(0x325120334c40c9960,3,38),(0x1028a7015e8bd253b4,3,41),(0x5e6707fe298ab3e67c,12,13),(0x6632a7dac2189280d8,13,26),(0x1d093934dae9ea68720,13,55),(0x1884c85cd3e2dca00dc,13,58),(0x1709570315db3ef2cc,14,55),(0x7305be96e973ec9624,15,53),(0x2fdaf8caa50425a428,16,45),(0x8263a3eeef993314f2,17,44),(0x31376a4b3405961a16,17,55),(0x74a89bd2867a95950c,18,25),(0x1b97408b42c77bf9f2,18,58),(0x1af113407e41510b84,19,25),(0x233ff27f5ff67e89cc,19,50),(0xb0c4a427e956ca1940,19,55),(0x50e8d7790e939f433c,21,36),(0x487ba23f6f002c139c,22,36),(0x89c00b39d5566814a,22,53),(0x8bab822b7cf9dda134,24,24),(0x1d96f6bea458dad45c,24,38),(0x7421b81c0009c2b2e,24,39),(0x79eb07907ee96952de,24,53),(0x3090416874687c3570,25,26),(0x10a471710638c21908a,25,46),(0x14c5efefe28ab8e6fde,25,50),(0x5a3211642e238b4158,25,52),(0x5c59183ed516744bc0,25,54),(0x94dce181ff25379188,25,58),(0x919aa80affcbc60e8,26,36),(0x19435777fad91a6472,26,44),(0x1393670186569fefa52,26,53),(0x2356586805ebc601db4,26,55),(0x2c91b1e5fc6c75fe68,27,53),(0x5d6f70b180bb2da502,27,55),(0x1756d7c61560d1d4c8,28,44),(0xe69f39fd1ab957425c,29,44),(0x9c0be5c4b0580ab332,29,50),(0x14d4006e44b2c56892,29,58),(0x97bea8574a8fdf827c,30,35),(0xd654964a56015298c,30,50),(0x386e855823ff4364ce,30,52),(0xc6057b75b3a552f3ee,31,55),(0x73df39cb26069b1a20,31,58),(0x2489706eb7112bb2b94,32,36),(0xf4594b289ac2a29d28,32,44),(0x3f59ee3c2453bf6680,32,50),(0x105c41c264df05166fc,32,52),(0x20c77b13f1e2f5da9bc,33,36),(0xe500878b2da33b7d6e,33,44),(0xbf3e649a569c981c10,33,50),(0x205d385933b792961fe,33,53),(0x2822a63ddd59fa5e32,33,55),(0x198e2b3cd2cfc66414,33,58),(0x174d8e4932d2bfcf296,36,50),(0x1764ae0c47ecbcd8d7,38,53),(0xe00e4957986169f67,39,44),(0x2a768930e2a6e16b74,39,51),(0x17e3556849701c1d27,39,55),(0x119861ffdad173e3c3,39,57),(0x45eeb17a284b81203,40,53),(0x1ab78180cc19731b4e,40,58),(0x18411b67e5f5d655f3,41,53),(0x2e0f7cd04e5175b82,41,58),(0x3674410a7b769f870,42,58),(0x3d26a15a221170f5c91,45,46),(0x15b74c365e4c450590d,45,48),(0x4b3b2d74556bd45196,45,54),(0x539155cef8cc9ec833,47,58),(0x6b8ba9f3a03405345d,50,50),(0x198d791a809d0f0e9bd,50,56),(0xd8d7403744599ea587,51,53)]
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
theorem conclusion : AffineWireTree.Solves t16797 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16797

namespace W113Vega13.C00.N16801
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16801
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16801.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2511a,0x1021011000011,[.raw 2 0x1f75ff5 27 0x12b02053805370a360f340a3204210620021a02180210040f2317]⟩,⟨2,76634,0x1012011000011,[.raw 2 0x1df5ff5 12 0x12b0201360133012c040308]⟩,⟨2,34958,0x1012011001011,[.raw 2 0x1df5f75 14 0x12b02030401360133012c020308]⟩,⟨2,0x34805,0x210010000111,[.raw 2 0x3df7fd5 10 0x1390201360206020306]⟩,⟨2,0x3663e,0x210010001111,[.raw 2 0x3df7f55 8 0x138020131020c04]⟩,⟨2,71211,0x120100110100,[.raw 2 0x37df5df 27 0xa390a361434143205300f2c0a2402190218060f1e15012b020304]⟩,⟨2,29808,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x1f81d,0x1201011010011,[.raw 2 0x1f75df5 6 0x13a02013402]⟩,⟨2,68676,0x110101201110,[.raw 2 0x35ddf57 12 0x13402060201060137020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16801.length) := [(1808,0,0),(5639,0,1),(5821,0,2),(5068,0,3),(3790,0,4),(4253,0,5),(6036,0,6),(5139,0,7),(5635,0,8),(5578,0,9),(6121,0,10),(4589,0,11),(5524,0,12),(2270,1,1),(4435,1,2),(5002,1,3),(5234,1,4),(5405,1,5),(4736,1,6),(4982,1,7),(4758,1,8),(4776,1,9),(4761,1,10),(5279,1,11),(0x17e0fb,1,12),(0x43b0b,1,32),(0x1c3d39,1,44),(0x275eae,1,47),(2121,2,2),(5003,2,3),(5253,2,4),(5450,2,5),(4691,2,6),(4994,2,7),(4690,2,8),(4719,2,9),(4656,2,10),(5442,2,11),(4761,2,12),(0x1617a4,2,54),(2521,3,3),(5056,3,4),(4987,3,5),(4962,3,6),(5005,3,7),(4998,3,8),(4989,3,9),(5015,3,10),(5003,3,11),(5008,3,12),(0x5b776,3,25),(0x23180e,3,37),(0xa85fe,3,43),(73253,3,55),(1621,4,4),(4371,4,5),(6338,4,6),(5245,4,7),(5638,4,8),(5553,4,9),(6353,4,10),(4813,4,11),(5432,4,12),(2283,5,5),(5625,5,6),(5094,5,7),(5319,5,8),(5358,5,9),(5564,5,10),(4764,5,11),(5335,5,12),(1994,6,6),(4795,6,7),(4525,6,8),(4522,6,9),(3983,6,10),(5247,6,11),(4532,6,12),(2484,7,7),(4960,7,8),(4947,7,9),(4850,7,10),(5044,7,11),(4983,7,12),(2372,8,8),(4754,8,9),(4503,8,10),(5193,8,11),(4787,8,12),(2384,9,9),(4490,9,10),(5192,9,11),(4804,9,12),(1990,10,10),(5256,10,11),(4597,10,12),(2349,11,11),(5053,11,12),(0x329d87,11,50),(2355,12,12),(0x5769d,12,39),(0x334211,12,54),(0x124d17,12,55),(0x8e1b2,13,36),(0x59a0d,13,46),(0x19c83,13,50),(0x297bf,14,50),(91931,15,36),(0xaf871,15,56),(14123,16,57),(0xbeda0,17,54),(0x5d061,18,50),(0x97f34,21,50),(0x1851c4,22,36),(0x1f78d,24,46),(11369,24,51),(54021,24,52),(0x37a46,24,56),(0x50226,24,57),(0x356f3,25,46),(0xc8c3f,25,48),(0x3b54b,25,51),(0x2a0bb,25,52),(0x98eee,25,54),(1272,26,54),(27421,27,50),(0xa1f97,28,36),(0x1eb93,28,50),(64544,30,50),(0x31964,31,50),(0x2978e,31,54),(27757,31,57),(32496,33,39),(0x1a1b0,36,37),(89148,36,41),(49487,36,42),(0x1ff410,36,44),(0x90811,36,46),(0x4e860,36,54),(0xe4c3c,36,55),(0x2b8ef4,36,57),(0x6e05c,37,50),(18617,38,56),(0x24236,39,46),(36007,39,48),(10531,39,52),(62433,39,56),(9437,41,50),(0x196a43,43,54),(0x1c9bf1,43,56),(0x3d507,43,58),(0x33739,45,50),(0x6a37b,46,53),(66785,46,54),(0x614cd,46,55),(0xcb71e,46,58),(0x3f93a,48,54),(0xc3b77,48,55),(0xbc86f,48,56),(0x17b5dc,49,52),(0x7f83e,51,56),(0x14ec34,51,58),(0x61e38,52,55),(0x1368d9,52,57),(0x52d79,56,56),(0x49617,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(96614,![2,-1,-2,0,0,-3,-4,4,2,2,0,-3,3]),(1399,![19,10,0,0,40,5,-23,-7,-11,-11,-29,13,6]),(1100,![24,-24,-40,0,-13,11,6,1,-7,-7,2,24,-1]),(0x46d04,![2,1,-2,0,0,-2,1,0,0,0,-1,4,3]),(0x1ec87,![2,0,-1,0,0,-2,-2,3,0,0,1,-4,4]),(1190,![40,-20,-17,0,40,25,-37,-4,-18,-18,-34,6,-22])]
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
theorem conclusion : AffineWireTree.Solves t16801 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16801

namespace W113Vega13.C00.N16802
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16802
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16802.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1470f615fe6111138c22fa,0x1012011000011,[.raw 2 0x1df5ff5 25 0x12b02053a0f380a3605320a31052e0221041804110a031415]⟩,⟨2,0x15d62939495c1c30ef188,0x1012011001011,[.raw 2 0x1df5f75 29 0x12b020304053a0f3814360a3305320531052e0f2c021d041804111e17]⟩,⟨2,0x14fc61dafc9b35c67534a6,0x120100111100,[.raw 2 0x37df55f 19 0x53a053805360420021d021a020f0f0f012b02]⟩,⟨2,0x1a476143f681cc1262f4,0x102100110100,[.raw 2 0x37df5df 29 0x53a0f3814360a3305320531052e0f2c021d041804111e17012b020304]⟩,⟨2,0x913ea84b643dd0df7359e,0x210010000111,[.raw 2 0x3df7fd5 10 0x1390201360206020306]⟩,⟨2,0x7d63d285f394fa594250c,0x210010001111,[.raw 2 0x3df7f55 8 0x138020131020c04]⟩,⟨2,0x36d7fe0946e6868e1e66,0x120010000111,[.raw 2 0x37f7fd5 41 0x1390203f43a03a9360cd9321728252702ac2402b6203c1901c81801dc17501013f60c08fe030da41b]⟩,⟨2,0x1f973e8d7bfc3f65790da2,0x120010001111,[.raw 2 0x37f7f55 36 0x1380206d23a02c53606d23202f72b1729202605ee24019619141801be1107b60c09fb17]⟩,⟨2,0xf2c18be076e80f5e0238,0x110010000112,[.raw 2 0x35f7fd7 17 0x13902053a052b02210219021804120a0d]⟩,⟨2,0x16555e9f2fae7e89693d0,0x20110101100,[.raw 2 0x3fd775f 12 0x13a0207040132020c020b06]⟩,⟨2,0x159d4f79e3d8be4b41cd0e,0x1020110101100,[.raw 2 0x1fd775f 33 0x503a05381435142d282b01263224061f081918180810060f780c781b0132020b04]⟩,⟨2,0x66d2f2cf113c34d7efdc6,0x120101010001,[.raw 2 0x37dddfd 29 0x12f021e3a1438053619320a2b02271e230c1a0a180410080d1e0c3c19]⟩,⟨2,0x44d00cc318cb4e2689f84,0x120101011001,[.raw 2 0x37ddd7d 34 0x12f020304323a463919364b322d300f2c0427502314191e180c10060d5a0c01821b]⟩,⟨2,0x1796545c99050363e70fa,0x110101201100,[.raw 2 0x35ddf5f 44 0x193a0a350a2f0a2d052c01270a2304210212061114062d17053805370a360532052b0a24041a041902101413]⟩,⟨2,0x23a0b29f06e053b38f300,0x1001011210001,[.raw 2 0x1f75dfd 12 0x137020c0206060134020104]⟩,⟨2,0xaac0a09651af359d0e9f4,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,0x12a9c9db3614baa3bf298,0x110101200110,[.raw 2 0x35ddfd7 33 0x323a14393732232d372c03271e241423022114130e100a0c6e190137020c020306]⟩,⟨2,0x981b50dae3d35d3b0925c,0x110101200100,[.raw 2 0x35ddfdf 50 0x413a053905360a35282f3c2c0a2b0227142304190413100e5f190f38143605350a32052b1424061a0a19021802143c032317]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16802.length) := [(0x10ee1f383ba3044294511c,1,17),(0x4aed4f4fe865e175aefc0,1,26),(0x60237f1c677a3e95a517c8,1,33),(0x1326c312fb85a95c954d86,3,38),(0x12ae235fd97e457b89678,13,14),(0x10fe2a329c106cc4edd3e0,13,31),(0xd6fb15d6b0bcc6f4bcb46,13,46),(0x31a7a9a018ccb1d774898,14,39),(0x259574e966e43d1861f4cc,14,56),(0x702870788d31b79c42d6c,15,56),(0xc69ec798bd03ce8962910,16,24),(0x3375e5196e5a322f077f70,16,36),(0x14f1c6a6001b2b99ae2b0,16,44),(0x88c12c45cbdb60f687b62,16,56),(0xe2ac0336b20d222901ecc,16,57),(0x4d303b184fd3aaed47124,17,39),(0x4a517778f293db24e27126,17,54),(0x620490abb4af1ed882660,18,49),(0x87b552e825b78a7e6c698,19,24),(0xf20c5872199e4e82ff4b8,19,25),(0x7c2a7a3507779218020ec,19,54),(0x15c1b83638d3e200a536ce,20,57),(0x52270a7200cae4135e64c,21,25),(0x7ba036620f34811b942f84,22,36),(0x5fffb81507cea220b0494,22,57),(0x10f746e6330c947b487bf8,23,55),(0x1bd4a02110534412ac4a84,24,26),(0xd9b70a070e3041324a0d4,24,30),(0x219695154181f857e3e2,24,42),(0x4efd5827e206b343e4ac4,24,44),(0x626de1481865c1c568494,24,46),(0x218d28fbbbe5ced1a0a93c,24,52),(0xad4b5376dc7ba5fef950a,24,53),(0x3284706e860ba21fb54bc,25,25),(0x653c76a4b995256705ecc,25,26),(0x24464ee88d42bba5656756,25,46),(0x54b0b29027db460d97902,25,50),(0x3f82c63ff9e5975e2c802e,25,58),(0x2ad7ac7bf6ab16c8d8ba70,26,36),(0x3670d8357f4a3252a0250,26,54),(0x28cb19adb41f029da35a6,27,49),(0x4d18b6f0b95b222cf86aea,27,50),(0x22b7e83ff4f9d311d65300,28,36),(0xc2eabd2f5ceb2e53ff730,30,44),(0x41c8793f38d35b42574592,30,58),(0x440060ad0fc999a0bad0,31,39),(0x54566a3421f704fda0758,31,49),(0x2474938e5e26c99cad499a,31,50),(0x1d2f5cbb684750f466b80,32,36),(0x4cb93c15e2f9dce51b598,32,44),(0xffb639b1c809fae39780,33,39),(0x2435fdc3091feb2ce0e880,33,44),(0x5bf1aa47c09fa95f73ea30,33,49),(0x6b3b34700933e215d57b2,36,39),(0x6d26351cb6c7ac845efe4,36,41),(0x937a3f0eeecfad3b98d34,36,42),(0x1b3c7ae7cb5244452bcd5,38,50),(0x4d84295f69b99ad320d19,38,58),(0x6e98b642730a885f1d9c4,39,43),(0x94bd6e0e343a5b2ff9683,39,46),(0x2f72bc256cb4dd69493e,39,50),(0x233affc2a5d5ece7d2783,39,51),(0x43a9a69875606454ba9d1,39,58),(0x32e411504ab7c59fd0e50,40,50),(0x186c8fd0129952f207f78,40,58),(0x2a3d4fa3e64e438634644,42,54),(0x9f5bb0474503a0d14f35,42,55),(0x380426920af2c13449c40,42,56),(0x17268c5cfa17513275cc5c,43,43),(0x1e323fc908a7a13d37bbca,44,44),(0x2be6bdd9efd3c9dad2fa1b,46,54),(0x1a077bf8190699b7d8a0ad,46,55),(0x181be40ebbcd8c3751d98e,51,55),(0x13c99886d1aae4efc292d0,53,58)]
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
theorem conclusion : AffineWireTree.Solves t16802 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16802

namespace W113Vega13.C00.N16804
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16804
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16804.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x35da3f1805618ec3db50e3c,0x1021011000011,[.raw 2 0x1f75ff5 27 0x12b02053805370a360f340a3204210620021a02180210040f2317]⟩,⟨2,0x260ec10f8693a5ba94633648,0x1012011000011,[.raw 2 0x1df5ff5 25 0x12b02053a0a3805360a3405320a31052e0221061802111415]⟩,⟨2,0x1019f0de7604f854f221853c,0x1001010110002,[.raw 2 0x1f775ff 16 0x137020c04013a01340133022402060a]⟩,⟨2,0x439303afbcf372d48cf8bc0,0x1001010210001,[.raw 2 0x1f77dfd 31 0x137020c040a3a053932340f320a2e052c0327322428231621021e0c195019]⟩,⟨2,0x2c493efaf33916b8edf04bbc,0x110101001112,[.raw 2 0x35ddf57 16 0x13a01340133022402060a0137020c04]⟩,⟨2,0x46284d340270497b9a72e3f6,0x120100111100,[.raw 2 0x37df55f 27 0x53805370a360f340a3204210620021a02180210040f2317012b02]⟩,⟨2,0x2f472740cd0e9b89838c0f16,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013902]⟩,⟨2,0xf1e34f3462727bd46b56f24,0x210010001111,[.raw 2 0x3df7f55 29 0x13802193a19390196364b2f4b2c322b042701261e190a121411029317]⟩,⟨2,0x1322fc7ad8f32a5dad3f73c6,0x120010001111,[.raw 2 0x37f7f55 27 0x13802053914360a340f321e2b14240a200219061802150a0c1e17]⟩,⟨2,0x376a1026f744b350068c604,0x1110010001112,[.raw 2 0x15f7f57 12 0x138020c040139012f012e06]⟩,⟨2,0x876b40df41b081f3c63de46,0x102100111100,[.raw 2 0x37df55f 25 0x53a0a3805360a3405320a31052e0221061802111415012b02]⟩,⟨2,0x2cea454493d9954d83a2b9f2,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201390138012e020c08]⟩,⟨2,0x1630b83251502e67ce99035e,0x1112010000011,[.raw 2 0x15f7ff5 16 0x1380136012b06023901380133012c08]⟩,⟨2,0x2baf261d62039e20fba3316,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13902012d02]⟩,⟨2,0x2710cf9bba5ef74ff69bb55a,0x1101001011012,[.raw 2 0x177dd77 16 0x13a020139013501330130012c02240c]⟩,⟨2,0x220dd065f6f3cd58467d3e0a,0x1021011010011,[.raw 2 0x1f75df5 19 0x5320a2b022102190218020f020d0f0f013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16804.length) := [(0xaeb8df892ac897065e9a80c,13,48),(0x5156e463b424af62e136905e,13,51),(0x28f77eaa2e3c4ae86288b05a,13,58),(0x5ff8d9525b5e364e0b4d40,14,39),(0xd29bc01f8deac1898db268f4,14,51),(0x52e8c8da6753446606ca6274,14,54),(0x18bedfe244c117e89267b74a,14,56),(0xf67bf29022c7f38b50c65c,15,46),(0x18293f8295085394540089a8,15,56),(0x1deb320d9ea4ccff59aa9054,16,24),(0x250c2218196236b1f34994dc,16,26),(0x5d7752f510b1cdb0c957630,16,48),(0x3a00ce8f3817592998f9761e,16,56),(0xfc824f7b02073c2f50dca02,17,39),(0x6e21460d6864fe364c19b96,17,44),(0x1e3a22ef51760a024c1f39ae,17,54),(0x75f7b15b7cdbd8b92b36f354,18,54),(0x2222926df334466ba6b49c8,19,44),(0x37715b2f474d390a040ee1d8,21,54),(0x69a6d5733c995f60f0ed622a,21,55),(0x33815cc64d781c40fa425a0a,22,56),(0xb4f27e06ff94102b5c0465ca,23,50),(0x66b9615ece48e875f52b214,24,24),(0x366bf2a83b4ce5f2101a8e18,24,31),(0xb9c312a5cc30550f153a8,24,42),(0x59d5f88d5bf8b109f013a64,24,46),(0xa5c984ecb154269d63949400,25,35),(0x675ae8eb613aec0be76ea872,25,46),(0x3f097716541e3e95a7d6de86,25,48),(0x395bde1cac8bdd7d8fb38618,25,52),(0x35e2b4964a2efdb113f060c4,25,54),(0x103ad47bb10f802e922ae49a,25,55),(0x61ac3318ce8c0576f9fb88d8,26,44),(0x661e987d76f788437987bfe2,26,54),(0x64e478a0a6136cc3bbbc69b8,27,36),(0x2b0118f8b74eb39a81af6456,27,50),(0x2135317bfa8fb337710d5fa4,28,36),(0x190238082925a456a00646b4,28,50),(0x5ed1d8de288da6d7d7fd2d9a,29,44),(0x480c0ff4cab4edb4c4c8208c,29,47),(0x68386945279e98e3231c9616,30,50),(0x10f1f7ff06521fc41a36e4904,30,52),(0x36ecfab82acb0dcc05be158,31,31),(0x2e85daf3c823a02473cf674,31,39),(0x8baa6a3da654340543f0aa32,31,56),(0x69ef17261a81defdcfa8582,32,49),(0xd921ea9b3db2480d0d489e4,32,57),(0x78bb665300189d1260c61694,33,44),(0x13ac108e8580b2a5944dd7fc,33,56),(0x7d86498c0173db06c5a182f4,33,58),(0x4ce842b4a37a2cd18c1e236c,36,38),(0xfb76ee19d4b07851848dccc,36,40),(0x1d56b2fcbffd57b84934d9e4,36,41),(0x4922cba14ee1039520623722,36,42),(0xbccc2d091dcb621e508e0bb,38,51),(0x15999a0760a393d1baabbd59,38,52),(0x1a86265011bfcc7a04266307,38,55),(0x15692c820785b2b944f7d4cd,38,58),(0x2f777e96cb14ed9102e40530,39,43),(0x20d18034fd165d1a3da0ff68,39,44),(0x1fcc6d6c3c8a5bbb74c7df4,39,47),(0x110e5a72a908160022abd08a,39,48),(0xb604ab036bd977f40258666,39,51),(0x1fe056aaff4ae61c8960478,39,52),(0x30557729f0c74f7190110a0,40,43),(0x2426fd3612c71ac9725849,40,53),(0x3843b5423ef167c355ecdaf,40,55),(0x7c0a9849b2de5bfe42a4808,40,58),(0x1a70db626505645dbcbe4c93,42,50),(0x64ccfbccec2bfea30fff46,42,54),(0x174e8fc26c4064eab1dd6359,42,56),(0x831491b25f07469263ee11e0,43,43),(0x8613e181d65006ae537b1237,44,44),(0xb6821d0098a4610df3290789,44,46),(0xb08abe8a007bd4c122dea7c,53,53),(0x3deffc24305494ed0c2ce384,58,58)]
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
theorem conclusion : AffineWireTree.Solves t16804 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16804

namespace W113Vega13.C00.N16805
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16805
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16805.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3154b,0x1012011000011,[.raw 2 0x1df5ff5 14 0x12b020239023801360133012c0a]⟩,⟨2,3107,0x1021011000011,[.raw 2 0x1f75ff5 27 0x12b02053805370a360f340a3204210620021a02180210040f2317]⟩,⟨2,0x2e9ce,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013902]⟩,⟨2,0x1d0c9,0x120010001111,[.raw 2 0x37f7f55 31 0x138023c3a55393c365532192f232b0129012618200a150a1401aa0c01aa19]⟩,⟨2,44802,0x210010001111,[.raw 2 0x3df7f55 15 0x1380201390136012c012b020b020b]⟩,⟨2,30195,0x110010001112,[.raw 2 0x35f7f57 12 0x138020139012f012e020c08]⟩,⟨2,3336,0x112010000111,[.raw 2 0x35f7fd5 21 0x3c381e3623330531192e01260a1d0c0e5a11013902]⟩,⟨2,99612,0x120100111100,[.raw 2 0x37df55f 27 0x53805370a360f340a3204210620021a02180210040f2317012b02]⟩,⟨2,8226,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201390138012e020c08]⟩,⟨2,93813,0x1020110101100,[.raw 2 0x1fd775f 14 0x13a01390138020c080132020b04]⟩,⟨2,68642,0x110101201110,[.raw 2 0x35ddf57 12 0x13402060201060137020c04]⟩,⟨2,58484,0x1001011210001,[.raw 2 0x1f75dfd 12 0x137020c0206060134020104]⟩,⟨2,77814,0x1121001010011,[.raw 2 0x177ddf5 14 0x132020c020b06013a0139013806]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16805.length) := [(1969,0,0),(4265,0,1),(4491,0,2),(3850,0,3),(5156,0,4),(3917,0,5),(3217,0,6),(3775,0,7),(3562,0,8),(3486,0,9),(3207,0,10),(3591,0,11),(3794,0,12),(1720,1,1),(3038,1,2),(3797,1,3),(3003,1,4),(3370,1,5),(4042,1,6),(3972,1,7),(4229,1,8),(4269,1,9),(4018,1,10),(4376,1,11),(0x398f71,1,12),(0x52294,1,17),(0x970d8,1,33),(1425,2,2),(3767,2,3),(3054,2,4),(3770,2,5),(3850,2,6),(4040,2,7),(3991,2,8),(3992,2,9),(4096,2,10),(4117,2,11),(3708,2,12),(0x1cd1b,2,39),(1915,3,3),(3867,3,4),(3881,3,5),(3839,3,6),(3835,3,7),(3849,3,8),(3852,3,9),(3833,3,10),(3812,3,11),(3863,3,12),(36638,3,39),(30726,3,40),(2325,4,4),(3894,4,5),(2860,4,6),(4111,4,7),(3696,4,8),(3597,4,9),(3147,4,10),(3905,4,11),(3586,4,12),(2228,5,5),(3697,5,6),(3863,5,7),(3470,5,8),(3441,5,9),(3974,5,10),(3378,5,11),(3542,5,12),(2307,6,6),(3669,6,7),(4095,6,8),(4086,6,9),(4447,6,10),(3969,6,11),(3922,6,12),(1929,7,7),(3747,7,8),(3787,7,9),(3703,7,10),(3763,7,11),(3881,7,12),(2056,8,8),(4145,8,9),(3827,8,10),(4080,8,11),(4084,8,12),(2085,9,9),(3821,9,10),(4095,9,11),(4117,9,12),(2222,10,10),(3733,10,11),(3769,10,12),(2068,11,11),(4075,11,12),(2030,12,12),(73688,12,25),(0x4202ba,12,49),(0x2c50ea,12,54),(0x74445,13,46),(0x1984b,13,50),(96648,13,57),(68779,14,54),(36661,14,56),(0x7b269,15,56),(65769,16,56),(53087,17,25),(75584,17,50),(0x3350b,17,54),(45834,18,54),(0x52bbe,21,56),(0x1e5a7,23,50),(11479,24,26),(47757,24,35),(0x5c34e,24,44),(0x3e50e,24,46),(0x4711d,24,52),(0x664d0,25,46),(0x1e0e8,25,48),(0x23562,25,50),(0xadfc5,25,52),(82759,25,54),(82275,27,36),(0x8d2ef,27,56),(0x98ea0,28,36),(0x34d4c,29,50),(0x1ecba,29,57),(0x18813,30,50),(0xc1a82,31,50),(82338,31,54),(0x1dcef,32,50),(0xa3197,32,56),(3816,33,39),(0x697e5,33,54),(76209,36,38),(39419,36,39),(46333,36,41),(58394,36,42),(0x3cb4d8,36,44),(0x24fefd,36,46),(0x1254c0,36,52),(0x200d26,36,53),(0x14f64b,37,50),(53032,39,44),(38956,39,46),(33969,39,51),(81838,39,52),(6983,40,57),(21933,42,56),(0x186ab8,44,50),(0xe710a,46,49),(0x3b227,46,54),(0x466a0,46,55),(0x1f96c,47,57),(0x6ff21,49,50),(0x5423c,49,52),(0x12a5a3,49,57),(0x884fc,50,50),(0x3a4f4,51,53),(0x99b4e,51,55),(0x592dd,52,55),(0x1175f5,53,57),(45575,56,58),(0x7c39a,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(495,![11,21,-4,0,14,-40,-10,3,25,25,-27,31,21]),(810,![28,-33,-40,0,-26,-3,-2,8,7,7,5,11,-4]),(1667,![27,-14,-4,0,40,11,-33,6,-14,-14,-23,-9,-7]),(0x77e83,![1,2,-1,0,-1,-1,-1,3,0,0,1,-4,4])]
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
theorem conclusion : AffineWireTree.Solves t16805 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16805

namespace W113Vega13.C00.N16808
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16808
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16808.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,90041,0x1102100111100,[.raw 2 0x17df55f 21 0x53a05360534021d021a021804110a030f11013902]⟩,⟨2,24292,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013902]⟩,⟨2,0x2e159,0x12011000011,[.raw 2 0x3df5ff5 21 0x13902053a05360534021d021a021804110a030f11]⟩,⟨2,0x1bc0d,0x21011000011,[.raw 2 0x3f75ff5 21 0x1390205360a34053202210220021a040f1e0c1411]⟩,⟨2,41235,0x1120100111100,[.raw 2 0x17df55f 21 0x5360a34053202210220021a040f1e0c1411013902]⟩,⟨2,3845,0x1110010001211,[.raw 2 0x15f7f75 14 0x13a02030401380133012c020308]⟩,⟨2,11024,0x1101110200,[.raw 2 0x3f5d5ff 14 0x1380133012c020308013a020304]⟩,⟨2,0x326f3,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020138020304]⟩,⟨2,52718,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013802]⟩,⟨2,35734,0x1120100110100,[.raw 2 0x17df5df 25 0x143a143805360f340a32052c0221021a060f19130139020304]⟩,⟨2,52964,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x1bed0,0x1001010210001,[.raw 2 0x1f77dfd 12 0x137020c0401340206020106]⟩,⟨2,42623,0x110101201110,[.raw 2 0x35ddf57 12 0x13402060201060137020c04]⟩,⟨2,22122,0x1001010210011,[.raw 2 0x1f77df5 29 0x53a05370a3605350532052b0a24041a04190218140119170134020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16808.length) := [(2047,0,0),(3742,0,1),(3351,0,2),(3624,0,3),(4126,0,4),(2925,0,5),(3492,0,6),(3323,0,7),(4051,0,8),(4014,0,9),(3045,0,10),(4537,0,11),(3719,0,12),(1656,1,1),(0x5c21b,1,2),(3618,1,3),(3425,1,4),(3317,1,5),(3721,1,6),(3683,1,7),(3631,1,8),(3622,1,9),(3963,1,10),(3520,1,11),(0x62951f,1,12),(0x25585,1,17),(0x6492c,1,22),(0x8b207,1,24),(5510,1,28),(0x189189,1,31),(0xa5f92,1,32),(0x3bbc1,1,33),(0x10d525,1,48),(0x109cc9,1,52),(2664,2,2),(3597,2,3),(3737,2,4),(3624,2,5),(3551,2,6),(3506,2,7),(3424,2,8),(3435,2,9),(3284,2,10),(3714,2,11),(2188,2,12),(1795,3,3),(3663,3,4),(3611,3,5),(3618,3,6),(3577,3,7),(3614,3,8),(3632,3,9),(3577,3,10),(3601,3,11),(3617,3,12),(0xc4301,3,13),(0x92b38,3,15),(0x4b118,3,18),(0x719fc,3,25),(0xbb9eb,3,26),(0x15f001,3,32),(0x42f9c,3,33),(0x25bfe9,3,44),(0x32e643,3,53),(0x610975,3,54),(2310,4,4),(2757,4,5),(3818,4,6),(2711,4,7),(3663,4,8),(3626,4,9),(3439,4,10),(4657,4,11),(3777,4,12),(0x67096,4,58),(2377,5,5),(4379,5,6),(3768,5,7),(2729,5,8),(2730,5,9),(4572,5,10),(2198,5,11),(4076,5,12),(2667,6,6),(2463,6,7),(2574,6,8),(2603,6,9),(3633,6,10),(3773,6,11),(5359,6,12),(2486,7,7),(4183,7,8),(4204,7,9),(3544,7,10),(2884,7,11),(2540,7,12),(6191,7,50),(0x2844be,7,58),(2234,8,8),(4484,8,9),(3197,8,10),(4118,8,11),(2576,8,12),(2230,9,9),(3254,9,10),(4127,9,11),(2611,9,12),(1969,10,10),(2724,10,11),(4696,10,12),(2712,11,11),(3210,11,12),(2984,12,12),(0x4b5ab,12,53),(0x878dd,13,46),(0xb5d05,13,50),(0x944d3,13,52),(50312,13,54),(0x2848a,13,58),(0x4b41d,15,36),(0x3af67,15,58),(0x2cc00,16,46),(74799,20,36),(0x5a301,24,46),(0x1d1e0,24,52),(9344,24,54),(85077,24,57),(0x44439,24,58),(97232,25,46),(0xb80ae,25,50),(0x9b7d8,25,54),(9923,25,56),(96341,26,36),(0x2aeec,28,36),(0x451dd,30,36),(0xcade7,32,36),(0xbc041,35,36),(47861,36,38),(89218,36,41),(0x207c13,36,50),(0x23f1df,36,55),(46073,39,50),(11495,39,52),(0x324ad,44,46),(0x85e6b,44,50),(0x17f962,44,52),(0x1f51ed,44,54),(0x128ad7,44,58),(0x23e41,45,58),(0x58e74,46,55),(0xf2da2,49,50),(0x5c81d,50,57),(0x19111e,51,53),(0x7d7c7,51,57),(0x8bfb4,52,57),(0x92d7c,53,56),(95171,54,54),(0x6ff80,54,56),(0x5becb,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(835,![23,1,-7,0,6,-29,-1,7,20,20,-33,40,-14]),(838,![10,-1,-7,0,9,-3,40,-34,-13,-13,3,21,26]),(0x21e24,![4,-2,-4,0,2,1,-2,1,-1,-1,-1,-2,3]),(837,![15,-32,-23,0,-17,-28,15,5,0,0,40,-6,-28]),(810,![9,0,20,0,12,-26,-24,1,19,19,-12,22,-40]),(246,![1,0,31,0,40,-2,17,-35,-17,-17,-16,22,18]),(1596,![17,0,-40,0,19,-23,-9,-9,12,12,8,12,25])]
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
theorem conclusion : AffineWireTree.Solves t16808 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16808

namespace W113Vega13.C00.N16811
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16811
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16811.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x309312,0x1102100111100,[.raw 2 0x17df55f 21 0xa3605340221021a02180211020e0a030f11013902]⟩,⟨2,0x8b3128,0x1100120111100,[.raw 2 0x17df55f 12 0x13c013b0134022408013902]⟩,⟨2,0x382a2d7,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013902]⟩,⟨2,0x12baa9b,0x21011000011,[.raw 2 0x3f75ff5 21 0x1390205360a34053202210220021a040f1e0c1411]⟩,⟨2,0x9d7b635,0x12011000011,[.raw 2 0x3df5ff5 21 0x139020a3605340221021a02180211020e0a030f11]⟩,⟨2,0x54abcd8,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13802012d020304]⟩,⟨2,0x5722249,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013c020104]⟩,⟨2,0x4654ffb,0x120100111100,[.raw 2 0x37df55f 23 0x53c053705360a340532042102200210020f1413012b02]⟩,⟨2,0x69580a6,0x1001010121100,[.raw 2 0x1f7775f 8 0x13c02012f020104]⟩,⟨2,0x3342f3e,0x2101111000,[.raw 2 0x3fdd57f 10 0x13a02013b0134013006]⟩,⟨2,0x163cf2d,0x1102111000,[.raw 2 0x3f5f57f 8 0x13a02012d020c04]⟩,⟨2,0x463310a,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020138020304]⟩,⟨2,0x6437ff0,0x1001010210001,[.raw 2 0x1f77dfd 12 0x137020c0401340206020106]⟩,⟨2,0x34a61ea,0x20110101100,[.raw 2 0x3fd775f 18 0x13c01390134022408013b01340132020c08]⟩,⟨2,0xf5d41,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013c02]⟩,⟨2,0x408e3ce,0x110101201110,[.raw 2 0x35ddf57 12 0x13402060201060137020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16811.length) := [(0xe7e32,0,0),(0x1cf43f,0,1),(0x1cf23f,0,2),(0x1cf6cc,0,3),(0x1cfd75,0,4),(0x1cf6d6,0,5),(0x1cf72c,0,6),(0x1cf1c6,0,7),(0x1cf5de,0,8),(0x1cf5c5,0,9),(0x1cf5f8,0,10),(0x1cf77d,0,11),(0x1cf520,0,12),(0xe7d07,1,1),(0x39a9200e,1,2),(0x1eb316fb7,1,3),(0x1cf0d6,1,4),(0x1cf409,1,5),(0x2fa987d,1,6),(0x1cfdc3,1,7),(0x1cf7b2,1,8),(0x1cf7bd,1,9),(0x1cf5cd,1,10),(0x1cf72e,1,11),(0x10a4a2fb3,1,12),(0x10512410,1,33),(0x3d5e56b,1,39),(0x868f89a7,1,44),(0x4cae91f7,1,45),(0x31bf807b,1,46),(0xc4b7e07e,1,50),(0xe8046,2,2),(0x1cf91d,2,3),(0x1cf55a,2,4),(0x1cf640,2,5),(0x1cf5ab,2,6),(0x1cf907,2,7),(0x1cf71a,2,8),(0x1cf6ee,2,9),(0x1cf34b,2,10),(0x1cf6ce,2,11),(0x1cf78b,2,12),(0x26d73ebcb,3,3),(0x1cf769,3,4),(0x1cf816,3,5),(0x1cf79c,3,6),(0x1cf5d0,3,7),(0x1cf44d,3,8),(0x1cf438,3,9),(0x1cf81e,3,10),(0x1cf671,3,11),(0x1cf9e4,3,12),(0x16e0fa,3,32),(0x9b3469a5,3,35),(0xdcb8f7a7,3,36),(0xcfa4cffc,3,44),(0x23ad3c70,3,50),(0xb0f6b9a3,3,53),(0x13a6cac7e,3,54),(0xd9643935,3,60),(0xe7df1,4,4),(0x1cf5f4,4,5),(0x1cf877,4,6),(0x1cf415,4,7),(0x1cf2f1,4,8),(0x1cf2c9,4,9),(0x1cf84f,4,10),(0x1cf702,4,11),(0x1cfbdf,4,12),(0xe7bc7,5,5),(0x1cf728,5,6),(0x1cf6fd,5,7),(0x1cf5c8,5,8),(0x1cf5a8,5,9),(0x1cf854,5,10),(0x1cf651,5,11),(0x1cf871,5,12),(0xe7d8f,6,6),(0x1cf2fc,6,7),(0x1cf4ff,6,8),(0x1cf52a,6,9),(0x1cf94e,6,10),(0x1cf3c9,6,11),(0x1cfa72,6,12),(0xe7ca8,7,7),(0x1cfabb,7,8),(0x1cfae1,7,9),(0x1cf298,7,10),(0x1cf843,7,11),(0x1cefc6,7,12),(0xe7bce,8,8),(0x1cf76c,8,9),(0x1cf6d9,8,10),(0x1cf79d,8,11),(0x1cf6c1,8,12),(0xe7bcc,9,9),(0x1cf700,9,10),(0x1cf778,9,11),(0x1cf6d7,9,12),(0xe7c2a,10,10),(0x1cf4ad,10,11),(0x1cf5e2,10,12),(0xe7c6b,11,11),(0x1cf423,11,12),(0xe7ae7,12,12),(0x8303d153,12,60),(0x84e7071,13,52),(0x8d7fead,15,36),(0x3f62160a,16,36),(0x85cd065,18,50),(0x540042f,18,54),(0x34a8e47,20,36),(0x2209aabb,24,35),(0xee04f11,25,54),(0x449921c5,26,36),(0xee9f62e,26,54),(0x11caaf40,28,36),(0xf50750,33,59),(0x7bf62d3,35,46),(0x3d56301b,35,52),(0x655c43b7,35,54),(0x81d35fa3,36,50),(0xcf0e69b9,36,52),(0x807a4aaa,36,53),(0x3ece5b5e,36,54),(0x434ea6e2,36,56),(0x837b3a2c,36,58),(0x2722f614,36,60),(0x1a18d5a,39,50),(0xb1d87c,39,51),(0x2bccca1,39,52),(0x327b4d9,44,46),(0x57054962,44,52),(0x213e4dc5,44,54),(0x202cce0,45,57),(0x641b84e,46,53),(0x4b917f6,46,54),(0x34c4e9d,46,59),(0x760937f8,46,60),(0x1bbec15e,48,53),(0x20767382,50,50),(0x16b0374d,50,52),(0x3948352f,50,53),(0x1088347b,50,54),(0x1544b557,50,57),(0x232c4720,50,58),(0x42769c68,51,53),(0x1c37d2bb,52,57),(0x1851d83a,52,59),(0x218bb4ed,52,60),(0x682b1f9,53,58),(0x1af29215,54,54),(0x5004a26,54,55),(0x1531ca53,54,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x6348e,![39,0,37,7,40,-13,-33,9,-11,-11,-40,30,-5]),(0x83ea32c,![1,-1,0,-1,0,3,-1,1,0,0,-3,-4,0]),(0xb179e1,![3,-3,-3,1,4,1,2,-4,-2,-2,2,-1,2]),(0x9dd8b,![31,-35,-28,14,38,7,23,-40,-18,-18,16,-9,17]),(0x1966e,![17,-28,6,-14,-26,-14,-4,36,-16,-16,18,5,40]),(0x9dbc4,![20,-6,-40,-24,-2,-4,-16,9,9,9,0,13,-22]),(0x114a18,![11,29,4,-40,13,-21,21,-7,3,3,-5,-14,17])]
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
theorem conclusion : AffineWireTree.Solves t16811 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16811

namespace W113Vega13.C00.N16812
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16812
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16812.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x3a8ccf632992ab4e71128,0x21011000011,[.raw 2 0x3f75ff5 21 0x1390205360a34053202210220021a040f1e0c1411]⟩,⟨2,0x264860d899e93754e58c3a,0x12011000011,[.raw 2 0x3df5ff5 21 0x139020a3605340221021a02180211020e0a030f11]⟩,⟨2,0x101b5025aca645dd872e0,0x12011001011,[.raw 2 0x3df5f75 25 0x139020304143605340a300a2c0221021a02180211020e1913]⟩,⟨2,0x90c8cf684136636fefeb6,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0x5fc50113e16bdb2dba3d6,0x11012000011,[.raw 2 0x3d77ff5 10 0x13902012c020c020306]⟩,⟨2,0x1f9855920f3fb1dbed7efa,0x1001010110002,[.raw 2 0x1f775ff 12 0x137020c04013c0203020206]⟩,⟨2,0x3168d1dd49a54229c4d58,0x1001010111002,[.raw 2 0x1f7757f 12 0x137020c020306013c020204]⟩,⟨2,0x24cccdded4eadac6f67dac,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x1bbeb933228bf9c1407c06,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,0x2a6e30e68d6e0e013848,0x1120100111100,[.raw 2 0x17df55f 21 0x5360a34053202210220021a040f1e0c1411013902]⟩,⟨2,0xadbce9758aeec66fa61ba,0x110101001112,[.raw 2 0x35ddf57 12 0x13c02030202060137020c04]⟩,⟨2,0x77d008ee72a4e492907ea,0x2101111000,[.raw 2 0x3fdd57f 10 0x13a02013b0134013006]⟩,⟨2,0x66598db5055169c8c810,0x100101210100,[.raw 2 0x37ddddf 29 0x12c02053c0f360f350a320f2b0a24021a041908160414021032032819]⟩,⟨2,0x65e8f03398479d6fb660a,0x1001201110000,[.raw 2 0x1f7d5ff 14 0x13802013b01340133022402030a]⟩,⟨2,0x924f6b91df22f934d3556,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020138020304]⟩,⟨2,0x3b2f109a0672f54e37594,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013802]⟩,⟨2,0x30cb22ec6760601cbed80,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020304012d02]⟩,⟨2,0x2ed6bc771cab3aa8a3008,0x1102111000,[.raw 2 0x3f5f57f 8 0x13a02012d020c04]⟩,⟨2,0x2bc1844010c7719c0a2d8,0x1001210110100,[.raw 2 0x1f775df 30 0xa380a360a3337300a2d372c02290a2402193218020f018217013c020304]⟩,⟨2,0x9a1445ebb2a2049549550,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x54222746bce6a52d34e88,0x1001011210001,[.raw 2 0x1f75dfd 12 0x137020c0206060134020104]⟩,⟨2,0x51a3174090992d31c9572,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x9e4f49df40597663efac,0x1011010201011,[.raw 2 0x1d77f75 29 0x53c0f360f350a320f2b0a24021a041908160414021032032819012c02]⟩,⟨2,0xaa5f46e9377a4c6b63306,0x110101200100,[.raw 2 0x35ddfdf 16 0x1380134012d060137020c0203020108]⟩,⟨2,0x97286d6df2f7e83d11bfc,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,0x17ddc3aae641845a807e0,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,0x4926176e5b197794603dc,0x21001010011,[.raw 2 0x3f7ddf5 25 0x1320219352d34012732240a1808170810120f120e320c7315]⟩,⟨2,0x8845cab54d896956494ca,0x1021001010011,[.raw 2 0x1f7ddf5 25 0x132020c04053905350a340531052d021f04180210020f1413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16812.length) := [(0x48e2f50c4c3e81b008162,3,40),(0x2bc00884b546772a4df362,13,48),(0x8a2fbd7daf3c226e3c4d1e,13,60),(0xd5a94cda383c37a314f8,14,39),(0x30ad0dec35759e688ce34c,14,59),(0x189679a72438fc2a8af748,15,52),(0x2d33028391bd5a64ebbaf6,15,53),(0xaa627050866e78d19ac0c,16,26),(0x193869c13f785e30145a88,16,35),(0x13076d1e1b2bb7c284f42,16,53),(0x8f671db6b654855189124,17,17),(0xd35f9dbf6e1379f0b0970,17,33),(0xb4012c3fb093570311ee,17,39),(0x45dbed6fbfc623fc6dfc52,17,59),(0x3d558ee3982dbd33b2669e,18,50),(0x2738ec8abcf23d25b7e060,18,59),(0x12a838f1e25a303631bf04,20,45),(0x71ea160d20e3127c9208,22,25),(0x1e6ce85704614676f25ca0,22,36),(0xaf77e410a0855ff21ac48,24,24),(0x269a954cda7e3cb78ddca,24,38),(0x239de76b9fb66647e1e78,24,39),(0x41b0ef2a6fafafbdadb644,24,53),(0x122101af67eb8a187fe944,24,54),(0xcb6f7048be13d03ff1cbc,25,26),(0x5edc3f126ab59a57346b30,25,34),(0x20037e2553b50a75da1980,25,35),(0x6e3d10ad7d80e3171fe2c8,25,50),(0x6128963f457dc088803ea8,25,52),(0xaa4775788d37b6463ca18,25,53),(0x4352eefd0426062a0daaf2,25,54),(0x1e342b4e4651fb19bcd4a,26,53),(0x4a29254a1b7abd3c1e3c6a,26,59),(0x2b04fcd45758788ec245fe,30,52),(0xe517daca365d7df9e1688,31,54),(0x6f838e5ed0d9ffdea9c266,31,60),(0x22d82a45eabf15cabee08,32,32),(0xf8b89e64116baa9fea848,32,33),(0x2b2cb28c3c305a251b9e96,32,50),(0x34b8bae470850c66f419c,32,58),(0xc66d5c18dec54a3e0df70,33,33),(0x15b5e55560ae7942f6060a,33,60),(0x7f7654d822e3661fec85e,36,41),(0x3914039541d763523ab4,36,42),(0x165ba1021165e27fafbc9,38,51),(0x32866f6e79e52539045de,38,52),(0xc80d59659835397daf2d,38,54),(0x5cd7ab0fe06148f248c4c,38,60),(0x9b96fd616cfeb27ea9c8,39,44),(0x2c6cc0c2901279d46e49,39,50),(0x544f85fd7c3e899c0702e,39,51),(0xddbaf883c1326c8f1409,40,50),(0x1722c9c780cfc795ba4bb,40,60),(0x854d3f66dcb61b4fe58d16,43,43),(0xe598ff5de907935d1d6a1,44,52),(0x7c716dd2895cb43fd04785,44,54),(0xee876ea5bfe94f5e4d3627,45,51),(0xc2b745e77d13014572a87,53,53),(0x24025eb427883559b904c5,53,55),(0xc710fc2929dadc7ac2c55,54,59),(0x148604a95879a053a5ec7d,55,55),(0x4be86d571e514930629111,56,56),(0x3a460f671ce7d6ed19ba30,57,57),(0x1a2a11a67c2ce3af831f89,58,58)]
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
theorem conclusion : AffineWireTree.Solves t16812 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16812

namespace W113Vega13.C00.N16813
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16813
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16813.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3a1b159,0x1102100111100,[.raw 2 0x17df55f 21 0xa3605340221021a02180211020e0a030f11013902]⟩,⟨2,0x25d5bfb,0x1120100111100,[.raw 2 0x17df55f 21 0x5360a34053202210220021a040f1e0c1411013902]⟩,⟨2,0x475adf6,0x1001010210001,[.raw 2 0x1f77dfd 25 0x137020c040a3b0535052c01270a230821021902130a011913]⟩,⟨2,0x5c3ece4,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,0xe431b9e,0x12011000011,[.raw 2 0x3df5ff5 21 0x139020a3605340221021a02180211020e0a030f11]⟩,⟨2,0x62ed015,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13802012d020304]⟩,⟨2,0x2e3fa7f,0x20110101100,[.raw 2 0x3fd775f 25 0xf3b0a390535052d0a24021e0618020f19110132020c020b06]⟩,⟨2,0x65c29d,0x1102111000,[.raw 2 0x3f5f57f 8 0x13a02012d020c04]⟩,⟨2,0x6154a7b,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020138020304]⟩,⟨2,0x1cb529e,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x2197b72,0x1001010210011,[.raw 2 0x1f77df5 29 0x137020c020106193b0a2f142d052c01270a2304200612021114032d15]⟩,⟨2,0x147b7b6,0x110101201100,[.raw 2 0x35ddf5f 29 0x193b0a2f142d052c01270a2304200612021114032d150137020c020106]⟩,⟨2,0x44abd0c,0x110101201110,[.raw 2 0x35ddf57 25 0xa3b0535052c01270a230821021902130a0119130137020c04]⟩,⟨2,0x419ebb6,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16813.length) := [(0x54519,0,0),(0xa8ab1,0,1),(0xa8834,0,2),(0xa8acd,0,3),(0xa8c40,0,4),(0xa8a99,0,5),(0xa8c14,0,6),(0xa87f3,0,7),(0xa8b62,0,8),(0xa8b7e,0,9),(0xa8c02,0,10),(0xa86b7,0,11),(0xa900b,0,12),(0x32c20c20,1,1),(0xa8ae1,1,2),(0xa8ad5,1,3),(0xa8abb,1,4),(0xa8ac3,1,5),(0xa8ae3,1,6),(0xa8ab2,1,7),(0xa8ad7,1,8),(0xa8ab5,1,9),(0xa8aee,1,10),(0xa8af3,1,11),(0xa8ab0,1,12),(0x1d3217e5,1,13),(0x40f43bbe,1,24),(0x103ff63b,1,25),(0x1e4e2e2a,1,33),(0x3c6abf6,1,36),(0x64c9cdd,1,39),(0xbeb4e21e,1,44),(0x94b0838a,1,45),(0xa2cfd2dd,1,48),(0x3e053d2a,1,50),(0x546d2,2,2),(0xa8aa1,2,3),(0xa8d60,2,4),(0xa87f7,2,5),(0xa8bc8,2,6),(0xa8975,2,7),(0xa8cb9,2,8),(0xa8cd5,2,9),(0xa887a,2,10),(0xa9121,2,11),(0xa8d3a,2,12),(0x10f67839c,3,3),(0xa8aa8,3,4),(0xa8a8c,3,5),(0xa8ad9,3,6),(0xa8ac1,3,7),(0xa8ac7,3,8),(0xa8ad7,3,9),(0xa8af7,3,10),(0xa8ade,3,11),(0x3d9944f0,3,12),(0x6f853,3,15),(0x38b488b7,3,16),(0x264b40aa,3,26),(0x3e01b11d,3,33),(0xfad31989,3,35),(0x9b7b74ec,3,44),(0x32925929,3,53),(0x133a31640,3,54),(0x54366,4,4),(0xa93bb,4,5),(0xa8a4a,4,6),(0xa8de1,4,7),(0xa8607,4,8),(0xa865d,4,9),(0xa8866,4,10),(0xa8319,4,11),(0xa8914,4,12),(0x5464b,5,5),(0xa8cb9,5,6),(0xa855d,5,7),(0xa8cbd,5,8),(0xa8cc3,5,9),(0xa839d,5,10),(0xa8dc8,5,11),(0xa9027,5,12),(0x5448e,6,6),(0xa8d87,6,7),(0xa8a58,6,8),(0xa8a14,6,9),(0xa880a,6,10),(0xa8fa3,6,11),(0xa8372,6,12),(0x542f6,7,7),(0xa8ddb,7,8),(0xa8da8,7,9),(0xa8d09,7,10),(0xa8b1e,7,11),(0xa9256,7,12),(0x4ae12e9,7,33),(0x5444f,8,8),(0xa8898,8,9),(0xa8ca1,8,10),(0xa87f9,8,11),(0xa873d,8,12),(0x5443e,9,9),(0xa8c5f,9,10),(0xa87e9,9,11),(0xa872a,9,12),(0x5488a,10,10),(0xa8dc7,10,11),(0xa870c,10,12),(0x54548,11,11),(0xa861d,11,12),(0x8e5410ff,11,36),(0x5444a,12,12),(0x2d671033,12,24),(0x44319,12,26),(0x524b41f,13,46),(0x2cac345f,15,36),(0xfbae2bf,16,59),(0x105ab4a,17,54),(0x1bb0774,24,33),(0x1ecae84b,24,46),(0x1cc3ddfb,24,53),(0x7028ed,24,54),(0x192aa9e6,24,59),(0x20c1f4f8,25,54),(0x25f652a3,25,59),(0x71fc85,26,26),(0x25269c4,26,54),(0x1498413e,29,36),(0x13e31c6,31,45),(0xb11eb4c,32,36),(0x23d038ed,33,36),(0x10f1bc,33,39),(0x2ab4fd9,33,54),(0x3b49957,33,57),(0x13538734,33,58),(0x3eda2302,36,50),(0x321ece0a,36,51),(0x5b492646,36,53),(0x1d933aa4,36,54),(0x12497a76,36,55),(0x8a56834,36,58),(0x2635ced,39,59),(0x4c1dffb,44,46),(0x66fba100,44,54),(0x501f51e9,44,59),(0x27cfdbe5,45,45),(0x78fa89,45,57),(0x2a98f885,45,59),(0x1eec3dcf,50,53),(0x1704e3cf,50,57),(0x3dfef608,51,53),(0x355b5dd,53,57),(0x9c76050,53,58),(0x502b3af,54,58),(0x343fe13,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x8b37b,![18,0,7,0,14,-9,-38,30,5,5,-24,40,-22]),(0x1f0550,![1,0,6,0,16,18,1,5,6,6,-40,-18,24]),(0xe39bd5,![1,0,-1,0,0,-2,-1,1,0,0,1,1,4]),(0xf512e,![15,0,-27,0,18,26,1,-13,-7,-7,-10,-40,21]),(50426,![15,0,9,0,1,-23,-40,25,2,2,9,-12,29]),(0x13a56d,![1,0,-29,0,-19,-23,11,-5,6,6,40,-20,-12]),(47667,![12,0,20,0,-40,33,-12,33,-26,-26,5,-28,-38]),(0x373fc5a,![1,0,4,0,1,0,-4,2,0,0,-2,1,2]),(0x35090,![6,0,39,0,11,-2,-40,20,-4,-4,-19,11,22]),(0x160013,![21,0,-32,0,4,22,-21,13,1,1,-14,-40,10]),(0x36a6747,![1,0,2,0,-4,0,1,3,-2,-2,2,-2,-1])]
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
theorem conclusion : AffineWireTree.Solves t16813 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16813

namespace W113Vega13.C00.N16816
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16816
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16816.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x151ff7dc,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x1aa0b6,0x120100111100,[.raw 2 0x37df55f 23 0x539053605350533053202210420021802100f13012b02]⟩,⟨2,0x27d555a,0x120100110100,[.raw 2 0x37df5df 23 0xa3b0f3605350f33052f052d0820020f1911012b020304]⟩,⟨2,0x66c1ac5,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x1390138013306012d020304]⟩,⟨2,0x2cf930a,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13802012d020304]⟩,⟨2,0x7f4c605,0x1001010210001,[.raw 2 0x1f77dfd 31 0x137020c040a3b05350a340a32052c01270a230421041f021902120a031919]⟩,⟨2,0x64d41be,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020138020304]⟩,⟨2,0x672bec7,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013802]⟩,⟨2,0xe2ccad,0x120101010001,[.raw 2 0x37dddfd 23 0x12f020a3b193a0a35283202271e231018061602103713]⟩,⟨2,0x50f9b0c,0x1021011010011,[.raw 2 0x1f75df5 19 0x5320a2b022102190218020f020d0f0f013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16816.length) := [(0x3d889,0,0),(0x7b174,0,1),(0x7b2ae,0,2),(0x7b238,0,3),(0x7b13e,0,4),(0x7b400,0,5),(0x7b396,0,6),(0x7b207,0,7),(0x7b14c,0,8),(0x7b18e,0,9),(0x7b335,0,10),(0x7b099,0,11),(0x7b1fe,0,12),(0x3d7d6,1,1),(0x7b10a,1,2),(0x7b25e,1,3),(0x7b10c,1,4),(0x7b528,1,5),(0x7b47a,1,6),(0x7b1dd,1,7),(0x7af22,1,8),(0x7afce,1,9),(0x7b4cd,1,10),(0x7aec1,1,11),(0x7b5a4,1,12),(0x6893af4f,1,52),(0x3d862,2,2),(0x7b23c,2,3),(0x7b248,2,4),(0x7b2d8,2,5),(0x7b2cc,2,6),(0x7b21f,2,7),(0x7b0ba,2,8),(0x7b114,2,9),(0x7b36d,2,10),(0x7b0e7,2,11),(0x7b5a6,2,12),(0x3d91c,3,3),(0x12e60d0de,3,4),(0x7b24a,3,5),(0x7b260,3,6),(0x7b241,3,7),(0x7b24c,3,8),(0x7b265,3,9),(0x7b248,3,10),(0x7b246,3,11),(0x7b24e,3,12),(0x3a395db7,3,15),(0xf1a7d6d,3,24),(0x152b57c6,3,30),(0x388d3aec,3,33),(0xbe59fd7,3,40),(0xaffccb6f,3,49),(0xbcd75a8,3,53),(0x825f8c52,3,54),(0x9008d778,3,55),(0xa0ec3d8,3,57),(0x3d877,4,4),(0x7b406,4,5),(0x7b3fa,4,6),(0x7b24b,4,7),(0x7b07a,4,8),(0x7b100,4,9),(0x7b3d9,4,10),(0x7afeb,4,11),(0x7b2fc,4,12),(0xab04a726,4,36),(0x3d721,5,5),(0x7af46,5,6),(0x7b2db,5,7),(0x7b595,5,8),(0x7b4df,5,9),(0x7af6d,5,10),(0x7b6b1,5,11),(0x7afe6,5,12),(0x3d7c8,6,6),(0x7b2b1,6,7),(0x7b52a,6,8),(0x7b464,6,9),(0x7afc1,6,10),(0x7b5e3,6,11),(0x7b066,6,12),(0x3d8fe,7,7),(0x7b1f6,7,8),(0x7b20c,7,9),(0x7b26a,7,10),(0x7b1d8,7,11),(0x7b25b,7,12),(0x46682bc3,7,51),(0x8f463f4b,7,52),(0x3d71a,8,8),(0x7af49,8,9),(0x7b5a7,8,10),(0x7addb,8,11),(0x7b6c1,8,12),(0x3d7f4,9,9),(0x7b4cd,9,10),(0x7aeef,9,11),(0x7b589,9,12),(0x3d7b1,10,10),(0x7b604,10,11),(0x7aeb9,10,12),(0x3d68d,11,11),(0x7b65d,11,12),(0x3d50b,12,12),(0x1250922,12,39),(0x2a1731ab,12,50),(0xf21fb1c,13,46),(0x1315c13c,13,50),(0x85460e,13,51),(0xed90c4d,13,54),(0x430a94,18,39),(0xb2cb600,18,53),(0xf7c0b92,18,55),(0xa15013e,19,59),(0x1e72f355,20,59),(0x10642131,22,50),(0x2b6eb3f,23,53),(0x194d2853,23,59),(0x4b6042c2,24,43),(0x27ab3fd8,24,46),(0x132316aa,24,53),(0x322527d3,24,54),(0x2981e445,25,43),(0x1ddf2ba,25,50),(0x3dc82f6,25,59),(0x72dfce8,29,59),(0x2b90dd14,30,36),(0x726ea4f,30,51),(0x2163c4ea,32,36),(0xcdd5f49,32,51),(0xfd268d3,33,36),(0x16866eea,35,50),(0x67a6982a,36,44),(0x398d1d8c,36,47),(0x17f8d0ef,36,49),(0x2099a285,36,53),(0xa30ca2c1,36,55),(0x7b1d5663,36,57),(0x27473fb,39,52),(0x2191ea8,39,56),(0x2ec27b9,39,57),(0x342730,39,59),(0x77c554,40,50),(0x18cb7be,41,50),(0x8f39138,43,43),(0x8cf3fad,43,50),(0x4ba47c6c,43,53),(0x19e78a2c,43,59),(0xa448a9d,44,51),(0x846d2ac6,44,54),(0x2af6c845,45,51),(0x11517c4e,47,53),(0x4685707e,47,54),(0x1c72fb93,47,55),(0x7d5d929,50,50),(0x69e2c86d,50,54),(0x9c3be48d,50,56),(0x5875cefc,51,53),(0xd30d1d9,52,55),(0x28b4e6d3,53,55),(0x3508b88a,53,56),(0x1e9b85d0,53,59),(0x286f6630,54,55),(0x82af2304,54,57),(0xe614b34,54,58),(0x1c58058e,55,56),(0x2ed22084,55,59),(0x9055c08,56,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x94cc7,![9,28,14,0,15,-31,-26,3,36,27,-30,40,-39]),(0x2ade3a,![18,1,-20,0,14,-19,-16,4,-1,-1,-1,11,40])]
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
theorem conclusion : AffineWireTree.Solves t16816 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16816

namespace W113Vega13.C00.N16818
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16818
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16818.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 33 → CachedRows.Data := ![⟨2,0x53d130d420f16277e23748,0x211011000011,[.raw 2 0x3d75ff5 33 0x1963c193b4b374b354b33322f192d4b2b012909271e1f0a1d1e0d02de1b013902]⟩,⟨2,0x135217258545f603231069b6,0x1021011000011,[.raw 2 0x1f75ff5 29 0x12b02053c0539053714340a3202210420021d021a02180210060f2319]⟩,⟨2,0x19948f8204bf8923c8a16b68,0x1011021000011,[.raw 2 0x1d7dff5 19 0x12b020a3c0535052d0a240220061802100a0f]⟩,⟨2,0x108add6e0648910b70c44ba8,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2269861e7cb1e3d530ba3a0e,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x534b631da621448d9ddb154,0x120100111100,[.raw 2 0x37df55f 29 0x53c0539053714340a3202210420021d021a02180210060f2319012b02]⟩,⟨2,0x2adf3a4a4da6fb5f808edc40,0x1001011210001,[.raw 2 0x1f75dfd 12 0x137020c0206060134020104]⟩,⟨2,0xdfab5b1116b77172b2bb498,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x162ea63d2e5c899b30362150,0x1100100121100,[.raw 2 0x17df75f 8 0x139020132020704]⟩,⟨2,0x29e5d712cdaca891ab8abd18,0x110201000011,[.raw 2 0x35fdff5 28 0x13c0134012b022408012a01290128012701261421141a461801af11]⟩,⟨2,0x1f73ec612c68ee9532018b2e,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x1a39df71c1f7c654c22dfe4c,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020138020304]⟩,⟨2,0xa76343c4f67fae0c988548,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x1094c247cedae065d30a090c,0x110101001112,[.raw 2 0x35ddf57 18 0x13c0134012b0224020302020c0137020c04]⟩,⟨2,0x30eeb6d3a5f597158de47922,0x110201001011,[.raw 2 0x35fdf75 36 0x13c0134012b022402030a0a380a360a3337300a2d372c02290a2402193218020f018217]⟩,⟨2,0x2708dd764e4a7a53651da48,0x110101000112,[.raw 2 0x35ddfd7 18 0x13c0134012b022402020a0137020c020306]⟩,⟨2,0x37779e8b3f661e878245528,0x1001010111002,[.raw 2 0x1f7757f 18 0x137020c020306013c0134012b022402020a]⟩,⟨2,0x1754cc3ecfad18d74a50bf08,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013802]⟩,⟨2,0x9daea37504188cf165e2d28,0x110101001012,[.raw 2 0x35ddf77 18 0x13c0134012b022402030a0137020c020206]⟩,⟨2,0x17405aec1f978fa3205ed2f8,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x3178ad49d66d5e7a141fb996,0x1002100111100,[.raw 2 0x1fdf55f 39 0x1390138013302030801963c193b4b374b354b33322f192d4b2b012909271e1f0a1d1e0d02de1b]⟩,⟨2,0x100a2edc06ec1522e7173b26,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x120552395acb6e39355ba91e,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x1390138013306012d020304]⟩,⟨2,0x2329e16e906df502851a1220,0x201001010011,[.raw 2 0x3f7ddf5 36 0x13c0201af3a19397d35019634062a02280727052602ac243c180a15460f01c80c04f11b]⟩,⟨2,0x1008b8ab0361fc94cbef7282,0x101001010012,[.raw 2 0x377ddf7 16 0x13c020138013501300224020302020c]⟩,⟨2,0x148496b42de782473b3fa9c8,0x101001011012,[.raw 2 0x377dd77 16 0x13c020304013801350130022402020a]⟩,⟨2,0x22cfcf2159c6d8f7505776e,0x1101001020011,[.raw 2 0x177dff5 21 0x13c020c0405350a32052d0a240220061802100a0f]⟩,⟨2,0x1f52efdd66c2560506c1e390,0x1101001010012,[.raw 2 0x177ddf7 18 0x13c020c040138013501330224020302020c]⟩,⟨2,0x5fb0785ee599d4cf66fa106,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x2f4a7afbb70d777b1d324276,0x210101000011,[.raw 2 0x3dddff5 29 0x13c0134012b022408283c283a19391937012702261e23041a0c184113]⟩,⟨2,0x142020ab093a13420d1dbf6e,0x11010000211,[.raw 2 0x3d77ff5 8 0x133020139020604]⟩,⟨2,0x82a7e066dd82695f536ad04,0x11010001211,[.raw 2 0x3d77f75 10 0x133020304012c020c04]⟩,⟨2,0x3f488fde60b48a180776a124,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16818.length) := [(0x672f49977a458ad85fcf9dc,3,38),(0xda74177c816c94e280bdf6aa,13,59),(0x612d93801d3ada5bda23095a,14,58),(0x9b08658483dd6afa50df5878,15,52),(0x3ecf3ce0917ad36761ec20ba,15,53),(0x10c4536cc306e2eb8316674,15,58),(0x1317278db38fb4ba9cd910c72,16,58),(0x6fcd914898087f46046b39c,17,17),(0x6deffc98de52a43486320e28,17,57),(0x289a17c8cc80457b03b679d0,17,60),(0x289a17c8cc80457b03b679d0,20,53),(0x4f5800a8480bfbf3a359d440,21,25),(0x7420ccb94312806cc715854,22,22),(0x701fe1e50e1a7fa06330658,22,26),(0x3c6a18924cc6140d6b6962ac,23,53),(0xd847c32f0d0c7077a4252c0,24,24),(0x11c60f59c5b5ee9f70d31c78,24,38),(0x4aae6bbb38352bb89cc8d48,24,39),(0x7364f2b80105ca8b520f8e,24,40),(0x288005b69ef2519cc57125a,24,42),(0xd782731f442163eaf996cd6,24,53),(0x158cdde60651246f391c5838,25,25),(0x2572bcf09e45f00d4f88980e,26,53),(0x26a024ab1d204da02705b5c,29,31),(0x41ed9a85c7d24c3d5c13a2c,29,32),(0x10f1478c3e3c8389106259a72,30,52),(0x1a5e64b1ab6899370811a03c,31,31),(0x2a10fc9699c6d07f8909a170,31,51),(0x1df2b5ac37855f39281e26ee,31,52),(0xe075cc8007ccb2801cc45d8,31,53),(0x4dbad39d5971787ca2b9b898,32,33),(0x9a6185e14588b78e313a48c,33,33),(0x3a849d779caeec7f93e6e532,33,53),(0x558c3c083570951e101a60b4,36,38),(0x2e3853e55a74af4c922fc86,36,40),(0x40e7b64e6da0e6f73bdb4a16,36,41),(0x6339c8b1c0fdab563f54f62,36,42),(0x409c35424d148c9031a8a71,38,46),(0xcb27188ff6f84e407f2d65c,38,52),(0x45b6bf57613dae28d93ef5a,38,53),(0x2352b682eca48b44705412a,38,57),(0x3b6a22da3061f4e12c8c1f4,38,60),(0x7dd741e57b462c1cb14d34,39,39),(0xee9e2ea45c69788b8c43614,39,44),(0x4314ef5131236bd876123e3,39,46),(0x11179720ed6ba27e0ff10d01,39,50),(0x7115b0a58e1a1e47619af78,39,51),(0xff1bd3aa7a84170c602da43,39,56),(0x7f691878f2070b297c3c635,39,60),(0x1479fa31f38d2d134ac2a9eb,40,50),(0x72a646e64290eb8b564fff6,40,55),(0x19ea9bd55b77adc89074500,41,43),(0xd9ef566fd9837e20cc30315,41,50),(0x830bcc090a5ee65091ad9e,41,53),(0x8b3a671b93f26cc5798ee39,41,60),(0x1423d007d67c7f09d560eb2f,42,45),(0x11faaff8c1482aa32972015e,42,50),(0x565f99a1735ac483a81cfed,42,51),(0x1f0b1d45ac70c25d290ac1e6,58,58)]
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
theorem conclusion : AffineWireTree.Solves t16818 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16818

namespace W113Vega13.C00.N16821
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16821
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16821.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,76846,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,59239,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,23206,0x11011020011,[.raw 2 0x3d75ff5 8 0x132020704013902]⟩,⟨2,0x26471,0x1001010110002,[.raw 2 0x1f775ff 12 0x137020c04013e0203020106]⟩,⟨2,82254,0x1002100110100,[.raw 2 0x1fdf5df 12 0x1390138013306013b020104]⟩,⟨2,66473,0x1021011000011,[.raw 2 0x1f75ff5 23 0x12b02053905370a3405320221022002180210020d0f13]⟩,⟨2,8339,0x1001010111002,[.raw 2 0x1f7757f 12 0x137020c020306013e020104]⟩,⟨2,7308,0x120100111100,[.raw 2 0x37df55f 23 0x53905370a3405320221022002180210020d0f13012b02]⟩,⟨2,26976,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020304012d02]⟩,⟨2,0x18eab,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020138020304]⟩,⟨2,0x315f4,0x110101001112,[.raw 2 0x35ddf57 12 0x13e02030201060137020c04]⟩,⟨2,0x2351d,0x1020110101100,[.raw 2 0x1fd775f 10 0x13c02013a0132013106]⟩,⟨2,43618,0x1201011010011,[.raw 2 0x1f75df5 6 0x13d02013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16821.length) := [(3743,0,0),(7080,0,1),(6620,0,2),(7645,0,3),(7425,0,4),(7269,0,5),(7144,0,6),(7249,0,7),(6928,0,8),(6961,0,9),(7288,0,10),(7207,0,11),(7300,0,12),(3612,1,1),(7338,1,2),(6985,1,3),(7091,1,4),(7208,1,5),(7161,1,6),(7186,1,7),(7183,1,8),(7214,1,9),(7159,1,10),(7102,1,11),(7181,1,12),(0x1a0103,1,24),(65656,1,25),(0x6ef81,1,32),(85217,1,35),(49690,1,38),(36368,1,39),(0x2c1eec,1,45),(0x2475dc,1,50),(0xa2eb6,1,57),(0x7fb92,1,58),(3977,2,2),(6299,2,3),(6869,2,4),(7389,2,5),(7112,2,6),(7077,2,7),(7204,2,8),(7141,2,9),(7332,2,10),(6625,2,11),(7258,2,12),(0x2cf73a,3,3),(7540,3,4),(7154,3,5),(7123,3,6),(7218,3,7),(7037,3,8),(6994,3,9),(7163,3,10),(7536,3,11),(7243,3,12),(35000,3,24),(0x5effac,3,36),(0x2a42c,3,39),(0xd55e3,3,47),(0x357c51,3,50),(0x5050e1,3,52),(0x15a727,3,54),(0xafdeb,3,56),(0x5f2f8c,3,57),(3611,4,4),(6984,4,5),(7255,4,6),(7234,4,7),(7143,4,8),(7198,4,9),(7167,4,10),(7436,4,11),(7103,4,12),(3311,5,5),(7333,5,6),(7148,5,7),(7557,5,8),(7562,5,9),(6855,5,10),(7764,5,11),(6725,5,12),(3550,6,6),(7151,6,7),(7094,6,8),(7087,6,9),(7212,6,10),(7017,6,11),(7294,6,12),(3610,7,7),(7129,7,8),(7168,7,9),(7149,7,10),(7190,7,11),(7183,7,12),(3494,8,8),(6929,8,9),(7422,8,10),(6725,8,11),(7478,8,12),(3481,9,9),(7405,9,10),(6718,9,11),(7515,9,12),(3454,10,10),(7521,10,11),(6864,10,12),(3352,11,11),(7693,11,12),(3406,12,12),(0x7458b,16,43),(0x5ffdf,16,46),(0x9d51b,24,43),(0x3f443,24,46),(0x1057a5,24,52),(0x34269,24,53),(0x1d4ea,24,62),(0x26b06,25,25),(0x28dbd,25,43),(441,25,55),(0x88c82,29,50),(48831,31,50),(0x265bc,31,52),(0x5e24b,31,58),(67515,32,54),(66072,35,51),(0x220f75,35,54),(0x1a0d47,36,36),(5999,36,39),(0xad7e0,36,44),(0x3fe1a,36,46),(0x268216,36,49),(0x2c5d4d,36,50),(0xb7fdc,36,51),(0x37d68b,36,52),(21629,36,56),(0x2b57cb,36,57),(0x17e3dd,36,62),(16832,39,43),(22410,39,46),(26650,39,50),(17632,39,52),(17905,39,53),(19787,39,54),(47325,39,62),(0x85e3a,43,53),(0x4b2be,43,55),(0x85905,44,51),(0x11e6a2,44,52),(0x771f7,44,54),(0x4c5a7,45,51),(0x1a3316,45,52),(0x34ea7,45,58),(0xc7462,46,50),(0x66c63,50,51),(0xc0736,50,52),(0x1b9e0,50,54),(0x15d56d,50,59),(0xa4de3,50,62),(0x18cdae,51,57),(0x5d8bf,52,61),(0x444c4,53,53),(0xb892c,53,55),(0x1b6d58,54,57),(0x6f72a,58,58),(29967,58,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1494,![10,0,14,2,-8,-37,9,0,26,26,-24,40,-32]),(565,![20,-7,-36,40,15,-1,-1,4,-6,-6,-1,16,3])]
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
theorem conclusion : AffineWireTree.Solves t16821 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16821

namespace W113Vega13.C00.N16822
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16822
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16822.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x40cfca28fa918aa4ac6dc4b4,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0xe58f731e185f3c0b0f10b820,0x1100100111200,[.raw 2 0x17df57f 8 0x139020133020604]⟩,⟨2,0x2ff023253dc46ba47d73306c,0x1100200111100,[.raw 2 0x17ff55f 33 0x13902283e503b643855331432282e282b012701fa24161f181d06140a0301a01b]⟩,⟨2,0x3185ddab07126ecc5d8b17790,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020138020304]⟩,⟨2,0x718e7d4480e73adc33f8b6b0,0x110011000211,[.raw 2 0x35f5ff5 12 0x12d02013901380133020308]⟩,⟨2,0x675800511202ace2235837ec,0x110021000111,[.raw 2 0x35fdfd5 23 0x12d020f3e0a3b0a3605340532052b1e24081802171e13]⟩,⟨2,0x281ba415049c24aa1c2f7f8a,0x1110010001112,[.raw 2 0x15f7f57 12 0x13a020138012f012e020308]⟩,⟨2,0x10e395c8c9a176052e07d0286,0x1110010001211,[.raw 2 0x15f7f75 12 0x13a0201380133012c020308]⟩,⟨2,0x3ccde0aba885c6d1ecbf5342,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13802012d020304]⟩,⟨2,0x97011d782fbeee8fe38e96e4,0x1101110200,[.raw 2 0x3f5d5ff 12 0x1380133012c020308013a02]⟩,⟨2,0x2a834e6cdeb57e0850367cee,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0x39b2fe6b13fe2703213ad3c6,0x1002100110100,[.raw 2 0x1fdf5df 12 0x1390138013306013b020104]⟩,⟨2,0x132947277b993507a9df969d0,0x1012011000011,[.raw 2 0x1df5ff5 12 0x12b02013901330131020308]⟩,⟨2,0x191d0733d9041acc42849cb6,0x11011000211,[.raw 2 0x3d75ff5 8 0x133020604013902]⟩,⟨2,0x12e396fc41bc7d5997f762afc,0x1002101111000,[.raw 2 0x1fdd57f 12 0x138020304013a0133013106]⟩,⟨2,0x41a5853e62616bc617df9d32,0x201101110000,[.raw 2 0x3f5d5ff 6 0x13102013a02]⟩,⟨2,0xdbe9b2cf0d9ac6365e77cc2,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x182f77c2d63d1a13c79cb06a4,0x120101010001,[.raw 2 0x37dddfd 29 0x12f020f3e053c053a053905330a320a3001270a230420021806162819]⟩,⟨2,0x94c49a09070174b7c49b626e,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x77d14f98c67398b45237c438,0x11011200011,[.raw 2 0x3d75ff5 33 0x323819377d3501c8324b2e322b032a0227321e141914170a150a1402ac1b013902]⟩,⟨2,0x1544b0e6cb63015b1dc0a2f06,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xf061343927a777346627be2,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013002]⟩,⟨2,0x1a6fc11cce9fb9465a1108fb8,0x1001010121010,[.raw 2 0x1f77777 8 0x13e02012f020204]⟩,⟨2,0x60bf74dd8b67899225a6eede,0x1020110101100,[.raw 2 0x1fd775f 10 0x13c02013a0132013106]⟩,⟨2,0x16befd4018e0ef1b1517e1930,0x1001010210001,[.raw 2 0x1f77dfd 12 0x137020c0401340206020106]⟩,⟨2,0x64b699a109f53437aedf3818,0x1001010210011,[.raw 2 0x1f77df5 29 0x53e053a0a370536053205300a24021a04190213021019170134020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16822.length) := [(0x74acf401d57e688c9778a094,3,38),(0x72a249508960376975271b70,14,14),(0x136f9571856bac16f67f0e84,14,54),(0xf2b25191e306b4a05b165f8,14,58),(0x1a0c4bfc3574b894a8ed903c,14,59),(0x2fa23d04b565c538392dcb498,15,36),(0x18089fbfb54233699e08ca98,15,46),(0xc13ea5b99b1af59533b95e0a,15,58),(0x4c8856278c85ff72b41a12f8e,16,46),(0x2903c36d6c79bb62bec5786a0,16,51),(0x2ab9db9d0611eb4afa77b8c0,17,39),(0x2710d00cc7839424e6101a32e,17,54),(0x2212c34df19c35966c38e38ac,18,47),(0x130f481988f5af0669ce6271a,18,53),(0x2d20378be544db6a269ef92f0,18,54),(0x47b06f6ca18c7e5786b5bed2,18,59),(0xe6fc07b9508007a9fb665c480,20,36),(0x5cf8e684450aee938c7f95544,20,62),(0xf75abdcba4d7a939107e4910,22,53),(0x15e68f917edbb81c5e89efde2,22,55),(0x38b63340904d582a3704db26,23,43),(0x18c33c2e8102c3548a3fb2af6,23,50),(0x41bf2807c59ed53222d2441b0,23,53),(0x480e08024509385148985da66,23,62),(0x13739b37c91459f6ca6386cc4,24,25),(0x7b9c593f12a70b283f3e87c6,24,53),(0xe20240afd990d56fa6aca4e2,25,51),(0x1199146b323239473490daa92,26,53),(0x52fc8cb4a659fbe32591cbc24,26,54),(0xd010fb7a0dbd9ca6f83442bc,26,62),(0x49e11f632673a572b54e753c,29,29),(0x3ab30bde1d9d9440f3a7dd95c,29,44),(0x4c64a32dc36992b76df4f32fe,29,50),(0x24f37e1e88418a67e64eb041e,29,61),(0x4729856e6403c50eb8f94890c,30,36),(0x264ec7bb090d870bdd0823844,30,51),(0x3676db55ecab9cd36479e364,31,31),(0xc957a62d99603594a9358e,31,39),(0xdcc429d9963082940c299e36,32,52),(0x3cc4a9e166ea80f02e8a79af6,33,44),(0x3f91ff959b65d3360a36cfa4c,33,62),(0x1d76f54a73521546fbf7808aa,36,40),(0x49e171184518eada48af8cf0,36,41),(0x6a94ae538dac9dac860eb09e,38,46),(0x12bf3bc5ba3fa28ed1df5f299,38,52),(0x4422b64f141e86e6f83bf04,39,39),(0x56ca4f346cc9e326ecdbb506,39,44),(0x893a9144e1ed0b04ee3390b4,39,50),(0x6a68347dc5243c8b80bd8d59,39,51),(0x1f448e9661bfc67c73255fd4,39,56),(0x112c9f702c13a42209808fc9b,40,50),(0x38278e3202839d1e40564a59,40,53),(0x3c0af872bcdf328ef0114001,41,50),(0x223795efdc7872b1cae0b8b0,41,51),(0x67582e5e5d4a95b231932db8,42,51),(0x62957063f1318203f128643f,42,62),(0xaccad95fdb5f8795e55105d7b,43,43),(0x9e96e5c3bfadcd1b423c533,45,46),(0x14fb2ddadcccc80d66e5b8c557,45,51),(0x18aa46cfc0c06f8da2905c50a,46,51),(0x371c4a7227f54eef57f149395,46,55),(0xbeb7032f5ce0eda41d87798b1,48,55),(0xbdfeb08218d2df0e9a524eec,51,55),(0x21b2fe746a7046784c0008f07,54,61),(0x759a6a16a1b7cdd80843f01a,56,56),(0xc64f09c1a2e50974b24652a6e,58,58)]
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
theorem conclusion : AffineWireTree.Solves t16822 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16822

namespace W113Vega13.C00.N16823
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16823
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16823.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0xb50bce189a77c755bf1c4,0x11011020011,[.raw 2 0x3d75ff5 8 0x132020704013902]⟩,⟨2,0xef9c0f39e7c75c03c8cd6,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0x1b7495b3db75ac58625e60,0x1002100110100,[.raw 2 0x1fdf5df 12 0x1390138013306013b020104]⟩,⟨2,0xf76adc410d1ac642e56c,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x1183b27730f4d72891732,0x1100100121100,[.raw 2 0x17df75f 8 0x139020132020704]⟩,⟨2,0x771f3e1714ebd046762aa,0x1100200111100,[.raw 2 0x17ff55f 14 0x13902013b01380133022402010a]⟩,⟨2,0x57e70ddcb3607bc934612,0x1001010210001,[.raw 2 0x1f77dfd 27 0x13a01380137060a3d0535052c01270a230821021902130a011913]⟩,⟨2,0x29e42491a3a0b466b06ec,0x1021011000011,[.raw 2 0x1f75ff5 23 0x12b02053a05390537053405320420021d021802100f13]⟩,⟨2,0x15716a34484dbf04bb0fea,0x120100111100,[.raw 2 0x37df55f 23 0x53a05390537053405320420021d021802100f13012b02]⟩,⟨2,0x4fc8db65a2aa04712bd12,0x110211001011,[.raw 2 0x35f5f75 14 0x13b022402010601390138013306]⟩,⟨2,0xc4208d8b446863e485f84,0x110211001001,[.raw 2 0x35f5f7d 14 0x13b022404013901380133020108]⟩,⟨2,0x2bee41c3f740fefa2f106e,0x20110101100,[.raw 2 0x3fd775f 14 0x13d020704023a01380132013108]⟩,⟨2,0x97db6ba53013e8b017ade,0x1020110101100,[.raw 2 0x1fd775f 10 0x13c02013a0132013106]⟩,⟨2,0x18e780b2e05d6f0fe8ce36,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x1390138013306012d020304]⟩,⟨2,0x1ed2c1f0356bfaa8f05b6c,0x1001010210011,[.raw 2 0x1f77df5 46 0xa3a0a370a3605320a24021a061902140a011913193d053b053a052f0a2d0a2c01270a230221042006120a062d19]⟩,⟨2,0x23e1f9d2c0a99f24cd7dfe,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020138020304]⟩,⟨2,0xf13e1dcedfaed278bf5f4,0x110011001211,[.raw 2 0x35f5f75 12 0x12d02030401390138013306]⟩,⟨2,0x32d66f8ae54e56ddcd5e6,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013a0138012e020308]⟩,⟨2,0x4a37650782a8a4015d9f2,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13802012d020304]⟩,⟨2,0x131757a9b381b5e37728e,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020304012d02]⟩,⟨2,0x5cd71ee9f2edd67ddb25e,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,0x1be12d6cc4776da81b562,0x110101200110,[.raw 2 0x35ddfd7 35 0x2d3d053a0a3628322d2d282c022714240a230e130a1014015519013a01380137020308]⟩,⟨2,0x14d1fafd56fb72c476f9e0,0x110101201110,[.raw 2 0x35ddf57 27 0xa3d0535052c01270a230821021902130a011913013a0138013706]⟩,⟨2,0xa224b222f5400a8710d6,0x11211000001,[.raw 2 0x3d75ffd 14 0x13b013801330224080139020104]⟩,⟨2,0x3255b16b1a6dc3bbb0ee8,0x1002100110110,[.raw 2 0x1fdf5d7 12 0x13901380133020108013b02]⟩,⟨2,0xc21e6cb82c240fdd5de0,0x1121001010011,[.raw 2 0x177ddf5 14 0x23a01380132013108013d020704]⟩,⟨2,0x54bfb69c284b6ad616592,0x1101011210001,[.raw 2 0x1775dfd 21 0x535052c021902180212020e020d0a0f013d020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16823.length) := [(0x28e689bd39a73681845bf4,1,18),(0x931ed694c6f6dec3abff7c,1,26),(0x689ca1acdae2f574ac8674,1,31),(0x7ab799d3505e226acac724,3,13),(0x6b57c2dd2378bdc8a85c8,3,39),(0x1b5267447c6d637b3119fa,3,40),(0x6e626a6b8f2afba15c168a,13,58),(0x1d09e43b663603c9bbdad2,13,59),(0x5b74c26edf0d50c4e8f23a,15,61),(0x4fcb5c522126bf7782202e,16,46),(0x34bebbf4f9000b213a5d8,16,58),(0x39f0b4ae9f9c8f150189c,17,44),(0x36cf274c5f537910000a36,17,54),(0x421b2fe88cb99a1834b21e,17,57),(0x3cec8e138a5bcdd6e83eb0,21,36),(0x2a035c8b4c0103bc3ee834,22,36),(0x1234daf6b754e3605ff36c,23,50),(0x505ba109a51e9bd2728200,23,55),(0x243dc56d08454fc75ab028,24,25),(0x66985af15b63a0645eb582,24,46),(0x559d04201a87207d4b7304,24,50),(0xe4abdb8570b258e0e0f13e,24,54),(0xd44abf0e71c81b15f0798e,24,58),(0xf0767662c7afb3421ba12c,24,61),(0x2786397ecebce4f0fc20,25,39),(0x46817de476969d758966b6,25,43),(0xeaba4977a219866b86df8,25,55),(0x59daa2add232ab9700d846,25,61),(0x2e5badb88b79bbd433934a,29,44),(0x62304f393477149d0c8dc,29,49),(0xa386c8d2dc63351e47f7e4,29,50),(0x206ecb1c1bb8c83e7f516a,29,57),(0x53d5bd164eb419a4e50dea,30,61),(0x53c2362c1c8021273b4590,31,45),(0x443a8c989d0bbdeaa53a8,31,50),(0x39644c26dd7dd21c048c06,31,53),(0xac53c6c3801142f49e0cc,31,55),(0x469b1e930783b958726e08,31,61),(0x479d7d7038fa2bf59ba268,32,36),(0x19002074dded0ac4ea5c5c,32,61),(0xb32605c219f4b91a4df070,33,36),(0x606ebfebb794f77bee192c,33,54),(0xe99ecfcc4c000eb132b4c,36,41),(0x2da7b47e9dd5f0f8c1636,36,42),(0x18161d629e44fd2e147956,36,53),(0xfe6bc14dfed84ef62b1966,36,55),(0x621804788b2eaab2de36a,38,61),(0x62e5b474da4ab3276e71,39,39),(0x6ea77ebd7fe39a0a64a82,39,44),(0x485ab48b1d5af48ad292c,39,45),(0x1173024ae31a80c2263cb9,39,50),(0xa90669d99da6626a60b4,39,57),(0x3c0cc2d6e485b5caa0654,40,50),(0xf3d6f5cd09bb70666287,40,58),(0x4ba815899efd0baec34455,44,44),(0x862e9a070ef9c442a752,44,54),(0x581715d0ea87a7c4aaf19d,45,46),(0x11d4788d4f31d9aa6ad3d46,45,48),(0x1e9812e0f87d3913b4439b,46,46),(0x1459d7f0c01c93c3d0d0d,46,51),(0x1367e8f06542e210a5d7ed,49,54),(0x178cc1c34bf19ab33b0c45,53,53),(0x12651e0f27a0a762682ee3,53,55),(0x90e59bd2558fc018973d88,55,55),(0x123c4687aa5aff9c58bd9a,58,58)]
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
theorem conclusion : AffineWireTree.Solves t16823 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16823

namespace W113Vega13.C00.N16826
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16826
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16826.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xaaf26b52ec9eb830,0x1100100121100,[.raw 2 0x17df75f 8 0x139020132020704]⟩,⟨2,0x8509cac12942a00c,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x17bd275cdf15b8000,0x120100111100,[.raw 2 0x37df55f 23 0x53c053605350534053204210220021802100f13012b02]⟩,⟨2,0x1637a57ce4371a138,0x120100110100,[.raw 2 0x37df5df 29 0xa3c0a39053705360f340a3314320f2f0f2c0810020f2317012b020304]⟩,⟨2,0x13813b96d22033a90,0x11011020011,[.raw 2 0x3d75ff5 8 0x132020704013902]⟩,⟨2,0x17766b494d5be1588,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0xc0056d3f55bc6864,0x110101020001,[.raw 2 0x35ddffd 10 0x12f02013c0203020106]⟩,⟨2,0x194177d5e7906dba0,0x1001010121100,[.raw 2 0x1f7775f 10 0x13c020304012f020104]⟩,⟨2,0xf11bf4cbc9b08b50,0x1001010121110,[.raw 2 0x1f77757 10 0x13c0203020106012f02]⟩,⟨2,0x9e82327aec53d480,0x2101111000,[.raw 2 0x3fdd57f 27 0x13a020304053b05390a3605350a330a3002210210060e0a031915]⟩,⟨2,0x14f729e6483d98878,0x1201110000,[.raw 2 0x3f7d5ff 27 0x13a02053b05390a360535143014240221061f02100a0c1e031917]⟩,⟨2,0x120c50f15e05f49e0,0x1101210000,[.raw 2 0x3f5ddff 19 0x13a02053905350221021902160210020e0a0f]⟩,⟨2,0x79a41f0dd31890d8,0x1101211000,[.raw 2 0x3f5dd7f 27 0x13a0203040a39053505340f30052f0a2d0a230419021304101415]⟩,⟨2,0x143f0c98c9fda54c,0x1110210001111,[.raw 2 0x15f7f55 27 0x53b05390a360535143014240221061f02100a0c1e031917013a02]⟩,⟨2,0x15d08413257065c84,0x110101020011,[.raw 2 0x35ddff5 10 0x12f020104013c020304]⟩,⟨2,0x3ffb7f92b9ea80cc,0x110101021011,[.raw 2 0x35ddf75 10 0x12f0203020106013c02]⟩,⟨2,0x1ed42f020e3f3cac0,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020138020304]⟩,⟨2,0x140311a25ddb04fac,0x1001010210001,[.raw 2 0x1f77dfd 12 0x137020c0401340206020106]⟩,⟨2,0xb1f222078386afc0,0x1020110101100,[.raw 2 0x1fd775f 18 0x13c0134012b022402030a013b0134013206]⟩,⟨2,0xa868b9a78a8523f0,0x1001010210011,[.raw 2 0x1f77df5 12 0x137020c0201060134020604]⟩,⟨2,0x9628b860a7961b20,0x1021011010011,[.raw 2 0x1f75df5 19 0x5320a2b022102190218020f020d0f0f013402]⟩,⟨2,0x366291c6b13eb998,0x110101201110,[.raw 2 0x35ddf57 12 0x13402060201060137020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16826.length) := [(0x79dabd1b52fc08be8,1,29),(0xd2a5a7ffff7cfb850,1,33),(0x8b7a70409c1fa1a0,1,39),(0x2968fe41adb8712cfc,1,46),(0x26156b17ec615dc828,3,25),(0x446da844abc25cff0,3,46),(0xd30da6caf511bd214,3,49),(0x4211590de59c88b6c,3,54),(0x1a2aef357fc5e4bac,3,59),(0xd04e283fbfec7c6e0,3,60),(0x4e0e6b0176667c4e8,16,36),(0xf1b718438cdfdd38,16,50),(0x2536d84a713214eac,16,52),(0x15d9cb624847ac3b2,18,53),(0x36dcd7d45aeb0084c,19,50),(0xaaa98490ea009bbc8,20,36),(0x8c7a4c7482f7d3698,22,36),(0x330cda207d9bbe4c6,22,53),(0x5a91ba23cf7fc1840,24,53),(0x3db4a08fe2ce9fed8,24,57),(0x186c047154946b48,24,58),(0xd9102454adce76e60,25,36),(0x7c9fbb97fca2a67e8,25,48),(0x1068333d3478be81c,25,50),(0xd79d1f2f102cae24,25,51),(0x9b5f5e68f4ade24,25,52),(0x64166004c455aaf20,25,54),(0x25a760ef3c10cabac,26,53),(0x5e1271d73615f636a,29,53),(0x1391498a1badedd78,30,52),(0x24a5ed81cce2bed78,32,36),(0x28d8f2fd45b032b80,32,52),(0x2a4dfe92db096726c,32,54),(0x126c114b7ff76278,33,54),(0xc6c97dc494008a68,36,41),(0x1c63d1487eb966f6d0,36,50),(0x197f36e5717b7dd9e8,36,52),(0x1f3f2d114add487302,36,53),(0xef66a9a313ceb588,36,55),(0xd1506b2624ac0e07c,36,60),(0x45dd22e1fe8aca0,39,39),(0xdb7a72b75781dc6,39,45),(0x7b381ed2415dbdfe,39,50),(0xc8a5ccaef5b7377c,39,51),(0x4263f010d8cbf86c4,43,43),(0x10e3a08c18cfca4fa0,43,60),(0x453b91cfc09f7abce,45,51),(0xb1607916d6d192aa,46,59),(0x2a39d3a1a9dbe3e118,46,60),(0xb5a658e78db0b3a76,47,50),(0xf4fd267fe8d7afbbe,50,50),(0xff01da038ca059342,50,53),(0xb547ba702b95634a0,50,54),(0x86fe765cd2bee75b0,50,56),(0x4bbea6be27f057a8,50,58),(0xd1e4e3e1410a84b3a,51,53),(0x9ac0ba913a96d749c,51,59),(0x3f22e6808960b0303,52,53),(0x99afd2fff78b02928,52,60),(0x39fb86cd1e88fe71f,53,53),(0x1d18b347160f92022,53,54),(0x58dca870f996f19ee,53,55),(0xa0429c6a29934bf86,54,57),(0x4441ef1394dab3a86,54,58),(0x1137aaef735db934d6,54,59),(0xf06fd8201e21c6cb2,55,57),(0x21d8a72b845954268,56,58),(0x16f197afa9a30480de,57,57),(0x4bf0e2f5251834376,57,58),(0x123427cf469b0df5ec,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t16826 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16826

namespace W113Vega13.C00.N16827
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16827
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16827.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x67751ebbd15ebbd73b385da,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x6d11e2e7d81e9f8d949b8c8,0x1100200111100,[.raw 2 0x17ff55f 29 0x139027d3c7d3a19377d3301962b042901273224321f0a1d3218029317]⟩,⟨2,0xc7875bdc194f2814b23bcca,0x11011020011,[.raw 2 0x3d75ff5 8 0x132020704013902]⟩,⟨2,0x66c7fec6785025548236d68,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12b020a390535053305320420021d021802100f11]⟩,⟨2,0xc8674dd5bab24354cbf1ec2,0x1001010110002,[.raw 2 0x1f775ff 10 0x137020c04013c020204]⟩,⟨2,0xe90ad1123f6fe902ebfabd2,0x1112011000011,[.raw 2 0x15f5ff5 41 0x3a93c03a93b02c53602c535058a2b042a04281127281602ac0e01d20d0fe917013a01390133020308]⟩,⟨2,0x11bd24cb3f5702f033a2c60c,0x120100111100,[.raw 2 0x37df55f 21 0xa390535053305320420021d021802100f11012b02]⟩,⟨2,0x10914e42515e5514b3e5d36,0x1110011001211,[.raw 2 0x15f5f75 14 0x12d020c020306013a0139013306]⟩,⟨2,0x104207b105d3193fd441b566,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x10f6e8ff966242b1d9206b36,0x110201001011,[.raw 2 0x35fdf75 28 0x13c020a380a360a3337300a2d372c02290a2402193218020f018217]⟩,⟨2,0xd29fad55dd80ade5066bfe,0x110101001012,[.raw 2 0x35ddf77 10 0x13c020137020c020206]⟩,⟨2,0x26b8c5195782a961f060b6f,0x1001011210001,[.raw 2 0x1f75dfd 12 0x137020c0206060134020104]⟩,⟨2,0x11bd9c9a0e5354e4bcf05ca,0x1001010111002,[.raw 2 0x1f7757f 14 0x137020c020306013c0130012c06]⟩,⟨2,0x1936fb0df7f81d8fdecf740,0x2100111100,[.raw 2 0x3fdf55f 41 0x13a0139013302030803a93c03a93b02c53602c535058a2b042a04281127281602ac0e01d20d0fe917]⟩,⟨2,0x482419fc25311da7ba82232,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x1390138013306012d020304]⟩,⟨2,0x2c8eb2325a1828f400d7288,0x1201100111000,[.raw 2 0x1f5f57f 8 0x136020304012d02]⟩,⟨2,0x2ae372267a1e0c90b98ffe4,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020138020304]⟩,⟨2,0x7e316d655a2a0d3339b95d4,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013802]⟩,⟨2,0x59d5bec15a55e3aa0eec062,0x110101001112,[.raw 2 0x35ddf57 10 0x13c0202040137020c04]⟩,⟨2,0x30bb50d36a1ea415fe5e997,0x1001010211001,[.raw 2 0x1f77d7d 35 0x137020c020306193c0a360f3423321e30052e052d372c02273c24322304101401461b]⟩,⟨2,0x1b3bec9037daa637558e990,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x4681dad78775663c9876e28,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,0x66676204c216286434fa9b,0x1001010211011,[.raw 2 0x1f77d75 16 0x137020c020302010801380134012d06]⟩,⟨2,0xc0cd13a9d0bfaa8f2c58b37,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,0x553c20ee024872124428902,0x110101200100,[.raw 2 0x35ddfdf 16 0x1380134012d060137020c0203020108]⟩,⟨2,0x20b63bcf2027ea81a9263f6,0x1201011010011,[.raw 2 0x1f75df5 6 0x13b02013402]⟩,⟨2,0x1d3b1b0c0a2e6d29c95789c,0x1021001010011,[.raw 2 0x1f7ddf5 23 0x132020c04053a05350a34052d021f04180210020d0f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16827.length) := [(0x31441a9b94c15b1105dadeda,13,51),(0x3fa7e3aaf7700585505715da,13,60),(0x7b89028324a6c82a3ebbe78,14,14),(0x8a7cfe3fc91739e05ffe76,14,39),(0xae39b3758029c01875931ee,14,59),(0x208b35c862f48f9a372204ea,15,53),(0x41d94b921b125a1d3024928a,17,57),(0x1b2ba603f5a11a0b5dec400,17,59),(0x19be8282c00eaf19907dd4b2,18,50),(0x2d7f786fd16f5243761b26f0,18,59),(0xb8460ba55360f4207f15534,19,50),(0x9e5d0c132092f0e2a45d7aa,21,50),(0x1090ffec96971510fab38978,22,25),(0xb82551487330fdb747c59be,22,53),(0x922b052695775bf57058f2c,23,58),(0xe9139cab94d5113c06feddc,24,24),(0x2451ecec90e8aad619c51a4,24,39),(0x16a9ab823f74a19f8fb5fe,24,40),(0x189d5cda83dca076aa96cfda,24,53),(0x78870b994ace8b292afe96,24,54),(0x9872a0a43c7fec1bd200ec,25,39),(0x22419794f4a40571cec11452,25,46),(0x2d9022a3832a19ae22013a40,25,50),(0xa6f92455bd227a707223a44,26,35),(0x67285f3014cbccd60eae3d4,28,50),(0x104112db116c8cd1cfcbf9cc,29,44),(0x1cadac2e27b6facb531a2a56,29,59),(0x6f1f3c67574531b0751e912,30,46),(0x942fce30aa3d9008acd8cc6,30,51),(0x14830c73b1c70ffdf5201fe6,30,52),(0x12f5ff341c8086d78e761b8,30,58),(0x156a6ef96167648a007622a4,30,60),(0x5ce64dab9c87cb5d2083df5c,31,51),(0x1f5f83fe607c0e66047e7b6e,31,52),(0x6338922c149c8e672c890ee,31,54),(0x22974b72776f44876a2376cc,31,60),(0x2f902692f7c7d41fd9916288,32,58),(0x1e7ba5c2e183b9ed1c979b42,33,44),(0x3802f22d5ac6d46a0e25616a,33,60),(0x48b8e72686d542508ad8c6a,36,40),(0xa1c646f506a6cf66f3a5908,36,41),(0xa577c221328aba8c6898ae,36,42),(0x492e9c00a1580ac0bc75d47,38,51),(0x437dbb5bf2fd1b0a64719a6,38,52),(0x2c7ae38bc282201b2729587,38,54),(0xec9fd42b2739a892e557f9,38,57),(0x7346d08d93a9e2e0edf7524,38,60),(0x120e8bc1fc210ecdaa81ea,39,39),(0x11800fe8b95543aae894925,39,43),(0x509e69ca5655a0b3ce388b4,39,45),(0x1afe7cce70d41692f3fd098,39,48),(0x3393d388d5cdafbff0dedec,39,50),(0x11c017ba35e37b9ea7d3d6e,39,51),(0x20bffbe52abdf5470b0788b,39,58),(0x19d477aeca23d782c913d19,40,50),(0x34b75e814843afd1ad0321,40,51),(0xc6991c0bf7ec99fb17a857,40,55),(0x16c7fb5cbf6a181913fb3e3,41,58),(0x21db0b9ea41142b505e34a,42,45),(0x2be63ca47de007fb21fdee7,42,50),(0xa7f58578562a2112ab73dca,44,44),(0x41af3ecb544b3507b70d555,51,53),(0x4d83a2f338334580feeda02,53,53),(0xc01d9af7464c33d53e6971d,54,59),(0x4517aa659d9814a529ce4c32,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t16827 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16827

namespace W113Vega13.C00.N16828
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16828
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16828.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xb9b36fc9f3dc3fa,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x4eefe083d8452ee,0x1100200111100,[.raw 2 0x17ff55f 25 0x139020a3a0537053605330f2b0a24061f021d02140a031415]⟩,⟨2,0xad2a3883a846e82,0x1100100121100,[.raw 2 0x17df75f 8 0x139020132020704]⟩,⟨2,0x64c78befef50fc8,0x120100111100,[.raw 2 0x37df55f 23 0x539053605350533053202210420021802100f13012b02]⟩,⟨2,0x182757213ceed34a,0x120100110100,[.raw 2 0x37df5df 29 0xa3b0a390f3605350f331432052f052d142c0410060f2317012b020304]⟩,⟨2,0x4b9899f53bde73c,0x1001010210001,[.raw 2 0x1f77dfd 25 0x137020c040a3b0535052c01270a230821021902130a011913]⟩,⟨2,0xf7e1db72e514170,0x11011020011,[.raw 2 0x3d75ff5 8 0x132020704013902]⟩,⟨2,0xb441b02cc26189a,0x11211000011,[.raw 2 0x3d75ff5 25 0xa3a0537053605330f2b0a24061f021d02140a031415013902]⟩,⟨2,0x4da12891d20b370,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0x1d66b6db193a4474,0x20110101100,[.raw 2 0x3fd775f 12 0x13b0207040132020c020b06]⟩,⟨2,0xc77f91a445863c,0x1020110101100,[.raw 2 0x1fd775f 33 0x5f3b19351e2d322b01273c24061f08191e18120f018c0c0a030191190132020b04]⟩,⟨2,0x2353fa3dcca00338,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x1390138013306012d020304]⟩,⟨2,0x3bb2c15a9074328,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020304012d02]⟩,⟨2,0xf57083691018b42,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x30516ecefa5eb22,0x1001011210001,[.raw 2 0x1f75dfd 12 0x137020c0206060134020104]⟩,⟨2,0x106fc02e94de5728,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020138020304]⟩,⟨2,0x1268cbfe3e7b944e,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013802]⟩,⟨2,0x69f477fe8d1de58,0x1001010211001,[.raw 2 0x1f77d7d 33 0x137020c0203062d3b05390a362832322d232c022714240a230e130a1014015519]⟩,⟨2,0x62d74d64abad3f0,0x110101201110,[.raw 2 0x35ddf57 25 0xa3b0535052c01270a230821021902130a0119130137020c04]⟩,⟨2,0x884d4d53e546440,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,0xb214607956a47d6,0x1001010210011,[.raw 2 0x1f77df5 29 0x137020c020106193b0a2f142d052c01270a2304200612021114032d15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16828.length) := [(0x2769338bc785f5cc,1,19),(0xf8a42fd26f382d4,1,23),(0x70fc08d43b4684b4,1,24),(0x53df9d280efc72c,1,26),(0x91493986b64b0748,1,27),(0x2f95f88b65b7b890,1,29),(0x6af583aef7bbe3bc,1,30),(0xe32192204017870,1,33),(0x8f88abf869412ae,3,40),(0x5fdffd53294b45c,3,41),(0x36607489ed6254e4,13,51),(0x2fe9a5ef1d07b784,15,36),(0x1068c891d161104e,15,59),(0x19d8b1c6f2b408c2,16,46),(0xd8f3aaea68bee72,16,51),(0xa32e3a2fd2e92c4,18,55),(0x116245f1bf94e78c,19,50),(0x19f352c66c8eb34e,19,55),(0x14fcf4ea3ea276b2,19,58),(0x186022d799e0c2c8,20,50),(0x1fa0da5dc8823fa,21,59),(0x144efb240fb1cb00,22,36),(0x18d995e5177a21bc,23,50),(0x85aa1ab388d7e18,24,25),(0x404284d76eaa7f6,24,43),(0xa0c0442ae6286944,24,46),(0x985175f878d17f6,24,50),(0x58f7e55602f4e2da,24,53),(0x8609f860456eaee6,24,54),(0x668eafdbb746df10,24,59),(0x36977c5e8ce2efbc,25,25),(0xedc0fb80ef8f636,25,43),(0x2c96aa275051a204,25,51),(0xab6a7b7c2f83f544,25,59),(0xb9105c7c216660c,26,55),(0x1082f44561d8f332,29,50),(0x40cda076f7c91090,29,55),(0xc34782b9a5da290,29,58),(0x6055912245e8b3be,30,59),(0x607b65be22974bf0,31,45),(0x67fd9af596793e2,31,53),(0x290996c3887ffd40,32,36),(0xa4e82d67879bba14,33,36),(0x13455e999630d22a,33,54),(0x41ba750fae469392,33,58),(0x11672105a324dbcc,36,41),(0xcc016763c3d36f88,36,50),(0xf44a4b7d145a5f5c,36,53),(0x15f7dafcea5787db2,36,55),(0x39c4b01bece4010e,36,59),(0x36505d26b893a9a,38,59),(0x56bf063d18af6ec,39,45),(0x1a37fd344875767,42,50),(0xe2964442d2c86a4,43,50),(0x1140be64e5511a35,43,51),(0xfc8cf66bd22e0e2d,44,54),(0x27635bbf954cd54d,44,59),(0xfb0a725059b59371,45,46),(0x9eb42ba3ae3be04,45,51),(0xa429fbea17027f3a,45,59),(0x17c1ec882d761f76,46,50),(0x31954ff3d78b6316,49,57),(0x130682745e60e9b5,49,58),(0x118bc37ab4b67baf7,50,54),(0x78fff20fa11e320c,51,53),(0x6c6f3cb68cc523c5,52,58),(0x63ec0233a512c57f,53,55),(0x111cbce56bbccc90,55,55),(0xd44aaefd5a5da2e3,57,57),(0x483493cb714e53f7,58,58),(0x973f3b80f6a263e3,59,59)]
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
theorem conclusion : AffineWireTree.Solves t16828 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16828

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve16828 : AffineWireTree.Solves t16828 goal := N16828.conclusion
theorem solve16827 : AffineWireTree.Solves t16827 goal := N16827.conclusion
theorem solve16826 : AffineWireTree.Solves t16826 goal := N16826.conclusion
theorem solve16825 : AffineWireTree.Solves t16825 goal := AffineWireTree.combine t16825 l16825 goal solve16826 solve16827
theorem solve16824 : AffineWireTree.Solves t16824 goal := AffineWireTree.combine t16824 l16824 goal solve16825 solve16828
theorem solve16823 : AffineWireTree.Solves t16823 goal := N16823.conclusion
theorem solve16822 : AffineWireTree.Solves t16822 goal := N16822.conclusion
theorem solve16821 : AffineWireTree.Solves t16821 goal := N16821.conclusion
theorem solve16820 : AffineWireTree.Solves t16820 goal := AffineWireTree.combine t16820 l16820 goal solve16821 solve16822
theorem solve16819 : AffineWireTree.Solves t16819 goal := AffineWireTree.combine t16819 l16819 goal solve16820 solve16823
theorem solve16818 : AffineWireTree.Solves t16818 goal := N16818.conclusion
theorem solve16817 : AffineWireTree.Solves t16817 goal := AffineWireTree.combine t16817 l16817 goal solve16818 solve16819
theorem solve16816 : AffineWireTree.Solves t16816 goal := N16816.conclusion
theorem solve16815 : AffineWireTree.Solves t16815 goal := AffineWireTree.combine t16815 l16815 goal solve16816 solve16817
theorem solve16814 : AffineWireTree.Solves t16814 goal := AffineWireTree.combine t16814 l16814 goal solve16815 solve16824
theorem solve16813 : AffineWireTree.Solves t16813 goal := N16813.conclusion
theorem solve16812 : AffineWireTree.Solves t16812 goal := N16812.conclusion
theorem solve16811 : AffineWireTree.Solves t16811 goal := N16811.conclusion
theorem solve16810 : AffineWireTree.Solves t16810 goal := AffineWireTree.combine t16810 l16810 goal solve16811 solve16812
theorem solve16809 : AffineWireTree.Solves t16809 goal := AffineWireTree.combine t16809 l16809 goal solve16810 solve16813
theorem solve16808 : AffineWireTree.Solves t16808 goal := N16808.conclusion
theorem solve16807 : AffineWireTree.Solves t16807 goal := AffineWireTree.combine t16807 l16807 goal solve16808 solve16809
theorem solve16806 : AffineWireTree.Solves t16806 goal := AffineWireTree.combine t16806 l16806 goal solve16807 solve16814
theorem solve16805 : AffineWireTree.Solves t16805 goal := N16805.conclusion
theorem solve16804 : AffineWireTree.Solves t16804 goal := N16804.conclusion
theorem solve16803 : AffineWireTree.Solves t16803 goal := AffineWireTree.combine t16803 l16803 goal solve16804 solve16805
theorem solve16802 : AffineWireTree.Solves t16802 goal := N16802.conclusion
theorem solve16801 : AffineWireTree.Solves t16801 goal := N16801.conclusion
theorem solve16800 : AffineWireTree.Solves t16800 goal := AffineWireTree.combine t16800 l16800 goal solve16801 solve16802
theorem solve16799 : AffineWireTree.Solves t16799 goal := AffineWireTree.combine t16799 l16799 goal solve16800 solve16803
theorem solve16798 : AffineWireTree.Solves t16798 goal := AffineWireTree.combine t16798 l16798 goal solve16799 solve16806
theorem solve16797 : AffineWireTree.Solves t16797 goal := N16797.conclusion
theorem solve16796 : AffineWireTree.Solves t16796 goal := N16796.conclusion
theorem solve16795 : AffineWireTree.Solves t16795 goal := N16795.conclusion
theorem solve16794 : AffineWireTree.Solves t16794 goal := AffineWireTree.combine t16794 l16794 goal solve16795 solve16796
theorem solve16793 : AffineWireTree.Solves t16793 goal := N16793.conclusion
theorem solve16792 : AffineWireTree.Solves t16792 goal := AffineWireTree.combine t16792 l16792 goal solve16793 solve16794
theorem solve16791 : AffineWireTree.Solves t16791 goal := AffineWireTree.combine t16791 l16791 goal solve16792 solve16797
theorem solve16790 : AffineWireTree.Solves t16790 goal := N16790.conclusion
theorem solve16789 : AffineWireTree.Solves t16789 goal := N16789.conclusion
theorem solve16788 : AffineWireTree.Solves t16788 goal := AffineWireTree.combine t16788 l16788 goal solve16789 solve16790
theorem solve16787 : AffineWireTree.Solves t16787 goal := AffineWireTree.combine t16787 l16787 goal solve16788 solve16791
theorem solve16786 : AffineWireTree.Solves t16786 goal := N16786.conclusion
theorem solve16785 : AffineWireTree.Solves t16785 goal := N16785.conclusion
theorem solve16784 : AffineWireTree.Solves t16784 goal := AffineWireTree.combine t16784 l16784 goal solve16785 solve16786
theorem solve16783 : AffineWireTree.Solves t16783 goal := AffineWireTree.combine t16783 l16783 goal solve16784 solve16787
theorem solve16782 : AffineWireTree.Solves t16782 goal := AffineWireTree.combine t16782 l16782 goal solve16783 solve16798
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
    have v16782 : Valid t16782 x := by
      refine push_valid 38 t16692 ⟨negLinear l16692, true⟩ x v16692 ?_
      change 0 < evalLinear (negLinear l16692) x
      rw [evalLinear_neg, e16692]
      exact neg_pos.mpr (hneg 1231 (by decide))
    exact solve16782 x (fun j => hw.nonneg _) (weights_mass w hw) v16782
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := W113Vega13.PhysicalCase.solution
