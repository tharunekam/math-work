import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
def t12737 := AffineClosure.positive t12736 l12736
def l12737 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t12767 := AffineClosure.negative t12737 l12737
def l12767 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t12768 := AffineClosure.positive t12767 l12767
def l12768 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t12769 := AffineClosure.positive t12768 l12768
def l12769 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,1,1,1,-1]
def t12770 := AffineClosure.positive t12769 l12769
def l12770 : Linear 13 := ![-1,-1,-1,1,-1,1,-1,1,1,1,-1,-1,1]
def t12771 := AffineClosure.positive t12770 l12770
def l12771 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t12772 := AffineClosure.positive t12771 l12771
def l12772 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,1,1,1,-1]
def t12773 := AffineClosure.positive t12772 l12772
def t12774 := AffineClosure.negative t12772 l12772
def l12774 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t12775 := AffineClosure.positive t12774 l12774
def t12776 := AffineClosure.negative t12774 l12774
def t12777 := AffineClosure.negative t12771 l12771
def l12777 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t12778 := AffineClosure.positive t12777 l12777
def l12778 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t12779 := AffineClosure.positive t12778 l12778
def t12780 := AffineClosure.negative t12778 l12778
def l12780 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t12781 := AffineClosure.positive t12780 l12780
def t12782 := AffineClosure.negative t12780 l12780
def l12782 : Linear 13 := ![1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t12783 := AffineClosure.positive t12782 l12782
def t12784 := AffineClosure.negative t12782 l12782
def l12784 : Linear 13 := ![1,1,1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t12785 := AffineClosure.positive t12784 l12784
def t12786 := AffineClosure.negative t12784 l12784
def t12787 := AffineClosure.negative t12777 l12777
def l12787 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t12788 := AffineClosure.positive t12787 l12787
def t12789 := AffineClosure.negative t12787 l12787
def t12790 := AffineClosure.negative t12770 l12770
def l12790 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t12791 := AffineClosure.positive t12790 l12790
def l12791 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t12792 := AffineClosure.positive t12791 l12791
def l12792 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t12793 := AffineClosure.positive t12792 l12792
def t12794 := AffineClosure.negative t12792 l12792
def l12794 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t12795 := AffineClosure.positive t12794 l12794
def t12796 := AffineClosure.negative t12794 l12794
def l12796 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t12797 := AffineClosure.positive t12796 l12796
def t12798 := AffineClosure.negative t12796 l12796
def t12799 := AffineClosure.negative t12791 l12791
def l12799 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t12800 := AffineClosure.positive t12799 l12799
def t12801 := AffineClosure.negative t12799 l12799
def t12802 := AffineClosure.negative t12790 l12790
def l12802 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t12803 := AffineClosure.positive t12802 l12802
def l12803 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t12804 := AffineClosure.positive t12803 l12803
def t12805 := AffineClosure.negative t12803 l12803
def l12805 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t12806 := AffineClosure.positive t12805 l12805
def l12806 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t12807 := AffineClosure.positive t12806 l12806
def t12808 := AffineClosure.negative t12806 l12806
def l12808 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t12809 := AffineClosure.positive t12808 l12808
def t12810 := AffineClosure.negative t12808 l12808
def t12811 := AffineClosure.negative t12805 l12805
def t12812 := AffineClosure.negative t12802 l12802
def l12812 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t12813 := AffineClosure.positive t12812 l12812
def t12814 := AffineClosure.negative t12812 l12812
def l12814 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t12815 := AffineClosure.positive t12814 l12814
def l12815 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t12816 := AffineClosure.positive t12815 l12815
def t12817 := AffineClosure.negative t12815 l12815
def t12818 := AffineClosure.negative t12814 l12814
def l12818 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t12819 := AffineClosure.positive t12818 l12818
def t12820 := AffineClosure.negative t12818 l12818
def t12821 := AffineClosure.negative t12769 l12769
def l12821 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t12822 := AffineClosure.positive t12821 l12821
def l12822 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,1,-1,-1,1,-1]
def t12823 := AffineClosure.positive t12822 l12822
def l12823 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t12824 := AffineClosure.positive t12823 l12823
def l12824 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t12825 := AffineClosure.positive t12824 l12824
def t12826 := AffineClosure.negative t12824 l12824
def t12827 := AffineClosure.negative t12823 l12823
def t12828 := AffineClosure.negative t12822 l12822
def t12829 := AffineClosure.negative t12821 l12821
def l12829 : Linear 13 := ![-1,1,1,1,1,-1,-1,1,-1,1,1,-1,1]
def t12830 := AffineClosure.positive t12829 l12829
def l12830 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t12831 := AffineClosure.positive t12830 l12830
def l12831 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t12832 := AffineClosure.positive t12831 l12831
def l12832 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t12833 := AffineClosure.positive t12832 l12832
def l12833 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,1]
def t12834 := AffineClosure.positive t12833 l12833
def t12835 := AffineClosure.negative t12833 l12833
def t12836 := AffineClosure.negative t12832 l12832
def t12837 := AffineClosure.negative t12831 l12831
def t12838 := AffineClosure.negative t12830 l12830
def t12839 := AffineClosure.negative t12829 l12829
def l12839 : Linear 13 := ![1,1,1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t12840 := AffineClosure.positive t12839 l12839
def l12840 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t12841 := AffineClosure.positive t12840 l12840
def t12842 := AffineClosure.negative t12840 l12840
def t12843 := AffineClosure.negative t12839 l12839
end W113Vega13.C00

namespace W113Vega13.C00.N12773
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12773
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12773.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x750e481,0x110101000112,[.raw 2 0x35ddfd7 8 0x13a022404013402]⟩,⟨2,0xbb4a448,0x110101002110,[.raw 2 0x35ddfd7 6 0x13602013402]⟩,⟨2,0x6e105e3,0x1020100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0xb7c6617,0x1001010111002,[.raw 2 0x1f7757f 8 0x13402013a022404]⟩,⟨2,0x3eb1596,0x1001210111000,[.raw 2 0x1f7757f 25 0xf380a350a340a2e0a220220041d061908182313013a022404]⟩,⟨2,0x702736f,0x100120111100,[.raw 2 0x37df55f 10 0x1350134012c06012b02]⟩,⟨2,0xb4a4c39,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12773.length) := [(0xd39d9,0,0),(0x1a78b4,0,1),(0x1a752a,0,2),(0x1a7603,0,3),(0x1a77f6,0,4),(0x1a774a,0,5),(0x1a7803,0,6),(0x1a76ca,0,7),(0x1a71b6,0,8),(0x1a72ac,0,9),(0x1a79c7,0,10),(0x1a77ac,0,11),(0x1a76fb,0,12),(0xd3ac6,1,1),(0x1a7ba4,1,2),(0x1a7557,1,3),(0x1a7c1e,1,4),(0x1a73a8,1,5),(0x1a7547,1,6),(0x1a6dec,1,7),(0x1a7d90,1,8),(0x1a77f0,1,9),(0x1a728d,1,10),(0x1a7c1c,1,11),(0x1a68ed,1,12),(0xc261ab24,1,35),(0xd3aef,2,2),(0x1a7633,2,3),(0x1a76a6,2,4),(0x1a7571,2,5),(0x1a77ea,2,6),(0x1a769a,2,7),(0x1a71b0,2,8),(0x1a6fe6,2,9),(0x1a7cdd,2,10),(0x1a77e0,2,11),(0x1a7645,2,12),(0xd3b38,3,3),(0x1a76bb,3,4),(0x1a75a5,3,5),(0x1a757c,3,6),(0x1a730b,3,7),(0x1a7b33,3,8),(0x1a7ae7,3,9),(0x1a719a,3,10),(0x1a7409,3,11),(0x1a759e,3,12),(0x6a265d19,3,34),(0x13098fa7,3,46),(0xd3889,4,4),(0x1a74be,4,5),(0x1a750b,4,6),(0x1a77d4,4,7),(0x1a7368,4,8),(0x1a727e,4,9),(0x1a7bf1,4,10),(0x1a7434,4,11),(0x1a797f,4,12),(0xd3bbd,5,5),(0x1a7500,5,6),(0x1a7643,5,7),(0x1a77fa,5,8),(0x1a7a45,5,9),(0x1a72c5,5,10),(0x1a73e3,5,11),(0x1a7731,5,12),(0xd3a67,6,6),(0x1a7556,6,7),(0x1a7934,6,8),(0x1a788b,6,9),(0x1a7450,6,10),(0x1a767a,6,11),(0x1a739e,6,12),(0xd3bf1,7,7),(0x1a79a4,7,8),(0x1a7990,7,9),(0x1a7147,7,10),(0x1a774e,7,11),(0x1a7701,7,12),(0xd3665,8,8),(0x1a7061,8,9),(0x1a7cd7,8,10),(0x1a7224,8,11),(0x1a7f1d,8,12),(0xd3b72,9,9),(0x1a76df,9,10),(0x1a7084,9,11),(0x1a7bd1,9,12),(0xd39aa,10,10),(0x1a7d77,10,11),(0x1a6cb0,10,12),(0xd3bcf,11,11),(0x1a77b9,11,12),(0x481ab9a,11,57),(0xd38f7,12,12),(0x15688d2a,12,53),(0x1cff28a8,13,56),(0x3cde157,17,34),(0x1e2ac9a,18,57),(0x9601d8,19,53),(0x1b7a968,19,57),(0x93e6dc09,24,34),(0x52eda7a,24,47),(0x50dd70a,24,51),(0x251c34ec,24,54),(0x20c5a3e4,24,56),(0x44297c5,25,34),(0x2ef55b0,25,46),(0x881a735,25,56),(0x18545431,25,58),(0x218668db,26,34),(0x3d2e8cc,26,35),(0xe25fcd7,26,46),(0x209537f2,29,44),(0x505f4f2,29,46),(0x8123b4e,29,51),(0x1391e0c,29,53),(0x1347d017,29,54),(0x5d15d70,29,57),(0x12f9db2,29,58),(0x93f5e5a,32,56),(0x1aa88e74,33,46),(0xacbebd,34,35),(0x9be0e159,34,44),(0x5114cd65,34,45),(0x2c0bd820,34,46),(0x115f88e95,34,52),(0x392f4618,34,55),(0x5883e9ff,34,58),(0xa13a6513,35,36),(0x18299250,35,47),(0x187ebd75,35,48),(0x56ce37c0,35,54),(0x1ce53374,35,56),(0x4d45034a,35,57),(0xe0cca7be,36,53),(0x1daa6960,36,55),(0x71b0942c,36,57),(0x16ca3482,36,58),(0x275486c,43,53),(0x189bd978,43,58),(0x22c71079,44,46),(0xf4a6416,44,47),(0x65d43972,44,54),(0x2475b0c,44,55),(0x18731f1a,44,56),(0x2f8a2ec,44,57),(0x1094c400,44,58),(0x5c39ca8e,45,56),(0x17c34f73,45,58),(0x21e0345,46,47),(0x44097a40,46,52),(0x13c82f0b,46,53),(0x2f0a9607,46,56),(0x1b9c4a4,50,53),(0x132c78f8,52,56),(0x2573c699,53,56),(0xa73c80bb,53,58),(0x4bb53e7,54,57),(0x130b80d,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x261e925,![2,-4,-2,-1,-2,1,1,2,1,-2,3,-2,-3]),(0x1321a5,![5,0,40,-5,13,-18,-18,-2,-7,8,-15,16,36]),(0xfc85a,![10,-34,12,9,18,2,-7,-12,24,9,-26,19,-40]),(0x138863,![3,0,14,-40,-21,-8,10,-10,35,-1,-1,-17,0]),(0x6ca13,![27,-11,-7,18,-23,-18,-20,40,12,4,-9,-18,4]),(84422,![27,-31,16,-40,-20,-13,-13,32,1,-3,8,11,20]),(0x1d3867e,![3,-2,-4,2,2,-1,-1,1,0,0,2,1,-2]),(0x47db1,![1,22,-13,15,-23,8,8,16,-40,-22,28,-15,30]),(34061,![27,17,-9,-31,-32,20,18,-13,-26,39,2,-9,-40]),(0x7a631,![7,40,32,-5,-1,-36,-2,-8,4,-29,35,30,-34]),(0x5906f,![2,-4,0,2,0,1,1,0,0,-1,1,-1,-4]),(0x86a0c1,![4,-2,2,-4,-3,-2,-2,1,2,2,0,0,0]),(0x76a75,![40,-18,24,-38,-31,-19,-19,9,24,16,-3,1,1]),(0x15d6ee,![7,-30,-8,-27,40,17,17,-33,5,22,-33,0,4]),(0xbf5b7,![23,30,32,-30,32,-3,-3,-38,-13,-40,36,40,-34])]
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
theorem conclusion : AffineWireTree.Solves t12773 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12773

namespace W113Vega13.C00.N12775
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12775
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12775.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,37252,0x2100100111100,[.raw 2 0x37df55f 6 0x13b02012b02]⟩,⟨2,0x417d3,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a020204013202]⟩,⟨2,93850,0x110101211000,[.raw 2 0x35ddd7f 25 0x283a05381e3605330532052e012850231020101d4b15013102]⟩,⟨2,19281,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13b02013202]⟩,⟨2,0x256fc,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013602]⟩,⟨2,59746,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,93508,0x1001010200111,[.raw 2 0x1f77fd5 25 0x13102283a05381e3605330532052e012850231020101d4b15]⟩,⟨2,59820,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013b02]⟩,⟨2,0x28c4e,0x110101002110,[.raw 2 0x35ddfd7 6 0x13602013402]⟩,⟨2,47970,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12775.length) := [(16039,0,0),(31330,0,1),(31842,0,2),(31810,0,3),(31498,0,4),(31813,0,5),(31655,0,6),(32294,0,7),(31857,0,8),(31728,0,9),(31649,0,10),(31955,0,11),(31523,0,12),(16093,1,1),(31658,1,2),(31602,1,3),(32142,1,4),(32045,1,5),(32185,1,6),(31234,1,7),(31891,1,8),(31888,1,9),(31949,1,10),(31369,1,11),(31881,1,12),(15821,2,2),(31748,2,3),(32146,2,4),(31854,2,5),(31980,2,6),(31355,2,7),(31861,2,8),(31808,2,9),(32195,2,10),(31647,2,11),(31910,2,12),(15868,3,3),(31888,3,4),(31879,3,5),(31930,3,6),(31683,3,7),(31900,3,8),(31774,3,9),(31893,3,10),(31759,3,11),(31662,3,12),(15496,4,4),(31903,4,5),(31528,4,6),(32862,4,7),(31783,4,8),(31757,4,9),(31025,4,10),(31801,4,11),(31285,4,12),(15834,5,5),(31784,5,6),(31651,5,7),(31732,5,8),(31822,5,9),(31812,5,10),(31968,5,11),(31972,5,12),(15788,6,6),(32174,6,7),(31684,6,8),(31848,6,9),(31488,6,10),(31808,6,11),(31863,6,12),(15236,7,7),(31863,7,8),(31832,7,9),(32851,7,10),(31879,7,11),(32425,7,12),(15869,8,8),(31829,8,9),(31810,8,10),(31846,8,11),(31938,8,12),(15895,9,9),(31711,9,10),(31825,9,11),(31749,9,12),(15436,10,10),(32124,10,11),(31294,10,12),(15727,11,11),(31710,11,12),(15601,12,12),(95383,13,54),(0xb310d,14,35),(67125,14,48),(4895,14,58),(21089,24,29),(0x15332f,24,34),(0x313ed,24,36),(0x7c91d,24,47),(0x2a7d1,24,51),(61000,24,54),(0x930c2,24,56),(0x1dd3b,24,58),(0x8bf85,24,59),(0x359b8,25,57),(60539,26,29),(0x94a10,26,34),(96487,26,51),(0x1e2eb,26,56),(0x314cf,29,32),(0x283ff,29,44),(0x30459,29,47),(0x1d1f3,29,51),(0x36480,29,52),(35801,29,54),(46014,29,55),(0x3e2d2,29,58),(0x1dc18,29,59),(86239,32,56),(10565,33,57),(0x4ccdd,33,59),(0x273477,34,35),(0x42207,34,44),(0xc788f,34,51),(0xbc393,34,52),(0x1b24be,35,35),(0x12947a,35,44),(0x291d38,35,46),(0x1c9dde,35,53),(0x14c4f2,35,54),(0x1580b7,35,55),(0x12fb90,35,56),(0xcc9eb,35,57),(0xd5355,36,55),(0xdf59a,36,57),(0x2f5f5,43,46),(72079,43,53),(0xeae80,43,54),(0x3d377,44,44),(0x271f12,44,54),(0x39af3,44,56),(0x25a49,44,57),(0x1a8ae,44,58),(0x4e53e,44,59),(0x5ab14,45,46),(0x30443,45,54),(0x22bc2d,45,56),(0x504e9,45,57),(81171,46,46),(0x117f58,46,55),(89625,47,55),(89710,47,59),(0x225cf,48,53),(65049,48,56),(0x21e4d,48,59),(0x2dcea,51,52),(0x7665c,51,53),(12907,51,55),(0x54008,51,57),(0x5ab39,52,59),(0x1ce89a,53,54),(0x1a432,54,55),(0x12d6f5,54,57),(0x14fe79,55,56),(7066,55,58),(0x101024,57,58),(0xaaa4b,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(23713,![3,-4,0,0,0,-1,-1,1,0,0,1,1,0]),(1625,![31,-40,-2,4,-4,-7,-11,14,1,-4,8,15,-4]),(1017,![16,30,14,21,5,-29,-24,-3,-18,3,-7,37,40]),(308,![7,8,-8,9,-12,5,-20,22,-15,9,29,-40,18]),(184,![9,-11,-13,-3,31,-2,11,-40,1,2,31,-4,19])]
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
theorem conclusion : AffineWireTree.Solves t12775 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12775

namespace W113Vega13.C00.N12776
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12776
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12776.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x47458,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a020204013202]⟩,⟨2,0x1fa1b,0x110101002110,[.raw 2 0x35ddfd7 6 0x13602013402]⟩,⟨2,17424,0x1100120111100,[.raw 2 0x17df55f 25 0xf3a053505330a2c041a0218020f020e0a0c1e0b1915013b02]⟩,⟨2,0x24707,0x110101211000,[.raw 2 0x35ddd7f 25 0x283a05381e3605330532052e012850231020101d4b15013102]⟩,⟨2,10354,0x1100102111100,[.raw 2 0x17df55f 27 0xa3a0a360533052e052d0f2c0a23041a021204111e0c1e17013b02]⟩,⟨2,89515,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013602]⟩,⟨2,0x242e5,0x11012000011,[.raw 2 0x3d77ff5 27 0x13b020a3a0a360533052e052d0f2c0a23041a021204111e0c1e17]⟩,⟨2,0x211d1,0x1001010200111,[.raw 2 0x1f77fd5 25 0x13102283a05381e3605330532052e012850231020101d4b15]⟩,⟨2,28131,0x1110010201110,[.raw 2 0x15f7f57 14 0x1350223020c06013b012f012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12776.length) := [(3114,0,0),(6055,0,1),(6035,0,2),(5786,0,3),(5991,0,4),(5070,0,5),(5339,0,6),(5263,0,7),(6197,0,8),(5718,0,9),(5297,0,10),(5216,0,11),(6207,0,12),(2977,1,1),(5920,1,2),(5753,1,3),(5890,1,4),(5223,1,5),(5420,1,6),(5356,1,7),(6034,1,8),(5679,1,9),(5400,1,10),(5341,1,11),(6060,1,12),(2932,2,2),(5713,2,3),(5858,2,4),(5235,2,5),(5452,2,6),(5386,2,7),(6013,2,8),(5704,2,9),(5428,2,10),(5369,2,11),(5980,2,12),(65707,2,46),(2827,3,3),(5731,3,4),(5466,3,5),(5569,3,6),(5531,3,7),(5786,3,8),(5657,3,9),(5533,3,10),(5510,3,11),(5745,3,12),(2941,4,4),(5281,4,5),(5412,4,6),(5372,4,7),(6011,4,8),(5676,4,9),(5414,4,10),(5383,4,11),(5970,4,12),(3067,5,5),(5930,5,6),(5979,5,7),(5089,5,8),(5555,5,9),(5961,5,10),(6014,5,11),(5085,5,12),(2879,6,6),(5814,6,7),(5297,6,8),(5589,6,9),(5774,6,10),(5793,6,11),(5364,6,12),(2935,7,7),(5247,7,8),(5576,7,9),(5850,7,10),(5863,7,11),(5294,7,12),(3111,8,8),(5703,8,9),(5270,8,10),(5237,8,11),(6143,8,12),(2825,9,9),(5557,9,10),(5568,9,11),(5718,9,12),(2900,10,10),(5815,10,11),(5338,10,12),(2954,11,11),(5237,11,12),(0x2a512,11,46),(97951,11,47),(0x2e072,11,55),(0x95485,11,57),(0x5be06,11,59),(3077,12,12),(32703,13,51),(0x130980,14,35),(99993,14,51),(0xaa7b7,14,54),(0x465a4,14,58),(45571,15,54),(0x2c420,17,34),(0x2a8f1,17,46),(0x899fa,24,34),(0x8192f,24,36),(0x8261b,24,47),(9829,24,51),(0x1f7fe,24,56),(0xeaba4,26,34),(0x2a526,26,46),(0x46981,26,56),(0xc3e58,29,35),(0x200cd,29,46),(0x4ec1a,29,51),(0x4b493,29,58),(0x2451d,32,56),(0x40eb9,33,46),(0x1e1d63,34,35),(0xf0798,34,44),(0x877d6,34,51),(0x1fc0e5,34,52),(0x1b90a8,34,54),(0x6e3c5,34,55),(0x8b2da,34,59),(0x3c7d8,35,44),(0x395f29,35,46),(0xf7395,35,53),(0x13ae57,35,54),(0xbbf7a,35,56),(0x12dc2e,35,57),(0x87faf,36,53),(0x842e2,36,55),(0x1978fb,36,57),(0x7bfd3,44,44),(0xd1eaa,44,47),(0x205a1c,44,54),(0x8bcc3,44,55),(0x42743,44,57),(0x864f8,44,58),(0x5a71a,45,54),(0xe9830,45,56),(0x51e62,46,46),(0x27a66,46,54),(0x12abee,46,55),(92206,46,57),(0x3e4df,47,51),(0x1b426,47,53),(78572,47,55),(99263,49,53),(40988,51,52),(0x22318,51,56),(0x3410b,51,57),(0x348af,51,58),(0x38db1,51,59),(4745,52,56),(0x173c8e,53,54),(0x3e07f,53,56),(0x3fe4d,53,58),(0x4a5ab,54,55),(0x1376f0,54,57),(0x108ae8,54,59),(0x11cf63,55,56),(0x1c60c,55,58),(48224,56,57),(0x68b89,56,59),(0x142db2,57,58),(0x2894b,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x215d0,![0,4,2,2,2,-1,-1,-2,0,1,-2,1,2]),(526,![40,29,26,10,24,-37,-20,-24,38,6,-22,-27,37]),(88196,![4,-2,0,3,-2,-3,-3,3,-1,0,3,3,1]),(26441,![0,2,1,-1,-2,0,2,0,-3,-2,3,-2,4])]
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
theorem conclusion : AffineWireTree.Solves t12776 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12776

namespace W113Vega13.C00.N12779
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12779
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12779.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3d6b0,0x110101011200,[.raw 2 0x35ddd7f 6 0x13b02013102]⟩,⟨2,56461,0x110102011100,[.raw 2 0x35dfd5f 29 0x13b0203390338033601330331022f022c052b042408230219020c0a19]⟩,⟨2,39475,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2de4f,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013a02]⟩,⟨2,57431,0x1001010200111,[.raw 2 0x1f77fd5 23 0x131020539053805300a2e0a230a220620021d02190f13]⟩,⟨2,15289,0x1001010100211,[.raw 2 0x1f777f5 6 0x13102013b02]⟩,⟨2,0x19748,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013602]⟩,⟨2,0x3fc74,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,26293,0x110101002110,[.raw 2 0x35ddfd7 6 0x13602013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12779.length) := [(24031,0,0),(48696,0,1),(49085,0,2),(48130,0,3),(47960,0,4),(49049,0,5),(49442,0,6),(48066,0,7),(49403,0,8),(48648,0,9),(49482,0,10),(47875,0,11),(49289,0,12),(24372,1,1),(48407,1,2),(49158,1,3),(49156,1,4),(48353,1,5),(48664,1,6),(49012,1,7),(48431,1,8),(48518,1,9),(48500,1,10),(49005,1,11),(48629,1,12),(24529,2,2),(48897,2,3),(48719,2,4),(47918,2,5),(48862,2,6),(49032,2,7),(48375,2,8),(48997,2,9),(48012,2,10),(49093,2,11),(48525,2,12),(23995,3,3),(48267,3,4),(49779,3,5),(48996,3,6),(48021,3,7),(49283,3,8),(48638,3,9),(49413,3,10),(47657,3,11),(48832,3,12),(24261,4,4),(49496,4,5),(49253,4,6),(48250,4,7),(49189,4,8),(48452,4,9),(49338,4,10),(47614,4,11),(48797,4,12),(0x21c4ff,4,56),(23894,5,5),(48198,5,6),(49379,5,7),(48212,5,8),(48346,5,9),(48451,5,10),(49793,5,11),(48790,5,12),(24172,6,6),(49404,6,7),(47866,6,8),(49049,6,9),(47415,6,10),(49342,6,11),(47731,6,12),(24107,7,7),(49208,7,8),(48670,7,9),(49241,7,10),(47554,7,11),(48815,7,12),(24075,8,8),(48781,8,9),(48105,8,10),(49795,8,11),(48431,8,12),(24400,9,9),(48622,9,10),(48655,9,11),(48879,9,12),(24181,10,10),(50035,10,11),(48466,10,12),(0x1dbbf1,10,56),(23710,11,11),(49431,11,12),(0xa1a9a,11,48),(24313,12,12),(0x21b81,13,47),(0x43795,13,48),(0x34f41,13,55),(89146,13,57),(16849,14,22),(13236,14,35),(0x4f727,14,48),(0x54356,14,57),(0x1ec90,15,48),(0x1bde88,24,34),(0x8d6e2,24,35),(0x303f4,24,46),(0x7bdfa,24,47),(0x37ad2,24,48),(0x5f41b,24,54),(0x4b27e,24,56),(0x124a6c,24,57),(74777,25,29),(0xe1a8b,25,34),(0x324e0,26,29),(0x912c0,26,46),(0x1ae56,26,51),(10206,26,58),(26290,29,33),(0x11480d,29,44),(0x11968d,29,46),(81637,29,47),(0x2a5f4,29,48),(0xef479,29,52),(0xbf6f9,29,54),(0xc5e68,29,57),(47390,29,58),(0x8491f,32,59),(0x2b130,33,53),(0x712a5,34,36),(0x9ab76,34,43),(0xc1339,34,44),(0x1e296f,34,48),(0x16ff1f,34,49),(0x1c24bb,34,51),(0x1ba7fb,34,54),(0x2e5f6,34,56),(0x2dea75,34,57),(0x24636e,35,46),(0x39ed6,35,53),(54818,36,54),(0x30e163,36,59),(83015,43,51),(36963,44,44),(0x14431d,44,46),(0x1f68d,44,54),(0x92f2c,44,56),(0x32ab7,44,59),(0x77f75,45,54),(0x1d7a2,45,56),(31172,46,47),(0x2b56e,46,52),(50435,46,59),(0xf5bb4,47,48),(0x1e08b,47,52),(72254,47,58),(0x35a59,48,49),(0x43abe,48,53),(0x47173,48,56),(0x2e9e8,48,57),(0x44506,48,58),(0xa2907,53,54),(88188,53,59),(0x6525a,54,58),(0xb598f,56,59),(0x68378,57,58),(0x28df9,57,59),(0x2230f0,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(560,![23,-25,22,-15,-40,-15,-15,-16,11,21,5,27,27]),(933,![25,-10,-12,26,23,-26,-25,25,-25,2,-28,40,-13]),(309,![5,-40,-11,-11,-7,9,8,19,-1,-7,17,-3,-24]),(16966,![3,-1,-3,-1,1,0,-1,1,2,1,-2,-4,3]),(911,![2,-3,37,-12,-7,-25,40,10,-10,18,-39,-19,-22]),(2166,![18,15,10,-23,-2,40,-31,-6,-8,16,-15,-3,-28])]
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
theorem conclusion : AffineWireTree.Solves t12779 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12779

namespace W113Vega13.C00.N12781
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12781
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12781.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x10639529feeadaa42b2aa,0x110101010002,[.raw 2 0x35dddff 23 0x13c02233b0a380a362333053101270a231e1a020e5013]⟩,⟨2,0x3514e695b5001255ae64a,0x110201010001,[.raw 2 0x35fddfd 19 0x13c02233b2336193002270a1a18180a13550f]⟩,⟨2,0x4d954e87e270552caf86,0x110101011120,[.raw 2 0x35ddd5f 8 0x136020404013b02]⟩,⟨2,0xa31dd21853c0caf75d476,0x110201000011,[.raw 2 0x35fdff5 26 0x13c013b013606012a01290128012701261421141a461801af11]⟩,⟨2,0x11bd35166b7f71f2bbd3c,0x110201000111,[.raw 2 0x35fdfd5 27 0x13c01360131060f380a350a340a2e0a220220041d061908182313]⟩,⟨2,0x4e275db9dcacf771a6a16,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xf7065be2ad80c8c65c18,0x1001010111002,[.raw 2 0x1f7757f 10 0x13402013c0136013106]⟩,⟨2,0x2a7b840e81889bcf52c4e,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13b02012a012901280127012614214620141a01af11]⟩,⟨2,0x61c6befdf1ece0fa31124,0x1001010100012,[.raw 2 0x1f777f7 27 0x13b022d3c05372d33052e052d01260e210420121a0418020e5a17]⟩,⟨2,0x46cd246a38c19599c7ecc,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13a02013202]⟩,⟨2,0x4d78b1f581d114f66de7c,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0x2fa8cab8e605d0636a13c,0x1001210101100,[.raw 2 0x1f7775f 21 0xf38053605330a3102200618020e190f013c020104]⟩,⟨2,0x4dc8aace842fc4f19458a,0x110101211000,[.raw 2 0x35ddd7f 27 0xf3b053905380535053405300f2e0a230e20041d02191917013102]⟩,⟨2,0x702c237ef7fd3de856e0,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xab0438c58a718bf2e088,0x1001010110021,[.raw 2 0x1f775fd 8 0x13b020404013602]⟩,⟨2,0x2e6d7b97ae085259b3612,0x1001010101112,[.raw 2 0x1f77757 23 0x233b0a380a362333053101270a231e1a020e5013013c02]⟩,⟨2,0x9427a1294fd2e21e7202,0x110101001120,[.raw 2 0x35ddf5f 8 0x13602013b020404]⟩,⟨2,0x1c7fb241bf3fb3318daea,0x1110021000011,[.raw 2 0x15fdff5 21 0x13b012e012d06053905300a230220021d06180a0d]⟩,⟨2,0x16c93a56aeaec804de310,0x1001010101012,[.raw 2 0x1f77777 10 0x13b020304013c020204]⟩,⟨2,0x2044fbb21db2c701e988,0x1201100111000,[.raw 2 0x1f5f57f 10 0x13b013a013706012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12781.length) := [(0x12c28a3428e979a01a1c0,10,39),(0xb51ce9a9875e111b8bac,13,26),(0x108a99e70dc33bc2d918fa,13,46),(0xb1a832e2e7ade7b5e7e62,13,57),(0x785f1bb0ad68209cff5c,14,14),(0x66ccc3a4923f1779b171c,14,31),(0x1663563501a31163e5b1e,14,46),(0x464eeb0899073cc67d592,14,57),(0x8dd52bef6a626323d6a34,14,58),(0x13bd262b3976dbaf32b7e,15,55),(0x48099275fc8576f77e564,15,57),(0x17adc324ae4e7977e03e,15,58),(0xd345c475c7ac4be5a73c,16,22),(0x12bb5bb4064eaa50ec20c,17,35),(0x13124b0455eb4ddf71574,17,44),(0x6aba86d8aef959b4c762e,17,58),(0x736c458a8f267b688fea,18,46),(0x228cb94de4e3ce869b0d6,19,46),(0xd3f1a29930cb13784be4,20,59),(0xc177c6c969e7cd7254b7c,21,43),(0x1f4546a3504df48b94f4,22,25),(0xbdf443d48f0e038210a34,22,45),(0x43298c90f9b4cd6b5f660,22,46),(0x7ecf99b733c24bfc64ad6,22,52),(0x1abbd7ccacdcfb436a9f30,23,35),(0x794d78234029f008e316a,23,60),(0x1952f1dccb216c68cacb2,24,38),(0x10c96039e54732583d874,24,39),(0x5aa5a84db22098643d7e,24,41),(0x9c4e7806aa4b49cd09238,24,56),(0x42b73897a2f2594edce68,24,57),(0x1ae870a80129672505bd6,24,59),(0x6283fd7f1fc4942a4794,25,29),(0x637ac1e1f60c548ac0928,25,43),(0xa6a912655a49640efa13a,26,46),(0x7b5950be4047263a1ce50,26,52),(0x864b5e7b15c8677b8f0f4,26,57),(0x9c354539802e09cd99ad6,26,58),(0xf81eb131a819109814532,26,59),(0x3ec161a971561b4216528,28,53),(0x5e581b16a245cf2fad9de,28,60),(0x169df4a89bd7691c7f7ac,29,29),(0x92837d7c28f284233098,29,30),(0x281f8d1c1b6d1e3f3e9e,29,39),(0x79bbd9d86d9435c1282,29,41),(0xba9e4dcf840a958e0f46e,29,44),(0x13fabcdb766fbdc7f43e24,29,57),(0x56f88c9d6c4ecbc9a2c,30,55),(0x7aab2b4daa03db0402f2c,31,53),(0x583da8179baac4aa108a0,31,55),(0x2ffc52b301938f2925420,32,32),(0x184ddcb217d09b2eeb8f4c,33,46),(0xb6f7a5b7f8fadc788cac8,33,53),(0xa52ad6cd83f8c4f47a1fc,33,57),(0xf6c59b55113f7fc82724,35,38),(0x4fcf95235be0f22a58c88,35,39),(0x1e722623f523d9f6565b8,35,40),(0x2a23108ecdf39f624187,38,44),(0xf9ef764c28f7807cc2,38,55),(0x1da99cba9ed215f859063,38,56),(0x9d7f7740ace1ea1e4382,38,57),(0xe4f6423f936c76e8af2a,39,46),(0x5c95dfca5d6db67f83e3,39,53),(0x2bec8307e78bd864ddce,39,54),(0xd73be96ddbbf25cc6dcc,40,46),(0x109c0430fb4fec92a525c,40,53),(0x54c0a013b96b52df0643,40,55),(0x10d860c5c5cbdb44c42fa,40,60),(0x495ac57cae816f47022c,41,55),(0xb6e9791af4f4d41667c1,42,54),(0x3e1a0175e9e08c9cf1596,53,53),(0xaa3932dcc1b66177fc343,58,58)]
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
theorem conclusion : AffineWireTree.Solves t12781 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12781

namespace W113Vega13.C00.N12783
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12783
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12783.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x91b6cab697799ffe,0x110101011120,[.raw 2 0x35ddd5f 8 0x136020404013b02]⟩,⟨2,0xf48faa690faf258a,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013b02]⟩,⟨2,0x6aec51bd0fc27ade,0x110201000111,[.raw 2 0x35fdfd5 27 0x13d013b0136060f380a350a340a2e0a220220041d061908182313]⟩,⟨2,0x1c866a61805f8f424,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x3e3bc5a9175cd706,0x1001010200111,[.raw 2 0x1f77fd5 25 0x13102193b053905370535053405300f2e1020021d02191915]⟩,⟨2,0xf5c5aa34ee200698,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013a02]⟩,⟨2,0xe9675ebff4cd9860,0x1002010101110,[.raw 2 0x1ff7757 10 0x13c02013d013b013706]⟩,⟨2,0xb3eab28aa36738a6,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13b02012a012901280127012614214620141a01af11]⟩,⟨2,0x75c4191c63d3de04,0x110101001120,[.raw 2 0x35ddf5f 8 0x13602013b020404]⟩,⟨2,0x9a9d954aa564aa16,0x110101002110,[.raw 2 0x35ddfd7 6 0x13602013402]⟩,⟨2,0x6ec4cc45dbb89d6,0x1001010101210,[.raw 2 0x1f77777 6 0x13c02013d02]⟩,⟨2,0x30094d4b3b8b8024,0x112101010001,[.raw 2 0x35dddfd 10 0x13d013b013706013c02]⟩,⟨2,0x181725b2f4db005a,0x1001010101012,[.raw 2 0x1f77777 8 0x13b020304013d02]⟩,⟨2,0xb889323a5c6e157c,0x110101010201,[.raw 2 0x35dddfd 6 0x13d02013c02]⟩,⟨2,0x1021cb7d094fe793a,0x1001010111002,[.raw 2 0x1f7757f 10 0x13402013d013b013606]⟩,⟨2,0xd36673fc24258ec0,0x1001210111000,[.raw 2 0x1f7757f 27 0xf380a350a340a2e0a220220041d061908182313013d013b013606]⟩,⟨2,0x18d2462800e5bfafa,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0xf5c1f6ec9adef5ca,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13a02013202]⟩,⟨2,0x2a458fe5dbac1926,0x201011000011,[.raw 2 0x3f75ff5 8 0x13902013a020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12783.length) := [(0xa6fdce982b72ead54,10,25),(0x21d86a082f17696ec,13,46),(0x1c8d5e14fe291a402,13,48),(0x1bb6b0a8e32b9fb84,13,56),(0x42cae71f41fc27536,13,57),(0x7589fc65b62a50964,13,59),(0x2bee226246b414c1e,14,53),(0x2dac7d672e9a38c84,14,58),(0x18b7406c239b8d4f6,15,46),(0x2c55fb1afd5c6fc10,15,48),(0x5254afabd2ba2983a,15,55),(0xa8445c35553b9330,16,61),(0x82c8a949cbfd2532,18,61),(0x224be6b6d4468a554,22,45),(0x61be5a4d24d52e1a,22,48),(0x1af120e773c25fe66,22,53),(0x1910c934826099f84,23,34),(0xe9e0c3d383d4c070,23,35),(0x1d499f90fad18a3a0,24,29),(0x32da73eb3545d5930,24,34),(0x16e074be344131458,24,35),(0x3746485da998054e,24,39),(0x4077ac7b8b3a5b68,24,50),(0x965ea7fc8559eb6e,24,51),(0x263050300c3ad7f6,24,54),(0x141c90e2741bf26f6,24,55),(0x43f9e8437ebf8569a,24,56),(0x37ba055f70740e67e,24,57),(0x907ea45056ae53896,24,59),(0x263608853ecbb580,25,29),(0x1bf4e87ed3785337c,25,34),(0x1fa5da391bb1e178a,25,46),(0x28b637f5a797e65f0,25,55),(0x50e70fbbd87715a74,26,46),(0x1bce18214db3efd66,26,53),(0x52bcc5612b14b39dc,26,58),(0x2b28b19a1871b9f04,26,59),(0x9dd687a83ed69e8,29,32),(0x29bddfca0b67a36c0,29,33),(0x80e4df7847ca62866,29,44),(0x33a86ee369f3d3e4c,29,46),(0x804a192b23ae28ce,29,52),(0x16a39b8480a0517d4,29,55),(0x42cf58682712d841c,29,57),(0x42b36bc7d21d2e680,31,34),(0x239240c18fca32c0,31,53),(0x1981e84bb65c6e8a4,32,32),(0x4127bd06a3aba041c,32,34),(0x5573c37740736601e,32,46),(0x63d3da7ad3111e07a,32,56),(0x3bb706b50b06ffe0,35,40),(0x42e8e5a40cd80e70,35,42),(0xa367faecc300a66,38,46),(0x705179dd67a41a2,38,53),(0x621959e783d3379,39,61),(0xbba8f5d62aa2e71,40,46),(0x382f78c680d0505c,40,48),(0x21db57811a6d6f5b,40,55),(0x6d498cecef910e35,40,61),(0x2e4ef18c2ece595,41,46),(0x507398116f4afe8,41,48),(0x1b55f76f43201705,42,61),(0x68e4880dcf0897526,43,43),(0x27a171583d3ae3233,43,59),(0x8bd2712920afa3a75,46,46),(0x77a14055f95c801ec,51,53),(0x93b79183dcb76982b,52,52),(0xefb3d8403110a732,52,55),(0x518cdc3c391077b01,53,53),(0x30b7f7bba3ae8af0a,53,55),(0x88aaffe292f63f7f1,55,57),(0x4caffd5faeb07257,56,61),(0xbe1a26ca2e6df58ce,58,58)]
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
theorem conclusion : AffineWireTree.Solves t12783 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12783

namespace W113Vega13.C00.N12785
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12785
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12785.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1f688642a747b4,0x110201010111,[.raw 2 0x35fddd5 8 0x13e022404013802]⟩,⟨2,0x6c784d687d68f4,0x1011012000011,[.raw 2 0x1d77ff5 27 0x12b020f3d053a0a390a33052e192c04210820041a021802172817]⟩,⟨2,0x1f2aefe6c4aec0,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013a02]⟩,⟨2,0x18bd1c01afeea4,0x1011021000011,[.raw 2 0x1d7dff5 10 0x12b0201350134012c06]⟩,⟨2,0x2f2ab67640f444,0x110101011120,[.raw 2 0x35ddd5f 8 0x136020404013b02]⟩,⟨2,0x36b0fd88988ec8,0x1001010200111,[.raw 2 0x1f77fd5 21 0x13102053d053b05340532052e0a240820021d0f11]⟩,⟨2,0x4d2abcd6abaac8,0x110101011102,[.raw 2 0x35ddd5f 17 0x13e013401330130012e012c020d013b02]⟩,⟨2,0x30741b471aeacc,0x112001010111,[.raw 2 0x35fddd5 6 0x13e02013802]⟩,⟨2,0x1991a19adf18a8,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13b02012a012901280127012614214620141a01af11]⟩,⟨2,0x87a2156c91f8c,0x1001010100021,[.raw 2 0x1f777fd 8 0x13b020136020404]⟩,⟨2,0x655010c2f539e4,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13a02013202]⟩,⟨2,0x4842cccc7b9318,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0x3c0f32ac35f778,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013602]⟩,⟨2,0x35ed960cf2b3e4,0x1001010101020,[.raw 2 0x1f7777f 8 0x13d02013e022404]⟩,⟨2,0x15bfc70a030ec0,0x1001210101000,[.raw 2 0x1f7777f 8 0x13802013e022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12785.length) := [(0x674cee6d197b268,4,56),(0x123532aa571b5a0,10,25),(0x4e49e5da61118,13,29),(0x5ff4daa864a53c,13,46),(0x776330bb9ad5c8,13,48),(0x19001f38ba84c8,13,52),(0xf314bcc40a7efc,13,57),(0x11c0c816dd13a0,14,14),(0x1061aaadc30c87c,14,59),(0x601232ce21fe0,15,29),(0x38a19d82f00dbc,15,48),(0x2d0c3431342b98,15,55),(0x1a4e44e304c254,16,24),(0x3ae33c2e06d730,17,61),(0x5d8cc9443e924,18,24),(0x2cba0167fc08d8,18,48),(0x1648b677d7a8e0,19,24),(0x1b65374ba89ac8,20,48),(0x28f1a2f86b9f6c,21,59),(0x7eaaf5e38efb90,22,45),(0x40ddfcc5de0b8,23,34),(0x1e420866888b2c,24,28),(0x6314a42250e7ec,24,29),(0x32ac30e769eb8,24,32),(0x5d35d128500a64,24,34),(0xb95fba825a3718,24,51),(0x10475bdb2f717ba,24,56),(0x137f581f44497ca,24,57),(0x8b3fccf13a5e56,24,59),(0x78774311145066,24,61),(0x4e2266fe3b9c40,25,29),(0x1063640c312b830,25,34),(0x85221047b84c74,25,46),(0x2735ad94393868,25,59),(0xd0cfac70f02acc,25,61),(0x1314b7d754567ce,26,46),(0x7585ec5f48f9d0,26,48),(0x599db008c9ae14,26,53),(0xa93c565fdc38b8,26,58),(0x108dcc235da80a8,26,59),(0x4a810f702de88,29,29),(0x28bda6126a3168,29,32),(0xa8c7fb65cf7e58,29,33),(0x2d4f82f0de7d8,29,40),(0x1290ba6e8f14900,29,44),(0xc1231eed550c8,29,46),(0x13e40c3079c9934,29,52),(0x1b1dd0081bd86f4,29,57),(0xb1088406526360,31,34),(0x7d3484b2bd9638,32,32),(0x1ab422f8b397214,32,56),(0x291e07eb591f20,32,61),(0x8a9433535aaf14,33,46),(0x110c24ab619f30,33,61),(0x26c8ab0687c8,38,48),(0xca4c8d43406c2,38,59),(0x23e7c8e35d1f2,39,48),(0x7f981a04cf054,39,61),(0x134ce909bb3e81,40,46),(0xc797e199ed658,40,48),(0xad7af95bfe86,41,48),(0x15edd2d564a3a,42,48),(0x156365e31f3cf2e,44,55),(0xde7e85091d5d4e,46,46),(0x6c012d5a9db9e5,46,52),(0x2e960eca7285826,51,53),(0x117c861cd1a6336,51,62),(0x2ba042fe6b42252,52,52),(0x2094e8ed4f29128,52,57),(0x256bd0d819352fc,53,53),(0xa6786fdd4133c4,53,55),(0x154fc6f9bfe6610,53,62),(0xf5bcf4baefd280,57,62),(0x3b296f942d941d4,58,58),(0x4aff587dcf7612,58,60),(0x2b440bae0e157ac,58,62),(0x10a163bb7a88a4,59,62)]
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
theorem conclusion : AffineWireTree.Solves t12785 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12785

namespace W113Vega13.C00.N12786
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12786
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12786.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x26eb32ba46943dd0a,0x1011012000011,[.raw 2 0x1d77ff5 19 0x12b02053e0539052c02210420021a02110f0f]⟩,⟨2,0x38ce31580dcb93544,0x1001010200111,[.raw 2 0x1f77fd5 29 0x1310202de3e02933d04290b2802de236e2102e820018c1d460d078413]⟩,⟨2,0x33e56459c8d35cb4e,0x111201010011,[.raw 2 0x357ddf5 24 0x12a01290128012701261421461d141a01af11013e020204]⟩,⟨2,0x3dedfedb40676b762,0x1000120111000,[.raw 2 0x1fdf57f 21 0x13e0204040539052d0220021d02180216020e0a0f]⟩,⟨2,0x206dff5a31c5d4354,0x110101011120,[.raw 2 0x35ddd5f 8 0x136020404013b02]⟩,⟨2,0x2b76d0456df86d0fc,0x1000210101100,[.raw 2 0x1ff775f 24 0x13e020204012a01290128012701261421461d141a01af11]⟩,⟨2,0xb1dbd5de21a33c,0x1000120101000,[.raw 2 0x1fdf77f 25 0x13e0205372d2d01260a230220101d0e1a0618020e020d2d15]⟩,⟨2,0x15083c688f58c2c20,0x1000120101100,[.raw 2 0x1fdf75f 25 0x13e0202040537053505340a2d0a23041d02190218020d0f13]⟩,⟨2,0x58a4121168b6b5bde,0x1001010100021,[.raw 2 0x1f777fd 8 0x13b020136020404]⟩,⟨2,0x152d55c845569b70e,0x100102111100,[.raw 2 0x37df55f 19 0x53e0539052c02210420021a02110f0f012b02]⟩,⟨2,0x1586e3e9a01cc6700,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0x31d177a69cc6a9b78,0x110101211000,[.raw 2 0x35ddd7f 29 0x2de3e02933d04290b2802de236e2102e820018c1d460d078413013102]⟩,⟨2,0x2bb825d5158e54ab4,0x111021000011,[.raw 2 0x357dff5 10 0x13202013e0204020206]⟩,⟨2,0x11b4b7db66cf629c6,0x111201000011,[.raw 2 0x357dff5 23 0xa3b0538053605330220061d020e0f0f013e0204020206]⟩,⟨2,0x1144b25897f8d894,0x111021010011,[.raw 2 0x357ddf5 25 0x537053505340a2d0a23041d02190218020d0f13013e020204]⟩,⟨2,0x19c1299a1a56931ac,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013602]⟩,⟨2,0x8c17b16d286bd3ac,0x110101002110,[.raw 2 0x35ddfd7 6 0x13602013402]⟩,⟨2,0xcf2c3e9a0f57f2c0,0x1001010201010,[.raw 2 0x1f77f77 10 0x13d02012c020a020006]⟩,⟨2,0x2aacf80b02f34cc,0x101021000011,[.raw 2 0x377dff5 12 0x13902013e020a0204020208]⟩,⟨2,0x125de65e17035faca,0x1201100111000,[.raw 2 0x1f5f57f 10 0x13b013a013706012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12786.length) := [(0x2b2cb06e5aac6ae,2,39),(0x3ad615854432a7c94,13,26),(0xbcf1ad0a9dfbd8752,13,46),(0xbf0f89c42d09183be,13,51),(0xb15d38252cbbd0d0,13,52),(0x7c0b2aea53dd60a04,13,57),(0x837918173b02dcf96,13,61),(0x3f1ea97035a090a5c,14,26),(0x2bdc82fba7f0aa740,14,33),(0x6bf119381cff708da,14,45),(0x3d1db2ef560f24e34,14,46),(0x2d19ac8dc0765e0e4,14,57),(0x3fd6eabe748ae12d0,14,61),(0x637d8a4bf9b41b6e2,15,45),(0xa924d7781453beae8,15,46),(0x49d0046f51ce4ffa8,15,51),(0xa3589669fda249786,15,62),(0x3411580860da48f30,17,29),(0x2d845000df4833098,17,55),(0x29cee0ec796d654d0,19,24),(0x47e0783e34d67004,20,24),(0x1e089cfd352c9dd4c,20,61),(0x37b622d9dd1269486,21,43),(0x279eb02ee573056ba,21,46),(0xc0371fee211d8bb8,22,25),(0x1b9b589378a69220e,22,48),(0x4d878abf5d6e5a48e,22,57),(0x50326b2e8d8e4f140,22,62),(0x1dbadde0904cc1a4,23,24),(0x39954174884d457bc,23,29),(0x426fdbe6322f7da8c,24,24),(0x17af23c7922746504,24,25),(0x168932305f03b63fc,24,32),(0xe7bb5eb25d76e082,24,44),(0x708e9cd605e4f3dc0,24,62),(0x36674d604c7f1644c,25,29),(0x1839ead19ac1b929c,26,26),(0x54f5701c7839809f2,26,47),(0x276c2db42070624d4,26,52),(0x99ddfc7e846532d2,26,57),(0xcb562bb880af093d6,26,58),(0xc96bb20e5a9e377a,26,59),(0x31050c79c2b0a00b2,26,61),(0x18cd5752742db3606,27,55),(0xfcfe9a046460bfe8,28,29),(0x3292bd83d3434415c,28,55),(0x37f6080fc1a85ce0e,29,47),(0x686c0b40ec4da759e,29,57),(0x576fdcd5c3dcbd280,29,61),(0x5be73afdaaf166b8,31,55),(0x2e7353b5332b307a,32,38),(0x46f2076dc357ff96a,32,55),(0x7a69594799be4fa2e,32,62),(0x35581ebaaffc81c0,33,46),(0x7b45f1a10cae3115a,33,53),(0x137d554bc77caa5fa8,33,55),(0xd467964ce4631d940,33,58),(0x2c341990e1e53ea78,35,38),(0xb7086cd1c860f4e4,35,39),(0xad124d2343f1e78a,35,41),(0x183493642bd366d42,35,42),(0x1dbd9658565306496,38,62),(0x651e9468e090c30e,39,60),(0x18cdb692aae100c1,40,51),(0x5c44058b2641e3f92,43,43),(0xf07a4a71263034d00,44,55),(0x21c834e3cc9a3e5cb,46,46),(0x62bed4ef777f2a62,47,48),(0xa46eb3c6c8101aed5,48,48),(0x44e99b2a0d7797edc,48,51),(0x11bda19ad5b8210018,52,52),(0x258ac43c8277c549f,53,53)]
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
theorem conclusion : AffineWireTree.Solves t12786 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12786

namespace W113Vega13.C00.N12788
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12788
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12788.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,80551,0x110101002110,[.raw 2 0x35ddfd7 6 0x13602013402]⟩,⟨2,49274,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b022404013202]⟩,⟨2,0x27641,0x1001020111100,[.raw 2 0x1f7f55f 31 0x13b027d3a7d3919351933192e642d0229032803c22432221e1d1e1002de19]⟩,⟨2,0x253b5,0x11012000011,[.raw 2 0x3d77ff5 31 0x13a020a391e381e362833412e642c2823201a06190212041106106e0c7d1b]⟩,⟨2,35205,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x18eea,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013602]⟩,⟨2,0x1a8ef,0x1100120111100,[.raw 2 0x17df55f 10 0x13b0224020b06013a02]⟩,⟨2,48430,0x1120100111100,[.raw 2 0x17df55f 10 0x12e0222020206013a02]⟩,⟨2,0x2a7b1,0x110101211000,[.raw 2 0x35ddd7f 21 0x53a053905380a2e14220221062002190f11013102]⟩,⟨2,63237,0x1001010200111,[.raw 2 0x1f77fd5 21 0x13102053a053905380a2e14220221062002190f11]⟩,⟨2,24553,0x1001012110001,[.raw 2 0x1f775fd 10 0x134012c012b06013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12788.length) := [(10398,0,0),(22154,0,1),(22452,0,2),(21539,0,3),(21318,0,4),(23243,0,5),(23229,0,6),(22283,0,7),(22124,0,8),(22048,0,9),(23576,0,10),(21553,0,11),(21772,0,12),(11148,1,1),(22322,1,2),(22221,1,3),(22170,1,4),(22383,1,5),(22391,1,6),(22287,1,7),(22269,1,8),(22273,1,9),(22426,1,10),(22215,1,11),(22226,1,12),(0x690e5,1,54),(0x98709,1,56),(11142,2,2),(22375,2,3),(22364,2,4),(22204,2,5),(22210,2,6),(22295,2,7),(22331,2,8),(22297,2,9),(22172,2,10),(22383,2,11),(22364,2,12),(0x3c919,2,36),(10959,3,3),(21865,3,4),(22769,3,5),(22775,3,6),(22278,3,7),(22244,3,8),(22154,3,9),(22947,3,10),(21956,3,11),(22045,3,12),(10887,4,4),(22940,4,5),(22862,4,6),(22241,4,7),(22234,4,8),(22128,4,9),(23072,4,10),(21847,4,11),(22038,4,12),(0xa9441,4,54),(0xe5bf0,4,56),(10871,5,5),(21689,5,6),(22342,5,7),(22398,5,8),(22485,5,9),(21470,5,10),(22723,5,11),(22673,5,12),(10860,6,6),(22316,6,7),(22390,6,8),(22447,6,9),(21512,6,10),(22763,6,11),(22627,6,12),(11154,7,7),(22277,7,8),(22309,7,9),(22315,7,10),(22264,7,11),(22263,7,12),(11161,8,8),(22253,8,9),(22424,8,10),(22244,8,11),(22231,8,12),(11137,9,9),(22522,9,10),(22146,9,11),(22209,9,12),(10610,10,10),(22927,10,11),(22744,10,12),(0xbd733,10,46),(0x972ed,10,57),(10996,11,11),(22035,11,12),(11062,12,12),(0x9bb4d,14,36),(0x2c0a2,14,57),(0x20c61,15,34),(0x1b172,15,46),(72355,17,36),(0x506e8,17,46),(0x28529,20,36),(4700,20,46),(0x8cc53,22,36),(25012,22,46),(0xa2715,24,34),(0x393f3,24,44),(0x1e559,24,46),(0xc6925,24,47),(0x558f8,24,57),(0x8e995,26,34),(0x4f1ec,26,46),(60952,26,47),(22533,26,54),(0x7a373,28,46),(0xf4cae,29,35),(0x6a83f,29,36),(0x3dd03,29,44),(0x598f6,29,47),(95525,29,48),(69602,29,56),(0xf4364,29,57),(0x12c442,31,34),(0x469c7,32,34),(7439,32,36),(0x449f5,32,46),(50388,33,34),(0x583f1,33,46),(0x14cfa9,34,44),(0x11f0c7,34,47),(0x144a7e,34,52),(0x5870c,34,53),(0x28b231,34,55),(0xe9900,34,59),(0x130dc2,35,49),(0x9292b,36,51),(45844,36,54),(0x8bc85,36,55),(0x5db8e,43,56),(0xb074a,44,44),(0x104e11,44,47),(0x1a4143,44,54),(0xb3ac1,44,56),(0x37f84,44,58),(0xca385,45,54),(0x88b4d,45,56),(0x241cb,46,46),(0x68311,46,47),(0xc1e8c,46,55),(47866,47,47),(0x12e108,47,49),(0x7c6ba,48,49),(0x76a7c,48,51),(42726,49,54),(0x5bb20,49,59),(0x207e0,51,53),(0x9a040,51,57),(0xe5eba,51,58),(0x983bc,53,54),(0xda9ae,53,56),(0x19335,53,57),(88700,54,59),(0x1602fb,56,58),(83880,57,58),(0x15d5fd,57,59),(0x64b0b,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2d540,![1,-4,-1,0,-2,0,0,2,0,0,0,1,-1]),(1141,![40,4,-4,20,25,-25,-25,1,4,7,-34,19,14])]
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
theorem conclusion : AffineWireTree.Solves t12788 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12788

namespace W113Vega13.C00.N12789
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12789
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12789.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xf53c5fd0a03ad7140ca,0x110201010011,[.raw 2 0x35fddf5 21 0x13b0204040f38053605330a3102200618020e190f]⟩,⟨2,0x59eb2aa30eeca2bde368,0x110201000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0xb77bdfbf9e28efcd7e,0x11021000011,[.raw 2 0x3d7dff5 12 0x13a0201350134012c020c08]⟩,⟨2,0x331728881781881c3b7e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1ed6a783eec495a0e710,0x110101000012,[.raw 2 0x35ddff7 8 0x13b020134020204]⟩,⟨2,0xfcf1a257abffc94dad2,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0xedb944b6943051afbf0,0x21011000011,[.raw 2 0x3f75ff5 10 0x13a02012e0222020206]⟩,⟨2,0x11c20a9adcb7af1ed14,0x1001010111102,[.raw 2 0x1f7755f 8 0x134020204013b02]⟩,⟨2,0x1b2f1ecfd6b268006014,0x1001210101100,[.raw 2 0x1f7775f 21 0xf38053605330a3102200618020e190f013b020404]⟩,⟨2,0x195daef06c49c18ac09c,0x1001010111002,[.raw 2 0x1f7757f 8 0x13402013b020204]⟩,⟨2,0xa0304f329d36821a0b6,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x22a7de7c8ab83683a952,0x110101211000,[.raw 2 0x35ddd7f 25 0x53b0238033703350334032e04230422042002190b15013102]⟩,⟨2,0x9bf601a32add1d132ca,0x1100120111100,[.raw 2 0x17df55f 12 0x1350134012c020c08013a02]⟩,⟨2,0x18c6c9b0cd9636b40b06,0x1120100111100,[.raw 2 0x17df55f 10 0x12e0222020206013a02]⟩,⟨2,0x1bcf46688a18b4240be0,0x1001010200111,[.raw 2 0x1f77fd5 25 0x13102053b0238033703350334032e04230422042002190b15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12789.length) := [(0xcaa496810cd00dc91b4,11,26),(0x6285e01c7657b9add894,13,46),(0x57e1cbc57f94d7e23036,13,51),(0x18ad9f1f3fa3657cd338,13,54),(0xceaabd593f0fe1bd5d6,13,57),(0x44730545fb76668be20,14,14),(0x1d6713542cd5b7b2b258,14,16),(0x3669090b7774e4d54788,14,24),(0x3e4c2157e6f37d5ce738,14,25),(0x4adac52528ed0010d440,14,36),(0x3ef881bda92b7d8d3d30,14,45),(0x53173ee05b17f554a8a2,14,57),(0x26624041eeb6a094797e,15,51),(0x42cf1a72152f5c2cfa80,15,53),(0x1168c40af1fe789b4d74,15,54),(0x449e066339fcd5ed5a64,15,55),(0x1b8ba0fc72bd12e5c726,15,56),(0x2755c274d4c66b92ba02,15,57),(0x109a002198594b8e7c10,17,24),(0x249d072bc845939de3a2,17,44),(0x347b39b2f61c17c4f3a4,19,46),(0x24e21074c5f913ca644,20,35),(0x82aaab3ba4e923c8cfd8,22,45),(0x7543d5eaaff459898466,22,46),(0x1cff5f900d438afc4a04,22,53),(0x213c8b68c38f89aa2d5e,22,57),(0x77b266a0a4c50b14818c,23,34),(0x3e895ac21bdb859b4888,23,35),(0x5b6e1ba2c1638adf62e,24,38),(0x18f8b37b1deeb3b2728a,24,44),(0x243351cd6bb95685fd62,24,56),(0x1502a4b8b52da5a6d570,25,29),(0x18f949da97911d1f0dd4,25,51),(0x3506deda8cc401f938cc,26,26),(0xf60445026ba0df0b7420,26,34),(0x14029eb65a55daefade68,26,35),(0x114925f3c5db54e97d0f2,26,46),(0x8830e77c4c790c2fb7e8,26,57),(0x36453c40d0e473cc4f18,29,44),(0x951395ef5c4af221563e,29,57),(0x4125be4ba9939ebb34b4,29,59),(0x1a3bcba3f7d5e7040748,30,34),(0x276b347e095123d98e34,31,34),(0xf0c632a0d1b28cccb14,31,35),(0xd6cf823a958140ab486,31,51),(0x494541dc5ba49b330898,32,32),(0x25b5a134a2b6cd02b66,32,54),(0x28fba30b219f1424e134,32,55),(0x43ca829ece51953a2ca,32,58),(0x11f3802e1a12bb2506cb4,33,35),(0x6eae5774de532f82e3c2,33,46),(0x229429cb4df1f35212e4,33,54),(0x1ba3d8aa1b273cae5338,33,57),(0x1159490a04126bc605fea,33,59),(0x5313208ac4b549b08f6,34,40),(0xaa80cf7c734719195e4,34,41),(0x77aeeb0e85a82acee54,35,39),(0x1b59a60bdbddd10d2a90,35,41),(0xd4db739885f7b484932,38,46),(0x1057f748af0273127f15,38,56),(0x1608d20c29ff60a9dbd,39,44),(0x5f549bd2fc38bbfb65a,40,46),(0x120253e610d5349c5f5,40,53),(0x27be21ee3e88dc0c393,40,55),(0x1506200617150dca0ec,40,58),(0x5ffd8801efb76610136,41,46),(0x4d41fa1a4493cf8dd24,42,58),(0x6a48134199a8a66992b4,44,55),(0x72494a569dbf4784da77,45,51),(0x4854ddadc01b060efba,45,53),(0x53714ab9b78eee19a89,48,51),(0x2df8437f4e351053f873,48,59),(0x3c947f27d8d81a2785c4,50,53),(0x1c23a3177a4d223454ed,52,52),(0x117371a367e128c32ff34,55,57),(0x152cf28a31211a00ab26d,56,58),(0x7166fbdfedb5a5d5b333,58,58)]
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
theorem conclusion : AffineWireTree.Solves t12789 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12789

namespace W113Vega13.C00.N12793
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12793
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12793.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x47c16,0x110101000112,[.raw 2 0x35ddfd7 10 0x1390136013106013402]⟩,⟨2,69458,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,42007,0x110101002110,[.raw 2 0x35ddfd7 6 0x13602013402]⟩,⟨2,0x39d15,0x110010001112,[.raw 2 0x35f7f57 10 0x13a02012f012c012b06]⟩,⟨2,0x19317,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x3acd6,0x110101010002,[.raw 2 0x35dddff 8 0x139020131020304]⟩,⟨2,1238,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013902]⟩,⟨2,12522,0x100120111100,[.raw 2 0x37df55f 10 0x1350134012c06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12793.length) := [(29794,0,0),(59910,0,1),(59876,0,2),(59737,0,3),(60126,0,4),(60173,0,5),(60065,0,6),(59901,0,7),(60148,0,8),(59859,0,9),(59813,0,10),(59989,0,11),(60130,0,12),(29873,1,1),(60092,1,2),(60499,1,3),(60066,1,4),(59753,1,5),(59571,1,6),(60109,1,7),(59790,1,8),(60043,1,9),(60023,1,10),(60159,1,11),(60010,1,12),(29985,2,2),(59823,2,3),(60030,2,4),(59989,2,5),(60013,2,6),(59857,2,7),(59988,2,8),(59949,2,9),(59853,2,10),(60045,2,11),(60044,2,12),(29537,3,3),(59991,3,4),(60227,3,5),(60534,3,6),(59576,3,7),(60222,3,8),(59902,3,9),(59668,3,10),(59972,3,11),(60187,3,12),(0x8a46e1,3,35),(30020,4,4),(59868,4,5),(59865,4,6),(59921,4,7),(59787,4,8),(60011,4,9),(59919,4,10),(60045,4,11),(59950,4,12),(29946,5,5),(59816,5,6),(60066,5,7),(59892,5,8),(59945,5,9),(60108,5,10),(59834,5,11),(59740,5,12),(29828,6,6),(60214,6,7),(59861,6,8),(59964,6,9),(60198,6,10),(59890,6,11),(59751,6,12),(29928,7,7),(60107,7,8),(59912,7,9),(59896,7,10),(59876,7,11),(60003,7,12),(29948,8,8),(59984,8,9),(60145,8,10),(59849,8,11),(59779,8,12),(29992,9,9),(59890,9,10),(60042,9,11),(60067,9,12),(0x120b8b,9,54),(29953,10,10),(59876,10,11),(60013,10,12),(30066,11,11),(60087,11,12),(0x39994,11,22),(29970,12,12),(0x4e065,14,47),(0x2de4e,14,49),(0xa93ba,14,54),(21520,14,58),(0x35527,17,59),(0x3cada,18,24),(0x518ec,18,43),(0x5498c,18,55),(0x7ed0d,18,56),(53639,18,57),(0xb18da,19,35),(21966,19,43),(0x43715,19,57),(0xae068,20,35),(0x1d593,20,59),(41640,21,35),(0xdf9a7,21,59),(0x3d000,24,50),(0xe1a7f,24,54),(0x11abc1,24,59),(0x26bb0,25,35),(0x43087,25,43),(0x7df61,25,55),(0x4fcd7,25,57),(0x172d5e,26,35),(97708,27,35),(55043,27,59),(50332,29,44),(0x3c2cc,29,51),(0x6e86e,29,59),(58645,31,35),(0x92ed5,33,59),(0x311c5,34,43),(0x255c00,34,44),(0x298770,34,51),(33702,35,39),(0xc10cb,35,49),(0x89cbe,35,50),(0x1383cd,35,54),(0x1230f8,36,43),(0x11138d,36,46),(0xcc83b,36,55),(0x306cb,36,57),(32588,39,46),(36107,39,55),(5524,39,56),(84578,39,57),(1330,42,59),(0x38592,43,43),(0xc2eda,43,50),(0xe0f44,44,47),(0x1c5c50,44,54),(0xa0b04,44,57),(0x3bdfa,46,47),(0xaed75,46,48),(0x363ee,46,49),(0x67dc4,46,50),(0x65a26,46,51),(0x4eecd,46,52),(30601,46,58),(76127,47,50),(0xb3d11,47,55),(0x7284e,47,57),(0x54143,49,59),(0x4caef,50,56),(0x40be7,50,57),(0x132300,51,54),(0x5647d,51,59),(0x8e90c,54,54),(0xb3c28,54,55),(0x72659,54,56),(0x146f72,54,58),(0x89b5a,54,59),(0x7ed08,56,58),(0x7bf02,56,59),(0xcc35d,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1045,![3,-32,-15,-6,-26,22,21,14,22,-16,20,-40,-28]),(3664,![12,-21,8,40,-3,-13,-25,15,-13,4,13,1,-11]),(0x23d85,![0,1,0,0,-4,1,-1,0,1,2,1,0,3]),(43,![40,19,1,-13,-9,-14,6,-6,-14,4,6,-6,-16])]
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
theorem conclusion : AffineWireTree.Solves t12793 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12793

namespace W113Vega13.C00.N12795
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12795
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12795.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x12d485092ddfdec69f3456,0x111021000011,[.raw 2 0x357dff5 23 0x132020a3c053b05390530052c14240a23021908181413]⟩,⟨2,0xf0a724ae8f048f3fd40ac,0x110101000112,[.raw 2 0x35ddfd7 10 0x1390136013106013402]⟩,⟨2,0x15b2b25289d1307f133228,0x110101020001,[.raw 2 0x35ddffd 19 0x13902053c05360a23021d021a021904180a0f]⟩,⟨2,0x372eb0d193153e1e967ac,0x1000120111100,[.raw 2 0x1fdf55f 23 0xa3c053b05390530052c14240a23021908181413013202]⟩,⟨2,0x6a5405a9b787ae7508cf4,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13c012f012c06013202]⟩,⟨2,0xc18075e308f987a8677b0,0x2100100111100,[.raw 2 0x37df55f 10 0x13c012f012c06012b02]⟩,⟨2,0x1d54a2b7602cbff3b85790,0x120101010001,[.raw 2 0x37dddfd 21 0x13902053c0536052b1423021d0418021602140f11]⟩,⟨2,0xcb35f3d76f60be71a83aa,0x1001010101112,[.raw 2 0x1f77757 10 0x13b0135013106013902]⟩,⟨2,0x166e33b9c9c809e3e787a,0x1021010101110,[.raw 2 0x1f77757 21 0x53c0536052b1423021d0418021602140f11013902]⟩,⟨2,0xd2359965f104e617208ee,0x110102001110,[.raw 2 0x35dff57 10 0x136020134012c012b06]⟩,⟨2,0x766c4937574fca7b8a7f4,0x1001020111001,[.raw 2 0x1f7f57d 10 0x134020135012c012b06]⟩,⟨2,0x436a502c284f54f1df69e,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013602]⟩,⟨2,0xf8b73c84acc67b0fac102,0x1001010111002,[.raw 2 0x1f7757f 10 0x1340201390136013106]⟩,⟨2,0x9ccf3f50cac97c6df6482,0x110010001112,[.raw 2 0x35f7f57 10 0x13a02012f012c012b06]⟩,⟨2,0x923a922cb7012bcbd80fa,0x110101002110,[.raw 2 0x35ddfd7 6 0x13602013402]⟩,⟨2,0xb36b3c68ec578e9a95456,0x2110010001110,[.raw 2 0x35f7f57 10 0x13c02012f012c012b06]⟩,⟨2,0xb559391a5ebf70939c32c,0x1210010001110,[.raw 2 0x1df7f57 10 0x13c020132012f012c06]⟩,⟨2,0x43303ad1e139d9f2fba5e,0x110101211000,[.raw 2 0x35ddd7f 10 0x1370224022306013102]⟩,⟨2,0x34b56d8a857ba45a004e,0x110210001110,[.raw 2 0x35f7f57 10 0x13502012f012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12795.length) := [(0x140ddcb7ce748fbb58de66,14,49),(0xe22e519432ab8379ae2f0,14,54),(0x129b77181a976552e6fcde,14,58),(0x1433109a63b3fabd164dc6,14,60),(0x997b25fa3d75d1ce9cc74,16,35),(0x189ba8e26aaa795e577a0c,16,60),(0x64116d51f9c8fa3ff87c4,17,60),(0x114e53276456cb9ae1943c,18,24),(0x196719710e9326621b4da8,18,29),(0x976d48da3387d37450280c,18,35),(0x4fc047dccb361fe06f7c6,18,55),(0x2241cce8bdf5d0ba54c24a,18,59),(0x7576c7fea983297c34d46c,18,60),(0x565378516e0ad383d1840,19,24),(0x15d64c1e66e1fa76ee04dc,19,29),(0x232f266355c6bf5e8585a2,19,44),(0x21671e3ff210c42d2fe9ca,19,56),(0x1077610d0f3f6c88a50030,19,60),(0xd7822beae2d412dba3546,20,44),(0xa99a45b1d482ac7a1b40e,20,57),(0x34e5d2fdb41b9fbc71e3fc,22,35),(0x247d7772b4e6e12690c69c,22,36),(0x15213dcd6f53458073bb5c,22,50),(0x3631aa9825dcedc162d732,22,58),(0x2882cdc4809eb9096a9824,23,57),(0x1aa902dd234dbd5e50cc44,24,36),(0x9126331b96e1b8714aa94,24,39),(0x6363f581eda13644625596,24,47),(0x3bfd18bd43ffca965278e,25,47),(0x2d8aea0c7c85e756dbf2ce,25,59),(0x43b0b55c0aba6a533fb8de,26,44),(0x53b7b863f376fcdacdaec,27,29),(0x1cff92bbe06c824cfb663a,29,43),(0x8f226b7a40b2a2a77dda46,29,44),(0x2a5bb13d489bd2eba8ab12,29,57),(0xc0ae24468198e11813c5c,30,35),(0x72da35809cdce4d1830e4,31,35),(0x519beab5c3027f16736bd8,32,36),(0x20a7a3cdcdf56d8241a78e,32,51),(0xda74bdafaf1ece6bdc202,32,58),(0x2c0012f7327729e9f594a,33,57),(0x7dc1a675c378b96c130692,33,60),(0xa39d6ccc6b392d2dd0228,34,38),(0x118adb43bf1ecf77a407dc,35,39),(0x940053ca0000b36e92b2a,35,40),(0x183fc0ca802b81352256a8,36,38),(0xbe5f42a6af778b5e5a22,38,47),(0x258c9e1564584578eff3f,38,50),(0x5d46539dfbe59cbcb6bc,38,51),(0x606e11ece36bac68e523,38,53),(0x2e18d34ece390c29f120b,38,54),(0x3a1bfcc15ee624fb87d32,38,58),(0x9dfc9a3ebc1bc1b0458cb,39,43),(0x76891421715e10ebbbe5a,39,44),(0x52505985286893758ceb,39,50),(0x4e42d7753a71a76d5abf5,39,54),(0xa17a328b134732d48db5,39,55),(0x186a239b215ba3596db0,40,55),(0x3d6e79a14ce2a3a76090b,40,59),(0x67e57869e1c21e6327ec8,41,43),(0x9e05c33cfbc47eee1b1d,42,43),(0x18bc19ae4de4884af81a4,42,49),(0xbfcc6feafbd7bd054aa17,42,54),(0x1b59b0c5d41f200a23356,42,60),(0x4c2070451ea3ab84b8b9c4,43,43),(0x14c262b89d5f8afcdbd56e,43,48),(0x1842392a30ec76b8ce1a62,44,47),(0x20225e92f1bed6e6a3d9d6,44,54),(0x16ef03f4c866839e96efbb,47,57),(0x7951de27d0bf89074070f3,49,49),(0x82866ecc1ba2e60d6de02f,50,55),(0x6d442faccb2b966b366a29,51,55),(0x27d743b0f70abc1a9c2c66,58,60)]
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
theorem conclusion : AffineWireTree.Solves t12795 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12795

namespace W113Vega13.C00.N12797
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12797
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12797.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x19b82d481e5cea28,0x11012000011,[.raw 2 0x3d77ff5 27 0x13d020a3b0a3a05360a310f2e0f2c0a2402190218041102101917]⟩,⟨2,0x117bfc09c21895d8,0x21011000011,[.raw 2 0x3f75ff5 25 0x13d020a38053605330531192e052c322206180216020e1915]⟩,⟨2,0x19978738dfc4c2ec,0x110101010002,[.raw 2 0x35dddff 8 0x139020131020304]⟩,⟨2,0xe3fbf2e5db8e0a0,0x110101000112,[.raw 2 0x35ddfd7 10 0x1390136013106013402]⟩,⟨2,0x1d827d6f994fef86,0x110010001112,[.raw 2 0x35f7f57 10 0x13a02013c0131012e06]⟩,⟨2,0x7a39d337e7fe56,0x1110010001112,[.raw 2 0x15f7f57 10 0x13a0131012e06013c02]⟩,⟨2,0xe1a65fb44de7a5c,0x1100120111100,[.raw 2 0x17df55f 25 0xa3a053405310a2e0a2c0a24021906180210140b1415013d02]⟩,⟨2,0x641730c5a3c4718,0x1120100111100,[.raw 2 0x17df55f 25 0xa38053605330531192e052c322206180216020e1915013d02]⟩,⟨2,0x51f699f74a16bda,0x110101002110,[.raw 2 0x35ddfd7 6 0x13602013402]⟩,⟨2,0x1c5498af01fa1e4,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12797.length) := [(0x30a978a1d29ee5c58,10,36),(0x143b2d29bcb82524,11,24),(0x5dd1ae1f95d36f20,11,29),(0x1b68e8e1463c163c,11,47),(0x3e070986c4a82804,11,54),(0x2476cb4e85c3f0fc,13,49),(0xa608f31c47bb6b0,14,36),(0x5ffa4466bcd8d26,14,47),(0x188dd88561a6e11c,14,49),(0x62cabd697d897d5e,14,54),(0x1212296faaa6ce78,16,35),(0x53e238057b32dab8,16,46),(0x1363cc738644ad94,16,49),(0x3992d4588f531532,16,56),(0x8bbc749d0ee7596,17,54),(0x170bed1378a5622,17,58),(0x6c92681414142cc,18,24),(0x1797f5870374c840,18,29),(0x51bad390006e5bc,18,55),(0x12d6e5af6aa752d8,19,24),(0xd93c439560c334e,19,46),(0x4241945257797a72,19,56),(0x54724e2b0b10a5a4,20,36),(0x6801befb846326,20,44),(0x45a794015444f8dc,22,35),(0x2b812a4934282d6,22,46),(0x46208c900f190630,22,58),(0x31f2ad78899ef844,23,34),(0x997beb66abff28c,24,25),(0x13bd39ed086cbec,24,39),(0x143e84aa4e8337b6,24,50),(0x65e639eef9292520,24,53),(0x1898fffe64d026e0,24,58),(0x17aaf9cc8c684e00,25,29),(0x2a68c201aca2a924,25,34),(0xdf7753dfd014a2c,25,46),(0x6ecd6b7942afb1e,25,56),(0x5a6329dd954ed70c,26,35),(0xcf3ca4432135754,26,58),(0x1e5a881ddbd279fa,29,44),(0x755adcb1d26f0a0,30,46),(0x2a5eba7611acfa10,31,34),(0x1213a8c84b6e8fd4,32,46),(0x23913b566071ac838,34,36),(0x1145f0020b08716e,34,39),(0x12f111dba4524a5f0,34,44),(0x3897ff0abaeb5c64,34,51),(0x7edf7b8707b4ca4,34,59),(0x32859df96e1ccd76,35,46),(0x12c55deeefe228a9a,35,49),(0xae9caa86984b16fc,35,59),(0x4b9cbcd97be3ae3c,36,56),(0xf55ffd32eacb14a0,36,57),(0xabea47fd28f0e3a4,36,61),(0x55c4d040213834b,39,47),(0x88242ac0d5b5c3,39,49),(0x7c65ee64fa949b4,39,54),(0x23d9faa45f37c39,39,56),(0x5abae2bd1b8739,39,57),(0xc65538dc44ea34c,39,61),(0x1226eac50ebc756d,43,44),(0x5cda22384d00c231,44,47),(0x142ac572553501661,44,54),(0x65f9982befa8d46,44,57),(0x2c1ab5a823ec74e,46,47),(0x37330e823be1574f,46,54),(0xd10c98f577986276,46,59),(0x167565621dc64e0c,46,60),(0x47862c42b66b2b26,47,50),(0x304c60efbc410fee,47,53),(0x119a258d9f33cae,51,51),(0x1506cf8a8d5d7e76,53,54),(0x75573903c5c8f919,53,56),(0x1023d103b1c7d7ce,54,54),(0x7155f4e087e612e2,54,58),(0xd09309b207187d6b,55,58),(0x3993797a73d13bd7,56,58),(0x1691475cb91a1571,57,57),(0x2e4a0685260404c8,57,61),(0x7d4335b80528229d,58,58),(0x1904dda58c9fdfd5,58,59),(0xc374e9e7606466ca,61,61)]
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
theorem conclusion : AffineWireTree.Solves t12797 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12797

namespace W113Vega13.C00.N12798
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12798
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12798.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xcaf1139,0x110101010002,[.raw 2 0x35dddff 8 0x139020131020304]⟩,⟨2,0x5ad3fa7,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013d02]⟩,⟨2,0xfb6268e,0x2100100111100,[.raw 2 0x37df55f 6 0x13d02012b02]⟩,⟨2,0x30226f4,0x1001010111002,[.raw 2 0x1f7757f 10 0x1340201390136013106]⟩,⟨2,0x245ece3,0x110101002110,[.raw 2 0x35ddfd7 6 0x13602013402]⟩,⟨2,0x7e6168b,0x110101000112,[.raw 2 0x35ddfd7 10 0x1390136013106013402]⟩,⟨2,0x8ddfb93,0x110010001112,[.raw 2 0x35f7f57 10 0x13a02013c0131012e06]⟩,⟨2,0x2c79caf,0x110210001110,[.raw 2 0x35f7f57 10 0x13502013c0131012e06]⟩,⟨2,0xb48fee,0x110120001110,[.raw 2 0x35dff57 10 0x135020134012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12798.length) := [(0x99ca8,0,0),(0x1335b7,0,1),(0x1334b8,0,2),(0x133379,0,3),(0x1331ae,0,4),(0x1334a8,0,5),(0x13341e,0,6),(0x1334f4,0,7),(0x133102,0,8),(0x1338d3,0,9),(0x1335c9,0,10),(0x133423,0,11),(0x13337f,0,12),(0x999ca,1,1),(0x1331cd,1,2),(0x133318,1,3),(0x133249,1,4),(0x133415,1,5),(0x133511,1,6),(0x133527,1,7),(0x133805,1,8),(0x1336ee,1,9),(0x13374c,1,10),(0x1333dc,1,11),(0x133272,1,12),(0xdc2ee02,1,35),(0x99a5d,2,2),(0x133715,2,3),(0x1332e2,2,4),(0x133549,2,5),(0x1334c2,2,6),(0x13345a,2,7),(0x1335b8,2,8),(0x13326e,2,9),(0x133685,2,10),(0x1334db,2,11),(0x133455,2,12),(0x99b87,3,3),(0x13380f,3,4),(0x133428,3,5),(0x133403,3,6),(0x133251,3,7),(0x133369,3,8),(0x133385,3,9),(0x1331b4,3,10),(0x133780,3,11),(0x133638,3,12),(0x999b9,4,4),(0x1336f7,4,5),(0x13369d,4,6),(0x1335f8,4,7),(0x133459,4,8),(0x1333dc,4,9),(0x13368d,4,10),(0x13326d,4,11),(0x13343b,4,12),(0x99997,5,5),(0x133355,5,6),(0x13330b,5,7),(0x1336b2,5,8),(0x1333a9,5,9),(0x1333af,5,10),(0x1337d7,5,11),(0x13338a,5,12),(0x99a12,6,6),(0x1333cf,6,7),(0x13363e,6,8),(0x133478,6,9),(0x1333bc,6,10),(0x133662,6,11),(0x133408,6,12),(0x999c9,7,7),(0x1337c9,7,8),(0x133562,7,9),(0x1333d9,7,10),(0x133591,7,11),(0x13348b,7,12),(0x99a5f,8,8),(0x13304b,8,9),(0x133330,8,10),(0x132f56,8,11),(0x133972,8,12),(0x99c5a,9,9),(0x133668,9,10),(0x133574,9,11),(0x1330fd,9,12),(0x998a8,10,10),(0x133532,10,11),(0x1336cc,10,12),(0x9994f,11,11),(0x13363e,11,12),(0xe46341b,11,54),(0x99917,12,12),(0xa7f64e,13,54),(0x168ab6f,14,47),(0x46698ba0,14,54),(0x3c99ab0,18,46),(0x9d67c92,18,55),(0x62c666b,18,56),(0x2e77e80,18,57),(0x105e4dc4,19,57),(0x3bfb431f,24,34),(0x2d36e7e3,24,36),(0x1992408,24,39),(0x7565b91,24,47),(0x3752cf2c,24,50),(0x4af5a66,24,54),(0x199103b4,24,58),(0x18a3e81b,25,34),(0x1b67c039,25,35),(0x295d32,29,39),(0x18cea210,34,35),(0x433abc4,34,36),(0x2d16a9e,34,39),(0x93c8feae,34,44),(0x7b99d19b,34,45),(0x693c0e4b,34,49),(0xa7544b1b,34,54),(0x1fef02fe,34,58),(0x7e19b9fb,34,61),(0x288f30e0,35,36),(0x162f53aeb,35,43),(0x1275675fd,35,47),(0x94afe5ab,35,54),(0xa6378f3c,35,58),(0x1b3fe96c,36,46),(0x19803603,36,53),(0xc5b5096e,36,55),(0x9b7041e2,36,56),(0x45faba37,36,57),(0xe21cab,39,48),(0x1c7e529,39,55),(0x2c5934b,39,56),(0xff52ea,39,57),(0x2aad3277,43,43),(0xaf494ea,43,48),(0x2e941a54,43,58),(0x17d9ca3,44,46),(0xfc549a7,44,47),(0x69ab75c8,44,54),(0x41253387,46,47),(0x2a83df07,46,49),(0x150e3409,46,53),(0x19ca508c,46,54),(0x6dbfd9b,46,60),(0x379a5761,47,53),(0x123169c2,47,55),(0xaba412b,47,56),(0x27b62600,47,57),(0x1001794f,50,55),(0x5f264d0e,50,56),(0x465537c,51,53),(0x6e6d4ee5,53,54),(0x223311c4,53,57),(0x54252aaa,53,58),(0x349b60f7,53,59),(0x3e4bfec,54,61),(0x82083c7,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xa9890,![20,12,40,-23,16,-24,-24,-29,11,7,-33,27,19]),(0x4c403,![29,-20,25,40,-25,-23,-23,18,-15,-15,14,-13,22]),(0x6c1eba3,![2,2,0,-4,-3,-1,-1,2,3,0,1,-3,0]),(0x798e7,![18,21,-2,-40,-32,-7,-7,17,34,0,14,-27,2]),(0x4f1ac69,![4,1,-2,-1,0,-1,-1,0,-3,4,1,1,-3]),(0x632ec,![40,7,-16,-8,-1,-8,-8,-1,-34,35,13,11,-31]),(0x87772,![4,-13,-7,10,6,-16,-16,-7,36,-27,23,29,-40]),(0x58cd9,![12,-5,9,-26,31,-33,-12,-14,21,18,-27,40,-18]),(0x4c7e9,![30,-40,-14,7,-31,-15,-6,-1,22,20,28,-1,-6]),(0xbeea7,![12,8,7,28,2,-18,-12,9,-40,21,3,12,1]),(0x8736f,![4,-27,21,23,5,23,-29,-16,-2,-40,3,28,-2]),(0xf05dc,![2,5,-8,-1,40,-7,-7,-13,-11,-1,-17,21,6]),(0x92ab1,![16,-14,40,8,-11,-12,-12,-19,14,-27,-7,18,9]),(0x795b0,![8,25,14,10,0,-7,-7,30,-40,-25,0,-11,9]),(0x1d838,![39,1,7,-12,-18,-5,-5,-11,-27,40,-2,10,-2])]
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
theorem conclusion : AffineWireTree.Solves t12798 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12798

namespace W113Vega13.C00.N12800
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12800
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12800.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x23b8c48,0x110101000112,[.raw 2 0x35ddfd7 10 0x1390136013106013402]⟩,⟨2,0x49e2dde,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013b02]⟩,⟨2,0xc23324,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013b02]⟩,⟨2,0x22c80ca,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013a020304]⟩,⟨2,0xa6d59ce,0x110101002110,[.raw 2 0x35ddfd7 6 0x13602013402]⟩,⟨2,0xeee75,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13b02013202]⟩,⟨2,0xb17ba1f,0x2100100111100,[.raw 2 0x37df55f 6 0x13b02012b02]⟩,⟨2,0x74c723e,0x110210001111,[.raw 2 0x35f7f55 8 0x130020b04013a02]⟩,⟨2,0x12b2e4d,0x1001010111002,[.raw 2 0x1f7757f 10 0x1340201390136013106]⟩,⟨2,0xd0f98f0,0x110101010002,[.raw 2 0x35dddff 8 0x139020131020304]⟩,⟨2,0x13ad87f,0x110201010001,[.raw 2 0x35fddfd 12 0x13902013a01350131020308]⟩,⟨2,0x57c4790,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13a020304012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12800.length) := [(5038,0,0),(9719,0,1),(10106,0,2),(9659,0,3),(9328,0,4),(8575,0,5),(8603,0,6),(10215,0,7),(9984,0,8),(9322,0,9),(9252,0,10),(9151,0,11),(9656,0,12),(5681,1,1),(10203,1,2),(6802,1,3),(8117,1,4),(9608,1,5),(9710,1,6),(9126,1,7),(9967,1,8),(10167,1,9),(9819,1,10),(9898,1,11),(7819,1,12),(0x6d46ee2c,1,35),(0xd2e97dca,1,53),(5538,2,2),(8289,2,3),(8528,2,4),(8523,2,5),(8564,2,6),(9941,2,7),(11348,2,8),(8943,2,9),(9010,2,10),(8471,2,11),(9998,2,12),(5901,3,3),(9865,3,4),(8702,3,5),(8725,3,6),(11054,3,7),(10403,3,8),(9632,3,9),(9711,3,10),(8738,3,11),(10263,3,12),(0xfd22292,3,46),(0x2412033a,3,53),(4143,4,4),(10178,4,5),(10124,4,6),(9947,4,7),(9825,4,8),(9839,4,9),(10506,4,10),(8255,4,11),(10124,4,12),(5488,5,5),(10996,5,6),(7864,5,7),(8480,5,8),(10145,5,9),(9670,5,10),(10880,5,11),(8252,5,12),(5502,6,6),(7893,6,7),(8359,6,8),(10054,6,9),(9693,6,10),(10844,6,11),(8294,6,12),(5521,7,7),(9477,7,8),(9312,7,9),(9143,7,10),(9648,7,11),(10017,7,12),(5008,8,8),(8230,8,9),(8427,8,10),(8423,8,11),(12057,8,12),(4661,9,9),(9738,9,10),(9605,9,11),(9035,9,12),(4664,10,10),(10847,10,11),(8438,10,12),(4533,11,11),(8535,11,12),(0x8577a1,11,53),(0x1d97cd07,11,55),(5389,12,12),(0x33254d46,12,53),(0x42b31c2,13,54),(0x8006a1e,14,54),(0x5297b83,18,55),(0xaccb456,18,56),(0x8f1d9b5,18,57),(0xf2e1e15,19,35),(0x90c9926,19,57),(0x31371165,24,34),(0x21983f99,24,36),(0x17a9b777,24,50),(0x2415acf,24,54),(0x8922a8b,24,59),(0x421b1ad,25,46),(0x1d58452,25,57),(0x14bab88,26,34),(0x38939f,29,39),(0x9213860,31,34),(0x3b80192d,34,35),(0xa1cf50ab,34,44),(0x47645110,34,45),(0xfe9a15,34,48),(0x5d5edabb,34,49),(0x24d17b31,34,51),(0xbfb860d5,34,52),(0x6053a393,34,54),(0x70440011,34,59),(0x177545e,35,36),(0x10ce0462e,35,43),(0xebf5b651,35,47),(0xa4d4b443,35,53),(0x77af87c0,35,54),(0x6b1de318,36,53),(0x7e220db9,36,55),(0x86418da2,36,56),(0x9bbea36c,36,57),(0x26ff80f,39,55),(0x116c86c,39,56),(0x31f389,39,57),(0x3cb3da3,43,49),(0x1dd372e0,43,53),(0xb4ab3aa,44,46),(0x3baeb668,44,54),(0xeb208e3,45,53),(0x501fb06b,46,47),(0x27586581,46,49),(0x1724b97a,46,53),(0x252670a1,46,54),(0x32de32bd,47,57),(0x373605dc,48,50),(0x21e3f72e,48,53),(0xdc22a56,49,55),(0x6e35b67,49,56),(0x2cfe3ab,49,57),(0x190e1d2a,50,55),(0x89a4842d,50,56),(0x5cd2f564,51,53),(0x7c1549d,53,53),(0x19ec6cab,54,56),(0x6c8a43f5,54,58),(0x2fd8f79a,54,59),(0x6267dc0,58,58),(0x65c3553,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x56b239,![1,1,2,2,3,-2,-2,-2,-2,1,-2,4,2]),(0xe07c5,![7,10,25,17,26,-19,-19,-23,-22,14,-21,40,17]),(0xe7158,![6,-36,-30,40,11,-13,-13,26,-3,17,7,1,-3]),(62722,![29,-1,24,17,-26,-15,-15,-1,9,-1,1,-36,40]),(0xb83a6,![8,-21,-9,-13,-40,-3,-2,9,28,31,20,-18,2]),(0xf8ffc,![10,30,16,8,-36,13,9,7,-40,-19,22,-32,35]),(0x494fc,![2,5,29,-5,39,-10,-10,-14,-6,-19,-33,40,-21]),(0x1f273,![0,4,4,-37,-3,3,3,-35,40,28,-14,-8,1]),(0x32499,![15,-12,30,17,-2,-38,-38,25,40,-16,-18,-25,38]),(0x1c1bc0,![18,40,17,-22,-25,-14,-14,18,-11,7,9,2,-19])]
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
theorem conclusion : AffineWireTree.Solves t12800 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12800

namespace W113Vega13.C00.N12801
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12801
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12801.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,17696,0x110101000112,[.raw 2 0x35ddfd7 10 0x1390136013106013402]⟩,⟨2,92967,0x1100120111100,[.raw 2 0x17df55f 12 0x1350134012c020c08013b02]⟩,⟨2,6630,0x1120100111100,[.raw 2 0x17df55f 23 0xa38053605330f2e322202200618020e140c1913013b02]⟩,⟨2,45045,0x1001010111002,[.raw 2 0x1f7757f 10 0x1340201390136013106]⟩,⟨2,48814,0x11012000011,[.raw 2 0x3d77ff5 10 0x13b02012c020c020306]⟩,⟨2,91549,0x21011000011,[.raw 2 0x3f75ff5 23 0x13b020a38053605330f2e322202200618020e140c1913]⟩,⟨2,12743,0x110102001110,[.raw 2 0x35dff57 10 0x136020134012c012b06]⟩,⟨2,0x1faad,0x110101002110,[.raw 2 0x35ddfd7 6 0x13602013402]⟩,⟨2,71736,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013a020304]⟩,⟨2,42062,0x110210001111,[.raw 2 0x35f7f55 8 0x130020b04013a02]⟩,⟨2,0x32466,0x110101010002,[.raw 2 0x35dddff 8 0x139020131020304]⟩,⟨2,58397,0x110010201111,[.raw 2 0x35f7f55 10 0x12d0222020306013a02]⟩,⟨2,45060,0x110201010001,[.raw 2 0x35fddfd 12 0x13902013a01350131020308]⟩,⟨2,18241,0x110120001110,[.raw 2 0x35dff57 10 0x135020134012c012b06]⟩,⟨2,0x1bb10,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13a020304012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12801.length) := [(3017,0,0),(4855,0,1),(4841,0,2),(6015,0,3),(5362,0,4),(5878,0,5),(4136,0,6),(6374,0,7),(5484,0,8),(4865,0,9),(5624,0,10),(4218,0,11),(4997,0,12),(0x1a6f84,0,53),(2354,1,1),(5014,1,2),(6248,1,3),(6009,1,4),(5491,1,5),(5095,1,6),(5609,1,7),(5681,1,8),(5314,1,9),(5023,1,10),(5131,1,11),(5292,1,12),(0xe436e,1,35),(2621,2,2),(5787,2,3),(5676,2,4),(5385,2,5),(5500,2,6),(5263,2,7),(5582,2,8),(5506,2,9),(5137,2,10),(5496,2,11),(5494,2,12),(2194,3,3),(5334,3,4),(4995,3,5),(5480,3,6),(5291,3,7),(5246,3,8),(5491,3,9),(5164,3,10),(5679,3,11),(4598,3,12),(0x318e91,3,46),(2689,4,4),(5213,4,5),(5695,4,6),(4986,4,7),(4872,4,8),(5186,4,9),(5523,4,10),(5625,4,11),(5895,4,12),(2688,5,5),(5058,5,6),(5641,5,7),(5447,5,8),(5300,5,9),(5422,5,10),(5147,5,11),(4889,5,12),(3178,6,6),(4615,6,7),(5633,6,8),(5871,6,9),(4942,6,10),(6314,6,11),(5808,6,12),(2979,7,7),(5092,7,8),(4909,7,9),(5834,7,10),(4585,7,11),(5165,7,12),(2475,8,8),(5280,8,9),(5812,8,10),(5448,8,11),(6036,8,12),(2723,9,9),(5531,9,10),(5761,9,11),(6056,9,12),(2545,10,10),(5130,10,11),(4477,10,12),(3104,11,11),(6108,11,12),(0xbe54c,11,24),(0x3ea45,11,29),(0x10f1cc,11,47),(0x1d7397,11,55),(0x5de851,11,56),(2134,12,12),(0x1c9131,12,35),(0xba54d,12,53),(70825,13,54),(6065,14,25),(67595,14,36),(11910,14,54),(0x25920,14,59),(0x4b366,16,53),(0x2eaba,18,46),(66560,22,53),(4733,24,34),(0x98d1c,24,36),(49553,25,56),(0x42763,26,35),(68987,26,53),(0x18a69,29,54),(0x53932,31,34),(30632,33,53),(0x281ab7,34,36),(0x1bc58,34,39),(0x200db2,34,44),(0x199d9d,34,45),(0x1fdc4,34,49),(0x37885,34,51),(0x491774,34,52),(0x1ab7a7,35,43),(0x316a2e,35,47),(0x19bb5,35,48),(0x3f914,35,49),(0x32da7a,35,54),(0x1e7b9,35,56),(0x118a28,36,46),(15255,36,53),(0x181056,36,55),(0x1a84e2,36,56),(0x353a5c,36,57),(616,39,59),(0x23e91,44,46),(29441,44,47),(0xc8585,44,54),(0x9be46,45,53),(0xb54c1,45,59),(0x2db3f,46,47),(0xe953b,46,49),(0x40887,46,51),(0x6ce85,46,54),(0xaa83d,47,57),(0x33fcc,48,53),(0xbfbe6,49,53),(0x1205dc,49,56),(0x25579,49,58),(0x5779d,51,53),(0xbd1c5,51,59),(0x18c528,53,54),(50937,53,56),(0x9921e,54,56),(0x439e8,54,57),(0x1b46f2,54,58),(0x2411b,54,59),(0x3e5ea,57,59),(0x63dd6,58,58),(0x7dd3e,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(27325,![0,3,1,2,4,-1,-1,0,-2,-2,-2,0,0]),(333,![3,30,7,22,40,-8,-5,-3,-20,-16,-20,-4,-2]),(43294,![4,-2,1,2,0,-2,-2,0,-1,2,-1,4,1]),(806,![11,24,11,1,-24,4,8,-12,-29,-15,28,-2,40]),(962,![22,29,14,-40,-7,-12,7,-4,-3,7,-6,13,-26]),(91,![40,0,-10,2,-9,14,-40,32,-4,-18,13,-38,-19])]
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
theorem conclusion : AffineWireTree.Solves t12801 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12801

namespace W113Vega13.C00.N12804
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12804
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12804.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x180e0daeea328a002512fe4,0x101001010021,[.raw 2 0x377ddfd 23 0x13b020a3905380530052e052b282414230814020f1e13]⟩,⟨2,0x2ef8590e8a54922e2532be2,0x101001020011,[.raw 2 0x377dff5 25 0x13b0205380530052e0a2b0a240a230a2202200618020f0f15]⟩,⟨2,0x16f434d0560146d615234b2,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x10f026bfe8bd8b480506264,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013a02]⟩,⟨2,0x1cc9437edc71bec22f50fd6,0x110101010021,[.raw 2 0x35dddfd 25 0x53b0a38053205300a2e28240a230a22081d02192315013902]⟩,⟨2,0x2dc9eae0b597d6a99272dee,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0x59eb743203715de748cf1a,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13a02013202]⟩,⟨2,0x948ab3ef3482b5a7720520,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x5a1b79c64aa8f96a633fa0,0x1010110121100,[.raw 2 0x1dd775f 25 0x5380530052e0a2b0a240a230a2202200618020f0f15013b02]⟩,⟨2,0x16e84750aa2407ec70e5e06,0x110101211000,[.raw 2 0x35ddd7f 10 0x1370224022306013102]⟩,⟨2,0x22659160621101a38edf69a,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013602]⟩,⟨2,0x166e4fdb547328962b47656,0x110102001110,[.raw 2 0x35dff57 10 0x136020134012c012b06]⟩,⟨2,0x10490773b7fca9f71b80e40,0x1001010101120,[.raw 2 0x1f7775f 25 0x13902053b0a38053205300a2e28240a230a22081d02192315]⟩,⟨2,0x957bebc4166625d39f5592,0x110121000110,[.raw 2 0x35ddfd7 10 0x135012c012b06013402]⟩,⟨2,0x101cc735386588b1689bfe6,0x110210001110,[.raw 2 0x35f7f57 10 0x13502012f012c012b06]⟩,⟨2,0x1f20bc35876d710493d82,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12804.length) := [(0x1441177f09f039376fb89fa,10,40),(0x20ae9ee65d3c9596f5bcec0,13,51),(0x2a04e0f7d9b66dc8ffdc000,13,52),(0xac3a0ac69743cbb3dc0573c,13,59),(0x129f4d2ccbea93cbc597ddb0,14,36),(0x264009be3cfb621bcb855ca,14,43),(0xb36a6e2a1053f97f4e9790,14,49),(0x1d3286ef42610c4987f1428,14,52),(0x42614bd7a92a52842a693b6,14,57),(0x45e9c6ff4aaf5edf88bfa84,15,36),(0x4b0cdd80d3d271fd31a7290,15,51),(0x14c0d043276f530d80dfe7a,15,52),(0x2b3d4beeb849609a004e8b4,16,45),(0x6cbdeba5605a493b90dd622,16,46),(0x8babaa52798fd82f83f67c,16,58),(0x344d2135cde54e6e64f8d48,16,59),(0x1a0a15f94a0c190b0895b86,19,59),(0x5f1e5c4ba61f5eb9de7a314,20,35),(0x16b253099b8e0d17a2ea72,20,51),(0x5628cfd2edb14b97a06b00a,21,43),(0x777b38317521a5f32d7558,23,29),(0x4aac9d91b24cdc06794c67c,23,34),(0x58ab1ce8a043b33463a130,23,55),(0x95c30f64ef653742e6e614,24,24),(0x400dac9ef729146f7de642,24,40),(0x1909785d134dd342191eb8,24,42),(0x1adf1495327f08149edbb7c,24,44),(0xa371bf71662157218c528e6,24,47),(0xb1c0caef9eb7be41e84b944,24,50),(0x36499999fe4f8f6ffa48120,25,34),(0x338a1d229e2663abba0bfa,25,51),(0x31ccb4a4fc5d6d08b639494,25,59),(0x8e4091c98c769e280dca7c8,26,34),(0x695f7ba76bdff77a5dbb2ae,26,51),(0x84ce452baf3ede1081466,26,59),(0x90ed5a7c991dcc9d2d31440,29,36),(0xb72fe816c1871f47cb67a,29,40),(0x6ef7772c19d1ac4395a1b9c,29,44),(0xa196ca834755b3c4e9e58dc,31,34),(0x56b016e3ffd586ed76cdc0,31,46),(0x2de7ce09c90b9897ab1a160,32,36),(0x5ea4c791c719f78d33bcca,32,39),(0x3089dac4c1351968968e9e,32,40),(0x5a79bc3fda4ba1988740896,32,44),(0x67472639fb96007520c93c,32,47),(0x8133381af88a5a07dc03052,33,51),(0x9120e28baa2f2dd1eeeaee2,33,59),(0x401e5742848eda23d4f842,35,39),(0x171774bbbf569552d80c51e,36,38),(0x9d1fc3b02a250517372237a,36,58),(0x7948606e018f69032dda3d,38,43),(0x56d1350ee8c2b855c6fa37,38,51),(0x65b96eefa424db4372bb4e,39,44),(0x3a163c411440feda66fd1d,39,48),(0x434579de0691012bf5b528,39,54),(0x29b42508d6ed48670446db,39,56),(0x7e6dc4da03c8457cfa0726,40,43),(0x6ccc5087dcbd3aa571bed0,40,46),(0x81c9f12e49a8943600439e,40,48),(0x571575299bdfeb41f23a2e,40,52),(0x706c73c2a3ff1ab3c8f28d,40,56),(0x4aebd45babacc914d21490,41,59),(0x4da5366f14a7b719d97cb6,42,48),(0x3d043914917ac5943665123,43,43),(0x13563137289edae258d217d,44,44),(0xadea0a87a97826d9b2fddff,44,47),(0x83a8d9d7f546ec2cd4aa2c3,45,53),(0x6ce8d0d21bf0304490a032f,45,58),(0xce17781fcae9a57b27431,46,46),(0xfd62d17c46e9945a5db899,46,51),(0x94743cd2f6cf5381024235a,46,59),(0x260c4aa623c5bd4ce3a51cd,47,47),(0x11f233f8e8897744d25fad8,49,49),(0x996ae35d312e232f7499c49,53,53),(0xca43ecc84853a149b4565e1,57,57),(0x119e7c65182cae2158e6c9e7,58,58)]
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
theorem conclusion : AffineWireTree.Solves t12804 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12804

namespace W113Vega13.C00.N12807
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12807
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12807.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x29d73,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,36193,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13a02013202]⟩,⟨2,83119,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13c0131012e06013202]⟩,⟨2,10863,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013a02]⟩,⟨2,0x1e5fc,0x111021000011,[.raw 2 0x357dff5 10 0x13202013c0131012e06]⟩,⟨2,39081,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1f3f0,0x110101010021,[.raw 2 0x35dddfd 19 0x53d0538052e1e240a23081d0219190f013902]⟩,⟨2,0x19499,0x110101002110,[.raw 2 0x35ddfd7 6 0x13602013402]⟩,⟨2,0x1cbd1,0x110010001112,[.raw 2 0x35f7f57 10 0x13d02012f012c012b06]⟩,⟨2,27962,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013602]⟩,⟨2,23339,0x110210001110,[.raw 2 0x35f7f57 10 0x13502012f012c012b06]⟩,⟨2,0x20cea,0x1001010101120,[.raw 2 0x1f7775f 19 0x13902053d0538052e1e240a23081d0219190f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12807.length) := [(9692,0,0),(20188,0,1),(19998,0,2),(19844,0,3),(19681,0,4),(19850,0,5),(20148,0,6),(20022,0,7),(19880,0,8),(19968,0,9),(19892,0,10),(19722,0,11),(19844,0,12),(9597,1,1),(19776,1,2),(19812,1,3),(19951,1,4),(20356,1,5),(19982,1,6),(19584,1,7),(20230,1,8),(20068,1,9),(19686,1,10),(20038,1,11),(19384,1,12),(9789,2,2),(19600,2,3),(20109,2,4),(20004,2,5),(19795,2,6),(19940,2,7),(20279,2,8),(19824,2,9),(19862,2,10),(19792,2,11),(19564,2,12),(9068,3,3),(20267,3,4),(20575,3,5),(20119,3,6),(19190,3,7),(21337,3,8),(20127,3,9),(19042,3,10),(20416,3,11),(18716,3,12),(9844,4,4),(19770,4,5),(20005,4,6),(20005,4,7),(19553,4,8),(19892,4,9),(19993,4,10),(19783,4,11),(20101,4,12),(9573,5,5),(19520,5,6),(20333,5,7),(19383,5,8),(19920,5,9),(20213,5,10),(19770,5,11),(20435,5,12),(9766,6,6),(20058,6,7),(19802,6,8),(19919,6,9),(20019,6,10),(19921,6,11),(20086,6,12),(9651,7,7),(20439,7,8),(20102,7,9),(19390,7,10),(20396,7,11),(19404,7,12),(9110,8,8),(19303,8,9),(20686,8,10),(19329,8,11),(21461,8,12),(9719,9,9),(20220,9,10),(19522,9,11),(20508,9,12),(9682,10,10),(20386,10,11),(19166,10,12),(9659,11,11),(20378,11,12),(9094,12,12),(0xc274c,14,35),(0x4c3ed,14,36),(0x2a4ab,14,47),(0x5f0eb,14,54),(0x2f4ac,17,35),(71477,21,35),(0x57474,22,35),(0x10d804,24,36),(29329,24,47),(0x42e77,24,50),(63995,24,61),(0x59301,25,34),(51259,29,35),(0x590e4,29,36),(0x23ed3,29,46),(0x26b7d,29,50),(0x2bc6f,29,58),(191,32,50),(0x3c492,34,35),(0xc8e41,34,36),(0xf5eb3,34,43),(0x165262,34,44),(0x119684,34,46),(0x13d8e8,34,47),(0x579d5,34,49),(0x104060,34,56),(0x134661,34,57),(0xf105c,34,59),(0x23e150,34,60),(0x4cfac,35,35),(0x151b2a,35,43),(0x18e714,35,51),(0x7e4ae,35,54),(0x92228,35,55),(0x11d5e7,35,57),(0x2dd2c3,36,55),(0x4ba06f,36,56),(0x2f454b,36,59),(10437,38,47),(29466,39,54),(0x10a4c1,43,43),(0xb1b2e,43,51),(0x82eff,43,60),(0x9dd13,44,46),(0x130e98,44,47),(0x14b92b,44,54),(64787,46,46),(0xbc102,46,47),(32598,46,52),(0x677b3,46,55),(0x6586d,46,56),(70511,46,58),(0x2323c,46,60),(0x2da70,46,61),(0x25631,47,52),(0x22c2f,47,59),(0x1f97c,50,51),(35913,50,54),(0x3e3a5,50,55),(0x1aa45e,50,56),(0x1e0b9,50,59),(0xc2ea8,51,53),(0x1f22e,51,57),(0x6ca32,51,59),(0x3ca0c,51,60),(0x3206f,51,61),(0x47517,52,55),(0x7e82d,52,59),(0x6d785,54,61),(0x73e46,55,57),(0x109b5e,57,59),(0xd356b,57,61),(0xe3c92,58,61),(0x2165b,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(651,![17,26,20,-28,9,-11,-11,-31,-12,-4,-20,37,40]),(282,![30,7,-40,-28,34,9,-19,13,8,-37,14,-26,13]),(1454,![40,-31,-4,26,8,-9,-25,-6,0,12,0,17,-7]),(1221,![1,-11,-7,-38,8,17,5,-18,40,13,-22,16,-38]),(126,![10,-28,7,-1,-4,40,23,-18,-20,-17,-1,-3,9])]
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
theorem conclusion : AffineWireTree.Solves t12807 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12807

namespace W113Vega13.C00.N12809
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12809
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12809.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,61235,0x1000120111100,[.raw 2 0x1fdf55f 31 0xf3e0f3c053b053a0a39053405330f2e052d3224041a02190418321b013202]⟩,⟨2,0x2cda6,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13a02013202]⟩,⟨2,0x1923c,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,45931,0x110101010201,[.raw 2 0x35dddfd 23 0x63e023801340633012e012d08240223021d0713013902]⟩,⟨2,0x35686,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013602]⟩,⟨2,19829,0x110010201111,[.raw 2 0x35f7f55 10 0x12d0222020306013d02]⟩,⟨2,0x21958,0x110012001111,[.raw 2 0x35f7f55 10 0x1360134012d06013d02]⟩,⟨2,75215,0x110101002110,[.raw 2 0x35ddfd7 6 0x13602013402]⟩,⟨2,75446,0x1001010101210,[.raw 2 0x1f77777 23 0x13902063e023801340633012e012d08240223021d0713]⟩,⟨2,39183,0x1001020111001,[.raw 2 0x1f7f57d 10 0x13402013d0135012d06]⟩,⟨2,26815,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013a02]⟩,⟨2,13338,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13d0136013406012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12809.length) := [(11374,0,0),(22926,0,1),(23073,0,2),(23727,0,3),(23510,0,4),(23933,0,5),(23905,0,6),(24240,0,7),(24035,0,8),(23690,0,9),(23710,0,10),(22995,0,11),(22288,0,12),(11251,1,1),(23493,1,2),(24493,1,3),(22658,1,4),(23883,1,5),(23925,1,6),(24512,1,7),(23489,1,8),(23824,1,9),(24340,1,10),(22751,1,11),(23132,1,12),(11385,2,2),(23132,2,3),(24151,2,4),(23738,2,5),(23758,2,6),(23915,2,7),(24394,2,8),(23579,2,9),(23265,2,10),(23016,2,11),(22451,2,12),(11188,3,3),(24825,3,4),(23441,3,5),(23425,3,6),(22891,3,7),(24188,3,8),(23307,3,9),(22617,3,10),(24066,3,11),(23083,3,12),(11143,4,4),(23702,4,5),(23626,4,6),(24176,4,7),(22777,4,8),(23832,4,9),(24530,4,10),(23191,4,11),(24248,4,12),(0x6eb950,4,34),(11692,5,5),(23403,5,6),(23241,5,7),(23416,5,8),(23518,5,9),(23456,5,10),(23807,5,11),(24128,5,12),(11691,6,6),(23263,6,7),(23428,6,8),(23502,6,9),(23438,6,10),(23821,6,11),(24148,6,12),(11306,7,7),(23389,7,8),(23324,7,9),(22980,7,10),(24505,7,11),(24224,7,12),(11357,8,8),(23583,8,9),(24045,8,10),(23964,8,11),(24731,8,12),(11755,9,9),(23380,9,10),(23823,9,11),(23584,9,12),(11405,10,10),(23979,10,11),(23294,10,12),(11256,11,11),(22961,11,12),(0x529d9,11,51),(10522,12,12),(91552,15,34),(7051,19,34),(0x21e85,21,34),(48385,22,46),(2500,23,34),(0x13b72f,24,34),(0x88c85,25,34),(0x2b918,25,46),(0x97c2a,26,46),(0x30031,29,50),(34348,29,61),(0x89f2d,32,34),(0x74652,32,46),(66217,33,46),(0x7c1e6,34,36),(0x143eca,34,47),(0x1b0ce2,34,58),(0x2f0e7,34,62),(0x224ce9,35,43),(0x91805,35,49),(0x8fe44,35,51),(0x1b4a62,35,53),(0x1401c6,35,54),(0x1981ca,35,57),(0x51f3b,35,59),(0x101ef7,35,61),(0x55848,35,62),(0x5b696,36,46),(0x145990,36,47),(0x22438d,36,48),(0x12bace,36,51),(0x3911d6,36,54),(0xe61bf,36,55),(0x4319c,36,56),(0xddcbe,36,60),(0x355de7,36,62),(51962,39,54),(4393,42,54),(0x9d707,43,48),(0xc3820,43,52),(0x438bf,43,56),(0xae7f7,43,62),(0x381f6,44,54),(0x3b132,45,51),(0xc3f5b,46,46),(35301,46,48),(0x26966,46,56),(0x9eabf,46,57),(10229,46,59),(13046,46,61),(0x89d96,47,50),(0x870d2,47,52),(0x51a01,47,61),(0x1a4553,47,62),(0x1b1c0d,48,50),(0xa9cce,48,57),(0x6c467,50,55),(0x1d0ea4,50,62),(93017,51,51),(0x1a0971,51,52),(0x176794,51,53),(0x3cc3f,51,57),(64697,51,58),(0x505a1,51,59),(0x14da94,51,62),(86769,52,52),(0x1b120,53,53),(0x1b0d9a,53,57),(0x53961,54,61),(36755,54,62),(0x30c53e,57,62),(0x9df17,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(28841,![3,3,2,-2,1,-1,-1,-3,-1,-1,-1,3,4]),(329,![30,32,18,-17,13,-14,-14,-33,-14,-7,-15,31,40]),(49443,![3,-2,-1,4,2,-3,-3,2,0,3,-2,4,-2]),(299,![9,-20,25,37,-40,-2,-2,10,-30,6,28,-4,39]),(515,![18,1,-25,-2,10,-12,-12,13,18,7,-4,-40,32])]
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
theorem conclusion : AffineWireTree.Solves t12809 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12809

namespace W113Vega13.C00.N12810
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12810
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12810.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1ac96,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0x218aa,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13a02013202]⟩,⟨2,0x26462,0x111021000011,[.raw 2 0x357dff5 10 0x13202013c0131012e06]⟩,⟨2,97880,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13c0131012e06013202]⟩,⟨2,53102,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201360134012c06]⟩,⟨2,69727,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013602]⟩,⟨2,21662,0x100102111100,[.raw 2 0x37df55f 10 0x1360134012c06012b02]⟩,⟨2,0x1bc56,0x1001010121001,[.raw 2 0x1f7777d 10 0x13402013d0138013506]⟩,⟨2,74544,0x110101211000,[.raw 2 0x35ddd7f 29 0x4b3e2d3d503c1e373232552e01290196235a221e20021d01be17013102]⟩,⟨2,90133,0x110101002110,[.raw 2 0x35ddfd7 6 0x13602013402]⟩,⟨2,14950,0x1001010200111,[.raw 2 0x1f77fd5 29 0x131024b3e2d3d503c1e373232552e01290196235a221e20021d01be17]⟩,⟨2,36787,0x110102001110,[.raw 2 0x35dff57 10 0x13602013d0134012d06]⟩,⟨2,23590,0x1001012110001,[.raw 2 0x1f775fd 10 0x13d0134012d06013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12810.length) := [(2374,0,0),(6826,0,1),(7441,0,2),(5814,0,3),(5642,0,4),(6972,0,5),(7003,0,6),(6000,0,7),(6380,0,8),(6369,0,9),(6224,0,10),(6720,0,11),(5413,0,12),(3350,1,1),(6029,1,2),(6418,1,3),(6940,1,4),(6114,1,5),(6037,1,6),(6216,1,7),(6188,1,8),(6175,1,9),(6416,1,10),(6108,1,11),(6941,1,12),(2536,2,2),(6681,2,3),(6913,2,4),(5985,2,5),(5978,2,6),(6791,2,7),(6391,2,8),(6242,2,9),(6737,2,10),(5815,2,11),(6876,2,12),(3106,3,3),(6092,3,4),(6544,3,5),(6571,3,6),(6320,3,7),(6402,3,8),(6429,3,9),(6252,3,10),(6562,3,11),(5967,3,12),(3205,4,4),(6494,4,5),(6535,4,6),(5980,4,7),(6250,4,8),(6317,4,9),(6184,4,10),(6612,4,11),(6115,4,12),(3061,5,5),(6191,5,6),(6502,5,7),(6359,5,8),(6260,5,9),(6488,5,10),(6134,5,11),(6709,5,12),(3048,6,6),(6531,6,7),(6350,6,8),(6257,6,9),(6451,6,10),(6067,6,11),(6822,6,12),(3155,7,7),(6410,7,8),(6457,7,9),(6180,7,10),(6588,7,11),(6051,7,12),(3204,8,8),(6411,8,9),(6294,8,10),(6414,8,11),(6307,8,12),(3342,9,9),(6147,9,10),(6697,9,11),(6056,9,12),(3210,10,10),(6194,10,11),(6573,10,12),(3270,11,11),(6269,11,12),(3007,12,12),(85033,12,47),(0x2efe4,12,54),(0x228a7,13,47),(14957,14,54),(75036,15,47),(0x3d315,24,47),(0x295fc,24,62),(0x1d76a,29,35),(0x306ce,29,44),(25020,29,57),(99428,29,58),(45388,29,61),(0x3051b,32,46),(0x17bf4a,34,35),(0x4889d3,34,36),(0x19f52c,34,46),(0x110f9c,34,51),(0x26ef5a,34,52),(0x2ff470,34,56),(0x37868f,34,57),(0x1121a7,34,58),(0x22958,34,59),(0x36dc26,34,60),(0x72e68,34,61),(0x144840,35,43),(0x1d80a3,35,46),(0x18864b,35,53),(0x10ffda,35,54),(0x96328,35,57),(0x2da8a3,35,61),(0x2bf9f4,36,54),(0x3410c,36,55),(0x70ca1,43,60),(0x4a5b6,43,62),(0xc8234,44,47),(0x803f0,44,55),(0x3a85e,45,54),(0x955a1,46,46),(0xc04a5,46,56),(0xbc103,46,57),(0x522a1,46,58),(0x3ae64,46,60),(0x8f3cb,46,61),(0xe834d,47,49),(0xf2165,47,53),(61820,47,57),(0x277ce,47,58),(0x60b15,47,60),(0x15332b,47,61),(81606,48,51),(0x8604c,48,57),(0x58292,48,59),(0x123499,48,61),(0xe1e33,49,54),(23413,50,55),(0x98f8e,51,53),(21032,51,56),(0x6f2d8,51,60),(0x5a300,53,55),(0xcedb9,53,60),(0x4aec7,53,62),(0x20516,54,57),(0x9f02e,54,58),(0x1b266,55,60),(0x74754,55,61),(0x20a9d7,55,62),(0xcad58,56,57),(0x9e38d,56,61),(0x1f5cc2,56,62),(0x53ffb,57,61),(0x21409,57,62),(0xab3f9,60,61),(0x899ec,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(371,![5,-40,-9,13,-19,-5,-5,21,13,37,-23,33,-36]),(426,![6,-37,10,2,-40,16,16,14,9,-19,21,-29,8]),(779,![19,-10,40,6,-6,-8,-9,-14,-5,0,-21,12,26]),(3375,![40,-13,-32,13,17,-15,-16,11,0,0,5,-11,21]),(0x18833,![4,-1,0,-4,1,1,1,-3,0,-2,1,2,-3])]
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
theorem conclusion : AffineWireTree.Solves t12810 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12810

namespace W113Vega13.C00.N12811
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12811
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12811.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x5c38358895fd101dee50e67c8,0x110101000112,[.raw 2 0x35ddfd7 10 0x13c0130012c06013402]⟩,⟨2,0x1b93226040f574514e8e8a1c4,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013a02]⟩,⟨2,0x3b84616996d06ce871eb69d18,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013a02]⟩,⟨2,0x4c1fc12b39d064b5e906d8ec4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1f2d87acd2fbab7f0e5a13b38,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0xc10e0a611d9e927d7a4a7f504,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13a02013202]⟩,⟨2,0x277d19ce0333d43a0ab002fbc,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013602]⟩,⟨2,0xb1159012839855c4d187d62b8,0x1001010111002,[.raw 2 0x1f7757f 10 0x13402013c0130012c06]⟩,⟨2,0x9f0b2c6f6f62790ac7c45741c,0x110101002110,[.raw 2 0x35ddfd7 6 0x13602013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12811.length) := [(0x7ebd772f7c1ac0563347d89b8,13,48),(0xa660f8953004dd8fbc07251c0,13,57),(0x4eaf9b47955060526dcf6c94c,14,60),(0x1104bda8a45f14583c13ebaa88,15,34),(0x9be11e91a039ba774177d41ec,15,57),(0x17768bf3209b5b3ffe9cd3990,18,24),(0x540efb02538307d90ea549040,21,34),(0xaf137ef777e4b4cf2537f86d0,23,34),(0x18cbfe52956a373c56773bb2c8,24,34),(0x3626262322790f812687f37e68,24,36),(0x21a46fe2d1737a5388df175848,24,47),(0x64864b4f95b4302fde70e9010,24,50),(0x170843676668c19170773dac60,24,51),(0x1c7be0e4e103e526e3d58571c4,24,53),(0x397f9d2fe79bfbca568f1f01c,24,54),(0xa526048739b2664adc11b82ea,24,57),(0x25dca5546717c103e367c75468,24,60),(0x39c8b0f703c8c2e043cedb368,25,34),(0x25a48fd83b9056416bba2135c,25,46),(0x197f01cb3041e22622e1dcaecc,25,55),(0x12a10e8bf5be7eae9bf581fae0,25,60),(0x3c5cd72724850c230ee5dc2b20,26,34),(0x9b26006865617acaef681304,26,60),(0x3e8b674e293970c9ad1a6127c,27,53),(0xfc6796eb4e3bc0d5b209e728,29,29),(0x97be5d219a3a8efb34c193f24,29,44),(0x83ed191204f6aac5cac7a2d88,29,46),(0xc14a17312e11a93671abc9384,29,51),(0x6b5ec3d01806379d5391829d4,29,53),(0x810c916303c3f5263516dbcd0,29,55),(0x8bf5283b6071c8b6bf3aaa46c,29,56),(0x107f71f18ff5c325a32b5987d0,29,60),(0x67d73bc6102f4fca47f18d1e8,31,60),(0x133c1122c538f29b0a61b02e60,32,34),(0x16d7ccc60cc9c84640ed8a4d48,32,36),(0xe86fb1c8dd6c3952304bdd44,34,38),(0x3a335576e774e2b4fde818d9f4,34,44),(0xb6825f06b27b8df7fda687234,34,45),(0x7cdcca9abfdc4e5e696d7333ac,34,52),(0x5c8fc2d1331647c7c8342d83b0,34,56),(0x136737fd4cde8f42184bcad4c8,35,43),(0x11a42aea465e958a927a92982cc,35,46),(0x5e217d4891cdc3af1b5b8370c8,35,47),(0x4236372af92fd503da4a9edbc0,35,48),(0x9a174859c4e149e26a76899318,35,57),(0x1e294084ef3fb53c4d3b600e18,36,51),(0x567ad10167c8a10dd311fc7490,36,56),(0x2e9b09c9fd7d7747c16ac6e49c,36,59),(0x2f5a5ab450ba4969ea47048e6c,36,60),(0x76618b327f2ece2eeae8181,38,57),(0x106638bbbf51ecf1164092326c,43,46),(0x3083b1ad201d8ee697000cbeaa,43,48),(0x82b1437eb7418024e2f2f8b38,43,56),(0x1dc0da81560722fc8c32e026ec,44,47),(0x19a669fc75731ff47fdecc9e04,44,53),(0xd1a6652de95baff2e5372b088,44,54),(0x2288594ed20854b2fd2466642a,44,55),(0x35bf4dc4a5789310209a3a9fc,44,60),(0x33c1e074242f918b78d393ee1c,45,60),(0x3ef1f8c4bfc7ee6e4d6800f437,46,46),(0x3ea8d199b0366fbfb25eb53dde,46,47),(0x26bf54e9c4fc7799d09025434e,46,48),(0x329a45d0f320c5f746e18368a,46,56),(0x2263136f6dbd147c6d5327b0ee,46,57),(0x2180893036083f3297165a10a,47,56),(0x3dd2e664400759e4c4f067728,47,59),(0x19f27978d2f0cd44f8e594ecda,48,50),(0x1fd75370a4b7abf1767f8b430e,50,55),(0x1a9eb75116a29027f91efae250,51,53),(0x76163519791958a11cda9e8eb,52,57),(0x120bab5e5b97bd9b96d938b16e,53,53),(0x2bc407d7dcdbd8347f1b5b6b0a,53,54),(0xfd873698b5967a0f7f7d82902,53,60),(0x1299e998f2b90388aef4f185d8,54,56),(0x51e76a4ab01c06fde51f19c17,56,57),(0x273b32df015244be2e5d42c40c,56,60),(0x1b66c081044d5759f5a7dc9f02,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x7597c113b7ec5acbdc5f49cd0,![1,1,-1,4,2,-1,-1,-2,-2,-2,-1,1,2]),(0xb44ceb2f2aa43c54fe06ac,![35,-12,-4,-19,12,16,16,6,-2,-18,0,-40,-31]),(0xbdd0a37b39694e34b388690,![5,6,-12,-11,0,3,2,11,-31,40,-24,-15,32]),(0x9755d886596dfdc75463ee8,![21,-19,40,-21,-12,-29,-29,-17,18,7,-14,23,35]),(0x13acf44ae4b7f3f309bf0248,![39,-37,-40,22,6,-22,-22,29,-2,15,13,9,-9])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 124
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t12811 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12811

namespace W113Vega13.C00.N12813
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12813
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12813.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x5f07eb51bf6cc2dba6,0x11012000011,[.raw 2 0x3d77ff5 23 0x13a020a390a330f2e142c041a0219021202100a0c1913]⟩,⟨2,0xa8ec714d03ee6a686c,0x21011000011,[.raw 2 0x3f75ff5 23 0x13a020a38053605330f2e322202200618020e140c1913]⟩,⟨2,0x1b868064f69df7040e,0x11021000011,[.raw 2 0x3d7dff5 25 0x13a020a3b0534052e0a2c0a240219061802100a0c140b1415]⟩,⟨2,0x1bfb6f3243003ec25e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2bd241a61e167a16d4,0x110012000111,[.raw 2 0x35f7fd5 14 0x12d02013a0139012f012e012c0a]⟩,⟨2,0x3bf6470c10838f119c,0x110101012001,[.raw 2 0x35dddfd 14 0x13b013a012f012e012c0a013902]⟩,⟨2,0xe051f2a10e9970a7b4,0x110101010021,[.raw 2 0x35dddfd 19 0x53b0538052e1e240a23081d0219190f013902]⟩,⟨2,0xb970a56703a1c536b2,0x1100120111100,[.raw 2 0x17df55f 25 0xa3b0534052e0a2c0a240219061802100a0c140b1415013a02]⟩,⟨2,0x6c3b9b1780d07d498,0x1120100111100,[.raw 2 0x17df55f 23 0xa38053605330f2e322202200618020e140c1913013a02]⟩,⟨2,0xbc72adb2d5b0a251ae,0x110010002111,[.raw 2 0x35f7fd5 14 0x13b02013a0139012f012e012c0a]⟩,⟨2,0x319677b1bcd003db7c,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013602]⟩,⟨2,0x2e59f6a4390e75101c,0x1110010001112,[.raw 2 0x15f7f57 12 0x13b020c04013a012f012c06]⟩,⟨2,0xb0e4bf2149ec812f2,0x1001010101120,[.raw 2 0x1f7775f 19 0x13902053b0538052e1e240a23081d0219190f]⟩,⟨2,0x6d87f106305a2fe3a,0x1001102111000,[.raw 2 0x1f5f57f 14 0x13a0139012f012e012c0a012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12813.length) := [(0x4d55e1a5de574619180,11,29),(0x9608c567a590bae4edc,11,56),(0x17f806ec7d0e290a390,13,47),(0x2e6fd5958e05bae00fe,14,57),(0x174a6ebc381d5ccadee,14,59),(0x6ee8e28c3598a8cf138,15,36),(0x5204a3264934e6d9f6,15,59),(0x17229db1991fdab7680,16,34),(0x2904ffc18c248b3388,16,51),(0x1ba6600e360cf4f75a,17,44),(0x71b6d7e1f4aad126e8,18,24),(0x7a60fa0ef80642eed4,18,29),(0xd5c65569a714a37b7e,18,46),(0xa5f567b534aa9f7c6,18,55),(0xe470b1dba1ee582a96,18,56),(0x66f18f2d098615c358,19,24),(0xde74341013d562350,19,29),(0xbe5f77853c3c2ca39c,19,56),(0xc6d031e4de13741e32,20,44),(0x1510b9a8f51356bb06c,21,46),(0x3b770e02f6d315f6890,22,35),(0x39b931344ef7794c974,22,36),(0x4a2145a102cfa5996,22,59),(0xbdb7a9a40d70b758e0,23,34),(0x618b0ae4d9ab43ac04,24,36),(0x74bbfee6d1bd309fa8,24,44),(0x1728789affd6ac582d4,24,50),(0x16a14f6af9852c05aa6,24,53),(0x354819c1ad54fa48f0,25,29),(0x255e6d9b12bd5c1b018,25,34),(0x450b0234c83b71b620,25,46),(0x19b08e3d9b4d6439ce6,25,56),(0x4c2df339601ac8c528,26,34),(0x1735a1d25d88569e000,26,59),(0x124c7447e42592bfe8,28,59),(0x10b5e2e977fd513b80,29,29),(0x4902220ce09da39248c,29,36),(0x2e1d5a84d439c7e002e,29,44),(0x98c70fed37f98a848,29,52),(0xdea677a0c354892f78,29,53),(0x2a737674c96d0f0e762,29,59),(0x12044c116b4266e628,30,51),(0x3676782fda0cb1f4f64,31,34),(0x6a17b4720ffbd83afc,32,36),(0x86dcfcbe3f525a04f0,32,44),(0x12dbed04322fcab7dc,32,46),(0x67ab00ce69f99b56,32,51),(0x4accc5ce044770242e,32,57),(0x1da003a82adc8c45fc2,33,46),(0xb69a3df090bc0e7bd6,33,59),(0x4d2b37253787e014874,34,57),(0x1b01075de8f3307f5c,35,39),(0x47b1f0534f558b0db7a,35,51),(0x4f09d33a4f32f0417c,35,57),(0x153be5a231ed9fe5afa,36,48),(0x7843e44dca8649d2950,36,56),(0x16bb0b7965fb3c22a3,39,51),(0x1d56730cd283e83a61,39,54),(0x12b5043ebeb26ea2a0,39,57),(0xedda1da26d3a5d982,40,47),(0x1ef0e654673015033d,42,56),(0x36f2a2fd63f02e2ee4,42,58),(0x3cbe0001a24ee1f9325,43,58),(0x2d7f2f001ca82ae4e6f,44,47),(0xb000d013da1b768f7e,44,54),(0x148f83059e216633750,45,51),(0x25041b7a90562b8fbf3,45,56),(0x3bc446a324acaa3ce5,46,46),(0xfbae3157591a1f94e1,46,51),(0x5f06989defc49c518a,46,56),(0x4ab8e58c2454d3d2066,47,50),(0x2007737ffeda53b6304,47,52),(0x1f42aa16214f97a2f92,48,58),(0xd0e09a0f186ebe34e4,50,56),(0x36e9a331c536957374,51,58),(0x54d10f2c1919756e1a,56,59),(0x4f9ddfea4178ec54a16,58,58),(0x2dd19942255b68bd754,59,59)]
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
theorem conclusion : AffineWireTree.Solves t12813 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12813

namespace W113Vega13.C00.N12816
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12816
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12816.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1a0f8,0x110101210001,[.raw 2 0x35dddfd 31 0x323c323a143805340533322c012864243c2364220220041d101c7d1b013902]⟩,⟨2,78048,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013602]⟩,⟨2,54825,0x110101020110,[.raw 2 0x35ddfd7 10 0x13b0138013506013402]⟩,⟨2,0x18c17,0x11021000011,[.raw 2 0x3d7dff5 25 0x13a020a3d05350a34052e0f2c0a24021906180210140b1915]⟩,⟨2,83255,0x11012000011,[.raw 2 0x3d77ff5 23 0x13a02053c0f390a330f2e142c041a0219021202101913]⟩,⟨2,64794,0x21011000011,[.raw 2 0x3f75ff5 25 0x13a020a3c0a390a38053605330f2e322202200618020e1915]⟩,⟨2,33488,0x1001010121001,[.raw 2 0x1f7777d 10 0x13402013b0138013506]⟩,⟨2,61405,0x110210001111,[.raw 2 0x35f7f55 27 0xa3d19350f340a330a310530052c0a240a22041f061d2817013b02]⟩,⟨2,79339,0x2110010001111,[.raw 2 0x35f7f55 6 0x13d02013b02]⟩,⟨2,0x200d8,0x1100120111100,[.raw 2 0x17df55f 25 0xa3d05350a34052e0f2c0a24021906180210140b1915013a02]⟩,⟨2,0x19092,0x1120100111100,[.raw 2 0x17df55f 25 0xa3c0a390a38053605330f2e322202200618020e1915013a02]⟩,⟨2,6943,0x110101002110,[.raw 2 0x35ddfd7 6 0x13602013402]⟩,⟨2,95926,0x1001010201110,[.raw 2 0x1f77f57 31 0x13902323c323a143805340533322c012864243c2364220220041d101c7d1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12816.length) := [(3036,0,0),(5218,0,1),(5056,0,2),(3436,0,3),(5164,0,4),(4892,0,5),(4896,0,6),(4071,0,7),(4568,0,8),(3726,0,9),(5551,0,10),(5590,0,11),(4941,0,12),(2234,1,1),(4688,1,2),(4826,1,3),(5006,1,4),(4607,1,5),(4579,1,6),(5061,1,7),(4872,1,8),(4986,1,9),(4767,1,10),(5332,1,11),(4555,1,12),(2400,2,2),(4714,2,3),(4934,2,4),(4712,2,5),(4726,2,6),(4869,2,7),(4822,2,8),(4824,2,9),(4857,2,10),(5114,2,11),(4707,2,12),(2967,3,3),(4394,3,4),(4962,3,5),(4982,3,6),(5253,3,7),(4990,3,8),(5582,3,9),(4309,3,10),(3762,3,11),(4951,3,12),(0xb7d35,3,46),(0x260772,3,60),(2441,4,4),(4870,4,5),(4890,4,6),(4555,4,7),(4724,4,8),(4480,4,9),(5039,4,10),(4968,4,11),(4887,4,12),(2352,5,5),(4697,5,6),(5023,5,7),(4850,5,8),(5048,5,9),(4662,5,10),(4987,5,11),(4674,5,12),(2349,6,6),(5049,6,7),(4864,6,8),(5042,6,9),(4722,6,10),(4993,6,11),(4688,6,12),(2414,7,7),(4877,7,8),(4987,7,9),(4678,7,10),(4099,7,11),(5034,7,12),(0x3e5ae0,7,34),(2418,8,8),(4926,8,9),(4769,8,10),(4598,8,11),(4889,8,12),(2626,9,9),(4489,9,10),(3860,9,11),(5043,9,12),(2550,10,10),(5475,10,11),(4682,10,12),(2580,11,11),(5055,11,12),(0x5ab5e,11,24),(0x76654,11,29),(0xced6f,11,47),(0xf85fc,11,48),(0x5206d8,11,56),(0xa5cc7,11,60),(2328,12,12),(26934,13,51),(0x30d90,14,36),(0x368db,16,34),(0x2318a,18,24),(0x47d2f,24,34),(0x2af2b2,24,36),(0x2bf8d,24,54),(0x43f64,24,57),(0x77552,29,36),(86505,29,44),(45453,29,47),(0x1c7bb,29,52),(0x2fedf,31,34),(0x2cc8a,32,34),(0x5efa74,34,36),(5580,34,38),(0x271230,34,44),(0x908b6,34,51),(0x1b9b7b,34,52),(0x3c36e,34,53),(0x599e7,34,57),(0xe2fef,34,61),(0x28ab71,35,46),(0x1e8992,35,48),(0x103d62,35,51),(0xc36ed,35,56),(0x68aa4,35,59),(0x2125ea,36,46),(0x16f9c6,36,51),(0x3a9ad,36,53),(0x92755,36,55),(0x2f359f,36,56),(0x3d8159,36,58),(0x11635c,36,60),(5355,43,56),(0xab9ed,44,46),(0x127cbb,44,47),(0xbb81c,44,51),(0x1a21e5,44,54),(0x35ebf,44,58),(336,44,59),(32463,45,51),(0x60c6c,46,46),(0x9a19e,46,47),(0xcc1f0,46,51),(0x5cd69,46,52),(43547,46,56),(0x8c309,46,61),(0x3aedf,47,50),(0x289fc,47,52),(0x46a3f,47,60),(0xefde6,48,61),(0x35e27,49,54),(0x1fd128,51,58),(0x78ef7,51,60),(0x1a489b,53,54),(0x488e6,53,60),(0x48fae,53,61),(0x32a76,54,60),(7403,54,61),(0x16c63d,56,59),(0x1a3b2,56,60),(0xd82fd,56,61),(48084,57,57),(0x13853f,58,58),(1991,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1179,![25,-39,-16,15,13,-23,-23,31,6,29,-16,40,-26]),(61785,![2,-4,1,1,-3,1,1,1,-1,-2,2,-1,0]),(928,![40,4,5,-37,12,-2,-2,-17,-6,-27,18,29,-1])]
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
theorem conclusion : AffineWireTree.Solves t12816 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12816

namespace W113Vega13.C00.N12817
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12817
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12817.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x21001,0x1100120111100,[.raw 2 0x17df55f 14 0x13c013901350134012c0a013a02]⟩,⟨2,0x21d52,0x1120100111100,[.raw 2 0x17df55f 25 0xa3c0a390a38053605330f2e322202200618020e1915013a02]⟩,⟨2,0x2027d,0x110101002110,[.raw 2 0x35ddfd7 6 0x13602013402]⟩,⟨2,0x2be38,0x110101210001,[.raw 2 0x35dddfd 29 0x53d1e3c1e3a143805331e2c0128462428234622021d0a1c5519013902]⟩,⟨2,4781,0x110121010001,[.raw 2 0x35dddfd 14 0x13c013a01350134012c0a013902]⟩,⟨2,82802,0x1110210001111,[.raw 2 0x15f7f55 19 0x23c013902350134013301310201020f013d02]⟩,⟨2,4637,0x1102111000,[.raw 2 0x3f5f57f 12 0x13d020304013c0139012d06]⟩,⟨2,0x1ad67,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013602]⟩,⟨2,76859,0x1110010201111,[.raw 2 0x15f7f55 14 0x13c0139012d022202030a013d02]⟩,⟨2,81858,0x11021000011,[.raw 2 0x3d7dff5 14 0x13a02013c013901350134012c0a]⟩,⟨2,44258,0x11012000011,[.raw 2 0x3d77ff5 23 0x13a02053c0f390a330f2e142c041a0219021202101913]⟩,⟨2,9654,0x1110012000111,[.raw 2 0x15f7fd5 12 0x13c0139012d06013d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12817.length) := [(1926,0,0),(4016,0,1),(4456,0,2),(4001,0,3),(4242,0,4),(3677,0,5),(3659,0,6),(3515,0,7),(3819,0,8),(3885,0,9),(3133,0,10),(3755,0,11),(4469,0,12),(2074,1,1),(4320,1,2),(3977,1,3),(4288,1,4),(3623,1,5),(3609,1,6),(3529,1,7),(3687,1,8),(3755,1,9),(3387,1,10),(3817,1,11),(4427,1,12),(0x123228,1,46),(1568,2,2),(3627,2,3),(3906,2,4),(3616,2,5),(3658,2,6),(3981,2,7),(3243,2,8),(3423,2,9),(4897,2,10),(3988,2,11),(3507,2,12),(1895,3,3),(3869,3,4),(3773,3,5),(3769,3,6),(3834,3,7),(3650,3,8),(3684,3,9),(4114,3,10),(3861,3,11),(3736,3,12),(0x4912a,3,46),(0x4aaf0,3,60),(2117,4,4),(3616,4,5),(3608,4,6),(3657,4,7),(3481,4,8),(3613,4,9),(3931,4,10),(3886,4,11),(4173,4,12),(1969,5,5),(3923,5,6),(3911,5,7),(3922,5,8),(3878,5,9),(3928,5,10),(3790,5,11),(3569,5,12),(1930,6,6),(3961,6,7),(3912,6,8),(3860,6,9),(3898,6,10),(3791,6,11),(3583,6,12),(1891,7,7),(4090,7,8),(4000,7,9),(3466,7,10),(3757,7,11),(3784,7,12),(1885,8,8),(3736,8,9),(4414,8,10),(3841,8,11),(3256,8,12),(1893,9,9),(4238,9,10),(3839,9,11),(3464,9,12),(1163,10,10),(3620,10,11),(4502,10,12),(1896,11,11),(3961,11,12),(0xb628b,11,24),(0x3db2c5,11,34),(0x1436cd,11,47),(0x14612d,11,48),(0xaa178,11,53),(0x81f827,11,56),(0x204e4f,11,60),(0x15c5a9,11,61),(1946,12,12),(0x25d855,12,52),(0x833c9,12,56),(0x97cf0,14,36),(90028,15,51),(0x37aca,18,34),(0x297fe,18,53),(0xaa13f,24,34),(0x18fb8c,24,36),(0x23865,24,47),(0x1de2b,24,51),(0x42ce0,24,57),(0x1b278c,26,34),(0x480ac,29,60),(0x7f27f,33,46),(0x317fb1,34,36),(0x3247b3,34,44),(0x13283f,34,46),(0x269e5,34,47),(0x27a3da,34,51),(0x77d69,34,52),(0x375e9d,34,53),(0xaa0b1,34,57),(0x99be5,35,47),(0x127789,35,48),(0x2581b6,35,60),(0x1c33aa,35,61),(0x2dba5,36,46),(0x3d0627,36,53),(0x4283f1,36,56),(0x1f755a,36,58),(0x2ef012,36,60),(0x5492a,36,61),(10142,38,51),(0x47a35,43,56),(0x212012,44,46),(0x122cfb,44,47),(0x5b80d,44,51),(0x1834e8,44,54),(0x8803d,44,61),(0x10e367,45,54),(0xae75a,46,46),(0x12e9d0,46,47),(0x12cf49,46,53),(0x14672d,46,57),(0x34332,47,52),(0x33b28,47,53),(0x2725c,49,52),(0xd9b66,49,56),(0x4f008,50,51),(0x11b269,50,53),(0x2bdee,50,60),(0xe8c69,51,52),(0x15560a,51,53),(0x75328,51,55),(0x1f4dc2,51,58),(0x1a3fc6,51,60),(55704,51,61),(0x19634a,52,60),(48448,53,54),(0x23161b,53,57),(0xb1f27,53,59),(0x73919,53,61),(0x9b3da,54,56),(0x56232,56,57),(0xc7586,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x286d9,![1,-2,-1,1,3,-2,-2,2,0,3,-2,4,-3]),(443,![33,40,19,7,38,-19,-19,-16,-26,-15,-2,5,38]),(2814,![17,11,-29,-8,-4,-3,-3,10,-16,-11,40,5,-19])]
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
theorem conclusion : AffineWireTree.Solves t12817 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12817

namespace W113Vega13.C00.N12819
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12819
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12819.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,65367,0x1100120111100,[.raw 2 0x17df55f 10 0x13d0224020b06013a02]⟩,⟨2,93974,0x1120100111100,[.raw 2 0x17df55f 23 0x53b05390f380a33142e322206180210020e1913013a02]⟩,⟨2,0x31a3e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13d022404013202]⟩,⟨2,74919,0x110101211000,[.raw 2 0x35ddd7f 29 0x233c0a3a053405332d2e0a2c01283c243c2314220a200c1d4119013102]⟩,⟨2,94637,0x110101002110,[.raw 2 0x35ddfd7 6 0x13602013402]⟩,⟨2,0x1a1ca,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013602]⟩,⟨2,91180,0x110210001111,[.raw 2 0x35f7f55 8 0x130020b04013b02]⟩,⟨2,31585,0x11012000011,[.raw 2 0x3d77ff5 23 0x13a020a390a330531142e142c041a0219021202101913]⟩,⟨2,53939,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013b02]⟩,⟨2,94138,0x111021000011,[.raw 2 0x357dff5 8 0x13202013d022404]⟩,⟨2,53567,0x110101210001,[.raw 2 0x35dddfd 29 0x53b193a05380a341933142e192c14245022021d0419040d2319013902]⟩,⟨2,36416,0x1001010201110,[.raw 2 0x1f77f57 29 0x13902053b193a05380a341933142e192c14245022021d0419040d2319]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12819.length) := [(6625,0,0),(12229,0,1),(12132,0,2),(13349,0,3),(13055,0,4),(11386,0,5),(11440,0,6),(13092,0,7),(12038,0,8),(12186,0,9),(11778,0,10),(12548,0,11),(12287,0,12),(6167,1,1),(12441,1,2),(12252,1,3),(12618,1,4),(12261,1,5),(12267,1,6),(11991,1,7),(12325,1,8),(12307,1,9),(11967,1,10),(12337,1,11),(12124,1,12),(0x10ca52,1,46),(7019,2,2),(12201,2,3),(12623,2,4),(12476,2,5),(12474,2,6),(11074,2,7),(12115,2,8),(12055,2,9),(11990,2,10),(11476,2,11),(13641,2,12),(6786,3,3),(13070,3,4),(11291,3,5),(11253,3,6),(13261,3,7),(12020,3,8),(12090,3,9),(11777,3,10),(12477,3,11),(12486,3,12),(7287,4,4),(11508,4,5),(11470,4,6),(11903,4,7),(12370,4,8),(12324,4,9),(10539,4,10),(13055,4,11),(11352,4,12),(0x296dd3,4,46),(0x39aba,4,51),(6551,5,5),(13053,5,6),(11535,5,7),(12438,5,8),(12363,5,9),(12789,5,10),(11887,5,11),(12455,5,12),(6554,6,6),(11515,6,7),(12403,6,8),(12340,6,9),(12825,6,10),(11951,6,11),(12417,6,12),(6994,7,7),(12095,7,8),(12231,7,9),(12612,7,10),(12606,7,11),(12073,7,12),(6209,8,8),(12332,8,9),(12182,8,10),(12468,8,11),(11830,8,12),(6184,9,9),(12174,9,10),(12378,9,11),(11954,9,12),(6796,10,10),(11706,10,11),(13065,10,12),(6559,11,11),(10965,11,12),(0x773c1,11,48),(0x38797a,11,56),(7313,12,12),(0x116c88,12,34),(0x25daf,12,56),(0x1cdec,13,51),(0x87ee3,14,60),(0xb3218,15,34),(0x47aa2,16,34),(0x77cb1,16,46),(0x510bc,17,46),(17466,19,34),(0x1bb51,19,46),(0x1a976,19,56),(5135,20,46),(0x2e31d,20,60),(86367,21,46),(82788,21,60),(0x36fac,23,34),(0x20d5cf,24,36),(0x96a93,24,47),(59981,24,51),(23175,24,57),(0x7400b,24,60),(0x8bb10,25,34),(0x111055,26,34),(0x1f065,27,51),(176,29,36),(0x2869d,29,51),(0xaae1d,31,34),(0x7811b,32,46),(96425,33,34),(0x3c10c0,34,44),(0x847d6,34,46),(0x28265e,34,47),(0xceb41,34,48),(0xbbac6,35,48),(0xad27b,35,53),(0x10f3a2,35,54),(77802,35,56),(0x1a39ea,35,58),(0x8f56b,36,48),(0x67d5f,36,51),(0x323673,36,53),(0x15d9d5,36,54),(0x55eec9,36,56),(0x2d1f39,36,58),(0x1ae90a,36,59),(42796,40,51),(41224,44,44),(0x60c75,44,46),(0xbaf24,44,47),(0xc7bfe,44,51),(0xa48b2,44,54),(0xa882a,44,57),(0xb8e89,44,59),(29780,44,60),(0x81587,45,51),(0x3aec1,45,54),(0x8dcc7,46,47),(31062,46,59),(0x1dbe9,47,61),(0x41a00,51,52),(0x124958,51,53),(0xafb74,51,58),(0xb4d17,53,57),(0x1b6f84,53,60),(88313,54,56),(0x2e117,54,58),(0x17411f,56,57),(0x3db50,56,59),(57843,58,58),(0x124644,59,60),(51299,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(707,![27,3,-16,29,40,-27,-27,21,0,1,-29,24,-29]),(713,![3,7,40,4,28,-2,-2,-29,-3,-3,-21,-10,20]),(1847,![20,-7,8,27,-15,-15,-15,27,-12,-8,15,-16,40])]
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
theorem conclusion : AffineWireTree.Solves t12819 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12819

namespace W113Vega13.C00.N12820
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12820
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12820.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x35b13844d90c3ccc029dc,0x1100120111100,[.raw 2 0x17df55f 14 0x13501340131012e012c0a013a02]⟩,⟨2,0x7cd548a42d868aab4c604,0x110201000011,[.raw 2 0x35fdff5 22 0x13d02012a01290128012701261421141a461801af11]⟩,⟨2,0x9817bdc5f1dd7a4a2e07e,0x110101010021,[.raw 2 0x35dddfd 25 0xf3d14380a350a340a2e28240a2202200c1d06193715013902]⟩,⟨2,0x4d5e509b1d75c45a5cfd8,0x11012000011,[.raw 2 0x3d77ff5 23 0x13a020a390a330531142e142c041a0219021202101913]⟩,⟨2,0x8f26e5a939af476a1196a,0x21011000011,[.raw 2 0x3f75ff5 23 0x13a02053b05390f380a33142e322206180210020e1913]⟩,⟨2,0xc87691224d0ee9985fb3e,0x110102000011,[.raw 2 0x35dfff5 34 0x13d0201963c0f3a4638053401913301a52e0f2c022601aa2354196018220e01e119]⟩,⟨2,0x62d1bb5c003aec3c2c7de,0x110021000111,[.raw 2 0x35fdfd5 10 0x12d02013b0135013406]⟩,⟨2,0x31f99e8e1091b5e0d4208,0x100102111100,[.raw 2 0x37df55f 29 0x233c0a340a331e2e372c0a240a2304210220041f041a06124619012b02]⟩,⟨2,0xc7727560927e69b1d08a,0x1100102111100,[.raw 2 0x17df55f 23 0xa390a330531142e142c041a0219021202101913013a02]⟩,⟨2,0x23d6eb82404751a3c0614,0x1120100111100,[.raw 2 0x17df55f 23 0x53b05390f380a33142e322206180210020e1913013a02]⟩,⟨2,0x35d6df64bc9acb7add8de,0x1001120111000,[.raw 2 0x1f5f57f 10 0x13b0135013406012d02]⟩,⟨2,0x43876cb798f42eee41068,0x110101211000,[.raw 2 0x35ddd7f 23 0x1e3d1e3c053a1e34232e052c01290a2216203c13013102]⟩,⟨2,0x52a91ece29567060fff38,0x1102111000,[.raw 2 0x3f5f57f 18 0x13c013a012f012e012c0a0131012e012d06]⟩,⟨2,0x2b15b20513f824dcb0eba,0x110101002110,[.raw 2 0x35ddfd7 6 0x13602013402]⟩,⟨2,0x3798e488563b10f3aa2c8,0x1001010111002,[.raw 2 0x1f7757f 23 0x134021e3d0f3805360a330a31052c06180214020e2313]⟩,⟨2,0x29d69da63fc3db3198a64,0x1011010200111,[.raw 2 0x1d77fd5 31 0xa3b053a05380531053014220416020f040e1413013d013c0134012e012c0a]⟩,⟨2,0x59145f050b3a94c88570,0x1001010121001,[.raw 2 0x1f7777d 10 0x13402013b0138013506]⟩,⟨2,0x500de99b648925fdaba2,0x110101200110,[.raw 2 0x35ddfd7 27 0x193d0f3c0f3b0a380a2c0a220620021502140610040e2317013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12820.length) := [(0x64f031f8a55bdef832fd4,11,26),(0xb73080401765f1952bc58,11,33),(0x42e7f017b84b0cde47334,13,14),(0x4bfbb44ba742e7c74aa20,13,18),(0x1137f2f813a98ff35df00,13,29),(0x81665028d9ec14f47567c,13,52),(0x9f031d3cfffe5788b5a7c,14,14),(0x81b1e7692dd4610f3f3f8,14,60),(0x8efa6b8c77f80704629d8,15,15),(0x1832e59a8f8bf5dfcc25c,15,51),(0xc6a54339792a8f54d75ee,16,56),(0x1235307c4bc0a2f3e5720c,17,44),(0x1a579a337df4820c4e5b3e,18,46),(0xb5d2cd89d2df6d962229a,18,52),(0xd2671a04d9d152e1fa414,18,56),(0x14a96b6dd391c3042e5252,18,60),(0x1edf29a0dec7b3f85d25c6,19,56),(0xff4b608b4a60dd7d6ba70,21,35),(0x143197f890a9061fca5a64,21,46),(0x15f3e85739bd055ee139c8,21,61),(0x221213b7c843993dce5d38,22,35),(0x5221f3857d36e7465be18,22,44),(0x475a44d1e395c75cf17124,23,34),(0x805afa770b50cdf564412,23,46),(0x262f7f66e71f3630f9236,24,38),(0x70418ffa2f7cafa2403e,24,40),(0x66d3cabb81c9e32df5cf4,25,47),(0xed2a6c5c7ed4f98795d34,25,55),(0x319f2b035e2dcc4d8fa490,26,35),(0x19189900dae2c605bdebc,26,52),(0x3f16a4f4b08b57d1c8222,26,56),(0x89a560a233739835cadb8,26,60),(0x9b57db2cf728878afcd0,27,53),(0x3e317b9813de4d9d72c44,27,60),(0x94c3e953663cc2acc2fb8,28,44),(0x21ec9493643260194830a0,29,44),(0x29aae33bcafcbb2c94280,29,45),(0x10d2f38b81290ef28349fc,29,50),(0x205aaff0f887bd9a08dba0,29,52),(0x1380e44ca4b675f188b6ac,29,53),(0xcb321aff0478a8d54d5c2,29,61),(0x1ee06b9a957faf3686eea8,30,34),(0x1042276cb50330f2a12f4,30,46),(0x5a3db388f5682c0fd2b14,30,51),(0x1ddab8b74c8eba08c2460,31,34),(0xd918fe89064a20a26bf66,31,55),(0xef434c0fe8646fb1ef838,31,56),(0x977125d8da9166176dc18,32,46),(0x43b460549db5ea4ae94,32,61),(0x37be95cbc7f12ff8c76da0,33,35),(0x2fc7489129f90169dc282e,33,46),(0x677a0735bbccaf51c7018,33,53),(0x33c2eda681a445854e0e,33,60),(0x39e9980c696b189c87f68,33,61),(0x3a4ba5e25b13781a9c9fa,35,39),(0xd6446af21aef63a99291,38,44),(0x75b45b97c2681c7d390,38,51),(0x126a89c56f410cc855fbd,38,60),(0x6741ae94ea4f4a8bd27c0,38,61),(0x1dfd20324c86c9c31206d,39,46),(0x18b809116d7c43d77297e,39,60),(0x6a3d29952932a95f48d6,40,46),(0xc710a2fa8e3fe7dfae57,40,51),(0x140384e3b58b51239e888,40,52),(0xab79f129228d48f66b8e,40,60),(0x2278b0d6e8ca4605031d1,41,46),(0x3cd7169aaa15932815a6,41,51),(0x4c8b4cd58f76080e5135,42,44),(0x7001c5d86627b8604a2b,42,46),(0x18c057531176a2b745055,42,58),(0xc6a6b0b7075217cf0117,42,60),(0x2531c5202140a27b23445,53,53),(0x29f273f5c9918f7f620b3e,58,58),(0x1f03e7b17b8a4c4ec513a2,59,59)]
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
theorem conclusion : AffineWireTree.Solves t12820 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12820

namespace W113Vega13.C00.N12825
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12825
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12825.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x282ee61d8089fdafffd130,0x110101010002,[.raw 2 0x35dddff 8 0x13b020131020304]⟩,⟨2,0x1ff2655ed56b79d554ac3e,0x110101011002,[.raw 2 0x35ddd7f 8 0x13b020304013102]⟩,⟨2,0x456a18ab756c584d3b70b8,0x111021000011,[.raw 2 0x357dff5 27 0x13202053919370a3505340530142e0a240820021a041910183217]⟩,⟨2,0x933171986df390becc770,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1819e9e919e452d860d906,0x111001020011,[.raw 2 0x357dff5 27 0x13a02053919370a3505340530142e0a240820021a041910183217]⟩,⟨2,0x5db8c109a4f8c2f16162e,0x110101000112,[.raw 2 0x35ddfd7 21 0x53b0f370a360a33052c061d0214020e1911013402]⟩,⟨2,0x12046981e1b644d712a4d4,0x1000120111100,[.raw 2 0x1fdf55f 27 0x53919370a3505340530142e0a240820021a041910183217013202]⟩,⟨2,0xaf29ee06d28618947e0d0,0x1000110121100,[.raw 2 0x1fd775f 27 0x53919370a3505340530142e0a240820021a041910183217013a02]⟩,⟨2,0xcf7da4a88dbb7a9a3b382,0x110010001112,[.raw 2 0x35f7f57 10 0x13802012f012c012b06]⟩,⟨2,0x15c9abf78fe2d57c2936e0,0x110101002110,[.raw 2 0x35ddfd7 6 0x13602013402]⟩,⟨2,0x8d760fe2185ea74275052,0x1001010100112,[.raw 2 0x1f777d7 8 0x13102013b020304]⟩,⟨2,0x1351b65170208c4f67b640,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013b02]⟩,⟨2,0x7f8b6c1eed3c5d996aee4,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013602]⟩,⟨2,0x1048f54fd04eb00c17de4,0x100120111100,[.raw 2 0x37df55f 10 0x1350134012c06012b02]⟩,⟨2,0xdac0c47eb3f285c2e895e,0x1001020111001,[.raw 2 0x1f7f57d 10 0x134020135012c012b06]⟩,⟨2,0xcd320520b9b76be48dae,0x1011021000011,[.raw 2 0x1d7dff5 10 0x12b0201350134012c06]⟩,⟨2,0x6e94e63cfb2aca652ebc2,0x110210001110,[.raw 2 0x35f7f57 10 0x13502012f012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12825.length) := [(0xb7908574f3809c59b1b1f4,9,25),(0x5b6d5752dc431f84f3c9ac,11,17),(0x19f8ffb1fc7be8f720e0a,13,54),(0x272eaec588f20eca8c1aa4,14,25),(0x2f7531e270acae0f3fa4ec,14,35),(0x110e4c8249791381868e46,14,46),(0x5522a9e95827aedc662f40,14,50),(0x5a27adb00b335212195244,14,54),(0x5e050e7873cf822dd80b44,14,55),(0xc3fb9a695cb7da0da7994,15,46),(0x7bfdeed68645f70003c084,15,55),(0x48821270927f99c9401e0c,16,46),(0x44941c3f69c4e000de38c8,16,54),(0x6ada92f4cce6de9f881c7a,17,55),(0x1f14cee4f3ddaf8c1f0ac8,18,35),(0x3a79d79040a39a110fc17e,18,46),(0x87853d86bf3938100f9ee,18,56),(0xa27293952499c20eb8dd24,18,58),(0x86a2c92ac8e2ca0411070,19,54),(0x56c81448e10cb85f33c490,19,58),(0x79c9370556ea05d335a4,20,43),(0x2919a837825fe2c485a506,20,57),(0xc3c15eb4bb1fb8feddb0,20,59),(0x1be3d3e51e071b566ef09c,22,46),(0x787c7847566a58b3c4a12c,22,55),(0x2879354d599a4a2648651a,22,56),(0x3ec3c7ea759ed7b0427510,23,34),(0x33aa197f74ef38ee88bf38,24,24),(0x12dd730fab6994f47f542,24,39),(0x4f372e67805786e1ee1c8e,24,47),(0xb4a10b8b95f174a373ae6,24,57),(0x28536e183d9632115ea920,25,34),(0x33b26bf9e0ff80ce9ef0e0,25,58),(0x5198e33fe9a089eddbf4fc,26,35),(0x1b7a0993e29c9d3507aac4,26,46),(0x40201cb2bced6300ddc0ce,26,56),(0x2b443fd5b25cb7216f1d66,29,43),(0x2efc2174b21cb51ed6b8c6,29,44),(0x10133dbe9d2969c9a32d02,29,46),(0x112a2d62c73e752a939e062,29,54),(0x7775dfd987cf5ddba6e9f6,29,55),(0x2491f226ffb6c4bef4eac6,29,57),(0x185af49a7f0c498a5755ce,29,59),(0x39d0444a5be9355b88b15c,30,34),(0x2f873b92c6898c27e9a164,32,34),(0x7c7fb42d9a10fd4cadbea,32,39),(0x27dd7a6bea7a9442509fc,32,53),(0x3457ad894da67535378b18,32,55),(0xa8fd8e7ffb627d3475174,32,57),(0xb9384d8d25095e0bc7510,33,46),(0x3d0ed134dcc00fc030319e,33,54),(0x1c1367c41ec8e3a15ff628,35,39),(0x12860589650e4dc07e44062,35,56),(0x21760263d7a88646f5a,38,39),(0x139c44949a89c892b468e4,38,47),(0x8de1ea51389e05c72224b,38,50),(0x190f06472dc1e57ebc89c3,38,54),(0x48cae66e2713911d0df1f,38,55),(0xe7df22b3bfaea7a296130,39,43),(0x95173ed4b8ac8a00d5df9,39,50),(0x46735f786d10189418720,39,51),(0x15631019784c606a5a29,39,54),(0x13e3932a4f507b7b96825,39,58),(0x46bfdb2f79ccc14afbbc2,40,43),(0xa36bfb09577f7ecdb0d1,40,46),(0x1c7d026138c0733ba2ec3,40,51),(0x1371ff7ade61ddd7818ac7,40,59),(0x187bb94b9f91d6b10e509,42,54),(0x923faae4e2ff7ddbe6be8,42,55),(0xbe3a69d5c34fdcc93d664c,46,56),(0x187e3ad73b739441b5216a,48,59),(0x4d184b680237f1cf46659f,51,53),(0xb7088955d7fcb0ec12a2ee,55,58),(0x979af469d3d13a8024f65d,56,56),(0x2e0a049165219eb9ff9f22,59,59)]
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
theorem conclusion : AffineWireTree.Solves t12825 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12825

namespace W113Vega13.C00.N12826
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12826
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12826.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xd72e833f5c2c5645efe6b036,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xc1ba0768095595536c05480e,0x110101010021,[.raw 2 0x35dddfd 19 0x5380537052e0a240220061d02190f0f013b02]⟩,⟨2,0x9656b2b22c55491eff9f99ae,0x111021000011,[.raw 2 0x357dff5 27 0x13202053919370a3505340530142e0a240820021a041910183217]⟩,⟨2,0x13e6488910a4f6e1a2507215e,0x1001010101120,[.raw 2 0x1f7775f 19 0x13b0205380537052e0a240220061d02190f0f]⟩,⟨2,0xf64362e513ea5750c5533b7e,0x111001020011,[.raw 2 0x357dff5 27 0x13a02053919370a3505340530142e0a240820021a041910183217]⟩,⟨2,0xf0d8a142d17275bce3033c0e,0x1000120111100,[.raw 2 0x1fdf55f 27 0x53919370a3505340530142e0a240820021a041910183217013202]⟩,⟨2,0x739f370998a7922c86a989a8,0x1000110101120,[.raw 2 0x1fd775f 8 0x13b022404013a02]⟩,⟨2,0x90f75e6f3807e2a8010df7c4,0x1000110121100,[.raw 2 0x1fd775f 27 0x53919370a3505340530142e0a240820021a041910183217013a02]⟩,⟨2,0x7c1b545cefa952573a5495fa,0x110101210001,[.raw 2 0x35dddfd 27 0xa3905370533052f052e052c0f2b0a231e220620041d1417013b02]⟩,⟨2,0x7de2d4d9a9c30de156aff28c,0x1001010201110,[.raw 2 0x1f77f57 27 0x13b020a3905370533052f052e052c0f2b0a231e220620041d1417]⟩,⟨2,0x11c04553f4eae74dd51a784,0x1011021000011,[.raw 2 0x1d7dff5 10 0x12b0201350134012c06]⟩,⟨2,0x4126c6177a679ab6f7a9c016,0x110101002110,[.raw 2 0x35ddfd7 6 0x13602013402]⟩,⟨2,0x7a1e44842d374a809683401a,0x110010001112,[.raw 2 0x35f7f57 10 0x13802012f012c012b06]⟩,⟨2,0x938d3fed1b18b139dbcdaea4,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12826.length) := [(0x1f08db170c05fb5d538421b9a,13,46),(0xc7e49de49933c62d83d25280,14,25),(0x1de69b689a078084b7c1b3038,14,35),(0x3252ef24d3c732bc1aa2af2b4,14,46),(0x16c8b280b5a3d068c39683c76,14,50),(0x33409ac30eef0a99e7072b4aa,14,55),(0x1a98a56eb8908c50f0403d630,14,56),(0x1b4f3b67aad636ca94d64a9c,14,57),(0xec8ccc8fa67419277127804c,15,51),(0x1871191ee3964a775316974c6,15,55),(0x80c523c0c87fe194004f928,17,18),(0x658138ce2d5922118d2c407c,17,44),(0xd1340560490d64930dcde404,17,57),(0xbee3e9f497b5209438deb91a,17,59),(0x980d94447ce2ce6a266fd0fa,18,46),(0x10a7f3c368fc9e9e13e922f56,18,55),(0x58c15aa3c89684852984594,18,56),(0x3ee92c869d3bf00522b8d31d8,18,58),(0x2d8df1ac7d48d701c53d9fce,19,44),(0x17b952c5f53a054d255667b6,19,55),(0x275949af8898fd6c555bb58,20,39),(0x2275d610bbf2f62336a636fa,21,50),(0x185c2c534b34a2ad20b662e0e,22,57),(0x10b441b336e45e92d7d464b50,23,24),(0x145268c95cc08a53815a8eb2,24,39),(0x26f26a8feb98d2ed16c9675ba,24,47),(0x2269297743279daba6e946b7a,24,57),(0x19fc2b42765cacebb354b7538,25,34),(0x2b2b631fd533b5612b3a853a,25,51),(0xbfd2b63864fea066c6cdc4b0,25,58),(0x33129a99f85de2700d065afd8,26,35),(0xc0c8ddc0c7f9138876f70ebc,26,46),(0x1bbde85e9fc59c7f91d10c350,26,51),(0x3356e56c7579965dcd36b9e02,26,55),(0xbbd2f5d8118d23fc4f3df372,27,54),(0x2d2b2e8979c33e2e9ccb6bd24,28,55),(0x12dbd75e56d884abed415fe6c,29,29),(0x390abc1bc41f7f7bb4aa95c,29,41),(0x175c419115afb9714baab3aac,29,43),(0x3e5bede6bd8e48ad1a5731502,29,44),(0xc6a082706ae2dabdebf936f8,29,46),(0x388d2bdde903e3bc1e4099b0,29,55),(0xed02ee2f0ec84d624e56a3be,29,57),(0x1f9e5913e4fa48bdfe93b041c,30,51),(0x6151a3440b44e9b8b54fa72,32,39),(0x1e7928d662325dd103db3305c,32,51),(0x150950d3629c04d0d463bbdf2,32,53),(0x1aea7add51a84f4f3c7ab8f72,32,54),(0x2519c8a5aefab1456bd6231f6,33,46),(0x4d9bf59b456bde0f1ef0bbb2,33,51),(0x418eeca7cc6d6887219b7d780,33,55),(0x2acd7c27f246451e5eb6f88c,33,56),(0x1552b7b89b77fd6abb216560,34,41),(0xf33bdbe294cbffef4c8ea686,35,38),(0x9687e84a90f8ccc6df0a5f7a,35,39),(0xa1cf7c60f6a3d00f010f964a,35,40),(0x1235beb20afd5f84989e5ccac,36,38),(0x5246b330a65ad2e29685aecf,38,47),(0x1f862429c57a507d4c471d3a,38,54),(0x2f0374f9f0cc88e9ea425115,38,57),(0x1a12e1b1c82d7128be4d4d48,39,43),(0x17c0bcdb011d2bd1e0e1e67,39,44),(0x477b755e8e6772d254e2c93c,39,59),(0xd640b5bd9276b6851b8f3b4,40,43),(0x6a5806717e8b03b044a6fdf1,40,51),(0x1f5c490e66bd391cc8420c83,42,43),(0x7204d8bfe2de6d54c1ec609,42,53),(0x18a552cbcf53824662edf998,42,55),(0x7c25c787865155d4a09b27653,43,50),(0x2171f36910b10ccf5bd4f326,44,44),(0x1accc48e7ea5a41833a737b9f,46,47),(0x1fb3c415e1010e82e1acff47f,46,56),(0x1a2da946ea3cce2540fb7b794,46,58),(0x15cb04fece96e5876aff5bf47,47,57),(0x5ff6c76e79addb39af8aaef8,51,57),(0x3d1554666bd56ba180ce5913c,52,52),(0x21591975ad695071ed11b0078,56,56),(0x40318fc967ff3a73c96d86d0a,59,59)]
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
theorem conclusion : AffineWireTree.Solves t12826 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12826

namespace W113Vega13.C00.N12827
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12827
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12827.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x23518648498ce,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x19c7e1e9d37fa,0x1000120111100,[.raw 2 0x1fdf55f 27 0x53919370a3505340530142e0a240820021a041910183217013202]⟩,⟨2,0x2af87a5e87606,0x110101000112,[.raw 2 0x35ddfd7 19 0x53a0a37053605330220061d020e0f0f013402]⟩,⟨2,0x1a0cc2c3aa02ba,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0xa3ebccd711bee,0x1001210101100,[.raw 2 0x1f7775f 21 0x13a02090405380537052e0a240220061d02190f0f]⟩,⟨2,0x194548c4dfce3c,0x110201010011,[.raw 2 0x35fddf5 21 0x5380537052e0a240220061d02190f0f013a020904]⟩,⟨2,0x3855f858abd60,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013a02]⟩,⟨2,0x1c052f023854f0,0x111021000011,[.raw 2 0x357dff5 27 0x13202053919370a3505340530142e0a240820021a041910183217]⟩,⟨2,0x119fc954ab10,0x110101002110,[.raw 2 0x35ddfd7 6 0x13602013402]⟩,⟨2,0xcc77d39713a1c,0x110020001111,[.raw 2 0x35fff55 23 0x138020a3a0532052e052c052b0a23041d021904180a13]⟩,⟨2,0x31f64bfdf9d3a,0x100120111100,[.raw 2 0x37df55f 10 0x1350134012c06012b02]⟩,⟨2,0x288384abfb01a,0x110010001112,[.raw 2 0x35f7f57 10 0x13802012f012c012b06]⟩,⟨2,0x823b9fe671abe,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x106c78784faf80,0x1001010111002,[.raw 2 0x1f7757f 19 0x13402053a0a37053605330220061d020e0f0f]⟩,⟨2,0xa399191006284,0x110102001110,[.raw 2 0x35dff57 10 0x136020134012c012b06]⟩,⟨2,0x2c7d807857804,0x111101211000,[.raw 2 0x355dd7f 21 0x53a05360532052e1423041d021c04180a11013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12827.length) := [(0x6dcb7562930c04,4,47),(0xf3c819eb04be8,9,24),(0x1d3f18baefcdbda,10,58),(0x5214c603cd2c8,13,35),(0xcad8587be62c2,13,47),(0x1b7562b5953992,13,51),(0x26f4ac03c0d26,13,54),(0x218a47ac77c58,14,14),(0x633a9923447ec,14,17),(0x58364316b86680,14,54),(0x28088c12ad9426,14,55),(0x1516d5b83cfaa0,15,51),(0x22bcaee52403ec,16,35),(0xbe81e38f5b668,16,55),(0x31373e8e0d4fa,16,56),(0x6cc707c6dddac,17,17),(0x1a7ad22b9a7990,17,56),(0x94bd8d0cdb628,18,35),(0x1163f995c631fe,18,46),(0x1b4e4f375d0350,18,56),(0xd170b2018bf38,22,44),(0x6ef3251fadce0,22,55),(0x8f63675193dcc,22,57),(0x14bc1af3f1b1c8,22,58),(0x1cae10ba57164,24,24),(0x49bed85933d30,24,47),(0x773278a2c8e4d8,24,58),(0xd8400ab7bdd14,25,29),(0x3c5e4af06b30c,25,35),(0xa75b6a78bce4a,25,46),(0x1be9a7b0e79d90,25,51),(0x7f884cdce4a580,26,35),(0x1f099577e3880c,29,29),(0x21a759fb1771a8,29,33),(0x10b152f3b442e2,29,44),(0x9a18274393d1a,29,47),(0x43f0ea302f987a,29,51),(0x272ab016ba0334,29,54),(0x576701ecea69fe,29,55),(0xf8c7d496b7e68,30,35),(0x2a2d9fbb6d134a,32,47),(0x141ff39e94bf90,32,51),(0x59679d6520a1ac,32,54),(0xe5dd1e01b1dea,32,56),(0x184e1722bbfac2,32,58),(0x4a3bd33816385c,33,34),(0xaa210ecea9ecd4,33,35),(0xb975f18f3432c,33,46),(0xa93b7c152ca62,33,47),(0x106ed8fed707b6,33,55),(0x5ab215a8d0f26,35,39),(0xd736861b63982,35,40),(0x10b62ea735a578,35,41),(0x356ffdb6a0e47,39,43),(0x3fd29880c8f47,40,43),(0x1968430974c7a,41,51),(0x50496efaf3e7,42,43),(0x33abd049b97c6c,43,43),(0x5bd1126d5f279,43,50),(0x161b0d2d6424cf,44,47),(0x2562c336180ff2,44,54),(0x338a7467efa83c,46,46),(0x4ca83ba08928ff,46,47),(0x2f139ef2f5c296,46,54),(0x767ebc1304df39,46,55),(0xcc1cf2aa38ec72,46,56),(0x63bf069f86b924,46,58),(0xf002f837a45dd,47,57),(0x522f2739ee9175,48,58),(0x380f855a268d7f,51,53),(0x26e92085d758c4,51,57),(0x30282a5774926,54,54),(0x527d3d803176b6,54,56),(0x5e9bc88d2dcf58,55,55),(0x7b64554c7ae3b6,55,56),(0x8b69969c86f2d6,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t12827 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12827

namespace W113Vega13.C00.N12828
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12828
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12828.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x22d01,0x111021000011,[.raw 2 0x357dff5 19 0x1320205380537052e0a240220021906180f0f]⟩,⟨2,0x3e5fc,0x1000120111100,[.raw 2 0x1fdf55f 19 0x5380537052e0a240220021906180f0f013202]⟩,⟨2,96457,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201360134012c06]⟩,⟨2,0x385cc,0x1001010111002,[.raw 2 0x1f7757f 34 0x13402233901aa373c362d35018c3314301e2e642c2d2b012a501d02180a0e02a21b]⟩,⟨2,24920,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013602]⟩,⟨2,0x1bea1,0x110101002110,[.raw 2 0x35ddfd7 6 0x13602013402]⟩,⟨2,76913,0x110010001112,[.raw 2 0x35f7f57 10 0x13802012f012c012b06]⟩,⟨2,58437,0x110120001110,[.raw 2 0x35dff57 10 0x135020134012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12828.length) := [(12254,0,0),(24092,0,1),(24668,0,2),(24501,0,3),(24059,0,4),(24320,0,5),(24211,0,6),(24444,0,7),(24574,0,8),(24125,0,9),(24644,0,10),(24226,0,11),(24104,0,12),(0x2fb87,0,46),(12375,1,1),(24300,1,2),(24303,1,3),(24507,1,4),(24330,1,5),(24479,1,6),(24424,1,7),(24096,1,8),(24341,1,9),(24132,1,10),(24650,1,11),(24366,1,12),(11786,2,2),(24033,2,3),(24967,2,4),(24558,2,5),(24446,2,6),(24152,2,7),(24260,2,8),(24952,2,9),(24206,2,10),(23900,2,11),(24920,2,12),(12120,3,3),(24648,3,4),(24441,3,5),(24399,3,6),(24257,3,7),(24297,3,8),(24639,3,9),(24247,3,10),(24231,3,11),(24645,3,12),(0xd6216,3,34),(11961,4,4),(24222,4,5),(24333,4,6),(24521,4,7),(24390,4,8),(23895,4,9),(24451,4,10),(24803,4,11),(23953,4,12),(16276,4,57),(12156,5,5),(24353,5,6),(24392,5,7),(24419,5,8),(24268,5,9),(24372,5,10),(24524,5,11),(24266,5,12),(12185,6,6),(24437,6,7),(24268,6,8),(24290,6,9),(24290,6,10),(24466,6,11),(24345,6,12),(12124,7,7),(24241,7,8),(24592,7,9),(24210,7,10),(24374,7,11),(24574,7,12),(12251,8,8),(24569,8,9),(24389,8,10),(24167,8,11),(24583,8,12),(11911,9,9),(24669,9,10),(24499,9,11),(23816,9,12),(12147,10,10),(24246,10,11),(24640,10,12),(0x117be6,10,47),(0x5a497,10,54),(0xde7b0,10,55),(12043,11,11),(24542,11,12),(11894,12,12),(22734,13,47),(0x3e47b,13,54),(0x38507,13,55),(0x8ee4f,13,57),(0x45571,14,55),(31814,18,29),(0x24939,22,46),(62060,22,55),(0xd0de4,24,34),(0x1d4dd5,24,36),(92988,24,43),(0x1185ec,24,47),(0x254f5,24,50),(41778,24,51),(0x422f1,24,57),(0xdff0e,25,34),(47733,25,35),(0x5f3be,25,46),(0x6ad46,25,57),(19954,28,46),(0x35b59,29,29),(0x7cd4c,29,44),(0xdd0ca,29,46),(0x808d1,29,47),(0x20abc,29,51),(0x149482,29,55),(45940,29,57),(0x12ddfd,32,34),(0x1fdd0,32,36),(0x19e1f,33,46),(0xa0241,34,44),(37434,34,48),(0x3dc31,34,51),(0x18e05,34,52),(0x785fd,34,55),(0x135eb6,34,56),(40044,35,39),(0x36d111,35,46),(0x31c272,35,47),(0x188f9f,35,50),(0x3bb376,35,52),(0x259e48,35,54),(0x18c81e,35,55),(0x1c3ea5,36,46),(0x22901,36,56),(40660,39,43),(10795,39,56),(20543,40,55),(3460,41,55),(0xc4260,43,51),(0x55059,43,52),(8383,43,55),(0x1c2f0,43,56),(0x8d945,44,50),(0x1777af,44,54),(0x146776,44,57),(0xce13c,46,46),(0x8a37d,46,47),(89851,46,48),(0x3172e,46,52),(0x188748,46,56),(0x14c6b3,47,56),(0x1e434,48,48),(0x197513,50,50),(0x9873f,51,53),(0x3c60a,51,56),(48059,53,53),(0xc1739,53,56),(0x15b1d5,53,57),(0x39a51,54,57),(0xd4d36,55,55),(0xc7ddd,55,56),(0x66328,56,57),(0x4c2af,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(923,![13,-10,17,-3,-16,-14,-4,-15,-7,19,-20,40,20]),(165,![29,-40,7,2,-13,1,-14,-7,24,6,17,-23,3]),(509,![15,0,-40,-18,30,10,4,-12,-11,33,-13,-19,33])]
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
theorem conclusion : AffineWireTree.Solves t12828 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12828

namespace W113Vega13.C00.N12834
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12834
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12834.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3f07426,0x1001010111200,[.raw 2 0x1f7757f 21 0x13c02053b05380f370a360a330220061d021b1911]⟩,⟨2,0xb703f23,0x2110010000111,[.raw 2 0x35f7fd5 8 0x13b020138020304]⟩,⟨2,0x4a8f64d,0x111021000011,[.raw 2 0x357dff5 23 0x132020a370535053405300a2e052c0220021906181413]⟩,⟨2,0x7807880,0x2100100111100,[.raw 2 0x37df55f 8 0x13d020304012b02]⟩,⟨2,0x49f0856,0x1200100111100,[.raw 2 0x1fdf55f 8 0x13d020304013202]⟩,⟨2,0x49f84a6,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013602]⟩,⟨2,0x804f364,0x1001010111002,[.raw 2 0x1f7757f 21 0x13402053b05380f370a360a330220061d021b1911]⟩,⟨2,0x84222b,0x110101002110,[.raw 2 0x35ddfd7 6 0x13602013402]⟩,⟨2,0x7d5e70d,0x110102001110,[.raw 2 0x35dff57 10 0x1360201380134012d06]⟩,⟨2,0x4462808,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xfa76a1,0x1000010200111,[.raw 2 0x1ff7fd5 27 0x13702053c0f3a0f380a3505340f320a2e0a220820041d081c2317]⟩,⟨2,0x1327fab,0x111201011001,[.raw 2 0x357dd7d 27 0x53c05340a330532052e061d021c02180a03141301380137013506]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12834.length) := [(0x5d955,0,0),(0xbae0a,0,1),(0xbac72,0,2),(0xbb070,0,3),(0xbaff0,0,4),(0xbaf3d,0,5),(0xbaa16,0,6),(0xbaeca,0,7),(0xbadeb,0,8),(0xbad97,0,9),(0xbb0fe,0,10),(0xbb0b7,0,11),(0xbad36,0,12),(0x5d702,1,1),(0xbaea8,1,2),(0xbae72,1,3),(0xbae40,1,4),(0xbaef3,1,5),(0xbae48,1,6),(0xbaf4e,1,7),(0xbaec1,1,8),(0xbae07,1,9),(0xbaf76,1,10),(0xbaea3,1,11),(0xbae7a,1,12),(0x5d79e,2,2),(0xbae82,2,3),(0xbae1a,2,4),(0xbaede,2,5),(0xbafa3,2,6),(0xbaf08,2,7),(0xbaef7,2,8),(0xbae0b,2,9),(0xbae84,2,10),(0xbadc3,2,11),(0xbaec0,2,12),(0x5d73b,3,3),(0xbaea4,3,4),(0xbade0,3,5),(0xbaee1,3,6),(0xbae0a,3,7),(0xbae6b,3,8),(0xbafc9,3,9),(0xbadb2,3,10),(0xbae2f,3,11),(0xbae4e,3,12),(0x1b56b1b4,3,46),(0x5d74a,4,4),(0xbae71,4,5),(0xbae92,4,6),(0xbae92,4,7),(0xbae8d,4,8),(0xbaf2d,4,9),(0xbaeb8,4,10),(0xbae1f,4,11),(0xbae0c,4,12),(0x2b673140,4,34),(0x5d6df,5,5),(0xbb025,5,6),(0xbadec,5,7),(0xbae6f,5,8),(0xbb01c,5,9),(0xbacf1,5,10),(0xbad9e,5,11),(0xbaecc,5,12),(0x5d5c6,6,6),(0xbaf3f,6,7),(0xbaee8,6,8),(0xbab0f,6,9),(0xbb11c,6,10),(0xbb225,6,11),(0xbafbb,6,12),(0x5d6dc,7,7),(0xbae5b,7,8),(0xbaf75,7,9),(0xbad2e,7,10),(0xbae9b,7,11),(0xbaf38,7,12),(0x5d74b,8,8),(0xbae88,8,9),(0xbae3d,8,10),(0xbaeaa,8,11),(0xbaeed,8,12),(0x5d5fa,9,9),(0xbb149,9,10),(0xbb0f2,9,11),(0xbae6b,9,12),(0x14d4beb,9,55),(0x5d5da,10,10),(0xbacf5,10,11),(0xbaeb0,10,12),(0x5d580,11,11),(0xbad97,11,12),(0x5d74c,12,12),(0x1a69d84,24,47),(0x69d3f6e,24,55),(0xe4c2aa1,24,56),(0x3bfefde,25,47),(0x248fe54,25,56),(0x30031a6,29,29),(0x49ae14c9,29,34),(0x29450a51,29,43),(0x4e6657b,29,51),(0x38f3ebc,29,54),(0x17fa1b0,29,56),(0x1933a0f3,29,61),(0x862ef44,32,34),(0x87d913c,32,43),(0x1ee11262,32,47),(0x9d91029,32,58),(0x3ae78644,33,34),(0xd26d270,33,46),(0xa09f0915,34,35),(0x9ff42a22,34,44),(0x12cbdc94,34,48),(0xd7c11ff8,34,53),(0x1242a47c2,34,55),(0x1781498fb,34,60),(0x1a387e4a,34,61),(0xa39a4479,35,43),(0xa490b224,35,46),(0x1e9ed67e,35,53),(0x40c14f9d,43,48),(0x3c519e79,43,55),(0x269159d5,43,61),(0x185c4881,44,47),(0x827d6ae2,44,54),(0x26f85a64,46,47),(0x38f47a69,46,48),(0x87cdbb9,46,51),(0x20ac93cc,46,54),(0x224a6d54,46,55),(0x37b1ccdd,46,57),(0x16727a96,46,59),(0x2647540d,46,61),(0x69aed0c,47,48),(0x674fa58d,47,52),(0x2e711b16,47,53),(0x6338dac,47,56),(0x803241d,48,50),(0x26e423f2,48,53),(0x3d8fee45,48,56),(0x44b643de,48,58),(0x3b4b79c1,50,57),(0x30d857,51,52),(0x8035fe2f,51,53),(0x3c89b2c8,51,55),(0x6ac6fea,51,57),(0x2e4159b,51,59),(0x13db78cb,51,61),(0x4434c052,52,56),(0x2deb8e8,53,54),(0x3101214,53,55),(0x117fa237,53,57),(0x7b72857,54,57),(0x620cc0c8,54,60),(0x13eab0c4,54,61),(0x1cb9286c,55,56),(0x17a08d0e,55,57),(0x2dc358a5,55,58),(0x31e79252,56,56),(0x13eea002,56,58),(0x22495efb,56,60),(0x27d7b5ae,57,58),(0x23cf0a3b,58,60),(0x1269f3eb,58,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xca50d,![12,-40,18,-33,-23,-8,-8,14,10,20,12,15,6]),(0xeea7f,![3,20,18,-12,11,-16,-16,-32,-10,9,-28,40,24]),(0x1cf526,![40,-2,-15,10,8,-2,-18,-3,-5,6,6,4,-12]),(0x67b7e,![22,6,-1,-12,-4,-17,40,-9,-1,33,-31,-32,-2])]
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
theorem conclusion : AffineWireTree.Solves t12834 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12834

namespace W113Vega13.C00.N12835
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12835
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12835.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x778757a2edd1a2016f98faa,0x1001010121100,[.raw 2 0x1f7775f 21 0x13c02053d0f37053505340a2e052c0220081d0f11]⟩,⟨2,0x183cda525e8c94c4b117f76,0x2110010000111,[.raw 2 0x35f7fd5 8 0x13b020138020304]⟩,⟨2,0x7e1a39abf3efaced18ee5de,0x111021000011,[.raw 2 0x357dff5 23 0x132020a370535053405300a2e052c0220021906181413]⟩,⟨2,0x7c37628adc847164fb96284,0x1000120111100,[.raw 2 0x1fdf55f 23 0xa370535053405300a2e052c0220021906181413013202]⟩,⟨2,0x3c92fad078fcd4b939e6f64,0x1001010111200,[.raw 2 0x1f7757f 21 0x13c02053b05380f370a360a330220061d021b1911]⟩,⟨2,0x416b29e72545a417dabefa,0x110101000112,[.raw 2 0x35ddfd7 21 0x53b05380f370a360a330220061d021b1911013402]⟩,⟨2,0xc2ca7a47f639c62cccab128,0x1001010101120,[.raw 2 0x1f7775f 21 0x13a02053d0f37053505340a2e052c0220081d0f11]⟩,⟨2,0x1f7adabb90446c9ab18eacc,0x110101020011,[.raw 2 0x35ddff5 21 0x53d0f37053505340a2e052c0220081d0f11013c02]⟩,⟨2,0x8c0e8f72c4067a7df5d278a,0x110101010021,[.raw 2 0x35dddfd 21 0x53d0f37053505340a2e052c0220081d0f11013a02]⟩,⟨2,0x7ef09adc9f5b24e3e5a6b4c,0x1110010000112,[.raw 2 0x15f7fd7 10 0x13b02013d012f012c06]⟩,⟨2,0xed51c068f9840ad11cb69c,0x1001010111002,[.raw 2 0x1f7757f 21 0x13402053b05380f370a360a330220061d021b1911]⟩,⟨2,0x2290cef20d23ced44bddf70,0x110102001110,[.raw 2 0x35dff57 10 0x1360201380134012d06]⟩,⟨2,0x54de155f2a52309157b4c2a,0x110101002110,[.raw 2 0x35ddfd7 6 0x13602013402]⟩,⟨2,0x13c715671d5a4d26f6ecff2,0x1001012110001,[.raw 2 0x1f775fd 10 0x1380134012d06013602]⟩,⟨2,0x1072d932f1b9307be15da76,0x110101211000,[.raw 2 0x35ddd7f 12 0x13d012e012c022208013102]⟩,⟨2,0x7a778ddd985e3bcc64b2aa,0x1001201110001,[.raw 2 0x1f7d5fd 30 0x6e383737053450334b2f192c0128161d14190a180a150a0d01b919013502]⟩,⟨2,0x59d9dd021a16ecfd486fc4,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020304012d02]⟩,⟨2,0x8b395f1325eaf002727506,0x110210001110,[.raw 2 0x35f7f57 30 0x135026e383737053450334b2f192c0128161d14190a180a150a0d01b919]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12835.length) := [(0x31fcdcb62a6c6419cd9c2a4,11,17),(0x12bc1949c5f49960e46705c8,14,35),(0x71c89f7131bb80d825979c,14,39),(0xe3784e8a642374c4464e912,14,50),(0x5d8e17fb102d3727e0cc35a,14,55),(0x6a066b68ea8fbd6fdde4ff6,15,51),(0xafc6b5e20cd8c46b54a44ca,16,60),(0x55953930f39c25f6793701c,17,35),(0xace5ab5667e7934d5b2e71e,17,46),(0x2644e33a546c2d5d3e0bf92,17,58),(0x2819b15cf0ae97fb0864fd90,18,35),(0x6e64f2b1a365e6a4379717e,18,59),(0x4f1bf3632ab65d57b4b5426,19,59),(0x7f60aaf50f97c0d18d081a,21,53),(0xccd8200e84f961a3075916,21,61),(0xbe4df58b86fc06c9499f658,22,44),(0x1f4ff1f3c2dd7329cab6394a,22,53),(0x2de1447b741e3b05f87c1fc4,22,55),(0x242938e5480d70d7d488f9e,22,61),(0x164d44bcc6e00b91fae634a,23,46),(0xd99205b167b7e4a7f769674,24,24),(0x277b5237bcd95b16d16c76e4,24,36),(0xbeb50e55c34dc09db7182dc,24,46),(0x346ba46be11917c529c9f8a,24,48),(0x533bf3700c0b9386d2d2824,24,56),(0x9f2493c7a5723c28181d278,25,47),(0x431362ba5255fcfb81cfee10,26,35),(0x8da97d9cb15a2875a4338ac,26,46),(0x8d0a447a441f5450154d24c,26,55),(0x3c0e3c0be9b730d550975b6,27,46),(0x458d928f6e7bb9f38b25220,29,29),(0x535e5b71d0e3c28ba3080a,29,40),(0xd93f09caac7180eec31508,29,41),(0x15f615e13ad401ed2ebadf68,29,44),(0x71d3b25aaa7e200b8b4579a,29,46),(0x942c9f158531aeaf4da0528,30,51),(0x12cc932aa7e776b5fbb8e6c,31,35),(0x2fc102e9a925ab840b7c24,31,56),(0x646251e80ff02b83f463ae8,31,59),(0x1ed87c73e1536bd42cae794,32,32),(0x1cd8ebe70d7c814524f7c640,32,53),(0x360fe752327ec765a91fec56,33,46),(0x26ff02a31e403d2ed333c778,33,55),(0x47dee37e92a525574f9e7fa,34,38),(0x7f0e6b84d6a848739a9b12e,34,40),(0x5fe45297db61d2abac09ad8,35,39),(0x19fb7f6e77e9b2c667d508a,38,46),(0x6eaf23af19e48deb22f863,38,51),(0x62707acbd6f04cdbc81c0d0,38,55),(0x134f052176bc6d3c3e2eba0,38,56),(0x1290dd3faa23fc14a152879,38,61),(0x137d016b477efd915e8fbaf,39,43),(0x27d754e1305d7e226ee09cb,39,44),(0x7bc519e8fcdcfcda51e6dc,39,50),(0xfa468cac76b33a40d6c9f4,39,54),(0x3909ac972f981b7befe89c,39,56),(0xaebe1735c6a25f5c8c1b8d,39,58),(0x2996bd867639f9c98baac96,39,61),(0xe3df4e173d6b9d32709e54,40,46),(0x29450fe9a0c40a24fe44256,40,51),(0x23ea22fd811f8d2cb7169c3,40,56),(0x3c80c36ccf5948b490a548,40,57),(0x451286cbf5f7f4e928ba53d,40,60),(0x4085fe85116ff19b3fb9fc7,40,61),(0xd623d10d455357ac294afd,41,51),(0x25ab319346dd70b65fd385c,41,56),(0xe7f9d51108e93fabdc674d,42,44),(0x137d4e2d1bc36692fa482ea,42,46),(0xeacb846f005cae83d04f6f,42,53),(0x1c2f65a34bbb0bd682fbbc,42,55),(0x59098b62b4da7b4a323b2e,42,59),(0xb5e8efef36d299a3c0c9fdd,43,43),(0x6cf50eca6cb368d629c4ef0,43,61),(0x226d356f43a98200054f512,47,52)]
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
theorem conclusion : AffineWireTree.Solves t12835 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12835

namespace W113Vega13.C00.N12836
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12836
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12836.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x5dbb022dc258d74bafe58a6,0x111021000011,[.raw 2 0x357dff5 23 0x132020a370535053405300a2e052c0220021906181413]⟩,⟨2,0x6c9c2f9c0f97ad9646a1fc8,0x110101010021,[.raw 2 0x35dddfd 8 0x13c020404013a02]⟩,⟨2,0x457a5d07152487421c4e258,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x18736c8e379f22cef5c93a6,0x2110010000111,[.raw 2 0x35f7fd5 8 0x13b020138020304]⟩,⟨2,0x42c70185eef80fe0c3b9fd8,0x1000210111100,[.raw 2 0x1ff755f 25 0xa370535053405300a2e052c0220021906181413013c020904]⟩,⟨2,0x14ded692201fc21b5403434,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020138020304]⟩,⟨2,0xb27a338ee564c02939ea7ea,0x1001010101120,[.raw 2 0x1f7775f 8 0x13a02013c020404]⟩,⟨2,0x1533c1c87544324cfe0b230,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013c02]⟩,⟨2,0x7d67ec17651b98a12095cbe,0x1000120111100,[.raw 2 0x1fdf55f 23 0xa370535053405300a2e052c0220021906181413013202]⟩,⟨2,0x94a978f6d448094d78eed8,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2aa095d2a1c5ffd40f03436,0x110101002110,[.raw 2 0x35ddfd7 6 0x13602013402]⟩,⟨2,0x18b1300fea1f625efa8f22,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xb97b3caa9e049fb3541302,0x100120111100,[.raw 2 0x37df55f 10 0x1350134012c06012b02]⟩,⟨2,0x148ccb64e2c769c3e7f79c,0x1001020111001,[.raw 2 0x1f7f57d 10 0x1340201380135012d06]⟩,⟨2,0x9594c893b70dc7517e0910,0x1001010121001,[.raw 2 0x1f7777d 10 0x13402013c0139012c06]⟩,⟨2,0x1058364cc2bac9bcfc37198,0x1011010201011,[.raw 2 0x1d77f75 23 0x193c053a053919340532052e1423041606141e13012c02]⟩,⟨2,0x25ef60bb716ae85f5d99c70,0x1001010111002,[.raw 2 0x1f7757f 29 0x13402053c143b0a382837233628330530142c161d021b041502145f19]⟩,⟨2,0x1a1355b04be3f5432a494d4,0x110101200110,[.raw 2 0x35ddfd7 27 0x283c0a3b0539053814360532322c3c23021d021510144117013402]⟩,⟨2,0x189e8eedcc72e90ad3ed35e,0x110101210001,[.raw 2 0x35dddfd 27 0xf3c0a3b0f38143405320530052d052c0a220820021d1417013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12836.length) := [(0x1c99e7c02767d4e992c3594,11,14),(0x316e109924700105f9d02cc,13,18),(0x1ef857ea20740be70f600b4,13,59),(0x155ab71573bd9be2496d1ebc,14,35),(0x879287bf64a8339ae240294,14,50),(0x5e5d54f10cba8e35ca46010,15,24),(0x557b81e4e149ef0f246634,15,32),(0x55774f6ddc34243e3dcb2de,15,55),(0x2157eae43d3e86f12387348,15,59),(0x4a08dbbd6d6468f3ffcc0a8,16,32),(0x9716b38ad72b42c12bfb10,17,17),(0x8948e5607420ffe5636dc0e,17,44),(0x10e7791393692a2ccb809fdc,18,35),(0x39fe2ccece7237c3f1e8b8c,18,59),(0x50bea4ccef00081a753115c,19,46),(0x6dc809356357bfd62f51718,20,24),(0x9544c62ce42fe10c19a310,20,46),(0x43cdb734a98776a14c21d8,20,48),(0x6b37adc4c4d2393930a4930,21,60),(0x1971ba6c5150d724afb5a8c,22,44),(0x9160d5d19a57901f382bf70,22,45),(0xac3be5fc6c07b4e0b95ab08,22,55),(0x850ddad37a1e88212a83820,24,24),(0x70c569a29e03519b939ca98,24,32),(0x6f2247f74253a66282e68a,24,38),(0x13a2b0464653bad2dfcc18e,24,40),(0x300066384b94f069942bf8,24,41),(0xa60d1a58d498480fa1d156a,24,56),(0x39fe2ccece7237c3f1e8b8c,25,56),(0x39eed91bd450ac0c22a3288,25,57),(0xa70e076bba1a0079f062d6,25,58),(0x37adc07baf6d05d5cab166b8,26,35),(0x10070796b4073016d378c096,26,46),(0x327a814daf0a1ac9130490c,29,29),(0x1a589edb23ae59a276396ac6,29,44),(0x8abcd19bbd723fde6719ce8,29,56),(0x27c0ab89ebd1ea2b1e2f21dc,29,60),(0x15c3ca1f35f00a2ae036370,30,32),(0xfc1a0aa732726a39ae72f1e,30,51),(0x142c17c50fd112d01b19284,31,35),(0x1e8903351672f57dde27f50,32,48),(0x1f2b65cc94a83a998d7c4834,33,46),(0x19432af3b6d5a5ff8b83e28e,33,55),(0xa5c6da564e49aa360e1639a,33,59),(0x4ea79ad826c01a83248de3e,33,60),(0xff14e185bf57b50460990e,35,38),(0x7308e5370eb80df5ffa3f82,35,39),(0x64658f3be85c4db9183bfa4,35,40),(0x23e9e807e2fe8786dccc9e,35,42),(0x2943e53b87790eb3f265bd0,38,46),(0x12917804b6b336f2684a57,38,53),(0xf895f7880aae7d39a25d7f,38,55),(0x64e930649dcedb0f72cf40a,38,60),(0x13166488e3d5dc95365bf53,39,43),(0x1a83b2aff6e5096eb83a3eb,39,45),(0x65212c49c54e8ed00dc44,39,46),(0x1bf6470e825e4e37346244,39,51),(0x284dc207d22abcea1863ff,39,57),(0x2c61cd5c4a429e447c44646,39,58),(0xb03806a6b92c3a8109db47,40,43),(0x1a7761caa0b380e2431886a,40,51),(0xb44a0d6abcf31180d63453,40,52),(0xb043c9749a837132fbe507,40,57),(0x9a695ab595d9cdb634c5e,40,59),(0x90cd6a2025152f57255faa,41,46),(0x1d01c0e4062c41b139720a,41,51),(0x2bc292de405b180810fd9b,41,56),(0xa00e085e26f18c849f3b77,41,59),(0x18e9393f6ea8cba71c693c,42,44),(0xe17941100b206ac6176b3d,42,45),(0x7edcbd9687d3a96472937c0,46,57),(0x174b5ac786cf53f6a891b80b,57,60),(0xde33d917657ef31a646a622,59,59)]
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
theorem conclusion : AffineWireTree.Solves t12836 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12836

namespace W113Vega13.C00.N12837
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12837
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12837.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x713e0748ad149e774344ac,0x111021000011,[.raw 2 0x357dff5 23 0x132020a370535053405300a2e052c0220021906181413]⟩,⟨2,0x36b905a0d71b2434ded2d2,0x1110012000111,[.raw 2 0x15f7fd5 17 0xa37052e0220021f040e020d0f0d013b02]⟩,⟨2,0xace864c166fa1b8254f7d0,0x1000120111100,[.raw 2 0x1fdf55f 23 0xa370535053405300a2e052c0220021906181413013202]⟩,⟨2,0xc21ac63701d5b27ae25d7a,0x1001010101120,[.raw 2 0x1f7775f 21 0x13a02053b0f37053505340a2e052d0220081d0f11]⟩,⟨2,0x6dbf52207b2bdfd63e895e,0x110101010021,[.raw 2 0x35dddfd 21 0x53b0f37053505340a2e052d0220081d0f11013a02]⟩,⟨2,0x12850d2a0352f2c5cc9af0,0x110012000111,[.raw 2 0x35f7fd5 29 0x12d02143b0f3a193805360533052f142e021a02190217021602123719]⟩,⟨2,0x24f6abc6546b53621ab30c,0x110201000111,[.raw 2 0x35fdfd5 25 0x5380f37053605350a330220061d020e141101380135013406]⟩,⟨2,0x1a9bce59fe64777815e36a,0x1000102111100,[.raw 2 0x1fdf55f 31 0x323b1e390f385037053623332d2e0f2c022104200419041806114b1b013202]⟩,⟨2,0x184afd8b916eb80805d484,0x1001010211001,[.raw 2 0x1f77d7d 23 0x134020f380f370f3605350a3214220620021d020e1413]⟩,⟨2,0x1d7b90caf05d2629287152,0x1001210111000,[.raw 2 0x1f7757f 25 0x138013501340605380f37053605350a330220061d020e1411]⟩,⟨2,0x188111e6a8220f5a0528aa,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013602]⟩,⟨2,0xb4eccfdd05c94220ab8b0,0x1001010111002,[.raw 2 0x1f7757f 21 0x1340205380f37053605350a330220061d020e1411]⟩,⟨2,0x37cfff6c1f0bdce12ae97e,0x110101211000,[.raw 2 0x35ddd7f 25 0xf3b053505340f32142e1e241e2314220820021d2815013102]⟩,⟨2,0x206f239bf35a07c4367d48,0x1011010201011,[.raw 2 0x1d77f75 10 0x12b0222020306012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12837.length) := [(0x7ce4405d2d60f79131d02e,13,46),(0x409e8eed417685ead8f616,13,47),(0x37c89ace4fe9f7ff247e36,14,46),(0x1d0de2d430569c397091f42,14,50),(0x545a21c9e035f2f4a27ef4,15,24),(0x629379538f1f8a383ffa78,15,46),(0xf685ab2d44b5ee8c06098,15,48),(0x8736b93ae14d0ba0a54a06,15,51),(0x13b66a8f86a88ebe9793eea,15,55),(0x30d294e479f02968d5f11c,16,24),(0xcbe4f3cd2ee6861e98b238,16,57),(0x6b9846f724095f1ce6e548,17,44),(0xaeafbd470e581f212d5a6e,17,46),(0xee400d2d43fd820fc541da,17,55),(0xb4262bb328cb6c0d2338e6,17,58),(0x17c28f89be803c2f4d840f4,18,35),(0x565a6135fe77e5e12a4d44,18,57),(0xa7369732d002dfd1ad341a,20,53),(0x1a5dc6c726a3d85ff098fa,20,55),(0xadcedb8f76ee1149b05a2a,20,59),(0x624847065bd4de0040d74,22,52),(0x64a3ac6b72782ba0de0c3e,22,55),(0x20c28a281a5f40852c72a0,22,59),(0xb9e081f16c798af0079f6c,23,34),(0xa95d80980d8aba53d97d8,24,24),(0x9f39ae581fec80714156c8,24,29),(0x1ecad2b58efc23cb5ca0d64,24,36),(0x78705ceda43dc349bbacc,24,47),(0x58b8a806e066c8ffef1eea,24,48),(0x140d30b2877f94824111892,24,56),(0x70e62a42ad3f9a124f8686,24,59),(0x388929eaadbf1d9ac355e0,25,29),(0x206b87d4e5f2ebbf95a238,26,34),(0xea3e85e943876885fa6ecc,26,35),(0x10fc09b26699c786f77d2da,26,46),(0xcfe36b576aae3835dc4748,26,52),(0x139736b7899b3142b578258,26,55),(0x92d545316d36205fee781e,28,52),(0xadb5c6989636d5baaada34,29,29),(0x1ad152c9a7b7ed86de914b4,29,36),(0x20fd423d68424377effce52,29,44),(0xe604d9911d3d21cf975404,29,46),(0xeecaff8c715c34b916d2c4,30,51),(0xb0446bfe8b45d732a077bc,31,34),(0xa03bf0bbbd55cd0480b66,32,48),(0xdd6430145ced7aaa912792,32,53),(0x565e9e0a84e8eaa1b0794c,32,55),(0x29602cfb9f803b49be412f2,33,46),(0x9ebc74c34e9457406436c,33,53),(0x1ee1671dbb1719e962ed316,33,55),(0x37feef3e88561bd5f8b77a,34,38),(0x80d28b7f1385d75b8ad7ac,35,39),(0x1f8e1b00d547eb39635828,35,40),(0xd3503aba629f225da76094,36,57),(0x36f78fa177f845df6420a9,38,46),(0xe5e4a384052866fed2cad,38,51),(0xf7c8cce83c65678034e51,38,53),(0x27348e205e24bb39c73b95,38,55),(0x2e96a4d1a3106009f38966,38,59),(0x62af0b56e81efc6a8cee7,39,43),(0x7993c893255e3dae3cbb2,39,45),(0x1304dc5a78d0ae3009a8e1,39,50),(0x940c4fc2343629eddf6a9,40,43),(0x730cc6fcf4f7ea40b424f,40,46),(0x3f65859308efc7d9f6796,40,57),(0x7540bcf46d1c2e5d5985b,41,51),(0x1f1e77f16956380c7c30d,42,44),(0xb96ca600b4306058fc366,42,46),(0x4f64f52f643854f0748cb,42,53),(0x234bd269d61ee6e9434cc7,42,55),(0xe0ef1ffa12614fccb3d8a8,43,43),(0xc69ba6c5b04e0b88994fb,43,50),(0x91ea1e844440aebfc8f200,44,47),(0x7f635ec0719862329dc952,48,48),(0x92b0841bd9ddfb003b42b9,52,52),(0x2adb4b2b285311a8a2275e3,55,57),(0x505847183ceddc46ff1ba8,58,58),(0x7698273b5369ddf55ae9f,59,59)]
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
theorem conclusion : AffineWireTree.Solves t12837 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12837

namespace W113Vega13.C00.N12838
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12838
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12838.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xa1921a43339e874500,0x110101000112,[.raw 2 0x35ddfd7 21 0x53a0f370a360a33052c061d0214020e1911013402]⟩,⟨2,0x28a3723334a51c902a98,0x1000120111100,[.raw 2 0x1fdf55f 23 0xa370535053405300a2e052c0220021906181413013202]⟩,⟨2,0x1ecd78aa762f3bdd6efa,0x110101010002,[.raw 2 0x35dddff 8 0x13a020131020304]⟩,⟨2,0x98d12c2c34c613984fa,0x110101002110,[.raw 2 0x35ddfd7 6 0x13602013402]⟩,⟨2,0x2affe80ebc35621d3580,0x110201010001,[.raw 2 0x35fddfd 12 0x13a02013801350131020308]⟩,⟨2,0x2644fa2cbeb365981ae8,0x111021000011,[.raw 2 0x357dff5 23 0x132020a370535053405300a2e052c0220021906181413]⟩,⟨2,0x207b1f25e7689a7b1736,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020138020304]⟩,⟨2,0x153021b7d9fd71087824,0x110102001110,[.raw 2 0x35dff57 10 0x1360201380134012d06]⟩,⟨2,0x1566c76231bc5cf0324c,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013a02]⟩,⟨2,0x781ea759e51a38c1636,0x1001010111002,[.raw 2 0x1f7757f 21 0x13402053a0f370a360a33052c061d0214020e1911]⟩,⟨2,0x5a4ee373bb446d39122,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12838.length) := [(0x26a4e8d6fdd0d54bc13c,11,14),(0x7c44de51c0267b7f4560,11,17),(0x274d12f8bac7beb30798,11,26),(0x29038711e66dadfae058,13,55),(0xefa462583a7a9a20dc,14,14),(0x466c0a7d89462fc81ffc,14,35),(0x7ada96dcdd4b4de50bd4,14,50),(0x77a8840c83de5e4e7b24,14,54),(0x7b461f14e8e1d3497be8,14,55),(0x672957b6a16d6b778238,15,55),(0x13de6103b4031986150,17,26),(0xd3855410c16b245145a,17,46),(0x2059cd2910db8153c54a,17,54),(0x7140c8070f8332462f8,17,57),(0x2a50c496f3e20e48eb80,18,29),(0x117d7486bd022899bfc9c,18,35),(0x37a1a205aabfced65286,18,46),(0x30e018787908ac0862f2,18,57),(0x5a357e2c91208e1b394,19,29),(0x2087f08469f9846e7b70,19,46),(0x62e4a2ff6125e92dcc6,19,57),(0x4b5e9369f55b0682484,20,24),(0x2782b16d5310a696f2a8,20,53),(0xe49a728610b57c5a5cc,21,53),(0xa0c3ce0afa983bea978,22,46),(0xe717e45439cb009fb90,22,55),(0x35098d030959771a9b10,23,34),(0x13f66edf610dc4894ca8,23,35),(0xb9cc22a3c3baeb685d4,24,24),(0xc62baa6bfe759e6e134,24,47),(0x79e1d6e9dcc7811c9bd8,24,53),(0x88f6ab592275992d13e6,24,56),(0x1b65f6aec48981190fb0,25,29),(0xfe6a5e2428ff85e8442,25,56),(0x11fdf1d7ca5ec4a40adc,26,26),(0xb2a7253ed0c6300d13a0,26,35),(0x18cbe00f5e94a1aa8a80,26,46),(0x362082dc48b1f4909242,26,55),(0x46a2c7998769ed27776,27,53),(0x6f1b5f035759028c6726,29,44),(0x1b58dc5e52e89dd11c80,29,46),(0x395535fb9b5304c16c88,29,54),(0x558bcaf117ecbbef0aee,29,55),(0x3ccd06a7c9f46a00865c,31,34),(0x2fa8233e5c7a5af20b6,32,39),(0x402888efe01347dadeb6,32,53),(0x3166fec2d52ba748a81c,32,54),(0xa270fb402dc4295d6a0a,32,55),(0x3679d4a4f4ed26ee0908,33,46),(0x4aee2f5a36068ab386dc,33,53),(0x9e92ced9e5ec66832a8,33,54),(0x2e924049436e3725976,33,55),(0x810ce8871cd6d918e32,34,38),(0x3cc36b6c7498ac09444,35,38),(0x2537d4c6142fec3d46c8,35,39),(0xac592b0ba6ab7c886f0,35,40),(0x36464f0f6fb22d33725,38,43),(0x8e70ec830536e9fb961,38,47),(0x8b95269741607e38fcd,38,53),(0x805102a243d1b4dd151,38,54),(0x8c8710492d552ce9361,39,43),(0x22f9cce2d5d3e472685,39,54),(0x1c931187e22a74272b7,39,56),(0x2a8a5f14579b98d2650,39,57),(0x15cfcd29508cc8f6509,39,58),(0x516dc7fd33034638f73,40,43),(0x871f546377afcb7d8ce,40,51),(0xdefeb2211084c5bae13,40,58),(0x96f79c0962c1430bf9,41,56),(0xa647940e6cf5fd9c77,42,54),(0x3c4305526cfe0f741363,43,50),(0x2c41088d58b75a2a4488,44,47),(0x36ed183cee02d9030f00,46,47),(0x522d49b6442a3d76da9c,46,57),(0x27740740b560df08e700,47,58),(0x185446fdf783d3b59d07,50,50),(0x112ebd5991e187e54c4,50,51),(0x2bf56487a1d03288fa5c,52,52),(0x14d7386fedea1e779996,53,57),(0x473442e7331abd243e33,55,57),(0x3e43737317e4436315ad,56,56)]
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
theorem conclusion : AffineWireTree.Solves t12838 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12838

namespace W113Vega13.C00.N12841
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12841
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12841.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xd742a6f2883c61954c8,0x110101010002,[.raw 2 0x35dddff 8 0x13b020131020304]⟩,⟨2,0xd94c36d45e56dc6d1ee,0x1000120111100,[.raw 2 0x1fdf55f 23 0xa370535053405300a2e052c0220021906181413013202]⟩,⟨2,0xdffa81c029d399ea364,0x110201010001,[.raw 2 0x35fddfd 12 0x13b02013801350131020308]⟩,⟨2,0x1aef097b186643323ae,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xd791b6b3c06d7d31974,0x111021000011,[.raw 2 0x357dff5 23 0x132020a370535053405300a2e052c0220021906181413]⟩,⟨2,0xd9003c8ac73a07b4c,0x110101000112,[.raw 2 0x35ddfd7 21 0x53b0f370a360a33052c061d0214020e1911013402]⟩,⟨2,0x4b20e74050b091bc5f4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x4e3fabd67c0d6803c44,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020138020304]⟩,⟨2,0x12c336753683a94c23c,0x110101211000,[.raw 2 0x35ddd7f 14 0x13b01380135022302030a013102]⟩,⟨2,0xee4147430c7925c53e,0x1001210101110,[.raw 2 0x1f77757 12 0x13801350131020308013b02]⟩,⟨2,0x99aa028a82ca4f7272,0x110101002110,[.raw 2 0x35ddfd7 6 0x13602013402]⟩,⟨2,0x56a92f8771e2da718a8,0x110102001110,[.raw 2 0x35dff57 10 0x1360201380134012d06]⟩,⟨2,0x5c9251bea08645a84e2,0x1001010111002,[.raw 2 0x1f7757f 21 0x13402053b0f370a360a33052c061d0214020e1911]⟩,⟨2,0x6ba8b641e84ea1a3e7e,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12841.length) := [(0x2374a37c076bac5c348,13,14),(0x9c1b14d44581269e958,13,17),(0x10a36415b8eaba38444,13,18),(0x59b29c7d073172e3dac,14,35),(0x20c7d497abb88a038b42,14,50),(0x51b07a3a06f61461f86,15,46),(0x10e37bfe39519de34bc6,15,55),(0x2dc8cda57030de408dc,16,24),(0xa59003b489116aa1f98,17,26),(0x29c46ea7b33903f8288,17,29),(0x29859b52f15001b3436,17,54),(0x628473309ef700a1f9c,17,58),(0xcffe99b0b4e44be77f4,18,35),(0x46d440e50428c7e53ac,19,29),(0x1873e5b306c430812d54,19,46),(0x4332e9f27d08149c8ba,19,58),(0xda2bb87439308889610,20,24),(0xefa29a25c0e423bff0,20,32),(0x163d5894591e9a31a90,20,48),(0xa76929d190723a57a28,20,53),(0x7dddcc87954c5ea94bc,21,55),(0x21462de859ba5ddb6be2,22,45),(0x15a64dca9f1c3d9922d6,22,46),(0x69f1ed7d2157b75d7a4,22,57),(0xab715f2f12f84beb544,23,35),(0x53b494e8c8391d2bd14,23,53),(0x3d60df19c89e4a1274c,24,24),(0x4e17e8dab49a54d0ea0,24,25),(0x6af4dfeef82726f749c,24,29),(0x24ef7d4b6da4ab5a370,24,32),(0x12548527fb1b53f47798,24,34),(0x1d4427bcce4054012e0a,24,53),(0x366f74f5973ffb4c6d4a,24,56),(0x14ba5875c1faea556390,25,29),(0xd4fae1f796ac3cfc954,26,26),(0x669b112a57c96f639c28,26,35),(0x5c8a8a503f9104c3cf8,26,44),(0xf31379456c7a2e2640a,26,46),(0xf3b4027311c6a3e79d4,29,44),(0x3096fe1209a48d9d36,29,46),(0xf1ae23291c5e6acd934,29,54),(0x16b051866c2b40b2fcc,29,56),(0x16acf17d4987b0b05096,29,57),(0x14aca1e459e5e631b934,31,34),(0x5f77a517b18b9427b40,31,35),(0x1b9df1d651d6ba867e32,32,47),(0x222048902320b8c6bda,32,48),(0x67c8f05cebb5da36c3c,32,55),(0x17ed0d448b64496089b8,32,57),(0x17da8b49409d22e2b852,33,46),(0x26550a2da5169b012f34,33,53),(0x4e145c3b2557a2d5f4,34,38),(0x10455620d75a0daa61a2,35,39),(0x6298107b1186a97cf9a,35,40),(0x220380513b3c39b4ea,35,42),(0x1655f2be8941e91e9e2,38,47),(0x24b3f29b1968f4262cd,38,53),(0x6ef59695f884e34b7c6,38,54),(0x2c587619f29d766709b,38,57),(0x25adbfdaadc7ac344a6,39,43),(0x190c70c0d2d6d24bf6b,39,54),(0x20e06fc659b159b8b6d,40,43),(0x293fa6be4c67643691,40,46),(0x1806d66436c814af139,40,52),(0x35aac06424a9948b8a0,40,59),(0x72c28f3a35749b6fa5,41,46),(0x63bb60246e5f4cdc4e,41,53),(0x16a3cc516cf1d1af688,41,55),(0xb036aad8f8e4d3959a,42,43),(0x15e4c2288a3cee9e6a,42,46),(0xa686bb065f59b46eff,42,53),(0x6d650e347d87013d5f,42,54),(0xd1437445f48ec8ed8b2,43,43),(0xe18241f2cf74d2becbc,48,59),(0x14818f6df291ede71224,52,52),(0x40b406ed10817a19aba0,54,58),(0x3682cf99734a62858337,55,58),(0x31ce17fada9319da5554,57,58)]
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
theorem conclusion : AffineWireTree.Solves t12841 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12841

namespace W113Vega13.C00.N12842
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12842
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12842.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x39a813a3d5fe86e742,0x1000120111100,[.raw 2 0x1fdf55f 23 0xa370535053405300a2e052c0220021906181413013202]⟩,⟨2,0x8325ab1cd604727ca,0x110201000111,[.raw 2 0x35fdfd5 25 0x5380f37053605350a330220061d020e141101380135013406]⟩,⟨2,0xb2d19a50ad8e2f4a8,0x110101000112,[.raw 2 0x35ddfd7 21 0x5380f37053605350a330220061d020e1411013402]⟩,⟨2,0x90828a6546dd245ec,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1bcec8be24f36617c2,0x111021000011,[.raw 2 0x357dff5 23 0x132020a370535053405300a2e052c0220021906181413]⟩,⟨2,0xf91bc0a39ab9a2074,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x2a825f117a438e1630,0x1001010201110,[.raw 2 0x1f77f57 19 0x13b02053905370534052b0420041d020f0a0f]⟩,⟨2,0xbbb5b257649a1b052,0x1001010111002,[.raw 2 0x1f7757f 21 0x1340205380f37053605350a330220061d020e1411]⟩,⟨2,0x21ce73d7db7f842f0,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x6281ff10fcb911092,0x1011010201011,[.raw 2 0x1d77f75 29 0x193b0f390a3519340f30192e192b28231e220a1d081602143219012c02]⟩,⟨2,0x52d2dd6e9fede8672,0x110101210001,[.raw 2 0x35dddfd 19 0x53905370534052b0420041d020f0a0f013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12842.length) := [(0x16be7c970ed06f29342,4,47),(0x2c684798552066da5c,13,35),(0x453741377346506e60,13,46),(0x1f0c653201362fa2fc,13,51),(0x12976146e867488234,13,59),(0x1364b9707f9a7ff042,14,53),(0x8016a8851d0cd45d0,15,32),(0xa385ee23862bae348,15,34),(0xa6c16067b75652b78,15,46),(0x1637c2c5b892bc0fe0,15,48),(0xec75d84b330f5a2bc,15,55),(0x156f28a2679829d28,16,24),(0x23eb55528b6c3db360,16,55),(0x938a37f50e08008,17,29),(0x1cd1c401fd0a8a1e32,17,55),(0x1e6feaf1d23ba97928,19,58),(0xa832e065dd6731d4c,20,48),(0x5c41054f4c1029d64,21,29),(0x52a934d9bf4511f44,21,57),(0x6c9d48229aa0467bf2,22,45),(0x36f127d86ebec901ee,22,46),(0x495e173023e9595398,22,55),(0xae2e41281a275f38,23,29),(0x41403a84b88eeda48,24,29),(0x17da3f165bb7073eb8,24,32),(0xd5acc99a59f4cb1ef4,24,34),(0x9a02dfeb56a5d2cd50,24,36),(0xdd821c8e75442cd2,24,46),(0x2e3d38c889257c694a,24,47),(0x5c0cfb04689364709e,24,48),(0x2c430e766bb0c60272,24,54),(0x5f315faf2f028d5e2a,24,56),(0x329386de9c89f3158c,25,34),(0x57d05100494441f12,25,47),(0x67c68f487d0158190,25,56),(0xc75423ef0a2edbb52,25,59),(0x350d904fbd736a94ee,26,46),(0x1c325ac4b6e24cd1d0,26,55),(0x826ea0f476881af38,26,59),(0x10e3c28b917dc8ab76,29,44),(0x1b958cf0cbbb3c3146,29,51),(0x3ea09c6a8397108ad2,29,55),(0x3e8955b8a514a0c53c,29,56),(0x20da3dffd6c44a7df8,32,32),(0xf862cb5500d87ece8,32,34),(0x1b97825c6d6c03ca44,32,46),(0x4b9ed544e40fa1409e,32,47),(0x552d5e69c5c2a8aa16,32,48),(0x141f858438108596f4,32,55),(0x670617d43af0966ae8,33,34),(0x79138981e2be3d2f0a,33,46),(0x2f971482e6e05cb6d6,33,55),(0x1991a4c4964172b69a,35,40),(0x6baadbb25b4cee713,38,46),(0x73e2b150d633fbe48,38,57),(0x3594e21c8dce4234,40,43),(0x7d49a234be14324e,40,51),(0x2fa680e775f024208,40,52),(0x223aeb9829a8d07aed,43,43),(0x3b6cc2e977c4394c99,43,50),(0x33af6fcca0dc01aafd,44,54),(0x6f275140534b46ed87,44,59),(0x2b905e60dfcf4fabe4,45,51),(0x140b217d0c1ad8fcb4,46,48),(0x4c65a57b251cc50a53,46,52),(0x5f1fe61070c85f07fe,47,48),(0x51b7bac26763773fac,47,52),(0x1152b2c55b08bf7f22,47,55),(0x37c66b5fda8e0f1dd8,48,48),(0x3b649c2da25528e6da,50,50),(0x2cfbad7aa4e96620bd,50,51),(0x27914662de64392bd8,51,53),(0xf9d4ae644a13771c82,51,57),(0xf7ad1b3c9e6c800d1,52,52),(0x26d7e5015cccf1ed3a,53,54),(0x4a08bfdd9298fc5b91,53,58),(0x4cd4034fa7658b3c5d,54,58),(0x37a00b4daa89fccfbf,55,58),(0x7119e2b13a1d060cd6,57,58),(0x4c834b7db96886daed,58,59),(0xa3142d9f1ca0ad2b22,59,59)]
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
theorem conclusion : AffineWireTree.Solves t12842 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12842

namespace W113Vega13.C00.N12843
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12843
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12843.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x9e7fd2a59299b3b148,0x110201010011,[.raw 2 0x35fddf5 30 0x53a053702210220041d020d0a0d053a0539053606180216020e0a090f0f]⟩,⟨2,0x4dae81108e3c272a0,0x111201000011,[.raw 2 0x357dff5 38 0x53a05390536061d0216020e0a090f0f0a3a0a37052e052d0421022002190a18020f0a041e15]⟩,⟨2,0x7baf95b6585584739a,0x1000120111100,[.raw 2 0x1fdf55f 25 0xa3a0a37052e052d0421022002190a18020f0a041e15013202]⟩,⟨2,0x2ecde3854647062bc4,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x13ba766fb0e89a61ba,0x1000210101100,[.raw 2 0x1ff775f 35 0xf3a0a370536053302200618020e190f012a01290128012701261421461d141a01af11]⟩,⟨2,0x494637dea5dd2f621c,0x1001210101100,[.raw 2 0x1f7775f 30 0x53a0539053606180216020e0a090f0f053a053702210220041d020d0a0d]⟩,⟨2,0x3bf67b721f132aaa88,0x110101211000,[.raw 2 0x35ddd7f 21 0x53a0535052e0a230420021d021c02190f11013102]⟩,⟨2,0x5d814182c40c49a316,0x111021000011,[.raw 2 0x357dff5 25 0x132020a3a0a37052e052d0421022002190a18020f0a041e15]⟩,⟨2,0x17a387e8d660e1e28e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x26d5fd025ce5b29d4,0x1011021000011,[.raw 2 0x1d7dff5 10 0x12b0201350134012c06]⟩,⟨2,0x1fd7761e066e7179c2,0x1001010111002,[.raw 2 0x1f7757f 21 0x1340205380f37053605350a330220061d020e1411]⟩,⟨2,0x21f98896c8a2c45622,0x1011010201011,[.raw 2 0x1d77f75 21 0xf3a05360a23041d021c021a0816040d1411012c02]⟩,⟨2,0x242b08e3789c208f0,0x110101002110,[.raw 2 0x35ddfd7 6 0x13602013402]⟩,⟨2,0x725abafcc11261c2a2,0x1001010200111,[.raw 2 0x1f77fd5 21 0x13102053a0535052e0a230420021d021c02190f11]⟩,⟨2,0x1578be34372e2e56e8,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020138020304]⟩,⟨2,0x2141ca6e631215e30,0x100101210100,[.raw 2 0x37ddddf 21 0x12c020f3a05360a23041d021c021a0816040d1411]⟩,⟨2,0x1bc444ac800692f096,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020304012d02]⟩,⟨2,0x1d9982ba5ebe60652e,0x110101001120,[.raw 2 0x35ddf5f 19 0x13602053a05370a23041d021a0218020d0a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12843.length) := [(0x1bff086b647fac719e8,11,26),(0x4cb079c5347a6e824,13,17),(0x125db008263f4dc2544,13,51),(0xa209c886ccdacb8764,13,52),(0x6349a6c6a7dce3c602,13,54),(0xdcbd2688079606e35c,13,58),(0x48323b22dc557885ec,14,14),(0x4183f032802a0eed18,14,25),(0x2fad8d54ec26088ee,14,39),(0x55d685bb60be719648,14,50),(0x41305883585101ab70,14,53),(0x1f67672d203ae03d4e,14,54),(0xe35746ca532500f3d8,14,58),(0x33f278570029c79b96,15,46),(0x645d5a50194b436cc0,15,54),(0xc9ec3f6129d52c874,17,26),(0xea6f51f6c89e4fda8,17,54),(0x14b1c3a410bbc1f25d8,18,35),(0xce4575f930c8b2b8fe,18,46),(0x5f2a0650ce8f70444,22,29),(0x764f97609b402df610,22,43),(0x5c59fc4db4781ab544,22,45),(0x473bf5b16a4a9d7c20,22,48),(0x25b4809b9c7583b4ba,22,53),(0x29a3687b8b9243c46a,22,55),(0x1592873573879b54f74,22,58),(0x5ba4b5fb7456876580,23,29),(0xbb7144a588b6325a4,23,35),(0xac5eaa9eb006d6da0c,24,24),(0x5a313a017aef65f930,24,32),(0xa0df551fc2d2f915a,24,38),(0xa3a5eef6bab968bbba,24,56),(0xdc6a6f1dbe57361f34,24,57),(0x1c46d497475a39e58a4,24,58),(0x4c8bb535fdc8390a6c,25,29),(0x2d3e8b35b22d6164e2,25,51),(0x80baf8eba81932a26c,26,26),(0x3bd64e8e1bcc1b5b14,26,29),(0xfbc1b3eb7114d131c4,26,34),(0x119da1a5007129ac3ec,26,46),(0xe2d1ade63eb1e9e74a,26,55),(0x3112fb067918f35d64,29,51),(0x154ab540b25a7cdb1b2,29,54),(0xc9ec69c519480cc4d8,29,57),(0x2d2f591cab3dd5a7fe,30,51),(0xbab7c31da5b61248a,31,46),(0x37efcbffb1197f280c,32,32),(0x1600a624b9ab26f1ff6,32,51),(0x1e19986540131d54e7a,32,58),(0x5a1e1a2c8db1bf1368,33,33),(0x1ef74825b24a372fa50,33,34),(0x3de3168411a6a974e6,33,46),(0x110e513b3a404c5275c,33,55),(0x127f478313fc9e1920c,34,48),(0x33e69264d98923019e,35,38),(0x309a61a497b0831f5e,35,39),(0x15cb733b6d36045116,35,40),(0x28040a6c0b1ed468c0,35,41),(0xb787b3b42c69bdac4,38,53),(0x15c9ebd828b6f76541,38,54),(0xa56131c930c3d466,39,53),(0x981194d6ad3239ace,39,54),(0x68130aae8d5581e09,40,46),(0xdfa22827b072cf3ab,40,52),(0x17324f2a0482454f77,43,57),(0x66e7617276bf8e032a,46,46),(0x4eca6a92d0a364d9c3,46,53),(0x226f8d8c734ac77a36,48,51),(0x3576528e6ab81d85e9,48,55),(0x1ebe2e69d80f03a8bf6,48,58),(0x4a858efd1b52875644,50,50),(0x1ec4e851a8e53e19eee,51,53),(0x1e572da9d893738ada,53,53)]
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
theorem conclusion : AffineWireTree.Solves t12843 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12843

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve12843 : AffineWireTree.Solves t12843 goal := N12843.conclusion
theorem solve12842 : AffineWireTree.Solves t12842 goal := N12842.conclusion
theorem solve12841 : AffineWireTree.Solves t12841 goal := N12841.conclusion
theorem solve12840 : AffineWireTree.Solves t12840 goal := AffineWireTree.combine t12840 l12840 goal solve12841 solve12842
theorem solve12839 : AffineWireTree.Solves t12839 goal := AffineWireTree.combine t12839 l12839 goal solve12840 solve12843
theorem solve12838 : AffineWireTree.Solves t12838 goal := N12838.conclusion
theorem solve12837 : AffineWireTree.Solves t12837 goal := N12837.conclusion
theorem solve12836 : AffineWireTree.Solves t12836 goal := N12836.conclusion
theorem solve12835 : AffineWireTree.Solves t12835 goal := N12835.conclusion
theorem solve12834 : AffineWireTree.Solves t12834 goal := N12834.conclusion
theorem solve12833 : AffineWireTree.Solves t12833 goal := AffineWireTree.combine t12833 l12833 goal solve12834 solve12835
theorem solve12832 : AffineWireTree.Solves t12832 goal := AffineWireTree.combine t12832 l12832 goal solve12833 solve12836
theorem solve12831 : AffineWireTree.Solves t12831 goal := AffineWireTree.combine t12831 l12831 goal solve12832 solve12837
theorem solve12830 : AffineWireTree.Solves t12830 goal := AffineWireTree.combine t12830 l12830 goal solve12831 solve12838
theorem solve12829 : AffineWireTree.Solves t12829 goal := AffineWireTree.combine t12829 l12829 goal solve12830 solve12839
theorem solve12828 : AffineWireTree.Solves t12828 goal := N12828.conclusion
theorem solve12827 : AffineWireTree.Solves t12827 goal := N12827.conclusion
theorem solve12826 : AffineWireTree.Solves t12826 goal := N12826.conclusion
theorem solve12825 : AffineWireTree.Solves t12825 goal := N12825.conclusion
theorem solve12824 : AffineWireTree.Solves t12824 goal := AffineWireTree.combine t12824 l12824 goal solve12825 solve12826
theorem solve12823 : AffineWireTree.Solves t12823 goal := AffineWireTree.combine t12823 l12823 goal solve12824 solve12827
theorem solve12822 : AffineWireTree.Solves t12822 goal := AffineWireTree.combine t12822 l12822 goal solve12823 solve12828
theorem solve12821 : AffineWireTree.Solves t12821 goal := AffineWireTree.combine t12821 l12821 goal solve12822 solve12829
theorem solve12820 : AffineWireTree.Solves t12820 goal := N12820.conclusion
theorem solve12819 : AffineWireTree.Solves t12819 goal := N12819.conclusion
theorem solve12818 : AffineWireTree.Solves t12818 goal := AffineWireTree.combine t12818 l12818 goal solve12819 solve12820
theorem solve12817 : AffineWireTree.Solves t12817 goal := N12817.conclusion
theorem solve12816 : AffineWireTree.Solves t12816 goal := N12816.conclusion
theorem solve12815 : AffineWireTree.Solves t12815 goal := AffineWireTree.combine t12815 l12815 goal solve12816 solve12817
theorem solve12814 : AffineWireTree.Solves t12814 goal := AffineWireTree.combine t12814 l12814 goal solve12815 solve12818
theorem solve12813 : AffineWireTree.Solves t12813 goal := N12813.conclusion
theorem solve12812 : AffineWireTree.Solves t12812 goal := AffineWireTree.combine t12812 l12812 goal solve12813 solve12814
theorem solve12811 : AffineWireTree.Solves t12811 goal := N12811.conclusion
theorem solve12810 : AffineWireTree.Solves t12810 goal := N12810.conclusion
theorem solve12809 : AffineWireTree.Solves t12809 goal := N12809.conclusion
theorem solve12808 : AffineWireTree.Solves t12808 goal := AffineWireTree.combine t12808 l12808 goal solve12809 solve12810
theorem solve12807 : AffineWireTree.Solves t12807 goal := N12807.conclusion
theorem solve12806 : AffineWireTree.Solves t12806 goal := AffineWireTree.combine t12806 l12806 goal solve12807 solve12808
theorem solve12805 : AffineWireTree.Solves t12805 goal := AffineWireTree.combine t12805 l12805 goal solve12806 solve12811
theorem solve12804 : AffineWireTree.Solves t12804 goal := N12804.conclusion
theorem solve12803 : AffineWireTree.Solves t12803 goal := AffineWireTree.combine t12803 l12803 goal solve12804 solve12805
theorem solve12802 : AffineWireTree.Solves t12802 goal := AffineWireTree.combine t12802 l12802 goal solve12803 solve12812
theorem solve12801 : AffineWireTree.Solves t12801 goal := N12801.conclusion
theorem solve12800 : AffineWireTree.Solves t12800 goal := N12800.conclusion
theorem solve12799 : AffineWireTree.Solves t12799 goal := AffineWireTree.combine t12799 l12799 goal solve12800 solve12801
theorem solve12798 : AffineWireTree.Solves t12798 goal := N12798.conclusion
theorem solve12797 : AffineWireTree.Solves t12797 goal := N12797.conclusion
theorem solve12796 : AffineWireTree.Solves t12796 goal := AffineWireTree.combine t12796 l12796 goal solve12797 solve12798
theorem solve12795 : AffineWireTree.Solves t12795 goal := N12795.conclusion
theorem solve12794 : AffineWireTree.Solves t12794 goal := AffineWireTree.combine t12794 l12794 goal solve12795 solve12796
theorem solve12793 : AffineWireTree.Solves t12793 goal := N12793.conclusion
theorem solve12792 : AffineWireTree.Solves t12792 goal := AffineWireTree.combine t12792 l12792 goal solve12793 solve12794
theorem solve12791 : AffineWireTree.Solves t12791 goal := AffineWireTree.combine t12791 l12791 goal solve12792 solve12799
theorem solve12790 : AffineWireTree.Solves t12790 goal := AffineWireTree.combine t12790 l12790 goal solve12791 solve12802
theorem solve12789 : AffineWireTree.Solves t12789 goal := N12789.conclusion
theorem solve12788 : AffineWireTree.Solves t12788 goal := N12788.conclusion
theorem solve12787 : AffineWireTree.Solves t12787 goal := AffineWireTree.combine t12787 l12787 goal solve12788 solve12789
theorem solve12786 : AffineWireTree.Solves t12786 goal := N12786.conclusion
theorem solve12785 : AffineWireTree.Solves t12785 goal := N12785.conclusion
theorem solve12784 : AffineWireTree.Solves t12784 goal := AffineWireTree.combine t12784 l12784 goal solve12785 solve12786
theorem solve12783 : AffineWireTree.Solves t12783 goal := N12783.conclusion
theorem solve12782 : AffineWireTree.Solves t12782 goal := AffineWireTree.combine t12782 l12782 goal solve12783 solve12784
theorem solve12781 : AffineWireTree.Solves t12781 goal := N12781.conclusion
theorem solve12780 : AffineWireTree.Solves t12780 goal := AffineWireTree.combine t12780 l12780 goal solve12781 solve12782
theorem solve12779 : AffineWireTree.Solves t12779 goal := N12779.conclusion
theorem solve12778 : AffineWireTree.Solves t12778 goal := AffineWireTree.combine t12778 l12778 goal solve12779 solve12780
theorem solve12777 : AffineWireTree.Solves t12777 goal := AffineWireTree.combine t12777 l12777 goal solve12778 solve12787
theorem solve12776 : AffineWireTree.Solves t12776 goal := N12776.conclusion
theorem solve12775 : AffineWireTree.Solves t12775 goal := N12775.conclusion
theorem solve12774 : AffineWireTree.Solves t12774 goal := AffineWireTree.combine t12774 l12774 goal solve12775 solve12776
theorem solve12773 : AffineWireTree.Solves t12773 goal := N12773.conclusion
theorem solve12772 : AffineWireTree.Solves t12772 goal := AffineWireTree.combine t12772 l12772 goal solve12773 solve12774
theorem solve12771 : AffineWireTree.Solves t12771 goal := AffineWireTree.combine t12771 l12771 goal solve12772 solve12777
theorem solve12770 : AffineWireTree.Solves t12770 goal := AffineWireTree.combine t12770 l12770 goal solve12771 solve12790
theorem solve12769 : AffineWireTree.Solves t12769 goal := AffineWireTree.combine t12769 l12769 goal solve12770 solve12821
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
    have v12737 : Valid t12737 x := by
      refine push_valid 38 t12736 ⟨l12736, false⟩ x v12736 ?_
      change 0 ≤ evalLinear l12736 x
      rw [e12736]
      exact hpos 3405 (by decide)
    have e12737 : evalLinear l12737 x = signedMass w 3398 := eval_mask w 3398 l12737 (by decide +kernel)
    have v12767 : Valid t12767 x := by
      refine push_valid 38 t12737 ⟨negLinear l12737, true⟩ x v12737 ?_
      change 0 < evalLinear (negLinear l12737) x
      rw [evalLinear_neg, e12737]
      exact neg_pos.mpr (hneg 3398 (by decide))
    have e12767 : evalLinear l12767 x = signedMass w 3470 := eval_mask w 3470 l12767 (by decide +kernel)
    have v12768 : Valid t12768 x := by
      refine push_valid 38 t12767 ⟨l12767, false⟩ x v12767 ?_
      change 0 ≤ evalLinear l12767 x
      rw [e12767]
      exact hpos 3470 (by decide)
    have e12768 : evalLinear l12768 x = signedMass w 3406 := eval_mask w 3406 l12768 (by decide +kernel)
    have v12769 : Valid t12769 x := by
      refine push_valid 38 t12768 ⟨l12768, false⟩ x v12768 ?_
      change 0 ≤ evalLinear l12768 x
      rw [e12768]
      exact hpos 3406 (by decide)
    exact solve12769 x (fun j => hw.nonneg _) (weights_mass w hw) v12769
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
