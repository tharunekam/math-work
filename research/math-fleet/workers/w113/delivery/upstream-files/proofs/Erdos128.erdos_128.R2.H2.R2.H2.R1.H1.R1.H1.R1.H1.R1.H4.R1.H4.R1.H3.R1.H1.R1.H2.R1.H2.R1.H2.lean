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
def t12844 := AffineClosure.negative t12768 l12768
def l12844 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,1,1,1,-1]
def t12845 := AffineClosure.positive t12844 l12844
def l12845 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t12846 := AffineClosure.positive t12845 l12845
def l12846 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t12847 := AffineClosure.positive t12846 l12846
def t12848 := AffineClosure.negative t12846 l12846
def l12848 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t12849 := AffineClosure.positive t12848 l12848
def t12850 := AffineClosure.negative t12848 l12848
def l12850 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t12851 := AffineClosure.positive t12850 l12850
def t12852 := AffineClosure.negative t12850 l12850
def l12852 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t12853 := AffineClosure.positive t12852 l12852
def l12853 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t12854 := AffineClosure.positive t12853 l12853
def t12855 := AffineClosure.negative t12853 l12853
def t12856 := AffineClosure.negative t12852 l12852
def l12856 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t12857 := AffineClosure.positive t12856 l12856
def l12857 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t12858 := AffineClosure.positive t12857 l12857
def t12859 := AffineClosure.negative t12857 l12857
def t12860 := AffineClosure.negative t12856 l12856
def l12860 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t12861 := AffineClosure.positive t12860 l12860
def t12862 := AffineClosure.negative t12860 l12860
def t12863 := AffineClosure.negative t12845 l12845
def l12863 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t12864 := AffineClosure.positive t12863 l12863
def l12864 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t12865 := AffineClosure.positive t12864 l12864
def t12866 := AffineClosure.negative t12864 l12864
def l12866 : Linear 13 := ![-1,1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t12867 := AffineClosure.positive t12866 l12866
def l12867 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t12868 := AffineClosure.positive t12867 l12867
def t12869 := AffineClosure.negative t12867 l12867
def l12869 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t12870 := AffineClosure.positive t12869 l12869
def l12870 : Linear 13 := ![1,-1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t12871 := AffineClosure.positive t12870 l12870
def t12872 := AffineClosure.negative t12870 l12870
def l12872 : Linear 13 := ![-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1,1]
def t12873 := AffineClosure.positive t12872 l12872
def t12874 := AffineClosure.negative t12872 l12872
def l12874 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t12875 := AffineClosure.positive t12874 l12874
def t12876 := AffineClosure.negative t12874 l12874
def l12876 : Linear 13 := ![-1,1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t12877 := AffineClosure.positive t12876 l12876
def t12878 := AffineClosure.negative t12876 l12876
def t12879 := AffineClosure.negative t12869 l12869
def t12880 := AffineClosure.negative t12866 l12866
def l12880 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t12881 := AffineClosure.positive t12880 l12880
def t12882 := AffineClosure.negative t12880 l12880
def l12882 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t12883 := AffineClosure.positive t12882 l12882
def l12883 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t12884 := AffineClosure.positive t12883 l12883
def t12885 := AffineClosure.negative t12883 l12883
def t12886 := AffineClosure.negative t12882 l12882
def t12887 := AffineClosure.negative t12863 l12863
def l12887 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t12888 := AffineClosure.positive t12887 l12887
def t12889 := AffineClosure.negative t12887 l12887
def l12889 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t12890 := AffineClosure.positive t12889 l12889
def l12890 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t12891 := AffineClosure.positive t12890 l12890
def l12891 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t12892 := AffineClosure.positive t12891 l12891
def l12892 : Linear 13 := ![-1,-1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t12893 := AffineClosure.positive t12892 l12892
def l12893 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,-1]
def t12894 := AffineClosure.positive t12893 l12893
def t12895 := AffineClosure.negative t12893 l12893
def l12895 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t12896 := AffineClosure.positive t12895 l12895
def t12897 := AffineClosure.negative t12895 l12895
def t12898 := AffineClosure.negative t12892 l12892
def l12898 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t12899 := AffineClosure.positive t12898 l12898
def t12900 := AffineClosure.negative t12898 l12898
def l12900 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t12901 := AffineClosure.positive t12900 l12900
def t12902 := AffineClosure.negative t12900 l12900
def t12903 := AffineClosure.negative t12891 l12891
def l12903 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t12904 := AffineClosure.positive t12903 l12903
def t12905 := AffineClosure.negative t12903 l12903
def t12906 := AffineClosure.negative t12890 l12890
def t12907 := AffineClosure.negative t12889 l12889
def l12907 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t12908 := AffineClosure.positive t12907 l12907
def l12908 : Linear 13 := ![-1,1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t12909 := AffineClosure.positive t12908 l12908
def l12909 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t12910 := AffineClosure.positive t12909 l12909
def l12910 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t12911 := AffineClosure.positive t12910 l12910
def t12912 := AffineClosure.negative t12910 l12910
def l12912 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t12913 := AffineClosure.positive t12912 l12912
def t12914 := AffineClosure.negative t12912 l12912
def t12915 := AffineClosure.negative t12909 l12909
def t12916 := AffineClosure.negative t12908 l12908
def l12916 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t12917 := AffineClosure.positive t12916 l12916
def l12917 : Linear 13 := ![1,1,1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t12918 := AffineClosure.positive t12917 l12917
def l12918 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t12919 := AffineClosure.positive t12918 l12918
def t12920 := AffineClosure.negative t12918 l12918
def t12921 := AffineClosure.negative t12917 l12917
def l12921 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t12922 := AffineClosure.positive t12921 l12921
def l12922 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t12923 := AffineClosure.positive t12922 l12922
def t12924 := AffineClosure.negative t12922 l12922
def t12925 := AffineClosure.negative t12921 l12921
def t12926 := AffineClosure.negative t12916 l12916
def t12927 := AffineClosure.negative t12907 l12907
def l12927 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t12928 := AffineClosure.positive t12927 l12927
def t12929 := AffineClosure.negative t12927 l12927
def l12929 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t12930 := AffineClosure.positive t12929 l12929
def l12930 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t12931 := AffineClosure.positive t12930 l12930
def t12932 := AffineClosure.negative t12930 l12930
def t12933 := AffineClosure.negative t12929 l12929
def t12934 := AffineClosure.negative t12844 l12844
def l12934 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t12935 := AffineClosure.positive t12934 l12934
def l12935 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t12936 := AffineClosure.positive t12935 l12935
def l12936 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t12937 := AffineClosure.positive t12936 l12936
def t12938 := AffineClosure.negative t12936 l12936
def l12938 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t12939 := AffineClosure.positive t12938 l12938
def t12940 := AffineClosure.negative t12938 l12938
def l12940 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t12941 := AffineClosure.positive t12940 l12940
def t12942 := AffineClosure.negative t12940 l12940
def t12943 := AffineClosure.negative t12935 l12935
def l12943 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t12944 := AffineClosure.positive t12943 l12943
def t12945 := AffineClosure.negative t12943 l12943
def t12946 := AffineClosure.negative t12934 l12934
def l12946 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t12947 := AffineClosure.positive t12946 l12946
def l12947 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t12948 := AffineClosure.positive t12947 l12947
def l12948 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t12949 := AffineClosure.positive t12948 l12948
def t12950 := AffineClosure.negative t12948 l12948
def l12950 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t12951 := AffineClosure.positive t12950 l12950
def t12952 := AffineClosure.negative t12950 l12950
def t12953 := AffineClosure.negative t12947 l12947
def l12953 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t12954 := AffineClosure.positive t12953 l12953
def t12955 := AffineClosure.negative t12953 l12953
def t12956 := AffineClosure.negative t12946 l12946
def l12956 : Linear 13 := ![-1,1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t12957 := AffineClosure.positive t12956 l12956
def l12957 : Linear 13 := ![1,1,1,-1,1,-1,1,-1,1,-1,-1,1,-1]
def t12958 := AffineClosure.positive t12957 l12957
def l12958 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t12959 := AffineClosure.positive t12958 l12958
def t12960 := AffineClosure.negative t12958 l12958
def l12960 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,-1,-1,1,-1]
def t12961 := AffineClosure.positive t12960 l12960
def l12961 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t12962 := AffineClosure.positive t12961 l12961
def t12963 := AffineClosure.negative t12961 l12961
def t12964 := AffineClosure.negative t12960 l12960
def t12965 := AffineClosure.negative t12957 l12957
def t12966 := AffineClosure.negative t12956 l12956
end W113Vega13.C00

namespace W113Vega13.C00.N12847
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12847
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12847.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x39a05,0x110101001112,[.raw 2 0x35ddf57 8 0x133020104013602]⟩,⟨2,70295,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,3402,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩,⟨2,45967,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x136020135020604]⟩,⟨2,0x21017,0x1001010101112,[.raw 2 0x1f77757 10 0x1310203040138022404]⟩,⟨2,42433,0x110101011002,[.raw 2 0x35ddd7f 10 0x1380224020306013102]⟩,⟨2,0x30a10,0x110101010002,[.raw 2 0x35dddff 10 0x1380224040131020304]⟩,⟨2,21799,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x3138d,0x110010000112,[.raw 2 0x35f7fd7 8 0x13902012f020604]⟩,⟨2,4235,0x110210001110,[.raw 2 0x35f7f57 10 0x13502012f012c012b06]⟩,⟨2,39843,0x110120001110,[.raw 2 0x35dff57 10 0x135020134012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12847.length) := [(5054,0,0),(10195,0,1),(10037,0,2),(10180,0,3),(10168,0,4),(10152,0,5),(10151,0,6),(10117,0,7),(10193,0,8),(10256,0,9),(10171,0,10),(10184,0,11),(10320,0,12),(5053,1,1),(10219,1,2),(10202,1,3),(10097,1,4),(10152,1,5),(10145,1,6),(10139,1,7),(10259,1,8),(10155,1,9),(10193,1,10),(10113,1,11),(0x4ebe0,1,12),(0x1bf0ad,1,17),(0x6556d,1,24),(0x11c27e,1,44),(0x1d84ac,1,49),(0x5e1e0d,1,57),(4716,2,2),(9887,2,3),(10191,2,4),(10599,2,5),(10328,2,6),(10395,2,7),(9666,2,8),(10102,2,9),(10100,2,10),(10098,2,11),(11019,2,12),(0xede59,2,36),(0x1b832,2,39),(0x3c222e,2,57),(4991,3,3),(10210,3,4),(10319,3,5),(10233,3,6),(10236,3,7),(9929,3,8),(10136,3,9),(10105,3,10),(10121,3,11),(10462,3,12),(0x14326f,3,20),(0x34129f,3,35),(5079,4,4),(10071,4,5),(10104,4,6),(10089,4,7),(10342,4,8),(10229,4,9),(10217,4,10),(10172,4,11),(10008,4,12),(4952,5,5),(10095,5,6),(10088,5,7),(10448,5,8),(10171,5,9),(10204,5,10),(10211,5,11),(9669,5,12),(5064,6,6),(10166,6,7),(10212,6,8),(10144,6,9),(10171,6,10),(10155,6,11),(9992,6,12),(5042,7,7),(10320,7,8),(10160,7,9),(10169,7,10),(10196,7,11),(9912,7,12),(4796,8,8),(10098,8,9),(10018,8,10),(10094,8,11),(10932,8,12),(5053,9,9),(10154,9,10),(10105,9,11),(10136,9,12),(5069,10,10),(10146,10,11),(10309,10,12),(5062,11,11),(10189,11,12),(4398,12,12),(0x4db99,12,53),(0x7ffb1,17,34),(5490,17,35),(8632,17,36),(5416,17,39),(25219,17,57),(58415,18,20),(0x76a05,18,46),(0x45004,18,56),(0x3b795,19,46),(0x3e3ad,19,56),(11203,20,25),(0x720a9,20,36),(16082,20,39),(80384,20,50),(0x3f3ab,20,53),(0x60a1c,20,57),(14224,21,39),(0x1f8af,22,57),(0x49e26,24,35),(0x2a761,24,36),(0x57249,25,34),(0x7fbd8,25,35),(0xa1580,25,43),(90371,25,46),(29204,29,29),(0x9260c,29,36),(6264,29,39),(0x55825,29,43),(0x38413,29,44),(0x23ae7,29,50),(1594,29,51),(20448,29,56),(74732,31,46),(13200,32,39),(0xd56df,34,43),(0x1d5500,35,49),(0x48566,35,53),(0xe026b,35,57),(0x1cf229,36,43),(0x154cef,36,44),(0x73b3d,36,46),(0x46508,36,51),(0xd879e,36,56),(38027,39,43),(34003,39,44),(34217,39,46),(28333,39,47),(3440,39,51),(25326,39,56),(0x665e1,43,43),(0x2fa54,43,46),(0x2206f,43,50),(0x7cfed,43,53),(0x9f61e,43,54),(0x7f169,43,57),(0x4591d,44,47),(0x49372,44,53),(0x145d9c,46,48),(0x5e966,46,49),(0x31c35,46,53),(0x68c60,47,50),(0x1d6d8,49,57),(0x262b2,51,51),(0x181d4d,51,53),(0x59361,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(850,![6,-24,-40,-11,-19,28,6,13,22,-7,13,-19,-28]),(788,![29,-31,5,40,-27,17,-15,-16,-28,-8,16,17,9]),(491,![4,-5,29,11,-5,-17,-6,-8,24,1,4,2,-40])]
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
theorem conclusion : AffineWireTree.Solves t12847 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12847

namespace W113Vega13.C00.N12849
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12849
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12849.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x62625,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013902]⟩,⟨2,2946,0x110021000111,[.raw 2 0x35fdfd5 10 0x12d0201390136013506]⟩,⟨2,0x1a1b1,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13902012d02]⟩,⟨2,47666,0x110101001112,[.raw 2 0x35ddf57 8 0x133020104013602]⟩,⟨2,2881,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,67030,0x1001010120001,[.raw 2 0x1f777fd 12 0x13602013a01390135020208]⟩,⟨2,0x3170d,0x110101010002,[.raw 2 0x35dddff 10 0x1380224040131020304]⟩,⟨2,0x1e4a7,0x110201010001,[.raw 2 0x35fddfd 12 0x13802240401390135013106]⟩,⟨2,10262,0x1001021110001,[.raw 2 0x1f7d5fd 10 0x134012c012b06013502]⟩,⟨2,32724,0x110120001110,[.raw 2 0x35dff57 10 0x135020134012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12849.length) := [(8994,0,0),(17347,0,1),(17259,0,2),(16989,0,3),(17548,0,4),(17448,0,5),(16823,0,6),(18154,0,7),(16308,0,8),(17914,0,9),(17015,0,10),(16617,0,11),(17807,0,12),(8925,1,1),(17652,1,2),(15262,1,3),(17727,1,4),(18249,1,5),(17592,1,6),(17117,1,7),(17499,1,8),(17851,1,9),(16042,1,10),(17346,1,11),(17328,1,12),(8465,2,2),(17350,2,3),(16915,2,4),(17202,2,5),(17672,2,6),(17837,2,7),(17671,2,8),(16856,2,9),(17736,2,10),(16762,2,11),(17064,2,12),(0x2063ef,2,53),(9383,3,3),(16803,3,4),(17430,3,5),(18046,3,6),(16069,3,7),(19331,3,8),(16152,3,9),(18552,3,10),(18518,3,11),(15956,3,12),(8705,4,4),(17816,4,5),(17227,4,6),(17978,4,7),(16717,4,8),(17799,4,9),(17023,4,10),(16399,4,11),(17585,4,12),(9008,5,5),(17219,5,6),(16331,5,7),(16373,5,8),(18168,5,9),(16671,5,10),(17661,5,11),(18470,5,12),(8639,6,6),(16837,6,7),(17342,6,8),(17320,6,9),(17586,6,10),(18090,6,11),(17554,6,12),(9187,7,7),(17183,7,8),(17546,7,9),(16681,7,10),(16977,7,11),(17333,7,12),(8933,8,8),(16400,8,9),(18736,8,10),(18160,8,11),(16954,8,12),(9033,9,9),(16458,9,10),(16560,9,11),(17693,9,12),(9140,10,10),(18404,10,11),(16592,10,12),(8698,11,11),(16892,11,12),(0x1038ee,11,20),(8562,12,12),(0x3d26b,12,44),(0x11eede,12,53),(0x274aa,13,58),(0x2e358,15,58),(0x34a9e,16,58),(42428,17,58),(0x88a92,18,34),(0x3db5d,18,46),(0x206a6,18,47),(0x1bb1c,18,56),(0x3f7e3,18,58),(32049,20,39),(36495,20,44),(0x462f4,20,50),(76302,23,58),(26716,24,39),(0xf6665,24,49),(0x31d6e,24,51),(0x9ec31,24,53),(0x89cd5,24,58),(0x29126,26,58),(0xbd84d,27,58),(77999,29,35),(0x2015d,29,46),(5990,29,54),(0xc7541,31,58),(0x64cfd,32,36),(24105,33,58),(0x8bbf2,34,36),(0x477f0,34,44),(0xe94be,34,57),(0x72f8d,35,36),(0x13bd79,35,43),(0x303f63,35,49),(0x9b941,35,53),(0x1936a,36,39),(0x3d165,36,44),(0x75815,36,48),(0x80e46,36,55),(0x155f55,36,56),(5233,39,46),(48302,39,48),(26682,39,51),(73545,39,56),(0x1b4236,43,49),(0x9bc5c,43,51),(0xd773e,43,53),(0x11e70d,44,49),(0x889b8,44,51),(0x1902d2,44,53),(0x9fccf,44,56),(0x261957,45,49),(0x4798f,45,53),(0xf8d34,46,49),(0x225cd,46,50),(22486,47,47),(0x3ac93,47,54),(11768,48,50),(0x2060f7,48,53),(0x21196f,48,54),(0x2d9621,49,53),(0xa9ec9,49,54),(0x18bc0f,49,56),(0xe0788,50,56),(0x21bb2e,51,53),(0x2af79,51,54),(0x111768,51,56),(0x741b1,53,58),(0x23cbd,54,56),(0x228e1,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(282,![4,-18,-19,-27,-18,16,17,33,18,-20,11,-34,-40]),(54459,![0,2,-4,2,0,3,2,-4,2,1,-1,-2,0]),(1474,![23,-20,-16,40,-10,-6,-4,3,-14,-9,25,-9,7]),(444,![33,-18,-22,-24,36,12,-12,10,-40,38,-29,-29,9]),(73013,![1,-1,0,-2,0,-3,0,4,1,-1,1,-2,-2]),(2114,![9,-12,4,-16,-3,-26,-5,40,8,-13,7,-19,-20]),(1536,![29,-9,-39,-3,-5,0,26,-15,40,-2,-7,-31,22]),(160,![2,24,-21,40,-15,-8,-4,17,-29,-5,25,-22,17]),(429,![19,25,-2,-40,11,13,-8,15,-32,21,-29,-21,21])]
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
theorem conclusion : AffineWireTree.Solves t12849 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12849

namespace W113Vega13.C00.N12851
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12851
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12851.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x5d140f222a2d0db060bf0e,0x110201010001,[.raw 2 0x35fddfd 10 0x138022404013a020104]⟩,⟨2,0x8e683f429ede7231e6a80,0x110101010002,[.raw 2 0x35dddff 10 0x1380224040131020304]⟩,⟨2,0x29045d9045cf1f4680c1a8,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1ce4a476a3b330996a0a2,0x201001010011,[.raw 2 0x3f7ddf5 21 0x13b020a3a05380a360533052e052d022008101411]⟩,⟨2,0x6e729d6e2a7d6db6aa7366,0x101002010011,[.raw 2 0x377fdf5 16 0x13b02013a0130012e012c012b02230c]⟩,⟨2,0x99cd7f466c439673c2060,0x102001010011,[.raw 2 0x37fddf5 21 0x13b020a3a053805360533052b02200614020f1411]⟩,⟨2,0xe15d3b631ab4961c7c344,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x136020135020604]⟩,⟨2,0x3f2516b360e68dc58bbcb0,0x110101001112,[.raw 2 0x35ddf57 8 0x133020104013602]⟩,⟨2,0x36cf0aa57cf4ea15daf11e,0x1001010110002,[.raw 2 0x1f775ff 8 0x136020133020104]⟩,⟨2,0x11e581dd80a6d149ffce62,0x100101211100,[.raw 2 0x37ddd5f 10 0x12c020304012b022204]⟩,⟨2,0x152284a8ca5b8bf0d9d556,0x110101211000,[.raw 2 0x35ddd7f 10 0x1370224022306013102]⟩,⟨2,0xa6960d600ea6a5d474fc8,0x1101001010012,[.raw 2 0x177ddf7 16 0x13b020c04013a01380130022402230a]⟩,⟨2,0x2507c8360c09578a06a5b6,0x110021000111,[.raw 2 0x35fdfd5 10 0x12d0201390136013506]⟩,⟨2,0x165d46c74f93e864bf21ec,0x100120111100,[.raw 2 0x37df55f 10 0x1350134012c06012b02]⟩,⟨2,0x1cd2476d403d7d5291710e,0x1001010100112,[.raw 2 0x1f777d7 23 0x13102013b01380137013401330130012e042402230313]⟩,⟨2,0xd9fc1b217b8eb754df464,0x1001010200111,[.raw 2 0x1f77fd5 10 0x1310201370224022306]⟩,⟨2,0x977abc80c46e2814f181e,0x1010112101100,[.raw 2 0x1dd775f 16 0x13a0130012e012c012b02230c013b02]⟩,⟨2,0x217c03666aba130337a3a,0x1012110101100,[.raw 2 0x1dd775f 21 0xa3a053805360533052b02200614020f1411013b02]⟩,⟨2,0x1563263aec1b9f431c9178,0x211010000111,[.raw 2 0x3d77fd5 18 0x1380135013106013b013a012e022402230a]⟩,⟨2,0xc3ac22e996425c89693e4,0x110120001110,[.raw 2 0x35dff57 21 0x135020a3a05380a360533052e052d022008191411]⟩,⟨2,0xeb02a0fc8872581f63ca4,0x110210001110,[.raw 2 0x35f7f57 10 0x13502012f012c012b06]⟩,⟨2,0xa745b3a415a9ae5c9d8b0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13902012d02]⟩,⟨2,0x92dcab2236fc2615e0174,0x10110101102,[.raw 2 0x3dd775f 16 0x13a01380130022402230a013b020c04]⟩,⟨2,0x1165f14c1d564e36c5fcd6,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12851.length) := [(0x24d5f59015a291861edab6,13,51),(0x86a9a8772cea8aad8fe8,14,14),(0x44443325a230a2c1a8c524,14,16),(0x81656eed37f421b7b1f24,14,26),(0x6c2ec73e6ba607ecca011a,14,45),(0x3d62a97dceee3ca1a8d038,14,46),(0x2e467005548c7bceae1702,14,53),(0x7a0807b9ce3f4ec793b50,15,16),(0xcb03fbde2f0f84aa8b9536,15,51),(0x1fabf214984af30c86981c,16,16),(0x6534d219c392006b659fa8,16,26),(0x715940dd6bc82652233206,16,44),(0x6a0dfb397fb2321c9d418,16,45),(0x410e6f0b681f44178be28a,16,46),(0x1c7ed32e33f5617d8399b6,17,44),(0x67b23ede491295237dda2a,17,59),(0x1112737638572f32422a9aa,18,46),(0x34eac39c8f69ebc9ba4626,19,44),(0x19b17d173ff1fa5f7dc2c,20,23),(0x8a72bee1f943b9d45499c,20,25),(0x87fd491d5b4d90c17ccc0,20,39),(0x2c69bf71b0125f7bfecf0e,20,57),(0x11d759facdbdb5e36ea061a,20,58),(0x4d038126e4f44b3447068e,21,54),(0xca4c95b28975c79d54b226,23,56),(0x104aaf251354b6a79d1c80,24,24),(0x7c22d27062ce66f20cf46,24,57),(0x600c002e28e39c9fe5794,25,42),(0x3247b86d211dda10585228,25,47),(0x6d3043d9134e6f561c8e82,25,54),(0x654e50833f03d356ad52de,25,56),(0xeb031dee8a21e01083770,26,26),(0x1ac4192c7c8aba5cd7cfac,27,43),(0x2594ecc652b4498130a784,27,48),(0xc7767b62386c031794b01c,29,51),(0x1567bf7b3521164e451aba,29,57),(0x30179573f8d76572242a5e,30,56),(0x1a02042ba315d87f67aafa,31,46),(0x22e9f0172b910142418bf6,31,53),(0x2668028ead2e551fc576b8,32,34),(0x6a3758f656d141d15322c,32,39),(0x5e5a67fcb6e1b3c6ef5fb2,32,44),(0x89852134db913315cec9e8,32,58),(0xa0b2acf1563103aac36924,33,51),(0x9df01f827946daee377ae4,33,53),(0x1dfcf3f81fee9191a52d0e,34,38),(0x28574712ed1d5d4c337400,35,40),(0x6e161beab862b7ff080e2,35,41),(0x1a85c8b3270bcff43f4f36,35,42),(0x1603dde53d7358e141455c,36,38),(0x4d1b00d9b72e0d8cd650c,36,40),(0x105d698b026a8e858836fa,36,42),(0x437a65d0dc7abea36ee15,38,59),(0x25ebcc3c7becc00c0468ec,39,43),(0x1c4bdac152e5f8d9ad973d,39,44),(0x119b819e0b50a9c6ffdfc0,39,48),(0x4d1ceea561073359d0e65,39,53),(0xc9e1082bb7b91c9882c0,39,59),(0x21dda62ee7917cd7cb08f,40,43),(0x8ccd8d81331389325e1f7,40,46),(0x20409fa3980a31813fb1a5,40,48),(0x4e0d077cf15ef80f73304,40,54),(0x40168cc81578af474b9bc,41,44),(0x6078acc29addacd4a2d0c,41,54),(0xc96f4ff31bcb96fc76bb5,42,46),(0x11a2606540e37c9922940e,42,48),(0x168be86e6051eb5f69cc42,42,59),(0xbacea3fc93b78762707745,43,43)]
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
theorem conclusion : AffineWireTree.Solves t12851 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12851

namespace W113Vega13.C00.N12854
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12854
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12854.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x21ba3,0x110101001112,[.raw 2 0x35ddf57 8 0x133020104013602]⟩,⟨2,40480,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013c0139012c06]⟩,⟨2,2479,0x1001210101100,[.raw 2 0x1f7775f 10 0x13a0201380224020106]⟩,⟨2,82028,0x110101010002,[.raw 2 0x35dddff 12 0x138022404013c0139013106]⟩,⟨2,3570,0x110101011002,[.raw 2 0x35ddd7f 21 0x143d0f39052e14240a230221061d02191411013102]⟩,⟨2,0x26bcb,0x110201010001,[.raw 2 0x35fddfd 10 0x138022404013a020104]⟩,⟨2,95723,0x1020110101100,[.raw 2 0x1fd775f 8 0x13b020138020104]⟩,⟨2,20028,0x1001010110002,[.raw 2 0x1f775ff 8 0x136020133020104]⟩,⟨2,0x1e0ff,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1360201390135012d06]⟩,⟨2,27508,0x100102111100,[.raw 2 0x37df55f 10 0x13c0139012c06012b02]⟩,⟨2,90617,0x1001010101112,[.raw 2 0x1f77757 12 0x13c01390131060138022404]⟩,⟨2,5105,0x121001010011,[.raw 2 0x377ddf5 8 0x138020104013b02]⟩,⟨2,10066,0x100120111100,[.raw 2 0x37df55f 10 0x1350134012c06012b02]⟩,⟨2,0x28327,0x110010002111,[.raw 2 0x35f7fd5 6 0x13c02013902]⟩,⟨2,37799,0x112010000111,[.raw 2 0x35f7fd5 10 0x1380135013106013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12854.length) := [(3503,0,0),(6729,0,1),(6056,0,2),(6640,0,3),(6924,0,4),(5427,0,5),(5371,0,6),(7782,0,7),(5291,0,8),(7767,0,9),(6590,0,10),(5803,0,11),(5615,0,12),(2980,1,1),(5820,1,2),(5988,1,3),(6021,1,4),(6237,1,5),(6589,1,6),(7253,1,7),(6583,1,8),(7188,1,9),(6908,1,10),(5485,1,11),(42800,1,12),(0x125b7b,1,34),(0x399686,1,44),(0x448bd5,1,49),(0x581937,1,53),(0x17adff,1,56),(3069,2,2),(5655,2,3),(5980,2,4),(6312,2,5),(7231,2,6),(6740,2,7),(7339,2,8),(7596,2,9),(6555,2,10),(5662,2,11),(4686,2,12),(0x22c6d,2,19),(93531,2,39),(3058,3,3),(5906,3,4),(6876,3,5),(7375,3,6),(6761,3,7),(6779,3,8),(5566,3,9),(7004,3,10),(5730,3,11),(5466,3,12),(0x12d348,3,34),(0x37eb7,3,44),(0x2f249f,3,46),(0x438ac,3,49),(2664,4,4),(6617,4,5),(7713,4,6),(6496,4,7),(6831,4,8),(5731,4,9),(6986,4,10),(6087,4,11),(6565,4,12),(3791,5,5),(6622,5,6),(6191,5,7),(7043,5,8),(5794,5,9),(6446,5,10),(6333,5,11),(5582,5,12),(2557,6,6),(6367,6,7),(6146,6,8),(7204,6,9),(5393,6,10),(7056,6,11),(8086,6,12),(2889,7,7),(5534,7,8),(4793,7,9),(6803,7,10),(7560,7,11),(8307,7,12),(3622,8,8),(6907,8,9),(5833,8,10),(7197,8,11),(6802,8,12),(2964,9,9),(6450,9,10),(7997,9,11),(8335,9,12),(3223,10,10),(6532,10,11),(6334,10,12),(2469,11,11),(4229,11,12),(2448,12,12),(0x429a4,12,35),(0x255cdd,12,36),(0x1c2dbb,12,49),(0x1e85c2,12,60),(5688,14,51),(0x54ea8,17,35),(43456,19,20),(0x40115,19,43),(0x1a16c,19,44),(0x30426,19,46),(0xaa86e,19,56),(70093,20,25),(14641,20,39),(7809,22,39),(0x65d46,22,61),(0xc6010,25,35),(85377,25,43),(11974,25,56),(64154,25,59),(54804,26,35),(0x21ace,26,49),(31295,29,44),(0x643d2,29,61),(9262,32,39),(0x3d8dd,32,61),(41912,33,61),(0xf051d,34,60),(0x13edfa,35,49),(0x19ca3e,35,58),(0x64728,35,60),(0x10fc41,35,61),(0x91e23,36,43),(0xabc6e,36,46),(0x6272f,36,53),(0x21f650,36,56),(6882,39,43),(28236,39,46),(14400,39,48),(3685,39,51),(16794,39,56),(25169,39,59),(28079,43,43),(0xb3d8c,43,50),(0x7d381,44,47),(0x7e0d2,44,49),(0x498f2,44,51),(0x61674,44,53),(0x2faca,44,60),(0x2b791,46,47),(0x118b04,46,49),(0x3a7e8,46,51),(0x146e3f,49,53),(0x1ced14,51,53),(0x25d15,51,56),(0x543a0,51,61),(0xaeda0,53,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(28804,![2,-2,-4,-3,-4,2,0,1,3,-1,3,-3,-3]),(6,![28,5,11,-9,-27,4,22,-32,5,-38,12,27,40]),(160,![3,25,26,-9,-10,-2,-8,-27,20,18,4,21,-40]),(14,![2,-17,2,-26,-10,-28,26,-1,12,40,-9,-3,17]),(4535,![40,19,-7,-6,-5,-31,-9,17,-30,3,16,-1,-8]),(214,![2,-30,-27,-29,-24,-11,40,20,17,21,11,-34,-38]),(807,![31,40,6,-19,-11,-17,25,-22,2,-26,18,21,-21]),(1008,![18,-7,-7,-12,-1,18,0,10,10,-40,-7,-21,20])]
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
theorem conclusion : AffineWireTree.Solves t12854 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12854

namespace W113Vega13.C00.N12855
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12855
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12855.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1750c72,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013c0139012c06]⟩,⟨2,0xbded6fc,0x110101010002,[.raw 2 0x35dddff 12 0x138022404013c0139013106]⟩,⟨2,0x2a4900,0x110101011002,[.raw 2 0x35ddd7f 12 0x13c01390138022408013102]⟩,⟨2,0x2875184,0x1001010101112,[.raw 2 0x1f77757 12 0x13c01390131060138022404]⟩,⟨2,0x274a769,0x1001010110002,[.raw 2 0x1f775ff 8 0x136020133020104]⟩,⟨2,0x6ae70f4,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1360201390135012d06]⟩,⟨2,0x7528286,0x110101001112,[.raw 2 0x35ddf57 8 0x133020104013602]⟩,⟨2,0xd4122c,0x1001010210001,[.raw 2 0x1f77dfd 12 0x13602013d01350133022308]⟩,⟨2,0x620b977,0x1020110101100,[.raw 2 0x1fd775f 8 0x13b020138020104]⟩,⟨2,0x1ded1b1,0x100102111100,[.raw 2 0x37df55f 10 0x13c0139012c06012b02]⟩,⟨2,0xa1b945d,0x110010002111,[.raw 2 0x35f7fd5 6 0x13c02013902]⟩,⟨2,0x1475446,0x112010000111,[.raw 2 0x35f7fd5 10 0x1380135013106013902]⟩,⟨2,0x85dbd,0x110010001112,[.raw 2 0x35f7f57 10 0x13c02013d0136013306]⟩,⟨2,0x3ad2424,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13902012d02]⟩,⟨2,0x333a951,0x121001010011,[.raw 2 0x377ddf5 8 0x138020104013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12855.length) := [(0x1708ae,0,0),(0x2e1353,0,1),(0x2e1425,0,2),(0x2e1261,0,3),(0x2e13c2,0,4),(0x2e106a,0,5),(0x2e156a,0,6),(0x2e1074,0,7),(0x2e149e,0,8),(0x2e1729,0,9),(0x2e11e1,0,10),(0x2e143b,0,11),(0x2e14b4,0,12),(0x170676,1,1),(0x2e0d0a,1,2),(0x2e0cac,1,3),(0x2e0d61,1,4),(0x2e1536,1,5),(0x2e1673,1,6),(0x2e13ab,1,7),(0x2e1af6,1,8),(0x2e14a6,1,9),(0x2e1696,1,10),(0x2e0dca,1,11),(0x2e0cc1,1,12),(0x332b0624,1,44),(0x55304a9b,1,49),(0x9565e8da,1,53),(0x7945efdf,1,56),(0x5808ee5e,1,60),(0x1706cf,2,2),(0x2e124c,2,3),(0x2e0c61,2,4),(0x2e195f,2,5),(0x2e13c0,2,6),(0x2e18ab,2,7),(0x2e1332,2,8),(0x2e0dd0,2,9),(0x2e17a0,2,10),(0x2e0cf8,2,11),(0x2e10b9,2,12),(0xbc39be0,2,19),(0x5194c52,2,39),(0x37b82a5,2,49),(0x1708d2,3,3),(0x2e1235,3,4),(0x2e157a,3,5),(0x2e1462,3,6),(0x2e1369,3,7),(0x2e13fd,3,8),(0x2e13bc,3,9),(0x2e13a0,3,10),(0x2e11a4,3,11),(0x2e0e6d,3,12),(0x170694,4,4),(0x2e1968,4,5),(0x2e140a,4,6),(0x2e185c,4,7),(0x2e12f6,4,8),(0x2e0ecb,4,9),(0x2e1767,4,10),(0x2e0c13,4,11),(0x2e119c,4,12),(0x1708ea,5,5),(0x2e1076,5,6),(0x2e0f0b,5,7),(0x2e11c7,5,8),(0x2e1677,5,9),(0x2e0d6b,5,10),(0x2e183d,5,11),(0x2e146c,5,12),(0x1708ab,6,6),(0x2e1384,6,7),(0x2e135f,6,8),(0x2e0f19,6,9),(0x2e1372,6,10),(0x2e13da,6,11),(0x2e14da,6,12),(0x1704d4,7,7),(0x2e1733,7,8),(0x2e1bd5,7,9),(0x2e0e47,7,10),(0x2e194f,7,11),(0x2e10f2,7,12),(0x170463,8,8),(0x2e1255,8,9),(0x2e144a,8,10),(0x2e141e,8,11),(0x2e17ac,8,12),(0x17036c,9,9),(0x2e1754,9,10),(0x2e0d7c,9,11),(0x2e153b,9,12),(0x1707ef,10,10),(0x2e17ec,10,11),(0x2e14cd,10,12),(0x41ca42f,10,60),(0x17062f,11,11),(0x2e11df,11,12),(0x7118c8d1,11,35),(0x3b8bbd03,11,48),(0x3e992bcc,11,61),(0x170472,12,12),(0x23b1f91a,12,35),(0x6435b111,12,60),(0x6ae6916,14,61),(0x31d6ca6,17,44),(0x4c68f81,18,35),(0x10914891,18,46),(0xcf667f6,18,56),(0xa5927c6,18,59),(0xb00dff9,19,56),(91752,20,25),(0xdc781,20,39),(0x1670295,20,44),(0x4409a14,22,44),(0x82a833,25,34),(0xa53e71d,25,56),(0x2e0f9f2,26,49),(0x7aea3c0,29,44),(0xecc391,33,44),(0x16bf28b5,34,44),(0x5435c08,34,60),(0x13a0615,35,39),(0x1dfa25fe,35,49),(0x21c11eb7,35,53),(0xc7342190,35,58),(0x37c667a2,35,60),(0x162d40e0,36,53),(0x21404736,36,56),(0x16460ee,39,46),(0xe307aa,39,48),(0x260a644,39,59),(0x2dc0a03,39,61),(0x16076101,43,49),(0x13419fe0,43,50),(0x1b4e2389,44,51),(0x45800cb,44,56),(0x36102ec4,44,61),(0xe943b7e,45,49),(0x15e1b69b,46,47),(0x2e2588e2,46,49),(0x49f8ed,46,50),(0x1a63aab9,46,51),(0x415442f,46,58),(0x5ea95d37,49,60),(0x21f1069f,50,56),(0xbc5ecd,50,61),(0xad9445f3,51,53),(0x17bf95ef,51,56),(0x1861e1b4,53,53),(0x6d7be0c,53,57),(0xafc95fd,53,61),(0x26f7a8cd,54,61),(0x45f4479d,56,60),(0xe2e8fed,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3643b,![16,-34,-40,-15,-38,27,8,21,19,-27,32,-37,-31]),(57716,![2,35,-40,-2,21,6,-22,29,-23,-4,-2,-27,28]),(0x109ad3,![18,27,-8,-31,-16,-40,14,5,7,13,18,11,-5]),(0x28049,![4,-14,-22,-33,-16,-5,12,40,12,-22,14,-27,-6]),(0x4616b33,![1,0,0,1,0,2,0,0,-1,-4,0,0,3]),(0x332d7,![40,-4,21,-24,10,-12,-12,-15,18,-19,-11,11,-14]),(0xd7a3f,![3,40,-1,-18,1,10,-13,14,-17,1,-6,4,-1]),(0x765d7,![26,9,-40,-40,-27,-27,31,16,35,-19,34,-32,-19]),(0x6998c,![11,35,-12,14,-8,12,-17,39,-40,-39,10,-12,33]),(0x24148,![35,35,17,-14,34,-23,-32,-8,9,-30,-11,28,-40]),(0x248d7,![4,13,-2,-19,-2,1,15,5,-40,28,5,8,-21])]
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
theorem conclusion : AffineWireTree.Solves t12855 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12855

namespace W113Vega13.C00.N12858
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12858
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12858.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,3165,0x110101000112,[.raw 2 0x35ddfd7 8 0x13e020104013402]⟩,⟨2,0x2ff89,0x110101001112,[.raw 2 0x35ddf57 8 0x133020104013602]⟩,⟨2,0x2243e,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1360201390135012d06]⟩,⟨2,0x27081,0x1020110101100,[.raw 2 0x1fd775f 8 0x13b020138020104]⟩,⟨2,72681,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013902]⟩,⟨2,5256,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013c02]⟩,⟨2,0x260aa,0x110210001111,[.raw 2 0x35f7f55 8 0x135020004013c02]⟩,⟨2,0x3a97c,0x110101010002,[.raw 2 0x35dddff 10 0x1380224040131020304]⟩,⟨2,8718,0x1001010101112,[.raw 2 0x1f77757 10 0x1310203040138022404]⟩,⟨2,5446,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13c02012d020304]⟩,⟨2,12209,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13902012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12858.length) := [(4954,0,0),(10496,0,1),(9502,0,2),(8785,0,3),(9612,0,4),(8720,0,5),(9944,0,6),(9902,0,7),(8691,0,8),(8733,0,9),(8758,0,10),(9245,0,11),(9285,0,12),(4878,1,1),(8574,1,2),(8675,1,3),(8272,1,4),(8740,1,5),(10646,1,6),(10936,1,7),(8719,1,8),(7611,1,9),(9658,1,10),(8321,1,11),(9611,1,12),(0x3bda0,1,14),(0x3aede,1,56),(4396,2,2),(9395,2,3),(8548,2,4),(9489,2,5),(9469,2,6),(9712,2,7),(9497,2,8),(8925,2,9),(9954,2,10),(8831,2,11),(9501,2,12),(4853,3,3),(9375,3,4),(9708,3,5),(8786,3,6),(8691,3,7),(9708,3,8),(10068,3,9),(9521,3,10),(9532,3,11),(9226,3,12),(0x12f9ae,3,46),(0x1d15f,3,53),(0x15d41c,3,56),(0x189604,3,60),(3877,4,4),(9594,4,5),(9985,4,6),(10108,4,7),(9574,4,8),(8719,4,9),(10248,4,10),(8069,4,11),(9373,4,12),(4859,5,5),(8682,5,6),(8539,5,7),(9754,5,8),(10109,5,9),(9397,5,10),(9640,5,11),(9191,5,12),(4819,6,6),(9817,6,7),(8697,6,8),(8568,6,9),(8682,6,10),(9741,6,11),(9532,6,12),(4857,7,7),(8527,7,8),(8749,7,9),(8472,7,10),(9693,7,11),(9307,7,12),(4879,8,8),(10127,8,9),(9408,8,10),(9651,8,11),(9177,8,12),(4983,9,9),(10183,9,10),(9134,9,11),(9402,9,12),(0x10973c,9,53),(4394,10,10),(10137,10,11),(9159,10,12),(4238,11,11),(9304,11,12),(0x18f7a3,11,48),(0xcc2ea,11,61),(4601,12,12),(0xa4e42,14,35),(66094,14,61),(0x4b520,16,35),(0x4db48,17,53),(0x22aea,17,61),(0x4f5a8,18,35),(0x4324e,18,56),(12400,18,59),(48400,18,60),(0x1dec0,19,53),(0x4a728,21,53),(0x8253e,22,53),(0x2ac24,23,35),(10735,24,34),(5066,24,39),(0x24b0b,25,56),(97989,26,35),(0x2a865,26,53),(75135,27,61),(0x469d6,29,62),(0x7946f,31,35),(0xcc8ad,31,53),(30676,31,56),(0x24587,33,53),(25864,34,39),(0x1d38eb,34,44),(0x3e13f,34,58),(0x43828,34,61),(91258,35,39),(0xbd8e0,35,48),(0x21e46b,35,49),(0x347b6e,35,52),(29970,35,53),(0xf58f6,35,58),(0x1ae437,35,61),(0x13ca6f,36,56),(0x7a590,36,62),(18517,38,61),(29096,39,46),(25913,39,48),(56356,39,60),(25121,42,61),(0x490b7,43,49),(0x297f2,43,50),(81478,43,62),(0x1390f9,44,56),(0xbae51,44,61),(0x1accae,45,49),(0x60057,45,53),(0x84f72,46,47),(0x7beaf,46,49),(0x4cc43,46,50),(0xa4721,46,51),(62897,47,60),(5183,48,49),(0xc8a9b,48,50),(0x905ec,48,62),(0xec503,49,56),(0x1ebd2a,50,56),(33212,50,61),(0x16e827,51,53),(0x28fe6,51,60),(0x36456,51,62),(12865,54,61),(0x1a7626,57,62),(0x329f5,58,61),(89227,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(767,![27,-3,-24,-7,-5,-5,-3,27,-5,-40,10,-1,23]),(604,![31,37,-6,-22,2,-23,25,33,-23,-40,-11,-5,8]),(97893,![4,0,1,4,-1,-3,-3,1,-3,3,1,-1,4]),(956,![4,-28,-18,3,-40,7,17,17,7,-12,25,-30,0])]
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
theorem conclusion : AffineWireTree.Solves t12858 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12858

namespace W113Vega13.C00.N12859
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12859
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12859.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,65222,0x110101001112,[.raw 2 0x35ddf57 8 0x133020104013602]⟩,⟨2,0x34bea,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1360201390135012d06]⟩,⟨2,17148,0x1001010120001,[.raw 2 0x1f777fd 14 0x13602013e013d01380130012c0a]⟩,⟨2,0x2354e,0x110101020001,[.raw 2 0x35ddffd 10 0x138022404013e020204]⟩,⟨2,85420,0x110101010002,[.raw 2 0x35dddff 10 0x1380224040131020304]⟩,⟨2,56980,0x110101011002,[.raw 2 0x35ddd7f 10 0x1380224020306013102]⟩,⟨2,28468,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,42923,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013c02]⟩,⟨2,85981,0x110210001111,[.raw 2 0x35f7f55 8 0x135020004013c02]⟩,⟨2,0x1da39,0x1020110101100,[.raw 2 0x1fd775f 8 0x13b020138020104]⟩,⟨2,48331,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013902]⟩,⟨2,87367,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13902012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12859.length) := [(2808,0,0),(6497,0,1),(6264,0,2),(6538,0,3),(6409,0,4),(7282,0,5),(6916,0,6),(6419,0,7),(7328,0,8),(6628,0,9),(6848,0,10),(6332,0,11),(5767,0,12),(3114,1,1),(6087,1,2),(7089,1,3),(6338,1,4),(6716,1,5),(6475,1,6),(6904,1,7),(6674,1,8),(6549,1,9),(7191,1,10),(6237,1,11),(6800,1,12),(0x1b1a65,1,53),(2793,2,2),(7010,2,3),(5921,2,4),(6994,2,5),(6601,2,6),(7023,2,7),(6975,2,8),(6356,2,9),(7630,2,10),(0x10594a,2,11),(6581,2,12),(2869,3,3),(6727,3,4),(6876,3,5),(6971,3,6),(6255,3,7),(6913,3,8),(6480,3,9),(6130,3,10),(6980,3,11),(6019,3,12),(0x9dbeb,3,35),(3087,4,4),(6910,4,5),(6734,4,6),(6772,4,7),(6863,4,8),(6473,4,9),(7209,4,10),(6245,4,11),(6556,4,12),(3007,5,5),(6355,5,6),(6743,5,7),(6003,5,8),(6779,5,9),(6391,5,10),(6896,5,11),(7332,5,12),(3194,6,6),(6758,6,7),(6353,6,8),(6683,6,9),(6688,6,10),(6604,6,11),(7056,6,12),(3184,7,7),(6776,7,8),(6759,7,9),(6227,7,10),(6795,7,11),(6216,7,12),(3026,8,8),(6694,8,9),(6445,8,10),(6882,8,11),(7353,8,12),(3198,9,9),(6806,9,10),(6588,9,11),(6645,9,12),(2846,10,10),(7248,10,11),(6475,10,12),(3037,11,11),(6499,11,12),(0x2580a,11,24),(0x120ee6,11,35),(0x28dfa0,11,48),(0x77e96,11,59),(0x36ed93,11,62),(2730,12,12),(0x3bc3a0,12,35),(0x55601,18,35),(94597,18,56),(48591,18,60),(0x4cc5c,18,61),(0x59411,19,56),(0x21eef,24,34),(43210,25,56),(76172,29,53),(0x17fb06,34,44),(0x1147f1,34,46),(0x2bb34,34,53),(0x124074,34,60),(0x21267,34,61),(0x5a304,34,62),(0x498f6,35,47),(0x261825,35,49),(0x29302,35,50),(0xb5c3c,35,51),(0xbc1c4,35,52),(0x245703,35,53),(0x4786d,35,56),(0x121c7b,35,58),(0x81513,36,53),(0xe8d7e,36,56),(0x17427c,36,61),(36562,39,44),(703,39,48),(8200,39,53),(10067,39,59),(15608,39,60),(70853,39,61),(0xe2729,43,49),(36250,43,51),(0x49e91,43,53),(0x261f6,44,47),(0xaec3a,44,56),(0x79b2c,44,61),(75538,44,62),(0x114616,45,49),(0x344c2,45,56),(0x6e311,46,47),(0x3b32d,46,49),(0x62d48,46,51),(38191,48,50),(0x6d4f9,48,53),(0x1c5079,49,53),(97471,49,54),(0x60705,49,56),(0x5bf53,49,60),(0x34710,49,62),(0xdf6c5,50,53),(0x1e7ba1,50,56),(0x7cbc3,50,59),(0x1c422,50,61),(0x2d0449,51,53),(0x10c4ce,51,56),(0x77c83,51,59),(0x93fb8,51,60),(0x18c46,53,61),(0x558cf,54,61),(0xb3b7c,56,61),(44582,58,61),(0x56d65,58,62),(89369,60,61),(5378,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(375,![5,7,40,16,36,-22,-14,-8,-18,13,-33,22,14]),(236,![29,-10,-14,6,-4,-14,-11,23,-18,-23,15,9,40]),(1114,![35,-3,4,24,1,-30,-15,11,-30,11,4,-1,40]),(55846,![2,3,-2,-2,-2,-2,4,4,-2,-4,2,-2,-1]),(825,![24,31,40,-40,19,-11,9,-16,-11,0,-40,32,-4])]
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
theorem conclusion : AffineWireTree.Solves t12859 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12859

namespace W113Vega13.C00.N12861
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12861
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12861.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,84088,0x110210001111,[.raw 2 0x35f7f55 8 0x135020004013c02]⟩,⟨2,0x18e50,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013c02]⟩,⟨2,0x18e21,0x110101001112,[.raw 2 0x35ddf57 8 0x133020104013602]⟩,⟨2,0x1c0d2,0x1001010120001,[.raw 2 0x1f777fd 10 0x13602013e0203020106]⟩,⟨2,78040,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1360201390135012d06]⟩,⟨2,0x19450,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13c02012d020304]⟩,⟨2,89916,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13902012d02]⟩,⟨2,90318,0x1020110101100,[.raw 2 0x1fd775f 8 0x13b020138020104]⟩,⟨2,0x2aef2,0x110101010002,[.raw 2 0x35dddff 10 0x1380224040131020304]⟩,⟨2,42489,0x110101011002,[.raw 2 0x35ddd7f 10 0x1380224020306013102]⟩,⟨2,15548,0x110101011200,[.raw 2 0x35ddd7f 8 0x13e020304013102]⟩,⟨2,1452,0x121001010011,[.raw 2 0x377ddf5 8 0x138020104013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12861.length) := [(5926,0,0),(10213,0,1),(10223,0,2),(11079,0,3),(9956,0,4),(8773,0,5),(9525,0,6),(11779,0,7),(8389,0,8),(10779,0,9),(10661,0,10),(10228,0,11),(11314,0,12),(5263,1,1),(9798,1,2),(9611,1,3),(9896,1,4),(10181,1,5),(10670,1,6),(10002,1,7),(10317,1,8),(10372,1,9),(10722,1,10),(0xbd201,1,11),(10027,1,12),(0x8ac47,1,14),(0x173664,1,44),(0xcbf82,1,51),(0x21da3e,1,56),(0x75d8e,1,61),(4920,2,2),(9964,2,3),(9801,2,4),(10780,2,5),(10866,2,6),(10000,2,7),(11304,2,8),(9720,2,9),(10164,2,10),(9367,2,11),(9097,2,12),(5342,3,3),(10457,3,4),(10181,3,5),(9964,3,6),(11216,3,7),(10431,3,8),(9046,3,9),(9622,3,10),(9325,3,11),(10099,3,12),(0x182366,3,35),(5063,4,4),(11240,4,5),(9947,4,6),(10583,4,7),(11336,4,8),(9087,4,9),(9773,4,10),(9314,4,11),(9950,4,12),(5774,5,5),(9803,5,6),(9106,5,7),(11223,5,8),(9930,5,9),(9261,5,10),(10534,5,11),(9943,5,12),(5268,6,6),(9052,6,7),(9579,6,8),(11952,6,9),(10998,6,10),(11583,6,11),(10419,6,12),(6005,7,7),(8500,7,8),(10130,7,9),(10150,7,10),(10237,7,11),(11583,7,12),(5303,8,8),(11010,8,9),(9567,8,10),(11560,8,11),(10469,8,12),(4886,9,9),(10850,9,10),(9267,9,11),(8811,9,12),(5509,10,10),(10595,10,11),(10281,10,12),(4584,11,11),(9092,11,12),(0x5acf2,11,22),(0xdf21f,11,48),(0xb1422,11,61),(5123,12,12),(0x35b39,12,61),(54585,14,35),(0x232f6,17,35),(83666,18,34),(0x23887,18,46),(0x19fac,18,62),(59558,19,46),(0x1e6c5,19,62),(2917,20,39),(0x1d398,21,53),(5151,22,39),(10788,22,53),(0x4d3ca,25,56),(0x55ff7,26,35),(23000,26,49),(0x76d19,26,53),(0x20c9e,28,53),(73872,29,44),(79407,30,53),(0x63f45,31,53),(0x38fde,31,56),(53749,33,53),(71780,34,44),(0x33597,34,46),(60676,34,51),(0x148b84,34,57),(0x24f17,34,58),(0x865bc,34,60),(0x24974c,35,46),(0xb619b,35,47),(0x36afd8,35,49),(0x122cf4,35,53),(0x46a6b,35,55),(0x856ea,35,56),(0x310e95,35,58),(0x2a4c6,36,56),(0xb3e15,36,60),(0x40bf3,36,61),(52463,39,46),(37557,39,62),(72618,43,43),(0xb8b8a,43,49),(0x1932d,44,47),(56461,44,53),(47664,44,56),(0x286b5,45,61),(0xf2b21,46,47),(0x2838e,46,51),(93722,46,61),(0xb9fa2,48,53),(0x7719f,49,53),(0x4bcc8,49,56),(0x59589,50,56),(0x3c68a,50,61),(0x20c4b6,51,53),(0x12a2dd,51,56),(0xcae21,51,60),(0x4b66f,51,62),(52124,54,61),(0x81772,56,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(453,![13,-16,-35,-17,-40,24,6,4,26,-20,22,-17,-15]),(198,![30,7,-26,4,-2,-27,-12,40,-28,-13,15,0,36]),(64,![19,22,26,-40,-7,-23,39,0,-7,-23,-6,-2,-12]),(778,![13,-5,-24,-14,-18,6,27,15,31,-34,1,-40,-29]),(0x20c27,![4,-1,0,2,-1,-3,-1,4,-3,0,0,-2,1]),(225,![40,-13,3,23,-5,-25,-11,37,-28,-1,-4,-15,6]),(504,![40,34,12,-25,31,-18,-6,-18,4,-34,-16,17,-6]),(321,![15,19,2,-29,-33,-34,40,-11,-20,33,37,11,-12]),(1593,![7,-40,10,25,11,-27,18,-29,22,-4,4,8,-4])]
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
theorem conclusion : AffineWireTree.Solves t12861 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12861

namespace W113Vega13.C00.N12862
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12862
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12862.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x4695cea21bb6d652,0x110201010001,[.raw 2 0x35fddfd 12 0x13802240401390135013106]⟩,⟨2,0x47dc4344d04038be,0x110101010002,[.raw 2 0x35dddff 10 0x1380224040131020304]⟩,⟨2,0x3ca877e8c67f63cc,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2f0f375d73354444,0x110101011002,[.raw 2 0x35ddd7f 25 0x143e233d19332d2e052d0a2408210420021f061d3c15013102]⟩,⟨2,0x710902d6f64ec2a,0x1001010101112,[.raw 2 0x1f77757 10 0x1310203040138022404]⟩,⟨2,0x47797effe5ae62a8,0x1001010110002,[.raw 2 0x1f775ff 8 0x136020133020104]⟩,⟨2,0x24c498e9fd86a79e,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1f541efeca966994,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1360201390135012d06]⟩,⟨2,0x1331d29e538fb018,0x1020110101100,[.raw 2 0x1fd775f 8 0x13b020138020104]⟩,⟨2,0x8566a33cfd7bc7e,0x1001210101100,[.raw 2 0x1f7775f 10 0x13a0201380224020106]⟩,⟨2,0x16b57a6766eb512,0x11010200111,[.raw 2 0x3d77fd5 20 0x13c013801350131013002230c013e012e012c06]⟩,⟨2,0x100446e832ac645a,0x10110201110,[.raw 2 0x3dd7f57 20 0x13c01350130022308013e01380131012e012c0a]⟩,⟨2,0x7bf0b9cf276f678,0x110010201111,[.raw 2 0x35f7f55 29 0x143e143d0a3814351433192d3c2314220821021c061a0e104119013c02]⟩,⟨2,0x20bb99616fcac29e,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013c02]⟩,⟨2,0xd1f92f6a5ca04ba,0x110210001111,[.raw 2 0x35f7f55 23 0x53e0f3614350a3305310421021f021d02101913013c02]⟩,⟨2,0x2fcca92d2b66cc8c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13902012d02]⟩,⟨2,0xe398761602edb24,0x1010010201111,[.raw 2 0x1df7f55 20 0x1310130012e022308013e013c01380135012c0a]⟩,⟨2,0x3c8dd4589f97870,0x100120111100,[.raw 2 0x37df55f 10 0x1350134012c06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12862.length) := [(0x2fd17c050ff8764,1,19),(0xe9dfea7e3edfa13a,1,49),(0x6acb5fc1ace0cdc50,4,62),(0x15fd0f4943542977c,11,26),(0x177afe8b0701890c,12,26),(0x23afd10e14dbf0e4,13,62),(0x543a2dec3f5d7bbc,14,14),(0x78335f2cd7f4822e,15,62),(0x10935b3dd40ab674,16,53),(0xd38611833a04f20,17,17),(0x143fa823b6a10218,17,26),(0x544150f1ed4a39a2,17,44),(0x93dd5db98a15d480,17,46),(0x81083b31cf00d398,17,53),(0x3b47bfdf2f848d92,19,46),(0x962d65c802e5252e,19,56),(0x39b4b1e960820246,20,62),(0x86ac198f402f83e,21,53),(0x808bd54dd821595a,22,62),(0x2079b538f7d90ede,23,53),(0x8faea25d30419240,25,49),(0x5ed1e59d76f18d60,25,56),(0x22066f26315f8ed4,26,26),(0x10026abdb8407d748,26,44),(0x51043ed5992b4d48,26,62),(0x11adaeeb0be2348,29,29),(0x5a9e4e41b014bb60,29,36),(0x53b0de4bc0c9cb30,29,44),(0x1930e1680b77b91c,29,56),(0x2043f2f4091fc1b6,31,46),(0xcb38beb91a013042,31,53),(0x147b2ccdf4c7ee458,31,56),(0x4d464d6c23391faa,32,51),(0x5b64e0afb5f7e88,33,33),(0x12e0929098c2877dc,33,44),(0x1fc8625fb1837268,33,46),(0x11d912b09c1f2f60c,33,53),(0x3c95cacb59f39a8d4,34,44),(0x177f211258cb98952,34,61),(0x12c27380681b93d4,35,39),(0x3ab003531ebb8a7e4,35,58),(0x289f6236f6bf7f60e,35,59),(0x4d70de57911f6c9a4,36,36),(0x696ff7afed9582f92,36,43),(0x2158f1315913d469e,36,61),(0x2b96e32dc86b3fd,38,53),(0x18f0e980fd962221,39,53),(0x87d5525eddfe4b1,39,59),(0x25902a9ccde67937,39,60),(0xb1e7540b1a01e9c,39,61),(0xc5289d2b9287b80,42,53),(0x95cd7ee99ce753e3,43,43),(0x37e38a7ba0ac97cc,43,45),(0x3ab559514f5b5e20,43,61),(0x7c7bf0397d9c18fb,44,46),(0x209f18cf5df5c5b7,44,47),(0x25d3e109a45dfb5cd,44,60),(0x2bf4902fb0203ea0c,46,47),(0x24d8f97aa5069f25,46,48),(0x5baa0c91ebb983d8,46,49),(0xee6d1c4b51c105e2,46,51),(0xccccea5ff7de054f,46,62),(0x2eb12862a0c7424,48,51),(0x9597deaadc2c3e70,49,56),(0x795c899a324d340c,51,56),(0xe93766c6ec0baf00,51,59),(0x19948e8ac1be32149,51,61),(0x181f757c76da9a7d4,53,59),(0xc1ef02ad53cbb9a2,56,61),(0xae03ab1f75f23018,56,62),(0x5bc72c52cb6441b,59,61),(0x37202517b2216015,60,60),(0x1344ef2d53a8d2cec,60,61),(0x34241ef9a059d37b,61,61)]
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
theorem conclusion : AffineWireTree.Solves t12862 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12862

namespace W113Vega13.C00.N12865
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12865
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12865.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x720b7,0x110101011002,[.raw 2 0x35ddd7f 27 0xf3a05390a3605330a300f2e052b0a230420041d021c2317013102]⟩,⟨2,0x504ca,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x234eb,0x100120111100,[.raw 2 0x37df55f 10 0x1350134012c06012b02]⟩,⟨2,19363,0x1001010110002,[.raw 2 0x1f775ff 8 0x136020133020104]⟩,⟨2,39986,0x111021010001,[.raw 2 0x357ddfd 10 0x1370136012d06013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12865.length) := [(6043,0,0),(12096,0,1),(12370,0,2),(11699,0,3),(11799,0,4),(11866,0,5),(12149,0,6),(12253,0,7),(11727,0,8),(11970,0,9),(11760,0,10),(12014,0,11),(12101,0,12),(6093,1,1),(12447,1,2),(11664,1,3),(11713,1,4),(11795,1,5),(12191,1,6),(12316,1,7),(11765,1,8),(11998,1,9),(11754,1,10),(11994,1,11),(12120,1,12),(0x2cbfe,1,24),(0x7ccc2,1,54),(6272,2,2),(11355,2,3),(11652,2,4),(11558,2,5),(12321,2,6),(12330,2,7),(11688,2,8),(12064,2,9),(11610,2,10),(12022,2,11),(12046,2,12),(0x18c5a,2,39),(0x8e640,2,58),(6297,3,3),(12307,3,4),(12331,3,5),(11658,3,6),(11571,3,7),(12347,3,8),(11937,3,9),(12361,3,10),(11955,3,11),(11863,3,12),(0x9892e,3,29),(6106,4,4),(12248,4,5),(11822,4,6),(11729,4,7),(12162,4,8),(11937,4,9),(12203,4,10),(11995,4,11),(11899,4,12),(0x2bf684,4,34),(29482,4,39),(0xdeea7,4,49),(0x24c847,4,58),(6101,5,5),(11761,5,6),(11715,5,7),(12171,5,8),(11957,5,9),(12186,5,10),(11936,5,11),(11907,5,12),(6071,6,6),(12189,6,7),(11850,6,8),(12027,6,9),(11795,6,10),(11993,6,11),(12035,6,12),(6118,7,7),(11779,7,8),(12047,7,9),(11747,7,10),(11991,7,11),(12060,7,12),(6111,8,8),(11978,8,9),(12225,8,10),(12023,8,11),(11929,8,12),(6003,9,9),(11978,9,10),(12004,9,11),(12011,9,12),(33157,9,54),(6129,10,10),(11986,10,11),(11905,10,12),(39545,10,39),(0x23e05b,10,53),(0x11e89d,10,58),(5985,11,11),(11963,11,12),(6010,12,12),(0x6c596,12,54),(0x9e574,13,34),(0xa33c6,14,54),(0x3d7bb,17,29),(30381,18,29),(0x535b2,20,44),(0x63f4a,20,53),(46352,22,53),(8673,23,29),(81818,24,24),(0xef54a,24,34),(6067,24,39),(0x2f03e,24,44),(75520,24,49),(0x1d974,24,56),(0x1a4bc8,24,58),(0x308ee,25,29),(0x867fb,25,34),(0x4c459,26,34),(32887,29,30),(0x4e555,29,31),(11629,29,32),(3801,29,38),(0xaf268,29,44),(83929,29,51),(0x6955b,29,56),(0x128f24,29,58),(8098,32,39),(0xab53f,32,58),(0x10d259,34,44),(0xf4994,34,53),(0x19c56f,34,55),(0x2461a9,34,57),(0x1b4379,34,58),(0x1ddf41,35,36),(0x26644d,35,44),(0x1c0295,35,48),(0x18a716,35,49),(0xe09f4,35,51),(8257,35,58),(97030,36,43),(51692,39,46),(5343,39,48),(209,39,54),(35018,39,57),(4899,42,46),(0x10be94,43,43),(0xc0814,43,46),(0x18d18c,43,53),(0x20b6f5,43,54),(0x449de,44,44),(0x4b0f4,44,48),(0x6b575,44,49),(0x49ebf,44,51),(0x37a15,46,48),(0x1c9e15,46,49),(0x19465e,46,53),(0xc3d33,46,56),(0x3a4f74,46,58),(18590,47,54),(0x1234ed,48,53),(92473,49,54),(0x1604ce,49,57),(0x87183,51,53),(99587,53,54),(0x3454c,53,55),(0x20a1f,53,57),(0x1198cf,54,56),(0x4ea34,54,58),(0x2edd2f,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(59076,![1,-3,-1,-1,-3,2,2,1,2,-2,3,-4,-3]),(0x1c27c,![3,-1,0,-1,-4,1,2,-2,1,-3,4,-2,0]),(2280,![22,25,39,-40,-21,-25,21,25,-21,4,-25,2,6])]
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
theorem conclusion : AffineWireTree.Solves t12865 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12865

namespace W113Vega13.C00.N12868
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12868
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12868.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x21cd0,0x110101001112,[.raw 2 0x35ddf57 8 0x133020104013602]⟩,⟨2,0x24076,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x25234,0x110020000111,[.raw 2 0x35fffd5 25 0x13c020a380a370532052e052c052b0a230219041804171415]⟩,⟨2,0x42a79,0x110101011002,[.raw 2 0x35ddd7f 10 0x13b0136013306013102]⟩,⟨2,33737,0x120101011001,[.raw 2 0x37ddd7d 10 0x13b0136013306013a02]⟩,⟨2,50917,0x1001010120001,[.raw 2 0x1f777fd 8 0x13602013b020204]⟩,⟨2,37619,0x1001010100112,[.raw 2 0x1f777d7 10 0x13102013b0136013306]⟩,⟨2,47764,0x110120001110,[.raw 2 0x35dff57 8 0x135020136020604]⟩,⟨2,45788,0x110010000112,[.raw 2 0x35f7fd7 21 0x13c02053805370a330f2f052b0220061902111411]⟩,⟨2,73020,0x110010001112,[.raw 2 0x35f7f57 10 0x13902012f012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12868.length) := [(34736,0,0),(68910,0,1),(69452,0,2),(68834,0,3),(69185,0,4),(69441,0,5),(69819,0,6),(69087,0,7),(69225,0,8),(68843,0,9),(69368,0,10),(69499,0,11),(69362,0,12),(35153,1,1),(69459,1,2),(70093,1,3),(69551,1,4),(68958,1,5),(68459,1,6),(69366,1,7),(69039,1,8),(70277,1,9),(69058,1,10),(69303,1,11),(69715,1,12),(0x1559fe,1,46),(0x40a388,1,60),(34691,2,2),(69909,2,3),(69365,2,4),(69008,2,5),(68823,2,6),(68851,2,7),(68745,2,8),(70037,2,9),(69391,2,10),(70081,2,11),(69747,2,12),(0x7ba27,2,56),(34010,3,3),(69621,3,4),(69595,3,5),(70429,3,6),(69222,3,7),(69221,3,8),(68539,3,9),(68707,3,10),(68883,3,11),(69684,3,12),(0x16ed8c,3,34),(34517,4,4),(69280,4,5),(69334,4,6),(69058,4,7),(68534,4,8),(69918,4,9),(69611,4,10),(69814,4,11),(69799,4,12),(34648,5,5),(68918,5,6),(69639,5,7),(69674,5,8),(69308,5,9),(69404,5,10),(68996,5,11),(68899,5,12),(33999,6,6),(69540,6,7),(70006,6,8),(69632,6,9),(69503,6,10),(69408,6,11),(68711,6,12),(34974,7,7),(69428,7,8),(69244,7,9),(69590,7,10),(68470,7,11),(68788,7,12),(34282,8,8),(69634,8,9),(70253,8,10),(69426,8,11),(69139,8,12),(34370,9,9),(68375,9,10),(68880,9,11),(69717,9,12),(0x142370,9,60),(34424,10,10),(68629,10,11),(68861,10,12),(35087,11,11),(69909,11,12),(34905,12,12),(82398,12,60),(0x3b11b,14,60),(79300,17,29),(0x1ba60,17,34),(0x2361d,17,58),(45999,17,59),(0x191b1,18,29),(50888,18,46),(27207,18,47),(0x3f026,18,58),(32751,18,60),(0x71387,22,60),(0xc6248,24,59),(0x67e76,25,29),(25422,25,43),(0x1a830,25,58),(86046,26,60),(0x7086a,29,35),(20037,29,39),(0x7e6e0,29,44),(0x2b938,29,46),(0x774c3,29,51),(84787,29,56),(0x1a1a0,29,57),(0xae25a,29,59),(0x4dba3,29,60),(0x694d8,32,56),(22581,33,39),(0x3fc09,33,60),(0x14cc3b,34,51),(0xae571,34,57),(0x10b586,35,44),(0x1dcf1,35,46),(0x8ba38,35,56),(0x1d827b,36,43),(95043,36,50),(0x1408ab,36,51),(9875,39,43),(23507,39,47),(14076,39,48),(14568,39,51),(54015,39,58),(0xce849,43,43),(0x3cf62,43,44),(0x224b58,43,54),(0x7880e,43,56),(0x6a4dd,44,49),(0x8c6c5,44,58),(0x82712,46,47),(0x140cbc,46,50),(0xb576a,46,51),(0x1722a6,46,56),(0x48d9b,46,57),(0x7560d,46,59),(0x1e40b,47,50),(0x7ec7c,47,54),(0xb0a51,47,55),(0x8e874,47,59),(0xb1b88,48,55),(7381,48,60),(0x2b72d,49,54),(0x130e3b,50,58),(0xc4504,51,53),(0xfe2dc,51,55),(0xfd6ee,51,59),(0x29ba8,51,60),(0x95f1c,54,56),(11462,55,56),(0xf21c5,56,58),(28746,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(4004,![1,-3,-3,-1,-2,2,2,3,2,-2,2,-3,-4]),(650,![6,-34,-31,-8,-21,18,15,31,20,-21,25,-35,-40]),(743,![10,-15,-18,40,-10,-9,-32,2,-7,31,20,14,-7]),(75396,![3,1,-4,0,3,3,-2,0,-3,-2,-1,0,0]),(1096,![8,-6,9,10,23,-13,-33,5,40,-15,-27,-11,-9]),(1096,![25,-40,5,-10,0,-4,8,-26,3,-19,3,35,0])]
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
theorem conclusion : AffineWireTree.Solves t12868 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12868

namespace W113Vega13.C00.N12871
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12871
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12871.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xba23c17,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x12eb8b4e,0x110101011002,[.raw 2 0x35ddd7f 10 0x13b0136013306013102]⟩,⟨2,0x17d3149,0x1001010120001,[.raw 2 0x1f777fd 8 0x13602013b020204]⟩,⟨2,0xa290cd0,0x110010001112,[.raw 2 0x35f7f57 10 0x13902012f012c012b06]⟩,⟨2,0x81e3ba0,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13602013c0135012d06]⟩,⟨2,0x6334f6d,0x110010002111,[.raw 2 0x35f7fd5 6 0x13902013c02]⟩,⟨2,0x6a2112,0x1001010100112,[.raw 2 0x1f777d7 10 0x13102013b0136013306]⟩,⟨2,0x2ab1863,0x100120111100,[.raw 2 0x37df55f 10 0x1350134012c06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12871.length) := [(25105,0,0),(49722,0,1),(49679,0,2),(49616,0,3),(49894,0,4),(49256,0,5),(49655,0,6),(50280,0,7),(49691,0,8),(49502,0,9),(49115,0,10),(49597,0,11),(49810,0,12),(25334,1,1),(50313,1,2),(49532,1,3),(49516,1,4),(48948,1,5),(49907,1,6),(49616,1,7),(48217,1,8),(49686,1,9),(50083,1,10),(51175,1,11),(50508,1,12),(24770,2,2),(48709,2,3),(49154,2,4),(49776,2,5),(51020,2,6),(49272,2,7),(48526,2,8),(49536,2,9),(50511,2,10),(49912,2,11),(50791,2,12),(0x226d02a4,2,56),(25272,3,3),(50017,3,4),(49515,3,5),(49281,3,6),(49823,3,7),(50371,3,8),(49565,3,9),(50146,3,10),(49105,3,11),(49326,3,12),(0x1ab8ac83,3,54),(24764,4,4),(49557,4,5),(49943,4,6),(49735,4,7),(49613,4,8),(49276,4,9),(50175,4,10),(49433,4,11),(50119,4,12),(25216,5,5),(50279,5,6),(48612,5,7),(49083,5,8),(50091,5,9),(50268,5,10),(50397,5,11),(49989,5,12),(24482,6,6),(49527,6,7),(49662,6,8),(50333,6,9),(48748,6,10),(50310,6,11),(48889,6,12),(25400,7,7),(50353,7,8),(49783,7,9),(49184,7,10),(48921,7,11),(50055,7,12),(25285,8,8),(50607,8,9),(49984,8,10),(49106,8,11),(49301,8,12),(24311,9,9),(49809,9,10),(48529,9,11),(49785,9,12),(24698,10,10),(50366,10,11),(48610,10,12),(24783,11,11),(50301,11,12),(24454,12,12),(0x7512152,13,29),(0x2bdfc5d,14,29),(0x196233d,16,29),(0xb2dd62b,18,29),(0x3abc979,19,58),(0x3ae4bf2,24,56),(0x93996a2,24,59),(0xf7bca91,25,29),(0x9086377,25,54),(0xa5b9ab2,25,58),(0x5a1584,26,29),(0x977b95d,29,36),(0x1baa9eb5,29,44),(0x3c9548d,29,46),(0x127adcaa,29,49),(0x450d84d,29,54),(0x13f0a4ce,29,56),(0x275b34,29,57),(0x1450966a,33,34),(0x1064b61a,33,53),(0xd25c5c2,33,62),(0x56843dda,34,51),(0x2ab0b749,34,55),(0x33329c8f,34,59),(0x1770254a,35,44),(0x124f57c8,35,46),(0x25acccd0,35,53),(0x1d2b954f,35,54),(0x589c57cd,36,43),(0x52740244,36,59),(0x2e7010,39,46),(0x1d01dbe,43,44),(0x1fdfc912,43,54),(0x77645,43,58),(0x270569e7,43,62),(0x17552d20,44,47),(0x2616ee4,44,48),(0x3dd001c0,44,49),(0x476bee8,44,56),(0x24798495,44,60),(0x6cd53e3,45,49),(0x67edeac9,46,47),(0x333f9046,46,49),(0x34991540,46,50),(0x45f6c990,46,56),(0x30089c7f,46,57),(0x1c9a9f65,46,60),(0x121c61ee,46,62),(0x13d42709,47,53),(0x1c3c2731,47,54),(0x29aa7424,47,62),(0x1bf92b1d,48,56),(0x4d485c21,48,62),(0x2fee1a5f,49,54),(0x9d798dd2,49,57),(0x2191d3a9,49,58),(0x6e184556,50,58),(0x7bc5faa5,51,53),(0x664bbfbe,51,59),(0x163675f1,51,62),(0x4b280c7b,53,59),(0x597ea2f3,53,60),(0x77d0d799,54,56),(0x964358c,54,60),(0x9be43d3e,56,58),(0x100d3805,57,58),(0x190998fe,58,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1340e1c,![0,2,2,1,2,-2,-1,-1,-2,2,-3,4,3]),(0x768d7,![9,35,10,1,21,15,-40,5,15,-7,-22,-15,-32]),(0x92419,![8,11,4,-40,-19,18,31,-3,-4,-39,10,-11,10]),(0x412ec,![19,28,28,-7,-2,-26,-9,-12,-14,11,-2,17,40]),(0x761f3,![40,2,-20,6,8,-14,-15,23,1,-20,-10,-17,2]),(0x4b46d,![6,-19,-36,-24,6,-4,22,6,-21,40,2,-8,22]),(0x34304,![3,31,23,-12,3,6,-5,-16,-40,-3,2,33,15]),(0xea84b,![14,12,-14,37,30,-17,-40,10,-7,3,-6,6,-8]),(0x3da2f87,![3,2,-1,-2,-1,-4,1,4,-1,0,-1,-2,4]),(0x32c4a,![27,22,-9,-20,-12,-40,10,39,-7,3,-9,-22,37]),(0xa73b5,![11,17,40,-26,-12,-2,24,-17,-19,-5,-8,19,22]),(0x3980c,![14,14,-24,-11,-17,-10,25,12,11,-29,16,-40,28]),(0x44a49,![36,4,-13,5,-7,-24,-22,28,-40,17,12,12,11]),(0x16f688,![2,-40,-18,-23,3,18,23,0,-14,29,-12,-8,12])]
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
theorem conclusion : AffineWireTree.Solves t12871 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12871

namespace W113Vega13.C00.N12873
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12873
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12873.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2a6e4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,325,0x110101001112,[.raw 2 0x35ddf57 10 0x13e0133013206013602]⟩,⟨2,85501,0x1001120111000,[.raw 2 0x1f5f57f 10 0x13c0136013506012d02]⟩,⟨2,9219,0x120010001111,[.raw 2 0x37f7f55 25 0x139020f3f0a3e05360533052e0f2c0a2b061d021802150f15]⟩,⟨2,76163,0x110010002111,[.raw 2 0x35f7fd5 6 0x13902013c02]⟩,⟨2,0x1ac86,0x110010001112,[.raw 2 0x35f7f57 10 0x13902012f012c012b06]⟩,⟨2,0x1dee5,0x110101011002,[.raw 2 0x35ddd7f 10 0x13b0136013306013102]⟩,⟨2,66602,0x100120111100,[.raw 2 0x37df55f 10 0x1350134012c06012b02]⟩,⟨2,0x28aed,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13602013c0135012d06]⟩,⟨2,9448,0x1001010110002,[.raw 2 0x1f775ff 10 0x13602013e0133013206]⟩,⟨2,58418,0x1001010120001,[.raw 2 0x1f777fd 10 0x13602013e0137012d06]⟩,⟨2,75106,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013c02]⟩,⟨2,46483,0x1020010101110,[.raw 2 0x1ff7757 31 0x13f013e012d060a3f05372d362d33052e052d0a2c0126241d0418020e5a17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12873.length) := [(6257,0,0),(12095,0,1),(12331,0,2),(12526,0,3),(12275,0,4),(12231,0,5),(12636,0,6),(12417,0,7),(12355,0,8),(12301,0,9),(12399,0,10),(12499,0,11),(12533,0,12),(5561,1,1),(12918,1,2),(12321,1,3),(11650,1,4),(12868,1,5),(12825,1,6),(12276,1,7),(12416,1,8),(12622,1,9),(12608,1,10),(13140,1,11),(11208,1,12),(6117,2,2),(12239,2,3),(12556,2,4),(12485,2,5),(12276,2,6),(12392,2,7),(12336,2,8),(12252,2,9),(12404,2,10),(12056,2,11),(12610,2,12),(6155,3,3),(12167,3,4),(12238,3,5),(12851,3,6),(12495,3,7),(12159,3,8),(12085,3,9),(12533,3,10),(12467,3,11),(12611,3,12),(5321,3,53),(0xbdec6,3,54),(0x184d9c,3,63),(5806,4,4),(12519,4,5),(13296,4,6),(12388,4,7),(12028,4,8),(12044,4,9),(12824,4,10),(13038,4,11),(12078,4,12),(6288,5,5),(12152,5,6),(12261,5,7),(12385,5,8),(12499,5,9),(12408,5,10),(12266,5,11),(12351,5,12),(5616,6,6),(12478,6,7),(13010,6,8),(12944,6,9),(11767,6,10),(11751,6,11),(12478,6,12),(6168,7,7),(12322,7,8),(12404,7,9),(12362,7,10),(12560,7,11),(12554,7,12),(5948,8,8),(12034,8,9),(12676,8,10),(12704,8,11),(12794,8,12),(5936,9,9),(12722,9,10),(12360,9,11),(12614,9,12),(0x20238,9,44),(6049,10,10),(12102,10,11),(12324,10,12),(5818,11,11),(12692,11,12),(0x207fb2,11,62),(5710,12,12),(0x26db0,14,57),(0x38cbd,15,57),(53416,18,29),(0x2bc60,18,57),(0x20e1f,18,62),(0x2fa39,22,57),(0x7ed25,24,34),(0x4ab0a,24,49),(46533,24,56),(0x6df47,24,63),(0x485bf,25,46),(0x48c6f,25,54),(0x2d79f,25,58),(0x6b0c2,25,63),(3885,26,57),(83478,29,36),(0x73450,29,44),(0x8859b,29,46),(0x95115,29,50),(0x81301,29,52),(74095,29,53),(0x31db6,29,54),(0x3b53e,29,55),(0x652ab,29,56),(89187,29,59),(35004,31,63),(73279,35,44),(0xe000d,35,53),(0xb8c7b,35,58),(0x16e28b,36,43),(0x367fe,36,48),(0x97573,36,63),(46151,43,43),(0x12d81e,43,49),(0x33362,44,44),(0xcec36,44,47),(0x47794,44,51),(0x74a32,44,55),(0x64777,44,60),(0x124473,44,62),(0x8e830,44,63),(0x128cdc,45,49),(0x6d6ce,46,47),(0xef6ca,46,49),(0x926e3,46,56),(26861,46,57),(0x15f920,46,63),(0xa8de7,47,54),(0x1ebd9,47,57),(0x9c780,48,53),(0x6e247,48,54),(0x31207,48,63),(0xe71f4,50,58),(0x118505,51,53),(0x205ac5,51,59),(0xbbb2d,51,63),(0x26bf6,52,63),(0x8d8fe,53,60),(0x6d5b6,53,62),(0x70483,54,59),(0xb1629,54,62),(0x367a8,55,62),(0xf8574,56,58),(73738,57,57),(0x11911e,59,62),(0x78ddf,59,63),(0x42735,63,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(74493,![0,0,2,1,1,-1,-1,-3,-2,3,-1,4,3]),(217,![5,-2,-19,-12,-6,8,8,25,18,-32,6,-40,-31]),(227,![3,-34,14,15,7,3,-27,3,27,29,-16,4,-40]),(1131,![31,-31,-20,26,4,-40,14,15,8,-9,-10,1,24]),(30075,![1,4,-1,1,4,-1,-4,0,2,1,-2,-3,2]),(861,![6,40,-11,9,36,-8,-39,2,15,10,-18,-32,20])]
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
theorem conclusion : AffineWireTree.Solves t12873 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12873

namespace W113Vega13.C00.N12875
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12875
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12875.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x5ba24c9d2e4a2e9e4430,0x110010001112,[.raw 2 0x35f7f57 10 0x13902012f012c012b06]⟩,⟨2,0x32eeb8b01f3cd962c444,0x110010002111,[.raw 2 0x35f7fd5 6 0x13902013c02]⟩,⟨2,0xa165673676fcb6a787f6,0x1000120111100,[.raw 2 0x1fdf55f 29 0x14400f3f053b053905380a34052e052c1e2404190e18020f3219013202]⟩,⟨2,0x79ca56b01aee01530416,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013c02]⟩,⟨2,0x64297b4351561b270cbe,0x110101001112,[.raw 2 0x35ddf57 10 0x13b0133013106013602]⟩,⟨2,0x26f4a60452d5acc6836,0x120010001111,[.raw 2 0x37f7f55 31 0x1390250400a3e373c0a3a14360f2e1e2c0f2b012a2a1d021906180215501b]⟩,⟨2,0xb82003a7229c3011aee,0x111021000011,[.raw 2 0x357dff5 29 0x1320214400f3f053b053905380a34052e052c1e2404190e18020f3219]⟩,⟨2,0x1cd447b25a604c58f196,0x110101011002,[.raw 2 0x35ddd7f 10 0x13b0136013306013102]⟩,⟨2,0x2df91eda4d7f72060c10,0x110101011200,[.raw 2 0x35ddd7f 10 0x140013f013706013102]⟩,⟨2,0xe310832162db84e7770,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x127c6822e908d77516f0,0x1011010201011,[.raw 2 0x1d77f75 23 0x140013b013a013901380232032f012b02230313012c02]⟩,⟨2,0x437bb4ac957ddfb64dfa,0x1021011000011,[.raw 2 0x1f75ff5 29 0x12b021440053e14390537052f052e0f2c1e2204200a1d041802112319]⟩,⟨2,0x81e8a1206c5beb74348,0x110210001110,[.raw 2 0x35f7f57 10 0x13502012f012c012b06]⟩,⟨2,0x815331925a0b7b07007e,0x110120001110,[.raw 2 0x35dff57 29 0x135020a40053732362d330a32052e0a2c052b01262419041802115f19]⟩,⟨2,0x6af0d3116ccc72961004,0x121101010001,[.raw 2 0x375ddfd 48 0x3240643702933601e133192e322c012a042601b41d0a1b0a180a0e03f4190240013e013b013a01390138012b02230411]⟩,⟨2,0x124d1507c6e5e8c1b1ba,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1360201380137012d06]⟩,⟨2,0x6c79f825581729ad9b3a,0x1001010120001,[.raw 2 0x1f777fd 8 0x13602013b020204]⟩,⟨2,0x1f7bf0b43f6c80bb518e,0x1001010110002,[.raw 2 0x1f775ff 10 0x13602013b0133013106]⟩,⟨2,0x46d6b1a4d76e9275cab8,0x1001010100112,[.raw 2 0x1f777d7 10 0x13102013b0136013306]⟩,⟨2,0x7e405136ebe547c411d6,0x1020010101100,[.raw 2 0x1ff775f 22 0x14002012a01290128012701261421461d141a01af11]⟩,⟨2,0x5f96e1d1b00411c07d2,0x1010010201100,[.raw 2 0x1df7f5f 21 0x140020a380a32052f0a2c0a23061d021a02120f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12875.length) := [(0x14cac063307f459019c0c,11,17),(0x228037706c88441a511ec,11,62),(0xc78a9dbb47757bae0a18,13,62),(0x5b4b95cff77a0a73c12c,14,14),(0x22e82c1f2975c0a7ee2ac,14,35),(0x7bdccab8d83306206c2,14,39),(0x1e1f3437ee3505840c2d2,14,57),(0x19c603cff30cc34138b46,14,62),(0xd5b6b17c5da1db5aa5ce,15,57),(0x2f9980c49539db2d1cbc,15,62),(0x74f63d52aff9215cdb5c,16,57),(0xfdbb63d23dd5368bd844,16,62),(0xdb7b2f753bc8ba174566,16,64),(0x5382356ff099b6eab652,17,62),(0x13ee021cf34a8bf26aaea,18,55),(0xdc482281a7103de644e4,19,57),(0x6b2b8e879dede9b9b8e8,22,53),(0x150a84f97d13e28f8977e,22,57),(0x25d5dba8ae2c94b99bea8,23,64),(0x5dc02fadadb79d602adc,24,29),(0x1e52195518a8c65c58922,24,48),(0x1eede03045e050fdfcda,24,56),(0x106c5745785fa2f8eafd4,25,29),(0x2720c3c4b2c6b052abda,25,43),(0x2443f5e1292170d5be81e,25,54),(0x849a5a2a3cdfb7210f44,25,64),(0xb04f2b0e6e41dc85cfa8,26,34),(0xaaf5f8f5c298568b4778,29,31),(0xe3c2571e196a992b69f0,29,44),(0x105625f72fa787094a84a,29,53),(0x10fa417393e86909a5c7c,29,55),(0x3668bfbaad832bb9fa58,29,59),(0xb6723d712febc5f90fd4,29,63),(0x17951bb228e40c620dcbe,30,64),(0x381d475432b077dbf740,32,53),(0x2ffb1f354135d50d4a6e,32,59),(0x33045aee36432e93111a,33,44),(0x26570ffa89071f9a3fa8,33,46),(0x6d90d5bc77d05d5f9598,33,53),(0x626a099a14705a3de09c,33,57),(0x11b6bfb0aad24f9aea2,35,39),(0x43fa854b2814e0c57,39,39),(0x30656936cafed4febde2,39,44),(0x27541fff96c0bb8bfcf1,39,49),(0xef40394de338d4f480b,39,55),(0x1753953b993554fa876a,39,58),(0x133c4f884c9d17fe08df,41,64),(0x46f562a27c628a15748,42,59),(0x1e362867f7d4f7c16a7a6,43,43),(0x3077b6c3bc041eb2d6642,43,50),(0x7caa3052acdd18b3ecae,44,48),(0x25f87e7af71e4b5a1be77,44,61),(0x31d2e6804ca25a076548f,44,62),(0x6531772a15e00fd8c53d,44,63),(0x398fd4cbe525064e6194,46,46),(0x270a3d058ae205ed2ac82,46,47),(0x2340efb3ba511955bde35,46,51),(0x1df0a6853cccc37dd7639,46,62),(0x2dbbb019e2929fbc21,47,52),(0xec9859b7df90c10d36d0,47,55),(0x2adc6d59515d866bffcd,47,57),(0x654387c46f44eb89d3e0,47,59),(0x258808b8f412863a3bac,48,48),(0x25938fa9a635cc001325f,48,53),(0x2f5c3fc0d1d329e17ea5e,50,51),(0x3f371e4998d7b69b8872f,51,53),(0xdd807c7211271cb8e79,51,59),(0x185e25c2441549602ae2a,55,55),(0x74740171ffbde2da7f9,56,64),(0xd0ab26b4874bd5276df7,57,57),(0x2ca8418d209ed4bc0e08,59,64)]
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
theorem conclusion : AffineWireTree.Solves t12875 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12875

namespace W113Vega13.C00.N12877
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12877
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12877.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3088d17,0x110010002111,[.raw 2 0x35f7fd5 6 0x13902013c02]⟩,⟨2,0xdbb07bb,0x110101011002,[.raw 2 0x35ddd7f 10 0x13b0136013306013102]⟩,⟨2,0xb24e55f,0x110010001112,[.raw 2 0x35f7f57 10 0x13902012f012c012b06]⟩,⟨2,0x2f9c354,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13602013c0135012d06]⟩,⟨2,0x7459b23,0x1001010120001,[.raw 2 0x1f777fd 10 0x13602013e0137012d06]⟩,⟨2,0x426e68c,0x1001010100112,[.raw 2 0x1f777d7 10 0x13102013b0136013306]⟩,⟨2,0xb0af6ef,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013c0139012c06]⟩,⟨2,0x265bf0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13c02012d02]⟩,⟨2,0x8772ee,0x1001120111000,[.raw 2 0x1f5f57f 10 0x13c0136013506012d02]⟩,⟨2,0x633918,0x1000100111102,[.raw 2 0x1fdf55f 10 0x13e0136013306013202]⟩,⟨2,0x5300be8,0x100120111100,[.raw 2 0x37df55f 10 0x1350134012c06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12877.length) := [(0x5cb29,0,0),(0xb9912,0,1),(0xb96e5,0,2),(0xb8cb7,0,3),(0xb96c2,0,4),(0xb99af,0,5),(0xb9d9d,0,6),(0xb9481,0,7),(0xb99b2,0,8),(0xb96ea,0,9),(0xb9458,0,10),(0xb943c,0,11),(0xb943c,0,12),(0x5ce30,1,1),(0xb9ccb,1,2),(0xb8d9f,1,3),(0xb8ea6,1,4),(0xb97c5,1,5),(0xb9ebb,1,6),(0xb947b,1,7),(0xb9472,1,8),(0xb95b4,1,9),(0xb9828,1,10),(0xb9616,1,11),(0xb9870,1,12),(0x5ced9,2,2),(0xb9316,2,3),(0xb8fff,2,4),(0xb97af,2,5),(0xb9acc,2,6),(0xb9316,2,7),(0xb8fa3,2,8),(0xb98be,2,9),(0xb96f7,2,10),(0xb9961,2,11),(0xb9f49,2,12),(0x5d054,3,3),(0xb9e31,3,4),(0xb9913,3,5),(0xb9254,3,6),(0xb97ae,3,7),(0xb9c2b,3,8),(0xb9b5e,3,9),(0xb92d9,3,10),(0xb9627,3,11),(0xb9879,3,12),(0x8d3a039b,3,53),(0x5d1e8,4,4),(0xb9ab8,4,5),(0xb90d0,4,6),(0xb91d5,4,7),(0xb9b3c,4,8),(0xb9846,4,9),(0xb94bc,4,10),(0xb981e,4,11),(0xb8e0a,4,12),(0x5cc05,5,5),(0xb949e,5,6),(0xb9135,5,7),(0xb9418,5,8),(0xb9655,5,9),(0xb96cb,5,10),(0xb9bb7,5,11),(0xb939c,5,12),(0x5c88f,6,6),(0xba03e,6,7),(0xb9014,6,8),(0xb927c,6,9),(0xb9805,6,10),(0xb9513,6,11),(0xb99b5,6,12),(0x5cb7f,7,7),(0xb9c09,7,8),(0xb96c0,7,9),(0xb9c09,7,10),(0xb959b,7,11),(0xb97f5,7,12),(0x5cbe0,8,8),(0xb9604,8,9),(0xb989c,8,10),(0xb950a,8,11),(0xb9630,8,12),(0x5cc82,9,9),(0xb9574,9,10),(0xb98fc,9,11),(0xb96dd,9,12),(0x5cae5,10,10),(0xb9372,10,11),(0xb9840,10,12),(0x5cb13,11,11),(0xb98f2,11,12),(0x5cd53,12,12),(0x239c5325,24,34),(0xee142cb,24,50),(0x18ade68b,25,53),(0x11efef,29,34),(0x3fdc46a1,29,35),(0x19c61fa3,29,36),(0x762ad31,29,44),(0x1d973460,29,50),(0xc565fa1,29,51),(0x16074c39,29,54),(0x260d621c,29,56),(0x4784585,29,64),(0x13511877,29,65),(0x412de46,33,65),(0x14bce568,34,44),(0x3543bb47,34,46),(0x9788a2fa,34,55),(0x48e01be,34,62),(0x2f14c554,34,63),(0x214c1c57,35,51),(0xc52d919,35,53),(0x36a6764b,35,54),(0x3435a72d,35,58),(0x3c0e0cc,35,65),(0xb433f6,39,46),(0x2a9c2629,43,51),(0xa9b90cf1,43,54),(0x90e7fd3,43,57),(0x28b3d9cd,43,65),(0x4555f254,44,47),(0x198f5de0,44,49),(0xcd3e1ee,44,58),(0x420b9fcd,46,47),(0x224af423,46,49),(0x17b297bd,46,50),(0x2d215132,46,56),(0x125a8a19,46,64),(0x3e677de,47,53),(0x1d69ea49,47,54),(0x831fd20,47,57),(0x1fdcb08a,48,50),(0x704e5e3,48,53),(0x4af1a68,48,57),(0xdb16709,48,65),(0x3c5fedeb,49,54),(0x3a002b69,49,57),(0x211f2ee2,50,51),(0x8226ed9e,50,58),(0x583f8a9,50,62),(0x933569d7,51,53),(0x9cd2f5a,51,55),(0x1c8b60a7,51,57),(0x41b1a9a,51,58),(0x35fb73e8,51,59),(0x6126f21,53,60),(0x5f91f729,53,62),(0x7d6216f4,54,56),(0x13cf6c16,54,57),(0x2c3e08db,54,64),(0x377bc4f,54,65),(0x37683ea4,55,65),(0x984d54f0,56,58),(0x1da3bf2a,57,58),(0xfa0271d,57,65),(0x2d1ab76,58,64),(0x2cc389c7,63,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2331f,![13,11,18,-21,1,27,-40,33,-22,-5,-19,-20,-2]),(0x1411e6,![12,28,31,-40,-29,9,21,-15,-12,-2,0,-4,11]),(0x4278f,![15,7,-18,-7,-26,-37,5,40,18,6,15,-26,9]),(0x69003,![9,31,-2,-5,17,-6,-40,22,-29,7,-23,11,23]),(0x8e029,![10,19,-21,-40,-35,-10,38,25,5,-27,29,-32,10]),(0xd7808,![27,7,-19,26,-7,-40,-14,7,-8,6,16,16,23]),(0xc5eab,![18,-24,-38,10,28,-2,0,-9,29,-17,17,-9,-40]),(0x1c464,![40,25,-1,-32,15,7,-17,0,-25,0,-14,7,-19]),(0x515c9,![25,8,-33,-2,-30,-20,19,14,-14,-10,40,-22,36]),(0x77891,![32,-2,3,40,2,-28,-36,11,3,-19,19,16,-31]),(0x8da1d,![4,35,40,-30,2,38,-15,-25,-37,-11,-23,17,12]),(45710,![9,12,7,-12,-40,-16,27,12,-13,-11,22,-5,23]),(0x687f7,![40,8,-10,19,6,-22,-24,0,-24,1,11,23,-1])]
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
theorem conclusion : AffineWireTree.Solves t12877 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12877

namespace W113Vega13.C00.N12878
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12878
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12878.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1b898,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013c0139012c06]⟩,⟨2,0x2891e,0x110010001112,[.raw 2 0x35f7f57 10 0x13902012f012c012b06]⟩,⟨2,0x188bd,0x110010002111,[.raw 2 0x35f7fd5 6 0x13902013c02]⟩,⟨2,1990,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013c02]⟩,⟨2,6962,0x111021000011,[.raw 2 0x357dff5 27 0x132020541053e0539053805360a2e052d052c0a24021908181917]⟩,⟨2,0x28155,0x1000120111100,[.raw 2 0x1fdf55f 27 0x541053e0539053805360a2e052d052c0a24021908181917013202]⟩,⟨2,0x35945,0x110101011002,[.raw 2 0x35ddd7f 10 0x13b0136013306013102]⟩,⟨2,0x21cec,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13602013c0135012d06]⟩,⟨2,33780,0x100120111100,[.raw 2 0x37df55f 10 0x1350134012c06012b02]⟩,⟨2,55643,0x1010010101102,[.raw 2 0x1df775f 8 0x141020c04014002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12878.length) := [(8374,0,0),(15365,0,1),(14816,0,2),(16464,0,3),(16053,0,4),(14941,0,5),(15571,0,6),(15929,0,7),(15773,0,8),(16016,0,9),(16758,0,10),(16376,0,11),(14886,0,12),(8338,1,1),(16549,1,2),(15595,1,3),(15530,1,4),(15608,1,5),(15606,1,6),(16612,1,7),(16154,1,8),(15697,1,9),(15431,1,10),(15099,1,11),(16069,1,12),(8337,2,2),(15356,2,3),(15499,2,4),(16452,2,5),(15578,2,6),(17061,2,7),(15836,2,8),(16225,2,9),(15042,2,10),(14266,2,11),(16224,2,12),(7146,3,3),(15893,3,4),(17122,3,5),(16522,3,6),(15759,3,7),(15204,3,8),(15491,3,9),(15414,3,10),(15220,3,11),(16522,3,12),(0x17b3e3,3,46),(8247,4,4),(15542,4,5),(16544,4,6),(14398,4,7),(16694,4,8),(14713,4,9),(15959,4,10),(16891,4,11),(15701,4,12),(7497,5,5),(16143,5,6),(15168,5,7),(17046,5,8),(15203,5,9),(16526,5,10),(16846,5,11),(15023,5,12),(7579,6,6),(15760,6,7),(15484,6,8),(16695,6,9),(15390,6,10),(15706,6,11),(16021,6,12),(8090,7,7),(15405,7,8),(16108,7,9),(16331,7,10),(16543,7,11),(16243,7,12),(7536,8,8),(16426,8,9),(14385,8,10),(15423,8,11),(17360,8,12),(7397,9,9),(16952,9,10),(16032,9,11),(14919,9,12),(0xfbee8,9,46),(7908,10,10),(15470,10,11),(16152,10,12),(7134,11,11),(15490,11,12),(7428,12,12),(0xa976b,12,57),(0x3589a,14,43),(0x1edf2,18,58),(31148,18,65),(75755,20,46),(149,22,46),(59164,24,53),(73417,25,34),(82115,29,36),(1268,29,39),(0x3dd73,29,44),(0x37780,29,50),(0x4e4be,29,56),(0x3c0ff,34,35),(0x2028e7,34,55),(0x97de5,34,57),(0xeb588,34,59),(0x1dced1,34,63),(30583,35,36),(0x19be2,35,44),(0x712fe,35,46),(0x913b8,35,51),(0x201ee,35,54),(0x1b2366,35,58),(0x61df4,35,62),(0xe18a4,36,43),(0x9d8d8,36,59),(2334,39,57),(12027,39,58),(23615,39,63),(32517,39,65),(38539,43,44),(88821,43,50),(0xcc715,43,54),(0xb26dc,44,47),(0x38204,44,49),(0x3564e,44,56),(0x4765b,44,60),(0xbff54,44,62),(71981,44,65),(0x5e5eb,46,47),(0x82f03,46,56),(0xe8fab,46,60),(0x1fbbd,46,62),(0x79adc,46,64),(0x49402,46,65),(0x15a430,47,54),(0x6c91b,47,55),(0x7bffb,47,59),(0x60618,47,65),(0xe7fc6,50,58),(0x19f7cc,51,53),(0xef592,51,59),(0x8028d,51,65),(0x26a38,53,55),(0x20a0b7,53,60),(0x15f7a1,53,62),(0x92f9e,53,65),(0x892d5,54,56),(0x47a50,54,59),(97188,54,60),(0x19b6fe,54,62),(0xfb1a7,54,65),(0xb2d6a,55,56),(0x3a6a6,55,65),(0x5e17e,56,57),(0x21aab0,56,58),(0x4ea09,56,62),(0xce02c,56,65),(0x12dc22,57,57),(0x97c8e,57,58),(0x3dd9c,57,62),(54781,65,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1231,![6,9,19,8,-7,-3,-8,-27,-21,18,-5,40,30]),(1010,![17,1,6,-40,-18,11,30,-10,-2,-29,5,5,10]),(1030,![32,40,-20,-8,19,-38,-22,11,12,-22,-13,1,18]),(326,![28,-30,-40,7,21,3,4,-21,-8,-2,15,19,-13]),(818,![12,-1,-19,-27,19,40,-12,12,-36,28,-30,-31,29]),(643,![31,1,-1,-7,-40,-19,-9,37,-34,24,34,-1,-15])]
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
theorem conclusion : AffineWireTree.Solves t12878 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12878

namespace W113Vega13.C00.N12879
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12879
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12879.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x696e4840bb38d54a82d7a8,0x1001010120001,[.raw 2 0x1f777fd 8 0x13602013b020204]⟩,⟨2,0x115a7a5b7cf95b40d84472c,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1360201380137012d06]⟩,⟨2,0x5ca4248916fa57dcc45d38,0x110101011002,[.raw 2 0x35ddd7f 10 0x13b0136013306013102]⟩,⟨2,0x23dc12f71d53ae190b1ad0,0x1001010110002,[.raw 2 0x1f775ff 8 0x136020133020104]⟩,⟨2,0x47434741a946404c6b6702,0x1001010100112,[.raw 2 0x1f777d7 10 0x13102013b0136013306]⟩,⟨2,0x3444deb2c1e01acd2a99ba,0x2110010000111,[.raw 2 0x35f7fd5 12 0x13d013a0139022408013c02]⟩,⟨2,0xf536a8f044095e4147d1a0,0x1101001020001,[.raw 2 0x177dffd 31 0x13d02193b143a0a360f352330052c14220e20021d041a0c190618020f321b]⟩,⟨2,0x3c3f40f73a372ef599fefc,0x1011010000211,[.raw 2 0x1d77ff5 14 0x13d013a013006013c0139012c06]⟩,⟨2,0x68ff07972121eb02efa61a,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013c0139012c06]⟩,⟨2,0x7471529e3d4cb120dc302,0x210010001111,[.raw 2 0x3df7f55 31 0x1390201fa3d7d3c4b3864364b2e01c82c04290b2701fa223c1d141803c217]⟩,⟨2,0xb7cb35100e7ac273ea228,0x110021000111,[.raw 2 0x35fdfd5 10 0x12d0201380137013606]⟩,⟨2,0x13eb53b12c59f92269d14,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013c02]⟩,⟨2,0x4bd3e3b681af429fdab9aa,0x120101011010,[.raw 2 0x37ddd77 10 0x13b02013a0136013306]⟩,⟨2,0x266e550a5e1fa59c2c4c0c,0x110101021010,[.raw 2 0x35ddf77 8 0x13b020136020204]⟩,⟨2,0x74617cfbfa825c0d777768,0x110101011020,[.raw 2 0x35ddd7f 6 0x13b02013102]⟩,⟨2,0x3f2e47307c5b1dd5bff4a,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12b020f3d053b053a05350a301e22082002181411]⟩,⟨2,0x6b9cbf00688e29a38c4650,0x2011010000111,[.raw 2 0x3d77fd5 18 0x13d013a013006013d01380137022402230a]⟩,⟨2,0x7b086d58ec654dd4e30316,0x2100100111100,[.raw 2 0x37df55f 23 0x233d053b053a143805350a301e22082002181413012b02]⟩,⟨2,0x3ad2933c93c71bc91374e4,0x110121001110,[.raw 2 0x35ddf57 10 0x1380137012d06013602]⟩,⟨2,0xcd2dbd819b048c6e5aecc,0x100102111100,[.raw 2 0x37df55f 10 0x13c0139012c06012b02]⟩,⟨2,0x360b96953d49b0621534a8,0x1000210101110,[.raw 2 0x1ff7757 27 0x13802053d0a3a14373736053532330a2c052b01260a24201d5f17]⟩,⟨2,0x2c621a43072774d376ef3a,0x210110001110,[.raw 2 0x3dd7f57 27 0x1350205d53d01af360b2a04290784236e20281a46136e12099713]⟩,⟨2,0x2ff1e16b27231f6ff68694,0x110210001110,[.raw 2 0x35f7f57 10 0x13502012f012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12879.length) := [(0x1457d53dc4ac967408f7938,13,48),(0x5ce30059a1420d37c0d57a,13,57),(0x4e3dfc7b98a1cec1f6af44,13,61),(0xe448680b6247c32e21ad5e,14,48),(0x117f10788397cfc5b3f378c,15,34),(0x1d9948cf24dc03d38158e62,15,56),(0x1083c95e01e6b48c4b3e17c,15,61),(0x1ea6da6222e802778067fbe,16,57),(0xaad9545d41683cd6984004,18,24),(0x13a0b8687bef0910fdcb870,18,53),(0xa14cdae74c8cddd449e9ea,18,61),(0xb056b8a02fff9387139156,19,44),(0x1301dc323cf2942f891bbda,19,59),(0x136ce41034eec7dadc63328,19,61),(0x158fb8c3506922f837e4db8,20,56),(0x614da708592d41d2ad9bea,22,53),(0x1fcbc6fbc1725e7136a630,22,56),(0x1225048680978bb0a6184a4,22,58),(0x17142799db6a823978e7a2,23,55),(0x1072d6053ea4a66ff8e754,24,25),(0x140115d53bf1e17b20d3c0,24,28),(0x57561466ac1f0c948a39c,24,29),(0x12ea496adcfa5ebdfde743a,24,47),(0x217e878926505b1bd024a8,25,25),(0x150540cf0f0ddffd35c184,25,29),(0x24d3020c89444eace5e1dc0,25,54),(0x21432bda414d79a802605aa,25,58),(0x13752677da7a837a0fd638,26,29),(0x9a4ed6930ae736457e01ec,26,34),(0x9e977a895defac28d158ce,26,59),(0x18754760543188f6841dd62,26,61),(0x5d433c6625b87cd3ee1cba,28,59),(0x93e1e65f148a216f340210,29,32),(0xa0e0712a924053a1133608,29,33),(0xcb5a9c081b4fcb4dab871a,29,56),(0x4233c27860ff3b88f81f40,29,60),(0x13c222a23e086023b58b9ba,32,44),(0x13071771967df1d86885a18,33,34),(0x147b604a8980147fcd09f38,33,36),(0xf582a7fffcc2f79288ba70,33,53),(0x27cb346768f0b7b773bd9a,33,56),(0x59ef01622e9d45cef9e124,33,61),(0x39992e8ec4cc9922b9e722,34,38),(0x5b950962269cf5740a8fb4,35,38),(0x85a16bc097cd9cb4d2e6a,35,39),(0x5042bd33539a38a2135c12,35,41),(0x24f47bc78258b16e0f22d6,36,38),(0x1c589bf41ecfc726bb5fe9,38,48),(0x174b8c78cb11f97d698e88,38,56),(0x44e034f9f5b40b53a5eb,39,39),(0x144c9b78ef769fcc31e457,39,43),(0x793979f069f1d7e76db571,39,44),(0x1d632ac8fd7ae62a4c07f1,39,48),(0x254c93bc911c271acb3553,39,50),(0x7eaea01df21e1072508f6,39,55),(0x27cd42fd1ca6e3b6bcccde,39,58),(0x61aaea7260f16d0f49e074,40,48),(0x2aa2a5c21488471565a76,40,54),(0x594d5d92f4b5f439e8adef,40,55),(0xb64512c10b3591c8e1c17,41,44),(0x2136a118c37bb93a28ad69,41,61),(0x2ed2c6a8283c237a6551a4,42,43),(0x1a7b78677808b03d047b43,42,48),(0x66149f7293d6f31a43e2b,42,61),(0x10f70d7130baa8dc28a61fc,43,43),(0x108ba8aea85dc9e6e17b3e1,44,44),(0x2dafc0ed21ab24196bad9c5,46,47),(0x1160259851e7701aeabfae9,56,58),(0x867f27a60b26369b2b9c48,57,57)]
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
theorem conclusion : AffineWireTree.Solves t12879 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12879

namespace W113Vega13.C00.N12881
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12881
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12881.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x306ee,0x110101001112,[.raw 2 0x35ddf57 8 0x133020104013602]⟩,⟨2,33819,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,44913,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x2cb4b,0x110020000111,[.raw 2 0x35fffd5 21 0x13c02053b05380a37052e021e0419021802170f11]⟩,⟨2,0x21ce1,0x1001010101102,[.raw 2 0x1f7775f 21 0x13b020304053c052e14240a230221061d0219140f]⟩,⟨2,88597,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1360201380137012d06]⟩,⟨2,0x33bf9,0x110201010011,[.raw 2 0x35fddf5 23 0x53c052e14240a230221061d0219140f013b0138013706]⟩,⟨2,78285,0x110010000112,[.raw 2 0x35f7fd7 21 0x13c02053805370a330f2f052b0220061902111411]⟩,⟨2,22465,0x110010001112,[.raw 2 0x35f7f57 10 0x13902012f012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12881.length) := [(15010,0,0),(31395,0,1),(31382,0,2),(31858,0,3),(30508,0,4),(31743,0,5),(31009,0,6),(31246,0,7),(31717,0,8),(30549,0,9),(30245,0,10),(30204,0,11),(31820,0,12),(0x112e38,0,46),(15411,1,1),(30776,1,2),(30538,1,3),(31163,1,4),(30616,1,5),(30996,1,6),(30848,1,7),(30639,1,8),(31198,1,9),(31338,1,10),(31381,1,11),(30612,1,12),(0x7ea23e,1,60),(15405,2,2),(30551,2,3),(31158,2,4),(30590,2,5),(30949,2,6),(30881,2,7),(30571,2,8),(31187,2,9),(31383,2,10),(31423,2,11),(30566,2,12),(15042,3,3),(31366,3,4),(30202,3,5),(30959,3,6),(30764,3,7),(30186,3,8),(31435,3,9),(31797,3,10),(31799,3,11),(30147,3,12),(0x59b2a,3,34),(0x177e0a,3,56),(15341,4,4),(31359,4,5),(31015,4,6),(31136,4,7),(31307,4,8),(30805,4,9),(30655,4,10),(30600,4,11),(31378,4,12),(15169,5,5),(30951,5,6),(30783,5,7),(30330,5,8),(31370,5,9),(31628,5,10),(31633,5,11),(30285,5,12),(15489,6,6),(30967,6,7),(30979,6,8),(30972,6,9),(30980,6,10),(30975,6,11),(30959,6,12),(15450,7,7),(30799,7,8),(31083,7,9),(31159,7,10),(31123,7,11),(30753,7,12),(15166,8,8),(31376,8,9),(31652,8,10),(31642,8,11),(30296,8,12),(15366,9,9),(30552,9,10),(30567,9,11),(31391,9,12),(15134,10,10),(30289,10,11),(31671,10,12),(15156,11,11),(31687,11,12),(15121,12,12),(39277,15,46),(28792,16,46),(16354,17,39),(4823,17,46),(0x230b5,17,56),(0x35e11,17,60),(0x5a6d1,18,29),(0x920d9,18,35),(59111,18,43),(0x55eb2,18,46),(0x30482,19,43),(0x19249,19,60),(0x2da7e,22,46),(0x81b66,24,59),(33871,25,29),(0x3a5a2,25,35),(0x30982,25,43),(0x306cf,25,47),(66891,26,35),(0x683b6,26,46),(0x32898,29,43),(67257,29,50),(0x5c3e3,29,60),(0x26391,31,46),(24774,32,39),(64890,32,46),(61488,32,55),(17770,33,39),(0xbcaad,34,46),(0x1f4a5,34,51),(0x98458,35,35),(0x63bce,35,43),(0xb3c11,35,47),(0x30ad66,35,49),(0x98a02,35,52),(0x8a606,35,57),(0x192f36,35,59),(0x1943b8,35,60),(0x2eb5df,36,43),(33684,39,43),(12924,39,47),(19444,39,51),(20919,39,56),(37597,39,58),(1693,39,59),(0x99f23,43,43),(0x45400,43,47),(0xa221e,43,50),(0x9bc87,43,54),(0x3d04f,44,47),(0x56a3d,46,51),(0x8b526,46,59),(0x11cf85,46,60),(0x26bf6,47,50),(0x3ef29,47,51),(0x2b3b9,47,56),(0x38718,47,60),(0x12e1d0,49,60),(0xfdcbe,50,58),(26168,50,59),(0x141b37,51,53),(0x23558,51,54),(0x21a75,51,55),(0x27af1,51,57),(0xff457,51,60),(39202,52,59),(0x177a8e,53,59),(0x10b176,55,56),(0xb49c2,55,58),(0xfc079,56,58),(0x30346,56,59),(0x228d6,57,59),(0x4ac45,59,59),(0x9393f,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(60605,![1,3,2,0,0,-1,-1,-4,-1,2,-2,3,4]),(38882,![4,1,-2,1,-2,1,3,-1,1,-2,-1,0,0]),(0x2d0d2,![1,-1,0,4,-2,-1,-1,1,-1,1,2,0,-1]),(624,![39,-18,-20,-40,18,-33,0,-10,-33,20,34,34,-35])]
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
theorem conclusion : AffineWireTree.Solves t12881 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12881

namespace W113Vega13.C00.N12884
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12884
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12884.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,55064,0x110101001112,[.raw 2 0x35ddf57 8 0x133020104013602]⟩,⟨2,13368,0x110101021110,[.raw 2 0x35ddf57 8 0x13d020104013602]⟩,⟨2,29914,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2271c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13902013c02]⟩,⟨2,16157,0x120101010001,[.raw 2 0x37dddfd 8 0x13e02013a020304]⟩,⟨2,0x18f4b,0x110010001112,[.raw 2 0x35f7f57 10 0x13902013e013c013106]⟩,⟨2,0x36774,0x110101010002,[.raw 2 0x35dddff 8 0x13e020131020304]⟩,⟨2,15566,0x110101021100,[.raw 2 0x35ddf5f 8 0x13d020136020104]⟩,⟨2,0x1d8ff,0x1021010101110,[.raw 2 0x1f77757 8 0x13a020304013e02]⟩,⟨2,0x2c83e,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13d0138013606013202]⟩,⟨2,27459,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013e02]⟩,⟨2,72656,0x1001010120001,[.raw 2 0x1f777fd 8 0x13602013d020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12884.length) := [(28003,0,0),(56390,0,1),(56651,0,2),(56316,0,3),(56251,0,4),(56485,0,5),(56163,0,6),(56270,0,7),(56466,0,8),(55777,0,9),(56276,0,10),(56376,0,11),(55972,0,12),(28328,1,1),(55851,1,2),(56094,1,3),(56815,1,4),(56142,1,5),(55805,1,6),(56260,1,7),(56133,1,8),(56437,1,9),(56174,1,10),(56350,1,11),(56580,1,12),(48304,1,39),(0x2507f,1,59),(28336,2,2),(56235,2,3),(55552,2,4),(55837,2,5),(57168,2,6),(55905,2,7),(55760,2,8),(57234,2,9),(56227,2,10),(56433,2,11),(56879,2,12),(28165,3,3),(56089,3,4),(56297,3,5),(56491,3,6),(56338,3,7),(56248,3,8),(56379,3,9),(56302,3,10),(56148,3,11),(56252,3,12),(0x1918f4,3,59),(28547,4,4),(56275,4,5),(55504,4,6),(56471,4,7),(56332,4,8),(56112,4,9),(56243,4,10),(56229,4,11),(56385,4,12),(28073,5,5),(56355,5,6),(56415,5,7),(56129,5,8),(56662,5,9),(56373,5,10),(56052,5,11),(56439,5,12),(28485,6,6),(56063,6,7),(56354,6,8),(56168,6,9),(56275,6,10),(56393,6,11),(56027,6,12),(28262,7,7),(56404,7,8),(56091,7,9),(56356,7,10),(56032,7,11),(56046,7,12),(28074,8,8),(56649,8,9),(56358,8,10),(56055,8,11),(56440,8,12),(27724,9,9),(56135,9,10),(56631,9,11),(55815,9,12),(0x118b85,9,46),(28137,10,10),(56158,10,11),(56098,10,12),(28261,11,11),(56660,11,12),(0x42ec0,11,58),(28085,12,12),(0x1ab1fc,12,57),(0x54d60,14,56),(0x18cbd,14,57),(0x161055,17,35),(398,17,39),(0x67eb1,18,35),(0x39ef8,19,43),(13377,20,46),(34580,21,46),(0x66ddf,22,35),(93817,22,46),(0x1c44d,24,35),(0x4873c,24,56),(0x23af9,25,56),(0x21981,26,35),(0x2cc91,26,46),(4036,28,46),(1909,29,39),(0x576f3,29,44),(40171,31,46),(0x20965,32,46),(0x1b1d8,33,46),(0x75ed3,33,53),(82319,34,44),(0x5014a,34,59),(0x72511,34,61),(32821,35,39),(0x20cdc5,35,43),(0xb1863,35,47),(0x1a7f8,35,56),(0x2c2f06,35,57),(0x1a23fd,35,59),(0x401ac,35,60),(1854,39,46),(26570,39,51),(45194,39,58),(25579,39,61),(0x39b47,43,50),(0x49540,43,57),(0x7208b,43,59),(0x198f9,43,62),(0x81341,44,47),(0x3419e,44,51),(0x371bf,44,56),(0x34a28,44,58),(0xe6f33,44,60),(0x39c53,46,48),(0x6e4c3,46,51),(0x1d7821,46,60),(0x1048d9,47,53),(69772,47,54),(0x704fc,48,59),(83483,50,51),(0x110fb8,50,58),(0x14846b,51,53),(25735,53,59),(0x1a98f8,53,60),(0x32f11,54,54),(0x165aa2,54,56),(0x13fda5,54,60),(0x31b31,55,56),(0xde474,55,59),(0x7e0e3,55,60),(0x17294b,56,58),(0x188288,56,61),(0xb1466,57,57),(0x28fe7,58,59),(0x99694,59,60),(0x73b53,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(56362,![0,3,3,-2,2,-1,-2,-3,-1,1,-2,4,4]),(334,![3,-34,-29,17,-17,15,16,31,15,-12,19,-40,-36]),(379,![2,-23,40,6,-39,-5,39,-15,-5,10,0,8,0]),(67516,![3,1,0,-1,1,-1,2,1,-1,-4,-1,-1,1]),(2522,![22,-9,-30,-4,-1,-19,12,2,-19,40,5,-10,23])]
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
theorem conclusion : AffineWireTree.Solves t12884 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12884

namespace W113Vega13.C00.N12885
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12885
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12885.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1e23a5a7bdf7b4ac,0x1001020110001,[.raw 2 0x1f7f5fd 25 0x136020a3e053d05370f35052e0a2c0a2b061f021e02191e15]⟩,⟨2,0x16f744c16ffa2c8a,0x1001010120001,[.raw 2 0x1f777fd 8 0x13602013d020104]⟩,⟨2,0x4a3ced13a02186a0,0x1002010101110,[.raw 2 0x1ff7757 25 0x13e020f3b0f3723361e33052e052d01260a2402201e1d5015]⟩,⟨2,0xf105b6c0774f1f2,0x1001010110002,[.raw 2 0x1f775ff 8 0x136020133020104]⟩,⟨2,0xbc5cf685a474300,0x112101010001,[.raw 2 0x35dddfd 25 0xf3b0f3723361e33052e052d01260a2402201e1d5015013e02]⟩,⟨2,0x20118be46eb8334c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13d0138013606013202]⟩,⟨2,0x4675f5bc7d2f6b0,0x110101021100,[.raw 2 0x35ddf5f 8 0x13d020136020104]⟩,⟨2,0x7abfa955457f968,0x110010001112,[.raw 2 0x35f7f57 10 0x13902012f012c012b06]⟩,⟨2,0x9715b98f144a29c,0x120100111100,[.raw 2 0x37df55f 8 0x13d022204012b02]⟩,⟨2,0x13a0175b2a2ed370,0x110101011200,[.raw 2 0x35ddd7f 6 0x13d02013102]⟩,⟨2,0x5e0e5b5a4a67722,0x110210001110,[.raw 2 0x35f7f57 10 0x13502012f012c012b06]⟩,⟨2,0x7a65ab35053383a,0x110120001110,[.raw 2 0x35dff57 21 0x135020a3b05370536052e052d0220061902171411]⟩,⟨2,0xdb9d77481ee6560,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013c02]⟩,⟨2,0x22fdacca7e3af28,0x111021000011,[.raw 2 0x357dff5 10 0x13202013d0138013606]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12885.length) := [(0x11fdf096c65f5c168,12,29),(0x2f36c9fcb6572d0c,13,46),(0x26436d0744dfd302,13,59),(0x3c08ce9a913b72a4,14,57),(0x2dd839c365a7c106,14,59),(0x27bf7177da1d2874,14,62),(0x62d3e5fbec78cde6,17,46),(0x50f92ad2f62a4e8a,17,62),(0x1acf7fab90218720,18,46),(0xb15b4f307eaf806,18,54),(0x269f85fce5360f0,18,57),(0x74999ee5bbc2c,19,29),(0x4aec9937c15bcbe6,19,44),(0x2c32c9cfc3922226,19,46),(0x49d9a14c75c34a0c,19,57),(0x4673c3f504eeaad0,19,58),(0x28587512e74dceda,21,46),(0x995163ab0bcf8c8,21,59),(0x3b09f66f53effd82,22,46),(0x2603d42bb27691da,22,53),(0x2a5760a6b434f32c,22,59),(0x13b05987a9eda3ca,23,46),(0x4bcf69833cbd97e8,24,34),(0x4e2b3d40a22d1dbc,24,56),(0x203d1eb4e9c4623c,25,54),(0xbc8c913dc4f9628,25,59),(0x638693ed6e91937e,26,46),(0x14baa612aac8ef74,26,57),(0x91ff2b437edb0f82,26,59),(0x564941c3f3779208,26,62),(0x3e02854d1a92fa90,27,36),(0x491f93bf32d47e80,29,29),(0x7ba5034a18b61f6c,29,44),(0x28875ad78b64858a,29,49),(0x376f31f7d3579196,29,54),(0xe76ba3eb47cd9f4,29,56),(0x7509e89fb6961320,30,59),(0x1e1fc950c1ecd6f0,31,59),(0xad685b78d25148,32,39),(0xe3c0048d3c32894,32,51),(0x2c0bcc093c9b72a8,32,55),(0x1089cfc139a3279e,33,44),(0xa9c53b6ba6073fd4,33,46),(0x91a1e8722558aa12,33,56),(0x343aef3c0529a41a,33,57),(0x394f164066377680,33,59),(0x766f1f39f4902a26,33,62),(0x727f0909427c182,34,38),(0x3b633a88d5d8bb70,34,45),(0xc74241ac9951fd9c,34,61),(0x2b5b65c92b288c10,35,38),(0x21521294dd87ae7c,36,38),(0x8730cf8ec8dfe68,36,40),(0x14d6438bff08ae0,36,41),(0x2ceacee650d7bfa,36,48),(0xa732443448d0e68,39,43),(0xb31d35415d3c75e,39,53),(0x8800026a8ed975f,39,55),(0x13265dcd6daa801f,39,59),(0x9e564de60ae8f43,40,55),(0x47012415ea0ace8,40,59),(0x3331ae6226a1c5e,41,46),(0x38f6603942c37f0,42,46),(0xb16c33809db2ac0e,43,50),(0x398055d7e708afdd,44,47),(0xb2e1526d710d2b7,44,58),(0x661a51916ec0f694,44,62),(0x62d705e50481d00c,47,53),(0x19c10338d06ae4f1a,47,54),(0xe575e37047fd718,48,50),(0x6619adff7685e9b,51,51),(0x19d09c5102e9de12,51,53),(0xc9e02f3a7e6f99,54,54),(0x107d6899a632f538,55,55),(0x5489bfe7df19d704,56,58),(0x755bf732f56e223d,56,61),(0x5f9f6dc16c103ed5,57,57),(0x2f2fa9b784d076e7,62,62)]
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
theorem conclusion : AffineWireTree.Solves t12885 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12885

namespace W113Vega13.C00.N12886
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12886
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12886.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x36882,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013c0139012c06]⟩,⟨2,41783,0x110101001112,[.raw 2 0x35ddf57 8 0x133020104013602]⟩,⟨2,0x3eb75,0x1001010110002,[.raw 2 0x1f775ff 8 0x136020133020104]⟩,⟨2,0x4e4d0,0x110101011102,[.raw 2 0x35ddd5f 25 0x53b053723362333052e052d01261c21022002184b15013d02]⟩,⟨2,80084,0x1210010001111,[.raw 2 0x1df7f55 14 0x1390131012e06013d0137012c06]⟩,⟨2,12664,0x210010001111,[.raw 2 0x3df7f55 30 0x13902643d053b053a14373236502e552c0227181d02181a11020e019119]⟩,⟨2,59430,0x110010002111,[.raw 2 0x35f7fd5 6 0x13902013c02]⟩,⟨2,5072,0x1010010201111,[.raw 2 0x1df7f55 33 0x53d0a3b053a053905380a300f2e0a241e230421021904161919013d0137012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12886.length) := [(38398,0,0),(77727,0,1),(78298,0,2),(79073,0,3),(78251,0,4),(79549,0,5),(77950,0,6),(78432,0,7),(76942,0,8),(78263,0,9),(78238,0,10),(78645,0,11),(78328,0,12),(0x4bc1d,0,46),(38605,1,1),(77535,1,2),(78064,1,3),(77890,1,4),(79084,1,5),(78605,1,6),(79081,1,7),(77783,1,8),(77502,1,9),(79005,1,10),(77612,1,11),(77467,1,12),(0x729f0,1,46),(0x3fc79f,1,53),(38445,2,2),(77773,2,3),(78090,2,4),(78783,2,5),(78530,2,6),(79226,2,7),(78332,2,8),(77148,2,9),(79031,2,10),(77263,2,11),(77055,2,12),(0x5dcb7a,2,53),(38704,3,3),(77991,3,4),(77500,3,5),(78591,3,6),(78445,3,7),(79029,3,8),(77761,3,9),(78540,3,10),(77524,3,11),(77696,3,12),(0xc78e2,3,29),(0x1610f3,3,46),(0x15af1b,3,53),(0x49a640,3,59),(38973,4,4),(78228,4,5),(78446,4,6),(78426,4,7),(78247,4,8),(77962,4,9),(78529,4,10),(77934,4,11),(77966,4,12),(0x26e5d,4,61),(38205,5,5),(78199,5,6),(77279,5,7),(79444,5,8),(78734,5,9),(77558,5,10),(78262,5,11),(78694,5,12),(38905,6,6),(77760,6,7),(77919,6,8),(78612,6,9),(77702,6,10),(78693,6,11),(78650,6,12),(38536,7,7),(78430,7,8),(79134,7,9),(77197,7,10),(78999,7,11),(79153,7,12),(38487,8,8),(78273,8,9),(78254,8,10),(78613,8,11),(78384,8,12),(38637,9,9),(79071,9,10),(77336,9,11),(77202,9,12),(38610,10,10),(78991,10,11),(79111,10,12),(38635,11,11),(77271,11,12),(38553,12,12),(0x8f4c0,12,46),(0x3e08b,13,46),(0x53c7a,13,61),(0x74b33,14,46),(19343,14,48),(75363,14,53),(27130,17,24),(0x28871,17,29),(7557,17,55),(0x5100e,18,46),(9560,20,53),(0x4a30e,20,55),(0x2e700,22,44),(49777,24,34),(0x1f36f,24,47),(0x33a00,24,51),(0x1eb73,24,55),(0x1992d,24,57),(0x2a403,24,59),(0x55202,24,61),(0x8bb7f,25,29),(0x572ad,25,46),(95835,25,59),(0x21e17,26,46),(21061,27,55),(13123,28,55),(0x811f8,29,44),(0xc2e3c,29,51),(0x6c95b,29,55),(0x9e2ef,29,57),(0x2cbde,29,61),(0x5193d,31,46),(0x70b17,31,58),(42583,32,43),(0x3263b,32,55),(0x1a07b,33,55),(27060,33,57),(0xa6e56,33,59),(0xcdf50,34,55),(0x2b826,36,58),(75945,39,54),(0xa1836,43,43),(0x1bdefc,43,53),(0x8dade,43,59),(0xb6245,43,61),(0x346c8,44,47),(12120,44,48),(0x97456,44,51),(0x10a8be,44,58),(0x113c01,45,51),(0x3e1e52,45,61),(0x1d14b8,46,48),(0xc20b6,46,61),(0x3e88a,47,57),(0xa9380,48,57),(60784,48,58),(0x265bfe,51,53),(0x10a03a,51,54),(0x86b6a,51,55),(0x36eee,51,58),(0x94254,52,57),(0x51dcc,53,53),(0x93cf4,53,55),(0x67203,53,58),(63319,53,60),(0x43833,54,57),(0x3e4c26,54,61),(0x7aade,55,56),(70007,57,57),(0x2b7fac,58,61),(90001,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(611,![4,32,39,13,10,-28,-17,-40,3,36,-36,32,38]),(1004,![40,10,-6,-28,-3,-39,10,-5,38,-5,1,-16,-8]),(1574,![3,32,-40,12,30,9,-25,-1,7,-9,-17,2,-14])]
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
theorem conclusion : AffineWireTree.Solves t12886 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12886

namespace W113Vega13.C00.N12888
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12888
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12888.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3dd6d,0x110101000012,[.raw 2 0x35ddff7 19 0x13a020536053405330220041a0218020e0f0f]⟩,⟨2,13388,0x110101000112,[.raw 2 0x35ddfd7 8 0x13a020204013402]⟩,⟨2,0x1f1a8,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x1c1fd,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,2661,0x1001010111102,[.raw 2 0x1f7755f 19 0x536053405330220041a0218020e0f0f013a02]⟩,⟨2,0x2ab05,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x20469,0x1001010111002,[.raw 2 0x1f7757f 8 0x13402013a020204]⟩,⟨2,33006,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,9563,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304012d02]⟩,⟨2,19413,0x110101211000,[.raw 2 0x35ddd7f 25 0xf3a0a380f370a3605350534052e1423082002191915013102]⟩,⟨2,49457,0x100120111100,[.raw 2 0x37df55f 10 0x1350134012c06012b02]⟩,⟨2,69569,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020139020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12888.length) := [(4520,0,0),(8410,0,1),(8106,0,2),(8913,0,3),(8609,0,4),(8206,0,5),(7818,0,6),(7861,0,7),(8119,0,8),(8097,0,9),(7909,0,10),(8278,0,11),(8084,0,12),(4610,1,1),(8048,1,2),(8277,1,3),(8899,1,4),(7892,1,5),(7876,1,6),(7953,1,7),(7863,1,8),(8471,1,9),(7841,1,10),(9026,1,11),(8566,1,12),(0x4c786,1,35),(4584,2,2),(8309,2,3),(7942,2,4),(8084,2,5),(8758,2,6),(7959,2,7),(8097,2,8),(8396,2,9),(7850,2,10),(8798,2,11),(8397,2,12),(4545,3,3),(8523,3,4),(8254,3,5),(7833,3,6),(7815,3,7),(8262,3,8),(8037,3,9),(7875,3,10),(8313,3,11),(7987,3,12),(671,3,29),(0x1a3644,3,34),(0x2bae3f,3,35),(0x30f5ac,3,46),(0x2ff5f,3,54),(0x1b93e7,3,55),(4406,4,4),(8047,4,5),(7731,4,6),(7964,4,7),(8042,4,8),(8295,4,9),(7903,4,10),(8637,4,11),(8326,4,12),(0x1e3781,4,58),(4195,5,5),(8233,5,6),(8367,5,7),(8399,5,8),(8064,5,9),(8469,5,10),(7825,5,11),(8025,5,12),(4394,6,6),(8337,6,7),(8222,6,8),(8348,6,9),(8262,6,10),(8230,6,11),(8335,6,12),(4313,7,7),(8348,7,8),(8160,7,9),(8700,7,10),(7785,7,11),(8153,7,12),(0x77cb2,7,53),(4228,8,8),(8077,8,9),(8450,8,10),(7862,8,11),(8050,8,12),(4194,9,9),(8083,9,10),(8582,9,11),(8397,9,12),(64205,9,54),(4389,10,10),(7532,10,11),(8074,10,12),(0x47562,10,46),(0x15c7f2,10,58),(4667,11,11),(8649,11,12),(7998,11,22),(0x521f0,11,48),(4201,12,12),(34241,13,14),(0x2bef2,13,46),(0x1c394,13,53),(28388,14,14),(45658,14,45),(19781,14,50),(43622,14,54),(29699,15,53),(1253,17,32),(0x2f234,17,51),(0x2b60d,21,53),(77855,22,46),(0x1d762,22,52),(0x95265,22,53),(0x70540,22,54),(0x188fe,23,53),(0x394ee,24,53),(0x41531,24,55),(0x6812a,25,35),(0x42ca6,25,46),(70105,25,55),(0x25a9fa,26,35),(18127,26,51),(0x3d8f9,26,55),(0x35e10,29,46),(0x5b3ec,29,50),(92691,29,58),(0x9666d,32,35),(0x23c8d,32,53),(0x1c684,32,55),(0x396600,34,44),(0x165f01,34,46),(84693,34,51),(0x1f9a3,34,52),(0x11ba19,34,55),(0x255d02,35,35),(97873,35,46),(0x5c122,35,47),(0x29dab8,35,48),(0x103d96,35,55),(15855,35,56),(0x1abcac,35,57),(0x9b17e,36,55),(8834,38,53),(3640,39,43),(9268,39,54),(12765,40,46),(28977,43,46),(0x40956,43,50),(0x116330,43,54),(0xfe6ac,43,58),(0xcaeba,44,51),(0x1303df,44,55),(0x25c23,46,48),(66339,46,55),(0xa6eb3,48,58),(393,50,54),(0x5d16b,51,53),(0x92b1d,52,54),(0x2bbde,52,55),(28856,53,54),(0x95354,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(865,![19,36,11,18,27,-15,-13,-23,-15,9,-30,40,11]),(446,![38,0,-39,39,20,11,-40,-4,11,-21,7,-29,-22]),(91,![21,-34,40,31,-17,5,16,-19,5,-8,-16,-2,-12])]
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
theorem conclusion : AffineWireTree.Solves t12888 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12888

namespace W113Vega13.C00.N12894
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12894
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12894.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x12f28999587087b928e2b4,0x110101011002,[.raw 2 0x35ddd7f 38 0x3a43f01b43d01b43604f6331e2f03862e012804d82402ac23462101b41d481906e119013102]⟩,⟨2,0x11c3f1dd22dc34eee18b96,0x110101211000,[.raw 2 0x35ddd7f 29 0x5f3f053301872e02270298240298232420101e261d221c02bb15013102]⟩,⟨2,0xe9db06e3e13792db88a8e,0x100102111100,[.raw 2 0x37df55f 32 0x3c3f053d0f3c2d382833192e692c50231221081f02190212141101af1b012b02]⟩,⟨2,0x3a02f0d7f6e1dd0d3a45c,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13b021930052d192c01290a240a1f021b0a0e3c11]⟩,⟨2,0x149bad8cc2cdee31442a84,0x1000120111100,[.raw 2 0x1fdf55f 17 0x13a013801360130012e012c020d013202]⟩,⟨2,0x2a15dcfc2dab1a71cada0,0x100120111100,[.raw 2 0x37df55f 23 0x143f143e053d142c0a24041f061a0613040f2313012b02]⟩,⟨2,0x96a660100df1ece708f86,0x1001010112000,[.raw 2 0x1f775ff 8 0x13b020133020104]⟩,⟨2,0x73709c3afd585c41c5a64,0x1011012000011,[.raw 2 0x1d77ff5 32 0x12b023c3f053d0f3c2d382833192e692c50231221081f02190212141101af1b]⟩,⟨2,0x7974792e6fc438c9a02b2,0x1000210101110,[.raw 2 0x1ff7757 23 0x13802053e0539053728362333012602201c1d020e4b13]⟩,⟨2,0x15bef24ebbd38a55482d5a,0x1001020110001,[.raw 2 0x1f7f5fd 29 0x136020f3f0f39053814350a2e142d01270821081f02190218020e3219]⟩,⟨2,0x6d4d545d8c0715f4eea68,0x1001010200111,[.raw 2 0x1f77fd5 29 0x131025f3f053301872e02270298240298232420101e261d221c02bb15]⟩,⟨2,0x8d3bf7faf6d75ce5f153e,0x1010102101,[.raw 2 0x3f777dd 12 0x13f0133013106012e020104]⟩,⟨2,0x1c3410be0de3b6e7d37938,0x1001010100112,[.raw 2 0x1f777d7 38 0x1310203a43f01b43d01b43604f6331e2f03862e012804d82402ac23462101b41d481906e119]⟩,⟨2,0x121a25e3bf57c92ef48f96,0x10010201111,[.raw 2 0x3df7f55 10 0x1300223040139020b04]⟩,⟨2,0x93a6ed3a70de04b26c6e,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013902]⟩,⟨2,0xcc9ad6f0e7faa446a48e6,0x110210001111,[.raw 2 0x35f7f55 21 0xa3e053d05300a22041f021d021a02131411013902]⟩,⟨2,0x4a0db8bcdf2aeb796f456,0x2110010001111,[.raw 2 0x35f7f55 6 0x13d02013902]⟩,⟨2,0xa2931820044f70ab93370,0x1101112000,[.raw 2 0x3f5d5ff 12 0x13f01390133020108013d02]⟩,⟨2,0x11b6a95cfd776987b4234,0x1000120101110,[.raw 2 0x1fdf757 23 0x138021e3f1e361933052e1e2d01260c1d020e080d3713]⟩,⟨2,0x6d5ad6991bc008dce23a,0x110120001100,[.raw 2 0x35dff5f 22 0x13e02012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12894.length) := [(0x1f373b0d49bd0a442a3700,2,19),(0xb1d88eb54996061f48d2c,2,39),(0x2c2f8ccf9b0ade449201a,13,47),(0x2f1158b5768bcce92b3aa2,13,61),(0x1ddeb3b98818ada9645580,14,35),(0x44bf46f854bcad0899548a,14,56),(0x26c0ea67cddd0967dbd544,14,63),(0x418e93cf6fbf5eb8ffa554,15,56),(0xa7088b44ebaa56edf1c48,17,34),(0xbfa67c5a84b48802cd090,17,35),(0x27517df4d7c014499e3488,17,44),(0x2eacfe4e50439869c288c4,17,57),(0x1da55f2d410c441c6008a0,18,29),(0x58aadb59457d15640e785a,18,46),(0x2d6303a1892d11b1edeb4,18,57),(0x361654d88bed77c57a9754,18,62),(0x393c0a1ba8bc59255462f2,19,49),(0x38b164ea719c6326dce58a,19,58),(0x13c24153736db8ba5b9f64,20,35),(0x921cfe0dade6150e3d3e8,20,46),(0x13d9bff8aebd12dd792ea6,20,56),(0xd006ec20e4648ca03ef08,21,34),(0x192ec64d7bb795f06597c,21,56),(0x2759f60f528a81b53c608c,22,34),(0x4939c831825b4a5e6f81e8,22,35),(0x4a40900450451287006db2,22,62),(0x11657b9f8da637e3fad8f0,22,63),(0x73659a9052ab866dc99320,24,35),(0x5ade18c192c0e0518010e,24,46),(0x6f58e31b1966bda084744e,24,56),(0x1167f6894d0bcd85111f62,24,59),(0x1641f4229624afb832726a,26,59),(0x4c8ada8a91d198e71edeb0,28,62),(0x39310767758be4ee3e0f28,29,43),(0x4e19415ada5fb621f6882,29,46),(0x157021dcb833d24c7325ce,29,51),(0x220536d555f215e73e7c0e,29,56),(0x23aeb300c0f258e9399b46,29,60),(0x2a7ee0b54c7387781cd8c,29,61),(0x2d02a707dd49f4921580f6,29,63),(0x146ad9b6eb93fa33b4b074,31,62),(0x326bf0bad4594acd48c6a2,32,57),(0xb0bf16fb18a5845dde6ad0,33,34),(0x40fdc2b5dfac537f4ba3a0,33,46),(0x5179f0703634ef7f780c66,33,56),(0x333043480c2f730719637a,33,62),(0x394b7b906f97bed89d0fc,35,38),(0xfd76465c923bf018c244c,35,39),(0x474b3e14c06c80ce5921e,35,42),(0x74edddabcdceb55c776c4a,36,43),(0xb6fe227727bc52eb4014b2,36,48),(0x460e2732ec2ad8da3ed3f,38,63),(0x68989d37506e7d042f475,39,57),(0xcd69d3c7546af00a4fb37,39,62),(0x3498bfaf0c9ed145c917,40,43),(0x1ebbea2c58b9a458a2d82,40,46),(0x59a1484d8f2e2e0ef6116,40,63),(0x23c93ba8fb4349b5ee3cc,41,51),(0x53527b91cb0110e41c6a3,42,43),(0x1399ac769cecfc5c9f66b,42,57),(0x88d2c0cb88ae260945a15c,43,43),(0x180972943768a6b2865873,43,48),(0x285230b5b665862a785af,43,50),(0x306cc431b7f1dc276e3116,43,51),(0x9517fd35007052727c7f8,45,51),(0x321a32974132630e3db92c,46,46),(0x521be47d441b963f77725c,46,55),(0x9b99787aa350ddc77ab699,47,54),(0x9051f8f5d464bed63fccef,47,63),(0x339038cec582f0c60e409b,51,62),(0x598419268fce968922af1,51,63),(0x668370f31869da07d8c0be,61,61)]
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
theorem conclusion : AffineWireTree.Solves t12894 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12894

namespace W113Vega13.C00.N12896
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12896
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12896.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x1e72dd46542c339a77d18,0x2110010001111,[.raw 2 0x35f7f55 6 0x13d02013902]⟩,⟨2,0x2a6387831816142fd7e10,0x1000120111100,[.raw 2 0x1fdf55f 21 0x540053e052e052c1424041a021904181411013202]⟩,⟨2,0xba2b5f1cfa4e44c6b20a,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013902]⟩,⟨2,0x107177cf691037375b0de,0x120100111100,[.raw 2 0x37df55f 21 0xa40053e053b052c14220421041d02110f11012b02]⟩,⟨2,0x445648caa08a5c89eea16,0x2001010111000,[.raw 2 0x3f7757f 6 0x13b02013f02]⟩,⟨2,0x71652af6fbdd4c2a6ef84,0x1001010121000,[.raw 2 0x1f7777f 21 0x13b020540053f05300a2c0221041d021a020d0f11]⟩,⟨2,0x1782d2dcd5e462e0300a0,0x110012001101,[.raw 2 0x35f7f5d 12 0x13b0133012d060139020104]⟩,⟨2,0x3429dec520def42e30fb2,0x110101001102,[.raw 2 0x35ddf5f 8 0x133020136020104]⟩,⟨2,0x2ea9c562245141cb31688,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1360201380137012d06]⟩,⟨2,0xecc0905d3ef2d01cb5f0,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13902012d020304]⟩,⟨2,0x3a31883828a1300a8da3c,0x1001201110000,[.raw 2 0x1f7d5ff 21 0x139020a3e053d05300a22041f021d021a02131411]⟩,⟨2,0x79e757d8aec44a24d03c4,0x1001010200111,[.raw 2 0x1f77fd5 27 0x13102053e193b053905380f330a2e1e2432230420041e0c1d2317]⟩,⟨2,0x11d027566f1f429d607fa,0x1002010100111,[.raw 2 0x1ff77d5 6 0x13102013702]⟩,⟨2,0x274d9c0e0b70165a5e2ac,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020139020304]⟩,⟨2,0x4c987a697cbc41998f416,0x110101211000,[.raw 2 0x35ddd7f 27 0x53e193b053905380f330a2e1e2432230420041e0c1d2317013102]⟩,⟨2,0x3aab2d26947c838cfbee,0x110101210010,[.raw 2 0x35dddf7 29 0x540053905380a35052e052c0a241e23081d02190f15013b0133013106]⟩,⟨2,0x9a38eb34fb1dccc7a7db2,0x1020010101100,[.raw 2 0x1ff775f 22 0x14002012a01290128012701261421461d141a01af11]⟩,⟨2,0x7fba470c2d9439196c5e,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12b020a40053e053b052c14220421041d02110f11]⟩,⟨2,0xb3d219d7e95893c3bbf8,0x121101010001,[.raw 2 0x375ddfd 28 0x540053e05390a3746364133052c0226341d020e0187150140020104]⟩,⟨2,0x2b85424a889840ca87868,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0xf6f1cd365078ce9aa750,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x1b5efc52aac97fd42ad6e,0x1010010201100,[.raw 2 0x1df7f5f 27 0x140020f3c053805320a310f2c1422021e061d041c041904132817]⟩,⟨2,0xffa7257b8d719c419eea,0x1001010110012,[.raw 2 0x1f775f7 8 0x136020104013302]⟩,⟨2,0x28a91e1c979ab951d9a48,0x1010020101100,[.raw 2 0x1dff75f 23 0x140020a3e0a3c05380536052c021d021b0419020d0f13]⟩,⟨2,0x12f26bcad5a86ee481b6,0x1001021110011,[.raw 2 0x1f7d5f5 22 0x12a01290128012701261421141a461901af11013e02]⟩,⟨2,0x23846d166eb6e04fc0a6,0x110120001100,[.raw 2 0x35dff5f 22 0x13e02012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12896.length) := [(0x10bdb20f4f1dc42dec0d4,1,17),(0x18df60c1b85287413036e,1,38),(0x5cdba7da4fd02007096da,13,60),(0x534601749c5406edcb1e0,14,29),(0x180979fb7e38fa920d241c,14,35),(0xcff1c97d3655c9a1e2afe,14,49),(0x6a0c855410ca1670ab142,15,59),(0x2d802d7012ba1f1c95a58,16,56),(0x20209531edde3d36daad8,16,59),(0x1087d4cc3a7e0f11682d30,17,44),(0x118eccf48006b92c65a7de,17,46),(0x15d06884818d2c3612e0a,17,53),(0x546dba6f17ac0b68a6248,17,61),(0x242c36931ea72b84f6a10,19,26),(0x6e1338d5e83b921fe1b76,19,49),(0x9920b9f7f86bbbdb54468,21,62),(0x2c4d656361a1269f59d02,22,44),(0x223290366070a95d52966,22,45),(0x192bee73c29ed5e21fad4,22,46),(0xd28eaa48138646ef1e2ac,22,53),(0x327bb1004b03d1fe8862,22,56),(0x3630ff9efe89b81653a50,22,59),(0x12b9fc9050d5bf417947a,23,56),(0x6543a5e9875f071ab5794,25,47),(0x18ac76713c8dbb7c76913a,26,56),(0x3f82d53e1da7915bb4e06,26,59),(0x59486d3b80b7f6bc2f14e,26,61),(0x4aa4e37220584b5523190,27,29),(0x9c4331cbe886a827731ec,28,62),(0x57d5f26e26a102e87d1c0,29,29),(0x86b2966f9dfaf41b323c4,29,44),(0x875a0861c8e1e419264,29,45),(0x5d5b83c98832c6b39625e,29,60),(0x5b9c503174bc3b3271d78,31,43),(0x73994f5315186f4268b6c,31,51),(0x1b3e04a8a58fc389c01092,31,62),(0x7f6d301354f4c22ddd72,32,46),(0xf26790c1fd4872c406098,32,62),(0x6b9a04345699c45f19986,32,64),(0x4a60a5af43bc529a8ae8,33,39),(0xabedfc16129458c00fc82,33,46),(0x5b74bb0a7a16a5512e2c6,33,62),(0x29dfbb7c64cfed61f3dd0,35,38),(0x17eff65212df942120b04,39,44),(0x103b815d09b725725d1c5,39,45),(0x9c8dbec5b4618f8a8ce9,39,46),(0x315ac952939b8fd60280,39,53),(0x156ef36615e6e26585e55,39,57),(0xd9693a196f87c97ebc0a,39,59),(0x1926377bec8c435b17b50,39,62),(0x595a5f0e15ceec0edb5b,39,64),(0x3dea6ef3012b2003b4d2,40,51),(0x7cc6564b80c2a10b66be,40,56),(0x31f80449b9bb85bfe1807,40,59),(0x321b696b0c5e5f8626fb0,41,51),(0x1c10c3402b441a7c78ef1,41,59),(0xea43def47e8dcbd1a3b4,42,43),(0x2b9f1c5a29616c1e50e01,42,56),(0x227cf520b5c573c5c39bf,42,59),(0x14fad4c3c52a66d95cf080,43,43),(0x16d9c60d79d555dfdadc4b,43,50),(0xe5788f5bd7faaf7834901,46,51),(0x81c85763a0ca5a6a055ca,46,64),(0x6989290add970e42cfada,50,50),(0x63741d2c6ea165bd8dfd2,51,62),(0x1d64d2c0eb3f9e2fa313ae,61,61)]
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
theorem conclusion : AffineWireTree.Solves t12896 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12896

namespace W113Vega13.C00.N12897
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12897
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12897.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x10e4c3e544804f27e06,0x1002010100111,[.raw 2 0x1ff77d5 6 0x13102013702]⟩,⟨2,0x4f54051703701ba9190,0x1001010200111,[.raw 2 0x1f77fd5 27 0x13102053e193b053905380f330a2e1e2432230420041e0c1d2317]⟩,⟨2,0x2466a6c81bd59960cea,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x14418cbab70fd7b7ff0,0x110101001102,[.raw 2 0x35ddf5f 8 0x133020136020104]⟩,⟨2,0x20f12845b84ab9a81e0,0x2001010111000,[.raw 2 0x3f7757f 6 0x13b02013f02]⟩,⟨2,0x8cf648283020e93606,0x1001010112000,[.raw 2 0x1f775ff 8 0x13b020133020104]⟩,⟨2,0x325b92e46a7c6ba029c,0x1001020111000,[.raw 2 0x1f7f57f 24 0x13b02193f19303c2d192c02291424141f0e1b0a18019113]⟩,⟨2,0x1fa159d303dd7252f5c,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1360201380137012d06]⟩,⟨2,0x1f23f90843d2aca23b2,0x110101211000,[.raw 2 0x35ddd7f 27 0x53e193b053905380f330a2e1e2432230420041e0c1d2317013102]⟩,⟨2,0xbd67bd4e73da7a9c3c,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x1c95092a9fd0e0f5314,0x1010010201111,[.raw 2 0x1df7f55 18 0x13f013b01300223080140013e0139022308]⟩,⟨2,0x13e3c964a6a330cf96,0x10120101100,[.raw 2 0x3ddf75f 27 0x13e013901300223080f40053e0a3d0a3b052e052c0619040e1411]⟩,⟨2,0x4fe3d395115f8a21250,0x1010210101100,[.raw 2 0x1df775f 16 0x13f013e013b0139013002230c014002]⟩,⟨2,0x2fc09a46dd0d8adbb4,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013902]⟩,⟨2,0xb18921d6e040817588,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13902013d02]⟩,⟨2,0xa20a004096002409c4,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304012d02]⟩,⟨2,0x311519d048cf7a364c,0x10110201100,[.raw 2 0x3dd7f5f 18 0x13e013901300223080140013f013b022308]⟩,⟨2,0x14ab4f774859980671c,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13902012d020304]⟩,⟨2,0x1bde8c61d76a3858108,0x1001201110000,[.raw 2 0x1f7d5ff 21 0x139020a3e053d05300a22041f021d021a02131411]⟩,⟨2,0x31c08bedbc2fe38988,0x1000110201110,[.raw 2 0x1fd7f57 27 0x13802053e0539373773363c33012a02ac231620301d0c0e01af15]⟩,⟨2,0x60ca3b2ad8296fdc28,0x111201010001,[.raw 2 0x357ddfd 23 0x53e0539053728362333012602201c1d020e4b13013802]⟩,⟨2,0x8dc0f6a9c77d54262a,0x110201011011,[.raw 2 0x35fdd75 16 0x1400130012e022308013e0139013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12897.length) := [(0x1522e82ef59c2edd4f0,1,17),(0x7f0e458125a310d24d8,14,34),(0x21bf24753572c657ac4,14,35),(0x3f42ac5cf85330338c2,15,56),(0xbd3b77d51a28bae262e,15,59),(0x103b3019fed70d0073a,16,43),(0x41fb4bc576d8c2d3a8,16,59),(0x2374260ce8aad23ae18,17,29),(0x89b1759734fa5920154,17,44),(0x7e968f6618801d761c2,17,46),(0x91a38d58cd3a40ca130,17,59),(0x31cd8c5a4589de0b89a,19,49),(0x2ae0aa1ed3e541ee268,19,59),(0x1ac3d973dab9207032,21,56),(0x270a195b02adf085246,21,62),(0x266e243abf0d53424ba,22,46),(0x8acdbc93b3da3248ba2,22,53),(0x3c40d616f832c5ccb82,22,56),(0xb3586df4230cd57a4a4,22,59),(0x424f0fffb17233970d4,22,64),(0x3874737e6e437b25910,24,34),(0x204019e4e3e1d8ebf33c,24,35),(0x9a1e04c8a9e1be2031c,24,56),(0x5e168e7a69e34479608,25,34),(0x26368aaa3ead3af4eae,26,46),(0x3504217b0f49428a8a2,26,56),(0x888da39d4bd7a967614,26,63),(0x1afa8234fa8e3644f1c,28,62),(0x2f9087ac051e6f4bccc,29,29),(0x10cb0249910512ddb60,29,51),(0x1a08c65e4c11ea4558a,30,57),(0x96411dba487b54657f8,30,62),(0xa028c9f8f84a3922b0c,32,62),(0x9b8ef5d5804ef1ab5fc,33,35),(0x2cafdbf21bdf1428be,33,44),(0x1401c6d788c001948682,34,64),(0x4d76aa298e54fbb1a0,35,38),(0x80713d173bb8824058a,36,48),(0x1a62ece732c35a0be25c,36,51),(0x9ee86d8e175e2984c7,38,46),(0x367034f6448bc26ab0,38,57),(0x18e23ad76c02bd430b2,39,44),(0xcfb2bc30be95366eb3,39,45),(0x63abe13fc7a4a7ad36,39,53),(0x7c57d4d0403a47564f,39,57),(0x399ed2e3bdaa3f3785,39,62),(0x453af0eefeeec42dd6,40,57),(0xb828a6d27f1a000b1e,40,59),(0x65696fbd9dee7c5b25,40,62),(0x4343a3f670bf3cd85c,41,43),(0x10fad8b0deb77bb27a4,41,51),(0x6aa82faf94ca6557b,41,57),(0xa4368970b5a498fc14,41,59),(0x63644083d8b2b653ff,42,43),(0x213274d47c9e34d07f,42,56),(0x16d227caa08436566cde,43,43),(0x5f0881e53490e4a7788,43,50),(0x105875d0be66e55a5082,43,62),(0x2db41fa5ef44101139c,44,47),(0x23fe0405e4fb19eb030,44,51),(0x296859835b9b79c4f4d,45,51),(0xa7f420eff9f4a6cbc4f,46,51),(0x186a3cb2a5a1925c35a,47,64),(0x8f9c43eeaaaa8a48fa6,48,62),(0x5fb7fbe1561f6999f0b,49,49),(0x39eb3d6db42c596631e,51,53),(0x12bc64af06981bcb3c5b,51,62),(0x10ab19054020dc8eff0,56,56),(0x137434e90bf95ac90efa,56,63),(0x122e16c8f4585e4c7c12,61,61)]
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
theorem conclusion : AffineWireTree.Solves t12897 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12897

namespace W113Vega13.C00.N12899
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12899
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12899.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x23b2f18cc5a89642c3c,0x1000120111100,[.raw 2 0x1fdf55f 17 0x13a013801360130012e012c020d013202]⟩,⟨2,0x5aabd3f4fd4e49975a,0x1011012000011,[.raw 2 0x1d77ff5 29 0x12b02143f053d0f3c143b05381433052e2d2c02210219021204113719]⟩,⟨2,0x1f202477ac77d3e040,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13b021930052d192c01290a240a1f021b0a0e3c11]⟩,⟨2,0x982b8b6e633394867e,0x1001010211000,[.raw 2 0x1f77d7f 29 0x13b020f3f0a3e0f33052d052c012a0a24142204210220021d04132319]⟩,⟨2,0xc72b847669ff669b9e,0x1001010112000,[.raw 2 0x1f775ff 10 0x13b02013e0135013306]⟩,⟨2,0x95e87800db8ffe1db6,0x1002010111000,[.raw 2 0x1ff757f 21 0x13b02053f053905350a330a31061d0211020e0f11]⟩,⟨2,0x2581d6126f8cf1af8a0,0x1001010121000,[.raw 2 0x1f7777f 21 0x13b02053f053605300a2c0421041d020e140c0f11]⟩,⟨2,0x95cc342f58556f570a,0x110012001111,[.raw 2 0x35f7f55 27 0x143f0a3d0f3c0f3b1433052e1e2d021f04190211020e2d17013902]⟩,⟨2,0x9b7d2a802778c64b0c,0x110210001111,[.raw 2 0x35f7f55 29 0xf3d053c0a36143505330a30052f052c1422061f021d021b2d19013902]⟩,⟨2,0xc02c5765b01f7b50ac,0x2110010001111,[.raw 2 0x35f7f55 6 0x13d02013902]⟩,⟨2,0xae464ba399ab8c4d4,0x1120010001111,[.raw 2 0x17f7f55 34 0x13d0201a03f01a5391e375f360f3550330a2e0f2c01260a22321d02180a0e01911b]⟩,⟨2,0xccda35a8a846f9fc0c,0x110101211000,[.raw 2 0x35ddd7f 35 0x2843f2d3b0f392333193201912e01872c042832241e231e223a1d321202981b013102]⟩,⟨2,0x953ac36806ab8f6286,0x1002010100111,[.raw 2 0x1ff77d5 6 0x13102013702]⟩,⟨2,0x150b040036d25f85a38,0x10110201100,[.raw 2 0x3dd7f5f 16 0x13f01390136013501330a013e020b04]⟩,⟨2,0xe3b5c920eb1b5a65e2,0x110012000111,[.raw 2 0x35f7fd5 27 0x12d02193f0a3e233c2d3b55390f382833142e052b061604116417]⟩,⟨2,0x159fb2a0d093d5fbf36,0x1001010200111,[.raw 2 0x1f77fd5 35 0x1310202843f2d3b0f392333193201912e01872c042832241e231e223a1d321202981b]⟩,⟨2,0x24bd6e38e61922f4b20,0x121101010001,[.raw 2 0x375ddfd 34 0xf3f14391e375f360f3550330a2e0f2c01260a22321d02180a0e01911b013f020c04]⟩,⟨2,0x1151960d2553ea3b8f4,0x1001102111000,[.raw 2 0x1f5f57f 27 0x193f0a3e233c2d3b55390f382833142e052b061604116417012d02]⟩,⟨2,0xff2a09d59df02b9f64,0x110121011000,[.raw 2 0x35ddd7f 14 0x13b01320130012e012c0a013102]⟩,⟨2,0x24254c08aa35dbadf24,0x10010201110,[.raw 2 0x3df7f57 29 0x13f0205391936052e0a2c012a0421041d04130e120211020f020e3c19]⟩,⟨2,0x5d59547fb065453e38,0x110210001110,[.raw 2 0x35f7f57 25 0x13502053e4139233623330530192f012a0a210a1902135f15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12899.length) := [(0xd45e6f9616d329b224,14,14),(0x72d3e09dfda0a2e66,14,39),(0x215ccfdfa1ca174d4f8,14,50),(0x95e92f79995e9f4c8,15,46),(0x39d66124901c98f638,15,51),(0x3ddbd3aa1b34d0c05b4,15,56),(0x2d454da8aefb8843094,15,63),(0x1ce71752fb2ef40af14,16,46),(0x10f944a510ee3053e62,16,51),(0x584c1414ec4abe7b08,16,61),(0x74f2eb688b0df6b314,17,29),(0x87ac107872d9b34e4f0,17,44),(0x3194d23ccb134a0537c,18,44),(0x45cc8e47b072bc5b8ac,18,46),(0x480123bdff31e7893c6,18,54),(0x2ca74abaf7e3b3ee83c,18,61),(0x19779e1a8bb02498360,19,62),(0xed282ffd28818056e6,20,57),(0x17650e95f4b29bd9b26,21,59),(0x1a38137073105a538aa,22,44),(0x107e45a72f5340ce3d6,22,53),(0x21dab914a37b3e230ba,22,59),(0xf773f16967a8093c3c,24,29),(0x2d385f7890cfde52cf2,24,46),(0xa287a257ae8334b4e8,24,47),(0x3a0452b47abed2a35e2,24,57),(0x164b22e6bc45b3b4c9c,24,62),(0x65cf207a6729bd4b1c,26,29),(0x3457f3e634c8ead5b8,26,47),(0x17e7c94da969b22171a,26,56),(0x4edd4014f241d847c60,26,61),(0xc33d77b3338939722,26,62),(0xf724211e1a022241de,28,46),(0x10b09738a7c51e77ab8,29,29),(0x708255548ef733b228,29,33),(0x35b6ce08b30bd19b444,29,44),(0xa5d406cf7111e0270c,30,63),(0x40259b478f579eab4be,31,63),(0x32e5c822401e5446df6,32,46),(0x8106158eb4e47ba51a,32,51),(0x2b4be0d8c5f58826da8,32,53),(0x2a4aee0c45a9bd52474,33,44),(0xaa6cdc3113c9b9f9c34,33,46),(0x2112316c02002b43690,33,47),(0x3efb5c634c789647f90,33,53),(0xf321f7514c7956488,38,59),(0xaa81b2f22312eaab8e,38,63),(0xe78d635d0beb5e35d,39,44),(0x45004e9db5f832079b,39,45),(0x86b39fbd723d2dbe71,39,46),(0x36a3f6a118e5819807,39,54),(0x2a952f081b25b171,39,63),(0x2d9a838a800757167c,40,46),(0xfddbb78d3bc6c07b3f,40,51),(0x187506edbf2cb4db000,40,59),(0x73a9a48b09c3d72e85,41,51),(0x22f5408920cba135e2,42,43),(0x2554c6773c7ee1863d,42,51),(0xb4d9383982112c9399,42,63),(0x22b1bc9b8777ea22ed2,43,43),(0x6868430a07b5c90fa10,44,47),(0x5dbb7e6788da3208cc,44,51),(0x3fd2b2edbf596d2dad0,44,60),(0x3e9dedd046a3873f5b4,45,50),(0x4d67d794b71b8cbc234,45,51),(0xdac172b9baedf5343f7,48,63),(0x887bf5121afff99036,51,53),(0xe1dd8ea3a3e8baf8663,54,60),(0x3a414a6802a1e57c39b,56,56),(0x65a50488a5350070e00,61,61)]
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
theorem conclusion : AffineWireTree.Solves t12899 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12899

namespace W113Vega13.C00.N12901
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12901
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12901.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x961ec44,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13b021930052d192c01290a240a1f021b0a0e3c11]⟩,⟨2,0x5659f73,0x1001010112000,[.raw 2 0x1f775ff 10 0x13b02013e0135013306]⟩,⟨2,0x4819b7,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x46444ba,0x110101211000,[.raw 2 0x35ddd7f 10 0x1370224022306013102]⟩,⟨2,0x7c9ed2f,0x1001010200111,[.raw 2 0x1f77fd5 10 0x1310201370224022306]⟩,⟨2,0x3c315b,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x560332e,0x2100100111100,[.raw 2 0x37df55f 6 0x14002012b02]⟩,⟨2,0x3e5bb58,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1360201380137012d06]⟩,⟨2,0xf142c6,0x1200100111100,[.raw 2 0x1fdf55f 6 0x14002013202]⟩,⟨2,0x60ab304,0x2110010001111,[.raw 2 0x35f7f55 6 0x13d02013902]⟩,⟨2,0x30759f2,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304012d02]⟩,⟨2,0x86edb6d,0x1101201010001,[.raw 2 0x177ddfd 12 0x13f02013901350130022308]⟩,⟨2,0x2b4a287,0x10010101112,[.raw 2 0x3df7757 8 0x130022304013f02]⟩,⟨2,0x1b40518,0x10210101110,[.raw 2 0x3df7757 12 0x13901350130022308013f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12901.length) := [(3058,0,0),(6864,0,1),(6586,0,2),(6185,0,3),(6351,0,4),(6833,0,5),(7378,0,6),(6193,0,7),(5944,0,8),(6539,0,9),(6717,0,10),(5972,0,11),(7113,0,12),(0x7e1f9490,0,59),(3628,1,1),(6048,1,2),(6235,1,3),(6085,1,4),(5973,1,5),(6376,1,6),(7021,1,7),(6068,1,8),(7187,1,9),(6891,1,10),(6030,1,11),(6593,1,12),(0x18d56f39,1,54),(0x7ab5831,1,57),(3349,2,2),(6482,2,3),(6249,2,4),(6444,2,5),(6622,2,6),(6417,2,7),(6964,2,8),(6254,2,9),(6109,2,10),(6158,2,11),(6715,2,12),(0x5f948f29,2,56),(3335,3,3),(6264,3,4),(6408,3,5),(6271,3,6),(6733,3,7),(6443,3,8),(6533,3,9),(6696,3,10),(6905,3,11),(6079,3,12),(2693,4,4),(5846,4,5),(6497,4,6),(7494,4,7),(6023,4,8),(7590,4,9),(7100,4,10),(6769,4,11),(6184,4,12),(2916,5,5),(6279,5,6),(7021,5,7),(7111,5,8),(6809,5,9),(6158,5,10),(6223,5,11),(6627,5,12),(3204,6,6),(6319,6,7),(7378,6,8),(6135,6,9),(5499,6,10),(5508,6,11),(7155,6,12),(2901,7,7),(6161,7,8),(5821,7,9),(6538,7,10),(6871,7,11),(6100,7,12),(2604,8,8),(6449,8,9),(7013,8,10),(7020,8,11),(6903,8,12),(3030,9,9),(6404,9,10),(6579,9,11),(6281,9,12),(3165,10,10),(6735,10,11),(5874,10,12),(3725,11,11),(5019,11,12),(3862,12,12),(0x391c86a2,12,59),(0x1a068dd,14,29),(0x902927f,14,62),(0x24a10f26,15,59),(0x4a55ee0,17,46),(0x23aeca5,18,59),(0x10876f8,19,59),(0x6e430db,22,43),(0x1881f993,22,46),(0x3634ac4,22,59),(0x7662053,24,29),(0x16d05e7f,29,44),(0xf382634,29,45),(0x54ca419,29,46),(0x9dc0008,29,51),(0xe55f0ec,29,54),(0xf512d2,29,58),(0x5fbd0ed,29,61),(0x5c115ae,29,63),(0x696214c,32,59),(0xe6f904a,33,34),(0xbea996,33,46),(0x69bbc95,33,57),(0x325623ec,34,44),(0x1124cdaf,34,45),(0x14d11566,34,51),(0x17c13bb4,34,53),(0xa0cde4f,34,59),(0x4bcb04f,35,46),(0x3476279d,35,51),(0xb20c671d,35,53),(0x2aedd3a5,35,55),(0x687d3963,35,58),(0x4b89d29b,36,51),(0x37622047,36,53),(0x4bd5066,39,44),(0x4adf32a,39,48),(0x1ebff0,39,54),(0x42cfe67,43,49),(0x177edebd,43,62),(0x50f62efb,44,51),(0x2e8c087a,44,56),(0x1c737001,44,59),(0x32beb21,44,64),(0x6d30618,45,47),(0x27a74501,45,51),(0x601eb760,46,51),(0x2fadc2ad,46,53),(0x2585db10,46,55),(0x10ca6795,46,60),(0xe4fc585,46,64),(0x1bbc8c2f,48,56),(0x166c2cad,50,51),(0x68f5c939,51,54),(0x15e49497,53,62),(0x177c6c7e,54,56),(0x1d290898,54,59),(0xc71d3f3,54,60),(0x5928a356,54,62),(0x303199f,57,57),(0x6fdb0605,57,59),(0x29ce9cdc,57,62),(0x3052fde,57,64),(0x90bda97,59,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xed513,![9,19,8,-6,12,-13,-15,-10,-6,2,-9,17,40]),(0xa0f0c,![27,-5,1,1,15,2,-34,-3,40,-15,-28,-15,-15]),(0x7244f,![7,40,-33,-3,6,-31,-27,29,-4,30,20,1,-27]),(0x134d6b,![40,1,3,5,13,-10,-30,-11,-1,-3,-15,15,18]),(0x10fb9b,![14,-6,-6,-7,-40,-32,-11,37,-3,37,12,-1,4]),(0x3e2c8,![16,16,2,-14,-7,1,24,-5,0,-2,-12,-40,33]),(0xbd3e9,![31,13,3,-8,-12,-18,-18,1,-11,22,5,2,40]),(10856,![9,14,-19,2,12,-25,-23,14,40,3,-14,-16,-15]),(0x198ca0,![5,-5,-22,-30,36,7,18,-40,11,18,-14,6,10])]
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
theorem conclusion : AffineWireTree.Solves t12901 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12901

namespace W113Vega13.C00.N12902
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12902
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12902.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,16834,0x1100102111100,[.raw 2 0x17df55f 25 0x53e0a3d0a38053405330a2e0f2c0220021906111e15014002]⟩,⟨2,49169,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x18e92,0x1100120111100,[.raw 2 0x17df55f 29 0xf3f0a3d143b0a3805360a35192c041f041a02120210080f2d19014002]⟩,⟨2,43261,0x1001010112000,[.raw 2 0x1f775ff 10 0x13b02013e0135013306]⟩,⟨2,0x35eba,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13b021930052d192c01290a240a1f021b0a0e3c11]⟩,⟨2,0x274d9,0x1001010200111,[.raw 2 0x1f77fd5 35 0x131020a40053c01a03b0a355033282e052c02270284240284232220081e3e1d01c81b]⟩,⟨2,0x22931,0x1101201010001,[.raw 2 0x177ddfd 12 0x13f02013901350130022308]⟩,⟨2,56913,0x110101211000,[.raw 2 0x35ddd7f 35 0xa40053c01a03b0a355033282e052c02270284240284232220081e3e1d01c81b013102]⟩,⟨2,0x20be3,0x2110010001111,[.raw 2 0x35f7f55 6 0x13d02013902]⟩,⟨2,17526,0x10210101110,[.raw 2 0x3df7757 12 0x13901350130022308013f02]⟩,⟨2,56689,0x10010101112,[.raw 2 0x3df7757 8 0x130022304013f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12902.length) := [(2873,0,0),(4699,0,1),(4487,0,2),(4784,0,3),(4503,0,4),(4085,0,5),(4845,0,6),(5369,0,7),(5528,0,8),(5794,0,9),(4797,0,10),(4795,0,11),(5300,0,12),(2824,1,1),(5178,1,2),(4971,1,3),(5818,1,4),(5254,1,5),(4726,1,6),(4588,1,7),(4893,1,8),(4699,1,9),(4862,1,10),(5272,1,11),(4947,1,12),(0xcb130,1,44),(0x7d856,1,57),(2406,2,2),(4585,2,3),(4540,2,4),(4329,2,5),(5702,2,6),(5422,2,7),(5204,2,8),(5773,2,9),(4928,2,10),(4516,2,11),(5533,2,12),(0x1df83f,2,35),(0x1b93e5,2,56),(2280,3,3),(4417,3,4),(4253,3,5),(5547,3,6),(5533,3,7),(5496,3,8),(5710,3,9),(4881,3,10),(4245,3,11),(5256,3,12),(2518,4,4),(4226,4,5),(5434,4,6),(5236,4,7),(5683,4,8),(5707,4,9),(4728,4,10),(4242,4,11),(5263,4,12),(2169,5,5),(6202,5,6),(5720,5,7),(5769,5,8),(5673,5,9),(5022,5,10),(3608,5,11),(5025,5,12),(2365,6,6),(4378,6,7),(3979,6,8),(3885,6,9),(5324,6,10),(5854,6,11),(4631,6,12),(2288,7,7),(4487,7,8),(4227,7,9),(5148,7,10),(5686,7,11),(4621,7,12),(2406,8,8),(4086,8,9),(4969,8,10),(5621,8,11),(4430,8,12),(2130,9,9),(4967,9,10),(6343,9,11),(4962,9,12),(2566,10,10),(4780,10,11),(4905,10,12),(2100,11,11),(5743,11,12),(2679,12,12),(90544,12,29),(1156,14,29),(0x2f258,14,62),(0x68165,15,59),(0x1cffa,17,46),(0x38871,22,46),(94109,22,63),(0x1f4f7,24,56),(44782,24,62),(97095,26,46),(0x3cd17,29,44),(0x4ff71,29,46),(0x2912b,29,53),(0x400a6,29,54),(0x2760e,29,61),(0x2c189,29,63),(0x8e06a,32,53),(0xb9c51,32,59),(0x3e4cc,33,34),(96174,33,46),(61948,33,57),(0x224c9,34,44),(0xff2c5,34,45),(0x1a484e,34,51),(0x9af4a,34,53),(0x4e0df,34,59),(0x1745d5,34,64),(0x132529,35,44),(0x58ebc,35,46),(0x101e72,35,48),(0x13940a,35,51),(0xe8fc7,35,53),(0x13d921,35,58),(0x11081b,36,51),(0xc498e,36,53),(42092,39,44),(31508,39,45),(56073,39,48),(376,39,54),(513,39,64),(8167,40,59),(15653,41,59),(0x8de4c,44,47),(0x273b52,44,51),(0x1ec23,44,53),(0x231e5,44,55),(83497,44,56),(0x2563bb,46,51),(38491,46,53),(0x9e1cb,46,58),(0x7325a,46,59),(0x4444d,46,61),(0x9fb7f,47,54),(0x756e2,47,61),(0xa5005,48,56),(0x312fd,48,63),(0x866df,49,64),(0x2818e,51,53),(0x69e1c,51,54),(30757,51,59),(0x2a446b,51,64),(47488,53,64),(0xc72fc,54,56),(0x3c7e3,54,59),(0x52fba,54,60),(0xfe6eb,54,62),(0xb97ac,57,59),(0xb1483,57,62),(0xfdc88,59,64),(0xee010,61,61),(0xe145e,61,64),(0x111e99,64,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(657,![10,-40,-7,7,-33,12,9,13,-4,-10,14,-9,-15]),(1913,![40,-14,1,6,-7,-25,-24,3,3,21,-10,17,17]),(20,![18,7,-29,-1,17,5,-30,2,40,-15,-8,-22,-34]),(502,![16,-10,24,27,25,39,-34,-26,-29,-39,5,40,-14])]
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
theorem conclusion : AffineWireTree.Solves t12902 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12902

namespace W113Vega13.C00.N12904
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12904
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12904.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2c471,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404013202]⟩,⟨2,7395,0x1001010120001,[.raw 2 0x1f777fd 8 0x13602013e020104]⟩,⟨2,87857,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13b023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,45451,0x1001010112000,[.raw 2 0x1f775ff 8 0x13b020133020104]⟩,⟨2,3997,0x100120111100,[.raw 2 0x37df55f 10 0x1350134012c06012b02]⟩,⟨2,0x20268,0x110101211000,[.raw 2 0x35ddd7f 25 0xa3d053b0a350f2e142428230220021f021d041c1e15013102]⟩,⟨2,35355,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x2e307,0x1001010100211,[.raw 2 0x1f777f5 6 0x13102013e02]⟩,⟨2,30900,0x1110010201111,[.raw 2 0x15f7f55 14 0x1350131012e022302000a013d02]⟩,⟨2,0x1910f,0x1102111000,[.raw 2 0x3f5f57f 12 0x13d0203040131012e012d06]⟩,⟨2,40430,0x111021000011,[.raw 2 0x357dff5 8 0x13202013a022404]⟩,⟨2,10498,0x1201110000,[.raw 2 0x3f7d5ff 12 0x13d0201350131012e020008]⟩,⟨2,66921,0x1110012001111,[.raw 2 0x15f7f55 12 0x131012e012d020308013d02]⟩,⟨2,42096,0x101101210000,[.raw 2 0x375ddff 14 0x13d020b0401310130012e022308]⟩,⟨2,24187,0x1010010201111,[.raw 2 0x1df7f55 14 0x1310130012e022308013d020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12904.length) := [(727,0,0),(1480,0,1),(2328,0,2),(1940,0,3),(1928,0,4),(2559,0,5),(2524,0,6),(2154,0,7),(1257,0,8),(2395,0,9),(2520,0,10),(2880,0,11),(1507,0,12),(501,1,1),(1934,1,2),(1752,1,3),(1084,1,4),(2721,1,5),(2700,1,6),(2516,1,7),(1667,1,8),(2219,1,9),(2926,1,10),(2302,1,11),(1629,1,12),(0x125eaa,1,36),(807,2,2),(1984,2,3),(1458,2,4),(2177,2,5),(2186,2,6),(2514,2,7),(2525,2,8),(1929,2,9),(2522,2,10),(1536,2,11),(2431,2,12),(0x1a46a3,2,56),(972,3,3),(1600,3,4),(2315,3,5),(2348,3,6),(2360,3,7),(1919,3,8),(2177,3,9),(2524,3,10),(2202,3,11),(2067,3,12),(0x4acaf8,3,34),(318,4,4),(2576,4,5),(2611,4,6),(2848,4,7),(2120,4,8),(2034,4,9),(3112,4,10),(1624,4,11),(2113,4,12),(891,5,5),(1820,5,6),(1959,5,7),(2557,5,8),(1990,5,9),(1687,5,10),(1892,5,11),(2470,5,12),(887,6,6),(1972,6,7),(2613,6,8),(1998,6,9),(1704,6,10),(1843,6,11),(2491,6,12),(895,7,7),(2013,7,8),(2203,7,9),(1668,7,10),(2466,7,11),(2039,7,12),(339,8,8),(2647,8,9),(2587,8,10),(3416,8,11),(1294,8,12),(970,9,9),(2115,9,10),(1698,9,11),(2364,9,12),(643,10,10),(2140,10,11),(2389,10,12),(0x58a38,10,51),(0xde3a2,10,59),(369,11,11),(2847,11,12),(705,12,12),(0x20dc1,13,59),(6219,16,53),(0x4bc17,22,34),(85791,22,36),(94356,23,46),(0xbb9c4,24,56),(0x229a7,25,46),(0x199be,28,59),(0x1dfb6,29,44),(0x1c7c3,29,49),(54749,29,54),(0x25649,29,56),(64040,29,59),(0x373e0,31,46),(0x5b50b,32,46),(0xaf34e,33,34),(0x6d285,33,46),(0x4acd0,33,56),(0x30965,33,59),(0xc0318,34,34),(0xc9d5a,34,35),(0xe18d3,34,51),(0xefd8c,34,53),(0x9ceb4,34,56),(0x11852c,34,59),(0x1cbea0,34,61),(0x1e7198,34,62),(0x183d65,35,51),(0x46f57b,35,53),(0x16499c,35,54),(0x3938cc,35,57),(0x114573,35,59),(0x26ab3,35,61),(0x10d6ea,36,47),(0x1bdee3,36,53),(908,39,53),(8096,39,54),(0x5108a,43,43),(0x3432e,43,49),(0x9f5ea,43,53),(0x56325,44,46),(0x7c756,44,61),(0xf7b92,45,51),(0x38e76,46,46),(0x380ff,46,53),(0x32ad4,46,56),(0x23ad0,46,59),(0x3f105,46,60),(0x3ab2c,46,61),(0x13f3ff,46,62),(0x16ee85,47,54),(40102,48,56),(0x2037a,48,61),(0x10e301,51,53),(4554,51,59),(0xaa614,51,61),(59645,51,62),(0x42120,53,53),(0x48144,53,56),(19443,53,59),(0x996d6,53,61),(0xe7174,54,56),(0x102163,56,62),(0x615a2,59,59),(0x74fae,59,62),(0xec628,61,61),(0x66dc8,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(634,![10,33,13,13,40,-14,-14,-17,0,2,-24,10,3]),(195,![1,7,35,12,32,-9,-9,-22,10,4,-40,12,-1]),(411,![5,24,-3,-11,-2,-9,-9,7,-16,7,2,29,40]),(861,![26,15,-14,4,-3,-13,-13,5,40,-13,-10,-37,26])]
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
theorem conclusion : AffineWireTree.Solves t12904 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12904

namespace W113Vega13.C00.N12905
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12905
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12905.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x3de8b0c7254764ee59c,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013e02]⟩,⟨2,0xfb6f2524df7571b268,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13b023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x52b57fbbc7f77377f58,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1039d5f54341d734b09a,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13e02012a012901280127012614214620141a01af11]⟩,⟨2,0x1098af49a2d07eb72db4,0x1001010100012,[.raw 2 0x1f777f7 25 0x13e02053a23362833052e052d01261a210220021d02184b15]⟩,⟨2,0x402bd1c78ed26c15b3a,0x1001010200111,[.raw 2 0x1f77fd5 17 0x131020a3e053b052e0620021f021d0a0d]⟩,⟨2,0x148293354cf31adb586c,0x2001010100011,[.raw 2 0x3f777f5 8 0x13e02012e020204]⟩,⟨2,0xa94b88d9586e7a767bc,0x1001010112000,[.raw 2 0x1f775ff 8 0x13b020133020104]⟩,⟨2,0x5b4917af6d51abab222,0x112101011000,[.raw 2 0x35ddd7f 6 0x13702013102]⟩,⟨2,0x75fd70212c181e2909c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x2d5becd0a9967eaa8c,0x110101210110,[.raw 2 0x35dddd7 14 0x12c020a020106013e013b013306]⟩,⟨2,0x19d8f8b0eca57f41b15a,0x120111100,[.raw 2 0x3fdf55f 25 0x13b0130012c06053e0a32052e052b02120210040e020d1911]⟩,⟨2,0x1832ee184b7f47283724,0x1001010211000,[.raw 2 0x1f77d7f 21 0x13b020a3e0533052c02210220021d021502100a11]⟩,⟨2,0x909fe1be9266a0d9282,0x111021000011,[.raw 2 0x357dff5 8 0x13202013a022404]⟩,⟨2,0x10a3aba10c62256be56,0x11010201111,[.raw 2 0x3d77f55 33 0xf3d053a0a350a330f320a3014230a220220021d061a0a162319013e012e012c06]⟩,⟨2,0x127817ff6a03587f05a,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304012d02]⟩,⟨2,0x8080fcb4df557b9e3e6,0x111201010001,[.raw 2 0x357ddfd 19 0x53d05370a360a33061d020f020e140f013802]⟩,⟨2,0x108df306a60c421a91e,0x1012100111,[.raw 2 0x3f777d5 12 0x13d0131012d020308012e02]⟩,⟨2,0xc434eb107c795a5628,0x1210100111,[.raw 2 0x3f777d5 29 0xf3e0f3d053c053505330f310f300a2c1422061b021a02182319012e02]⟩,⟨2,0xb08b5b0c38e5062b710,0x1102111000,[.raw 2 0x3f5f57f 12 0x13d0203040131012e012d06]⟩,⟨2,0xcfa85ea4803ee304ef2,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013a02]⟩,⟨2,0x853bccf5b8b66dea398,0x110101200111,[.raw 2 0x35ddfd5 21 0xa3e0533052c02210220021d021502100a11013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12905.length) := [(0xb5763a7a30960ed8aee,13,46),(0x227892a62a7c36b7e6ec,13,62),(0x1c89403d5ecdac146f80,14,14),(0x7521305a55f163c2cd8,14,19),(0x74201ef81e07f9b8e00,14,29),(0x419f775a352bd67e100,14,31),(0xd1ab54dd03bb1bf698,14,33),(0x2cb11f26b759bb2166,14,39),(0xf33bb8a72e87f9f08,14,42),(0xad9d88217d94a0a059e,14,43),(0x102ad567c309af487f8,15,22),(0x169ffb170484f6dc80dc,15,46),(0x67fe579d4a328836852,15,51),(0x3c99ca97bc399ae768,17,17),(0x316cd418d998932c0c,17,24),(0x8d8a32637e962f66354,17,26),(0x136553a2ea0ee5fc6a32,17,44),(0x19b35c8fddaf06874c8,19,29),(0x7c58c8dfd2d39dd14e0,19,33),(0x140d3a5d92a703d00958,20,24),(0x1548cba1bd9388e1c194,20,44),(0x961e949953da1810a62,20,56),(0x3a76b427f006cb5d738,21,43),(0xa7788f5219ff9c4452c,21,53),(0xf425fee2d03594a41dc,21,62),(0x15d1196296bb15396eca,23,46),(0x2e900e52cb2d3a9145e,23,53),(0xba84d5fdb8f99be2534,24,32),(0x24b3497f99d426768dd0,24,56),(0x1c50375cf3aeb7060e64,25,29),(0x50a711bb4393a96198fc,25,62),(0xed7bdd18c8346b9688,26,29),(0x92236211e657e7f347c,26,53),(0x28a21d98c474d8c0c294,29,44),(0xe7befc5316e0faf146c,29,60),(0xe2f6b8ebc1caf106b9c,30,53),(0x1dd4f493a4a300d009cc,31,51),(0x13ce57fffab90a36070c,32,61),(0x1d6426c1668fd623da8,33,33),(0x6584887596881451a0f2,33,46),(0x1bf0b7fdc62b9ec0994e,33,53),(0xef41ded717127f5ee44,34,38),(0x9cc8e9209c33b57d60a,34,39),(0x9e55ea04373ae0ea9cc,35,38),(0x3f267f1cfb258046b2,35,40),(0x580e2d5e2530cd78cd9,38,46),(0x666b2f1021abc21cb33,38,51),(0xc0d574b7fe4fa3a20a3,38,61),(0x834dac2df5afa4cbd78,38,62),(0x24bc2380abcaf60b67,39,43),(0x10dc97eb7f69addd3045,39,45),(0xba4400ff72bce74a617,39,46),(0x17b47b03c430cf0bdb5,39,53),(0xe52d629fc76f25584,39,54),(0x3a92441eab7a9174b58,39,57),(0x140434efe30a3ad746a,39,59),(0x1b77ae92d66671b2db8,39,61),(0x358d3f6f301bec2d34e,39,62),(0x9cebd012f8216d0878,40,51),(0x201630dd14d8c57dee6,41,46),(0x9aae1d8ff6562cae663,41,51),(0x1d2cfee870f9e78de1d,41,53),(0x14c3700b9959a4ca914,41,59),(0xffffb5878dfcba3af2,41,62),(0x30d86111e7efcb52ca,42,43),(0x26113db8ccc90cfd22b,42,53),(0x2ddb0d9a6d9cb3c9108,42,61),(0x71b3cba709eccaae552,43,43),(0x77a2fdc85eb41ea48d2f,45,51),(0x11338fc115af251fe07b,61,61)]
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
theorem conclusion : AffineWireTree.Solves t12905 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12905

namespace W113Vega13.C00.N12906
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12906
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12906.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x93e6204f07117fb0d934,0x1001010201101,[.raw 2 0x1f77f5d 33 0x13b01330131060f3c0a3b1e380a35142e0f2c142450230220041e1e1d04193219]⟩,⟨2,0xf3b0a5be0b5702abd0232,0x1001010200111,[.raw 2 0x1f77fd5 10 0x1310201370224022306]⟩,⟨2,0x3ae19b3548844d0f35512,0x1000120111100,[.raw 2 0x1fdf55f 23 0x53c053b0a380a36052e052c0421021f04181413013202]⟩,⟨2,0x9889e86884b495e678798,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13902012d020304]⟩,⟨2,0x2c60a3f781f5d720a8fe2,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304012d02]⟩,⟨2,0x8b163471e7b0f0e41d720,0x1002010100111,[.raw 2 0x1ff77d5 6 0x13102013702]⟩,⟨2,0x121451cbc174b3156df0c2,0x1001010121000,[.raw 2 0x1f7777f 33 0x13b0203c23c03c23103c22c0b2a042902de2405b22101fa1d6e1801b40d0cd915]⟩,⟨2,0xd3a915a9935090a552948,0x1001010211000,[.raw 2 0x1f77d7f 29 0x13b02233c463846333230232c042a01f023142106202a1d141301aa17]⟩,⟨2,0x4620f6fb9a9114c8bf776,0x1001010112000,[.raw 2 0x1f775ff 8 0x13b020133020104]⟩,⟨2,0x51b576dafd02376d12c8c,0x110210001111,[.raw 2 0x35f7f55 8 0x135020004013902]⟩,⟨2,0x3f56f00ed870325d160c4,0x110101001102,[.raw 2 0x35ddf5f 8 0x133020136020104]⟩,⟨2,0x46332cda49d8368b182a4,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xce95040ba62855ae3248,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1360201380137012d06]⟩,⟨2,0x18b11da231599ec50f0e5e,0x1020010101100,[.raw 2 0x1ff775f 24 0x13c020304012a01290128012701261421461d141a01af11]⟩,⟨2,0x525e1862b6a95de81f6f0,0x10010201111,[.raw 2 0x3df7f55 10 0x1300223040139020b04]⟩,⟨2,0x88f848c10d75a85bd901a,0x110101211000,[.raw 2 0x35ddd7f 10 0x1370224022306013102]⟩,⟨2,0x13c9a7ae183d47ef19b30,0x101101210011,[.raw 2 0x375ddf5 23 0xa380a32052f0a2c0a23061d021a02120f11013c020304]⟩,⟨2,0x1adb5c5e4dcb2fefe11da,0x110101210010,[.raw 2 0x35dddf7 33 0xf3c0a3b1e380a35142e0f2c142450230220041e1e1d04193219013b0133013106]⟩,⟨2,0x1594ca6208fa6981b17ec,0x121101010001,[.raw 2 0x375ddfd 33 0x193c323701af3601af33192c01280426018c1d0a180a0e02f715013c0203020106]⟩,⟨2,0x6d5cc31a7ff532674ff40,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020139020304]⟩,⟨2,0x35a88a0da285507200606,0x1010010201100,[.raw 2 0x1df7f5f 23 0x13c0203040a380a32052f0a2c0a23061d021a02120f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12906.length) := [(0xe4ba952b755294e7835dc,1,14),(0xf18fa0a4e5b46118ff660,1,17),(0x546d617718750e1cf3fd48,1,26),(0x1507eb2eee58903a8fd458,13,35),(0x55e91a4fecae50aa38e5c,14,14),(0x16e08bcabd816e631b608,14,16),(0xc276f4f6c0778d050c314,14,19),(0x2af9e90c0e6e6a5924504,14,35),(0x174150ec96a7aa721da0b0,14,49),(0x7383b41dd3b5d9e2a4bc,17,17),(0x42df354ebcfd97b12f3c68,17,35),(0x16a80bd6dd0939054281a8,17,44),(0x2728b3fe9c20dd173f121e,17,46),(0x9d242724ad00e8dbae220,17,53),(0xaab6657c7736bf981eb24,20,44),(0x553b7173cf0ec0f4f2f5e,21,53),(0x1283abe3678aa9cfc87054,21,60),(0x2022b66cc2d982ce579f1a,22,46),(0x1d4f67f83f3cc53d5ea9e8,22,53),(0xf467198e4f1e2dae43286,22,60),(0xd54d3fdf3c31340a42142,23,56),(0x2ba1ae21c36bfafae3fbe,23,60),(0x40dca9ad404170e6c9d2c0,24,35),(0x43a94bc83a682dcd72a44,24,44),(0x3b660128cfc1f5440655e,25,47),(0x14dc64bb55ff1f70cb87b6,26,49),(0x1c57834c9c2427c8ea1476,26,53),(0x249a11876fe907357971c8,26,56),(0xec9a8da8a4ab1a60e49ac,27,29),(0xe3a7049cd6f55ff23c83e,28,60),(0xd976c73a0671990fe2cc8,29,29),(0x14c94d4da9c906ab698ea,29,39),(0x20ed9cb4b05547dd5d40b4,29,44),(0x27ea00ec02832334eb21da,29,50),(0x13cd7c298744d97fd76b84,29,57),(0x2042e05b939f38810d53f0,30,51),(0x3d93c0738c53c4ebafe3e,31,50),(0x12bdad601318b98f4af856,31,51),(0x200de35f2920471d2a79d4,31,53),(0xb764c9fb4ef3108878cbe,32,44),(0x8d29e7ba1d6a4db86e596,32,60),(0x310032915fce9c177fa306,33,46),(0x22d02b782fa5ee081d5eb8,33,53),(0x134dce9a9caa951ebe55e0,33,59),(0x9a8beeccca75a90c3bdee,33,60),(0x142a23529895634c89e70,35,38),(0x3445549f73733df31962,36,39),(0x1126017f94e947890ad41,38,53),(0x7bc5858c7999ed7a3602,38,59),(0x2fcae60547063ff132def,39,43),(0x9d8eeefe4728c1388cb5e,39,44),(0x13161ac30aadd5ca3eeb,39,45),(0x2efc5bce6ece21ebf5036,39,46),(0x20321238a3b298b48109c,39,48),(0x47b4c46fe692d983eabdc,39,53),(0x89d235c8a413cf038c5df,39,59),(0x5e2479d30118b87cb3f24,39,60),(0x32d6c9ae070efddfffca9,40,51),(0x1f8bf4c375e66d6bbda79,40,56),(0x93d5574570d282b23d61a,40,59),(0x822413dd410334e4a3fde,41,51),(0x166f4b6ec9232cac7885a,41,56),(0x818d72306bed6003e4195,41,59),(0x629a898a2ae54f90696de,42,56),(0x49ff517e08081aecbd4d6,42,59),(0x477db4d9903478f5b58d9,43,43),(0x453e959d72929ac0c73d66,43,50),(0x11cebe160ef2e58da90e42,46,46),(0x2c6ba937e4b13fdf356758,48,50),(0x421dc3b3e1684660658c00,50,50),(0x8d96e6c7f570696ea9d92,57,57)]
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
theorem conclusion : AffineWireTree.Solves t12906 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12906

namespace W113Vega13.C00.N12911
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12911
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12911.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x279c6af2fa868ff4c66,0x110101011002,[.raw 2 0x35ddd7f 25 0xf3f0a36053305320a300f2e0a230420041d02161e15013102]⟩,⟨2,0x3b215804e27b512e1e,0x111201010001,[.raw 2 0x357ddfd 21 0x53905370f3605350a330220061d020e1411013802]⟩,⟨2,0x60b68be6592a16a180,0x110101020011,[.raw 2 0x35ddff5 10 0x13d013b013606013a02]⟩,⟨2,0x1c265982a2b6e871d30,0x111021000011,[.raw 2 0x357dff5 17 0x13202013a013801360130012e012c020d]⟩,⟨2,0x1815c8bf45f48e8c6e0,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x17eedf7a8e5804874b0,0x1001010121100,[.raw 2 0x1f7775f 10 0x13a02013d013b013606]⟩,⟨2,0x9a2a7fba31daa35576,0x1000120111100,[.raw 2 0x1fdf55f 17 0x13a013801360130012e012c020d013202]⟩,⟨2,0x43990858c2341c56bc,0x100120111100,[.raw 2 0x37df55f 10 0x1350134012c06012b02]⟩,⟨2,0x220531973c2694480c,0x100101211000,[.raw 2 0x37ddd7f 14 0x13f013901350223080131020a04]⟩,⟨2,0x2fd1a0ab8ed6a6aa0a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x60218fb363436069e4,0x1001020110001,[.raw 2 0x1f7f5fd 19 0x13602053f143d0530192d0127041f0818280f]⟩,⟨2,0x9b4503731155eb8340,0x100101012001,[.raw 2 0x37dddfd 12 0x13f02013e01390135022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12911.length) := [(0x1578d5e7c3424a5b194,11,26),(0x42157eb044a626c2168,13,63),(0x172ffe716c08efb5684,14,14),(0x66865f08244ec4f8684,14,35),(0x496708ca3ef75c95554,14,49),(0x828228cadd9290c910,14,61),(0x304c2ef15affc2b720,15,57),(0x4ae2cbadf25c402be4a,15,63),(0x5474cbd5a2e3d9e9a28,16,46),(0x27cef765cbb8fbbc4ca,17,44),(0xa73b9a799786a75728,17,61),(0x15759ca51c15040cc2c,17,63),(0x41a66643fb59469658,19,29),(0xa8af2a961e6a2a5480,19,46),(0x35a8626588d0cf50af4,19,61),(0x24eb65a037947f229a0,20,46),(0x41f2671ba314740d6a0,20,53),(0x1511e63e18f8414a270,21,34),(0x3b6ca379abb25ca059e,21,57),(0x32580e352a347bc30f8,22,34),(0x3104b5cbba944305b10,22,44),(0x4cade441d18b24ad236,22,46),(0x4389a7935479e70af42,22,53),(0xdb1feba2e2749d04e6,22,54),(0x128e4ceee83090ba8bc,23,34),(0x40cab60df6c258a190,24,24),(0x5a71247016a9b60d76,24,53),(0x366eb304baab8d55c8,24,54),(0x2bb2f2830e54b07baa4,24,57),(0x11e91b345cf90abdd1c,25,29),(0x4ec5c9c8bc46eb43dec,25,34),(0x20984eef33a79f37ca,25,46),(0xdc17180d68df2dc4f5c,26,34),(0x1032b6a527ee305247e,26,49),(0x6c8b29f69931aa845c,26,61),(0x1f48eea4ad3f679ebac,29,35),(0x4221328d6474d38236,29,39),(0x343bd6af38117cbc4b0,29,46),(0x140df51d60c12626d5a,29,56),(0x29d6163cbfd85b4e7b4,29,57),(0x60f98bbc8dec3a99d2,29,61),(0x455e49b862de3fa75e6,29,63),(0xccbdb4ac3ca20e7f0ac,32,34),(0x2e5aebef58c27c3a82,32,39),(0x81554ec16e75406bfc,32,48),(0x2a57cc40ab27e9ebe06,32,51),(0x87f0bca11745cb327e,32,53),(0x2e0488e42f6b959bac6,32,56),(0x17deb4ff3a16f9c9690,32,57),(0x45e192bda47c64e5b30,33,34),(0x5f6286ca0daa6d05a04,33,35),(0x16c0465f945c9268cae,33,56),(0x89d50a7a75901f99058,33,63),(0x94d9bd50a43fcaf39e6,34,48),(0x7738bab3949d62841e,35,42),(0x5b6c14352f1682b7b,38,57),(0x4e258c1da23f9887db,38,63),(0x2c27f75da9fa8284f1,39,44),(0x407d24f85f3f10f373,39,45),(0x57488585df0898f368,39,53),(0x6f001e9eb28575b82c,39,54),(0x3bcb595e0d7e719a351,43,43),(0x10f6ffe562c22fe67fd,43,46),(0x3191b82b125a604ff1a,44,49),(0xb0767b87fd7ef8694c,44,62),(0xfc68cad37c54ddbc2c,46,56),(0x7cd56c999e02bbb310,46,61),(0x3b6d7f9b1b077a997e,47,54),(0x28df45ba742b374a414,48,51),(0x2652b98ecb4e9e53c9f,48,53),(0x40ae1836400f34f0fdf,48,57),(0xfeac6a5f36dc9c378a,51,51),(0xa516ece8fba5c056ce,51,53),(0x1e60a51653d788d4d71,52,54),(0x28c8e477b138403d05a,54,57),(0x66c68f674d417aab955,55,63),(0xe6f5e5177b3afedb6e9,56,58),(0x6ca20e3315166402401,58,58),(0x732a6627c514edd4515,58,63),(0x1af464a27412a5b9419,59,59)]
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
theorem conclusion : AffineWireTree.Solves t12911 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12911

namespace W113Vega13.C00.N12913
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12913
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12913.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3336c,0x110101011002,[.raw 2 0x35ddd7f 10 0x13d0136013306013102]⟩,⟨2,17077,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,94793,0x110101020011,[.raw 2 0x35ddff5 10 0x13d013b013606013a02]⟩,⟨2,0x2374c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404013202]⟩,⟨2,98744,0x111021000011,[.raw 2 0x357dff5 8 0x13202013a022404]⟩,⟨2,70960,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013b02]⟩,⟨2,45880,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020139020304]⟩,⟨2,63365,0x1011010001211,[.raw 2 0x1d77f75 6 0x13e02012c02]⟩,⟨2,0x1d8b4,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1360201380137012d06]⟩,⟨2,55432,0x1001010120001,[.raw 2 0x1f777fd 8 0x13602013d020204]⟩,⟨2,77737,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12913.length) := [(11331,0,0),(23228,0,1),(23150,0,2),(22375,0,3),(23053,0,4),(22946,0,5),(23111,0,6),(22549,0,7),(22886,0,8),(23094,0,9),(22604,0,10),(23195,0,11),(22954,0,12),(11789,1,1),(23884,1,2),(23191,1,3),(23903,1,4),(22448,1,5),(22441,1,6),(22299,1,7),(22430,1,8),(22778,1,9),(21898,1,10),(23639,1,11),(23744,1,12),(11815,2,2),(23051,2,3),(23897,2,4),(22327,2,5),(22867,2,6),(21989,2,7),(22309,2,8),(22728,2,9),(22162,2,10),(23947,2,11),(23772,2,12),(11032,3,3),(22918,3,4),(23053,3,5),(23268,3,6),(22562,3,7),(23113,3,8),(23213,3,9),(22681,3,10),(23134,3,11),(22711,3,12),(0xf8073,3,53),(11778,4,4),(22146,4,5),(22658,4,6),(22572,4,7),(22208,4,8),(23289,4,9),(22059,4,10),(24006,4,11),(23459,4,12),(11467,5,5),(22967,5,6),(23625,5,7),(22947,5,8),(23041,5,9),(23605,5,10),(22517,5,11),(22301,5,12),(11227,6,6),(23482,6,7),(22953,6,8),(22917,6,9),(22973,6,10),(22458,6,11),(22699,6,12),(11277,7,7),(23631,7,8),(22351,7,9),(23581,7,10),(22098,7,11),(22633,7,12),(11482,8,8),(23031,8,9),(23597,8,10),(22499,8,11),(22279,8,12),(11142,9,9),(22876,9,10),(22729,9,11),(23336,9,12),(11770,10,10),(21789,10,11),(22132,10,12),(11823,11,11),(23863,11,12),(0x3f0785,11,35),(11605,12,12),(68313,13,35),(67236,14,43),(47264,14,49),(0x19db0,14,64),(0x32849,15,35),(89754,16,35),(43142,22,44),(0x625df,24,35),(0x38b91,27,35),(0x4306e,29,56),(49984,29,57),(0x6a089,29,60),(0x6c9bf,29,64),(0xe35d6,34,46),(0x6913d,34,51),(0xd7858,34,56),(0x541ae,34,57),(0xf27a1,34,58),(0x362606,34,61),(33712,35,42),(77262,35,45),(0x26eed,35,49),(0x148aef,35,50),(95303,35,53),(0xa281e,35,62),(50878,35,63),(6129,39,43),(8233,39,45),(12957,39,51),(12293,39,63),(29852,43,44),(0x1a78f,43,50),(0x48961,43,51),(44188,43,53),(64513,43,54),(0x3c762,44,47),(0x25b5a,44,57),(0x1f193,44,62),(0x30e6a,44,63),(0x379ed,45,49),(0x1a01aa,45,64),(0xb147a,46,47),(0x91617,46,51),(0x181a8c,46,56),(0x156c31,46,60),(0x649b1,46,61),(0x23e7a,46,64),(0xef722,47,54),(0xc55d5,48,53),(0x2ab6c,48,54),(0x2b859,49,49),(0x30970,50,62),(0x30141,50,63),(0x19cf0d,51,53),(0x877e6,51,55),(8430,51,63),(53205,51,64),(0x9729e,53,56),(0x72ad4,53,57),(0x20d59,53,58),(31206,53,62),(0x90e6d,54,56),(0xa4dd9,54,62),(0x382c8,54,64),(0x90899,55,56),(0x2acd5,55,57),(0x640cd,55,64),(0x7f51b,56,63),(0x85815,57,61),(0x98dcb,58,64),(0x59c21,60,63),(30257,62,64),(0xee9a3,63,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(446,![9,37,39,3,38,-23,-10,-27,-23,3,-38,40,31]),(32645,![2,-2,0,4,1,0,-2,0,0,-3,0,-2,2]),(629,![23,-17,-4,40,13,2,-20,-2,2,-30,2,-18,21]),(2023,![12,0,11,19,-15,-21,-20,40,-21,21,2,8,-14]),(1124,![12,19,-36,18,-5,-24,34,-13,-24,-13,40,28,3])]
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
theorem conclusion : AffineWireTree.Solves t12913 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12913

namespace W113Vega13.C00.N12914
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12914
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12914.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xa575ff9,0x110101011002,[.raw 2 0x35ddd7f 10 0x13d0136013306013102]⟩,⟨2,0xa222ddd,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404013202]⟩,⟨2,0x2251467,0x110101020011,[.raw 2 0x35ddff5 10 0x13d013b013606013a02]⟩,⟨2,0xfa91e4,0x1001010121100,[.raw 2 0x1f7775f 10 0x13a02013d013b013606]⟩,⟨2,0x171087e,0x110010201111,[.raw 2 0x35f7f55 10 0x12d0222020306013902]⟩,⟨2,0x2439156,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013b02]⟩,⟨2,0x6098de9,0x1001010120001,[.raw 2 0x1f777fd 8 0x13602013d020204]⟩,⟨2,0x4955a06,0x1001020110001,[.raw 2 0x1f7f5fd 29 0x136020a40193d05380a35052e0f2d0a2c0a2b01270e1f0618020e4119]⟩,⟨2,0x4411fb,0x1001010100112,[.raw 2 0x1f777d7 10 0x13102013d0136013306]⟩,⟨2,0x6867aa3,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013902]⟩,⟨2,0x181814f,0x1011012000011,[.raw 2 0x1d77ff5 27 0x12b0214400a3d193c1e380f330f2e322c3c230421021f04115517]⟩,⟨2,0xf2f4b,0x110210001111,[.raw 2 0x35f7f55 8 0x130020b04013902]⟩,⟨2,0x5cad355,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304012d02]⟩,⟨2,0x1de14ee,0x10010201111,[.raw 2 0x3df7f55 10 0x1300223040139020b04]⟩,⟨2,0x2cecf23,0x102101011001,[.raw 2 0x37ddd7d 6 0x13c02013f02]⟩,⟨2,0x1e44357,0x111021000011,[.raw 2 0x357dff5 8 0x13202013a022404]⟩,⟨2,0xf6dc28,0x1012010100110,[.raw 2 0x1df77d7 6 0x13f02013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12914.length) := [(0x9435b,0,0),(0x1287a5,0,1),(0x128a17,0,2),(0x128343,0,3),(0x1282df,0,4),(0x1288d8,0,5),(0x128a5e,0,6),(0x128737,0,7),(0x128227,0,8),(0x12896b,0,9),(0x128ab8,0,10),(0x12875d,0,11),(0x128911,0,12),(0x941c0,1,1),(0x1289fe,1,2),(0x1288c2,1,3),(0x1285d4,1,4),(0x128853,1,5),(0x128a2b,1,6),(0x128614,1,7),(0x127ef8,1,8),(0x128a62,1,9),(0x128aff,1,10),(0x128bc8,1,11),(0x1282ec,1,12),(0x944ba,2,2),(0x1288a2,2,3),(0x128bbe,2,4),(0x128493,2,5),(0x12852f,2,6),(0x12863c,2,7),(0x128646,2,8),(0x12863c,2,9),(0x12833f,2,10),(0x1289aa,2,11),(0x1286c6,2,12),(0x94345,3,3),(0x1287e6,3,4),(0x1287f4,3,5),(0x12858f,3,6),(0x12857a,3,7),(0x128aad,3,8),(0x128652,3,9),(0x128661,3,10),(0x1285f0,3,11),(0x128f96,3,12),(0x9368f258,3,34),(0x94455,4,4),(0x128988,4,5),(0x128769,4,6),(0x1281ca,4,7),(0x128689,4,8),(0x128920,4,9),(0x1287d5,4,10),(0x12891c,4,11),(0x128bc8,4,12),(0x9431d,5,5),(0x12865a,5,6),(0x12877f,5,7),(0x1289a7,5,8),(0x128601,5,9),(0x1284de,5,10),(0x12885b,5,11),(0x128395,5,12),(0x943a7,6,6),(0x128799,6,7),(0x1288bf,6,8),(0x12854f,6,9),(0x1285ea,6,10),(0x1288a9,6,11),(0x1283f1,6,12),(0x94562,7,7),(0x128680,7,8),(0x12877e,7,9),(0x128b4b,7,10),(0x128206,7,11),(0x128c10,7,12),(0x940f3,8,8),(0x128c56,8,9),(0x128bff,8,10),(0x128e8e,8,11),(0x1283a4,8,12),(0x9426c,9,9),(0x128341,9,10),(0x1283e4,9,11),(0x12877e,9,12),(0x941fa,10,10),(0x128309,10,11),(0x1285b5,10,12),(0x93fd8,11,11),(0x1286c6,11,12),(0x13e18ccd,11,61),(0x941f6,12,12),(0x35bfb9b1,14,35),(0x82aca6,22,53),(0x40e8d77,22,54),(0x269c9aa,26,34),(0xb144607,29,46),(0xced0bc9,29,56),(0x6b5c0cae,34,35),(0x1d15b195,34,47),(0x19ed9bb6,34,48),(0x3af36b1c,34,49),(0x2dcf3e15,34,52),(0x6157ec,34,53),(0x39c3e204,34,56),(0x19b6dfb6,34,60),(0xe53c458e,34,61),(0x91b31801,34,64),(0x9ef58c,35,39),(0x91edea34,35,46),(0x1b4ec888,35,47),(0x69f5e041,35,49),(0x11035892,35,51),(0x80a3be1f,35,53),(0x1763295d,35,54),(0x73ca3673,35,57),(0x2fa9c5,39,44),(39074,39,46),(0x676bcf,39,59),(0x18b3e90e,43,53),(0x7d96904,43,54),(0x2ef814a3,44,47),(0x131de3d2,44,57),(0x3ac1316,44,60),(0x847e7d1e,46,47),(0x1fb59416,46,51),(0x881cccb2,46,56),(0x30cfa1bd,46,60),(0x414d66b5,46,61),(0x32aeae45,46,64),(0x83bfd35,47,53),(0x28960d9d,47,54),(0x31948eb,48,53),(0x71fa3ef,48,54),(0xb780e55,48,56),(0x4ae3eae,49,53),(0x8b29019a,51,53),(0x11e8a350,51,54),(0x20e334fe,51,61),(0x6956d,51,63),(0x9e4201d,51,64),(0x44d5446c,53,56),(0x103cdfe3,53,57),(0x13cba6ae,53,59),(0x3d01a541,54,56),(0x1762bca,54,61),(0x32f67a0,56,59),(0x645f885,56,61),(0x1376775e,56,63),(0x6fedabdc,56,64),(0x129203a0,60,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4f865,![16,38,32,3,40,-16,-16,-25,-14,-9,-29,28,25]),(0x9ba17,![2,-36,14,-5,17,40,-8,-38,31,-1,-29,-6,-18]),(0x61968,![2,-33,-8,21,-8,8,8,7,13,-4,9,-40,-32]),(0x1de79,![11,23,-16,-2,30,-13,-13,12,36,-25,-40,-5,-19]),(0x62176,![35,-20,-14,35,15,-24,-24,30,-40,5,4,39,-22]),(0x40fab,![22,0,-4,-10,-16,-17,-17,34,4,-18,18,-26,40]),(97843,![7,18,11,28,18,-17,-17,-5,-32,7,-9,19,40]),(0xab2e2,![0,6,-13,33,40,-12,-12,-4,26,0,-38,-22,-29]),(0x71a79,![33,40,1,-26,-8,-9,-9,-4,28,-30,-7,-22,28]),(0x13d96b,![40,2,-10,-14,-4,-7,-7,18,-24,27,-8,-7,-21]),(0x3c97d,![15,-4,-40,8,-7,4,5,17,12,-21,11,-19,-16]),(0xee37d,![13,-20,3,28,-8,-15,-19,34,-40,7,17,-1,26]),(0x4be0a,![30,29,10,-40,-35,0,15,3,-18,-13,20,5,9])]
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
theorem conclusion : AffineWireTree.Solves t12914 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12914

namespace W113Vega13.C00.N12915
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12915
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12915.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x18f2e51215377a7ff38,0x110101011002,[.raw 2 0x35ddd7f 10 0x13d0136013306013102]⟩,⟨2,0xbdf68bf1fd1126e9f2,0x110101020011,[.raw 2 0x35ddff5 10 0x13d013b013606013a02]⟩,⟨2,0x7ba920e0451d5f3270,0x110101000211,[.raw 2 0x35ddff5 6 0x13b02013a02]⟩,⟨2,0x5efda9a0e7ce175e7e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1e30f4673ecdbd3d90,0x100102111000,[.raw 2 0x37df57f 10 0x13e020304012b020204]⟩,⟨2,0xa503ffe1a3abc83f08,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x17db894e8c7e1b7398,0x100120111100,[.raw 2 0x37df55f 10 0x1350134012c06012b02]⟩,⟨2,0xa28b7e6d4c1b669656,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404013202]⟩,⟨2,0xa0e31de598e33d94a8,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013b02]⟩,⟨2,0x370bb71e23a5293e42,0x1001010121100,[.raw 2 0x1f7775f 10 0x13a02013d013b013606]⟩,⟨2,0x9d0106b37c24f4df6,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013e02]⟩,⟨2,0xf11a878e7098cd81d6,0x1011010200111,[.raw 2 0x1d77fd5 10 0x131020a04013e020304]⟩,⟨2,0x7cca236173a53a2cd8,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304012d02]⟩,⟨2,0x1247b28d103df44b1e,0x100101210000,[.raw 2 0x37dddff 22 0x13e02012a01290128012701261421141a461601af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12915.length) := [(0x3ffe4a867038c1547e4,10,43),(0x5bc510238c46cdab35c,11,26),(0x2391d3936b5f26b29a0,11,60),(0x3e74f855e86e49e4da8,11,61),(0x97f6fc23934a53c768,14,14),(0x3f6c3ce4eb9ae66e0ca,14,49),(0x92c860b7b0a828ed7c,16,46),(0x442a81af571ee106bc,17,62),(0x2187aa4e006d86e90ee,18,46),(0x1a3c9980b97dba32bce,19,61),(0x38f133abeec5e78ff2,20,48),(0xe0aa345542ec1b2c7e,20,51),(0xeb5c926d692610f0fe,20,62),(0x244e6cc76caa4026658,21,62),(0x7d18e1ad272b6e19f88,22,34),(0x1ad5a3e0376f69ee97e,22,48),(0x33a935e9d6451d494a,22,53),(0x1dfc2dea65601207846,22,54),(0x3c4276519097aaf23b4,23,34),(0x1d79691c6d9caf38c4,24,58),(0x55bdbfc7fb94e7c79f8,24,62),(0x3cc38bb78598881b64,25,34),(0x351c586f30cf021f00,26,26),(0x1856fdf303f4f25aec4,26,46),(0x1ef2e01cc091f9da4a8,27,62),(0x1e764dba6e1a2398d76,28,62),(0x29c8d11bd23a8c50910,29,35),(0x232b2294ad566dd6f58,29,43),(0x1b893bf69d8cab47b92,29,56),(0xfaf3da898fc424fe62,29,60),(0x81f309d16d5a936832,29,61),(0x4d4f3dd7354ae83e0c,29,62),(0x739cbc96bb3ffad990,31,34),(0x181607d7fb40b0b6f2c,31,46),(0x17acc277945ed04aa4e,31,53),(0x7bcda0bb237200940,32,39),(0x28edcc603255345a24,32,47),(0xbe7925744a9e2922ae,32,51),(0x48c71e747fc1bc6478,32,53),(0x28451d0a7836f9da4b6,32,56),(0x2b5de5a45c6903c4618,33,34),(0x13c1a6d1058d889c6e,33,49),(0x17d98b5559136ed58c,33,53),(0xd67eb57e9c0da6fcb,38,51),(0x338f14a89437706c4,39,46),(0x36057c0f5e926722a8,39,53),(0x4b4532b1242be66b17,39,54),(0x141b05a66a163506cd,39,55),(0x2ee385feb7fad9f13b,39,58),(0x590cc9f54431b3363,39,62),(0x138f2b8d760c9f844f,40,46),(0xf6905922d7bd3c7ee,40,53),(0x2c7694cc47cd35f746,42,43),(0x5b334e8ead3d90d32a2,43,43),(0x3c4df4d7fd58abcea51,43,48),(0x2c08e0e27e217e01ea8,46,48),(0x3448317db19e80e66ad,46,56),(0x325f060180f110f90d6,46,60),(0x12fdb9e9fde9aa44061,46,61),(0x7296527fbe9ae69986b,47,58),(0x54c4e1628d9ff88ee8a,47,61),(0x333840ada4eafe4cfe4,48,48),(0x2d1e66e6d9f26ee5528,48,51),(0x12be42a87b8c8b44eea,51,54),(0x6fca60cb67a1ad9c861,51,55),(0x350e41fb7df2bc69e9e,51,62),(0x28b211f365e6b9e62c2,52,54),(0x73275958aac3c9df2d,52,55),(0x5d123bc6af42c5a5342,53,55),(0x18d08611982bdd7e73,53,61),(0x6f614179e9cedb7b550,54,60),(0x78f25543ec6bb3ebc2,55,62),(0xc3f9e9d570784736dc3,56,58),(0x7828f86fbb274f0128,57,57),(0x4fa52aaeb4345eb5021,58,60),(0x3c3740ba39b6c0d13de,59,59),(0x4c8812a2721501916b,60,60),(0xc90d2001420e69d83e,60,62)]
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
theorem conclusion : AffineWireTree.Solves t12915 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12915

namespace W113Vega13.C00.N12919
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12919
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12919.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x6c14b9e362b68b4c5a56,0x110101020001,[.raw 2 0x35ddffd 8 0x14002013a020104]⟩,⟨2,0x367c825520d28952cffe,0x110101010002,[.raw 2 0x35dddff 8 0x140020131020304]⟩,⟨2,0x68f814912a4ad4ef4be2,0x110201010001,[.raw 2 0x35fddfd 8 0x140020138020904]⟩,⟨2,0x2103d1821abe6fab8ec4,0x110101001112,[.raw 2 0x35ddf57 8 0x13b020304013602]⟩,⟨2,0x94f1ebce59e576dc7080,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304014002]⟩,⟨2,0x56f89bed319aea36a43c,0x1001010120001,[.raw 2 0x1f777fd 8 0x13602013e020104]⟩,⟨2,0x3d1ac0334b380e4dea2,0x1001010110002,[.raw 2 0x1f775ff 8 0x13602013b020304]⟩,⟨2,0x4ea90f58a441f65fd302,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404013202]⟩,⟨2,0xb984fc6254402afb9da,0x100120111100,[.raw 2 0x37df55f 10 0x1350134012c06012b02]⟩,⟨2,0xc164112d6bb2221f56c,0x110010201111,[.raw 2 0x35f7f55 10 0x12d0222020306013902]⟩,⟨2,0x4c9f3f652b756f8d8aa2,0x111021000011,[.raw 2 0x357dff5 8 0x13202013a022404]⟩,⟨2,0xf4397a3385c1f0b9c7a,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020139020304]⟩,⟨2,0x2a29b4f341ec553924c,0x10010201111,[.raw 2 0x3df7f55 10 0x1300223040139020b04]⟩,⟨2,0x4dd0c459c755f0fdfe38,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304012d02]⟩,⟨2,0x3738c490615b4707b416,0x110210001110,[.raw 2 0x35f7f57 27 0x135020f400f3d0a3b2339142f0421041904170415021302124117]⟩,⟨2,0xa792ca06740ca4c60aa,0x110120001110,[.raw 2 0x35dff57 21 0x135020a3d05370536052e052d0220061902171411]⟩,⟨2,0x52698f7272d144bcdd8,0x110110001210,[.raw 2 0x35d7f77 16 0x13502013f013d01390130012e02230c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12919.length) := [(0x2008c1ed700fc56d00822,1,63),(0xeed4594a216039d1aa4,10,39),(0x59155ebfa5e705c241a,13,56),(0x47e841bcf317571b21a6,13,63),(0xfd06c4501860b7130404,14,35),(0x7e8362280c305b898202,14,46),(0x62bc67a0849290c538f6,16,63),(0xe62ba59c118e0285ca78,17,35),(0x6cbe842ca921856bf086,17,46),(0x2ce2153a93db59d322100,18,35),(0x4f014e848495384a1508,18,43),(0xcf2bc72509e51e1ebb9a,18,46),(0x1d224f59b451487971c,19,29),(0xf9db98673203b069bf7a,19,46),(0x9495e3c378eeb5e001e8,19,53),(0x430a4559dcef82219428,19,63),(0x33b7522b0fb50c3e00,20,39),(0x23baf96d3d6fdd33bc8e2,20,56),(0x64adf4063c09ecd5fd88,20,60),(0x25976774ae2d272b1c748,22,35),(0x212c353f76683016a24c2,22,46),(0x2b721844fc6dcfee72a6,22,50),(0x2505fce02c96015147b0e,22,61),(0x1a3ad2e81a73f021af78,23,53),(0xa89242f547d35e6e66c,24,34),(0x1774ab648d3e13b15cb1c,24,35),(0x329698f36f7beb1c265a,24,56),(0x140feee0470e971f83f6e,25,61),(0x3238b028b0bd14a821048,26,35),(0xc8a6f96b4d618f5cbe4a,26,46),(0x5c6daed04070378813ba,26,56),(0x13ae4bcc5da09ff21a454,27,35),(0x6b406f41e98ef308e92,29,39),(0x209d5db78f0be317f8ee,29,44),(0x22b4406909f596e523b8,29,50),(0xdb1b93230e5a1ba93324,29,57),(0x50f588de824f613acb50,29,61),(0x106ce337a77cb8991730,31,53),(0x5b1bb2242981802b495e,32,61),(0xba81e505c00f73a8b136,33,46),(0x8470ad239d876f8d1ea4,33,53),(0x31cecb38728bfb95b0,34,38),(0x5d14113361a9e02d00a,35,38),(0x8d93f61298b8d590fa90,35,39),(0x3e845b1cbfe8791e1926,35,60),(0x6670f1adcb4264cff5f,39,43),(0x2030935d23dfecf700fe,39,53),(0x246ba143589de668235a,39,57),(0xad484a7c3cf60d11510,39,59),(0x1845d69a6136ad914b69,39,61),(0x1650150216158cfe6e61,39,62),(0x22efc7b3c50113b69cb8,42,53),(0x11112ee740ab14a991b09,43,45),(0x290d8abaa46c9172f5376,43,50),(0x4a66757f08c99d0c0700,43,51),(0x40cc5eaf60f2bdd9af45,43,61),(0x194cccd84bf5f9d01254a,44,47),(0xc6404044bcda4411661c,46,47),(0x4ef7cf00348e9e49328f,47,57),(0x3d77e1bdf3cac364d7a29,49,63),(0xf2dd76a65d8591796ad7,51,51),(0x3d538d32def7caafda74,51,64),(0xd3f67b708693a2a9c4a,52,54),(0x14e7f10a5aa1309a9008d,54,54),(0x1bf5659b1b85f17c7938,54,60),(0xd025d19214de673bae5c,55,60),(0x211c7b5e8992d5075691d,55,61),(0x7d6d4aed4317d2f9134bc,56,58),(0x1b062e7f64219cf32a49c,56,62),(0x1fb8e630c78dfd230ed20,56,63),(0x1ec83cfb19ac1054bfde4,57,57),(0x3c8d8c7b2a5799199c8af,58,60),(0x2f0ce394358c1239899c,59,59),(0x1cb7cf3851689dba573df,63,63)]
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
theorem conclusion : AffineWireTree.Solves t12919 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12919

namespace W113Vega13.C00.N12920
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12920
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12920.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xa2e1f0cc1b6814e58b8c,0x1002010101110,[.raw 2 0x1ff7757 27 0x14002193e283d0f370a360533052e052d01280a2402201e1d5017]⟩,⟨2,0x16f9c8bf49e7a25b8f2a0,0x1001010101210,[.raw 2 0x1f77777 10 0x14002013e013b013606]⟩,⟨2,0x1288a0bd7655613b8bd3c,0x1001020110001,[.raw 2 0x1f7f5fd 25 0x136020a40053e05370f35052e0a2c0a2b061f021e02191e15]⟩,⟨2,0x11156dce31ad94d5c5ea0,0x1001010120001,[.raw 2 0x1f777fd 8 0x13602013e020104]⟩,⟨2,0x7c229d5b547d047b1688,0x1001010110002,[.raw 2 0x1f775ff 8 0x13602013b020304]⟩,⟨2,0x10360d39ffc78fbc11c8c,0x112101010001,[.raw 2 0x35dddfd 27 0x193e283d0f370a360533052e052d01280a2402201e1d5017014002]⟩,⟨2,0x5560bc68be37bb85da68,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404013202]⟩,⟨2,0x3966c10ac9df834ec598,0x1001010111200,[.raw 2 0x1f7757f 6 0x13a02013b02]⟩,⟨2,0x4473f4ab3a3c69b0417c,0x100120111100,[.raw 2 0x37df55f 10 0x1350134012c06012b02]⟩,⟨2,0xd04310c56e01f8f1adc0,0x110101021100,[.raw 2 0x35ddf5f 8 0x13e020136020104]⟩,⟨2,0x20522433bc4c347a5aac,0x110121010001,[.raw 2 0x35dddfd 12 0x1370136012d022408014002]⟩,⟨2,0xa3f64ff79f72967dd78,0x111021000011,[.raw 2 0x357dff5 8 0x13202013a022404]⟩,⟨2,0x289ee890c271d2e9c164,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b02013e022204]⟩,⟨2,0x1c585cf25d6a14768bc,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x5726e2105d609b65669c,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304012d02]⟩,⟨2,0x37e0f1639bb24d910,0x110120001110,[.raw 2 0x35dff57 21 0x135020a3d05370536052e052d0220061902171411]⟩,⟨2,0xe91aedb1a0d44a79fa8c,0x110210001110,[.raw 2 0x35f7f57 23 0x13502193d1e3b3c39053605331e2f01280a210c195a13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12920.length) := [(0x50059169942f4cc8fff0,13,29),(0x6eaa9b8b109a30dbb9e0,13,34),(0x2a27b1338b38b72288918,15,34),(0x3349b481e0d82a3eb958,16,29),(0x1d93e3f679ce889a22fdc,16,63),(0x9560f66a62361da4be1c,17,64),(0x3d2ec7ccf90da43145dd0,18,46),(0x1118cdd6301bff41c240c,18,53),(0x5fcfceb63b564c789bedc,18,54),(0x2b240f4aa40e33e0d2e78,18,62),(0x5f9d053a6393f3303400,19,29),(0xd1eac3b874374d2b0700,19,63),(0x105f7c8afeb44903868,20,46),(0xf9e933622d161cccb4,20,57),(0x1349d9c203a7fd2facaa0,21,61),(0x1edb9727a3f70ea205078,22,46),(0x14a7776a75d1028a40404,22,53),(0x2a859d98cdaeacbdaa3f8,22,61),(0x27ceb81f0a0ca06fa0eda,23,61),(0xe6c646824bed3714b158,24,34),(0x153b6062ecf3da02c4a10,24,56),(0x8866e9bb8a8f15a027d8,24,64),(0x20714e39373015cd5ea48,25,61),(0x284aa02f44a5bd954f6d0,26,46),(0x5d5a6cc4c5f91fb47c7a,26,61),(0x18b76f55be219e8a70308,27,35),(0x37cf833e6e6908036e4a,28,57),(0xbba566050cd27996b2b8,29,29),(0x2d8384b2164d2fa8f5b2c,29,44),(0x16b611ea2d24f314b00a0,29,54),(0x26673e74e26504f2657a,29,57),(0x571aab20d012807872b0,29,59),(0x37ad1bb562f652f4f6bd4,31,53),(0x703875ad1e6011c59f62,31,61),(0x158a92ab21376d74c6198,32,36),(0x4f9d304656fa678c97c,32,39),(0x30427b5f83a8011c458f8,32,51),(0x1ed642e3d74c6f606a8e2,32,57),(0xd8e19ce78fc6b7002560,32,60),(0x19805b7c0f8d0e4188e98,33,34),(0x981771f02ad802740ac18,33,46),(0x4f52da997a3d4e9a8b978,33,61),(0xb8a25e609c0d9bebdf58,34,38),(0x2463af81e160d48b29c,34,41),(0x538794c395894d2f26dd0,34,44),(0xcca0582f0541a8cd9bf8,35,38),(0x663e62d45cb741886fe0,35,39),(0xb195d96059bf96010a8c,36,38),(0x3c1db19ad3ca350a9088,38,46),(0xe5f623918ba4f0c04a2,38,57),(0x13c223b39b3135e0ce52,38,61),(0x423b978cf3820c9f5952,39,43),(0x1d53dacf883759991afc,39,53),(0x491af51743d1b9cdc21c,39,55),(0x611a26b2c3f0921dc674,39,57),(0x83b5f26bb41de5ee5950,39,61),(0x143accb27491ef6b31d6,40,43),(0x33f5477e7131d5082c6,40,46),(0x2875540f7f7cd9ec2fb2,40,50),(0x17f130398a8677673e72,40,53),(0x353dfd1664cc13224f7b,40,61),(0x13c5ebf19faeef924edc,41,46),(0x28e2d345095da9eaa5f5,41,57),(0x102d3f5cc437d3d7590c,42,43),(0x8201dd06b1693578b2ea,42,46),(0x7212339045ac95032844,42,53),(0x424e053f28e3b43008302,43,50),(0x3b752cf52f4bc7715eaf2,45,51),(0x95b008bc6831cfd54297e,49,63),(0x2233bc21aa45f7d8bf88,50,51),(0xcbb42120d567db52078,57,57),(0xd2eb9e5e2ee5c46ee09e,58,60),(0x4d507889a869fc5816ea2,59,59),(0x14ade890f3568e82fa10e,63,63),(0x2b406d172bff934502ca8,63,64)]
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
theorem conclusion : AffineWireTree.Solves t12920 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12920

namespace W113Vega13.C00.N12923
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12923
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12923.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x10b1dcdf277b2916f3e,0x110101020001,[.raw 2 0x35ddffd 8 0x14102013a020104]⟩,⟨2,0x2797087d378d2f6c568,0x110101010002,[.raw 2 0x35dddff 8 0x141020131020304]⟩,⟨2,0x1f846b4595726bd79da,0x110101011002,[.raw 2 0x35ddd7f 15 0x141013c0130012e0223020b013102]⟩,⟨2,0x37201f984473d6b23a,0x110101011200,[.raw 2 0x35ddd7f 6 0x13e02013102]⟩,⟨2,0x14fe9f313eecd133dd2,0x110101001112,[.raw 2 0x35ddf57 8 0x133020104013602]⟩,⟨2,0xdebbb8e45fbaed723c,0x1001010121100,[.raw 2 0x1f7775f 8 0x13a020141020104]⟩,⟨2,0x3141202add14d194f2c,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304014102]⟩,⟨2,0xa3c9b180a4e0832954,0x110010201111,[.raw 2 0x35f7f55 10 0x1350223020006013902]⟩,⟨2,0x2d4eb7689be778f8538,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404013202]⟩,⟨2,0xc5b1a3a481202830aa,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304012d02]⟩,⟨2,0xb93db87e206265cef4,0x1001010120001,[.raw 2 0x1f777fd 8 0x13602013e020104]⟩,⟨2,0x125efee114a4bc6f7c8,0x1001010110002,[.raw 2 0x1f775ff 8 0x136020133020104]⟩,⟨2,0x28527b0a1ed46abd0a,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13902012d020304]⟩,⟨2,0xbbd1d192287a91496a,0x111021000011,[.raw 2 0x357dff5 8 0x13202013a022404]⟩,⟨2,0x1f2a1325c4517d4b08,0x110210001111,[.raw 2 0x35f7f55 8 0x135020004013902]⟩,⟨2,0x14b025c1a27d6003bc,0x101201011001,[.raw 2 0x377dd7d 12 0x13c0201400138012b022208]⟩,⟨2,0x766f07f86a1c6d77a,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013902]⟩,⟨2,0x1124bce1572bfecd26a,0x10010201111,[.raw 2 0x3df7f55 10 0x1300223040139020b04]⟩,⟨2,0x1c7ddf12dac00fb1392,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020139020304]⟩,⟨2,0x213224ff20a09e85be,0x110120001110,[.raw 2 0x35dff57 29 0x135020540053f0a3d053c053a1e361e330532052e012602201e194b19]⟩,⟨2,0xa7fb64093f3a1c2d9c,0x110210001110,[.raw 2 0x35f7f57 27 0x135020f410f3d053b23390533142f042104190417041504134117]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12923.length) := [(0x797b7c08339d97b2930,1,14),(0x83d572614f167b65834,11,26),(0x2023fdc9b32cce41aec,14,14),(0xe5a443293fed14904ec,14,35),(0x27a313a6fbbcd72f64,17,17),(0x936a351697575c26a04,17,35),(0x586f84f370818709858,17,46),(0x5426edc13f4dddc523a,17,53),(0x9a2bcb34c91f8656358,18,35),(0x34f76a3f87eac9417dc,18,46),(0x93dba3be5cd788c2f0,19,29),(0x110cf7415ae6af4786e,19,46),(0xb251989cc56e403860,20,53),(0x395f9c078dd32c75ebc,20,56),(0x1845f6bdf837a8be61e,20,60),(0x3e77d0f9912a88c0bec,21,53),(0xf1fa3f3752a288c8254,22,35),(0x4573552724e8cc2530a,22,46),(0x1df9cbc4ce413a484b2,22,53),(0x67dc63461640fcc5ae4,22,61),(0x31600469a4c795ff1bc,23,35),(0x1000b8145c2dc208394,23,53),(0x9aef779ed9e03ea9aa8,24,35),(0x33033558073b2b76918,24,60),(0xa3ee3c3a8865fa3538,25,34),(0x1d40136f009c94f9ab8,25,61),(0xec498cdb83c8e397ddc,26,35),(0x3496261916d8f5b6a46,26,46),(0xb337e5b07383b4aa05a,26,56),(0x1243ff4e82588c68a78,26,61),(0x36e41511f7363e864cc,29,44),(0x264085ae2ac24eb90c,29,46),(0xf2806fa5a4e39ad9c0,29,57),(0x3e9565bb4b77bd112c2,30,61),(0x62d18400c959ec4395e,31,63),(0x14a8a7e8a2a9441e19e,32,56),(0x563471fe5287c2315dc,33,46),(0xd77cd5febd8b0995864,33,53),(0x8702bfd7581798a022,34,39),(0x15ff6c074e1163ea304,35,39),(0x4a853a9745cb251d38,35,40),(0x6232fe5f7af3ad6d8c,35,42),(0x3e339b44984d84678,39,39),(0x44648f8ebeb167dd24,39,51),(0x6a22fe61a07d0e4e72,39,53),(0xa59716ed8dedf8f072,39,64),(0x59bbc5088f5e628306,42,53),(0x49ff5cf3f1600837c19,43,43),(0x433f7d3e80310d581e0,43,45),(0x67f485aa1a12a67bceb,43,50),(0x6082d290854bbe70177,43,59),(0x497817af421e9d64781,44,57),(0xfdfcf771b758173cf6,45,59),(0xc2d04d2feb048621cb,46,46),(0xc92bd12d4746dca1dd4,46,47),(0x1b34456e39f472b9d54,48,63),(0x17bd8924748b9d557e2,50,61),(0x26c76f248738fc6668c,50,63),(0x15df3c3bb38214a382,51,51),(0x525381ce375e3f87675,51,64),(0x150cf21d7abb7dd6710,53,56),(0x76b17910efb99891aac,55,60),(0x95240e0c6cfa69eab3d,55,61),(0xe43e282932176d1dc79,55,63),(0x1abbee2818ed0c713997,56,58),(0x20d7d0053052e969cf32,56,64),(0x120e155f744f18c9b98e,57,57),(0x4937bf05b641b296d12,58,61),(0x1d7689cc990a2d27b90,60,63),(0x48f82aac05294d15f4d,60,64),(0xbbc15598e1910507f6a,63,63)]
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
theorem conclusion : AffineWireTree.Solves t12923 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12923

namespace W113Vega13.C00.N12924
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12924
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12924.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1d3bbe434a91976669a50,0x1001020110001,[.raw 2 0x1f7f5fd 25 0x1360214410f40053905370f3505320a2e0c1f041e04192d15]⟩,⟨2,0x3e358ad128dd22042163c,0x1001010120001,[.raw 2 0x1f777fd 21 0x136020a4105400535052e04210220021d02190f11]⟩,⟨2,0x28557f1c69df1b708571a,0x1002010101110,[.raw 2 0x1ff7757 22 0x141021940193d19377d367d33012804266e1d02ac11]⟩,⟨2,0x9d991681d224ecdf43d2,0x1001010101210,[.raw 2 0x1f77777 17 0x141023c40053b3c361e33012a16215a0d]⟩,⟨2,0x18914af4a338cdae9f22c,0x1001010111200,[.raw 2 0x1f7757f 6 0x13a02013b02]⟩,⟨2,0x101acdb40e5dca8b082b2,0x1001010110002,[.raw 2 0x1f775ff 8 0x13602013b020304]⟩,⟨2,0x62a2ae677fe9b976c7bc,0x1001010210001,[.raw 2 0x1f77dfd 25 0x136020f41053f053c0f3b0538052e14230420021e041d1415]⟩,⟨2,0x1e981cc32cc6f7b641146,0x2001010101110,[.raw 2 0x3f77757 10 0x14102013b0136012e06]⟩,⟨2,0xe5bc8db1e55289679dac,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404013202]⟩,⟨2,0xef5e6f6bdf7703616b4,0x120100111100,[.raw 2 0x37df55f 8 0x13e022204012b02]⟩,⟨2,0xb0dbf4e445cfdfd7d920,0x2001010110001,[.raw 2 0x3f775fd 10 0x136020141013b012e06]⟩,⟨2,0xc2107a018e41ab88956a,0x110101011200,[.raw 2 0x35ddd7f 6 0x13e02013102]⟩,⟨2,0x20fc581ad61570b583c82,0x112101010001,[.raw 2 0x35dddfd 22 0x1940193d19377d367d33012804266e1d02ac11014102]⟩,⟨2,0x20b1e620623bee12cc3aa,0x110121010001,[.raw 2 0x35dddfd 29 0xf400f3f0a3c23360a350a2e0f2d052c0220081f061d04192319014102]⟩,⟨2,0xc4b95b99fc5f662e9a,0x2001010100101,[.raw 2 0x3f777dd 8 0x13d02012e020104]⟩,⟨2,0x1cab1bf088c1e87c16d6e,0x110210001110,[.raw 2 0x35f7f57 21 0x13502053b3c391e361e331e2f012a0a210c195a11]⟩,⟨2,0x1451f658923fc143c49e,0x110120001110,[.raw 2 0x35dff57 29 0x135020540053f0a3d053c053a1e361e330532052e012602201e194b19]⟩,⟨2,0x146163cbb103470a08648,0x10010201111,[.raw 2 0x3df7f55 10 0x1300223040139020b04]⟩,⟨2,0x28a3ecb1247f8287893c,0x112011000011,[.raw 2 0x35f5ff5 10 0x1320201410140012f06]⟩,⟨2,0x68c39246eaa2474a60cc,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304012d02]⟩,⟨2,0x1451f658923fc143c49e,0x120010101110,[.raw 2 0x37f7757 12 0x1350223040140012f012b06]⟩,⟨2,0x80dcd0e7bfce681fc0e4,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020139020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12924.length) := [(0x1a7f7b516965cb7872f00,13,18),(0x1c4c8cce80941d2b0551c,13,19),(0xb5759339ed9106b9b274,14,14),(0x1af0eb7e15ccc7d6442b8,14,22),(0x110d0c8c0eec58014c954,14,45),(0xb369b63dcf56bb6d0a3c,16,26),(0x11fa56d99fdd8e22e7afc,16,33),(0xcb339f75b67d8ca5ae2c,17,34),(0x65e6f2fa7510633229f68,17,44),(0xa148c9106bd097a50f40,18,35),(0x4022f53e8d20f3de7bf68,18,46),(0x26ef7ddd9d0193085438e,18,54),(0x23234875e3a28f596685a,18,64),(0x3d5bc3648c110fbd4ba34,19,58),(0xa96d6258c98883be7dd50,19,64),(0x1e0d44c245f5aaf596880,21,61),(0x44c317845f1ad412deb62,22,45),(0xf0291d9244181ec69a82,22,46),(0x1e955e8cb827ee228d4c0,23,61),(0xb0674d3516d4f3284618,23,64),(0x5eaf658b6b482ab4bfb8,24,44),(0x3276493af969e6c76609c,25,61),(0xdf2be7c72e26b3d68cf8,26,26),(0xa39588d53934e84cf6dbc,26,46),(0xb38ff77f4083c4ae65b98,26,61),(0x1e41c0cb16a0e523e19f0,26,65),(0x20bd1db62952b6473e3fc,27,63),(0x17d185e51b6f4a318566a,28,44),(0xff1d4ed09379ed06d9c0,28,64),(0x95b799f4b486b47b748c,29,41),(0x3a0bfb3676c2de07cb278,29,44),(0xc1a29f05d982004c46d0,30,46),(0x5c1929fd5bb6bf2647ba0,30,61),(0x1d882143fc7ba781e648c,30,63),(0x14eea6f21943233634542,30,64),(0x7d3a24b13a7d4ab7797ec,31,45),(0x65848ac48733f34c96bc,31,51),(0x1680aa0a330d2c57d140c,31,63),(0xb2ff01a3639cceef5864,32,44),(0x283b35e7381e60b2a5d86,32,46),(0x12679210464d15ecb65e0c,33,46),(0x385ee5aff4ab8588c6734,33,61),(0x1e91e9d2abf6b1844181c,33,64),(0x1e9f1e13f85f6182b9b5a,35,38),(0x90da41f232a6694aee3c,35,39),(0x5bd22f08b3e467ac6fdc,35,40),(0x7de2a05a688cdd8c310,36,38),(0x15106f5743a46c66c14f,38,60),(0x114cec17dcc8d44793cb9,38,63),(0xca22609c7a552dc261d1,39,57),(0x64e4d5e59fa6087da5db,39,61),(0x60701f5ebbf217ec15d0,39,63),(0xc93740fa267519b6a8ad,40,46),(0x698906044a983827ea6,40,50),(0x639d28f8e671dca996b0,40,54),(0xb3fb735bc506085922e8,40,60),(0x8816ec676b1440dc772d,40,61),(0x7c985d513690532761cc,40,63),(0x24583683366820a35ce,41,54),(0xbb6948d89b4c85ee9d89,41,61),(0x14b1da58d1036becfec21,42,46),(0x8de98d9f1de2de6ed080,42,50),(0x103d3d109216ee5c65da4,42,53),(0x5dacc9985b5df57f845e,42,64),(0x1e7ae1fa7a767d98a1bef,45,51),(0x51d8ca47674ec7b21b9f6,50,50),(0xfe008753241cefcf19b7,57,57)]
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
theorem conclusion : AffineWireTree.Solves t12924 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12924

namespace W113Vega13.C00.N12925
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12925
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12925.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x8aa44717f969ec4f8,0x1001010111200,[.raw 2 0x1f7757f 6 0x13a02013b02]⟩,⟨2,0x6a04b25d2aff72da,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013b02]⟩,⟨2,0xbee97a5ced19f6d78,0x110101011200,[.raw 2 0x35ddd7f 6 0x13e02013102]⟩,⟨2,0xe48cc02504dded756,0x1001010120001,[.raw 2 0x1f777fd 8 0x13602013e020104]⟩,⟨2,0x7fc3929a3fddd3b68,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x9279899cb9395c7e,0x1001010110002,[.raw 2 0x1f775ff 8 0x13602013b020304]⟩,⟨2,0xc106c63b1526c4406,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404013202]⟩,⟨2,0x6afcc64d8d76b904e,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013902]⟩,⟨2,0x546ea3cb9a622e1d2,0x1001010100211,[.raw 2 0x1f777f5 6 0x13102013e02]⟩,⟨2,0xfcba26c94b4c65ce,0x110010201111,[.raw 2 0x35f7f55 27 0xa4014350a340a33192d282328220421021c021a02102d17013902]⟩,⟨2,0x5691fd5866313bd12,0x111201010001,[.raw 2 0x357ddfd 28 0x53f373e413d0f370f360a33052e052d052c0228361d018c17013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12925.length) := [(0x336faa0fb15a758876,1,57),(0x46ccdc8f4e50362f4,11,29),(0x201073a5e7d406a5da,13,46),(0x1cf8ce20f156f473e6,13,61),(0x2f0c6b1151b96baad6,13,64),(0x2903946fec1acd784,14,29),(0x586b99ab0aa84086,14,39),(0x1dd7a9252331130ac,14,46),(0x56deb0fe914ad4b82,14,53),(0x1375a14bdcd7121b08,14,61),(0xf2864df4acb4baa3c,14,64),(0x457d398c1d63728ae,15,64),(0xd48ca0690b4aae220,17,34),(0x12cd88b7553da997ac,17,53),(0x2f475c12c4ded51b4,17,57),(0xea0a84ec022aadd80,19,46),(0x2ce24a85d89ffdbe0,21,46),(0xb9f33ee64d3adbdd0,21,53),(0x103a844b105863b82a,22,44),(0x180c31153509734c9c,22,53),(0x1f61e413d66c7cb50,24,24),(0x85e5b60f1c5f6064c,24,64),(0x28067b31d6c16f8c4,25,46),(0xa00f2cc49c206718,25,61),(0x202f3b03ca532a41d4,26,34),(0x245f71dc32cadbb388,26,46),(0x67d372860d8dc1506,26,53),(0x1c2e78751b652ffeaa,26,64),(0x4d368492e7a9c7234,29,29),(0x1dd15da38cd31d6ac8,29,44),(0x465096876ab38c8e26,29,64),(0xfd89010564a14b03a,31,61),(0x160467262c5b22f5e,32,46),(0x325e071575d782d22e,33,46),(0x5a52cea75c71a3e76,33,64),(0x29c266fa30ab421d04,34,44),(0x63548018dd61bf4cc8,34,56),(0x55f6313a57798367a0,34,58),(0x34cbdd6da718e763ae,34,60),(0x594919c9a502220ba0,35,35),(0x8f9de6a6542a7e994,35,39),(0x3189a5ab33a8b49974,35,46),(0xb9020ee3e21ce13fa,35,50),(0xadd8588d5c53980b4,35,51),(0x5819f52aff7f0e,39,39),(0x1a4f415c9cadc648e,39,46),(0x149fc14c1cc773311,39,59),(0xca600844b37cee19,41,61),(0x1f59a94cc1a2ddfb03,43,50),(0x1492c6ba050928e557,43,53),(0x29256feec672eb0844,43,61),(0x63e751f7e96ba7578,43,63),(0x10dccd9e3d75285120,44,47),(0x1b44eade18e080b98a,44,55),(0x31e277cb400ccb8ec,45,61),(0xfb8f1d692f5dc4231,45,63),(0xe8ae75f6d4d524c3,47,60),(0x56d24b66aaeaa19da,48,60),(0x564cf7e4161aa18ab,48,61),(0x26da415599138b98ec,48,64),(0xcfa870e86fbef76d9,49,53),(0x18aaa61c473dd5d88d,50,50),(0x1572562754eae778ba,50,51),(0x24a38cdd388aeafd2c,50,63),(0x1cb032288a81768b07,51,53),(0x3a442fb47372f9161b,53,56),(0x1008467829f72e0430,53,64),(0x2063e83f1458f28b2d,54,55),(0x9b0ae9209b0512570,55,60),(0x1435472a5c47948587,56,57),(0x3df7df72d54796386e,57,57),(0x26e50f354a1637ae00,57,58),(0x2d2c3d95484a781301,58,60),(0x3508dc053b1c3d7fc2,58,64),(0x1f87a2f42022da78c2,59,59),(0xb5943f2b375f8b56a,60,62),(0x1c8b8569725e91bf51,60,63),(0x244e4a8ba21659da5c,61,61),(0x70719b1e3050fad7ca,61,64),(0x26b78aa4ab8e39b01,62,63),(0x444c7fbc07537ab01c,63,63)]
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
theorem conclusion : AffineWireTree.Solves t12925 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12925

namespace W113Vega13.C00.N12926
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12926
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12926.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xbae333e7344549c2bdf8,0x1001010111200,[.raw 2 0x1f7757f 6 0x13a02013b02]⟩,⟨2,0x3c1cdc02b2eb229b8080,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013e02]⟩,⟨2,0x27bf4909f60bf560fb82,0x2001010100011,[.raw 2 0x3f777f5 8 0x13e02012e020204]⟩,⟨2,0xde8159f017b6005ad9bc,0x1001010100012,[.raw 2 0x1f777f7 25 0x13e02053a23362833052e052d01261a210220021d02184b15]⟩,⟨2,0x3b1fc302dbbb07944fa,0x1001210111000,[.raw 2 0x1f7757f 10 0x1390135013406013b02]⟩,⟨2,0xfb31c782685ede24768,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2b18bfbed323f25b6f7c,0x110121011100,[.raw 2 0x35ddd5f 25 0x53c0a3705360a3505300f2e1e2d062004190a181e15013e02]⟩,⟨2,0x74c03e6838f02f4662,0x112101011100,[.raw 2 0x35ddd5f 8 0x137020204013e02]⟩,⟨2,0x3898b9fcfa56a1a13840,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x51a2f8a5dcea36d17fc8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404013202]⟩,⟨2,0x2a593dd72f675ae59c7e,0x1010010201111,[.raw 2 0x1df7f55 16 0x1310130012e022308013e0137012c06]⟩,⟨2,0x8c7024581ae98cdf870,0x111021000011,[.raw 2 0x357dff5 8 0x13202013a022404]⟩,⟨2,0x3ccfc4b0e6b5f231b538,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1360201380137012d06]⟩,⟨2,0xd875f8381c86af27362,0x1011010200011,[.raw 2 0x1d77ff5 10 0x13e020a04012c020304]⟩,⟨2,0x342ad90bb3cd077ce030,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020139020304]⟩,⟨2,0x6e588f3833ab6c45c186,0x112101000011,[.raw 2 0x35ddff5 10 0x13e013b013706013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12926.length) := [(0x15dd37fb0dcc48245b6f0,3,13),(0x660fbe2a3d2e3a3d05a8,14,14),(0x1fabb283aba8252d8080,14,33),(0x1536ea9409c4227d37b8,14,46),(0x5d05ff42e2910d75dd0e,14,59),(0x5806de74cd8728ab4328,15,51),(0xa3c87cf723c8d74cc760,15,55),(0x79714203c6cf4a187dc,17,17),(0x2c69676b680fad1e6f38,17,26),(0x3a84ffad9e3dc68b9c1e,17,58),(0xc2721f5ae5a9a8f823c,18,46),(0x3d397b9ccdd1f7bcc930,18,58),(0x1468cce72ce00716a2a2,19,58),(0x88a0a1ee53a6947190e2,21,53),(0x33a59d6d39dc110740bfc,21,62),(0x1a94ac4415913096bca4,22,50),(0x124837cc7c2580fbd9806,22,53),(0x27c3c01efcb1da452628,23,46),(0xdf23cbfa6dfe09dfddb2,23,53),(0x80cb29c1a95c7bfc45dc,23,61),(0x474713ba5e35de894770,24,32),(0x47b6a7476383427f0ef2,24,51),(0x5e0db87b58408be098e,24,57),(0x5836e4ff672a5fdf8504,24,61),(0x67d5c4295618e9a950c8,25,35),(0xe2385ddd9f1f8b1a9000,25,55),(0x2345ec31d959c6dd7facc,26,46),(0x25d108f5b77903aa05f7c,26,58),(0x263f480f04bfa93a29e,26,60),(0x1e26f59b806d8063e92bc,26,62),(0x181daf8d9bc76682a94,29,39),(0x128cd58af2edb7c7ee70,29,56),(0xb21f54e8fefc6266cf5c,29,58),(0xb655528216b68f14b5d0,29,60),(0xdeacab729f2101aadc44,29,62),(0xd15f13f8286fa7f044c6,30,61),(0xc2721f5ae5a9a8f823c,31,46),(0x32d2db42616c4e15cbe4,31,53),(0x73032313bf4b2067eaa8,32,32),(0xddcca8dcd7406923708,32,39),(0x1a0fcfcc067a4099fa6ac,32,43),(0x4e7f8e58c09da56b6508,32,55),(0xdce04297fe3bb5788566,32,61),(0x39bfc6a2ee1afbf081724,33,46),(0xf2255659c590252dd6b8,33,53),(0x2462b76bac080259f4c4,35,38),(0x27e7fc409a5dc20802a8,38,55),(0x1d85ebcf4a39b0f8d832,38,57),(0x48361bfa3e0ceb230ccb,38,62),(0xcfb09eef14bcd782dcd,39,43),(0x2c288b2f42f737cb9683,39,44),(0x8b41bb3db179d4ee78d,39,45),(0x20e820aa41bf190e56b9,39,46),(0x38e9a1286f82fa656709,39,53),(0x1099bbe66bacae8f873a,39,54),(0x9f0b9705287c673e359,39,61),(0x3b0be30b9ef09535b75,40,43),(0x1f9f08084dd3d8881a2a,40,46),(0x613c5076f4a5dc0a220,40,57),(0x1344fc02ff97772b812b,41,46),(0x1a44ef69c9211e44bac,41,51),(0x17a5197fadcdaa4c1558,41,62),(0x1efd26ef2ecbdc8d04b3,42,46),(0x1da24d70003760304950,42,51),(0x1c2412324c6234aed371,42,53),(0x71542ec8ece26bfed4,42,61),(0x2186d26639b7e4d3af322,43,43),(0x35094a72186a56390b4c,43,50),(0x2eb7b9588df19e6f703ca,45,51),(0x25c5ff7a005d2bdec4fa,47,58),(0x729a4ac091ade2e0422f,48,48),(0x8b455ce12071e86f953a,48,51),(0x3de0bddbf47566bd28d7,48,61),(0x277b6de2a848ad25599,54,55),(0x16afdec62489d3e90a150,57,57),(0xcdc3f5e7782e0125d84,57,61)]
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
theorem conclusion : AffineWireTree.Solves t12926 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12926

namespace W113Vega13.C00.N12928
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12928
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12928.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xbe40d7f8333e6,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020139020304]⟩,⟨2,0xf1e34d58658fa,0x2010010001111,[.raw 2 0x3df7f55 8 0x13d020139020b04]⟩,⟨2,0x5091a72cb8da8,0x1010010001211,[.raw 2 0x1df7f75 10 0x13d0201370131012c06]⟩,⟨2,0xed5735b3f0e32,0x1010010001112,[.raw 2 0x1df7f57 10 0x13d020132012f012c06]⟩,⟨2,0x41a93de28fbb6,0x110101000112,[.raw 2 0x35ddfd7 6 0x13b02013402]⟩,⟨2,0xc16d3825c086a,0x1000120111100,[.raw 2 0x1fdf55f 27 0xa3d0538053605350534052e0a2c0a240220021906181917013202]⟩,⟨2,0x5b499c0dbb2dc,0x110101001112,[.raw 2 0x35ddf57 8 0x133020104013602]⟩,⟨2,0x718254e7bd3aa,0x111021000011,[.raw 2 0x357dff5 27 0x132020a3d0538053605350534052e0a2c0a240220021906181917]⟩,⟨2,0x54a7044b3b6cc,0x1001010120001,[.raw 2 0x1f777fd 12 0x13602013d0137012c020108]⟩,⟨2,0xd0a613a149722,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1360201380137012d06]⟩,⟨2,0x685a10dad4f98,0x110210001110,[.raw 2 0x35f7f57 21 0x13502053b3c391e361e331e2f012a0a210c195a11]⟩,⟨2,0x4ec47d1f322c8,0x1020010101110,[.raw 2 0x1ff7757 27 0x13c020304053c05390f37323605352d33052c01261e1d020e5515]⟩,⟨2,0x7e1395eff161a,0x110101011200,[.raw 2 0x35ddd7f 10 0x13d0137012c06013102]⟩,⟨2,0x14d55c4683146,0x121101010001,[.raw 2 0x375ddfd 27 0x53c05390f37323605352d33052c01261e1d020e5515013c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12928.length) := [(0x168a4dade4e1188,1,11),(0x6bb18e90d0a458,1,14),(0x23dbce8be28228,1,17),(0x6bb3af3e1714b8,1,29),(0xc6e1c34bd0860,1,46),(0x1f5f381b3410a8,1,60),(0x406d4fa5a39a10,2,53),(0x551fcd6b55f638,3,46),(0xfa09ea5e62d87c,3,51),(0x1c9ca93e5b842d2,3,54),(0x124acf9b6038e00,3,55),(0x121c5d2ac6dde1a,3,60),(0x125ed5f6855704,11,11),(0x1af8b2affc0b0,11,26),(0x4a1b214c22542,14,53),(0x24711ef47bdf56,14,61),(0x2da922e1052b4,15,53),(0x9113d4c9cd628,17,17),(0x966fd29e0b208,17,53),(0x89d71e09e4448,17,61),(0x237c89d22d712e,22,53),(0x232845ffff164,24,61),(0x266b9dc602a56c,25,34),(0x50c6f65c31d2,25,46),(0x218f09dce7144a,25,54),(0x6b1213153c5d2,25,57),(0x99eec14d0890,26,29),(0x815e3b8aa6e00,26,46),(0x237efbc02a2778,26,53),(0x44e1bc0c333ad0,26,60),(0x4da6d212f22a8,29,29),(0x42c0bba65c65ce,29,44),(0x3ec60835e56fae,29,54),(0x92b8a07c98da6,29,56),(0xcc299e450556c,32,55),(0x1c7ac0a2a26440,33,46),(0xb0b2a0385992a,33,60),(0x6842c5c2b6f6d8,34,44),(0x27231e96cf776e,34,53),(0x44e85a9c440c36,34,61),(0x1eac7d66c0e96,35,40),(0x218e65e2c57d6a,35,43),(0x61733cf1cbaf36,35,46),(0x6962849805a3a0,35,54),(0xaffe4c8cda2622,35,55),(0xc93ec1985144f8,35,60),(0x10d9045f08be370,36,36),(0x88b6f31936ec4,36,48),(0x35239f3bcf45c6,36,50),(0x5a03c7d656a256,36,54),(0x18b9ae0b6bd3,39,39),(0x331b9484f81a8,39,44),(0xefb62f6d79c,39,58),(0x37257bc509a9a,39,60),(0x13268f666beeb7,44,46),(0x30fe7bb754626e,44,53),(0x96cdeb64fb87ef,44,60),(0x1820a225ba9ea1,44,61),(0x96254c3467912,45,60),(0x4fc7539c3b7d59,48,48),(0xf34860cd0be199,48,55),(0xf466f670a01be5,48,60),(0x156ed7d3044703,49,53),(0x89eeb44b972967,50,50),(0x93dba138acb52c,50,51),(0x6e34870d81263,50,56),(0x14b7483916b87f,50,57),(0x745782f40ff68e,50,60),(0x5029d1fbdbfd48,51,53),(0x13907e01762f96,51,56),(0xfa44e565b28bf,51,61),(0x3a1bcac48091a9,52,54),(0x27129cf7936160,53,54),(0x2e5367ca22a40d,53,58),(0xaa53ca110a562,53,61),(0x36c64459fcc7a0,54,61),(0xee1b6169c6dc5,55,55),(0x20cb5438968787,55,57)]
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
theorem conclusion : AffineWireTree.Solves t12928 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12928

namespace W113Vega13.C00.N12931
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12931
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12931.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,44833,0x1000120111100,[.raw 2 0x1fdf55f 17 0x13a013801360130012e012c020d013202]⟩,⟨2,85148,0x2110010001111,[.raw 2 0x35f7f55 6 0x13f02013902]⟩,⟨2,90805,0x1210010001111,[.raw 2 0x1df7f55 6 0x13f02013d02]⟩,⟨2,85328,0x110101000112,[.raw 2 0x35ddfd7 6 0x13b02013402]⟩,⟨2,0x21a9b,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020139020304]⟩,⟨2,64591,0x110101001112,[.raw 2 0x35ddf57 8 0x13b020304013602]⟩,⟨2,29367,0x1010010201111,[.raw 2 0x1df7f55 36 0x1913f01ff3c6e3837340191337d305a2f232e032802e82334213a19421604a11b013d02]⟩,⟨2,77243,0x1001010111200,[.raw 2 0x1f7757f 6 0x13a02013b02]⟩,⟨2,49372,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013b02]⟩,⟨2,22709,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1360201380137012d06]⟩,⟨2,15979,0x1001020111001,[.raw 2 0x1f7f57d 10 0x1340201390135012d06]⟩,⟨2,25291,0x1001010110002,[.raw 2 0x1f775ff 8 0x13602013b020304]⟩,⟨2,92923,0x110101211000,[.raw 2 0x35ddd7f 12 0x13d0130012e022308013102]⟩,⟨2,32017,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304012d02]⟩,⟨2,0x23c4f,0x1010010201110,[.raw 2 0x1df7f57 29 0x13c0203041e3d0f3614330531052c1422041f061d021a041904122d17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12931.length) := [(1202,0,0),(2742,0,1),(1692,0,2),(1986,0,3),(2745,0,4),(2659,0,5),(2331,0,6),(2275,0,7),(3803,0,8),(1489,0,9),(1909,0,10),(1357,0,11),(2604,0,12),(1566,1,1),(2560,1,2),(2016,1,3),(2983,1,4),(1849,1,5),(3067,1,6),(1849,1,7),(2039,1,8),(1671,1,9),(1587,1,10),(3171,1,11),(4208,1,12),(0x3104e6,1,46),(0x955b9,1,54),(0x1d0add,1,60),(1850,2,2),(2696,2,3),(2727,2,4),(2303,2,5),(2283,2,6),(1799,2,7),(1443,2,8),(3539,2,9),(2307,2,10),(3307,2,11),(2582,2,12),(0x4ac8f1,2,53),(1413,3,3),(2181,3,4),(2745,3,5),(2033,3,6),(2507,3,7),(2237,3,8),(3123,3,9),(2857,3,10),(2287,3,11),(1532,3,12),(0x353a61,3,46),(0x3118aa,3,53),(0x71a587,3,54),(0x35c858,3,55),(0xff56e,3,58),(0x5eef1,3,60),(1117,4,4),(1752,4,5),(2560,4,6),(2652,4,7),(1648,4,8),(2724,4,9),(2280,4,10),(3334,4,11),(2827,4,12),(1185,5,5),(2296,5,6),(3082,5,7),(1858,5,8),(2880,5,9),(3082,5,10),(2560,5,11),(1589,5,12),(1231,6,6),(2260,6,7),(3372,6,8),(1976,6,9),(1984,6,10),(2004,6,11),(2437,6,12),(1105,7,7),(3220,7,8),(1882,7,9),(2418,7,10),(1438,7,11),(2201,7,12),(793,8,8),(1340,8,9),(2642,8,10),(2956,8,11),(3437,8,12),(1886,9,9),(2864,9,10),(2914,9,11),(1981,9,12),(1486,10,10),(1800,10,11),(1447,10,12),(1185,11,11),(2517,11,12),(1336,12,12),(55602,14,29),(37092,14,53),(0x37160,22,53),(0x1b381,25,51),(0x24e62,25,60),(98858,25,63),(38200,26,34),(0x308cb,26,60),(98261,29,44),(0x452c6,29,45),(0x42041,29,58),(0x1bb43,30,60),(86418,31,60),(4572,33,39),(19857,33,53),(8625,33,55),(0x3c379,33,60),(0xd0f9d,34,45),(0x1eb25a,35,35),(17539,35,39),(0x432df,35,46),(0xc29d5,35,51),(0x81d2f,35,53),(0x13a4df,35,55),(0x5a2f7,35,62),(0x82ae5,35,63),(0x9fbac,43,45),(0x1da9e,43,46),(0x49272,43,48),(0x36bdf,43,50),(0x3923c,43,54),(0xd3bd9,43,60),(0x68c6b,44,51),(0x2a04c,44,55),(10842,45,47),(0x28172,45,53),(0x2e307,45,60),(0x45962,46,48),(45950,46,49),(0x14d605,46,51),(0xd6025,48,50),(0x2ce71,48,51),(0x4cc9d,48,60),(43517,50,50),(52946,50,63),(0x1dc97f,51,53),(0x1fd99,51,55),(0x4d70c,53,53),(0x6b1e6,53,55),(0x5716b,53,59),(0x18f736,53,60),(0x44564,54,63),(0x79152,55,55),(0x7f3a7,55,60),(0x39dbb,56,62),(0x3676d,56,63),(0x185fd6,58,60),(0x1aa97,61,62),(976,62,62),(0x26144,63,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(830,![17,-34,-40,7,-22,17,0,25,17,-20,22,-33,-25]),(1638,![1,1,-2,-1,4,0,-4,0,-2,0,2,1,0]),(826,![13,7,-23,-7,39,-3,-40,3,-15,-3,16,10,-4]),(326,![24,28,-22,-23,4,-17,16,3,23,-40,-22,-4,30]),(819,![25,-13,-5,4,-19,-15,17,18,-40,-2,12,28,16]),(393,![11,35,5,-13,-23,-27,-9,26,12,17,3,8,-40])]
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
theorem conclusion : AffineWireTree.Solves t12931 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12931

namespace W113Vega13.C00.N12932
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12932
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12932.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,78639,0x1000120111100,[.raw 2 0x1fdf55f 17 0x13a013801360130012e012c020d013202]⟩,⟨2,5855,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13e02013202]⟩,⟨2,1259,0x110101000211,[.raw 2 0x35ddff5 6 0x13b02013a02]⟩,⟨2,0x21df2,0x110101000112,[.raw 2 0x35ddfd7 6 0x13b02013402]⟩,⟨2,36702,0x110101001112,[.raw 2 0x35ddf57 8 0x13b020304013602]⟩,⟨2,26334,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13f02012d020c020306]⟩,⟨2,75081,0x1102111000,[.raw 2 0x3f5f57f 10 0x13f020304012d020c04]⟩,⟨2,75881,0x1001010111200,[.raw 2 0x1f7757f 6 0x13a02013b02]⟩,⟨2,0x188e1,0x1110010201111,[.raw 2 0x15f7f55 14 0x135012f012d0223020c0a013f02]⟩,⟨2,74602,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304012d02]⟩,⟨2,11416,0x1010010201111,[.raw 2 0x1df7f55 10 0x1300223020c06013d02]⟩,⟨2,4155,0x1001010200111,[.raw 2 0x1f77fd5 25 0x131020f3f0f350534142e142432230220021f021d041c2315]⟩,⟨2,0x1ab56,0x1001020110001,[.raw 2 0x1f7f5fd 30 0x136022d3f193a0a384635232e2d2d02270a21141f0a19040e2803018219]⟩,⟨2,0x18dd8,0x110101211000,[.raw 2 0x35ddd7f 25 0xf3f0f350534142e142432230220021f021d041c2315013102]⟩,⟨2,49959,0x1010010201110,[.raw 2 0x1df7f57 31 0x13c0203040a3f283d233614330f310f2c142314220c1f0e1d021a0c125519]⟩,⟨2,17197,0x1020010101110,[.raw 2 0x1ff7757 34 0x13c020304053f053d0a3c14375a3605355533052e052c02263a1d0218040e01a01b]⟩,⟨2,92359,0x1110012001111,[.raw 2 0x15f7f55 10 0x12d020c020306013f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12932.length) := [(6106,0,0),(12923,0,1),(12448,0,2),(13260,0,3),(14102,0,4),(14460,0,5),(11812,0,6),(13223,0,7),(13807,0,8),(12815,0,9),(12260,0,10),(13049,0,11),(12750,0,12),(6685,1,1),(13127,1,2),(13077,1,3),(13769,1,4),(13459,1,5),(12499,1,6),(12918,1,7),(13420,1,8),(12868,1,9),(12663,1,10),(13226,1,11),(13137,1,12),(0xded2c,1,54),(0xf782e,1,60),(6829,2,2),(13234,2,3),(13260,2,4),(13164,2,5),(13104,2,6),(12873,2,7),(12831,2,8),(13601,2,9),(12908,2,10),(13425,2,11),(13256,2,12),(6540,3,3),(12692,3,4),(12742,3,5),(13484,3,6),(13163,3,7),(12905,3,8),(13185,3,9),(13364,3,10),(13085,3,11),(13180,3,12),(0x1daa7e,3,34),(0x343a2c,3,46),(0x508707,3,54),(6643,4,4),(12476,4,5),(13142,4,6),(12831,4,7),(13013,4,8),(12639,4,9),(13246,4,10),(13133,4,11),(13486,4,12),(5968,5,5),(13907,5,6),(13099,5,7),(12718,5,8),(12773,5,9),(13848,5,10),(12939,5,11),(13364,5,12),(6420,6,6),(13203,6,7),(13166,6,8),(13699,6,9),(12732,6,10),(13197,6,11),(12754,6,12),(6655,7,7),(13180,7,8),(12992,7,9),(13253,7,10),(12932,7,11),(12981,7,12),(6545,8,8),(12702,8,9),(13363,8,10),(13004,8,11),(13189,8,12),(6850,9,9),(13293,9,10),(13214,9,11),(13165,9,12),(6356,10,10),(13035,10,11),(12818,10,12),(6604,11,11),(13241,11,12),(0x3598a,11,33),(6545,12,12),(53059,14,53),(77534,16,60),(39077,18,46),(0x4fe7f,21,53),(0xac098,22,35),(10916,22,46),(0x24902,22,53),(0x3bac0,23,46),(0x72f16,24,60),(0x3bcf2,25,60),(0x3db9c,26,46),(48320,27,60),(11243,28,46),(0x21b51,29,44),(0x1e3ae,29,45),(0x216db,29,51),(0x30068,29,54),(0x3587d,29,60),(41884,30,46),(65817,30,60),(0x2d2dd,32,46),(0x924dc,33,34),(9031,33,39),(0x77593,33,46),(84374,33,47),(0x2fe6f,33,49),(0x964ba,33,53),(91577,34,35),(0x2f09c,34,45),(0x1768c7,34,51),(0x256df,34,58),(31510,35,39),(0x4946c,35,47),(0x401c4,35,51),(0x1c1c27,35,55),(0x4c8e1,35,62),(21246,39,46),(53504,39,53),(3631,39,58),(0x4d612,43,53),(0x4cd84,43,54),(0x40f20,44,47),(0x1f97c,44,60),(0x19c5f,46,47),(0xbb95c,46,51),(0x5627b,46,63),(0x5196c,47,54),(0xcef85,47,58),(0x52c25,48,53),(77169,50,51),(11596,51,51),(0x28bdd0,51,53),(0x1ee06,51,59),(0x15eef3,51,63),(0x9c4cb,53,58),(55641,53,60),(0x4e8de,53,62),(0x28737,53,63),(0x23b69,56,60),(0x5e5b0,56,62),(9502,60,60),(0x12eecb,63,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1125,![8,-24,-40,5,-26,11,6,27,10,-12,14,-22,-18]),(48905,![3,2,-2,-1,3,0,-3,0,2,-4,-1,0,0]),(111,![34,25,-20,-11,31,3,-30,-2,21,-40,-8,-4,2]),(714,![4,-16,36,1,-29,15,22,-17,40,-31,-36,-16,10]),(97288,![4,1,1,-1,-2,-4,3,0,-1,-1,2,0,1]),(2184,![40,13,7,-10,-20,-37,27,-2,-13,-7,22,-3,11])]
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
theorem conclusion : AffineWireTree.Solves t12932 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12932

namespace W113Vega13.C00.N12933
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12933
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12933.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x322b8d05f05a5c39830,0x110101020011,[.raw 2 0x35ddff5 23 0xa3e053c052f052e052c0a240221061d021a1413013a02]⟩,⟨2,0x17ed962d4f7bda001c6,0x110101000211,[.raw 2 0x35ddff5 6 0x13b02013a02]⟩,⟨2,0x8b8e923ee4919b29fa,0x110101000112,[.raw 2 0x35ddfd7 6 0x13b02013402]⟩,⟨2,0x16e9b56304567f537ee,0x1010010201111,[.raw 2 0x1df7f55 21 0x53e0f3c05380a3405330421041602121411013d02]⟩,⟨2,0x1703d4a6e93bcc3ec8e,0x1001010111200,[.raw 2 0x1f7757f 6 0x13a02013b02]⟩,⟨2,0xf52e9fdd762492ac0c,0x1001010121100,[.raw 2 0x1f7775f 23 0x13a020a3e053c052f052e052c0a240221061d021a1413]⟩,⟨2,0x28d0e2d5b302cfc210e,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020139020304]⟩,⟨2,0xb60197a41d1812dfae,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013902]⟩,⟨2,0x17938b566b4d4af51dc,0x1001010200111,[.raw 2 0x1f77fd5 27 0x131021e3e053d053c0f381937142f0a2e0a231422102004193217]⟩,⟨2,0x134cfec8df4891b5336,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x15b9f383ff29e9be510,0x110101211000,[.raw 2 0x35ddd7f 27 0x1e3e053d053c0f381937142f0a2e0a231422102004193217013102]⟩,⟨2,0xff01b417737f0afae,0x110010201111,[.raw 2 0x35f7f55 23 0xa3e0a350a33052d14231422021c061a02101913013902]⟩,⟨2,0x1aa111de8111d61026c,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013e02]⟩,⟨2,0x1342c138bb25670f86,0x1020010101110,[.raw 2 0x1ff7757 32 0x13c020304053e0a3d0f3c19375f365f33052e052c0226401d0618040e01af19]⟩,⟨2,0x76198e9e557abd0844,0x1010010200111,[.raw 2 0x1df7fd5 25 0x1e3e5a3c1e361e3305311e2f012a0c210a1a5a13013d020304]⟩,⟨2,0x2597dde11288d945108,0x121101010001,[.raw 2 0x375ddfd 32 0x53e0a3d0f3c19375f365f33052e052c0226401d0618040e01af19013c020304]⟩,⟨2,0x4692e1a5eada8088b2,0x110101210000,[.raw 2 0x35dddff 16 0x13e013c0137012f012c0a0131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12933.length) := [(0x9b2c78fdc9df156c690,1,14),(0x33480f5bf23f5e8ab6c,1,29),(0xab011f43f9cb746fe0c,1,33),(0x2b888c200926e111488,11,17),(0x108ce305d35b0985bb10,11,26),(0x2bd8bc541eae21e9bbc,11,33),(0x1c707cd3929b8bdabd8,13,62),(0x5ffa7cf8ae794edc34,14,14),(0xec2f3a58ab36e036d0,14,26),(0x2d8109671772351193a,14,62),(0x2eb494df55cccba4796,16,46),(0x730e3347da56a5f118a,18,46),(0xc51ecc62c3a75e5c8a,18,60),(0x361c6cd89a52ec877f0,19,35),(0x2046d31e45cfb30ad4a,19,46),(0x9eb11599c32aca904e,20,51),(0x54ff94c03f25943eeb6,20,60),(0x1c2314ae0889d35e292,20,62),(0x328b196abfc3ed91c82,22,46),(0xbdae0384d55fb03e6b4,22,47),(0x14fd043ae1f3453a8106,22,62),(0x771460020321436fc2,23,60),(0x2bc45be7bea834c30d6,23,62),(0x2df25f46cf48f1dbf54,24,24),(0x23d7fd703bfd8e9acdc,24,51),(0x2e81e950a73d6afc09c,24,53),(0x4aa88b3ee10db202fcc,24,55),(0x643c56415068962ce3e,25,47),(0x286b9c79c1d5afcb7c,26,26),(0x456d121080d3fb81608,26,49),(0x650886a9854e295bfa0,27,62),(0x1c7cbb4f6df40b124f6,28,46),(0xd360b8a125efcc7ea4,29,29),(0x910a777079d52061c,29,33),(0x1a85bb8bb20bb9edc5c,29,43),(0x3a6a839f3070f8cbbd6,30,51),(0x1fdf075d720c5cf5ab2,30,60),(0x55bf090644e9c2226e,31,46),(0x20acf8cde1ce4557a6,31,53),(0x9fe0d3f69bc1c21296a,31,60),(0x4b43e7efd5baf29d96,31,62),(0x7662657d58f28c77bf8,32,34),(0x46fe4529a93655dd818,32,51),(0x10b8ee30ce190a283a0,32,53),(0x156518eb1c1e0793f8e,32,55),(0x14d557cdc1d16481e78,33,34),(0x81055144e47762be624,33,35),(0x9076e272ca7d085d92e,33,46),(0x210195859c0d5f1aedc,33,53),(0x2ab9413c25d627a090e,33,60),(0xa4065860b208ea37bc8,33,62),(0xc952a971a4beb7743,38,62),(0x58dfc2994f262de2d6,39,44),(0x536f3ecf04667ccaf,39,51),(0x1139b834bf580b37aa,39,54),(0x38f140d0b622723f64,39,60),(0x386b961ad25250b48a,39,62),(0x74c3b069bc640cf170,40,55),(0xf466f178288c5bbcdb,40,62),(0x5564eb1820d383e715,42,46),(0x81ca566de01aab2a40,42,60),(0xf8f124087ae0f6aa0a,48,48),(0x74030fa344383ee1ac5,48,55),(0x100e2d33942cfacf9434,51,53),(0x366dc54a4640fa346d6,51,55),(0x1a4dfcf34dc7ba5d4b7,51,56),(0x14790bf99526a091cfa,52,52),(0xc73954b2523b4093ff,53,53),(0xfefd1d7196ceb6703a8,53,58),(0x93112c69c32ee38faa1,54,58),(0xe86ddd49c8a0b49c15d,55,57),(0x696af3597d133099e1c,55,61),(0x7c6cb3a9dfca6fd7973,56,60),(0x4905de285bedcbdf10f,57,61),(0x7f016d67a696a6a314f,61,61)]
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
theorem conclusion : AffineWireTree.Solves t12933 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12933

namespace W113Vega13.C00.N12937
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12937
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12937.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x6eac7,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13a02012c0209020306]⟩,⟨2,34496,0x1010010000112,[.raw 2 0x1df7fd7 12 0x13a020132012f012c020308]⟩,⟨2,0x537ee,0x110101001112,[.raw 2 0x35ddf57 8 0x133020104013602]⟩,⟨2,90052,0x1001010110002,[.raw 2 0x1f775ff 8 0x136020133020104]⟩,⟨2,8193,0x110121001110,[.raw 2 0x35ddf57 8 0x135020604013602]⟩,⟨2,1105,0x110210001110,[.raw 2 0x35f7f57 10 0x13502012f012c012b06]⟩,⟨2,70837,0x1001020111001,[.raw 2 0x1f7f57d 10 0x134020135012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12937.length) := [(30878,0,0),(62448,0,1),(61780,0,2),(61551,0,3),(62654,0,4),(62647,0,5),(62518,0,6),(62631,0,7),(62868,0,8),(62504,0,9),(62241,0,10),(61309,0,11),(62158,0,12),(0xf5c6b,1,1),(62923,1,2),(62635,1,3),(62481,1,4),(61926,1,5),(62053,1,6),(61861,1,7),(61739,1,8),(0x3f9a93,1,9),(62421,1,10),(62652,1,11),(62285,1,12),(0x1f338d,1,17),(0x49422,1,54),(0x5c09fa,1,56),(31165,2,2),(62035,2,3),(62745,2,4),(62061,2,5),(62163,2,6),(62322,2,7),(62180,2,8),(62453,2,9),(61594,2,10),(62862,2,11),(62967,2,12),(30942,3,3),(62528,3,4),(62480,3,5),(62528,3,6),(62475,3,7),(62798,3,8),(62421,3,9),(61960,3,10),(62105,3,11),(62530,3,12),(0x20248b,3,20),(0x91551,3,29),(90767,3,39),(0x6ea574,3,46),(0x62d85,3,47),(0x357656,3,58),(30604,4,4),(61474,4,5),(62520,4,6),(62138,4,7),(62210,4,8),(62746,4,9),(62149,4,10),(62461,4,11),(63133,4,12),(31156,5,5),(62699,5,6),(62334,5,7),(62778,5,8),(62034,5,9),(62500,5,10),(62030,5,11),(62211,5,12),(30940,6,6),(62401,6,7),(61797,6,8),(61834,6,9),(62542,6,10),(62636,6,11),(61752,6,12),(31070,7,7),(62393,7,8),(62166,7,9),(62641,7,10),(61991,7,11),(61897,7,12),(30847,8,8),(61584,8,9),(62837,8,10),(62661,8,11),(61474,8,12),(31088,9,9),(61913,9,10),(63141,9,11),(62541,9,12),(0x56e4c,9,53),(0x32aa16,9,57),(30938,10,10),(62242,10,11),(62482,10,12),(30969,11,11),(62650,11,12),(30969,12,12),(12400,17,39),(28522,17,47),(0xa33bb,18,43),(0x18e80,20,29),(54758,21,57),(64691,24,29),(0x79bfe,24,34),(0x124c68,24,35),(13848,24,39),(0x985a8,24,46),(0x38b65,24,53),(0x266a7,24,55),(0x1e189,24,57),(38769,25,25),(0x3a973,25,29),(0x580c3,25,34),(0x1cd41e,25,35),(14284,25,43),(0x24bf8,25,50),(0x5ee67,25,57),(0x7937a,26,57),(0x29df9,27,57),(0x6c072,29,32),(0x688e0,29,35),(0x96039,29,46),(0x32175,29,48),(0xa401b,29,58),(0x785f2,32,35),(15661,32,39),(0xd2e17,32,53),(199,33,39),(0xeb549,34,44),(0x2efb78,34,50),(0x2605f,34,56),(0x3ed1e4,35,35),(0x1707a4,35,48),(0xcd2fa,35,54),(0x1d7e31,35,57),(0x734c2,36,43),(0x218c4d,36,58),(92622,39,44),(43928,39,53),(29914,39,58),(0x4c4ac,43,44),(0x2b25b1,43,50),(32092,43,52),(0x49bac,43,53),(0x4aa20,43,55),(0x29a8f5,44,46),(0x5eef4,44,47),(0x56c31,44,57),(0x9adf1,46,47),(0x1f301,46,48),(0x1d21c5,46,50),(0x8bbc2,46,52),(0x1aa5f1,46,55),(0x6b002,46,56),(0x702d6,47,50),(0x832a6,47,56),(0x5c004,48,57),(0x99faf,48,58),(0x20373,49,57),(0x1792f3,50,57),(0x17a5d5,51,53),(0xba6da,51,57),(0x1cedd,51,58),(0x17f666,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(406,![20,-30,-40,-2,-26,33,13,21,29,-35,21,-31,-34]),(708,![25,16,-37,-8,-12,-5,-4,20,0,-31,-40,37,32]),(32,![17,-7,13,14,-40,-21,16,-10,9,8,5,-2,15]),(1437,![32,-17,12,26,0,2,-26,-6,-40,-18,18,27,-22])]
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
theorem conclusion : AffineWireTree.Solves t12937 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12937

namespace W113Vega13.C00.N12939
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12939
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12939.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x5b0b0,0x1210010000111,[.raw 2 0x1df7fd5 8 0x138020c04013a02]⟩,⟨2,0x5c74a,0x110101001112,[.raw 2 0x35ddf57 8 0x133020104013602]⟩,⟨2,96325,0x1010010200111,[.raw 2 0x1df7fd5 29 0x5d53b03c23702933601af33042a0b28019621461d6e1607e813013a02]⟩,⟨2,12025,0x110101001102,[.raw 2 0x35ddf5f 8 0x133020136020104]⟩,⟨2,37358,0x1001010110002,[.raw 2 0x1f775ff 8 0x136020133020104]⟩,⟨2,15555,0x100120111100,[.raw 2 0x37df55f 10 0x1350134012c06012b02]⟩,⟨2,32272,0x110010000112,[.raw 2 0x35f7fd7 8 0x13802012f020604]⟩,⟨2,54855,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x136020135020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12939.length) := [(21801,0,0),(43448,0,1),(43429,0,2),(43592,0,3),(43601,0,4),(43662,0,5),(43622,0,6),(43665,0,7),(43633,0,8),(43428,0,9),(43611,0,10),(43538,0,11),(43398,0,12),(22045,1,1),(44391,1,2),(43765,1,3),(43664,1,4),(43071,1,5),(43429,1,6),(43078,1,7),(43534,1,8),(0x7f370,1,9),(43349,1,10),(43859,1,11),(44226,1,12),(0x104ed1,1,14),(0x9ec65,1,17),(0x92d17,1,24),(0x4ab1f3,1,56),(0x307fd,1,59),(22385,2,2),(43768,2,3),(43712,2,4),(42800,2,5),(43390,2,6),(42842,2,7),(43435,2,8),(44490,2,9),(43257,2,10),(43976,2,11),(44617,2,12),(11367,2,39),(0x2b0a2a,2,57),(0x493b3,2,59),(0x4a7f97,3,3),(43619,3,4),(43429,3,5),(43565,3,6),(43443,3,7),(43516,3,8),(43786,3,9),(43514,3,10),(43645,3,11),(43800,3,12),(0x60752,3,22),(0x25f9f2,3,24),(0x17ade9,3,29),(0x80a41,3,33),(0x8a0f8,3,46),(0x201fde,3,51),(21820,4,4),(43507,4,5),(43555,4,6),(43452,4,7),(43588,4,8),(43651,4,9),(43556,4,10),(43639,4,11),(43659,4,12),(59023,4,29),(22050,5,5),(43713,5,6),(44078,5,7),(43654,5,8),(43053,5,9),(43782,5,10),(43313,5,11),(42967,5,12),(21802,6,6),(43714,6,7),(43569,6,8),(43420,6,9),(43627,6,10),(43502,6,11),(43407,6,12),(22038,7,7),(43659,7,8),(43032,7,9),(43777,7,10),(43294,7,11),(42967,7,12),(21775,8,8),(43535,8,9),(43590,8,10),(43529,8,11),(43516,8,12),(22103,9,9),(43371,9,10),(43896,9,11),(44275,9,12),(0x60b03,9,51),(21810,10,10),(43465,10,11),(43340,10,12),(21863,11,11),(43933,11,12),(22198,12,12),(0x53af6,13,56),(9737,14,55),(0x69646,14,57),(0x5b67f,17,57),(0x9b108,24,46),(0x3dd7a,24,51),(0x5cd9e,24,53),(83799,24,55),(0xd1701,24,59),(0x41c3a,25,29),(0xa58be,25,46),(0x5cb30,25,47),(0x593b5,25,56),(0x61d75,26,46),(0x85f15,26,59),(0x7f68f,29,32),(0x186cf,29,33),(0x37787,29,46),(0x55c12,29,48),(0x2064a,29,50),(0x30f53,29,52),(0x53743,29,53),(0x40fb1,29,56),(0x2d6bf,32,47),(0xa1015,32,59),(26877,33,39),(0x1cafe,33,59),(0x2ae76a,35,35),(0x42343,35,54),(0x18400e,36,43),(36611,37,43),(14195,40,43),(5968,41,43),(24840,42,43),(0x11ff1f,43,43),(0x59d43,43,45),(0x9ef1f,43,46),(0x12307d,43,54),(0x13c0c4,43,55),(0x2b615,43,56),(0xb3537,43,59),(0x1c8331,45,59),(0x148172,46,46),(0x3331c,46,47),(0x262d4,46,48),(0x18e541,46,51),(0x3683fd,46,55),(0x1eb915,46,56),(0x288bd,47,48),(0x564e7,47,50),(0x1f1b2,47,51),(77229,47,56),(0x14d3df,48,56),(0xe4d58,48,59),(0x70683,50,59),(0xe877f,51,51),(0x397b93,51,53),(0x140583,51,58),(0x2aec96,52,56),(0x23b900,53,59),(0x350ad,54,56),(0x1ef778,55,55),(0x95380,55,56),(0x1849ce,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(965,![6,-26,-40,-8,-4,25,7,25,3,-28,10,-14,-32])]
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
theorem conclusion : AffineWireTree.Solves t12939 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12939

namespace W113Vega13.C00.N12941
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12941
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12941.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,69590,0x1010010200111,[.raw 2 0x1df7fd5 8 0x137020a04013a02]⟩,⟨2,0x394a4,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1380131012e06013a02]⟩,⟨2,0x30692,0x110101011200,[.raw 2 0x35ddd7f 6 0x13c02013102]⟩,⟨2,78256,0x110101021100,[.raw 2 0x35ddf5f 8 0x13c020136020104]⟩,⟨2,6887,0x120100111100,[.raw 2 0x37df55f 8 0x13c022204012b02]⟩,⟨2,53862,0x110101001112,[.raw 2 0x35ddf57 8 0x133020104013602]⟩,⟨2,7206,0x110101021110,[.raw 2 0x35ddf57 8 0x13c020104013602]⟩,⟨2,5747,0x100120111100,[.raw 2 0x37df55f 10 0x1350134012c06012b02]⟩,⟨2,40896,0x1001010110002,[.raw 2 0x1f775ff 8 0x136020133020104]⟩,⟨2,33757,0x1001010120001,[.raw 2 0x1f777fd 8 0x13602013c020104]⟩,⟨2,3041,0x110121001110,[.raw 2 0x35ddf57 8 0x135020604013602]⟩,⟨2,86151,0x101101011002,[.raw 2 0x375dd7f 8 0x13b020137020a04]⟩,⟨2,58293,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x136020135020604]⟩,⟨2,51443,0x1001020111001,[.raw 2 0x1f7f57d 8 0x134020139020604]⟩,⟨2,71921,0x110010000112,[.raw 2 0x35f7fd7 8 0x13802012f020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12941.length) := [(26742,0,0),(53094,0,1),(53096,0,2),(53062,0,3),(53277,0,4),(53413,0,5),(53570,0,6),(53314,0,7),(53229,0,8),(53156,0,9),(53239,0,10),(53059,0,11),(53044,0,12),(26788,1,1),(54103,1,2),(53390,1,3),(53184,1,4),(52913,1,5),(53312,1,6),(52639,1,7),(53130,1,8),(53850,1,9),(53121,1,10),(53637,1,11),(53823,1,12),(0x2ccf9,1,14),(0x1abf5,1,29),(4163,1,39),(0x8ecb7,1,49),(0x5483ea,1,55),(0x98121,1,56),(26656,2,2),(53775,2,3),(53861,2,4),(52634,2,5),(51918,2,6),(53298,2,7),(53092,2,8),(53950,2,9),(52865,2,10),(53941,2,11),(54308,2,12),(26683,3,3),(53059,3,4),(53177,3,5),(53422,3,6),(52969,3,7),(53252,3,8),(53532,3,9),(53275,3,10),(53465,3,11),(53473,3,12),(0x9e8cb,3,29),(0x2688e9,3,47),(0x2dfe52,3,56),(26440,4,4),(53264,4,5),(54075,4,6),(52835,4,7),(53170,4,8),(53459,4,9),(53284,4,10),(53204,4,11),(53251,4,12),(26820,5,5),(53324,5,6),(53769,5,7),(53435,5,8),(52734,5,9),(53467,5,10),(52949,5,11),(52709,5,12),(26106,6,6),(54200,6,7),(53410,6,8),(52774,6,9),(53239,6,10),(53165,6,11),(53086,6,12),(26608,7,7),(53447,7,8),(52774,7,9),(53589,7,10),(52839,7,11),(52496,7,12),(26694,8,8),(53062,8,9),(53401,8,10),(53157,8,11),(53057,8,12),(26982,9,9),(52997,9,10),(53761,9,11),(54122,9,12),(0x1b0c7a,9,35),(26705,10,10),(53168,10,11),(53019,10,12),(26814,11,11),(53833,11,12),(27083,12,12),(0x36327,13,46),(0x21420,14,46),(0x567f8,14,57),(0x27426,17,46),(0x2f4fe,17,57),(38994,18,46),(8124,20,39),(0x3b9a4,21,57),(0x23853,22,43),(0x59629,22,53),(0x291ce,23,46),(86925,23,57),(0x4298b,24,35),(0x5ef9f,24,53),(81474,24,58),(0x1f5f6,25,29),(31,25,39),(0x2e9e2,25,46),(0x47d9d,26,46),(26245,26,57),(0x29f20,27,43),(0x245ba,27,57),(91302,28,57),(74912,29,32),(0x1aa4d,29,35),(62239,29,43),(0x1c4bb,29,48),(0x2ae49,29,50),(0xba691,29,58),(0x26a00,29,60),(37267,31,43),(0x70ca2,31,46),(0x1df56,31,57),(0x654bd,32,35),(7320,32,39),(74778,32,57),(53017,32,58),(0x5da53,33,46),(0x6c733,33,57),(0x12c5e5,35,51),(0xe15cb,35,58),(0xb94e0,36,46),(78951,39,55),(25898,41,43),(0x5b08a,43,43),(0x103fa9,43,51),(0x12a61e,43,54),(0x2ef83,43,55),(0x6df59,43,56),(0x269ad,44,46),(0x13c610,46,55),(0x46763,46,59),(0x1e8a7,47,53),(0x7bd38,47,56),(0x10fe0c,47,59),(0x23bbe,51,53),(0x10599a,51,57),(0x2e1f2f,54,55),(0x1f180,55,55),(0x144f0f,55,56),(0x11f575,55,59),(0x5c0ed,56,56),(0x745ea,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(509,![9,-27,-35,-11,-4,25,17,25,10,-35,13,-24,-40]),(724,![6,11,-32,9,25,-6,-40,22,0,-3,-7,4,8]),(35668,![1,-1,0,-4,-1,-1,0,0,4,-1,-3,-2,4])]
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
theorem conclusion : AffineWireTree.Solves t12941 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12941

namespace W113Vega13.C00.N12942
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12942
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12942.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xcf6cd657426cee854a,0x110101011102,[.raw 2 0x35ddd5f 17 0x5360a33042102200218020d0f0d013c02]⟩,⟨2,0xff737db35dfc5efc0a,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013c02]⟩,⟨2,0x4fd625ea80dbb9969a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x3831037a8a8085d990,0x1010010200111,[.raw 2 0x1df7fd5 8 0x137020a04013a02]⟩,⟨2,0x281d1a89f890c89a0c,0x1011010201011,[.raw 2 0x1d77f75 29 0x1e3c0a3a0a350a340f30192e0a2b2823041d021c0c1602143219012c02]⟩,⟨2,0x8a42fd5cc9eeaecfba,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1380131012e06013a02]⟩,⟨2,0x80221c09fd87853b06,0x111021000011,[.raw 2 0x357dff5 23 0x132020a370535053405300a2e052c0220021906181413]⟩,⟨2,0xb11de94a544b2e9198,0x1001010110002,[.raw 2 0x1f775ff 8 0x136020133020104]⟩,⟨2,0x6f3314d8dfb78a16c4,0x210010000111,[.raw 2 0x3df7fd5 19 0x13802053c1e3a19341e2e01270a130c11550f]⟩,⟨2,0x8cfa79a93fbd876f20,0x210010001111,[.raw 2 0x3df7f55 14 0x138020304013c012e012c020908]⟩,⟨2,0x4e12cd62a0537e6e70,0x1001010201011,[.raw 2 0x1f77f75 25 0x13c0203040a3905370a36052e052c0a20041d041502111913]⟩,⟨2,0x5302a2a57ab93452fc,0x1001010100012,[.raw 2 0x1f777f7 17 0x13c0205360a33042102200218020d0f0d]⟩,⟨2,0x40bec78443fe416922,0x110121011100,[.raw 2 0x35ddd5f 23 0x53b05380535052e052d052b0420021904180a13013c02]⟩,⟨2,0x18a89d04f61004add0,0x101201011001,[.raw 2 0x377dd7d 23 0x13b02053c05390a37052e052b0420021d021802140a13]⟩,⟨2,0x2ce5ee12b06d36ce6a,0x101101011002,[.raw 2 0x375dd7f 8 0x13b020137020a04]⟩,⟨2,0x323dec868dd51912c,0x110010000112,[.raw 2 0x35f7fd7 8 0x13802012f020604]⟩,⟨2,0x5a9a51ed115b521a2a,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x136020135020604]⟩,⟨2,0x7f7c147704498adfc,0x1001020111001,[.raw 2 0x1f7f57d 8 0x134020139020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12942.length) := [(0xe0e70e55b01eef5a24,2,39),(0x463bca7c0f11e0e834,3,24),(0x12fc42f827eb1a55b78,13,46),(0xc1516197750d48ace0,13,55),(0x423ff982902fdecb38,14,29),(0x3e1bf7853cc3f62490,14,56),(0x4a5116db895f2de3dc,16,46),(0x46366316211a2ed246,16,56),(0xaae6753d266adafd5c,17,17),(0x1387461e796d341f58,17,20),(0x31629a6ce75b8e92b0,17,26),(0xbda745f10504bb8dc,17,29),(0xf89b6997a9c53f4eae,17,46),(0xe38520632c533578cc,18,46),(0x1c9f4af5d63b1210fac,18,56),(0x128afe2af109f945bc2,19,46),(0xd278c1abfa25ad1e10,20,55),(0x10193ca367f5a89b51e,21,43),(0x147ca2d4ca074b88764,21,57),(0x21d86b4f41fb55eaf8c,22,53),(0x19c7ff94e8d67e1564,22,56),(0x59311ad7f626fc989e,22,57),(0x9a7b29eca07e229e1c,22,59),(0x3d4485ef1b8d4a9c74,23,46),(0xb2db8e33cc15d6b0a,23,48),(0x138378d2a2032553adc,24,33),(0x1835e2d5b80aa6eb18,24,39),(0x23760dbc97a20469784,24,48),(0x8f80137e9a9f8261e0,24,53),(0xf9672be30820a2e926,24,55),(0xd7b196146c1b31add8,24,58),(0x14a0a9940148c8ae196,24,59),(0x16a13530f0ede46fdd4,25,29),(0x4c6e8465e524ea98a64,25,60),(0x23ad3deffc0f983d0c,26,26),(0x2d2c1a45f2bfd8daacc,26,46),(0xa0b96d2af0430032de,26,47),(0x160de282ff5c6a1edd0,26,53),(0x105ec89bca8daf433d4,26,55),(0x219755c7d14809f4fe4,26,56),(0x1ae998f3fd6ae90200c,26,59),(0x33735bf64fd8b13ae26,26,60),(0x138378d2a2032553adc,29,33),(0x336afe9c427e9c9c4a,29,39),(0xc9c619e29d137fc244,29,45),(0x2fa436858b37b95d55a,29,55),(0x5de8c5565ea15e96530,29,59),(0x1547c1164df96031e94,30,43),(0x7a38057744ea8c2e14,30,57),(0x1934b82ab1c9cbff97a,31,43),(0x3b50f17644347caa8f0,31,46),(0x50fe180609faf11ea56,31,56),(0x31bd77b198e578a104,31,57),(0x6c9858f9065b8ee26c,32,32),(0xc1897a85b71458c42,32,39),(0xe4609eafdb6cd3ca4,32,40),(0x2084d372d0c0382916c,32,50),(0x23d8ca28c5e6c6a75a,32,57),(0x357b8b3d846f3828cb2,32,58),(0x32a9ba223ef3ec45f2e,33,46),(0x2521ffa75256084d000,33,57),(0x42b697ac6f222fa5c,38,51),(0x3d3512484a943b7a08,38,60),(0x12b0dc8e13724975af,39,46),(0x144bc7a58a20c34bb5,39,51),(0x19f33114bda144aa4b,39,56),(0x1d483fcac29109aeb1,39,57),(0x2f06c6a8ea4620b03b,40,43),(0x1730356101e3e131a9,40,46),(0x31186a77f5341f07ed,40,48),(0x149bd80670c957f06c,42,43),(0x153e04edbbc904c6d2,42,46),(0xc426d837ae3fd7b025,50,51),(0xddf81e8eab7903a126,51,53)]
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
theorem conclusion : AffineWireTree.Solves t12942 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12942

namespace W113Vega13.C00.N12944
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12944
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12944.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1722cd055bcee6b36680c,0x111021000011,[.raw 2 0x357dff5 19 0x13202053a0a370535052e0220061802170f0f]⟩,⟨2,0x3a3faa47d2213b5ad7a9c,0x110010000112,[.raw 2 0x35f7fd7 23 0x138020a390533052f0a24021d02190217021402111413]⟩,⟨2,0x26143112254d4102ac0c,0x1000120111100,[.raw 2 0x1fdf55f 19 0x53a0a370535052e0220061802170f0f013202]⟩,⟨2,0x26f2e90f5d5e5da5fb5ba,0x110001020011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x50dfd301e2dfcebb9c34,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x136020135020604]⟩,⟨2,0x1a6b0381beb2b73f4eae4,0x110101001112,[.raw 2 0x35ddf57 8 0x133020104013602]⟩,⟨2,0x5c9150265f6bcd06d1c6,0x1001110101102,[.raw 2 0x1f5775f 23 0x14380a371e330a3214311e2f01270e1808173713013a02]⟩,⟨2,0xd80ee538d6b811cacbaa,0x1001020111001,[.raw 2 0x1f7f57d 10 0x134020135012c012b06]⟩,⟨2,0x20531d4afa03a742191a,0x1000010100112,[.raw 2 0x1ff77d7 25 0x13702053905350a340a330532052e0220061d02180a091415]⟩,⟨2,0x2dc0154789983baaa2466,0x110001010012,[.raw 2 0x35fddf7 23 0x13a0214380a371e330a3214311e2f01270e1808173713]⟩,⟨2,0xd5d59743769f6559a50e,0x110210001110,[.raw 2 0x35f7f57 10 0x13502012f012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12944.length) := [(0x1ddbb9cdada828aba122,14,55),(0x223fba556f764a9e0c432,14,56),(0x43c4d832aaf14fced6f56,14,58),(0x226c3fec8a237e9f81ae8,15,47),(0x2237122b35820cbd2c84,15,51),(0x3db51e4d70b66ece1c4e0,15,55),(0xf7cbdca9f5da2f39681e,15,57),(0x1026be465de5a61f10ee8,16,51),(0x2272406b8b8f823a8378,16,55),(0x1436108ff627357160dac,16,57),(0x36bd010a2fd3761b251aa,16,58),(0x2892d340aa48768c5c200,17,17),(0x1c665ada550c4ec18178,17,39),(0xbf4f0af706134959b6a4,17,46),(0x30776d9942f7a1b397142,17,47),(0x1ef3cca67faf037e8611a,17,55),(0xf147d56d0d4e6dd660ea2,17,56),(0x1c3c6ad333a5d9610dae8,18,20),(0x3f08956ae2b5a8564c840,18,29),(0x353a6eac07e13847cb0,18,39),(0xb2b686c1c418dd85658a,18,46),(0x7ebd70798e2f9beb7b2e4,18,57),(0x4049cdefe867233c7804a,18,58),(0x3fe67df904b9bf441158,19,39),(0x62d665c0869f0b0e189e,19,55),(0x171279c61787ac62958,19,56),(0x1e1e74c11c119be93826e,19,58),(0x45430ab5c96802768262,20,39),(0x1c2603b3a6bb9d7f065a4,20,44),(0x49d6e143b5575523a25e2,20,50),(0x2cfd09ed8d7845ec4edaa,20,51),(0x2f663a6ad24ad996317be,20,55),(0x2910682ec19507da09728,20,56),(0x15110d2054d1e17aa21e,21,39),(0x644d15126635d99274f64,21,50),(0x3b7d2fc95aefe1f29530,21,53),(0x23d0cf8e53049b38871e,22,39),(0x38aa5f8b371436c773a02,22,46),(0x2f4b9d2de05de78d20c1c,22,53),(0x586d740dbb2e319f0cd08,22,55),(0x3b463f0d36ed5727d7b84,22,56),(0x2557960d264151ac5449a,22,58),(0x12f42695f62d1d1f78d0c,23,24),(0x276aa1572b33d68420afa,23,43),(0x1374ac997c9dcaf09f260,24,24),(0x4c457db1a42e0200fca4,24,48),(0x33aad45cd011cb37f6254,24,51),(0x10aef87a4a69f96088d20,26,55),(0x1a81492fdd532a58f7f4,26,57),(0x14bf49c771ed050fa084,28,36),(0xb5e7c69e7867363c366,28,39),(0xabe88458f5807df799e0,28,58),(0xb51ba760d6c3ea6e4e62,29,46),(0xed7c82b45dd3202dcc18,29,50),(0x42bc55bb2650f2253f5cc,29,55),(0xcc887f12f15e69e419b6,29,56),(0x114008c00bdf7c54be70,30,32),(0x278e5a3b9e2a078d6ab0,30,57),(0x1b3a51f7cf8bf5244b3c,32,39),(0xe1be6867ab08635eb32,32,40),(0x5593228fd2125b03cb9c,33,39),(0x5f1cad80e06f8722e6a70,33,51),(0x5c173609048388acb43a6,33,56),(0xa55ce91d46962fb24d86,36,40),(0x23ecfc5d850612fc6f63,38,47),(0x2640899b67c21834969,39,39),(0x181215c6f16c7cb0231,39,40),(0x1508b4597d4c8396aad,39,42),(0x6318875002d86eb03cfd,39,46),(0x131c31aab5b77be5bf70,40,43),(0xd29467cf96c4bb3e3b8,40,48),(0x869c9daa9dca92a93263,40,57),(0x91b884ac12fe368bfdd6,41,51),(0x2a687519621eaa27f32,41,57),(0x33a955e08a78c85aebd5,42,55),(0x580c5034cea30945d265,42,58),(0x6bd036b04a34c911a63c,43,44),(0x1b3fadbf0324191540886,46,47),(0x24a84755bb186d978f2d6,46,51),(0xdddc6a4fdd5aab948ae7f,51,53),(0xab811574bb7b626f23d1f,58,58)]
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
theorem conclusion : AffineWireTree.Solves t12944 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12944

namespace W113Vega13.C00.N12945
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12945
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12945.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,58035,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201390135012c06]⟩,⟨2,13972,0x1011012001011,[.raw 2 0x1d77f75 10 0x1390135012b06012c02]⟩,⟨2,0x44224,0x110201010011,[.raw 2 0x35fddf5 19 0x538052e14240a230221061d0219140f013a02]⟩,⟨2,0x50388,0x110010000112,[.raw 2 0x35f7fd7 23 0x138020a390533052f0a24021d02190217021402111413]⟩,⟨2,69124,0x1001010101102,[.raw 2 0x1f7775f 23 0x13a01390138060538052e14240a230221061d0219140f]⟩,⟨2,34354,0x1011010200011,[.raw 2 0x1d77ff5 12 0x12b02220401390135012c06]⟩,⟨2,2256,0x1011010201011,[.raw 2 0x1d77f75 12 0x135012f012b022308012c02]⟩,⟨2,48207,0x1001010110002,[.raw 2 0x1f775ff 8 0x136020133020104]⟩,⟨2,0x1f031,0x110101001112,[.raw 2 0x35ddf57 8 0x133020104013602]⟩,⟨2,39367,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x136020135020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12945.length) := [(19632,0,0),(38586,0,1),(37867,0,2),(38141,0,3),(38231,0,4),(37481,0,5),(38528,0,6),(38120,0,7),(37622,0,8),(38176,0,9),(38791,0,10),(38444,0,11),(38119,0,12),(19105,1,1),(38075,1,2),(38253,1,3),(38199,1,4),(38146,1,5),(38326,1,6),(38374,1,7),(38103,1,8),(38110,1,9),(38515,1,10),(38116,1,11),(38115,1,12),(25803,1,39),(85249,1,46),(0xfb06b,1,51),(0x21bde3,1,55),(0x3aca06,1,56),(19159,2,2),(38306,2,3),(38158,2,4),(38564,2,5),(38201,2,6),(38447,2,7),(38523,2,8),(38227,2,9),(38182,2,10),(38097,2,11),(38248,2,12),(90626,2,39),(19122,3,3),(38228,3,4),(38337,3,5),(38255,3,6),(38263,3,7),(38310,3,8),(38261,3,9),(38238,3,10),(38259,3,11),(38250,3,12),(19171,4,4),(38248,4,5),(38251,4,6),(38233,4,7),(38385,4,8),(38275,4,9),(38180,4,10),(38223,4,11),(38258,4,12),(19371,5,5),(38063,5,6),(38275,5,7),(38680,5,8),(38432,5,9),(37824,5,10),(38247,5,11),(38448,5,12),(19158,6,6),(38232,6,7),(38036,6,8),(38210,6,9),(38395,6,10),(38302,6,11),(38237,6,12),(19064,7,7),(38228,7,8),(38346,7,9),(38141,7,10),(38404,7,11),(38337,7,12),(19321,8,8),(38385,8,9),(37777,8,10),(38224,8,11),(38413,8,12),(19100,9,9),(38239,9,10),(38092,9,11),(38195,9,12),(19278,10,10),(38443,10,11),(38242,10,12),(19037,11,11),(38123,11,12),(19091,12,12),(32690,13,55),(0x4dd90,17,35),(0xb912d,17,56),(0x28940,18,29),(0x41003,18,35),(80848,18,46),(40981,19,35),(0xaa442,19,46),(16356,19,55),(0x2264a,20,36),(20430,20,39),(0xc3c72,20,50),(0x1d9c6,20,53),(0x43272,20,56),(0x25427,22,46),(0x3793d,22,55),(0x38c4d,24,51),(58161,24,54),(0x1b10e,24,58),(17009,25,43),(0x212c7,25,55),(0x2e1f8,25,57),(0x544d2,29,29),(0x7b68c,29,35),(10146,29,39),(0x6c9d6,29,44),(0x2f8af,29,46),(0x102ae0,29,50),(0x10b420,29,53),(0x15a3f6,29,55),(0x26621,29,56),(0x141646,29,57),(0x3137c,31,55),(6677,32,39),(0x47005,32,50),(0xafc05,32,56),(39889,33,56),(0x20450,34,47),(0xfe16e,34,57),(0x5b44d,35,36),(52036,35,39),(0xe56d4,35,44),(0x168147,35,47),(0x21c384,35,53),(0x29c650,35,55),(0x39f05d,35,57),(0x158b05,35,58),(0xeaa9c,36,43),(0x91d24,36,57),(12811,39,44),(47335,39,46),(0x7fd95,43,44),(0x48b21,43,46),(0x168309,43,50),(0x18e50d,43,53),(0x15d9f9,43,54),(0xf287a,43,55),(26710,44,44),(0x1dd0e,46,47),(0x141965,46,48),(0x7557d,46,49),(0x9de68,46,51),(0x1af195,46,57),(0x2bd5f,47,47),(0xbd1b3,50,55),(0x26fe23,50,57),(0x13365c,51,53),(0xfd6d0,53,57),(0xebcb8,55,56),(0xefbf0,55,57),(0x220936,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(652,![8,-32,-29,-1,-8,18,5,34,18,-24,24,-40,-24]),(4005,![1,4,-3,0,-1,3,-1,-3,3,-1,0,0,-1]),(40568,![0,1,2,4,-4,0,2,0,0,0,1,-1,0]),(2464,![40,13,-13,-2,-7,-29,13,-2,-29,-6,27,7,-6])]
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
theorem conclusion : AffineWireTree.Solves t12945 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12945

namespace W113Vega13.C00.N12949
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12949
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12949.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3be94,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013802]⟩,⟨2,61685,0x110101001112,[.raw 2 0x35ddf57 8 0x133020104013602]⟩,⟨2,23395,0x121001010011,[.raw 2 0x377ddf5 14 0x13a02013b01380136013501330a]⟩,⟨2,84971,0x111001020011,[.raw 2 0x357dff5 23 0x13a020a370535053405300a2e052c0220021906181413]⟩,⟨2,16586,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x136020135020604]⟩,⟨2,6872,0x1020110101100,[.raw 2 0x1fd775f 14 0x13b01380136013501330a013a02]⟩,⟨2,31449,0x1001010120001,[.raw 2 0x1f777fd 8 0x136020139020104]⟩,⟨2,2768,0x1000102111100,[.raw 2 0x1fdf55f 10 0x1390138013706013202]⟩,⟨2,0x28a33,0x1000120111100,[.raw 2 0x1fdf55f 23 0xa370535053405300a2e052c0220021906181413013202]⟩,⟨2,88844,0x110101011200,[.raw 2 0x35ddd7f 6 0x13902013102]⟩,⟨2,58115,0x1001020111001,[.raw 2 0x1f7f57d 10 0x134020135012c012b06]⟩,⟨2,65011,0x1001010100211,[.raw 2 0x1f777f5 6 0x13102013902]⟩,⟨2,5442,0x121101011001,[.raw 2 0x375dd7d 23 0x53a05340a330532052e041d021c04180a031413013b02]⟩,⟨2,10661,0x1020010100110,[.raw 2 0x1ff77d7 23 0x13b02053a05340a330532052e041d021c04180a031413]⟩,⟨2,0x20503,0x1010010201110,[.raw 2 0x1df7f57 12 0x13b0203040132012f012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12949.length) := [(6238,0,0),(14083,0,1),(15477,0,2),(13122,0,3),(14897,0,4),(15588,0,5),(14500,0,6),(12985,0,7),(15208,0,8),(13284,0,9),(14312,0,10),(13855,0,11),(14066,0,12),(7405,1,1),(14606,1,2),(13735,1,3),(14412,1,4),(14647,1,5),(14289,1,6),(13746,1,7),(14823,1,8),(14425,1,9),(14243,1,10),(14090,1,11),(13819,1,12),(6562,2,2),(15144,2,3),(14076,2,4),(13514,2,5),(13875,2,6),(15542,2,7),(13694,2,8),(15213,2,9),(14323,2,10),(14872,2,11),(14631,2,12),(0x48e957,2,53),(0x130449,2,55),(7046,3,3),(14355,3,4),(15145,3,5),(14576,3,6),(13624,3,7),(14994,3,8),(13540,3,9),(14310,3,10),(13827,3,11),(14507,3,12),(0xa9be7,3,29),(0x4fe9c2,3,34),(0x35dd78,3,46),(0x3169b,3,47),(0x4645a,3,51),(0x189e1a,3,53),(0x19ead8,3,54),(0x90f20,3,58),(0x2b0687,3,59),(7313,4,4),(14121,4,5),(13925,4,6),(14488,4,7),(14365,4,8),(14567,4,9),(13949,4,10),(14606,4,11),(14049,4,12),(6507,5,5),(14606,5,6),(15282,5,7),(13130,5,8),(14621,5,9),(14916,5,10),(14611,5,11),(14947,5,12),(6911,6,6),(14759,6,7),(14724,6,8),(15146,6,9),(13816,6,10),(14467,6,11),(14048,6,12),(6719,7,7),(14714,7,8),(13431,7,9),(14397,7,10),(14038,7,11),(14247,7,12),(6738,8,8),(14121,8,9),(15108,8,10),(14179,8,11),(15079,8,12),(6663,9,9),(15078,9,10),(13915,9,11),(14472,9,12),(0x4fc33,9,50),(6796,10,10),(14359,10,11),(13710,10,12),(7308,11,11),(14151,11,12),(0xf7c5c,11,55),(7090,12,12),(0x7dee5,14,35),(0x494d7,14,55),(0x18b02,14,58),(0x1d268,15,55),(11427,17,51),(46234,24,29),(63134,24,34),(0x3afa3,24,35),(47477,24,51),(0x2181d,24,53),(0x1d521,24,55),(21450,25,34),(0x25775,25,51),(70926,25,59),(0x33808,29,55),(0x651ce,34,44),(84320,34,55),(0x1bdec,34,56),(0x10da32,34,57),(23698,35,39),(0x478fc,35,46),(19236,35,59),(30745,39,51),(18489,39,58),(18929,39,59),(0x4c667,43,43),(13112,43,48),(6188,43,50),(0x10be79,43,53),(0x3b521,43,58),(0x103e9e,44,46),(15031,44,51),(0x5c172,45,51),(15313,46,46),(0x97b77,46,47),(0x108708,46,55),(0x711ec,46,56),(0x131e46,46,57),(0x1103f2,46,58),(45971,48,53),(17282,50,50),(0xb22ab,50,51),(0xfcf07,50,59),(0xe9ec1,51,53),(0x1d0cf,51,55),(0x530ec,53,53),(0x92f27,53,55),(0xa8a72,53,57),(0xe1304,53,59),(0xf1b16,54,55),(0x37afb,55,57),(0x6d5e2,55,59),(0x5c12e,58,59),(0x7a8ef,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(21834,![1,-3,-4,-1,0,2,0,4,1,-4,2,-3,-4]),(53,![18,38,-33,1,34,-8,-40,-12,35,-1,-14,-13,-1]),(95,![12,-29,7,0,24,2,-23,14,-9,-8,-26,40,-8]),(1123,![40,14,-23,19,-4,-39,8,24,-34,11,16,10,11]),(47392,![2,-4,-1,-1,3,-1,-1,4,-1,-3,1,-2,-4]),(27363,![0,1,1,0,4,1,-2,-2,1,-2,-3,2,0]),(281,![30,1,-31,19,-7,1,-37,27,18,40,-33,14,-13]),(579,![13,-24,40,-4,-19,9,16,-10,7,9,-21,8,-31]),(1079,![18,40,-3,-37,7,-16,8,-2,-29,19,14,23,-31])]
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
theorem conclusion : AffineWireTree.Solves t12949 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12949

namespace W113Vega13.C00.N12951
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12951
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12951.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x7ef52cda8282fac8411d8,0x111001020011,[.raw 2 0x357dff5 19 0x13a02053c0537052e0a240220021a06180f0f]⟩,⟨2,0x31e79428245b9149158ee,0x111001010021,[.raw 2 0x357ddfd 10 0x13a0201380137013506]⟩,⟨2,0xa329b1df1fcf1d2d489b2,0x110101011002,[.raw 2 0x35ddd7f 10 0x13c0139012f06013102]⟩,⟨2,0x3a2d3f2c30a0f0b5a5132,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x44f4825644ca18e6edb46,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013802]⟩,⟨2,0x4adf00022da7f38300,0x120100111100,[.raw 2 0x37df55f 8 0x139022204012b02]⟩,⟨2,0x4540fedc8232de662debe,0x1001010100112,[.raw 2 0x1f777d7 10 0x13102013c0139012f06]⟩,⟨2,0xa38cfe3a21aa472fcb60,0x1000110121100,[.raw 2 0x1fd775f 19 0x53c0537052e0a240220021a06180f0f013a02]⟩,⟨2,0xef210c627e8f212ae596,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x51a08c11fbed4eb79fef0,0x1000120111100,[.raw 2 0x1fdf55f 19 0x53c0537052e0a240220021a06180f0f013202]⟩,⟨2,0x83ad7e3e8357db1c4d9c,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013c02]⟩,⟨2,0x7f4d913aea9930244535a,0x110021000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x396c29c09648b02759416,0x1001010100211,[.raw 2 0x1f777f5 6 0x13102013902]⟩,⟨2,0x38c941d951149f621ee4,0x100120111100,[.raw 2 0x37df55f 10 0x1350134012c06012b02]⟩,⟨2,0x3056f0c19329e75a1f30,0x1010010100112,[.raw 2 0x1df77d7 8 0x137020a04013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12951.length) := [(0x553e45678db68cb5745d8,1,14),(0xa091dc0d821949837612c,3,15),(0xde6cb8e6bfa0cce2c62,3,40),(0x108ad921c75bb95c08fc,14,39),(0x171be81347c438a469e94,14,43),(0x1de0d789ff0483a39b4f62,14,55),(0x12275da894e6c1c1a0d99c,14,58),(0x150dcad6e35315f810c8f0,14,60),(0x18d7b894b4a14eb1aa53a,15,46),(0x34c8af659ad14b4ac8974,15,55),(0x41aff06b20e85488f86,15,60),(0x11bee493e95671cea9a74,16,53),(0x92a81e64c56b15bb7c230,17,35),(0x68c5aed15cb004c36f33c,17,55),(0x22c24a4bd253f7408bfa0,18,34),(0x177e497b9cb3d19c5e2022,18,46),(0x14653ea2f05a6845948ce,18,53),(0x9a1bcd8655e1621b6baa8,19,35),(0x11c5940806e60ffe694f74,19,58),(0x6530c971a27915ab9d68,20,39),(0xc0526ba38879f6cd0cec0,20,51),(0x5d6e79486c2d7b89f6302,20,59),(0x246e20f6b541ffa543f8,21,39),(0x35a46925f22bd0e0fe8fc,21,60),(0xae2ed0fe3f5f9bebaeb4,22,39),(0xba14044e94a37ff8b79e,22,54),(0xc1bf4d5ae443b5b5fddc4,22,60),(0xa09eac7c1d1471b3d9aa8,24,24),(0x3978cea87a9d0f4972422,24,43),(0x2ec279959c50a6120cc10,24,56),(0x831b6698e86e3eadf7978,24,59),(0x205de22bc6c5d5ee367e0,25,29),(0x1bbca6f5481e942a9f828,25,58),(0x2489aa106d78048873b6,25,59),(0x5d0e7c78eb1fbca071908,26,46),(0x116641423380f171a44c70,26,47),(0x1cf9da7b6777f3d378bd2,26,53),(0x1c82ade7b6e22d2307530a,26,55),(0xfc7198334500195ba3f5e,26,58),(0x8c2b88fd3478d6b7c4bca,26,59),(0x1cba27fa34602f375285c,27,55),(0x99679e6499154ec4b096c,29,31),(0xd6b477f7da9c2196976,29,39),(0x30be49cdffc8e5970c52a,29,55),(0x2056cfc9f6ed4ba37e5610,29,56),(0x1449eaaba8f66c23481b88,30,34),(0x6086207dbefd134810634,31,53),(0x1e5960960faf299520,32,39),(0xf855fbfffca70d4f4afba,32,51),(0x22d1aaeb73b1649e9210,33,34),(0xe10c94d590ab0c2a99910,33,46),(0x154cfa00a0421865263fd8,33,53),(0xcdce241ade11b8cf4d32a,33,55),(0xcf7be0a6a6ff43c509592,33,59),(0xdce972a65c51196065d7c,33,60),(0x7f239d027cd8a65b4b02,35,42),(0x44b5185d1308267b4da59,38,55),(0xdcc66fbf4b757f8d493e,38,56),(0x12b1fe9b0f4b5f5f07e8c,38,60),(0xebc365717da64d517d7f,39,43),(0x280a6b648127d811d9b6d,39,57),(0x15e8cf08c3af17d872400,39,58),(0x401c93a977d2a4b009c7,40,46),(0x10763bd9be60ee00f7a3b,40,47),(0x36ebb6d99cc4ee8ca089,40,53),(0x2593a90640fb870f0c76b,40,60),(0xf6fc2c4d68ad1c3cc97d,41,51),(0x2326c4c2ea5959fcc3f0d,42,55),(0x1084f168bee5cb480d92e,42,56),(0x123f69391dce2fc99992eb,44,44),(0x9ebf386210e141080d07d,46,46),(0x19170cc25a317bba0811cb,46,53),(0x9f231fdf55190dfb3f361,46,59),(0x196bbef9929aba15db39b,47,48),(0x206e561dee6b05472c2c72,48,54),(0xe0528eb07192b3c09944,48,59),(0xbeb9778fda10e966fe46a,54,56)]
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
theorem conclusion : AffineWireTree.Solves t12951 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12951

namespace W113Vega13.C00.N12952
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12952
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12952.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,92907,0x111001020011,[.raw 2 0x357dff5 23 0x13a0205390a3705350534052e0a240220021906181413]⟩,⟨2,15455,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,49355,0x110101011200,[.raw 2 0x35ddd7f 6 0x13902013102]⟩,⟨2,0x1d9ef,0x1000120111100,[.raw 2 0x1fdf55f 23 0x5390a3705350534052e0a240220021906181413013202]⟩,⟨2,0x308eb,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013802]⟩,⟨2,75050,0x1001010120001,[.raw 2 0x1f777fd 8 0x136020139020104]⟩,⟨2,12293,0x1001010110002,[.raw 2 0x1f775ff 8 0x136020133020104]⟩,⟨2,43096,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x136020135020604]⟩,⟨2,25649,0x1001020111001,[.raw 2 0x1f7f57d 10 0x134020135012c012b06]⟩,⟨2,80461,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13c02013202]⟩,⟨2,13082,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1b58e,0x111001010021,[.raw 2 0x357ddfd 10 0x13a0201380137013506]⟩,⟨2,65325,0x1001010100211,[.raw 2 0x1f777f5 6 0x13102013902]⟩,⟨2,95096,0x1010010100112,[.raw 2 0x1df77d7 8 0x137020a04013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12952.length) := [(267,0,0),(774,0,1),(2320,0,2),(762,0,3),(1930,0,4),(3238,0,5),(1538,0,6),(1463,0,7),(2419,0,8),(1154,0,9),(1679,0,10),(1810,0,11),(1152,0,12),(543,1,1),(2416,1,2),(1394,1,3),(1278,1,4),(2490,1,5),(1726,1,6),(1799,1,7),(2127,1,8),(1570,1,9),(2155,1,10),(1682,1,11),(1580,1,12),(906,2,2),(2562,2,3),(942,2,4),(525,2,5),(2663,2,6),(1935,2,7),(1223,2,8),(2792,2,9),(1977,2,10),(1368,2,11),(2764,2,12),(466,3,3),(1306,3,4),(2417,3,5),(1968,3,6),(1735,3,7),(1706,3,8),(1188,3,9),(2457,3,10),(2308,3,11),(1180,3,12),(0x6f7fe,3,29),(0x23e01,3,34),(0x1b02b4,3,54),(1367,4,4),(2299,4,5),(996,4,6),(1977,4,7),(2480,4,8),(1488,4,9),(1213,4,10),(1380,4,11),(1512,4,12),(239,5,5),(1689,5,6),(2091,5,7),(1747,5,8),(2478,5,9),(1328,5,10),(1123,5,11),(2504,5,12),(1440,6,6),(1225,6,7),(1087,6,8),(2244,6,9),(1944,6,10),(1841,6,11),(2244,6,12),(1045,7,7),(1662,7,8),(925,7,9),(1950,7,10),(2601,7,11),(923,7,12),(917,8,8),(1369,8,9),(1720,8,10),(2103,8,11),(1367,8,12),(701,9,9),(2183,9,10),(2388,9,11),(1416,9,12),(0x7b88a,9,55),(936,10,10),(1695,10,11),(2153,10,12),(0x11a623,10,53),(528,11,11),(2368,11,12),(705,12,12),(0x782d9,14,35),(0x23bb0,14,53),(0x858b3,14,55),(0x88a93,15,55),(0x3662a,17,46),(0x5be0f,22,55),(0x7d83b,25,34),(0x1b3be,25,46),(40106,25,47),(0x1c0e8,25,51),(34991,29,51),(42780,29,55),(96871,32,46),(0x47c50,33,46),(16678,33,55),(76815,34,35),(0x13d524,34,56),(0x13b754,34,57),(82956,35,39),(0x1ccf97,35,46),(0x27d8c,35,47),(0x84870,35,51),(0x8a4b6,35,53),(0x1d9c8,35,54),(96547,35,60),(5780,38,53),(22009,38,55),(20278,39,43),(16046,39,48),(17987,39,53),(16927,39,57),(6738,39,60),(0x6be10,43,43),(0x20e16,43,50),(51310,43,53),(0xcec99,43,59),(0x83e37,46,46),(0x656aa,46,51),(0x1d1fb,46,52),(0x1f6bb,46,56),(40126,46,57),(0x5440f,46,58),(0xe3253,46,59),(0x68383,46,60),(0x3b32b,47,56),(0x1fa45,48,50),(0x2f96e,48,59),(0x1f1e38,51,53),(0x4094d,51,55),(0x4d73b,51,56),(0x45d5f,53,53),(0x8f8e5,53,55),(32891,53,57),(0xf3160,53,60),(0x30165,54,59),(56162,55,57),(0xc8bd9,55,59),(0x1b636,55,60),(0x7e7a2,58,59),(0xbb0b6,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(26791,![1,-4,-1,-2,-1,1,1,2,1,-3,2,-1,-3]),(171,![17,13,-26,0,31,8,-40,-9,24,-10,-10,-1,-10]),(59143,![2,4,-3,3,2,-2,-2,0,1,1,-3,1,1]),(763,![22,-40,-19,9,19,-8,-29,37,-6,-12,6,-7,-12]),(35,![5,8,11,-28,40,8,-15,-22,-6,-29,-17,35,-29]),(0x18aca,![1,2,-2,-1,0,-1,1,1,-4,0,3,2,0]),(121,![15,-14,-40,-11,22,15,-21,21,26,-30,-12,-6,-30]),(270,![40,28,-26,30,13,-33,-7,2,-6,16,-13,-6,16]),(144,![14,-8,-1,-17,23,20,15,-40,-2,8,-26,-9,8]),(138,![16,-24,-35,-5,40,0,-34,37,8,-22,-17,1,-22]),(1545,![28,23,-15,-28,-5,-40,15,14,-24,-9,34,18,-9]),(274,![2,9,21,-11,19,30,-11,-39,-18,-30,3,40,-30])]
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
theorem conclusion : AffineWireTree.Solves t12952 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12952

namespace W113Vega13.C00.N12954
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12954
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12954.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x195b2,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13b02012c020304]⟩,⟨2,38827,0x1011010001211,[.raw 2 0x1d77f75 8 0x13b020304012c02]⟩,⟨2,0x19afd,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013802]⟩,⟨2,5215,0x110101011200,[.raw 2 0x35ddd7f 6 0x13902013102]⟩,⟨2,0x1d03e,0x110101001112,[.raw 2 0x35ddf57 8 0x133020104013602]⟩,⟨2,40118,0x1001010120001,[.raw 2 0x1f777fd 8 0x136020139020104]⟩,⟨2,6087,0x1001010110002,[.raw 2 0x1f775ff 8 0x136020133020104]⟩,⟨2,0x1cd94,0x1000120111100,[.raw 2 0x1fdf55f 23 0x53a053705360535052e02210220021904180f13013202]⟩,⟨2,0x1a6bc,0x111021010011,[.raw 2 0x357ddf5 23 0x539053605350a320220021d021a0219020d0f13013a02]⟩,⟨2,6029,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013a02]⟩,⟨2,25839,0x1001010120011,[.raw 2 0x1f777f5 8 0x136020104013902]⟩,⟨2,0x2d786,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x2187a,0x1001010100211,[.raw 2 0x1f777f5 6 0x13102013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12954.length) := [(1022,0,0),(2233,0,1),(2540,0,2),(1977,0,3),(2089,0,4),(2201,0,5),(2326,0,6),(1817,0,7),(2137,0,8),(2169,0,9),(2094,0,10),(2097,0,11),(2155,0,12),(1239,1,1),(2219,1,2),(2536,1,3),(2284,1,4),(1828,1,5),(1883,1,6),(2030,1,7),(1804,1,8),(2614,1,9),(1541,1,10),(3254,1,11),(2980,1,12),(0x293d8,1,17),(32714,1,39),(0x5eb77,1,51),(451,2,2),(2685,2,3),(2143,2,4),(2108,2,5),(1098,2,6),(3009,2,7),(2078,2,8),(2957,2,9),(1862,2,10),(2391,2,11),(2321,2,12),(0x1ce422,2,53),(1099,3,3),(2090,3,4),(2064,3,5),(2184,3,6),(1658,3,7),(2087,3,8),(2552,3,9),(1787,3,10),(0x26f64a,3,11),(2520,3,12),(0x53c77,3,34),(37682,3,39),(0x251ed3,3,46),(0x1ffaa8,3,47),(0x2a130e,3,50),(16177,3,53),(0x417d85,3,59),(998,4,4),(2360,4,5),(1947,4,6),(2038,4,7),(2322,4,8),(2570,4,9),(2127,4,10),(1884,4,11),(1932,4,12),(925,5,5),(2469,5,6),(2265,5,7),(1853,5,8),(1289,5,9),(2188,5,10),(2320,5,11),(2336,5,12),(773,6,6),(2893,6,7),(2481,6,8),(2425,6,9),(2568,6,10),(1149,6,11),(1331,6,12),(735,7,7),(2321,7,8),(1586,7,9),(2479,7,10),(1604,7,11),(1706,7,12),(936,8,8),(1293,8,9),(2218,8,10),(2350,8,11),(2374,8,12),(1044,9,9),(1061,9,10),(4384,9,11),(3968,9,12),(0x15ddac,9,55),(1385,10,10),(1293,10,11),(1485,10,12),(1464,11,11),(2638,11,12),(0x159a97,11,35),(0x178548,11,43),(0xe142c,11,55),(0x269cd,11,59),(1213,12,12),(0x3ef61,13,55),(0x24249,14,55),(49853,15,35),(44877,15,55),(35664,24,53),(78210,26,46),(46041,26,53),(59014,26,55),(83303,29,44),(0x87b1d,29,51),(85947,29,57),(0x5896a,30,35),(97497,31,35),(49443,33,55),(0x4de6c,34,43),(0x20b02,34,48),(11038,35,38),(52096,35,40),(0x14d923,35,44),(0x1dccd9,35,45),(0x1854c0,35,46),(0x6cc0a,35,52),(0x10e1c1,35,53),(0x849da,35,57),(0x23212b,35,58),(14156,39,44),(3663,39,57),(0x22380,43,47),(0xed5a2,43,50),(0x497f6,43,51),(0x25e93,43,58),(0xaec15,44,46),(0xf344a,44,53),(0x23c5a,46,48),(0x1a5ae,46,51),(0x5aed2,46,55),(0x28e8e,46,56),(0x1956a8,46,57),(0xafa09,46,58),(94495,47,59),(0x8315c,48,53),(0x9459b,48,58),(0x91f78,50,58),(0x14a397,50,59),(0xd9d5e,51,53),(0x7bfe0,51,58),(538,52,52),(0x3531a,52,55),(45074,52,59),(0x38be2,53,53),(0xde481,53,57),(0x2b2e8,54,54),(59084,54,58),(0x11a61a,55,57),(0x144387,55,59),(0x1ce9cb,58,58),(0x108093,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(601,![1,24,11,15,1,-6,-16,-13,-6,39,-27,40,30]),(870,![15,-14,-40,14,10,-14,-14,35,-14,-16,-3,18,15]),(408,![5,7,-25,6,-10,16,-30,13,16,40,3,-24,-21]),(18663,![1,0,-2,1,4,2,-1,-3,2,-2,-2,-1,0])]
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
theorem conclusion : AffineWireTree.Solves t12954 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12954

namespace W113Vega13.C00.N12955
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12955
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12955.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x59710ac95695b576,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x53bf2b8e7e926b48,0x120100111100,[.raw 2 0x37df55f 8 0x139022204012b02]⟩,⟨2,0x22409fba7f908c322,0x1000120111100,[.raw 2 0x1fdf55f 21 0x53b05390a370530052e02190618020f1411013202]⟩,⟨2,0x18d4275ce6817abe2,0x110101011200,[.raw 2 0x35ddd7f 6 0x13902013102]⟩,⟨2,0x30003234f3088d78e,0x110201010011,[.raw 2 0x35fddf5 21 0x53b0a370530052e0220061d020d0f0f013a020904]⟩,⟨2,0x20aeda4202cf432d2,0x1011010200111,[.raw 2 0x1d77fd5 19 0x53705360220021d02160214020e0a0f013b02]⟩,⟨2,0x9ad08d12d321c744,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013b02]⟩,⟨2,0x1bfb70afa790b30ec,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x4391556643103fac,0x1001210101100,[.raw 2 0x1f7775f 21 0x13a020904053b0a370530052e0220061d020d0f0f]⟩,⟨2,0x2696b5c62d14af3e,0x111021000011,[.raw 2 0x357dff5 21 0x13202053b05390a370530052e02190618020f1411]⟩,⟨2,0x2a2b7c127c417f68,0x1000102111100,[.raw 2 0x1fdf55f 10 0x1390138013706013202]⟩,⟨2,0x9397b1a5e8504bd2,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013802]⟩,⟨2,0x920936d09f84ea94,0x1001010110002,[.raw 2 0x1f775ff 8 0x136020133020104]⟩,⟨2,0x22087f6eca312648,0x1001010100211,[.raw 2 0x1f777f5 6 0x13102013902]⟩,⟨2,0x3751e0f502429d0e,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13802012d02]⟩,⟨2,0x873e342271bb45dc,0x1001010120011,[.raw 2 0x1f777f5 8 0x136020104013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12955.length) := [(0x89c948779d28fe104,3,13),(0x48cf8687e79a6fd8,9,39),(0x3a4304e7ca550e748,10,51),(0xf61bc88ebd291ab94,11,26),(0x2f09076263635d1fc,13,51),(0x37c8ab57a0a9bb7b8,13,55),(0xaf45e7e4d0832e10,14,14),(0x23b1988a346d1345e,14,43),(0x28f17b43104e36268,14,46),(0xd2378754755de1a6,14,50),(0x2ece26238610bd39e,14,53),(0x54c2ffad51b31634,14,55),(0x626b0c5fbba7df2e,15,55),(0x484967165d38d440,16,51),(0x1104f5a143ffa2c48,16,55),(0x66e045e1457ad390,17,17),(0x407de784b3e21710,17,26),(0x758cc51f3b86498,17,29),(0x28e1676b543cee152,17,53),(0x151844fb4cd8667be,17,59),(0x14a3897e22b6defba,18,46),(0x63c06fc9053321f8,20,51),(0x74fc6c0be219f16,20,58),(0x1545181dd0a56faa8,22,22),(0x3224f4dd6923ba908,22,29),(0x8eb21842ad7085de,22,43),(0x102c8b58b2f777b94,22,50),(0x26affb562d704c7f0,22,53),(0x5c9e603598a33ee6e,22,55),(0x2c92b20333090f766,24,58),(0x32acab28408c42ff2,24,59),(0xb1c8d9951a3a9f40,25,46),(0x1e17e17f059602f4,26,26),(0x6fe0701b69d653d9c,26,46),(0x2a6b4064a82ebb0c4,26,47),(0x4979d60c2ab449a0,26,55),(0x29d9c287196f610a0,26,59),(0x1b6c60c15c5d4155c,29,29),(0xaf62db9ac529b5e8,29,33),(0x425788cf55ea4a0,29,39),(0x615577d05d83bdd0,29,47),(0x50b2c2231e3e43b4e,29,51),(0x9bf9e9bfc3c2c54b6,29,59),(0x2550987161eb345a4,31,34),(0x5427d4b2c0a147f80,31,35),(0x1102bcb9f6466e67e,31,46),(0x13faeefcd084ccbe2,31,55),(0xa6d0efa8a049fd5c,32,32),(0x65e7f882dfdb97b6,32,48),(0x2ec677380f3288f78,32,51),(0x1cfbfff1d0edbcf2a,32,58),(0x26e4301a04ac0c1ce,33,46),(0x74a56001d3f991002,33,55),(0x553a807a0a9d80c,34,39),(0x378ec3fe983251c40,34,48),(0xdfa528d9ede2c000,35,39),(0xa5070a497f3ce032,35,40),(0x632a5139e4ce9c50,35,42),(0x7753de59f07b871b2,35,51),(0x1602ec9c05b0d384a,38,58),(0x3271e4bb48563149,39,53),(0x12aa30fef5904ea,42,53),(0x5133bf5e8e6538437,43,51),(0x7cac4d5a01282da29,46,51),(0x44f80509186a9f439,46,59),(0x23671f57a81791030,47,59),(0xa061b5f420ba3e05d,48,48),(0x5408a4d93bf6f291a,50,50),(0x98e397eda65fb4e4e,51,53),(0x4ac9825494614cbcc,52,52),(0x1a29a9c75858999ed,52,54),(0x5fffc2271547bfc0c,54,59),(0x455dd7ee4314cd0da,55,55),(0xe32f1447e4dc4789e,57,59)]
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
theorem conclusion : AffineWireTree.Solves t12955 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12955

namespace W113Vega13.C00.N12959
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12959
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12959.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xc4f109eedf8,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x725ac889af4,0x111021000011,[.raw 2 0x357dff5 23 0x132020a370535053405300a2e052c0220021906181413]⟩,⟨2,0x32cb460c320,0x1011010201011,[.raw 2 0x1d77f75 25 0xa3c0a3905340a2e0a22021c061602100a030a011915012c02]⟩,⟨2,0x5aedec09ad0,0x1000120111100,[.raw 2 0x1fdf55f 23 0xa370535053405300a2e052c0220021906181413013202]⟩,⟨2,0x2c9488fc9d8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013802]⟩,⟨2,0x67a3c4de68c,0x110101011102,[.raw 2 0x35ddd5f 17 0x5360a33042102200218020d0f0d013902]⟩,⟨2,0xf1afb92b0b0,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013902]⟩,⟨2,0x15762614008,0x1001010110002,[.raw 2 0x1f775ff 8 0x136020133020104]⟩,⟨2,0x12e82dab798,0x1100120111100,[.raw 2 0x17df55f 25 0xa370f350a34052e0a2c021802120211020f020d1415013c02]⟩,⟨2,0x843cd500c8,0x1120100111100,[.raw 2 0x17df55f 10 0x12e0222020206013c02]⟩,⟨2,0x23b6fb53c98,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13902012a012901280127012614214620141a01af11]⟩,⟨2,0x7c6ee55ffe8,0x1001010200111,[.raw 2 0x1f77fd5 23 0x13102053c0f39053505340a2e052c0820021d0a030f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12959.length) := [(0xa5d69c05b2ac,2,51),(0x1d195f29699d8,2,57),(0x27f80af57308,3,22),(0x108ea95495f8c,3,29),(0x16d5076ee234,3,34),(0xdf96bbfff9ec,3,54),(0x1a820195d7e0,10,51),(0x3265d3b53978,11,35),(0xf7bb1263d88,14,44),(0xddaecd6fdec,14,50),(0xbe08724c6d8,14,51),(0x6b46fd557f8,14,53),(0x8ca2c160068,14,57),(0x180717f79b40,14,59),(0x42bfe342280,15,53),(0x1637d0bea208,17,35),(0x29784bb3f740,22,46),(0x1b5b6be7bdc8,22,51),(0x42c1302e398c,22,53),(0x3be340a4998,22,55),(0x30aecf6778d0,22,57),(0x392e902b76c,22,59),(0xe5c45472070,24,29),(0x19038cd8e9f8,24,44),(0xba71a31f584,24,47),(0xecd37b3c118,24,48),(0x128b86685398,24,53),(0xd4272235908,24,55),(0x12cd4aec05c0,24,56),(0xb76e3745544,24,57),(0x9b62c724cb4,24,59),(0x8baa6363264,25,46),(0x3189426fe30,26,26),(0xd7610a81c18,26,46),(0x7bd72617b78,26,47),(0x10164341b9c8,26,53),(0x3502b355ebc4,26,57),(0xab845f4932c,27,46),(0x1280193990e4,27,53),(0x73996e0a9a8,28,46),(0x41977c21adcc,29,44),(0x2ecbdc51fa50,29,46),(0x177cb2b7000c,29,51),(0x537553321f6,29,52),(0x24fe52792dc,29,53),(0x6e6399aff80,29,55),(0x7c545177573c,29,57),(0x2fee94dca660,29,59),(0x1cc8a075765c,29,60),(0x1875509b5ce8,31,46),(0x84efd02f158,32,32),(0x1f8fbe4951d4,32,51),(0x295a5ed3dbb4,33,53),(0x8054581ecf8,33,54),(0x13d67ad02f85c,34,44),(0x3c01ef97cf5c,34,48),(0x268625fdc736,34,52),(0x22d2e7a907b8,34,55),(0x10f2bc52a5f5c,34,60),(0xadf129bd56,38,53),(0x1b5124eebe8,40,53),(0x4021a7a020e,41,46),(0x2e731c182d2,42,60),(0x4c89d1d287d0,44,60),(0x12cab89dbfa8,45,46),(0x264f4587306,46,48),(0x432c3b3df2d9,46,54),(0x2d7bd20f302c,46,55),(0x23c2e106cae4,46,60),(0x1e2948ce8062,48,54),(0x265d07cffdfc,48,55),(0x12f3dae2ebdc,51,54),(0x1b4b2eb74fe1,52,54),(0x3903fe53215,53,54),(0x931d23ba7dd5,54,57),(0x37142116c918,54,60),(0x910549974b6,55,55),(0x5bcdc586cd62,55,57),(0x2d1d4a3c3fe0,55,60),(0x8bed4ac0d05a,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t12959 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12959

namespace W113Vega13.C00.N12962
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12962
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12962.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3b0f0c972ac7a8edafd4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x68fc4f674bb84f999a64,0x111001020011,[.raw 2 0x357dff5 27 0x13e02053d193705360a3505340530142e0820021f041910182d17]⟩,⟨2,0x4ca20d2c5ace71abfd84,0x1000120111100,[.raw 2 0x1fdf55f 27 0x53d193705360a3505340530142e0820021f041910182d17013202]⟩,⟨2,0x62fef9b88585b07f38c,0x110021000111,[.raw 2 0x35fdfd5 10 0x12d0201380136013506]⟩,⟨2,0x57720a6bd80907711f50,0x1001010110002,[.raw 2 0x1f775ff 10 0x13602013a0139013306]⟩,⟨2,0x5e274b07ae9765f7ae8,0x2100100111100,[.raw 2 0x37df55f 6 0x13c02012b02]⟩,⟨2,0x498290b8abac7fdd7574,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013802]⟩,⟨2,0x6ca0f390a35bce20aa4,0x111001010021,[.raw 2 0x357ddfd 10 0x13e0201380137013506]⟩,⟨2,0x1ea20066c3a15298e5a0,0x1001010201011,[.raw 2 0x1f77f75 10 0x139020304012c020a04]⟩,⟨2,0xb7fd532bf33e1b166e0,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1207d81b3db9d24f70c,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1360201380135012d06]⟩,⟨2,0x439095f7e2a9e3147510,0x110101011120,[.raw 2 0x35ddd5f 6 0x13a02013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12962.length) := [(0x2046c47a92bdb680ef60,2,39),(0x11363eccc63de5223eec8,3,22),(0xb30d9b39f07a2de2ef40,3,24),(0x69510dd854af92b3ae5c,13,46),(0x98b87f4c1e1544261454,13,51),(0x317d4563fe4f43242ba4,13,57),(0x223b971a9a2ba6f314c,14,14),(0x5f731ba0cde6289c7c58,14,53),(0xa91d485d415dd79c7650,14,55),(0x2b343cbb47df5bc681b0,15,51),(0x1c73d21f8512a1c500c0,15,57),(0x1dcb0e2f51eee13cebbc,16,46),(0x141e98545f3dcc6e5d1c,17,17),(0x7541e85240ba039a2b68,18,46),(0x653a49ab07082e6ec0,20,39),(0x2190c8ac32c5e11df820,20,51),(0x2ea48786d94ffc8dfb88,21,51),(0x14cfc222641c234ac8e40,21,57),(0x488e74f671a8ba2ce7c0,22,46),(0x5b8fccfe97a982744abc,22,61),(0x59e09eb70a82c94b03c0,24,24),(0x414dfae2d966e2114b58,24,32),(0x8317fdb66e1cc2ae04b0,24,48),(0x1171c4fec6062321060fc,24,51),(0x7ad1d930f51e27e9c2f8,24,56),(0xaadafab8bd20108c9f0c,24,61),(0x334157ca55cba045bf38,25,29),(0x73dd5fdde15194c47b28,25,46),(0x620bbc5409bb5a70815c,25,57),(0x404b809b58b23facb484,25,62),(0x229e06b5977c7b7c6968,26,46),(0x1924f1d84f53608d63cc,26,47),(0x78689f4bec6ec56c6b4,26,51),(0x13c5772779a27ffbde65c,26,57),(0xcda773ac7e2b7b913d44,26,60),(0x757a52a3809623683344,26,62),(0x3b11874488bde592adbc,27,51),(0x11d818738553cb1aacf10,29,35),(0xea77f254e1d9e68ab2e4,29,56),(0x9d1d4ccbdf8a37aac4d0,29,61),(0x5e97396f597afe380848,32,32),(0x2ac58250293c6027844,32,40),(0x1e2e0d19bff008c320a0,32,44),(0x4edf8e3e80e99b06bd7c,32,46),(0x20f0fddbdbfa72aec8e0,32,54),(0x9aa643a18f47270ebc98,32,57),(0x7782d5e070b7ef59d4e0,33,46),(0xbeaede1ff391890cd648,33,51),(0x1019a7f8079ed264ffd10,33,53),(0x1d49f23bc1a60f22c37c,33,57),(0x136954b3c1c4396454b20,33,62),(0x19b70d8f1314f9ea0e8c,34,61),(0x1aad9a0ae071e0af80b0,35,40),(0xc1956eb0fd6b44a3530,35,41),(0x2ebbd42ed156155937e0,35,46),(0x3fbbc2e97a06fe5133e,38,55),(0x23afb30ab55d04c4a444,38,57),(0x58077ac1be767a58fc,39,43),(0x94374f79fd3cdfcfc2,39,58),(0x1cb0b60ac1e8fda85a12,39,62),(0x9c002d22209dce52670,40,46),(0xb9f56aede453c50adba,40,48),(0xa87b946988af8aa4d14,40,55),(0x48dc33b604642124c82,41,51),(0xd21f1493c749c01c5a0,42,53),(0xbb8fc6ece24525a2827,43,43),(0x18842212f4cf1f7d16bd4,43,50),(0x3d65a448a4fa491fac70,43,62),(0x937fa645428e39e9bbf6,46,46),(0x1bdb48b95839d2119542a,47,61),(0xec36e3dfcf1dcc65b738,48,50),(0x4e9df270c63fc27874fa,48,51),(0x366fd3d328eafbfe3e5c,48,53),(0xde3d0489392058e9a3a8,50,55),(0x5af12bec28993addbad4,53,55),(0x2cb9d3ef53fc4199987e,54,54),(0x243edca23fe022270046,54,61),(0x3d93fb6188850967bdd1,56,56),(0x41bacda9bcebe79a5c,60,60),(0xa4bc43ceb06a91d8b2b8,60,61)]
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
theorem conclusion : AffineWireTree.Solves t12962 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12962

namespace W113Vega13.C00.N12963
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12963
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12963.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x80cf1afeeea0b2,0x110201010011,[.raw 2 0x35fddf5 34 0x373d3c37053605353730412e052d01293c231620321d0219080d01af1b013e020904]⟩,⟨2,0xfb535b965319e2,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013e02]⟩,⟨2,0xd16bdc436714fc,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x70d8b0347f331c,0x111021000011,[.raw 2 0x357dff5 29 0x13202053e0a3d1e370a350a340a30192e052d0a2006191618020f4119]⟩,⟨2,0x1ae7f6ddeaf0e78,0x1000120111100,[.raw 2 0x1fdf55f 29 0x53e0a3d1e370a350a340a30192e052d0a2006191618020f4119013202]⟩,⟨2,0x8b1b76a96a242,0x2100100111100,[.raw 2 0x37df55f 6 0x13c02012b02]⟩,⟨2,0xa93c1168b8a5c0,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013802]⟩,⟨2,0x1245c29293bb040,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13902012a012901280127012614214620141a01af11]⟩,⟨2,0x3bcf8aee51977a,0x1001010201011,[.raw 2 0x1f77f75 10 0x139020304012c020a04]⟩,⟨2,0x57508de3febe2,0x1001010100021,[.raw 2 0x1f777fd 6 0x13902013a02]⟩,⟨2,0xf2843be5100d92,0x1001210101100,[.raw 2 0x1f7775f 34 0x13e020904373d3c37053605353730412e052d01293c231620321d0219080d01af1b]⟩,⟨2,0xe2780d062b1fb0,0x110101011102,[.raw 2 0x35ddd5f 17 0x5360a33042102200218020d0f0d013902]⟩,⟨2,0x3b10bf85e7df6e,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013902]⟩,⟨2,0x1f3df256df6ede,0x1001010110002,[.raw 2 0x1f775ff 10 0x13602013a0139013306]⟩,⟨2,0x3a373474ad5bbe,0x1000010100112,[.raw 2 0x1ff77d7 23 0x137020a340a330532052e0220061d02180a090a031413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12963.length) := [(0x8616976e3359634,3,13),(0x16b597f614296bc,3,14),(0x5ce6a632a1beec,3,22),(0x6c94b6b86b7c818,3,26),(0x7390c415a395d54,3,29),(0x6e41742950eea,9,39),(0x16758660ba800688,10,62),(0x235e2174edeca9a,13,51),(0x13563de21583c08,14,14),(0x15f5f05cebc70,14,39),(0x524c55e97326a6,14,50),(0x367e051770fb0e,14,51),(0x15a6579efe852cc,14,53),(0x4d282fb6bd686b4,14,57),(0x53879200f1dab6,16,46),(0xb6c3180439a9a4,18,35),(0x2e73531950df76,18,46),(0x20832a898e779e4,22,35),(0xd72b1b63a7c796,22,43),(0x2d1f88840d0de06,22,50),(0x15646b9407232f0,22,51),(0x74f7557ceeff1e,22,57),(0x1f11c0168c704ca,22,61),(0x125916eb4721a2,23,46),(0x1206e2cad3003c0,24,24),(0xa2e523bbb7d6a,24,39),(0x5e435335819a14,24,50),(0x6b82183f7b795c,24,51),(0x145cf4ba299b20a,24,56),(0x246e9b1eaf70156,24,62),(0x36dd242134eaf0,25,35),(0x8ada4d8a89427e,25,46),(0x2051f532df17d62,26,46),(0x4a9827ef8a14c10,26,57),(0x2a2ec569fac81e0,26,60),(0x1256316954209ac,26,61),(0x6648844d3d0600,29,32),(0xa2a2b1c2218e0,29,51),(0x3b7e0c07c038b7a,29,56),(0x627a9ce541e313e,29,61),(0xb0bdf9e00ea5a8,30,46),(0x1bfc933033cf8a,31,46),(0x116fd873160806,32,39),(0x46f07587f5007b0,32,51),(0x12c28398ba43eda,32,53),(0x259d53826b47834,32,62),(0x100e985811a19bc,33,46),(0x12edc18239a32dc,33,51),(0x19aac65bcaf0702,33,53),(0x30f0b618ac4cab2,33,57),(0x1bb1a638c569fca,33,60),(0x27f42d2087b5e0,35,39),(0x1ccf87932f5ee0,35,40),(0xcf2afd5d3830ea,35,41),(0x80ea32ebe43cf,39,53),(0x3608533f3789f7d,43,50),(0x65926b727e0a3cb,43,57),(0x8e6be15628d4fd,45,53),(0x465ef05aa45ad40,46,46),(0x3d00e2f50bff58e,46,52),(0x3845ba1cddacdaa,46,55),(0x38a74645c91a5d8,46,62),(0x32d87b3c129053b,48,48),(0x14090db106d9a85,48,53),(0x3b65c17105126e1,48,54),(0x1a2c8d8f94a77a9,51,53),(0x453e53cfa774e11,51,58),(0x2360adf27c0f5ff,52,54),(0x6cad74b45aec39,53,53),(0x39ad7b94aea1c5c,53,55),(0x239455317058166,53,62),(0x28a87d28711444b,54,54),(0x5b18422b36e8c3,54,55),(0x5cd7c0b21010bb4,54,61),(0x354ebb8930c0163,54,62),(0x2b7abda030865d6,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t12963 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12963

namespace W113Vega13.C00.N12964
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12964
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12964.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x29c59,0x110101011120,[.raw 2 0x35ddd5f 6 0x13a02013902]⟩,⟨2,75452,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013902]⟩,⟨2,0x20e7e,0x1000120111100,[.raw 2 0x1fdf55f 23 0xa370535053405300a2e052c0220021906181413013202]⟩,⟨2,0x1dd83,0x1001010110002,[.raw 2 0x1f775ff 10 0x13602013a0139013306]⟩,⟨2,0x1ad56,0x1001010120001,[.raw 2 0x1f777fd 6 0x13602013a02]⟩,⟨2,43317,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013c02]⟩,⟨2,0x1fc19,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,12618,0x1011010201011,[.raw 2 0x1d77f75 27 0x1e390a340a320f30192e2823041d021c0816061414033217012c02]⟩,⟨2,43129,0x110101001112,[.raw 2 0x35ddf57 10 0x13a0139013306013602]⟩,⟨2,52535,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013802]⟩,⟨2,55919,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013c02]⟩,⟨2,24273,0x111021000011,[.raw 2 0x357dff5 23 0x132020a370535053405300a2e052c0220021906181413]⟩,⟨2,3263,0x111201010001,[.raw 2 0x357ddfd 25 0x53d0a360a330532052e052c081d0218141101380137013506]⟩,⟨2,19454,0x1000010101112,[.raw 2 0x1ff7757 23 0x137020304053d0a360a330532052e052c081d02181411]⟩,⟨2,1934,0x2011010101100,[.raw 2 0x3d7775f 10 0x13d02013b0139012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12964.length) := [(29211,0,0),(58431,0,1),(59131,0,2),(59816,0,3),(59462,0,4),(59616,0,5),(59701,0,6),(59342,0,7),(59501,0,8),(58795,0,9),(59831,0,10),(59130,0,11),(59906,0,12),(28894,1,1),(58392,1,2),(60035,1,3),(59485,1,4),(59917,1,5),(59808,1,6),(59919,1,7),(59506,1,8),(58402,1,9),(60240,1,10),(58855,1,11),(59361,1,12),(28912,2,2),(58943,2,3),(59232,2,4),(60231,2,5),(59702,2,6),(60576,2,7),(59677,2,8),(58429,2,9),(60025,2,10),(58424,2,11),(57861,2,12),(0x2e2d89,2,53),(29143,3,3),(59097,3,4),(59616,3,5),(59225,3,6),(59783,3,7),(59524,3,8),(59436,3,9),(58994,3,10),(58951,3,11),(58152,3,12),(0x20d24,3,26),(0x275344,3,29),(0x294bf0,3,60),(0x19ea26,3,61),(29678,4,4),(59399,4,5),(59243,4,6),(59423,4,7),(59459,4,8),(59305,4,9),(59181,4,10),(59202,4,11),(58959,4,12),(29348,5,5),(59023,5,6),(58545,5,7),(59080,5,8),(59906,5,9),(58874,5,10),(59907,5,11),(60112,5,12),(29567,6,6),(59055,6,7),(59108,6,8),(59688,6,9),(59050,6,10),(59587,6,11),(59431,6,12),(29146,7,7),(59004,7,8),(59998,7,9),(58846,7,10),(60079,7,11),(60681,7,12),(29643,8,8),(59580,8,9),(59074,8,10),(59481,8,11),(59582,8,12),(29281,9,9),(59994,9,10),(58783,9,11),(58828,9,12),(29376,10,10),(59779,10,11),(59544,10,12),(29398,11,11),(58491,11,12),(28547,12,12),(0x5f833,13,46),(72112,13,51),(0x87c96,13,57),(0x3a823,14,51),(31161,15,53),(0x269db,22,53),(69718,23,46),(7846,24,29),(0x26a08,24,46),(0x71bdc,24,51),(0x11d6ea,24,57),(9434,24,60),(6025,25,29),(0x2fa30,25,46),(0x355e1,26,53),(48233,27,53),(0x2a2c1,29,31),(0xb986f,29,44),(0x62b9d,29,45),(0x31ac7,29,46),(0x1976c,29,50),(0x896c6,29,56),(0x56974,29,57),(0x3cd09,29,59),(0x44dd7,31,61),(84092,32,32),(0x51614,32,46),(0x3469f,32,53),(0x486f7,33,46),(0x207b8,33,53),(0xa2151,34,55),(0x1ee96,34,56),(0x11a304,35,55),(0xedeae,35,56),(0x59ab8,36,61),(17317,38,53),(1544,39,44),(0x1923e,43,46),(0x36f81,43,51),(0x10ae13,43,57),(0x26dac,44,56),(0xd629a,44,61),(0x42428,45,46),(0xeb2a4,45,51),(0x4d2cd,45,53),(0x32f763,45,57),(0x14a49f,46,48),(0x39b44,46,50),(0x525a8,48,51),(0x6e552,48,53),(0x223b6,48,54),(0x840ab,48,61),(0x10c454,50,61),(0x3ef63,51,53),(0x4ffed,51,55),(0x5fd8a,51,58),(27631,51,59),(0x1bff6,53,54),(57307,53,61),(0x2a5f2,54,56),(0x19d23,55,57),(0x8c1cf,56,60),(0x9d763,56,61),(0x7dd07,57,58),(0xe2665,57,61),(0x994d6,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(581,![7,24,40,11,3,-25,-11,-33,-10,25,-19,24,38]),(644,![40,-22,-12,38,6,-14,-14,7,-20,7,2,15,-17]),(1706,![3,-3,8,21,26,5,-22,-10,40,-4,-28,-29,-9]),(19963,![2,-3,4,-1,-3,-2,3,-1,2,1,2,-2,-2]),(560,![34,40,0,-37,-10,-2,-11,7,-1,16,-21,-1,-39])]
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
theorem conclusion : AffineWireTree.Solves t12964 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12964

namespace W113Vega13.C00.N12965
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12965
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12965.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1773472c030755a128,0x110101001112,[.raw 2 0x35ddf57 8 0x133020104013602]⟩,⟨2,0x558b88ddb1df090fe2,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013802]⟩,⟨2,0x49e7065229b83d5b3e,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013902]⟩,⟨2,0x8d25ca1bfd2ae59be,0x110101011102,[.raw 2 0x35ddd5f 17 0x5360a33042102200218020d0f0d013902]⟩,⟨2,0x81a6f8b084fe2821dc,0x1000120111100,[.raw 2 0x1fdf55f 23 0xa370535053405300a2e052c0220021906181413013202]⟩,⟨2,0x3feb657db77ee057a6,0x1001010110002,[.raw 2 0x1f775ff 8 0x136020133020104]⟩,⟨2,0x2e8fd0090fef3d0066,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x114269ecca3d53c35c,0x1011010201011,[.raw 2 0x1d77f75 29 0x19b3b6939012834210a1f141d0a1a14191e160a12141001cd17012c02]⟩,⟨2,0x5a5fcaf157540a4678,0x111021000011,[.raw 2 0x357dff5 23 0x132020a370535053405300a2e052c0220021906181413]⟩,⟨2,0x399585486206f029b0,0x1001010120001,[.raw 2 0x1f777fd 6 0x13602013a02]⟩,⟨2,0x112a296482d4594e10,0x110121001110,[.raw 2 0x35ddf57 8 0x135020604013602]⟩,⟨2,0x19c187b1589f8b4f2,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x136020135020604]⟩,⟨2,0x72aa6f01d28ccc642,0x1001120111000,[.raw 2 0x1f5f57f 10 0x1380136013506012d02]⟩,⟨2,0x72423f47961dd76242,0x1001010100021,[.raw 2 0x1f777fd 6 0x13902013a02]⟩,⟨2,0x375729bb8d1da1728,0x1001010201011,[.raw 2 0x1f77f75 25 0x139020304053b0a370a2c052b0820061d0218020f020e1413]⟩,⟨2,0x19415ae34545cab98,0x1000210101110,[.raw 2 0x1ff7757 23 0x1380137013506053b05360a33052c061d0218020d0f0f]⟩,⟨2,0x2577a24cf1521018d8,0x1021010100001,[.raw 2 0x1f777fd 27 0x693b553732362d330530052e0f2c0126241d0218040e5f17013a02]⟩,⟨2,0x13321e4bec6600cad8,0x1001020111001,[.raw 2 0x1f7f57d 10 0x134020135012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12965.length) := [(0x35c18bfa986bbdab40c,3,14),(0x104f5500d5142758fc8,13,55),(0x516c6922507b5f8c2c,14,14),(0x3508a53392a02e680,14,39),(0x66b538df86460418d8,14,50),(0xc78ca5504f532b5bbe,14,51),(0x5b9ceb626675d8dcb4,14,53),(0x4b1e3f76dee4590c44,14,57),(0x3c7381e05d7294a5c,15,55),(0x24a52af428fbf05848,16,24),(0x1ea6e48bcb4d7d1700,17,17),(0x4ca3d72f3f8cd7561c,17,26),(0xbfaa7552661c3c4d08,17,29),(0x6ac297415a4fc0f486,17,58),(0x743f7792b8615a6ce8,18,59),(0x34905a4fb84c87834,21,53),(0x73de9a1b6a44a1bc2c,21,55),(0x59a0391e7e72deb812,21,57),(0x59a5477a9ac52be596,22,46),(0x1a2538071ab2964583a,22,53),(0x4a64c03904366c14f4,23,29),(0x13e51eec6cb7bbad96,23,59),(0x6b380c70bd4046ea0,24,32),(0x56b1f4723905f0dd74,24,36),(0x9d8415a67481db9e52,24,44),(0x142c63b4fe64d81b60e,24,47),(0x151a951c65dc9ca48ac,24,48),(0x88e08441e926b9ba6a,24,55),(0xb985903e0be3c11e48,25,29),(0x34905a4fb84c87834,25,43),(0x27a9b2dd7249fcbb7a,25,46),(0x2be117e53c12c75e90,25,54),(0x2e29bd981ce5c87274,25,55),(0x9e28a2162981655624,25,57),(0x18e6e61853e71a8aaa4,25,59),(0x220200dbaeba9944a4,26,26),(0x1532a09c9edfc7eca2a,26,46),(0x265c1b45d839304cf2,26,47),(0x37fae2b418a1d0f75e,26,55),(0x1d6b258fb1341e6a414,26,57),(0x48658ddee964f4a57a,27,45),(0x7b888beb5dea7948ac,28,46),(0x13a2764f34d2dc4724,29,30),(0x505042721240a3f890,29,31),(0x2414f006deca274000,29,33),(0x1922d50e86a91c13f4,29,46),(0x2058ddcfb33e410a42,29,58),(0x59a5477a9ac52be596,30,59),(0x2460ad3876c5344346,31,43),(0x133235428b8253519a,31,51),(0x30aa32dff8a713a906,32,53),(0x1e022a832be3df99446,33,46),(0x117321c35277b1e2600,33,53),(0xbe389fcbcd46a8a31a,33,54),(0x72840e76165052b19,38,44),(0x14c2470dd887bc8e66,38,55),(0x1226aa7737529dd3f0,38,57),(0x2a1db53928f02fa608,38,59),(0x40f35066cdaffe3d6,39,43),(0x2678ccc7d38141819b,39,44),(0x841e0691a6daae56b,39,59),(0x235e915b1d49c4cc6,40,46),(0xca0ad71a2a2e55cc,40,54),(0x656dd419bc3bb950b,40,55),(0x9433a220899094c2e,40,59),(0x1e86589da9e3eee91,41,44),(0xc06841e40da3b9e85,41,46),(0x99c433fc7bf3b7e31,41,55),(0xa68e5c0c64ce53fba,41,59),(0x370a9b0d61d0a516,42,45),(0x34f2a5b8c533dfab5,42,53),(0x17df575273af5948e96,46,46),(0x13ac9c294f64dab4a82,48,48),(0x12caab6e80ad530d840,50,51)]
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
theorem conclusion : AffineWireTree.Solves t12965 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12965

namespace W113Vega13.C00.N12966
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12966
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12966.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2085147908e942f0f4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xcecc0e88baa82bdb8,0x1001010101102,[.raw 2 0x1f7775f 25 0x13a0203020206053a05370535052e02210220041d02190a11]⟩,⟨2,0xac939d0af2e516954,0x100101211100,[.raw 2 0x37ddd5f 10 0x12c020304012b022204]⟩,⟨2,0x66797b27fae615c294,0x110201010011,[.raw 2 0x35fddf5 27 0x53a05370535052e02210220041d02190a11013a01380135020208]⟩,⟨2,0xc2053b784aadcc048,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x35a17d433f73be4474,0x1001210101100,[.raw 2 0x1f7775f 27 0x13a01380135020208053a05370535052e02210220041d02190a11]⟩,⟨2,0x3a196e7dbf8aacfdd4,0x1001010110002,[.raw 2 0x1f775ff 8 0x136020133020104]⟩,⟨2,0x31689c023f8cc2dccc,0x110101001112,[.raw 2 0x35ddf57 8 0x133020104013602]⟩,⟨2,0x4a69b612b857f469f8,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13902012a012901280127012614214620141a01af11]⟩,⟨2,0x13754ea6f0bbd1dae4,0x1001010100002,[.raw 2 0x1f777ff 20 0x13a02012a01290128012701265a21141a01af0f]⟩,⟨2,0x1051a004e75bfc283c,0x1001010101002,[.raw 2 0x1f7777f 29 0x13a0203040f37052e052d052c082102200a1d04180215020f020e1e17]⟩,⟨2,0x24c93e1fa0782e9364,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013802]⟩,⟨2,0xa47137d251a01b60,0x110021000111,[.raw 2 0x35fdfd5 10 0x12d0201380136013506]⟩,⟨2,0x66aa915cb9c72ef08,0x111021000011,[.raw 2 0x357dff5 23 0x132020a370535053405300a2e052c0220021906181413]⟩,⟨2,0x518547d08310c86158,0x1000120111100,[.raw 2 0x1fdf55f 23 0xa370535053405300a2e052c0220021906181413013202]⟩,⟨2,0xc1812b8f1109ca5d8,0x110101210100,[.raw 2 0x35ddddf 10 0x12c020a040139020304]⟩,⟨2,0xe4006089fa25a62c,0x111101210000,[.raw 2 0x355ddff 38 0x2933a4b354b2e4b2c02290527082603902301822001f01d1e1932181e14048d1b0137020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12966.length) := [(0x2af46b6d5a07d2d850,3,15),(0x11e401326685d4e878,3,38),(0x40328e19c464052c90,9,19),(0x1dc63da74eabf3f850,11,14),(0x21406b9bbc6e6192280,11,26),(0x934f5417667e55788,13,17),(0x1c2ab809d7c68fad8,13,26),(0x208806c8b73fb66d90,13,51),(0x43032b078abbd1b320,13,55),(0x1929ce7cadc9b8bac8,13,58),(0xc0e2eadb0dfc3918,14,14),(0x27553a7ccac6fd2018,14,17),(0x645c3eb1ac5d81ec0,14,19),(0x2a574e67a54684ec58,14,33),(0xcaa0fd215c056edf8,14,39),(0x74c498c181e2644504,14,45),(0x4d049e3bc498d40b9c,14,53),(0x34fd36d702d9373db0,14,55),(0x179a1dcada78534af8,16,24),(0x368d21a4d0033152d8,17,29),(0x19006528cfee757ea8,17,32),(0x1ff86008cd77328a3c,17,46),(0x39a6a26580d6672ac,17,53),(0x3c944b6d80c003f8,18,26),(0x959ae09e7a5b91a60,18,29),(0x1cb059ea4c26595f50,18,35),(0x65a21fa8410785bac0,18,46),(0x8412fd96a18980e20,19,29),(0x2538dabe3afc097396,20,46),(0x23fa0e5d24902da2ba,21,46),(0x3c99e2beaed1b2b0b8,21,53),(0x4888ae63749f8126ac,21,58),(0x75a9e1801953d5990c,22,45),(0x39a6a26580d6672ac,22,53),(0x344493f3e9130e647c,22,58),(0x1c3a3e87e24eeb80aa,23,46),(0x662bf10df816254b48,24,24),(0x84693b1af47e9cbcf8,24,32),(0x17ba4f21e530601068,24,39),(0x433be8ff703a5b6550,24,44),(0x284bd81514533b3890,25,29),(0x41cce5289383fb98b0,25,35),(0x3c99e2beaed1b2b0b8,25,43),(0x65284472ee22fcd8c0,25,58),(0x47f9514edaa21a5a48,26,26),(0xeaace885675d932662,26,46),(0x5545f7962d3ae2aaa0,26,55),(0x10e9d7dec39d42e2c08,26,58),(0x1f8de8e0100939cf10,29,31),(0x49dd16ca4713dae14,29,39),(0x2a99047e9ef945c3f4,29,44),(0x90875b28a90e0c24f4,29,58),(0x22595b940731dead30,32,32),(0x52a7dd8274e99404c,32,39),(0x87796cb58e44fb3678,32,44),(0xc1febf2e37445005e4,33,46),(0x386134024795b827dc,33,53),(0x4e08e7b6a50cebbf70,35,39),(0x15b0ab8f03efcf5c24,35,40),(0x1363e08ccf224ea8a4,35,41),(0x13db0843f1a3e9c551,38,46),(0xc33e2caf568b82cfc,38,51),(0xc453b8ca2005f6894,38,53),(0x40e6237fd58908b0dc,38,58),(0x108c038aeb75b85a34,39,43),(0x403bdae0dec81e34a,39,46),(0x13edda4923d083508c,39,53),(0x53ce85559773d9f22,40,43),(0x445dbc17f1203e4a,41,43),(0x2af19fe0cf3ab03c1,41,46),(0x86d352b08dc2f9a49a,48,48),(0x7a39393d8ca7d422aa,48,58),(0x1f23a51247f5cd2ddac,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t12966 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12966

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve12966 : AffineWireTree.Solves t12966 goal := N12966.conclusion
theorem solve12965 : AffineWireTree.Solves t12965 goal := N12965.conclusion
theorem solve12964 : AffineWireTree.Solves t12964 goal := N12964.conclusion
theorem solve12963 : AffineWireTree.Solves t12963 goal := N12963.conclusion
theorem solve12962 : AffineWireTree.Solves t12962 goal := N12962.conclusion
theorem solve12961 : AffineWireTree.Solves t12961 goal := AffineWireTree.combine t12961 l12961 goal solve12962 solve12963
theorem solve12960 : AffineWireTree.Solves t12960 goal := AffineWireTree.combine t12960 l12960 goal solve12961 solve12964
theorem solve12959 : AffineWireTree.Solves t12959 goal := N12959.conclusion
theorem solve12958 : AffineWireTree.Solves t12958 goal := AffineWireTree.combine t12958 l12958 goal solve12959 solve12960
theorem solve12957 : AffineWireTree.Solves t12957 goal := AffineWireTree.combine t12957 l12957 goal solve12958 solve12965
theorem solve12956 : AffineWireTree.Solves t12956 goal := AffineWireTree.combine t12956 l12956 goal solve12957 solve12966
theorem solve12955 : AffineWireTree.Solves t12955 goal := N12955.conclusion
theorem solve12954 : AffineWireTree.Solves t12954 goal := N12954.conclusion
theorem solve12953 : AffineWireTree.Solves t12953 goal := AffineWireTree.combine t12953 l12953 goal solve12954 solve12955
theorem solve12952 : AffineWireTree.Solves t12952 goal := N12952.conclusion
theorem solve12951 : AffineWireTree.Solves t12951 goal := N12951.conclusion
theorem solve12950 : AffineWireTree.Solves t12950 goal := AffineWireTree.combine t12950 l12950 goal solve12951 solve12952
theorem solve12949 : AffineWireTree.Solves t12949 goal := N12949.conclusion
theorem solve12948 : AffineWireTree.Solves t12948 goal := AffineWireTree.combine t12948 l12948 goal solve12949 solve12950
theorem solve12947 : AffineWireTree.Solves t12947 goal := AffineWireTree.combine t12947 l12947 goal solve12948 solve12953
theorem solve12946 : AffineWireTree.Solves t12946 goal := AffineWireTree.combine t12946 l12946 goal solve12947 solve12956
theorem solve12945 : AffineWireTree.Solves t12945 goal := N12945.conclusion
theorem solve12944 : AffineWireTree.Solves t12944 goal := N12944.conclusion
theorem solve12943 : AffineWireTree.Solves t12943 goal := AffineWireTree.combine t12943 l12943 goal solve12944 solve12945
theorem solve12942 : AffineWireTree.Solves t12942 goal := N12942.conclusion
theorem solve12941 : AffineWireTree.Solves t12941 goal := N12941.conclusion
theorem solve12940 : AffineWireTree.Solves t12940 goal := AffineWireTree.combine t12940 l12940 goal solve12941 solve12942
theorem solve12939 : AffineWireTree.Solves t12939 goal := N12939.conclusion
theorem solve12938 : AffineWireTree.Solves t12938 goal := AffineWireTree.combine t12938 l12938 goal solve12939 solve12940
theorem solve12937 : AffineWireTree.Solves t12937 goal := N12937.conclusion
theorem solve12936 : AffineWireTree.Solves t12936 goal := AffineWireTree.combine t12936 l12936 goal solve12937 solve12938
theorem solve12935 : AffineWireTree.Solves t12935 goal := AffineWireTree.combine t12935 l12935 goal solve12936 solve12943
theorem solve12934 : AffineWireTree.Solves t12934 goal := AffineWireTree.combine t12934 l12934 goal solve12935 solve12946
theorem solve12933 : AffineWireTree.Solves t12933 goal := N12933.conclusion
theorem solve12932 : AffineWireTree.Solves t12932 goal := N12932.conclusion
theorem solve12931 : AffineWireTree.Solves t12931 goal := N12931.conclusion
theorem solve12930 : AffineWireTree.Solves t12930 goal := AffineWireTree.combine t12930 l12930 goal solve12931 solve12932
theorem solve12929 : AffineWireTree.Solves t12929 goal := AffineWireTree.combine t12929 l12929 goal solve12930 solve12933
theorem solve12928 : AffineWireTree.Solves t12928 goal := N12928.conclusion
theorem solve12927 : AffineWireTree.Solves t12927 goal := AffineWireTree.combine t12927 l12927 goal solve12928 solve12929
theorem solve12926 : AffineWireTree.Solves t12926 goal := N12926.conclusion
theorem solve12925 : AffineWireTree.Solves t12925 goal := N12925.conclusion
theorem solve12924 : AffineWireTree.Solves t12924 goal := N12924.conclusion
theorem solve12923 : AffineWireTree.Solves t12923 goal := N12923.conclusion
theorem solve12922 : AffineWireTree.Solves t12922 goal := AffineWireTree.combine t12922 l12922 goal solve12923 solve12924
theorem solve12921 : AffineWireTree.Solves t12921 goal := AffineWireTree.combine t12921 l12921 goal solve12922 solve12925
theorem solve12920 : AffineWireTree.Solves t12920 goal := N12920.conclusion
theorem solve12919 : AffineWireTree.Solves t12919 goal := N12919.conclusion
theorem solve12918 : AffineWireTree.Solves t12918 goal := AffineWireTree.combine t12918 l12918 goal solve12919 solve12920
theorem solve12917 : AffineWireTree.Solves t12917 goal := AffineWireTree.combine t12917 l12917 goal solve12918 solve12921
theorem solve12916 : AffineWireTree.Solves t12916 goal := AffineWireTree.combine t12916 l12916 goal solve12917 solve12926
theorem solve12915 : AffineWireTree.Solves t12915 goal := N12915.conclusion
theorem solve12914 : AffineWireTree.Solves t12914 goal := N12914.conclusion
theorem solve12913 : AffineWireTree.Solves t12913 goal := N12913.conclusion
theorem solve12912 : AffineWireTree.Solves t12912 goal := AffineWireTree.combine t12912 l12912 goal solve12913 solve12914
theorem solve12911 : AffineWireTree.Solves t12911 goal := N12911.conclusion
theorem solve12910 : AffineWireTree.Solves t12910 goal := AffineWireTree.combine t12910 l12910 goal solve12911 solve12912
theorem solve12909 : AffineWireTree.Solves t12909 goal := AffineWireTree.combine t12909 l12909 goal solve12910 solve12915
theorem solve12908 : AffineWireTree.Solves t12908 goal := AffineWireTree.combine t12908 l12908 goal solve12909 solve12916
theorem solve12907 : AffineWireTree.Solves t12907 goal := AffineWireTree.combine t12907 l12907 goal solve12908 solve12927
theorem solve12906 : AffineWireTree.Solves t12906 goal := N12906.conclusion
theorem solve12905 : AffineWireTree.Solves t12905 goal := N12905.conclusion
theorem solve12904 : AffineWireTree.Solves t12904 goal := N12904.conclusion
theorem solve12903 : AffineWireTree.Solves t12903 goal := AffineWireTree.combine t12903 l12903 goal solve12904 solve12905
theorem solve12902 : AffineWireTree.Solves t12902 goal := N12902.conclusion
theorem solve12901 : AffineWireTree.Solves t12901 goal := N12901.conclusion
theorem solve12900 : AffineWireTree.Solves t12900 goal := AffineWireTree.combine t12900 l12900 goal solve12901 solve12902
theorem solve12899 : AffineWireTree.Solves t12899 goal := N12899.conclusion
theorem solve12898 : AffineWireTree.Solves t12898 goal := AffineWireTree.combine t12898 l12898 goal solve12899 solve12900
theorem solve12897 : AffineWireTree.Solves t12897 goal := N12897.conclusion
theorem solve12896 : AffineWireTree.Solves t12896 goal := N12896.conclusion
theorem solve12895 : AffineWireTree.Solves t12895 goal := AffineWireTree.combine t12895 l12895 goal solve12896 solve12897
theorem solve12894 : AffineWireTree.Solves t12894 goal := N12894.conclusion
theorem solve12893 : AffineWireTree.Solves t12893 goal := AffineWireTree.combine t12893 l12893 goal solve12894 solve12895
theorem solve12892 : AffineWireTree.Solves t12892 goal := AffineWireTree.combine t12892 l12892 goal solve12893 solve12898
theorem solve12891 : AffineWireTree.Solves t12891 goal := AffineWireTree.combine t12891 l12891 goal solve12892 solve12903
theorem solve12890 : AffineWireTree.Solves t12890 goal := AffineWireTree.combine t12890 l12890 goal solve12891 solve12906
theorem solve12889 : AffineWireTree.Solves t12889 goal := AffineWireTree.combine t12889 l12889 goal solve12890 solve12907
theorem solve12888 : AffineWireTree.Solves t12888 goal := N12888.conclusion
theorem solve12887 : AffineWireTree.Solves t12887 goal := AffineWireTree.combine t12887 l12887 goal solve12888 solve12889
theorem solve12886 : AffineWireTree.Solves t12886 goal := N12886.conclusion
theorem solve12885 : AffineWireTree.Solves t12885 goal := N12885.conclusion
theorem solve12884 : AffineWireTree.Solves t12884 goal := N12884.conclusion
theorem solve12883 : AffineWireTree.Solves t12883 goal := AffineWireTree.combine t12883 l12883 goal solve12884 solve12885
theorem solve12882 : AffineWireTree.Solves t12882 goal := AffineWireTree.combine t12882 l12882 goal solve12883 solve12886
theorem solve12881 : AffineWireTree.Solves t12881 goal := N12881.conclusion
theorem solve12880 : AffineWireTree.Solves t12880 goal := AffineWireTree.combine t12880 l12880 goal solve12881 solve12882
theorem solve12879 : AffineWireTree.Solves t12879 goal := N12879.conclusion
theorem solve12878 : AffineWireTree.Solves t12878 goal := N12878.conclusion
theorem solve12877 : AffineWireTree.Solves t12877 goal := N12877.conclusion
theorem solve12876 : AffineWireTree.Solves t12876 goal := AffineWireTree.combine t12876 l12876 goal solve12877 solve12878
theorem solve12875 : AffineWireTree.Solves t12875 goal := N12875.conclusion
theorem solve12874 : AffineWireTree.Solves t12874 goal := AffineWireTree.combine t12874 l12874 goal solve12875 solve12876
theorem solve12873 : AffineWireTree.Solves t12873 goal := N12873.conclusion
theorem solve12872 : AffineWireTree.Solves t12872 goal := AffineWireTree.combine t12872 l12872 goal solve12873 solve12874
theorem solve12871 : AffineWireTree.Solves t12871 goal := N12871.conclusion
theorem solve12870 : AffineWireTree.Solves t12870 goal := AffineWireTree.combine t12870 l12870 goal solve12871 solve12872
theorem solve12869 : AffineWireTree.Solves t12869 goal := AffineWireTree.combine t12869 l12869 goal solve12870 solve12879
theorem solve12868 : AffineWireTree.Solves t12868 goal := N12868.conclusion
theorem solve12867 : AffineWireTree.Solves t12867 goal := AffineWireTree.combine t12867 l12867 goal solve12868 solve12869
theorem solve12866 : AffineWireTree.Solves t12866 goal := AffineWireTree.combine t12866 l12866 goal solve12867 solve12880
theorem solve12865 : AffineWireTree.Solves t12865 goal := N12865.conclusion
theorem solve12864 : AffineWireTree.Solves t12864 goal := AffineWireTree.combine t12864 l12864 goal solve12865 solve12866
theorem solve12863 : AffineWireTree.Solves t12863 goal := AffineWireTree.combine t12863 l12863 goal solve12864 solve12887
theorem solve12862 : AffineWireTree.Solves t12862 goal := N12862.conclusion
theorem solve12861 : AffineWireTree.Solves t12861 goal := N12861.conclusion
theorem solve12860 : AffineWireTree.Solves t12860 goal := AffineWireTree.combine t12860 l12860 goal solve12861 solve12862
theorem solve12859 : AffineWireTree.Solves t12859 goal := N12859.conclusion
theorem solve12858 : AffineWireTree.Solves t12858 goal := N12858.conclusion
theorem solve12857 : AffineWireTree.Solves t12857 goal := AffineWireTree.combine t12857 l12857 goal solve12858 solve12859
theorem solve12856 : AffineWireTree.Solves t12856 goal := AffineWireTree.combine t12856 l12856 goal solve12857 solve12860
theorem solve12855 : AffineWireTree.Solves t12855 goal := N12855.conclusion
theorem solve12854 : AffineWireTree.Solves t12854 goal := N12854.conclusion
theorem solve12853 : AffineWireTree.Solves t12853 goal := AffineWireTree.combine t12853 l12853 goal solve12854 solve12855
theorem solve12852 : AffineWireTree.Solves t12852 goal := AffineWireTree.combine t12852 l12852 goal solve12853 solve12856
theorem solve12851 : AffineWireTree.Solves t12851 goal := N12851.conclusion
theorem solve12850 : AffineWireTree.Solves t12850 goal := AffineWireTree.combine t12850 l12850 goal solve12851 solve12852
theorem solve12849 : AffineWireTree.Solves t12849 goal := N12849.conclusion
theorem solve12848 : AffineWireTree.Solves t12848 goal := AffineWireTree.combine t12848 l12848 goal solve12849 solve12850
theorem solve12847 : AffineWireTree.Solves t12847 goal := N12847.conclusion
theorem solve12846 : AffineWireTree.Solves t12846 goal := AffineWireTree.combine t12846 l12846 goal solve12847 solve12848
theorem solve12845 : AffineWireTree.Solves t12845 goal := AffineWireTree.combine t12845 l12845 goal solve12846 solve12863
theorem solve12844 : AffineWireTree.Solves t12844 goal := AffineWireTree.combine t12844 l12844 goal solve12845 solve12934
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
    have v12844 : Valid t12844 x := by
      refine push_valid 38 t12768 ⟨negLinear l12768, true⟩ x v12768 ?_
      change 0 < evalLinear (negLinear l12768) x
      rw [evalLinear_neg, e12768]
      exact neg_pos.mpr (hneg 3406 (by decide))
    exact solve12844 x (fun j => hw.nonneg _) (weights_mass w hw) v12844
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
