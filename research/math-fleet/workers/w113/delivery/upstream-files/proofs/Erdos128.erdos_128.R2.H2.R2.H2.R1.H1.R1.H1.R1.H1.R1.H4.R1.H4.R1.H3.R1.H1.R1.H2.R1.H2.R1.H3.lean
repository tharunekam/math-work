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
def t12967 := AffineClosure.negative t12767 l12767
def l12967 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t12968 := AffineClosure.positive t12967 l12967
def l12968 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t12969 := AffineClosure.positive t12968 l12968
def l12969 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t12970 := AffineClosure.positive t12969 l12969
def l12970 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t12971 := AffineClosure.positive t12970 l12970
def l12971 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t12972 := AffineClosure.positive t12971 l12971
def l12972 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t12973 := AffineClosure.positive t12972 l12972
def l12973 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t12974 := AffineClosure.positive t12973 l12973
def l12974 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t12975 := AffineClosure.positive t12974 l12974
def t12976 := AffineClosure.negative t12974 l12974
def t12977 := AffineClosure.negative t12973 l12973
def t12978 := AffineClosure.negative t12972 l12972
def t12979 := AffineClosure.negative t12971 l12971
def l12979 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t12980 := AffineClosure.positive t12979 l12979
def t12981 := AffineClosure.negative t12979 l12979
def t12982 := AffineClosure.negative t12970 l12970
def l12982 : Linear 13 := ![-1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t12983 := AffineClosure.positive t12982 l12982
def t12984 := AffineClosure.negative t12982 l12982
def l12984 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t12985 := AffineClosure.positive t12984 l12984
def l12985 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t12986 := AffineClosure.positive t12985 l12985
def t12987 := AffineClosure.negative t12985 l12985
def t12988 := AffineClosure.negative t12984 l12984
def t12989 := AffineClosure.negative t12969 l12969
def t12990 := AffineClosure.negative t12968 l12968
def l12990 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t12991 := AffineClosure.positive t12990 l12990
def l12991 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t12992 := AffineClosure.positive t12991 l12991
def t12993 := AffineClosure.negative t12991 l12991
def t12994 := AffineClosure.negative t12990 l12990
def l12994 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t12995 := AffineClosure.positive t12994 l12994
def l12995 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t12996 := AffineClosure.positive t12995 l12995
def t12997 := AffineClosure.negative t12995 l12995
def l12997 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t12998 := AffineClosure.positive t12997 l12997
def l12998 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t12999 := AffineClosure.positive t12998 l12998
def t13000 := AffineClosure.negative t12998 l12998
def t13001 := AffineClosure.negative t12997 l12997
def t13002 := AffineClosure.negative t12994 l12994
def l13002 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t13003 := AffineClosure.positive t13002 l13002
def l13003 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t13004 := AffineClosure.positive t13003 l13003
def t13005 := AffineClosure.negative t13003 l13003
def t13006 := AffineClosure.negative t13002 l13002
end W113Vega13.C00

namespace W113Vega13.C00.N12975
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12975
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12975.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1a729eafcbf20284fc6,0x11012000011,[.raw 2 0x3d77ff5 12 0x13d020131012e012c020308]⟩,⟨2,0x52bbc97df6e0404adfe,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x2220b146f6f8c7b632c,0x21011000011,[.raw 2 0x3f75ff5 10 0x13d02012e0222020206]⟩,⟨2,0x27882c00679e68e12ea,0x110101010002,[.raw 2 0x35dddff 8 0x13c020131020304]⟩,⟨2,0x68da7a9b7531df48d2,0x110101000112,[.raw 2 0x35ddfd7 19 0x13a01380136013301310130012c030f013402]⟩,⟨2,0xf2ab1569f449e4da76,0x110101001120,[.raw 2 0x35ddf5f 8 0x13702013b022204]⟩,⟨2,0x6127cbe49f3c311162,0x1100102111100,[.raw 2 0x17df55f 12 0x131012e012c020308013d02]⟩,⟨2,0x20e6b7a9fa0d133eab6,0x1001010111002,[.raw 2 0x1f7757f 19 0x13402013a01380136013301310130012c030f]⟩,⟨2,0x6312773d29f874a53a,0x1120100111100,[.raw 2 0x17df55f 10 0x12e0222020206013d02]⟩,⟨2,0x95336244b047c71de,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x20055e43b863864de54,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12975.length) := [(0x1ef9bb87728acbfc3a4,11,14),(0x149a676df3668505704,11,22),(0xf1b09dec5ee962cbe80,11,26),(0x5b84344c7bafcd3f2c4,11,27),(0xe6ca33efe8e8fb6f688,11,33),(0x9b958303ec9ce9ff66,11,38),(0x517da5e1d2310f541a,13,51),(0x8ad2c03b6448a35ae8e,13,54),(0xeb804be6e13655605c,14,14),(0x15e240f31ab3f7b6714,14,49),(0xcfeceafdfefe839ef8,14,54),(0x103d8df942fcc510eda,14,59),(0x413960dd094e799c0a2,15,51),(0x5659f9abde611a8584,15,54),(0x5132693417cd776c084,16,34),(0x5b7e715c7d5efde3c34,16,35),(0xa910628a0851e235074,16,46),(0x3703c3e7a470bab288,16,58),(0x18749cd3179f9a514c,17,17),(0x55284569deeb46a71ba,17,44),(0x38a3c1b72bc9466b2d4,17,55),(0x6f2788ea154ffdbfd30,18,35),(0x4e01b16fb354913f336,18,46),(0xdac27ac3d5b2bb48d8,18,55),(0xfdb99ea1564a9b71a0,18,56),(0x34c272d1e29c6dbfcc,18,57),(0x2a262827d8afffb5eb4,19,35),(0x59c1a623d4944313010,20,35),(0x1932eb8e5601bae1f8c,20,44),(0x2ce27bd02a18b2493d6,21,54),(0x4bbacfc0cc289225184,22,35),(0x1b8f1837a643dda5eee,22,46),(0xcd4f7a9153261d314e,24,38),(0x1aa80476c93911d878,24,39),(0x3ee5f97805e39042fee,24,50),(0x8528ae900bbdcf3bf58,25,34),(0x591825f635a38867ed2,25,46),(0xb7213b4bd3a9ca8f8c,25,51),(0x231e2815b826317a9c,25,53),(0x482a7fa8c57fcb91b8,25,58),(0x1a96f2298cc9734bf050,26,35),(0x6ddfdca9441175d572a,26,46),(0x2dc810f811df60c49a,26,53),(0x6196e3fea4d754333aa,26,55),(0x2032028122130fead2,26,58),(0x2adc260940e8e3156ec,27,54),(0x2178edae2bdb23c94fe,29,44),(0x598f5f7bb4a35a876d8,30,34),(0x824739af06af7c3bf6c,31,34),(0x8fd0194cf9c445a554,31,51),(0x90efdf63aa7c17c072c,32,35),(0x6d21cf51532be1b851e,32,46),(0x1e20039d7e6164cb6c4,32,54),(0x30f96d5d56cd109fc08,33,35),(0x35cb1f0b6cfe71fec2e,33,51),(0x80ce60b5d00fd715fbe,33,54),(0x13ee5dbce97046b6931c,34,44),(0x103880d18cc15ac43b58,34,45),(0xe9d020d80489cf80758,36,57),(0x9ec33a30d8be9b3dd1,38,54),(0x30b230abe3814d9751,39,44),(0x6895300370c43f700d,39,50),(0x2619fbf5aa81267395,39,56),(0xa264cf9eee0afbe091,39,60),(0x85bf88c531122414be,39,61),(0x33d5e50ac976f0c646,40,46),(0x3f82c9079da3560244d,44,47),(0x36717800451f63b02f1,44,51),(0x7d738aad0fd99e47d4b,44,57),(0x3d3a46242ad272c359,44,58),(0x2daf5521974f6f656d6,45,58),(0x9203b995b3e70563472,50,50),(0x1bc7ae62429a31d453d,50,61),(0x927097dc75b46b729e,51,60),(0xc7bec7ee1d5db2394e4,52,56),(0x3b77206f8c267608c03,53,53),(0xa0c1a8e83ba39bf0ac8,54,57),(0x842e43ac297a4f749c9,54,60),(0x76f3df252e857d32285,55,55),(0x14b60bdc3ea21dbbb6c8,56,59),(0x5bc147e8399c3fb44cb,58,58)]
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
theorem conclusion : AffineWireTree.Solves t12975 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12975

namespace W113Vega13.C00.N12976
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12976
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12976.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x45857b0dc03bff6019a46,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013d02]⟩,⟨2,0x17d86fc18d8ee1e64d3f0e,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x6769466cb26a4b8f1964c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13d02013202]⟩,⟨2,0x50a82a9d0fbc96f8b9b92,0x2100100111100,[.raw 2 0x37df55f 6 0x13d02012b02]⟩,⟨2,0x1872c6d1ed15575d12ceb2,0x110101010002,[.raw 2 0x35dddff 8 0x13c020131020304]⟩,⟨2,0x198d4d0b7697e8cd43c6,0x110102001110,[.raw 2 0x35dff57 8 0x137020135020704]⟩,⟨2,0x146abcbed226960d27d8,0x110101002110,[.raw 2 0x35ddfd7 6 0x13702013402]⟩,⟨2,0x9578648740709283dfa82,0x110101001120,[.raw 2 0x35ddf5f 8 0x13702013b022204]⟩,⟨2,0x313dfd620034c63b420ae,0x11011020011,[.raw 2 0x3d75ff5 8 0x139020704013d02]⟩,⟨2,0xd3d78cb2fbc1cbc4ec84,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013702]⟩,⟨2,0x10724147048c91c487039c,0x1001010111002,[.raw 2 0x1f7757f 31 0x13402053d193a0a39053719361e331e310f300f2d142c0a220221081d5a1b]⟩,⟨2,0x22698e7ef94a09f707dc2,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xe4076af15ee6d5a17dd2,0x110101200110,[.raw 2 0x35ddfd7 29 0x53a193905372336052d3c2c012714230a220816061408104619013402]⟩,⟨2,0xa6adac2c824b9a5ecfb7c,0x111011000012,[.raw 2 0x3575ff7 10 0x13202013d0135013006]⟩,⟨2,0x4fc69a7302e6bd6384084,0x1000100111102,[.raw 2 0x1fdf55f 10 0x13d0135013006013202]⟩,⟨2,0xb526aeea0a1a06fb7aee,0x1001010110021,[.raw 2 0x1f775fd 8 0x13b022204013702]⟩,⟨2,0x3325d093b3f52bb2b61e,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013c02]⟩,⟨2,0x7f4b3c3777c81d27c540,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12976.length) := [(0x70d60f6f21727311c0d40,13,51),(0x60c05cddffc00dd74b1da,13,61),(0x864f83d4a3767645fb938,14,14),(0xae3222c23f2b9f24f25aa,14,45),(0x83a4cb1a553478978d20,14,59),(0x17d342eaaa6e85ddf5850e,15,51),(0x94bdf215020cf61a974f4,15,54),(0x46d8920387f83821416f84,16,35),(0x1c04286796c7cdcbc67bde,16,46),(0x3002a6c16273818bdc8084,17,61),(0x1208bf2cd1bfa949196538,18,35),(0x22df6ba87d3a811438d3cc,18,46),(0x6214a8a8fc4bd76413e1a,18,55),(0x9af9311376f716625967c,18,56),(0x76aba41ad78146b9dd344,18,57),(0x1590b5bea138c06f2d7430,20,35),(0xe14d71996cb6fb81649da,20,54),(0x913052a8915366ac36678,21,35),(0x9064d27f2794a6310beca,21,53),(0x9bf6311e4be34bae7df68,22,35),(0x161dd7624e17108b195cf8,22,45),(0x20031adec8879dc6559e72,22,46),(0x9b0e46b63b6f757c27b44,23,35),(0x118f6dea5551df6d5ebf0e,23,57),(0xd48621ca21f13768bd1c4,24,24),(0x69ff66d7742f8aa845f02,24,38),(0x46118d8433e4c7c28f4aa,24,39),(0x25df4929a833b45c28388,24,40),(0x26dd0e37029ac761399964,25,34),(0x13848f726cfdc38c6084d0,25,46),(0x5f3480634d3574693fbce,25,53),(0x1612dc132e03aa2b573fe,25,61),(0xb8f9eb014837eef5ad09cc,26,35),(0xf585ca7610f6afc1c9dc6,26,46),(0x106971bc5315e4653e17a0,26,61),(0x7608a98dd9e4098d2bea2,27,54),(0x21c4aa38323edf07fc4c1e,29,44),(0x24cb6d8e558392cb8f52,29,45),(0xa6142fefc46bea66bf6ac,29,54),(0x215f332c11e6512fca0668,30,46),(0x109611c49c4e5d3f55c0f4,31,34),(0x85565b65d1ff02c859f40,31,50),(0x284c4876282ac60720c8a,31,57),(0x4f46e6c5ae20baae67fa,32,39),(0xca95922102cf02bb5700a,32,53),(0x5a5da1babcfc8da04d822,32,54),(0x141585feb35525513791a0,32,61),(0x33be0150a64ca534d39ae,33,51),(0x2e7964dbc52a6dae46b0ce,33,54),(0x777d85424830ecbf2ec48,33,55),(0xfd19b88e4afb698265dde,33,61),(0x606df0ba5e3b682ad05b6,35,38),(0x983f3af4f9330b91b9444,35,39),(0x839b4aeb16162920c79dc,35,40),(0xd46dca267c81adb384c,38,51),(0x60aa17a8587b4d90fbd2,38,52),(0xd2b85c55c1e46a4d2486,38,53),(0x107e18fb218f2a54ad9671,38,54),(0x6432036ca4b3a2843112f,39,45),(0xeecddba5f6b50c09df2f,39,46),(0x27cb6e874d549f427a2d,39,48),(0x13015b24871da91bbfb65,39,55),(0x5e970671303b54d235d9f,39,57),(0x23c0f12a02a11d455f96e,40,55),(0x472a7b25591c02a591990,41,54),(0x45cdf720215775b5648cf4,45,47),(0x1a4c3b69fcea1b0aea8a68,46,46),(0x3a2b95af5ef026171d18de,46,52),(0xc4721d778c295d1378284,48,51),(0x87fd65e22cc0eadc99be7,50,50),(0x9ae863bc6a3228aa91e2,51,57),(0x21b41db53f311f09160a3a,53,53),(0x7ad557d9c564ba84002aae,56,59),(0x1e44105c90e83e54bb8327,58,58)]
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
theorem conclusion : AffineWireTree.Solves t12976 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12976

namespace W113Vega13.C00.N12977
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12977
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12977.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x18be963b2710a,0x110101010021,[.raw 2 0x35dddfd 8 0x138022404013c02]⟩,⟨2,0x4c5a2866814,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0xbebbde6807ae,0x111012000011,[.raw 2 0x3577ff5 14 0x13202013c01350130012e012c0a]⟩,⟨2,0x3e0f048fece4,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x7ec35e7b0520,0x1001010111120,[.raw 2 0x1f7755f 8 0x13c020404013602]⟩,⟨2,0x3957cf5c83fe,0x110101000112,[.raw 2 0x35ddfd7 19 0x13a01380136013301310130012c030f013402]⟩,⟨2,0x5f64e65a1f0a,0x110102000011,[.raw 2 0x35dfff5 25 0x13602053c033b0335013401330232022e032d022002180615]⟩,⟨2,0xe95bbf10cd4c,0x110012000111,[.raw 2 0x35f7fd5 27 0x12d020f3c053914360a35053405320a2e052c022008180a030f17]⟩,⟨2,0x16db826e8122,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x5e3b1a7c67d8,0x11001010021,[.raw 2 0x3d7ddfd 10 0x13902013c0224020b06]⟩,⟨2,0x38c75f1e3412,0x110101002110,[.raw 2 0x35ddfd7 6 0x13702013402]⟩,⟨2,0x1c381e7cb18c,0x1000102111100,[.raw 2 0x1fdf55f 14 0x13c01350130012e012c0a013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12977.length) := [(0x900d6cd245704,11,26),(0x407706602a5f8,11,53),(0x134a88d337334,13,52),(0xeee24fe4c9d0,13,54),(0x9238c24dcad2,14,45),(0x1b60a5b7679ac,14,60),(0x197dcac5aeb38,15,24),(0x5de215607e3fa,15,45),(0x18ad26c67f000,15,46),(0xe0243bc43b92,15,52),(0x25227aa59588c,15,54),(0x2f37d07159d8c,16,35),(0x2252ebd86660,16,53),(0x22647e5483c6c,17,46),(0x35bb36c6a0738,18,35),(0xfbea1f5faa36,18,46),(0x8b587350a5ee,19,46),(0x3a48b2a26a86,20,54),(0x61549b76072e8,22,35),(0xa5f82584a634,22,45),(0x1b25c433678e4,22,46),(0x4499d161ffa8,23,34),(0x1df57975f5448,24,24),(0x8c15eb3808f0,24,34),(0x636cd7cb551e0,24,35),(0x38435ed69f30,24,38),(0x2bfcab248b9b4,24,50),(0x26686fad3a150,24,54),(0x14c506e1b4f7a,26,35),(0xd9e60b3ae064,26,46),(0xa3d9d430fa3c,26,53),(0x419e5582909e,29,45),(0x30c55f804925c,29,54),(0x32abc409e5988,31,35),(0x19e691ca3172a,32,46),(0x751a15633d60,33,44),(0x2c81fe192a60,33,46),(0x178e347d6c6a4,33,54),(0x89edd5250ec,34,40),(0x20f2c33b61bc2,34,44),(0x453cfc3d2e8e0,34,51),(0x8007fbd7ec418,34,53),(0x6523a244d303,35,39),(0x15e11c2dd1d22,35,51),(0x6c580570acb09,35,60),(0x52acc3c640cd4,36,51),(0x32afe28bdd748,36,57),(0x116f261eaef,38,45),(0xfe4c99743016,38,54),(0x2343d0e2187e,41,54),(0x1d45f2344875e,43,43),(0x5023de4da281a,43,50),(0xa4d1a2a5f55f,44,44),(0x159e7e0e13ac5,44,52),(0x50e93e94bfa10,44,53),(0xb9f1c37ee511c,44,56),(0x27930c5ea7cbd,44,57),(0x13a3b707a07f6,45,48),(0x2bcc5b23c34c1,45,50),(0x3c97cfc0acac6,45,51),(0x1f139bb796692,45,57),(0xa1f3a1b5c395,46,46),(0x4c717e1009645,46,47),(0x27cf9b7a161b3,46,53),(0x28dc943c5be7a,46,56),(0x15cb5fcf10413,48,54),(0x74b164efdbe0,50,52),(0x2cb5ea46928c,51,57),(0x1bdab6960f314,51,59),(0x50175a05d17f1,51,60),(0x49373d7280536,52,52),(0x1f2e8a0adb295,52,56),(0xc47ca6f240bfc,52,57),(0x1244052fad469,53,60),(0x269a5f740f5c0,55,57),(0x4db2881d3ad2c,57,59),(0x19ea664fb20f7,57,60),(0x107042481b9df,58,58),(0x1f3949c7b32c2,58,60),(0x1b334cdc98554,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t12977 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12977

namespace W113Vega13.C00.N12978
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12978
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12978.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xd284fcaeaa5a725aa,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x3c46c6d64527cde1c,0x110101000112,[.raw 2 0x35ddfd7 27 0x53b0a3a053914360a330f310a300f2c0421021d040e3217013402]⟩,⟨2,0x15823046347d9e6e,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x16d42a9d8c5cd94e0,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x5a69eb2cb45aa57ec,0x1001010111102,[.raw 2 0x1f7755f 25 0x53b05380a350f340a330a2d081a0818020f020e2315013602]⟩,⟨2,0x57656db6c9b7a3bbe,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b02013b020404]⟩,⟨2,0x7c78953333246233a,0x110102001110,[.raw 2 0x35dff57 8 0x137020135020704]⟩,⟨2,0x7bbb54717a7153420,0x110100201100,[.raw 2 0x35dff5f 22 0x13b02012a01290128012701261421141a461901af11]⟩,⟨2,0x149f962f1f44ed6d4,0x120100111100,[.raw 2 0x37df55f 8 0x13b020404012b02]⟩,⟨2,0x9dd0c5b5605fd04,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xe82a90d6335a8014,0x110110201100,[.raw 2 0x35d7f5f 10 0x13b0207040135020104]⟩,⟨2,0x5d28fa349fba543c,0x1120110101100,[.raw 2 0x17d775f 25 0x233b053519340f2e142d0a251e240a180c10080e3c15013902]⟩,⟨2,0x1bd5188f4fb614c92,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12978.length) := [(0x45b47ea0f116655b0,11,14),(0xaa943ed1faa5b3098,11,26),(0x32f02e86390740020,11,33),(0x92c5150de1ded04e,11,56),(0x860f516d9d0eb90be,13,46),(0x5dfb6ce688deec728,14,14),(0x53d9ffbc3fe2409a4,14,16),(0x2eeebef3e75d5dba8,14,26),(0x86aec05548e039fd4,14,54),(0x82e2294f1b3597ae4,14,55),(0x1108e84ade4407d766,15,59),(0x4853acb5d34e26b54,16,51),(0x91dc835371505e9a,16,53),(0x65cccdecf9bf36aa,16,57),(0x1596da2db4575bd8c,18,35),(0x329707c61b98e70ae,18,46),(0x230ef85fdc257578e,18,57),(0x9ceb0eac96d8566,19,53),(0x75598aa769e4ec00,21,46),(0xe2dfda2d8f005da2,23,46),(0x1921696b1325a26b8,24,24),(0x2474573ee69018530,24,38),(0xb4bc9595b8185e76,24,39),(0x314a63101c10eacc0,24,43),(0x16b2beaa6872b647f4,24,53),(0x8151720e9079bc23e,25,44),(0x3abe8051ab28a4800,25,46),(0x106c7e1848de166d06,25,53),(0xab5a225be8d1fd5dc,25,57),(0x1daaa2895591b0004,26,26),(0x32d96afb0fa187891c,26,35),(0xb7e86d57dbd3190d6,26,45),(0x164919d2942f2ad618,26,46),(0xdea22e342caf19266,26,55),(0x15041a72dcd49e2d0,26,56),(0x86b2b6311575a82e0,26,59),(0x2e6601810cf6bd5aa,28,46),(0x12dc87814c78cfb86,28,59),(0xa3ed7023cda14f1c0,29,45),(0x73de27783a399cd00,29,53),(0xb896697458c864336,29,54),(0x1436f13f42d6419dc8,30,35),(0x2cdaf6a74f0cde5c,30,57),(0x8a5352f79d088ffc,31,59),(0x28fc6e655632b067c,32,54),(0xb9debe227854986de,32,55),(0x4ed3d51f23b17efe,32,59),(0x104a9cbfa7a656d7ea,33,46),(0xeedd2e812d4ffc82,33,56),(0x22c28d784acd0ac9b0,33,59),(0xc3ac240db26d0ae7,38,46),(0x1a2627f6d0d1316b5,38,50),(0x1b0400b66da597b2c,38,54),(0x374a00922a5c29157,38,59),(0x165416a3b087be3,39,44),(0xadfc6edf7b610d95,39,46),(0x133b41ea0d9c4ca2b,39,53),(0x9884a310dd33c58b,40,46),(0x5ebabcd5205c5051,40,50),(0xcdab240e95e87bdc,40,52),(0x457e31c61e12be61,40,54),(0x56156c39b430aada,40,59),(0x8cc3d343608133ef,41,50),(0xca30a2c5748b0d6b,42,50),(0x5ba241c325aa6837,42,59),(0x57a56cefa65da5ae3,44,44),(0x393653b8f2cc59935,44,54),(0x1c3050786075947088,45,47),(0xf1ee4f53040273012,45,48),(0x256adab28e328d78b2,45,55),(0x5114d91f0edf75944,47,53),(0xd0d765ad042436cf2,51,54),(0x4ae61562285285bc9,52,52),(0x9775b2303bdb3a979,52,53),(0x2b5c3d221a80237257,53,54),(0x2ca6432531bebc2f7,55,56),(0x416120c9c7c1e7200,55,57),(0x37990b1eb0f2f4004,55,58),(0xccaf0768c4384bbc0,56,56)]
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
theorem conclusion : AffineWireTree.Solves t12978 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12978

namespace W113Vega13.C00.N12980
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12980
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12980.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x7a7a67b4e540cec52856e2,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13b02013202]⟩,⟨2,0x7195c1ea7527a956543f26,0x2100100111100,[.raw 2 0x37df55f 6 0x13b02012b02]⟩,⟨2,0x400de14c04d5edc6425fd6,0x1100100121100,[.raw 2 0x17df75f 8 0x13b020139020704]⟩,⟨2,0x3d8ffd738a1208df0e02f0,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013b02]⟩,⟨2,0xbdba05d8a1565450ced428,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x48bb3dcfd3f8d2b0d3d7ac,0x110101011002,[.raw 2 0x35ddd7f 29 0x323a05391936053523332d2e052c14240821041d040f040d5a19013102]⟩,⟨2,0x20a5388bb7bc18b7ace0f4,0x11011002011,[.raw 2 0x3d75ff5 10 0x13a0137012b06013b02]⟩,⟨2,0x4e85f34039effcdbea65f0,0x110102000011,[.raw 2 0x35dfff5 23 0x13602053a0a370535052e052d0a2302190618020e0a13]⟩,⟨2,0x2c494a8bb06976a551472c,0x110101211000,[.raw 2 0x35ddd7f 28 0x4b3a0a3932364b2e0a2c022732222a20061d10190a10018c17013102]⟩,⟨2,0x134183b2a24a166e41211a,0x110101002110,[.raw 2 0x35ddfd7 6 0x13702013402]⟩,⟨2,0x60c99c61bd2ca93d889e6c,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013702]⟩,⟨2,0x1649dbc3957454827b92bc,0x11001020011,[.raw 2 0x3d7dff5 8 0x13902013b020704]⟩,⟨2,0x1e64835cc584656abe0ede,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x2582ef495a6392d0708940,0x111011000012,[.raw 2 0x3575ff7 10 0x13202013b0135013006]⟩,⟨2,0x1fc8b98868e5e62ec246a0,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x13502053a0537052d0a22021e021d021804100f11]⟩,⟨2,0x2471968130f04fc1ae5558,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12980.length) := [(0x1293d6e73be17f39375b952,13,55),(0xebb53bf9d32be8ac500300,13,56),(0x123a9215149f8a851790640,13,58),(0x5567e33a57f3b04869e172,13,59),(0xa3aff7b72629e66712cff0,14,14),(0x1f46c2e2b4dee11ecbebb8,15,58),(0x9f93ee23aaddaea26a5a8,16,16),(0x1670d7aaa0b41fcad3f6d8,16,20),(0x18e056b286e54ed5a4f3ac,16,22),(0x481cdd1fb7f6d2ec833d60,16,32),(0x27e436d997d4d205ceb02a,17,44),(0x2afe3bd76e3c8c134d18a,17,58),(0x17148d3111f3b866f3d1c20,17,59),(0x21188efdae879c5c45a138,18,44),(0x54e9dfd182e386b08295aa,18,56),(0x817d9930f837ed358be612,18,58),(0x13b8a74d46b5f3704961c,19,56),(0x21421f9c3ba384f1580d8c8,20,35),(0x47132daca1196947c4a8ac,20,36),(0x1a77f6152c5d2c6fe4ed6fa,21,53),(0x2aed722cd61a06b74ce79bc,22,35),(0x989241119ffad4c39233c,22,36),(0x9e2d89defff63fbd2c9282,22,45),(0x125d6695acc7f4a1cd4b0fc,22,46),(0xed187b7dcf74006abdabe8,22,48),(0x20cde60d094de7562d550e8,23,35),(0x13eb6264a319f7b1da69cb0,23,57),(0x29a704791cff7fcfdcc2fa,24,38),(0x2a0772098636dfddc0111e,24,39),(0x105b01d3996c4263f36904,24,40),(0x12f05e7a0435d7c13ed96c,24,42),(0x2018739b223d3d0f9c740ba,24,58),(0x24cc76592fe0a4f7b2b0930,25,34),(0x5212a3632c37b7c436aa6,25,39),(0xb3badf60996331ae8745d4,25,46),(0x5594bdf1ad61a13993ec92,25,56),(0x1a15191efe1d08b8810746c,25,57),(0x77014b6c8ec16178eec0c8,26,35),(0x24602f1eaf7bfba04dde9ae,26,46),(0x226ed3656a515da62f2d38,26,56),(0x6883940dffbf1a0f6939b4,26,58),(0x9c24d33ce28d64ecc32f66,26,59),(0x380ff846efb1c88c57beda,27,54),(0x233243cdc5ef7e26a88206e,27,58),(0x84e90ad6c3ab9f27732258,28,55),(0x12cbcc35e3f325783f36b2,29,44),(0x6f14877bea018930e7c9ea,29,45),(0x17502511e970e2035cbd058,29,55),(0x1ae51df773972dbe1ed0596,29,58),(0x6e1a6bee46a8a305cde590,30,34),(0x4c7cc7e3dbcf71a9bb6ee,30,54),(0x17a4c8ecd07a51fda4eeba,31,50),(0x229e8aedf5e817dddab008,32,32),(0x16377f920ec94d63225f9e2,32,46),(0x4b821f29e9df55d5a0e01e,32,55),(0xc3e3c56263e89f17e7d0ba,32,59),(0x8e3fe2c75ce488a27586ec,33,35),(0x2832e7eaeca7c81748d54e6,33,54),(0x9de2a31340a08247ade1c,35,39),(0x1932ce3b8366b4e4c5b844,36,39),(0x73a5a2c60ffe6d38198ddc,38,54),(0x80860f24706d62274e9b1,38,55),(0x659e6095390080d860743,39,44),(0x33fa50eab1b3970438d195,39,45),(0x66e039f61bc1a7dd10e67,39,46),(0x352d20d12354982aa8ce90,39,55),(0x3f5c14b2509221d45718af,39,57),(0x2c7c085ec9e14c2c7adb99,40,46),(0xcf9d1b76b26677a5c136a,40,58),(0xae6bf6849ec94ef145027,41,46),(0x2125ed2adb1e09efdddb27,41,54),(0x11833482ce29663b10438b,41,55),(0x871fc4d9444204db40929,42,44),(0xca06b9faf561ff89c1e6a,42,57),(0x7ffaf4bcabff811556e40b,45,51),(0xf0c70aabc09e7b52ffc193,46,46)]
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
theorem conclusion : AffineWireTree.Solves t12980 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12980

namespace W113Vega13.C00.N12981
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12981
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12981.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x91f149c703b8114c52,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x1f9f86dfd13ba221dc,0x1120100111100,[.raw 2 0x17df55f 10 0x12e0222020206013b02]⟩,⟨2,0x340f338920fd7217f8,0x110101000012,[.raw 2 0x35ddff7 19 0x13602053a05350533041a0218020f020e0f0f]⟩,⟨2,0x2f76d376002baa2de4,0x21011000011,[.raw 2 0x3f75ff5 10 0x13b02012e0222020206]⟩,⟨2,0x3b144fa45c6573792c,0x11012000011,[.raw 2 0x3d77ff5 10 0x13b02012c020c020306]⟩,⟨2,0x67d33694be760fa6,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x66725ae6af09a9498,0x110102000011,[.raw 2 0x35dfff5 23 0x13602053a0a370535052e052d0a2302190618020e0a13]⟩,⟨2,0x1e83e410801d0410bc,0x110101011002,[.raw 2 0x35ddd7f 29 0x323a05391936053523332d2e052c14240821041d040f040d5a19013102]⟩,⟨2,0x3ad3d8d720efd377b8,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x66ba625e92acb3f1c,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013b02]⟩,⟨2,0x43645b427e1c8884a4,0x1001010111002,[.raw 2 0x1f7757f 8 0x134020136020204]⟩,⟨2,0xaeaa87b3863a90ee8,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12981.length) := [(0x28a280d26d40eda6c48,11,26),(0x23daec6832af5eb1b0,11,27),(0x1064e549495a36bb97c,11,29),(0x1072809021fa528a7bc,11,33),(0x25528a0f2029c4e06e,13,54),(0x426929f6ac2c21b0d4,14,14),(0x2f5fc66c518fe4d304,14,24),(0xf9359866a7086b2794,14,54),(0x719f14a53c3f4799a6,15,51),(0x95eb0bf4e6a3f57a9c,16,34),(0xf740db36fb1ddc383c,16,35),(0x1658b24b9e94b7a43c4,16,46),(0x31b7abd6438380b380,16,51),(0x89d5c55c2b2385871e,17,44),(0x8ebc305d4d06e8dfb0,18,46),(0x46c7762b353ec23184,18,55),(0x996e18ce067805f56,18,56),(0x23be32736021a29208,18,57),(0x17cd69edb333fa7b16,19,46),(0x2459d68717fe675fe2,21,54),(0xd044a8fc65f9327db8,22,35),(0x1a1d5fd1bad473cce,22,44),(0xc108b438775b1e67a,22,45),(0x52c6290a216736677e,22,46),(0x7e7100d10820153fa8,23,34),(0xd1cbd77692974ee74,23,54),(0x9912a58e7efed4d10,24,38),(0x76f04b8ab33237466,24,39),(0xb563de01fa2be5672,24,44),(0x1e64001f8e08fa2eb2,24,50),(0x79e947c4c8a6640864,24,58),(0xf52405b063261ae088,25,34),(0xc874caf94240c19e20,25,46),(0xb3cf09122f2678e08,25,55),(0x7f610ac87917588448,25,56),(0x2637d531892cb727b6,25,57),(0x69efaf3ccc561f230,26,26),(0x3756625fa9433491350,26,35),(0x7cf117b1df10fdd758,26,46),(0x5a033ab0b5aab95318,26,51),(0x3fc9ad6fbf213c8c76,26,53),(0x9cd453a5f1c3d387ac,26,55),(0x28445c437b29136572,26,56),(0x45a0874a1cfc6b5bb8,27,54),(0x7277d1911b52e241ee,28,46),(0x56f60a121c77dcc97a,29,58),(0x133836b846b10eb5c08,30,34),(0x9e26bd280a4a868126,31,54),(0x65f674eec07998126,31,58),(0xaa2c03d649b825cdfa,32,46),(0xca7069478f2fac21f0,33,35),(0x55e0c7443c6ae638c0,33,46),(0x25b9006244c63fac36,33,53),(0x4fb28f7806e42f68a0,33,54),(0x81d8ddfd9b54a76cde,33,55),(0x3e526cdc44dc0313d3c,34,36),(0x396eda651164c63ee08,34,44),(0xf3b5ce64c476b4385a,34,45),(0x1f827153e7c1044ee6c,35,47),(0x24dbb2c68e063ad8e3a,36,57),(0x44733f05c59eb5f3,38,39),(0x1d0af3efcfef970b6a,39,44),(0x21175bce8105f1336,39,50),(0x8b2b494a3a9b89515,39,58),(0x107d70545ec7eac2d9,39,59),(0x28245eb770202dda,40,54),(0x45d843ea25dd51a8c,40,58),(0x1bcb350ef15d407c542,44,51),(0xe7f979b44d278f3692,44,53),(0xfb26584d3653854cb4,44,57),(0x3cff68a4866db4d790,46,46),(0x4f13e2eb4ef198e6be,48,58),(0x3f0a8f636f3d8efe9d,49,57),(0x1598816d1ababd8bbf3,50,50),(0x7167dd7e010bc22d38,51,58),(0x3f942396d0923d1d5,52,56),(0xa40ffc363d21d055a3,53,53),(0x1178e7fd91b92f160f,53,57),(0x19e8da2eebcffcf0e1a,54,57),(0x8417b3b590214bb110,58,58)]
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
theorem conclusion : AffineWireTree.Solves t12981 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12981

namespace W113Vega13.C00.N12983
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12983
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12983.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x51212d2ee4c2de1a146a8,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x2dfe2668ed4ab8e1fd068,0x211001010011,[.raw 2 0x3d7ddf5 6 0x13802013902]⟩,⟨2,0x19528fe76f5d88da6b318,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0xdb061ff6fc4b822318f8,0x1001010111102,[.raw 2 0x1f7755f 8 0x134020204013602]⟩,⟨2,0xa70cf613586a47351120,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b020f3a0a340533052d142c0220041a021802111913]⟩,⟨2,0x1e0e419c94e147290a538,0x100102111100,[.raw 2 0x37df55f 23 0xf3a0a340533052d142c0220041a021802111913012b02]⟩,⟨2,0x58364bfd8bbb2a4ee9f8,0x1200110101100,[.raw 2 0x1fd775f 6 0x13902013802]⟩,⟨2,0x2c323654b8e478461b88,0x110101002110,[.raw 2 0x35ddfd7 6 0x13702013402]⟩,⟨2,0x4df935d5ad194547edb8,0x110101211000,[.raw 2 0x35ddd7f 27 0x193a0a360a350f340a320a220e20021d04190418060f2817013102]⟩,⟨2,0x52c9d660b11781e34418,0x110021000111,[.raw 2 0x35fdfd5 21 0x12d02053a053605340532052e0a22021908180f11]⟩,⟨2,0x5fa0b312b4eb6bbb6a80,0x110012000111,[.raw 2 0x35f7fd5 27 0x12d021e3a1e35052e0220021d021a02190a180417041404112d17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12983.length) := [(0x561dc162eab5d5329aec,13,13),(0x16cd818724e7d755d03f0,13,14),(0x3b9cb0ee4e16d665234d4,13,52),(0x14f2eac4d6a59c65a9f94,13,58),(0x6739749a05811422b1f0,14,44),(0x2ea3ff2337b48a2e1ff60,14,45),(0x1ece80b5fda70b53daf8,14,46),(0xb0c041f56d213108a260,15,35),(0x2263fa10cea2b102d75b8,15,45),(0x116c6219d991c24aa2ed8,15,48),(0x2b9d2cf2e075d4c204210,15,51),(0x46554b0588f60df21b88,15,53),(0x19d395ebd7f95212a3918,15,54),(0x60dcf30d5a04786079020,15,57),(0x20635dad1ee7e2a9c488,16,45),(0x17a89a984c840393cb098,16,46),(0xa45cbaf03fc20553e9a0,16,57),(0x1cd6f0bfea6c6f3ca1990,17,44),(0x427b2ad44d9322a1da50,18,46),(0x3bbb69e93a4b9d98afef0,18,56),(0x128511bf9ac00ad409dd8,19,53),(0x13da24e6edb40ebe149ac,20,35),(0x1692ed1fa414f0dd4bab8,20,53),(0x120e4bb47a450e3bd5880,20,57),(0x6c49446e665fd86dd1a50,21,34),(0x2fdfb7d07d4fcf8f5b158,21,57),(0x31e2aa6404272e9116d24,22,35),(0x47d80df20bcc82871ff70,22,36),(0x174f41d3b5ffeaa3fa838,22,45),(0x4ba04592c433d53dc2000,23,34),(0x1014d2813160e83cc8f68,24,38),(0x55c93364faa72171eac40,24,50),(0x173f2afe2d770781da118,24,53),(0xe777981679575ef84fe8,25,50),(0x4241c92e472b7cf655c88,25,51),(0x511fa5acab87cf074b10,26,35),(0x679d6e051656cc7fc2200,26,53),(0x62833790df316329bcfc0,26,56),(0xb1652dc4416864751d358,26,57),(0x559135b29f6f923d08aae,26,58),(0xe52e2c9a55ca41805d40,29,44),(0x251b37ebd0672d3139e00,29,50),(0x1c96a4dea42f10db8bc40,29,54),(0x301a885d41d5e5fe5bb40,29,56),(0x69de32cc9bf403cc45734,30,35),(0x418a9647b255698dfebc,31,35),(0x4e9ff4eb1f04e3a6542a0,32,34),(0x339dfb704c71648f7fe10,32,52),(0x1a6f788494cba3dab6598,32,57),(0x11d951d2b426bfbf4b6fe0,33,35),(0x3040882cf77eaa0f4c248,33,45),(0x7281069f3b65e9b1b31e8,33,51),(0x1e3bdc43161dfae3038,33,52),(0x382c5d18b76288297f850,33,53),(0x1782088c6138459563978,33,54),(0x438b285693b081c2a9648,33,57),(0xb4879f0c23f5b829c63a8,33,58),(0x5b3bc2f553f762e7bd58,35,38),(0x3f35f9caa443c8d95168,36,40),(0x83b9fcd58cdcfbd7da0,38,44),(0xd6176118d25cfbbe7db4,38,53),(0xdb5a5837040e590f0bc7,38,58),(0x71a604d8ac66541a0d88,39,45),(0x1a0827c243cf563501c5,39,58),(0x8edd2d937d22aebc523c,40,45),(0x3fae75a1ec95284a36ac,40,46),(0x33766b6f0720106e8,40,48),(0xa128bad39753fdb07f38,41,53),(0x134cf952c3999e1958e4,41,54),(0xa341ceead0594ac32d2e,41,58),(0x8a3bc386084e61800ea4,42,45),(0x192d0beee71956c6cdb0,42,53),(0x2e0bc90233f4626d5f0,42,54),(0x8f7874fef93bdbcfb0ff,42,58),(0x5cb9aeeca0e51464658b4,43,43),(0x50f9e57950cee5a371a28,44,51),(0x1205a0d66e58d3af086dc,46,46),(0x4a979373949154c834b44,46,57),(0x257bc441a8841829e8f20,48,54),(0x3249cd21c0b2e16d2feb3,52,52),(0xb3357295081e0f087e94,56,56)]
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
theorem conclusion : AffineWireTree.Solves t12983 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12983

namespace W113Vega13.C00.N12986
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12986
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12986.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4ca09b23838c2b8e4d6db24,0x201001010011,[.raw 2 0x3f7ddf5 8 0x13c020139020a04]⟩,⟨2,0x494fdc0333d78f4b0533b86,0x101002010011,[.raw 2 0x377fdf5 23 0x13c020a39053705350530142b0a240a23062004180f13]⟩,⟨2,0x2776201f010fa422c4693de,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x1b4171c949bd960ca3aee90,0x1011012000011,[.raw 2 0x1d77ff5 21 0x12b020a3c0a390537053505300620021902180f11]⟩,⟨2,0x3385858f8025ed30f35fd86,0x100102111100,[.raw 2 0x37df55f 21 0xa3c0a390537053505300620021902180f11012b02]⟩,⟨2,0x156d7d531d4f95dbed3e57a,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013702]⟩,⟨2,0xe915ca1fae5fb5a2366038,0x110012000111,[.raw 2 0x35f7fd5 23 0x12d02013c013703360135012e012b0423021802030213]⟩,⟨2,0xa17ad450be5e1a6daf78ba,0x110101000112,[.raw 2 0x35ddfd7 8 0x136020204013402]⟩,⟨2,0x208a029775be439a0df5a06,0x110101211000,[.raw 2 0x35ddd7f 21 0x53c0f36053205300a2e1e23022008180a11013102]⟩,⟨2,0x12a6284e01be5a99cc7a882,0x1001010111002,[.raw 2 0x1f7757f 8 0x134020136020204]⟩,⟨2,0x8833ef333b7d172b71a654,0x1010110101102,[.raw 2 0x1dd775f 23 0xf3919350a3319300f2b142202200214060f1e13013c02]⟩,⟨2,0x1e4fb67fb69e4c4ee630fc8,0x110102000011,[.raw 2 0x35dfff5 25 0x13602013c01370135012e022d012b04230218020602030315]⟩,⟨2,0x1c21726429ae336e7819b9e,0x1001010200111,[.raw 2 0x1f77fd5 21 0x13102053c0f36053205300a2e1e23022008180a11]⟩,⟨2,0x88fcd86066e64a49abc0b2,0x1000100111120,[.raw 2 0x1fdf55f 6 0x13b02013202]⟩,⟨2,0xe872b2b80cc7db478db374,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x13502053c053205300a220220021e021804100f11]⟩,⟨2,0x714bae57d387cb1c5095fa,0x110101200110,[.raw 2 0x35ddfd7 12 0x137012c012b022208013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12986.length) := [(0xa5b0d8732d87072fe124e,13,40),(0x43474633161f4aca4a8d4d0,13,46),(0x1cc6f6047771e4ef93cc25c,14,25),(0x729c0648608e3b9e301b2f0,14,45),(0x1ed797e96e7920d618b656c,14,46),(0xfda6674b6a93d2f05df14c,15,15),(0x2ec0c6fbad465e511ab91f8,15,35),(0x8850813152b8019990f7816,15,51),(0xa339f3595fa931ae80359d8,15,57),(0x2dd7b24d40ede9e44ced28,16,16),(0xaf6ced0e6de9551ad4ad670,16,35),(0x4a924a6d2977217813c2e84,16,45),(0x2947d76186002faaa551342,16,46),(0x1e31d46be0ebed1eb53624a,16,57),(0x1bd5a2fbec251b1784ec902,17,60),(0xb7e8ead30b43c6a1288c6c,18,46),(0x355d3377e75b1d392b51156,18,60),(0x3bfd3a355fe2047300037ac,19,53),(0x2653e9c6210743b78b735cc,21,24),(0x5132d673d3803850b03da58,21,60),(0xc6d780787278abb00647b0,22,30),(0xdac258600ae4befe55d5d6,22,52),(0x649dddf7ad9315caa9c2f72,22,59),(0xa995e6f8188bec2ed4ff5e8,23,34),(0x343bb71c0d32e209852aa1e,23,60),(0x932c613ec8e4859927fdb8,24,24),(0x3454e6a9eeb9409cc88d3e4,24,28),(0xfe5438cb28a5a337b92990,24,38),(0x6cc7d2430cadc6d187067e,24,40),(0x5bc3f217755ece0e42c9c,24,42),(0x4210b48f4d72103881d7ea4,24,53),(0xa9644d4f784f9df8bd8e5b4,25,34),(0x7028665d4c08c0f73fa694,25,38),(0x2f7e20432f3ace00df4894,25,39),(0x2c42fb3130dddde5952c9a4,25,47),(0x696bfe2fee716cfe9540b14,25,51),(0x1e97638310ad54bb5706ce,25,53),(0x4da3dbdb74df642eb235f06,26,51),(0x3ff368ef6270a08ddf51aa6,26,52),(0x418d1a948b1fc254d0c3e28,27,43),(0x15b064755e7a7e59e71d00,27,48),(0x234217118b3b269dbd3eaa0,28,32),(0x377960ea2c72bd630accdec,30,34),(0x47f404ff6437f5564701378,32,32),(0x4ad0d1457c4bc090646ec0,32,38),(0x7ac5efdabadde3e7b80b040,33,34),(0x5ba30a0d3ac5d0555a673a4,33,46),(0x82eec22e23f5e76396f6d9e,33,51),(0x418d9c61f03e1ed86dbc59c,33,57),(0x4acfa62ff031e88e26505aa,33,60),(0x20af257ba967df4fad6c67a,35,40),(0x32a48ef8a32be149e69eb8,35,41),(0x8db4fd8d085cdbb0fe6aaa,36,42),(0xc45fe543a68703221de25,38,43),(0x1dd4747326c39ffb1b58bc7,38,54),(0x290779604d76f950d2aa88,39,43),(0x570b5df1cc46b59fe24be9,39,44),(0x44d55e6a8a3bc04ce71c0a,39,48),(0x144e03339f3a9762974d59,39,54),(0xbe41c7d9b45e3575198cb4,39,55),(0x737d3149f2cc6d6a25b068,39,59),(0xe1314fd9ee79b8df86f6a9,40,43),(0x8cbe210b7a82cf47f7dc68,40,45),(0x187a94afb1d45701e61dc85,40,46),(0x10744f2d25fc7bd24269d8a,40,48),(0x22ad97715589645093e10a,40,52),(0xded19514d954b614849164,40,60),(0xcbf5502d0f12aef89006e8,41,43),(0x72fb63f76319bd50751111,41,51),(0x59eb72f2abe5d69639e0aa,41,53),(0x5b8a5e32853c6d6db70305,42,46),(0xe87dda30e1d8d21921a0ad,42,48),(0x3c33f7c59bf1840874f8ff,42,54),(0x6d73c338237de19af33627,42,60),(0xbdc892ba2952f5cccb719c,51,59),(0xfe19435b58e42e841243e73,57,59)]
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
theorem conclusion : AffineWireTree.Solves t12986 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12986

namespace W113Vega13.C00.N12987
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12987
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12987.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1a9a2b9,0x110101000012,[.raw 2 0x35ddff7 19 0x13602053a0a3405330220041a0218020e140f]⟩,⟨2,0xb9c9b35,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x3faf6d,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x36a0ca3,0x1001010111102,[.raw 2 0x1f7755f 19 0x53a0a3405330220041a0218020e140f013602]⟩,⟨2,0x9951b6d,0x121001010011,[.raw 2 0x377ddf5 6 0x13802013c02]⟩,⟨2,0xafe8728,0x110101000112,[.raw 2 0x35ddfd7 8 0x136020204013402]⟩,⟨2,0xa77ee7f,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x4dc0b70,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x6c3337e,0x1000100111120,[.raw 2 0x1fdf55f 6 0x13b02013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12987.length) := [(0x49f88,0,0),(0x945d2,0,1),(0x94c20,0,2),(0x9431d,0,3),(0x9445e,0,4),(0x946f4,0,5),(0x94f52,0,6),(0x9527b,0,7),(0x951de,0,8),(0x94c2b,0,9),(0x9454b,0,10),(0x945a8,0,11),(0x94ea7,0,12),(0x4a845,1,1),(0x9461c,1,2),(0x946fd,1,3),(0x949d8,1,4),(0x94d64,1,5),(0x94ca4,1,6),(0x943d1,1,7),(0x94a0e,1,8),(0x94c13,1,9),(0x94843,1,10),(0x94596,1,11),(0x94b7f,1,12),(0x179df76c,1,53),(0x4a5e9,2,2),(0x94b09,2,3),(0x94a4a,2,4),(0x94891,2,5),(0x94a76,2,6),(0x94c4f,2,7),(0x94777,2,8),(0x949ab,2,9),(0x94a55,2,10),(0x94d12,2,11),(0x947df,2,12),(0x4a0c2,3,3),(0x946ed,3,4),(0x94570,3,5),(0x94b9f,3,6),(0x95234,3,7),(0x95030,3,8),(0x949d8,3,9),(0x9484a,3,10),(0x94a3b,3,11),(0x94c5a,3,12),(0x1e2f81b0,3,51),(0x58e810d,3,53),(0x17bfacb2,3,56),(0x4a555,4,4),(0x947e6,4,5),(0x94f2a,4,6),(0x94b71,4,7),(0x94c36,4,8),(0x94f43,4,9),(0x94439,4,10),(0x94a7a,4,11),(0x9495f,4,12),(0x4a49d,5,5),(0x94944,5,6),(0x949e4,5,7),(0x94c57,5,8),(0x94929,5,9),(0x949e5,5,10),(0x94750,5,11),(0x94cea,5,12),(0x4a453,6,6),(0x943cd,6,7),(0x94590,6,8),(0x94c21,6,9),(0x947f7,6,10),(0x94e6e,6,11),(0x945b1,6,12),(0x4a517,7,7),(0x94674,7,8),(0x94558,7,9),(0x94dd0,7,10),(0x94cd5,7,11),(0x946a2,7,12),(0x4a1b6,8,8),(0x9465d,8,9),(0x94f8b,8,10),(0x94c7e,8,11),(0x945ae,8,12),(0x4a72e,9,9),(0x94662,9,10),(0x94ed5,9,11),(0x944a0,9,12),(0x205023bf,9,44),(0x952d9d,9,45),(0x4a57a,10,10),(0x9437b,10,11),(0x94fc0,10,12),(0xde4c4b3,10,54),(0xac334ad,10,57),(0x4a583,11,11),(0x94987,11,12),(0x4a54d,12,12),(0x5bce58a,14,45),(0x12f03578,14,54),(0x20c47be,14,55),(0x11cc587d,15,55),(0x429dcfa,19,55),(0x4bc513b,22,54),(0x53867e6,24,35),(0x1a04838f,25,46),(0xec86d70,26,55),(0xa4b7ee,27,55),(0x619455f,29,35),(0x77f3b4e,29,46),(0x52ab3dc,29,54),(0x39015a4,32,46),(0x2175b02e,32,55),(0xd672ba,33,54),(0x3bc0875,33,55),(0x138aff34f,34,44),(0xc22b4780,34,45),(0xbfe30da9,34,52),(0x14ff2927,34,53),(0x864e4f28,34,55),(0x51920903,34,59),(0x1df12798,35,43),(0xb235a3a,35,47),(0x4f7c1883,35,48),(0xe3f2f83b,35,52),(0x94010874,35,59),(0x58642c8,36,46),(0xbdefd43,36,51),(0x22314d49,43,54),(0x1e4bc21b,43,57),(0x4a2857c7,44,46),(0x3c1b70f0,44,51),(0x65f72df5,44,53),(0x4bfab4ae,44,55),(0x4291468,44,56),(0x635ec956,45,50),(0xd51b4d5,45,55),(0x6f84613,45,56),(0x48fb0d2,46,46),(0x16bffa24,46,48),(0x6cd7f694,46,52),(0x1a491270,46,54),(0x1f2fb379,46,56),(0x32fbe4e,46,59),(0x1860f175,48,51),(0x28881374,48,53),(0x37c06c79,48,54),(0x142b4783,48,57),(0x50d48913,50,53),(0x1356167d,50,59),(0x15ca113e,51,55),(0xe7896b4,51,57),(0x3309c32d,51,59),(0x2952688c,52,53),(0x577d2b2e,52,56),(0x7a9804f,53,57),(0x468483f5,54,56),(0x18bb2fa0,54,59),(0x2f026bd,56,59),(0x2111fc6d,57,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x6d1c67,![3,3,2,1,2,-2,-2,-2,-2,0,-3,4,3]),(0x1500c8e,![1,2,1,-1,-1,-1,-1,0,-2,-1,1,1,4]),(0xa8d09,![10,16,13,-5,-11,-11,-7,0,-19,-11,5,13,40]),(74573,![14,11,-25,40,-20,15,-14,-3,0,-12,20,-32,7]),(0x61ed038,![1,3,0,1,-2,-2,1,1,-3,0,0,2,4]),(0xebac8,![1,9,6,10,34,-10,16,-24,-4,39,-40,25,-19]),(43505,![19,-40,28,-3,3,-26,-5,37,-3,-6,1,33,-15]),(0x4507e,![40,0,-14,31,13,22,-12,-23,-39,-16,31,12,-27]),(77006,![40,10,11,26,27,-9,-27,-29,-16,2,-7,24,-10]),(0x77c0d,![12,37,-16,21,-32,-9,3,13,-40,-2,22,-5,40]),(0x5b085,![15,-7,10,-40,-2,-24,-9,30,-9,-17,19,33,-6]),(0x14cb40,![2,32,4,-40,3,3,31,-25,-23,22,-13,0,-13])]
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
theorem conclusion : AffineWireTree.Solves t12987 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12987

namespace W113Vega13.C00.N12988
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12988
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12988.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2080b712b2601eb3b3fc,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x1d1f9fd75b5ee48c9108,0x110101000012,[.raw 2 0x35ddff7 23 0x13602053b233a1e342333052e01260a231c1a04186913]⟩,⟨2,0x3684bb5c6b65a4cfac4,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x137215c2e0aa0e4706e8,0x211001010011,[.raw 2 0x3d7ddf5 6 0x13802013902]⟩,⟨2,0x9cfa6e4cfdbf75ceeac,0x110101001210,[.raw 2 0x35ddf77 6 0x13702013a02]⟩,⟨2,0x8357256c45de553b6d8,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x8ee71fd4773f86d956,0x1001010111102,[.raw 2 0x1f7755f 23 0x53b233a1e342333052e01260a231c1a04186913013602]⟩,⟨2,0xa0530505f4c942efc14,0x1001010111002,[.raw 2 0x1f7757f 8 0x134020136020204]⟩,⟨2,0x8b92479bc490f0985b6,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12988.length) := [(0x4a074d6628e341a6c12c,11,26),(0x96a9f27b01968281394,13,14),(0x5f7f24a165f0aece87a,13,53),(0x1f2c08f5e8b2e463b9aa,13,55),(0x992dd3f71a5e4e9dbf8,14,25),(0x2b1d71c57eb7e216d6c,14,26),(0x15f411a3e075e957424e,14,45),(0x6a4d9925986f7503bc6,14,57),(0x63104f4144f79e0d49c,15,46),(0x4e99170d500192e985a,15,53),(0x2614a95f6a61b423b072,15,57),(0xb4959b7c08dbccc52fc,16,35),(0x1bd6fb78f5216f8a36ac,16,43),(0x4c19fa252d29dcdee46,16,45),(0x5686556b8e394f394e0,16,55),(0xa3dade67540449979c6,17,44),(0x1bcfe103f6dee880b86,17,45),(0x1b80c04132ead3168d50,17,56),(0x7dc9342062900223812,18,55),(0x225beebf32b50c2950c,19,59),(0x17311bbbc11c0fbcc224,20,35),(0x11cd88d5e93509050b80,20,36),(0x205c6cecd088860d920,20,46),(0xa255d78f31c6b25d78c,20,59),(0x1c674a58cf9c930d2a8e,21,54),(0x1d98b869229823532392,22,45),(0xa3dade67540449979c6,22,57),(0x1d1aad67bf08bdb71f48,23,35),(0x12442b41262ee0d3f1d8,23,46),(0x1bb4c767010d91f423e4,24,24),(0x12c653b56952eb5f61c,24,38),(0x1868c9cc50f2a2b29dc,24,39),(0x3f1fee864b747ec0e24,24,43),(0xafd28a12f94dc212d4e,24,46),(0x26aad1be2d45c24e643e,24,53),(0x4636bec9866fc0381ed4,24,59),(0xaa838eb408056d5c2d8,25,34),(0x7b0b0400ebe900813c,25,39),(0x348501bfce96c1b34ba,25,56),(0xc60be1b6d97abc9d1cc,25,59),(0xe2acad2e5d542adb2f1c,26,35),(0x36f53b3d082735db1cfe,26,46),(0x1ae235ff74fe5f740a90,26,53),(0x395974cfd4df04100c36,26,56),(0x16cb357c28deb203de30,26,59),(0x14d88293bf554b40d4a,27,54),(0x10b648ac8ac2691358e,27,59),(0x15f728569b7f575d612,28,44),(0x231009252627ab4bd2a,28,55),(0xbd096ed4f1890231ccc,29,44),(0x323bbf0f000eb6e2a760,29,53),(0x1fe197c34aecfefd9034,29,55),(0x2f2f2b9733ea76eadade,29,59),(0x25d57961675ca1e9f88c,30,35),(0x2034a891a8a6626aa118,31,35),(0x8cb43b948aa5f267938,31,46),(0x21842022f0f540cadcee,31,59),(0xf79be37d3f687aca064,32,32),(0x447b2db37694fa73504,32,34),(0x49a80358e143cbe73e0,32,57),(0x29f028b46d198237837c,33,54),(0x1581f59e9ced90b7daf4,33,55),(0x2bb6e4410493e55b4cc8,33,57),(0xba064c7a8f8db14fdac,33,59),(0x9464219dd888fc74c5a,35,40),(0xfbb1bfc24165b8d248,35,42),(0x4c3e653fec89532695,38,44),(0x1dea80bb3d4a05a5020,38,54),(0xe2782c8263abdd6fd,39,39),(0x23513c2d542c7941037,39,43),(0x38ae6945e22b56d1ed5,39,44),(0x7fed6c1a9b542e5e17,39,55),(0x4bd5aece45b4f22b2d8,40,46),(0x672198fe103bd10a68,40,55),(0x104a8d14e5110d88de7,41,46),(0x6b5ed0c81019896d5b8,41,54),(0x4ddfea964c9e71ddbde,41,59),(0xfc887f61eadd5fe67b,42,44),(0x2699f1b39ae3065bf06,42,46),(0x36b3c9ec9bea764b6dbd,45,47),(0x28f7ac8e3f27fec3efef,45,51),(0x125d8082abe608a6c9a,45,57),(0xbd173de441a35b660a3,56,56)]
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
theorem conclusion : AffineWireTree.Solves t12988 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12988

namespace W113Vega13.C00.N12989
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12989
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12989.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x936bd5d3bc,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0xbc36bcb1b4,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138020404013202]⟩,⟨2,0x2ff4efbc68,0x111021000011,[.raw 2 0x357dff5 8 0x132020138020404]⟩,⟨2,0x292b8c69c8,0x1000210101100,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,0x35b5a8204e,0x1001010111102,[.raw 2 0x1f7755f 8 0x134020204013602]⟩,⟨2,0x2ff4efbc68,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013802]⟩,⟨2,0x1b8771e350,0x110101000112,[.raw 2 0x35ddfd7 8 0x136020204013402]⟩,⟨2,0x108aaeeba,0x1001010111002,[.raw 2 0x1f7757f 8 0x134020136020204]⟩,⟨2,0x18b9ce5240,0x110201001110,[.raw 2 0x35fdf57 21 0x137020f3805350534052d0a22061d0218020d0a11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12989.length) := [(0x41592ea550,3,26),(0x1f1d1187db4,4,47),(0x5c6a7a244,9,53),(0x4aeeb696628,10,56),(0x2e049485464,13,35),(0x3682b077ce,13,52),(0x3f69112148,13,53),(0x3c0d10d874,14,14),(0xa9a547e5ba,14,51),(0xa3c3d5ea28,14,52),(0x3007474ce4,14,54),(0x1313c572984,14,55),(0xd013a3154a,14,56),(0x8cc13a89b6,15,46),(0x90c240ca88,18,35),(0x90c240ca88,21,35),(0x4f95d22134,24,24),(0x23c0bc3580,24,28),(0xe557fe6c04,24,29),(0x90664e076c,24,32),(0x33661d2830,24,46),(0x8d361e17c,24,51),(0x90c240ca88,24,53),(0x2790e9f1f4e,24,56),(0x95b949cdb2,25,46),(0x90c240ca88,25,51),(0x8cc8648fa2,25,55),(0x23dccea05c,26,26),(0x2735dc2b690,26,35),(0xbfe51d822e,26,46),(0x595fe0570,26,51),(0x99ba500e84,26,53),(0x19100a04e2e,26,55),(0x492fda4ff8,28,35),(0x191346242c,29,29),(0x8899d39f42,29,47),(0x15dbc780f08,29,53),(0xbbcfa15546,29,54),(0x14ed7d9813c,29,55),(0x7d37e0f65a,31,51),(0x30fe02cf84,32,32),(0x2810ad1014,32,46),(0x115a7d3b540,32,47),(0x380d546a2e,32,54),(0xd3d6980ea4,32,55),(0x15185c582bc,32,56),(0x2bb78f01e10,33,34),(0x21ced0960f8,33,35),(0xf57313e002,33,46),(0x41b73656e8,33,47),(0x183cd518f68,33,54),(0x5b52e55a1c,33,55),(0x28361d2dee4,34,45),(0x2b4ecbd2f0,35,39),(0x27c8e16d34,35,40),(0x1ac1b579d8,35,41),(0x3a74b63f64,35,42),(0x10c4688aec,38,55),(0x254acf552,39,51),(0x1055d778996,45,47),(0x8f23e9e17c,45,54),(0xcaba5f42f1,45,55),(0xf7843f53eb,46,46),(0x1bb2706b56,46,52),(0x165f647cf13,50,50),(0x59cf561994,50,51),(0x1581d0f9968,50,53),(0x313d966896b,50,55),(0x179481d8c61,52,52),(0x9f0a6933f,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t12989 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12989

namespace W113Vega13.C00.N12992
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12992
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12992.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x5cb99,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,41949,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,32410,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩,⟨2,55462,0x1001010111102,[.raw 2 0x1f7755f 27 0x53905381e37053505341e330a2d0126181a061802164b17013602]⟩,⟨2,19275,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,6897,0x110101000112,[.raw 2 0x35ddfd7 8 0x136020204013402]⟩,⟨2,0x250c9,0x1001010111002,[.raw 2 0x1f7757f 8 0x134020136020204]⟩,⟨2,0x282ce,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,78593,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,17344,0x110101011002,[.raw 2 0x35ddd7f 17 0x138013601340130012e012c020d013102]⟩,⟨2,51958,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12992.length) := [(26212,0,0),(51975,0,1),(50896,0,2),(50904,0,3),(52288,0,4),(53014,0,5),(51701,0,6),(50033,0,7),(51823,0,8),(50799,0,9),(51569,0,10),(51562,0,11),(51339,0,12),(25818,1,1),(50869,1,2),(51593,1,3),(51050,1,4),(52153,1,5),(51688,1,6),(52307,1,7),(51609,1,8),(50847,1,9),(52779,1,10),(50474,1,11),(52307,1,12),(0x741a3e,1,35),(0x39348,1,53),(0x2ae644,1,54),(0xabce8,1,56),(26354,2,2),(51376,2,3),(51743,2,4),(51238,2,5),(52172,2,6),(51711,2,7),(52184,2,8),(53057,2,9),(51381,2,10),(51838,2,11),(51323,2,12),(0x8c0ba,2,54),(25546,3,3),(51735,3,4),(51957,3,5),(52147,3,6),(51713,3,7),(52252,3,8),(52599,3,9),(51671,3,10),(51210,3,11),(51713,3,12),(0x205fc7,3,34),(0xb40e0,3,35),(0xab09f,3,46),(0xb99fc,3,48),(25977,4,4),(52043,4,5),(51324,4,6),(51389,4,7),(51772,4,8),(51139,4,9),(51929,4,10),(52017,4,11),(50805,4,12),(18575,4,39),(20657,4,53),(0x479824,4,54),(0x3a951,4,56),(26087,5,5),(51064,5,6),(51093,5,7),(51186,5,8),(50337,5,9),(51702,5,10),(52093,5,11),(51607,5,12),(25875,6,6),(52421,6,7),(51441,6,8),(51749,6,9),(51924,6,10),(51643,6,11),(52173,6,12),(26374,7,7),(52117,7,8),(53370,7,9),(51415,7,10),(51409,7,11),(52524,7,12),(0x7204b,7,56),(25771,8,8),(51815,8,9),(51556,8,10),(52300,8,11),(51495,8,12),(26425,9,9),(51937,9,10),(52115,9,11),(51524,9,12),(25571,10,10),(51870,10,11),(52345,10,12),(25799,11,11),(50503,11,12),(26652,12,12),(38140,13,53),(8758,14,14),(39162,14,44),(52507,14,57),(19212,16,57),(10335,17,46),(30811,20,24),(61217,20,25),(0x3c911,20,35),(20074,20,44),(0x3d95d,20,46),(0x2338f,20,50),(35182,22,44),(0x56f97,22,45),(0x64434,24,24),(21694,24,29),(0x4d1e5,24,32),(0x40ea6,24,34),(0x21c198,24,35),(37426,24,39),(0x5f9d8,24,46),(32757,24,50),(0x18ecd,24,56),(0x6277f,25,56),(0x10c439,26,35),(0x9ce77,26,46),(29951,29,46),(12373,29,55),(0x29cbc,30,56),(0xad326,32,35),(9153,32,39),(0x59cdd,32,46),(41175,32,50),(0x2fd3a,32,52),(0x9f93d,32,54),(944,32,55),(93122,33,54),(0x737a3,34,35),(0x1d8d1,34,46),(0x34c32,34,50),(0x2b20ac,35,35),(0x234f37,35,46),(0x26249f,35,48),(0x2c1ff7,35,53),(0x42f1d,35,56),(0x1bbd69,35,57),(11558,39,44),(67429,39,45),(41895,43,53),(0x1c0f5,44,53),(0x2dd36,44,56),(35121,45,53),(0x813c3,45,54),(0x37224,45,56),(0x55305,46,46),(0x453e9,46,47),(0xae150,46,56),(0x5cad2,46,57),(0x8985e,50,56),(0x521da,54,57),(0x70212,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(733,![12,-12,40,-13,-13,-8,18,-29,-8,-6,-2,-10,24]),(583,![0,40,5,12,15,-12,0,-13,-11,8,-33,32,14]),(424,![31,-9,22,40,-13,-26,-24,31,-24,-34,16,19,-1]),(1720,![2,-28,22,0,16,-1,-8,-15,9,12,-11,25,-40]),(9,![35,8,-23,-9,13,30,-13,-35,-7,-40,1,0,-9])]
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
theorem conclusion : AffineWireTree.Solves t12992 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12992

namespace W113Vega13.C00.N12993
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12993
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12993.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x57c66,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,34630,0x110101000012,[.raw 2 0x35ddff7 29 0x1360205382337053505342833052d01260a231e1a0818020f020e5a19]⟩,⟨2,78795,0x11012000011,[.raw 2 0x3d77ff5 12 0x139020131012e012c020308]⟩,⟨2,0x2ad73,0x1001010111002,[.raw 2 0x1f7757f 8 0x134020136020204]⟩,⟨2,58762,0x110101011002,[.raw 2 0x35ddd7f 17 0x138013601340130012e012c020d013102]⟩,⟨2,65239,0x1100102111100,[.raw 2 0x17df55f 12 0x131012e012c020308013902]⟩,⟨2,95816,0x1120100111100,[.raw 2 0x17df55f 10 0x12e0222020206013902]⟩,⟨2,17046,0x1001010111102,[.raw 2 0x1f7755f 29 0x5382337053505342833052d01260a231e1a0818020f020e5a19013602]⟩,⟨2,2484,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,30177,0x21011000011,[.raw 2 0x3f75ff5 10 0x13902012e0222020206]⟩,⟨2,82049,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12993.length) := [(19136,0,0),(37327,0,1),(38472,0,2),(37934,0,3),(37296,0,4),(36840,0,5),(37016,0,6),(38584,0,7),(37828,0,8),(36878,0,9),(38192,0,10),(37900,0,11),(37898,0,12),(18202,1,1),(37223,1,2),(37875,1,3),(37157,1,4),(37794,1,5),(37155,1,6),(38901,1,7),(38086,1,8),(37467,1,9),(38395,1,10),(0x49bd83,1,11),(36607,1,12),(0xb0a5b,1,35),(0x151ad3,1,46),(95360,1,51),(0x471e06,1,54),(18537,2,2),(37399,2,3),(37306,2,4),(36918,2,5),(36789,2,6),(39092,2,7),(37463,2,8),(37236,2,9),(38574,2,10),(37476,2,11),(38720,2,12),(0x12e8cd,2,44),(0x61d9b,2,54),(19455,3,3),(37358,3,4),(38118,3,5),(37223,3,6),(37947,3,7),(37232,3,8),(36746,3,9),(38335,3,10),(37263,3,11),(37397,3,12),(0x1ac17,3,29),(0x5916d3,3,34),(0x1d8bbc,3,35),(0xda5aa,3,46),(0xc7e59,3,57),(18692,4,4),(37732,4,5),(37783,4,6),(38126,4,7),(37951,4,8),(38082,4,9),(37843,4,10),(37735,4,11),(37174,4,12),(16947,4,39),(19419,5,5),(38218,5,6),(37024,5,7),(37605,5,8),(38117,5,9),(37487,5,10),(37386,5,11),(36684,5,12),(19022,6,6),(37646,6,7),(37859,6,8),(38402,6,9),(37535,6,10),(37577,6,11),(36898,6,12),(0x3d01b,6,46),(18389,7,7),(37360,7,8),(37056,7,9),(37148,7,10),(37882,7,11),(39144,7,12),(0x11b21f,7,56),(18738,8,8),(38061,8,9),(37398,8,10),(37581,8,11),(38344,8,12),(19428,9,9),(36988,9,10),(37826,9,11),(37286,9,12),(0x4a7b9,9,35),(18774,10,10),(37714,10,11),(38144,10,12),(0x737aa,10,54),(18824,11,11),(38274,11,12),(0x4af58,11,22),(0x4720c,11,29),(0x1b5d4e,11,56),(0x39c93,11,57),(18967,12,12),(0x5030c2,12,35),(47267,14,26),(0x3d263,14,49),(0x445cd,14,54),(3789,15,39),(18132,16,22),(0xa34cf,16,35),(0x38f45,16,46),(63170,17,35),(11,17,44),(0x8b2ea,17,46),(0x3b4e1,20,35),(94027,20,44),(19340,20,46),(0x3b68e,20,55),(0x3810e,22,35),(0x1fa3b,22,45),(0x44df4,22,46),(0x5f2bc,24,34),(55598,24,39),(0x1e5f9,25,34),(0x232e3,25,56),(0x15c429,26,35),(0x5426e,26,46),(0x29093,29,35),(51462,29,51),(22081,29,52),(0x34d99,29,54),(320,32,39),(0x4cf07,32,46),(25815,32,53),(0x21c3f,33,35),(0x31c104,34,36),(0x2dc7de,34,44),(0x51c55,34,57),(0xc802f,35,47),(0x1d910f,36,46),(0xb0fe0,36,56),(14903,39,44),(63959,39,45),(2583,39,55),(28727,39,57),(0xe3c77,44,53),(0x7defe,44,56),(21677,45,49),(0x1a574,45,53),(0x1772f3,45,54),(79762,45,56),(0x64d75,46,47),(0x3020f,46,51),(0x2a40d,52,56),(0x3f73d,52,57),(0xbafff,54,57),(94757,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(987,![11,38,19,5,17,0,13,-40,-12,-2,-21,-1,24]),(114,![10,-35,17,-31,-8,21,14,-25,3,-29,13,-40,8]),(969,![2,11,-7,40,-7,20,-5,-6,-13,-25,14,-12,-21]),(529,![39,1,37,12,-10,-40,-33,32,-4,-40,20,7,39]),(2043,![12,9,-40,-9,2,1,-3,5,-17,5,11,-16,23])]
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
theorem conclusion : AffineWireTree.Solves t12993 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12993

namespace W113Vega13.C00.N12996
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12996
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12996.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x15d673c281a112ae0,0x111021000011,[.raw 2 0x357dff5 10 0x13202013a0138013406]⟩,⟨2,0x808dcd17ffd53df0,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x139edb9da42272f08,0x110101010002,[.raw 2 0x35dddff 12 0x13a01370136060131020304]⟩,⟨2,0x38946139655709b4,0x110101000112,[.raw 2 0x35ddfd7 10 0x1390138013306013402]⟩,⟨2,0x719c462a06f75504,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a0138013406013202]⟩,⟨2,0x5278c10084456bb0,0x1001010211001,[.raw 2 0x1f77d7d 14 0x13402013a01380136022302090a]⟩,⟨2,0x5075c199736aa030,0x1001010111002,[.raw 2 0x1f7757f 10 0x1340201390138013306]⟩,⟨2,0x1bb242788ed13080,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x498dfb52dedf0cdc,0x110101011200,[.raw 2 0x35ddd7f 6 0x13a02013102]⟩,⟨2,0x436c0a771400c69c,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x13702013a01380132020308]⟩,⟨2,0x4c2d5bc27dc95d60,0x110101001112,[.raw 2 0x35ddf57 8 0x133020104013702]⟩,⟨2,0x4e13ca283e06a48,0x1001020111001,[.raw 2 0x1f7f57d 10 0x13402013a0138013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12996.length) := [(0x188a9f599b057da0,3,13),(0x241ad2a57bb6b4710,3,14),(0x181b6d1ee6c5358c0,3,15),(0x6b5ac166f36fc4f8,3,16),(0x1fa02c2db03e3fbf8,3,22),(0x52e475688360a3d38,3,34),(0x21b1589ef5f2f71d38,3,57),(0x505bd5980ee97cbc,6,39),(0x1eb71e491e29c7ba8,11,26),(0x22e5e632bacfc61c8,11,33),(0x130fd8e71af563c34,13,53),(0x148122ab20c04e040,13,54),(0xbe570a9faf5b1be0,14,14),(0x758de276e17dcbf0,15,46),(0x23d04013b24a6178,15,54),(0xbe29b878e0a4bfb0,16,35),(0x169d35e90da29ee94,16,46),(0x14d8181ff073f8c90,17,45),(0x36d3b20683743aec,17,56),(0x1d1d3f1cdc80954a0,17,57),(0x95cf3bd14a0527f8,17,58),(0x24ea5bab898980290,18,35),(0x940ab27f59da1324,20,56),(0x3597ca6e59020ff08,22,35),(0xbed32828b0ce9ea4,22,45),(0x12535d70b2750a400,22,56),(0x4f4ed6599bff1e78,23,46),(0x2b1f66489b13f3a48,24,24),(0x15cfa9b9d943ffca0,24,32),(0x119f33f3fcec9c5c,24,39),(0x123bbb22e9d4b80a8,24,53),(0xe502a19390ec7c34,24,54),(0x2703f3f2f7902460,26,35),(0x23bc48599a153d370,26,46),(0x17003f20f9010b434,26,57),(0x7b42889ef35b18a4,27,54),(0x165464fd638f43d68,28,46),(0x2ace256764c4aa808,29,53),(0x2447828763686b3c8,29,54),(0xc35f02391be4392c,31,54),(0x71837474af1e1404,32,46),(0xa25a3fda735f05d4,32,51),(0x1be83d817ae187ebe,33,54),(0x29b194e706ad6772c,34,44),(0xb552e1a559886a600,34,45),(0x9697b154575b141b8,34,56),(0x756080623a6eb714,35,39),(0xaad894cc9455266c8,35,52),(0xfb4e4478129d844,38,51),(0x405cbd60113bc9e,38,53),(0xb86e027a495604e3,38,54),(0x88ffe9ca516566,39,39),(0xbcd8c4b54ae9a5a,39,43),(0x23a98decbadacdee,39,44),(0x1b68bb3e7feca630,39,50),(0x27fc786036128dc,39,51),(0xbc25f1e2b097058,39,56),(0x244306107d82f232,39,58),(0xe9b1ee37b40d0fa,40,46),(0x15fdb88e9149298,41,46),(0xc237c61cb844668,41,54),(0x6c94f583ecd8e36,42,46),(0x1727395fa2af1738,44,47),(0x14d8ca738356b3b96,44,53),(0x10c1a1ed3620cbc52,44,54),(0x8bce878a8d7770dd4,44,57),(0x12a2ecb4de0e1c280,45,57),(0x3aea8372d86b380e,46,47),(0x4d3e4850799c956c,46,56),(0x2d647d29ed8117fe6,48,51),(0x4c942440236d1743c,50,50),(0x1c26902777d1dcce2,50,53),(0x5ed116a5449b091c,53,55),(0x39754057576d87b62,54,56),(0x23b04d1f12fd9c83d,54,58),(0x647c3e74e772ec26e,56,57),(0x467e37968b1d23902,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t12996 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12996

namespace W113Vega13.C00.N12999
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12999
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12999.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1babebc2911aa8,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x70e9f228367a52,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x25d3e14bcd3300,0x110211000011,[.raw 2 0x35f5ff5 8 0x136020704013c02]⟩,⟨2,0x39b30c805c723c,0x112011000011,[.raw 2 0x35f5ff5 6 0x13202013c02]⟩,⟨2,0x779b451c38e642,0x1001010111002,[.raw 2 0x1f7757f 10 0x1340201390138013306]⟩,⟨2,0xc770e9a6f2a62e,0x1001010110002,[.raw 2 0x1f775ff 8 0x137020133020104]⟩,⟨2,0x4342379730b79c,0x1001010210001,[.raw 2 0x1f77dfd 27 0x13702053c14360530052c0127142302210620041a0a030a011e17]⟩,⟨2,0xcde18bf5dc84a6,0x111001010021,[.raw 2 0x357ddfd 8 0x139020138020304]⟩,⟨2,0x147bce8320ef70,0x110101011102,[.raw 2 0x35ddd5f 23 0x53923372833052e052d01261a21022004184b13013a02]⟩,⟨2,0x3a3ce59e1c1ee0,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013a02]⟩,⟨2,0x5ce73abbffe20a,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13c02013202]⟩,⟨2,0x86b95a8dc00b7e,0x110011000211,[.raw 2 0x35f5ff5 6 0x12d02013c02]⟩,⟨2,0x2505df8a1d50c4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xa45f7b8dc4dc,0x110101210100,[.raw 2 0x35ddddf 17 0x53805370620021d020e0a0b013a020304]⟩,⟨2,0xb5bca5cb59b6,0x110101001012,[.raw 2 0x35ddf77 12 0x136020304013c0137012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12999.length) := [(0x2b415bfa91afd1c,3,22),(0xe664d03b337b18,3,26),(0x24d2d73e57a1978,11,26),(0xcdd0978741c748,11,33),(0x1a1371acc7be718,13,35),(0x1117d7784c89872,13,46),(0xc1061f2d21d2ac,13,51),(0x117f6d501c6a580,13,54),(0x2351ee696a1cc14,13,58),(0x418d8e57bbfa28,14,14),(0x2bfdef1a3935ac,14,33),(0x55b22817c3f19e,14,46),(0x10fcf8c21237dfe,14,56),(0x1f0af989705a650,15,35),(0x15fb86be9ea9106,15,51),(0x1d19cd326b716c8,15,58),(0x3bb04133afad6,16,46),(0x66e84bc3a0e3a4,17,35),(0xf5ae5b9f1b03ba,17,57),(0xa485eccaaf7fb2,18,46),(0x12696b9f2bd0cbc,22,45),(0x7111c6e8df0de0,22,46),(0x15793affbd3ffac,24,24),(0x91146ccf686538,24,32),(0x1ff8f6963275b2,24,39),(0x11bd3d330c2f346,24,43),(0x22686bd3caf5e76,24,51),(0x667a264bea0c98,24,53),(0x1332676b091ed0e,24,58),(0x1e93990708fb0a4,25,35),(0x4f3676ab2b6efa,25,54),(0x2f47889063928ae,25,58),(0x13cc7e8363c1ed6,26,46),(0x13e08bfe046011c,26,57),(0x4f264b8b51f1c,26,58),(0x7808599d14ce96,26,60),(0x3bb04133afad6,28,46),(0x88cb119af54330,29,54),(0x7c6eea895ff604,30,35),(0x1dcb78f504c3d4c,31,54),(0xbbd5099086f440,32,46),(0xf6d621cde6859a,32,50),(0x394f5925269b6ea,33,46),(0x8b427dae3dcf44,33,51),(0xdca3d44b863b16,33,57),(0x1d2f7d3a3bc9c90,33,58),(0x1f274a376d5864,35,38),(0x566eb8a2c8ab16,35,39),(0x4264d67f23e864,35,40),(0x2f9e960a0c181c,38,46),(0x3f71f457d1ec29,38,54),(0x138201f89f9f13,38,58),(0x2259eec119147b,39,46),(0x686faad3f9a00,39,48),(0x2b1e382c7418a7,39,56),(0x8554800beed8e,40,46),(0x56d1d333e842,40,53),(0x279766dd94119,40,54),(0xe93238b7404cd,40,55),(0x57f80f2e221152b,43,50),(0x6dfe2c0319a700d,44,57),(0x2b526e6c28f6b05,44,60),(0x5011d1c66a2a431,45,51),(0x335260275eddd4,45,54),(0x8d5b64da3e8bd1,45,60),(0x17729e96a455614,48,50),(0xa32e7aeb360a00,48,51),(0x30304ed15858d49,48,58),(0xac44d457388c00,50,53),(0x26210bbb3db97a8,51,56),(0x366d29028b8bc1d,51,59),(0x310ffdfd106bed,54,59),(0x3d86a0417d765d9,57,59),(0x2724a81c2101889,59,60)]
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
theorem conclusion : AffineWireTree.Solves t12999 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12999

namespace W113Vega13.C00.N13000
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13000.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x161668a0b695c2ad7c,0x1001010111002,[.raw 2 0x1f7757f 10 0x1340201390138013306]⟩,⟨2,0x53b7c9c7f021e76a68,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x7b09ffc3a0dd8c8a54,0x111001010021,[.raw 2 0x357ddfd 8 0x139020138020304]⟩,⟨2,0xd3f8efdb3adab416b4,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x3252749a385d59f8c,0x110101000012,[.raw 2 0x35ddff7 19 0x136020537053405330220041a0218020e0f0f]⟩,⟨2,0x2df2de11a0b8ef33c8,0x1001010100012,[.raw 2 0x1f777f7 23 0x13a02053923372833052e052d01261a21022004184b13]⟩,⟨2,0x2c9ec10bf1bb29067c,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x68c0ebd1ffa9ddc06c,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013c02]⟩,⟨2,0x3d3140373364da3a5e,0x110021000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x215d23d4e4431a62e4,0x110101210100,[.raw 2 0x35ddddf 17 0x53805370620021d020e0a0b013a020304]⟩,⟨2,0x30e129757ae6a79538,0x110101211000,[.raw 2 0x35ddd7f 19 0x53c0a3a052e0620021d02180a030a0f013102]⟩,⟨2,0x37949deb06a4c328f0,0x2001010100011,[.raw 2 0x3f777f5 8 0x13a02012e020204]⟩,⟨2,0x1f5532a5eecb67e4c,0x110121011100,[.raw 2 0x35ddd5f 28 0x1e13c32391933322e322d012704263c21142001821801e115013a02]⟩,⟨2,0x1d0d66fd96eb1fce7e,0x110011000012,[.raw 2 0x35f5ff7 8 0x13c02012f020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13000.length) := [(0x105ebf33aeba73af5d0,11,26),(0xafdbd089257af99018,11,33),(0x20e4ae6f8bfe08608,13,46),(0x2c7bac5a033652c280,13,51),(0x4f91ef13c86d9d28fc,13,54),(0xe549d67d9e49fb912,13,60),(0x17ff01657f95a561e8,14,14),(0x4efb9ad34115db588,14,16),(0xf1cf0cefbf699df58,14,17),(0x3fc26353f658087e08,14,26),(0x968d2f35375445b28,14,33),(0xcf2bab4b4ce4f648e8,14,46),(0x25ab4fde1a30a3af18,14,56),(0xd9e650627b0c46ffaa,14,60),(0x3ea66c3c12cae28230,15,51),(0x59eb6c53f35d2c4178,15,60),(0xcc857909eb112d0e98,16,35),(0x59eb6c53f35d2c4178,16,46),(0x8330e0bdc806a3de48,16,51),(0xbccbd1141a2ce0306c,17,57),(0x2bd9903db26d32eb6c,18,57),(0x1f5b91a9f3e764e2b8,19,57),(0x656aa83cd0c1a41f90,20,24),(0x3e05eac895886c30a8,20,48),(0xe642ace14d173d051a,20,60),(0xd32ca94f4deef4a3a0,21,51),(0x13a24e8bb2879a1e7a8,21,58),(0x1af27bd79a2adf230,22,22),(0x25c85a0575e880ae5c,22,46),(0x9cddf7197308ae124c,22,48),(0x4b90b40aebd1015cb8,22,56),(0x1779584597c291aa338,22,60),(0x14f7b8fcd5c4a25f60,23,54),(0xd027a3bcff3968ee30,24,24),(0x5cbe3097efe33f6400,24,29),(0xf79e957e90a1c0f2c,24,38),(0x140c1197445e5656394,24,53),(0x1ddffc125b1b0fd4f8,24,55),(0x7635b55a04cd6fc524,25,51),(0x20d46927e30f692722c,25,57),(0x1e058f7c1d0af75bf4c,26,46),(0x1ef8b71fbe718030838,26,58),(0x17568c598704d9fcb8,27,54),(0x40016655d30c26d518,28,32),(0xec7626d669c70c490,28,46),(0x293cefdb8e6e8b0a64,29,44),(0x2ca0c8d2c1ef231684,29,56),(0xadbb84be55dd5b3648,29,60),(0x690cd0aad1408d8cd8,31,57),(0x1a7bd85ce050d0010,32,32),(0xee8ffd3dbe525949c,32,38),(0x57c439f8d61125bd8,32,39),(0xc127c1c377c93a7d98,33,46),(0x1339ee798dc8e7643dc,33,51),(0x67dfca99816c48f348,33,54),(0xf049a67cc34743d128,33,57),(0x47ced1164f4dec9a88,33,58),(0xa67da574380d79274,33,60),(0x657cdec9706446654,35,39),(0xdc1876037cf3b76fe,38,53),(0x110ad5aa71da3a5966,38,58),(0x170f1482fd0d7a5333,38,60),(0x75bcdd92e0ef3e8a0,39,43),(0x1033888b3b824aa410,39,46),(0x6321a51f78888b1ce,39,53),(0x20cccbd5c9035c1cd6,39,56),(0x148459aa2967db6064,40,46),(0x13d591c6e559b969cf,40,60),(0x12d1d7813e166172d6,41,46),(0xba0cf5a7815af6c8,41,51),(0x8d4d5ec83e35ffd14,41,54),(0xea217e7c3f4107aee,41,58),(0x8b739005a8bdf4ec,42,60),(0x15121240500ee0bc814,51,56),(0x4c4822b17b0bfcfffa,56,57)]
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
theorem conclusion : AffineWireTree.Solves t13000 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13000

namespace W113Vega13.C00.N13001
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13001
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13001.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2a892424f45f90be75e,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x16b066554df3423b884,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x1e2d383fd6c66397432,0x110101001112,[.raw 2 0x35ddf57 8 0x133020104013702]⟩,⟨2,0x832cafbf0391191bfe,0x1001010111102,[.raw 2 0x1f7755f 19 0x537053405330220041a0218020e0f0f013602]⟩,⟨2,0x1a4cad00fca84e92880,0x1001010110002,[.raw 2 0x1f775ff 8 0x137020133020104]⟩,⟨2,0x115f50b48a3b46d2146,0x1001010111002,[.raw 2 0x1f7757f 8 0x134020136020204]⟩,⟨2,0x115bdd374c47b17fae6,0x1001010110102,[.raw 2 0x1f775df 10 0x1370202040136020304]⟩,⟨2,0x1064bcbf8b3d6df7266,0x1001210110100,[.raw 2 0x1f775df 19 0x53805370220021d0418020e0a0d0136020304]⟩,⟨2,0x97d4fe1110493888aa,0x110101001012,[.raw 2 0x35ddf77 10 0x1360203040137020204]⟩,⟨2,0x25f7e901d0baca17300,0x121001010011,[.raw 2 0x377ddf5 29 0x13902143b0f380537053405330a300f2e052d142b1423022008181e19]⟩,⟨2,0xfb8ab738719030c46a,0x110101210100,[.raw 2 0x35ddddf 17 0x53805370620021d020e0a0b013a020304]⟩,⟨2,0x5166d554e327a3afce,0x1020110101100,[.raw 2 0x1fd775f 29 0x143b0f380537053405330a300f2e052d142b1423022008181e19013902]⟩,⟨2,0x74a3f25f04ac4d5d58,0x120100111100,[.raw 2 0x37df55f 8 0x13b020404012b02]⟩,⟨2,0x2e8481df324ed5ce8be,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b02013b020404]⟩,⟨2,0xc1b3bc35ac1bb1f6fa,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1270f9f26721205c4,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x3664e8f36e2b4f5aea,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x186b7f95a7a80ef2296,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x38557f0c072c1950cc,0x110110200110,[.raw 2 0x35d7fd7 14 0x13b013901380207080135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13001.length) := [(0x38f4d75022183da0efc,3,26),(0x4acfa72aedda71e1638,11,14),(0x13c3e691c50525ea2f9c,11,26),(0xda245783bda91abcec,13,17),(0x2ed8c4efe7bdb5f4ab2,13,46),(0x10aefe0814bc3ee057c,13,58),(0x1ac5ccb58d14f97f1cc,14,14),(0x656328103421260637a,14,45),(0x1468b94ef0f361149e0,14,46),(0x8018096ec571a765f88,14,56),(0x546c9eb549e7afceefa,15,58),(0x6cfe663e148a096e20a,15,59),(0x108fd139305f127bf6,17,45),(0x2fe34d6d00e8f831826,17,56),(0x6b00021bb97c0bedab6,17,57),(0x4d311860eba49ba9e5c,18,46),(0x29b1bc596a609f53c72,21,46),(0x5251efc270e0bd38986,21,58),(0x3c3a959ab50b3fb3db6,22,45),(0x965d38c2b7319c0068,22,46),(0x8eb9eedcc0fbbc1f76,23,50),(0x5eff288a52a22daab8,24,35),(0x341477790799b68596,24,38),(0xa4519e64489d141992,24,39),(0x7c8469b8e06f1b03ba4,24,50),(0x1802c45acce4eb6f2d0,24,52),(0xcd00e1bde3b72e861a0,24,53),(0x3307cc4a3f422e01760,24,55),(0x26e1aa2e1a05a3ad22a,24,59),(0x585e853c0d1cfcc686a,25,53),(0x8ec9fc69b59f5a66062,25,57),(0xae261d268c2900208aa,25,58),(0xb3c233c65f693e4b678,25,59),(0x3ad435a73cdbb4268,26,26),(0x5e9793767a2c6e194dc,26,35),(0x247630d224b0f663416,26,46),(0xeda511b095530c2c70,26,58),(0x259923a4a981fa2476e,28,46),(0x15da520d2c2d706ddda,28,50),(0xb2384f4612905111c,29,39),(0x3764fa0252c8c1f49be,29,44),(0x9b1dc44f117999dbdda,29,50),(0x4b095d0fb52cdd7488a,29,53),(0x2b62ddefb97be4c35e4,29,54),(0x12f0ecc87b55c8daec4,30,59),(0x811ffe778d52dda902c,31,59),(0xabd35fa9770ca59cc78,32,35),(0x619709bd626087b44ec,32,44),(0x2f88f7fbdc16059f454,32,59),(0x4c715ee84290e3fbf5c,33,46),(0x6a68e8d36b37f9693d0,33,54),(0xa556b7f4eb9a63874a,35,41),(0x6ccaf13dc8f6a3408c,38,46),(0xa6eaa08518ec0d55c2,38,58),(0x3195535e19c1208787,38,59),(0x6f82bd120cfacf8622,39,43),(0x5b8a50d7db1042a474,39,44),(0x38a6760dcf8a336d89,39,48),(0x1c7652d8d48d204548,39,50),(0xaf36d3b53730142c7,40,46),(0x3441318a01606ae8ec,41,46),(0xb285898817c989c3a91,43,50),(0xe3b1a3cdb4afe1c86c,43,54),(0x29eeec6e2c492d56c05,45,47),(0xeb6d55fdfbae26216fb,45,59),(0x947557d331437cee9fa,50,53),(0xee54a497e418c126a0,51,56),(0xafb4a309b811a06e02,52,52),(0x604bf1c55a22243cb5,53,56),(0x35f18a769dfd0816749,55,55),(0xbdc5d87610392da6060,57,57)]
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
theorem conclusion : AffineWireTree.Solves t13001 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13001

namespace W113Vega13.C00.N13004
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13004
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13004.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x23322004c24b4afa8b74,0x111021000011,[.raw 2 0x357dff5 8 0x132020139020404]⟩,⟨2,0x15110fa211019e549b3e,0x110201010011,[.raw 2 0x35fddf5 10 0x1360204040139020904]⟩,⟨2,0xebc904e1aa94fbd9eda,0x110101000012,[.raw 2 0x35ddff7 19 0x136020537053405330220041a0218020e0f0f]⟩,⟨2,0x48d0686053c7a755b35a,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x17a35335095621771c30,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013902]⟩,⟨2,0x9deb5bb659fe6163916,0x1001010110002,[.raw 2 0x1f775ff 8 0x137020133020104]⟩,⟨2,0x8dae38dcb49570a926e,0x1001210110100,[.raw 2 0x1f775df 24 0x7d3b193819377d2c042901260a1d64180293110136020304]⟩,⟨2,0x374f56afcc4109b8a5ea,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x39b425e2016fc98356e,0x111201011001,[.raw 2 0x357dd7d 23 0xa340a330532052e0220061d02180a090a031413013802]⟩,⟨2,0x379d3c79269165d57b06,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139020404013202]⟩,⟨2,0x675d2f2e676d3613772,0x1000210101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0x130d30568f8d625e0fdc,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1af713c3af587bed63d8,0x110101001012,[.raw 2 0x35ddf77 23 0x1360203040a3b143705330a2c0220041a0218020e1911]⟩,⟨2,0x642e0de6210de5c5f0,0x1000210100110,[.raw 2 0x1ff77d7 23 0x138020a340a330532052e0220061d02180a090a031413]⟩,⟨2,0xf69ad754fb267fb25e6,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13b02012c020304]⟩,⟨2,0x1ca5b09f59cd18a06596,0x1011010001211,[.raw 2 0x1d77f75 8 0x13b020304012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13004.length) := [(0x71040f48e6d92ca23dfc,3,13),(0x46d3ad2520abd5d00cf8,3,15),(0x158d88d5fc1210c7a8c4,3,31),(0x7d172c7d496fd99b124,3,38),(0x9535c0f5f9fef22bedb0,11,14),(0xca3796485198b0b7c200,11,26),(0x1425745f0383132bbfc8,11,33),(0x214276714d828903e1da,11,45),(0x2220a7740e6df7ea3d56,13,51),(0x2012b0e6dcafd8d23f32,13,53),(0x1d87c9e8162a65f00118,14,14),(0x7019ff7a67953dc62fc,14,26),(0x651bcb2428cc585be100,15,46),(0x70323102014da9545c5e,15,54),(0x2e31209335fbc993cca,15,57),(0x738e8929753d0c35a868,17,58),(0x3a970c1394f3daae6d4e,18,46),(0x2258c451a6287a2c273c,18,58),(0x598ae961cc04027ca4a,18,59),(0x4b5ed7adfe6038f7168,20,32),(0x3488bce772b4437304bc,20,57),(0x51a00542e7b6b437d64c,22,45),(0x389e05e24698d45873d0,22,50),(0x4f40a2946f58cf7b8858,24,24),(0x2da772a18d90c9ee9e54,24,29),(0x14bf3977f920e799b6ac,24,32),(0x2ec9d637213dfc24f020,24,46),(0xf69b78ed7f2d81daac6,24,53),(0xf7cab8bcbde01dd5b4e,24,57),(0xc86a585a4931b846dfc,25,35),(0x2f5ad980dbb382de4f22,25,59),(0x247331afa6d25d9c632a4,26,35),(0x1225aeba7e15be1726ff2,26,46),(0x5ac35003916bb3462fd6,26,59),(0x1c04b588dae12b94f8f0,29,29),(0x86cb90b727a24e6eaa3e,29,53),(0x3c32d4f3e80e1d419c18,29,54),(0x38fb21fb146053a0122,29,56),(0x1482601ee68357948c08,30,46),(0x29785bd4155de3d586d0,30,54),(0x30464853be5fe5710e60,31,35),(0x2210f85c76f3a79e04a,31,46),(0x3b823b3381eb24df3c76,31,59),(0x1914c631993222eaed3c,32,32),(0x6dc8428095a4c8250354,32,46),(0xaf3618a6e1fdb4b7f460,32,57),(0x2559547f135e45355e590,33,35),(0x20ac8ba4e7eba1c40ab68,33,54),(0xcbe7434108d731c6c0,35,39),(0xe6e60debb10f4d47bc6,35,40),(0x2246ed83a166ebe75c20,35,41),(0x2ccf80437948b5ebf30c,35,42),(0x1997ddd80b0552077479,38,57),(0x1842bc2c116e28f5f,39,39),(0xc1c72952a6ba81501fd,39,44),(0xfe0604b31fa99161e54,39,50),(0x24ec244738d77f05bf2,39,53),(0x2ec63b06beec6e0424a,39,58),(0x1df2ee143751183826c,40,46),(0x6f36bc1782cf8ae8216,40,50),(0xb1dd3209f490da20cbf2,43,50),(0xbb2ff6e678d0e153b85,44,46),(0x161f345b06e6b5242aa9,44,59),(0x2533e9825d004f3bea04,45,47),(0x1e9975052b0996791da8,45,51),(0x53206d3f6edded7ab179,47,48),(0x2ce8ca1db3bcf0f111c6,47,58),(0x241ce8d24ec75587a462,48,48),(0x66de5d8dea1f7dd28d15,48,51),(0x2ffc682c815851da6592,48,52),(0x5a99925c46c4e610b5b,50,53),(0x6d49c607bb16d4c3c311,54,56),(0x67f6471f1d245a7fb9ca,55,55),(0x1d9965a8f9a95a462f446,57,59),(0x1005f21f19f3d08c8c145,58,59)]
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
theorem conclusion : AffineWireTree.Solves t13004 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13004

namespace W113Vega13.C00.N13005
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13005
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13005.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xb52acb8b503c,0x110201010011,[.raw 2 0x35fddf5 10 0x1360204040139020904]⟩,⟨2,0x1e1fd6e87d5d4,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x2b7d7c4510b1c,0x110101000012,[.raw 2 0x35ddff7 19 0x136020537053405330220041a0218020e0f0f]⟩,⟨2,0x19833cf07942c,0x1001010111102,[.raw 2 0x1f7755f 19 0x537053405330220041a0218020e0f0f013602]⟩,⟨2,0xbf241e2aa1f4,0x111021010011,[.raw 2 0x357ddf5 8 0x132020404013902]⟩,⟨2,0xd7e5ccdeff84,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013902]⟩,⟨2,0x3c7096429648,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x41c36fbcf1ef0,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139020404013202]⟩,⟨2,0x1162cc7b625f4,0x110101211000,[.raw 2 0x35ddd7f 27 0xf3b0537053205300a2e052b0a230a220620021d02141917013102]⟩,⟨2,0x1345692b0a7ec,0x1011010200111,[.raw 2 0x1d77fd5 17 0x53805370220021d0416020e0a0d013b02]⟩,⟨2,0x134ed9aa35748,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013b02]⟩,⟨2,0x38c1aa95584,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩,⟨2,0x227852ea46a0,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x81ea5ace6c8,0x1011010201011,[.raw 2 0x1d77f75 10 0x12b0222020306012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13005.length) := [(0x95205e3e52420,1,14),(0x1bcc839e06c48,1,29),(0x18ad362c94ae8,1,33),(0x18528ca1d9d58,3,13),(0x42147a497db58,3,26),(0x34d5eb89385c,3,38),(0x8baaecc3d604c,4,53),(0x205fabea70f358,4,54),(0x1e68025d596b8c,9,59),(0x8e1105a1b5b6c,10,54),(0x1803ce5b250cc,10,57),(0x88682e6282ce0,11,26),(0x7819ee0ced7c4,11,46),(0xcbf4b274802e0,13,35),(0x28ae02480a91c,13,46),(0x4c2e3bb5771bc,13,51),(0xac599e936120,13,53),(0xdeac2c4712d0,14,35),(0x2e5d10b3ddf8,14,39),(0x1b9ba5031d1f0,14,45),(0x218d19dbc1748,14,56),(0x1cb28a2981218,14,58),(0x2c2ee79511e7c,15,46),(0x3977e63d14670,16,35),(0xd4b8298d1f5b0,18,35),(0x139ee0fe7fa58,18,46),(0x2081b425ff280,20,32),(0x28a92d5dd1dd8,20,48),(0x3a3b743f6abac,22,43),(0x601e8b9798a70,22,45),(0x22272bd850a78,24,24),(0x8e121c964ad0,24,43),(0x6792bba0cd40,24,51),(0x321de0785c618,24,53),(0x59909e141862c,24,57),(0x2d834bf281080,24,59),(0x2eb04a5d0ace8,26,26),(0x93fe6a9aca88,26,29),(0x1550585ecdfbd8,26,35),(0xa280246c92df2,26,46),(0x1f1f133c22640,28,35),(0x17d4e6d5f5e08,29,47),(0xe0d2dee9de4,29,48),(0x3aff0241c10e8,29,53),(0x30f96d0502674,29,54),(0xa82c5656f68ac,29,59),(0x308407fac63e8,30,35),(0x29385fc5b6388,31,46),(0x12ebed9f41d30,32,32),(0x5d6e3742291e0,32,35),(0xccb037737c560,32,57),(0x5284da433faf8,32,59),(0x4409a9439acec,33,46),(0x188b8c9079980,33,54),(0x31db2eb9315d4,34,45),(0x16b91a43ca7bb4,34,48),(0xe94fd4467e85c,35,45),(0x44e6d473294,39,45),(0x4e8ce4ec6b56,39,50),(0x41f44ba91533,40,46),(0x75d5620fa679a,44,46),(0xb30cacf4ffe72,45,51),(0x3125a17708e16,45,54),(0x330fbd390a7c9,46,52),(0x5e3f498e64e4,46,59),(0x4172c1eac39f0,48,51),(0x24342f7fc90ac,48,53),(0x4a311511ed052,48,54),(0x5a33ec71d17a4,50,50),(0x2f56115ca6a3e,50,51),(0x6a3e980c7aeca,50,52),(0x1ffda758469e8,50,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t13005 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13005

namespace W113Vega13.C00.N13006
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13006.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xae01f5bcfe708,0x110101000112,[.raw 2 0x35ddfd7 8 0x136020204013402]⟩,⟨2,0x1d22bc3665d712,0x110101001102,[.raw 2 0x35ddf5f 8 0x133020137020104]⟩,⟨2,0x149087b287f42,0x110101001112,[.raw 2 0x35ddf57 8 0x133020104013702]⟩,⟨2,0x530e24c457d9a8,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x4a6b90d55faec,0x110101001012,[.raw 2 0x35ddf77 10 0x1360203040137020204]⟩,⟨2,0x274725dddf7fca,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139020404013202]⟩,⟨2,0x2c996402f381ca,0x1001010111102,[.raw 2 0x1f7755f 19 0x537053405330220041a0218020e0f0f013602]⟩,⟨2,0x10598e8461cc2c,0x1001010110102,[.raw 2 0x1f775df 10 0x1370202040136020304]⟩,⟨2,0x1745f756a19596,0x111021000011,[.raw 2 0x357dff5 8 0x132020139020404]⟩,⟨2,0xf287249109984,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013902]⟩,⟨2,0x71ccdc700440a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x5459bfb1af5bc,0x1000210101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0x177e4376e2a554,0x120100111100,[.raw 2 0x37df55f 8 0x13a020404012b02]⟩,⟨2,0xcec4f134e5d46,0x1001010110002,[.raw 2 0x1f775ff 8 0x137020133020104]⟩,⟨2,0x17128b5ed43c72,0x1001010111002,[.raw 2 0x1f7757f 8 0x134020136020204]⟩,⟨2,0x244f18c5513e36,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b02013a020404]⟩,⟨2,0x235b59e2a9baae,0x110101200100,[.raw 2 0x35ddfdf 12 0x13a012c012b060134020104]⟩,⟨2,0x13180992f60944,0x110100201100,[.raw 2 0x35dff5f 22 0x13a02012a01290128012701261421141a461901af11]⟩,⟨2,0x238e2200c6f1c,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13006.length) := [(0x87e15dfe350fc8,3,13),(0x4b4763d85fdd6,3,38),(0x4222c603ec0a,3,40),(0x34176c0c7c9318,11,26),(0x4d14e94b669bc6,13,53),(0x792b2e0d7d6e2,13,58),(0x4a13b668fc2ea0,14,14),(0xd2a79d2ba8d00,14,17),(0xeb65284f319c,14,39),(0x56cbc498b01a6,14,49),(0x9c07666c74cafe,14,54),(0x3237fec16feef4,14,56),(0x7bd3229b9220a4,14,57),(0x346a8e2561e994,15,46),(0xa6c948d348e680,15,58),(0x2955bbc273864,16,35),(0x2e4fd0eaabf76e,16,46),(0x6a1ded79fe742,17,46),(0x7684a4d5cd0648,19,35),(0x14ef955f89f398,19,46),(0x131afb4c15a4e4,22,45),(0x7282af82f1212,23,50),(0x32823e73fe240c,24,24),(0x281dc57b284390,24,32),(0x7b6fc3172f85a,24,39),(0xc0dea0d43a40ca,24,53),(0x33616392746000,24,54),(0xb67dfa3344bddc,24,57),(0xe7c2d2a6f6e6c6,24,58),(0x18b443368b96f0,25,29),(0xc5efc1be963990,25,35),(0xb032e686bd5ba,25,43),(0x5254475ce68de6,25,58),(0x2061b8632bca48,26,26),(0x59b3eb26b0594,26,33),(0x10881b716564688,26,35),(0x34b42bfeb33cac,26,45),(0x587c5420f573fc,26,46),(0x4f566774df10de,26,58),(0x2bba752e84bf0a,28,46),(0x12dc2561537750,29,29),(0x2333250b390b8,29,39),(0x883300c7ce6dcc,29,44),(0x36ffe9e18921f8,29,53),(0x416090827ea4e6,29,54),(0x665cd2d0d2324,32,39),(0xc3c80c3818df0,32,44),(0x5815f94eebbf8,32,46),(0xa28665226fa6e8,32,53),(0x814e7cca862df8,32,57),(0xc1f390ea581548,32,58),(0x11af45114d1264,33,33),(0x824882f9246eb2,33,46),(0x674db1c6b55766,33,54),(0x720d4d48bc72de,33,58),(0x1fce56d2b85b2,35,41),(0x12dfca7470f3a,38,50),(0x37197dff964fb,39,43),(0x1043c360b247e0,39,50),(0x160397ed7b653,40,43),(0x202e9eca4b2c7,40,50),(0x7f3c6cd8a812c6,43,54),(0x33b2377c4a0e68,43,55),(0x6c3ec088cbb0f3,43,57),(0x2f7f6bd3beaf625,45,58),(0x1b87f4050d9651,48,58),(0x1070fc908933229,50,51),(0x44eba289e8a321,50,53)]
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
theorem conclusion : AffineWireTree.Solves t13006 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13006

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve13006 : AffineWireTree.Solves t13006 goal := N13006.conclusion
theorem solve13005 : AffineWireTree.Solves t13005 goal := N13005.conclusion
theorem solve13004 : AffineWireTree.Solves t13004 goal := N13004.conclusion
theorem solve13003 : AffineWireTree.Solves t13003 goal := AffineWireTree.combine t13003 l13003 goal solve13004 solve13005
theorem solve13002 : AffineWireTree.Solves t13002 goal := AffineWireTree.combine t13002 l13002 goal solve13003 solve13006
theorem solve13001 : AffineWireTree.Solves t13001 goal := N13001.conclusion
theorem solve13000 : AffineWireTree.Solves t13000 goal := N13000.conclusion
theorem solve12999 : AffineWireTree.Solves t12999 goal := N12999.conclusion
theorem solve12998 : AffineWireTree.Solves t12998 goal := AffineWireTree.combine t12998 l12998 goal solve12999 solve13000
theorem solve12997 : AffineWireTree.Solves t12997 goal := AffineWireTree.combine t12997 l12997 goal solve12998 solve13001
theorem solve12996 : AffineWireTree.Solves t12996 goal := N12996.conclusion
theorem solve12995 : AffineWireTree.Solves t12995 goal := AffineWireTree.combine t12995 l12995 goal solve12996 solve12997
theorem solve12994 : AffineWireTree.Solves t12994 goal := AffineWireTree.combine t12994 l12994 goal solve12995 solve13002
theorem solve12993 : AffineWireTree.Solves t12993 goal := N12993.conclusion
theorem solve12992 : AffineWireTree.Solves t12992 goal := N12992.conclusion
theorem solve12991 : AffineWireTree.Solves t12991 goal := AffineWireTree.combine t12991 l12991 goal solve12992 solve12993
theorem solve12990 : AffineWireTree.Solves t12990 goal := AffineWireTree.combine t12990 l12990 goal solve12991 solve12994
theorem solve12989 : AffineWireTree.Solves t12989 goal := N12989.conclusion
theorem solve12988 : AffineWireTree.Solves t12988 goal := N12988.conclusion
theorem solve12987 : AffineWireTree.Solves t12987 goal := N12987.conclusion
theorem solve12986 : AffineWireTree.Solves t12986 goal := N12986.conclusion
theorem solve12985 : AffineWireTree.Solves t12985 goal := AffineWireTree.combine t12985 l12985 goal solve12986 solve12987
theorem solve12984 : AffineWireTree.Solves t12984 goal := AffineWireTree.combine t12984 l12984 goal solve12985 solve12988
theorem solve12983 : AffineWireTree.Solves t12983 goal := N12983.conclusion
theorem solve12982 : AffineWireTree.Solves t12982 goal := AffineWireTree.combine t12982 l12982 goal solve12983 solve12984
theorem solve12981 : AffineWireTree.Solves t12981 goal := N12981.conclusion
theorem solve12980 : AffineWireTree.Solves t12980 goal := N12980.conclusion
theorem solve12979 : AffineWireTree.Solves t12979 goal := AffineWireTree.combine t12979 l12979 goal solve12980 solve12981
theorem solve12978 : AffineWireTree.Solves t12978 goal := N12978.conclusion
theorem solve12977 : AffineWireTree.Solves t12977 goal := N12977.conclusion
theorem solve12976 : AffineWireTree.Solves t12976 goal := N12976.conclusion
theorem solve12975 : AffineWireTree.Solves t12975 goal := N12975.conclusion
theorem solve12974 : AffineWireTree.Solves t12974 goal := AffineWireTree.combine t12974 l12974 goal solve12975 solve12976
theorem solve12973 : AffineWireTree.Solves t12973 goal := AffineWireTree.combine t12973 l12973 goal solve12974 solve12977
theorem solve12972 : AffineWireTree.Solves t12972 goal := AffineWireTree.combine t12972 l12972 goal solve12973 solve12978
theorem solve12971 : AffineWireTree.Solves t12971 goal := AffineWireTree.combine t12971 l12971 goal solve12972 solve12979
theorem solve12970 : AffineWireTree.Solves t12970 goal := AffineWireTree.combine t12970 l12970 goal solve12971 solve12982
theorem solve12969 : AffineWireTree.Solves t12969 goal := AffineWireTree.combine t12969 l12969 goal solve12970 solve12989
theorem solve12968 : AffineWireTree.Solves t12968 goal := AffineWireTree.combine t12968 l12968 goal solve12969 solve12990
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
    have v12967 : Valid t12967 x := by
      refine push_valid 38 t12767 ⟨negLinear l12767, true⟩ x v12767 ?_
      change 0 < evalLinear (negLinear l12767) x
      rw [evalLinear_neg, e12767]
      exact neg_pos.mpr (hneg 3470 (by decide))
    have e12967 : evalLinear l12967 x = signedMass w 3395 := eval_mask w 3395 l12967 (by decide +kernel)
    have v12968 : Valid t12968 x := by
      refine push_valid 38 t12967 ⟨l12967, false⟩ x v12967 ?_
      change 0 ≤ evalLinear l12967 x
      rw [e12967]
      exact hpos 3395 (by decide)
    exact solve12968 x (fun j => hw.nonneg _) (weights_mass w hw) v12968
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := W113Vega13.PhysicalCase.solution
