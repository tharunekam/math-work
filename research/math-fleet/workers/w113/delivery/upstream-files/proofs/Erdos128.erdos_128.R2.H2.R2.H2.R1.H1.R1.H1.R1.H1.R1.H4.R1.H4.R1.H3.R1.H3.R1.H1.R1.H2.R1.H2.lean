import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
def t14847 := AffineClosure.negative t12105 l12105
def l14847 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t14848 := AffineClosure.positive t14847 l14847
def l14848 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t14849 := AffineClosure.positive t14848 l14848
def l14849 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t14850 := AffineClosure.positive t14849 l14849
def l14850 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t14851 := AffineClosure.positive t14850 l14850
def l14851 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t14909 := AffineClosure.negative t14851 l14851
def l14909 : Linear 13 := ![1,1,-1,1,1,1,-1,-1,-1,1,-1,1,1]
def t14963 := AffineClosure.negative t14909 l14909
def l14963 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t14964 := AffineClosure.positive t14963 l14963
def l14964 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,-1,-1]
def t14965 := AffineClosure.positive t14964 l14964
def l14965 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,1,-1,1,-1,-1]
def t14966 := AffineClosure.positive t14965 l14965
def l14966 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t14967 := AffineClosure.positive t14966 l14966
def l14967 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,-1,-1]
def t14968 := AffineClosure.positive t14967 l14967
def l14968 : Linear 13 := ![-1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t14969 := AffineClosure.positive t14968 l14968
def t14970 := AffineClosure.negative t14968 l14968
def t14971 := AffineClosure.negative t14967 l14967
def l14971 : Linear 13 := ![-1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t14972 := AffineClosure.positive t14971 l14971
def t14973 := AffineClosure.negative t14971 l14971
def t14974 := AffineClosure.negative t14966 l14966
def l14974 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t14975 := AffineClosure.positive t14974 l14974
def l14975 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t14976 := AffineClosure.positive t14975 l14975
def l14976 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t14977 := AffineClosure.positive t14976 l14976
def t14978 := AffineClosure.negative t14976 l14976
def t14979 := AffineClosure.negative t14975 l14975
def l14979 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t14980 := AffineClosure.positive t14979 l14979
def l14980 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t14981 := AffineClosure.positive t14980 l14980
def t14982 := AffineClosure.negative t14980 l14980
def t14983 := AffineClosure.negative t14979 l14979
def t14984 := AffineClosure.negative t14974 l14974
def t14985 := AffineClosure.negative t14965 l14965
def l14985 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t14986 := AffineClosure.positive t14985 l14985
def t14987 := AffineClosure.negative t14985 l14985
def t14988 := AffineClosure.negative t14964 l14964
def l14988 : Linear 13 := ![-1,-1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t14989 := AffineClosure.positive t14988 l14988
def l14989 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t14990 := AffineClosure.positive t14989 l14989
def l14990 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t14991 := AffineClosure.positive t14990 l14990
def l14991 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t14992 := AffineClosure.positive t14991 l14991
def l14992 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t14993 := AffineClosure.positive t14992 l14992
def t14994 := AffineClosure.negative t14992 l14992
def t14995 := AffineClosure.negative t14991 l14991
def l14995 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,1,1]
def t14996 := AffineClosure.positive t14995 l14995
def l14996 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t14997 := AffineClosure.positive t14996 l14996
def t14998 := AffineClosure.negative t14996 l14996
def t14999 := AffineClosure.negative t14995 l14995
def t15000 := AffineClosure.negative t14990 l14990
def t15001 := AffineClosure.negative t14989 l14989
def t15002 := AffineClosure.negative t14988 l14988
def l15002 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t15003 := AffineClosure.positive t15002 l15002
def l15003 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t15004 := AffineClosure.positive t15003 l15003
def t15005 := AffineClosure.negative t15003 l15003
def l15005 : Linear 13 := ![-1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t15006 := AffineClosure.positive t15005 l15005
def l15006 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t15007 := AffineClosure.positive t15006 l15006
def t15008 := AffineClosure.negative t15006 l15006
def t15009 := AffineClosure.negative t15005 l15005
def l15009 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,1,-1,-1,-1,1]
def t15010 := AffineClosure.positive t15009 l15009
def t15011 := AffineClosure.negative t15009 l15009
def l15011 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,1,-1,1,1,-1]
def t15012 := AffineClosure.positive t15011 l15011
def l15012 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t15013 := AffineClosure.positive t15012 l15012
def t15014 := AffineClosure.negative t15012 l15012
def l15014 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t15015 := AffineClosure.positive t15014 l15014
def t15016 := AffineClosure.negative t15014 l15014
def t15017 := AffineClosure.negative t15011 l15011
def t15018 := AffineClosure.negative t15002 l15002
def t15019 := AffineClosure.negative t14963 l14963
def l15019 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t15020 := AffineClosure.positive t15019 l15019
def l15020 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t15021 := AffineClosure.positive t15020 l15020
def l15021 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,1,-1,1,-1,-1]
def t15022 := AffineClosure.positive t15021 l15021
def l15022 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t15023 := AffineClosure.positive t15022 l15022
def l15023 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t15024 := AffineClosure.positive t15023 l15023
def l15024 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,-1]
def t15025 := AffineClosure.positive t15024 l15024
def l15025 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t15026 := AffineClosure.positive t15025 l15025
def t15027 := AffineClosure.negative t15025 l15025
def t15028 := AffineClosure.negative t15024 l15024
def l15028 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t15029 := AffineClosure.positive t15028 l15028
def l15029 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t15030 := AffineClosure.positive t15029 l15029
def t15031 := AffineClosure.negative t15029 l15029
def t15032 := AffineClosure.negative t15028 l15028
def l15032 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t15033 := AffineClosure.positive t15032 l15032
def t15034 := AffineClosure.negative t15032 l15032
def t15035 := AffineClosure.negative t15023 l15023
def l15035 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t15036 := AffineClosure.positive t15035 l15035
def t15037 := AffineClosure.negative t15035 l15035
def t15038 := AffineClosure.negative t15022 l15022
def t15039 := AffineClosure.negative t15021 l15021
def t15040 := AffineClosure.negative t15020 l15020
def t15041 := AffineClosure.negative t15019 l15019
def l15041 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t15042 := AffineClosure.positive t15041 l15041
def l15042 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t15043 := AffineClosure.positive t15042 l15042
def t15044 := AffineClosure.negative t15042 l15042
def t15045 := AffineClosure.negative t15041 l15041
end W113Vega13.C00

namespace W113Vega13.C00.N14969
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14969
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14969.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xdb115404929d681165aec,0x110100201100,[.raw 2 0x35dff5f 24 0x13b022204012a01290128012701261421141a461901af11]⟩,⟨2,0x484f614b725148669ede8,0x120101010001,[.raw 2 0x37dddfd 29 0x13402143a05370f31142e052b01273c231422081a0218021628093219]⟩,⟨2,0x1c564fc623b8b4680b802,0x120100101100,[.raw 2 0x37df75f 19 0x13b02220405370532021902180216040d0a0d]⟩,⟨2,0x3d40f850a9ad3aa56b12c,0x10210001110,[.raw 2 0x3df7f57 25 0x13a020a340a310a2c05250a220219021804130a12020e2315]⟩,⟨2,0xdb0a5be509292f2198888,0x120101001100,[.raw 2 0x37ddf5f 30 0x13b020f3a0f371e340f2e0182220420061d021a14190c181616180d5519]⟩,⟨2,0x5ac01d42b8a3815dc6d1c,0x110101001200,[.raw 2 0x35ddf7f 26 0x13b0205384631462c02291422341a041902180213040d019115]⟩,⟨2,0x64a7cca6c8ca87c016fca,0x20110001110,[.raw 2 0x3fd7f57 30 0x13a0246345531232e142501fa230a220e1d0219061814120e11040d7819]⟩,⟨2,0x158305ac8170bdcd99170,0x1021010000111,[.raw 2 0x1f77fd5 27 0x131020a3b053a0532052f052e0a231422021d0419021802120a17]⟩,⟨2,0x4369baba61a465a2e493c,0x10010201110,[.raw 2 0x3df7f57 27 0x13a0223040a340a310a2c05250a220219021804130a12020e2315]⟩,⟨2,0x3a1ce8d5130b25dcfc0a,0x1021010101110,[.raw 2 0x1f77757 29 0x143a05370f31142e052b01273c231422081a0218021628093219013402]⟩,⟨2,0x1c1167b2f69e0a10d0b0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1b235141ef29dac811232,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14969.length) := [(0x7b06ba305012e2f29dae,3,40),(0xe743d17d35e352f37a2f4,11,26),(0x1b68e6daf58ec2ff75634,11,33),(0x191fae07382d80b77f04,13,18),(0x224bfae250237abc23c08,13,24),(0x6acbcecd5f5107c3e1fc,13,56),(0x156db6aea83768a365fde6,13,57),(0x4a182b80bd7fa87b466bc,14,18),(0x3409f919707fab7903880,14,29),(0x1011c0a4fcb70a232d6e38,14,49),(0x4706370669712a06580c6,14,57),(0x87f89752c0f8b4713cb3c,15,26),(0x245b7887f0f4decd3144,15,46),(0x6f27d45c8a9fe9ea42ccc,15,59),(0xe8afd032d2ebf8546e8,16,29),(0x47f5e1fc04f35ff07b4b2,16,47),(0x16c6e690d5b1ef92e526e,16,54),(0x18743bbc71b9bf0bcbb36,16,59),(0x20c5fb10f6c0e7f3c6c20,17,18),(0x2f636c7bfe861a48ff7b4,17,19),(0x28fcb98b1995c4749c638,17,24),(0x5cf1b7a167a25e9a833d8,18,26),(0x6a8bcd448047ba07e0d2,18,38),(0xb110e4ef266ed07aabf2,18,40),(0x4c015fd0c4a41ee1737da,18,49),(0x1110760c6322f62922274,19,24),(0xa90b2afd018859c6875ec,19,44),(0x3ae4bda4d5694520bb0,19,46),(0x138489d156789ca6db3d0,20,24),(0x217c229dca7fb528376c4,22,24),(0x20326f5dfbf5069fd43404,22,34),(0xea99a0e897700bf5949b4,22,57),(0x97b2fee424af32b841af4,24,26),(0x235096984a1f57bbca34,24,33),(0xaec094b00ee97cce57b0,24,41),(0xb5238f24cc2dc0079f30,24,46),(0x102b6bfef11a467a1b0a2c,25,25),(0x1bedd93fe739b708a3c98,25,29),(0x15377d006494425e03c1aa,25,53),(0x41769ca3a193a3b1134fc,25,55),(0x1887617e1716881c3bc44,26,26),(0xa6972274d59a638539fc,26,29),(0x9b23775067d3876b67fac,26,34),(0x18ce37b86a1f139dfe8de4,26,49),(0x1491a30ff4ed3efc7d28d4,26,52),(0xf484503d60af663c45ac4,26,57),(0x744619872897997c1b11c,28,34),(0x5124d8120ed32596136ac,29,56),(0x134b1aa5148a53e1e22ce0,31,34),(0x15a54ba59a9e6b893f1874,32,57),(0x27efececbf098ca5ed6c50,33,34),(0x16fe4c862469a1832019fe,33,49),(0x188ba0b9288d9ee7846c5c,33,52),(0x881ca7dd0740f683e6ce4,33,57),(0x448e822966f623fc6f706,34,38),(0x339041fa5418239b3fe3c,34,42),(0x213b3e1eaa143c3de6fa,35,40),(0x212b98f770a86da36b9fc,38,52),(0x55ba87cb2e546e91d139,38,56),(0x1d9100c23788730c3f538,38,57),(0x3efe33da150dca21bc17,38,58),(0x359f7d8976759f9eaaa81,38,59),(0x109fee7ea4e5bc34b5cf,39,47),(0x22a595476e714cd02a5d4,39,49),(0x17a85dace592f03da6ac,39,53),(0xd80b3b6fc6471d21ed91,39,56),(0x2076bbfe79d482fbd98,40,40),(0x183e6754926626c3d2fdd,40,49),(0x83f2eaa94d855e538509,40,50),(0x13a0af6750e595546ce6d,40,59),(0x347ba387e81a98695ab6,41,46),(0x2bcd72f785e01e548af1b,41,59),(0xfbded3cf14e5f35e869f,42,46),(0x50548c253d1200c26b77,42,59),(0x8f1374938e2589de8ea46,44,46),(0xe729aa8ae4f703f8616a6,46,52),(0x1d36ede6726b381addd53,46,53),(0x1254d0acba24f4005ef6d4,47,57),(0x21eeefa8c718d41f070a9,53,55),(0x4b1f6b516837c11c997ab,55,55)]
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
theorem conclusion : AffineWireTree.Solves t14969 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14969

namespace W113Vega13.C00.N14970
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14970
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14970.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x5c34b,0x110101000120,[.raw 2 0x35ddfdf 8 0x13602013b020304]⟩,⟨2,17083,0x10101000120,[.raw 2 0x3dddfdf 10 0x13702013b020b020306]⟩,⟨2,0x2df29,0x120101010001,[.raw 2 0x37dddfd 29 0x13402053b143a05370f31142e01273c230a22061a0218041628093219]⟩,⟨2,64077,0x121101010001,[.raw 2 0x375ddfd 12 0x134020904013a0223020c06]⟩,⟨2,23434,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1f508,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012c020304]⟩,⟨2,21243,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x20aa5,0x10210001110,[.raw 2 0x3df7f57 19 0x13a02053b05340a310a2c052502130812190f]⟩,⟨2,46226,0x1020010101110,[.raw 2 0x1ff7757 12 0x13a0223020c060134020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14970.length) := [(4015,0,0),(9662,0,1),(9620,0,2),(8508,0,3),(9983,0,4),(9040,0,5),(8855,0,6),(9052,0,7),(10506,0,8),(9562,0,9),(8844,0,10),(9358,0,11),(9497,0,12),(4504,1,1),(9380,1,2),(9672,1,3),(9569,1,4),(9245,1,5),(9240,1,6),(9764,1,7),(9186,1,8),(9135,1,9),(9478,1,10),(9372,1,11),(9213,1,12),(4696,2,2),(9574,2,3),(9425,2,4),(9095,2,5),(8996,2,6),(9584,2,7),(9428,2,8),(9359,2,9),(9522,2,10),(0x374cde,2,11),(9291,2,12),(0x19c990,2,57),(4312,3,3),(9321,3,4),(9284,3,5),(9105,3,6),(8906,3,7),(10326,3,8),(9582,3,9),(9022,3,10),(9344,3,11),(9507,3,12),(0x1e161,3,40),(0x7c942,3,59),(3993,4,4),(9919,4,5),(9794,4,6),(8773,4,7),(9441,4,8),(9569,4,9),(9589,4,10),(9367,4,11),(9512,4,12),(4702,5,5),(9837,5,6),(9455,5,7),(8750,5,8),(9258,5,9),(9195,5,10),(9389,5,11),(9326,5,12),(5208,6,6),(9134,6,7),(8452,6,8),(9248,6,9),(8994,6,10),(9353,6,11),(9445,6,12),(4413,7,7),(10196,7,8),(9671,7,9),(9252,7,10),(9359,7,11),(9571,7,12),(4617,8,8),(9199,8,9),(10008,8,10),(9366,8,11),(9059,8,12),(4607,9,9),(9427,9,10),(9347,9,11),(9261,9,12),(0x1151cf,9,18),(0x69ec7,9,43),(0xc0cb7,9,56),(4577,10,10),(9358,10,11),(9399,10,12),(4672,11,11),(9358,11,12),(75462,11,14),(0x71ca4,11,21),(0x2a282,11,26),(0x322fa,11,27),(23076,11,29),(0x2ca07,11,33),(0x498de,11,56),(4647,12,12),(0x14f4cf,12,34),(0x4251e,16,47),(0x32932,17,57),(0x7a21b,18,34),(0x1c6835,18,46),(5868,18,47),(0x4296a,18,49),(0xc0ca0,18,53),(0x80aa8,18,55),(56593,19,53),(0x48c79,23,47),(0xac297,24,52),(45548,24,57),(0x2a01f,25,47),(0x2e5a6,26,52),(0x202b9,28,52),(0x7cd1a,29,47),(0x3ea7c,29,52),(0x664df,34,36),(29454,34,46),(0x26f118,34,48),(0x195161,34,51),(0x32397b,34,53),(0xc746d,34,54),(0x4aaab1,35,36),(23678,35,40),(0xa9816,35,52),(0x1b940e,35,59),(0x143d55,36,46),(0xfb098,36,47),(74012,36,53),(26117,36,55),(5240,40,47),(0x114ede,43,47),(0x2a315,43,49),(0x9454e,43,53),(0x1fe64,44,46),(0xb45c8,44,52),(0x9f58a,44,57),(0x1d06b7,46,47),(0x180a78,46,56),(0x10835f,46,58),(0x152742,47,50),(0x43c03,47,57),(0x12ceaa,47,58),(64107,47,59),(0xee6a6,49,56),(0x3aa56,49,57),(0x6bde7,49,59),(0x47f9c,50,52),(0xc39a0,50,59),(0x7c541,51,58),(0x3cf1e,51,59),(0x9d1de,52,52),(0x142f57,53,55),(57895,53,56),(0x51088,53,57),(0x148d05,53,58),(0x6c130,55,57),(75565,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(34345,![0,0,4,0,4,-2,-2,0,-1,-3,-2,0,1]),(70,![40,-22,-2,27,-9,3,3,22,-25,-14,16,0,-9]),(50103,![1,0,-2,-1,3,-1,-1,1,0,1,0,0,-4]),(354,![11,9,4,-6,-40,15,8,-20,12,8,4,0,6]),(2179,![40,9,-11,33,-8,-4,1,11,-35,4,20,0,-2]),(41565,![1,-2,-1,-2,-1,-1,2,3,0,4,-1,0,0]),(0x41527,![2,1,-2,-1,1,-4,3,-3,2,0,1,0,-1]),(939,![13,4,12,9,-5,-20,-40,11,32,3,11,0,-4])]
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
theorem conclusion : AffineWireTree.Solves t14970 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14970

namespace W113Vega13.C00.N14972
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14972
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14972.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x130cc8ac76c4465344c0,0x110101000200,[.raw 2 0x35ddfff 20 0x13b02012a012901280127012614215a1a01af0f]⟩,⟨2,0x115f093d955bd4661f1c,0x110102000100,[.raw 2 0x35dffdf 15 0x13b02193301280a1a0c190a031e0b]⟩,⟨2,0x4c094474d652a3c1c0f2,0x110102001100,[.raw 2 0x35dff5f 24 0x13b020304012a01290128012701261421141a461901af11]⟩,⟨2,0x202641a9b17f28358cfe,0x10110201100,[.raw 2 0x3dd7f5f 12 0x1350222020306013a020104]⟩,⟨2,0xa0682c3fbfe682875198,0x120101000100,[.raw 2 0x37ddfdf 27 0x13b0205390532052e052b0a230a22021d021a0219021802160a17]⟩,⟨2,0x27e61960ca596ff9bfe4,0x110100201100,[.raw 2 0x35dff5f 26 0x13b0222020306012a01290128012701261421141a461901af11]⟩,⟨2,0xc710fdc48946ea0ec54,0x120100101100,[.raw 2 0x37df75f 21 0x13b022202030605370532021902180216040d0a0d]⟩,⟨2,0x2a01c927d8f2d7e7083c,0x120101001100,[.raw 2 0x37ddf5f 21 0x13b020304053705321422021902180216040d0a0f]⟩,⟨2,0x204c90a1943297486f50,0x210110001110,[.raw 2 0x3dd7f57 6 0x13902013a02]⟩,⟨2,0xb84ac68920ca3ab3178,0x110210001110,[.raw 2 0x35f7f57 23 0x13902053a0a37053405310a2202190218021704120f13]⟩,⟨2,0x11c44aa3875aa603d350,0x10110201110,[.raw 2 0x3dd7f57 25 0xa390a37053505321e22021e04190218021614031415013a02]⟩,⟨2,0x516eb9118775aaaebb54,0x110100200100,[.raw 2 0x35dffdf 17 0x13b022204193301280a1a0c190a031e0b]⟩,⟨2,0xce9f3a237c229a24db0,0x1021010000111,[.raw 2 0x1f77fd5 25 0x131020f3b05390532052e0a231422021d061902181e030a15]⟩,⟨2,0x1e541c5cfbced7508894,0x110110001210,[.raw 2 0x35d7f77 21 0x13902053b143a0a3705350532061a021802160f11]⟩,⟨2,0x21f460e06d8889e5cd70,0x1021010001111,[.raw 2 0x1f77f55 27 0x1310203040f3b05390532052e0a231422021d061902180a030a15]⟩,⟨2,0x10339a37ebfeee9467ec,0x10110000112,[.raw 2 0x3dd7fd7 8 0x13802013a020304]⟩,⟨2,0x2a74c686c4a8de50f28e,0x10110001112,[.raw 2 0x3dd7f57 8 0x138020304013a02]⟩,⟨2,0xbd9c943aee5e090e8ce,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012c020304]⟩,⟨2,0x1c9dcb51235cca9d0fa,0x1120101011000,[.raw 2 0x17ddd7f 10 0x12e0201380223020906]⟩,⟨2,0x9a4b0e1183f7c00e10,0x1001102111001,[.raw 2 0x1f5f57d 17 0x537053202190218021604120a0d012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14972.length) := [(0x16cf94538d57b3d7bf52,3,38),(0x43996a1232246755ce6,3,39),(0x68491b1d9965d1815672,3,40),(0xbf9006f72ff1da70aae,3,42),(0xe333b5e0bf068da7c14,13,57),(0x246f92e81a8b412a3820,14,29),(0x10a7983049db26f70b25c,14,49),(0xb9082696ce1f4bc82a0a,14,57),(0x1e2ca63e9a7383c1233c,15,26),(0x3def5e1972c9e5826006,15,49),(0x30377465793d6c04650,15,52),(0x84045065a055c4072558,16,26),(0xca93d0e562188a4b4b4,17,24),(0x2b1c9821aaf358e8aefc,17,49),(0x4df2ff2a7b35fc4ac140,18,18),(0x18b73a50ec4ab1e91f04,18,24),(0xb7e76959ef19f4f87ac2,18,49),(0x5377a19af5b292dbccce,18,58),(0x10b798e47c24677007c2,19,59),(0x201b24461fc00c703e6,20,52),(0xe089092546af5966458,21,29),(0xa6564f01249fbad79b2a,21,57),(0x430cc244e354ee3dd8e4,22,24),(0x150962dd4f5f2eb76ac,22,26),(0xe902cb49b807df3b9c,22,40),(0xc6419f788c94cb695b56,22,56),(0x311e9fee6fd7700c3466,23,43),(0xb3270d2c2792304dc6ca,23,55),(0x2da78905517b86786570,24,24),(0xb0f75d0b051af6457c8,24,29),(0x4241fe3f69fb9e02d0e4,24,33),(0x28d4c1cebfa172538fc,24,38),(0x19ae1189d83fccb086a4,24,46),(0xe12a7ad40143b7332802,24,49),(0xd9e37f40dc1a3fe99cd4,25,25),(0x34cb19c5c242d09a3b4,25,39),(0x91612a294f5d294dcba,25,40),(0x7a8b13ab77f9c83cb410,26,29),(0x5302a9525db465adfa20,26,34),(0x76e2f38531cd0ecf71ca,26,57),(0x209a66527e47067e408e,27,46),(0x28c7507b32ebbf66152c,28,34),(0x64cca42e43d168a3e176,28,56),(0x109e48be56ee68b95560,29,29),(0x1f92b3a8687b9b7fe968,29,33),(0x359c381d4af40cd5a3e,29,41),(0x547367d971147167dc8,29,42),(0x254234439280b5f4fa68,32,34),(0x58faf62029ffb4cda1e8,32,52),(0xc9b8cdd63e6a2052374,32,56),(0x9e559c9040b6692659ae,32,57),(0x310671f7b5a1ca5acb29c,33,34),(0x120c33e56e50a952f0b1c,33,46),(0x69365d6587eb66d4bdea,33,49),(0x9c1286ae8f38acca416e,33,56),(0x9a39342a6721c3d86d22,33,57),(0x9a104e1f270573e18dba,33,59),(0x576b1632140dac087310,34,38),(0x61f8294c3a248cf5c926,34,42),(0xb66ca20fb9d3da232ed,38,46),(0x13cd057b2eac7423f3ba,38,50),(0x19778fc6c9f9dd161277,38,57),(0x5fbbf544945ddf717dd,39,43),(0x1d6b255fc2b690d65a03,39,59),(0x3ef38efc2ddbcd20113,40,43),(0x4eca51d9648e8ca8511,40,50),(0x7674b7eb85dbba4e688,40,53),(0x155046b870397377f7f,40,56),(0x24d25093c394b1230601,41,59),(0x1aab4a543fc1c1549378,42,46),(0x6646592d8bfda7d2c21,42,49),(0x24bc62f88ff5cfac58af,46,53)]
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
theorem conclusion : AffineWireTree.Solves t14972 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14972

namespace W113Vega13.C00.N14973
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14973
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14973.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x4814f,0x110101000120,[.raw 2 0x35ddfdf 6 0x13602013b02]⟩,⟨2,53396,0x110102000110,[.raw 2 0x35dffd7 12 0x13602013b013a0135020308]⟩,⟨2,0x20a96,0x120101010001,[.raw 2 0x37dddfd 31 0x13402143b143919372331142e052b0127642314220a18021628092803461b]⟩,⟨2,0x2176f,0x110102001110,[.raw 2 0x35dff57 10 0x13302013b013a013506]⟩,⟨2,0x24824,0x10110201100,[.raw 2 0x3dd7f5f 12 0x1350222020306013a020104]⟩,⟨2,35825,0x1021010101110,[.raw 2 0x1f77757 31 0x143b143919372331142e052b0127642314220a18021628092803461b013402]⟩,⟨2,25104,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013102]⟩,⟨2,20901,0x1001102111001,[.raw 2 0x1f5f57d 17 0x537053202190218021604120a0d012f02]⟩,⟨2,0x2468e,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14973.length) := [(10683,0,0),(21355,0,1),(20522,0,2),(20794,0,3),(20658,0,4),(20482,0,5),(20488,0,6),(20474,0,7),(19457,0,8),(19900,0,9),(21051,0,10),(20446,0,11),(19931,0,12),(0x696ed,0,49),(9958,1,1),(19576,1,2),(21134,1,3),(21202,1,4),(20758,1,5),(20785,1,6),(20754,1,7),(20077,1,8),(20329,1,9),(21020,1,10),(20803,1,11),(20643,1,12),(10376,2,2),(20243,2,3),(21747,2,4),(20359,2,5),(20396,2,6),(20394,2,7),(21210,2,8),(20442,2,9),(20036,2,10),(20814,2,11),(21238,2,12),(0x4091cf,2,57),(11066,3,3),(20556,3,4),(20752,3,5),(20750,3,6),(20581,3,7),(19271,3,8),(20060,3,9),(20788,3,10),(20452,3,11),(20575,3,12),(0x3f9584,3,34),(0x2228aa,3,43),(0x21a470,3,46),(0xa4b41,3,49),(0x24e5df,3,52),(0x188d10,3,56),(0xe6ea0,3,57),(10716,4,4),(20125,4,5),(20103,4,6),(20101,4,7),(20143,4,8),(19730,4,9),(20048,4,10),(20428,4,11),(20725,4,12),(10318,5,5),(20643,5,6),(20592,5,7),(20315,5,8),(20618,5,9),(20677,5,10),(20491,5,11),(20395,5,12),(10299,6,6),(20601,6,7),(20317,6,8),(20636,6,9),(20678,6,10),(20459,6,11),(20399,6,12),(10290,7,7),(20370,7,8),(20656,7,9),(20658,7,10),(20434,7,11),(20308,7,12),(10998,8,8),(21171,8,9),(19835,8,10),(20483,8,11),(20762,8,12),(10560,9,9),(20469,9,10),(20474,9,11),(20449,9,12),(0x75d3d,9,18),(0x229fa0,9,36),(0xb6640,9,43),(0x9b09b,9,56),(0x27caa,9,57),(0x9616c,9,58),(10560,10,10),(20443,10,11),(19953,10,12),(10238,11,11),(20459,11,12),(0x23c0db,11,54),(0x4ebed,11,57),(10464,12,12),(40603,17,34),(0x490fb,17,57),(0x1d6e1,18,24),(0x97b80,18,46),(0x8bd25,18,47),(0x20a73,18,52),(0x1b6f1,18,55),(23738,19,58),(0xbf743,22,34),(0xaa20d,24,34),(0x1ca3a,24,47),(0x5612f,24,52),(40247,24,55),(0x3f35d,24,58),(0x8fab5,25,47),(94848,25,52),(0x6e619,25,58),(0x5f0a3,26,34),(0x36310,26,52),(0x5b479,26,58),(0x93696,31,34),(94322,31,46),(0x6cf93,32,57),(0x365c2,34,36),(0x1e8cf3,34,44),(0x11a1c8,34,48),(0x23b4ca,34,53),(0xacaed,34,55),(0x1105fa,35,36),(12724,35,40),(0xa4cd0,35,46),(0xddefe,35,57),(0x1be5b,36,46),(0x5fd73,36,52),(0x5260b,36,55),(16010,39,58),(1907,40,40),(19886,40,47),(18427,40,49),(39745,42,58),(0x7b355,43,53),(0x17c60a,44,46),(0x1d6d7,44,52),(52859,44,55),(0x23bc2,46,50),(35729,46,53),(0x1562be,46,56),(0x162783,47,52),(0x11e55a,47,57),(0x1a9a22,47,59),(0x5d4e8,49,49),(0x59707,49,56),(0x1c5f03,49,57),(0x44dc0,51,57),(0xdb3ab,52,52),(0x26743,53,53),(0x20ade2,53,55),(0x171832,53,57),(0x61662,54,54),(0x79f1f,55,58),(0x121c0b,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(455,![8,14,35,3,40,-12,-12,-15,-13,-28,-17,0,10]),(787,![27,16,-21,32,0,7,7,5,-40,-14,22,0,-12]),(34761,![4,3,3,1,-4,-1,-1,-3,0,4,0,0,3]),(3050,![25,7,1,-40,0,-7,-7,-2,2,-4,14,0,-25])]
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
theorem conclusion : AffineWireTree.Solves t14973 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14973

namespace W113Vega13.C00.N14977
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14977
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14977.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xe40b764f2f9f71cc,0x110101020001,[.raw 2 0x35ddffd 10 0x13402013c0203020106]⟩,⟨2,0xa2685c053a46a0b0,0x10102000110,[.raw 2 0x3ddffd7 12 0x137020139020b0207020308]⟩,⟨2,0x1123652e843964ed0,0x110101000210,[.raw 2 0x35ddff7 10 0x13602013c0203020006]⟩,⟨2,0xda02ff48d980efda,0x120101010001,[.raw 2 0x37dddfd 25 0x13402193c143b0537052b01271e231422081d04143c032815]⟩,⟨2,0xa7a713396da2fd2,0x120101011001,[.raw 2 0x37ddd7d 25 0x13202193c0a3b0f37052b01270a232822041d0416040d2815]⟩,⟨2,0x3c95cee01bb49f52,0x10110200110,[.raw 2 0x3dd7fd7 31 0xa380f370f350a2f4622021e041d061904180410140328170139020b020306]⟩,⟨2,0x90214bd8ff4a5c8a,0x10110201110,[.raw 2 0x3dd7f57 29 0xa380f370f350a2f4622021e041d061904180410640328170139020b04]⟩,⟨2,0x103ba9f801a2f9f4,0x110101000211,[.raw 2 0x35ddff5 17 0x139013801360130020b020b013c020304]⟩,⟨2,0x1fdd132d96e207a6,0x110101020011,[.raw 2 0x35ddff5 10 0x134020104013c020304]⟩,⟨2,0x236ec05148adf2be,0x10110200100,[.raw 2 0x3dd7fdf 14 0x1350222040139020b0203020108]⟩,⟨2,0xee0292e6577b9e4,0x110110200100,[.raw 2 0x35d7fdf 14 0x1350222020b0601390203020106]⟩,⟨2,0x675bcfffbbc8ad5e,0x1021010101110,[.raw 2 0x1f77757 25 0x193c143b0537052b01271e231422081d04143c032815013402]⟩,⟨2,0x24c772c2e36b1c64,0x1001010120110,[.raw 2 0x1f777d7 8 0x13c020104013202]⟩,⟨2,0x463576ad0ab7e98,0x1001010111201,[.raw 2 0x1f7757d 10 0x13c0203020006013602]⟩,⟨2,0x26942b11f0ce02a6,0x1101012111001,[.raw 2 0x177757d 12 0x139020b0207020308013702]⟩,⟨2,0x13f48f9ebb9b40c2,0x1001102111001,[.raw 2 0x1f5f57d 19 0x53905370532021a0217021404120f0f012f02]⟩,⟨2,0x3a558b4b4dcce28,0x1001101210001,[.raw 2 0x1f5ddfd 38 0xdd63905d53805d537082a2528782102f2182817281402f21301fa12148f17012f0222020306]⟩,⟨2,0xad2c9b59219644ca,0x1010010001211,[.raw 2 0x1df7f75 8 0x13b02012c020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14977.length) := [(0x4f189c423e489584a,1,47),(0x10ee7736690c78b76,3,40),(0x158482f16c10b91e,3,41),(0x4cb9d7b1412b887a,3,42),(0x371972cfee61d2860,9,25),(0x4b60e98466329918,9,29),(0xa2957b4876906984,9,39),(0x33e3bad7e181f0c,9,56),(0x120d458f47698a008,11,19),(0x17440722ffcd888e0,11,21),(0xed550a2da3e4e788,11,22),(0x76ff205cfa0d734c4,11,26),(0xde5097b3a6e87bc0,11,32),(0xc2ea728481179fdc,11,38),(0x26dc9711fa383708,11,39),(0x20f5a13fec4afbf8,11,41),(0x2c742ea745dd0ac0,14,34),(0xc5c5d98ab194ee30,16,47),(0x1cdbd23537af35fc,17,29),(0x1f7371d36a055336c,18,34),(0xdd1a8087610641fc,18,43),(0x3143264ab9e0c8828,18,46),(0x10b0bbd25e0eca024,19,47),(0x220a98e9495b21c2,19,60),(0xb358b405fdc69bca,23,47),(0xf2906fac78bd3954,24,24),(0x222910d4f89c3a67c,24,54),(0x196cf3c9279f8c2ee,24,55),(0x290ed4d4714420058,25,47),(0x18c1751c006f1b79e,25,57),(0x1987d583942c248dc,27,34),(0x2244029f2ae00f4c,28,34),(0x33142e7732ef2c44,29,29),(0xda7a2c73fdf1f91c,29,46),(0x1654113022934d3f8,29,47),(0x31a4dfc482160cfae,29,52),(0x253fbcbd09f87cd54,29,53),(0xc4664f55fd2b505c,29,60),(0x4375aeac8c2557f6a,31,46),(0x28aafcc5b01643a92,31,47),(0x9a0a81ac6f181702,31,59),(0x19612748b6fc03dc,34,38),(0x286b38dfc79b169e,34,39),(0xd77b132ed57c742c,34,40),(0x15cd99033587d812ce,34,51),(0xa82b676e2549f74be,34,53),(0x178eb955cbc6f3868e,35,56),(0x1097451a6f98db57e,36,46),(0x5bfd8c980591d4502,36,57),(0xe8c16bd4c418841a8,36,60),(0x1444528186a81e4,39,39),(0x101e97576ec47dbe,39,43),(0xc28b16f7dc6421f,39,47),(0x13d4407d3fd79b6b,39,49),(0x5760f86253dc44f2,39,53),(0x4f21dd8a3ecdb966,39,57),(0x1cd626366690c713,40,53),(0x98b6a24a2cb1147c,43,43),(0x8bfa6b400af4da2b,44,46),(0x2f6a248454f8b105,46,47),(0x26e852c739ce0ce37,46,53),(0x6e7ca752e09f493d,46,54),(0x984043d2c52662d1,46,55),(0x40eff8a71caf4d7b9,47,51),(0xb3828a1bcde208057,49,56),(0x792fa4b5532492002,50,53),(0x31e232cdd54f91350,50,56),(0x4bb046d5bd84c049,51,52),(0x328505b18aada13ff,51,54),(0x60f4d9b3ec2f6d138,51,55),(0x185d1debd7d2e8b56,51,56),(0x290bd95051b8d802d,53,53),(0xf2821e1495e42a59,53,55),(0x1f6de87708ec109a,53,56)]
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
theorem conclusion : AffineWireTree.Solves t14977 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14977

namespace W113Vega13.C00.N14978
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14978
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14978.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xcca3eb9b9a4,0x110201001011,[.raw 2 0x35fdf75 35 0x13c024b3919381936643402933101962f01c82c012a092901962202ca18281305bc19]⟩,⟨2,0x50f5e15135c,0x10102000110,[.raw 2 0x3ddffd7 12 0x137020139020b0207020308]⟩,⟨2,0x1f3b5805ec4,0x110102000110,[.raw 2 0x35dffd7 10 0x1360201390207020306]⟩,⟨2,0x1da2b629408,0x1020010001111,[.raw 2 0x1ff7f55 27 0x13b02053c053905350a2f052e0a231422041d041802120a090a17]⟩,⟨2,0x211aaf3a65c,0x110102001011,[.raw 2 0x35dff75 27 0x13c0201823919371935692f322c0626281a1e192a18140e01ff15]⟩,⟨2,0x3804289ed50,0x1021010000111,[.raw 2 0x1f77fd5 23 0x131020f3c053905340a2f052e14230a22021d08180a13]⟩,⟨2,0x3dd2e02072a,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13502220203060139020b020106]⟩,⟨2,0x69b93289276,0x110110201100,[.raw 2 0x35d7f5f 14 0x1350222020b0203080139020104]⟩,⟨2,0x1bad6ca93c0,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x347ef392d14,0x1010010001211,[.raw 2 0x1df7f75 8 0x13b02012c020904]⟩,⟨2,0x1a1babe6b78,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14978.length) := [(0x49a4c85fb0e8,0,46),(0x1efbff15490,3,40),(0x5ccf8e70e954,3,46),(0xfe4b755c4d0,3,52),(0x47e2d8d3c2c,3,53),(0x47a1aa9fc1b0,9,24),(0x10523c49978,9,29),(0x30c387b4f48,9,40),(0xde9990925c8,9,46),(0x35342e08c18,11,17),(0xab40fd33c40,11,19),(0x6bc2f4179e,11,39),(0xe2baddd1ca,11,42),(0x3d589516d7c8,11,46),(0xa34952769e6,11,55),(0x17d6ff656c4,13,49),(0x9ede74f3830,15,34),(0x1102c8d75c68,19,57),(0x8278bde4eae,20,34),(0x452ffee359e,21,47),(0x1260cd428bc4,22,34),(0x1acb9fd6b20,22,60),(0x1140d20ae0a,23,47),(0x65647b4f8a8,24,32),(0x37bfdb8952d8,24,34),(0x2b601f1eec2c,24,46),(0x9a00ba455d8,24,49),(0x1503508fbc78,24,52),(0xa1da59651f0,24,53),(0x5a40cfbc9a2,24,54),(0x15c33988367a,24,55),(0x100a92a1cb4,24,57),(0x168f4454b67e,25,47),(0x19ab17abcf30,25,57),(0x2d6401b9a4,25,60),(0x13b8401e378,26,29),(0x142ccacc10ea,26,34),(0x25fd4be64196,26,47),(0xb18d706a0f4,26,52),(0x2d6d80a3938,26,60),(0x89bb55fc144,27,47),(0x10bfdfeae660,27,49),(0x16198dca4650,28,34),(0x730ba607934,28,53),(0x2d5b342adc0,29,29),(0x1dd572714610,29,35),(0xdf22e140a68,29,45),(0x156f168aa3dc,29,50),(0x152a75bfda38,29,60),(0x16027db6518,30,34),(0x49be42dec35e,31,34),(0x2b3b6afb286,31,47),(0x2298c7d38b00,32,34),(0x2686245e9cf2,32,47),(0xc20fba6fb9d1,34,50),(0x289606b09e37,34,56),(0x6f568fbed084,36,57),(0x146134b837c,38,53),(0xaa15cb871a,39,52),(0x2b486e0218f,40,47),(0x8f41375632,41,47),(0x13c44029e128,43,56),(0x837de19cd82,44,54),(0xe1ea6015054,44,55),(0x46cee7ec5f2a,45,46),(0x2abef5383aea,45,60),(0x2cbed32eff04,46,50),(0x5303a0253c7f,47,56),(0x11b4872db3e,49,49),(0x401300a50d90,50,53),(0x2a7de4d671b2,52,60),(0x56ef6d952b9a,54,54),(0x1a101c02f6c0,54,58),(0x53023c79e5d2,56,57),(0x1d1cffb0e800,56,59),(0xef373ccdfec,56,60),(0x21858dc6c602,57,60),(0xb1dddbe4f82,58,58),(0x1a635c62f4ce,59,60),(0xdaf0bae61be,60,60)]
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
theorem conclusion : AffineWireTree.Solves t14978 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14978

namespace W113Vega13.C00.N14981
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14981
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14981.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xfc2345d1349ab6fc3a60ec0,0x1210010001111,[.raw 2 0x1df7f55 6 0x13a02013b02]⟩,⟨2,0x9da4b5dd4a98c02f8b154e4,0x1110010000112,[.raw 2 0x15f7fd7 12 0x13c02013b01390138040308]⟩,⟨2,0x51af760ac5b4c9e5fb15a386,0x110201000011,[.raw 2 0x35fdff5 22 0x13d02012a01290128012701261421141a461801af11]⟩,⟨2,0x19e1fcb02b4e027ccbeae4a,0x10102001110,[.raw 2 0x3ddff57 14 0x137020304013b013a0139020708]⟩,⟨2,0x3352c3eb6e291be69954f9d0,0x120101000011,[.raw 2 0x37ddff5 21 0x13d0205320531052f052e1423021d061802160a11]⟩,⟨2,0xf0c9476b2ffdacb37ee190,0x120101001011,[.raw 2 0x37ddf75 35 0x13d0203040539193705353c346431282f282e01260284234622101d42180a0d01821b]⟩,⟨2,0x132e083cd600f66e8711501e,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13102013b020304]⟩,⟨2,0xa0bf215f36d1ad05b75a980,0x1110010200110,[.raw 2 0x15f7fd7 16 0x12f0222020c06013b01390138040308]⟩,⟨2,0x58997d02f0a8053d88b85a8,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x8f1ebf1743911b9b26056fa,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x5e073e899a4da24154fb7fa,0x102101110000,[.raw 2 0x37dd5ff 8 0x13b020131020304]⟩,⟨2,0x30b8de0f38a9e2b20fcb2a2,0x102101111000,[.raw 2 0x37dd57f 8 0x13b020304013102]⟩,⟨2,0x83ccf52906309dac0ab3430,0x101102110000,[.raw 2 0x375f5ff 29 0x13b020f3a0a390a370535052f052e021f021a02190217021614031419]⟩,⟨2,0x40addbbf91119036d5397ba,0x110110200100,[.raw 2 0x35d7fdf 16 0x13b013a013502220801390203020106]⟩,⟨2,0x140605d821cc3998ac0b4e6,0x1021010001111,[.raw 2 0x1f77f55 32 0x131020304233b1e3705351e3405321e2f232e01280a230182220a200c195f19]⟩,⟨2,0x58a297541c07c48726be7ea,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013d02]⟩,⟨2,0x77ac88b1085a6679573da16,0x1021010111100,[.raw 2 0x1f7755f 21 0x5320531052f052e1423021d061802160a11013d02]⟩,⟨2,0x964f746209e94e9b1da6d4,0x1101102110000,[.raw 2 0x175f5ff 14 0x13b020c0401390138012f040308]⟩,⟨2,0x823470324741e4680d469f6,0x120101110000,[.raw 2 0x37dd5ff 32 0x233b1e3705351e3405321e2f232e01280a230182220a200c195f190131020304]⟩,⟨2,0x5d8add8be9b4fa760f01412,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013102]⟩,⟨2,0x3ce048811f87aac9aed966,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012c020304]⟩,⟨2,0x4cde93f2d0b280e3a79d4ea,0x1011010001211,[.raw 2 0x1d77f75 8 0x131020304012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14981.length) := [(0x3640f2d0363b2539d8149884,3,40),(0x16a16cb5b8071fcf89c1bc9c,13,13),(0xb80cf6e9dc1f0fda8afb98,13,14),(0x1a12a572049714b7ba852c92,13,43),(0x40374ac8a988459616dea43c,14,58),(0x2a3c71f435b3a594e3d4106,15,55),(0x33a2b2b1b9273515395340,17,18),(0x3b01639ccf6b6631310db1ce,17,46),(0x79c2dd0ae20d6b0b9ca5970,18,18),(0xed1cc5fd53ad96ce2bad9bc,19,46),(0x496de88e8824045b262c7c60,20,47),(0xcd1bdc19ced8560808e76fc,22,22),(0x28be98d412815584ca7f08,22,26),(0x226f07f371bb4dee716735e2,22,47),(0x4eff295fb2b4f3483c7805a8,22,56),(0x1d9df543e54d6d8e5d39be0,22,58),(0x1e91139b6f9e84e6f37ee87c,23,46),(0x2edfa873a6dd21f3231e9f7e,23,47),(0x3e0f87822f7161f955c873fc,23,57),(0xd8a4eb89cad4463bb49105a,24,38),(0x3275786dcb5651de2f64da4,24,39),(0x574b64018c7f1a57c0c40c,24,40),(0x459affa7b36c7b85bbd14e26,24,46),(0x24ec01c0ff816e189c95e774,24,53),(0xb046d13112b2d8b0f187cb4,24,57),(0xd969d3948a443ad6a178beb4,26,35),(0x11b43f0688ae6a04f7de51e,26,39),(0x4171162f60cf03048bf886c0,26,46),(0x85a531df431aace668a6b4,26,47),(0xcd93c81449ea16b5eaf6dc8,27,47),(0x19e2a8826d9de873c74a2f62,27,57),(0x1f14be78faf0c4c3721dcbc0,28,29),(0xbc9128b485e29fe15302f68,29,30),(0x2f443d37b91af6efc6238e,29,39),(0xd0239d109ea209d1149d98,29,40),(0x1669da79dc4d7929e901e4e4,31,35),(0x5750e511c660d307d891fe50,31,46),(0x6133f6747f4be31ab321ef4,32,32),(0x94cc03147f681bb3b20d0228,32,34),(0x88aa9abbe23a8d4860c08d2,32,56),(0xd9656565a5c29e6880f501f0,33,35),(0x4dd8aa942e5331112995b832,33,46),(0xeb3e41f772f20cc6a2874112,33,47),(0x21aeeba410af016b7e1782f6,33,60),(0x16935377f70b78658486c200,33,61),(0xfcd8383a31ab6b52e4fe7fa,34,38),(0x9cde3df5042d79f2a910e82,34,40),(0x10b1bd7df4e1b22c7607886,34,41),(0x140316c82ba56888871057e,35,40),(0x18e6506ecfd603eee1eb06bc,35,41),(0x570d1d65ca8adf207c0c680,38,47),(0x173e1b287d37111b41b0350,38,55),(0x7d18cd7e301e2fef93f7d8b,39,47),(0x74e72c5250e180c0b056c26,39,57),(0x37eab0a315561eb171b54af,39,58),(0x4b551d2bf50778f79264733,39,59),(0x154b674c9ef916c8b56dfab,39,60),(0x160415114203393eccfbe9,40,43),(0x46eec2a3f84032904f87618,40,47),(0x788fec3b5d1b4c75efdad18,40,53),(0x1d1d447cb87107e0c7531cc,40,55),(0x30386a5bb3f21fb5cd6e21d,40,56),(0x232d50d406dfae613c5f6ac,41,49),(0x1b23af786a0590459ad8e0f,41,50),(0x7a623e07da27de7b8208501,41,52),(0x3c6dc274243fcdf8b3e8c6,41,53),(0x25e8dc54dc8a52c705b60e2,42,46),(0x84d43bdee6725e8fcb9710e,42,47),(0x18d5dcb16d3a1397b69630fe,53,53),(0x2b9e81750b8112f84617ef0,58,58)]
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
theorem conclusion : AffineWireTree.Solves t14981 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14981

namespace W113Vega13.C00.N14982
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14982
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14982.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x1a25a802e07d55ce99cc82,0x110101020001,[.raw 2 0x35ddffd 8 0x13402013d020104]⟩,⟨2,0x3420acaede974d08052ea6,0x10102001110,[.raw 2 0x3ddff57 14 0x137020304013b013a0139020708]⟩,⟨2,0xfea879a33fe3a1e6ac25e,0x110102000110,[.raw 2 0x35dffd7 10 0x1360201390207020306]⟩,⟨2,0x72945d7ab1b4d86b6589b4,0x110101000210,[.raw 2 0x35ddff7 8 0x13602013d020004]⟩,⟨2,0xbcbcabca743dfc1f1d2d34,0x120101010001,[.raw 2 0x37dddfd 31 0x13402233d0f370a310a2f0a2e0f2b01270a233c22041d0816320314013c1b]⟩,⟨2,0xc55458c11929a9b838dd2,0x120101011001,[.raw 2 0x37ddd7d 25 0x13202193d0f39193714310f2f052b01275a220414080d3c15]⟩,⟨2,0xbd1c923093fa6008b5bce,0x1110010200110,[.raw 2 0x15f7fd7 16 0x12f0222020c06013b01390138040308]⟩,⟨2,0x41db533bf9e145bf7d460,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13102013b020304]⟩,⟨2,0x126b85dd3d9928607d3814,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020304013b02]⟩,⟨2,0x451b5a22a7f4a69a97b7d2,0x1110010000211,[.raw 2 0x15f7ff5 19 0x13c02023d023b01390138013701300403020f]⟩,⟨2,0x62917b3d7bcb60b4e63526,0x110101000211,[.raw 2 0x35ddff5 17 0x13c013b0139013801360230030d013d02]⟩,⟨2,0xac4a57125ea06a83dbedd4,0x110101020011,[.raw 2 0x35ddff5 8 0x134020104013d02]⟩,⟨2,0x1d749866568b36c98e8574,0x1021010100110,[.raw 2 0x1f777d7 25 0x193d0f39193714310f2f052b01275a220414080d3c15013202]⟩,⟨2,0x430587f3e8fd2ef7c67e1c,0x1010012001111,[.raw 2 0x1df7f55 29 0xf3a0a390a370535052f052e021f021a02190217021614031419013b02]⟩,⟨2,0x4abcb493aefbc1c298304a,0x110110200100,[.raw 2 0x35d7fdf 16 0x13b013a013502220801390203020106]⟩,⟨2,0x3547d629482582d19136cc,0x10110200110,[.raw 2 0x3dd7fd7 36 0x53b23383237232f0128018222041e021d0a190c1804101e035019013b013a0139020308]⟩,⟨2,0x15676dce7e146f32f4a7da,0x110110200110,[.raw 2 0x35d7fd7 39 0x2d93b038b3803bd2f642c0429089022281e1e1d321b1e1a141401bc101e0f08a91b0139020304]⟩,⟨2,0x651951041286850f47c2f4,0x101101210000,[.raw 2 0x375ddff 25 0x13b020f3a053705350532052e32242823041a02190e162d15]⟩,⟨2,0x3efde87e4b23600c347fa,0x102101110000,[.raw 2 0x37dd5ff 8 0x13b020131020304]⟩,⟨2,0x4dfc53911e7ae54e5a9898,0x102101111000,[.raw 2 0x37dd57f 8 0x13b020304013102]⟩,⟨2,0x10969350a9baf8244f9258,0x1001010121110,[.raw 2 0x1f77757 8 0x13d020104013402]⟩,⟨2,0x49ba816aee26ff9dc6b7c,0x1001012111001,[.raw 2 0x1f7757d 10 0x1390207020306013602]⟩,⟨2,0x4727959df62d1c593308d4,0x1001010111200,[.raw 2 0x1f7757f 17 0x13d02013c013b0139013801360230030d]⟩,⟨2,0x1be9148aac2798b301410e,0x1001101211001,[.raw 2 0x1f5dd7d 21 0x53905370532021a0217021404120f0f012f022204]⟩,⟨2,0x58532637b89f49a5f0e7e,0x101201110000,[.raw 2 0x377d5ff 27 0x13b020f3a0f380a37052e0a2b0a240a22021a0418041214031917]⟩,⟨2,0xd91f8b8d8e8c130cfc188,0x1101102110000,[.raw 2 0x175f5ff 14 0x13b020c0401390138012f040308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14982.length) := [(0x15f793e6cb484fdaf67faa,3,39),(0x47dcd6b9ef90c0c9fecf94,3,40),(0x54ee7991abb35a18848f30,9,39),(0x805e89e25f8e6ed0142bf2,14,43),(0xae51b348a507ccf3d41ebc,15,60),(0x40228fcf6088057b1dc7b8,16,35),(0x410ed305afdfbdb15c29b2,16,46),(0x19c6846df8cb8ff223d3306,16,52),(0x4bce5c4f96a46452355aea,16,54),(0x8195cc0e395cdfb5c780cc,16,55),(0x23cf4c80099ccdb533ff2a,17,46),(0xc41876a5ef8b68d937abd4,17,59),(0x2878a9ddb8bd98227dfc68,18,25),(0x152e658dc142f7107e2d71a,18,46),(0x263e47274175bf3acba8c9c,19,47),(0xf406e935a5014c93763ea0,19,57),(0xf99d76984e4154313c9d88,20,47),(0x5654f6d4d680d927cbb992,21,58),(0x1f0cd0674a05ffd5fac0d5e,22,56),(0x91d266788e5caa1c2d7522,22,58),(0x124d7f6af676acc3b952a4,23,59),(0x7560fc97f503d602d97024,24,24),(0x1e48d184e727bae7317ed0c,24,46),(0x30909ac0a535a6e5a1da82,24,47),(0x57763bcbb05b2e9e8ea00,25,26),(0x7a7b1cd67f787ba660f934,25,29),(0x77d19bca7c41261955fac6,25,57),(0x7825d0aaf31363bd26dd9c,26,47),(0x11879da0c99d2f877afa6f8,26,60),(0x53c3292798a830a5aa9cb2,27,47),(0xc2013ec1f940a71f4c6d90,28,34),(0x2d01f722de995e84808f10,29,32),(0x27c1109ea4374acb147b6cc,29,35),(0x23cb8361248414b03418a4,29,44),(0x12d1a6039ecb4cc48d2ed1a,29,47),(0x44b68117a3e261b4dedbbf0,29,52),(0x1088869a58cc1c7c71b2fa,29,53),(0x59a54a901434558c56352a,29,55),(0x8b3ace81246846bee9fd5c,31,34),(0x118f3d4cc5e4a02ca4fa154,31,35),(0x3c061503f3aeef3d110c928,31,46),(0x2c3a9f7170f91958418068a,31,47),(0x1c0886967cfc53d1c58262c,32,56),(0x8aea36d16fdb6ed37f2f6e,32,58),(0x2b762f0408cc381377e60c,33,47),(0x8ed56067627e3e1a8c5f36,34,39),(0x5a2cb4397b67ea7f05c2a8,34,40),(0x4cc530ced5a3ab087cb1494,35,56),(0x54e2ae88c237532e5124cbc,36,57),(0x1ed7b264d28db89c8277a48,36,61),(0x2bec5ec9a6c184e23f053d,38,59),(0x2fd7ac5d5a823486ecac,39,39),(0x10fb43232c11210265a13,39,49),(0xd823e7eb38b3302a936a,39,53),(0x39341748b6a392177422f7,39,55),(0x65e7397c0cb357c3d66b8,39,57),(0x3ab986a337baceb33ae6,40,40),(0x1ca38284f9d2a08b37f5ae,40,53),(0x2fcc6d0f8774c7e7027b8ba,43,43),(0x85a4fe2ac05fa263c203a2,43,53),(0x1c37ad52cfa16663b67390c,44,46),(0x8b68a689a120033cedacb3,46,46),(0x2312f5cc7790d6e8d05ab37,46,54),(0x1b37e3034386662adec508b,53,53),(0xa952862a1a6dabfb3568c7,55,56),(0xa8ec22f6f3365ec8eefbbf,60,60)]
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
theorem conclusion : AffineWireTree.Solves t14982 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14982

namespace W113Vega13.C00.N14983
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14983
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14983.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3aef2,0x110102000110,[.raw 2 0x35dffd7 12 0x13602013c013a0139020708]⟩,⟨2,0x2c39d,0x120101010001,[.raw 2 0x37dddfd 31 0x13402283c143a05372331142f142e052b012714233c22081a02180216321b]⟩,⟨2,13765,0x120101011001,[.raw 2 0x37ddd7d 29 0x132020f3c0f390a3728311e2f0f2e01275a22041a02190418020d3219]⟩,⟨2,17631,0x1110010001211,[.raw 2 0x15f7f75 10 0x13a02013c0131012c06]⟩,⟨2,0x1dd43,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13102013c013b013a06]⟩,⟨2,60086,0x1012010001111,[.raw 2 0x1df7f55 10 0x13c013a013106013b02]⟩,⟨2,0x29656,0x21101010001,[.raw 2 0x3f5ddfd 18 0x13c0134013106013c013a012f0222020c0a]⟩,⟨2,32895,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013c020c04]⟩,⟨2,45735,0x10110201110,[.raw 2 0x3dd7f57 29 0x193c053a14380a2f052e0a230a22021a021606101915013b013a013906]⟩,⟨2,0x1c398,0x110110201110,[.raw 2 0x35d7f57 25 0xf3c053a142f3222081f041d021c021a04180a102815013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14983.length) := [(16032,0,0),(32095,0,1),(32139,0,2),(32029,0,3),(32105,0,4),(31852,0,5),(32084,0,6),(32425,0,7),(31905,0,8),(32400,0,9),(31846,0,10),(31799,0,11),(32083,0,12),(15983,1,1),(31798,1,2),(32064,1,3),(31775,1,4),(32215,1,5),(32397,1,6),(32790,1,7),(31561,1,8),(32480,1,9),(31763,1,10),(31616,1,11),(32306,1,12),(0x3b70c,1,52),(0x111001,1,53),(15538,2,2),(32030,2,3),(31334,2,4),(33106,2,5),(32390,2,6),(31996,2,7),(31722,2,8),(31371,2,9),(32332,2,10),(32335,2,11),(32233,2,12),(16011,3,3),(32067,3,4),(32016,3,5),(32014,3,6),(32020,3,7),(32025,3,8),(32044,3,9),(32044,3,10),(32031,3,11),(32029,3,12),(0x4d647d,3,43),(0x32128,3,50),(0x2c7455,3,53),(0x2ed5d,3,60),(15830,4,4),(32655,4,5),(32420,4,6),(32476,4,7),(31662,4,8),(31511,4,9),(32052,4,10),(32004,4,11),(32385,4,12),(15377,5,5),(31850,5,6),(32434,5,7),(32278,5,8),(33030,5,9),(31585,5,10),(31460,5,11),(32014,5,12),(15763,6,6),(31312,6,7),(32339,6,8),(32031,6,9),(32216,6,10),(32427,6,11),(31489,6,12),(15545,7,7),(32040,7,8),(32065,7,9),(32412,7,10),(32841,7,11),(30943,7,12),(16073,8,8),(31395,8,9),(32146,8,10),(32020,8,11),(32509,8,12),(16159,9,9),(32157,9,10),(32353,9,11),(31696,9,12),(15928,10,10),(31635,10,11),(32446,10,12),(15682,11,11),(32691,11,12),(0x2fe4c8,11,46),(0x60f37,11,55),(0x40286,11,57),(15730,12,12),(71310,14,47),(77430,17,58),(22149,18,24),(199,18,29),(0x1b546,19,47),(69756,21,47),(0x8042b,22,58),(0x20a92,24,36),(0x26427,24,43),(75257,24,46),(0x1a230,24,51),(0x83fcd,24,52),(0x278f3,24,53),(0xdc3af,24,54),(0x2664c,24,55),(0x56fb1,24,56),(16381,26,29),(0x617d3,26,59),(62623,29,29),(0x22d39,29,31),(0x92e72,29,47),(0x217e6,29,50),(0x547da,29,52),(0x9a320,29,57),(0x2cd45,30,58),(0x1c64cf,31,34),(0xb372e,31,46),(0xe39a3,31,47),(40386,32,58),(0x789c3,33,58),(0x1905c,34,39),(0x131323,34,53),(0x16a252,34,55),(0xdd873,34,56),(0x2a3ccf,35,56),(0xc327b,35,58),(0x26ac6,36,47),(0x29aacd,36,57),(27499,39,58),(33806,40,60),(49046,42,47),(17046,43,47),(0x1ab2a,43,49),(0xa8207,43,53),(0x10e95b,43,57),(0x22cd2,44,46),(0x2b29e,45,46),(93407,46,53),(0xdd5aa,46,56),(68651,46,59),(86186,47,48),(0x1193f9,47,55),(0x14c600,47,56),(0xd1fe8,47,57),(0x72c2e,47,58),(0x23ce35,49,56),(0x2db22,49,59),(0x16057a,50,56),(0x854f6,50,60),(0x79e64,51,55),(21314,51,58),(0x2e9df,52,56),(0x8618e,53,60),(0x8518a,54,54),(0x908ac,54,55),(0x250cb,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(68932,![1,0,-1,0,4,0,0,2,-1,-3,-1,0,-1]),(626,![10,1,-12,0,40,-3,-2,22,-9,-27,-7,-2,-12]),(538,![0,23,40,0,36,-34,-33,-35,23,18,3,12,-33]),(0x189b1,![1,3,-1,0,0,1,0,2,-3,4,-1,0,-2]),(326,![15,25,-6,0,-2,14,-4,18,-28,40,-9,-3,-19]),(734,![12,13,-26,0,-7,40,-12,-35,-4,-23,20,33,-24])]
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
theorem conclusion : AffineWireTree.Solves t14983 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14983

namespace W113Vega13.C00.N14984
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14984
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14984.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x432b1,0x120101010001,[.raw 2 0x37dddfd 31 0x13402143a05372831142f142e052b01271e233c22081a021802145a03371b]⟩,⟨2,0x3b5a0,0x110102000110,[.raw 2 0x35dffd7 10 0x1360201390207020306]⟩,⟨2,68978,0x1102111000,[.raw 2 0x3f5f57f 10 0x13a020304012d020c04]⟩,⟨2,48005,0x21101010001,[.raw 2 0x3f5ddfd 16 0x13a0132013106012f0222020c020308]⟩,⟨2,14415,0x1110210001111,[.raw 2 0x15f7f55 12 0x138020c020b020308013a02]⟩,⟨2,6442,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013a020c020306]⟩,⟨2,6007,0x110012001111,[.raw 2 0x35f7f55 10 0x12d020304013a020c04]⟩,⟨2,15764,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c04013a020304]⟩,⟨2,68135,0x1110012001111,[.raw 2 0x15f7f55 10 0x12d020c020306013a02]⟩,⟨2,31956,0x10110200100,[.raw 2 0x3dd7fdf 14 0x1350222040139020b0203020108]⟩,⟨2,17062,0x1101210001,[.raw 2 0x3f5ddfd 14 0x13a020004012f0222020c020308]⟩,⟨2,10710,0x1101211001,[.raw 2 0x3f5dd7d 14 0x13a0203020006012f0222020c06]⟩,⟨2,63773,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13102013a020b020306]⟩,⟨2,46661,0x110110200110,[.raw 2 0x35d7fd7 33 0x1e3a1e38502f192c012901d2220a1f0a1d0a1b0a1820100a0b01a0190139020304]⟩,⟨2,83867,0x110110201110,[.raw 2 0x35d7f57 21 0x52f1422021f021e021d021802100a030f11013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14984.length) := [(8771,0,0),(17755,0,1),(16528,0,2),(16384,0,3),(16123,0,4),(16252,0,5),(15487,0,6),(16642,0,7),(15491,0,8),(17061,0,9),(16497,0,10),(16439,0,11),(16805,0,12),(0x26e110,0,46),(8974,1,1),(16671,1,2),(16420,1,3),(16306,1,4),(16203,1,5),(15248,1,6),(16589,1,7),(15474,1,8),(17126,1,9),(16382,1,10),(16334,1,11),(16698,1,12),(0x193c1d,1,52),(0x9e1ae,1,57),(8350,2,2),(16427,2,3),(16955,2,4),(16121,2,5),(16148,2,6),(16312,2,7),(16401,2,8),(16225,2,9),(16109,2,10),(16360,2,11),(16243,2,12),(8201,3,3),(16357,3,4),(16374,3,5),(16380,3,6),(16377,3,7),(16368,3,8),(16368,3,9),(16376,3,10),(16372,3,11),(16398,3,12),(0x68243,3,20),(0x1b778,3,39),(77213,3,40),(34563,3,43),(0x2423f6,3,46),(0x139b6f,3,49),(0x3acae,3,53),(8982,4,4),(15644,4,5),(16537,4,6),(16317,4,7),(16648,4,8),(15546,4,9),(15718,4,10),(16396,4,11),(16172,4,12),(8415,5,5),(16442,5,6),(16207,5,7),(16547,5,8),(16611,5,9),(16729,5,10),(16386,5,11),(16140,5,12),(8583,6,6),(16392,6,7),(16896,6,8),(15894,6,9),(16348,6,10),(16403,6,11),(16415,6,12),(8333,7,7),(15967,7,8),(16531,7,9),(16337,7,10),(16400,7,11),(16975,7,12),(8633,8,8),(15784,8,9),(16342,8,10),(16377,8,11),(15604,8,12),(8552,9,9),(16730,9,10),(16386,9,11),(16692,9,12),(8333,10,10),(16393,10,11),(16350,10,12),(8184,11,11),(16389,11,12),(0x1ba583,11,26),(0x13efad,11,29),(0x14dc08,11,32),(0x819a6,11,33),(0x59e26e,11,34),(0x2bc74d,11,46),(0x4bf36,11,47),(0x4585d2,11,49),(0x1b7f7e,11,54),(0x24eb7,11,55),(8739,12,12),(0x2b1de,14,47),(0x782ab,16,47),(0x83730,18,34),(46101,18,47),(0x30238,19,47),(0x67471,24,34),(6785,24,40),(0x2bd63,24,43),(47947,24,46),(0x54116,24,52),(0x1ae9b,24,53),(0xcd91e,24,54),(19236,24,55),(0x682c9,24,56),(0x49559,26,56),(0x72e39,29,47),(0x28751,29,50),(0x4d30f,29,52),(0x4b436,29,53),(0x65c83,29,57),(0x1ec61,29,58),(0x476d3,31,46),(24858,31,47),(0x22d6e,31,49),(0x15f297,34,36),(81043,34,39),(0x185006,34,51),(0x143a02,34,53),(0x937e5,34,56),(0x7bae5,35,43),(0x47b69d,35,56),(0x86d05,36,52),(18502,39,47),(32396,39,49),(17851,43,47),(0x46b6c,43,57),(0x3fa8a,44,46),(0x1ca50,46,50),(0x34b3f,46,53),(0x14ed46,46,56),(0x6d20b,46,58),(0x1416e1,47,48),(0xc08ef,47,49),(0x92c97,47,51),(0xf58e2,47,56),(36416,49,51),(0x2a53dc,49,56),(0x68bb1,49,58),(0x15fc7b,50,56),(0x42de3,53,55),(0x86ba1,54,54),(0x4c237,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1628,![6,12,17,0,40,-21,-6,1,-2,-15,-17,0,-1]),(0x222d3,![2,-1,-4,0,2,2,2,3,-3,0,-1,0,-4]),(3081,![5,14,8,0,-3,10,-18,-21,16,1,6,0,-40]),(1637,![36,40,2,0,-14,-2,-26,9,-29,24,5,0,16])]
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
theorem conclusion : AffineWireTree.Solves t14984 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14984

namespace W113Vega13.C00.N14986
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14986
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14986.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3c43d12044c3aee63e260,0x110201001011,[.raw 2 0x35fdf75 27 0x1390205380a350f342d310f2f1e2c01291e2202192a1808135f17]⟩,⟨2,0x2e1c65a1ff7bb4247a8,0x120101001011,[.raw 2 0x37ddf75 33 0x1390205381e37053541346431232f232e012602842346220e1d42180c0d01821b]⟩,⟨2,0x1d639234afa4a5b2d1a00,0x10102000110,[.raw 2 0x3ddffd7 10 0x1370201380207020006]⟩,⟨2,0x181ff93309774e7f6b78a,0x120101010001,[.raw 2 0x37dddfd 29 0x134020a3805370f2f052e052b1422021d021a0418081604140a031e19]⟩,⟨2,0x1f2ab30825c7103a2ddac,0x110101020001,[.raw 2 0x35ddffd 27 0x134020a3805370f2f052e052b1422021d0a1a08180a0314011e17]⟩,⟨2,0x14a1cd258288a71879550,0x110012000111,[.raw 2 0x35f7fd5 23 0x12d0205390a380a370532052b0a220219061802120f13]⟩,⟨2,0x34a263a40ca93d77cb68,0x110012001110,[.raw 2 0x35f7f57 25 0x12f020304143705350f340f310a2314220819061810122313]⟩,⟨2,0x7886467f6185a020dd20,0x20101000110,[.raw 2 0x3fddfd7 29 0x13702193828322331192f022864220a1a06180216060d1e0b14034119]⟩,⟨2,0xb33f48b60c41c57f30a6,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x6917babc8a07f82cdb2e,0x1001010121110,[.raw 2 0x1f77757 27 0xa3805370f2f052e052b1422021d0a1a08180a0314011e17013402]⟩,⟨2,0x1ef5e6e60b8498cd2c0fe,0x20110101100,[.raw 2 0x3fd775f 33 0x13502220203060a391e380a370a3614341931052e1422021d081a0213080d2819]⟩,⟨2,0x82f5147e1173969beae,0x1021010110100,[.raw 2 0x1f775df 33 0x5381e37053541346431232f232e012602842346220e1d42180c0d01821b013902]⟩,⟨2,0x116f44d154c279a600e8e,0x1001102111000,[.raw 2 0x1f5f57f 23 0x5390a380a370532052b0a220219061802120f13012d02]⟩,⟨2,0xc3088f0870c0c626c32,0x2011010000111,[.raw 2 0x3d77fd5 8 0x131020138022404]⟩,⟨2,0x40404d72a7a8ae35b336,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x7a8cdca455b6c9288310,0x1001102110001,[.raw 2 0x1f5f5fd 25 0x143705350f340f310a2314220819061810122313012f020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14986.length) := [(0x5a7f85419d999d7d02ce,3,42),(0x895bd135dcd86936f3ebc,11,22),(0x292520b252693d3ff6208,11,26),(0xc4d7047d1b74c19bf36b4,11,33),(0x108f1aea0652b8e73c602,11,38),(0x27c44f1e9086effa9b008,13,14),(0x38b6195642fe1d81337a0,13,57),(0x83d5b5fdd03fb2328894,14,29),(0x32913086ca5720f6a8e5e,14,49),(0x658be56b376ef87bacb8,15,24),(0x98dd02fc9aa4b3a1e954,16,24),(0x4b30e7e601b70c4cab18e,16,56),(0x5e80cf62b7217c24647dc,17,34),(0xcc2138d28d43ab69bc0a,17,49),(0x24ea14567c762b3039e5a,17,55),(0x107675487d188fb14f5a4,18,29),(0x2a1b27965d5853afc3be8,18,43),(0x1634b315910e80126517c,18,46),(0x9a1c5e13c5d1de49522,18,49),(0x4bb89f7427460db09f950,18,56),(0x40c81a6117075066a96c4,19,47),(0x52c28e3b35ee849569862,19,56),(0x14de54c5c7e0afccf4696,21,57),(0x2753f8446b63bb3d41b48,22,34),(0x33dab34ab0f608be30b40,22,36),(0x3d20163b63e4729006eba,22,57),(0xa020ce85d316c67b2e734,23,34),(0x592d42bab7071fd8fd6c,24,38),(0x2c1e68da073c2d60a7c20,24,54),(0x1be9c6fc3b591ffb8f46c,24,55),(0x85b7de57767e699728294,24,56),(0x109cc3193de438de2d65c,25,25),(0x5fb137f9ed258b89252c,25,29),(0x2ee26dc14eb6b5ceb24,25,40),(0x9892993abc3e8f73817c,25,43),(0x12ac8ace0f9293ea06b8e,25,47),(0x434f1fe7b81e2075ed124,25,52),(0x169c04615138fa71d8424,25,53),(0x3ad663d3d597501e2e9b8,26,34),(0x6245046552f6a9ff16a9a,26,47),(0x53ea6fce6246026e2d7ea,27,47),(0x8fe314cabfd4c1086846,27,53),(0x3ea7b9c5a3c2ff89374ce,27,56),(0x366e6c5fb5be0c42574bc,28,34),(0x452b78c5417891072d90,28,36),(0xf7a8047223ecebee45a4,29,36),(0xfe773f6a5e2d6eed8766,29,45),(0x1cd4548189d9c0f0dcac4,29,52),(0x345542421d3dc433752a,29,53),(0xd4f2ee8867d4127adfeb4,31,34),(0x52a182b7047a775279434,31,47),(0x26060fe054ea862f2e52,31,49),(0x579731fc503b2a70bfbb0,32,34),(0x85b2b335475de3f38294,32,36),(0x7b917ec53521132c618,32,53),(0x21f69b11185fb7317f902,32,57),(0x2cff86747d5d2fc017f6,33,49),(0x7e56a1778cddc363fba8e,33,52),(0x2ecbb99b7cd9edda8b74a,33,54),(0xdc953cf5fb7fd814009e,34,38),(0x1c5969c16077f36668f78,34,42),(0x47235dfa5047bfe91c04,38,52),(0xd3cd95642af8da28f599,38,53),(0x51aeca1734ce10939320,39,52),(0x4c839b351ca0a1ae5516,40,43),(0x4cd9df84f355b9febaa0,40,52),(0x35d5c4de332aef4eecc1,41,52),(0x38f9771ac453a141dace,41,56),(0xf17115a8678448404ac,42,49),(0x2b08c1c32d1721d99c6f,42,53),(0xb062bf85900254150b6e,42,55),(0x104c18edeace6c120d6d,42,56),(0x18c085c853ebedc32d001,46,46),(0x315f0cd5a0b647fb96926,46,57),(0xff84be50c91dc26b5732,53,53),(0x59a73867d222412b9d83f,54,55)]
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
theorem conclusion : AffineWireTree.Solves t14986 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14986

namespace W113Vega13.C00.N14987
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14987
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14987.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x5f13a64f81134,0x110101000210,[.raw 2 0x35ddff7 10 0x1360201390203020006]⟩,⟨2,0x72f7320d74d14,0x110101000211,[.raw 2 0x35ddff5 10 0x1360200040139020304]⟩,⟨2,0x33bcdab6b2390,0x110101020001,[.raw 2 0x35ddffd 27 0x134020a3805370f2f052e052b1422021d0a1a08180a0314011e17]⟩,⟨2,0xf774f4f4065c,0x10102000110,[.raw 2 0x3ddffd7 10 0x1370201380207020006]⟩,⟨2,0xfe44e1651bb0,0x120101011001,[.raw 2 0x37ddd7d 27 0x132021e3905381e370531052f052b012746220a1602140a0d4117]⟩,⟨2,0x439c376c03800,0x120101010001,[.raw 2 0x37dddfd 29 0x134020a3805370f2f052e052b1422021d021a0418081604140a031e19]⟩,⟨2,0x53677a1b2a448,0x110101020011,[.raw 2 0x35ddff5 10 0x1340201040139020304]⟩,⟨2,0x4440ca6fc4260,0x1001010111201,[.raw 2 0x1f7757d 10 0x1390203020006013602]⟩,⟨2,0x34d2442655054,0x10110200110,[.raw 2 0x3dd7fd7 12 0x13502220201060138020004]⟩,⟨2,0x527931216ecc,0x10110200100,[.raw 2 0x3dd7fdf 12 0x13502220401380201020006]⟩,⟨2,0x6f707826675c4,0x20110101100,[.raw 2 0x3fd775f 16 0x1350222020306013801340131020108]⟩,⟨2,0x33da2d631f482,0x1001102110001,[.raw 2 0x1f5f5fd 23 0x5390a37053405310a220219021706120f11012f020304]⟩,⟨2,0x55a9712ecc226,0x1001102111001,[.raw 2 0x1f5f57d 17 0x537053202190218021604120a0d012f02]⟩,⟨2,0x46565e1a22094,0x1021010101110,[.raw 2 0x1f77757 29 0xa3805370f2f052e052b1422021d021a0418081604140a031e19013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14987.length) := [(0x6a3fb0afad494,0,49),(0x3e97ed866d548,3,13),(0x1c790bf4e34dc,3,40),(0x2ce012d26cea84,3,46),(0x792fd983771cac,3,52),(0x1135c4d575fc20,11,15),(0x3b7df043ca0c3c,11,26),(0x93701bea9d12,11,38),(0x1529bb4935654,11,40),(0x348ef6b8e832b8,11,45),(0x5f8a952a1ea88,11,47),(0x26c30f3e17b470,11,50),(0x1f3b666b65661c,11,53),(0x4e5e67ecb1f99e,11,57),(0x56fab944ea6dd0,12,49),(0x640aed486e5c4,13,49),(0x6796a2e334b00,16,34),(0xd1cb3ec071498,16,55),(0x1b88d95cd989cc,18,34),(0xcf25bfaf39760,18,46),(0xcb34afb703950,18,47),(0x9609d9729b974,18,52),(0xd20f98ceb05ec,18,53),(0x1b2c2ffda51eb8,18,56),(0xd1529aba39a98,19,49),(0xa68d48b00a654,19,56),(0x3d963eacd304,20,34),(0x68ae884b6ffc8,24,24),(0x4844b8bf881954,24,34),(0x74bd68ce063ec,24,46),(0x282cafc3c453c,24,47),(0x50a1d1cf09658,24,52),(0x635829495499c,24,53),(0x5a7f96d7da5b4,24,54),(0x2172720f0f9f64,24,56),(0x1125cf1a175a0,26,49),(0x8d3d6d9fe63e8,27,43),(0x4e05c32da2078,28,34),(0xc269262ca44d8,29,34),(0x225a1546d3d4fc,29,47),(0x21803d5f2801d4,29,52),(0x12fd9f8714cfa8,29,53),(0xa3e47a5a24650,29,55),(0x24055af1792f78,29,56),(0x19e9e5ab399a88,31,34),(0x4d1b2acb5333c,31,43),(0xd13b5545bc5b4,31,46),(0x1fbbe0e6646b74,31,47),(0x1229884e6c0d74,31,56),(0x15a294cb906510,32,36),(0x4ebf888b4e260,34,36),(0x63cc9e5bb755c,34,39),(0x518a83ddaca56,34,40),(0x16bf61096c3ae,34,42),(0x1a6f5217fdcb2a,34,53),(0x310b10df2f838a,34,55),(0x1bf11a069e8ef0,35,36),(0x14bab3f057940,36,49),(0x9d8df120d70004,36,50),(0xaf1873d402cdc,36,51),(0x32d0eb61701ac0,36,53),(0x5d08e47b5e8560,36,55),(0xb3b990964b8ef0,36,56),(0x13554e4b8a3e30,36,57),(0xe270288493e,39,39),(0x213fdf121de0,39,47),(0x1edb17a31aa18,39,53),(0x147c8f4b448ca,39,55),(0x2941b195bf836,39,56),(0xbc67cc122f082,43,43),(0x221dd7d0c0f9da,43,56),(0xa11dc2786b1a8,49,49),(0x3839c217d31eef,49,50),(0x739e83dad61c1,49,52),(0x2c7275c4dd257e,53,53),(0x4eb934c75efc,55,55)]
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
theorem conclusion : AffineWireTree.Solves t14987 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14987

namespace W113Vega13.C00.N14993
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14993
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14993.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1cdae8100595671915c,0x110101020001,[.raw 2 0x35ddffd 21 0x13402053c05330a23021d021a021904180a030a11]⟩,⟨2,0xb06d72e7f68447fd3da,0x110101021001,[.raw 2 0x35ddf7d 19 0x13202053c05360a23021d021a021904180a0f]⟩,⟨2,0x4b85531557b98b49402,0x120101010001,[.raw 2 0x37dddfd 23 0x13402053c0533052b1423021d0418021602140a030f13]⟩,⟨2,0x12b9769fb62cbb53e902,0x210101000110,[.raw 2 0x3dddfd7 6 0x13602013702]⟩,⟨2,0x7c40e2c49916bff99f4,0x10110201100,[.raw 2 0x3dd7f5f 23 0x1350222020306053c05360a23021d021a021904120a0f]⟩,⟨2,0x2bb7652e01f461a3fe,0x10121000110,[.raw 2 0x3dddfd7 8 0x135020104013702]⟩,⟨2,0x54ae0ea701266c5ef30,0x1001010121110,[.raw 2 0x1f77757 21 0x53c05330a23021d021a021904180a030a11013402]⟩,⟨2,0x37fb22f2dbe7b72e18,0x1001010120110,[.raw 2 0x1f777d7 19 0x53c05360a23021d021a021904180a0f013202]⟩,⟨2,0x1c534701714e5a9f5b4,0x1021010101110,[.raw 2 0x1f77757 23 0x53c0533052b1423021d0418021602140a030f13013402]⟩,⟨2,0xa153869f11a40d4e6f4,0x1010010001211,[.raw 2 0x1df7f75 8 0x13b02012c020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14993.length) := [(0xf9bb269bca80acfa2b8,3,38),(0x2b06d49484b676ff6ac,3,40),(0x1f40f026b83eee94dec,3,41),(0x6290d9b0f6c3abb07a0,9,16),(0x1281498042c3949522dc,9,19),(0x5d8792329c0f7ff3a34,9,39),(0x14103b9ed2c3c616172,9,41),(0x2d8c355255627b303a8,13,25),(0x34c5d8dab904139799a,13,57),(0xc7dcfc59925d6ce9b86,13,58),(0xbee9cc402fcc2e38ce4,14,25),(0x2cbff9fc74d1983d4dcc,14,34),(0x35a3a87f9910f93c90c,14,58),(0x18216f644792dec29be,14,59),(0x19d5ebd996b245d500,14,60),(0x18f6417d2bc1955504b0,16,35),(0x1081bc496ad070a60476,16,53),(0x29a7d419c13679f9bc0,17,18),(0x66edeb2b7e5cfc36258,17,19),(0x8f7e4fb64a6c6827ad0,17,25),(0x4096911bed1363d392c,17,34),(0x292e0d6c9400ed550d54,17,58),(0xbf7e46e2d44a013c6ea,17,60),(0x1b5074a0af3d50fb78,18,19),(0x6d4da93c365d30fdd44,18,22),(0x85fb6bca4f5f0e11e14,18,25),(0x12a9afa56a6b488c92c,18,38),(0x1c7ccc6df4dccb954442,18,46),(0xd7804839683ad1fb934,18,60),(0x13f1d74a39077344c12e,19,55),(0xa420b453fcbffefafcc,20,53),(0x1fbb93ff1fdf4b4a8b80,22,57),(0x18bd8a958e2f2aef338,24,24),(0x41e3eb5d8321aaf87e8,24,26),(0x5c01876ef59f9b725c,24,31),(0x86d99cc3929adbcdca,24,39),(0x16aee4d9d6e31966545c,24,44),(0xb58eabf8665b3e3c3d2,24,47),(0x205ff1f0b2a971eed10,24,55),(0x6f1ba1aed2415d27cf8,25,25),(0x5861fd12fc559d964bc,25,31),(0x22b9173347989d6d62,25,39),(0x859720bbcf7089a3ecc,25,47),(0xa4b14394ad522260f4,25,51),(0x37a9a96ce680aa25e4c,26,26),(0x16ef7a7a010ab1b0f06,26,47),(0x1931fc7aebbccc6057b6,26,55),(0x8864df011534911407a,26,58),(0xa34fa260b27660fd618,26,60),(0x34d6ddfa6b92932de0,27,29),(0x449f30f00b2dcefeafe,27,46),(0x4f94cdba5bc0f01419e,27,59),(0x317c01ec55ef1af2206,27,60),(0x41378d5c7f38a484e70,28,28),(0x53c98c6d74df5a24cd2,28,50),(0x539f92dd6003fac2a8,28,52),(0x5b5dfa3187a1dc918d0,28,53),(0x1e44ca238a27abd3e44,29,29),(0x3c74def684f04c0d2cc,29,31),(0xba0de5435135643008,29,40),(0xe9ce1d162f2b485b750,29,47),(0xe6970f5c6b74e3543e6,29,53),(0xae2cc21ce3f83f53c84,29,57),(0xf7514995935fb113408,30,35),(0x2bd3617f77ced0070ffc,31,35),(0x35a93d0ca034aa69bcfa,31,60),(0xb580829970446501146,32,57),(0x97d166022c659d0db0,33,47),(0x3155b5c4942f7bc171a,33,55),(0x5942de669b038cc29a,34,38),(0x2556a59d5d576149e3c,35,40),(0x310d5b81527fe38d4c6,35,41),(0x23721775857f0bfbe96,38,58),(0x3edf77b89b949301bdc,40,53),(0x1a879fea1cc3e56f436,40,57),(0x2ac18c6abcc33be427,41,55),(0x11a2a5983f3703cf3b1b,46,57),(0x2f1722a55b3a721a57f,47,58),(0x71e1b4e75a8b3b6391e,49,59),(0x310f99d74c15e7b94d3,50,53),(0x12c82dcfc4e137ff2d54,52,52),(0xff917446229f7589e26,57,59)]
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
theorem conclusion : AffineWireTree.Solves t14993 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14993

namespace W113Vega13.C00.N14994
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14994
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14994.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x5bd6f,0x1010010001211,[.raw 2 0x1df7f75 8 0x13b02012c020904]⟩,⟨2,0x3ebed,0x210101000110,[.raw 2 0x3dddfd7 6 0x13602013702]⟩,⟨2,52007,0x1021010000111,[.raw 2 0x1f77fd5 12 0x13102013c013a012e022308]⟩,⟨2,0x1dd96,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x2f027,0x110210000110,[.raw 2 0x35f7fd7 8 0x13a02013c020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14994.length) := [(2259,0,0),(3712,0,1),(2926,0,2),(2873,0,3),(3710,0,4),(3311,0,5),(3326,0,6),(4289,0,7),(3499,0,8),(2634,0,9),(3609,0,10),(2574,0,11),(3810,0,12),(2244,1,1),(4031,1,2),(2896,1,3),(3716,1,4),(3225,1,5),(3209,1,6),(2992,1,7),(3273,1,8),(3522,1,9),(3121,1,10),(3792,1,11),(4871,1,12),(74816,1,24),(0x175110,1,47),(0x76cee,1,55),(2147,2,2),(3630,2,3),(3547,2,4),(3499,2,5),(3523,2,6),(2650,2,7),(3403,2,8),(4207,2,9),(3250,2,10),(4421,2,11),(4225,2,12),(2181,3,3),(3330,3,4),(3875,3,5),(3908,3,6),(3440,3,7),(3738,3,8),(4134,3,9),(3809,3,10),(4014,3,11),(2603,3,12),(0xf6394,3,24),(0x3f32a8,3,35),(0xaf788,3,46),(0xb2d6c5,3,47),(0x30e5f2,3,49),(0x68e0d9,3,52),(0xc58dd,3,56),(1802,4,4),(3440,4,5),(3461,4,6),(3564,4,7),(3502,4,8),(3408,4,9),(3483,4,10),(3454,4,11),(3815,4,12),(1843,5,5),(3727,5,6),(3602,5,7),(3642,5,8),(3737,5,9),(3700,5,10),(3675,5,11),(3058,5,12),(1861,6,6),(3607,6,7),(3644,6,8),(3744,6,9),(3693,6,10),(3658,6,11),(3051,6,12),(2329,7,7),(3736,7,8),(2758,7,9),(3943,7,10),(2488,7,11),(2745,7,12),(0x465f4,7,29),(1823,8,8),(3538,8,9),(3691,8,10),(3470,8,11),(3137,8,12),(2240,9,9),(3433,9,10),(4532,9,11),(3519,9,12),(0xabb0f,9,46),(1899,10,10),(3307,10,11),(2872,10,12),(2359,11,11),(3851,11,12),(2758,12,12),(0x24e87,13,29),(0x2b4d6,13,58),(0x19f43,19,55),(0x4c192,24,24),(55216,24,26),(0x31659,24,29),(0x98aca,24,34),(0x91a9d,24,35),(26425,24,44),(0x7bf3d,24,47),(0x122d02,24,51),(0xf0cd6,24,55),(0x6d3fe,24,60),(11010,25,25),(57942,25,26),(0x564d4,25,35),(0x91ba9,25,47),(0x95887,25,49),(0x3699e,25,52),(0x6102e,25,53),(19855,25,55),(0x3b626,25,58),(29457,26,29),(0x147bfa,26,34),(0xff819,26,35),(0x37d73,26,43),(0x3a2fe,26,46),(0x1aabf,28,29),(0xda898,29,34),(0xe512e,29,47),(0x22906,29,50),(75000,29,53),(32465,29,55),(0x1e940,29,58),(0x3bbe7,29,59),(0x7ec09,29,60),(0x45769,30,34),(0x168981,32,34),(0x4afa1,32,58),(16655,34,40),(0x2ba2b0,34,45),(0x37db43,34,47),(0x16ccf4,34,50),(0x54d4c,34,53),(0x189e48,34,58),(0x2594e7,34,60),(0x157439,35,58),(0x2c0dbe,35,60),(0x19a90d,36,55),(0xe0f67,43,52),(0xf4ce1,43,55),(0x153514,44,46),(0xbfdb3,44,47),(0x14eb09,44,58),(0x1969d4,46,47),(0x3eb33,46,55),(0x57af4,46,57),(0x1e0a8c,46,60),(0x1a3fd6,47,47),(0x4a679,47,58),(0x2fd0e4,49,58),(0x40ae7,52,58),(60328,52,59),(0xa2158,53,53),(0xaaab3,53,58),(0x6457d,53,59),(0xfdabb,53,60),(0x31a2f,54,55),(0xa4fd8,55,59),(0x136011,57,59),(0x9694c,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(415,![23,-25,-33,1,-1,4,4,40,8,-26,16,-36,-36]),(1427,![30,27,-5,-35,9,-15,-15,6,-8,-26,-10,-21,40]),(13908,![4,-1,0,4,-3,-2,-2,-2,2,0,2,0,1])]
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
theorem conclusion : AffineWireTree.Solves t14994 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14994

namespace W113Vega13.C00.N14997
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14997
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14997.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x9f2fb6da0568c868,0x210101000110,[.raw 2 0x3dddfd7 6 0x13602013702]⟩,⟨2,0x4dd32b95c3006416,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1310224022306013b020304]⟩,⟨2,0x85f2d0fefa07eb8,0x1010210001111,[.raw 2 0x1df7f55 10 0x1310224020306013b02]⟩,⟨2,0x68fa6215fcacb86e,0x110021000011,[.raw 2 0x35fdff5 22 0x13d02012a01290128012701261421141a461801af11]⟩,⟨2,0x3e7f395d71049e8a,0x210101010001,[.raw 2 0x3ddddfd 8 0x13402013c020304]⟩,⟨2,0x105daf5744687db0,0x210101011001,[.raw 2 0x3dddd7d 6 0x13202013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14997.length) := [(0x191fdb9b71a68cbf0,1,26),(0x352921ab8d6fdd57c,1,35),(0xa3d35413c121e788,3,21),(0xb08b0db4ca5972c0,3,32),(0x4a837844e0bc9582,3,38),(0x509d5c67a3fb2f8,3,40),(0x5038fe64105c1d58,13,61),(0xc27ff950772124e8,14,34),(0x7d9c8f5a49fc31fc,14,61),(0x53b7c29f5c44f330,15,36),(0xedaa96bc34cf74be,16,49),(0x35deca9b0e470bc8,17,29),(0xa38863c1db4d0562,17,58),(0x4de09c7f3a054e0,17,60),(0x1129fd7646ddd78,18,18),(0x24472b9e4123131c,18,25),(0x817ef0a8f5191c8,18,29),(0xb656d4d1a8709c,18,40),(0x9140efdcb3b3c494,18,43),(0x2119ba5844a0a9ec,18,46),(0x2715a2c864f64062,18,55),(0x8feccc785738342,18,59),(0x1db956982b0b048fc,19,35),(0x9498ac6231890f54,19,46),(0x996d1aa73d4ce86,19,52),(0x539823283760a0c2,19,55),(0x473995d19b5c8ab8,20,35),(0x1efe10be74ae5d52,20,49),(0xa3883161bba48efc,21,34),(0x23ea24206d6388e0,21,43),(0x1ad8d09eb4726af4,22,26),(0x8b5c230fc175586a,22,49),(0xa5505e0e20811b18,22,61),(0xbb5f3090e672d568,23,34),(0x49960f1c8d29b308,24,24),(0x36e37c1ed5481b4,24,29),(0x414945bf317a2388,24,36),(0x44ee063837d40cf8,24,52),(0x8a0f5ef169103ed6,24,53),(0x7a6bfe1dd642b16,24,57),(0x6232086fafd9f22c,25,46),(0xd214ebd4db3ddbea,25,61),(0x53e908603f5ab14c,26,26),(0x17527bccb426c8ec,26,29),(0x12d3db0a250f1f6f8,26,34),(0x7823998a5cf1b988,26,36),(0xbf8efb16b6ec0c18,26,46),(0x12974970b2f8787a8,26,49),(0x847e75efea03ffe,26,58),(0x99f2d41cd88a818e,29,49),(0xaf40bd0fb8ad13f6,29,53),(0x2323144f7da614b4,29,55),(0x996d1aa73d4ce86,29,57),(0x2505a02ee4edfd40,29,60),(0x8c0a2cec8431c688,30,61),(0xec4b55b8a214641c,31,34),(0x853bce865454c242,31,46),(0x27b8b5fbc09267d6,31,61),(0x1a84ab4c0674e88a8,32,34),(0x3bbc2a52b886ed90,33,34),(0xc90255aeffa8d494,33,49),(0x1453f0b78dd3ebea8,33,61),(0x110ab617c0a598a4,34,38),(0x328b859fbd6384cca,34,53),(0x208484ee57aa98340,34,57),(0xb03f1751c2dabd7e,35,43),(0x1c3901dc10627c876,35,58),(0x485053402872052,36,40),(0x4355c65c9ae589da,36,52),(0x2b4bc49a1434fde,39,61),(0x906931ef18d9082,40,61),(0x15fc20849b7bd80a,41,49),(0x1d35eccc13233f1,42,46),(0x2c4f0c1b607eacd,42,49),(0x5e782b5bd7752df5,43,44),(0x236b059bc9c2fe897,43,53),(0x448f3c61e7f295dc,43,57),(0x49b76216030dfa30,44,58),(0x1be2ee25c83009753,46,48),(0xad805915dd3e7ec8,46,53),(0x5094b1a4abdeab84,46,60),(0x99749fa0ebc3a1e7,49,57),(0x2bd15f89e342013e,51,55),(0xa6f0b7887a594839,52,58),(0x51137b14d5186a9,53,58),(0x3dd36625fde5823e,54,60)]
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
theorem conclusion : AffineWireTree.Solves t14997 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14997

namespace W113Vega13.C00.N14998
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14998
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14998.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3ba504495d8f98a18,0x120101010001,[.raw 2 0x37dddfd 14 0x13402013d013a012b022302030a]⟩,⟨2,0x18bf2794a0cb63878,0x120101011001,[.raw 2 0x37ddd7d 12 0x13202013d013a012b022308]⟩,⟨2,0x4308f02d7b3bc66c4,0x210101000110,[.raw 2 0x3dddfd7 6 0x13602013702]⟩,⟨2,0x3dd175bd10a19d88,0x1021010101110,[.raw 2 0x1f77757 14 0x13d013a012b022302030a013402]⟩,⟨2,0x59b1a2ad3ca9309c,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1310224022306013b020304]⟩,⟨2,0x4a1cacd4fcdccee8,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13d02012d02]⟩,⟨2,0x2861e40837ac6070,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x12af9e24dcbb3e608,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x10269be0c7c0e00c0,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13102013b020304]⟩,⟨2,0x51af0b47b468c378,0x1010210001111,[.raw 2 0x1df7f55 10 0x1310224020306013b02]⟩,⟨2,0xa9dfaa1bb0a287c4,0x110011000211,[.raw 2 0x35f5ff5 6 0x12d02013d02]⟩,⟨2,0x144138eb499392f70,0x101101210000,[.raw 2 0x375ddff 12 0x13b02013102240223020308]⟩,⟨2,0x14f156fbc7be90f0c,0x120110000110,[.raw 2 0x37d7fd7 12 0x13a02013d0132012b022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14998.length) := [(0x146e3329068c36c24,3,38),(0x23188e71dc0d7b08,13,18),(0x1957ffb5ee3b4e34,13,55),(0x45171f777da207860,16,35),(0x3a84be411bc9fbbf0,17,34),(0x8747853691dd095ac,17,58),(0x3f81f36c18b0cf930,18,24),(0x2dc3f37bb0153afc8,18,29),(0xe91faa1f1b94ca8a0,18,35),(0x88b62c8acd7576c1c,18,46),(0x418ff4bb7168ded68,18,59),(0x2f3585c0ccea504e4,18,60),(0xb53a3711e1c116db0,19,35),(0x4c72d53cc5c4ab404,19,46),(0x21a1e3b8097fa2da4,19,55),(0x86e3468a32f9bce4,22,22),(0x10ab11a99e203fe5c8,22,34),(0x167b04643cb830e28,22,35),(0x1fe672f319856b9e4,22,57),(0x4262f70f24e436d8,22,60),(0x1b24c74b6c7a27978,24,36),(0x2385c36111862d7ac,24,46),(0x1c6883c59fa11b24c,24,53),(0x48d374f6f1fae050,24,56),(0x14b00d928e35c2cf4,24,59),(0xc2d4236a939b7404,25,25),(0x1accb66cb4a4be80,25,29),(0x4c6c66a6cd25e728,25,46),(0x3b145bf8f90107a50,25,50),(0xbbadd0388bc84f6c,25,52),(0x401f62dff73731210,25,55),(0x1048b730b81bd7dbc,26,26),(0x54ab36cfe658fc40,26,33),(0x4cd1b73cbfccbeb88,26,36),(0xebf6dd87efc7e0b14,26,52),(0x3bc6462c44ee77374,26,55),(0x3a67cedc5a06bf894,26,58),(0x2552a561892604c80,29,35),(0x16f2a529e5b4054c0,29,46),(0x87437da24255fd390,29,47),(0x2532c6533742784fc,29,50),(0x2274c0a6f32097074,29,52),(0x4ec021ff289c77fc,29,53),(0x5055233ae2cb0fd0,29,55),(0xb3a7a6e6c2e47beb8,31,35),(0x4baa2d86e8869efe8,31,46),(0x537c5f8ecbc5261c,31,47),(0x13d3c372a9ee5e280,31,55),(0x34bbd83bc16b7c0c,33,46),(0x5907e4abf3f6141c8,33,55),(0x20239b1f9d73c1f188,34,53),(0xc915343334972b52c,34,57),(0xa5cb09f61cb2d94,35,39),(0x35a225ee1674cf924,35,51),(0x67a28450d81d00080,35,58),(0x8fb9ec9dc1178d354,36,46),(0x2d3a5fa434db86b660,36,47),(0xe4fcd05aeb787512c,36,52),(0x14e17a2450198cd98c,36,61),(0x8b467bb69dcea5f8,40,53),(0xdb73c53de31bbe202,43,43),(0x729df42766b208832,43,53),(0x183fb1c72f11dd412,46,52),(0xb8c56e48a003ba8a0,46,57),(0x39e3362652193c156,47,55),(0x9a5a573cb1ef6d716,48,49),(0x5f65519ddec75802,49,49),(0x3633f20193e4bcca2,49,56),(0xea011edbad5678eb2,49,60),(0x804e40831c76b1b32,50,58),(0x169c187fb2541dffe6,52,52),(0x40e022d709410b800,52,58),(0x918aa65054dbc53da,53,58),(0x3ee49d6db757f8da8,53,59),(0x1be094693882b2d8b,55,55),(0x39ebe5fd776e98c3,56,56),(0x14a51370bd38f7322,57,58),(0x2db3a90a0b3135ccf,59,59),(0x1a5eeed78f26673,60,60)]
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
theorem conclusion : AffineWireTree.Solves t14998 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14998

namespace W113Vega13.C00.N14999
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14999
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14999.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x36ccb580df706046f2,0x110102000110,[.raw 2 0x35dffd7 25 0x13602053c0a370a35052b0a23021a04190212021114031415]⟩,⟨2,0xe432a6055e51616c2,0x210101000110,[.raw 2 0x3dddfd7 6 0x13602013702]⟩,⟨2,0x4c7b096c1f98304ae,0x101101211000,[.raw 2 0x375dd7f 12 0x13b02030401310224022306]⟩,⟨2,0x4e75283b63d3283fe,0x1010010201111,[.raw 2 0x1df7f55 12 0x13102240223020308013b02]⟩,⟨2,0x6dd415db242a15ad4,0x1010210001111,[.raw 2 0x1df7f55 10 0x1310224020306013b02]⟩,⟨2,0x135008e48808e6332c,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13102013b020304]⟩,⟨2,0xa395ac84d575ea342,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xb84c5f7894e5c60e8,0x110210000110,[.raw 2 0x35f7fd7 17 0x13a02053c053602190218021604120a0d]⟩,⟨2,0xe3fb93203f86af71e,0x20101011001,[.raw 2 0x3fddd7d 31 0x13c020f3b1e3a0a37053628310f2e012746231422041a02130411020d321b]⟩,⟨2,0x297d757f6841486d4,0x21101010001,[.raw 2 0x3f5ddfd 14 0x13c013b01310601380223020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14999.length) := [(0x2374e36c53fa853b928,1,47),(0x1a2fc011d97cd3c6bc,3,13),(0xaaa04b7223eb98ab26,3,55),(0x877efa5f8fd7b5f32,13,60),(0x2cf716d0d8dc069300,14,34),(0xd9d0a7c40511b3f9c,14,46),(0x6db92338d8cf6fefa2,14,58),(0xbb06b59bd4d20536a,15,60),(0x94b4af88bdb60eedf4,16,35),(0x7a1f91ddf73bff7c6,16,49),(0xb3e47aec507ecadfe,16,56),(0x2270b2e8a719bed720,17,34),(0x607c91e4b3aac0561e,17,54),(0x14ff6e3eb21416770e,18,46),(0x14b327d92337404b38,18,56),(0x31a3716a38fe501d1e,18,59),(0x3c7e679f5bfd5b5444,19,35),(0x18fcedf82b6a779ff2,19,49),(0x2aa6357ea70a05e958,19,52),(0x376842ea70b46ee1ae,19,56),(0x1b9ba3a31fa7bb0f0c,20,35),(0x15f3820854ded241c,20,53),(0x1f8517851584dab97c,21,34),(0x3f0fa816700ddc00ac,22,49),(0x773e56107a7677be8,22,58),(0xa096725b14c254ba,24,39),(0x36d08f6cf5a26e24e,24,53),(0x34cc2e8ab93da7cb54,24,56),(0x24c2814815d28f0d8e,24,59),(0x57a6823a0fddfcebc,25,25),(0x2db690a7390f230cb2,25,43),(0x35ad9355cbc015e2,25,52),(0x4a01463ac9ba830dc4,25,55),(0x87e579de47f58ae82,25,60),(0x92027b9af757e582c,26,26),(0xc95986006449b9c40,26,33),(0xd1165a5d9b449eda34,26,34),(0x66925512f9ca4cf282,26,46),(0x5e2d1b9de7876ace90,26,58),(0x23bfc1e99f82df0fec,27,34),(0x3f2ef2dd4445085490,29,35),(0x1ea410b95db4dbafc6,29,47),(0x2d91e4c0bb6387c174,29,55),(0x17a9b252b2e76edeb6,29,60),(0x1255c7843108e36fc4,30,60),(0x31be7cba2034f6a038,31,34),(0x4e231607fc27cb2750,31,35),(0x4e1b78516ab651369c,31,46),(0xa5b8437c1325d6172,31,55),(0x501b0c35196be788cc,32,34),(0x528eb1d64bddb6e51c,32,58),(0x20e92399a27e0eaf50,32,60),(0xf50c8a358e556d9c0,33,34),(0x59fd8e7628d286f54,33,46),(0x5c7095b03be41dec54,33,49),(0x9b0fe999e08ad4c2c4,34,53),(0x3d2ba397cf6c684860,34,57),(0x35baf5f37757907894,36,52),(0x1d8020aa68c8f7f82,38,58),(0x38c82d75ebadc903d,38,60),(0x68d47faaf68d00069,39,55),(0x23ccdee048446c084,39,59),(0x65536531403335e6e,40,60),(0x18782bd901abe21b7,41,60),(0x263647afc92ecb4c1,42,49),(0x1a8465c00c13678ed,42,56),(0x32017046538fbdef1c,43,43),(0x91f93722c1aac239cb,43,53),(0x750ea35b15142611c7,43,55),(0x1b9e63f12554a41658,43,59),(0x204e2c637454f8fd10,44,54),(0x4cc4a57e6a36a5a2eb,47,51),(0x172604e80a2b36eb51,49,49),(0x99352bb8502a79b841,49,54),(0x4b412d77f8e010247,53,53),(0x9576dff21632beaad8,53,58),(0x26ad7abe5c723e8c0e,55,55),(0x4480cad23cc024576b,56,56),(0x8496d0fb6c2855ed18,57,58),(0x4784c73fc4e59d9ca2,58,60),(0x159b36d7945fed7a4e,59,59),(0x4e335aa666eca26e,60,60)]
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
theorem conclusion : AffineWireTree.Solves t14999 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14999

namespace W113Vega13.C00.N15000
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15000.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x8d69b,0x110101000210,[.raw 2 0x35ddff7 23 0x136020a3a05390a3705350a31052c0220061a02181913]⟩,⟨2,0x39936,0x110102000110,[.raw 2 0x35dffd7 23 0x136021e3a05370535192f01280a1a02190a170a033c13]⟩,⟨2,0x1c753,0x10110200100,[.raw 2 0x3dd7fdf 12 0x135022204013a020b020106]⟩,⟨2,21600,0x110110200100,[.raw 2 0x35d7fdf 12 0x1350222020b06013a020104]⟩,⟨2,46781,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15000.length) := [(5304,0,0),(11184,0,1),(10987,0,2),(10909,0,3),(10924,0,4),(11180,0,5),(11210,0,6),(11058,0,7),(11059,0,8),(11551,0,9),(11046,0,10),(11434,0,11),(11382,0,12),(5497,1,1),(11081,1,2),(11033,1,3),(11140,1,4),(11073,1,5),(11059,1,6),(11058,1,7),(11019,1,8),(11031,1,9),(10956,1,10),(11108,1,11),(11120,1,12),(0x78211b,1,47),(0x4cd5b,1,57),(0x8a0103,1,58),(5568,2,2),(11133,2,3),(11088,2,4),(11101,2,5),(11018,2,6),(11056,2,7),(11013,2,8),(11067,2,9),(11075,2,10),(10994,2,11),(11062,2,12),(5277,3,3),(11028,3,4),(11188,3,5),(11214,3,6),(11039,3,7),(11081,3,8),(0x43e87,3,9),(10537,3,10),(11756,3,11),(11595,3,12),(0x1b082a,3,47),(0xf3098,3,49),(0x933eb,3,58),(5498,4,4),(11064,4,5),(11057,4,6),(11117,4,7),(11057,4,8),(11141,4,9),(11106,4,10),(11128,4,11),(11129,4,12),(5502,5,5),(11012,5,6),(11081,5,7),(11079,5,8),(10872,5,9),(11197,5,10),(10840,5,11),(10878,5,12),(5519,6,6),(11065,6,7),(11120,6,8),(10881,6,9),(11211,6,10),(10867,6,11),(10876,6,12),(5517,7,7),(11054,7,8),(11122,7,9),(11024,7,10),(11067,7,11),(11090,7,12),(5552,8,8),(11104,8,9),(11095,8,10),(11113,8,11),(11074,8,12),(5282,9,9),(11337,9,10),(10515,9,11),(10592,9,12),(0xbd08a,9,36),(0xa2aa5,9,43),(0x92104,9,46),(0xb514a,9,53),(5237,10,10),(11836,10,11),(11600,10,12),(5038,11,11),(10223,11,12),(5202,12,12),(9529,14,53),(79218,15,29),(0xad4be,15,34),(0x22461,15,56),(0xebe34,16,47),(6771,17,53),(19040,18,39),(7156,18,53),(0x2893a,19,47),(0x1ea83,19,54),(0x6d6de,20,34),(0x2b47d,20,47),(0x51789,21,29),(0x2c7e6,21,34),(0x21d89,21,56),(0x22a4b,22,56),(0x3cb36,23,29),(0x8f792,23,34),(0xad654,23,56),(0x1a8eee,24,34),(82154,24,43),(0x1c86a,24,46),(18260,24,50),(0x1a7c5,24,51),(0x2e3f4,24,54),(0xbb208,24,56),(0x1a55b,25,47),(0x1646df,26,34),(33043,26,56),(22499,27,34),(93867,27,54),(3307,28,34),(0x473a7,29,33),(12470,29,38),(908,29,40),(0x43071,29,44),(0x5e579,29,55),(0x221fe,29,57),(0x67ce1,29,58),(0x2fe2f,30,47),(0x1f9b3a,33,34),(0x3fd9d,33,47),(0x10050a,33,56),(0x25c02,34,42),(0xd047f,34,49),(0x10fb50,34,56),(0x9a2ab,34,57),(0xa9641,36,47),(0x1ac225,36,52),(0x19ff7,36,54),(0x10837a,36,56),(0x8238c3,36,58),(1856,37,53),(5031,39,46),(29188,39,52),(87804,39,58),(16605,41,47),(11272,41,56),(64347,42,56),(0x7a62d,43,47),(0x3d66f,44,54),(0x94495,46,47),(0x32fe0,46,57),(0x56fe9,49,49),(0x214bf,49,57),(88610,52,53),(0x8cc37,53,53),(0xf5e2b,53,54),(0x197a59,54,54),(0x5a6a9,54,57),(32086,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(50866,![0,2,3,0,4,-2,-2,-1,-1,-1,-1,-1,0]),(256,![10,-7,9,-35,1,2,2,2,2,0,-39,40,28]),(0x20087,![1,3,4,1,1,-3,-3,-1,-1,2,-1,1,1]),(33,![32,-1,4,19,6,-14,-14,4,1,-38,19,-40,-35])]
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
theorem conclusion : AffineWireTree.Solves t15000 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15000

namespace W113Vega13.C00.N15001
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15001
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15001.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x68cdc,0x110102000110,[.raw 2 0x35dffd7 25 0x1360205390a370f350532052b0a23041a0219041214031415]⟩,⟨2,43480,0x110102001110,[.raw 2 0x35dff57 23 0x1330205390a370f35053405310a23021a041904121413]⟩,⟨2,77245,0x110101020001,[.raw 2 0x35ddffd 27 0x134020a39053705330f2f052e0a22021d0a1a061802140a031e17]⟩,⟨2,54752,0x120101010001,[.raw 2 0x37dddfd 23 0x1340205390a2f052e0a220218061602140a090a031413]⟩,⟨2,23591,0x120101011001,[.raw 2 0x37ddd7d 31 0x1320204f13901af3506a03103c22f022a052712260cc0225a166e140bc315]⟩,⟨2,86890,0x1021010101110,[.raw 2 0x1f77757 23 0x5390a2f052e0a220218061602140a090a031413013402]⟩,⟨2,85077,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13502220203060139020b020006]⟩,⟨2,6851,0x1021010100110,[.raw 2 0x1f777d7 31 0x4f13901af3506a03103c22f022a052712260cc0225a166e140bc315013202]⟩,⟨2,0x249ba,0x1001010121110,[.raw 2 0x1f77757 27 0xa39053705330f2f052e0a22021d0a1a061802140a031e17013402]⟩,⟨2,42893,0x1021010000111,[.raw 2 0x1f77fd5 16 0x131020139013701350133013202220c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15001.length) := [(1964,0,0),(5363,0,1),(5628,0,2),(5108,0,3),(4604,0,4),(5082,0,5),(5281,0,6),(5615,0,7),(5157,0,8),(6350,0,9),(4360,0,10),(3768,0,11),(6330,0,12),(0x2c9fc0,0,56),(3337,1,1),(5906,1,2),(5070,1,3),(5035,1,4),(4457,1,5),(4716,1,6),(4413,1,7),(4673,1,8),(5263,1,9),(4697,1,10),(5725,1,11),(6400,1,12),(0x2965c7,1,35),(0x1c97b8,1,47),(0x4d24a8,1,49),(2621,2,2),(5089,2,3),(5141,2,4),(4501,2,5),(5199,2,6),(4727,2,7),(4773,2,8),(4846,2,9),(4981,2,10),(5408,2,11),(6079,2,12),(0x117655,2,56),(2549,3,3),(5096,3,4),(5099,3,5),(5073,3,6),(5164,3,7),(5086,3,8),(5105,3,9),(5096,3,10),(5060,3,11),(5141,3,12),(0x36bfb,3,15),(0x2f3c5,3,16),(0x122a29,3,18),(0x4a66e3,3,36),(46131,3,40),(0x3b26f,3,46),(2758,4,4),(4911,4,5),(5469,4,6),(4942,4,7),(5291,4,8),(5242,4,9),(4692,4,10),(5576,4,11),(4969,4,12),(2394,5,5),(5846,5,6),(5786,5,7),(5195,5,8),(5247,5,9),(5085,5,10),(3990,5,11),(5712,5,12),(2141,6,6),(4740,6,7),(5229,6,8),(4669,6,9),(5493,6,10),(6099,6,11),(3249,6,12),(2585,7,7),(5150,7,8),(4433,7,9),(5900,7,10),(5249,7,11),(3904,7,12),(2607,8,8),(4818,8,9),(5269,8,10),(5305,8,11),(4501,8,12),(1959,9,9),(5870,9,10),(6210,9,11),(4424,9,12),(0x159c24,9,36),(0x8ef84,9,43),(13814,9,56),(2394,10,10),(3730,10,11),(5711,10,12),(2639,11,11),(6460,11,12),(0x2fe35,11,47),(0x22c8e3,11,49),(0xe26b7,11,53),(2230,12,12),(0x3a79d,13,55),(4763,14,29),(44366,16,55),(0x1f642a,17,34),(0x15d972,17,36),(15861,17,39),(0x9fbd1,17,54),(0x44bfb,18,29),(37473,18,43),(52986,18,53),(0x4b1e3,18,57),(0x3bf9c,19,47),(0x1f78e,19,55),(0x29d3c,20,55),(59565,22,56),(0x41ae7,24,47),(0x4c27c,24,54),(0x235bf,24,55),(0x490b5,24,56),(0x980f7,25,55),(0x469e9,26,47),(49806,26,56),(11956,27,57),(40051,28,56),(0x4db81,29,35),(21235,29,47),(0x3313d,29,50),(60829,29,52),(0x81874,29,53),(0xfcaae,31,35),(0x2e68a,31,56),(0x36a81,31,57),(0x9856f,34,35),(0x561b4,34,47),(0x2ac41e,34,49),(0x2c9d12,34,53),(0x6383b,34,56),(0x4138e1,35,36),(45952,35,39),(0x1be168,36,53),(47715,39,49),(10997,39,53),(94689,39,55),(2755,39,57),(25985,40,55),(0x17c918,43,53),(0x32097,43,55),(0x9b2c3,43,57),(0x21a2ff,47,51),(0x22e5f,47,57),(0x758ef,48,56),(0x165604,49,54),(0xfe1d4,50,56),(0x83357,51,53),(0x86178,53,54),(0x10aa00,53,56),(0x550af,53,57),(0x20959,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(83696,![0,3,4,0,3,-2,-2,-1,0,-1,-3,2,0]),(1489,![33,-5,-11,1,9,8,-9,-20,-4,-40,25,40,-35]),(1364,![4,40,23,0,0,-14,-12,-18,-11,8,-13,15,32]),(526,![1,-6,-21,0,3,-28,40,10,1,-4,-7,-13,36]),(1186,![10,2,5,0,-22,11,-16,10,-7,8,9,-40,16]),(1282,![40,1,-7,0,0,-18,-7,-4,2,-10,17,4,-6])]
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
theorem conclusion : AffineWireTree.Solves t15001 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15001

namespace W113Vega13.C00.N15004
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15004
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15004.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x5ef93,0x110102000110,[.raw 2 0x35dffd7 25 0x1360205380a370f35052e052b0a23041a0219041214031415]⟩,⟨2,0x2233c,0x110102001110,[.raw 2 0x35dff57 12 0x13302013801370135020c08]⟩,⟨2,240,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2c6b4,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012c020304]⟩,⟨2,0x1f377,0x20110101100,[.raw 2 0x3fd775f 16 0x135022202030601380131012e020b08]⟩,⟨2,37029,0x1021010000111,[.raw 2 0x1f77fd5 25 0x13102193a1938053714351e2e1e231e220220021c06122315]⟩,⟨2,44411,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13502220203060138020c020b06]⟩,⟨2,16922,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,62492,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15004.length) := [(5062,0,0),(8414,0,1),(10598,0,2),(8254,0,3),(9218,0,4),(9749,0,5),(6765,0,6),(8652,0,7),(11430,0,8),(8765,0,9),(10370,0,10),(8038,0,11),(8026,0,12),(0x7c37e,0,29),(0xdaed2,0,34),(4576,1,1),(10342,1,2),(8628,1,3),(8662,1,4),(10667,1,5),(8933,1,6),(9150,1,7),(9370,1,8),(8417,1,9),(9728,1,10),(8950,1,11),(7950,1,12),(4828,2,2),(9156,2,3),(8732,2,4),(8601,2,5),(9965,2,6),(8672,2,7),(8689,2,8),(10206,2,9),(9376,2,10),(9810,2,11),(10396,2,12),(0x1a6b3d,2,34),(0x35eafd,2,58),(5234,3,3),(9824,3,4),(9550,3,5),(9486,3,6),(10000,3,7),(9589,3,8),(8684,3,9),(8868,3,10),(10418,3,11),(8930,3,12),(0xae42ca,3,34),(0x217721,3,46),(0x1e6609,3,58),(4719,4,4),(9256,4,5),(10196,4,6),(9836,4,7),(9411,4,8),(9592,4,9),(8804,4,10),(9192,4,11),(9570,4,12),(4424,5,5),(10667,5,6),(8936,5,7),(7801,5,8),(10273,5,9),(9039,5,10),(9466,5,11),(11191,5,12),(4413,6,6),(10065,6,7),(9035,6,8),(7745,6,9),(8800,6,10),(10419,6,11),(7842,6,12),(5230,7,7),(8914,7,8),(9206,7,9),(8784,7,10),(10226,7,11),(8790,7,12),(5112,8,8),(10502,8,9),(9653,8,10),(8907,8,11),(10560,8,12),(0x19c13a,8,52),(4260,9,9),(9545,9,10),(8843,9,11),(8260,9,12),(0xbccc2,9,36),(5175,10,10),(8196,10,11),(9158,10,12),(6032,11,11),(8862,11,12),(4516,12,12),(42849,17,34),(0x3dfda,17,36),(0x574d4,17,58),(42040,18,24),(0x1f1d6,18,46),(43351,18,47),(0x29cfd,18,53),(0x2a215,19,49),(0x38b5c,23,52),(67467,24,36),(0x74c90,24,54),(0x1e894,24,55),(0x5789b,25,35),(0x84978,25,55),(0xe0211,26,34),(0x40bbe,26,46),(0x3a8ca,26,47),(0x78124,26,54),(0x5b5bd,29,35),(63203,29,49),(7199,29,52),(0x236e3,29,55),(80774,31,52),(0x18f2e,33,47),(0x3c84f0,34,35),(0x1c2f47,34,44),(0x10eb64,34,50),(0x59dd8d,34,53),(0x32dfa0,34,55),(0x79daf9,35,36),(0x21b82,35,46),(0x232251,35,56),(0x489311,35,58),(0x9b473,36,46),(0x4a187,36,49),(0x1a643,36,52),(0xee416,36,53),(0x41aca,43,49),(0x3029c,43,52),(0x102d99,43,53),(0x24b8f9,43,55),(0x33d99,43,56),(0x1234c9,44,46),(0x99057,44,54),(0xaaa34,45,46),(0x725a1,46,47),(0xf460f,46,50),(0x1cba9,46,53),(0x4a888,46,55),(0x6b52c,46,56),(0x8462c,47,47),(0x7bfa0,47,51),(0xd7f10,47,54),(0xb9910,47,56),(0x5ce03,49,54),(0x1dd286,49,58),(0x1fce35,50,58),(0x9003b,52,53),(50206,52,54),(0x6555c,52,56),(0xa705e,53,54),(0xc4495,53,58),(0x27259,55,55),(0x81f1f,55,56),(0xf05fc,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(130,![7,12,40,-7,13,-5,-24,-24,4,-4,-8,29,16]),(256,![40,-13,-5,-9,3,-27,-21,2,32,16,9,-18,-5]),(108,![0,2,0,-40,0,23,-1,-16,-10,17,-11,-36,32]),(1925,![12,3,28,-2,-19,3,-28,-20,18,1,3,40,14]),(479,![38,39,-16,2,0,-40,22,-8,-27,31,2,8,36]),(266,![17,-8,-6,-1,-6,7,-14,-21,18,4,17,-40,18]),(1174,![16,-13,-31,8,-23,-3,40,9,-3,20,1,-31,10]),(1738,![30,40,15,-29,-20,-10,-8,-20,-18,8,29,-20,-10])]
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
theorem conclusion : AffineWireTree.Solves t15004 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15004

namespace W113Vega13.C00.N15007
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15007
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15007.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x138ae4b57c8501838,0x110102000110,[.raw 2 0x35dffd7 23 0x136021e3a05370535192f01280a1a02190a1746033c13]⟩,⟨2,0x4e2ddf76c227ca21a,0x110101000210,[.raw 2 0x35ddff7 21 0x13602053c053a05370532052f041a041802160f11]⟩,⟨2,0x3510f63422ac7413e,0x110101001210,[.raw 2 0x35ddf77 25 0x133020a3c053b053a05370531052f0a22041a021904180f15]⟩,⟨2,0x110724b9ff0afe7fa,0x10110201100,[.raw 2 0x3dd7f5f 16 0x1350222020306013801370136020c08]⟩,⟨2,0x240a12f93eb9c00e0,0x110110201100,[.raw 2 0x35d7f5f 14 0x137013501330222080138020c04]⟩,⟨2,0x9c659b35166b8f00,0x10110201110,[.raw 2 0x3dd7f57 16 0x13502220203020108013a0137013606]⟩,⟨2,0x4a4bf952e421b664,0x110110001112,[.raw 2 0x35d7f57 6 0x13902013a02]⟩,⟨2,0x8c49248765c25da2,0x1020110101100,[.raw 2 0x1fd775f 20 0x1350222020c020308013b01380137013301310a]⟩,⟨2,0x14567be4f0babb7d0,0x1001101211001,[.raw 2 0x1f5dd7d 25 0x53a053805330532052b0a240418021604120f13012f022204]⟩,⟨2,0x1cd5b9c504719690c,0x121001010011,[.raw 2 0x377ddf5 20 0x13b01380137013301310a01350222020c020308]⟩,⟨2,0xfeb924ba908cb906,0x1011010001211,[.raw 2 0x1d77f75 8 0x131020304012c02]⟩,⟨2,0xa73c92b012da171c,0x1021101010001,[.raw 2 0x1f5ddfd 33 0x53c053b0f3a05320a31052e052b0a24041d041802140a031419012f0222020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15007.length) := [(0x4422f4d57001708eb8,1,47),(0x62faf1822e707d6e8,3,20),(0x1dfbd11c9851e61e50,3,24),(0x28a3bcc6918246ab0,3,27),(0x89d8386ed13edae1c,3,29),(0xc752caa7b21d9f298,3,31),(0x1177f05a14d63475c,3,39),(0xc91a823f564fa678,3,40),(0x15d59d03d07bf3812,3,41),(0x1a53c39a24842acf96,3,57),(0xca8f0eb32e182f0a0,9,29),(0x36872beebcb0dbb6,14,49),(0xd8110886c2597fc8,15,34),(0x29dcd1e110a3296c2,15,59),(0xc0df32957bdd56434,16,35),(0x15b5d3088af8c306c,16,47),(0x85815bae05aa9946,16,51),(0x36402cd1ee2e7152a,16,60),(0xaa4ab176415c125d8,17,54),(0x65ecc24da62f260f6,17,57),(0x1f20fbce75c9616ac,18,18),(0x440afbb5321dfad26,20,59),(0x159b7fb46fef73ed0,20,60),(0x35bb7a6d4d366c514,22,36),(0x1536e1b84450f6f4d0,22,57),(0x5fbe87eb3c2ace68,24,24),(0x33b71d54fe9b66674,24,26),(0x17b6ca560cda46238,24,29),(0x1397ed9a1b8272a724,24,34),(0x8b08ff6e3c9fb6b56,24,49),(0x50d19b324cf7cc50e,24,55),(0x9904e8e41ca4e4e18,24,59),(0x914b3f78e76434f86,24,60),(0xf0661647a1901964,25,34),(0x34b743e847d87a0a8,26,29),(0x3759ef15d3f710d9a,26,49),(0x8717f761d6cb73b0a,26,54),(0xb7d101991f060e152,26,55),(0xe73f1f11c8bcd7e6,26,59),(0x26446ff05804380c8,28,59),(0x9e5380d29a8cdfdce,29,47),(0x3907bd4982f884fb8,29,49),(0x4a5ce93da4cb67a82,29,55),(0x184f25b634d842360,29,56),(0x650d16caedcb6c4d2,29,58),(0x7bfacea21e274688e,29,59),(0xc4583a36104428a32,29,60),(0x195d1645e81c6b9a64,31,59),(0x39a2c69c92f6d589a,33,49),(0x31f1f08e2e4b1768a,33,59),(0x13f3c7073b629b20e,34,38),(0x6043daea5f998d114,34,53),(0x2e53228510a5a21e,35,39),(0x25f4828d1d8dd70094,35,57),(0x295f5617e6143fa02,36,58),(0x27484e13e859f66608,36,60),(0xa1fe3c75b0098c44,38,59),(0x180b56926d00048,39,39),(0x5d910aa2e714cc2d,39,43),(0x62988117fcb911b6,39,47),(0x2b51325c0c86bee4,39,51),(0xbf3fa54198fe64eb,39,53),(0xe36fae5f4a19791a,39,58),(0x38a268f87678e634,39,60),(0x3994e904675627a0,40,59),(0x28284f2a7ca79c09d,43,43),(0x5a775caafec6ba718,43,53),(0xab5ae1de1e3b45982,43,56),(0x6371424b4e8640b3c,43,60),(0x8a2509be97c5e909b,46,55),(0x24da164348c321eda,47,47),(0x9a0efc4e05427e6b8,47,57),(0x6144c06ee18196635,49,49),(0xd735665ae3b4bd027,49,55),(0xf9f51e4cd1309a900,54,55),(0x7fcb80a29427a43bf,55,55),(0xa8e9780a634aff9e8,55,57),(0x9c1006010150d2e47,56,56),(0x2ab20d0c702d7c856,57,59),(0x15e31fba510767647c,57,60)]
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
theorem conclusion : AffineWireTree.Solves t15007 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15007

namespace W113Vega13.C00.N15008
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15008
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15008.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x38e4887e9743267fe74,0x110102001110,[.raw 2 0x35dff57 22 0x13302413a28374135192c0328141a24190a0e01b411]⟩,⟨2,0x78989871ebcc0e000fc,0x110101000120,[.raw 2 0x35ddfdf 8 0x13602013c020004]⟩,⟨2,0x1c125abf0b184658600,0x210101000110,[.raw 2 0x3dddfd7 6 0x13602013702]⟩,⟨2,0x1adeefb52e28e9a8f34,0x1001102110001,[.raw 2 0x1f5f5fd 31 0x5f3a0538053505310a30012a5a24101d1018041706140a127319012f020304]⟩,⟨2,0x1ce37a035a6b8e81ebc,0x1001102111001,[.raw 2 0x1f5f57d 23 0x53a053805330532052b0a240418021604120f13012f02]⟩,⟨2,0x2713af9482b5d4b5bac,0x120101011001,[.raw 2 0x37ddd7d 29 0x13202193c193b1e3a05364b311e2f142c012732233c22021814146919]⟩,⟨2,0x3434d3a493071f7a620,0x10121000110,[.raw 2 0x3dddfd7 27 0xf3c0539053814361e3505310a240221021f041902142817013702]⟩,⟨2,0x58dc35c9b7d6fb9a066,0x120101010001,[.raw 2 0x37dddfd 25 0x134021e3c0a3b05361431052f012708200218141602114115]⟩,⟨2,0x1eb297921d41012f1f4,0x110101020001,[.raw 2 0x35ddffd 23 0x13402283c1e360531052f012602201a1a021802114b13]⟩,⟨2,0x18d0dcf0aa00e8be272,0x1021010111001,[.raw 2 0x1f7757d 27 0xa3c233b053a0a3705350a34053201280a1a021814162d17013602]⟩,⟨2,0xa9bd642d334f680124,0x110120001111,[.raw 2 0x35dff55 14 0x13902013c013a0137013601350a]⟩,⟨2,0xa4aafd776dd0e49a6e,0x110012001110,[.raw 2 0x35f7f57 31 0x12f0203045f3a0538053505310a30012a5a24101d1018041706140a127319]⟩,⟨2,0xabfef47d62c31b5a6a,0x110110001121,[.raw 2 0x35d7f5d 10 0x13902013c013a013606]⟩,⟨2,0x238f7123e41d8c08534,0x1021010000111,[.raw 2 0x1f77fd5 27 0x13102143c193b0f382333053202281e241e231e220e200a035017]⟩,⟨2,0x1d2d6795b729bff4a4c,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012c020304]⟩,⟨2,0xee8c3bd4ca9b3d8f9e,0x1021010101110,[.raw 2 0x1f77757 25 0x1e3c0a3b05361431052f012708200218141602114115013402]⟩,⟨2,0x31f7d71e81ec639942e,0x10110201110,[.raw 2 0x3dd7f57 35 0x233c0a390f3828351e3305321e245a220220061f021808160214411b013a0137013606]⟩,⟨2,0x103c4806952365abaf2,0x110101020000,[.raw 2 0x35ddfff 20 0x13b02012a012901280127012614215a1a01af0f]⟩,⟨2,0x29eff47010056f09a5e,0x1001101210001,[.raw 2 0x1f5ddfd 33 0x5f3a0538053505310a30012a5a24101d1018041706140a127319012f0222020306]⟩,⟨2,0x69122198f0c388d194,0x121101011000,[.raw 2 0x375dd7f 14 0x13b020902030601310224022306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15008.length) := [(0x4786d76d22fc6834662,3,40),(0xacb7b623b0b119cd690,13,55),(0x1caa1f5177117cfa3c,14,18),(0xb793d29ca404142270a,14,49),(0x16eaade862019b653272,14,57),(0x32fca716a95fa4a63a2,16,49),(0x152781740e87cf22bcc,16,51),(0x4bd559cee1dca0faf98,17,18),(0x1ac08b51939ba2dd64c,17,57),(0x4961903a678dec612e,17,59),(0x669fa3f6e6a48fbed64,17,60),(0x4fe01ce4fac5286b46,18,38),(0xb9fe3541f967aa200d6,18,49),(0x161b6ab333e07d62d5a,18,55),(0x169518d4fad918536da,18,59),(0xf5960d056573e08ea6e,19,47),(0x2e480bb5480287f2bbc,19,49),(0xb88f25c6f4b4c7848a,19,55),(0x113f7d7a79007c3494bc,19,58),(0x271f1ba0d2670df4e0e,19,59),(0x2045b15dea1dabb3f6,22,57),(0x2ce850fb7de87ff6328,23,47),(0x2df9a2d9b7dd3d39c8,23,55),(0x1b897c986d24012b9de0,23,59),(0x1d478338e8c03a667f8,24,24),(0x17a7345b65280fb24090,24,54),(0x21d92660ac36dd6cbaa,25,47),(0x38cf19516f2946497b8,25,55),(0x57c5271dd4b755b5c0,25,56),(0x595c6a448100f6e4c50,25,58),(0x328bf139cb1cc2ea274,26,26),(0x138cd1b6a0872e9f2904,26,55),(0xeae78ff717e01669cf4,27,59),(0x4cb157a7ae0dd64b458,28,34),(0x8270744827c9807c670,29,35),(0xfc9b579041a8899d0b4,29,47),(0xcd6c80f416921cb940,29,58),(0x4a2550cc2f9f8895dc4,31,47),(0x189ab99f1158ce1722,31,49),(0x33beadfa8955b9d2644,31,59),(0xa46c551679fb663a2e8,31,60),(0x1a08778225819a3d76d0,32,36),(0x1c9a57c8048032398342,32,57),(0x5d135abd074bba17f08,32,59),(0x9c63a493820d02d0bfa,32,60),(0x2e8539cd0bab5d14dec,33,49),(0xc0f4c90338569075ba6,33,54),(0x160047c040e5f4b0dba8,33,59),(0x2f10db90a76bf1ff098,34,38),(0x26be556a4ccb0283db2,34,39),(0xd0bb1aee6e0aa216de,34,42),(0x104d8b84938729fea5,39,39),(0x3bf5e0e170be4684aa,39,43),(0x16e2750758b0cd97282,39,53),(0x69122198f0c388d194,39,56),(0x3b9272b440c8c1d6d0,40,43),(0x6f95d78237ba25b57a,40,53),(0x8c6ea4fc878bbc560,40,56),(0xf9aa2b1c0446dbe365,40,58),(0x86dda82e0cb9119396,40,59),(0x583c62250089862459,41,58),(0x5574e879b10b77729b,42,59),(0xca380dafe214b5d587e,43,43),(0x11fc355d079029020a4c,43,53),(0x18a9c6dc7ee57a085635,43,56),(0x196cfa600893f8cc5969,44,59),(0x149ff3df5d5c10b11e2a,45,60),(0x76d0edd026d627fe8b5,47,60),(0xb4cadb458d4b76fd3d7,49,57),(0x9d3de5f304ecad702b2,53,53),(0x6192c2c02aa15a8c396,53,56),(0x52162a3f7c18c2e3bba,56,56)]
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
theorem conclusion : AffineWireTree.Solves t15008 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15008

namespace W113Vega13.C00.N15010
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15010
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15010.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x14628a24,0x110102000110,[.raw 2 0x35dffd7 23 0x136021e3a05370535192f01280a1a02190a1746033c13]⟩,⟨2,0x8231cfb,0x110101010002,[.raw 2 0x35dddff 6 0x13402013b02]⟩,⟨2,0x8c70722,0x1001210101110,[.raw 2 0x1f77757 10 0x13c0209020306013402]⟩,⟨2,0x36c526b,0x1001010101112,[.raw 2 0x1f77757 6 0x13b02013402]⟩,⟨2,0x2c59c25,0x20110101100,[.raw 2 0x3fd775f 18 0x13502220203060138013701360131012e0a]⟩,⟨2,0x8102e62,0x1001101210001,[.raw 2 0x1f5ddfd 36 0x1913c029d3a3c355534012a16213a1d22181617181616144612039019012f0222020306]⟩,⟨2,0x73067d,0x110110201110,[.raw 2 0x35d7f57 21 0x539052f1422041e021d021802100a031411013a02]⟩,⟨2,0x3303109,0x1021010000111,[.raw 2 0x1f77fd5 16 0x131020138013701350133012e02220c]⟩,⟨2,0x3c41959,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012c020304]⟩,⟨2,0x51e862,0x1000210100110,[.raw 2 0x1ff77d7 8 0x13c020132020904]⟩,⟨2,0x52c58c,0x1000210101110,[.raw 2 0x1ff7757 10 0x13c0203040134020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15010.length) := [(0xf035a,0,0),(0x1e0299,0,1),(0x1e032a,0,2),(0x1e0296,0,3),(0x1e0471,0,4),(0x1dfe64,0,5),(0x1e0023,0,6),(0x1e0174,0,7),(0x1e0402,0,8),(0x1dfe99,0,9),(0x1e01ae,0,10),(0x1e0439,0,11),(0x1e0255,0,12),(0xf0008,1,1),(0x1e0143,1,2),(0x1e02e0,1,3),(0x1e0602,1,4),(0x1dfebd,1,5),(0x1e03ca,1,6),(0x1e040d,1,7),(0x1e0427,1,8),(0x1dfdce,1,9),(0x1e0011,1,10),(0x1e0278,1,11),(0x1e016a,1,12),(0x875d9654,1,47),(0xf0050,2,2),(0x1e0265,2,3),(0x1e01c8,2,4),(0x1e01ae,2,5),(0x1e036f,2,6),(0x1e030a,2,7),(0x1e024d,2,8),(0x1e00c0,2,9),(0x1e0262,2,10),(0x1e0129,2,11),(0x1e0167,2,12),(0xf0117,3,3),(0x1e0224,3,4),(0x1e01a1,3,5),(0x1e0194,3,6),(0x1e01c9,3,7),(0x1e0249,3,8),(0x1e018a,3,9),(0x1e0210,3,10),(0x1e0291,3,11),(0x4540575c,3,12),(0x2878c8e2,3,15),(0x11ead10d,3,16),(0x1609917,3,26),(0x6510ba0,3,49),(0x5b10bf0b,3,60),(0xf00e8,4,4),(0x1e011c,4,5),(0x1e01d0,4,6),(0x1dff94,4,7),(0x1e0077,4,8),(0x1e02e6,4,9),(0x1e0219,4,10),(0x1e0330,4,11),(0x1e042f,4,12),(0xf03b1,5,5),(0x1e01ed,5,6),(0x1e02c2,5,7),(0x1e0207,5,8),(0x1e00c6,5,9),(0x1e026c,5,10),(0x1e00fb,5,11),(0x1dff99,5,12),(0xf00b6,6,6),(0x1e00e9,6,7),(0x1e0159,6,8),(0x1e057e,6,9),(0x1e01d1,6,10),(0x1e02da,6,11),(0x1e0372,6,12),(0xf00e5,7,7),(0x1e00b3,7,8),(0x1e0610,7,9),(0x1e0322,7,10),(0x1e00d5,7,11),(0x1e033f,7,12),(0xf00ae,8,8),(0x1e02db,8,9),(0x1e02f4,8,10),(0x1e02a9,8,11),(0x1e02f2,8,12),(0xf02b1,9,9),(0x1e019b,9,10),(0x1dfefa,9,11),(0x1e0081,9,12),(0x500282e,9,43),(0x5e62fc3b,9,60),(0xf0130,10,10),(0x1e01a7,10,11),(0x1e00fd,10,12),(0xf0221,11,11),(0x1e021c,11,12),(0x4d01c7e,11,24),(0x4262f789,11,46),(0x662a8bdd,11,47),(0xf00ff,12,12),(0xde816ec,13,55),(0xb03401e,18,53),(0x22e316fd,20,55),(0x36137b7,24,29),(0x4e7e5456,24,34),(0x653750f,24,43),(0x380a67e,24,46),(0x215bbc36,24,47),(0x21ab5894,24,51),(0x15c64197,24,55),(0x5495ceb,24,57),(0x3d004551,24,60),(0x3b82d89,25,55),(0xd2ccca6,26,47),(0x1686efbb,29,47),(0x1c79a719,29,53),(0x17798f7d,29,58),(0x458c174c,34,47),(0x3a8341d9,34,49),(0xa3353a2d,34,51),(0x6147b442,34,53),(0x109e89a29,34,54),(0xae44728a,34,55),(0x9a718b7,34,59),(0x1dbaacc,35,55),(0x66d1021c,35,60),(0xc1f5b5,39,49),(0x165ed57,39,52),(0x2df59d,39,53),(0x1862320,39,55),(0x52b55e,39,56),(0x75446,39,57),(0x75d8bf,39,59),(0x1422415,40,55),(0x1c4b7850,43,55),(0x12c971cb,43,59),(0x19164abd,44,46),(0x1b7e6b23,44,54),(0x2a9cf16a,46,51),(0x3b608b66,46,53),(0xc9c8174,46,55),(0x8f05913,46,56),(0x43a46729,46,59),(0x109a8ed4,47,47),(0x5da13718,47,49),(0x9cba0da8,47,51),(0x300ce997,47,55),(0x3548d14c,47,59),(0x6914e33e,47,60),(0x3a7ecf7,49,57),(0x3e52bc98,49,60),(0x24e65562,51,53),(0x20c2e5cb,51,60),(0x1c1b9de4,52,54),(0x15465953,53,53),(0x1a60c0bf,53,54),(0x1287ee4c,54,57),(0x1bfd2087,55,55),(0x49d011a6,55,56),(0x2774d266,57,58),(0x57e4ecbc,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x53f5226,![3,-3,0,0,0,0,-2,0,3,-4,1,1,0]),(0x6383b,![40,13,8,0,-15,-37,-11,5,3,34,16,-7,9]),(0x1d4df3,![5,22,34,0,8,-7,-40,-18,7,-6,-3,24,12]),(0x14be90,![2,-38,3,0,-2,32,-15,-2,18,-40,9,14,-29]),(0x148e52,![0,8,14,0,-24,27,-30,16,-16,9,11,-40,-1]),(0x1a65b5,![15,40,3,-1,-26,-2,-8,-15,-22,38,11,-7,22]),(0x73790,![35,27,17,7,19,-23,-27,-19,9,-40,-7,28,12])]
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
theorem conclusion : AffineWireTree.Solves t15010 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15010

namespace W113Vega13.C00.N15013
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15013
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15013.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x7bd69,0x110102000110,[.raw 2 0x35dffd7 29 0x13602053c0f3a0a3705350f2f052e0a23041a02190c1702161e032d19]⟩,⟨2,21334,0x110101010002,[.raw 2 0x35dddff 6 0x13402013b02]⟩,⟨2,45922,0x20110101100,[.raw 2 0x3fd775f 18 0x13502220203060138013701360131012e0a]⟩,⟨2,0x1f05b,0x10110201100,[.raw 2 0x3dd7f5f 16 0x1350222020306013801370136020c08]⟩,⟨2,51857,0x1001101210001,[.raw 2 0x1f5ddfd 31 0x53b643a05350a30012a5a24121d10180417061408127317012f0222020306]⟩,⟨2,63112,0x1020110100100,[.raw 2 0x1fd77df 14 0x1350222020c06013e013c013806]⟩,⟨2,64947,0x1001010101112,[.raw 2 0x1f77757 6 0x13b02013402]⟩,⟨2,73468,0x1121001010011,[.raw 2 0x177ddf5 18 0x138013701360131012e0a01350222020306]⟩,⟨2,45053,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15013.length) := [(4391,0,0),(9154,0,1),(8458,0,2),(9131,0,3),(9019,0,4),(8567,0,5),(8578,0,6),(8665,0,7),(8395,0,8),(8339,0,9),(8992,0,10),(8903,0,11),(8235,0,12),(3728,1,1),(8486,1,2),(8811,1,3),(8473,1,4),(8721,1,5),(8758,1,6),(8325,1,7),(10089,1,8),(8205,1,9),(8808,1,10),(9143,1,11),(8773,1,12),(0x12050d,1,47),(0x2eee82,1,55),(4521,2,2),(8185,2,3),(8360,2,4),(8847,2,5),(8814,2,6),(8841,2,7),(8704,2,8),(9224,2,9),(8310,2,10),(8340,2,11),(9203,2,12),(4727,3,3),(9145,3,4),(8560,3,5),(8523,3,6),(8448,3,7),(8843,3,8),(7843,3,9),(9261,3,10),(9233,3,11),(7976,3,12),(0x1ae91,3,39),(0x692e4,3,46),(0x1d10f3,3,47),(0x189d5d,3,53),(0xe79b7,3,60),(0x114e79,3,61),(4439,4,4),(8599,4,5),(8623,4,6),(8479,4,7),(9088,4,8),(8156,4,9),(9023,4,10),(9107,4,11),(8355,4,12),(4388,5,5),(8701,5,6),(8788,5,7),(8589,5,8),(8891,5,9),(8531,5,10),(8533,5,11),(8830,5,12),(4357,6,6),(8779,6,7),(8563,6,8),(8911,6,9),(8566,6,10),(8551,6,11),(8821,6,12),(4337,7,7),(8941,7,8),(8853,7,9),(8527,7,10),(8615,7,11),(8964,7,12),(3626,8,8),(8904,8,9),(8797,8,10),(8423,8,11),(8335,8,12),(4761,9,9),(8053,9,10),(8189,9,11),(9537,9,12),(0x140320,9,47),(4576,10,10),(9093,10,11),(8147,10,12),(4495,11,11),(8113,11,12),(0x115367,11,24),(0x20dce4,11,34),(0x19afdf,11,54),(0xc6038,11,55),(0x2f704,11,62),(4675,12,12),(0x207c6,17,34),(0x32c9d,18,53),(0x33fd9,19,55),(30333,24,24),(3287,24,29),(0x97250,24,34),(0x36073,24,46),(0x47196,24,49),(77178,24,52),(0x3e597,24,53),(0xbbf57,24,54),(0xa2634,24,60),(0x4b13f,25,55),(0x8a3af,26,54),(0x9b57b,26,62),(0x3d936,29,47),(41185,29,49),(0x3f9b1,29,53),(0xfce5d,29,58),(0x3cfe1,29,59),(0x9c387,29,60),(0x2e5cd3,34,34),(0x269e7f,34,44),(0x3f375,34,49),(0x4985d,34,51),(0x514c8e,34,53),(0x1911e9,34,57),(0x35ec1f,34,59),(0x240d25,34,60),(0x279247,34,62),(40697,36,39),(0xa041c,36,53),(0x2862e,36,55),(0x3b448,36,60),(7553,39,58),(10806,39,59),(0x1a9b0,43,47),(0x91d1f,44,54),(0x5ee83,44,62),(0x8fc4e,46,53),(0xfa5b1,46,55),(0x780a2,46,57),(0x19486,46,62),(0xf182f,47,47),(0x3cd84,47,49),(53468,47,56),(0x2b674,47,59),(0x4fa46,49,49),(0xed08d,49,54),(0x97ee9,49,57),(0xb75d7,49,62),(88574,51,60),(0x19568e,52,54),(0xbc529,52,62),(0x6ce74,53,53),(0x12be39,53,61),(0x2cf939,54,54),(0xfeab9,54,57),(0x167b4b,54,62),(0x1195c1,55,61),(0xdcc04,57,60),(0x46f73,58,61),(0xbedc5,58,62),(0xe8efe,60,61),(0xd6178,60,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(93787,![2,1,4,-1,2,-2,-2,-2,1,0,-2,2,-1]),(907,![10,-38,-2,-2,-10,3,3,-9,40,-8,-1,9,8]),(396,![19,10,-25,37,22,-8,-8,-11,4,-40,28,26,-35])]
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
theorem conclusion : AffineWireTree.Solves t15013 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15013

namespace W113Vega13.C00.N15015
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15015
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15015.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x7861218a6e4156ced8c,0x110110201110,[.raw 2 0x35d7f57 21 0x539052f1422041e021d021802100a031411013a02]⟩,⟨2,0x64f92b2cc17daf7db2e,0x110102000110,[.raw 2 0x35dffd7 23 0x13602053e053a05370a2f052e021a061702160a031413]⟩,⟨2,0x5cfe62448dc632f00590,0x110101000210,[.raw 2 0x35ddff7 29 0x136020f3f0f3e053c0f3705350534041f081a06180416020f060e2819]⟩,⟨2,0x13120ac4560d2b8d7a56,0x10110200100,[.raw 2 0x3dd7fdf 14 0x135022204013801370133020c08]⟩,⟨2,0x4918f5243064751569f0,0x1000200111100,[.raw 2 0x1fff55f 8 0x13f02013d020904]⟩,⟨2,0x71343d65da871c7c9bae,0x1000100121100,[.raw 2 0x1fdf75f 25 0x13f020f3d143c462f022814221a1d181a04190618040d5515]⟩,⟨2,0xa3657f2b0b03d0b36236,0x1000100111200,[.raw 2 0x1fdf57f 24 0x13f02053e3c3c053b412f022a0a221c1b161a040e018713]⟩,⟨2,0x2b1777d4cd2ab5202734,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13f020904012d02]⟩,⟨2,0x247c5a0520d779973c16,0x10110200110,[.raw 2 0x3dd7fd7 14 0x1350222020106013a0137013306]⟩,⟨2,0x8ac65913453db52dd3a2,0x110112000110,[.raw 2 0x35d7fd7 19 0x53d1e361e2f01290a1f0c183c0d013a020304]⟩,⟨2,0x79b5b3e8b46dc881e868,0x110110001112,[.raw 2 0x35d7f57 6 0x13902013a02]⟩,⟨2,0xd890a02649086a657c28,0x20110101100,[.raw 2 0x3fd775f 18 0x13502220203060138013701360131012e0a]⟩,⟨2,0x1fcaee2434dcceac30d4a,0x120101010001,[.raw 2 0x37dddfd 31 0x13402143f0f3c0a380f31192f052e142b01273c22041a0418041428032d1b]⟩,⟨2,0xb0ab2b0ed2319f0916b6,0x1020110100100,[.raw 2 0x1fd77df 12 0x1350222020c06013c020104]⟩,⟨2,0x6a5d4db82a03b776fd42,0x210101000110,[.raw 2 0x3dddfd7 6 0x13602013702]⟩,⟨2,0x5c1c0f62e7234fc5a94c,0x1021010101110,[.raw 2 0x1f77757 31 0x143f0f3c0a380f31192f052e142b01273c22041a0418041428032d1b013402]⟩,⟨2,0x4dc5744a6a29aa13fd2a,0x101101211001,[.raw 2 0x375dd7d 27 0xa3e053905370533021e021d021804120f11013f012f012b022208]⟩,⟨2,0xdfed379fd31eb5103c7c,0x1001010111201,[.raw 2 0x1f7757d 29 0xf3f0f3e053c0f3705350534041f081a06180416020f060e2819013602]⟩,⟨2,0x16ece7beca42f0448956,0x1001012111001,[.raw 2 0x1f7757d 23 0x53e053a05370a2f052e021a061702160a031413013602]⟩,⟨2,0x8b69ae8f61cbe529060a,0x1101210001,[.raw 2 0x3f5ddfd 39 0x3c3f019b3e413d053b053905360535012a081f181d18180c140e12019b1b013b012f012e022208]⟩,⟨2,0x1d87878d1041ae9f4e36,0x1101211001,[.raw 2 0x3f5dd7d 31 0x53f143e053d05390533021d021802170214021214031417012f0222020c06]⟩,⟨2,0x3cd0b9526c4bf2c402e,0x1010010200110,[.raw 2 0x1df7fd7 27 0x13f012f012b0222080a3e053905370533021e021d021804120f11]⟩,⟨2,0x294c7138bcb2e145c800,0x10101000211,[.raw 2 0x3dddff5 20 0x13f013e013d013301310a013f0137012f020908]⟩,⟨2,0x1db1596acc90d564ea74,0x10112000110,[.raw 2 0x3dd7fd7 12 0x135020104013a0137013306]⟩,⟨2,0x1dfd9a7caff736c9126e,0x11101020011,[.raw 2 0x3d5dff5 25 0x53f053805350532052b061d021a02140f11013f0137012f06]⟩,⟨2,0x285d39b2a9d1cba88da8,0x111211000011,[.raw 2 0x3575ff5 8 0x13d020904013f02]⟩,⟨2,0xdad103aa046037e1f296,0x2111011000011,[.raw 2 0x3575ff5 10 0x1370136012b06013f02]⟩,⟨2,0x1e45c2a97e67044fbe34,0x10101020110,[.raw 2 0x3dddfd7 23 0x143f0538053505320f2f052b061d021a02140f13013702]⟩,⟨2,0x22c9a3d42e7c0945f12,0x1101100111200,[.raw 2 0x175f57f 20 0x13f01370136020908013f013e0139012f012b0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15015.length) := [(0x78bd96cc57a8c774e1e4,3,38),(0x327a24489e9c983cb11a,3,41),(0x344e9363395fb3d7a890,13,18),(0xb6c885eb03315b13b9e4,13,43),(0x1090dad8dbe76ccf094ee,13,46),(0x214427b2b8b59b168e68e,13,55),(0xbcf31d7e0cc936be3914,13,61),(0x275139fbd69e63c5094c4,14,49),(0x7e18fe0f249dd6680776,14,55),(0x115fc3c26656ae06497d8,15,63),(0xe834ca9f906aae631238,16,16),(0x13fb14432d233473f16d6,16,63),(0x13295a7d0f50835bd5904,17,18),(0x82506c9ebe76ae59f104,17,29),(0x2d4ec2233fdad368609ac,17,63),(0x524ebcb4afb60dee664c,18,29),(0x1ce3e4212242d3413c954,18,47),(0x8a5cf8f6b62cd381db9c,18,60),(0x1385b370b4e49ac4cfaac,19,47),(0xffdc9aa88e6f251ff12e,20,47),(0x34603705eb3e64037b41e,20,53),(0x16bc3bf5adb0cdf83b3c,20,62),(0x7780d9b8579dcae47b6,22,39),(0x269844add0984571c3caa,22,55),(0x2708f3a839abe7bc3ab38,22,59),(0x1b7fc625186507355c7d4,22,61),(0x926d3c9ebf8d8b7ef406,23,60),(0xf3bafe3303e929aa3af6,23,62),(0x225309a34ce6e43407c0,24,28),(0x733a0a7cbfbdce6ec2cc4,24,34),(0x206f025cb70904a4536,24,40),(0x236238ea088e58bdf019a,24,62),(0x93e4baef70254c8cce78,25,29),(0x10893a6633f42d6c5487a,25,43),(0x17c30d52a38cb9959e28c,26,55),(0x921b284ffedcb3d3ffd4,29,33),(0x589c8114b0481d2d6a5e,29,44),(0xfabb241f04c036d83d18,29,47),(0x10a8bf90afbc2d3a1621a,29,60),(0x2aef34c7e6ab16c6e5efe,31,47),(0x35375e6f315f1365eb30,31,49),(0xef0f8bbede2e74104580,31,60),(0x1c6ba4b1f716c7fa2269c,32,57),(0x33c1b6229dabeba0faf66,32,61),(0x9ef6cf464ea07a1915e,34,38),(0x829289e1686faa07c9d8,34,39),(0x5187726d1867fd5138b0,34,42),(0x13fb33fb2972836ec401,38,57),(0x342fbf898a17960c1abd,38,61),(0x43523aa8c0b286bc6dbd,38,63),(0x675cf3bfb6b74fe839f,39,39),(0x1339b916409ab501b8b2,39,43),(0x22e95d8885d084837a9a,39,47),(0x2e64d21f7cc5d5d3ad52,39,49),(0x3f355ef4818435715609,39,62),(0x8f1b0d47143d102e2a6,40,60),(0x2c37b407ee568c34358a,40,62),(0x3b65d58da6e100685a6c,41,62),(0x452c68b80e03aa5b4ec5,42,47),(0x2ba146097f55e71a281,42,49),(0x31c4a9ee42c196da3313,42,62),(0xec741d72405372056fd,46,46),(0x639552a4afd3dfbc8c0b3,60,61)]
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
theorem conclusion : AffineWireTree.Solves t15015 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15015

namespace W113Vega13.C00.N15016
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15016
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15016.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x17e142a0,0x110102000110,[.raw 2 0x35dffd7 23 0x13602053e053a05370a2f052e021a061702160a031413]⟩,⟨2,0x5680054,0x110101010002,[.raw 2 0x35dddff 6 0x13402013b02]⟩,⟨2,0x32ad621,0x1001101210001,[.raw 2 0x1f5ddfd 38 0xa3e01cd3a0a350a311930022a01be24221d22180a170e140413121201fa1b012f0222020306]⟩,⟨2,0x71ae38,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x775d3f5,0x110110201110,[.raw 2 0x35d7f57 21 0x539052f1422041e021d021802100a031411013a02]⟩,⟨2,0x3e513a7,0x10110201100,[.raw 2 0x3dd7f5f 16 0x1350222020306013801370136020c08]⟩,⟨2,0x43e6df3,0x1020110100100,[.raw 2 0x1fd77df 12 0x1350222020c06013c020104]⟩,⟨2,0xc09a51,0x1021101010001,[.raw 2 0x1f5ddfd 31 0x53e0a3a053505320f310a2e0a24041d0218021402121417012f0222020306]⟩,⟨2,0x8d2188,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012c020304]⟩,⟨2,0x5944ef,0x1011010000112,[.raw 2 0x1d77fd7 12 0x13102013e01370133022408]⟩,⟨2,0x17c3ce2,0x121001011011,[.raw 2 0x377dd75 12 0x13c02010401350222020c06]⟩,⟨2,0x7f86f79,0x1121001010011,[.raw 2 0x177ddf5 18 0x138013701360131012e0a01350222020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15016.length) := [(0x76bf9,0,0),(0xed87f,0,1),(0xed76f,0,2),(0xed931,0,3),(0xed82a,0,4),(0xed884,0,5),(0xed99c,0,6),(0xed824,0,7),(0xed7de,0,8),(0xed823,0,9),(0xed939,0,10),(0xed8a7,0,11),(0xed7bd,0,12),(0x76ca1,1,1),(0xeda80,1,2),(0xed770,1,3),(0xed813,1,4),(0xed986,1,5),(0xed5ea,1,6),(0xed9fd,1,7),(0xed925,1,8),(0xed7e2,1,9),(0xed7a4,1,10),(0xed860,1,11),(0xed8ca,1,12),(0x2cdd49b2,1,49),(0x76cf8,2,2),(0xed822,2,3),(0xed6b9,2,4),(0xedbee,2,5),(0xed54e,2,6),(0xedad7,2,7),(0xed74b,2,8),(0xed684,2,9),(0xed834,2,10),(0xed856,2,11),(0xed7e0,2,12),(0x76c25,3,3),(0xed957,3,4),(0xed6e9,3,5),(0xed987,3,6),(0xed795,3,7),(0xed95f,3,8),(0xed99a,3,9),(0xed844,3,10),(0xed878,3,11),(0xed8ea,3,12),(0x5029bee7,3,47),(0x1cad2f69,3,60),(0x1299d8bb2,3,63),(0x76cda,4,4),(0xed690,4,5),(0xedb16,4,6),(0xed73e,4,7),(0xed85e,4,8),(0xed945,4,9),(0xed8f3,4,10),(0xed8b3,4,11),(0xed7ff,4,12),(0x76d46,5,5),(0xed48a,5,6),(0xedac7,5,7),(0xed95d,5,8),(0xed760,5,9),(0xed7dc,5,10),(0xed889,5,11),(0xed92d,5,12),(0x76ea0,6,6),(0xed509,6,7),(0xed91d,6,8),(0xedafe,6,9),(0xed8e8,6,10),(0xed87d,6,11),(0xed8e1,6,12),(0x76d4c,7,7),(0xed832,7,8),(0xed6ed,7,9),(0xed7db,7,10),(0xed877,7,11),(0xed891,7,12),(0x76b77,8,8),(0xed7f7,8,9),(0xed8d5,8,10),(0xed853,8,11),(0xed7e1,8,12),(0x76c88,9,9),(0xed928,9,10),(0xed89a,9,11),(0xed822,9,12),(0x76c1c,10,10),(0xed854,10,11),(0xed8ec,10,12),(0x76c2c,11,11),(0xed88e,11,12),(0x124141ff7,11,54),(0x76c1b,12,12),(0x2706a25,13,55),(0x53bf6a5,15,55),(0xfc7bcd,16,53),(0x1660b243,16,55),(0x5557a81,18,34),(0x10e8833d,18,52),(0x41b2c86,18,54),(0xb76e303,19,55),(0x45963e9,24,46),(0x46f1ffe,24,47),(0x1cfa440,24,49),(0x3523ede,24,52),(0x5379660,24,53),(0x45de0148,24,54),(0x2a29950,24,55),(0x10f4db8b,24,58),(0x3be2b41d,24,60),(0x5c2ac5b,24,62),(0x4d15691e,26,54),(0x47cab6cb,26,55),(0xd69f43c,29,47),(0x18187f12,29,49),(0x11b52f35,29,53),(0x210571f1,29,54),(0x4379a59c,29,55),(0x13d20595,29,58),(0x15ce6f23,29,59),(0x1ba8e281,29,60),(0x105773d2,29,62),(0x2807254f,33,54),(0x1e6ebc78,34,34),(0x1f393125,34,36),(0xed85a0d7,34,51),(0xba3cc318,34,53),(0xadde52e9,34,54),(0x998a3b75,34,55),(0x640a5b0c,34,57),(0x29125414,34,59),(0x32e2872d,35,57),(0xb0065df0,36,53),(0x2b4001a8,36,55),(0xdf32022e,36,60),(0x2040db61,36,63),(0x5fcdd,39,47),(0x1c359ab,39,53),(0x1bf560c,39,57),(0x1e5ed6b,44,63),(0x10735dc1,46,51),(0x1abf4d27,46,54),(0x2f5feee9,46,55),(0x15331dfa,46,57),(0xe07918c,46,61),(0x8bd959d,46,62),(0x574daf8e,46,63),(0x3e0f9701,47,57),(0x742097eb,47,63),(0x2584da07,49,49),(0x4bc066e9,49,54),(0x1d7a8aa9,49,55),(0x398d4be3,49,57),(0x9465de,51,57),(0x375eb79b,51,60),(0x3d5fab69,52,54),(0x1964e29d,53,57),(0xb36a85b3,54,54),(0x6ef06c3,54,57),(0x197a2cf,55,55),(0x5782082d,57,60),(0xa892b66d,62,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x98dd6,![8,-28,-12,-2,-40,23,5,0,10,4,16,-1,-3]),(0x428c9,![23,-27,17,-20,9,-30,-1,-6,40,23,-9,1,16]),(0x4a925,![11,22,37,-4,40,-36,-16,-10,-8,-4,-19,0,19]),(0x14e6ebe1,![1,-2,0,1,1,1,-1,-1,4,-2,-1,0,-1]),(0x1aeb1b,![8,-21,-27,9,20,-31,40,-27,5,20,4,0,2])]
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
theorem conclusion : AffineWireTree.Solves t15016 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15016

namespace W113Vega13.C00.N15017
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15017
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15017.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x348ad4a73552df221b59d50,0x110101000211,[.raw 2 0x35ddff5 35 0x13a0139013606323d053c0f370a352d2f052e01280a220e1a0419161802160a03691b]⟩,⟨2,0x40586af8b2e4ff0cc285a20c,0x110101000210,[.raw 2 0x35ddff7 29 0x1360201af3d193a7d3764356434032a0228281f641a0a180a1602ac17]⟩,⟨2,0x120fb3f57f88937624e006b8,0x110112000110,[.raw 2 0x35d7fd7 27 0x643601af2f042901276424281f0a1d0a1b321802ac13013a020304]⟩,⟨2,0xe96ed976670557125fcc8e8,0x110110001112,[.raw 2 0x35d7f57 6 0x13902013a02]⟩,⟨2,0x1d878f766bb26d1e7052692a,0x20110101100,[.raw 2 0x3fd775f 18 0x13502220203060138013701360131012e0a]⟩,⟨2,0x4122948d8f569cd525aaeda,0x10110200110,[.raw 2 0x3dd7fd7 14 0x1350222020106013a0137013306]⟩,⟨2,0x2744147b5a1bcfe138fccd4e,0x10110201110,[.raw 2 0x3dd7f57 16 0x13502220203020108013a0137013606]⟩,⟨2,0x1f4226de502767f9283bfcb0,0x1021010101110,[.raw 2 0x1f77757 19 0x53d053c052f02190216041402100f0f013402]⟩,⟨2,0x27b331edbd57aa0f00509dd0,0x1000100111200,[.raw 2 0x1fdf57f 29 0x13d022404053d1e3c05380537232f052d012a121b0a1a0216020e5017]⟩,⟨2,0x66eea27954aa8a078f37280,0x1020010101110,[.raw 2 0x1ff7757 38 0x13d012f012b0224022202030c4b3d4b3c193932374b356434042a0128501d14180a12029317]⟩,⟨2,0x37106dbe0427f2ccbeba906,0x1000100121100,[.raw 2 0x1fdf75f 27 0x13d022404143c0f39462f022814221a1d121a0a190618040d5515]⟩,⟨2,0x20c2deec4ab20c712ad05d74,0x120101010001,[.raw 2 0x37dddfd 19 0x13402053d053c052f02190216041402100f0f]⟩,⟨2,0x38d87d685e783d06728fa826,0x110101020001,[.raw 2 0x35ddffd 23 0x13402053d053805370a2f052e041a0418021414011413]⟩,⟨2,0x2a3924b24ab02d15229e90a,0x1001100111200,[.raw 2 0x1f5f57f 31 0x1963d053b0539053605351430012a7824181d20180c140e1201af19012d02]⟩,⟨2,0xf69e13e52745b5dd72dfb82,0x1001010111201,[.raw 2 0x1f7757d 29 0x1af3d193a7d3764356434032a0228281f641a0a180a1602ac17013602]⟩,⟨2,0x4c02f9a681bc01724ec576c,0x10112000110,[.raw 2 0x3dd7fd7 12 0x135020104013a0137013306]⟩,⟨2,0x4f0699499e31dae3a9d945c,0x10112001110,[.raw 2 0x3dd7f57 14 0x1350203020106013a0137013606]⟩,⟨2,0x135f2e39f79afbd5f6055bba,0x110110200100,[.raw 2 0x35d7fdf 16 0x13701360135022208013b0138012e06]⟩,⟨2,0x10def591e952eada5a9e1c36,0x2111011000011,[.raw 2 0x3575ff5 12 0x1370136012b06013d022404]⟩,⟨2,0x59b4bf42f0265672d0f1426,0x1001010121100,[.raw 2 0x1f7775f 33 0x323d053c0f370a352d2f052e01280a220e1a0419161802160a03691b0134020104]⟩,⟨2,0x8eea8e76bb31d620f4999d8,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x13a020539052f1422041e021d021802100a031411]⟩,⟨2,0xc906d584e424057dfd18ca0,0x1001101210001,[.raw 2 0x1f5ddfd 31 0x53b643a05350a30012a5a24121d10180417061408127317012f0222020306]⟩,⟨2,0x5908c04fb1135be9e63aa36,0x1001012110001,[.raw 2 0x1f775fd 19 0x1e3a05370535192d01280c190a183c0f013302]⟩,⟨2,0xf99dc2923824a0cd9146912,0x121101010001,[.raw 2 0x375ddfd 38 0x4b3d4b3c193932374b356434042a0128501d14180a12029317013d012f012b0224022202030c]⟩,⟨2,0x1355a95a61fa1e3162a7e20,0x1101001210001,[.raw 2 0x177ddfd 16 0x13a0137013606013502220203020108]⟩,⟨2,0x384a447c11764a1fa95ce80,0x1020010100110,[.raw 2 0x1ff77d7 27 0x13d012f012b022402220a053c0532011d011b0118011401120a0f]⟩,⟨2,0x16ecbcefa85165c90d77c1cc,0x1101010121001,[.raw 2 0x177777d 29 0x13702143d0a38143505310a2f0a2e1e240a220221061d021a1e011919]⟩,⟨2,0x98361c41647c2132a059c76,0x1101002110001,[.raw 2 0x177f5fd 14 0x13a013701360601350203020106]⟩,⟨2,0xa7bf4eb4b335f058672b80,0x1121001010011,[.raw 2 0x177ddf5 18 0x138013701360131012e0a01350222020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15017.length) := [(0x7d93ee1b9a513896032208c,13,18),(0x24cb271c96c73d54209940a6,13,59),(0x6ac4c27be115452bb13a3dc,14,14),(0x46b4b5222f0dcffd4b8678c4,14,43),(0x23f0282d528213738490a10c,14,49),(0x5d7d8102572aa5014d26a9c,14,55),(0x5029e18e599e6cf91af4bdea,14,57),(0x72661d9b26842560ec9b9318,15,57),(0xa8a16de403b1468adc14c04,16,22),(0x562084d75b869e0fff9e2e44,16,61),(0x105ccd039dbef818ed059130,17,18),(0x1c703630a9cab1d145b48130,18,18),(0x35c70fa34a19a516111e4b5c,18,29),(0x180ec34b8df272f6a6b27530,18,58),(0x9c0336e1fb54045eaa8b258a,19,47),(0xbb8f4913f1fb359f5a0ca732,19,61),(0x3cb3904b3f72352db773e00,20,47),(0x5149b5b1e931a9ed370d638a,20,53),(0x22487e953317b076cdb448ae,22,43),(0x4d8c288912d39555c08f6c0,22,55),(0x6c42fb858aed8a6aeddf085a,22,57),(0x3f80b7ca7bb1f290d121d58,23,60),(0x80bfbb287a8731be93354f18,24,34),(0x3a7c94c908ea487eaaa14ed2,24,56),(0x5a776de40e0a4dd031c88c6,24,60),(0x108750da9ceff1d741bdcb1de,24,61),(0x10ccadcfa7959e08c5eac71c,25,25),(0x2ff1863e2e578f589e3c061c,25,43),(0x12d83c1cd8214e05ea17ef50,25,59),(0x56def5fe9abd3a0084166552,26,55),(0x737666a03f1838c0187ba684,28,53),(0x2810dc54a4e1e49a7c7ea5cc,29,29),(0x5ccb75e5a5e7de205049290,29,52),(0x5ce562780a22615c96cf623a,29,53),(0x210decd7a31a471a0dc40472,29,54),(0xaa74f560f8aa8900e48fd90,31,43),(0x10b590006784e993ae388920,31,46),(0x7f3d2f73a69558f63d781bda,31,47),(0xb5f3db880509046fa0eaa58,31,49),(0x7422c405bd37273289eac710,31,61),(0x6e63b89b1503e4291f5ecf70,32,36),(0x52d1e4de60c3f0b35e80502a,32,57),(0x3c2c0410345dc5228158611a,33,46),(0x59d43c0db3cd28091962dec6,33,54),(0x14f254ea35fdb5d9a53c92be,34,39),(0xcdd36467618741a4c3f4e7a,34,40),(0x8d44516b8584568425bef44,34,42),(0xc14be0c76710396a9294d50,35,39),(0x1a79e7abdd2366369aaa5622,36,38),(0x39fe39b87e9ac97cfe6a288,38,57),(0xd329179bbe4562bd0d3d1b,39,39),(0x220f9be7f57e3001adeece,39,40),(0x12e67acb485064c38c0b842,39,43),(0x34f8aba13ce7cf2b5e3c49f,39,47),(0xf91e001bfdca3b9fda76a69,39,53),(0x60237c056d3e2971c06c550,39,56),(0x3086c977c26c9bb5be0c39b,39,58),(0x33787c0516c8938a563c3a,40,40),(0x4dae3e586c429fab3f11659,40,53),(0x7d640aad84d67c0c501b72e,40,60),(0x709c17c8ab682e70a5fb96a,41,61),(0x691b49bf1dc99dab31dce3f,42,61),(0x44fe5360ed226e99b39b41a6,46,46)]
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
theorem conclusion : AffineWireTree.Solves t15017 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15017

namespace W113Vega13.C00.N15018
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15018
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15018.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,97647,0x110102000110,[.raw 2 0x35dffd7 27 0x1360228390a370535053201280e1f0c1a0219021702160a032d17]⟩,⟨2,80252,0x110101020001,[.raw 2 0x35ddffd 19 0x134020539052f021d041a021802100a030a0f]⟩,⟨2,0x2949d,0x120101010001,[.raw 2 0x37dddfd 29 0x134020a39053705330f2f052e0a22021d021a0218081606140a031e19]⟩,⟨2,0x1fecd,0x1001012111001,[.raw 2 0x1f7757d 27 0x28390a370535053201280e1f0c1a0219021702160a032d17013602]⟩,⟨2,17293,0x1001102111000,[.raw 2 0x1f5f57f 23 0xf3905330a24021d021802170214021214031413012d02]⟩,⟨2,92744,0x121101010001,[.raw 2 0x375ddfd 18 0x13402090401390131012f0224022204030c]⟩,⟨2,83095,0x1001010121110,[.raw 2 0x1f77757 19 0x539052f021d041a021802100a030a0f013402]⟩,⟨2,43918,0x1001102111001,[.raw 2 0x1f5f57d 25 0x53905380533053205310a2402180217021604120f15012f02]⟩,⟨2,6146,0x110012000111,[.raw 2 0x35f7fd5 23 0x12d020f3905330a24021d021802170214021214031413]⟩,⟨2,0x1dccc,0x110012001111,[.raw 2 0x35f7f55 23 0x12d0203040f3905350a24021d02180214021302121411]⟩,⟨2,11650,0x110112001111,[.raw 2 0x35d7f55 22 0x12a01290128012701261421461f141a01af11013902]⟩,⟨2,11772,0x1021010101110,[.raw 2 0x1f77757 29 0xa39053705330f2f052e0a22021d021a0218081606140a031e19013402]⟩,⟨2,28979,0x2110110001111,[.raw 2 0x35d7f55 12 0x13701330131022408013902]⟩,⟨2,9311,0x110110201110,[.raw 2 0x35d7f57 23 0x52f1422021f021e021d021802100a030f110139020004]⟩,⟨2,95248,0x10110201110,[.raw 2 0x3dd7f57 16 0x135022202030201080139020b020006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15018.length) := [(15867,0,0),(31045,0,1),(31308,0,2),(31514,0,3),(31797,0,4),(31453,0,5),(31289,0,6),(31302,0,7),(31527,0,8),(31440,0,9),(31438,0,10),(31232,0,11),(31399,0,12),(15821,1,1),(30816,1,2),(31616,1,3),(30460,1,4),(32143,1,5),(32114,1,6),(31894,1,7),(31434,1,8),(31981,1,9),(31473,1,10),(31109,1,11),(31265,1,12),(0x221b9a,1,49),(15372,2,2),(31475,2,3),(30402,2,4),(32010,2,5),(31798,2,6),(31598,2,7),(31633,2,8),(31972,2,9),(32164,2,10),(31167,2,11),(31459,2,12),(0x542549,3,3),(31394,3,4),(31415,3,5),(31522,3,6),(31379,3,7),(31443,3,8),(31490,3,9),(31524,3,10),(31551,3,11),(31478,3,12),(0xf82de,3,16),(25260,3,31),(0x9eb5b8,3,36),(52345,3,39),(0xa4514,3,51),(0x6e5b6d,3,53),(15338,4,4),(32018,4,5),(31700,4,6),(31566,4,7),(31469,4,8),(31918,4,9),(32192,4,10),(30870,4,11),(31244,4,12),(15597,5,5),(31366,5,6),(31480,5,7),(31335,5,8),(31207,5,9),(30865,5,10),(31698,5,11),(31482,5,12),(15781,6,6),(31616,6,7),(31352,6,8),(31326,6,9),(30923,6,10),(31587,6,11),(31434,6,12),(15768,7,7),(31431,7,8),(31468,7,9),(31070,7,10),(31553,7,11),(31455,7,12),(15761,8,8),(31407,8,9),(31588,8,10),(31576,8,11),(31573,8,12),(15607,9,9),(31025,9,10),(31697,9,11),(31504,9,12),(15762,10,10),(31894,10,11),(31731,10,12),(15687,11,11),(31502,11,12),(0xa7ae5,11,24),(15748,12,12),(8997,13,55),(0x23f7e,16,55),(74069,18,29),(0x8b1af,18,46),(0x84d41,18,47),(0x2a15c,18,55),(0x22693,18,57),(10733,19,24),(4999,20,55),(0x817fc,22,55),(0x7945b,23,55),(0x23c89,24,34),(0x3852d,24,36),(104,24,39),(1887,24,42),(42022,24,47),(0x39580,24,53),(0xcee21,24,54),(91314,24,56),(66005,24,57),(0x8c714,26,54),(0x7d330,26,55),(26017,27,47),(0x20cdb,27,57),(0x18b08,28,55),(11733,29,29),(0x7568a,29,52),(0x2e400,29,53),(0x39f9c,29,54),(41498,29,56),(0x2920c,29,57),(0x3849b,31,34),(0x860c4,31,46),(0x13afef,31,47),(0x839ae,31,49),(73582,32,55),(0x4cfb6,33,55),(0x61857f,34,36),(83370,34,39),(0x1609b6,34,43),(0x7dd4c,34,49),(0x28da1e,34,51),(0x2e81f3,34,53),(0x258878,34,54),(0x2ab959,34,55),(0x94b3b,36,46),(0x109e4a,36,49),(0x1b33be,36,53),(0x2b1bdb,36,57),(209,39,39),(37967,39,49),(40865,39,57),(0x83f25,43,49),(0xc6d69,43,53),(0x8cde9,43,57),(0xbc9c6,47,49),(0x5b398,47,54),(65220,49,49),(0x31f2e,50,55),(0x136cb2,52,54),(0x36d40,53,53),(0x1f1b47,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(708,![5,23,30,-2,40,-22,-14,-8,-4,-19,-24,14,4]),(2475,![1,-4,1,0,1,-2,-2,-2,1,-1,4,1,1]),(902,![9,-40,7,2,8,-17,-25,-21,13,-10,38,11,11]),(53574,![1,0,-1,0,-1,1,0,1,0,-4,0,-1,2]),(14699,![0,4,0,1,-2,3,-2,-3,-2,-1,2,4,-1])]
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
theorem conclusion : AffineWireTree.Solves t15018 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15018

namespace W113Vega13.C00.N15026
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15026
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15026.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x92c178d5769716c,0x110101002110,[.raw 2 0x35ddfd7 6 0x13302013602]⟩,⟨2,0x28c0ea91614a4c660,0x10010001211,[.raw 2 0x3df7f75 27 0x13c021e31052e232c0a250a22021d0219021804131211020d3c17]⟩,⟨2,0x7b773201c5860600,0x1010010000211,[.raw 2 0x1df7ff5 12 0x13d0201360133012c020908]⟩,⟨2,0x61142e57d0f36634,0x110121000110,[.raw 2 0x35ddfd7 19 0x5350a2f021f021d0218021302100f0f013602]⟩,⟨2,0x56a6aa7faccb0600,0x110102001110,[.raw 2 0x35dff57 27 0x1330232361e3514340a310a2c05251e23161906120611060e5517]⟩,⟨2,0x1474df2521fb0a000,0x110100201110,[.raw 2 0x35dff57 29 0x13302220432361e3514340a310a2c05251e23161906120611060e5517]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15026.length) := [(0x44b06de7d0bfa58e0,1,49),(0x109ac3019beefe45d0,1,53),(0x18ecc291bef0ff7c20,1,61),(0x89b76ea15c56bff0,9,39),(0x1305d90c22033b40e8,9,57),(0x2723578fea8dc74198,9,60),(0x5e2178b5db58a8c0,11,39),(0x10388a098f8538568,11,61),(0x5c8e53db165a8e38,13,24),(0x8d8314087f14a710,13,29),(0x68c627c49db002e8,14,24),(0x7a968ac0cc444340,15,29),(0x1d4998a3440428fb0,16,29),(0x63646f47e417e2660,16,34),(0x185ace76cf4dfd168,16,47),(0x151ed049424ed35d0,16,61),(0x439d0dd230f1b05d0,17,24),(0x43f7f46064cb3e3d0,17,29),(0x667ac3ff2df754690,17,34),(0x5e993832faf652e0,17,39),(0x4a72cc2a8c3bf7500,17,46),(0x5187e6ea9e3651278,17,47),(0x36282a8fcbfee3c00,17,60),(0x38eadae01b13c8c0,18,57),(0x268390c17e5198ed8,19,47),(0xe230599762d27b00,19,61),(0x9722ef9c34401e90,22,29),(0x845e12e31faa6e58,22,46),(0x1110ff8dffc15c678,24,34),(0x3ba82442086912938,24,35),(0x207cc33add8435a0,24,38),(0x30792841af3f8e60,24,44),(0x3505acfc4592fa58,24,49),(0x1b8bf398f1d80584,24,52),(0x121233f72db8b7b44,24,54),(0xc2850919335e4924,24,55),(0xb98aa9880ff8a950,24,61),(0x831b6189ee85db80,26,29),(0x69daf5137da619c00,26,34),(0x54666369c2e40001c,26,47),(0x2c3e9e9f32141b50,27,46),(0x88c11c92db1d8e70,28,46),(0x8cc8a550e2a3bc80,28,60),(0x1f53ad1383b1592f0,29,29),(0x88f6228c558752750,29,34),(0x4a27f614f58b2fe88,29,47),(0x29a8df17955c7188,29,49),(0x18fc032fc6026170,29,58),(0x1e61ed32f0dfd2ad0,30,34),(0x35dffcec83f30fd4,30,47),(0xf923549931266d30,31,34),(0x2867a5bab291037d0,31,46),(0x6a4e4d04abe106f8,32,46),(0xf6363a7e7d7a688c,32,47),(0x709b493256dd65b10,33,34),(0xce906ef56e59ca40,33,46),(0x1c557eac31b54a23a,33,47),(0x45d2c1ddf8d6ca08,34,38),(0xa416996f6ef7db90,34,39),(0x629fbdd52601870e8,34,58),(0x8f98b61f47ca8420,35,39),(0x43b38968e6b59b4f8,35,57),(0xb1966a47306d191a8,35,60),(0x23542146bced828a0,36,43),(0x3cccf9913bbcb68f0,36,53),(0x153d75fcdc35de3b0,36,61),(0x2dc16de52c0dac68,38,46),(0x25e8c4d14091dfb8,38,60),(0x472dcc6efb856650,39,46),(0x5a90c0feee7a2963,39,47),(0x44e61d6fcf61fd28,39,55),(0x175d73d71d8acd73c,46,55),(0x292591e0b833b8e14,46,58),(0x80f9de17a40bd9e34,46,60),(0x363cae7204bae7f7a,47,47),(0x57752b75c306bdee3,47,51),(0x1b4ec3b7c7c59517e,53,54),(0x7d1fe7e396b246cec,53,57),(0x184220ccd919447d4,53,58),(0x1204da9131d3ff690,54,55),(0x43b23533befe9cb00,54,57),(0x47b8b8034eada0458,55,57),(0x35026c3849b7fc6d4,55,58),(0xa04eb1ab26baa91dc,55,60),(0x3441ba5be695654e8,58,61),(0x3e9d07bb5ab989528,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t15026 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15026

namespace W113Vega13.C00.N15027
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15027
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15027.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x2a8c8,0x10010002111,[.raw 2 0x3df7fd5 8 0x13c02013d020c04]⟩,⟨2,77149,0x10010001211,[.raw 2 0x3df7f75 27 0x13c021e31052e232c0a250a22021d0219021804131211020d3c17]⟩,⟨2,0x2c37f,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13b02013d02]⟩,⟨2,0x1f4fd,0x1011012000011,[.raw 2 0x1d77ff5 21 0x12b020a3d143c052e142c02190212041102101911]⟩,⟨2,0x1f12c,0x20010001111,[.raw 2 0x3ff7f55 23 0x13c02053505310a2e05250a231422041d021904110f13]⟩,⟨2,0x4c273,0x110100201110,[.raw 2 0x35dff57 29 0x13302220432361e3514340a310a2c05251e23161906120611060e5517]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15027.length) := [(6187,0,0),(12679,0,1),(12676,0,2),(12421,0,3),(12736,0,4),(12753,0,5),(12661,0,6),(12310,0,7),(12511,0,8),(12390,0,9),(12600,0,10),(12097,0,11),(12541,0,12),(6601,1,1),(12863,1,2),(12860,1,3),(12523,1,4),(11915,1,5),(11889,1,6),(12675,1,7),(12594,1,8),(13345,1,9),(12327,1,10),(13656,1,11),(13656,1,12),(0x2205ad,1,47),(0xe9eb2,1,49),(0x39e0db,1,53),(6331,2,2),(12767,2,3),(12407,2,4),(12173,2,5),(12198,2,6),(12708,2,7),(12575,2,8),(13037,2,9),(12453,2,10),(13297,2,11),(13084,2,12),(6329,3,3),(12526,3,4),(12510,3,5),(12537,3,6),(12273,3,7),(12542,3,8),(12712,3,9),(12584,3,10),(12622,3,11),(12755,3,12),(6204,4,4),(12457,4,5),(12440,4,6),(12906,4,7),(12520,4,8),(12586,4,9),(12556,4,10),(12737,4,11),(12551,4,12),(6337,5,5),(12719,5,6),(12959,5,7),(12612,5,8),(12355,5,9),(12573,5,10),(12549,5,11),(11999,5,12),(6361,6,6),(12986,6,7),(12626,6,8),(12402,6,9),(12580,6,10),(12559,6,11),(12057,6,12),(5947,7,7),(12512,7,8),(11994,7,9),(12679,7,10),(11549,7,11),(12208,7,12),(6290,8,8),(12480,8,9),(12579,8,10),(12460,8,11),(12529,8,12),(6428,9,9),(12562,9,10),(12689,9,11),(13143,9,12),(0x212485,9,61),(6280,10,10),(12627,10,11),(12436,10,12),(6113,11,11),(13266,11,12),(0x5b3ae,11,34),(0x21e83,11,39),(0x1358bb,11,46),(6845,12,12),(0x6ee01,14,60),(14195,15,24),(0x3575c,15,34),(7800,15,46),(77141,15,47),(76,15,60),(0x13847b,16,34),(0x6e974,17,24),(0x4139d,17,29),(32841,17,39),(0x6d72f,17,47),(0x54790,20,34),(0x2de13,20,60),(67427,24,32),(0x10c5c1,24,35),(10150,24,38),(0x5087e,24,46),(0xf8cf8,24,49),(0x45c60,24,54),(0x2fc88,24,55),(0x23efd,24,56),(48304,24,58),(0x9b7f4,25,36),(0x45d83,26,29),(0xa8958,26,34),(0x75107,26,47),(0x4dcd8,27,46),(0x283cf,29,29),(0x24fa8d,29,34),(0x2dacd,29,35),(0x5e96a,29,44),(0x25e85,29,46),(0x34435,29,47),(0x7b919,29,49),(0x77b43,29,51),(0x22e4a,29,56),(0x88c38,29,58),(82254,31,46),(0x21de7,31,60),(42862,32,47),(0x10ee3a,33,34),(0x506cb,33,46),(0x52379,33,47),(0x2db9a,33,60),(0xebef0,34,44),(0x11864c,34,47),(0x4ba1b6,34,51),(0x3bf6d3,34,58),(0x15bb3b,34,61),(49541,35,39),(0x267fde,36,49),(0x20ff7a,36,53),(86802,38,60),(2754,39,44),(44979,39,49),(37257,39,52),(2092,39,55),(0x560f4,43,55),(0x5a11e,44,47),(0x7b0de,46,50),(0x1ad907,46,51),(0x954af,46,55),(0x162d34,46,61),(0x3cfec,47,47),(0x25c1d2,47,49),(0x27b03e,47,51),(0xceee7,48,60),(0x270e0d,49,57),(0x3d854,52,57),(0x3efc28,53,61),(0x81d87,54,57),(0xbe751,55,57),(0x23fee,55,61),(0x66e7f,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(42936,![2,-2,-2,1,-1,-1,-1,4,0,2,-1,4,0]),(189,![18,-24,-19,7,-13,-14,-14,40,4,15,-6,40,-1]),(208,![17,16,-13,-39,26,-11,-11,29,13,-40,-12,-12,32]),(1575,![3,-38,-20,-9,1,18,18,13,2,-23,4,-24,-40])]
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
theorem conclusion : AffineWireTree.Solves t15027 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15027

namespace W113Vega13.C00.N15030
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15030
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15030.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x462165d614cd28f828918,0x2010010000111,[.raw 2 0x3df7fd5 10 0x13d02013c0136013306]⟩,⟨2,0x582c75b05f9a13f95f6c,0x1020010000111,[.raw 2 0x1ff7fd5 29 0x13d02053e0a3c14360a351433052e1e230a22061d021c02180a091419]⟩,⟨2,0xd31bf85daba4ddbc07fc,0x110101001210,[.raw 2 0x35ddf77 10 0x1330201360131012c06]⟩,⟨2,0xfc4502af7e7e7c245628,0x110101002110,[.raw 2 0x35ddfd7 6 0x13302013602]⟩,⟨2,0x15a52b14025de06b1c3ec,0x110102001110,[.raw 2 0x35dff57 27 0x13302053c1e360f350a34052c0a230a19021502120211040e2d17]⟩,⟨2,0x165aaa3d1c90467f8f888,0x210010001111,[.raw 2 0x3df7f55 6 0x13a02013c02]⟩,⟨2,0x114d0a9be9a48da05a338,0x110121000110,[.raw 2 0x35ddfd7 29 0x5a3e733501a52f0229012714210a1f0a1b14182e130a1002b117013602]⟩,⟨2,0xf029ddab3a33c54cdbec,0x110201001110,[.raw 2 0x35fdf57 25 0x13302053d053c053905370f3605350a22021d041804131415]⟩,⟨2,0x101393c480435a4130df4,0x110101020110,[.raw 2 0x35ddfd7 27 0xf3d0a330a2f0a2e0f2c0a2302200a1d021a061814011e17013602]⟩,⟨2,0x131dcca02d5a4feeeb0d8,0x1010010000211,[.raw 2 0x1df7ff5 12 0x13d0201360133012c020908]⟩,⟨2,0x1d329eca6e276d5fda2c8,0x110120001110,[.raw 2 0x35dff57 27 0x13e02053c1e360f350a34052c0a230a19021502120211040e2d17]⟩,⟨2,0x1945ed7e00810e5506f34,0x100102111100,[.raw 2 0x37df55f 10 0x1360133012c06012b02]⟩,⟨2,0xf98f222c45fc904d9740,0x1001020111001,[.raw 2 0x1f7f57d 29 0x136025a3e733501a52f0229012714210a1f0a1b14182e130a1002b117]⟩,⟨2,0x235cba1d6e775a2caa20,0x1021010110001,[.raw 2 0x1f775fd 32 0x1963d193c643632351931192e0428012602ac236422461d281801c819013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15030.length) := [(0x460157113d994fea8c9e0,1,14),(0xf494333b8b4894d18b28,13,29),(0xbea55682e85a3400a8c0,14,25),(0x6521b53f75f419c13f78,14,29),(0x345a679745b3d96e372c,14,39),(0x18e626cf6bd9a38a342ac,14,61),(0x64571fefe36fb60c13b92,14,62),(0xae3ddcc57b309721cb70,17,19),(0x3239331b468859d0f8698,17,24),(0xd8d957efe5e073176388,17,46),(0x16ca331cae88676cd100c,17,51),(0x8fc1c7528dc39faa8024e,17,62),(0xe74ec6d88c9eb170fe48,18,18),(0x4dd5e72c1500b7878bbd8,18,60),(0x22b6883c38892257d388,19,39),(0x1bb52e20c4456525ceeb0,19,60),(0xc761bf348ced71b3ed708,20,35),(0x19eda80faab016ff48e24,20,44),(0x233a3bca27965d6c03a44,20,47),(0x3237470fec9c76e0e6f28,20,53),(0x1b52119b08b5051432b90,20,55),(0x264fe96d64b68fd5aed24,20,58),(0x36ce8800a309db1aaba40,21,29),(0x4897e64e2496eee743548,21,34),(0x10ed944426e1e1cf6bc48,21,61),(0x3836545381594996860c0,22,24),(0x563301ca362ffd68bbb54,22,61),(0x47a30d0777cfe49383086,22,62),(0x1b799b66430da70002d80,24,24),(0x152a7da604a691f0b5a40,24,26),(0x11d044944c7da534ee6a0,24,32),(0x1963a202bb9b5675aaac8,25,29),(0xc092adea9576e19df3800,25,35),(0x655582b50b85189f3ce48,25,47),(0x2384326e25bae4536cb68,26,29),(0x15f953d9c93203ec70edd8,26,34),(0x66e20c144770556c6e3b0,26,46),(0xb8bfbbfdde7b88a922f38,26,47),(0x8d50f2cf1e442e79d8cc,26,49),(0x324ab1b10f3db9d6264,26,61),(0x29dd7d127b902424d73b8,27,29),(0x859c0a853bd2dd4af0658,27,34),(0x4d1bd3e71708341e2c430,27,46),(0x18b9b41816adcad4b1286,27,62),(0x6d3349f905b2ebd3b17f0,28,34),(0x1d1e4583cc57d7bcbb7e4,28,57),(0x428cbbf0daa2427225686,28,62),(0x1794a5f524c1bffd54260,29,32),(0x10e59a755ea1d65ecbfb0,29,33),(0x2f1a6aa59abf0b302434,29,38),(0xc98b6fed94902296e3b8,30,34),(0x38d67724a4fdb816dc048,31,46),(0xae498e3945297f2058ed0,32,34),(0x61cdfbf9e60d207b608c4,32,47),(0x2e9f406b66a971c5b8108,32,51),(0xbbc23e04e9831b02c30,32,62),(0x188be239282279ae9f32d8,33,34),(0x6ea50d6358edd0a79b7ec,33,46),(0x8fb2b0b7bb78d35c5ef60,33,47),(0x12f1cc94611415619316,33,62),(0x1304585202be2fa11ee94,34,38),(0x247c8fd41d4f60edd114,35,41),(0xb89f7fe11e1d934eca7c,38,51),(0x2eea12015c8e3560dee2,38,61),(0xad7d28b94f6f2259fa5e,39,44),(0xaacead6926446e225ba0,39,47),(0x378455c9d4180ef758b4,39,51),(0x5ef97c2afe4c68f19a6,39,61),(0xa49ce020724d557a49f8,40,53),(0x14f1be1418663d713bfbe,40,54),(0x39ca623270c51572d24a,40,57),(0xcd3afe8ff03fd951ac4,40,61),(0x107b42dc8602487ab5404,41,61),(0x3f3c15e9fa33dfe7835e,42,51),(0x2f8d7f6b29d14e7cafcf4,44,46),(0x87d14f259c4ca252d3d0a,53,57),(0xeb5147df27230c4603713,55,62),(0x549409bf4b39d33664141,58,62)]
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
theorem conclusion : AffineWireTree.Solves t15030 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15030

namespace W113Vega13.C00.N15031
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15031
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15031.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x140e7caec9a65d1705a780,0x110101000112,[.raw 2 0x35ddfd7 29 0x143e0a3d053a05390f372333052c0a22021d021b021a04132319013602]⟩,⟨2,0xabb82350c6c6365450e11a,0x110101002110,[.raw 2 0x35ddfd7 6 0x13302013602]⟩,⟨2,0x6daaec139e51961dbc8282,0x110102001110,[.raw 2 0x35dff57 28 0x133027d3e323764361935322d192c01280426501914170a0e02de17]⟩,⟨2,0xa96171be77002c8f549962,0x2010010000111,[.raw 2 0x3df7fd5 10 0x13d02013c0136013306]⟩,⟨2,0x7fdb6bd3c1863edd013cb4,0x210010001111,[.raw 2 0x3df7f55 6 0x13a02013c02]⟩,⟨2,0x34f9397f462b20fbab7c04,0x1010010000211,[.raw 2 0x1df7ff5 12 0x13d0201360133012c020908]⟩,⟨2,0x29936e1e298faf7d09261a,0x110110201110,[.raw 2 0x35d7f57 17 0x53a0a22041e021d021802100f0d013e02]⟩,⟨2,0x1d167c8d9f0bbe491a2364,0x20110100100,[.raw 2 0x3fd77df 16 0x135022204013e013a012e020902010a]⟩,⟨2,0x7cfddad71b3f0df60afa06,0x110110201100,[.raw 2 0x35d7f5f 18 0x13c013a01360135013302220c013e020104]⟩,⟨2,0x6ab106d7d9e616d9d7caf8,0x1121001011001,[.raw 2 0x177dd7d 29 0x13e013a012e020908053d05390a350f33052f3222021d041904181413]⟩,⟨2,0x1f485255d6ad5f7bb63122,0x1001101210001,[.raw 2 0x1f5ddfd 33 0x1e3e0539053705350a240221021d0418041404130412231701360133012f022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15031.length) := [(0x76d5ee577b11b7bb2163de,13,61),(0x7bdc3cf18016338b18b560,14,29),(0x606029d282030385140ec2,14,46),(0x755a276e939b4c7a9226be,15,58),(0x193648a92a6a6a18e344a34,16,51),(0x7ac2ba3d57f4ef4e3c4b40,16,61),(0xebf212e402fbb01c215f0c,17,24),(0x277a619a9beccbbab08054,17,29),(0x1213d1c97b3274191bf5dd6,17,46),(0x1a41c8ceef73b735e621b4,18,18),(0x7ec33643268b403a00bea,18,39),(0x103c65bb800a250b7a5256,18,60),(0x6c0e1ee9bd1fef6f3eecc,19,19),(0x13ad46dbb9f3740425d5b1e,19,62),(0x716550c71ad55bd2b41998,20,24),(0x1ed1a1107c6b51d2b79e06,20,55),(0x2d56bf831e5a10bcc49ea86,20,58),(0x9a135ffaf77d864fec059c,21,29),(0x4830723b2ec802c352e12,21,47),(0x118b27d7122443541eeb5b4,22,24),(0x19f99d7b2990dbb7f1d1284,22,34),(0x84d957ea390e523c17fc8e,22,46),(0x1cdc6d3dd48b03b67bd2102,22,47),(0x27be89488ba065b6aa7b66,22,57),(0x392e31461d66d369ad52a6,22,58),(0xccb4b226df0290d89ceb9a,22,61),(0x1d7c03d7e409d77d03f2278,23,34),(0x7b70d51e1325a06568a8f8,24,32),(0x12dd6816bce2580cf7464f0,24,35),(0xe4a529fc0b1f38eae68f4,24,38),(0x9cd7662eb0d831d68300e,24,39),(0xac5cf27f0744ea25804860,24,46),(0x1ce4499130572c8479f0338,24,62),(0x683202cd641d97892af92,25,39),(0x8270212ec11fa91bc10c5e,25,62),(0xa36689615f3a492d479460,26,29),(0x26c240c595aa82b7b89d860,26,47),(0x15f69df23d165d21ea45908,26,61),(0x2b00164e73302381908580,27,29),(0x4e502db60135cff663b0a,27,39),(0x5d476c77d640705dbb4000,27,46),(0x1280121af61315becb1fc8,28,29),(0x17ba81fac311e925a44e008,28,34),(0xb73bb2cd08dc8e11662874,28,46),(0x95734b4236cc6346767472,28,57),(0x7d653914f8b18d88717500,29,31),(0x4e235791ee29c14e488a00,29,32),(0x69cc9863475423ae7c03cc,29,33),(0x12febb78fc83f7cf85c726,29,38),(0x58c7f16f05b8b9d20d2c6,29,39),(0x12a962b8d35a7e55318cd48,30,34),(0x24518de9133c312ce4a0388,30,47),(0x2adef9e132256fe27fcb134,31,34),(0xa8e4d64baa84fcd53d4c74,31,46),(0x267980c036a3b8152770df0,32,34),(0x26a1d2b19e91de0972034e,32,47),(0x28e1edab0068f92128b7ee,32,58),(0xc823a6c82f6db12deb8756,33,46),(0x182b8f4f0ffe50051f2a838,33,47),(0x66c8ec2470116a3feb27cc,34,42),(0x175d7d4f8a97eb1ac18ced0,35,57),(0x97bf2f52fba41460a26ff,38,46),(0x847e2642d0e942c8e94d1,38,51),(0x33a71597727f5138871df3,38,58),(0x11610590480752c5b1f737,39,47),(0x3bf6e8e4fece34346bba17,39,51),(0x211183e3874c69abe42271,39,53),(0x66a2944dafe40f7dc4e2e2,39,62),(0x1cb383d660c8195e7458cc,40,53),(0x311017c0cc6d17f1011b69,40,54),(0x34f15ca2678c95241f2629,40,58),(0x1cccffb996a8bfad88fd84,40,61),(0x7af16922f153420b89226,41,61),(0x9fd8e870827f758c9bff7,41,62),(0x19070bd5f1d1092e384ce3,42,51),(0x18afb4baa1cf4098a5f5fd8,44,51),(0x6b77d28bd3d177c03ac0db,46,55),(0x199d270228e6da40ec6c91b,47,47),(0x4eb3a4fc0de5db5646a46d2,53,57),(0x9ae5a792a80ff1445ac34d,55,59),(0x4a01c5cbe76232410f59c37,57,62)]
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
theorem conclusion : AffineWireTree.Solves t15031 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15031

namespace W113Vega13.C00.N15033
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15033
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15033.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1c711b44b2d6d1c8c,0x110101002110,[.raw 2 0x35ddfd7 6 0x13302013602]⟩,⟨2,0x816d5ecb2fdf6e50,0x110102001110,[.raw 2 0x35dff57 27 0x13302053c1e360f350a34052c0a230a19021502120211040e2d17]⟩,⟨2,0x3f21252f68853476,0x110101001210,[.raw 2 0x35ddf77 10 0x1330201360131012c06]⟩,⟨2,0xea21eb7246f75418,0x1010010001211,[.raw 2 0x1df7f75 8 0x13b02012c020904]⟩,⟨2,0x3b25aad5af62480e,0x2010010001111,[.raw 2 0x3df7f55 6 0x13b02013c02]⟩,⟨2,0x16db909f51eeaa24,0x1020010001111,[.raw 2 0x1ff7f55 25 0x13b020a3d0f3c1435052e012632232822121d021c02143715]⟩,⟨2,0x5b39afdced2146e6,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13b02013d02]⟩,⟨2,0x107bc6f086529c250,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102013d02]⟩,⟨2,0xdd95877a6f9e259a,0x210010001111,[.raw 2 0x3df7f55 6 0x13a02013c02]⟩,⟨2,0x107b40d908e6235f2,0x100102111100,[.raw 2 0x37df55f 10 0x1360133012c06012b02]⟩,⟨2,0xf46365c78e45756,0x1001020111001,[.raw 2 0x1f7f57d 29 0x136025a3e733501a52f0229012714210a1f0a1b14182e130a1002b117]⟩,⟨2,0x4bdd452df7c17c0e,0x100120111100,[.raw 2 0x37df55f 10 0x13e0136012c06012b02]⟩,⟨2,0xd4417deffe171ca2,0x110120001110,[.raw 2 0x35dff57 27 0x13e02053c1e360f350a34052c0a230a19021502120211040e2d17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15033.length) := [(0xf77fb231ef3580464,1,44),(0x112b205cf96b068f4,13,29),(0xc38f4254647ec8ce,14,59),(0x182646920e6f83466,14,62),(0xedca60969438dc50,17,24),(0x157311190d37ce864,17,46),(0x3b10e12295b71aea4,17,51),(0x362076af20203f464,17,62),(0x89c824f9fa0adbd0,19,19),(0x3000acc2829f1c0fe,19,49),(0x1e9e8cc18ff2d0010,19,60),(0xee905b20c1ed9dbc,20,35),(0x2afd0fa50506fe3ca,20,47),(0x199ec7e9ba8504d0e,20,53),(0xa882f8a399ce5c64,20,58),(0x552c9a22019d8bf4,21,29),(0x654027be078c5494c,21,34),(0x11eaefcea9b9ca332,21,59),(0x162928674e989562c,22,29),(0x2c02005aa20da58f6,22,53),(0x7a0d2a04316a270,23,53),(0xc5f7a6b883bf8d50,24,24),(0xb987213e972ea594,24,32),(0x17f6e832bb218c7ac,24,58),(0x135c52650865fea94,25,29),(0x1e195ffd996b8674c,25,34),(0xc613053668076bec,25,35),(0x3a0fbc59fcf4ae82,25,44),(0x6bdb9c2e2f8d9ed1c,25,47),(0x1fd2a963d81fa83d0,25,51),(0x2d25827bcd5a7139a,25,53),(0x319faf7a960adb3f8,25,59),(0x65986a7e107d1884,26,29),(0x148b12e46ddf7a1398,26,34),(0x48320a1f7a1aaf28e,26,46),(0x453539a6982419868,26,47),(0x358584b337fa7054c,26,49),(0x1926723db16eb3664,27,59),(0xb4a26429a10a0f88,28,29),(0x376e75af293d831f4,28,34),(0x167379a2553663886,28,46),(0x2b3a3d1cd1e76d81c,28,53),(0x27f9cb434821376d8,28,62),(0x5dd56943bee586c,29,29),(0x97ec79ff9b3a20a8,29,32),(0x7b89c74e8043ca4c,29,35),(0x1f00ba8a3f189d6f0,29,47),(0x5df6245f798bb29e4,31,34),(0x329da8bc30bbce61e,31,46),(0x84563e2fefb22c228,32,34),(0x7726c531d01c6e38,32,46),(0x81d0fdc6669db548,32,47),(0x348e14e6ba43e680,32,51),(0x2cc7dd3e424e3613c,32,62),(0x694a405a01f7bd99c,33,34),(0x174c4e5766fdab050,33,46),(0x2c09f0a4a80bd35da,33,47),(0xc8fd8253da85b12e,33,53),(0x241af756e4850626,34,38),(0x1d49ac7932c5f3ff,38,51),(0x1ee11901245d112b,39,44),(0x16234dac1bb81acf,40,53),(0x392eb78a42fe5844,40,54),(0x10617f1e032e1cdf,42,59),(0x1ea7c2736861f6f8e,44,46),(0x13e6f079e3409ac7b,46,55),(0x37d6250b9a295d3e3,46,58),(0x337df1d9dac378b75,47,47),(0xb8917e49c636a89e4,47,51),(0xb68a5a16518dd6fb1,49,62),(0x80f76159b6438c50,50,54),(0x67f8d08aeccad5354,52,57),(0x1248e5e83491c8368,53,57),(0x9689d4accc66def88,54,54),(0x1559d008b57274dcd,54,55),(0x23a3f8e1419529bd,55,55),(0x9f981f5e77bf9d2e6,55,62),(0x5f1dc626a4feaca32,58,62),(0x400271ba5e4e25a56,61,61)]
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
theorem conclusion : AffineWireTree.Solves t15033 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15033

namespace W113Vega13.C00.N15034
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15034
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15034.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1d99c271af11abf7a2284,0x10110201100,[.raw 2 0x3dd7f5f 18 0x13601350133022208013e013c013a020108]⟩,⟨2,0x129b565a55e9690a1822,0x1010010001112,[.raw 2 0x1df7f57 27 0x13b02143e193d053a05390f37052c0a22021d021b021a04132317]⟩,⟨2,0x2a328b65a68bc66f2098,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13b02013d02]⟩,⟨2,0xb3e9dee2f6880a322632,0x110102001110,[.raw 2 0x35dff57 28 0x133027d3e323764361935322d192c01280426501914170a0e02de17]⟩,⟨2,0x1c1e4ab6b9776d81e3bc4,0x110101002110,[.raw 2 0x35ddfd7 6 0x13302013602]⟩,⟨2,0x89a78621455587420310,0x110010001211,[.raw 2 0x35f7f75 29 0x13a02193e05350f330f31052e142c021d021908180414021302112319]⟩,⟨2,0xe1a7531c3dbeb6271e28,0x110010001112,[.raw 2 0x35f7f57 27 0x13a021e3e0539053705350a240221021d04180414041304122317]⟩,⟨2,0x633604498cfe069bbdce,0x110020001111,[.raw 2 0x35fff55 32 0x13a0201963d02933c03c23501962e1329062701f01901f0183c170a1109b015]⟩,⟨2,0x113fb7125299be8b311aa,0x210010001111,[.raw 2 0x3df7f55 6 0x13a02013c02]⟩,⟨2,0x55c39e911da03ca4c21e,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102013d02]⟩,⟨2,0x34b6bb8b7e76e03e9fd8,0x110110201100,[.raw 2 0x35d7f5f 33 0x1e3d233a193714362335052e01270a2346220820021802120a10551b013e020104]⟩,⟨2,0x34d3e4d7097211539908,0x120100111100,[.raw 2 0x37df55f 25 0xa3e0a3a05340a33052f052e1e220220021d06180f15012b02]⟩,⟨2,0xda8654053232b80111b6,0x1121001011001,[.raw 2 0x177dd7d 16 0x13e013a012e02090801350222020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15034.length) := [(0xace789e38d3db0393a0a,13,49),(0x6dc90464b0da03cea76a,13,51),(0x3139c9623dab3d589fd2,13,59),(0x1c34dc569b6de7b2359c2,14,51),(0x1ddfde268f627692362b6,15,59),(0x17b40a835fae3c2c96f80,16,49),(0x88d247b23790083f58390,16,51),(0x2d4f02ca2e341795774c2,16,62),(0x23cb5b75a22b507b129cc,17,24),(0xd18e6f1991d74daaea20,17,29),(0x1ffa56084078393c87c66,17,46),(0x128d4da41e50e80318f24,19,19),(0x26daff1e91ea0ed75c9a,19,49),(0x1d883b1e04f69b81fe27e,19,62),(0x134e9f03619aca5b5084,20,24),(0x6d63da199117133004bfe,20,53),(0x447112ab9af768a41136,20,55),(0x41f17884e32f5205abb5e,20,58),(0x444d97ca641488051ab2c,22,24),(0x1b66033e3a26d1d1bcc34,22,29),(0x240b1d310f9b0fbf2adf4,22,34),(0x300559794a4ef670c9952,22,46),(0x7fa4a590045318264430,22,47),(0x40877d7265547e28f7d10,22,58),(0xa82f7dffe7b20b2949b0,23,29),(0x8c3917cba69f74b24c660,23,34),(0x1ff147b6be646eb5e4b0a,23,46),(0xb94ee51971daffc84760,24,29),(0x7edc1376720b98b26c40,24,32),(0x46b2479f589e70520a50c,24,35),(0x6f65255a3b40fd7b11e,24,38),(0x378b97f051f75ea4582,24,39),(0x4f3c9042c0a8f534b1502,24,46),(0x3c485f8dd42f353f23098,25,47),(0x1470040201044a6cd8810,25,49),(0x469fb4995492c71fe8b78,26,34),(0x42e0afc292793d019ff44,26,47),(0x24ba1be818edcd2bc7894,26,49),(0x81828b91cb391494cdf4,28,29),(0x1591a0c7c4ed0052cdff0,28,34),(0x321c43f5572361c976598,28,46),(0x34ea1a5722d6862c7fee,28,53),(0x504b82ffa0e60a5928ec,29,32),(0x1e0a49fc9d841a56b41a8,29,33),(0x1387a98bf0b8c4c1bafe,29,38),(0x2f7c523dee5959848708,29,42),(0x2c31bb594027611aaeec,29,53),(0x8455444ad6e658491c3b4,30,34),(0x1af86dc6bdaf68d9be482,30,47),(0x195563b1a982c4ad10884,31,34),(0x153d51d1835957451633e,31,47),(0x3dfd01e77394626c0a6e0,32,34),(0x2724b5696db589cc933b2,32,58),(0x1c3dcb4c5d0abd04ce668,33,46),(0x89409f84d152ab4fe3f46,33,47),(0xfa61efec53f9832c72c,34,41),(0xe4b61777abdf44bc45c2,34,42),(0x16a654a16666644f272d0,34,57),(0xae2257cbcb8cfeb940b,38,46),(0x42af71d74077be03d16,38,58),(0x252227722aebdd9871fd,39,43),(0x65fe3f821d64aaa7cc6b,39,47),(0x81177a9a383b5a5757a3,39,51),(0x393381c2483cc116197f,39,58),(0xde05ee9f621795e8cf2,39,61),(0x10cdff50dbd30b5d50767,39,62),(0x417ef5981979449811ea,40,53),(0x5001f4a0b785e4ef9dd2,40,54),(0x95e5e2950e2f27071cc0,40,58),(0x3878c821685483b90fac,41,59),(0x20b31095ed7b22d911678,43,43),(0x2a5aa37cc3b7e138acc21,46,53),(0x3faea49a6c79a234121f8,47,53),(0xe82a4eea7ae7b67191dd,53,54),(0xb44fb30f4de3ff691eb43,53,57),(0x42e8aba54161b59a5d736,53,58),(0x9f5a7fdbb143d503ceced,53,61),(0x764146853ae1db2cd3b8d,55,59),(0x11076ece72df2a6aee3d5b,57,62)]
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
theorem conclusion : AffineWireTree.Solves t15034 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15034

namespace W113Vega13.C00.N15036
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15036
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15036.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x55d0d900d92,0x110201001110,[.raw 2 0x35fdf57 12 0x13302013b01360131022408]⟩,⟨2,0x1cce3e5516f8,0x110101002110,[.raw 2 0x35ddfd7 6 0x13302013602]⟩,⟨2,0x4ebe8457470c,0x110101001210,[.raw 2 0x35ddf77 10 0x1330201360131012c06]⟩,⟨2,0x467cebeac650,0x210010000111,[.raw 2 0x3df7fd5 12 0x13c02013b01360133020c08]⟩,⟨2,0x40c05f2971c,0x110020000111,[.raw 2 0x35fffd5 32 0x13c02233b7836233555330f2f642e0427141e141d061c3c1942182e1702ac1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15036.length) := [(0x186b365913994,1,35),(0x134a35b290cf0,1,44),(0x3900a6c204eb4,1,47),(0x63b4f549a0134,1,49),(0x12b81cf582eec,1,53),(0x3e99e4a3b6fc,9,24),(0x96375df083c,14,29),(0x5860c9eb378c,14,34),(0x3ceb329135c,14,46),(0x2af4e7d54704,15,60),(0x15775aa9750,17,24),(0x3aae55a877d8,17,34),(0x69d24b551e8c,17,46),(0x382cf7e9ea28,18,29),(0x17478061e6c90,18,34),(0x26dcb2bd530,18,39),(0xc2d74b54a106,18,43),(0xc08981c6fae,18,46),(0xfe1f5e1f118,19,59),(0x8289d89cf498,20,35),(0x57bdd27bf56a,20,54),(0x5c84ffdb7eb0,21,34),(0x4b0f620c1a0e,21,46),(0x15cc8da65bc,22,29),(0x244bd29cef0e,22,46),(0x187f172aed2a,22,57),(0x5ae5392855b8,22,60),(0x2a5840a8dcf8,24,28),(0xf65a8a96f00,24,32),(0x1925e8707714,24,35),(0x102601c3a33cc,24,49),(0x573760f7f136,24,53),(0x4ebfc6e5a036,24,55),(0x53051f911370,24,59),(0x1356b68f9a664,25,34),(0xdc329f5dc894,25,47),(0x590941c9f308,25,51),(0x3cb8d747d1b0,25,59),(0x3f1a7fdd3cf0,26,29),(0x19196c6b45d30,26,34),(0x837e268c63c4,26,46),(0x2490bdd37c88,26,51),(0x314dcf4cc036,28,60),(0xc0917913cfc,29,33),(0x1812566f2dd58,29,35),(0x94b531428fe4,29,49),(0x410bcb67436,29,50),(0xebb5ebd0cc70,29,52),(0x367d275d3d76,29,53),(0x1c0029926892,29,58),(0x3f71113bc510,31,34),(0x812a80fdcbf0,32,34),(0x34e507b370ba,32,46),(0x3334d37aea8c,32,51),(0x7331458dd972,32,60),(0x72c9404a751e,33,46),(0x28ecbc88ecae,33,60),(0x2003e242c64e,34,38),(0x279a530bd98,34,42),(0x13bc628e0d14,35,39),(0x12d87fb3aedbc,35,57),(0x1c4728d837f,38,46),(0x18bcff39dfc6,39,49),(0x26bd7fda3cdf,39,51),(0x25091a439a52,39,52),(0x6fc3d1c1192,39,53),(0x5e9313c59536,43,57),(0x47bbae82afee,44,59),(0xb023b385c03c,46,52),(0x4637572c47df,46,53),(0x37b57a46978d,46,55),(0x3c233118b466,47,47),(0x1c7268e221c08,47,49),(0x1be1e0b22121,47,51),(0x6d5387405e91,49,54),(0x2e095c183123,49,57),(0x2b09b08b4aa1d,51,59),(0x175cc43f23eed,52,57),(0x18a0e6627e1b,52,60),(0xb569e46f34d,53,54),(0xadcf7d52f0a3,53,57),(0x969a3b5676f3,53,58),(0xd39da988ddd8,54,55),(0x3cc9cf92fa7e,54,58),(0xe9432045f991,55,60),(0x5e9313c59536,58,58)]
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
theorem conclusion : AffineWireTree.Solves t15036 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15036

namespace W113Vega13.C00.N15037
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15037
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15037.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3a648e106a51b2dc25126c,0x110102001110,[.raw 2 0x35dff57 30 0x13302053b693646351e342331052e232c0126462334191a120e0e01c819]⟩,⟨2,0x27403a4d828bf74a323fbc8,0x110101002110,[.raw 2 0x35ddfd7 6 0x13302013602]⟩,⟨2,0x4c0b4383e7955885be03998,0x120101010001,[.raw 2 0x37dddfd 14 0x13402023c013a0131012f02220a]⟩,⟨2,0x643472d3196962d11366ce,0x110121000110,[.raw 2 0x35ddfd7 19 0x5350a2f021f021d0218021302100f0f013602]⟩,⟨2,0x10cc8f7f1e9078890473cac,0x210010001111,[.raw 2 0x3df7f55 8 0x13a02013b020c04]⟩,⟨2,0xb79784de10c853dd39186,0x110020001111,[.raw 2 0x35fff55 29 0x13a024b3b0196354b2e04290228032701265a195a180a171e13039017]⟩,⟨2,0x8c30fc523948967a791c52,0x110010002111,[.raw 2 0x35f7fd5 6 0x13a02013c02]⟩,⟨2,0x11443ab73fe42291d6c8df0,0x1012010001111,[.raw 2 0x1df7f55 10 0x13c013a013106013b02]⟩,⟨2,0x1496d273914228c525a4340,0x1001020111001,[.raw 2 0x1f7f57d 19 0x1360205350a2f021f021d0218021302100f0f]⟩,⟨2,0xd0e45e9ddc7c955cb27f92,0x100102111100,[.raw 2 0x37df55f 10 0x13c013a012c06012b02]⟩,⟨2,0x695ebfbf7c266150ca847e,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13102013c013b013a06]⟩,⟨2,0x7de589651bee9edeb60b1c,0x1021010101110,[.raw 2 0x1f77757 14 0x23c013a0131012f02220a013402]⟩,⟨2,0x621f98cf75d3b981378c4e,0x110010200110,[.raw 2 0x35f7fd7 10 0x12f022204013c020004]⟩,⟨2,0x3de1b89dbc736844e77290,0x101101210000,[.raw 2 0x375ddff 14 0x13b02013c013a0131022402230a]⟩,⟨2,0x2112f6b69389557a2dfd0e,0x100120111100,[.raw 2 0x37df55f 21 0xf3b193a052e052c14240a23021908181411012b02]⟩,⟨2,0x9e3c86fccfec303bf8c04,0x1001101211001,[.raw 2 0x1f5dd7d 10 0x13c020004012f022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15037.length) := [(0x86fe7fde71d3c8192db7a6,1,42),(0x1580eac9b9f5577b0183608,13,55),(0xd639dcda5a1d2245a41040,14,29),(0x19682654e0be7afba2e180c,15,58),(0x14513c31b1a362a73d87a4c,16,17),(0x2db55d40239116660a93754,16,35),(0x386b3c11ec296a89d0e2588,16,51),(0x149283f1b9680248fb7aa5c,17,19),(0x58e28c6695227363d5d048,17,24),(0x7472f00daec8378d66c9b8,17,34),(0x8f74e98a19cf9a7f33e008,18,24),(0x56054c108a578105b35670,18,29),(0x49818b85ce4818cb9dfc318,18,34),(0x56da80affd1e9218b918a24,18,46),(0x16bad987d4d1040a9d47c46,18,47),(0x1897dce18020e00f046aa56,18,59),(0x7fc19cef093e885be5f266,19,19),(0x60cb8d233073bf00bf5ed4,19,25),(0x261fefa709d0b96386d8470,19,26),(0x13f1fb856359dafaddc19aa,19,29),(0x1fad9314e35c3b8830aded7,19,46),(0xacd66874667e3e94482f660,19,47),(0x2680502d6c6429ec29b737,19,49),(0x16822aa576a7af8c4686ea8,20,55),(0x422c1693a8ba3ba3554c98c,21,34),(0x25876d01773120adf373a2a,22,58),(0x2bbbe2c3284154ea3527c16,23,46),(0xdfb816485fa4ff56566878,24,24),(0x35c1107481d7ed95001f4ca,24,44),(0xafbaea8f6f8ec4a7a908d6,24,50),(0x3d5869d8b45ea75d203ed7c,24,52),(0x2dc598a18861fe9843ddee,24,53),(0xb00c511fae47d5c3fc2260,25,29),(0x3c15de391e877f166c23936,25,52),(0xfefaf5a9113595a9a4058c,26,46),(0x5087f9fa76f1d0171fff1b8,26,55),(0x87f1308c1dbe82e4f116ec,26,56),(0x348d9bd8f7fa708a2efcc8,29,31),(0x317104e8806e2e10a351b8,29,33),(0x3504e21aa8c9fc400ff2bbc,29,44),(0x6905d7d3a112e6d3106f00c,29,52),(0x1ff58072e25c50bc83110da,29,55),(0x9acb4ce130626cf92ec59c0,31,34),(0x32fbf69f05396d233e2b10c,31,46),(0x7a933571139fdc3681b4144,31,47),(0xa164c479da1b75ae541f56,31,49),(0xd1c2ea10d40c521f653b14,32,34),(0x3233971abd2df81413b27b0,32,36),(0x19ce5efc7b5b9c63506431a,32,58),(0x47e331723259147e4e4c596,33,46),(0x45d6615a088af88b4c93360,33,47),(0xb194121dbfd073769e258,34,39),(0xb1a86ad4055211f5dc70f4,34,42),(0x6ba2689aa45c76e277c3fe,35,39),(0xb011af5e7c56816eace2ec,36,38),(0x8c82731a3df2aaa8607bf9,38,58),(0x5a01cef5ccc03437c3bf5,39,39),(0x127c54e5906e06e153f48f5,39,49),(0x4953f06aaa19e0ed60088f,39,51),(0x93fc73b062446b680e8dcc,39,53),(0x686572ccbedd866cf79319,39,59),(0xaec58c732944f744d549d1,39,60),(0x2392c4d5191709d7a6dbc0,40,53),(0x5523707748d337af7283ce,40,54),(0x273dcc36abe320f8faadb,42,46),(0x4bc9992dc587216a457c1c9,43,43),(0x4e6f3299e32a8169102c2ee,44,46),(0x58ffb0c785b01039a997924,46,55),(0x7f738aab7c51c46b54b1b0e,47,48),(0x4784b11a199b8c54b3de72a,47,57),(0x9574c90e2153be44c23b1ed,49,56),(0xdc7f379c57cfe14f998c1a,53,54),(0x3e997deb82cef9d47032443,53,57),(0x4fb8ff5f95dc8516d69528a,54,55),(0x1804e48d964afcc23fbc278,59,60)]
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
theorem conclusion : AffineWireTree.Solves t15037 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15037

namespace W113Vega13.C00.N15038
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15038
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15038.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x2e5cface51eaaa06,0x110102001110,[.raw 2 0x35dff57 31 0x13302373a028e366e353734502c01283c230a2056190a151612360e039519]⟩,⟨2,0x3e630b7c78002c918,0x110101002110,[.raw 2 0x35ddfd7 6 0x13302013602]⟩,⟨2,0x59515b1966a02b6ce,0x120101010001,[.raw 2 0x37dddfd 16 0x13402013a023602330131012f02220c]⟩,⟨2,0xfbda7e3cfdaa2156,0x2110010001111,[.raw 2 0x35f7f55 6 0x13802013a02]⟩,⟨2,0x218b1746dd72e35fa,0x110210001111,[.raw 2 0x35f7f55 12 0x13701360133020108013a02]⟩,⟨2,0x272052be0918fd9a,0x1021010101110,[.raw 2 0x1f77757 16 0x13a023602330131012f02220c013402]⟩,⟨2,0x1bdc38a17c9abaeea,0x1001020111001,[.raw 2 0x1f7f57d 19 0x1360205350a2f021f021d0218021302100f0f]⟩,⟨2,0x109da9d589f6b224e,0x110010201110,[.raw 2 0x35f7f57 14 0x1360133012f022208013a020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15038.length) := [(0x8fdb0d3afb1ff161c,1,52),(0xe6ae3e619e1cae14,3,40),(0xe4b935bda87cc9a2,9,39),(0x18a14dbc74a69a18,11,14),(0x155acb9e04d381e64,11,21),(0x118c7ba7ce653370bc,11,26),(0x1493abaa4254635d3c,11,32),(0x22ba595d037d1040a,11,44),(0x10a78e33998a4396c4,11,49),(0x9db995b7112b1d34,14,29),(0x79f349a23c3a57ee8,14,34),(0xcef2fde0c58797d90,16,35),(0x49e8043586d8775f4,16,51),(0x134ac741fb3af504,17,19),(0x4855ae44eca27b078,17,36),(0x1b920c228c8b272b0,18,29),(0x594ec709d374cde40,18,34),(0x83d6a178748505b40,18,46),(0x15a171b6f734fa112,18,47),(0x1007f5da199cf071a,18,58),(0xd051222d7331af2c,19,29),(0x8e302cb337ebc7ee,19,44),(0x6637f1b6c03f97068,19,47),(0x264037eb92b2726d6,19,49),(0x1e775b180f26da942,20,51),(0x67f162ff0624eac50,20,55),(0x4ddf13f438208f4b6,22,54),(0x11410b7dd02f616bc,24,24),(0x21fb7b903ee0d6964,24,36),(0x15fb2f245c43f1906,24,44),(0x252192e6859cf0bf4,24,46),(0x4a9099481be97e6c8,24,51),(0x40e50ab1457e77a9c,24,52),(0x2e97e8ca0919a736e,24,55),(0x26e1ffb8a25ca4f64,24,58),(0xaf4d07f815e0964e,25,47),(0x3088c9f31b680398,26,29),(0x1df8d3cff575371de,26,47),(0x12a96230b9c86fcfe,26,55),(0x2f9264038b01647a2,26,56),(0x291294d0fab1efef0,27,34),(0xe30a9b07d617d59c,28,34),(0xcdf25d99157dab46,28,54),(0x20f1bbb482ded643c,29,33),(0x2f2866516f14cf0a2,29,44),(0x6460c7385b16d04d6,29,45),(0x54f5249889b7f6afc,29,52),(0x169bcdead2176ecb8,29,55),(0x5f73c55760b8181e2,29,56),(0x946ce8052f48a574c,31,34),(0x51e3be69cd977cac0,31,46),(0x4201b16a052523936,31,47),(0x5d1b5448ba73760a,33,46),(0x3eeb759d9c6df3a1a,33,47),(0x103f518b95b83bda2e,34,51),(0x80575d5e32a2cffe,35,39),(0xed3dcf39f8f760a2,35,56),(0xcd84efef6d4209088,35,57),(0x7decb7a6613e8c5,39,39),(0x69decf8d7b88d828,39,43),(0xcf348acaf679b0c6,39,49),(0xddff33ff4ca55599,39,51),(0x164d2510ad9b1109,40,54),(0x1601a0720bd0a36a,43,43),(0x6c00a5c29a32d67b7,44,46),(0x169a61459a3c53ec5,45,56),(0x2fcf52e950ac91c3e,46,50),(0x46c5a92dfd587e74b,46,53),(0x4b8cd8519cd881066,46,57),(0x1ca18e8af42c11f920,47,48),(0x904c699f6bd3500c6,47,55),(0x42d9c149ca867cb2d,47,56),(0xeb94d424ca430c107,47,57),(0xa1c54c906005c388,49,56),(0x3135a8c90d3d13ef2,49,57),(0x5fe079d9e996dbb5a,50,54),(0x9ba5b4c0450e0e042,51,53),(0x3cc801e2df7bd3736,51,58),(0x87a396eb2f993e10e,52,56),(0xc06a87d901051696c,53,54),(0x9ddacf9eca8017ee9,53,57),(0x1b78ee04304f2c476d,54,55),(0x214aa5120bb7a0c77,55,56),(0xeea16d5a71cc3c4b5,56,56)]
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
theorem conclusion : AffineWireTree.Solves t15038 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15038

namespace W113Vega13.C00.N15039
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15039
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15039.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1f61d867f46fb7addd754,0x110101002110,[.raw 2 0x35ddfd7 6 0x13302013602]⟩,⟨2,0x141ad4bab8b1b63a3f97d8,0x110101001210,[.raw 2 0x35ddf77 10 0x1330201360131012c06]⟩,⟨2,0xfe55017c3785dd7b2e4cc,0x110102001110,[.raw 2 0x35dff57 31 0x133023c390537019b36733537342d2c02280a235a1914151812140e02c519]⟩,⟨2,0x1248ec6a8b8870ddfe22e8,0x110101020001,[.raw 2 0x35ddffd 12 0x13402013901360135040108]⟩,⟨2,0xbf218b53b2b518970ce2c,0x120101010001,[.raw 2 0x37dddfd 18 0x134020139013601350133012b022202010e]⟩,⟨2,0x49462068add1b803f3d10,0x120101011001,[.raw 2 0x37ddd7d 14 0x1320201390135012b022202010a]⟩,⟨2,0xfc3c584a1a48e903918cc,0x20110101100,[.raw 2 0x3fd775f 33 0x1360135013302220814390a380a340a330f310f2e0a2b14230a1d081902132817]⟩,⟨2,0xfcae9f954bcc145648428,0x10110200100,[.raw 2 0x3dd7fdf 25 0x135022204053905380a360f330a23021d0419021302120f13]⟩,⟨2,0x71f6f613c4abb8a9cd330,0x1001020111001,[.raw 2 0x1f7f57d 19 0x1360205350a2f021f021d0218021302100f0f]⟩,⟨2,0x1f1e7487aed17bd2faa70,0x1001010121100,[.raw 2 0x1f7775f 14 0x139013601350201080134020104]⟩,⟨2,0x2199c20f70e96261ac134,0x1001010121110,[.raw 2 0x1f77757 12 0x13901360135040108013402]⟩,⟨2,0x216826535942aa1668628,0x110100201110,[.raw 2 0x35dff57 33 0x1330222043c390537019b36733537342d2c02280a235a1914151812140e02c519]⟩,⟨2,0x383ff90f601a7b767c690,0x1021010100110,[.raw 2 0x1f777d7 14 0x1390135012b022202010a013202]⟩,⟨2,0x1194a21e2c8d13e6e9a4c,0x1021010101100,[.raw 2 0x1f7775f 18 0x139013601350133012b02220c0134020104]⟩,⟨2,0x49321c936e10d6bfd6854,0x1001120111001,[.raw 2 0x1f5f57d 25 0x5371e361424021f041d041802170414021302122315012f02]⟩,⟨2,0xed897327611ae1d3e57c,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020139022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15039.length) := [(0x38d5f1f53f9a072a9a5c8,13,18),(0x13f67741d5b57607133578,13,55),(0x1818c4a79f1742a4526e0,13,56),(0x488168fdedea0a1d6b320,14,19),(0x11a09e88d3832087cc9098,14,29),(0x1252a8760c4568299e35d4,14,56),(0x249f49911bd15cafc037c,16,51),(0x180bf93116667ae15257fc,16,53),(0x3b983a0be7a655e2a29560,16,57),(0x1719e5a02e01509a5db58,17,29),(0x1698eff1599732926dcba8,18,24),(0xa3d8e28123e4b5906e008,18,25),(0x5a0e2b7928a690cecbc88,18,29),(0x810f40bdb2d985742d748,18,30),(0x1268d039b1de7170cd4c8,18,32),(0x3607f2c7854528cb097714,18,46),(0x15048c81df7907b0cb8954,18,47),(0x1ea775465814c1b16cf00,19,24),(0xadecda3f5aca6b418b5e8,19,25),(0xd3a75d5310f551ff14ec8,19,26),(0x4dde010175296c93266c,19,39),(0x410f48d20fb9e66868780,19,47),(0x1f9537be0683e5e345c948,19,57),(0x224fa376c7574187d5818,20,51),(0x278c9ab3ffae9203b2c8d4,20,53),(0x36f0b23fa193fbcebb66d8,21,36),(0x3bd07b8507564197965d64,22,55),(0x54a971bb2fdcf24a389e78,23,34),(0x21aed8e48efc39c525a2c,23,47),(0x703beab9804117a79ec70,23,52),(0x2d5754331e6a8961e606c,24,46),(0xb84f7f1cd26d9f6af7100,24,56),(0x2deb170737e6d1551be384,24,57),(0x448b29c1fa759017d458,25,25),(0x4c1f4b53c0ce876c11d4b4,25,47),(0x1d87eaca7f66fe0c5f99c,25,55),(0x148e673210cf9763907a7e,26,47),(0x710e2a8a26a85f30edf5c,26,55),(0x2b9d3e009da8f34de4fd48,26,57),(0xcf778d5e7dde677d15eb8,28,34),(0x14fe80f965a928fa5a388,29,42),(0x6d5ead761c3e76935fb8c,29,44),(0x1e9a47bdf33f5a6947b0a8,29,46),(0x2493c82340b613e61b25e4,29,52),(0x1a1815cf177c689a5a2f64,29,53),(0x256dc9d03609e8ad718e34,29,57),(0x12e06802a8dd93f5d08258,30,34),(0x18455ac63f01bfeb6a3500,31,46),(0x3d54b858601b9223cff8f4,31,47),(0x3abb1daa115ef181c8cc24,31,57),(0x275d2ed57cc2801d949d90,32,36),(0x277746378ea3bf77fc161c,32,51),(0x441c3db81c06560a517268,32,55),(0x2afd07af514255bffd41c,33,46),(0x5f242fdb20d2f3755ab28,33,51),(0x2552da7701c95b1e2ab94,34,38),(0x219a4667bf79d7a38d48c,34,39),(0xa1345f40430019c482f8c,35,39),(0xe0abf0131e66ed462f6,39,39),(0x366c0da839b4b74d7386,39,42),(0x21e5d5b7c9ce9fc98c30c,39,43),(0x192a725c11696512bafa,39,47),(0x3dc04c2749095aaa4ef02,39,51),(0x326ccd9a4be245e495d94,39,53),(0x19bf55c91276841eae696,39,57),(0x49960b98e71761798a1d,40,47),(0x226b22e6a3d4ad3e80e26,40,53),(0x356f788eac579a97e8396,40,54),(0x1f2d14aefff71428d3bb3c,43,49),(0x19b5b6303fa0024525c45c,46,46),(0xb87339e87fed25e7559b0,46,48),(0x2bbfe20ab2bed301627f0,46,51),(0x48718852a9694165c56536,46,53),(0x35107a5c9d18f4f1004b33,47,54),(0x32cbfd2aa07e5fc20d7548,56,56),(0x6cc99d781bac96d24f9b6,56,57)]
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
theorem conclusion : AffineWireTree.Solves t15039 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15039

namespace W113Vega13.C00.N15040
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15040
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15040.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x574fbd4625b88d28c8,0x110101002110,[.raw 2 0x35ddfd7 6 0x13302013602]⟩,⟨2,0x991cd2bd7bb558f08,0x110102001110,[.raw 2 0x35dff57 33 0x13302373802c0366e353734322e692c012a3c23561914151612360e0a0c03ae1b]⟩,⟨2,0x77fb21f6d415981c5a,0x120101010001,[.raw 2 0x37dddfd 18 0x134020138023602330131012f0222020c0e]⟩,⟨2,0x103b5706ee8a8a45fc,0x1110012001111,[.raw 2 0x15f7f55 12 0x1360133012d020c08013802]⟩,⟨2,0x95109ac15df6baaa8,0x1110210001111,[.raw 2 0x15f7f55 14 0x136013301310224020b0a013802]⟩,⟨2,0x1d2aa4cb2f954b8778,0x110210001111,[.raw 2 0x35f7f55 14 0x137013601330201080138020c04]⟩,⟨2,0x243f0511e8db417378,0x1001020111001,[.raw 2 0x1f7f57d 19 0x1360205350a2f021f021d0218021302100f0f]⟩,⟨2,0x9cd0d8750a855fd20,0x1012010000111,[.raw 2 0x1df7fd5 12 0x13102013801360133020b08]⟩,⟨2,0x1acde361c37728d73e,0x1101210001,[.raw 2 0x3f5ddfd 16 0x13802000401360133012f0222020c0a]⟩,⟨2,0xa16714ec30d740b02,0x100102111100,[.raw 2 0x37df55f 10 0x1360133012c06012b02]⟩,⟨2,0x5ef2e5851408ad4b0,0x1001101210001,[.raw 2 0x1f5ddfd 16 0x138020c02000601360133012f022208]⟩,⟨2,0xb678c302a8a16ce42,0x21101010001,[.raw 2 0x3f5ddfd 18 0x138013201310601360133012f0222020c0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15040.length) := [(0x1cdc62f524e8044e90,1,33),(0x4fc34683b6194beaa4,1,49),(0xe2289516e2889d4adc,11,17),(0x6f0b5ed784f1f337a8,11,21),(0x13c3715dc6f62f1f4a4,11,26),(0x4c857241504b633898,11,32),(0xad96c19e0b48286728,11,33),(0xd4d8e21d6ca2965246,11,49),(0x12a44673867bb5bc48,12,29),(0x17d6086d03a4076dd8,14,29),(0x586831831e92282fa,15,55),(0xa69f3a4e8e30c68bc0,16,35),(0xac2e0b3f5683cbfc6,16,46),(0x2b9e9f5c16edb67e1a,16,47),(0x324d957ee2ba3def24,16,49),(0x24dabb17c22ad693ea,16,51),(0xde46c20dcacbba2e8,18,24),(0x329dcd5a5797af983c,18,29),(0xc0ba83a67fbeb06c18,18,34),(0xbec8ee104e42ec9e6c,18,46),(0x62de45e87b83fddb12,18,47),(0xfd5c52f0c6fb4922c,18,56),(0x1da2f18380576cfbec,19,26),(0x304f83426e6909a30e,19,46),(0x43bb42cdc2f340df60,19,47),(0x3f2b99534fe6ce62dc,19,49),(0x75652ff009d9a663d6,20,51),(0x9038c3010936d2c860,20,55),(0x1ae3c9ab83d22d291c,22,47),(0x1d10389a6aaabd8f16,22,55),(0x18ce463c7f23f7fb0,23,46),(0x7fa9f20167f6cde00,24,24),(0x182a79733e057ba26,24,44),(0x9c44074323427877b6,24,46),(0xa0e7a6d3d31e5c59a,24,51),(0x50e482739203f09de2,24,55),(0x7031d9732c995efdc,26,26),(0xb2a411e474826ae34,26,29),(0x33bbce884a54cbe55a,26,55),(0x4d4322d6693c533f5c,28,54),(0x12828db7cf6f2dbe44,29,33),(0x7d114a51a8a2cb9f88,29,35),(0x9509ad8244a39a50e0,29,44),(0x5a8adfc9f125d87b7e,29,45),(0xc990b3fbf974af0a,29,46),(0x8a436e3e3312c405c6,29,47),(0xff2cfddc6574ac7d5e,29,52),(0x54824c6dfdf18b1cdc,31,34),(0xbf395f5bac8d3a6d42,31,46),(0xc522a7516b9a1a46f4,31,47),(0xa0492b4642b9e20fc,31,54),(0x354011053339a3e6c8,32,36),(0x2e5a8efc7022bb7fa,32,55),(0x12bca547baed1868ac,33,46),(0x1e3b580931a648ee68,34,39),(0x4a2e8f9df1dccc49c,35,39),(0x2011b793c9a9003c27c,36,44),(0x20397eb7a7ed39ddcf8,36,46),(0x2d4ab5d1161bcf92bda,36,47),(0x9b3bdb6a010011da,39,39),(0x6f47c384033ab1058,39,43),(0x30c043c3002403441,39,49),(0xe53bddf3fa4463dfa,39,51),(0xc199d7d6fcc68693e,39,56),(0x1d0a1ed97a54e2bb0,40,54),(0xdb4f813389c88c76,41,51),(0x2c91b733eb196d6de,42,47),(0xddc20066c81dcb78d3,43,43),(0xf77d626af363a3bdf,43,49),(0x6dfc2095203b94c52a,46,56),(0x15dab5cae81e5915231,47,48),(0xa890927e39a635ab8b,47,55),(0x5be3f1dc1fa27afa6,49,49),(0x85c34460e9ccc39e7b,49,51),(0x3bd9e08a689eb99d94,50,54),(0x9d09873b3e65c4e228,51,56),(0x99a985008f2a398b3b,52,54),(0x3c738df7953e895031,53,54),(0x251082ffd57167bd261,54,55),(0x138774c002442142a6d,56,56)]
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
theorem conclusion : AffineWireTree.Solves t15040 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15040

namespace W113Vega13.C00.N15043
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15043
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15043.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x11a1bb83dd100aaf243cc,0x120010001111,[.raw 2 0x37f7f55 27 0x139023c372d352d3428310a2e0f256422041d0418061206113717]⟩,⟨2,0x2cb8a6131e762d89f5614,0x10010201110,[.raw 2 0x3df7f57 25 0x13901370135022208053605340a310a2c052504130612190f]⟩,⟨2,0x23c1f8549ffb7d61ca676,0x110101020001,[.raw 2 0x35ddffd 35 0x134023c3901eb371e3101cd2f012678222e1d018a1a76180c1122100c0f0c0d048d1b]⟩,⟨2,0x16c71d0140c7ceb418360,0x120101010001,[.raw 2 0x37dddfd 27 0x134024b397d3719354b31192f012704260196221e161e1401fa15]⟩,⟨2,0x3c5121216bedfe10fbec,0x1020010101110,[.raw 2 0x1ff7757 14 0x138013701350222080134020904]⟩,⟨2,0x9f232a66eb3c8074da,0x110102001110,[.raw 2 0x35dff57 27 0x1330232361e3514340a310a2c05251e23161906120611060e5517]⟩,⟨2,0x121be3c8e56bf73821f92,0x110101002110,[.raw 2 0x35ddfd7 6 0x13302013602]⟩,⟨2,0x67db01a8676d51f69eb4,0x110121000110,[.raw 2 0x35ddfd7 19 0x5350a2f021f021d0218021302100f0f013602]⟩,⟨2,0xa315876bf19a13dde428,0x1001020111001,[.raw 2 0x1f7f57d 19 0x1360205350a2f021f021d0218021302100f0f]⟩,⟨2,0x8e80c1feba06bb8ecc64,0x20110101100,[.raw 2 0x3fd775f 18 0x13601350133022208013701340131020b08]⟩,⟨2,0x1c923f4b5ca3ceb28fe8,0x1001010121110,[.raw 2 0x1f77757 35 0x3c3901eb371e3101cd2f012678222e1d018a1a76180c1122100c0f0c0d048d1b013402]⟩,⟨2,0x36d2b7765a4c5195a3ac,0x1121001010011,[.raw 2 0x177ddf5 18 0x13701340131020b08013601350133022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15043.length) := [(0x1dcbef762ac8b08cfaf1c,11,17),(0x117180368378ef7332914,13,18),(0x4056f2cf25c16a77b48c,13,24),(0x204357de8507b215a7664,13,49),(0x4f83418f02ebfd36ca0,14,24),(0x3e3f40811d07b7672ae0,14,29),(0x1a8bc5aa73ca6c9b7d44,14,43),(0x1be6a84be825dd2f76b4,14,54),(0x616413ab5f2a7540ce22,16,55),(0x131cbe892028b9a5542a8,17,18),(0x180930c5b85a214de9584,17,19),(0x25d96d9ab1222e8372c4c,17,24),(0xe941f73d47b7732511f0,17,29),(0x382fcfb8281dbf0a2f9c8,17,36),(0x99c92f436a7601e0f0a,17,39),(0x2171303a968de2b3f8bbc,18,18),(0x8c97b91227c412f7e18,18,29),(0x43f60e1e3931515de1cec,18,35),(0x3cbb22bcfc93fa1b94a8,18,38),(0x392185bcc7eba4d89ebc4,18,54),(0x202cbe556b5ea4f66b08,19,19),(0x18a32b60ccd4d62530648,19,24),(0x105ad31b000e628488218,19,44),(0xb2b0747cbbbac27d086e6,19,47),(0x170dda0f4e5390474defe,19,49),(0x1839857fd333ce1f3cff0,20,46),(0x916ca1df351f9b16acbe,20,47),(0x12e78103e2bf15458ae64,20,53),(0x1daadbc0fee469584a34e,21,57),(0xa547a09bdcd9ff8b4b76,22,57),(0x1af43b632209f4c3103c4,23,47),(0x1973514e3a02e867bd8cc,23,52),(0xb2ff43a2f37598445538,24,24),(0xd15115827cc1c4b71bcc,24,25),(0xafc4e518de1112fd26b8,24,26),(0x13df46ad4ba9e4042f11a,24,44),(0x24fd0e588a5a3fe464dc,25,44),(0x5a82c7619dff67fe7bb6,25,49),(0x27cbc6784936bc66927fa,26,47),(0x74e79f0049a4a452dc7e,27,55),(0x24138de8a459987372e40,28,34),(0x427f27012d1cbc8cd5f8,28,46),(0x933b85101d1aadf3e708,29,29),(0x29249e7803525efd17cc,29,33),(0xf4d06feaf632f4bec63c,29,51),(0x22a2aebff4194f7bbe788,29,53),(0x1bb85a6e557535962f700,30,34),(0xc52c3526b39b8901f8ee,30,53),(0x557213f75365d2468407c,31,34),(0x4eee3697ca168cac4ae46,31,47),(0x24b1bc66fe40fc84a0e6a,31,49),(0x131b24b88b173db9d37f8,31,55),(0x1e2e5d250e3fdf6f0c1f0,32,53),(0x25d268b55141b263a0730,32,57),(0x13b872c32acf01ff28774,33,46),(0x4a78e232783a4a3850642,33,47),(0xe8ec0a9e7b02686c5426,34,39),(0x37d2d047157eedf5bf10,35,39),(0x6677fbdecf00744041c,38,46),(0x9c3e1c51e439a5a2f1c5,38,53),(0x134566f6bafbf73b11478,38,57),(0x218e26e8d107d60cf4f,39,39),(0x73a0e1d2ceac2e35dbb,39,46),(0x522aaa6a629e88d4c658,39,49),(0x5abfe93c4c555130d64d,39,51),(0xac824e67c9796696e4a4,39,53),(0x43a757f91730ece2dbfd,39,55),(0x6a867120fac67e448864,40,53),(0x402796adae50b0a4483,40,54),(0x2319d6785220876034d0,40,55),(0x105bd06b77a0739eb75e,41,53),(0x14b890bc9f99613cef61,41,55),(0x1bc6b0f7b756f2a64cab3,44,55),(0x18b2dbb1dc2c75c007c28,46,50),(0x303a02dc4afd120407065,46,51),(0x1b631ede2e6bfc2f6f04,46,53),(0x48b5a6a8ff4783778e276,47,55),(0x367c53c98c6fffe0383f9,49,57),(0x441ee59bc63c7884392e0,50,52),(0x5962c8754419a9aed9b98,53,55)]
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
theorem conclusion : AffineWireTree.Solves t15043 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15043

namespace W113Vega13.C00.N15044
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15044
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15044.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,53011,0x110101002110,[.raw 2 0x35ddfd7 6 0x13302013602]⟩,⟨2,44999,0x110121000110,[.raw 2 0x35ddfd7 19 0x5350a2f021f021d0218021302100f0f013602]⟩,⟨2,0x1e651,0x2110010001111,[.raw 2 0x35f7f55 6 0x13802013902]⟩,⟨2,0x24337,0x1001020111001,[.raw 2 0x1f7f57d 19 0x1360205350a2f021f021d0218021302100f0f]⟩,⟨2,0x1aec3,0x110012001111,[.raw 2 0x35f7f55 10 0x1360130012f06013902]⟩,⟨2,43735,0x1020010101110,[.raw 2 0x1ff7757 14 0x138013701350222080134020904]⟩,⟨2,0x1de61,0x120101010001,[.raw 2 0x37dddfd 21 0x1340205370a2f052e0a220218061602140a091411]⟩,⟨2,0x2d259,0x110101020001,[.raw 2 0x35ddffd 24 0x134021e385537552f01263c22161d361a2e180a1001c313]⟩,⟨2,46953,0x20110101100,[.raw 2 0x3fd775f 18 0x13601350133022208013701340131020b08]⟩,⟨2,74018,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1390136013306012d02]⟩,⟨2,16461,0x121101010001,[.raw 2 0x375ddfd 14 0x134020904013801370135022208]⟩,⟨2,30386,0x1001101210001,[.raw 2 0x1f5ddfd 14 0x13902000401360133012f022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15044.length) := [(11044,0,0),(22321,0,1),(22945,0,2),(23752,0,3),(23025,0,4),(23367,0,5),(23213,0,6),(23112,0,7),(22945,0,8),(23209,0,9),(22170,0,10),(22652,0,11),(22785,0,12),(0x10eefa,0,29),(0x3c295,0,47),(0x740dd,0,54),(11238,1,1),(23029,1,2),(23470,1,3),(23171,1,4),(23032,1,5),(23073,1,6),(22984,1,7),(22959,1,8),(22997,1,9),(22421,1,10),(22833,1,11),(22761,1,12),(11351,2,2),(22950,2,3),(22372,2,4),(22971,2,5),(23043,2,6),(22963,2,7),(22739,2,8),(23120,2,9),(23066,2,10),(22687,2,11),(23132,2,12),(11597,3,3),(22106,3,4),(22420,3,5),(22479,3,6),(23149,3,7),(22133,3,8),(23054,3,9),(23439,3,10),(22666,3,11),(24014,3,12),(0x222c9a,3,34),(0x1608ac,3,53),(11077,4,4),(23288,4,5),(23184,4,6),(22759,4,7),(23073,4,8),(23046,4,9),(23280,4,10),(22715,4,11),(22698,4,12),(11240,5,5),(22528,5,6),(22688,5,7),(22865,5,8),(22520,5,9),(23089,5,10),(23142,5,11),(22794,5,12),(11248,6,6),(22760,6,7),(22881,6,8),(22499,6,9),(23114,6,10),(23152,6,11),(22806,6,12),(11494,7,7),(22622,7,8),(22945,7,9),(22951,7,10),(22797,7,11),(23253,7,12),(11609,8,8),(22615,8,9),(23088,8,10),(23104,8,11),(22375,8,12),(11349,9,9),(22942,9,10),(22956,9,11),(23206,9,12),(0x114105,9,36),(11166,10,10),(22905,10,11),(22582,10,12),(11412,11,11),(22576,11,12),(65160,11,17),(0x10ee9d,11,26),(79837,11,33),(0x33c28a,11,34),(0x4d780c,11,35),(0x348887,11,49),(0x59f19a,11,51),(11821,12,12),(81416,14,29),(73873,18,24),(0x18d6a,18,29),(0xbfe05,18,34),(0x99840,18,46),(0x79e2d,18,47),(1782,18,56),(17521,19,55),(27174,19,57),(1287,24,24),(30490,24,26),(99329,24,31),(0x357dc,24,34),(86476,24,44),(0x27d26,24,51),(33239,25,49),(3814,26,39),(0x2e2f0,27,47),(76121,27,49),(47966,29,29),(0x24212,29,35),(0x483a4,29,44),(70426,29,45),(0x3580d,29,52),(26793,29,53),(0x2592e,31,34),(0x79196,31,46),(0x9a4c9,31,47),(57768,31,49),(98343,31,53),(0xa2763,34,34),(0x1353c9,34,36),(58477,34,39),(0x183245,34,51),(0x255f48,34,53),(0x2d547d,34,56),(0x14ce6b,35,36),(0x15f272,36,53),(0x159804,36,55),(0x31635,36,57),(22231,39,44),(9908,39,49),(23389,39,51),(7463,39,53),(3341,39,55),(0x7380f,43,49),(0x4409e,43,53),(36516,43,57),(0xf8382,44,54),(0xde984,45,54),(0x75176,46,51),(0x1d46a,46,56),(0x143ae0,47,48),(0xca33d,47,49),(0x37d6b,47,53),(0x1eacf,49,54),(0x8e198,50,56),(0xc8236,51,53),(0x6c6c7,52,56),(0x33304,53,56),(0x806d0,54,54),(0x41108,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x222e0,![1,-4,-2,2,0,-1,-1,1,0,0,4,0,-2]),(1313,![8,-7,20,8,40,-22,-22,-2,-4,-19,-10,15,-2]),(1856,![9,4,10,40,-14,-9,-9,16,-26,12,-3,-12,38]),(506,![40,27,-4,-33,-14,-18,-18,-5,-10,-10,31,5,13])]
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
theorem conclusion : AffineWireTree.Solves t15044 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15044

namespace W113Vega13.C00.N15045
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15045
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15045.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,83352,0x110101002110,[.raw 2 0x35ddfd7 6 0x13302013602]⟩,⟨2,24294,0x110121000110,[.raw 2 0x35ddfd7 19 0x5350a2f021f021d0218021302100f0f013602]⟩,⟨2,0x1958f,0x110101020001,[.raw 2 0x35ddffd 25 0x134020f37142f052e0a22041d0c1a0a18021602100a0b2815]⟩,⟨2,0x2caf9,0x120101010001,[.raw 2 0x37dddfd 21 0x1340205370a2f052e0a220218061602140a091411]⟩,⟨2,0x1e604,0x1001020111001,[.raw 2 0x1f7f57d 19 0x1360205350a2f021f021d0218021302100f0f]⟩,⟨2,9610,0x1012010001111,[.raw 2 0x1df7f55 12 0x13601330131060138020b04]⟩,⟨2,0x1aa51,0x110012001111,[.raw 2 0x35f7f55 12 0x1360133012d060138020c04]⟩,⟨2,7344,0x1110012001111,[.raw 2 0x15f7f55 12 0x1360133012d020c08013802]⟩,⟨2,80921,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13801360133020c08012d02]⟩,⟨2,89751,0x1110210001111,[.raw 2 0x15f7f55 14 0x136013301310224020b0a013802]⟩,⟨2,37540,0x20110101100,[.raw 2 0x3fd775f 18 0x13601350133022208013701340131020b08]⟩,⟨2,40144,0x1001010121110,[.raw 2 0x1f77757 25 0xf37142f052e0a22041d0c1a0a18021602100a0b2815013402]⟩,⟨2,80641,0x1001101210001,[.raw 2 0x1f5ddfd 16 0x138020c02000601360133012f022208]⟩,⟨2,25991,0x21101010001,[.raw 2 0x3f5ddfd 18 0x138013201310601360133012f0222020c0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15045.length) := [(11686,0,0),(23117,0,1),(22946,0,2),(22827,0,3),(22793,0,4),(22583,0,5),(22874,0,6),(23079,0,7),(22733,0,8),(23085,0,9),(23156,0,10),(22840,0,11),(22986,0,12),(0x1cff1,0,54),(11466,1,1),(22805,1,2),(22893,1,3),(22496,1,4),(22893,1,5),(22895,1,6),(23062,1,7),(22833,1,8),(23086,1,9),(23297,1,10),(22895,1,11),(22896,1,12),(0x159b96,1,49),(11396,2,2),(23014,2,3),(22553,2,4),(23034,2,5),(22890,2,6),(23075,2,7),(22854,2,8),(23031,2,9),(23180,2,10),(22868,2,11),(22927,2,12),(0x115b04,2,54),(11538,3,3),(22910,3,4),(22989,3,5),(22870,3,6),(23081,3,7),(22842,3,8),(22874,3,9),(22816,3,10),(22885,3,11),(23059,3,12),(39561,3,34),(0x1cb8dd,3,53),(11293,4,4),(23250,4,5),(23017,4,6),(22784,4,7),(23166,4,8),(23036,4,9),(23213,4,10),(22947,4,11),(22711,4,12),(11534,5,5),(22965,5,6),(22815,5,7),(23036,5,8),(22718,5,9),(22546,5,10),(22996,5,11),(22975,5,12),(11482,6,6),(22813,6,7),(22978,6,8),(22924,6,9),(22862,6,10),(22943,6,11),(22876,6,12),(11606,7,7),(22711,7,8),(22934,7,9),(22951,7,10),(22817,7,11),(23108,7,12),(11534,8,8),(22815,8,9),(22785,8,10),(22996,8,11),(22811,8,12),(11471,9,9),(22878,9,10),(22926,9,11),(22941,9,12),(11413,10,10),(22935,10,11),(22967,10,12),(11486,11,11),(22856,11,12),(0x1cdfc,11,17),(0x32c5d,11,18),(0x2091ed,11,26),(0x5dc158,11,34),(0x2c8c95,11,35),(0x19ab77,11,49),(0x1f52de,11,51),(0x316fc,11,55),(0x1805b4,11,56),(11501,12,12),(23063,16,18),(0xa1ce6,16,51),(0x325ec,18,29),(0xb762a,18,46),(0xa94a2,18,47),(0x3afb5,19,49),(54256,24,31),(62296,24,34),(0x21216,24,35),(77380,24,47),(0x3bf6e,24,51),(25905,24,53),(0x637af,26,36),(0x76d6c,29,35),(0x29015,29,44),(0x38cae,29,45),(0x47730,29,47),(48981,29,51),(0x65d1e,29,52),(0x1a5b5,29,53),(0x67e9f,31,46),(0x10af7f,31,47),(0x28cc1,31,49),(0x1ca374,34,36),(0x19297,34,39),(0x6c232,34,46),(0x1cd48a,34,53),(0x9c965,34,54),(0x37914,34,56),(3570,35,39),(17519,35,43),(0x61be1,35,54),(0x117320,36,36),(0xff94b,36,47),(3549,36,49),(0x6567d,36,52),(0x1666fb,36,54),(0xc5185,36,55),(9232,39,47),(4742,39,51),(18533,39,53),(41893,43,44),(0x9063c,43,49),(0x33ee9,43,52),(71998,45,54),(17768,46,51),(0x2253c,46,53),(0x149e74,47,49),(0x96bbd,47,51),(0x42ad4,47,53),(0x266f8,47,56),(0x99a33,48,54),(0x1a3c1,49,49),(0x7a277,49,54),(0xc30fc,51,56),(0x24623,53,53),(0x1e77d,53,54),(0xe25f2,54,54),(0xcf021,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(788,![0,25,26,-3,40,-20,-2,-3,-5,-13,-31,2,11]),(801,![17,-40,5,27,30,-18,-37,14,8,-29,25,8,-18]),(289,![40,23,9,-1,-19,-30,-10,23,-27,16,20,-12,8]),(810,![19,8,-14,-40,16,-26,10,-38,20,8,23,18,-28])]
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
theorem conclusion : AffineWireTree.Solves t15045 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15045

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve15045 : AffineWireTree.Solves t15045 goal := N15045.conclusion
theorem solve15044 : AffineWireTree.Solves t15044 goal := N15044.conclusion
theorem solve15043 : AffineWireTree.Solves t15043 goal := N15043.conclusion
theorem solve15042 : AffineWireTree.Solves t15042 goal := AffineWireTree.combine t15042 l15042 goal solve15043 solve15044
theorem solve15041 : AffineWireTree.Solves t15041 goal := AffineWireTree.combine t15041 l15041 goal solve15042 solve15045
theorem solve15040 : AffineWireTree.Solves t15040 goal := N15040.conclusion
theorem solve15039 : AffineWireTree.Solves t15039 goal := N15039.conclusion
theorem solve15038 : AffineWireTree.Solves t15038 goal := N15038.conclusion
theorem solve15037 : AffineWireTree.Solves t15037 goal := N15037.conclusion
theorem solve15036 : AffineWireTree.Solves t15036 goal := N15036.conclusion
theorem solve15035 : AffineWireTree.Solves t15035 goal := AffineWireTree.combine t15035 l15035 goal solve15036 solve15037
theorem solve15034 : AffineWireTree.Solves t15034 goal := N15034.conclusion
theorem solve15033 : AffineWireTree.Solves t15033 goal := N15033.conclusion
theorem solve15032 : AffineWireTree.Solves t15032 goal := AffineWireTree.combine t15032 l15032 goal solve15033 solve15034
theorem solve15031 : AffineWireTree.Solves t15031 goal := N15031.conclusion
theorem solve15030 : AffineWireTree.Solves t15030 goal := N15030.conclusion
theorem solve15029 : AffineWireTree.Solves t15029 goal := AffineWireTree.combine t15029 l15029 goal solve15030 solve15031
theorem solve15028 : AffineWireTree.Solves t15028 goal := AffineWireTree.combine t15028 l15028 goal solve15029 solve15032
theorem solve15027 : AffineWireTree.Solves t15027 goal := N15027.conclusion
theorem solve15026 : AffineWireTree.Solves t15026 goal := N15026.conclusion
theorem solve15025 : AffineWireTree.Solves t15025 goal := AffineWireTree.combine t15025 l15025 goal solve15026 solve15027
theorem solve15024 : AffineWireTree.Solves t15024 goal := AffineWireTree.combine t15024 l15024 goal solve15025 solve15028
theorem solve15023 : AffineWireTree.Solves t15023 goal := AffineWireTree.combine t15023 l15023 goal solve15024 solve15035
theorem solve15022 : AffineWireTree.Solves t15022 goal := AffineWireTree.combine t15022 l15022 goal solve15023 solve15038
theorem solve15021 : AffineWireTree.Solves t15021 goal := AffineWireTree.combine t15021 l15021 goal solve15022 solve15039
theorem solve15020 : AffineWireTree.Solves t15020 goal := AffineWireTree.combine t15020 l15020 goal solve15021 solve15040
theorem solve15019 : AffineWireTree.Solves t15019 goal := AffineWireTree.combine t15019 l15019 goal solve15020 solve15041
theorem solve15018 : AffineWireTree.Solves t15018 goal := N15018.conclusion
theorem solve15017 : AffineWireTree.Solves t15017 goal := N15017.conclusion
theorem solve15016 : AffineWireTree.Solves t15016 goal := N15016.conclusion
theorem solve15015 : AffineWireTree.Solves t15015 goal := N15015.conclusion
theorem solve15014 : AffineWireTree.Solves t15014 goal := AffineWireTree.combine t15014 l15014 goal solve15015 solve15016
theorem solve15013 : AffineWireTree.Solves t15013 goal := N15013.conclusion
theorem solve15012 : AffineWireTree.Solves t15012 goal := AffineWireTree.combine t15012 l15012 goal solve15013 solve15014
theorem solve15011 : AffineWireTree.Solves t15011 goal := AffineWireTree.combine t15011 l15011 goal solve15012 solve15017
theorem solve15010 : AffineWireTree.Solves t15010 goal := N15010.conclusion
theorem solve15009 : AffineWireTree.Solves t15009 goal := AffineWireTree.combine t15009 l15009 goal solve15010 solve15011
theorem solve15008 : AffineWireTree.Solves t15008 goal := N15008.conclusion
theorem solve15007 : AffineWireTree.Solves t15007 goal := N15007.conclusion
theorem solve15006 : AffineWireTree.Solves t15006 goal := AffineWireTree.combine t15006 l15006 goal solve15007 solve15008
theorem solve15005 : AffineWireTree.Solves t15005 goal := AffineWireTree.combine t15005 l15005 goal solve15006 solve15009
theorem solve15004 : AffineWireTree.Solves t15004 goal := N15004.conclusion
theorem solve15003 : AffineWireTree.Solves t15003 goal := AffineWireTree.combine t15003 l15003 goal solve15004 solve15005
theorem solve15002 : AffineWireTree.Solves t15002 goal := AffineWireTree.combine t15002 l15002 goal solve15003 solve15018
theorem solve15001 : AffineWireTree.Solves t15001 goal := N15001.conclusion
theorem solve15000 : AffineWireTree.Solves t15000 goal := N15000.conclusion
theorem solve14999 : AffineWireTree.Solves t14999 goal := N14999.conclusion
theorem solve14998 : AffineWireTree.Solves t14998 goal := N14998.conclusion
theorem solve14997 : AffineWireTree.Solves t14997 goal := N14997.conclusion
theorem solve14996 : AffineWireTree.Solves t14996 goal := AffineWireTree.combine t14996 l14996 goal solve14997 solve14998
theorem solve14995 : AffineWireTree.Solves t14995 goal := AffineWireTree.combine t14995 l14995 goal solve14996 solve14999
theorem solve14994 : AffineWireTree.Solves t14994 goal := N14994.conclusion
theorem solve14993 : AffineWireTree.Solves t14993 goal := N14993.conclusion
theorem solve14992 : AffineWireTree.Solves t14992 goal := AffineWireTree.combine t14992 l14992 goal solve14993 solve14994
theorem solve14991 : AffineWireTree.Solves t14991 goal := AffineWireTree.combine t14991 l14991 goal solve14992 solve14995
theorem solve14990 : AffineWireTree.Solves t14990 goal := AffineWireTree.combine t14990 l14990 goal solve14991 solve15000
theorem solve14989 : AffineWireTree.Solves t14989 goal := AffineWireTree.combine t14989 l14989 goal solve14990 solve15001
theorem solve14988 : AffineWireTree.Solves t14988 goal := AffineWireTree.combine t14988 l14988 goal solve14989 solve15002
theorem solve14987 : AffineWireTree.Solves t14987 goal := N14987.conclusion
theorem solve14986 : AffineWireTree.Solves t14986 goal := N14986.conclusion
theorem solve14985 : AffineWireTree.Solves t14985 goal := AffineWireTree.combine t14985 l14985 goal solve14986 solve14987
theorem solve14984 : AffineWireTree.Solves t14984 goal := N14984.conclusion
theorem solve14983 : AffineWireTree.Solves t14983 goal := N14983.conclusion
theorem solve14982 : AffineWireTree.Solves t14982 goal := N14982.conclusion
theorem solve14981 : AffineWireTree.Solves t14981 goal := N14981.conclusion
theorem solve14980 : AffineWireTree.Solves t14980 goal := AffineWireTree.combine t14980 l14980 goal solve14981 solve14982
theorem solve14979 : AffineWireTree.Solves t14979 goal := AffineWireTree.combine t14979 l14979 goal solve14980 solve14983
theorem solve14978 : AffineWireTree.Solves t14978 goal := N14978.conclusion
theorem solve14977 : AffineWireTree.Solves t14977 goal := N14977.conclusion
theorem solve14976 : AffineWireTree.Solves t14976 goal := AffineWireTree.combine t14976 l14976 goal solve14977 solve14978
theorem solve14975 : AffineWireTree.Solves t14975 goal := AffineWireTree.combine t14975 l14975 goal solve14976 solve14979
theorem solve14974 : AffineWireTree.Solves t14974 goal := AffineWireTree.combine t14974 l14974 goal solve14975 solve14984
theorem solve14973 : AffineWireTree.Solves t14973 goal := N14973.conclusion
theorem solve14972 : AffineWireTree.Solves t14972 goal := N14972.conclusion
theorem solve14971 : AffineWireTree.Solves t14971 goal := AffineWireTree.combine t14971 l14971 goal solve14972 solve14973
theorem solve14970 : AffineWireTree.Solves t14970 goal := N14970.conclusion
theorem solve14969 : AffineWireTree.Solves t14969 goal := N14969.conclusion
theorem solve14968 : AffineWireTree.Solves t14968 goal := AffineWireTree.combine t14968 l14968 goal solve14969 solve14970
theorem solve14967 : AffineWireTree.Solves t14967 goal := AffineWireTree.combine t14967 l14967 goal solve14968 solve14971
theorem solve14966 : AffineWireTree.Solves t14966 goal := AffineWireTree.combine t14966 l14966 goal solve14967 solve14974
theorem solve14965 : AffineWireTree.Solves t14965 goal := AffineWireTree.combine t14965 l14965 goal solve14966 solve14985
theorem solve14964 : AffineWireTree.Solves t14964 goal := AffineWireTree.combine t14964 l14964 goal solve14965 solve14988
theorem solve14963 : AffineWireTree.Solves t14963 goal := AffineWireTree.combine t14963 l14963 goal solve14964 solve15019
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
    have v14847 : Valid t14847 x := by
      refine push_valid 38 t12105 ⟨negLinear l12105, true⟩ x v12105 ?_
      change 0 < evalLinear (negLinear l12105) x
      rw [evalLinear_neg, e12105]
      exact neg_pos.mpr (hneg 4921 (by decide))
    have e14847 : evalLinear l14847 x = signedMass w 3407 := eval_mask w 3407 l14847 (by decide +kernel)
    have v14848 : Valid t14848 x := by
      refine push_valid 38 t14847 ⟨l14847, false⟩ x v14847 ?_
      change 0 ≤ evalLinear l14847 x
      rw [e14847]
      exact hpos 3407 (by decide)
    have e14848 : evalLinear l14848 x = signedMass w 5767 := eval_mask w 5767 l14848 (by decide +kernel)
    have v14849 : Valid t14849 x := by
      refine push_valid 38 t14848 ⟨l14848, false⟩ x v14848 ?_
      change 0 ≤ evalLinear l14848 x
      rw [e14848]
      exact hpos 5767 (by decide)
    have e14849 : evalLinear l14849 x = signedMass w 3417 := eval_mask w 3417 l14849 (by decide +kernel)
    have v14850 : Valid t14850 x := by
      refine push_valid 38 t14849 ⟨l14849, false⟩ x v14849 ?_
      change 0 ≤ evalLinear l14849 x
      rw [e14849]
      exact hpos 3417 (by decide)
    have e14850 : evalLinear l14850 x = signedMass w 3406 := eval_mask w 3406 l14850 (by decide +kernel)
    have v14851 : Valid t14851 x := by
      refine push_valid 38 t14850 ⟨l14850, false⟩ x v14850 ?_
      change 0 ≤ evalLinear l14850 x
      rw [e14850]
      exact hpos 3406 (by decide)
    have e14851 : evalLinear l14851 x = signedMass w 4782 := eval_mask w 4782 l14851 (by decide +kernel)
    have v14909 : Valid t14909 x := by
      refine push_valid 38 t14851 ⟨negLinear l14851, true⟩ x v14851 ?_
      change 0 < evalLinear (negLinear l14851) x
      rw [evalLinear_neg, e14851]
      exact neg_pos.mpr (hneg 4782 (by decide))
    have e14909 : evalLinear l14909 x = signedMass w 6715 := eval_mask w 6715 l14909 (by decide +kernel)
    have v14963 : Valid t14963 x := by
      refine push_valid 38 t14909 ⟨negLinear l14909, true⟩ x v14909 ?_
      change 0 < evalLinear (negLinear l14909) x
      rw [evalLinear_neg, e14909]
      exact neg_pos.mpr (hneg 6715 (by decide))
    exact solve14963 x (fun j => hw.nonneg _) (weights_mass w hw) v14963
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
