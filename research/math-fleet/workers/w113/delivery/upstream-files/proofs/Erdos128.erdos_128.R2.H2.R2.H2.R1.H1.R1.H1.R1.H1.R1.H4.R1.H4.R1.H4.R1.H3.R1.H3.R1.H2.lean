import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
def t17512 := AffineClosure.negative t15748 l15748
def l17512 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t17513 := AffineClosure.positive t17512 l17512
def l17513 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t17625 := AffineClosure.negative t17513 l17513
def l17625 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t18339 := AffineClosure.negative t17625 l17625
def l18339 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t18340 := AffineClosure.positive t18339 l18339
def l18340 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t18518 := AffineClosure.negative t18340 l18340
def l18518 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,1]
def t18519 := AffineClosure.positive t18518 l18518
def l18519 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,-1]
def t18520 := AffineClosure.positive t18519 l18519
def l18520 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t18521 := AffineClosure.positive t18520 l18520
def l18521 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t18522 := AffineClosure.positive t18521 l18521
def l18522 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t18523 := AffineClosure.positive t18522 l18522
def t18524 := AffineClosure.negative t18522 l18522
def t18525 := AffineClosure.negative t18521 l18521
def t18526 := AffineClosure.negative t18520 l18520
def l18526 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t18527 := AffineClosure.positive t18526 l18526
def l18527 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t18528 := AffineClosure.positive t18527 l18527
def t18529 := AffineClosure.negative t18527 l18527
def l18529 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t18530 := AffineClosure.positive t18529 l18529
def l18530 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,1,-1,1]
def t18531 := AffineClosure.positive t18530 l18530
def t18532 := AffineClosure.negative t18530 l18530
def l18532 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t18533 := AffineClosure.positive t18532 l18532
def l18533 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,1,1,-1]
def t18534 := AffineClosure.positive t18533 l18533
def t18535 := AffineClosure.negative t18533 l18533
def t18536 := AffineClosure.negative t18532 l18532
def t18537 := AffineClosure.negative t18529 l18529
def t18538 := AffineClosure.negative t18526 l18526
def l18538 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t18539 := AffineClosure.positive t18538 l18538
def l18539 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t18540 := AffineClosure.positive t18539 l18539
def l18540 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t18541 := AffineClosure.positive t18540 l18540
def t18542 := AffineClosure.negative t18540 l18540
def l18542 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t18543 := AffineClosure.positive t18542 l18542
def t18544 := AffineClosure.negative t18542 l18542
def t18545 := AffineClosure.negative t18539 l18539
def t18546 := AffineClosure.negative t18538 l18538
def t18547 := AffineClosure.negative t18519 l18519
def l18547 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,-1]
def t18548 := AffineClosure.positive t18547 l18547
def l18548 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,1]
def t18549 := AffineClosure.positive t18548 l18548
def t18550 := AffineClosure.negative t18548 l18548
def l18550 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t18551 := AffineClosure.positive t18550 l18550
def t18552 := AffineClosure.negative t18550 l18550
def l18552 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t18553 := AffineClosure.positive t18552 l18552
def l18553 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t18554 := AffineClosure.positive t18553 l18553
def t18555 := AffineClosure.negative t18553 l18553
def t18556 := AffineClosure.negative t18552 l18552
def t18557 := AffineClosure.negative t18547 l18547
def l18557 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t18558 := AffineClosure.positive t18557 l18557
def l18558 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t18559 := AffineClosure.positive t18558 l18558
def t18560 := AffineClosure.negative t18558 l18558
def l18560 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t18561 := AffineClosure.positive t18560 l18560
def l18561 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t18562 := AffineClosure.positive t18561 l18561
def t18563 := AffineClosure.negative t18561 l18561
def t18564 := AffineClosure.negative t18560 l18560
def t18565 := AffineClosure.negative t18557 l18557
def t18566 := AffineClosure.negative t18518 l18518
def l18566 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t18567 := AffineClosure.positive t18566 l18566
def l18567 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,-1,1,1,1,1]
def t18568 := AffineClosure.positive t18567 l18567
def l18568 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t18569 := AffineClosure.positive t18568 l18568
def t18570 := AffineClosure.negative t18568 l18568
def l18570 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t18571 := AffineClosure.positive t18570 l18570
def t18572 := AffineClosure.negative t18570 l18570
def t18573 := AffineClosure.negative t18567 l18567
def l18573 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t18574 := AffineClosure.positive t18573 l18573
def l18574 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t18575 := AffineClosure.positive t18574 l18574
def t18576 := AffineClosure.negative t18574 l18574
def l18576 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t18577 := AffineClosure.positive t18576 l18576
def t18578 := AffineClosure.negative t18576 l18576
def l18578 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t18579 := AffineClosure.positive t18578 l18578
def t18580 := AffineClosure.negative t18578 l18578
def t18581 := AffineClosure.negative t18573 l18573
def l18581 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t18582 := AffineClosure.positive t18581 l18581
def l18582 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t18583 := AffineClosure.positive t18582 l18582
def l18583 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t18584 := AffineClosure.positive t18583 l18583
def t18585 := AffineClosure.negative t18583 l18583
def l18585 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t18586 := AffineClosure.positive t18585 l18585
def t18587 := AffineClosure.negative t18585 l18585
def l18587 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t18588 := AffineClosure.positive t18587 l18587
def t18589 := AffineClosure.negative t18587 l18587
def t18590 := AffineClosure.negative t18582 l18582
def l18590 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t18591 := AffineClosure.positive t18590 l18590
def t18592 := AffineClosure.negative t18590 l18590
def t18593 := AffineClosure.negative t18581 l18581
def t18594 := AffineClosure.negative t18566 l18566
def l18594 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t18595 := AffineClosure.positive t18594 l18594
def l18595 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t18596 := AffineClosure.positive t18595 l18595
def l18596 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t18597 := AffineClosure.positive t18596 l18596
def t18598 := AffineClosure.negative t18596 l18596
def l18598 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,1,1,-1]
def t18599 := AffineClosure.positive t18598 l18598
def t18600 := AffineClosure.negative t18598 l18598
def t18601 := AffineClosure.negative t18595 l18595
def l18601 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t18602 := AffineClosure.positive t18601 l18601
def t18603 := AffineClosure.negative t18601 l18601
def l18603 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t18604 := AffineClosure.positive t18603 l18603
def t18605 := AffineClosure.negative t18603 l18603
def l18605 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,1]
def t18606 := AffineClosure.positive t18605 l18605
def t18607 := AffineClosure.negative t18605 l18605
def t18608 := AffineClosure.negative t18594 l18594
def l18608 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t18609 := AffineClosure.positive t18608 l18608
def t18610 := AffineClosure.negative t18608 l18608
def l18610 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t18611 := AffineClosure.positive t18610 l18610
def l18611 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,-1]
def t18612 := AffineClosure.positive t18611 l18611
def t18613 := AffineClosure.negative t18611 l18611
def t18614 := AffineClosure.negative t18610 l18610
def l18614 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t18615 := AffineClosure.positive t18614 l18614
def l18615 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t18616 := AffineClosure.positive t18615 l18615
def l18616 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t18617 := AffineClosure.positive t18616 l18616
def l18617 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,-1]
def t18618 := AffineClosure.positive t18617 l18617
def l18618 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,-1]
def t18619 := AffineClosure.positive t18618 l18618
def t18620 := AffineClosure.negative t18618 l18618
def t18621 := AffineClosure.negative t18617 l18617
def t18622 := AffineClosure.negative t18616 l18616
def t18623 := AffineClosure.negative t18615 l18615
def t18624 := AffineClosure.negative t18614 l18614
def l18624 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t18625 := AffineClosure.positive t18624 l18624
def l18625 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,1]
def t18626 := AffineClosure.positive t18625 l18625
def t18627 := AffineClosure.negative t18625 l18625
def t18628 := AffineClosure.negative t18624 l18624
def l18628 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t18629 := AffineClosure.positive t18628 l18628
def l18629 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t18630 := AffineClosure.positive t18629 l18629
def t18631 := AffineClosure.negative t18629 l18629
def t18632 := AffineClosure.negative t18628 l18628
def l18632 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t18633 := AffineClosure.positive t18632 l18632
def t18634 := AffineClosure.negative t18632 l18632
end W113Vega13.C00

namespace W113Vega13.C00.N18523
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18523
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18523.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,5120,0x100102111100,[.raw 2 0x37df55f 10 0x1370132012c06012b02]⟩,⟨2,28815,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x30e56,0x1001010100120,[.raw 2 0x1f777df 12 0x13902013701320130022408]⟩,⟨2,48523,0x1001010200110,[.raw 2 0x1f77fd7 10 0x139020132020a020006]⟩,⟨2,88565,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,21885,0x211011000011,[.raw 2 0x3d75ff5 10 0x1360132012b06013402]⟩,⟨2,10369,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x18c2a,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201370132012c06]⟩,⟨2,0x18b24,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,2677,0x1000110121100,[.raw 2 0x1fd775f 8 0x138022404013002]⟩,⟨2,0x22558,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13802240401360132012b06]⟩,⟨2,14744,0x111021000011,[.raw 2 0x357dff5 12 0x1360132012b060138022404]⟩,⟨2,61428,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,36435,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404013802]⟩,⟨2,1899,0x110210000111,[.raw 2 0x35f7fd5 8 0x136022404013102]⟩,⟨2,87499,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,20329,0x100101211000,[.raw 2 0x37ddd7f 19 0x132020535052e052b021d04160215020f0f0f]⟩,⟨2,17373,0x100101211001,[.raw 2 0x37ddd7d 10 0x1320200040139020a04]⟩,⟨2,10856,0x110101211001,[.raw 2 0x35ddd7d 10 0x132020a020006013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18523.length) := [(3957,0,0),(6840,0,1),(6204,0,2),(7478,0,3),(7466,0,4),(7752,0,5),(7645,0,6),(7446,0,7),(7571,0,8),(7725,0,9),(7711,0,10),(6412,0,11),(7863,0,12),(0x1d16a,0,13),(32084,0,32),(56708,0,48),(0x57fba,0,53),(0x1112fe,0,56),(4379,1,1),(8634,1,2),(7794,1,3),(6438,1,4),(6213,1,5),(7119,1,6),(7798,1,7),(6236,1,8),(7805,1,9),(7381,1,10),(7764,1,11),(7063,1,12),(4174,2,2),(7792,2,3),(6762,2,4),(6874,2,5),(7102,2,6),(7182,2,7),(7173,2,8),(7548,2,9),(6515,2,10),(7390,2,11),(7253,2,12),(3433,3,3),(7076,3,4),(6237,3,5),(6936,3,6),(8622,3,7),(7514,3,8),(7662,3,9),(7349,3,10),(6204,3,11),(7663,3,12),(0x5477c,3,53),(16842,3,55),(0x4a465,3,56),(3860,4,4),(8239,4,5),(7522,4,6),(6868,4,7),(8013,4,8),(6851,4,9),(7297,4,10),(7356,4,11),(7257,4,12),(4164,5,5),(7480,5,6),(6292,5,7),(7694,5,8),(6144,5,9),(7492,5,10),(8652,5,11),(7018,5,12),(3735,6,6),(7132,6,7),(7149,6,8),(7277,6,9),(7590,6,10),(7577,6,11),(7513,6,12),(4320,7,7),(7576,7,8),(8703,7,9),(7301,7,10),(5456,7,11),(7887,7,12),(3873,8,8),(7023,8,9),(7229,8,10),(7455,8,11),(6836,8,12),(3913,9,9),(7892,9,10),(6629,9,11),(7178,9,12),(3816,10,10),(6573,10,11),(8092,10,12),(4136,11,11),(7815,11,12),(3312,12,12),(0x32f51,12,55),(0x6842a,12,56),(0x32ae6,15,36),(46581,16,46),(91790,16,55),(0x9fcfb,18,35),(52620,22,35),(0x50632,22,53),(0x167f9b,24,34),(0x431b8,24,36),(0x18797,24,43),(0x864f2,24,50),(0x20f8b,24,53),(0x36464,26,43),(0x4462b,29,36),(0x69f32,29,50),(0xe9bfa,32,36),(87902,32,46),(38992,32,50),(0x1155a3,33,36),(0x8a8c3,34,34),(8581,34,40),(0x164cbb,34,43),(0x515f0,34,50),(44333,34,52),(0x2d4db,34,55),(0x461d9,34,56),(54322,35,49),(0xb8198,35,55),(0xd810d,35,57),(43809,36,40),(0x36326,36,53),(0x1377c6,36,54),(0x16615e,36,55),(0x1cfed1,36,56),(20901,40,48),(18210,40,51),(4467,40,53),(2885,40,55),(0xbc328,43,56),(0x4fd1c,45,46),(88986,46,57),(0x653a3,47,55),(0x108ed9,49,50),(2521,50,52),(0x155d72,50,53),(0x4afed,50,54),(0xf96ca,50,55),(0x288e8,51,55),(0x2bf4c,52,52),(0x28429,54,54),(0x42a0e,55,56),(0x42ee3,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(7920,![2,-3,0,-1,3,-1,-1,4,0,-1,1,-1,-2]),(119,![22,-30,-5,-8,25,-7,-10,40,2,-8,7,-11,-24]),(1724,![5,4,19,9,-9,-17,3,0,-17,-12,18,40,-24]),(660,![16,-7,8,-40,9,0,-7,-13,-7,-4,8,12,22]),(993,![29,20,-20,6,-24,-29,15,22,-31,32,40,-23,26]),(8274,![1,2,-1,0,4,-4,-1,-1,1,1,-2,1,2]),(1797,![13,16,-10,3,40,-37,-6,-14,8,8,-17,14,20]),(251,![24,-37,-28,4,24,4,-5,33,21,6,4,-40,-2]),(39697,![2,-1,0,1,0,-2,0,0,1,0,2,3,-4]),(1872,![3,17,-1,-40,-10,-17,5,12,17,-18,10,-9,4]),(60,![15,-27,-25,-33,19,38,11,-40,2,-22,10,28,9])]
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
theorem conclusion : AffineWireTree.Solves t18523 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18523

namespace W113Vega13.C00.N18524
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18524
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18524.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x23b44,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013902]⟩,⟨2,0x1eebf,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,86564,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,58258,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404013802]⟩,⟨2,69930,0x100120111100,[.raw 2 0x37df55f 12 0x13801360132022408012b02]⟩,⟨2,30835,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,33009,0x110101012001,[.raw 2 0x35dddfd 6 0x13902012f02]⟩,⟨2,2532,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,38696,0x211011000011,[.raw 2 0x3d75ff5 10 0x1360132012b06013402]⟩,⟨2,0x1a88b,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201370132012c06]⟩,⟨2,0x1ad29,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13802240401360132012b06]⟩,⟨2,34914,0x111021000011,[.raw 2 0x357dff5 12 0x1360132012b060138022404]⟩,⟨2,18777,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x1dd52,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,12843,0x110120000111,[.raw 2 0x35dffd5 12 0x13602240401380132012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18524.length) := [(6529,0,0),(14820,0,1),(13714,0,2),(15181,0,3),(13943,0,4),(14192,0,5),(13737,0,6),(13097,0,7),(13633,0,8),(14489,0,9),(13647,0,10),(14578,0,11),(15342,0,12),(6934,1,1),(13750,1,2),(12689,1,3),(14591,1,4),(13219,1,5),(13671,1,6),(15249,1,7),(14514,1,8),(13699,1,9),(13777,1,10),(14038,1,11),(12512,1,12),(7356,2,2),(13131,2,3),(12901,2,4),(13722,2,5),(15214,2,6),(13713,2,7),(14075,2,8),(14016,2,9),(14823,2,10),(14192,2,11),(12752,2,12),(0xd64a4,2,36),(7390,3,3),(15060,3,4),(15012,3,5),(13297,3,6),(14634,3,7),(13925,3,8),(13637,3,9),(13580,3,10),(12085,3,11),(14995,3,12),(0x7ff32,3,53),(7506,4,4),(13928,4,5),(13001,4,6),(14154,4,7),(13911,4,8),(14411,4,9),(13072,4,10),(14037,4,11),(15253,4,12),(7037,5,5),(14606,5,6),(13235,5,7),(13657,5,8),(13959,5,9),(14850,5,10),(13618,5,11),(14799,5,12),(7248,6,6),(13635,6,7),(13870,6,8),(13566,6,9),(14418,6,10),(13789,6,11),(13424,6,12),(6651,7,7),(13795,7,8),(14486,7,9),(13742,7,10),(15591,7,11),(14749,7,12),(6976,8,8),(14101,8,9),(13945,8,10),(14712,8,11),(14027,8,12),(6817,9,9),(13846,9,10),(13774,9,11),(13731,9,12),(7027,10,10),(13449,10,11),(13669,10,12),(0x40845d,10,36),(51040,10,46),(0x9d6a0,10,50),(6808,11,11),(11934,11,12),(7503,12,12),(1052,12,53),(0xd84c2,12,55),(0x1ed28,13,46),(0x319c3,13,57),(43489,15,46),(0xec8b3,18,35),(882,18,53),(0x52dac,18,56),(13281,20,50),(0x118435,24,34),(0x87288,24,36),(0x4cca1,24,43),(98728,24,50),(22946,24,51),(80637,24,53),(59043,26,43),(0x49e7e,29,43),(0x2a22b,29,46),(0x7d631,29,50),(0x97a5e,29,53),(0xdb4dd,32,36),(0x4bd45,32,46),(0x30cc0,32,50),(0x5898a,33,36),(20604,34,39),(0x7b338,34,43),(0x31d4e,34,45),(0x9b5af,34,47),(0x1b071,34,53),(15485,35,40),(0x35e6c,35,54),(0xf65d7,35,55),(0x3456d,36,48),(0xe3c4e,36,53),(0x4c8d7,36,54),(0x40a1a,36,55),(0x891da,36,56),(0x23a3b4,36,57),(6762,40,48),(10061,40,53),(0xec6f4,43,43),(0xa8153,43,47),(0xb5bbb,43,48),(0x92dc1,43,55),(0x2002b,45,46),(0x5b0d6,45,54),(77124,45,55),(0x371b4,45,57),(0x1ef95,46,48),(29854,46,54),(0x5518b,47,47),(68514,47,49),(51113,47,53),(0xad975,47,55),(0x1553aa,49,50),(0x5d7bf,50,53),(0x17f0fc,50,55),(57521,51,51),(0xadfa3,51,53),(30817,51,55),(0x58c4e,52,53),(0x4c2bb,54,57),(0x64a39,56,57),(0xe00ad,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(416,![6,29,-36,2,40,-28,-36,29,11,12,-33,20,3]),(163,![37,-35,-5,-14,19,13,-10,29,6,-18,-2,-40,-12]),(11440,![1,1,3,1,-1,-1,-2,2,-1,-4,2,3,-1]),(58929,![1,3,0,0,3,-3,0,-1,1,1,-4,0,1]),(845,![24,-29,-24,35,28,23,-16,3,-6,-6,-5,-39,40]),(562,![5,-4,-33,-13,-2,-4,18,40,23,23,-18,-37,-37]),(155,![18,-16,-22,13,14,-40,20,-6,2,2,34,16,-5])]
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
theorem conclusion : AffineWireTree.Solves t18524 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18524

namespace W113Vega13.C00.N18525
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18525
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18525.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x201a3,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201370132012c06]⟩,⟨2,73427,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,86959,0x211011000011,[.raw 2 0x3d75ff5 10 0x1360132012b06013402]⟩,⟨2,61376,0x100102111100,[.raw 2 0x37df55f 10 0x1370132012c06012b02]⟩,⟨2,86346,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x18a8d,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,28862,0x1001010111120,[.raw 2 0x1f7755f 8 0x12f020404013802]⟩,⟨2,76608,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020138020404]⟩,⟨2,0x259f1,0x110101010021,[.raw 2 0x35dddfd 8 0x138020404012f02]⟩,⟨2,67778,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x203d2,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18525.length) := [(23227,0,0),(47219,0,1),(47614,0,2),(47411,0,3),(46297,0,4),(48633,0,5),(48143,0,6),(48193,0,7),(48243,0,8),(47918,0,9),(48621,0,10),(46524,0,11),(46927,0,12),(0x25077,0,47),(0x81083,0,48),(0x3259d,0,54),(23773,1,1),(47531,1,2),(47516,1,3),(47092,1,4),(48362,1,5),(47798,1,6),(47852,1,7),(47860,1,8),(47743,1,9),(48056,1,10),(46789,1,11),(47380,1,12),(24091,2,2),(47541,2,3),(47692,2,4),(46847,2,5),(47801,2,6),(47446,2,7),(47625,2,8),(48134,2,9),(47074,2,10),(48459,2,11),(47802,2,12),(0x207138,2,35),(0xbe65e,2,47),(22979,3,3),(48165,3,4),(48223,3,5),(47602,3,6),(46543,3,7),(48097,3,8),(48729,3,9),(47551,3,10),(46558,3,11),(46835,3,12),(0x60252b,3,35),(0x29091,3,47),(0x1476cd,3,53),(0x28fd1e,3,55),(23247,4,4),(47811,4,5),(48072,4,6),(49472,4,7),(48091,4,8),(47118,4,9),(49221,4,10),(47512,4,11),(46934,4,12),(92062,4,40),(0x2cbd69,4,56),(23984,5,5),(47162,5,6),(47095,5,7),(47472,5,8),(47411,5,9),(47031,5,10),(47370,5,11),(48299,5,12),(23748,6,6),(46898,6,7),(47490,6,8),(48013,6,9),(46762,6,10),(48225,6,11),(48008,6,12),(23629,7,7),(47597,7,8),(47998,7,9),(47349,7,10),(47800,7,11),(47096,7,12),(23592,8,8),(46999,8,9),(47475,8,10),(48032,8,11),(48157,8,12),(23253,9,9),(47772,9,10),(48319,9,11),(48506,9,12),(23479,10,10),(48183,10,11),(47755,10,12),(23903,11,11),(46738,11,12),(23543,12,12),(0x113184,12,55),(19997,13,24),(4617,13,40),(0x1b4c3,14,46),(88140,14,47),(73597,15,24),(3655,17,47),(0x28638,17,50),(6999,24,40),(0x2dfb3,24,54),(59828,24,56),(286,29,40),(0x2c556,29,56),(52607,32,32),(75306,32,35),(0x5d0ac,32,36),(0x378f9,32,45),(60864,32,46),(0x519c3,32,50),(0x188a5,32,55),(0x57cdf,32,56),(0x25340,33,50),(0x5e852,33,56),(20445,34,40),(0xad5cb,34,43),(0x1bb176,34,45),(0x74b72,35,36),(0x3a242,35,43),(0x165661,35,46),(2794,35,47),(84764,35,49),(0x59b11,35,55),(20051,36,40),(0x16633d,36,55),(26557,38,46),(6293,39,46),(2788,40,51),(0x13b5d9,43,43),(0x906f1,43,48),(0x28a86,43,49),(0x6bdd3,43,55),(0x6587c,44,56),(0x1e7eae,45,55),(0x134a95,45,56),(39875,46,47),(0x58ce2,46,48),(0x762e8,46,50),(14461,46,53),(0x5415f,47,53),(0x3a59b,47,55),(0xf7335,48,50),(0x1248d3,48,51),(0x109733,48,53),(0x10cd6b,49,50),(0x1ab7a7,50,55),(0x7bfac,50,56),(0x47ba6,51,53),(0x40190,51,54),(0x6fa0a,52,52),(0x7a58b,52,53),(0xaa2bb,53,56),(0x1fb16,54,54),(0x9804e,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(407,![4,6,-33,-2,39,2,-29,40,5,-18,30,-12,-24]),(343,![40,18,-8,8,39,-20,-20,-21,-16,-6,-32,23,22]),(494,![3,3,2,40,-21,-4,6,25,-11,-31,9,16,20]),(2164,![1,-1,3,-2,2,2,2,-2,-3,-4,2,-1,1]),(429,![7,-10,27,-25,21,17,20,-16,-30,-40,23,-13,9]),(821,![16,18,-28,14,-17,39,-7,-18,1,-5,-6,-40,14])]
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
theorem conclusion : AffineWireTree.Solves t18525 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18525

namespace W113Vega13.C00.N18528
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18528
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18528.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,40947,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x1fbd6,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020132020204]⟩,⟨2,84199,0x211011000011,[.raw 2 0x3d75ff5 10 0x1360132012b06013402]⟩,⟨2,0x23b88,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,55769,0x101001010021,[.raw 2 0x377ddfd 10 0x13802012f0224020a06]⟩,⟨2,0x2da98,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,3822,0x110101210001,[.raw 2 0x35dddfd 10 0x137020a020006012f02]⟩,⟨2,57925,0x1001010201110,[.raw 2 0x1f77f57 10 0x12f020137020a020006]⟩,⟨2,0x25e75,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,37714,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,23487,0x1001010200111,[.raw 2 0x1f77fd5 12 0x134012e012b060132020a04]⟩,⟨2,26056,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,13673,0x100101211000,[.raw 2 0x37ddd7f 19 0x132020535052e052b021d04160215020f0f0f]⟩,⟨2,37805,0x110101211000,[.raw 2 0x35ddd7f 12 0x132020a040134012e012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18528.length) := [(7276,0,0),(14597,0,1),(14256,0,2),(0x1db6f7,0,3),(13921,0,4),(14660,0,5),(14145,0,6),(14135,0,7),(14100,0,8),(14222,0,9),(14050,0,10),(14770,0,11),(14907,0,12),(6880,1,1),(14065,1,2),(14746,1,3),(14278,1,4),(14653,1,5),(14174,1,6),(14966,1,7),(14269,1,8),(14643,1,9),(14765,1,10),(14753,1,11),(14440,1,12),(0x51856,1,43),(7557,2,2),(14263,2,3),(14515,2,4),(14162,2,5),(14129,2,6),(15435,2,7),(14231,2,8),(14783,2,9),(15304,2,10),(14211,2,11),(13392,2,12),(7415,3,3),(13706,3,4),(14795,3,5),(13854,3,6),(14224,3,7),(13784,3,8),(14180,3,9),(13905,3,10),(14882,3,11),(15127,3,12),(13342,3,22),(0x125be5,3,46),(0x9e497,3,47),(0x3ea792,3,52),(0x48462,3,57),(7535,4,4),(13877,4,5),(15303,4,6),(13967,4,7),(15242,4,8),(14453,4,9),(14540,4,10),(13591,4,11),(13720,4,12),(0x43022,4,36),(0x3104cb,4,43),(0xeda5a,4,54),(0x430ed0,4,57),(7369,5,5),(13942,5,6),(14224,5,7),(13893,5,8),(14184,5,9),(13957,5,10),(14864,5,11),(15101,5,12),(7565,6,6),(14040,6,7),(15133,6,8),(14312,6,9),(14417,6,10),(13831,6,11),(14023,6,12),(7310,7,7),(14056,7,8),(14443,7,9),(14555,7,10),(14194,7,11),(13832,7,12),(7529,8,8),(14363,8,9),(14466,8,10),(13758,8,11),(13969,8,12),(7164,9,9),(14445,9,10),(14217,9,11),(14071,9,12),(7335,10,10),(13902,10,11),(13572,10,12),(0x25c24f,10,36),(0x25755f,10,45),(0xb5552,10,57),(7505,11,11),(15221,11,12),(7923,12,12),(0x5ec39,15,36),(40209,15,57),(89383,22,24),(0x9fa5e,22,35),(0x2e98d,22,45),(6395,22,47),(82434,22,50),(0x151703,24,34),(0x161eb7,24,36),(0x7ae36,24,43),(0x4daa9,24,54),(0xb3819,24,55),(0x664d0,24,56),(12740,29,36),(0x32615,29,43),(0x1e22d,29,45),(0x9be85,29,55),(3405,31,32),(0x1cdc6,32,36),(10336,32,46),(0x3eb89,32,55),(0x1050a2,33,36),(41276,33,45),(12568,33,54),(0x5bccd,33,55),(0x1e3279,34,43),(0x7d279,34,51),(0x10c2f6,34,53),(3665,35,47),(0x57113,35,52),(0x64206,35,53),(17411,36,38),(14018,36,40),(0x1197ab,36,43),(0x191b41,36,48),(0x2637ef,36,53),(0x360aaa,36,54),(131,40,40),(10879,40,56),(7718,40,57),(0x9f6bd,43,43),(0xa9d0c,43,46),(0xf432f,43,51),(0x226fe,43,55),(0x373eb,43,56),(0x1fdfe,45,46),(55526,45,54),(0x456b8,46,47),(0x899c1,46,50),(0x18c8f,47,47),(11336,48,57),(0x26110,50,57),(0x5eb13,51,53),(0x88018,53,53),(0x115b14,53,56),(0x9c044,54,54),(0x10385e,54,56),(0x902fe,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(913,![15,-4,-14,0,40,-11,-22,28,-14,-16,7,8,1]),(34,![17,0,-25,24,-23,22,-16,-8,-17,-6,-19,27,40]),(57110,![3,-1,1,-2,1,4,1,-1,-3,0,-1,-3,-1]),(45888,![2,4,3,0,2,-4,2,-2,-1,-2,-4,1,2]),(301,![0,22,40,5,-27,1,-31,22,-29,2,9,8,-14])]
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
theorem conclusion : AffineWireTree.Solves t18528 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18528

namespace W113Vega13.C00.N18531
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18531
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18531.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1014410643e045e9072,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x84da83480d3a2c4e66,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2523de9fdcb666fa668,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0xa0bdc2ba2096b9dd6e,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1290611b8326efa9b6a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x7a9d6d95a626fa5540,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x28677d87cf1222e0a6,0x211011000011,[.raw 2 0x3d75ff5 10 0x1360132012b06013402]⟩,⟨2,0x270d7bc6d8900ada34,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340201360132012b06]⟩,⟨2,0x139039abe16b198828,0x1011010201110,[.raw 2 0x1d77f57 10 0x12f020a040137020004]⟩,⟨2,0x45442c083ec7275e88,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013702]⟩,⟨2,0x495c323d1d1b8980ec,0x101001010021,[.raw 2 0x377ddfd 19 0x138020539053314240220021604140210140f]⟩,⟨2,0x167cbba8310e1c56512,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x12c9eb463a0ae4f1b4,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩,⟨2,0x8821f5f8c7dd845158,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x853fb6490f7e95d48e,0x101101210001,[.raw 2 0x375ddfd 29 0xa3b053814371e2e192c01280e1d021b02180e120a004b170139020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18531.length) := [(0x64ddb7880ba1289e2a8,0,13),(0x3f708f432cad4c55de,0,40),(0x68ec88134a26ea6a80,3,18),(0x49b29078f4bdfaa84,3,23),(0x121754a0056927943f0,3,26),(0x71d00eed72762ea3b38,3,47),(0x93d981a184dc1a29e30,4,54),(0x6d691847b8e090df88,11,24),(0x2cf62e398af2a404248,13,36),(0x363fd21b9475ecae45c,13,56),(0x13c3a37cd9514f3a270,14,56),(0x353f58e7f35c79cb074,15,36),(0x3624e1f921a7d890,16,24),(0x2d41b9df64b6653510,16,59),(0x5c214104f12ac2879a,18,52),(0x154abb5d7370fdd9b8e,18,56),(0x3a6622c25e7651ed66,19,56),(0x5abdea9be2f39c4350,22,43),(0x509304b18c6fca48354,22,59),(0x1b77835e4e4f6847e4e,23,56),(0x134761adffa27457c774,24,34),(0x772c99853fb60711584,24,36),(0x1cbb1d5618e5c0508c,24,40),(0x872ddbe0c30279c96ac,24,43),(0x528e8fbfe72fa0e7f9e,24,50),(0x58c792183ef04b3628c,24,56),(0x134aaba391aa246e232,24,57),(0x3c2c2a6400277184a96,24,58),(0x715f74f95e7dffee14,25,43),(0x11a172e3796ea5a4f42,25,59),(0x2caf64d5776caa8e89c,26,36),(0x76e1238f8e520c0d82,26,56),(0x62ece59237dd5204914,29,36),(0x7b76d58fc0301e17a,29,40),(0x77c8952602591d14e6e,29,43),(0x1662bc290c2db623b6,29,53),(0x5d074ec67e9093688be,29,55),(0x302404bf408675dcc68,29,56),(0x10f4656208435d38688,29,58),(0x36128fed36a6c5be9c,31,56),(0x2fdf8b0b0de1f56abfa,31,57),(0x1ca0ca88d5ca1f178c,31,59),(0xd369e2f9f8fc74f3884,33,36),(0x1317915a608a48ca76,33,40),(0x421bcdf2781fbde114,33,53),(0xaef351f5febcea2216,33,54),(0x14c2d89aabb47ea52ac,33,55),(0x21fe190d4ef63dec892,33,56),(0x286d79fa15979bb0246,33,58),(0xcfb3c42ef3113d1452,36,38),(0x1d5357d1e1acf0bf76,36,40),(0x7919f1192dbde35ca8c,36,54),(0x58362577a3c6bda2ff,40,43),(0x13d7d40199c775378b,40,56),(0x2b983fee9e444ac8202,43,43),(0xf1baea32fe213b05143,43,57),(0x8aa60b9bf5bc37bc171,45,54),(0x48e201e60b166d39886,46,52),(0x18298afe8ec961e216f,46,53),(0x1570e14d81260e3d585,46,54),(0x227c36dfa823b5d7dbc,46,57),(0x2c0fc4f2927abdfe656,47,52),(0x268e881e1458681264e,49,53),(0x111092824f61fc4fad60,50,59),(0x3cc8aee6315d265b38e,51,59),(0x6f77ec565636406f6cf,52,52),(0x5e3a17c02a0c4eece6,53,53),(0x9bb7e9554e979a68fc,53,56),(0x24ca3bfc352692e2102,54,54),(0x3c43ba26da567918848,54,57),(0x114c121b9238930b57,57,59),(0x17db8e7ad55f76b74ec,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x8d4eed201c6c146848,![3,-2,2,-1,2,-4,0,3,3,0,2,-2,-3]),(0x3f4c44b7ba624f9968,![1,2,1,4,0,-1,2,1,-1,-2,-2,-2,0]),(0x2e152b52615f06eec,![18,-11,1,-2,25,-40,-25,13,17,-1,19,21,18]),(0x7cc2faa8512a06cf08,![0,2,-1,2,2,0,-1,-1,-1,-1,-2,-1,4])]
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
theorem conclusion : AffineWireTree.Solves t18531 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18531

namespace W113Vega13.C00.N18534
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18534
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18534.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xf80ed931b47acef6,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020132020204]⟩,⟨2,0x5680ffda1aad36fa4,0x211011000011,[.raw 2 0x3d75ff5 10 0x1360132012b06013402]⟩,⟨2,0xb47b2d7c057c97fb2,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x4bb2cc8b9ca17ad74,0x1001010200111,[.raw 2 0x1f77fd5 10 0x12e020c040132020a04]⟩,⟨2,0x14132b68d8fa751ac,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0xcdb2ba7b23072d1c6,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x2050651c90251256a,0x100102111100,[.raw 2 0x37df55f 8 0x132020204012b02]⟩,⟨2,0x6590879ab8ed4c088,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x54517cabf5b7f26b2,0x1211010000111,[.raw 2 0x1d77fd5 8 0x136020c04013202]⟩,⟨2,0x12a46bfeba83509364,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x9b61089237f0035ea,0x110101011020,[.raw 2 0x35ddd7f 12 0x13b020a020306012e020c04]⟩,⟨2,0x26695f4c3a5377130,0x1011010200110,[.raw 2 0x1d77fd7 12 0x13901360131060132020004]⟩,⟨2,0x38cc3026a2584b70e,0x1011010200111,[.raw 2 0x1d77fd5 36 0x2933901fa36029335192e192b092901286e1d641802b61601c81503f4000a9419013202]⟩,⟨2,0xfa5f7d74af156d5a8,0x1001010121100,[.raw 2 0x1f7775f 8 0x13c020130022404]⟩,⟨2,0x8a2e6ef88c55a7c2e,0x100101211000,[.raw 2 0x37ddd7f 36 0x1320202933901fa36029335192e192b092901286e1d641802b61601c81503f4000a9419]⟩,⟨2,0x4bc1a9326ed73f04c,0x100101211001,[.raw 2 0x37ddd7d 12 0x13202000401390136013106]⟩,⟨2,0xa2a684064e0122e7a,0x111021000011,[.raw 2 0x357dff5 12 0x1360132012b06013c022404]⟩,⟨2,0xb2890914bef354616,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x2ffefbf9867251dc6,0x101001020011,[.raw 2 0x377dff5 10 0x13802013c0224020a06]⟩,⟨2,0x743e7a36454ea0a,0x101001010021,[.raw 2 0x377ddfd 19 0x138020539053314240220021604140210140f]⟩,⟨2,0x193c2b6ab75f467a2,0x101101210001,[.raw 2 0x375ddfd 25 0xa3d0a370535232e192c052b01280a1d0c1241130139020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18534.length) := [(0x2b6ba9738f5267fad0,0,24),(0xaa08abd414870621a,0,40),(0x85bd12eb6682b6e3d6,0,56),(0x7cdb8acc011c8da302,0,60),(0x70affee71735cc8ba4,3,24),(0x4d4ae0deb01071265a,3,51),(0x17144a892910e24348e,3,52),(0x51fa84be80b9a80498,3,60),(0x9bcb23e55a1c1f4456,12,56),(0xb4ec2639f50ea8c64,13,36),(0x23fdf963f4a001cc82,13,43),(0x1898024910847b49be,14,59),(0x5d1a594121d8995c30,15,36),(0x9413abf99c38667de,17,43),(0x7832268537a9d99cc,17,55),(0x81a75d6d48b2864c2,17,57),(0x50dd1781ac491f3b2,18,43),(0xcbec697c85dbbee06,18,53),(0x86ce697714445f7ec,18,56),(0x2978b937b99f7e6e40,18,57),(0x39446ebcf40af4a982,22,43),(0x1de1a1ac6baba9c2d4,24,34),(0x41555bbe161e503ee,24,40),(0x7a5341db390865e56,24,43),(0x8082cd6f2c69ce344,24,51),(0x1edc18d408e9dd6d6c,24,56),(0x2a5cc41c40cd055bde,24,57),(0x584a57e91fc30e486,25,43),(0x10b0bd984d5b178dd2,26,43),(0x12e6fa69c9cbd75f80,27,55),(0x4c99df1d4bc2ea60,27,57),(0xdf0ea1d8803c53be0,29,43),(0xa46303d7f3c49772,29,55),(0x70e8dafa471b14bb8,31,53),(0x114c6028e420aaf48e,31,58),(0x6efe596760f6477be4,33,36),(0x1271c6575522be73e,33,40),(0x94d3863a4b2280afc,33,54),(0x10ea9a76ff3db86da4,33,59),(0xf005d321942e7dbe7a,36,48),(0x648d556ba4c66502de,36,60),(0x932ddf9bc24f6ddea6,36,61),(0x2673e7c2f7bc90a3f,40,54),(0x4b6a4f785794ee49e,40,56),(0x70f0bad84bf56596a,40,61),(0x3a2bfe60f8d5fb485f,43,49),(0xf3c0e69f0c3b76840,43,56),(0x57b07fc920a61ec739,45,54),(0x2b01b90c7dfd4b1eb,45,61),(0x708e75d3a64c75d06,46,53),(0x132282e6b49ff64daa,47,47),(0x37f9053c298b82eb1,47,53),(0xaba1d01b20d3dd5e32,49,55),(0x1c9b163bd23b9819cd,51,52),(0x1b18a3aa7a80dd10db,51,56),(0x5f2f05d2812f046124,52,52),(0x3736a34662df0cc797,52,59),(0x2707910b84da4c3d9c,53,56),(0x1a1fc2e38282e64035,53,59),(0x2aca429637fd4986fa,54,59),(0x47d03a41cc83b46354,54,60),(0x1d8650bdfbdacf046c,55,61),(0x903d777ce796e3960e,56,56),(0x152912afcff8d196f1,57,61),(0xa15fbd0ed883851d7,59,59),(0x1070403134705f9875b,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1696b40f9420b037c,![2,0,-1,1,-1,0,0,-2,0,-1,4,2,1]),(0x82a4c33c62a7500ec,![0,3,-4,1,0,2,-3,-1,1,2,0,-2,-1]),(0x21f9860d50a325897c,![3,-1,-1,4,0,0,1,-2,-1,1,2,2,0]),(0x28d6d8ab7ea11f344,![3,1,-4,-4,1,-1,3,-2,3,-3,1,-1,3])]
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
theorem conclusion : AffineWireTree.Solves t18534 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18534

namespace W113Vega13.C00.N18535
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18535
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18535.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x51b346217a5f82da,0x1211010000111,[.raw 2 0x1d77fd5 8 0x136020c04013202]⟩,⟨2,0xeb73f0fd2119184a,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x16a21948108ef594,0x211011001011,[.raw 2 0x3d75f75 12 0x1360132012b020308013502]⟩,⟨2,0x504a2aa8f2878332,0x1011010200110,[.raw 2 0x1d77fd7 12 0x13901360131060132020004]⟩,⟨2,0x241450af56e66044,0x1011010200111,[.raw 2 0x1d77fd5 36 0x2933901fa36029335192e192b092901286e1d641802b61601c81503f4000a9419013202]⟩,⟨2,0x1ddfa219e4e7dffe,0x1011010201110,[.raw 2 0x1d77f57 10 0x12f020a040137020004]⟩,⟨2,0x23c5dff49d99b254,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0x14c299c8b6c76af2,0x2011011001011,[.raw 2 0x3d75f75 8 0x12b020304013502]⟩,⟨2,0x1119d27398f00df98,0x1001010121100,[.raw 2 0x1f7775f 8 0x13c020130022404]⟩,⟨2,0x60884e769910daa0,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340201360132012b06]⟩,⟨2,0x1348754e18f43a8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x17f59d6d973bea24,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13c02240401360132012b06]⟩,⟨2,0x91bae95c27a7f850,0x111001020011,[.raw 2 0x357dff5 8 0x13002013c022404]⟩,⟨2,0x6d7376d64f35c32a,0x111021000011,[.raw 2 0x357dff5 12 0x1360132012b06013c022404]⟩,⟨2,0x803c46d86569bd82,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x34dc113c91f1f53e,0x110101010020,[.raw 2 0x35dddff 19 0x13b020a04053d0538021f0218041602120a0d]⟩,⟨2,0x556ba9baa81bd4c4,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x350e881e79c6ee08,0x112010000111,[.raw 2 0x35f7fd5 6 0x13602013102]⟩,⟨2,0x49f61cbfb2ae8ad0,0x100120111100,[.raw 2 0x37df55f 12 0x13c01360132022408012b02]⟩,⟨2,0x277f182f25bb25c2,0x101101210001,[.raw 2 0x375ddfd 23 0xa37052e021d021c02180212020e0a000f110139020304]⟩,⟨2,0x1068d7c8db250548,0x100101210000,[.raw 2 0x37dddff 22 0x13702012a01290128012701261421141a461601af11]⟩,⟨2,0x3c6854e46181981c,0x100101211000,[.raw 2 0x37ddd7f 36 0x1320202933901fa36029335192e192b092901286e1d641802b61601c81503f4000a9419]⟩,⟨2,0x3b5918233a3e514,0x100100111120,[.raw 2 0x37df55f 29 0x193b0a360f340f32142f052e32220c210220021a021802143219012b02]⟩,⟨2,0x2ad09d1dbd4de8be,0x101101010020,[.raw 2 0x375ddff 14 0x13b013601310601390203020006]⟩,⟨2,0x41894af292e73f02,0x110012000110,[.raw 2 0x35f7fd7 8 0x13a020131020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18535.length) := [(0x281527313f10e3de,0,38),(0x36710c8ad2d250c4,0,40),(0x11cbac6361806b228,3,18),(0xf4c49270b8b34820,3,22),(0x22eebbb53cde28814,3,26),(0x196c493bb147ef120,3,31),(0x10e0d28b8d99936e,13,43),(0xe013a41706be3aa6,13,54),(0x8b9a8743c2aa7a58,14,31),(0x4083ef5b0cec56,14,40),(0x1ec478e580550a7a,14,45),(0xa695c0295e619912,14,51),(0x611647aa6bf70f42,14,56),(0x147368a64ff52258e,14,61),(0xd83cce2f2b98754,15,53),(0x82ab6917803785c,16,22),(0x1350b008b50b2b52,17,40),(0x9a8374eee0777236,17,55),(0x710611ee1c7676110,17,61),(0x343010c8da308b74,18,18),(0xdd3299a25d996e4,18,40),(0x465989a49d396db6,18,49),(0x3323e12ba0bafc36e,18,56),(0x146ac86bac08ace6,18,60),(0x1378b9e8bec0ccae4,19,43),(0xb9909e05e0535ce4,22,22),(0x1643848d1376d908,22,31),(0x23cdeca8796e4344,22,40),(0xc64a3651cbfe24a,22,50),(0x661b990861d73461e,22,61),(0x92f0a6b105c311ec,23,24),(0x86637060d4300694,24,24),(0x9432e79524f4566c,24,31),(0x327bea96c031205a,24,40),(0x10d98ff8f62cf282e,24,46),(0x1266baf287fb10c94,24,56),(0x16e211c7ad02e0412,24,59),(0x42e91919853cca470,24,61),(0xe24f31645f085b20,25,54),(0x1b59065a3a8ead64,26,52),(0x2777834037a05ff70,28,49),(0x1e4b5b027ed9923cc,29,29),(0x5dc181c3ee02df16,29,53),(0x7d8712d678b07a00,29,59),(0x36f14d2a1b13ce7ca,29,61),(0x16a30b029eeb76580,31,32),(0x1e6e3b1e8b7a5164,31,33),(0x1b9201ef22626d7b8,31,54),(0x15d173cd6eafff6a,33,40),(0x2892e86583ebc52e2,33,43),(0x5425908726fcfe06a,33,52),(0x11775dda9e6f1440a,33,61),(0x16fd88c74f696314,39,43),(0x28d5fba67ed3670a,40,53),(0x1a5646193458d1bd,40,54),(0x44c92a894f880a4,41,43),(0x4201f882b6337d8f9,43,51),(0x1f9aab725ad37264,45,54),(0x18d28216fa56196ac,49,49),(0x1b009e2d8d2790ffb,51,52),(0x54df943a7711dd131,52,52),(0x1f3886d0b067da784,54,61)]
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
theorem conclusion : AffineWireTree.Solves t18535 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18535

namespace W113Vega13.C00.N18536
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18536
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18536.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x300f21b44da6c8fbbe,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x3a032030de9913dc28,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x37edf180e3396415ae,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020132020204]⟩,⟨2,0x691b138e8bd85ad5e,0x100102111100,[.raw 2 0x37df55f 8 0x132020204012b02]⟩,⟨2,0x4a470ca85d65284f16,0x110101010021,[.raw 2 0x35dddfd 8 0x13c020404012f02]⟩,⟨2,0x50d076c6479fc67844,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0xbbd20593c9ea9efa8,0x110101000021,[.raw 2 0x35ddffd 28 0x13c023c3b233923334630692f02260e203a1a12180a140e0f01e117]⟩,⟨2,0x3f4d6565de3d62288e,0x1001010200111,[.raw 2 0x1f77fd5 10 0x12e020c040132020a04]⟩,⟨2,0xcbe8b3bf506f504d2,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f02013c020404]⟩,⟨2,0x26e0ae573e49701a36,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0xa99bd6aeb50604138,0x100100111120,[.raw 2 0x37df55f 29 0x193b0a360f340f32142f052e32220c210220021a021802143219012b02]⟩,⟨2,0xbc1cd310f9c2aedca,0x211011000011,[.raw 2 0x3d75ff5 10 0x1360132012b06013402]⟩,⟨2,0xc13216427cebe182a,0x211011001011,[.raw 2 0x3d75f75 12 0x1360132012b020308013502]⟩,⟨2,0xa2ac9f0b623115eea,0x112010000111,[.raw 2 0x35f7fd5 6 0x13602013102]⟩,⟨2,0x5e2ed40f7bf0cb6c4,0x1011010200110,[.raw 2 0x1d77fd7 10 0x1390209040132020004]⟩,⟨2,0x3665695358b0a8cf80,0x101001010021,[.raw 2 0x377ddfd 19 0x138020539053314240220021604140210140f]⟩,⟨2,0x17dafe3e4d9b5d3960,0x1001010111120,[.raw 2 0x1f7755f 28 0x3c3b233923334630692f02260e203a1a12180a140e0f01e117013c02]⟩,⟨2,0x10680ba0aabb2cb278,0x100101211000,[.raw 2 0x37ddd7f 36 0x1320202933901fa36029335192e192b092901286e1d641802b61601c81503f4000a9419]⟩,⟨2,0x43cb05e7b58fdd8682,0x1001210110100,[.raw 2 0x1f775df 32 0x19390f3741350f2e282d1e2b01281a1d041b04194e180a15019b19013c020304]⟩,⟨2,0x5bd571fee00d8b134,0x1001010110120,[.raw 2 0x1f775df 28 0x193a55393c38193501270126141d1e1a0a192218018715013c020304]⟩,⟨2,0x3f2ef3fc2a79a9518,0x100102111000,[.raw 2 0x37df57f 8 0x13202012b020204]⟩,⟨2,0x23b3875f27c1b3c206,0x100101210000,[.raw 2 0x37dddff 22 0x13702012a01290128012701261421141a461601af11]⟩,⟨2,0x21d15757aec338f144,0x110101210000,[.raw 2 0x35dddff 10 0x137020a04012f020004]⟩,⟨2,0x2267873a3c395808c,0x1011200011,[.raw 2 0x3f75ff5 12 0x132012e012b060134020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18536.length) := [(0x29d459b3ab79d52e3b4,0,13),(0x9be648a1eaaa6f8dc4,0,15),(0x1268b55ce126b8cfd8,0,40),(0x80cc4a28e6e4ca9c58,3,33),(0x4458b8c869d61fcf80,10,40),(0x77924b024be679e99a,13,56),(0xd0cd8be6445039ea40,14,57),(0x8d059c6ffc638b1ee8,14,58),(0x7f50e231b06758b730,14,59),(0x9b831f8c776262c10,14,60),(0x835e7752c1cd206ff8,15,54),(0x2aae246253ed31b29e,15,60),(0xd75e93b7c2b90870c,17,57),(0x1031e4d30de6add818,18,52),(0xb6a5b9d6659db825aa,18,56),(0x91676218b0fecea8b0,21,60),(0xa7ca4d1158648a268,22,26),(0x21bfc608621558222c,22,31),(0x120b544251c690f222c,22,46),(0x669af5abbb065980bc,22,57),(0x530cc70405ca7387a,24,38),(0x5458dee6fa3baaa60,24,39),(0x14693ae2bef84b50c2,24,40),(0x90004f00f03a604c5c,24,54),(0xe8e794dd493cf6cf48,24,55),(0x10a5fc1bfde305195a,24,56),(0x6eb5d873da65d64326,24,57),(0x6e1baaefd1339d151a,24,58),(0x427c098a6b188e5122,24,59),(0x5a1476b7b6b9feaa8,25,53),(0x1e379ca8cfe9491a66,26,52),(0x5f70d4dcb531373d00,26,56),(0x78541bcef660df8122,28,55),(0x199dd928b553a0341e,28,57),(0x24ff0f62d9b2bc4946,28,59),(0xd89b9001bbfa90567a,29,55),(0x2be03d6d3a4b79f46e,29,56),(0x8117b10c7cc3a727a4,29,59),(0x1ff24ed3b75e60bcb6,30,43),(0x7397d9bcfb8d74f74a,31,53),(0xaa086153dc483900b2,31,54),(0xac6437153f51ee6054,31,60),(0x1ee31ef415adfc3d34,32,32),(0xdba3f298ec7501a15e,32,50),(0x188e5f2f32ce555ef2,32,57),(0xccea3a176b204c9854,32,58),(0x10dcedeb2f19e27ebf2,32,60),(0x19890d0c4fc3c299ac,33,35),(0x27f99296a6abac016,33,40),(0x2f5a6fe4c70e0b3066,33,57),(0xe16dd42c68f436ee00,33,60),(0xd0131ae278514424e2,36,54),(0x7ded838aec76096b4,38,43),(0x2ac72da9343a75904,39,43),(0xc9bc70be14cdeccf1,40,48),(0x54e40c6da6288c19b,40,52),(0x7eacb332a576d66eb,40,54),(0x1d1d4c3ee7f29ead3c,41,43),(0xa3e60d8643a1f1880,41,53),(0xc9f2b48a6886d39b,42,60),(0x4fddc5114a6bf1d7c7,46,53),(0xa100b30b83debcc637,48,51),(0xd1256a3cc00c3ecaa0,49,49),(0x2cd2f0477c8fdef63c5,52,52),(0x14718178aa3d7c358c0,53,59),(0x1818ba723866e4e32f2,54,59),(0x2f6423f78a64360801,56,56)]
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
theorem conclusion : AffineWireTree.Solves t18536 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18536

namespace W113Vega13.C00.N18537
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18537
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18537.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2c757,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,47508,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,24605,0x211011000011,[.raw 2 0x3d75ff5 10 0x1360132012b06013402]⟩,⟨2,0x2730a,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x22c3e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,66785,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x28bc6,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x21ff6,0x101001010021,[.raw 2 0x377ddfd 19 0x138020539053314240220021604140210140f]⟩,⟨2,69970,0x1001010200111,[.raw 2 0x1f77fd5 17 0x135012f012e012b0200020b0132020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18537.length) := [(13941,0,0),(27748,0,1),(27778,0,2),(27824,0,3),(28093,0,4),(27720,0,5),(27726,0,6),(27935,0,7),(27761,0,8),(27707,0,9),(27901,0,10),(27824,0,11),(27764,0,12),(23122,0,40),(0xf87ce,0,56),(13897,1,1),(27834,1,2),(27824,1,3),(27653,1,4),(27912,1,5),(27734,1,6),(27835,1,7),(27755,1,8),(27821,1,9),(27805,1,10),(27820,1,11),(27888,1,12),(13798,2,2),(0x337ba8,2,3),(27989,2,4),(27527,2,5),(28344,2,6),(27555,2,7),(27931,2,8),(27798,2,9),(27665,2,10),(27866,2,11),(27622,2,12),(0x3de3a,2,50),(13957,3,3),(27913,3,4),(27659,3,5),(28002,3,6),(27693,3,7),(27749,3,8),(27784,3,9),(27743,3,10),(27894,3,11),(27838,3,12),(0x6adc2,3,14),(0x2f3a78,3,35),(0x2fcd67,3,43),(0x11a204,3,45),(0xaab0d,3,46),(0x308227,3,47),(0x16f6f9,3,53),(14196,4,4),(27876,4,5),(27029,4,6),(28542,4,7),(27508,4,8),(27573,4,9),(28276,4,10),(27571,4,11),(27853,4,12),(14333,4,45),(0x75aec,4,54),(13713,5,5),(28644,5,6),(27248,5,7),(28096,5,8),(27817,5,9),(27519,5,10),(27958,5,11),(27509,5,12),(13396,6,6),(28293,6,7),(27585,6,8),(28063,6,9),(28139,6,10),(27308,6,11),(27940,6,12),(13838,7,7),(27894,7,8),(27569,7,9),(27750,7,10),(27965,7,11),(27541,7,12),(13934,8,8),(27951,8,9),(27930,8,10),(27539,8,11),(27699,8,12),(13957,9,9),(27722,9,10),(27775,9,11),(27628,9,12),(0x124ae1,9,55),(13920,10,10),(27757,10,11),(27489,10,12),(0x3fe8b,10,46),(14064,11,11),(28440,11,12),(14163,12,12),(0x5503a,13,58),(0x9d801,14,56),(0x13f729,14,57),(0x32495,15,58),(79332,19,58),(85112,20,55),(0x828b1,24,35),(0x101061,24,36),(0xd181c,24,43),(0x4d802,24,45),(0xf267e,24,54),(0x5a807,24,55),(0x84e08,24,56),(0x40f44,24,57),(3956,25,58),(39641,29,43),(0x5f01a,29,45),(80068,29,46),(0x1a10b,29,55),(0x4c16b,29,56),(0x82f3a,32,55),(88349,32,56),(0xcdb18,33,36),(7344,33,40),(0xbe2e7,34,58),(0x1609c9,36,36),(0x3603bd,36,43),(0xac438,36,45),(0x3d58b,36,51),(0x9ed43,36,53),(0x2e9ea4,36,54),(30830,39,57),(87666,40,43),(16253,40,54),(30478,40,58),(0xa0c5f,43,43),(0xccc83,43,46),(0x383c1,43,51),(0x88408,43,54),(0x2844b4,43,56),(0xd4a4d,43,57),(0x59e62,44,56),(0x214ab1,45,54),(0x35a32,45,56),(0x25788,46,46),(0x4fe83,46,50),(0x2b13a,46,54),(0xe5c17,46,57),(0x20a43,47,47),(0x6958c,47,50),(0x2ccb3,47,57),(0x2524c1,47,58),(0x6a6b4,49,58),(0x2ffed,51,53),(65925,52,58),(0xeb75b,53,56),(0x485cb,53,58),(0x33677,54,55),(0x8c1ce,54,56),(0xa74f6,55,57),(0xca97f,55,58),(0xbea68,56,56),(0x33a51,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1102,![13,-4,-2,0,40,-13,-11,21,-8,-13,14,-3,-5]),(591,![1,3,-6,5,1,-9,-11,-1,-14,-10,-12,34,40]),(399,![2,-2,-6,-40,-2,1,-15,2,20,-2,-3,8,-1]),(494,![0,4,-17,-6,19,-26,40,-22,11,-5,-13,13,-10])]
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
theorem conclusion : AffineWireTree.Solves t18537 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18537

namespace W113Vega13.C00.N18541
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18541
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18541.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x310f59379d40,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x9c4daa53ca4,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x2d6c2e72928,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0xb76ebd280,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340201360132012b06]⟩,⟨2,0x86e64462580,0x1001010121100,[.raw 2 0x1f7775f 8 0x139020130022404]⟩,⟨2,0x89a149aa3e8,0x100120111100,[.raw 2 0x37df55f 23 0x53b053a0a370a360a32021f021a0418020f1413012b02]⟩,⟨2,0xfbefc8fdc92,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404013902]⟩,⟨2,0x8ce82cc8c9e,0x1011021000011,[.raw 2 0x1d7dff5 23 0x12b02053b053a0a370a360a32021f021a0418020f1413]⟩,⟨2,0x310f009a96a,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x2d01fdf8530,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x5c3a0bbc878,0x1210010001111,[.raw 2 0x1df7f55 8 0x13b020137020904]⟩,⟨2,0xaa1531aff56,0x201101110000,[.raw 2 0x3f5d5ff 8 0x137020904013b02]⟩,⟨2,0x32a2ee2298c,0x1121110000,[.raw 2 0x3f5d5ff 23 0x53a0a3705360a32052e142b0220021d06180f13013b02]⟩,⟨2,0x566a41dc3ae,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x294e37b36be,0x110121000011,[.raw 2 0x35ddff5 12 0x1360132012b022408013902]⟩,⟨2,0x10380495b508,0x111021000011,[.raw 2 0x357dff5 17 0x1360132012b06013a0138013501330209]⟩,⟨2,0x4750c7cc8bc,0x110101211000,[.raw 2 0x35ddd7f 12 0x1380132013006012e020c04]⟩,⟨2,0x207c6ce07f0,0x100101210001,[.raw 2 0x37dddfd 12 0x13702000401380130012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18541.length) := [(0x1b6e758d346c,0,13),(0x19d7569b4dc,0,40),(0x1006db0aaae,0,57),(0x437ff3efabf8,2,47),(0xbd0279774,3,40),(0x506f905030f2,3,57),(0x1f7c3aeee564,14,36),(0x9c5773dbc7e,14,43),(0x158f75112d3e,14,47),(0x1be2ad8c4,14,58),(0x4893f3d2486,14,59),(0x9825f9940e,15,56),(0x2686841370,16,56),(0x36f12215a258,17,36),(0xc7589c1bc58,17,47),(0x1a65b9815b26,17,55),(0x5238b20b4dc4,18,57),(0x3c596a13614,20,56),(0x2ccbea4298d8,22,43),(0x2b9bf9003384,22,46),(0x20c34dce0bb8,22,47),(0x31d9fdb12aa2,22,55),(0x30530499836a,22,56),(0x1b3367d24622,22,58),(0x2f409e5dd0,23,24),(0x9ca2bd0a472,23,43),(0x426eb6b0e64,24,25),(0xdd7a33acaae0,24,34),(0x325cf1055386,24,43),(0x2ea63823b5b0,24,50),(0x7fded576fa,24,51),(0x3313d3dd1d54,24,58),(0x3c97ba7f0fa6,24,59),(0x23454f118ee4,27,43),(0x1ad9d0e95754,29,29),(0x661438c0b90,29,34),(0x458271dff14,29,36),(0x6008f98b36cc,29,43),(0x2dd0a7d145e8,29,53),(0x1ebb11636d8,29,54),(0x34f86f15060c,29,55),(0x165050f861ee,29,59),(0xf770f9b1eb0,31,32),(0x10aad1f3df18,32,36),(0x11c1d7358414,32,46),(0x1e769b691380,32,56),(0x2f00cc1d2da,33,43),(0xdce7195a040,33,45),(0xef8c1bfcbd8,33,53),(0x3f687e7d1394,33,55),(0xd96da9f9240,33,56),(0x41a919f43ee6,33,59),(0xaf9416fbf202,36,53),(0x50b17247dfa0,36,54),(0x3e6e1de9dd,40,43),(0xcebab4da6e,40,59),(0x28a047b6bb28,43,43),(0xfa379044c33,43,51),(0x135f2399682c,43,54),(0x99e8010fd06,46,54),(0x4944cb7ee9f2,46,57),(0xd009e7bd83c,49,50),(0x136ba56aed8c6,49,55),(0xb97301ed31d,49,56),(0x5ddeeeebbbb4,50,56),(0x20c104cbd221,54,54),(0x1db5ae14f376f,54,55),(0xe2396ee84a6,54,58),(0x316e21127e54,54,59),(0x1145d940e603,56,56),(0x8fe908eecf1a,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x14c3e59839e8,![1,0,-1,2,-2,4,0,-2,-3,2,-1,1,1])]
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
theorem conclusion : AffineWireTree.Solves t18541 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18541

namespace W113Vega13.C00.N18543
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18543
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18543.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0xd9d7379cc5bd5d58,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x5ab7bcac4618fcc8,0x1101210000,[.raw 2 0x3f5ddff 12 0x13b02012d0222020c020308]⟩,⟨2,0x224a0b779e812b98,0x100120111100,[.raw 2 0x37df55f 25 0x53c053a0a370a3605340532041f021a0218020f1415012b02]⟩,⟨2,0x1de5ab85ea1751c0,0x1001102110000,[.raw 2 0x1f5f5ff 15 0x13b01350131012b0209012d020304]⟩,⟨2,0x143fc2be8b81bdee,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x58885ddeb7efb33a,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13c02193a232d022a46240a210a1f0e1b0a0d7811]⟩,⟨2,0x73643c3521fc4c88,0x1001010121000,[.raw 2 0x1f7777f 27 0x13c02503a01a035372d372b01297421361d0a1b2a150a0d02d915]⟩,⟨2,0x2d9c41545eac0780,0x1211010000111,[.raw 2 0x1d77fd5 8 0x136020c04013202]⟩,⟨2,0x140c98736339ab3e,0x1001010121100,[.raw 2 0x1f7775f 8 0x139020130022404]⟩,⟨2,0x10d023ba2abd3b9a,0x2101111000,[.raw 2 0x3fdd57f 10 0x13b0203040136020c04]⟩,⟨2,0x930e33a082321d2,0x1012011000011,[.raw 2 0x1df5ff5 12 0x12b02013b01360134020308]⟩,⟨2,0x25d916a8d06744f2,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x992a568d090781c,0x1001010200111,[.raw 2 0x1f77fd5 10 0x12e020c040132020a04]⟩,⟨2,0x41a689e57aa333f0,0x200101111000,[.raw 2 0x3fdd57f 8 0x132020136020c04]⟩,⟨2,0x18a59e3a3ada642c,0x1120110000,[.raw 2 0x3f5f5ff 16 0x13c013b0136022408012d020c020306]⟩,⟨2,0xf75fe6a2eea640,0x1002101111000,[.raw 2 0x1fdd57f 6 0x13102013602]⟩,⟨2,0x2bdace1d55e56b5a,0x100101210000,[.raw 2 0x37dddff 22 0x13702012a01290128012701261421141a461601af11]⟩,⟨2,0x148bdb163495beac,0x1010200111,[.raw 2 0x3f77fd5 10 0x12e020132020c020a06]⟩,⟨2,0x3def2c1fb24e0ec2,0x1020110101100,[.raw 2 0x1fd775f 6 0x13802013002]⟩,⟨2,0x8902e20c4720d6a,0x1110010201111,[.raw 2 0x15f7f55 12 0x12d0222020c020308013b02]⟩,⟨2,0x2ccd2e9ad629d84a,0x100101210001,[.raw 2 0x37dddfd 10 0x137020004012f020a04]⟩,⟨2,0x761c3f7110a71080,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404013902]⟩,⟨2,0x46e298ca95695b2,0x101001210011,[.raw 2 0x377ddf5 12 0x1320130012e020c08013802]⟩,⟨2,0x2a74f83912264ee,0x110101210001,[.raw 2 0x35dddfd 10 0x137020a020006012f02]⟩,⟨2,0x346394a8bf8edc02,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x1fcd2d022e18cae0,0x112010000111,[.raw 2 0x35f7fd5 6 0x13602013102]⟩,⟨2,0x92e853833490e76,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩,⟨2,0x17a1824f36330570,0x110101020111,[.raw 2 0x35ddfd5 27 0x503a01a035372d372b01297421361d0a1b2a150a0d02d915013c02]⟩,⟨2,0x101303aacffc4a06,0x111001020011,[.raw 2 0x357dff5 13 0x13002013a0138013501330209]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18543.length) := [(0x2f747e1e674c3d38,0,40),(0x2316791639966444,3,25),(0xbbc6fd8db8574de4,3,30),(0x138488c4016e3d32,13,43),(0xbb2c9087b565eec8,13,54),(0x7b941a7cc0b63f78,14,14),(0x85308c6beab32cbe,14,47),(0x94f1b97e5317c52a,14,52),(0x362d3aefe5ed7f10,15,54),(0x51df49e2adfa175c,16,22),(0x64b7346c9f4dc3ce,16,54),(0x8d5fbbe3a23655d6,16,56),(0x3ff3656acdd2e7e5c,17,36),(0x3c23405df6a3c3fe,17,43),(0xef108c08e4c883bc,17,53),(0x14b6d8c5868bcdae8,17,55),(0x109a3e919ffacbb50,18,35),(0x6c31cfa969ffe512,18,45),(0xe116cd0d1f419c08,18,53),(0x3311b41700df97de8,18,60),(0xd99c31d0548f7ac4,20,53),(0xcf33977b8469df62,20,56),(0x9379dbe3ab44788,22,25),(0xadc75244234bf238,22,36),(0x186e868c093b3f204,22,46),(0x6f80968911d0ca5c,22,47),(0x884a23e5aad92476,22,53),(0x13ce56ad2397ca350,22,60),(0x5662f3e48af6f3ee,23,43),(0x12089d5fa0cdba984,24,35),(0xebb5457e9730f032,24,43),(0x1e48b78622b608c1e,24,45),(0x9cd7760d7edee0e2,24,53),(0x1df5e9631566418bc,24,55),(0x3698924a065e46f5e,24,60),(0x43ac3fe56b5a99fe,25,43),(0x10b37c04c2596a184,26,52),(0x69622193f006ec0,28,36),(0xd2a1887c767a7c,28,56),(0x9d2dcdca89ed06f8,29,29),(0x25d3e80bbc52b38c,29,32),(0x2710ae134e086bcca,29,43),(0x2d69d42621486ce8,29,48),(0x1d8a74dcd4bd48dba,29,53),(0x14ae7e51782078d8,31,32),(0x46aec589db2496c,31,33),(0xd917b5e4f99832b4,32,36),(0x22ebd7fd9e29f56,33,40),(0x133be8035e0d0ec0e,33,52),(0x49a084e002fce814,33,53),(0x11f65ae86ff50f0c,39,59),(0xdb388a36e807298,40,56),(0xa0dbafdf96a1a2f,41,54),(0xbe1c28cf9415166,42,59),(0x14d5f633250bd4dac,43,49),(0x1249df235d7bb3fbf,43,51),(0x1297acab4acdaf6a8,46,60),(0x8aadcab7c783a93c,54,54),(0x28337c23a9311ca86,54,55),(0xeb3844f21aa3bb49,56,56),(0x2121900f55c7247ad,59,59)]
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
theorem conclusion : AffineWireTree.Solves t18543 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18543

namespace W113Vega13.C00.N18544
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18544
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18544.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x3f7036528238672f234,0x100102111100,[.raw 2 0x37df55f 10 0x13c0139013206012b02]⟩,⟨2,0x3d9446bb179678c6521e,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x1657135a17220e9a9b7c,0x1001010111200,[.raw 2 0x1f7757f 6 0x13902013c02]⟩,⟨2,0x2c65be9edb55ec9ff35c,0x100120111100,[.raw 2 0x37df55f 15 0x13a0136013401320207020b012b02]⟩,⟨2,0x1e81cc73f938069916b0,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x88a6eecdd1e5ab7ad8e,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x4583ca71a953fcad9e2,0x1001010201110,[.raw 2 0x1f77f57 10 0x12f020137020a020006]⟩,⟨2,0xc47b59e69fc49da7fd00,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0xa3a99bfc9f4ed36cde4,0x1001010121100,[.raw 2 0x1f7775f 8 0x139020130022404]⟩,⟨2,0x46cca9e32a6533351c22,0x211011000011,[.raw 2 0x3d75ff5 10 0x1360132012b06013402]⟩,⟨2,0x31a4e178c797ecf62a90,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013c0139013206]⟩,⟨2,0x35196afbc11d248d6d66,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404013902]⟩,⟨2,0x12c8790325678b8cf8fc,0x1000110121100,[.raw 2 0x1fd775f 13 0x13a0138013501330209013002]⟩,⟨2,0x36c2c28f360a3c3efc6,0x111001020011,[.raw 2 0x357dff5 13 0x13002013a0138013501330209]⟩,⟨2,0x46be69552f26eadc94fe,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13b02012d020c020306]⟩,⟨2,0x43b2530ba4e0952b1ef6,0x1020110101100,[.raw 2 0x1fd775f 6 0x13802013002]⟩,⟨2,0x6dfb951931159dfdce8,0x1001102110000,[.raw 2 0x1f5f5ff 15 0x13b01350131012b0209012d020304]⟩,⟨2,0x6b4b98a9bf7fcb32de6,0x100101210001,[.raw 2 0x37dddfd 10 0x137020004012f020a04]⟩,⟨2,0x4ec696f5f8ff84181504,0x110101000211,[.raw 2 0x35ddff5 6 0x13c02013902]⟩,⟨2,0x15690e8e0860a75bac4c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x16e79fddc2bdf27154b2,0x111021000011,[.raw 2 0x357dff5 17 0x1360132012b06013a0138013501330209]⟩,⟨2,0x36eaf372c329b5717328,0x2101111000,[.raw 2 0x3fdd57f 10 0x13b0203040136020c04]⟩,⟨2,0x13161f41852fef224a18,0x100101211000,[.raw 2 0x37ddd7f 26 0x13202193a19363735052e1e2b01290a1d2a1614150a0a018715]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18544.length) := [(0x12e8e1c1cd8406616c946,0,43),(0xf6169687699c8d28cbca,0,54),(0x50633d076832ab4d7194,3,15),(0x1609bd1fead7b6a9d538,3,40),(0x2dd1feadf3bf87d0307e8,3,50),(0x45c4aa5d2e87487e0d08c,3,57),(0x5d4831cded53e81821034,3,58),(0x19e288e9eef41ad864146,9,55),(0x4452e089fa6937727152,12,58),(0x1035d8e098903bd42cd34,13,54),(0x1a42f3c55e5e31555fc4,14,34),(0x4abb9bfab168fe282f70,14,36),(0xce4154234261c05555c,18,33),(0xf5597043384d9574908c,18,35),(0x193ff3ab7dea4a20969e,18,58),(0x8b37abcdc7906ce56888,22,35),(0xe0e344d3ae6f99bac4a0,22,46),(0xbff370e874bbeb9fae56,22,47),(0x5ebe996feeb9e2d0bc8e,22,50),(0x126f4adf022e5bc4a1242,22,55),(0x138310001d7805ac3148c,22,56),(0x31b941645d6ada944e440,24,34),(0x12afc0365170fbb956c,24,40),(0x4d2a3e3fccfaf91495fe,24,50),(0x2924773c2acc5f99d422e,24,55),(0xa7a346ca4c1cbea8b14,25,43),(0x397146d61debf9b48168,26,43),(0x669a5cee61babb0db6fe,29,43),(0x556420316477b4549610,29,45),(0x130b3a3b5321e2752fa48,29,55),(0x44c4497cf4a8db0543880,32,36),(0x41e2cb32a56a8324a2f6,32,60),(0x14eef39edbbb6a6b1fd44,33,36),(0x196cd0da359ac578ad0,33,40),(0x2ad8e8a3548a764d123e,33,53),(0xd121af521bb5f002704,33,54),(0x3723ea8d9b894bb5c4f10,34,57),(0x5fd60a30ae49e98566c6,35,56),(0x15f5f8f67940f8e805f82,35,60),(0xd8bbaa81f1ccbf77053a,36,48),(0x2e02566dd373ac3dd4830,36,53),(0x18870029809ff37f62bea,36,57),(0x81eeea698a8d2dcc0b5,40,57),(0x2760f6c8ff07f1ad13c02,43,43),(0x10b5e28be3108af850243,43,48),(0xaf7bd1ab60b02d3b0bcd,43,51),(0x2e86afdac30d5865abd1a,43,58),(0x94d0cd516294ebf2af46,43,59),(0x74832f530093dfba15fb,45,52),(0xc5a919a3a4f0d312dedd,45,54),(0x9a26687569cbc5a14872,45,56),(0x16db168ab7aa1187ce9ea,46,56),(0x2b6f3c0a0d40360e9aade,47,57),(0x7487cae13e8c5b95b57c,48,54),(0x208d59814388372338460,50,52),(0x8115c35b06313a50da0d,51,54),(0x2b1cc40988dcb70eb8d4a,54,55),(0x1e9f225b000a70c9a814f,54,58),(0x322fce8ca937a8ea5c1b7,55,59),(0xbbeffd3ed3b6a231b39c,56,56),(0x205f09d21c9601dca9dd,56,58),(0xd7687053c534aa09cf1,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xcc4dfc670053aaeaea8,![0,3,-3,0,1,-3,4,-3,1,1,0,0,-4]),(0x1c57a2721b76ace0a1c,![7,7,-3,-11,2,-3,-2,-6,-4,9,3,8,-40]),(0x22f5a6644ad0acaa94bc,![2,1,4,1,0,-1,0,-1,-1,-3,-2,3,3]),(0x6844cb3acbc6f8307b98,![1,0,-1,0,4,-2,-2,1,0,0,1,0,1]),(0x4902cd210710f8d87cb0,![0,2,3,0,-1,-3,1,-1,0,-3,1,4,-2]),(0x40e71a94a968a64134,![27,22,-20,-7,18,11,2,-40,-30,20,-12,24,-2])]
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
theorem conclusion : AffineWireTree.Solves t18544 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18544

namespace W113Vega13.C00.N18545
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18545
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18545.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x22919,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404013902]⟩,⟨2,72796,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1de15,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x35597,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,63144,0x211011000011,[.raw 2 0x3d75ff5 10 0x1360132012b06013402]⟩,⟨2,0x18765,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,16890,0x111021000011,[.raw 2 0x357dff5 12 0x1360132012b060139022404]⟩,⟨2,0x1cc5e,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13902240401360132012b06]⟩,⟨2,20940,0x1001010201110,[.raw 2 0x1f77f57 12 0x12f02013801370130020008]⟩,⟨2,10119,0x100101210001,[.raw 2 0x37dddfd 12 0x13702000401380130012f06]⟩,⟨2,9913,0x100101211000,[.raw 2 0x37ddd7f 19 0x1320205380535052e021d04160215020d0f0f]⟩,⟨2,58660,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,46988,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18545.length) := [(17660,0,0),(36020,0,1),(36375,0,2),(35130,0,3),(36141,0,4),(35605,0,5),(35151,0,6),(35749,0,7),(37163,0,8),(35875,0,9),(36192,0,10),(37224,0,11),(36548,0,12),(25401,0,13),(0x44589,0,15),(0x7b1dd,0,35),(0x1bed0,0,48),(7505,0,53),(0xa8b2a,0,55),(0x310ba6,0,57),(18062,1,1),(36139,1,2),(36210,1,3),(36110,1,4),(36340,1,5),(36439,1,6),(35778,1,7),(35958,1,8),(36015,1,9),(35875,1,10),(36357,1,11),(35813,1,12),(17985,2,2),(0x142b13,2,3),(36175,2,4),(36683,2,5),(37032,2,6),(35773,2,7),(35393,2,8),(36072,2,9),(35682,2,10),(35982,2,11),(35494,2,12),(0xff939,2,56),(0x234cf4,3,3),(35398,3,4),(36009,3,5),(35579,3,6),(35712,3,7),(36907,3,8),(35885,3,9),(35937,3,10),(36845,3,11),(36667,3,12),(0x35daff,3,35),(0xbb4c0,3,46),(0x1ceb3,3,47),(0x49cc5,3,49),(31392,3,50),(0x1965d0,3,52),(0x22c5ba,3,56),(0x1382e0,3,57),(0xf4885,3,58),(18254,4,4),(35067,4,5),(34577,4,6),(36842,4,7),(37024,4,8),(36080,4,9),(36841,4,10),(36167,4,11),(37189,4,12),(18159,5,5),(36139,5,6),(36178,5,7),(36234,5,8),(36111,5,9),(35995,5,10),(35855,5,11),(36540,5,12),(17899,6,6),(36113,6,7),(36652,6,8),(36083,6,9),(36120,6,10),(36142,6,11),(36612,6,12),(17602,7,7),(36458,7,8),(35877,7,9),(35707,7,10),(37371,7,11),(35731,7,12),(17672,8,8),(36346,8,9),(36288,8,10),(35366,8,11),(35462,8,12),(18060,9,9),(36097,9,10),(36455,9,11),(35904,9,12),(18066,10,10),(36724,10,11),(35484,10,12),(17240,11,11),(36374,11,12),(18216,12,12),(0x549a0,22,55),(0xc053c,24,34),(0x38326,24,35),(0xcd9ec,24,55),(0x193c5,29,36),(27484,29,43),(0x8c57c,29,55),(74844,31,34),(0x28871,31,35),(0x44b2b,31,54),(0xfe5f9,32,36),(57626,32,45),(57655,32,46),(42333,32,50),(0x5520b,32,55),(54816,32,56),(0x58004,32,58),(0xece4d,33,36),(661,33,40),(0x18cb3,33,45),(51103,33,55),(0x2312a,33,58),(0x13a84c,34,43),(0x3575b,34,58),(0x1c594c,35,46),(0x110823,35,56),(0x1fd88d,35,58),(0x260580,36,48),(0x64b59,36,53),(77038,36,54),(0xc7af2,36,56),(1279,40,43),(9980,40,49),(0x1257b6,43,43),(0x32ac4,43,48),(0x3ef28,43,57),(80920,45,46),(0x63f7e,45,54),(69611,46,47),(0x6b2d6,46,56),(0x5a614,46,57),(0x99271,46,58),(0x3710e,47,56),(30142,47,58),(0xd610c,48,58),(0x4cd7b,50,56),(0xf4cc6,50,57),(0x384e0,50,58),(38562,52,56),(0x79298,52,58),(55640,54,54),(0x3db8c,54,55),(4193,54,58),(0x7fcdc,56,56),(0x39204,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1193,![17,-8,-18,-8,40,-23,-25,10,11,0,15,8,6]),(1947,![1,0,2,8,9,7,-1,-1,-11,-11,-18,3,40]),(431,![40,-3,-24,37,26,13,32,12,-40,8,-1,-33,-20]),(973,![9,12,15,2,-26,-14,-17,38,0,8,22,-40,22])]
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
theorem conclusion : AffineWireTree.Solves t18545 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18545

namespace W113Vega13.C00.N18546
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18546
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18546.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2e39f07b5616c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x1bc286c85bc66,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020132020204]⟩,⟨2,0x248404ccd6334,0x100102111100,[.raw 2 0x37df55f 8 0x132020204012b02]⟩,⟨2,0xfee4ca6590d2,0x211011000011,[.raw 2 0x3d75ff5 10 0x1360132012b06013402]⟩,⟨2,0x13bafb01ed1e4,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0xda7eda52f1d4,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340201360132012b06]⟩,⟨2,0x217965eadb552,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,0x13d5965474296,0x121001010011,[.raw 2 0x377ddf5 6 0x13002013802]⟩,⟨2,0x2207f416fc8b8,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x1963db04eaea4,0x1001010111120,[.raw 2 0x1f7755f 8 0x12f020404013902]⟩,⟨2,0x31663934b3b48,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x63f728a8b48e,0x110101000021,[.raw 2 0x35ddffd 8 0x13902012f020404]⟩,⟨2,0xe2a53a9d2d42,0x1001010201110,[.raw 2 0x1f77f57 12 0x12f02013801370130020008]⟩,⟨2,0x37dd72ae2cd42,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x2bde115c8e860,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x10a2c6df7d546,0x110101211000,[.raw 2 0x35ddd7f 14 0x13801320130060134012e012b06]⟩,⟨2,0x1ad4198962dc,0x110101210001,[.raw 2 0x35dddfd 12 0x13801370130020008012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18546.length) := [(0x2d99c0b6c1d19c,0,3),(0x281e427cb5234,0,13),(0xbb66a9addbf3c,0,15),(0x29180bcd3e28ac,0,35),(0x88356380cb74,0,40),(0x16616311c6cbe,0,52),(0x71a584cad6acc,0,57),(0x3a2a6ab149b238,2,35),(0x25b658eecc752c,2,47),(0x6ebebf11b8b20,3,15),(0x1393269104ca28,3,26),(0x472968dc5622cc,3,35),(0x44529cb008e2e,3,45),(0x1e4374ecad4c20,3,51),(0x3d7aa867168ec,3,53),(0x56ef4a2e3a7528,3,56),(0x3350942b2de644,12,36),(0x1cc6efbde1171c,12,51),(0x22a85fe804372,13,54),(0x662a5ea6c4bc2,17,47),(0x3686adc8f17ce,18,57),(0x10f32eb2caa794,22,35),(0xe16ba3376040,22,46),(0x5ef3f9ba4a374,22,47),(0x10b28d473b8bba,22,55),(0x10b9d3779e42a0,24,34),(0xac9373272b58,24,40),(0x680e6522aee90,24,43),(0x117372d473c,24,47),(0x15a1c304514c20,24,55),(0x1d3aff32fcf60,24,56),(0xa7a3298c3132,28,55),(0x825b82d97c59e,29,43),(0xa1db2e539a7a,29,53),(0x2137c052911b6,29,55),(0x13d5c16bbaf30,32,32),(0x640d51bfb516c,32,45),(0x3a31ea83242a0,32,55),(0xa5fdb527390e6,32,57),(0xb78ce58ff9e,33,40),(0xc8e1dc139f3cc,33,57),(0x2933ccfadb0230,34,43),(0x374ce3053fcac,35,49),(0x15b49566deb230,36,43),(0x4d039f970fb3a6,36,54),(0x1baa593f59c19,40,48),(0x171036ff2d20,40,52),(0x2372e774ada1,40,56),(0x25c8a2cda14989,43,43),(0x8bdf53164b6c,43,46),(0x3c23fbd651b76,43,57),(0x17b14d57d51eb2,44,57),(0xb18df70b7c31b,45,54),(0x17882b79c15e4b,45,56),(0x25e8cc7d5d117,46,49),(0xab8aa9f584794,47,54),(0x1f46ddb273cb93,48,51),(0xadb3e0c051146,48,53),(0x199f8518103e5b,48,55),(0x5f0af90768505,48,57),(0x1629611d19a56f,49,55),(0x12151e7be0b3a,50,53),(0xa8582020ee0de,51,52),(0xba1e88773004c,51,54),(0x8683031589dab,51,56),(0x1aa0beed6128f5,52,52),(0x4ad33681953f5,52,53),(0x2c355f0336407,53,54),(0x4f06a20d8ea76,53,57),(0x13e34a14d5cc8f,54,54),(0x4e5f30553811b,54,55),(0x169210035a9568,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xea87e14b8954,![4,-1,2,1,-1,2,2,0,-2,-4,-1,-1,1]),(0x1ef0876f3de90,![1,1,-1,-4,-1,-1,1,0,0,0,1,0,0])]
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
theorem conclusion : AffineWireTree.Solves t18546 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18546

namespace W113Vega13.C00.N18549
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18549
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18549.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x31896,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x23642,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x41199,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,11544,0x1111021000011,[.raw 2 0x157dff5 10 0x12b020b040137022404]⟩,⟨2,5061,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x2ec6b,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,74937,0x1000110121100,[.raw 2 0x1fd775f 12 0x1370134012b022408013002]⟩,⟨2,67501,0x111001020011,[.raw 2 0x357dff5 12 0x1300201370134012b022408]⟩,⟨2,34848,0x1011010200111,[.raw 2 0x1d77fd5 19 0x535052e052b021d04160215020f0f0f013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18549.length) := [(2412,0,0),(4419,0,1),(3474,0,2),(2063,0,3),(2469,0,4),(1010,0,5),(3062,0,6),(3063,0,7),(2131,0,8),(3543,0,9),(3661,0,10),(4532,0,11),(1734,0,12),(0x1c28c,0,20),(0x1516a0,0,36),(5360,0,39),(0x2a6781,0,43),(2224,1,1),(4211,1,2),(2574,1,3),(2028,1,4),(1410,1,5),(2497,1,6),(3544,1,7),(1819,1,8),(3770,1,9),(3616,1,10),(4193,1,11),(1785,1,12),(2648,2,2),(2755,2,3),(1633,2,4),(1715,2,5),(2692,2,6),(4643,2,7),(1975,2,8),(3286,2,9),(2545,2,10),(2396,2,11),(2110,2,12),(1228,3,3),(3306,3,4),(3176,3,5),(4385,3,6),(2544,3,7),(4114,3,8),(1599,3,9),(2314,3,10),(1011,3,11),(3099,3,12),(0xb51cb,3,46),(0xff45d,3,53),(0x41cb5b,3,54),(2073,4,4),(3273,4,5),(3365,4,6),(2106,4,7),(4088,4,8),(2264,4,9),(2334,4,10),(3207,4,11),(4057,4,12),(2672,5,5),(2722,5,6),(2504,5,7),(3376,5,8),(2767,5,9),(3140,5,10),(1674,5,11),(3949,5,12),(2109,6,6),(1829,6,7),(3899,6,8),(1649,6,9),(2391,6,10),(3042,6,11),(3572,6,12),(2513,7,7),(1942,7,8),(3859,7,9),(2248,7,10),(2357,7,11),(2535,7,12),(2252,8,8),(1539,8,9),(1827,8,10),(2565,8,11),(4417,8,12),(2230,9,9),(4094,9,10),(3547,9,11),(1824,9,12),(2200,10,10),(4335,10,11),(1929,10,12),(5645,10,40),(1980,11,11),(1186,11,12),(2024,12,12),(0x33117,13,56),(0x23fc4,14,34),(0x20155,15,46),(16202,15,56),(0x289c6,16,54),(48661,20,35),(2860,20,40),(0x152790,22,34),(0x24f7e,22,46),(0x75c2e,22,54),(6988,24,34),(0x18f55e,24,35),(80444,24,45),(0x6d3cf,24,50),(0x4d2c9,24,53),(62525,28,53),(0xf1063,29,36),(3771,29,40),(0x37520,29,43),(0x1e74e,29,45),(0x9429c,29,50),(0x2d556,29,53),(50638,31,34),(10679,31,53),(0xd17c2,32,36),(0x1d93c,32,46),(33296,32,50),(8675,33,40),(0x23f63,33,50),(61309,34,39),(0x2fe84,34,43),(0x28640c,34,54),(0x151ccb,34,55),(0x13cc6a,34,56),(2357,35,46),(0x17b0bb,35,56),(0x1c6ac6,36,36),(0x28b24,36,45),(0x195f85,36,53),(0x3632f5,36,55),(0x19d12f,36,56),(2685,39,54),(8579,39,55),(5535,40,53),(41546,40,54),(38644,40,55),(0x63a50,43,43),(0xd17ed,43,48),(0x168235,43,54),(0x22c6d7,43,55),(84718,45,46),(0x39b91,46,52),(0xd50ca,46,55),(0xc465b,47,54),(65191,47,55),(56982,50,52),(0xfc8e7,50,53),(0x104295,50,55),(0x36836,53,55),(0x9834e,53,56),(0x22700,54,54),(0x119a8e,54,56),(0x127bce,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(185,![8,3,-22,-40,29,0,-8,-8,12,2,18,-20,-24]),(0x28142,![1,1,-1,-4,1,0,1,-2,1,1,-1,-1,-2]),(571,![5,13,-15,-40,7,2,9,-19,7,11,-9,-9,-21]),(67273,![2,0,-1,4,2,-1,-3,-1,-2,3,-1,3,4]),(337,![9,8,36,25,-5,-37,21,21,12,-25,-40,-7,14]),(495,![18,10,-5,-32,-3,-8,13,-5,-10,2,5,-22,40]),(370,![23,10,-13,9,-2,-18,35,-40,7,-16,18,27,-12]),(433,![31,36,34,-20,-31,-29,-19,26,-40,31,19,23,-35]),(1404,![32,11,-32,-37,40,-27,-11,-14,14,10,8,28,-17]),(0x3bbab,![0,1,-2,-2,0,2,1,-2,-4,3,0,-1,2]),(635,![13,-8,1,40,11,10,-27,-8,-5,14,-11,23,0])]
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
theorem conclusion : AffineWireTree.Solves t18549 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18549

namespace W113Vega13.C00.N18551
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18551
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18551.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x12f3813eeb2c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x3aeb3cc1d100,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x59ebd9b304c,0x100102111100,[.raw 2 0x37df55f 27 0x537053605340a32052e052d052c02210220021f04111e17012b02]⟩,⟨2,0x3b84b4d42b54,0x1001120111000,[.raw 2 0x1f5f57f 19 0xa390a24011d011b0118011401120a0f012d02]⟩,⟨2,0x6c39e785824,0x100102111000,[.raw 2 0x37df57f 8 0x13202012b020204]⟩,⟨2,0x87f8c642002,0x1001010120100,[.raw 2 0x1f777df 14 0x1370135012b0601300224020306]⟩,⟨2,0xcf9121f3c2e,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xe29302b9bd0,0x100101211000,[.raw 2 0x37ddd7f 19 0x132020535052e052b021d04160215020f0f0f]⟩,⟨2,0x1730018c77b6,0x100101211001,[.raw 2 0x37ddd7d 23 0x13202000405390a3805350531021d02160214040e0f11]⟩,⟨2,0xe51bc9d13b8,0x111001020011,[.raw 2 0x357dff5 21 0x130020a39053605350a2d14240221061802161411]⟩,⟨2,0x1033107bce68,0x110101020111,[.raw 2 0x35ddfd5 26 0x1e387335552d1e2b01295a212e1d16180c17161501ff15013902]⟩,⟨2,0x301cf3daa36,0x1010010200110,[.raw 2 0x1df7fd7 27 0x1380134012b0605370a32052e021f021d041c021b021a08121e13]⟩,⟨2,0x30d4feb2d90,0x110021000111,[.raw 2 0x35fdfd5 19 0x12d020a390a24011d011b0118011401120a0f]⟩,⟨2,0xf0be131b5fa,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0xbab96b4148e,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0x866ea6ded2,0x110010200110,[.raw 2 0x35f7fd7 10 0x138020b040131020004]⟩,⟨2,0x118594fc1b6,0x110010200111,[.raw 2 0x35f7fd5 8 0x12d022204013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18551.length) := [(0x3f9105e12c94,0,14),(0x3e70ba631820,0,29),(0xa106d7d43b34,0,31),(0x32ecf49e250,0,40),(0xb6972ce64658,3,16),(0x16dd89ed8d20,3,31),(0x28c9a527bd88,3,33),(0x5da2ee7cb25a,3,56),(0x2f1949b985c,9,42),(0x225e3c075f8a2,9,50),(0x594f20f572880,9,56),(0x92c5fb7173a8,12,26),(0x2a9ca4ccbbe8,13,52),(0x269d9c12755c,14,14),(0x7d38e7cdb8,14,31),(0x408a29ff5804,14,57),(0x401dcb5dc0,16,22),(0x50aa92d0a45c,17,53),(0x42c8c89fc58,17,57),(0x2f12e04e3cdc,18,18),(0x87836c40694,18,29),(0x11dd6768fc4e,18,43),(0x3674f43c3814,18,48),(0x2975265a8cc2,18,54),(0x509902ff5136,18,55),(0xed1c6ff24e04,18,57),(0x65d9e93c4a0,20,32),(0xa4d51fc0924,20,53),(0x5394957a6480,20,54),(0x1f62d5786730,22,22),(0xadef20d3ee8,22,29),(0xf2185ddc498,22,36),(0x12d63f24efa0,22,43),(0xfea0c716b90,22,47),(0x92da4301387a,22,53),(0x22f66442e5a,22,54),(0x39693114d8ee,22,56),(0x9b16bea186e4,22,57),(0x5f80d1fa317c,24,29),(0x1495fbc7829d4,24,36),(0x165bee47872,24,40),(0x5216db7c07b0,24,43),(0x17da7a56bfb4,24,45),(0x22efa44fc322,24,46),(0x63f8a8bf2dfe,24,53),(0x5b741267e18e,24,56),(0x137958f724f22,24,57),(0x3bb48cfc5c70,28,36),(0x4f0600a5b72c,29,29),(0xeaa1ce35b5c,29,33),(0xc026912b494a,29,43),(0xa7b4bb201bb6,29,53),(0x3c94482fc4de,29,57),(0xc830b42f364c,32,36),(0x1e9a89472308,33,43),(0x96fee2da2776,33,52),(0x56516906755a,33,57),(0x14f572f35ed,38,53),(0x1ebb4065a40,39,53),(0x3b554b4bcce8,43,43),(0xc62eb8597b00,43,48),(0x149c89048019,43,54),(0x4c45fb5fb30f,43,57),(0x1af18d293238,49,53),(0x20bf839c4425,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t18551 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18551

namespace W113Vega13.C00.N18554
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18554
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18554.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,79276,0x1100100111200,[.raw 2 0x17df57f 10 0x1340201390137012b06]⟩,⟨2,0x2d80d,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,96067,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,61554,0x1100100121100,[.raw 2 0x17df75f 12 0x1340201370130012b022408]⟩,⟨2,0x1a6d7,0x1000110121100,[.raw 2 0x1fd775f 31 0x233b1e3a0f3841371e3628351433052f142d192b012864240c18781b013002]⟩,⟨2,80834,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,14802,0x1011012000111,[.raw 2 0x1d77fd5 23 0x53a053905380537142b022102180211040e1413013202]⟩,⟨2,16999,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,5342,0x111001020011,[.raw 2 0x357dff5 31 0x13002233b1e3a0f3841371e3628351433052f142d192b012864240c18781b]⟩,⟨2,14001,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x1ea13,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,66553,0x110101000211,[.raw 2 0x35ddff5 8 0x139020137020c04]⟩,⟨2,9484,0x1010010200111,[.raw 2 0x1df7fd5 23 0x13b033a02380135022d042b0223042205110132020904]⟩,⟨2,22052,0x1111021000011,[.raw 2 0x157dff5 10 0x12b020b040137022404]⟩,⟨2,0x1b924,0x101101211001,[.raw 2 0x375dd7d 25 0x5370a32052e021f021d041c021b021a08121e130138020c04]⟩,⟨2,18,0x110101210001,[.raw 2 0x35dddfd 29 0x193a1e3923380f360f350f321e300a2e0a2d052c0328061d4119012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18554.length) := [(11206,0,0),(22407,0,1),(21888,0,2),(21713,0,3),(22435,0,4),(22042,0,5),(22182,0,6),(21578,0,7),(22178,0,8),(22360,0,9),(21955,0,10),(22237,0,11),(22087,0,12),(11050,1,1),(22489,1,2),(21732,1,3),(22286,1,4),(21821,1,5),(21973,1,6),(22543,1,7),(22309,1,8),(21667,1,9),(22190,1,10),(22034,1,11),(22032,1,12),(11458,2,2),(21949,2,3),(21803,2,4),(22190,2,5),(21784,2,6),(22000,2,7),(21904,2,8),(22496,2,9),(21655,2,10),(22257,2,11),(22851,2,12),(11667,3,3),(22154,3,4),(22202,3,5),(22284,3,6),(22687,3,7),(21786,3,8),(22212,3,9),(22134,3,10),(22220,3,11),(22280,3,12),(0xcd56d,3,34),(0x427d5,3,36),(41878,3,40),(0x18214e,3,46),(0xe90b9,3,50),(0xae58e,3,51),(0x2c75f6,3,53),(0xa724d,3,54),(58355,3,56),(0x56f2c,3,58),(0x1155b2,3,59),(11536,4,4),(21627,4,5),(22063,4,6),(22085,4,7),(21979,4,8),(22129,4,9),(21914,4,10),(22288,4,11),(22090,4,12),(11180,5,5),(22314,5,6),(22444,5,7),(22356,5,8),(21848,5,9),(22521,5,10),(21973,5,11),(21817,5,12),(11290,6,6),(21710,6,7),(22212,6,8),(22520,6,9),(21915,6,10),(22283,6,11),(21933,6,12),(11020,7,7),(21664,7,8),(22364,7,9),(22361,7,10),(22137,7,11),(22709,7,12),(11138,8,8),(22120,8,9),(22385,8,10),(22029,8,11),(21895,8,12),(11271,9,9),(21381,9,10),(22425,9,11),(22235,9,12),(17381,9,56),(11637,10,10),(21676,10,11),(21678,10,12),(0x28d4a,10,34),(11155,11,11),(22284,11,12),(0x233527,11,58),(11304,12,12),(13273,13,59),(0x6bcc2,18,55),(35816,22,43),(0x9d650,22,54),(0x1e74c,22,56),(0x22ec4,24,35),(0x631bb,24,50),(0x38a42,24,53),(0x3def6,24,54),(0x1090d7,24,56),(40740,29,29),(0x3d1e6,29,36),(14766,29,40),(0x76da7,29,43),(0xb2a4c,29,50),(0x759ea,29,53),(60172,31,31),(79374,32,36),(0x1a813,32,46),(0x36e1ea,34,43),(0x795af,34,48),(0x3caf9b,34,55),(0x18499a,34,58),(0x65065,36,48),(0x15b57d,36,55),(0x13f85a,36,57),(17071,39,56),(19188,40,47),(3649,40,52),(12090,40,54),(6243,40,57),(20972,40,58),(0x15eea9,43,43),(0x79257,43,47),(0xe01a1,43,48),(0x8c98d,43,54),(0x1789d8,43,55),(0xe6cf0,43,58),(0x54be8,45,59),(93966,46,55),(0x27aea,46,56),(0x25255,47,55),(0x28723,47,56),(0x64fb6,47,58),(0x593da,48,59),(0x4d4d6,50,57),(0xc0f96,52,54),(0x4d1d9,52,58),(0x23a6e,53,59),(0xc6ff1,54,54),(0x10efaa,55,59),(0xe294d,56,57),(0x5af18,56,59),(0x9dac7,58,59),(0x7d70a,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(83416,![0,1,-1,1,4,-2,-2,1,-1,-1,1,0,0]),(250,![4,14,-11,5,40,-19,-19,10,-11,-14,5,0,4]),(1340,![17,-30,19,-5,0,-20,12,40,15,-22,-5,-2,-18]),(907,![2,-3,23,6,7,-15,2,3,-12,25,-40,16,23]),(2155,![22,10,1,-40,10,-9,4,-23,12,2,-10,2,-12]),(434,![8,-22,-40,30,22,-2,37,-14,3,16,-12,12,-25])]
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
theorem conclusion : AffineWireTree.Solves t18554 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18554

namespace W113Vega13.C00.N18555
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18555
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18555.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xb727a98c946c1ec65a0a50c,0x1100100111200,[.raw 2 0x17df57f 10 0x1340201390137012b06]⟩,⟨2,0x282bfe17fa75b268f20d426,0x1001010111200,[.raw 2 0x1f7757f 8 0x137020c04013902]⟩,⟨2,0xa7f03006ffaba4ecc6fab9a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x1a37730b7703898fd89f206,0x120111100,[.raw 2 0x3fdf55f 10 0x137022404012b020b04]⟩,⟨2,0x865881e5ba89de89dcf214a,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x112d85a41aeb7fc48b69b0b8,0x101101210001,[.raw 2 0x375ddfd 27 0x53b05350532192e142c01280a1d021b0a1237130138020c020306]⟩,⟨2,0x34543fd22198512f6f9a4aa,0x1001010121100,[.raw 2 0x1f7775f 10 0x137020c040130022404]⟩,⟨2,0xd32abb7c4673a3ac770e7d2,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x3ab21da7f3cc9024975067c,0x11011000211,[.raw 2 0x3d75ff5 10 0x1390137012b06013402]⟩,⟨2,0x37cc0f26875138100da16cc,0x11011020011,[.raw 2 0x3d75ff5 23 0x53b05380f370f2b14240221041d040d0a031413013402]⟩,⟨2,0x706b669d1de1bde91ff0ce2,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x4c3c066afea0f3b4a3b97b8,0x111001020011,[.raw 2 0x357dff5 10 0x1300201370224020c06]⟩,⟨2,0x2378a1e03160ac51cee0518,0x1011012000011,[.raw 2 0x1d77ff5 25 0x12b02053a05370f32052f052d0a2c02210220021f04112315]⟩,⟨2,0x114f9a0077c83cdfda5b8538,0x1000110121100,[.raw 2 0x1fd775f 10 0x1370224020c06013002]⟩,⟨2,0x1349f5f04bd09ef8366e920,0x1101210001,[.raw 2 0x3f5ddfd 25 0xa3b0a24011d011b0118011401120a0f0138020c020b020308]⟩,⟨2,0x29f2a3f22d6dd2661e006ea,0x110101000211,[.raw 2 0x35ddff5 8 0x139020137020c04]⟩,⟨2,0x16555174fc51634c0a2d154,0x110101001211,[.raw 2 0x35ddf75 12 0x13902030401370135012b06]⟩,⟨2,0x1158610ea17961dfba1775e,0x110101021011,[.raw 2 0x35ddf75 14 0x130022402030601370135012b06]⟩,⟨2,0x53ddbbe5e603b144ea42d4,0x100102111000,[.raw 2 0x37df57f 23 0x13202053b0539053805360f2b042106180216080e1913]⟩,⟨2,0x1801f149bb37b6401a6ebce,0x1100102110000,[.raw 2 0x17df5ff 16 0x1350132012b0601390137012b020308]⟩,⟨2,0x2b2f82c8c2f0a77a39c1dd6,0x1110010201110,[.raw 2 0x15f7f57 25 0x138020c020b0203080a3b0a24011d011b0118011401120a0f]⟩,⟨2,0x2ee9eb262d4bff4b01ef46,0x110110201110,[.raw 2 0x35d7f57 29 0xf3823370f32142e0e1f041e101d081c021a2c10020f7317013b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18555.length) := [(0x52ee0832d335e4f3a11ba6f8,3,16),(0x1142647916491be74dbcfa6,3,39),(0x2f869705682771909c388be,3,40),(0x7d79da12cfe5a22b11f9d8,11,24),(0x7639dd707cdd29dc33b1d04,13,18),(0xe8b355604f15688f7674b2e,13,58),(0x1f1db4c1fab7eb5e388f66c,14,16),(0x4903c67e37713df0d912828,14,29),(0x2dc84c9fd58289b5ba23f648,14,34),(0xafb3d70182d0f04f2b1e5dc,14,46),(0x354e1fcae923af50ed15636,14,47),(0x190022d87486ed8072879c00,16,55),(0x26baa5b97b04901c85053632,18,48),(0x18b58962cfdb511657dfeca,18,51),(0x1c33b0bef4b1f9e1b37ffcc0,18,54),(0x3988ad143846d810abab194a,18,55),(0x36e1b3933f56c3f74a571976,18,59),(0x5c20240f4e097ce1bc69d12,20,50),(0x1232fa4ef8243821fc2d11e8,20,54),(0x20539d4bfc355d9639de0132,20,56),(0x117f2bbf83515b2af13c4886,20,59),(0x3e5d4f5072c44984167398c,22,47),(0x3fde422b27af71fab5e843e,22,52),(0x22ae139eba035504f766167e,22,54),(0x2fd53e85594e291a3b32920,24,31),(0x67f05568215dae917210f4e,24,45),(0xbc34cd7fccda9bef12c2d2,24,46),(0x2ef6e71bcbc912e682a9fa18,24,50),(0x192a14ffc49f53700ac5be6,24,55),(0x4fa99cff7f4be42f7accf06c,24,56),(0x59d31c95c425db59e3eafec,26,52),(0x608b414aac5e9611addc816,26,58),(0x3fbf0b346f4e23e9e772da8,27,31),(0x74c3dfce7c70884f5901e0,27,36),(0xa721f6940afa269ce1a35d6,27,50),(0x7bf0fa79ffdeebe2c9374c6,27,59),(0x1d3eaf9bfc23b65361506b94,28,36),(0xf8ad796f9c962f1170a494,29,29),(0x2e2a651e1b16a4305e16d1fa,29,43),(0x3eeeed9306f1cb3db926807c,29,50),(0x18b58962cfdb511657dfeca,29,51),(0x1bc06f3f637994a00c0ee720,29,53),(0xf93503c9f9d6d6c25e9000a,29,54),(0x375dc2a04e4a44e2e1165aa,29,59),(0xf644a11c5ba076b1c638dc,31,31),(0x92909df3784aa399a916e2,31,40),(0x727f0cf4968a14c84973390,31,53),(0xbc19dc8596123d737e3cbee,31,57),(0x40c37765197da0f114748f24,32,36),(0x787f462ba2e9815f2ea55a,34,38),(0x2fe35f6ba13a884191b16e3e,34,55),(0x141994c7862e35d7ccb957e,36,38),(0x2b0230bc39a5dc234e0c403,39,43),(0x14b6c74484e2a558a452cc,40,57),(0x3209cbf7aefd346b70f346f,40,58),(0x13c19f8e4734460fa67a2c2a,43,46),(0x73798a558a3a596b55f63,43,47),(0x63addc2d94242fc20ff0be53,43,48),(0x101da5b2f77f86860b3b366f,43,59),(0x3b3d2f07e60295c99f96ada7,47,58),(0xba2119ca75b66405759e6a4,51,52),(0x14338c7be7f09ffaa363f8c4,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x79cef0f9cb7bbe46872f9c,![14,14,-3,-20,5,-15,10,-25,16,-20,14,26,-40]),(0x44bff85459ffa72b75be44,![23,29,-7,-22,-29,-12,-1,33,-40,30,29,-19,-25]),(0x83c61d6d7bb1f1fb28ffd30,![2,0,-1,0,4,-3,-2,3,-1,0,0,1,1]),(0x9a9234c9496afeeffe4a4e4,![2,-3,4,-1,-2,-2,3,4,1,-1,-3,0,-2]),(0x1909e2469ae0e6eb68af440,![2,0,-1,-2,0,-2,4,-3,-1,0,0,4,3])]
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
theorem conclusion : AffineWireTree.Solves t18555 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18555

namespace W113Vega13.C00.N18556
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18556
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18556.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x13d5e2c534cba8,0x1100100111200,[.raw 2 0x17df57f 10 0x1340201390137012b06]⟩,⟨2,0x433ef37b27b6b4,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x61eac9050e460c,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1370224020c06013a020004]⟩,⟨2,0x27b4d96b95bd16,0x110101000211,[.raw 2 0x35ddff5 8 0x139020137020c04]⟩,⟨2,0x8c3833de023c5e,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x18ec1074763898,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x450e66e9cf823c,0x111021000011,[.raw 2 0x357dff5 12 0x13a02000401370224020c06]⟩,⟨2,0x581ad70deba60,0x101101211000,[.raw 2 0x375dd7f 12 0x1320209040138020c020006]⟩,⟨2,0x3210ae5cfbd192,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x32667d3a63ff68,0x101101211001,[.raw 2 0x375dd7d 25 0x5370a32052e021f021d041c021b021a08121e130138020c04]⟩,⟨2,0x38c7d69a9427d6,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x13ddeb718534c6,0x1011010200111,[.raw 2 0x1d77fd5 19 0x535052e052b021d04160215020f0f0f013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18556.length) := [(0x4a206b153700b3c,0,0),(0x10c9cf2f7580b6c,0,14),(0x5bfa78c400e680,0,18),(0x82cbbf87ed6238,0,29),(0x1b670a539af0fa8,0,31),(0xc31e957cd5cca,0,40),(0xc3c6d9dd4074a4,0,52),(0x29dbc52593ca1b0,3,35),(0x31db851c5cb96c,3,40),(0x636d26d6053f976,3,45),(0x5d8fed879c67fd0,3,47),(0x375a2ffd134cec4,3,52),(0xee56513f3135d5c,10,36),(0x6cf39df93cd1cc,12,22),(0x5b34cc912863d6,12,56),(0x3cf98eb702cff2,14,46),(0x42a6339a7b2f30,14,58),(0xbfb186ca33c80,16,53),(0x60f8277797e68,18,18),(0xd73653c38a6d6,18,46),(0xbbf0870bd3902a,18,48),(0x575c6a00d8c66,18,51),(0x6965930681a9a8,18,53),(0xc6fc96d61b7e62,18,54),(0xbdf7bd18c46428,18,55),(0x8c5d252e787c46,20,54),(0x9703fcd7ba5ee,20,55),(0x62b71f82ad4648,22,22),(0xc08a19164d3e,22,40),(0x25b6a84f73be4a,22,47),(0x8b0c76329baf6,22,52),(0xb1a5e2af32c2a8,22,53),(0xaf9207a8c67068,22,54),(0xb8db6ec38ecf3a,22,56),(0x5c28a0fff2f808,22,58),(0x3a11039dab3d08,24,34),(0x2642466b71700b8,24,36),(0x3c26bf4ed8bbe,24,40),(0x46d553ecbc3c14,24,46),(0x13f5b50ef1cfbc0,24,54),(0x19371268471fce0,24,56),(0x265c0a809737ec,26,43),(0x1bcfb658592848,29,29),(0x4dba8512c5b6c,29,40),(0x8c5c9bc99b20c8,29,46),(0x195f68dbb2981e2,29,53),(0x128bf350dd194fa,29,54),(0x62e0d0cf188e0c,31,53),(0x32e8b755ff4678,32,36),(0x2a1062dabc9cb6,32,58),(0x294482c6909a0c8,33,36),(0x326ac56ddf3ab4c,34,43),(0x121f74647af5cba,34,54),(0x89db113fc9b35a4,34,55),(0x77189b26304406c,35,43),(0x50eb62da3175e54,35,52),(0x31e1685877e24d2,36,53),(0x3577f7c7564ba1a,36,55),(0x12cda52ea5374,40,52),(0x434d6af7942df,40,57),(0x16b3319e890ca,42,53),(0x106b11f4924ee53,43,43),(0x271b0dc7cf10928,43,48),(0xb7901eaa5eaeb4,43,53),(0x13970edc8fbf2c3,43,54),(0x106bcb75142d561,43,55),(0x54f8b436a2a872,45,52),(0x14d479c49eb9dd2,45,57),(0x7d476c5a5c3222,46,53),(0x610ae78cde497,48,58),(0x35588ef2fcdc733,52,52),(0x57c3cd65db2e4d,52,56),(0x1d445b51397ed6e,55,58),(0x1741618efe4910f,56,57),(0x325ccc6df1cafe8,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x70d6176f19def8,![0,1,-1,0,4,-3,-2,1,0,0,1,0,1])]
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
theorem conclusion : AffineWireTree.Solves t18556 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18556

namespace W113Vega13.C00.N18559
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18559
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18559.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,70604,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,95841,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201390132012c06]⟩,⟨2,0x2ddf0,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,30269,0x111001020011,[.raw 2 0x357dff5 8 0x130020138022404]⟩,⟨2,31563,0x1001010121100,[.raw 2 0x1f7775f 8 0x138020130022404]⟩,⟨2,59654,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404013802]⟩,⟨2,0x2ab98,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1dd07,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,53617,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,69982,0x1000110121100,[.raw 2 0x1fd775f 8 0x138022404013002]⟩,⟨2,88581,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,14881,0x1001010200111,[.raw 2 0x1f77fd5 32 0x2339193719363c350a33192f6e2e192b01280a23041a080e0182190132020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18559.length) := [(2028,0,0),(4500,0,1),(4196,0,2),(5130,0,3),(4343,0,4),(4749,0,5),(4614,0,6),(5269,0,7),(4131,0,8),(4490,0,9),(4451,0,10),(4322,0,11),(4578,0,12),(0xb4d16,0,36),(0xa5b60,0,43),(0x9a089,0,47),(2312,1,1),(4208,1,2),(5078,1,3),(4933,1,4),(4517,1,5),(4390,1,6),(4827,1,7),(4179,1,8),(4700,1,9),(4091,1,10),(4440,1,11),(4706,1,12),(2806,2,2),(5730,2,3),(4507,2,4),(5059,2,5),(3702,2,6),(3539,2,7),(4778,2,8),(4795,2,9),(3777,2,10),(4370,2,11),(5096,2,12),(1612,3,3),(4569,3,4),(3381,3,5),(3390,3,6),(3995,3,7),(5760,3,8),(3967,3,9),(4383,3,10),(6134,3,11),(4204,3,12),(0x1466aa,3,34),(0x250534,3,36),(0x6367c,3,53),(2156,4,4),(4051,4,5),(3958,4,6),(5756,4,7),(4633,4,8),(4144,4,9),(4452,4,10),(5453,4,11),(4387,4,12),(2147,5,5),(4712,5,6),(3816,5,7),(5167,5,8),(4101,5,9),(5244,5,10),(4675,5,11),(4036,5,12),(3033,6,6),(4479,6,7),(4112,6,8),(4350,6,9),(5837,6,10),(3486,6,11),(3805,6,12),(2318,7,7),(4264,7,8),(4915,7,9),(3864,7,10),(4825,7,11),(4669,7,12),(2131,8,8),(4936,8,9),(3767,8,10),(4110,8,11),(5129,8,12),(2008,9,9),(4918,9,10),(5193,9,11),(4158,9,12),(2530,10,10),(2879,10,11),(4417,10,12),(2364,11,11),(5480,11,12),(2230,12,12),(0x1de61,14,46),(0x1b9eb,14,54),(0x41ecf,16,57),(0x6ff08,18,34),(0xacf5e,24,34),(49854,24,35),(0x57302,24,50),(26082,24,53),(11053,26,40),(21371,28,45),(0x41437,29,45),(0xbd170,29,50),(0x2cd55,29,55),(0x3325b,31,34),(22920,31,35),(67382,31,50),(0x8e009,32,36),(19152,32,45),(0x7c92a,32,46),(0x9cb68,32,50),(0x4164a,32,55),(2340,33,40),(37004,33,43),(9320,33,50),(1886,34,40),(0x5e0c5,34,43),(40821,34,51),(0x75841,34,55),(0xa72b0,34,57),(0x15f644,35,36),(15894,35,40),(0xf8ca9,35,46),(0x10b7b7,35,57),(0x266ff,36,45),(0x2d41a,36,52),(279,39,46),(11409,39,54),(3507,40,47),(7215,40,48),(16409,40,54),(42246,40,56),(967,40,57),(3410,42,54),(0x8a153,43,46),(0xa7f60,43,48),(0x93031,43,54),(0x19f59,43,57),(0x2cc64,44,46),(70904,45,46),(0x61a16,45,54),(0x1c3576,45,57),(29743,46,46),(0x105bd4,46,47),(0x3e3ed,46,50),(0x688cc,46,54),(0x974b3,46,56),(0x47cd6,47,53),(0x2f7af,47,55),(0xa0812,48,55),(0xe2395,50,52),(0x9a414,50,53),(0x62821,50,57),(71961,53,55),(0x6a925,54,54),(0x4b1d6,54,55),(0x152c1f,54,57),(0xefc78,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(435,![19,16,-18,2,40,-27,-26,20,-3,10,-37,31,12]),(94241,![1,-2,3,0,0,-2,-1,4,3,-3,1,1,-2]),(0x35226,![2,1,-3,-4,1,-1,0,-1,2,1,2,-1,-2]),(1396,![27,8,-13,-15,40,-17,-7,-21,-3,17,-27,4,9]),(1084,![9,3,-40,-26,3,-3,39,15,-19,1,24,-21,-15]),(3063,![12,12,15,-40,-9,-24,-6,-1,23,-19,17,28,-18])]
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
theorem conclusion : AffineWireTree.Solves t18559 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18559

namespace W113Vega13.C00.N18562
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18562
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18562.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,79299,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x22cc0,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,99224,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,45313,0x1000110121100,[.raw 2 0x1fd775f 8 0x138022404013002]⟩,⟨2,43796,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x25823,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1957e,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404013802]⟩,⟨2,84665,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13b02012d02]⟩,⟨2,54673,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,76050,0x1001010201110,[.raw 2 0x1f77f57 10 0x12f020139020a020006]⟩,⟨2,53205,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,34096,0x111001020011,[.raw 2 0x357dff5 8 0x130020138022404]⟩,⟨2,2048,0x110101210001,[.raw 2 0x35dddfd 10 0x139020a020006012f02]⟩,⟨2,27662,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18562.length) := [(3601,0,0),(9224,0,1),(8310,0,2),(8781,0,3),(7645,0,4),(9711,0,5),(9331,0,6),(7984,0,7),(7365,0,8),(9156,0,9),(7760,0,10),(8430,0,11),(9706,0,12),(0x23b82,0,32),(0x1af29,0,33),(0x1fcf06,0,34),(0x46f7c,0,48),(3715,1,1),(9336,1,2),(7926,1,3),(8859,1,4),(8114,1,5),(7986,1,6),(9943,1,7),(10054,1,8),(7687,1,9),(9842,1,10),(8792,1,11),(7425,1,12),(3014,2,2),(8287,2,3),(9419,2,4),(8277,2,5),(9389,2,6),(7737,2,7),(8651,2,8),(9994,2,9),(9300,2,10),(8434,2,11),(7723,2,12),(3764,3,3),(9234,3,4),(8076,3,5),(8459,3,6),(9727,3,7),(8762,3,8),(9417,3,9),(9025,3,10),(7335,3,11),(9406,3,12),(0xb3b96,3,14),(8369,3,18),(0xd4641,3,22),(0x2eeed,3,32),(0x15181c,3,35),(0x23fb35,3,52),(0x14bb6a,3,53),(0x2a584c,3,54),(3229,4,4),(10229,4,5),(9197,4,6),(8612,4,7),(7670,4,8),(7617,4,9),(8671,4,10),(8617,4,11),(8982,4,12),(3653,5,5),(8046,5,6),(9166,5,7),(9389,5,8),(9241,5,9),(8814,5,10),(8202,5,11),(8622,5,12),(3857,6,6),(9234,6,7),(9564,6,8),(8298,6,9),(8876,6,10),(8635,6,11),(8395,6,12),(3418,7,7),(7147,7,8),(9702,7,9),(7087,7,10),(8885,7,11),(9776,7,12),(3459,8,8),(8987,8,9),(7019,8,10),(9030,8,11),(9774,8,12),(3550,9,9),(9406,9,10),(8688,9,11),(8118,9,12),(84,9,54),(2970,10,10),(9238,10,11),(10617,10,12),(0x124f81,10,55),(4156,11,11),(8199,11,12),(3461,12,12),(0x4b64a,14,34),(70185,14,35),(49074,14,46),(0x1f8aa,14,54),(2342,16,46),(0x31cf9,18,34),(0x1999d,18,35),(0x193c5,18,56),(51869,22,46),(0xdbd91,24,34),(0x33624,24,35),(54576,24,53),(22313,24,54),(764,26,40),(55461,28,54),(0x1d68c,29,36),(0x69073,29,57),(55554,31,32),(87724,31,34),(0x918e2,31,36),(0x1bc01,31,45),(0x977ef,32,36),(0x48a13,32,46),(1536,32,50),(9802,33,40),(0x1a6a9,33,55),(10523,34,40),(0x4adb2,34,55),(0xa3b3b,35,46),(17796,40,48),(865,40,53),(20957,40,54),(15631,40,56),(6297,40,57),(19284,40,58),(0x55a03,43,43),(0xc1549,43,46),(0xe334c,43,48),(0x9066d,43,54),(11980,45,46),(0x6482b,45,55),(93834,45,59),(0x3e403,46,47),(0x214d2,46,54),(0xf3eeb,46,56),(0x2c851,46,58),(53146,47,47),(24457,47,58),(0x672ef,48,55),(0x466a9,48,57),(0x7e598,54,56),(60363,54,59),(0x128b5a,55,58),(83585,57,58),(0x209ef2,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(37188,![1,2,-2,1,4,-3,-3,2,0,1,-3,4,2]),(23,![29,-28,19,-11,13,-19,-26,33,40,-20,33,-5,-25]),(1193,![6,-5,40,6,-13,3,-2,10,-13,-21,-19,7,17]),(335,![14,10,-3,40,-5,9,0,-22,6,-19,4,28,-30]),(1250,![15,9,-7,-4,40,-29,-10,-16,2,24,-26,6,14]),(563,![22,-16,-40,-9,23,-18,16,24,11,5,36,-12,-36]),(1586,![12,40,-15,-14,-18,-4,14,-22,-21,6,17,-24,10]),(1300,![6,-26,-11,27,5,14,2,26,-23,20,-3,-38,40])]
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
theorem conclusion : AffineWireTree.Solves t18562 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18562

namespace W113Vega13.C00.N18563
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18563
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18563.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xf966147e2bed8,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0x221abd05e75e2,0x1201100111100,[.raw 2 0x1f5f55f 8 0x134020904013b02]⟩,⟨2,0x27c42980aee5ee,0x1001010101120,[.raw 2 0x1f7775f 25 0x12f02193b053a0f360a3514240621101d021a0416020f2d15]⟩,⟨2,0x1426b38f9e764e,0x110101020011,[.raw 2 0x35ddff5 25 0x193b053a0f360a3514240621101d021a0416020f2d15013802]⟩,⟨2,0x11de08e2b96f06,0x1200100111100,[.raw 2 0x1fdf55f 8 0x13402013b020904]⟩,⟨2,0xcb313f94684a2,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x1d6a854f916954,0x111021000011,[.raw 2 0x357dff5 10 0x13b0209040138022404]⟩,⟨2,0x1ba7c27f2d3ffe,0x1001010121100,[.raw 2 0x1f7775f 25 0x13802193b053a0f360a3514240621101d021a0416020f2d15]⟩,⟨2,0x5c3859c41950a,0x110101210001,[.raw 2 0x35dddfd 10 0x139020a020006012f02]⟩,⟨2,0x141e04f9a2585e,0x111001020011,[.raw 2 0x357dff5 8 0x130020138022404]⟩,⟨2,0x64209202358e,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0x34967745f8180,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x18c6a112b9edea,0x110101010021,[.raw 2 0x35dddfd 25 0x193b053a0f360a3514240621101d021a0416020f2d15012f02]⟩,⟨2,0x5bd905d420152,0x1011010200111,[.raw 2 0x1d77fd5 19 0x53a0537052e021d04160215020f0f0f013202]⟩,⟨2,0xdac9c75222de8,0x101101210000,[.raw 2 0x375ddff 21 0x1390209040a3b0538053605350a24022108160f0f]⟩,⟨2,0x5e83b819fd568,0x100101210000,[.raw 2 0x37dddff 22 0x13902012a01290128012701261421141a461601af11]⟩,⟨2,0x255687d8701f0,0x100101210001,[.raw 2 0x37dddfd 10 0x139020004012f020a04]⟩,⟨2,0x160da91ee4dbf2,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0xa903a2c6aa234,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18563.length) := [(0x92ead8e14edee0,0,15),(0x63a2f20e9f6418,0,24),(0x1ce79fe25b440c,0,26),(0x4ed601d54a2788,0,33),(0x818ee19c896fa,0,40),(0xbc4ecdf08c3862,0,56),(0x43687d770e4980,3,13),(0x82a10fbfa9e0,3,26),(0x740b671107d486,3,52),(0x111e7f3c899317e,9,46),(0x148ff1d3ebc8d70,9,54),(0x2189b31c9c35982,9,57),(0xba74b11bf32f4,14,14),(0xa1118aa17bcbc,14,45),(0x1363618e28f6de,14,46),(0x21af11d7cc0916,14,47),(0x4f50052c6e7b4,14,53),(0x10b76974d05304,14,54),(0x810c01c76965a8,14,59),(0xfd935ea086a84,15,55),(0x1b5553c6fbc5e,16,55),(0x196fe093bc7e5e,17,46),(0x107f769105059a,17,47),(0x1b607f8bc9026c,17,54),(0x1f3bb5d8ec1286,17,59),(0x75d3dde3b0722c,18,48),(0x27d58b784b18fa,18,52),(0x714af7e8f2886a,18,54),(0x28785c6b928a34,18,56),(0x2e89edfadc2648,18,58),(0x676a3d1992874,20,55),(0x308c409db2d30c,22,22),(0x608db5812130c,22,31),(0x4772efb93d50,22,32),(0x4f10b9068c324,22,33),(0x2aa1f67c109d40,22,46),(0x3f77679a5f3da,22,53),(0x7bc304e743799a,22,54),(0x1d8c922d8f4fbc,22,55),(0x2c9c31c067a2c,24,29),(0x38d53b6d51af10,24,32),(0x57e7c817de14,24,33),(0xd668234b36f008,24,36),(0x2c39bf30bd43a,24,40),(0x13aed25df2b9d4,24,58),(0x21b77d59657dea,24,59),(0x807513c22fb6f8,28,59),(0x418b802ea5e240,29,29),(0x3b762e39132eaa,29,43),(0x52bdcec013e238,29,54),(0x2cfd84b17911c4,29,58),(0x1132c10e2c52a,29,59),(0x126168ef18c560,31,32),(0x20a77f91586e7c,32,32),(0x1ac9a09317a28,32,39),(0x86962235046e32,32,55),(0x48eac3356724,33,40),(0x4e086caf5895ae,33,52),(0xf129f09b53532,33,53),(0x2497a97b26a742,33,55),(0xb4ece9287b3d52,33,59),(0x3866a0b548621,38,55),(0x2f66161af0b1ba,43,54),(0x12000f45d92572,48,51),(0xfcf5c704fde60c,48,55),(0x3ff24d76101675,51,56),(0x6f58639100c82f,52,52),(0x20e7c10fdbdccd,52,55),(0x70e6ee0db9691b,55,55),(0x25ae8d984504fd,58,58)]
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
theorem conclusion : AffineWireTree.Solves t18563 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18563

namespace W113Vega13.C00.N18564
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18564
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18564.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1379a1727a8ee7c8098928677a542c,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x496d4a8372abbb21fb1a579f8810a,0x111001020011,[.raw 2 0x357dff5 8 0x130020138022404]⟩,⟨2,0x166bfea184a65bb95f2bfdac8d4710,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xc93eeac0fe8bdad0bb82403765dd4,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013a0138012c06]⟩,⟨2,0x5a2cb18eb625c4cc2c19147a5217c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x3c087c1d67cd530a74aa81286f082,0x100102111100,[.raw 2 0x37df55f 10 0x13a0138012c06012b02]⟩,⟨2,0xf7827f939bf10543eaa060f6a0f52,0x1001010121100,[.raw 2 0x1f7775f 8 0x138020130022404]⟩,⟨2,0x5b07b26de4361a659a9822aa94e82,0x1000110121100,[.raw 2 0x1fd775f 8 0x138022404013002]⟩,⟨2,0x6771d8243dcb0b305f32e2e16d7c8,0x110101002011,[.raw 2 0x35ddff5 6 0x13a02013802]⟩,⟨2,0x5b842bbfdf00dfa44429077402c90,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404013802]⟩,⟨2,0x7afe0f0408b68e5963777e09f76b0,0x1001010201110,[.raw 2 0x1f77f57 10 0x12f020139020a020006]⟩,⟨2,0x42acccad4161a0f1a219bd6a1b5d0,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0xae83cf46502fda68c7b6300506048,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x451b6d30ae4d401e0b2767081c03a,0x100102110100,[.raw 2 0x37df5df 10 0x12c02013a0138012b06]⟩,⟨2,0x18e9893c701d7b56282fb0d8d1c2a,0x2100100110100,[.raw 2 0x37df5df 10 0x13502013a0138012b06]⟩,⟨2,0x1ce66bb23f4355b61b1c08aefa3f2,0x1001010200111,[.raw 2 0x1f77fd5 17 0x135012f012e012b0200020b0132020a04]⟩,⟨2,0x39ad74a7bd67f600ba43448decf60,0x110101211000,[.raw 2 0x35ddd7f 17 0x132020a040135012f012e012b0200020b]⟩,⟨2,0x31f52cba97f0e4b24195ae4daf5b4,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18564.length) := [(0x1bedad355d8c5674c31b93fe40afd0,0,25),(0x1e84de82e77f54140ce3eb2ebc874c,0,32),(0x6bae46be45027de04a0f55e81028d4,10,46),(0x5b2fb80b9c358fd4a372d5f8879a4c,11,24),(0x4f17716fdd46caff9d18b854e7714,13,29),(0x1e1ec827e8357f7dcca0d8bb28e8a,13,48),(0x2ff2b80cc5cdbd027f62db27e89148,14,34),(0x256bce5039e766316a2ad48fa08c8,14,36),(0xc8247bd97e5650745a7163a53cf0e,14,45),(0x3df699fe2b73ecbb98b4342b7da12,14,50),(0x956fc8f5afc64ac77e1539414d990,14,58),(0xac1ed7072bb2f6fd69d7c7a11aa58,15,24),(0xc371d2954ea9c31f57d708e26e220,15,52),(0x516433a7c4e7963312c32c775a8a22,15,58),(0x1aab0b17151a492b2b495cba0d784,16,52),(0x8ec880045e0082771d215057e708,16,56),(0x29c7d2391a171f8844e5da17e03ef8,18,34),(0x7629c3fc01756176ac90d740402a,20,58),(0x1c6f2797db77839678cb95ae54f9e4,22,35),(0x20daeffded00fb162a7072b439d226,22,46),(0xc904cbacaedf4073ecf0b04cbcb66,22,50),(0x24965ec663968b78e581f60e71107a,22,54),(0xc3ff441f5ce808b18e0ad90ae41a4,22,58),(0x19a77fd3c38751ddb8e7d091022088,24,34),(0x81fe36b91d9f0156e9b0abbab907a,24,45),(0x238c55066ed12bcc6da9473405232,24,52),(0x16a7d94b19588955b80f505c539fc4,24,53),(0x60a08c66091298d2727c6d53c44512,24,57),(0x483e5919c252030c012e036cec818,26,58),(0x1a4c7170bf2bda5a2e18ab386c5e0c,28,36),(0x35daeaabcafb9729b3d3c93e3004e,28,46),(0x19ef39fc72ea631559b1bf54cebbd2,28,54),(0x1f493e0a617edbc4f366c523359872,28,57),(0xe2f304327f764817eb6396ed1e268,29,34),(0x1dbfb96f16bbb8ca13aa251e48f2,29,40),(0x19d63c52a0de521722678778ab531a,29,48),(0x66da7c688a0a7ae2223d25f54d066a,29,57),(0x3341fc1e48098c452a8cec101ba2ae,29,58),(0xb54f0d3e0deece2846ef51e4f263e,31,53),(0x2b77065f8e4792e5a7b3b332170f6,31,56),(0x101895098892cd87f0098f603aa66c,32,36),(0xeafeee0b291caf2e56746b890b6aa,32,45),(0x1c70ea0ff82b06b71c54bb9a9de5a2,32,46),(0x1364cf65a01568fedba2c9fb01cb84,32,53),(0x22d89c763bb581690a897d2e52f750,32,54),(0x50de9c9bbf6325695e660faa59ad2,32,57),(0x3db087f0e76266879995b9a12d3ae2,32,58),(0x229d227ea612dfb85c6a6f211b256,33,40),(0xc7b9f5f7c9164069553cb6f6c52d2,33,46),(0x173a11102a1471c86a00b4485f7ba,33,53),(0x12f9f885319d04916ebfd786a62504,33,57),(0x202ff042725dedc2a6e4fdd19c04ec,33,58),(0x2fc883c8f6229bf827cd7ad108dabc,35,43),(0x25bb8a9394e26c0b79e6dfe9799d8,38,53),(0xb72104aa36f6f93da795e2da2fee,38,58),(0x18de444703a7a0f2cb7bde9366051,40,43),(0x26105bc83324f1cceed94151250e1,40,48),(0x933acd29ec6433f3548952af81fc3,40,56),(0x6a563b4a8b127b3dbd1268ed68b8,42,56),(0x46dcf33577fc848ebb9cc4880105ad,43,43),(0x4fcdd55a300525cb7e728dc60b20d5,43,54),(0x2cf9661e001a3d159c8e6d146154e5,46,56),(0x90e0b12c4d4ceced62875ec7c04cb,48,51),(0x6b4853363445c6c10d8c1113126dd8,48,55),(0x171e7033ceec62b33182f9d3e325ca,50,53),(0x1db4f01d3fa479678cf82b2fd35b0b,52,52),(0x12b59be7024d3585efc7d48dfccfc8,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x29d9b8363cbe33fa8dd14b738bb8,![8,-14,-40,-4,5,5,-5,16,9,10,32,-23,8]),(0x5a410a703ed93dcac326df73faf64,![1,4,2,-1,-3,-3,-1,3,-3,3,2,-1,0]),(0x8806b7bb17e3b5bb82a88bf99a0,![1,6,40,-6,5,19,-21,-36,8,-32,-22,30,0]),(0x520e5e9ee669ccbe464ee79920338,![3,-4,1,1,4,-3,-3,4,1,-1,2,4,0]),(0x276e9b2cc78fcc544dda1984fec4,![27,24,-40,8,36,-12,-3,-22,-17,10,-38,4,31]),(0xf2490ca40b4acdf1e562021e48c,![5,1,-18,-40,17,8,-6,-14,6,5,18,-7,-20])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 141
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t18564 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18564

namespace W113Vega13.C00.N18565
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18565
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18565.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3de275175cedf694d83557963b116408,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x78fd283171627f426d088837fb3ed942,0x110101010021,[.raw 2 0x35dddfd 8 0x138020404012f02]⟩,⟨2,0x8083d514cd6a339e59c5693cad6e67b0,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x1a8b60513f74f3f3c4beb6e72d7d8bf0,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x53edfb0c19ff89d1d654042db99b203e,0x1001010111120,[.raw 2 0x1f7755f 8 0x12f020404013802]⟩,⟨2,0x336782aee749f275819205036b68771a,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020138020404]⟩,⟨2,0xd3d41e0421aa70e4edc370526fc4d90,0x100102111100,[.raw 2 0x37df55f 8 0x132020204012b02]⟩,⟨2,0x547b9ade99740bdc5ef35fc45d76e5e0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020132020204]⟩,⟨2,0x4d635d6fef8e12cccc62102795e3be9a,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x11858686e77ff4bfe733c547b6ec4a2,0x1001010200111,[.raw 2 0x1f77fd5 17 0x135012f012e012b0200020b0132020a04]⟩,⟨2,0x1da8b6a9d77d9b08dbca4acb7804dac2,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x14d97c651adccbe9f67bea30d2c638ce,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0xea0c0c3069b81ee739d4040bf97f586,0x110101211000,[.raw 2 0x35ddd7f 17 0x132020a040135012f012e012b0200020b]⟩,⟨2,0x2065b58b8338735aecdfda8b3ffaa2b8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0xd310b43592027d00087c67312ff3170,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18565.length) := [(0x4239911d34083063330b9802f045ff88,0,16),(0x3a5b789b332cad95fb0b559c811aa2fe,0,45),(0x10c85be16b476df6c9fb07fd970957808,0,50),(0x183578f5a575779395f80c97c17ac60c0,3,15),(0x11f1e241ddf0e5609337e9f05ae63d7c0,3,16),(0x971b67989f7b59d91167b24d37c8fdc4,3,25),(0x57dbd8888eb2464d149d8f804631bf84,10,15),(0x131223b661a9a21b3e953103a78e85ec,10,40),(0x570b5ae5bf58e65da60adc825c4334946,10,46),(0x299305ebc5ff145bb7102f933639902ae,10,50),(0x86092467188a93933bb5ee438e4d8b0e,13,48),(0x24bd94d26001420eed3ea2568369e2e2,13,53),(0x7ed187ea6abd4de3e40f7e39516153dc,14,34),(0x569ca4e858f33781d2559a9b9b22194,14,36),(0x2a887216d7c027ec44f163acc1e879bc,14,46),(0x424bab5cf2f43bd3a52ef2b47c81df92,14,47),(0x18b84969d33ab0f3fc26c0522d855194,14,54),(0x813446745f98694fe7e8907142252c,15,28),(0x5139da7f9d5d4705aa67541fc20b2970,15,56),(0x430cf9e44f6579ecf01f07d77e0a4392,18,47),(0x9190aa66bef40f6dd7e66609bba044,22,32),(0x1eea3f3e52619f98246abb061b29b442c,22,35),(0x165ecc7bc445142cf072b99533b3ddd4c,22,45),(0x3e11324b851e0a3775f20a7a07988b54,22,47),(0x29ad3412dba31e044da7544a93b540ec,22,50),(0xc1dbb71de58f1dad55b218dbae46bcb8,22,54),(0x1e2aff5dba9645ef2393c84d2807d9440,24,34),(0x2fd8548d5dc2e74e2cdfa7bbb2509c09c,24,35),(0x169e4ef65f09e9192edc854b1399db0,24,39),(0x19bec50160b5662a75239db109c1313a,24,40),(0xc0de5b88bc1e550348e605a7d48f8696,24,47),(0x21009c68b90ad427930974d65fab00662,24,50),(0x867e3d3e281f5d49cda5d735a8f5252a,24,52),(0xad42ea4df91373de3fd796df9d9af67a,24,53),(0xd3797ee3e1823787c4c6be27fe8796bc,24,56),(0x360de2d0d4d48728f321454bc6f70870,25,48),(0xbcfaab9162e27c30242144ced0321a30,28,34),(0x3bc810e1a0ca4a21f3843ae380a13478,28,36),(0xc17ba002076383bbaa9b64fab5ba6316,28,45),(0x25b40adfa0ebb84c948741ed579d51a0,28,46),(0x165945654f992862e5a9d5f1ecf5ef7a,28,47),(0x1b1daea18216bdf999dddc700bb6e6f0,28,50),(0xd7e72cefa1c74cabe8939b4544569c92,28,54),(0x73d095e23d2afbcdaf4e89002811617c,29,53),(0x64f7d932f1ee2b3f22ded71ca8225528,31,53),(0x1563f15ee3d76dd846a0f405188c3a84,32,32),(0xda332a7129fb76c12694d15d438ee20,32,36),(0x62b7cff78d5d64bee557f47dcc9c719e,32,46),(0x7ce7b21df6d345cdbb8bc6c7d5cdcf5e,32,54),(0x143ed62b4309ed87151427e6b6e27ed10,32,56),(0xfd41c85f4c209e8ac1a7384ca0ddd34,33,35),(0x477c731b7ab2ea6be8d2b529bc94304,33,40),(0xa6617c98a2c299468e884492f263b760,33,50),(0x7c137edcb78302ba0e6f791f5b427512,33,56),(0x2c2d5858fbbb99f742ed00ca23fba8b7,40,48),(0xc32c86092f2ef1a7d50b98dfcc2d04,40,53),(0x37a3e7003c83a500f75293a678d3de5,40,54),(0x23fd9ea24477b5d7140ac1a71a22c4c97,45,56),(0x3a02e3fa0d7eae8f8e34cf37b52e98c5,47,52),(0x2374162c8e042435f998f79f5d4fe8df9,48,50),(0x10da3dc150b5f7e259e09c451da677ddf,48,51),(0x15d9bdc1df5900ce4640152db802cd961,48,54),(0x273fff62a3aa51dfccf47f266aca90f67,48,56),(0x163c41bdba99b2df6b8b9ac37cf7a9c57,50,52),(0x1d157e52eaab555325832fee1796f594,51,53),(0x1bb171a7dad317a81e13b1cb4238d7578,52,52),(0x23a4273fcee1ad5ecb5a627e2052df0c,53,55),(0x1a18ecf668c3b658152d3a2fce5da079d,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x6d47c7f732064c6c589be453dc0b4064,![2,1,-4,-1,2,2,1,-2,-3,2,-3,-2,2]),(0x1294f289997514a025b05b197ec1c3c,![16,5,9,40,-14,6,-3,14,-31,-11,4,-2,21]),(0x8bc171f11262d0fe9d08f05f10a230,![23,9,-26,3,40,-20,-30,0,7,2,8,5,20]),(0xd775a097db783c957fc0385398b97c78,![0,0,2,0,1,0,-1,-2,0,0,-2,4,-2]),(0x1fdcef210a8743697e6a1af5246b144,![1,0,-2,0,4,1,4,-2,-4,0,-1,-2,-1]),(0x176505dc7aa97a0ac86e0d707c1d463c,![3,-3,-2,0,3,-4,-2,4,2,0,2,3,2]),(0x187c5049da746c1f23a66b2b155a4,![25,-32,-22,-1,26,-36,-23,40,23,-5,23,30,17]),(0x85794be2aeeca7bf2e0df8881bdc48,![1,4,11,-7,-9,-4,3,28,-36,12,2,-14,40])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 151
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t18565 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18565

namespace W113Vega13.C00.N18569
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18569
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18569.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x35d4c327af3c860c,0x1001010121000,[.raw 2 0x1f7777f 12 0x1380201360130012d022408]⟩,⟨2,0x2f93ad55b519ff58,0x1001020111000,[.raw 2 0x1f7f57f 21 0x138023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x10f50317f3890e48,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201360132012d06]⟩,⟨2,0x38b07048af2d0d24,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x250c78524516f93c,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x98685afa3cbe3fa,0x1100100112100,[.raw 2 0x17df5df 6 0x13402013502]⟩,⟨2,0x24748fe6925ac6b8,0x1011012000111,[.raw 2 0x1d77fd5 10 0x136012d012b06013202]⟩,⟨2,0x12cf9d2fbd24483a,0x100101211000,[.raw 2 0x37ddd7f 12 0x132020134012e012b020a08]⟩,⟨2,0x36bf1d8b0850a3ac,0x111001020011,[.raw 2 0x357dff5 12 0x1300201380136012d022408]⟩,⟨2,0x171696341a9a1ffe,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13602012d02]⟩,⟨2,0x33ca6a5b7f7e6a36,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x2365408c52921ebe,0x100102111100,[.raw 2 0x37df55f 10 0x1360132012d06012b02]⟩,⟨2,0xad275c260314ec8,0x1001010211000,[.raw 2 0x1f77d7f 23 0x138020a370a2e052c1e240a220420021d0215020e0f13]⟩,⟨2,0x956241eb1004808,0x1011010200111,[.raw 2 0x1d77fd5 12 0x134012e012b020a08013202]⟩,⟨2,0x188ed8e41b367fd6,0x11011002011,[.raw 2 0x3d75ff5 6 0x13502013402]⟩,⟨2,0x11aad3cde8dc794c,0x110101211000,[.raw 2 0x35ddd7f 12 0x132020a040134012e012b06]⟩,⟨2,0x3bb71bc99557440,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x48b568ace16502c,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2d012a012946240a210a1f0e1b0a187811013802]⟩,⟨2,0xada13e5d89d080,0x110101200111,[.raw 2 0x35ddfd5 23 0xa370a2e052c1e240a220420021d0215020e0f13013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18569.length) := [(0x467fdd0d75375f0c,13,55),(0x8025b9723787ace,13,56),(0x2008ce5b3b37131c,14,14),(0x3334374ae2dafb62,14,56),(0x8102f148bc176608,15,55),(0x5d65a15ed62557bc,18,36),(0x1dee4eb54e43496a,18,50),(0x1148544a2b9e1222,18,52),(0xe478d268bcadae0,19,29),(0x13455ca29806e646,19,52),(0xc43d9fd6a10cc96,20,46),(0x34cadfd7b3ba3988,21,34),(0x94c7951e62e11474,21,43),(0x583142b24b39e878,22,34),(0xb24375bf28e7e034,22,35),(0x219aeeb14d76a3b54,22,36),(0x293ad1f367236758,23,36),(0x4de4daf1b3092e34,23,46),(0x86be3a18aaf4b09a,24,46),(0xbc451b706064afa8,24,52),(0x2dab5793095bcb28,25,29),(0x46cf7960cdefe30a,25,43),(0xb114e1f4eb874d2a,25,54),(0x8a1eddcc8c8501f8,25,55),(0x17206f5a419e994cc,26,36),(0x41f63c21cd849bf4,26,46),(0x4b6ff5ddc56e1ea6,26,55),(0x11b10da96b2817400,26,56),(0x2d6b16791ef0da34,27,36),(0xc30fa206e114a5c0,28,36),(0x2de709f2e2e6aa2,28,50),(0x41714dcd6f690ad4,29,29),(0x77d68e95cb050b98,29,34),(0xc94e3e2f7245040a,29,43),(0xbd3766d49da37c1c,29,44),(0x31d594efd3c1fe8a,30,46),(0xcc2f1a68ad5dfbfc,31,36),(0x6a1a52898e672b6,31,45),(0x5dba650227e2f8a,31,46),(0xeb8800cb65dd8f4,32,32),(0x1547321d9578ccb0,32,34),(0xc67df8a7b1108e34,32,35),(0x49662963e5865d54,32,50),(0x1782d087959a4c230,33,34),(0x1e3bd4d2c243a8b40,33,36),(0xc8462cf0a2a4b5e0,33,55),(0x2a33d6e053b676a06,35,53),(0x548926a4947155394,35,54),(0x3c442e9d00010690,36,38),(0x6582ae8746ab9be,36,39),(0x1c1f4650f9b20688,36,40),(0x17155b9341ce2c9,38,46),(0x194579a0bb8a382,39,46),(0x347acbba60b5ece,39,50),(0x32a8b20a21a9dd,39,56),(0x1b9237778e49fbb3,40,56),(0xaad2115b37b48c6,41,46),(0x17b97165d93f6f1f,41,56),(0x165ee562bd46e09,42,44),(0xd086855e9ac096c,42,46),(0x1a926e31d490b0d9,44,55),(0x2b34d2b96d0b2d55,47,52),(0x588a9337fe872c59,49,49),(0x9fbe69208cf49736,49,54),(0x4e3c04f8409144c1,50,50),(0xc68ed77f5bdf9a37,52,52)]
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
theorem conclusion : AffineWireTree.Solves t18569 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18569

namespace W113Vega13.C00.N18571
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18571
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18571.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x268c1,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x2cecd,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201350134012c06]⟩,⟨2,31457,0x100102111100,[.raw 2 0x37df55f 10 0x1350134012c06012b02]⟩,⟨2,0x2021b,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x1d275,0x1001010111002,[.raw 2 0x1f7757f 6 0x13902013802]⟩,⟨2,0x1cb19,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,38790,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13602012d02]⟩,⟨2,88155,0x110101000112,[.raw 2 0x35ddfd7 6 0x13802013902]⟩,⟨2,0x1d068,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,12255,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18571.length) := [(5645,0,0),(10308,0,1),(10128,0,2),(9544,0,3),(8941,0,4),(8731,0,5),(9546,0,6),(11273,0,7),(9463,0,8),(9335,0,9),(11806,0,10),(9636,0,11),(8452,0,12),(5031,1,1),(10202,1,2),(10152,1,3),(8331,1,4),(9497,1,5),(9742,1,6),(11407,1,7),(8959,1,8),(9763,1,9),(11254,1,10),(9150,1,11),(9456,1,12),(5331,2,2),(10976,2,3),(8641,2,4),(9198,2,5),(9831,2,6),(10678,2,7),(9732,2,8),(8782,2,9),(10645,2,10),(9435,2,11),(9473,2,12),(5634,3,3),(9621,3,4),(9132,3,5),(9369,3,6),(9670,3,7),(10901,3,8),(8547,3,9),(9419,3,10),(9813,3,11),(10007,3,12),(5690,4,4),(10494,4,5),(9622,4,6),(9074,4,7),(10638,4,8),(10235,4,9),(9567,4,10),(11677,4,11),(8699,4,12),(0x155b26,4,55),(5370,5,5),(10641,5,6),(8532,5,7),(9826,5,8),(10657,5,9),(8442,5,10),(10038,5,11),(10333,5,12),(5368,6,6),(8910,6,7),(9050,6,8),(10303,6,9),(9350,6,10),(9328,6,11),(10115,6,12),(5574,7,7),(9520,7,8),(9678,7,9),(10082,7,10),(8182,7,11),(11297,7,12),(5620,8,8),(8660,8,9),(10097,8,10),(11210,8,11),(8775,8,12),(5993,9,9),(8575,9,10),(8916,9,11),(11439,9,12),(5364,10,10),(9066,10,11),(9677,10,12),(0x38c1d0,10,36),(0x6c2ce,10,46),(6023,11,11),(9225,11,12),(51866,11,47),(5289,12,12),(0x14fe60,12,46),(46437,12,53),(7262,13,29),(0x2dd44,13,46),(0x3fa7f,13,55),(0x4628d,14,36),(42249,14,46),(0x4f06a,15,36),(0x3ae3b,22,36),(0x128195,24,34),(25581,24,35),(0xb4b05,24,36),(0x5b8c9,24,43),(84300,24,46),(73761,24,50),(0x4fb21,24,55),(1419,25,29),(0x23f6d,25,43),(33804,25,57),(0xa489d,29,44),(83880,29,48),(69360,29,50),(0x5b370,32,36),(0x431bf,33,36),(0x51c49,34,35),(0x30aebe,34,45),(16867,34,46),(0x199afd,34,47),(0xfdcad,34,50),(0x4f1d3,34,51),(0xdc974,34,57),(0x57009,35,46),(0x27c945,35,53),(0xe6a86,35,57),(0x105003,36,45),(0x2a246,36,47),(0x1b0136,36,48),(0x72b86,36,53),(22071,38,46),(7647,40,47),(0xa93f7,43,43),(0x1c334,43,46),(0x688c7,43,48),(0x68e08,43,53),(0x58b29,43,54),(0x207f7,44,46),(52938,44,53),(0x876d3,45,53),(58730,45,54),(0x847d7,45,55),(0x11d441,46,54),(0x2dbf9,47,50),(0x358e3,47,55),(0x7d4c4,47,57),(0x5566e,48,57),(0x34d62,50,53),(0x221ccc,50,54),(0x18e1d,50,55),(0x791f7,50,57),(0x4654c,51,55),(45670,52,55),(0x6021b,52,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(14560,![1,1,-1,1,1,-3,-2,3,1,1,-2,4,1]),(34,![19,29,-1,-35,29,-4,5,-40,3,3,-39,-12,37]),(133,![15,-13,-11,-6,25,-16,17,-17,5,5,2,12,-40]),(1324,![14,-4,-40,-15,9,-13,-1,24,9,9,26,-24,16]),(4115,![4,3,2,-2,-2,-2,0,1,-2,-2,3,1,-1]),(136,![40,30,25,-22,-25,-20,2,7,-20,-20,25,6,-8]),(969,![16,6,11,-21,25,-40,-16,-1,30,19,-23,17,8]),(48,![14,0,20,40,-11,-27,-28,29,22,-38,33,7,-21]),(2105,![11,-16,-40,18,30,-2,-1,6,2,0,3,-8,5]),(1615,![3,-3,12,14,2,15,-27,-5,-7,-6,-9,1,40]),(503,![22,18,-4,-15,-18,-17,-6,40,-22,25,14,-38,18]),(36352,![1,1,-2,-3,2,1,2,-3,-4,2,1,-3,2]),(284,![13,10,-20,-27,18,14,20,-29,-40,15,6,-33,21]),(1012,![11,-8,-25,-23,40,-2,-20,-9,17,6,-4,31,-3]),(1305,![17,5,-5,-14,-4,-5,14,-4,8,-16,27,-7,-40])]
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
theorem conclusion : AffineWireTree.Solves t18571 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18571

namespace W113Vega13.C00.N18572
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18572
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18572.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xa6df93f,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x95478de,0x110101000120,[.raw 2 0x35ddfdf 8 0x139020133022204]⟩,⟨2,0x802ab34,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x3aaf7f0,0x100102111100,[.raw 2 0x37df55f 10 0x1350134012c06012b02]⟩,⟨2,0x5c88947,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201350134012c06]⟩,⟨2,0xac54791,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x557ca39,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13602012d02]⟩,⟨2,0x53558da,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xbe7557,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x514b7d,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18572.length) := [(0x93118,0,0),(0x125e10,0,1),(0x126659,0,2),(0x126987,0,3),(0x125ed2,0,4),(0x125ae7,0,5),(0x125bc3,0,6),(0x12621d,0,7),(0x12610d,0,8),(0x125bff,0,9),(0x125983,0,10),(0x1265e7,0,11),(0x125e97,0,12),(0x4bc90cec,0,36),(0x4adfcef,0,43),(0xc6d3b20,0,47),(0x6c2c352,0,50),(0x36c00c94,0,57),(0x92e21,1,1),(0x1259ed,1,2),(0x125c17,1,3),(0x1261dc,1,4),(0x1262e7,1,5),(0x1260e3,1,6),(0x125c41,1,7),(0x125db7,1,8),(0x125fbb,1,9),(0x12607d,1,10),(0x125d3b,1,11),(0x125e65,1,12),(0x92ec3,2,2),(0x12622a,2,3),(0x1261e5,2,4),(0x125e6b,2,5),(0x125def,2,6),(0x126120,2,7),(0x126221,2,8),(0x125d39,2,9),(0x126070,2,10),(0x1260ea,2,11),(0x125d2e,2,12),(0x9355a,3,3),(0x125c85,3,4),(0x1261f5,3,5),(0x125c2f,3,6),(0x126412,3,7),(0x125965,3,8),(0x125beb,3,9),(0x125f80,3,10),(0x125bac,3,11),(0x12632a,3,12),(0x15886660,3,34),(0x92ec3,4,4),(0x125c74,4,5),(0x125e80,4,6),(0x125ee3,4,7),(0x125e85,4,8),(0x125fdf,4,9),(0x125d4b,4,10),(0x126011,4,11),(0x125f2d,4,12),(0xc80c6b,4,40),(0x1f906f41,4,55),(0x92f03,5,5),(0x125e65,5,6),(0x12601d,5,7),(0x125cc8,5,8),(0x125c2c,5,9),(0x1262e6,5,10),(0x125b24,5,11),(0x1263d9,5,12),(0x92fd9,6,6),(0x125ddf,6,7),(0x125f1a,6,8),(0x125f52,6,9),(0x126014,6,10),(0x125df4,6,11),(0x125ef1,6,12),(0x9305a,7,7),(0x125e44,7,8),(0x125f54,7,9),(0x125ba8,7,10),(0x1260e0,7,11),(0x125e3e,7,12),(0x931c4,8,8),(0x126243,8,9),(0x125a85,8,10),(0x12632b,8,11),(0x1259a4,8,12),(0x9300a,9,9),(0x125f8d,9,10),(0x12604b,9,11),(0x125d6a,9,12),(0x92de9,10,10),(0x125e10,10,11),(0x125ffc,10,12),(0x12e7fe4da,10,36),(0x29b41a5e,10,46),(0x978140c,10,53),(0x931a4,11,11),(0x12598c,11,12),(0x311a4dc7,11,52),(0x93231,12,12),(0x2d16936d,12,46),(0x39f2b33,13,53),(0xf0c9ffc,14,36),(0x16f8640,15,53),(0x87f2046f,24,34),(0x1e75d389,24,36),(0x474c05,24,40),(0xcc21067,24,43),(0x34b264c,24,45),(0x9f09e63,24,50),(0x10f46b16,24,55),(0x50c846,26,40),(0x479899,28,50),(0x2415631,29,29),(0x64d8601,29,36),(0xd946357,29,50),(0x77e6afa,32,34),(0x3b6dd8c3,32,36),(0x18d9cf,32,46),(0xb96461,32,50),(0x158cc9d,32,55),(7243,33,40),(0x6cdb5b44,34,35),(0x103310315,34,45),(0x6a0aa72,34,48),(0xae60f92,34,50),(0x2d4402e5,34,51),(0x3d06fa01,34,52),(0x5d80531d,35,46),(0x9ee018eb,35,53),(0x5aa541db,35,55),(0x75ab7140,36,45),(0x1caf7475,36,48),(0x1f744bfb,36,53),(0x43c703f,36,56),(0x46b382,38,46),(0xe7e6af,40,48),(0x3d9e3a,40,57),(0x2e61b332,43,43),(0x3f2ca247,43,48),(0x28995a4f,43,53),(0x1558bb9a,43,54),(0x203f2077,44,53),(0x248b38f,44,55),(0x2d3fca57,45,53),(0x158369da,45,55),(0x4a4a1a5,46,49),(0x297139b2,46,52),(0x3f62c232,46,54),(0x36b2abf,46,55),(0x4d49b89,46,57),(0x152f4e53,48,50),(0x6ead6824,50,54),(0x15382aa6,52,52),(0x29d16d1d,52,55),(0x3140192,53,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x555a1,![10,-7,13,1,2,-26,-6,16,28,11,-18,40,-34]),(0x898763f,![2,0,-1,-2,4,-1,-1,0,-1,1,-1,1,2]),(0x28323,![19,1,14,40,6,3,-11,6,-24,-18,-3,15,9]),(0x1a9d741,![1,3,4,-4,-2,0,-2,-2,0,-2,0,2,1]),(0x90ca9,![17,-20,-40,-37,12,37,14,-12,-18,15,22,-35,-2]),(0x2161de,![8,-4,2,40,-18,17,-2,15,-24,-5,4,-20,15]),(0x47cfd,![30,-5,37,40,-4,-24,-16,17,19,-15,-20,24,2]),(0x15ebdd,![2,2,-14,21,22,3,-16,18,-20,11,-12,-24,40]),(0x471c4,![10,7,-19,-6,6,-28,-6,18,24,-14,40,-10,6]),(0x68903,![17,31,28,-20,-40,-10,-1,8,-22,8,5,-22,13]),(0x49e3c,![13,11,9,25,13,-5,-19,2,-15,-15,-16,40,16]),(0x2d60a77,![2,0,0,-1,1,-2,-1,1,3,-1,1,2,-4]),(0x35e98,![21,6,-30,-40,40,-11,24,-15,-22,39,-34,13,2])]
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
theorem conclusion : AffineWireTree.Solves t18572 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18572

namespace W113Vega13.C00.N18575
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18575
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18575.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1ebfc,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x2325e,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,71911,0x110101012001,[.raw 2 0x35dddfd 6 0x13802012f02]⟩,⟨2,36787,0x110101011002,[.raw 2 0x35ddd7f 10 0x138020134012e012b06]⟩,⟨2,61281,0x100102111100,[.raw 2 0x37df55f 10 0x138012f012c06012b02]⟩,⟨2,41405,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13602012d02]⟩,⟨2,78591,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,7044,0x1001010100112,[.raw 2 0x1f777d7 10 0x134012e012b06013802]⟩,⟨2,57709,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013802]⟩,⟨2,29539,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b020138012f012c06]⟩,⟨2,93351,0x11011020011,[.raw 2 0x3d75ff5 17 0x237013501330230012b020a030d013402]⟩,⟨2,61862,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,56830,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,22219,0x101201010001,[.raw 2 0x377ddfd 10 0x13902012f0224020a06]⟩,⟨2,29687,0x102101010001,[.raw 2 0x37dddfd 8 0x13902012f020a04]⟩,⟨2,27475,0x100102111000,[.raw 2 0x37df57f 10 0x132020136012d012b06]⟩,⟨2,38295,0x1000110121100,[.raw 2 0x1fd775f 14 0x13801370134012f012b0a013002]⟩,⟨2,16099,0x111001020011,[.raw 2 0x357dff5 14 0x13002013801370134012f012b0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18575.length) := [(35962,0,0),(72216,0,1),(71224,0,2),(71248,0,3),(71787,0,4),(71323,0,5),(71946,0,6),(71223,0,7),(71257,0,8),(71397,0,9),(71224,0,10),(71193,0,11),(72056,0,12),(36495,1,1),(71050,1,2),(71110,1,3),(72385,1,4),(71219,1,5),(72116,1,6),(70927,1,7),(71065,1,8),(71001,1,9),(70542,1,10),(71021,1,11),(72842,1,12),(35960,2,2),(71498,2,3),(71357,2,4),(71869,2,5),(71364,2,6),(71287,2,7),(71600,2,8),(71762,2,9),(71494,2,10),(71447,2,11),(71402,2,12),(35718,3,3),(71557,3,4),(71622,3,5),(71099,3,6),(71779,3,7),(71342,3,8),(72194,3,9),(71388,3,10),(71821,3,11),(71254,3,12),(0xfdbab,3,34),(0xfc1d2,3,52),(36080,4,4),(71307,4,5),(71717,4,6),(71196,4,7),(71586,4,8),(70661,4,9),(70945,4,10),(71428,4,11),(72321,4,12),(35835,5,5),(71494,5,6),(71364,5,7),(71764,5,8),(71291,5,9),(71697,5,10),(71525,5,11),(71387,5,12),(36099,6,6),(70879,6,7),(71253,6,8),(71506,6,9),(71204,6,10),(70941,6,11),(72142,6,12),(36249,7,7),(71424,7,8),(72064,7,9),(71947,7,10),(72100,7,11),(70655,7,12),(35694,8,8),(72171,8,9),(71288,8,10),(71662,8,11),(71367,8,12),(35309,9,9),(72746,9,10),(71665,9,11),(70617,9,12),(36020,10,10),(71711,10,11),(70576,10,12),(0x44eea,10,50),(36034,11,11),(70983,11,12),(36451,12,12),(42123,12,51),(12623,12,55),(0x11627c,12,56),(23785,13,51),(37565,14,46),(5987,14,50),(71341,16,55),(86451,22,35),(0x3983d,24,50),(0x34655,25,43),(0x5480b,29,50),(14187,29,53),(2418,29,55),(86915,31,45),(0x11d003,32,36),(3738,32,45),(0x3b0a8,32,46),(45002,32,57),(0x22c9a,33,45),(0x2057c,33,50),(35404,33,57),(0xbd31d,34,47),(0x6a82b,34,48),(0x1782ec,34,51),(0x21bc3,34,53),(0x5ace5,34,54),(0x25e469,34,55),(0x2c0709,35,35),(0x1773b8,35,54),(0x11411f,35,56),(52010,36,38),(0x322800,36,48),(70144,36,53),(0x282dc0,36,55),(0x19e6bb,36,56),(14095,38,46),(22693,38,50),(28701,40,56),(0x8c3ed,43,43),(0x1a8a12,43,48),(0x369cb,43,49),(0xfd237,43,54),(0x1526a4,43,55),(16783,45,45),(0x314a2,45,56),(0x31c16,45,57),(0x2e4ac,46,48),(0x3dafb,46,52),(0x8ce2f,47,55),(0x44921,48,50),(0x65314,48,53),(0x21ba4e,48,57),(0x9f1b2,50,53),(0x1a39b2,50,54),(45853,50,55),(0x1d9f5,50,56),(0x425c5,51,51),(0x5a9ab,51,52),(0x66983,51,57),(0x43632,52,52),(69724,52,56),(0x21d43f,52,57),(0x68f75,53,55),(0x1cccae,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(592,![0,20,-26,14,24,-20,-28,40,-6,-8,-15,31,0]),(66891,![4,-4,0,2,1,1,0,1,-2,-1,-1,-1,1]),(5129,![2,4,-1,-1,2,-1,2,-2,-1,-2,-3,-2,4]),(152,![18,40,-7,-11,24,-5,21,-25,-7,-21,-27,-17,40]),(1308,![3,6,5,16,-10,-8,6,5,18,-40,19,-1,-4]),(1209,![34,25,-39,-23,-26,-33,37,27,-29,23,40,-22,-22])]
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
theorem conclusion : AffineWireTree.Solves t18575 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18575

namespace W113Vega13.C00.N18577
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18577
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18577.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,10755,0x1100100121100,[.raw 2 0x17df75f 25 0x134020539053814370f3519300f2b022102190418020d2315]⟩,⟨2,0x1c1b1,0x100102111100,[.raw 2 0x37df55f 10 0x138012f012c06012b02]⟩,⟨2,0x1c0d3,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x2022a,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,33588,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013802]⟩,⟨2,0x2f676,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,5728,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x229be,0x110010002111,[.raw 2 0x35f7fd5 6 0x13a02013102]⟩,⟨2,10380,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x1eac2,0x110101012001,[.raw 2 0x35dddfd 6 0x13802012f02]⟩,⟨2,62767,0x1000110121100,[.raw 2 0x1fd775f 12 0x1380137012f020c08013002]⟩,⟨2,3292,0x111001020011,[.raw 2 0x357dff5 12 0x1300201380137012f020c08]⟩,⟨2,50286,0x110020001111,[.raw 2 0x35fff55 23 0x13a020a370a320531052c142b052506180213020d1913]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18577.length) := [(44254,0,0),(88771,0,1),(88534,0,2),(87121,0,3),(88125,0,4),(88046,0,5),(88246,0,6),(87673,0,7),(88547,0,8),(88315,0,9),(88003,0,10),(88858,0,11),(87853,0,12),(44053,1,1),(87412,1,2),(88363,1,3),(89020,1,4),(88264,1,5),(87371,1,6),(88577,1,7),(88168,1,8),(88040,1,9),(88046,1,10),(88207,1,11),(88593,1,12),(44384,2,2),(88370,2,3),(87583,2,4),(88815,2,5),(88368,2,6),(87951,2,7),(88444,2,8),(87788,2,9),(89162,2,10),(87622,2,11),(88718,2,12),(44574,3,3),(88040,3,4),(87789,3,5),(88729,3,6),(88667,3,7),(88157,3,8),(88505,3,9),(88037,3,10),(87993,3,11),(88462,3,12),(44501,4,4),(87575,4,5),(87787,4,6),(88488,4,7),(88227,4,8),(88487,4,9),(87462,4,10),(88751,4,11),(88120,4,12),(44159,5,5),(88914,5,6),(87850,5,7),(88293,5,8),(88407,5,9),(88376,5,10),(88400,5,11),(87797,5,12),(44497,6,6),(88199,6,7),(87515,6,8),(88303,6,9),(88675,6,10),(87664,6,11),(87435,6,12),(44364,7,7),(88108,7,8),(88472,7,9),(87737,7,10),(88333,7,11),(88325,7,12),(44335,8,8),(87695,8,9),(88569,8,10),(88028,8,11),(89156,8,12),(44183,9,9),(88081,9,10),(88134,9,11),(87730,9,12),(44338,10,10),(88089,10,11),(88369,10,12),(0x10359c,10,36),(0x311c0,10,46),(44173,11,11),(88109,11,12),(0x4790a,11,29),(57454,11,46),(0xf1dd5,11,54),(44961,12,12),(53550,14,29),(0x14468e,14,36),(0x2aaf5,14,50),(38085,14,53),(0x188b8,15,46),(0x4c8fe,16,54),(0x26648,16,58),(41715,18,29),(24971,18,58),(0x2a20e,22,58),(0x1e85b,24,47),(0x85c68,24,52),(35284,24,54),(0x4ed8c,28,58),(45845,29,29),(0x783f2,29,36),(4228,29,42),(3876,29,46),(87803,29,58),(8096,31,34),(0xc21ff,32,36),(0x58fb0,32,50),(0x30bb3,33,58),(0x20e7ad,34,36),(0x1083ad,34,44),(0x685be,34,46),(0x8d372,34,47),(0x2ea96,34,50),(0x1390f5,34,51),(0x7b2de,34,53),(0x7d93f,34,54),(0x1441ad,34,55),(0x4426e,35,43),(0x10e661,36,48),(0x181994,36,52),(0x3df176,36,55),(0x43248,36,57),(0x12ba7b,36,58),(90852,37,46),(0x25deb,37,53),(16779,38,46),(26985,39,53),(30200,39,54),(38614,39,57),(3061,40,47),(30115,40,54),(5088,40,57),(0x430b1,43,43),(0xe1c89,43,48),(0x33352,43,51),(0xd2859,43,53),(0x29c06,43,54),(0xaccc2,43,55),(0x39a374,43,56),(0x1b5ad7,43,57),(0x63e92,46,48),(25248,46,50),(0x6f1bd,46,57),(0x24cbe,46,58),(0x25518,47,55),(0x6a7b0,49,55),(0x252993,50,54),(0x224f46,50,56),(0xd728e,50,58),(0x1fd4d3,52,58),(0x1ec04b,53,55),(0x6f3fa,54,55),(89091,54,58),(0xe3649,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(761,![4,29,-36,-3,40,-23,-36,20,2,4,-32,19,12]),(653,![40,-40,-32,22,18,33,-27,14,-20,-17,23,-28,9]),(322,![32,4,2,-40,-1,8,-10,-20,10,-6,7,14,-7]),(159,![4,-3,-16,-3,6,6,18,3,-23,15,-10,6,-40])]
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
theorem conclusion : AffineWireTree.Solves t18577 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18577

namespace W113Vega13.C00.N18579
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18579
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18579.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x49373da3ac53ef59f46831cb504dac8710,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x56a39eb828ae132b2fe875de69b58c3a756,0x1100100121100,[.raw 2 0x17df75f 25 0x134020539053814370f3519300f2b022102190418020d2315]⟩,⟨2,0x90d05a6d06640ca7e1ab3823d21a86754a4,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x8db711418a5b2fd629bfcf2c2b92df7e04,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13a02012d020304]⟩,⟨2,0xeb8ee711c5adc1a2e6b18fa044696eea50,0x11011020011,[.raw 2 0x3d75ff5 25 0x539053814370f3519300f2b022102190418020d2315013402]⟩,⟨2,0x2f208c689915c80b8300fc4c7279bdf850c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x8193224f1071a554b9a50b585dab799b532,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x19069cac1c6a7f34b1dec6424d9acce5d6a,0x120111100,[.raw 2 0x3fdf55f 10 0x137020304012b020b04]⟩,⟨2,0x2662699ed8e152cb21b4c820338946c51cc,0x100102111000,[.raw 2 0x37df57f 8 0x13202012b020204]⟩,⟨2,0x3799c72cd5c04217548ed82bf02fa160706,0x110101021001,[.raw 2 0x35ddf7d 12 0x1380201370130012f020c08]⟩,⟨2,0x112806d764b10381d68607db36fa4567990,0x110101011002,[.raw 2 0x35ddd7f 8 0x13802012e020c04]⟩,⟨2,0x665ebea487ccb3ab904235de82a9476b00,0x11011002011,[.raw 2 0x3d75ff5 6 0x13502013402]⟩,⟨2,0x28a8c05a9db33f21fc73b3dc2bf483ac60c,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013802]⟩,⟨2,0x2ace7face82d3ea1e6926260e53e2f06962,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x72fedf289a9c892588daab76526423fab12,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x73d2f8d4e09c00ba65031310fe3b37c5326,0x110101012001,[.raw 2 0x35dddfd 6 0x13802012f02]⟩,⟨2,0x1d27f0db69e525aaddbab213ff815f7d7f4,0x1001010121100,[.raw 2 0x1f7775f 8 0x13b020130022404]⟩,⟨2,0x3fdddfda006bdb798cab1654f0bba81d066,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13602012d02]⟩,⟨2,0x9d7d5a978af9e417e92fb2e150e74461a4,0x101101210001,[.raw 2 0x375ddfd 12 0x13a0138012e020b08013902]⟩,⟨2,0x922d62c84f2c6b6b018328fa750ff6c9d96,0x1000110121100,[.raw 2 0x1fd775f 8 0x13b022404013002]⟩,⟨2,0x5b56a64359f90f5265d632f06467bb429b8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x7797970cca57256344ac46fa6464495d8aa,0x1010010201110,[.raw 2 0x1df7f57 12 0x13902013a0138012e020b08]⟩,⟨2,0xde12ed9ef47c43dbe7ea62375d6893c872,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18579.length) := [(0xf66ea7fa60d590eb0f6dcd34ad0674edfce,13,46),(0x50d6597781ea18f4c32f877ed3060fc44b6,14,50),(0x3e1c4999a32472b2c814a55ca0f5acf86dc,14,51),(0xcb51ef36d984518eed28bc04cd33b4a2b8,15,36),(0x80b4ec573fe118f2f2c90c59f950aac29e0,16,55),(0x923676d3e266eaa9c5520cca847622fec7a,16,57),(0x3627833bba67acbafc1994c0faad556f00b8,18,35),(0x28e630849de064c062e360279df24a35a56,18,48),(0x21fef12ec37b64c44e5dbbd6041221c73de6,18,55),(0x18a3c03cf8ce9cd01e2c8df9b7eef4db1c2,18,56),(0x7ecb3d553dea8024cbca2cb73ff11a5432a,19,56),(0x5cd0214cc35becde139848074062da379a8,20,35),(0x35880d0989b67d6f798467cc66b35a0c4f2,20,55),(0xeada284603df68178e180a01a1ff5184130,20,57),(0x2f5c2e950552dd22e7409f3ef609677bb9c,22,52),(0x118617acc1ee3442b0169b145363884b53d8,24,35),(0xe059990c71e508192893ba62008896bf32e,24,52),(0x238e2972904d0e28814224cb0de0e0da1a4,24,57),(0x320fd672cba947ec05b96b2d117a77908e,29,29),(0x6268189c5308d3daead6930eee39074c2e0,29,46),(0x12ec5540cdc264994e5ed76b014d77602bdc,29,50),(0x98eb3d4340647f61fecc5b625078b2c4a60,29,56),(0x145615d126523c3f3a114f650498bc920c4,31,45),(0x372838c439298827ae4309f7f528c3a7a858,32,36),(0x1658b486eb2ad1d1c0dc11ea925ff6252d4,32,46),(0x11252920c1ac3bfc6c5ad5f29aafc0df5b7c,33,36),(0x3bba1dee6f162db049022cdcadd869acdcae,34,47),(0x1355c7217337a64d189aee4f8e51ae33d352,34,50),(0x2e7f1934370db8d1c6c7b11de4b2d3d240e6,34,51),(0x83e8fcba7d6eba9474e072754f3a4aa04c70,34,53),(0x216323040cef8bda19156bd5b60ce798922,34,54),(0xb50d2ebff9ca6da7400421e18369b7161ebe,36,48),(0x92428d40af12c35121ff732a6cfe95731746,36,55),(0x45c113cbcd27e8701ecbc30f4041aae2df02,36,56),(0x4dbf0653f17ad5252f283120302525e9864e,36,57),(0x2f136aa09a9004acadeb86048ad7842532f6,36,59),(0x1fe29b99bc2f11830273aeef08dab7f1dfe,38,46),(0x13aeac8b65158bfe2415b9775047763b908,40,53),(0x2cced6b69d592c901836f39a4cbae6c097,40,54),(0x1996973b117ac70d30465a297d1576ef3bd,42,56),(0x2279f9259a0d4a497d950ff638d7732cbe0f,43,50),(0x384d1a895202877bf49e1169aa98e0dee722,43,51),(0x32987fd702b71ac612d559aa9af498a6777,43,53),(0x125d7644bf6e49f083de43a4aadccbbae7a0,44,46),(0xa00a9423b0ec528ddd037310714310c973,46,48),(0x10703656ab7e9407af6eed4ebc8f5e264e22,46,52),(0x287be5fa6c5e5f9f144eca00644f2db618bb,46,55),(0x9e0f94f13ff4bb7dedf7acc046926487ef6,46,58),(0x6bae48afc288a8772799c90d1dea90b148c6,47,52),(0x9a6d1497d59172f1c024d7b031ef4b63c3e3,50,54),(0x6eba7d3c95cfc05cc2420f35dbe08d07920e,50,56),(0x905f9bfa5560068b077fc72c7801382610c,52,52),(0x1834a170ea5a912dd86695c99b11ec1516f8,53,55),(0x3620ecc92cd32145565390e20098c90d4597,53,57),(0x3c2e21270c973848078e683dc9ed24a341a,54,58),(0xff996b78650aa3546d8622e3c1a1ca579e2,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x458c05e66feabe81ee93799e73d1532fd6a,![1,0,-3,-2,1,3,0,-4,-1,3,-1,-1,3]),(0x43934e95391d7b30e63acddd7ccc6701632,![2,2,-3,-1,-1,-4,4,1,-1,1,2,-1,0]),(0x35ebb21cd01cf64d59d98b33c64dfd5bcd2,![1,1,4,2,-1,-1,-2,1,0,-3,2,0,2]),(0x1b53f8084e04cd17b25572f88b945801012,![1,0,-2,1,4,-1,-2,3,-1,0,-3,1,2]),(0xa81d61b7cc61a7867bedd9115d619820f9e,![1,0,-2,1,4,0,-1,-1,-1,2,-3,0,4]),(0x788b51bc60626bcd07ac1e2c53f757006,![11,4,-24,12,39,-4,-6,-7,-10,16,-31,1,40]),(0x33e2d93f474b04a2b341e8431614a2c6b96,![4,-2,2,0,0,2,-2,-1,-1,-1,1,-1,1]),(0x1b31b59a68a52dc97375b9494cde2894ee,![8,-25,-16,40,23,-12,15,-28,24,-27,17,28,-19]),(0x775e62fd2a3511c6b90acb3d683b5db3138,![2,-4,-1,3,1,1,-1,2,-2,-1,1,-1,3]),(0xae58b36b2e07f46889cf3f8e101d4e1562,![0,1,1,2,-3,1,0,-2,-1,-1,4,-1,0]),(0x14f8372ce52c598176272bca3ab9f0152e,![3,6,-37,-3,4,9,25,-38,-16,40,-7,2,27]),(0x108bab9d06270bac4ad5872455e8b1d432,![34,-9,19,-5,4,-22,17,-15,-16,-8,7,40,-5])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 165
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t18579 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18579

namespace W113Vega13.C00.N18580
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18580
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18580.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x6cd6e3db82d5f16548dd80,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x168a3c09765ef06b0b2528,0x11011020011,[.raw 2 0x3d75ff5 25 0x539053814370f3519300f2b022102190418020d2315013402]⟩,⟨2,0x3f1e8e416ee60108458904,0x11211000011,[.raw 2 0x3d75ff5 26 0x463b2d3746352d2b012a121d081b141808170814018715013402]⟩,⟨2,0x88e2ea7c1bcfb46e888e90,0x110101010021,[.raw 2 0x35dddfd 23 0xa3b05390538053705340221041d0219020d1413012f02]⟩,⟨2,0x1df7b938747f0b193773c0,0x110101011002,[.raw 2 0x35ddd7f 8 0x13802012e020c04]⟩,⟨2,0x2ef6545a8626f35deb99c0,0x110101210001,[.raw 2 0x35dddfd 40 0x5ee3b01963a06a03804d83703c23403c23001af2c0129182804d823058a2201fa150af819012f02]⟩,⟨2,0x15528d0c4dd0a39c4304d8,0x1100100121100,[.raw 2 0x17df75f 25 0x134020539053814370f3519300f2b022102190418020d2315]⟩,⟨2,0x99045b2b57d4942c2bd27c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x313896eb6dc6663202d3a4,0x110101021001,[.raw 2 0x35ddf7d 12 0x1380201370130012f020c08]⟩,⟨2,0x262f18779ad7393c7da22e,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13602012d02]⟩,⟨2,0x7ca0f9afef94aeb5afdd50,0x110011000211,[.raw 2 0x35f5ff5 6 0x12d02013602]⟩,⟨2,0x263ca9f592e0f0a2ddaf4c,0x110101000021,[.raw 2 0x35ddffd 27 0x13b020a390537053405320f30192f0421021a02190818040d2317]⟩,⟨2,0xdd6e328940de193f6e09c4,0x110201000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0xbc5ff929f22fa89bd0027e,0x120111100,[.raw 2 0x3fdf55f 10 0x137020304012b020b04]⟩,⟨2,0x230a53310c17a3b839dd42,0x1000110121100,[.raw 2 0x1fd775f 10 0x137020c020306013002]⟩,⟨2,0x7d79d51705e7fa9d6c2864,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x83c55d37e6c519cb8eb82a,0x111001020011,[.raw 2 0x357dff5 10 0x130020137020c020306]⟩,⟨2,0x4541766e2e5493cb16c800,0x1111001020011,[.raw 2 0x157dff5 10 0x130020c040137020304]⟩,⟨2,0x1d699738918203ab90ec28,0x1001010120110,[.raw 2 0x1f777d7 12 0x1370130012f020c08013802]⟩,⟨2,0x43f78bb5d28ad7070e77b4,0x1001012100110,[.raw 2 0x1f777d7 10 0x12f012c012b06013802]⟩,⟨2,0xa2848dbddc2082ee0fd31e,0x1001010101120,[.raw 2 0x1f7775f 23 0x12f020a3b05390538053705340221041d0219020d1413]⟩,⟨2,0x605c4d5fc51318e70cf44,0x110101211000,[.raw 2 0x35ddd7f 38 0x643b4b3a01e13901af381937323502933264300228082601fa2228201e1d048d1b012e020c04]⟩,⟨2,0x205b18723baedcddef833a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x1362e1f67281f184447d48,0x100102111000,[.raw 2 0x37df57f 8 0x13202012b020204]⟩,⟨2,0x635589d21b964f3eb2fbd2,0x100101211000,[.raw 2 0x37ddd7f 25 0x13202053b053a0a3705340a22021d0a160215040e020d1915]⟩,⟨2,0x1cb7409aaee3d060681740,0x1010010201110,[.raw 2 0x1df7f57 12 0x13902013a0138012e020b08]⟩,⟨2,0x1a57cd0e3e96e0b359ae68,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18580.length) := [(0x15eff076346f66b96af0d8,13,26),(0x49a5f82f30ce7554fb9174,13,51),(0x6a704f90a0a2e8cf0574e4,14,14),(0xfa3d699901f15da37774,14,39),(0x3d877b5cc085d7e01dfa24,14,44),(0x25bde7c7ae6734b5ec979ee,15,56),(0x1127d0f13dfc13c10cf1174,17,52),(0x2efd8e018e1c3b8ea4476ec,18,35),(0x70cb0bcbd29986dadcdf62,19,48),(0x113ffaf4ce90349d8fb7b28,21,43),(0xcae59b17daa3531223f34c,21,46),(0xa7e6a4e03140aadb843e68,21,59),(0x22bc0f6ebf3805fd8128c0,22,25),(0x2937b8bdd715186469e12e,22,55),(0x25ac615f81b75609b9d2674,22,57),(0x1258018c87e5cd837a632a0,23,35),(0xbcfaf96041a8105cacc1fc,24,24),(0x18f189dc9b0df4b3fec629e,24,50),(0xe97bee74933af34693848a,24,55),(0x143911d7f3d7aa7a50597aa,25,48),(0x1c1d903187cb030104395c,25,56),(0x15e3879447985a1c1dc0c32,27,55),(0xcc12bf094a8c26abd91d4a,27,59),(0x5730123b87295fff234d4,29,29),(0xa1625d0c9d9841291ce22,29,46),(0x4bec3602794c67d286d768,29,48),(0x14e82e7410f21008902d7c6,29,50),(0x4814295aac08819ca1c9e6,29,53),(0x7b4c7fada6c2b2beed1744,29,55),(0x2ff5b15d8e068949d8a3fba,29,59),(0x4d8f079e301437430915f0,30,56),(0x2ae54e1b6378c926603264,31,32),(0x1c87e55125dc654835fbe7c,31,35),(0xc88d88de10ba35bb1c69a6,31,45),(0x7eb30e3c848baaee5f7d50,32,32),(0x8f0e8863f35421a9b238b4,32,46),(0xa7b16e84589e251ddf0162,32,59),(0xb5dfc95beb3bd3314dfce2,33,45),(0x863f022f0fc74e0c880108,33,46),(0x14b9b907addcca4fee38e56,33,50),(0x449298658bd82122ce912da,33,59),(0x1e163c7052842b406b8bf4,35,40),(0x568ecb38473732961e0bb0,35,42),(0x1d19097eaef93ff6605ee4,38,47),(0x16e0bdbc0a7384962dbc02,38,50),(0x30e8ffce259f36bb6461b8,38,54),(0x2024935f9086ed4a75bd55,38,55),(0x6cf9d7845350407c8fe2c4,38,59),(0x26ef7976befae8d316a726,39,47),(0x811624deb81837994c5db,40,51),(0x263cca817c5fd85a462e06,40,53),(0x342a0c4c41da88ea1058c,40,54),(0x1c3ba3ee4df32515ef38ee,40,55),(0x1c07c1ea62afb5d4203f70,40,56),(0x6aa24873995689ec3af6a,40,57),(0x613c29a6714c80219523e,41,53),(0x508c704dcb86e66ab9305,42,43),(0xaeecdf4ac858810b6eccd,42,53),(0x10a389ba6d496638d18c5a,42,55),(0x72a3d3099bf4fd7423efa,42,57),(0x33382739813f62f88e54233,48,51),(0x6d81348409873b01ed9e72a,50,54),(0x167b6de1fd37ad1a3694fed,52,52),(0x135fce4dc3fce8df15d7343,55,55),(0x136c80bd7c96f3f3030ccef,58,58)]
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
theorem conclusion : AffineWireTree.Solves t18580 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18580

namespace W113Vega13.C00.N18584
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18584
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18584.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3870e,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x1ee63,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,46788,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,33749,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13602012d02]⟩,⟨2,54511,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,50564,0x1001120111000,[.raw 2 0x1f5f57f 12 0x13b0137012b020308012d02]⟩,⟨2,49935,0x1001010200110,[.raw 2 0x1f77fd7 10 0x138020132020a020006]⟩,⟨2,0x29235,0x1001010100120,[.raw 2 0x1f777df 10 0x1380201300224020306]⟩,⟨2,37651,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1cb07,0x110101011021,[.raw 2 0x35ddd7d 10 0x1300224020306013802]⟩,⟨2,3606,0x1011010200110,[.raw 2 0x1d77fd7 10 0x138020a040132020004]⟩,⟨2,38094,0x111001020011,[.raw 2 0x357dff5 10 0x130020137020c020306]⟩,⟨2,41345,0x110021000111,[.raw 2 0x35fdfd5 12 0x12d02013b0137012b020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18584.length) := [(7591,0,0),(13354,0,1),(14200,0,2),(13400,0,3),(14512,0,4),(14230,0,5),(14406,0,6),(13661,0,7),(13426,0,8),(14204,0,9),(14073,0,10),(13051,0,11),(14964,0,12),(0x59b2c,0,15),(0x41f1f,0,50),(0x325b8f,0,52),(0x134951,0,53),(35422,0,55),(6777,1,1),(13306,1,2),(12564,1,3),(13504,1,4),(15114,1,5),(14748,1,6),(13525,1,7),(13603,1,8),(14933,1,9),(13733,1,10),(14037,1,11),(13696,1,12),(6632,2,2),(13446,2,3),(14234,2,4),(14391,2,5),(14247,2,6),(14135,2,7),(13853,2,8),(14585,2,9),(13973,2,10),(14141,2,11),(14438,2,12),(6761,3,3),(13868,3,4),(15633,3,5),(15505,3,6),(13445,3,7),(13879,3,8),(13783,3,9),(14351,3,10),(12995,3,11),(12752,3,12),(0x34cc4b,3,52),(0x70e68,3,53),(7029,4,4),(14713,4,5),(14649,4,6),(13205,4,7),(13961,4,8),(14295,4,9),(13727,4,10),(12549,4,11),(14140,4,12),(44645,4,53),(5994,5,5),(12489,5,6),(15202,5,7),(14780,5,8),(13270,5,9),(13829,5,10),(15079,5,11),(14147,5,12),(6342,6,6),(14856,6,7),(14561,6,8),(13547,6,9),(13921,6,10),(14619,6,11),(14517,6,12),(6643,7,7),(13664,7,8),(13904,7,9),(14428,7,10),(13524,7,11),(13691,7,12),(7069,8,8),(14006,8,9),(13817,8,10),(13162,8,11),(13043,8,12),(7108,9,9),(13217,9,10),(13738,9,11),(14039,9,12),(7544,10,10),(14998,10,11),(14311,10,12),(0x35b0d7,10,36),(0x56254,10,46),(0x61d31,10,53),(7326,11,11),(13665,11,12),(7410,12,12),(0xe5a2e,12,53),(0x99652,12,58),(0x43471,13,53),(0x22973,13,59),(0x346da,14,34),(0xf1965,14,36),(0x44968,14,58),(0x3c0ad,15,36),(0x6030c,18,55),(35759,22,46),(0x36ec4,22,50),(9472,22,56),(0x14e02b,24,34),(0x6105b,24,36),(23818,24,50),(0x19537,24,58),(0x242ad,28,36),(0x22c76,29,36),(6600,29,40),(0x251dc,29,50),(22185,29,55),(0x7af71,29,58),(0x1a506,31,52),(27602,32,36),(0xa6dfc,33,36),(69885,33,59),(9755,34,40),(1428,34,42),(0xe03c7,34,43),(0x6bc24,34,53),(0x183587,34,54),(0x42bd64,35,43),(0x1a10b7,35,46),(0x52f91,35,54),(0x1a9741,36,48),(0x12b270,36,53),(0x1df797,36,55),(97,40,40),(20341,40,48),(23273,40,53),(11737,40,58),(15296,42,55),(0x117ed0,43,43),(0x36246,43,46),(0x35e7be,43,54),(91617,43,58),(0x49b3f,46,54),(0x37dfd,46,55),(0x67142,48,53),(0x1b3d2,48,59),(0x1f6bc1,50,54),(0x2429f0,52,59),(0x259eb,53,53),(74868,54,57),(0x11e316,55,59),(62533,57,57),(0x1e0ab,57,59),(0x6f1d6,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(416,![2,11,-9,9,34,-40,-36,40,-2,-5,2,30,9]),(198,![40,-26,-3,9,29,-3,7,-1,3,3,-4,-30,24]),(572,![2,-29,-14,4,-8,14,10,10,-9,-18,40,23,10]),(217,![8,-13,-4,-40,22,-16,36,8,-1,-18,-14,10,-39]),(0x22f52,![2,1,1,-4,-1,0,0,0,-3,1,0,1,3]),(666,![15,13,13,-40,-8,-4,-2,-5,-30,11,5,9,29]),(415,![10,25,9,40,12,-40,-29,15,24,-8,-14,12,6]),(0x27080,![1,-1,-4,1,3,-1,1,1,0,1,0,-3,2]),(13250,![0,1,-4,-3,1,-1,-1,0,3,0,3,2,-4])]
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
theorem conclusion : AffineWireTree.Solves t18584 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18584

namespace W113Vega13.C00.N18586
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18586
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18586.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,7523,0x1011012000011,[.raw 2 0x1d77ff5 27 0x12b020a3b053a05370a341432052e052c0620041f021a08113217]⟩,⟨2,11650,0x11011000211,[.raw 2 0x3d75ff5 8 0x13b020904013402]⟩,⟨2,70010,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,56837,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,50897,0x1100100121100,[.raw 2 0x17df75f 17 0x134020237013501330230012b020a030d]⟩,⟨2,78720,0x1100100111200,[.raw 2 0x17df57f 8 0x13402013b020904]⟩,⟨2,0x1b56c,0x111001020011,[.raw 2 0x357dff5 10 0x130020137020c020306]⟩,⟨2,64353,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13602012d02]⟩,⟨2,43832,0x110101011021,[.raw 2 0x35ddd7d 10 0x13a0224020a06013802]⟩,⟨2,44652,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,14187,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,24206,0x1111021000011,[.raw 2 0x157dff5 12 0x13c0132012b060137020304]⟩,⟨2,89652,0x1001010200110,[.raw 2 0x1f77fd7 10 0x138020132020a020006]⟩,⟨2,0x2683e,0x1001010100120,[.raw 2 0x1f777df 10 0x13802013a0224020a06]⟩,⟨2,7126,0x100101211001,[.raw 2 0x37ddd7d 10 0x1320200040138020a04]⟩,⟨2,4072,0x1011010200110,[.raw 2 0x1d77fd7 10 0x138020a040132020004]⟩,⟨2,30007,0x10110121100,[.raw 2 0x3dd775f 10 0x137020a020306013902]⟩,⟨2,85218,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,47323,0x101101211000,[.raw 2 0x375dd7f 12 0x132020904013b0222020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18586.length) := [(5638,0,0),(11939,0,1),(11339,0,2),(11201,0,3),(11289,0,4),(11521,0,5),(12086,0,6),(11159,0,7),(11822,0,8),(11680,0,9),(11120,0,10),(11069,0,11),(11549,0,12),(69833,0,16),(0x3c018,0,50),(5574,1,1),(11874,1,2),(11168,1,3),(11293,1,4),(11450,1,5),(11324,1,6),(12186,1,7),(11203,1,8),(11014,1,9),(12353,1,10),(11666,1,11),(11302,1,12),(5783,2,2),(11832,2,3),(11797,2,4),(11084,2,5),(11402,2,6),(11682,2,7),(11835,2,8),(11466,2,9),(11037,2,10),(11310,2,11),(11464,2,12),(6361,3,3),(11329,3,4),(12607,3,5),(10963,3,6),(10622,3,7),(11265,3,8),(11866,3,9),(11333,3,10),(12230,3,11),(11536,3,12),(0x21f65,3,40),(5019,4,4),(13242,4,5),(12208,4,6),(10103,4,7),(11337,4,8),(11770,4,9),(11722,4,10),(11555,4,11),(11355,4,12),(5277,5,5),(10415,5,6),(12092,5,7),(11525,5,8),(11871,5,9),(10993,5,10),(12130,5,11),(11960,5,12),(5619,6,6),(12860,6,7),(11435,6,8),(11047,6,9),(12147,6,10),(11562,6,11),(11544,6,12),(5360,7,7),(11991,7,8),(11444,7,9),(11199,7,10),(10376,7,11),(11200,7,12),(5700,8,8),(11028,8,9),(12124,8,10),(11547,8,11),(11251,8,12),(5860,9,9),(11825,9,10),(12180,9,11),(11718,9,12),(5288,10,10),(10841,10,11),(11639,10,12),(0x24c85,10,46),(5948,11,11),(11684,11,12),(5806,12,12),(0x21f2cc,12,58),(0x2a7f3,14,34),(0x94e9b,15,36),(26415,15,60),(5724,16,58),(72396,18,50),(0x63a25,18,55),(0x1d0de,18,57),(0x4055e,22,34),(0x3b6fc,22,43),(0x1010fa,24,34),(13491,24,36),(0x2ab6f,24,52),(0x7844b,29,36),(0x47753,29,50),(0x1e6b0,29,53),(0x417f3,29,58),(0x3e0fd,32,36),(92473,33,36),(0xc6a19,34,43),(0x5b512,34,46),(0x3be70,34,53),(0x29b2eb,34,54),(0x405c5,34,56),(0x2ad5e,34,58),(0x71be8,34,59),(0xfa711,34,60),(0x1bf77c,35,43),(0x2f893,35,46),(0x189bb,36,40),(0x20ecf1,36,48),(0xd79d7,36,53),(0x87b14,36,54),(0x2468cd,36,59),(0x2276e4,36,60),(37903,39,59),(3589,40,48),(34372,40,53),(4130,40,54),(22892,40,55),(5184,40,58),(17079,40,59),(9210,42,59),(0x4cd89,43,46),(0x96cf4,43,53),(0x2a2780,43,54),(0x9e98c,43,56),(0xb99f4,46,50),(0x7ee8c,46,55),(0x2f570,46,56),(24646,46,59),(0xd568d,48,53),(0x763f8,50,53),(0x190fb5,50,54),(0x109f20,52,52),(0x92edc,52,58),(0xce977,53,57),(71528,54,56),(0x61016,54,57),(0x229f8,56,57),(34832,57,58),(0x100036,58,60),(0x12b923,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(611,![11,-7,-6,10,40,-35,-27,36,-3,-6,5,13,6]),(0x1ad62,![2,-2,1,2,1,1,1,0,-1,-1,-1,-4,2]),(782,![17,-27,17,-8,-19,20,-11,12,-21,-15,40,17,-7]),(3333,![12,-12,-40,-35,13,1,17,-12,-14,26,10,16,24]),(479,![9,11,1,-40,-11,-24,23,26,11,-20,10,-31,-8])]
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
theorem conclusion : AffineWireTree.Solves t18586 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18586

namespace W113Vega13.C00.N18588
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18588
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18588.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2c5eb721aab2664,0x100102111100,[.raw 2 0x37df55f 27 0xa3b053a05370a341432052e052c0620041f021a08113217012b02]⟩,⟨2,0x71bf4bbb5c2680a,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x179a8a8b340d52ce,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13602012d02]⟩,⟨2,0xc37ed805375b742,0x11011000211,[.raw 2 0x3d75ff5 8 0x13b020904013402]⟩,⟨2,0xc3835f465947ac,0x1011012000011,[.raw 2 0x1d77ff5 27 0x12b020a3b053a05370a341432052e052c0620041f021a08113217]⟩,⟨2,0x85986c4807429ca,0x101001010021,[.raw 2 0x377ddfd 21 0x13d02053c053b05360a24021602140410020d0f11]⟩,⟨2,0x17b031d0fc48407c,0x111001020011,[.raw 2 0x357dff5 10 0x130020137020c020306]⟩,⟨2,0x9975a3066b8c834,0x1010110101120,[.raw 2 0x1dd775f 21 0x53c053b05360a24021602140410020d0f11013d02]⟩,⟨2,0x9ccdfa3e620f94c,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x9dba3b4f682bbbe,0x1102111000,[.raw 2 0x3f5f57f 10 0x13c020904012d020c04]⟩,⟨2,0xce7730b95012d5e,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0xd8a0f9f52873ed4,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x5c6295d8825bd3e,0x100101211001,[.raw 2 0x37ddd7d 10 0x1320200040138020a04]⟩,⟨2,0xb033c9f4a4df9c,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5370a22021d04160215020e0a0c0f0f013202]⟩,⟨2,0xa232d91f26d3a2e,0x1011010200110,[.raw 2 0x1d77fd7 10 0x138020a040132020004]⟩,⟨2,0x2424c493ebb924a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x4642908a784abc2,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c04013c020904]⟩,⟨2,0x192601ec127b9f6,0x1111012000111,[.raw 2 0x1577fd5 22 0x12a01290128012701261421141a460e01af11013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18588.length) := [(0x1f2253a6d7a5946c,0,13),(0x1870c75d5353fcb8,0,24),(0x3c80659407f6d55c,0,26),(0xed7979e6f1c815e,0,40),(0xa347236ddca2d5c,3,40),(0x98daf83f68da5020,9,56),(0x1e85b49e2494001d6,9,60),(0x780c7616b5126904,11,61),(0xe69bceb2f028a83a,12,58),(0x3cf080a46f85afe,13,53),(0xd64c21c8577e108,14,36),(0x1925bf02b41ab936,14,56),(0x18b1a1b708ddd120,14,57),(0x9597fa794bfa840,16,22),(0x14b76d1f896898e,16,53),(0x6a77e03400c480f0,18,35),(0x2242e7637024fcbe,18,55),(0x36a606909ca68a0,18,56),(0x1758ac5bbe8bfb88,18,59),(0x28de828e6fed23c6,18,60),(0x288b62e51dc8b388,18,61),(0x1d53ee72f65c864,20,34),(0x59b97acf7bf2d6,20,39),(0x1e479559a14a9a8e,20,60),(0x128fcf8d3a09f8c4,21,34),(0x8ceea5ec78f1d84,22,22),(0x1900f7454bc22206,22,43),(0x261425e2922dadfa,22,47),(0x27680b37ed48822,22,60),(0x7f2956936f8e8d0,23,34),(0x48571a10aa2fcbc,24,24),(0x8e15980863339864,24,34),(0x38f28e80f70437a,24,40),(0x1daa80cb430a0396,24,52),(0x22e03839ab50f35a,24,55),(0x31f3c78ff9b524c8,24,57),(0x52fcfa67afd48e4a,24,61),(0x8f3158be8bc67f6,25,53),(0x702a53768be9d00,26,34),(0x2d77aec9331e1f4,27,34),(0x2f66b58c4b5b642c,27,36),(0x40314dff8b52d47a,27,59),(0x85019f1066dc88c,29,29),(0x75bc27c046e8a250,29,34),(0x337ae3ee176e61de,29,48),(0x521a4ef55c02b5e,29,59),(0x2bf5c34e27931c28,29,61),(0x3c367eeeadc4eec,31,31),(0x5faad25d9fe31758,31,36),(0x178790c17c201aee,31,52),(0x76ea0cd42b7124e8,32,36),(0xd38eb2b668cecfa,33,52),(0x8d9062e39f2f8f6,34,39),(0xbe1760f651e9e66,34,46),(0x280c55eeb6665e52,34,60),(0x3c94245f624b5f08,35,53),(0x7800558aee80a9c,36,40),(0x3b38ef2f82cb1ce,38,43),(0x19466a35e22a098,40,43),(0x2da4bba130f7f58,40,52),(0x2224b9b1891a4b0,40,54),(0x2e8ebd5458b78320,43,48),(0x7c692362adf0a8de,43,54),(0x9a461fb33e9778df,43,57),(0x5bd8514bac5278df,43,61),(0x1388ee3ce533647f,51,52),(0xd0612651e9920b42,52,52),(0x71855d84ea4b2cd3,52,58),(0x56c67033fef6fd91,53,60),(0x8013a6bdb63fdd25,54,56),(0x9c13e778200091d4,54,60)]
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
theorem conclusion : AffineWireTree.Solves t18588 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18588

namespace W113Vega13.C00.N18589
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18589
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18589.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x7ea70bcee125568a90,0x11011000211,[.raw 2 0x3d75ff5 8 0x13b020904013402]⟩,⟨2,0xe8f825e9f4fa8e5f72,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13602012d02]⟩,⟨2,0x2f505f53425b45564c,0x1100100111200,[.raw 2 0x17df57f 8 0x13402013b020904]⟩,⟨2,0x31c47a511b76904d06,0x2101001010011,[.raw 2 0x377ddf5 6 0x13902013d02]⟩,⟨2,0x1d93f6eacd86e248c6,0x1011012000011,[.raw 2 0x1d77ff5 27 0x12b020a3b053a05370a341432052e052c0620041f021a08113217]⟩,⟨2,0x2221b3f57c5891f1fa,0x11011020011,[.raw 2 0x3d75ff5 23 0x53c053b053705350530021d02180216040d0f13013402]⟩,⟨2,0xa4910ca51c82e9545e,0x1020110101100,[.raw 2 0x1fd775f 6 0x13d02013002]⟩,⟨2,0x535c41bfb9d2fcf00e,0x1010120101100,[.raw 2 0x1ddf75f 12 0x13d02013a0137012b020b08]⟩,⟨2,0x37f2c09f53ceb1fbf2,0x100102111100,[.raw 2 0x37df55f 27 0xa3b053a05370a341432052e052c0620041f021a08113217012b02]⟩,⟨2,0xc86a77e1cb00207bd4,0x111001020011,[.raw 2 0x357dff5 13 0x13002013d0137013401330209]⟩,⟨2,0x8d51d1ec6f35d8b584,0x1102111000,[.raw 2 0x3f5f57f 12 0x13c020904013d0139012d06]⟩,⟨2,0x4e3f96c7f48ac6fc18,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x9a276e88c93b63a4,0x101101211000,[.raw 2 0x375dd7f 14 0x132020904013d013b0139022208]⟩,⟨2,0xa021dd27dde17e3c76,0x1001010200110,[.raw 2 0x1f77fd7 10 0x138020132020a020006]⟩,⟨2,0x2facefefb49bc73d14,0x1001010100120,[.raw 2 0x1f777df 10 0x13802013a0224020a06]⟩,⟨2,0x14427ed6e35570a436,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x6faecbb025f1d3d82a,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x6488328c156809756,0x100101211000,[.raw 2 0x37ddd7f 21 0x13202053d053905370a22021d04160215020e0f11]⟩,⟨2,0xa2d56dd4bdfdcab2,0x110101211001,[.raw 2 0x35ddd7d 10 0x132020a020006013802]⟩,⟨2,0x9e7f0d911e4b17450,0x1011010200111,[.raw 2 0x1d77fd5 21 0x53d053905370a22021d04160215020e0f11013202]⟩,⟨2,0x312c3a6dda3f2201ea,0x1011010200110,[.raw 2 0x1d77fd7 10 0x138020a040132020004]⟩,⟨2,0x2dc18a7803843ef0fe,0x1010010200111,[.raw 2 0x1df7fd5 14 0x13d013b01390222080132020904]⟩,⟨2,0x2742706bfa76a7fe06,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18589.length) := [(0x26104df6245b37f7b08,0,15),(0x2f0244c6949fb2ab2ac,0,26),(0x78f9a5fc0dca75463e,0,40),(0xc02d86922d7e463fbda,9,60),(0xeb8735785fe4f29c24,14,36),(0x556fa25dbf4b42ccbc,14,43),(0x31073c89ba0dfcd189a,14,57),(0x9103191c2019c01054,15,52),(0x4090d6d76e7bb0c2870,18,35),(0xa3a2e7144fa63c3326,18,55),(0x9019bd8ee6fcdcf15c,18,59),(0x2476c2173250470b6c4,18,60),(0x490e2ff5c1767d9f74,20,34),(0xfe5c62cb16a30c6ca8,20,58),(0x5982252e6c3fe89b48,22,22),(0x149112ded28e3005f28,22,36),(0xed04eed8282e23b77e,22,43),(0x90eca8413d3a401d14,22,47),(0xcfbc601ca455f7ccf6,22,56),(0xc11405f9c4f314b97c,22,57),(0x780d1125fcd1f57c9e,22,60),(0x462335865f9c6135b4,24,26),(0x521b861de317e904614,24,34),(0x1fb2cf959372cb51a14,24,35),(0x24b933953fe2210db2,24,40),(0xcc646139e876ad3380,24,52),(0x148b8825c1a002566f6,24,55),(0x333c108df53f426ee68,24,57),(0x9a45a8db251a5e1520,24,58),(0x26ae3911fb433aa756,24,60),(0x6e3b4f8f5b22edd9aa,25,53),(0x195c00c2609b9e1662,25,54),(0x17a197dab44778e9f8,26,52),(0x10630d2de87d4ab0ca8,27,34),(0x219bf64e54680195456,27,59),(0x1202e174f1e8c23433e,27,60),(0x3ae70f262bee382324,28,34),(0xdf0ac523ff35391014,29,29),(0x18f872e5bf481ad3d0,29,31),(0x4e0a963500a4de026,29,40),(0x15e0c7c0cad0749fd06,29,46),(0x23a39aa124be0cafe,29,50),(0x37fb677e83cd673d1c,31,31),(0x20e1c1ac032ba7c736c,31,34),(0x1fa25c7ac84357a78c2,31,52),(0x12eeb72c0414d161174,31,59),(0x3b8bcd4315d9ba853b4,32,36),(0x5d70548a90794de264,32,53),(0x1618860d1f3261a05e0,33,36),(0x35eb7391f4b2656396,33,46),(0x89cb489ff9045ab92,34,39),(0x21bf63bf1f2a467f0,34,40),(0xa4122700f0d5c3760,39,46),(0x9ba23ccad001136a2,39,56),(0x77e10e72aa71e4138,40,57),(0x16e23ae2dffc45d6fa,41,53),(0x3963308297e8c61bd,41,58),(0x1c0330ad0ba34e8e61,42,46),(0x359f157fabf6aa75c9,46,60),(0x3f86deb59c9cd9a1b4,48,53),(0x1969ffbce1b676d5bd0,51,58),(0x3b10c0ded4a3b06fb0d,52,52),(0x33ed7320a0607d05ee6,54,56),(0x7466ae85a8e97aba7e5,54,60),(0x364e578e0cf7a4f2d88,56,56),(0x2159a426b3b82b9d8e1,57,57),(0x183caa7c83cb70c55b3,57,58),(0x389aca0da56d6a6dad3,59,61)]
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
theorem conclusion : AffineWireTree.Solves t18589 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18589

namespace W113Vega13.C00.N18591
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18591
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18591.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x274e9d6cd177d84024f428,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x914c3bdd994896048fcfa,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x618e8fba95450c4b44562,0x1001010121100,[.raw 2 0x1f7775f 10 0x13b0203040130022404]⟩,⟨2,0xc934820f74891f29a2892,0x11011020011,[.raw 2 0x3d75ff5 15 0x13a0137013501330230020b013402]⟩,⟨2,0x7cc8c47b9014a40cd8b38,0x1100100121100,[.raw 2 0x17df75f 15 0x13402013a0137013501330230020b]⟩,⟨2,0x5ebbc08e94f48626a0ba2,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x1cf8d66c456a5fcde9c4b4,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x50164462ee8a304c85d70a,0x1001010100120,[.raw 2 0x1f777df 10 0x1380201300224020306]⟩,⟨2,0x2370f9377f28869fb289c4,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13602012d02]⟩,⟨2,0x14591830686d9262c093e,0x110101211001,[.raw 2 0x35ddd7d 10 0x132020a020006013802]⟩,⟨2,0x6f3b7555bd04f645cf9be,0x110101011021,[.raw 2 0x35ddd7d 10 0x1300224020306013802]⟩,⟨2,0x11b2f4218087aeba6021f4,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x267bc5aa8ae2dcc4f2c588,0x2010110101100,[.raw 2 0x3dd775f 8 0x13a020304013902]⟩,⟨2,0x46ea85f9cd4f5fcfa317e,0x1001010200110,[.raw 2 0x1f77fd7 10 0x138020132020a020006]⟩,⟨2,0x18b9ddabb63c882f77f490,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x4040ffed96a84ee8dec4,0x2101001010011,[.raw 2 0x377ddf5 8 0x13902013a020304]⟩,⟨2,0x158296cb4a17e9df09227e,0x110101020011,[.raw 2 0x35ddff5 10 0x130022404013b020304]⟩,⟨2,0x2a976cceb1ed88587bc5c,0x1001010200111,[.raw 2 0x1f77fd5 10 0x12e020c040132020a04]⟩,⟨2,0x62864d514bf5094a04084,0x100102111000,[.raw 2 0x37df57f 8 0x13202012b020204]⟩,⟨2,0xacdcc07740461560601cc,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18591.length) := [(0x70d4d5169bc99ebf59a0c,0,33),(0x2d512f774ddb097227c3b86,0,52),(0x19bc6490bca6a933fe97e,3,40),(0x1c521bfafad4ea2195f514a,3,52),(0x3bc8baa95d4c00119fd3c8,13,34),(0x15f4c4cb307ef972f32edc,14,34),(0xafc0a9e56f6ab330425e9c,14,36),(0x17cf0ed7f5750b7bae531c,14,50),(0x99bf27535d36c0c7d1034,14,53),(0x8a789ead92e90a5b9820fc,15,36),(0x545b546498c82a746d07aa,16,53),(0xd8fb0bac8c26dd28b6c7b4,18,35),(0x25ea461e883f44a712e6d4,18,55),(0x7c27cff99330e13ea64db0,18,59),(0xe099f3b1afc6e806fb9e,22,40),(0x1808bcc24d634c1e679f2a,22,43),(0x220595cbc4e1595621b676,22,53),(0x492cc8df9c8f29c7f18994,22,58),(0x25dbbb0d78b1f948ed5e244,24,34),(0x8fdf8b9375821bd0a5013c,24,35),(0x14ce48bb3cbf432053de64,24,52),(0x18d54452a85f34f4b10ed0,25,53),(0x6df9d6bc224cd4140ce750,28,36),(0xa8d196a402a944d93011d0,29,36),(0x12c07a7760cca69d5c454,29,40),(0xa6cf2e975fb1e7f46082c,29,55),(0x28b62791f9ecdb4c84a7dc,31,34),(0x261034ceec312b2fffbc,31,45),(0x7d38edd144fa8de103c2d4,31,52),(0x6517615992626cae1ef6da,31,55),(0x2f7bee5e7363dfdc9ad5f4,32,36),(0x31e4ef9324e8c7cc31cadc,32,58),(0x698e5dbe04dc2a57e81720,33,36),(0xe6f1c6994522dbbed83854,33,53),(0x2beea2b116d23ce24fa76,33,58),(0x149d4099d2f05fbe30f00da,34,57),(0x232e444474f0a444eff01a0,35,46),(0x60b90227ee522bd9fb88f6,35,56),(0x13a681ad5d0a435faa48a24,35,58),(0x20ca22faf41ae9738608c78,36,48),(0xfc9b285254fcc4f301ba72,36,54),(0x148b15784a157f2dbfc423,40,53),(0x4cec7ee69ddefd0a026c5,40,54),(0x620ec7300ef713b6dcfea,40,57),(0x4c0af6bc6664fbfef992f,41,53),(0x216b05aea553e5658e73f,42,53),(0x8ff0f80ef979109c1ef387,43,59),(0x1f14ba5625d8c91995a077,45,46),(0x12e471f85c8fd7bca0bddd,45,53),(0x815cf288369756eb5f24db,46,47),(0x5913ce5b18495c8d00eb7d,46,50),(0x116334144aa00a16207345,46,52),(0x34fb45336e4d1f900752b0,46,59),(0x23d4bb4300c598fffaf493e,50,54),(0x18e9ff775f8562206c143a5,52,52),(0xf948ddc2c5fed8b91ea5d9,53,57),(0xd76ac4af278959ddd62466,53,58),(0x68641b4fd9dee4fdd1e877,54,55),(0x89d9dca1cb6d9a0ef76313,54,57),(0xe1ad7c5e389383756c06f4,55,58),(0x1373aff984606af12ca954,56,56),(0x1a9ee58e032ec6c62c9b65,56,58),(0x2185b864aa6b715ea8cd30,56,59),(0xa675226df5faf4be1df236,57,57),(0x113f829c92786b4ea5bc807,57,59),(0xb16a0439f46db2866a4f88,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x77379f5bbbee5baff50f0,![0,2,4,-1,-2,-1,0,0,-2,-2,0,3,-3]),(0x1d3ffcf22e1702e2f32fc0,![1,-1,0,1,3,-3,-2,4,-1,-1,1,2,0]),(0x6983adb9a600c5bb7a04,![3,13,24,24,-2,-7,-4,5,-14,-7,-16,-24,40]),(0x538244d540281e042eac,![25,27,40,-22,-38,-4,1,-3,-17,-36,18,36,-7]),(0x121139ce553c38ebae6c68,![0,1,-2,-1,1,0,1,-2,-4,3,-1,4,3])]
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
theorem conclusion : AffineWireTree.Solves t18591 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18591

namespace W113Vega13.C00.N18592
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18592
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18592.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x6dc890b7e0455af26,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x37e51b8170708d290e,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x218c1f615205024dc0,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x34597316712d35b030,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xb567828f9c2946c22,0x11211000011,[.raw 2 0x3d75ff5 25 0xa3b053a05380a370a350a2b041d021b021802121415013402]⟩,⟨2,0x1580b5700b47c4e16c,0x110101211001,[.raw 2 0x35ddd7d 23 0xf3b053a0a370536012828230821021d02121e13013802]⟩,⟨2,0x17a886506aefcd9fe8,0x1001210110100,[.raw 2 0x1f775df 21 0x53a0539193714360530012a0e18080d3711013b02]⟩,⟨2,0x3be1506ec04de32f5a,0x1001010100120,[.raw 2 0x1f777df 8 0x13802013b020404]⟩,⟨2,0xf286461c38783eb06,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x11f651f8f955698172,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13602012d02]⟩,⟨2,0x5d3ebbed112a11e766,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x2898ecebe81234c5ee,0x120111100,[.raw 2 0x3fdf55f 10 0x137020304012b020b04]⟩,⟨2,0x311ef61bea266bd322,0x111001020011,[.raw 2 0x357dff5 15 0x13002013a0137013401330203020b]⟩,⟨2,0x25579d93806c4cfce,0x1001010200110,[.raw 2 0x1f77fd7 23 0x138020f3b053a0a370536012828230821021d02121e13]⟩,⟨2,0x19f898441dbe19f28a,0x1020110101100,[.raw 2 0x1fd775f 8 0x13a020304013002]⟩,⟨2,0x2772907dd8537ad864,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x1574a346f8e7912b7c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0xfccb645452843a3bc,0x1011010200111,[.raw 2 0x1d77fd5 19 0x3c3a05393730052e022a141a1816730f013202]⟩,⟨2,0x113468ef674ce9dc74,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0xc76bd7745fed2e752,0x1011010200110,[.raw 2 0x1d77fd7 12 0x13a0130012f060132020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18592.length) := [(0x50230ac2160a7e803c,0,15),(0x178da16ca5ecd712328,0,26),(0x14e67f3298e44c7da2,0,58),(0x137d1bdad8876f45e,13,40),(0xa0f88475b42a10a8c,13,53),(0xf19512678c3cac49e,13,57),(0x4ffe36b7d6a8f0a0d0,14,52),(0x9528e1a2654b8a2f8,14,57),(0x9c11acac722db1eb2,14,59),(0x61e281de85ceadbeea,15,52),(0x4726acdb4e6829382e,16,53),(0x121042af2e6e9a761d8,18,35),(0x318b804a3d9735d20a,18,58),(0xdbb8325ec805de434,21,35),(0x5de46b4a3a24fa53c4,21,58),(0x59c45e32a277d7644,22,22),(0x240b8558725240d630,22,43),(0x1251fdabb51272627e,22,58),(0x10e7bb80d8016ae7d24,24,34),(0x66b6028a56cd17732,24,52),(0x11ae70d1244411a3a72,24,57),(0x15eda51aa9177c788c,25,54),(0x1e8bf2e4ffb5cad4f6,25,57),(0x16f0aad54856c06d2e,27,55),(0x564eb3989594d1f07c,28,58),(0x5b98dfaa49946058ae,28,59),(0x1fd3d4fc3f79ee471a,29,48),(0x1e5384183ab34494364,29,55),(0xe3effe6824526e62f0,29,57),(0xbf92627aec72022888,29,59),(0xd4a64f925c12a870d4,31,52),(0x3025593fad09753bb4,32,44),(0xc222cfa44749e4d7b8,32,46),(0x569bc776bee11338d4,32,50),(0x27fdb5bb96015d452,32,55),(0x12bd54f8d07fa28222,32,58),(0x61e1cfe3437283c500,32,59),(0xdb6b85eaf88be05b28,33,55),(0x133f942b130f98abbcc,33,59),(0x70ae7a2948418deb3a,35,46),(0x1302c2e01ae1357dee4,35,54),(0xb7c15bc70d90ffc17,38,55),(0x1c68aa4a8e2961e6e2,38,59),(0x674fc45bc55b9394,40,40),(0x11580a21ff578b5141,40,48),(0x90efc50b3a96f06f0,40,51),(0x16033d7217c71d4d11,40,52),(0x1cbd7ec445a5ae4c1a,40,53),(0x2d4f465686c0251b34,40,55),(0x156a56389c4029f285,40,57),(0x39e95870c93da21ad,40,59),(0x9b643dbde73c91799,41,53),(0xa885482ba3e05ecf1,43,46),(0xb5a465d225634d83a5,43,57),(0x16ada32b9152adced78,45,45),(0x1d7109c7cf680cd6bf2,46,47),(0x23aecad20fb2401268,46,49),(0x7c7f6ac2295fa9060d,46,50),(0x13cc0db13e994643c8,46,51),(0x3a6121de787388dff1,46,58),(0x140cfde1db7d1f4c37e,48,57),(0x2f2d961733ef921eced,48,59),(0xa4f1e25f1d5fb3c545,49,54),(0x551439de5bd8f0ce0d0,50,54),(0x1b646a4c81df4808865,52,52),(0x749a875126b67b6893,53,56),(0x6475d2aa61b2db1c47,54,57),(0x3757d8e0fae62744fb,54,58),(0xb657486c6b4bafe04b,55,55),(0xc987d102a772722682,56,56),(0xa417f6d00cecbd5bec,57,57),(0x9bd46268cd0a79cd91,58,58)]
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
theorem conclusion : AffineWireTree.Solves t18592 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18592

namespace W113Vega13.C00.N18593
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18593
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18593.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xb8450ad72dc93411ea869ae28aff68,0x100102111100,[.raw 2 0x37df55f 10 0x1350134012c06012b02]⟩,⟨2,0x1c2ccfa791a2938ca893a55df6e066,0x1100100121100,[.raw 2 0x17df75f 15 0x134020139013701330230012b020b]⟩,⟨2,0x27cee8f41c34023251336697c0b3ec,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x18dd50e549ab540f74bb9e7769c4afe,0x1001010100120,[.raw 2 0x1f777df 12 0x13802013501340130022408]⟩,⟨2,0xa4e40d5c74a8e61c606a2b64b4d34a,0x1001010200110,[.raw 2 0x1f77fd7 10 0x138020132020a020006]⟩,⟨2,0xb857a04fc3434b7955dbb3dba76c2e,0x120100111100,[.raw 2 0x37df55f 10 0x1390134013006012b02]⟩,⟨2,0x65c6bc8333d16d916489d1f4eab55a,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xa1362faf7de9f9883eaaa8f3e7800,0x110101211001,[.raw 2 0x35ddd7d 10 0x132020a020006013802]⟩,⟨2,0xc094e5fc93e3c165f996ba4591c39c,0x110101011021,[.raw 2 0x35ddd7d 12 0x13501340130022408013802]⟩,⟨2,0xbb815697d06ba27098d4c5da76f9f0,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13602012d02]⟩,⟨2,0x8f84fa3e9d5b1480c2e29c7b563972,0x20110101100,[.raw 2 0x3fd775f 10 0x1390201340130012b06]⟩,⟨2,0x4130c20becc91ac14335dc8d8b54ec,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201350134012c06]⟩,⟨2,0x1816627d909909d5e93689f22d5fc2,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13902023401320130012e022b0a]⟩,⟨2,0x47318349439ae644fcdde6a5697364,0x11011020011,[.raw 2 0x3d75ff5 15 0x139013701330230012b020b013402]⟩,⟨2,0x1246899b709c1435aa223272dc5fc5c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0xaccd6bf6729b66d2e91578c94fbae8,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x8322d687acda0b2de0381494fc7410,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x5679508f1f18d4af7e04e6118e2c50,0x1000110121100,[.raw 2 0x1fd775f 15 0x139013702340133012b020b013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18593.length) := [(0x38d143a10524cbbd9dec3b93ac83a20,0,15),(0x29fc8ddabd6577772b1b0f80d1d8c0,0,26),(0x14f8a0da39e1148fab75846cc061e1c,0,31),(0xa66b6bc2343c0a7a9986693a213632,0,50),(0x17faa3281a15491737cbbb218129954,0,51),(0x241a70d120ba893c4ceac32c0f0f850,0,55),(0x60a718e6119e056bc61bbb757595be6,12,46),(0xe1d52dddda846cea53e3fc88bc2da8,13,53),(0x198cff62604cd7ec15b98c5bc74020c,14,34),(0x696c83c25a14123081e1cb1bcbb6868,14,36),(0xdd974dca098fe7c74ce36cfb44e8,14,50),(0x4d91c90a9bfe6dbb2975c7d1c9e15a,14,53),(0x17cdf556d93f225db049d71f4a07472,15,53),(0x7d2e2ca0f92ab0935135f6376a2e70,18,26),(0x16f58443dbc456a8308bcc5190de584,18,35),(0x3f4e94f5b0d717d521a09e7dec16410,18,48),(0x2627289a449e63b22e0b32ebc31896,18,50),(0x9e5bdebf962aaabe5b0f918805c73c,18,51),(0x3580a37da2e00ad1663868d9f02da02,18,52),(0x2a0b0a71b3ea709bfa5c550fdf66872,18,55),(0x53f8ecc858954ddfeb314dd45e6706,21,53),(0x2f5e8cc28b96736446e4d4dc0fc69e,22,47),(0x6820af60a77b286c61ed7f0752a974,22,56),(0xf91e56ea87a558a5fd3ed8b434152fc,24,34),(0x36101a14be5cd12e9032b51970122b4,24,35),(0x8f686c47893b409be0c53047b1b21e4,24,36),(0x2dd5ead99a77bc8602f624c6c287b4,24,50),(0x1fd386a1318784dffea4fd3879812,24,51),(0xf7e57396993b1af61e9b6e7eb164c0,24,53),(0x1aaec410e2cff99cbf2358a837906c6,26,52),(0x9c44b6c0961c084b9037a5f40b4e4,28,36),(0x1d8b28a40d3320f55686551f6497d0,29,29),(0x162c168a41da1eed74364571c3df0,29,40),(0x2223b8b7154ba9486b8ddea53ad5024,29,50),(0x2bc731560ac4d7e77610d4d89b078cc,29,53),(0x779c0c8a45fe80f5c4c70e2f5c3ad0,31,34),(0x4787853ddeee6dd5a159ce6f587b6e,31,55),(0x15a427d93a816975aa88a8ccb9914e4,32,36),(0x982e38434233a32806b094f3c4a8d4,32,46),(0x8a1772a3f83f751a44ed0caeac834dc,33,36),(0x111e3fbc6621f5033ee8339e90af41c,33,57),(0xbd2bfbd98cb99cba5378de57000e2,34,40),(0x28f7a312a8cee830abb79581db5096c,34,45),(0xe8827782f4c4ab247e7dafc5f81f74e,35,46),(0x10bc37182482cfe8235472e87e61617a,35,57),(0x1b16b8b60cd988ba5e6a3e0889c9e5c,36,46),(0x17aa92ecc0c599870bd2444d34be050a,36,48),(0x2d22f2254f871b3ff2f918f4c7ca738,36,55),(0x18fe52616d8852861a31d9faeebae070,36,57),(0x1a236b53d4758a534f88a56838d2e8,40,53),(0x847a5a70e3fcc11a07f98851dd176,41,53),(0x1ef8fd0d8a84157d0eca4e6e28a2ac7,43,53),(0xf69b377b7e70fe78d5015ff0a8eb98,43,54),(0x20548d13173def338e601b9176d81d2,43,56),(0x1980d84b9277ae6673b885d1c937f4e,45,46),(0xb0aca9a3a3cd98427f5f267d830cab,45,57),(0xcf0c5f27d430b82b693bfbc9d4a39f,46,52),(0x27931435e965259912900c3adbc3bfa,46,57),(0xfee0062682aa08d0013b8ff3f3d7689,50,54),(0x48c5e9a1cf24788d0c5d5a0dafc3988,50,57),(0x6a7463f9e83d27deb847d781004f143,52,52),(0x38c67167fa49170f76cc8e589e8150a,53,54),(0x1b9870634280b23fbdfea2a9e4bc5c3,54,56),(0x1d11cf206edb9832219e137b79ab8f1,55,57),(0x37d95dfdf4e1df807e82c76f1c5c754,56,56),(0x56c5be5b8160f8298a68d5f7351dfd,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2106212c8ac62200a55107902922c,![7,-7,-17,39,13,-12,-1,9,-3,-5,15,-1,40]),(0x27ee0b8484c38eb2a48caf3f2b530,![4,30,-1,6,40,-31,-18,7,0,4,-18,23,-16]),(0x3d70ce50c886645b5214ec90e65e0,![1,-7,-40,-3,24,8,4,-12,10,26,-13,-22,13]),(0x4896a76cff279b3c4c80068e3dbb4,![3,10,5,-40,-4,-2,-1,2,-11,10,-3,-2,4]),(0x8a4b5ddcdb91cf526dc98ef01f8014,![0,2,2,0,-4,3,1,-2,-1,0,-2,-2,1]),(0x16ab4899e7a339e25c5c25c35a52c,![20,-18,-40,-31,8,18,15,-18,-4,28,-6,-5,21]),(0xf478adf25a98d84ad4912d54308c,![2,6,2,-40,-10,-7,7,10,15,-15,2,-7,-18])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 146
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t18593 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18593

namespace W113Vega13.C00.N18597
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18597
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18597.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,895,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,52273,0x1011021000011,[.raw 2 0x1d7dff5 19 0x12b0205370a3605340a220220021f06180a0f]⟩,⟨2,49330,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201350134012c06]⟩,⟨2,0x3311f,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,77602,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x27980,0x211011000011,[.raw 2 0x3d75ff5 8 0x136020904013402]⟩,⟨2,31637,0x1200100111100,[.raw 2 0x1fdf55f 8 0x134020136020904]⟩,⟨2,68073,0x100120111100,[.raw 2 0x37df55f 19 0x5370a3605340a220220021f06180a0f012b02]⟩,⟨2,0x2235b,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,34083,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,16379,0x101001010021,[.raw 2 0x377ddfd 10 0x13702012f0224020a06]⟩,⟨2,93068,0x1011010200111,[.raw 2 0x1d77fd5 12 0x134012e012b020a08013202]⟩,⟨2,5270,0x110101211000,[.raw 2 0x35ddd7f 12 0x132020a040134012e012b06]⟩,⟨2,32129,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13802013202]⟩,⟨2,27780,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18597.length) := [(12586,0,0),(26540,0,1),(26755,0,2),(26230,0,3),(25260,0,4),(26487,0,5),(27051,0,6),(25616,0,7),(26529,0,8),(26456,0,9),(0x109e8d,0,10),(25735,0,11),(26980,0,12),(13003,1,1),(25970,1,2),(25867,1,3),(26677,1,4),(25889,1,5),(25746,1,6),(26543,1,7),(26286,1,8),(26149,1,9),(26417,1,10),(26347,1,11),(25921,1,12),(12972,2,2),(26084,2,3),(26936,2,4),(25821,2,5),(25276,2,6),(26793,2,7),(25959,2,8),(25862,2,9),(26513,2,10),(26742,2,11),(25752,2,12),(12517,3,3),(26868,3,4),(25589,3,5),(25597,3,6),(26797,3,7),(27125,3,8),(26374,3,9),(26394,3,10),(26189,3,11),(25770,3,12),(12100,4,4),(27512,4,5),(28005,4,6),(24801,4,7),(25910,4,8),(26460,4,9),(25844,4,10),(25471,4,11),(26094,4,12),(12577,5,5),(24907,5,6),(27220,5,7),(26653,5,8),(26076,5,9),(26292,5,10),(26667,5,11),(26602,5,12),(12450,6,6),(27277,6,7),(26583,6,8),(26014,6,9),(26403,6,10),(26586,6,11),(26574,6,12),(12647,7,7),(25792,7,8),(26343,7,9),(25992,7,10),(25755,7,11),(26009,7,12),(12688,8,8),(26013,8,9),(26140,8,10),(26121,8,11),(26195,8,12),(13075,9,9),(26205,9,10),(26241,9,11),(26448,9,12),(12944,10,10),(26026,10,11),(26722,10,12),(0x4e85f,10,36),(0x27d13,10,46),(0x10dd79,10,57),(13080,11,11),(25845,11,12),(12280,12,12),(0xc8ba8,12,22),(0x603ca,12,24),(0x26825,12,55),(1640,14,22),(0x46d3d,14,34),(0x2f232,14,36),(11222,14,47),(9402,14,53),(0x385d9,18,24),(8467,18,34),(0x22e1d,18,55),(10866,22,22),(79326,22,24),(0x301a7,22,35),(36870,22,46),(0x19f1b,22,47),(54616,22,52),(0x140519,22,54),(0x191e6,24,29),(0x21b071,24,34),(0x200780,24,36),(628,24,39),(0x73cb4,24,43),(0xdbaf0,24,53),(0x363d8,24,54),(0x995b3,24,55),(0x208d1,26,56),(0x8f9f0,29,36),(0x1f474,29,43),(0x102d8d,29,54),(0x9013c,29,55),(0x11b380,32,36),(47151,32,46),(0xd3152,33,36),(0x2402e,33,43),(64871,33,56),(0xd19a4,34,57),(0x48c78,35,46),(0x138941,35,53),(0x2135a,35,56),(0x3e077,35,57),(409,36,40),(0x127a25,36,48),(0xd6f19,36,52),(0x328372,36,56),(10895,39,46),(32290,40,55),(0xd3244,43,43),(0xc8595,43,46),(37749,43,53),(92584,44,53),(0x2d417,46,47),(0x551d9,46,49),(58219,46,53),(0x63d64,47,56),(0xdd96e,47,57),(0x84eb8,48,57),(0x36a06,52,52),(0x3b75e,52,57),(0x6c8a4,53,54),(0x7afc6,53,56),(0x68b7d,54,56),(0x3b859,55,55),(0x9b70a,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(12,![23,-7,-20,5,40,-25,-34,24,-8,-11,4,17,15]),(17586,![2,1,3,4,0,-1,2,-1,-2,-3,0,-1,2]),(83,![27,-6,-14,4,0,12,5,-5,-15,-2,15,0,-40]),(847,![19,-5,-40,7,11,-5,32,-7,12,19,-1,-40,26]),(1501,![8,-12,-8,-40,29,-24,-24,23,29,4,11,6,-18]),(52491,![1,-1,-1,3,1,-2,-1,4,-3,-3,-1,4,3]),(0x20ab4,![4,0,-1,1,0,1,0,-1,1,-3,2,-1,0]),(73470,![2,1,0,-3,3,-1,1,-4,-1,0,-3,2,4])]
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
theorem conclusion : AffineWireTree.Solves t18597 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18597

namespace W113Vega13.C00.N18599
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18599
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18599.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x79cd270c79e,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x60ba0af2e6,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x341962774f0,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0x4a5ed3d9718,0x211011000011,[.raw 2 0x3d75ff5 32 0x643932384b3719363235322e042801270a1d0a1c141b0a160a0e02931b013402]⟩,⟨2,0x2493a0164be,0x1200100111100,[.raw 2 0x1fdf55f 32 0x13402643932384b3719363235322e042801270a1d0a1c141b0a160a0e02931b]⟩,⟨2,0x2becc93ed22,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12e020c020a06013202]⟩,⟨2,0x137d4e1b7a8,0x100120111100,[.raw 2 0x37df55f 19 0x5390a360a34052e0221021c06180a0f012b02]⟩,⟨2,0x530a7982ca0,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x12ac528fbd4,0x100101211000,[.raw 2 0x37ddd7f 10 0x13202012e020c020a06]⟩,⟨2,0x799e37a122,0x101001010021,[.raw 2 0x377ddfd 19 0x13702053914240220021a021604140a0c0f0f]⟩,⟨2,0x32d1e4d9c6a,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x9b86968774,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩,⟨2,0x322b37fe94,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13802013202]⟩,⟨2,0x9b8d7602fc,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18599.length) := [(0x162c2d2745c4,0,13),(0x3495998b9008,0,22),(0x798d2def3b0,0,24),(0x59648356fe14,0,48),(0x6c77db05144,2,2),(0xa67515289c,2,14),(0x83229b43713c,2,36),(0x138f92aa9e18,2,43),(0x16446d4550c,3,54),(0xe24e0ac3649c,4,36),(0x3ce47c4636e,4,56),(0x4e6f204571c,10,36),(0xc1260fd1898,12,24),(0xcd4eb0ccd4,12,36),(0x130834e1240,13,55),(0xbf44e3791c,14,22),(0x2bcbc03f40c,14,32),(0x3d97363ae2,14,43),(0x954ee4ca08a,14,52),(0x335ed679c80,18,22),(0x625a006fcf4,18,34),(0x74bca71f3dc,18,35),(0x751b77267f2,18,57),(0x9b915e70392,20,46),(0x3517590922c,20,57),(0x20e3d53771a,22,53),(0xc4dd5c0c3b0,22,54),(0x39642ef3d38,22,55),(0x4b5033c6984,23,52),(0x5b4c40def30,24,24),(0x3b1edd49c118,24,34),(0x188b30428ce4,24,36),(0x165f6cc5f8,24,40),(0x1616ed769912,24,43),(0x3836afaccd8,24,51),(0x1080fdfc3f44,24,53),(0x14aca80a1fb8,24,54),(0x1e5347264900,24,55),(0x202a60ca3a46,24,58),(0x9c533e5c3d6,26,56),(0xa88e4c14cc0,29,36),(0x8cc63d6dca,29,55),(0x10c55e509ab8,29,57),(0x604b57ae2f6,31,57),(0x76fb228bb8,33,33),(0x15c5137ac1bc,33,36),(0x9af6ff4f344,33,43),(0x36029f64f74e,34,58),(0x5cf432fd27c,35,53),(0x1306e2c4ad78,36,52),(0x172b6ad94e94,36,56),(0xcc3ecad0c2a0,36,58),(0x12fcaef74b4,40,53),(0x12a50fe91b7,40,55),(0x30d2edbbee,40,58),(0x2a2cc4bddf83,43,43),(0x8e4c28a1bc3,43,44),(0xc6a33c25b29,43,46),(0x220c9c923c66,43,55),(0x26cabfc8dd71,43,56),(0x15c53e409ca,43,58),(0x3f556c3d5cb,46,47),(0x9f56ab34f52,46,49),(0x11a306554d2a,46,57),(0x1a14e4babdb0,49,49),(0x1b732d2c1166,51,52),(0xf939e5dd72,51,58),(0x1db3c621ad5d,52,52),(0x446122c76f6,52,55),(0x105fcc9cc5fc,53,54),(0x11b044a60ed6,53,57),(0x3b8a742509b0,55,55),(0x443d2017ba78,55,58),(0x2024c54c01a8,56,57),(0x206fe595fa09,57,58),(0x25abf113363a,58,58)]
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
theorem conclusion : AffineWireTree.Solves t18599 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18599

namespace W113Vega13.C00.N18600
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18600
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18600.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xc2ba2e6824,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12e020c020a06013202]⟩,⟨2,0x14f1d73bfe6,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x877616ee48,0x1011012000011,[.raw 2 0x1d77ff5 19 0x12b02053a0537052c0420021f021802120f0f]⟩,⟨2,0x720547692,0x11011002011,[.raw 2 0x3d75ff5 6 0x13502013402]⟩,⟨2,0xa2280d36f0,0x211011000011,[.raw 2 0x3d75ff5 32 0x643932384b3719363235322e042801270a1d0a1c141b0a160a0e02931b013402]⟩,⟨2,0x15232977404,0x1200100111100,[.raw 2 0x1fdf55f 32 0x13402643932384b3719363235322e042801270a1d0a1c141b0a160a0e02931b]⟩,⟨2,0x74ba4c967c,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0xa08c15d54c,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13802013202]⟩,⟨2,0x27baa922844,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x180330f346c,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x2f3232a444,0x100101211000,[.raw 2 0x37ddd7f 10 0x13202012e020c020a06]⟩,⟨2,0xd192676720,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x17a5d988bc,0x100120111100,[.raw 2 0x37df55f 19 0x5390a360a34052e0221021c06180a0f012b02]⟩,⟨2,0x17d5f54184,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x16aeadb8f0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x3334cd70f8,0x101101010021,[.raw 2 0x375ddfd 21 0x53a0a370a24041d021b021802120f0f013a020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18600.length) := [(0xf49cababe40,0,13),(0x94cf99724b8,0,15),(0x23df56a1960,0,20),(0x59ca8774170,0,22),(0x1e382f23818,0,33),(0xb35cb127ee0,0,48),(0x56f41cb63ac,0,49),(0x10ef9cc183a,0,52),(0x3da4e93cde00,2,36),(0x7222cfac6d4,2,43),(0x159c44e6bf4,4,56),(0x530d81d1d580,10,36),(0x1aa9b462b60,12,24),(0x11e1802d774c,12,43),(0x168ac6e8a88,14,22),(0x4a67ccb925c,14,58),(0xb2f82266d0,15,56),(0x146e2150d50,18,22),(0x1a8a34cc7f0,18,24),(0x11a205ab1a4,18,52),(0x4a67ccb925c,18,55),(0x6c5b480720,22,22),(0x3e93d32e40,22,35),(0x1f49fcb8e0,22,40),(0x1e50eff8cd8,22,46),(0x25dd594b44,22,55),(0x5a9ca20c820,22,58),(0x20c9b894a08,24,24),(0x42a36e71df8,24,29),(0xcc66646ae40,24,34),(0xda64a85f590,24,36),(0x1b0caf66c0,24,40),(0x5fab2556b3c,24,43),(0x7184c85dd2c,24,55),(0x2f6a981b1d4,24,56),(0x5f5730c4a68,24,57),(0x326d66bdf0,24,58),(0x17cc64e5f18,26,43),(0x1cba1cfee20,29,29),(0x78758549f20,29,36),(0x38a17ea5e6c,29,43),(0x38fcc795c48,29,44),(0xa6eefe40544,29,54),(0x4a67ccb925c,29,55),(0x19932513c3c,29,56),(0x1169e34627c,29,57),(0x8385c8b9b28,32,36),(0x1bd2db977b0,32,53),(0x13b52bcc0d0,33,36),(0x2671af5da24,33,43),(0x3144ed7e208,35,53),(0x88ca20c0d0,36,43),(0x8835c3eee86,36,52),(0x135c85fde4,40,53),(0x81073902ab4,43,43),(0xdd5e0c2a2e,43,46),(0xd73c563f5ba,43,55),(0x3e02d8f8b42,45,56),(0x63cfb65767c,46,53),(0x1bf6c560108,46,56),(0x29b1a609aac,51,52),(0x351bd211120,52,52),(0x136b291b1aaf,52,55),(0xc06abbf6ce3,52,58),(0x340158811f4,53,53),(0x353022cdf0,53,54),(0xa11bbff40ca,53,57),(0x180e6c13686,56,56),(0xd84a8f5e3aa,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xa5879d7ad8,![4,0,-2,1,3,-4,-4,3,3,-2,0,0,1]),(0x37544eb458,![1,-1,-4,-1,1,2,0,-2,1,2,-1,0,0])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 67
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t18600 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18600

namespace W113Vega13.C00.N18602
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18602
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18602.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x12f1aca199ddb3a,0x100102111100,[.raw 2 0x37df55f 21 0xa390a32052f0a2c0420021e021a02112311012b02]⟩,⟨2,0x5b2a72e6c47460,0x100120111100,[.raw 2 0x37df55f 19 0x5370a3605340a220220021f06180a0f012b02]⟩,⟨2,0x3a1f9c9c560652a,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x4091f9d5bd5f28a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x134020136020904]⟩,⟨2,0x5974ccc4f17dc52,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x57a185d635476be,0x211011000011,[.raw 2 0x3d75ff5 8 0x136020904013402]⟩,⟨2,0x5891e06673ced8e,0x101001010021,[.raw 2 0x377ddfd 10 0x13702012f0224020a06]⟩,⟨2,0x20470d155ca040c,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x6d961cce7fc5800,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x23b3a97ba6a0530,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013202]⟩,⟨2,0x2fbe0b4083697f0,0x1011010101120,[.raw 2 0x1d7775f 10 0x12f020a040137022404]⟩,⟨2,0x472fbb2c3a31432,0x100101211000,[.raw 2 0x37ddd7f 10 0x13202012b0222020206]⟩,⟨2,0x430ea0b026d82b6,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x1cf75c42969d514,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18602.length) := [(0x41ac0b5eb16df944,0,43),(0x18853e41b164e2f8,0,55),(0x16aaa0ab36085d66,1,57),(0xc9c6faa356fdcf34,2,36),(0x46a9c76ff4b15b4,4,14),(0xd0e87368b4384718,10,36),(0x226a0a0679238c76,10,54),(0x1b326baebf7d150a,12,43),(0x72a286030f1454bc,12,52),(0x5dd7781cd7a5586,13,57),(0x119ec9de82093dc,14,26),(0x31cd84ae9cba178c,14,36),(0x2f55bb86e06057a,14,46),(0x49708a291b9006e,14,47),(0xe6fe56ed129a3da,14,55),(0x743b3efb6122542,14,56),(0x1341af3300d896fe,15,57),(0x7150a0aa3da034e,16,57),(0x545013498631b46,18,24),(0x2d00446dad424b4,18,33),(0x6f4e8ca56a09060,18,48),(0xc06cee703143be4,18,52),(0x9d1b5d06c2923b8,18,55),(0x1a233512fe8fcf2c,18,56),(0x15d9e23d415d02a,19,24),(0x9782268975e0850,20,24),(0xe3c4587caabb4,20,39),(0x2ed2dc886bd8b8,20,42),(0xc28e9788a317934,20,52),(0x20b85f9a098bbff6,20,54),(0x180afbe33745d38,20,57),(0x362d9cff5604690,21,34),(0x12ca1ce46a58ec18,22,22),(0x5ccb7c34c98b9be,22,24),(0x75aa7f01669950,22,36),(0x630d027141eb70,22,39),(0x343a25e8d612b8,22,40),(0x6e5de54f9e4404,22,42),(0x1b415589c813260e,22,52),(0x2bfd93f0e6ff7ece,22,54),(0xdc94d4c595663d6,22,56),(0x123d44ac20247524,24,29),(0x45296375cec8a292,24,34),(0x92b0771fea97940,24,36),(0x561d21aa8e1b0d,24,40),(0x261a2f629475d9bd,24,43),(0xed082c081d33f94,24,46),(0x142df322dee7b4b4,24,53),(0xabf9831473e071c,24,54),(0x139d4e4c62910f48,24,56),(0x7cf88640984b634,29,29),(0x15aa50cf7ff1a644,29,34),(0x17668d8f1d95088c,29,36),(0x2c40dda6d5ca8de,29,46),(0x222349f3d52cd992,29,54),(0x70da7f5fecc7ada,29,55),(0xe20e8e626168cfc,32,36),(0x7c6414cb905c0e8,33,34),(0x1839e17061bed7a,33,57),(0xfb2640ff2240e0,34,46),(0x2ce1a2c1f56e05d8,34,56),(0x4379730baaa10,36,42),(0x1f496030907249f6,36,52),(0xcdbcf37c905885,40,54),(0x1904fc826cd19d,42,52),(0x22a784f788b08834,43,43),(0x145d6fb5dd0d97c8,43,46),(0x40be04c3bb6ac769,43,48),(0x619795e33f4d7ae,43,55),(0x19f955f391714f06,47,52),(0x1ed0aa594e8e5b4d,53,54),(0x14bdedf18363b854,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x36e853d66d4b9f4,![1,1,-3,0,2,0,0,-3,4,0,1,-3,0]),(0x7547a7483934d24,![3,-1,-2,-1,4,-1,-2,2,-1,0,-1,2,1]),(0x4d68c0796df9b34,![0,0,2,-1,0,-2,0,2,2,-4,0,2,-4])]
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
theorem conclusion : AffineWireTree.Solves t18602 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18602

namespace W113Vega13.C00.N18604
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18604
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18604.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1241acac52176a7dd720,0x1200100111100,[.raw 2 0x1fdf55f 8 0x134020136020904]⟩,⟨2,0xfd2d6a6721343e8dca8,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x147784eb29f43159ab1e,0x1011012000011,[.raw 2 0x1d77ff5 29 0x12b020a3805370a340a32052e0a2d052c0620041f021a021806112d19]⟩,⟨2,0x223f2bc5b2a2d4260d96,0x211011000011,[.raw 2 0x3d75ff5 8 0x136020904013402]⟩,⟨2,0x1112034a83c2a0cd09ea,0x1011021000011,[.raw 2 0x1d7dff5 19 0x12b0205370a3605340a220220021f06180a0f]⟩,⟨2,0x4331229dbc2e6627e842,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x572c51a2c035b58b1640,0x101001010021,[.raw 2 0x377ddfd 25 0x1370205390538052d0a24022102180216021402100a0c0f15]⟩,⟨2,0x8fbc80ee652cf41f8dc,0x100101211001,[.raw 2 0x37ddd7d 31 0x53a1e3805371e361e34192e012808210220021f0a120a003c190139020204]⟩,⟨2,0x1b0c3af5e76faa097e56,0x100102111100,[.raw 2 0x37df55f 29 0xa3805370a340a32052e0a2d052c0620041f021a021806112d19012b02]⟩,⟨2,0x32139ce322fdf1052c24,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0x232e4bc489ee7f90dd06,0x1011010200110,[.raw 2 0x1d77fd7 31 0x139020204053a1e3805371e361e34192e012808210220021f0a120a003c19]⟩,⟨2,0xf24dd5878df7ddcfb56,0x100101211000,[.raw 2 0x37ddd7f 10 0x1320201390202020006]⟩,⟨2,0x620bc125acb15e82e18,0x1001010200111,[.raw 2 0x1f77fd5 27 0x12e020c0405391938053605350a34143001280c20021d08103715]⟩,⟨2,0x5ae984248e689b6805a4,0x1001120111000,[.raw 2 0x1f5f57f 33 0x3c3a3c3923380a370182362d355f340f3301280127181d5a18280c01b41b012d02]⟩,⟨2,0x315d865365073122f1e,0x1001100111102,[.raw 2 0x1f5f55f 8 0x13a020204013602]⟩,⟨2,0x23685b6c4c41c7cbaba8,0x110101211000,[.raw 2 0x35ddd7f 27 0x5391938053605350a34143001280c20021d08103715012e020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18604.length) := [(0x2176a9d7a805d23ebd6,2,39),(0x49b0b6173f30b4d8676,10,42),(0x3486a92bd3fe9670faa0,13,14),(0x91e9271381ee5052d0c,13,33),(0x134b5e7afc4bc34d0d8a,13,52),(0xa5da9b8dd4a7f1280e16,13,55),(0xc5bba31a6f6a4868f54,14,14),(0x181c9ddb61676fba44c0,14,21),(0x25d997f29e87748d0ee0,14,25),(0x2144e04b8c1580561c3e,14,43),(0x1618f4a1d6a997a9ae48,14,57),(0x208de5fde2277efd3b84,15,31),(0x1ba105a086b7fadb510,15,40),(0x42c7e4bd300cbe31b7ba,15,52),(0x8dd52085d4e1f41239fa,15,54),(0x103ebab33c16a394ff720,15,58),(0x24c39db41cacb0d600e8,16,22),(0x65a4c675ce517bb7ff20,17,52),(0x306671314644aa8bb780,17,56),(0x37bc2619b0e6855a70d0,18,33),(0x524e2d666eca9849c0ea,18,52),(0x570e294b407d66fc8cbe,18,55),(0x4a9ab3db66ca5e85260,19,33),(0x38b46f1786ac27b0a734,20,36),(0x6f76cfcad4a1ea14f78,20,43),(0xa42e96a3b9d8a9cee34,20,46),(0x12922bb762c065cf79d8,21,43),(0x2b5038de5b0f80dc8fe8,22,31),(0x2e4e324c61c4351cf66,22,42),(0x43df93c383a869823f10,22,46),(0x68548da468ec1300756,22,47),(0x4a478c1edcbda3138b32,22,54),(0x3370d00a532e30a032a2,22,56),(0x2d6d9adf04e4132febb0,24,24),(0x3e9260fafe038cd6594c,24,25),(0xb80fd41edfa32afb4cb8,24,29),(0xa353e23319d4b77632a,24,40),(0x2f451c504a2f7373766,24,41),(0x789de127126064700238,25,55),(0xf43014b86634a2aff06c,25,58),(0xec2c624cd9f8354a1e4,26,52),(0x2ed1e79d470a557eb784,26,55),(0x2c857712667f2e03f3a0,26,58),(0x53364c1a03a27935ebc,27,46),(0x4435ffff32220a5ad0fc,27,54),(0x61fe5ab58c50cd8a9e2,28,46),(0xb64b526dea346a4751d0,28,56),(0x78f65533069a11c5cafc,29,29),(0xf64d57195429b2389818,29,36),(0x100b3a473289ffde258,29,40),(0x2b8ddd24a8c4a4cd0f42,29,44),(0x1bf96d20af885d06e6a8,29,45),(0xc9a219ea403bd5832d24,29,54),(0xfad2a4d26c2e96189978,29,56),(0x207c3ab8866c1056a4b8,31,33),(0x40668515ffd396d04610,31,57),(0x17a539a1bc80106659d8,32,32),(0x2cf1aef22c34ca28da8a,32,44),(0x2cd534dc6c37fcbd20a,32,58),(0x2a347d945b2ef9ff31c,33,40),(0xc8f0d8e00e018c57f490,33,52),(0xbb6b05ea14917fcf28bc,33,54),(0x13a16f43de816c2c1134,36,38),(0xed832765cba5c2810c4,36,39),(0xd13c2b5dc1baf17abcf,38,54),(0x3ddea5f56ed299fffa9,38,56),(0x53c2e052624304334f8,39,45),(0x3697413a9a443ad5ad1,39,56),(0x9eab842590bcd92b5d7,39,57),(0xab634ce2efbf1429372,40,48),(0x1f4e07a8be5b28cf3875,40,54),(0x6c58c7ccc870b884292,40,55),(0xafc476a7677e742958f,40,58),(0xcafa6f9ab36b5967465,42,56),(0xce3b408946b6028d37e,46,53),(0x1d7efff2b753b0771493,47,47)]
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
theorem conclusion : AffineWireTree.Solves t18604 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18604

namespace W113Vega13.C00.N18606
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18606
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18606.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x27b1ac24a3cab8661572,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xa003551312e2db4cf54,0x1011010200110,[.raw 2 0x1d77fd7 27 0x139020204053b2338233623341e2e01280a21021c0a120a004115]⟩,⟨2,0x13a9ea0be4037b2ade40,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x98ea913ca724f8cf7ae,0x1200100111100,[.raw 2 0x1fdf55f 8 0x134020136020904]⟩,⟨2,0x47e923333f4936dec6a,0x1001010200111,[.raw 2 0x1f77fd5 27 0x12e020c040539193805360534143001280c20021d08100a033715]⟩,⟨2,0x1cb69014b9391075a948,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0xdb04da67e5184253612,0x1011012000011,[.raw 2 0x1d77ff5 29 0x12b020a3805370a340a32052e0a2d052c0620041f021a021806112d19]⟩,⟨2,0xe747bdabb25c9577e4c,0x100102111100,[.raw 2 0x37df55f 29 0xa3805370a340a32052e0a2d052c0620041f021a021806112d19012b02]⟩,⟨2,0x2dd87ce27d849bc966a4,0x101001010021,[.raw 2 0x377ddfd 31 0x13702143a0a391938052b5a240621061a0c16021514140810060f280c641b]⟩,⟨2,0xd9d88c0c55a6dd225ae,0x11011002011,[.raw 2 0x3d75ff5 6 0x13502013402]⟩,⟨2,0xf2619e6a7a01d380366,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013202]⟩,⟨2,0x1736f7c223c6921b879c,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0x1e9e33aba0a0d1a926e,0x100101211001,[.raw 2 0x37ddd7d 27 0x53b2338233623341e2e01280a21021c0a120a0041150139020204]⟩,⟨2,0x35f4ae7d0185f60c4bf2,0x1001120111000,[.raw 2 0x1f5f57f 27 0x193b19390f38193605330a241e22041d1818020f14033717012d02]⟩,⟨2,0x88c8ba58f542df2f4,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x16ccd187f6c330946732,0x110101211000,[.raw 2 0x35ddd7f 27 0x539193805360534143001280c20021d08100a033715012e020c04]⟩,⟨2,0xbe597f727863f607e9a,0x100101211000,[.raw 2 0x37ddd7f 10 0x13202012b0222020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18606.length) := [(0xd8bdbb1ce6069ce621a0,0,13),(0x1de244c571b3775842b4,0,25),(0x1308ba58aa8345224c90,0,26),(0x18e0508308b56c70a2,0,40),(0x9137721758fc5d5f9f6,2,42),(0x4bba33bff58f7ee569e,10,42),(0x13a3945403703351b1a2,13,59),(0x1cfc25e8b18d06cb4726,14,56),(0xfa7a63676a3ce5d9a04,14,57),(0x819df9bec8f766266a34,15,54),(0xab4c6524c2f732d48550,15,59),(0x2d2cb1baa5ef16d51a80,17,52),(0x2e2e76bdc9342673ab4a,17,56),(0x18489ac04c703e76d62e,18,56),(0x40c61ae20afe775be468,20,36),(0x3892107181999f976dd0,21,43),(0x8b494b6011eb973e94e,21,56),(0x41445b2d893e40f98164,22,22),(0x14f32fd6dece547e68e0,22,24),(0xa81097764ac464f7604,22,36),(0x405132e2d567f130fcc,22,42),(0x14b2f46b10b3ac150f9e,22,46),(0x15fc3007af14d062b79e,22,47),(0xd58ce7655feb982d6ff2,22,54),(0x462173f03bfeeb49b1fe,22,56),(0x17bf0b4c237fa0b13bf6,22,57),(0x9b56a07cd9f9c9e82a4,23,24),(0x35145bcb654c224e598c,24,25),(0xc82e832486078a8c468,24,26),(0x623bfd57e0ee873d45c4,24,29),(0xd2134e68fc45f5f4dec0,24,34),(0x52519dd573d425a5350,24,40),(0x12943b8337179ab7d7a4,24,46),(0x5636b2b86631bbd3fff4,24,56),(0x5396f83f639ad6190d42,24,57),(0x118f23f21c2dccb23de8,25,55),(0x566635aaaf6c86d612a,25,59),(0x42d34f394c2e190be654,26,34),(0x4ecbeb0f8fe278fbe226,26,52),(0x6a9f6732c03e4b6c0dd4,26,59),(0x282643f94404c304337c,28,52),(0x597c9619c689506538aa,28,54),(0x976dded8a0642c7333d4,28,56),(0x386e96c32459860b09c8,29,29),(0x5882214f6c12aba25f24,29,34),(0xd651d7b1ad8f7f8cb004,29,36),(0x4a3be5ed9c0005494d0,29,40),(0x3030adae7581e60a984a,29,44),(0x4a530a00ce491b1d64a8,29,54),(0x3c226f192b75bcd04b04,29,56),(0xd3200c6fb554fab5594,29,57),(0x95b30c5029945081c64,31,31),(0x1813299933aa6a35f8a0,31,52),(0x7135bf050b54e40eb28,31,58),(0x4abdd6ab25f5348ad20,32,32),(0xe5d10e751b24b47eeb2,32,54),(0x3e785ef5df85238ebadc,33,34),(0x90027e597f0a37061c,33,40),(0x11f231d8e39d06a22,33,42),(0x339e35dd6f00c527bb8,36,38),(0xa8fee93aae782d301568,36,53),(0x1f4589008ede996eb28,38,52),(0x4e3b39334c5a0c96921,38,54),(0x18a10fa5f08b3e21e07,39,52),(0x5e89c1db417c2b17890,39,58),(0x28e9647d0fdab16a3c6,40,48),(0x4dd9ccb619803157be1,40,55),(0x6866d71d3572726ebd5,42,56),(0xfccc7e1b7e4901be5754,43,43),(0x2776096ae946420680ae6,43,55),(0x4c708a9d6b6423a5091,46,56),(0x2162985969ca8f731458,46,57),(0x1beebaa17c227fe04d8e,53,54),(0x24f6c7543bbce3e2aaaa,54,59),(0x185baacc7fc8b16f2594b,55,55)]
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
theorem conclusion : AffineWireTree.Solves t18606 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18606

namespace W113Vega13.C00.N18607
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18607
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18607.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2cad544a5fa4,0x1000120111100,[.raw 2 0x1fdf55f 23 0x53b05380a36053402210818140c0a000f110136020904]⟩,⟨2,0x7aeffc40e4fa,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x4ef031282620,0x1200100111100,[.raw 2 0x1fdf55f 8 0x134020136020904]⟩,⟨2,0x12900311a3e4,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0xd408ff78cba0,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x4488e4b26a3c,0x111021000011,[.raw 2 0x357dff5 23 0x136020904053b05380a36053402210818140c0a000f11]⟩,⟨2,0x2dc6018a4e56,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x10e21d9cb066,0x1102111001,[.raw 2 0x3f5f57d 12 0x1380209020006013a020c04]⟩,⟨2,0x2d82be0a007e,0x100101211000,[.raw 2 0x37ddd7f 23 0x13202053b0a22021d021802160215020e0a0c0a000f13]⟩,⟨2,0x4392643ea61e,0x100101211001,[.raw 2 0x37ddd7d 42 0x233805371e362334192e01280821021f021c0a12140041170a3b0539021d021802160211020e0a0c0f11]⟩,⟨2,0x49a9094b2b24,0x101101211001,[.raw 2 0x375dd7d 25 0x5370a32052e021f061c021b021a021806121e13013b020c04]⟩,⟨2,0xdeae76c35684,0x111001020011,[.raw 2 0x357dff5 21 0x13002053b05380a36053402210818140c0a000f11]⟩,⟨2,0x394cc52ee030,0x1111012000111,[.raw 2 0x1577fd5 22 0x22a0128012701261421141a3c0e0a0d01af11013802]⟩,⟨2,0x7942f165048,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0x5345ef00767c,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x18363d76c70a,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c040138020904]⟩,⟨2,0xc3e7b47e698,0x1111010200111,[.raw 2 0x1577fd5 17 0x1937012a0a220a160a0f020e1e0d013802]⟩,⟨2,0x17fbc000e18a,0x100102111000,[.raw 2 0x37df57f 8 0x13202012b020204]⟩,⟨2,0x5e450ff52006,0x1110012000110,[.raw 2 0x15f7fd7 12 0x13a020c0401380209020006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18607.length) := [(0x11a24557ad534,0,15),(0x5681ad733928,0,21),(0xa84686593844,0,24),(0x133cd9557631c,0,26),(0x91195aca720e,0,40),(0x1b6d53955278,2,27),(0x51f9fe94c3f08,2,36),(0xc847e98f350,3,40),(0x8e888a9609ab4,9,56),(0xc7f5f6652ad86,9,59),(0x2a15b5c134d1c,12,22),(0x7e9d4612f810,13,52),(0x14372ee8d59f8,14,14),(0x9fa0b121e9f30,14,36),(0xe26988488a08,14,52),(0x6620d85eafce,14,54),(0x2f3eafcbf8fe6,14,55),(0x3ae001a5133a,14,59),(0x184e65b952d2,15,52),(0x94168d77e128,16,52),(0x4c7ff2fcb71e,17,57),(0x480fa68aa4b8,18,32),(0xa03951b69808,18,48),(0x37cd146608f1e,18,55),(0x293c57724f298,18,56),(0x1355a24323fc,18,59),(0x158a8133f75ae,20,56),(0x3c2d60433dec,22,22),(0x3af531dc464,22,42),(0xb990cfc3f8e2,22,43),(0x232c1d7bb3a0a,22,47),(0x95e84e4ab948,22,55),(0xf921cba48ee,22,56),(0xa7d2102d9760,24,24),(0x3a5be9251570,24,25),(0x77f8ec771d784,24,36),(0xc8c68e27830,24,40),(0x4a37d7b444b5c,24,43),(0x8cfd00838bc,24,46),(0x367aacd3ec1ae,24,55),(0x4d7c088ea78c,26,29),(0x152350984d69a,26,52),(0xea3ba972d588,27,56),(0xe7e56b772f40,29,29),(0x3d3f3e14fb6c,29,33),(0x3aade0d3ba06c,29,36),(0x58c1974e1752,29,43),(0x206f410a15074,29,55),(0x6f0267894a26,29,56),(0x1aeaf282239ea,29,59),(0x114d22b0a508,31,32),(0x2ea39a89167b0,32,36),(0x172e3de0b2f30,33,36),(0x28e910ba282e4,33,52),(0x2bc4791aa7d54,33,54),(0xb3ea99f89b0,39,52),(0x25920a1f0683,40,52),(0x3a0783880841f,43,43),(0x86178281a6373,43,48),(0x22b42c24980d1,43,55),(0xc7028e461222,48,53),(0x3ce5f6d1c4302,51,52),(0x6473b8f5e89b9,53,54),(0x1089a4747e8da,53,55),(0xff521cecb783,56,57)]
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
theorem conclusion : AffineWireTree.Solves t18607 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18607

namespace W113Vega13.C00.N18609
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18609
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18609.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3f2c650f55c1f1242,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x927487d3eafe8aae6,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x239d636605736b7ba,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201380131012c06]⟩,⟨2,0x1b0499825364f48c,0x211011000011,[.raw 2 0x3d75ff5 8 0x136020904013402]⟩,⟨2,0x1272f8f3433d08662,0x1011021000011,[.raw 2 0x1d7dff5 25 0x12b023c380a3605342332052e1e2c0129021d1c18020f4615]⟩,⟨2,0x21b3de0a21408b104,0x100102111100,[.raw 2 0x37df55f 10 0x1380131012c06012b02]⟩,⟨2,0x1013b545a0a2c7d6e,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x281a6d1fc096c15a4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x134020136020904]⟩,⟨2,0x140af133d389bd956,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x48834be772b1324b0,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xccff7a748b92dd0a,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0x19316589dc29deffa,0x11011002011,[.raw 2 0x3d75ff5 6 0x13502013402]⟩,⟨2,0xdc8ea0af34fe43e2,0x110021000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x6f95c812ed29e296,0x110020001111,[.raw 2 0x35fff55 21 0x138020f3605340a310a2c0f2b0a22021d08180f11]⟩,⟨2,0x129b073a41aa1712c,0x100101211000,[.raw 2 0x37ddd7f 12 0x132020134012e012b020a08]⟩,⟨2,0x1ace291f59fd9366e,0x110101211000,[.raw 2 0x35ddd7f 12 0x132020a040134012e012b06]⟩,⟨2,0x135737e605d36b9da,0x110010002111,[.raw 2 0x35f7fd5 6 0x13802013102]⟩,⟨2,0x19c02ce6e3a051cc,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18609.length) := [(0x3baa00baf151b3018,0,13),(0x36848a79f4c03c4dc,0,15),(0x4953676d974a3df60,0,26),(0x39412e57c4787b1dac,0,35),(0x1468b991510787d1cc,0,47),(0x14d791773e5c476cf8,0,48),(0x3bc99f7749d2473d2,2,50),(0x163838950f7e04c50,10,18),(0x15bf21bd717ff09ac,14,34),(0x252bfed33866970740,14,36),(0x5a927934f25d141dc,14,47),(0x50d2ca09647fb1b90,14,53),(0x14c7b18c237cd70c8,14,54),(0x26787da1721d9d928,18,24),(0x5302cecb9f65e2708,18,34),(0x89b447deb79806388,18,35),(0x1895ae7c8d678e44,18,47),(0x860e205fb11bb37b4,18,48),(0x243af18cc32d74e5a,18,52),(0x49ec70a08290a0b66,19,24),(0x1ab46e5d2c426cd730,22,36),(0x42c41224d04da3038,22,46),(0xcb279ac4f1b459558,22,47),(0x173e6847037b4ca260,22,54),(0x3b6793f9629bf9442,22,56),(0xc636b8f8f0e5b374,24,25),(0x1a9d8005ae14207a6,24,29),(0x51f9b8314927f5841c,24,34),(0x1e0c2c78ed7931e954,24,36),(0x3a5ea27a71e241fff,24,46),(0x45e4533abe293b548,24,49),(0x3f90a62ed678a75cd,24,50),(0x10cbecb7ea67fb0e00,24,53),(0xf1ce1a381fbe2d4ce,24,54),(0x69f818fd0e8919ffe,25,43),(0x2bb50dd01f5e21124,25,56),(0x25492c187e155465a,26,55),(0x115a84a32baf5befa,28,55),(0x53c5eeccb5da2f144,29,29),(0x11fd5c93b71d9dcb18,29,36),(0xd1e96b7fd02830896,29,44),(0x53f93fb3671f5ba92,29,46),(0x2a0d3d96a3639872b0,29,54),(0x1ff173e2cad336bb30,32,36),(0x6ef804b8dba7b8194,32,53),(0x10832147521d70934,32,55),(0x4aa955cf9cf1d2044,33,36),(0x544f82fd739c4f0c2,33,46),(0x38c9112f1902939f6,33,50),(0x17ab02292d94f560d6,35,56),(0x217184e2a824d5c138,36,48),(0x16221c127325231f,40,43),(0xa621828cf6c570e7,40,53),(0x4014b0c0b1be3044f,43,43),(0x730f71f676be272b1,43,46),(0x210508ada8a20e801d,43,48),(0x79b05d8af4c17d2b7,46,52),(0x112543d796c4facb0,46,55),(0x4af5d93a93ff748,47,52),(0x5df013a791caa6e9f,50,52),(0x9d2ff5006f2c6040b,50,55),(0x91b31d6c2545480a6,50,56),(0x1645979b17233a951c,52,52),(0x25b8c6eab48c57347b,52,56),(0x61cada0c59f6d4c70,53,55),(0x2286ed33e0fc04e35c,54,56),(0x1053a9372f0de30df2,55,56),(0x8c12e45c3a9d60e75,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1ecc7b62ab5218918,![4,0,0,0,0,0,-1,1,2,-4,2,-3,4]),(0xa60a6975a09620,![13,-10,-18,40,5,10,-16,14,-3,11,-18,-14,-11]),(0x9a3b50ce8322c68a0,![1,0,-1,-1,3,-4,-1,1,3,0,0,1,1]),(0x34b0bacdd12f924b4,![1,1,-2,1,2,0,-1,-1,-3,4,-4,2,1])]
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
theorem conclusion : AffineWireTree.Solves t18609 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18609

namespace W113Vega13.C00.N18612
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18612
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18612.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xeaff0929016,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x18c57ca056c,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201350134012c06]⟩,⟨2,0x23dd7c2abda,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x19e3320f934,0x11011200011,[.raw 2 0x3d75ff5 32 0x53a01a538053701aa3601913501912e052914223820041d3c1602ac17013402]⟩,⟨2,0x2d43e6245ea,0x211011000011,[.raw 2 0x3d75ff5 8 0x136020904013402]⟩,⟨2,0x2025651080e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x134020136020904]⟩,⟨2,0x3dafbfc8aa4,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x20060fde70e,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x3d8e89c5c24,0x100102111100,[.raw 2 0x37df55f 10 0x1350134012c06012b02]⟩,⟨2,0x74f9bd6b9b4,0x110101020011,[.raw 2 0x35ddff5 10 0x130022404013a020c04]⟩,⟨2,0x34ed084e8a4,0x111021000011,[.raw 2 0x357dff5 12 0x136020904013a0224020c06]⟩,⟨2,0x7e1ac31ea2a,0x1001010121100,[.raw 2 0x1f7775f 10 0x13a020c040130022404]⟩,⟨2,0xe027540e34,0x1020110101100,[.raw 2 0x1fd775f 6 0x13702013002]⟩,⟨2,0x1331f1fee20,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13802013902]⟩,⟨2,0x39f9fd677a0,0x2110010001111,[.raw 2 0x35f7f55 6 0x13902013802]⟩,⟨2,0x523cfad491c,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1380201350134012d06]⟩,⟨2,0xb58aa04b1a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x1a58bfdbe3a,0x110012001111,[.raw 2 0x35f7f55 10 0x1350134012d06013802]⟩,⟨2,0x13a34f25858,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0x15551733b8e,0x111001020011,[.raw 2 0x357dff5 10 0x13002013a0224020c06]⟩,⟨2,0x44a357217b2,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18612.length) := [(0xc6c13c6680e0,0,43),(0x31f1e507f374,0,52),(0xb914b046e28,0,57),(0x2562cfd15108,2,47),(0x2fbd46c1ff24,2,54),(0x1c3a30fe28ca,9,54),(0x1aaa5d00a718,14,36),(0x25042341608,14,46),(0xc8af4b23988,14,47),(0x51949f52ed8,14,50),(0x42187837384,17,47),(0x48f81d9cda2,17,50),(0xec55e9a6ae6,17,54),(0x2158f86b5a18,18,34),(0x1aba6daacc0,18,48),(0x180f026b3630,18,52),(0x1b7166349a84,18,56),(0x2ce4494c770a,18,58),(0x24c573ddabdc,22,34),(0x3e2ecb417e44,22,36),(0x74f89b3bac0,22,46),(0x1902ba508392,22,47),(0x2b5f2e37e84,22,52),(0x2326fc2518ae,22,54),(0x234985794d88,22,56),(0x14aa5481ac80,24,24),(0x26442649044,24,25),(0x1d9fd009720,24,29),(0x3e965ba53ba8,24,34),(0x1028a8c480c0,24,36),(0x390bc8cfd70a,24,54),(0x9d3fc49708,24,56),(0xed94a278324,29,29),(0x622f970688c,29,34),(0x265a75cf3ed8,29,36),(0x2325c43c16,29,46),(0xa515b723c2c,29,52),(0x5f3b17a4a6d0,29,54),(0x2d684fb1bc8e,29,56),(0x72219aa8524,31,32),(0x7c88c29b42,31,58),(0x3c4a5b42e64,32,46),(0xa88a6eee380,32,53),(0x1df18d45f406,32,55),(0x16997ebe504a,33,52),(0x18714ba202e,33,55),(0x2390a7789230,36,55),(0x2121fbab89e6,36,58),(0x457df4fbbc,38,53),(0x45563677ac,40,43),(0x13f2d5ca101,40,53),(0x2eefc4263f3,40,57),(0x2cb155a026bf,43,43),(0xeff6a1ae771,43,51),(0x1d6477622da9,43,58),(0xbd0a6da45e4,46,55),(0x2c9ec5f95c46,46,58),(0x2445833592b9,48,57),(0x149cb7958c93,50,55),(0x795cc73ecc2,52,52),(0x49ea2f1756c,52,57),(0x1c393f9c4476,53,54),(0x1913ea7e2211,53,58),(0xc31678989cf,54,55),(0x43da8d324c76,56,56),(0x10fa6ca78f3d,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t18612 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18612

namespace W113Vega13.C00.N18613
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18613
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18613.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x141864e11b971b7e2e12be71c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x284a36277190f240f70bbe404,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x251ba31cee3021b410f2ca38,0x211011000011,[.raw 2 0x3d75ff5 8 0x136020904013402]⟩,⟨2,0x90b0684d29fb4d0a3ea228c0,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x5811031bd3112bb6aa29db54,0x1200100111100,[.raw 2 0x1fdf55f 8 0x134020136020904]⟩,⟨2,0x7ad6277c3813cca195c5db68,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201350134012c06]⟩,⟨2,0xc6629b4088f853e9a71ffd58,0x100102111100,[.raw 2 0x37df55f 10 0x1350134012c06012b02]⟩,⟨2,0x1394ee9b3e0c904a433f607b4,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x84ff2ce460dd73ce438eecb0,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x2e43cf8a0d638900efbf9428,0x2110010001111,[.raw 2 0x35f7f55 6 0x13902013802]⟩,⟨2,0x14a9afa69f973f6a9b30a90,0x100101211100,[.raw 2 0x37ddd5f 12 0x1350134012c06012b022204]⟩,⟨2,0xca7f19e775ab031b8c3353d4,0x110021000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x19af452d3337807b57e52188,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12e020c020a06013202]⟩,⟨2,0x195aecddfd6e00f9dc1dd4a8,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0x82d9adc7d02c7bab8b553c24,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18613.length) := [(0x171f9be8f1ca3c80a0f8efbcd0,0,4),(0x2f00f06691cd98b5bdda474b0,0,32),(0x12951b6101ebc10988eb1108,0,35),(0x2451c860af1a6da3ce8460f28,0,36),(0x503fa7670e8fa24714cc35cd0,0,47),(0x5e61fabdfe2c2270f24b58920,0,51),(0x213049fe1a70cf848851dc918,0,53),(0x3751093855494a75ac0a29110,0,55),(0x231acb3423c5766b29f5c9820,1,24),(0xe188dd7d5a27b228208a86548,2,36),(0x5ea195463db69718e39f4afbc,2,50),(0x6d07b0c8e2e7e73f6f7306b7c,2,54),(0xe91d523340d44ebae8ec57e88,3,52),(0x174e77ad903af3ed24d50ef34,9,46),(0x53a1dbbab8f74520d3e9724d4,10,53),(0x1e7a54ac2e3d1c8c7b79c6410,14,34),(0x50fb1c7ed7142b7730c6d5dd8,14,36),(0xa000233a5c687e5eb6fdc5cc,14,47),(0x211c0934f0f477aaf2748414,14,54),(0x7728a1b75be1f9ab5b08b984,15,53),(0x165e55b1d4c69e1295e40d330,17,34),(0x13eeefaaf03a8cb300343c848,18,34),(0x188a5c9be4cbca5d85b54c960,18,35),(0x8b7cc4926bfe5d9fb3b703e8,18,48),(0x2fc6d813756a0f9e90d4f14a8,22,35),(0x371abf3e631f03fa36c108abc,22,46),(0x52dd8145de8355d74bb52440,22,47),(0x2d40bcee1a0f496533be10558,22,52),(0x5ef241f504c213c5eeb5665b8,22,54),(0x1125525f9acd17cd0d22f1d24,22,56),(0x2c68a3dac91b830a226eb78c8,24,29),(0x14cd73638d470247495acf0088,24,34),(0x9ef3d45893b0b670f63420c50,24,36),(0x42eb0da7cdd089dd89eea46e4,24,48),(0x322b66edcdaecf41f04d3f20,24,49),(0x289459892d032fa80daf9e2b4,24,50),(0x2947b77776d906ce8b2b0f8b8,24,51),(0x52760df9f738f62ebae124074,24,53),(0x6d8f4b531f1171ef1d49aae4,24,56),(0x2f19a7acbad659ad6ce2f5558,24,58),(0x16076925d6e163a9c8fc83ed4,29,29),(0x7911ab3cce9855d0a27823d8,29,33),(0x3cfb914600265791661fbb6f8,29,36),(0x1743cf89c8d1ab125cc4cc8d0,29,44),(0xc59478eeb5f795ca88cbfd7e0,29,54),(0x787bbf8aaa4a94a96f7e488f0,32,36),(0x4a1d0200981524b1a4a6fa18,32,53),(0x98328ce38c4a0f0f6d57fe0c,32,54),(0x1d77234acf3cbd9f6f0ebd220,33,58),(0x1433ae1ed5878e45111085bb6c,35,53),(0x805e1c36304b3ec7f3d12ef18,36,55),(0x2d0494d9e95cea6184eeaa938,36,57),(0x4bfd8899474f4eff2a9439742,43,43),(0xab9803684feef6e3e38689e4e,46,52),(0x13a71c8a37db5d34903f8462c,47,57),(0x1f9ff717a7cf2971bae4b5606,48,50),(0x26c31a0bfd051600593fe63fa,48,54),(0x1d27b55d4bd95e93b0e93bb92,48,56),(0xe6678ce57972f119731ffb398,48,58),(0x5ed39221da2cdb91ff535d874,50,57),(0x63403088caea00e1a3c04274,51,55),(0xb310e28e45e947f7bb691c958,52,52),(0x330dd7329643e7881f9c89e36,53,55),(0x22051ccebbfba067f3b5fad90,53,57),(0x56b2c093fa5d30f09dc96a8e0,54,57),(0x3eccf61025f986fd692061ee7,55,55),(0x301bcd23efb46bae8c8113084,55,57),(0x5d9bbe3c7e6db6d4f4b71a555,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x41144371ed92cbe077dc21bc,![1,1,2,2,-2,4,3,-3,-2,-1,1,-3,1]),(0xf0487c9daed5ecefebdb38dc,![3,0,-1,-3,4,-3,-2,1,2,0,0,0,2]),(0xdad47222f764596fe20ceae4,![1,1,-2,-1,1,-1,0,0,0,2,-2,-1,4]),(0x39a105e4f3a72c2a442ff8,![11,9,-24,-10,11,-9,2,-2,-3,19,-16,-6,40]),(0xc0ca06bc37a84a91e15f3c,![4,18,10,-22,-40,7,-9,-1,33,-15,16,-32,19]),(0x10897227c90218d9c6cf000,![20,30,15,-22,-33,3,5,3,-4,1,10,-40,16]),(0x62176e4a2f4c546e6f44a6d0,![1,0,-4,-1,2,-1,-1,2,-1,4,-2,-2,3]),(0x540156d753f0f0baf475a4,![16,3,-36,-33,9,11,40,-38,0,8,5,-1,-29])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t18613 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18613

namespace W113Vega13.C00.N18619
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18619
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18619.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x2a63e34d1315946,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1b5fff57b3276f4,0x100102111100,[.raw 2 0x37df55f 8 0x132020204012b02]⟩,⟨2,0x116e31b2b1c3864,0x1200100111100,[.raw 2 0x1fdf55f 39 0x1340201af3e03c23d4b3c02f73a08b33602f7351128032701d21d281c461b1e1602a20e0ed31b]⟩,⟨2,0x391f91b4ca0f0fe,0x1001010121100,[.raw 2 0x1f7775f 10 0x13e020c040130022404]⟩,⟨2,0x14ca47cb72ba452,0x1001010100120,[.raw 2 0x1f777df 12 0x13b02013501340130022408]⟩,⟨2,0x84cb291c71b3b0,0x100120111100,[.raw 2 0x37df55f 23 0x53e0a360a340532052e021f021d0418020f0f13012b02]⟩,⟨2,0x1a05b9c20f8a078,0x11011002011,[.raw 2 0x3d75ff5 6 0x13502013402]⟩,⟨2,0x1307898f748edec,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020132020204]⟩,⟨2,0x1dad7efd1e896e0,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xd24a7ba85a3bd8,0x1011010200110,[.raw 2 0x1d77fd7 12 0x13b01370130060132020004]⟩,⟨2,0x1afbdc0444ac300,0x110101020011,[.raw 2 0x35ddff5 10 0x130022404013e020c04]⟩,⟨2,0x130673bffd3b510,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1380201350134012d06]⟩,⟨2,0x15cd5f80a49b934,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x54057d7f72fde2,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x199a359b490a00,0x110012001111,[.raw 2 0x35f7f55 10 0x1350134012d06013802]⟩,⟨2,0x592e089da9f386,0x110021000111,[.raw 2 0x35fdfd5 12 0x12d02013e013a012b022408]⟩,⟨2,0x8bc2efbae32b18,0x111001020011,[.raw 2 0x357dff5 10 0x13002013e0224020c06]⟩,⟨2,0xdf5d860ae5d86c,0x1110010201111,[.raw 2 0x15f7f55 29 0x283623340f2d02210220041a1616021306120610040f020d3c19013902]⟩,⟨2,0x4712c553f80852,0x110101210000,[.raw 2 0x35dddff 16 0x13901370136013401300a012f020004]⟩,⟨2,0xd4e6f67ac63814,0x110101211000,[.raw 2 0x35ddd7f 12 0x1370132013006012e020c04]⟩,⟨2,0x287ef252f66df0,0x110121000011,[.raw 2 0x35ddff5 30 0x193a019b360a35022a019624101f1a1d14180617061401b415013e020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18619.length) := [(0x6b211ae36a51190,0,25),(0xd24a7ba85a3bd8,0,40),(0xf928d5fc092508c,12,18),(0x45fd082d896d44,13,24),(0x34b19b090940c2,13,60),(0x86f341938981988,14,36),(0xa04947d0cc0d2e,14,50),(0xfed0558d87d1e90,14,54),(0x2a105e55ae873a6,14,59),(0x606f7a149bfcd6a,14,61),(0x2c9455af5518c34,15,55),(0x27712bc10f0fe58,15,58),(0xd5ba4ab1007d78,16,53),(0x5b44339e6c8a5f6,17,52),(0x2f592493e56684,18,22),(0xc26b932e70a270,18,35),(0x5932cf7674a0dca,18,43),(0xa6299cb1d77e04,18,48),(0xc92189fdc2dc6ec,18,62),(0xed08ef52d90e7c,22,23),(0x16b3405e05df0cc,22,25),(0x6f9fb5a1f411a84,22,36),(0x354f900da4e3b4,22,47),(0x31145eb8510ad18,22,50),(0x25326f0e71b8a42,22,54),(0x524f9cac0361754,22,55),(0xad07dea83b263f0,22,59),(0x3f317a54ae4212e,23,52),(0x6b3c53806866f14,24,24),(0x13f9da7eb366fb0,24,25),(0x12840fda17ab8e6,24,43),(0x1fd01da45a7448be,24,54),(0x1d3442a64e2ac50,26,43),(0x1b5c8efff091342,26,58),(0x55f7bb5c814970,28,55),(0x366dadf779b5264,29,29),(0xfa30806782214a4,29,36),(0x9a79538b5608626,29,43),(0x12a0be88e6713942,29,54),(0xa1f183b6675c96,29,56),(0x486d83900c4a882,29,58),(0xabce41ae1e8c54,30,55),(0x22fbd83c6285678,31,32),(0x3a865b80a319e2,31,52),(0x3affb4f9c985bc6,31,55),(0x37394d77eff1692,31,62),(0x58361213778692c,32,36),(0x15a34d2fa22b020,32,53),(0x4ed5307fd226d1c,32,55),(0x2fe8a61f622d3c,33,33),(0x8638308b70a150,33,43),(0x56a4b5724b4e2fa,33,52),(0x76a565f237a2a20,33,54),(0xec5ad058c25a04,33,60),(0x19c19fe0db49f02,36,62),(0xcf16a913327a6,38,52),(0x4df86a339212c8,39,57),(0xadbb47c7b898e,40,60),(0x7988d5302e1e06,41,58),(0xd83f1ab2972d5,42,57),(0xc64825be5b4ecd9,43,43),(0x64ca22e09ad3faf,43,51),(0x5324200050a9307,46,55),(0xe46b41e35573b9d,46,62),(0x15b28f85a8a0d734,53,54),(0x7a3b9def6c68074,56,56),(0x112ff545ed229101,57,57),(0x2bb374d47881646,57,61),(0x31a5cd4b45f9788,58,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 82
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t18619 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18619

namespace W113Vega13.C00.N18620
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18620
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18620.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xbb1b558365a7f6aed911a,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x66d5bb3adafd9abf96d5e,0x11011002011,[.raw 2 0x3d75ff5 6 0x13502013402]⟩,⟨2,0x1e1fac0fb94d2704edfd6,0x211011000011,[.raw 2 0x3d75ff5 21 0x53d053a0f360535021d021c0218040e1411013402]⟩,⟨2,0xe3c01aff5f9e669a45a7e,0x1001010100120,[.raw 2 0x1f777df 12 0x13b02013501340130022408]⟩,⟨2,0xd770729848f937896d9e6,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x92c4148115ec69ca0827c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020132020204]⟩,⟨2,0x41c7ffad9a67f2c9e3806,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x78662665cf1dea326047a,0x1200100111100,[.raw 2 0x1fdf55f 21 0x13402053d053a0f360535021d021c0218040e1411]⟩,⟨2,0x1b9bfadea98f092f090986,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x4058c2e013c16da3851f2,0x1011010200110,[.raw 2 0x1d77fd7 12 0x13b01370130060132020004]⟩,⟨2,0xe4c60136c6194189c174,0x110101011021,[.raw 2 0x35ddd7d 12 0x13501340130022408013b02]⟩,⟨2,0x14010bccdf9f2b8735de4e,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x900906c84fd35376a2058,0x100102111100,[.raw 2 0x37df55f 8 0x132020204012b02]⟩,⟨2,0x6b33f19d754066bc45cfa,0x100101211100,[.raw 2 0x37ddd5f 10 0x132020204012b022204]⟩,⟨2,0xa8bb365a8304b2c58ca78,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18620.length) := [(0xc45377f51060031094ee14,0,4),(0x39aed6186490d60866bb60,0,13),(0x6aa46fde56caf72f39ad50,0,26),(0x2b44fb905b388e8aa17cd4,0,32),(0x500fce0c2e764623bb1af0,0,35),(0x1bef168d35f3f79d872fe,0,40),(0x6662a348181928621452b0,0,43),(0x364b9c6934c53ea8628898,0,51),(0x1bb4e67b17b00b23be9c04,0,56),(0x49a8bfe6ad60d757d062c4,2,62),(0x43186af7928b5211fca00,10,46),(0xaf014bbadee96f8d1a708,14,34),(0x437ad7a75db3c36048b79c,14,36),(0x2b5628f3edbfd3cd8385f0,14,52),(0x52a91ab675aa9b4b483db0,14,54),(0xb259b5e613f56cc5caa6a,14,60),(0x2bb4f63886cfab128093b4,14,61),(0x79e145838548af500a1ee,15,53),(0x4963ce5a69e002857e100,16,24),(0x6b7039ed36a322497dd64,18,48),(0x7d3e7e163de2e43a62180,18,52),(0x3702b5ebe871eb70f70c10,22,35),(0x6031a20b3280608dc94de,22,46),(0xbb4c5ca3436b319255152,22,50),(0x3934577acbbb57727f18a,22,51),(0x57e3ad6a70dd1f6bb62c32,22,54),(0xe6d44c5d56addf1a9c3fc,22,56),(0x359962628a52689b156ffc,22,59),(0x2715315c40b0ca2fe94964,24,25),(0x456957ae701d594b36198c,24,29),(0x522de9ee794ac72644460c,24,34),(0x1d55f4a40cb2c9d6decb80,24,36),(0x96d95d4cfa396000e0f98,24,50),(0x4f6f08e4700d2d2645665a,24,54),(0x722b06261389125a2bd054,24,58),(0x9acfd537d912740cb9f6c,24,60),(0x2c016ab33e312559395ee8,24,62),(0xf58057f60ee62a317e1e8,26,55),(0x19418cd57631969bc95ab8,26,58),(0x5c2ac9a8be51197efdfe8,28,57),(0x64a3d4317256ac81239b4,29,29),(0x4f6164ad79a1842e7dd58,29,33),(0xa4024757a3627acd8928ec,29,36),(0x936aa2d1434e6d4cefa804,29,54),(0x11eea0de939525135dbc96,29,57),(0x63510b555cabbdcf89670,29,61),(0x87ca423bd7c27caf952e8c,32,36),(0x179671978d9e4f1c46d702,32,46),(0x11cb55e8ddf67f915c4a08,32,53),(0x1282ac5001a47e81926d82,32,55),(0x7016852dc1f422ce326e6,32,57),(0xd8020949dc2cbd6de1c1a,32,58),(0x39b3963395962c8a0064d4,33,36),(0x330f7eab522a65ba128622,33,55),(0xc76948dd71f502023e2958,43,43),(0x55f3459619e9644e7a550,45,58),(0x44d4ec011f3fea79ff3272,46,55),(0x7d7bb8d107d4f24c6f7081,48,54),(0xcdaadfbd5914191c7b6511,48,57),(0x1ff4355554e86c5ed63bab,48,58),(0xe4dca6818c424062136865,48,60),(0x1152c64f9ec966b20c38c64,48,62),(0x14b1973363dc9862dc769f,52,60),(0x378b5bd00505a5944aed4e,52,62),(0x2e888a09718a782219f92a,53,54),(0x1a196210b05ab2c1379b94,53,61),(0x124abf117641113ab4894b,54,55),(0x59006b1051f30f505fe023,54,58),(0x1f8f4bfac44748d3bde279,55,55),(0x398cad723a4d982333228b,57,57),(0x1ff5e5a058d088dee045e4,58,60),(0x161384457e48a19bba83bb,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xe513392b2ff1909d5bc,![18,11,-6,-11,8,-11,18,-28,-10,-18,4,40,-6]),(0x2aa40af20afc3dde4b0c,![12,-9,-13,0,40,-27,-23,18,15,0,24,4,3]),(0x96606323afcad9cfa16c0,![0,2,1,-2,1,-2,0,0,0,0,-1,-1,4]),(0x21296a5b81dfd0aafe50,![8,8,22,40,-9,-17,1,20,-11,-13,2,-3,2])]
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
theorem conclusion : AffineWireTree.Solves t18620 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18620

namespace W113Vega13.C00.N18621
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18621
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18621.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xb56a78,0x1200100111100,[.raw 2 0x1fdf55f 8 0x134020136020904]⟩,⟨2,0xc2d36,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x122fa70,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1743d20,0x1001010100120,[.raw 2 0x1f777df 10 0x13b02013c0224020a06]⟩,⟨2,0x21bd4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020132020204]⟩,⟨2,0x27e725c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x1a81f90,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x7c6180,0x1011010200110,[.raw 2 0x1d77fd7 12 0x13b020a04013d0132012e06]⟩,⟨2,0x14ff408,0x110101011021,[.raw 2 0x35ddd7d 10 0x13c0224020a06013b02]⟩,⟨2,0xcef1b8,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013202]⟩,⟨2,0x1277758,0x100102111100,[.raw 2 0x37df55f 8 0x132020204012b02]⟩,⟨2,0x1f1e830,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x123378,0x121001010011,[.raw 2 0x377ddf5 6 0x13002013702]⟩,⟨2,0x79013e,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18621.length) := [(0x992ef74,0,4),(0x6f2f354,0,48),(0xb43f174,0,61),(0x4febca40,2,36),(0x505b662,4,61),(0x9a08bd4,9,54),(0x6142926,13,61),(0x16194ac,14,26),(0xbed930,14,35),(0x9140948,14,54),(0x5d1985e,14,57),(0x86157e4,14,59),(0x4bf0924,15,46),(0x18ad74c,17,52),(0x1ebb80,18,35),(0x130eb6,18,48),(0x428a1c8,18,52),(0x7f9e942,22,43),(0x388bd5c,22,54),(0x30d890c,22,57),(0x4dbcf00,22,59),(0x1ca3c8e,22,60),(0x48bfc8c,24,24),(0x6a56c,24,26),(0x3aab06c,24,29),(0x1ccdf714,24,34),(0x1cc78294,24,36),(0x79658be,24,43),(0xbc7d606,24,54),(0x371392a,24,57),(0x8859140,24,58),(0xd109372,24,60),(0x4bb163e,24,61),(0x452e00,26,46),(0x26de780,26,61),(0x183d8d8,29,29),(0x93c397c,29,36),(0xbe1140e,29,54),(0x887df8,31,33),(0x4127bd2,32,53),(0xcc8ae4,32,55),(0x72cdf6,32,58),(0x57be1fc,33,36),(0x3137d9e,33,55),(0x32162b0,34,53),(0xb8e02,34,60),(0x2b64e58a,35,46),(0x1afda4c,35,58),(0xbd8b0c0,35,61),(0x38c5b196,36,48),(0x7c8b11a,36,55),(0x1f03af6,43,43),(0xa6c4b98,43,48),(0x51ef3e8,43,57),(0x8fc627,43,61),(0x4effeb7,45,61),(0x3ffdf3b,46,52),(0x138556c,46,54),(0x70ca06,46,61),(0x9d5ce4d,47,52),(0x1a4573a,48,57),(0xec6283a,48,58),(0xa1df83a,48,60),(0x217d66a,48,61),(0x404f73c,50,55),(0x9369c01,52,52),(0xa780b9a,52,55),(0x9b3f3fe,53,54),(0xbf6058a,54,55),(0xf564325,54,58),(0xd0f624,54,61),(0xf440b60,55,55),(0x90da9f9,56,57),(0x8020721,57,57),(0x64c9ce8,58,60),(0x70ca06,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t18621 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18621

namespace W113Vega13.C00.N18622
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18622
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18622.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2be76cde3002b7ba,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1686fe9add0e07e0,0x1001010100120,[.raw 2 0x1f777df 10 0x13b0201300224020306]⟩,⟨2,0xb8652221a823f8e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x134020136020904]⟩,⟨2,0xff53ffce3878f58,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x1786f7a0898a944c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020132020204]⟩,⟨2,0x26b3c9798d4af5cc,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x101af52db2449788,0x110101011021,[.raw 2 0x35ddd7d 10 0x1300224020306013b02]⟩,⟨2,0x2484a1c4004e7812,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x157c9f103221c7dc,0x100102111100,[.raw 2 0x37df55f 8 0x132020204012b02]⟩,⟨2,0x32f9f59a84f4672,0x1011010200110,[.raw 2 0x1d77fd7 10 0x13b020a040132020004]⟩,⟨2,0x4abf61452aae214,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0x870071b834e7d5e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x42e9ce1bb95522e,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c040139020304]⟩,⟨2,0x92f0dfac899de0,0x1110012001111,[.raw 2 0x15f7f55 10 0x12d020c020306013902]⟩,⟨2,0x16971ccbc904622,0x100101211001,[.raw 2 0x37ddd7d 10 0x132020004013b020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18622.length) := [(0x714a98b4608e1480,0,13),(0x61135a973e59a8b8,0,26),(0x410498a941830478,0,32),(0x1945ef31d64db9958,0,35),(0x1035fda0608d34a5e,0,51),(0x1acc6bbc0a2b47bc8,2,36),(0x591efbc20babff4,12,18),(0x1682c11f4b66b114,12,22),(0x27203149a5dd129e,13,58),(0x5d0bfa8daffb918,14,25),(0x79af666fd9edb74,14,26),(0x4b0b178dcef3de40,14,34),(0x5fcd96c4047356e0,14,36),(0x5899433e8506fb0,14,52),(0xb7e62352f562ec7e,14,54),(0x481837223e3c5a58,14,59),(0xab25129572c6efc,18,24),(0x4f94b3ba8a4eb94,18,26),(0x6057684cebf24394,18,35),(0x675795707f4c275c,18,48),(0x2f53f2e7190a4c42,18,52),(0x1d51e63c4aa10,18,59),(0x1774665acb4a6ab0,18,60),(0x1b62fa3fb691434,19,24),(0x524a4fedce3f13d4,22,24),(0x233306e2c516aad0,22,36),(0x3ab9640dc6fcb17a,22,47),(0x74490632814ffc,22,51),(0x15086a2312d0ee6a,22,52),(0xd91b40fc1f6ffcce,22,54),(0x2b6a1f6938dada4e,22,55),(0xe2df57c926e3f76,22,56),(0x964593187b16320,22,59),(0xdc12a9a9c4a7fac,24,29),(0x16e34958791812ee4,24,34),(0x69281df75e02a170,24,36),(0xa17b4efb680fd4d8,24,50),(0xe58355838673bffe,24,54),(0xb0e35c149f6d8de2,24,56),(0x2a3e996304dc1f90,24,58),(0x1cdbba9b0db166c8,28,60),(0x1558dc1022131380,29,29),(0xd5be9e46451ca908,29,54),(0x8aedfdd27dd800ba,29,57),(0x194164f90b92676c,31,32),(0x26d7904bb155010,31,33),(0x2fd9ddf2fa657e6a,31,52),(0x2b11fb4d1663ab96,31,60),(0xe8bb870914d271f4,32,36),(0x1cdbba9b0db166c8,32,46),(0x2830b70b896843d2,32,53),(0xddcde9a038f2300,32,58),(0x157440cddefcf0,33,33),(0x2bdc39dd8442a894,33,36),(0x5756bafa894efa60,33,52),(0x27abad28ec636344,33,60),(0x1485fb98e2bd9a1a4,36,48),(0x2ff9f9e5681d1a7,42,52),(0x44aa4889a1e0a085,43,43),(0x640f87761eb76fee,43,56),(0x3fa278f66ea1602a,46,52),(0xb85ab0828ec9a9d,46,55),(0x2cfd3d7e3507093e,46,60),(0xbcb2af08f493e74,48,53),(0x418f05dd25f8939a,48,58),(0x20ccc997e85b1d8c,51,58),(0xff4c3bc8def5c5b,52,60),(0xe75e1bf09e4615fe,53,54),(0x140587090ccc8e8a,57,58),(0x1b029e95af8b1bee,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xad6a7c05f37a688,![2,-1,-3,1,2,-3,-2,1,4,-1,1,2,-2]),(0x1d19519b8f97eac,![0,2,0,-2,4,-3,1,-1,0,2,-2,-1,4]),(0xa18ceca3d4ca0b0,![0,2,0,0,0,-1,-1,0,-3,2,-1,2,4]),(0x54c2375c674ac150,![1,0,-1,0,3,-4,0,1,3,0,0,0,1]),(0x3eb86c6043a6645c,![0,0,0,4,1,0,0,-1,0,0,-1,1,-1])]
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
theorem conclusion : AffineWireTree.Solves t18622 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18622

namespace W113Vega13.C00.N18623
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18623
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18623.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xe0dd0bb385c4cc0bb45c,0x110101012001,[.raw 2 0x35dddfd 6 0x13b02012f02]⟩,⟨2,0x1aff12106970d16843532,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x131cdc5ff4ac2ac53346,0x1001010100112,[.raw 2 0x1f777d7 8 0x12e020c04013b02]⟩,⟨2,0x11ffbbb0eab35edd44e22,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x5727ea7acaaf8c9b7ca0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x134020136020904]⟩,⟨2,0x2a95b2a455d6f0f532e8,0x1011021000011,[.raw 2 0x1d7dff5 19 0x12b02053a0f360534052e0221022006180a0f]⟩,⟨2,0xd19b5951c9c4f99f2e44,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x4e2908afc1e2e1dea74a,0x11011002011,[.raw 2 0x3d75ff5 6 0x13502013402]⟩,⟨2,0x2da6485111077422e3d8,0x211011000011,[.raw 2 0x3d75ff5 8 0x136020904013402]⟩,⟨2,0xa8212b981c8bf9902968,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x24af41597ad02f989578,0x1120111100,[.raw 2 0x3f5f55f 23 0x53a0a3605350a2e02210420021d0c1814110136020c04]⟩,⟨2,0x1262081e932512e1671c,0x1001010200111,[.raw 2 0x1f77fd5 12 0x12e020c0401370132013006]⟩,⟨2,0x141b4b7bbdf568a271168,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x3812b55713e1acc6f616,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0xd8cd527956b6b85976e6,0x100120111100,[.raw 2 0x37df55f 19 0x53a0f360534052e0221022006180a0f012b02]⟩,⟨2,0x18ddfcc789361813ef08,0x110101211000,[.raw 2 0x35ddd7f 12 0x1370132013006012e020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18623.length) := [(0xb47a3428917df7942770,0,25),(0x5e96c3c911e30da3f274c,0,26),(0xf1fc6768700e27f6adbfa,4,58),(0x19202e6fc7d184d33ebe8,10,31),(0xccb0e3c87a480e937fce,13,43),(0x23aa92299dcae1ebd682,13,46),(0x31b45337360f7d341fd30,14,34),(0x48d71d2beafdb212a7420,14,36),(0x7e6477388153c2214bb4,14,47),(0x432b8e09d19e219de5e04,14,54),(0x1c9625ddea62aa5fe0602,14,57),(0xfe7b960af51033168a4c,15,36),(0x32e618250d0884568b6be,15,46),(0x2b45e1101b9731efcf18,15,53),(0x3d0cf9228715f271804c4,15,59),(0xba1ae5dc6b1458d5538a,16,52),(0x20b357636b40d4bd355f8,18,35),(0x389a4122038445113fa16,18,48),(0x31e2e338c75ecab10712,18,52),(0x197897c3f12cfd80b782,21,46),(0x47a1c7d3101bfaeec3584,22,36),(0x33d17f86759b9bd6a711e,22,47),(0x805c04ff303f06ea256ca,22,54),(0x19005d05fd2d38365e0d2,22,56),(0x128ac5e57833b4c85a8c2,22,57),(0x1563e7dfd1ff2bca27964,24,25),(0x4090c3aeba3936dec028,24,26),(0xcbd46281164fcd35e2ec,24,29),(0x6d93e73964eb2ea0cea90,24,34),(0xdba67104d99daf47e1d14,24,36),(0x7b441d2cccd2155c7e44,24,50),(0x12fa4d14d2639fb9d6440,24,53),(0x3afcda4fa113e1fe92daa,24,54),(0x7084aacaf0fe4e65d7c9a,24,58),(0x6d680d187362f7b65738,25,43),(0x593e5cfd768e7aa1001a,25,46),(0x84bab6d9b6ac942692fc,25,59),(0x2d064c5e67473adee81c,26,43),(0x24f489d40638e2812ca0,26,47),(0x3ed3d57d14dfca49c4050,29,36),(0x225c1fece7c6d45ca9dac,29,44),(0x427c47e93d14bf444214,29,51),(0x5b0236e727ce05b7e9fba,29,54),(0x72f54dde8217e93472a,29,56),(0x429b9bbb0b4299d94ecbe,29,57),(0x4632a6ff09374f110f4,31,55),(0xdc217702b0cc8e9351c68,32,36),(0x23e9aa829d9eb9632dcc4,32,46),(0x10cc313ecaa444208aaa0,32,47),(0x3af175f87e9a88641338,32,58),(0x5f3a3302c16c7008ad758,33,36),(0x3296a439ba683b0d0048,33,51),(0x868d022dbbaf3b172f8cc,35,47),(0xa81f46de64e838442ceaa,35,53),(0x9148feb5f7835a1306a82,35,58),(0x9382d50598cc0795b4dd2,36,48),(0x25820c5ad55bb2aff435c,43,43),(0x4a76906187f9ed8c3d1e,44,58),(0x106e8e7aef5c582941f64,45,58),(0xa8ce319c519eeed53841,46,48),(0x842ceaaa867f44c76178,46,56),(0x5d0719dfdf4f539a1a0a7,47,55),(0x1b6550246d1d02c55bb25,50,52),(0x3f037aea5fb66342e1461,52,52),(0xf70a44a85b0e84c6bd0d,54,58),(0x5b8af73f14c0e10dcf022,54,59),(0x2bf36360e2d7db461af99,55,55),(0xd935ad6443aa5d4eb193,57,57),(0x1ca0a908198f74b3cdffc,57,59),(0x379dd020cd1ac0dbd3db1,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x6f66d288b91fdf3301f0,![4,-1,0,-2,2,0,-1,0,1,-1,0,-2,3]),(0x1294126f137c16e9c0,![9,21,39,-1,-23,23,-40,23,-40,19,-23,-4,16]),(0xa686c9e3aff713eeb660,![1,-4,3,2,-3,4,4,-1,-3,-2,3,-3,0]),(0x4fdd9236e435efbcfb24,![3,0,0,0,4,-2,3,-2,0,1,-1,-2,3]),(0x191a2fe8569aaa03cc8,![22,24,30,11,-20,-19,-18,9,-37,-10,15,39,40])]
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
theorem conclusion : AffineWireTree.Solves t18623 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18623

namespace W113Vega13.C00.N18626
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18626
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18626.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x7ab8d98d3bada,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x216cbfcdf74c0,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x36978cc6989e0,0x11011000211,[.raw 2 0x3d75ff5 10 0x13c013a013906013402]⟩,⟨2,0x1fea65b15b7c6,0x211011000011,[.raw 2 0x3d75ff5 10 0x13c0139013606013402]⟩,⟨2,0x5aac1e5c5d06,0x1011012000011,[.raw 2 0x1d77ff5 27 0x12b02053b0a3a0a341432052e0a2c0620041f021a021806113217]⟩,⟨2,0x96cb8304b2b38,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x13672eb6fe5fc,0x1100100211100,[.raw 2 0x17dfd5f 30 0x134020191390191364b35322e042914200a1e0a1c0a194416141502a717]⟩,⟨2,0x2bee3b16d89a6,0x1100100111200,[.raw 2 0x17df57f 10 0x13402013c013a013906]⟩,⟨2,0x719dae01288e,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13402013c0139013606]⟩,⟨2,0x1862636a2f920,0x1011010201110,[.raw 2 0x1d77f57 14 0x12f020a04013901360134020008]⟩,⟨2,0x908e96c96368,0x121001010011,[.raw 2 0x377ddf5 6 0x13002013702]⟩,⟨2,0x246e988f6771e,0x1020110101100,[.raw 2 0x1fd775f 6 0x13702013002]⟩,⟨2,0x61d5346f61d66,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x18357c7fd5010,0x100102111100,[.raw 2 0x37df55f 27 0x53b0a3a0a341432052e0a2c0620041f021a021806113217012b02]⟩,⟨2,0xe8e4e6c46626,0x110012001111,[.raw 2 0x35f7f55 29 0x53c2d3b233a143723361e34052e012602200a1f0816020e4619013802]⟩,⟨2,0x1a4d3b21b1ada,0x1110012000111,[.raw 2 0x15f7fd5 28 0x503a3736503401280a210a190a102a0e6e0c01a013013b0139013706]⟩,⟨2,0x11b2227dd7c68,0x1112010001111,[.raw 2 0x15f7f55 6 0x13c02013902]⟩,⟨2,0x107c3b94cdb02,0x101101210000,[.raw 2 0x375ddff 16 0x139020b04013b013a01370222020c0a]⟩,⟨2,0x851d698ec08c,0x101101211000,[.raw 2 0x375dd7f 14 0x13c0139013206013a0222020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18626.length) := [(0x14f35240c22eb0,0,15),(0x14deeb4797880,0,22),(0x99790f0e794ca0,0,35),(0x2598116897d8f8,0,49),(0x193ba868f7b65a,0,51),(0x606252bb220da,0,55),(0xc4be82c67470,13,24),(0x128cca40780e8,14,29),(0x12daaad06f42cc,14,34),(0x9404df9fe52a0,14,36),(0x4e9800116afac,14,47),(0x18137e56086ec,14,59),(0x20e353840e74c,16,24),(0x3afb9de832548,16,58),(0xb990cc551ea34,18,34),(0xb5139d7e065d8,18,35),(0x127733ef3c90cc,18,48),(0xb77f41bed7c58,18,58),(0x3c1a06c0ea1ba,20,52),(0x83c1b98bf1fc,22,22),(0x6ecc2fe19d0ac,22,36),(0x15bc02419dd0e,22,43),(0x199a4a30eb5a72,22,47),(0x2636f61b2abc,22,53),(0x15ac872b668374,22,54),(0x102ecdc30879ae,22,55),(0x693ddecfa62f2,22,58),(0xdbb8a92427140,24,29),(0x36196c2d206e88,24,34),(0x185b794954811c,24,36),(0x9704475afc68,24,40),(0x16094630a930ae,24,49),(0x3b29adb86eeb8,24,50),(0x49b5f60a2fc9c,24,52),(0x1c825a2664971c,24,54),(0x9622ff7c98820,24,59),(0xc049f94cb18fc,29,29),(0x1db6a62271fc54,29,36),(0x24643cbdeb5c8a,29,54),(0x61daf9fe6de5e,29,57),(0x34d054c7eaa08,29,58),(0xe6a8dd9715f36,31,58),(0x58999fff11ce20,32,36),(0x5d9912730380,33,43),(0x78c631ba83254,33,52),(0x281b359a78aec,33,55),(0x10f0b5ab99a630,34,55),(0x1adbe334d6bfe2,35,53),(0x355d1061c9b3,39,58),(0x183320673e59e,40,53),(0x48474b64b1b4,40,59),(0x191b0c17cbb0,42,58),(0x4b93f52e901bb,43,43),(0x438910192efa13,43,56),(0x36b7afc3f42174,43,58),(0x2498ce2a7bf5ba,43,59),(0xc16686dd9001,46,53),(0x1cfd63f2818718,46,57),(0x2f585519b415d6,51,52),(0x18694d903b37b0,52,52),(0x1390353aea381,52,55),(0x164fe4a9b21d28,52,60),(0x876be45eb6d97,54,57),(0x9514b45527219,54,58),(0x50e8e71ecdbb05,54,60),(0xa4c8ccdb9df6,55,55),(0xc8ee438afc32,55,58),(0x3fa1ed5b53c2b,57,57),(0x188f550f0a512a,58,60),(0x5395fb54a69fd,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4c3376abd4a84,![4,0,-1,-2,4,-3,-3,2,3,-1,-1,-2,2])]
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
theorem conclusion : AffineWireTree.Solves t18626 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18626

namespace W113Vega13.C00.N18627
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18627
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18627.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x82454429fa2a5e,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x52ba11a34dfbe,0x1200100111100,[.raw 2 0x1fdf55f 8 0x134020136020904]⟩,⟨2,0x403b2e5494a49a,0x1000120111100,[.raw 2 0x1fdf55f 27 0x53c053a053705360a3405330a24021a0618020f19150136020904]⟩,⟨2,0x1a693b79921524,0x1011012000011,[.raw 2 0x1d77ff5 27 0x12b02053b0a3a0a341432052e0a2c0620041f021a021806113217]⟩,⟨2,0xf4a2dc59b717ca,0x1001010101120,[.raw 2 0x1f7775f 21 0x12f02053c053605340a240221041d0216020d0f11]⟩,⟨2,0x5551742adc0396,0x111021000011,[.raw 2 0x357dff5 27 0x136020904053c053a053705360a3405330a24021a0618020f1915]⟩,⟨2,0x8993657b8d8fc4,0x101101210000,[.raw 2 0x375ddff 27 0x139020b040a3c053a0f360f3405330a2402211016020f0a0c1e15]⟩,⟨2,0xe43e0e9fb64238,0x111001020011,[.raw 2 0x357dff5 25 0x13002053c053a053705360a3405330a24021a0618020f1915]⟩,⟨2,0x3292c96d4d5e80,0x110101010021,[.raw 2 0x35dddfd 21 0x53c053605340a240221041d0216020d0f11012f02]⟩,⟨2,0x234884c27d3244,0x110101210001,[.raw 2 0x35dddfd 37 0x1af3c01af3a4b3601fa346430042a0b2801c8220a211e203c1d1e1601960002de1b012f02]⟩,⟨2,0x32bdf73250de1e,0x100101210001,[.raw 2 0x37dddfd 33 0x3c3c053b2d363c34192e0a2c0128081d021c021b0612040e5a005a1b012f020a04]⟩,⟨2,0x809e3e4819e8,0x110012000011,[.raw 2 0x35f7ff5 19 0x13602053a0538053102210218021604110f0f]⟩,⟨2,0xde2b8d8fee292,0x1102110000,[.raw 2 0x3f5f5ff 36 0x1390201873b503a01b937019b36019b344b33012714210a2014160a123e0e6e0c02841b]⟩,⟨2,0x5f00505e939b5a,0x1020110101100,[.raw 2 0x1fd775f 6 0x13702013002]⟩,⟨2,0x281ac3dd768882,0x100102111100,[.raw 2 0x37df55f 27 0x53b0a3a0a341432052e0a2c0620041f021a021806113217012b02]⟩,⟨2,0x2fa98821d7a63c,0x1110010201110,[.raw 2 0x15f7f57 14 0x1360134012f020a080139020004]⟩,⟨2,0x31e4e6f0e70776,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x41e1018800317e,0x1110012000111,[.raw 2 0x15f7fd5 28 0x503a3736503401280a210a190a102a0e6e0c01a013013b0139013706]⟩,⟨2,0x1077da558c0e22,0x1111012000111,[.raw 2 0x1577fd5 26 0x22a0128012701261421141a3c0e0a0d01af11013c013b013706]⟩,⟨2,0x19904212085564,0x1111012001111,[.raw 2 0x1577f55 30 0x323b193432330128022702261421141f28160a120a0f3c0e01c819013c02]⟩,⟨2,0x6ff664e8e6c3e0,0x1101102111000,[.raw 2 0x175f57f 21 0x323b1938323419310228022701260a137d11013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18627.length) := [(0x1fe4e8910e0d110,0,13),(0x564fae563d96838,0,24),(0x222ecb38e3e3b24,0,26),(0x85b00416a5b69e,0,40),(0x256a336e46706f8,9,16),(0x1e381c4b76aa8a,9,39),(0x4cdf754ceac4684,9,54),(0x1ce6163595a8f596,9,60),(0x21920ed58d75a0,13,24),(0xe5e94f98fe5ad0,13,52),(0x48bfcc92fcc2d8,13,59),(0x317d8daa22d860,14,14),(0x1d522cda9cc555e,14,43),(0x795d55efda967c,14,46),(0x447a30914b09bd4,14,52),(0x29927f96656287c,14,54),(0x20ed174fcca7eae,14,59),(0x2b3895a74b353e,15,55),(0x49ce010c025324,18,22),(0x21af37be7452b8,18,35),(0x5f6495aa85fe18,18,48),(0x1e01c076886e26a,18,52),(0x8691409742eb3c,18,58),(0x7ce11b2e0f0f80,18,59),(0x305f21da06181c8,18,60),(0x213d6b583076172,20,52),(0x371167996d292,20,59),(0xa5c440a77513b4,22,22),(0x32467baeffb37c,22,31),(0x16eb7ecf940c49c,22,36),(0x1271724957653c4,22,43),(0x289ca1f83f5002a,22,47),(0xe09385ecaf42cc,22,59),(0xe7c02c118d4f2e,23,52),(0xc807cbdce13cf0,24,26),(0xb9809934646f74,24,36),(0x2fb0fcd8407c9c0,24,43),(0xf5f2520496cc1c,24,51),(0x11f6fa49a04cc92,24,52),(0x10e8e10724e2a1c,24,60),(0x4e4d92d52fe070,26,29),(0xfa19c68727928e,26,52),(0x2572a3c5606deb4,27,58),(0xa80c91b678f80a,27,60),(0x15bc529d2fcb7e4,29,29),(0x166d7474d46958,29,33),(0x9e218b605bc006,29,47),(0x2e448db964c102a,29,58),(0xa2826439e072f8,29,59),(0x13a42f2a67d8810,31,52),(0xcf33a77aa88b1a,31,58),(0x1f9bbde4505b100,32,36),(0x2cfd5e0e4ec136,32,53),(0x130c26d904c59d6,32,55),(0x12a912c60c9be24,33,36),(0x3d4aeb35407b0dc,33,52),(0x28e74d7cb272326,33,54),(0xc19bc1f0aca318,35,53),(0x1e87094ec9936e,39,59),(0x48b9fbcc763b1,40,53),(0x289636e01053cb,40,55),(0x3f2f4d9e86d404,40,59),(0x4972793d2e8e3e1,43,43),(0x523f6619fe5279b,43,48),(0x1c5e0f5647bf8de,46,55),(0x2e74efec2e48898,47,57),(0x2915c550ca8bf91,54,55),(0x24deb2172308d0f,59,59)]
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
theorem conclusion : AffineWireTree.Solves t18627 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18627

namespace W113Vega13.C00.N18630
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18630
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18630.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xa8a169ac11f0,0x211011000011,[.raw 2 0x3d75ff5 15 0x23d0139013601350132020b013402]⟩,⟨2,0x9839123e83a,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x78badb308030,0x11011000211,[.raw 2 0x3d75ff5 15 0x13d013a013901350202020b013402]⟩,⟨2,0x196ecd67b26f8,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x35853d028a0e,0x1011010200110,[.raw 2 0x1d77fd7 12 0x13b0130012f060132020004]⟩,⟨2,0x5a8f756502ee,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x4a74367b9d60,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b02053a05340f32052e052d02210220021804111913]⟩,⟨2,0x41982c2e47fe,0x1200100111100,[.raw 2 0x1fdf55f 15 0x13402023d0139013601350132020b]⟩,⟨2,0x662127cf402c,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0xb5cf1bfa5af2,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x256ecf884218,0x121001010011,[.raw 2 0x377ddf5 6 0x13002013702]⟩,⟨2,0x279990a9fa82,0x1102110000,[.raw 2 0x3f5f5ff 35 0x13902373c503a6937019b36019b344b33012714210a2014160a123e0e028e0302841b]⟩,⟨2,0x3c33e1433690,0x1102111000,[.raw 2 0x3f5f57f 23 0x1390203041e3c373a053705361e3401280a100c0e3c11]⟩,⟨2,0x552681bc9c8,0x110101210001,[.raw 2 0x35dddfd 12 0x13b01320130020008012f02]⟩,⟨2,0x13d53e8847b8,0x1112010000111,[.raw 2 0x15f7fd5 8 0x13d020139020304]⟩,⟨2,0x3c69beb5d3b6,0x1112010001111,[.raw 2 0x15f7f55 8 0x13d020304013902]⟩,⟨2,0x19fce19ee932,0x110101211000,[.raw 2 0x35ddd7f 12 0x132020a04013c0137012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18630.length) := [(0xab29b57ee5570,0,4),(0x3ad7a51e53d6,0,40),(0x2bbfb089804ce,0,43),(0x6c134e6d2ecc6,0,48),(0x19e22ff013d5a,0,51),(0x1b0683e3ed746,9,54),(0x231ff3ddd8810,14,34),(0x10fbc3116ca8a,14,47),(0xc1d0d4a9bbe2,17,47),(0x952a7ad889d4,18,22),(0x12de7bd1ea7ac,18,34),(0x20c3f854211ac,18,35),(0xcfe1a31806be,18,57),(0x111f8719adc5c,18,58),(0x6ed3d401bc6c,18,60),(0x3fba3a975970,22,22),(0x11ae4630375ec,22,35),(0x4181d96eebe14,22,47),(0x7b0efeaa212e,22,52),(0x42c2dc1e014e6,22,54),(0xe89b0cac2d86,22,55),(0x802094327208,22,58),(0xa191db8785f8,24,24),(0x287623bb2f778,24,29),(0xc9d6066789d74,24,34),(0x7e379fda99040,24,36),(0x13188c595fc2,24,40),(0x1f8c85297c178,24,43),(0x1e0b218515e6c,24,51),(0x22a8f364e743c,24,53),(0x37f9cacfc5456,24,54),(0x32b5797e867d8,24,60),(0x9df313a3d0a,24,61),(0x206b9dde6b0a,25,53),(0xa6e2b430457e,26,59),(0x1500ee88a64aa,26,61),(0x16427b6b37e7c,29,29),(0x673707a6f80ec,29,54),(0x3bc5b6f5c571c,29,59),(0x2b27e54534f62,29,60),(0x41c9def2d1b0,29,61),(0x3beeceb4b9fc,31,58),(0x4c2c753a3f05c,32,36),(0x465e9ce3c7388,33,36),(0x1926c58786222,33,58),(0x12b8efaf6a1c,33,59),(0x23cc677999342,33,60),(0x292037e0fd226,35,53),(0x23275260a9464,36,48),(0x1ded88f9eb2f2,36,59),(0x9f15789dcaa2e,36,61),(0x17ade5db290,39,57),(0x242abbe55394,40,53),(0x4bbda63d130,40,60),(0x6489500d2bb9c,43,56),(0x50648a07fbff9,43,58),(0x530cf33c403b9,46,57),(0xa919ef6e9ef9,47,53),(0x23d418a175f51,47,57),(0x643d331cba4f,49,59),(0x149e8c62edfd4,50,53),(0x742beed7931a,51,55),(0x3e9f4863e3ae2,52,52),(0x962984b938a0b,52,55),(0x296e5f7f36e9,52,58),(0x41b6067a09f79,53,54),(0xb0ec8510152dd,54,61),(0x6ae30fe3875af,55,58),(0x4282a9d098,56,60),(0x17a374d540bf5,57,57),(0x227873cfb8271,58,61),(0x829326ad833d,59,60),(0x495ad455aeef7,60,60)]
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
theorem conclusion : AffineWireTree.Solves t18630 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18630

namespace W113Vega13.C00.N18631
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18631
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18631.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x2010471203f2642,0x1001010101120,[.raw 2 0x1f7775f 23 0x12f02053d053c053b05360a240a220421041d020d1413]⟩,⟨2,0x6c24209461337e,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b02053a05340f32052e052d02210220021804111913]⟩,⟨2,0x8ece89767f92e,0x1100100211100,[.raw 2 0x17dfd5f 30 0x134020191390191364b35322e042914200a1e0a1c0a194416141502a717]⟩,⟨2,0x837e5ce55ecd6,0x1100100112100,[.raw 2 0x17df5df 6 0x13402013502]⟩,⟨2,0xa7cab88fe2c540,0x1200100111100,[.raw 2 0x1fdf55f 8 0x134020136020904]⟩,⟨2,0x1134af97f679a0e,0x1000120111100,[.raw 2 0x1fdf55f 27 0x53d053b053a05360a3405330a24021a0618020f19150136020904]⟩,⟨2,0x1ecfa7159903b4,0x111021000011,[.raw 2 0x357dff5 27 0x136020904053d053b053a05360a3405330a24021a0618020f1915]⟩,⟨2,0x1ca586647bd8b8,0x121001010011,[.raw 2 0x377ddf5 6 0x13002013702]⟩,⟨2,0xa8bfe5a9f877ca,0x110101010021,[.raw 2 0x35dddfd 23 0x53d053c053b05360a240a220421041d020d1413012f02]⟩,⟨2,0x8bc180c7e0d802,0x1011010200110,[.raw 2 0x1d77fd7 27 0x13b0130012f060a3d0f360a34052e0221021c021804120a001413]⟩,⟨2,0x4d5ba7081f7d80,0x1102110000,[.raw 2 0x3f5f5ff 23 0x13902053d05370a360a34053302210216060e0a030f13]⟩,⟨2,0x6881bd7cd7f78,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13802012d020304]⟩,⟨2,0xd2dae39b47687c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x299d2d3109c16c,0x1020110101100,[.raw 2 0x1fd775f 6 0x13702013002]⟩,⟨2,0x8fd2bfd9d56290,0x101101210000,[.raw 2 0x375ddff 25 0x139020b04053d053c053b05370a3605340221021a06160f13]⟩,⟨2,0x1732238edd32184,0x111001020011,[.raw 2 0x357dff5 25 0x13002053d053b053a05360a3405330a24021a0618020f1915]⟩,⟨2,0x16c8328f3d5ae6,0x100102111100,[.raw 2 0x37df55f 23 0x53a05340f32052e052d02210220021804111913012b02]⟩,⟨2,0x51a9d4475ab798,0x1110021000011,[.raw 2 0x15fdff5 21 0x13c01370136060536052e0220021d06180a030a0d]⟩,⟨2,0x5c14a3da2858d0,0x110101210001,[.raw 2 0x35dddfd 25 0xa3d143b0f360f340f30052c021d061c02191e001e15012f02]⟩,⟨2,0x67076aec6598e4,0x1111012000111,[.raw 2 0x1577fd5 22 0x12a01290128012701261421141a460e01af11013d02]⟩,⟨2,0xa330dc271d7d50,0x1110012000111,[.raw 2 0x15f7fd5 23 0x1e3c373a053705361e3401280a100c0e3c110139020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18631.length) := [(0x24c1b10827a8810,0,13),(0x3fbb0a358ba8370,0,15),(0x171d994ed34b60,0,24),(0x43ac596fd31fc70,0,26),(0xe7d624a20930d2,0,40),(0x7f737c8530f4b8,9,39),(0xe68951a97031214,9,46),(0x1dae93f96920cea8,9,61),(0x3eb936bc8521384,14,36),(0x91c420686aacb4,14,46),(0x6d52396a2e0e27c,14,54),(0xb69170bdd85542,14,58),(0xae356387a6e3c4,14,59),(0x489077825f58db8,14,60),(0x7f75353ad1bda2,17,47),(0x19f72d4e090a024,18,34),(0x2481ec532b2ead4,18,35),(0x710cc25f80d776,18,48),(0x42f71dee2287ce,18,54),(0x14b9bc41d28d970,18,58),(0x4b4f1057cdcdd3c,18,61),(0x85efe3818fc390,21,59),(0x7e44bd6af428c8,22,22),(0x3da7f3cbffad70,22,31),(0x1c8b6b710d6cd54,22,43),(0x5353afb2194391e,22,47),(0x2eaa5af87d6dfc,22,54),(0x3cf45a68cf6b26a,22,60),(0x17b04542c9a2164,24,26),(0xf75067a119400b4,24,36),(0x2fbff9c52324ec,24,40),(0x30035ec3219185e,24,54),(0x36dd41442ac47c,24,58),(0x13c996825c551ac,24,59),(0x96c025fa1eb8e08,24,60),(0xa5dcb6d7f8d2a,24,61),(0x282ec038422512,26,52),(0x12f87147f6f14ea,26,55),(0x84a579b2dd9ec8,26,59),(0x242a93e1fdcae7e,27,58),(0x2a31140ee50d8,28,59),(0x25775c172594168,29,29),(0x821ee62577135a,29,46),(0x59162b7fcb63232,29,54),(0x1fcc4b44248d44c,29,57),(0x45ecf1ca951b678,29,58),(0xf88f89cb09c684,29,59),(0x24d07a7fe23833e,31,52),(0x29e79e6828a9d40,31,58),(0x793e039c797118,32,36),(0x4431682976d3130,33,36),(0x524829aa09e9b66,33,52),(0x31664c07ba96d8e,33,54),(0x6b56fef18fdae2,33,59),(0x25cc0b45cf48500,33,60),(0xc7f7844c1fbee06,36,48),(0x1fa7eb1eae67db,40,52),(0x14f27d9b87b4d5,40,60),(0x7e44c22a7728fc,42,52),(0x375dba1a47ffb3f,43,48),(0x15b8df0fce492dd,44,59),(0x158da3e76092a66,46,57),(0x121b8991424d726,46,59),(0x4e80dabba6837d2,47,57),(0x458a563dfe125a9,53,54),(0x6f915b6493aabf,53,61),(0x7a50146deecc106,55,58),(0xbe84095c6c9cd3c,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 82
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t18631 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18631

namespace W113Vega13.C00.N18633
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18633
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18633.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x28d27835cae4,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x1c0557e7ce932,0x1200100111100,[.raw 2 0x1fdf55f 15 0x13402023d0139013601350132020b]⟩,⟨2,0x36e17009b3f2c,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x84bd605e55f6,0x120100111100,[.raw 2 0x37df55f 10 0x13c0134013006012b02]⟩,⟨2,0x122867e4a8a2,0x1011010200110,[.raw 2 0x1d77fd7 12 0x13b0130012f060132020004]⟩,⟨2,0x70f414a872c6,0x1011010201110,[.raw 2 0x1d77f57 14 0x12f020a04013901360134020008]⟩,⟨2,0x14cdb62cfb2a8,0x11011000211,[.raw 2 0x3d75ff5 15 0x13d013a013901350202020b013402]⟩,⟨2,0x74aca97ac3cc,0x11211000011,[.raw 2 0x3d75ff5 12 0x13d01390135022408013402]⟩,⟨2,0x3ac7fc5d15f6,0x211011000011,[.raw 2 0x3d75ff5 15 0x23d0139013601350132020b013402]⟩,⟨2,0x1d3dbb671a5a6,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x10d69cdcf88ae,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x765a25f5ec16,0x1102110000,[.raw 2 0x3f5f5ff 35 0x13902503a3237019b36019b344b33012714210a2014160a123e0e6e0c028e0302841b]⟩,⟨2,0xaa90b1035b18,0x1110012000111,[.raw 2 0x15f7fd5 26 0x503a3736503401280a210a190a102a0e6e0c01a0130139020304]⟩,⟨2,0x786882ff07a0,0x1112010001111,[.raw 2 0x15f7f55 8 0x13d020304013902]⟩,⟨2,0x1eeaab1fa444,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18633.length) := [(0x2ab245a17a56c,0,24),(0x831c7c8d1b68,0,40),(0x46b6de0b837f2,0,43),(0x12bd4f71ae5e3a,0,48),(0x63e1624a5039c,0,51),(0x83367154682fc,0,59),(0x1e0a9888008b8,12,22),(0x16f46a7c98fd4,14,34),(0x43660dd5b6b5c,14,36),(0x33c8e50983654,14,47),(0x2b0b4c73b54f0,17,47),(0x1a181e2be264,18,22),(0x3f9778c1cba3c,18,34),(0x5a88baf0e0d88,18,35),(0x10fcd4cb67e6e,18,57),(0x2babb1a525728,18,58),(0x235e9c7ca338c,18,60),(0x60d58df61e48,22,22),(0x4aec3fdf023e0,22,35),(0x3a07be893cb66,22,43),(0x7e683c08a20a0,22,47),(0x68a731dfc7bc0,22,54),(0x3753133a3064c,22,58),(0x7e0c76cf7e34,24,24),(0x6024d24825e10,24,29),(0x1aca073a3a56a8,24,34),(0x1229e34309cc18,24,36),(0x2627387e2098,24,40),(0x777eaa828688a,24,43),(0x6635edd93fef4,24,51),(0xfb3ca5386336,24,53),(0xad07594d3de68,24,54),(0x286b33d730cc,24,61),(0x46b911ee675d4,26,52),(0x348beb9dcb234,29,29),(0x7d64674a58f14,29,36),(0x90dd472bcc94e,29,54),(0x3fc9e619f428c,29,59),(0x1f3d0162cf642,29,61),(0x21ecd7d468866,31,52),(0x2d22cc74aa4d4,31,58),(0x62f6e59e8bdd4,32,36),(0x142bfcdc8c5b4,33,36),(0x407a7734ef6bc,33,43),(0x476ed2a5ca87c,33,52),(0x5922ff20c48ec,33,54),(0xb83e83d99caa,34,61),(0x1d35c9ba7b9d38,36,48),(0x1f104989424ab2,36,58),(0x59f2a45bc57,39,57),(0xc9fa0d29104,39,58),(0x7ae60d959205,40,53),(0xa5b67ade346fb,43,49),(0x138555a72853d,43,56),(0xa5302a6dc07de,43,58),(0x820b9aebdab6,46,48),(0x53162c2453afc,46,57),(0x301a81843228,46,60),(0x31fab4da3ce7c,47,57),(0xaf35729477dd,47,58),(0xce85500ae1722,47,60),(0x373c6fca4a12,50,53),(0xba04b1f8d8dce,51,52),(0x798d94d94430c,52,52),(0x311e606ef33ab3,52,55),(0x25cbc9d74bd97,53,53),(0xb12b98d6fe695,53,54),(0x3e327d217ee2d,53,58),(0x20480f5f76008,54,60),(0x18894ff4bbf3f1,54,61),(0xbdd6e05155665,55,58),(0x36df703525038,57,57),(0x3c930facbd2ff,58,61),(0xac6adce99d98,59,59),(0xdee7a00543104,60,60)]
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
theorem conclusion : AffineWireTree.Solves t18633 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18633

namespace W113Vega13.C00.N18634
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18634
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18634.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x7b44807d1b9e4,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x3c7115f68fab2,0x1100100111200,[.raw 2 0x17df57f 8 0x13402013a020904]⟩,⟨2,0x2d399ebce5092,0x1000110121100,[.raw 2 0x1fd775f 25 0x53d053b053a05360a3405330a24021a0618020f1915013002]⟩,⟨2,0x2df1aa534e390,0x1020110101100,[.raw 2 0x1fd775f 6 0x13702013002]⟩,⟨2,0x205c65f757ee,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b02053a05340f32052e052d02210220021804111913]⟩,⟨2,0x1ede2f57c884e4,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x12792147613588,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x112ca0d9d2d99c,0x100102111100,[.raw 2 0x37df55f 23 0x53a05340f32052e052d02210220021804111913012b02]⟩,⟨2,0xb545c8e38a0f6,0x1000120111100,[.raw 2 0x1fdf55f 27 0x53d053b053a05360a3405330a24021a0618020f19150136020904]⟩,⟨2,0x4a4bbc2492cf4,0x111021000011,[.raw 2 0x357dff5 27 0x136020904053d053b053a05360a3405330a24021a0618020f1915]⟩,⟨2,0x12098e35bf090,0x120100111100,[.raw 2 0x37df55f 10 0x13c0134013006012b02]⟩,⟨2,0x6e0277744608a,0x1102110000,[.raw 2 0x3f5f5ff 23 0x13902053d05370a360a34053302210216060e0a030f13]⟩,⟨2,0x113d33248829e4,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0xa1ea97b3c270a,0x1011010200110,[.raw 2 0x1d77fd7 27 0x13b0130012f060a3d0f360a34052e0221021c021804120a001413]⟩,⟨2,0xa0938649fb240,0x121001010011,[.raw 2 0x377ddf5 6 0x13002013702]⟩,⟨2,0xc9b606fd3e674,0x111001020011,[.raw 2 0x357dff5 25 0x13002053d053b053a05360a3405330a24021a0618020f1915]⟩,⟨2,0x3bfb0dd46af10,0x1110010201110,[.raw 2 0x15f7f57 14 0x1360134012f020a080139020004]⟩,⟨2,0x37184d17ed2ae,0x110101210001,[.raw 2 0x35dddfd 25 0xa3d143b0f360f340f30052c021d061c02191e001e15012f02]⟩,⟨2,0x1297e484a7918,0x1010010201111,[.raw 2 0x1df7f55 21 0x53d053a05360a340a240816020d0f0f0139020b04]⟩,⟨2,0x27b0a0b19cb18,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0xb13e7202a0188,0x1110012000111,[.raw 2 0x15f7fd5 26 0x503a3736503401280a210a190a102a0e6e0c01a0130139020304]⟩,⟨2,0x324ba75b3dcc,0x1110010201111,[.raw 2 0x15f7f55 29 0x23361934052d02210220041a1016021304120410040f020e2d19013902]⟩,⟨2,0x101b53f7add12,0x1110012001111,[.raw 2 0x15f7f55 23 0x53d05370a360a34053302210216060e0a030f13013902]⟩,⟨2,0x18be961e30570,0x1111012000111,[.raw 2 0x1577fd5 22 0x12a01290128012701261421141a460e01af11013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18634.length) := [(0x18d00157640a00,0,15),(0xb04a96cd24d1f0,0,24),(0x505946e19c9588,0,26),(0x114fdf2a01a8c8,0,40),(0x23607022067b44,13,24),(0x4e4324f8d15c00,14,36),(0x1c6887665ae6ba,14,46),(0x6e885b4f583ba2,14,54),(0x119c562c2956dc,14,58),(0x6cbbca6582048,14,61),(0xb6427c9a53af6,16,60),(0x325649e10ff524,17,47),(0x268129b24fece,17,52),(0x16ec19fa6d51c,18,22),(0xade80e57a071c,18,24),(0x39b6e5caaa12fc,18,35),(0x425fb93f6384b4,18,48),(0x1d150c52c923aa,18,58),(0x583e8502e0a88,18,59),(0x68bb1d38e20eea,18,61),(0x74077fbc87b0,22,22),(0x6e4b6b2fa8a5b2,22,47),(0x279e7c3d9a9e60,22,52),(0x197eeb38f8da5c,22,54),(0x2d610268c99192,23,52),(0xc0fba795a2e80,24,25),(0x1471c3f82e0080,24,29),(0x8b528a44d5ff78,24,36),(0x5b60c4717da18,24,51),(0x4bbe8093b16d90,24,52),(0x5ff673ed1eca0a,24,54),(0x60292ab44310d0,24,61),(0x1afe395d26926,27,57),(0x2bda36230c5af8,29,29),(0x3cbbd53fbc26,29,38),(0x5a5c1367020c,29,39),(0x45b934005c8504,29,54),(0x1febd752d25e8a,29,57),(0x522df334262c92,29,58),(0x7459d1034a586,29,59),(0x1bb56354c94c48,29,61),(0x772439ff226a12,31,52),(0x577f5a4eba5da4,31,58),(0xb801943c96e8,31,60),(0x334b1baa638f8c,33,36),(0x6578e524679868,33,52),(0x4fed010153b404,33,54),(0x1346903f6e976c,33,59),(0xd2edbe24e5d208,36,48),(0x2b07be6df2ad6,38,52),(0x1d920f07342b1,39,60),(0x6ab042e42b56,40,52),(0x48bf431a98692,42,52),(0x1109736772e87,42,60),(0x66551639bb9cd3,43,43),(0x56496b44c69cd4,46,57),(0x54c5c089f43882,46,60),(0x55ee6405c7b20f,47,57),(0x1a0b65e10ca69f,53,53),(0x97ddb535491721,53,54),(0x2262de6517b939,53,61),(0x2262de6517b939,57,59),(0x467a2f21ad7283,58,59),(0x7fd0bcc4a58201,60,60),(0xad7c754ff9a0da,60,61)]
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
theorem conclusion : AffineWireTree.Solves t18634 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18634

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve18634 : AffineWireTree.Solves t18634 goal := N18634.conclusion
theorem solve18633 : AffineWireTree.Solves t18633 goal := N18633.conclusion
theorem solve18632 : AffineWireTree.Solves t18632 goal := AffineWireTree.combine t18632 l18632 goal solve18633 solve18634
theorem solve18631 : AffineWireTree.Solves t18631 goal := N18631.conclusion
theorem solve18630 : AffineWireTree.Solves t18630 goal := N18630.conclusion
theorem solve18629 : AffineWireTree.Solves t18629 goal := AffineWireTree.combine t18629 l18629 goal solve18630 solve18631
theorem solve18628 : AffineWireTree.Solves t18628 goal := AffineWireTree.combine t18628 l18628 goal solve18629 solve18632
theorem solve18627 : AffineWireTree.Solves t18627 goal := N18627.conclusion
theorem solve18626 : AffineWireTree.Solves t18626 goal := N18626.conclusion
theorem solve18625 : AffineWireTree.Solves t18625 goal := AffineWireTree.combine t18625 l18625 goal solve18626 solve18627
theorem solve18624 : AffineWireTree.Solves t18624 goal := AffineWireTree.combine t18624 l18624 goal solve18625 solve18628
theorem solve18623 : AffineWireTree.Solves t18623 goal := N18623.conclusion
theorem solve18622 : AffineWireTree.Solves t18622 goal := N18622.conclusion
theorem solve18621 : AffineWireTree.Solves t18621 goal := N18621.conclusion
theorem solve18620 : AffineWireTree.Solves t18620 goal := N18620.conclusion
theorem solve18619 : AffineWireTree.Solves t18619 goal := N18619.conclusion
theorem solve18618 : AffineWireTree.Solves t18618 goal := AffineWireTree.combine t18618 l18618 goal solve18619 solve18620
theorem solve18617 : AffineWireTree.Solves t18617 goal := AffineWireTree.combine t18617 l18617 goal solve18618 solve18621
theorem solve18616 : AffineWireTree.Solves t18616 goal := AffineWireTree.combine t18616 l18616 goal solve18617 solve18622
theorem solve18615 : AffineWireTree.Solves t18615 goal := AffineWireTree.combine t18615 l18615 goal solve18616 solve18623
theorem solve18614 : AffineWireTree.Solves t18614 goal := AffineWireTree.combine t18614 l18614 goal solve18615 solve18624
theorem solve18613 : AffineWireTree.Solves t18613 goal := N18613.conclusion
theorem solve18612 : AffineWireTree.Solves t18612 goal := N18612.conclusion
theorem solve18611 : AffineWireTree.Solves t18611 goal := AffineWireTree.combine t18611 l18611 goal solve18612 solve18613
theorem solve18610 : AffineWireTree.Solves t18610 goal := AffineWireTree.combine t18610 l18610 goal solve18611 solve18614
theorem solve18609 : AffineWireTree.Solves t18609 goal := N18609.conclusion
theorem solve18608 : AffineWireTree.Solves t18608 goal := AffineWireTree.combine t18608 l18608 goal solve18609 solve18610
theorem solve18607 : AffineWireTree.Solves t18607 goal := N18607.conclusion
theorem solve18606 : AffineWireTree.Solves t18606 goal := N18606.conclusion
theorem solve18605 : AffineWireTree.Solves t18605 goal := AffineWireTree.combine t18605 l18605 goal solve18606 solve18607
theorem solve18604 : AffineWireTree.Solves t18604 goal := N18604.conclusion
theorem solve18603 : AffineWireTree.Solves t18603 goal := AffineWireTree.combine t18603 l18603 goal solve18604 solve18605
theorem solve18602 : AffineWireTree.Solves t18602 goal := N18602.conclusion
theorem solve18601 : AffineWireTree.Solves t18601 goal := AffineWireTree.combine t18601 l18601 goal solve18602 solve18603
theorem solve18600 : AffineWireTree.Solves t18600 goal := N18600.conclusion
theorem solve18599 : AffineWireTree.Solves t18599 goal := N18599.conclusion
theorem solve18598 : AffineWireTree.Solves t18598 goal := AffineWireTree.combine t18598 l18598 goal solve18599 solve18600
theorem solve18597 : AffineWireTree.Solves t18597 goal := N18597.conclusion
theorem solve18596 : AffineWireTree.Solves t18596 goal := AffineWireTree.combine t18596 l18596 goal solve18597 solve18598
theorem solve18595 : AffineWireTree.Solves t18595 goal := AffineWireTree.combine t18595 l18595 goal solve18596 solve18601
theorem solve18594 : AffineWireTree.Solves t18594 goal := AffineWireTree.combine t18594 l18594 goal solve18595 solve18608
theorem solve18593 : AffineWireTree.Solves t18593 goal := N18593.conclusion
theorem solve18592 : AffineWireTree.Solves t18592 goal := N18592.conclusion
theorem solve18591 : AffineWireTree.Solves t18591 goal := N18591.conclusion
theorem solve18590 : AffineWireTree.Solves t18590 goal := AffineWireTree.combine t18590 l18590 goal solve18591 solve18592
theorem solve18589 : AffineWireTree.Solves t18589 goal := N18589.conclusion
theorem solve18588 : AffineWireTree.Solves t18588 goal := N18588.conclusion
theorem solve18587 : AffineWireTree.Solves t18587 goal := AffineWireTree.combine t18587 l18587 goal solve18588 solve18589
theorem solve18586 : AffineWireTree.Solves t18586 goal := N18586.conclusion
theorem solve18585 : AffineWireTree.Solves t18585 goal := AffineWireTree.combine t18585 l18585 goal solve18586 solve18587
theorem solve18584 : AffineWireTree.Solves t18584 goal := N18584.conclusion
theorem solve18583 : AffineWireTree.Solves t18583 goal := AffineWireTree.combine t18583 l18583 goal solve18584 solve18585
theorem solve18582 : AffineWireTree.Solves t18582 goal := AffineWireTree.combine t18582 l18582 goal solve18583 solve18590
theorem solve18581 : AffineWireTree.Solves t18581 goal := AffineWireTree.combine t18581 l18581 goal solve18582 solve18593
theorem solve18580 : AffineWireTree.Solves t18580 goal := N18580.conclusion
theorem solve18579 : AffineWireTree.Solves t18579 goal := N18579.conclusion
theorem solve18578 : AffineWireTree.Solves t18578 goal := AffineWireTree.combine t18578 l18578 goal solve18579 solve18580
theorem solve18577 : AffineWireTree.Solves t18577 goal := N18577.conclusion
theorem solve18576 : AffineWireTree.Solves t18576 goal := AffineWireTree.combine t18576 l18576 goal solve18577 solve18578
theorem solve18575 : AffineWireTree.Solves t18575 goal := N18575.conclusion
theorem solve18574 : AffineWireTree.Solves t18574 goal := AffineWireTree.combine t18574 l18574 goal solve18575 solve18576
theorem solve18573 : AffineWireTree.Solves t18573 goal := AffineWireTree.combine t18573 l18573 goal solve18574 solve18581
theorem solve18572 : AffineWireTree.Solves t18572 goal := N18572.conclusion
theorem solve18571 : AffineWireTree.Solves t18571 goal := N18571.conclusion
theorem solve18570 : AffineWireTree.Solves t18570 goal := AffineWireTree.combine t18570 l18570 goal solve18571 solve18572
theorem solve18569 : AffineWireTree.Solves t18569 goal := N18569.conclusion
theorem solve18568 : AffineWireTree.Solves t18568 goal := AffineWireTree.combine t18568 l18568 goal solve18569 solve18570
theorem solve18567 : AffineWireTree.Solves t18567 goal := AffineWireTree.combine t18567 l18567 goal solve18568 solve18573
theorem solve18566 : AffineWireTree.Solves t18566 goal := AffineWireTree.combine t18566 l18566 goal solve18567 solve18594
theorem solve18565 : AffineWireTree.Solves t18565 goal := N18565.conclusion
theorem solve18564 : AffineWireTree.Solves t18564 goal := N18564.conclusion
theorem solve18563 : AffineWireTree.Solves t18563 goal := N18563.conclusion
theorem solve18562 : AffineWireTree.Solves t18562 goal := N18562.conclusion
theorem solve18561 : AffineWireTree.Solves t18561 goal := AffineWireTree.combine t18561 l18561 goal solve18562 solve18563
theorem solve18560 : AffineWireTree.Solves t18560 goal := AffineWireTree.combine t18560 l18560 goal solve18561 solve18564
theorem solve18559 : AffineWireTree.Solves t18559 goal := N18559.conclusion
theorem solve18558 : AffineWireTree.Solves t18558 goal := AffineWireTree.combine t18558 l18558 goal solve18559 solve18560
theorem solve18557 : AffineWireTree.Solves t18557 goal := AffineWireTree.combine t18557 l18557 goal solve18558 solve18565
theorem solve18556 : AffineWireTree.Solves t18556 goal := N18556.conclusion
theorem solve18555 : AffineWireTree.Solves t18555 goal := N18555.conclusion
theorem solve18554 : AffineWireTree.Solves t18554 goal := N18554.conclusion
theorem solve18553 : AffineWireTree.Solves t18553 goal := AffineWireTree.combine t18553 l18553 goal solve18554 solve18555
theorem solve18552 : AffineWireTree.Solves t18552 goal := AffineWireTree.combine t18552 l18552 goal solve18553 solve18556
theorem solve18551 : AffineWireTree.Solves t18551 goal := N18551.conclusion
theorem solve18550 : AffineWireTree.Solves t18550 goal := AffineWireTree.combine t18550 l18550 goal solve18551 solve18552
theorem solve18549 : AffineWireTree.Solves t18549 goal := N18549.conclusion
theorem solve18548 : AffineWireTree.Solves t18548 goal := AffineWireTree.combine t18548 l18548 goal solve18549 solve18550
theorem solve18547 : AffineWireTree.Solves t18547 goal := AffineWireTree.combine t18547 l18547 goal solve18548 solve18557
theorem solve18546 : AffineWireTree.Solves t18546 goal := N18546.conclusion
theorem solve18545 : AffineWireTree.Solves t18545 goal := N18545.conclusion
theorem solve18544 : AffineWireTree.Solves t18544 goal := N18544.conclusion
theorem solve18543 : AffineWireTree.Solves t18543 goal := N18543.conclusion
theorem solve18542 : AffineWireTree.Solves t18542 goal := AffineWireTree.combine t18542 l18542 goal solve18543 solve18544
theorem solve18541 : AffineWireTree.Solves t18541 goal := N18541.conclusion
theorem solve18540 : AffineWireTree.Solves t18540 goal := AffineWireTree.combine t18540 l18540 goal solve18541 solve18542
theorem solve18539 : AffineWireTree.Solves t18539 goal := AffineWireTree.combine t18539 l18539 goal solve18540 solve18545
theorem solve18538 : AffineWireTree.Solves t18538 goal := AffineWireTree.combine t18538 l18538 goal solve18539 solve18546
theorem solve18537 : AffineWireTree.Solves t18537 goal := N18537.conclusion
theorem solve18536 : AffineWireTree.Solves t18536 goal := N18536.conclusion
theorem solve18535 : AffineWireTree.Solves t18535 goal := N18535.conclusion
theorem solve18534 : AffineWireTree.Solves t18534 goal := N18534.conclusion
theorem solve18533 : AffineWireTree.Solves t18533 goal := AffineWireTree.combine t18533 l18533 goal solve18534 solve18535
theorem solve18532 : AffineWireTree.Solves t18532 goal := AffineWireTree.combine t18532 l18532 goal solve18533 solve18536
theorem solve18531 : AffineWireTree.Solves t18531 goal := N18531.conclusion
theorem solve18530 : AffineWireTree.Solves t18530 goal := AffineWireTree.combine t18530 l18530 goal solve18531 solve18532
theorem solve18529 : AffineWireTree.Solves t18529 goal := AffineWireTree.combine t18529 l18529 goal solve18530 solve18537
theorem solve18528 : AffineWireTree.Solves t18528 goal := N18528.conclusion
theorem solve18527 : AffineWireTree.Solves t18527 goal := AffineWireTree.combine t18527 l18527 goal solve18528 solve18529
theorem solve18526 : AffineWireTree.Solves t18526 goal := AffineWireTree.combine t18526 l18526 goal solve18527 solve18538
theorem solve18525 : AffineWireTree.Solves t18525 goal := N18525.conclusion
theorem solve18524 : AffineWireTree.Solves t18524 goal := N18524.conclusion
theorem solve18523 : AffineWireTree.Solves t18523 goal := N18523.conclusion
theorem solve18522 : AffineWireTree.Solves t18522 goal := AffineWireTree.combine t18522 l18522 goal solve18523 solve18524
theorem solve18521 : AffineWireTree.Solves t18521 goal := AffineWireTree.combine t18521 l18521 goal solve18522 solve18525
theorem solve18520 : AffineWireTree.Solves t18520 goal := AffineWireTree.combine t18520 l18520 goal solve18521 solve18526
theorem solve18519 : AffineWireTree.Solves t18519 goal := AffineWireTree.combine t18519 l18519 goal solve18520 solve18547
theorem solve18518 : AffineWireTree.Solves t18518 goal := AffineWireTree.combine t18518 l18518 goal solve18519 solve18566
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
    have v17512 : Valid t17512 x := by
      refine push_valid 38 t15748 ⟨negLinear l15748, true⟩ x v15748 ?_
      change 0 < evalLinear (negLinear l15748) x
      rw [evalLinear_neg, e15748]
      exact neg_pos.mpr (hneg 3409 (by decide))
    have e17512 : evalLinear l17512 x = signedMass w 3667 := eval_mask w 3667 l17512 (by decide +kernel)
    have v17513 : Valid t17513 x := by
      refine push_valid 38 t17512 ⟨l17512, false⟩ x v17512 ?_
      change 0 ≤ evalLinear l17512 x
      rw [e17512]
      exact hpos 3667 (by decide)
    have e17513 : evalLinear l17513 x = signedMass w 3207 := eval_mask w 3207 l17513 (by decide +kernel)
    have v17625 : Valid t17625 x := by
      refine push_valid 38 t17513 ⟨negLinear l17513, true⟩ x v17513 ?_
      change 0 < evalLinear (negLinear l17513) x
      rw [evalLinear_neg, e17513]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e17625 : evalLinear l17625 x = signedMass w 5767 := eval_mask w 5767 l17625 (by decide +kernel)
    have v18339 : Valid t18339 x := by
      refine push_valid 38 t17625 ⟨negLinear l17625, true⟩ x v17625 ?_
      change 0 < evalLinear (negLinear l17625) x
      rw [evalLinear_neg, e17625]
      exact neg_pos.mpr (hneg 5767 (by decide))
    have e18339 : evalLinear l18339 x = signedMass w 4827 := eval_mask w 4827 l18339 (by decide +kernel)
    have v18340 : Valid t18340 x := by
      refine push_valid 38 t18339 ⟨l18339, false⟩ x v18339 ?_
      change 0 ≤ evalLinear l18339 x
      rw [e18339]
      exact hpos 4827 (by decide)
    have e18340 : evalLinear l18340 x = signedMass w 1731 := eval_mask w 1731 l18340 (by decide +kernel)
    have v18518 : Valid t18518 x := by
      refine push_valid 38 t18340 ⟨negLinear l18340, true⟩ x v18340 ?_
      change 0 < evalLinear (negLinear l18340) x
      rw [evalLinear_neg, e18340]
      exact neg_pos.mpr (hneg 1731 (by decide))
    exact solve18518 x (fun j => hw.nonneg _) (weights_mass w hw) v18518
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 := W113Vega13.PhysicalCase.solution
