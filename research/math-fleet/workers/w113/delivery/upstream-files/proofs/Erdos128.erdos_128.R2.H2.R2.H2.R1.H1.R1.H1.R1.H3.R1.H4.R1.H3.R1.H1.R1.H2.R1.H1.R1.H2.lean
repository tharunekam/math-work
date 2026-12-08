import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
def t0 := roots 8 true
def l0 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1212 := AffineClosure.negative t0 l0
def l1212 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t1213 := AffineClosure.positive t1212 l1212
def l1213 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t1214 := AffineClosure.positive t1213 l1213
def l1214 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1215 := AffineClosure.positive t1214 l1214
def l1215 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t1216 := AffineClosure.positive t1215 l1215
def l1216 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t1472 := AffineClosure.negative t1216 l1216
def l1472 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t1473 := AffineClosure.positive t1472 l1472
def l1473 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1474 := AffineClosure.positive t1473 l1473
def l1474 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1542 := AffineClosure.negative t1474 l1474
def l1542 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t1543 := AffineClosure.positive t1542 l1542
def l1543 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t1544 := AffineClosure.positive t1543 l1543
def l1544 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t1545 := AffineClosure.positive t1544 l1544
def l1545 : Linear 13 := ![1,-1,-1,1,1,-1,1,1,-1,1,-1,1,1]
def t1546 := AffineClosure.positive t1545 l1545
def t1547 := AffineClosure.negative t1545 l1545
def t1548 := AffineClosure.negative t1544 l1544
def l1548 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,1,1,-1,-1]
def t1549 := AffineClosure.positive t1548 l1548
def l1549 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1550 := AffineClosure.positive t1549 l1549
def t1551 := AffineClosure.negative t1549 l1549
def l1551 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t1552 := AffineClosure.positive t1551 l1551
def t1553 := AffineClosure.negative t1551 l1551
def t1554 := AffineClosure.negative t1548 l1548
def l1554 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,1,-1,-1,1]
def t1555 := AffineClosure.positive t1554 l1554
def t1556 := AffineClosure.negative t1554 l1554
def t1557 := AffineClosure.negative t1543 l1543
def l1557 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,1]
def t1558 := AffineClosure.positive t1557 l1557
def t1559 := AffineClosure.negative t1557 l1557
def l1559 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t1560 := AffineClosure.positive t1559 l1559
def l1560 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1]
def t1561 := AffineClosure.positive t1560 l1560
def l1561 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t1562 := AffineClosure.positive t1561 l1561
def t1563 := AffineClosure.negative t1561 l1561
def t1564 := AffineClosure.negative t1560 l1560
def t1565 := AffineClosure.negative t1559 l1559
def t1566 := AffineClosure.negative t1542 l1542
def l1566 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1567 := AffineClosure.positive t1566 l1566
def l1567 : Linear 13 := ![-1,-1,1,1,1,-1,-1,-1,1,-1,1,1,-1]
def t1568 := AffineClosure.positive t1567 l1567
def l1568 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t1569 := AffineClosure.positive t1568 l1568
def t1570 := AffineClosure.negative t1568 l1568
def t1571 := AffineClosure.negative t1567 l1567
def l1571 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t1572 := AffineClosure.positive t1571 l1571
def l1572 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,1,-1,1,1,-1]
def t1573 := AffineClosure.positive t1572 l1572
def l1573 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,-1,1,-1,1,1]
def t1574 := AffineClosure.positive t1573 l1573
def l1574 : Linear 13 := ![1,1,1,-1,1,-1,-1,-1,-1,-1,-1,1,-1]
def t1575 := AffineClosure.positive t1574 l1574
def l1575 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t1576 := AffineClosure.positive t1575 l1575
def t1577 := AffineClosure.negative t1575 l1575
def l1577 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,1,-1,-1,1,-1]
def t1578 := AffineClosure.positive t1577 l1577
def t1579 := AffineClosure.negative t1577 l1577
def l1579 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t1580 := AffineClosure.positive t1579 l1579
def t1581 := AffineClosure.negative t1579 l1579
def t1582 := AffineClosure.negative t1574 l1574
def l1582 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t1583 := AffineClosure.positive t1582 l1582
def t1584 := AffineClosure.negative t1582 l1582
def t1585 := AffineClosure.negative t1573 l1573
def t1586 := AffineClosure.negative t1572 l1572
def t1587 := AffineClosure.negative t1571 l1571
def l1587 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,-1,1,-1]
def t1588 := AffineClosure.positive t1587 l1587
def t1589 := AffineClosure.negative t1587 l1587
def l1589 : Linear 13 := ![1,-1,1,-1,-1,1,-1,-1,1,-1,-1,1,-1]
def t1590 := AffineClosure.positive t1589 l1589
def t1591 := AffineClosure.negative t1589 l1589
def t1592 := AffineClosure.negative t1566 l1566
def l1592 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t1593 := AffineClosure.positive t1592 l1592
def l1593 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t1594 := AffineClosure.positive t1593 l1593
def l1594 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t1595 := AffineClosure.positive t1594 l1594
def l1595 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t1596 := AffineClosure.positive t1595 l1595
def t1597 := AffineClosure.negative t1595 l1595
def t1598 := AffineClosure.negative t1594 l1594
def t1599 := AffineClosure.negative t1593 l1593
def l1599 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t1600 := AffineClosure.positive t1599 l1599
def t1601 := AffineClosure.negative t1599 l1599
def l1601 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t1602 := AffineClosure.positive t1601 l1601
def t1603 := AffineClosure.negative t1601 l1601
def l1603 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1604 := AffineClosure.positive t1603 l1603
def t1605 := AffineClosure.negative t1603 l1603
def l1605 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t1606 := AffineClosure.positive t1605 l1605
def t1607 := AffineClosure.negative t1605 l1605
def t1608 := AffineClosure.negative t1592 l1592
def l1608 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1609 := AffineClosure.positive t1608 l1608
def l1609 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t1610 := AffineClosure.positive t1609 l1609
def l1610 : Linear 13 := ![-1,-1,1,-1,1,1,1,-1,1,-1,-1,-1,1]
def t1611 := AffineClosure.positive t1610 l1610
def l1611 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t1612 := AffineClosure.positive t1611 l1611
def t1613 := AffineClosure.negative t1611 l1611
def l1613 : Linear 13 := ![-1,1,-1,1,1,1,1,-1,1,1,-1,-1,-1]
def t1614 := AffineClosure.positive t1613 l1613
def t1615 := AffineClosure.negative t1613 l1613
def l1615 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t1616 := AffineClosure.positive t1615 l1615
def t1617 := AffineClosure.negative t1615 l1615
def l1617 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1618 := AffineClosure.positive t1617 l1617
def t1619 := AffineClosure.negative t1617 l1617
def t1620 := AffineClosure.negative t1610 l1610
def t1621 := AffineClosure.negative t1609 l1609
def l1621 : Linear 13 := ![1,1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1]
def t1622 := AffineClosure.positive t1621 l1621
def l1622 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,1]
def t1623 := AffineClosure.positive t1622 l1622
def t1624 := AffineClosure.negative t1622 l1622
def l1624 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t1625 := AffineClosure.positive t1624 l1624
def t1626 := AffineClosure.negative t1624 l1624
def t1627 := AffineClosure.negative t1621 l1621
def t1628 := AffineClosure.negative t1608 l1608
def l1628 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t1629 := AffineClosure.positive t1628 l1628
def t1630 := AffineClosure.negative t1628 l1628
def l1630 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,-1,1]
def t1631 := AffineClosure.positive t1630 l1630
def l1631 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t1632 := AffineClosure.positive t1631 l1631
def t1633 := AffineClosure.negative t1631 l1631
def t1634 := AffineClosure.negative t1630 l1630
end W113Vega13.C08

namespace W113Vega13.C08.N1546
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1546
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1546.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1beec,0x110010000211,[.raw 2 0x35f7ff5 10 0x133020137012f012c06]⟩,⟨2,0x2be10,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x1a161,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,82546,0x211011000011,[.raw 2 0x3d75ff5 8 0x13102012e020c04]⟩,⟨2,0x20fe4,0x1000120111100,[.raw 2 0x1fdf55f 27 0x193819371933192e322d012b01260196240a192818019615013102]⟩,⟨2,50117,0x100100111200,[.raw 2 0x37df57f 10 0x12e0201370131012f06]⟩,⟨2,0x24a4c,0x1101101210001,[.raw 2 0x175ddfd 19 0x32b022a012919250a13141214117d0f013502]⟩,⟨2,301,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013302]⟩,⟨2,0x2c24f,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1546.length) := [(1088,0,0),(1560,0,1),(672,0,2),(1679,0,3),(2364,0,4),(1698,0,5),(1214,0,6),(914,0,7),(1281,0,8),(1260,0,9),(1996,0,10),(2370,0,11),(1673,0,12),(1405,1,1),(1671,1,2),(932,1,3),(922,1,4),(1715,1,5),(1046,1,6),(591,1,7),(1354,1,8),(1369,1,9),(2036,1,10),(3102,1,11),(1172,1,12),(36025,1,36),(1116,2,2),(1986,2,3),(1009,2,4),(1932,2,5),(1650,2,6),(1900,2,7),(1497,2,8),(1491,2,9),(1795,2,10),(1377,2,11),(1965,2,12),(1344,3,3),(1804,3,4),(1772,3,5),(1125,3,6),(2451,3,7),(775,3,8),(778,3,9),(1602,3,10),(834,3,11),(1956,3,12),(0x4ef0f,3,13),(0x41f08,3,25),(0x1fb80,3,32),(0xd1853,3,37),(42648,3,38),(0x852a0,3,44),(0x12028c,3,49),(0x1cc432,3,53),(1007,4,4),(1705,4,5),(1434,4,6),(1409,4,7),(1318,4,8),(1287,4,9),(1352,4,10),(2230,4,11),(2582,4,12),(0x1d443d,4,36),(612,5,5),(1522,5,6),(1854,5,7),(1311,5,8),(1281,5,9),(1791,5,10),(1171,5,11),(2231,5,12),(1385,6,6),(1718,6,7),(2803,6,8),(2816,6,9),(758,6,10),(1008,6,11),(1315,6,12),(711,7,7),(2391,7,8),(2405,7,9),(1525,7,10),(1599,7,11),(297,7,12),(1444,8,8),(2913,8,9),(1035,8,10),(591,8,11),(536,8,12),(1447,9,9),(1056,9,10),(638,9,11),(500,9,12),(877,10,10),(1910,10,11),(714,10,12),(0x1db03c,10,36),(537,11,11),(2276,11,12),(1678,12,12),(0x26e08,12,43),(0x427f40,12,53),(0x2c35b9,12,54),(0xa7d24,12,55),(0x53f30,12,56),(0x1c956,13,47),(28347,16,29),(6748,16,43),(55224,16,53),(0x47f58,16,55),(0x3f8d4,18,56),(0x2f3c5,20,55),(0x27240,22,56),(21699,24,29),(0x7fe92,24,36),(98608,24,52),(0xf312b,24,53),(0x281e2,28,36),(0xa6dc6,29,36),(0x4526e,29,44),(15388,29,49),(40755,29,52),(0x1358b7,29,53),(0x705a6,29,56),(0x1ba5a,31,36),(0x30e0e,33,36),(50101,36,43),(0xd3cc4,36,46),(0x26a430,36,51),(0x119af4,36,53),(0x47634,36,56),(2070,37,43),(14638,38,52),(1221,40,43),(5056,40,53),(17153,40,54),(3701,40,55),(9536,40,56),(2683,42,52),(48272,43,44),(8335,43,49),(16408,43,56),(0x268fd,44,50),(0x13af59,44,55),(0x1b56d0,45,53),(0x2094c,46,52),(0x116ee8,47,49),(0x111016,47,53),(0xe848d,47,56),(39565,49,50),(0x1f638,49,55),(0x3049e,50,52),(0x1bcf6,50,56),(0x5c4ea,51,52),(0x3e673,51,53),(0x45b40,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(242,![14,11,10,-12,-11,-14,-10,12,-7,-7,5,-7,40]),(15338,![1,0,-1,3,2,0,-2,-3,-3,-3,1,4,1]),(452,![15,5,-6,33,16,0,-19,-34,-34,-34,10,40,11]),(200,![25,-5,-29,-6,29,13,-40,21,-8,-8,-17,-25,-10]),(79,![33,-5,-26,13,-27,-2,39,40,-15,-15,-17,8,30]),(1109,![4,40,-2,-14,6,-20,1,4,-8,-8,22,-16,14]),(1331,![2,-1,-5,-15,23,2,10,-27,11,11,-28,-3,40]),(25,![23,8,5,-9,-23,11,0,-2,7,7,-40,12,-1]),(722,![9,7,-10,-20,7,7,-7,38,-7,-7,-9,-40,-7]),(19911,![3,-4,-3,3,3,2,1,0,-3,-3,-2,1,-1]),(1244,![4,0,3,5,-39,-13,22,35,-11,-11,22,23,-40]),(47498,![4,-1,-2,-2,0,2,0,1,-1,-1,-4,0,0]),(76,![17,38,6,-17,7,-7,-30,-15,-31,-31,17,8,40]),(1271,![1,11,-5,10,17,6,-29,20,-7,-7,8,-40,-29]),(481,![14,40,-20,-36,-6,-17,11,-8,14,14,12,13,-38])]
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
theorem conclusion : AffineWireTree.Solves t1546 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1546

namespace W113Vega13.C08.N1547
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1547
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1547.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xf0b287f,0x211011000011,[.raw 2 0x3d75ff5 8 0x13102012e020c04]⟩,⟨2,0xcce106c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0xe918285,0x110010000211,[.raw 2 0x35f7ff5 10 0x133020137012f012c06]⟩,⟨2,0xad4c5,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x1a8fbe,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,0xe828db,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x504448a,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013302]⟩,⟨2,0x1e2adac,0x100100111200,[.raw 2 0x37df57f 10 0x12e0201370131012f06]⟩,⟨2,0x990bc5,0x1101101210001,[.raw 2 0x175ddfd 19 0x32b022a012919250a13141214117d0f013502]⟩,⟨2,0x8a28339,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1547.length) := [(0x28f70,0,0),(0x5121d,0,1),(0x5163d,0,2),(0x5168b,0,3),(0x51a26,0,4),(0x516a0,0,5),(0x512b1,0,6),(0x5173d,0,7),(0x513d4,0,8),(0x513bb,0,9),(0x51239,0,10),(0x51636,0,11),(0x5183d,0,12),(0x28e25,1,1),(0x516df,1,2),(0x516d9,1,3),(0x514ea,1,4),(0x51760,1,5),(0x516fe,1,6),(0x51927,1,7),(0x51721,1,8),(0x5169c,1,9),(0x519ac,1,10),(0x513e1,1,11),(0x51a71,1,12),(0xa0f15792,1,49),(0x28b72,2,2),(0x516d2,2,3),(0x51620,2,4),(0x515db,2,5),(0x516f2,2,6),(0x51710,2,7),(0x51709,2,8),(0x516c1,2,9),(0x5179a,2,10),(0x51753,2,11),(0x514d8,2,12),(0x28b50,3,3),(0x50c83a60,3,4),(0x516bb,3,5),(0x5169e,3,6),(0x516c2,3,7),(0x51692,3,8),(0x516bc,3,9),(0x516cc,3,10),(0x516af,3,11),(0x516c2,3,12),(0x831bc492,3,15),(0xfdf39e9,3,24),(0x2fab7d4e,3,25),(0xb2504dc,3,26),(0x105a362,3,38),(0xa5df5a2e,3,39),(0x7d763b,3,41),(0x5c6d279,3,43),(0x7359cb69,3,44),(0x50d51183,3,46),(0x157d1b6,3,55),(0x2dc2be06,3,56),(0x28c94,4,4),(0x51714,4,5),(0x5150b,4,6),(0x51637,4,7),(0x5151d,4,8),(0x5152e,4,9),(0x514ba,4,10),(0x515e5,4,11),(0x518f3,4,12),(0x28b5b,5,5),(0x5174b,5,6),(0x5166d,5,7),(0x5171e,5,8),(0x5174c,5,9),(0x51691,5,10),(0x516dc,5,11),(0x515a1,5,12),(0x28c3b,6,6),(0x51660,6,7),(0x518ab,6,8),(0x518c6,6,9),(0x517ec,6,10),(0x5171f,6,11),(0x515c6,6,12),(0x11721052,6,52),(0x28b83,7,7),(0x515b0,7,8),(0x515c4,7,9),(0x51718,7,10),(0x515b9,7,11),(0x51926,7,12),(0x88918dbb,7,56),(0x28c31,8,8),(0x5187e,8,9),(0x51705,8,10),(0x517c2,8,11),(0x51468,8,12),(0x28c59,9,9),(0x51722,9,10),(0x517d3,9,11),(0x514b2,9,12),(0x28d00,10,10),(0x515dd,10,11),(0x51884,10,12),(0x28c56,11,11),(0x513fb,11,12),(0x500fb21,11,43),(0x23bdd72b,12,12),(0xd8b25098,12,45),(0x8a41fe36,12,46),(0x15e9afc7b,12,54),(0x312b8f1b,12,55),(0x818de4,13,43),(0x12cbf0c4,13,56),(0x1234791,15,36),(0x13b002c,16,25),(0x15fec71,16,43),(0x1180ca7c,16,55),(0x3c25b2d,23,24),(0x13485860,24,25),(0x8eac070,24,36),(0x2cc607d6,24,49),(0x17116dcb,24,56),(0xb00c8df,25,29),(0xfa66a0,25,40),(0xfc6dfa,25,43),(0xd445ffe,25,56),(0x2f21cdc1,28,36),(0x1eccd856,29,36),(0x24562dd6,31,49),(0x862536,31,52),(0x254469b,31,56),(0x1b40d3d,36,38),(0x9fabc4b,36,39),(0x1396697,36,40),(0x420999e,36,43),(0x449e33ec,36,47),(0xae29e961,36,51),(0x7c759667,36,53),(0x6c4aede6,36,56),(0x1493303,40,51),(0xa6f122,43,45),(0x159a110,43,49),(0x5e3cdb,43,51),(0xbfaf5c,43,53),(0xde09fb2,44,52),(0xc77ec4e,45,56),(0x8b821648,46,56),(0x9ada3eb3,47,49),(0x780735a3,47,53),(0x2e79af0f,48,52),(0x5f6348b,49,49),(0x124eea7e,49,52),(0x3bb21fa8,49,53),(0xa5ea7dd,51,56),(0x1c947afe,52,53),(0xe509e94,53,53),(0x29cf2e7f,53,56),(0x23d00af3,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(39332,![27,16,11,0,-23,16,-9,-14,2,2,-40,19,-1]),(0xdf9e30,![2,-1,-1,0,-2,0,-2,4,2,2,-1,-4,0]),(0x4b39f,![18,32,-21,0,10,-21,17,1,3,3,3,4,-40]),(0x31061f3,![1,0,-2,0,0,3,0,-3,-3,-3,1,4,2]),(0x9ac23,![8,27,27,0,-40,-4,4,-24,14,14,-22,13,23]),(0x4758e9a,![4,-1,1,0,0,-1,-2,1,-1,-1,-2,0,0]),(0x1361de,![40,-13,6,0,3,-11,-18,8,-10,-10,-17,-1,5]),(0x6d744,![0,40,-6,0,6,-2,-8,20,-13,-13,12,-27,34]),(0x15b1af,![0,3,6,0,-4,12,17,-40,-13,-13,-5,24,1]),(0x630dd,![40,-29,-10,0,34,2,-22,-1,-23,-23,-14,-2,6]),(0x3d0a7,![17,15,-17,0,6,6,10,-3,18,18,-40,-1,-26]),(0xb58d88b,![3,1,-1,0,-1,-4,1,1,-1,-1,3,3,-3])]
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
theorem conclusion : AffineWireTree.Solves t1547 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1547

namespace W113Vega13.C08.N1550
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1550
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1550.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x2d117,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x518f5,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,83162,0x211011000011,[.raw 2 0x3d75ff5 8 0x13102012e020c04]⟩,⟨2,0x25f93,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,10235,0x1010010001112,[.raw 2 0x1df7f57 11 0x13902192c012b012a1907]⟩,⟨2,0x2e9a7,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,41508,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1550.length) := [(14089,0,0),(27520,0,1),(27408,0,2),(27468,0,3),(26601,0,4),(27351,0,5),(26724,0,6),(27009,0,7),(27057,0,8),(26987,0,9),(26692,0,10),(26994,0,11),(27159,0,12),(13916,1,1),(27114,1,2),(25418,1,3),(29745,1,4),(26501,1,5),(26670,1,6),(27197,1,7),(26813,1,8),(26851,1,9),(27098,1,10),(26358,1,11),(26883,1,12),(13746,2,2),(26070,2,3),(27697,2,4),(26939,2,5),(27448,2,6),(28023,2,7),(27631,2,8),(27717,2,9),(26790,2,10),(26262,2,11),(27257,2,12),(14042,3,3),(26441,3,4),(29185,3,5),(25696,3,6),(27703,3,7),(27305,3,8),(27341,3,9),(26926,3,10),(27724,3,11),(28709,3,12),(1182,3,40),(19160,3,43),(14216,4,4),(26488,4,5),(26303,4,6),(26134,4,7),(26130,4,8),(26080,4,9),(27797,4,10),(27429,4,11),(26662,4,12),(13731,5,5),(28033,5,6),(26622,5,7),(27228,5,8),(27254,5,9),(27803,5,10),(28471,5,11),(27120,5,12),(13462,6,6),(29073,6,7),(28268,6,8),(28258,6,9),(26466,6,10),(26008,6,11),(28285,6,12),(0x51113,6,50),(0x21a931,6,52),(0x5754f9,6,55),(0x479cf5,6,56),(13794,7,7),(27988,7,8),(27964,7,9),(27341,7,10),(27243,7,11),(26710,7,12),(14013,8,8),(28037,8,9),(27118,8,10),(27023,8,11),(27337,8,12),(14004,9,9),(27104,9,10),(27019,9,11),(27307,9,12),(13702,10,10),(27406,10,11),(27797,10,12),(13907,11,11),(28199,11,12),(13445,12,12),(58239,12,43),(0x65502,12,50),(0x2ec2c3,12,52),(69984,13,25),(0x55baa,13,57),(69126,15,57),(0x111c26,17,52),(0x5adb8,20,57),(0x5c05d,21,36),(0x385d4,21,52),(0x4339b,23,36),(0x2955f,23,52),(0x298ab,23,56),(0x415dc,23,57),(4108,24,40),(35100,24,49),(0x493ea,24,52),(0x64bf5,24,53),(0x17ee99,24,55),(0x2bc63,24,56),(16379,24,57),(0x18ffc,25,29),(0x1c07cf,25,36),(13991,25,43),(0x32563,25,49),(0x60a1f,25,52),(0x7a1a5,25,55),(0xa4332,25,56),(0x21b44,25,57),(0xab189,26,36),(50489,27,36),(7816,27,49),(0x3e567,28,36),(25164,28,57),(0x25a48d,29,36),(0x228baf,29,44),(0x19f35,29,45),(0x3062f,29,49),(0xcbfa1,29,53),(0x110198,29,55),(0x917b1,29,57),(0xb5d7a,30,57),(95264,31,53),(0x83c92,33,36),(0x1c1659,35,52),(98864,36,38),(0x183633,36,39),(53492,36,41),(89303,36,52),(0xa5656,37,56),(216,38,43),(37644,38,50),(0x6f284,39,53),(73477,39,57),(2864,40,43),(47005,40,46),(31833,40,53),(27216,40,57),(31476,42,52),(14260,43,45),(51016,43,52),(0x41e4d,45,56),(0x1dc0e0,46,53),(0xf365f,47,49),(0x969dd,47,55),(0xcfe85,49,49),(0xe0757,49,55),(64955,49,56),(0x3b79f,52,56),(0x11a334,52,57),(0x8bf6e,53,53),(62019,53,55),(54783,53,56),(0x2342c1,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(43961,![0,1,3,-3,-3,-2,4,3,3,3,-2,-4,-1]),(188,![3,-10,-32,34,28,22,-40,-34,-29,-29,16,35,10]),(673,![19,-37,-7,33,-40,20,6,8,12,12,-10,7,11]),(508,![4,10,11,32,-4,-26,40,-23,-3,-3,16,20,-27])]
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
theorem conclusion : AffineWireTree.Solves t1550 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1550

namespace W113Vega13.C08.N1552
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1552
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1552.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xa97f17add9aaff7578,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x8a2e8f5c5f388794a,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020c04012c02]⟩,⟨2,0x287aa57da1111dc100,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x84497fe386ddc77eca,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x6c6881b88b52b860a,0x211011000011,[.raw 2 0x3d75ff5 8 0x13102012e020c04]⟩,⟨2,0x4321ac80d5433514d2,0x1011010000211,[.raw 2 0x1d77ff5 8 0x12f02012e020604]⟩,⟨2,0x3a0e5440066dea4c80,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,0x404976e42946f54974,0x110021001011,[.raw 2 0x35fdf75 32 0x13a0201963919361933642f322d032b012a02260196240a194618140e01c819]⟩,⟨2,0x1d22c0d9559c9ca91e,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x4b61eac9604d78542a,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x2b2d6d0b56e0f77734,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x8175cf51fda9640ec,0x1100101210011,[.raw 2 0x17dddf5 31 0x1e3a1439193605331930052e012b78243223042004192813780c7d1b013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1552.length) := [(0x4221809d4dc074e748,3,40),(0x3d59673e1062fd37418,12,17),(0x4be3c6ba7edae42d20,12,18),(0xffd29b431226db62f8,12,43),(0x4202e6bf53f3efa006,12,46),(0xecd6ea6636ea6b7fac,12,54),(0x1b74a39c12c1f117a8,13,36),(0x811c676ba5da61ccea,13,47),(0x389ed6d716155d7338,13,52),(0x40af358513aa1fab54,13,55),(0x1d54c2e9947f3d75ea8,13,58),(0x69604145f7c724cc24,14,29),(0x877e7574c7649418,14,52),(0xcf1f8b43422503e10a,17,52),(0x343bca2e5ff3f9bed6,17,57),(0xaa79059c3f27fd2056,19,52),(0x156f9b2dd9d4163e67c,20,36),(0xa112efed783f83bcc6,20,47),(0x5a9748ee23ddfe40d2,20,55),(0x669a00cd140c4e6f4e,20,58),(0x48948a66fabb36dc90,21,58),(0x2b438c4582a467564,23,25),(0xc796ca4ace2c9b7616,23,56),(0x32414730eade50381c,24,25),(0x7fe735b983a5ad0830,24,29),(0x4a52886ad23ab04608,24,36),(0x1b4c8cc880ce34e1ba,24,45),(0x25c2342cc78609a5fd8,24,47),(0x9d203e77f8d12f6db6,24,55),(0x30e068d9f612f2ba0,25,25),(0x185861ff8a3c8688fbc,25,36),(0x2208a5039eefe4c0e7c,25,47),(0x352e5217c841a8a814,25,52),(0x4393f064b31e4eba9e,25,55),(0x7108b580b56bf8a0ae,25,56),(0x15b0922892077469918,26,36),(0x146d4ebba3f9f14110c,27,36),(0x17f23889fed3a09d78,27,52),(0xb6157fb19ec122ca06,27,58),(0x47e3af36a13be72f10,29,29),(0x671b9b8535e71e116c,29,31),(0x74fca4dd0c85b95a0,29,38),(0x2b8a62a7e43ad9a088,29,52),(0x17b9c725561741c4f56,29,53),(0x1b7b11e7087a911948,29,54),(0x15d390b5629c1c66d6,29,58),(0x140c4710ccd903a9aa8,30,36),(0x7b17ff59c722dd3a6c,31,36),(0x57ad43ffc2e61a5c24,31,53),(0x3b2717e9c44e408ec4,31,55),(0x3b29f870a81b4bc30,31,58),(0x3ca1d0d8a7039a6f6e,33,55),(0x4237e931d544a5b136,36,38),(0x31f8c268fc21b87152,36,41),(0xb7a98e5762e4b58aee,36,43),(0x3fe3c0d5dc7d910cc3,38,53),(0x8221bf88af9327021,38,55),(0x945107a70104d8a70,38,56),(0x239f7897f84f3cbcec9,39,53),(0x171de2048d7d63a11a,40,54),(0x611215c23b5841b72,40,56),(0x2f1823002a28adf3f,43,43),(0x278bdff2e878785af,43,44),(0x2137190f5855eae16a,43,45),(0x355536a2293ca07864,43,52),(0x3cf62b42981331c345,43,55),(0x306c7112378eb36e15,43,56),(0x709dd66bee88caa851,43,57),(0x34b5abc7dfa0c84425,43,58),(0x692ee10a35913744b25,45,54),(0x504b17c7c6e521f46d,45,55),(0xc3b0238a0c9566c984,47,47),(0x1e94df7f617ae4a7625,47,49),(0x11fa639e36407e9e0a9,47,55),(0x14479887c37c0aef829,47,58),(0x7de33097fed6de2f9d,50,57),(0x25c7f95e056a0a6628d,52,57),(0x831a33511d7680cc02,53,53),(0x991d223ab4705e8048,57,57)]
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
theorem conclusion : AffineWireTree.Solves t1552 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1552

namespace W113Vega13.C08.N1553
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1553
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1553.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3be3d,0x110010000211,[.raw 2 0x35f7ff5 10 0x13302013a0206020306]⟩,⟨2,0x30003,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,20296,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020c04012c02]⟩,⟨2,63094,0x210010001111,[.raw 2 0x3df7f55 10 0x1330203040139020c04]⟩,⟨2,43875,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x1afe6,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x27875,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,342,0x1011011000211,[.raw 2 0x1d75ff5 8 0x12f020604012e02]⟩,⟨2,13745,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,0x2337d,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1553.length) := [(905,0,0),(2228,0,1),(1649,0,2),(2073,0,3),(1668,0,4),(1724,0,5),(1482,0,6),(2237,0,7),(1916,0,8),(1945,0,9),(2268,0,10),(2158,0,11),(2053,0,12),(1783,1,1),(545,1,2),(1881,1,3),(2428,1,4),(2232,1,5),(1342,1,6),(2009,1,7),(1824,1,8),(1843,1,9),(1434,1,10),(1166,1,11),(1995,1,12),(1239,2,2),(1801,2,3),(2289,2,4),(2579,2,5),(1662,2,6),(1361,2,7),(1581,2,8),(1607,2,9),(1463,2,10),(1963,2,11),(1782,2,12),(0x8041c4,2,36),(912,3,3),(1992,3,4),(1820,3,5),(1881,3,6),(1831,3,7),(1848,3,8),(1863,3,9),(1846,3,10),(1876,3,11),(1826,3,12),(0x15aaf9,3,32),(0x1e8ff4,3,37),(0x18c1f,3,40),(41489,3,43),(63727,3,48),(0x477a7,3,50),(0x5b57b3,3,55),(621,4,4),(804,4,5),(3240,4,6),(2541,4,7),(2359,4,8),(2350,4,9),(2720,4,10),(1638,4,11),(1892,4,12),(404,5,5),(3157,5,6),(2112,5,7),(2407,5,8),(2389,5,9),(2630,5,10),(2228,5,11),(1809,5,12),(560,6,6),(1002,6,7),(1484,6,8),(1459,6,9),(1090,6,10),(1578,6,11),(1847,6,12),(0xa4129,6,29),(0x26c31b,6,45),(0x5fa24,6,54),(0x223b9d,6,55),(828,7,7),(1581,7,8),(1603,7,9),(1705,7,10),(1993,7,11),(1924,7,12),(0x2ff6b,7,56),(880,8,8),(1724,8,9),(1442,8,10),(1765,8,11),(1878,8,12),(866,9,9),(1417,9,10),(1730,9,11),(1906,9,12),(578,10,10),(1468,10,11),(1813,10,12),(1007,11,11),(1846,11,12),(953,12,12),(0x7c84f,12,17),(0x1c29a,12,43),(0x3ac4a1,12,52),(0x36c1ce,12,54),(0x1a8e7,13,29),(7904,13,43),(0x7ae28,13,47),(0x2f5cd,13,53),(0x27fff,13,56),(78028,14,52),(71671,17,52),(0x8d33a,20,53),(7052,21,53),(0x1bf11,22,36),(0x42a6e,24,45),(0x5f522,24,50),(0x77009,24,52),(0x820f6,24,56),(74852,25,55),(0x637e8,25,56),(0x18ce6,26,36),(0x1cd58,27,53),(0x1c3c7,29,36),(2796,29,38),(0xca852,29,44),(0x60c7b,29,53),(0x4b43b,29,57),(0x32bce,31,53),(0x93410,33,45),(0x42b21,34,36),(0x1070be,36,39),(0x1f1e0,36,41),(26960,36,42),(0x38fa3,36,43),(0x338a5d,36,55),(0xccf4f,36,56),(0x421e2,36,58),(0x3d481,37,53),(176,38,43),(8668,38,45),(24848,38,47),(5899,38,50),(1474,38,53),(73387,43,44),(63282,43,45),(216,43,49),(0x1c8a8,43,55),(0xc6fa9,44,47),(0xafbe7,45,45),(0x3a467,45,47),(0x79704,45,56),(0x6c7f4,45,58),(0x1260e2,46,52),(0xcc709,46,56),(0x35bf76,47,55),(0x298b2,47,57),(0x80bf6,48,52),(0xfcd3f,49,54),(0xa2ea4,50,55),(0x8cd27,52,54),(31343,53,53),(0x88198,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(392,![3,40,-25,0,3,-1,-4,-2,5,5,-2,-2,0]),(18,![36,36,-40,0,-12,5,-34,31,10,10,-28,-30,23]),(852,![25,-1,-6,0,-1,-12,22,33,-1,-1,-9,-40,0]),(2108,![29,17,-20,0,20,-19,10,29,-6,-6,0,-40,0]),(1943,![4,-18,-18,0,36,40,-37,-14,-16,-16,-31,-12,0]),(58,![34,-5,-16,0,-21,-15,-40,17,-8,-8,8,33,0])]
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
theorem conclusion : AffineWireTree.Solves t1553 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1553

namespace W113Vega13.C08.N1555
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1555
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1555.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x4077d,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x29dc7,0x110010000211,[.raw 2 0x35f7ff5 10 0x1330201390206020306]⟩,⟨2,0x1f4e3,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,51807,0x110011000211,[.raw 2 0x35f5ff5 8 0x130020139020304]⟩,⟨2,23384,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x1b5ba,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,0x3c879,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,1072,0x1101101010021,[.raw 2 0x175ddfd 8 0x138020904013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1555.length) := [(2224,0,0),(4993,0,1),(5232,0,2),(5296,0,3),(4362,0,4),(4978,0,5),(5854,0,6),(5868,0,7),(5460,0,8),(5465,0,9),(5702,0,10),(5269,0,11),(5313,0,12),(2875,1,1),(5013,1,2),(5171,1,3),(4755,1,4),(5157,1,5),(4981,1,6),(5131,1,7),(5319,1,8),(5338,1,9),(4927,1,10),(4914,1,11),(5244,1,12),(2571,2,2),(5052,2,3),(5398,2,4),(5428,2,5),(4720,2,6),(4610,2,7),(4915,2,8),(4854,2,9),(4726,2,10),(5179,2,11),(5247,2,12),(0x706c5,3,3),(5172,3,4),(5057,3,5),(5022,3,6),(5092,3,7),(5035,3,8),(5065,3,9),(0x6f00f4,3,10),(5031,3,11),(0x4ba0a3,3,12),(0x49900,3,32),(0x1b3847,3,35),(49446,3,40),(779,3,43),(0x32897,3,47),(0x146e26,3,49),(0x15bfca,3,50),(0x1d22ec,3,55),(2171,4,4),(5390,4,5),(5830,4,6),(4862,4,7),(5109,4,8),(5016,4,9),(5618,4,10),(6305,4,11),(5557,4,12),(2301,5,5),(5220,5,6),(5174,5,7),(5113,5,8),(5156,5,9),(5332,5,10),(4933,5,11),(5137,5,12),(2230,6,6),(5175,6,7),(4975,6,8),(4995,6,9),(4596,6,10),(4371,6,11),(4588,6,12),(0x3cc9b,6,13),(0x9937b,6,29),(0x20af37,6,53),(0xe64ae,6,55),(0x58358,6,56),(2844,7,7),(5083,7,8),(5122,7,9),(4970,7,10),(4605,7,11),(5097,7,12),(2526,8,8),(5057,8,9),(4938,8,10),(4977,8,11),(5041,8,12),(2551,9,9),(4959,9,10),(4978,9,11),(5082,9,12),(2358,10,10),(4801,10,11),(4649,10,12),(4217,10,38),(0x28e00e,10,53),(2371,11,11),(4412,11,12),(2761,12,12),(89479,12,43),(0x13f56f,12,46),(0x61d5b,12,51),(0xf4144,12,55),(7694,13,43),(0x6cd09,13,53),(0x2769d,14,36),(0x23739,14,52),(0x44fff,20,53),(0x8b7da,21,36),(11149,23,43),(0x27cec,24,29),(0x96495,24,36),(16105,24,40),(6604,24,43),(0x3fdda,24,45),(0xb3cf1,24,47),(0x1f291,24,52),(0x2c9d6,27,36),(2899,29,38),(54612,29,45),(0x91ca9,29,56),(0x58db7,31,36),(0x1ee70,31,52),(0x3bafc,32,36),(40428,33,45),(0x1bd5d,33,53),(25541,36,38),(0x22e24,36,43),(0x7ba84,36,47),(0x140bcb,36,51),(0x7a74b,36,53),(0x1fba14,36,55),(140,38,43),(5956,38,45),(0x1a5e0,38,47),(59573,38,50),(66295,38,52),(48493,38,53),(0x1d8388,39,53),(9663,40,55),(55940,40,56),(73192,43,45),(34299,43,49),(80646,43,55),(14990,43,56),(97882,45,47),(58712,45,53),(0xf665e,45,56),(0x2382c,46,52),(0x430e0d,47,49),(0x2c7d28,47,53),(0x16a9d0,47,55),(0x1df816,47,56),(0xcf214,50,55),(0x12f937,50,56),(0x30791,51,52),(0x33e7d,52,55),(0x99b4e,52,56),(0x1758c9,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(631,![18,-3,-23,0,-22,40,-12,-12,-10,-10,-20,16,3]),(1504,![33,8,-24,0,-17,-7,14,40,7,7,0,-28,0]),(705,![11,-8,-5,0,40,4,-33,-3,-1,-1,-21,-31,-18]),(10474,![4,-14,-11,0,2,-4,7,2,-2,-2,13,16,-40]),(790,![0,40,-11,0,-4,-9,-8,-16,11,11,-3,4,-13])]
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
theorem conclusion : AffineWireTree.Solves t1555 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1555

namespace W113Vega13.C08.N1556
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1556
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1556.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x43abf318ddc6d1148,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x13c1f5f0669cc0278,0x1011010000211,[.raw 2 0x1d77ff5 8 0x12f02012e020604]⟩,⟨2,0x1a607efa346878d08,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x1d4363e875f16afc0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0xee965f67ba833468,0x211011000011,[.raw 2 0x3d75ff5 8 0x13102012e020c04]⟩,⟨2,0x1d961948b1b6e9c2c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,0x41fd2a72bb66d7cc,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x1ebf4932f844d3d64,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x1301ec82afc5e1a78,0x1101101010021,[.raw 2 0x175ddfd 8 0x138020904013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1556.length) := [(0xe6bc3c66fbd7e968,3,40),(0x2394595c9c6011c0,6,20),(0xab6ccf0c704cb5f30,6,29),(0x6d19eecbca9404808,6,55),(0x3261a24526699338ec,12,54),(0x83208a218bb540278,13,57),(0x2fae160d9749e1100,15,36),(0x361cb64793e5c6a38,17,52),(0x9183346d6938cf68,18,18),(0x32b5d606e7ed1fda2,18,52),(0x511ab8a6201c6a340,20,57),(0xeb95016372bd3fc8,21,52),(0xb0c82e59094cee7e,21,53),(0x5bea8415e93bb9aa,22,52),(0x553dc72ff3586528,23,23),(0x132361f07341924a4,23,52),(0x12398b7e3a6dec250,23,53),(0x179640453eaf0c60,24,24),(0x276af231549a120a0,24,25),(0x4ce9ec6b89bcea718,24,29),(0x8e9c0ad8243625cec,24,36),(0x20952ca63834130e8,24,37),(0x1133f1a69b5dafb150,24,47),(0x3a8244ef04263b70c,24,49),(0x213f498d8ab8ced7c,24,55),(0x7da2b1b7727237ce4,25,47),(0x195c5c96ffef352e8,25,55),(0x34d9639bc03551dcc,26,36),(0x3a9da9c9d4f191b0,27,29),(0x8545bfa4b35667b64,27,36),(0x31a02b092b63b97c8,27,52),(0x3e5b22cbffaff18b0,27,57),(0x1eb1b9c2e202614f0,29,29),(0x90b27f21f0df4698,29,31),(0x1a3474a85ac9eb54,29,38),(0x796b9eddad82cd28,29,48),(0x3464473833b38e0cc,29,49),(0xa4760d2e8afc02020,29,53),(0x9877834886a6665f4,29,56),(0x120614244e3e2aff8,30,36),(0x6cc02c49862c9048e,30,53),(0x17d2bfcf600b51858,31,37),(0x36e2964e8748c788,31,52),(0x3c4f21679bcccaa72,31,53),(0x25b65fd0c14bc5210,31,57),(0x3430fdc154c0bafc,35,43),(0xfd39316af527bbea,36,38),(0x37194fe2e4c55598,36,41),(0xb33aeced0fbacec8,36,42),(0x1accb03a63fb6c28a,36,43),(0x2e8f8e2ca6ff0cdd6,36,46),(0x90de13e913bce5c04,36,51),(0xfb1fb60679623c11e,36,55),(0x1230668dad2719ed,37,43),(0x6f31fbb38108dca6,38,47),(0x2a465d2ca9f9f6f2,38,50),(0xa08eaf8f085e37ed,38,53),(0x16a69f0726fee798,38,55),(0x42a78c28ee529b903,39,53),(0x1075d4f1623c5cf4,40,43),(0x72f59b6d3f60e584,40,53),(0x287ef312533be06e,40,57),(0x25d077c08e7acb18,41,53),(0x163900023533ec2c,41,57),(0x21ed611da62dd4b4,42,52),(0x5975870ea52ac2a8,43,44),(0x4ef07f88b5bcbbde,43,45),(0x7f45c8bbe633e89e,43,52),(0x12522a2c44d448c05,43,53),(0xb2dacd8a47a5ced0,43,55),(0xda5f33a920e2f313,43,56),(0x7317c087f7f332f,43,57),(0x1907e75ba9e0bb8120,45,54),(0x494aa765653453108,45,56),(0xf18700b063b91052b,47,47),(0x1ba4739bd733d4091b,47,49),(0xebd033686dd54be0b,47,55),(0x1b3f66f1478b395e1,47,56),(0x17c0c67568d5e6957c,47,57),(0x5c3c0cc1d38202398,53,53),(0x38a52e125729c49a2,55,56),(0x21b5e82989cc8e686,55,57)]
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
theorem conclusion : AffineWireTree.Solves t1556 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1556

namespace W113Vega13.C08.N1558
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1558
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1558.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x19f98,0x211011000011,[.raw 2 0x3d75ff5 8 0x13102012e020c04]⟩,⟨2,0x2f5d3,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,18739,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x52fce,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,32885,0x110020000111,[.raw 2 0x35fffd5 19 0x1330205370a360a340a240220021906180f0f]⟩,⟨2,95417,0x1011011000211,[.raw 2 0x1d75ff5 8 0x12f020604012e02]⟩,⟨2,0x1bb50,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,99159,0x1101101210001,[.raw 2 0x175ddfd 19 0x32b022a01261925141314120a117d0f013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1558.length) := [(3119,0,0),(4540,0,1),(4167,0,2),(3710,0,3),(6571,0,4),(4876,0,5),(4185,0,6),(4476,0,7),(4717,0,8),(4628,0,9),(4568,0,10),(4741,0,11),(4420,0,12),(2848,1,1),(5779,1,2),(4748,1,3),(4699,1,4),(4316,1,5),(4160,1,6),(5180,1,7),(5442,1,8),(5473,1,9),(4400,1,10),(4917,1,11),(4842,1,12),(0x88aff,1,53),(0xa3b42,1,54),(2548,2,2),(5309,2,3),(3081,2,4),(4602,2,5),(5631,2,6),(5882,2,7),(5116,2,8),(5149,2,9),(5183,2,10),(5052,2,11),(6109,2,12),(2759,3,3),(4416,3,4),(5195,3,5),(4980,3,6),(4543,3,7),(5097,3,8),(5130,3,9),(5180,3,10),(5227,3,11),(0xc43e8a,3,12),(0x4f25c4,3,54),(2881,4,4),(4602,4,5),(5496,4,6),(5160,4,7),(4295,4,8),(4190,4,9),(5323,4,10),(4748,4,11),(5206,4,12),(2711,5,5),(5410,5,6),(4510,5,7),(4168,5,8),(4187,5,9),(5154,5,10),(4801,5,11),(5475,5,12),(2144,6,6),(3762,6,7),(4961,6,8),(4962,6,9),(4634,6,10),(5074,6,11),(3780,6,12),(0x3ed63,6,20),(0x113c9c,6,29),(2583,7,7),(5763,7,8),(5812,7,9),(4090,7,10),(4525,7,11),(3965,7,12),(2746,8,8),(5496,8,9),(4663,8,10),(4682,8,11),(4765,8,12),(2758,9,9),(4702,9,10),(4701,9,11),(4792,9,12),(2449,10,10),(4987,10,11),(4224,10,12),(2574,11,11),(4957,11,12),(2584,12,12),(0x36d916,12,46),(71755,13,29),(0x6fa04,13,47),(0x1cf7b,13,51),(0x96239,14,53),(0x7ab93,15,36),(0x2151b,16,36),(31230,16,43),(0x7837b,16,53),(40286,18,46),(0x810b5,18,52),(86864,19,24),(8448,20,25),(90810,22,36),(0x379a0,22,52),(73589,23,52),(0x1de02,24,29),(15707,24,43),(0x83d3b,24,47),(0x56da2,24,50),(63031,24,51),(0x1d1b5e,24,53),(58310,24,54),(64664,25,29),(6502,25,43),(0x91772,25,47),(0x38d43,25,55),(0x5ea9e,26,36),(41494,26,52),(87347,29,29),(0x32183,29,31),(0x90ee5,29,36),(3639,29,43),(0x10351f,29,53),(0x299ab,29,55),(32489,31,45),(0x33e08,31,52),(98226,31,53),(0xb831f,31,54),(0x3c21f,32,52),(49125,32,55),(0x4f4e4,33,36),(94444,33,52),(0x66c0c,33,53),(36166,34,43),(0x82e59,35,36),(4750,36,41),(8868,36,43),(0x196176,36,45),(0x13e763,36,46),(0x2dcd49,36,51),(0x29db2,36,53),(303,41,43),(1535,42,55),(1027,43,43),(50201,43,44),(29255,43,52),(74004,43,54),(67137,43,55),(94525,45,53),(0x648a9,45,55),(0x1eff7e,46,55),(0x452c5,47,54),(0x1fe68c,47,55),(0x833bc,48,52),(0x75c4c,49,54),(0xa0a92,50,55),(60928,51,53),(0x15da1f,51,54),(0xb444f,52,55),(0x1bdcee,53,53),(0xf64fa,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(845,![1,40,13,14,25,-19,-24,-31,-11,-11,6,34,10]),(213,![8,16,8,-17,-15,1,-7,15,-3,-3,-11,-7,40]),(900,![3,-34,-14,5,11,37,13,-40,-39,-39,15,6,16]),(1176,![30,-16,-37,6,35,0,-18,28,-6,-6,-7,-40,-21]),(1462,![16,13,-26,8,-32,-11,33,33,-10,-10,13,-6,40])]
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
theorem conclusion : AffineWireTree.Solves t1558 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1558

namespace W113Vega13.C08.N1562
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1562
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1562.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x201e5dd2dd3cd1f6b3a,0x110010001211,[.raw 2 0x35f7f75 25 0x13302030419381937053605340525021d0219060e140c2313]⟩,⟨2,0xe09b3d50c47fcb9ece,0x1110010001211,[.raw 2 0x15f7f75 14 0x133020c02030601380137013106]⟩,⟨2,0xa8eca17bd6ee1668afe,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x5ffe548e88aa3ec7814,0x100100111200,[.raw 2 0x37df57f 23 0x12e020f380a3605350534142f021f021d0219040e1913]⟩,⟨2,0x11085876f2310d5bdf6,0x1100100111200,[.raw 2 0x17df57f 16 0x12e020c04013a013801360135012f0a]⟩,⟨2,0x2102c5c5794e2219486,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x2bcb2f751b389ba5174,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x3b7d817daed2cd2511e,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013302]⟩,⟨2,0x68a280456905cdd9dc,0x1001121111000,[.raw 2 0x1f5d57f 25 0x5380f360a34052d052c142402190618020d0a031415013302]⟩,⟨2,0x494f31775ced6711236,0x10110200100,[.raw 2 0x3dd7fdf 18 0x1370136012d022408013a0223020c020308]⟩,⟨2,0x2841733856c62c5d1e8,0x10110201100,[.raw 2 0x3dd7f5f 18 0x1370136012d022402030a013a0223020c06]⟩,⟨2,0x14cd943f4b12145ed22,0x211011000011,[.raw 2 0x3d75ff5 8 0x13102012e020c04]⟩,⟨2,0x6a2ed588a2f1b25cec,0x2100111100,[.raw 2 0x3fdf55f 10 0x1370203040131020c04]⟩,⟨2,0x2404c8b82f7262ec7d6,0x1002100110100,[.raw 2 0x1fdf5df 10 0x137020c040131020304]⟩,⟨2,0x49ee7d80c5aca7b78e,0x1002100111100,[.raw 2 0x1fdf55f 10 0x137020c020306013102]⟩,⟨2,0x4bb96f143c2e1c47e6e,0x112011000011,[.raw 2 0x35f5ff5 10 0x131020137020c020306]⟩,⟨2,0x10cc3428bbe14a6f42,0x121101011001,[.raw 2 0x375dd7d 39 0x19638323701e13601962f01962e012b062832240a2001961d01960c0784030390190139020c04]⟩,⟨2,0x2883dec442b76c9cda0,0x101101010021,[.raw 2 0x375ddfd 6 0x13a02012d02]⟩,⟨2,0x413908247c7dfeea156,0x1101101010021,[.raw 2 0x175ddfd 8 0x13a020c04013502]⟩,⟨2,0x1626d178071c41263dc,0x10210100100,[.raw 2 0x3df77df 16 0x1370136012d022408013a020c020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1562.length) := [(0x1a9401300eb454e6edac,3,13),(0xb33b8069558d9bd71c,3,18),(0x27b29469c950045ed80,3,26),(0x3b61aa44905b6ffd714,3,33),(0x1537d4727a90ef0c8a8,3,38),(0x5e192efe75a6d5e757c,3,40),(0x2dac329ebe48d97b26,3,41),(0x315677688f16401a5c,3,42),(0x4f4baf3d4a8777381c8,13,29),(0x648008557affdbf77e,13,45),(0x44f49baa87bbed5f4a0,13,47),(0x11b777ba69e611c6820,14,45),(0x5b488f8e7917e3dc77c,15,36),(0x2ac2a6fcdd00e8de71c,16,43),(0x782678520c42f55b240,16,45),(0x132e49c3d4f6acc4d6ac,16,56),(0xfebaa165d7e92b6ad08,17,52),(0x52a1f705fac871cea6a,17,56),(0x166fc590ebb9eaaae9e,18,52),(0xc587f3c6cd482252b80,20,36),(0x1ca3b9355721adc1c6c,20,54),(0x1483efd06103770b76a4,20,57),(0x7105ad1c1e3b804e4d4,21,54),(0x1034c53c9c8bc66fc586,22,52),(0x41e090d6b428e179b24,23,57),(0xda21f232a98b611b5e,24,43),(0x10ac9a50d79732f5d662,24,45),(0x7fbb4f03753a79a7f74,24,47),(0x8ba8b86ae54d2ea130c,24,54),(0x9901d5431d9266423d2,24,55),(0xd56d51231eafcafa8ac,24,57),(0xc5743bddae89febcd8,25,43),(0xbd1b2b263fee704d1ac,26,52),(0x5146e8cd8cf9d3e5d0a,27,53),(0x50f5b35f667e8711ceb4,29,36),(0x1336b94e9de8d1cb49e,29,38),(0x102ef5388ac3d775624a,29,44),(0x29ad2d214fa9992607c,29,46),(0x68b22058929ddf061be,29,54),(0x32e17221afe996c1d4a,29,57),(0xb16b8baafa070224282,29,58),(0xccfadb6596178def1e8,31,36),(0x1f859ec154f2378c0fe,31,50),(0x1bf1412171d58febb2a2,31,53),(0x6f265e13bdd4f2f7c10,31,54),(0xaab8680599d2cfd004,33,36),(0x15f2a1664f3058ad858,34,43),(0x4c25abb5c2a569956ce,36,38),(0x27879a8b6d85d2d7ff6,36,42),(0x56aaee5de88b52512fc,36,43),(0xff0c8eec57af273259,38,54),(0x24a1ed125521bf6d4fb,41,53),(0x20280a69c253e5379bc,42,52),(0x30db8a1b65afa6bea8,43,43),(0x9e6afcbc586d114cf1,43,44),(0x45e1673fad3992dd17a,43,52),(0x5b365d9de734fb93888,43,54),(0x3e42c7e7638b927abf,43,58),(0x8b45552f632b0f83110,44,56),(0xf03f22fa18fad8cdcfb,46,46),(0x3a76feb644b190047f0d,47,54),(0x260bb57d5679caec5ef1,51,51),(0x2db5eb6ef3ac61df239,51,58),(0x18dac6e7ff0cb2eaaa46,52,55),(0xbd95105858afac98eb6,54,54),(0x1bc39cb7cdd3e9ba7877,54,55),(0x907fcfaa6092f61dde3,54,56),(0x313769bf21f483c011ad,54,57),(0x3234cf13aae6579676b1,55,56),(0x166b36f0b04bf4049de2,58,58)]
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
theorem conclusion : AffineWireTree.Solves t1562 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1562

namespace W113Vega13.C08.N1563
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1563
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1563.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2a133,0x110010001211,[.raw 2 0x35f7f75 25 0x13302030419381937053605340525021d0219060e140c2313]⟩,⟨2,0x1e799,0x100100111200,[.raw 2 0x37df57f 23 0x12e020f380a3605350534142f021f021d0219040e1913]⟩,⟨2,0x22dc7,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,34131,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013302]⟩,⟨2,1918,0x1002100111100,[.raw 2 0x1fdf55f 10 0x137020c020306013102]⟩,⟨2,0x2d080,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,34866,0x1002100110100,[.raw 2 0x1fdf5df 10 0x137020c040131020304]⟩,⟨2,73903,0x112011000011,[.raw 2 0x35f5ff5 10 0x131020137020c020306]⟩,⟨2,40329,0x121101010011,[.raw 2 0x375ddf5 23 0x1290a21201d051c051b051a05140511050d6913013a02]⟩,⟨2,59318,0x1101101210001,[.raw 2 0x175ddfd 19 0x32b022a012919250a13141214117d0f013502]⟩,⟨2,67120,0x1121101010001,[.raw 2 0x175ddfd 25 0x193a1936192f012b012632241e1d0a120a11640c4b15013502]⟩,⟨2,25224,0x1020010101110,[.raw 2 0x1ff7757 21 0x12d02193a19361932012b01261e1d0a180a124b11]⟩,⟨2,38787,0x1010010201100,[.raw 2 0x1df7f5f 25 0x13a027d3501962c062b012a0a1e0a1d321b0a1a6e1302ac13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1563.length) := [(951,0,0),(2356,0,1),(2985,0,2),(3261,0,3),(2132,0,4),(3706,0,5),(2584,0,6),(3235,0,7),(2767,0,8),(2564,0,9),(2490,0,10),(2489,0,11),(3297,0,12),(335,1,1),(4507,1,2),(2615,1,3),(3926,1,4),(3926,1,5),(1072,1,6),(1245,1,7),(2075,1,8),(2150,1,9),(1172,1,10),(3295,1,11),(4091,1,12),(0x3c547,1,52),(964,2,2),(2554,2,3),(2337,2,4),(1810,2,5),(3780,2,6),(2231,2,7),(2907,2,8),(2949,2,9),(3985,2,10),(3776,2,11),(1893,2,12),(1285,3,3),(3212,3,4),(2588,3,5),(2641,3,6),(2630,3,7),(2560,3,8),(2640,3,9),(2604,3,10),(2593,3,11),(2598,3,12),(0x540ab,3,13),(0xe0f7a,3,16),(0x1e619,3,24),(0x3d005,3,26),(0x1c3938,3,29),(0x26d33,3,40),(32441,3,41),(592,4,4),(2868,4,5),(3528,4,6),(3835,4,7),(3028,4,8),(2829,4,9),(3390,4,10),(2645,4,11),(2983,4,12),(0x2fe3eb,4,36),(1201,5,5),(3325,5,6),(2582,5,7),(2289,5,8),(2350,5,9),(3200,5,10),(3111,5,11),(2456,5,12),(784,6,6),(2391,6,7),(2512,6,8),(2550,6,9),(1672,6,10),(2313,6,11),(3511,6,12),(1688,7,7),(2999,7,8),(3067,7,9),(2323,7,10),(1276,7,11),(1750,7,12),(1571,8,8),(3193,8,9),(2627,8,10),(2129,8,11),(2411,8,12),(1592,9,9),(2692,9,10),(2204,9,11),(2453,9,12),(802,10,10),(2545,10,11),(3389,10,12),(2169,11,11),(3982,11,12),(0x14b05d,11,36),(837,12,12),(54483,12,43),(0x1e2fd4,12,58),(290,13,18),(2290,13,20),(0x41179,13,29),(0x69ea7,13,34),(0x364d0,13,55),(65323,14,53),(50636,14,57),(10888,15,52),(48706,16,43),(0x5afcd,16,52),(7103,16,53),(0x72919,16,56),(0xb269f,17,52),(9142,17,57),(0x31a5c,18,58),(16188,20,25),(0x39640,20,36),(2498,20,53),(0xde967,20,57),(0x2efe6,24,53),(0x2c706,24,54),(0x2617c,25,29),(0x238e8,25,34),(19341,25,43),(0x28dce,25,58),(14077,26,52),(0x7345c,27,36),(32454,28,36),(0x12b2f8,29,36),(0x34ae8,29,44),(0x4fa66,29,46),(0xa1d3d,29,54),(0x4776a,31,53),(34863,32,52),(7098,33,52),(0x5618a,33,54),(13795,36,38),(82440,36,39),(11578,36,41),(0x67d00,36,44),(0x28e52c,36,46),(0x3376d6,36,57),(1013,43,43),(22414,43,44),(9557,43,46),(51099,43,52),(0x4ee8b,44,47),(89825,44,55),(0xbd4da,45,52),(0xbab83,46,50),(0x53703,46,55),(0x16fe35,46,58),(0x7a35e,47,54),(0x1727be,52,55),(0x126b28,52,56),(0x325cc,52,57),(0xae7e8,53,54),(0x149362,54,56),(0xbe16f,54,57),(0x5bc84,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(323,![17,27,0,0,10,26,-7,-39,-38,-38,-4,40,35]),(2192,![6,40,-11,0,-22,-11,16,16,0,0,15,0,3]),(174,![10,9,-25,0,35,14,-21,-40,-33,-33,35,14,23]),(1646,![30,-17,-28,0,22,4,-2,26,-8,-8,-10,-40,-12]),(98,![11,40,-38,0,-9,-22,34,3,7,7,33,11,-37]),(3025,![9,13,-3,0,-17,-10,4,19,-3,-3,9,-9,40])]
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
theorem conclusion : AffineWireTree.Solves t1563 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1563

namespace W113Vega13.C08.N1564
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1564
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1564.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x265de05d683abe0,0x110010001211,[.raw 2 0x35f7f75 27 0x139013501330619381937053605340525021d0219060e140c2313]⟩,⟨2,0x3bffcbaadbef0a0,0x110010000211,[.raw 2 0x35f7ff5 23 0x133020f3805370a360a34052f02210218021604111913]⟩,⟨2,0x59e7fedbc9d1930,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0xb5b4c431e486980,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x993ba8074facfc0,0x100100111200,[.raw 2 0x37df57f 23 0x12e020f380a3605350534142f021f021d0219040e1913]⟩,⟨2,0x3d0c9fb027ace20,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1390137012d06013102]⟩,⟨2,0x72d3f127ce9e880,0x112011000011,[.raw 2 0x35f5ff5 10 0x1310201390137012d06]⟩,⟨2,0xa8e44e309bd5d20,0x10110200100,[.raw 2 0x3dd7fdf 18 0x1370136012d022408013901340133022308]⟩,⟨2,0x160d2e3cc8f5db0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x4a25a0ae1f7cc80,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013302]⟩,⟨2,0x2dbeed89c3a8030,0x121101010001,[.raw 2 0x375ddfd 30 0x643964377d363232642f032b06280226322432206e1d320c03c219012d02]⟩,⟨2,0x10e8ba239d60be8,0x1101101210001,[.raw 2 0x175ddfd 19 0x32b022a0128192514130a1214117d0f013502]⟩,⟨2,0x4e2ea75c9b70e88,0x1121101010001,[.raw 2 0x175ddfd 31 0x643964377d363232642f032b06280226322432206e1d07b60c03c219013502]⟩,⟨2,0x2305b88fd924b40,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1564.length) := [(0x40fb6adf110e618,3,43),(0xe267f6bfd56960,12,16),(0x9504114fcc34c80,12,20),(0x4b75836abe5f13c0,12,45),(0x94c522fe4100980,13,29),(0x206ec5ad62acdc8,13,36),(0x2224929b1a44d2a0,13,57),(0x358f24a9a38b2aa,14,36),(0xb8f66a7fde2648,14,52),(0xef72850933896b0,15,36),(0x2dafd76a4c19220,16,43),(0x22fb85058090c80,16,45),(0x19507ff8f72c1c38,16,56),(0x8cd7d0ee26dd898,17,52),(0x7e8ad6fe3a98f80,17,56),(0xa98c22be1cd8710,17,57),(0xa5e5e108153c0c0,18,57),(0x158d93bb5a36a3a2,20,36),(0xe465ecc20e38b50,20,54),(0x8cf7af0795534c8,20,56),(0x100db67563053ff0,22,36),(0x5bf88e57248b200,24,29),(0x1239eb5eac816a0,24,43),(0x2667383ef48d56a0,24,45),(0x74fcf74392a8360,24,47),(0x1b23e03b075bb9e8,24,53),(0x5deeea724ff17e0,24,54),(0x10b4d99ee7b424c0,24,55),(0x18736d3cae1a780,25,43),(0xc941490feb47aa0,25,57),(0x1eb01e41f8663970,26,52),(0x5bc18d58baf5fb0,27,54),(0x5bf88e57248b200,29,29),(0x4cd6ba265a9831f0,29,36),(0x10b56f9df3a4220,29,38),(0xd9d0bf13cdf57d0,29,44),(0x9b0ca2f9cfac710,29,46),(0x17e5cd2b977ed988,29,53),(0xb7e4d1c90af2cf0,29,54),(0x73eac8324c57440,30,53),(0x6d1049f0adbce20,31,50),(0x307a40739d2e0ad0,31,53),(0x3723d3427c078e0,31,54),(0x21c484624ba48590,33,36),(0x1a1852938a4d600,34,43),(0x394abf2c1a397cc,36,38),(0x1ec82be41c91844,36,40),(0x4f87177bb1d5e29,36,43),(0xff8d4c077c7bdb,36,47),(0xe22993c5897a14,38,53),(0x142f7a0dd402c20,38,54),(0x66f07aa3ce980,38,55),(0x2dd4e32594f2478,40,53),(0x393107510b0724c,41,53),(0x2771c480a4fce40,42,52),(0x2a72f6b6eb1170,43,43),(0x145d11804d22308,43,44),(0x25ea351c4b0155c,43,52),(0x665e5771b0c4598,43,54),(0x4d99df87c36178,43,57),(0xc0968911b79f64c,44,56),(0x2532c0245c3a4240,45,45),(0x1b6b2b5611fb38a8,45,57),(0xb22bdc615caa168,46,46),(0xea3d691d92d9080,46,56),(0x43be501c59b73c6c,46,57),(0x510e2ec4eb47f020,47,54),(0x181916b58031dd00,50,52),(0x59aace668c940a00,51,51),(0x16e075ac5f42d45c,51,52),(0x249f35852bbd6920,52,55),(0x17afe2bb717b2d58,54,54),(0x1175b6ed19212a70,54,55),(0x35d7d5f88dbcbb3c,54,56),(0x31c340fc2c41b03c,55,56),(0x6ac556e77e5a658,56,57),(0x1f72336a7cc33290,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1564 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1564

namespace W113Vega13.C08.N1565
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1565
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1565.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3e3f7b41c8e420,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x107bb7ac4205cc,0x110010000211,[.raw 2 0x35f7ff5 12 0x133020137020c0206020308]⟩,⟨2,0x3aeaa209260e0,0x110010001211,[.raw 2 0x35f7f75 12 0x1330203040137020c020606]⟩,⟨2,0x97a283e5f7e22,0x211011000011,[.raw 2 0x3d75ff5 8 0x13102012e020c04]⟩,⟨2,0xe2226116976e2,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,0x66ae4cac0df6c,0x1011011000211,[.raw 2 0x1d75ff5 8 0x12f020604012e02]⟩,⟨2,0x26d2ea03f6ebc,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x9de4b238f6890,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x1663c15135196c,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x1df5c2b2a15782,0x1002100111100,[.raw 2 0x1fdf55f 10 0x137020c020306013102]⟩,⟨2,0xaac091d156f6,0x1002100110100,[.raw 2 0x1fdf5df 10 0x137020c040131020304]⟩,⟨2,0x8a7228ce8c264,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x169acd9a7f3968,0x20010101110,[.raw 2 0x3ff7757 29 0x1350201c83701e136012b062832243c210a205a1d09e20c6403039015]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1565.length) := [(0x26ebe812798288,3,16),(0x3f71b3d0d3bba4,3,29),(0x5077b6acd58204,3,32),(0x1eaa1748e1d6b8,3,40),(0x836a95abb19a4,3,41),(0xf2bcfa2a50bf2,3,43),(0x42d044c3ecd9c8,12,18),(0x8bdb54458aeffc,12,19),(0x9d0eb7d4cb2c2,12,43),(0x2d359b34fe72d0,13,29),(0x24984aeb453d8,13,36),(0xa5a71b700488,13,43),(0x2a30c881955ebc,13,45),(0x56bd417520d9f4,13,47),(0x2288887a23f1b0,14,52),(0x149e864f3735e2,14,56),(0xd4bfab8e72456,17,52),(0x690ba122d00f24,20,36),(0x380af5b5a0aa12,21,52),(0xcadf54020cf16,21,53),(0x1ae8db152c3320,23,52),(0x3e5407f86d9b64,23,53),(0x275f9f15cb8208,24,36),(0xf7b0b8bda424,24,43),(0x9307fe889190fc,24,47),(0x41920b2069ebce,24,53),(0x4984835dd0a620,25,36),(0x57dae97f8fe8c,25,43),(0x136cf176743320,25,45),(0x3aeb47f12b9d50,25,47),(0x28cf38bdde8f9e,25,52),(0xe234a528a28de,25,53),(0x8af4452553809c,25,54),(0x29114ec5a78034,25,55),(0x65b3b4a7576208,25,56),(0x46819337cd4e38,26,36),(0x44018de311e7fa,26,52),(0x10f505c9e35fc7c,27,36),(0x1a6af29c7b71e,27,53),(0x117c64a2234a94,27,54),(0x56851ff0b5ee10,29,36),(0x5a7336cb193622,29,44),(0x3c20239015cdc6,29,46),(0x12afe61e7950b0,29,54),(0x1bda2f7b90fec0,30,53),(0x267930d7825008,31,45),(0x3f46454dfb6824,31,47),(0x355ddd14874432,31,56),(0x19689f94797236,33,52),(0xc8f561e26ab90,36,38),(0x11b45a20a20d08,36,41),(0x43cb019ff26850,36,43),(0x10a9a5228660a,38,52),(0x718d63bf40c84,38,53),(0xb56918a03f3bad,39,53),(0x732e9a2f0685a,41,53),(0x4142c7586b401,42,52),(0x83dffa00a2b96,42,53),(0x7a587d1cf463b,42,54),(0x482e8fba7fda,43,43),(0x121cfb626fd46a,43,44),(0x17ffdb7a1145d2,43,45),(0x558a6bbd91110,43,46),(0x101a8d46819ddb,43,54),(0x11de867caede48,43,56),(0x538005e090bb1d,44,55),(0x4a9e070c1adb54,45,46),(0xc4286188b16f3a,45,51),(0x6fc17212086aa,45,56),(0x1f30d846d0a219,46,55),(0xbefa17c17c6ce3,47,54),(0xa79c8a3a450dcc,47,56),(0x18e0683d096a89,50,54),(0x6561ce50e98d84,54,54),(0x2e3b7a1d977290,54,56),(0x1911d7b318cdd2,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1565 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1565

namespace W113Vega13.C08.N1569
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1569
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1569.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x5b53d5056a4bddb0,0x1200100111100,[.raw 2 0x1fdf55f 10 0x135012e012d06013102]⟩,⟨2,0x79cbab8f907c0540,0x210010000111,[.raw 2 0x3df7fd5 10 0x133020135012d012c06]⟩,⟨2,0x1261a38a34ee7b10,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0xab24d193a54f45e0,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0x273e854060f4fbb0,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x12eddbd67ed70c68,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13602012c02]⟩,⟨2,0xa9a39b2b1c97e98,0x1010010001112,[.raw 2 0x1df7f57 11 0x13602192c012b012a1907]⟩,⟨2,0xbde2fadc6e88270,0x1011010000211,[.raw 2 0x1d77ff5 8 0x12f02012e020604]⟩,⟨2,0x15f9c3897ec17610,0x1211011000011,[.raw 2 0x1d75ff5 13 0x1380136013101250209012e02]⟩,⟨2,0x1316002ee6d0cf80,0x110100021100,[.raw 2 0x35dff5f 23 0x1370201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x1c42076c22ff7960,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1569.length) := [(0x30d883a01586f000,3,43),(0x3d4422ea665894a0,6,24),(0x353fe91c991b5c60,6,31),(0x45d6d822c7796d6c0,6,39),(0xadc7913dd2d2fa20,6,49),(0xa35cc3c472bab170,6,55),(0xd335e1656115de0,14,55),(0x88d09807ee7be2f0,15,54),(0x3cb7f4648c33680,16,43),(0x3dfbaadb88f46b02,16,54),(0x6739449e066e1200,18,36),(0x56ed043f85fca460,18,44),(0x87ba836fe3139020,18,45),(0xc50ecd1411c7eea0,18,52),(0x3947278bdf6ce9a0,19,36),(0x2bc9ebd9cfdaaf40,20,20),(0x266db58fe81feac0,20,23),(0x17c30469ee376900,20,39),(0x5ba06486315d9450,20,52),(0x9bde6157fcd6bd90,20,54),(0x1a62d98a03c9a20,21,24),(0x4c3dd6f5e16c1370,21,39),(0x1b8260b1ceab9860,21,52),(0xca8683e2fdefaa,21,54),(0x17db5bd57d41b440,22,23),(0x75ab8f44a7745120,22,36),(0x73f22c0f5183340,23,50),(0x32ea17a6894b0a0,24,29),(0x46b3f45d01b2640,24,43),(0x939b07dec1297a58,24,49),(0x14f9074ea7671f00,25,25),(0x1e6ff96846fa56a0,25,36),(0x60e055e047c4dc18,25,49),(0x6977f0e801263c00,25,51),(0x2ed540761102e470,25,53),(0x179c7a0542eb29480,25,56),(0x141f75139a3acd60,29,39),(0x35a35d9352499f28,29,49),(0x21ccabbbcb8f1b908,31,49),(0x15c4e177d28925b40,32,44),(0x5237a6fcde12230,32,54),(0x3c457dfa22df7fc0,33,54),(0x15ebe1f0296fc9ec0,34,36),(0x17d323c30c4c43c40,35,45),(0x10e627f886fa15980,35,55),(0x5cb34bdea6c21650,36,39),(0x189278bc9a5ad280,36,43),(0x7af6214c36191a6c0,36,46),(0xeeed2a0535c15520,36,50),(0x390f5522b5e8f0150,36,51),(0x9f5c1667ab1ed00,36,54),(0x549e7d7380f020d0,37,39),(0xdae70c19e878840,37,43),(0x12433a68945fbc98,39,40),(0x1204cd84d5a504b94,39,49),(0x2df1d5a65c2ef30,40,43),(0x916c92596c0eff0,42,52),(0x8b6a38069ea32c3,42,54),(0xb7a084e275729cc,43,49),(0x9c471462c42278,43,53),(0x49cda8f4065f9c8,43,54),(0x382fcbee1f76a520,43,56),(0x801259a75127b1b0,44,50),(0xd6ae680993581490,44,53),(0x1acd167d805b32c88,44,56),(0xcfd5995eaa1bab0,45,45),(0x288ca8620698f56a0,45,46),(0x81f0e1ea97e48550,45,50),(0xb172ace106d5670f,45,54),(0x1c7c376d55da0f510,45,56),(0xa4e9cf9e97ac348,48,49),(0x103f23451d4643718,48,55),(0xfece9af9a2d0f3e0,49,49),(0xf230d6b0b36c263c,49,55),(0x2601481f725dd008,50,52),(0x109ffe0fb5d566ed8,52,53),(0x13283a137b05c219c,52,54),(0x3c475376e6c27638,54,54),(0x917fdcbe214b7008,55,55),(0x3d67458f1e71c4348,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1569 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1569

namespace W113Vega13.C08.N1570
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1570
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1570.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2c7d7,0x210010000111,[.raw 2 0x3df7fd5 10 0x133020135012d012c06]⟩,⟨2,88874,0x1010010001112,[.raw 2 0x1df7f57 11 0x13602192c012b012a1907]⟩,⟨2,0x35908,0x1200100111100,[.raw 2 0x1fdf55f 10 0x135012e012d06013102]⟩,⟨2,69672,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,34426,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13602012c02]⟩,⟨2,32227,0x211011000011,[.raw 2 0x3d75ff5 10 0x131020135012e012d06]⟩,⟨2,19162,0x2101101010001,[.raw 2 0x375ddfd 6 0x13502012d02]⟩,⟨2,69975,0x1101201010011,[.raw 2 0x177ddf5 10 0x1350134013306013802]⟩,⟨2,0x1ecba,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13802013501340133022308]⟩,⟨2,27815,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1350131012d06012e02]⟩,⟨2,0x1ca9c,0x1101001210011,[.raw 2 0x177ddf5 12 0x13501340133022308013802]⟩,⟨2,12676,0x10210101100,[.raw 2 0x3df775f 10 0x1380201350134013306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1570.length) := [(2788,0,0),(2769,0,1),(2330,0,2),(3109,0,3),(5405,0,4),(2552,0,5),(2837,0,6),(3413,0,7),(3024,0,8),(3644,0,9),(3452,0,10),(2676,0,11),(2891,0,12),(2248,1,1),(3679,1,2),(2760,1,3),(1994,1,4),(3063,1,5),(4525,1,6),(4006,1,7),(5053,1,8),(4559,1,9),(3873,1,10),(2861,1,11),(4168,1,12),(0xf0a36,1,53),(2016,2,2),(4383,2,3),(2329,2,4),(3711,2,5),(3823,2,6),(3876,2,7),(4215,2,8),(3505,2,9),(4145,2,10),(4107,2,11),(2812,2,12),(472,3,3),(3332,3,4),(5834,3,5),(0x56c04,3,6),(4655,3,7),(2534,3,8),(1990,3,9),(2630,3,10),(2668,3,11),(3561,3,12),(0x113dd2,3,35),(2570,4,4),(4022,4,5),(2852,4,6),(4250,4,7),(1850,4,8),(3497,4,9),(2911,4,10),(2487,4,11),(2878,4,12),(2315,5,5),(3379,5,6),(3196,5,7),(3168,5,8),(3421,5,9),(3110,5,10),(3316,5,11),(3990,5,12),(1807,6,6),(3593,6,7),(4691,6,8),(3678,6,9),(3709,6,10),(2800,6,11),(4095,6,12),(0x56107,6,20),(0x261b3,6,34),(0x1c440c,6,44),(0x8c712,6,45),(0x2e8e4,6,55),(1081,7,7),(3194,7,8),(3116,7,9),(3178,7,10),(4520,7,11),(4308,7,12),(1888,8,8),(3676,8,9),(3512,8,10),(5032,8,11),(4140,8,12),(1944,9,9),(2982,9,10),(2984,9,11),(5022,9,12),(1848,10,10),(4690,10,11),(3532,10,12),(1629,11,11),(1880,11,12),(2146,12,12),(0x49724,12,43),(0x34c5e3,12,46),(0xa5e92,12,52),(0xb2c50,13,54),(0x71c9f,14,52),(13749,16,43),(0x3352d,16,52),(3783,18,43),(0x71e26,18,52),(17276,18,55),(0x381a0,20,54),(63561,22,54),(0x86f8f,24,35),(0x514b8,24,45),(0x43323,24,49),(44597,24,50),(0x268d3,25,29),(10815,25,34),(0x51b96,25,35),(2595,25,43),(0xee77e,25,44),(0x2ebf8,25,46),(12352,25,51),(0x6577d,25,54),(0x23523,26,54),(50811,28,54),(0x4efc9,29,36),(0x10ba50,29,44),(0x42246,29,54),(0x400b3,30,54),(0x443f57,35,36),(0x7ce4b,35,44),(0x1d0a1,35,55),(77950,36,43),(0x1d5beb,36,46),(0x38ca4,36,47),(0x98079,36,50),(0x4b0b6,36,51),(0x35778,36,55),(51497,42,52),(1047,43,43),(49985,43,44),(52041,43,49),(7753,43,53),(0x1b0256,44,55),(0x56dce,45,46),(0x66f6c,45,50),(0x3b315,45,55),(0x464a5,45,56),(0x174c37,46,49),(0x745c2,46,52),(0x27de5a,48,49),(0x5f387,49,51),(0x3b1db,49,54),(0x4ae8f,49,55),(96892,50,52),(0x40e33,50,55),(0x28f83,51,52),(0xa598a,51,53),(0x4711f,52,54),(0x164536,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(702,![8,20,19,7,-10,5,2,-21,-10,-8,-28,40,14]),(218,![22,-40,-7,11,16,1,-13,-9,-21,10,-13,-4,25]),(395,![12,14,-11,-40,-18,25,10,24,-24,14,-19,-13,13]),(1215,![6,-2,20,10,-13,-5,18,-24,-14,-4,-19,40,31]),(2216,![33,32,-28,-27,-6,-40,25,1,1,34,9,6,1]),(796,![12,40,9,-13,23,-2,-6,-39,-25,-22,-22,36,19]),(575,![27,-23,-22,12,40,7,-23,8,-31,-8,-4,-11,-23]),(1118,![2,21,-20,-9,2,32,13,12,-18,29,-29,-40,40]),(2833,![16,9,-9,-40,-7,-11,4,15,-7,4,8,3,-13]),(351,![17,21,-29,40,-3,-26,32,-3,-10,36,10,20,-9])]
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
theorem conclusion : AffineWireTree.Solves t1570 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1570

namespace W113Vega13.C08.N1576
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1576.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xf9d73bfbdf7379d00fe,0x1211011000011,[.raw 2 0x1d75ff5 10 0x13c0136012506012e02]⟩,⟨2,0x986e0132543d4141d22,0x211011000011,[.raw 2 0x3d75ff5 8 0x13102012e020c04]⟩,⟨2,0x1e596f84098695b54df8,0x1101001010021,[.raw 2 0x177ddfd 8 0x13c020c04012702]⟩,⟨2,0x4a980c0de86dd94410c,0x211011001011,[.raw 2 0x3d75f75 10 0x131020304013a022404]⟩,⟨2,0x64f174a752187e39c0a,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x33048088839360968d10,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x11f87c68323032113162,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x132586b1013cd69e53ca,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x796372085782adb3216,0x101001020011,[.raw 2 0x377dff5 27 0x13c027d2d0b2b0b2601fa2414210a190a170a1546141e0f02c515]⟩,⟨2,0xea63e91520a1512c74e,0x200100111100,[.raw 2 0x3fdf55f 10 0x12e02013c0136012506]⟩,⟨2,0x6a495f98dee07195344,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x4b450cf9c0060aebbec,0x1010010001211,[.raw 2 0x1df7f75 27 0x13602053c0a3a05390a380a37053505320a2c0a24062004181417]⟩,⟨2,0x5fbe688bff842eefd8e,0x1010011001211,[.raw 2 0x1df5f75 14 0x136020604013a0138012c022408]⟩,⟨2,0x18ef0510c863ab3ec7e6,0x100101111200,[.raw 2 0x37dd57f 8 0x12e020604012f02]⟩,⟨2,0x2a439eb664a0a2b84bf0,0x201001010011,[.raw 2 0x3f7ddf5 10 0x13c020136012e012506]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1576.length) := [(0x18fefa7d9aa87d61ff8,3,40),(0x3704ba80f66cf493516,3,41),(0xde63e75cde82fa1f1c,7,40),(0xef50d78f63f0739e542,11,43),(0x13e2a8a165d8947c23f2,14,60),(0xb31b0b0ce4999d050af8,15,36),(0x1bad5736de354b434436,15,54),(0x25f42ed6b71d15f3e504,16,36),(0x27e69990547810035cb8,16,45),(0x60da0d0d4a61fc57445c,16,54),(0x5c5692b4bc65fdb5e2ca,17,52),(0x10d636c913fec0132554,18,36),(0x32cdf5492bda7fffe938,18,52),(0x6d169acfeead40c4f98,20,54),(0x4f073fe12b8ddc34613a,20,55),(0x64cf298c0561cac77e1c,20,56),(0x4204f4fdf25c4a0e574,21,23),(0xbd4469f42d500b193a0,21,24),(0x3907a4df629ac476a8,22,52),(0x1eeee782457fb73d4174,23,29),(0x1e3fe9c8f43f42db688,23,40),(0x13e2a8a165d8947c23f2,23,49),(0x97f8edc333324760c04,23,55),(0x3c5a5ef6583f4eb9241e,23,56),(0x62817e41f9944826640,24,32),(0x21835faae0d91311716,24,40),(0x3477d49256d7ed2c22,25,42),(0xa1b2b87dec7bea2aa20,25,55),(0x3ee780662a289a8083f2,25,56),(0x4cada574aaa76ce10e88,26,36),(0x3a3b36a006ab5a39f244,26,54),(0x18844cb9553dd40aeba,27,49),(0x1898ca0c9c2cc07fe7d2,27,54),(0x3d4b7698ee3e9a19657c,28,36),(0x38961c1fa9fc05dd8ae6,28,52),(0x5dab34d71184c88dbd0,29,31),(0x5c77092406155e713b1a,29,49),(0x199202cc8383b3a1dd00,29,54),(0xfe49c5018e71f41438,30,32),(0x839b45275e67974f590,30,36),(0x201e9d93376f2ed0c2f0,30,39),(0x10e45789a10105733368,30,45),(0x22ec31cc00151985e86,31,40),(0x8b84785d596f1eb61fe4,31,49),(0x43c7c44b79007cfacce,31,54),(0xd98e6f0dbcf3877b79c,31,57),(0x1d3f81a4c44e3a82920c,32,32),(0x1947a605702ca3a8754,32,36),(0x12b26ede0af653a9671a,32,39),(0x18e6f29b9ef94dcc1fc8,32,46),(0x1d8524b3ad71461172ce,36,42),(0x143398d08feb1be383,38,38),(0x4eecf8ae3f85e65f7,38,43),(0xee17c44e43c8711684b,38,49),(0x1c1d9a239c9e1371067,38,60),(0x95b8246b97997b523,40,40),(0x1634d683e38ac7b2aca,40,43),(0xf8fd51e98d1f4c03324,40,45),(0x4ec8349cf304b147c9d,40,46),(0x19b9e3390bdbf24cf49,40,54),(0x13637dc1b08f8de2332,41,54),(0x6180be6e8fc36ea9873,41,60),(0x81ce451181935d2c25e,42,44),(0x8cd2a2af5c02db05915,42,45),(0xfc07bb72a74a732d1d,42,55),(0x2421e114d28c8c49f76,42,60),(0x5a1ca2d10c19a98367b,43,44),(0xc63752175d7520bc8a4,43,45),(0x3a32cdf7b56c4eb62c2,43,46),(0x826a7698721959b08c,43,48),(0x36be3447917d683b66d,43,53),(0x57f67365c4a31a98f86,43,55),(0x4f9c92bef0e3d9d7852,43,57),(0x51d417c360ff12a1d3d,43,60),(0xc4201247e660a9835b24,49,56),(0x515eb815b2f3a9c7407,53,60),(0x21840a35fb8b02e583d2,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1576 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1576

namespace W113Vega13.C08.N1578
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1578
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1578.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1e3ead0d3d5024d52f50,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,0xe4268062486082780bb94,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0xe4bb430f808ba8e2fe30,0x1010010101120,[.raw 2 0x1df775f 17 0x12d02053d053b0537061d021802120f0d]⟩,⟨2,0xbb6525cd3b064bfb1c79a,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x42dbf014ea5fd898d91c8,0x111021000011,[.raw 2 0x357dff5 34 0x1310201c83d7d3c4b3a02932d102b062604a624321901a0181e121411140f05d519]⟩,⟨2,0xa44fd7687a00a90dcb740,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x55a30ba28921eb22442a0,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x9c43d49172891870c70b8,0x1010210101100,[.raw 2 0x1df775f 17 0x13c02053d053b0537061d021802120f0d]⟩,⟨2,0xc3cbae15b7f7e4af45a0,0x101021010011,[.raw 2 0x377ddf5 37 0x4a63d048d3b089a3104a62c162b012901260a1b141a01d21901c81801dc0d0cd919013c02]⟩,⟨2,0x6774ee6ced9f508b9dcec,0x101201010011,[.raw 2 0x377ddf5 17 0x53d053b0537061d021802120f0d013c02]⟩,⟨2,0x47da200fa6974c325d922,0x1010010101210,[.raw 2 0x1df7777 28 0x12d027d3d02c5384b3702ac354b2e192c072b022a50203c1102de15]⟩,⟨2,0x1f4c6ede6c977a28808b8,0x211011001011,[.raw 2 0x3d75f75 10 0x131020304013a022404]⟩,⟨2,0x1c328e8cd3d43d595c9ec,0x1010010001211,[.raw 2 0x1df7f75 25 0x13602053d0a3a0a380a370535052c0a240620021d02180f15]⟩,⟨2,0x5389e390790e05e4cce94,0x1000120111100,[.raw 2 0x1fdf55f 34 0x1c83d7d3c4b3a02932d102b062604a624321901a0181e121411140f05d519013102]⟩,⟨2,0x6edd5f802563026e1ad68,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x4235903fffca0125d8e7c,0x1100001010211,[.raw 2 0x17fddf5 14 0x13b020c020606013c0138012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1578.length) := [(0x12fc731745945719549dc,3,40),(0x9e2cc7866cce0a5415678,13,49),(0x325b003b6ef9ce58b51870,13,54),(0x91c855d0bfc3c939dbb94,14,49),(0x13b3c8db2deb1d2f6f2248,14,61),(0x141d2d1188075c29eb7510,15,45),(0xa8d9af446094e2973b61a,15,61),(0xe7956ebfa687b2482b8c,16,43),(0x1a9d71d03c42feb1e46050,16,60),(0xa2da4961a60e639d32eb4,17,52),(0xa2da4961a60e639d32eb4,17,59),(0x56c7159ab5eaa57a52308,18,18),(0x49a1809ab7038ee24e70,18,25),(0x518b56684408ae8066988,18,44),(0x19ecee39364b8991540554,18,53),(0xf2a9a6e7e9c2fbe550820,18,55),(0x13863af16e3f58b3532e4,18,58),(0x73a300e77fe05931dd024,19,52),(0xeb2199e3d6c1f65eb7390,19,59),(0x4d1ec507c6cd43692ac14,20,25),(0x4be74226c8604b8f8506c,20,56),(0x1a4df8cc22825656ec314,22,25),(0x1ee162e1f8a053671f1ec,22,52),(0x367897b2ff0f863121e48,22,54),(0xdb66a7cb1d163751b95c,22,55),(0x86e789040022fb72a852a,22,61),(0xee129afcb2535655c338,24,39),(0x4916df57ca75e82959734,24,45),(0x1d503ba332d5c53bb70048,24,60),(0x57cd6cf8fed798d40a0e,25,42),(0x924975566bea10e7f294,25,43),(0x4d110877b31d20ce0620,25,47),(0x6201a0cfabc34325e164e,25,55),(0x6201a0cfabc34325e164e,25,58),(0x79d6fa02801a4f13f30bc,26,52),(0xa2462ddc463a96d731cb8,27,45),(0x19ca9f7ecf862ad02ea948,28,61),(0x882c172e078ba8667dd48,29,29),(0x6af3c9b787a49c7699f88,29,32),(0x23354ca74139b60ad96c,29,38),(0x1549c06702139ed2510a9c,29,56),(0x640c0cea963de76f0b2d8,29,61),(0x51fd9390fcc5c01fe838,30,43),(0x183768e56f818de37be756,31,45),(0x2b4282afd61470de548b0,31,49),(0xdc122589313277cd793c4,31,54),(0x1c09496edb4dfa376490,32,38),(0x10f11ea61a0e031958a60,32,40),(0xc11b4e36031b5adca7236,33,61),(0x7fd7f1c4ffa236fa7224,36,38),(0xa6a373dc78560c977eec,36,43),(0x27398deacb6be9414d239,38,45),(0xc740e2cb1a34dba57c0c,38,49),(0x2785485a829f8c794df4,38,59),(0xd41fe4e17213bb2819e0,38,61),(0x3f4ef282f5e6a016b04f0,39,39),(0xdf57e45e67ebaef84fc,40,40),(0x53692927ea067b200106,40,43),(0x2435651983d586ed79810,40,44),(0x50915ac0db6d07f19f3a,40,49),(0x40c52b4a286ccebd0e71c,40,56),(0x2d7e00be373fa16db48c,41,43),(0x2ed216549c8032cbf728e,41,61),(0x101d697bb1f3d7f51f862,42,45),(0xf1cb71441cac33b61150,42,55),(0x25d4812839f70472794dc,42,61),(0x13b7304a1142c7f8f76e,43,43),(0x5a86d6c341ec76ecea08,43,44),(0x3080a7c0529cc9cd45c14,43,45),(0x218595f33d5c9b6c3cf24,43,46),(0x14e6946173b42bf87214,43,59),(0x1030def3db360c8f044a5,43,61),(0x942957f47c1be94e51d68,49,54),(0xfee32fa268c779f36db12,53,58),(0x26bd745a47d3519ffcc5ba,56,56),(0x7f7d4ce27c35b7167ea58,58,61)]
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
theorem conclusion : AffineWireTree.Solves t1578 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1578

namespace W113Vega13.C08.N1580
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1580
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1580.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x671e053d858021364702a,0x1211011000011,[.raw 2 0x1d75ff5 13 0x13e0136013101250209012e02]⟩,⟨2,0x67bf7a7809d78d28cd8894,0x1101001010021,[.raw 2 0x177ddfd 6 0x13e02012702]⟩,⟨2,0x16b57c4c9911672f3cce74,0x211011001011,[.raw 2 0x3d75f75 10 0x131020304013a022404]⟩,⟨2,0x379698eacb142c2fe451ce,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x2fe2192c3918350e3a951c,0x200100111100,[.raw 2 0x3fdf55f 13 0x12e02013e0136013101250209]⟩,⟨2,0x406d4b197e197a15eb504e,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x22bceec875bbf265255e8e,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x13e02013c0131012e06]⟩,⟨2,0xb36f332e1e67c825649478,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x2e510d8addd8cfeb889bde,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020c04012c02]⟩,⟨2,0xbf7fc0fa230df5b38f6ea,0x1011010000211,[.raw 2 0x1d77ff5 8 0x12f02012e020604]⟩,⟨2,0x2e9d50a8cc51ef4779c3c6,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x237386a00a755cabc05f2c,0x101201010011,[.raw 2 0x377ddf5 19 0x13b0138013501340131012c0224020f013c02]⟩,⟨2,0x3e80a71c89708227828e8c,0x2101001010011,[.raw 2 0x377ddf5 6 0x13e02013c02]⟩,⟨2,0x1325ee665541bb0af9879e,0x1010011001211,[.raw 2 0x1df5f75 14 0x136020604013a0138012c022408]⟩,⟨2,0x129b78fcd50fa6112960ca,0x1010210101100,[.raw 2 0x1df775f 19 0x13c02013b0138013501340131012c0224020f]⟩,⟨2,0xed456d26ecc33c32c9d2,0x111011000021,[.raw 2 0x3575ffd 10 0x13102013c013b013406]⟩,⟨2,0x1f8817496867b3660a8d8,0x1021000111001,[.raw 2 0x1f7f57d 8 0x13d020304013902]⟩,⟨2,0xa6141b56b8cf16313c4a,0x120111000110,[.raw 2 0x37d5fd7 8 0x13902013d020304]⟩,⟨2,0x140562169fc0066bd2ddfa,0x120111001110,[.raw 2 0x37d5f57 8 0x139020304013d02]⟩,⟨2,0x41e2768f23f70ec58e8c8,0x1021000110001,[.raw 2 0x1f7f5fd 8 0x13d020139020304]⟩,⟨2,0x1bf2d2de721d7e018080a8,0x1000100111120,[.raw 2 0x1fdf55f 10 0x13c013b013406013102]⟩,⟨2,0x12063d18009c32b69ee88,0x1010010101210,[.raw 2 0x1df7777 12 0x12d0201380135012e020608]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1580.length) := [(0x24054de7bf169c0de34954,3,40),(0xa194b28b4d21ac4eb2434,6,20),(0x1cb881b82eeac1a4a196958,6,29),(0x825e06c97ac745fc39834,13,54),(0x3235674dc008ad2de47fb8,15,45),(0x45cdf69f3ee29e8496379e,15,54),(0x1192bc270bea1b61466d124,16,36),(0x772a48cd8a798a5319fa6,16,43),(0x96c9aa1318c7fac6b2e520,16,54),(0x8a29282810fb89f9f15bd8,17,52),(0x1dd2fba7ee3ef1a2bae8660,18,52),(0x1e581a3d14d4e8c126e74,18,59),(0x4b2be97602fe7bf744b2cc,20,52),(0x5b7e4f1805a1aa5f20ced8,20,54),(0x427558ebd2879ddaca1506,20,56),(0x1a6ee736322c395835e1f2,21,45),(0x5e40726ec4ea4d6e90386,21,56),(0x3f48746b4d08d5a5499890,22,52),(0x77cf4afd9d966648b7094,22,55),(0x1569b3feb95604ed804bf88,23,56),(0x5b0612d6545685c56996e2,24,60),(0x4e2d28a0ccaa536b6cee0c,24,61),(0x4e2d28a0ccaa536b6cee0c,25,55),(0xb9bd2ea34f60d9b0fd0970,25,56),(0x7611d5ed7aa17c4cf1a6c8,26,36),(0x389167ac08465d99ec2bec,26,45),(0x3893ebab033093f3771848,26,54),(0x6f02215430b6efe8fcc140,28,36),(0x34ac96eb99ca71e14e6946,28,52),(0x1faa97c533648102ac7a8,29,38),(0x4624989cc8a8b881a4c432,29,44),(0x75ec967e57ed6d31069004,29,49),(0xca545ee3f8046963462b18,29,56),(0x7f4c30b2d04a2540f7f704,30,36),(0x106879c4445a55bbf4264,30,43),(0x8d475c8bc6df45e7415ace,30,45),(0x23bca871844d75140cf3fa,31,39),(0x4f3034e877c7f5ee01c0fa,31,45),(0x1dfd112efb894c5a158ccd0,31,49),(0x1c123465a31a416d7d0277c,32,44),(0x6b57145ef5a7d4a752ed02,32,46),(0x3865c4b9b925c756aaa3ac,36,42),(0x2b6f1cc6f66b634190df88,36,43),(0x28edd0411041b8909c1589c,36,46),(0x11cef572706abdb46baf36,38,45),(0xe2f836386b6b8bfb0f610,38,49),(0x719e0bb114cbbcae2ae91,38,54),(0x87e9d1dbe491df86c0a2,38,56),(0x5bb14887c50fbbc3035ff,40,43),(0x628efac74a43796f0b81d,40,54),(0x1cdf12fab63af4172ee68,40,57),(0x5bb3152d749be281ad5cd,40,59),(0x9c88784ef3cd7ea4b6726,41,54),(0x247bdb4ebd0c3f503cd47b,42,44),(0x17d3987b2859ddb1baf5f8,42,45),(0x428f47deb7321d44819a0,42,52),(0x4064a5c871854d5b9c3bc,42,55),(0x12fb703f56e0c3735cfc93,43,44),(0x24cc17af3a505ab90dded6,43,45),(0x1d1b222039ad3e60913106,43,46),(0x82dfb727253dce6c9a239,43,55),(0x1523094a79ba6dc3995c8c,43,57),(0x2c0e98eb8d198303802f2d,43,62),(0xc7534e2f2aba05e508421b,49,56),(0xc07c065fe45b9934bb4b1b,52,61),(0xa861df144e0867dd98f3b1,56,56),(0x3fd044e3e24ee3187da874,56,57),(0x2be93e6d2a0bd17c9ecc19,59,59),(0x1868552a132bd6dc4d1ed4a,59,62),(0x118b7ecf411513e6781cc74,62,62)]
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
theorem conclusion : AffineWireTree.Solves t1580 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1580

namespace W113Vega13.C08.N1581
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1581
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1581.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xb9674dc55d530b5b0b3db566,0x10210101100,[.raw 2 0x3df775f 23 0x13e020a3b053714350a34021f021d02140210020d1913]⟩,⟨2,0x14d605722f1309e2a751fab5c,0x10110201100,[.raw 2 0x3dd7f5f 19 0x13e02053b0534142304130212020e020d140f]⟩,⟨2,0x129d03cdcc8bb77d6aa69708,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,0x919a9d08331ac33ac8b2bade,0x1101001210011,[.raw 2 0x177ddf5 19 0x53b0534142304130212020e020d140f013e02]⟩,⟨2,0xfd141b91768adf7c4acd6bc4,0x1101201010011,[.raw 2 0x177ddf5 23 0xa3b053714350a34021f021d02140210020d1913013e02]⟩,⟨2,0xaa6424c00d4d4eaebdd108e0,0x211011001011,[.raw 2 0x3d75f75 10 0x131020304013a022404]⟩,⟨2,0x1d7d72d6444f2e72bfe6bc278,0x110010000112,[.raw 2 0x35f7fd7 21 0x13302023e013d013b013702350134020604030211]⟩,⟨2,0x58f27d24d81faab9ddddde94,0x110010001112,[.raw 2 0x35f7f57 23 0x1360131012e06023e013d013b0137023501340206020f]⟩,⟨2,0x42278c9523b32a10c1a0b6e,0x1010210101100,[.raw 2 0x1df775f 19 0x13c02013b0138013501340131012c0224020f]⟩,⟨2,0xa99486c18b8b8a8ebd1d2986,0x1100100110200,[.raw 2 0x17df5ff 12 0x13a02240401380206020306]⟩,⟨2,0x5530fd65a32cab79cae5374e,0x1100100111200,[.raw 2 0x17df57f 10 0x12e020c040138020604]⟩,⟨2,0x3abcd0dc40329cc24aed9782,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x954d05dedd6fba6cf4342b20,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020c04012c02]⟩,⟨2,0xf972980baa37b122d2d8508e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x365a43ddec128296c7b8d77e,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x96fa76f597287917b6263482,0x1010011001211,[.raw 2 0x1df5f75 33 0x136020604018c3e6e3b783a0f3905381e372835642c022a261d1a180a1401c819]⟩,⟨2,0x25f9947816d52ba2ca9daade,0x1010010001211,[.raw 2 0x1df7f75 29 0x13602053e053b053a053905380a370535052c0420021d021802110f19]⟩,⟨2,0x4d8cc876be85b1e6285f8c78,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x95c88df4e4ea504bf182d78,0x1001101111002,[.raw 2 0x1f5d57f 21 0x23e013d013b013702350134020604030211013302]⟩,⟨2,0x2421091ea9d9e27f8ca26668,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013302]⟩,⟨2,0x2121da05000cf88ca6660d14,0x2101101010001,[.raw 2 0x375ddfd 6 0x13502012d02]⟩,⟨2,0xa304c166f72f2690d513bcde,0x1000100111102,[.raw 2 0x1fdf55f 31 0x283e0a3d143c233b0f3719360f3514340532012b0a2408120a11321b013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1581.length) := [(0x4f37af4f03feb0bf50ae197c,3,40),(0x506e167d7394a4a46e7f6248,13,24),(0x43042621daa0ca53aa91956,13,43),(0x40b95d16aefe39ffc75b1f2da,13,54),(0x1817063a1f4804d786bd7a3f4,13,56),(0x2652b7f9a40671393bd6be12c,14,49),(0x238444a4cece7103de6180a2e,14,54),(0x9ea10ed5193b818d04b0fb2c,16,17),(0x1935eb2e07d4e87d685989fc8,16,32),(0x90cbb46a1e7a3bac83af8ea,16,43),(0x12a7976b4ff5fd5ab77798e8e,16,52),(0x41f3b6b8dc0cd8cb0097672cc,16,54),(0x3147293e3a2ad4aaaf04024be,16,59),(0x41ccedf17d3600344d5a8f214,17,59),(0xa8660e7bb323d95b73ff2cd4,18,52),(0x10162e1911499b358a3c78424,18,53),(0x484f85f1c6de8d2c529a478b4,19,52),(0xe9019b104cefc18a98ca672,19,53),(0x2d9b26c994760a5c6b96501fa,19,59),(0x7532541c8bbdc547be0b453c,20,24),(0x50f6a916ddedd7ab901492a4,21,57),(0xbe8f7c3f131b8b27123f731e,22,53),(0x67cddf9038362e39d8fca734,22,54),(0x1dde02f6f1ef735d00e49c3c4,22,57),(0x1ba637d12f14bf3f508176d70,23,49),(0xa7f7a7485921deb02ad09224,23,61),(0x1e3fb3bf836754e135f69448,24,24),(0x7b2f88c5d0e5cf829c7276,24,41),(0x4395dc1e60043bf7b92866cfe,24,45),(0x1f7d3b16409284a2840e2575e,24,61),(0x69f7af0bb9cb902fa2636024,25,25),(0x2a6c07ebe1c7636306f9340ae,26,52),(0x143bb4f47deab6ec448a221cc,26,54),(0x15b92e157dd6b75561f9885da,27,49),(0x4551f382010c8102fee3657e,27,52),(0x84805a4683b791ac1f8735c8,29,29),(0x9de1449314f7f5cb0a40331c,29,31),(0x74bbaf1a314b86cdda4bc08,29,38),(0x485752d4ea40d43514673fb2,29,49),(0xfae7f3b9829360fc252e54cc,29,53),(0x14a904a7ffb38004ecfe2767c,29,57),(0x16d5e76a08a19e5a8f9cef346,31,45),(0x30a014e92c6a650f8dffc78a,31,61),(0x18d0e3bc74d78652377d6d048,32,36),(0x1eff8fc65677c8fda904399c0,32,44),(0x331ced87cd138121c1664c44e,32,57),(0x3a43c3d849e1cd3aca5dfb02,36,42),(0x976e1d6310f75289daa948fa,36,43),(0x3e2c2bbd45967bd8a0f5b08,36,58),(0x420d6431805bfadefa9bf9430,36,61),(0x7872e5ec5f803884de3490c,38,44),(0x2cd917f12e374c00febc55a6,38,49),(0x60b29c9bd541bdba73edfe47,38,62),(0xcb8f81f8471b7778bab6a13,40,43),(0xa3134ceca27e986be85e7f1,40,44),(0x8af09761369af4117a5249d0,40,52),(0x1622b9a6ed521df14014daa7,41,53),(0x2ecc21f117e04e605f76dda1,41,62),(0x698bebc6e9bcc32d843470bf,42,52),(0x3adde94504a51d1447c8c9c2,42,54),(0x51b60af8a04cb21a0f8541c4,42,55),(0x822b50d28e621070839bcace,42,59),(0x2f6a843cc4e61782416704db,43,44),(0xaa272d3e933b9e0c868d6eb2,43,45),(0x30046235666754456c2e2daa,43,49),(0x913617c45190ef4d5dc4e2fb,43,59),(0x10a0d69cd102bac2c126be1ba,49,56),(0x38e3dee4a7671eff405c9f610,56,57),(0x4ddae97ba002e0f519c2feb9,57,61),(0xc3af181d13b94ff8246243401,62,62)]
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
theorem conclusion : AffineWireTree.Solves t1581 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1581

namespace W113Vega13.C08.N1583
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1583
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1583.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,40316,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,1227,0x1011011000211,[.raw 2 0x1d75ff5 8 0x12f020604012e02]⟩,⟨2,41431,0x110020000111,[.raw 2 0x35fffd5 10 0x13302013c013b012e06]⟩,⟨2,23849,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,79148,0x211011000011,[.raw 2 0x3d75ff5 8 0x13102012e020c04]⟩,⟨2,0x1fde7,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x35266,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,67517,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020135022304]⟩,⟨2,0x20eaf,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x1a71e,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13c02013b0133012e06]⟩,⟨2,29265,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,35748,0x1001011020011,[.raw 2 0x1f75ff5 31 0x13c024b3a4b384b3601e12e642d012b0628322446203c1d14140a1002c519]⟩,⟨2,35917,0x2101101010001,[.raw 2 0x375ddfd 6 0x13502012d02]⟩,⟨2,54195,0x1101201010001,[.raw 2 0x177ddfd 6 0x13502012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1583.length) := [(4553,0,0),(9528,0,1),(9222,0,2),(9085,0,3),(8903,0,4),(8458,0,5),(9214,0,6),(8827,0,7),(9329,0,8),(9285,0,9),(8664,0,10),(8352,0,11),(9359,0,12),(4349,1,1),(8710,1,2),(8945,1,3),(9499,1,4),(8902,1,5),(9008,1,6),(8977,1,7),(8921,1,8),(8947,1,9),(8852,1,10),(8932,1,11),(8997,1,12),(4534,2,2),(8867,2,3),(9435,2,4),(9232,2,5),(8921,2,6),(8803,2,7),(8681,2,8),(8713,2,9),(8956,2,10),(9080,2,11),(8717,2,12),(4457,3,3),(8932,3,4),(9073,3,5),(9052,3,6),(9240,3,7),(8738,3,8),(8880,3,9),(9141,3,10),(9451,3,11),(8780,3,12),(0x3ebde,3,49),(4450,4,4),(8719,4,5),(9005,4,6),(8822,4,7),(9028,4,8),(9044,4,9),(8811,4,10),(8667,4,11),(9012,4,12),(4779,5,5),(8687,5,6),(9087,5,7),(8960,5,8),(8866,5,9),(9270,5,10),(9226,5,11),(8915,5,12),(4771,6,6),(8966,6,7),(9016,6,8),(9128,6,9),(8996,6,10),(9026,6,11),(9120,6,12),(0x3f481,6,29),(21004,6,44),(0x25a96,6,49),(0x291173,6,52),(4491,7,7),(9512,7,8),(9292,7,9),(9107,7,10),(8799,7,11),(9372,7,12),(4218,8,8),(8790,8,9),(9161,8,10),(9817,8,11),(8520,8,12),(4471,9,9),(9093,9,10),(9473,9,11),(8746,9,12),(4597,10,10),(9200,10,11),(9129,10,12),(4253,11,11),(9711,11,12),(4259,12,12),(0x3c377,12,46),(0x6b93f,12,52),(0xd23b9,13,54),(6700,15,54),(4721,16,43),(0x93e3f,20,54),(3424,24,43),(0x19527,24,49),(25331,24,54),(0x2b779,24,55),(0x25776,24,56),(0x34128,28,54),(0xa1ba6,29,36),(1537,29,38),(0x8999e,29,44),(56742,29,45),(0x1ffd3,29,46),(56006,29,54),(0x23ad3,29,57),(0x6c4c3,29,60),(0x347df,32,54),(0x8e09f,34,36),(0x1b425b,35,44),(0x1a0589,35,54),(0x118ef8,36,36),(5317,36,43),(0x455b3f,36,45),(0x36160,36,55),(0x1304e5,36,56),(2456,40,43),(12644,40,54),(20526,40,55),(34282,43,44),(10404,43,49),(16684,43,53),(12813,43,55),(13398,43,60),(0x37706,44,49),(0xb79e3,44,50),(0x308b9,44,53),(0xa37d3,44,54),(0x47424,44,55),(0x1d030,44,56),(0x1afdc9,44,59),(0x77e6d,45,45),(0x53b25,45,52),(24026,45,54),(0x193174,45,56),(0xbe276,45,60),(58357,46,50),(0x36450,46,53),(0x58109,46,59),(0x1d4e3,49,49),(0x1b22ab,49,56),(0xc48a9,49,57),(82378,51,57),(39140,52,54),(0x104fbf,52,58),(89104,52,59),(0x30cbe,53,55),(28465,53,58),(0xc3361,55,60),(0x899cf,56,57),(0xcf6aa,56,59),(0xed211,56,60),(0x3e247,58,58),(0x4052a,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(529,![5,-3,-33,-1,1,7,-40,21,18,8,8,6,3]),(93612,![2,-1,0,0,-3,1,0,-1,0,0,-3,3,4]),(7806,![1,-1,1,0,-4,1,1,4,1,2,-3,-2,-3]),(505,![19,0,-5,-19,6,-2,-1,19,-40,-21,1,38,-34]),(1629,![40,7,-27,-3,13,-39,25,1,8,14,-11,-6,8])]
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
theorem conclusion : AffineWireTree.Solves t1583 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1583

namespace W113Vega13.C08.N1584
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1584
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1584.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x7e412f3,0x211011000011,[.raw 2 0x3d75ff5 8 0x13102012e020c04]⟩,⟨2,0xaf97b7f,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x1396ea,0x1011011000211,[.raw 2 0x1d75ff5 8 0x12f020604012e02]⟩,⟨2,0x194c7b4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,0x5f13241,0x110010000112,[.raw 2 0x35f7fd7 31 0x13302323c193b0f3823370f3623352834032b02180417081128062803501b]⟩,⟨2,0xa4675e2,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x6d299a9,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013c02]⟩,⟨2,0x6f5dbb3,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020135022304]⟩,⟨2,0xf5672e,0x110100201110,[.raw 2 0x35dff57 13 0x13c0201041937012b01261907]⟩,⟨2,0x15e4e50,0x110100201100,[.raw 2 0x35dff5f 23 0x13c0201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x212945b,0x1001011210001,[.raw 2 0x1f75dfd 13 0x1937012b01261907013c020104]⟩,⟨2,0x4367a99,0x1020010101110,[.raw 2 0x1ff7757 26 0x12d02193c193b32384b351931022b0128012614201e1d019615]⟩,⟨2,0x77faff,0x1101201010001,[.raw 2 0x177ddfd 6 0x13502012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1584.length) := [(57986,0,0),(0x1c4c0,0,1),(0x1c1ff,0,2),(0x1c57b,0,3),(0x1c044,0,4),(0x1c199,0,5),(0x1c965,0,6),(0x1c66c,0,7),(0x1c86a,0,8),(0x1c973,0,9),(0x1c562,0,10),(0x1c79f,0,11),(0x1c858,0,12),(58274,1,1),(0x1c505,1,2),(0x1c1bf,1,3),(0x1c2e4,1,4),(0x1c2e9,1,5),(0x1c6e3,1,6),(0x1c69c,1,7),(0x1c564,1,8),(0x1c6ff,1,9),(0x1c41c,1,10),(0x1c3f7,1,11),(0x1c548,1,12),(58190,2,2),(0x1c5c7,2,3),(0x1c4ec,2,4),(0x1c75c,2,5),(0x1c368,2,6),(0x1c4c3,2,7),(0x1c3df,2,8),(0x1c366,2,9),(0x1c57d,2,10),(0x1c456,2,11),(0x1c3d1,2,12),(58844,3,3),(0x1ca1c,3,4),(0x1c637,3,5),(0x1c09e,3,6),(0x1c00e,3,7),(0x1c347,3,8),(0x1c0de,3,9),(0x1c67b,3,10),(0x1c61a,3,11),(0x1c172,3,12),(0x42b66069,3,29),(0x4c5ee398,3,44),(0xa75c6847,3,55),(0x722b06b7,3,56),(0x550634a1,3,59),(57792,4,4),(0x1c860,4,5),(0x1c485,4,6),(0x1c433,4,7),(0x1c5ac,4,8),(0x1c463,4,9),(0x1c790,4,10),(0x1c6e7,4,11),(0x1c4af,4,12),(58897,5,5),(0x1bf9a,5,6),(0x1c3a7,5,7),(0x1c14c,5,8),(0x1bf27,5,9),(0x1c51f,5,10),(0x1c30a,5,11),(0x1c2e7,5,12),(58297,6,6),(0x1c5d1,6,7),(0x1c595,6,8),(0x1c78e,6,9),(0x1c30f,6,10),(0x1c400,6,11),(0x1c569,6,12),(58200,7,7),(0x1c48e,7,8),(0x1c5af,7,9),(0x1c340,7,10),(0x1c30d,7,11),(0x1c580,7,12),(58016,8,8),(0x1c600,8,9),(0x1c3b8,8,10),(0x1c49d,8,11),(0x1c4f4,8,12),(58343,9,9),(0x1c351,9,10),(0x1c44e,9,11),(0x1c55b,9,12),(58001,10,10),(0x1c46d,10,11),(0x1c2da,10,12),(58022,11,11),(0x1c457,11,12),(58205,12,12),(0x9a7da54,12,46),(0x49ebc80c,12,52),(0x3c23bb3c,12,60),(0xba6a724,13,52),(0x22b92d61,13,54),(0x29dc952,13,55),(0x49f5257,13,56),(0xc35aa27,13,60),(0xb8d5d8d,14,52),(0xa70412a,15,54),(0x71cff52,19,52),(0x107ac2f9,20,54),(0x188a491,21,52),(0x2efcd08,21,54),(0x7d264fb,24,29),(0x3c083,24,43),(0x186837b6,24,45),(0x1e5551e7,24,55),(0x1fce0b20,24,56),(0x2da5be6,24,59),(0x15907836,24,60),(0xe2d0282,25,52),(0x2ca2760,25,54),(0xf88ecf5,25,55),(0x12eec062,25,56),(0x11ac6a87,26,54),(0xae970d7,29,36),(0xb479499,29,44),(0x1d24deed,29,57),(0xe3a41cc,30,54),(0xed7c841,32,52),(0xdbd690,33,52),(0x571fcc,34,43),(0x7806de1,35,36),(0xa559b43,35,52),(0x1fd9c89a,35,54),(0x69b22b6,36,43),(0xc0e7b2e2,36,45),(0x427cdb23,36,52),(0x9026de40,36,56),(0x2e993bc4,36,59),(0x46aafac4,36,60),(0x1a0c113,38,54),(0x168094f,38,60),(0x2ce323,40,43),(43042,43,43),(0xb9a472,43,44),(0x245057e,43,49),(0x1ae3aae,43,52),(0x800f229,44,55),(0x499dc183,44,59),(0x1670ec16,44,60),(0x10da60e0,45,45),(0xf1a0b68,45,58),(0x4342eae6,45,60),(0x1aa5be44,46,53),(0x1a91757d,46,58),(0x27192d64,46,60),(0x8ac0b05,49,55),(0x9a0db948,49,56),(0x32ff56b8,49,57),(0x13016dad,50,52),(0x1aa5eea7,52,58),(0x19015627,53,55),(0x13fc18d0,55,57),(0x20b39952,56,57),(0x15d05c48,56,59),(0x29c2a45a,57,60),(0x765a14d,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2c9687a,![0,1,3,0,-1,0,4,-2,-3,-1,-2,2,1]),(0x10ba4b,![18,-24,-12,-3,-8,15,-10,-5,3,-14,-17,13,40]),(0xbfc90,![25,-11,-10,40,12,-33,2,-26,11,6,9,22,-7]),(41706,![25,17,-14,-35,-21,-40,30,17,15,32,-12,-1,17])]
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
theorem conclusion : AffineWireTree.Solves t1584 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1584

namespace W113Vega13.C08.N1585
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1585
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1585.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3154f,0x211011000011,[.raw 2 0x3d75ff5 10 0x131020135012e012d06]⟩,⟨2,78265,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1350131012d06012e02]⟩,⟨2,90977,0x1200100111100,[.raw 2 0x1fdf55f 10 0x135012e012d06013102]⟩,⟨2,70397,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,90819,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x31b00,0x210010000111,[.raw 2 0x3df7fd5 10 0x133020135012d012c06]⟩,⟨2,1256,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02012f02]⟩,⟨2,0x1d244,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020135022304]⟩,⟨2,0x1af17,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,32980,0x1101201010001,[.raw 2 0x177ddfd 6 0x13502012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1585.length) := [(10078,0,0),(18905,0,1),(19089,0,2),(19243,0,3),(20097,0,4),(19221,0,5),(19132,0,6),(19114,0,7),(19186,0,8),(19122,0,9),(19122,0,10),(19117,0,11),(19198,0,12),(9747,1,1),(19438,1,2),(19384,1,3),(18954,1,4),(19406,1,5),(19358,1,6),(19525,1,7),(19431,1,8),(19471,1,9),(19449,1,10),(19474,1,11),(19399,1,12),(9270,1,38),(9967,2,2),(19604,2,3),(18598,2,4),(19436,2,5),(19988,2,6),(18878,2,7),(19301,2,8),(19331,2,9),(19382,2,10),(19457,2,11),(19468,2,12),(0x60060,2,45),(9734,3,3),(19026,3,4),(19356,3,5),(19642,3,6),(19134,3,7),(19319,3,8),(19315,3,9),(19384,3,10),(19391,3,11),(19382,3,12),(10326,4,4),(19173,4,5),(18475,4,6),(19637,4,7),(19286,4,8),(19091,4,9),(19187,4,10),(19166,4,11),(19115,4,12),(9681,5,5),(19504,5,6),(19298,5,7),(19342,5,8),(19426,5,9),(19336,5,10),(19327,5,11),(19384,5,12),(10131,6,6),(18769,6,7),(19319,6,8),(19468,6,9),(19311,6,10),(19342,6,11),(19543,6,12),(0x2a0cd,6,16),(57869,6,44),(74696,6,52),(9977,7,7),(19432,7,8),(19482,7,9),(19381,7,10),(19328,7,11),(19264,7,12),(9694,8,8),(19367,8,9),(19418,8,10),(19409,8,11),(19334,8,12),(9840,9,9),(19262,9,10),(19185,9,11),(19488,9,12),(9732,10,10),(19503,10,11),(19305,10,12),(0x36e61,10,46),(9773,11,11),(19288,11,12),(9702,12,12),(0x298e0b,12,46),(0x17fcc7,12,52),(0x3871f2,12,54),(3022,13,43),(0x2fa5f,13,54),(0x5bcfd,13,56),(0x37ed8,15,58),(47372,16,35),(14601,16,43),(3444,20,54),(52354,24,29),(0x1f1bb,24,35),(11466,24,43),(0x346cf,24,45),(0x97301,24,49),(0x238ce,24,55),(0x83d5d,24,56),(0x2a7ad,25,29),(0x5b962,25,34),(0xa18b6,25,45),(0x659e1,25,49),(0x47c21,28,58),(0x52dab,29,44),(0x396e0,29,46),(0x63775,29,54),(0xd3cee,29,57),(40791,29,58),(0x35374,32,45),(0x222c8,32,46),(0x2fd2d,32,52),(0x20050,32,58),(31998,34,43),(0x49391,34,58),(0x13760c,35,44),(0x190a2b,36,45),(0x35ad2,37,46),(0x52fcc,37,54),(16167,38,51),(2714,38,55),(0xc6c64,39,45),(25442,39,58),(652,40,43),(13226,40,54),(16454,40,58),(5044,41,54),(1553,43,43),(5718,43,44),(18835,43,45),(9348,43,49),(17567,43,58),(0x42f3b,44,58),(0x8a448,45,45),(0xa0591,45,46),(0x142d8c,45,54),(0x17d0e6,45,56),(0x1cedf0,45,57),(0x9ed2f,46,47),(0x4e7e1,46,58),(0x142050,49,49),(0x1c3e1e,49,54),(0xd8d4c,49,56),(0x4a5d7,49,58),(76652,50,57),(0x32c67,51,56),(32631,51,57),(0x26369,52,52),(0x37949,52,53),(0xb3724,52,54),(0x11f5af,53,55),(9521,55,57),(0xcd286,56,57),(0x18ccba,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(500,![5,-5,30,13,-28,4,40,-35,-5,-2,-4,-1,5]),(10291,![1,-4,0,-1,-3,1,0,3,2,-2,-2,1,2]),(2997,![3,6,-9,-7,-10,6,11,14,-5,40,-20,-31,16])]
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
theorem conclusion : AffineWireTree.Solves t1585 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1585

namespace W113Vega13.C08.N1586
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1586
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1586.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x518b3,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,41675,0x1011011000211,[.raw 2 0x1d75ff5 8 0x12f020604012e02]⟩,⟨2,0x2ac37,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,0x3a8f9,0x110010000112,[.raw 2 0x35f7fd7 21 0x133020f39053505340a320220061702140a061911]⟩,⟨2,42136,0x1001010111002,[.raw 2 0x1f7757f 8 0x139020704013202]⟩,⟨2,51745,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020135022304]⟩,⟨2,99820,0x1101201010001,[.raw 2 0x177ddfd 6 0x13502012702]⟩,⟨2,15598,0x1101001210001,[.raw 2 0x177ddfd 8 0x135022304012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1586.length) := [(14763,0,0),(29029,0,1),(29042,0,2),(29411,0,3),(29371,0,4),(29470,0,5),(29287,0,6),(29238,0,7),(29020,0,8),(29172,0,9),(29187,0,10),(29447,0,11),(29456,0,12),(15435,1,1),(29201,1,2),(28546,1,3),(29766,1,4),(28257,1,5),(29252,1,6),(29311,1,7),(29483,1,8),(29539,1,9),(30192,1,10),(29288,1,11),(29331,1,12),(15003,2,2),(29123,2,3),(28558,2,4),(29322,2,5),(29510,2,6),(29556,2,7),(29889,2,8),(29815,2,9),(29039,2,10),(28751,2,11),(28824,2,12),(14888,3,3),(29273,3,4),(29807,3,5),(29199,3,6),(29177,3,7),(29008,3,8),(28938,3,9),(28952,3,10),(29470,3,11),(29423,3,12),(0x40b12,3,44),(0xcba93,3,50),(0x5c0a9,3,52),(0xaabab,3,54),(0x59eb3,3,57),(15019,4,4),(29016,4,5),(29120,4,6),(29086,4,7),(28755,4,8),(28777,4,9),(29842,4,10),(29964,4,11),(29770,4,12),(0x29c3e,4,36),(14987,5,5),(29274,5,6),(29216,5,7),(29106,5,8),(29062,5,9),(28681,5,10),(29303,5,11),(29256,5,12),(14697,6,6),(29350,6,7),(29467,6,8),(29531,6,9),(29176,6,10),(29084,6,11),(29102,6,12),(0x2e62f,6,29),(0x6ff35,6,45),(0x433947,6,49),(0xf49a5,6,51),(14701,7,7),(29524,7,8),(29510,7,9),(29233,7,10),(29039,7,11),(29072,7,12),(0x24454,7,52),(14929,8,8),(29835,8,9),(29230,8,10),(28786,8,11),(28890,8,12),(14940,9,9),(29192,9,10),(28776,9,11),(28900,9,12),(14955,10,10),(29466,10,11),(29415,10,12),(14876,11,11),(29687,11,12),(0x7da0c,11,52),(14816,12,12),(8853,12,43),(0x2df7f0,12,54),(0x1ade7e,12,57),(0x263a8,13,57),(95562,16,54),(0x28810,20,25),(0x3af97,20,54),(30383,24,29),(0xfc2b1,24,36),(0x627cb,24,45),(0x61c03,24,49),(0x1fdf7,24,55),(51625,24,56),(61198,24,57),(0x1a5e4,25,29),(44913,25,52),(0x2bf5e,25,53),(0x8c0af,25,57),(0x2ff88,29,31),(0x8b47c,29,36),(9660,29,43),(0x92444,29,44),(0x10c6f3,32,36),(0x507e2,32,44),(0x80cdf,32,45),(0x26c19,32,49),(0xccf93,34,36),(0x30d240,35,36),(37371,36,38),(0x9a55e,36,39),(19762,36,41),(0x2afdc,36,43),(0xd35cf,36,45),(0x415eb,36,46),(0x99ae7,36,56),(5734,37,43),(85777,37,46),(0x267bf,37,54),(22896,38,55),(21919,38,56),(62331,38,57),(48328,40,52),(10666,43,44),(88511,43,45),(88084,43,49),(61547,43,57),(0x2e70a,44,46),(0x2fe23,44,52),(0xd01d1,45,45),(0x2344be,45,46),(0xd1459,45,52),(12132,45,54),(0x96609,45,56),(0x69b66,46,49),(0x15612e,46,50),(0x2a6e0,46,52),(0x1c33ee,46,57),(0x1af63a,49,54),(0x1e5e80,49,56),(0x45a1e,50,54),(83422,51,52),(0x57b7d,51,53),(0x11389d,52,55),(0x27bd6,52,57),(0x124fbd,53,57),(0xcb522,54,55),(0x9c51c,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(94994,![0,1,4,-4,-1,1,0,-4,-1,-1,-3,2,4]),(413,![9,5,-37,11,40,-1,-13,-15,-32,-32,15,31,26]),(33031,![2,-1,-1,-1,0,-2,-2,3,1,1,-2,-2,4]),(1953,![8,-40,0,20,-8,27,-1,-2,-8,-8,-23,0,1])]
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
theorem conclusion : AffineWireTree.Solves t1586 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1586

namespace W113Vega13.C08.N1588
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1588
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1588.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x90f934b630fbab487054,0x1011010000211,[.raw 2 0x1d77ff5 19 0x12f0205390537052e0420021f021802110f0f]⟩,⟨2,0xff955692e548de30de24,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x29457c0fba33f0fc9a0d0,0x210010000111,[.raw 2 0x3df7fd5 8 0x133020138020904]⟩,⟨2,0xa5dfda8deee90d6f6e8,0x211011000011,[.raw 2 0x3d75ff5 8 0x13102012e020c04]⟩,⟨2,0x22df8d67ee1b1afec2dc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x7462ee843cede26a6524,0x211010000111,[.raw 2 0x3d77fd5 8 0x133020904013802]⟩,⟨2,0x460cdac8561ccc5b450c,0x1210011000011,[.raw 2 0x1df5ff5 12 0x1390136012506012e020904]⟩,⟨2,0x1baf5dc31775fef5f35d0,0x1101001010021,[.raw 2 0x177ddfd 10 0x139020c020906012702]⟩,⟨2,0xb20cca668d016d9f7950,0x1010020001111,[.raw 2 0x1dfff55 23 0x136024b393231192c012b012a192732250a2028184b13]⟩,⟨2,0xf90fb6adb67a6afef82c,0x100101111200,[.raw 2 0x37dd57f 19 0x5390537052e0420021f021802110f0f012f02]⟩,⟨2,0xe38a5a292bd3db99e950,0x100100211100,[.raw 2 0x37dfd5f 8 0x12e020137020a04]⟩,⟨2,0xfef54776eb29bb2effd0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x763be6b197585c8d004,0x101101010021,[.raw 2 0x375ddfd 17 0x539011d011b011801140112050d012d02]⟩,⟨2,0xbaf86af9c9fc5ccf12d8,0x1101001210001,[.raw 2 0x177ddfd 8 0x135022304012702]⟩,⟨2,0x18db33eaecc48da608974,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x55be398bb20e2304b14c,0x201100111100,[.raw 2 0x3f5f55f 12 0x12e02090401390136012506]⟩,⟨2,0x165457726950f248f234,0x1100001020011,[.raw 2 0x17fdff5 23 0x139020c041931012b192701260a200a1d14180a163211]⟩,⟨2,0x10134ab96fdebe636d758,0x110001020011,[.raw 2 0x35fdff5 28 0x139020a04012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,0xc86f0b92890f3716b4f8,0x100101010021,[.raw 2 0x37dddfd 21 0xa390a24011d011b0118011401120a0f012d020904]⟩,⟨2,0xc266746644b1078583a0,0x110010000121,[.raw 2 0x35f7fdd 6 0x13302013402]⟩,⟨2,0xb1abfca395ae28bba520,0x1000120111100,[.raw 2 0x1fdf55f 25 0x193919381936192d022b012a012632240a1e28186415013102]⟩,⟨2,0x266e4ba1c29d1a0091e0,0x10210101110,[.raw 2 0x3df7757 6 0x12702013502]⟩,⟨2,0xcb7aa8ffffe4f089714,0x210010101110,[.raw 2 0x3df7757 10 0x133012d012c06013502]⟩,⟨2,0x31991e30a6e99ae73c448,0x200001010011,[.raw 2 0x3ffddf5 12 0x139020136012e0125020908]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1588.length) := [(0x32f42b5c5a62ae43f520,13,14),(0x23e42cd740d9a7ac6a930,13,31),(0x1430b0eee6e0d413d640,13,43),(0xcb9d9fffc547c5797850,14,14),(0xd6c943ad37b554c07420,14,49),(0x72bc86eaa6ff154a5b80,15,36),(0xc0c0977a2de1d48ef108,16,16),(0x1fdea9598d09dce28622,16,43),(0x417da076694785615e1ec,16,54),(0x4274a1fbb356db6d52b0,17,17),(0x74de3479e416ebc5ae800,17,56),(0x8db50e5bdc5aec50c190,18,18),(0xc0927c6157cad3adba70,18,19),(0xb024a9c13f121bf0cc18,18,29),(0x155d2109815cfa936c79c,19,53),(0xbabd20973fea18004b4c,19,56),(0x25ba3a415eb83ac0bbf90,20,21),(0x3a10b9c6dc964742ad08,20,22),(0x76656a0aebe34ece5ba8,20,31),(0x416e38dd33e494d95b1c,20,40),(0x2b577b9971b6829f4ca4,20,42),(0x71c52d1495e9edccf4a8,21,21),(0x3cc0045ff5775259b9220,21,49),(0x4975226ebb740e92e68,22,40),(0x72a18aa783105cd072e0,23,24),(0x948eefc393dbf4d7ecf0,23,25),(0x3808e9037691af4cb6e0,23,26),(0x4efb6a6597f7e6c1fc60,23,28),(0xc8fa4a3583ef956aa58,23,38),(0xfcbe2145197faf398e0,23,41),(0x1122b5e250651b23a9460,24,24),(0x7ab8528a0d920629f828,24,42),(0xc183d7ac7ffa1c99e52,24,43),(0x1eeddf3f30a17a6aeb5a,25,43),(0x1db04a6a1a0eb333faf0,26,40),(0x208abd00f037660056f80,26,54),(0xdd05a7476d20f18306c,27,38),(0x156474ecd40a3c0c1fc0,27,40),(0x198182a0c681e18b1234,28,40),(0x3acf7ba63fc7e34927a0,30,31),(0x2505e4159c6fb7f71ad08,30,32),(0x1b2cd76e4b43520b3614,30,40),(0x1474fbc06af1c2a034378,31,31),(0x11ccee2c2ee19407eef8,31,38),(0x565281730bfca4eed0,31,40),(0xf9ee9c9739de840edbc,31,41),(0x42ec7c9538cd1a8e8bc,32,38),(0xe950c945f2ce794c188,32,41),(0x24cb6be3f6cd809682e4,36,42),(0x203f1fec982cf7e43c5c,37,42),(0x1df206a5db6c6b1ee4f1,37,43),(0x50cc05ab279260e6072,38,38),(0x8da68a8ad20e5cb19cf,38,43),(0x73149d22392c3e42f208,38,57),(0xad5e394852b91426dba,39,40),(0x891aa93e91489a14b2c0,39,42),(0x12dedba43e4a4835181e,40,43),(0x35e7493aa16bdbd7b7be,40,49),(0x467bd731b6be91bd0408,41,50),(0x677711bbc863b935f80e,41,54),(0x457201beed9c067f0fe6,41,57),(0xbef25a28ce6110b3924,42,44),(0x513a2cb5281bf3000a6,42,56),(0x13f6dc9f9f8612cc7a072,42,57),(0x5504f549df9c7a73511,43,45),(0x18755a2cbc93f3629f64,43,54),(0x74a169af0fc982fffaa2,43,56),(0xc3e02e98f5682d4457d1,43,57)]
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
theorem conclusion : AffineWireTree.Solves t1588 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1588

namespace W113Vega13.C08.N1590
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1590
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1590.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x99ecfc6,0x1000120111100,[.raw 2 0x1fdf55f 25 0x193805361930142d012b322402200219201802105015013102]⟩,⟨2,0x43a8449,0x211011000011,[.raw 2 0x3d75ff5 10 0x131020138012f012e06]⟩,⟨2,0x185a437,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1380131012f06012e02]⟩,⟨2,0x7125a12,0x1200100111100,[.raw 2 0x1fdf55f 10 0x138012f012e06013102]⟩,⟨2,0x11a8b102,0x210010000111,[.raw 2 0x3df7fd5 10 0x133020138012f012c06]⟩,⟨2,0x3254261,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x25eef4e,0x1101001210001,[.raw 2 0x177ddfd 8 0x135022304012702]⟩,⟨2,0x6e8c40d,0x1101201010001,[.raw 2 0x177ddfd 6 0x13502012702]⟩,⟨2,0x3c76319,0x2010010101110,[.raw 2 0x3df7757 6 0x12d02013502]⟩,⟨2,0x34c6dd1,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1590.length) := [(0x52518,0,0),(0xa575a,0,1),(0xa5208,0,2),(0xa4ced,0,3),(0xa54a3,0,4),(0xa4c4f,0,5),(0xa4b69,0,6),(0xa5185,0,7),(0xa54ef,0,8),(0xa4897,0,9),(0xa54ae,0,10),(0xa51fb,0,11),(0xa49b0,0,12),(0x526fb,1,1),(0xa4e40,1,2),(0xa4fd7,1,3),(0xa4b0d,1,4),(0xa523f,1,5),(0xa5513,1,6),(0xa4f5f,1,7),(0xa497f,1,8),(0xa5693,1,9),(0xa4d46,1,10),(0xa4de5,1,11),(0xa5668,1,12),(0x527b3,2,2),(0xa5094,2,3),(0xa50f5,2,4),(0xa50b4,2,5),(0xa5090,2,6),(0xa5014,2,7),(0xa4fae,2,8),(0xa514f,2,9),(0xa4f0d,2,10),(0xa4f48,2,11),(0xa4fff,2,12),(0x52714,3,3),(0xa5320,3,4),(0xa4e1c,3,5),(0xa4cd7,3,6),(0xa5466,3,7),(0xa5273,3,8),(0xa4f3c,3,9),(0xa5124,3,10),(0xa52c1,3,11),(0xa49f1,3,12),(0xf8d1193,3,29),(0x4574062,3,36),(0x268e827,3,40),(0x27aad70b,3,55),(0x52694,4,4),(0xa5382,4,5),(0xa51ea,4,6),(0xa4c56,4,7),(0xa4cb4,4,8),(0xa53ee,4,9),(0xa4beb,4,10),(0xa4df6,4,11),(0xa5431,4,12),(0x527da,5,5),(0xa4da2,5,6),(0xa50a4,5,7),(0xa5265,5,8),(0xa4c22,5,9),(0xa5130,5,10),(0xa50e5,5,11),(0xa4ff1,5,12),(0x52714,6,6),(0xa5427,6,7),(0xa52c0,6,8),(0xa4d50,6,9),(0xa536f,6,10),(0xa5212,6,11),(0xa4c20,6,12),(0xdf885e0,6,20),(0x883a3a3,6,29),(0x32ec64e7,6,34),(0x2015c3a7,6,44),(0x5d205f26,6,49),(0x526ea,7,7),(0xa5199,7,8),(0xa5130,7,9),(0xa50fe,7,10),(0xa4f35,7,11),(0xa52e5,7,12),(0x52641,8,8),(0xa57ce,8,9),(0xa4c1d,8,10),(0xa4e7c,8,11),(0xa5174,8,12),(0x523d9,9,9),(0xa5641,9,10),(0xa5364,9,11),(0xa4acd,9,12),(0x52715,10,10),(0xa4f55,10,11),(0xa52bb,10,12),(0x1d36e034,10,44),(0x52877,11,11),(0xa51c8,11,12),(0x52795,12,12),(0x4f7b394c,12,52),(0x1c2ed3,13,43),(0x14e310ec,13,54),(0x212bf52,13,58),(0xdc7bb5,17,52),(0x192a493,20,43),(0x37028d6,21,52),(0xc56782,24,29),(0x1501d3f,24,43),(0x3a041652,24,45),(0x14f56a0d,24,52),(0x8fa91ca,24,55),(0xac25c24,24,58),(0xeee500f,25,29),(0x5e7cc8,25,43),(0xd611132,25,54),(0x53f9226,25,58),(0xdbe7f1,29,43),(0x128c81f4,29,44),(0x1a561960,29,45),(0x14c6a3c4,29,46),(0x5a94041,29,56),(0x1bb50b0,30,45),(0x3e78f,30,54),(0xb498efd,31,45),(0x28de7b5,32,44),(0x5b4c9dc,32,45),(0x26fc0a2,32,52),(0x5581658,32,54),(0x467ba89,32,56),(0x26f7adb,34,43),(0x32d7d151,35,52),(0xbd464d6d,35,56),(0x2267ba8d,36,44),(0xe616a46,36,45),(0x796e073d,36,46),(0x634441,38,52),(0x2033e209,39,45),(0x1f61dfe1,39,49),(0x1e990e,40,43),(0x9004f3,40,46),(0x299c928,41,54),(0x3613944,43,49),(0x41f0247,43,54),(0x760d3,43,55),(0x713ba91,43,56),(0x1b469faf,44,55),(0x4f90dde6,45,45),(0x2dd52c39,45,48),(0x14dc0ae9,46,56),(0x19fd1a5f,47,56),(0x265e412a,49,49),(0x2c606578,49,54),(0xa72f2dd,49,58),(0xaa731e2,50,56),(0x18e4ddb,51,54),(0x3e948d00,52,53),(0x1c6f5a51,52,56),(0x12649f2,52,58),(0x15e7407d,54,56),(0x298f66ce,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xd8bff,![12,0,-8,-40,26,16,-19,0,-25,-13,-16,-15,23]),(0x579210,![4,-2,-2,0,-1,-1,0,4,-2,4,-1,-1,-3]),(0x1bb159,![5,-4,-5,10,-1,4,2,-29,-26,7,-11,19,40]),(0xdce5b,![16,-2,-9,-33,-11,14,-1,36,-40,40,-16,-13,-3]),(38941,![40,-36,-7,33,-36,20,33,-25,-22,37,-19,-12,34]),(0x1e5464,![34,-8,-6,-40,-4,-11,-4,19,-24,3,-7,6,-9]),(0x2098b98,![2,-2,0,1,-1,0,1,-1,-3,3,-3,0,4]),(0xcafdc,![21,-23,2,11,-6,4,8,-15,-31,29,-27,2,40]),(0x7aa6c,![40,-19,-12,-4,8,-22,-5,4,-9,2,5,11,-29]),(0x3cf30,![11,40,-8,-40,-27,-6,14,28,-29,15,11,-5,7])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1590 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1590

namespace W113Vega13.C08.N1591
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1591
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1591.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x52628,0x210010000111,[.raw 2 0x3df7fd5 10 0x133020138012f012c06]⟩,⟨2,32927,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,60698,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1380131012f06012e02]⟩,⟨2,0x189d1,0x1000120111100,[.raw 2 0x1fdf55f 25 0x193805361930142d012b322402200219201802105015013102]⟩,⟨2,73178,0x1200100111100,[.raw 2 0x1fdf55f 10 0x138012f012e06013102]⟩,⟨2,70535,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,12386,0x200100111100,[.raw 2 0x3fdf55f 10 0x12e0201380131012f06]⟩,⟨2,0x18fdc,0x1101201010001,[.raw 2 0x177ddfd 6 0x13502012702]⟩,⟨2,55421,0x2101101010001,[.raw 2 0x375ddfd 6 0x13502012d02]⟩,⟨2,49650,0x1101001210001,[.raw 2 0x177ddfd 8 0x135022304012702]⟩,⟨2,0x19881,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1591.length) := [(2102,0,0),(2732,0,1),(2759,0,2),(3570,0,3),(3942,0,4),(3321,0,5),(2995,0,6),(2900,0,7),(2937,0,8),(3459,0,9),(3170,0,10),(3489,0,11),(3735,0,12),(1791,1,1),(3582,1,2),(3511,1,3),(2665,1,4),(3432,1,5),(3434,1,6),(3248,1,7),(3324,1,8),(3509,1,9),(3417,1,10),(3636,1,11),(3589,1,12),(85845,1,32),(1778,2,2),(3445,2,3),(2760,2,4),(3412,2,5),(3458,2,6),(3357,2,7),(3425,2,8),(3419,2,9),(3417,2,10),(3486,2,11),(3424,2,12),(1837,3,3),(3187,3,4),(3209,3,5),(3087,3,6),(2508,3,7),(2832,3,8),(3486,3,9),(3210,3,10),(3809,3,11),(3897,3,12),(20208,3,49),(0x7a982,3,53),(0x15fa2d,3,56),(2049,4,4),(3326,4,5),(3189,4,6),(3579,4,7),(3421,4,8),(3191,4,9),(3286,4,10),(2951,4,11),(3098,4,12),(1613,5,5),(3320,5,6),(3293,5,7),(3299,5,8),(3225,5,9),(3293,5,10),(3250,5,11),(3194,5,12),(1732,6,6),(3657,6,7),(3562,6,8),(3198,6,9),(3369,6,10),(3074,6,11),(2954,6,12),(0x3163a,6,29),(0xdf39c,6,34),(0xf26f4,6,44),(0x223900,6,49),(2260,7,7),(4018,7,8),(2848,7,9),(3430,7,10),(2391,7,11),(2119,7,12),(1905,8,8),(2992,8,9),(3381,8,10),(2770,8,11),(2541,8,12),(1711,9,9),(3209,9,10),(3570,9,11),(3651,9,12),(1650,10,10),(3207,10,11),(3123,10,12),(1972,11,11),(4080,11,12),(2153,12,12),(0x18a204,12,52),(0x1f09c,17,56),(36783,18,56),(17711,20,43),(0x18a50,20,55),(81716,22,56),(89727,24,29),(21460,24,43),(0x1efee,24,45),(66952,24,52),(0x24c92,24,54),(64547,24,55),(0x2c15b,25,54),(0x8f1be,29,36),(12968,29,43),(0x4f27d,29,44),(0x1f37a,29,46),(31064,29,54),(29182,29,55),(0x2ecfd,29,56),(0x3964c,29,58),(0x392e0,32,44),(0x21f7b,32,46),(0x1a9ae,32,52),(0x1c985,34,43),(0xac849,34,55),(0x41f97,34,58),(0x7968f,35,52),(0xdae8f,35,58),(0x1875c,36,39),(6165,36,43),(0x15ab60,36,45),(0x1d54be,36,46),(0x1dc340,36,51),(0x4212a,37,46),(0x7aabb,37,54),(8562,38,52),(14962,38,54),(0xc4250,39,39),(0x269f5,39,45),(0x76897,39,51),(0xe82e6,39,58),(651,40,43),(1593,43,43),(0x1ca30,43,49),(72110,43,54),(2807,43,55),(0x24b6c,43,56),(42931,44,50),(0xb07cd,45,45),(0xbd9d1,45,46),(0x1acfb,45,58),(0x2c3bf,46,47),(0x7e884,46,58),(0xd557e,47,58),(0xe5783,49,49),(0x13dc31,49,54),(0x42861,50,56),(0x49d8d,50,58),(0x96d59,51,51),(0x3ad23,51,58),(0x41e74,52,52),(0x68f06,52,53),(17293,52,56),(0x7215d,53,54),(0x87fe3,53,55),(78027,54,56),(0xd558a,54,58),(82432,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(33662,![3,-3,-2,4,-3,1,2,0,0,1,2,-1,-2]),(28634,![2,1,0,2,-1,0,-1,-4,-2,1,0,3,4]),(789,![15,6,1,23,-8,-2,-12,-40,-25,13,-5,28,36])]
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
theorem conclusion : AffineWireTree.Solves t1591 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1591

namespace W113Vega13.C08.N1596
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1596
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1596.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2c69f,0x210010000111,[.raw 2 0x3df7fd5 10 0x133020135012d012c06]⟩,⟨2,79379,0x110010000211,[.raw 2 0x35f7ff5 10 0x133020139012f012c06]⟩,⟨2,0x41be7,0x1200100111100,[.raw 2 0x1fdf55f 10 0x135012e012d06013102]⟩,⟨2,75838,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13a0201350223020106]⟩,⟨2,72754,0x1000120111100,[.raw 2 0x1fdf55f 29 0x193932383233192e4b2d022b02260196240a1e1419461801e117013102]⟩,⟨2,26752,0x1012010001111,[.raw 2 0x1df7f55 10 0x137012f012e06013602]⟩,⟨2,91993,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,8998,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,694,0x2010010101110,[.raw 2 0x3df7757 6 0x12d02013502]⟩,⟨2,59511,0x1101001210011,[.raw 2 0x177ddf5 10 0x1350223020106013a02]⟩,⟨2,66856,0x1101201010001,[.raw 2 0x177ddfd 6 0x13502012702]⟩,⟨2,15769,0x1101201010011,[.raw 2 0x177ddf5 8 0x135020104013a02]⟩,⟨2,1745,0x2101101010001,[.raw 2 0x375ddfd 6 0x13502012d02]⟩,⟨2,48505,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1596.length) := [(2538,0,0),(3672,0,1),(4173,0,2),(4242,0,3),(5537,0,4),(4747,0,5),(3905,0,6),(4304,0,7),(3995,0,8),(4064,0,9),(4627,0,10),(3519,0,11),(5260,0,12),(2961,1,1),(5123,1,2),(4464,1,3),(3279,1,4),(4412,1,5),(4999,1,6),(5064,1,7),(5418,1,8),(5454,1,9),(4685,1,10),(5193,1,11),(3002,1,12),(0xa729d,1,35),(0x24dbea,1,49),(0x213410,1,52),(0x2d10f,1,54),(0xd0615,1,56),(2316,2,2),(4861,2,3),(4119,2,4),(4359,2,5),(5038,2,6),(4585,2,7),(5192,2,8),(4542,2,9),(4492,2,10),(4900,2,11),(4256,2,12),(2941,3,3),(3190,3,4),(4316,3,5),(5573,3,6),(5120,3,7),(4739,3,8),(4641,3,9),(3959,3,10),(6201,3,11),(4145,3,12),(0x316084,3,54),(0x236a96,3,55),(0x18019d,3,56),(3109,4,4),(5079,4,5),(2996,4,6),(4328,4,7),(3182,4,8),(4473,4,9),(4896,4,10),(2706,4,11),(4984,4,12),(2268,5,5),(4342,5,6),(4150,5,7),(4460,5,8),(4272,5,9),(4626,5,10),(4230,5,11),(5075,5,12),(2705,6,6),(4989,6,7),(4884,6,8),(4929,6,9),(4154,6,10),(6170,6,11),(4061,6,12),(0x5af95,6,51),(1722,7,7),(4843,7,8),(4149,7,9),(4349,7,10),(5783,7,11),(6145,7,12),(2351,8,8),(5509,8,9),(4374,8,10),(5952,8,11),(3629,8,12),(2162,9,9),(4663,9,10),(4553,9,11),(4629,9,12),(2399,10,10),(4146,10,11),(4609,10,12),(2777,11,11),(3087,11,12),(1420,12,12),(10387,13,43),(69758,13,52),(0x1c84c,13,58),(23723,14,52),(95608,15,45),(0x25b19,15,55),(17931,16,43),(0x89461,16,46),(0x28d1e,16,57),(0xb6492,20,45),(0x4a11e,20,46),(0x29eac,24,35),(31034,24,43),(0x40de3,24,50),(0x45ea0,24,55),(95959,24,58),(34614,25,29),(0x95de1,26,45),(0x19b4d,29,31),(0x40dc1,29,39),(14042,29,43),(0x56ee6,29,46),(0x1fff9,29,50),(1598,29,51),(0xa193e,29,55),(9685,29,57),(0x4985f,29,58),(73422,30,55),(0x440c1,31,55),(8786,32,55),(0x5cb16,33,45),(0x2c6a7,34,43),(0x8b25d,34,57),(0x243f6f,35,52),(0x2623e,35,54),(0x21f43d,35,56),(0x1b4716,36,45),(0x292ed0,36,46),(0xc6d04,39,54),(50577,43,45),(0x18d00,43,49),(54960,43,54),(1567,43,55),(0x21530,43,56),(65256,44,58),(0x58cb0,45,45),(0x99a7a,45,57),(0xeb023,45,58),(0x156a41,46,54),(0x892dd,46,55),(0x2d180,46,56),(0x498a2,47,56),(0x5e8f3,48,51),(0x142dbc,49,51),(0x9ddd2,50,51),(0xcdf75,50,54),(0xbcf29,50,56),(0x6da34,51,55),(0x6c018,51,56),(0x2a7aa4,52,53),(99186,54,57),(0x1b381,55,58),(0x2c931,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1803,![4,0,5,-4,0,-1,-11,-28,-21,6,-3,31,40]),(484,![12,-1,-7,-39,35,7,-30,-13,-12,2,15,-40,5]),(70621,![1,2,1,0,-1,2,0,-1,-2,1,-4,2,2]),(366,![23,-40,-12,-1,25,6,-14,-2,-30,-15,-3,-14,26]),(68,![7,-18,8,-10,-14,11,-12,31,-26,24,-1,1,-40])]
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
theorem conclusion : AffineWireTree.Solves t1596 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1596

namespace W113Vega13.C08.N1597
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1597
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1597.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x3ba8674b1d3cee0c8b98,0x110020000111,[.raw 2 0x35fffd5 25 0x1330219384b374b36192d012b012632240a1e0a191e186415]⟩,⟨2,0x26567cd15c82352d4f068,0x210010000111,[.raw 2 0x3df7fd5 10 0x133020135012d012c06]⟩,⟨2,0x19ba01028c498897754c8,0x110010000211,[.raw 2 0x35f7ff5 10 0x133020139012f012c06]⟩,⟨2,0xafb67aeca54644e70b00,0x1101201010001,[.raw 2 0x177ddfd 6 0x13502012702]⟩,⟨2,0x7c3bb7ca05fb1062ba4c,0x1011010000211,[.raw 2 0x1d77ff5 13 0x12f0201390130012e012c0209]⟩,⟨2,0x197f592af0d697c86ee30,0x1200100111100,[.raw 2 0x1fdf55f 10 0x135012e012d06013102]⟩,⟨2,0x3cc98e006a661ef2b3c60,0x1101001010021,[.raw 2 0x177ddfd 6 0x13a02012702]⟩,⟨2,0xbdd240f2e19a51d86bc,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1350133012d06012c02]⟩,⟨2,0x15a47ef7d4014f39cb708,0x200100111100,[.raw 2 0x3fdf55f 13 0x12e02013a0137013301250209]⟩,⟨2,0x13edeaaf604f4bf3d5f18,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x127036b6a7dc70b242ad8,0x1101001210001,[.raw 2 0x177ddfd 8 0x135022304012702]⟩,⟨2,0xdd7a98f8545d74e42324,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x3376853b839386858100,0x1101001020011,[.raw 2 0x177dff5 11 0x13a02012b192701261907]⟩,⟨2,0x8e49d9dd3b150cc2a560,0x1012010001111,[.raw 2 0x1df7f55 10 0x137012f012e06013602]⟩,⟨2,0x1c7708dcd6ed60ed46b14,0x1000120111100,[.raw 2 0x1fdf55f 29 0x193932383233192e4b2d022b02260196240a1e1419461801e117013102]⟩,⟨2,0x554b4474e786789a98c8,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020135022304]⟩,⟨2,0x91f92bed399374428fc0,0x2101101010001,[.raw 2 0x375ddfd 6 0x13502012d02]⟩,⟨2,0x7c18bfe007656b7434a4,0x2100101011001,[.raw 2 0x37ddd7d 10 0x138020136012f012d06]⟩,⟨2,0x14ffc1cdc62950ed8cec,0x1100201011001,[.raw 2 0x17fdd7d 10 0x138020136012f012706]⟩,⟨2,0x90c0b78568ae9b0205e4,0x2010010101110,[.raw 2 0x3df7757 6 0x12d02013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1597.length) := [(0x1c636f666e600dcf04a0,3,41),(0x20b56ec6eae54d0b7e98,13,43),(0x37f46d81ee170c11eac34,13,55),(0xe25aa729d1cd5e823f50,15,45),(0x9c519abc1301e1336068,16,43),(0x5ecc8bb88dcaebecbfb58,16,45),(0x25f22d378eb18353df14,16,46),(0x337356374325aba44d5c0,16,56),(0x1176050df4e5007da1738,17,45),(0x3d3255974fe13c3d332b4,18,52),(0x20b2ddd9dbc331dcd0060,20,20),(0x5da3ae14c256fc6a5548,20,24),(0x10d488a890386e0c66ce8,20,36),(0xf5009308ae29df4f864,20,43),(0x2dc322d826d2f015876f0,20,45),(0x4476067084a9a6b8c710,20,52),(0x25abbbe15f6e51b3c58,21,54),(0x10457d740037f22eadae4,21,55),(0x9131577d61415dd3afa8,22,25),(0x3eae75d743f29e8bb35e8,22,55),(0x9f7fc8cdce540ff3f24,24,43),(0x2a11fd97c5c36328fa100,24,52),(0x2ee45012124f23453b814,24,57),(0x7d5c1ae5ca4e11f08738,25,29),(0x15497e58e5a9b73b5a2,25,43),(0x1ff73a20b176b6ce83684,25,44),(0x4949fdee59b7fd18e04b0,25,54),(0x2a157682d796a12c73bd0,26,36),(0x222c6680dab001ebcd52,26,43),(0x2eb59baf0475f6ab31fec,26,45),(0x1056b548f77922333d8f8,26,55),(0xab7a203f5592e6d3fa64,26,56),(0x2f612989abeccce5546f8,26,57),(0x1cefdb0bf8fadd0972920,27,36),(0x1433f47489a128b6504b4,27,55),(0x5a0c6200b387294cc4d0,29,30),(0x7d5c1ae5ca4e11f08738,29,33),(0x1f7d7672531dadbd5af8,29,38),(0x564ad8027481d0dcfe000,29,52),(0x7dce77aa0cb1027981b8,29,56),(0x4ef1b6103f0aff3f0e8,29,57),(0x5566f76bd854e0015798,30,31),(0x9611c022a0ee4eb98b70,30,32),(0x6a5da26d60b519b1b708,31,31),(0x170527ce455f27e97a018,31,39),(0xd357bd88574fb5eb7de60,31,49),(0x52b4eb697add9a6fefee8,31,54),(0x40cf2f6e7b79fe7acc4f4,32,44),(0x5c3b0828ab000401ce400,32,46),(0x88d9e9b7c774a7a727d0,32,51),(0x3673157e187120958e9dc,33,45),(0x3e4244b74dd66d7dca130,33,56),(0x11cc7d941f89210fc21a,38,52),(0x8574ba4803a6a1fe1eb8,38,55),(0x96e186193a313998500,39,40),(0x650ffd57c74826ffcde6,39,42),(0x15752c81b3c55348ec96,40,43),(0x175ebc1320c6ce75f7e2,40,50),(0x2cabbc81299bd9557ce2,40,52),(0x31e212f67e197a389ddc,40,55),(0x1165019d79b018b888d0,40,57),(0x624ce57190f4a6af930,41,43),(0xc990fd7d76aeff65a860,41,46),(0x2ca6140c95187a2a699c,41,57),(0x21e226d40e58c6e404e,43,43),(0x3c08c0f9d2a5b7a5110b,43,47),(0x7a8400b2567524deaa66,43,49),(0x47ef6defbb941b2a4b71,43,55),(0x11c1fa07575dac258fe3e,43,58),(0x12770a7eca1592f1bb0064,46,56),(0x89d072d7c11508567f31c,58,58)]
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
theorem conclusion : AffineWireTree.Solves t1597 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1597

namespace W113Vega13.C08.N1598
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1598
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1598.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xea02e52da43d792c,0x210010000111,[.raw 2 0x3df7fd5 26 0x1330232394b381937643619344b2d012b01280a142811019615]⟩,⟨2,0x25ca3a5ced14134b0,0x110020000111,[.raw 2 0x35fffd5 25 0x1330219384b374b36192d012b012632240a1e0a191e186415]⟩,⟨2,0xe2d7ba1a5edbefb4,0x200100111100,[.raw 2 0x3fdf55f 23 0x12e020a390a38053705360a2d0525021d0219060e1913]⟩,⟨2,0x1c40817cac957d4,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0xf4ff8b46908fd700,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x7ac4f8b2b1d269e0,0x1211011000011,[.raw 2 0x1d75ff5 23 0xa390a38053705360a2d0525021d0219060e1913012e02]⟩,⟨2,0x77d10cc870c41c90,0x1011010000211,[.raw 2 0x1d77ff5 8 0x12f02012e020604]⟩,⟨2,0xb72a3bea8f57f8cc,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x44bb6e886f89d490,0x1012010001111,[.raw 2 0x1df7f55 10 0x137012f012e06013602]⟩,⟨2,0x121242425828bb2dc,0x1000120111100,[.raw 2 0x1fdf55f 23 0x19381930192e322d012b012664240a1928187d13013102]⟩,⟨2,0xa853ee4d229b122a,0x1101001210001,[.raw 2 0x177ddfd 8 0x135022304012702]⟩,⟨2,0x219686845815f3d6,0x1101201010001,[.raw 2 0x177ddfd 6 0x13502012702]⟩,⟨2,0x2a9e456d1519f560,0x2010010101110,[.raw 2 0x3df7757 6 0x12d02013502]⟩,⟨2,0xbd05f70cf2fb999c,0x2101101010001,[.raw 2 0x375ddfd 6 0x13502012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1598.length) := [(0x641a59271bb876a5c,3,54),(0x8d8ff7e7fb926208,13,50),(0x10e8599b6c0ebbb76,16,45),(0x2190ac353ba505630,17,52),(0x205b539fd941a3794,17,57),(0x51c7fd61b7e91120,18,52),(0x15667c7d4536609f0,18,57),(0x6b99a52f3f10a2d7c,19,45),(0x11de8a4642e4a84c0,19,52),(0x24c4e1127b2069898,19,57),(0x3718272fd6763d700,20,45),(0x23a29a20389444eb0,20,52),(0x11db982786ccb2b88,22,45),(0xea43f2abe1ba569a0,24,36),(0x1649ca1d736d4d1c,24,43),(0x478763396def68d8,24,52),(0x4a5809e0e22a179a0,24,55),(0x478763396def68d8,25,50),(0x18a34b9320a15af1c,25,55),(0x3a4fba97b76d9f0,25,56),(0xfa9972fd2604fada,26,45),(0x2f9df7c1d7c953bb0,29,31),(0x1c9c8e16f8c629f0,29,33),(0xaef4383f23c89f04,29,39),(0x22417dc604e844a4,29,43),(0x17064f67ecd9ab3d4,29,46),(0x30e34e474cfdce380,29,51),(0x1a2238624e5ce5c78,29,55),(0x5767dc6a0fa6c344,29,57),(0x1efc01c3fda0b27b8,31,36),(0x2239d2642e1dd19ec,31,55),(0x25a78c62c5e1d86b8,32,36),(0x4d0f8d910ff99d38,32,39),(0x1bfe4343c29271232,32,45),(0xf320ff3041f23084,32,57),(0x92082c6a154d03e10,33,45),(0x5879faf0fd3b7d450,35,35),(0x1d7e1d1dcf3116aa04,35,56),(0x7621e876810b147e8,35,57),(0x4b472d99f56f549e8,36,39),(0x14ded5546eb347eac,36,43),(0x48c32d37fdf5e3210,36,46),(0x8a28837f394752ab8,36,55),(0x24c4dcfa309ec230,38,52),(0xd14c3a93b643c04,38,55),(0x6e1d0d44553e88a57,39,39),(0xc77141ca55f9eb9da,39,45),(0x13ea95d0711a67df0a,39,54),(0x8e399a78d35d8eefc,39,55),(0xc73cc83efe287d4,40,43),(0x2c5bc49f320980,41,43),(0x230d1330c638421,43,43),(0xf0856dca40c96a1e,43,45),(0x151a5e157cc56cc66,43,52),(0x3105cdd5386c4c0d,43,53),(0xcad8192ac151e73c,43,54),(0x18ee24f19264dcc3,43,55),(0x5962807fcc37135,43,56),(0xabd8e1c8024f015b,43,57),(0x4b951a1fb80840166,44,54),(0x712ec4e044535dc5,45,45),(0x453365a497d62d7b7,45,46),(0x9b25647f5ac8ae930,46,56),(0x928c633d185866a0,46,57),(0x8c7ebf3adab422846,47,51),(0x1748ebfd25dd825644,50,54),(0x158a217ed672cc1cf2,50,56),(0x3ad3a457230bfb828,50,57),(0x865c67bb8bcce3784,51,51),(0x8372da0fbd64b9ef4,51,56),(0xcc73f9744bc6aad0,52,52),(0x132ca95a9808adf3fc,52,53),(0x89bdbbcc9f9956b9a,52,54),(0x1898cf3f3bc73207e,54,55),(0xc1e1dda3fc7469bfe,55,55),(0x7ce26d03781ff1074,56,56),(0x84a93a8657783a4d0,56,57),(0x3c99516f23644f7e0,57,57)]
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
theorem conclusion : AffineWireTree.Solves t1598 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1598

namespace W113Vega13.C08.N1600
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1600
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1600.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,65864,0x211011000011,[.raw 2 0x3d75ff5 8 0x13102012e020c04]⟩,⟨2,41129,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x54128,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,80778,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,60261,0x1101001011021,[.raw 2 0x177dd7d 10 0x139020c040138022404]⟩,⟨2,0x2a13e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x1aabd,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,14927,0x1010010101120,[.raw 2 0x1df775f 12 0x12d0201390136012f022408]⟩,⟨2,0x1b1ef,0x101001011021,[.raw 2 0x377dd7d 10 0x1390201380224020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1600.length) := [(8017,0,0),(16313,0,1),(17017,0,2),(16344,0,3),(15639,0,4),(16585,0,5),(17086,0,6),(16207,0,7),(17200,0,8),(17189,0,9),(16820,0,10),(16719,0,11),(16686,0,12),(0x1581ed,0,36),(8018,1,1),(16294,1,2),(17161,1,3),(16284,1,4),(17104,1,5),(17023,1,6),(16380,1,7),(16513,1,8),(16536,1,9),(16957,1,10),(16484,1,11),(16155,1,12),(0x116ee3,1,55),(7852,2,2),(17167,2,3),(17436,2,4),(16933,2,5),(16322,2,6),(16789,2,7),(15842,2,8),(15855,2,9),(16410,2,10),(16227,2,11),(15962,2,12),(7354,3,3),(15865,3,4),(15916,3,5),(16353,3,6),(17614,3,7),(17207,3,8),(17170,3,9),(16119,3,10),(16414,3,11),(16643,3,12),(0x2b6b96,3,45),(0x852f7,3,54),(7474,4,4),(16577,4,5),(17371,4,6),(16274,4,7),(17692,4,8),(17694,4,9),(16989,4,10),(16732,4,11),(16713,4,12),(7978,5,5),(16143,5,6),(16706,5,7),(16655,5,8),(16632,5,9),(16248,5,10),(16711,5,11),(17021,5,12),(7935,6,6),(16826,6,7),(16049,6,8),(16076,6,9),(16056,6,10),(16455,6,11),(16671,6,12),(5033,6,34),(7719,7,7),(16516,7,8),(16543,7,9),(17100,7,10),(16973,7,11),(17059,7,12),(7871,8,8),(15713,8,9),(16285,8,10),(16361,8,11),(16323,8,12),(7886,9,9),(16290,9,10),(16354,9,11),(16330,9,12),(8078,10,10),(16435,10,11),(16597,10,12),(8133,11,11),(16150,11,12),(7910,12,12),(1732,13,43),(44098,13,50),(0x576e4,13,55),(0x23160,13,56),(23374,13,57),(68178,14,56),(0x8c550,15,36),(0x41be1,16,36),(20949,16,43),(22143,16,55),(0x3b145,18,45),(0x4202c,19,36),(62204,20,54),(0x6d049,22,36),(30321,22,54),(0x25947,24,29),(0x25198,24,34),(0x5031f,24,35),(99087,24,50),(0x3871e,24,51),(0xbcfa6,24,55),(0x5f13d,24,56),(0x90a14,25,47),(0x41c9f,25,56),(0x357cf,26,36),(0x37d0c,27,55),(64976,29,31),(76401,29,32),(0x43212,29,48),(59943,29,51),(0x9ceb3,29,55),(0x1d2fd,31,55),(0x63bf5,32,45),(0x1cd32,32,46),(0x52d2a,32,57),(0x2b112,33,55),(0xabd6a,34,52),(50616,35,52),(12750,36,41),(7367,36,42),(58343,36,43),(0x233b5b,36,47),(0xdeb9d,36,48),(0xc6f31,36,50),(0x385523,36,51),(43364,38,51),(16804,38,56),(3247,40,43),(5091,40,57),(8844,43,49),(299,43,51),(3976,43,53),(81280,43,54),(67584,43,57),(0x45fcf,44,45),(0x7ccb4,45,45),(0x180ccd,45,50),(0x36264,45,52),(66615,45,53),(0x13e581,45,57),(0x115589,46,54),(0x3b2f8,49,57),(0x2ef347,50,54),(0x17b88c,51,51),(0x1a28ea,51,55),(0x1f7026,51,56),(0xb0c18,51,57),(0x135752,52,54),(0x1659c9,53,57),(0x250ab,55,56),(49063,56,56),(0x3efd2,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(41317,![1,0,-2,-1,-1,4,0,-1,1,1,-3,-2,3]),(589,![10,22,3,-40,9,-20,-20,33,0,0,-22,-6,2]),(26015,![0,3,2,1,1,-2,-2,-3,-1,-1,-1,2,4]),(996,![2,25,18,14,11,-25,-17,-32,-6,-6,-5,22,40]),(1266,![23,-3,-27,23,40,6,-15,2,-28,-28,-9,-8,-12])]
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
theorem conclusion : AffineWireTree.Solves t1600 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1600

namespace W113Vega13.C08.N1602
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1602
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1602.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x341af,0x210010000111,[.raw 2 0x3df7fd5 10 0x133020135012d012c06]⟩,⟨2,0x21dc3,0x110020000111,[.raw 2 0x35fffd5 21 0x133020f3a053405250a24021f021d041802171911]⟩,⟨2,0x18b0e,0x1200100111100,[.raw 2 0x1fdf55f 10 0x135012e012d06013102]⟩,⟨2,37271,0x200100111100,[.raw 2 0x3fdf55f 10 0x12e0201350131012d06]⟩,⟨2,72571,0x1000120111100,[.raw 2 0x1fdf55f 23 0x143a0f330530142d012b50241218081102104113013102]⟩,⟨2,29739,0x1101201011001,[.raw 2 0x177dd7d 12 0x1370135012e060138022404]⟩,⟨2,35643,0x1101201010001,[.raw 2 0x177ddfd 6 0x13502012702]⟩,⟨2,4920,0x1011011200011,[.raw 2 0x1d75ff5 26 0x2d395037052d022a0a276e230e1d061c14190413018215012e02]⟩,⟨2,0x1911c,0x1011011000211,[.raw 2 0x1d75ff5 8 0x12f020604012e02]⟩,⟨2,60348,0x2101101010001,[.raw 2 0x375ddfd 6 0x13502012d02]⟩,⟨2,98059,0x1101021010001,[.raw 2 0x177ddfd 10 0x13a0135013306012702]⟩,⟨2,15514,0x10210101110,[.raw 2 0x3df7757 6 0x12702013502]⟩,⟨2,36109,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020135022304]⟩,⟨2,51016,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,2879,0x1001010111200,[.raw 2 0x1f7757f 10 0x13a012f012e06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1602.length) := [(2801,0,0),(2646,0,1),(2993,0,2),(2167,0,3),(5509,0,4),(2779,0,5),(3038,0,6),(3051,0,7),(1496,0,8),(3969,0,9),(2889,0,10),(3798,0,11),(2608,0,12),(2069,1,1),(3565,1,2),(4351,1,3),(3261,1,4),(3883,1,5),(3882,1,6),(3211,1,7),(4324,1,8),(3411,1,9),(3459,1,10),(3454,1,11),(4516,1,12),(1604,2,2),(3852,2,3),(3410,2,4),(3803,2,5),(4193,2,6),(3283,2,7),(4036,2,8),(4014,2,9),(3275,2,10),(3560,2,11),(3770,2,12),(2770,3,3),(2876,3,4),(4243,3,5),(3673,3,6),(2763,3,7),(4462,3,8),(2642,3,9),(4159,3,10),(3846,3,11),(4816,3,12),(0x2e4f98,3,36),(0x25c28b,3,45),(0xd8fb0,3,54),(2764,4,4),(2608,4,5),(2365,4,6),(3052,4,7),(2077,4,8),(2638,4,9),(3248,4,10),(3581,4,11),(3419,4,12),(2081,5,5),(3567,5,6),(3602,5,7),(4672,5,8),(3052,5,9),(3741,5,10),(2930,5,11),(4045,5,12),(1721,6,6),(3957,6,7),(3412,6,8),(2989,6,9),(3957,6,10),(4266,6,11),(3914,6,12),(2187,7,7),(4082,7,8),(4672,7,9),(3459,7,10),(2764,7,11),(2365,7,12),(2744,8,8),(3527,8,9),(4235,8,10),(1894,8,11),(3499,8,12),(1521,9,9),(3846,9,10),(3405,9,11),(3041,9,12),(1814,10,10),(3355,10,11),(3516,10,12),(3217,11,11),(4577,11,12),(2704,12,12),(0x19006,12,43),(0xd99d2,12,46),(0xf8364,12,52),(1310,13,43),(58839,15,55),(73935,16,43),(36467,20,45),(18269,22,58),(92392,23,55),(0x5654c,24,45),(9165,25,29),(7418,25,52),(0x5b064,25,55),(29321,26,55),(0x4afc0,27,55),(0x2ed65,28,55),(0x3b77c,29,31),(514,29,43),(98155,29,45),(0x4fd87,29,46),(0x51ffc,29,50),(20987,29,55),(0x3570d,29,56),(0x20f83,29,58),(4550,30,55),(0x18d45,31,45),(18967,31,55),(37096,32,46),(0x3c9cf,33,55),(0x469b1,34,52),(0xae658,35,36),(74448,35,52),(50184,35,58),(60452,36,39),(0x29893d,36,46),(0x2cb24,36,50),(0x201fcd,36,56),(0xaa367,39,45),(4677,43,43),(18170,43,53),(0x2420e,43,54),(99716,43,55),(61781,43,58),(0x161925,44,45),(0x4ccac,45,50),(0x3275b,45,56),(0x152167,46,54),(0x3f7f2,46,58),(0x7b39c,47,52),(0x27e33,47,58),(0x51b78,48,51),(77806,49,50),(48795,49,52),(0x17cbb0,50,54),(0xfabf3,50,58),(0xc4b87,51,51),(0x834d4,51,56),(0x944fc,52,53),(0x6ea58,52,54),(0x7954f,52,57),(0x2a359,52,58),(0x144083,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(772,![3,-1,-1,0,-3,4,2,-3,-2,-1,-1,2,2]),(197,![12,-28,-10,0,-20,22,-5,4,19,9,5,-40,-28]),(871,![8,6,6,0,-5,8,12,-22,-27,-6,-16,40,38]),(338,![40,-26,-1,0,-8,-25,-1,18,12,-36,-8,11,0]),(2744,![19,-29,-40,0,36,-5,35,-22,4,34,-26,1,-15]),(12083,![4,-3,-2,0,-3,4,-2,-1,1,0,-2,0,3]),(759,![9,-1,-7,40,22,-8,1,-36,-20,-20,8,40,26]),(8651,![1,3,0,-2,4,0,-3,-2,-2,1,0,-4,2]),(610,![7,27,0,-16,40,4,-33,-19,-17,9,-2,-38,18]),(2486,![22,6,4,-6,-6,-13,-15,10,8,-40,18,-4,-5]),(471,![40,-27,-12,-37,20,-27,3,8,-38,17,-11,24,-26])]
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
theorem conclusion : AffineWireTree.Solves t1602 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1602

namespace W113Vega13.C08.N1604
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1604
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1604.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x624bc39169c514794,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x479c0cb7ef4187fe,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x15de962e4c5ffc364,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,0xfe3de07c74987f48,0x211011000011,[.raw 2 0x3d75ff5 8 0x13102012e020c04]⟩,⟨2,0x2bc58cb3a60da1ce,0x1012010001111,[.raw 2 0x1df7f55 8 0x12f020304013602]⟩,⟨2,0x20c54469d9c4565fe,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x1ebf4ae0743046494,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x1a3c6f537958e0ec6,0x210110001110,[.raw 2 0x3dd7f57 8 0x13b020135022304]⟩,⟨2,0x73bbf6da23dea5ac,0x1101001211001,[.raw 2 0x177dd7d 12 0x13502230203060138022404]⟩,⟨2,0x386be3bfed2882f2,0x1020010101110,[.raw 2 0x1ff7757 15 0x12d02193a19371936012b0126190b]⟩,⟨2,0x12b7a8c815054ab00,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1604.length) := [(0xc1ee6e7fa409c1b28,3,29),(0xbbd74125268ecf248,6,29),(0x14cb1484dd6d804c6,6,48),(0x58ef256733f5d0ad6,6,49),(0x15d2039745ca94a7e,6,51),(0x4be837815b9d4302c,6,56),(0x123d89229975997046,12,58),(0x1c3deb88f745240e4,13,58),(0x1bdd63d8838d1fd74,13,59),(0x28174b1e0001a1da2,14,59),(0x4a78ee103e613546,16,43),(0xaef7aa10ee193576e,16,45),(0xc158eb9e73a625242,17,45),(0x29ab827c344738b18,18,52),(0x9c36c00344de975e,20,55),(0x14f622c096409c6e8,22,36),(0x8de328e0b6fbba748,24,54),(0xbb1276dd27cd4ff1c,24,55),(0x247c7b24293be2fe6,24,59),(0x3dc2ae7042719178,25,29),(0x4a6bd0890b511056,25,43),(0x2c9d8da517092f770,25,47),(0x9f9f63823308ac0d4,25,56),(0x9a66b418a61bebac,25,57),(0x27866c27a8ee3c180,25,59),(0x3032c6de5a611b152,27,55),(0x330c22ac87a5e03a4,27,59),(0x2be5611ca8063255e,28,55),(0x2bb706db01cf2c2a0,29,46),(0x34ddee5e15fe520bc,29,48),(0x515df32448691e6fe,29,52),(0xe5e0045a945e6de3a,30,55),(0xfea1caacf502d1e6,31,54),(0x6f5ba6d43e02789c,31,56),(0x76944bc861a2726,31,59),(0x3dc2ae7042719178,32,32),(0x28166b0dc43803418,32,44),(0x4c2de82b495e195e8,32,46),(0x5b26450d4a3847ea4,32,54),(0xaed013022d60a617c,33,45),(0x18c1c500eb150a92fe,35,52),(0x1239d9842cecdb8270,36,39),(0x5a32784e80acf5c0,36,43),(0x16b63ddf21b733a5a,36,51),(0x110eb9c5c9fc208d10,36,56),(0x245a0188ae947362c,36,58),(0x2c7e1d22feff87a3,38,58),(0x99c3316b349bd718,39,43),(0x12d157a5ac85f53a76,39,57),(0xd4467b1eac84a28,40,43),(0xf3e3900d68754cd8,40,55),(0x5916cbe7f93574c5,40,58),(0x3c7fa5978338051,41,43),(0x3723041e9a14c2cb,41,55),(0xc67d30e36cb19d5,43,43),(0x8896be98cf04db1b,43,44),(0x151fae44f8c403671,43,45),(0xe4b078fd2bbc8fa4,43,49),(0x5fdd9ef7d7312954,43,54),(0x2075d9ffbfa89042f,43,59),(0x31b82a7ad31c91c3e,44,44),(0x160b49a8a1fdb22845,44,46),(0x1b595e572c9b258199,44,58),(0x139e1080e1014bb200,45,52),(0x2eed7de5b9ecbeb9c,45,57),(0xf541b7d389b758760,46,52),(0x13e150b455a97b6076,46,57),(0xd92febec53329c90c,48,59),(0x494d27194e15c3034,49,59),(0xec0dd5caeac1f018f,50,54),(0x931026aada3c4fe1c,51,57),(0x3515f7cfec3fa4c9d,51,59),(0x1f440f63848ac9df0d,52,53),(0x54dcc466ecbfe4ad,52,58),(0x12e285a6ecd2b6513a,53,58),(0x84cc3b63a51ba1995,54,56),(0x12f96075a1665fc2b7,55,56),(0xb77e510a9a85af535,56,56),(0x56d9c685f74e6a5a0,56,57),(0x22abf2b3e43bcf20da,56,59),(0x133329c78d57c9286f,59,59)]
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
theorem conclusion : AffineWireTree.Solves t1604 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1604

namespace W113Vega13.C08.N1606
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1606
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1606.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,44374,0x211011000011,[.raw 2 0x3d75ff5 8 0x13102012e020c04]⟩,⟨2,0x18c19,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,31575,0x1011011200011,[.raw 2 0x1d75ff5 31 0x3a93b01fa3701af3101af2d072a0d2901af271e1e1e161e1505ee15012e02]⟩,⟨2,0x45590,0x110010000211,[.raw 2 0x35f7ff5 27 0x133022d3c143b0f3a14381e370a2c0421041d021b0e1810115017]⟩,⟨2,14227,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x3b0e0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,75873,0x110110201110,[.raw 2 0x35d7f57 25 0x5330a310a2e0a27041e021d021c021a021808102315013b02]⟩,⟨2,23515,0x1001011210001,[.raw 2 0x1f75dfd 12 0x13b020704013a012d012c06]⟩,⟨2,6273,0x1101001210001,[.raw 2 0x177ddfd 8 0x135022304012702]⟩,⟨2,41968,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020135022304]⟩,⟨2,0x1f9e7,0x1101201010001,[.raw 2 0x177ddfd 6 0x13502012702]⟩,⟨2,5347,0x1020010101110,[.raw 2 0x1ff7757 15 0x12d02193a19371936012b0126190b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1606.length) := [(3907,0,0),(9749,0,1),(9703,0,2),(8328,0,3),(8316,0,4),(8813,0,5),(8998,0,6),(8484,0,7),(8500,0,8),(9773,0,9),(8432,0,10),(8656,0,11),(8162,0,12),(4084,1,1),(8128,1,2),(8915,1,3),(9493,1,4),(8318,1,5),(8453,1,6),(8953,1,7),(9123,1,8),(7818,1,9),(9113,1,10),(8595,1,11),(8647,1,12),(0x15fad0,1,54),(3962,2,2),(8824,2,3),(10273,2,4),(8672,2,5),(8243,2,6),(8913,2,7),(8313,2,8),(8024,2,9),(8805,2,10),(8299,2,11),(8685,2,12),(4376,3,3),(8457,3,4),(8946,3,5),(9021,3,6),(8704,3,7),(8807,3,8),(9151,3,9),(8755,3,10),(8895,3,11),(8912,3,12),(0x42197,3,32),(0x1bc24d,3,46),(3303,4,4),(8067,4,5),(9152,4,6),(8242,4,7),(9890,4,8),(8843,4,9),(8762,4,10),(9462,4,11),(8814,4,12),(4193,5,5),(8953,5,6),(9119,5,7),(9607,5,8),(8080,5,9),(9409,5,10),(8965,5,11),(8845,5,12),(4294,6,6),(9028,6,7),(8498,6,8),(8409,6,9),(8926,6,10),(8734,6,11),(8864,6,12),(4220,7,7),(8582,7,8),(9281,7,9),(8478,7,10),(9148,7,11),(9396,7,12),(0x5eff1,7,58),(3726,8,8),(9719,8,9),(8090,8,10),(8498,8,11),(8986,8,12),(3355,9,9),(9703,9,10),(8769,9,11),(9333,9,12),(4104,10,10),(8978,10,11),(8976,10,12),(4171,11,11),(8230,11,12),(4022,12,12),(49933,12,43),(0x2edcdf,12,45),(0xaf147,12,46),(16515,13,43),(0x2f1b3,13,45),(0x2598c,13,52),(0x41288,13,55),(33560,13,56),(0xadc7d,13,58),(10458,15,45),(0x48ec2,15,55),(32149,16,43),(9493,24,43),(0x73888,24,45),(71104,24,52),(0xaa806,24,54),(0x35a5f,24,55),(18765,24,56),(25944,25,43),(0x5d9d5,25,55),(0x2dbdf,25,56),(62353,26,55),(0x94987,27,55),(0xa8f4a,29,36),(0xd64ed,29,44),(0x56453,29,46),(0x54210,29,49),(2684,29,55),(0x69156,30,55),(0x1dcdc,32,36),(0x4b466,32,46),(0x22a1a,32,51),(0x4fdd7,33,45),(5444,33,54),(0x32d76,33,55),(0x29b95f,35,46),(71794,36,43),(0x404eb,36,44),(0x318de6,36,45),(0x419031,36,46),(0x243493,36,56),(0x29419a,36,58),(28286,38,45),(29761,38,52),(912,40,43),(3198,40,52),(259,43,43),(52489,43,51),(62233,43,53),(76458,43,55),(0x1ef600,44,51),(0x8cce6,45,45),(0x8b5e4,45,46),(0x1478bf,45,52),(94414,45,60),(0x141c97,46,58),(0x8c4d1,46,59),(0x11f343,48,58),(0x7b9e8,49,60),(0x5d3bf,51,55),(0x1fefcb,51,56),(0x43c62,51,58),(0x38d1f,52,59),(0x2d826,54,55),(0x255287,54,60),(0x1aecb,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(27,![34,-4,15,0,-38,22,13,-29,-15,-9,-40,15,34]),(842,![24,-33,-18,0,10,8,6,17,-18,-40,8,-8,-8]),(0x1db82,![1,0,0,0,0,0,-1,-2,-1,0,-2,2,4]),(1146,![14,4,2,0,-4,2,-10,-22,-9,-1,-15,21,40]),(45,![20,-16,-22,0,27,-3,-5,6,-7,-40,13,-8,7]),(157,![6,-9,11,0,-37,-22,8,1,40,-25,18,13,7]),(163,![12,-1,11,40,-7,2,30,-39,-26,-29,-2,37,6]),(1721,![15,-15,10,-1,-6,-3,-16,-9,3,8,-23,-5,40]),(427,![33,-29,-19,17,17,-9,-21,21,4,-40,11,-8,-7])]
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
theorem conclusion : AffineWireTree.Solves t1606 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1606

namespace W113Vega13.C08.N1607
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1607
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1607.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1613d0de31bfb10d4,0x110010000112,[.raw 2 0x35f7fd7 23 0x133020a3b0a3a0a370534052e02200218041702121413]⟩,⟨2,0x2a124d744b002ece0,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x13ca88bbf5f0208c8,0x211011000011,[.raw 2 0x3d75ff5 8 0x13102012e020c04]⟩,⟨2,0x9c000a39a57be444,0x110010001112,[.raw 2 0x35f7f57 37 0x1370133012e0601c83b643a4b39193619354b341932012b012a141d0a183c170a1102c51b]⟩,⟨2,0x1bd61bc6b9e1efe58,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,0xcfeca60702b68f08,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x966602410538edc4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x1239e91a95ce335ac,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0xd6268d8ec2642690,0x1001011210001,[.raw 2 0x1f75dfd 12 0x13b020704013a012d012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1607.length) := [(0xd693cfc0fd3c598,7,43),(0x357e836a08efe42fc,12,59),(0x3ebfc2968baa9950,13,43),(0x40f57af0b58f47630,13,45),(0x149653f9e32ce0a12,13,52),(0xcd70030bd6799d840,13,58),(0x18d844ea6077a9edc,13,60),(0x3ab9042d92aade118,16,52),(0x33028851f0e2b5238,17,45),(0x4a9329bcf21dc22a8,17,52),(0x1155ee065293640c8,17,60),(0x2c0070b84552afb30,18,45),(0x576c2dcc6ce98d8d8,18,52),(0xb2609138a90832bc,18,60),(0x4cdd227b0c0ecf08,19,52),(0x2ed25364127dc3530,20,36),(0x7e3b0a0f9524c3f0,20,60),(0x1b33ea8202079a3c0,21,60),(0xbb2b915dd98eef554,22,36),(0x3accbe14f09682a94,22,60),(0x95e8d9ab5f9c93bc,23,36),(0x24186484c34244cc0,23,60),(0x3b60b77ecc579270,24,24),(0x319a54a023f636730,24,25),(0x1987dc1bc8f41cf4c,24,55),(0x4a46d4b67eb6856a0,24,56),(0xe14eed380ae9bd20,24,58),(0x46e50a488550ad30,24,59),(0x69efebc1cd172bb88,24,60),(0x2054d225ef39fedf0,25,29),(0x304696a94469ebb8,25,43),(0x1c002d0d320f1d00,25,47),(0x1b9e9ecf6e5e8d2d0,25,56),(0x265ff409d3159e018,25,58),(0x3d4964947d3089238,26,55),(0x75aba12e073b49f88,27,55),(0x354a9f0e1a70e5620,28,36),(0x11a3bd2d06f0686,28,52),(0x1dab0d4ccdd436600,29,30),(0x53807a0dcaa3bf350,29,54),(0x3b30246bea9d5af2c,29,55),(0x485f12496141a7cb0,30,55),(0x2df51bbe73d386738,30,56),(0x3cca573303e3e1910,31,56),(0x4d14742e0dcd0a008,32,44),(0x5ca8d3f0e5430e18,32,45),(0x503785f01e2f0ba90,32,46),(0x4bc2e6a83b9fc882,32,52),(0x74b1bd0c5d15e67a0,35,45),(0x459ecf0b9c82df3bc,35,52),(0x122ae4dd8e79c72eb2,36,39),(0x4f48952be903886a,36,42),(0x3630915276e4203f6,36,43),(0xb0cc2bf6ee898e81a,36,56),(0x13a402141730828c72,36,57),(0x1deb582cdece0d486,36,58),(0x23b1577e5195be4f6,36,59),(0x68cbee577bf4460,38,43),(0x69ed2f1849d0f134,38,45),(0x2971b529c7302a34,38,55),(0x3c755609d66079d0,40,55),(0x490ad20562f84c3a,41,55),(0x5ea809a14813e8c,43,43),(0x1ba2913041cc1f4d6,43,44),(0x1b0cd8541e177ea22,43,45),(0x307c16b77ec52b16,43,54),(0xeda11267bba5d714,43,55),(0xaa616271128f8526,43,60),(0x6e47492be2f9924bc,44,45),(0x1b768ad4b90c05af3,44,52),(0x101c4d77e47698331a,45,45),(0x73964ab4b30903c03,45,52),(0xcca0a2f0f0fa3c90,45,59),(0x1562e85570aa3230e,46,46),(0x303523bfa02442768,46,57),(0x25b5f5b91ac52a5430,46,58),(0x81c8bcdc4d1fec69e,46,59),(0x6d8dc608d70ae6284,48,56),(0x31276f63d79dd87c,51,51),(0x3df7cc3a80ba5da3a,55,60),(0x74dc1bb1528f9b780,56,56),(0xca12216d172a78f1c,59,59),(0x45db0280b04ec1fbe,59,60)]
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
theorem conclusion : AffineWireTree.Solves t1607 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1607

namespace W113Vega13.C08.N1612
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1612
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1612.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,89808,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x23384,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x1feca,0x110010000211,[.raw 2 0x35f7ff5 10 0x133020139012f012c06]⟩,⟨2,81077,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,7220,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013302]⟩,⟨2,33093,0x1001101111200,[.raw 2 0x1f5d57f 10 0x139012f012c06013302]⟩,⟨2,16440,0x1011011000211,[.raw 2 0x1d75ff5 8 0x12f020604012e02]⟩,⟨2,33736,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,61609,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,0x2a8c6,0x120101011001,[.raw 2 0x37ddd7d 10 0x138020136012f012d06]⟩,⟨2,10218,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1d4b0,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020135022304]⟩,⟨2,14801,0x1101001210001,[.raw 2 0x177ddfd 8 0x135022304012702]⟩,⟨2,15126,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,67588,0x110001020011,[.raw 2 0x35fdff5 26 0x13b02012a02290128022614210a1f1e1a66180a140a11029815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1612.length) := [(3252,0,0),(5619,0,1),(5477,0,2),(5355,0,3),(6086,0,4),(5771,0,5),(4510,0,6),(5673,0,7),(4535,0,8),(5255,0,9),(4917,0,10),(5468,0,11),(5915,0,12),(2747,1,1),(5470,1,2),(5350,1,3),(5859,1,4),(5298,1,5),(5873,1,6),(5764,1,7),(5941,1,8),(5747,1,9),(5938,1,10),(5259,1,11),(5122,1,12),(0x41fe1,1,59),(2765,2,2),(5448,2,3),(5927,2,4),(5294,2,5),(5821,2,6),(5698,2,7),(6166,2,8),(5474,2,9),(6106,2,10),(5099,2,11),(5030,2,12),(3221,3,3),(5708,3,4),(5848,3,5),(5657,3,6),(5501,3,7),(5798,3,8),(5644,3,9),(5616,3,10),(5718,3,11),(5695,3,12),(0x713bf,3,13),(0x941bd,3,16),(0x458a7,3,20),(0x213089,3,24),(0x104ee2,3,29),(32859,3,38),(95628,3,40),(0x141dfe,3,51),(0x92190,3,55),(0x5723e6,3,59),(2876,4,4),(5805,4,5),(5014,4,6),(5137,4,7),(4903,4,8),(5191,4,9),(4827,4,10),(5888,4,11),(6055,4,12),(2920,5,5),(5339,5,6),(5718,5,7),(5434,5,8),(5562,5,9),(5544,5,10),(5621,5,11),(5796,5,12),(3232,6,6),(5883,6,7),(6471,6,8),(6251,6,9),(6343,6,10),(5412,6,11),(5035,6,12),(2722,7,7),(5472,7,8),(5798,7,9),(5380,7,10),(6143,7,11),(6054,7,12),(3271,8,8),(5746,8,9),(6195,8,10),(5741,8,11),(5354,8,12),(3261,9,9),(5627,9,10),(5817,9,11),(5518,9,12),(2958,10,10),(5991,10,11),(5696,10,12),(2572,11,11),(5265,11,12),(2811,12,12),(70965,16,50),(46649,16,57),(0x6046f,20,36),(29623,20,59),(75197,22,45),(82470,23,45),(99212,24,35),(0x8f904,24,36),(12025,24,43),(31001,24,50),(14744,25,25),(1351,25,40),(6482,25,43),(0x8b155,29,36),(0x6044e,29,44),(28395,29,46),(0x605ef,29,49),(0x303b4,29,59),(67057,31,49),(0x1e66e,31,59),(0x8eb8c,32,36),(89688,35,52),(0x5e96b,35,53),(0x8f570,36,39),(0x1fa8e,36,43),(0x2399d2,36,47),(0x85515,36,55),(0x262a3e,36,59),(14787,38,50),(14691,38,52),(0x129a9b,39,45),(0xbe8f7,39,49),(0x7b7c5,39,54),(727,40,43),(39908,43,45),(70430,43,49),(40920,43,54),(41543,43,59),(5275,44,59),(0x129a36,45,50),(0x4664c,45,52),(0x23633,45,56),(0x9e7de,46,59),(0x166b90,47,49),(0x10fb4b,49,49),(0x30d7d,49,50),(0x119f85,49,58),(10365,49,59),(0xa1a17,50,54),(4953,50,59),(0x2683e,51,56),(0x2c9cf,52,58),(0x2e835,53,53),(0x48fa6,53,58),(0x5a90a,53,59),(0xcdcf6,54,57),(46161,54,58),(0x5a51c,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(114,![16,13,18,0,-19,9,11,-31,-17,-7,-29,40,34]),(1036,![8,6,4,-40,-8,-7,-2,9,-6,-4,5,-2,2]),(71358,![0,3,1,0,0,-1,0,-4,0,1,-1,2,3]),(39134,![4,-2,-2,0,2,1,-3,0,-3,-1,-2,1,2]),(631,![40,-16,-20,1,23,13,-30,-2,-34,-11,-25,6,20]),(222,![4,3,-14,-6,-3,-2,14,9,-11,40,-11,5,-5]),(86749,![4,4,0,-1,-3,-4,0,3,-3,-2,4,0,0])]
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
theorem conclusion : AffineWireTree.Solves t1612 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1612

namespace W113Vega13.C08.N1614
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1614
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1614.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xaacafa1,0x110010000211,[.raw 2 0x35f7ff5 8 0x133020139020904]⟩,⟨2,0x7346ffb,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x4eee078,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x6c96c0,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020c04012c02]⟩,⟨2,0x1a88906,0x211011000011,[.raw 2 0x3d75ff5 8 0x13102012e020c04]⟩,⟨2,0x50f16ac,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,0x2d721ab,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013302]⟩,⟨2,0x77ec123,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0xc1a8bcf,0x120101011001,[.raw 2 0x37ddd7d 10 0x138020136012f012d06]⟩,⟨2,0x602cb5a,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020135022304]⟩,⟨2,0x1335984,0x1020010101110,[.raw 2 0x1ff7757 10 0x12d0201380136012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1614.length) := [(0x76727,0,0),(0xed501,0,1),(0xeda97,0,2),(0xed5bd,0,3),(0xed8d1,0,4),(0xedc65,0,5),(0xed74f,0,6),(0xed4cb,0,7),(0xedf1a,0,8),(0xed80f,0,9),(0xed5db,0,10),(0xed6f8,0,11),(0xed65a,0,12),(0x767cd,1,1),(0xed93f,1,2),(0xed787,1,3),(0xed83d,1,4),(0xedde3,1,5),(0xed75e,1,6),(0xed5b7,1,7),(0xed772,1,8),(0xed917,1,9),(0xed33a,1,10),(0xed7fb,1,11),(0xede0a,1,12),(0x768e9,2,2),(0xed9db,2,3),(0xed579,2,4),(0xed759,2,5),(0xede59,2,6),(0xed9e4,2,7),(0xed41c,2,8),(0xedb4e,2,9),(0xeda42,2,10),(0xed60c,2,11),(0xedc23,2,12),(0x76319,3,3),(0xed948,3,4),(0xee048,3,5),(0xed593,3,6),(0xed816,3,7),(0xed48c,3,8),(0xed675,3,9),(0xed21c,3,10),(0xed1f2,3,11),(0xed859,3,12),(0x31e9e661,3,13),(0xa6c5f3d9,3,29),(0x176e129,3,38),(0x24f0f49,3,43),(0xe39d189f,3,45),(0x3eae70d,3,51),(0xc20cfb84,3,55),(0x76754,4,4),(0xed0ca,4,5),(0xedc3e,4,6),(0xee0a5,4,7),(0xed8df,4,8),(0xedfac,4,9),(0xede4d,4,10),(0xed81f,4,11),(0xed3f9,4,12),(0x7656c,5,5),(0xedac5,5,6),(0xedc1e,5,7),(0xed884,5,8),(0xedb55,5,9),(0xedfb2,5,10),(0xedc22,5,11),(0xed4e3,5,12),(0x76890,6,6),(0xed0d8,6,7),(0xed91e,6,8),(0xed1fa,6,9),(0xed0ea,6,10),(0xed90d,6,11),(0xed7d7,6,12),(0x76910,7,7),(0xed8d7,7,8),(0xecfb3,7,9),(0xed52e,7,10),(0xed948,7,11),(0xed60b,7,12),(0x5895697,7,29),(0x7675d,8,8),(0xed666,8,9),(0xed7c8,8,10),(0xed78c,8,11),(0xedc47,8,12),(0x7664d,9,9),(0xed507,9,10),(0xedad5,9,11),(0xed4cd,9,12),(0x7678c,10,10),(0xed3bb,10,11),(0xed981,10,12),(0x7688e,11,11),(0xed9a9,11,12),(0x76766,12,12),(0x4dff5b9,13,34),(0x5cfae5f,13,36),(0x8f3b869,13,56),(0x9e188e7,13,60),(0x25b7b,16,43),(0xb159e8e,16,58),(0x8a1cae3,16,60),(0x4121665,18,24),(0x551a81,18,55),(0x18192b59,22,45),(0x25a038,24,34),(0x46a8a1,24,43),(0x50b31f2,24,49),(0x575c60a,24,56),(0x35b38ab,24,60),(0x2f186e5,25,29),(0x74d2dc,25,43),(0x423b7f2,26,45),(0x3e4b031c,29,36),(0x3249d5c,29,45),(0x6b57194,29,46),(0x104b2f9d,29,51),(0x8069d60,29,57),(0x75c615,29,60),(0x83b69a0,31,45),(0x9c52977,31,49),(0x211f632e,32,36),(0x13009b00,33,45),(0xef24f8f,34,58),(0x317c201,36,38),(0xb3d9dd8,36,43),(0xf104ef02,36,45),(0x751b2d69,36,47),(0x1fca4a00,36,49),(0x20d5eede,36,51),(0x1fcfef1a,36,60),(0x6c029b,38,56),(0x1b2ee9a,38,60),(0x740f7e,40,60),(0x104b11d,43,44),(0x95ec6e,43,45),(0x2e35114,43,49),(0x45d07d,43,59),(0x16ebb60f,45,47),(0x11a1cf4e,45,50),(0x188b9dc1,45,51),(0x77ee2d2d,45,59),(0xaeb1a8b,45,60),(0xd7340e8,46,56),(0xa846c23b,47,49),(0x3a70dddc,47,54),(0x30bb5e3c,49,51),(0x1b5ce156,49,58),(0x16ebeed7,49,60),(0x4b16d607,50,54),(0x4dcbbb65,51,56),(0x3be64b1b,54,56),(0x46241b70,54,60),(0xfa138df,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4aff0,![40,14,-5,-3,-28,-37,8,26,-29,8,24,14,-6]),(0x86a40,![27,-4,-17,3,32,19,-31,-12,-40,-9,-27,13,29]),(0x5f72d,![26,27,-13,40,14,-24,-18,10,4,-16,6,-4,-40]),(0xcd93b,![25,21,11,-40,-17,-20,-14,20,-12,10,-6,-6,-1]),(0x45a54,![21,-21,-40,19,30,5,-26,40,-19,-7,14,-17,-35]),(0x12ae27,![10,-11,-4,24,23,-6,-16,-15,-5,0,-9,6,40]),(0x1dca7,![17,22,-18,-34,3,0,13,16,-18,24,-15,-40,29]),(0x79366,![2,-4,25,-40,24,28,-38,-17,-4,-30,-35,-10,-14]),(0x94f59,![25,-29,-38,1,25,31,1,13,-40,-10,-3,-14,12]),(0x99d33,![7,16,8,5,27,-6,-6,-34,-11,-40,6,22,5]),(0xbc684,![14,16,-24,40,5,-20,4,14,4,-3,28,-6,-37]),(0x27f01a3,![1,-3,1,4,0,-1,-2,0,0,1,-1,1,2]),(0x340eb,![11,-28,14,40,-1,-13,-16,0,3,8,-14,12,18])]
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
theorem conclusion : AffineWireTree.Solves t1614 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1614

namespace W113Vega13.C08.N1616
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1616
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1616.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x229b2,0x110010000211,[.raw 2 0x35f7ff5 10 0x133020139012f012c06]⟩,⟨2,0x24202,0x210010000111,[.raw 2 0x3df7fd5 10 0x13302013c0134012c06]⟩,⟨2,69446,0x100100111200,[.raw 2 0x37df57f 10 0x12e0201390131012f06]⟩,⟨2,28498,0x200100111100,[.raw 2 0x3fdf55f 10 0x12e02013c0134013106]⟩,⟨2,57306,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13c0134012e06013102]⟩,⟨2,68893,0x1000120111100,[.raw 2 0x1fdf55f 29 0x323d323c19394b2e4b2d022b022601fa240a1e14194618029317013102]⟩,⟨2,11526,0x1001101111200,[.raw 2 0x1f5d57f 10 0x139012f012c06013302]⟩,⟨2,25443,0x1001010120110,[.raw 2 0x1f777d7 14 0x13d01370136012f012d0a013802]⟩,⟨2,49393,0x1020010101110,[.raw 2 0x1ff7757 10 0x12d0201380136012f06]⟩,⟨2,0x255cf,0x120101011001,[.raw 2 0x37ddd7d 10 0x138020136012f012d06]⟩,⟨2,2145,0x110101021001,[.raw 2 0x35ddf7d 14 0x13802013d01370136012f012d0a]⟩,⟨2,61338,0x1211011000011,[.raw 2 0x1d75ff5 10 0x13c0134013106012e02]⟩,⟨2,70701,0x1101021010001,[.raw 2 0x177ddfd 10 0x13d013c013606012702]⟩,⟨2,28353,0x1101201010001,[.raw 2 0x177ddfd 6 0x13502012702]⟩,⟨2,1198,0x1001021011011,[.raw 2 0x1f7dd75 10 0x13d02013c0136012706]⟩,⟨2,39824,0x2010010101110,[.raw 2 0x3df7757 6 0x12d02013502]⟩,⟨2,43183,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020135022304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1616.length) := [(2154,0,0),(7842,0,1),(6898,0,2),(5735,0,3),(4170,0,4),(5039,0,5),(7332,0,6),(7277,0,7),(7160,0,8),(7212,0,9),(6819,0,10),(6388,0,11),(6841,0,12),(2574,1,1),(5334,1,2),(5871,1,3),(6318,1,4),(6453,1,5),(5796,1,6),(6515,1,7),(4618,1,8),(5964,1,9),(6219,1,10),(5996,1,11),(5823,1,12),(68872,1,45),(0x21980,1,58),(2670,2,2),(6805,2,3),(7114,2,4),(6523,2,5),(5766,2,6),(6001,2,7),(5547,2,8),(5125,2,9),(6589,2,10),(5900,2,11),(4985,2,12),(2695,3,3),(5824,3,4),(6434,3,5),(5807,3,6),(5732,3,7),(6861,3,8),(7009,3,9),(5034,3,10),(5903,3,11),(7170,3,12),(0xa4178,3,13),(40499,3,24),(0x1e904f,3,29),(69845,3,38),(0x26db33,3,45),(58771,3,54),(0x12bc40,3,55),(0xb86e4,3,60),(2064,4,4),(7101,4,5),(6376,4,6),(6141,4,7),(7135,4,8),(7679,4,9),(5343,4,10),(6418,4,11),(7867,4,12),(2911,5,5),(6057,5,6),(5490,5,7),(7900,5,8),(5794,5,9),(5976,5,10),(5531,5,11),(5640,5,12),(2972,6,6),(6225,6,7),(5118,6,8),(6064,6,9),(6069,6,10),(6156,6,11),(6061,6,12),(3127,7,7),(5080,7,8),(6090,7,9),(6062,7,10),(6619,7,11),(6288,7,12),(2447,8,8),(5260,8,9),(5517,8,10),(6456,8,11),(5814,8,12),(2297,9,9),(7119,9,10),(6056,9,11),(4454,9,12),(2597,10,10),(6601,10,11),(7550,10,12),(2708,11,11),(5591,11,12),(2055,12,12),(63981,12,43),(0xbb4d4,12,61),(19954,16,43),(50913,16,58),(0x1f0b6,18,61),(0x1b3e6,22,61),(34637,24,36),(11449,25,43),(0x2a475,25,45),(15005,25,54),(0x9e3f6,29,36),(0x46644,32,36),(0x55fa7,35,54),(0xd8961,35,60),(0x6d048,36,39),(77222,36,43),(0x18f35b,36,45),(0x1d293,36,46),(0x2051cd,36,47),(0x90ff4,36,51),(0x9e56b,36,55),(0x5a425,36,61),(29927,38,52),(0x487c4,39,49),(77,43,43),(20095,43,45),(15577,43,49),(65339,43,54),(25504,43,60),(51260,43,61),(0xf108d,45,45),(0x1d7124,45,50),(0x71032,45,52),(94691,45,57),(0x286233,45,59),(0x2ce15,45,61),(0xb809c,46,56),(0x14909a,47,49),(0x133c31,49,49),(0x88949,49,51),(0x10317b,49,58),(0x419c4,49,59),(0x1926f5,50,54),(0x42d9a,50,60),(0x41429,50,61),(0x2618d,51,56),(55796,51,58),(0xa8d32,52,54),(0x4a5f8,52,55),(0x66d93,52,61),(0x11fe40,54,57),(0x56f1b,54,59),(61641,56,61),(0x633ef,57,60),(0x21bf6,59,59),(11544,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(38217,![0,2,1,0,0,0,0,-3,-2,0,-2,4,3]),(431,![3,25,14,3,0,0,1,-29,-19,-4,-19,40,28]),(44865,![2,-2,-3,1,2,3,-4,0,-3,0,0,0,0]),(6958,![1,-1,1,0,1,-1,1,0,0,-4,0,1,-1]),(644,![3,-6,3,-1,-17,13,-2,29,7,14,-15,-23,-40]),(301,![30,-33,-7,-8,-13,36,-17,-5,-40,11,-21,9,20]),(878,![19,-11,-26,30,30,7,-4,-1,-24,-39,26,2,-40]),(303,![34,25,-8,-21,-20,-40,19,34,-37,8,21,10,2])]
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
theorem conclusion : AffineWireTree.Solves t1616 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1616

namespace W113Vega13.C08.N1618
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1618
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1618.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x1c5ca0bb89ea59f518388,0x1000120111100,[.raw 2 0x1fdf55f 25 0x283e19390f2e0f2d022b1e240a1e1a180410100d6915013102]⟩,⟨2,0x3b3fa4cfd3bf1ce0a15e8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0xfd249340b69713d83360,0x100100110200,[.raw 2 0x37df5ff 12 0x1370201390131012f020308]⟩,⟨2,0x1ec1215eb069f1544468c,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x15c10660bdccd18e8c294,0x210010001111,[.raw 2 0x3df7f55 10 0x1330203040136020c04]⟩,⟨2,0xc413afc589c271971368,0x110010001211,[.raw 2 0x35f7f75 10 0x133020304013a020904]⟩,⟨2,0xe1881d6c2b7e1b7bc740,0x1000100111102,[.raw 2 0x1fdf55f 32 0x643e283d0f390f3528341432072b10211e16081210110610320c019b1b013102]⟩,⟨2,0x179be2a1b60a69fd5dac,0x1011010001211,[.raw 2 0x1d77f75 15 0x12f02030401390137013601300209]⟩,⟨2,0x1abd48daf9ff0ab0fe894,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x1d8422a5d44b712a17e88,0x1000210101100,[.raw 2 0x1ff775f 23 0x13e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0xed1cc54766e69c491564,0x110201011001,[.raw 2 0x35fdd7d 14 0x13802013e013701340131012f0a]⟩,⟨2,0x9193289d71850827ae40,0x110201011011,[.raw 2 0x35fdd75 14 0x1380134013306013e0136012f06]⟩,⟨2,0x9ea675fa71087e20cb48,0x120101011001,[.raw 2 0x37ddd7d 10 0x138020136012f012d06]⟩,⟨2,0x6e2d460fb69cb5291054,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913013e02]⟩,⟨2,0x158efafcf8b138490344,0x111021010011,[.raw 2 0x357ddf5 29 0x5a31142e142d012b08210a20021e0a1d021a08191218140d5f19013e02]⟩,⟨2,0xba163120eb55c84de00,0x102101110000,[.raw 2 0x37dd5ff 8 0x13602012f020304]⟩,⟨2,0x59817b517f2e055851b0,0x10210101110,[.raw 2 0x3df7757 6 0x12702013502]⟩,⟨2,0x8b2aa2f2ba17ceab7214,0x2010010101110,[.raw 2 0x3df7757 6 0x12d02013502]⟩,⟨2,0x889a509d709bb7a62c94,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0xc5b57041af856203920,0x121101010001,[.raw 2 0x375ddfd 10 0x1380136012f06012d02]⟩,⟨2,0x61119294feaf3b671848,0x1001011210011,[.raw 2 0x1f75df5 25 0x1290521051e0a1a2019051705150511050d6913013d020304]⟩,⟨2,0x58bce9db703869caeee0,0x1001011211011,[.raw 2 0x1f75d75 31 0x4b3403281420281f0a1e321a7e1914160a120a111e0d03ae03038619013d02]⟩,⟨2,0x628e0eb94401185406f8,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1618.length) := [(0x3406d2eb385edf143fb14,3,38),(0x10942ba2396105e8b6c9c,3,40),(0x1bb86df70901afe3b6018,3,41),(0x1152aefe96cf67688e1b0,13,50),(0x3cd7c378ea9bcb405a1d0,13,51),(0x584a542a9b27d6de27a8,14,14),(0x1b068a97e63e0e87113fc,14,60),(0x150c5a856eaa93f5c3458,16,33),(0x2a88db14fd4567812b114,16,51),(0x893109f67f05b54163c3c,17,52),(0x3eae38372920596766948,18,46),(0x34e56a1469298f878cacc,19,46),(0x507c0318cd4c9c7cece8,20,62),(0x9866fe8fed48c0f66c18,21,29),(0x4d437f0154435bf9009f8,21,49),(0x7959a9dcc0c54cf6e218,22,45),(0x54f28681fbd7b1684e38,23,49),(0x259776949a9002175148,23,61),(0xb7c64978e9cf7e33ac98,24,25),(0x1cc4a478b056eb24bcd30,24,45),(0xb5242323799f98798e8,24,52),(0x7dde3c445786ea77a7e00,24,61),(0x193fd6a09154793bf5e28,25,39),(0x44666be703d4159ae03a,25,43),(0xa0b0abc305cfcac4edec,25,58),(0x3bb1a9e3d62190a825278,26,45),(0x284198c0f11b25c759e54,26,52),(0x1da268967b7b911df6734,26,56),(0x732d656abfd377f4f44b4,26,62),(0x405e5ca78ad2e6396a48,27,29),(0x4fb4a67fea04936015218,27,49),(0xc22b074701b3a2ebac10,28,29),(0xcd25d01b58cef46e396c,28,61),(0xe4f39db28ac42ba3e0c8,29,30),(0x2e0ad49981bacaa4eae,29,43),(0x2bb84cd750b2a517136c4,29,44),(0x5651da416815b5c50994,29,50),(0x237b0edb0ec4a347427e8,30,58),(0x589368e1b94442b06cabc,30,62),(0x1ed0b0d0e36b747e46610,31,45),(0x28f6bce41494c55fd373c,32,52),(0x6f742444c3dc42ce9b624,32,61),(0x9cd36bfbd745fbf3b10,33,33),(0x43f2b62a720c44f39c68,35,40),(0x1d3b73906a61c48449d38,36,43),(0x4683bb6ad2ab425cfbd8,38,45),(0x40628bc2867ae342f498,38,49),(0x3963e2a9261295ff145e,38,52),(0x19b71ebe34eaf20023f4a,38,62),(0x110bd852c2b5a5adea6f1a,39,39),(0x4addd2329cb324261573,39,43),(0xb5676d955b62d1490e8,40,43),(0x69462db7de523caacede,40,51),(0x5c9e75ff5314bbfca19,41,43),(0xa9a1dfa319f605f97426,41,52),(0x1cf5d16e5e0b667cceb0,41,57),(0x2baf4300ed2f190b6874,41,62),(0x6c08f099c61a2d350b3a,42,45),(0x22fb53aa1ab5b7ae25c4,42,52),(0x912dbde52ee1c80308e6,42,58),(0x16c8cd91858dc55ce312,42,61),(0x335af0aa001d8011a72,43,43),(0x15a19bd397238aa260983,43,44),(0xb4095c76fc9050110ae4,43,45),(0x272fa806c6d3017f14d,43,52),(0x47787dceb4b9e544f2e,43,54),(0x1a7296afade1600beb5a,43,62),(0x13973d341cb57ef109728,51,60),(0x3720606d17bcdca30a202,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1618 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1618

namespace W113Vega13.C08.N1619
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1619
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1619.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x30c71,0x110010000211,[.raw 2 0x35f7ff5 8 0x133020139020904]⟩,⟨2,96423,0x100100111200,[.raw 2 0x37df57f 10 0x12e0201390131012f06]⟩,⟨2,93863,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,42646,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x1eac1,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,6779,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013302]⟩,⟨2,20790,0x1011011000211,[.raw 2 0x1d75ff5 10 0x1390131012f06012e02]⟩,⟨2,0x2a794,0x120101011001,[.raw 2 0x37ddd7d 10 0x138020136012f012d06]⟩,⟨2,34248,0x1001210101100,[.raw 2 0x1f7775f 8 0x13b02013e022404]⟩,⟨2,14968,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,0x1d643,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020135022304]⟩,⟨2,6509,0x1101201010001,[.raw 2 0x177ddfd 6 0x13502012702]⟩,⟨2,23868,0x1001011210011,[.raw 2 0x1f75df5 25 0x1290521051e0a1a2019051705150511050d6913013d020304]⟩,⟨2,3203,0x110201010011,[.raw 2 0x35fddf5 8 0x13e022404013b02]⟩,⟨2,30393,0x112001010011,[.raw 2 0x35fddf5 6 0x13e02013b02]⟩,⟨2,6524,0x1020010101110,[.raw 2 0x1ff7757 10 0x12d0201380136012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1619.length) := [(3171,0,0),(6549,0,1),(6727,0,2),(6291,0,3),(6432,0,4),(6598,0,5),(6456,0,6),(6281,0,7),(6571,0,8),(6274,0,9),(6285,0,10),(6545,0,11),(6593,0,12),(3403,1,1),(6782,1,2),(6244,1,3),(6447,1,4),(6533,1,5),(6759,1,6),(6084,1,7),(6150,1,8),(6305,1,9),(6068,1,10),(7024,1,11),(6954,1,12),(0x36529,1,49),(3411,2,2),(6434,2,3),(6537,2,4),(6465,2,5),(6747,2,6),(5980,2,7),(6029,2,8),(6266,2,9),(6042,2,10),(7208,2,11),(6934,2,12),(2510,3,3),(7150,3,4),(6951,3,5),(6399,3,6),(6142,3,7),(6833,3,8),(6296,3,9),(5916,3,10),(5976,3,11),(6786,3,12),(0x288ed0,3,13),(0x178afd,3,24),(0x1f7745,3,29),(0x3d9e25,3,36),(41171,3,43),(0x54ea64,3,45),(0xc9cc5,3,54),(0x1f94cd,3,55),(0xa0a0d,3,61),(3044,4,4),(6314,4,5),(6382,4,6),(6737,4,7),(6522,4,8),(6593,4,9),(6873,4,10),(6473,4,11),(6207,4,12),(3164,5,5),(6542,5,6),(6585,5,7),(6301,5,8),(6594,5,9),(6637,5,10),(6715,5,11),(6479,5,12),(3358,6,6),(6169,6,7),(6248,6,8),(6347,6,9),(6159,6,10),(6979,6,11),(6859,6,12),(0x6cfcf,6,45),(3473,7,7),(7047,7,8),(6710,7,9),(6846,7,10),(5510,7,11),(6024,7,12),(3343,8,8),(6783,8,9),(7017,8,10),(5893,8,11),(5931,8,12),(3291,9,9),(6664,9,10),(6042,9,11),(6288,9,12),(3340,10,10),(5500,10,11),(6128,10,12),(3835,11,11),(7472,11,12),(3501,12,12),(5978,13,43),(0x45919,16,58),(45566,16,61),(0x2a859,21,45),(0x465ff,24,52),(0x5ce92,24,61),(14375,25,43),(24216,25,62),(0x301fe,29,36),(30099,29,44),(0x81940,29,49),(43986,29,61),(0x73b1b,32,36),(21658,32,52),(0x2e5eb,33,36),(29626,35,60),(0x24b3a,36,39),(0x28f85,36,43),(0x1e0af1,36,45),(0x24bdd9,36,47),(0x1c135,36,51),(0x1aaac,36,61),(0x19dd35,36,62),(9740,38,52),(11097,38,61),(49605,39,45),(0x106846,39,49),(52904,43,44),(54048,43,45),(22118,43,49),(6276,43,56),(51766,43,60),(0x94d16,44,56),(0xada46,45,45),(14017,45,49),(0x152ed4,45,50),(0xba1a6,45,52),(0x7c356,45,56),(0x1b4952,45,59),(0x34c3b,45,61),(0x442d4,46,61),(0x19ea9f,47,49),(0x4a85f,47,54),(0x4baa1,49,50),(0xa9317,49,51),(0x11faf0,49,58),(0xce336,50,54),(0x5721a,51,61),(0x8c5f0,52,54),(0xa29bb,52,55),(37870,52,58),(0x4f13d,53,58),(0x66903,54,56),(0x7baff,54,57),(0x7d3d6,55,56),(96689,58,59),(8232,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(24180,![1,2,2,0,-1,0,1,-3,-2,-1,-2,4,3]),(104,![5,18,22,-1,-6,2,15,-26,-21,-12,-23,40,26]),(1017,![11,-10,-9,-8,-3,15,10,24,-40,28,-19,-9,5]),(3427,![9,5,-1,40,-16,-14,2,10,-11,6,16,13,-9]),(95097,![1,0,1,0,-1,-1,-1,-3,-2,2,0,3,4]),(0x19645,![3,0,-2,0,3,1,-4,0,-3,-1,-1,0,-1]),(77924,![0,2,0,0,2,-1,0,-4,1,-4,3,2,-2])]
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
theorem conclusion : AffineWireTree.Solves t1619 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1619

namespace W113Vega13.C08.N1620
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1620
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1620.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2aab0,0x210010000111,[.raw 2 0x3df7fd5 10 0x133020135012d012c06]⟩,⟨2,0x23407,0x110010000211,[.raw 2 0x35f7ff5 10 0x133020139012f012c06]⟩,⟨2,53611,0x200100111100,[.raw 2 0x3fdf55f 10 0x12e0201350131012d06]⟩,⟨2,0x24712,0x1200100111100,[.raw 2 0x1fdf55f 10 0x135012e012d06013102]⟩,⟨2,61477,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1350131012d06012e02]⟩,⟨2,35289,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1350133012d06012c02]⟩,⟨2,0x1bff6,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,36982,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020135022304]⟩,⟨2,0x310c1,0x120101011001,[.raw 2 0x37ddd7d 10 0x138020136012f012d06]⟩,⟨2,14006,0x1021010100110,[.raw 2 0x1f777d7 10 0x136012f012d06013802]⟩,⟨2,14635,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1620.length) := [(1677,0,0),(2594,0,1),(2424,0,2),(1564,0,3),(2048,0,4),(2493,0,5),(2706,0,6),(2956,0,7),(2099,0,8),(2784,0,9),(2195,0,10),(2236,0,11),(3821,0,12),(1198,1,1),(2246,1,2),(3066,1,3),(3280,1,4),(2415,1,5),(2718,1,6),(2364,1,7),(2819,1,8),(1964,1,9),(3191,1,10),(2326,1,11),(2179,1,12),(1233,2,2),(2868,2,3),(2870,2,4),(2766,2,5),(2352,2,6),(2615,2,7),(2329,2,8),(2593,2,9),(2572,2,10),(2541,2,11),(2230,2,12),(1705,3,3),(2656,3,4),(2456,3,5),(2684,3,6),(2221,3,7),(3751,3,8),(2281,3,9),(3148,3,10),(2931,3,11),(1042,3,12),(0x488fc5,3,45),(0xafc4e,3,58),(1088,4,4),(2337,4,5),(2842,4,6),(2458,4,7),(3497,4,8),(2448,4,9),(2945,4,10),(2642,4,11),(2011,4,12),(1410,5,5),(2041,5,6),(2067,5,7),(2357,5,8),(2859,5,9),(2293,5,10),(3118,5,11),(2790,5,12),(1834,6,6),(3600,6,7),(2796,6,8),(2287,6,9),(2795,6,10),(1654,6,11),(2275,6,12),(0x11b2a8,6,29),(0x2a73e3,6,36),(2109,7,7),(2278,7,8),(3038,7,9),(2022,7,10),(1663,7,11),(2387,7,12),(1388,8,8),(1788,8,9),(3362,8,10),(2633,8,11),(1691,8,12),(1640,9,9),(1853,9,10),(2612,9,11),(2773,9,12),(1567,10,10),(2797,10,11),(1961,10,12),(1496,11,11),(2340,11,12),(2476,12,12),(74862,12,43),(0x211c5e,12,52),(0xcc867,12,57),(3358,13,43),(0x2e0a9,13,50),(19684,13,56),(0x5316b,13,57),(0x96ffe,13,58),(0x608dd,20,54),(0x7c9ef,22,45),(0x3febf,23,45),(0x129302,24,36),(0x93f22,24,45),(0x1e6ef,24,50),(40971,24,52),(10269,24,56),(0x349e3,24,57),(0x93d19,24,58),(53255,25,29),(15801,25,43),(2105,25,45),(67258,25,47),(7737,25,50),(0x15f145,29,36),(0x569b3,29,44),(0xc647e,29,57),(0x14b374,29,58),(63634,31,36),(0x288fe,32,36),(0x4936e,32,58),(0x532d5,33,36),(0x42242,36,43),(0x5be881,36,45),(0x17d44c,36,47),(0x4dbb5,36,48),(0x23157a,36,49),(27324,38,52),(34185,39,45),(0xdc49b,39,49),(0x867bf,39,54),(1744,40,55),(20274,43,45),(0x1e076,43,54),(74532,43,58),(0x1b36d,44,55),(0x56358,45,46),(0x211217,45,50),(0x1ace4,45,52),(0xeffea,45,57),(0xa6545,46,52),(0x63e34,46,56),(0x46a39,46,58),(0x138337,47,49),(0x80816,49,49),(0x10ccfd,50,54),(0x3c46c,51,56),(0x2b196,52,52),(0x3eb2c,52,54),(0x28eb6,52,55),(0x32f63,52,58),(0x25ee73,54,57),(0x11d58b,55,56),(0x7ed1d,55,57),(0x388ce,56,57),(0x6789d,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(545,![2,25,6,1,6,-2,-11,-30,-16,-14,-14,40,22]),(244,![1,-11,-19,31,40,-5,2,-7,-18,-23,25,-2,-12]),(439,![8,1,-1,-13,-6,15,-31,-40,-11,-3,-6,26,35]),(33866,![3,-1,-3,2,4,1,-2,0,-3,-3,-1,-1,-1]),(177,![28,4,-8,-23,-3,-15,24,13,-8,-9,-1,-22,40]),(959,![17,-21,2,8,17,-35,30,-34,40,-22,-1,27,-5]),(17362,![0,0,1,0,1,-1,-3,-3,-1,1,0,3,4]),(331,![13,20,16,-8,-17,-40,40,5,7,-1,13,-7,28]),(22789,![4,-2,-2,2,4,-1,1,0,-4,-1,0,-3,2]),(890,![36,-18,-21,21,40,-5,7,5,-38,-12,1,-29,22]),(120,![14,-20,8,-35,-30,14,-9,29,-26,40,-39,-7,25])]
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
theorem conclusion : AffineWireTree.Solves t1620 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1620

namespace W113Vega13.C08.N1623
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1623
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1623.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x4da0b,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,63201,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,33947,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,13957,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,50691,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x1bf85,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020c04012c02]⟩,⟨2,1462,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,34744,0x1021010100110,[.raw 2 0x1f777d7 10 0x136012f012d06013802]⟩,⟨2,0x2c628,0x120101011001,[.raw 2 0x37ddd7d 10 0x138020136012f012d06]⟩,⟨2,0x2c6b6,0x1000120111100,[.raw 2 0x1fdf55f 33 0x3903b02f73003902d102b012a05ee240a210a1f0a1903e0180a0f09b017013102]⟩,⟨2,5726,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1623.length) := [(19351,0,0),(38876,0,1),(39066,0,2),(39390,0,3),(38637,0,4),(38869,0,5),(38451,0,6),(38756,0,7),(39345,0,8),(39299,0,9),(38618,0,10),(39106,0,11),(38649,0,12),(19478,1,1),(38790,1,2),(39024,1,3),(38973,1,4),(38845,1,5),(38725,1,6),(38794,1,7),(38805,1,8),(38959,1,9),(38752,1,10),(39050,1,11),(39099,1,12),(18826,2,2),(39153,2,3),(40221,2,4),(39083,2,5),(38286,2,6),(38494,2,7),(38011,2,8),(38069,2,9),(39192,2,10),(39296,2,11),(39605,2,12),(19260,3,3),(38775,3,4),(38274,3,5),(39598,3,6),(38883,3,7),(38349,3,8),(38613,3,9),(38810,3,10),(39164,3,11),(40016,3,12),(0x283257,3,29),(0x2158e,3,38),(0x2b96e5,3,57),(18685,4,4),(38690,4,5),(39490,4,6),(39279,4,7),(39916,4,8),(39804,4,9),(38633,4,10),(38601,4,11),(38158,4,12),(19649,5,5),(39427,5,6),(39349,5,7),(39066,5,8),(38934,5,9),(39103,5,10),(38061,5,11),(38020,5,12),(18764,6,6),(38590,6,7),(39254,6,8),(38988,6,9),(38983,6,10),(38975,6,11),(37933,6,12),(0x5a96f,6,29),(0x203c3,6,56),(0xbd15d,6,57),(19444,7,7),(38957,7,8),(38773,7,9),(39060,7,10),(38580,7,11),(38175,7,12),(18955,8,8),(37994,8,9),(39317,8,10),(38627,8,11),(39448,8,12),(19021,9,9),(39191,9,10),(38905,9,11),(39602,9,12),(19457,10,10),(38598,10,11),(38265,10,12),(19896,11,11),(40301,11,12),(19820,12,12),(0x2f4937,12,45),(0x3a5fb,12,59),(11560,14,45),(50933,15,45),(71723,17,45),(0x69622,17,52),(46154,18,45),(0x4a62b,18,52),(0x19989,20,54),(5523,20,55),(19302,21,52),(0x2872e,21,54),(0x42d21,21,57),(0x1e5f6,21,59),(0x88b04,22,45),(0x55a71,22,54),(12093,23,43),(0x59f0e,23,45),(0x163924,24,36),(92717,24,39),(10070,24,43),(0x1bff7,24,45),(7874,25,25),(203,25,38),(11895,25,43),(0x665af,25,47),(97379,25,56),(0x5e552,25,57),(0x3e2de,26,45),(0x13250e,29,36),(23907,29,39),(79532,31,36),(0xd3761,31,45),(0x290cc,31,57),(0x23b07,32,52),(0x46a68,32,54),(0x20a52,33,36),(0x3aad4,33,45),(0x17bc64,35,59),(0x18931,36,43),(0x1a223a,36,45),(0x2d3ef8,36,48),(0x5ab88,36,51),(0x103aff,36,52),(17949,38,50),(26757,38,58),(0x34410,39,39),(25526,39,54),(13311,43,45),(39594,43,52),(65837,43,56),(90682,43,57),(93344,43,59),(36035,44,54),(26656,46,56),(0xe57cf,47,57),(0x2c664,48,56),(0x3a5b5,49,57),(0x55890,50,52),(0x6068a,50,54),(0x110313,50,57),(45511,50,59),(0x71b82,52,52),(0x60b2b,52,55),(87804,52,58),(0x45098,52,59),(0xb2333,54,58),(0x83a07,55,56),(0x93a7d,58,59),(20617,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(25970,![2,-1,0,-1,-3,4,0,-4,-2,1,0,0,1]),(1075,![5,6,8,17,-7,-25,-9,-15,-5,3,-12,33,40]),(91,![15,-1,-37,-9,40,6,1,-4,-34,-32,12,-2,22]),(2282,![13,4,17,-25,-15,-11,40,12,-9,-4,0,-11,17])]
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
theorem conclusion : AffineWireTree.Solves t1623 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1623

namespace W113Vega13.C08.N1625
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1625
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1625.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xe2f5b0d543b7a203fb482,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,0xddae79d4c3dcdbc1d6574,0x211011000011,[.raw 2 0x3d75ff5 8 0x13102012e020c04]⟩,⟨2,0x3cceee88eb14c5008fc63e,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0xb91cc9f660c74b653f16e,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x27ea1139f9d94dfcda7440,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x74b895b554588541fe2ea,0x1011010000211,[.raw 2 0x1d77ff5 8 0x12f02012e020604]⟩,⟨2,0x239a1a9f075c95aa41f620,0x120101011001,[.raw 2 0x37ddd7d 10 0x138020136012f012d06]⟩,⟨2,0x4a74c939ae3ef37f289de,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x256dc04d6a460ed3796c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0xf6e4506615bb0948cf030,0x111021000011,[.raw 2 0x357dff5 35 0x131027d3c6437193001962d062b012602de240a1901a018141101c80c01960603a919]⟩,⟨2,0x2bfaf56db7b13b060b912,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020135022304]⟩,⟨2,0x2a142b714ced6069f029c,0x101101010021,[.raw 2 0x375ddfd 14 0x13c013b0137013501340a012d02]⟩,⟨2,0x19ee64df12efd38b6a4fc,0x101121010001,[.raw 2 0x375ddfd 25 0x283c0f3b2836283519311430012b2824021b1a184115012d02]⟩,⟨2,0x7ac725c69e0ebcb0512,0x110011001021,[.raw 2 0x35f5f7d 10 0x13c0201370134012f06]⟩,⟨2,0xb11c5189b28e5f9e9779c,0x2010010101110,[.raw 2 0x3df7757 6 0x12d02013502]⟩,⟨2,0x824aa95998141dfa731e2,0x1000120111100,[.raw 2 0x1fdf55f 35 0x7d3c6437193001962d062b012602de240a1901a018141101c80c01960603a919013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1625.length) := [(0x6c3d795405c6727df90c8,6,42),(0x236041def66e1e6c6c640,13,24),(0x610cd71e71c03e27c6a5f2,13,53),(0x4c344594c7beb152c98ee,13,57),(0x393dd83dc90cc0aba82c3e,13,58),(0x1eb1a372c7332d20938fd6,13,60),(0x242db16842d3fbf25f1066,14,53),(0x6a24008b31e3ebf2d918,14,57),(0x3244a5df7450e154e51fcc,14,60),(0x1100629c8a22dd17a7fe2a,15,45),(0x2b637458754db34570fe38,15,52),(0x246d2da854ce9911cba220,16,45),(0xd25422d2715c3c9487a5e,16,58),(0x3e4ebb793d721d76f0744,17,52),(0x3fdfa2b129c6a6127f655e,17,53),(0x11bcb5b63d93ac59f62c12,17,56),(0xe37ca5080f0e1774254fc,18,35),(0x200e55ddc2372bbf1eb54,18,52),(0x4a70d9e19dd0e4abad10cc,18,54),(0x59c5c37721034e0d1def78,19,52),(0xda4aca28863358a464fcc,20,24),(0x25da37fdba050c376b9882,21,54),(0x65396282120a1074f8178,23,25),(0x6f0bd204e0db0926a79f8,23,45),(0x5d1da43417ca26611dc7e,23,59),(0x11d790511407a4793c0740,24,24),(0x2aa283ecb4529de9298ad0,24,29),(0x359cc2a4aedd6700ffe24,24,43),(0x593060ad8ec72f922e07c,24,45),(0x2c725d31928686e1d3b888,24,57),(0x73c052f54224a2ebf4cb0,25,36),(0xa2c1561fd41f2e876b5b74,25,59),(0x18f6abf058c1cea72043ec,26,36),(0x3a8b5773dc72a3f3ba52d0,26,45),(0x40dca04bbb1bcd2586fd12,26,60),(0x8f164ea3dfbe92de10b948,27,36),(0x44c293f8b7e049733b5ac2,27,59),(0xd1495ae06e554e037de90,27,60),(0x10ee6fcb7021d948aea072,28,52),(0x1951c3e6bbed3401a02ba4,29,31),(0x19a26c7c22dd82bf9a3378,29,46),(0x1c41697c719e15bfc03f28,29,52),(0xa6e950d72c35d6e9c63a06,29,60),(0x6d9b7e2394230fde5537b4,30,36),(0x200534f7026d2ba952bd00,30,45),(0x9c08c2ddadbbc2bf370e48,31,45),(0xcf2570b9e05d1a9711ee,31,54),(0x6e4f79388fb4aec198a5a2,31,57),(0x12775d737f2a58689e0218,32,32),(0xd4a7027369e3120a73040,32,52),(0x1de4411dd6f356356328d6,32,54),(0x3d35ea1f3cf67b3c6ee760,32,55),(0x31ab8136b6472c7446be4a,33,52),(0x1a73c5c6a020b8bc3ee1a8,36,38),(0x6f845c259e83f11e3fce4,36,41),(0x24a194981a8c1772837106,36,43),(0x58c21d76fde49bcf361ebd,37,59),(0x6882a073265e3e13af2e7,38,52),(0xedf87b01e88eefe4dcb3b,38,59),(0x1376bcaacb637ab3471767,38,60),(0x98b963528e292dd3439b,40,43),(0xc2365ec9eb35189002b30,40,45),(0x2bc59ef1393202499d79b,41,60),(0x77cfce097c1d5d5bd4b3,43,43),(0x12ab8d051ec2827b7e745b,43,45),(0x955af2227d264d165d8d4,43,52),(0x5af2d8ca5cca7e8a03e46,43,53),(0xa607e1e5bd756aad10bb5,43,54),(0x7a211d7bb6a9b6f447dac,43,55),(0x4a97d32319e309fce8bc1,43,56),(0xded51eb1e634c8486fb07,43,57),(0x11d48fdb5f008543edff16,43,60),(0x3067b2c4df56cff6a255ec,49,59),(0x77a7cb404c4af850c5a16,52,52),(0x17d6fa7213d216b1a382ee,55,56),(0x1c96963d6fbb38c3a8065d,55,58)]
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
theorem conclusion : AffineWireTree.Solves t1625 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1625

namespace W113Vega13.C08.N1626
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1626
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1626.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xa3fae2b57580,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x29546519b80,0x1011010000211,[.raw 2 0x1d77ff5 8 0x12f02012e020604]⟩,⟨2,0x13853277e7a80,0x110010000211,[.raw 2 0x35f7ff5 10 0x13302013c0206020306]⟩,⟨2,0x91e0b7630180,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x24a9cafacd80,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,0x534deed3d80,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x8e819a02f80,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13c020304013102]⟩,⟨2,0x76a63d3aea80,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0xdbdb5e97e80,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x28a95db31580,0x120101011001,[.raw 2 0x37ddd7d 10 0x13802013c0131012d06]⟩,⟨2,0x5a17fec83000,0x1021010100110,[.raw 2 0x1f777d7 10 0x13c0131012d06013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1626.length) := [(0x8f18597da6d00,3,29),(0x2d6ce42423e90,6,29),(0x5fd3b18b6200,11,58),(0x8b1709905b1d0,12,58),(0x1359e08178400,13,52),(0x18d3063602a80,13,56),(0xa7a218c42400,13,58),(0x87490caf9880,14,52),(0xd68396d63f80,16,52),(0x26ecea7cca4c0,17,45),(0x18b03e86fe280,17,52),(0xd37502987240,18,45),(0x438659579e28,18,57),(0x3afa88bf42aea,20,45),(0x1ca800a6b200,20,49),(0x107eaba11b900,21,36),(0x38bc08bd3416,22,45),(0x25c4a5d822598,22,57),(0xa8085893900,23,23),(0x10c368e06a00,23,24),(0xacf50471600,23,25),(0x1b44d0b699354,23,36),(0x430da381a800,24,24),(0xeb7724233930,24,45),(0x15e6490c69900,24,52),(0x106d2357df280,24,56),(0x228997af58780,24,59),(0x6dafb67fbe5c,25,36),(0x121e8e96b180,25,40),(0x2e21d7a1a00,25,43),(0x1497c6a3c3800,25,52),(0x9872601b100,25,60),(0x8e6de80c000,26,52),(0x51c80170e066,27,45),(0x47e2a4871080,28,45),(0x1c4ba031a0454,29,36),(0xaa3602ab2b00,29,44),(0x56dfd5ee29b8,29,49),(0x1ea52cf647004,30,36),(0x314e6dc7f280,30,52),(0x99c68d63180,30,56),(0x1117ffd2e9a2a,31,45),(0x3f98b3b92900,31,52),(0x6ee562592700,32,36),(0x122749d7ab720,33,45),(0xc8f066d0b0b8,33,57),(0x50c64782fc8f6,36,39),(0xa61415c69baa,36,43),(0x6aafd5608d090,36,49),(0x8bc6ff796abe6,36,56),(0x149b438a4e4eb8,36,59),(0x13c80b5c8140,38,45),(0x3d29ee4efb21,42,45),(0x1e89930fc40,43,43),(0xc1dd33ce400,43,44),(0xaccf9c8bed51,43,45),(0x3ecc759fa80,43,54),(0x677c9d38aba4,43,57),(0x6d3f0e573b080,44,56),(0x2111c4eb4a780,44,58),(0x4935917ad2c0,44,59),(0x124ae5ce74340,46,56),(0xb0e34dae18c0,46,58),(0xe568622200780,49,59),(0x15fe8cc8c16d8,50,57),(0x11e7d99f1e9c0,52,52),(0x4614a2b76a2c0,52,55),(0x24f5dfa6a4e48,52,57),(0x1e8f72aff2100,53,53),(0xe9bd915cf880,53,55),(0x28ec52c7aad00,53,57),(0x37c96c339aad8,53,58),(0xa34e7bb02d00,54,54),(0x55e90c38e0780,54,59),(0x57ce56336bd00,54,60),(0xd385b5d36080,55,55),(0x2a55f82f82d00,55,56),(0x1ecaf99182900,55,58),(0x651ee5d46048,56,57),(0x4c870dbad908,57,58),(0xcb71c2e94d14,57,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1626 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1626

namespace W113Vega13.C08.N1627
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1627
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1627.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x24c6d5c33fb2d497be,0x210010000111,[.raw 2 0x3df7fd5 10 0x133020135012d012c06]⟩,⟨2,0x411de79bf9492c08e,0x1011010000211,[.raw 2 0x1d77ff5 8 0x12f02012e020604]⟩,⟨2,0x31c391de88da0522,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0xf258a2543abb0d650,0x200100111100,[.raw 2 0x3fdf55f 10 0x12e0201350131012d06]⟩,⟨2,0x4c08ede1d875973da,0x1200100111100,[.raw 2 0x1fdf55f 10 0x135012e012d06013102]⟩,⟨2,0x47fd6cabe7e891194,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1350131012d06012e02]⟩,⟨2,0x7c37de59989394f8,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x4eabe8026e7010acc,0x1000120111100,[.raw 2 0x1fdf55f 27 0x143a0f370a351e2d012b3224061f101802110210020e3c17013102]⟩,⟨2,0x15ba213553667744e,0x100100121100,[.raw 2 0x37df75f 25 0x12e023c3a372f192d012b3c240221161d02150c0d28065515]⟩,⟨2,0xcc09b241e93ddbd6c,0x120101011001,[.raw 2 0x37ddd7d 10 0x138020136012f012d06]⟩,⟨2,0xcc4b9d945c4b24f2,0x110101021001,[.raw 2 0x35ddf7d 12 0x13802013a0137012f020108]⟩,⟨2,0x386d7bc656cadf31a,0x1101201010001,[.raw 2 0x177ddfd 6 0x13502012702]⟩,⟨2,0x4798fbe7a6cb39af8,0x121101010001,[.raw 2 0x375ddfd 10 0x1380136012f06012d02]⟩,⟨2,0x3c52adc973e28684c,0x2101101010001,[.raw 2 0x375ddfd 6 0x13502012d02]⟩,⟨2,0x4994559f2d5830916,0x1020010101110,[.raw 2 0x1ff7757 10 0x12d0201380136012f06]⟩,⟨2,0x4c149cc841e69d38,0x1021010100110,[.raw 2 0x1f777d7 10 0x136012f012d06013802]⟩,⟨2,0x50a20ba5d87851c44,0x2010010101110,[.raw 2 0x3df7757 6 0x12d02013502]⟩,⟨2,0x107ddbd7cd362c11d6,0x1001010111200,[.raw 2 0x1f7757f 10 0x13a012f012e06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1627.length) := [(0x46543b6945ff8fa2d0,3,13),(0x554f857b359e8f3814,3,29),(0x131695e8a332d9a4928,3,45),(0x162a3ddcbc26aacb98e,3,53),(0x6a3a63edd609510cb8,3,55),(0x8ef17782350be8822,12,43),(0xb161df6ee51beaeb8,13,57),(0x30d3b93ad965f1dd0,14,14),(0x1f0febeeec4cbc66fe,14,50),(0x34c206850adb0123e6,16,45),(0x668a350833ebe9e92,17,52),(0x35e43b38ce04fdd6d4,18,35),(0x173d99eff984cd5b4,18,43),(0x458bc010028cf37af2,18,45),(0x14e8a974ebbdac440e,18,55),(0x34e588f0d8f876a7e,20,57),(0x31cb642c50047a1f84,20,58),(0x137ffb4106ce077e58,21,58),(0x89fbb887ae6407bc4,22,58),(0x4fd6dcfe55a995924,23,57),(0x1dd6b207adb4572cc6,24,45),(0x10d7bc714bb71d99da,24,57),(0x10669adb170ac61fac,25,47),(0x23d64c338e82190020,27,36),(0x6363d26aa027aef88,29,31),(0x1d2841bc3d9e42f30,29,36),(0x1a84d226701d1cb6a8,29,52),(0x13eb66f248fc7c3768,29,58),(0x303d010ae262f36b38,31,36),(0x21b9b10375131a0230,31,45),(0x2d86b8a54415901d46,31,57),(0x43731a153941842c44,31,58),(0xaf6c963ec78499ac4,32,52),(0x1bf10603b5ba8d3110,33,45),(0x14bf6dec3dbbc0e71c,33,57),(0x25acf46311e990f365,36,39),(0xf6ddc66644d37829d,36,43),(0xb879173ab1014c415f,36,47),(0x63b7c24e265a753f21,36,48),(0xcf62b472cf677a8a1a,36,50),(0x7884f5509209ae3812,36,51),(0x6625ceca2e259279,38,52),(0x49a06f6be765858bd2,39,39),(0x3dae2da340767a08ff,39,54),(0x1febd09f2e6bbdc5d,40,52),(0x41fef7e7bad4a36e,40,57),(0x235b4f89d9797bc2,43,43),(0x81ae11571876e5f20,43,45),(0x4600bdd080bbb1c10,43,52),(0x5b13128d69e7e1627,43,54),(0x7a46d8e5bf939790,43,55),(0x3f9e60e3ddd958997,43,56),(0xc9db54d1016abae8a,43,57),(0xc106aa57135b7aceb,43,58),(0x213c6a9f8728c144a1,44,54),(0x75560a0ed276e9c479,45,52),(0x50a4639bd74158c589,46,52),(0x2b75a09c3cab224eab,46,53),(0x14bd4c0e5002c89596,46,55),(0x6170298e1dd5137f0f,46,56),(0x17d1ee1c2338d40fc7,47,47),(0xaa9b01b9111b4c848e,47,57),(0x617ea782cec2e30c06,47,58),(0x3f92c64d85791907,48,50),(0x36c3eb00cb7e418798,49,49),(0x2ee1f431b06bb084f,50,50),(0x513d05f1da97e459b,50,54),(0x28689c37527bfbf009,52,52),(0xd9b74bd3f1434cf686,52,53),(0x10cbc5f24693bab986,52,55),(0x64f16ed32c5d4486ef,53,53),(0x361a249d942d5b66d3,53,57),(0x38d4339eb23c6b3398,56,56),(0x3dfada7b5bb9c6e,58,58)]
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
theorem conclusion : AffineWireTree.Solves t1627 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1627

namespace W113Vega13.C08.N1629
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1629
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1629.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,71957,0x1001010100120,[.raw 2 0x1f777df 25 0x138023239322d012b012864240a200a1f1e1d320c32036415]⟩,⟨2,0x2366b,0x1001010200110,[.raw 2 0x1f77fd7 30 0x13802193932324b2d042b0428642432231420141e0a1d1e1c141201c819]⟩,⟨2,22019,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,28416,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x2d58b,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,30493,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020c04012c02]⟩,⟨2,2653,0x1011011000211,[.raw 2 0x1d75ff5 8 0x12f020604012e02]⟩,⟨2,11997,0x1011010000211,[.raw 2 0x1d77ff5 8 0x12f02012e020604]⟩,⟨2,0x206b1,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,13356,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,19525,0x100101111200,[.raw 2 0x37dd57f 8 0x12e020604012f02]⟩,⟨2,28320,0x110101011201,[.raw 2 0x35ddd7d 26 0x7d3501962f062b01280a216e203c1f0a1101fa0302ac13013802]⟩,⟨2,96991,0x1000120111100,[.raw 2 0x1fdf55f 15 0x1938012b012632243203190b013102]⟩,⟨2,33108,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,73261,0x101001011021,[.raw 2 0x377dd7d 10 0x1390201380224020a06]⟩,⟨2,45631,0x1010110120100,[.raw 2 0x1dd77df 15 0x1938012b01263224320a190b013902]⟩,⟨2,58745,0x110101001112,[.raw 2 0x35ddf57 13 0x1320203041938012b01281907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1629.length) := [(6628,0,0),(12300,0,1),(12412,0,2),(13770,0,3),(14165,0,4),(13724,0,5),(13564,0,6),(12940,0,7),(13340,0,8),(13236,0,9),(13916,0,10),(13450,0,11),(12512,0,12),(7312,1,1),(14352,1,2),(12184,1,3),(11957,1,4),(12682,1,5),(13806,1,6),(13554,1,7),(13766,1,8),(13832,1,9),(12944,1,10),(13194,1,11),(14150,1,12),(7055,2,2),(12521,2,3),(12208,2,4),(13376,2,5),(13385,2,6),(13648,2,7),(13622,2,8),(13758,2,9),(12980,2,10),(12494,2,11),(13824,2,12),(0x156ae1,2,36),(7054,3,3),(14234,3,4),(14061,3,5),(12671,3,6),(13283,3,7),(12926,3,8),(12952,3,9),(13416,3,10),(12830,3,11),(12667,3,12),(0x13b55d,3,29),(0x1ec75f,3,45),(0x394aa,3,57),(7054,4,4),(13714,4,5),(12757,4,6),(13482,4,7),(12879,4,8),(12897,4,9),(13497,4,10),(13563,4,11),(13130,4,12),(0x2ff79f,4,36),(6542,5,5),(12809,5,6),(13128,5,7),(12686,5,8),(12648,5,9),(13154,5,10),(14006,5,11),(13106,5,12),(6654,6,6),(13519,6,7),(13490,6,8),(13442,6,9),(12876,6,10),(13236,6,11),(13943,6,12),(0xda0f1,6,29),(23510,6,40),(0x18b94,6,51),(48139,6,54),(0x76f50,6,55),(6362,7,7),(13187,7,8),(13133,7,9),(13496,7,10),(13364,7,11),(12560,7,12),(6610,8,8),(13278,8,9),(13104,8,10),(13718,8,11),(13568,8,12),(6608,9,9),(13098,9,10),(13720,9,11),(13498,9,12),(6478,10,10),(13312,10,11),(13584,10,12),(5953,11,11),(13010,11,12),(6311,12,12),(31207,12,40),(4041,12,43),(0xd2428,12,45),(0x160fc9,12,53),(0x1f1107,12,56),(0x368014,12,57),(16992,13,43),(0x1c60f,13,47),(40677,13,51),(0xb0cb6,14,45),(0x22e08,15,36),(0x1deeb,15,45),(726,16,43),(2865,21,40),(30063,21,54),(40790,21,56),(0x46c06,22,36),(253,22,38),(10866,23,40),(42115,23,45),(0x18d29,24,29),(0xd5dc7,24,45),(43220,25,47),(0x457c5,25,56),(0x25d09,27,36),(1731,29,43),(0x406b6,29,56),(51279,31,49),(0xaf0c8,32,36),(46600,33,36),(0x41f61,35,45),(0xff112,35,54),(90314,36,42),(40402,36,43),(0x352ce8,36,47),(0x137639,36,51),(63152,36,55),(1287,38,40),(170,38,43),(8571,38,49),(53045,38,50),(263,40,40),(1578,40,43),(6722,40,45),(51222,40,47),(15361,40,56),(6204,43,45),(19904,43,49),(1093,43,51),(0x51209,45,45),(0xedcfe,45,48),(0x5e1b7,45,51),(0x1c26cf,47,49),(0x15e589,47,56),(0x102fe5,49,49),(69928,50,54),(0x37b24,51,57),(0x61bb4,53,57),(0x3bd0d,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(63464,![1,-2,0,-2,-2,4,2,-2,-1,-1,0,1,1]),(381,![10,-2,16,12,-6,-25,-5,1,-15,-15,-8,40,14]),(35033,![1,-3,1,-2,-2,-1,1,4,0,0,3,0,-3]),(345,![34,-12,-26,-7,-6,2,-19,31,6,6,-22,-14,40]),(816,![12,-40,-17,39,33,22,-22,-2,-18,-18,7,1,-23])]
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
theorem conclusion : AffineWireTree.Solves t1629 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1629

namespace W113Vega13.C08.N1632
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1632
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1632.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x9beda998b81862fca2357c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,0xe4ca9d7596fdf4cf1f0786,0x1001010100120,[.raw 2 0x1f777df 32 0x1380201963b643101962d062b012803f42432200a1f0a1e781d03f40303a917]⟩,⟨2,0x15efcba160023aa7b9940,0x1001010200110,[.raw 2 0x1f77fd7 25 0x13802193b1932192d022b0228642432230a200a1e1e1c7d15]⟩,⟨2,0x126e9b1d15c5cce41c1f310,0x1001010100210,[.raw 2 0x1f777f7 26 0x138027d3501962f062b01280a216e203c1f0a1101fa0302ac13]⟩,⟨2,0x1b23a273792bcf8c4ef893c,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x107e8eb7f3692b5b84e5adc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x307368a66cd42c7979646,0x110101011021,[.raw 2 0x35ddd7d 32 0x1963b643101962d062b012803f42432200a1f0a1e781d03f40303a917013802]⟩,⟨2,0x39f919c3f33e3f622c45d2,0x110101011201,[.raw 2 0x35ddd7d 26 0x7d3501962f062b01280a216e203c1f0a1101fa0302ac13013802]⟩,⟨2,0x8f96d8fa3bdef2b15ee774,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x2c5f1b36e94080f5d366e8,0x110010000121,[.raw 2 0x35f7fdd 6 0x13302013402]⟩,⟨2,0x1023051577512d6a8788042,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x1f2ad1c9723aee7e9f421be,0x1000120111100,[.raw 2 0x1fdf55f 15 0x1938012b012632243203190b013102]⟩,⟨2,0xab07cb39f198ce8cd72790,0x100101111200,[.raw 2 0x37dd57f 8 0x12e020604012f02]⟩,⟨2,0xaccad1902465afa100cd0a,0x2010110100100,[.raw 2 0x3dd77df 6 0x13902013b02]⟩,⟨2,0x5b5b03cb4f5fc660384db0,0x110101000112,[.raw 2 0x35ddfd7 13 0x132021938012b012832031909]⟩,⟨2,0x80016e85161cd86372b1b6,0x110101001112,[.raw 2 0x35ddf57 13 0x1320203041938012b01281907]⟩,⟨2,0xace159b77305a329ac21ca,0x1201001011011,[.raw 2 0x1f7dd75 10 0x13b0201390133012c06]⟩,⟨2,0x4f6a813689a09908f5276e,0x2101001011011,[.raw 2 0x377dd75 6 0x13b02013902]⟩,⟨2,0x991790ec3a0531b27f6664,0x101001210011,[.raw 2 0x377ddf5 29 0xa3b14380a320a31142c012b0a242823021e041d021323170139020304]⟩,⟨2,0x6149ee85cfd1246600a,0x1001010110002,[.raw 2 0x1f775ff 13 0x1938012b012819070132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1632.length) := [(0x212e794fec795ea99934a10,3,40),(0xbe8c8bd6a8ea0653a3878,13,43),(0xf4b9997da0bd06e61481e0,13,58),(0x3c3d84ad6d09de72c749e04,14,45),(0x3e538c60d711935fe9c56cc,14,49),(0x6205f80c2f5f8511543b34,14,59),(0x2b851b9a923b70b6ded8b64,15,45),(0x4f8f470f4ea4cff1fc3f52,15,59),(0x143b0cfdab262065aa105ee,16,46),(0x8fb1ffcdd78e99a84812ac,16,51),(0x1fcdfc99652d2714e1b8b40,16,58),(0xb7c93af1087f86265735dc,16,59),(0x79d4e5ba9966d750fb40c28,17,36),(0x26da1f0a553fc8436407a60,17,59),(0x26ea5f68b986db5c004,18,38),(0x28fd07a1be62c38d7adc648,18,54),(0x5c95b774ee57e6ffcb66500,18,56),(0xf9a0246589b2b329512484,20,20),(0x2c1bf93ab394b89c687fcc,20,24),(0x11aa6e703ec2d49afa73ae,20,52),(0x2cd03da0a84ed4d610108f0,20,57),(0x1096f2e1f0ebe6c84ae5a5e,21,49),(0x2e57a993ea3d2bde8a0684,22,36),(0x16de116b127a8218f37f58,22,52),(0x2b53ffdb6b090041953d9a,22,56),(0x75df7fa4845ddd1071f6bc,23,29),(0x2c9662c2bb6eb97b6863128,23,54),(0x175d1cf4ac4ee0f6f6d2fe2,23,57),(0x121c2915d5d776ce37cee00,24,29),(0x5675d9500bb3c42ac889a5a,24,45),(0x9f1ef519b75136cf21d1e,25,40),(0x2949088ac0a960233dacec4,25,56),(0xac2ef2f0b2e08bab809b28,26,45),(0x6688963920ff408f91bc38c,27,36),(0x94b74ee9312b3013fdf628,27,57),(0x480e759383f1a898921ff74,28,36),(0x75d3e859ee69e632917998,28,54),(0x1b1e3c251f1a011a87a4080,29,58),(0x87b61e33753508a2c916f4,30,57),(0x2f3e67cc3a4565331ec75d8,31,45),(0xfbcca85be7674cd4506b98,31,51),(0x8f6840bd10cc7c45975ed4,32,32),(0x14fa3e03153674dc48a7c1c,32,36),(0x14d431f06314308fcf442b6,32,44),(0x18a5ec8fce90d714ae0ec3e,32,54),(0xa757fd5f1c666ef45f5c3f4,33,36),(0xddb971b7661a054a71bad4,36,38),(0x3514e66fd6adde7f2e6f4e,36,42),(0x1f0236ee25bccb261932f54,36,43),(0x3e6f9570e09dd9681ab159c,36,46),(0x17046266f31d794a6c0274,38,57),(0x1d17c78b343270490e225,40,40),(0x10ba57b4f9e4dce3aa4fcd,40,43),(0xc90e5488efcb2250b3e83,40,45),(0x1ca34cd0c0833856eacae,40,49),(0x367d8321ee94d605843e71,40,56),(0x676bc1fa66dfecb8844b0,40,58),(0xe996d85a9f50df447eaaa,42,54),(0x12b715148af3c27fa268fa,42,56),(0x1d42a6e47407c7a4a7703,43,43),(0x13f163dca5629dd2ebcb44,43,44),(0xb425dcbac03c03866d5964,43,45),(0xd4783255f548c542369a5,43,49),(0x2fa2bf37924bdf34224ffb,43,54),(0x4cbda88fcf98a382cec41e,43,56),(0x235c2dbe58f141ec5880fc,43,59),(0x4d905bda6b391b630edcf6,46,46),(0x77a81744995bae987211240,49,49),(0x111be6a38584d0561a9be72,49,58),(0x1a2814f80afb6fd8ef41a9,51,51),(0x5aac3196286a4f6e430648e,53,59),(0x7ddd6aa848c2bc247eee268,59,59)]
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
theorem conclusion : AffineWireTree.Solves t1632 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1632

namespace W113Vega13.C08.N1633
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1633
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1633.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x322cfc8621ef0a74940360,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0xa8acdca4c2f3988e7b1ec,0x1101001210011,[.raw 2 0x177ddf5 12 0x1350223020106013b020304]⟩,⟨2,0xe636115ab0d6470c8f080,0x100100110200,[.raw 2 0x37df5ff 10 0x13702013a012f012c06]⟩,⟨2,0x2033526a6815348ee33546,0x10110200100,[.raw 2 0x3dd7fdf 12 0x13b02013502230203020108]⟩,⟨2,0x4a590c135a5c90348ba5e,0x10210100100,[.raw 2 0x3df77df 10 0x13b0201350203020106]⟩,⟨2,0xf99b802a7108119aab49a,0x10210101100,[.raw 2 0x3df775f 10 0x13b0203040135020104]⟩,⟨2,0x22dcd2ff1e35829ff382c4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x9846948b0875e28a69f3e,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020c04012c02]⟩,⟨2,0x74d51df70974848cfa5f8,0x1001010200110,[.raw 2 0x1f77fd7 30 0x138021932643101962d072b022801c8243220141e0a1d321c3c1202ac17]⟩,⟨2,0x2653f4a5b8a9b994a68500,0x1001010100210,[.raw 2 0x1f777f7 26 0x138027d3501962f062b01280a216e203c1f0a1101fa0302ac13]⟩,⟨2,0x1d909e346fb1b53128b800,0x200100110100,[.raw 2 0x3fdf5df 10 0x137020131020c020306]⟩,⟨2,0x1302a86540c8bbda9c8372,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x98d732a6a2bad0b898186,0x111021000011,[.raw 2 0x357dff5 15 0x131021938012b012632243203190b]⟩,⟨2,0xb072ef2bba35f3a316416,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,0x7ddaa39225aeead33b404,0x100101111200,[.raw 2 0x37dd57f 8 0x12e020604012f02]⟩,⟨2,0x1c3b965ca8be5312176da,0x110010000121,[.raw 2 0x35f7fdd 6 0x13302013402]⟩,⟨2,0x225a3959e84d7320bacbc8,0x1000120111100,[.raw 2 0x1fdf55f 15 0x1938012b012632243203190b013102]⟩,⟨2,0x2c415fdca7d76ea7902ba,0x110101010201,[.raw 2 0x35dddfd 13 0x1932012b012619070138020304]⟩,⟨2,0xa87cb8772443a930b3b32,0x110101011201,[.raw 2 0x35ddd7d 26 0x7d3501962f062b01280a216e203c1f0a1101fa0302ac13013802]⟩,⟨2,0x8d7c0980831629a0e83e,0x110101210001,[.raw 2 0x35dddfd 35 0x323b19391936019632062b0429072801c82402de233220281d141202f7190138020304]⟩,⟨2,0x5931645dd280f0fc65b98,0x102101110000,[.raw 2 0x37dd5ff 8 0x13602012f020304]⟩,⟨2,0x3566bcf7b46e9cf6a90ea,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02012f02]⟩,⟨2,0xf18479b319728be76532c,0x1101201010011,[.raw 2 0x177ddf5 10 0x135020104013b020304]⟩,⟨2,0x269bf6b7eeb535f781a1e,0x110101000112,[.raw 2 0x35ddfd7 13 0x132021938012b012832031909]⟩,⟨2,0x79aef34faaf37b7cef1da,0x110101001112,[.raw 2 0x35ddf57 13 0x1320203041938012b01281907]⟩,⟨2,0x1199376d7361fc899ba690,0x1000120100110,[.raw 2 0x1fdf7d7 15 0x1380224041931012b012632031909]⟩,⟨2,0xd6d1d7140fa466550ffba,0x1000120101110,[.raw 2 0x1fdf757 15 0x13802240203061931012b01261907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1633.length) := [(0x1d34f9975721ee86bc590a,3,40),(0x80e48a7e56997d6334c76,3,42),(0x2059bc9aa78f2a5b11bc4,13,43),(0x62689e8ff4b2f8efdf02b2,13,51),(0x8b3a9c125451def2e9d86,13,58),(0x6be87ef017079fcdcb446e,14,45),(0x6b23bc37faf56d7c6af542,14,58),(0x175eee60a24b35c6d57704,15,45),(0x11318ff4c5eb22952ec40a,15,53),(0x1bdb921658e276847585c,16,16),(0x2291dbf4a85e9449e3d488,16,36),(0x166daaca1cdb971476826,16,43),(0x30953575240f61fab9727e,16,46),(0x34ef8448a1f2c47f6bcf64,16,58),(0xcca623b1d979b4f7be2588,17,36),(0x2d783e6ae3e08d5ee0dfe,17,52),(0x5424a2c88e019b4b7f13e,17,53),(0x637aa4b00e0a35f65b759e,18,44),(0x15d7da001bbe0f56fc71d0,18,52),(0x7dea304035828e34f622c,18,54),(0x4f2f0d7e49c8f37be15ec0,18,56),(0x82d434fcdb8f4f4b745318,19,53),(0x125f40c60f76c3ff6cc3c2,19,56),(0x4d097dc2eddf6ed38c9cda,20,52),(0x2f2b7931afe0e9c09584b4,20,56),(0x1d32e4197f579352a96122,20,57),(0x8b56c3d38f4d22cf9e11bc,22,36),(0x5bb436d31cffcf947b67a,22,56),(0x24973b4fbb3badf656f2b6,23,54),(0x1694753a2c8566cfef23dc,23,56),(0x185ff11e744285454cccb0,24,29),(0xc0d7fbe9402452560e2190,24,45),(0x3402b6e0eab8454afa28f4,25,35),(0x349c5c01de86cd0afaf58,25,43),(0x36867c0f7a9cb1277d49d8,28,36),(0x44724b4727c9860d9b398,29,29),(0x1de4c17cad521646525df4,29,53),(0x503d3dd76792644ddd0736,29,58),(0x74e51ffa2dacc518376a0,31,32),(0x8796dba03850b458997f34,31,45),(0x2c19d7f38595dd4477dc8a,31,49),(0xc2b9598f0fd234aeedb3c,32,32),(0xde8b82a5ebbdb6f7732ec8,32,36),(0x358066255847b6d6e814e4,32,44),(0x3d5b5e9dd2cf649d5edae2,32,54),(0x13a0a1e3cefd44f702e8b18,33,36),(0x261635c3edd9f43d7048cc,36,43),(0xae72f33d4b88cc7936c,38,40),(0xcc200a36a1803c1ff899e,38,45),(0x7770db52ca69c8f9208ac,38,49),(0x47255aa170e55f2fafcb,38,57),(0x3fe63d2a46290de595ac,38,58),(0xc54ef7f4fd1c6abd1f0,40,40),(0x17e05d5a1a464ad18391a,40,43),(0x8a8163e788e6d2c0e0ce0,40,58),(0x96c9aaf90bd17d1ffb238,40,59),(0x22e18441daca6081346d3,41,56),(0x15336e814e407f41d3423,42,45),(0x3e9d8818b2af17faa21a,43,43),(0x10fe9371dd73d4db076451,43,44),(0x1f0a8fa5839e6804a5f248,43,45),(0x9ce88dfe6578ae5c911388,49,49),(0x28c910556dff16e177a30f,49,58),(0x18fe10ea9337803ef6e7fb7,59,59)]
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
theorem conclusion : AffineWireTree.Solves t1633 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1633

namespace W113Vega13.C08.N1634
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1634
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1634.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x924010b,0x210010000111,[.raw 2 0x3df7fd5 10 0x133020135012d012c06]⟩,⟨2,0x23aa924,0x210010001111,[.raw 2 0x3df7f55 12 0x13302030401360135012d06]⟩,⟨2,0x319ac4,0x1201101111000,[.raw 2 0x1f5d57f 10 0x135012d012c06013302]⟩,⟨2,0x9e0aae4,0x1000120111100,[.raw 2 0x1fdf55f 15 0x1938012b012632243203190b013102]⟩,⟨2,0x3507633,0x1200100110100,[.raw 2 0x1fdf5df 12 0x1370135012d060131020304]⟩,⟨2,0x57c0881,0x1001010100210,[.raw 2 0x1f777f7 26 0x138027d3501962f062b01260a216e203c1f0a1201fa0302ac13]⟩,⟨2,0x74d1324,0x1001010200110,[.raw 2 0x1f77fd7 30 0x138021932643101962d072b022801c8243220141e0a1d321c3c1202ac17]⟩,⟨2,0x17d567,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x24e4561,0x100101111200,[.raw 2 0x37dd57f 8 0x12e020604012f02]⟩,⟨2,0x72c96c7,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1350131012d06012e02]⟩,⟨2,0x47eef29,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x70629b,0x10210101110,[.raw 2 0x3df7757 6 0x12702013502]⟩,⟨2,0x120461d,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020135022304]⟩,⟨2,0x31e2c0,0x110101000112,[.raw 2 0x35ddfd7 13 0x132021938012b012832031909]⟩,⟨2,0x63c1c20,0x110101001112,[.raw 2 0x35ddf57 13 0x1320203041938012b01281907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1634.length) := [(0x110aad,0,0),(0x22122d,0,1),(0x22138a,0,2),(0x2212de,0,3),(0x22106e,0,4),(0x220f38,0,5),(0x2210ad,0,6),(0x2213d0,0,7),(0x2212d7,0,8),(0x221262,0,9),(0x2211ed,0,10),(0x221642,0,11),(0x221357,0,12),(0x11073b,1,1),(0x220f6b,1,2),(0x2214d1,1,3),(0x2210d3,1,4),(0x22142f,1,5),(0x2212c6,1,6),(0x221453,1,7),(0x2214c6,1,8),(0x221401,1,9),(0x221410,1,10),(0x221459,1,11),(0x22148c,1,12),(0x1109ea,2,2),(0x22146c,2,3),(0x220d8e,2,4),(0x220f08,2,5),(0x220ec3,2,6),(0x2213a2,2,7),(0x221577,2,8),(0x2214ca,2,9),(0x2213e5,2,10),(0x22190e,2,11),(0x2214d1,2,12),(0x5ffb0027,2,36),(0x1108d1,3,3),(0x22128e,3,4),(0x221187,3,5),(0x2211a2,3,6),(0x22119c,3,7),(0x221196,3,8),(0x2211b0,3,9),(0xd69e02e9,3,10),(0x2211ae,3,11),(0x221199,3,12),(0x9649be5,3,15),(0x2fe77fc,3,28),(0x63db222,3,29),(0x27d15eff,3,32),(0x403ee101,3,33),(0x6da2907c,3,37),(0x651c84,3,38),(0x2c107e4,3,40),(0xf74a5bff,3,53),(0x110bb2,4,4),(0x2217c0,4,5),(0x2216cd,4,6),(0x22104c,4,7),(0x2211eb,4,8),(0x2212a0,4,9),(0x2213e5,4,10),(0x220f3c,4,11),(0x2211b5,4,12),(0x465b770,4,45),(0x110c2c,5,5),(0x2216f7,5,6),(0x221168,5,7),(0x2210f0,5,8),(0x2211c9,5,9),(0x221201,5,10),(0x220b5e,5,11),(0x2210f3,5,12),(0x110b7c,6,6),(0x221343,6,7),(0x2210ca,6,8),(0x2211af,6,9),(0x221360,6,10),(0x220c13,6,11),(0x2210c2,6,12),(0x168be246,6,49),(0x534d1f7e,6,58),(0x110a75,7,7),(0x2211e4,7,8),(0x221211,7,9),(0x2210a5,7,10),(0x2211e0,7,11),(0x22121d,7,12),(0x11090f,8,8),(0x221219,8,9),(0x2210b0,8,10),(0x221221,8,11),(0x2211cb,8,12),(0x110910,9,9),(0x2210eb,9,10),(0x221188,9,11),(0x2211c4,9,12),(0x110a01,10,10),(0x2211bd,10,11),(0x22118c,10,12),(0x110b25,11,11),(0x221203,11,12),(0x1108c1,12,12),(0x600e5bc,12,43),(0xa2e3711,12,49),(0x48329953,12,53),(0x137a7a9bf,12,56),(0xf6d1286,12,58),(0xb9c7473,13,45),(0x108fe54c,14,45),(0x1a70441,14,49),(0xaaa7ed2,15,45),(0xcb92e2f,17,58),(0x23c962,22,38),(0x37b6644f,24,45),(0xd808288,25,53),(0x9864098,25,57),(0xd24dc6e,26,45),(0x785ec62,27,45),(0x15725f8d,29,36),(0x1645e08,29,38),(0x22a7fc60,29,56),(0x392276ac,32,36),(0x50dd297,32,58),(0x2fa8e778,33,36),(0x2efdd6ee,35,53),(0x2bcd072c,35,57),(0x373b2d0,36,38),(0x4d8f263,36,43),(0xebd9da5a,36,47),(0x624d0674,36,50),(0x9e2ec9d,36,51),(0x31d17232,36,55),(0x33f31830,36,57),(0x3fd707,38,47),(0x25c9f19,38,50),(0x114262,38,52),(0x9823e,40,40),(0x19d650,40,43),(0x3e2d56,40,45),(0x16fd92c,40,57),(0x32fc053,43,49),(0x4b716a,43,52),(0x41c8c15,43,58),(0x2cc33474,44,57),(0xbc6de66,45,47),(0x2c188df4,45,51),(0x4abfb3bf,47,49),(0x3534a1d1,49,49),(0x33dc086a,49,56),(0x166bc13,51,52),(0x3cae01a,52,58),(0x27db6a6f,53,53),(0x10a4a887,53,58),(0xb83d459,54,57),(0x1c50bc5,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x30eef,![19,-22,-24,0,-3,20,3,26,5,6,-4,-40,-9]),(0x127572,![0,8,-5,0,40,9,6,-22,-16,-15,-7,-21,18]),(0x100d8f,![23,0,-23,0,20,-15,-29,40,1,2,-9,-26,-1]),(42490,![18,13,33,0,-22,-40,-40,-5,5,-1,-12,35,6]),(0xc6ed8,![23,7,-14,0,19,-21,13,-7,-30,-30,40,17,7]),(0x5493d9f,![1,-4,-1,0,0,3,2,0,-2,-2,1,1,0]),(0x3176f,![21,-7,-13,0,-18,-5,0,40,5,5,-9,-9,-1]),(0x62b7a,![2,-9,30,0,-32,-29,-7,1,3,3,17,40,-2]),(0x25a22e2,![3,4,-2,0,1,-3,4,0,-2,-2,3,0,2])]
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
theorem conclusion : AffineWireTree.Solves t1634 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1634

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve1634 : AffineWireTree.Solves t1634 goal := N1634.conclusion
theorem solve1633 : AffineWireTree.Solves t1633 goal := N1633.conclusion
theorem solve1632 : AffineWireTree.Solves t1632 goal := N1632.conclusion
theorem solve1631 : AffineWireTree.Solves t1631 goal := AffineWireTree.combine t1631 l1631 goal solve1632 solve1633
theorem solve1630 : AffineWireTree.Solves t1630 goal := AffineWireTree.combine t1630 l1630 goal solve1631 solve1634
theorem solve1629 : AffineWireTree.Solves t1629 goal := N1629.conclusion
theorem solve1628 : AffineWireTree.Solves t1628 goal := AffineWireTree.combine t1628 l1628 goal solve1629 solve1630
theorem solve1627 : AffineWireTree.Solves t1627 goal := N1627.conclusion
theorem solve1626 : AffineWireTree.Solves t1626 goal := N1626.conclusion
theorem solve1625 : AffineWireTree.Solves t1625 goal := N1625.conclusion
theorem solve1624 : AffineWireTree.Solves t1624 goal := AffineWireTree.combine t1624 l1624 goal solve1625 solve1626
theorem solve1623 : AffineWireTree.Solves t1623 goal := N1623.conclusion
theorem solve1622 : AffineWireTree.Solves t1622 goal := AffineWireTree.combine t1622 l1622 goal solve1623 solve1624
theorem solve1621 : AffineWireTree.Solves t1621 goal := AffineWireTree.combine t1621 l1621 goal solve1622 solve1627
theorem solve1620 : AffineWireTree.Solves t1620 goal := N1620.conclusion
theorem solve1619 : AffineWireTree.Solves t1619 goal := N1619.conclusion
theorem solve1618 : AffineWireTree.Solves t1618 goal := N1618.conclusion
theorem solve1617 : AffineWireTree.Solves t1617 goal := AffineWireTree.combine t1617 l1617 goal solve1618 solve1619
theorem solve1616 : AffineWireTree.Solves t1616 goal := N1616.conclusion
theorem solve1615 : AffineWireTree.Solves t1615 goal := AffineWireTree.combine t1615 l1615 goal solve1616 solve1617
theorem solve1614 : AffineWireTree.Solves t1614 goal := N1614.conclusion
theorem solve1613 : AffineWireTree.Solves t1613 goal := AffineWireTree.combine t1613 l1613 goal solve1614 solve1615
theorem solve1612 : AffineWireTree.Solves t1612 goal := N1612.conclusion
theorem solve1611 : AffineWireTree.Solves t1611 goal := AffineWireTree.combine t1611 l1611 goal solve1612 solve1613
theorem solve1610 : AffineWireTree.Solves t1610 goal := AffineWireTree.combine t1610 l1610 goal solve1611 solve1620
theorem solve1609 : AffineWireTree.Solves t1609 goal := AffineWireTree.combine t1609 l1609 goal solve1610 solve1621
theorem solve1608 : AffineWireTree.Solves t1608 goal := AffineWireTree.combine t1608 l1608 goal solve1609 solve1628
theorem solve1607 : AffineWireTree.Solves t1607 goal := N1607.conclusion
theorem solve1606 : AffineWireTree.Solves t1606 goal := N1606.conclusion
theorem solve1605 : AffineWireTree.Solves t1605 goal := AffineWireTree.combine t1605 l1605 goal solve1606 solve1607
theorem solve1604 : AffineWireTree.Solves t1604 goal := N1604.conclusion
theorem solve1603 : AffineWireTree.Solves t1603 goal := AffineWireTree.combine t1603 l1603 goal solve1604 solve1605
theorem solve1602 : AffineWireTree.Solves t1602 goal := N1602.conclusion
theorem solve1601 : AffineWireTree.Solves t1601 goal := AffineWireTree.combine t1601 l1601 goal solve1602 solve1603
theorem solve1600 : AffineWireTree.Solves t1600 goal := N1600.conclusion
theorem solve1599 : AffineWireTree.Solves t1599 goal := AffineWireTree.combine t1599 l1599 goal solve1600 solve1601
theorem solve1598 : AffineWireTree.Solves t1598 goal := N1598.conclusion
theorem solve1597 : AffineWireTree.Solves t1597 goal := N1597.conclusion
theorem solve1596 : AffineWireTree.Solves t1596 goal := N1596.conclusion
theorem solve1595 : AffineWireTree.Solves t1595 goal := AffineWireTree.combine t1595 l1595 goal solve1596 solve1597
theorem solve1594 : AffineWireTree.Solves t1594 goal := AffineWireTree.combine t1594 l1594 goal solve1595 solve1598
theorem solve1593 : AffineWireTree.Solves t1593 goal := AffineWireTree.combine t1593 l1593 goal solve1594 solve1599
theorem solve1592 : AffineWireTree.Solves t1592 goal := AffineWireTree.combine t1592 l1592 goal solve1593 solve1608
theorem solve1591 : AffineWireTree.Solves t1591 goal := N1591.conclusion
theorem solve1590 : AffineWireTree.Solves t1590 goal := N1590.conclusion
theorem solve1589 : AffineWireTree.Solves t1589 goal := AffineWireTree.combine t1589 l1589 goal solve1590 solve1591
theorem solve1588 : AffineWireTree.Solves t1588 goal := N1588.conclusion
theorem solve1587 : AffineWireTree.Solves t1587 goal := AffineWireTree.combine t1587 l1587 goal solve1588 solve1589
theorem solve1586 : AffineWireTree.Solves t1586 goal := N1586.conclusion
theorem solve1585 : AffineWireTree.Solves t1585 goal := N1585.conclusion
theorem solve1584 : AffineWireTree.Solves t1584 goal := N1584.conclusion
theorem solve1583 : AffineWireTree.Solves t1583 goal := N1583.conclusion
theorem solve1582 : AffineWireTree.Solves t1582 goal := AffineWireTree.combine t1582 l1582 goal solve1583 solve1584
theorem solve1581 : AffineWireTree.Solves t1581 goal := N1581.conclusion
theorem solve1580 : AffineWireTree.Solves t1580 goal := N1580.conclusion
theorem solve1579 : AffineWireTree.Solves t1579 goal := AffineWireTree.combine t1579 l1579 goal solve1580 solve1581
theorem solve1578 : AffineWireTree.Solves t1578 goal := N1578.conclusion
theorem solve1577 : AffineWireTree.Solves t1577 goal := AffineWireTree.combine t1577 l1577 goal solve1578 solve1579
theorem solve1576 : AffineWireTree.Solves t1576 goal := N1576.conclusion
theorem solve1575 : AffineWireTree.Solves t1575 goal := AffineWireTree.combine t1575 l1575 goal solve1576 solve1577
theorem solve1574 : AffineWireTree.Solves t1574 goal := AffineWireTree.combine t1574 l1574 goal solve1575 solve1582
theorem solve1573 : AffineWireTree.Solves t1573 goal := AffineWireTree.combine t1573 l1573 goal solve1574 solve1585
theorem solve1572 : AffineWireTree.Solves t1572 goal := AffineWireTree.combine t1572 l1572 goal solve1573 solve1586
theorem solve1571 : AffineWireTree.Solves t1571 goal := AffineWireTree.combine t1571 l1571 goal solve1572 solve1587
theorem solve1570 : AffineWireTree.Solves t1570 goal := N1570.conclusion
theorem solve1569 : AffineWireTree.Solves t1569 goal := N1569.conclusion
theorem solve1568 : AffineWireTree.Solves t1568 goal := AffineWireTree.combine t1568 l1568 goal solve1569 solve1570
theorem solve1567 : AffineWireTree.Solves t1567 goal := AffineWireTree.combine t1567 l1567 goal solve1568 solve1571
theorem solve1566 : AffineWireTree.Solves t1566 goal := AffineWireTree.combine t1566 l1566 goal solve1567 solve1592
theorem solve1565 : AffineWireTree.Solves t1565 goal := N1565.conclusion
theorem solve1564 : AffineWireTree.Solves t1564 goal := N1564.conclusion
theorem solve1563 : AffineWireTree.Solves t1563 goal := N1563.conclusion
theorem solve1562 : AffineWireTree.Solves t1562 goal := N1562.conclusion
theorem solve1561 : AffineWireTree.Solves t1561 goal := AffineWireTree.combine t1561 l1561 goal solve1562 solve1563
theorem solve1560 : AffineWireTree.Solves t1560 goal := AffineWireTree.combine t1560 l1560 goal solve1561 solve1564
theorem solve1559 : AffineWireTree.Solves t1559 goal := AffineWireTree.combine t1559 l1559 goal solve1560 solve1565
theorem solve1558 : AffineWireTree.Solves t1558 goal := N1558.conclusion
theorem solve1557 : AffineWireTree.Solves t1557 goal := AffineWireTree.combine t1557 l1557 goal solve1558 solve1559
theorem solve1556 : AffineWireTree.Solves t1556 goal := N1556.conclusion
theorem solve1555 : AffineWireTree.Solves t1555 goal := N1555.conclusion
theorem solve1554 : AffineWireTree.Solves t1554 goal := AffineWireTree.combine t1554 l1554 goal solve1555 solve1556
theorem solve1553 : AffineWireTree.Solves t1553 goal := N1553.conclusion
theorem solve1552 : AffineWireTree.Solves t1552 goal := N1552.conclusion
theorem solve1551 : AffineWireTree.Solves t1551 goal := AffineWireTree.combine t1551 l1551 goal solve1552 solve1553
theorem solve1550 : AffineWireTree.Solves t1550 goal := N1550.conclusion
theorem solve1549 : AffineWireTree.Solves t1549 goal := AffineWireTree.combine t1549 l1549 goal solve1550 solve1551
theorem solve1548 : AffineWireTree.Solves t1548 goal := AffineWireTree.combine t1548 l1548 goal solve1549 solve1554
theorem solve1547 : AffineWireTree.Solves t1547 goal := N1547.conclusion
theorem solve1546 : AffineWireTree.Solves t1546 goal := N1546.conclusion
theorem solve1545 : AffineWireTree.Solves t1545 goal := AffineWireTree.combine t1545 l1545 goal solve1546 solve1547
theorem solve1544 : AffineWireTree.Solves t1544 goal := AffineWireTree.combine t1544 l1544 goal solve1545 solve1548
theorem solve1543 : AffineWireTree.Solves t1543 goal := AffineWireTree.combine t1543 l1543 goal solve1544 solve1557
theorem solve1542 : AffineWireTree.Solves t1542 goal := AffineWireTree.combine t1542 l1542 goal solve1543 solve1566
end W113Vega13.C08

namespace W113Vega13.PhysicalCase
open scoped BigOperators
open AffineClosure QuadraticCertificate CanonicalCaseTable C08 FlatVega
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro w cut hpos hneg h1 h2 low0 low3 low4 hn hmass hp h10 h30 h43 hP hD hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hD
  have hw : Admissible w := ⟨hn, hmass, hp, h10, h30, h43, hP, hQ', hI⟩
  have fixed : chosen w = OuterForms.bits 8 := by
    funext j
    fin_cases j
    · change decide (11 / 50 ≤ pairMass w 0) = false
      rw [pair0]
      exact decide_eq_false (not_le.mpr low0)
    · change decide (11 / 50 ≤ pairMass w 1) = true
      rw [pair1]
      exact decide_eq_true h1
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
    have v0 : Valid t0 x := CanonicalCaseTable.valid 8 true w hw hc
    have e0 : evalLinear l0 x = signedMass w 5255 := eval_mask w 5255 l0 (by decide +kernel)
    have v1212 : Valid t1212 x := by
      refine push_valid 38 t0 ⟨negLinear l0, true⟩ x v0 ?_
      change 0 < evalLinear (negLinear l0) x
      rw [evalLinear_neg, e0]
      exact neg_pos.mpr (hneg 5255 (by decide))
    have e1212 : evalLinear l1212 x = signedMass w 5294 := eval_mask w 5294 l1212 (by decide +kernel)
    have v1213 : Valid t1213 x := by
      refine push_valid 38 t1212 ⟨l1212, false⟩ x v1212 ?_
      change 0 ≤ evalLinear l1212 x
      rw [e1212]
      exact hpos 5294 (by decide)
    have e1213 : evalLinear l1213 x = signedMass w 2364 := eval_mask w 2364 l1213 (by decide +kernel)
    have v1214 : Valid t1214 x := by
      refine push_valid 38 t1213 ⟨l1213, false⟩ x v1213 ?_
      change 0 ≤ evalLinear l1213 x
      rw [e1213]
      exact hpos 2364 (by decide)
    have e1214 : evalLinear l1214 x = signedMass w 5767 := eval_mask w 5767 l1214 (by decide +kernel)
    have v1215 : Valid t1215 x := by
      refine push_valid 38 t1214 ⟨l1214, false⟩ x v1214 ?_
      change 0 ≤ evalLinear l1214 x
      rw [e1214]
      exact hpos 5767 (by decide)
    have e1215 : evalLinear l1215 x = signedMass w 3271 := eval_mask w 3271 l1215 (by decide +kernel)
    have v1216 : Valid t1216 x := by
      refine push_valid 38 t1215 ⟨l1215, false⟩ x v1215 ?_
      change 0 ≤ evalLinear l1215 x
      rw [e1215]
      exact hpos 3271 (by decide)
    have e1216 : evalLinear l1216 x = signedMass w 4412 := eval_mask w 4412 l1216 (by decide +kernel)
    have v1472 : Valid t1472 x := by
      refine push_valid 38 t1216 ⟨negLinear l1216, true⟩ x v1216 ?_
      change 0 < evalLinear (negLinear l1216) x
      rw [evalLinear_neg, e1216]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e1472 : evalLinear l1472 x = signedMass w 3399 := eval_mask w 3399 l1472 (by decide +kernel)
    have v1473 : Valid t1473 x := by
      refine push_valid 38 t1472 ⟨l1472, false⟩ x v1472 ?_
      change 0 ≤ evalLinear l1472 x
      rw [e1472]
      exact hpos 3399 (by decide)
    have e1473 : evalLinear l1473 x = signedMass w 3207 := eval_mask w 3207 l1473 (by decide +kernel)
    have v1474 : Valid t1474 x := by
      refine push_valid 38 t1473 ⟨l1473, false⟩ x v1473 ?_
      change 0 ≤ evalLinear l1473 x
      rw [e1473]
      exact hpos 3207 (by decide)
    have e1474 : evalLinear l1474 x = signedMass w 3205 := eval_mask w 3205 l1474 (by decide +kernel)
    have v1542 : Valid t1542 x := by
      refine push_valid 38 t1474 ⟨negLinear l1474, true⟩ x v1474 ?_
      change 0 < evalLinear (negLinear l1474) x
      rw [evalLinear_neg, e1474]
      exact neg_pos.mpr (hneg 3205 (by decide))
    exact solve1542 x (fun j => hw.nonneg _) (weights_mass w hw) v1542
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := W113Vega13.PhysicalCase.solution
