import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
def t1 := AffineClosure.positive t0 l0
def l1 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t3089 := AffineClosure.negative t1 l1
def l3089 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t5985 := AffineClosure.negative t3089 l3089
def l5985 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t7441 := AffineClosure.negative t5985 l5985
def l7441 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t7442 := AffineClosure.positive t7441 l7441
def l7442 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t7443 := AffineClosure.positive t7442 l7442
def l7443 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t7773 := AffineClosure.negative t7443 l7443
def l7773 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t7774 := AffineClosure.positive t7773 l7773
def l7774 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t7775 := AffineClosure.positive t7774 l7774
def l7775 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t7776 := AffineClosure.positive t7775 l7775
def l7776 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t7777 := AffineClosure.positive t7776 l7776
def l7777 : Linear 13 := ![1,-1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t7778 := AffineClosure.positive t7777 l7777
def l7778 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t7779 := AffineClosure.positive t7778 l7778
def t7780 := AffineClosure.negative t7778 l7778
def t7781 := AffineClosure.negative t7777 l7777
def t7782 := AffineClosure.negative t7776 l7776
def l7782 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,1,-1,1,-1,-1]
def t7783 := AffineClosure.positive t7782 l7782
def l7783 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t7784 := AffineClosure.positive t7783 l7783
def l7784 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t7785 := AffineClosure.positive t7784 l7784
def t7786 := AffineClosure.negative t7784 l7784
def t7787 := AffineClosure.negative t7783 l7783
def l7787 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,1,-1,-1,-1,-1]
def t7788 := AffineClosure.positive t7787 l7787
def t7789 := AffineClosure.negative t7787 l7787
def l7789 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t7790 := AffineClosure.positive t7789 l7789
def t7791 := AffineClosure.negative t7789 l7789
def t7792 := AffineClosure.negative t7782 l7782
def l7792 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t7793 := AffineClosure.positive t7792 l7792
def l7793 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7794 := AffineClosure.positive t7793 l7793
def t7795 := AffineClosure.negative t7793 l7793
def t7796 := AffineClosure.negative t7792 l7792
def l7796 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,1,-1]
def t7797 := AffineClosure.positive t7796 l7796
def l7797 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t7798 := AffineClosure.positive t7797 l7797
def t7799 := AffineClosure.negative t7797 l7797
def t7800 := AffineClosure.negative t7796 l7796
def t7801 := AffineClosure.negative t7775 l7775
def l7801 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,1,-1,1]
def t7802 := AffineClosure.positive t7801 l7801
def l7802 : Linear 13 := ![-1,1,-1,-1,1,-1,1,-1,1,1,1,1,-1]
def t7803 := AffineClosure.positive t7802 l7802
def l7803 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7804 := AffineClosure.positive t7803 l7803
def l7804 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7805 := AffineClosure.positive t7804 l7804
def l7805 : Linear 13 := ![1,-1,-1,1,1,-1,-1,-1,1,-1,1,1,-1]
def t7806 := AffineClosure.positive t7805 l7805
def t7807 := AffineClosure.negative t7805 l7805
def t7808 := AffineClosure.negative t7804 l7804
def t7809 := AffineClosure.negative t7803 l7803
def t7810 := AffineClosure.negative t7802 l7802
def l7810 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t7811 := AffineClosure.positive t7810 l7810
def l7811 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t7812 := AffineClosure.positive t7811 l7811
def t7813 := AffineClosure.negative t7811 l7811
def l7813 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7814 := AffineClosure.positive t7813 l7813
def l7814 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t7815 := AffineClosure.positive t7814 l7814
def t7816 := AffineClosure.negative t7814 l7814
def l7816 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t7817 := AffineClosure.positive t7816 l7816
def l7817 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t7818 := AffineClosure.positive t7817 l7817
def t7819 := AffineClosure.negative t7817 l7817
def t7820 := AffineClosure.negative t7816 l7816
def t7821 := AffineClosure.negative t7813 l7813
def t7822 := AffineClosure.negative t7810 l7810
def t7823 := AffineClosure.negative t7801 l7801
def l7823 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t7824 := AffineClosure.positive t7823 l7823
def l7824 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t7825 := AffineClosure.positive t7824 l7824
def l7825 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,1]
def t7826 := AffineClosure.positive t7825 l7825
def t7827 := AffineClosure.negative t7825 l7825
def t7828 := AffineClosure.negative t7824 l7824
def t7829 := AffineClosure.negative t7823 l7823
end W113Vega13.C00

namespace W113Vega13.C00.N7779
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7779
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7779.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3e5792b7ef73e9f7698,0x110101021110,[.raw 2 0x35ddf57 10 0x1370133013206012d02]⟩,⟨2,0x7383b02848bddb0a150,0x111001020011,[.raw 2 0x357dff5 10 0x1370201330132012d06]⟩,⟨2,0x49e318008e2ddf29698,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x252bdb0628f30e112a4,0x100100211100,[.raw 2 0x37dfd5f 34 0x12b02193701e1361930192f192d0329022701c8236e1950155a141e0d320a03c21b]⟩,⟨2,0x9387d40c94cadbfae0,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1330132012d06012c02]⟩,⟨2,0x262a0269f79554bb9a6,0x110101001002,[.raw 2 0x35ddf7f 25 0x136020a370a331430052d041a021906180215021404131915]⟩,⟨2,0x2117cb5a0892325cf74,0x110020000111,[.raw 2 0x35fffd5 25 0x13002019634323332320229032732241e1d1e183217029313]⟩,⟨2,0xe291cb268c0640b8d0,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020133020904]⟩,⟨2,0x164f2d104ff20a1591a,0x1001010210011,[.raw 2 0x1f77df5 12 0x12d0201040133012e012c06]⟩,⟨2,0x3385fca90caccd3ecd0,0x100101011002,[.raw 2 0x37ddd7f 25 0x1350205330f300a2d0a22041d04160615041402110a0c1e15]⟩,⟨2,0x21ca0d2bc5f255becd6,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7779.length) := [(0x7fcc07923b367dea1f8,1,14),(0xd29e095990a7dc4df60,1,33),(0x179b8bd0f30a5303ad94,12,13),(0x6f03ad4c46b8ba13094,12,14),(0x691bea0c7923169e4fc,12,16),(0x9e378cf40b77cf088b4,12,26),(0x71bbf93a85906501a2c,12,33),(0x4ded26e4d8c0b0651cc,13,48),(0x57b2a9481b512eec914,13,50),(0x343daf139237a80fe78,13,54),(0x2cc79d1d28ef39b6b8,14,39),(0x3c81ace2a899d4cbb1a,14,50),(0x64554cee3e42b2155a4,14,51),(0x17977f4808aa27f5dd4,15,43),(0x3a07db39fb5989fa1ce,15,46),(0x7be7402aa7097af96c,15,54),(0xa4423b0c17e88370ac4,16,43),(0x3c7420eaf7b481bd166,16,48),(0x24e0a0bee8d58451c1e,16,49),(0xbe4898ae89a42cb7540,16,53),(0xe5c792671a9b3d5a31c,16,55),(0x77bd8df004864783f6,18,50),(0x4e0021e5a74b6b1d7b4,18,53),(0x76a4c64f04160133968,19,48),(0x227da0fb96cc07cde78,19,51),(0xd6dac94989eaa3808c,20,39),(0x2a33f98e44a0cfebf4c,20,46),(0x2aca870b7cf618657d0,20,49),(0x1b9f2aafb2790a2d9e0,20,55),(0x188f9a20b05eb357d50,21,29),(0x334ea20a8fb262a23fa,22,50),(0x5e6c29e96e59af48bac,23,54),(0x69a442708b9ff75bdc8,24,24),(0x83a1c6cc05a0084e9bc,24,25),(0x74b22b3e797f4b9522,24,39),(0x7db55d661bdb7464da,24,42),(0x220fa7d2e4f7ec0dd2,24,45),(0x21c661ad96e4bf67dd38,24,53),(0x7b79b8f068e0873d67a,24,54),(0x71b37962213295fbe9c,25,25),(0x7f751c42b496d0d27e0,25,29),(0x22b0af1897041f0c580,25,32),(0x4a2d10664de68f0edc,25,42),(0xc459141cea20ec9790,25,45),(0x230beb891f37bb82810,25,46),(0x394fd6838355f4c75a0,26,43),(0xdc457e7fbd060abaf2,26,46),(0x20bb170e8b0f2e1718c,28,51),(0x23e4b4adbfb73781798,29,29),(0x37bbdb2bcad5d55b7e0,29,33),(0x14399325d82c770056e,29,39),(0x1c3b146d0db4e9a210a,29,49),(0x7abadb1735895357046,29,55),(0x5ba2fe326d925dddee6,31,48),(0x6a27980e7796d5c840,32,32),(0x419bb90f7aa21417c24,32,36),(0x316aede6c6901eec212,32,46),(0x1c6170e747040f54882,32,51),(0xa5d64c7028a86bc150,32,52),(0x55927be92a142858bac,33,46),(0x213d59974b2cd61dea0,33,48),(0xc327652b21fea82bed2,33,54),(0xa5f16666b55b8e3a8a0,33,55),(0x1f136027e74702b9f88,36,38),(0x51d45ddfc064a51ab,39,39),(0x281cab1d34890d9a6cb,39,48),(0x2cd2924875df0632968,39,51),(0x48aca32b0f0407a26b,40,50),(0x4739e585ad716cd43b,41,48),(0x1380a2430d4d2762916,41,51),(0x4963ae1aa0b61c6d36,41,52),(0x1c9cdb691a4c57447c1,41,54),(0x16b8de59e2d0d775d10,42,48),(0x119b699d0a3af74736b,42,51),(0x93a85cee04e8c7d3bfd,43,43),(0x8fa5b8b85bfec6403b8,46,51),(0x2715f623b0d84669697,47,52),(0xbdcec9f85e3f87d99bc,47,53),(0xc37bbacb249bc0930df,50,54),(0x644c9e16d523aed6bc,51,55),(0x79fb8020d8b8dc391c3,53,53)]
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
theorem conclusion : AffineWireTree.Solves t7779 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7779

namespace W113Vega13.C00.N7780
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7780
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7780.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x131b625163d0e67c,0x111021010011,[.raw 2 0x357ddf5 30 0x5a3419327330322c0128022614200a1f421d1e1a1419140d01d719013702]⟩,⟨2,0x17d0ff941955c24e,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013702]⟩,⟨2,0x392acd0872748a56,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2f7604a60603f92,0x100100211100,[.raw 2 0x37dfd5f 34 0x12b0201fa361930192f192d0329022701fa230a1d78195a156414280d320a03f41b]⟩,⟨2,0x10b96fdcd90efa7e,0x1000210101100,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,0x613541706d17946,0x110101001102,[.raw 2 0x35ddf5f 10 0x136020204012d020104]⟩,⟨2,0x180b440cc440a5b8,0x110101001112,[.raw 2 0x35ddf57 10 0x1360202020106012d02]⟩,⟨2,0xc20a18337fef2ea,0x1011010100112,[.raw 2 0x1d777d7 25 0x5330f300a2d0a22041d04160615041402110a0c1e15013502]⟩,⟨2,0x6b89adb765ae6c,0x1001010110102,[.raw 2 0x1f775df 23 0x53305310f300a2d021d0418021502110f110136020104]⟩,⟨2,0x15af250663aab154,0x1001010210011,[.raw 2 0x1f77df5 12 0x12d0201040133012e012c06]⟩,⟨2,0x14abbcc6fdb8390,0x110020000111,[.raw 2 0x35fffd5 23 0x130020a373c3419331932012901270e1d0a1814176e13]⟩,⟨2,0xbd18502974f2246,0x100101011002,[.raw 2 0x37ddd7f 25 0x1350205330f300a2d0a22041d04160615041402110a0c1e15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7780.length) := [(0xa2a82a6443f65c08,1,14),(0x5c087ab520d0818,1,17),(0x1a86fa01cebb518c,1,26),(0xb67d41e72905b16,2,39),(0xb7fd61190226d48,9,39),(0x113c4aebdc9cd906,10,53),(0xb0b56e810f585894,12,13),(0x2c82e518f29a2eec,12,50),(0x1a0563c658ca9382,13,48),(0xdbb76ae5081f6684,13,53),(0xedc46befa013ebc,14,14),(0x1091abb5127e383c,14,22),(0x22b0a887ec12e08,14,33),(0x272aab9380bb0ff6,14,50),(0x12f9062d454f1b2,15,43),(0xd7e169a0dbe945e,15,46),(0x1e1440cf96422f00,17,33),(0x35a92d8081369bc,17,50),(0x28fae520f014194,19,49),(0x54f496cab21af8,20,39),(0x1d8c317064ff779c,20,48),(0xc7be850383f1940,20,51),(0xae0fa5c9356f614,21,48),(0x217cc89950f5924a,22,48),(0x12e44fbc9f96436,22,53),(0x1f1e88bf09496d88,23,49),(0xe073c86868ba368,24,25),(0x15bf372df0fdb248,24,35),(0x434b6e4659755d0,24,39),(0xcec42318ec3143c,24,46),(0x3b21528e39234e7c,24,53),(0x6621ff02941fd024,24,54),(0x42c266a87dcf9964,24,55),(0x2968c656227ac9f0,25,29),(0x23867f7a6b116ae8,25,32),(0x114ce5e89d806cee,25,46),(0x4742f8bc16a82aa,25,52),(0x1b988bf4307a7e64,26,26),(0x1faf7f0d830dd5f0,26,29),(0x507ea05bb62fb314,26,43),(0x5198d19acb74974,26,48),(0xc70dd531461a0f0,26,49),(0x2b23e58085b0cc70,27,29),(0x60fca4724c0ce2,27,49),(0x224c02de3e73494c,29,29),(0x55efe37b505a8b0,29,33),(0x32697b3cf8c288a,29,39),(0x534ec5ac8a3a0b12,29,43),(0x74ca970de83d4286,29,49),(0xedcdfd04f04dcc,29,53),(0x22c13ac423989a8,31,49),(0x161510fd0b3740f8,32,43),(0x21a9e211ae2612e6,32,45),(0x76c9ec3d2d32f5b8,32,46),(0x13b61c9d2047e71e,32,55),(0x11a6caa8363131a,33,39),(0x7c10b8aaa65ca9e,33,46),(0x2ec63184015aae00,33,50),(0x827d9ac432d1f95c,33,54),(0xc4ee4fa5a718ff6a,36,46),(0x36b98e3b19aae6d,38,48),(0x7d31f03eb0ec1,38,51),(0x2a2d1d805322906,38,52),(0x4f29d28ddd24a2f,39,50),(0x525a7f260062f2f,39,51),(0x48ed7b0b3fda993,40,51),(0x194b47372dbc63,40,52),(0x825caf628bd7184,41,48),(0x5716183f61df5c2,41,52),(0x65f3f6c2732553f,42,48),(0x9ce9017c3900408,42,51),(0x22a382210f554fc,42,52),(0x30a6058d1bf101ab,43,43),(0x1790d1888452e8d4,45,52),(0x3a7035e7c61ceeb6,46,51),(0x8da38195d0da9ea4,46,53),(0x16c704b38c09b01f,47,51),(0x7d651f19f3ec414,50,50),(0xe611b79d5c7b2a0b,50,54)]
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
theorem conclusion : AffineWireTree.Solves t7780 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7780

namespace W113Vega13.C00.N7781
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7781
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7781.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x3e085,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,13471,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x39117,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1330132012d06012c02]⟩,⟨2,0x222a5,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,6116,0x1011010100112,[.raw 2 0x1d777d7 30 0x32360a332330192f192e322d022a06210e1d2c1614150a1401b919013502]⟩,⟨2,13649,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,0x52c2b,0x100101011002,[.raw 2 0x37ddd7f 30 0x1350232360a332330192f192e322d022a06210e1d2c1614150a1401b919]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7781.length) := [(1009,0,0),(4830,0,1),(3980,0,2),(4733,0,3),(3027,0,4),(3432,0,5),(4219,0,6),(4081,0,7),(4914,0,8),(5581,0,9),(3767,0,10),(4218,0,11),(4291,0,12),(1519,1,1),(4123,1,2),(3092,1,3),(4508,1,4),(4429,1,5),(3537,1,6),(3380,1,7),(3637,1,8),(2700,1,9),(4221,1,10),(3392,1,11),(3696,1,12),(0xbe36b,1,24),(0x9ab31,1,29),(0x125fa4,1,43),(0x113329,1,48),(0xace85,1,49),(0x109699,1,50),(0x27c065,1,52),(0x3a78a,1,54),(2570,2,2),(3985,2,3),(2169,2,4),(2826,2,5),(5449,2,6),(3521,2,7),(3984,2,8),(5235,2,9),(2816,2,10),(4131,2,11),(4619,2,12),(1407,3,3),(4802,3,4),(4897,3,5),(2622,3,6),(3422,3,7),(3429,3,8),(2456,3,9),(5079,3,10),(3422,3,11),(0x603d1e,3,12),(2682,4,4),(4337,4,5),(1840,4,6),(4603,4,7),(3816,4,8),(3323,4,9),(4929,4,10),(4368,4,11),(3577,4,12),(0x1debe1,4,53),(1798,5,5),(3953,5,6),(4535,5,7),(4042,5,8),(3939,5,9),(3216,5,10),(4039,5,11),(3764,5,12),(2624,6,6),(3424,6,7),(3541,6,8),(4794,6,9),(3746,6,10),(3715,6,11),(3470,6,12),(1930,7,7),(3814,7,8),(3011,7,9),(4339,7,10),(3410,7,11),(3361,7,12),(1507,8,8),(3341,8,9),(4058,8,10),(4005,8,11),(3624,8,12),(1582,9,9),(3563,9,10),(3324,9,11),(3984,9,12),(1590,10,10),(4135,10,11),(4467,10,12),(0x7c093,10,53),(1778,11,11),(4008,11,12),(2141,12,12),(11734,12,24),(0xa7751,12,29),(88903,12,33),(0x104163,12,48),(0x822c7,12,49),(0x12ef6f,12,52),(0x296294,12,54),(63441,16,29),(4029,19,29),(0x4938f,19,48),(66737,19,52),(63792,20,29),(0xa17e5,20,43),(0x30565,20,48),(0x85f0a,20,52),(0x149a80,20,53),(0x77781,20,54),(55347,22,29),(3295,22,39),(0x37a1f,24,25),(33769,24,35),(0x5a287,24,36),(0x93deb,24,46),(0xa1ead,25,29),(0x122d68,25,46),(0x13f8b3,25,48),(0x96a96,25,49),(0x1aae66,25,51),(0xd82c6,25,54),(54879,26,29),(0x2815c,26,46),(21328,29,36),(5087,29,39),(0x6f243,29,46),(0x96ddf,29,51),(0x172d9b,29,53),(0x53e1a,33,36),(10179,33,39),(0x7665d,33,46),(0x2ae90,34,50),(0x186e83,34,53),(0x62911,36,49),(0xb3537,36,50),(0x19d2e0,36,51),(0x76ead,36,52),(26105,36,53),(0x16c15e,36,54),(15836,39,48),(32564,39,49),(19732,39,51),(13819,39,54),(15302,42,48),(0x1bf085,43,46),(0x5049b,43,49),(0x26c14f,43,53),(0xa8daa,45,51),(0x135404,45,52),(0x1619bc,46,48),(0x40af9b,46,51),(0x2f3e2,48,49),(0x10a6ee,49,54),(0x9c90c,51,53),(0x224486,52,53),(0xe9d99,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(3602,![1,0,-3,2,-3,-4,4,4,-1,1,1,-1,2]),(65746,![1,0,4,-2,-4,-1,3,-2,0,2,-2,0,1]),(290,![13,-4,40,-15,-39,-13,31,-17,0,22,-15,-1,11]),(193,![37,-34,19,-40,14,24,-10,-22,-11,-39,17,-20,-10]),(3754,![28,-9,-12,17,24,-22,21,1,-1,-22,-40,-4,20]),(436,![7,4,-17,-1,15,32,-14,5,5,-22,-7,-19,-40]),(899,![9,4,-4,16,36,-9,-40,-14,6,-15,14,7,26]),(38677,![0,0,2,-1,-4,-4,4,2,0,3,-3,2,2]),(2694,![35,-1,-1,-6,-13,-2,-8,8,-40,-9,0,15,-11])]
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
theorem conclusion : AffineWireTree.Solves t7781 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7781

namespace W113Vega13.C00.N7785
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7785
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7785.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1b0fd,0x1000110121100,[.raw 2 0x1fd775f 10 0x1330132012d06013702]⟩,⟨2,87713,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,67923,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,28894,0x1021010101110,[.raw 2 0x1f77757 10 0x1350132013106013802]⟩,⟨2,96853,0x110101021110,[.raw 2 0x35ddf57 10 0x1370133013206012d02]⟩,⟨2,81690,0x110020000111,[.raw 2 0x35fffd5 25 0x13002019634323332320229032732241e1d1e183217029313]⟩,⟨2,0x1b0d0,0x1001010120001,[.raw 2 0x1f777fd 10 0x12d0201370133013206]⟩,⟨2,79396,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020133020904]⟩,⟨2,76741,0x110010000112,[.raw 2 0x35f7fd7 30 0x1300264364b3303a931042a012701fa24501d32181e171e14461204bf17]⟩,⟨2,7829,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020132020604]⟩,⟨2,0x2b483,0x120101010001,[.raw 2 0x37dddfd 10 0x1380201350132013106]⟩,⟨2,17658,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,38425,0x120101011001,[.raw 2 0x37ddd7d 10 0x1380132013106013502]⟩,⟨2,2071,0x110121001110,[.raw 2 0x35ddf57 8 0x132020604012d02]⟩,⟨2,5865,0x100101211001,[.raw 2 0x37ddd7d 12 0x131012c012b022408013502]⟩,⟨2,10014,0x1010110200110,[.raw 2 0x1dd7fd7 12 0x1350224040131012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7785.length) := [(7426,0,0),(15299,0,1),(15503,0,2),(15096,0,3),(14908,0,4),(15146,0,5),(15844,0,6),(15390,0,7),(15022,0,8),(15367,0,9),(15390,0,10),(15232,0,11),(15091,0,12),(7539,1,1),(15068,1,2),(15115,1,3),(15368,1,4),(15261,1,5),(15244,1,6),(15446,1,7),(15294,1,8),(15113,1,9),(15139,1,10),(15070,1,11),(14958,1,12),(0x3ebb1,1,17),(0x74763,1,29),(0x152e14,1,43),(0x13dfda,1,48),(0x1c0f81,1,51),(0x7a5a8,1,56),(7468,2,2),(15129,2,3),(15587,2,4),(15263,2,5),(14985,2,6),(15331,2,7),(15364,2,8),(14961,2,9),(15089,2,10),(15139,2,11),(15018,2,12),(7481,3,3),(15404,3,4),(15246,3,5),(15714,3,6),(15180,3,7),(15184,3,8),(15097,3,9),(15210,3,10),(15334,3,11),(0x60bd57,3,12),(42666,3,29),(0x11f9a5,3,36),(0x1aa9d7,3,46),(0x25286,3,48),(7226,4,4),(15310,4,5),(15492,4,6),(15518,4,7),(15009,4,8),(15748,4,9),(15398,4,10),(14966,4,11),(15353,4,12),(7613,5,5),(15300,5,6),(15062,5,7),(15209,5,8),(15210,5,9),(15240,5,10),(15372,5,11),(15341,5,12),(6885,6,6),(15150,6,7),(15678,6,8),(15017,6,9),(15058,6,10),(15204,6,11),(15577,6,12),(7297,7,7),(15205,7,8),(15188,7,9),(15320,7,10),(15724,7,11),(15641,7,12),(7545,8,8),(15391,8,9),(15336,8,10),(15274,8,11),(15208,8,12),(7432,9,9),(15091,9,10),(15359,9,11),(15115,9,12),(7574,10,10),(15156,10,11),(15089,10,12),(0x91610,10,36),(7371,11,11),(14893,11,12),(7366,12,12),(0x2f63c,12,25),(0x20c16c,12,43),(0x3338b4,12,48),(0x53ed5,12,50),(0xd478d,12,52),(0xa3ce6,12,54),(0xbceb8,12,56),(0x5c581,13,49),(3263,14,39),(0x625df,16,49),(0x20034,17,46),(0x7843a,18,52),(56053,19,50),(0x53c76,22,48),(0x9289b,24,36),(9575,24,39),(65888,24,46),(0x349a2,24,52),(0x4dec4,29,46),(0xce6d7,29,50),(0x9a866,29,55),(0x3d656,31,46),(788,33,46),(0x203e3,34,43),(0x28d91,35,43),(0x3111c,35,54),(0x66289,36,47),(0x1cc3b,36,50),(0x2a8828,36,51),(0x3c494,36,52),(0x211e5f,36,53),(94430,36,54),(0x38c48f,36,55),(13317,39,48),(6087,39,49),(52976,39,50),(52854,39,51),(0x1f4fa,39,53),(12394,39,54),(52462,39,55),(27593,42,50),(0x3bc6c,43,43),(0x107e9d,43,46),(32479,43,49),(0x36888,43,52),(0x55ba9,43,53),(0x79c63,44,51),(0x94b6a,46,51),(0x50d59,46,54),(0x37a95,46,56),(4745,47,49),(0x90dd5,48,48),(0x1c7e7f,48,50),(0xef2d0,49,50),(0xeae6e,49,53),(0x18b6ee,49,55),(0x32d15,50,51),(0xc000b,50,54),(0x15d9f5,52,54),(14547,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1450,![5,-19,-19,0,0,11,-11,40,9,-7,-12,-33,-31]),(986,![3,9,15,27,-40,7,-21,8,-4,31,5,-19,17]),(99,![19,1,-8,8,15,0,-40,-8,13,-11,-5,6,12])]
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
theorem conclusion : AffineWireTree.Solves t7785 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7785

namespace W113Vega13.C00.N7786
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7786
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7786.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3e90fcf96500d18dbe95de,0x1000110121100,[.raw 2 0x1fd775f 10 0x1330132012d06013702]⟩,⟨2,0x458a5d002c757bf96c57e8,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020138012f012c06]⟩,⟨2,0xc28953884f4041284f626,0x1200100111100,[.raw 2 0x1fdf55f 10 0x138012f012b06012c02]⟩,⟨2,0x4477ac47cad6dbb4dd0184,0x1001010101120,[.raw 2 0x1f7775f 8 0x138020137022404]⟩,⟨2,0x5d1adfe91307da16d48e4,0x1211011000011,[.raw 2 0x1d75ff5 10 0x138012f012c06012b02]⟩,⟨2,0x8f7d6a3dc3b38cf5d9512,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x4e9347f4c3a162cc1414a6,0x110020000111,[.raw 2 0x35fffd5 25 0x13002019634323332320229032732241e1d1e183217029313]⟩,⟨2,0x23902fc823ffbcb66d6838,0x110010000112,[.raw 2 0x35f7fd7 30 0x1300264364b3303a931042a012701fa24501d32181e171e14461204bf17]⟩,⟨2,0x1cd6ac3298fcbb3bfe51be,0x110101021110,[.raw 2 0x35ddf57 10 0x1370133013206012d02]⟩,⟨2,0x24afa0e3dd33818f69f916,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020132020604]⟩,⟨2,0x11ed8c17ff36937316b078,0x110101010021,[.raw 2 0x35dddfd 8 0x137022404013802]⟩,⟨2,0x225e37b35dce7c51a69c08,0x110101210001,[.raw 2 0x35dddfd 19 0x52f0a2e052d0220021f021d04190a0f013802]⟩,⟨2,0x2be108438edb896f527f5e,0x1000110101120,[.raw 2 0x1fd775f 8 0x138022404013702]⟩,⟨2,0x42cefb3d3febf1b1c9070,0x110121001110,[.raw 2 0x35ddf57 8 0x132020604012d02]⟩,⟨2,0x50c1cfef77a1faaa0c11a,0x100101211001,[.raw 2 0x37ddd7d 12 0x131012c012b022408013502]⟩,⟨2,0x12b1c5396d2bc14e7dfe3e,0x111001020011,[.raw 2 0x357dff5 10 0x1370201330132012d06]⟩,⟨2,0x3013acc4701c989b3c19e,0x1011011200011,[.raw 2 0x1d75ff5 12 0x1350131012c022408012b02]⟩,⟨2,0x2595049a8a3949d396fb0,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7786.length) := [(0x183ac4b51988703e97fa2d0,12,33),(0xdb528171813f6aea5163c8,13,47),(0x263936b9e58e0292c15ba8,13,49),(0x444dc51b09d55632e8342,14,39),(0x33ac187ddd3ea6b67375a0,14,47),(0x904845b65b56863e528ab4,14,48),(0x553610150c253bd57bfa1e,14,50),(0x72031cd38f732eb2d4274c,14,52),(0xf2694e2954c4c59e1161a,15,46),(0x4da4ac156a7aeeee4288c8,15,49),(0x8398bd46e586beffa4fec0,15,56),(0x5d557a6bc13ed0fe61762e,16,43),(0x1388755659ef8bfb062b7b2,16,48),(0xcbd56dfc9c60e8819a38aa,16,49),(0x55ac8daf6e12d21b898b06,16,56),(0x469efef7f45419271e435c,17,46),(0x7b787bedddec3ed94d674c,17,56),(0x585c60e7605e42dfc41250,18,47),(0x1d7783c9a40f1149945454,18,48),(0x34e2f68a84b566ccd48fe,18,51),(0x3da850d984cc3d158635a4,19,51),(0x1dcdbb0fa58930789c0990,19,55),(0xbb8525518fda3086157d8,21,36),(0x113629a19955228e974d50,21,50),(0x14ebb11c45d838653bc200,21,52),(0xeb0b3a77f5a3bdb66cb4dc,22,36),(0x8b9708848f5c2e97c787e,22,50),(0x89923050bf0673f3b49956,22,52),(0xc131893075bc06e0062ef6,23,52),(0x902b8da4dd1074d72703b2,23,54),(0x594af866c17e97c599d034,24,25),(0x24e741ecdef694833f3700c,24,36),(0x2778d6c29382475b4fc152,24,45),(0x14e3ebe85926f814268326e,24,46),(0x5c37ce293ede31afbc989e,24,52),(0x2601c9185cad2e7d1ac0f4,25,29),(0x4a5612f0b9758d9340501c,25,51),(0x275239613dd3ca8616eb3c,26,49),(0x554199f4c2d070a8a46010,26,56),(0xe0d2777bd1f3756ce9f518,27,36),(0x28ad88667811c11e080eac,27,52),(0x307f6dcd787fc595ae25d4,28,46),(0x4e52e5ec774388d5632ab8,29,29),(0x6bad20536a4a19e8b973c,29,39),(0x13cec14d92598bd2a4190c,29,47),(0x306f7e45273af3f37a3d46,30,46),(0x91e65b126fd56fcbd7bc78,30,51),(0x363e3975b2ddc1165fb0f0,31,48),(0x95c77541c7b768489eefa,31,53),(0x211640ac0911adad8a2348c,32,36),(0xb448ec5ed5c62ca4df1c8,33,36),(0x9b016f596b48dbbfa74ed2,33,46),(0x631b6168d802fa4d69b444,33,47),(0x841bcdebc9848bb648779c,33,48),(0xac2cd54d4cb8bc3a3c404,36,38),(0x6d18a922c122560cb0e5c,38,46),(0x41cec5e29fdeb8709997,39,39),(0x2bea79cbb78b2b8ef2de9,39,46),(0x404a2ac5df31537a1f50b,39,50),(0x15521311782c9ed58804c1,39,51),(0x1473533ba4d03b4b4a816d,39,53),(0x1925b2e5c6cb54fd0905df,39,54),(0x92b7dcc75a0a5323d87ec,39,55),(0x9cf2316260b1c54304e2d,40,46),(0x6276b76736f5d0cc85eeb,40,48),(0xab21e136f11cca4edd4e4,40,49),(0x5a830ed1df362a44c221f,40,51),(0x38d16cb58ad69515bb170,40,54),(0x242b847534d322f369731,41,46),(0xa31d8a43c03a8f7e62977,42,46),(0x7b56e77adbc99bd1d762,42,50),(0x162cba6b470cb426cf42b1,43,43),(0x6fedb26b72bb3f76f1527,44,51),(0x4e7a0f0146002ee7511f4b,54,54)]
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
theorem conclusion : AffineWireTree.Solves t7786 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7786

namespace W113Vega13.C00.N7788
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7788
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7788.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x8460bd64103d4c1028,0x1000210101100,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,0x3944686a4d827890a2,0x1000120101100,[.raw 2 0x1fdf75f 30 0x1370219385a347330322c0128022614200a1f421d1e1a0a191e0d01d719]⟩,⟨2,0x41ce94f41412c09948,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x16bdb2dc547820dada,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137020404012c02]⟩,⟨2,0x3b79efa8ab3792a306,0x111021010011,[.raw 2 0x357ddf5 30 0x19385a347330322c0128022614200a1f421d1e1a0a191e0d01d719013702]⟩,⟨2,0x2ad532a1cb45c9c436,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013702]⟩,⟨2,0x8460b16ffab2a5196,0x1011011200011,[.raw 2 0x1d75ff5 14 0x13801350131012f012c0a012b02]⟩,⟨2,0x2f106a6c4483810cc6,0x1001010210001,[.raw 2 0x1f77dfd 27 0x12d020a38053305310530052f0a2e012714230621041d02191917]⟩,⟨2,0x7422fcfa4b703d2f8,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,0x2c3582d77469e5ee64,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020133020904]⟩,⟨2,0x16ccda64b57fb8af28,0x110010001112,[.raw 2 0x35f7f57 25 0x13201310130060a3705330531052e052d061d0219020e0a11]⟩,⟨2,0x1d883b7a81d3f49fe6,0x1011010200110,[.raw 2 0x1d77fd7 14 0x1350201380131012f012c012b0a]⟩,⟨2,0x11f4b1e9acbb96eab8,0x100101211001,[.raw 2 0x37ddd7d 14 0x1380131012f012c012b0a013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7788.length) := [(0x8fb71f0b0b07e5fb2c,1,26),(0x3525d3610c7455b58a,1,39),(0x5e6919d0a027972fa,3,39),(0x2c5bb5e864e9cce2e0,13,48),(0xf2b4e8aed0f7675b1c,13,49),(0x403bf00b7cf37a35fe,13,50),(0x40d2d7fcab4b868774,14,14),(0x33012636c87fec6ba8,14,29),(0x40120472efc2cc01f2,14,50),(0x180dca20e31df62636,15,55),(0x371c492703747469fa,16,50),(0x64d363de2ab640aa0a,16,51),(0x53aa86a725d73d47e4,17,29),(0x204a4ba746d6883e54,17,33),(0x6f29ad20d0726d7e9c,17,43),(0x1c714c2c68ac117a7c,17,52),(0x558f182fd49adc906,17,56),(0x502e95a8138710a0f2,18,50),(0x57eb2458300d3f398a,18,52),(0x9ae8dbfc6dea8b644c,19,43),(0x791432705014690110,19,49),(0x3eb26eb5962579a9c,20,51),(0x185a314ed4e3da74ce,20,55),(0x1f2b08dccf8020a908,21,29),(0x6e76117dafa6b9dc36,21,56),(0x8b2764fb908c1e77b2,22,56),(0x5715522a25999fd7fe,23,49),(0xf8d5aa35cc48c2524,24,25),(0x5e7e2209842558050,24,46),(0x145bd741b50b32c8de,24,49),(0xf105946b6db79355a,24,55),(0xdd07bfd9fa1c35ec5c,24,56),(0x1de0422fe06261aa28,25,53),(0xf99295d515ef66e9e4,26,48),(0x167dec20f95b0402c02,26,49),(0x15a78fcb3af1958776,27,48),(0x89a6e76020cc5dd148,27,49),(0x43b65b04fdce89489e,27,56),(0xfa91699ee991e2e198,29,29),(0x355842fa1c45e4d790,29,32),(0x11f70b5766d912faf56,29,49),(0x24c53900701f505fa66,29,56),(0x6c9f6e56696f8f2e5c,31,52),(0x1c68c1666e4618d538,32,32),(0x20ceffa1be5b530818,32,46),(0xaa581a2b23f05b0b6,32,54),(0x3f24e9aae616618ea2,32,56),(0x1c8e46986754a88968,33,33),(0xea896593e9ee5c358,33,39),(0x4f606327fa23dfe730,33,43),(0x2604e27dea7b2d30eda,33,48),(0x1a879cf1d6f6c8e3046,33,49),(0x7db568cac36ea75c4,33,52),(0x22509f4f0bd426c73,38,48),(0x1f5ea6241085634daa,38,49),(0x8c0b47fd85509793e,38,51),(0x23911aa4fc6347518,38,52),(0xc70e660a356db857a,38,56),(0xb2d70580c13c0ba5,39,43),(0x118ea22c44557fae98,39,48),(0x3f54bbef3f1f45543,39,49),(0x8f296bbfe874f381c,39,51),(0xdee820d62c6c9d695,39,52),(0x188aa6305f10c9d199,39,53),(0x4d0d6fc03f326c75a,40,46),(0x161b3916e934171c3c,40,48),(0x1360070e3ddeb157a,40,50),(0x92527c9ec210f14a6,40,51),(0x9b605782c036de05d,41,46),(0x2ce254fab42911cc3b,41,48),(0x1fd9d6baa6926eafdf,41,49),(0x1158c1fd29d2f2510a,41,51),(0x3af9ca461bf47bf6d,42,56),(0x95aea70e1f6c74b92e,46,54),(0x130590f1dce22e718d,47,52),(0x79c960c368687f16e6,47,53),(0x1fd6cb3aa5f5730946,54,54),(0xdee0a436e47e39d77d,54,55),(0x137e2712a61843dd401,55,55)]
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
theorem conclusion : AffineWireTree.Solves t7788 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7788

namespace W113Vega13.C00.N7790
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7790
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7790.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x5a125,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xcdeae52,0x1000120111100,[.raw 2 0x1fdf55f 17 0x1e39193701290a240a210c183c0d012c02]⟩,⟨2,0xffcdc0,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b0201350131012c022408]⟩,⟨2,0x3beb96,0x1000210101110,[.raw 2 0x1ff7757 23 0x13702010405380a3705310530052c0220061d02180a11]⟩,⟨2,0x565f028,0x1000210101100,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,0x13e0c32,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020133020904]⟩,⟨2,0xcee17a,0x110010000112,[.raw 2 0x35f7fd7 19 0x13002053705330531041d0217021602120f0f]⟩,⟨2,0xeacdd8,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x14b1552,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,0x74a177,0x200100111110,[.raw 2 0x3fdf557 12 0x12b02010401380137012c06]⟩,⟨2,0x1b5fc4a,0x1001020111100,[.raw 2 0x1f7f55f 10 0x139020904012c022404]⟩,⟨2,0x235e32a,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7790.length) := [(0x1f9d276c,1,15),(0xb97a06c,1,19),(0x13b99516,1,24),(0x1e0692c6,1,26),(0x127f7030,1,33),(0x1be402f,1,38),(0xd875f6,1,41),(0x5f4c0d,1,42),(0xf06fedc,1,47),(0x2f7174cc,12,29),(0x3719b360,12,48),(0x643f544e,12,57),(0x165b1f4e,13,49),(0x955be74,14,48),(0x278a1f2,14,49),(0x6dfb46,14,50),(0xe3ef068,15,46),(0x14e58a0a,15,49),(0x1b2b6ea,16,51),(0xd868bcc,16,57),(0x24f6486,17,48),(0x34f9f54,18,51),(0x52219a6,19,49),(0x356916,21,46),(0x16f4dce0,24,46),(0x10f16fea,24,49),(0x304cf308,24,55),(0x871b81e,25,43),(0x93010ea,25,49),(0x419194c,25,53),(0xf2373c8,25,54),(0x80cfcda,25,55),(0x5fb1fd0,26,29),(0xd8f12b2,26,49),(0x5cd384a,27,46),(0x3b38963c,29,29),(0x1e9b4a1a,29,43),(0x13eca99c,29,46),(0xcc1ceaa,29,49),(0x25bf08b8,29,51),(0x13d07524,29,54),(0x38ab79ac,29,55),(0xb2d36bea,29,57),(0x1089d6be,32,49),(0x165a652a,32,55),(0x17a57302,33,46),(0xdf79bfa,33,48),(0x1b715da4,33,49),(0x1f20048,33,50),(0x3240601e,33,55),(0x1101c82,39,48),(0x6665bb,39,50),(0x3058cca,39,51),(0x1b0a4fb,41,46),(0x3bede8,42,46),(0x63ec5f0,43,43),(0x1fffca7,43,45),(0x15349918,43,57),(0x46d01ce,44,53),(0x45b9024a,45,55),(0x468552,46,47),(0x9499c75,46,48),(0xbf80529,46,54),(0x33bae8f6,47,57),(0x1d90fa98,48,55),(0x57b43f,49,53),(0x18106fb8,49,57),(0x107e1b92,50,50),(0x43ec949,50,56),(0x17c9e9f8,50,57),(0x64711ab,51,54),(0x212d6722,51,55),(0x6b71091,52,53),(0x63ec5f0,54,54),(0xa68326,54,55),(0x9069b32a,55,57),(0x98cef8ef,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t7790 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7790

namespace W113Vega13.C00.N7791
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7791
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7791.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2f2c893e2b7e6069a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x21fd212335155a8e,0x1000210101100,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,0x1b6051bf19326c868,0x110101001112,[.raw 2 0x35ddf57 14 0x13901330132013101300a012d02]⟩,⟨2,0x313fbfeabb920db2e,0x2000110101100,[.raw 2 0x3fd775f 8 0x137020138020104]⟩,⟨2,0x20ad5c3fec10acb1e,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x136ecc137a55172ec,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,0xd7b15bd90a78afa,0x1001010110002,[.raw 2 0x1f775ff 14 0x12d02013901330132013101300a]⟩,⟨2,0x171d188d17f1f6936,0x1001010111002,[.raw 2 0x1f7757f 14 0x1320131012d0601390133013006]⟩,⟨2,0xc612be223537cc26,0x210010000111,[.raw 2 0x3df7fd5 12 0x1300201390134012b020c08]⟩,⟨2,0x11756b5e1faa575c0,0x110010000112,[.raw 2 0x35f7fd7 19 0x13002053705330531041d0217021602120f0f]⟩,⟨2,0x202e15039e07bdae,0x1010010200111,[.raw 2 0x1df7fd5 16 0x1350131013002240801390134012b06]⟩,⟨2,0xa29f2b32312391e8,0x1011010200110,[.raw 2 0x1d77fd7 12 0x135020131012c012b022408]⟩,⟨2,0xc3dd61b45cb3a2b8,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013702]⟩,⟨2,0xcd240ece75da1364,0x2111001010011,[.raw 2 0x357ddf5 8 0x138020104013702]⟩,⟨2,0x7790a22659d66de6,0x111021010011,[.raw 2 0x357ddf5 30 0x5a3419327330322c0128022614200a1f421d1e1a1419140d01d719013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7791.length) := [(0xaefb382a38542a910,1,17),(0x3bc44a971948dece0,1,22),(0x217ca5271954d12b8,1,24),(0xb0476e5368ecdd75c,1,26),(0x12add6da76b9caf822,1,56),(0x1438fee63441646228,12,56),(0x949efc5438723731e,13,48),(0xf087244903052ed04,13,49),(0x1ae91c06bf5330488,14,14),(0xeef3e495f66b13a,14,39),(0x98961bf8f80712f0,14,48),(0x58f773d97de5531dc,14,50),(0x5d5a7596e47aba0e,14,57),(0x1ba459ae47fa73384,15,46),(0x25dfcb4ec9175cda0,16,49),(0x4d138bd0ac69ad412,16,50),(0x148c113cb597cbf44,16,51),(0x4e86fac7eabf9546,16,56),(0x1b1be2563c0140fe0,17,51),(0x20799eaf6ffe1b8a4,18,48),(0x3fc993577146679c,18,49),(0x29165a86c0c0bb20,19,43),(0x4729ac0903312ac60,20,35),(0x23fb8deb7f87253ba,20,43),(0x383a41517da10f5d6,20,48),(0x412bd0ecc4f1f6000,22,50),(0x349235bbcffa42e,24,39),(0x373abce7e031013f6,24,46),(0x3aae50e0d132d35fe,24,48),(0xa5796a8822cf06f64,24,49),(0x1091741ca60317490,24,51),(0x8dce5b1881555fe32,24,55),(0xb2266bcc4e5e370b0,24,57),(0x3b39ff0068f476f8,25,29),(0x1f03b7396bac744fc,25,46),(0x325cbbae289a28918,25,53),(0x194b4e0c4f24f37be,26,43),(0xec4380bb209e5890,26,46),(0x4d0c49dfaae46a4fc,26,49),(0x79251d4cfa65752c,27,29),(0x97defb6894885210,27,57),(0x157553ec4bccf82e0,29,33),(0x6a22a631decf38c4,29,39),(0x159e1cdff51456fe,29,44),(0x76171b0ff68b4a26,29,49),(0x1af0a4c9430c24edc,29,51),(0x2038c2f268c5fac9e,29,57),(0x172ae2d17b22b6baa,31,50),(0x56efbd899a74a8830,32,46),(0xa0b3dbaed0e82ce,32,52),(0xb4fa39d4a08070a,33,39),(0x2b07c8a0d4ad5a316,33,49),(0x19535b3f0ed30e0f4,33,50),(0x4162bf50dbee15be8,33,56),(0x26d87583962a0092,39,48),(0xbc69069cb4a8d83d,39,50),(0x1007d465bf196fa25,39,51),(0x7c7d287874ac7902,39,52),(0x3d6564d724cf59ab,39,53),(0x1f2098d07a8d7129,39,54),(0xb83c9b66faac2a32,40,49),(0x3c198de478a6fd25,41,49),(0x8221085da4fc36452,43,43),(0x2942b84b09ba6e2c,43,51),(0x57c495085547373ab,43,56),(0x549f3790ce737352a,46,51),(0x8a2fb7a4cb2eb26e6,46,52),(0x2b729a38703b9a7c9,47,50),(0x12b54aca673607dfd,48,56),(0x56ebfa2e4c9539141,50,56),(0x1765192b697403aef,51,56),(0x390d460b8c2c4dfa3,52,52),(0x296ba2479f07ba368,53,53),(0x402d142c7689a589a,54,54),(0xb9eeb3161f5a8107e,54,55),(0x162bd30be28c31ce7,54,57),(0x2892347c5e48d5266,55,55)]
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
theorem conclusion : AffineWireTree.Solves t7791 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7791

namespace W113Vega13.C00.N7794
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7794
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7794.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x8ff80ac,0x110101001112,[.raw 2 0x35ddf57 6 0x13702012d02]⟩,⟨2,0xc169b4d,0x120101011001,[.raw 2 0x37ddd7d 6 0x13802013502]⟩,⟨2,0x901a594,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1330132012d06012c02]⟩,⟨2,0x3cc4d9b,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013702]⟩,⟨2,0x4619e5d,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x628b393,0x110010000112,[.raw 2 0x35f7fd7 19 0x130020a310a24011d011b0118011401120a0f]⟩,⟨2,0xbd1245,0x210010001111,[.raw 2 0x3df7f55 34 0x132013101300601c836192f192b022a0327019624281d28180a170a130a12029317]⟩,⟨2,0x664ea17,0x1021010100110,[.raw 2 0x1f777d7 6 0x13502013802]⟩,⟨2,0xe6b5e4,0x1011010200110,[.raw 2 0x1d77fd7 12 0x135020131012c012b022408]⟩,⟨2,0x671a570,0x100101211001,[.raw 2 0x37ddd7d 12 0x131012c012b022408013502]⟩,⟨2,0xb21138,0x1010110200110,[.raw 2 0x1dd7fd7 12 0x1350224040131012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7794.length) := [(92030,0,0),(0x2d59e,0,1),(0x2d565,0,2),(0x2d5e0,0,3),(0x2d05f,0,4),(0x2d469,0,5),(0x2d7ab,0,6),(0x2d784,0,7),(0x2d458,0,8),(0x2d6c1,0,9),(0x2d532,0,10),(0x2d6d7,0,11),(0x2d761,0,12),(92508,1,1),(0x2d456,1,2),(0x2d24f,1,3),(0x2d3f2,1,4),(0x2d416,1,5),(0x2d6ff,1,6),(0x2d669,1,7),(0x2d493,1,8),(0x2d4ac,1,9),(0x2d2dc,1,10),(0x2d42d,1,11),(0x4c214fac,1,12),(0x7aad1fb5,1,24),(0x513f89c,1,29),(92769,2,2),(0x2d626,2,3),(0x2d602,2,4),(0x2d3aa,2,5),(0x2d317,2,6),(0x2d37d,2,7),(0x2d586,2,8),(0x2d371,2,9),(0x2d571,2,10),(0x2d4a0,2,11),(0x2d36c,2,12),(92633,3,3),(0x2d191,3,4),(0x2d6ec,3,5),(0x2d54e,3,6),(0x2d3e3,3,7),(0x2da0f,3,8),(0x2d30e,3,9),(0x2d46e,3,10),(0x2d275,3,11),(0x633141d4,3,12),(0x422805b5,3,29),(0x1a6974d9,3,48),(0x1212a7bb,3,49),(0xa4eb7af2,3,50),(0x181f461d,3,56),(91742,4,4),(0x2d7e0,4,5),(0x2d9f8,4,6),(0x2d85d,4,7),(0x2d6d3,4,8),(0x2d71c,4,9),(0x2d337,4,10),(0x2d44c,4,11),(0x2d44a,4,12),(0x20d578d5,4,49),(92280,5,5),(0x2d47d,5,6),(0x2d515,5,7),(0x2d360,5,8),(0x2d3e5,5,9),(0x2d505,5,10),(0x2d670,5,11),(0x2d56c,5,12),(92172,6,6),(0x2d15e,6,7),(0x2d0cf,6,8),(0x2d44c,6,9),(0x2d53f,6,10),(0x2d44e,6,11),(0x2d7cf,6,12),(0x2083739b,6,29),(92458,7,7),(0x2d169,7,8),(0x2d488,7,9),(0x2d480,7,10),(0x2d3b5,7,11),(0x2d6cf,7,12),(93199,8,8),(0x2d1ff,8,9),(0x2d79e,8,10),(0x2d529,8,11),(0x2d27c,8,12),(92775,9,9),(0x2d389,9,10),(0x2d45a,9,11),(0x2d5bf,9,12),(92729,10,10),(0x2d3b7,10,11),(0x2d12f,10,12),(0x2278b09c,10,49),(92533,11,11),(0x2d318,11,12),(92673,12,12),(0x1db5420,12,25),(0x3160ee0,12,48),(0x6b8e3283,12,50),(0x2ad4bf58,12,51),(0x13d11a3,13,49),(0x8558cb0,16,48),(0x11599850,17,50),(0x14600c6,18,48),(0x13e790cb,18,51),(0x7f758a,18,52),(0x4a2b9da,18,54),(0x14e84e98,19,48),(0xa0af5e0,19,51),(0x11cc6349,19,54),(0x82bfe93,22,54),(0x7a1b60e,23,54),(0x2d481a9e,24,36),(0x317f4324,24,46),(0x13057ef8,24,50),(0x53828f0,25,47),(0x6cdb364,26,54),(0x890dca6,27,54),(0x7e85a8cf,29,36),(0xda2c11c,29,44),(0x1a1d7c1b,29,50),(0x183157ff,29,54),(0x6f184fa,29,55),(0x957e5ad,29,56),(0x311b33a,31,47),(0x2d70d17a,32,36),(0xbde5f9c,33,50),(0x515124a,33,54),(0x1714e85,36,38),(0x5e22f1,36,47),(0x15761ea0b,36,48),(0xb7299124,36,51),(0xe8c3e8f2,36,52),(0x2eb05c7,36,56),(0x198104,39,39),(0x8b16ca,39,46),(0x3356a5b,39,48),(0x100e2c0,39,51),(0x32b5f56,39,53),(0x28f44,40,48),(0x17c71b1,43,47),(0x28286d14,43,50),(0xad266be,43,52),(0x307a5b74,43,54),(0x3d713e4e,43,56),(0x1c2fcc8,45,46),(0x23c37d73,45,49),(0x5499bbaa,45,52),(0x2e0a1c6a,45,54),(0x20481b41,46,48),(0x469afb1,46,50),(0x1d866599,46,52),(0x6ca9c02e,48,48),(0x52fd47b3,48,49),(0x49c25a68,48,55),(0x6760c84d,49,50),(0x55628c6a,49,54),(0x148c90c7,49,56),(0x124927c1,50,55),(0x28295918,51,55),(0x46f8b403,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x6ec81,![1,-23,7,-35,-40,16,38,23,22,5,-20,-13,-31]),(0x10495e,![25,15,3,-20,-3,40,-27,-28,3,0,0,-26,-3]),(0x10ba22,![11,5,-14,-31,11,0,12,14,-40,16,-19,-1,27])]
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
theorem conclusion : AffineWireTree.Solves t7794 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7794

namespace W113Vega13.C00.N7795
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7795
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7795.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x58fbc6ccc0d12,0x2001010100110,[.raw 2 0x3f777d7 10 0x1380201320131012f06]⟩,⟨2,0x6e84eda2f549a,0x1001010200110,[.raw 2 0x1f77fd7 23 0x138020534053105301e2e01280a240a21021d0a191e13]⟩,⟨2,0xab8fe698b9ce6,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1330132012d06012c02]⟩,⟨2,0x3f9b9435d9ab4,0x110101211001,[.raw 2 0x35ddd7d 23 0x534053105301e2e01280a240a21021d0a191e13013802]⟩,⟨2,0x204ed8f8c82ea,0x2110101011001,[.raw 2 0x35ddd7d 10 0x1320131012f06013802]⟩,⟨2,0x69a5d35d6490c,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013702]⟩,⟨2,0x2f66db5064d52,0x110101001112,[.raw 2 0x35ddf57 6 0x13702012d02]⟩,⟨2,0x101c1aeb808ca,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201330132012d06]⟩,⟨2,0x146b9abcbed32,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1d6b7f087fd6,0x210010000111,[.raw 2 0x3df7fd5 19 0x130020a36053405330a32021d02140612140f]⟩,⟨2,0xeae2248e0d66,0x210010001111,[.raw 2 0x3df7f55 34 0x132013101300601c836192f192b022a0327019624281d28180a170a130a12029317]⟩,⟨2,0x1db97ee235e28,0x110010000112,[.raw 2 0x35f7fd7 27 0x130020a380a371e31052f052e1424061d04180617021402122817]⟩,⟨2,0x15ed1399bf1fe,0x1011010200110,[.raw 2 0x1d77fd7 12 0x135020131012c012b022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7795.length) := [(0x31dfdb23f80984,1,24),(0x2aadc0a25a2234,3,33),(0x2b0deb9122fde8,4,54),(0x32c9ef3e4642c,10,18),(0xa46cb1435538,10,39),(0x1b01451ff959c,10,40),(0x37ef2d05f67a44,12,13),(0xa99a7fe9d8d30,12,33),(0x91dd45a42c02f0,12,50),(0x18f59f53b7baf0,12,54),(0xbd1aa3355f98,14,31),(0x26f5b483297d28,14,36),(0x5f991ee25754,14,50),(0x59d56c709cf7a,14,52),(0x257f7c631623f6,15,49),(0x11d715c10a3664,16,48),(0x102789df2b9bb6,17,49),(0x766c9ef475cb2,20,52),(0x91d99e16eb0a8,23,46),(0x8b7948a0d9ef8,24,29),(0x57157b9a10360,24,34),(0x1147ba2f643074,24,35),(0x9a216eef8ca4a0,24,36),(0xf2e2ece1f5f7e,24,46),(0xa7235a38e897e,24,49),(0x376a1b13df01a4,24,50),(0x1140a1137fd766,24,52),(0x6da16200bb9f6,24,54),(0xfc9e11673cbc2,25,47),(0x2984a032d4d0c,26,47),(0x145f5240bdf1e,26,54),(0xd13508fc069d0,27,52),(0x8080ebf6841aa,28,47),(0x16c2a08e11fcc,29,29),(0x195a2c57c9eacc,29,36),(0x1079e9913bf0b0,29,46),(0x6d473eece544a,29,49),(0xc052d3523933a,29,50),(0x1248fcce2546,29,52),(0xa06b513f01e22,29,54),(0x2961dfee027f2,30,47),(0xe7712a2318e4,31,31),(0x14bc7e27c977ca,31,44),(0x847cd200cd176,31,46),(0x126a77f0b72b38,31,47),(0x651138b17db62,31,48),(0x5e675eed1e5034,32,36),(0xaf7c969b7318c,32,47),(0xec6c6242798c6,33,47),(0x148c41f85a350e,33,50),(0x11c1dc1365104,36,38),(0x4057b478273af,38,46),(0x2baca1920b93c,38,49),(0x17b564b900bed,40,46),(0xada98edcc0e,40,47),(0xc3718c8fc39d,40,49),(0x8a65f8fd4bfe,41,47),(0xa56f0ac73ee9,41,49),(0xbd51e4a230df,42,47),(0xef1fdf2d1d62,42,48),(0xc7acfa9dbdd78,43,54),(0x2ae0d594c202ed,44,44),(0x203d61146bbd4f,44,46),(0x38258bf42fe21f,44,52),(0x22d438cba1b373,45,45),(0x1e27168fee35f5,45,52),(0x49cb8ebea18896,46,48),(0x12f275812c51ea,46,52),(0xbb382944ea554,47,48),(0x13cd947559d784,48,48),(0x1dea002e0e97dd,48,51),(0x1b3253c3f2153e,50,50),(0x23488ced5e3a81,50,53),(0x2caf9d1b3cfa93,50,54),(0x1c91d8fbab653,50,56),(0x1c61f1477eff48,51,56),(0xc9b56ab5326f0,52,56),(0x14501c2a3afeb2,53,56),(0x89e2e571ef0a6,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t7795 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7795

namespace W113Vega13.C00.N7798
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7798
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7798.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x827dfee,0x1001020111000,[.raw 2 0x1f7f57f 27 0x13701320131061e332330052f01290a240c1f021e101b02194b13]⟩,⟨2,0x87e2b6f,0x1001010121000,[.raw 2 0x1f7777f 21 0x1370132013106193705330530012a1421021d1e0d]⟩,⟨2,0xa62ddab,0x1201101111000,[.raw 2 0x1f5d57f 19 0xa36053405330a32021d02140612140f013002]⟩,⟨2,0x229cbce,0x1001020110000,[.raw 2 0x1f7f5ff 22 0x13702012a01290128012701261421461f141a01af11]⟩,⟨2,0x3813094,0x210010000111,[.raw 2 0x3df7fd5 19 0x130020a36053405330a32021d02140612140f]⟩,⟨2,0x285f452,0x210010001111,[.raw 2 0x3df7f55 34 0x132013101300601c836192f192b022a0327019624281d28180a170a130a12029317]⟩,⟨2,0x1ed92ed,0x110101020111,[.raw 2 0x35ddfd5 21 0x193705330530012a1421021d1e0d01370132013106]⟩,⟨2,0x26f6f99,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013702]⟩,⟨2,0x6ad0859,0x1011010200110,[.raw 2 0x1d77fd7 12 0x135020131012c012b022408]⟩,⟨2,0x32cc5e3,0x110101020101,[.raw 2 0x35ddfdd 33 0xa39143714330a311930052e0220041f0a1d021b02181417013701320131020108]⟩,⟨2,0x272944f,0x110101021101,[.raw 2 0x35ddf5d 25 0x53905370531053002210220021f021d02180a130137020104]⟩,⟨2,0x32fc23e,0x100101211001,[.raw 2 0x37ddd7d 12 0x131012c012b022408013502]⟩,⟨2,0x487c8f5,0x1010110200110,[.raw 2 0x1dd7fd7 12 0x1350224040131012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7798.length) := [(0x347aa,0,0),(0x69220,0,1),(0x69249,0,2),(0x691a1,0,3),(0x6918d,0,4),(0x6919f,0,5),(0x69054,0,6),(0x68fc6,0,7),(0x68fcc,0,8),(0x69188,0,9),(0x69093,0,10),(0x691b1,0,11),(0x69214,0,12),(0x34745,1,1),(0x68fc8,1,2),(0x6911c,1,3),(0x68f33,1,4),(0x6907e,1,5),(0x691a8,1,6),(0x69343,1,7),(0x69201,1,8),(0x69027,1,9),(0x6904f,1,10),(0x690a9,1,11),(0x68f35,1,12),(0x5f2fa92a,1,20),(0x18f2a442,1,22),(0x728521a,1,24),(0x7414477f,1,55),(0x9060ec5c,1,57),(0x347cd,2,2),(0x69060,2,3),(0x69068,2,4),(0x69069,2,5),(0x69170,2,6),(0x69203,2,7),(0x69203,2,8),(0x69082,2,9),(0x6910c,2,10),(0x6906b,2,11),(0x68fe3,2,12),(0x3483d,3,3),(0x6912e,3,4),(0x6909f,3,5),(0x6913c,3,6),(0x690b7,3,7),(0x690e4,3,8),(0x690fb,3,9),(0x690f8,3,10),(0x69105,3,11),(0x69097,3,12),(0x20e1eb889,3,36),(0xb3cbe2ed,3,55),(0x348a7,4,4),(0x690a4,4,5),(0x690dd,4,6),(0x691bb,4,7),(0x6928b,4,8),(0x69031,4,9),(0x69042,4,10),(0x68fb2,4,11),(0x690b7,4,12),(0x3485b,5,5),(0x69118,5,6),(0x69166,5,7),(0x690f3,5,8),(0x690ca,5,9),(0x6910e,5,10),(0x690dd,5,11),(0x6907a,5,12),(0x3485a,6,6),(0x69067,6,7),(0x6912e,6,8),(0x69140,6,9),(0x691c3,6,10),(0x69015,6,11),(0x691eb,6,12),(0x3478f,7,7),(0x68fd0,7,8),(0x69199,7,9),(0x691e9,7,10),(0x6915c,7,11),(0x69292,7,12),(0x34901,8,8),(0x690ae,8,9),(0x6907c,8,10),(0x68f6b,8,11),(0x6915e,8,12),(0x34869,9,9),(0x6908c,9,10),(0x69143,9,11),(0x68fc7,9,12),(0x347a2,10,10),(0x691d8,10,11),(0x68f05,10,12),(0x34905,11,11),(0x6919e,11,12),(0x34751,12,12),(0x61d41f,15,46),(0x2fcc1484,16,49),(0x26e9e3dd,18,49),(0x793a865,19,29),(0x3634e84,19,49),(0x2254fec,20,32),(0x139a41b,20,36),(0x26645d4,20,44),(0x259ef2c9,20,48),(0x26a4bbdf,20,51),(0x2a3957e4,20,54),(0x17c475db,20,55),(0x3b8ac2ec,22,50),(0x2260d22,23,50),(0x18c42e3e,23,55),(0x1148851c,24,36),(0xb3d061,24,39),(0x2e62ea83,24,46),(0x64885e5,24,49),(0x37bb009,24,50),(0x18f5db07,24,54),(0x45fc175,24,55),(0xe7db9f1,26,49),(0x2892abed,26,55),(0x6821827,27,46),(0x2d81313,29,29),(0x38860b7,29,30),(0x6253a4,29,38),(0x17172a,29,41),(0x1b675aed,29,51),(0xb757404,29,53),(0x10d350eb,29,54),(0xd5ffc6,29,55),(0x1092773b,29,56),(0x3845061,32,46),(0x7ff3895,33,46),(0x78f4131,33,50),(0x1289007,36,39),(0x3ede65bd,36,46),(0x67333f60,36,50),(0x8445c280,36,56),(0x25e53881,36,57),(0x110a778,39,43),(0x7e4de5,39,48),(0x2448c4f,39,56),(0x2ffb37,42,46),(0x18ce6065,43,46),(0x39f68691,43,49),(0x23338b9c,44,57),(0x3616e339,46,47),(0x2568a943,46,48),(0x56efd58,46,51),(0x3508aa2,46,57),(0xfaa54ac,47,50),(0x3344c554,48,49),(0xc501290,48,50),(0x4f61f10,49,54),(0x1a35a20,49,56),(0x332bc80,49,57),(0x4c336cef,50,50),(0x2a53148f,51,57),(0x14b6bc4c,52,55),(0x160528ad,52,57),(0x120cd11c,54,56),(0x1b4c0c5e,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x787ff,![15,-5,-11,0,-18,-3,-13,2,7,10,40,-18,24]),(0x84528,![13,-2,-7,0,-14,0,-11,2,-40,6,4,38,1]),(0x31a12ec,![1,-2,-4,0,-3,1,2,3,1,-1,-3,3,-1]),(0x19f375,![4,-9,-9,0,-40,10,6,10,3,31,31,-26,-11]),(0x69d8f,![23,-40,-23,0,-19,-6,11,34,16,-10,-14,-5,-30]),(0x1bf569,![1,4,-3,0,-12,4,-1,1,25,12,27,-40,8])]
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
theorem conclusion : AffineWireTree.Solves t7798 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7798

namespace W113Vega13.C00.N7799
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7799
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7799.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1fb1992bc32b94d96f00e8,0x1001101111002,[.raw 2 0x1f5d57f 19 0xa310a24011d011b0118011401120a0f013002]⟩,⟨2,0x39a07f583d53fa0c433476,0x1201101110000,[.raw 2 0x1f5d5ff 34 0x1c836192f192b022a0327019624281d28180a170a130a1202931701320131013006]⟩,⟨2,0x9e544aee0f0713f0551a40,0x1001020111000,[.raw 2 0x1f7f57f 27 0x13701320131061e332330052f01290a240c1f021e101b02194b13]⟩,⟨2,0x94137977a706d88f3d68d8,0x1001020110000,[.raw 2 0x1f7f5ff 22 0x13702012a01290128012701261421461f141a01af11]⟩,⟨2,0x19a4ef90812404d7b11a7e,0x110101020111,[.raw 2 0x35ddfd5 21 0x193705330530012a1421021d1e0d01370132013106]⟩,⟨2,0x1acf65399f100f0b2b5136,0x110121000111,[.raw 2 0x35ddfd5 27 0x1e332330052f01290a240c1f021e101b02194b1301370132013106]⟩,⟨2,0x3638443188f82b639f8334,0x110101021111,[.raw 2 0x35ddf55 20 0x12a01290128012701265a21141a01af0f013702]⟩,⟨2,0x34459785232debacb81ff8,0x1011010200110,[.raw 2 0x1d77fd7 12 0x135020131012c012b022408]⟩,⟨2,0x42f2a23d2410898a4b2c58,0x210010001111,[.raw 2 0x3df7f55 34 0x132013101300601c836192f192b022a0327019624281d28180a170a130a12029317]⟩,⟨2,0x693f26662d3015ceefd7c6,0x110010000112,[.raw 2 0x35f7fd7 19 0x130020a310a24011d011b0118011401120a0f]⟩,⟨2,0x5a43f5b8c19dd20679e8c8,0x100101211001,[.raw 2 0x37ddd7d 12 0x131012c012b022408013502]⟩,⟨2,0x93f3b2ba3f64508e9de50,0x1010121110,[.raw 2 0x3f77757 12 0x13901320131020208012f02]⟩,⟨2,0x61cb2d7b0163586aca8224,0x1110101020001,[.raw 2 0x15ddffd 12 0x12f02013901320131020208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7799.length) := [(0x225f9709a9449cbdc97dee,1,42),(0x5bdc188557289b687351c8,13,29),(0x33ebac3a6574835abc93ec,13,46),(0xbd226f3d826c184d63c03c,13,49),(0x23ca6a7aa6a67638054230,14,57),(0x78b256c4f06d04cda0f0ac,15,46),(0xe0b7845e465312d69c2a72,15,49),(0xaa8d087fce6c4d338d0240,17,46),(0x42b0a268a80e598c506406,18,46),(0x6de22f39062e2e1d3b539d,18,57),(0x2907fd1aff5003cb20e4d4,19,48),(0x1e7a845cc97883cde3bfd42,19,49),(0xbcbdc9e2238df0e2907d0,19,51),(0x5757188cd54e2b72b728b0,19,54),(0x9a7b377c4d4b17c0ff1592,19,57),(0x10d22a2a84c5fee5a2248c,20,32),(0x2c7a1147e766281d5577c,20,39),(0x867e9f728a3878aab1c496,20,47),(0x6a6ec057f6757cb766e5b8,20,50),(0x1f01b3fccf958f3080f5322,20,51),(0xffce627b5e27ffbf6218a2,20,55),(0x47b0689c77de191461342b,20,57),(0x18d15c8cd31de9c288fc26,22,39),(0xf4abd5003815d67bd3dc7a,22,48),(0x72f6b14960a1d4a24e0510,22,50),(0x17cb462ecef0ea5fe932f64,22,55),(0xd40e45722aa4707b42e050,22,57),(0x11173d0171c5763a2f050,24,39),(0x8f70eb795c411a693e1652,24,47),(0xc01009f8f84d6919332e12,24,50),(0x1ca9cab373d28a09791f9cc,24,54),(0x76e722a137a3bff96e0652,24,55),(0x1e32296c001f5c2d50052bf,24,57),(0xe794f25f45cfe355fbcd0,26,46),(0x64afca04ada0bc0f5e232c,26,48),(0x1bec2033009df0a2f416cc,27,39),(0x37dde27bfdc18adc625eef,27,57),(0xd82fde6d5e69161dcf327c,28,36),(0x103c6454b68e289bd343e4,29,29),(0x9fce8c620c6ab3dc9c070c,29,32),(0x19e11ab9f05dc1e2177e0,29,38),(0xda5655b110ab9ddc9362a,29,39),(0x41436c7a7297d7d9b2b5c,29,41),(0x18c87b5b50c4702ee2d9c6,29,42),(0x21c259273c40c58a35a562,29,44),(0x1d6c18133316bc8a715c9c,29,48),(0x26b5c1a63bfd02ebe756ce,29,54),(0x75ae344f7a2e10331611cc,29,55),(0x99decd06811af2b63a390f,29,57),(0x13b3112408929e68cdfcec,30,36),(0xac4bf07ed81a40e356a1c,30,48),(0x275ed13593ec99eae630c0,31,46),(0x7350ff7ee50d37c54224e4,31,48),(0xc3ad3eed208929bf4ab02,31,55),(0xa4797d8ff733cb6bbf035a,33,46),(0x733c3b5742f8dcbbfcd12a,33,56),(0x2abe6db7b3d45ff8b7d704,36,38),(0x555142278f8b2cc4527940,36,39),(0x9a44438b1f1e6d7969fb0,36,40),(0xa101961b613718ec49515,38,49),(0xcada7d4098cccc80b87b2,39,46),(0x57a447a44289cd6ab22cd,39,48),(0x121cd5d410188ffeba2c07,39,51),(0xb0bf21d692207be701e9a,39,56),(0x122712e9c12eaaf4f60b31,40,46),(0x1fe36a2eae4e0a06591bb0,40,49),(0x24d50b8a4b299fe576029,41,46),(0x944e55b15bb12ab7808a8,41,49),(0x8c0fea4105e5630b887cd,42,46),(0x2d34bf0403c4d0c5fc49a4,42,48),(0x20ca2cee1de330cb37acf,42,49),(0x9af15c55a9be1b7e91bbc7,47,49),(0x4322781ffeba97861767bb,47,56),(0xba5c816cf957ccf7267b6b,50,50),(0x1fc809b80b50e4d7a15a6dc,51,56),(0xf6217fa04e8615ad064198,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x521c31fe523453e9f5b2e0,![2,1,1,0,-1,0,-2,0,0,1,4,-4,1]),(0xde422809390095318604,![17,-32,-25,0,-40,3,35,35,20,-7,-9,-13,-32])]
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
theorem conclusion : AffineWireTree.Solves t7799 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7799

namespace W113Vega13.C00.N7800
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7800
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7800.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x2345bbc8bc40ded4f224,0x1001020110000,[.raw 2 0x1f7f5ff 22 0x13702012a01290128012701261421461f141a01af11]⟩,⟨2,0x235934f3be8c72549464,0x1001020111000,[.raw 2 0x1f7f57f 27 0x13701320131061e332330052f01290a240c1f021e101b02194b13]⟩,⟨2,0x10c63acfeccd7cc06c60,0x110121000111,[.raw 2 0x35ddfd5 27 0x1e332330052f01290a240c1f021e101b02194b1301370132013106]⟩,⟨2,0x1b5f41cc19ee4ca9534e,0x1001010121100,[.raw 2 0x1f7775f 29 0x137013201310202080a3805360a30052b0a24021e061d02190a011413]⟩,⟨2,0x34cff961604ef13b100,0x1001010120110,[.raw 2 0x1f777d7 14 0x13702020201060138012c012b06]⟩,⟨2,0x3e8f52c5e0ab91afe2a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x30e7a612da0fdbec9122,0x120101011001,[.raw 2 0x37ddd7d 10 0x138012c012b06013502]⟩,⟨2,0xa62471a97a18198f66,0x110101021001,[.raw 2 0x35ddf7d 14 0x138012c012b0601370202020106]⟩,⟨2,0x74ee890eb10020eec24,0x210010000111,[.raw 2 0x3df7fd5 32 0x1300232381937323637343232322b0427161d0a1a0a132a120c11021001d21b]⟩,⟨2,0x261c57e98d6b1075788a,0x210010001111,[.raw 2 0x3df7f55 35 0x132013101300664376436192f192b022a0327019624281d0a170a130a122811029319]⟩,⟨2,0xc313e39b3d9fc4f4428,0x110021000111,[.raw 2 0x35fdfd5 25 0x1300206040f370f320a310a24021d02180217021402121413]⟩,⟨2,0x6790fa7aafa7e6a0c7a,0x110010000112,[.raw 2 0x35f7fd7 19 0x130020a310a24011d011b0118011401120a0f]⟩,⟨2,0x17526d667be0f9bfb95c,0x120010000111,[.raw 2 0x37f7fd5 34 0x1300202f73801af376436643402f73104290727042601962001961d01e61406d217]⟩,⟨2,0x1a9d4b02775f7418bee2,0x110101020011,[.raw 2 0x35ddff5 29 0xa3805360a30052b0a24021e061d02190a011413013701320131020208]⟩,⟨2,0x952f767528903b1d782,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x38503e9a4e222239f46,0x110101020101,[.raw 2 0x35ddfdd 35 0x14380f37053614330a311e30052e0f2b0220061d0a1b020e1e19013701320131020108]⟩,⟨2,0x16c1fe7a1e22f991db2,0x1001010121010,[.raw 2 0x1f77777 35 0x1370132013102010814380f37053614330a311e30052e0f2b0220061d0a1b020e1e19]⟩,⟨2,0xa27ceefb0b597762f9e,0x100101211001,[.raw 2 0x37ddd7d 12 0x131012c012b022408013502]⟩,⟨2,0x3e08a29647aa78b4f98,0x1021010100110,[.raw 2 0x1f777d7 10 0x135020138012c012b06]⟩,⟨2,0x2a651800b4295a23462,0x210110001110,[.raw 2 0x3dd7f57 27 0x132023c3628312330052f192d052b012a0821021b02130a125f17]⟩,⟨2,0x521d6c5ca200c626dd0,0x1021001110001,[.raw 2 0x1f7d5fd 25 0x5380a3705350f310530052f052e0220041d04151415013202]⟩,⟨2,0xa7030605edb750ed44e,0x1201001110001,[.raw 2 0x1f7d5fd 27 0x3c3628312330052f192d052b012a0821021b02130a125f17013202]⟩,⟨2,0x1377bed8121865880c50,0x1011010200110,[.raw 2 0x1d77fd7 12 0x135020131012c012b022408]⟩,⟨2,0x292487326fb1a991934,0x110110200100,[.raw 2 0x35d7fdf 32 0x4f13702933003c22e0b2a042902de246e206e1f461b281805d5150131020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7800.length) := [(0x44502d9c52d4686ebebc,12,33),(0x70a84f7626677020df0,13,50),(0x6c482c9b19ddd3c8fae,13,56),(0xd3bec93b093bcccd5ac,14,14),(0x3495ae0587e62a9ce44,14,18),(0x5f0a425433d2105c11e,14,39),(0x67e809c00d54377116c,14,50),(0xcdb6a3fc2e784fd7e04,15,50),(0x19e8343583f7bfe28a78,16,22),(0x2f67db9424d014840868,16,26),(0x2a998569c8e39bf78b90,16,29),(0x24da94ffe48331758370,16,33),(0x495b6d60266ebf0efca6,17,43),(0x25831884b8b7746b94f8,17,54),(0x458877542631cf16b51e,17,56),(0x2db026e8e8e05ba5534,18,33),(0x2104898d48bed202b794,18,48),(0x26015a4d49ed68c538c,18,56),(0x2db376146c21bf845cc,19,29),(0x6968c968fe2451ce1bc,19,33),(0xb0bd62ebfb2a59f334,19,39),(0x4eb9181b05e1b12b3aa8,19,53),(0xca79231cff89077c0c72,19,54),(0x833cbf46f30714fee82,20,39),(0x3b02c17f10109ee5a6e,20,54),(0x7fa2b183c448cd18ace0,20,55),(0x292101b36ca2226675d0,22,25),(0x48856baf3a06e1b877ec,22,48),(0xae812ef1ef5e942d4aa,22,54),(0x1e001bb53051ae2bedea,22,55),(0xdc9170295cf7c4b2a7c,24,24),(0x3de5d0a75e8c5fb3e80,24,51),(0x2388a6b9b60e1c5afd6,24,52),(0x43e0d07b4945de35caa4,24,55),(0x4955881c403ffd3b7778,25,27),(0x7155ec7f9ba1151cf8d8,26,54),(0x410247e53d5047231348,26,55),(0x2df9359b23a8bdb660da,26,56),(0xa2752858713837e524e,27,39),(0x2e625bf3bb51741512e,27,44),(0x23c5bc4ce5ada44d2b62,27,55),(0x38b41a465ab1bdbf3af8,29,29),(0x85f44ed81541b57c74,29,39),(0x1968ef69161db65092,29,41),(0x355e5234e48afc8b962,29,42),(0xbd74d3f2064f0f10132,29,46),(0x129bd008d202ce2d90e0,29,47),(0x37f862b48fcc06b4fb0a,31,48),(0x47f71099c52dc4d0d658,31,55),(0x6c482c9b19ddd3c8fae,32,46),(0xbd11eccfa3e897f017c,33,47),(0x17e5bb966baa60e068aa,33,50),(0x21b8bf0ae34f894b8592,36,39),(0x87fe4b9708fdc20d73c,36,42),(0x934bdeb785e5e7df520,38,46),(0x5ea902013c398fb5d55,38,49),(0xbc9fa8046683b81a51c,39,46),(0xc94c64da62b68c3747e,39,48),(0xe0085d386f4466307c1,39,51),(0x4042bed3123949ce8ca,39,56),(0x504f6ff19381588d6bc,40,48),(0x7235b5f67524e95e47,40,56),(0x58a9fb5256be6c2c926,41,46),(0x15334e27f011d6137031,41,49),(0xbf12b37d9b049199474,41,56),(0x46f5a9d8b15753e8245,42,46),(0xbcc186da4e4c7d9a22f,42,48)]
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
theorem conclusion : AffineWireTree.Solves t7800 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7800

namespace W113Vega13.C00.N7806
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7806
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7806.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2e444,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,27882,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x39bef,0x110101001112,[.raw 2 0x35ddf57 12 0x13401320131020608012d02]⟩,⟨2,26669,0x110101021110,[.raw 2 0x35ddf57 8 0x137020104012d02]⟩,⟨2,0x1bf92,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020133020904]⟩,⟨2,17112,0x110121001110,[.raw 2 0x35ddf57 8 0x132020604012d02]⟩,⟨2,79443,0x1000110121100,[.raw 2 0x1fd775f 14 0x1330132012d0601360131013006]⟩,⟨2,0x1d29e,0x110101021100,[.raw 2 0x35ddf5f 8 0x13702012d020104]⟩,⟨2,9415,0x1001010110002,[.raw 2 0x1f775ff 12 0x12d02013401320131020608]⟩,⟨2,0x2bcd4,0x1001010111002,[.raw 2 0x1f7757f 12 0x1320131012d060134020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7806.length) := [(19967,0,0),(39423,0,1),(38278,0,2),(38683,0,3),(38025,0,4),(39223,0,5),(38935,0,6),(39158,0,7),(38766,0,8),(40519,0,9),(39632,0,10),(39899,0,11),(38859,0,12),(19614,1,1),(39339,1,2),(39676,1,3),(38824,1,4),(39363,1,5),(38730,1,6),(39361,1,7),(39086,1,8),(39202,1,9),(39111,1,10),(39188,1,11),(0x6216b6,1,12),(0x19a11,1,35),(0x386628,1,43),(0x27324b,1,46),(0x2d201,1,48),(0x1428cd,1,53),(20383,2,2),(39511,2,3),(40493,2,4),(39505,2,5),(39493,2,6),(38658,2,7),(39713,2,8),(38102,2,9),(38728,2,10),(38101,2,11),(39223,2,12),(19038,3,3),(39846,3,4),(39208,3,5),(40096,3,6),(38359,3,7),(39374,3,8),(39395,3,9),(39411,3,10),(38960,3,11),(39168,3,12),(10248,3,24),(0x243f07,3,50),(0x2205ec,3,52),(0x1631db,3,53),(20132,4,4),(39370,4,5),(39556,4,6),(39393,4,7),(39818,4,8),(37965,4,9),(38679,4,10),(38378,4,11),(39572,4,12),(19658,5,5),(39128,5,6),(38941,5,7),(39204,5,8),(39121,5,9),(39097,5,10),(38936,5,11),(39062,5,12),(19498,6,6),(39855,6,7),(39437,6,8),(38272,6,9),(38893,6,10),(39026,6,11),(39552,6,12),(0x259751,6,57),(19496,7,7),(39187,7,8),(39492,7,9),(39500,7,10),(39513,7,11),(39333,7,12),(19726,8,8),(38617,8,9),(39030,8,10),(38847,8,11),(39396,8,12),(20065,9,9),(39465,9,10),(39952,9,11),(38835,9,12),(19686,10,10),(39623,10,11),(39169,10,12),(20023,11,11),(39186,11,12),(19729,12,12),(0x14e130,12,48),(0x3f3a30,12,49),(0x1333f9,12,50),(0x818b0,12,54),(6080,13,39),(31975,14,39),(0x59d76,14,52),(0x82344,14,57),(2491,15,39),(8201,18,54),(59216,20,43),(3552,20,46),(0x5394a,20,48),(18013,20,52),(0x3a3e4,20,55),(33718,21,39),(81837,24,36),(51877,24,39),(0xae187,24,46),(0x21678,24,50),(0x4dee6,24,51),(0x25471,24,52),(0x5623e,24,57),(56828,25,54),(9633,27,39),(0x2f91a,29,36),(0x2be55,29,52),(5333,30,39),(6491,31,39),(0x1f082,31,52),(0x5c0c5,31,57),(13639,32,39),(4193,33,39),(0x7420d,35,53),(12384,36,39),(0x15f751,36,49),(0xd98e3,36,51),(0xbd8b7,36,55),(45007,38,57),(18692,39,51),(70118,39,55),(0x125ae7,43,46),(0x1b55f5,43,49),(0x31638,43,53),(0xf47e5,44,51),(0x426ca,44,54),(0x6d2a5,44,57),(0x664ff,46,51),(0x12c94a,46,57),(0x43281,47,51),(0x3fa2d,47,54),(0x85da2,48,57),(0x2adb8,49,50),(31629,49,52),(0x153d34,49,53),(0xf5274,49,54),(0x6b4af,49,57),(0x31fbf,51,52),(0x6e8e8,51,53),(0xca6d2,51,55),(0xc1db3,52,52),(0x220e9d,52,55),(0xb9e8f,53,57),(0xc05e9,54,54),(0x249bb,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(33201,![2,-2,0,0,-2,-1,3,2,2,1,2,-4,-3]),(0x1bd56,![1,0,3,1,0,-4,1,-1,-1,1,0,1,2]),(107,![14,27,40,8,-19,30,-32,-38,-6,21,-7,-27,-33]),(157,![10,-16,2,40,-10,1,-28,24,-1,-16,-10,0,2]),(171,![34,3,-40,-10,-37,-6,-15,5,-17,36,14,28,-9])]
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
theorem conclusion : AffineWireTree.Solves t7806 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7806

namespace W113Vega13.C00.N7807
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7807
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7807.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x5fa83dcd7386194,0x110101021110,[.raw 2 0x35ddf57 8 0x137020104012d02]⟩,⟨2,0x91dedb86294d2a94,0x110101001112,[.raw 2 0x35ddf57 12 0x13401320131020608012d02]⟩,⟨2,0x6d2109d8dd82c0bc,0x1000110121100,[.raw 2 0x1fd775f 14 0x1330132012d0601360131013006]⟩,⟨2,0x37eb2d30e6868c54,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1330132012d06012c02]⟩,⟨2,0x48fe4e5f4c133cd0,0x110101020110,[.raw 2 0x35ddfd7 14 0x136013301300601320131012d06]⟩,⟨2,0x15ffb40ee9e26618,0x111001020011,[.raw 2 0x357dff5 14 0x136013101300601330132012d06]⟩,⟨2,0xfddf399366518fd8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x68a19e9ee4147188,0x110010000211,[.raw 2 0x35f7ff5 25 0x130020a390a3705340f331431041d021b0618041404112815]⟩,⟨2,0x98fa5c3ce3bf5f08,0x110010000112,[.raw 2 0x35f7fd7 19 0x13002053405330a31021d041702140212140f]⟩,⟨2,0x25731f67e2e6d24,0x110120001110,[.raw 2 0x35dff57 8 0x13202012d020604]⟩,⟨2,0x1493693954e90948,0x1001010110002,[.raw 2 0x1f775ff 12 0x12d02013401320131020608]⟩,⟨2,0x5c709593857bdc10,0x1001010111002,[.raw 2 0x1f7757f 12 0x1320131012d060134020604]⟩,⟨2,0x80c7d32b89e3a10,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020132020604]⟩,⟨2,0xc704a4c89ea85e2c,0x120101011001,[.raw 2 0x37ddd7d 10 0x1380201390135013406]⟩,⟨2,0x30ab32877805e3a8,0x110101011002,[.raw 2 0x35ddd7f 14 0x138020139013401320131012d0a]⟩,⟨2,0x17b0d36c6951fa4,0x1001010100112,[.raw 2 0x1f777d7 14 0x139013401320131012d0a013802]⟩,⟨2,0x21c494e14535518c,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x61440989585a18c,0x110101021100,[.raw 2 0x35ddf5f 8 0x13702012d020104]⟩,⟨2,0x7c568da3161837ec,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x284d003b89d8658,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201330132012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7807.length) := [(0x9d59de5ef63ea2c4c,1,43),(0x4bf810a7fe72323d0,3,13),(0xa64ac3d99c6c9b018,12,12),(0x379b16937a1ffe7c0,12,13),(0x77f85c61df9d64040,12,43),(0x321c47862737dd110,12,48),(0x7bd8997bc72bdb25c,12,50),(0x31777120af4335cc8,13,49),(0x24c9e90f1030bba4a,13,52),(0x750deedbfd7ac9c,14,39),(0xdb76651d815f8e70,14,52),(0x3b0389f5ac026bd84,16,49),(0x16abded48a56b19a8,16,50),(0x14daa176e257cf30,17,49),(0xbf4277514d70c890,17,52),(0x1e4407391290af9c,18,53),(0x777d3101a2921d7c,18,55),(0x1610266128fd39a0c,19,54),(0xa05fa98a72d70db0,20,36),(0x1148b692fde89ec30,21,36),(0xf6da77d18944e34,22,39),(0x7b78d7201301d9d0,23,36),(0x2e3bba07b5294d4b8,24,36),(0x1947816265fb8430,24,39),(0x33812b67b888a0d9c,24,46),(0x5730adeb0edabb6c,24,48),(0x1a375385fa9efb04,24,49),(0xd8b1dcd2cffbce08,24,50),(0x4d48bfe50c1391b8,25,25),(0x14a990994f8bac248,25,36),(0x1779532df1823e640,25,46),(0x19e9609911a64d7b0,25,57),(0x8d5cb25f93330d4,26,39),(0x57c3bd5f12d19878,26,49),(0x12967b1c265c7f7e8,29,51),(0x8558c0d9aa645f28,29,54),(0x35e4551b710a1080,30,36),(0x45c92efc9db685f50,32,36),(0x1a976801fa0eea956,33,52),(0x563b911f2ebc3fc82,35,52),(0x2960f3323c846daa4,36,44),(0x2a3e5f32ed1906184,36,53),(0x188f9ee545d74e2c,39,48),(0x68a256a723b3bce,39,50),(0x9423826e7477a5d9,39,52),(0x2b2d64f86d710836,39,53),(0x2984a32299f35298,39,54),(0x728fb01c7fd813d4,39,55),(0x6a62ca3d07657328,39,57),(0x2a5feb689266c5126,43,43),(0x27e1afbb62ec67732,43,46),(0x74d7882ad08136e88,43,49),(0xc83b21a25848d152,43,51),(0x25a54a47a78029a20,43,53),(0x4d3ce3e0955a1f02,43,54),(0x39f5dd1e9de1584a8,44,53),(0x23cd04f7ee6847452,44,57),(0x40fc6ad962a81901e,46,46),(0x1b000e13f06b15f3e,46,53),(0x6762549cf1842478,46,54),(0x900d3a9012c85d0a0,48,52),(0x46d5ebcde3d672110,49,53),(0x2dc108f78ec89aa56,49,54),(0x2a25964ffcb8fcfb8,50,50),(0x1a42fa1b6bc701c84,50,53),(0x2019b4be19f30f7c6,50,55),(0x4ef14afbe2fc9c1b,52,52),(0xbfc038b627da6f9c,52,54),(0x2e81c5a6254af0821,52,55),(0x1d18bff6aaa245b21,52,57),(0x4c01e47146e9ff2c,54,54),(0x59e890e97135df5e4,54,56)]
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
theorem conclusion : AffineWireTree.Solves t7807 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7807

namespace W113Vega13.C00.N7808
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7808
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7808.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xc1c42a5def83056dc,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1330132012d06012c02]⟩,⟨2,0xa1a3dd49b7efdf93e,0x1000110121100,[.raw 2 0x1fd775f 14 0x1330132012d0601360131013006]⟩,⟨2,0x1036d239d357b55ec0,0x110101000112,[.raw 2 0x35ddfd7 12 0x13402060401320131012d06]⟩,⟨2,0x1010008721a265964c,0x110101001112,[.raw 2 0x35ddf57 12 0x13401320131020608012d02]⟩,⟨2,0x22b192679f5fc8fd96,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xf737282df450d6b9c,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020132020604]⟩,⟨2,0x841c29d96b4ff1bee,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x72ac5c629b78b98f2,0x1001010110002,[.raw 2 0x1f775ff 12 0x12d02013401320131020608]⟩,⟨2,0xd70c97d2db77b8da8,0x1001010111002,[.raw 2 0x1f7757f 12 0x1320131012d060134020604]⟩,⟨2,0x13515d557d4ff91caa,0x2001010100110,[.raw 2 0x3f777d7 10 0x1380201320131012f06]⟩,⟨2,0x5ab9b698756dc13b8,0x1001010101120,[.raw 2 0x1f7775f 16 0x1380132013106013601310130022408]⟩,⟨2,0x30cf6389c01cf0f64,0x110121000110,[.raw 2 0x35ddfd7 16 0x1380137012c02240801320131012d06]⟩,⟨2,0x10f8092d90f529bda,0x110121001110,[.raw 2 0x35ddf57 8 0x132020604012d02]⟩,⟨2,0xe66c3bb81342bf24c,0x110010000211,[.raw 2 0x35f7ff5 23 0x13002053805370a330a31021d021b0218021402111413]⟩,⟨2,0x14c4d00b2ee8d20050,0x110010000112,[.raw 2 0x35f7fd7 19 0x13002053405330a31021d041702140212140f]⟩,⟨2,0x1c774e4859a221bccc,0x1001010101210,[.raw 2 0x1f77777 16 0x138013201310601370134012d020608]⟩,⟨2,0xdc35b8149033d091a,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0xc9051cf9b6e8f35d2,0x110101010021,[.raw 2 0x35dddfd 16 0x1360131013002240801380132013106]⟩,⟨2,0x1330735ebec866e12,0x110121010001,[.raw 2 0x35dddfd 16 0x137012d012c02240801380132013106]⟩,⟨2,0x179325942ed4a8f6bc,0x111001020011,[.raw 2 0x357dff5 14 0x136013101300601330132012d06]⟩,⟨2,0x57ff07dea8879c1b4,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201330132012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7808.length) := [(0x224eee60fca1a53b5c,3,16),(0x618290c9e37df96fb0,12,13),(0x56a8c3df3bf4b13d5c,12,16),(0x11bbb40758c204c7cc,12,26),(0x8caeacdca11999274,13,13),(0x7862a70fd3fec571b4,13,49),(0x4313a4e7bd20bf82c0,13,52),(0x58f391d82fbd757ec,14,39),(0x1de6abd7443d176e12,14,48),(0x5981901445ca1b4b64,14,50),(0x877c012124c35011e,15,46),(0x3b919daaf107e58e32,15,49),(0x36ae985d1481dea0ce,16,43),(0x28a191efbec6637038,16,52),(0x771d890c50e2645a70,16,55),(0x681fa41761d298892,17,52),(0xca86cfae448cc4d7e,17,56),(0x97f1ef55dbfc1409e,18,53),(0x1f52cea4046b8ec02a,19,47),(0xe9c9927d4b09028a6,19,49),(0x1db6c40c6b7d538b70,19,55),(0xf74943a5cd9e2576,20,39),(0x45ea26e3c8f7ea830,20,44),(0x24753b03949bc4b0a,22,39),(0x62524f18c5b8a4249c,22,48),(0x24b8a883f2ec75480e,22,50),(0x5113568edd53738d98,23,36),(0x1114a5f5d6a37ea8c0,23,46),(0xc50e817accb36c3a4,23,53),(0x13d50a97f82125c6fc,24,25),(0x3464ed583f66250fc,24,39),(0x4652100a8a72152c82,24,46),(0x512008b0dce34af52,24,56),(0x98aeb888e11536d58,25,29),(0x18f7d450a9048b155e,25,53),(0xb9d2e4580d11a1724,26,46),(0x3c5dad42ac9259b32a,26,49),(0xc37f47d013f961abf8,27,36),(0x290cf9a25fc30bca2,29,39),(0x10761090cdc85c6c56,29,44),(0x1cef51e568eb41b49a,29,47),(0x3ef18698f2ed1be9fc,29,54),(0x68b64044858f18340,30,49),(0xe0c70f3c2cf32e960,31,31),(0x50e798f00b4822ce68,32,46),(0x7ee5794abd5759d354,33,47),(0x2adfa272d22710e5fc,36,38),(0xc6c7143e715651fa8,36,40),(0x39017f5ed2b30c128,36,42),(0x440ad51255557d6e8,38,44),(0x2c6094d8e7f0da227,38,46),(0x56bcaa599375e5663,38,49),(0x42a209c8909bc21a8,38,56),(0x5f23b70ef1acbec2c,39,44),(0x9dfa660f80f7d612b,39,49),(0x98147a34bb9ed79c5,39,55),(0x2c1491261e9c1c82a,39,56),(0x2db6d1a7573100cec,40,44),(0x8e98743564f8770a3,40,49),(0x8eaf3c3ecc4fb0ade,40,53),(0x26c263764acacdb69,41,46),(0x2c7052e2956c6c28f,41,49),(0x266ce417cf0b428db,41,55),(0xb43e6363c6fb7be41,41,56),(0x207eb3d4187f37efa,42,56),(0x36913734a0ad81bede,43,43),(0x31a49fc025344a0eea,43,52),(0x1ed369cf364e1e9d53,43,53),(0xba47cb666b76efb080,47,48),(0x9df77c2328c53f5f7,54,54),(0x47c870f9f60787b27,56,56)]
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
theorem conclusion : AffineWireTree.Solves t7808 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7808

namespace W113Vega13.C00.N7809
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7809
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7809.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xa3d4305d645e6,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1330132012d06012c02]⟩,⟨2,0x71d0426cbe6446,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x40e23c1a01f05c,0x110101001112,[.raw 2 0x35ddf57 12 0x13401320131020608012d02]⟩,⟨2,0x5b49c1da21dc60,0x1001010110002,[.raw 2 0x1f775ff 12 0x12d02013401320131020608]⟩,⟨2,0x5760973f6c99a4,0x1001010111002,[.raw 2 0x1f7757f 14 0x1320131012d0601340133012c06]⟩,⟨2,0xc37b8f58a32e,0x1001101111200,[.raw 2 0x1f5d57f 8 0x133020904013002]⟩,⟨2,0x556d595d818fac,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020133020904]⟩,⟨2,0x4337a038c9addc,0x111001020011,[.raw 2 0x357dff5 14 0x136013101300601330132012d06]⟩,⟨2,0x284f7351368d7e,0x1000110121100,[.raw 2 0x1fd775f 14 0x1330132012d0601360131013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7809.length) := [(0x4dd7f03b972f088,1,12),(0x16a2d51142f3c0a,1,49),(0x62a87a5175210d8,1,54),(0x6add97ace3eb35a,3,50),(0x597fea7f0ead650,12,12),(0xc2c2ec88ab06b48,12,48),(0x4da3e2db6343158,12,49),(0x2062ab78391fe5c,12,50),(0x63d3c27d77eeda6,12,54),(0x11e67aa74c93ff6,13,49),(0x343f9040af2352,13,51),(0xe64a572a72c4c,13,52),(0x75d2f000925cc,14,39),(0x34a6b296bab1e2,14,52),(0xe301fa4e56c790,16,49),(0x62ae6548743e34,17,52),(0xf145c5fdab57c,18,51),(0x4c56fef7558784,20,24),(0x322670adfbb2dc,20,31),(0x4c0fdbc05985c,20,39),(0xa02e3ba963ca0,20,47),(0x167ae2409737884,24,36),(0x13707417006310,24,39),(0x7df451e677fcb8,24,46),(0x2f394aa041c7b2,24,49),(0x16be8ae0b48274,24,52),(0xa06bd990a8f5ea,24,55),(0x12f3520fe338d60,25,46),(0x8777b4390dba0,25,53),(0x16ab2cdce5572fa,25,55),(0xde10b9d0649f6e,26,49),(0x41f42cbd828640,29,46),(0x5aabf19a5413b0,29,52),(0x19b524d3009878,29,53),(0x69916c6c4fb3d8,31,36),(0x2d0885b0ff85e,31,39),(0x8d6f09640be8e2,32,55),(0x204d2630695ac8,33,46),(0x44726236ee80e6,33,52),(0x13578ebedf18596,35,51),(0x47eef3e8414df72,35,53),(0x2c5948b5399815e,35,54),(0x17cf44d01950c20,35,55),(0x13b9bfaf4afe16,36,38),(0x1493b4aa8c18662,36,44),(0xafdf700eca48de,36,47),(0x308600b765b896a,36,53),(0x75d8e4de85987,39,47),(0x121cb08369f610,39,50),(0x1d00598f401559,39,51),(0x161646cd4765df1,43,43),(0x2750effc62b9480,43,46),(0x1ec0cd56d173a2b,43,49),(0xe0808c70bc539b,43,50),(0x4445c8bd9301b7d,43,51),(0x161646cd4765df1,43,53),(0xe7bf5fec009297,43,54),(0x342c8f38ed09013,43,55),(0x297ceb7952bdf80,46,48),(0x904919feff7a70,46,50),(0x1c373a73febe7da,46,53),(0x2eb3c904376725,46,54),(0x523827b86f3d66,47,47),(0x2844d549763dcaa,47,49),(0x2695cdb97b39c24,47,50),(0x9498f335ae6860,47,51),(0x9ed60738fa720b,47,52),(0x1370a094dccd92,47,53),(0x6cd6693dc43e793,48,50),(0x15cc29cdfa11d9a,48,51),(0x162a769c4d05d16,48,52),(0x65d8d6646a5b61,48,54),(0x484640fe62ee540,48,55),(0x3d10d2592c913ed,49,50),(0x7f02b2e8820484,49,51),(0x256bd450c6afc9a,49,53),(0x9820c21d05ceb1,49,55),(0x6ab2e37b12c1c3,51,55),(0x731f54ebf6a1d,52,52),(0x126c719465d6445,52,54),(0x1364a437c075b4d,53,54),(0x1471653f284c58e,53,55),(0x11e7b3c4e62ba3b,54,54)]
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
theorem conclusion : AffineWireTree.Solves t7809 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7809

namespace W113Vega13.C00.N7812
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7812
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7812.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x173d56e909d4f6c3fd70,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020133020904]⟩,⟨2,0x305df46d5c5e193b0b67c,0x110010000112,[.raw 2 0x35f7fd7 19 0x13002053405330a31021d041702140212140f]⟩,⟨2,0x69abfc9d7cac43273cf8,0x110101001112,[.raw 2 0x35ddf57 12 0x13401320131020608012d02]⟩,⟨2,0x1c539d54cf0b88983eaa0,0x111021000011,[.raw 2 0x357dff5 21 0x12c0205380536053305320a2402190618020f1411]⟩,⟨2,0x20f0ad7cc36ab8222ac80,0x1001010121100,[.raw 2 0x1f7775f 19 0x13701320131061e3801293c240a210c1d550b]⟩,⟨2,0xbcb95764b19b6d5ebd74,0x110121000011,[.raw 2 0x35ddff5 12 0x12c02240401370132013106]⟩,⟨2,0x5682f829579b11dd0780,0x111001020011,[.raw 2 0x357dff5 23 0x13802090405380536053305320a2402190618020f1411]⟩,⟨2,0x7b7a2e8fff783fa3477c,0x110001021011,[.raw 2 0x35fdf75 29 0x138013201310601963732343233012a042932240a1d141b5018029313]⟩,⟨2,0x5b06af31f57cadab8c88,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x14ae7129679577929e944,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x52478cba0b9c09cd2ee0,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b024b3801e13664350128092764246e1d321932150a1401fa15]⟩,⟨2,0x1ad58c5a755865298c004,0x1000120111100,[.raw 2 0x1fdf55f 21 0x5380536053305320a2402190618020f1411012c02]⟩,⟨2,0x7c09920cd1683167dc25c,0x110001010012,[.raw 2 0x35fddf7 17 0x138020536011d011b011801140112050d]⟩,⟨2,0x1529a6787d3fcb2fe5140,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0xb1c7cccc9d9c9f1d7508,0x1001010111002,[.raw 2 0x1f7757f 12 0x1320131012d060134020604]⟩,⟨2,0xd430ce1bd75e5029ac64,0x120100000111,[.raw 2 0x37dffd5 8 0x134020135020604]⟩,⟨2,0xa39b800c25f5f4dda668,0x1000110121100,[.raw 2 0x1fd775f 23 0x5380536053305320a2402190618020f14110138020904]⟩,⟨2,0x5480b1376d2f4c1405e0,0x1001010101102,[.raw 2 0x1f7775f 17 0x1360209041e3801293c240a210c1d550b]⟩,⟨2,0x4e1ce8536159abffd9b4,0x110120001110,[.raw 2 0x35dff57 8 0x13202012d020604]⟩,⟨2,0x1050d9300ff34b40cf26c,0x110121001110,[.raw 2 0x35ddf57 8 0x132020604012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7812.length) := [(0x1d256b9b9a9726f393874,3,40),(0x1d396213ec2753e34e4c8,13,14),(0x1f4768f81e7af6837d638,13,18),(0x1aba39b879f22c3fbfc90,13,49),(0xc23803ee3039b41eedc0,14,14),(0x3203d1e8f260ff7a80d0,14,39),(0x1aba39b879f22c3fbfc90,14,52),(0x373c6da8c96d8d3fb69f8,14,56),(0x3975b127a4d7482dd0718,15,52),(0x1c7216bf9cb6f6459bea8,15,54),(0x5295956eb17a894c7d8,16,17),(0x1fba63589eef245e1d78,16,18),(0x21aa7df230713949d0330,16,56),(0x4caaf67f9bcc29a54c00,17,18),(0x41e5022d09ed7b44d8c4,17,39),(0x85ed599c44492d0ae61a8,17,43),(0x3c2937ebe0b2723bdd08,17,52),(0xb28cc65df0147e56c908,18,22),(0x1c5d41931aa3f35eae250,18,26),(0x3190488e1049f34f8c598,18,33),(0x2490e1f76b6757fcdf498,18,53),(0xa92a1d65724cc73110708,18,56),(0x12e85293849f1f838cfd0,19,52),(0x3d1e871da6ea00fef718,20,25),(0x3719c90fe3f4e97dcc678,20,43),(0x1a22abc534538c1032880,20,44),(0x9eafebe4872634ffefc8,21,25),(0x1d11f701d60d248b7a98,21,39),(0x4066dc746293555a8bb08,21,44),(0x3356d924c7f4cab434a58,21,50),(0x86d26886e36b919f82f0,22,39),(0xa10a201420db44603a4,22,43),(0xdccaa3f35fef0d166340,22,50),(0xd2e642d0245126d4d9070,22,54),(0x7aed31573382138fd5e0,23,23),(0x75824bd5430384cee3f0,23,29),(0x31a2b6ce71273112592b0,24,24),(0x196f0c6823043a8a58708,24,25),(0x619aa21742403983556,24,38),(0x509684d1d1d975bf9b78,24,40),(0x4a1e5325bd9a833d0f9c,24,42),(0x332e3bf55366f3cf0b44,25,42),(0x53f393a781657b7f398,26,39),(0x852d6f3866ca67c73c144,26,54),(0xf51b7c3afe8fb94df5c,28,39),(0x25fc6d460daf8d72a61c,29,38),(0x1b3b9ddac03c2c70aec,29,39),(0x71363c84f7a558b182cc,29,40),(0x7f35892b7bccef4a27d8,29,41),(0x210ae3541cc51d9432e0,29,42),(0x696267e44f2d31b1cd10,31,31),(0x1d0099777e2398826cd8c,31,46),(0xfa8a82b6c5ef8e84dd90,33,39),(0x666502197c7ae1d3edbf0,33,52),(0x8ea475a91b1d1e48d90e4,33,54),(0xd2a54b84761f988f33b2,36,38),(0x875a3ef5d7d5c59dfc90,36,40),(0x870e3b17749f53e6a2d,38,39),(0x1ec43899d614ad73b43cd,38,54),(0x9583aa8e5252a02c5d2,39,39),(0x1650939aca1003a5e42e,39,41),(0x2455c2c3d1114034fba,39,42),(0x30d0eed0e401079e6896,40,50),(0x962be783d2f13c5536dc,40,51),(0xd3dae53da017e3cc0930,41,46),(0x1b3406cbbacfb609d90ba,41,49),(0x17ec00c1f06f0795d035a,41,54),(0x3afd9de787d2087e18a8,42,50),(0x3e19e68995214f7dca1c,42,52)]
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
theorem conclusion : AffineWireTree.Solves t7812 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7812

namespace W113Vega13.C00.N7815
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7815
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7815.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4e3f811c4dae0d9eb1b958,0x110101001112,[.raw 2 0x35ddf57 14 0x13a013801340133012c0a012d02]⟩,⟨2,0x93357bb637d9519abb880,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020133020904]⟩,⟨2,0x3d0d797115f82e55c5f190,0x110010000112,[.raw 2 0x35f7fd7 19 0x13002053405330a31021d041702140212140f]⟩,⟨2,0x8b2da720c722f7d7abce0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x7061b0cc2fb35d3babea08,0x1001010121100,[.raw 2 0x1f7775f 25 0x13a0138013706053a05340532052f0a240220041d04191411]⟩,⟨2,0x55a8ef80fc1b3db9f05398,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4ed2394b4ee98e33a13250,0x1000120111100,[.raw 2 0x1fdf55f 23 0x53a0537053605330532142402190618020f1913012c02]⟩,⟨2,0x5f580ca4c7034b905a4c68,0x111021000011,[.raw 2 0x357dff5 23 0x12c02053a0537053605330532142402190618020f1913]⟩,⟨2,0x347958fa5b2ebb0767be50,0x110120001110,[.raw 2 0x35dff57 10 0x132020133012d012c06]⟩,⟨2,0x1d84d5fb76cddc560c6cd8,0x1001210101100,[.raw 2 0x1f7775f 21 0x13802053a05340532052f0a240220041d04191411]⟩,⟨2,0x1dbf5e80c40f79959d2aa8,0x1001010110002,[.raw 2 0x1f775ff 14 0x12d02013a013801340133012c0a]⟩,⟨2,0x5022753ebf8de92d47bcf8,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x128433d4d392546e78be10,0x110101021100,[.raw 2 0x35ddf5f 8 0x13902012d020104]⟩,⟨2,0x1073beab78e7c04f9613e8,0x110021010011,[.raw 2 0x35fddf5 12 0x13a0137012c022408013802]⟩,⟨2,0xa4f1bc8a88fcecfe39b828,0x110201010011,[.raw 2 0x35fddf5 21 0x53a05340532052f0a240220041d04191411013802]⟩,⟨2,0x22f414ccf94b1f09ee54c0,0x1001010210011,[.raw 2 0x1f77df5 12 0x12d0201040133012e012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7815.length) := [(0x1a097ef387f0db4afd9eb60,12,13),(0x786021cda56a9382f55620,12,17),(0x11ef5a1d2138ddb45a71ce,13,39),(0x15cc1b970499f8e70d495a0,13,52),(0x6b7b4876eed426c915d480,13,54),(0xb6a6925fb6e7d90d5185a,14,39),(0xce6550783bea5a2db0518,14,52),(0x107440db36effd7291bba08,14,54),(0x1d65d106a76973cdcb25080,14,58),(0xbf0387c78fafcec206cb0,15,52),(0x1ee3d1febd4d6670d7a780,16,43),(0x13fbbeb1230e1d365ba2b20,16,46),(0x2aa457445ff006def76f8,16,51),(0xf8b7d8ce77aa29fee933b8,16,58),(0x1133a9d704a9ef42296c970,17,52),(0x8049e5b3f53edaf12a17f0,18,51),(0x3c3010e6d2b549c17aab10,18,53),(0x2010abb8659de10445aba0,18,55),(0x1bd89b48958d47c2a301c68,18,58),(0x6d07eb28265cd7309a5188,19,43),(0x47e2fbdda370569db2bf18,19,52),(0x37ec15005f505544765ea8,19,55),(0xc222628130000f1a21080,19,58),(0x2c7dd85b4431672c95aef20,20,36),(0x57a38a6f89afa181aefbe,20,39),(0x30d7da4153a78d6f1fa678,20,43),(0x18566c953f5331ac3f0bbd8,20,54),(0x204021da97778937ea9d00,20,57),(0x472036e33fffce6a6dcb2,21,39),(0x42696b6682c7a62f08dd40,21,44),(0x237b9893acc0d8ad5a53c0,21,50),(0x1129e709d45b56fbaa9260,21,54),(0xc0d41081428a02f10b7d8,22,50),(0xb14799e821a6c917b2740,22,58),(0x2063521ed93d8c4469beb0,24,24),(0x6efbc4c07c44c8b11c612,24,39),(0x5bc811f06ad49c241a22e8,24,46),(0x5ec5e9cb30fa506a7d47a8,24,47),(0x87739309a081efc001fb20,25,25),(0x9e8087987c564433978fe,25,39),(0x344349ee0f9436227e678,26,39),(0xd0b814d6e9a909744b16a0,26,54),(0xdaf1f0f8aa742da43eff8,27,39),(0xd54d03913d0ffb45c55590,28,36),(0x286a9389332855272f8500,29,29),(0x13b17f79e9d7dd06454fb0,29,39),(0xa4edc1945d5dc1152e258,29,40),(0x99bcb3aa455ca0ed7de1e8,30,46),(0x7e82fcca531e5929ee3678,30,49),(0x6a12b841ef46c6bc7b6af8,30,52),(0xcc3287e215cda787bf538,31,52),(0x841f0dbbf1c181eada14c0,31,54),(0x41a5e8fee3b0510b546b08,32,46),(0x7b01416c188c71728ec580,32,51),(0x5844bd6a4561765b8fea48,32,58),(0x8ec57d951a29e34c45ce20,33,36),(0x5b34323caa3c595086176,33,39),(0x150082929bc9030053cba8,33,47),(0xe06649ae5c8c5cba35af90,33,52),(0x4e9fec19f41b4ec5e8c818,33,54),(0x152a488a0f0c96b642ce8a8,33,58),(0x36bfed09cc4674b86aa40,38,49),(0x274064f9ab12e495cf0884,38,54),(0x46888956c059c17ceb9004,38,56),(0x1c5e85c06715cbf9ba3f5,39,39),(0x18eb88bd66bfb1f111b5ca,39,55),(0x1e2020f323992b9938d537,39,57),(0x1261a4e0579418cee8b7c,40,53),(0x1929f9400171de4cae1630,40,57),(0x3c192a9af2fe10ffe3c6c0,41,49),(0x5c7d300d704242395adbc,41,58),(0x2489846c07142c596d8168,42,52),(0x8c78509fd1344e66da8f4,42,58),(0x728ce82c2f4ab1a5974cdc,44,44),(0x18b3f1ec9e304ca5dee5c,47,47),(0xa245ed4281b0e1a53f619c,47,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t7815 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7815

namespace W113Vega13.C00.N7818
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7818
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7818.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x14b10d1b8eb16845e14c,0x1000120111100,[.raw 2 0x1fdf55f 23 0xf3c05370535052b0a24042102190218020d1413012c02]⟩,⟨2,0x63fcfe71a78fc69183e4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x7c0dd044853d589f0f6,0x110101001112,[.raw 2 0x35ddf57 12 0x13401320131020608012d02]⟩,⟨2,0x67f7303603d3a289d1ec,0x1000210101100,[.raw 2 0x1ff775f 22 0x13c02012a01290128012701261421461d141a01af11]⟩,⟨2,0x1c5f9e44c8a1d1b28dd4,0x110101021110,[.raw 2 0x35ddf57 8 0x139020104012d02]⟩,⟨2,0x3b285e76136fe567c8c,0x1000120101110,[.raw 2 0x1fdf757 12 0x13c0201040139012d012c06]⟩,⟨2,0x1a8d2303f64534cff56a,0x1001010110200,[.raw 2 0x1f775ff 12 0x13702013401320131020608]⟩,⟨2,0x18f8b8423869ef194aea,0x1001010111002,[.raw 2 0x1f7757f 12 0x1320131012d060134020604]⟩,⟨2,0x1c8825fd23e9613ef7fc,0x110101021100,[.raw 2 0x35ddf5f 8 0x13902012d020104]⟩,⟨2,0x32b993fc7af7549fa9f0,0x110101000112,[.raw 2 0x35ddfd7 12 0x13402060401320131012d06]⟩,⟨2,0x1b1db3e7015bd8915e70,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x15424339fd60ec55ee38,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020133020904]⟩,⟨2,0x25425b5ca4c6061f5fbe,0x110010000112,[.raw 2 0x35f7fd7 19 0x13002053405330a31021d041702140212140f]⟩,⟨2,0xe5a1f2c5b50b2c0d930,0x110101011210,[.raw 2 0x35ddd77 19 0x139020104013a0137013601340131012c020d]⟩,⟨2,0x18a87d3baa109b9f270,0x1000010101112,[.raw 2 0x1ff7757 27 0x136020104013a0339013801360131012f012e022d022c021d0515]⟩,⟨2,0x3a1270f953479cc430e,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x902652882142b2eaf04,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x76435d1b45e70b1a364,0x111021010001,[.raw 2 0x357ddfd 12 0x139012d012c06013c020104]⟩,⟨2,0x691614624108beafb74,0x111001010211,[.raw 2 0x357ddf5 16 0x139013701340131012c02010c013c02]⟩,⟨2,0xefc458a24318bc6a1ea,0x111021010011,[.raw 2 0x357ddf5 29 0x539053505300f2c052b0220021f041d021a04190218040d1919013c02]⟩,⟨2,0x8a35d7b84e359d79e52,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013c02]⟩,⟨2,0xe8ed85cb68e3f16c8c,0x1001010110012,[.raw 2 0x1f775f7 16 0x12d020104013c013901340131012c0a]⟩,⟨2,0x333ab3f585c2ddec06a2,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,0x16289b5a3cb457d9568a,0x1001010120011,[.raw 2 0x1f777f5 8 0x12d020104013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7818.length) := [(0xd9b0a2e01f3aaa0162d0,3,13),(0x1b1ae7ea1ebfeecd3410,3,40),(0x3dac96cf5e74b689f664,12,13),(0x90aac82bf7b43fc8a080,12,16),(0x2faa65d7e95ec6db7f2e,13,48),(0x12979754dd3870e8d8f7c,13,49),(0x82bee044b09182e91ed6,13,54),(0x24f1ecdd76cdc0c7e1c0,14,14),(0x98bc6b071dabbe894a8,14,39),(0xdc40e8ccd304fc23220e,14,50),(0x12ac959ddc1d28449cf88,14,52),(0x6aeb180f6ad66378cc84,16,50),(0xa8c681be642995e1834,17,35),(0x9aaf9bb30fd2db4b051c,17,46),(0x1890e26dadd6bffea672,17,53),(0x2a575ce74e20db370928,18,50),(0x49dad394746e0c536bac,18,53),(0x51cdac3f9d15ed55f0b8,19,43),(0x5f111e210574740fc4c,19,55),(0x5ac9c1d3c4ce6124068,20,39),(0x5487c106830fec96d9a8,20,43),(0x9e779ecbf4a94ed42a16,20,54),(0x4681bb0a21a3d223b098,21,29),(0x1ea780351def46c82f8,21,39),(0x4f01c578a55b5fef042,22,39),(0x129fd08b9d7f78bdaa26,22,49),(0xe9d940014c4a58a8ad1a,22,50),(0x3e94b3e813f02cc68bc,24,39),(0x6a75ef385ef906b1fa6,24,44),(0x52fccee9bcec810583d0,24,46),(0xe89f6c6910774cf5e74,25,25),(0xf544513b1cd580aebd0,25,39),(0x106f9dfe7c5b4216b1c,25,58),(0x62d90fb26eed1ba6c794,26,43),(0x1300a909bfd6983696c0a,26,49),(0x8f739b1cd65c1f057c12,26,52),(0x32b0cc7c58011812f690,27,29),(0x305828109eb55c070316,27,49),(0x1438d9533f280a369b48,28,29),(0x8a7f434a2a7514c0bf0c,29,29),(0x2f00885ce4ef960cdb48,29,32),(0x960baa83071a00f9036,29,39),(0x77ea31c4a92e0d195a54,29,43),(0x1fa46f0fee73d4ec19f8,29,55),(0x4e6193dbca952b390ee,31,54),(0x1d211e1b2095aa1b4888,31,60),(0x336c35385e11d191296,32,43),(0x13d6d4854e9d712dc4152,32,46),(0x533af7590d7a138ef46,33,39),(0x6eed9598d8ca6fbf1b00,33,46),(0x5ccd47e892e35810ff8a,33,49),(0x7c428392f8a06d5396d0,33,52),(0x16f5b36a8c0b5e54e41,38,46),(0x8181d31e1f90b82cb93,38,49),(0x15631ed760a314ec0a5,38,52),(0x18dfe9754125e13eb85,39,51),(0xf58dc175958b78e34a,39,53),(0xdcc3519b2ac4b2bee18,39,55),(0x2933a90f3bff226c3b95,39,57),(0x14264177ca584de2bd1,40,49),(0x8217b8566838575b78e,40,54),(0xa5b7005cb3609aeaf20,40,60),(0x15c3dce7d3cb8afe2276,41,49),(0x1d936876d283a87b79ae,42,60),(0x1a27ae8ac48572d45508,43,43),(0x1ff4abb5bfbd1ce921685,47,57),(0xe2b6cc6bd0178a1b1e9b,59,59),(0x186c4d91daad4f6ca6fc,59,60)]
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
theorem conclusion : AffineWireTree.Solves t7818 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7818

namespace W113Vega13.C00.N7819
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7819
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7819.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xf0ba21ac85dc3a545e909c,0x110101001112,[.raw 2 0x35ddf57 12 0x13401320131020608012d02]⟩,⟨2,0x15a978d73b59eb376b06eb4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x8617bab2dbd787af4d2a60,0x110010001211,[.raw 2 0x35f7f75 14 0x13c0136013206013c013a013306]⟩,⟨2,0xa60a030696f675ad3b6edc,0x110010000112,[.raw 2 0x35f7fd7 19 0x13002053405330a31021d041702140212140f]⟩,⟨2,0x6823b78b29025243b9e274,0x1000110121100,[.raw 2 0x1fd775f 25 0x53605350a3305320530052b142402190618020d1915013c02]⟩,⟨2,0x35159dd22cf9ca5359d176,0x1002110101100,[.raw 2 0x1fd775f 6 0x13802013c02]⟩,⟨2,0x138d2fda570bb15f16efb6c,0x1020110101100,[.raw 2 0x1fd775f 8 0x13b020c04013c02]⟩,⟨2,0x1e67ff4dc0e9f6dd111ba4,0x111021000011,[.raw 2 0x357dff5 25 0x12c02053605350a3305320530052b142402190618020d1915]⟩,⟨2,0x7fb4539cadec950ad6bd8a,0x1001210100100,[.raw 2 0x1f777df 12 0x13a02013c01320131022408]⟩,⟨2,0xe8e445b6e3ff41c14adf48,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x1d3e545de3fc73751e700e,0x110101021100,[.raw 2 0x35ddf5f 8 0x13902012d020104]⟩,⟨2,0x28208f908e8c118ccc117e,0x110101021110,[.raw 2 0x35ddf57 10 0x13c0133013206012d02]⟩,⟨2,0x6069142c883a1453578102,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x3667c31f2494b5a51a66ae,0x110101011200,[.raw 2 0x35ddd7f 12 0x13902013c013a0136020108]⟩,⟨2,0x1273a9374f148a957a4b0c8,0x1001010101102,[.raw 2 0x1f7775f 12 0x13c0138013606013c022404]⟩,⟨2,0x99c74b07b6bf41168fea54,0x110201010011,[.raw 2 0x35fddf5 8 0x13c022404013802]⟩,⟨2,0x1718cee2e158e5c47372e0,0x110201011011,[.raw 2 0x35fdd75 12 0x13c01320131022408013a02]⟩,⟨2,0x124f21a7e61850f5135dd4,0x20110101100,[.raw 2 0x3fd775f 8 0x13b02013c020c04]⟩,⟨2,0x77c8a9afda485042b70f58,0x112001010011,[.raw 2 0x35fddf5 6 0x13c02013802]⟩,⟨2,0x5751b5f7ce11f5516fd0f6,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,0x4c94adb4f161482cbf781c,0x121001010011,[.raw 2 0x377ddf5 8 0x13c02013b020c04]⟩,⟨2,0x1a00a03bf511dfdc41e09c,0x111001020011,[.raw 2 0x357dff5 25 0x13c02053605350a3305320530052b142402190618020d1915]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7819.length) := [(0x2d1c9851ddc5e92ac4e95c,3,40),(0x39fdb87b51122d7553100f8,12,14),(0x3a12a25470e0e0c54264dc,12,16),(0xd0ec0cceeb3cdb78c9ad0,13,13),(0xb76707552929aab6efe280,13,14),(0x1474b2e0a5bcc748ee6b0d0,13,49),(0x6a76e268a3e5310169cda,14,39),(0x71937cb8bd90636bd55578,14,47),(0x46af0283d189a0ade007cbe,14,50),(0x1f7ba9ae46be4f312ab5110,15,49),(0xe2dfac8b1e35216afc7126,15,52),(0x3145be75d4ceebfaf11907e,15,54),(0x1a88ff5d80af7cb7362d88,16,17),(0x1c24907a1a880cc2b80f86,16,39),(0xc2bc4a1d1ec6d6e94e59bc,16,43),(0xcc9595b02c0097628db96c,16,52),(0x8e9398fc93185b6fc11d98,16,57),(0x18926444af9485ab7634fa0,17,43),(0xba97fa0439d648d613d9c4,18,53),(0x885508e189d8be9d801534,19,43),(0x463202ce6b9e9c1aad27b2,19,55),(0x467e1f372595f1e5537c8,20,39),(0x2427fbf51b9f249305ffd5c,20,43),(0x115e8d02b06c436d15210f2,20,44),(0x2ac593cfdd3af0e90483fa,21,39),(0x156f6e5139961639ff10d66,21,54),(0x15015d051b191f608c6d0e,22,39),(0x1971acd5e15cd75afa3bd12,22,50),(0x174a37085976b85c18c3d00,22,54),(0xa945bda7b2edf4f9da74d6,23,59),(0x213fe6354d47492cbc0ee0,24,25),(0x3a568cc798f2eea5c748d4,24,39),(0x24f9b8e040ab293e7dbfa9e,24,46),(0x2360abf27e9f15b696864be,24,49),(0x9072f2cf0df55229b86db8,25,25),(0x25b3812c75d1e948661e9d6,25,58),(0x1b4fa4efb00da649b4d5b4,25,59),(0x110ceae0d0acaa1a75d6312,26,43),(0x3eaa649e94a68426d09f00e,26,54),(0x134be535f56155f868b26c4,29,29),(0x165c54fce0df937b4d99dd2,29,44),(0x9910f5f357782c6d04863c,29,59),(0x3da7bd6175a4da2670d950,31,46),(0xa9181a730bc5cbb4e7d5c4,31,49),(0x1c338a0a15740e626a9d024,32,36),(0x1fb22f24838f52a198e88a,32,39),(0x2083d4a781820213e9d7d20,32,43),(0x2d011585891d778b3775b62,32,50),(0x151ba01a814c89d7dab8c50,32,51),(0x2427f6e1982848eb5d871c,33,39),(0xb7978fb7f974a491bb5504,33,47),(0xa516025bfd5c35faa6cfe,33,50),(0x23d62bfce809612043cfe1c,33,52),(0x1b1e81b3d8f9a39490759fe,33,54),(0x2027b857088afff5a4cb37,38,54),(0x16f3d7854ead01178361f,39,39),(0x40160b71f9c38496a69fa4,39,51),(0xb77d0d21a52733c6d5da7,39,52),(0x19a90442efdd6ef40fadea,39,55),(0x19ed20ca31d3f525bdd98d,40,49),(0x310f7897e182585cead82d,40,57),(0x11def77d4ad287ed6ce33f,41,46),(0x33e04ea40cc2d30aff25b8,41,49),(0x1f1a2447587bdacf2889e9,42,54),(0x3d64d0369224b0d6be140,43,51),(0xa64acc47fc343077a58754,47,50),(0xc18d6e85a11ab286327ac,47,57),(0x18cf391099c9435980da591,58,58),(0x256ab61274c5f6ab3530754,58,59),(0x24d070e6799a2adbbe91dbe,59,59)]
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
theorem conclusion : AffineWireTree.Solves t7819 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7819

namespace W113Vega13.C00.N7820
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7820
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7820.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3f84e9ce8d1f9e17ada17d4,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0203040134020604]⟩,⟨2,0x1694769b3d75f79ad4ead9a0,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201340206020306]⟩,⟨2,0xfa61ed91702f7664b123a2,0x110101021110,[.raw 2 0x35ddf57 8 0x139020104012d02]⟩,⟨2,0xf0ad9d1c0bdcc1712a0b3e,0x110101001112,[.raw 2 0x35ddf57 10 0x1340206020306012d02]⟩,⟨2,0x194ba3aac797e00cee4ee0ec,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0xa29dfb6948328895ef68b2c,0x1000120111100,[.raw 2 0x1fdf55f 25 0x53605350a3305320530052b142402190618020d1915012c02]⟩,⟨2,0x54f572633a24867bed072f6,0x110101021100,[.raw 2 0x35ddf5f 8 0x13902012d020104]⟩,⟨2,0x6b5e5ed1b1cf6a7fdfdc740,0x110101011200,[.raw 2 0x35ddd7f 12 0x13902013a01310130020108]⟩,⟨2,0x118365fcebf8c14d703f1816,0x110101000112,[.raw 2 0x35ddfd7 10 0x134020604012d020304]⟩,⟨2,0x10dfdb056eba3e2a35ac7a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xb18dc5275522927de5b09a2,0x1001010111200,[.raw 2 0x1f7757f 10 0x1370203040134020604]⟩,⟨2,0x173e58e5a92dfb73f1791190,0x1201001010011,[.raw 2 0x1f7ddf5 27 0x13b02053a05360f3214301e2e0a2d052c012804200a1e08184117]⟩,⟨2,0x3693cf3609932bc5863c634,0x1200100111100,[.raw 2 0x1fdf55f 31 0xa3b013703360235013404330132032f052e082b022402180210101b012c02]⟩,⟨2,0xb0f6fe51c8d78be978aa5a6,0x110010000112,[.raw 2 0x35f7fd7 19 0x13002053405330a31021d041702140212140f]⟩,⟨2,0xfa931b5f198b9a950c3fe14,0x110001011211,[.raw 2 0x35fdd75 12 0x13901310130020108013a02]⟩,⟨2,0x1757b4f22e688b9d33806d4,0x110120001110,[.raw 2 0x35dff57 30 0x13202233a32390a371e361e310f2f232d232c01280620041b2a19018719]⟩,⟨2,0x25b80e3fa6423ad48dc4210,0x110210001110,[.raw 2 0x35f7f57 23 0x132020a3a053405330a31052f052e041d041902171413]⟩,⟨2,0xddeb0e63677c0e77acfa6a8,0x210110101100,[.raw 2 0x3dd775f 27 0x53a05360f3214301e2e0a2d052c012804200a1e08184117013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7820.length) := [(0x703e50823658fdfedc1885f0,13,49),(0x100269a318ddcc9d81e375a0,13,54),(0x743ee3d5cceebb2e84b75f48,14,52),(0x140e59fa1d460e888ae6128e,14,53),(0xd4b3bc9a5ff7272468dd87a,15,46),(0x7b631d901d86a1306bb597e,16,51),(0x3fb26c941e811b4cab0604,17,29),(0x2cdcbe56d56861db6a40468e,17,53),(0x345d1e26b9f2a9e5f5dcd450,17,59),(0x73a71711d400d97c2b8a252,18,51),(0x1e328ed57cbffba676b288c4,18,53),(0x1822cdd7724b0c850fcc67a6,19,46),(0x2a58cb3f9ddd57dcb7e7e40,20,39),(0x1944cec8b37fd0e1c1699550,20,52),(0xf9bb6fe61204776174f8fd8,20,54),(0xdfeb994c96fa388bac8ba02,20,58),(0x4483ed2d63128230490cd290,20,59),(0x8eac0933225235f9a937af4,21,50),(0x66cbc412fbb3db54ee7fb16,22,47),(0x33546cba67acdba135841726,22,50),(0x2e98876d9cd9ef4081869988,22,53),(0x336483f1bb521d2d84070514,22,59),(0x287088585fc10577d0757c44,24,46),(0x549bbac5c3f473d2ad160dba,24,49),(0x6b4c81799c54279667831170,24,52),(0x12544fdaec095fa8a29d7674,25,25),(0x79cc0f643c115d522dacb4a,25,39),(0x278eaef432c3160a206cf176,25,44),(0x4750d90e0b4f3c5bda48e288,25,46),(0x261f8842be71bf4b2333b62,25,49),(0x134613e44bec051edc776954,25,58),(0x715743d234c5967045bc442,26,46),(0xcab4069252c5b228164d528,26,49),(0x60d7a4e4e096c2e1e6454c4,26,51),(0xd347319415e621e98572e08,26,53),(0x9f2a06bbe8c9bef1c17875c,26,54),(0x101f2a57e6601f974632b67c,29,29),(0x9fafbf21e1ee5492c99cc0,29,32),(0xb0779d3882ce033d0a0cde,29,38),(0x15e3833dc0a77bcba0d60ce,29,39),(0x11ff38ef79c0e3e32d1593d0,29,47),(0x2b3380265c00879606a0f4b2,29,51),(0xa029186cffd056ad16bd770,29,58),(0x4683bc5079dfadc4bb641866,30,46),(0x35411b614dd692f54aca582a,31,44),(0x1cf6ab55ccc62b4a730c2d40,31,54),(0x4ccb16fd9bb8763cb7772be,32,43),(0x9fc854c573af1f660275cce,33,46),(0x2ea0bc38f3d7a945e362c9c6,33,47),(0x206101eeb3e89d4ef27d284,33,53),(0x3d6b9a2557aad4e885fae1d4,33,57),(0x18214f0090c539977306dbc8,33,59),(0x2e711afd09ecf8e1e80a08e,36,40),(0x23004b6269c8ae4e81e2cee,36,42),(0x1ca2c6bb0d158a28a4735b,39,39),(0x5f52c1f924e8ab033c0865,39,44),(0x5b215bdf80427473b0c7caa,39,48),(0x84c4d405949f8537e3e0095,39,50),(0x24b161451725a6d51e68c47,39,55),(0x1124eec5e453250067025c4d,39,57),(0x77a7eadca1fc9f75ef7441b,39,58),(0x243c06e8b8407924a1bdd21,40,53),(0xccf586372c45646a28b949,41,46),(0x424cda1783f77189e700bd9,41,49),(0x21a84cabae286b6e141c7e2,41,54),(0x3444d3b6e94b0a374c7a344f,43,43),(0x221872f20a88590387b2b13,43,51),(0x4b980354e968b8404a962e8d,44,44),(0x2ddf71d9de3a4323e5652805,47,50),(0x268d2f33ff456471a83abdb,47,52),(0x246f987b9e1acc4b7f6f000c,47,59),(0x2235bfac39e427108afdbf94,52,52),(0x575974566f0528999ad48d06,52,59),(0xbbc06a12d715ef17bc1dda7c,59,59)]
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
theorem conclusion : AffineWireTree.Solves t7820 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7820

namespace W113Vega13.C00.N7821
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7821
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7821.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x849833,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x25d2e07,0x1000120111100,[.raw 2 0x1fdf55f 25 0x53605350a330a320530052f052b0a24041906181915012c02]⟩,⟨2,0xcacd459,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xab77c35,0x1001010111200,[.raw 2 0x1f7757f 12 0x13701320131060134020604]⟩,⟨2,0x2a4a0c0,0x110010000112,[.raw 2 0x35f7fd7 19 0x13002053405330a31021d041702140212140f]⟩,⟨2,0x62c8c19,0x1001010110002,[.raw 2 0x1f775ff 12 0x12d02013401320131020608]⟩,⟨2,0xa9203d,0x1001010111002,[.raw 2 0x1f7757f 12 0x1320131012d060134020604]⟩,⟨2,0x500c6ad,0x110101001112,[.raw 2 0x35ddf57 12 0x13401320131020608012d02]⟩,⟨2,0x3dccce1,0x1000110201110,[.raw 2 0x1fd7f57 25 0x13901330132060531052e0a2d052c0a230420041d020e0f11]⟩,⟨2,0x95fd34a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x59cff4c,0x111001210001,[.raw 2 0x357ddfd 25 0x531052e0a2d052c0a230420041d020e0f1101390133013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7821.length) := [(0x7ed3a,0,0),(0xfd867,0,1),(0xfdb57,0,2),(0xfdab0,0,3),(0xfddc1,0,4),(0xfd9f3,0,5),(0xfd908,0,6),(0xfd7f1,0,7),(0xfd935,0,8),(0xfd7f8,0,9),(0xfdc18,0,10),(0xfdd03,0,11),(0xfdaaa,0,12),(0x7eea8,1,1),(0xfd7f4,1,2),(0xfda65,1,3),(0xfd57a,1,4),(0xfd888,1,5),(0xfe0f1,1,6),(0xfde70,1,7),(0xfdda0,1,8),(0xfe199,1,9),(0xfdb0d,1,10),(0xfd7f4,1,11),(0xfda31,1,12),(0xfde5b36,1,46),(0x188a1d4d,1,47),(0x7ed74,2,2),(0xfda75,2,3),(0xfdbba,2,4),(0xfd86e,2,5),(0xfdb15,2,6),(0xfd91e,2,7),(0xfd94c,2,8),(0xfd9ad,2,9),(0xfdd43,2,10),(0xfdce0,2,11),(0xfda3d,2,12),(0x7ed34,3,3),(0xfdaa9,3,4),(0xfda55,3,5),(0xfda64,3,6),(0xfda5b,3,7),(0xfda7f,3,8),(0xfda58,3,9),(0xfda84,3,10),(0xfda7f,3,11),(0xfda60,3,12),(0x2945f78d,3,48),(0x6bb2fff,3,50),(0x7724349c,3,54),(0x7ebf6,4,4),(0xfdc62,4,5),(0xfd6ff,4,6),(0xfdc44,4,7),(0xfda14,4,8),(0xfd949,4,9),(0xfd8b7,4,10),(0xfd920,4,11),(0xfd849,4,12),(0x7edf1,5,5),(0xfd951,5,6),(0xfd92e,5,7),(0xfdde8,5,8),(0xfdb15,5,9),(0xfd9e9,5,10),(0xfda1e,5,11),(0xfd625,5,12),(0x7ef22,6,6),(0xfdd51,6,7),(0xfd87b,6,8),(0xfdcc2,6,9),(0xfd9c2,6,10),(0xfd8db,6,11),(0xfe022,6,12),(0x7ecc7,7,7),(0xfdaf0,7,8),(0xfdc0f,7,9),(0xfdb59,7,10),(0xfdaf0,7,11),(0xfdc39,7,12),(0x7eeb6,8,8),(0xfdac3,8,9),(0xfd677,8,10),(0xfd770,8,11),(0xfd895,8,12),(0x7ee47,9,9),(0xfd82c,9,10),(0xfd80b,9,11),(0xfdde6,9,12),(0x7ed48,10,10),(0xfdb0b,10,11),(0xfde4e,10,12),(0x12a06a09,10,50),(0x7edb5,11,11),(0xfdbbd,11,12),(0x7ee7f,12,12),(0x248614f1,12,49),(0x912666,13,46),(0x103ebfc3,13,49),(0xb69c15d,13,52),(0xbd68039,13,53),(0x24147d87,15,49),(0xd6684ec,16,53),(0x10ef878,17,49),(0xcd8d574,18,49),(0x4f50dcf,19,49),(0x53ad9e1,20,57),(0x15889ff,24,39),(0xb9c714b,24,49),(0x3678474,24,53),(0x1750e54b,25,46),(0x223da6fb,25,49),(0x8eb0b1f,25,52),(0xb84ec1d,25,53),(0x66ccc86,26,49),(0x4157257,29,29),(0x362a1ae,29,36),(0x455685,29,39),(0x1ba1219b,29,44),(0x2ded532d,29,46),(0x1e5497f2,29,54),(0x92d0da2,29,56),(0xaacfc69,29,57),(0x3d7f9c8,31,49),(0x154cf465,32,46),(0xc43301b,32,57),(0x88e9d8,33,57),(0x3940ad34,35,47),(0x4346255,36,49),(0x114505b0,36,51),(0x388616eb,36,52),(0x202e35f0,36,53),(0xde7a3,39,44),(0xf946cd,39,46),(0x5fc34aa,39,48),(0x4006c42,39,54),(0x246ab8,39,55),(0x10b7123,40,52),(0x36316d,40,53),(0x1977bd16,43,46),(0x20e2a229,43,52),(0x2e46cf59,43,53),(0x19cfb223,44,50),(0x1e0a44a7,44,52),(0x364de09,45,53),(0x260d7a25,46,50),(0xa350eebb,46,51),(0x144ff878,46,55),(0x1d0eedb6,47,48),(0x3cc31cf,47,55),(0x3d272a1,49,51),(0x35ce8a1b,50,52),(0x171a49b3,50,53),(0x221224ea,50,54),(0x1b5110ab,50,57),(0x1a522842,51,57),(0x6851dfa4,52,54),(0xf749f06,53,53),(0x29137886,53,54),(0xe0fe3bd,53,57),(0x8cd250a0,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x21298ea,![2,-3,0,0,-2,0,2,2,2,1,1,-4,-3]),(0x4637a,![21,-40,4,0,-33,-18,17,22,-4,19,17,0,-9]),(0x48ff4,![20,-22,20,0,-19,-35,24,11,-40,0,33,20,32]),(0x1229cc,![19,-40,10,0,18,8,-34,-17,-8,-31,3,14,-19]),(0x12b4ec,![21,17,28,0,-40,26,-33,28,-25,-22,-40,-28,27]),(0x26fc407,![1,0,3,0,-4,-2,3,0,-4,2,3,1,3]),(0xe74e0,![40,-23,15,0,-5,10,-39,-1,-35,-39,3,6,-3]),(0x880b69a,![3,-3,-2,0,-4,0,1,3,-2,2,2,0,-3]),(17842,![27,-26,-17,0,-40,1,14,26,-16,16,15,4,-31])]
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
theorem conclusion : AffineWireTree.Solves t7821 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7821

namespace W113Vega13.C00.N7822
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7822
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7822.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,66734,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b021e3714350534052f052e142d052c01270a24021d0c1912154119]⟩,⟨2,0x18df0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,74705,0x1000120111100,[.raw 2 0x1fdf55f 25 0x53605350a330a320530052f052b0a24041906181915012c02]⟩,⟨2,0x1a133,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,38333,0x111021000011,[.raw 2 0x357dff5 25 0x12c02053605350a330a320530052f052b0a24041906181915]⟩,⟨2,0x482c6,0x110101001112,[.raw 2 0x35ddf57 8 0x137020204012d02]⟩,⟨2,14324,0x110101001012,[.raw 2 0x35ddf77 21 0x13702053305310f300a2d021d0418021502110f11]⟩,⟨2,0x269d7,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x2304f,0x1001010111002,[.raw 2 0x1f7757f 14 0x1320131012d0601340133012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7822.length) := [(15087,0,0),(31053,0,1),(31303,0,2),(30380,0,3),(30298,0,4),(31122,0,5),(31048,0,6),(30375,0,7),(30555,0,8),(31313,0,9),(30301,0,10),(30976,0,11),(30582,0,12),(14929,1,1),(30533,1,2),(31264,1,3),(31220,1,4),(30362,1,5),(29614,1,6),(31230,1,7),(30571,1,8),(30438,1,9),(30953,1,10),(30646,1,11),(30415,1,12),(56567,1,14),(0x1b05d,1,45),(0x20030,1,47),(0x18b00f,1,48),(0x26b9d6,1,49),(14782,2,2),(30816,2,3),(31378,2,4),(30312,2,5),(30483,2,6),(31022,2,7),(31131,2,8),(29494,2,9),(31443,2,10),(30079,2,11),(30969,2,12),(14600,3,3),(30905,3,4),(30622,3,5),(31398,3,6),(30850,3,7),(31101,3,8),(30558,3,9),(30713,3,10),(29776,3,11),(32105,3,12),(0xa242a,3,24),(0x24455,3,39),(0x3cd84b,3,52),(0xe3611,3,53),(14875,4,4),(31101,4,5),(31568,4,6),(29926,4,7),(30477,4,8),(31733,4,9),(30091,4,10),(31554,4,11),(30137,4,12),(0xfe72c,4,53),(14817,5,5),(30854,5,6),(31080,5,7),(31343,5,8),(30268,5,9),(31227,5,10),(30154,5,11),(31701,5,12),(14395,6,6),(31445,6,7),(30166,6,8),(30188,6,9),(30914,6,10),(30628,6,11),(29892,6,12),(15092,7,7),(30572,7,8),(31215,7,9),(30294,7,10),(31233,7,11),(30401,7,12),(15023,8,8),(31184,8,9),(30215,8,10),(31256,8,11),(29795,8,12),(14619,9,9),(31563,9,10),(29784,9,11),(31168,9,12),(15011,10,10),(31280,10,11),(30215,10,12),(14765,11,11),(31882,11,12),(14390,12,12),(0x7473e,12,48),(0x235831,12,49),(0x44350,13,52),(0x2ac4d,13,53),(63223,14,20),(0xa4b6c,14,55),(67581,15,53),(0x205e9,20,32),(10747,22,39),(87820,24,33),(65776,24,39),(0x4819e,24,48),(52114,24,50),(0x78c70,24,51),(0xaa217,24,52),(16577,24,53),(0xe6241,24,55),(39238,25,29),(0x6e4eb,25,51),(0x3cc4a,25,52),(0x8461e,25,53),(0x1a688,26,52),(0x363cd,26,53),(0x23dbc,29,29),(50246,29,30),(46007,29,32),(0x6b4bf,29,36),(17673,29,39),(37773,29,43),(0x6f6f2,29,46),(15122,29,50),(35166,29,55),(6417,32,39),(0xac063,32,55),(777,33,39),(0x3bdc1,33,52),(0x316de,33,55),(0x1038f7,35,43),(0x96b4f,36,49),(68309,36,51),(0x14ebf0,36,53),(18873,38,55),(0x215da,39,48),(17267,39,50),(0x5ad87,43,43),(0x59f1d,43,49),(0x156dab,43,51),(0x673de,43,52),(0x6fea7,43,53),(0x3c822,46,46),(0x27f13,46,50),(0x1f5a23,46,51),(0x49cfc,47,50),(0x2628f7,48,52),(0xfd469,48,55),(0x45d5a,49,50),(0xb0b3e,50,51),(0x94c81,50,52),(0x4ccb6,50,53),(0xc1e2e,50,55),(0x18e108,51,52),(0xc6ae3,51,53),(0x11523a,51,55),(0x611ff,52,54),(0x563bd,53,53),(0xbf6d5,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(73507,![1,-3,0,-1,-3,1,1,1,3,2,1,-4,-3]),(1149,![8,-23,17,16,-6,-40,1,8,7,25,1,10,16]),(72,![17,-9,-31,-19,34,-28,-7,21,24,-40,29,-38,38]),(50157,![1,-2,-1,3,1,0,-4,1,-1,-1,1,1,-3]),(2531,![12,-24,-11,30,14,4,-40,11,-12,-12,7,8,-31]),(1565,![24,15,-37,36,-16,-16,40,-25,16,-17,14,17,-16])]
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
theorem conclusion : AffineWireTree.Solves t7822 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7822

namespace W113Vega13.C00.N7826
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7826
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7826.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3d778a7,0x110101021110,[.raw 2 0x35ddf57 10 0x1360133013206012d02]⟩,⟨2,0xef625a2,0x111001020011,[.raw 2 0x357dff5 10 0x1360201330132012d06]⟩,⟨2,0x4604424,0x1000110121100,[.raw 2 0x1fd775f 10 0x1330132012d06013602]⟩,⟨2,0x2c34bcf,0x110101001112,[.raw 2 0x35ddf57 12 0x13501320131020a08012d02]⟩,⟨2,0x7f0e57e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xeb3d0d,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x92a42b5,0x1001010110002,[.raw 2 0x1f775ff 12 0x12d02013501320131020a08]⟩,⟨2,0x64c745c,0x110101000112,[.raw 2 0x35ddfd7 12 0x135020a0401320131012d06]⟩,⟨2,0x418c2cf,0x110010000112,[.raw 2 0x35f7fd7 19 0x13002053405330a31021d041702140212140f]⟩,⟨2,0x256aec,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x518946d,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7826.length) := [(2530,0,0),(5276,0,1),(5177,0,2),(5741,0,3),(6717,0,4),(6303,0,5),(6917,0,6),(4365,0,7),(6810,0,8),(4678,0,9),(6684,0,10),(6397,0,11),(5260,0,12),(1004,1,1),(6845,1,2),(5811,1,3),(5039,1,4),(6627,1,5),(4741,1,6),(5513,1,7),(7248,1,8),(5078,1,9),(5592,1,10),(6063,1,11),(6398,1,12),(0x2622fc7,1,48),(0x35b5b402,1,53),(1993,2,2),(5820,2,3),(6524,2,4),(6380,2,5),(7420,2,6),(6000,2,7),(5974,2,8),(5002,2,9),(6735,2,10),(6022,2,11),(4795,2,12),(2922,3,3),(5772,3,4),(5844,3,5),(5780,3,6),(5838,3,7),(5836,3,8),(5838,3,9),(5823,3,10),(5786,3,11),(5823,3,12),(0x29370fe,3,32),(0x4402d976,3,46),(0x1756a3c6,3,49),(0x10bb20c5,3,56),(2408,4,4),(5150,4,5),(5860,4,6),(6384,4,7),(6772,4,8),(5778,4,9),(4493,4,10),(5252,4,11),(6011,4,12),(2578,5,5),(4564,5,6),(7588,5,7),(4290,5,8),(7012,5,9),(4501,5,10),(5752,5,11),(6875,5,12),(2548,6,6),(4754,6,7),(6971,6,8),(5573,6,9),(4681,6,10),(5672,6,11),(6423,6,12),(1799,7,7),(4790,7,8),(6380,7,9),(7745,7,10),(6594,7,11),(4753,7,12),(2618,8,8),(4670,8,9),(5776,8,10),(7059,8,11),(6369,8,12),(2795,9,9),(7362,9,10),(6475,9,11),(6283,9,12),(2430,10,10),(4485,10,11),(7536,10,12),(0x1f12566,10,39),(1963,11,11),(4927,11,12),(1971,12,12),(0x3ad5ecf9,12,46),(0x7b82088f,12,48),(0x5e430942,12,51),(0xa040f3,13,46),(0x37b3126d,13,49),(0x3663b8,14,39),(0x1b13a9b5,14,50),(0xec7afb1,15,49),(0x31ee35e,17,50),(0xaff60a6,18,51),(0x6d7ed4,20,39),(0x2426b24,20,43),(0x1d1ff727,20,49),(0x20172ae6,20,50),(0x35e9c535,20,53),(0x83a2a2,21,39),(0x21d95f71,24,36),(0x14409ee,24,39),(0xb6388e3,24,46),(0x2b46c0b,24,49),(0xa3293ee,25,46),(0x1192fca6,28,49),(0x255fd7d,29,48),(0x4047ca1,29,49),(0x1594e786,31,50),(0x99d22c4,32,49),(0x10685613,32,52),(0x12950a,33,39),(0x1118a766,33,50),(0x48a195ec,35,52),(0x4b33731,36,38),(0x3af98cae,36,43),(0xae00a3f8,36,44),(0x3e7d6ca1,36,48),(0x130303dd,36,55),(0x4462fcf0,36,56),(0x302c093,39,48),(0x38dfc0,39,50),(0x254783a,39,51),(0x369bfd7,39,54),(0x1fdbe62,39,55),(0x33588e,40,49),(0x11676e81,43,46),(0x91b830e,44,52),(0x40524db6,45,46),(0x42a720b9,45,51),(0x2b5ea22,46,48),(0x8c5918ca,46,50),(0x63de6c69,46,51),(0x276df186,48,52),(0x3c9cb69,49,54),(0x14f759fb,50,51),(0x2107feeb,50,53),(0x5e229ae3,50,56),(0x5fa40de7,51,53),(0x65b3cc6,51,56),(0xe22e60,52,53),(0x39c417af,52,54),(0x288daa35,52,55),(0x1919af70,52,56),(0x3749de11,53,54),(0x260f2d76,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xb4e05,![13,-18,2,0,-10,-22,2,40,6,-15,-40,11,33]),(0x43a80,![4,9,-36,0,-5,5,40,26,-2,-20,20,-3,-10]),(0x4d201d3,![1,1,0,0,-1,-1,-1,1,-4,1,3,1,2]),(0x12ab6a,![40,4,2,0,6,-19,2,-20,-3,-19,-6,14,-20]),(0x3bc00,![22,-29,20,0,-29,-24,-18,4,40,36,-15,-32,1]),(0x232487,![7,10,-9,0,3,-23,20,-20,10,9,40,-4,9]),(0xbbfb3,![9,40,-1,0,5,-18,-10,26,-23,20,-8,-14,13]),(0x147889,![13,-24,28,0,-26,7,-24,26,12,3,-40,-29,0]),(0x1e656,![4,-33,33,0,2,-10,-25,-17,-30,-15,7,39,40]),(0x6c713,![28,40,13,0,-13,-31,9,2,-23,19,-14,2,9]),(0xda3f0,![26,-10,6,0,10,-24,31,-25,38,-40,-28,14,-9])]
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
theorem conclusion : AffineWireTree.Solves t7826 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7826

namespace W113Vega13.C00.N7827
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7827
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7827.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x23be209651696f51fe6,0x111001020011,[.raw 2 0x357dff5 10 0x1360201330132012d06]⟩,⟨2,0x443a56d10de5482c9fa,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x12d253e7b769b13212c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1330132012d06012c02]⟩,⟨2,0xabf20566e667dac6b8,0x1000110121100,[.raw 2 0x1fd775f 10 0x1330132012d06013602]⟩,⟨2,0x27399a5a018931a5ee0,0x110101001112,[.raw 2 0x35ddf57 12 0x13501320131020a08012d02]⟩,⟨2,0x485b96c1e904df8e6a2,0x110201010001,[.raw 2 0x35fddfd 10 0x137020138020c020906]⟩,⟨2,0xa197578ed350bfeba2,0x111001010021,[.raw 2 0x357ddfd 8 0x136020138020c04]⟩,⟨2,0xe22df2a91139a5997e,0x1001010101112,[.raw 2 0x1f77757 14 0x13801310130020c02090a013702]⟩,⟨2,0xa70f5c743fa58fb6fc,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020133020904]⟩,⟨2,0x1dd9fe1048369768a2e,0x110010000112,[.raw 2 0x35f7fd7 19 0x13002053405330a31021d041702140212140f]⟩,⟨2,0x6944a76121b5afc2b8,0x1001010210001,[.raw 2 0x1f77dfd 29 0x12d02233814371e3405331e310427502314210a20081d041906106419]⟩,⟨2,0x6efb1417c9cefca62e,0x110101000112,[.raw 2 0x35ddfd7 12 0x135020a0401320131012d06]⟩,⟨2,0x25c6cfc70503ebcbdec,0x1000110101120,[.raw 2 0x1fd775f 8 0x138020c04013602]⟩,⟨2,0x1afa341b9455c590892,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x9c4b4b597106e5b33e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x11ad11fe834a20acd72,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x12342371e77024196ba,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201330132012d06]⟩,⟨2,0x272558a3011130adc4,0x1110010000112,[.raw 2 0x15f7fd7 23 0x130020c040f380a371931052e052c041d021b04181411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7827.length) := [(0xd0aa00c26741aade580,3,33),(0xb7f2c75d375f04f6f0,3,40),(0x1424624a0cc21bd8434c,12,26),(0x2c7f43262e072eb0a04,12,33),(0xd9149a12ae9a26fd84,12,38),(0x24f9bceca9e87a90284,13,13),(0x21fd50ef2ef5f02b4b6,13,49),(0x3b3a859a9b26dbaaf86,13,53),(0x1c7068f340d73f96c4,13,54),(0x1618efe4e63de4eff94,14,14),(0x449728bbe32ebff762,14,39),(0xde1d9c82ca8f666550,14,47),(0x500970a4445ac4c3c54,14,50),(0x5156cac2639cffea51c,15,46),(0x2db1933d280abe13524,15,49),(0x4cf4aebed20f548ec1c,16,43),(0x992c6daf4b9d1041632,16,48),(0x2d39b85aa025b6aed44,18,50),(0x59499f4ac0e1abb0588,18,51),(0x45e43cd8673b1d2cb9c,19,51),(0xd40b089ab387b2dd5c,20,39),(0xf5be2e5e2841e0cd74,20,53),(0x41bc325f3348c94638c,20,55),(0x185ee4f7e1b06f00668,21,48),(0x1c48d7b7ca29cb03896,21,53),(0x3f798b1a65e43113036,21,55),(0x3c9010e8f2bec311996,21,56),(0x1a683d50850b3daed78,22,31),(0x62debd389adc71836e2,22,48),(0x8a9985165f10fe90abe,22,49),(0x255d0b5fbbce678a92e,22,50),(0x17e4cd2b1a1a0fe1b6c,22,55),(0x2fd524cff09317a268,24,39),(0x110348b4ca0ce55d2af0,24,56),(0x5d7fc354810749445c,25,25),(0x5bc8a53cc8ca5de38ae,25,54),(0x44cbe5c05359806737a,25,56),(0x59588e3ffe37e490b2e,26,49),(0xdf5854383a3f70fe0c,28,51),(0x595688167db2f9ff38,29,29),(0xee7bb02c9ec1816a2,29,39),(0x3a25c02c00e3f4baa7a,29,53),(0x7766c2abb11424129a4,30,49),(0x354dbbdd1dbd09a972c,30,56),(0xa354e9f16b1679d234,31,31),(0x1218bc95fb8b792f4b8,31,48),(0x93f83e7468e13e95296,32,52),(0x208121483489cc9bd08,32,53),(0x837839525958b8c6a56,32,56),(0x1a8a51dd5ccf2bb0d62,33,47),(0x435c00c840c0017cd66,33,50),(0x5670c406326e961462c,33,53),(0x6e4dc8a3a3060088e2,38,46),(0x2495ab1cd7de6f70fb,38,47),(0x131a1f7b9cfd79d82ce,38,49),(0x1a3a9622fee74f2ea7,38,53),(0x61c6939317b35f40d9,38,56),(0x7365ce936fdcd0373b,39,48),(0xd9ef527ae2e07c7e47,39,50),(0x1965ecfb1e06a09cfd6,39,51),(0x11a3d376849ebe6fc1c,39,54),(0x256f853165b3ac06ab,40,46),(0x80ed76498415b746a3,40,50),(0x8681569614e12ca56c,40,51),(0x127acb4192a9ffa23f7,40,55),(0x11145f597386ce08a11,41,49),(0x31436f512c53c54700,42,48),(0x191d272a28f26ea96b,42,50),(0x84ba255871edc8f569,42,56),(0x6d1bd28a2fb2c6a8f19,43,43),(0x47d5b85a5ced0cae43a,46,51),(0x6d8b1f9ecd80023e07e,47,48),(0x7723abab58c15fbb097,48,51),(0xe1bb1e7fc2883977c49,53,54)]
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
theorem conclusion : AffineWireTree.Solves t7827 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7827

namespace W113Vega13.C00.N7828
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7828
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7828.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x103d6c259a0e32d956a2,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1330132012d06012c02]⟩,⟨2,0x5d255690a30824f5b2,0x1000110121100,[.raw 2 0x1fd775f 10 0x1330132012d06013602]⟩,⟨2,0x1a20806151d7e4d10c5c,0x111001020011,[.raw 2 0x357dff5 10 0x1360201330132012d06]⟩,⟨2,0xec7247c024f2cf2b946,0x110101001112,[.raw 2 0x35ddf57 14 0x134013301320131012c0a012d02]⟩,⟨2,0x17792d8e40c83ef6db44,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020137012f012c06]⟩,⟨2,0xcfe205c3a16edfad37a,0x110101010021,[.raw 2 0x35dddfd 8 0x136022404013702]⟩,⟨2,0x841a27d5011459fde8,0x110101000112,[.raw 2 0x35ddfd7 14 0x1340133012c0601320131012d06]⟩,⟨2,0x466bb31ea7feb4bff02,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201330132012d06]⟩,⟨2,0xa1c25f1ed3c6de90c94,0x1001010110002,[.raw 2 0x1f775ff 14 0x12d020134013301320131012c0a]⟩,⟨2,0x5eb37d2e8d52bf024ec,0x1001010111002,[.raw 2 0x1f7757f 14 0x1320131012d0601340133012c06]⟩,⟨2,0x1f71fbce3dc23857cae,0x1001010210001,[.raw 2 0x1f77dfd 12 0x12d020133012e012c020108]⟩,⟨2,0x186a56a2d6845fbf636,0x1211011000011,[.raw 2 0x1d75ff5 10 0x137012f012c06012b02]⟩,⟨2,0xfdaddb7514e43370eb2,0x110010000112,[.raw 2 0x35f7fd7 19 0x13002053405330a31021d041702140212140f]⟩,⟨2,0x16f0721607ce9c7d4248,0x1001010101120,[.raw 2 0x1f7775f 8 0x137020136022404]⟩,⟨2,0x3c703c38a258191bdc0,0x1000110101120,[.raw 2 0x1fd775f 8 0x137022404013602]⟩,⟨2,0xbd39fda10853ead703c,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0xd907cb2780576865f18,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0xb9b12fc54dd09805a7a,0x110101210001,[.raw 2 0x35dddfd 31 0xa3528340f311e300f2f322e142d03283c242420121d261904157d1b013702]⟩,⟨2,0x7b227a2be6d0310d72e,0x110121001110,[.raw 2 0x35ddf57 10 0x1330132012c06012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7828.length) := [(0xece1867023424b6ac18,10,39),(0x5ebc778bbef311a4f556,13,47),(0x41c00bf6d0161a15b13e,13,49),(0x32cd2f36edbe2fcac466,13,53),(0x5a2d934a11974c47662,13,54),(0x25aa5a75ff6c7965a646,13,55),(0x1a40fe0fde18f56ca98,14,39),(0x143b5c67475b9ac38aa2,14,48),(0x4a3693fe7709fdf76ae8,14,50),(0x5720766afcc2e43445c,14,55),(0x35112c43d9e893ba0e6c,15,46),(0x70932ed9d2365e29b9fe,15,49),(0x48a5519fd6be366b8be,15,55),(0x64801f4e0873a9ef214,16,47),(0x442ee99f3acf12134b2a,16,48),(0xc2b24ea807163d02fe6,16,49),(0x4abedc80a9a71f72584,16,50),(0x9428198f45fce2ab416,17,55),(0x9b81f65e240de677fb2,18,47),(0x25a99da5daeee4248496,18,50),(0x4d41c95e529d12f2f946,18,51),(0x14ed5b9f2e6b9818ced0,20,44),(0xe1967a071ff34b4986,20,49),(0xd5945284b33a735aeea,20,53),(0x175705ce1a0d2ed5ba8c,21,36),(0x1851ab12c2b7a09ad656,21,44),(0x10e962261ccbdfe37322,21,53),(0x1d8df3d2f6d6a4a7692e,22,48),(0x2a05a2813aea5891ce92,22,49),(0x49c49eba2729ebfe6c0,24,25),(0xea4dfb151ef14e485d80,24,36),(0x1554e14ec2e090b115e,24,39),(0x149499ec2466236d45a,24,40),(0x43b50ae6f87d47c4a98,24,45),(0x1b230ab8df511991c56c,24,46),(0x569b31cf54742088410,25,25),(0xed96d8a923933cbcad0,25,29),(0x21fa278949795491081e,25,51),(0xbab82e70d06976add46,25,53),(0xfad5ec0dc0dcb510a2c,29,29),(0x1517dc314500d40e980,29,32),(0x2d7f48bafccf5d5c1dc,29,39),(0x119e15a18df4c2552c00,29,53),(0xde29d54f99530c38ce,29,54),(0x541ed2d731948629a86,30,49),(0xd7e79681ab0a0613cc0,31,31),(0x9f3759aa4aec97eb24,31,39),(0x1eb5b34a945492ff3a3c,31,49),(0x244f512a6771c5953598,32,36),(0x166c80be996e844936a,32,39),(0x2076f20ca9bcd858901a,32,52),(0x311f2fe29d63835f9ab0,33,47),(0x6a86b95e4f8b2035b66,33,49),(0xea4546f022f8990c15e,33,50),(0x1d660d950704a27dffb8,33,53),(0x16d9660f69229c646378,36,38),(0x35b62462d74ec91ba73,38,46),(0xb92e1f88ed269b3f9,39,50),(0x448d9182c009f1ed732,39,51),(0x4f997f7e989732fb6cd,40,49),(0x4ba6a24403fed1bed51e,43,43),(0x2f9fe582b620ffcba8f5,43,55),(0x167883b0ef3902008c58,45,45),(0x4b4ce96d6f6aef225787,46,50),(0x40cdc345935338f63377,47,48),(0xbac1137cfb939cb79b97,47,50),(0x584a12110cc746ffb4c5,47,52),(0x73dafdaed7a798e66ac8,47,54),(0x3d63a09a74797984969c,48,52),(0x85dab55819d3eebbc44e,50,50),(0x9686b6d48b47d6b42aab,51,52),(0xe3bc77eb03d263bf2c9,51,53),(0xc236b8b51a6025801c8e,55,55)]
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
theorem conclusion : AffineWireTree.Solves t7828 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7828

namespace W113Vega13.C00.N7829
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7829
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7829.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x11a0032e0e6bf5bc0,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1330132012d06012c02]⟩,⟨2,0x4f45ecc9ba8f0c4ba,0x111021010011,[.raw 2 0x357ddf5 23 0x53205310530052c0220021d02190218020d0a13013602]⟩,⟨2,0x1223e0bc3bcecb11a,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013602]⟩,⟨2,0x83617571c60f7c8f2,0x1000210101100,[.raw 2 0x1ff775f 22 0x13602012a01290128012701261421461d141a01af11]⟩,⟨2,0x2e15cb560cbb3a34a,0x110101001112,[.raw 2 0x35ddf57 12 0x13401320131020608012d02]⟩,⟨2,0x908a8b2babad74d08,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x36461a2d8f1c939f0,0x110101000112,[.raw 2 0x35ddfd7 12 0x13402060401320131012d06]⟩,⟨2,0x686728bd3ff52d6ea,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,0x136520d89a0647d84,0x1001010111002,[.raw 2 0x1f7757f 12 0x1320131012d060134020604]⟩,⟨2,0xbe959d66332180a4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7829.length) := [(0xf941b4797f9b6f5c,1,17),(0x12dc81773b5286cb6,2,39),(0xa60a65bf19ad4a85c,3,13),(0x11d9635ca7f9c5020,3,33),(0x1663eb280cb9be43c,3,40),(0x5d9b4f41312e8fb946,4,46),(0x1b5acb9e3ff73bc510,9,25),(0x1e79219747a8fe16d2,10,54),(0x37c156f5b93636b3c,13,14),(0x2a32dc31682b2dcbc,13,17),(0x17841b92bc17fd936a,13,49),(0x4482ed3ac6b543c7c,13,52),(0x4bf8ebb8efa827084,13,53),(0x18803d2c6c27d0bd0,14,14),(0x22aa7bd73ddb77fcd4,14,50),(0x1d10b2eaba245dce2,14,51),(0x2b7ddea4d57b53110,14,53),(0xb3b3356cc492069b8,15,49),(0xe964a809cbd1e5c0,16,24),(0x9422c5c2106056d06,16,48),(0x2dbbba061b1c1b200,17,29),(0xaac03607384d30920,18,50),(0xa0ee4c24b2b76a3fa,18,51),(0xc1c1fe9f157149cc0,19,48),(0x6d34c35b1ad0f8b32,20,44),(0x63eb6219261612d7a,20,46),(0x1b5d13ec61f772886,20,53),(0x86663950cbfdd03e6,20,54),(0x141bbff8cae63a898,22,25),(0x16b49d1511388e30,22,39),(0xef861c5df0f9ba934,22,50),(0x59a1a202c608b9bd6,22,53),(0x2802299534d001360,24,25),(0x4135421361be9d648,24,35),(0xbfdeeda22633bd4b0,24,36),(0x42fd0859abdda694,24,39),(0xf559cf0d934d48e10,24,46),(0x6da2f6293c0a23322,24,53),(0x72824e7dc81bb2256,24,54),(0x39f2e838fbcd8a974,25,32),(0x4c825962b29e5b08c,26,29),(0x4377e40d97d109f04,26,43),(0x19582a448180cb138,26,46),(0x22e0d1c2918424cefa,26,49),(0x84f6b8f055ccfdf9c,26,52),(0x8578d410e9cb69934,29,29),(0x72d7c53f5d8758100,29,32),(0x12054c2dd7df2be8c,29,33),(0x4e0243aa7dad10fc,29,39),(0x4a86d540f3d34fdb8,29,49),(0x772eb753b6ee5a676,29,53),(0xa725303b502e06a2,30,49),(0x2aa401ed04000c52,32,39),(0x57401e781b642916e,32,44),(0x1962176bcdc0739d62,32,46),(0x4092130a5d6a3f11c,32,53),(0xa4be39c31ccdde144,32,54),(0x24c80f4a4c545d138,33,43),(0x11f0d29b37e1a32e4,33,46),(0x8c699547a7c2b58b4,33,49),(0x4f3e0c18324f2336,33,52),(0xf5ff71b8a0fbe584,38,49),(0x9f30618706cd0537,39,49),(0x268757824543bdeb9,39,51),(0x621df5255b7e58be,40,50),(0x302b32f842d22bb2,40,51),(0x3b1d36a1ef987e56,41,48),(0x168d43fe73ccf98a0,41,49),(0x5649a5c576f97a09,42,48),(0x27620eaa2caebefbf,45,51),(0x9946e81323c5af400,46,51),(0xf6d2924d453f03380,47,48),(0xce2f00a5c85e13707,47,51),(0x18dad39e9a93256,48,53),(0x1e3d4a1e9eaf03a5d1,50,50),(0x157832736deb7e2610,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x333221f96c434b958,![2,2,4,0,-4,0,0,-3,2,4,-1,-2,-1]),(0x28ac62916dc6432a4,![1,-4,1,0,-2,-2,1,0,1,0,3,-1,2]),(0x74feb411d1d68f200,![0,2,1,0,-2,1,-3,4,-2,0,-1,-3,4])]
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
theorem conclusion : AffineWireTree.Solves t7829 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7829

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve7829 : AffineWireTree.Solves t7829 goal := N7829.conclusion
theorem solve7828 : AffineWireTree.Solves t7828 goal := N7828.conclusion
theorem solve7827 : AffineWireTree.Solves t7827 goal := N7827.conclusion
theorem solve7826 : AffineWireTree.Solves t7826 goal := N7826.conclusion
theorem solve7825 : AffineWireTree.Solves t7825 goal := AffineWireTree.combine t7825 l7825 goal solve7826 solve7827
theorem solve7824 : AffineWireTree.Solves t7824 goal := AffineWireTree.combine t7824 l7824 goal solve7825 solve7828
theorem solve7823 : AffineWireTree.Solves t7823 goal := AffineWireTree.combine t7823 l7823 goal solve7824 solve7829
theorem solve7822 : AffineWireTree.Solves t7822 goal := N7822.conclusion
theorem solve7821 : AffineWireTree.Solves t7821 goal := N7821.conclusion
theorem solve7820 : AffineWireTree.Solves t7820 goal := N7820.conclusion
theorem solve7819 : AffineWireTree.Solves t7819 goal := N7819.conclusion
theorem solve7818 : AffineWireTree.Solves t7818 goal := N7818.conclusion
theorem solve7817 : AffineWireTree.Solves t7817 goal := AffineWireTree.combine t7817 l7817 goal solve7818 solve7819
theorem solve7816 : AffineWireTree.Solves t7816 goal := AffineWireTree.combine t7816 l7816 goal solve7817 solve7820
theorem solve7815 : AffineWireTree.Solves t7815 goal := N7815.conclusion
theorem solve7814 : AffineWireTree.Solves t7814 goal := AffineWireTree.combine t7814 l7814 goal solve7815 solve7816
theorem solve7813 : AffineWireTree.Solves t7813 goal := AffineWireTree.combine t7813 l7813 goal solve7814 solve7821
theorem solve7812 : AffineWireTree.Solves t7812 goal := N7812.conclusion
theorem solve7811 : AffineWireTree.Solves t7811 goal := AffineWireTree.combine t7811 l7811 goal solve7812 solve7813
theorem solve7810 : AffineWireTree.Solves t7810 goal := AffineWireTree.combine t7810 l7810 goal solve7811 solve7822
theorem solve7809 : AffineWireTree.Solves t7809 goal := N7809.conclusion
theorem solve7808 : AffineWireTree.Solves t7808 goal := N7808.conclusion
theorem solve7807 : AffineWireTree.Solves t7807 goal := N7807.conclusion
theorem solve7806 : AffineWireTree.Solves t7806 goal := N7806.conclusion
theorem solve7805 : AffineWireTree.Solves t7805 goal := AffineWireTree.combine t7805 l7805 goal solve7806 solve7807
theorem solve7804 : AffineWireTree.Solves t7804 goal := AffineWireTree.combine t7804 l7804 goal solve7805 solve7808
theorem solve7803 : AffineWireTree.Solves t7803 goal := AffineWireTree.combine t7803 l7803 goal solve7804 solve7809
theorem solve7802 : AffineWireTree.Solves t7802 goal := AffineWireTree.combine t7802 l7802 goal solve7803 solve7810
theorem solve7801 : AffineWireTree.Solves t7801 goal := AffineWireTree.combine t7801 l7801 goal solve7802 solve7823
theorem solve7800 : AffineWireTree.Solves t7800 goal := N7800.conclusion
theorem solve7799 : AffineWireTree.Solves t7799 goal := N7799.conclusion
theorem solve7798 : AffineWireTree.Solves t7798 goal := N7798.conclusion
theorem solve7797 : AffineWireTree.Solves t7797 goal := AffineWireTree.combine t7797 l7797 goal solve7798 solve7799
theorem solve7796 : AffineWireTree.Solves t7796 goal := AffineWireTree.combine t7796 l7796 goal solve7797 solve7800
theorem solve7795 : AffineWireTree.Solves t7795 goal := N7795.conclusion
theorem solve7794 : AffineWireTree.Solves t7794 goal := N7794.conclusion
theorem solve7793 : AffineWireTree.Solves t7793 goal := AffineWireTree.combine t7793 l7793 goal solve7794 solve7795
theorem solve7792 : AffineWireTree.Solves t7792 goal := AffineWireTree.combine t7792 l7792 goal solve7793 solve7796
theorem solve7791 : AffineWireTree.Solves t7791 goal := N7791.conclusion
theorem solve7790 : AffineWireTree.Solves t7790 goal := N7790.conclusion
theorem solve7789 : AffineWireTree.Solves t7789 goal := AffineWireTree.combine t7789 l7789 goal solve7790 solve7791
theorem solve7788 : AffineWireTree.Solves t7788 goal := N7788.conclusion
theorem solve7787 : AffineWireTree.Solves t7787 goal := AffineWireTree.combine t7787 l7787 goal solve7788 solve7789
theorem solve7786 : AffineWireTree.Solves t7786 goal := N7786.conclusion
theorem solve7785 : AffineWireTree.Solves t7785 goal := N7785.conclusion
theorem solve7784 : AffineWireTree.Solves t7784 goal := AffineWireTree.combine t7784 l7784 goal solve7785 solve7786
theorem solve7783 : AffineWireTree.Solves t7783 goal := AffineWireTree.combine t7783 l7783 goal solve7784 solve7787
theorem solve7782 : AffineWireTree.Solves t7782 goal := AffineWireTree.combine t7782 l7782 goal solve7783 solve7792
theorem solve7781 : AffineWireTree.Solves t7781 goal := N7781.conclusion
theorem solve7780 : AffineWireTree.Solves t7780 goal := N7780.conclusion
theorem solve7779 : AffineWireTree.Solves t7779 goal := N7779.conclusion
theorem solve7778 : AffineWireTree.Solves t7778 goal := AffineWireTree.combine t7778 l7778 goal solve7779 solve7780
theorem solve7777 : AffineWireTree.Solves t7777 goal := AffineWireTree.combine t7777 l7777 goal solve7778 solve7781
theorem solve7776 : AffineWireTree.Solves t7776 goal := AffineWireTree.combine t7776 l7776 goal solve7777 solve7782
theorem solve7775 : AffineWireTree.Solves t7775 goal := AffineWireTree.combine t7775 l7775 goal solve7776 solve7801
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
    have v1 : Valid t1 x := by
      refine push_valid 38 t0 ⟨l0, false⟩ x v0 ?_
      change 0 ≤ evalLinear l0 x
      rw [e0]
      exact hpos 2364 (by decide)
    have e1 : evalLinear l1 x = signedMass w 4412 := eval_mask w 4412 l1 (by decide +kernel)
    have v3089 : Valid t3089 x := by
      refine push_valid 38 t1 ⟨negLinear l1, true⟩ x v1 ?_
      change 0 < evalLinear (negLinear l1) x
      rw [evalLinear_neg, e1]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e3089 : evalLinear l3089 x = signedMass w 3406 := eval_mask w 3406 l3089 (by decide +kernel)
    have v5985 : Valid t5985 x := by
      refine push_valid 38 t3089 ⟨negLinear l3089, true⟩ x v3089 ?_
      change 0 < evalLinear (negLinear l3089) x
      rw [evalLinear_neg, e3089]
      exact neg_pos.mpr (hneg 3406 (by decide))
    have e5985 : evalLinear l5985 x = signedMass w 4819 := eval_mask w 4819 l5985 (by decide +kernel)
    have v7441 : Valid t7441 x := by
      refine push_valid 38 t5985 ⟨negLinear l5985, true⟩ x v5985 ?_
      change 0 < evalLinear (negLinear l5985) x
      rw [evalLinear_neg, e5985]
      exact neg_pos.mpr (hneg 4819 (by decide))
    have e7441 : evalLinear l7441 x = signedMass w 7505 := eval_mask w 7505 l7441 (by decide +kernel)
    have v7442 : Valid t7442 x := by
      refine push_valid 38 t7441 ⟨l7441, false⟩ x v7441 ?_
      change 0 ≤ evalLinear l7441 x
      rw [e7441]
      exact hpos 7505 (by decide)
    have e7442 : evalLinear l7442 x = signedMass w 3207 := eval_mask w 3207 l7442 (by decide +kernel)
    have v7443 : Valid t7443 x := by
      refine push_valid 38 t7442 ⟨l7442, false⟩ x v7442 ?_
      change 0 ≤ evalLinear l7442 x
      rw [e7442]
      exact hpos 3207 (by decide)
    have e7443 : evalLinear l7443 x = signedMass w 3462 := eval_mask w 3462 l7443 (by decide +kernel)
    have v7773 : Valid t7773 x := by
      refine push_valid 38 t7443 ⟨negLinear l7443, true⟩ x v7443 ?_
      change 0 < evalLinear (negLinear l7443) x
      rw [evalLinear_neg, e7443]
      exact neg_pos.mpr (hneg 3462 (by decide))
    have e7773 : evalLinear l7773 x = signedMass w 3470 := eval_mask w 3470 l7773 (by decide +kernel)
    have v7774 : Valid t7774 x := by
      refine push_valid 38 t7773 ⟨l7773, false⟩ x v7773 ?_
      change 0 ≤ evalLinear l7773 x
      rw [e7773]
      exact hpos 3470 (by decide)
    have e7774 : evalLinear l7774 x = signedMass w 4476 := eval_mask w 4476 l7774 (by decide +kernel)
    have v7775 : Valid t7775 x := by
      refine push_valid 38 t7774 ⟨l7774, false⟩ x v7774 ?_
      change 0 ≤ evalLinear l7774 x
      rw [e7774]
      exact hpos 4476 (by decide)
    exact solve7775 x (fun j => hw.nonneg _) (weights_mass w hw) v7775
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := W113Vega13.PhysicalCase.solution
