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
def t7830 := AffineClosure.negative t7774 l7774
def l7830 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,1,-1,-1]
def t7912 := AffineClosure.negative t7830 l7830
def l7912 : Linear 13 := ![1,1,-1,-1,1,-1,-1,-1,-1,1,-1,1,1]
def t7913 := AffineClosure.positive t7912 l7912
def l7913 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,1,-1,1]
def t7914 := AffineClosure.positive t7913 l7913
def l7914 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7915 := AffineClosure.positive t7914 l7914
def t7916 := AffineClosure.negative t7914 l7914
def l7916 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7917 := AffineClosure.positive t7916 l7916
def t7918 := AffineClosure.negative t7916 l7916
def t7919 := AffineClosure.negative t7913 l7913
def l7919 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t7920 := AffineClosure.positive t7919 l7919
def l7920 : Linear 13 := ![1,1,1,-1,1,-1,-1,-1,-1,-1,1,1,-1]
def t7921 := AffineClosure.positive t7920 l7920
def t7922 := AffineClosure.negative t7920 l7920
def l7922 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7923 := AffineClosure.positive t7922 l7922
def l7923 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t7924 := AffineClosure.positive t7923 l7923
def t7925 := AffineClosure.negative t7923 l7923
def t7926 := AffineClosure.negative t7922 l7922
def t7927 := AffineClosure.negative t7919 l7919
def t7928 := AffineClosure.negative t7912 l7912
def l7928 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t7929 := AffineClosure.positive t7928 l7928
def l7929 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t7930 := AffineClosure.positive t7929 l7929
def t7931 := AffineClosure.negative t7929 l7929
def l7931 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t7932 := AffineClosure.positive t7931 l7931
def l7932 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t7933 := AffineClosure.positive t7932 l7932
def l7933 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t7934 := AffineClosure.positive t7933 l7933
def l7934 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t7935 := AffineClosure.positive t7934 l7934
def l7935 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t7936 := AffineClosure.positive t7935 l7935
def t7937 := AffineClosure.negative t7935 l7935
def l7937 : Linear 13 := ![-1,1,1,1,-1,1,1,1,-1,1,-1,-1,1]
def t7938 := AffineClosure.positive t7937 l7937
def t7939 := AffineClosure.negative t7937 l7937
def l7939 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7940 := AffineClosure.positive t7939 l7939
def t7941 := AffineClosure.negative t7939 l7939
def t7942 := AffineClosure.negative t7934 l7934
def t7943 := AffineClosure.negative t7933 l7933
def l7943 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t7944 := AffineClosure.positive t7943 l7943
def t7945 := AffineClosure.negative t7943 l7943
def l7945 : Linear 13 := ![-1,-1,1,1,1,1,1,1,-1,1,-1,-1,1]
def t7946 := AffineClosure.positive t7945 l7945
def t7947 := AffineClosure.negative t7945 l7945
def t7948 := AffineClosure.negative t7932 l7932
def l7948 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t7949 := AffineClosure.positive t7948 l7948
def t7950 := AffineClosure.negative t7948 l7948
def l7950 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t7951 := AffineClosure.positive t7950 l7950
def l7951 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t7952 := AffineClosure.positive t7951 l7951
def l7952 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7953 := AffineClosure.positive t7952 l7952
def t7954 := AffineClosure.negative t7952 l7952
def t7955 := AffineClosure.negative t7951 l7951
def t7956 := AffineClosure.negative t7950 l7950
def t7957 := AffineClosure.negative t7931 l7931
def l7957 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,1,1,-1,1]
def t7958 := AffineClosure.positive t7957 l7957
def t7959 := AffineClosure.negative t7957 l7957
def t7960 := AffineClosure.negative t7928 l7928
end W113Vega13.C00

namespace W113Vega13.C00.N7915
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7915
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7915.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x14ce9ba52a88a8ff990,0x110101021100,[.raw 2 0x35ddf5f 31 0x137021e365a353c321e30782d0129782401b422181d2e1a6c19181403bd19]⟩,⟨2,0xbbf5ae04657bc48bd8,0x110101021110,[.raw 2 0x35ddf57 8 0x137020104012d02]⟩,⟨2,0x1996e1957757b3dfa94,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020132020604]⟩,⟨2,0x433f19a1484ac5121c,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0xda1520ab0cd4dcbdf0,0x1201001010011,[.raw 2 0x1f7ddf5 23 0x135020604053605340a300f2e052c041e041802171411]⟩,⟨2,0xb0189607e4953688d8,0x210010000111,[.raw 2 0x3df7fd5 29 0x13002053705360a35053405310a2b01270220021d0219041702121919]⟩,⟨2,0x5f0c1973dca4ddaa94,0x110010000112,[.raw 2 0x35f7fd7 27 0x1300205342331052e1424021f041d021b04180217041402132317]⟩,⟨2,0x46619eaf15d1715660,0x1200101010001,[.raw 2 0x1fdddfd 10 0x1340201320223020906]⟩,⟨2,0x1cd960e280bb23d988,0x210101011100,[.raw 2 0x3dddd5f 29 0x13702143505340a330a311430192e01270a24021f0c19041804171919]⟩,⟨2,0x131a091a4e438ad720,0x211001011001,[.raw 2 0x3d7dd7d 29 0x13701330131060a3505340f30052e0a2b01271e240619041802151415]⟩,⟨2,0xa4689a71f0883b8c0,0x1200110100110,[.raw 2 0x1fd77d7 29 0xa3505340f30052e0a2b01271e24061904180215141501370133013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7915.length) := [(0xa1e21ff2647dded460,1,39),(0x71601c0d3ff59c621ac,1,46),(0x6bc66a86b7c87426cd8,3,22),(0x3538d014e6fb1295e6,13,49),(0x2782764466b97f7e410,13,52),(0x14f1c5c5843a914e570,14,20),(0x1aa3c2dd4e6cf30890,14,29),(0x257ed2a2205799f79e8,14,55),(0x7877a6341b0fc2b56,15,49),(0x17dcb49c8d27192ca48,17,53),(0xe14707547b7f0059f4,18,53),(0x92f9f9e388d7fe1328,20,20),(0xc8e4316dd491e5acd8,20,31),(0x839919785802d9ed48,20,33),(0x8ed96826a90dae902c,20,46),(0x3a8f1daf20fe1850dc,20,49),(0xdcac39a059124bafcc,20,52),(0xf63fbf339696b03af0,20,53),(0x69c0ceb98f71e7ccec,20,55),(0x2340eeec5d870447f4,21,39),(0x2233772fc013bb797f8,21,50),(0x8acfabcd17e8e5f758,21,55),(0x4ada3eb7687d2f4562,22,49),(0x1100808828d54d00e50,22,51),(0xdad5ff5a3021317098,22,52),(0x2baf67bc46dc393e5c0,22,53),(0x3a0be56a94174f18714,22,55),(0xce9b57c3aefbf6a60,23,24),(0x34a70fba448564dfba0,23,36),(0x896ef7a27c85f9a9f4,23,51),(0x4e1d8e890b090ff108,23,52),(0x82b83127be9d1545b0,24,24),(0x3b791d77f90b5699968,24,49),(0x20cc27b10a695678854,24,50),(0x14ff0da5d3c525b3a80,24,51),(0x1127215ee5ea22c44f0,24,52),(0xc366751f7daf49ce88,24,54),(0x108277bc07c548870b0,25,25),(0xa19ec1ad5a6b7b98a8,25,29),(0x31e780d6ee570120bc,25,39),(0x2f05c00c663147e1de0,25,46),(0x23e08c1d95f99d1f1f0,25,51),(0x5d55c565f03b2be1c0,26,29),(0x41eb04822c9e35ed4,26,52),(0xacf676ba3930dc5198,27,55),(0xaffce34a939afbf0c8,29,29),(0x47c333a857a6ba4570,29,32),(0x1d9f53f0de5223defc,29,38),(0x1b0e646207fe2ed098,29,39),(0x27022a4335465da97c6,29,49),(0x2c797332f9773e4f88,29,53),(0x1215979b6a4ce43214,29,54),(0xe63d8cc0f5a82ceb28,29,55),(0x52bfb449e0dbe542880,31,51),(0xc1723ff1316292cd38,31,52),(0xd926800eeea982170,32,39),(0x5bb5916b2cc5880644,32,46),(0x1c4e6019613391e70f4,33,52),(0xf9dc06253544a68c9c,33,53),(0x27e15aaa1bc47759078,33,55),(0x2e12cfad8f9f8014b0,36,39),(0x23b992eca1cae17f5d0,36,43),(0xca32db25dea5f736e,39,43),(0x71899e6c96ba633b50,39,46),(0x7516211b01b8a19ec,39,53),(0xace0f97f06a113bbf,40,49),(0x354ce748686f7003bc,41,49),(0x9e946f0ea7b45755a,42,50),(0x8a972f977394d877a,42,53),(0x2e31fac14eff7d30f6,42,55),(0x270f05df2c3b8af6d08,43,43),(0x2a35fc04ce0e166a524,43,54),(0x6fc25f16a9fdd554f18,46,50),(0x1ac67a16ba37376a4e2,46,54),(0xe208772acf19e3dec66,46,55),(0x14d8ae9204b94ee142b,47,49),(0x29c328084b68286d8f,49,51),(0x395f7b851cbb123fe93,49,54),(0x930edd6c4c68181d3e,52,52),(0x5f3f3416cb90aa3e90,52,54),(0x40024b64ba41448a9d0,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t7915 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7915

namespace W113Vega13.C00.N7917
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7917
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7917.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x5d8f5ce7504b15fc30,0x110101011002,[.raw 2 0x35ddd7f 8 0x138020137020204]⟩,⟨2,0x8ac607a773beec21ce,0x110101011102,[.raw 2 0x35ddd5f 8 0x138020204013702]⟩,⟨2,0x425ffb68499b613d76,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x33a442ff02964f27f4,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013702]⟩,⟨2,0x5a0d86f49b2a216288,0x1201001010011,[.raw 2 0x1f7ddf5 25 0x1350206040536053405300f2e052d052c021f041e04181413]⟩,⟨2,0x3138845041d0694d08,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x36cbf77ff1eedb8aa8,0x1001010100112,[.raw 2 0x1f777d7 8 0x137020204013802]⟩,⟨2,0x2c20904e96084328ca,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13702012a012901280127012614214620141a01af11]⟩,⟨2,0x14846197bca7609c76,0x1001010100012,[.raw 2 0x1f777f7 8 0x137020138020204]⟩,⟨2,0x5d697c7f2d1ecc2e6,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xa53a3389b8c6ec126c,0x210010000111,[.raw 2 0x3df7fd5 29 0x130020a3805360535053405310a2b0127021d04190218021202111919]⟩,⟨2,0x3459ae72e6aa4fcfa,0x1011011200011,[.raw 2 0x1d75ff5 10 0x137020a020606012b02]⟩,⟨2,0x14163926cd6161c8e,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x3ace450f8e9ca3e2,0x1201100111000,[.raw 2 0x1f5f57f 31 0x233823371e362835193414310a2e372b03270a1d0e18021455190130020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7917.length) := [(0x250684d786ff35740c,2,39),(0x3b86645990a9f560770,6,29),(0x24a60256560eac7646,6,42),(0x1017c827a4663e3b82,10,39),(0x3f40b8da97cd4ad7b0,14,20),(0x50c5148fd1e2be5ab4,14,48),(0x4ef4eddfff25728f4,14,50),(0xab2d27fbdc6e9b00e,15,52),(0x9ecf1947cc0dbeeabc,17,53),(0x14d92cb3b69c49cd04,20,33),(0xe44ea6f6574f72250,20,39),(0x3583bbb8e26b8ea226,20,52),(0x151c27768abdd754008,20,53),(0xb4a223934cec62eeb2,20,54),(0xb746303abd4c8558a,21,39),(0x5520a8252d387253fa,22,52),(0x1567e4b05a916c40dc,24,29),(0x243fbe44a87a4ac584,24,30),(0xf4e8ec77b329137a1c,24,33),(0x9517b41dd8eeedb9c,24,39),(0x1807af773d0d4ac9c,24,40),(0x7c00070f94c79de8c6,24,43),(0x3f95bf286d71514816,24,50),(0x1320e368c91f86b0b82,24,54),(0x3d594c9396cce1fcd8,24,56),(0x3c7de0ca6c23512468,25,25),(0x15e9b2558cf694980c,25,29),(0x2ad05caf78e1e40d52,25,43),(0x895a84aae61925e866,25,48),(0x4fb2c6b51be074ff02,25,51),(0x21fe85d5821fbd6baa,25,52),(0x554b24f7663f79513c,25,55),(0x504dee4ff5d143c7f6,26,52),(0x5e29813a37b7a853a4,29,29),(0x9e7c95dff552271d88,29,31),(0x2145e8498892d45ea,29,39),(0x16534bc25bb9b036230,29,49),(0xdd790b9611535fcf46,29,50),(0x36679f73f05691545e,29,54),(0xb22cd7125c65cc4fc2,29,56),(0x142e5dd3779f2bf7b92,31,48),(0x107d8f69afe8f12a89e,31,50),(0x2c9f8f01153f25f9a62,31,54),(0x20ea8e636a168d7c0,32,32),(0x1d9f5024fdbc2a9680,32,39),(0xa668d970838fe1566a,32,43),(0x67391eea592d415e12,32,46),(0x39b8939627aa26a636,32,49),(0xab2d27fbdc6e9b00e,32,52),(0x46828bbb5804364a04,32,53),(0x1480053d378688b3b6,33,39),(0x119a8ae09686da3cd98,33,46),(0x31443c2cb9eef5cc0b6,33,49),(0x3681676cf020e263a22,33,50),(0xb1e5ffcf2d8c265af4,33,51),(0x2e67d3e667bfddcb336,33,52),(0x1026f98dcf87c8dff6,33,53),(0x1897bc4a9880ab663fc,36,49),(0x981f183075f31c1f1,38,52),(0x2d417fe2b9d2f6c90,38,53),(0x893500d9268005886,39,47),(0x1a6bc3dd8c48531e65,39,53),(0x10f246caf076ebef7b,40,52),(0xb6ab1d13e7c8847a9,41,52),(0x2c656f7e3083fa54a64,46,54),(0x163d28bf1bb5549925e,47,49),(0x143159b2dadb50243f8,48,48),(0x1ad4601c33dd3f70349,48,55),(0x4f002d006de6eb60d3,49,50),(0x2769ef94e43ddcca120,49,53),(0x4613d06508e69b4c855,49,54),(0x19e7297bbf3ce91ba5e,50,56),(0xb7d8dcc9f3d04edc42,51,54),(0x2cab85f46a800dabd66,53,53),(0x14b6c42efcd79797b60,53,54),(0x2c048018c4b0cb927d4,54,55),(0xd0364a24f2feb8267d,54,56)]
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
theorem conclusion : AffineWireTree.Solves t7917 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7917

namespace W113Vega13.C00.N7918
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7918
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7918.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x217e916c9c60bd986,0x110101211001,[.raw 2 0x35ddd7d 19 0x19370533053101280a240a210c201e0f013802]⟩,⟨2,0x64f9fa66b54bbf34e,0x2110101011001,[.raw 2 0x35ddd7d 10 0x1320131012f06013802]⟩,⟨2,0x626ca25dc1c80bb42,0x1001010200110,[.raw 2 0x1f77fd7 19 0x1380219370533053101280a240a210c201e0f]⟩,⟨2,0x3efd098ffab0bb072,0x1201001010011,[.raw 2 0x1f7ddf5 25 0x1350206040536053405300f2e052d052c021f041e04181413]⟩,⟨2,0x2f088a5886b59b544,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x53eaee13251bb2c2a,0x2001010100110,[.raw 2 0x3f777d7 10 0x1380201320131012f06]⟩,⟨2,0x854e85f9f14b140da,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x629f59d46866cd0ae,0x2110101010001,[.raw 2 0x35dddfd 10 0x12f0201380132013106]⟩,⟨2,0x928e18f27c5ea67c8,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13702012a012901280127012614214620141a01af11]⟩,⟨2,0x14730e996e1a8b0f6,0x1001101111002,[.raw 2 0x1f5d57f 21 0x53805340a31052e0221021d041702140f11013002]⟩,⟨2,0x4571242335a7f53b4,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020132020604]⟩,⟨2,0x2d383eb02d60b7170,0x210010000111,[.raw 2 0x3df7fd5 30 0x1300219367d35323419324b314b2b092701262820141d0a19321701e119]⟩,⟨2,0x3fd078104ca002aea,0x210010001111,[.raw 2 0x3df7f55 35 0x132013101300619382d3705360a3537341431192b022702261020161d06190418551b]⟩,⟨2,0x3f6a44e58ab68bc2e,0x110010000112,[.raw 2 0x35f7fd7 21 0x13002053805340a31052e0221021d041702140f11]⟩,⟨2,0x16e7330d17c4d5852,0x1201101110000,[.raw 2 0x1f5d5ff 35 0x19382d3705360a3537341431192b022702261020161d06190418551b01320131013006]⟩,⟨2,0x4f4dd7de00f24dc8c,0x1011010211000,[.raw 2 0x1d77d7f 27 0x1360219380a370a340f310530052e052b0a240620081f061d0f17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7918.length) := [(0x1d4af04b304c2ab3ac,6,27),(0xeb2748991e10d0340,13,49),(0x4b2b439b4ca0b9584,14,25),(0x676d81ffff0693dbc,14,36),(0xc6ff9892e0f9b6fae,14,54),(0x171021fb5d6951038c,15,49),(0xf1d90e65b6f85567e,15,52),(0x28ede3fe4ddcfbae0,17,50),(0x26fec04d67cf622ae,18,54),(0x21c15f90a527570a36,20,50),(0x19824914b600a4a92,20,52),(0x2e291bcab44db61f4,20,53),(0xc05d9febf811c40,21,48),(0x1b996d46ebc26cac,22,25),(0x3f0fec20a64600210,22,52),(0x11db97e2bcd5b07080,22,54),(0xcdd04158a6f3feac4,23,29),(0x13417ba26a2a296e6c,24,25),(0xeb73ffe6293a49e78,24,30),(0x62801092e253df10e,24,33),(0x35979e64c852c05a4,24,36),(0x765c27cdb085ccb70,24,43),(0x87588441823e39664,24,49),(0x17499fb2b40914d42e,24,50),(0xd3415a49764d38776,24,51),(0x8bcc72efec7f0fe5c,24,53),(0x2916572d390633a2e,24,55),(0x67ee022a71180f962,25,33),(0xa293c5e0f69b31f8c,25,46),(0x7f51f65e02fb46b8,25,49),(0xaffb3b12857d997a4,26,49),(0xc9f4222afd14233da,26,52),(0x13e0a880fa25f23068,27,54),(0x1d751613ffd10d3a44,28,52),(0x44528424cc9c901ac,29,29),(0x24c8d25adfbf4a7e0,29,31),(0xb911a552d45a675bc,29,32),(0x158e9a6ecb6cfd22,29,38),(0x482651698bf01f24,29,39),(0x304e93d4d2f73dff84,29,44),(0xc039394d81b03d18c,29,46),(0x7d5e001d06cf391c4,30,49),(0x2e855164497700882,30,52),(0x295eb3aaca98e0ce8,31,31),(0xbd7c16d899d682b7c,31,32),(0x2845faaf19d9d7b3f0,31,44),(0x478e6b04715563414,31,47),(0x32348a33045f0b9064,31,48),(0x555377efc2a83e2f8,31,54),(0x15476c37e52ce9ee2,32,38),(0x21d909b51532d0004c,32,46),(0x3b2324e3640f61218,32,50),(0x586984cf2af62eb76,32,51),(0x1d88a0cca9744aeef,33,39),(0x2f87fbff9090f77d7,33,43),(0x64d913f9c30e00b4b,33,50),(0x3a92fd6d46cf3ff0ea,33,52),(0x11963b8d02a2ea2963,33,53),(0x127d654952f61d4246,33,54),(0x1f6840943bcb504de,36,38),(0x28c9d35fb3f0127cc,38,46),(0xe7c1213cd4c62720,38,49),(0x2e28e24abee21a9e4,38,52),(0x14a3d3dd5f11018f,40,52),(0x3156a8cc525875358,40,54),(0x9df7e5cdcc06091e,41,49),(0x100cff4555c9a4861,41,52),(0x2630211506b30f214,42,52),(0x77487950fe0c7e529,44,47),(0x2b1935a87b6c7f7817,46,54),(0xff88886980e177236,47,50),(0x246e8a7b300695a9ce,48,48),(0x2d80a31d71e04343c2,53,53),(0x10bbb7abe699a0d02,53,54),(0x26294f963b269e0084,53,56),(0x1a92af6d112144f9c0,56,56)]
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
theorem conclusion : AffineWireTree.Solves t7918 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7918

namespace W113Vega13.C00.N7921
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7921
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7921.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,37264,0x110101001112,[.raw 2 0x35ddf57 12 0x13601320131020a08012d02]⟩,⟨2,0x2fa7e,0x201001010011,[.raw 2 0x3f7ddf5 32 0x137024b34323164304b2e192d02280227062664240a1f14181e163c1002931b]⟩,⟨2,71246,0x1001010111002,[.raw 2 0x1f7757f 12 0x1320131012d060136020a04]⟩,⟨2,56167,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1e961,0x110101000112,[.raw 2 0x35ddfd7 12 0x136020a0401320131012d06]⟩,⟨2,0x2d411,0x1001010110002,[.raw 2 0x1f775ff 12 0x12d02013601320131020a08]⟩,⟨2,0x36b0f,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,4743,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x135020604012e020704]⟩,⟨2,59700,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,4264,0x1200101010001,[.raw 2 0x1fdddfd 23 0x1340205371933053201270a230a20081a021802161e13]⟩,⟨2,35844,0x1210110101100,[.raw 2 0x1dd775f 32 0x4b34323164304b2e192d02280227062664240a1f14181e163c1002931b013702]⟩,⟨2,916,0x211010101110,[.raw 2 0x3d77757 23 0x5371933053201270a230a20081a021802161e13013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7921.length) := [(17271,0,0),(34527,0,1),(34436,0,2),(33891,0,3),(33911,0,4),(33488,0,5),(34266,0,6),(34105,0,7),(33867,0,8),(35104,0,9),(34088,0,10),(33495,0,11),(33661,0,12),(17210,1,1),(34366,1,2),(33979,1,3),(34364,1,4),(33924,1,5),(32525,1,6),(33560,1,7),(33107,1,8),(34489,1,9),(34561,1,10),(34036,1,11),(34288,1,12),(17606,2,2),(34100,2,3),(33674,2,4),(33113,2,5),(34283,2,6),(33394,2,7),(34472,2,8),(35226,2,9),(33916,2,10),(33652,2,11),(34196,2,12),(17061,3,3),(33963,3,4),(34080,3,5),(34127,3,6),(34083,3,7),(34206,3,8),(34037,3,9),(34068,3,10),(34096,3,11),(34109,3,12),(26032,3,38),(0x2dade4,3,49),(16906,4,4),(34302,4,5),(34652,4,6),(34798,4,7),(33877,4,8),(34260,4,9),(33929,4,10),(33703,4,11),(33599,4,12),(17675,5,5),(33098,5,6),(34319,5,7),(33205,5,8),(32656,5,9),(34210,5,10),(34697,5,11),(34355,5,12),(17454,6,6),(33050,6,7),(35963,6,8),(32919,6,9),(33775,6,10),(34795,6,11),(34439,6,12),(6241,6,14),(0x14a68e,6,20),(0x9ade9,6,29),(0x1ba93,6,39),(0x25d39a,6,51),(0x2ce4c2,6,52),(0x173ca2,6,54),(17103,7,7),(33742,7,8),(33371,7,9),(34669,7,10),(34384,7,11),(34172,7,12),(18021,8,8),(33799,8,9),(33475,8,10),(34233,8,11),(34022,8,12),(17938,9,9),(34779,9,10),(33398,9,11),(34126,9,12),(17165,10,10),(33539,10,11),(33759,10,12),(0xb0df5,10,32),(0xbf194,10,49),(0xbd335,10,52),(0x71e50,10,53),(17100,11,11),(33987,11,12),(17032,12,12),(68847,12,22),(0x25e4f5,12,36),(0xb1561,12,46),(0x1dd650,12,48),(0x21588c,12,49),(0x8791c,12,52),(57025,13,20),(0x6ecc1,13,49),(0x5b375,13,52),(4534,14,20),(0x69f37,14,50),(0x3f9cc,15,49),(78754,20,25),(13610,20,38),(8024,20,39),(0x1d310,20,52),(0x3860f,20,56),(16332,21,24),(0x1981f,21,25),(0x26083,21,56),(0x6bc83,22,50),(0x737d4,24,25),(60606,24,29),(0x5f60b,24,35),(0x16c1ac,24,36),(34221,24,39),(0x1992a1,24,46),(0x43805,24,47),(0x62fa5,24,49),(0x2c60d,24,51),(0x4c4ab,24,53),(39331,24,54),(0x843c1,25,46),(0xb972d,25,49),(5175,25,54),(26806,25,56),(74314,29,29),(0x1db15,29,55),(0x27d92,29,56),(2681,31,50),(0x2d539,32,36),(87340,32,45),(0x685ba,32,46),(0x89d32,32,49),(0x109d39,35,36),(28044,36,39),(0x259641,36,46),(0x2682e,36,49),(1125,38,49),(17913,39,50),(61687,39,56),(0x45f71,45,56),(44594,46,50),(0x11863d,46,56),(0xc9f07,47,50),(0x37096,48,50),(0x128403,49,50),(0x7759b,49,53),(0x15d691,50,50),(0x69312,50,52),(0x13c14e,52,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1608,![19,2,33,0,-4,-40,13,-18,22,38,0,-14,-1]),(484,![14,-20,-31,0,28,-16,4,40,12,10,29,-15,-25]),(90903,![2,1,0,0,-2,0,0,2,1,-2,1,-2,4]),(21,![19,-26,3,0,31,-17,-40,-32,6,-22,17,20,17]),(1786,![11,26,4,-2,0,4,-40,5,-39,28,16,-14,-2])]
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
theorem conclusion : AffineWireTree.Solves t7921 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7921

namespace W113Vega13.C00.N7924
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7924
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7924.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3904fe925c4a,0x102001010011,[.raw 2 0x37fddf5 21 0x13702053a0538052e041802160214020e0a0a0f11]⟩,⟨2,0x1a97f1322134,0x110201010001,[.raw 2 0x35fddfd 28 0x13a02283828360f3519320f2b0127141a06190a1820140413018217]⟩,⟨2,0x22d34b8bbda,0x110101011002,[.raw 2 0x35ddd7f 23 0x1390205380a360a350a300a2e06190618041604151913]⟩,⟨2,0x73e3ac787930,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x7e426cfd9866,0x1001010110002,[.raw 2 0x1f775ff 12 0x12d02013601320131020a08]⟩,⟨2,0x51595ac6e26c,0x110101001112,[.raw 2 0x35ddf57 12 0x13601320131020a08012d02]⟩,⟨2,0x2f34412d5598,0x100201010011,[.raw 2 0x37fddf5 23 0x137022404053a0538052e041802160214020e0a0a0f11]⟩,⟨2,0x1aec3a5ef0b0,0x1001010111002,[.raw 2 0x1f7757f 12 0x1320131012d060136020a04]⟩,⟨2,0x1848f510aef4,0x1001210101110,[.raw 2 0x1f77757 28 0x283828360f3519320f2b0127141a06190a1820140413018217013a02]⟩,⟨2,0x18968923c55c,0x1001010210011,[.raw 2 0x1f77df5 21 0x53505320a2d0a22022106190214140f012e020604]⟩,⟨2,0x187c83eb6ff4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x2c0f645cbd24,0x110020000111,[.raw 2 0x35fffd5 25 0x130020a3919380535053202210620081908180214040d2315]⟩,⟨2,0x24f8f50fb62e,0x110010000112,[.raw 2 0x35f7fd7 27 0x13002053a053605341931052e0221021d02180617061402132317]⟩,⟨2,0x54712bc6a9fc,0x1012110101100,[.raw 2 0x1dd775f 21 0x53a0538052e041802160214020e0a0a0f11013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7924.length) := [(0x4f5deaf19d60a,2,12),(0x66b85ae0f7238,3,3),(0x147c32e3a7d36,3,12),(0x40e8cf9f482ae,3,49),(0x3b3fe50d6bb26,4,46),(0x16885420f1d34,4,56),(0x175e6a5d065d0,6,14),(0x3acd2d22473b8,6,20),(0x14266fd8e588,6,39),(0x8488a8bd6a02c,10,10),(0xfe6048ab2b40,10,24),(0x7058ec03ddb4,10,49),(0xf41498e67a2a,10,58),(0x1d48e3f5c59c4,12,12),(0xb46e04808082,12,14),(0xc3a51cbbc940,12,26),(0x403ddaa28b1,12,39),(0xdf905e822de0,12,48),(0x83a7f87301283,12,50),(0x3ed21d301555,12,53),(0x1eb39b3e6d82f,12,54),(0x6adbe96f858a,13,49),(0x1025ec8cbc30,13,54),(0x83abd2a2d094,13,58),(0x286acb1c55d4,14,14),(0xd90e2765aec,14,20),(0x226ae9f472b8,14,33),(0x17a47352d0b48,14,50),(0xb1016665d2fe,15,49),(0x2f28be011150,16,48),(0xea136e515d90,20,24),(0x394ad5bac28c,20,33),(0x5f790d16746c,22,50),(0x3ca168fed52c4,24,35),(0x1c7208a99e0d0,24,36),(0xd3cf4abfe90,24,39),(0x9735fee38606,24,46),(0x11c1098fb7208,24,49),(0x6fb9826d8fc,24,51),(0x68ca9e086bba,24,53),(0xf238efc39b08,24,58),(0x3b71bb34faa90,25,35),(0xb62b965a4a92,25,46),(0x8348f326effc,25,52),(0x5ecf66710004,25,53),(0x2214c90b7732,25,54),(0xed233cd925fe,25,55),(0x5923aa486c4c,25,56),(0xd2dc3c619d0,32,32),(0xd4d7ae1a9f90,32,36),(0x4ef24ae899b0,32,43),(0x196c5a8a09f3c,32,46),(0x76150bd4dfaa,32,49),(0x2727a38f06aa,32,52),(0x758bc176da50,32,53),(0xcdf417f7d7ce,32,54),(0x33589ab1ed80,32,55),(0xfa6bfc787b6c,33,50),(0x765211e75d18,33,52),(0x342e79caa3ba,33,56),(0x1d6a823f70dc,33,57),(0x3940e7b35d92,33,58),(0x50bd02ea7abc0,35,35),(0x46d9e57d47cce,35,53),(0xca50e2cca99,39,53),(0xcb794721c3d4,46,48),(0x2d31b5c40adc4,46,50),(0x394931a85483d,47,49),(0x164dd7a02e456,48,49),(0x1d8c2121225f6,48,50),(0x563276d171f9,48,52),(0x742482d8d8e2,48,53),(0x11897dc421e49,49,50),(0xffa6841cd1d2,52,55),(0x1d2f277c1de5d,53,53),(0x179067e3ebad0,53,54),(0x8a82f445bb61,55,55)]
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
theorem conclusion : AffineWireTree.Solves t7924 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7924

namespace W113Vega13.C00.N7925
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7925
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7925.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2e8ed9f8f100fd8,0x110101010021,[.raw 2 0x35dddfd 10 0x1370224020a06013a02]⟩,⟨2,0x28b151784e67506,0x110101011002,[.raw 2 0x35ddd7f 29 0x139025a3a78361e351e3001962d1e2b012a0a1a0c1624151814028917]⟩,⟨2,0xbb59904463fdc8,0x1001010101120,[.raw 2 0x1f7775f 10 0x13a0201370224020a06]⟩,⟨2,0x6d4174694d10c14,0x1001010102110,[.raw 2 0x1f777d7 6 0x13a02013902]⟩,⟨2,0x72436a3a351a60,0x100101010021,[.raw 2 0x37dddfd 10 0x137022404013a020a04]⟩,⟨2,0x1bbf4f8278381c4,0x1200100111100,[.raw 2 0x1fdf55f 21 0x53a05350a34052b04200218021602100f11012c02]⟩,⟨2,0xa1da81cabcdcde,0x1001010201110,[.raw 2 0x1f77f57 35 0x13a0201d23955362830282f01fa2e01aa2d0729502402215420201d5219221503a41b]⟩,⟨2,0x199b5af2ef5cf98,0x1001010110002,[.raw 2 0x1f775ff 12 0x12d02013601320131020a08]⟩,⟨2,0x2027184e55f9634,0x110101001112,[.raw 2 0x35ddf57 12 0x13601320131020a08012d02]⟩,⟨2,0x99ca692ddb5fc36,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x35622162d97626,0x100101210001,[.raw 2 0x37dddfd 36 0x4b392838018c364b344b3301912e6e2d462b012846243a200e1d6419029d1b013a020a04]⟩,⟨2,0x148f6ffebe0d6c6,0x1201011010011,[.raw 2 0x1f75df5 33 0x4b3a4b3702c5354b341932193001280e26018c1f0196190a181e0d03db19012e02]⟩,⟨2,0xc5f723e3be230e,0x110020010111,[.raw 2 0x35ffdd5 8 0x130020404013802]⟩,⟨2,0xf7b36932e0f654,0x110020000111,[.raw 2 0x35fffd5 25 0x130020a3919380535053202210620081908180214040d2315]⟩,⟨2,0x9a5dac09c9f772,0x100101001112,[.raw 2 0x37ddf57 12 0x1360132013106012d020a04]⟩,⟨2,0x15adcd3490ea86c,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x304dbac8db66b3e,0x1001010210011,[.raw 2 0x1f77df5 21 0x53505320a2d0a22022106190214140f012e020604]⟩,⟨2,0x106be24a4c6fcb2,0x110010000112,[.raw 2 0x35f7fd7 29 0x130020f36053441310a2f0f2e0a240421081d061810170c1404135a19]⟩,⟨2,0x1d0a5e7eec0c77e,0x1210110101100,[.raw 2 0x1dd775f 30 0x193a5f383c342330782e012a01280a1f18161810520f180e02c519013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7925.length) := [(0xc03245c64ace574,6,14),(0xd5737dcb1ad24b8,6,29),(0xa32dae71dc11da,10,39),(0x2db08095333ed9c,10,40),(0x181570379209fd0,13,20),(0x3601abe11c64510,13,29),(0x34167cef426fe98,13,49),(0x6826f33ce484a5a,13,52),(0x795e40d29f4620,13,54),(0x57c2adcb4be98e8,13,56),(0x1bc99c72337c4a8,14,20),(0x57013ef06c91de,14,39),(0x1145845d31502c88,14,50),(0x5496208fd5f0544,14,52),(0x68931d53c17bcae,15,48),(0x11cc66bab64522ce,15,49),(0xf74cd963cb0bf8e,15,52),(0xdcaaaa8de0a20d0,16,24),(0xc3c9ed9321854,20,29),(0x2ea3e2d2e3dd264,20,55),(0x7d95bf69ea3e18,21,21),(0xca4aad8323fd20,21,25),(0x4d0218a0942c438,21,52),(0xbb401f45fa44ec,22,32),(0x7cae3bc94755498,22,36),(0x9c80fe8366e6040,22,47),(0xa0a9b23bf76e926,22,48),(0x6fb298af39bcdd8,22,50),(0x19fb5d5d356f31d2,22,58),(0x12d2a770e3ec61e4,24,25),(0x827c15a9f9ae904,24,29),(0x27db48cdd11834,24,30),(0x142a334cd00b54,24,39),(0x1a6d6a059a2a60,24,40),(0x263ba63fe7d27858,24,46),(0x99dde02ce40055a,24,49),(0x3f0ef3be7ca7342,24,53),(0x14fd5401c4e88308,24,56),(0x14f98f254f57e434,24,57),(0x264f2b0346aafe8,25,29),(0x686c93163e1ff24,25,46),(0x2a91a3d62530146,25,48),(0xf800ad7873a593c,25,49),(0x598935c96252596,25,54),(0xadd4f94b9dd7202,26,48),(0x3f77e3b5b72e844,26,52),(0xea7d1daddb7918,29,29),(0x22595aa581bb52e,30,52),(0x61129cd6013c234,31,47),(0xd23854aa635a92,31,48),(0x21558c9b07995aac,32,36),(0xf086c1968cf73c6,32,45),(0x254a844bdf703a5e,32,46),(0x15856394493ecb6,32,49),(0x45756b3e87b0176,32,54),(0xbf5a39deba886c,33,39),(0x293a893c349c042,33,50),(0xffa0b5eea885d98,33,52),(0xe2b02d9bbc8099e,33,58),(0x17d959a1510be9f,38,58),(0x448b6ad4dc4b23,39,58),(0xd9d72ad067aa78,40,48),(0x7394ea2bcdf12cf,45,48),(0x5ccb44eae7de41a,46,58),(0x18aad80f2315cbb,48,48),(0xfcef434c4e9fa72,48,49),(0x2e83b4e20dd079a,48,52),(0x381146e82345de4,48,57),(0x18884d27ccd6a1a5,49,49),(0xdf0aad0aec1687b,50,50),(0x12dc51ff0867b94b,53,53),(0x5385594f7a0c61,53,58),(0x3810f9ac95360914,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t7925 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7925

namespace W113Vega13.C00.N7926
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7926
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7926.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x74a8838ca534b9eda92,0x201001010011,[.raw 2 0x3f7ddf5 31 0x1370201b9385034503001b92e012a0a1f2a160a122a1001880f2a0e048d17]⟩,⟨2,0x16fbe03124df705a5422,0x1001010110002,[.raw 2 0x1f775ff 12 0x12d02013601320131020a08]⟩,⟨2,0xc78d6e12de1f35958ae,0x110101010021,[.raw 2 0x35dddfd 14 0x1370224020a0601390132013106]⟩,⟨2,0x7d2db9424b2754884ec,0x100101211100,[.raw 2 0x37ddd5f 38 0x283905382337233405322331412b01272a201a1f0c190c180187190139013301310224020a0a]⟩,⟨2,0x1f18da7edfc39935aa66,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x10d7453ada61eb4cb924,0x110101211100,[.raw 2 0x35ddd5f 28 0x12a012901280127012614214620141a01af11013901330131022408]⟩,⟨2,0xae5c7564caeb166539a,0x110101000112,[.raw 2 0x35ddfd7 12 0x136020a0401320131012d06]⟩,⟨2,0xf9bca9937b1aee55d0c,0x1001010101120,[.raw 2 0x1f7775f 14 0x139013201310601370224020a06]⟩,⟨2,0xf01af6d6ede43424d8a,0x1001010200110,[.raw 2 0x1f77fd7 21 0x1390205330531192e01280a240a2102200a191e11]⟩,⟨2,0x5b58515a4e6f055c46e,0x1011010100120,[.raw 2 0x1d777df 14 0x139020a04013701320131022408]⟩,⟨2,0xd2ac27e32d0ea6f458,0x1011010101120,[.raw 2 0x1d7775f 14 0x13901320131020a080137022404]⟩,⟨2,0x1b139ec23a4f0b48958,0x100101001112,[.raw 2 0x37ddf57 12 0x1360132013106012d020a04]⟩,⟨2,0x13627a3f83650315200,0x110101210100,[.raw 2 0x35ddddf 38 0x196397d347d30192d04290126322401d2203c1d28183215039017013901330132023102240a]⟩,⟨2,0x7914c41ed5563c68cb2,0x110020000111,[.raw 2 0x35fffd5 23 0x130020f380f320a31052f0420021d06190618020d1913]⟩,⟨2,0x107f1ad9de969de9b0d8,0x1201011010011,[.raw 2 0x1f75df5 30 0x193832374b35323419321930012704261e1f141a2819140d01af19012e02]⟩,⟨2,0x3b19aa6f225bf3836a,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x19da54fc5167bd416fc,0x2001010100110,[.raw 2 0x3f777d7 10 0x1390201320131012f06]⟩,⟨2,0x7fc233d1e040553fcce,0x110010000112,[.raw 2 0x35f7fd7 29 0x130020f36053441310a2f0f2e0a240421081d061810170c1404135a19]⟩,⟨2,0x1a9ff90974c8a18daae,0x1001010200011,[.raw 2 0x1f77ff5 28 0x13901330131022408012a012901280127012614214620141a01af11]⟩,⟨2,0x7e2f71919f1065bfde0,0x210010000111,[.raw 2 0x3df7fd5 23 0x1300228384135012802270a211a200a190a180a125a13]⟩,⟨2,0xd705dddcc26a3abb7c,0x1200110101100,[.raw 2 0x1fd775f 37 0x323901af3801af34323201af3102ac30192e01962b0427012632183c1002c5190137020a04]⟩,⟨2,0x1d834c373a92d3afb4e,0x1210110101100,[.raw 2 0x1dd775f 31 0x1b9385034503001b92e012a0a1f2a160a122a1001880f2a0e048d17013702]⟩,⟨2,0xb7ec5e884aa04ea59a,0x100101211001,[.raw 2 0x37ddd7d 31 0x5381e3705340f332d311e2e282b0128502404200e1f0e194b190139020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7926.length) := [(0x9d699b30d64241cb854,3,38),(0x6d313e5063e156e0b46,3,40),(0x6561ecbf1e10577f9d58,6,29),(0xdeda86779875c5bf67c,10,40),(0x9f37f8df267b23a2dc2,12,39),(0x8904da9ead550de65d4,13,14),(0xc5dfa48f07fd0efdad8,13,29),(0xc3fe925ea5e314909ce,13,49),(0xcf52813c8359397882,13,51),(0x30a3966aa56bb7f9a3d8,13,56),(0xbfd7598f078880575fe,14,47),(0x4bd3d10fec01b69048c8,14,50),(0x4ace858c0294ab15078,15,48),(0x28e9aca6ba3a55203410,15,49),(0x144393850dd5b06c6a8e,15,52),(0x4b6418c057adbe96266,15,53),(0x390ea48efc53c0331f18,16,24),(0x5e3ee2dce9e4c7d8058e,16,48),(0x2b825662b88f92a7a3aa,16,49),(0x246f820ab8eda45faae4,16,57),(0xda9eae2939db7f1ae4c,17,50),(0xd41904b9da547e78b46,20,47),(0x2aab59ce34ca285272c,21,21),(0xa0c4d6a0bfcfad7110,21,25),(0xbb844c575ab446e41ae,21,47),(0x1bac476d0177a4a5c406,21,57),(0x57cafe3d5805b07fffaa,22,50),(0x24a17c4f82ea845d40c,23,56),(0x30d6aeb9d585b40849fc,24,25),(0x1082f1fe2c258715b6f0,24,29),(0x5f148d94e6874af4a44,24,30),(0x5ab2d168d9a7ecd07964,24,36),(0x714bd1161e60ce398a,24,39),(0xee3845ec898d48f80c,24,41),(0x66b14287711cd2a786ee,24,46),(0x3f37d200a14d4fc44e60,24,51),(0x15808bbef96fb0035ee0,24,56),(0xb841707dec4543bcf7c,25,29),(0x31149ad2b40f1654abc8,25,46),(0x78a1a6407ee55d12ce0c,26,49),(0x93d8c2747a73811a8f2,26,52),(0x53d06726e0630ca2754,27,47),(0xdf0e6dff5912cb507d4,29,29),(0xcdb27466760ea6deb30,29,56),(0x12e6ec691ad29b1b4400,32,32),(0x87b89a63a6240c08b384,32,46),(0xe73782595af24087c8e,32,53),(0x1f7cd8b0670f04dc426e,32,57),(0x602f86d4b3b4b489802,33,39),(0x4f69b4e1fe10b4cf28c2,33,47),(0x74042270d781d4d2e8ec,33,50),(0x2833c2bb04adf2da5d30,33,51),(0x6069ced3dc88b8a0b3a8,33,52),(0x1486ef83522acb5e7468,33,53),(0x7e257fb89468b60503e,36,38),(0x116c3ca96b159db1f68,36,42),(0x788df8104273292233d,38,47),(0x7bbafef15758d28be8,38,50),(0x1c6dbdbc83c53f27cf4,38,52),(0x8f36255662168fb7699,38,55),(0x4a7fad6359f93028fba,38,56),(0x2fb1a95f9a00a382fa5,39,50),(0x6c7194520b5b824a332,39,57),(0x230a81a42c34d6cd89,40,49),(0x2dc4c07ee57fe5c6c4c,41,52),(0x5ff23776c4957f6c5f,42,47),(0xf8fa2b3f8a83016677,42,52),(0x37ba97c962a1ff321cc8,48,48),(0x5a1bd444e5bc96215eb8,53,53)]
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
theorem conclusion : AffineWireTree.Solves t7926 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7926

namespace W113Vega13.C00.N7927
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7927
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7927.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1c0c5a75abebfc40c9afa,0x2101001010011,[.raw 2 0x377ddf5 8 0x135020604013702]⟩,⟨2,0x3339434f05ef8a92737c4,0x1001010110002,[.raw 2 0x1f775ff 12 0x12d02013601320131020a08]⟩,⟨2,0x1b8ee1112f2993f9411e0,0x1001010111002,[.raw 2 0x1f7757f 12 0x1320131012d060136020a04]⟩,⟨2,0x47796c85f3e2b13f02bd2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3b3ebb3eb7b0c26c0748,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x14d6022f1fec6a02434d8,0x1201000010011,[.raw 2 0x1f7fdf5 25 0x1350205370534052e0a2c0a230220021f021e04180a060f15]⟩,⟨2,0x1f3cb37b9226556954cca,0x110101000112,[.raw 2 0x35ddfd7 12 0x136020a0401320131012d06]⟩,⟨2,0x1dc9417f5278f1bfa40c8,0x110101001112,[.raw 2 0x35ddf57 12 0x13601320131020a08012d02]⟩,⟨2,0x2159dfd988b00168e4c9c,0x1001010210011,[.raw 2 0x1f77df5 21 0x53505320a2d0a22022106190214140f012e020604]⟩,⟨2,0x1c761ae8cf6e51f9a356,0x110010000112,[.raw 2 0x35f7fd7 27 0x130020537053605341931052e0221041d02180617041402132317]⟩,⟨2,0xaff71a7c26f71a19ef62,0x210010000111,[.raw 2 0x3df7fd5 29 0x130023235193419323231192b0128042714200a1d0a190a180a176419]⟩,⟨2,0x369929ef838af3fa3af58,0x2010110101100,[.raw 2 0x3dd775f 8 0x137020135020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7927.length) := [(0x1c4ba6db07d71ed85214c,2,29),(0xb29c50e75e15af5abb2ec,6,29),(0x7e08e6e2cf3b62519d12,6,39),(0x4104c823fc7e5d0ff334,10,38),(0x54c4f0b87b97f47525e0,13,14),(0xbd80656f5d90b2e421f46,13,49),(0x199d02ed03eb7262dcd42,13,54),(0xf3b95082d3d0c8e0921c,14,14),(0xf008f94106aa524fd6c0,14,25),(0x5a8baf89b2b062b439dc,14,29),(0xc487afe5fefba64a567e8,14,50),(0x337798c8d2714107f1aca,14,53),(0x1898522400d9664ac0b5a,14,54),(0x732670584715ed2004d40,15,49),(0x4362a8a17cf99f5d16572,17,53),(0x17af98845c5bdbf74b57c,20,32),(0xe967b19c44b912e14fba,20,48),(0x77a611ffa766bd0f418c,20,49),(0x4a6c2d307c0a82715d8c,21,24),(0x240a8d292de39fcf6dbb8,21,25),(0xd0b4e4a359a33e9032e4,21,50),(0x87e219020ce675217b7a,21,51),(0x2cb39d085ab5aca2d9dc0,22,24),(0xdd2b91682142c1326d6dc,22,50),(0x16a3f4fda4b9f6be40c20,22,55),(0x64ef3a2c46a28055b8f28,24,25),(0x21b376f7a090dc2abcef0,24,29),(0x27ccfa86499d3036b96dc,24,30),(0x1e33d0525e8b28c615de0,24,33),(0x6be04039eb0ebfd8b496c,24,36),(0x838b284607766b647d94,24,39),(0x1fbf7e236bff6799ccd8b8,24,46),(0x2c765cbb9fce55eaa7148,24,47),(0x4ee0ac80a952ded4e027a,24,49),(0xc245af2d7e025b425f52,24,54),(0x7833cb659b6d78b8e170,25,35),(0x8afa5ccb5ec6c20e6b0,25,39),(0xb80df52c8faffc5de25a,25,45),(0xcf8e7ba9478381bc6674c,25,46),(0xad4c884dba4e8dfc66b62,25,49),(0xe25d36d83eb8f6c290a6,25,51),(0x48b3b883bc766b1939838,25,53),(0x10c4e73b428e76edb13b4,25,54),(0x6060052b299b23d965b0a,26,49),(0x570c56e396e134de64f5e,26,53),(0x223247b73083aa49f1180,29,32),(0xf9da097d890252d03b4c,29,48),(0xd94d1d1faafe4e743988,31,33),(0x8ad8ae8142c9f57ff2c,32,32),(0x11e227ee62b45cbf1316,32,39),(0x47f29fbd1c35c93454e,32,40),(0xcc542a4a98b5a1c8b6c30,32,46),(0x7a9d9e8f39417c302004,32,49),(0x557db349f94929b8dabc0,32,52),(0x1c542fc85715a1a1f097a,32,53),(0x4a731046220e6c8906c4,33,39),(0x8303e3031d68f1d21adbc,33,46),(0x1517cc80b7b9e17fd5e2a,33,49),(0x20e8c79a5a55a693a1d60,33,51),(0x20e8c79a5a55a693a1d60,33,52),(0x153ba1a379ed0dfe23736,33,54),(0xd3eff5b7f095da3cfc3,38,49),(0x648e4e22e14dcf56acb3,39,48),(0x3ad2c58eef68cbe383e5,42,48),(0xf101a35bae690658965fb,47,50),(0x4a68a20d6735437eefddd,48,52),(0x6b8262187839d68bacd83,49,49),(0x4b923049b7e9fd640ef0,50,54),(0x2ede7581034dca7775b25,50,55),(0x235e9091c9cce68e6699f,52,53),(0x7546399012999206922ce,53,53),(0x1273f61073c1609b294b0,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x26f4e13e58e060a60a700,![1,-1,0,0,1,2,-4,-1,-1,-1,2,-1,-1]),(0x2e6f128b37ba647faa364,![2,-1,2,0,0,-4,0,-2,4,2,4,-2,2]),(0x183d126e030abe01ea644,![1,-2,-4,2,2,-1,-2,3,-1,-1,3,0,-1]),(0x8201ed0abd66f218aa0,![3,1,0,-1,-3,-2,3,4,-2,0,0,-1,0]),(0x2216b95af460016f09788,![1,1,0,4,0,-3,2,-2,0,-2,1,4,-2])]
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
theorem conclusion : AffineWireTree.Solves t7927 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7927

namespace W113Vega13.C00.N7930
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7930
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7930.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xc43ad570c724c7746948a4558,0x102001010011,[.raw 2 0x37fddf5 21 0x13702053505330531052f052e04180414020e0f11]⟩,⟨2,0xa8c128650506fa2193f80b508,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xf15e6ed85ffd8a8ddb75b19b8,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013602]⟩,⟨2,0x2b34476d0183128357da722b4,0x100201010011,[.raw 2 0x37fddf5 23 0x137022404053505330531052f052e04180414020e0f11]⟩,⟨2,0x74ea37237353d1d9912cbe28,0x1001010210001,[.raw 2 0x1f77dfd 29 0x12d020a370f3605350531142e012714240a230820021902153c013219]⟩,⟨2,0xb54e5b3e4ee7354710f6f18d4,0x110101001112,[.raw 2 0x35ddf57 6 0x13602012d02]⟩,⟨2,0x31297335b9de66b95dbf2e4b0,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x73247cabac569207a1521dc0a,0x1012110101100,[.raw 2 0x1dd775f 21 0x53505330531052f052e04180414020e0f11013702]⟩,⟨2,0x366de8a56a21879fa3bac8b92,0x1210110101100,[.raw 2 0x1dd775f 30 0x19354b34053137301e2e142b0228012703260c181c162a1001b419013702]⟩,⟨2,0xb7ef2adba0e74b32bacae590,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x41c45a6d908b829f0545ad260,0x1001010210011,[.raw 2 0x1f77df5 29 0x12d02010419370a362335193419310a30412e02271020021f06157317]⟩,⟨2,0x644966b3e82c8d49905a8494,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x47362f363109a9380f443fc9c,0x110010000112,[.raw 2 0x35f7fd7 31 0x1300205372d36193401be31192e012a64241c1d1c181c171414081301eb19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7930.length) := [(0x22cdbf36e944cf9462d12764e0,1,24),(0xc2619c6c30c69d6d18b6b4110,2,20),(0x2dcd4e6abc165d69045be1fff8,3,33),(0x29a4572045e8d3ec93c3ef9f08,3,47),(0x4b156d3ba0b8f3814a14a1514,6,14),(0x203867684f76880bd0877db534,10,24),(0x2a95d5abc80a86da62a1a38ae4,10,53),(0x1a8cf1f42de247ce7d7de31abc,12,14),(0x14c8930921ec4715f25bcfd988,12,21),(0x18da311af8fd412bcde2e4b540,12,22),(0x1a7299b76c6e7809cbebc0c90,12,39),(0x42d0faa545447b5441a82fbfc,12,42),(0x14b72080e01f1725f7d710525c,12,47),(0x123f63ef65050d1c3498652ac,12,52),(0x2ee8934dbfe254b32899bec,13,39),(0x171461bc4c96301e697d2bcabc,13,49),(0x23d67b408f2e2a9b5175c402c,13,52),(0x2392cb099c23ae0df28d626c8,14,20),(0xcdbb24c5a5cc652cd45cd1938,14,33),(0x27bbe42bd3be84477eb55bcf04,14,50),(0x7bd65d0e17321224196c4e3fa,14,53),(0x144d0bfeb88f04c06995de4852,15,49),(0x16d6a9b344d8d7c5f1a46880c,20,24),(0x9f11620c9c8ac3347ca8156d8,20,33),(0x7e4fb0bac821a44ab967b3d2,20,49),(0x28ee995541c52e16dd24a4b278,20,53),(0x44c95571e31853f76b1cdcfa0,21,24),(0x48855c627ad6d536a63748a68,21,25),(0x913b82351a64b2698ab63169a,21,55),(0x3891165283469185e0e3cb514,22,24),(0x5fc7198b51819f5928e871838,22,48),(0x84c95435054a4bf236a3ed028,22,50),(0xdd1a71ce714a8a12b6c7c92c,23,49),(0x1a07c7d0db3fb5ba690d044190,24,35),(0x395bf56ad2b188a8eb8ae8ee34,24,36),(0x16b897ef5fcc2a055da9d96c6,24,39),(0x40ee5f4439e2a474fd0c1e195c,24,46),(0x218e51d9d81da79555e1144bb0,24,49),(0x3b24925e4284e4363c8d80dd0,24,51),(0x31ad518bfe206273db66ec7a0,24,53),(0x2ab653e251d44f547115dd58d0,25,35),(0x11bbd83d086ce976f38e6bd764,25,45),(0x32f4b59f2d5bdaf5c86de94a74,25,46),(0x1de88cdbcafb82a66c0fbab88,25,49),(0x103db8f13fa24fb4e5128304c0,25,52),(0xe7750b2ecfa29660cf2de1184,25,55),(0x14354dbb4957ca562e1c6e0bc8,29,53),(0x137682e59a98df0ad7229d366e,29,55),(0x9bf850b599f21fb7359dd621a,31,49),(0x292d1e8554cc04f19a284644d8,32,46),(0x81599fecde0c8c5d90a0389b0,32,47),(0x345e2a2cca14aa2f5c6173bb8,32,51),(0x1666f646057877decc6a02d6bc,32,52),(0x1db716647f7ffefde9a4ad2c,33,39),(0x27e1ca3c08c125074382be1894,33,46),(0x559d480b66a1630cd91aac484,33,49),(0x1f51bee186c74230bed9985d68,33,52),(0x1559f9e90774432385a0d3322c,35,35),(0x13c5c613d70b79ea028fd7c22,39,48),(0x19de33865df4421238075087c,39,55),(0x95f349666ac18988b1945dd0,41,49),(0x134dd4b514c198f44c08e2e73,42,55),(0x31c9f855f70b46cf91aad4b22,43,48),(0xbeb47f71a4a711cfc2fcfac16,46,48),(0x1f03eccda29809ed496b00f424,46,50),(0x1a66508679e6dd401ca3ad227c,47,50),(0x18f6dc4b5d0e431f504d817106,48,48),(0x3bc5b0d77c28b1417247dcda9,49,50),(0x30888691def8eb27de6abee006,50,54),(0xbab1182a3a98425b9012ce5c9,52,55),(0x21ef8ba648ce31d351d52f3e84,53,53),(0x14f5c2c2b4e9874bbdf5faa5eb,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1bd8e1a06cb7bd658e55c5534,![0,4,3,4,-4,-2,4,-1,2,1,-4,0,2]),(0x79b361ba2d7694a0f5da17e9c,![0,0,1,3,2,0,-2,-4,1,0,1,1,-1]),(0x150f9558bddfca1e5207dc5f4,![0,2,3,-4,1,0,-2,-2,1,2,-1,-1,2]),(0x12dc3323d663ed478d453390,![26,-11,1,8,6,-40,9,13,19,27,35,-25,-4]),(0x3e8ec2e09b47f85fbdc4fe0,![15,-1,12,40,-23,-15,2,1,-12,-11,-8,17,1]),(0x72d03aa8cbf5ff2f1aa2c1b0,![2,0,-1,-3,-2,0,0,4,-3,0,0,-1,2])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t7930 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7930

namespace W113Vega13.C00.N7936
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7936
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7936.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x34e6d8010df90ee6,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b02013c0137012c06]⟩,⟨2,0x201d3759554af7be,0x2101001010011,[.raw 2 0x377ddf5 6 0x13c02013702]⟩,⟨2,0x19de7032f9330eb8,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013602]⟩,⟨2,0x3c061a44e250340e,0x110101001112,[.raw 2 0x35ddf57 6 0x13602012d02]⟩,⟨2,0x9bbf5fd3558eb96,0x1201001010011,[.raw 2 0x1f7ddf5 26 0x13c0219371935193364304b2e322b042801271e1e1e1801e115]⟩,⟨2,0x1ee497d70748e02,0x100101011002,[.raw 2 0x37ddd7f 23 0x13902053c0a30052f1422021d04180416081502141e13]⟩,⟨2,0x208710a37fd22602,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,0x86a759d8c8e42d8,0x1211011000011,[.raw 2 0x1d75ff5 10 0x13c0137012c06012b02]⟩,⟨2,0x207550bcd7d92aac,0x2010110101100,[.raw 2 0x3dd775f 6 0x13702013c02]⟩,⟨2,0x1073603dc0d0008,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x985c2e227536c6,0x1101002010011,[.raw 2 0x177fdf5 6 0x13c02013502]⟩,⟨2,0x75c9fa29a0f569c,0x110010000112,[.raw 2 0x35f7fd7 21 0x1300205380f310a24021d02180217021402131411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7936.length) := [(0x14c9edadd6505b52c,1,24),(0x2e590bb7e3243280,2,20),(0x42c7e6802c64b160,3,48),(0x76ad44da9d6a4772,4,49),(0x1a04d5c5d5719258,10,24),(0x2bbfc4d08c281010,12,33),(0xe90e7be3701112c,13,14),(0x3068884aa69698f0,13,49),(0x151bb067a9844a8,14,14),(0x88681705bb9c99c,14,20),(0xe50d171a83a4d94,14,33),(0x37b33073f1a363b4,14,50),(0xaf599a09ac5a74a,14,53),(0x1dfa9cf9ecd0c19a,15,49),(0xa1ff7b7e818e2ca,16,48),(0x124c2b136d0ea2f4,18,60),(0x376305269284fdfc,20,33),(0x3f546fb974985356,20,48),(0x76bdf482b6ae224,20,55),(0x83799701bcf2754,21,50),(0x8862924fc8cb1d4,22,24),(0xf7b4a6c04ebe020,24,29),(0x590a6e0ebf710e2,24,39),(0xcb9e0c2f0fe7d8da,24,46),(0xa10bfc92580aa8e,24,47),(0x83abf0cd70eb130c,24,49),(0x10df02e8f54a8514,24,51),(0x3ec68d5f4c20aa1a,24,54),(0x21a3922fe6c11e58,24,55),(0x4decb2f1ac4fd3ce,24,59),(0xadb52e083606b2,25,39),(0x27d420966a72960c,25,46),(0x67e61fda6b667aca,25,48),(0x577a606b82c6db56,25,49),(0x6d62993c5b336f2,25,51),(0x13c053631df9d196,25,52),(0x2e5afe2c7fa929d6,25,57),(0x274071b6c386907c,29,49),(0xfdf5dc1b2c18451c,29,53),(0xc4691418b18cab3e,29,60),(0x4f47c753af626b8a,32,46),(0x1a9c579159ed015e,32,50),(0x15698cc10a578ee8,32,52),(0xa0efd5f7b2f0cc4,32,55),(0x860deff1cc17f5e2,32,57),(0x11361c52ee97892,33,39),(0xb368c925a06e62d8,33,46),(0x2554e4e8e518614,33,47),(0x49cc6d630f02ec70,33,51),(0xd92237a9030807c,33,52),(0x7c51fa960ccc2f0c,33,56),(0x73f71baccb4ebc46,33,60),(0xb440c385d3a7e6b4,35,35),(0x43510b893058224a,35,58),(0xfb44cfae06435c,39,58),(0x546efeeb4fec8ef0,43,49),(0x3c65ed6b37e9326b,45,49),(0x6bba3e9477d05ded,46,50),(0x8ee293f2e41e894e,48,50),(0x3f01c70dec351c02,48,51),(0x6d3a915dd076de16,48,52),(0x6c69398d05baf12a,48,58),(0x8e0519814bd5100a,48,60),(0x41a2467235a01bcc,49,50),(0x64fcd6c53dd62a5,49,51),(0xda997f99231ef9a,50,52),(0xcad487ee8a8b23b0,50,56),(0x5ec346ffc1f758a3,51,60),(0x313de6a7886897e8,52,58),(0x12b78236be20488d,55,55),(0x518212bbf58d242f,55,59),(0x1b5bd40607053b7b,57,58),(0x9ceac12ed297ae06,57,60),(0x480d293bb6766cc,58,60),(0x1011be822de7b9cc7,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2ac356f66d0ab290,![2,-1,-1,3,0,-4,-1,1,2,1,3,-1,1]),(0x1d24dd8a01510d24,![1,-3,-3,-2,4,1,-3,0,-1,-2,1,0,-2]),(0x6f4caacf17362ac,![0,1,0,-4,4,3,-3,-4,1,0,3,-2,-1]),(0x7324c71637addac,![4,2,4,1,-1,-1,-4,0,-1,-2,-3,-1,2])]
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
theorem conclusion : AffineWireTree.Solves t7936 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7936

namespace W113Vega13.C00.N7938
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7938
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7938.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x33875,0x10210101100,[.raw 2 0x3df775f 21 0x13c02053a0a34021d021802140213020e0a010f11]⟩,⟨2,0x2cbad,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x26f82,0x110101001112,[.raw 2 0x35ddf57 6 0x13602012d02]⟩,⟨2,60229,0x1001010210011,[.raw 2 0x1f77df5 12 0x12d020104013d013b012e06]⟩,⟨2,0x1b2f1,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013602]⟩,⟨2,93244,0x1101021010011,[.raw 2 0x177ddf5 29 0x143a0539143419300127021f021a0a190a18021302110e0d3719013c02]⟩,⟨2,14613,0x210101010001,[.raw 2 0x3ddddfd 12 0x13b02013d0133012b020c08]⟩,⟨2,51276,0x100101011002,[.raw 2 0x37ddd7f 21 0x139020530052e052d021d021a041502140a0c0f11]⟩,⟨2,1916,0x10120111100,[.raw 2 0x3ddf55f 12 0x13c020404013d0134013306]⟩,⟨2,0x1bb4d,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7938.length) := [(6428,0,0),(12684,0,1),(12019,0,2),(11961,0,3),(12545,0,4),(11811,0,5),(11992,0,6),(12809,0,7),(12140,0,8),(12551,0,9),(12551,0,10),(12468,0,11),(12747,0,12),(6406,1,1),(13173,1,2),(12667,1,3),(12763,1,4),(12864,1,5),(11698,1,6),(11356,1,7),(12056,1,8),(12046,1,9),(12413,1,10),(12458,1,11),(12730,1,12),(0x121c6d,1,14),(0x1ef316,1,24),(0xc14fb,1,49),(42579,1,58),(6176,2,2),(11764,2,3),(12894,2,4),(12385,2,5),(12107,2,6),(12081,2,7),(12783,2,8),(12468,2,9),(12377,2,10),(12564,2,11),(12923,2,12),(1827,2,25),(0xa3e55,2,29),(0x23e6e6,2,52),(0x97e92,2,61),(6191,3,3),(12651,3,4),(11444,3,5),(12545,3,6),(12906,3,7),(13176,3,8),(12768,3,9),(12981,3,10),(12375,3,11),(13034,3,12),(0x9ded1,3,48),(6265,4,4),(12790,4,5),(12076,4,6),(11562,4,7),(12090,4,8),(12115,4,9),(12599,4,10),(12463,4,11),(12628,4,12),(7142,5,5),(12667,5,6),(11622,5,7),(11864,5,8),(12016,5,9),(11400,5,10),(12303,5,11),(12230,5,12),(6822,6,6),(12499,6,7),(12781,6,8),(12846,6,9),(12375,6,10),(11868,6,11),(11879,6,12),(0x4c7c4,6,46),(0x43833,6,58),(6899,7,7),(12199,7,8),(12487,7,9),(12415,7,10),(12399,7,11),(11760,7,12),(6591,8,8),(12549,8,9),(12864,8,10),(12426,8,11),(12185,8,12),(6588,9,9),(12977,9,10),(11883,9,11),(12689,9,12),(6652,10,10),(12097,10,11),(13181,10,12),(0x2d11b,10,48),(0xce99c,10,52),(6401,11,11),(12113,11,12),(0x1514b4,12,12),(0x706e6,12,33),(0x3b5d3,12,49),(0x4aa6e,12,58),(0x69095,13,48),(0x544d2,13,49),(18929,14,20),(2730,14,33),(0x59e78,14,48),(0x3a487,14,61),(0x335d5,20,33),(0x49b26,20,48),(0x265d1,20,52),(46183,20,61),(8627,21,24),(0x2264e,21,58),(2130,21,61),(1537,22,24),(0x27eec,24,35),(30234,24,39),(0xa6b8e,24,46),(0x665ae,24,48),(0x13a9c2,24,49),(29703,24,51),(0x4348a,24,60),(2149,25,29),(0x59a0c,25,49),(79175,29,32),(76411,29,33),(0x40f14,29,52),(0x2d23a,29,58),(0x6edae,29,61),(9526,32,46),(0x1b0a7,32,51),(0x3ec4c,32,52),(58805,32,57),(0x578c9,32,60),(0xbeb9a,33,46),(0x20bdd,33,48),(4913,33,51),(0x29f98,33,52),(0xbc289,33,58),(0x1b5036,35,58),(2489,39,49),(40364,39,58),(0x5a5ee,43,49),(0x6cdb3,46,52),(0x25647,46,53),(0xdb311,46,61),(0x3504b,47,58),(0xa85bb,48,49),(0x16fea7,48,60),(0x46cb8,48,61),(0x312f4,49,50),(0x3652a,49,52),(0x442db,49,58),(0x24d67,51,61),(0x737dc,52,58),(0x63c19,60,60),(0x1392ec,60,61),(0x1c2a0,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(649,![3,-19,-24,39,-6,-40,6,33,8,5,30,-7,13]),(470,![10,-21,33,40,-18,6,-6,-16,-5,-18,0,7,-24]),(92654,![0,2,3,1,-2,-1,3,0,0,0,-2,0,4]),(2291,![7,-8,-1,8,-8,-40,11,13,20,32,27,-11,13]),(191,![6,30,13,3,23,-1,-26,-30,-4,2,19,-2,40]),(494,![30,1,-23,-33,2,-8,-25,40,-40,9,-9,-5,16]),(973,![13,-2,20,21,-10,-33,-40,11,7,-28,-2,32,-16])]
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
theorem conclusion : AffineWireTree.Solves t7938 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7938

namespace W113Vega13.C00.N7940
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7940
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7940.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x21d616a6d59a1754a8c524,0x110101021100,[.raw 2 0x35ddf5f 19 0x13e02053d0533052b021a061902140a0c0f0f]⟩,⟨2,0x8339bb1fbaa6124acdff0,0x110101021110,[.raw 2 0x35ddf57 8 0x13e020104012d02]⟩,⟨2,0x128faf8fc80b568a8f8f5a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4efc6fc10a6386f87db36,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xf94c84bd521d974d558d4,0x100101011002,[.raw 2 0x37ddd7f 17 0x13902053d0a22021a04150214020e0f0d]⟩,⟨2,0x4660b2dee4cda32be646a,0x110101001112,[.raw 2 0x35ddf57 6 0x13602012d02]⟩,⟨2,0xc20da0eda784cc9a3bad2,0x1100101010002,[.raw 2 0x17dddff 29 0x13402373c233a14330f2e0220021e081d021c021b121a0c160e155519]⟩,⟨2,0x1293edf402cdbc682d7b0c,0x210100010001,[.raw 2 0x3ddfdfd 33 0x13d02323e323a7d3932347d301327012601c823501a32190a181e11140e02ac1b]⟩,⟨2,0xddb5f6cb2e8b457991126,0x210010000111,[.raw 2 0x3df7fd5 25 0x130020a3d0a3a05340a3101270220021904180213020f1415]⟩,⟨2,0x9e9bda8f4391b392d8ed6,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x38594ed610251fb5fa8be,0x1001010210011,[.raw 2 0x1f77df5 21 0x53d0533052b021a061902140a0c0f0f012e020604]⟩,⟨2,0x2971b8b06de2dd5f45088,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013602]⟩,⟨2,0xb7193f3a3922b9080a4bc,0x1101021010011,[.raw 2 0x177ddf5 29 0x143a0539143419300127021f021a0a190a18021302110e0d3719013c02]⟩,⟨2,0x2e4f3032f90d81175b21e,0x110020000111,[.raw 2 0x35fffd5 27 0x13002323e193d193c4b3919310128042732191e1814140a0d7d17]⟩,⟨2,0x1a24074bc2ce8e4189516,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x55573f45e4528fd0a418c,0x10110201110,[.raw 2 0x3dd7f57 23 0x13c020104053d0a340a33053114230219021506111411]⟩,⟨2,0xb5aba36bd721545987b6,0x1011210011,[.raw 2 0x3f75df5 29 0x193c143a053305300a2b0420041d041b1819021802152d17012e020c04]⟩,⟨2,0xe39b9a460ce387c83bf6,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x5a59dda7b76c43c4c9652,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7940.length) := [(0xb810cdc9797d192324f8e,1,39),(0x118d08947bea1a366527e0,13,22),(0x1b2409b89c154a560b94e4,13,52),(0x14c5d34c607a57e33edc48,13,57),(0x1b2409b89c154a560b94e4,13,58),(0xcb0f278328a41d8f15640,14,14),(0x23655e2f32b73e989f3cc,14,20),(0x861fa3a8ee56a9e0ddf4c,14,48),(0x79d756f48e689d2b806f4,14,50),(0x1554b31e8755c062dd8354,15,58),(0xf0e67e2d4c304acee7504,16,16),(0x4a4a55cbea8d555bc90ac,16,24),(0x609b37e8524d574958c44,16,26),(0x766305d6203118041cfc,17,17),(0xa35f39bca944687d36b06,17,43),(0x5cd53f17995630456d5f4,18,24),(0x1554b31e8755c062dd8354,18,58),(0x21a49caccb71f32e2a86e0,19,43),(0xfcec50b10a4c2540293fe,19,52),(0xf3ded76cd3ce4634a5968,19,58),(0xa94f5388b5b268b57da8,20,38),(0x187a36f41ca713aafdbdc,20,39),(0x3d3519de87c15de0eae0b0,20,52),(0x1060bf7516c6ec3559822,20,62),(0x739fc1565f3ef34ea8766,21,39),(0x52d481490a4533f8c1a418,21,61),(0x1314ee5f98f65d3cf91534,22,22),(0xfdf45506758c5afa10360,22,24),(0x76f3b6e02416115f4e884,22,50),(0x1463c3f70087afae137dba,22,62),(0x3e343660a12bf039ce2d4,23,24),(0x28b4c3fd7836470eeb5288,23,61),(0x678af04f10d08fc4bb5f0,24,31),(0x4329fc801433be2a7d674,24,39),(0xca23bd5dc8670baea774,24,40),(0x253c0500de4fa322c4676,24,49),(0x9283e226747cd1bcddf10,24,52),(0x2e831679e8a81fd70bc970,25,25),(0xfcc69f7c80fc685f347f4,25,29),(0xe6a90cf74ea0a8a13510,25,39),(0x4ad752a566bcd9dbf38ac,25,42),(0x278d385fdcfed34d2791f8,25,60),(0x241d3a374d508bcaefe5b0,26,46),(0x63e1afe82abcde730f4bc,26,52),(0x45f377830138f0a14e36f8,26,58),(0x3596dbb1c4552c01375f0,29,29),(0x65012bc9bcbc4b4a858d8,29,39),(0x32992481d48ffd33010106,29,62),(0x3a84ae5bc76831cc50004,30,43),(0x69f73248250cf2ff857a0,30,60),(0x4621a162ea6c16cd73d8da,31,51),(0x91dfe8a51f1796c958944,31,61),(0x14da051fdcf17617bbd64,32,39),(0x33e45d23f85444a1287834,32,46),(0xddb7d582907edae01398,33,61),(0x60f218a507efed4a02ac98,33,62),(0x4c8f84fb6350386b205e0,35,42),(0x1033315db4da5fa803def,38,49),(0xed28c80f9973b75e0823,38,55),(0x20597651b5b231595dd7a,38,57),(0x2ba13deaa405a1450e1de,38,61),(0x470c31ccc7d90b64057,39,39),(0x42454796ae55304723f6f,39,48),(0x3507bece4e9c874a03ac6,39,60),(0x705bebd203e146aaccca8,39,62),(0x1015486e902565c018599,40,62),(0x31bba0ca35f9131d27918,41,52),(0x45bc7b1c018072bfeebcc,41,57),(0x6afd3801bbd21e6cce19d,41,58),(0x9a004c170e24dd7865af,41,62),(0x19f17e77bff984845a4e7,42,48),(0xaf3f19adb27012b8437b7,42,62),(0x9fd54ad8bd38176cea2b,48,48)]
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
theorem conclusion : AffineWireTree.Solves t7940 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7940

namespace W113Vega13.C00.N7941
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7941
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7941.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xb1340be6df350,0x110101011102,[.raw 2 0x35ddd5f 21 0x193b19380531053001260c21081a02183711013e02]⟩,⟨2,0x69db543279748,0x1101021010011,[.raw 2 0x177ddf5 29 0x143a0539143419300127021f021a0a190a18021302110e0d3719013c02]⟩,⟨2,0xa2ce834018efe,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013e02]⟩,⟨2,0x34151adbefa1e,0x110101010002,[.raw 2 0x35dddff 12 0x13b02013e01320131020208]⟩,⟨2,0x6119b73851be4,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013602]⟩,⟨2,0x827a4e0fa740,0x1001010101112,[.raw 2 0x1f77757 12 0x13e01320131020208013b02]⟩,⟨2,0x37687ac6a5a9c,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0xcb91cba6d16ac,0x10120101100,[.raw 2 0x3ddf75f 29 0x13c02143a0539143419300127021f021a0a190a18021302110e0d3719]⟩,⟨2,0x2c6884916b8f6,0x210010000111,[.raw 2 0x3df7fd5 25 0x130020a3d0a3a05340a3101270220021904180213020f1415]⟩,⟨2,0x160597a5e714c,0x100101011002,[.raw 2 0x37ddd7f 17 0x13902053d0a22021a04150214020e0f0d]⟩,⟨2,0x193c5e592c804,0x1001010101012,[.raw 2 0x1f77777 12 0x13e0132013106013b020204]⟩,⟨2,0xe394741ebc4a,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x66104703af0ba,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x52bf67c8c458,0x1011210011,[.raw 2 0x3f75df5 29 0x193c143a053305300a2b0420041d041b1819021802152d17012e020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7941.length) := [(0x6bcd1cb153942,1,52),(0x28c7d4d2348ea,2,39),(0x16f6d25a54e57c,3,61),(0xd6e5fef96f75f6,4,52),(0x916fc7d1230c7c,6,29),(0x13f62b3be1760,10,39),(0x389c70ae1dd532,10,53),(0x78a125a00af5ca,10,56),(0x285fbd4fbb96,10,60),(0x236e9300f9e000,12,15),(0x1218da7083055c,12,22),(0x282c7237632010,12,26),(0x62de48e4c376c,13,14),(0x7ca0f20477e70,13,20),(0xe9feb13235aa,13,39),(0x7cf7364a0d760,13,49),(0x2e63cc86a43e6,13,50),(0xccab268391f4c,13,51),(0x1fd6956aa81358,13,57),(0x1024ab8ed5282a,13,58),(0x547c886b3487c,14,14),(0x330f62c9f860,14,38),(0x81fcb747d1a,14,39),(0x30c7ef91e85e8,14,55),(0x6c7b7afd00630,14,60),(0xe848e80ed124,14,61),(0x11877f58bfd1d0,15,58),(0x58ad16fe92624,16,48),(0x36e3794867640,19,24),(0x5f904d58092f4,20,24),(0x3a8d6e452f4,20,29),(0x796afddf057fc,20,33),(0x47c26a1519bc,20,53),(0x465562ff85e46,20,60),(0x9fb1b62c29e18,22,24),(0x125dfc96baa2c2,22,50),(0x418ec5a5df138,24,28),(0x38555bddd8c8c,24,32),(0x6f5fbd99aed7c,24,33),(0x12a22f8231d5c4,24,46),(0x23d6b7a4ff81a,24,49),(0xa9746b862eb0c,24,54),(0xf273ef77b6f1c,24,60),(0x5a401eb4a2004,25,25),(0x352219b84d3220,25,35),(0x25d1f9bad96e2,25,43),(0x31394666ae2f6,25,58),(0xc2f25d9a9c77c,26,48),(0xc6d4228d89c9c,26,52),(0x324c68a415d19c,26,58),(0x220dfb0552396,32,39),(0x1e8c34a8dc68b0,32,43),(0x13be576f04813c,32,48),(0x5c0daf77977b2,32,49),(0x21505cffc40b9e,32,52),(0x983b67c2d92a8,32,57),(0x297bf27d36dd2c,32,58),(0x1880801424bee,32,62),(0x27163220b306c,33,39),(0x46fe65d969634,33,50),(0x262b7bed872c6e,33,56),(0x1196995dbe0a48,33,58),(0x29aee6a91a9c9a,33,61),(0x2a00acf27dc296,35,48),(0x6e4144b341a8,38,60),(0x84be0e1f54db,41,58),(0x17224b5a8792e3,48,48),(0x937f2a6c75b44,48,49),(0x2a14ba1a19a38,48,55),(0x9ff75ce59703e,48,57),(0x16df3f130675,49,50),(0x37548249da316,49,61),(0x5946130cf7b34,50,55),(0x63d8164b4b968,53,61),(0xaa54648276625,55,55),(0x8dbead7471160,55,61),(0x1ffaedc86f0876,60,60)]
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
theorem conclusion : AffineWireTree.Solves t7941 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7941

namespace W113Vega13.C00.N7942
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7942
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7942.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x16c1970f7b313bbf20,0x1010210101100,[.raw 2 0x1df775f 19 0x137020a3b05390534052b061d021b02190f0f]⟩,⟨2,0x2156d7f14125405f68,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xda3272e76ce582938,0x110101012001,[.raw 2 0x35dddfd 8 0x139020a04013b02]⟩,⟨2,0x1fd73387b2de2f803a,0x1001010102110,[.raw 2 0x1f777d7 8 0x13b020139020a04]⟩,⟨2,0x990912a9d6593e484,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013602]⟩,⟨2,0x418b4b9e154592520,0x2001010101110,[.raw 2 0x3f77757 6 0x13b02012f02]⟩,⟨2,0x6818196ac7fcfa280,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xfe1f3af6660b36ffe,0x110121010001,[.raw 2 0x35dddfd 23 0x5390f350a340a3205300f2d0220041d040d1413013b02]⟩,⟨2,0x8e152acf87d0c7bb4,0x110101001102,[.raw 2 0x35ddf5f 8 0x13802012d020104]⟩,⟨2,0x693a1f26f2e8806,0x101201010011,[.raw 2 0x377ddf5 19 0xa3b05390534052b061d021b02190f0f013702]⟩,⟨2,0x6594944f18a78a15e,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,0x8918a6fb4c09c6248,0x1201011010011,[.raw 2 0x1f75df5 29 0x143a0539143419300127021f021a0a190a18021302110e0d3719012e02]⟩,⟨2,0x99bc8c07b111d16b2,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x1ed20a484a9b6b390,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x30f5f6a7034337bda,0x110010000112,[.raw 2 0x35f7fd7 21 0x1300205380f310a24021d02180217021402131411]⟩,⟨2,0x59aa8c44a224eb3fc,0x1000121111100,[.raw 2 0x1fdd55f 12 0x13b01350134020408013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7942.length) := [(0x3edc3d46eafe82d38,2,25),(0x8c6a803e5a8dff24c,13,13),(0x106eca5623df5a5f6c,13,14),(0x1b94169dbdad24bc0,13,39),(0x140f79312f81dde7ac,13,50),(0x5d0529e6b5ac29e99a,13,55),(0x1cdf461515c69de210,13,56),(0x2d9cc295c1f95b3fd2,13,57),(0x842d3e7417d8f12a8,14,20),(0x478bf0f362ffc0bce,14,50),(0x392d9af4d4fd535372,14,59),(0x3ca5f7e7c79133d2c0,15,49),(0x19e08c34216d4b528c,15,52),(0x24e0299f0f435d03e8,16,24),(0xc864a48689986a6a6,16,48),(0x2ba377ed0e2d9d584,17,25),(0xa5d9efab4b721b64c,20,24),(0x3f9eae72f63ebdc084,20,59),(0x68a5ede3a7d898728,21,25),(0x34c1dc2a7073330820,21,52),(0x1bd4bd54bc0c4b99d2,22,48),(0x388e05291182cebb9c,24,25),(0x29c4c2a4a864ae7cc,24,39),(0x12b684ba5c9b7432a,24,40),(0x2e78b05e4f624b850,24,41),(0x8ee887c09be2a0b552,24,46),(0x40cab75dd8793b7910,24,49),(0x23898f5fd1373a65c0,24,57),(0x279b897064e7050c68,25,29),(0x241258e16fc61f6de0,25,32),(0x2b995cf51c6ff4b6c,25,43),(0xaeaa602de9b907d5c,25,45),(0x4578187fd84fa98a12,25,49),(0x1ba09a5496fcaf1dc2,26,48),(0x77770e799740ce57e,26,49),(0x146c97a2ce5f5daa3c,26,52),(0x1e9bd10c46a35da9a4,29,29),(0x4997b0577757cfe28,29,38),(0x27778bbc3a8bdc856,29,39),(0x363944e1dfde18912,29,44),(0x2a59a14388bb110646,29,53),(0xa5435e38f8ab9fee2,29,57),(0x1cfc4b7842609d955c,29,58),(0xa3767131bad674a24,30,48),(0x1466b577fe89bdf1ca,31,47),(0x19f60fb21251ec330,31,48),(0x211e39108ca4e7d92,32,42),(0x112be5aa8ea6c6e146,32,43),(0x1a91abc32d31f4d3a4,32,45),(0x9159fa4595fa9e1284,32,46),(0x2f776410f7de5b86cc,32,52),(0x39af3cb7d2adb546ce,32,57),(0x1810e3c522daef258,33,33),(0x49f35d63e5bccf152,33,49),(0x38277e35227f97686e,33,52),(0x1296c06b919389c2a0,33,55),(0x36dcf9b4d86d786b32,33,56),(0x128ac08a29c96fb79e,33,57),(0x1f48379a924cccaffc,33,59),(0x8d7bdab93859c4cf,38,52),(0x9db788b8d88daee00,38,55),(0x5c21282fc5bee23cf,38,57),(0xc39065b4ccb0c8df7,40,48),(0x9b039ad70d73b3146,40,49),(0xc00915ca3237a687,40,57),(0x909bb38da531aad4,41,48),(0x42922d2be87c91009,41,52),(0x350734d49dbb37417,42,48),(0x52a160a220eaacf6,42,52),(0x1e85ba83cfab79d512,45,57),(0x75f07a310db8147cb0,47,57),(0x55b3291a0cf729e802,50,55),(0x66baa563d087af2a67,53,53),(0x3c6df2ef61419a6ce7,53,56),(0x1d2a010648985069e9,55,55),(0x151bf5a516c4a4e51f,55,56)]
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
theorem conclusion : AffineWireTree.Solves t7942 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7942

namespace W113Vega13.C00.N7944
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7944
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7944.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1a3a1,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,71736,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02013a0131012c020108]⟩,⟨2,0x1ac6e,0x110101001112,[.raw 2 0x35ddf57 6 0x13602012d02]⟩,⟨2,22762,0x100101011002,[.raw 2 0x37ddd7f 19 0x13902053a0a22021d021a02160215020e0f0f]⟩,⟨2,0x28aef,0x100201011001,[.raw 2 0x37fdd7d 17 0x13902053a0530021d0219041402110a0d]⟩,⟨2,0x238da,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b022404012c02]⟩,⟨2,35073,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13b02012c022404]⟩,⟨2,41948,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013602]⟩,⟨2,50311,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x194cc,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,85465,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,18253,0x1010210100100,[.raw 2 0x1df77df 10 0x13a0201390209020106]⟩,⟨2,41455,0x211010101110,[.raw 2 0x3d77757 29 0xf3b05351933052e052b0127142304210220021d041a0a011e19013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7944.length) := [(2424,0,0),(1674,0,1),(1029,0,2),(936,0,3),(3200,0,4),(875,0,5),(593,0,6),(2256,0,7),(28,0,8),(1667,0,9),(1283,0,10),(931,0,11),(1862,0,12),(1017,1,1),(1873,1,2),(1920,1,3),(1362,1,4),(1638,1,5),(1768,1,6),(2122,1,7),(1710,1,8),(2001,1,9),(1862,1,10),(1947,1,11),(2060,1,12),(0x3c79d,1,20),(0x32df1,1,24),(0xbfb61,1,29),(0xd43cd,1,43),(0xe9146,1,46),(0x5cdf8,1,48),(0xd302c,1,50),(0x93b51,1,52),(0x367b0c,1,59),(1078,2,2),(2421,2,3),(1186,2,4),(1849,2,5),(2275,2,6),(1507,2,7),(2417,2,8),(1736,2,9),(2138,2,10),(2122,2,11),(1851,2,12),(23366,2,39),(1571,3,3),(813,3,4),(1472,3,5),(2530,3,6),(1172,3,7),(2804,3,8),(1533,3,9),(2429,3,10),(2373,3,11),(1952,3,12),(1768,4,4),(1672,4,5),(1041,4,6),(1835,4,7),(1119,4,8),(1672,4,9),(1088,4,10),(1223,4,11),(1349,4,12),(1350,5,5),(2169,5,6),(1684,5,7),(2090,5,8),(1807,5,9),(1901,5,10),(1742,5,11),(1556,5,12),(1293,6,6),(1232,6,7),(2734,6,8),(1555,6,9),(2331,6,10),(2174,6,11),(1718,6,12),(1319,7,7),(1020,7,8),(2295,7,9),(1449,7,10),(1659,7,11),(2108,7,12),(1643,8,8),(1573,8,9),(2227,8,10),(2463,8,11),(1618,8,12),(1075,9,9),(1592,9,10),(1850,9,11),(1989,9,12),(1158,10,10),(2016,10,11),(1895,10,12),(65779,10,29),(1112,11,11),(1903,11,12),(1040,12,12),(0x49c04,12,24),(0x19fda,12,25),(0x28382,12,51),(0x87287,12,52),(35304,13,52),(22293,14,39),(0x20ae8,14,48),(78110,14,50),(0x320d0,14,51),(62577,20,25),(57393,20,29),(0x2a24d,20,32),(0x43767,20,50),(0x7f174,20,59),(51758,24,32),(0x20ee2,24,35),(12295,24,39),(0x4f8a6,24,50),(0x1e362,24,58),(3255,25,39),(0x1b393,25,46),(0xbfa6d,25,49),(0x414ac,26,50),(0x32a62,26,52),(12773,29,29),(0x3645b,29,36),(7479,29,39),(0xb9671,29,49),(25560,29,51),(0x4d612,29,57),(0x763f0,32,46),(22332,32,57),(47728,32,58),(96781,33,46),(21356,33,51),(0x7891e,33,52),(0x7c6f1,36,59),(209,39,39),(24711,39,48),(6712,39,58),(7531,43,58),(0x22030d,46,57),(0x2150af,46,59),(0x2df60,47,57),(0x6af5d,48,48),(0x108698,48,49),(9736,48,52),(33742,48,57),(0xd2d73,49,50),(11241,49,51),(0xa7a2e,49,52),(0x36882,49,58),(0x365ebe,49,59),(0x5a5cd,50,51),(0x55830,51,57),(0x114f34,51,59),(0x33fa9,52,52),(0x408e7,52,57),(0x138b9c,52,59),(0x21840,57,57),(0xbd916,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(62950,![2,0,3,-2,-4,0,2,0,1,2,-4,-1,-2]),(41660,![0,4,2,0,2,2,-2,-4,-1,-1,-1,1,1]),(12396,![3,1,1,4,-2,-4,0,0,-1,-1,2,1,2]),(1034,![32,12,9,36,-24,-40,-1,-2,-6,-6,15,7,17]),(1488,![40,6,-17,-30,14,-6,-26,28,-40,12,-14,-15,8]),(63,![37,-19,-2,-6,-11,39,29,-32,-26,-37,40,-34,-13])]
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
theorem conclusion : AffineWireTree.Solves t7944 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7944

namespace W113Vega13.C00.N7946
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7946
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7946.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x418991d18ec26148ac885f4,0x100101211100,[.raw 2 0x37ddd5f 16 0x13c013b012b06013a01330131020108]⟩,⟨2,0x5b2d3c516090d634a9c4d760,0x200100111100,[.raw 2 0x3fdf55f 30 0x12b024b3b4b3932374b347d333231012809271e1928163c0e5a0d03c219]⟩,⟨2,0xf381668de6a83b7aac23ee2,0x100100211100,[.raw 2 0x37dfd5f 33 0x12b0201e13b323a193532334b310628092701aa19501646150a0d03900a058a19]⟩,⟨2,0x335ad92ce01d41672e44c6e6,0x110101001112,[.raw 2 0x35ddf57 6 0x13602012d02]⟩,⟨2,0x3edd8dbf9e161645b4765582,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0x75cdfc3226124f90fd943a2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x35f4fc8b2019c80373c0348,0x1001010111102,[.raw 2 0x1f7755f 19 0x193805310530192d0126141a0218370f013b02]⟩,⟨2,0x95917f1355e4e2f50c66116,0x110101000112,[.raw 2 0x35ddfd7 12 0x13b02020401320131012d06]⟩,⟨2,0x1bdfe18cf653a27fe3bd95da,0x1001010111002,[.raw 2 0x1f7757f 12 0x1320131012d06013b020204]⟩,⟨2,0x1e73a04a80f317a117e3ecac,0x110201000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x115abdf16afb75c133836dec,0x1001010210011,[.raw 2 0x1f77df5 12 0x12d020104013c013b012e06]⟩,⟨2,0x4457fd34e5ce4e9ce52cd446,0x1211011000011,[.raw 2 0x1d75ff5 30 0x4b3b4b3932374b347d333231012809271e1928163c0e5a0d03c219012b02]⟩,⟨2,0x5283f248091f57575218d08,0x1010210100110,[.raw 2 0x1df77d7 10 0x13a0201040139020904]⟩,⟨2,0x1f47cbfab9f78013b638f004,0x100201011011,[.raw 2 0x37fdd75 10 0x139020104013a020904]⟩,⟨2,0x12d0f0f31abb44625698063a,0x100101011002,[.raw 2 0x37ddd7f 19 0x13902053a0a22021d021a02160215020e0f0f]⟩,⟨2,0x47679a2ca843913dbb543a4,0x101201011011,[.raw 2 0x377dd75 10 0x1390209020106013a02]⟩,⟨2,0x10611fbebced705eb9170744,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x2e71d59b4d7b30a532ec904,0x1010210100100,[.raw 2 0x1df77df 10 0x13a0201390209020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7946.length) := [(0x94dacbdc03facc7fa5d0e0a,1,39),(0x5c33bdddaa1abe286d798f1c,12,22),(0x2afd74eeddae6096710e2e48,12,33),(0x4376c3e338059c442a948aaa,12,60),(0x1432261c0fe69a115c7c5d2c,13,14),(0x104d898deff692e456ca0308,13,20),(0x2f078b8ee84bdd5abffd12c8,13,24),(0x12ea936169ee1b034e509bc06,13,49),(0x1c0205bf308f28dd0a86e43c,13,50),(0xa7675506b89e297638b60af0,13,51),(0x2ce4dead6913ece89c00705c,14,14),(0x166ca70e31ffc01c1258c1d0,14,25),(0x454c6c96589d72715442ed26,14,50),(0x37ff5090ab210c4e5c54b276,14,52),(0x7a4aa814b0fb041f53b65676,14,59),(0x360212e69d5f23e60089d040,15,49),(0xdff840ae5b7d029d244fd8,16,49),(0x3f4fd11e0f001da018784ffc,20,48),(0x756b82289086c20c9c47546a,20,52),(0x168961bfba9a70bd83b8ba2e,20,57),(0x14d3ab554cabcda0389053c06,20,60),(0x11e589d2756b3cf27868e518,22,25),(0xcd7abd27091cd5afe63d22aa,22,50),(0x8c2786f2cb3b3c5315c593a,22,52),(0x121c9c9b727e42b3bbd8f076,24,39),(0x6d6632a3827fa839862dbefa,24,46),(0x408e92f97628f6143f486a86,24,47),(0x10ccf3240dddcba2559df9cb8,24,49),(0xf3d1f354922f22ba863fba14,24,51),(0x6c665da947ccd30592f5e570,24,52),(0x7a6e15f2d9666c11f79667ec,24,55),(0xb3e9c064dfc4c0611501e48,24,57),(0x795c0f8c91e3a99be137cae,24,59),(0x27c8ca8b66441939bcf17488,25,29),(0x21a6ea8103bdab5e5cc8c87c,25,46),(0xcaae9d15140969a2145de26,25,48),(0x8de4154474b1c9bd31e7714c,25,49),(0x4cdfa0537f6bb1de763e0f32,25,51),(0x9d30470d5915735d0fac2fb8,26,35),(0x65652d4509831d1b5170bbee,26,49),(0x22eea4404bbf021ba9b91c2,29,39),(0x247edb810ce4cf517ace7020,29,52),(0x41bc0d4ee9379aff2c691842,29,57),(0x57781182879d8d17c253daaa,29,59),(0xd412e2627756eda872738ec,32,32),(0xf629d23ff1fedae0ef5a8ec,32,36),(0x1045add337dc5ba09a1dd3966,32,43),(0x12161f80432550474e0fa7cd6,32,49),(0x2aec8d578582805600f95166,32,57),(0x25cf44c8583ad295af446680,32,58),(0x996d2d58fed41e08e25a4038,32,59),(0x53d521a6e423408d2b39770,33,39),(0x331479c9996493e8f703cfa8,33,46),(0x43f8b1a74f73ef7f20969c8,33,49),(0x3e0bf6b27230ce75b154ed14,33,51),(0x1109797bea0ed20cc047e4b9e,33,59),(0xc7b489223c59586b5a90f34,38,50),(0xf6ea78090d4346eaefc6703,39,48),(0x671096eb3a6703bf2d923bb,39,60),(0x8205516c8b3785282c66353c,43,49),(0x163beb68c60bb686ec99f7059,46,50),(0xf829a0521c7c73d1c371325,47,50),(0x78afdf252271d5464ae5a54d,48,55),(0x179932b9d72753699b9a9e28,49,58),(0x6bf2edea910b68b58f8a7e2a,51,52),(0xc43904c66b97978dfd4a84a6,51,60),(0x1cb7dcc629ffd3c9940c13fe5,52,60),(0x4f7260acaaa677e80f2ebcee,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x157d6da3a6144daf0934fcb0,![1,4,1,-2,0,4,-2,-4,0,-3,-3,0,0]),(0x168e1d19820eba744b00af38,![2,0,-1,2,2,-4,-2,0,1,-2,-2,4,4]),(0x15a8f05a25fd4b4e00d2d94c,![2,-4,2,4,-1,2,-3,0,-2,-3,1,-1,-2]),(0x6e0578c399609beb295b90,![15,4,40,-3,-35,-11,14,-5,-5,10,-38,-2,1]),(0x74aa9793e38f3b6ab3d270,![40,22,-5,28,25,-35,-14,-8,-3,-37,-16,26,3])]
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
theorem conclusion : AffineWireTree.Solves t7946 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7946

namespace W113Vega13.C00.N7947
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7947
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7947.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x93d181ddc20,0x200100111100,[.raw 2 0x3fdf55f 28 0x12b02323c32391937193319310128042714190a16280e280d01c817]⟩,⟨2,0x15a82f00180,0x110101001112,[.raw 2 0x35ddf57 6 0x13602012d02]⟩,⟨2,0x2c09d7a2690,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0x1cfd8381400,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013602]⟩,⟨2,0x468eb92f880,0x1001010210011,[.raw 2 0x1f77df5 19 0x53c0a22021a04190218020d0f0d012e020604]⟩,⟨2,0x724eaac8d00,0x110201000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x89eaeeab50,0x1001210110100,[.raw 2 0x1f775df 21 0x53a052b021d02190418020e0a0d013b0132013106]⟩,⟨2,0x2a469bfe220,0x1211011000011,[.raw 2 0x1d75ff5 28 0x323c32391937193319310128042714190a16280e280d01c817012b02]⟩,⟨2,0xd26186bc60,0x100201011011,[.raw 2 0x37fdd75 10 0x139020104013a020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7947.length) := [(0x15ed07bbca60,1,12),(0x4bcda8479b60,1,35),(0x148f52d33420,1,48),(0x1cfe450d6762,1,60),(0x56ed2022920,2,25),(0x49faf228be0,2,52),(0xfd1fec91af0,2,57),(0x1925a0453b00,3,13),(0x1d6f8bd69800,3,33),(0x7d16cbd079b0,4,60),(0xd8a9dea4b80,6,14),(0x99a3a0d7040,6,20),(0xcfe221004a0,6,29),(0xea5b6968330,6,51),(0xb07e06d400,10,38),(0xc0e2d4ae330,10,53),(0x9c5b2d31360,12,14),(0x22ef4bc1040,12,26),(0x5a708de5260,13,13),(0x58649afe860,13,24),(0x2121fa7f200,13,29),(0x29887e6d00,13,38),(0x20b79f0a40,13,39),(0x1115a924d31a,13,49),(0xafd2af95470,13,60),(0x517ce88eba0,14,14),(0x12c76af790b0,14,50),(0x3933dab22e0,14,52),(0x4c16439ccc0,14,53),(0x996fe26ea50,15,49),(0xe25594a290,15,50),(0x23134295ba0,20,25),(0x1e487330d70,20,52),(0x84b50f2000,20,57),(0x5990bc5860,24,25),(0x1b7bb054ed80,24,35),(0x1ba6056f6f0,24,38),(0xee49ffd560,24,39),(0xff1284fe60a,24,49),(0xfcfd896930,24,53),(0x94323e9b1e0,24,55),(0x1dba19b8ba0,24,57),(0xeab5b3aa42a,24,60),(0x2f98e6eb420,25,32),(0x29f9f14a6e0,25,33),(0x90a5ed8bb36,25,49),(0x26086552b46,26,49),(0x1d0fcd69646,26,60),(0x90628053e80,32,32),(0x6317950b940,32,35),(0x3923f1d680,32,39),(0x3d7580f3c4a,32,49),(0x3db53c148f0,32,57),(0x52d4f23dd00,32,58),(0x9f284d6f9e0,32,60),(0xc58af62840,33,39),(0x2b517a1a800,33,48),(0x136349f99326,33,49),(0x353b2192b30,33,52),(0x1d99d0ab1d0,33,55),(0x197b116be40,33,57),(0xd8e212ac440,33,60),(0x1932adb83dc0,35,35),(0x34ab16f32f0,35,43),(0xb764cf2d55,38,49),(0xa9949b2600,38,50),(0xd1bca784e0,47,50),(0x15cda20d5e0,48,48),(0x123e8ea32990,48,49),(0x4c51f056e30,48,50),(0xef1e5ee35c8,48,55),(0xfcae72c83b1,48,60),(0xa96c39a470,49,52),(0x70a16f0df80,49,58),(0x78993eb2458,50,50),(0x126ed8021e40,50,55),(0x15a2cd7d250,50,56),(0x4bb51ffa198,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 66
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t7947 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7947

namespace W113Vega13.C00.N7949
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7949
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7949.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1bb92,0x200100111100,[.raw 2 0x3fdf55f 28 0x12b02323a193732344b3319310128042714190a16280e280d01fa17]⟩,⟨2,0x3013f,0x110101001112,[.raw 2 0x35ddf57 6 0x13602012d02]⟩,⟨2,68417,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013602]⟩,⟨2,71123,0x110201001011,[.raw 2 0x35fdf75 27 0x13a021939053514340530052d0a2b0220041d041b041910182817]⟩,⟨2,0x22d7d,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x27f3e,0x1211011000011,[.raw 2 0x1d75ff5 28 0x323a193732344b3319310128042714190a16280e280d01fa17012b02]⟩,⟨2,0x2569c,0x1001210110100,[.raw 2 0x1f775df 27 0x1939053514340530052d0a2b0220041d041b041910182817013a02]⟩,⟨2,47925,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,42446,0x100101211001,[.raw 2 0x37ddd7d 23 0x1e3a193805350534053305313c2b012816193c13013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7949.length) := [(1091,0,0),(2000,0,1),(1542,0,2),(2471,0,3),(2383,0,4),(2198,0,5),(2591,0,6),(2649,0,7),(2402,0,8),(2639,0,9),(2183,0,10),(2157,0,11),(1598,0,12),(492,1,1),(1666,1,2),(1795,1,3),(2129,1,4),(2268,1,5),(2261,1,6),(3065,1,7),(2460,1,8),(2305,1,9),(3371,1,10),(2039,1,11),(2208,1,12),(882,2,2),(3039,2,3),(2619,2,4),(3194,2,5),(3174,2,6),(1299,2,7),(2377,2,8),(2346,2,9),(3304,2,10),(1858,2,11),(2940,2,12),(16945,2,46),(1227,3,3),(2278,3,4),(2531,3,5),(1307,3,6),(1998,3,7),(2310,3,8),(873,3,9),(2435,3,10),(2473,3,11),(2343,3,12),(0x52678,3,51),(0x2056a3,3,52),(0x3551e9,3,57),(983,4,4),(1794,4,5),(1804,4,6),(2900,4,7),(2429,4,8),(2028,4,9),(2213,4,10),(2205,4,11),(2627,4,12),(1029,5,5),(1913,5,6),(2048,5,7),(2472,5,8),(1772,5,9),(2211,5,10),(2403,5,11),(3269,5,12),(674,6,6),(2682,6,7),(2102,6,8),(1756,6,9),(2095,6,10),(2679,6,11),(2447,6,12),(0x29dac5,6,46),(0x171755,6,51),(0x115f26,6,57),(1163,7,7),(1913,7,8),(3252,7,9),(1363,7,10),(2285,7,11),(865,7,12),(979,8,8),(2044,8,9),(2383,8,10),(2313,8,11),(2514,8,12),(1143,9,9),(2022,9,10),(2382,9,11),(1689,9,12),(0x3a61c,9,52),(896,10,10),(2532,10,11),(2632,10,12),(1093,11,11),(2150,11,12),(1273,12,12),(0x361e5,13,24),(0x42db0,13,49),(0x5b83c,13,51),(0x3e166,13,52),(41279,14,51),(0x27c67,14,52),(0x4379e,14,58),(85598,20,49),(0x20c0e,24,32),(0x862aa,24,35),(35775,24,39),(0xa3007,24,46),(0x49d33,24,49),(61141,24,51),(0x2f16d,24,52),(0x53b68,24,55),(0x45650,24,57),(0x6cbc6,24,58),(0x25a97,25,29),(90789,25,32),(95406,25,46),(35347,25,47),(0x86587,25,49),(0x91f13,25,52),(0xd75c8,25,57),(76093,26,52),(40256,29,32),(2735,29,39),(0x25c53,29,49),(0x47f55,29,50),(27313,29,53),(53178,32,43),(0x2e9d2,32,46),(24018,32,49),(0x79821,32,52),(0xf4031,32,58),(11951,33,39),(0x44966,33,46),(0x228cc,33,51),(0x1900c,33,52),(0x73ceb,33,58),(49101,38,57),(31237,39,48),(11369,39,49),(7929,39,57),(0x5563e,43,46),(0x1b6a9,44,52),(0x62c65,48,50),(90230,48,55),(0x1f6b9b,48,57),(0x19c21f,48,58),(0xeb5b0,49,50),(0x474fc,49,51),(60216,49,55),(35466,50,52),(0xe7353,50,57),(60751,51,53),(0x326e1,52,57),(68430,53,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(38602,![1,-2,0,2,0,-4,-1,2,1,2,2,0,2]),(26475,![2,-2,2,1,-4,-4,4,3,1,2,-1,-1,1]),(665,![20,8,40,7,-14,7,-11,-17,-14,-28,-19,5,12]),(14651,![2,-2,-2,1,1,-1,-4,4,-2,0,-2,0,0]),(923,![25,-18,-20,8,7,-10,-40,35,-20,-1,-20,3,1]),(1903,![8,-6,-4,35,2,-8,5,-9,12,-13,-1,9,-40]),(28392,![0,1,2,3,-3,-4,0,0,1,3,-1,2,3]),(80,![12,14,-32,25,40,-17,-28,4,-7,12,23,-13,27]),(1062,![7,10,-34,-31,-5,-29,21,40,1,37,-3,-4,-30]),(133,![16,-3,15,-36,-10,-9,-40,35,-16,-25,-3,4,21]),(15,![5,-40,-34,5,-3,-9,-4,38,-5,11,28,-12,17]),(1699,![0,13,19,-7,-34,-40,10,27,22,10,-13,5,7]),(43722,![1,4,-3,3,2,-1,1,-1,-2,3,-1,-1,3]),(76,![10,40,-27,27,16,-12,11,-5,-17,32,-12,-7,30]),(865,![14,-5,12,10,4,-7,-40,5,-10,-9,-14,9,15])]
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
theorem conclusion : AffineWireTree.Solves t7949 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7949

namespace W113Vega13.C00.N7953
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7953
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7953.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2b7946e321a866c298,0x110101021100,[.raw 2 0x35ddf5f 19 0x13d02053c05340a33052b021a061902140f0f]⟩,⟨2,0xbfd4551632e29e3d0,0x110101021110,[.raw 2 0x35ddf57 8 0x13d020104012d02]⟩,⟨2,0x196710a462c5faefa8,0x120101011001,[.raw 2 0x37ddd7d 12 0x13d01330131022408013902]⟩,⟨2,0x1899e95368ebb57ca8,0x110101001112,[.raw 2 0x35ddf57 6 0x13602012d02]⟩,⟨2,0x66a1d3f2cd0b13ea0,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013602]⟩,⟨2,0x1608b79b9573b082e8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x8099823720ddae7f0,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b0201390131012c022408]⟩,⟨2,0x1069236aac55b76c78,0x121001011001,[.raw 2 0x377dd7d 12 0x13d01330131060139022404]⟩,⟨2,0x19ebd21a3b2c366790,0x210010000111,[.raw 2 0x3df7fd5 37 0x13002643d7d3c02933401e13302ac3102c52b01281827461d64193c18140d02ac0303db1b]⟩,⟨2,0xe10fbac549320f928,0x1001010110200,[.raw 2 0x1f775ff 6 0x13a02013602]⟩,⟨2,0xbe42d62f313aa2a68,0x1001010120110,[.raw 2 0x1f777d7 14 0x13a020104013d01330131022408]⟩,⟨2,0x10380b4fcc57032d18,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x3db177490e7a351a0,0x1001010210011,[.raw 2 0x1f77df5 21 0x53c05340a33052b021a061902140f0f012e020604]⟩,⟨2,0x9bed2342c470d51c8,0x1021010100110,[.raw 2 0x1f777d7 12 0x13902013d01330131022408]⟩,⟨2,0x5a215150e65033618,0x100101210001,[.raw 2 0x37dddfd 23 0x53805350a3405330a2e0a2b021d08190f110139020304]⟩,⟨2,0x267bddff580bd47c8,0x2100101010001,[.raw 2 0x37dddfd 8 0x134020139020304]⟩,⟨2,0x19ff913a9976628370,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x50405e960d7eec908,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7953.length) := [(0xf1d82ac85ef6c68d20,1,17),(0x4ab5be7a4ae78d0070,3,16),(0x3c444a79512556fd78,13,49),(0x185500b6c554ae1648,13,50),(0x13bdc703af16ed9110,13,51),(0x14b5cbf2a261958a08,14,51),(0x29c2f3188160eb5d28,15,49),(0x1ef4728f8ee8fec158,15,50),(0x1bda4465c896ae97d8,16,49),(0x93b2e1c57d94acb48,16,52),(0x1dab21762bb25fac88,17,49),(0x4d84823cf33d4ae40,20,24),(0x13e0ce0ba38c70364,20,39),(0x2ce941bc4bb238a420,20,50),(0x35ede848ef05afac00,20,52),(0x2f1c4272eac54d0d40,20,58),(0x1b2ade3594a8fd0d40,20,61),(0x9335ed8683d7a90c,21,39),(0xc0abe487db1ee6eb0,21,57),(0x5b3b138eb9ed56ba00,22,50),(0xd7a55529d8d2c90e8,22,51),(0x96fa573a36a83997f0,23,51),(0xe58e467baadffe4f0,23,52),(0x262a34a9dc2aaa2f0,24,24),(0x66f9e2eb8fdfd8790,24,39),(0x840074c77e08e0c080,24,49),(0xb3c65daf31b030c00,24,52),(0x47349ad73da2f033e0,25,25),(0x34afa73fb891873f60,25,29),(0x1208684a1d921751c,25,39),(0x79feb886354b2c4178,25,46),(0x396e09035ba76c2260,25,52),(0x56b8a5f3a3b808d9a0,26,51),(0x1a21820c6dffb71f88,26,52),(0x22f3fd6de7dcfa9da8,26,60),(0x1aba78246b370f2bc,27,39),(0x43c38291b2138daf0,29,29),(0x39e30751b196bd348,29,39),(0x3e3bf69242003c2fb8,29,44),(0x5a0c865a4313eb09b8,29,49),(0x1f3864d9f99f384fd0,29,53),(0xaef23dfda40f8f3028,29,61),(0x1bc8e8c75f75116430,31,51),(0x90b6ec6b70f0c7dc78,31,52),(0xc35aff3087b3fd7710,31,57),(0x75e52ab42b7c94e558,32,46),(0x2336ed6418913c652,33,39),(0x23e5f3019d43ca06a0,33,46),(0x70844cdc72e7918228,33,50),(0x6792df4935cfef9570,33,52),(0x26493ac0b033a15dd0,33,61),(0x103c486909eb212f8,36,58),(0x49901a5e5854735d8,38,46),(0x4857b837442bb3f20,38,51),(0xf25523d4a776f7cac,38,52),(0x185c53e52d0e4b4f,39,42),(0x4b4cb662c1f361128,39,48),(0x16bc950f645053008,39,52),(0x14c4ba62cb140054c6,39,57),(0x12f93cd67b14a87ab,39,59),(0x25fb4353cb319704a,39,60),(0x44ce6a6447e7e5aa4,41,52),(0x7761e49b461ef16a4,42,52),(0x7720a0abd977aefd78,43,43),(0x6790f631dae3ef0e78,46,61),(0x2c96a8308fb3e1e838,48,48),(0xb5a959f6737e60c88,48,59),(0xa41594d18f14b188d4,49,60),(0x92f4b7b17f18a30664,50,50),(0xba8a0307043eca9478,53,53),(0x5898bf89a54f52ee8,54,61),(0x393eb4f04310fc1820,56,57),(0x32820e74a2d557a6e8,56,61),(0x3e981dcfad4d33089c,57,59)]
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
theorem conclusion : AffineWireTree.Solves t7953 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7953

namespace W113Vega13.C00.N7954
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7954
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7954.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1b966,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013d02]⟩,⟨2,60885,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013602]⟩,⟨2,61160,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013b02]⟩,⟨2,0x1b516,0x110101011102,[.raw 2 0x35ddd5f 17 0xa38052d042102200218020d0f0d013d02]⟩,⟨2,0x19e3a,0x1001010110200,[.raw 2 0x1f775ff 6 0x13a02013602]⟩,⟨2,32808,0x1001010111200,[.raw 2 0x1f7757f 8 0x13a020304013b02]⟩,⟨2,87828,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a0224020306012c02]⟩,⟨2,93568,0x110101001112,[.raw 2 0x35ddf57 6 0x13602012d02]⟩,⟨2,30516,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,5046,0x1001010210011,[.raw 2 0x1f77df5 27 0x53d0a3c05340f33052b021d041a0a19021802101e15012e020604]⟩,⟨2,0x2afcc,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,11415,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,27411,0x1201011010011,[.raw 2 0x1f75df5 14 0x13a0134012c020302010a012e02]⟩,⟨2,15684,0x2100101010001,[.raw 2 0x37dddfd 8 0x134020139020304]⟩,⟨2,21212,0x2100101011001,[.raw 2 0x37ddd7d 8 0x134020304013902]⟩,⟨2,45456,0x1200101010001,[.raw 2 0x1fdddfd 31 0x134020a3a053905351e3305310a2b01270a2304210420041a14030a011e1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7954.length) := [(1608,0,0),(3101,0,1),(2902,0,2),(3143,0,3),(3018,0,4),(3176,0,5),(3442,0,6),(3275,0,7),(3259,0,8),(2861,0,9),(3187,0,10),(2878,0,11),(2853,0,12),(1551,1,1),(3082,1,2),(3091,1,3),(3139,1,4),(3110,1,5),(3113,1,6),(3089,1,7),(3080,1,8),(3096,1,9),(3078,1,10),(3111,1,11),(3101,1,12),(0x5f5d5,1,29),(1313,2,2),(3061,2,3),(3329,2,4),(3310,2,5),(3105,2,6),(3342,2,7),(3218,2,8),(3079,2,9),(3028,2,10),(3125,2,11),(2818,2,12),(1548,3,3),(3150,3,4),(3117,3,5),(3074,3,6),(3147,3,7),(3049,3,8),(3122,3,9),(3081,3,10),(3062,3,11),(0x259e1,3,12),(0x3bdf50,3,43),(0x4f4d67,3,51),(0x550e23,3,60),(1662,4,4),(3037,4,5),(2820,4,6),(2834,4,7),(3069,4,8),(3245,4,9),(2999,4,10),(3348,4,11),(3208,4,12),(1435,5,5),(3061,5,6),(3104,5,7),(3104,5,8),(3371,5,9),(3124,5,10),(3009,5,11),(3366,5,12),(1726,6,6),(3238,6,7),(3067,6,8),(2867,6,9),(3251,6,10),(2816,6,11),(3094,6,12),(90749,6,39),(0x10cc63,6,60),(1511,7,7),(3009,7,8),(2920,7,9),(3203,7,10),(3032,7,11),(3190,7,12),(1477,8,8),(3008,8,9),(3128,8,10),(3119,8,11),(3181,8,12),(1514,9,9),(2998,9,10),(3423,9,11),(3032,9,12),(0x7db0e,9,52),(1585,10,10),(2971,10,11),(3057,10,12),(0x3b9df,10,52),(1654,11,11),(3220,11,12),(1445,12,12),(0x1cfdc4,12,50),(0x184ff4,12,61),(23805,13,39),(0xb5dd2,13,49),(0x33aee,13,51),(0x608fe,13,52),(0x405d2,13,61),(8531,14,39),(54555,14,50),(0xa6404,14,51),(20552,14,60),(76218,15,49),(0x2ede8,15,52),(39519,19,49),(0x1ab4b,19,50),(0x2816e,20,49),(0x38030,20,51),(0x388f0,20,52),(0x88108,22,50),(0x25845,23,49),(30569,24,39),(0x1dc56,24,49),(0x29e73,24,51),(0x1a215,24,52),(0x22a24,25,29),(0x51cb6,25,46),(0x8a916,25,49),(0x60f99,25,51),(82789,25,60),(0x2e00a,26,49),(9182,26,50),(65006,27,52),(21162,28,52),(1853,29,29),(0x423f1,29,32),(3102,29,39),(44187,29,43),(79701,29,50),(86765,29,52),(0x45ab4,29,58),(92574,31,60),(0x7e4d6,32,46),(31413,33,39),(0x3df04,33,50),(0x674a2,33,52),(0x21605,33,60),(58508,39,53),(11133,39,58),(72766,43,43),(0x36fc8,46,58),(0x3cb0d,48,60),(0x38e80,50,51),(0x41ccc,51,51),(0x11d7bd,51,53),(0x3a906,51,55),(16725,52,60),(0x4b22c,53,60),(0xa9082,56,56),(0xa3397,57,61),(0x126b79,58,60),(0x13c31b,58,61),(0x49bbd,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(897,![19,1,40,0,-13,-24,-5,-18,-11,10,5,-3,28]),(574,![32,-2,-4,0,-32,-2,40,18,4,-28,19,-34,-9]),(57526,![0,0,1,0,-1,3,-1,-2,-3,-4,0,2,0]),(196,![5,-3,10,0,-10,33,-7,-22,-28,-40,0,21,-4])]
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
theorem conclusion : AffineWireTree.Solves t7954 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7954

namespace W113Vega13.C00.N7955
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7955
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7955.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,98441,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,54892,0x1001010111002,[.raw 2 0x1f7757f 10 0x1320131012d06013b02]⟩,⟨2,50046,0x1010210101100,[.raw 2 0x1df775f 21 0x137020a3c053b05340531052b061d041814011411]⟩,⟨2,8986,0x110101000112,[.raw 2 0x35ddfd7 10 0x13b0201320131012d06]⟩,⟨2,0x1e3f8,0x110101001112,[.raw 2 0x35ddf57 6 0x13602012d02]⟩,⟨2,30431,0x101021010011,[.raw 2 0x377ddf5 8 0x13c020404013702]⟩,⟨2,72925,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,79318,0x1001010210001,[.raw 2 0x1f77dfd 29 0x12d02053c0f3b053605350f31142e01270a240a230a20021e5a013c19]⟩,⟨2,50084,0x1001010210011,[.raw 2 0x1f77df5 29 0x12d020104053c0a3b0a380a3505340a31192e01270a230a2002193c17]⟩,⟨2,0x2fae1,0x1001010111200,[.raw 2 0x1f7757f 10 0x13a0132013106013b02]⟩,⟨2,56825,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x252dd,0x101201010011,[.raw 2 0x377ddf5 21 0xa3c053b05340531052b061d041814011411013702]⟩,⟨2,17667,0x2100101011001,[.raw 2 0x37ddd7d 10 0x1340132013106013902]⟩,⟨2,8907,0x1200101010001,[.raw 2 0x1fdddfd 23 0x13402053c0a391e330a320a31052b01270c200a1a2313]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7955.length) := [(7141,0,0),(14377,0,1),(14735,0,2),(14325,0,3),(14459,0,4),(14452,0,5),(14528,0,6),(14315,0,7),(14718,0,8),(14546,0,9),(14275,0,10),(14194,0,11),(14559,0,12),(0x3859df,1,1),(14660,1,2),(14436,1,3),(13798,1,4),(15042,1,5),(14933,1,6),(14571,1,7),(13949,1,8),(13484,1,9),(14598,1,10),(14699,1,11),(14423,1,12),(0xcba3d,1,33),(0x79eaa,1,43),(0x160e2c,1,48),(0x52b0b,1,49),(0x23d9c1,1,58),(0x1974bd,1,60),(7311,2,2),(14516,2,3),(14329,2,4),(14178,2,5),(14422,2,6),(14378,2,7),(14494,2,8),(14563,2,9),(14391,2,10),(14286,2,11),(14492,2,12),(0x8e9b8,2,52),(7229,3,3),(14455,3,4),(14468,3,5),(14420,3,6),(14374,3,7),(14540,3,8),(14503,3,9),(14391,3,10),(14366,3,11),(14464,3,12),(0x70155,3,51),(0x14c970,3,57),(6912,4,4),(15057,4,5),(14904,4,6),(14617,4,7),(13719,4,8),(13438,4,9),(14673,4,10),(14878,4,11),(14321,4,12),(0x59a333,4,49),(6939,5,5),(13905,5,6),(14328,5,7),(14862,5,8),(15263,5,9),(14350,5,10),(14267,5,11),(14404,5,12),(7032,6,6),(14306,6,7),(14863,6,8),(15133,6,9),(14295,6,10),(14156,6,11),(14458,6,12),(4187,6,39),(0x127cf5,6,51),(0x1d005,6,60),(7208,7,7),(14638,7,8),(14715,7,9),(14377,7,10),(14360,7,11),(14454,7,12),(6869,8,8),(13511,8,9),(14692,8,10),(14769,8,11),(14348,8,12),(6504,9,9),(14718,9,10),(14889,9,11),(14373,9,12),(7197,10,10),(14367,10,11),(14439,10,12),(0x655b3,10,50),(7183,11,11),(14424,11,12),(7227,12,12),(0x1fe4dd,12,50),(0x9ed7b,12,57),(42855,13,24),(0x2c658,13,49),(45759,14,49),(0x4c06f,14,52),(56843,14,60),(0x2ab2d,15,52),(0x262dc,16,52),(14076,17,52),(0x56fd7,19,49),(0x42ea4,20,50),(0x68d96,20,58),(0x8cd0b,20,60),(70539,24,32),(0x84a85,24,35),(0x2ec72,24,49),(22470,25,39),(0x85470,25,46),(0x7185a,25,51),(0x36b94,25,52),(0x1de2c,26,49),(0x1ed75,26,52),(0x2a1ca,29,29),(0x18c66,29,58),(0x2d782,29,60),(80489,30,52),(6582,32,43),(0x436d1,32,46),(27702,33,39),(0x33e02,33,46),(46729,33,48),(0x39a52,33,51),(29705,33,60),(74238,36,46),(30994,39,49),(49992,39,50),(6261,39,53),(33753,39,55),(16491,39,58),(23942,40,50),(24865,41,49),(0x5e04e,43,43),(0x14b963,46,50),(0x6f16d,47,50),(43704,48,48),(0x3343c,48,52),(0x39cff,48,59),(0x4806c,49,58),(0x79cfd,50,51),(70617,50,55),(0x8110d,50,56),(0x2390d3,51,58),(9675,52,58),(13269,54,60),(0x7060d,57,57),(0x909e9,59,60),(0xcf037,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(704,![28,7,40,0,-23,-16,14,-7,7,-1,-10,-25,12]),(43378,![0,4,2,0,1,2,-1,-4,-2,-1,-2,3,1]),(509,![3,-26,4,2,-28,24,20,7,-26,-40,8,13,-2]),(3022,![40,16,-20,13,-4,-25,-10,8,-25,-1,12,13,-11])]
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
theorem conclusion : AffineWireTree.Solves t7955 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7955

namespace W113Vega13.C00.N7956
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7956
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7956.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x10a6b18b6f1a9b7161d3e,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b0201390131012c022408]⟩,⟨2,0x1c673acf07106a1b440f0,0x1001010121010,[.raw 2 0x1f77777 29 0x13b020104143a0f38053705350f340a30052d06210420081d02152317]⟩,⟨2,0xcaddc0f0808238cd9caa,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a0224020306012c02]⟩,⟨2,0x3cb9188f3959af7d87476,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1fd603bba6ce07a74e632,0x2001010111000,[.raw 2 0x3f7757f 10 0x13b0201390136013406]⟩,⟨2,0x3e5facbab705478c332ee,0x1001010112000,[.raw 2 0x1f775ff 6 0x13b02013602]⟩,⟨2,0x876291bea0fb1e0a40f2,0x1001010110012,[.raw 2 0x1f775f7 21 0x53b053405300a22021d021a041902140f11013802]⟩,⟨2,0x38f753fd55f9e286bb46,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xefd0d57b020834abb742,0x100101211001,[.raw 2 0x37ddd7d 21 0x53b053405310a2e052b041f021d04190a11013902]⟩,⟨2,0x151aedbca5c914164bdc0,0x2100101011001,[.raw 2 0x37ddd7d 8 0x134020304013902]⟩,⟨2,0x4967ef12daf4e188e9ce,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020132020604]⟩,⟨2,0x470db0146069291fd354c,0x110101001112,[.raw 2 0x35ddf57 6 0x13602012d02]⟩,⟨2,0x13d77009ee0876682e3c6,0x110101020101,[.raw 2 0x35ddfdd 29 0x143a0f38053705350f340a30052d06210420081d02152317013b020104]⟩,⟨2,0x197b928ac8f5c9395b2c0,0x210010000111,[.raw 2 0x3df7fd5 29 0x1300204bf3b01af34022917275a214620461d461301a0125a1107cf15]⟩,⟨2,0xee2b32ab4bdd6db7938a,0x1001010210011,[.raw 2 0x1f77df5 23 0x53b053405300a22021d021a041902140f11012e020604]⟩,⟨2,0xcd08d4b3f25b75a2401e,0x1011010200011,[.raw 2 0x1d77ff5 14 0x13901330131022408012b020604]⟩,⟨2,0x91f932038d9db769cb54,0x1200101010001,[.raw 2 0x1fdddfd 29 0x13402053b053a05390535193305310a2b01270a2306210220041a1919]⟩,⟨2,0x18473c8e36c2fc5f4ed2,0x1011011200011,[.raw 2 0x1d75ff5 12 0x1390131012c022408012b02]⟩,⟨2,0x89e73008884f7d24000a,0x1011010200110,[.raw 2 0x1d77fd7 21 0x13902053b053405310a2e052b041f021d04190a11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7956.length) := [(0x1554d3a95654fd7bdb3de,1,38),(0xe067d3279913652d4916,1,39),(0x2be0abf12f6887b7438e8,13,20),(0x3d2f39e8180487c78349c,13,51),(0xd6eb0f45d3c097a87922,13,52),(0x63ff432788e03fed8c3c,14,14),(0x5f65b2eeaf78bc474a0,14,48),(0x1f5d4514e8ee3495a9c96,14,52),(0x107c29c287276738a7cc6,14,57),(0x5f261e763372ed60a480e,15,49),(0x247f6cadcd7d3e140061c,16,33),(0x61babd7ecea1caf3206,17,39),(0x14ae41113aba8e444d724,17,43),(0x2255627296493e3f0128,19,25),(0x20b5910ae0f8783b8e982,19,43),(0x1c2243e78df4b581e5e48,20,32),(0x27b5a5e3061f0f731d91c,20,33),(0xeb222326226f1e6979e,20,38),(0x812d6c23582e50219f7a,20,47),(0xbc181c0f0bb2ce1d8eacc,20,57),(0x182547a1997d94e6729f8,20,59),(0x31e5f72613c72ad93dcc,21,29),(0x46b551f0bf32b430b8884,22,33),(0x8c5470250d36ad115fa82,22,48),(0x3e9f5a1355d77348c4f52,22,59),(0x9c8d7739c8bac4a2b28c,24,29),(0xf0aa5e0647e20c834e58,24,39),(0xaa1e17fbb05cec5fe428e,24,46),(0x2995ea57a64ada05c0554,25,25),(0x2b650d6a264e9ad81ef60,25,29),(0x4c7fe02bd80dd9d697a2,25,39),(0x36f7a61a58c7bfd36a3a4,25,46),(0x583faec167a7d0102106e,26,46),(0x610310bdce84a1fffe1f6,26,52),(0x941d5711b00d8cf778ff8,26,59),(0xd8c2ec4ae4bc58fd1ec6,27,46),(0x195e10c01c72f33e10d34,29,29),(0x1990c77524d3eab961944,29,32),(0x6339f640be52d5b3b066,29,38),(0x46e824426bc650284fc,29,57),(0x5a3fc22204324d7df08a0,29,58),(0x5b399180c0e1e331c8b00,30,46),(0x434a768572438b7b9aa2e,30,51),(0x252194cdf2443f816f7f2,30,52),(0x5472f4033f80787a78fc,30,56),(0xca9e275e1982b329f62c,31,39),(0x3f3c593eee8980dac0f08,31,50),(0x63b0f9406cddc221b4e5c,31,51),(0x6229a5ad92113b46306a2,31,52),(0x2220bc378c62da7977bfe,31,56),(0x4f92c42b01dde92f0ed5c,31,59),(0x61b8cfd7efb546ccabce6,32,46),(0x1e121cab2b46137194384,32,49),(0x4c5a694bfa7d56c25ae64,33,33),(0x85c3d057e79806b1d52a,33,39),(0x6dbd2cd8d0b465854dd46,33,46),(0x12abcd78e8d2e3dcced3dc,33,52),(0x198a996479f76e33bd6d2,38,46),(0x10b5a534621188868de3d,38,49),(0xb84d52e8e895b0f413e1,38,51),(0x1805b160bfbbebbc91908,38,52),(0x4d00ed827bff692a99a,39,39),(0x8f500549c19097ddcd19,39,50),(0x10c9f8ef95dcba5fd6f1b,39,52),(0x12f460804a693b9a2eecf,39,58),(0x40e4d472b85382fc5116,40,50),(0x99973f152408bd70f197,40,52),(0x29eb0aac6776a99af5c1,40,59),(0x11b6e107263ff96f8a96f,41,49),(0x40d7bf506a09f9bccdbc,42,48),(0x66b799434c5a583a2bc4e,43,43),(0xefc52c204a797257c366a,53,53),(0x11e13f734648670e117f2,53,56)]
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
theorem conclusion : AffineWireTree.Solves t7956 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7956

namespace W113Vega13.C00.N7958
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7958
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7958.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x275d58423add0,0x1001120111000,[.raw 2 0x1f5f57f 27 0xf380a350f340a330f321431052e021d0618021414150130020604]⟩,⟨2,0x6e24eedb6ac90,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x7730e65071af0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x12193433b1dae0,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013602]⟩,⟨2,0x57efd2b62dac0,0x210010001111,[.raw 2 0x3df7f55 18 0x132013101300601380134012e020902060a]⟩,⟨2,0x8b51c017c73d0,0x110101001112,[.raw 2 0x35ddf57 6 0x13602012d02]⟩,⟨2,0x2d9f5d3db9c00,0x110101021101,[.raw 2 0x35ddf5d 25 0xa3905350f340a330a3105300a210420021b04181915013802]⟩,⟨2,0x8feda6179200,0x210010000111,[.raw 2 0x3df7fd5 27 0x1300223381934233232310f2b0128022704200a1d08120e115f17]⟩,⟨2,0x348cb17c4f030,0x100101210011,[.raw 2 0x37dddf5 25 0x5380f360a3405330f2e0f2b0a24021e041d0e191915013902]⟩,⟨2,0x1d4caf3abee80,0x2011010101100,[.raw 2 0x3d7775f 10 0x1390201380136013406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7958.length) := [(0x3193e152d6be80,1,43),(0x624059fc31120,2,39),(0x1b223b61ab3220,3,33),(0x1e80d8cb14b980,3,57),(0x8032163add3990,12,57),(0x4f0c9f8b14b00,13,46),(0x1cd79d0d48460,14,33),(0xec05623c45c0,14,46),(0x9018b827d9ca0,14,50),(0x4ebe8ac30b710,14,52),(0xde95208d23c90,14,54),(0x10a2f949df32c0,15,49),(0x12792085fe02f0,16,52),(0x6b5022671e92,17,29),(0x3aad19c4ee0,17,39),(0x9364690195f30,17,54),(0xe35daa03390,19,52),(0x1fdb69e9348430,19,56),(0x12d75f0e92e4e0,20,32),(0x895ebbe542390,20,57),(0x4ea609a1a2950,21,43),(0x46bb811b00a70,21,56),(0x10803ed93ea82,22,29),(0xf311132b671e0,22,52),(0x27d6bffa758c40,22,56),(0x127d6a44ac5d80,22,57),(0x364395bb3026c,24,29),(0x1d88fa59658b60,24,36),(0x1328e33bc64d0,24,39),(0x5219cb5e615b80,24,46),(0x26c21cf1b20d30,24,49),(0xf77b67ab84ae0,24,51),(0xb4b880e37e50,24,56),(0x119988c72e61c0,25,46),(0x523999c28d440,25,56),(0x723bbe94e5500,26,52),(0x6ab2cd444dd80,26,56),(0x2e1693fe0fdb2,27,29),(0x222f8a0563552,28,29),(0xd6bede28693d8,28,52),(0x71845fb4b0ae,29,31),(0xcbbebb8d74a1c,29,33),(0x9b71b05808d8,29,38),(0x9f6c8201caae,29,39),(0xb7f5ff4c5ba4b,29,46),(0x143a5bc1b3207,29,50),(0x18ed874e157ee,29,51),(0x2b0df905f0500,30,52),(0x46148302907e70,32,46),(0x3659693d5923c0,32,49),(0xd5c135afb9e20,32,51),(0x25291864c0ed18,32,52),(0x16d2fd52438d0,32,54),(0x443af1bbed2b10,32,56),(0x609c07898b460,33,33),(0xeab46713b80,33,39),(0x10e213b2caaa40,33,46),(0x6f72e05246ef0,33,50),(0x17836842e03748,33,52),(0x7a7a4727b0780,33,54),(0xfa4c2956cb6d0,33,57),(0x34bb0508a5e310,36,43),(0x152e508ccb4b0,39,43),(0x13745a33b6598,39,50),(0x118840e866f7c,39,52),(0x7b7e5c6b19e8,41,52),(0x5843ede2214,42,52),(0x6d43b02a67008,43,49),(0x3e6ea34ec6a310,45,56),(0x895a7e98319020,46,48),(0x3be654b1701a20,46,49),(0x1095cc1c788550,46,56),(0x1df1765a4669c0,47,49),(0x42245b687f2450,49,51),(0xc0d34090f5c70,49,56),(0x3ce4a6f97baf40,50,50),(0x306d8d6cf65210,50,57),(0x2d3cb478a1e050,51,51),(0x3b1e4aa6d0b6b0,51,53),(0x2e629264faa000,53,53),(0x2b89a88edfae08,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t7958 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7958

namespace W113Vega13.C00.N7959
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7959
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7959.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x51499f80093c,0x1001120111000,[.raw 2 0x1f5f57f 27 0xf380a350f340a330f321431052e021d0618021414150130020604]⟩,⟨2,0x2c676cf9ca7ac,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013602]⟩,⟨2,0x19327234a6670,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xa6f9c952ea58,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x13f53e2ce3a8,0x110101001112,[.raw 2 0x35ddf57 6 0x13602012d02]⟩,⟨2,0xb083d0f2080,0x210010001111,[.raw 2 0x3df7f55 18 0x132013101300601380134012e020902060a]⟩,⟨2,0xfd93f5e19204,0x110021000111,[.raw 2 0x35fdfd5 27 0x1300206040f380a350f340a330f321431052e021d061802141415]⟩,⟨2,0x68727c399ed0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x6ab1602ab8a0,0x1011010101102,[.raw 2 0x1d7775f 23 0x53505330a310530052f052e04180416020e0f13013902]⟩,⟨2,0x138fb4de25a40,0x100201010011,[.raw 2 0x37fddf5 35 0x1390203a9377d3501963302933101fa2e042801276e1d01d218018c1401960e078417]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7959.length) := [(0x9c451b2e5480,2,39),(0x3eff6ad8ea138,12,33),(0x625e2c21d61b0,12,50),(0x628dd6c8ef80,13,29),(0x85bd810eb07c,13,46),(0xe591f94479d0,14,14),(0x197f0d410910,14,39),(0xc582b6d063cc,14,48),(0x347370b09e584,14,50),(0x3ebdea48b6998,15,49),(0x1c014af31af44,15,52),(0x8e03e19c6788,16,48),(0x1418697600b34,17,57),(0x14e7966a275b8,19,48),(0x287ad522c2a20,20,24),(0x1e9dafe3fdb20,20,32),(0x12d9f7a4f68,20,38),(0x32ccc0bcaf13c,20,49),(0x5b5fbc9be4080,20,50),(0x2e38c382e5c2a,20,52),(0x314d381bf33a,20,56),(0x6bef46d391f8,21,24),(0x3d6c6be4fd08,21,43),(0x806139d936d4,21,57),(0x639d29645120,22,32),(0xa100817b90d0,22,51),(0x129d9dc503292,22,52),(0x3af810565cd66,22,56),(0xfaa8bd06e7b0,24,25),(0x37fc24e5b110,24,29),(0x1febe50c8f4,24,39),(0x17b654798b0c,24,42),(0xbecc1fb659450,24,46),(0xb54d04156f74,24,49),(0x435bd876153cc,24,51),(0x32bd307ddd2e6,24,52),(0x1f632c81bb140,24,53),(0x4404f70763cb2,24,56),(0x45af950488a84,25,46),(0x43e1fd48f60ac,25,56),(0x3077a9cee2fc,26,46),(0x4f35dc8f1a34c,26,49),(0x14dff0ec83960,26,52),(0x1d0989df46c,28,49),(0x4e4ca456520e,28,52),(0xa337da1efb30,29,29),(0xe9b421046bd0,29,32),(0x20ac95794a034,29,49),(0x2267f81bb42d8,29,51),(0x8c83969f006e,29,52),(0x56c051100f78,29,53),(0x1124c62f70a3c,29,56),(0x3b68c943ac228,31,51),(0x9eb88ceee9034,32,46),(0x46a3e8f1f644,32,47),(0x24a7691772e9c,32,49),(0x2a4938b31ceee,32,52),(0x404a86573e98c,32,56),(0x36ed1bffb8350,33,49),(0x4949e29072870,33,50),(0x6249b3e58238,33,51),(0xefc0990a7dc4,33,52),(0xf7ae0e46fe63c,34,56),(0x1d2c39102d4,38,46),(0x4d1e10c1852e,38,49),(0xdb1034df1fe,39,48),(0xdbf6cf7415b,41,52),(0xcecacffbf8b,41,56),(0x4d533975c0e0,42,49),(0xe955c1db55,42,52),(0x27ead04d5886,42,56),(0x3cbedfdd8616,43,52),(0x9b412ce2ee25,45,56),(0x119b94156fe950,46,48),(0x8004cc5dc7d22,46,56),(0x1fef6311423a,47,47),(0x19aed6bcbbe8,50,50),(0x1a9ef19b9642e,51,53),(0x3924408b181ea,51,55),(0x3dc4d6b5416fc,53,53),(0x50e45056504c,55,56),(0x4bf248bf62d68,57,57)]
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
theorem conclusion : AffineWireTree.Solves t7959 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7959

namespace W113Vega13.C00.N7960
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7960
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7960.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x226518dbd6a3bd23952,0x1001020111000,[.raw 2 0x1f7f57f 30 0x13601320131063735373437323730032a1e21081f1e1b1e19080f01cd15]⟩,⟨2,0x32cd8ff78397e145bc6,0x1001020110000,[.raw 2 0x1f7f5ff 22 0x13602012a01290128012701261421461f141a01af11]⟩,⟨2,0x9b7e18afd33fbc881c4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x63101d8160ca5a2eb7a,0x1001010120010,[.raw 2 0x1f777f7 25 0x13602010405360535053405330531052e06210218020e0a13]⟩,⟨2,0x1694d8ea3e0cfe90dd2,0x1201101110000,[.raw 2 0x1f5d5ff 33 0x4d83602ac34062a122701267820781d0182133c12781108b31501320131013006]⟩,⟨2,0x4d697b7abf695176238,0x110101020111,[.raw 2 0x35ddfd5 33 0x1963619341930192b042a012732247821141d1415320201c81701360132013106]⟩,⟨2,0x35bd8281b09b19d34c6,0x110101021101,[.raw 2 0x35ddf5d 25 0x5360535053405330531052e06210218020e0a130136020104]⟩,⟨2,0x3605cb94caa66ec131a,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013602]⟩,⟨2,0x5c70c7ae4c8d94a0f3a,0x1001010210000,[.raw 2 0x1f77dff 23 0x1360205310f2e0421041f021e02190216021504131413]⟩,⟨2,0x12a2551e9d47deba086,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020132020604]⟩,⟨2,0xfd2aacdc3c9814a9ac,0x210010000111,[.raw 2 0x3df7fd5 23 0x130022d36053405320a31052b02271021021d10123213]⟩,⟨2,0x1facba7fe8ecb261740,0x1200101010001,[.raw 2 0x1fdddfd 29 0x134020f3605350f33053105300a2b01270a230821021a02160a091419]⟩,⟨2,0x21a601c8b8d12ce29f8,0x1001020110010,[.raw 2 0x1f7f5f7 31 0x1360201040f350f340f3305320f310530052e02210220061f0618040e1919]⟩,⟨2,0xf0cedf0ec4001a7742,0x1100100210000,[.raw 2 0x17dfdff 20 0x1360134012e020108013501310130020902010a]⟩,⟨2,0x23edb8abd0231c8d7e,0x11011201011,[.raw 2 0x3d75f75 20 0x1350133013102010801360134012e020202010a]⟩,⟨2,0x198c80482958b1a42c6,0x110121001101,[.raw 2 0x35ddf5d 31 0xf350f340f3305320f310530052e02210220061f0618040e19190136020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7960.length) := [(0x142006023d076566bb48,1,17),(0x23b153940ba9cdf7dc,3,40),(0x578093e62edd4e17514,13,20),(0x737f3fc902968a93048,13,50),(0x84fbc25bad8624b9d6,13,51),(0xa999ee353daa74d37b6,13,52),(0x50ad80d1fed42f776e8,14,14),(0x55b7330fbac2f44074c,14,20),(0x461b2d76c5f037dd69c,14,22),(0x3c970252b9b8239168c,14,29),(0x751195aa0abff2955a,14,39),(0x3bba468cfcb23bae462,14,52),(0x5764ccf9b9e34649c26,15,49),(0x1732035d9683552f33c,17,22),(0xe63767cb3101b5e6e4,17,29),(0x64c635b7687f993c854,17,33),(0x2e2d574a085450fe20,17,46),(0x25084667d222cdeccc8,20,20),(0x47a3370243048a05e24,20,32),(0x2e3b53b7de2182f4744,20,33),(0x49b928addb77ceced0,20,38),(0x755ee37a2f4985b647e,20,54),(0x2f72a4283597adf6bb0,21,29),(0x1059786e3cbad7d8a62,21,46),(0x52a5f22cc652ee7cbfe,21,52),(0x148b23f3dafafc08730,22,26),(0xea2b9b45812a6939a88,22,33),(0x413f6ccfcc077beffe,23,51),(0x9735f7dc2acda8d91ba,23,54),(0xa7180a60830ae4a90,24,29),(0x2181d8cb06a52bce3a2,24,39),(0x13578dc9b25cc78c3d98,24,46),(0xbdcc892e3c5024b56ec,24,54),(0x17e7fa40b40a887f75c,25,25),(0x44977b4bf51c318c7cc,25,29),(0x111f7ef292bdf5bdcf6,25,39),(0x3a46441aee41d1485b8,26,29),(0x17eebef66fb24c34e1ce,26,46),(0x75cecca64c9f5f5f39a,26,49),(0x2501b8bd106b5954f576,26,54),(0x82bce155c8c0a2b6b2,27,39),(0x2f7073cd575608999ee,27,54),(0x3f5974ffd1d964c2e80,29,29),(0x62e1bc13c402cdce5d8,29,32),(0x4c392ec713598add8c0,29,33),(0x10af4b9c103954b8ea8,29,38),(0x12aaccbbdfbceddaabe,29,54),(0x17cd5c561c1399ff90,30,39),(0x2bb1f8f6c2ea67ac396,30,49),(0xba90e11d2c524772fe,31,39),(0x1ad44445bd2b1e13856,31,46),(0x5c52e2c45d8d4e8428,31,49),(0x12f6afde6db8cb6c556e,31,51),(0x2617d9a9bc88c0d47da,31,52),(0x17246ef21f5dfc18f3d8,32,46),(0xc81f8ddde658f15034,33,39),(0xdda35f8c7196d454598,33,46),(0x16d874230d61fc4f9420,33,52),(0x1505548d06b8fe3c4,38,39),(0x3a3c65454f7577df018,38,46),(0x2c20df9bc4dabae6beb,38,49),(0xfedcffb5d2fdb15889,38,51),(0x368cf91c410707e26bc,38,52),(0x48681c4f3e3febed0f,39,48),(0x1e339681d5ace049dc3,39,50),(0xa238902facdadede66,39,52),(0x1e44e855f8faf0b65f,39,53),(0x2da84b0ab1adeb6060,40,48),(0x14dc721fe67e74c17d5,40,49),(0x2c87f2a249d8d5bcbb,40,51),(0x11995bf70859b299126,41,49),(0x5506de4f203dd28912,41,54),(0x2c72156d1234e14e7e3,42,46),(0x961a82fbc1479e001,42,49),(0xcdd8a4f5aedaf6d153,42,53),(0x1505710f9bee624929b0,53,53)]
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
theorem conclusion : AffineWireTree.Solves t7960 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7960

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve7960 : AffineWireTree.Solves t7960 goal := N7960.conclusion
theorem solve7959 : AffineWireTree.Solves t7959 goal := N7959.conclusion
theorem solve7958 : AffineWireTree.Solves t7958 goal := N7958.conclusion
theorem solve7957 : AffineWireTree.Solves t7957 goal := AffineWireTree.combine t7957 l7957 goal solve7958 solve7959
theorem solve7956 : AffineWireTree.Solves t7956 goal := N7956.conclusion
theorem solve7955 : AffineWireTree.Solves t7955 goal := N7955.conclusion
theorem solve7954 : AffineWireTree.Solves t7954 goal := N7954.conclusion
theorem solve7953 : AffineWireTree.Solves t7953 goal := N7953.conclusion
theorem solve7952 : AffineWireTree.Solves t7952 goal := AffineWireTree.combine t7952 l7952 goal solve7953 solve7954
theorem solve7951 : AffineWireTree.Solves t7951 goal := AffineWireTree.combine t7951 l7951 goal solve7952 solve7955
theorem solve7950 : AffineWireTree.Solves t7950 goal := AffineWireTree.combine t7950 l7950 goal solve7951 solve7956
theorem solve7949 : AffineWireTree.Solves t7949 goal := N7949.conclusion
theorem solve7948 : AffineWireTree.Solves t7948 goal := AffineWireTree.combine t7948 l7948 goal solve7949 solve7950
theorem solve7947 : AffineWireTree.Solves t7947 goal := N7947.conclusion
theorem solve7946 : AffineWireTree.Solves t7946 goal := N7946.conclusion
theorem solve7945 : AffineWireTree.Solves t7945 goal := AffineWireTree.combine t7945 l7945 goal solve7946 solve7947
theorem solve7944 : AffineWireTree.Solves t7944 goal := N7944.conclusion
theorem solve7943 : AffineWireTree.Solves t7943 goal := AffineWireTree.combine t7943 l7943 goal solve7944 solve7945
theorem solve7942 : AffineWireTree.Solves t7942 goal := N7942.conclusion
theorem solve7941 : AffineWireTree.Solves t7941 goal := N7941.conclusion
theorem solve7940 : AffineWireTree.Solves t7940 goal := N7940.conclusion
theorem solve7939 : AffineWireTree.Solves t7939 goal := AffineWireTree.combine t7939 l7939 goal solve7940 solve7941
theorem solve7938 : AffineWireTree.Solves t7938 goal := N7938.conclusion
theorem solve7937 : AffineWireTree.Solves t7937 goal := AffineWireTree.combine t7937 l7937 goal solve7938 solve7939
theorem solve7936 : AffineWireTree.Solves t7936 goal := N7936.conclusion
theorem solve7935 : AffineWireTree.Solves t7935 goal := AffineWireTree.combine t7935 l7935 goal solve7936 solve7937
theorem solve7934 : AffineWireTree.Solves t7934 goal := AffineWireTree.combine t7934 l7934 goal solve7935 solve7942
theorem solve7933 : AffineWireTree.Solves t7933 goal := AffineWireTree.combine t7933 l7933 goal solve7934 solve7943
theorem solve7932 : AffineWireTree.Solves t7932 goal := AffineWireTree.combine t7932 l7932 goal solve7933 solve7948
theorem solve7931 : AffineWireTree.Solves t7931 goal := AffineWireTree.combine t7931 l7931 goal solve7932 solve7957
theorem solve7930 : AffineWireTree.Solves t7930 goal := N7930.conclusion
theorem solve7929 : AffineWireTree.Solves t7929 goal := AffineWireTree.combine t7929 l7929 goal solve7930 solve7931
theorem solve7928 : AffineWireTree.Solves t7928 goal := AffineWireTree.combine t7928 l7928 goal solve7929 solve7960
theorem solve7927 : AffineWireTree.Solves t7927 goal := N7927.conclusion
theorem solve7926 : AffineWireTree.Solves t7926 goal := N7926.conclusion
theorem solve7925 : AffineWireTree.Solves t7925 goal := N7925.conclusion
theorem solve7924 : AffineWireTree.Solves t7924 goal := N7924.conclusion
theorem solve7923 : AffineWireTree.Solves t7923 goal := AffineWireTree.combine t7923 l7923 goal solve7924 solve7925
theorem solve7922 : AffineWireTree.Solves t7922 goal := AffineWireTree.combine t7922 l7922 goal solve7923 solve7926
theorem solve7921 : AffineWireTree.Solves t7921 goal := N7921.conclusion
theorem solve7920 : AffineWireTree.Solves t7920 goal := AffineWireTree.combine t7920 l7920 goal solve7921 solve7922
theorem solve7919 : AffineWireTree.Solves t7919 goal := AffineWireTree.combine t7919 l7919 goal solve7920 solve7927
theorem solve7918 : AffineWireTree.Solves t7918 goal := N7918.conclusion
theorem solve7917 : AffineWireTree.Solves t7917 goal := N7917.conclusion
theorem solve7916 : AffineWireTree.Solves t7916 goal := AffineWireTree.combine t7916 l7916 goal solve7917 solve7918
theorem solve7915 : AffineWireTree.Solves t7915 goal := N7915.conclusion
theorem solve7914 : AffineWireTree.Solves t7914 goal := AffineWireTree.combine t7914 l7914 goal solve7915 solve7916
theorem solve7913 : AffineWireTree.Solves t7913 goal := AffineWireTree.combine t7913 l7913 goal solve7914 solve7919
theorem solve7912 : AffineWireTree.Solves t7912 goal := AffineWireTree.combine t7912 l7912 goal solve7913 solve7928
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
    have v7830 : Valid t7830 x := by
      refine push_valid 38 t7774 ⟨negLinear l7774, true⟩ x v7774 ?_
      change 0 < evalLinear (negLinear l7774) x
      rw [evalLinear_neg, e7774]
      exact neg_pos.mpr (hneg 4476 (by decide))
    have e7830 : evalLinear l7830 x = signedMass w 1710 := eval_mask w 1710 l7830 (by decide +kernel)
    have v7912 : Valid t7912 x := by
      refine push_valid 38 t7830 ⟨negLinear l7830, true⟩ x v7830 ?_
      change 0 < evalLinear (negLinear l7830) x
      rw [evalLinear_neg, e7830]
      exact neg_pos.mpr (hneg 1710 (by decide))
    exact solve7912 x (fun j => hw.nonneg _) (weights_mass w hw) v7912
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1.H3 := W113Vega13.PhysicalCase.solution
