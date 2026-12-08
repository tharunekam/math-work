import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
def t13701 := AffineClosure.negative t12107 l12107
def l13701 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t13775 := AffineClosure.negative t13701 l13701
def l13775 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t13791 := AffineClosure.negative t13775 l13775
def l13791 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t13891 := AffineClosure.negative t13791 l13791
def l13891 : Linear 13 := ![-1,1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1]
def t13892 := AffineClosure.positive t13891 l13891
def l13892 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,-1,1]
def t13893 := AffineClosure.positive t13892 l13892
def l13893 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t13894 := AffineClosure.positive t13893 l13893
def l13894 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t13895 := AffineClosure.positive t13894 l13894
def l13895 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t13896 := AffineClosure.positive t13895 l13895
def t13897 := AffineClosure.negative t13895 l13895
def l13897 : Linear 13 := ![-1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t13898 := AffineClosure.positive t13897 l13897
def l13898 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t13899 := AffineClosure.positive t13898 l13898
def t13900 := AffineClosure.negative t13898 l13898
def t13901 := AffineClosure.negative t13897 l13897
def l13901 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t13902 := AffineClosure.positive t13901 l13901
def l13902 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t13903 := AffineClosure.positive t13902 l13902
def t13904 := AffineClosure.negative t13902 l13902
def t13905 := AffineClosure.negative t13901 l13901
def t13906 := AffineClosure.negative t13894 l13894
def t13907 := AffineClosure.negative t13893 l13893
def l13907 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t13908 := AffineClosure.positive t13907 l13907
def l13908 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t13909 := AffineClosure.positive t13908 l13908
def t13910 := AffineClosure.negative t13908 l13908
def l13910 : Linear 13 := ![-1,-1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t13911 := AffineClosure.positive t13910 l13910
def t13912 := AffineClosure.negative t13910 l13910
def l13912 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,-1]
def t13913 := AffineClosure.positive t13912 l13912
def t13914 := AffineClosure.negative t13912 l13912
def t13915 := AffineClosure.negative t13907 l13907
def t13916 := AffineClosure.negative t13892 l13892
def l13916 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t13917 := AffineClosure.positive t13916 l13916
def l13917 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t13918 := AffineClosure.positive t13917 l13917
def l13918 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t13919 := AffineClosure.positive t13918 l13918
def t13920 := AffineClosure.negative t13918 l13918
def l13920 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t13921 := AffineClosure.positive t13920 l13920
def l13921 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,-1,-1]
def t13922 := AffineClosure.positive t13921 l13921
def t13923 := AffineClosure.negative t13921 l13921
def t13924 := AffineClosure.negative t13920 l13920
def t13925 := AffineClosure.negative t13917 l13917
def l13925 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t13926 := AffineClosure.positive t13925 l13925
def l13926 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t13927 := AffineClosure.positive t13926 l13926
def t13928 := AffineClosure.negative t13926 l13926
def t13929 := AffineClosure.negative t13925 l13925
def l13929 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t13930 := AffineClosure.positive t13929 l13929
def t13931 := AffineClosure.negative t13929 l13929
def t13932 := AffineClosure.negative t13916 l13916
def l13932 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t13933 := AffineClosure.positive t13932 l13932
def l13933 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t13934 := AffineClosure.positive t13933 l13933
def l13934 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t13935 := AffineClosure.positive t13934 l13934
def t13936 := AffineClosure.negative t13934 l13934
def l13936 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t13937 := AffineClosure.positive t13936 l13936
def l13937 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t13938 := AffineClosure.positive t13937 l13937
def t13939 := AffineClosure.negative t13937 l13937
def l13939 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t13940 := AffineClosure.positive t13939 l13939
def t13941 := AffineClosure.negative t13939 l13939
def t13942 := AffineClosure.negative t13936 l13936
def t13943 := AffineClosure.negative t13933 l13933
def t13944 := AffineClosure.negative t13932 l13932
def l13944 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,1,-1,-1,-1]
def t13945 := AffineClosure.positive t13944 l13944
def l13945 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,1,-1,-1,-1,-1]
def t13946 := AffineClosure.positive t13945 l13945
def l13946 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t13947 := AffineClosure.positive t13946 l13946
def l13947 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t13948 := AffineClosure.positive t13947 l13947
def t13949 := AffineClosure.negative t13947 l13947
def t13950 := AffineClosure.negative t13946 l13946
def t13951 := AffineClosure.negative t13945 l13945
def l13951 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t13952 := AffineClosure.positive t13951 l13951
def t13953 := AffineClosure.negative t13951 l13951
def t13954 := AffineClosure.negative t13944 l13944
end W113Vega13.C00

namespace W113Vega13.C00.N13896
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13896
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13896.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x38311,0x110102000110,[.raw 2 0x35dffd7 23 0x1390205360a3405310a240a23041a0219021802120a13]⟩,⟨2,0x45620,0x110201000110,[.raw 2 0x35fdfd7 27 0x139020a3405311e30282f01280a24021a0e190e1802103c0b4617]⟩,⟨2,0x1feaf,0x120101011001,[.raw 2 0x37ddd7d 10 0x1310200040132020104]⟩,⟨2,0x1f863,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,29882,0x120100111100,[.raw 2 0x37df55f 10 0x1310222020206012b02]⟩,⟨2,0x1af06,0x111201000001,[.raw 2 0x357dffd 23 0x1390134012f06053905310a24041a0219021802100a0f]⟩,⟨2,23867,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201310222020206]⟩,⟨2,61698,0x111021000001,[.raw 2 0x357dffd 19 0x13402053905310a24041a0219021802100a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13896.length) := [(3314,0,0),(7012,0,1),(5468,0,2),(6326,0,3),(6374,0,4),(6472,0,5),(6685,0,6),(6012,0,7),(5812,0,8),(5906,0,9),(5853,0,10),(0x1dadef,0,11),(6053,0,12),(0x2b36a5,0,34),(0x311fd2,0,36),(0x1d1e39,0,47),(0x1e0f81,0,52),(3541,1,1),(5658,1,2),(6112,1,3),(6932,1,4),(6024,1,5),(6376,1,6),(5964,1,7),(5733,1,8),(5742,1,9),(6081,1,10),(6133,1,11),(0x4accbb,1,12),(0x62342b,1,35),(0x6229d,1,44),(0x3ed96,1,46),(2473,2,2),(7282,2,3),(5764,2,4),(7570,2,5),(5411,2,6),(7042,2,7),(5011,2,8),(5527,2,9),(7281,2,10),(5664,2,11),(6403,2,12),(0x3ea0a4,2,34),(2959,3,3),(5871,3,4),(5622,3,5),(6379,3,6),(5720,3,7),(7178,3,8),(6880,3,9),(5343,3,10),(6834,3,11),(5853,3,12),(0xd27cd,3,24),(0x4de4b,3,29),(0xb25ce4,3,34),(3061,4,4),(5968,4,5),(7207,4,6),(5806,4,7),(6364,4,8),(6138,4,9),(5711,4,10),(6139,4,11),(6575,4,12),(2423,5,5),(6321,5,6),(5670,5,7),(7380,5,8),(6835,5,9),(5857,5,10),(6569,5,11),(6503,5,12),(2678,6,6),(6587,6,7),(4927,6,8),(5298,6,9),(7300,6,10),(5560,6,11),(6164,6,12),(2923,7,7),(7116,7,8),(6842,7,9),(5543,7,10),(6499,7,11),(6199,7,12),(2327,8,8),(5283,8,9),(7593,8,10),(5544,8,11),(6133,8,12),(2830,9,9),(7271,9,10),(5763,9,11),(6389,9,12),(2222,10,10),(6891,10,11),(5572,10,12),(3083,11,11),(6236,11,12),(44953,11,25),(0x1d75dc,11,26),(0x160e0e,11,44),(0x274fc5,11,45),(0x2541b2,11,46),(0x1cddcd,11,50),(0x17e78f,11,54),(2647,12,12),(0x1994e,12,16),(0x1f941b,12,47),(0x2f8b5,12,48),(0x2268b9,12,51),(0x31349,13,36),(29611,13,47),(0x6508f,13,52),(0x1f6a9,14,57),(0x72241,15,36),(45769,15,49),(0x19df8,16,44),(3280,18,29),(0x1e090,18,49),(0x89e30,19,49),(0x2ebd9,19,52),(0x607bc,23,49),(0x95dc5,23,52),(0x459cb,24,34),(0x22728,24,35),(0x75983,24,36),(0x1c220,24,49),(24333,24,52),(0x75e86,25,36),(0x40a1a,25,47),(48719,25,52),(64573,26,34),(0x140c31,26,36),(0x701ef,26,49),(0x5b69a,29,35),(32897,29,55),(0xa844e,31,49),(43562,33,49),(76014,33,57),(0x4a77ec,34,44),(0x11550e,34,45),(0x65b6e,34,48),(33860,34,50),(0x24f224,34,52),(0x1c01e4,34,54),(0x3ef1d,35,51),(40025,36,40),(0x162f31,36,44),(0x1a18f6,36,46),(0x2d49b8,36,50),(5894,41,52),(0x137f14,44,47),(0xacae0,44,49),(0x636c9,44,51),(0x144c7c,45,57),(0x8642c,46,49),(0x2ea12,47,47),(0x10af40,47,50),(0x37bee,47,52),(0xa7011,48,57),(0xb2804,49,49),(0x35143,52,52),(92603,56,57),(0x6b729,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(186,![26,-7,31,6,17,-27,-40,-1,2,-1,19,10,-8]),(1725,![34,40,-18,-4,24,-10,15,-13,-12,-14,-9,3,-3]),(1045,![3,4,34,-24,-8,-26,27,-21,40,26,-37,17,-4]),(638,![3,6,-3,4,-16,-21,7,-3,8,-4,21,-6,40]),(1490,![21,-8,27,24,-3,-10,-40,0,4,4,11,24,-14])]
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
theorem conclusion : AffineWireTree.Solves t13896 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13896

namespace W113Vega13.C00.N13899
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13899
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13899.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 38 → CachedRows.Data := ![⟨2,0x105648b033683e902c,0x1002010101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x76c81f12eb0937b0c6,0x1001020101100,[.raw 2 0x1f7f75f 29 0x13b02233323312330232c012950240a22021d0c1a0219100d0a074b19]⟩,⟨2,0xa3d8287cc73fbeff0,0x110100201100,[.raw 2 0x35dff5f 24 0x13a022204012a01290128012701261421141a461901af11]⟩,⟨2,0x64759f805fc8c1a30,0x1001010102110,[.raw 2 0x1f777d7 12 0x13b02010401390138013106]⟩,⟨2,0x8c951ff2fadbdf886e,0x1000120101100,[.raw 2 0x1fdf75f 29 0x13b0224041e33053214310a2d052c081d0a1a04190218040f020d2817]⟩,⟨2,0xc4a0a99d0225cd3ec,0x1000210101100,[.raw 2 0x1ff775f 24 0x13b022404012a01290128012701261421461d141a01af11]⟩,⟨2,0x4841bf4d3b72e49122,0x110102001100,[.raw 2 0x35dff5f 22 0x13a02012a01290128012701261421141a461901af11]⟩,⟨2,0x1d96de18e84fd389a6,0x110102011000,[.raw 2 0x35dfd7f 21 0x13102373b3738012a0a1f0a1a20190a150a116911]⟩,⟨2,0xa1bcf1dcf8bbb96a4,0x110101002100,[.raw 2 0x35ddfdf 8 0x13a020139020104]⟩,⟨2,0x855ad3013df9529cd4,0x120100101100,[.raw 2 0x37df75f 29 0x13a0222040a3205310530052e0a2b0421021d021a06190218040d1917]⟩,⟨2,0x45ee8968237cd5e60,0x110201000111,[.raw 2 0x35fdfd5 21 0x138020a3b053905310a24041d0219021802100a11]⟩,⟨2,0x12f575b0a7fe83fc46,0x110102000111,[.raw 2 0x35dffd5 21 0x138025a3b5a310128012701260a210a1a2e197311]⟩,⟨2,0x12fb590f225b83d6b6,0x110101000211,[.raw 2 0x35ddff5 19 0x138020a3b05320a31052c061a0218020d140f]⟩,⟨2,0xc4ab7537cce62a604,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13b0224043233012902842328203e1d141a141614130a0d01cd13]⟩,⟨2,0x5af60c25efff2e96a,0x120101001100,[.raw 2 0x37ddf5f 29 0x13a0205390a350a320530052f14220221021d041a0219020f080d1919]⟩,⟨2,0x1a2198907344bc266,0x1001010112001,[.raw 2 0x1f775fd 6 0x13902013702]⟩,⟨2,0x393322ee1a0831c5a,0x112101010010,[.raw 2 0x35dddf7 25 0xf3b05320a31052c0a24081d020d1e010f11013b0139013806]⟩,⟨2,0x191588dedef900c44,0x1001210100111,[.raw 2 0x1f777d5 23 0x2d3b0538012a50240a22101d0c1a0219020e2313013102]⟩,⟨2,0x7bdc3dc26ad6a9d0,0x1001210110011,[.raw 2 0x1f775f5 23 0x53b05300a240a22021d021902180213020d0a13013a02]⟩,⟨2,0x15446cf4f71ad3ef6,0x112101010000,[.raw 2 0x35dddff 25 0xf3b05320a31052c0a24081d020d0f0f013b01390138020108]⟩,⟨2,0x52ef4aaf1ec2e2014,0x1002010101110,[.raw 2 0x1ff7757 29 0x13b020104053837341932282f0f2e192c0a240e21181d0818040d5f17]⟩,⟨2,0x1c62b31d8cda83cf0,0x1010010201111,[.raw 2 0x1df7f55 27 0x1300223020c06143b05330a310a2c0a240a22061d021902130f13]⟩,⟨2,0x93691c51df0c5abda,0x10120001111,[.raw 2 0x3ddff55 31 0x130026e3b053505343231322c01291e241422041d141902131a0d5a0b5f1b]⟩,⟨2,0xc4fe97fceca6e1690,0x120010101100,[.raw 2 0x37f775f 35 0x13b0131012d0222080a38193614320530192f052e0a2404210e1d0a190418080d3219]⟩,⟨2,0xa42b4b41e7007607c,0x1021010100011,[.raw 2 0x1f777f5 23 0x12b022204053b053a05320a31052c06210218020d1411]⟩,⟨2,0xb866fa2701607af9c,0x1011210011,[.raw 2 0x3f75df5 29 0x53b053905350a33053105300a2c021d041a04190f15013a0222020c06]⟩,⟨2,0xb3d5d07fd9b71c9f6,0x110012000111,[.raw 2 0x35f7fd5 34 0x12d0201dc3b0182366e3502a73101f02f03272c1d081c7e191e181617601104e219]⟩,⟨2,0x21bcb9eccb79648588,0x1001012110000,[.raw 2 0x1f775ff 23 0xf3b05320a31052c0a24021d0619020d0f110138020304]⟩,⟨2,0x281e36cb3e56c8870,0x1001012110010,[.raw 2 0x1f775f7 25 0xa3b05350531052c04190218040d14010f11013a0139013806]⟩,⟨2,0x115b69c337faf0f9f8,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af11013a022204]⟩,⟨2,0x21313b1af0277f8b8,0x1101210011,[.raw 2 0x3f5ddf5 27 0x53b05350530052c041d021a021902120a11013b012e012d022208]⟩,⟨2,0x5e295859c603568c6,0x1001020111001,[.raw 2 0x1f7f57d 23 0x139021e3b05320a310f2d052c2824081d020d1e010f13]⟩,⟨2,0x10111dcafdb250172,0x101101210000,[.raw 2 0x375ddff 27 0x143b05330a310a2c0a240a22061d021902130f1301300223020c06]⟩,⟨2,0x6284b1cbdbb39f454,0x110200101100,[.raw 2 0x35ff75f 19 0x13a0222040f3b14240221041d0219020d050d]⟩,⟨2,0x769fd0a747362d6f2,0x1011010200011,[.raw 2 0x1d77ff5 27 0x12b022204143b0f3705352331372c0a230a22081f0e1a08124615]⟩,⟨2,0x902f30ed8e1100b4,0x111201010011,[.raw 2 0x357ddf5 24 0x12a01290128012701261421461d141a01af11013b022404]⟩,⟨2,0x370fa24a5543c654a,0x1001011210001,[.raw 2 0x1f75dfd 25 0x14390a3805360a340532052e0a2c0819021819130137022204]⟩,⟨2,0x10c22ef007f41b4a2,0x1010100201110,[.raw 2 0x1ddff57 12 0x13602220401390133012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13899.length) := [(0xa114f58168c2415f98,13,13),(0x7e31d7b54d60952050,13,14),(0x632af7561b350d56c,13,18),(0x34b918df09726ad6,13,40),(0xead3f282e8610180,15,15),(0x18c99fa2f8787aa7c0,15,16),(0x1c2040335a28008228,15,17),(0x3df52b29fe682d9e4,15,18),(0x6634f3001a9df1db64,15,26),(0x8a186c87516572fe0,15,33),(0x2c50291f7584f744b4,16,22),(0xf3eee44850dda9220,16,26),(0x1be5294e9959b5efe4,16,31),(0x178545cc42901e4c28,16,33),(0x2da5d3c377ea4aeb0,16,38),(0x124a2e53f939dcc164,17,17),(0x4308bbc01fd06d288,17,19),(0x3a9533e691624c28a,18,41),(0x22403a9fe4ea5ee8c,19,28),(0x20223b95fb64a02e4,19,29),(0x4044772bf6c9405c8,22,24),(0x1ec9778fb4a821c5a4,23,53),(0x3341c9b89ae0025d24,25,25),(0xbea0ca1feec4f3aa,26,40),(0x54511dc6bee2594a4,26,42),(0x334d8784983024e26c,27,53),(0xbbdcbfd50228548,28,31),(0xa24ad7c787bab4130,28,44),(0xc6620571f3d5f64aa,29,41),(0x120c58228f02e5a0,29,42),(0x5e9cc2e8dc5876bb38,33,33),(0x404ffadc0469da020,33,40),(0x358207e8674cd8e798,34,38),(0xc09c98802de780724,34,42),(0x29156cd0337ecfd910,36,38),(0x1d58227e5dacff80a,38,46),(0x205721fd1198745da2,38,58),(0x804dd80a60995d37c,38,59),(0xa4d5ebac1e435095,39,52),(0x54b2fe08bbac2d9b2,40,45),(0x8806da7d6713357bc,40,48),(0x628a6ad2bd2bb770b,40,49),(0x9ec43c4647e0b4600,40,57),(0x13dd971ab11a1674a7,41,44),(0x17fc8d2df3a687cdcd,41,47),(0x592572be44a8df281,41,52),(0x17c156167e0046aa8c,41,53),(0x36ee8348845346a5f,41,58),(0x482e0ec4231876a24e,41,59),(0x141ec8ca9b380b7e50,42,44),(0x1882e918df87c72113,42,48),(0x826cb0895a3cc98a,42,53),(0x49de1916a543be0a6,42,55),(0x27d5f1303320e360d,42,59)]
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
theorem conclusion : AffineWireTree.Solves t13899 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13899

namespace W113Vega13.C00.N13900
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13900
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13900.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1e3ef,0x110101000112,[.raw 2 0x35ddfd7 6 0x13802013902]⟩,⟨2,0x30f43,0x110101002110,[.raw 2 0x35ddfd7 6 0x13702013902]⟩,⟨2,0x4b56a,0x120101010011,[.raw 2 0x37dddf5 8 0x13b020132020304]⟩,⟨2,91725,0x110100201100,[.raw 2 0x35dff5f 24 0x13a022204012a01290128012701261421141a461901af11]⟩,⟨2,5901,0x120100101100,[.raw 2 0x37df75f 29 0x13a0222040a3205310530052e0a2b0421021d021a06190218040d1917]⟩,⟨2,98949,0x1000102111100,[.raw 2 0x1fdf55f 10 0x1390136012c06013302]⟩,⟨2,9631,0x1001010111002,[.raw 2 0x1f7757f 6 0x13902013802]⟩,⟨2,54223,0x120100111100,[.raw 2 0x37df55f 23 0xa3a05320a31052c1e220221021d041a020f1413012b02]⟩,⟨2,0x1a056,0x111012000011,[.raw 2 0x3577ff5 10 0x1330201390136012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13900.length) := [(2526,0,0),(7105,0,1),(6657,0,2),(5428,0,3),(5267,0,4),(6254,0,5),(6612,0,6),(6817,0,7),(7068,0,8),(7240,0,9),(5897,0,10),(6298,0,11),(6519,0,12),(2395,1,1),(5701,1,2),(7198,1,3),(5986,1,4),(6239,1,5),(5143,1,6),(6817,1,7),(6657,1,8),(6597,1,9),(6593,1,10),(6165,1,11),(0x4392f4,1,12),(81010,1,52),(0x1f0e6,1,53),(2747,2,2),(6093,2,3),(6275,2,4),(5622,2,5),(6735,2,6),(6988,2,7),(5981,2,8),(5926,2,9),(6654,2,10),(6014,2,11),(5986,2,12),(13205,2,58),(2749,3,3),(5390,3,4),(5863,3,5),(7180,3,6),(7013,3,7),(6632,3,8),(6693,3,9),(6203,3,10),(6143,3,11),(6307,3,12),(3467,4,4),(5620,4,5),(6213,4,6),(7005,4,7),(7295,4,8),(7279,4,9),(5716,4,10),(6833,4,11),(6012,4,12),(2780,5,5),(6977,5,6),(7292,5,7),(6326,5,8),(6285,5,9),(6591,5,10),(5958,5,11),(6211,5,12),(2305,6,6),(5959,6,7),(6834,6,8),(6841,6,9),(6106,6,10),(6403,6,11),(6533,6,12),(2138,7,7),(5240,7,8),(5137,7,9),(6144,7,10),(6290,7,11),(6342,7,12),(2440,8,8),(4794,8,9),(6480,8,10),(6125,8,11),(5901,8,12),(2338,9,9),(6571,9,10),(6116,9,11),(5926,9,12),(3062,10,10),(6200,10,11),(6506,10,12),(3182,11,11),(0x1829b4,11,12),(0x21082a,11,26),(0xb7b64,11,33),(0x632db,11,35),(0x27f586,11,44),(0x9de58,11,45),(0x22e724,11,46),(0x263ca8,11,50),(3074,12,12),(31791,12,24),(0x4cd0d,12,26),(0xa6459,12,34),(0x8b5f3,12,48),(0x8449d,13,36),(77825,14,53),(0x7f517,15,58),(56137,16,19),(0x7c412,16,34),(0x88724,16,52),(85885,16,53),(0x38fb3,16,58),(64074,19,26),(0x9dad7,19,49),(54331,19,54),(0x48e75,19,58),(0xa6248,20,58),(0x1b663,22,58),(8401,24,29),(0x67300,24,34),(21194,24,47),(0x366ed,24,58),(64937,25,53),(0x13ba31,26,34),(0x1305da,26,36),(0x363a1,26,53),(81560,26,58),(35887,27,58),(0x2e83f,29,36),(0x81d00,29,44),(0x80e16,29,52),(65541,29,57),(0x2aca9,32,58),(0x55fe8,33,36),(0x5abbb,33,58),(0x29f38b,34,36),(0xeaac2,34,45),(10150,34,46),(58610,34,48),(0x9675b,34,50),(0x1e4b9,34,57),(90176,34,58),(0x600d3,35,36),(0x4d30e,35,53),(0x3476dc,36,44),(0x11b519,36,46),(0x3a4263,36,49),(0x3661f4,36,50),(0x851f8,36,57),(9703,39,53),(0x16b589,44,47),(0x54bf0,44,53),(7460,45,47),(0x66905,46,47),(0x8c859,47,49),(0x153d22,47,50),(0x186a9b,47,57),(0x5f6bd,49,52),(6889,53,53),(97181,53,54),(0x66d26,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(161,![29,1,-8,19,36,4,5,-33,-36,-40,6,0,-11]),(1384,![9,13,31,8,-11,2,-7,-19,2,-4,-4,0,40]),(86326,![4,4,-1,3,2,-2,-1,-3,-2,-2,2,1,-1]),(522,![5,13,-6,16,-40,10,1,7,0,3,8,-11,11]),(89007,![2,-4,-4,1,0,-3,0,4,0,0,2,0,-1]),(163,![24,-38,-37,6,0,-31,2,40,2,-1,17,-5,-8]),(534,![13,-29,10,25,3,18,-40,-11,11,10,-2,4,5]),(1733,![8,0,-18,12,40,-9,3,-11,-9,-13,-4,13,-18]),(32053,![1,-1,3,-3,2,-4,-2,3,3,2,-1,0,-3])]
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
theorem conclusion : AffineWireTree.Solves t13900 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13900

namespace W113Vega13.C00.N13903
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13903
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13903.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xe0e93c60a2807a061943a98,0x110101000012,[.raw 2 0x35ddff7 8 0x13c020139020204]⟩,⟨2,0x1ef30af0d404ec0219aa210,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x4a6c801ac22d31b0e0eab38,0x120101000011,[.raw 2 0x37ddff5 19 0x13c02053205310220021a02180216020d0a0f]⟩,⟨2,0xf88a33524516e3289be2d4,0x120101010001,[.raw 2 0x37dddfd 12 0x13b02013901370132020108]⟩,⟨2,0x11f00871eda4525b0ba361c,0x111012000011,[.raw 2 0x3577ff5 10 0x1330201390136012c06]⟩,⟨2,0xef8f5226310c1cffffc778,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201390137012c06]⟩,⟨2,0xb6c17d1e3426d707cf82ec,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201310222020206]⟩,⟨2,0x1e59e083a48bff879934508,0x1000102111100,[.raw 2 0x1fdf55f 10 0x1390136012c06013302]⟩,⟨2,0x215706a9134bd3f2850e5f6,0x110101200100,[.raw 2 0x35ddfdf 23 0x13c023701340232012f022c0224022303110139020104]⟩,⟨2,0x11cde507ae6dd18dde4b106,0x1001010112001,[.raw 2 0x1f775fd 6 0x13902013702]⟩,⟨2,0x5ac91839587fcc89e2c2c,0x1001010111002,[.raw 2 0x1f7757f 6 0x13902013802]⟩,⟨2,0x2013c968f14a9d720546f8a,0x1001010110021,[.raw 2 0x1f775fd 6 0x13a02013702]⟩,⟨2,0x5a661e1e9f6165db399f06,0x10101200110,[.raw 2 0x3dddfd7 27 0xa3805370536193505340a320a2c0221061a02181e150139020b04]⟩,⟨2,0x1164430d0d17cdd2d1941fe,0x1021100111000,[.raw 2 0x1f5f57f 12 0x1320131012f020108012d02]⟩,⟨2,0xbecdc2deba8f9630fbfec,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x9b3cd78e9338308031dc96,0x1001011210001,[.raw 2 0x1f75dfd 25 0x53b0f390536053405320a2c06190217020e19130137022204]⟩,⟨2,0x92b69512a52cbb0587122e,0x1010102001110,[.raw 2 0x1ddff57 10 0x1360201390133012c06]⟩,⟨2,0x4e58e958d589f0950d6d4f8,0x110201011000,[.raw 2 0x35fdd7f 15 0x131020f3c0a23021a0618020e050b]⟩,⟨2,0x1ee0408b7d983b87e79def0,0x1011010200011,[.raw 2 0x1d77ff5 12 0x12b02220401390137012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13903.length) := [(0x31692910d77bc599e22fd0,11,40),(0x2edb266afa2c20c36c6d8a0,13,18),(0x12cb170c5e9edcb2c4b0cf0,13,25),(0x14f7ccd4a55270c03882398,13,26),(0x57ca9da8b47196159cf2e0,13,39),(0x35863a3fd1a4483c5908654,14,14),(0x2ff5f6b5ae47801bf2f3e5c,14,16),(0x38081102c8315094a898550,14,22),(0xd3de890b4f6c7b0de396644,14,26),(0x4f003cd9a03c4c6627bce0,14,31),(0x35f9384cbfea48f1fb6c08,14,42),(0x2c02bdbba723321d4c67f08,14,54),(0x20721daf6dc3bf28746d80c,15,17),(0x2a07e02b99a1b56f1a7294,15,26),(0x1eb45eb5a65332cb6d6f738,16,16),(0x3f2d81521734ee19ac6a62c,16,22),(0x3d62e74bc75b7daade72888,17,17),(0x7a851b708280df60a3ad8,17,18),(0xe2f3f4cc204c3557874448,18,24),(0x22307e3d291467b079990ac,18,26),(0x108f334768b7489efdf7b24,18,57),(0x2bfd898f605c6d4e0729fd8,19,25),(0xfd2bcd712b845b84506c1e,19,52),(0x218d2b6e897fe36207c1496,20,52),(0xeda1e49f755f753fc3f314,21,50),(0xa0210e1c59ed9eeda1e7214,22,35),(0x1ce8716ba0026669a73fc86,23,46),(0x818e8ed2f33981b58076c4,23,49),(0xd75686af42024924b784bca,23,50),(0xa888020e33f695253e168,23,52),(0x13a16993e9060c4db295be8,24,24),(0xd85f2a41ecb4813ed8dd54,24,39),(0x45f0437024c714f738038,24,40),(0x68aaa86513d2c744a3a4090,24,52),(0x1c03e1d1fb7a4ccba3c7ad8,25,29),(0x40c6432679b0a605917a484c,26,35),(0x18d46fe84aaec90a31c3b5c,26,57),(0x78d78461ea89f91b26a4a02,27,52),(0x1af23b3f32fe1f2a0de9476,27,60),(0x2a54055bbb9cb904890036,29,44),(0x3f59e250579a9852f457c68,29,45),(0x5ac56601be4b700ee9da21a,31,49),(0x8b82da8d5d06bdf2517f22,31,50),(0x729194160c89e9408afb63c,31,52),(0xcb6b2643fe3ef322ac4d184,33,35),(0x9b74d0573cd99b69facec90,33,46),(0x41f3b121df1e358a113e720,33,49),(0x6ada04988fb9952b7bca82,33,55),(0x206c827e0aa8e024b1fd920,34,38),(0xf678f98226e50b0000924c,35,41),(0x920a821baaca01ef13c964,35,42),(0xe757f37984639f6b886865,38,44),(0x11219902c92d5278fd5bd91,38,60),(0xcdc9aa07dbb76f663ffa,39,39),(0x79f9c9118489d5ce91480c,39,44),(0x1a618ae1cd5b840b44494a,39,45),(0x90eadec75379e4a680fa6e,39,49),(0x6553231391a45088981883,39,50),(0x8ac8a73b6a3ca33f3912e,39,52),(0x9d254e1e83580d0b575648,39,53),(0x11d41fa932831e4f4adb65c,39,60),(0x73a3114f34b6b87056a50f,40,46),(0xaf223ebb55f0ed4b7009e,40,49),(0x20a52d1ddcbaac843f0f38,41,44),(0x3aad26f08d063a5c1bdc16,41,49),(0x117a261c082bdbe4c3b1b0e,41,52),(0x15e186ac9089d9c6fab5010,42,44),(0x310c3ef246257a27c2fcc22,42,49),(0xcaee07dbc179f3a3585a9c,42,50),(0x562c86b0c4e7bcf5569f82,42,52),(0x78bcaefd4969296ce42d23,42,54),(0x23b59d87cf5a9203f4a9706,42,60),(0x20c9bd1986f09e8413519b9,50,54)]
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
theorem conclusion : AffineWireTree.Solves t13903 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13903

namespace W113Vega13.C00.N13904
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13904
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13904.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1176c493,0x110101020001,[.raw 2 0x35ddffd 8 0x13b02013c020104]⟩,⟨2,0x55a5b0c,0x110101000211,[.raw 2 0x35ddff5 6 0x13802013c02]⟩,⟨2,0x7711a94,0x110101000112,[.raw 2 0x35ddfd7 6 0x13802013902]⟩,⟨2,0x697fa92,0x110101002110,[.raw 2 0x35ddfd7 6 0x13702013902]⟩,⟨2,0x189933d,0x110101001120,[.raw 2 0x35ddf5f 6 0x13702013a02]⟩,⟨2,0x3f40eba,0x111012000011,[.raw 2 0x3577ff5 10 0x1330201390136012c06]⟩,⟨2,0x153b15,0x1001010111200,[.raw 2 0x1f7757f 6 0x13c02013802]⟩,⟨2,0x1888210,0x100102111100,[.raw 2 0x37df55f 10 0x1390137012c06012b02]⟩,⟨2,0x1d0aac2,0x1000102111100,[.raw 2 0x1fdf55f 10 0x1390136012c06013302]⟩,⟨2,0x1291360,0x1001010111002,[.raw 2 0x1f7757f 6 0x13902013802]⟩,⟨2,0x362d11f,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13c022404013302]⟩,⟨2,0x4b0ba5f,0x1021010101110,[.raw 2 0x1f77757 12 0x13c0137012b022208013b02]⟩,⟨2,0x497ec80,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201390137012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13904.length) := [(0x26ab7,0,0),(0x4ce0b,0,1),(0x4d6a6,0,2),(0x4d9a6,0,3),(0x4d3b9,0,4),(0x4d4c7,0,5),(0x4cfc5,0,6),(0x4d3a8,0,7),(0x4d6b4,0,8),(0x4d72e,0,9),(0x4d8bc,0,10),(0x4d500,0,11),(0x4d4f4,0,12),(0x26bc5,1,1),(0x4cf97,1,2),(0x4d1d3,1,3),(0x4d7ae,1,4),(0x4d4af,1,5),(0x4d921,1,6),(0x4d50d,1,7),(0x4d4d9,1,8),(0x4d5e9,1,9),(0x4d38f,1,10),(0x4d527,1,11),(0x4d4fa,1,12),(0x26e59,2,2),(0x4d40a,2,3),(0x4d127,2,4),(0x4d57c,2,5),(0x4cf9e,2,6),(0x4d346,2,7),(0x4d7fd,2,8),(0x4d8c1,2,9),(0x4d6cc,2,10),(0x4d53b,2,11),(0x4d52d,2,12),(0x26e4a,3,3),(0x4d4b7,3,4),(0x4d505,3,5),(0x4d229,3,6),(0x4d5a2,3,7),(0x4d42c,3,8),(0x4d226,3,9),(0x4d720,3,10),(0x4d499,3,11),(0x4d510,3,12),(0x26bb7,4,4),(0x4d4e2,4,5),(0x4d73a,4,6),(0x4d4d7,4,7),(0x4d2fd,4,8),(0x4d32d,4,9),(0x4d4df,4,10),(0x4d4f5,4,11),(0x4d506,4,12),(0x26aa2,5,5),(0x4d4be,5,6),(0x4d4f4,5,7),(0x4d524,5,8),(0x4d51e,5,9),(0x4d4be,5,10),(0x4d4c6,5,11),(0x4d523,5,12),(0x26d0a,6,6),(0x4d664,6,7),(0x4d47f,6,8),(0x4d45d,6,9),(0x4d1f0,6,10),(0x4d4e1,6,11),(0x4d4e4,6,12),(0x26b14,7,7),(0x4d5b7,7,8),(0x4d4db,7,9),(0x4d36e,7,10),(0x4d4d6,7,11),(0x4d4c5,7,12),(0x26b0f,8,8),(0x4d52c,8,9),(0x4d3a3,8,10),(0x4d4d9,8,11),(0x4d4be,8,12),(0x26ab6,9,9),(0x4d3f9,9,10),(0x4d4f4,9,11),(0x4d4db,9,12),(0x26bd9,10,10),(0x4d4f0,10,11),(0x4d501,10,12),(0x26a76,11,11),(0x4d4e7,11,12),(0x491ae275,11,13),(0x3439682a,11,17),(0x9f11f4e,11,23),(0x3154bc7c,11,25),(0x1ca84f22,11,26),(0xadd41e,11,30),(0x58884c32,11,31),(0x4933666,11,33),(0x64805536,11,45),(0x7f60f71,11,46),(0x2e4bba6e,11,54),(0xacb23ba5,11,60),(0x26a88,12,12),(0x45fbdca,12,17),(0x156e7d3,12,18),(0x1bf0c089,12,22),(0x1c175bc8,12,26),(0x23f117d,12,41),(0x97a0643,13,36),(0x1686f340,13,52),(0x1dc02168,14,53),(0x1b63b75,14,54),(0x6877101,14,55),(0x6f2ff8a,15,36),(0x1992aee,15,52),(0x7032fed,16,47),(0x49fcf83,16,52),(0x2c8ab8e,16,54),(0x4414a63,17,53),(0x25ae1b3,18,34),(0x420ed3f,18,46),(0xd3a1a57,19,54),(0x575a5af,20,36),(0x5040900,22,36),(0x25a26a4a,22,52),(0x2d28bdd,24,53),(0x2184d5c3,25,53),(0xb219767,28,36),(0x10f21c29,29,44),(0x1a13af95,31,53),(0x238ef940,32,55),(0x541834b1,33,36),(0x384cd9e,33,52),(0x13b068201,34,34),(0x4bbb799c,34,35),(0xd5fc945b,34,44),(0x8211459e,34,52),(0x8a7a77cf,34,54),(0xa2536b1e,35,47),(0x485b1fe7,35,52),(0x1180ca93,35,55),(0x2bc4b8,36,38),(0xb4c85162,36,49),(0x12ff118e2,36,50),(0x775c2f,42,54),(0x1b98a966,44,47),(0x6125957,44,49),(0xeaaa9c2,44,53),(0x9528ea6,44,55),(0x12337a62,46,56),(0x50010f3e,47,49),(0x1285e2a5,47,50),(0xca2b420,48,52),(0x10640941,49,52),(0x4ab0bce9,49,53),(0x175a03aa,49,59),(0xe26fe7e,50,52),(0x259d5d9c,50,55),(0x1c4fd2af,52,53),(0x7d2c557f,52,59),(0x3b2675b,53,54),(0x10dee102,53,60),(0x16a90f7e,54,59),(0x39c8d98d,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xf8878,![40,16,-14,25,21,-3,-8,-14,-36,-35,27,0,1]),(0x3955e,![28,-40,39,22,-22,1,-39,-6,13,12,18,0,0]),(0x3dfc63,![1,2,3,-4,0,0,0,-2,-1,0,1,0,0]),(0xbc050,![9,18,28,-40,2,1,-4,-18,-11,4,6,3,1]),(0x153868,![40,34,9,-10,8,-1,4,-7,-28,-28,3,0,0])]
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
theorem conclusion : AffineWireTree.Solves t13904 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13904

namespace W113Vega13.C00.N13905
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13905
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13905.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x7e22665e7bcf213124,0x110101010021,[.raw 2 0x35dddfd 10 0x13a0138013106013b02]⟩,⟨2,0x23498c52b670d602ae,0x110101012001,[.raw 2 0x35dddfd 10 0x1390138013106013b02]⟩,⟨2,0x660c5f32f418aac96a,0x1001010111002,[.raw 2 0x1f7757f 6 0x13902013802]⟩,⟨2,0x5ed11c53fa163447d6,0x110101002110,[.raw 2 0x35ddfd7 6 0x13702013902]⟩,⟨2,0x7e58ab0b11ed799562,0x110101001120,[.raw 2 0x35ddf5f 6 0x13702013a02]⟩,⟨2,0x496bf2486ba61e4b2a,0x120101011000,[.raw 2 0x37ddd7f 17 0x13102053a1e381e3201290a1a0c163c0d]⟩,⟨2,0x812522994f00e0342,0x110101021000,[.raw 2 0x35ddf7f 19 0x131020a3a0a380532052c061a0218020d140f]⟩,⟨2,0x796fac69a2dd5d2822,0x1001210111000,[.raw 2 0x1f7757f 32 0x6e3b503a0a354b347331372f0a2e01297824021d34180413041001b41b013802]⟩,⟨2,0x7d0768c9edcc4b52d0,0x1001102111000,[.raw 2 0x1f5f57f 23 0x53b0536053505340a310a2f0419021804111413012d02]⟩,⟨2,0x12f071ac4883ddcf7c,0x1002010101110,[.raw 2 0x1ff7757 27 0x13b02053837341932282f0f2e192c0a240e21181d0818040d5f17]⟩,⟨2,0x8d75e6dcce8820a37e,0x112101010001,[.raw 2 0x35dddfd 27 0x53837341932282f0f2e192c0a240e21181d0818040d5f17013b02]⟩,⟨2,0x537fd98cf1f77e938e,0x120100111100,[.raw 2 0x37df55f 10 0x1310222020206012b02]⟩,⟨2,0x349f468dce804cf262,0x110012000111,[.raw 2 0x35f7fd5 23 0x12d02053b0536053505340a310a2f0419021804111413]⟩,⟨2,0x539fa7b63140241800,0x110010201110,[.raw 2 0x35f7f57 16 0x13b0131012d022208012f012c012b06]⟩,⟨2,0x4822723d637631961e,0x111012000011,[.raw 2 0x3577ff5 10 0x1330201390136012c06]⟩,⟨2,0x4ab1f5bc3e04defe2a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13905.length) := [(0x14e0161ffe0cee69a04,11,13),(0x103b0545055f428f84,11,14),(0x6a80564aadcccdd8648,11,26),(0x1a470c9a311e4d2c37c,11,33),(0xc8b77dce36e9211a0,12,22),(0x3b29400c1b0e34c16c,12,26),(0x23104e0b2892d0d8,13,52),(0x8d521c7020004a18,14,14),(0x6defff35f4c11bc0dc,14,29),(0xc743538e2cad55609c,15,34),(0xa98243cac8c4fa5e4,16,16),(0xeca951d2b1ca42cb74,16,34),(0xb4dd6e6b8551c94c6a,16,46),(0x940c81b9d158f37892,16,49),(0xa4a779450ce9b7bb4a,16,50),(0x35c7b46327ca4a9582,16,54),(0x71cec6c5a35051ef08,16,55),(0x4d6eaec8507e18b918,17,34),(0xeda8049da3cb94e8b2,17,44),(0x2479bddeffa3b5a4aa4,18,35),(0x1e935f7ac1d341f6c9a,18,46),(0x1876b9f7e10821481ca,18,49),(0x1997a45fa553080d646,18,50),(0x428b096f068177e192,19,53),(0xebe1be51b1cbea4484,19,58),(0x8f796ed76cfbd5e29e,19,59),(0x4c3f3542d76735f024,20,36),(0x31a1f5a3b7734fdeee,20,46),(0x1e49a6e29dea32e0190,21,36),(0xb65fd2cd3f20d0292c,22,34),(0x6ff9b967d12de5aa04,24,44),(0x6db9d61cc26bcd4766,24,52),(0xf706ef63b76165c6f0,24,53),(0x8ed9c2313fecc47416,25,52),(0x7573d23a4c5a01c718,25,53),(0x10339e32e56bb01b722,25,59),(0xb0c4ec342f0aa23c9c,27,52),(0x481358ed55c0b0bc34,29,29),(0x16dd5ef7be5116b1f4c,29,36),(0x3d4552c02a5d7cdecb2,29,44),(0x201754571d2bff99e14,29,46),(0x355fcdb99f1a46534a,29,53),(0x8dc76d2bb23da3e2dc,29,56),(0x29f2eff0889f8bc1790,31,34),(0x2d7009f7c235a8d5c02,31,49),(0x3ea30cbf19fd4298150,32,34),(0xb51704b72c9d03510e,32,49),(0x2783c6272743453e4c0,33,34),(0x159ad28477e4a6fc120,33,36),(0x8c4e901dc6f94a64a6,36,38),(0x11d4ba0c3d7fb65610,36,40),(0x72c0cdeb687893894,36,41),(0x346722b8c861060f68a,36,48),(0x9adc6273a785d37d84,36,53),(0x22e7ca47c074e462f,39,49),(0x16e48c603f56bf0ae,40,46),(0x2fce6cbed0f1309b1,40,49),(0x445084707085cde969,41,52),(0xe03c130c108c67a82,42,49),(0x140ea86660c07f059bb,44,44),(0x467ef125fc37c2a5b63,44,47),(0x3286811441b8190532d,45,56),(0xc3b7a529b873ac40e7,46,46),(0x128d3da7678a29be213,46,47),(0xb329793aa23014dc8d,47,47),(0x791652d2200b691ed4,47,50),(0x65ddd471c03f834e04f,47,57),(0x311a9f13c7b1f9a0eda,48,52),(0x93e2636090ffd33662,48,56),(0x1d78fcf5ff9a11665b,49,53),(0x50dc5d18ea2f8c71a9f,50,52),(0x5f540838c6d280c4ccb,50,59),(0xefcd73fd473ee43f22,53,53),(0x23314099f87924ed02,53,54),(0x174ef6faf7806011c21,56,56),(0x66646139ee29f7ce48,59,59)]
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
theorem conclusion : AffineWireTree.Solves t13905 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13905

namespace W113Vega13.C00.N13906
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13906
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13906.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1b9fb6cb5c80d8390282,0x110101020111,[.raw 2 0x35ddfd5 21 0x532052d052c0a240421041d021a0a0c0f11013802]⟩,⟨2,0x6d39f0acc53fe4d50ac,0x110101002111,[.raw 2 0x35ddfd5 10 0x137012f012d06013802]⟩,⟨2,0x1c7c6ae56bcb480011e,0x1001020111000,[.raw 2 0x1f7f57f 21 0x138023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x35ba416b86ee679acd76,0x1001010121000,[.raw 2 0x1f7777f 21 0x138020532052d052c0a240421041d021a0a0c0f11]⟩,⟨2,0x2e06c37eb4fd41fc7534,0x1001010112000,[.raw 2 0x1f775ff 10 0x138020137012f012d06]⟩,⟨2,0x3673853866551f3448ae,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2d012a012946240a210a1f0e1b0a187811013802]⟩,⟨2,0x2aede394d0c5780c8b2,0x110102001110,[.raw 2 0x35dff57 25 0x137020a3805360a340532142f052e142d0a2c081902181915]⟩,⟨2,0x4046607330981f4db814,0x120101011000,[.raw 2 0x37ddd7f 31 0x1310205353c32052f052d012a3c243c220a210c1d0e1a0a1916160e0e781b]⟩,⟨2,0x29d82a5359cd383877b2,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1380130012c020c08013302]⟩,⟨2,0x5cf80f0bb2fa3c3bf2b4,0x1001102111000,[.raw 2 0x1f5f57f 25 0x538053705360535053405310a2f0419021804111415012d02]⟩,⟨2,0x47d913ca3edd18bb2852,0x1010010201110,[.raw 2 0x1df7f57 16 0x1380136012d0222080133012f012c06]⟩,⟨2,0x28e473c88dee5f62c14,0x100120111100,[.raw 2 0x37df55f 12 0x1380130012c020b08012b02]⟩,⟨2,0x10ecea696507507ecce2,0x1020010101110,[.raw 2 0x1ff7757 34 0x1380136012d0222084b342332372f142e232c14241421221d0a18020e040d018217]⟩,⟨2,0x1d1fc3df97444da0238,0x1001012110001,[.raw 2 0x1f775fd 25 0xa3805360a340532142f052e142d0a2c081902181915013702]⟩,⟨2,0x8d0ff1aecff6348c474,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x7187ddb5c4574b1d4b8,0x121101010001,[.raw 2 0x375ddfd 34 0x4b342332372f142e232c14241421221d0a18020e040d01821701380136012d022208]⟩,⟨2,0x19a982ca914ac7944fe,0x110012000111,[.raw 2 0x35f7fd5 25 0x12d020538053705360535053405310a2f0419021804111415]⟩,⟨2,0x2b0922757d58e4ba816,0x1001101210001,[.raw 2 0x1f5ddfd 16 0x12f012c012b0601380137012d022208]⟩,⟨2,0x1ea9319e18ebdabfcdc2,0x120101011001,[.raw 2 0x37ddd7d 12 0x131012f012d060132020104]⟩,⟨2,0xc3438435c28ad7fc1e2,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13906.length) := [(0x1df1a750ea7f1b990534,11,13),(0x3866ac2f21cba52bd9fc,11,19),(0x8f36c0319c0547a7a030,11,26),(0xfa767c632268d9d89bbc,12,18),(0x2fc2b3e1302ac4b6c73f0,12,26),(0x34ae1331fefee077a92e,13,55),(0x1e294a9df6a3f32a9fd0,14,14),(0x146ced9633d4b97a6b4c,14,29),(0x8125765bc5ddb398d4ea,14,51),(0x7c3d1abcf780c7080ee6,14,55),(0xf22caa60b515367ca12a,15,55),(0x79147f01c621e301a3c,16,26),(0x97aaf10b1a9985bc9ef4,16,54),(0x51aea290fdafe01c7b74,17,34),(0x14c3ba4ebff3f8659e96,17,44),(0xa2b0005b073842be2e60,18,36),(0xc80249dcb878749a47b4,18,44),(0x6be53b00c58e57f1125a,18,46),(0xfc1fbda195ed24df804,19,19),(0xf34ead67660a6bf09550,19,35),(0x20bd1a753fb546330362,20,54),(0x12cd055ce2604b795b790,22,34),(0x1f6d6f99a29080ad8e0c,23,52),(0xa725512a90f50a03c54a,24,44),(0x6e911ceda72d0fbe2308,24,56),(0x4d04d52e777cda6915f8,25,52),(0x92a8995ba65702d02886,25,54),(0x199450840859a139065a4,26,34),(0x428531543a1e76c0e16e,26,46),(0x1c51614075d411cc21c,26,50),(0x33aff2c243890f250354,26,55),(0xa66da120a3ddf088375c,27,44),(0x2ccc10514585a3c01700,29,35),(0xbd85d3ae4f4e4ddec37a,29,44),(0x7546e892d0bbae9825de,29,45),(0x7307d7762e1dad66e79a,29,54),(0x5db2a66f654be24f5600,30,36),(0x156a6d9b6c36bd5fff0f8,31,34),(0x137c01c1efa0eedc84d24,31,36),(0x3557e5e6bcf3676092c8,32,34),(0x128818e06cca85790aa18,32,36),(0x5efd196525781d8cf128,32,47),(0x2408e670134f9ef48b78,33,34),(0x16ea7b9223d2fe48b7c4,33,46),(0x10ba7de2e9c4301949aac,33,49),(0x6cb352df233a11f7bfe6,33,55),(0x287049d921fb59e5eb10,34,38),(0xb41bde0dd995626f5a8,34,40),(0xcb734cd37d4c5ce261ea,35,47),(0x18f152fcbc101e5b9d82,36,39),(0x730c9c1455e3e932952,36,40),(0x2d0f5043550870f94da,39,44),(0x45f476389d1221750df,39,45),(0x10a03773be7c90c02e67,39,50),(0x28e9050725172a48d5d,39,54),(0x1e011654e6a5f3a89ee,40,47),(0x23e9f1ea98d8d170948,40,52),(0x241ced992fcf5c684298,40,56),(0x4e49b828731827708cc,42,44),(0x10e2c35293b242c8a21e,42,52),(0x36d3b77c0813181ad83,42,56),(0x76309bf9daf6796941f,44,44),(0x7e0dff2d844069e0a69b,44,55),(0xa14da6d2ff48b938feb8,45,55),(0x3d8bbe31ba1f564c9800,46,46),(0x61de074e7078b16adc5b,46,47),(0xc251b679f5c018d4038d,48,52),(0x29cce59e326522ae9ffa,48,53),(0x1d28aa14dd6ce6c17d388,50,55),(0x9320193566eaadbd01a4,52,52),(0x85cf98252358bb52473,53,53),(0x45ba7f14c94068d0dfad,53,54)]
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
theorem conclusion : AffineWireTree.Solves t13906 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13906

namespace W113Vega13.C00.N13909
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13909
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13909.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3b1fa,0x110101001112,[.raw 2 0x35ddf57 8 0x138020304013702]⟩,⟨2,23617,0x110101000112,[.raw 2 0x35ddfd7 8 0x138020137020304]⟩,⟨2,0x2f00c,0x120101010001,[.raw 2 0x37dddfd 14 0x138013701310601320203020106]⟩,⟨2,0x3d2e2,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013302]⟩,⟨2,45608,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,19009,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x2107c,0x1001010111002,[.raw 2 0x1f7757f 8 0x137020304013802]⟩,⟨2,88811,0x211011000011,[.raw 2 0x3d75ff5 6 0x13302013902]⟩,⟨2,2376,0x111012000011,[.raw 2 0x3577ff5 12 0x1330201370136012c020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13909.length) := [(24263,0,0),(48829,0,1),(48550,0,2),(48256,0,3),(48833,0,4),(48975,0,5),(48801,0,6),(48580,0,7),(48937,0,8),(48342,0,9),(48821,0,10),(48775,0,11),(48230,0,12),(24385,1,1),(48863,1,2),(48783,1,3),(48760,1,4),(48543,1,5),(48775,1,6),(48725,1,7),(48708,1,8),(48985,1,9),(48663,1,10),(48793,1,11),(48985,1,12),(0x1620a0,1,29),(0x3ab5a9,1,35),(0x118b1d,1,44),(0x34aec,1,47),(0x2819f2,1,52),(23965,2,2),(48172,2,3),(49097,2,4),(49147,2,5),(48900,2,6),(48450,2,7),(48210,2,8),(47506,2,9),(49264,2,10),(48846,2,11),(48826,2,12),(0xa9679,2,52),(23895,3,3),(48947,3,4),(49423,3,5),(48782,3,6),(48372,3,7),(49306,3,8),(47402,3,9),(49106,3,10),(48748,3,11),(47250,3,12),(0x23ff80,3,16),(0x8eee2,3,24),(0x1b21c2,3,34),(0x92ad7,3,50),(24329,4,4),(48504,4,5),(48734,4,6),(48815,4,7),(48888,4,8),(49415,4,9),(48460,4,10),(48762,4,11),(48933,4,12),(24175,5,5),(48655,5,6),(48953,5,7),(48824,5,8),(49352,5,9),(48621,5,10),(48645,5,11),(48945,5,12),(24341,6,6),(48818,6,7),(48801,6,8),(49083,6,9),(48563,6,10),(48743,6,11),(48860,6,12),(24263,7,7),(48902,7,8),(47978,7,9),(49040,7,10),(48758,7,11),(48150,7,12),(23687,8,8),(48524,8,9),(48996,8,10),(48738,8,11),(50456,8,12),(23274,9,9),(49597,9,10),(48969,9,11),(48142,9,12),(0x1cbb4e,9,36),(0x2c2354,9,52),(0xe0bc4,9,54),(24177,10,10),(48648,10,11),(48714,10,12),(24391,11,11),(48956,11,12),(0x495d2d,11,44),(0x3d7ee9,11,50),(23164,12,12),(26171,14,53),(28166,16,17),(99843,16,26),(6090,16,39),(0x329af,16,44),(0x3a2cd,17,47),(0xf6efd,18,49),(50120,24,49),(0x3de85,24,52),(0xd9d72,24,53),(0x32dbe,24,54),(0xc11d3,24,57),(0x2bf33,25,47),(0x5e409,25,55),(0x88e0b,26,47),(0xab967,26,51),(92029,26,52),(0x3e7fb,26,53),(0x87c83,26,54),(0xeaecf,26,57),(0x9aa5c,29,36),(76533,29,47),(0x2d4d3,29,48),(0x46c13,29,49),(0x5aae3,29,51),(0x1ac1b,29,57),(0x380d1,31,49),(0x1dbb4,33,57),(0x224b86,34,36),(2580,34,39),(0xeab89,34,54),(0x2210cb,35,36),(0x35e7f4,35,47),(0x23fd96,36,49),(0x4f172,36,50),(0x7e8cf,36,57),(28078,39,48),(30672,39,54),(0xdda67,44,47),(0x15a9d5,44,51),(0x102db2,44,53),(0x61d3d,44,54),(0x987b9,45,53),(0x91b1a,47,49),(0xa4d51,47,50),(0x92947,48,48),(0x167dd2,48,52),(0x9e005,48,57),(0x717ce,49,49),(24804,49,52),(0x65a5e,49,53),(0xc8088,50,52),(0xfb1b9,50,53),(0x2d646,50,54),(0xb6558,50,57),(0x11ce4e,53,54),(0xf66c2,53,55),(0x1a9033,54,56),(0xb26ba,54,57),(0xeedd7,55,57),(0x1fc5b9,56,57),(0x90ed1,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(41027,![0,0,3,0,-1,-1,-1,0,4,3,-2,0,-4]),(1517,![2,1,-28,2,10,9,5,-3,-40,-31,17,1,37]),(53,![1,-24,-1,40,-24,21,-15,23,-8,-21,13,-21,-29]),(335,![16,-9,9,17,4,-40,9,-16,12,-18,20,2,-1]),(691,![13,-5,17,35,-10,-14,-5,16,-17,40,-12,-4,40])]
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
theorem conclusion : AffineWireTree.Solves t13909 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13909

namespace W113Vega13.C00.N13911
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13911
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13911.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x23501,0x110101000112,[.raw 2 0x35ddfd7 8 0x138020137020304]⟩,⟨2,0x25c3a,0x110101001112,[.raw 2 0x35ddf57 8 0x138020304013702]⟩,⟨2,99598,0x110121001110,[.raw 2 0x35ddf57 14 0x13a0139012c020302010a013702]⟩,⟨2,0x1fb89,0x1100120111100,[.raw 2 0x17df55f 27 0xa3a053705310a2c0a24041a021902180210140b0a031417013902]⟩,⟨2,0x1d825,0x120101010001,[.raw 2 0x37dddfd 14 0x138013701310601320203020106]⟩,⟨2,84427,0x1001010111002,[.raw 2 0x1f7757f 8 0x137020304013802]⟩,⟨2,47440,0x1101210001,[.raw 2 0x3f5ddfd 14 0x139012f012c06013a0223020106]⟩,⟨2,0x1d2b4,0x11012000011,[.raw 2 0x3d77ff5 25 0x139020a3a0a36052e142c0a23041a021904120a0b0a031915]⟩,⟨2,26465,0x111012000011,[.raw 2 0x3577ff5 12 0x1330201370136012c020308]⟩,⟨2,72473,0x1021010101110,[.raw 2 0x1f77757 14 0x132020302010601380137013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13911.length) := [(12660,0,0),(25002,0,1),(25343,0,2),(24864,0,3),(24586,0,4),(25233,0,5),(24760,0,6),(25693,0,7),(24928,0,8),(24842,0,9),(25714,0,10),(24941,0,11),(25008,0,12),(12367,1,1),(25341,1,2),(24378,1,3),(23484,1,4),(25327,1,5),(24519,1,6),(26667,1,7),(25051,1,8),(25140,1,9),(25890,1,10),(0x2efceb,1,11),(0x85f68,1,12),(0x5443c,1,29),(0x1b8c71,1,34),(0x6f1eb9,1,35),(0x19a304,1,46),(0x1504f6,1,52),(0x94186,1,54),(0x1bee01,1,56),(13129,2,2),(24757,2,3),(23887,2,4),(25240,2,5),(24371,2,6),(26228,2,7),(25268,2,8),(25336,2,9),(25325,2,10),(0x47472,2,11),(24927,2,12),(0xc4a0d,2,58),(12280,3,3),(24392,3,4),(25185,3,5),(24937,3,6),(26051,3,7),(25334,3,8),(24915,3,9),(25892,3,10),(24599,3,11),(24624,3,12),(0x324edf,3,34),(0xf8811,3,35),(0x15ad3a,3,49),(0xabec0,3,50),(0x3fe5d2,3,52),(0x38c12d,3,58),(12412,4,4),(25094,4,5),(25217,4,6),(25875,4,7),(25672,4,8),(24368,4,9),(26392,4,10),(24227,4,11),(23760,4,12),(12591,5,5),(25168,5,6),(25244,5,7),(25094,5,8),(25225,5,9),(25193,5,10),(25238,5,11),(25406,5,12),(12799,6,6),(25321,6,7),(25486,6,8),(25273,6,9),(25336,6,10),(24822,6,11),(24909,6,12),(12142,7,7),(24886,7,8),(25860,7,9),(24025,7,10),(26118,7,11),(26387,7,12),(12988,8,8),(25512,8,9),(24662,8,10),(25234,8,11),(24507,8,12),(12938,9,9),(24906,9,10),(25043,9,11),(25429,9,12),(0x2be400,9,58),(12443,10,10),(25748,10,11),(25664,10,12),(12371,11,11),(24891,11,12),(0x1003f4,11,14),(0x1eaa76,11,24),(0x1725a9,11,26),(64239,11,39),(0x45c8f1,11,44),(0x581e5d,11,49),(0x1ea124,11,50),(0x31a022,11,57),(13166,12,12),(0x4fafc,14,53),(54366,17,44),(0x49142,17,47),(0x5cf8a,17,53),(92391,18,49),(58021,24,47),(0xa7200,24,53),(0x93c89,24,54),(0x30c71,25,52),(0x1fe0e,25,53),(0xfc6d8,26,34),(0x24455,29,36),(0x5ee02,29,44),(0x2bcd8,29,54),(0x1ced9,29,56),(0x66fdf,31,34),(0x314fb,31,49),(0x2ef19,31,54),(0x33b310,34,44),(0x8af7b,34,48),(0x2fc25b,34,58),(0x37c391,35,47),(0x2d67f7,35,53),(0x92bde,35,57),(0xb0a62,35,58),(0x3c9bd9,36,49),(0x9515b,36,50),(0x366a7,36,54),(4270,39,49),(22051,39,54),(21133,39,56),(9111,39,58),(33633,44,47),(0xa8589,44,49),(0xb17e3,44,54),(0x7e1e1,44,56),(0x8b5fb,44,58),(0x117192,47,49),(0x8e551,48,54),(0x286fc,48,56),(0x92641,49,56),(0x4024f,49,58),(0x28eca,52,53),(0x46fcd,52,57),(0x39188,53,54),(0x13f1b9,53,57),(0x226db,54,54),(0xd070a,55,57),(0x112074,56,56),(0x1490ae,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1dffb,![1,0,-3,0,1,0,0,0,-4,-2,3,0,4]),(368,![8,-1,-30,1,6,5,1,-5,-40,-22,25,-1,35]),(63,![28,7,34,3,7,-3,-33,-8,-12,-40,22,3,-33]),(1150,![14,33,16,28,40,-1,11,-40,-5,9,-29,25,20]),(983,![11,28,35,-5,-40,6,-20,27,-18,18,-8,8,37])]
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
theorem conclusion : AffineWireTree.Solves t13911 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13911

namespace W113Vega13.C00.N13913
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13913
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13913.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3d0b4,0x110101020001,[.raw 2 0x35ddffd 14 0x1380137013106013b020c020106]⟩,⟨2,0x1c2b8,0x110101001112,[.raw 2 0x35ddf57 8 0x138020304013702]⟩,⟨2,9842,0x110121001110,[.raw 2 0x35ddf57 14 0x13b013601330224020b0a013702]⟩,⟨2,0x1fa7d,0x110101000211,[.raw 2 0x35ddff5 8 0x13802013b020c04]⟩,⟨2,12314,0x110101000112,[.raw 2 0x35ddfd7 8 0x138020137020304]⟩,⟨2,0x22470,0x11012000011,[.raw 2 0x3d77ff5 10 0x13902012c020c020306]⟩,⟨2,16404,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,38395,0x1000102111100,[.raw 2 0x1fdf55f 12 0x1370136012c020308013302]⟩,⟨2,40454,0x1001010111002,[.raw 2 0x1f7757f 8 0x137020304013802]⟩,⟨2,653,0x1001020110001,[.raw 2 0x1f7f5fd 14 0x13702013b013601330224020b0a]⟩,⟨2,13923,0x1101020110001,[.raw 2 0x177f5fd 14 0x137020b04013b01360133022408]⟩,⟨2,0x1f623,0x10110201100,[.raw 2 0x3dd7f5f 18 0x13b01360134022402220a013a020c020b06]⟩,⟨2,13134,0x110110201100,[.raw 2 0x35d7f5f 18 0x13b0136013402240222020b0c013a020c04]⟩,⟨2,56551,0x1001010111200,[.raw 2 0x1f7757f 8 0x13b020c04013802]⟩,⟨2,34301,0x1021010101110,[.raw 2 0x1f77757 14 0x132020302010601380137013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13913.length) := [(8911,0,0),(16931,0,1),(17095,0,2),(17957,0,3),(17814,0,4),(17208,0,5),(17072,0,6),(17041,0,7),(16798,0,8),(16055,0,9),(17954,0,10),(17256,0,11),(16703,0,12),(80511,0,53),(8608,1,1),(17034,1,2),(17352,1,3),(17513,1,4),(17190,1,5),(17356,1,6),(17248,1,7),(17325,1,8),(17098,1,9),(17279,1,10),(17236,1,11),(16854,1,12),(8605,2,2),(17376,2,3),(17501,2,4),(17176,2,5),(17240,2,6),(17182,2,7),(17290,2,8),(16993,2,9),(17451,2,10),(0x28afaa,2,11),(16800,2,12),(0xa5ad1,2,53),(8670,3,3),(17081,3,4),(17354,3,5),(17112,3,6),(17238,3,7),(16862,3,8),(17115,3,9),(17373,3,10),(17246,3,11),(17736,3,12),(0x103a6e,3,44),(0x226f1,3,50),(8382,4,4),(17336,4,5),(17178,4,6),(17319,4,7),(17110,4,8),(17501,4,9),(17124,4,10),(17298,4,11),(18027,4,12),(8607,5,5),(17283,5,6),(17232,5,7),(17220,5,8),(17068,5,9),(17351,5,10),(17264,5,11),(17032,5,12),(8654,6,6),(17306,6,7),(17330,6,8),(17552,6,9),(17019,6,10),(17219,6,11),(17382,6,12),(8642,7,7),(17320,7,8),(17279,7,9),(17233,7,10),(17245,7,11),(17102,7,12),(8779,8,8),(17834,8,9),(16914,8,10),(17230,8,11),(17294,8,12),(8734,9,9),(17061,9,10),(17259,9,11),(16387,9,12),(8689,10,10),(17222,10,11),(17703,10,12),(8606,11,11),(17249,11,12),(0x78c2d,11,14),(0x19d1f,11,15),(0x6adf0,11,17),(14640,11,18),(0x81116,11,21),(50499,11,22),(0x101135,11,28),(0x71eab,11,32),(44068,11,42),(7976,12,12),(90806,13,52),(0x120768,14,36),(0x4925b,15,52),(0x256ed,15,54),(0x86fe1,16,34),(0x6ff87,16,54),(0x2df16,17,47),(8410,19,35),(0x21354,22,52),(0x71aca,24,49),(0x3ff2d,24,54),(90588,28,54),(0x65c8c,29,35),(0xc4ab3,29,36),(73771,29,44),(37039,29,49),(0x1d650,29,52),(84757,29,54),(0x91012,32,54),(0xd99c1d,34,36),(0x581aa,34,45),(0x180a9e,34,49),(0x59a85,34,50),(0x426a7d,34,59),(0x334925,35,36),(0x190da8,35,47),(0x1546e9,35,51),(0x29ebb,35,53),(0x37e19b,36,49),(0x1e900,36,51),(0x2c986d,36,54),(0x1968d4,36,59),(22939,39,59),(0xaade3,44,53),(80865,44,54),(0x5ab93,45,52),(0x6f00e,45,56),(0x255bd,46,47),(0xdaa42,46,52),(35273,46,53),(0xc7d34,47,49),(0x50e14,47,50),(0x759d3,47,53),(0x5d4b5,47,54),(0x31e3b,48,49),(0x1fe7f8,48,52),(0xf1036,48,54),(0x71009,49,49),(0xfa78c,49,52),(0x104b1d,49,56),(0x6cca1,50,52),(0x33ee4,52,52),(0x2164b1,52,53),(0x8b358,52,55),(0x162932,53,54),(0x173d1d,53,55),(0x66a28,53,56),(0x7d5ed,54,56),(0x3a517,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1972,![40,-4,3,20,6,3,-11,-5,-24,-32,20,0,7]),(1194,![5,-35,40,-7,-6,-7,-25,-8,19,9,12,0,-11]),(1121,![22,12,13,-12,-23,7,-5,4,-5,22,-12,0,40])]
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
theorem conclusion : AffineWireTree.Solves t13913 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13913

namespace W113Vega13.C00.N13914
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13914
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13914.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2fbbe1566c6ab27fa8,0x110101001112,[.raw 2 0x35ddf57 8 0x138020304013702]⟩,⟨2,0x1bdb1a0747e392528e,0x11012000011,[.raw 2 0x3d77ff5 10 0x13902012c020c020306]⟩,⟨2,0x28e0ac7738a10c98f8,0x120101010001,[.raw 2 0x37dddfd 14 0x138013701310601320203020106]⟩,⟨2,0x5cc1d10e3e4af43fa,0x111012000011,[.raw 2 0x3577ff5 12 0x1330201370136012c020308]⟩,⟨2,0x2dcef1e738e38a520,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x18a88c4288ee56a38,0x1001010110002,[.raw 2 0x1f775ff 8 0x137020138020304]⟩,⟨2,0x17d930feb2355d1fc8,0x1001010111002,[.raw 2 0x1f7757f 8 0x137020304013802]⟩,⟨2,0x776960c631f82e20,0x1020100111100,[.raw 2 0x1fdf55f 14 0x13701360131022202020a013302]⟩,⟨2,0x477531daef0e97b08,0x110101021000,[.raw 2 0x35ddf7f 21 0x131020a380a370532052c061a0218020d14011411]⟩,⟨2,0x3f21f20f28a786ef0,0x110101021010,[.raw 2 0x35ddf77 10 0x1310201040137020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13914.length) := [(0xf79eaa55229bfc2c0,1,45),(0x11903ff3e130572808,1,52),(0x3f45ed1737d04b2b48,1,56),(0x4cf98843464644d0e20,3,34),(0x3c9e2be09bf4a7df88,3,47),(0x138f997af9446365790,3,50),(0x8a3a3259e9182077c0,11,22),(0x38f5acc983e77b86c0,11,23),(0x84a5dc30bcd989f760,11,24),(0x9208c7842c0fcb8870,11,26),(0xb82da58a32a3fc29c,11,28),(0x134e91a83a0b234a714,11,33),(0x313007c489f1931d2,11,40),(0x1d530393d987905bbe,11,42),(0x10a9c1bef5f0eaf530,13,58),(0x58cd601f1489b088d8,13,59),(0xa313e5ae9b449ccc0,14,29),(0xe059536acdbfdfef0,14,48),(0x2e4a39289e04fe5e30,16,35),(0x4e09b94f96825705c0,16,52),(0x1118a30f2ec498c488,16,53),(0x1c54d24df8e108470,17,17),(0xb66017826e3f7d60,17,34),(0x58f947e0fe11ecb7d0,17,54),(0x69971668dfc0fd68e2,18,49),(0x3b8a953751dfc0c20,24,29),(0x4296597e7e85cf05d0,24,34),(0x48163c24b335caa00,24,39),(0x2ab25113395282740,24,47),(0x34c6617604f2733970,24,52),(0xca852495eff123618,24,56),(0x1d58f4805bfaa50280,24,58),(0x2aa8fe36820f57f2f8,25,53),(0x2723445277751310f0,25,59),(0x122a468f19b673736e,26,49),(0x3602633c2884d3a0e8,26,59),(0xa17591888e67d74b10,29,44),(0x242473b41469fdb6d0,29,45),(0x2ae31c2b4f7a7c5cd0,31,34),(0x184ac910a32e5ce776,31,49),(0x79fff4c3661d4d6d8,33,49),(0xa560dc578f808d5348,34,44),(0x1209feeac2faa11360,34,45),(0x10461e9cf63b8bceee0,34,54),(0x14eda67cefe76841cc0,35,35),(0x2582a668e6678c94ac,35,49),(0xbafd0501d4bd6479d0,35,55),(0x91e784e5775ed21a18,35,59),(0xd081e9ba22cd367022,36,49),(0x19f2f570e307c537cd0,36,50),(0x1daeb3f793a7cd7c,39,39),(0x8eb9ec22a72191f8,39,47),(0x3183e80d1a9b40dc0,39,52),(0x32bd276cf5dd013cc,39,53),(0x40dce443be784870c,39,59),(0x595a819b553093728,44,44),(0x384e3e329e732e4498,44,54),(0xd227115fba241b294,44,56),(0xc5c6312bd91ed79d4,45,48),(0x6f05c347312ee06544,46,49),(0x12cc9f602f725992b1,46,53),(0x435b16cb383a2032ec,46,58),(0x3bdd392e0f472ae7bc,47,54),(0x42ed9c09003f259378,48,48),(0xc0100e7d7a1a26aca5,48,49),(0xd670c386cab5bae3f4,48,54),(0x425ab2d6c2aef28423,49,49),(0x4e19f9c8ddc5981048,49,55),(0x8d5062f93553acef87,49,59),(0x1005de0440fb7acfb8,50,53),(0x67d3e3a89f37fdfff4,50,59),(0xdcd442a3f27136195,51,52),(0x35e35a56b8600beeff,51,57),(0x66888d93ed7e2fccdc,52,55),(0x45d7543ab56a0d0fef,52,57),(0x6bb107115836f4a6f,53,54),(0x2031923ff253b1babb,53,55),(0xcd2fb1816cb36ee5c4,54,56),(0x84cfb9c9f68d842b44,55,55),(0xe26993b77c5602d234,55,58),(0x2e01138707e4ec18f4,55,59),(0x82c0189030ff6ba159,57,57)]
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
theorem conclusion : AffineWireTree.Solves t13914 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13914

namespace W113Vega13.C00.N13915
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13915
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13915.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x76bdde99c1824481f2,0x1001020111000,[.raw 2 0x1f7f57f 21 0x138023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x36213abd559f520142,0x1001010121000,[.raw 2 0x1f7777f 27 0x138021e370f36053205300a2d192c10210c1d021a0610040e3217]⟩,⟨2,0x44042b0f448b828312,0x110101020111,[.raw 2 0x35ddfd5 27 0x1e370f36053205300a2d192c10210c1d021a0610040e3217013802]⟩,⟨2,0x496496b55b1c96c16e,0x1001102111000,[.raw 2 0x1f5f57f 25 0xf380a36053505340a2f052c021f021d021904111415012d02]⟩,⟨2,0x280735b83d14e39f50,0x1001020110001,[.raw 2 0x1f7f5fd 16 0x137020138013601330130012c020b0c]⟩,⟨2,0x1c1d6c05c208d8977a,0x1001010120001,[.raw 2 0x1f777fd 10 0x1370201310202020106]⟩,⟨2,0x770fbd044d2dbcd206,0x110101021000,[.raw 2 0x35ddf7f 25 0x1310214370536053205300f2c041d0a1a0210040e14011e15]⟩,⟨2,0x68254445b91366fc9e,0x101101210001,[.raw 2 0x375ddfd 16 0x133012f012c0601380136012d022208]⟩,⟨2,0x1862ff044da2334820,0x111021000011,[.raw 2 0x357dff5 12 0x1330201380130012c020c08]⟩,⟨2,0x1616801d71b1fa355e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x6393ba3292afd16bc4,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1380130012c020c08013302]⟩,⟨2,0x1b1e2063915d1c0cce,0x1010010201110,[.raw 2 0x1df7f57 16 0x1380136012d0222080133012f012c06]⟩,⟨2,0x1515a9447d2000c7e,0x121101010001,[.raw 2 0x375ddfd 37 0x1e3701a03441320530642f412e462c012a30214e1d1818020e02a21901380136012d022208]⟩,⟨2,0x7552abd731c09efbcc,0x110012000111,[.raw 2 0x35f7fd5 25 0x12d020f380a36053505340a2f052c021f021d021904111415]⟩,⟨2,0x2625aef0ee35287716,0x1020010101110,[.raw 2 0x1ff7757 37 0x1380136012d0222081e3701a03441320530642f412e462c012a30214e1d1818020e02a219]⟩,⟨2,0x112f61b84788ca51a0,0x120101011001,[.raw 2 0x37ddd7d 12 0x131012f012d060132020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13915.length) := [(0x19938f09b69849e36a6,1,55),(0x58d5a86b65b8b0bf70,3,36),(0x48d6bf731437131f580,3,46),(0x9fe93e8f7aca075a1d8,3,55),(0x545e73faddb0662204,11,14),(0x16bf6e34c26d49473c8,11,18),(0x1e4a666f73f1b936e4,11,21),(0x16e23f25b3996ea5cd0,11,22),(0x20f58f04a6f34380b10,11,32),(0x37609bee2a8ed46bc38,11,33),(0x3cb64bbd4a670bf7fa4,11,45),(0x2d72380ed34104a9ec,14,29),(0x1c690fb2623cd53cbd4,16,34),(0x16964be23dfec3aa7f0,16,54),(0x170a08721c21e12163c,16,56),(0x31634fe26b511a1bce,17,55),(0x32562ca22ac7b295e4,18,19),(0xc36d9c81ae09203116,18,55),(0x410f47df50ca3c222c,19,19),(0x18ae617e1dc0055790c,19,35),(0x2891cb4e5f7a886e10,22,54),(0x1c07ea6eafcb988d118,24,34),(0xcece07ed96d0d79430,24,44),(0x852b670956607aead6,24,53),(0xdc26ff8fe568ecbff4,25,47),(0xd4dbb44fba8d40050,26,29),(0x11f4b96bc9a83763504,26,34),(0x109cdc57cc89394842,26,47),(0x149e46216eeca2a7fc2,26,54),(0x2213247f60cdf4d61e,26,56),(0x17aada7aa37f8105dc,29,29),(0x32848d0a47dce6ca694,29,35),(0xfc6089faf3fd7a0db8,29,44),(0x1e5b561b8822df5f1d4,29,54),(0xb8c7672cc474640e4a,29,55),(0x19de9834655f062c954,31,34),(0x13b7c59f145bd43f4ac,31,36),(0x3945cea84fafdfddd4,31,52),(0xa5f9762f539bcbbd92,31,53),(0x28e10cfee04db189068,32,34),(0x30e1675dde54394662,32,53),(0x12150710c6911344774,32,54),(0x2b2749b0889ede556c,33,34),(0x52834ea9c6c0611566,33,49),(0x791bca46313c2f9e6a,34,48),(0x213d83c7b1138b37ef2,35,47),(0x13b979e570005d80fda,35,49),(0x239d6fefb49b79a2b68,35,54),(0x44ec30e93e314b629e8,35,56),(0xc476d1cfa5668fc26,36,39),(0x276fef92c4acf39c5ee,36,56),(0xbd9d657442bbe6a95,39,44),(0x100b0da7eb964e6b6c,39,45),(0xa3f87cff2ac397264,39,50),(0x7d520eab1ac30fe0d,39,52),(0xba051bcca2300f14d,39,54),(0x474c40de02805cd6a1,44,44),(0x4cba3522bbd5ccf08e,44,47),(0x620b6624fd71de84e9,44,49),(0x2564c8ad43a23172454,45,52),(0x2d8eeb9a49b2281c73,46,47),(0xe0a753798a0c3d5ad1,46,54),(0x77de680483f08fdfc3e,47,49),(0x447a4f24a28fbb60ed,47,56),(0xdb80f22a164f3492c3,48,48),(0x2d2fa7de5a360d34e2e,49,49),(0x1302742b711a703b311,49,53),(0xc2c85437ab116cf911,50,53),(0x166aabb9c686aed1d8a,52,52),(0x1754d21a22ba5fb55ec,52,53),(0x89ff05cade778a931e,53,53),(0xa248f04a2cdac90e14,53,54),(0x6a83fd0ec9544d362d,53,56),(0x48dbab6048a9bdc87a,54,54),(0x1723d3f2068e37822b8,54,56),(0x58df6449248a4da6f9a,55,56)]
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
theorem conclusion : AffineWireTree.Solves t13915 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13915

namespace W113Vega13.C00.N13919
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13919
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13919.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2e994a77872f196c,0x110201001110,[.raw 2 0x35fdf57 29 0x138020f390f3605340a320a300f2f052c1424021d06190a18020d2319]⟩,⟨2,0x68f75b17b44c608e,0x120101011000,[.raw 2 0x37ddd7f 34 0x13102643906873732363235079d321930192d012a1d29141d02f21a02c0160dd619]⟩,⟨2,0x510d4b3efcf9ea84,0x1110201000011,[.raw 2 0x15fdff5 19 0x1390205380536053505340221021a06180a0f]⟩,⟨2,0x2db8539c51c351c,0x120100111100,[.raw 2 0x37df55f 10 0x1310222020206012b02]⟩,⟨2,0x6f2f9122a8bba26,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xcf0f94d6473ea4c,0x1210111100,[.raw 2 0x3f7755f 19 0x5380536053505340221021a06180a0f013902]⟩,⟨2,0x472bc8ff83255b26,0x210101001110,[.raw 2 0x3dddf57 8 0x138020136020c04]⟩,⟨2,0x285111782b9217fc,0x1021010110001,[.raw 2 0x1f775fd 23 0xa390a3614320f310530052f0221041a04190f13013802]⟩,⟨2,0x2c02abc06f5edcc,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13919.length) := [(0x1a62f0da431753d20,0,57),(0x2636d414632e0dee,13,44),(0xe31a2a21b105a28,13,52),(0x20fb02690758a08,14,14),(0x4d0f855a101724d2,14,52),(0x20faef1481966374,14,53),(0x449b3d747cf17256,14,54),(0x28ffdeb13e873cea,14,57),(0x1e163ff8e618f45e,16,48),(0x5ddba5ef227f07b0,16,56),(0x29f12a5edda93890,17,29),(0xdbb57011b728e6da,17,54),(0x24c9f860e2176ba8,18,48),(0x2301fcca6467d4a0,18,49),(0x10fd012376032fb9c,18,50),(0x4c067392a682ce28,18,54),(0x124dc635db3fc8764,18,57),(0x1d16c707a447c9ac,21,57),(0x1358e1dfb8d2ba1e,22,50),(0x877d088c09c696b4,22,54),(0x1b08bb451b0b3d78,23,24),(0x459cf146b3da6e8e,23,49),(0x15cdec5adc1b4fa4,24,24),(0x13841cdcf8d6fec,24,25),(0x2b9835df1d26086c,24,26),(0x1662178c1d104ef4a,24,44),(0x7f494eced5d20a30,24,47),(0xaf3c4d61799a3bd4,24,49),(0x20a5e9a7aa62cea9a,24,52),(0xdfb8f5fcb421728,25,25),(0x34c9d20cf8bda8a4,25,29),(0x21d66147ec497978,25,44),(0x704ae2e906b70ab0,25,53),(0x933fc95882dc4494,25,54),(0xa74eb74359a2e640,25,57),(0x7cfbb6d2ac0f5538,26,50),(0x14b6c3b9f19b2c0bc,26,54),(0xf2b4a34ae6c83f8a,26,57),(0xd2f26637eca81ed4,29,35),(0x5177b424149560f4,29,44),(0x7a9f654ea5f7f12a,29,49),(0xbd4bda715548bfc0,29,52),(0x33594c5fd1beb6d0,29,56),(0x60da9a7c6f8007ac,31,36),(0x5dcc256b72b93930,31,50),(0xf7c3bf7c85cad776,31,54),(0x126eda2bd4fde9044,32,54),(0x35434e3b26fb17b0,33,49),(0x5ae1cd0de9928adc,33,54),(0xb7591984ca7cc9ae,33,56),(0x4c732d6f3544043a,33,57),(0x10322b62373408c92,34,47),(0x1860fb5decc05549,39,50),(0x98c7cb52bcd42b1,39,53),(0x10bd5adc248a5f79,39,54),(0x208b2b89cf93e830,44,45),(0x29844152ebccb51e,44,48),(0x7e330c40f86eaf18,44,49),(0x1aeadf485893dad45,44,53),(0x566fc79faf3f10ba,44,56),(0xf8ead53f2e55700e,45,52),(0x9ba74b49fc8d50c5,45,53),(0x4410a5deb0eb3028,45,56),(0x1a5ba5e45cc055777,45,57),(0x59d77be72ee78921,46,47),(0x18e187b861d227d8,46,53),(0x387268127e86cb6e,47,47),(0x1a6e5a4fafd4c4c50,47,48),(0xa1c7d76287a078de,47,49),(0x98249efdf95b98f4,48,49),(0x2057353e77f24c2ac,48,50),(0x192673b0ed1b92312,48,52),(0x22ee1bef82eaa4a40,48,56),(0xe11108f7f7c94452,49,49),(0xedf6e238108082ab,49,53),(0x217d01285f4d3025e,49,54),(0x11544a4017bd404d3,50,53),(0x1cfe1dc2fda219c8a,52,53),(0x2860f70ea574cc657,52,54),(0xab1e55aa5a8af7f4,52,57),(0x95dc5a1fc2e6f56,55,57),(0x62ec9812f20e0177,56,56),(0xe2bb9b7f6fe53665,57,57)]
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
theorem conclusion : AffineWireTree.Solves t13919 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13919

namespace W113Vega13.C00.N13922
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13922
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13922.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2b64dbd,0x110101000211,[.raw 2 0x35ddff5 8 0x137020139020c04]⟩,⟨2,0x1139e0e8,0x110101020001,[.raw 2 0x35ddffd 10 0x13a020139020c020106]⟩,⟨2,0x5ea4cf5,0x10101000112,[.raw 2 0x3dddfd7 10 0x13b020136020c020306]⟩,⟨2,0x2ac38cc,0x110102001110,[.raw 2 0x35dff57 27 0x13802053b053a0f390f34052f052c0a240a2308190217320c1e17]⟩,⟨2,0x73c547b,0x110101001210,[.raw 2 0x35ddf77 12 0x13802013b01390136040c08]⟩,⟨2,0x3aa88e7,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390224020c06013302]⟩,⟨2,0x21400bb,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xa1bbccd,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x10ea026,0x1101010111002,[.raw 2 0x177757f 10 0x136020c020306013b02]⟩,⟨2,0x20f1072,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x4dfca18,0x1021010101110,[.raw 2 0x1f77757 10 0x1320203020106013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13922.length) := [(25659,0,0),(52177,0,1),(50955,0,2),(50288,0,3),(52968,0,4),(50284,0,5),(52133,0,6),(50673,0,7),(50889,0,8),(50906,0,9),(51131,0,10),(51115,0,11),(51111,0,12),(24225,1,1),(52226,1,2),(52885,1,3),(50939,1,4),(51713,1,5),(49610,1,6),(49952,1,7),(51792,1,8),(51723,1,9),(53076,1,10),(51148,1,11),(51027,1,12),(25161,2,2),(51849,2,3),(50601,2,4),(51759,2,5),(51650,2,6),(52202,2,7),(51627,2,8),(51704,2,9),(50732,2,10),(50605,2,11),(50776,2,12),(24158,3,3),(53258,3,4),(50180,3,5),(53097,3,6),(51493,3,7),(50518,3,8),(50595,3,9),(50299,3,10),(51660,3,11),(0x63f5a36d,3,12),(0xaebd4759,3,54),(25665,4,4),(51436,4,5),(50297,4,6),(50355,4,7),(51125,4,8),(51090,4,9),(52473,4,10),(51513,4,11),(51403,4,12),(0x18216f4e,4,36),(25513,5,5),(52068,5,6),(52035,5,7),(51726,5,8),(51776,5,9),(50327,5,10),(51571,5,11),(51612,5,12),(24990,6,6),(50876,6,7),(51789,6,8),(51693,6,9),(52400,6,10),(51624,6,11),(51512,6,12),(25816,7,7),(51879,7,8),(51854,7,9),(51576,7,10),(50976,7,11),(50995,7,12),(25459,8,8),(50946,8,9),(51157,8,10),(51336,8,11),(51429,8,12),(25483,9,9),(51210,9,10),(51338,9,11),(51426,9,12),(25150,10,10),(51457,10,11),(51488,10,12),(0x27587d78,10,36),(25901,11,11),(51796,11,12),(0x4a1955f1,11,25),(25897,12,12),(0x36dd442d,12,16),(0x6910001f,12,25),(0x1b98bed,12,39),(0x97fb478f,12,48),(0x6b7394df,12,51),(0xc561b9c,12,54),(0x159bb9a1,13,52),(0x5dfc9f1,14,56),(0x611931c,15,56),(0x476f166,18,49),(0xef60ec,23,53),(0x11aabe60,24,53),(0x20d3245b,25,53),(0x5b83784,25,54),(0x3dbcff45,26,36),(0xc5ea33f,29,36),(0x11396f89,29,44),(0x1bd31c6,31,53),(0x3a322e47,32,56),(0x2067b098,33,36),(0x86084137,34,34),(0x61ec2b8b,34,35),(0x9c7f4c3f,34,36),(0xaad0183f,34,44),(0xc68ac3d,34,50),(0x102be839b,34,52),(0xa202ac5e,35,47),(0x4b8530f6,35,52),(0x83fadeb,35,54),(0x57a326be,35,56),(0x28f21bc1,36,47),(0x1cd1e9eb,36,48),(0x185c7bcc6,36,49),(0x1150ae8d0,36,50),(0x10376437,36,57),(0x4e6b28ce,36,59),(0x19750715,43,52),(0xb20c65d,43,53),(0x3798b417,43,54),(0x19e703dc,44,47),(0x69b0564,44,49),(0x4a89b0c,44,56),(0x41c56091,45,52),(0x32db9d22,45,53),(0x325667c5,45,54),(0x22e9974e,45,56),(0x23f4ca0,45,59),(0x4f5a6b1e,46,52),(0x56e4493,46,53),(0x2576e891,46,54),(0xbae298a,46,56),(0x5c8aff35,47,49),(0x2a05377c,47,50),(0x1caefdd9,48,52),(0x4d80b03e,49,52),(0x2dd2c785,49,53),(0x15e2da88,50,52),(0x10d496b2,50,56),(0x5ae3d2f,51,59),(0x193714d2,52,53),(0x3f981332,52,59),(0x1810b11b,53,57),(0x23393264,53,59),(0x562ab2c0,54,57),(0xce300ee,54,59),(0x3c686a7,56,58),(0x156c3b04,56,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x12fd45,![40,12,-6,22,17,-3,-9,-14,-30,-29,24,1,0]),(0x1aacb,![20,-40,37,25,-26,3,-38,0,17,14,15,5,0]),(0x3f137,![19,40,-26,27,-18,4,-1,22,0,0,-14,2,2]),(55433,![37,23,-12,-5,40,-15,0,-32,-36,-36,24,2,2]),(0x1d2e0c1,![2,2,4,-2,-3,1,-3,2,-1,-1,1,0,0]),(0xa1dce,![22,37,14,-38,35,-16,12,-8,-40,-40,7,7,7]),(0x2b8a0,![33,-16,-11,36,-5,21,-23,-23,-22,-22,40,-4,-3]),(0x34f8c,![17,5,38,-8,-14,-10,-23,18,1,1,0,-40,-39])]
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
theorem conclusion : AffineWireTree.Solves t13922 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13922

namespace W113Vega13.C00.N13923
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13923
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13923.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x259fd,0x110101000211,[.raw 2 0x35ddff5 8 0x137020139020c04]⟩,⟨2,0x3d48d,0x110101020001,[.raw 2 0x35ddffd 10 0x13a020139020c020106]⟩,⟨2,22776,0x1001010111200,[.raw 2 0x1f7757f 8 0x139020c04013702]⟩,⟨2,0x1b405,0x110201001110,[.raw 2 0x35fdf57 23 0x138020a3605320a2f052b1e24021d02190418020e1413]⟩,⟨2,0x1e91d,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,46473,0x100120111100,[.raw 2 0x37df55f 10 0x13b0130012c06012b02]⟩,⟨2,0x28d73,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1da9f,0x1021010101110,[.raw 2 0x1f77757 31 0x463b1e39018738413564321e2e052b0127341a32161a14180d02a219013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13923.length) := [(3417,0,0),(6128,0,1),(6889,0,2),(6948,0,3),(6392,0,4),(6671,0,5),(6093,0,6),(6907,0,7),(6634,0,8),(6669,0,9),(6847,0,10),(6408,0,11),(6615,0,12),(3834,1,1),(6059,1,2),(6114,1,3),(7388,1,4),(6489,1,5),(7683,1,6),(6121,1,7),(6500,1,8),(6651,1,9),(5953,1,10),(7282,1,11),(6813,1,12),(0x7de44,1,52),(3514,2,2),(6883,2,3),(6085,2,4),(6648,2,5),(6048,2,6),(7012,2,7),(6595,2,8),(6630,2,9),(7114,2,10),(6319,2,11),(6535,2,12),(3468,3,3),(6314,3,4),(6729,3,5),(6083,3,6),(6779,3,7),(6812,3,8),(6555,3,9),(6933,3,10),(6180,3,11),(6480,3,12),(3692,4,4),(6595,4,5),(7367,4,6),(6083,4,7),(6688,4,8),(6609,4,9),(5965,4,10),(6936,4,11),(6723,4,12),(3351,5,5),(6519,5,6),(6618,5,7),(6758,5,8),(6612,5,9),(6668,5,10),(6515,5,11),(6594,5,12),(3848,6,6),(6124,6,7),(6483,6,8),(6651,6,9),(5956,6,10),(7253,6,11),(6809,6,12),(0x6c245,6,53),(3504,7,7),(6556,7,8),(6627,7,9),(7122,7,10),(6413,7,11),(6556,7,12),(3421,8,8),(6626,8,9),(6549,8,10),(6410,8,11),(6582,8,12),(3314,9,9),(6652,9,10),(6645,9,11),(6613,9,12),(3617,10,10),(6327,10,11),(6560,10,12),(3515,11,11),(6747,11,12),(3318,12,12),(0x27332,12,16),(0x6a909,12,25),(0x18545d,12,26),(0x16107e,12,31),(2678,12,39),(0x182413,12,43),(0x6ba33,12,59),(78169,14,53),(38941,15,56),(0x35a9b,16,59),(12098,18,34),(9192,18,49),(0x6c27f,19,59),(66793,20,59),(54941,21,53),(0x210e8,23,53),(0x44495,24,53),(0xcee80,24,59),(49765,25,53),(0x5512c,25,55),(0x79f1c,26,36),(0x47fd9,26,56),(0x47ec5,26,59),(14690,27,53),(0x5e8e0,29,36),(0x36ce6,29,44),(0x50eac,32,56),(0x63a7d,33,36),(0x17721d,34,35),(0x82513,34,36),(0x2146fd,34,44),(0x28568c,34,47),(0x1a7ce5,34,52),(0x19979a,34,56),(0x221842,35,47),(0x13d385,35,52),(0xafc18,35,55),(0x5adea,35,56),(0x8742c,35,58),(0x1037a6,36,47),(0xf85d9,36,48),(0x4d7e31,36,49),(0x3ccfcb,36,50),(0x3b04e,36,56),(11121,38,53),(21121,39,53),(3628,39,59),(3765,42,59),(0xd90ee,43,52),(0x53161,43,53),(0x13ddb6,43,54),(0x114acc,44,47),(0x257e2,44,49),(0x6940c,44,56),(0x545c3,45,53),(0x1e22b2,45,54),(0x15ae84,45,55),(0x774f7,46,47),(0x14c9dd,46,52),(0x94636,46,54),(0x24a2b,46,56),(6726,47,49),(0x128339,47,52),(0x4afa5,47,59),(0x5bb04,48,52),(0x8f79a,49,52),(0x98d1d,49,54),(0x3c86e,49,55),(0x9eb39,49,56),(0x58ba0,49,58),(0x355c2,50,59),(41360,52,53),(91395,52,58),(62820,53,57),(0x1c1f84,54,57),(0x9aace,55,59),(0x2005c,56,57),(0x98667,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x186bc,![3,1,-3,3,2,0,0,-1,-4,-4,3,0,0]),(715,![17,-40,24,20,-31,4,-40,22,3,0,28,-22,-6]),(1771,![4,-14,-17,28,31,19,-15,-27,40,-6,-26,-31,-9])]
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
theorem conclusion : AffineWireTree.Solves t13923 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13923

namespace W113Vega13.C00.N13924
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13924
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13924.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x13d1197a4c8d2e10d84,0x1001010102110,[.raw 2 0x1f777d7 10 0x13a020131012f012d06]⟩,⟨2,0x1ee78fdbeb363c2efdd4,0x1010111200,[.raw 2 0x3f7757f 8 0x139020137020c04]⟩,⟨2,0x113ac21b98fe12824e2c,0x1001210111000,[.raw 2 0x1f7757f 27 0x4b3a2d3605354131232f0a2e282b01295024021d1e186e17013702]⟩,⟨2,0x29986a8a8ec69a255324,0x110101000211,[.raw 2 0x35ddff5 8 0x137020139020c04]⟩,⟨2,0x27d6f1270701fa827b6c,0x110101012000,[.raw 2 0x35dddff 10 0x13102013a012f012d06]⟩,⟨2,0xc1c0139600bf38d9208,0x210101011000,[.raw 2 0x3dddd7f 12 0x13102013a01370136020c08]⟩,⟨2,0x2768d518f285e074dc0,0x1001010102111,[.raw 2 0x1f777d5 10 0x13a012f012d06013102]⟩,⟨2,0x168ec149dce32982b408,0x1002010101110,[.raw 2 0x1ff7757 27 0x13a02053737341932282f0f2e192c0a240e21181d0818040d5f17]⟩,⟨2,0x1df6290d2bef6062cab4,0x112101010001,[.raw 2 0x35dddfd 27 0x53737341932282f0f2e192c0a240e21181d0818040d5f17013a02]⟩,⟨2,0x3dc3d1e9d933638e994,0x110121010001,[.raw 2 0x35dddfd 27 0x19361e340a323730052f2d2e282c1e24021d0a19080d3c17013a02]⟩,⟨2,0x2dbd75d20aaf21222054,0x1001102111000,[.raw 2 0x1f5f57f 14 0x13a0131012f012c012b0a012d02]⟩,⟨2,0x162b7788d81cc6840f28,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xd6afe23cdc05370ede4,0x120111100,[.raw 2 0x3fdf55f 10 0x139022404012b020b04]⟩,⟨2,0x19374e05cc401d19a58,0x100120111100,[.raw 2 0x37df55f 10 0x1390224020b06012b02]⟩,⟨2,0xbd6a392a7c16048cd28,0x110010201110,[.raw 2 0x35f7f57 16 0x13a0131012d022208012f012c012b06]⟩,⟨2,0x8b28a3fedf4c1a0ffec,0x110012000111,[.raw 2 0x35f7fd5 14 0x12d02013a0131012f012c012b0a]⟩,⟨2,0x3d6d3d895ae00d5d898,0x1001012100111,[.raw 2 0x1f777d5 14 0x13a012f012d012c012b0a013102]⟩,⟨2,0x294634bc38817e48af4,0x21010100111,[.raw 2 0x3f777d5 27 0xa390f370f360f350f320530052d041d021b061a08162817012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13924.length) := [(0x335447ee9df87fbdca08,11,33),(0x1118dc7832abfa87d6b8,12,18),(0x7a2225ec08b53acdf3c,12,40),(0xb1361f971e645993690,12,41),(0x84faae2a595a5655b4c,13,46),(0x35e52dfc258ea9e4445c,13,52),(0x9593a50c8a38bc64c08a,13,58),(0xf6e7673a56a9f71926c,15,47),(0x38623c39ec15f77bc9b0,15,58),(0x16f9729bb759d5155734,16,55),(0xbee65f71d4b3c82fd4c,17,44),(0x1b4f40f27080c1b01120,17,53),(0x2cc8c2c02145b9dcd8e8,18,34),(0xd3555d46b633f6eb93c8,18,35),(0x700a38f27b0ca412c970,18,46),(0x149014771ae554032b48,18,50),(0x3fb0da7db4db696deec,18,55),(0xcc135aa3bbac719a08,19,25),(0x109962da5905eb08f15c,19,44),(0x1c6bb311d2f06a2f894,20,49),(0x1d8e4f360ee2e04b7550,21,53),(0x8f3f5d00c551776b5390,22,34),(0xed89a13db9ceac307f10,22,36),(0x2977067a3aa3647f96b8,22,46),(0x236bf0721405fc8248a0,22,52),(0x25e1cafbef85d29a48c,22,54),(0x257b889572b9961b0f7c,23,53),(0x833102bcfb1395031548,24,44),(0x2365c586d6032312c574,24,53),(0x8cc2b19e9ccb06a7c48,24,54),(0x31f28d3e04378063a50a,24,58),(0x25d470dc1a804617e018,25,29),(0x2a09a79286efae4b720,25,47),(0x5e9a05c394530eba7e28,26,46),(0xb265c42ba93a7b8e2d28,26,54),(0x1259150b8756b2ec392b6,26,58),(0x370d0820b154a2345480,27,53),(0x41461aea5d056bbbcd80,27,54),(0x16fcd44973b6cc8ffd2c,28,54),(0x8844fe4dd763e43c2c7c,29,44),(0x225280bb9d2315dac380,29,46),(0x19a6a4256cb07f25f438,29,52),(0x41b179d74ac151fc7d84,29,54),(0x5ec5ca6e34134e3a26fc,30,49),(0x75d653669664cf2d2410,31,36),(0x88886cf093d00409b268,32,34),(0x30901895d91feb55d90,32,36),(0x13d1a74aea1d371b0cb8,32,53),(0x3267b3a54a53b03c4970,33,36),(0x94fbab35dcd0008b974,33,46),(0x34cc01b5408fe5ffe0c,33,54),(0x13522ba3980d73538b4c,33,56),(0x813eb79a02d9537e4758,35,47),(0x1c83f42682990f1407b80,35,55),(0x15ebf58c0712555decf4,36,38),(0xf2cf3fc0e4c4fdae380,36,40),(0x8052b3c2167c4f95708,38,49),(0xb3240677ce9442ef8da,38,54),(0x294fa34e24cecc2c662,39,44),(0x18da639926422d5b800,39,49),(0x6d7ec926546b100d11e,39,50),(0x5c5573c3dcddd3e76cc,40,47),(0x94d17bdb7ff84e57b46,41,52),(0x4245bf13f6657309fbe,42,49),(0xd309e3a0d9cf36cb147,44,58),(0x5f363dd1a6d3069ae4ec,45,52),(0x1d4ff15904ec385f04818,45,55),(0x12747743d73ee85d369a,45,56),(0x4141dd84e4f9b13a68f6,48,52),(0xef5ee06486226cf38416,50,52),(0x1b3ddf3d1bb57a64c669f,50,58),(0x3758004bbcafba037f80,52,52),(0x159620f47c2249c1c2,53,53),(0xad2b0ea63c48e1ca8a2,53,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t13924 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13924

namespace W113Vega13.C00.N13927
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13927
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13927.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x6b16f1c5896c80ea66ba,0x110101001112,[.raw 2 0x35ddf57 8 0x137020304013802]⟩,⟨2,0x6fae469ac973aad64e40,0x120101010001,[.raw 2 0x37dddfd 29 0xa3a1439193805351931052c0a240221061d0219281501320203020106]⟩,⟨2,0x3cac6d193ade95b6200,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x52408a664bab50e6346e,0x1120010001111,[.raw 2 0x17f7f55 29 0x13a02053914350a340f320f31052f0420081d061a0419061802111e19]⟩,⟨2,0x456a94a201c1a9cd8ef2,0x1001010111002,[.raw 2 0x1f7757f 8 0x138020304013702]⟩,⟨2,0x3db0ec481d664130ce16,0x111021000001,[.raw 2 0x357dffd 23 0x134020a3a05350531052c0a24021a0219061814010f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13927.length) := [(0x22233468478a7ec9c4f8,1,14),(0x691abd7e94627f0e6f74,1,29),(0x4c8aa85f091312273d2e6,1,57),(0x574ceb8af431d6572dc8,3,16),(0x38c192923285b8f9130e,3,39),(0x36ddf1d3b2ccaef9cdc2e,3,50),(0x105d216a748bbf03eec4e,3,54),(0x91b29188a20bdb94d6c,9,39),(0x50a6119ba05d846fa0d8,11,22),(0x2ee9619464f8fea6971ec,11,26),(0x64a247197a31891d16a8,13,53),(0x4d53ff541197d1040028,14,19),(0xee0f5008617d93d1e0c,14,36),(0x1665f18ee6e56a82d286,14,48),(0x78fc09f4c762bdf91874,14,55),(0x1bd9b2b6e12658c7bb7c,14,58),(0x3cbaeb63fa59fb62bd58,15,49),(0x3780c1aaea7075a2716,15,53),(0xa450ad10defb8e6fadd0,16,35),(0x2c93859a7641736a99fa,16,57),(0x42325f676b3db716095e,17,44),(0x5ca1726e65878ecea6da,17,54),(0x845d6ce5992ca42d5bb0,18,35),(0x114d77f64b83930aec3cc,18,49),(0x43592a36e1e06c4b0240,18,56),(0xd8f138da2fe38b8478e,18,58),(0x59f5796ca2bdb750ae4,19,35),(0x59c996797e12510c4724,19,43),(0x62386da5d22ecc8b5d0,19,49),(0x218a4159aac6f2df1e2,19,52),(0x14a572f275e90e16eeb4,22,53),(0x2216eb918c6d937ac1bc,23,49),(0x15720739ea4e56ac20c0,24,24),(0x12cf854b213cfdafcc88,24,29),(0x8557b6c2665eabf87f4,24,39),(0x6680768078b3ba5d5934,24,48),(0xa23268ddbf7564b13488,24,55),(0x344aa4128b481ddb524c,25,43),(0x1d6b2d088573d1f8e354,25,47),(0x7a6a4b8f0d90fc55c6e8,25,52),(0x725448aa03c9b6be9168,25,53),(0xd8c9618cc42b9303ec6a,25,56),(0xad21862c0e51c4f7abd4,25,58),(0x4988898403fdb9145d30,26,36),(0xb51a0b23a6e018b2c8,26,39),(0x3e1079b08e49d9f5ea9a,26,53),(0x2bb00e2ad3d886c79f14,29,29),(0x1641306e959f42954ba5c,29,44),(0xb8e00fdca04b7acaf1ac,29,45),(0x11079e0276535b2f02f0,29,48),(0x7ea5e3e9de6905f4c2ea,30,53),(0x12b466a0b73977eec1dfc,31,49),(0xbd0aef84a43c32b8127c,31,50),(0x73c5ee516e0c79087b32,33,49),(0x76d14298601d20a68f4,35,36),(0x56a15d1e918b411a1b8a,35,46),(0x2b9b809b0b3ed695dd3a4,35,54),(0x15180480cf1c910d2c38a,35,56),(0x58cf0983a051a4fcd62,38,53),(0xbf17460f52f2d998b4,39,39),(0x3669fe2e46972d1a9b9,39,48),(0x43e4e5240c64b12563,39,50),(0x1c2ed6756c79a4bc7b56,39,57),(0x140976d406ce628f30,41,49),(0x1021a2444f718808be7,41,53),(0xb6cfc26349bddfc4890,43,54),(0x2b2f84d8338c16715add,44,49),(0xb99d5be1d2a4c06bfc7,44,50),(0x99c0ef9ef6878127f9f5,44,57),(0x5d2fb36571210ec9c68d,45,57),(0x97ec5a3cbd3a208bf7c6,46,58),(0x13fc5951ce1c85935fb81,47,49),(0x374dae303b23705bcc4b,47,52),(0x3ea840d6f96a5022873a,47,54),(0x2f38dc87a858a22994a5,48,50),(0xbe5682fd76987017f0d8,49,54),(0x17250ea1b69f2afe40b1c,49,57),(0x51a3489eb8fe772476e1,50,53),(0x3e0a0d4f45260e284821,50,57),(0x162c72751350fbb75d15b,52,52),(0x5d5ede5472d5ad440f81,52,56),(0x1135a31f10750d81d02b,52,58),(0xe53cf1047ca21115d595,53,54),(0x8bf4896c5e11ad2cdaa1,54,57),(0x1b085c2145feb74ef1569,57,58),(0x1099c8b0423ff5a5df42c,58,58)]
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
theorem conclusion : AffineWireTree.Solves t13927 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13927

namespace W113Vega13.C00.N13928
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13928
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13928.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xcfac661,0x110101001112,[.raw 2 0x35ddf57 8 0x137020304013802]⟩,⟨2,0x298d8f1,0x110101000112,[.raw 2 0x35ddfd7 8 0x137020138020304]⟩,⟨2,0xc0d627f,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13a020c020306012d02]⟩,⟨2,0x1967094,0x1110012001111,[.raw 2 0x15f7f55 10 0x12d020c020306013a02]⟩,⟨2,0x12c9d10d,0x120101010001,[.raw 2 0x37dddfd 14 0x138013701310601320203020106]⟩,⟨2,0xfb1ea1,0x1110210001111,[.raw 2 0x15f7f55 10 0x130020c020b06013a02]⟩,⟨2,0x20c109,0x120100111100,[.raw 2 0x37df55f 10 0x1310222020206012b02]⟩,⟨2,0x335ae87,0x1001010111002,[.raw 2 0x1f7757f 8 0x138020304013702]⟩,⟨2,0x276f98d,0x110210001111,[.raw 2 0x35f7f55 10 0x130020b04013a020c04]⟩,⟨2,0x4d0fed0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13928.length) := [(0x2d1a1,0,0),(0x59edd,0,1),(0x599a3,0,2),(0x5a21a,0,3),(0x5a578,0,4),(0x59ef3,0,5),(0x59b3c,0,6),(0x59927,0,7),(0x59a44,0,8),(0x59b1c,0,9),(0x59c61,0,10),(0x5a1b9,0,11),(0x59ea4,0,12),(0x2ce82,1,1),(0x597f1,1,2),(0x5a10c,1,3),(0x5a26c,1,4),(0x59bdb,1,5),(0x59d9c,1,6),(0x59db2,1,7),(0x59cf0,1,8),(0x59c92,1,9),(0x59f22,1,10),(0x8d52da03,1,11),(0x599f4,1,12),(0x108ccf7f,1,14),(0x3114b652,1,29),(0x252a7ab70,1,36),(0x1b673fe9,1,44),(0x341d09c0,1,53),(0x9a90ba5c,1,57),(0x2ceee,2,2),(0x59f0e,2,3),(0x59951,2,4),(0x59db8,2,5),(0x59d94,2,6),(0x5a053,2,7),(0x59f21,2,8),(0x5a014,2,9),(0x5a01b,2,10),(0x59b70,2,11),(0x59ae5,2,12),(0x2cdd8,3,3),(0x59c56,3,4),(0x5a302,3,5),(0x59b6b,3,6),(0x59c79,3,7),(0x59a4b,3,8),(0x59a93,3,9),(0x59be3,3,10),(0x59de6,3,11),(0x59fc3,3,12),(0x9191a016,3,16),(0x29788a24,3,34),(0x30ac9790,3,50),(0x2d238,4,4),(0x5a2e1,4,5),(0x59aea,4,6),(0x59bc1,4,7),(0x59954,4,8),(0x59ac0,4,9),(0x597e3,4,10),(0x5a05b,4,11),(0x5a554,4,12),(0x2cfe1,5,5),(0x59e02,5,6),(0x59649,5,7),(0x59e7c,5,8),(0x595f2,5,9),(0x59ca6,5,10),(0x5a00d,5,11),(0x5a0c1,5,12),(0x2cf25,6,6),(0x5a11a,6,7),(0x59e65,6,8),(0x5a0c6,6,9),(0x59d5e,6,10),(0x59a3d,6,11),(0x59d79,6,12),(0x2cffd,7,7),(0x5a1e8,7,8),(0x5a10c,7,9),(0x5a0dc,7,10),(0x59e63,7,11),(0x59a90,7,12),(0x2cff2,8,8),(0x5a0ad,8,9),(0x59c6b,8,10),(0x59a5f,8,11),(0x5a080,8,12),(0x2d13d,9,9),(0x5a12a,9,10),(0x5a2d0,9,11),(0x597fd,9,12),(0x2d082,10,10),(0x59990,10,11),(0x59816,10,12),(0x2d094,11,11),(0x5a44f,11,12),(0x3fcef0f8,11,14),(0x67cbf8ce,11,24),(0x86b5835f,11,26),(0x375d1772,11,36),(0x16d9e257,11,44),(0x421d14fb,11,45),(0x5900f92d,11,50),(0x44c7ab2d,11,53),(0x355c8578,11,55),(0x9f76612,11,56),(0x2d20a,12,12),(0x18e6a2f,14,16),(0x7b835f4,14,29),(0x1094f238,14,53),(0x6ff9872,14,54),(0xd2d29,16,17),(0x46c25e,16,39),(0x820649e,16,52),(0xc1a5ba6,16,57),(0x70353c,16,58),(0x4e1ad5d,18,50),(0x234207de,19,49),(0xf2af24,19,50),(0xc5b431a,19,54),(0x24da085a,24,53),(0x4ab31d9,24,57),(0xce1651d,25,54),(0x1a0bc482,26,49),(0x2fa2dc51,29,35),(0x20e8d738,29,44),(0x190504f4,29,45),(0x1496ecbf,31,49),(0x250ced7b,34,44),(0x801a836,34,45),(0x3c8447a8,35,36),(0x57d2f7ae,35,47),(0x1dfd8baf,35,53),(0x4a82487,35,54),(0x30268575,36,44),(0xc42cb232,36,49),(0x98d3473c,36,50),(0x3a23100,39,49),(0xb84123,39,50),(0xe85dc2,39,53),(0x836f57e,44,53),(0x6ec12e1,44,54),(0x1b7e7c27,46,54),(0x48744325,47,49),(0x5635396,47,50),(0x41d6bd0,48,49),(0x101992b0,49,53),(0x3c84f9b4,49,54),(0x3c36aa74,49,55),(0x4bae92b1,49,57),(0x31e13452,49,58),(0x26ac84e8,50,51),(0x13019505,53,54),(0xbb57f0b,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x420cc,![19,0,0,10,30,1,-15,-12,0,8,-22,40,27]),(0x27886,![35,10,-30,-19,36,-4,-1,14,-13,-40,-9,0,8]),(0x25187c,![12,4,40,-13,-13,-30,-7,24,10,-25,12,0,-36]),(73621,![10,-40,-8,-10,-4,8,-4,8,-15,11,-1,5,-18]),(0x300485,![14,-3,-40,-8,4,2,6,14,-19,-3,6,-15,3]),(0x31d80,![12,23,10,-40,-5,-35,25,13,6,-15,9,18,-5]),(0x8c85c,![15,-8,2,0,-9,6,-19,14,-24,16,5,40,-20]),(36433,![30,-2,-32,26,35,40,-16,-28,-28,-30,-18,-3,21]),(0x1bbf1,![6,-5,17,16,-19,16,-22,-8,-13,-5,18,-6,-40]),(0xa2922,![35,31,-40,-16,18,-31,6,18,-31,17,17,9,-35]),(0x26fdb4,![20,38,15,-40,-37,39,-20,25,-29,26,-21,-35,30]),(0x153939,![23,-3,-31,7,40,-7,1,1,-15,0,-19,-2,30]),(0x122b69,![23,16,-8,-39,-16,-40,24,26,-16,4,20,8,0]),(0x80959,![22,-21,-17,-7,1,23,-19,16,-21,-13,0,13,-40])]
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
theorem conclusion : AffineWireTree.Solves t13928 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13928

namespace W113Vega13.C00.N13930
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13930
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13930.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x83d646b0f048ce0e4da,0x110201000111,[.raw 2 0x35fdfd5 28 0x1370201c83932387d344b317d2f0129042702ac240a1d6418039015]⟩,⟨2,0x3899bc9287c42fe701b4,0x110101000112,[.raw 2 0x35ddfd7 8 0x137020138020304]⟩,⟨2,0x84aa902edc6bca9db2e,0x110101000121,[.raw 2 0x35ddfdd 6 0x13702013902]⟩,⟨2,0x67fe36459107c4e7963e,0x110101020001,[.raw 2 0x35ddffd 12 0x13801370131060139020204]⟩,⟨2,0x37666eac2e5357e38a54,0x1001120111000,[.raw 2 0x1f5f57f 28 0x1c83932387d344b317d2f0129042702ac240a1d6418039015012d02]⟩,⟨2,0x1f5b6fb58727fd499cae,0x110101001112,[.raw 2 0x35ddf57 8 0x137020304013802]⟩,⟨2,0x2621fc2d17f63abad454,0x1001010111002,[.raw 2 0x1f7757f 8 0x138020304013702]⟩,⟨2,0x1964bb912cdba3283286,0x120101010001,[.raw 2 0x37dddfd 14 0x138013701310601320203020106]⟩,⟨2,0x3734e6a96f7f196e6dd6,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x4988b9127e3685e0b5d4,0x1120010001111,[.raw 2 0x17f7f55 31 0x13a022835193423321e310f2f0a2c062102200c1d0a1a06190a180411371b]⟩,⟨2,0x140b6abb466a850b3ad8,0x1001010120101,[.raw 2 0x1f777dd 10 0x1380202040131020104]⟩,⟨2,0xae0dbebb08a28d21b9c,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0xefe57267e8af95c1876,0x110121000001,[.raw 2 0x35ddffd 10 0x1340224040139020204]⟩,⟨2,0x387d8bfa11a29709338,0x1021010101110,[.raw 2 0x1f77757 14 0x132020302010601380137013106]⟩,⟨2,0xef417264217546f5e5c,0x21101110000,[.raw 2 0x3f5d5ff 31 0x2835193423321e310f2f0a2c062102200c1d0a1a06190a180411371b013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13930.length) := [(0xea02153f25dfddc72a30,11,26),(0xf90f9047bbaa697daf40,11,33),(0x4cfb8f1d39c4bd30f4c,12,25),(0x50632ca2ebdab5c97288,13,47),(0xd178c5d9462bbfb2084,14,18),(0x28d2bd99fd36744b7640,14,19),(0xe4442660318af3e1d3ae,14,58),(0x33909b5ec5faea63074,15,53),(0x15fde11a14db48c42e52,16,48),(0x1ce97e2690713525986,16,55),(0x67755a6615bdd246ea0,17,39),(0x77625e39af7a7f411e4e,17,44),(0x368a9203dbbe21f870e8,17,54),(0x123d674f02b3fa199100,18,25),(0xd90b9c0d7b2cdad3064c,18,35),(0x1f51965d40bac32ef2ac,18,46),(0x1322ae53f74289c55481a,18,49),(0x5ac62bd31d9c9c9c42,18,50),(0x1492e2fdd31f17648854,18,52),(0x851829026f91ccab3560,18,56),(0xba395abba300502a6630,18,57),(0x8ebcd5ad3a3218a5ea9e,18,58),(0x252495eaec444a74a61c,19,26),(0x2cf1f16ac4200c0f89f6,20,44),(0x17d51431affd1a7c4a44,21,58),(0xc38493f9a0cbfc7c15c,22,44),(0x266cccb457fbfb3f2038,22,49),(0x524280ddfe2099e412bc,22,53),(0x1231b81a1149afa283b5e,22,54),(0x3360a8d36cb2bf78a68c,24,24),(0x216eac602019265b0ecc,24,29),(0x98ecc57ecc0c9ea0638,24,39),(0x667a95f03d4af6d2c7c,24,49),(0x3944d84446db846e85b6,24,54),(0x1aaf6088bf0b23f18d8,24,57),(0x2716939e2ca9d499741e,25,43),(0x5422945f970843c9f5f2,25,52),(0x372d942bc8d40185446e,25,56),(0x9b39a5076c5bd3339a06,25,57),(0x475ed55914e4e04f369e,26,53),(0x15cc28571afe4b0cab6,27,39),(0x3804bd98f455f54e7078,27,53),(0x373a7308d5df4b7a1b2c,28,49),(0x372053a925ce47a64b88,28,53),(0x48e487c352f5df4a639c,29,29),(0x1cb58dd78bb4621b7fbbc,29,44),(0x3343d1f3c2a1ecdeff0c,29,50),(0x5e591e31d071d9287224,29,52),(0x105aa7885f71613e34a2,29,55),(0x770301e60bfca73bb570,31,49),(0xcf2901697593a8678328,31,50),(0x6417e8e50f4609ff6420,31,53),(0x92d8dbcf559a8c68c584,32,34),(0x5e864b80a7e91586d9d4,32,49),(0x1804bf681ab4a148f65c,32,53),(0x3ca336bbb209e49ca85c,32,54),(0xc02a35ac52c93f78f14,33,44),(0x10ea0f4c4b5f827e43f6,33,53),(0xb81723de2ce991090a9,38,53),(0x28611dd4725085ddc02,39,44),(0x14523c62aad3144cb435,39,55),(0x6635ed8998cdf85afe8,40,49),(0x9ab9ec84ea75cdfb022,40,52),(0xaced0fe9f2d81a2ced0,40,53),(0x7c7171982fd72c66255,41,52),(0xc281a6378e9aa81d6f1,41,53),(0x153a012fcf94973c795,42,49),(0xe71aab65575e62bc4280,43,43),(0x1266405f7111af2f935ac,43,58),(0x9aba2412aaee889e2c8c,44,47),(0xea41e08c38dd3d976408,46,47),(0x17468b13a51eaee94b4a8,46,48),(0x85cc5d3196d00a6f0bba,46,58),(0xe94624df98d4a90d98be,48,49),(0x7232b2b753568d04e82c,52,52),(0x8571ca91d90d4b6b78dc,52,54),(0x2134344950fbf39383ad,58,58)]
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
theorem conclusion : AffineWireTree.Solves t13930 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13930

namespace W113Vega13.C00.N13931
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13931
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13931.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x3aa68f59f628c5ea7ce92,0x110101020001,[.raw 2 0x35ddffd 12 0x13801370131060139020204]⟩,⟨2,0xca3aacbd9769eb94a4ac,0x110101000112,[.raw 2 0x35ddfd7 8 0x137020138020304]⟩,⟨2,0xa3ddc598fa960244af78,0x110101001112,[.raw 2 0x35ddf57 8 0x137020304013802]⟩,⟨2,0x11f9b56f4c4c161ffef66,0x1001120111000,[.raw 2 0x1f5f57f 28 0x1c83932387d344b317d2f0129042702ac240a1d6418039015012d02]⟩,⟨2,0x55630218d9188c494b3c,0x1001010120001,[.raw 2 0x1f777fd 10 0x1380201310202020106]⟩,⟨2,0x812a8efca199630903b4,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013a020c020306]⟩,⟨2,0xe66a3b9afa9811d812ac,0x1001010110002,[.raw 2 0x1f775ff 8 0x138020137020304]⟩,⟨2,0x156c145f15a903dd4f830,0x1001010111002,[.raw 2 0x1f7757f 8 0x138020304013702]⟩,⟨2,0x2861ce80dfcd0b3d12c60,0x120101010001,[.raw 2 0x37dddfd 14 0x138013701310601320203020106]⟩,⟨2,0x12d97db61feb05a714344,0x1102111000,[.raw 2 0x3f5f57f 10 0x13a020304012d020c04]⟩,⟨2,0x1dad12f8774e042c7ebf8,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13a020c020306012d02]⟩,⟨2,0xe20d10c671061a15cf90,0x110210001111,[.raw 2 0x35f7f55 10 0x130020b04013a020c04]⟩,⟨2,0x377cef1935968fd57ae0,0x1110012001111,[.raw 2 0x15f7f55 10 0x12d020c020306013a02]⟩,⟨2,0xb2174f0267729e7d76aa,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x760bb80dd546593c0dce,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13a02012d020c020306]⟩,⟨2,0x6d01afaac535c674c342,0x1101210000,[.raw 2 0x3f5ddff 12 0x13a0201300223020c020b08]⟩,⟨2,0x22671ddce8b3b704c868,0x1010010201111,[.raw 2 0x1df7f55 12 0x1300223020c06013a020b04]⟩,⟨2,0x10392498561e81fa3e94,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201310222020206]⟩,⟨2,0x4c5532f97fc1a4d42220,0x110101201110,[.raw 2 0x35ddf57 25 0x5370a35052c0127142314220821021f021114032315013802]⟩,⟨2,0xe53049037ecf7e38521c,0x101101210000,[.raw 2 0x375ddff 12 0x13a020b0401300223020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13931.length) := [(0x11eaa972389d4ad0c55a4,11,26),(0xa38079cc580a53462d788,11,32),(0x3c211a2aa23226159d38,11,38),(0x3557fc415200f9475b8ac,13,55),(0x3e72e37e261bcb748e464,14,14),(0x12a9e37c5029fac8e93a4,14,29),(0x2e529e9be34dbe8806aa8,15,36),(0x269118575d0679ecd554,16,16),(0x628305f97e263eed0c00,16,24),(0x18101dffefc8f3ad49b78,16,31),(0xddc6949cc162590c6a,16,39),(0x14e5c0ffdbea6736be2e8,16,48),(0x2d88777883806144a3fa8,16,50),(0x6ceac66d6355b277dac32,17,44),(0x2813c63e5a4538b162e5c,18,46),(0x8b6aad7223a213d79aa8,18,49),(0x4f740f65cced07d297eb0,18,50),(0xcc54e5fe7b600edb1c7c,18,56),(0x9283822c8365a2938880e,18,57),(0xb2d886564f43879e594e,19,44),(0x684857a998e0c468fc4ce,19,57),(0xe9a81a9b828a00f06c70,21,54),(0x217b8901a1b9550715750,22,54),(0x1baf4c2c70b83b4b711b8,24,44),(0x32ddf9752633789c4559a,24,53),(0x1437a15c4897289c712f8,25,57),(0x2e9f4846168cf13c09470,26,36),(0x4f98701f6bd8f4665c50a,26,54),(0x9847b939145b45329beb0,29,35),(0x981493aac344f7ac499e8,29,44),(0x32ea48af9cca93516d54,29,45),(0x29d58fd2bc1db5736d934,29,46),(0x3aaa4933377b80e67b46e,29,49),(0xba00754d32e2bc0c16926,29,55),(0x622c80af46568151eaf1e,29,56),(0x119cbdba6299c0f7cf064,30,36),(0x18f5566ea700041919338,31,36),(0x4bdf15f57665ef621ef82,31,49),(0x17332ecfe9c00db25a7b4,31,57),(0xc134f416bffeb4ba2420,32,34),(0x1913bf1d050af23a03030,32,36),(0x1a0bb978a4ba60887708e,33,46),(0x17ebee854a124b1c6fd0c,33,49),(0x1d97519037db5bd7fdb6,33,54),(0x69e7459d5e893aec6f16,34,42),(0x3e54de2a64a3ccf29b926e,35,47),(0x6a43fc423420c7d985132,35,52),(0x5e96f8230682551f6375,38,53),(0x54ff71188a92a8ad7593,39,44),(0x35dc6ef1bcb88fa78b8c,39,50),(0x5d84e15413be05223d0c,39,57),(0xc8d9cf309f09effb1284,40,49),(0xac533e2a04dbdd32e17,40,56),(0x5db660d81c2844736b7d,42,49),(0x16161e5f537cfaeb25016,43,56),(0x91903206c2843fd04da6,44,47),(0x858c05d37a6d0001776e,44,58),(0x358b9b8102c9371b154fe,45,52),(0x323a8b977699bfe530deb,45,54),(0x2a66724f09a44d45344d,46,46),(0x17187bca8531b98fbb9b4c,46,47),(0x24be5cebf372337874567,46,55),(0x286cc1d1b0a15d204882b,47,50),(0x13314615f21f9bc4edb36,47,56),(0x3355f767a8262995ed93e,48,53),(0x2abc35432bf28c7c68bba,50,52),(0x4299e52ffee3f95aea808,50,53),(0x3eab2131bc45811c7ebc7,52,52),(0xaba4d5ed7cd8fa2a122cb,52,53),(0xc3c4d9b88b5cde30dfd2e,52,56),(0x60f4e1a4b750a14c49e45,53,53),(0x9a6063eded06a43fc43f,54,54)]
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
theorem conclusion : AffineWireTree.Solves t13931 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13931

namespace W113Vega13.C00.N13935
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13935
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13935.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1273dcb36911d04988,0x1001020111000,[.raw 2 0x1f7f57f 24 0x13702193819303c2d192c02291424141f0e1b0a18019113]⟩,⟨2,0x2de3d67c76d306630c,0x1001010112000,[.raw 2 0x1f775ff 6 0x13702013902]⟩,⟨2,0x561dab5ca190be5da8,0x110101002111,[.raw 2 0x35ddfd5 6 0x13902013702]⟩,⟨2,0x1c55a4272afa62566c,0x110101020111,[.raw 2 0x35ddfd5 23 0x5380a32052d0a2c14240821061d041a020d1e13013702]⟩,⟨2,0x51dc1ce900c6772e14,0x120101011000,[.raw 2 0x37ddd7f 31 0x1310264383236323501af321930192d022a03290a21141d461a3c1602de19]⟩,⟨2,0x52038703c572a891e0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x41a7b572fd9d09b714,0x1001120111000,[.raw 2 0x1f5f57f 21 0x7d3a01af37012a042932240a1d641802930f012d02]⟩,⟨2,0x3ede9648ce328b134,0x1011010200111,[.raw 2 0x1d77fd5 35 0x64383236323501af321930192d022a03290a21141d461a3c1602de19013a0137012c06]⟩,⟨2,0x122d1e7adfcb557be4,0x100120111100,[.raw 2 0x37df55f 12 0x1370130012c020b08012b02]⟩,⟨2,0xf7861eca9aecbf2a0,0x111021000011,[.raw 2 0x357dff5 12 0x13302013802370130012c08]⟩,⟨2,0x1a287519187053a9d0,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13802370130012c08013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13935.length) := [(0xd10f5bd811c013f150,1,33),(0x3190c0644717ea34230,1,46),(0xd73c8df98aa68c5e48,11,22),(0x1739d0d04142a7501a0,11,24),(0x125efd1d73689324518,11,26),(0x19864102b02a51e6a0,13,47),(0x583f7efd4446de03ac,13,55),(0x1afae0605c70768a36,13,56),(0x17f8ad1c3dc5a96898,13,58),(0xe0308228a48215f2a8,14,14),(0x45860b198f4d910ac4,14,53),(0x12fd96588468689de3c,14,54),(0x25176cf910e529f20,16,17),(0x10d41a1e5f849491d8,16,24),(0x796c21a75b7d5129d0,16,44),(0xba9888dbe6f8b9d74,16,47),(0x2b13c35698a214c880,16,50),(0x18e601b7f351e23140,17,29),(0x97701c391b1e5cc790,17,34),(0x39bfa988c2ba520884,17,44),(0xb5ab8d8467a1f0114,18,53),(0x11ffa58d816492a408,19,35),(0x12cef22323b9ae9b78,19,56),(0x47e215a405f510aee4,21,53),(0x321f67c5e674467984,22,53),(0x4a8c781d2e4eef540,22,54),(0xe09b711d6bb14d4e0,24,24),(0x12ff82c259039abc90,25,53),(0x70028ac4dfe3702e54,25,56),(0x61f73c6f2500580f14,25,58),(0x1f23e5d4c11f0b9428,26,29),(0xaa12fc5370c58ef100,26,34),(0xa51e2e76b2bfa0b90c,26,53),(0x8838223e9bd8772078,26,56),(0x3c7c1c508581a3b368,27,53),(0x2067b84414c78d38e80,29,44),(0x5060d3f773e6b0675c,29,47),(0x18605ca5508094fa98,29,53),(0xc3128b7ca87a1816d0,29,55),(0x14b8e8ce75f706ffbc0,31,34),(0x53eb75a63f81656000,32,34),(0x11dccc590e833737a0,32,56),(0x256faf45296346a030,32,58),(0x20e354ea83db0894048,33,34),(0x31a449b0307166ed1c,33,44),(0x219d166c7fe8ab23b4,33,49),(0x5e1983e6a7808906c0,33,56),(0xf64106270e46dfd374,33,58),(0x16d75519f8c4c087ac,34,39),(0x1e2ad33021dc84ee90c,34,45),(0x2e98a41c34155c1a220,35,35),(0xf912b9eca750f111e8,35,54),(0x1732dc3f21b371f3f42,35,56),(0x105b84810e95d563fc,36,39),(0x11aa54c26878453becc,36,46),(0x271d5416957a03a9418,36,47),(0xed7172e63f952d741c,36,49),(0x54b111f41b17eee6cd0,36,50),(0x1f252f50c3c1762aa48,36,52),(0x36245491a2e93e766,39,50),(0x1a006e3da6d5b7f12,40,58),(0x7de09173fd0b76d10,41,55),(0x17d34013f88e16f630,41,58),(0x225f9f37998965be6,42,52),(0xbb00109222d71d4fe,42,53),(0x13064f3358de93ee104,44,44),(0x4313cbffff1600fd6,44,57),(0x48378c2ec518e4ceaa2,45,58),(0xdd64695140b57858f0,46,47),(0x39760309064b09ad64,47,53),(0x178409b1bf44f34535a,47,54),(0x12a105423333fd693ca,47,55),(0x35e84d4edc154846f2,48,55),(0x18c86032238bf51a118,49,49),(0xa8617fd2487f6a49fa,50,54),(0x17116c906bc05878f60,52,53),(0x6bd6d472da498775be,52,54),(0x2cd567301379c1e452e,54,55),(0x17cbb30621c610db1e8,54,58),(0x1749e995fd8a53f3875,55,56),(0x30be9ad54d00b7ea8d5,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t13935 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13935

namespace W113Vega13.C00.N13938
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13938
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13938.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xfad54060773d82172a464,0x1001010112000,[.raw 2 0x1f775ff 6 0x13702013902]⟩,⟨2,0x148b9a6f6779768a4948cc,0x1001010121000,[.raw 2 0x1f7777f 37 0x1370206873a048d3801af3601af3501af3001af2d01af2c032a1129058a21018c1d0dbd17]⟩,⟨2,0x3c15f82caaa55f61e672,0x110101020011,[.raw 2 0x35ddff5 10 0x13b0224040137020204]⟩,⟨2,0xaee93add110413142e7c,0x110101021001,[.raw 2 0x35ddf7d 10 0x131020004013a020104]⟩,⟨2,0x780b07b0e7dc1b6ea6ea6,0x110101002111,[.raw 2 0x35ddfd5 6 0x13902013702]⟩,⟨2,0xba6914bf9d1c432f2bc42,0x110101020111,[.raw 2 0x35ddfd5 37 0x6873a048d3801af3601af3501af3001af2d01af2c032a1129058a21018c1d0dbd17013702]⟩,⟨2,0x16dfd38d4be60c915ab2d6,0x1001102111000,[.raw 2 0x1f5f57f 14 0x13c0137012f012c012b0a012d02]⟩,⟨2,0x5c2b69562193096a4cd8c,0x1001120111000,[.raw 2 0x1f5f57f 30 0x3c237193419307d2f0429062702de24281f3c1d6e180a1304bf17012d02]⟩,⟨2,0x1c247928772baebfaf66f8,0x120101011000,[.raw 2 0x37ddd7f 30 0x1310201af3a6438323632351930192d022a03290a21141d01821602de17]⟩,⟨2,0x498918330bc21e7bcaa8e,0x110101021000,[.raw 2 0x35ddf7f 32 0x1310201e13a7d38323632353230322d192c012a04291e1d01aa1a0a1303c219]⟩,⟨2,0x36a78292fd1bd4e61d4d8,0x110102001110,[.raw 2 0x35dff57 12 0x13c020137012c012b020008]⟩,⟨2,0x1fea016dcc3953e8ae258,0x110101001210,[.raw 2 0x35ddf77 8 0x13c02013a020004]⟩,⟨2,0x13e56b1c2fbe3172ad824,0x1001101210001,[.raw 2 0x1f5ddfd 16 0x12f012c012b06013c0137012d022208]⟩,⟨2,0x800547d8c52e6bbaf960e,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201390137012c06]⟩,⟨2,0x89b5c5f6a640fb4a39d3a,0x110010201110,[.raw 2 0x35f7f57 16 0x13c0137012d022208012f012c012b06]⟩,⟨2,0x8ab63fb8e7ed8958a88bc,0x1020110101100,[.raw 2 0x1fd775f 12 0x13901370132022408013b02]⟩,⟨2,0x59edc6d2acd39707f7402,0x1012011000011,[.raw 2 0x1df5ff5 12 0x12b02023c013a0136012f08]⟩,⟨2,0x3714305bcc3a8397979b8,0x110012000111,[.raw 2 0x35f7fd5 14 0x12d02013c0137012f012c012b0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13938.length) := [(0x78229f6d200353b4279570,11,26),(0x277948460fbb7194524f2c,12,18),(0x3b18a1de81a47e42f9cf0,12,40),(0x189db3c97a8c4628dbae08,14,14),(0x1ccdde73846cbcf48fa758,14,54),(0x3b28e34ed095e79c7da958,15,47),(0x5291beae5b96e95af24aa4,15,60),(0x3a6982763de48fcc56b98,16,16),(0x51a7268a2f3d4a8a5a4250,16,35),(0x8afeeb62e2927eb69ec50,16,52),(0x2744c72d2a289cc14b3dde,16,55),(0x24f556066ca882c16be14c,16,60),(0x331ea6dd72181c5b3c37b4,17,34),(0x3091ce14223f83877d7ec,17,44),(0x17c6f8c4e593acccaccb44,17,53),(0x17ca3371ac8d3d7faf61a8,17,58),(0x7e4d7b6e82b0f2e68a620,18,34),(0x1b898346b2471a7a0d8c,18,36),(0x12e9e89d30b1d07d07b9be,18,46),(0x1a9c9e48c3466fbba6adce,18,47),(0x7d4d55dc83db87000955e,18,55),(0x27a469b152aa1e559fda0,19,19),(0x132d0c0da3c34ead96a430,19,35),(0x1714fb7e24576524ca2268,21,53),(0x51aaeda9fe2e6cdb1a7fbc,22,34),(0x49790bbe6063eb50bbbc8c,22,36),(0x132c122579e9cedf946dde,22,55),(0x1a53868879504be44750ec,22,56),(0x110b077544dca25e509b72,23,53),(0x331ef1697e8a9bc52625c,24,44),(0x202b60c7212ba00bc94972,25,47),(0xa9a09260d32daca211ad4,26,34),(0x1d2f5c6c4e19eb6c3de8,26,47),(0x197dc99e27a4dc20dc9d5e,26,54),(0x1dc9105e2df2f62e4a7eba,26,56),(0xef1379d28e2286529f73a,27,53),(0xe014fda2248b490fbf3c2,28,56),(0x4e1bc4e7ccd5a87f453360,29,35),(0x3d252b0a0acadf7d5a27aa,29,44),(0x665dd2e1b29beb6eaf962,29,54),(0xf4048434403eae619723a,29,59),(0x98cc75ef3b730ed5043654,31,34),(0x85c108e7bca408f2c333c,31,36),(0x132e962faf722823f7e10c,31,52),(0x15370de6da01767444bb76,31,53),(0x70860231930032259b75c,32,36),(0x54c2d5a644d8f0973120c,32,47),(0xd30cba9e2d1b4b54b932c,32,60),(0x2c00e667e1206619ca670e,33,49),(0x9a95b4d0cf47650ec37ae,33,54),(0x3594c44404b9e3dcf32fc2,33,56),(0x452535bb8d5e79b5de6932,33,60),(0x13527e3ce51a47c785b00,34,39),(0x1c2250b550e66b1bfe3b4,34,40),(0x157c8482a181da2fdd0d4,35,39),(0xa0c4da9a184bd917db09a0,35,47),(0xaef992845bc353405a9e8,36,40),(0x626137ec9e1f446195d30,38,54),(0x53cc5de52617fa34378f9,39,56),(0x8ac14ebf8a2ac656c57ca,39,58),(0x93bb6c101451ba5536aa0,40,55),(0x26d9b9ad7c80a78f5fd7e,41,52),(0x69719e29197ee769814d8,41,60),(0x2dca2736b916d540b9aed,42,52),(0x20bfcfe0e1b3e315618cc,42,53),(0x59938e521812bd6d2703,42,60),(0x30ebbb091077a0bb51c349,44,44),(0x3da85960fc5b54f41e79cc,44,47),(0x2a4acb2a31f65c1eade05f,45,60),(0x444b52f2c6d88bd411475,46,46),(0x33dbb8d89390a64722fb7f,48,52),(0x2e3c8fcf3bcc5e287f1360,52,52),(0x288603c80d112fe1184b1b,52,53),(0x25a7a4a137f4e36a25480a,59,59)]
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
theorem conclusion : AffineWireTree.Solves t13938 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13938

namespace W113Vega13.C00.N13940
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13940
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13940.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3c83e,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13d02012d02]⟩,⟨2,81643,0x110101020011,[.raw 2 0x35ddff5 12 0x13b022404013a0139013706]⟩,⟨2,91561,0x110101002111,[.raw 2 0x35ddfd5 6 0x13902013702]⟩,⟨2,13651,0x110101020111,[.raw 2 0x35ddfd5 37 0x6873a048d3801af3601af3501af3001af2d01af2c032a1129058a21018c1d0dbd17013702]⟩,⟨2,38865,0x110101021001,[.raw 2 0x35ddf7d 12 0x13c0139013106013a020104]⟩,⟨2,9352,0x120101011001,[.raw 2 0x37ddd7d 12 0x13c01390131060132020104]⟩,⟨2,96298,0x110101001112,[.raw 2 0x35ddf57 6 0x13902013c02]⟩,⟨2,36348,0x110101021000,[.raw 2 0x35ddf7f 32 0x1310201e13a7d38323632353230322d192c012a04291e1d01aa1a0a1303c219]⟩,⟨2,0x1a63b,0x1001010120111,[.raw 2 0x1f777d5 32 0x1e13a7d38323632353230322d192c012a04291e1d01aa1a0a1303c219013102]⟩,⟨2,0x1ceeb,0x1020110101100,[.raw 2 0x1fd775f 12 0x13901370132022408013b02]⟩,⟨2,67446,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201390137012c06]⟩,⟨2,90368,0x112011000011,[.raw 2 0x35f5ff5 6 0x13302013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13940.length) := [(272,0,0),(3239,0,1),(4356,0,2),(3921,0,3),(2011,0,4),(3125,0,5),(1650,0,6),(3128,0,7),(2686,0,8),(772,0,9),(1598,0,10),(1948,0,11),(2760,0,12),(1306,1,1),(1835,1,2),(2928,1,3),(2218,1,4),(2192,1,5),(2229,1,6),(2827,1,7),(2021,1,8),(1195,1,9),(2809,1,10),(1995,1,11),(2619,1,12),(11,2,2),(527,2,3),(3065,2,4),(2187,2,5),(2576,2,6),(968,2,7),(1958,2,8),(4694,2,9),(2644,2,10),(0xfd4ec,2,11),(2650,2,12),(578,3,3),(1924,3,4),(2495,3,5),(3138,3,6),(2649,3,7),(707,3,8),(2831,3,9),(2729,3,10),(2039,3,11),(3863,3,12),(0x21e9e5,3,34),(0x2b26c0,3,56),(720,4,4),(2474,4,5),(2743,4,6),(2673,4,7),(2385,4,8),(2315,4,9),(2287,4,10),(2871,4,11),(2795,4,12),(485,5,5),(2632,5,6),(2056,5,7),(2640,5,8),(2077,5,9),(3244,5,10),(2977,5,11),(1329,5,12),(878,6,6),(2635,6,7),(2607,6,8),(1712,6,9),(2097,6,10),(1899,6,11),(1964,6,12),(1131,7,7),(1488,7,8),(2392,7,9),(2792,7,10),(2158,7,11),(2650,7,12),(1140,8,8),(4250,8,9),(2018,8,10),(2357,8,11),(2740,8,12),(808,9,9),(1918,9,10),(3000,9,11),(606,9,12),(845,10,10),(1874,10,11),(2906,10,12),(844,11,11),(2374,11,12),(0x11a9c8,11,33),(0xb646d,11,35),(0x118071,11,43),(0x65c38,11,44),(0x7aada,11,49),(0x2258c0,11,52),(0x10f959,11,56),(0x2db747,11,58),(0xff55a,11,61),(485,12,12),(0x6ffb1,12,45),(0xcf816,12,52),(0xe3750,16,35),(13745,16,44),(88177,17,34),(50556,18,34),(0x51c03,19,34),(57653,23,53),(95695,24,53),(0x1a0a4,27,53),(0x2076c,29,34),(0x1cb9a,29,53),(0x159355,31,34),(89461,31,56),(0x6c5c2,33,53),(31772,34,39),(0x44d39,34,48),(0x27d156,35,36),(15430,35,39),(0x12ae0b,35,47),(0xbbcfe,35,52),(29063,35,55),(19153,36,39),(0xaf7ae,36,49),(0xf0978,36,50),(0xf8dd6,36,57),(0x12eda8,36,61),(30828,39,49),(0x38a66,43,53),(0x2ef60,44,47),(0xf48d9,44,53),(0x58f52,44,55),(0x171a04,45,56),(30951,46,52),(0x1a1f3,46,54),(0x28bf26,47,49),(0x14787c,47,58),(2649,47,59),(56766,48,49),(0x2c412,48,53),(0xb7dc3,49,49),(0x70820,49,53),(0x41a84,49,54),(0xac5cd,49,57),(8880,49,61),(0x773dc,50,53),(0xec85c,50,55),(52170,51,56),(0x12ad36,52,53),(0x42c32,52,54),(0x7ea6b,53,56),(0x4ae0c,53,58),(0x8edc8,54,55),(0x59515,55,56),(0x1be24,55,58),(0x6ec29,55,59),(0x929e5,55,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(190,![26,-16,-20,-40,6,-1,4,-4,-8,18,2,-8,1]),(1851,![16,-5,-19,6,-20,-9,-3,40,-12,-24,20,-6,-3]),(1945,![37,16,-40,-13,16,-3,9,-13,-17,19,-3,1,-3]),(290,![10,-33,-13,17,25,-9,-20,-12,29,-8,6,-6,-40]),(397,![20,37,-19,25,-19,-3,10,28,-32,-40,16,-4,37]),(412,![34,-10,-38,-29,-10,4,22,-17,-20,40,8,7,17]),(426,![17,25,30,-15,-7,27,-19,-20,17,6,-23,-22,40]),(583,![30,17,-38,-6,-11,-9,11,2,-20,4,21,-1,40]),(209,![0,5,28,4,-36,13,7,27,3,-40,-5,14,25]),(2443,![14,-4,2,8,-4,-40,16,2,3,-16,27,27,-30])]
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
theorem conclusion : AffineWireTree.Solves t13940 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13940

namespace W113Vega13.C00.N13941
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13941
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13941.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x117ba0b0f8cadb71c1a60,0x110101020011,[.raw 2 0x35ddff5 12 0x13b022404013a0139013706]⟩,⟨2,0x3c79fd2db62e5d305c2c,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013d02]⟩,⟨2,0x3e9478f5436d3231c54,0x110101001211,[.raw 2 0x35ddf75 6 0x13902013a02]⟩,⟨2,0x64365f84db531f98f60,0x110121001011,[.raw 2 0x35ddf75 30 0x643d643719354b30192e0127441f1c1d081902132612121001dc19013a02]⟩,⟨2,0x5bd7f4c1c4cd75c04940,0x110101001112,[.raw 2 0x35ddf57 6 0x13902013c02]⟩,⟨2,0x4745516c68a4ebcf04f4,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201390137012c06]⟩,⟨2,0x44e2a393a91d804fad3c,0x120101011001,[.raw 2 0x37ddd7d 12 0x13c01390131060132020104]⟩,⟨2,0xc9432ba84707192f48bc,0x110021000011,[.raw 2 0x35fdff5 22 0x13d02012a01290128012701261421141a461801af11]⟩,⟨2,0x16f3f6579e79b4dd6fa4,0x1001020111000,[.raw 2 0x1f7f57f 24 0x13702193a19381930232d192c022914241e1f0e1b019113]⟩,⟨2,0x1e3ca5c00c5a59bb4ed8,0x1011012001011,[.raw 2 0x1d77f75 10 0x1390137012b06012c02]⟩,⟨2,0x7eda987b96adea104870,0x1021100111100,[.raw 2 0x1f5f55f 21 0x53a14320a310f2f06210214021114011411013d02]⟩,⟨2,0x497a5272d3f9c81d2bb4,0x1001010120111,[.raw 2 0x1f777d5 33 0x323d02f73a01e1384b364b354b30192d4b2c032a07293c1d02b61a068719013102]⟩,⟨2,0xeadbf47b8ed7ad81ccc,0x120011000011,[.raw 2 0x37f5ff5 21 0x13d02053a14320a310f2f06210214021114011411]⟩,⟨2,0x2f451aaaf0fe726e8270,0x1020110101100,[.raw 2 0x1fd775f 12 0x13901370132022408013b02]⟩,⟨2,0x4801c3f6d2cb1db4d284,0x1021010100111,[.raw 2 0x1f777d5 40 0x2de3c0def3a05bc3802de3501af30048d2d242a1d2905bc2201962102981d0ac6161ebc19013102]⟩,⟨2,0x2775ef741d377e6b13b4,0x120101011000,[.raw 2 0x37ddd7f 40 0x1310202de3c0def3a05bc3802de3501af30048d2d242a1d2905bc2201962102981d0ac6161ebc19]⟩,⟨2,0xa09a39584e687e3dd44,0x110101021000,[.raw 2 0x35ddf7f 33 0x13102323d02f73a01e1384b364b354b30192d4b2c032a07293c1d02b61a068719]⟩,⟨2,0x1070c1b9e44f0d90a5e4,0x111021000011,[.raw 2 0x357dff5 12 0x13302013a01390137022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13941.length) := [(0x11580741cd41b71b6b128,13,47),(0x1161243484ced8857dca4,13,61),(0x539d92c859648de4f690,14,14),(0x6ba06c381ca3831650f0,14,19),(0x758c87eeeb475d08d4c,14,39),(0x38e939583d0a4309b39b0,14,61),(0xa9be306ebb211608f1c,15,47),(0x530fd9f29746ac55bc8,16,16),(0x4fff42d18b90edf176e0,16,22),(0x12413b92d4ca681696b38,16,57),(0x146ff649bd7162370118,17,17),(0x1145f49ba5a2a53c777c0,17,34),(0x4e71cc59850d35238ae0,17,44),(0xbd3e1048aea4d0902784,17,56),(0xdc61ec0038153c4b87a0,18,35),(0xbb7dc46a7ad273acf3a4,18,50),(0x821359cbfaece03a91ec,18,59),(0xaea3a6961d7004dd698,19,22),(0x1263672e073df9110dc0,19,35),(0xefa1be169722f9d5f1dc,19,55),(0x17412d6547fe878b96a20,19,59),(0x53a44050f48d935ea42c,21,56),(0x750e4028495782e0218,21,61),(0x7d71f28e69f5c4213ee8,22,56),(0x225508eae13dffe5d6960,22,61),(0x57c3764a7f1b3ed2b838,23,34),(0x5ce27e2a103abf67b680,24,24),(0x798c4aabe2776b96980,24,47),(0x1d5e02c39e98e418607c8,24,50),(0x513350e1f9e9263fdfe8,26,34),(0xe9d258f307ed277076a8,26,47),(0xe8918c90c16a1d0efe58,26,55),(0x22fb0f1fc37a39a456cbc,26,56),(0x6c960a2b31e4b760c66e,27,53),(0x1376ad87bed865f0a94a0,28,34),(0x1f76849da6ce50e93ba0,29,29),(0x10bb7d121fff702bbf6c4,29,49),(0xc5e404351bab0cee6b8,29,52),(0xbb0276e95fb1397b9a9a,29,53),(0x1a48c030c1452f6d8ab00,31,34),(0x2b16c96d9711dc14b94d0,31,49),(0x1d37cbc52f75a3f7e62a,31,53),(0x85a96f3afbedfa82a510,32,53),(0xcaf12afc91bce4ab3328,32,56),(0x7af41fb86a4f00807608,32,61),(0x1d2455b4b51489f9df6b8,33,34),(0x14d13c1bda29d345ddeb4,33,56),(0x617f9a463c1f28ef2438,33,61),(0x2c522121f25980920fc0,34,38),(0x286ef9118d67440098c4,34,39),(0x1b93a327ee027d81d78c,36,46),(0x1005744fa72b9a24d59d4,36,49),(0x330c033166a7cd433635c,36,50),(0x2a8427eaf17d25f0f6f4,38,47),(0x594114e6cae9a4652b,38,53),(0x1164edb51d5a8aa1b998,38,61),(0x2e891beaf7aa134fd80,39,50),(0x94a729d02757227518,39,53),(0x287da0a13b789fc5a478,39,56),(0x253e20afc9a8d4214b32,39,58),(0x1b68e336d9f49f7c784,40,49),(0x4f806ad89b580acfe4e,40,53),(0x60034433876f0fd9734,42,50),(0x2a098424d764f205eed0,42,53),(0x87d7f335ce1dc53053a6,44,44),(0xb35d32bef213c867faa4,44,49),(0x29bc218e5db65b5ef603c,46,47),(0x13d136d206b77889bff9c,46,56),(0x94c723ca30e84405f260,47,50),(0x140747b859cdf9d255faa,47,55),(0x27f574e98fd6d930d1d9e,47,58),(0x3e91da062a265aeda7438,49,49),(0x176b06f985385f9e5d34d,49,53),(0x4d4222ba5bca7335e8a4,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t13941 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13941

namespace W113Vega13.C00.N13942
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13942
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13942.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x43670a78439a8dd1ac9a,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x866cd96cc41d5511f41c,0x110101020111,[.raw 2 0x35ddfd5 37 0x6873a048d3801af3601af3501af3001af2d01af2c032a1129058a21018c1d0dbd17013702]⟩,⟨2,0x2bcbcbf2bbc628dd4e78,0x110101002111,[.raw 2 0x35ddfd5 6 0x13902013702]⟩,⟨2,0xb2be71fd63922925aba8,0x1021010100111,[.raw 2 0x1f777d5 30 0x1af3a6438323632351930192d022a03290a21141d01821602de17013102]⟩,⟨2,0x8d2443d813f77b5efc0,0x110101200111,[.raw 2 0x35ddfd5 30 0x193b233923383c3655353c2c072a64233222462118160a1201f519013702]⟩,⟨2,0x403bcb82893b465122be,0x110101021011,[.raw 2 0x35ddf75 12 0x131012f012d020108013a02]⟩,⟨2,0x1ddd685070f8361f4c832,0x1000120111100,[.raw 2 0x1fdf55f 21 0xa3b053a05370a24042102190218020f1411013302]⟩,⟨2,0xc7aa7117301c69cb981a,0x1001010121000,[.raw 2 0x1f7777f 37 0x1370206873a048d3801af3601af3501af3001af2d01af2c032a1129058a21018c1d0dbd17]⟩,⟨2,0x590507a0411427512412,0x1001010120101,[.raw 2 0x1f777dd 12 0x13a012f012d060131020104]⟩,⟨2,0x60986daf425bc64426e,0x1001020111000,[.raw 2 0x1f7f57f 24 0x13702193819303c2d192c02291424141f0e1b0a18019113]⟩,⟨2,0x1762e1c414a80542b36fa,0x110101021000,[.raw 2 0x35ddf7f 32 0x1310201e13a7d38323632353230322d192c012a04291e1d01aa1a0a1303c219]⟩,⟨2,0x74236bbf79d64d4ccd8,0x110101021010,[.raw 2 0x35ddf77 12 0x131020104013a012f012d06]⟩,⟨2,0x74f429f38d83a1979682,0x1021010100100,[.raw 2 0x1f777df 12 0x132020131012f012d020108]⟩,⟨2,0xbcb1611b867fb4bc558c,0x1021010100110,[.raw 2 0x1f777d7 12 0x1320201040131012f012d06]⟩,⟨2,0x89d96e80a89fadfaa3e,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x8bfc6252bde928335282,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13942.length) := [(0x3b52049eb01da889a3400,1,17),(0x35e524a9c250a3030fb2,9,39),(0x1e50ec3387876f08dcc84,11,21),(0x94467f71d92630981ab00,11,22),(0xea0db73d3cc2b8f156a4,11,23),(0x510cf86096adca1c41a0,11,26),(0xe1781de17227b2d5b3d0,11,33),(0x1c6e59b508111f342e76,11,38),(0x3dd7f06843bae43d7d9c,13,18),(0x11fc3ea556024d2b201e4,13,55),(0x1bca002df269e884616d8,14,14),(0xd61aa95003196901737c,14,19),(0x48013c1a3d298aae5488,14,25),(0x76e908f7cf9a2f15283d4,14,35),(0x2c93f4fef0f9bac794f4,14,39),(0xa78cbda841238531e0a0,14,53),(0x816bc8851ff84f2d41a4,16,17),(0x37255b01b161ba7c09f8,16,52),(0x17ca41024fd196c770e28,16,57),(0x4417324a0b1c01518af0,17,19),(0xf6c7544be31c8954b654,17,29),(0x3ae49ed9d68d5f71aae70,17,34),(0x1fdc85f6bc110a9668ff6,17,44),(0x1222f56c37c1ec5d4dc7c,17,53),(0x1178a11c8065187ee78b0,17,54),(0x1f684c221b92c0420dd94,17,58),(0x1b987a41d2f19d8ed4336,17,59),(0x90715e90908c8450a030,18,29),(0x9c4f2d187b96b8cb8260,18,52),(0x8fcf3c1aded0048c7774,18,54),(0x212faf23c5543b9239fc,18,55),(0x1eed0a2da84cacba31584,18,58),(0x2de005fc43006eb80668,19,25),(0xf41bacc2d54c782438bc,19,26),(0x8e9962d82008c890232,19,55),(0x20525f08a578533e5a422,19,58),(0x1678e3d3ada9cd4bf9194,21,53),(0x25ee9d957ced553fbf356,21,59),(0x21bb46a2e84edfe9c574e,22,55),(0x2c9a759090cbf4acc6334,24,34),(0x114b907a4579a8348fa36,24,59),(0xf9b9e39adcbe95c55f04,25,47),(0x50f2a9cc6a08a0e6f272,25,56),(0x25738498395bf11cdd6,26,39),(0x3be77190358f34c207324,26,59),(0xcdd158b4567d5529e94e,27,53),(0x785e777ad369cf5c3d4,28,53),(0x62930cdd0fca0479604,29,39),(0x1b74be21288627ac6772c,29,53),(0xae25c40b944ec1d1e6cc,29,57),(0x146584a36f0331c6f6df4,29,59),(0xdc666b7190103bd0b28,30,47),(0x5a71500ee04ae33a5b090,31,34),(0x3cf41ddb47b840b37d028,32,34),(0xce71e4439e665068366c,32,49),(0x2250f47ddfa0294b33912,32,53),(0x491b69094b738423a5716,33,49),(0x3cbcfa40c25777ca862a0,33,56),(0x16c19697c50bd8c7c7084,33,59),(0x12ded716a39996f254ce,34,39),(0xc16330229712f172570b,38,59),(0x1ccd2876f560a2d9b26f,39,47),(0x175b4bc117e8273b50cd,39,54),(0x49d857f0b76aab5b5fd,39,58),(0x57654774e99c2c5256d0,41,55),(0x23bb699b689b60fb12ef,42,53),(0x4e66ba360409d39a67f,42,55),(0x1e5a7d118a8052936fb5,42,59),(0x367c172acd0aaed6603,45,56),(0x507528dfaa7b2d6fea0b1,49,49),(0x167a8c059a8c60908a905,49,54),(0x28001fd2dbc68c4572c0c,50,53),(0x6c7c0740434fa5ab85a7,50,59),(0x4256bfb6217b0d9387bd5,52,52),(0xe1ecd5c26b67262dfc9d,52,53),(0xc39b29f5b11af73ec82f,58,59)]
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
theorem conclusion : AffineWireTree.Solves t13942 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13942

namespace W113Vega13.C00.N13943
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13943
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13943.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x273ba35722c86b62c,0x110101021001,[.raw 2 0x35ddf7d 12 0x13102000401390202020106]⟩,⟨2,0x10d72917202721dba,0x110101021011,[.raw 2 0x35ddf75 12 0x13102010200060139020204]⟩,⟨2,0x38f778d588f9dfd98,0x110101020111,[.raw 2 0x35ddfd5 30 0x19639323819321930192d322c042a0129018221141d0a1a01fa17013702]⟩,⟨2,0x22c93dc6ee1d4b556,0x1001010120001,[.raw 2 0x1f777fd 12 0x13902000401310202020106]⟩,⟨2,0x8cc21e96ebad584e8,0x1001120111000,[.raw 2 0x1f5f57f 27 0x32392d37193132300127081d121808170a130a1208107317012d02]⟩,⟨2,0x18c48860c1e4ea254,0x110121000011,[.raw 2 0x35ddff5 10 0x1330224040137020204]⟩,⟨2,0xc1268645dcd24527c,0x120101011001,[.raw 2 0x37ddd7d 10 0x1310200040132020104]⟩,⟨2,0x53462ab8c49e0a4bc,0x1001020110000,[.raw 2 0x1f7f5ff 22 0x13902012a01290128012701261421461f141a01af11]⟩,⟨2,0x957cfe83b8c8d50,0x1001020111000,[.raw 2 0x1f7f57f 24 0x13702193819303c2d192c02291424141f0e1b0a18019113]⟩,⟨2,0x88359f6d025ebcbb6,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x946662d2fe0251ca,0x1001010120011,[.raw 2 0x1f777f5 12 0x13902010200060131020204]⟩,⟨2,0x2becc760a0e82a9e8,0x1001010120101,[.raw 2 0x1f777dd 12 0x13902020200060131020104]⟩,⟨2,0x39d59d0793d9ad39e,0x1001010120111,[.raw 2 0x1f777d5 29 0x19639323819321930192d322c042a01291e21141d6e1a01fa17013102]⟩,⟨2,0x42af9b23758096d8c,0x1021010100111,[.raw 2 0x1f777d5 31 0x64383236323501af321930192d022a03290a21141d461a3c1602de19013102]⟩,⟨2,0x383a3b3a9871d3d22,0x10010201111,[.raw 2 0x3df7f55 29 0x13002230401af3932384b31322c022a0327141d1e131e121e11029315]⟩,⟨2,0x3509ee0dc8f6614ac,0x1101101210000,[.raw 2 0x175ddff 29 0x1af3932384b31322c022a0327141d1e131e121e110293150130022304]⟩,⟨2,0x4d330716141d03ab8,0x10210001111,[.raw 2 0x3df7f55 27 0x1300201af3932384b31322c022a0327141d1e131e121e11029315]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13943.length) := [(0x5bc95964eccf868cd4,3,16),(0x25c4257272a3feab5e,3,56),(0x4097cdd64db619840,11,14),(0x35c6f0a014c629e60,11,21),(0x333c952648c1d33bc,11,22),(0x691c92dda0a92e104,11,26),(0x716e148e5c24fa160,11,33),(0xb2c618ac30eae2f82,13,47),(0x11ca60363e30c666f8,14,14),(0x3692f0144af7bda67c,14,35),(0xaa70d47be837694dc,16,17),(0x5fa2a9dbea095318,16,22),(0x35c6f0a014c629e60,16,34),(0x132f31c6e7805e9cda,16,48),(0x8c2d2a2217d89b5dc,16,50),(0x55fb070ba0309ec26,16,52),(0x6e2c9293236c7b39c,17,17),(0xa9bbf31e7de0f48dc,17,44),(0x4f6c8d798adf622dc,17,53),(0x23dafc0f95c50df240,17,57),(0x6a561d43f1b03e7a4,18,29),(0x14d3434e0408c90e3e,18,49),(0x3135d53e899d10e5f4,18,57),(0xc03b9c530eda6688,19,26),(0xbecc962c1c484e4,19,29),(0x3b8b2b890667e2208,19,33),(0xde433ad25d42e5f0,22,34),(0x53050e4ebaadac5e0,22,47),(0x1a2dc2a1014f1158ea,22,55),(0x4ffd79d1c6004eb56,22,57),(0xf05eafda289ba95d6,23,57),(0xc6349f680c1548c3c,24,44),(0xcd521f2393d4efe64,24,53),(0x62113be77750e8afe,24,57),(0x83eec30d349de914,25,29),(0x2bae02d862219bbd4,26,29),(0xf4d06d5afdc66438c,26,47),(0x4d49908c275ff3b8a,26,56),(0x17495e21ad80aebdb2,26,57),(0x304f25f435ee93cd4,27,53),(0x2395c895e6f57262,28,57),(0x8c71f65a5d39c00cc,29,35),(0xaad38f567132b73b0,29,53),(0x4559d9ab3d5f17226,30,47),(0x84fb34c90ce2fc004,30,57),(0x209dbe39995fb3a3fe,31,57),(0x1b2edc11d93a55a64,32,34),(0x12f215ab29c5c0e0f4,32,47),(0xaaaad9f683a650d66,33,49),(0x12f0198b5a3e5363e,33,56),(0x1e652927460c1cefe,34,39),(0x108aac335de5da874,34,40),(0x57a2fd03c6dbd35796,35,56),(0x61fe0a2f68166ac,39,39),(0x290483365ffd9d4ce,39,44),(0x8ac0ea3a5eb915ad,39,47),(0xaccdf166f67980ff,39,48),(0x20ec8663d2e98828,39,50),(0x114fe15401abde848,39,53),(0x340b9b9a66ec3eb2,39,57),(0x113392388facfd21f,42,53),(0x20acd9a3d4a687d5b9,44,49),(0x9c6dbb03ea7933db5,46,47),(0x14757e92885cff8a5,46,54),(0x324bb7583945c30878,47,49),(0xd87b4f9d56a0a6d91,47,53),(0x1916f5c4608683c9b9,47,55),(0x4e6698077c7fa4cb8,48,48),(0x391bc24f18e215b187,49,49),(0x1f854c1053d16ff6eb,50,53),(0x178c46ef8c0f8c47d4,50,55),(0x690b23a32896cbf5d,51,56),(0x1547433d2c16d58661,52,52),(0xbee17c82f3cbae821,52,53),(0x2bc75ceb6d5cdafab1,54,57)]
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
theorem conclusion : AffineWireTree.Solves t13943 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13943

namespace W113Vega13.C00.N13948
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13948
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13948.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x26e73,0x120101011000,[.raw 2 0x37ddd7f 32 0x131026e3c4b3501dc3214305a2d082a50223a1d01841a50160e10020e048319]⟩,⟨2,0x27412,0x1001120111000,[.raw 2 0x1f5f57f 38 0x3c23a05bc3701c83402c52f02c52e7d2b0d290228321f641d02ca18321332100af81b012d02]⟩,⟨2,0x18edd,0x110101020111,[.raw 2 0x35ddfd5 25 0x53c0a32052d0a2c14240821061d041a020e0a011e15013702]⟩,⟨2,72541,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2d012a012946240a210a1f0e1b0a187811013702]⟩,⟨2,33482,0x1120101010001,[.raw 2 0x17dddfd 12 0x13c02013b01380132020108]⟩,⟨2,0x3ba21,0x21010101110,[.raw 2 0x3f77757 12 0x13b01380132020108013c02]⟩,⟨2,11465,0x1001010121000,[.raw 2 0x1f7777f 25 0x13702053c0a32052d0a2c14240821061d041a020e0a011e15]⟩,⟨2,45141,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,21188,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224020206013302]⟩,⟨2,0x248b3,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013b0137012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13948.length) := [(5815,0,0),(11742,0,1),(12479,0,2),(11538,0,3),(11269,0,4),(11228,0,5),(11919,0,6),(10679,0,7),(11955,0,8),(11026,0,9),(11370,0,10),(11993,0,11),(11741,0,12),(6024,1,1),(13305,1,2),(11532,1,3),(11181,1,4),(11084,1,5),(12189,1,6),(10113,1,7),(12315,1,8),(10784,1,9),(11188,1,10),(12409,1,11),(11965,1,12),(5507,2,2),(11129,2,3),(11694,2,4),(10119,2,5),(11904,2,6),(11860,2,7),(12706,2,8),(9973,2,9),(10675,2,10),(0x636886,2,11),(12588,2,12),(5694,3,3),(11517,3,4),(11330,3,5),(11367,3,6),(11659,3,7),(11383,3,8),(11374,3,9),(11412,3,10),(11379,3,11),(11399,3,12),(5673,4,4),(11569,4,5),(11512,4,6),(11212,4,7),(11310,4,8),(11621,4,9),(11583,4,10),(11476,4,11),(11230,4,12),(5850,5,5),(10854,5,6),(12429,5,7),(10810,5,8),(11864,5,9),(11582,5,10),(10689,5,11),(11169,5,12),(5932,6,6),(11110,6,7),(12139,6,8),(10729,6,9),(11115,6,10),(12026,6,11),(11954,6,12),(5541,7,7),(10528,7,8),(12513,7,9),(11963,7,10),(10974,7,11),(10626,7,12),(6124,8,8),(10715,8,9),(11127,8,10),(12362,8,11),(12034,8,12),(6087,9,9),(11630,9,10),(10571,9,11),(10961,9,12),(5740,10,10),(11043,10,11),(11291,10,12),(6122,11,11),(12066,11,12),(0xfe446,11,14),(0xd85b8,11,26),(89434,11,29),(0x9bbe8,11,44),(0x7b967,11,48),(0x1f5b70,11,56),(6033,12,12),(0xa981c,12,52),(0x112462,12,56),(0x3c337,14,52),(0xd700a,14,53),(0x100df1,14,54),(24904,16,52),(0x26563,17,44),(0x20426,17,53),(0x2efda,19,53),(0x6f52c,22,52),(0x19c03,22,58),(0x259ef,26,53),(0x3a4f9,28,58),(0x55d72,29,44),(0x5d6c8,29,53),(31094,29,54),(29765,29,55),(0x47811,29,56),(0x61280,32,58),(0x1f22a3,34,35),(0x16ecfe,34,44),(0x1283bb,34,47),(0x1c4d4b,34,49),(0xb6276,34,58),(0x2a5bbd,34,59),(0x106a2b,35,49),(0x243e1,35,50),(0x147a43,35,52),(0x5f207,35,53),(0x18bcc,35,57),(0x10becb,36,47),(0x17da39,36,49),(6212,36,56),(34924,39,54),(15524,40,58),(0x7b148,44,47),(0xd00c4,44,49),(0x53436,44,53),(0x12316b,44,56),(0x4b309,44,59),(0x4947a,45,47),(57188,45,52),(0x36005,45,53),(0x8608e,46,48),(0xaf3e8,46,52),(81799,47,49),(0x11e6b2,47,54),(0x109fae,47,55),(0x144d7e,47,56),(0x592f5,47,60),(0x2efb0,48,49),(0x5d08d,48,58),(0x5c5b6,49,49),(0x1ab3ae,49,60),(0x18f8a4,50,58),(0x1870e,52,52),(0x1daa2,52,53),(0x23a12,52,58),(11562,52,59),(0x1f0df,53,54),(0xed608,53,56),(0x150a7f,53,57),(0x6e92d,53,59),(0xdc903,54,56),(0x7d74d,54,57),(0xb7d7e,55,56),(0x1a411,56,57),(0x376f2,56,58),(0x2614e,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1254,![31,-11,-3,25,-5,15,7,-1,-25,-40,14,-5,-1]),(5473,![1,2,-4,-1,1,-2,-1,3,1,-1,-1,-1,1]),(1067,![12,22,-40,-7,9,-17,-6,31,8,-14,-9,-6,11]),(4652,![2,-5,-7,9,9,-16,8,1,6,-3,-3,16,-40]),(476,![22,40,40,-2,-3,-28,27,-28,38,-36,-14,35,28])]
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
theorem conclusion : AffineWireTree.Solves t13948 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13948

namespace W113Vega13.C00.N13949
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13949
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13949.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x3d72377ce70e4c73990134,0x1001010121000,[.raw 2 0x1f7777f 21 0x137020532052d052c0a240421041d021a0a0c0f11]⟩,⟨2,0x30c37e0aa12ae15873dcac,0x1020111000,[.raw 2 0x3f7f57f 27 0x13802032a02fc2428210a190a18141714100a0f600e0a0d028915]⟩,⟨2,0x22e453e55439ded3def798,0x120101011000,[.raw 2 0x37ddd7f 29 0x1310205353c32012a3c243c220a210c1d0e1a0a1916160e0e0a007819]⟩,⟨2,0x1673fdcafb0d4ecf3ecd38,0x110101012000,[.raw 2 0x35dddff 10 0x13102013c020c020006]⟩,⟨2,0x3c5750b876f78ff576764c,0x110101002111,[.raw 2 0x35ddfd5 6 0x13b02013702]⟩,⟨2,0x29a799bbb2a2d6eb011eb0,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2d012a012946240a210a1f0e1b0a187811013702]⟩,⟨2,0xc8cf6ef15011ee8793ef2,0x1010102111,[.raw 2 0x3f777d5 8 0x13c020004012e02]⟩,⟨2,0x20fb7745aff5eaf914ab2a,0x1001010102111,[.raw 2 0x1f777d5 10 0x13c020c020006013102]⟩,⟨2,0x107524e3d31e8805a79c78,0x1001012100111,[.raw 2 0x1f777d5 14 0x13c012c012b020c02000a013102]⟩,⟨2,0x34015a558d5bd41cbbc53e,0x120111100,[.raw 2 0x3fdf55f 12 0x1370130012c060133020c04]⟩,⟨2,0x16de9478847488536c9fca,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224020206013302]⟩,⟨2,0x2bf6cfc5613743bfb03eec,0x2010101110,[.raw 2 0x3ff7757 27 0x13c020f341432322f1e2e142c1e2404210c1d0218100e060d4117]⟩,⟨2,0x24827457d375b99c9429c4,0x110010201110,[.raw 2 0x35f7f57 16 0x13c012e012d022208012f012c012b06]⟩,⟨2,0x2f195d3c40c994823a56c0,0x112101010001,[.raw 2 0x35dddfd 30 0x4b342332372f142e232c14241421221d0a18020e040d018217013c020c04]⟩,⟨2,0x2c8acb4740d2afd97d76a2,0x1102111000,[.raw 2 0x3f5f57f 16 0x13c0131012f012c012b0a012d020c04]⟩,⟨2,0x490b44a1804a105afa7ed2,0x1001102111000,[.raw 2 0x1f5f57f 14 0x13c012f012e012c012b0a012d02]⟩,⟨2,0x3af40275f46e9be3eec920,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013b0137012c06]⟩,⟨2,0x101f8e9d0ec017ee7a80b4,0x110012000111,[.raw 2 0x35f7fd5 14 0x12d02013c012f012e012c012b0a]⟩,⟨2,0x18199e703ec3cf1fb446f4,0x120101011001,[.raw 2 0x37ddd7d 10 0x1310200040132020104]⟩,⟨2,0xb341da742328cbfabd7c,0x1001020111001,[.raw 2 0x1f7f57d 23 0x1370200040f3a05320a31052c0a24021d060e020d0f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13949.length) := [(0x80c11955ba8ce92744f328,11,26),(0x286986d7afec59782631f90,11,33),(0x18725a327929a91f2716ba,12,38),(0xb01c16cc20c7f84dee21e0,14,14),(0x3322573526f3750ad7f518,14,19),(0x10359c30f841f381c82cf8,14,53),(0x11f2d714b4ac3ddab184c4,14,54),(0x6eed6b648d99ac3141ac68,14,60),(0x531cc5030b55c11c9e8308,15,34),(0x391104f859650eeb46ebc8,15,60),(0x5b19c3773e895b4fc2bec,16,48),(0x1fdc5c53899feb1e6353628,17,34),(0xc95fc0fc7e5ed1a5f3b714,17,44),(0x6fb742d121b08d0138cca0,17,53),(0x9708fac161698fcf08bc50,18,35),(0x28b6f6d955fccb44912b68,18,47),(0x27a6444e75d4be6661149c,18,50),(0x4f821ef892ff2366613b18,18,55),(0x13ee83ab130afbf4ec24c0,19,29),(0x13f710b2561a73496d74,19,44),(0x4ff52293a19cdd991a9504,21,53),(0x1c8c36bb773b0aa17afdd18,22,34),(0x1228a247ec1ec7d9c264d0,22,46),(0x479a11a0f92b3be62d8414,22,49),(0x872ed00ca7eea32eb59758,22,54),(0x37e544168ce2bd03833b44,23,53),(0x530238b78cadfe1bce60dc,24,44),(0x1156228d49aa64f74499eac,24,55),(0x27e7266d8b96ee350aae7c,24,58),(0xac1a6df6a29e5caa98dcbc,25,47),(0x88d909390841a2d7d8e830,26,60),(0x8d6ff93da2ade4b5644078,27,53),(0x10a54f967b8a505bf7ba28,28,34),(0xef9e0b433ddcf5532fdd08,28,36),(0x6171b4481e1350d00d904,28,54),(0x7da77c5aba553f16448a98,29,35),(0x157348859874cd41fc053d8,29,44),(0x7725035fb42eb0f9cadc08,29,45),(0x35e8a1a54088d6095f72c,29,53),(0x6daf49c6c73f0f4ee349c8,29,54),(0x59176baf83f3b05a8f19f8,31,34),(0x19a1ec109c96e1fb1fcb538,31,36),(0x1c8efbdae3de9cf2098d40,32,34),(0xfdbbacbe34a75e665976b0,32,49),(0x6de13078ebe7a4a570ee8,33,34),(0x6c88a031d46d5f55b2cd94,33,49),(0x3f70be92ec90bed7556c4c,33,53),(0xaba7d9be691afaa1394de0,33,58),(0x23e6967b054127aa764178,34,38),(0x8eb9ec10f1ae58f3ef2b8,35,40),(0x1783281c76aaf5f1df81e44,35,47),(0x23752b3d31347b1e754eb0,36,38),(0xd525958855b1274da6e74,36,40),(0x31d26452e8196e4b33bbe,39,44),(0x31cb9e0aa58408fa8773a,39,45),(0xc3cbf3088db052e2ce38e,39,50),(0x33841dd1a89bcaf934052,40,46),(0x2f30aad1dc4fc1e6d4b20,40,49),(0xb8e5e402fee25d6d6772c,40,52),(0xc64345f3efecb1d508b0a,41,52),(0x1258b65233f96a562065758,44,57),(0x46da91f25b2d02d9df339c,44,60),(0x1b4ba9b6ee495872d6a7bf2,45,60),(0xdcc32a236744ed60b19364,46,47),(0x2dadf54b1c9e57745120a0,48,58),(0x110293e99d5213e39970d4e,50,52),(0x24538d40b681b166dd62f70,50,58),(0xbe0b1c34f425f82b3a6bb6,52,52),(0xcb25c9e9b719e7e005968,52,53),(0xcd8b75c90d55c39eb5d94,54,54),(0x5d3bf3c169fa94e7128291,55,55),(0x6abe58ffb792db03389447,56,56)]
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
theorem conclusion : AffineWireTree.Solves t13949 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13949

namespace W113Vega13.C00.N13950
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13950
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13950.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1b1022be0998124ac61af2,0x1021010100111,[.raw 2 0x1f777d5 29 0x373b0a350a3205300a2f052d022a14221621041a1416080e4b19013102]⟩,⟨2,0x440a6a50c208ce3f23784,0x1001010120111,[.raw 2 0x1f777d5 29 0x283b05350530052f0a2c012a0a240a220c21021d141a080e3219013102]⟩,⟨2,0xf06c158f4fd79b4314204,0x1001010120101,[.raw 2 0x1f777dd 14 0x13b012f012d0202080131020104]⟩,⟨2,0x2426cf6b6729c4248dda48,0x1001120111000,[.raw 2 0x1f5f57f 26 0x4b3b323a7d376430322e03290227141d32182812029315012d02]⟩,⟨2,0x230448fcb54383f02464c,0x1021010100110,[.raw 2 0x1f777d7 12 0x1320201040131012f012d06]⟩,⟨2,0x9eb04f86c5f11344bac58,0x1001010121000,[.raw 2 0x1f7777f 27 0x13702283b05350530052f0a2c012a0a240a222021021d080e3217]⟩,⟨2,0x796fecc83dbcd4728e272,0x120101011000,[.raw 2 0x37ddd7f 29 0x13102373b0a350a3205300a2f052d022a14221621041a1416080e4b19]⟩,⟨2,0x2bf2304ddf3040d6ef22ce,0x120101011001,[.raw 2 0x37ddd7d 12 0x131012f012d060132020104]⟩,⟨2,0x3bc5a7a83900e7d38dbec,0x110101021000,[.raw 2 0x35ddf7f 29 0x13102283b05350530052f0a2c012a0a240a220c21021d141a080e3219]⟩,⟨2,0x2dcd548d19eff5c69cb5c,0x1001010120100,[.raw 2 0x1f777df 14 0x13b0202040131012f012d020108]⟩,⟨2,0x1a1c1dceb4577a04dda446,0x1001020110000,[.raw 2 0x1f7f5ff 22 0x13b02012a01290128012701261421461f141a01af11]⟩,⟨2,0x57f1e87b4415d7afd3f92,0x1001120110000,[.raw 2 0x1f5f5ff 28 0x1fa3b3230022a0129022701c824281d32181412029313012d020304]⟩,⟨2,0x1232ca361e43899c61e060,0x1001200111001,[.raw 2 0x1f7f57d 31 0x12f020f3b143a05350a3105300a2e052d0a2c0221021d041b02100a0e1e1b]⟩,⟨2,0x59343e2882a78e6ba23d4,0x1110121000111,[.raw 2 0x15ddfd5 27 0x32a02fc2428210a190a18141714100a0f600e0a0d028915013802]⟩,⟨2,0x91863aefd38847d69a598,0x110101020111,[.raw 2 0x35ddfd5 27 0x283b05350530052f0a2c012a0a240a222021021d080e3217013702]⟩,⟨2,0x29e75da7de29308e3f142,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x232046ee03dc4909f89ef0,0x10010201111,[.raw 2 0x3df7f55 31 0x1300223041e3b0f390f3505340a2f192e0f2c021d0c130811080e1e0b4119]⟩,⟨2,0xfa40756e83c4bda9c9b92,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x105766943090afcafe8476,0x1101101210000,[.raw 2 0x175ddff 31 0x1e3b0f390f3505340a2f192e0f2c021d0c130811080e1e0b41190130022304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13950.length) := [(0x6c0eb33dd6ba83db0667e0,3,16),(0x3c6477d694fb43620eaea,11,38),(0x3081f85bad00a697c8cac,12,22),(0xc08a9c221b9d5233928c2,12,39),(0x319e6db9c20516b764936c,13,47),(0x3022d431cc3e1d2c93b040,14,14),(0x62dfb55d176b0540c5664,14,16),(0xd226b4bc5a60580d2ab10,14,18),(0xfb3a532c8587f292cfc28,14,19),(0x1adfc1a54f66baa7a2cc48,14,22),(0x210387d057f626c8f73768,14,25),(0x49e0d4898589e095a91de4,14,35),(0x28ba27ff4fb0370eea1de,14,39),(0xb7b674d55044d4e5ea4e,14,42),(0x14ce5458450d2efd97d8a4,14,54),(0x2e270e9a9eaa3c8ab0c9b8,15,49),(0x4f66fb7e71d9150828558,16,17),(0x18a26b7c2c02f979784e68,16,22),(0x1385f80e63c1ddbe9acff0,16,26),(0x759bef7bb51e94ea549e8,16,31),(0x6b32484a266761a64fb08,16,48),(0x2709be8c7bd2b0874217fe,16,57),(0xcad6765e07d28d453f37c,17,17),(0x6d27605f65b6758990bafe,17,44),(0x7a51f470cb7d820260290e,17,59),(0xb638b2b15635d8a57c908,18,24),(0x23605ecc98404aa1700494,18,29),(0x170b40db35ba8fe48e9372,18,46),(0x59455991f1757bb355f08,18,48),(0x3ff1fc8869a767beea5b6c,18,59),(0x38f467c95995e570cd390,19,26),(0x49728e2ab5a66a7219462,21,53),(0x152faa5743a277dc691f5c,22,22),(0x45334e98d452925d30b8,22,48),(0x1e179dcfe9fec8100a1400,22,50),(0x22467d43d888d1052620f8,23,34),(0x70e8bc3c7e3bfc51d8e424,23,59),(0xbb1e2753d071782190224,24,34),(0x8e2ce18a82fb733753ab8,25,29),(0x2ed293031972d2e0979d12,25,47),(0x280c32c5b0396251e242de,26,47),(0x78c6d7117bca78ebbc9882,26,59),(0x3c0905d05c9d7eb037c6ae,27,53),(0x2cb35e59135adc10004046,27,59),(0x236efb4f9c17070ac5181c,28,46),(0x2aac6125ccc7715b38947e,28,59),(0x14b8ddec1f46de461fd470,29,33),(0x1a10b7a33795c9dc6ec230,29,44),(0x20a3348e487425c048e35a,29,56),(0x243b917aac59eaf30711b0,29,58),(0xa13e92d9fe4fef18e00b8,32,49),(0x1254db74152540a571d852,33,46),(0x494e1c3ff326c28da520,33,47),(0x22d34f0eb8d28c23d931e8,33,53),(0x113d0f38d416a0c90980e,34,38),(0x98eb224a7088cfe106982,35,42),(0x8c8fd53278774493e92,35,48),(0x76792ce2e6488308d322,38,47),(0xb796b7917d238569897d1,38,58),(0x2552b7d40c090cd113ebf,38,59),(0xa28abbd15156bdcb997ff,39,44),(0x3a93c0027183609ac28e7,39,58),(0xec5b29b3f8a56ee732e5,39,59),(0x13a8e5f8fa7cc688ab4b7,40,49),(0x146e844a318267534d31b,41,58),(0x3b26fdf049913c8c8d24a,42,52),(0xb16b5947d8fec23b1642,42,56),(0x5f4484c26ab7dff4985f7,42,58),(0x79f7d30bddbb6979039cc,42,59),(0x360287aca743e7b51d49cc,50,53),(0x6895cd4286a5ec8c5bbfe0,52,52),(0x1f5e365e224904a49bb641,53,53),(0x603cc7f891eb59016a940d,53,57)]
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
theorem conclusion : AffineWireTree.Solves t13950 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13950

namespace W113Vega13.C00.N13952
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13952
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13952.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x99b60a7,0x110101002111,[.raw 2 0x35ddfd5 6 0x13b02013702]⟩,⟨2,0x186bb36,0x110101020111,[.raw 2 0x35ddfd5 21 0x532052d052c0a240421041d021a0a0c0f11013702]⟩,⟨2,0x1c9921b,0x110121000111,[.raw 2 0x35ddfd5 21 0x1930052d192c012a0a240a1f021b0a0d3c11013702]⟩,⟨2,0x201a973,0x120101011000,[.raw 2 0x37ddd7f 28 0x13102233a233537322330032a46220821241a0816060e080d019117]⟩,⟨2,0x8fb353f,0x1001120111000,[.raw 2 0x1f5f57f 35 0x1c83904a637193401e130192f01c82e08290227019624141d6e185a13068719012d02]⟩,⟨2,0x28853b1,0x1120101010001,[.raw 2 0x17dddfd 14 0x13a022404013b01380132020108]⟩,⟨2,0x26a9fd8,0x1110101020001,[.raw 2 0x15ddffd 12 0x13a02240401380202020106]⟩,⟨2,0x77a6bb3,0x21010101110,[.raw 2 0x3f77757 14 0x13b01380132020108013a022404]⟩,⟨2,0x53bf5c8,0x20110101100,[.raw 2 0x3fd775f 19 0x13901320131013002240223020d013a020104]⟩,⟨2,0x52cdced,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x417ca52,0x1021010100111,[.raw 2 0x1f777d5 28 0x233a233537322330032a46220821241a0816060e080d019117013102]⟩,⟨2,0x6b293c1,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x211ad52,0x120101011001,[.raw 2 0x37ddd7d 12 0x131012f012d060132020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13952.length) := [(0x2874f,0,0),(0x51264,0,1),(0x50d0b,0,2),(0x50a78,0,3),(0x51063,0,4),(0x50bc5,0,5),(0x513c2,0,6),(0x511fb,0,7),(0x50e46,0,8),(0x51579,0,9),(0x50ec7,0,10),(0x51139,0,11),(0x50ec6,0,12),(0x28988,1,1),(0x50c47,1,2),(0x50bca,1,3),(0x50fb5,1,4),(0x50d2e,1,5),(0x51387,1,6),(0x5121f,1,7),(0x50c14,1,8),(0x5142b,1,9),(0x50f07,1,10),(0x50fbf,1,11),(0x50ecc,1,12),(0x603af1fc,1,34),(0xc7b50e3,1,52),(0x28a34,2,2),(0x51401,2,3),(0x511e6,2,4),(0x513e7,2,5),(0x50a40,2,6),(0x50ca0,2,7),(0x515cc,2,8),(0x50a73,2,9),(0x5108a,2,10),(0x23f04bd0a,2,11),(0x5159b,2,12),(0x7aa46c2d,2,53),(0x2875c,3,3),(0x5133f,3,4),(0x5124e,3,5),(0x50bdf,3,6),(0x50c41,3,7),(0x5166f,3,8),(0x50f6e,3,9),(0x50f09,3,10),(0x510ae,3,11),(0x5130c,3,12),(0x75f85b45,3,34),(0x28692,4,4),(0x50f70,4,5),(0x51189,4,6),(0x510e6,4,7),(0x50e38,4,8),(0x50e9d,4,9),(0x51110,4,10),(0x511f5,4,11),(0x50b1f,4,12),(0x28982,5,5),(0x50b5f,5,6),(0x50f39,5,7),(0x514ba,5,8),(0x50cb7,5,9),(0x5106f,5,10),(0x50d79,5,11),(0x51599,5,12),(0x28a8a,6,6),(0x5110a,6,7),(0x50aeb,6,8),(0x51472,6,9),(0x50f7e,6,10),(0x51187,6,11),(0x50b96,6,12),(0x28845,7,7),(0x50e3b,7,8),(0x512da,7,9),(0x50ece,7,10),(0x50ee0,7,11),(0x51189,7,12),(0x289cd,8,8),(0x5094b,8,9),(0x511a1,8,10),(0x50f3f,8,11),(0x51177,8,12),(0x28901,9,9),(0x5107a,9,10),(0x50fdb,9,11),(0x50c7a,9,12),(0x28794,10,10),(0x5111c,10,11),(0x50fd1,10,12),(0x288cd,11,11),(0x50d87,11,12),(0x3e2c4fff,11,14),(0x6699386,11,22),(0xf27850c,11,26),(0x17d66af8,11,29),(0x5778af7,11,47),(0x2c3ffe6f,11,48),(0x89ea4a46,11,58),(0x8bd0754e,11,59),(0x289e0,12,12),(0x39e68e6,14,56),(0x198857c,16,47),(0x1c8aaa3,16,57),(0x87b86ac,17,34),(0x2c7ab131,17,36),(0x5816f90,17,53),(0x1102453c,17,56),(0x5ec7ab9,18,34),(0x1df7b9e,19,49),(0xc286da1,19,56),(0x5005030,24,56),(0xfdbb834,26,34),(0xbf331c9,27,53),(0x21511b6,27,56),(0x1222166,28,53),(0x59cdd28,29,44),(0x975795c,29,53),(0x13ae9fc3,29,56),(0x8fcf396a,34,36),(0x5374276b,34,44),(0x2aeae58c,34,53),(0x102e44835,34,55),(0xaa4347ed,34,57),(0x28e5b3da,35,57),(0xfcc935b,36,47),(0x12179ca42,36,49),(0x158613ec,36,58),(0xc6e27a9,36,59),(0x1f96ac9,39,44),(0x257303,39,54),(0x1c6d3,39,56),(0x144459e,42,53),(0x162ac1f,42,56),(0x217e176b,44,47),(0x8325034,44,49),(0x57ade13,44,53),(0x398d8e11,44,56),(0x3331abf1,44,59),(0x78c3b7d2,46,56),(0x176acde7,47,49),(0x53f3aa1,47,53),(0x2b8bef0,49,57),(0x395c946,50,57),(0x11a84547,52,53),(0x1cf29114,52,56),(0x19b9bcd,53,54),(0x15b4e742,53,57),(0x3b3c7c9d,53,59),(0x79658e,54,59),(0x101e4ac6,55,57),(0x5a421fec,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(62761,![4,-2,-2,2,-2,2,1,0,-3,-3,1,0,0]),(0x506e4,![24,31,-31,-37,-3,-26,37,19,-40,40,-10,2,-22]),(0xc630c,![38,6,-28,25,-14,-5,-5,17,-40,-28,39,0,-15]),(0x4c35b,![14,-2,-21,0,40,-4,-4,-29,9,-8,1,1,3]),(0xf5bbc,![17,-1,-14,-7,-40,18,-3,23,-24,8,12,-2,16]),(0x5f248,![7,17,3,-40,5,9,6,-2,-18,28,-15,38,-39]),(0x3a2f9f9,![2,0,-4,0,2,-2,2,-1,-1,1,0,-1,1]),(0x338ae,![40,5,-12,0,-20,14,9,4,-29,3,1,10,-24]),(0x75c5f,![25,-9,-24,40,30,1,1,-34,15,-28,0,-1,1]),(0x1b7d76c,![1,0,-3,-4,2,2,1,-2,0,3,-3,0,4]),(0x53017,![14,3,-31,-39,17,22,11,-22,0,31,-27,-1,40]),(0x44638,![9,4,11,40,-17,6,-1,6,-8,-27,7,0,-15]),(0xb7875,![21,16,-18,-20,-40,10,-2,35,-30,14,5,-1,8]),(0x91ff1,![24,1,-34,0,19,-19,18,-12,-17,5,10,30,-40])]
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
theorem conclusion : AffineWireTree.Solves t13952 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13952

namespace W113Vega13.C00.N13953
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13953
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13953.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x281902637ed54f88ca7e,0x1001010121000,[.raw 2 0x1f7777f 31 0x13702233b053a0535053205300f2c012a1e240a222221061d041a080e411b]⟩,⟨2,0x1392297163ecd7bf204,0x1001010121010,[.raw 2 0x1f77777 12 0x137020104013a0130012c06]⟩,⟨2,0x311143d6d16177412bc,0x110101020101,[.raw 2 0x35ddfdd 12 0x13a0130012c060137020104]⟩,⟨2,0x3f5469920412a4b74978,0x1001120111000,[.raw 2 0x1f5f57f 25 0x53b05390a370530052e021d02180217021302101415012d02]⟩,⟨2,0xf5c756613f0ad5e1b38,0x1001020110000,[.raw 2 0x1f7f5ff 22 0x13b02012a01290128012701261421461f141a01af11]⟩,⟨2,0x51733fe89bfd3de7b360,0x120101011001,[.raw 2 0x37ddd7d 12 0x131012f012d060132020104]⟩,⟨2,0xf5fd6f5e0ec3a0ab46,0x1001010120100,[.raw 2 0x1f777df 14 0x13b0202040131012f012d020108]⟩,⟨2,0x1975a567396c2ad6da4,0x1001010120101,[.raw 2 0x1f777dd 14 0x13b012f012d0202080131020104]⟩,⟨2,0x2133f00ad6af9de30dde,0x1001010120111,[.raw 2 0x1f777d5 31 0x233b053a0535053205300f2c012a1e240a220821061d1e1a080e411b013102]⟩,⟨2,0x101b633cca2744ba5dc0,0x1021010100111,[.raw 2 0x1f777d5 28 0x233a233537322330032a46220821241a0816060e080d019117013102]⟩,⟨2,0x1f0704d0196be654ebbc,0x1001020110001,[.raw 2 0x1f7f5fd 16 0x13b012f012d060139012e012d020108]⟩,⟨2,0x1dc8f0ef02901bcce146,0x1101101210000,[.raw 2 0x175ddff 27 0xa3b053a0a3905350a2e052c06130211020e0a0b19150130022304]⟩,⟨2,0x10ca393626e388a1125a,0x110101020111,[.raw 2 0x35ddfd5 31 0x233b053a0535053205300f2c012a1e240a222221061d041a080e411b013702]⟩,⟨2,0x10a0b85d2f081c5bc6f0,0x110101021011,[.raw 2 0x35ddf75 14 0x131012f012d020108013b020204]⟩,⟨2,0x200b2a6abb5a6f101422,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0xba197982a5b1ae71b4a,0x1110101020011,[.raw 2 0x15ddff5 12 0x13a02240201060138020204]⟩,⟨2,0x2c1fb1311ecf633c1ea,0x1021010100110,[.raw 2 0x1f777d7 12 0x1320201040131012f012d06]⟩,⟨2,0x2f7f5dc690fa657a21c6,0x10010201111,[.raw 2 0x3df7f55 27 0x1300223040a3b053a0a3905350a2e052c06130211020e0a0b1915]⟩,⟨2,0x5320f58951434fbe0a,0x20110101100,[.raw 2 0x3fd775f 19 0x13901320131013002240223020d013a020104]⟩,⟨2,0x4c13f76424e4c0026b4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x11d6349ecd6ab3c559ca,0x10210001111,[.raw 2 0x3df7f55 25 0x130020a3b053a0a3905350a2e052c06130211020e0a0b1915]⟩,⟨2,0x1cac7a63a9bdf2c510a,0x1001100211001,[.raw 2 0x1f5fd7d 35 0x12f0201823b2d385a3502cf2d5a2c082701dc2310211c20121d1c1a24100a0d02fc1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13953.length) := [(0x98fafbbe222a495c568c,3,16),(0xada31c3808bdd45079dc,12,22),(0x14a109ccb35283ca640c,12,39),(0x42d856f345e3b5329b7a,13,47),(0x889b1f69aad378870c30,14,14),(0x36c20b790db570212dd8,14,19),(0x19a273fb142f0e5d44e9c,14,35),(0x1e36a469a34247c9f696,14,53),(0x118d028b9f105ca26f38,14,56),(0x33dab8750ee24cd4e616,15,56),(0x269f448ee8c030f4e1e4,16,17),(0x4fa8cc6693aa4c9d900,16,18),(0x473f9aebbc8f105987f4,16,22),(0x16c7af016593eb0a782c,16,31),(0x48cde4e3338212d7740,16,32),(0x484768280ea10934af48,16,36),(0x2fd1f87f719e91f3837c,16,46),(0xf9e6d77ffddae74c664,16,55),(0xd0a35305c790f45291c,16,57),(0x134233467ace0ad3beb0,17,17),(0x5a77d81d4931d1a2f38,17,19),(0xceb2ae1849f2e71642ae,17,44),(0x1c025e9aa152d8a70448,17,53),(0x5185b5a96808301ce6da,17,59),(0x11202c5ace87c2134bbc,18,29),(0xae1f9ff08d32e8a3c59e,18,49),(0x1fe11c1e6670638a517de,18,59),(0xac6d99a75c6def5e5e0,19,26),(0x179b4e8c02ca2beb1da0,19,33),(0x164de1061a042e2cadc,20,53),(0x1185539050f317201522,21,53),(0x1a55653c6fec800938e8,22,22),(0x17f2d1eb6941521e234,22,53),(0x11cf65746a2bc36364a6,22,59),(0x230aa720a1e62e402a44,23,34),(0x685b04311ef93e24a078,23,59),(0x57eac4a1fad550916b2,24,53),(0xcf4ab2edf1012b38e36,24,56),(0x412cb8aff79356eb20,25,29),(0x30e1e5210a990d1b93a0,25,47),(0x566420abcf232a88d10,26,29),(0xdc5a958517a807e2f2ca,26,59),(0x1d1fe6d7e5c02404b134,27,53),(0x4c5b3630908e5c473608,29,35),(0x2382ad3c11292e036630,29,44),(0x4c7a00e4e66c858c9b44,29,53),(0x23476f77d43a5c065a6,29,56),(0x15aa43f5147beb006d14,31,34),(0x16926a1789f90c31d81e,31,59),(0x2ff8115af5e5082f88a8,32,46),(0x74d5fba6da2e89f10610,32,47),(0x1b2f3c0ef9ccfa71df58,32,49),(0xd565739111890e05795c,33,47),(0x97c02be2ae09871cd8b0,35,48),(0x10e1a3387e55638e0332,36,39),(0xdbe965d20b347014edf,39,44),(0x1abbc4847a7b930976,39,47),(0x1081d0b46f2492a1dc12,39,57),(0x27b2830a63d41b887e5,40,56),(0x837e409241296b786d6,42,53),(0x14ae4bcffd1823c6e6b5,42,56),(0x17c9d3734d57e3210fe2,44,57),(0x26de6db24b282a130a34,46,47),(0x791c119c5b5bcecc3fc1,46,56),(0x518f99e8a788d4034531,48,56),(0x917cc97b2d9f0cf04430,49,49),(0x93fd5aa75c2b3c3cf206,50,53),(0x43ef0ade80415e49c3cf,52,52),(0x3b0dcb7e33dd08950564,53,57),(0x1aeeb6f931bcdd38c7fac,57,59)]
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
theorem conclusion : AffineWireTree.Solves t13953 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13953

namespace W113Vega13.C00.N13954
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13954
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13954.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3fdbc,0x1001120111000,[.raw 2 0x1f5f57f 28 0x3c23719347d30192f0428062702de243c1d6e18321304bf15012d02]⟩,⟨2,0x1edf2,0x120101011001,[.raw 2 0x37ddd7d 10 0x1310200040132020104]⟩,⟨2,0x226ec,0x110101020011,[.raw 2 0x35ddff5 30 0x3c390f380f360f350f300f2c01295a241021061f1e1d01a0170137020204]⟩,⟨2,0x26877,0x110121000111,[.raw 2 0x35ddfd5 21 0x1930052d192c012a0a240a1f021b0a0d3c11013702]⟩,⟨2,0x27fbc,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1e762,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,14776,0x1021010101100,[.raw 2 0x1f7775f 30 0x1320203043c390f380f360f350f300f2c01295a241021061f1e1d01a017]⟩,⟨2,9817,0x1011010201011,[.raw 2 0x1d77f75 25 0xa390f3805350a3305300a2f0a2b0a16041206102315012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13954.length) := [(2606,0,0),(5274,0,1),(5201,0,2),(4909,0,3),(5818,0,4),(4853,0,5),(5475,0,6),(5796,0,7),(6037,0,8),(5780,0,9),(5575,0,10),(5428,0,11),(5584,0,12),(0x189eb6,0,57),(2695,1,1),(5414,1,2),(5042,1,3),(5604,1,4),(5219,1,5),(5478,1,6),(5675,1,7),(5797,1,8),(5746,1,9),(5527,1,10),(5494,1,11),(0x12e0c9,1,12),(0x19bc2,1,52),(0x9dcc3,1,55),(2961,2,2),(4765,2,3),(5257,2,4),(6140,2,5),(5379,2,6),(5491,2,7),(5437,2,8),(5928,2,9),(5259,2,10),(0x7b87d4,2,11),(5888,2,12),(0x99f2f,2,53),(2267,3,3),(6195,3,4),(3987,3,5),(5423,3,6),(6134,3,7),(6651,3,8),(5988,3,9),(5713,3,10),(5198,3,11),(5615,3,12),(0x4e49e9,3,34),(0x34349,3,56),(0x41d625,3,57),(2857,4,4),(5147,4,5),(5623,4,6),(5438,4,7),(5493,4,8),(5134,4,9),(5669,4,10),(5376,4,11),(5184,4,12),(3315,5,5),(5216,5,6),(5571,5,7),(5534,5,8),(6339,5,9),(5048,5,10),(5854,5,11),(6249,5,12),(2761,6,6),(5582,6,7),(5653,6,8),(5556,6,9),(5563,6,10),(5457,6,11),(5511,6,12),(2688,7,7),(5244,7,8),(5201,7,9),(5588,7,10),(5464,7,11),(5295,7,12),(2565,8,8),(4929,8,9),(5646,8,10),(5413,8,11),(5098,8,12),(0x4b554,8,56),(2638,9,9),(5415,9,10),(5689,9,11),(5471,9,12),(2823,10,10),(5389,10,11),(5374,10,12),(2810,11,11),(5681,11,12),(0x14673f,11,17),(0x14b81f,11,22),(61072,11,26),(0x153de8,11,29),(0x9044e,11,33),(2791,12,12),(0x69539,14,52),(62481,14,54),(37884,15,47),(0x35542,16,56),(0x2991a,16,57),(3554,17,29),(0x186e6,17,44),(0x358d6,17,53),(42245,17,56),(11831,18,29),(0x39f19,18,34),(1834,18,57),(49167,19,47),(75654,19,50),(0x1ed09,19,52),(0x2596a,19,53),(23033,19,55),(0x484cd,19,57),(0x1f11a,20,53),(27791,20,56),(0x28b04,22,53),(0x109725,24,47),(67162,24,56),(0x25747,25,47),(38285,26,47),(0x499df,27,53),(21972,27,56),(0x3b965,28,53),(56165,28,56),(0x3270b,29,36),(0x7b33f,29,44),(0x34386,29,47),(0x1fec7,29,49),(94735,29,53),(15619,29,55),(0x534d9,29,56),(0x4adec,32,47),(0x4dd9b,33,47),(0x3c1ec,33,53),(35595,33,56),(0x485811,34,36),(0xce038,34,45),(0x6410a,34,52),(0x3aed9,34,53),(0x223fe,36,39),(0x101b11,36,47),(0x3a23d9,36,49),(0x2d65a,36,50),(480,39,44),(3156,39,54),(31318,40,56),(0xb02ea,43,57),(0x94e61,44,47),(0xe81c4,44,49),(9369,47,53),(0x1211a7,47,56),(0x158277,47,57),(0x10323a,48,49),(0x2bb97,48,57),(0x6b890,49,49),(38586,50,54),(0xfebf9,51,57),(70458,53,53),(0x58db8,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2537,![2,1,1,4,-1,2,0,-1,-2,-2,0,0,-1]),(432,![20,13,8,40,-10,20,5,-14,-24,-20,1,2,-11]),(87848,![4,0,-4,-1,-4,1,-2,3,-1,1,2,-1,1]),(426,![8,1,-22,22,16,-40,5,5,12,-13,12,-11,-15])]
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
theorem conclusion : AffineWireTree.Solves t13954 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13954

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve13954 : AffineWireTree.Solves t13954 goal := N13954.conclusion
theorem solve13953 : AffineWireTree.Solves t13953 goal := N13953.conclusion
theorem solve13952 : AffineWireTree.Solves t13952 goal := N13952.conclusion
theorem solve13951 : AffineWireTree.Solves t13951 goal := AffineWireTree.combine t13951 l13951 goal solve13952 solve13953
theorem solve13950 : AffineWireTree.Solves t13950 goal := N13950.conclusion
theorem solve13949 : AffineWireTree.Solves t13949 goal := N13949.conclusion
theorem solve13948 : AffineWireTree.Solves t13948 goal := N13948.conclusion
theorem solve13947 : AffineWireTree.Solves t13947 goal := AffineWireTree.combine t13947 l13947 goal solve13948 solve13949
theorem solve13946 : AffineWireTree.Solves t13946 goal := AffineWireTree.combine t13946 l13946 goal solve13947 solve13950
theorem solve13945 : AffineWireTree.Solves t13945 goal := AffineWireTree.combine t13945 l13945 goal solve13946 solve13951
theorem solve13944 : AffineWireTree.Solves t13944 goal := AffineWireTree.combine t13944 l13944 goal solve13945 solve13954
theorem solve13943 : AffineWireTree.Solves t13943 goal := N13943.conclusion
theorem solve13942 : AffineWireTree.Solves t13942 goal := N13942.conclusion
theorem solve13941 : AffineWireTree.Solves t13941 goal := N13941.conclusion
theorem solve13940 : AffineWireTree.Solves t13940 goal := N13940.conclusion
theorem solve13939 : AffineWireTree.Solves t13939 goal := AffineWireTree.combine t13939 l13939 goal solve13940 solve13941
theorem solve13938 : AffineWireTree.Solves t13938 goal := N13938.conclusion
theorem solve13937 : AffineWireTree.Solves t13937 goal := AffineWireTree.combine t13937 l13937 goal solve13938 solve13939
theorem solve13936 : AffineWireTree.Solves t13936 goal := AffineWireTree.combine t13936 l13936 goal solve13937 solve13942
theorem solve13935 : AffineWireTree.Solves t13935 goal := N13935.conclusion
theorem solve13934 : AffineWireTree.Solves t13934 goal := AffineWireTree.combine t13934 l13934 goal solve13935 solve13936
theorem solve13933 : AffineWireTree.Solves t13933 goal := AffineWireTree.combine t13933 l13933 goal solve13934 solve13943
theorem solve13932 : AffineWireTree.Solves t13932 goal := AffineWireTree.combine t13932 l13932 goal solve13933 solve13944
theorem solve13931 : AffineWireTree.Solves t13931 goal := N13931.conclusion
theorem solve13930 : AffineWireTree.Solves t13930 goal := N13930.conclusion
theorem solve13929 : AffineWireTree.Solves t13929 goal := AffineWireTree.combine t13929 l13929 goal solve13930 solve13931
theorem solve13928 : AffineWireTree.Solves t13928 goal := N13928.conclusion
theorem solve13927 : AffineWireTree.Solves t13927 goal := N13927.conclusion
theorem solve13926 : AffineWireTree.Solves t13926 goal := AffineWireTree.combine t13926 l13926 goal solve13927 solve13928
theorem solve13925 : AffineWireTree.Solves t13925 goal := AffineWireTree.combine t13925 l13925 goal solve13926 solve13929
theorem solve13924 : AffineWireTree.Solves t13924 goal := N13924.conclusion
theorem solve13923 : AffineWireTree.Solves t13923 goal := N13923.conclusion
theorem solve13922 : AffineWireTree.Solves t13922 goal := N13922.conclusion
theorem solve13921 : AffineWireTree.Solves t13921 goal := AffineWireTree.combine t13921 l13921 goal solve13922 solve13923
theorem solve13920 : AffineWireTree.Solves t13920 goal := AffineWireTree.combine t13920 l13920 goal solve13921 solve13924
theorem solve13919 : AffineWireTree.Solves t13919 goal := N13919.conclusion
theorem solve13918 : AffineWireTree.Solves t13918 goal := AffineWireTree.combine t13918 l13918 goal solve13919 solve13920
theorem solve13917 : AffineWireTree.Solves t13917 goal := AffineWireTree.combine t13917 l13917 goal solve13918 solve13925
theorem solve13916 : AffineWireTree.Solves t13916 goal := AffineWireTree.combine t13916 l13916 goal solve13917 solve13932
theorem solve13915 : AffineWireTree.Solves t13915 goal := N13915.conclusion
theorem solve13914 : AffineWireTree.Solves t13914 goal := N13914.conclusion
theorem solve13913 : AffineWireTree.Solves t13913 goal := N13913.conclusion
theorem solve13912 : AffineWireTree.Solves t13912 goal := AffineWireTree.combine t13912 l13912 goal solve13913 solve13914
theorem solve13911 : AffineWireTree.Solves t13911 goal := N13911.conclusion
theorem solve13910 : AffineWireTree.Solves t13910 goal := AffineWireTree.combine t13910 l13910 goal solve13911 solve13912
theorem solve13909 : AffineWireTree.Solves t13909 goal := N13909.conclusion
theorem solve13908 : AffineWireTree.Solves t13908 goal := AffineWireTree.combine t13908 l13908 goal solve13909 solve13910
theorem solve13907 : AffineWireTree.Solves t13907 goal := AffineWireTree.combine t13907 l13907 goal solve13908 solve13915
theorem solve13906 : AffineWireTree.Solves t13906 goal := N13906.conclusion
theorem solve13905 : AffineWireTree.Solves t13905 goal := N13905.conclusion
theorem solve13904 : AffineWireTree.Solves t13904 goal := N13904.conclusion
theorem solve13903 : AffineWireTree.Solves t13903 goal := N13903.conclusion
theorem solve13902 : AffineWireTree.Solves t13902 goal := AffineWireTree.combine t13902 l13902 goal solve13903 solve13904
theorem solve13901 : AffineWireTree.Solves t13901 goal := AffineWireTree.combine t13901 l13901 goal solve13902 solve13905
theorem solve13900 : AffineWireTree.Solves t13900 goal := N13900.conclusion
theorem solve13899 : AffineWireTree.Solves t13899 goal := N13899.conclusion
theorem solve13898 : AffineWireTree.Solves t13898 goal := AffineWireTree.combine t13898 l13898 goal solve13899 solve13900
theorem solve13897 : AffineWireTree.Solves t13897 goal := AffineWireTree.combine t13897 l13897 goal solve13898 solve13901
theorem solve13896 : AffineWireTree.Solves t13896 goal := N13896.conclusion
theorem solve13895 : AffineWireTree.Solves t13895 goal := AffineWireTree.combine t13895 l13895 goal solve13896 solve13897
theorem solve13894 : AffineWireTree.Solves t13894 goal := AffineWireTree.combine t13894 l13894 goal solve13895 solve13906
theorem solve13893 : AffineWireTree.Solves t13893 goal := AffineWireTree.combine t13893 l13893 goal solve13894 solve13907
theorem solve13892 : AffineWireTree.Solves t13892 goal := AffineWireTree.combine t13892 l13892 goal solve13893 solve13916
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
    have v13701 : Valid t13701 x := by
      refine push_valid 38 t12107 ⟨negLinear l12107, true⟩ x v12107 ?_
      change 0 < evalLinear (negLinear l12107) x
      rw [evalLinear_neg, e12107]
      exact neg_pos.mpr (hneg 4775 (by decide))
    have e13701 : evalLinear l13701 x = signedMass w 2395 := eval_mask w 2395 l13701 (by decide +kernel)
    have v13775 : Valid t13775 x := by
      refine push_valid 38 t13701 ⟨negLinear l13701, true⟩ x v13701 ?_
      change 0 < evalLinear (negLinear l13701) x
      rw [evalLinear_neg, e13701]
      exact neg_pos.mpr (hneg 2395 (by decide))
    have e13775 : evalLinear l13775 x = signedMass w 4412 := eval_mask w 4412 l13775 (by decide +kernel)
    have v13791 : Valid t13791 x := by
      refine push_valid 38 t13775 ⟨negLinear l13775, true⟩ x v13775 ?_
      change 0 < evalLinear (negLinear l13775) x
      rw [evalLinear_neg, e13775]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e13791 : evalLinear l13791 x = signedMass w 4414 := eval_mask w 4414 l13791 (by decide +kernel)
    have v13891 : Valid t13891 x := by
      refine push_valid 38 t13791 ⟨negLinear l13791, true⟩ x v13791 ?_
      change 0 < evalLinear (negLinear l13791) x
      rw [evalLinear_neg, e13791]
      exact neg_pos.mpr (hneg 4414 (by decide))
    have e13891 : evalLinear l13891 x = signedMass w 1378 := eval_mask w 1378 l13891 (by decide +kernel)
    have v13892 : Valid t13892 x := by
      refine push_valid 38 t13891 ⟨l13891, false⟩ x v13891 ?_
      change 0 ≤ evalLinear l13891 x
      rw [e13891]
      exact hpos 1378 (by decide)
    exact solve13892 x (fun j => hw.nonneg _) (weights_mass w hw) v13892
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := W113Vega13.PhysicalCase.solution
