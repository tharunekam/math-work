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
def t13955 := AffineClosure.negative t13891 l13891
def l13955 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,1,-1,-1,1,-1]
def t13956 := AffineClosure.positive t13955 l13955
def l13956 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t13957 := AffineClosure.positive t13956 l13956
def l13957 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t13958 := AffineClosure.positive t13957 l13957
def l13958 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t13959 := AffineClosure.positive t13958 l13958
def t13960 := AffineClosure.negative t13958 l13958
def l13960 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t13961 := AffineClosure.positive t13960 l13960
def l13961 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t13962 := AffineClosure.positive t13961 l13961
def t13963 := AffineClosure.negative t13961 l13961
def l13963 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t13964 := AffineClosure.positive t13963 l13963
def l13964 : Linear 13 := ![-1,-1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t13965 := AffineClosure.positive t13964 l13964
def t13966 := AffineClosure.negative t13964 l13964
def t13967 := AffineClosure.negative t13963 l13963
def l13967 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t13968 := AffineClosure.positive t13967 l13967
def t13969 := AffineClosure.negative t13967 l13967
def t13970 := AffineClosure.negative t13960 l13960
def t13971 := AffineClosure.negative t13957 l13957
def l13971 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t13972 := AffineClosure.positive t13971 l13971
def t13973 := AffineClosure.negative t13971 l13971
def t13974 := AffineClosure.negative t13956 l13956
def l13974 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t13975 := AffineClosure.positive t13974 l13974
def l13975 : Linear 13 := ![1,-1,1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t13976 := AffineClosure.positive t13975 l13975
def t13977 := AffineClosure.negative t13975 l13975
def l13977 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t13978 := AffineClosure.positive t13977 l13977
def t13979 := AffineClosure.negative t13977 l13977
def t13980 := AffineClosure.negative t13974 l13974
def l13980 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t13981 := AffineClosure.positive t13980 l13980
def t13982 := AffineClosure.negative t13980 l13980
def l13982 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t13983 := AffineClosure.positive t13982 l13982
def l13983 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t13984 := AffineClosure.positive t13983 l13983
def t13985 := AffineClosure.negative t13983 l13983
def t13986 := AffineClosure.negative t13982 l13982
def t13987 := AffineClosure.negative t13955 l13955
def l13987 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,1,-1,1,-1,-1]
def t13988 := AffineClosure.positive t13987 l13987
def l13988 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t13989 := AffineClosure.positive t13988 l13988
def l13989 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,1,1,1,-1]
def t13990 := AffineClosure.positive t13989 l13989
def l13990 : Linear 13 := ![-1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t13991 := AffineClosure.positive t13990 l13990
def l13991 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t13992 := AffineClosure.positive t13991 l13991
def t13993 := AffineClosure.negative t13991 l13991
def l13993 : Linear 13 := ![-1,-1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t13994 := AffineClosure.positive t13993 l13993
def t13995 := AffineClosure.negative t13993 l13993
def t13996 := AffineClosure.negative t13990 l13990
def l13996 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t13997 := AffineClosure.positive t13996 l13996
def l13997 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t13998 := AffineClosure.positive t13997 l13997
def t13999 := AffineClosure.negative t13997 l13997
def t14000 := AffineClosure.negative t13996 l13996
def l14000 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t14001 := AffineClosure.positive t14000 l14000
def t14002 := AffineClosure.negative t14000 l14000
def l14002 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t14003 := AffineClosure.positive t14002 l14002
def l14003 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t14004 := AffineClosure.positive t14003 l14003
def t14005 := AffineClosure.negative t14003 l14003
def t14006 := AffineClosure.negative t14002 l14002
def l14006 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t14007 := AffineClosure.positive t14006 l14006
def t14008 := AffineClosure.negative t14006 l14006
def l14008 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t14009 := AffineClosure.positive t14008 l14008
def t14010 := AffineClosure.negative t14008 l14008
def t14011 := AffineClosure.negative t13989 l13989
def t14012 := AffineClosure.negative t13988 l13988
def l14012 : Linear 13 := ![-1,-1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t14013 := AffineClosure.positive t14012 l14012
def l14013 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t14014 := AffineClosure.positive t14013 l14013
def t14015 := AffineClosure.negative t14013 l14013
def t14016 := AffineClosure.negative t14012 l14012
def l14016 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t14017 := AffineClosure.positive t14016 l14016
def l14017 : Linear 13 := ![-1,-1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t14018 := AffineClosure.positive t14017 l14017
def l14018 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t14019 := AffineClosure.positive t14018 l14018
def l14019 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t14020 := AffineClosure.positive t14019 l14019
def t14021 := AffineClosure.negative t14019 l14019
def l14021 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t14022 := AffineClosure.positive t14021 l14021
def l14022 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t14023 := AffineClosure.positive t14022 l14022
def t14024 := AffineClosure.negative t14022 l14022
def l14024 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t14025 := AffineClosure.positive t14024 l14024
def t14026 := AffineClosure.negative t14024 l14024
def t14027 := AffineClosure.negative t14021 l14021
def t14028 := AffineClosure.negative t14018 l14018
def t14029 := AffineClosure.negative t14017 l14017
def l14029 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,1,1,1,-1]
def t14030 := AffineClosure.positive t14029 l14029
def l14030 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,1,-1,-1,1]
def t14031 := AffineClosure.positive t14030 l14030
def l14031 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t14032 := AffineClosure.positive t14031 l14031
def l14032 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t14033 := AffineClosure.positive t14032 l14032
def t14034 := AffineClosure.negative t14032 l14032
def l14034 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t14035 := AffineClosure.positive t14034 l14034
def t14036 := AffineClosure.negative t14034 l14034
def t14037 := AffineClosure.negative t14031 l14031
def t14038 := AffineClosure.negative t14030 l14030
def l14038 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t14039 := AffineClosure.positive t14038 l14038
def t14040 := AffineClosure.negative t14038 l14038
def t14041 := AffineClosure.negative t14029 l14029
def l14041 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t14042 := AffineClosure.positive t14041 l14041
def t14043 := AffineClosure.negative t14041 l14041
def t14044 := AffineClosure.negative t14016 l14016
def l14044 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t14045 := AffineClosure.positive t14044 l14044
def t14046 := AffineClosure.negative t14044 l14044
def t14047 := AffineClosure.negative t13987 l13987
def l14047 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t14048 := AffineClosure.positive t14047 l14047
def l14048 : Linear 13 := ![-1,-1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t14049 := AffineClosure.positive t14048 l14048
def t14050 := AffineClosure.negative t14048 l14048
def l14050 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t14051 := AffineClosure.positive t14050 l14050
def t14052 := AffineClosure.negative t14050 l14050
def t14053 := AffineClosure.negative t14047 l14047
def l14053 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t14054 := AffineClosure.positive t14053 l14053
def l14054 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t14055 := AffineClosure.positive t14054 l14054
def t14056 := AffineClosure.negative t14054 l14054
def l14056 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t14057 := AffineClosure.positive t14056 l14056
def l14057 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t14058 := AffineClosure.positive t14057 l14057
def t14059 := AffineClosure.negative t14057 l14057
def t14060 := AffineClosure.negative t14056 l14056
def l14060 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,1,1,1,-1]
def t14061 := AffineClosure.positive t14060 l14060
def t14062 := AffineClosure.negative t14060 l14060
def t14063 := AffineClosure.negative t14053 l14053
end W113Vega13.C00

namespace W113Vega13.C00.N13959
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13959
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13959.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4541448098df6e38ec,0x110101021000,[.raw 2 0x35ddf7f 28 0x131022339193823320530232c01290e1d321a0e190c180213018217]⟩,⟨2,0xbc9bb118d3fef3c42c,0x120101011000,[.raw 2 0x37ddd7f 27 0x13102053919382332053001290a22021d0c1a0c16041502134b17]⟩,⟨2,0x1de5344634ee30f332,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2c625b0f8584386a1a,0x1011010201011,[.raw 2 0x1d77f75 10 0x12b0222020306012c02]⟩,⟨2,0x9ac234dbf6ab332312,0x110021000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x171b4e18994f0aa71c,0x120100111100,[.raw 2 0x37df55f 10 0x1310222020206012b02]⟩,⟨2,0x3891888505422811b8,0x120101010011,[.raw 2 0x37dddf5 23 0x53905380a310a240a220221041d041914110132020304]⟩,⟨2,0x786258b7247a9d834,0x1001010120111,[.raw 2 0x1f777d5 28 0x2339193823320530232c01290e1d321a0e190c180213018217013102]⟩,⟨2,0x3c0f438fc0ddf15054,0x1021010101100,[.raw 2 0x1f7775f 23 0x132020304053905380a310a240a220221041d04191411]⟩,⟨2,0x3d72e5f83871fb3f0,0x120011000011,[.raw 2 0x37f5ff5 19 0x1370219320a310f2f0621021802111e01140f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13959.length) := [(0x17eb793db8892d72fa0,3,57),(0x2d3587606da09e1ca0,14,19),(0x9fd9885b714016db54,14,55),(0x2ce3ae96faec6de1b4,14,57),(0xd6aae29249af3a3532,15,49),(0x2d64c631bd0d279210,15,54),(0xb2e905edc0a03a42ec,16,54),(0x47e23865dfb785e094,17,19),(0x1ba205b3408c2f6578,17,29),(0x13bce3b2951de989050,17,34),(0x13cb0be1798e37d47a,17,56),(0x9b9c575e341cdd5fe8,17,57),(0x96933eea2948eb5298,18,55),(0x4ebd03b4e17a886ac,19,26),(0x1350dca601837e570,19,43),(0x73b30f62b39bda254,19,52),(0x7398ff32f858339494,20,54),(0x581ef5512d7ca5b60,21,47),(0xff7c0eec731c29546c,21,56),(0x36f4980d12a056e2ca0,22,34),(0x8275d4511e93fade4,22,39),(0x10bca5c3afab3d6f490,22,47),(0x880dd4f77f71a7687e,22,50),(0xf39e18251051cedf48,22,54),(0x54064c74ad3cb14d2e,22,56),(0xde06e0d85a005dd5ec,22,57),(0x2f282196e43c02d030,24,24),(0x15323078a27cdf79b0,24,29),(0xe9995e92dc14cbdc74,24,36),(0xad28254eec87a819d0,24,47),(0x6adc3755438f545a6e,24,48),(0x1983336a3869e59060,25,29),(0x51105c7e55db175a44,25,44),(0x28ce563e80b1c8f556,25,52),(0xed46eab16d3022a2ae,25,54),(0x2a5c687a115d759a8,26,29),(0xe50babe300e26a816,26,44),(0x23bd89e7b52d98ff50,26,47),(0x930cd3358894e3c018,26,54),(0x3c4dc9a77a1bc1d730,26,57),(0xdb045401b58c29f64,27,47),(0xaa7a86b1820440fae,28,49),(0x579b54cd7bd1aa628,29,29),(0xc87bbaea9e98b41c7c,29,49),(0x106b6c92087c34124c,29,52),(0x1ed5ce988741c94c0e8,29,54),(0x16f46e4b2137a762ec,31,47),(0x61c7d2aa755f13a76,32,47),(0xb0d809dcdac1dcb322,32,54),(0xbca62da4cccdc65690,32,55),(0x64d5d00df3d5c8bc7a,32,56),(0x9d609d052bbb25574c,33,34),(0x143e3f32f09aed03ae2,33,49),(0xb77725e7e9931a13d2,33,57),(0x3f059a15a6a10e7113e,34,49),(0xe7915be1e1afe0938e,34,52),(0xc5dbbe21e4106ef34,35,39),(0x771f97e30b3a2787e0,36,48),(0x968a791ab328d17870,36,52),(0xfbeac8b10516db589,38,47),(0x25fbe7403405a9e9d8,39,50),(0xcc853c8059f547db1,39,56),(0x5639fdfbdca6c6c39,40,55),(0x23259477aa87350d,41,52),(0x9dddea50180456b12,42,43),(0x2278c786eba54c7bb,42,50),(0x91af2b03317a60e1e8,43,43),(0x9f90fc6b611a97dcc2,43,50),(0x91af2b03317a60e1e8,43,57),(0x11a7298d022b79fe2d9,44,44),(0x1783c5aee6fe0b521c,44,53),(0x6ccc4a499eb07bb77e,46,55),(0x59f028a4dd62d10f09,48,49),(0x7848c61df66cb30b43,48,50),(0x404d1cedd7a426f403,49,49),(0x5149d0fe56c3e34f98,50,52),(0x410bf1dafcb42b3237,50,54),(0x91a64259d3252665f7,52,55),(0xdaa3174734c58a7722,52,56),(0x5ec49e05ff45a64c6,53,55),(0x30bbcd7c850fd703b27,54,57)]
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
theorem conclusion : AffineWireTree.Solves t13959 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13959

namespace W113Vega13.C00.N13962
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13962
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13962.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0xcf1c77465033d72892b08,0x110201000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x1258491dc186cc032baf5a,0x110101021000,[.raw 2 0x35ddf7f 17 0x131020a3b0532052c061a0218020d0a0d]⟩,⟨2,0x8538b9e6f6e34becf98be,0x120101011000,[.raw 2 0x37ddd7f 17 0x13102053b19381e3201290c1a0a16370d]⟩,⟨2,0x3f718271b86135d1994998,0x120101000011,[.raw 2 0x37ddff5 19 0x13b02053205310220021a02180216020d0a0f]⟩,⟨2,0x1e0a158ad00c7ea9e08a4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x3dec95881c7699f095938a,0x110021000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x74436d716b5335c4bb9a0,0x110012000011,[.raw 2 0x35f7ff5 10 0x137020139020c020206]⟩,⟨2,0x1b7fecfc00551b4f21f8c4,0x110201011000,[.raw 2 0x35fdd7f 25 0x131024b3b0a361932052c012a181a161802130211020e3215]⟩,⟨2,0xa23be96c64c1cb0d016f2,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020c04012d02]⟩,⟨2,0x40e074eda479ae9dc013c,0x11012001011,[.raw 2 0x3d77f75 12 0x13a0139013706012c020c04]⟩,⟨2,0x10a7ebe21f8c8ef3539c1a,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0x3d7d9ee03e2d42b56282,0x1011010001112,[.raw 2 0x1d77f57 10 0x13a020137012f012c06]⟩,⟨2,0x12f9baa8ffa986685c6fe,0x1011010001211,[.raw 2 0x1d77f75 6 0x13a02012c02]⟩,⟨2,0x9b69021c38d9d90b2b088,0x120100111100,[.raw 2 0x37df55f 10 0x1310222020206012b02]⟩,⟨2,0x8429683d01bf3a2301786,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201310222020206]⟩,⟨2,0x25fee97e257be0c6ad44c,0x1001010120111,[.raw 2 0x1f777d5 17 0xa3b0532052c061a0218020d0a0d013102]⟩,⟨2,0xc7995491355d253bb06f0,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0xad0b4788a0e61299cc20c,0x1021010100011,[.raw 2 0x1f777f5 10 0x12b0222040131020204]⟩,⟨2,0x216af789a4337bbf29df4,0x1010210100110,[.raw 2 0x1df77d7 14 0x1320224020106013b0139013506]⟩,⟨2,0xbabb818f64443d08dcf1c,0x1001210100111,[.raw 2 0x1f777d5 25 0x4b3b0a361932052c012a181a161802130211020e3215013102]⟩,⟨2,0xacd80b69a5c21b0ad7d52,0x100101110002,[.raw 2 0x37dd5ff 10 0x137012f012c06013a02]⟩,⟨2,0x272b9587ede658e461720,0x120101110000,[.raw 2 0x37dd5ff 21 0x1e3b1e323c311e2c01293c220a200c195511013a02]⟩,⟨2,0x4c933e208b1c59b9e1e8,0x1021100111100,[.raw 2 0x1f5f55f 19 0x19320a310f2f0621021802111e01140f013702]⟩,⟨2,0x3178498144bde6d7a93a,0x1010110200110,[.raw 2 0x1dd7fd7 16 0x1320224020106013b01390135022308]⟩,⟨2,0x9c178884bc8dc5a76d24,0x1112010000101,[.raw 2 0x15f7fdd 12 0x13b01350132060139020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13962.length) := [(0x1414f15358cd25069f1bf4,13,18),(0x3be41c40596fe278e09e44,13,26),(0x2a459c355335d9df764ae,13,39),(0x11e197c2a89c312047712c,13,54),(0x2aee4a943afd4be10c9984,14,14),(0x397453557a93c4aaa7390,14,19),(0x24e992cceb0eb1f14f94c,14,25),(0x5b2b6c47f39b629545b48,14,33),(0x34cefbacf74a02ba954e,15,39),(0x13f2cf06fcb7a83a8d05b8,16,22),(0x14b43de759761e3558f258,16,26),(0x1170ff9409ceaf7a06954c,16,33),(0x9ed980e14cc23e361130,16,39),(0x2b809456d0b86f16f4d8a,16,46),(0xb2e807c27637d4ec71078,16,53),(0x19c6df13ab8b05452ee0d8,17,19),(0x13913da63e52217d45788,18,19),(0x119b9723656fb6d8264e10,19,25),(0x736db18b5c243c3e7d014,22,22),(0x1a5397d152631e4e10948,22,26),(0x1631bf3405f93aad6e2450,22,53),(0x710948f363ace37fe95410,23,50),(0x4f337aa9bee3206a1bd220,24,24),(0x97335a8fa42389123ddc,24,25),(0xa18fc155995d90a15d4e,24,40),(0x58ab17af51644183c43584,24,50),(0x756f438354eb7d34bf64c,24,57),(0xaf5c2ba31a518c44a6fd8,25,29),(0x293c14f76f79781ddd1b0,25,42),(0x8220ad18fb4b87281eec4,25,53),(0x1db6cbf0df9a79e10ffa58,26,26),(0x3b4d0fa28ffceca0482ac,26,28),(0x1ccf3b0c02d73dc45e774,26,39),(0x4ec7d68008fbffd0ffb1e,26,40),(0xef544247be2b31dd42f6a,27,50),(0x294cf093108bc22af0759e,27,55),(0x17cd9225326fba2accc42,29,39),(0x7b9641596448fba4dc83a,29,52),(0x133a7f8e0f06bd2eaeed84,29,55),(0x3a2e4fd02dff241ba679ea,32,44),(0x314685c9936dc4e8e49e2a,33,55),(0xab2557ada7639b0a3df82,34,38),(0x83fc74ed6f48b476c7266,34,39),(0xd34297fe9409e2063c19e,34,40),(0x7955e5d0f9d683d0f65c2,35,42),(0x6b224f82b50fb3ffb0ad6,36,38),(0x7c14638794d78bf97b7d8,36,39),(0x97f084a7d502a475397f0,38,49),(0x7c40875226149810d164,38,50),(0x509a611edeb005dd45fc9,38,55),(0x1405bf8427e87fc0341be4,38,59),(0x8aa6fa7ab54a1038e21,39,46),(0xc7884cc2b680f088da1b9,39,50),(0x9221d0cedd4f4397971c,39,53),(0xca74a1b9a037720b0b5,39,59),(0x7ec8fd73a5e36705cf8fb,40,49),(0x14755fc13b824348977c7,40,53),(0x32f883bb3801309b9ea83,40,58),(0x7b7a96fde1413cb4eee0a,40,59),(0x270c721458abd8eb8dbad,41,50),(0x1d2e22b17f19fc317fd9c,41,53),(0x3ebb2c4c84709767b8d42,41,55),(0x2a30d90e27d73f62143ba,41,57),(0x1768efe14bda8910ee89d,42,49),(0x1341fccb36ebf4f034687,42,50),(0x23d0271d8e3286c31c32a,42,55),(0x14d2f51b8913a42d78210,42,59)]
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
theorem conclusion : AffineWireTree.Solves t13962 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13962

namespace W113Vega13.C00.N13965
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13965
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13965.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xdbe2190668b314b38e2a,0x120101011000,[.raw 2 0x37ddd7f 21 0x13102053a1e381e3201290a220a1a02190a163c11]⟩,⟨2,0x96a6f8ac395f72d64b8,0x110201000111,[.raw 2 0x35fdfd5 32 0x138022d3d5a3c2d394b37233637325a2f2d2e02291424041d4818081301fa1b]⟩,⟨2,0x28907abf552ab32b75e8,0x110101000211,[.raw 2 0x35ddff5 6 0x13802013b02]⟩,⟨2,0x268b6cb982e35d6d5c42,0x110101000121,[.raw 2 0x35ddfdd 6 0x13802013c02]⟩,⟨2,0x3c53f6368059fc2dded0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1fc9a063bede059ab200,0x1021010111000,[.raw 2 0x1f7757f 30 0x6e3c3c3701c33201dc313c2f02280a1d2c1a0a1914160a0f01f517013802]⟩,⟨2,0x1c902d816d694af31de6,0x110120001110,[.raw 2 0x35dff57 18 0x13d013c013806013b0137012f012c012b0a]⟩,⟨2,0x11d8297ae61b3edab84c,0x1011010001112,[.raw 2 0x1d77f57 10 0x13a020137012f012c06]⟩,⟨2,0xaf8e9526260dadf4968,0x120101011001,[.raw 2 0x37ddd7d 14 0x131012f012d06013c0138013206]⟩,⟨2,0x1325d53df6eb921f20ec,0x1011010001211,[.raw 2 0x1d77f75 6 0x13a02012c02]⟩,⟨2,0x5adbff39d7a2b241d3e,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x86c8e90c6460b949972,0x110120001100,[.raw 2 0x35dff5f 22 0x13d02012a01290128012701261421141a461901af11]⟩,⟨2,0x408fcee0589fed5db5c0,0x110210001100,[.raw 2 0x35f7f5f 23 0x13d020a3c0539193805320a2f052e0619021802131413]⟩,⟨2,0x20f72cc8cad7964592c8,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020139020c04]⟩,⟨2,0xbc473e28d14211289d8,0x1102111000,[.raw 2 0x3f5f57f 8 0x13902012d020c04]⟩,⟨2,0xa6ca393218f11a85b50,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020c04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13965.length) := [(0x9fa875c90c2d9cf14bec,12,14),(0x66ca6e9e6a8551f405cc,12,18),(0xb89a0fcc5f441982640,12,39),(0x9c8e1ba160ff9087c02,13,54),(0x3e34e66e890a8e24fa42,14,56),(0x1f4f2979b9025719a68,14,60),(0x1558ccd65b2f2ac0d27fe,15,49),(0x106318db57072db621f8,15,56),(0x7312f57dae0692c7c780,16,54),(0x7483ebf7a970b6be940,16,56),(0x3e959ab2c76400cfed5e,16,58),(0x2f19bcbf1559a7f7fe6,16,61),(0x2b8c6b10e4dc93c264bc,17,19),(0x650ffa46fa05d4411b10,17,29),(0x20aa2b0913085622dfc18,17,34),(0x124daa0a3f571a76f0f4c,17,56),(0x1661329437a924f56e58a,17,60),(0x3d839eb4d989fa179914,19,35),(0xb7711b1045be49e5852,19,49),(0x62bba303c8b27c137b3c,19,58),(0x264cb9d87a722bd8ff28,20,55),(0x3644fd0a7c11abb04d834,22,34),(0x837014d22ba978afcd14,22,47),(0xf0b8a425afbe23f74932,22,55),(0x765ddb5472043e4b52ae,22,61),(0x7c87fb1eb815dc65e4e2,24,50),(0xc97c5dff0f5e4fd87466,24,61),(0x3487d0d584bda14a01a,25,49),(0x486bf08acd668e5c316,26,39),(0x69dfbb910af81afed72a,26,46),(0x15e3350aa3b5381f0b52,26,61),(0x35a56df2878cc4a313bc,28,55),(0xf9ee122711db7c067df0,29,35),(0xd85fcb9097a21c74ae7e,29,49),(0xea3959d6c2c671d69684,29,54),(0x77fcf5a7de3a79f97a32,29,57),(0x696e6a38c538326e29e,31,61),(0xabd6155b214738a36db0,32,34),(0x33521f02a7ee018b1044,32,36),(0xeada5114b907bc32de,33,46),(0x5e926def490326bb87e2,33,49),(0xeb4f309533d614cfd9f0,33,56),(0x11514cd852afffabafb10,33,60),(0xf978ba856de5addda96a,33,61),(0xff4a212fd3eb06b8e56,34,39),(0x1cdf0d75d58395be478a2,34,54),(0x40e8c448ae99ee0f0704,34,57),(0x1d308c80d041f10407e6,36,39),(0x257f0cc47572461df62fa,36,57),(0x1ca90519ecdacd87c6b,39,44),(0x2b97dfd97df8c326b5de,39,50),(0xa8f7e91a0653aee6dc3,39,53),(0x12db3c3c7b6696a78aa,39,56),(0x483b3dfc196db9f546a,40,55),(0x3b80a773f88a861f,41,49),(0x1245b57c5f81faefa66a,41,55),(0x7c0cbce8e1b69010ebe,42,50),(0x25e119121b83118c7a01,42,56),(0x12d62c71ca94e8350704a,43,43),(0x4f51a1292c03f2f1f94f,43,50),(0x2c994728da75e90a88350,44,49),(0x16381d1b55487dd6675d9,46,47),(0x19185ca67bf6f4c8c3c3,46,53),(0x92ae8b4fc6f74f8615ad,46,54),(0xe74cb2533749ee8b4d8c,47,47),(0x1c568785acca9de94f028,48,55),(0x26b8ed5552f3e55faecb,48,61),(0x1c7e7934e1c3f77fde78c,50,54),(0x10ef54b7a430505cb99c8,50,57),(0x58df0fe64c6247fbdc8a,53,53),(0x27046a7e2619ab8ea018,53,58),(0xa124c18199f63b2bae8d,53,60),(0x612db4870c55e31ceabb,53,61),(0x151442a21f0f07036a0e,55,60),(0x142128ab40290f7f9509b,58,61),(0x68fc5b80c02cc5ed3c82,60,60)]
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
theorem conclusion : AffineWireTree.Solves t13965 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13965

namespace W113Vega13.C00.N13966
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13966
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13966.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x12513603,0x120101011000,[.raw 2 0x37ddd7f 32 0x13102323d323a02f738193703a9321930012a0e29642201961a01821606b917]⟩,⟨2,0x1c1c34c,0x110101000211,[.raw 2 0x35ddff5 6 0x13802013b02]⟩,⟨2,0x8865d05,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xce94b8,0x1001210111000,[.raw 2 0x1f7757f 27 0x2d3c0f37283632322d312d2f01290a24021d241804137d17013802]⟩,⟨2,0x47a5e33,0x1001010111200,[.raw 2 0x1f7757f 6 0x13b02013802]⟩,⟨2,0x8abcd0,0x1001010111002,[.raw 2 0x1f7757f 10 0x13b0137012f06013802]⟩,⟨2,0x4e28b8,0x1001102111100,[.raw 2 0x1f5f55f 10 0x139020c020206013702]⟩,⟨2,0x3441030,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020c04012d02]⟩,⟨2,0x1c1a5d5,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x424f91b,0x120101011001,[.raw 2 0x37ddd7d 14 0x131012f012d06013c0138013206]⟩,⟨2,0x38e42f8,0x111021000011,[.raw 2 0x357dff5 8 0x13302013b022404]⟩,⟨2,0x2fb3a96,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013902]⟩,⟨2,0x7901a13,0x110110201100,[.raw 2 0x35d7f5f 27 0x538053732361935413228311e30142c012778220c205517013d02]⟩,⟨2,0x10a1112,0x100120111100,[.raw 2 0x37df55f 21 0x13c01360135013201310130022c02220211012b02]⟩,⟨2,0x914366,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b022404013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13966.length) := [(0xacacb,0,0),(0x159127,0,1),(0x1596d7,0,2),(0x159829,0,3),(0x1596ab,0,4),(0x158fee,0,5),(0x1591e4,0,6),(0x158f4e,0,7),(0x15957a,0,8),(0x1596b5,0,9),(0x159414,0,10),(0x159862,0,11),(0x15984f,0,12),(0xac967,1,1),(0x159310,1,2),(0x159498,1,3),(0x15953e,1,4),(0x1595f3,1,5),(0x1593a7,1,6),(0x1591f9,1,7),(0x15954d,1,8),(0x1590f8,1,9),(0x1594ab,1,10),(0x15949f,1,11),(0x159382,1,12),(0xc01adad1,1,54),(0xacad6,2,2),(0x1593f5,2,3),(0x15937b,2,4),(0x1593fe,2,5),(0x15922e,2,6),(0x1592e4,2,7),(0x1593ed,2,8),(0x15956b,2,9),(0x15924f,2,10),(0x159492,2,11),(0x1595a6,2,12),(0xacaef,3,3),(0x159393,3,4),(0x15909e,3,5),(0x15921d,3,6),(0x159579,3,7),(0x1590e7,3,8),(0x159585,3,9),(0x1592f7,3,10),(0x1596a0,3,11),(0x1595a9,3,12),(0x160fa07b,3,29),(0x2c008b679,3,34),(0xac70c,4,4),(0x15929e,4,5),(0x159115,4,6),(0x159a68,4,7),(0x159037,4,8),(0x1591be,4,9),(0x159725,4,10),(0x159203,4,11),(0x1594bf,4,12),(0xacec9,5,5),(0x15923b,5,6),(0x159360,5,7),(0x159593,5,8),(0x158ec1,5,9),(0x15920c,5,10),(0x1591c3,5,11),(0x158ea0,5,12),(0xacab0,6,6),(0x15976b,6,7),(0x15931b,6,8),(0x159284,6,9),(0x15973a,6,10),(0x158fc8,6,11),(0x15942e,6,12),(0xac6af,7,7),(0x15970a,7,8),(0x1594e6,7,9),(0x159196,7,10),(0x1596c1,7,11),(0x159162,7,12),(0xac932,8,8),(0x159347,8,9),(0x1593be,8,10),(0x159082,8,11),(0x1593df,8,12),(0xacb37,9,9),(0x1596e7,9,10),(0x1593bf,9,11),(0x159889,9,12),(0xac83b,10,10),(0x1594c4,10,11),(0x159287,10,12),(0xacb85,11,11),(0x159624,11,12),(0x28e658d,11,56),(0x81e0e3f,11,58),(0xacdf4,12,12),(0x1e33458f,12,54),(0x6587ce2,15,56),(0x3899a89,16,49),(0x3ff8c4a,16,56),(0x16f343ff,16,58),(0x4f7f9d7,17,29),(0x22827828,24,49),(0x67de2f1,24,55),(0x10c3e9ab,26,54),(0x2d9f9d99,29,35),(0x67ec270,29,47),(0x1fc780,29,49),(0xe1fe606,29,54),(0xb3fc531,29,57),(0x43439edd,34,36),(0x2ffd306c,34,44),(0x1bc86c12,34,46),(0x5bad818d,34,49),(0xa20bc2f3,34,50),(0xaa1b4f1,34,53),(0x786f7b07,34,54),(0x2ce1f75b,34,56),(0x120c84cc,35,36),(0x2096598,36,39),(0x511af33b,36,47),(0x5f409a76,36,49),(0x22d52de4,36,57),(0x67bb93be,36,58),(0x20bb6ebc,36,61),(0xac0d59,39,44),(0x1fa0967,39,50),(0xc3b8be,39,53),(0xd40de4,39,55),(0x2bae2e6e,44,47),(0x5e8020a,44,49),(0x612e4b13,44,56),(0x18f7892d,44,60),(0x527ced4,46,48),(0xbbc79b6,46,60),(0x194254bf,47,55),(0x1d4460f6,47,60),(0x24da2f6b,48,49),(0x2b326294,49,53),(0x58ec3a91,49,55),(0x858fd389,49,56),(0x11691c4e,49,60),(0x54d934cf,50,54),(0x7a266b3b,50,55),(0xec1d4c3,50,57),(0x3ce84de,50,60),(0x17907e69,50,61),(0x9af08e0,52,56),(0x2b2975f,53,56),(0x284c6253,54,55),(0x37312a2c,54,56),(0x3eeab42,54,58),(0x23db6af6,54,61),(0x7f3ff6cc,55,56),(0x1c0fb4,55,57),(0xa01c5fe,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4e261,![11,-2,-3,-20,-5,-22,14,3,-9,40,3,-13,5]),(0x291c0,![12,-13,-23,-40,0,11,34,-3,-4,3,-11,-30,1]),(0xac49f,![17,10,-2,7,5,-25,8,-2,1,12,-9,1,40]),(0x16735df5,![0,1,4,-2,-3,2,-2,0,0,2,1,-2,2]),(0x71c47,![1,6,40,-20,-28,20,-22,2,-2,22,7,-23,20]),(0x8892f,![8,-26,20,40,-1,-21,-37,9,0,-3,19,24,-17]),(0x3a316,![39,-1,13,-5,-9,-35,4,2,-11,40,-7,-4,40]),(0x101a51,![15,6,30,-10,-14,40,-32,-10,9,-1,-13,-3,11]),(0x999c8,![16,8,2,29,8,-13,-19,-2,-12,0,0,40,15]),(0x5d724,![15,19,-4,-17,24,-11,30,-24,-1,38,-40,3,11]),(0x2f6f6b,![40,18,2,-18,-36,-12,-8,38,-26,13,0,-20,20])]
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
theorem conclusion : AffineWireTree.Solves t13966 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13966

namespace W113Vega13.C00.N13968
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13968
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13968.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x545d9cd881dadfd45ac,0x110101000211,[.raw 2 0x35ddff5 6 0x13802013b02]⟩,⟨2,0x1d48824fccc7de072d64,0x120101011000,[.raw 2 0x37ddd7f 21 0x13102053a1e381e3201290a220a1a02190a163c11]⟩,⟨2,0x73a1c02098e5ecb41e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x6c1e5d0b4c21c19a7d2,0x110010001112,[.raw 2 0x35f7f57 23 0x13d020a3c0539053805320a2f052e0619021802131413]⟩,⟨2,0x11e147c4a80bc7260926,0x110010002111,[.raw 2 0x35f7fd5 8 0x13d020139020c04]⟩,⟨2,0x4eee6c30e78bd8f05c0,0x110121000001,[.raw 2 0x35ddffd 10 0x134022404013b020104]⟩,⟨2,0x94da7ce3357b3086698,0x1011021000011,[.raw 2 0x1d7dff5 25 0x12b02413d1e3b053723362331462c012950221e18020d6915]⟩,⟨2,0x8699321460b5dd23228,0x1001010111200,[.raw 2 0x1f7757f 6 0x13b02013802]⟩,⟨2,0xb570cdf452fb66c1b2,0x1110010002111,[.raw 2 0x15f7fd5 8 0x13d020c04013902]⟩,⟨2,0x375f55c3b5ab70b38a,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013902]⟩,⟨2,0x13aba4b3125d4be3124,0x1001010111002,[.raw 2 0x1f7757f 10 0x13b0137012f06013802]⟩,⟨2,0x1f1037119ae1ed8574a,0x1001010111012,[.raw 2 0x1f77577 12 0x13b0137012f020108013c02]⟩,⟨2,0x68e373eb4fef5a45d8,0x110012000101,[.raw 2 0x35f7fdd 14 0x13c013b0137060139020c020106]⟩,⟨2,0x35751d2ad5356fb6ac4,0x11010201100,[.raw 2 0x3d77f5f 18 0x13d01390132060137012f012c020c02010a]⟩,⟨2,0x37f42dc1a6e6837787c,0x1011010201110,[.raw 2 0x1d77f57 14 0x13202030201060137012f012c06]⟩,⟨2,0x29577347c1fc8003100,0x100120111100,[.raw 2 0x37df55f 25 0x413d1e3b053723362331462c012950221e18020d6915012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13968.length) := [(0x433bd7298e5c8ee8dea8,1,27),(0xd7e9a782ac3089b1cc,1,38),(0x67386b244c6cdc9218,1,39),(0x483cfc0b763106e928e,12,39),(0x86362070401745a4ac6,15,49),(0x29839f3bfcb0d2b3910,16,22),(0x48fe958236f1bce5e88,16,26),(0x48d8dca3211e19034c8,16,33),(0xe09970dccc8c7b76a60,16,47),(0x6e239733b27bfd4cec2,16,57),(0x26e0a84760ebd9f87aec,16,61),(0x1d25d964764fa567c34,17,19),(0xca76bb2de8755844bf0,17,29),(0x4917bfae46dea1a9352c,18,34),(0x4debb689563b10a18ae,18,46),(0x2819a36dbf83fc7ef48,19,19),(0xe45e64c714c34a97b4,19,39),(0x2b0f3abbdfd71bf72a8,19,46),(0x384c4951ea25b60f7fc,20,24),(0xaf0c0f438a2a20d83b4,20,36),(0xba4cdd347845ca14e78,20,50),(0x6297434c94be02106e2,20,54),(0xb4ac01cac1fccc502e0,21,36),(0x334691f50c31ec2c3c6c,21,55),(0x27c00a0d3d139c3043dc,22,34),(0x39cdc2ae9834154aa88,22,50),(0x19caaacaf57cafe3b25c,22,55),(0x53569817ba7a12d3450,23,36),(0x191ba2761a824182e0da,24,46),(0x74c47e039be892abe38,24,47),(0x4333a77144e5a70f0b20,24,57),(0x4d578e3640b98d6bfac,25,29),(0xd1dcb8c21937a8b129c,25,50),(0xbb1256069fd18e9b0da,25,60),(0x26cee0e0208d98485240,26,34),(0x17bbd7f9346f33bd51c,26,39),(0x1bbaecede00c4230b1d4,29,35),(0x2b928a9670504de40c4,29,46),(0x13600a518c8cdf9c50e6,29,49),(0x135d7ee8d00c75179d94,29,54),(0xbb836dd75b325147320,29,55),(0xab03ec974b91de69138,29,57),(0x1bbaecede00c4230b1d4,30,36),(0xb9428df935393cc09d0,31,34),(0x2a3217a890c55a03c75e,32,49),(0x1094b0d91eae408d6b48,33,34),(0x10d7697234dbc2ce93ac,33,49),(0x16cd932a3901bf81114,34,39),(0xd5e8930791414f157e,36,39),(0x200bc92984495e70c76,36,40),(0x4b6ac4e9db9fe5c7bc,36,42),(0x5d497923eb84022c84,38,49),(0x1eb3479177f3666d13d,39,44),(0x8e49c84995c853fade3,39,50),(0x36cdc92dc3ba8cca69a,39,56),(0xa34a2c835829d8ef,40,49),(0x44f15b64cef1e66559,41,49),(0x11e90d784314839493e,41,54),(0x54c970ad25a68bc7006,42,60),(0x3b32182655cd7bf3f832,43,50),(0x334de8b637b5a2b7c24e,43,54),(0x3addf80e9eb3bfd5fb70,43,55),(0x8598d91a5d6190f8fb4,46,53),(0x17dd5039248368281be7,46,54),(0x493297e6793e995a9835,47,52),(0x91e4400b601fe0319d,47,53),(0x2f8f48292ac62b7953aa,47,55),(0x154aef138f23e1547409,48,48),(0x2d2e82cefc1ed94a1afe,48,50),(0xde46b5a1666b8c7c828,48,55),(0x6605ff379337faec4dd,50,54),(0x72be708d515185ccde02,50,57),(0x4b443f22d8d7ea5aab4a,55,56),(0xb71b05fbd9b18c22b230,55,57),(0x1c03835b45f18d7433ea,55,60),(0x449aee8f32eb40923883,61,61)]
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
theorem conclusion : AffineWireTree.Solves t13968 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13968

namespace W113Vega13.C00.N13969
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13969
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13969.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x149991538f369613c287a0,0x110101000211,[.raw 2 0x35ddff5 6 0x13802013b02]⟩,⟨2,0x9ef0d56846b81b1d185e0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2f198514217e9c022735ec,0x120101011000,[.raw 2 0x37ddd7f 21 0x13102053a1e381e3201290a220a1a02190a163c11]⟩,⟨2,0x1a9e5c9e3de5ed46dd0c4,0x110121000011,[.raw 2 0x35ddff5 30 0x643c02c5377d3619317d300b29042701fa241e1d141b1e1804f117013b02]⟩,⟨2,0x7360cb9518ebdca33fe5e,0x1001010111200,[.raw 2 0x1f7757f 6 0x13b02013802]⟩,⟨2,0x4e2ea0e1d0895c93b50ea,0x1001102111100,[.raw 2 0x1f5f55f 10 0x13d0203020206013702]⟩,⟨2,0x172e60dcb8b4320a419bf8,0x110210001111,[.raw 2 0x35f7f55 35 0x5a384b37323601aa35413101f530192c042702a2220421161d16101e0102f21b013d02]⟩,⟨2,0x550d4e38dd155ec6d7c70,0x1001010111002,[.raw 2 0x1f7757f 10 0x13b0137012f06013802]⟩,⟨2,0x78ecf3118b4a587662366,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x126629832e83a2284e9ae,0x1001010111012,[.raw 2 0x1f77577 12 0x13b0137012f020108013c02]⟩,⟨2,0xedc5cde976702cac287b2,0x10010201111,[.raw 2 0x3df7f55 10 0x130022304013d020b04]⟩,⟨2,0x371b3cf9050aa1d1f0338,0x120101011001,[.raw 2 0x37ddd7d 21 0x1e3c1e373c311e2f01280a210c1a550f0132020104]⟩,⟨2,0x7ea8da79fe82c1ef857b8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b022404013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13969.length) := [(0x81ed04a8da557da3c7b8a8,1,14),(0x252deca097da479ca17df0,1,27),(0x579be4ac6b8f255968e10,1,38),(0x1bc0b5866cefe50e03910,1,39),(0x2f625025fb1aae34db35a8,3,16),(0x18e9a70ba2b681625075d4,3,29),(0x162eddfb5641d53a095324,11,53),(0x1712368cb890698f8408a4,12,14),(0x1d35d79fb7e14d2a607464,12,22),(0x2bf51db554ef44e0cda2a,12,39),(0x2bd5a2b028c8868b5de1a0,13,54),(0x6100c8b1217023b08e116,13,58),(0x621d30e6d0a585545582c8,15,49),(0xded68fb534fcd5f9bb610,15,54),(0x9569de2a4122ec4e2efcc,16,17),(0xf6145d9a195167b95c940,16,22),(0x2cf51919b6326082ead4a0,16,26),(0x7c7c6a64f0026fff66240,16,33),(0x3be21dd3ab36f5f0045650,16,35),(0x172c5178bccd4657e047f2,16,54),(0xe6a2279e783ae4b4fb3f6,16,60),(0x65c412ed7561a814326b4,17,29),(0x2f7f0f96db42fc1455cbec,18,34),(0x3c8f8d2330d5deb05d5c2,19,46),(0x10672e54f892037264c3a0,19,49),(0xb55cde0e4314b9b71a26c,21,60),(0x6716e669dbc1b305c4e02c,22,34),(0x815292e5a9d4dce35d5c6,22,50),(0xad7d2107438f81052a52e0,22,55),(0x2488ce5fecbaaa9653edf0,23,34),(0x2d2ff98950706f780afd4,24,39),(0x3016d0d9cd7489f010f6dc,24,49),(0x1452f4d8a6f7f4a1bfbf58,24,57),(0x141780e11da2019d66ce98,25,60),(0xc438a60ee8b693b0c0dc,26,29),(0x2ef85c5bae0e1edd7f4094,26,34),(0x429de7ac497de476edf08,26,49),(0xa1c010e1c9adde713ee7b8,29,35),(0x257ffaaedd52ab7f2cd6bc,29,49),(0x2cf1c3486934cdfa82368e,29,54),(0x6e0f56746b9e98d7d19e2c,31,34),(0x22c3c774c1dc7e04874b3a,31,55),(0x1999a439aad4411e8f5f4c,32,36),(0x255fed5bf71eb8d940eea,32,54),(0x2d93f629fa7a5fee7202fa,33,49),(0x2662a9ffbd979071da758,34,39),(0x14d2d509eb00f3e4026644,34,53),(0x4ecd4e002d122eee2a654,36,39),(0x33eecb98e96b3a1af0a25,39,44),(0xe3ed74e5cad11f58fb1b8,39,50),(0xd56daf15e8519d3cd603,39,53),(0x537234d236e8d9ecddad1,39,56),(0x72e1f927abf520598a12,41,49),(0x175e4f95b3526f4b66b,41,54),(0x2a2a90f5f1008e741bcef,42,55),(0x62fac51ca83b6d4021a29,42,60),(0x182a28754747f0ace30cb8,43,43),(0x55b3216a2c4498dfc3b220,43,55),(0x9dbd1e23665ec4099270f,43,60),(0x82396dcae858edf30c82,44,49),(0x22b2475a12c4464d477f8,44,54),(0xd65262c4cf71539a0a6d4,46,47),(0x1bb69b1aaa7adbc3a1ee32,46,56),(0x84e4ff47258c91382a9f0,47,47),(0x88da8d2570fe42b42abc42,47,50),(0x1ae42e846f04f810c2b4fa,47,53),(0x1e7c37137bac57f7b6051f,47,58),(0x8a69d09b099ca477d267bc,48,48),(0xa3bc58c1b2a2928108c26,48,55),(0x1912dbc8041286ae63b936,50,54),(0x5136766c7a6977d7ac1f50,50,58),(0x426c853d918a54ecddf256,53,58),(0x3e31328362034df3fb4f70,54,55),(0x15ee08fac555221bb72a7d,55,55),(0x76cfa00e2c5b28e1826767,55,60),(0x4471caa6b407d52dd9efc8,56,56),(0x323651fc21a8122eca2838,60,61)]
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
theorem conclusion : AffineWireTree.Solves t13969 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13969

namespace W113Vega13.C00.N13970
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13970
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13970.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x6aeaf2beff07dc1d380c,0x110101021000,[.raw 2 0x35ddf7f 17 0x13102053a05320a24021d061a020e0a0d]⟩,⟨2,0x3fe8cef91a1db2f68290,0x120101011000,[.raw 2 0x37ddd7f 19 0x131021e381e32052b01290a220c1a0a163c0f]⟩,⟨2,0x34e8c80b766e3e4c8560,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x47e3ed3d30a7d1ebd180,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x1423dc5f167ecba7be0a,0x120101011001,[.raw 2 0x37ddd7d 12 0x131012f012d060132020104]⟩,⟨2,0x1cd81c328b14c61a51ae,0x1011021000011,[.raw 2 0x1d7dff5 25 0x12b023c3a1e350f3214312330052d012714220c1a0a012815]⟩,⟨2,0xd394cf93244394fcd88,0x100120111100,[.raw 2 0x37df55f 25 0x3c3a1e350f3214312330052d012714220c1a0a012815012b02]⟩,⟨2,0x11d87a10fddca511442c,0x1010010201111,[.raw 2 0x1df7f55 12 0x1300223020c06013a020904]⟩,⟨2,0x3b64cd34c17d6dcf6c8,0x110021000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13970.length) := [(0x11032b398a15b2a97b470,1,17),(0x343e36a95af0102e9f34,1,19),(0x120605cf2e35e255713d0,1,24),(0x9060cf7bca9020a960c,1,39),(0xdc7668c0a8acbb16369e,1,53),(0x8e57986be370c6cac538,3,16),(0x9ca29d4bc9f53ef51efc,3,29),(0x8ba4f7469a9dcbae956c,12,25),(0x50c999a63d121b055950,12,27),(0x2235891cb969f0bd17a6,12,39),(0x207e6749171e20de0ebe,13,47),(0x5e2852e8f2b14b6503cc,15,47),(0x2c1e213d34673ee6bf6c,16,26),(0x1977096cdd1405bc6b90,16,33),(0x6ba17940ae56999010b8,16,34),(0x4217a2c80c6b1dc0130a,16,48),(0x4b80e9ffb95bcae47236,16,49),(0x367811c69d26849f788c,16,53),(0x5562822894bebfd694a6,16,54),(0x2cb90f70cd64f9445a2c,17,29),(0x168f95e054985440283a,17,53),(0x105ac231c740d79ae7012,17,58),(0x125a90126f06eb6f50c0,18,34),(0x1d4fa191a044f9c23188,19,58),(0x488affe32d7073026706,20,58),(0x6fee601c096b91edb3f0,21,56),(0xbfc7768720f2041c1654,22,34),(0x22373e96273b9b56b270,22,50),(0x6218f37058a7fe132d5a,23,58),(0x2c0aa7fd3bee8a9e1f5c,24,24),(0x13695de81134e6d036d4,24,26),(0xda0ebac3396587168d6,24,47),(0x25a1521f970bb8755498,24,58),(0x4ac9c4391942be870fcc,26,29),(0xab4580874c9e96f1dd4c,26,47),(0x18db567e5fed6fb0328b2,26,54),(0x42b69d651caa1650cd18,26,58),(0x57df0e9a5e4cf3e56e50,27,58),(0xacb20011c9d94f12c74,28,34),(0x1e50693b0adf02d3ae2e,28,58),(0x2e9f3322f69d678bfadc,29,46),(0x1b881637a5364b05704,29,47),(0x37dcf7169d8700a776c2,29,49),(0x1399ef4cbed713bc35d3c,29,54),(0x982b939559fba28827ac,29,57),(0x62858846bcc0d31408ae,29,58),(0x113b8b34710176f4039a,31,56),(0xa9fb5927453ba64b9810,32,34),(0x66395e0530afdf96335a,32,48),(0x3a2aba0cf2b3a9e541e4,32,56),(0x52e0cb447d49aa29778c,33,58),(0x180ad86e29c374b7f1fe,34,39),(0x47520a797661669f98774,34,49),(0x1b611ce8db8deb70ad632,36,54),(0x145c5e21c5829e35f80c8,36,57),(0x9d91264a6eab1603c99,39,48),(0x106aff303295fc059ab9,39,50),(0x76069b08def8d8b5b96,39,53),(0x13cfaf3d8e4be90a6ab6,39,55),(0x59878ba1e06ed72ed66,39,56),(0x2831b2ba1f4323f0af5,40,56),(0x6090386a6c8ed19bd65,42,56),(0x7346ab6617fd093bddd9,43,43),(0x1cf5871f9d5513d846cc,43,50),(0x3c5979a8d7e134e94a49,46,53),(0xfb6dae261be2a93904f0,47,48),(0x4386310648e07c727346,47,50),(0xb2291dbabf4bfe4180b7,47,53),(0x95ddda18953ac4991920,47,55),(0x1b4e66ffbf9fd3977e3c,48,48),(0x192917f90a09971a88b40,48,49),(0xb7f32031b577b15bcee,48,54),(0xea26b822bbca4f34dfde,48,56),(0x2cbf3ebdb46dda6e3eb7c,49,49),(0x3579136647f23c3ecba7,49,50),(0x6b0db4e0f1222a5d7c7f,50,52),(0x2579521e1bad555d523ca,50,54),(0x35f9b68bdc0b1083e785,50,56),(0x1a140dd426793d50f1f12,50,57),(0xb49ff44cf5c00ba87b48,52,55),(0x8bdcf33b440ee3efe606,53,53),(0x11ad9fafeacbcb5431742,55,55),(0x2c1f8dbefef7d78a4bf0,57,58)]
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
theorem conclusion : AffineWireTree.Solves t13970 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13970

namespace W113Vega13.C00.N13972
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13972
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13972.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x7ff0ad8a1add2ca540,0x1001010121000,[.raw 2 0x1f7777f 25 0x1380205390a320a2c14240821061d021a0219020e0a0c1915]⟩,⟨2,0x8cb7a05516f7d79408,0x120101011000,[.raw 2 0x37ddd7f 21 0x131020a3205300a220221021902160213020e0f11]⟩,⟨2,0x3ba70d68f765f06a68,0x110101020111,[.raw 2 0x35ddfd5 25 0x5390a320a2c14240821061d021a0219020e0a0c1915013802]⟩,⟨2,0x11020db5694caf3f28,0x110020001111,[.raw 2 0x35fff55 33 0x1390264381936193201e131192f7d2c7d2b092a01276424141d5a196e1802de1b]⟩,⟨2,0x91e61124363a5a0f18,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x88ecaf5595d77f7d88,0x120101011001,[.raw 2 0x37ddd7d 10 0x1310200040132020104]⟩,⟨2,0x389da717a3aae62f20,0x100120111100,[.raw 2 0x37df55f 29 0x7d3941380537413601822c012946220c200e1d34180e0f01c317012b02]⟩,⟨2,0x8e069b94ce636cc380,0x110010001112,[.raw 2 0x35f7f57 10 0x13902012f012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13972.length) := [(0x162e5eaa31c0c2b3db0,1,14),(0x1acc7ce66baa9e51f0,1,17),(0x20d2d82d6c7315c9340,1,33),(0x2ad9a3f6adfe5251e80,1,36),(0x560683f084afabb3e0,1,39),(0x2287fca896a6b787d0,1,42),(0x2ec4609c7a6a7ec6db0,1,46),(0x3933612724986aa9af8,1,49),(0xad76a85093aef461734,1,54),(0x3616ea18b2a8b56b584,1,57),(0x5c35f0f25bef44410f0,3,36),(0xe8a47dfc570a787e90,6,29),(0x4b75d2d8eca3149cac0,12,17),(0xab344a3d3ef4cb7ba0,12,47),(0x1a5b7d547cef1383b64,12,54),(0x1bd965c0fbc1bce8,14,39),(0x1bb743f5ab096a34348,16,47),(0x11b82f65ba43ecb9ac,16,54),(0xc7e2b20e05fb198c60,17,29),(0xe0c8e73b4db6b9c974,17,57),(0xdbf3f1412d241d16c,19,19),(0x611ba132d590c9337e,19,54),(0x1c0ffb90957e916c720,21,34),(0x1843ab4288ba27e28,24,39),(0x17693ce7e02a027538,24,49),(0xec65f3665e7aeec5c0,24,54),(0x7d1fd3ed4b2c7d6bf0,24,56),(0x43aadb173b3ddc9510,25,29),(0x45087ce02099a16620,25,36),(0x1047be8446b47388a78,25,50),(0x67da66f48072b8c550,29,33),(0x331d9fc8c061c499a8,29,35),(0x86dd52f0880defb80,29,39),(0xbcd0d220663af3f0cc,29,43),(0x1c8c7be23d786905cf0,29,44),(0x25eb31432ec3c7f40a8,29,47),(0x7a5fef5cd5f619029c,29,49),(0x7dd35c5543aa1d8850,29,54),(0x3560bef8d7852e14a90,33,34),(0x42f8ddc90d5b2f1930,33,55),(0x3694004c996853a9990,34,35),(0x3635d4a2a1603e568d8,34,44),(0x212e2702851f42b4b90,35,36),(0x7f08700050fcc3effe8,35,44),(0xd16ea5e9e42140ec70,35,50),(0x2a8ab9c35139d771e00,35,55),(0x40dc6b13ebf87b061c,35,57),(0x98d4c39165d3e678248,36,43),(0x2aa77ef81daf61ea6b0,36,47),(0x15a8f8023c9d050c020,36,48),(0x3e20fc46794814c0798,36,49),(0x532f73f2432b3d9364,36,54),(0xda58cf5dc523604,39,39),(0x23e2e65ff3e7828b24,39,44),(0x1527b90420fa9202d8,39,48),(0x667e1c2426917b6128,39,50),(0x2c59bf8f073f7e674,39,54),(0x27a6a5e2ed0158029c,39,57),(0x1f21781a3a2abc55214,43,50),(0xa71960b57500cb99a30,43,55),(0x20c1c45b83c316198d4,43,56),(0x9b79affaad5004e1e8,44,44),(0x9e33a6f61d3c2c71bc,44,47),(0x2179aec4d7ec22ac0a4,44,48),(0x73b22f393ab5140f784,44,49),(0x296a54373f2b87ec0a2,44,54),(0x4d5b7526f2aecadfb0,44,56),(0x7b2d3485b8bc2264f6,46,57),(0x3316f6813d743cd5bb0,47,50),(0x6ac2689d4687e1444c0,47,55),(0x6cbeb370f17921c87b8,47,56),(0x13b5ae58c00eeab73ca,47,57),(0x24fee0559e56efd369c,48,49),(0x20db5309cdb291a1bd4,48,50),(0x7e7425f44c933c1184,48,56),(0x2b5dca0fd8814b0d5a4,49,49),(0x4071fde5739ad4fc06c,49,56),(0x5df23d90cdd112b723a,49,57),(0x39f4e6df6accf0d605c,50,54),(0x678b6eb9977fc352bc,52,56),(0x43a477b5f4072907b09,54,56),(0x219146f117f6b1c7cf9,56,56),(0x5c98bfb4ecffa285b6c,57,57)]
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
theorem conclusion : AffineWireTree.Solves t13972 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13972

namespace W113Vega13.C00.N13973
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13973
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13973.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2b14d630813df063b42,0x1001010121000,[.raw 2 0x1f7777f 21 0x138020532052d052c0a240421041d021a0a0c0f11]⟩,⟨2,0x20befc6e252403a28e6,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013902]⟩,⟨2,0x5ec622cc960ecb50afe,0x120101011000,[.raw 2 0x37ddd7f 21 0x131020a3205300a220221021902160213020e0f11]⟩,⟨2,0xdf6821aac850ef1916,0x1001020111000,[.raw 2 0x1f7f57f 21 0x138021930052d192c012a0a240a1f021b0a0d3c11]⟩,⟨2,0x1597297d0c9b020c1d0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1463b9ce8f51b16f26,0x1001102111100,[.raw 2 0x1f5f55f 10 0x1390203020206013702]⟩,⟨2,0x11b86f0465dd9c49354,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0xb1f33e17056c37215a,0x110210001111,[.raw 2 0x35f7f55 8 0x130020b04013902]⟩,⟨2,0x651ce737c9a9cae7bc,0x110101020111,[.raw 2 0x35ddfd5 21 0x532052d052c0a240421041d021a0a0c0f11013802]⟩,⟨2,0x51bfbcf943f4df23b8,0x120101011001,[.raw 2 0x37ddd7d 10 0x1310200040132020104]⟩,⟨2,0x497d0082b07a11b42a,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1380130012c020c08013302]⟩,⟨2,0x19282a427a8550e471e,0x10010201111,[.raw 2 0x3df7f55 10 0x1300223040139020b04]⟩,⟨2,0x140a09396668fc2fa8c,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13973.length) := [(0xc05d8535b580cc53364,1,14),(0x1c380b7429067407d88,1,17),(0x617ce80e7448e35fe2c,1,33),(0x8d2b7baabc5548693a,1,39),(0x41a32ae0de4f6c96ca,1,54),(0x17b0799b50b134624c98,3,16),(0x760bbdaafc13a338a714,3,36),(0x27d14366d40bdea62af0,3,53),(0x49b97df098b66fe4cc,12,22),(0x1e551174519d21b0ea38,12,47),(0x14f87b22751ec22423c,14,14),(0x81863646f9510c5e0,14,39),(0x6aebd8591e2eed3870,16,22),(0x10d3c5957551c0006bc,16,26),(0xab9fda79ff043fa644,16,33),(0x2b68cec590b1c2b4910,16,35),(0xe7342270e971fe5e46c,17,34),(0x153f32f2bd5855334,18,29),(0x32b8e3dc34c102ef198,21,34),(0xc3061216350d6629780,22,34),(0xac79624ce7cc9f10602,22,50),(0x1e1c60a08e425575f4c,22,55),(0x1732ac175ab33472ad4,23,34),(0x21e96cff0be309e58de,24,54),(0x22e822dc2e636dff13c,25,54),(0x305f40471d65ae1cca8,26,34),(0x19d1b39806f57f5c,26,39),(0x1d2698be80fcb441d58,26,49),(0x838b90b245e61ce7c3a,26,54),(0x127f24bfb2d02b44c78,29,33),(0x6e6fd7e55d31c5a8f6c,29,35),(0x40c638d4676ecf459e,29,39),(0x4a704ae158c708c25e2,29,44),(0x7f66e47b8794073f5de,29,47),(0x1da129c99b44462634,29,49),(0x477c447d308b40e5098,29,54),(0x64b6cf6d2ab64cd7db8,32,34),(0x5e6805b442914be2730,33,34),(0xc14fa1d60cd2f3d87aa,33,49),(0x101f483334e7d4d390f0,34,47),(0xe56a68634e9683df244,34,48),(0x161e1de389939fa42f30,34,54),(0xa5ddcfb96e051ff52fe,34,57),(0x8408bfe35295e4c1d98,35,48),(0x181aa41e69528bd54e4,36,39),(0xf948601e474ecddbf46,36,47),(0x941ebebbcd7329870cc,36,49),(0xbcd229a599396ced308,36,54),(0x9a3f6c2c33af7bee81,39,44),(0x23d63918554168b609,39,48),(0x110f482922c2b36046c,39,50),(0x4820ac8949aa144767,39,53),(0xfcb19fa0cd3394ef3b,39,55),(0x6368ba5ea80c8a6c524,43,55),(0xa82ecc22c365d0a5d1,44,44),(0xd37ce6dd5ea14d358ce,44,49),(0x59798d1535e467946e1,47,50),(0x240857dc9f903ae01477,47,55),(0x95c5e4f9358e299f895,47,56),(0x3218b512957326b7066,47,57),(0xe443741e4b04a4faa4c,48,48),(0x649c8ae32c89a3d0787,48,49),(0x23f5355a7dfabdee690,48,50),(0xe3ecadd96771688fa90,48,55),(0x523eda5229f69ba9a5a,48,56),(0x468cca98a7f87c4e81f,49,53),(0x1f040ca69f5a29d99b0a,49,56),(0x3090345675f76590ec5,50,52),(0x189de10b55d29f992275,50,54),(0x50281b2e3ef673a3fbf,50,57),(0x85d7109242d9bcea32a,52,55),(0x26914f91ff71f1d5ba,53,53),(0x5c5d0a15cc3ef07fe02,53,56),(0x1d71a39533ed4e725f6,54,55),(0x13223d87b4fa486392fe,55,55),(0xecb5eedc53f5438f741,56,56),(0xacec46d40a5cb61774c,57,57)]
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
theorem conclusion : AffineWireTree.Solves t13973 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13973

namespace W113Vega13.C00.N13976
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13976
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13976.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x12af5a04,0x120101011000,[.raw 2 0x37ddd7f 19 0x131021e381e32052b01290a220c1a0a163c0f]⟩,⟨2,0x131654d,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x4a8da06,0x120101010011,[.raw 2 0x37dddf5 27 0xf3905360531052e052b1e241422081d02191e0123150132020304]⟩,⟨2,0x352eb8,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13702013302]⟩,⟨2,0x41217b6,0x120100111100,[.raw 2 0x37df55f 30 0x37390f37053541310f300a2c022701c8220a21021a0c1814016919012b02]⟩,⟨2,0xa76b9af,0x112011000011,[.raw 2 0x35f5ff5 6 0x13302013702]⟩,⟨2,0x87d2cc6,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2ad2137,0x110011000211,[.raw 2 0x35f5ff5 6 0x12d02013702]⟩,⟨2,0x928e28f,0x1021010101100,[.raw 2 0x1f7775f 27 0x1320203040f3905360531052e052b1e241422081d02191e012315]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13976.length) := [(63614,0,0),(0x1f2fb,0,1),(0x1f4b7,0,2),(0x1f88c,0,3),(0x1fc00,0,4),(0x1f5d8,0,5),(0x1f6a7,0,6),(0x1f9e8,0,7),(0x1fcbe,0,8),(0x1f346,0,9),(0x1fc99,0,10),(0x1f5f3,0,11),(0x1f170,0,12),(63981,1,1),(0x1f476,1,2),(0x1f9fd,1,3),(0x1fc43,1,4),(0x1f5a3,1,5),(0x1f5c6,1,6),(0x1f9af,1,7),(0x1fb75,1,8),(0x1f445,1,9),(0x1fbd8,1,10),(0x1f5e6,1,11),(0x1f31f,1,12),(0x1b236187,1,47),(0xde803ae8,1,49),(0x21306f07,1,56),(0x690b916e,1,57),(63961,2,2),(0x1fc45,2,3),(0x1fc47,2,4),(0x1f40a,2,5),(0x1f415,2,6),(0x1f945,2,7),(0x1fb6c,2,8),(0x1f58c,2,9),(0x1fc8a,2,10),(0x1f568,2,11),(0x1f587,2,12),(64491,3,3),(0x1f676,3,4),(0x1f9f0,3,5),(0x1f965,3,6),(0x1f66e,3,7),(0x1f6fa,3,8),(0x1f6b0,3,9),(0x1f537,3,10),(0x1f8a3,3,11),(0x1f97f,3,12),(0x19d70d415,3,34),(0x234aab7b,3,36),(63885,4,4),(0x1f923,4,5),(0x1f956,4,6),(0x1f6cc,4,7),(0x1f4b8,4,8),(0x1fa0a,4,9),(0x1f5e9,4,10),(0x1fa4d,4,11),(0x1fda7,4,12),(63966,5,5),(0x1f4a0,5,6),(0x1fa47,5,7),(0x1fa50,5,8),(0x1f744,5,9),(0x1fde2,5,10),(0x1f692,5,11),(0x1f6ec,5,12),(64143,6,6),(0x1f9b0,6,7),(0x1f9b6,6,8),(0x1f816,6,9),(0x1fc61,6,10),(0x1f6c3,6,11),(0x1f732,6,12),(64323,7,7),(0x1f645,7,8),(0x1f983,7,9),(0x1f473,7,10),(0x1f8e1,7,11),(0x1f8f0,7,12),(64056,8,8),(0x1fb12,8,9),(0x1f379,8,10),(0x1f921,8,11),(0x1fbf8,8,12),(64220,9,9),(0x1fa63,9,10),(0x1f6b5,9,11),(0x1f21f,9,12),(63352,10,10),(0x1fa0e,10,11),(0x1fa3b,10,12),(0x73476028,10,54),(64428,11,11),(0x1f5c3,11,12),(63609,12,12),(0x4b71add,12,14),(0xaa41714,12,26),(0xcf9562d,12,43),(0x247cf74b,12,48),(0x42a6844a,12,50),(0x69194909,12,54),(0x175d356,13,54),(0x221f77f,14,56),(0x16ffdd08,16,54),(0xbb47425,22,50),(0x52c8643,22,54),(0xff5054b,24,34),(0x121e53c6,25,34),(0x2609a7e,25,46),(0x1eed74,25,47),(0x199101b,25,49),(0x374cc89,25,57),(0x215f5a0b,26,34),(0x1bfbc0fa,26,54),(0x293d7f7,26,56),(0x18063705,29,36),(0x248f7ac,29,49),(0x31515340,29,54),(0xeb0351f,29,57),(0x117015ed1,34,35),(0x5ed1c4c,34,39),(0x6bdd0307,34,48),(0x6e8e9bc3,34,49),(0x7ef19d27,34,50),(0x11294fce,34,52),(0x6aee29d2,34,54),(0x8ab35b46,34,57),(0xf13b53e,35,50),(0xda2ca5a,35,53),(0xafa18fdd,35,56),(0x440cd3e1,36,48),(0xcbb5437,36,49),(0x1700d780,36,51),(0x4f36e9d,36,52),(0x5793e1df,36,55),(0x2b2e827c,36,57),(0x834f5a,39,56),(0x6814773b,43,50),(0x43e329d7,43,54),(0x279e0ea,43,56),(0x54ff781,43,57),(0x28743ddf,44,47),(0x1bb327f7,44,49),(0x64859b1,45,47),(0x48758fd3,45,56),(0x51261d2,46,48),(0x1b2118dc,46,54),(0x68b3337,46,56),(0xea951ec,47,50),(0x937e03c,47,53),(0x31f01f38,48,54),(0x706d99d,48,57),(0x9b58f52,49,56),(0x7afbfa9e,49,57),(0xd6e91f7,50,50),(0xf78eee7,50,54),(0x60856163,50,56),(0x3df070a2,54,57),(0x1ca8fc97,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x9e805,![12,-2,40,14,-18,13,13,-10,2,-2,-29,-21,5]),(0x1098ef,![27,22,-3,2,-26,-12,-12,1,-10,27,12,8,40]),(0x2b3afba,![0,3,-2,-2,3,1,1,-3,2,3,-4,1,1]),(0x42f9c,![10,16,4,25,2,-19,-10,13,-40,-29,25,9,40]),(0x24defbd,![2,3,4,-2,-3,2,2,-1,-2,1,-3,1,2]),(0x69759,![18,26,40,-20,-33,25,23,-11,-19,8,-30,13,20]),(0x70fe8,![18,-6,-40,-33,-12,-7,12,19,-30,34,16,11,0]),(0xdbad7,![21,3,-12,5,-8,-25,-6,23,-40,4,27,6,27]),(0x20bb1,![19,-17,40,29,-13,-9,-19,5,9,-6,-5,-17,2]),(0x52920,![31,12,5,1,4,18,11,-16,-22,20,-40,4,14]),(0xa9e21,![5,-19,-9,13,40,-12,0,-6,-6,-16,-7,3,-3])]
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
theorem conclusion : AffineWireTree.Solves t13976 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13976

namespace W113Vega13.C00.N13978
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13978
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13978.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x521831849ccb44bf3393f2,0x120101011000,[.raw 2 0x37ddd7f 19 0x131021e381e32052b01290a220c1a0a163c0f]⟩,⟨2,0x1c05d94af5ca3ffe82cc8c,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0x3833eb277fad5457746f6,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13a02013302]⟩,⟨2,0xd418e894747efdd329d9c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1511668e941793be96e902,0x110201000111,[.raw 2 0x35fdfd5 32 0x1380250390f351e340a325a310530232f1e2446221a193218060f080d01c31b]⟩,⟨2,0x139325ae61891eaad7bfac,0x120101000111,[.raw 2 0x37ddfd5 23 0x13802053905350f321e31052b1422041a041902161413]⟩,⟨2,0xc61776d00a63a4100794,0x1001210111000,[.raw 2 0x1f7757f 32 0x50390f351e340a325a310530232f1e2446221a193218060f080d01c31b013802]⟩,⟨2,0xf0366f00b4dd69ab21938,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13702013302]⟩,⟨2,0x115a46f92408c2368eee00,0x211011000011,[.raw 2 0x3d75ff5 6 0x13302013a02]⟩,⟨2,0x37426a1f40bf526d21140,0x120100111100,[.raw 2 0x37df55f 12 0x1370131012d022208012b02]⟩,⟨2,0xcbbbac7beabe959bce19e,0x1021010100111,[.raw 2 0x1f777d5 19 0x1e381e32052b01290a220c1a0a163c0f013102]⟩,⟨2,0x9b5446d492c57910640b4,0x112011000011,[.raw 2 0x35f5ff5 6 0x13302013702]⟩,⟨2,0x214b5b277f844f8cd7f34,0x112011000001,[.raw 2 0x35f5ffd 8 0x134020137020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13978.length) := [(0x1cca2864bd25ca3dfebec0,13,35),(0x2fae7d24e85676509c93a4,13,49),(0x6062da091a7c1b214292c,13,53),(0x1abb4075585f915f838d38,13,54),(0x256f7aeb59688b1e29e9e,13,58),(0x138ae8df705d8f7b08e9bc,14,14),(0x18992b89d0079048040026,14,57),(0x7182505688920664ecfb06,15,49),(0x4aa58228f78f017535ac12,15,54),(0x1c82a43bb0618f2b01d20,16,26),(0x1f428673d5d117227af8a,16,53),(0x22fff1294c92c0df312146,16,58),(0x19e861091a442054998f78,17,29),(0x93d968e96b3838275695ec,17,34),(0x52e8c56db5cb3165551208,17,58),(0xfaece4780eaf00ae46920,18,25),(0x42a4ea6c78bf6aaefee130,18,36),(0x6f6b5e0f696b0049c8792,18,50),(0x298371d9ad1e5e0fcda4c,19,25),(0x23d0ecd02b5d7f9a53cace,21,56),(0x32d87dff1725d0b2f20cc2,21,57),(0x80f4563931a13cdd145a4,22,22),(0x85ddbdbc2e71cbf9d64b2c,22,34),(0xf4d735c158d747ddee02,22,48),(0xe547f659f6fbbb77c6e50,22,56),(0x386653a3defba3cdce19f4,23,34),(0x1be197db5d6967d1076cbc,23,50),(0x645de938c05e87f08bb228,24,44),(0xa252b6cc15aa745a016916,24,49),(0x31c5a168944accb8258a86,24,52),(0x94141691d72c77c66d09b0,24,57),(0x10238694bda148afe5148,25,25),(0xe0a8e9bb3d18215e95e80,25,29),(0x72ef01ccf71b18a9c79886,25,43),(0x2e3445c3c67d0c105541de,25,44),(0x3a443582e7221b7e0d41a0,25,49),(0xebf8f52ad407b30486684,26,29),(0x2efbf12864f12258040d0c,26,49),(0x2c62db714e4a9903663774,26,52),(0xc54e9f391a626fc67f072,26,54),(0x87ef38bb5b55d4c9096d56,26,57),(0x6d7b1a3a4fb3f7d4683852,26,58),(0x185f26bc3be5fc3be3dfba,27,57),(0x8c0c3931526b74614ced0,29,29),(0x525c235376901d995e1e0,29,32),(0x2ac03e3ca626fdcd1fec78,29,35),(0x1120e7c483f6d0025d17e2,29,44),(0x8c1e08e4a61e05757a94c4,29,49),(0x2d0afd8849a37292febe7e,29,51),(0x43b6bfcafb01d53f72088,29,53),(0x8850f526c8961fd9bc2148,29,54),(0xe4c13b40192f2987b7a2bc,31,34),(0x46bf0038e143c0acceb140,32,36),(0x1256ffd16d79711c2e2134,32,57),(0x21f40e95773e8cf66c28f0,33,49),(0x279491b2e937ca9d86f5cc,33,54),(0x690ee829ebc5919af1b73a,33,58),(0x270f57924df86bc533292,34,38),(0xaf789dbcd20c57a3112b8,35,41),(0xa1f759174a72ebad1fe9,39,48),(0x35b51e8a624c8b1ba5c79,39,50),(0xa792cdf3489baaec38c5b,39,56),(0x3200356d383fb3b599d3,39,58),(0x68b4b1905384a687834d1,41,49),(0xa9acff1e20acd0290c3b,42,43),(0x265f0b8c619b75cd6349f,42,47),(0x782c19002bca005448d98,42,50),(0x2f125c4fb2c4a2e03b994,42,56),(0x48e509da6d2f65ab70c27b,44,44),(0x392c23c05fb3636ad4be33,44,57),(0x2ec822c9bca803ca8e1c67,45,57),(0x600ebcde2736b7ad3da05,46,58),(0x14d99fb1f9254dcf4cf141,47,47),(0x15cb7d9490c0517e6c7e92,47,50),(0x1ab08dcefc1830c6d81da9,48,52),(0x2c63af286d76ccdba0a7d7,50,57),(0x2e27fcc9a4f183813ad588,51,53),(0x22c35fb9fa6c60d61e19ee,53,53),(0x32ba9a69da29030807d456,53,57)]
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
theorem conclusion : AffineWireTree.Solves t13978 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13978

namespace W113Vega13.C00.N13979
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13979
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13979.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x15b1e4a1,0x120101011000,[.raw 2 0x37ddd7f 19 0x131021e381e32052b01290a220c1a0a163c0f]⟩,⟨2,0x2f13d83,0x1120100111100,[.raw 2 0x17df55f 29 0xa380a3705350a32192e052c0a2328220421021a0210020f2319013a02]⟩,⟨2,0x4174460,0x110201000111,[.raw 2 0x35fdfd5 32 0x1380250390f351e340a325a310530232f1e2446221a193218060f080d01c31b]⟩,⟨2,0x138611e7,0x11012000011,[.raw 2 0x3d77ff5 19 0x13a0202370136012e012d012c0223020c020f]⟩,⟨2,0x9493100,0x1100120111100,[.raw 2 0x17df55f 29 0x53614350531052e0f2c14240a230a22041906180810020f2819013a02]⟩,⟨2,0x2112094,0x1001210111000,[.raw 2 0x1f7757f 32 0x50390f351e340a325a310530232f1e2446221a193218060f080d01c31b013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13979.length) := [(74369,0,0),(0x240e0,0,1),(0x2416c,0,2),(0x24152,0,3),(0x240c5,0,4),(0x24643,0,5),(0x24641,0,6),(0x2447d,0,7),(0x2432f,0,8),(0x2430d,0,9),(0x2447f,0,10),(0x240bf,0,11),(0x24304,0,12),(74940,1,1),(0x247b4,1,2),(0x2471c,1,3),(0x24a13,1,4),(0x24047,1,5),(0x24049,1,6),(0x2415f,1,7),(0x243df,1,8),(0x24639,1,9),(0x240a5,1,10),(0x249f7,1,11),(0x24440,1,12),(0x44088763,1,44),(0x50916608,1,46),(0x7e9a762b,1,47),(0x11f11281d,1,49),(0x48fc093,1,52),(0x23e2ce68,1,54),(74451,2,2),(0x24584,2,3),(0x24991,2,4),(0x24292,2,5),(0x242a0,2,6),(0x240a1,2,7),(0x242f9,2,8),(0x245a7,2,9),(0x240db,2,10),(0x248a9,2,11),(0x243a7,2,12),(74308,3,3),(0x2476d,3,4),(0x2434d,3,5),(0x24361,3,6),(0x241db,3,7),(0x24385,3,8),(0x24663,3,9),(0x2400b,3,10),(0x24739,3,11),(0x2421e,3,12),(0xc1c55b5a,3,34),(74615,4,4),(0x23e98,4,5),(0x23e8e,4,6),(0x24460,4,7),(0x245a6,4,8),(0x24754,4,9),(0x24036,4,10),(0x24894,4,11),(0x2432c,4,12),(74123,5,5),(0x24319,5,6),(0x246e6,5,7),(0x244b6,5,8),(0x240fa,5,9),(0x247cd,5,10),(0x23f80,5,11),(0x24548,5,12),(74126,6,6),(0x246f2,6,7),(0x244c1,6,8),(0x240f7,6,9),(0x247c9,6,10),(0x23f82,6,11),(0x2454b,6,12),(73943,7,7),(0x24202,7,8),(0x2425e,7,9),(0x24470,7,10),(0x242c4,7,11),(0x243b1,7,12),(74091,8,8),(0x243b7,8,9),(0x24320,8,10),(0x244a8,8,11),(0x24381,8,12),(74176,9,9),(0x2441e,9,10),(0x246f2,9,11),(0x245d3,9,12),(74099,10,10),(0x24036,10,11),(0x24123,10,12),(74939,11,11),(0x243ab,11,12),(0x6bdbd6cf,11,53),(73925,12,12),(0x5b069c1,12,14),(0x10279100,12,22),(0x20c289cd,12,25),(0x451ebfc3,12,26),(0x73ee83fb,12,35),(0x4ae24948,12,44),(0x5b66d1d8,12,55),(0x10afe36dd,12,56),(0x5aecd546,12,57),(0x4a7d25eb,12,58),(0x15e8f396,14,54),(0x1a73eee4,15,34),(0xc43975a,16,56),(0x1376c08d,17,34),(0xa0a9cc9,19,44),(0x5accc6e,19,47),(0x188f1154,19,49),(0x10948bbc,19,55),(0xee3bac1,23,34),(0x1c9da566,24,34),(0x17faa4df,24,54),(0x2d552a75,26,34),(0x30eca44f,26,54),(0x22de13c4,26,56),(0xfffe977,26,57),(0x3111a68,27,54),(0x16bf53c2,29,35),(0x20124ea0,29,44),(0x1164898,29,47),(0x6a7270a,29,50),(0x3f4b5046,29,54),(0x188d9f07,30,34),(0x1b08a3e3,31,34),(0xd432c2,32,54),(0xea4ed7d,33,34),(0x2f6690aa,34,36),(0x33a0629a,34,54),(0x49b348fa,34,55),(0x26d574f5,34,57),(0xa1c5d07f,35,36),(0xdf87d3f6,35,56),(0x1fb5ed2e,35,57),(0xb814781,36,47),(0x18c1faea6,36,49),(0x386f4c5f,36,52),(0x3f98ec04,36,54),(0x388bc136,36,56),(0x143d27f0,36,57),(0x102678d7,43,50),(0x1b5530e7,43,57),(0x1ab13f50,44,46),(0x3198e7a,44,54),(0x3e7f9927,44,55),(0x2303ed54,45,57),(0x33486448,46,55),(0x9ea6977,47,49),(0x169ec04d,47,53),(0x12303314,48,52),(0x1337aa2c,48,56),(0x1b9ac09a,48,57),(0x3a7cdd3f,49,49),(0x79b0a31f,49,53),(0x2817589b,50,54),(0x3bd62128,50,56),(0x1a6d7c52,50,57),(0xd111863,52,58),(0x1c293b9,53,54),(0x1d23d98e,53,55),(0x3eb465f0,54,56),(0x2eb46f0f,55,55),(0x3dbb1a05,55,56),(0x730c9ad1,56,56),(0x8ead272,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xa184f,![20,-39,-28,-22,-39,23,23,13,-3,-19,23,-40,0]),(0xf0e75,![10,-12,-20,13,40,2,2,-34,-19,-35,34,15,36]),(0x66b9a,![12,0,20,24,-24,-40,-40,30,19,-17,32,-10,25]),(0x4738e,![32,20,10,-26,-16,1,1,3,-36,30,-1,11,40])]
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
theorem conclusion : AffineWireTree.Solves t13979 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13979

namespace W113Vega13.C00.N13981
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13981
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13981.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x21431168d0ce01a1bce,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x519458be47b1be3687e,0x120101011000,[.raw 2 0x37ddd7f 21 0x131020a3205300a220221021902160213020e0f11]⟩,⟨2,0x2a0fce08450ca6c7eb8,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013302]⟩,⟨2,0x4d6f6cf53e169be8ae,0x1001010121000,[.raw 2 0x1f7777f 25 0x138020a390a320530052d052c0a240821061d0419020e1915]⟩,⟨2,0x988bc446786dd7b970,0x120101011001,[.raw 2 0x37ddd7d 10 0x1310200040132020104]⟩,⟨2,0x8b6e621c732cd19d96,0x110101020111,[.raw 2 0x35ddfd5 25 0xa390a320530052d052c0a240821061d0419020e1915013802]⟩,⟨2,0x5a22cbaf19f7d368dc,0x100101211001,[.raw 2 0x37ddd7d 19 0x1360131012f012c02230200020d0132020104]⟩,⟨2,0x1edc8479db9a9f9f910,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xd079cd16cbc49177f0,0x1021010100111,[.raw 2 0x1f777d5 21 0xa3205300a220221021902160213020e0f11013102]⟩,⟨2,0x27693b1c59ac59355c,0x110121000111,[.raw 2 0x35ddfd5 21 0x1930052d192c012a0a240a1f021b0a0d3c11013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13981.length) := [(0xa5b494aa53312ef810,1,39),(0xb0c8fe1a7e0f09f7a0c,1,47),(0x1be2da7708ef9af61b92,3,57),(0x31eb31023f7bde89e1a,13,49),(0x2ece4130e92261438c,14,39),(0x96a52ec6f3228e8c48,15,49),(0x494a71a05e057b67230,15,54),(0x35bc8e2e844d1fbfa0a,16,54),(0x111a5ef0708504d3e30,17,29),(0x1f924956d0be8444844,17,56),(0x1e0b41a475bf4958f9c,19,35),(0xecb24caf41415d7a78,19,55),(0xf6e337c430c47ecf9a,21,50),(0x6066fd90eaba30e630e,22,50),(0x2a3e187e8360984871c,22,57),(0x2de616fd6ca3ae6f450,24,34),(0xab93e08eac71658624,24,52),(0xe24969a4c4b2a3ee20,24,54),(0x2583b0f5bfa2edaab0,25,25),(0xc1a1aaed7c95375a024,25,36),(0x606fd6c0dfc1476ad6a,25,43),(0x7522d1862b61789c,25,44),(0x320bb84ba6e8c3b0060,25,47),(0x20686e6384d63910efc,25,49),(0x24d384408ba91f88cc,26,39),(0x2dd5a1d5cc403b33e74,26,47),(0xab730b2819afca1613a,26,54),(0x2fb749edc2ff91f3378,26,57),(0x7030b9d1aeb72b5132,27,52),(0x2aa033ecd0a9d96b10e,27,54),(0x4c668c67a9d493b36c4,28,34),(0xd0012a133793b7ed9c,29,29),(0xcc40677cc2814c4dd0,29,32),(0x432eb2901fa6b354a2c,29,33),(0x2a124e0096da5e36d2,29,39),(0x63d0d7ff1d06fdb8d62,29,44),(0x68f605d75f5aea4bd76,29,49),(0x1e0997a2240aef65192,29,52),(0x3a032e1a8a30b55cca6,29,53),(0xcef4cfbcf31bd6ba9ba,29,54),(0x117a14f475f6053c73e,29,55),(0xd9df80c453319c6fd18,29,56),(0x3ad26471f1bc2b6e1ec,31,34),(0x1f19cf0f346a116e264,32,34),(0x8847679471e19ab7958,32,36),(0x61cfd5d493a462ccc9c,33,34),(0x8314a5c868079fefd2,34,39),(0xf1c42b51afb22d562b2,34,48),(0x20b8e821ca5cf1e39a62,34,55),(0x1a2fa004a86d78461f3c,35,36),(0xb0573e3db9196eb09ea,36,49),(0x108c1db61c4aceb7584,39,44),(0xf2dff9ee113b7805d9,39,48),(0x5ab60949f130499122,39,55),(0x6163377417e15c1c64,42,50),(0xa43ab528e10b91f2a4,42,55),(0xfb64059ea33e7ce09d6,44,44),(0xe8162f1510161b914d1,44,47),(0x11ddeaa0e96ca21794bd,44,49),(0x5aafb0fa18604b98b1,44,52),(0x60c2d16033565a16fd3,44,54),(0x5dc1f9af9872b3706ac,44,56),(0x16f77960728cbf7a304,45,49),(0x10cf4ab7d650c21758a1,46,57),(0x966f5ff854c0919bc99,47,48),(0x19942c777b138d46768,47,57),(0x1cd00e556b55de9caf0a,48,49),(0x303c5ed8626bae1a46c,48,52),(0x516f919eb4a950d6057,48,54),(0x14de8b35cc271446a0d,49,49),(0x1907a7a4e7050f11e294,49,56),(0x28d135599eb5730aa5,50,52),(0xff57e4ddfe506212d51,50,54),(0x63b69d20025d0c836a1,50,55),(0x1d5a9a08fa52b573efc,52,52),(0x8cd11b3c2cee9f22234,53,54),(0x2394b2b5f4d1bdf6361,53,56),(0x6a711248a32e9844ad4,53,57),(0x7fb54c3328e3993c9b,55,57),(0x152cc2e693a84b96b99c,56,56),(0x6a79dd8759d904726ca,56,57),(0x35963d5360a1a4bf466,57,57)]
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
theorem conclusion : AffineWireTree.Solves t13981 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13981

namespace W113Vega13.C00.N13984
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13984
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13984.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x7a5d2f29de22007314c,0x1100120111100,[.raw 2 0x17df55f 19 0xa3b053805360a2c04180213040f140f013902]⟩,⟨2,0x24d2627d82cc057ad034,0x120101011000,[.raw 2 0x37ddd7f 21 0x13102053b0a3205300a22021d021a041502131411]⟩,⟨2,0xaa5b69fb8272f292840,0x1120100111100,[.raw 2 0x17df55f 25 0xa3b0a370a320f2e052c1e22042102200213020f1e15013902]⟩,⟨2,0x881c236af028c67a82c,0x1110010001112,[.raw 2 0x15f7f57 10 0x13b020139012f012c06]⟩,⟨2,0xcc4df03d95c1a58bb08,0x1110010001211,[.raw 2 0x15f7f75 10 0x13b0201390137012c06]⟩,⟨2,0x36ebf0373981675493c,0x1120010001111,[.raw 2 0x17f7f55 29 0x13b02233919370f3219310a2c14240a2314220220021d021904131e19]⟩,⟨2,0xfd292aaf6e08f559860,0x1001010121000,[.raw 2 0x1f7777f 23 0x13802053b0a320a2c14240821061d021a0219020e1913]⟩,⟨2,0x19c10470a1d5b24b704,0x110101020111,[.raw 2 0x35ddfd5 23 0x53b0a320a2c14240821061d021a0219020e1913013802]⟩,⟨2,0x18e78ed9c9c53bcfdec,0x1011010201011,[.raw 2 0x1d77f75 19 0xa39053805360a2e142208160213140f012c02]⟩,⟨2,0x1ece349bfe4aa740378,0x11012000011,[.raw 2 0x3d77ff5 21 0x13902013b02370136012e022c0223020c02060311]⟩,⟨2,0xfd7a8a71b1a3811bf00,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x268dd7c7c761cef8938,0x12011000011,[.raw 2 0x3df5ff5 8 0x139020137020b04]⟩,⟨2,0x3f21241ad8efbc16e80,0x120101011001,[.raw 2 0x37ddd7d 12 0x131012f012d060132020104]⟩,⟨2,0x15ede75d19ced8e0868,0x1101110002,[.raw 2 0x3f5d5ff 10 0x139012f012c06013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13984.length) := [(0x1ebf36f88b24ce0d6660,1,18),(0x1f1ebdba5d7b3688637c,1,19),(0x1d7ba552ee00a9534340,1,24),(0x3131f18dab6e167bd70,1,39),(0x44a8c6ecd74dd9837c,1,42),(0x15775f2e68da755af190,1,44),(0x8876f2d7ad34cc8d6706,1,56),(0x1538dc6dc8c242fcf4c6,13,54),(0x1c621f68a04b7fdf8268,14,35),(0x2fcb768232da5de02028,14,55),(0xcceaa53495b10fcab6,15,54),(0x706266e9de3dc190b90,16,35),(0x4eda3cb93906e4fef194,16,55),(0x1ab41c3bdb226efa14b8,17,34),(0x6bf0aa978f44943ba30,19,25),(0x233fedbe6b37342f8ad8,19,44),(0x3193af4db1c2e544b850,19,55),(0x2d0de3d643c03ca82d18,19,57),(0x4bcd260a79f0507f3e70,22,36),(0xcdee123b94e85aacada,24,54),(0x204c489b8c0469e41750,24,55),(0x94b671459e0eda707450,25,36),(0x24695cd9eb523ca5777c,26,49),(0x2c8721162d01a97f19fe,26,54),(0x386dc1d2275b3afde7a0,27,34),(0x1a2786d61bdfebd4f17c,27,54),(0xd2a1131bb33fabade8,28,34),(0x1ad1c3211faab179f9e0,29,29),(0x4aba17ad227f2033cd8,29,33),(0x7ef896b4bd0771ddc658,29,35),(0x153b91654c8591b7cf78,29,44),(0x3b28de6ddfcfff76e364,29,49),(0x6c26e47b1705eeb5b53c,29,54),(0x5188fb9b48dd8f0c6760,29,55),(0xe5ca38feee812877ecc,29,58),(0x4da8e1e6564e1ace3bf0,32,34),(0x3a07c4d4013d1bde3d50,33,34),(0x22f163e8c5534eaabf0,33,44),(0x162d039e12bd308f17b0,33,59),(0xb5e82bc33e5393577328,34,34),(0x6b8942364d73d459558,34,39),(0x2f84d996f9fca59a5ff4,34,53),(0x3dce6ff3e1b4658f76c,34,55),(0xdb44b2bf24e9a8f85ae0,34,58),(0x5778cc6b39ccebe93f00,35,36),(0x61ddd41f299223fb1c58,35,44),(0x88b22657d6a5f3b17208,35,50),(0xaced98ac54778ef56010,36,36),(0x288fd331c352331c3bc,36,39),(0xb1af1a0decfa69a78224,36,47),(0x7a6e00bdc25256e40540,36,57),(0x3a52795089dfd4ce6d34,36,58),(0x3d7f6e89dd2df7cef88,39,44),(0x4e03ae981ce5a7d971e,39,45),(0x5380a16f025dd74b624,39,48),(0x87c4583ef582125588,39,50),(0x9764abd57337a45024,39,57),(0x103e3c202d6d41ddb4a,41,54),(0x170da4e6695d93cde83aa,44,49),(0xd2df76f6560010082ccc,44,55),(0x87782be884ee0b2c5230,47,56),(0x5338348e8a1d6ddc2d38,47,59),(0xefe43838ac6b4f384e0e,48,49),(0x2a7af501db1684eb274e,48,54),(0x7e49bab3a0678d49fc16,49,49),(0xd5e48ba43a4a7304ba68,49,56),(0x23f3a5e34daa1215a23e,49,59),(0xc80009ee9b1860743d88,50,54),(0xeadae9811b11468aec30,50,55),(0x1c226ac55ab3db3793f5a,50,57),(0x20f3b866871face35b62,53,55),(0x37870ecf4fe97975b152,54,56),(0xc580097d9e6d7c5a159,54,57),(0x19a4408acee050602213,54,58),(0x2dd24cbfa3349ab16ed4,55,56),(0x7b2e73d4c586d941529a,56,56),(0xb3306913510b372f528,58,59),(0x1a5c551c68f758b6db72,59,59)]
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
theorem conclusion : AffineWireTree.Solves t13984 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13984

namespace W113Vega13.C00.N13985
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13985
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13985.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xc8c8ad780b62310898,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xbccab0950403a839f54,0x120101011000,[.raw 2 0x37ddd7f 21 0x1310205320a240a22021d021a02160215020e0f11]⟩,⟨2,0x73877a93199ce31a6b8,0x1001010121000,[.raw 2 0x1f7777f 21 0x138020532052d052c0a240421041d021a0a0c0f11]⟩,⟨2,0x4d163b03e31fa9719c,0x11012000011,[.raw 2 0x3d77ff5 10 0x13902012c020c020306]⟩,⟨2,0x1baeb34786cc658e90b,0x1110210001111,[.raw 2 0x15f7f55 10 0x130020c020b06013b02]⟩,⟨2,0x2d4c14074370ee353c,0x1001020111000,[.raw 2 0x1f7f57f 21 0x138021930052d192c012a0a240a1f021b0a0d3c11]⟩,⟨2,0x5b02be5ea08f5462d8,0x1100120111100,[.raw 2 0x17df55f 32 0x2338193646350a2e502c5024081a08190c18021304122010180f01be1b013902]⟩,⟨2,0x26523270d4afdd1c5d,0x1120100111100,[.raw 2 0x17df55f 25 0x53705350a320f2e052c2822062102200210140c1e15013902]⟩,⟨2,0x1a67fd61772f421151a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1955a2a3b7ce00b1d4,0x110010201111,[.raw 2 0x35f7f55 12 0x12d0222020306013b020c04]⟩,⟨2,0x12dd42f980c388b6260,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13702013302]⟩,⟨2,0x17e53bd9c4cf1f842e8,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224020206013302]⟩,⟨2,0x1f691fc5c3f45420d9,0x120100111100,[.raw 2 0x37df55f 10 0x1310222020206012b02]⟩,⟨2,0x808c2cb6b4892ec94a,0x10010201111,[.raw 2 0x3df7f55 12 0x13a020104013b020c020b06]⟩,⟨2,0x20dd392165c9a2c9d06,0x1010010201111,[.raw 2 0x1df7f55 12 0x13a020c020106013b020b04]⟩,⟨2,0x30809b31e9ad0cef666,0x1102111000,[.raw 2 0x3f5f57f 10 0x13b020304012d020c04]⟩,⟨2,0x2f99f1f80dc38ba4aba,0x1001102111000,[.raw 2 0x1f5f57f 17 0x13b02370136012e012b0223020d012d02]⟩,⟨2,0x39c9841acf46e4ca16d,0x110210001111,[.raw 2 0x35f7f55 10 0x130020b04013b020c04]⟩,⟨2,0xa99b8574bcafd36d38,0x110121000111,[.raw 2 0x35ddfd5 21 0x1930052d192c012a0a240a1f021b0a0d3c11013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13985.length) := [(0x51252076bd2f650d84,1,16),(0xe94f14de9f74f758678,1,33),(0x17210c3081301ff6000,1,39),(0x24ee7fdcf2b4286d01ca,1,53),(0x45b27d831184616729c,12,19),(0x57641548d8fa8f4f2be,13,47),(0xb1a3875d4599e4ef012,13,54),(0x6adff9042101242bf84,14,14),(0xe8794030be31ba0c148,15,49),(0x991f3d46fa237f3b400,15,54),(0x946ecb6c04d099e68c8,16,26),(0x32a200b991965067a1c,16,33),(0x1e0242886be8b4497b6,16,49),(0x11fb615561a8c17d962,16,54),(0x2245db85a71ad361874,16,55),(0x28d3284d1f507ef4010,17,34),(0x16b18e24cbee9817958,17,44),(0xdad7b6f59137ccd3e6,17,55),(0x200fb73dcc770fd0cca4,18,34),(0x9c1600f47f0aedbf364,18,36),(0x819452d0345fd67992,19,44),(0x25ab58881895f2209598,22,34),(0x31c4d25aa4cc95c0b230,22,36),(0xf8c742198d09b5d1520,22,50),(0x3daa96e26f228cb06b0,24,35),(0x1cadece0441035cad2,24,46),(0x6d6948d29cb78dcdd6a,24,49),(0x2eb9385fe0bc40f7c80,25,46),(0x5985f39d6ffb5f6c594,25,54),(0x99d5202880a08a4f50c,26,46),(0xde88e60147627e0e02,26,53),(0x74f21cd32fca70f06c4,26,55),(0x19ce9905a3b75aa5f1c,29,33),(0x2282e533a4904f3c6a44,29,35),(0x3462030ee97ea763b5c,29,49),(0x1cb6d7810d8296516bb4,31,34),(0xa2aec423e258fb23a44,32,34),(0xb8bbfefc74aec649c3c,33,34),(0xc8c9f946f6eeef79dda,33,49),(0x1ea732ee70f818f0a88,34,39),(0xe9ab0090d117ac8c3a,34,58),(0x109bac904a20d6a29c28,35,53),(0x1be1872569b41bb9a36,36,39),(0xc5dbb5204df79b517ea,36,46),(0x12ba1e34c222d1ae2416,36,49),(0x99677389e86e99fd6d0,36,54),(0xf6a28adce12a5fdb18e,36,58),(0x118d1aed3c4a2a315e0,39,44),(0x24a430a25bae45dde6a,39,50),(0x47858d122ab1046eb8,39,56),(0x175024a1d77b036c24,39,59),(0x207d8551fc1d99426c6,43,43),(0x13cf80a61d137b71a664,44,49),(0x2f5fdb1a7797ae2fbf29,44,55),(0x198803c57aab9deeaa92,44,59),(0xdaa2975e3b3d3b55bff,46,46),(0x1b6c95d12182e7e69c57,46,55),(0x352adf67a2b4537a84f,47,50),(0x42fcdbc153a36a27d60,47,56),(0x613de0a2a79db9cc19d,48,48),(0x1ae157d16fe007ea9481,48,54),(0x53adcd0b644b393ccd1,48,58),(0x6eb1266c558329c94e6,49,49),(0xfa1fc8c79f706a8642d,50,54),(0x15e33cf1c51a239f01d5,50,57),(0x7c67fe8411e865f6a7e,53,55),(0x541c5d5f04255fd2b6c,53,56),(0x41a1160307380c2db99,54,56),(0x11c6e8bf68b14153a49,55,55),(0x61484e15489ba377c29,55,56),(0x2b3a51334ee78eacea19,56,56),(0x1fee1f408dc9fe3d54d7,56,58),(0x3a678677d8eb5135ba0,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t13985 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13985

namespace W113Vega13.C00.N13986
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13986
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13986.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xcb9de544d8270ad65ecf4e,0x120101011000,[.raw 2 0x37ddd7f 19 0x131020a32052d0a24021d021a041602130f0f]⟩,⟨2,0x5e88b46d9761be81e2c46,0x1100120111100,[.raw 2 0x17df55f 32 0x2338193646350a2e502c5024081a08190c18021304122010180f01be1b013902]⟩,⟨2,0x17e7d144a94d45e2ef0638,0x1001020111001,[.raw 2 0x1f7f57d 25 0x138012f012d06013a0136023201310130012d012c02010211]⟩,⟨2,0x39571b965f5d9609c6f336,0x1001010121000,[.raw 2 0x1f7777f 21 0x138020532052d052c0a240421041d021a0a0c0f11]⟩,⟨2,0x1fe58342c36f9f2fbc0550,0x1021010100111,[.raw 2 0x1f777d5 19 0xa32052d0a24021d021a041602130f0f013102]⟩,⟨2,0x11a1d9b0b68aa3b16eac08,0x11012000011,[.raw 2 0x3d77ff5 19 0x1390202370136012e012d012c0223020c020f]⟩,⟨2,0x1ed4630d32251822d8ec5a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x45fe6035d3017eccc9e0f0,0x10010201111,[.raw 2 0x3df7f55 23 0x1300223040a3a0538053614320a310a2c061304121e11]⟩,⟨2,0x39aa143c8d4e15579690de,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2d012a012946240a210a1f0e1b0a187811013802]⟩,⟨2,0x42b3107ca17f0dd760fec4,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0xdd6ee9059877531958106,0x1101101210000,[.raw 2 0x175ddff 23 0xa3a0538053614320a310a2c061304121e110130022304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13986.length) := [(0x4fedf7fdaa74a43261ab24,3,53),(0x53f9aac83aba252608ce0,12,14),(0x99c97d3af3ca4c9f14468,13,49),(0xe75ef70e394bcdc85b07e,13,54),(0x652bcf923da28f7916f9b0,14,14),(0x14e92d56c1ba3111773e58c,14,35),(0xf000420f7e9b5ba97c824,14,58),(0x5fffc116bc3cdd655ac6b6,15,49),(0x2b5ec25074de967e127398,16,22),(0xf88c893793c1abf84bb58,16,26),(0x56d3cdda3e848fffe3324,16,33),(0x74f8fd095611abccec4f2e,16,48),(0x3d3287010cabf35837f28e,16,53),(0x19da782cd9c32fd696111c,16,54),(0x33483f4c1227b79b56f9850,17,34),(0x2ea4634a0be60ac85d11ba,17,44),(0x3238bff24a2cce8a459b28,17,50),(0x8399776b73fa6cf82a6e2,17,53),(0x16de0c93712cfd01dd34760,17,58),(0x12375e3b0ae793a5224ee0,18,34),(0x1ac057d61b3a2698afe6344,18,36),(0xc0c24441f943d7d672f660,18,50),(0x2464fb030dc3c281094f92,18,58),(0x10f4efaed515e00b282272,19,52),(0x5803f75ce32f33098cad4e,21,58),(0x215e749c5baebea5d0a2da8,22,34),(0x66b94a2abd642fcc647cf8,22,36),(0x413bdcf85f5a78678e880c,23,34),(0xc85a557f1352b79e1cb7a,24,55),(0x1929a1e214d7d94cce2d94,24,56),(0x74b5c05ee95ec31b0f602a,25,47),(0x203805a350cbb6b3ab14b8,25,52),(0x78db0359cba68f3ea0cfb2,26,49),(0x30137d0cc81dc6e593de2e,26,54),(0x5002fadeb66ac2eb4d68ee,26,58),(0x15d2ca9196b04a85ff2624,28,34),(0x47714e782b8f8e7fcaab78,29,35),(0xa9b6018e949870abdbc480,29,49),(0xa5541a2075755d4faf4684,29,54),(0x1305861e9f5180b1ab2860,29,57),(0x1f081b079a4242c138c2bc,31,34),(0x2e2bc80f31c7e2f5dfe17c,32,34),(0xdd8ae40a19d65b61cf4190,32,36),(0x61c828bed7916d25690138,33,34),(0x12f0a22bbb6407e32f3af6a,33,49),(0x305210a1a996c334a0ea3a,33,58),(0xb124b60f2fa40457ff8c8,34,39),(0x2b1bf708b2c913104ee5e,35,42),(0x2d657b9608ee8cc7bc4838,36,39),(0x16e1de3203215b79e68dd04,36,49),(0xa2791f9c22b4df6c502d28,36,57),(0xfbf1d3dcb93419cbda239,39,44),(0x64f3e27bade05a7c7fc21,39,48),(0x1ce6d386c6a03eaf03d378,39,50),(0x14d03818b55c50591021b0,41,54),(0x70c8ef4df97d23ca4bd56,42,50),(0x10ed3eaa054e95cdd0b41e,42,57),(0x1608197d7d9eeddc1e263ea,44,44),(0x19dc5e670dcb3996c45be63,44,49),(0x140792465ebe949c3203fb0,44,52),(0x15eb882c96f22cd6aa6ac56,44,55),(0x4b1ddc2faafadac08ca568,44,56),(0xdb8ce4cc452f42d6005e72,44,57),(0x1391c9f033b651364045220,44,58),(0x11ffc7468008220e74d3ecc,45,58),(0x6a8428f4dd1aef905bed,46,53),(0xcfe4b4df494105aac77e95,47,52),(0x2665be48d14b37c420f1bf,47,54),(0xdf96144a888bb62698e877,49,53),(0x19ecc3b2d84904474d831df,49,56),(0x100d62035eb2f1ecd7b5037,50,54),(0x31a1963b2674e2f9bcccb4,50,55),(0x204c0ec31e4b7893fbdeb0c,50,57),(0x21aec081830eadf9fc31a4,52,52),(0x2674fa975c792fa5f7517,53,53),(0xa4491cd98ba704657b85a6,53,54),(0x4c4a86aacba9d1082cabc0,53,55),(0x5c3b5e9129f8426341e4f8,53,56),(0x5803bedcb1074dc58b0d2c,54,58),(0x1bf1e83073de578fae7ef0a,56,56),(0x9a470c5009ee4225973234,57,58)]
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
theorem conclusion : AffineWireTree.Solves t13986 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13986

namespace W113Vega13.C00.N13992
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13992
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13992.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x246f574e42cccd1dd2d7c,0x110101001200,[.raw 2 0x35ddf7f 35 0x13a0201963b64360196356430322c032a0229322401c8220a1d5a1a64190a1802f71b]⟩,⟨2,0x6e932427fa91a6c99d43c,0x120101000110,[.raw 2 0x37ddfd7 33 0x13b023736553414324b314b30142f552e04281423019622381a1e19161601cd1b]⟩,⟨2,0x8cbdfaca66cf6026f234,0x110201000110,[.raw 2 0x35fdfd7 42 0x13b0202ac3503a93301963104f13005d52f0129182804a62404d82202ac1902e8180182123c100e881b]⟩,⟨2,0x1f927bf457babbef9daae,0x120101011001,[.raw 2 0x37ddd7d 12 0x131012f012d060132020104]⟩,⟨2,0x3b186de9b663ee3e06c38,0x110100201100,[.raw 2 0x35dff5f 24 0x13a022204012a01290128012701261421141a461901af11]⟩,⟨2,0x1821b279d09b15be72d18,0x110101021000,[.raw 2 0x35ddf7f 35 0x1310201963b64360196356430322c032a0229322401c8220a1d5a1a64190a1802f71b]⟩,⟨2,0x1bde2ea6bef6c048277c2,0x120100101100,[.raw 2 0x37df75f 31 0x13a022204053714360f310f301e2b0821021a0c19041804170214120d4b19]⟩,⟨2,0x70c8aebafd82e45f250a,0x1001012111001,[.raw 2 0x1f7757d 19 0x53a0534052e0a23041a021904170f0f013b02]⟩,⟨2,0x21bde2838119234107b5e,0x1020100111100,[.raw 2 0x1fdf55f 27 0x53a053814360a31052f052e32240a23041a021804161e17013302]⟩,⟨2,0x43740dc22d784c2db460,0x1000120111110,[.raw 2 0x1fdf557 19 0x53b05310a24041a0219021802100a0f013402]⟩,⟨2,0xfb62bcaa4f5481e6ecdc,0x111201000001,[.raw 2 0x357dffd 23 0x13b0134012f06053b05310a24041a0219021802100a0f]⟩,⟨2,0x1bbcf858d643ae7e056a,0x1001011010211,[.raw 2 0x1f75df5 27 0x143b0a3a0f37053619350a2f052b0221041a0e191e15013a022204]⟩,⟨2,0xd0adc1fc4810756acb68,0x111021000001,[.raw 2 0x357dffd 19 0x13402053b05310a24041a0219021802100a0f]⟩,⟨2,0x15bedc25ae31b8dc10162,0x120111000001,[.raw 2 0x37d5ffd 12 0x13402240401360203020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13992.length) := [(0x3a1ed118ecd6d9d6a2d4e,13,46),(0x28f5344b353703e43c38,14,16),(0x222240811499f0065d368,14,59),(0x134392b3ac9d8eeb077a8,15,16),(0x527647d5785cd7f3537b0,15,36),(0x2126942ffa4f05e303e74,15,53),(0x333c47cc8ded2f417f890,15,58),(0x92c6287320dd6a4cc178,16,16),(0xb6c461db8e6c96b88920,16,21),(0xa49174e7f9da0be869774,16,26),(0x930a850cb4ef3b2a6134,16,32),(0x8d02c65367571fd476f28,16,35),(0x43316485a5b9d10fd2606,16,54),(0x7b21b35de725d6294aaf0,16,58),(0x430a6fd7038d7d47c5d34,17,34),(0x1656dcada9ad1b5a003d4,17,47),(0x1da8a424164508ed770b2,17,53),(0xb1659cf4bfc346cc17d6,18,54),(0x56f78bba6731824eeb2,19,46),(0x2290d08b25ca2e2553208,20,52),(0x12f926f16374df93dff92,20,58),(0x5f1d6fad430c6c0322de6,21,47),(0x17fcc70e887a133c6a87e,21,52),(0x232f0838ad8275d064bbe,21,59),(0x15e9098473851154399b4,22,48),(0x50624b42dd3bc6d228436,22,53),(0xcf8747066b15ce43f64,23,34),(0xa9d04ea90af25d8b09bc,23,52),(0x2a6c5b3f2f19924fd2644,24,24),(0x1ed6ba057a95dc6d9349c,24,25),(0x59fa036f9b1f956c4170,24,26),(0x1cfaea4cb3f37c8e36d48,24,35),(0x4b95aef88bfbf7c3decb4,25,25),(0x9a4620445d6d3b39a990,25,47),(0x410d1ff6c1e4a7597fca4,26,29),(0x6c1eecbdab2f8bd4340d8,26,47),(0x6e9e6e050fe81b681d5f0,27,52),(0x4a49f51b1dc039b3af0e,28,53),(0x38dcbcd293a8d1408d4d0,29,53),(0x2e1496bb96710187178de,29,58),(0x1e3e6f8827e6a3e689912,30,49),(0x786e75b99c1723ff1402c,31,34),(0x4ae103b763bdbf3565fa2,31,49),(0x470aa2ee0de25fcfb5d5e,31,50),(0x2b45df1a35c7ed3857cb4,32,34),(0xac34a8be96289b710ee70,32,47),(0x8be97fd01568ca70df2e,32,48),(0x69aa542a225b16f8b86a4,32,59),(0x96a442780397514f0167c,33,34),(0x7b2db446dc2d87032e6ca,33,49),(0x5ab9dc6d44c209732f18e,33,53),(0x12a463a9b16972eb3c5f4,33,57),(0x3e03d098375fb87ce49a,33,59),(0x16af1d75f769914137bee,34,38),(0x11284f219aa598f79e4c0,34,42),(0x12579beb55674f370d150,36,38),(0x182894de88593f0d41446,36,41),(0x11649c6e3c9ea536290d7,38,47),(0x7f6e151d2e97d09636cd,38,49),(0x1750f4a051283ea9c8a7,38,52),(0x7e90d8be6a79663b1ff,38,58),(0x3a0e1f2398bb6269e4a,39,39),(0x44c1498dcb0aa1ab27ce,39,43),(0x9fd6b63424d3a3355cf9,39,49),(0x8b7ba3e31589b13b896a,39,52),(0xa9701682d13d55ed8665,39,59),(0x5c16fc50b6a611c9751,40,47),(0x370964f7e65a0952c112,40,49),(0x9a50eac50c6fb1d94d4b,41,47),(0x3d3c259bfed30f76dbe1,41,49),(0x1d3a0b80cceca09faab13,41,58),(0x6f8d453d61d5a9ea8f39,42,47),(0x6966215b2beefd05a4ec,42,53),(0x9a64236fac14102ada2,42,58),(0x7f3fe1dc6111567fd929,42,59),(0x3ccf09496dccb0f1ed559,46,46),(0x63c16a880e92b2790ec1f,53,53),(0x2dfd6b392602989ac5802,54,58)]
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
theorem conclusion : AffineWireTree.Solves t13992 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13992

namespace W113Vega13.C00.N13994
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13994
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13994.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x99ce451c932b21627b97cca,0x110102001100,[.raw 2 0x35dff5f 22 0x13a02012a01290128012701261421141a461901af11]⟩,⟨2,0x56ab4427a253bf5428f984a,0x110101002100,[.raw 2 0x35ddfdf 8 0x13a02013b020104]⟩,⟨2,0x23fe3a7d2574079edc806fec,0x110120001100,[.raw 2 0x35dff5f 22 0x13c02012a01290128012701261421141a461901af11]⟩,⟨2,0x8e60fce305688b1c96b3936,0x110210001110,[.raw 2 0x35f7f57 12 0x13c020104012f012c012b06]⟩,⟨2,0x1b7c62127e2f59b0b11a30ae,0x120101001100,[.raw 2 0x37ddf5f 29 0x13a02053b14360f31143001292822021d041a0a1906160210080d3719]⟩,⟨2,0x11439667971656918c13df98,0x120110001100,[.raw 2 0x37d7f5f 31 0x13c0219382336192f232e0a2b28245a230621161d1a190e160a150213641b]⟩,⟨2,0x16d42646247e2d9db9e47716,0x120101011000,[.raw 2 0x37ddd7f 30 0x1310202c53601e130642d162a032901fa22501a321901aa16320d07cf15]⟩,⟨2,0x13bacdcab466f0e3e9f7318c,0x110100201100,[.raw 2 0x35dff5f 24 0x13a022204012a01290128012701261421141a461901af11]⟩,⟨2,0x2f439a6a3db4e506b0fae3c,0x120100101100,[.raw 2 0x37df75f 31 0x13a022204053714360f310f301e2b0821021a0c19041804170214120d4b19]⟩,⟨2,0x790652768bbc7293e91746e,0x21101010011,[.raw 2 0x3f5ddf5 29 0xa3a0a370536053105300a2f0a1d021a061902161915013c0223020c06]⟩,⟨2,0x11ca8f49d1f36b520da9962,0x1001010112001,[.raw 2 0x1f775fd 6 0x13b02013802]⟩,⟨2,0x1627ba52065117d54a684f6,0x1021010100110,[.raw 2 0x1f777d7 10 0x1320201040131020004]⟩,⟨2,0x46451ac4310beab352e280a,0x1001210110011,[.raw 2 0x1f775f5 23 0x53c052b0a240a22021d021a0219021802130a13013a02]⟩,⟨2,0x240802749aca92d7f423002,0x121101000011,[.raw 2 0x375dff5 23 0x139020f3c053a0a3605300a2e0a241423041a06190f13]⟩,⟨2,0x2ff5a376d58e99702fb7052,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x25ac06413735b7b805e6ffa,0x1021101010001,[.raw 2 0x1f5ddfd 27 0x53c0f3a0a3605350a2f0a2b1424041d06190f13013c0223020106]⟩,⟨2,0x85de8943efe3a9b8ee6009e,0x1021010100100,[.raw 2 0x1f777df 10 0x1320201310201020006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13994.length) := [(0x52b74fd9646c821520e08d8,1,39),(0x614eaee17adae4ceaa90fbc,12,42),(0x4adbd9f0fe930e1def460c0,13,29),(0x7d0f0c3f2a181cd0bf895a0,14,14),(0x8d2f1f9d65bc1b4cf5bed40,14,57),(0x184ba0e52cd0e33692dbf89c,15,33),(0x8954d13339d0c19b19bc260,16,16),(0x85c0cc72916b644826b5ce8,16,22),(0x9f19ce6d512f6db46327fc4,16,26),(0x11efbb1ddb39be9abeef9a32,16,53),(0x73c46caa3bf3265cd18a4bc,17,19),(0x2b1d20fffa5746b88b10eca4,17,54),(0x33f45fd5e7c27f00a3b6a64,18,19),(0x4434e480753c86022be75c,18,53),(0x41a2e4f15c13391f3377adc,19,19),(0x26443b38bcaddc86373a10,19,33),(0x32eb4a2f68e206305498770,20,26),(0x4bf51f6519aeba3cea127e,20,51),(0x2499bca3dcf4e9480e53270,20,52),(0xd04d2c6f107ad1ce57eeda4,21,60),(0x57c4181f217b836da824124,22,22),(0x1334f9048f54449de7074214,22,26),(0x26bb2a903c04b3ea1f03a8,22,29),(0x1aeabdc5df59c9e42aea346,22,42),(0xe1facfd3db6d12823231e58,22,53),(0x9f1f3c0be1a17f19c2f912a,22,60),(0xb9d6d535ab29d21a095d3a2,23,54),(0x55bc5d15a743dcb13baf30,24,32),(0x72ed4f5a4fafd78bc05e0c4,24,33),(0x37364751641f8f9a1d37ebfc,25,25),(0x77e2e0a69b6a73c0b77232,25,40),(0x1f86fe52180616b6ddbae9d2,25,43),(0x57216ae3de507bdd4674f122,25,50),(0x4be2ae28a551010994b3b542,25,55),(0x1c3b702e76686f1d3159d4d0,26,29),(0xb91dbb971636ca36b19b4e,26,40),(0x19827d7a0fb5f220986df6c4,26,47),(0x108a05d745d321f7f1fb52c,28,29),(0xa03dd2cbcd6a2744aebd154,29,29),(0xb1675f00d02c5758f0a69d0,29,33),(0x1292dad61c796a1b7d632d4,29,39),(0x6251c72dbaf8b283cda170,29,40),(0x791b9618049cf2edff608a,30,54),(0x16d648284b5897a6a67e1720,31,54),(0x34e6b1978f606cebd3792e,32,44),(0xa992e180a71fdcbc1a417e4,33,33),(0x10d5b650680e0e987c77d04,33,47),(0x510996a23b6ca98526d7ace,33,53),(0x3739504419b148a7c974dd24,33,60),(0x4df2bac09b6000b3ff224b4,34,39),(0x3ba1edee501579c00b34788,34,40),(0xcaf73cfa07e7eae683ace16,34,42),(0xfc41beb01c9fdee1ff5922,35,41),(0x31be4bd809328c21ad3fbb0,36,38),(0x505acacf6964ff2e28c101b,38,47),(0x1348f189bfb711fa8e4d85d,38,49),(0x11e30e3cc691da9775c0579,38,54),(0x530da947ac7780c7f9e5990,38,60),(0x26e479fdf1ae4c715f79807,39,54),(0x843eb8c5ae1c5a57feb0ae7,39,60),(0xb6e44e3bc5f2576779034b,40,47),(0x1a99ea11f99fee0f3c8e511,40,48),(0x168e3f9775bbfa4c390558c,40,54),(0x34b5494eb4657a3b95fdb47,41,43),(0x2c5f46337aaaccdd994a3bc,41,47),(0x176b43c8e3adc4ebe182719,41,54),(0x115d7863e3a3274374c61d7a,41,58),(0xa356429b13b5b1a3325d34,42,47),(0x95c3779737a6576120c237,42,48),(0x20a1e9419bf73da9aa50a93,42,54),(0x2d93da261d79375c8237ac8,42,56),(0x9226406985ca97f7750c59b,42,58),(0x15e922cd0a52f8403182a25c,47,53),(0x10fd14014bff6e23267e2388,53,53)]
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
theorem conclusion : AffineWireTree.Solves t13994 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13994

namespace W113Vega13.C00.N13995
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13995
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13995.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x16ae7ae2b6e6b3d546c560,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13b013a0137022208013c020b04]⟩,⟨2,0xf33a1d484e0a25a96b0d6,0x110101001200,[.raw 2 0x35ddf7f 12 0x13a02013c01370135022208]⟩,⟨2,0x2ea0ab6a4f2e6125527ae,0x110101002110,[.raw 2 0x35ddfd7 6 0x13802013b02]⟩,⟨2,0x55364cef2829eaea3011e,0x1020100111100,[.raw 2 0x1fdf55f 29 0xa3c193a323623310a2f052e78240a230c1a04180a1604104b19013302]⟩,⟨2,0x445acb2c7a5ff81fc3b82,0x110110201100,[.raw 2 0x35d7f5f 27 0x53b0a3a0a3405310530052d052c1e22021e041804101917013c02]⟩,⟨2,0x2439230cb015f95909a16,0x1001010112001,[.raw 2 0x1f775fd 6 0x13b02013802]⟩,⟨2,0x5ec24693f3f64ff903862,0x120101011000,[.raw 2 0x37ddd7f 30 0x1310202c53601e130642d162a032901fa22501a321901aa16320d07cf15]⟩,⟨2,0x2cac3aaf41a01cc3b3ba0,0x120100111100,[.raw 2 0x37df55f 30 0xf3814361935233114300f2c01822202211220041d021804106419012b02]⟩,⟨2,0x29ac5187ac08bf88017a,0x1021011000011,[.raw 2 0x1f75ff5 30 0x12b020f3814361935233114300f2c01822202211220041d021804106419]⟩,⟨2,0x7dea7f27927d911f724e,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013b0138012c06]⟩,⟨2,0x125a0a78d6002d95c0ef4,0x1001011010211,[.raw 2 0x1f75df5 12 0x13c0137013506013a022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13995.length) := [(0x43ce2e7cdcc05235a709e,13,49),(0xdbb3c167729e6ce10ce1e,13,52),(0x1e1784598c35525dd5d48,15,16),(0x121d97a61330a4651f51f2,15,49),(0x198080ae9f823b44245d0,15,58),(0x462043e8c0fcc5809ee9c,16,16),(0x12a5440d48d6d2a249e08,16,22),(0x185414517c0a6655956f94,16,26),(0xe08eae51add7306a3c4ee,16,48),(0xcbf3de8f8f6aa99b0c90,16,53),(0xeb4891cf64fdc4f14dd2e,16,54),(0x1dcb7e689c120a5941bf0,18,24),(0x8dfab94e9b4809f8ba9e8,18,36),(0x52e52dcc8d7af7c69029c,18,53),(0x10d8a739e2e219e872dfcc,19,19),(0x28983e15dd85b135a0a58,19,24),(0x53d11227e52f9d3e07cc0,20,34),(0xd0a16c1e6d2cd7fea0506,20,52),(0x1b18f36eaa464218d2b4e2,20,58),(0x889fe005817bd5ac67c20,22,24),(0x1eae1cec3889c4ea3d984,22,29),(0x1aaad5cc45bf7ec333064,22,34),(0x227d6bab065b7705c2c560,22,36),(0x1bc699205b12eca47f4992,22,48),(0x42b37c397ce422c3a572e,22,53),(0x3e09cfb81d720eed77c48,24,26),(0x20047be00b25e0cdefd40,24,28),(0x609ebee438e0720a2d628,24,29),(0x438c92b60291495222450,24,33),(0x12a462f975ea689645f598,24,34),(0x2045fc9d3229dc95cd8c50,24,35),(0x1199716a01045b3f2828fc,24,46),(0x1efadb97cc02b9db3c60b8,24,54),(0x1a6949840e19cd8176dc76,24,60),(0x126e8271d6cb12e26156a,25,55),(0x133795755c7782290eed6c,26,29),(0x129d43014bd1b8fcd2c370,26,34),(0xe90ad010859e19fbc4d48,26,36),(0x1548100302bcca48084b88,26,53),(0x130092c6c9d63808492f6c,28,34),(0x66682e71aac66b591d57a,28,53),(0x25b6b313c3158b4c1d48,29,29),(0x3c689f59d638ca126d4f0,29,47),(0x1de5ca9a5ca412c43a694e,29,48),(0xd4b6e3798e0cd499590b4,29,49),(0xeeb8a4bdf26cdd7b556,29,53),(0xb21056a2bff36b29e519c,29,56),(0x82f0e64882237a9a291e6,29,58),(0x7e460b02fedaaa8aede28,31,34),(0x5587cf14138b5b97b0df4,32,36),(0x90ea566c19a5632c1c430,33,34),(0x167289d67faa922062b9c8,33,36),(0x29640fc12caf8fbac53fb2,33,58),(0x60303cd12a8d81c3a34b2,34,38),(0x4dda5a49e67442f8ffc1a4,36,54),(0xd0d42eb6839a419d7e9f,38,49),(0x2033929bda242a0c2cdab,38,58),(0x1125974e324f9e44658a9,39,53),(0x6078edd1f6798aae7e9d,39,54),(0x9d5119da9b4938e95c69,39,55),(0x1157bad32b77989934c56,39,56),(0x2e0e826278c873070c7ce,40,48),(0x24adcf9ca99aa6427f3c,40,53),(0x14d805312eef15ad335df,40,58),(0x3cde115cd92a67fb6e5f9,41,58),(0x5f73e4d2797712860d3,42,54),(0xe16137b39238f55825d6,42,56),(0x387ce303691c13f3af53b,42,58),(0x20ec47aa23577adae520df,43,50),(0xb9ca431b008999d1b777d,46,46),(0x9ad9034484650e6c9f572,46,55),(0xcf31428765d0b036ede67,47,54),(0x4289632d0c5884b3c72ba,48,49),(0x319e0a0d127303b7077395,48,54),(0x1b577b48dd9d7aa802b032,49,49),(0x10e8a03357e08267d6c871,49,55),(0x1540c635e84772fe73a071,50,52),(0xee447d005ad4df058c527,51,51),(0x12e00ef7c3fe0058ea1ac8,52,54),(0x17b856a1102d4687873381,53,53),(0x84f51684a81179e0371df,54,57)]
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
theorem conclusion : AffineWireTree.Solves t13995 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13995

namespace W113Vega13.C00.N13998
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13998
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13998.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1b897b74a8fd427f88fe,0x110101001120,[.raw 2 0x35ddf5f 6 0x13802013a02]⟩,⟨2,0x306b06a0952b41be8a0e,0x110010001112,[.raw 2 0x35f7f57 10 0x13b02012f012c012b06]⟩,⟨2,0x6ca0a85f5402206202,0x110101021100,[.raw 2 0x35ddf5f 8 0x131020204013a02]⟩,⟨2,0x40315fbf31e35499dc26,0x110210001110,[.raw 2 0x35f7f57 10 0x13c02012f012c012b06]⟩,⟨2,0x71aed268d581b159064,0x120010001111,[.raw 2 0x37f7f55 33 0x13b0201e13703903603db3103902f322e0e2a022809271420141d01a01904f117]⟩,⟨2,0xaf01e662551ea68d310,0x110020001111,[.raw 2 0x35fff55 33 0x13b0232374b343232019631192f192e192c032a022764245a195a181e1302931b]⟩,⟨2,0x347136b2d833b74b7e8c,0x110101021000,[.raw 2 0x35ddf7f 27 0x13102373a0f3714360f350a30192c012a0421161a0213040e5f17]⟩,⟨2,0x1d2334df9cbcb744bf70,0x120101011000,[.raw 2 0x37ddd7f 27 0x1310201963b7d3a02ac36019630122a0729461a78163c15078413]⟩,⟨2,0x13d7f446a200f9dbee56,0x120100111100,[.raw 2 0x37df55f 29 0x143c0a3b0f3605350a310f2f0a2c322202210e20021d020f4119012b02]⟩,⟨2,0xf7c38e641ce8044d7a6,0x1021011000011,[.raw 2 0x1f75ff5 29 0x12b02143c0a3b0f3605350a310f2f0a2c322202210e20021d020f4119]⟩,⟨2,0xa3ee91e2a79ef70abc2,0x1001010110021,[.raw 2 0x1f775fd 6 0x13a02013802]⟩,⟨2,0x8379291b0bc81418f34,0x1001210110001,[.raw 2 0x1f775fd 23 0x143a0f3405320f2f052c2824021d0618020e1e13013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13998.length) := [(0x11b345487941758f232a,13,54),(0x2c505e462e338a0367b0,13,59),(0x6b7a954b2e69f3798bc,14,14),(0x2e1bffa6c0cb6deac60c,14,19),(0x10077a81bdd211f9a5d8,14,47),(0x316472cd8bd189c5eca4,14,57),(0x6bf064e698a2893d0ace,15,56),(0x20ca0f2bbc2c09a2283c,16,48),(0x2ea828131d72f9241288,16,54),(0xdde18e76146ef81ea4c,16,59),(0x39fc310aa52474abcdae,18,47),(0x8f9dc28afba793ff7dc6,18,54),(0x1d4ed46c4b191cb68dc4,19,19),(0x18160a76f363148697fe,19,44),(0x83e512804f3b4e30b72,19,54),(0x2066415c8262ae15b41a,20,52),(0x1c2d71988fc853312014,21,36),(0x3038fb465f975ded2610,21,50),(0xe7bf0e571cfa6ad0dd4,21,52),(0x1e6e30da91add634cbd4,22,50),(0x38dfb5f6189141b1f35a,22,52),(0x40f8b50af91e6c189818,22,53),(0x88299cd73de80ee3f51c,22,60),(0x2a8a31b6b3c54f91b8a0,23,36),(0x58b90236ea39afa352a0,23,50),(0x4404830e744fb491ce02,23,52),(0xa4c1ad1880edc191c10,24,24),(0x1a3c8f25c863ce020d68,24,55),(0xa0e128aaf103cd85cb4,25,29),(0x6438f1ae36ec5a89f138,25,36),(0x3055efa2d2e46ab22ca0,25,44),(0x9ba084bd9525e33f48d8,25,50),(0x96390590c87429ce858,25,54),(0xa2e7cd350d1550f293b0,25,58),(0x2a6c41df5dcee6e48048,26,34),(0x73462b4a5ef6e61a6600,26,44),(0x442d6bb59f83bff469cc,26,53),(0x10228d527a7b6b2ac4e58,26,60),(0x4dd00eda6f2a37d1f1a,27,49),(0x2aadc69112e9adc9714,28,44),(0x11b85f0fd001ad62dbaa,28,49),(0x1f6e94672fa14bdb789c,29,35),(0x30f1c78be3486c5a40b6,29,44),(0xdb0210145515bd7c3b0,29,46),(0x3748dffb4510a2c973c4,29,49),(0xdb0210145515bd7c3b0,29,52),(0x2f8f827c16082dfa196,30,54),(0x167936dcbf21f11032ca,31,49),(0xde70ed405041bf05322c,32,34),(0x1b643ecc53746f6cab26,32,44),(0x45c6213e086125d50e04,33,34),(0x1dfc5f3430fe21ceeeda,33,44),(0x29cb72a8f1e12eec146a,33,49),(0x2d8e6dfdc63c2ad161a0,33,52),(0x623b24c729ae4bf22162,33,60),(0x2d23c7ab3936e27b28a,36,39),(0x10b654141c9a0e45ca72,36,40),(0x24ac77b8f47652e04a4,36,41),(0x125ea2c51d24f85fae2a,38,49),(0x9737f3438add791155f,38,59),(0x50477a95fc9fb274008,39,44),(0x553bb2c9b39647ad568,39,50),(0x2b9ef80ad5f76c0376c,39,52),(0x6be301ab7f292fd8085,39,54),(0x18613c8c24300bdbe59,39,55),(0x3c8548a22b81fd9ae4d,39,59),(0xca9bc0dea26d0f30b31,39,60),(0xf4b914d02bd790853f1,40,47),(0x422846e27fc60290789,41,55),(0xc9fda7e4c77fbc26b16,41,56),(0x7dc136b9149e27e3620,42,47),(0xefa3d7f6ecc05c86392,42,56),(0x390bc7aa35723dd1c559,43,52),(0x2e6d65c9e1964b008bef,46,53),(0xa1bbe0f0332c7e487df,47,53),(0x4c199a0cee3d4f2950ae,48,49),(0x33b74483b63ff435fde8,52,56),(0x42fed610e224e1edc2c5,53,56),(0x660e3dba5f4e9b59848a,55,55),(0x8c5bbfba081fcea37bb,56,60)]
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
theorem conclusion : AffineWireTree.Solves t13998 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13998

namespace W113Vega13.C00.N13999
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13999
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13999.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x5c4db0777d7da283bb0128,0x10110201110,[.raw 2 0x3dd7f57 12 0x1370222020306013c020b04]⟩,⟨2,0x1603e4b465a7f50a041f5b8,0x110110201100,[.raw 2 0x35d7f5f 33 0x193b143405320a310530052f0a2c012728240a232822042008182d1b013c020104]⟩,⟨2,0x38f0a3670f61afedd59052,0x110110201110,[.raw 2 0x35d7f57 17 0x53b0a22041e021d021802100f0d013c02]⟩,⟨2,0x12f8b0664fff9c729d8b6d2,0x120010001111,[.raw 2 0x37f7f55 39 0x13b0208fe3c06873705bc3603db3104a62f02ac2e2229062819277820781d3c1801b4140f851b]⟩,⟨2,0x5107b2470648b3b767891c,0x110020001111,[.raw 2 0x35fff55 42 0x13b0207e83c06d23707e83406b93102de2e02de2c30292f270a9424059e1909ba180a1701c8131bde1b]⟩,⟨2,0x8f4d92afbc03685777991e,0x110010001211,[.raw 2 0x35f7f75 25 0x13b020a3c05380a370536052f052c041802130211020e1415]⟩,⟨2,0xbf730d9dceb33e300b04cc,0x110101001210,[.raw 2 0x35ddf77 17 0x13802013c013a013501320130012c020d]⟩,⟨2,0x18d85edd7acc6c52c164132,0x120101010011,[.raw 2 0x37dddf5 27 0x53c143b053805360a2e052c32240a230e1d061928150132020304]⟩,⟨2,0x3c90d934e3c32e9246788,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xb23b48589caa8dc68ae704,0x120101011000,[.raw 2 0x37ddd7f 27 0x1310201963b7d3a02ac36019630122a0729461a78163c15078413]⟩,⟨2,0x44a45795ba9ca6a87126b4,0x110001021011,[.raw 2 0x35fdf75 25 0x13c013b0131020108053a0532052c0a24021d0618020e0f0f]⟩,⟨2,0x87e8cfbbc3be11486787de,0x10110001112,[.raw 2 0x3dd7f57 8 0x13002013c020b04]⟩,⟨2,0x4be21b25855bd741849dde,0x1020100111100,[.raw 2 0x1fdf55f 29 0x53c053b0a3814360a31052f052e32240a23021a041804161e19013302]⟩,⟨2,0x2e2740b444788be8a5df68,0x121011000011,[.raw 2 0x3775ff5 29 0x13302053c053b0a3814360a31052f052e32240a23021a041804161e19]⟩,⟨2,0x2dd7415792d7d3e373dab0,0x1021011000011,[.raw 2 0x1f75ff5 25 0x12b020a3b05360531052f052c0a220420021d021802101415]⟩,⟨2,0x2b72e5151f17516cd3c8fe,0x1021101110000,[.raw 2 0x1f5d5ff 39 0x8fe3c06873705bc3603db3104a62f02ac2e2229062819277820781d3c1801b4140f851b013b02]⟩,⟨2,0xc5d5f32c451a1b988f4e8,0x120100111100,[.raw 2 0x37df55f 25 0xa3b05360531052f052c0a220420021d021802101415012b02]⟩,⟨2,0x1aef49e036ca639f6818e2,0x121101000011,[.raw 2 0x375dff5 29 0x13902033c0b3b03370536023202310230082e08241023021904180c19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13999.length) := [(0x728c8d25e0c9c2cef236b6,1,42),(0x2f79242269bc46acbe82d4,14,14),(0x675fc5040f9801aeb82508,14,29),(0xc00f74a89f0bc1d94f7bc,14,53),(0x330257eb88ae529d42722e,14,58),(0x273a0825c2d8a78d2a526f0,15,56),(0xf2664d087540023e9c3570,15,59),(0x1ec1deb8823f23477876248,16,47),(0x496f3a287c1e1482722e694,16,54),(0x24f585adccb5319100b095e,16,59),(0xf2044ecc93991c4df61c8,17,44),(0x862b5844538da792564366,17,53),(0x8e75a2a277e2ee81de6d04,19,44),(0x10c43616c06569f8985f41e,19,54),(0x1c53ccd56f037369f0755b0,19,60),(0x1285972e784f80e4b094db4,20,24),(0x1183c928b9073761d33a788,21,59),(0x50826feae60fd9a0f0f378,22,24),(0x21f6030ab69629ede3eeb98,22,36),(0x57578913efbff696c29664a,22,52),(0x2688c8ca6ec6b9b3e0e711a,22,59),(0x4a958de2779a729bca2cf8e,23,50),(0xff78fc14da6a29c711c690,24,28),(0x192bb20626e18fe5041000,24,38),(0x602db59f5d60a0b5948b0,24,39),(0xf25cdc30a926824bcef7c6,24,46),(0x196881c9a5b6e3cfab57ae8,24,49),(0x43dad1f257b955df172540,24,54),(0x49c36ab04b8ef99b186dd12,24,60),(0x8d2975740da27fc69e8cc0,25,25),(0x2d68eac2cb6ecf8e1472016,25,55),(0x17c1229afc28d03951b4cce,25,60),(0x136b1959e1fa9c7bc5cf11a,26,44),(0x218feefe9358297c73b6988,26,55),(0x2eac0857eb660ccba4d9d60,27,49),(0x1bd52548ce3d68c886ec74e,27,54),(0x24a9b597a7929cbbf76784,27,56),(0x7d7691d65bb26c089479e0,28,36),(0x234a989116ef59e698ce38,28,49),(0x31efb1c2358245a00e709e,28,52),(0x18ecd12973c9c69306d550,29,29),(0x189393bef91d7a9d710a3ea,29,44),(0x2b756c8e359f861e487a5d2,29,52),(0xc6680ad5f18133e456299a,29,53),(0x5135c17c8cbf039b574266,29,55),(0x6b580dc4901a395198abfa,30,59),(0x36cbc139aa6b8513c86f8,31,49),(0x2176550075c51ab76766498,31,50),(0x53ed7e79a28b609d312094,32,44),(0x24075b8988b6f02b01d8bdc,32,49),(0x116ff1aafb43a90c23cb82e,33,44),(0x3c56b167ab524638303d876,33,49),(0x885ee1a2840e5273c3023a,34,42),(0x824f7c76aa4e14d9d1da20,36,38),(0x7a2da0a0074099180d9ef4,36,40),(0x74859196127f0c1d9cbe40,36,41),(0xd3ed7433b6a17c1d7910c,38,56),(0x280ab10c63655310c55e10,38,59),(0x5d48f99bb0b98b501837c5,39,50),(0x21cf4fb72ca0008fc56139,39,52),(0x5bda2cd090f31f8276c56,39,53),(0x9e3b27ec36d942d57ef142,39,56),(0x181e891aee66b33f69e543,39,57),(0x4d57d80f9c794498b6c081,39,60),(0x5a471a6d3a6112b54b90dd,40,49),(0xb360418f41b5bcb0de48d,40,52),(0x5269f0e1b9ff6f655e403a,41,56),(0x63dc4c470aa91090333fdd,41,59),(0xaa8d1f32240d681e51a8b5,41,60),(0x884df12218a2d2dbb2536a,42,56),(0xee59b8310f67b90209429b,46,53),(0x23238b2e84c3de580b731b5,47,52),(0x141cee9f523ade2b5ec45aa,48,49),(0x4471071d2bcd19aa7be4342,55,55)]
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
theorem conclusion : AffineWireTree.Solves t13999 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13999

namespace W113Vega13.C00.N14001
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14001
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14001.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x24333295def5c565e8,0x110210001111,[.raw 2 0x35f7f55 8 0x13c020004013b02]⟩,⟨2,0x6629d77706d654e810,0x110101021000,[.raw 2 0x35ddf7f 27 0x13102373a0f3714360f350a30192c012a0421161a0213040e5f17]⟩,⟨2,0x2fa8ea9a3e75937bd0,0x110101001120,[.raw 2 0x35ddf5f 6 0x13802013a02]⟩,⟨2,0x42cc906537b5fca43c,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013b02]⟩,⟨2,0x90567fbc9590dd3684,0x110210001110,[.raw 2 0x35f7f57 8 0x13c02013b020004]⟩,⟨2,0xc73ea83047230b6270,0x120101011000,[.raw 2 0x37ddd7f 26 0x131027d3a02ac3601963001962d122a0729461a01b416078411]⟩,⟨2,0x26a55b05092c30a34c,0x1001010110021,[.raw 2 0x1f775fd 6 0x13a02013802]⟩,⟨2,0x4ad63eb2648124cdbc,0x1001210110001,[.raw 2 0x1f775fd 33 0x143b7d3a0a3614355f3414320a304b2f142c012a01f0240a1d201801be1b013802]⟩,⟨2,0x1a64d9d01be0d35c18,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13b020304012d02]⟩,⟨2,0x1628b068d0e7701b20,0x120100111100,[.raw 2 0x37df55f 27 0x233c19360f35053414310f2f0a2c0a246e22082116206917012b02]⟩,⟨2,0x7c69825cf6593bdd4,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13b02012d020304]⟩,⟨2,0x19c932ddf920c7f850,0x1020100111100,[.raw 2 0x1fdf55f 10 0x1360224020306013302]⟩,⟨2,0x37da2092a630947a34,0x10010201111,[.raw 2 0x3df7f55 10 0x130022304013b020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14001.length) := [(0x7fac92f78d0fd5d4da4,3,50),(0x933058443ddd221048,11,19),(0x1b08a1924623239270,11,29),(0xf6d5d907ef56abc7f2,11,56),(0x665176f79c6dfafd40,12,19),(0x4023e7d09990f0b1c8,14,14),(0x6f1033a115f8ba79a0,15,49),(0x143e7dc0857bd25a604,16,56),(0x14d20d31cc6c6f6e8c,17,53),(0x1f89a70522d106abaa0,18,34),(0x258b866cffb37ff498,18,47),(0xc0f0f94f2e71257250,18,53),(0x169bb4d1da0d829b468,18,54),(0x5f3999ffb4b712510,19,19),(0x47aea70cb5d52e6d20,19,44),(0x7599e318ca8a6edd62,19,56),(0xd60da96c6b731f41a8,21,36),(0x336b5dab4f1b94a338,22,34),(0x2a895ca21c2eebc15f0,22,36),(0x6234c66dbc7ad22768,22,50),(0x152cfd57c3ac78a42c0,22,52),(0x42b6e22fc5b3c8e39c,22,60),(0x80ceda862eff7dc38,23,34),(0x71b78c36a7930c5bf8,23,36),(0xb166eb9aac94a79808,23,52),(0x130d5799ea74ff78f8,23,53),(0x6f2973d46e7b2a8b48,24,35),(0x11c76b20c471312870,24,50),(0x167b6edc0b712a5450,25,54),(0x30b98b5f2b74ff6dac8,26,34),(0x1247465caf71b8439ec,26,53),(0x2e4a06551aa232c1e04,26,60),(0x79a234acce64ddbdc0,28,36),(0xfd03cb6377b3e3a5c,28,49),(0x665176f79c6dfafd40,29,35),(0x9a85eda98fb716040,29,44),(0x12d6dce92a5b9c2b7ce,29,56),(0x14b6892e3048b5dba0,30,53),(0x468a02f582587e52e0,31,34),(0xbf93cfc60261a80ff0,31,36),(0x18c2449c8b0dd3139c,31,52),(0x23ac5902fad0bf3a3c,31,53),(0x1a995695833c3f44e8c,31,60),(0xc021726c0bf8394468,32,49),(0x2797e25808220103a0,32,53),(0x39513296d60b397d00,32,60),(0x73ca7e268772fa210c,33,34),(0x82e6014642f0cc0a04,33,36),(0x67257aa01382ee1c6c,33,52),(0x34b544d58aba38784c,33,53),(0x37decfe38f64e1b91a,34,39),(0xd6656bd065a5c5b678,34,49),(0x23fcd45e7e6f43e8330,35,54),(0x3a626466a2f26dd347c,35,60),(0xc917cdc62348748c2,36,39),(0x10f7c0948f791504fc,36,40),(0x14efeac441d7416cc,36,42),(0x2a11d3f6dea379b318,39,50),(0xb92e6637a26ed16e6,39,53),(0x826910e8c9232aaae,39,54),(0x6eb0227a355bc433c,42,52),(0x1ae04116008de22a0e,44,44),(0x1e83849452aca66958b,44,56),(0x31eb3606c0a32d05c04,44,59),(0x1e9414ed913c2258382,45,58),(0x2a4aedc88600483a54e,46,47),(0x20748297bfcd8383a30,47,47),(0xe6e8ebac10c94a79f4,47,52),(0x18b4b866b6e0fe2af08,48,50),(0xc94e9d1ef99e86b1ba,48,52),(0x147f57a2a2ff28ef314,48,60),(0x1f2886365afec0f12f2,49,49),(0x2094f26f77c2e05fbc2,49,53),(0x343bae866cfb0e6e4a4,49,60),(0x1da5dbdaeac17d8cd18,52,57),(0x122ee800e5ae49d69d7,54,56),(0xb31bbbe0c009e9a05e,56,57),(0x18bcffc6b80a5729602,56,60),(0x39b1841345d07481b2,60,60)]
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
theorem conclusion : AffineWireTree.Solves t14001 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14001

namespace W113Vega13.C00.N14004
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14004
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14004.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x20fdb05e6f0a776a657a0d706,0x120101000011,[.raw 2 0x37ddff5 26 0x13e0219373236193432327d3101290426461a1e160a0f01c815]⟩,⟨2,0x14434f5ff7d7ffc1fdd784324,0x110201000011,[.raw 2 0x35fdff5 22 0x13e02012a01290128012701261421141a461801af11]⟩,⟨2,0xa2040931599033a6d01b6f0a,0x120101011000,[.raw 2 0x37ddd7f 26 0x131027d3a02ac3601963001962d122a0729461a01b416078411]⟩,⟨2,0x345c4629c9a9d43e58765f32,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013b020304]⟩,⟨2,0x4c767023a82834364656032e,0x110110201100,[.raw 2 0x35d7f5f 31 0x53d0f38143405310530052c142414231e22081802101917013c013a013806]⟩,⟨2,0x785175e35d5a8fa59a878598,0x110101200100,[.raw 2 0x35ddfdf 23 0x13e023801340232012f022c022402230311013a020304]⟩,⟨2,0x5315da4c07747ace5f3f51c0,0x1001010110201,[.raw 2 0x1f775fd 17 0x13c013a013501320130012c020d013802]⟩,⟨2,0x703b88ad4f6f2c1a1215a4b6,0x1001010110021,[.raw 2 0x1f775fd 6 0x13a02013802]⟩,⟨2,0x86efb010f4e9e432da5d130,0x1001010120011,[.raw 2 0x1f777f5 32 0x13a020f3c2338233719363235053446311430052e0f2c08211020061101911b]⟩,⟨2,0x2f29744c6341900409ed3676,0x1001010210011,[.raw 2 0x1f77df5 27 0x13a02053d053c463823340f321e2f0f2c3c245023022008183717]⟩,⟨2,0x1de3f50bf9e7e3ceb8228be4,0x10112001110,[.raw 2 0x3dd7f57 10 0x137020304013c020b04]⟩,⟨2,0x2b853e7336c560a734127c40,0x10210001111,[.raw 2 0x3df7f55 8 0x13002013b020b04]⟩,⟨2,0x690941eb5609c244c31e1332,0x10110001112,[.raw 2 0x3dd7f57 8 0x13002013c020b04]⟩,⟨2,0x2616c2fb1c8246a8170eacb4,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1097dc9fe0e8134a3b348d346,0x110201011000,[.raw 2 0x35fdd7f 31 0x1310202f73e193d193c193519344b32322c022a0327641a0a19641801af19]⟩,⟨2,0x98ae0c074ce0aba15dae69e2,0x1020100111100,[.raw 2 0x1fdf55f 27 0x53d053c0a3814360f31052f32240a23021a041804161e17013302]⟩,⟨2,0x1dcc571dd14f7110589d548c,0x21101110000,[.raw 2 0x3f5d5ff 29 0x53c053b0a391437053605340f310a2f28230a22041d06181919013d02]⟩,⟨2,0x3f48a7ae95500a565691fb5c,0x1021011000011,[.raw 2 0x1f75ff5 30 0x12b020f3814361935233114300f2c01822202211220041d021804106419]⟩,⟨2,0x167aa7ae990200d8173083ca,0x120101010100,[.raw 2 0x37ddddf 21 0x13e0137013601350131012c020d012b0222020306]⟩,⟨2,0x2c7a44b96fec7066d4a97732,0x1001001210011,[.raw 2 0x1f7ddf5 31 0x13c013a013806053d0f38143405310530052c142414231e22081802101917]⟩,⟨2,0xbd3f5e61404cfbf6ee9611a,0x1001001110002,[.raw 2 0x1f7d5ff 29 0x13c02143e053814350a3305311930052c1422021e021a021804102819]⟩,⟨2,0x29de31bbb0b2e1a55988a12e,0x110200101110,[.raw 2 0x35ff757 31 0x138022204553e233c1e372d3514340a30192e052b021d1219261802174b19]⟩,⟨2,0x20828a845e7d8a1b0ebbb2dc,0x1101001110002,[.raw 2 0x177d5ff 8 0x13c020b04013002]⟩,⟨2,0x8589ec014209978054072ce,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x1fc2eee2fdf88ba38119eac8,0x1011010201011,[.raw 2 0x1d77f75 10 0x12b0222020306012c02]⟩,⟨2,0xea9cbfe18ac7f2dc721f96,0x110100121000,[.raw 2 0x35df77f 25 0x1310222040a3e053c053b0a380f3705361435041a06191413]⟩,⟨2,0x1f36e793e28847e011822a1a,0x1021100111000,[.raw 2 0x1f5f57f 14 0x13a013801320131012f0a012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14004.length) := [(0x3c5c111179f8312f01bd8858,13,18),(0x98d4c8e80475d807bc535f68,14,14),(0x1110fd5e83f4c5eb63874a956,14,61),(0x3ab75615a052be7ef81d2884,15,16),(0xc10825b24035f88186fc98c,15,17),(0x7b2e6ddaa8bb87290960b28c,16,16),(0x4f1ca8ae5347e5d9c7a65894,16,22),(0x5a6a973f6d92af924d8f6b0c,17,17),(0x7f27e386b360e6dcb7a6a162,17,54),(0x11722ebcf07a85aff60b1a782,18,54),(0x81da6d14f950567ea638f240,19,25),(0x13e44a9627dca7aefde410264,20,50),(0xb895aff8a100829e534b6b28,20,52),(0x2b459354f0212409a30720fc,22,22),(0xf7123b41dd43e839c7153164,22,52),(0x6448adb5574363bc9339f6ee,22,53),(0x108098b6a88191b0be45836f8,22,61),(0x29eae3636d8e9b6d68ca76884,23,50),(0x480f08e3fab461e34b0d8418,23,54),(0x5d00fc8369d61279a05faf5c,24,38),(0x219f534eb641cb9b231b5944,24,40),(0x2621fa07e53548b3930f3860,25,25),(0x369b802f11162c6da7ebff84,26,26),(0x1736e8976e0329f8e90c2fe20,26,35),(0x8d779ab17d23a599eba83d20,26,53),(0x1c9a585e0e04ce1548bc0147e,27,52),(0x625514075f5eb42086a99f02,27,62),(0x9f7d3b3f8b8d19218ad0e74,29,30),(0x269cd09322ad59094ed8e710,29,31),(0x14e2bcd6bec2132c5815f760,29,39),(0x382b665702e8088a47b94fde,30,54),(0x1cbe48bf1a1a5184bd1699c30,31,52),(0xb6fcb94535cf804ff0d732,32,44),(0x161eaf972b94cf50810739d8,33,44),(0x261b6b5a781fbfffaebfbb7c,33,46),(0x134f9958424b824c0d44ecf98,33,49),(0x1dba6ec290c855a28b4267c46,33,61),(0x81be2f61419e937f95e90b02,34,38),(0x4e31e5755a9becb13016e35c,35,41),(0x56639e7eb165ccb32b502e24,35,42),(0x4877df77f53a9f5a9e15c775,38,44),(0x698b1b516828fa17bde31a7c,38,56),(0x7825c7267a449f6028eba6f,38,61),(0x63888b03ff1be00c8a38ced2,38,62),(0x1642f6992be51350c125ea08,39,48),(0x144bbd5b1b3a3e16e2349216,39,50),(0x797f4c628be872e37f12745,39,51),(0x11f534d23de9f3d6d60a1b5e,39,55),(0xd92fe8ba5c114142f512069,39,58),(0x17d7ceed2513fc61cef9adbf,39,61),(0x5d3ca193e8de22566c790911,40,49),(0x1ab829301d34aa2423f990a6,40,53),(0x17938e9ead1b83591a3063e3,40,61),(0x294d64a7842d0bef411447b1,41,52),(0x2dd1fb04b6d0288fac3521f0,41,53),(0x39f8b779fa4f4e528370363c,41,56),(0x9ce30fae3b6d2b9f65866408,41,60),(0xb35cf9970e9da243bfd41fa,41,62),(0x418bc0f8e43d32a9d39f5d69,42,49),(0x1f1c7c8202e6b5bd802b8e70,42,50),(0x75cbefd445b2d72f0cd023a,42,54),(0x12886e1aad48a4817701e51c,42,55),(0x3b2d9f6fdf610c84e3415ff5,42,56),(0xa8c01c8e68e59da5936b0f6,42,61),(0x8890717c8bdbcfef7107c034,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 119
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t14004 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14004

namespace W113Vega13.C00.N14005
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14005
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14005.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xc4bedcd0e93bfd1ed2,0x110101021000,[.raw 2 0x35ddf7f 27 0x13102373a0f3714360f350a30192c012a0421161a0213040e5f17]⟩,⟨2,0x3e8d1c077f5daea06b2,0x110210001111,[.raw 2 0x35f7f55 8 0x130020b04013b02]⟩,⟨2,0x237fd7394c8fba71fd4,0x110102001110,[.raw 2 0x35dff57 19 0x138020a3c0534052d041902180217020f140f]⟩,⟨2,0xb0860e1b46932ca87cc,0x110110201100,[.raw 2 0x35d7f5f 31 0x53d0f38143405310530052c142414231e22081802101917013c013a013806]⟩,⟨2,0x24f604d01d65407d23e,0x10110201110,[.raw 2 0x3dd7f57 12 0x1370222020306013c020b04]⟩,⟨2,0x8bd9be9b38daea95bda,0x110101001210,[.raw 2 0x35ddf77 17 0x13802013c013a013501320130012c020d]⟩,⟨2,0x16d58ff3cfc8fda70c4,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013b02]⟩,⟨2,0x3b14eaa52daa37805a8,0x1001210110001,[.raw 2 0x1f775fd 31 0xa3c5f3a0a360a354b340a32372f0a2c012a01c8240a1d2018019619013802]⟩,⟨2,0x434ddcbeb98a812b3a8,0x1001012110001,[.raw 2 0x1f775fd 19 0xa3c0534052d041902180217020f140f013802]⟩,⟨2,0xe7e98d7aec2a09e3038,0x120101011000,[.raw 2 0x37ddd7f 26 0x131027d3a02ac3601963001962d122a0729461a01b416078411]⟩,⟨2,0xc1edfe3705ad472a56,0x120101011001,[.raw 2 0x37ddd7d 27 0x53d053c143419310f2f1e240a230821021a2813013a0138013206]⟩,⟨2,0x304f9b865cfce445522,0x111021000011,[.raw 2 0x357dff5 8 0x13302013e022404]⟩,⟨2,0x9e1cebdb62c629f7f78,0x110121000011,[.raw 2 0x35ddff5 8 0x133022404013e02]⟩,⟨2,0x3fff0f6ea27e83c896e,0x1120010001111,[.raw 2 0x17f7f55 29 0x13d02053c053b0a391437053605340f310a2f28230a22041d06181919]⟩,⟨2,0x80421b36745d3ebd2bc,0x112101000011,[.raw 2 0x35ddff5 6 0x13902013e02]⟩,⟨2,0x8d131833ea21978744c,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13b020304012d02]⟩,⟨2,0xe46366c5e73790d1114,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13e022404013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14005.length) := [(0x32b4b8f8b11df65cd948,3,50),(0x15abdb42904dbc95427c,13,60),(0x6e7252d67de656ac39a,14,52),(0x962d652644657555a,14,60),(0x16364bb4ec3461e6703e,15,56),(0x5f20657d267f8d1454c,16,34),(0xadc35a5641948cda8c0,16,48),(0x13fd22ede729528bf036,16,56),(0xffbbe99ce25bc288d4a,16,60),(0x246fface78a44078306,16,61),(0x15bfc1a23b0fa65a998c,17,34),(0x366733b5795a725ad58,18,49),(0xf501fbff60d6a496e96,18,54),(0x3b1dc5d860666099674,18,57),(0x16c707aedfe50015b9fa,18,61),(0x272e4335acef084fe15c,19,60),(0x159ae77cc3b05f9edf44,20,34),(0x16d68a5ea005bb26f80e,22,52),(0x122640d7631c07c3fae2,22,61),(0x23304ab46d5ce926ab0,23,50),(0x134ae25f577bb98e186e,24,47),(0xd9a0525a537f758bb04,24,48),(0x2caad286ee39d7183abe,24,49),(0x111850fffcb24a30e7f6,24,50),(0xd1dc1e18743a5581784,24,56),(0x2f69cf7df1b88ed938d8,24,60),(0x1ab4db96c36600f76abe,25,43),(0x847ad8348effa4e2b1e,25,55),(0x4155d4063aa553bde6fc,26,34),(0x105a12f2ab488336612c,27,34),(0x4182e31017292d51caa,27,56),(0x42e4ef29b413a52015e0,29,34),(0x5c59ae1956406cce5b0,29,35),(0x2aca258aae3770a6b648,29,36),(0x10efcbd1f393d40ad008,29,49),(0x63e1e9a5de3be7c06026,29,56),(0x23fdd604ec47aa26c2a0,29,60),(0x23b7e240e1c9526b4c24,29,61),(0x568a2122095e7f49bf0,31,49),(0x6034dcedbc3285cbe70,31,50),(0xf5eb1754d2f715894ae,31,57),(0x4ca02dd0c1feba72c908,32,36),(0xa5a61f069eb3fab8678,33,36),(0x1d8487b5cf557d894190,33,49),(0x103f329f7057e5a0608,33,52),(0x35be257396af8215d90,34,38),(0x5a5cb6ea4b088f97aac,34,39),(0x83be61a0f078e47475a,34,40),(0x2e730810c6a3d68c830,34,41),(0x16c7c0d7c57ea8c369c4,34,53),(0x4dd0b3fc978c54bc588,36,40),(0x51b2d14400fcd057610,36,42),(0x21bf7128c740317de368,36,47),(0x226aca345cb57f8dcf8,39,50),(0x163dc63c0cdc89e5d76,39,54),(0x5a426e652015c087165,39,56),(0x4c23ceb5548526aa1d8,39,60),(0x1cd1e0e8829fd443d5b,39,61),(0x573a2238e27633e6118,40,49),(0x50c9c4d0a32073f776,40,61),(0x82178f7e1d26dc6db8,41,56),(0x2a9b696d9a3f0084b18,42,52),(0x1f398488d728eddffc6,42,56),(0x277b9ff7e8e19dfafabc,43,52),(0x1ac9e9be63ed14402fe4,44,56),(0x6d80ef78e03cbbe4cec2,44,57),(0x1b82caf68261cd7e8211,47,47),(0x2452cdfe8bfd6e2138c,47,53),(0x3ea8ce6208bb67ceca46,48,50),(0x28bad2ccb236af6fc8c,49,49),(0xf61b048ed594c0b736b,49,53),(0x8ad8a27d58a4cb12ad3,52,52),(0x75057acb93194fb6faf0,52,57),(0x47fb4c0755d3c4a8e38,55,55),(0x3d63247a51b22b566ac1,61,61)]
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
theorem conclusion : AffineWireTree.Solves t14005 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14005

namespace W113Vega13.C00.N14007
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14007
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14007.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x35fbe07fb09bbb8244ae891f16,0x110101000210,[.raw 2 0x35ddff7 29 0x13e020f3c0f3505340a30052c0a230220061a041802170416020f2819]⟩,⟨2,0x21f9b82e4ef4e38a108521068a,0x110102001110,[.raw 2 0x35dff57 19 0x138020a3c0534052d041902180217020f140f]⟩,⟨2,0x24f2c4d995b4bd1806c9582a78,0x120101000110,[.raw 2 0x37ddfd7 31 0x13e02323c553a143632340f3201873123300f2f03281c1a3016140f01be19]⟩,⟨2,0x1800b62a76701b7f3609c47f2,0x110110201110,[.raw 2 0x35d7f57 27 0x53e053a053805350533053105301e22061e021802101917013c02]⟩,⟨2,0x77a0ab7b9cf1a71d966af4154e,0x120101010001,[.raw 2 0x37dddfd 29 0x23e023c013a0135013402310130022402220213013a01380132020308]⟩,⟨2,0x28aca4d7cd21675613b748b2b4,0x110110201100,[.raw 2 0x35d7f5f 31 0x53e0f3805351434053105301e241e231e22081802101917013c013a013806]⟩,⟨2,0x1027dc78139f1c93fd697ec42,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13d0201380135012b022208]⟩,⟨2,0x21b9dbc4a857ca5b727990d3b8,0x110101021000,[.raw 2 0x35ddf7f 27 0x13102373a0f3714360f350a30192c012a0421161a0213040e5f17]⟩,⟨2,0xaa18722940932c121d1c4886,0x110210001111,[.raw 2 0x35f7f55 8 0x130020b04013b02]⟩,⟨2,0xccbd4e440b9f430a2b552d006,0x110101020010,[.raw 2 0x35ddff7 33 0x13e013a0131060f3c0f3505340a30052c0a230220061a041802170416020f2819]⟩,⟨2,0x95c77e4fed339eb8c33ed69fc,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13b020304012d02]⟩,⟨2,0x1199177b8d1da4513b290d8508,0x10110201110,[.raw 2 0x3dd7f57 12 0x1370222020306013c020b04]⟩,⟨2,0x1834ce1b0f65c1d7fa5fc83d10,0x1001010120011,[.raw 2 0x1f777f5 25 0x13a02053e053c053805370a3505320f310421042002181e15]⟩,⟨2,0x7b3ab52fd1285b0fbf1cf0ebc,0x1001010111021,[.raw 2 0x1f7757d 8 0x13a020304013e02]⟩,⟨2,0x51f21ee4688ce40bba3f7bb4e,0x20101011001,[.raw 2 0x3fddd7d 36 0x13c0131013006693e733a5a3650355a3319320a2c052746235a222410040e320b01f01b]⟩,⟨2,0x1a3a7f76427d8db750f76706f0,0x1021010111001,[.raw 2 0x1f7757d 31 0x323c553a143632340f3201873123300f2f03281c1a3016140f01be19013e02]⟩,⟨2,0xf9ef42a4ea21513c7a03ca2c8,0x10110001112,[.raw 2 0x3dd7f57 8 0x13002013c020b04]⟩,⟨2,0xb1dee742f82e8bca1363616d0,0x10210001111,[.raw 2 0x3df7f55 8 0x13002013b020b04]⟩,⟨2,0x1c1b4f11cc8a288aeabd6e8c56,0x121011000011,[.raw 2 0x3775ff5 10 0x1330201360224020306]⟩,⟨2,0x173225f087fe4119d7056445c,0x111021000001,[.raw 2 0x357dffd 19 0x13402053e05310a24041a0219021802100a0f]⟩,⟨2,0xcdd7b88d24d5093ee3cd33ac,0x1110012001111,[.raw 2 0x15f7f55 10 0x12d020c020306013d02]⟩,⟨2,0x1a264e4e796add05ae57520838,0x1001001210001,[.raw 2 0x1f7ddfd 27 0x13c02053e053a053805350533053105301e22061e021802101917]⟩,⟨2,0xd3216165df60a1a1a0ce60d84,0x1020100111100,[.raw 2 0x1fdf55f 10 0x1360224020306013302]⟩,⟨2,0x284792b56fbd4f72b49fb9474,0x1010211000011,[.raw 2 0x1df5ff5 14 0x12b022404013d01380135022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14007.length) := [(0x173ad5a389d2299fe373e00898,13,31),(0x20f2d11f29e099e8bd3738408e,13,52),(0xe5e452f28d2e032010a2c6c90,14,53),(0x4d4da498b5191be0599d48c3d2,15,53),(0x227860a81d23651c302d3ab32c,16,16),(0x35a4131a5c7840f344e522d8ac,16,22),(0x3052ff529148103f6d4e211aec,16,26),(0x24a885e7e9dcd221d183c9ef60,16,32),(0xf984e79023c90481101eaef0,16,33),(0x6a54b8a3562f5bd7bd3495a18,17,19),(0x39cadff18aac255fdd49672d80,18,26),(0x2486a91dd6e363b675ce0a1524,18,46),(0x52cb16d45df46d4e7e5f2359c,18,53),(0x6bb1c39c3025fc49bb6581333e,18,54),(0x31528cace5ab576d1824ec0b4a,19,53),(0x5794ddd9bb7740854612b3b88,19,54),(0x2cbe00409df640652dc0e7b8c0,19,60),(0x1bcc6429161335941d20d2e13c,20,52),(0x9c13dd98d945ddcd249f68826,21,47),(0x11cfc9fb140e13fdf5a004046e,21,58),(0x183c7dbd8d0199762d63e44198,22,24),(0x3a95f511703065f77732add2c,22,39),(0xd18068ac79b06392c2c9fe196,22,43),(0x5dc49d2088d4be57175e6118a4,22,48),(0x5f341e748696e707f21fbb2a1c,22,52),(0xe30694fc80386536ff98eab6,24,50),(0x384504a1ac8f91b148d09cd7c0,24,54),(0x1b45a875990b37fff90f83e038,24,61),(0x2f05ae6e554b70f4e04897a574,25,25),(0x785fe0f7b295e0081986838d9a,26,52),(0x82194b39b2a64210736bd75dd4,26,53),(0x5d55119e9c2bb8521413bfb510,27,52),(0x3a58df1786c1b987768d7cf0e4,28,53),(0x5bb6f69e4911090a30d934b9c,29,31),(0x33a16d55e537b4a34f133c2b88,29,44),(0x51c65ccdd9c9d39121a04e9a78,29,45),(0x414d91abd41ae50adb969e696c,31,49),(0x84b120e7d69a7371bd14d820c8,31,54),(0x298000b18839f352bd152a9f0,32,49),(0xc9aada8dcd48a1a166651dedc,33,46),(0x74cdf50dd131e28fa89e2bbdce,33,49),(0x2f6a19345de73962b8b8f6776c,33,53),(0x880454b21d211e3c36e948e206,33,62),(0x20cf1c4f7864838536d514ccfe,34,38),(0x94e17ed556823ae0d7e002e00,35,39),(0x74a668e4978b35b052908413a,35,41),(0x3430b340ea3713ce5fd3122c0a,36,38),(0x1dd522a9945e98c51fb0ad7d3b,38,47),(0x9ff1f7597fdce02ec9dbdba9e,38,49),(0x9f56efddb39d8ea0118f1eecb,38,52),(0x6c9f61c76f4d41a26c074d497,38,53),(0x410c086721ab8358241ae5189,38,61),(0x1618b6db3fbc164a6f292af65b,38,62),(0xedc6ca0b00447d3fbd829b87,39,39),(0x32cf01a695a01e7665ab4cdd5,39,48),(0x6c00edd0b5b30bf6119a7d95a,39,50),(0xec5220d876ac07df2f6a5c86a,39,52),(0x378615bfa7051bb34eee04259,39,61),(0x861bec1522e918766ac7a6a52,39,62),(0x1deafec758df88b08781b7b87d,40,49),(0x19fb5151bfad2ea02df1a97dc,41,53),(0xfbcf30f17b7716e6c7ab8759f,41,60),(0x495aafd4c8f006b97083bc297,42,43),(0xd4b4abc2a3d903d743eb4eb81,42,49),(0x79329836efed94ade1477fbb1,42,53),(0x2a701876141d2b04493335ec28,43,43),(0xf866c3549e27cd252df69a0c5,48,50),(0x6d075b6f7a5041568bd161243a,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 125
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t14007 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14007

namespace W113Vega13.C00.N14009
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14009
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14009.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0x2c3055e377c9c863fdd1d2,0x110201000011,[.raw 2 0x35fdff5 22 0x13f02012a01290128012701261421141a461801af11]⟩,⟨2,0x7da9ec68ff652b64d2765e,0x120101000011,[.raw 2 0x37ddff5 26 0x13f02193664327d311930012904260a20461a14160a0d01c815]⟩,⟨2,0x726f1d0849f257cd20eb4,0x110101021000,[.raw 2 0x35ddf7f 27 0x13102373a0f3714360f350a30192c012a0421161a0213040e5f17]⟩,⟨2,0x25885749927ec6946eac20,0x120101011000,[.raw 2 0x37ddd7f 26 0x131027d3a02ac3601963001962d122a0729461a01b416078411]⟩,⟨2,0x134f1a72ae01dd12b40b2,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013b020304]⟩,⟨2,0x53eedfa2d61106c0540b0,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13b020304012d02]⟩,⟨2,0x19c3793f54703a27691822,0x101201010001,[.raw 2 0x377ddfd 23 0x13f013d013506053d0537052e0a24021a041604100f0f]⟩,⟨2,0x73665f7ffbb8a052e70e4,0x121011000011,[.raw 2 0x3775ff5 10 0x1330201360224020306]⟩,⟨2,0x2134471606477a041c2806,0x110101200100,[.raw 2 0x35ddfdf 23 0x13f023801340232012f022c022402230311013a020304]⟩,⟨2,0x82092f2723d53f837d1ca,0x10110201110,[.raw 2 0x3dd7f57 12 0x1370222020306013c020b04]⟩,⟨2,0x4c67d013db2e35490dadc,0x10112001110,[.raw 2 0x3dd7f57 10 0x137020304013c020b04]⟩,⟨2,0x130ef31b136bbb054c1fa2,0x1001010210011,[.raw 2 0x1f77df5 21 0x13a02023801340132012f012c0224022302030211]⟩,⟨2,0x11d34d52b513dc54d331b8,0x1001010110021,[.raw 2 0x1f775fd 6 0x13a02013802]⟩,⟨2,0x14820f1891bdb782fd880,0x1001012110001,[.raw 2 0x1f775fd 19 0xa3c0534052d041902180217020f140f013802]⟩,⟨2,0x2442409b37266d0f80428,0x1001010211001,[.raw 2 0x1f77d7d 25 0x13e025f3f053805372d36322c02270a230a22101e121a6415]⟩,⟨2,0x191afa01ac05a0b587bba8,0x1001010110201,[.raw 2 0x1f775fd 17 0x13c013a013501320130012c020d013802]⟩,⟨2,0x87a61638279158d90c9a6,0x1021011000011,[.raw 2 0x1f75ff5 30 0x12b020f3814361935233114300f2c01822202211220041d021804106419]⟩,⟨2,0xe79eadb1a0b45d59ff0e,0x10110200110,[.raw 2 0x3dd7fd7 12 0x137022204013c020b020306]⟩,⟨2,0x76caf539e85cc728b14ea,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xabfd32e4576bb789494c0,0x102100111100,[.raw 2 0x37df55f 12 0x13d01380135022208012b02]⟩,⟨2,0x8c3ddd78d3c5d5b87daee,0x1012011000011,[.raw 2 0x1df5ff5 12 0x12b02013d01380135022208]⟩,⟨2,0x610b1940a66a0272bad56,0x1010210001111,[.raw 2 0x1df7f55 10 0x130020c04013d020b04]⟩,⟨2,0x4870a30cf9ebd3c6d0dbce,0x110201011000,[.raw 2 0x35fdd7f 31 0x1310203903f193c32354b32192d192c022a032732235a1a0a196e1801af19]⟩,⟨2,0x28b564a45bec4313b86732,0x10110001112,[.raw 2 0x3dd7f57 8 0x13002013c020b04]⟩,⟨2,0x3aaad4ebe9af22340a4e8,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013f02]⟩,⟨2,0xbe650dfb03b3caf84f932,0x1020100111100,[.raw 2 0x1fdf55f 10 0x1360224020306013302]⟩,⟨2,0xfbe9ecc74954a078c9382,0x1001001210001,[.raw 2 0x1f7ddfd 25 0x13c0205380a3305310530052c1422021e021a021804101415]⟩,⟨2,0x7121e8e12934ac8ca6bf0,0x1101010211001,[.raw 2 0x1777d7d 14 0x13e020b04013c01380137022208]⟩,⟨2,0xe636760b24b5659d5ad86,0x1021100111000,[.raw 2 0x1f5f57f 14 0x13a013801320131012f0a012d02]⟩,⟨2,0xc0a9b6849b392dc236a0,0x1010210101100,[.raw 2 0x1df775f 18 0x1320224020306013f013d013a013801350a]⟩,⟨2,0x32a270c297776df1be2a,0x1121010000111,[.raw 2 0x1777fd5 29 0x13f013a0138013501320a0f3d053c05371e311e241423021a08161911]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14009.length) := [(0x28f14ae4e6a7ce04f7b624,14,14),(0x81a9c8c63831be66f82fc,14,22),(0x91c9b96488989a1560c94,15,26),(0xd75e7837af6f37f84ae86,15,56),(0x34fce3f574180b00425084,16,16),(0x432874244500d28adaf24,16,26),(0x15bacd23af0d90217027e8,16,33),(0x2200baa1cab75931ea662,16,38),(0xe82d7813c11923d6d02,16,39),(0x7bd25f83d019e6749641c,17,17),(0x32d5d37768fcf16087a39c,17,44),(0x39dc9af39280a76848e9f6,17,54),(0x5e36e69cc24fb24a144aac,18,53),(0x13ba0852cd70d2147190a6,18,54),(0x319321284a40424a98775c,19,25),(0x5b471049c9d6e58c42705c,22,50),(0x64af133bab68c6b6860e4,22,52),(0x6f83ac4422c9297d2a7a8,23,49),(0xf011e46361cbe19a13d38e,23,50),(0xbadce75c817232db259b2,23,54),(0x28797e63d130b822791840,24,24),(0xf3b2775bea0ed126ee030,24,38),(0x5d671f3edc53ff259340,24,39),(0x5cd162982a93c40ae75ce,24,40),(0x2f98d595ebf941c1be98,25,29),(0xa8a95fcf553ee333dd1194,26,35),(0x991e7dc1a2e67a0fd378e,26,50),(0x2dbba9b6152ab091744242,26,52),(0xab554b6f8abe132fd5169a,26,53),(0x5aa4e63be1efb1889a19ec,27,52),(0x64af133bab68c6b6860e4,28,53),(0x1e08c4abc015a526f0da10,31,49),(0x1496eb233cdc8ca2d88fd6,32,53),(0x16777dee5fe6d41216e3d4,34,38),(0x1396e6196977ec6771b338,34,39),(0x1f54f1b33b709a61ff5ac6,35,41),(0xca1de5999108819d9355b,38,44),(0x2643c8a4010725f306731b,38,56),(0x2078d537f773c4a467558c,38,63),(0x20d8f3c3816fa19ce117e,39,48),(0x660f71926e4afbbd00375,39,49),(0xeef6194b1b7bd136ad02d,39,50),(0x1be9978c2f0c97cb20b3f,39,53),(0x13fd31f7f7889fb8d99b9,39,54),(0xa7988494043deed6dbeba,39,55),(0x162afbd0814a0485aeb872,39,58),(0x7dea1b103b66b09d9c0b7,39,63),(0x191f365e204467eaa4b644,40,49),(0xa52583ed25458395cead5,40,53),(0x2a14c40011dccaa960f2b,41,52),(0xef319c6149d1d23372570,41,53),(0x489ed9cdef5db2243ac4d,41,56),(0x27463c1216445c87b56cd9,41,60),(0x178c7dced4881c628afbd,41,61),(0x9339e785cfc91cf02f9aa,42,45),(0x17c1ff0386329fdcb98389,42,49),(0x8d564f570b24de4fa7f02,42,50),(0x7f1f451a4d913bac9076c,42,52),(0xabbf30339e9157bc394,42,55),(0x8a2eb6b5b59856ebad0c9,42,56),(0x58627defe83126cde24538,61,61)]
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
theorem conclusion : AffineWireTree.Solves t14009 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14009

namespace W113Vega13.C00.N14010
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14010
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14010.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3192af2d131187acd88,0x110110201100,[.raw 2 0x35d7f5f 18 0x13f01380134022402220a013c013a013806]⟩,⟨2,0xa146575136511f76a0,0x110110201110,[.raw 2 0x35d7f57 25 0x5380a3305310530052c1422021e021a021804101415013c02]⟩,⟨2,0x24c944375463b51acd6,0x110101002110,[.raw 2 0x35ddfd7 6 0x13802013e02]⟩,⟨2,0x86fe3fd7d3b20ce6b6,0x10110201110,[.raw 2 0x3dd7f57 12 0x1370222020306013c020b04]⟩,⟨2,0x11931fc215b8a3c64fe,0x1102111000,[.raw 2 0x3f5f57f 10 0x13d020304012d020c04]⟩,⟨2,0x1b2cd9575ebce1e0292,0x110101021000,[.raw 2 0x35ddf7f 27 0x13102373a0f3714360f350a30192c012a0421161a0213040e5f17]⟩,⟨2,0x15c8fb8bdd796158b8a,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13b020304012d02]⟩,⟨2,0xea3e6a56f577db9a48,0x1001010110021,[.raw 2 0x1f775fd 6 0x13a02013802]⟩,⟨2,0xdd01476b1965bab00c,0x1001010112001,[.raw 2 0x1f775fd 6 0x13e02013802]⟩,⟨2,0x2af00b1bff1e0ef39d2,0x120101011000,[.raw 2 0x37ddd7f 26 0x131027d3a02ac3601963001962d122a0729461a01b416078411]⟩,⟨2,0x1fa7c0cebb993c3e2e0,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13f022404013302]⟩,⟨2,0x1607e2c41cbc0b10dae,0x112101000011,[.raw 2 0x35ddff5 6 0x13902013f02]⟩,⟨2,0x1b5e5f227315f10424c,0x111021000011,[.raw 2 0x357dff5 8 0x13302013f022404]⟩,⟨2,0x798f99dd0469a98528,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013b02]⟩,⟨2,0x7837444e8675b87f7c,0x120101011001,[.raw 2 0x37ddd7d 14 0x131012f012d06013a0138013206]⟩,⟨2,0x64c81f0df3829b396e,0x1012011000011,[.raw 2 0x1df5ff5 12 0x12b02013d01380135022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14010.length) := [(0x94d569b68053a43429e,11,54),(0x764db9be8b0f4e7afe2,14,52),(0x3adaf5f06b9c8845696,15,49),(0x82c1d75033c41ff81e6,15,56),(0x6df11b1287d2498fbc,16,22),(0x62154d5e9f38ed299a8,16,34),(0x25bb2027d29ceb06062,16,47),(0xdf42651c1e6930bd3c,16,48),(0x993745424c2cb24c58,16,49),(0x4e42b14b02a8cdd7752,16,52),(0x71e8b9b8b8a865fc1a,16,54),(0xac318cc835b8861d4dc,16,56),(0xcf8bea504614efd300,16,60),(0x47f17006d7bd7ffe30c,18,53),(0xfe5d49479b5b2f318a4,24,34),(0xf781b7761d2f5236ce,24,47),(0x5639bd37f4ab7f744e2,24,48),(0x500d1359734c058ea9c,24,56),(0xd28ecea547c3d5810fe,24,60),(0x90a0af16323e3cc729c,28,34),(0x1c2cb256f6c95b02a2c,28,36),(0x23bd10af77fef249228,29,34),(0x30add3840ae68e02124,29,35),(0xb5e624550f0ebec3054,29,36),(0x147dd2492a5c6f8509a,29,44),(0x2c056bd2da72fc379ce,29,53),(0x17e13cff1029284475fa,29,56),(0x335137f973be7fa15ec,29,60),(0x756d74fe8436cd858c,32,49),(0x95200a58dac4d0dda80,33,36),(0xb9ec6bbe166a65f0b2,33,49),(0x19f107968d66d0bcc42,33,53),(0x8379b1d15950b7f66c,34,39),(0x13edf7238775052ed52,34,40),(0x16659b44d36209527f20,34,47),(0x161e972d6137b5852a4,34,48),(0xf679029a43986682e84,34,53),(0x185ca38bbd6c2788d912,35,57),(0x13ad167798b5a3a5a60,36,40),(0x19febad3cf9bf39a28a,36,42),(0xccce89e2120ed9fc4d4,36,47),(0xd855cb5991e9e20bf2a,36,52),(0x2f8b13d8b3a64af48134,36,54),(0x4b46b008b7f683b0d2,39,50),(0x8d8d4a39ee58cbaf08,39,54),(0x78b3efda82a057b4c4,39,56),(0x74c29267852429c40,39,60),(0x644fd90e61481fe687,40,49),(0x1401633671aa8a11bb2,42,56),(0x186d8d15c2b00eaa4fc,44,53),(0xc2e20cd24367f3ba22,44,57),(0x3f3861c0cec4759234,44,61),(0x3939476960a58ed424e,45,57),(0x41726e0970b416d1d1,46,52),(0x71ba5debc8db7deeb5f,47,48),(0xde81813862de2073787,47,49),(0xb114c49d651b07a9baa,47,53),(0x2d6a4937db81dab7b65,48,48),(0xad4761f24180b23fd5f,48,49),(0x72fb3650afdba7c6bdd,48,50),(0x9681b1402f5e393103f,48,52),(0xfb28f9893e87dbf9125,49,49),(0x8af33637dbe2606b8ea,49,62),(0x1155b1ed19557ceac621,50,62),(0xb36656449b6e8c81cdb,52,52),(0xca7a6f81d3e1e6d7ff0,52,54),(0xfad35ce8329ed68801b,52,57),(0x2a561972085f3b8d951,53,53),(0x94670f22adfb973ea1c,53,54),(0x29b4799748cdd4e3443,53,57),(0x1714193d38735a56315,54,56),(0x1c95077969ca7a6dfae3,57,60),(0x7b5671225fdf9d6db59,58,60),(0x138421c1a8959d30e552,59,60),(0x25606604514a6971da0,60,61),(0x8c46a0f31fe6f23afdd,61,61)]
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
theorem conclusion : AffineWireTree.Solves t14010 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14010

namespace W113Vega13.C00.N14011
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14011
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14011.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x30343c727dadcf7ae20a,0x1000120111100,[.raw 2 0x1fdf55f 26 0x18239012a01d22414210a193e180a170a100a0f029d13013302]⟩,⟨2,0xa4c47070c5a9fa7aef6,0x110102001110,[.raw 2 0x35dff57 25 0x138020a390a360f34052c0a240a1906170212020e0a002815]⟩,⟨2,0x1a66f48b4a39c878ba5c,0x110101002110,[.raw 2 0x35ddfd7 10 0x1380201390133012f06]⟩,⟨2,0x2723aa1043937207ec58,0x1010010201110,[.raw 2 0x1df7f57 16 0x1390138012b0222080133012f012c06]⟩,⟨2,0x4851571f321856d3cf2,0x110010201110,[.raw 2 0x35f7f57 16 0x13901380133022208012f012c012b06]⟩,⟨2,0x56e9c5c825accd30006,0x101101210001,[.raw 2 0x375ddfd 16 0x133012f012c0601390138012b022208]⟩,⟨2,0x6c118f4ac31e72727a4,0x120101011001,[.raw 2 0x37ddd7d 10 0x1310200040132020104]⟩,⟨2,0xdf17ed4bcc667a361e0,0x120101001110,[.raw 2 0x37ddf57 32 0x138024139413641340f313230322f0f2b032914233c2206190a0d1e0001821b]⟩,⟨2,0x49bbd27afecaea7a1aa,0x1001101210001,[.raw 2 0x1f5ddfd 16 0x12f012c012b06013901380133022208]⟩,⟨2,0x21faabe28adb925af2d8,0x121101010001,[.raw 2 0x375ddfd 47 0x1963702ac3601963506eb347d3004bf2f02932e03a92c072a0828018c2103a41d46180cf21b01390138012b022208]⟩,⟨2,0x705ea6b1e0075fe2c82,0x1001020111001,[.raw 2 0x1f7f57d 12 0x1390133012f060137020b04]⟩,⟨2,0x1b98e45762e316c458,0x1001010121001,[.raw 2 0x1f7777d 29 0x1390133012f0619390f38053705360a2c0a240e1d0210040e0a011e15]⟩,⟨2,0x1109bb8f2adb2472eba,0x110121000011,[.raw 2 0x35ddff5 10 0x1330224040139020904]⟩,⟨2,0x76f4e26f47edb97d108,0x120010101100,[.raw 2 0x37f775f 31 0x139013801340222080a3705360a2f052e0a2b0221041d021a02130a0c1415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14011.length) := [(0x112133bd3352f9bb45eee,1,46),(0x638746bd954a44ee03e6,1,50),(0x1916a39c999ca0350639e,1,54),(0x115d1411c141a3b0b4ee8,3,54),(0x3b3549ba6aff041ab20,11,18),(0x1d7e527d8bb301d0b7e4,11,19),(0x1c902d73995b44ffd522e,11,45),(0x182e8a2b22d8a1e95640,12,25),(0x47f18e503c6c30bfa7d4,12,35),(0x1d4b4dae4aacd02250c,14,34),(0x31e04efaa512ca8008bc,16,34),(0x60b3939e188f7d048d8,16,43),(0x88b18773b4a53484f1b6,16,56),(0xeda129ae44dbb1a9ca84,16,57),(0x3cfd8bc18562c29a6622,18,52),(0x102c191906b4a17ce8b0,19,19),(0x3ce8966848aebc376dd8,19,36),(0xc389b1c6569961d9582,19,44),(0x2066f406c7b2f631ac7a,20,56),(0x4d927d9d88beb14a3dc,20,57),(0x3522be283eba22f867c8,22,34),(0x12e999606dc2dbb78f52,22,56),(0x2ae89c9511cb87e930a,22,57),(0x84dc1cbcf05463631ebe,24,44),(0xad0290a0dc1eefc3e468,24,47),(0x4f568c502082339428d6,24,49),(0x1a3f570bd7e6d5625e62,24,52),(0x4049c4597d6bcb7c2908,24,55),(0x64b2f024b88410cce90c,25,36),(0x20639c0c47eb12e3b4a0,26,36),(0x116b9abc9a24cd0f437a,26,52),(0x54f8270e050b72b33490,28,36),(0x5df5a15702036e58a236,28,52),(0x13bcd1f551f3ec692ac,29,36),(0x3173c856d41ed6ab6fde,29,49),(0x15b07bf92b5df27e4f26,29,56),(0x77d5fa14c5e329aa88ac,29,57),(0x41dddec4f1b2a12cd234,30,36),(0x1e0c9d7ac283a9b3a9d4,30,56),(0x31acdd4f3da90d9a9170,31,36),(0x2db41dd51b9cb612ca3a,32,47),(0x1895b163252d02454b44,33,36),(0x1ee1c10b7784d9ba927e,33,49),(0x22f6cdead2deb66315f2,33,53),(0x39b47f98d896a58e0966,33,56),(0x5c1285820ac81414b42,34,42),(0x3463cc3f5ab2d2aac3e0,34,46),(0xdcc4bba13e3cf4bc7050,34,47),(0xbde43d0f44e03fa3af7c,34,48),(0x155801fa828cb1df07da,34,50),(0x27b0a71a4e38fd54be38,35,53),(0xedcd6f0242a078bb56a6,36,49),(0x9df9a97726f706fb194,39,52),(0xcb4bf7622962d313da,39,54),(0x1cb04d4ab00307d3d,40,49),(0xc6b7a63699e80413f49,40,57),(0x249b1dd47d21c0a1d58,41,56),(0x64c1cf2215b57b0dd10,42,56),(0x2916fc6efb92deef041,42,57),(0xd3f4f0f2972a4cfd001,43,43),(0x653131ab0f88870fae0f,44,44),(0xd44bb4ea02abbc174592,44,47),(0x56fc235abc5c51275e4e,44,49),(0xbeba1b8af98ee8e841e,44,53),(0x31c4b6f35f81b6d5a74,46,46),(0x28b5ba8acd8dc6a88bc7,47,47),(0xb9a2bc27e34350e1642,47,48),(0xf622c7b72e3639bc2bd2,47,49),(0x10c8ab2f17d9738d34bac,47,53),(0x2ceeebe906c3ca25626b,47,54),(0x3314d460b1047576becd,47,57),(0x2dae6c84cba6a881354d,48,48),(0x3e0012590426dcaa5fb3,48,49),(0x9e5c0a0c5d3ce2f5f978,48,50),(0x5bcc91e6c9e14d4bb2ae,49,49),(0x476ef21df42e2a7916a8,51,54),(0x359ea5c8b23dd49db9ce,53,53),(0x26d77a6c1a6a553c5eba,53,57)]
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
theorem conclusion : AffineWireTree.Solves t14011 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14011

namespace W113Vega13.C00.N14014
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14014
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14014.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3b2e526c8cfde328ad0c,0x110010001112,[.raw 2 0x35f7f57 10 0x13a02012f012c012b06]⟩,⟨2,0x12fa097243426dddf334,0x110020001111,[.raw 2 0x35fff55 35 0x13a020196380196371934193201fa31192e192c062a042764196e181e131e1203901b]⟩,⟨2,0x6b6346b57d55f70b65c,0x1001020110001,[.raw 2 0x1f7f5fd 29 0x13802053a0539283723352d31052c0227121f0c1e021a021950017d19]⟩,⟨2,0x2301803792c0176598be,0x1001010120011,[.raw 2 0x1f777f5 10 0x1380201040131020204]⟩,⟨2,0xb47839f37b2ba780c9a,0x120101011001,[.raw 2 0x37ddd7d 12 0x131012f012d060132020104]⟩,⟨2,0x94d2db5dd15f6836b18,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x111cc51265c1862c8832,0x110120001110,[.raw 2 0x35dff57 10 0x1390201040138020604]⟩,⟨2,0xa6736fb6193ae77aa66,0x1001010120101,[.raw 2 0x1f777dd 10 0x1380202040131020104]⟩,⟨2,0x230756f67755fd586a4,0x1011010201011,[.raw 2 0x1d77f75 10 0x12b0222020306012c02]⟩,⟨2,0x2ba5e23eab3060f089a2,0x120101011000,[.raw 2 0x37ddd7f 27 0x131027d3a02ac36019630192d122a0729461a3219018216068713]⟩,⟨2,0x196086fa845e14ae5bc4,0x120100111100,[.raw 2 0x37df55f 32 0x193914360a351931052c018c220e211420041d021a041802110410731b012b02]⟩,⟨2,0x45cc44e1ae67bd0d4d6,0x110120001100,[.raw 2 0x35dff5f 22 0x13902012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14014.length) := [(0x4befb09ef92c96875644,1,16),(0xd415e66fe03ae58e6f84,1,17),(0x1fe6183d339ceacd7858,1,26),(0x1968d48d60f6b59f1dac,1,33),(0x19a5bf0dedfa2a14af0e8,1,58),(0x124843118a12f38b0b48,2,39),(0x6f32d10004275b9beee4,3,24),(0x148742119ff1df1ecffde,3,54),(0x24e0acf96f54e8614899a,3,56),(0x4a12f13f30fb11054a07c,3,57),(0x1de3696476a184b954e,9,39),(0x5724d3cb29996d4a1618,12,14),(0x5570ba19efc271464a48,12,19),(0x40ceb9528f62f0e46a9e,13,47),(0x439b941763387214368,14,19),(0x7e52144297239c30d620,14,58),(0x5333b8157a43d3d5fc6a,16,47),(0x32dcac7e159a9859c30,17,17),(0x1e79c2f08ef1eaf42052,17,49),(0x3cb62f9c6de67a99de18,17,57),(0x2582ef5ebe9bf75ea0d6,17,58),(0x20fccaecd9074c90c64,18,29),(0xcdc6058e24774038456,18,49),(0x562c40e8fe9780ad25a6,18,54),(0x20be9bb868dca6a058f0,19,29),(0xece34a3ea1dfe628c40,19,33),(0x37cd75f39d794406daa,19,43),(0x177144d5d7125b424298,19,47),(0x5baee9b861f16d93356,21,49),(0x307b36497357b00a658,22,34),(0x1eb4b0e39c4469b45f4,22,39),(0x6233f8258f7cb97ab2e0,22,57),(0x5a5286a6ac96362b084,24,25),(0x96c544055765c608437c,24,35),(0x1a479d182311818c4d2c,25,25),(0x41927c11a10f8c5d997e,25,47),(0x2219423b3a9daf45d9a,25,52),(0xfc687fe5a5af6d61b0,26,39),(0xd137518901da6fc8fbc,26,57),(0x5fe1744638aac32ce8c,28,35),(0x3ac5d4a3fb72c606f94,29,33),(0x6e77b7175fc07bcc358,29,36),(0x6aa4f8abe0351d31c0,29,39),(0xa927b7cc28b83338c34,29,47),(0x384eee8a30da665f5fc,29,58),(0x6922b7be750fb9c90a46,32,49),(0x20ea05404ea5f842b444,33,49),(0x5c330736f25381cff06e,33,57),(0xa448ee5c2bb0e72715f4,34,55),(0x1d85b5f7c2792bc2d1b30,35,35),(0x2de9f78d89e87abad630,35,50),(0x9fa5e49ff9bb69f8000,35,52),(0x3cd95cd2d27159d980e,36,42),(0x90d57fa00be448dc604,36,43),(0x11fff4d1f32a5097b65c,36,54),(0x1ec9118db076bda2e50c,36,55),(0x9232fc1d07fdda6e5a,39,42),(0x57bc26ce79075ad19c8,39,47),(0x45160115056cead40a8,39,54),(0x7c804b9ef3edc0f86f5,39,55),(0x29595a9e5b4bb996d05,41,55),(0x294a8e06857827f636,42,43),(0x1e06735e465664310f2,42,55),(0xc6f8d4ea47d8bd06d125,43,43),(0x9aac594250794080623,43,52),(0x1b698152177b016ea000,44,47),(0x38ad59d4a7dc016a5d8,44,49),(0x9320cdba58d1e29307fd,44,54),(0x94fa7c9e29c114b2d1cc,47,49),(0x683941388cd45258c068,47,51),(0x1caf44969d0e157db6744,47,56),(0xd0f3294fff22279a4689,47,57),(0xdea47949041d703deaf,50,55),(0x8a15a4dd37b09abf42e,52,52),(0xdb8d21c0a0c69ac4c5a,52,55),(0x7d3ac91228f993f0b939,54,58),(0xa5e3f67f5a97cd444b47,55,55),(0x2341d9231babdef4e3890,55,56),(0x122b1947404eeeb90472,55,57),(0x4cd7da7f697be489fb9b,58,58)]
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
theorem conclusion : AffineWireTree.Solves t14014 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14014

namespace W113Vega13.C00.N14015
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14015
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14015.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x39d2ff3505be6276,0x110210001111,[.raw 2 0x35f7f55 8 0x130020b04013a02]⟩,⟨2,0x3c00981b010cedfc,0x1001020110001,[.raw 2 0x1f7f5fd 29 0x138020a3923371e352d31052d052c0227121f0a1e041a021950017819]⟩,⟨2,0x1418f35d9df8ac46,0x1001010120001,[.raw 2 0x1f777fd 23 0x138020539053705360f31052d0421021a041128011913]⟩,⟨2,0x221aedbbc0508766,0x1001010120011,[.raw 2 0x1f777f5 10 0x1380201040131020204]⟩,⟨2,0xaf78173cdae70d0,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x282d69258b2e6bb6,0x110210001110,[.raw 2 0x35f7f57 12 0x139020104012f012c012b06]⟩,⟨2,0x35159531ff7806c,0x120101011001,[.raw 2 0x37ddd7d 12 0x131012f012d060132020104]⟩,⟨2,0x6b03fcff09573bc,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x13a020130020b04]⟩,⟨2,0x4142f6828d7e4004,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13a02012d020304]⟩,⟨2,0x2d94e0c1fda79384,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13a020304012d02]⟩,⟨2,0xd3f6f5ee53f9984,0x1021010100111,[.raw 2 0x1f777d5 32 0x7d3802de3601af3001af2d152a0429321d5a1a321901d2163210089a17013102]⟩,⟨2,0xb5f7dd4fdedb610,0x10010201111,[.raw 2 0x3df7f55 10 0x130022304013a020b04]⟩,⟨2,0x31cc6f85e1222820,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013a02]⟩,⟨2,0x5c8f17c1d1bdc104,0x120101011000,[.raw 2 0x37ddd7f 32 0x131027d3802de3601af3001af2d152a0429321d5a1a321901d2163210089a17]⟩,⟨2,0x48d24128238f1274,0x110101021000,[.raw 2 0x35ddf7f 27 0x131020f380a3705360a2c0a240a22041d101a02130210060e2817]⟩,⟨2,0x9fe9665ce0f4e3c,0x1021010100110,[.raw 2 0x1f777d7 12 0x1320201040131012f012d06]⟩,⟨2,0xae9a5a389f5fe62,0x110210001101,[.raw 2 0x35f7f5d 12 0x139012f012d06013a020104]⟩,⟨2,0x73b2c0b198f09e2,0x110120001100,[.raw 2 0x35dff5f 22 0x13902012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14015.length) := [(0x1d3c4b02b5214cb8,1,16),(0x3537625c7248f7cc,1,18),(0x1091affea65193fec,1,19),(0xd50d1fa25590fd04,1,22),(0x1ad32fbf411e54844,1,26),(0x6a60b88e9644f554,1,31),(0x25b53df87ff7108a0,1,33),(0xbcf60354d040bdc6,1,45),(0x195e0c6628cc37ca6,1,53),(0x6bfff3acd4cdc3218,3,11),(0x399dd0409af789b0,3,54),(0x6475c3f6ffaf2968c,3,56),(0x6e01ddc364af478ae,3,57),(0x3a55486823b102c,12,39),(0xb296c2b1a022e4e0,13,35),(0xe3d0a0f0ab15430,14,14),(0x30cea1b8d9d364,14,39),(0x24bb457ef2adcd8,16,39),(0x796d7d4ba0f1030,17,17),(0xd43099f86ed5984,17,44),(0x2a37f78f24e00968,17,49),(0x39f756c29add1780,17,54),(0x21b84b75780c7128,18,29),(0x226be19d03873588,18,49),(0x9441b68181275db4,18,54),(0xbe5997fd040cf80,19,29),(0x5e06e483c26c978,22,57),(0x1d7a44ca4a50006b8,24,35),(0x2369ede010e274a8,25,25),(0x152acef87cfd6d7f0,25,48),(0xa3a5079adacd2fce,25,57),(0x18cd0dced04a79f8,26,26),(0x777be6d46086f9ac,26,57),(0x27147acd53474188,29,31),(0xa85e824032d40228,29,35),(0x1e3fb47c5c22c0c8,29,36),(0x103b46728652a981c,29,45),(0xcbb7fb136112234,29,49),(0xf1fda3e2e116064,29,52),(0x79858d2ffee148ac,30,57),(0xf80724a1e2b43a9a,31,57),(0x5162d22e9da30cf8,33,49),(0x11b00222eeb57a53c,33,57),(0x22fca11bf28024c8,34,39),(0x671632f8564b919c,34,43),(0x492fc5d34fcccb114,34,47),(0x32f8d61a4c9a9a44,34,48),(0xa58be1f9123ed04,35,39),(0x14d988e80ef60f64,35,51),(0x56c1db0628862910,35,54),(0xd91e2e986401aaa4,35,55),(0x327b78450cb38d434,35,57),(0x1128f933a0f6fc76c,36,58),(0xc555b83327554c,39,39),(0x183cd7a8f5cc1422,39,54),(0x367fe4eafa154bc4,43,43),(0xde286251df6e6cda,43,48),(0xdce2e74447040a64,43,52),(0x5c64bf161b9e9916,44,44),(0xf94967036035a9e,44,49),(0xa9728cc543c63da4,44,58),(0x1da28ff0643bc08fc,46,47),(0x1fd4bf3b072ad582,46,54),(0x174515a3b53ffd8d6,47,49),(0x2633c848d947a6f0,47,56),(0x248c34f1e4fbcfaf,47,57),(0x3b05465a00118e48,47,58),(0x600caef3c4099f38,48,52),(0x4da737ce825c53db1,48,57),(0x13f7b6667ead76fee,49,49),(0x1c0ddd8b8aea427c2,49,54),(0xaffb3c22a5cdb608,53,53),(0x2019a69ab506fc18,55,55),(0x43207ca94f3164dc,58,58)]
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
theorem conclusion : AffineWireTree.Solves t14015 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14015

namespace W113Vega13.C00.N14020
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14020
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14020.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x26d32,0x110101001112,[.raw 2 0x35ddf57 6 0x13c02013802]⟩,⟨2,30701,0x1001010120001,[.raw 2 0x1f777fd 10 0x1380201310202020106]⟩,⟨2,0x45320,0x1001020110001,[.raw 2 0x1f7f5fd 17 0x13802013d013a02370133012c0403020d]⟩,⟨2,82646,0x110101021000,[.raw 2 0x35ddf7f 32 0x13102283a693850372336462c012a1e221a1d621a021812130a10120e01ff1b]⟩,⟨2,0x29b5c,0x120101011000,[.raw 2 0x37ddd7f 32 0x131027d3802de3601af3001af2d152a0429321d5a1a321901d2163210089a17]⟩,⟨2,7409,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,50984,0x10210001111,[.raw 2 0x3df7f55 23 0x13002143d0a3b0537053405320a2c021d061902131913]⟩,⟨2,5728,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1f0fd,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13d02012d02]⟩,⟨2,42077,0x1101100211000,[.raw 2 0x175fd7f 31 0x13d02053b1439053814370f3428300a2d0f2c14245a230220021906153c1b]⟩,⟨2,39933,0x1020100111100,[.raw 2 0x1fdf55f 29 0xf3b0539193614310a30052f322414230a22061a021802142819013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14020.length) := [(3102,0,0),(4709,0,1),(5408,0,2),(5554,0,3),(5944,0,4),(4914,0,5),(5336,0,6),(5691,0,7),(5783,0,8),(4583,0,9),(4655,0,10),(4940,0,11),(5814,0,12),(2447,1,1),(5129,1,2),(5181,1,3),(5163,1,4),(5711,1,5),(5367,1,6),(5386,1,7),(5038,1,8),(5762,1,9),(6158,1,10),(4823,1,11),(5387,1,12),(2744,2,2),(5498,2,3),(5166,2,4),(5201,2,5),(5073,2,6),(5533,2,7),(5420,2,8),(5800,2,9),(5597,2,10),(5408,2,11),(5110,2,12),(2624,3,3),(5746,3,4),(5406,3,5),(5456,3,6),(5349,3,7),(5520,3,8),(4968,3,9),(5051,3,10),(5028,3,11),(5588,3,12),(0x9db80,3,29),(0x94de19,3,34),(0x5526b,3,58),(0x1c5ce9,3,59),(2738,4,4),(5003,4,5),(5223,4,6),(5759,4,7),(5529,4,8),(5101,4,9),(5029,4,10),(5496,4,11),(5598,4,12),(2827,5,5),(5393,5,6),(5312,5,7),(5119,5,8),(5805,5,9),(5811,5,10),(5632,5,11),(5249,5,12),(2700,6,6),(5610,6,7),(5186,6,8),(5338,6,9),(5525,6,10),(5384,6,11),(5555,6,12),(2665,7,7),(5661,7,8),(4725,7,9),(4776,7,10),(5247,7,11),(5679,7,12),(2773,8,8),(5186,8,9),(5134,8,10),(5185,8,11),(5456,8,12),(3155,9,9),(6074,9,10),(5535,9,11),(4666,9,12),(0xbd9d0,9,36),(2939,10,10),(5859,10,11),(4839,10,12),(2336,11,11),(5362,11,12),(2946,12,12),(45950,13,59),(5272,14,59),(0x89146,17,61),(37616,18,49),(0x31c5e,18,61),(69648,21,61),(0x1feba,22,59),(1621,23,49),(0x6fb51,24,34),(0x3fcea,24,36),(71274,24,59),(0x2a42c,25,57),(0x2904a,25,61),(0x233f3,26,59),(0x286bc,26,61),(0x51b3c,28,61),(9235,29,36),(3244,29,39),(0x2c9ea,29,44),(5831,29,47),(0x39e43,29,49),(60689,29,55),(40983,29,57),(0x49f94,29,60),(27552,31,59),(60103,32,49),(97528,32,59),(0x5a024,33,59),(0x1cd42,34,39),(0x4d6db,34,44),(25069,34,53),(0x4cc2d,34,55),(0x599b6,35,54),(0x283b25,35,55),(0x30fb0d,35,61),(0x6a722,36,44),(0x1e963c,36,49),(0x21649,36,53),(35289,36,54),(0x189f7,39,55),(65573,39,59),(0x1c799,43,44),(0x8956f,43,52),(0x3370e,44,49),(0xefab6,44,55),(0x84afc,47,49),(0x2f127,47,54),(0x2365f0,47,55),(0xcf00d,47,58),(0x85158,47,61),(0x2f5a2,48,48),(0x1be39,49,49),(0x46060,49,54),(0x16b6e3,49,56),(0x258e2,49,59),(0x2c163,50,52),(91092,52,52),(0xe20b9,52,55),(0x2b8f6,52,56),(90355,52,57),(0x7ee6b,52,61),(0xeb9e9,54,57),(0xc9bc0,54,61),(0xb7090,55,57),(0x4c997,55,60),(0x18241d,56,57),(0x84a00,56,61),(0x2659c,57,57),(0x6e8c9,57,61),(19896,58,60),(16910,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(416,![18,-21,40,1,6,-23,-27,-7,24,26,-4,-2,-34]),(186,![38,-18,-5,13,19,-20,0,21,15,-40,-36,-10,24]),(558,![12,40,5,8,-5,-5,4,-6,6,-2,-20,39,-7]),(312,![12,-11,-30,32,-32,-21,-23,40,-11,20,20,19,1])]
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
theorem conclusion : AffineWireTree.Solves t14020 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14020

namespace W113Vega13.C00.N14023
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14023
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14023.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x2df85f473911a7f7f98f6339a,0x110101001112,[.raw 2 0x35ddf57 6 0x13c02013802]⟩,⟨2,0x5356875ef1c68cdb6bd4082fa,0x120010000111,[.raw 2 0x37f7fd5 29 0x13f02143b55394136018731052f142e0127101c22170a152a1401c317]⟩,⟨2,0xf1a9a0d499810aca25d8f1a,0x110101021100,[.raw 2 0x35ddf5f 35 0x503f643d193b32361435053401fa31012734211220081b2a18341102f71b0138020104]⟩,⟨2,0x113d708ff5e88ff69d22a82,0x111021000001,[.raw 2 0x357dffd 23 0x13402053f053b053114240a23021a021906181e010f13]⟩,⟨2,0x43a13759e5d3708981b9976e4,0x120101010001,[.raw 2 0x37dddfd 14 0x13e013801310601320203020106]⟩,⟨2,0x8071489c255e506bdaac27ae,0x110121001100,[.raw 2 0x35ddf5f 31 0x143f0f3d0f3b193419310f2c01271424061f02190e1832033c190138020104]⟩,⟨2,0x3ccb8540f7584adf36ce968a,0x110121000100,[.raw 2 0x35ddfdf 35 0x323f233b0a382d373c341431052e282c012728240219121802136e1b01380203020106]⟩,⟨2,0xb772a77baf56dbff8a7a306e,0x1020110101100,[.raw 2 0x1fd775f 16 0x1320224020306013f01390131020908]⟩,⟨2,0x2854f34113cb1dfa9c259e1a,0x110110200100,[.raw 2 0x35d7fdf 41 0x2933f323701e13401963201af311930192f01e12c022a082703c224058a22461804a61b0139020304]⟩,⟨2,0x5e22b7f8ddcf1c42578abc10,0x110110201100,[.raw 2 0x35d7f5f 33 0x413f3c3b5f3432312330232c0127462428230298221c1e2c18640301cd1b013902]⟩,⟨2,0x22cc7d1056210db5cc3fe836,0x110112001100,[.raw 2 0x35d7f5f 29 0x143f0f3d0f3b193419310f2c01271424061f02190e1832033c19013902]⟩,⟨2,0x139a58f72875f257cb0b225bc,0x20110101110,[.raw 2 0x3fd7757 35 0x1370222020306323f373b4b392d3819361e351e3437310f2f052e052b01270c1d5f1b]⟩,⟨2,0x200b3c5ac4af099bbc49d1124,0x110001020011,[.raw 2 0x35fdff5 26 0x13f0139013106012a01290128012701261421141a461801af11]⟩,⟨2,0x143c251a7b091f939913d9666,0x1001020110001,[.raw 2 0x1f7f5fd 29 0x138020a3f1e3719352d31052c0227121f081e041a021902183c016919]⟩,⟨2,0x2ae43168cf9f440877c8ed5d6,0x10011000112,[.raw 2 0x3df5fd7 8 0x13d02012f020b04]⟩,⟨2,0xdf3c05d15a35ddf55f8d7b14,0x1001010120011,[.raw 2 0x1f777f5 35 0x138020104503f643d193b32361435053401fa31012734211220081b2a18341102f71b]⟩,⟨2,0x31f413c55614258e9d077e06,0x10211000110,[.raw 2 0x3df5fd7 8 0x13702012f020b04]⟩,⟨2,0x16c3654e653622a03f766263c,0x1001020111001,[.raw 2 0x1f7f57d 36 0x13802030403c23f03f437643502933101af2c02291227321f141932185a131e0d06d219]⟩,⟨2,0x19fd19c026b53ff52a1f2648,0x1021010101110,[.raw 2 0x1f77757 14 0x1320203020106013e0138013106]⟩,⟨2,0x334fcf9a82a139e0b754c7b0,0x121001010011,[.raw 2 0x377ddf5 16 0x13f0139013102090801320224020306]⟩,⟨2,0x88ec6e5aad105fad1b3a1e2e,0x111001020011,[.raw 2 0x357dff5 27 0x13f01390131020908053f053b053114240a23021a021906180f11]⟩,⟨2,0x4a2653f31b926a33a04e739a,0x110101021010,[.raw 2 0x35ddf77 34 0x1310201040f3f01873d01d23855367835412f642c052a022108202a1a1c18038b19]⟩,⟨2,0x3010f61ffa6f955c3122cea8,0x120101011000,[.raw 2 0x37ddd7f 22 0x13102193f32361930032a0229141a1e160a1501af11]⟩,⟨2,0x13e54a7ec385cc6e317011570,0x110101021000,[.raw 2 0x35ddf7f 31 0x1310202933f019636192c072a0329462101a01a6e19781832130a0e058a17]⟩,⟨2,0x8899435ca4be54ed887081f0,0x1021101110000,[.raw 2 0x1f5d5ff 32 0x323901af3701fa3602933101c82f062a042805273c19141302f715013f020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14023.length) := [(0xcc5de2e8c57de9952549aa6a,1,42),(0xf71e177629a8d518978f8a18,13,18),(0x1f0ab4a78000cbe2dbec208fa,13,59),(0x258195c8d54ac3de9828adb8c,14,29),(0xb702f12c3657df748eed8e68,16,17),(0x22cdf73756ee28d32ff420cf4,16,18),(0x140a5a7cbc91a353080d3ea54,16,32),(0x21e666677294d792f486acb76,16,59),(0x557d15ddb54c41c558f3c54c,17,17),(0x1677d306ecd044fa6c97be2b8,17,19),(0x2b4a2a3335791aa248fc9edf8,17,29),(0x1a4127ddb33172d956809698e,17,54),(0x19c8ea44feb34bc2d7d76d41c,18,26),(0x382c98653dba282068fbdfc8,18,29),(0x17db06ecff5a9f8f39cfcb660,19,33),(0x27bc0e2237199a64caaab84b0,19,54),(0x20f9f33d5accef97a79d5e7c4,20,31),(0x3368d631baf6e236f84eb3d34,20,52),(0x2357cb962d0995cc34f57c188,21,63),(0xbbf5c6a02fcf99c3f0356838,22,39),(0x79025519f2c97401836bfcde,22,58),(0x6b105c1e370a832f3de7a876e,22,63),(0x540b5fdc64b66d13ad8541e,24,42),(0x70e27376b43b35a57087db9f2,24,44),(0x403c405b9a936f62423a37cdc,24,50),(0xc48aa950dbbbdc3a9566049e,24,55),(0x67cf8e06476dc2aa39f7a40,25,40),(0x404d37f48b302a2c12cd4942,25,42),(0x25e6d248cb8118bc21129773a,25,43),(0xdd8371bbf43544aa84dc9a84,25,52),(0x287e572b7a7db86fe2f11cef8,25,56),(0x141416d951cbcdb31d4c26a28,26,59),(0x53015dae6c939163a5f7b7b4a,28,49),(0x18d26f85c9b9050d7f66fa4aa,28,63),(0x2d45a65c766dc20d5ba59c78c,29,33),(0x4eede55577a20c8162d44e34e,31,49),(0x42583eac255b89676b034896c,31,54),(0x1b82a95ccd444090fb418a692,32,44),(0x2425ca1f3845e6afa377f6894,32,49),(0x59807a52992f4348e2a133c0a,33,49),(0x3d6d7390062fe61aed37d0ae8,33,59),(0x533c07a8703ec32a62e6c2cca,33,63),(0xbf0cf56fe3d80fc06b15182c,35,41),(0xcafdc2a4d5bccc2b50bfe18,36,38),(0x823e484043b0a5e38d74831d,38,47),(0x60b1a417df6bef8e2dc1681b,38,59),(0x8309664bd373314654b0ee0,38,63),(0x90cbaf461191d42f67f22a4,39,39),(0x980886c1240393c047b503b,39,42),(0x1153912e883c30b052f840b13,39,44),(0xc411c47bfb55273f7e7fb894,39,47),(0x7b825792e4ff318937285884,39,48),(0x4616625eecfa712596af46f0,39,50),(0x54ba65a72991fa748467bac7,39,59),(0xc968922b5ea401bb2b46c1ae,39,62),(0x32cb99fa9bdef76c5ee49885,40,43),(0xfd59ea0e0c5ea0d4d7db8bef,40,47),(0xc04d641154b81c0916237d5c,40,49),(0x74517b679ca783d399db17f2,41,52),(0x140f181c113938dd1dabe74c5,41,57),(0x2f0b0c090b789b3f01ab0d43,41,61),(0x3b1ae3536ff4700e97ea4087,41,63),(0x1dbce31b374ca64c9962db650,42,49),(0x32ae9d2373a9561776f0a328,42,55),(0xacf575529d3108475d1518c4,42,63),(0x8d8bc76192bd7b2ea875867e,53,54),(0x62a7ed06b895b627d019020d0,58,58)]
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
theorem conclusion : AffineWireTree.Solves t14023 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14023

namespace W113Vega13.C00.N14025
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14025
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14025.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x141c3168d7d48b7745e0,0x110101001112,[.raw 2 0x35ddf57 6 0x13c02013802]⟩,⟨2,0x53f69b006fe597240900,0x120101010001,[.raw 2 0x37dddfd 14 0x13e013801310601320203020106]⟩,⟨2,0x54fcb1cb9bf81c435ca,0x110101021000,[.raw 2 0x35ddf7f 25 0x13102053e14380a3705360a2c041d101a02130410040e2815]⟩,⟨2,0xd91001267768a281ed0,0x110121001110,[.raw 2 0x35ddf57 10 0x137020b020306013802]⟩,⟨2,0x1b1d71c64ad5e4286380,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013f02]⟩,⟨2,0x199dc7bd829e7049fa0,0x1001010120001,[.raw 2 0x1f777fd 10 0x1380201310202020106]⟩,⟨2,0x1d2bfcdf047a9abe8a60,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x138020137020b020306]⟩,⟨2,0x14061059dfffdaea8f20,0x1001010111002,[.raw 2 0x1f7757f 8 0x138020304013e02]⟩,⟨2,0xe5c17dd67268b31c006,0x120101011000,[.raw 2 0x37ddd7f 30 0x131027d3d7d380293364b304b2d132a0629321d6e1a01be16321007b617]⟩,⟨2,0x28ce93f78214fc05f360,0x10110201110,[.raw 2 0x3dd7f57 12 0x13702220203060140022304]⟩,⟨2,0xfce860ecf85ef0ea660,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13f02012d02]⟩,⟨2,0x10c409fb7fde4651f270,0x121011000011,[.raw 2 0x3775ff5 27 0x133020a3f0f3b233614310f30052f3c2414230a22081a02103217]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14025.length) := [(0x1f5e8d8d31451ecc9fc0,1,16),(0x87207c8b989b6958a8c0,1,36),(0x82800c4185bb6a313c0,1,42),(0x2103d11cc1a13ddab2b0,1,44),(0x289b53412d764c08f0a0,1,50),(0x62621ecb1507b381ef10,1,55),(0xdd063316c5f0735f30a0,1,61),(0x2a8533bc1e73d002714e0,1,62),(0x3afbb93205dfdb9f06fe0,3,34),(0x15879ec3eb8842d049120,3,35),(0xd36cb5a240065da1aea0,3,50),(0x1a8a5e137089c5d69a4f0,3,58),(0x6357545320c33370d180,3,59),(0x9647d1d810f0c6893aa0,11,33),(0x20b06e78fc27ab67d42d0,11,44),(0x4477f01d90146ba35500,11,53),(0x11f105bb181e06a914510,11,54),(0x3596944b7863c153a0e0,11,57),(0x3895404c6ae89962e1b0,11,61),(0x24b84fcb1780d448800,11,62),(0x8c120790d0044c9ca20,17,34),(0x433273fbcbe6ff3bb432,18,49),(0xff1962c77af528f3f6c,19,49),(0x213c0e4fffdfe63db30,22,39),(0x21a996573181c4fe5fc6,23,49),(0x21e742d8b0f53b320400,24,59),(0x59cd0f962ecaed341260,25,35),(0xeeff9c02372fcfea1320,26,34),(0x6c5843a3878d9717de0,29,29),(0x2d6e933fed665671cf0,29,39),(0x3324ca0eb8e8795d93f0,29,44),(0x73be309fa21ceac4a62,29,49),(0xbebf3dd64ddc0429610,31,54),(0x3b8febe145a336793800,31,58),(0x1905633db319b4c535c4,32,49),(0x6e9452d2cb7e02fc2578,33,49),(0x182f5b5ea43bd7ff0470,34,39),(0x126db0a8cba2bc07685f0,34,59),(0x69c81864a24b8b0e8b20,35,36),(0x3669c965a2123408310,35,39),(0xbfeac82c7a1e55ecaa80,35,47),(0x100a63eaa0e9a0f132de0,35,56),(0x12e310ad234985b80d670,35,64),(0x1e60855ac5c8506dbe7f8,36,49),(0x1480875ac0f9704a689c0,36,54),(0x6313c8f8f2c9af8f4c70,36,59),(0xe0842e87260e0af808,39,39),(0xa8e7338ddcd6dee8150,39,47),(0x508b5e01dc3241d4108,39,52),(0xae2b4e544b57fceece8,39,59),(0x898a3790b2615840950,39,61),(0x4ffb25ca50588180920,39,62),(0x4c404ba3d115aeda447,42,49),(0x3608be287888c8576a40,44,44),(0x12d8d4c4277a7fd8b6e8,44,58),(0x24c0707c54eb4b837cc0,44,59),(0xf57f366f01c388f2ebf4,47,49),(0x7abf1b92d1f5b31e2220,47,59),(0x8d698572856d159eb938,48,52),(0x5bb1fc26c8696ad1bc68,48,54),(0x44fd53cf80b1342bbdb9,49,55),(0x9ce7240e93c5fbdd2e1,49,59),(0x4cacdb2634446dda3db1,49,64),(0xf79f8b1c0a93196c598,50,51),(0x666a758fb5bac9a241c0,51,52),(0x25feb0214ad6ed18a330,51,54),(0x312626967ad6b1355888,51,61),(0x16e065a988f0fc5d0f08,52,53),(0x3633219baacea6d45df0,52,54),(0x2c5c0808e6c6866458d0,52,58),(0x4663f868849c2de890,53,53),(0x4633b398c26e9d88aab0,53,60),(0xfe58a916d269acafa988,53,62),(0xf0287d767dac6fdd1a70,53,64),(0xaa61db330a634d7c8d20,54,62),(0x16699a181d2aabb7d8338,55,62),(0x28c597928c682fad3ce8,56,57),(0x14e7e0c497bc0ec00ba80,57,64),(0x3ba7b058950e04f57498,58,58),(0x27142213d3f6a999c660,58,61)]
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
theorem conclusion : AffineWireTree.Solves t14025 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14025

namespace W113Vega13.C00.N14026
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14026
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14026.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xb59bc9ac64cf0c31d1384a4,0x110101001112,[.raw 2 0x35ddf57 6 0x13c02013802]⟩,⟨2,0x48e398c0af86f842a0453d4,0x1001010111002,[.raw 2 0x1f7757f 8 0x138020304013e02]⟩,⟨2,0x9e4bf7f72ab7239ff42d460,0x110110201100,[.raw 2 0x35d7f5f 23 0x540053b0a340531052c1e22041f041802101413013902]⟩,⟨2,0x2b91c34d621ee8767dc366a,0x110121001110,[.raw 2 0x35ddf57 31 0xa402337233505332d310a2c0227161f061e0219021802105001781b013802]⟩,⟨2,0xf9e9843135966cd8a6bbc0,0x1001010110002,[.raw 2 0x1f775ff 6 0x13802013c02]⟩,⟨2,0x16f56a4b630bf2157aa08f72,0x120101010001,[.raw 2 0x37dddfd 36 0x13e013801310655400f3a37360f3519311e2f1e2b0627061d201a0e160a140a0d01d71b]⟩,⟨2,0x9421177e19b5171f5a6c8ea,0x1001020110001,[.raw 2 0x1f7f5fd 31 0x138020a402337233505332d310a2c0227161f061e0219021802105001781b]⟩,⟨2,0x2edab87e25695bb59030474,0x1001010120001,[.raw 2 0x1f777fd 28 0x138020a401937143619353c310f2c01271821021a06110196016e17]⟩,⟨2,0x63d63560c4d0128af9944b6,0x1120010001111,[.raw 2 0x17f7f55 41 0x13a0202f240028e3f643901dc3701af3403b83202a731038b2f02c02c012901ce1d081c301905c61b]⟩,⟨2,0x93d9b90f1fea6e6ed23eb1c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13f02012d02]⟩,⟨2,0xba257efa10de67e43dfe052,0x111021000011,[.raw 2 0x357dff5 25 0x133020540053b053a05380531052c1424021a021906181415]⟩,⟨2,0x21686f69d3a86df57af818,0x1001010120011,[.raw 2 0x1f777f5 29 0x1380201040540053d053b053605351431052c0421021b021802111e17]⟩,⟨2,0x13f992959a1ecb147726260,0x121101010001,[.raw 2 0x375ddfd 34 0x373e693b5f38553602893414305f2f692c0628402101b21d3c1804dd190140020c04]⟩,⟨2,0x41baf8e9b4655582b830cbc,0x1010010201110,[.raw 2 0x1df7f57 12 0x140020c040133012f012c06]⟩,⟨2,0x4b3caa40dcbb73a28314060,0x10012000111,[.raw 2 0x3df7fd5 8 0x13d02013f020b04]⟩,⟨2,0x2c462726965581017c75e54,0x110101000112,[.raw 2 0x35ddfd7 8 0x13e020138020304]⟩,⟨2,0x2e312af1805407b1f3c246e,0x1000120111100,[.raw 2 0x1fdf55f 25 0x540053b053a05380531052c1424021a021906181415013302]⟩,⟨2,0x11b93f6b4356365d05c49e4,0x1001020111001,[.raw 2 0x1f7f57d 10 0x1380203040137020b04]⟩,⟨2,0x46b5648bc7bd401ecf54b4c,0x1010010201100,[.raw 2 0x1df7f5f 16 0x140013b0138060133012f012c020108]⟩,⟨2,0x1d26e56197ae3cb91d1197a,0x101101210001,[.raw 2 0x375ddfd 12 0x133012f012c060140020c04]⟩,⟨2,0x669a06af6ac81286fbc016,0x1020010101100,[.raw 2 0x1ff775f 26 0x140013b013806012a01290128012701261421461d141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14026.length) := [(0x3d5019044d8dece1112f70a,1,42),(0x182755a1add0f2f8358b1c0,9,39),(0x86ae2828225ec4417500998,11,33),(0x1241ea04de87dfd49f428694,13,47),(0x6713deca682c9b1aa4a94c6,14,51),(0x3e807ec2c91e9875cd682e0,15,49),(0xbe70bf7fcfb8cb2ae913fb6,16,44),(0x205d49573d9e6c8dff4d9c4,16,47),(0x23b8bf090bc21e675c5f8a8,16,49),(0x222061a7db67ed6cf5189fa,16,54),(0x14e3c375e13b2cac6c82c42a,16,59),(0x10aa164ff500371657567c0e,16,64),(0x5ef96b3fd8d57c506e87ff4,17,19),(0x1a16fd373cd9530e6819858,17,24),(0x24eabab330852f4fd59210,17,39),(0x28c31931b00102d985f7d84,17,44),(0x19e00d94fafa1b2af097555a,18,49),(0xbae306e983595f506fe58be,18,53),(0x235c796cf0f665a0a354a136,19,57),(0x4909449ac0e0a28e5d64404,19,59),(0x81ade669f3ac0ba6e36f206,24,44),(0x1faafa764d46dea92f4e50e4,24,47),(0x1112a293df397a74c0bd05c,24,54),(0x123d2f0fbd5eab04e1a43cf2,24,59),(0x24f2e6b23a897d2f13acc2b6,24,64),(0x12241f5a84725c9eab978806,25,43),(0x8ca885c1f15ceccb2ca1432,25,52),(0x1cab9e74c207e7ad8b4fbabc,25,56),(0xdf5bb0a33d6b72927428648,28,49),(0x4b27d56cbbfbb274e18977d4,29,44),(0x7b5d094aa56219043282dd8,29,53),(0xfb0dc3123637c159be32188,29,58),(0x1a1a80e03fde697512687fbe,29,61),(0x1addb110debc833951e02d16,29,62),(0x511b72a20971cf527cb59a6,30,59),(0xabf647eb08ecb5216a1cbcc,31,54),(0x19e63a7777501729cf543948,32,34),(0x74ec20d1600f9033fd6334c,33,36),(0x1d407bc75b3f71c84a5aa8c4,33,49),(0xe4afdbf3a893571b12f8df2,33,58),(0x17a929866c262bde5b4df978,36,54),(0x37ebf7c7c228c53d47eac1,39,39),(0x4cb4dab21898591bde52575,39,47),(0x1f0f158fc53a08c4652dba9,39,52),(0xbf3d0840d1d713f73ede1b,39,57),(0x73347f021f06446af6c3d9,39,59),(0xd72ac7c455de259f15286d,39,61),(0x72c1cce22ba82409293afb2,39,62),(0x1ef80638918aace2d540eb7,39,64),(0x2a4f9354accc8bb5d9750fd,40,49),(0x4daab23581f11df147d65c,40,58),(0x21ce09be4ddc78e4452bb18,40,64),(0x2553cee5e97da3c9d7f0490,42,49),(0x21d6a41e6eea0d5fd341051,42,53),(0x4373b4532bb312d3df81c78,42,64),(0xe225cc8b136acd8f890ad51,43,52),(0x9d6184531067ac8fb7eb013,44,44),(0x1337f1d5eab0261e0606da13,46,47),(0x15f8fece684e38c9122ad086,47,49),(0x2487405b566e957ab9077c1a,48,49),(0x1f93a747c1a7aacaa5aeca15,48,54),(0xe0e419e942ae14ec1b34fb9,48,64),(0x1f917f9a2b423c1290db9a9,49,62),(0x1e9bd9250df1fbe7b4270669,51,52),(0xec08428daad1b9a7c7672f9,52,52),(0x83488301d6aae134aa049a6,52,58),(0x1ca080f11946d3959ddabdae,53,54),(0x727084cd2adabe2ce0f04c71,53,62),(0x1ddb4914692f6d2411f8474c,55,55),(0x4f890903db405c14c67fce79,55,62),(0x3075c2426511bf2437d04355,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t14026 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14026

namespace W113Vega13.C00.N14027
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14027
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14027.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x6ecbd896f49b4e21ccf02acca,0x1001020111000,[.raw 2 0x1f7f57f 28 0x13e021937193519302d2d192c022a022928240a21141f081b01a517]⟩,⟨2,0xa0c9bc800ec74be0feaac6bd0,0x110101001112,[.raw 2 0x35ddf57 6 0x13c02013802]⟩,⟨2,0xc61217404e1fb1fca47254ff2,0x110101020011,[.raw 2 0x35ddff5 25 0x53d0a3a05390a31052c14240a22081d02191913013e020204]⟩,⟨2,0x2e70f6c1dcf5610a59db39a9c,0x1001010121100,[.raw 2 0x1f7775f 25 0x13e020204053d0a3a05390a31052c14240a22081d02191913]⟩,⟨2,0x9e32518ba821be119889697d2,0x1001020110001,[.raw 2 0x1f7f5fd 27 0x13802053e0f370f3514310530052d052c0127081f041e28013717]⟩,⟨2,0x2e3a94441bf1275957846aba8,0x1000120111100,[.raw 2 0x1fdf55f 21 0xa3e053d053b052c1e24041a0418020f1911013302]⟩,⟨2,0x2f81c3de779a3a18b20019d3a,0x1001010112000,[.raw 2 0x1f775ff 6 0x13e02013c02]⟩,⟨2,0x18944dd180b16daf0244623ca,0x1101100111002,[.raw 2 0x175f57f 8 0x12f020b04013d02]⟩,⟨2,0x3dd43361a8341ada25436c032,0x101101210001,[.raw 2 0x375ddfd 18 0x133012f012c06013e013d013b022202010a]⟩,⟨2,0x3d7c3eb12d4570799a6f2062c,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x9adede1e14df93c45cedbf3c8,0x1020010101100,[.raw 2 0x1ff775f 28 0x13e013d013b022208012a01290128012701261421461d141a01af11]⟩,⟨2,0x20c7a5ba0e912ab273569108a,0x121101010001,[.raw 2 0x375ddfd 45 0x1e63b01c33801a03603cc34463001c32f01e62c0a28722102c61d161b4e1808cc19013e013d013b022202010a]⟩,⟨2,0xf75dde74eb33eaf4f298a308,0x1001200111001,[.raw 2 0x1f7f57d 8 0x12f020137020b04]⟩,⟨2,0x12ba327a77356dfa4b522dcb0,0x110101002111,[.raw 2 0x35ddfd5 6 0x13c02013e02]⟩,⟨2,0x1370750b64e93e06eaf9a3dc,0x1110020001111,[.raw 2 0x15fff55 14 0x13a02013e01370133012f012c0a]⟩,⟨2,0x2f1b6349d1bb4ca84e796b636,0x1010010201100,[.raw 2 0x1df7f5f 18 0x13e013d013b0222080133012f012c020108]⟩,⟨2,0x155226e546f765dc40565dc7e,0x1010010201110,[.raw 2 0x1df7f57 18 0x13e013d013b022202010a0133012f012c06]⟩,⟨2,0x76d6659b9dd60d1eafe8c2a8e,0x10012000111,[.raw 2 0x3df7fd5 24 0x13d0201af3e02933104290b27281a46136e126e1105d511]⟩,⟨2,0x301762188d369f4bdb946587c,0x120101011000,[.raw 2 0x37ddd7f 30 0x131027d3d7d380293364b304b2d132a0629321d6e1a01be16321007b617]⟩,⟨2,0x421c7d5e13719f0d31a8ac754,0x110110201100,[.raw 2 0x35d7f5f 31 0x1e3e0f3b053a053523340a312d30282c01275a220420021f0610461b013902]⟩,⟨2,0x477978c46eeca53e0649b981e,0x1021010100111,[.raw 2 0x1f777d5 30 0x7d3d7d380293364b304b2d132a0629321d6e1a01be16321007b617013102]⟩,⟨2,0x283fc98359bc96fe83a76df0,0x1121110000,[.raw 2 0x3f5d5ff 14 0x13e01370133012f012c0a013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14027.length) := [(0x170cce3204c161831925a9709c,13,35),(0x591692386324004a2739f4034,14,14),(0x59c265882cdd6796ca357a5dc,14,57),(0x8cc65bd9dd33054317722adbc,16,35),(0x2c3a96a5a8629a360ec3acf74c,16,60),(0x22abb6a81cbe5113f90eb5c2c,17,17),(0x32f71a217ae4902cbc02d0292,17,44),(0x3e32b055579d976dbcfb25ffc,17,53),(0x4b48442b9a95b4fcd4ddfc554,18,19),(0x93e4343f7b706102eb4b5c22,18,44),(0x576c435f8bf6de99fe2c1ffe0,18,49),(0x3bc51fecd38d71db3030485b4,18,53),(0x16672871c035f6e1c3c65eb1fc,19,35),(0x9435ff11ad3c12d563522222e,19,57),(0x28e958596e8c4e6a3fc27032c,22,55),(0xbfaba526c1997510b3d75a958,22,58),(0x6c4f8a4b60afd8ce832eb0cd4,22,62),(0x9f48c95976ae5b75429a39d5e,23,59),(0xab789217c71a790398ea48468,23,62),(0xae49c9e96ae3897e118d6aaea,24,44),(0x7d853d4013a44b83e609450e6,24,54),(0x6b52ce99da9980f2afe9069bc,24,59),(0x5582c605295ea6126687437ac,25,52),(0xa957cdba1a42231fc0091b188,25,57),(0x7b8212e5a98a6c006b58bcc96,26,58),(0x685de406f4f5a4ca95d01e9ee,26,62),(0xa07ab330de46fde3e5834497a,27,52),(0x1da9ba37a0ebf3301b26eece6,27,59),(0x430ea952ca560288e83c1964a,27,61),(0xa1df7ec0436a835e08ae60254,29,29),(0x3d71bfa9c2932e2200c81cfca,29,44),(0xfca68a24df8ea854f02f6b9e4,29,52),(0x13928ffeb8089697ef2bc75824,29,60),(0xc021e011495f840bf5d161624,29,61),(0x7283e5e8eb8766da8ebf4e8d2,30,59),(0x1557054e6a03fef1090176525a,31,52),(0xe20b1de2ba54e9b193a8ec61a,31,59),(0x1262b30203e0b96649aa912ba8,32,36),(0xde137ac30d9585df976d38e7c,32,48),(0xc42e58816c813a42ab19e8106,33,49),(0x137cdf8a0dc7925e0672dd3564,33,59),(0x6c80fc48a20e42316d2286122,34,38),(0x7bc9e92fa463604e82a78f666,34,39),(0x684c69a5202b12e3c3a80f3c,35,41),(0x6b5720b85d1220e5613bca64,36,39),(0x6a3efb4d1fa03fef1724e4de,38,47),(0x16f3174aba41b5da0d9e5ff2,38,59),(0x144e129a55c4ba2e2309264f,39,42),(0x21e3d414cdadc626e7c04da5c,39,44),(0x104c8e0ff2c073118d57a3fa6,39,47),(0x3ba08d5c2fbb4761afb479ef0,39,55),(0x1e58533420f96c66159d8fa,39,57),(0x267153771fcdf64b89b7b47c0,39,59),(0x4b905eadd50c15eb0f8c9515,39,61),(0x14ab1579b5b676947edef916a,40,59),(0x3521d9763e28e4c26f9020f5b,40,62),(0x68fb01df7a38cb043f00bb05,41,52),(0xd587a11e1992890e390495f7,41,59),(0x47769f38506d44a381381ee1,42,51),(0x338d732a163a18d3f8e43ef5,42,58),(0xc90110c660249239c1d48c52,42,59),(0x2775d312bde6bdd36a74a4124,42,61),(0x4d43df4be3570e22f878fa655,42,62),(0x4a687d9568f92296285cceef4,43,61),(0x523b16331b5ba3ffd0d4c51e8,44,47),(0xb8c507428d123a9abc1162dbd,44,53),(0x27532bd0bf77273baf89039dbb,47,49),(0x7c1b0e0b9c9d312da45d12b42,48,61),(0x11a8df9faa38a5a00d08a70928,49,49),(0x17741d010cd5f582ba2b6aef48,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 123
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t14027 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14027

namespace W113Vega13.C00.N14028
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14028
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14028.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x813648272b04d937b9e14e4,0x1001020111001,[.raw 2 0x1f7f57d 10 0x1380203040137020b04]⟩,⟨2,0x81e1d36d537a92f6c482648,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0xcba73e3257cb969baf8c7ce,0x110101020011,[.raw 2 0x35ddff5 27 0x53c053a05390531052d1e240a230221081d1913013c0203020206]⟩,⟨2,0x2bfa3d68917323c036c5a5e,0x110101021001,[.raw 2 0x35ddf7d 12 0x131020004013c0202020106]⟩,⟨2,0x2b25c72cba423de9addc29c,0x1001020110001,[.raw 2 0x1f7f5fd 29 0x13802053c0a370a3514310530052d052c0127081f021e021a1e012d19]⟩,⟨2,0xf7a68e5a9813e31b84c4ac,0x1001020111000,[.raw 2 0x1f7f57f 30 0x13c0203041937193519302d2d192c022a022928240a21141f081b01a517]⟩,⟨2,0x6e9a811ec0f6b59aa15207e,0x110121000111,[.raw 2 0x35ddfd5 30 0x1937193519302d2d192c022a022928240a21141f081b01a517013c020304]⟩,⟨2,0x1c679d325a79a69a0c284,0x110101020101,[.raw 2 0x35ddfdd 27 0xf3b1438053605340a30052d0f2c0621041d1913013c0203020106]⟩,⟨2,0x1ae947d575d95f1b3dec77fa,0x1001020110000,[.raw 2 0x1f7f5ff 22 0x13c02012a01290128012701261421461f141a01af11]⟩,⟨2,0x9d32e32cf048c51bf88f776,0x120101011001,[.raw 2 0x37ddd7d 10 0x1310200040132020104]⟩,⟨2,0x5826e43e8687b7fe131f602,0x101101210001,[.raw 2 0x375ddfd 18 0x133012f012c06013c013b0130022302010a]⟩,⟨2,0x279de9e6fc7ef6b783bbba,0x1020010101110,[.raw 2 0x1ff7757 45 0x13c013b0130022302010a01e63b01c33801a03603cc34463001c32f01e62c0a28722102c61d161b4e1808cc19]⟩,⟨2,0x1811a319d3668a00ee79eb6,0x1020010100111,[.raw 2 0x1ff77d5 18 0x13c013b01390130012d02220c0131020904]⟩,⟨2,0x35e143af4a32b2c7ad33f3c,0x121101010001,[.raw 2 0x375ddfd 45 0x1e63b01c33801a03603cc34463001c32f01e62c0a28722102c61d161b4e1808cc19013c013b0130022302010a]⟩,⟨2,0x21c71085c2b4854bfbe7168,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x360514c0e38ca7c3f1e772e,0x1020010101100,[.raw 2 0x1ff775f 28 0x13c013b0130022308012a01290128012701261421461d141a01af11]⟩,⟨2,0xd1bfda05fbf5c3963292794,0x1021010100111,[.raw 2 0x1f777d5 31 0x193c193a01af3664304b2d0b2a042932220a1d321a14196416048d19013102]⟩,⟨2,0x9fc34f395abd6e9c9a16162,0x10210001111,[.raw 2 0x3df7f55 25 0x1300201963c4b3b4b2c022803271e1d32130a121411029313]⟩,⟨2,0x184576a6e34aedd615f8fac,0x1010010201100,[.raw 2 0x1df7f5f 18 0x13c013b01300223080133012f012c020108]⟩,⟨2,0x7bb2163cadc3d8eca43939e,0x1010010201110,[.raw 2 0x1df7f57 18 0x13c013b0130022302010a0133012f012c06]⟩,⟨2,0xd24a2c1ec071dbe206a862,0x120101011000,[.raw 2 0x37ddd7f 31 0x13102193c193a01af3664304b2d0b2a042932220a1d321a14196416048d19]⟩,⟨2,0x11a4e8a82b22fa7c263cd7a,0x110110200100,[.raw 2 0x35d7fdf 23 0x13c013b013701340130012c0422020b02110139020304]⟩,⟨2,0x157e75888c674043df83818,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14028.length) := [(0x16491d749f1c40aeedd907e,1,42),(0x9ef7d1d149447e668a34f8,3,41),(0x8319f62aa7133f8ea67fa70,14,14),(0xf42663cfbbc53ac21f52620,14,19),(0xe5ce075cf755c27cfe351ee,14,51),(0x196ba2680ee379d759bba4d2,14,57),(0x17c08ac251c79d14929f484,14,58),(0x1002ce6be5596bbf5e266974,16,59),(0x822c0aea5c79923d62caa34,17,17),(0x6b14deb488ab270115f64a8,17,18),(0x2085c9cf433fc7be5b6e3022,17,44),(0x59ea9548112fa315fe572668,17,60),(0x431950a905182ec21dd2934,18,53),(0x34972b7edfd6df8a5a460fa,18,59),(0x303239450cc54b872574a7c,19,26),(0x8aa4e66e33a1fe95d9ff7ae,19,59),(0x1e38ff1a100b0045156f4a6,22,39),(0xda464511e67b050f74ed258,22,57),(0x12ab45d97d17d1f7391d7120,22,58),(0x3deaa12ae7f8cc82bce838ee,22,60),(0x222a68467ac4af5cdcdd9906,23,60),(0x1276e9880c4cfc50c43f5948,24,35),(0x3f5d463f168ce096470964a,24,60),(0xefa2e572da3c654f1671e68,25,47),(0xd54c7dce5e9eba1ff17594,25,48),(0x7dafe6b63e9b96b234a6fa,25,52),(0x19825c6f54062fc881650a,26,39),(0x679d605495424ccb55dbe08,26,57),(0x1cc4fe8ff3d005e134a2c6ba,26,58),(0x3cb48beb8ccb2afc1afcefc,26,59),(0x5f85b55e733b5cc8e19e2ba,26,60),(0xe59d768440a6cc9792925fc,27,52),(0x222482bcfe00430d0c58cba,27,60),(0x55e376dca4addeb4651fc2,28,59),(0x1736e4e9e86c81c3f24a6196,29,49),(0x19a08aadb837bac27ea70fc,29,52),(0x10dafcbe9aac5d7a23d8f304,29,57),(0x6c5bc62f0ccc623d0afbad2,30,59),(0x1b7ec30cfbd77649d9b450d8,31,52),(0x68d3183cca462a760c290ce,31,58),(0x27d08dd0e03d91e8060d39d8,31,59),(0xfb2a348dfb087e0cf93b5c2,31,60),(0xd2bc465920457250944e34a,32,47),(0xd913f5f28fa301b13b5b30a,33,59),(0x38f6be2eade2f7eaf0b75cc,34,38),(0x2c75712b40c4a0ef6d713a4,34,39),(0x98bb9bc9e6005f487ceb9a,35,38),(0x2004c3bc7f997ccbcc15bb2,35,41),(0x9e814cada19917a9c9508e,35,42),(0xf835e7d70a969627b65bf92,35,53),(0x354b67afb61b8f807321f1,38,44),(0x1fc152da76a8785dc6ae7d0,38,47),(0x11c1ae8382d057f459cf9d3,38,59),(0x34fd15089361214880d44b,39,39),(0x1950b8ac5dcb24f35e64ca,39,42),(0x688e3370cc439491358cf77,39,44),(0xb3d8ccf418130189ee6917f,39,48),(0x2844c74e2616e876ecb663d,39,57),(0x3c4e0bca0637caa4d77d8a4,39,59),(0x89fb6cf6a7a69f9975608c,40,52),(0x699705369d4aaacc6c1330,40,59),(0x1ddce287be1cd99e1fd474d,42,45),(0xa2e9637df3678924f30d15,42,51),(0x397daf452f1db5550ca0c3,42,55),(0x1257ea200d946550be3be31,42,57),(0x172221b7f1e7f14118ebfe6,42,60),(0x1edee1a4b5c0db5272228d6,47,54),(0xc2e2117d1dfda110b979887,52,52),(0xdc8d5c361b353b0fddf8875,58,58)]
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
theorem conclusion : AffineWireTree.Solves t14028 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14028

namespace W113Vega13.C00.N14033
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14033
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14033.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x345b19b62b9683d67ec4529fe,0x120101000011,[.raw 2 0x37ddff5 33 0x13f02193b19374b36783201c3311930012808260a206c1a32160a0f140d02f21b]⟩,⟨2,0x10eeb9046f763192c5c48f41c,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d02013d020304]⟩,⟨2,0x12dfd95df733febde1d5bfe14,0x112011000011,[.raw 2 0x35f5ff5 8 0x13302013d020304]⟩,⟨2,0x2c3df5075ed957e1f9835b68,0x110101020110,[.raw 2 0x35ddfd7 14 0x13d0131012d0201080138020304]⟩,⟨2,0x2a826d2240bbc2da933d81a,0x1101110200,[.raw 2 0x3f5d5ff 12 0x13e013d0137022308013a02]⟩,⟨2,0xb6b2de1962b38d35194c88a0,0x120101010001,[.raw 2 0x37dddfd 27 0x23f013e0238013601310130012e012d012c031301320203020106]⟩,⟨2,0x10639ad67bf18ba717ad81d54,0x110101021000,[.raw 2 0x35ddf7f 19 0x131023c3d053b053a372d02292a1a0219730f]⟩,⟨2,0x199fedd33853d27b4e8bd272a,0x1001020110001,[.raw 2 0x1f7f5fd 27 0x13802053b053a0f370a351431052c0127081f021e021a14012d17]⟩,⟨2,0x23e7561fedd205a7614cd6ce,0x1001010210001,[.raw 2 0x1f77dfd 27 0x13802143f053d0530052c0127142302210620041a14030a011e17]⟩,⟨2,0xa511ac1a5beb7a8b093274da,0x1001010110002,[.raw 2 0x1f775ff 10 0x13802013f0203020206]⟩,⟨2,0x3c2a93b5b72f0e0f1b60e0a4,0x1021011000011,[.raw 2 0x1f75ff5 32 0x12b02053e053a1e36143537311e30232c01270a23018c22082104200a035f1b]⟩,⟨2,0x2c9c1d720df443fafa60279e,0x120100111100,[.raw 2 0x37df55f 32 0x53e053a1e36143537311e30232c01270a23018c22082104200a035f1b012b02]⟩,⟨2,0x680b1e3053c4d9a9d67b0a0a,0x100101210100,[.raw 2 0x37ddddf 10 0x12c02012b0222020306]⟩,⟨2,0x1483124e3f4c7215a1c939294,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13d020304013302]⟩,⟨2,0x75d28c5b6dd470a5ea615e4,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13d020304012d02]⟩,⟨2,0x40d1e71dea073afb37f2fe1a,0x10211000011,[.raw 2 0x3df5ff5 16 0x13f01380137020308013d020b020306]⟩,⟨2,0x777f2659e71c3c385427d38,0x10211000110,[.raw 2 0x3df5fd7 8 0x13702012f020b04]⟩,⟨2,0x9e836087b60d68be23003c06,0x110101200100,[.raw 2 0x35ddfdf 16 0x13f0132012c020308013b020c020306]⟩,⟨2,0x2d58e1e69eb73bff0deaf01e,0x10112000110,[.raw 2 0x3dd7fd7 10 0x13702013e0223020c06]⟩,⟨2,0x92fe94484294059188d9d1fe,0x10110200110,[.raw 2 0x3dd7fd7 12 0x137022204013e0223020c06]⟩,⟨2,0x16b43b6da1d6849fc1a31bce,0x100101210001,[.raw 2 0x37dddfd 21 0x13f013e0138012c02240223020d01320203020106]⟩,⟨2,0x1bcb5a939c2856eb6462de56,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x2c33eace96c7495014552bdc,0x11010200011,[.raw 2 0x3d77ff5 16 0x13f013b0132020308012c020c020306]⟩,⟨2,0x6d433417b66237c553afd77c,0x20101110000,[.raw 2 0x3fdd5ff 38 0x13f013d013802370231012f0423020f0f3e0a3c0a3b233a0f360a350530052b0127021a2815]⟩,⟨2,0x1aea755369fd7670457f6a226,0x110201011000,[.raw 2 0x35fdd7f 15 0x131020f3f0a23021a0618020e050b]⟩,⟨2,0x15ff4e3684a739fbae29bd10,0x10110020110,[.raw 2 0x3dd7fd7 18 0x13d013b013a013701310a013e0223020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14033.length) := [(0xfde426ff706b850d574d9404,13,18),(0x12a8a2b27c2a6de6a71c7e94,13,25),(0x155f6cef73b0f87f957377cc4,14,14),(0xb92914b834850c065cbdd8c8,14,19),(0xd74874d355f4dd1db529a6cc,14,58),(0xe2f3cd0fd7c88e0f936d84b0,16,17),(0xb4189fe292b15e7d85d23e90,16,22),(0xaa192502989e5f91e5b752fc,16,26),(0x982f57dfc22510dae7a0a974,16,32),(0xac00b179c84a05aa8db8550,16,39),(0x1bb339986ec000bfa14ae3f8c,17,17),(0x894f636f83e6a3cbeed0a81c,17,19),(0x2b6737cde7c63f82bdd136fdc,17,44),(0x19cbe8fb65c62a373f82d2410,18,53),(0x118d17834139d92f477b612b8,19,25),(0x147a65f600788b973394eca4,20,39),(0x11538c89e816972e2d7d73cc,22,39),(0x370f199dd802d8b15cdea1f2,22,52),(0x2cfcafd8241a81cb376bd1b98,22,53),(0xac330a8f04bccf9e7ee2d142,22,58),(0x2ad48b98e7addc691228ff58a,23,50),(0x7986a0afb68f9be65ab2da9a,23,54),(0x34049ab07d90306d1a0fd61d4,24,24),(0x8003f70d39f719673f378060,24,32),(0xc70fc68ea8df35bc49f6340,24,40),(0x6c904eff246f6998a69a9318,24,50),(0x5504da44817785b5267b034,25,25),(0x2e3ac3a97c3919b8c87e3c60,25,29),(0x62df89c1bcd896f608b26e0,25,41),(0x10157d9adbce4dedc8972f822,25,54),(0xd3d37d9a45d1dfc62faf3d48,25,59),(0xc6bd76a48181f456eb7ca2e8,26,35),(0x2b5a6114601254971b63a2f8a,26,56),(0x14a5bcdb81ecf9a0b1bd001ac,27,35),(0x14d0ba90481758df5811e75c8,27,63),(0xd48c21ab43aace44e033882,28,52),(0x4c11dfee4a0cd6589869a8a8,30,54),(0x3243a8ff499b933fc08eb11a,31,46),(0x272c7bf5728e3063751521ee2,31,54),(0x23738659f9866dfff5744c094,31,58),(0x2fb7b71e30d6717e099f076a,33,44),(0x3fb68534517edf8f256f81e6,33,46),(0x4c315a3573b21b338061169a,33,63),(0x7f51341628f3e6229f7c54f4,34,38),(0x110672c3a704e8363bb3db946,35,41),(0x6b0fa1471aa634ba0392534a,35,42),(0xe2729b12f51abdd5daeabbf,38,49),(0x5d0342dfcf3debf8f473263e,38,61),(0x16402ba60770bd5fac686b248,38,63),(0x12f93a16dcd9bae47fedd22,39,39),(0x59374d2f54a9df2cd01d7ffd,39,48),(0x212cb4288a01ac509e0c255a,39,49),(0x46813512150df77f467b69f4,39,50),(0x35b54e11c3d246ee43044846,39,54),(0x210923b805ecdbc21358d564,39,59),(0x8368f5fa9598ed03aa498071,40,49),(0x33f3c93b9721beaf01b965e1,40,53),(0x3e9df5dffd0d8f7631c4aa65,40,55),(0x380e12ada958eb1c4003002,40,59),(0x12d572fb09b92e354bbac0fd,41,49),(0x195e56a31f832f664f7cb2af,41,52),(0x8cc5626f048b4b1fec1644f9,42,49),(0xacf98d8d7e4a53dee142a79,42,50),(0x40b38b6620d68eb1b894038d,42,52),(0x70267e230b64a3ea170217f8,42,55),(0x265757f0453c3effc10f56d0,42,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 119
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t14033 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14033

namespace W113Vega13.C00.N14035
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14035
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14035.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2e4564f842b77d775481e,0x110101001112,[.raw 2 0x35ddf57 8 0x140020304013802]⟩,⟨2,0x2140a7a751ff380ab4190,0x1110010001211,[.raw 2 0x15f7f75 12 0x13a02013e013d0137022308]⟩,⟨2,0x1fc69e57b5a725a1e5f4a,0x1120010001111,[.raw 2 0x17f7f55 38 0x13a02053e5f3d553c019b3b01963901af375034019b3201ff3101a52f03273c23382002c51b]⟩,⟨2,0x280b0bfdf0e1ba49abf90,0x1001020110001,[.raw 2 0x1f7f5fd 27 0x13802053b053a0f370a351431052c0127081f021e021a14012d17]⟩,⟨2,0x378df66be6f19522c60b2,0x110101020001,[.raw 2 0x35ddffd 12 0x1400138013106013f020104]⟩,⟨2,0xa61f5e112ae7bb3592b8,0x110101021110,[.raw 2 0x35ddf57 10 0x1310202020106013802]⟩,⟨2,0x55708107269ebdfd361da,0x120101010001,[.raw 2 0x37dddfd 14 0x140013801310601320203020106]⟩,⟨2,0xc8891d91ee574f2beb78,0x1101110200,[.raw 2 0x3f5d5ff 12 0x13e013d0137022308013a02]⟩,⟨2,0xd71416672e7f6b9ff166,0x110121001110,[.raw 2 0x35ddf57 27 0x53b053a0f370a351431052c0127081f021e021a14012d17013802]⟩,⟨2,0x2d6bd0f1dc7985aaac972,0x112011000011,[.raw 2 0x35f5ff5 8 0x13302013d020304]⟩,⟨2,0x2040d6899f7a35bfd992e,0x1001010111200,[.raw 2 0x1f7757f 6 0x13f02014002]⟩,⟨2,0xe6569784c9cb33a07bf4,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x153d4049ce90ed7eeb6c,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13d020304012d02]⟩,⟨2,0x5e5b378da3a6a8f36f54,0x110101000211,[.raw 2 0x35ddff5 6 0x14002013f02]⟩,⟨2,0x10892d64635b012a21dc,0x10110200110,[.raw 2 0x3dd7fd7 12 0x137022204013e0223020c06]⟩,⟨2,0x10dfa388c55c0eb49d93c,0x110110021100,[.raw 2 0x35d7f5f 12 0x13701350131022208013902]⟩,⟨2,0xaba1878fb8b93f220484,0x20110101110,[.raw 2 0x3fd7757 18 0x1370222020306013d013a0139013401310a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14035.length) := [(0x1e56acb42115b2c07b109a,11,57),(0x5a1561285ebe920335f6,13,57),(0x4efa7836ed2ec076a5e60,13,60),(0xaf0836146628b217e80,16,22),(0x13c8785a11d489931e1930,16,35),(0x2baafdfb04b27c1e98ad2,16,47),(0x6b190a2804fb7b0ac7d80,16,48),(0x2a49a2d2a6485e6829f42,16,52),(0x36eaa95ccdc1a208de39e,16,62),(0x2b820c017649197e7758,16,64),(0x5bbd66481f9ac2ae49262,18,58),(0x1ca386215aac43d1fa8c4,19,35),(0x9037de8498167529c513e,19,57),(0x1c3c8f3fc232c288d0b58,22,34),(0x116285b5d8cc00f7f9f14a,22,52),(0x33257b6ea9f566cd1a0c0,23,49),(0xa546fa14d4cf7daa6d94,25,25),(0x17df2f7f4f238c67b6920,25,56),(0x6acf5e4b54fed727255a4,26,61),(0x456c01c30579bb383dbc4,27,35),(0xd8dcc9e66d923d58bbf98,28,49),(0xb5003554dd9751680ea56,29,44),(0x147e107776d0b9109f378,29,49),(0x5c62079002b7533c93090,29,52),(0x575e07bcbaecd6f80f4ba,29,64),(0x30e6f52dd2ecd8d44aba8,30,52),(0x5f754e53365c360a03568,31,49),(0x217a4e3df69606bea8484,32,34),(0x73c00a716b7fed1a544f0,33,34),(0x657d8d1261267b583522c,33,44),(0x79f01adfa3e11c36dffa,35,39),(0x1dbfdfc777a61d8c8268c,35,42),(0x2449b2f77d40e0affe1bc,35,53),(0xe04df563e98bc760c4264,35,59),(0x757dfb8b644251d2c5fc2,36,43),(0x305b3b976825e4c2bfac0,36,50),(0x23938bbfb038c08bc8d96c,36,54),(0x2edfeb4ced7d9617c989ca,36,55),(0x1bc5cfe16c1fee64745f,39,39),(0x12aa33848e0035ffe208a,39,44),(0xa6d4a56fe3e752bb3d71,39,47),(0x1b804cc63f5b77213f88b,39,48),(0x1fcfa32f4acea1350281c,39,61),(0x7a6ad42914d256e79837,39,62),(0x17b68d470985306595639,39,64),(0x47d66d5f2bdf8a1da16b,40,49),(0x1814da0d3d1d8ccb099ea,42,49),(0x8cb3a7ddfe827c63cc7,42,59),(0xa680d73427995637df7c4,43,43),(0x531b549e831f17e71c7d4,43,52),(0x26520ab9608164349d330,44,49),(0x4caba138ca5f50ec0f5bc,44,54),(0x3c9d1f2214d8552c02eca,44,59),(0x157c9667b8c6c57b982bb4,45,60),(0x266fed69472e68d43765,48,49),(0x1b9d222483033caa6f2a9,48,61),(0x6658c851cebd15aa42da4,49,52),(0x1010d0256fbbab65559275,49,62),(0x40ee650231dd19b50b52b,49,64),(0x2ebbe20c457790fcb8fec,50,59),(0xfc88f05f6b1be8101dec,52,55),(0x74daf103c3a2c299701a,52,57),(0xd568544cbadd7e97b4662,52,59),(0x3b8358a6c2698af2b605a,54,59),(0x666ab686230b8967dfc6e,54,60),(0x4cea0a84ef9aec62e5aca,54,62),(0x5c665391d09d23db716ff,54,64),(0x51299a39d90d186043866,55,60),(0xae6e9f568a8fbf5b5f5f3,55,61),(0x3274109034321ddfb32d6,57,59),(0xa84ff3d6c027688fb6308,58,58),(0x2d67fb71f2752bc46ed732,58,64),(0xb8333dcd8127561dc4ad7,59,60),(0xb5c19ea0d9aff7405d539,59,61),(0x1a4aae2c65924622f3d109,61,62)]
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
theorem conclusion : AffineWireTree.Solves t14035 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14035

namespace W113Vega13.C00.N14036
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14036
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14036.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0xb4a48d24b344c858abac4,0x1210010001111,[.raw 2 0x1df7f55 10 0x13a020140013c012c06]⟩,⟨2,0x12378fa1cedd1be3a9899e,0x201101110000,[.raw 2 0x3f5d5ff 10 0x140013c012c06013a02]⟩,⟨2,0x1af8184e2bb231b734f8cc,0x1001020110001,[.raw 2 0x1f7f5fd 27 0x13802053b053a0f370a351431052c0127081f021e021a14012d17]⟩,⟨2,0x5553682658ee9cb55da18,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x3c2c34ff028847eba2eda,0x1001010121000,[.raw 2 0x1f7777f 26 0x14002553d053a05365a2d052c032914244421061d021901b915]⟩,⟨2,0x1650420884b6efade329fe,0x1001020111000,[.raw 2 0x1f7f57f 28 0x140021937193519302d2d192c022a022928240a21141f081b01a517]⟩,⟨2,0xa80eb880b9b8b2aa0839a,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x13b47ddc3fe29da2334ea,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13d020304013302]⟩,⟨2,0x15202b49d916bd2678f3dc,0x120101011000,[.raw 2 0x37ddd7f 29 0x131027d3b7d3a02ac36019630192d122a0729461a0182163215078415]⟩,⟨2,0x64d2b919270380553bd18,0x110101021000,[.raw 2 0x35ddf7f 19 0x131023c3d053b053a372d02292a1a0219730f]⟩,⟨2,0x4cde92526aad1f529f7e4,0x1121110000,[.raw 2 0x3f5d5ff 27 0x4640193d233c373b41371e341931052f412c012716177817013a02]⟩,⟨2,0x105eced1d8d53df7cb596,0x120101011001,[.raw 2 0x37ddd7d 12 0x131012f012d060132020104]⟩,⟨2,0x6f4f6fac73e3fc61a8e20,0x112011000011,[.raw 2 0x35f5ff5 8 0x13302013d020304]⟩,⟨2,0xfdf5c8bb901c2170f9a58,0x110101020011,[.raw 2 0x35ddff5 25 0x23b043a043901360531032d012c10240223041d0e15013f02]⟩,⟨2,0x45d44139d52e24743460a,0x110101020111,[.raw 2 0x35ddfd5 26 0x553d053a05365a2d052c032914244421061d021901b915014002]⟩,⟨2,0x1a696ed0b0772055641f4,0x1001200111001,[.raw 2 0x1f7f57d 8 0x12f020137020b04]⟩,⟨2,0x59a823dc7679c09f30cc8,0x110121000111,[.raw 2 0x35ddfd5 28 0x1937193519302d2d192c022a022928240a21141f081b01a517014002]⟩,⟨2,0x22badec88c8bd33f1bc04,0x110121001110,[.raw 2 0x35ddf57 27 0x53b053a0f370a351431052c0127081f021e021a14012d17013802]⟩,⟨2,0xc5a2a6e7df9b6ce8756ec,0x10210100110,[.raw 2 0x3df77d7 10 0x137022204013e020c04]⟩,⟨2,0x5d879637f35ac328a607a,0x101101210000,[.raw 2 0x375ddff 23 0x140013c012c06013a013901320130022402230203020f]⟩,⟨2,0x183c6d970eb2dfb36fba9e,0x1010010201111,[.raw 2 0x1df7f55 23 0x13a013901320130022402230203020f0140013c012c06]⟩,⟨2,0x7acd80254159951e1762,0x1001010120111,[.raw 2 0x1f777d5 19 0x3c3d053b053a372d02292a1a0219730f013102]⟩,⟨2,0x720e03ec7834d6d4343a,0x1001010121010,[.raw 2 0x1f77777 14 0x140020104013d0131012f022d08]⟩,⟨2,0x2dccf70f01cf1ce07798,0x10210001111,[.raw 2 0x3df7f55 12 0x130020140013c012c020c08]⟩,⟨2,0x1c90592d76ce03e779a48,0x100120111100,[.raw 2 0x37df55f 12 0x1400130012c020b08012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14036.length) := [(0x1d45a2b00d15a3cf728b70,13,57),(0x47072f2bfbadb9b5666f4,14,57),(0xeb8edf1a95b1bc5e5a4de,14,58),(0x58815f2cdb21e7408ab3a0,16,48),(0x18ca190593e59d71832bfe,16,57),(0x2f7ab8b4fdc628565bcd7c,17,44),(0x2b17a19d0e039eb7fe449c,17,61),(0xca95c931c643162c293ea,18,46),(0x19658537e9532a6d01f56c,18,58),(0x165d5a1deb0127a67330fc,18,61),(0x3bc0a611e958a5b1ede7e6,18,64),(0x205b750cd8667e73f4d9a8,21,60),(0x154aa757e240e48aa418c,22,49),(0x15d5cbec2b3a08417427ee,22,55),(0x5503c2ea051a4115254dbc,23,36),(0xf9454ef92b42a6db1017c,23,64),(0x51005bd69b74cddbc99950,24,35),(0x3206b6d73bb62236231746,24,64),(0x44cd9ecb3e89a4f7a4d4,25,52),(0x7877fb5a48c21c404cc54,25,56),(0x33a35bf5d95b3175e99b44,25,61),(0xabe157863d871e3883c26,27,49),(0x3a04d7e078f19534ed9916,28,49),(0x62c7ebed571df5daced94,28,64),(0x570fa9dd22c44fe035fe1c,29,35),(0x242b77e334094c95217c98,29,57),(0xbb89a4b5bebf6de56f394,29,60),(0x145a6a26b9f7dfc08b7da0,31,36),(0x1f53b5e11a6c78ae1412b8,31,46),(0x1ee3bc73a5c6f639dd1f84,31,60),(0x3f08c60cdfce5fdb587e48,32,34),(0x1028ac17299a8cb629504c,32,60),(0x2db092f121dc5cc761deae,32,61),(0x34e37b072c184c5ad4cc88,32,64),(0x438c1e55ea27dd3e921dfc,33,36),(0x2bdb1289d0dd535f07743a,33,49),(0xc4b54955480fdafd2fb86,33,60),(0x9abc978bfac9e363b97e0a,35,59),(0x3310a67a3afbbc09f887,39,39),(0xfa7ee98aef6791071606b,39,44),(0x684120d2f8952f26e8609,39,50),(0x1a10693b4241c7109d57e,39,52),(0x3a57f8f92f2cc25ca8cee,39,58),(0x3d25066faf5b646c34b8,39,60),(0xf2ab339d2346dda6f5c,39,61),(0x4015219b864b9e0bf2f7,42,43),(0xe83e1bcf9602175673ec,42,55),(0xfd5951d7fb55cc349c7f,42,58),(0x26a16492a3797d1b5937f,42,60),(0x514fc1d720f9807df7bf0f,43,43),(0x27fa7d5635d55c0510cd8d,44,62),(0x4956af0f4b4cb144f992eb,46,58),(0x1168aebd153e0f0d80d8f6,46,62),(0x17b939289fa4e3b405eb55,47,64),(0xa02d535400b58b955faa5e,48,50),(0x3657d92b27fde02e5dde8e,50,59),(0x199a59a67bfeb2e3ca6c6d,50,62),(0x226de6c011e8c5f245a79c,51,52),(0x4d181579c873ce6268b3,52,52),(0x605c060ff02acffcea32c9,52,62),(0xeced54147dd57750df567,53,57),(0x1ed077864f5a66e89854e6,54,62),(0x3564bf2595f54371c4d114,55,60),(0x4aad90c32d56efe9e73151,57,58),(0x19905e226cfca3d0cfd494,57,61),(0x98848ab72e21040228f8ca,58,58),(0x89e7418eff9681e293ca97,61,62)]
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
theorem conclusion : AffineWireTree.Solves t14036 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14036

namespace W113Vega13.C00.N14037
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14037
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14037.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1a74a,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13d020304012d02]⟩,⟨2,18510,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13d020304013302]⟩,⟨2,0x19db8,0x1120010001111,[.raw 2 0x17f7f55 33 0x13a023c3d323c5f3b5a396e37053637345532019b31692f02272823222001c81b]⟩,⟨2,24974,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,51905,0x1001020110001,[.raw 2 0x1f7f5fd 27 0x13802053b053a0f370a351431052c0127081f021e021a14012d17]⟩,⟨2,0x18a26,0x1001010120001,[.raw 2 0x1f777fd 10 0x1380201310202020106]⟩,⟨2,26841,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,90273,0x120101011001,[.raw 2 0x37ddd7d 25 0x1310200040a3e053d0f3b053a0f360530052b0127020e2313]⟩,⟨2,45120,0x1001010120011,[.raw 2 0x1f777f5 10 0x13b020c040131020204]⟩,⟨2,0x19fc2,0x112011000011,[.raw 2 0x35f5ff5 8 0x13302013d020304]⟩,⟨2,92739,0x110101021110,[.raw 2 0x35ddf57 10 0x1310202020106013802]⟩,⟨2,88916,0x110121001110,[.raw 2 0x35ddf57 27 0x53b053a0f370a351431052c0127081f021e021a14012d17013802]⟩,⟨2,71099,0x101101210001,[.raw 2 0x375ddfd 29 0x1e3c503b3734372f01872c012a0a1d0a1c0a1b2a1201f015013e020304]⟩,⟨2,27424,0x121101010001,[.raw 2 0x375ddfd 34 0x1e63d053805360284340f31142f052e052c082814245a21601d03e519013e020304]⟩,⟨2,40588,0x1010010201110,[.raw 2 0x1df7f57 29 0x13e0203041e3c503b3734372f01872c012a0a1d0a1c0a1b2a1201f015]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14037.length) := [(6528,0,0),(13295,0,1),(13572,0,2),(13428,0,3),(13030,0,4),(13541,0,5),(13451,0,6),(13220,0,7),(13626,0,8),(13532,0,9),(13252,0,10),(13463,0,11),(13404,0,12),(6801,1,1),(13677,1,2),(13403,1,3),(13271,1,4),(13438,1,5),(13316,1,6),(12979,1,7),(13451,1,8),(13367,1,9),(13251,1,10),(13708,1,11),(13413,1,12),(0x358ba,1,44),(0xb51d9,1,52),(0x194d30,1,55),(0x42d45,1,57),(0x44343,1,61),(0x70a19,1,62),(6739,2,2),(13210,2,3),(13692,2,4),(13281,2,5),(13231,2,6),(12992,2,7),(13134,2,8),(13182,2,9),(13328,2,10),(13561,2,11),(13368,2,12),(6510,3,3),(13724,3,4),(13355,3,5),(13403,3,6),(13096,3,7),(13268,3,8),(13356,3,9),(13274,3,10),(13209,3,11),(13326,3,12),(56261,3,39),(0x3757da,3,49),(0x857ad6,3,61),(0x3ab1f1,3,62),(6361,4,4),(13529,4,5),(13433,4,6),(13402,4,7),(13726,4,8),(13478,4,9),(13286,4,10),(13601,4,11),(13410,4,12),(6622,5,5),(13246,5,6),(13337,5,7),(13207,5,8),(13185,5,9),(13403,5,10),(13350,5,11),(13321,5,12),(6633,6,6),(13505,6,7),(13181,6,8),(13287,6,9),(13399,6,10),(13252,6,11),(13323,6,12),(6801,7,7),(13376,7,8),(13520,7,9),(13326,7,10),(12905,7,11),(13274,7,12),(6534,8,8),(13142,8,9),(13400,8,10),(13225,8,11),(13294,8,12),(6587,9,9),(13468,9,10),(13263,9,11),(13280,9,12),(6635,10,10),(13309,10,11),(13378,10,12),(6817,11,11),(13387,11,12),(0x411748,11,35),(0x7b881,11,48),(0xcf895,11,57),(6661,12,12),(27754,14,60),(0x30755,17,60),(0x3a19e,18,49),(90086,22,49),(789,26,49),(0x427d0,28,49),(96177,30,49),(0x731fe,31,49),(0x4724d,33,49),(4065,33,62),(18101,34,39),(0x172663,34,49),(0x1da656,34,55),(76308,35,39),(0x1456a5,35,59),(13649,36,39),(0x85129,36,44),(0x549d7,36,53),(0x4ef00,36,55),(0x312db,36,61),(9618,39,47),(21651,39,48),(32775,39,60),(6926,39,62),(0x2ade0,43,57),(0x23ddd,44,44),(0x59178,44,49),(0x803ba,44,60),(0xa5f6d,44,61),(0x27a65,44,62),(0x18bd86,45,60),(0xa17b2,46,57),(0x1a662,47,49),(0x7fe8e,47,53),(0x196d19,47,59),(0x4134e,48,52),(0x1b0f8,48,58),(0xee86d,49,60),(0x4bca2,51,57),(0x4ac84,52,59),(0x32b07,53,57),(0x3a724,53,60),(71286,55,58),(0x403b2,55,59),(0x5daaf,55,60),(0x73e49,55,61),(0xa55d5,55,62),(0x6ae5b,57,58),(0x69e8e,57,59),(0x85081,57,60),(0x60def,58,58),(0x35919,58,60),(0x19023,58,62),(18989,59,59),(0x1c1bd,59,61),(0x5670d,60,62),(89062,61,61),(82121,61,62),(0x47392,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(42989,![1,0,0,-1,0,-1,4,1,1,-4,-2,0,4]),(1465,![7,36,33,3,7,4,-8,-40,-1,-9,-3,38,5]),(422,![27,11,-18,-16,40,-14,-11,-2,-27,-17,7,-11,-5]),(2640,![16,4,4,40,-18,-14,-17,29,-12,-23,11,13,0])]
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
theorem conclusion : AffineWireTree.Solves t14037 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14037

namespace W113Vega13.C00.N14039
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14039
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14039.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1aa01,0x1001010111002,[.raw 2 0x1f7757f 8 0x138020304013e02]⟩,⟨2,0x2a706,0x110101001112,[.raw 2 0x35ddf57 8 0x13e020304013802]⟩,⟨2,0x1a7c1,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,5989,0x1001020110001,[.raw 2 0x1f7f5fd 29 0x13802053d053b0f370a350f31052c01270221061f021a02100a012819]⟩,⟨2,0x4bbb2,0x120101010001,[.raw 2 0x37dddfd 14 0x13e013801310601320203020106]⟩,⟨2,33508,0x110121001110,[.raw 2 0x35ddf57 29 0x53d053b0f370a350f31052c01270221061f021a02100a012819013802]⟩,⟨2,9713,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x29fb3,0x1120010001111,[.raw 2 0x17f7f55 31 0x13a020a3c193b0f39283719361434053228312d2f0f2c012714230220371b]⟩,⟨2,66303,0x1020100111100,[.raw 2 0x1fdf55f 10 0x1360224020306013302]⟩,⟨2,10968,0x110110021100,[.raw 2 0x35d7f5f 12 0x13701350131022208013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14039.length) := [(1243,0,0),(2632,0,1),(3604,0,2),(2015,0,3),(3578,0,4),(3558,0,5),(3617,0,6),(1765,0,7),(3657,0,8),(3124,0,9),(2718,0,10),(3628,0,11),(1330,0,12),(1784,1,1),(2830,1,2),(2604,1,3),(2706,1,4),(2458,1,5),(3875,1,6),(2919,1,7),(3663,1,8),(2720,1,9),(3584,1,10),(2560,1,11),(1994,1,12),(0x1c4065,1,44),(0x10e832,1,52),(1433,2,2),(5810,2,3),(1290,2,4),(2052,2,5),(947,2,6),(6389,2,7),(1911,2,8),(1302,2,9),(4060,2,10),(1482,2,11),(5524,2,12),(1421,3,3),(2957,3,4),(3232,3,5),(3136,3,6),(2243,3,7),(4444,3,8),(558,3,9),(2850,3,10),(4098,3,11),(2616,3,12),(0xb1f9b,3,16),(0x4e5652,3,34),(0x1c4680,3,44),(0xb2184,3,49),(0xeb0d0,3,52),(1624,4,4),(3595,4,5),(2434,4,6),(3131,4,7),(1604,4,8),(5555,4,9),(2750,4,10),(2806,4,11),(3032,4,12),(1918,5,5),(2140,5,6),(3116,5,7),(1856,5,8),(4674,5,9),(2183,5,10),(3051,5,11),(3763,5,12),(1517,6,6),(3481,6,7),(2471,6,8),(4995,6,9),(3934,6,10),(2112,6,11),(2582,6,12),(761,7,7),(5018,7,8),(465,7,9),(2901,7,10),(4219,7,11),(1837,7,12),(1004,8,8),(2937,8,9),(3998,8,10),(1958,8,11),(4769,8,12),(2318,9,9),(1059,9,10),(3909,9,11),(2484,9,12),(1627,10,10),(3028,10,11),(2998,10,12),(1226,11,11),(3968,11,12),(0x1f9955,11,57),(0x31e5b8,11,62),(487,12,12),(0x78cdd,14,36),(0x196a5,16,47),(2779,17,39),(46245,24,34),(14083,24,39),(0x3ee70,24,44),(0x43b2e,24,49),(0x1a959,25,34),(0x470b9,25,60),(59679,26,36),(37218,31,49),(0x790ee,34,44),(0x60b9e,34,53),(0x382bd,34,57),(0x1a8c26,35,36),(0x15ded2,35,60),(65668,36,50),(0x16ecec,36,54),(0x192972,36,55),(0x8206d,36,57),(0x23833f,36,59),(2155,39,39),(29146,39,44),(30840,39,47),(53303,39,48),(1580,39,52),(49583,39,62),(0x571d1,44,48),(0x385ae2,44,49),(0x2b005,44,53),(0xc3f19,44,54),(0x8f0ba,44,59),(0x9bba8,44,60),(0x45e6e,45,60),(0x56753,46,61),(0x2bc651,47,49),(0x1f8aa,47,50),(70825,47,52),(0x87dd7,48,49),(0x58f62,49,52),(0x5e6f4,49,53),(0xa359e,49,55),(0x572ed,49,59),(0x104e0e,49,60),(0x2305e6,49,61),(0x1c3d7,50,55),(0x1574c1,50,61),(0x3abef,52,55),(45331,52,57),(0xdb8d4,52,59),(0x1acec,52,60),(0xbfd82,53,60),(0x547db,54,60),(0x12bebe,55,60),(0x19c52,55,62),(0x2efee,56,57),(50086,56,59),(0xa8df1,57,59),(0x525cc,59,60),(0x8a246,59,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(304,![2,-6,-40,2,9,9,15,31,-13,-31,-2,-32,19]),(448,![1,13,-38,-32,16,2,33,-22,-1,40,-7,-4,-14]),(293,![40,1,-14,13,21,-4,-9,-14,-19,-18,-2,21,-17]),(516,![18,16,-3,-9,5,0,15,-15,-16,-17,-4,18,40]),(240,![21,27,-26,-27,27,1,14,2,-7,-23,-2,-40,-31]),(62,![9,-25,-13,-12,37,40,-22,-19,-18,33,-32,9,-2]),(24513,![3,0,-4,3,-1,-1,-4,4,-3,2,1,-3,3]),(378,![28,4,-38,32,-12,-12,-37,40,-33,22,13,-27,28]),(1210,![27,16,-14,-4,25,-16,25,6,-7,-29,-30,-9,40]),(436,![13,7,-33,-11,5,-1,28,-28,-10,40,-3,26,-10]),(0x63e91,![0,1,1,1,0,-4,1,-2,3,-2,2,2,-1]),(998,![4,-9,13,-25,40,22,-10,-29,16,-19,-18,3,-26])]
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
theorem conclusion : AffineWireTree.Solves t14039 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14039

namespace W113Vega13.C00.N14040
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14040
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14040.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x221c3f3ff986c2b2b07af3b2,0x1210010001111,[.raw 2 0x1df7f55 10 0x13a02013e013c012c06]⟩,⟨2,0x1eaac336968d639dbffde82a,0x1001020111000,[.raw 2 0x1f7f57f 28 0x13e021937193519302d2d192c022a022928240a21141f081b01a517]⟩,⟨2,0x22756fe1502306a6ffc7abd4,0x1001120111000,[.raw 2 0x1f5f57f 19 0xf3e053c0a24021d041802170210140f012d02]⟩,⟨2,0x181e5bdb7c7e65b237d29506,0x1001020110001,[.raw 2 0x1f7f5fd 29 0x13802053d053b0f370a350f31052c01270221061f021a02100a012819]⟩,⟨2,0x15effd048ef0f412ab79eb50,0x201101110000,[.raw 2 0x3f5d5ff 10 0x13e013c012c06013a02]⟩,⟨2,0x1f4bc1b910b435486eb3f80,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x14e7d789307b2f99eda27d30,0x110101021000,[.raw 2 0x35ddf7f 34 0x131020f3b413a018738643737365f2c022a221d01821a041818130e10120e02d91b]⟩,⟨2,0x132568f40c4ae3a155bf75f6,0x120101011000,[.raw 2 0x37ddd7f 29 0x131027d3b7d3a02ac36019630192d122a0729461a0182163215078415]⟩,⟨2,0x17f5a44028a418e1fbd0ef40,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x9b48b6f590aad1cf7ed0dde,0x1121110000,[.raw 2 0x3f5d5ff 25 0x463e0a3c1e3b41371e341e2f412c01270a1d0c175f15013a02]⟩,⟨2,0x348b45b8ec238c3805c37f7a,0x110101020011,[.raw 2 0x35ddff5 27 0x23b043a053901360631042d012c10240222041d0f15013e020204]⟩,⟨2,0x154c08337139686199c3fe0a,0x110121000111,[.raw 2 0x35ddfd5 28 0x1937193519302d2d192c022a022928240a21141f081b01a517013e02]⟩,⟨2,0x2e8db04d1342d5fec9f4810,0x1001010120011,[.raw 2 0x1f777f5 10 0x13b020c040131020204]⟩,⟨2,0x378dfb2ac94b59e127f8c174,0x1010010201111,[.raw 2 0x1df7f55 23 0x13a013901320130022402230203020f013e013c012c06]⟩,⟨2,0x59502e4df6b0e04e35db8c4,0x101101210000,[.raw 2 0x375ddff 23 0x13e013c012c06013a013901320130022402230203020f]⟩,⟨2,0x73948f7c73363d2e422a9c,0x1001010120111,[.raw 2 0x1f777d5 34 0xf3b413a018738643737365f2c022a221d01821a041818130e10120e02d91b013102]⟩,⟨2,0x6cc52e6010fb928af8050e,0x100120111100,[.raw 2 0x37df55f 12 0x13e0130012c020b08012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14040.length) := [(0x227b496bd040e2bdd39e3bc74,3,50),(0x5daa8d57c6537ed719c85d90,3,54),(0x1e9537d4abc0f88a506d3ff8,12,17),(0xb9eca90a7402d7269ec9e90,14,14),(0x16b451a82c6169290b8aa52,14,39),(0x30e520af23134ab1e484ea7a,16,47),(0xcdf18e5f868fbd99ab152b58,16,48),(0x3f99ebeb7b233d7546e5de84,16,57),(0x500fe4fab7120d976e75d87c,16,61),(0xb08fc089de2f1c397548ca0c,17,44),(0xd9df9ac4157837c8eef1802,17,46),(0xc4636bde69409856b56b034e,17,62),(0x195778cc300dae367493c05a,18,58),(0x6a8103c82ec9226e43425d5a,18,62),(0x3420342fba56dcc9c78aa7dc,19,58),(0x5eeb1ed0f5e177f1c5d65ac,22,34),(0x225a9b1c7d7676bc47d1ec6c,22,36),(0x33c38c1edfa8dfa47dbbf2c0,23,36),(0xabe8feafb039bc418f68438,23,62),(0x2f3fd32e108de3525b46b226,24,44),(0x161d01665b5982e567882a6a,24,49),(0x62fba00232a0f6fdcd79d8b2,24,62),(0xe3314290be75eed4e83852fc,25,36),(0x3054de17290fc842d0d1c340,25,43),(0x13b88b759db4b0817d3bab68,25,57),(0x648b8e5611aef262259d9946,28,49),(0x5606b4dbdca4f6c434e3518,29,49),(0x96d47eb789171d5654cf775e,29,57),(0x1e1144957611fe91a4ac8fc6,29,60),(0xc3028a6423290dcf030c270,29,61),(0x1312868af55cb95bbfd33f8,31,62),(0xb7ece416277afca15b927be8,32,34),(0x7c22acb6f0af20083e3f3a5a,32,49),(0x69bc670de949a5e6c7b6ffd6,32,60),(0xaef93c1993f95305ed659b3c,33,36),(0xc19da5835128cd5cb72f7eb4,35,48),(0x1c75c0d75b6d513c27c15f50,35,54),(0x1c38ea2f02c07a874c7111a1c,35,59),(0x1e92459e5fbaabefec616962,36,61),(0x21af8b61ddbd7cbdff74b,39,39),(0x23c393ab6bbbdcdd47be50f6,39,44),(0x793dd938e87f0c644819d54,39,50),(0x6ed2f1f511458dd2f69febc,39,54),(0xb156b81a6b053060a21f797,39,55),(0x117f115eabea144a7d410e6b,39,58),(0xb04f8a16bd7e254c9302031,39,60),(0x68c78d174ffdb5f618728ad,41,47),(0x3fa5f7fd18e211593911bff,42,60),(0x40bcf9b092393ab9d92845bf,43,43),(0xdc5f2188e1540979af944e29,43,61),(0x487b2f590afe467516bf7657,44,47),(0x22cbf226b10da51e580a973b,44,54),(0xf26caedcc689977c1980774,46,47),(0x15dcb644fac69f2bef479c99,46,48),(0x17e3b8a261cc7c3db5ade361,46,53),(0x81e7eb01468c59fe6aaa383b,46,58),(0xb94d8195ac9ea9dc62c9ddec,47,55),(0x2f5a5b2ba8c029ce40a627e4,47,62),(0x1896d537a197b88b0cc77e961,48,49),(0x12a2c9fa4e11aff3830818f49,48,50),(0x93a1e315c6e9b18a2d680810,48,56),(0x8ef6288d72847e23f7e2862,50,61),(0x194efa6d9e310f2962fa3c43,52,52),(0x606ee083d54d1f223b557922,52,59),(0x6015d80d24f937a59ead4ae0,52,60),(0x57e5ce2384984171bde27068,54,57),(0x95a9a831ca4cb24305fe27fe,54,59),(0x1dcb409b0434f14a31408ee9,54,61),(0x10666aa2b9801a190d6c144,55,57),(0x73b8a57c62d4ba91426ffadb,55,60),(0x5991b840c471990dde8eab85,55,61),(0x103e5159e824c8fd3efcdef,57,57),(0xe4f9b7b3333490e625c09470,57,58),(0x115b227e323a7b0473a1e43aa,58,58),(0x8012ee2cc442ffe015960474,58,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 119
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t14040 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14040

namespace W113Vega13.C00.N14042
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14042.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2997636a1a290efa05c1a626,0x110020001111,[.raw 2 0x35fff55 35 0x13d020196380196371934193201fa31192e192c062a042764196e181e131e1203901b]⟩,⟨2,0x1d595f3452a7b9aa528207ef8,0x110010001112,[.raw 2 0x35f7f57 10 0x13d02012f012c012b06]⟩,⟨2,0x131859e54473dab865730ee96,0x120010001111,[.raw 2 0x37f7f55 32 0x13d02323901af3701fa3602933101c82f062a0229022805273c19141202f717]⟩,⟨2,0xcbb2bc97eebf724ee37a9182,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x6d02ddbd718c533f81063c82,0x1001101110002,[.raw 2 0x1f5d5ff 10 0x12f012c012b06013d02]⟩,⟨2,0x673907a9e4207485508f9eb8,0x120101011000,[.raw 2 0x37ddd7f 29 0x131027d3b7d3a02ac36019630192d122a0729461a0182163215078415]⟩,⟨2,0x4db74f737d239ccbe0f6102e,0x1001020110001,[.raw 2 0x1f7f5fd 39 0x1380201aa3d01c83c01d73b03863701cd35038b31052c21275a2101ac1f48130610060d08811b]⟩,⟨2,0x3e1a5f96d6375d02459b10b2,0x1001010120001,[.raw 2 0x1f777fd 25 0x138020a3d1e3c0a3705360f3101270e210c1d061128013715]⟩,⟨2,0x2afe1ad8dc58b7695849f96,0x1011021000011,[.raw 2 0x1d7dff5 33 0x12b0201913d233c643b053519344b317d2c022778243e1814120c10500b01dc1b]⟩,⟨2,0x3c03769a9fe88fa766efb638,0x120101010011,[.raw 2 0x37dddf5 27 0x23b043a053901360631042d012c10240222041d0f150132020304]⟩,⟨2,0x2ac4e9a5d2550a587852b9fe,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x6603a30ac7a079e71f17f2,0x1001010120011,[.raw 2 0x1f777f5 10 0x1380201040131020204]⟩,⟨2,0x10602e7969a0fcf317791932c,0x110101020011,[.raw 2 0x35ddff5 27 0x23b043a053901360631042d012c10240222041d0f15013c020904]⟩,⟨2,0x14ee81ffb364f7c275884556a,0x1021010101100,[.raw 2 0x1f7775f 27 0x132020304023b043a053901360631042d012c10240222041d0f15]⟩,⟨2,0x822029dae8985e5abd1be236,0x100120111100,[.raw 2 0x37df55f 33 0x1913d233c643b053519344b317d2c022778243e1814120c10500b01dc1b012b02]⟩,⟨2,0x46767f4137e87d9be1f4a798,0x110110201100,[.raw 2 0x35d7f5f 31 0x193d193c3c3405321e312d30192f322c02275a22042006180e10691b013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14042.length) := [(0x471852cdc0f76793f9defea4,1,42),(0x1be1fbabdb37f9e5b6c2ae4e6,14,57),(0xe9a0208c700914626e6c24fc,14,58),(0x26c35a11d2ae183cb330c143a,14,61),(0x3a9c34068df3c47c6b7439900,16,48),(0xca796934f24003e40c0b5226,16,54),(0x3f5f3624f3dfdfa11a4944960,16,57),(0x2fad27ccda05bc2107c7269a,17,39),(0x1852fca6c279d28703dbc6b0,17,59),(0x29842963245e79bbaff82cbd8,17,60),(0x18660ab583cc05650c8ec016e,19,54),(0x2c6915f6c366b12935c42c452,19,57),(0x10c2a3fb98b12595f8405c228,20,44),(0x1103b53f8fe0da512ad62963e,20,52),(0xd47732fc810d4d0b58c98104,20,55),(0x253b0768ad25b0e4f25ca157c,21,59),(0x28ac0aa44ffb5220c546d418c,22,36),(0x42f338c3a370e8025bda10b00,22,52),(0x3ed3e5f4d7de5c4e6000b9222,22,60),(0x173666ffaefecf9ca1e66094a,23,49),(0xb0817ac4165637ff2bd52cfe,23,50),(0x1adb6e3e4dac336da84848e26,23,60),(0xa4b17c17c726ea3f08aaf118,24,35),(0x12fc8a5ce09df5b95a542b3e0,24,60),(0xe68b5cf2f9970157079fc0a6,25,50),(0x3178bb6c41168b4ca04d76e6e,25,52),(0x525a8dc2a0f5fdeab7d412710,25,55),(0x427e7f621df104037b2ea5ac,26,52),(0x16110d9b79f01cd437ef8029e,26,60),(0x6e51df2c391d606a18f25b2,27,49),(0x27a38a379e43039110df569bc,28,49),(0x2bb526b4a9c2fe2c84a965b4,28,60),(0x44c3751586d735f5f50d11214,29,44),(0x3475ba47a7cacdba4fc5b660,30,50),(0x427b9946c2eea275e303c5aa,30,55),(0x104e30e29f7645dee6dd50b98,31,49),(0x8e6720e7addf3beba65ef390,31,50),(0x7ca449beeede0b42cd47e570,32,34),(0x921bc448d18ee3cb9b83c08c,32,44),(0x182cab50b6cd8a6928364b99e,32,60),(0x43700cdd8fe52d5a2afc63e4,32,61),(0x4b71ab5e0b17db3dfcbac27a4,33,34),(0x2bfadbae905fe0528a53a254c,33,49),(0x308120540f2d6b39a4a62178a,33,61),(0x5cda62f61f9caf48e13154b94,36,54),(0x3309974b9a3dd2f462f5373,39,39),(0x291f97d04db7eec414ea479,39,42),(0x439c7a9833abd168642fdc06,39,44),(0x10aded1956742169b20073542,39,47),(0x8c2d03b0f0b529fcdab11f06,39,50),(0x2b68b5195aa1dde715159e45,39,54),(0x1224193eddd00bc84ca17627,39,57),(0xc4ba023f4c890539bdc97781,39,61),(0x603ce80f7b0100cf75a8ace,40,49),(0x4bdfdab8f7216f0a58d7c432,40,55),(0x569c12f81074ec7134ba6b24,41,47),(0xfc56dbce18f788a07d49665,41,55),(0x325d43ffe9ad1b01c2b3e0ae,42,49),(0x12a6360afb496526fc355275,42,55),(0x133eaa905ddff9faae4a8121,42,57),(0x4ee7cbfdbcb08066f7c2b9cfd,43,43),(0x6f71de8a34346c9e6c37b7eb,44,54),(0x45557c87e6581874ba3762fa,44,59),(0x43cf8e1118998eb09e03b2409,47,52),(0x11d638ba4becffa5e641f6b8f6,47,56),(0x49f2b2a06e3ca6ea0abffc8ec,47,59),(0x35371862d8544ff02b4926fe3,48,49),(0x2abbc907d1c4db67fa04e4284,48,55),(0x5188cdcc8b1bfbb6b66e9d06,50,59),(0x1046d501ec55254536ad75fcc,52,54),(0x597fc0feaf7ef167bb0ced21e,54,61),(0x38afbe596d93cc1b9edff0a7a,55,55),(0x194019eaa26f1b86a43d193b9,55,59),(0x37bef4c1712e7fa39b516ada9,57,59),(0x6d44e0c3a8677b6f4ba77e42,58,58),(0x16d2eaadf15048f105bad24c,58,61)]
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
theorem conclusion : AffineWireTree.Solves t14042 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14042

namespace W113Vega13.C00.N14043
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14043
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14043.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xed6cafe123ad6325007e,0x2110010001111,[.raw 2 0x35f7f55 6 0x13a02013d02]⟩,⟨2,0x25da6ff68a5cc91c5dec,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013d02]⟩,⟨2,0xc46da872d93cc918b898,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13d02013a02]⟩,⟨2,0x9858ea7bc3bdf2d42f30,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13d02012d020304]⟩,⟨2,0x16f924e004a324d86d754,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13d020304012d02]⟩,⟨2,0x6aeed5fdfe44d23062b6,0x1001010121100,[.raw 2 0x1f7775f 27 0x13c020904023b043a043901360531032d012c10240223041d0e15]⟩,⟨2,0xa856eb8802f2bb356140,0x1001020110001,[.raw 2 0x1f7f5fd 32 0x138021e3c2d3b463737355f310a2d0f2c07270e21341f0610020d640101ff1b]⟩,⟨2,0x2fc9e8bfae475a9afdca,0x1001010120011,[.raw 2 0x1f777f5 10 0x1380201040131020204]⟩,⟨2,0x5cb62c7a53cf02321d7c,0x10010201111,[.raw 2 0x3df7f55 10 0x130022304013d020b04]⟩,⟨2,0x2d7f5188394e28cbacce,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x3d594da7d94deaca0a60,0x120101011001,[.raw 2 0x37ddd7d 25 0x13c013a013905340531042f06240223022109130132020104]⟩,⟨2,0x20b08d34a26e3ef324222,0x110101020011,[.raw 2 0x35ddff5 27 0x23b043a043901360531032d012c10240223041d0e15013c020904]⟩,⟨2,0xd574d8b09323f50cc8c8,0x110210001111,[.raw 2 0x35f7f55 8 0x130020b04013d02]⟩,⟨2,0x67d4b476efd0f5cc7432,0x120101010011,[.raw 2 0x37dddf5 27 0x23b043a043901360531032d012c10240223041d0e150132020304]⟩,⟨2,0x3126617d01f6bdcf6fac,0x1021010101100,[.raw 2 0x1f7775f 27 0x132020304023b043a043901360531032d012c10240223041d0e15]⟩,⟨2,0x3ac36bdc206c00314a66,0x120101011000,[.raw 2 0x37ddd7f 29 0x131027d3b7d3a02ac36019630192d122a0729461a0182163215078415]⟩,⟨2,0x812e4d0de81bbfb362f8,0x1000120111100,[.raw 2 0x1fdf55f 26 0x1823c012a01d22414210a193e180a170a100a0f029d13013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14043.length) := [(0xe72b7061562be37c8f202,0,59),(0x3b2e0505b5f3d8464128,3,16),(0x10c87a7b03a8384b2f99e8,3,50),(0x549ec31fab85eeca0676e,3,56),(0x1ad021e54c035a72aa2e8c,3,60),(0x10596b11d653ecef1079c,11,33),(0x4ade6047ba4993e1524a,14,59),(0xa5cd5b04c5cfb0d54858c,16,35),(0xcd8f037a0ce290322792,16,47),(0x36cfc1240cfb9ad1bcbbe,16,48),(0x5137a0c64a5381a115828,17,60),(0x7a90d9b2ed6dd9d89970,18,49),(0x2205ec1999c77473c564,18,54),(0x13d45d200d55d5cb928d8,19,54),(0xd39af4b9e0d3e9010e6c,22,52),(0x154146f19a350c04dc94c,22,58),(0x3ca11a61588f0f6e9a768,24,44),(0x2d5dd0797b6e45fdc35b2,24,52),(0x2162afb6c77e6f3de312,24,60),(0x3c2f15d7c5911ac6d52ec,26,52),(0x5f17a2c10f049ca802c0,29,29),(0x13bfdfd913cf3b9a0a600,29,33),(0x13c72d50e62e18fe8a5488,29,35),(0x14044bf94ea1f51ab43d6,29,44),(0x26bc23db3e999e87efce2,29,49),(0x606401ec65145baadd608,29,58),(0x699d473626e900d3de478,31,49),(0x2c0e04a1ac25604a9838,33,34),(0xbc4c4e6fd476617d85f3e,34,47),(0x502e7d85da3cddcbba26a,34,48),(0x193d868e5706e9e179e0c,34,54),(0x9ed0ebd9a8e998e07a030,34,58),(0x45b530bf18940a05bd00,35,39),(0x12f80361787de81a7dbdc,35,46),(0x26d84400dc3a57d8a912a,35,50),(0x2808cf0d50d35c1d5e7b8,35,53),(0x35121c822173c98a0f55e,35,58),(0xc6bbcdd4ce1890daaec,36,39),(0xde210c5860eddf9240770,36,48),(0xef10261b3c8177677b682,36,49),(0xcce8e061ebbadad4a6812,36,54),(0x11622f70c8b47e3b8c5c04,36,59),(0x3053a83a437ccea2784,39,39),(0x6dd861371e3424235302,39,44),(0x9a7a59ecefeb93b497e8,39,47),(0x103b4819af601cf1dd1f,39,49),(0x1f9139ee14c91b15d02f,39,50),(0x5333d54399ec5998d94,39,58),(0x5ed4c839a32c1a15ac75,42,49),(0x171b5b52aeb29c45db8b2,43,57),(0x1f786653f192e3c0d3fb6,44,44),(0x127d8626a0ca62092b1b6,44,49),(0xe08db5704afddaf469a3,44,54),(0x1fb72870c7ed92706e9fb,44,59),(0x135562263a500b653481bd,47,49),(0x1e4ec5b3373ad0c47691b,47,59),(0xf34a20c39daa3d5dbfbbc,47,60),(0xdc5d6eed30645173bdb6a,47,61),(0x63b3fd3226d5b9b36e8ba,48,52),(0x51a48e99c992b89ab820e,48,59),(0x3ff62aca28f79a6bcb3fd,48,60),(0x6d886923b0ae6dc61ae6c,49,49),(0x12740aafeb66e63fb676b,49,57),(0x562a54197f6a09cc8a9a,49,61),(0x53bc617bc7071e34ccd7c,52,52),(0x3a4a9876d8cce390b9c64,52,54),(0x261db79b82dbc9b20fc3c,52,55),(0x21a55349105d6504763f6,52,59),(0x33509e9acc4b3e2bc321f,52,60),(0x6de29d76c5f474549ee11,55,55),(0x4f6e84543adf500a1c394,56,57),(0x25e85823faaaf3efa4cdc,57,59),(0x70b90ed2243a96b3d210,57,61),(0x7780955e32376c1a440a8,58,58),(0x9d5499399b2858ae273eb,60,60)]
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
theorem conclusion : AffineWireTree.Solves t14043 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14043

namespace W113Vega13.C00.N14045
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14045
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14045.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,97365,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13a020c020306012d02]⟩,⟨2,0x1fa4b,0x110101001112,[.raw 2 0x35ddf57 8 0x13b020304013802]⟩,⟨2,5341,0x110012001111,[.raw 2 0x35f7f55 10 0x12d020304013a020c04]⟩,⟨2,52690,0x1102111000,[.raw 2 0x3f5f57f 10 0x13a020304012d020c04]⟩,⟨2,56993,0x110121001110,[.raw 2 0x35ddf57 10 0x137020b020306013802]⟩,⟨2,64890,0x1001010111002,[.raw 2 0x1f7757f 8 0x138020304013b02]⟩,⟨2,0x4e848,0x120101010001,[.raw 2 0x37dddfd 14 0x13b013801310601320203020106]⟩,⟨2,49850,0x1110012001111,[.raw 2 0x15f7f55 10 0x12d020c020306013a02]⟩,⟨2,69247,0x1110210001111,[.raw 2 0x15f7f55 10 0x130020c020b06013a02]⟩,⟨2,25307,0x110210001111,[.raw 2 0x35f7f55 10 0x130020b04013a020c04]⟩,⟨2,3535,0x1010010201111,[.raw 2 0x1df7f55 12 0x1300223020c06013a020b04]⟩,⟨2,62510,0x121011000011,[.raw 2 0x3775ff5 10 0x1330201360224020306]⟩,⟨2,61052,0x1020100111100,[.raw 2 0x1fdf55f 10 0x1360224020306013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14045.length) := [(1263,0,0),(2457,0,1),(1225,0,2),(1728,0,3),(3223,0,4),(1318,0,5),(1847,0,6),(708,0,7),(920,0,8),(695,0,9),(1074,0,10),(1695,0,11),(3043,0,12),(0x4f42e,0,49),(784,1,1),(552,1,2),(923,1,3),(1858,1,4),(1477,1,5),(1288,1,6),(2377,1,7),(1065,1,8),(1152,1,9),(2043,1,10),(1544,1,11),(0x4fe6a,1,12),(0x45df4d,1,36),(0x12d7fc,1,44),(0xf86f6,1,50),(0x1e0cf9,1,52),(0x64169,1,53),(0x12e480,1,56),(0x3b9b5,1,58),(0x427bf6,1,59),(895,2,2),(2145,2,3),(740,2,4),(2060,2,5),(592,2,6),(2441,2,7),(2025,2,8),(1617,2,9),(1927,2,10),(1186,2,11),(562,2,12),(1413,3,3),(1565,3,4),(1357,3,5),(459,3,6),(2430,3,7),(2284,3,8),(972,3,9),(1348,3,10),(1477,3,11),(2035,3,12),(0x27b184,3,16),(0xa9604,3,34),(0x120122,3,50),(0x2c777,3,54),(1186,4,4),(521,4,5),(1460,4,6),(2129,4,7),(407,4,8),(770,4,9),(2181,4,10),(1846,4,11),(2212,4,12),(416,5,5),(2190,5,6),(1597,5,7),(1319,5,8),(2600,5,9),(2230,5,10),(2109,5,11),(1431,5,12),(741,6,6),(2023,6,7),(1504,6,8),(1724,6,9),(1823,6,10),(1345,6,11),(20,6,12),(393,7,7),(2188,7,8),(1206,7,9),(626,7,10),(1525,7,11),(3299,7,12),(829,8,8),(1938,8,9),(2183,8,10),(1489,8,11),(1684,8,12),(1235,9,9),(1658,9,10),(1337,9,11),(309,9,12),(322,10,10),(1544,10,11),(1725,10,12),(664,11,11),(1202,11,12),(0x424a1,11,26),(0xed37c,11,33),(28678,11,35),(0x49822,11,45),(0x7798b,11,48),(4996,11,52),(0x7709d,11,53),(0x17b60e,11,54),(0x5643f,11,57),(28063,11,58),(0x146b07,11,59),(588,12,12),(0x24944d,12,35),(7468,13,52),(0x19f62,14,52),(0x5506b,16,36),(17745,16,39),(40430,16,44),(0x25c80,16,58),(0x1d444,16,59),(0x8351c,18,49),(64997,23,49),(0x77fb7,29,35),(0x24518,31,49),(0x6406d,33,49),(98345,34,35),(0x1b83ae,34,44),(0xb11ce,34,45),(0x4b87e,34,57),(0x2a323,34,58),(0x1e3ec,34,59),(0x2bf68,35,36),(0x2d99e3,35,47),(0x46a9a,35,53),(0x81a63,36,44),(0x1af092,36,49),(0xb862a,36,53),(0x2133ff,36,54),(0x5f4d8,36,55),(37,39,39),(1920,39,44),(70,39,50),(7816,39,54),(64236,44,47),(0x86c74,44,49),(0x3d6b3,44,58),(0x32392,45,52),(0x97c3c,48,49),(0xd5b6d,49,53),(0x20cb1c,49,58),(0xb4ca1,49,59),(0x6b2e5,50,59),(15130,51,56),(98594,52,54),(0x11bcf8,53,59),(0x1aaf54,55,59),(0x31e54,56,59),(0x1b459,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(661,![37,31,-36,-22,37,-25,3,32,-14,-40,-2,1,3]),(871,![2,-31,-25,16,-31,8,-22,40,-20,-9,39,-20,-24]),(1627,![4,16,2,-31,-12,-8,14,-7,-16,22,16,16,-40]),(1181,![40,12,-15,-3,36,-11,-2,-14,-21,-16,-4,10,20]),(316,![25,-12,-15,-19,-2,-10,-17,31,-1,-3,11,5,-40]),(1685,![5,-4,22,40,-1,-15,-29,22,7,-21,3,1,12]),(141,![4,10,15,0,-25,-40,21,3,-23,21,27,23,9])]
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
theorem conclusion : AffineWireTree.Solves t14045 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14045

namespace W113Vega13.C00.N14046
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14046
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14046.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x25e1e,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13a020c020306012d02]⟩,⟨2,0x26dca,0x1001020111000,[.raw 2 0x1f7f57f 28 0x13b021937193519302d2d192c022a022928240a21141f081b01a517]⟩,⟨2,58539,0x1001010121000,[.raw 2 0x1f7777f 32 0x13b026438323737361e2d502c012a782472212c1d0c1a0a131410200e02c01b]⟩,⟨2,9893,0x1110010201111,[.raw 2 0x15f7f55 12 0x12d0222020c020308013a02]⟩,⟨2,0x1db63,0x1102111000,[.raw 2 0x3f5f57f 10 0x13a020304012d020c04]⟩,⟨2,56973,0x120101011000,[.raw 2 0x37ddd7f 32 0x131027d3802de3601af3001af2d152a0429321d5a1a321901d2163210089a17]⟩,⟨2,0x1c58d,0x110101021000,[.raw 2 0x35ddf7f 27 0x131020f380a3705360a2c0a240a22041d101a02130210060e2817]⟩,⟨2,12765,0x1110210001111,[.raw 2 0x15f7f55 10 0x130020c020b06013a02]⟩,⟨2,41539,0x120101011001,[.raw 2 0x37ddd7d 12 0x131012f012d060132020104]⟩,⟨2,2770,0x100120111100,[.raw 2 0x37df55f 12 0x13b0130012c020b08012b02]⟩,⟨2,48624,0x110210001111,[.raw 2 0x35f7f55 10 0x130020b04013a020c04]⟩,⟨2,8641,0x110012001111,[.raw 2 0x35f7f55 10 0x12d020304013a020c04]⟩,⟨2,67362,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13b0130012c020c08013302]⟩,⟨2,53709,0x1110012001111,[.raw 2 0x15f7f55 10 0x12d020c020306013a02]⟩,⟨2,86929,0x1010010201111,[.raw 2 0x1df7f55 12 0x1300223020c06013a020b04]⟩,⟨2,106,0x111021000011,[.raw 2 0x357dff5 12 0x13302013b0130012c020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14046.length) := [(4597,0,0),(10366,0,1),(10308,0,2),(9805,0,3),(10107,0,4),(10509,0,5),(10604,0,6),(9839,0,7),(10202,0,8),(10224,0,9),(10276,0,10),(9621,0,11),(10279,0,12),(5292,1,1),(10142,1,2),(9867,1,3),(9977,1,4),(10012,1,5),(10286,1,6),(10349,1,7),(10201,1,8),(10142,1,9),(10098,1,10),(9907,1,11),(0x28bc6d,1,12),(0x2c72a,1,29),(0x527fe,1,34),(0x4eb454,1,36),(0x1425dc,1,47),(0x7b485,1,50),(12954,1,52),(0x12afbf,1,53),(4990,2,2),(10053,2,3),(9921,2,4),(10114,2,5),(10168,2,6),(10417,2,7),(10167,2,8),(10164,2,9),(10188,2,10),(10121,2,11),(10173,2,12),(0x32df9,2,59),(5045,3,3),(9994,3,4),(10343,3,5),(10211,3,6),(10172,3,7),(10162,3,8),(10185,3,9),(10355,3,10),(10126,3,11),(9978,3,12),(0x16a71a,3,16),(0x3298f2,3,34),(0xa037ea,3,36),(0x1a438f,3,49),(0x22d08b,3,54),(0x54f731,3,59),(4902,4,4),(10214,4,5),(10187,4,6),(10310,4,7),(10125,4,8),(10243,4,9),(10413,4,10),(10068,4,11),(9986,4,12),(5006,5,5),(9977,5,6),(10319,5,7),(10123,5,8),(10079,5,9),(10024,5,10),(10387,5,11),(10139,5,12),(4936,6,6),(10063,6,7),(10066,6,8),(10202,6,9),(10386,6,10),(10421,6,11),(10041,6,12),(4693,7,7),(9980,7,8),(10335,7,9),(10847,7,10),(10290,7,11),(9770,7,12),(5044,8,8),(10244,8,9),(10425,8,10),(10300,8,11),(10002,8,12),(5034,9,9),(9824,9,10),(10101,9,11),(10345,9,12),(4486,10,10),(9949,10,11),(10823,10,12),(4949,11,11),(10212,11,12),(0x8fbb7,11,54),(0x17f2fd,12,12),(0xef1ed,12,53),(0xd3745,12,59),(13334,16,26),(0xa31cf,16,35),(0x3ecab,16,44),(38645,16,45),(0x1f2af,16,48),(0x3339d,16,55),(0x3467c,17,34),(0x1f438,17,44),(35916,17,59),(83672,18,54),(0x302de,24,35),(0x6bcd4,24,36),(0x3bbde,26,59),(0x142e2c,29,35),(14180,29,57),(43816,34,39),(0x1088b6,34,47),(0x1ab733,34,48),(0x4111a,34,49),(45296,34,54),(0xb5144,34,58),(0x23d012,35,47),(91059,35,53),(0x1458b6,35,59),(0x34c938,36,47),(0x349fa,36,48),(0x52757,36,49),(4408,39,44),(27674,39,45),(29230,39,54),(0x3696f,43,48),(0x20f77,44,47),(0x63fa7,44,49),(0x8a80c,44,58),(0xae82d,44,59),(0xbc1b8,45,48),(0x51393,46,47),(28627,46,53),(0x9034e,47,49),(0x362d1,47,54),(7881,47,57),(0xb6167,47,59),(0x9d669,48,49),(85514,48,52),(0xcbe00,49,49),(0x2c87f,49,54),(0x25d23,54,58),(0x1c758,54,59),(0x3aec2,58,58),(0x5064d,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1212,![7,-14,-27,-20,-40,3,4,30,1,5,16,-13,-9]),(1202,![40,2,-4,9,2,-15,-20,7,-6,-1,4,20,-4]),(70388,![0,1,0,-2,-1,2,1,-1,1,1,-2,4,0]),(238,![6,-6,-3,6,4,-5,7,29,9,-11,-40,-7,23]),(501,![13,40,4,-19,-4,-11,8,-4,1,5,3,-16,16]),(483,![6,-18,0,-9,11,9,-8,-2,-40,39,-5,-12,22])]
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
theorem conclusion : AffineWireTree.Solves t14046 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14046

namespace W113Vega13.C00.N14049
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14049
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14049.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1f11f,0x110020001111,[.raw 2 0x35fff55 36 0x138027d34643202ac31192f7d2c7d2b042a062702de24141d01aa1901be18281304a61b]⟩,⟨2,0x1caa5,0x110010001112,[.raw 2 0x35f7f57 10 0x13802012f012c012b06]⟩,⟨2,0x26d5e,0x120101011001,[.raw 2 0x37ddd7d 10 0x1310200040132020104]⟩,⟨2,47545,0x110210001110,[.raw 2 0x35f7f57 12 0x139020104012f012c012b06]⟩,⟨2,79254,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,35499,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,44479,0x10110001112,[.raw 2 0x3dd7f57 10 0x130020137012c012b06]⟩,⟨2,95398,0x120101011000,[.raw 2 0x37ddd7f 27 0x1310201963802ac36019630122a0729461a321978160a15068713]⟩,⟨2,88893,0x1021010100111,[.raw 2 0x1f777d5 27 0x1963802ac36019630122a0729461a321978160a15068713013102]⟩,⟨2,92116,0x120100111100,[.raw 2 0x37df55f 33 0x19390f380f37193614310a2c01822210211a20081d0c180610020f018c1b012b02]⟩,⟨2,25040,0x1001201110001,[.raw 2 0x1f7d5fd 12 0x12f012c012b060139020104]⟩,⟨2,88030,0x110120001100,[.raw 2 0x35dff5f 22 0x13902012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14049.length) := [(1086,0,0),(2640,0,1),(3994,0,2),(4128,0,3),(2362,0,4),(3693,0,5),(1665,0,6),(3740,0,7),(2381,0,8),(1999,0,9),(2540,0,10),(2586,0,11),(3606,0,12),(998,1,1),(0x3b00b3,1,2),(0x402987,1,3),(2910,1,4),(3306,1,5),(2088,1,6),(3259,1,7),(2680,1,8),(3284,1,9),(2588,1,10),(2087,1,11),(3471,1,12),(0x8bbfe,1,14),(0x9597f,1,17),(0x38c6f,1,31),(0xf75c1,1,33),(0xfca13,1,47),(0x546ce,1,48),(0x2ec2e,1,52),(0x18986,1,53),(0x3ff69,1,55),(471,2,2),(1728,2,3),(3196,2,4),(1619,2,5),(4227,2,6),(3020,2,7),(2801,2,8),(3549,2,9),(3328,2,10),(2204,2,11),(3074,2,12),(773,3,3),(2690,3,4),(960,3,5),(4473,3,6),(3237,3,7),(2466,3,8),(2427,3,9),(3933,3,10),(2939,3,11),(2499,3,12),(0x1512eb,3,25),(0x3a033,3,29),(0x142fc4,3,34),(0x1111a5,3,44),(0xac421,3,49),(0x227a38,3,54),(0x1012e0,3,55),(0x9d791d,3,57),(1091,4,4),(3225,4,5),(2761,4,6),(2920,4,7),(2653,4,8),(3693,4,9),(3114,4,10),(2894,4,11),(2766,4,12),(662,5,5),(4912,5,6),(2419,5,7),(3138,5,8),(3302,5,9),(3527,5,10),(3101,5,11),(2065,5,12),(375,6,6),(2281,6,7),(3031,6,8),(3539,6,9),(1931,6,10),(3071,6,11),(3207,6,12),(877,7,7),(2965,7,8),(2957,7,9),(2938,7,10),(4338,7,11),(2782,7,12),(1808,8,8),(3369,8,9),(2708,8,10),(2310,8,11),(2865,8,12),(811,9,9),(2320,9,10),(2504,9,11),(1983,9,12),(0x6794c,9,36),(1253,10,10),(2796,10,11),(3068,10,12),(518,11,11),(3558,11,12),(1404,12,12),(0x18a1f,12,56),(4553,14,39),(0x1b65b,19,48),(2619,24,39),(0x31742,25,33),(0x351df,25,43),(0x68f35,25,47),(0x6a913,25,48),(0x1bce7,25,54),(2269,26,36),(0x3c8e1,26,49),(0x67ae0,29,36),(2126,29,39),(0x35e85,29,49),(0x5b2aa,31,54),(0x3fee7,33,49),(0x29af8,33,55),(0xfa98f,33,57),(0x1030e2,34,48),(0x7c40b,35,44),(0x31421,35,54),(0x48c5f,36,48),(0x137b30,36,54),(5213,39,44),(37056,39,48),(10591,39,50),(37841,39,54),(4179,39,56),(3026,39,57),(0x2c929,43,43),(0x41b3e,43,56),(27542,43,57),(75202,44,44),(0x5b061,44,47),(0xabfa7,44,48),(0x1974d9,44,49),(0xa1aca,44,54),(0xba18b,47,49),(0x8d051,47,54),(0x92aab,48,49),(0x83862,48,50),(0xb0d8c,48,57),(0x3961a,52,54),(0x76acf,54,55),(0x252c5,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(133,![22,-8,-13,2,20,-7,8,-13,-40,-19,20,15,-22]),(1836,![26,-4,-19,-13,13,-40,20,-8,-5,-3,13,14,-7]),(841,![8,-9,-10,40,26,5,-27,-30,-8,18,-11,25,0]),(328,![17,1,16,5,-19,-12,-4,-8,-22,-2,5,40,18]),(89414,![0,0,1,-4,2,4,2,-2,-3,1,-2,1,-2]),(433,![30,-40,-35,20,32,5,-25,-38,2,18,-5,6,9]),(774,![26,18,-40,-28,-4,-29,35,-2,0,16,17,-1,1]),(1066,![12,6,18,-7,-40,-3,-16,-14,2,24,13,33,12]),(757,![40,15,-11,-21,15,-20,10,-16,-10,-19,9,16,-17]),(930,![0,4,19,-24,-40,9,-2,5,17,7,5,4,17]),(474,![40,7,-8,16,-15,-32,-18,10,-15,-18,17,13,21]),(206,![3,-2,15,25,7,26,-40,-15,10,-3,-19,4,17]),(8,![20,40,-6,-19,9,19,4,-2,-26,12,-17,-8,11]),(1286,![3,-31,-25,3,-6,6,-11,21,-9,29,1,-40,23])]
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
theorem conclusion : AffineWireTree.Solves t14049 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14049

namespace W113Vega13.C00.N14051
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14051
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14051.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x160ade22bcab3744e9afb8,0x110010001112,[.raw 2 0x35f7f57 10 0x13802012f012c012b06]⟩,⟨2,0xc1c53dcae5628a1576980,0x110020001111,[.raw 2 0x35fff55 36 0x138027d34643202ac31192f7d2c7d2b042a062702de24141d01aa1901be18281304a61b]⟩,⟨2,0x7eccfc28dbb26494e32be,0x110210001110,[.raw 2 0x35f7f57 10 0x13a02012f012c012b06]⟩,⟨2,0x63ccf526266ddcb8a8334,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x497177da6d11459a94e22,0x120101011001,[.raw 2 0x37ddd7d 12 0x131012f012d060132020104]⟩,⟨2,0xd83d17b0652856c83834c,0x120101011000,[.raw 2 0x37ddd7f 27 0x131027d3802ac36019630192d122a0729461a3219018216068713]⟩,⟨2,0xa2cbf07a5dcdbf0763a10,0x120101010011,[.raw 2 0x37dddf5 29 0xa391438053605310a2e052d052c3c240a23101d041932170132020304]⟩,⟨2,0x2327206aa7e12b5151bfa,0x120100111100,[.raw 2 0x37df55f 31 0x193a1438053714360a31142f0f2c322202211220041d0218040f551b012b02]⟩,⟨2,0x406b54c92ac8ab2d4ab58,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x12f012c012b06013a02]⟩,⟨2,0x41e2840fe8df6ef7dcd06,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x40175d03d98eba186d1a,0x1001200111001,[.raw 2 0x1f7f57d 10 0x12f02013a012c012b06]⟩,⟨2,0x5462e298b179c847f67da,0x100120111100,[.raw 2 0x37df55f 27 0xf3a0a38053705340531052f0f2c0a240a23041906181417012b02]⟩,⟨2,0x1ac53ac80c92c9282e5b0,0x1021010101100,[.raw 2 0x1f7775f 29 0x1320203040a391438053605310a2e052d052c3c240a23101d04193217]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14051.length) := [(0x2715fc9c23f8e515134538,3,24),(0x8bd2aafcbbbad46f6e8366,3,50),(0x16b1dce5785e9659d16b8a,13,57),(0x5d7c9b6389754e184233c,14,14),(0x1e352837e540f845d25c64,14,57),(0x18f074c172bafc979e6f6e,16,48),(0x2ab50144e25ec6df491166,17,56),(0x20167468f11922d90a194a,17,58),(0x1196671c152b75cfe75c4c,18,54),(0x508e26491734ec8ad083e,19,57),(0xc71150c69859abedd1634,20,44),(0x90d7d7cae7fe64c95fdac,24,24),(0x9e8395d5ed06bfe2b3bf8,24,25),(0xc3e6b6e4870358b1b42b4,24,35),(0x23863112c4514d5b5be5ae,24,49),(0x418acfddd4ac01a161d94,24,52),(0x3e7c7333089720113cf4,25,25),(0x112590204b9eeb04331420,25,44),(0x7099e75f9b0ac7f6d17562,25,48),(0x2d1a887b52209be3eb89de,25,49),(0xc61f27cd67487c3696b12,25,50),(0x3b32ef435490dd1cc4b2e,25,54),(0x5b4362a7541a0c7df6018,25,57),(0x11f4e341ebbce39803dedc,26,44),(0x13aff5c5fbd555d9a22f4,29,29),(0x17a6000bfad1dfc8e02598,29,36),(0x50aad8737be76477dae4,29,39),(0x2a770181089ee58e735020,29,44),(0x4f946267e34e0ccb57c6c,29,49),(0x57fbad5555de6680b22c0,29,55),(0xb2d2b0c5f2ff85a2a2b90,30,44),(0xef2f9b65a3d7579103f0a,31,50),(0x1063a36953ce65f5299840,32,44),(0x132d7de0c0e7f872df47c6,32,49),(0x10fb9ebd0797e4bf1382c8,33,44),(0x1934b7c511a77ddce99412,33,49),(0x22fdda6321c76c8e42b8a4,33,55),(0x5b37b5e85f58b8b56c2832,33,58),(0x29c6a0f944ee65afb7958,34,39),(0x5dec600fecf5eebee62d1a,34,47),(0x37830402bd7c02375f698,34,48),(0x408eef190a00ea05a23164,36,36),(0x134fe70b3df78adcb337fa,36,43),(0x845f84f0f983a57fd77ee4,36,47),(0x57f49d8a89398be83d9842,36,54),(0x29767fb1f53795291f50f6,36,57),(0x116dfdfee822c8faa58f,39,39),(0xf947f405bccda338bca6,39,44),(0x7ba63cb29225cb632a4c,39,47),(0x6e412bbcfa042d249460a,39,50),(0x1a930b8f95c434fd5a995,39,54),(0x27b828b161e76224e7ad4,39,55),(0x1297c52b51d3e6d4384ed,39,56),(0x1d8180ee47fb18a9ae278,39,58),(0x3d8d2ee7dcd91fd550ce4,40,49),(0x4000b279a8d2d9fc3f5f2,41,57),(0x25d957c266832ee2367c43,43,52),(0x25495fe09665f8d94d508a,44,49),(0x2413376721c208d76db6ba,44,54),(0x270fca3b8394d3493763b7,44,57),(0x166464a16300d61ab0bf47,47,47),(0x3cac14ac97c98161ba48dc,47,52),(0x38a793e4eef5eb84e776d,47,55),(0x8b62a3719c5a38be8190ca,48,49),(0xb4be8439eed58ef3d9b16a,48,50),(0x558c7c567cc3554533942b,48,52),(0x69e1896a85a5eb39bd8c85,48,58),(0xb9ba873de58fea07eba28,49,49),(0x15708e84430378b08eb3b0,49,52),(0x33e59551137b7721b003ac,49,53),(0x2436f21b5c94baef0ff5c4,50,57),(0x5bb084760a6c7b0ac4830,52,52),(0x22864967bc17a82e132569,52,54),(0x389d08eeb1ebe6e030fce1,52,57),(0x315596cd548acdc1127eac,54,55),(0x2730d20d5831defb51a397,54,56),(0x2daa41670ed91581ca3461,55,55),(0x80f3a6ec2252f0b2200605,56,56),(0x1ae85fc0789657a8f8d14e,56,58)]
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
theorem conclusion : AffineWireTree.Solves t14051 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14051

namespace W113Vega13.C00.N14052
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14052
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14052.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xbe1b937bb33d104e240,0x110010001112,[.raw 2 0x35f7f57 30 0x13802019b3a0f30192f022a012701822404211a1d14180a17061101b417]⟩,⟨2,0x3a3841aa779679cef240,0x110020001111,[.raw 2 0x35fff55 34 0x138024b3a643419326431192e642c4b2b0329072702ac241e1d6419018c1803901b]⟩,⟨2,0x4aafa9fb5b32df918480,0x120010001111,[.raw 2 0x37f7f55 32 0x1380201a53a78360293310a2e072a6e2404201a1d301916180417461402a719]⟩,⟨2,0x343c14ff8481a208340,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x83c7ea7fa926da10b3c0,0x120101010011,[.raw 2 0x37dddf5 29 0xa391438053605310a2e052d052c3c240a23101d041932170132020304]⟩,⟨2,0x279ce78e722a0e735840,0x110110201100,[.raw 2 0x35d7f5f 31 0x1938143405320a310530052f0a2c012728240a232822042008182d1b013902]⟩,⟨2,0x106d67303d6538011140,0x110110201110,[.raw 2 0x35d7f57 17 0x5380a22041e021d021802100f0d013a02]⟩,⟨2,0xcee93b9c2b3ccb1cd40,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x82987be53d90a78600,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x13a0205380a22041e021d021802100f0d]⟩,⟨2,0xb420f6fe061af2e62c0,0x120101011000,[.raw 2 0x37ddd7f 27 0x131027d3802ac36019630192d122a0729461a3219018216068713]⟩,⟨2,0x9b5924bc367117c53c0,0x1020100111100,[.raw 2 0x1fdf55f 10 0x1360224020306013302]⟩,⟨2,0x147deb60c34447d764c0,0x1021011000011,[.raw 2 0x1f75ff5 25 0x12b020a3805360531052f052c0a220420021d021802101415]⟩,⟨2,0x14d424f95990debf37c0,0x120100111100,[.raw 2 0x37df55f 25 0xa3805360531052f052c0a220420021d021802101415012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14052.length) := [(0x177c4116ae93808a89200,1,14),(0x6f5ae8d591ef0e10c80,9,39),(0x2a0a9c024b9269910900,11,29),(0x10dfe5108cfed7ef0000,14,14),(0x2036b9867da02d398100,14,29),(0x33534633ae65c3010540,14,53),(0xb0f2475ae1693cf3846,15,49),(0x57fbbfb402c25d5b0600,16,44),(0xff2e4d63a43e6c42c240,16,48),(0x45fec9a02d46c42fb5c0,16,56),(0x9e936e985c07a7c80980,16,58),(0x5e0bdab1e271d037200,17,39),(0x19d9a8cc3cde9d469800,17,50),(0x2f30503b2fcd533c4c00,19,36),(0x251eb2f51659c0b045c0,19,54),(0x3e25535e64d43382dd00,20,44),(0x1b64607aa522c2ff8400,22,52),(0x3585cbbee066c4894c00,24,24),(0x29d83b8e8aa81e211c0,24,39),(0x3f417d11384abd99bc00,24,43),(0xad1900ed93fbbe57f00,24,44),(0xc8c2e36081830e436100,24,48),(0x96c44a8612921dfbe986,24,49),(0x16cf6a8490426cb2f5700,24,58),(0x2f082ff2cc1b19c0f00,25,25),(0x24745664f71d8f7e6380,25,36),(0x194f5fba3a6e5ee36140,25,43),(0x5986ab0421ac47835780,25,44),(0x191f48c732a465f97b4c0,25,48),(0x1a4b60cc875b7c7c0b2c0,25,58),(0xbaf914931f9dab60c380,26,44),(0xce412b8db9d803c638c,26,49),(0x3a50c4875be78e5cdd86,27,49),(0x51bb272fdc1e25445d80,28,49),(0x26d628bada790861d00,28,56),(0x4c73519d421bbe080,29,29),(0xb8ad88aef9e4cacbd940,29,44),(0x65a1d42169884bce600,29,50),(0xdd06ebc0b717134842c6,31,49),(0xa188370a0d3c24f7fd40,31,50),(0xb1c031864ec9e1938b80,32,44),(0x1e732df934e1e541a280,32,56),(0x1813b6ab029992879680,33,36),(0x2ca2ff4174d9e55bf240,33,44),(0x2b6f0e5a488bf25ff34c,33,49),(0xfa30a7c04b8c8218900,33,56),(0xf1569e60b28dc4d39cc0,34,48),(0x1a98b9a88e48c588f200,34,58),(0xf27f8f4e52350f77b780,36,46),(0x3aa26cc40c25b59b39900,36,54),(0x1ac0c6b44dda11beee680,36,57),(0x12e01a86a73b0bf5040,39,39),(0x54999510720d6261aa0,39,47),(0xd43424ecd113c599980,39,48),(0x1f8d2daef1522f247240,39,50),(0x2e5db753085f9f81860,39,54),(0x18116a6bbb5e9416e500,39,56),(0x1bb07ffcabcbf8587f60,39,58),(0x11752ccf27e39ed0b3c7,40,49),(0x3823263f94c8c4fb927,42,49),(0xebac2423e345adc44e0,42,55),(0x32a4b71b65af0d822a0,42,56),(0xe40fa889acad3e80a20,44,47),(0x2807acb23ba0e93d58c0,44,48),(0xb82196d2c8d4bb940191,44,49),(0xf40a3919dff8c5c51940,47,49),(0x507e36cab7147d3e5ee0,47,50),(0xc80dc7e73f8ee3ac9fc2,48,49),(0x1a5ab2d59d8e4f5503160,48,50),(0x34c2b51f87448b3d77500,48,52),(0x100c5e5ebbbdce4cdbd31,49,53),(0xfc26b9e37cf1c327aae0,52,54),(0x13ec0cd4fa372d3581720,52,57),(0x1e36f9a63c015e6713400,52,58),(0x11219e581fc62998cd340,54,55),(0xcd409aa9ab3df92a4d80,55,55),(0x1243b3b4382872f72ebc0,55,56),(0x692c7c1c05fb75e16a0,55,58),(0x2d0aa842d960a7509de0,56,56)]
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
theorem conclusion : AffineWireTree.Solves t14052 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14052

namespace W113Vega13.C00.N14055
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14055
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14055.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x11861bcc5141ac2bbadbb24,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x3812d02875f08b2891adae,0x110101000012,[.raw 2 0x35ddff7 12 0x13a02013801350130022308]⟩,⟨2,0x21e37d19379d5c6093d7e18,0x120101000011,[.raw 2 0x37ddff5 26 0x13a02193664327d311930012904260a20461a14160a0d01c815]⟩,⟨2,0x6a825cf14b09845916732c,0x110101021000,[.raw 2 0x35ddf7f 27 0x131020f3a053605350532052d052c021d081a0419041802101417]⟩,⟨2,0x2695acff76b94106756eaa,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x126a4cd12de9936f653858,0x1001210110100,[.raw 2 0x1f775df 27 0xf3a053605350532052d052c021d04190c1802101415013a020304]⟩,⟨2,0x3bdacd028d803c8758b562,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x2f35cf747e1af9147aa7a2,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x6b348ade23f38ea201ff76,0x120100111100,[.raw 2 0x37df55f 27 0x5371936143532311e301e2c01270a237822082104205517012b02]⟩,⟨2,0x22cab6be97d1aed6ceb084,0x10110001112,[.raw 2 0x3dd7f57 10 0x1300201380137012d06]⟩,⟨2,0x17f840a74c5c0dd543f6ec,0x100101210100,[.raw 2 0x37ddddf 10 0x12c02012b0222020306]⟩,⟨2,0x27fd023a482895037e9e64,0x121011000011,[.raw 2 0x3775ff5 10 0x1330201360224020306]⟩,⟨2,0x1c1d54cf8316c9eacaf20a,0x10111200110,[.raw 2 0x3dd5fd7 25 0xa3a05360f320f312330192c01270a230c190a011e15013702]⟩,⟨2,0x730ebe8f49d9461c1f1d00,0x120011000111,[.raw 2 0x37f5fd5 25 0x12d02053a05370a3614310a2f052b0a220219021806141915]⟩,⟨2,0x139c3046190c565667fe6a,0x1020100110100,[.raw 2 0x1fdf5df 10 0x1360224040133020304]⟩,⟨2,0x3544e7881143206512cad2,0x1021100111000,[.raw 2 0x1f5f57f 25 0x53a05370a3614310a2f052b0a220219021806141915012d02]⟩,⟨2,0xf0d4a8bb76e41f7a1ab2be,0x110201011000,[.raw 2 0x35fdd7f 15 0x131020f3a0a23021a0618020e050b]⟩,⟨2,0x2d5789fdf2c31418de8f52,0x1021100110000,[.raw 2 0x1f5f5ff 27 0x143a05370a3605320a31052b0a22021908180a010f15012d020304]⟩,⟨2,0x454315e3fc62c7649df46a,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14055.length) := [(0x3ff5bba93dce539da12b32,1,38),(0xa645e3795f91ad9af6c16,1,39),(0x367be6ae181013b4a60af4,3,41),(0xcb0f06ef32cc38828e974,13,25),(0x9a660a23417f76968b19f0,13,26),(0x8777d12c80b058fe0136a,13,39),(0xabf6d2bcf201cf6d2e70ee,13,53),(0xd5f4c4ca93f2bb34ade1a4,14,14),(0x5ab0f9b17d50c99502a768,14,19),(0x1511c69ccad5f99ad63954,14,25),(0x1ed6bb7abf7dac9c34a8e,14,39),(0x2cac48e4b0d0a4db6ff8ee,14,51),(0x152f36b8a0cb415021203ee,14,58),(0x526da01e579caf680e7434,16,17),(0x9f3f897bf021cd4727f4b0,16,22),(0x799331fca09d3554e92c64,16,26),(0x5c1b0febe68bad8b179fbc,16,31),(0x4b66f0e63890593573d044,16,32),(0x6b21dafa7171473b6864a,16,38),(0x941a7b107d86a9434304,16,39),(0xad7c851947aad419a223e6,16,46),(0x16be103fa094e01887be30,17,25),(0xb692d04056d46627548ec,17,41),(0x18db9d384fd9c72c1befd4c,17,44),(0x2fb47920674e8c3a8ae4a,17,51),(0xfbcee9f2a01591df45aa0a,17,55),(0xeff54f96ee62344671e354,18,49),(0x760132b9413b901505e684,18,54),(0x9ee6ebf05d5f155b4e4258,19,25),(0xb0f20e57d2123526201fe,19,44),(0x13bd34182d6c18e1bac41ec,20,35),(0x12baeb9c5aa7e521bd763ec,20,52),(0x66b1c08ea1d44502eac5b6,23,49),(0x26e7d051c7e86069bb86cac,23,50),(0x4e4601fcfa92dc56c76890,24,24),(0x62c3094aff60d2dd920580,24,38),(0x18715dc02efb83d2065b5a,24,39),(0x1bd9062d25100efa4ff83d0,24,44),(0x88f21dca26366205f0f6a,24,50),(0x2ae36ebeb2e33aa4f4311a,24,52),(0x2da089d5d47c2e6f21773c,25,25),(0x27997d9afa8b99da3676e8,25,29),(0x2deaed824dc1edb83342178,26,35),(0x3a7ed9388ee39029b816a,26,39),(0x28c4737d6aa2e14619f6de8,26,55),(0x49438d031be73acd19dc46,27,45),(0x7c8177689e5dc4a7deec20,27,52),(0x372b4e75421df98d633cf8,28,35),(0x488b33f9513ceba9b13536,28,55),(0x369a4595dcd2c837a18d4,29,39),(0x201b76d0557fb300bdbf36,29,44),(0x5bd9a8f8937393062f2ea30,33,35),(0x13d5d0727c1589975fb72e,33,39),(0x43fb2700f054bc6dc2e2b6,33,45),(0x2c57cceccbce966c0624262,33,49),(0xd6179ac5e446f539cfa186,33,55),(0x6424956573642cf60b6eb2,35,41),(0x8ca817bcc6dae3fdab84ac,35,42),(0x1c66fe4689eb80aa217dfd,38,55),(0x853220c73d6547fb5818f0,38,58),(0x6b3dd0f5b3189e6d0190,39,39),(0x1823b0876beb7faa1e76d,39,44),(0x49eedb44fb96a4641ab96,39,45),(0x3bb1b274aece4226a1c779,39,54),(0x221a2edbb7f51b08bfe0ca,40,49),(0x1101685271be9d1a8d9109,40,55),(0x3dd922d924fe6402526484,41,49),(0x14f8e9708a54c56b0bc166,41,56),(0x52e3b59ca64ff132f3f415,42,49),(0x1b024cb214db1a6ee9b233,42,50),(0x2a0364788bbf960f15e636,42,58),(0x5e186a2bdd5e8fde273fe2,44,44),(0x424346a97694b9c057a846,55,55)]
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
theorem conclusion : AffineWireTree.Solves t14055 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14055

namespace W113Vega13.C00.N14058
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14058
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14058.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xba10aefa06f2beae32d4,0x110102001110,[.raw 2 0x35dff57 25 0x13c02233b233a053705340532053101280a241e1902174b15]⟩,⟨2,0x1658a70bf1ca0e63ab0ae,0x120101011000,[.raw 2 0x37ddd7f 30 0x1310202c53601e130642d162a032901fa22501a321901aa16320d07cf15]⟩,⟨2,0x59ac2aef36c0d389f6b6,0x110100201110,[.raw 2 0x35dff57 27 0x13c022204233b233a053705340532053101280a241e1902174b15]⟩,⟨2,0x21e1f11152a6ecfbc721a,0x110210001111,[.raw 2 0x35f7f55 8 0x130020b04013802]⟩,⟨2,0x90f1a9f8474daeda966c,0x1001012110001,[.raw 2 0x1f775fd 25 0x233b233a053705340532053101280a241e1902174b15013c02]⟩,⟨2,0x2f1f83bca2ce02a82e18a,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404013302]⟩,⟨2,0x1b759968475b3cb907b94,0x110101000211,[.raw 2 0x35ddff5 6 0x13902013a02]⟩,⟨2,0x20e4642e1c6c6ce74a7f0,0x110121000011,[.raw 2 0x35ddff5 8 0x133022404013a02]⟩,⟨2,0x832c63fdb660a0ca6514,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020304012d02]⟩,⟨2,0x2a53d37c6f91b18ba4fa,0x1001010111210,[.raw 2 0x1f77577 8 0x13a020104013b02]⟩,⟨2,0x279d28dbb54f30cebacfe,0x120100111100,[.raw 2 0x37df55f 30 0xf3c14361935233114300f2c01822202211220041d021804106419012b02]⟩,⟨2,0x182fd63e87af5cf659b0e,0x1021010110001,[.raw 2 0x1f775fd 40 0x1f53701f53601be3401873201873102ac30052901f024322201881910181c0f0a0d03b31b013c02]⟩,⟨2,0x5187312809952b326008,0x120100101110,[.raw 2 0x37df757 27 0x13c022204053b0a3605350a3405310a300a2e052b081902181415]⟩,⟨2,0xae849ac289c9973bc384,0x120101011001,[.raw 2 0x37ddd7d 21 0x1e3b1e373c311e3001280a210c19550f0132020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14058.length) := [(0x8a4941d03e26e1ea0f7be,13,55),(0x63c6e4370ded54344d11a,14,43),(0x5096e0e60d12bdc0ad7b8,14,60),(0x75ee1f29e19a6118e3c4,15,55),(0x22f55cba55ca572416eb6,15,60),(0x32980ecb99d11529ca3ac,16,26),(0x24041f21947e89cd3ff5c,16,48),(0x121b482a7c008bb77c312,16,60),(0x367dba4515a81a99b2a14,17,34),(0xaec170b69e96da919ca2,17,49),(0xac1184f1ad930ec8b3fa,19,49),(0x2705a30089c71a256419e,19,55),(0x1bdaf664478aaa3624f82,19,59),(0x3c3c3bd72ce24ce8a0f94,20,49),(0x25d345bb335014e9040e4,21,36),(0x69c344522d5aec5aad24,22,52),(0x2217c7bd297947ba53fa8,23,34),(0x1706d5b93bb108fc984a6,23,49),(0x189e0a08760bc02b7f020,24,24),(0x4481f5ee1e9a313a8be60,24,34),(0x3335fd935af456bc0f242,24,47),(0x6df7055174059f769b0a,24,48),(0x979ca8e27dfda8ba61b68,24,49),(0x3199ff76f35d7b503f85a,24,50),(0x2d65c9f2598dc6db4006e,24,56),(0x7a00bf5b0305a0d9b390,25,25),(0x218cb74161b36dff9ba36,25,49),(0x360b0e5083631d993178a,25,50),(0x8c73905faae5ce2c3b08,25,52),(0x14f263dbe7a0209f6a7870,26,34),(0x89d664dd722df7ce00312,27,60),(0x16f524f39f0814a428cb0,28,49),(0xb274604bc849d7afc82a0,29,35),(0x27df419c607045b86195a,29,44),(0xb215f83da2767cdbd8d0,29,47),(0xfc88851fdd85e4477a62,29,49),(0x1733ae4784c2c1761536e,29,55),(0x572bbad37afbcacf9bc4,29,56),(0xa845b281b626c1e2d0a4,30,34),(0x19e9c4bad185c19c09aa0,31,52),(0xdc26137594acafdd6ed0c,32,34),(0xd929ee85ed444a8df42b4,32,36),(0x9a81b7bbcf32a233dd240,33,36),(0x4afc5c9c859fc4039d210,33,49),(0x4718420adda93b8dbc63c,33,55),(0x12e795175a1e7e81a1e90,34,38),(0x98cb0bf6c6e26b0fe058,35,39),(0x6d44742d7d98748162fe,36,38),(0xb9d8f0ee0c92e0ad1cc,36,40),(0x1733805a3ae85a53f8b86,36,41),(0x971cc044f78f64ffc65e,36,42),(0x61db0c2bf56b3d7d770e,38,55),(0xabd37301aac48c87755e,39,50),(0x365e988d7d329a24094b,39,54),(0x5af8393577d4a6af6c66,39,59),(0x4d372974dab4286dc8e0,39,60),(0x1d8a6469a64d65040f52,40,55),(0xebee6f401a13f5fd771,41,55),(0x2ff95fc53b808627ed0,41,56),(0xe1dd4fe86eb69d05ea96,42,52),(0x334b323e42df9eb73cf48,43,52),(0x1517d852e2f6365a36aee,43,53),(0x3dda13a3d28153e608356,44,47),(0x95716699afab670b33cf0,44,56),(0x91000a00aa0db0d8a7c83,44,60),(0x4196bfb25b5d3ee2f1206,46,49),(0x12c6f57d19d45a5180fa3,47,49),(0xc05d9f55da77e44bcf2bb,47,50),(0xd0c2d2ee0b2a11c7425eb,48,52),(0x1c28c1289d7dc10646c01,48,53),(0x9f83fa590f992eb0466a5,49,49),(0x4ab4dc29597cf03b9713d,49,56),(0x74bc0101fad1508fae03,52,59),(0x72c0737913df59fb10b9,53,60),(0x304d7e05d7fdc9fcfcd1c,54,55),(0x26ed8b425713eb7b8bd68,54,56),(0x43ae93ec21262345faab5,56,56)]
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
theorem conclusion : AffineWireTree.Solves t14058 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14058

namespace W113Vega13.C00.N14059
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14059
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14059.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x9b39a6b21eba485bb9ee4b4,0x110101020001,[.raw 2 0x35ddffd 12 0x13c0139013106013a020104]⟩,⟨2,0x3c2df3de61a8061b0e6c0fc,0x110101020011,[.raw 2 0x35ddff5 12 0x13c01390131020108013a02]⟩,⟨2,0x6ecb56def313f9df61e89fa,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304013c02]⟩,⟨2,0x113488114c40c471b75e71b2,0x120101010001,[.raw 2 0x37dddfd 14 0x13c013901310601320203020106]⟩,⟨2,0x3546071125630891784ecd2,0x1001010120001,[.raw 2 0x1f777fd 10 0x13c0201310202020106]⟩,⟨2,0x85aaf7479aa64a7df9e0e78,0x1001010110002,[.raw 2 0x1f775ff 8 0x13c020139020304]⟩,⟨2,0x380211db7fbab39ebaa10a4,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13802012d020304]⟩,⟨2,0x7998b4c05ee133b67f36872,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020304012d02]⟩,⟨2,0x802d6fe1885a0efbca75d90,0x110210001111,[.raw 2 0x35f7f55 8 0x130020b04013802]⟩,⟨2,0x86243c1517251f1c77d7a7a,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404013302]⟩,⟨2,0xe37b09ddf4ae8bc14c3424,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x3208d014f3eb3a51938f3b0,0x110101000201,[.raw 2 0x35ddffd 8 0x13b02013a020104]⟩,⟨2,0x13c9f4ece442df899313b5c,0x110121000001,[.raw 2 0x35ddffd 10 0x134022404013a020104]⟩,⟨2,0x4372314c521337306e37ce4,0x110101000211,[.raw 2 0x35ddff5 6 0x13902013a02]⟩,⟨2,0x940411dbd1d6def346b607c,0x1001010111200,[.raw 2 0x1f7757f 6 0x13a02013902]⟩,⟨2,0x3743a689790fb4cc64c4ae,0x120101011000,[.raw 2 0x37ddd7f 32 0x131027d3c02de3601af3001af2d152a0429321d5a1a321901d2163210089a17]⟩,⟨2,0x15aa4e82125c9adb21845a6,0x10110001112,[.raw 2 0x3dd7f57 27 0x130020f3b0f38283705340531052e0f2c14230a190213080e3c17]⟩,⟨2,0x187def49e90842b6e0e92a6,0x1001101210000,[.raw 2 0x1f5ddff 10 0x13802012d0222020306]⟩,⟨2,0x2a868a49aa9ff62f69ccf08,0x120100111100,[.raw 2 0x37df55f 27 0x5371936143532311e301e2c01270a237822082104205517012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14059.length) := [(0x86029adeaa5fd177f9ba44c,1,14),(0x72d5da13fb2212ff3a7d528,1,19),(0x13164fac02f1fb4884c95b8,1,39),(0x8b9f33e62a27833f142fb08,1,42),(0x3ce406b26a8feeca7109e26,13,43),(0x1c342d299bb164948592ccb0,13,55),(0x172c0c350c3ae66a54c8b52,13,56),(0x1126407ffa3abfa27ad6264,14,39),(0x4264fb581736299dd9f873a,14,43),(0x3cc2acc819511076cde246b2,14,57),(0x1d85187e767735849b30aee,15,55),(0xac0b2f67780fa12a97f8c,16,17),(0x3be61e2ecfe15a66210de54,16,18),(0x4ea7c53b8d59a1a86dc183c,16,22),(0x1aebe98fd099be9f7a78924,16,26),(0x59e2dd728c80061fe142cb8,16,28),(0x35ad69f47fce15e7bda70c8,16,33),(0x68d043aa8b3371dbe445ebc,16,47),(0x15f106a15a4fffb2ce08b2c0,17,55),(0x1e144db2bc0f2fbba3320e38,18,35),(0x29177ba66515ccf4e3737b66,18,49),(0x5bb492cf65b5a989e49338,19,25),(0xc2231d369b747c5cb5798c4,19,35),(0xf3d9fcea77ff6265549986,19,46),(0x129c2ad93a2a7d47bbd97780,19,49),(0x4e764537eb60e3a3ab08a46,19,54),(0x4a93268f1b38d02b1713eda,20,44),(0xff158406c2c0c60dea291b2,20,49),(0xe2407d51aac3e3588fcb580,21,49),(0x9c8a9ee0eb15e5d5896f9fe,22,52),(0x2a8c2c952d8b6601e9abaa4,24,35),(0x37b34e0bfb9ef8f21f50f42,24,39),(0x2f9220027d61139de119a424,24,44),(0x3a2624c6589267ab5435208,24,50),(0x1ca14cca0ca2c90ef93e6f8,25,25),(0x16067af8f6685aab659b2b34,25,55),(0xa9e7a170e7505361c83f1f2,25,56),(0x58e874844fbe6a3390d5a68,25,60),(0x2e617c977e45394a8d02e4,26,36),(0x2f6b5347d6c5bdf71da3b3d6,26,55),(0x4b4e1e039d9764874b5c18a,28,49),(0x1f05b16b3b7adc90bad1a398,29,35),(0x7025a1135739d7381db78,29,39),(0x2832b4eb0c0d654185091b28,29,44),(0x89972a6b67013f71a908ff6,29,46),(0x3a590ad3b3a1432430b0d2a,31,45),(0x2e6e48bfb0907f86a0a6e58c,32,36),(0x1a13bbe794d6f5bd7f08a8f8,32,49),(0x4176b57e4b2c07d2310a852,32,55),(0x1d8bfadfb697835a48306266,33,49),(0xbaaa8cfd04bce0161262d4,33,55),(0xe6f534091b127b495af7628,35,42),(0x382f13fd3e06d2576e60778,36,38),(0x22ba106c64c43d91ebfc734,36,39),(0x147de2be63f9c722aed9f7f,38,55),(0x1682db7d6fcb52b7679ff4,39,39),(0x65f24b980b3f58df517223,39,48),(0x25885349e5e49bf14bebed6,39,50),(0x14f53e95372ee02b9d8b32a,39,57),(0x320d26b599d93c5d6c0c8de,42,49),(0x138e04cca0b2b5ca6a6b02,42,51),(0xd47de8ce3538028ca7c4d8,43,43),(0x31a2359eba6dd6269b74a546,43,52),(0x5dcde001554470526b1c71c,45,48),(0xc8135cf1ad0cc823247f99c,46,46),(0x37e6141986a42673055681b8,47,49),(0x535ddec6337c10fd026baec0,47,50),(0x1a78e9f027e1b1fc0f685f40,50,52),(0xfb1eb5dbbb507e8b67f3e2,51,59),(0x2c1b07526c2967cc041f85c9,52,52),(0x1fc595a516f5332941690ce8,54,55),(0x23030a52c418cb5379ef79e4,54,56),(0x1f06196b04475adaf82c7487,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t14059 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14059

namespace W113Vega13.C00.N14061
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14061
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14061.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xe529cdd,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020304012d02]⟩,⟨2,0xa2f8f27,0x1001010111200,[.raw 2 0x1f7757f 6 0x13a02013902]⟩,⟨2,0x2127f34,0x1001210111000,[.raw 2 0x1f7757f 30 0xa3c019b3b14386e342d315a2f0129012701c8244c18081002a217013902]⟩,⟨2,0xf472586,0x120101011000,[.raw 2 0x37ddd7f 30 0x1310202c53601e130642d162a032901fa22501a321901aa16320d07cf15]⟩,⟨2,0xb6f1610,0x110210001111,[.raw 2 0x35f7f55 8 0x130020b04013802]⟩,⟨2,0x1f37196,0x110101000211,[.raw 2 0x35ddff5 6 0x13902013a02]⟩,⟨2,0x25d6433,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404013302]⟩,⟨2,0x1ff0d6a,0x111021000011,[.raw 2 0x357dff5 8 0x13302013a022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14061.length) := [(0x481e5,0,0),(0x90180,0,1),(0x900bb,0,2),(0x90287,0,3),(0x9017e,0,4),(0x9026a,0,5),(0x901f3,0,6),(0x9041a,0,7),(0x9028f,0,8),(0x902bf,0,9),(0x90491,0,10),(0x90182,0,11),(0x901e2,0,12),(0x47e5c,1,1),(0x90687,1,2),(0x90486,1,3),(0x90612,1,4),(0x90283,1,5),(0x8fff3,1,6),(0x904f6,1,7),(0x90162,1,8),(0x8ffa7,1,9),(0x902a1,1,10),(0x90064,1,11),(0x90020,1,12),(0x2763783e,1,55),(0x481bb,2,2),(0x90179,2,3),(0x90337,2,4),(0x90325,2,5),(0x906dd,2,6),(0x90017,2,7),(0x90467,2,8),(0x9037e,2,9),(0x8fe76,2,10),(0x905e5,2,11),(0x904d5,2,12),(0x48189,3,3),(0x90353,3,4),(0x9026d,3,5),(0x9047e,3,6),(0x901f0,3,7),(0x90462,3,8),(0x9020a,3,9),(0x900bd,3,10),(0x903ea,3,11),(0x9038c,3,12),(0x1c7b6f8d,3,16),(0xb18ad9bb,3,34),(0x4de1386ec,3,36),(0x1515517f7,3,50),(0x98b795de,3,55),(0x168722dde,3,59),(0x481c0,4,4),(0x901f1,4,5),(0x905a0,4,6),(0x900f8,4,7),(0x9047b,4,8),(0x90217,4,9),(0x8ffb9,4,10),(0x9051c,4,11),(0x903f0,4,12),(0x480fe,5,5),(0x9035d,5,6),(0x90272,5,7),(0x9011a,5,8),(0x9049b,5,9),(0x90379,5,10),(0x90281,5,11),(0x903b4,5,12),(0x47f80,6,6),(0x903de,6,7),(0x90194,6,8),(0x8ffc7,6,9),(0x90289,6,10),(0x9022c,6,11),(0x8ffae,6,12),(0x481aa,7,7),(0x90286,7,8),(0x90423,7,9),(0x9029b,7,10),(0x90426,7,11),(0x902aa,7,12),(0x480b8,8,8),(0x901b9,8,9),(0x9038f,8,10),(0x901b3,8,11),(0x90272,8,12),(0x4814e,9,9),(0x90490,9,10),(0x900cf,9,11),(0x90151,9,12),(0x482b1,10,10),(0x900ad,10,11),(0x9042d,10,12),(0x4819f,11,11),(0x900a4,11,12),(0xb280f323,11,35),(0x1f2813,11,39),(0x4810b,12,12),(0x1d46c4,13,39),(0x783fbb3,16,35),(0x116908ad,16,48),(0x4ca4fb4,16,57),(0x767c351,16,60),(0x484b5b6,17,49),(0xb47befa,17,59),(0x18e5e941,18,55),(0x3499802,18,59),(0xbb1a9,20,55),(0x69f9042,22,59),(0x40d4a68,23,59),(0x7b03f2d,24,34),(0x14a3450a,24,35),(0x12e57cc,24,44),(0x260b59e,24,49),(0x101e2720,24,59),(0x1793259c,25,34),(0x10047697,26,34),(0x1e8f0369,26,49),(0x10556298,29,35),(0x442f305,29,59),(0x1a8f176d,33,49),(0x1506f9a80,34,36),(0x155de864,34,48),(0x18b57347,34,53),(0x9df0759b,35,36),(0x211f36cf,35,50),(0x1192ad33,35,53),(0x18ad31e6,35,55),(0xad8d85bf,35,60),(0x2f238cf,36,39),(0x186afba8,36,47),(0x1e2091b9,36,48),(0x2bd38053,36,49),(0xfdc9a0a,36,54),(0x44e0d6e,36,56),(0x79eb1309,36,60),(0x17e86c2,39,44),(0xbca880,39,50),(0xe8e5ee,39,52),(0x3af8e80,39,54),(0xb5b5e5,39,55),(0x2f2fca,39,59),(0x11d685da,43,59),(0x75daa17,44,47),(0x363a165a,44,48),(0x254afe3b,44,49),(0x19386880,44,54),(0x45767530,44,56),(0x15051d3f,45,60),(0x75ad6b,46,49),(0xaf49279,46,55),(0x3228a3cb,48,52),(0x30d04467,49,49),(0x148470c1,49,53),(0x210c81c1,49,55),(0x69265c8e,49,56),(0x4628a596,50,56),(0xe2c012e,52,59),(0x214672df,52,60),(0x521f8298,54,55),(0x37b922e7,54,59),(0x1ba8f79e,55,56),(0x112fc294,55,59),(0x74f3ea,56,56),(0x11b1bc9a,56,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x94216,![7,11,-27,40,29,-29,-4,-3,22,-37,6,1,-6]),(0xe5866,![16,25,3,16,-3,-18,-1,31,-30,3,-9,40,-35]),(0x9871d,![25,-16,-30,-9,-30,-6,-14,18,-19,23,40,-23,-1]),(0x59b60,![3,36,-30,-13,-20,-10,40,-16,8,26,-9,17,27]),(0xd16a8,![8,40,1,10,-1,-4,-5,0,-4,-3,-4,31,-14]),(0xa70f2,![16,-10,3,10,-11,-26,-9,22,-40,18,26,-4,-11]),(0x496fc,![22,14,0,-40,-37,25,0,4,-4,30,-9,-4,10])]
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
theorem conclusion : AffineWireTree.Solves t14061 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14061

namespace W113Vega13.C00.N14062
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14062
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14062.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x214237d430aae8bae281d4,0x110101020011,[.raw 2 0x35ddff5 25 0x23c013901370131012d012b06240223021d02010515013a02]⟩,⟨2,0xbb44f456f62ba21f05fd4c,0x1001010111002,[.raw 2 0x1f7757f 24 0x3c3c1e3b1e373c341e303c2f01280a1a0c19019113013902]⟩,⟨2,0xdb5eef9b1f5f7f2c99aa7c,0x1001010111200,[.raw 2 0x1f7757f 6 0x13a02013902]⟩,⟨2,0x5806ea1c4ce67c05ad899c,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13802012d020304]⟩,⟨2,0x17a5110955362758d327006,0x120101010011,[.raw 2 0x37dddf5 27 0x23c013901370131012d012b06240223021d020105150132020304]⟩,⟨2,0x3ab887c6f23c2b1c18872e,0x1001101210000,[.raw 2 0x1f5ddff 27 0x13802143b3c3705314130502d052c0127322350220620061e6417]⟩,⟨2,0x6d2d3fc50694d48c9f27a2,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013802]⟩,⟨2,0x6432281c6934834a695b70,0x1000102111100,[.raw 2 0x1fdf55f 12 0x13c01390138020308013302]⟩,⟨2,0x10f0b1a07b9406bcb89ae0,0x120101011001,[.raw 2 0x37ddd7d 27 0x1e3c3c391e371e345a311e301e2f01280a210c1973150132020104]⟩,⟨2,0x387a6bf0de3ae3a817ceb0,0x110101000211,[.raw 2 0x35ddff5 6 0x13902013a02]⟩,⟨2,0x45dd9e866044985de8c91a,0x110010201111,[.raw 2 0x35f7f55 27 0x143b3c3705314130502d052c0127322350220620061e6417013802]⟩,⟨2,0x7274885598e82920b4e046,0x110210001111,[.raw 2 0x35f7f55 8 0x130020b04013802]⟩,⟨2,0x1b535a61445d466c570f9c,0x10110001112,[.raw 2 0x3dd7f57 25 0x13002053c0f390f381e370a34052e0a2c0a230619040e2815]⟩,⟨2,0x9f94c4e4882ed4cd552e2,0x120101011000,[.raw 2 0x37ddd7f 30 0x1310202c53601e130642d162a032901fa22501a321901aa16320d07cf15]⟩,⟨2,0x42a7c29c2f5bd9e4624090,0x110101021000,[.raw 2 0x35ddf7f 21 0x13102053c05390a22021d021a02190218020e0a11]⟩,⟨2,0x1199b2eab873b829cea434,0x1021010100111,[.raw 2 0x1f777d5 30 0x2c53601e130642d162a032901fa22501a321901aa16320d07cf15013102]⟩,⟨2,0x1bf26eb47377878e246abe,0x1101001110002,[.raw 2 0x177d5ff 25 0x53c0f390f381e370a34052e0a2c0a230619040e2815013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14062.length) := [(0x6544f839c331ac994b7d2,1,39),(0x73ebe85122cf83ac37b3888,3,16),(0xb06401d0afec0e501a36dc,13,35),(0x2507e8ec61f8442b3d683e0,13,55),(0x20ce2b4f9e0ef10d38bf476,13,57),(0x1c00edf778d4540edbf644,14,35),(0x2c746843764739fcc8f13c0,14,57),(0xdceb9e18dad92f9478646c,14,59),(0x80f29625cbf3ae21a9a4a4,16,22),(0xbe267ed04ec5161c6c8a98,16,35),(0xc3db176452e95287c12bfa,16,48),(0x1d1ec2e990c5429732e935a,16,57),(0xa12128138a933d125d29e,17,44),(0x12ab79cfa517a54e152fd60,18,34),(0x1217186d711ea9fd8d431de,18,49),(0xec74f3bb9d9344b7f2b028,18,59),(0x278ab1fbcff38bf125a989c,18,60),(0x210bb7b5ac20b365a0c9d90,19,35),(0xa7847b5c638e514f6f9726,19,54),(0x10673d9ad998b6566ac08da,19,55),(0x18f563e5b6860d2bc847e38,20,52),(0x1d6028e7a5adf4aa64584be,20,60),(0xb947f275acefc634a6756,21,55),(0xe4989a89984db5f8f2c624,22,36),(0x1634ff7767fdef954d8a47c,22,52),(0x11eead9826e61f3e3f0f448,22,59),(0x1a94afb04a4d0695b021a00,22,60),(0x16416f91b80bbb87c9b6cfa,23,49),(0x177faa7398a15d1f4dd4e5a,23,52),(0x1c6d52cea2a204619185fe,24,39),(0x11d609e1a3b9b18a40e44d8,24,44),(0x5fb6a65e31ad8b68789702,24,56),(0xdeee0551731c57e22b31f6,24,60),(0x46e316c8f8cbc911f73778,25,43),(0x8f1d754c97c5e906e3ff2e,25,51),(0x32638977fb6c04a1e15808,26,35),(0xf6d8e497f49b2a9d3b8ef0,26,52),(0x101dfdee847bbf05bb7a874,26,55),(0xd5d1dd5d5f9b58991fae62,26,59),(0xf2201885d10e1c4a21fc4a,26,60),(0x52b4e058ebf1e57ea40704,27,52),(0xab82983a4ab27b512127d8,28,34),(0xfdb44c656acb7b32a4e154,29,44),(0xce347214a170aff3407e0c,29,49),(0x674f480b96b28fb5183cb8,29,52),(0x2057d2d73b8ec1df6179b0,30,48),(0x864647eded5363859cdbb0,31,35),(0x11f948a1cb51075a1b4ef46,31,60),(0x1e8c4b234d1845b99fe5fe8,32,36),(0xe9c3c86463dc3fadfaa5fc,32,55),(0x3d42272296b72dd6f3816,33,44),(0x12be2bd5e8ed0175bc998b4,33,49),(0x41deafd31a74e45ef7e336,33,57),(0x18b2cfd2d8d9df2da7b9daa,33,60),(0xf414905e5b4a0b830effc,34,39),(0x366bf68341ff2aeff9d273c,34,47),(0x1715cbbc2c7f8a7f46a130,35,42),(0x7b8bff8952c990f9794d34,35,53),(0x2de2a33130034b96564cd5,38,49),(0x15270f10b28ea951b3ee43,38,55),(0xcdb41d8ffb7e002492ad,39,39),(0xc7b37226859f470919cf6,39,44),(0x5b181e44f27b4756f2afc1,39,50),(0x1c35b66a34afb63f4ba1ad,39,57),(0x77f319266ec0b4a9bf905,40,49),(0x3557b788b1024c71ddb9c,41,55),(0x66e0ed35fef6294e06ed34,43,43),(0x390064248c4e7f3e0225718,47,50),(0x40432d1fa191270b1cb5184,48,52),(0x2aaaeb114930646c50bb00,48,60),(0x313689067dc754420ce4da2,51,51),(0x194a80671c0bea6a8b6339b,54,55),(0xd13035301ec8313fbc776c,54,56),(0x4436bd10102e408df39df1,55,55),(0x507f8b96c6d2d21e465d80a,56,56)]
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
theorem conclusion : AffineWireTree.Solves t14062 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14062

namespace W113Vega13.C00.N14063
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14063
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14063.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,98548,0x1001010121000,[.raw 2 0x1f7777f 29 0x139023c361930232d552c022a01be244421261d181a0e0e140d028917]⟩,⟨2,0x2ec17,0x1001020111000,[.raw 2 0x1f7f57f 21 0x139021930052d192c012a0a240a1f021b0a0d3c11]⟩,⟨2,0x1df93,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020304012d02]⟩,⟨2,23124,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,28209,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013802]⟩,⟨2,0x33567,0x110210001111,[.raw 2 0x35f7f55 8 0x130020b04013802]⟩,⟨2,31825,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,37089,0x120101011001,[.raw 2 0x37ddd7d 10 0x1310200040132020104]⟩,⟨2,0x38f14,0x120101011000,[.raw 2 0x37ddd7f 30 0x1310202c53601e130642d162a032901fa22501a321901aa16320d07cf15]⟩,⟨2,17370,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1390130012c020c08013302]⟩,⟨2,6036,0x110010201111,[.raw 2 0x35f7f55 29 0x5392d3714313230412d052c012732235022061e061a0a015519013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14063.length) := [(3800,0,0),(7187,0,1),(6955,0,2),(6986,0,3),(6867,0,4),(7608,0,5),(7289,0,6),(7352,0,7),(7375,0,8),(7428,0,9),(7438,0,10),(7283,0,11),(7363,0,12),(3617,1,1),(7268,1,2),(7549,1,3),(7629,1,4),(7046,1,5),(7308,1,6),(7309,1,7),(7242,1,8),(7174,1,9),(7259,1,10),(7084,1,11),(7400,1,12),(0x32211,1,14),(52976,1,17),(0x56ff6,1,29),(0x4526f3,1,36),(40989,1,42),(0xc0c5b,1,44),(0x7415c,1,49),(0xd56a1,1,50),(0x25c83,1,52),(0x2b210,1,54),(0x1889ec,1,55),(0x6edcd,1,56),(3619,2,2),(8084,2,3),(8200,2,4),(6433,2,5),(7309,2,6),(7462,2,7),(7060,2,8),(6908,2,9),(7297,2,10),(6686,2,11),(7635,2,12),(3561,3,3),(7403,3,4),(7524,3,5),(7401,3,6),(6924,3,7),(7354,3,8),(7517,3,9),(6899,3,10),(7824,3,11),(6899,3,12),(0x2144bb,3,16),(0x492eed,3,34),(0xbce53a,3,36),(0x1888ab,3,54),(0x6b1b6c,3,57),(4052,4,4),(7121,4,5),(7348,4,6),(6909,4,7),(7174,4,8),(7297,4,9),(6819,4,10),(7558,4,11),(7016,4,12),(3469,5,5),(7240,5,6),(7738,5,7),(7228,5,8),(7066,5,9),(7737,5,10),(6712,5,11),(7719,5,12),(3640,6,6),(7299,6,7),(7276,6,8),(7253,6,9),(7300,6,10),(7275,6,11),(7304,6,12),(3581,7,7),(7407,7,8),(7517,7,9),(7214,7,10),(7675,7,11),(7083,7,12),(3658,8,8),(7252,8,9),(7425,8,10),(7172,8,11),(7402,8,12),(3568,9,9),(7502,9,10),(6973,9,11),(7504,9,12),(3650,10,10),(7573,10,11),(7141,10,12),(3298,11,11),(7764,11,12),(0x212e06,11,35),(0x26ed42,11,48),(0xf5018,11,55),(3480,12,12),(0x1b624,12,29),(0x30f7c,13,55),(0x257f2,14,35),(29752,14,39),(0x33996,14,55),(0x59674,16,48),(0x1eda0,16,56),(10973,17,49),(8080,19,39),(46069,19,54),(8307,22,52),(69160,24,49),(69029,25,34),(16,25,39),(0x45d34,26,49),(62247,29,33),(0x330c8,29,35),(6429,29,39),(5950,29,43),(0x3f0f7,29,45),(0x4e59e,29,55),(0x56752,33,49),(0x1f9007,34,35),(44246,34,39),(0x6d4c6,34,44),(0x52cac,34,47),(0x1f063d,34,48),(0x20c877,34,56),(0x33121,35,36),(0x10e5c6,35,53),(33531,36,39),(0x6ee61,36,54),(0x15c3cb,36,55),(0x3ad17,36,56),(54622,39,44),(26166,39,45),(60028,39,54),(0x55094,43,52),(0x21de4,44,44),(0x4fc5b,44,47),(0x9548e,44,49),(34682,44,54),(0xd6e01,44,55),(0x1ffff,44,56),(0xe1abc,45,48),(40076,45,55),(0x8f413,46,55),(0x8f251,48,52),(3310,48,57),(0xa011d,49,49),(0x3329b,49,53),(88210,49,54),(0x13a8ac,49,56),(0xd471f,54,55),(0xb6259,54,56),(0x6d671,55,55),(0x43aeb,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1485,![22,-9,-30,-19,-40,18,-2,11,6,6,17,-1,5]),(214,![3,-11,-36,30,15,-34,-2,22,-8,-19,18,-40,27]),(2183,![29,40,5,14,-8,-12,-18,12,-21,-3,6,13,-10])]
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
theorem conclusion : AffineWireTree.Solves t14063 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14063

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve14063 : AffineWireTree.Solves t14063 goal := N14063.conclusion
theorem solve14062 : AffineWireTree.Solves t14062 goal := N14062.conclusion
theorem solve14061 : AffineWireTree.Solves t14061 goal := N14061.conclusion
theorem solve14060 : AffineWireTree.Solves t14060 goal := AffineWireTree.combine t14060 l14060 goal solve14061 solve14062
theorem solve14059 : AffineWireTree.Solves t14059 goal := N14059.conclusion
theorem solve14058 : AffineWireTree.Solves t14058 goal := N14058.conclusion
theorem solve14057 : AffineWireTree.Solves t14057 goal := AffineWireTree.combine t14057 l14057 goal solve14058 solve14059
theorem solve14056 : AffineWireTree.Solves t14056 goal := AffineWireTree.combine t14056 l14056 goal solve14057 solve14060
theorem solve14055 : AffineWireTree.Solves t14055 goal := N14055.conclusion
theorem solve14054 : AffineWireTree.Solves t14054 goal := AffineWireTree.combine t14054 l14054 goal solve14055 solve14056
theorem solve14053 : AffineWireTree.Solves t14053 goal := AffineWireTree.combine t14053 l14053 goal solve14054 solve14063
theorem solve14052 : AffineWireTree.Solves t14052 goal := N14052.conclusion
theorem solve14051 : AffineWireTree.Solves t14051 goal := N14051.conclusion
theorem solve14050 : AffineWireTree.Solves t14050 goal := AffineWireTree.combine t14050 l14050 goal solve14051 solve14052
theorem solve14049 : AffineWireTree.Solves t14049 goal := N14049.conclusion
theorem solve14048 : AffineWireTree.Solves t14048 goal := AffineWireTree.combine t14048 l14048 goal solve14049 solve14050
theorem solve14047 : AffineWireTree.Solves t14047 goal := AffineWireTree.combine t14047 l14047 goal solve14048 solve14053
theorem solve14046 : AffineWireTree.Solves t14046 goal := N14046.conclusion
theorem solve14045 : AffineWireTree.Solves t14045 goal := N14045.conclusion
theorem solve14044 : AffineWireTree.Solves t14044 goal := AffineWireTree.combine t14044 l14044 goal solve14045 solve14046
theorem solve14043 : AffineWireTree.Solves t14043 goal := N14043.conclusion
theorem solve14042 : AffineWireTree.Solves t14042 goal := N14042.conclusion
theorem solve14041 : AffineWireTree.Solves t14041 goal := AffineWireTree.combine t14041 l14041 goal solve14042 solve14043
theorem solve14040 : AffineWireTree.Solves t14040 goal := N14040.conclusion
theorem solve14039 : AffineWireTree.Solves t14039 goal := N14039.conclusion
theorem solve14038 : AffineWireTree.Solves t14038 goal := AffineWireTree.combine t14038 l14038 goal solve14039 solve14040
theorem solve14037 : AffineWireTree.Solves t14037 goal := N14037.conclusion
theorem solve14036 : AffineWireTree.Solves t14036 goal := N14036.conclusion
theorem solve14035 : AffineWireTree.Solves t14035 goal := N14035.conclusion
theorem solve14034 : AffineWireTree.Solves t14034 goal := AffineWireTree.combine t14034 l14034 goal solve14035 solve14036
theorem solve14033 : AffineWireTree.Solves t14033 goal := N14033.conclusion
theorem solve14032 : AffineWireTree.Solves t14032 goal := AffineWireTree.combine t14032 l14032 goal solve14033 solve14034
theorem solve14031 : AffineWireTree.Solves t14031 goal := AffineWireTree.combine t14031 l14031 goal solve14032 solve14037
theorem solve14030 : AffineWireTree.Solves t14030 goal := AffineWireTree.combine t14030 l14030 goal solve14031 solve14038
theorem solve14029 : AffineWireTree.Solves t14029 goal := AffineWireTree.combine t14029 l14029 goal solve14030 solve14041
theorem solve14028 : AffineWireTree.Solves t14028 goal := N14028.conclusion
theorem solve14027 : AffineWireTree.Solves t14027 goal := N14027.conclusion
theorem solve14026 : AffineWireTree.Solves t14026 goal := N14026.conclusion
theorem solve14025 : AffineWireTree.Solves t14025 goal := N14025.conclusion
theorem solve14024 : AffineWireTree.Solves t14024 goal := AffineWireTree.combine t14024 l14024 goal solve14025 solve14026
theorem solve14023 : AffineWireTree.Solves t14023 goal := N14023.conclusion
theorem solve14022 : AffineWireTree.Solves t14022 goal := AffineWireTree.combine t14022 l14022 goal solve14023 solve14024
theorem solve14021 : AffineWireTree.Solves t14021 goal := AffineWireTree.combine t14021 l14021 goal solve14022 solve14027
theorem solve14020 : AffineWireTree.Solves t14020 goal := N14020.conclusion
theorem solve14019 : AffineWireTree.Solves t14019 goal := AffineWireTree.combine t14019 l14019 goal solve14020 solve14021
theorem solve14018 : AffineWireTree.Solves t14018 goal := AffineWireTree.combine t14018 l14018 goal solve14019 solve14028
theorem solve14017 : AffineWireTree.Solves t14017 goal := AffineWireTree.combine t14017 l14017 goal solve14018 solve14029
theorem solve14016 : AffineWireTree.Solves t14016 goal := AffineWireTree.combine t14016 l14016 goal solve14017 solve14044
theorem solve14015 : AffineWireTree.Solves t14015 goal := N14015.conclusion
theorem solve14014 : AffineWireTree.Solves t14014 goal := N14014.conclusion
theorem solve14013 : AffineWireTree.Solves t14013 goal := AffineWireTree.combine t14013 l14013 goal solve14014 solve14015
theorem solve14012 : AffineWireTree.Solves t14012 goal := AffineWireTree.combine t14012 l14012 goal solve14013 solve14016
theorem solve14011 : AffineWireTree.Solves t14011 goal := N14011.conclusion
theorem solve14010 : AffineWireTree.Solves t14010 goal := N14010.conclusion
theorem solve14009 : AffineWireTree.Solves t14009 goal := N14009.conclusion
theorem solve14008 : AffineWireTree.Solves t14008 goal := AffineWireTree.combine t14008 l14008 goal solve14009 solve14010
theorem solve14007 : AffineWireTree.Solves t14007 goal := N14007.conclusion
theorem solve14006 : AffineWireTree.Solves t14006 goal := AffineWireTree.combine t14006 l14006 goal solve14007 solve14008
theorem solve14005 : AffineWireTree.Solves t14005 goal := N14005.conclusion
theorem solve14004 : AffineWireTree.Solves t14004 goal := N14004.conclusion
theorem solve14003 : AffineWireTree.Solves t14003 goal := AffineWireTree.combine t14003 l14003 goal solve14004 solve14005
theorem solve14002 : AffineWireTree.Solves t14002 goal := AffineWireTree.combine t14002 l14002 goal solve14003 solve14006
theorem solve14001 : AffineWireTree.Solves t14001 goal := N14001.conclusion
theorem solve14000 : AffineWireTree.Solves t14000 goal := AffineWireTree.combine t14000 l14000 goal solve14001 solve14002
theorem solve13999 : AffineWireTree.Solves t13999 goal := N13999.conclusion
theorem solve13998 : AffineWireTree.Solves t13998 goal := N13998.conclusion
theorem solve13997 : AffineWireTree.Solves t13997 goal := AffineWireTree.combine t13997 l13997 goal solve13998 solve13999
theorem solve13996 : AffineWireTree.Solves t13996 goal := AffineWireTree.combine t13996 l13996 goal solve13997 solve14000
theorem solve13995 : AffineWireTree.Solves t13995 goal := N13995.conclusion
theorem solve13994 : AffineWireTree.Solves t13994 goal := N13994.conclusion
theorem solve13993 : AffineWireTree.Solves t13993 goal := AffineWireTree.combine t13993 l13993 goal solve13994 solve13995
theorem solve13992 : AffineWireTree.Solves t13992 goal := N13992.conclusion
theorem solve13991 : AffineWireTree.Solves t13991 goal := AffineWireTree.combine t13991 l13991 goal solve13992 solve13993
theorem solve13990 : AffineWireTree.Solves t13990 goal := AffineWireTree.combine t13990 l13990 goal solve13991 solve13996
theorem solve13989 : AffineWireTree.Solves t13989 goal := AffineWireTree.combine t13989 l13989 goal solve13990 solve14011
theorem solve13988 : AffineWireTree.Solves t13988 goal := AffineWireTree.combine t13988 l13988 goal solve13989 solve14012
theorem solve13987 : AffineWireTree.Solves t13987 goal := AffineWireTree.combine t13987 l13987 goal solve13988 solve14047
theorem solve13986 : AffineWireTree.Solves t13986 goal := N13986.conclusion
theorem solve13985 : AffineWireTree.Solves t13985 goal := N13985.conclusion
theorem solve13984 : AffineWireTree.Solves t13984 goal := N13984.conclusion
theorem solve13983 : AffineWireTree.Solves t13983 goal := AffineWireTree.combine t13983 l13983 goal solve13984 solve13985
theorem solve13982 : AffineWireTree.Solves t13982 goal := AffineWireTree.combine t13982 l13982 goal solve13983 solve13986
theorem solve13981 : AffineWireTree.Solves t13981 goal := N13981.conclusion
theorem solve13980 : AffineWireTree.Solves t13980 goal := AffineWireTree.combine t13980 l13980 goal solve13981 solve13982
theorem solve13979 : AffineWireTree.Solves t13979 goal := N13979.conclusion
theorem solve13978 : AffineWireTree.Solves t13978 goal := N13978.conclusion
theorem solve13977 : AffineWireTree.Solves t13977 goal := AffineWireTree.combine t13977 l13977 goal solve13978 solve13979
theorem solve13976 : AffineWireTree.Solves t13976 goal := N13976.conclusion
theorem solve13975 : AffineWireTree.Solves t13975 goal := AffineWireTree.combine t13975 l13975 goal solve13976 solve13977
theorem solve13974 : AffineWireTree.Solves t13974 goal := AffineWireTree.combine t13974 l13974 goal solve13975 solve13980
theorem solve13973 : AffineWireTree.Solves t13973 goal := N13973.conclusion
theorem solve13972 : AffineWireTree.Solves t13972 goal := N13972.conclusion
theorem solve13971 : AffineWireTree.Solves t13971 goal := AffineWireTree.combine t13971 l13971 goal solve13972 solve13973
theorem solve13970 : AffineWireTree.Solves t13970 goal := N13970.conclusion
theorem solve13969 : AffineWireTree.Solves t13969 goal := N13969.conclusion
theorem solve13968 : AffineWireTree.Solves t13968 goal := N13968.conclusion
theorem solve13967 : AffineWireTree.Solves t13967 goal := AffineWireTree.combine t13967 l13967 goal solve13968 solve13969
theorem solve13966 : AffineWireTree.Solves t13966 goal := N13966.conclusion
theorem solve13965 : AffineWireTree.Solves t13965 goal := N13965.conclusion
theorem solve13964 : AffineWireTree.Solves t13964 goal := AffineWireTree.combine t13964 l13964 goal solve13965 solve13966
theorem solve13963 : AffineWireTree.Solves t13963 goal := AffineWireTree.combine t13963 l13963 goal solve13964 solve13967
theorem solve13962 : AffineWireTree.Solves t13962 goal := N13962.conclusion
theorem solve13961 : AffineWireTree.Solves t13961 goal := AffineWireTree.combine t13961 l13961 goal solve13962 solve13963
theorem solve13960 : AffineWireTree.Solves t13960 goal := AffineWireTree.combine t13960 l13960 goal solve13961 solve13970
theorem solve13959 : AffineWireTree.Solves t13959 goal := N13959.conclusion
theorem solve13958 : AffineWireTree.Solves t13958 goal := AffineWireTree.combine t13958 l13958 goal solve13959 solve13960
theorem solve13957 : AffineWireTree.Solves t13957 goal := AffineWireTree.combine t13957 l13957 goal solve13958 solve13971
theorem solve13956 : AffineWireTree.Solves t13956 goal := AffineWireTree.combine t13956 l13956 goal solve13957 solve13974
theorem solve13955 : AffineWireTree.Solves t13955 goal := AffineWireTree.combine t13955 l13955 goal solve13956 solve13987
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
    have v13955 : Valid t13955 x := by
      refine push_valid 38 t13891 ⟨negLinear l13891, true⟩ x v13891 ?_
      change 0 < evalLinear (negLinear l13891) x
      rw [evalLinear_neg, e13891]
      exact neg_pos.mpr (hneg 1378 (by decide))
    exact solve13955 x (fun j => hw.nonneg _) (weights_mass w hw) v13955
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := W113Vega13.PhysicalCase.solution
