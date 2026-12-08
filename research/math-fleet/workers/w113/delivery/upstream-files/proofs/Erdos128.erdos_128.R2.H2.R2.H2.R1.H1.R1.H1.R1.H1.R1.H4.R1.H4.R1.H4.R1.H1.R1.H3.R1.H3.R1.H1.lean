import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
def t15749 := AffineClosure.positive t15748 l15748
def l15749 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t15750 := AffineClosure.positive t15749 l15749
def l15750 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t16282 := AffineClosure.negative t15750 l15750
def l16282 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t16283 := AffineClosure.positive t16282 l16282
def l16283 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t16829 := AffineClosure.negative t16283 l16283
def l16829 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,-1]
def t16830 := AffineClosure.positive t16829 l16829
def l16830 : Linear 13 := ![1,-1,1,1,-1,1,1,-1,1,1,-1,-1,-1]
def t16831 := AffineClosure.positive t16830 l16830
def l16831 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t16832 := AffineClosure.positive t16831 l16831
def l16832 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t16833 := AffineClosure.positive t16832 l16832
def t16834 := AffineClosure.negative t16832 l16832
def l16834 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t16835 := AffineClosure.positive t16834 l16834
def l16835 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t16836 := AffineClosure.positive t16835 l16835
def t16837 := AffineClosure.negative t16835 l16835
def l16837 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,1,1,-1,-1,1]
def t16838 := AffineClosure.positive t16837 l16837
def l16838 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t16839 := AffineClosure.positive t16838 l16838
def l16839 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t16840 := AffineClosure.positive t16839 l16839
def t16841 := AffineClosure.negative t16839 l16839
def t16842 := AffineClosure.negative t16838 l16838
def l16842 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t16843 := AffineClosure.positive t16842 l16842
def t16844 := AffineClosure.negative t16842 l16842
def l16844 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,-1]
def t16845 := AffineClosure.positive t16844 l16844
def l16845 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t16846 := AffineClosure.positive t16845 l16845
def l16846 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t16847 := AffineClosure.positive t16846 l16846
def t16848 := AffineClosure.negative t16846 l16846
def l16848 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,1]
def t16849 := AffineClosure.positive t16848 l16848
def t16850 := AffineClosure.negative t16848 l16848
def t16851 := AffineClosure.negative t16845 l16845
def l16851 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t16852 := AffineClosure.positive t16851 l16851
def t16853 := AffineClosure.negative t16851 l16851
def l16853 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t16854 := AffineClosure.positive t16853 l16853
def t16855 := AffineClosure.negative t16853 l16853
def l16855 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,1]
def t16856 := AffineClosure.positive t16855 l16855
def t16857 := AffineClosure.negative t16855 l16855
def t16858 := AffineClosure.negative t16844 l16844
def l16858 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t16859 := AffineClosure.positive t16858 l16858
def t16860 := AffineClosure.negative t16858 l16858
def t16861 := AffineClosure.negative t16837 l16837
def l16861 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t16862 := AffineClosure.positive t16861 l16861
def t16863 := AffineClosure.negative t16861 l16861
def t16864 := AffineClosure.negative t16834 l16834
def l16864 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t16865 := AffineClosure.positive t16864 l16864
def l16865 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t16866 := AffineClosure.positive t16865 l16865
def t16867 := AffineClosure.negative t16865 l16865
def t16868 := AffineClosure.negative t16864 l16864
def l16868 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t16869 := AffineClosure.positive t16868 l16868
def l16869 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t16870 := AffineClosure.positive t16869 l16869
def t16871 := AffineClosure.negative t16869 l16869
def t16872 := AffineClosure.negative t16868 l16868
def l16872 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t16873 := AffineClosure.positive t16872 l16872
def l16873 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,1]
def t16874 := AffineClosure.positive t16873 l16873
def t16875 := AffineClosure.negative t16873 l16873
def l16875 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t16876 := AffineClosure.positive t16875 l16875
def l16876 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t16877 := AffineClosure.positive t16876 l16876
def t16878 := AffineClosure.negative t16876 l16876
def t16879 := AffineClosure.negative t16875 l16875
def l16879 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t16880 := AffineClosure.positive t16879 l16879
def l16880 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,1,1]
def t16881 := AffineClosure.positive t16880 l16880
def t16882 := AffineClosure.negative t16880 l16880
def l16882 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t16883 := AffineClosure.positive t16882 l16882
def t16884 := AffineClosure.negative t16882 l16882
def t16885 := AffineClosure.negative t16879 l16879
def t16886 := AffineClosure.negative t16872 l16872
end W113Vega13.C00

namespace W113Vega13.C00.N16833
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16833
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16833.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1c4c3721d7aa1b1f19b90,0x101001020011,[.raw 2 0x377dff5 23 0x137020a360a330a32052f0a24061804160214080f1913]⟩,⟨2,0x111f68113d7713d4f1478,0x101001010021,[.raw 2 0x377ddfd 21 0x137020536053305320a2402180216021404100f11]⟩,⟨2,0xad3f8847d97da3d23888,0x110101020001,[.raw 2 0x35ddffd 23 0x12f020a3705360533053205300a23061804100a030a13]⟩,⟨2,0x11dcc89a320b45f020c78,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x4b056015f1d1e263a6c,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201330130012e020308]⟩,⟨2,0x7ace9da22788936387e8,0x110101011002,[.raw 2 0x35ddd7f 12 0x12f02030401330130012e06]⟩,⟨2,0xcdd8fb97dad55b375898,0x101101210000,[.raw 2 0x375ddff 14 0x13102013601330130022202030a]⟩,⟨2,0x9f857780d690495c2588,0x102101110000,[.raw 2 0x37dd5ff 8 0x131020130020304]⟩,⟨2,0x19eeb1a4e30cb78addb4,0x102101111000,[.raw 2 0x37dd57f 8 0x131020304013002]⟩,⟨2,0x1133e1d49d793adb1fe28,0x10012000111,[.raw 2 0x3df7fd5 28 0x1360232376433193219300327022632220a1d14181e12320301af17]⟩,⟨2,0x8082939f3ce8b2398c4,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16833.length) := [(0x445f10d736c03d83cdcb0,0,16),(0x69c63683eb5af682f1a0,3,15),(0x29f7cac910877907dc000,3,26),(0x4f5c082c658185d66f3b0,3,31),(0x2bfffc0663f5c3389b7c,3,38),(0xd41fdefb38646860d05a,3,40),(0x3629ba7b41ed7041cf64,3,42),(0x95ed8a8d708086edd010,11,25),(0x7f66e57863fc5d40f1148,11,54),(0x483a32f63f36c9dad640,13,48),(0x1254ee2e9b6e36ad66794,13,55),(0xf91f9c724f92101a4e00,14,24),(0x4df190c8b937484a1d30,15,31),(0x4af6c546b8404376e808,15,45),(0x25335980ce069fbadfc8,15,46),(0x4a02182cce307c9c80fe0,15,47),(0x1689781371ca75bfa44b0,15,54),(0x815fb4fb6607400cfac8,16,18),(0xe10fae9f719eb30a1d8,16,31),(0x1b27544a3f5968fea5df8,16,36),(0x2dea8de6aae51f5900ee8,16,46),(0x269c561c1c503fad0418,16,53),(0x2a6cc7223af3f67372e20,18,36),(0x252dea4eaf1a57438f670,18,51),(0xc8f72c62c440eff0ed64,23,55),(0x874e74bfee74c3018228,24,24),(0x16a1d441093f7822ba30,24,25),(0x591fdeeef9fad940d390,24,26),(0x13053e49d77442858754,24,38),(0x32d0359d4c919623eb8a,24,40),(0xecf878b03f613e43dddc,24,46),(0xa27ccac50b5dd97cd520,24,50),(0x1d693633c25497bbcd0c8,24,53),(0x1103ab8ccd543a01e0e44,24,54),(0x1166036852522b5e44d5c,24,55),(0x890bbbd93ce773747c5c,25,46),(0x44f64d92e6ef9dc9b2cc4,25,48),(0x50669b94048135f77e81c,25,55),(0xff6889b878d30a03d6c0,26,46),(0x19afb1664b5620e4f1b58,27,36),(0x21b4fc18f5410c4ce737c,27,51),(0x49189e2ffcf28431fb354,27,54),(0x243dad0603778dbb4f28,28,54),(0x10f5afdea4ab82c940b60,29,51),(0x1463461ba0cc561ddd950,29,55),(0xaad76fefa1f702d6919c,30,47),(0x17d44e44d2377152e7df0,31,50),(0x14275ecf70f62a994d870,31,55),(0x130cc99a064b1da26d058,32,46),(0x2625c7dbebf8420bf06d8,32,47),(0xaaf74e3efacd24eed7b8,32,53),(0x41561db49f89b9b499b8c,33,55),(0x122d13d0bc29f05447f6a,34,40),(0xc5acb723d414bf54964c,34,46),(0x38906135ec5acb59fab60,34,53),(0x5ffe4e820e9e7af379aa0,34,54),(0xdca2e7edec7eb09f6a20,36,39),(0xb2fd59f968129ec1cdda,36,40),(0x5f7298e979e99548ef20,36,42),(0x10b11440d7c7405fec5e,38,47),(0xddc23aa119f9718678a,38,54),(0x303aeb6c787e02381a6,39,39),(0x30fc8e5eb42345d273aa,39,50),(0x1131c830cafef493d63c,39,51),(0x2fadc0dca4c061868742,39,55),(0x81d19e683df9be2e2372,40,43),(0x20a04b791c110acefc4a,40,47),(0x4015295633a4627eda47,40,48),(0x370154389a04820488d3,40,50),(0x5371c3d4d13527187d2a,40,51),(0x64384068bb96315d8590,40,54),(0x4d015148f2467140f6ea,41,55),(0x4831c2d02c097d6375eea,43,48),(0x49972f506ca13c53dcde,46,50),(0x179ca7e3676dd9cd76140,46,54),(0x4d4333dcd46aae97af1c4,47,52),(0x8312cfe78da4357d2c876,48,54),(0x11be1fc1b1d6d83c18620,49,49),(0x1388fea5648b7e40a4fc6,49,53),(0xd61173103d2b8ca3ea5ac,50,53),(0x37723b322cb121528eee6,51,55)]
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
theorem conclusion : AffineWireTree.Solves t16833 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16833

namespace W113Vega13.C00.N16836
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16836
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16836.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x7673e2e,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x170b84f2,0x2101001010011,[.raw 2 0x377ddf5 6 0x13902013702]⟩,⟨2,0x9468675,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x4bc91b,0x201101110000,[.raw 2 0x3f5d5ff 6 0x13102013802]⟩,⟨2,0x129b0a7,0x11001020011,[.raw 2 0x3d7dff5 23 0x132020a3805340a33052f052e052c06180210020f1413]⟩,⟨2,0x1045dd59,0x1210010001111,[.raw 2 0x1df7f55 6 0x13802013102]⟩,⟨2,0x1ba0b8,0x1101102111000,[.raw 2 0x175f57f 30 0x32394b33193219310228032732220a1d14180a121411640301c819013602]⟩,⟨2,0xc7f40c,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0x142948b,0x10012000111,[.raw 2 0x3df7fd5 30 0x1360232394b33193219310228032732220a1d14180a121411640301c819]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16836.length) := [(0x5452d,0,0),(0xa8a2e,0,1),(0xa8c03,0,2),(0xa8aa5,0,3),(0xa8a86,0,4),(0xa8b6d,0,5),(0xa8a97,0,6),(0xa8a61,0,7),(0xa8716,0,8),(0xa8a5f,0,9),(0xa8920,0,10),(0xa8bbf,0,11),(0xa871a,0,12),(0x54754,1,1),(0xa917d,1,2),(0xa83e9,1,3),(0xa8480,1,4),(0xa89f3,1,5),(0xa8d1d,1,6),(0xa893f,1,7),(0xa85a2,1,8),(0xa8bfd,1,9),(0xa8bba,1,10),(0xa8a7f,1,11),(0xa8042,1,12),(0x1083aa089,1,47),(0x547c0,2,2),(0xa8505,2,3),(0xa7fa2,2,4),(0xa8900,2,5),(0xa8614,2,6),(0xa9412,2,7),(0xa86c5,2,8),(0xa8cc4,2,9),(0xa8e89,2,10),(0xa7de0,2,11),(0xa8ac3,2,12),(0x5467c,3,3),(0xa9089,3,4),(0xa8953,3,5),(0xa8a5a,3,6),(0xa8491,3,7),(0xa904b,3,8),(0xa8640,3,9),(0xa89f5,3,10),(0xa8dfe,3,11),(0xa8ca8,3,12),(0x1a38dc88,3,14),(0x4ca374ab,3,24),(0x2539ce2,3,38),(0x8edc73c,3,39),(0x6c58071,3,43),(0x1675f4230,3,49),(0x80ead842,3,51),(0x1001fc263,3,54),(0x54991,4,4),(0xa894b,4,5),(0xa895c,4,6),(0xa86ec,4,7),(0xa8f7a,4,8),(0xa89a7,4,9),(0xa8514,4,10),(0xa8ac3,4,11),(0xa98e5,4,12),(0x5457e,5,5),(0xa8739,5,6),(0xa8cbe,5,7),(0xa8a82,5,8),(0xa8c22,5,9),(0xa89af,5,10),(0xa84d6,5,11),(0xa8d42,5,12),(0x546d7,6,6),(0xa884c,6,7),(0xa8a05,6,8),(0xa8a2f,6,9),(0xa8a69,6,10),(0xa8d08,6,11),(0xa8ede,6,12),(0x545aa,7,7),(0xa8811,7,8),(0xa89b0,7,9),(0xa8ca5,7,10),(0xa87c6,7,11),(0xa7b91,7,12),(0x546cb,8,8),(0xa86b6,8,9),(0xa89ee,8,10),(0xa9151,8,11),(0xa8a5a,8,12),(0x547f4,9,9),(0xa8533,9,10),(0xa8634,9,11),(0xa8a3b,9,12),(0x5485a,10,10),(0xa8cf9,10,11),(0xa8148,10,12),(0x54582,11,11),(0xa993d,11,12),(0x540b7,12,12),(0x2335740d,13,46),(0x4f2acfd7,14,36),(0x171c9fe1,14,50),(0x220c7f0f,14,52),(0x394efc58,16,46),(0x96e883,24,24),(0x17155d9,24,29),(0x25d00839,24,36),(0x2ad177,24,39),(0x1be3c28c,24,43),(0x242cc36f,24,46),(0x10b8b6c9,24,48),(0x376360c,24,53),(0xa4184bd,29,51),(0x1e3c00fd,29,54),(0x3f8d1d8d,31,34),(0xc82dbfd,32,52),(0x25e661d,34,47),(0x33472d0e,34,53),(0x23c62f31,34,54),(0x66d0ac06,35,46),(0x9109b73,36,39),(0x3ff0288,36,40),(0x1031dca8,36,43),(0x342e0c78,36,47),(0x55f7770f,36,48),(0x148fbbf,39,46),(0x43b5e41,39,50),(0x97e0e,39,52),(0x3414220,39,57),(0x513487a,40,50),(0x5c87402e,43,46),(0x99b14f7,43,54),(0x82b52c6f,43,56),(0x2aa020e2,43,57),(0x8bb36af,44,52),(0x3bfb6bce,46,50),(0x6a5ce200,46,51),(0x710226fa,46,57),(0x22f5621c,47,50),(0x5f885372,47,51),(0x58ab4d64,47,52),(0x33d422d,47,57),(0xa7be4b2,48,52),(0x26d9101a,48,54),(0x2fb4e2bd,49,50),(0x1e3b7256,49,57),(0x33475218,50,53),(0xfa58a2,50,54),(0x3be95361,51,56),(0x7bd14111,51,57),(0x3b7d9c5e,52,53),(0x18b3c8f0,52,54),(0x20bc2955,52,56),(0x4153cd05,52,57),(0x48881b3,54,56),(0x2648943,54,57),(0xf40c244,56,56),(0x763e7a9,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5cdbf,![28,-8,-40,4,1,12,-15,16,4,-5,5,-15,18]),(0x160bca,![10,4,-5,5,10,-8,-4,-10,-4,-15,-5,40,16]),(0x69c17,![1,18,-16,-2,-23,1,6,7,10,0,0,-26,40]),(0x11ee5a,![30,-31,1,19,37,-13,-40,32,-12,-14,6,-27,21]),(0x54f8c,![7,11,27,-30,-28,18,-21,28,-14,21,4,-40,-36]),(0x22d706,![12,-18,-12,-10,5,23,-14,-5,15,-14,6,10,-40]),(0xad820,![10,34,1,-10,-34,-29,31,6,-12,-24,40,28,-24]),(0x24f004,![7,14,-26,21,-10,-5,-17,38,-7,-2,10,-13,40]),(0x267c7,![14,33,-14,-4,-17,1,32,-37,-40,13,-15,29,30]),(0x13127fe,![2,0,0,-4,-1,3,-4,-2,3,-1,-2,-1,2]),(0xb3e89,![4,30,40,-26,-37,0,-2,24,-30,15,7,-32,-21]),(0xa63a6,![24,-2,-24,-13,-7,-13,-15,12,18,1,14,-40,35]),(0x84d4d65,![0,1,1,4,0,-2,-1,3,-4,0,1,1,4]),(0x2a392,![3,4,-9,-10,22,-2,18,-23,-15,32,-40,-2,29])]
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
theorem conclusion : AffineWireTree.Solves t16836 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16836

namespace W113Vega13.C00.N16840
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16840
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16840.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3298a,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013b0139012c06]⟩,⟨2,50945,0x1101021010011,[.raw 2 0x177ddf5 8 0x134020c04013902]⟩,⟨2,84092,0x1121001010011,[.raw 2 0x177ddf5 12 0x13801320131020c08013902]⟩,⟨2,20492,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013b0137012e06]⟩,⟨2,0x25008,0x110201010001,[.raw 2 0x35fddfd 10 0x12f02013b013a013906]⟩,⟨2,64853,0x121001010011,[.raw 2 0x377ddf5 10 0x1380132013106013702]⟩,⟨2,91466,0x1020110101100,[.raw 2 0x1fd775f 10 0x1370201380132013106]⟩,⟨2,3671,0x20110101100,[.raw 2 0x3fd775f 12 0x13902013801320131020c08]⟩,⟨2,90598,0x110021001011,[.raw 2 0x35fdf75 21 0x13c02053a05310a30052f052c02190618020f1411]⟩,⟨2,57894,0x1012010001111,[.raw 2 0x1df7f55 10 0x13b0139013006013102]⟩,⟨2,0x235fa,0x1210010001111,[.raw 2 0x1df7f55 6 0x13802013102]⟩,⟨2,10170,0x1101102111000,[.raw 2 0x175f57f 28 0x323b4b33193219310228032732220a1d14180a12141101c817013602]⟩,⟨2,22126,0x1100110121100,[.raw 2 0x17d775f 23 0xa3805340a33052f052e052c06180210020f1413013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16840.length) := [(7473,0,0),(15013,0,1),(15153,0,2),(14952,0,3),(15108,0,4),(15059,0,5),(15046,0,6),(14831,0,7),(15270,0,8),(14950,0,9),(15008,0,10),(15155,0,11),(14768,0,12),(7610,1,1),(15002,1,2),(15073,1,3),(14625,1,4),(15324,1,5),(14899,1,6),(15464,1,7),(14437,1,8),(15647,1,9),(14803,1,10),(14584,1,11),(15273,1,12),(7554,2,2),(15153,2,3),(15092,2,4),(14647,2,5),(14855,2,6),(15083,2,7),(14821,2,8),(14878,2,9),(15284,2,10),(15083,2,11),(15906,2,12),(7572,3,3),(14895,3,4),(14797,3,5),(14929,3,6),(15160,3,7),(14788,3,8),(15137,3,9),(15215,3,10),(15040,3,11),(15641,3,12),(0x22142,3,54),(7847,4,4),(14600,4,5),(15127,4,6),(14469,4,7),(15863,4,8),(14048,4,9),(15319,4,10),(15636,4,11),(14954,4,12),(7903,5,5),(15244,5,6),(15392,5,7),(14606,5,8),(15798,5,9),(14388,5,10),(14457,5,11),(13851,5,12),(7586,6,6),(15005,6,7),(15212,6,8),(14923,6,9),(14898,6,10),(15047,6,11),(14574,6,12),(7639,7,7),(14538,7,8),(15871,7,9),(14774,7,10),(14613,7,11),(14693,7,12),(7969,8,8),(13817,8,9),(15299,8,10),(15650,8,11),(14934,8,12),(8265,9,9),(14453,9,10),(14048,9,11),(14857,9,12),(7785,10,10),(15519,10,11),(16011,10,12),(7820,11,11),(15554,11,12),(8393,12,12),(0x7afd89,12,36),(0x1375d4,12,46),(0x197c9,12,60),(0x9e5de,13,46),(0x613da,13,59),(0x1a62f,14,34),(0xadcfd,14,50),(0x2116e,15,46),(0x1f6d6,15,60),(0x50283,16,54),(10345,24,25),(0x1ad60,24,35),(0x8821e,24,48),(0x42cac,24,50),(0x19f5a,24,54),(11119,24,56),(44700,24,59),(16739,24,60),(0x7e66a,25,48),(0x4f5c3,25,59),(0x4824b,29,44),(0x29a62,32,44),(0x2dee9,32,60),(0x1bdcb,33,44),(0x294653,34,36),(0x292c5,34,47),(0xa2153,34,53),(0x1a18be,35,36),(0x223c51,35,46),(67337,36,39),(0x8adbd,36,43),(0x1af2f,36,47),(0x5fdb6c,36,48),(0x3a05db,36,49),(0x9ee46,36,50),(0x20a04,36,59),(3907,38,46),(5416,38,60),(14763,39,44),(87450,39,46),(78018,39,60),(0x277ba,44,44),(0x7590f,44,53),(0x10c3fe,46,47),(0x8a02f,46,48),(0xb96b9,46,50),(0x12d8bc,46,56),(0x44d46,47,47),(0x1a3c50,47,50),(0x21c669,47,56),(0x5e9a7,47,59),(0x173ae6,47,60),(0x3ea50,48,48),(0xa3ad7,48,52),(0xe54d7,48,60),(0x120ee3,49,50),(0x15215d,49,59),(0x8385c,50,53),(94861,50,54),(0x14598c,50,60),(0x183602,51,56),(0x81bca,51,59),(69142,52,53),(0xef5fc,52,56),(0xdddde,52,59),(0x4784e,54,56),(0x5f9e0,54,59),(99290,54,60),(0x191518,55,60),(0x7a5c1,56,56),(0x735bd,56,60),(0x439d5,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(75930,![3,-3,-4,-2,2,1,0,4,-2,-2,-1,-2,4]),(215,![32,-31,-38,-18,16,13,1,37,-19,-24,-15,-19,40]),(17835,![1,-4,2,3,3,-2,-1,1,-3,1,0,0,-3]),(9322,![5,-11,-16,-14,13,14,12,-6,20,-15,-12,3,-40]),(96,![3,-15,8,2,25,-29,-2,-21,27,-40,22,27,24])]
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
theorem conclusion : AffineWireTree.Solves t16840 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16840

namespace W113Vega13.C00.N16841
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16841
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16841.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,24731,0x1101001210011,[.raw 2 0x177ddf5 29 0xf3c373b0f380a32052e142c01b42302193213060e0c0d01be17013902]⟩,⟨2,0x23ff9,0x1101021010011,[.raw 2 0x177ddf5 15 0x13c013802340133012b020b013902]⟩,⟨2,67550,0x1121001010011,[.raw 2 0x177ddf5 17 0x13c0338013302320231012b020d013902]⟩,⟨2,99734,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013b0139012c06]⟩,⟨2,0x18c1e,0x110201010001,[.raw 2 0x35fddfd 10 0x12f02013b013a013906]⟩,⟨2,59321,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013b0137012e06]⟩,⟨2,22642,0x11001020011,[.raw 2 0x3d7dff5 23 0x132020a3805340a33052f052e052c06180210020f1413]⟩,⟨2,89321,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13c013b013906012d02]⟩,⟨2,0x2cba5,0x1210010001111,[.raw 2 0x1df7f55 6 0x13802013102]⟩,⟨2,0x1c028,0x20110101100,[.raw 2 0x3fd775f 17 0x13902013c0338013302320231012b020d]⟩,⟨2,89914,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d02013c013b013906]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16841.length) := [(3581,0,0),(3655,0,1),(2754,0,2),(3152,0,3),(5090,0,4),(3614,0,5),(3106,0,6),(5818,0,7),(2456,0,8),(3621,0,9),(4458,0,10),(3144,0,11),(4665,0,12),(2629,1,1),(5287,1,2),(3814,1,3),(3272,1,4),(3764,1,5),(4439,1,6),(3009,1,7),(4128,1,8),(4602,1,9),(4329,1,10),(5233,1,11),(2828,1,12),(0x200db,1,14),(47920,1,24),(0x158c9e,1,49),(3123,2,2),(3640,2,3),(4078,2,4),(2934,2,5),(4334,2,6),(2758,2,7),(4674,2,8),(4901,2,9),(3686,2,10),(4318,2,11),(4059,2,12),(2497,3,3),(3458,3,4),(5044,3,5),(4502,3,6),(3766,3,7),(4784,3,8),(3937,3,9),(4178,3,10),(4714,3,11),(3695,3,12),(0xaf496,3,56),(2848,4,4),(3639,4,5),(3540,4,6),(4690,4,7),(3761,4,8),(3523,4,9),(3422,4,10),(3196,4,11),(5693,4,12),(2500,5,5),(4220,5,6),(4362,5,7),(4599,5,8),(3926,5,9),(4264,5,10),(4144,5,11),(4248,5,12),(2216,6,6),(3600,6,7),(4675,6,8),(4668,6,9),(4252,6,10),(4452,6,11),(3575,6,12),(2839,7,7),(3116,7,8),(3545,7,9),(4362,7,10),(3254,7,11),(4561,7,12),(2571,8,8),(3999,8,9),(3720,8,10),(4740,8,11),(4068,8,12),(2245,9,9),(4333,9,10),(4581,9,11),(3088,9,12),(2310,10,10),(4248,10,11),(3289,10,12),(2342,11,11),(3535,11,12),(0x5b3f1,11,51),(0x1616e4,11,54),(2874,12,12),(0x6e3d6,13,46),(0xbb663,13,59),(0x340dc,14,34),(0x4c3a7,14,50),(14570,14,52),(91962,14,57),(0xb4c1a,16,46),(0x2dcd6,16,59),(0x43f65,18,50),(0x50056,24,35),(0x26640,24,46),(32454,24,52),(37493,24,56),(84545,24,59),(58892,25,46),(0x58373,29,51),(0x2a225,31,35),(0x5b0a1,31,51),(26875,31,54),(0x3f457,34,36),(0xb5167,34,53),(0x1a3663,35,36),(0xa1c61,35,47),(0xeb78a,35,52),(0x4e29c,35,53),(0x2dbc3,36,39),(0x2cd20,36,43),(0x1c86d8,36,46),(0x58c58a,36,47),(0x1fa4e2,36,48),(0x81d35,36,50),(0x14cfaf,36,56),(60628,39,50),(45508,39,54),(22731,39,59),(0xd1681,43,46),(0x67897,43,50),(0x221af7,43,56),(38609,43,57),(38210,44,49),(0x9fa27,44,59),(0xb51d3,46,49),(0xae1fd,46,50),(0x148b16,46,51),(0x13ba11,46,54),(0x3c570,46,60),(0x1b5bbf,47,50),(0xb9504,47,51),(0x17963e,47,52),(0x78b78,47,54),(0x2282c,47,57),(0x8ec49,48,52),(0xafb01,50,52),(0xbd2b0,50,53),(0x104718,51,56),(0x176acc,51,59),(0xb6c4b,52,53),(0x1c68c,52,54),(0xefe71,52,56),(0x14cd47,52,59),(0x603df,52,60),(0x3e07e,54,56),(0xcca73,54,59),(0xb40b3,56,56),(26342,56,59),(0x18e14f,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(389,![28,-31,-40,3,16,9,-7,40,-15,-11,3,-32,22]),(174,![6,-9,38,-26,40,-30,-15,-8,2,-1,-21,-13,30]),(5411,![1,0,0,1,-2,1,1,-2,0,0,1,3,-4]),(2862,![5,-1,4,8,-16,8,8,-18,3,-1,8,32,-40]),(1251,![39,24,6,-30,-11,-32,-5,22,-40,24,23,-16,-26]),(600,![5,-2,-27,17,-23,26,40,14,-24,-24,6,-7,-18]),(1668,![4,-10,21,-7,0,11,4,-23,1,-16,-4,40,-26]),(1660,![40,-2,-12,-11,14,0,-19,9,-14,-18,-2,6,9])]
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
theorem conclusion : AffineWireTree.Solves t16841 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16841

namespace W113Vega13.C00.N16843
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16843
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16843.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,2799,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x40571,0x110201010001,[.raw 2 0x35fddfd 8 0x12f02013a020304]⟩,⟨2,71592,0x1121001010011,[.raw 2 0x177ddf5 12 0x13801320131020c08013902]⟩,⟨2,9244,0x1121001011011,[.raw 2 0x177dd75 12 0x13801330132020908013b02]⟩,⟨2,0x5daea,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13c020131020304]⟩,⟨2,64649,0x201101111000,[.raw 2 0x3f5d57f 8 0x131020304013c02]⟩,⟨2,12369,0x121001010011,[.raw 2 0x377ddf5 10 0x1380132013106013702]⟩,⟨2,56454,0x1020110101100,[.raw 2 0x1fd775f 10 0x1370201380132013106]⟩,⟨2,6030,0x1001210100110,[.raw 2 0x1f777d7 8 0x13a02012f020304]⟩,⟨2,13394,0x1001210101110,[.raw 2 0x1f77757 8 0x13a020304012f02]⟩,⟨2,18653,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,97557,0x1101001210011,[.raw 2 0x177ddf5 16 0x138013301320131012e020c0c013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16843.length) := [(2968,0,0),(6078,0,1),(4463,0,2),(5600,0,3),(5687,0,4),(5663,0,5),(5198,0,6),(6204,0,7),(5436,0,8),(5967,0,9),(5032,0,10),(4080,0,11),(7544,0,12),(2452,1,1),(5143,1,2),(5518,1,3),(5615,1,4),(5557,1,5),(5650,1,6),(5112,1,7),(5936,1,8),(4909,1,9),(5924,1,10),(6090,1,11),(4732,1,12),(29154,1,24),(72479,1,39),(0x19f51,1,43),(78285,1,60),(3482,2,2),(5529,2,3),(5990,2,4),(5658,2,5),(5781,2,6),(4681,2,7),(5566,2,8),(5855,2,9),(5191,2,10),(7109,2,11),(4407,2,12),(2740,3,3),(5591,3,4),(5527,3,5),(5520,3,6),(5532,3,7),(5493,3,8),(5520,3,9),(5504,3,10),(5514,3,11),(5542,3,12),(0xd5573,3,37),(46786,3,39),(313,3,42),(0x2a0f1,3,46),(92668,3,51),(0x14839e,3,59),(0xc7fbe,3,60),(2578,4,4),(4672,4,5),(5985,4,6),(5545,4,7),(5520,4,8),(5259,4,9),(6565,4,10),(5459,4,11),(4799,4,12),(2170,5,5),(6443,5,6),(7023,5,7),(5646,5,8),(4183,5,9),(6495,5,10),(5257,5,11),(5473,5,12),(2550,6,6),(4798,6,7),(5258,6,8),(6423,6,9),(4650,6,10),(5836,6,11),(5742,6,12),(2588,7,7),(5429,7,8),(6108,7,9),(4956,7,10),(5002,7,11),(4728,7,12),(2651,8,8),(6119,8,9),(5462,8,10),(5260,8,11),(5711,8,12),(1605,9,9),(6755,9,10),(6895,9,11),(4680,9,12),(1963,10,10),(5622,10,11),(7334,10,12),(2939,11,11),(4930,11,12),(0x1333e4,11,36),(0x6a29f,11,46),(0x24b94f,11,54),(1576,12,12),(0xf4599,12,52),(0x87c58,13,46),(0x3e973,16,53),(2311,17,51),(0x53aa8,18,50),(0x83a33,18,52),(0x1b7f5,22,52),(9303,24,36),(626,24,39),(0x5a0cb,24,46),(57880,24,51),(0x8a515,24,54),(0x3523f,24,60),(0x388d2,25,60),(48012,26,52),(0x716f6,29,51),(0x55e25,31,50),(18250,32,52),(2448,33,39),(0x426e8,33,51),(0x81ef4,33,52),(0x675d5,34,53),(0xaf2d8,35,36),(0x12f290,35,52),(5523,36,38),(10377,36,39),(0x15c7fd,36,43),(0x2a583c,36,60),(24184,39,44),(47544,39,46),(9427,39,50),(15894,39,54),(1189,39,57),(5622,40,46),(0xa6973,43,50),(89165,43,56),(3896,43,57),(0x2219f3,43,60),(0x4f6d8,46,49),(0xd03eb,46,51),(81878,46,57),(0x864ac,47,52),(0x2032cf,50,52),(0x1ec625,50,53),(0x1843e1,51,53),(0xf0503,51,56),(0x389be,52,53),(0x56cc3,52,54),(0x3ac88,52,56),(0xf75bb,52,60),(1284,53,57),(0x1a7b1,53,59),(94765,54,57),(0xae658,54,59),(0xe7229,54,60),(0xe1026,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(3146,![18,-8,-8,0,11,0,-1,9,-15,-9,-14,-18,40]),(9,![1,-4,-13,0,18,36,-22,-34,-1,40,-25,-7,-5]),(1453,![32,-27,-21,0,-16,7,1,-7,2,-13,25,3,-40]),(463,![26,1,-40,0,2,4,-20,7,8,-1,7,-22,13]),(2187,![27,-10,-5,0,2,10,-10,-31,1,-20,17,25,-40]),(1795,![2,18,8,0,-31,-6,7,-3,-16,31,33,-40,-34]),(764,![28,-1,-34,0,-15,10,2,22,-5,-9,-1,-40,15]),(1320,![14,-19,-4,0,-8,-14,16,0,14,-25,25,3,-40]),(412,![20,6,-16,0,12,-9,-2,-40,1,4,14,2,13])]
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
theorem conclusion : AffineWireTree.Solves t16843 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16843

namespace W113Vega13.C00.N16847
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16847
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16847.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x5a9e4ffafa536f272d2721f2,0x1120010001111,[.raw 2 0x17f7f55 30 0x1380201963b4b3301e13219310228032732220a1d14180a12141101c817]⟩,⟨2,0x51ce2d333797a6923af8a1ca,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013c020c04]⟩,⟨2,0xbd3ad6e7e8be8adb9d9d90be,0x120101010001,[.raw 2 0x37dddfd 12 0x12f02013e013c0130022308]⟩,⟨2,0x22436e96c3c4dbee5c5fadc0,0x110201010001,[.raw 2 0x35fddfd 8 0x12f02013a020304]⟩,⟨2,0xcd34c5d08366395a0f96e7da,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x6d9a84e90e7714c91e1e6036,0x11012000011,[.raw 2 0x3d77ff5 27 0x13f013c0130060538053705360f330a2c0221021a06110a0c1e13]⟩,⟨2,0x531a16a66c71a49fad2b226e,0x11021000011,[.raw 2 0x3d7dff5 31 0x13f013c013006053f14380a340a330f2c0a240a220c1802120210040f2817]⟩,⟨2,0x2935c7d3e652c229293d38,0x1112010000111,[.raw 2 0x15f7fd5 10 0x1380131013006013c02]⟩,⟨2,0x1608624e8c5cd148dce81c46,0x121001010011,[.raw 2 0x377ddf5 10 0x1380132013106013702]⟩,⟨2,0xdf027383c352a07bceb7d30,0x201101110000,[.raw 2 0x3f5d5ff 6 0x13102013802]⟩,⟨2,0xc0454a069b3e330f602503b0,0x110021000011,[.raw 2 0x35fdff5 22 0x13f02012a01290128012701261421141a461801af11]⟩,⟨2,0x16778d4ecd5d14ef65c475e0,0x110012000011,[.raw 2 0x35f7ff5 29 0x13f02053a0a3714360f35193323320221021a0c18041414111e0c4619]⟩,⟨2,0x47f4376dba09141d96d7a62,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x35a658828fb9679cb098a60c,0x21101110000,[.raw 2 0x3f5d5ff 30 0x1963b4b3301e13219310228032732220a1d14180a12141101c817013802]⟩,⟨2,0x507a8156bdf98b75d07e30ca,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0x2c4974e3efd4a9bf0665f74e,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x5e956ea0da6026470eb7e09a,0x20110101100,[.raw 2 0x3fd775f 12 0x13902013801320131020c08]⟩,⟨2,0x422c0c91297448fbdb5d932c,0x1020110101100,[.raw 2 0x1fd775f 10 0x1370201380132013106]⟩,⟨2,0x19a4d0e869b38568f4f49aa4,0x1001210101110,[.raw 2 0x1f77757 8 0x13a020304012f02]⟩,⟨2,0x30fe64765210179cd0c53426,0x1101210001,[.raw 2 0x3f5ddfd 14 0x13c012f012e020c08013e022304]⟩,⟨2,0x99798e765baa928a60fedc2,0x1001010200111,[.raw 2 0x1f77fd5 37 0x12e020c047d3f4b3e643c19390196337d324b2f01280127032602ac223c2001960302de1b]⟩,⟨2,0x2ee3a43e4980be5490160346,0x1101102110000,[.raw 2 0x175f5ff 10 0x131020c040136020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16847.length) := [(0x3fa5fbd6b309ae621864d608,3,40),(0xb958325bbc64d32f60d91736,13,46),(0x64e65dfef5c14652e5c5bb64,14,54),(0x2c95ed785e89c112f3105e866,14,56),(0x3c61a70dbf8698626fe30b61c,15,36),(0x20ca94f588f16e90da9343cd0,15,46),(0x4038ecb9585229f4f065c3d0,16,16),(0x62aa5cf846061b246f35b616,16,53),(0x5887a6b0f7cc97be39e8104e,17,50),(0xe69cc3d5441f2888bea4a50,18,24),(0x94d5e5fa8b5d9b7a1fba9456,18,50),(0x17218d2e99c5484ea9e20d91e,18,51),(0x8070ac3938d77541eafca88,19,26),(0xbcecbab0409fb123d1bb907c,19,50),(0x9f8c222146194a48ad53960c,20,36),(0x395c2852b73db8a9326c464,20,51),(0x1d508667058125dfb3b93ea4,22,56),(0x2df5a7ead38449c1770be16e,22,63),(0x1c945922463a89e9ef31647d0,23,50),(0x1a0282f377c6a5144778c7d8,24,24),(0x411d91548e84000cf8093554,25,26),(0x8199cde7c0a9e586809708a6,25,48),(0x3b6a0f27f3cf5ea87da01db8,26,26),(0x30cd22c129cbb9d18d03b426,26,52),(0x27a9349027e03fcb7c14fa8be,27,50),(0x36fef34d44c6e4a323dcb8e2,28,51),(0x9445f573584958f451406630,28,63),(0x23de14d559247a4ed1121c8c0,29,44),(0x6f0649de942e7a04ae72d390,29,52),(0xa9025d0b652c429b5c61891c,29,60),(0x32870d460d28a756ee572e1e,30,46),(0x64fd6575900cbac152d12c36,30,56),(0x88a1fd3b1ab432dd4e978da4,31,34),(0x28e8862b512b4137121e19680,31,50),(0x2c49368ccc6a6c3ad4d59d2e,31,59),(0x8d4f7ba3cba3f6661d5b6efa,31,63),(0x6a2ed23648fc2870facaeb56,32,46),(0x169d26169d5b20deb40cab38,32,63),(0x154fa132056e2709d489f1b50,33,44),(0x1468e38c2dcda10965fa115a6,33,51),(0x23a12f9859c615bc3b507225e,33,62),(0xd964d50bbb68ca5fcc0c20da,33,63),(0x1b60d03fab89a6f759aebad6,34,40),(0x4b73bfec3fedc401422d9e5c0,35,53),(0x49d23ec69a83d749316f14ae,36,38),(0x3a4b2e86f6dc91fbea1354d6,36,41),(0xf6771f9b7506cd1e045f39f,38,46),(0xd486d471c309c04decbb643,38,51),(0x2066b3e89185528ecbde296,39,39),(0x6ad4d7b7d53e5b9d46c86a4,39,44),(0x1b4baa6ef09e4288b4485a53,39,46),(0x12664b5d837a2d33a5c336b1,39,48),(0x1e4c6a4656211dfca7b594a,39,51),(0xa4104bfbf7fe166f4a5af57,39,53),(0x676fe7dcb2219a9a0fbdeba,39,54),(0x55994a2265f5081e21fe374,39,58),(0x3afaa195ecc751325ad6b7e,40,56),(0x13fa3155aae0c620faa462e3,40,61),(0x2c44007fe957cd6ef155d8a1,40,63),(0x1381cc21d8e03bd7e36724fc,41,46),(0x5ba144f61802db69b4c9ca3,41,51),(0xb0b0f4eb3a57fa77fa5564a,42,50),(0x2b7ec1dc2e4cc509f6b1accb,42,51),(0x116214d04592f841c0f6236d,42,63),(0x24c95d5adcfb9aeda1f002005,46,46),(0x123d19b4176fcac3fe9e1863f,52,52),(0x1634d56b473fcec8200924351,54,54),(0xc6a5c0acf422aa5012560637,57,57),(0x135a8a783b6da1fa50259e315,57,59),(0x3f77419a40fde300b5438d15,58,58)]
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
theorem conclusion : AffineWireTree.Solves t16847 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16847

namespace W113Vega13.C00.N16849
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16849
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16849.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x23dda,0x120101010001,[.raw 2 0x37dddfd 12 0x12f02013e013c0130022308]⟩,⟨2,0x2a04d,0x110201010001,[.raw 2 0x35fddfd 8 0x12f02013a020304]⟩,⟨2,16482,0x110101010002,[.raw 2 0x35dddff 17 0x12f02013f01380133022e012b0203020d]⟩,⟨2,491,0x11012001011,[.raw 2 0x3d77f75 14 0x140013d013c060140013f012c06]⟩,⟨2,0x1944c,0x110012000111,[.raw 2 0x35f7fd5 13 0x12d02013f013c0133012b0209]⟩,⟨2,29888,0x20110101100,[.raw 2 0x3fd775f 14 0x139020140013f0138013201310a]⟩,⟨2,0x3c31b,0x112011000011,[.raw 2 0x35f5ff5 10 0x140013d013106013f02]⟩,⟨2,77295,0x1101112000,[.raw 2 0x3f5d5ff 6 0x13c02013802]⟩,⟨2,23829,0x1101110002,[.raw 2 0x3f5d5ff 17 0x13f013c0133022f022e012b020d013802]⟩,⟨2,0x25db7,0x1001010101112,[.raw 2 0x1f77757 17 0x13f01380133022e012b0203020d012f02]⟩,⟨2,15645,0x121001010011,[.raw 2 0x377ddf5 10 0x1380132013106013702]⟩,⟨2,12237,0x1121001010011,[.raw 2 0x177ddf5 14 0x140013f0138013201310a013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16849.length) := [(14257,0,0),(29234,0,1),(29126,0,2),(29732,0,3),(28424,0,4),(29563,0,5),(29455,0,6),(29565,0,7),(29301,0,8),(29594,0,9),(29489,0,10),(28959,0,11),(29566,0,12),(14795,1,1),(29950,1,2),(28870,1,3),(29426,1,4),(29043,1,5),(29577,1,6),(28555,1,7),(29119,1,8),(29028,1,9),(28967,1,10),(29379,1,11),(29256,1,12),(15203,2,2),(28770,2,3),(28978,2,4),(29103,2,5),(30117,2,6),(28017,2,7),(28943,2,8),(29124,2,9),(28915,2,10),(29351,2,11),(29386,2,12),(14434,3,3),(30046,3,4),(28959,3,5),(28483,3,6),(29567,3,7),(29495,3,8),(28936,3,9),(29259,3,10),(29841,3,11),(28634,3,12),(0x1798ed,3,59),(14241,4,4),(29385,4,5),(29717,4,6),(30153,4,7),(29105,4,8),(29734,4,9),(29055,4,10),(27757,4,11),(30574,4,12),(14647,5,5),(28952,5,6),(28886,5,7),(29336,5,8),(29111,5,9),(29448,5,10),(29938,5,11),(28529,5,12),(14686,6,6),(28362,6,7),(29252,6,8),(28871,6,9),(28958,6,10),(29936,6,11),(28757,6,12),(15328,7,7),(29364,7,8),(29157,7,9),(29074,7,10),(28430,7,11),(29611,7,12),(14570,8,8),(29317,8,9),(29234,8,10),(28850,8,11),(29383,8,12),(14499,9,9),(29241,9,10),(29683,9,11),(28772,9,12),(14796,10,10),(29694,10,11),(28653,10,12),(14497,11,11),(29281,11,12),(0x90d76,11,50),(0x83cd6,11,51),(0x1f6114,11,64),(14636,12,12),(67041,14,46),(24828,14,50),(0x56995,17,46),(0x8405c,17,51),(0x65581,18,50),(0x469d4,24,36),(0xc4c4c,24,46),(0x3121a,24,50),(0x9a6c3,24,51),(92809,24,56),(0x6a6fb,29,44),(0x2a5e1,29,52),(7516,31,44),(0x38875,31,51),(0x65fe7,34,52),(0x3d319d,34,64),(6291,35,39),(0x363e63,35,46),(0x22833c,35,53),(67486,35,56),(0x56283,35,61),(0x1bf567,36,52),(0x112f80,36,59),(0x38a97,36,62),(32070,38,46),(15290,38,64),(903,39,39),(11817,39,44),(19458,39,50),(18154,39,51),(69104,39,62),(73269,39,64),(17528,40,64),(18315,44,44),(0x3ab4c,44,46),(45664,44,51),(0x794cb,44,56),(20839,44,62),(0x6878e,46,48),(0x3e1fc,46,49),(0x464e5,46,50),(0x1aeb13,46,62),(0x1cf9b3,47,64),(0xa3910,48,60),(61831,48,61),(0x431b0,48,62),(0x639d3,48,64),(0x7db50,49,50),(0x1493db,50,52),(0x1120bc,50,53),(0x15bfcf,50,62),(0x26f377,50,64),(0xa313a,51,51),(44283,51,53),(0x1e80b8,51,56),(59150,52,53),(0x13dc14,52,56),(63277,52,63),(0x68706,53,62),(3017,54,54),(0xc8a35,54,56),(0x4df90,54,59),(0x37fc5,54,62),(0x1f2a3a,56,56),(0x4b8f5,56,59),(0x5d8ec,56,64),(0x27df4,59,61),(0x59056,59,62),(0x1324cc,60,63),(0x25372,61,64),(0x119439,62,63),(0x124d1d,63,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(755,![5,-25,-35,18,-37,30,-17,-3,5,11,39,34,-40]),(504,![7,-17,-33,11,20,-7,-22,40,4,0,-2,-20,10]),(496,![15,-4,7,-30,40,-16,-24,0,13,-19,-5,40,-29])]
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
theorem conclusion : AffineWireTree.Solves t16849 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16849

namespace W113Vega13.C00.N16850
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16850
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16850.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1c0d237,0x1110010001211,[.raw 2 0x15f7f75 10 0x138020140012c012b06]⟩,⟨2,0x6906664,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13802013c02]⟩,⟨2,0x7d13b9e,0x1110010001112,[.raw 2 0x15f7f57 17 0x13802013f013c0133022f022e012b020d]⟩,⟨2,0x10627fd,0x1110012000111,[.raw 2 0x15f7fd5 23 0xa380a360533052f052c02190210060e0a0c1913013c02]⟩,⟨2,0xd1396b6,0x110101010002,[.raw 2 0x35dddff 17 0x12f02013f01380133022e012b0203020d]⟩,⟨2,0x1582d39,0x120101010001,[.raw 2 0x37dddfd 12 0x12f02013e013c0130022308]⟩,⟨2,0xaf58735,0x20110101100,[.raw 2 0x3fd775f 12 0x13902013801320131020c08]⟩,⟨2,0xf9598a,0x110011000211,[.raw 2 0x35f5ff5 6 0x12d02013f02]⟩,⟨2,0x6db9bea,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13f02012d02]⟩,⟨2,0xc1315c,0x1121001010011,[.raw 2 0x177ddf5 12 0x13801320131020c08013902]⟩,⟨2,0x1386e6a,0x1102111000,[.raw 2 0x3f5f57f 23 0x13c020a380a360533052f052c02190210060e0a0c1913]⟩,⟨2,0x12eedbf,0x1101001210011,[.raw 2 0x177ddf5 16 0x138013301320131012e020c0c013902]⟩,⟨2,0x6135fac,0x1101021010011,[.raw 2 0x177ddf5 8 0x134020c04013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16850.length) := [(0xbdf46,0,0),(0x17c9c1,0,1),(0x17cab1,0,2),(0x17c6b2,0,3),(0x17c45d,0,4),(0x17c69c,0,5),(0x17c7fb,0,6),(0x17c76f,0,7),(0x17c0c8,0,8),(0x17cbf1,0,9),(0x17be29,0,10),(0x17c784,0,11),(0x17c703,0,12),(0xbe194,1,1),(0x17c0f8,1,2),(0x17c553,1,3),(0x17c534,1,4),(0x17c3ff,1,5),(0x17c580,1,6),(0x17c51c,1,7),(0x17c595,1,8),(0x17c208,1,9),(0x17c83a,1,10),(0x17c279,1,11),(0x17c488,1,12),(0xbdf16,2,2),(0x17c665,2,3),(0x17c310,2,4),(0x17c573,2,5),(0x17c400,2,6),(0x17c374,2,7),(0x17c7f1,2,8),(0x17c0c2,2,9),(0x17cc90,2,10),(0x17c49b,2,11),(0x17c036,2,12),(0xbdebd,3,3),(0x17c6ff,3,4),(0x17c1ae,3,5),(0x17c2cb,3,6),(0x17c109,3,7),(0x17cbfc,3,8),(0x17c027,3,9),(0x17c829,3,10),(0x17ca92,3,11),(0x17c225,3,12),(0x93e798c7,3,56),(0x3106346a,3,59),(0xbe156,4,4),(0x17c59b,4,5),(0x17c72e,4,6),(0x17c570,4,7),(0x17c4fd,4,8),(0x17c6b8,4,9),(0x17c68c,4,10),(0x17ca7d,4,11),(0x17bfa6,4,12),(0xbe104,5,5),(0x17c6b5,5,6),(0x17c2ad,5,7),(0x17c7fa,5,8),(0x17c0b7,5,9),(0x17c88d,5,10),(0x17c476,5,11),(0x17c4f3,5,12),(0xbdffd,6,6),(0x17c51c,6,7),(0x17c745,6,8),(0x17c3f6,6,9),(0x17c36e,6,10),(0x17c5fb,6,11),(0x17c580,6,12),(0xbe1f4,7,7),(0x17c959,7,8),(0x17c08a,7,9),(0x17c7e2,7,10),(0x17c6a3,7,11),(0x17c36e,7,12),(0xbdeda,8,8),(0x17cb2b,8,9),(0x17bf99,8,10),(0x17bcbd,8,11),(0x17ccef,8,12),(0xbdee9,9,9),(0x17ccc6,9,10),(0x17c85e,9,11),(0x17bfe4,9,12),(0xbde0b,10,10),(0x17c28d,10,11),(0x17cc30,10,12),(0xbdccf,11,11),(0x17cf7b,11,12),(0x16f79639f,11,36),(0x33e52487,11,46),(0x5c052ee0,11,51),(0xa639d50a,11,54),(0x71e57ec0,11,60),(0xbdc76,12,12),(0x390a2a87,12,52),(0x51f32fb,13,46),(0xbd84e93,14,50),(0xbadeea,14,52),(0xc3404d9,14,54),(0x231a79b1,14,64),(0xc08bcff,17,51),(0x12a74887,17,52),(0xa19bf6b,17,62),(0x118db021,18,50),(0x11b83feb,18,52),(0xf1fbd0c,24,46),(0x8694c82,24,50),(0x2abe02d1,24,51),(0x133383c,24,54),(0x277b49a,24,56),(0xd6e2372,31,51),(0xde4b6a6,31,56),(0x1bb0acd7,32,51),(0x2d7343d,33,51),(0x6bed27da,35,46),(0x47124aa,35,52),(0x6141a754,35,53),(0x217402d5,35,62),(0x3cab1b48,36,59),(0x209168a,38,46),(0x5a0751,38,51),(0x2de20c9,39,56),(0x19226e,39,62),(0xd662a,39,64),(0x274932f6,43,54),(0x158c91e5,44,46),(0x986227e,44,52),(0x4e25934c,44,62),(0x23010b61,46,52),(0x4e22d848,46,56),(0x1952a844,46,59),(0xde20d9b,47,51),(0x31723f63,48,62),(0xc6f3c2f,49,50),(0x57e06f9,49,64),(0x9fb10dbc,50,52),(0x63a1ce48,50,53),(0x789f4732,50,62),(0x36a39a58,51,52),(0x258039fc,51,53),(0xb74997d,51,56),(0x45c788e0,51,61),(0x3265bcb,52,52),(0xcb2e273,52,54),(0x417cbdde,52,56),(0x2e31de1d,53,62),(0x1691d2d9,54,56),(0x1a06837f,54,59),(0x31dd55f,54,62),(0x4c1826ce,56,56),(0x3d9b968,56,62),(0x8a936e91,59,60),(0x79c042fd,59,61),(0xd3810d2,62,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x65bce1,![1,-1,-3,2,-3,2,0,0,0,0,2,2,-4]),(56180,![10,-9,-34,23,-29,22,-4,4,4,1,23,19,-40]),(0x3ddec,![23,8,-13,-40,8,2,-30,-12,36,-30,8,7,1]),(0x146901,![3,-1,3,-8,-18,13,-3,-24,5,0,16,40,-33]),(0xbf35d,![13,17,-17,-35,-17,1,13,4,29,-40,9,-13,7]),(0x1e314,![40,11,-25,-13,33,-25,11,1,-17,3,-16,27,-3]),(0xdba6e,![23,-11,-10,-23,1,-10,-14,-17,30,-26,22,37,-40]),(0x5e4a883,![1,1,-1,-4,-3,3,2,2,0,-4,-1,-1,1]),(0x418acc5,![1,1,2,-4,2,0,-1,-1,1,-2,-2,0,2]),(0x1659c3,![12,-13,-2,27,23,12,-24,13,-28,19,-23,-40,33]),(0x2ede0,![39,-23,-35,-5,8,-23,15,-9,8,-38,40,-37,7])]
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
theorem conclusion : AffineWireTree.Solves t16850 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16850

namespace W113Vega13.C00.N16852
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16852
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16852.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2239bc275f9517f4112d22,0x1112010000111,[.raw 2 0x15f7fd5 10 0x1380131013006013c02]⟩,⟨2,0x2e66e4b675caa7727c0cc0,0x11021000011,[.raw 2 0x3d7dff5 31 0x13f013c013006053f14380a340a330f2c0a240a220c1802120210040f2817]⟩,⟨2,0xd167f1dab5d2f2e69ca5a2,0x11012000011,[.raw 2 0x3d77ff5 27 0x13f013c0130060538053705360f330a2c0221021a06110a0c1e13]⟩,⟨2,0x128f33e15988138c6c4a7f6,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013c020c04]⟩,⟨2,0x239a7ece35d399d7d506b1a,0x110201010001,[.raw 2 0x35fddfd 8 0x12f02013a020304]⟩,⟨2,0xd02b0d89df470f387c6dc,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x8e085fb9ec1eaad7ca02de,0x1120010001111,[.raw 2 0x17f7f55 28 0x138024b3e4b3b4b337d32322f032702263222141d1418141401af17]⟩,⟨2,0x78620221cf2d162e0e0a6e,0x1110010001112,[.raw 2 0x15f7f57 21 0x138020f3e053b05350a24041d0218021702131911]⟩,⟨2,0x6d5da4ef4bbede5450146,0x20110101100,[.raw 2 0x3fd775f 12 0x13902013801320131020c08]⟩,⟨2,0x1ac2791270ad5c3fce2d848,0x121001010011,[.raw 2 0x377ddf5 10 0x1380132013106013702]⟩,⟨2,0xa987f687e5e67cca632d90,0x1121001010011,[.raw 2 0x177ddf5 12 0x13801320131020c08013902]⟩,⟨2,0x48b59d835baa78f910553a,0x1121110000,[.raw 2 0x3f5d5ff 34 0x2933f01c83c7d3b4b3601c8314b2f03270226141f321d641901be18048d19013802]⟩,⟨2,0xc8c73385abdbe45bb8660a,0x21101110000,[.raw 2 0x3f5d5ff 28 0x4b3e4b3b4b337d32322f032702263222141d1418141401af17013802]⟩,⟨2,0x14ee1870716026731fb2848,0x1020110101100,[.raw 2 0x1fd775f 10 0x1370201380132013106]⟩,⟨2,0x21a653edab9870bac1eaf5c,0x110021000011,[.raw 2 0x35fdff5 22 0x13f02012a01290128012701261421141a461801af11]⟩,⟨2,0xac611d52e5f6a7a1d9dfcc,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x932a7400f7cee9773ff714,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16852.length) := [(0x6695880cf77c0ccb281f824,1,17),(0xf39d2edad9bf8307855af2,3,40),(0x24e25204a1cba7878ff16c,14,33),(0x1c7fed9fadff57fd6d2a28,14,50),(0x507a9e90592fee4f3dd37b8,14,56),(0x1440663a77b6f1e93453d94,15,36),(0x1b53688c6a51b3ec1539902,15,56),(0x7975af308621461cb34bc,16,16),(0x66bc1e0fbe360a28f8ddbb0,16,36),(0x215b7b98718994c427099c,16,39),(0x45f53b59cac765775e40568,16,53),(0xe1e05f6b388a73fc31f0a0,17,17),(0x1d0d0a5cf531a9390de0fae,17,44),(0x6d2051162539fd3738e18dc,17,50),(0x12da10f18d9bd9af30f1b7c,17,51),(0x20de04432b2f92ed72a9e78,18,34),(0x1a9fd843f80027fe2253856,18,50),(0x4d340a8957d6b73801f5cd8,18,51),(0x61ad8505bd06b9296c080,18,62),(0x2a1efd4c745c5b9d6380,20,20),(0x91905465a91b7b427f8bd2,20,58),(0x140f411e6616ed2b88b0fb8,20,60),(0x255bca9ad842d1f8757eaf4,22,63),(0x597dad3693c762d270a5652,23,50),(0x28aae0ae02ea1a8d8b5c30,24,24),(0xe894bc5854285946478124,24,60),(0x3858ad9477ff782e3ad5e14,25,48),(0x400743bb5947f19d94867c,26,26),(0xf9039f80df2651603e770c,26,46),(0x2e0de0bf4aead9eed38d79a,26,58),(0x4dd6afd1a36bedbc931bccc,27,50),(0x120a5ee50e4f87343cc5ff2,27,62),(0x1b17568d49315e4b205754c,29,29),(0x16f21a57e79092c4b20e23e,29,44),(0x13fbb9e128cdf04bf064776,29,49),(0xb0a7c9a1a90f2648be1ff0,29,52),(0x2fcd86cb13ff5fca4069d12,29,62),(0xa3e75cf8bfd965cef01b9a,30,56),(0x2331f17f2f8a5917bb64220,31,50),(0x12d6783b809e100c256ce2e,31,63),(0x3e07f11b5d2966c56470d5a,32,46),(0xcdf6e76c3b4270ed68c172,32,56),(0x37825dd105bee2b859ad880,32,63),(0x25aa143f4812accf32846f8,33,44),(0x47d03548f3b651557cbf8d4,33,56),(0x36e2dcdbc82ff3ea87d755c,33,63),(0xa2c1a402851e3ac6aab0e,34,53),(0x33738cbc8ac589f6080b9be,35,46),(0x5c18dcad284dcf4b1da378,36,38),(0xf5013e9e8afa92a133000a,36,40),(0x4aefae185b80868ca4f962,36,41),(0x762b9918f17285a9d32faa,36,42),(0x3b104d9aa86c16b85e93452,36,59),(0x74d2e963d385a74e50390d,38,46),(0x3f3a43b5ed29813bba3b3,39,39),(0x164a2e9087afd5fbe0b44,39,46),(0x40a1a0c1d95e6b036cb40d,39,50),(0x28ce71225e593a12194db0,39,54),(0x53e33fcf239ede2412407,39,59),(0x1187db1597426939bd05c9,40,51),(0x5fb6f35c23ce4cfee8fde6,40,56),(0xc1a2d33889f207fdc36a2b,40,62),(0x3ad25439dadf5c12d3487b,40,63),(0x773832d9df0f64d3fb4d79,41,46),(0x2d847bbb5d83b5bd0cd5ad,42,51),(0x33912e85d370659263c38f,42,56),(0x60b02f2e80cb7a328d706c,42,63),(0x35c4d46d5cd03d226ba684,44,44),(0x18c0e6396edcbe4cc34d2c0,46,46),(0x4de42c87da6188bc758cd61,50,52),(0x594be4f529d6f648a8d2601,52,52),(0xfcc3d6963923d37dac95eb,52,62),(0xe71dab20ebe1a82bb0fe88,53,59),(0x268594516eda7759450ba86,57,59),(0x5fceeb0ced0f27b7e9f339,58,58)]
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
theorem conclusion : AffineWireTree.Solves t16852 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16852

namespace W113Vega13.C00.N16854
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16854
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16854.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x11d76b2726b59b598b85f836,0x1110020001111,[.raw 2 0x15fff55 29 0x1380205401e3c1e3b05361e340a31192f052b01270a240a190c184119]⟩,⟨2,0x88be33a38e61cc188ea3742,0x1110010001211,[.raw 2 0x15f7f75 10 0x13802013c0130012c06]⟩,⟨2,0xe17944f3a9e79408f3f4578,0x1001102111000,[.raw 2 0x1f5f57f 13 0x13f013c0133012b0209012d02]⟩,⟨2,0x242713d525b741ecb50a0a6,0x1010010201111,[.raw 2 0x1df7f55 23 0xa3805370536053305321e241423021a08161e13013102]⟩,⟨2,0x1c530d107e7df19f859395a,0x1001010101112,[.raw 2 0x1f77757 21 0x140013f023801350133022e012b02010311012f02]⟩,⟨2,0xf7a500569ec736da7028b28,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x53675700f0349da79db095e,0x1121110000,[.raw 2 0x3f5d5ff 29 0x5401e3c1e3b05361e340a31192f052b01270a240a190c184119013802]⟩,⟨2,0xb2d72497603028f897b656e,0x20110101100,[.raw 2 0x3fd775f 12 0x13902013801320131020c08]⟩,⟨2,0x6be14c668c3b7cf78d51454,0x2101111000,[.raw 2 0x3fdd57f 10 0x13c0201380131013006]⟩,⟨2,0x5216542af3d3b2cf917dea48,0x120101010001,[.raw 2 0x37dddfd 32 0x12f023740143f0a3d05380a3637322d3004271e230e200e1a1016181001a01b]⟩,⟨2,0x1e858d1218bbfe898dc72c2a,0x1020110101100,[.raw 2 0x1fd775f 10 0x1370201380132013106]⟩,⟨2,0x8a80e93ce41a44f48ad3bd2,0x121001010011,[.raw 2 0x377ddf5 10 0x1380132013106013702]⟩,⟨2,0x4b0aa5e55eb536073d2c5212,0x1001020111000,[.raw 2 0x1f7f57f 19 0x14002053a1930052f052d192c0129161f3c0f]⟩,⟨2,0xb03c8cb4c7bcd76da663fc6,0x1001010121000,[.raw 2 0x1f7777f 21 0x140022330052f232c01291a21021d021902104611]⟩,⟨2,0x652c2a4109ee5429db95922,0x111001020011,[.raw 2 0x357dff5 29 0x13801320131060a40053f05380a360533052c1e24021a0618020f1e15]⟩,⟨2,0x1e06183316b6d2d8f19c746,0x10110001112,[.raw 2 0x3dd7f57 14 0x13d022404013e01380131020c08]⟩,⟨2,0x262df50c92541cf3778a44e0,0x1000110121100,[.raw 2 0x1fd775f 29 0xa40053f05380a360533052c1e24021a0618020f1e1501380132013106]⟩,⟨2,0x356cff8069ac358b2883150,0x110110001112,[.raw 2 0x35d7f57 14 0x13d01380131022408013e020c04]⟩,⟨2,0x7b6328541f92fa9e577c31e,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0x3e9f0c360a381926a6821de,0x1112010000111,[.raw 2 0x15f7fd5 10 0x1380131013006013c02]⟩,⟨2,0x1f923c4dc3fc0070c5cbd82e,0x11010002111,[.raw 2 0x3d77fd5 6 0x13d02013302]⟩,⟨2,0xffdec67de7f3e46586f3af0,0x110012000111,[.raw 2 0x35f7fd5 13 0x12d02013f013c0133012b0209]⟩,⟨2,0x1075659dba5f0f4c399069d8,0x1001010100112,[.raw 2 0x1f777d7 12 0x13e013a013806012f020304]⟩,⟨2,0x1662e2f7682f179bb25c30,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x388da1144d772515d6addda,0x110011020011,[.raw 2 0x35f5ff5 27 0x740043807360a34023307320a2f022c0224042304100f17013f02]⟩,⟨2,0x295c982f401e8d3a05c2fbfa,0x1001001110002,[.raw 2 0x1f7d5ff 14 0x13e020c04013d01380131022408]⟩,⟨2,0x8336ed6a52b13c343fc5998,0x1101001210001,[.raw 2 0x177ddfd 31 0x13e01380131020c080540053d0a3c053b05360532052e0a24022108101415]⟩,⟨2,0x10d56d57a7652eac50fddda0,0x1001010211000,[.raw 2 0x1f77d7f 29 0x1400201963e643832354b324b2c042a012764241421141d461001af17]⟩,⟨2,0x9a5b104a7a57961ce065d50,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x13e020c04053d0539053405310a220221021e06101411]⟩,⟨2,0xa5e9d2829c75f3a69eaf52,0x11001020011,[.raw 2 0x3d7dff5 23 0x1320205400a3805340a2c0a24041802120210020f1413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16854.length) := [(0x20b879140ad7963e9270a54e,13,46),(0x18afc843bfa46f7b1690d3b2,14,52),(0x7bcf74bb5ea368aa6a7479da,14,56),(0x2b7ffb651e6019f0b398621c,16,16),(0x2877b4c464e73e28fa0e5b98,16,18),(0x1a42b8a74f66220d64743c80,16,22),(0x77c3a505f59f3331c6f06422,16,63),(0x3febbbdf177fef0f62b5d394,17,44),(0x477245cc861ab7e2762c4534,17,58),(0x258d151f6c7f9a73dfbf2b04,18,35),(0x9f53e3303b1d5d3c56f5b96,18,44),(0x36f37b02fbc2dbf932604f8c,18,50),(0x1e47174ff88486ff7118740,19,19),(0x3e438d721ed6016c1107950,19,58),(0x1bd195152d5ede800492c256,20,59),(0x2c1bc268e4257ee96ca3b10e,21,46),(0xbe5f840686d2ddb59f16500,22,64),(0x40e445d3b09aeb1e25a034e0,23,50),(0x96f518bb97e34d14e7059a4,23,62),(0x79362b0811b7224970c28eea,23,64),(0x2b83f780fe6b8b03f3ab7944,24,50),(0x2723ccdea6aee130c5733a66,24,62),(0x2efd67c6e3ff811811761298,25,48),(0x7dab5a1d523108756ca879a2,25,63),(0x48e095181c1017001b23834c,26,56),(0x2ea82f36ee23321d4c5bdc38,26,64),(0x397ce76c040d953d7befa24,27,39),(0x125846976380f4a548e3579c,27,50),(0x588bfc3f2a283258eb099b68,29,29),(0x3a29824271142072211500,29,39),(0x54906103e0a7d12b7c8ef6c,29,49),(0x5b356a73f6c6120c9d0c782,29,59),(0x78bcebf3760ab5254ae559d8,31,54),(0x40ab8e411fc1d88be203a78a,33,51),(0x348ff2ebd247a3ff274a218,36,38),(0x14e423147448af002c832e4e,36,39),(0x51fe847c02ad9377b2a98ad,38,46),(0xcb5d8e18cc5e47490a264d1,38,51),(0xdebc978744d69949fea4d5,38,56),(0x7ab4f6e3463382e7de75df,39,39),(0x7d8b80e898e61dd4f701938,39,43),(0x895651c806c02a4ffa4560c,39,46),(0xfd1deb8039289028b893d32,39,47),(0x1cf75e1a6bf3eafaf72c6f4,39,53),(0x6d56acf1d0f7853e85e879b,39,54),(0x9d029ffd4c5d583591144b4,39,58),(0x33d9bc6734250d9fcca96fb,39,59),(0xe606e406ca8332b50193a8f,40,51),(0x47aff4b8a59775fa77a4f3c,40,54),(0xb802b29289298b6f41af77d,40,56),(0x30e749b892e5b251cc4da54,40,62),(0x801130c7c80bea9a5b83d4,40,64),(0x328debc7cf97a50b5011ec3,41,46),(0xbacef7de7109c514a98e158,41,56),(0x19299b631494fc12955e64f4,41,62),(0xeff3fc0da424194421e99be,42,46),(0x8335027f3c8b6666bc423ed,42,48),(0x5e4e35aa548e8e8f7d2e328,42,50),(0x5661b6edf2ef7226a27595c,42,56),(0x10acc595edb76f4afe48b847,42,64),(0xd744a261bd1a4ca6e7939842,44,63),(0x6a8f5bccb24a01765c522c4d,57,59)]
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
theorem conclusion : AffineWireTree.Solves t16854 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16854

namespace W113Vega13.C00.N16856
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16856
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16856.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3b969,0x110201010001,[.raw 2 0x35fddfd 10 0x12f02013c013a013806]⟩,⟨2,3931,0x121001010011,[.raw 2 0x377ddf5 8 0x132020b04013702]⟩,⟨2,45711,0x1121001010011,[.raw 2 0x177ddf5 10 0x132020c020b06013902]⟩,⟨2,0x2df03,0x20110101100,[.raw 2 0x3fd775f 10 0x139020132020c020b06]⟩,⟨2,2299,0x1120010001111,[.raw 2 0x17f7f55 34 0x13802643f193e193c01af3b4b3301fa32323102290328042701260a200a1d02ac1b]⟩,⟨2,90011,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13802013c02]⟩,⟨2,12608,0x1110010001112,[.raw 2 0x15f7f57 21 0x138020f3e053b05350a24041d0218021702131911]⟩,⟨2,0x1e6c1,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13f02012d02]⟩,⟨2,5906,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013c0138012c06]⟩,⟨2,41830,0x1101001210011,[.raw 2 0x177ddf5 16 0x13e013a013801330132020b0c013902]⟩,⟨2,32806,0x110012000111,[.raw 2 0x35f7fd5 13 0x12d02013f013c0133012b0209]⟩,⟨2,36915,0x1112010000111,[.raw 2 0x15f7fd5 8 0x130020b04013c02]⟩,⟨2,48128,0x1001010101112,[.raw 2 0x1f77757 17 0x13f013c02380133022e012b020d012f02]⟩,⟨2,14504,0x1101110002,[.raw 2 0x3f5d5ff 21 0xf3e053b05350a24041d0218021702131911013802]⟩,⟨2,59719,0x1101021010011,[.raw 2 0x177ddf5 8 0x134020c04013902]⟩,⟨2,48787,0x110011000211,[.raw 2 0x35f5ff5 6 0x12d02013f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16856.length) := [(5016,0,0),(9516,0,1),(10015,0,2),(10658,0,3),(9735,0,4),(10569,0,5),(9595,0,6),(9438,0,7),(9102,0,8),(10552,0,9),(10026,0,10),(10591,0,11),(9167,0,12),(0x30931d,0,56),(5033,1,1),(9647,1,2),(9722,1,3),(9807,1,4),(9631,1,5),(10181,1,6),(10658,1,7),(10268,1,8),(9470,1,9),(10006,1,10),(8913,1,11),(10707,1,12),(69329,1,39),(0xaed18,1,52),(4758,2,2),(9837,2,3),(10134,2,4),(9434,2,5),(10246,2,6),(10183,2,7),(9889,2,8),(9623,2,9),(10175,2,10),(8886,2,11),(10724,2,12),(0xf5eae,2,51),(4694,3,3),(10383,3,4),(9265,3,5),(10077,3,6),(9394,3,7),(10114,3,8),(9568,3,9),(10058,3,10),(9979,3,11),(9987,3,12),(0x2fca8c,3,35),(0x314a9,3,52),(0x29075f,3,59),(4967,4,4),(10136,4,5),(9636,4,6),(9725,4,7),(9473,4,8),(10551,4,9),(9737,4,10),(10182,4,11),(9812,4,12),(4575,5,5),(10422,5,6),(9893,5,7),(10253,5,8),(8919,5,9),(10399,5,10),(9208,5,11),(10324,5,12),(4678,6,6),(9797,6,7),(10123,6,8),(10277,6,9),(9677,6,10),(10822,6,11),(9136,6,12),(5167,7,7),(10720,7,8),(9690,7,9),(9506,7,10),(10165,7,11),(9927,7,12),(4928,8,8),(9880,8,9),(9698,8,10),(9267,8,11),(10367,8,12),(4806,9,9),(10182,9,10),(9085,9,11),(10783,9,12),(4896,10,10),(10863,10,11),(9035,10,12),(3905,11,11),(11104,11,12),(4716,12,12),(0x2d28e,13,46),(0x48dac,14,50),(0x541f5,24,46),(0x74689,24,51),(21092,24,62),(79199,25,56),(0x3003c,28,51),(67004,29,51),(0x54cd5,29,54),(0x4a4a3,31,56),(0x5dc22,33,51),(0x1aa79,33,52),(0x6ee31,34,54),(0x1c9794,35,46),(0x1f8632,35,65),(36739,36,39),(37353,36,49),(0x4a11f,36,50),(0xbe1ef,36,52),(0x13ca3d,36,62),(27376,38,46),(29300,39,44),(13135,39,50),(6982,39,54),(32207,39,61),(4801,43,44),(22350,43,54),(0x42b92,44,46),(0x6ca5f,44,56),(40957,44,62),(0x6bf28,45,56),(0x20cf33,46,50),(0x11b1d2,46,51),(0x11a81c,46,56),(0x14e3d7,46,59),(0x5c3a6,47,51),(0xa9a26,47,54),(0x1e2b3,49,51),(0x2b28a,49,54),(0x1a444,49,60),(0x2d61e,50,52),(929,50,64),(0x26a85c,50,65),(0x21332,51,52),(0xe41ed,51,56),(65397,51,61),(0x6f9e9,51,62),(0x118b88,51,65),(0xe7cf2,52,56),(0x208868,52,62),(0x2f0ad,52,63),(0x313f8,52,64),(0xd587b,52,65),(0x110dff,54,56),(0x58e5b,54,59),(0x1df51,54,62),(4442,56,56),(0xc692f,59,60),(0xf4280,59,62),(97708,59,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(415,![21,5,-11,-17,34,-16,-24,17,7,5,-31,-18,40]),(1453,![16,14,15,-28,9,-13,-8,-21,27,-8,-9,40,-20]),(257,![40,-34,-13,7,19,-15,3,-32,-23,1,22,-2,-5]),(81646,![3,-1,-2,-2,-3,1,0,-3,3,-2,2,4,-4]),(139,![33,-24,-24,-15,15,-31,25,-6,-5,-31,25,-40,25]),(1632,![17,-8,-19,-12,-20,12,20,-1,-1,-40,23,-1,-27]),(2286,![1,3,1,-4,2,-2,1,-2,1,-1,-1,4,0]),(767,![36,-40,-24,9,29,-35,-39,-27,22,9,33,4,-5])]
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
theorem conclusion : AffineWireTree.Solves t16856 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16856

namespace W113Vega13.C00.N16857
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16857
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16857.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xc041baa65c003275ffa06,0x1120010001111,[.raw 2 0x17f7f55 34 0x13802643f193e193c01af3b4b3301fa32323102290328042701260a200a1d02ac1b]⟩,⟨2,0x368d257f05ca8d2823e9e,0x1110020001111,[.raw 2 0x15fff55 29 0x138022d3c373b053632340f330a31192f0f2b0127021d0c1912185f19]⟩,⟨2,0x3841aea3fa5ee290463c6,0x1110010001211,[.raw 2 0x15f7f75 10 0x13802013c0130012c06]⟩,⟨2,0xee66049b30039f9529a7a,0x1020110101100,[.raw 2 0x1fd775f 8 0x137020132020b04]⟩,⟨2,0x34646ff3a792678e155fe,0x20110101100,[.raw 2 0x3fd775f 10 0x139020132020c020b06]⟩,⟨2,0x126a50043b3f83bb34130a,0x1000110121100,[.raw 2 0x1fd775f 23 0x541053805360a33052f0a24021a081814110132020b04]⟩,⟨2,0x1de44633cbb76555af7a3e,0x110012000111,[.raw 2 0x35f7fd5 13 0x12d02013f013c0133012b0209]⟩,⟨2,0x57508a73572fb8147b828,0x1001010121110,[.raw 2 0x1f77757 19 0x241033f013c023802340133012b020f012f02]⟩,⟨2,0x4b45ff4182e191aaa6a3c,0x111001020011,[.raw 2 0x357dff5 23 0x132020b040541053805360a33052f0a24021a08181411]⟩,⟨2,0x666909e1d93afc532eee4,0x1121110000,[.raw 2 0x3f5d5ff 29 0x2d3c373b053632340f330a31192f0f2b0127021d0c1912185f19013802]⟩,⟨2,0x3f0ffe34774e95c3d44ba,0x1001010101112,[.raw 2 0x1f77757 17 0x13f013c02380133022e012b020d012f02]⟩,⟨2,0x670bfa91d54311661c14,0x120101011001,[.raw 2 0x37ddd7d 35 0x13c0138012f0602c54101fa3f4b3e01fa3002290d276423019622500d01960c04bf15]⟩,⟨2,0x14e6d776fd7e0425be651a,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13f02012d02]⟩,⟨2,0x46aadcff9e5b7227ab288,0x110011000211,[.raw 2 0x35f5ff5 6 0x12d02013f02]⟩,⟨2,0x1094673167dbc5c6ec5286,0x121001010011,[.raw 2 0x377ddf5 8 0x132020b04013702]⟩,⟨2,0x18b1e840d65769c8eaf3e4,0x120101010001,[.raw 2 0x37dddfd 23 0x12f0205410f380533143201270a230a22081804161e13]⟩,⟨2,0x10206998f5ee90f1113a,0x1102111000,[.raw 2 0x3f5f57f 23 0x13c020a380a360533052f052c02190210060e0a0c1913]⟩,⟨2,0x39478f432cf14b5fc783c,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13002013c020b04]⟩,⟨2,0x5c2db10b446cae533ce1a,0x1020110100100,[.raw 2 0x1fd77df 14 0x13b020c04013c01380132020b08]⟩,⟨2,0x8a93d9e0fe83f37301d44,0x10011000211,[.raw 2 0x3df5ff5 8 0x13602013f020b04]⟩,⟨2,0x3a36dc5d774a65469b564,0x1001010120110,[.raw 2 0x1f777d7 16 0x141013f0134020c08013c0138012f06]⟩,⟨2,0x69f688c818a8b514e97ce,0x110011020011,[.raw 2 0x35f5ff5 29 0x194114391e3805362d341e331932192f0a240219020f060d4119013f02]⟩,⟨2,0x686f655857101787bf73c,0x10110001112,[.raw 2 0x3dd7f57 12 0x13d022404013e020c020b06]⟩,⟨2,0xfaa5c269faccfbe715fb4,0x101101210001,[.raw 2 0x375ddfd 30 0x531052f1e2e192c01280a1d0c123c0f0241013f013c02380133012b020d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16857.length) := [(0x159abfb7f8abcffce9b67a,3,40),(0x1934b23547f0d595ed28c,13,46),(0x38b36cec3a3e0c39bb7724,13,56),(0x1a3fe49221406c06e77ff8,14,46),(0xc5e6f601113744c31e970,14,52),(0x58d8da5f978f6f9374a68,16,16),(0x1e3893b24cfa590d08b430,16,56),(0x114ee2251f771edac7daa2,17,51),(0x36e84d227c6c7180c9be0,18,29),(0x2fa4797d817fa0fa87d964,20,65),(0x287073b8fe41435d5ac94,21,46),(0x265384a3787fbbd5f415f2,21,52),(0x582f9c1c4a6fb4e6c3d8a,21,56),(0x10d94339c5d366b74a1fb4,22,65),(0x3567f76fbf32064cb6b82,23,51),(0xa56ab2301f599ea25226c,24,24),(0x9bfaa11485014b00a3298,24,25),(0x6737bf1efeb659a4fcb3c,24,26),(0x176d4e197de696abc1ff6a,24,44),(0x88fcd282b0d006630f418,24,50),(0x7b8e0f5679b9767fc8f1c,24,52),(0x57a4c4c3429267e6fcb348,24,65),(0x1c72406d60b82ab52c0daa,25,46),(0x4001db0e165a9dc7841a6,26,52),(0x510bcd594a9b1d8284ae,26,56),(0x7f565088b86cf1f37c2fe,27,51),(0x38623d715bcee3e20573f2,27,65),(0x1060f13493f7c59db61644,28,36),(0x27536d441c846cb7450690,29,29),(0x457fcf6c879a1780c396cc,29,49),(0x679f75aef521b3b9ed030,29,53),(0x2c09c6eee310b1eb8e7228,29,60),(0x6ce75749b953b4f8b55c98,30,36),(0x166f876eb6f8eff6c8107e,30,56),(0x3326db0ccde2f84ecf7d8,31,33),(0x15be196e5d6c95ca3570ca,31,47),(0x26a329fd280cb90be30a96,31,54),(0x43253b27ff0647f95aa700,31,65),(0x140c1a9867f8a4d717d6e4,33,44),(0x87a9efb7b68b767d04998,33,51),(0x2330cdfa75c7f4870ab542,33,52),(0x3a4aa583457020bbbd2ee,36,38),(0xa95ae24246edab37a7660,36,40),(0x183378ee2111c82e067ad,38,51),(0x29077873184bd8a8c1f9,39,39),(0x1b19e13096dc7404c8126,39,43),(0x14739b1dce304dffeabe,39,48),(0x37255d328928ef7b8e2b4,39,50),(0x4fe0cb92bdd899ef6d62c,39,53),(0x23c3136858450c8dd29a7,39,62),(0x8861f827e33cfa618ac9b,39,63),(0x162165818963cb27914a0,39,64),(0x14d98337fd73ba915153e,40,47),(0x3bf59ec9e6cfe1cac6b07,40,56),(0x496b8ee9cd02e9317a395,40,61),(0xaa55392eccebae037f294,40,62),(0x280087960dde6240ac7d4,40,65),(0x38e9d2f86bca8e0197811,41,51),(0x133eae7f614d28188d241,41,56),(0xc0398c9afb755e955ab2d,41,62),(0x888f62b136832a18299b8,42,51),(0xa707147c1d20df830f1ed,42,56),(0x616c5fd4dc1c7a69fbe0,42,62),(0xac3f1e2d612594f2cdb8e,42,65),(0x86692114c90ef7a8116d02,43,43),(0x2beef9bb35abfa49865c6e,48,52),(0xdc4c5c35344e2f7dbd788,52,63),(0x29687ee75fef9f8833a030,57,65)]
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
theorem conclusion : AffineWireTree.Solves t16857 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16857

namespace W113Vega13.C00.N16859
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16859
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16859.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,30386,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x241ce,0x2110010001111,[.raw 2 0x35f7f55 10 0x13802013d013c013006]⟩,⟨2,0x1af27,0x1120010001111,[.raw 2 0x17f7f55 29 0x138020a3e3c3d233c553b0187321931012801260a1c18140a1101aa17]⟩,⟨2,99126,0x1110010001211,[.raw 2 0x15f7f75 10 0x13802013c0130012c06]⟩,⟨2,0x43e9a,0x110201010001,[.raw 2 0x35fddfd 8 0x12f02013a020304]⟩,⟨2,17660,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,19931,0x1121001010011,[.raw 2 0x177ddf5 12 0x13801320131020c08013902]⟩,⟨2,71194,0x20110101100,[.raw 2 0x3fd775f 12 0x13902013801320131020c08]⟩,⟨2,14233,0x1001210101110,[.raw 2 0x1f77757 8 0x13a020304012f02]⟩,⟨2,81343,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13c020c04012d02]⟩,⟨2,39877,0x1101001210001,[.raw 2 0x177ddfd 14 0x13e0133012e020c080139020104]⟩,⟨2,89785,0x1101001210011,[.raw 2 0x177ddf5 16 0x138013301320131012e020c0c013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16859.length) := [(3948,0,0),(8644,0,1),(7781,0,2),(7460,0,3),(7259,0,4),(8297,0,5),(7602,0,6),(8797,0,7),(8600,0,8),(7890,0,9),(7838,0,10),(6241,0,11),(9217,0,12),(4033,1,1),(7785,1,2),(7488,1,3),(8007,1,4),(8189,1,5),(7668,1,6),(7871,1,7),(7664,1,8),(8130,1,9),(8150,1,10),(7725,1,11),(7849,1,12),(29560,1,39),(4461,2,2),(8202,2,3),(8034,2,4),(7924,2,5),(7893,2,6),(7828,2,7),(7403,2,8),(8671,2,9),(8325,2,10),(8440,2,11),(6586,2,12),(4911,3,3),(8292,3,4),(7412,3,5),(8684,3,6),(8466,3,7),(8499,3,8),(7885,3,9),(8058,3,10),(8845,3,11),(6466,3,12),(0xe6197,3,24),(0xfffd1,3,43),(0x47bb7c,3,61),(0x4a12bc,3,62),(3905,4,4),(7905,4,5),(8292,4,6),(7886,4,7),(8511,4,8),(7619,4,9),(8241,4,10),(7886,4,11),(8838,4,12),(4124,5,5),(7864,5,6),(7706,5,7),(7698,5,8),(8139,5,9),(7935,5,10),(8140,5,11),(8283,5,12),(4211,6,6),(7789,6,7),(8258,6,8),(7665,6,9),(7970,6,10),(8773,6,11),(8146,6,12),(4581,7,7),(7733,7,8),(8441,7,9),(8131,7,10),(6280,7,11),(7016,7,12),(4227,8,8),(7335,8,9),(8082,8,10),(8931,8,11),(7375,8,12),(4461,9,9),(8096,9,10),(7423,9,11),(7183,9,12),(3857,10,10),(8539,10,11),(7509,10,12),(5542,11,11),(7954,11,12),(0x327f6,11,54),(5579,12,12),(76085,13,46),(0xb76cf,16,46),(76109,16,53),(0x26804,18,50),(0x23a39,18,52),(12810,18,56),(0x5deef,23,56),(2308,24,39),(0x94eed,24,46),(0x26e55,24,50),(0x728b0,24,51),(0x2e9e9,24,52),(0x57d51,24,54),(0xd92ca,24,60),(0x292be,27,56),(91510,29,54),(0x2a7bc,29,56),(0x619da,29,61),(0x42017,31,34),(26430,31,56),(0x44bb2,31,59),(4367,33,39),(0x35ab4,33,56),(84204,33,61),(0x9c7af,35,36),(23630,35,48),(21047,36,39),(0x178c3f,36,50),(0x39dbb,36,52),(0x2a41a0,36,61),(0x110b72,36,62),(33585,39,46),(61431,39,50),(32688,39,54),(58154,39,56),(99319,39,60),(0x10e85f,46,50),(0x1863f2,46,52),(0x195d21,46,61),(0x149b91,46,62),(0xddf35,47,50),(0x13b58b,47,52),(89469,48,50),(13964,48,52),(0x1b017,48,61),(0x405e3c,50,52),(0x1ac7ed,50,53),(66469,52,52),(0x1558cc,52,53),(0x21b46b,52,56),(0x2bcc7a,52,61),(0x309ac,53,59),(0x13f066,53,61),(76993,54,59),(0x4e673,54,62),(0x54760,56,60),(0x807d4,59,60),(0xcfcdc,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(940,![5,-3,-5,2,17,-7,6,17,-14,4,-24,-24,40]),(84,![35,-12,-12,-5,37,-8,6,-15,-18,-13,-17,40,-9]),(649,![40,-20,-35,3,-9,10,3,4,-11,-11,2,-25,13]),(1419,![12,-21,4,17,7,-8,0,-1,9,-15,11,10,-40]),(63215,![1,1,0,-4,0,-1,-1,-3,1,-1,3,1,0]),(47,![40,10,-38,-10,-18,7,-11,-8,29,-22,14,-6,-18]),(2298,![2,-10,7,9,-4,6,10,-30,-3,-3,5,40,-19]),(960,![40,-32,-24,-1,0,7,-8,-3,-12,-13,20,-9,-16]),(57852,![1,-1,0,0,2,1,-1,1,-3,1,-3,-2,4]),(3563,![1,2,-2,-4,1,-1,-1,2,4,-4,0,-3,2]),(2741,![1,-8,-12,-4,16,-3,12,-29,6,-21,-1,40,24]),(1875,![40,-14,-24,3,-9,1,3,-27,-3,-13,26,-1,-24]),(1455,![24,6,-10,-40,3,8,-15,-3,-12,-3,-5,-32,40]),(84,![9,-7,-14,26,9,-19,7,33,14,-8,-2,-40,-3]),(38,![1,-8,-28,15,27,-5,19,-13,16,-34,-15,32,40])]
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
theorem conclusion : AffineWireTree.Solves t16859 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16859

namespace W113Vega13.C00.N16860
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16860
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16860.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1a589,0x1110010001121,[.raw 2 0x15f7f5d 10 0x13802013e0132013106]⟩,⟨2,0x1d33b,0x1120010001111,[.raw 2 0x17f7f55 35 0x1380201963d7d3c02933b03a93219310528022703266422141d0a1c2814321103f41b]⟩,⟨2,2200,0x1210010001111,[.raw 2 0x1df7f55 6 0x13802013102]⟩,⟨2,20330,0x1110010001211,[.raw 2 0x15f7f75 10 0x13802013c0130012c06]⟩,⟨2,6369,0x1110010001112,[.raw 2 0x15f7f57 27 0x138020a3d0a3c053b05350f320f2f142e052b0a24041806122317]⟩,⟨2,39381,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13802013c02]⟩,⟨2,70026,0x1112010000111,[.raw 2 0x15f7fd5 10 0x1380131013006013c02]⟩,⟨2,67555,0x1121001010011,[.raw 2 0x177ddf5 12 0x13801320131020c08013902]⟩,⟨2,81381,0x110201010001,[.raw 2 0x35fddfd 8 0x12f02013a020304]⟩,⟨2,97223,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,78103,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,6367,0x121001010011,[.raw 2 0x377ddf5 10 0x1380132013106013702]⟩,⟨2,65598,0x1102111000,[.raw 2 0x3f5f57f 23 0x13c02143d14380f360221021f02190215020f0a0e2d13]⟩,⟨2,45515,0x1001210101110,[.raw 2 0x1f77757 8 0x13a020304012f02]⟩,⟨2,18069,0x20110101100,[.raw 2 0x3fd775f 12 0x13902013801320131020c08]⟩,⟨2,88157,0x1020110101100,[.raw 2 0x1fd775f 10 0x1370201380132013106]⟩,⟨2,86202,0x1101021010011,[.raw 2 0x177ddf5 8 0x134020c04013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16860.length) := [(2232,0,0),(4758,0,1),(4903,0,2),(4610,0,3),(4726,0,4),(4528,0,5),(4652,0,6),(4599,0,7),(4606,0,8),(4739,0,9),(4480,0,10),(4370,0,11),(4902,0,12),(2264,1,1),(4343,1,2),(4596,1,3),(4518,1,4),(4788,1,5),(4556,1,6),(4701,1,7),(4704,1,8),(4515,1,9),(4682,1,10),(4744,1,11),(4510,1,12),(2036,2,2),(4667,2,3),(4379,2,4),(4919,2,5),(4535,2,6),(4910,2,7),(4615,2,8),(4514,2,9),(4771,2,10),(4673,2,11),(4467,2,12),(2281,3,3),(4474,3,4),(4250,3,5),(4884,3,6),(4853,3,7),(4612,3,8),(4775,3,9),(5078,3,10),(4126,3,11),(4300,3,12),(0x1d733,3,39),(0x1e8452,3,59),(2340,4,4),(4898,4,5),(4480,4,6),(4581,4,7),(4720,4,8),(4307,4,9),(4310,4,10),(4910,4,11),(5152,4,12),(2248,5,5),(4616,5,6),(4259,5,7),(4656,5,8),(4471,5,9),(4460,5,10),(4970,5,11),(4908,5,12),(2349,6,6),(4789,6,7),(4630,6,8),(4711,6,9),(4790,6,10),(4460,6,11),(4328,6,12),(2416,7,7),(4431,7,8),(4980,7,9),(4955,7,10),(4015,7,11),(4235,7,12),(2347,8,8),(4575,8,9),(4512,8,10),(4860,8,11),(4658,8,12),(2423,9,9),(5103,9,10),(4123,9,11),(4071,9,12),(2499,10,10),(4074,10,11),(4036,10,12),(2959,11,11),(5316,11,12),(0x12687d,11,44),(0x28196,11,46),(0x148ae1,11,47),(0xa723f,11,54),(98679,11,56),(0x18364d,11,60),(2719,12,12),(0x977d1,13,46),(0x21736,13,56),(78891,14,52),(46631,14,56),(0xa3f84,14,62),(0x7a0db,16,46),(0x5735e,16,54),(0x56ad0,17,52),(0x6f61b,18,52),(48672,24,35),(7838,24,39),(0x24783,24,43),(0x8655e,24,50),(0x6106d,24,52),(9536,24,54),(0xf77b5,24,62),(0x6dd41,29,56),(0x993e5,29,61),(0x48f8c,31,50),(0x3def7,31,56),(0x51f2a,33,61),(0xb6f13,34,46),(0x59657,34,53),(0x46208,34,54),(0x59408,35,52),(94308,35,53),(0x60dbe,35,62),(25997,39,46),(31347,39,47),(50148,39,50),(25102,39,54),(12419,39,62),(0x5df1e,43,50),(0xc8509,43,62),(0x3f950,46,49),(0x2cd15,46,50),(33586,46,52),(96870,46,57),(0x5125b,46,59),(0x62fd8,46,61),(0x185b3a,47,50),(0x83c48,47,52),(0xdb18e,47,59),(0xf485d,48,50),(0xfcce2,48,52),(0x8e68c,48,61),(0x4257f,48,62),(0x74f2c,49,60),(0x3080a7,50,52),(0x147701,50,53),(0x5deb7,50,62),(0x1118b7,52,54),(0xb522d,52,61),(0x7a7bc,53,59),(0x660e6,53,61),(0x86b78,54,59),(0xec187,59,60),(0x830e1,60,61),(0x173a7c,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(937,![22,-17,-40,4,-16,17,-5,20,2,-10,7,-8,-2]),(3134,![5,-21,3,5,18,-1,3,9,-27,11,-17,-21,40]),(2021,![3,7,5,-40,-14,-1,-11,0,-8,11,17,-18,4]),(1379,![40,-10,-39,0,9,4,-5,11,1,-20,-8,-35,30]),(897,![20,-15,-2,-4,10,-1,-13,-3,17,-30,12,13,-40]),(752,![2,-3,-1,19,-17,-12,9,23,-6,20,25,-40,-31]),(1510,![4,-4,-3,40,8,15,-5,2,-5,6,-20,8,-7])]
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
theorem conclusion : AffineWireTree.Solves t16860 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16860

namespace W113Vega13.C00.N16862
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16862
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16862.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1165fde44d53a17aa,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x39a8109c3170fcdca,0x110001020011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0xcc1034c769a85c0,0x1121001010011,[.raw 2 0x177ddf5 12 0x13301320130020b08013902]⟩,⟨2,0x3b7053fa8d738ade6,0x121001010011,[.raw 2 0x377ddf5 8 0x132020b04013702]⟩,⟨2,0x9bc10326de37460e,0x201101110000,[.raw 2 0x3f5d5ff 6 0x13102013802]⟩,⟨2,0x9ac54fa1862b1d5a,0x20110101100,[.raw 2 0x3fd775f 12 0x13902013301320130020b08]⟩,⟨2,0x50d04295326bd998,0x1021110101100,[.raw 2 0x1f5775f 25 0x53a0539193705311e300127081c0a18021402123715013b02]⟩,⟨2,0x51011818086b33be,0x1101102111000,[.raw 2 0x175f57f 8 0x133020904013602]⟩,⟨2,0x838bf2d58c074be22,0x1210010001111,[.raw 2 0x1df7f55 6 0x13802013102]⟩,⟨2,0x1d7e13885c6f692e,0x10012000111,[.raw 2 0x3df7fd5 8 0x136020133020904]⟩,⟨2,0x1666e41858c5ffbd6,0x1101001210011,[.raw 2 0x177ddf5 14 0x23301320130012e020b0a013902]⟩,⟨2,0x205d90863abba4064,0x1000110121100,[.raw 2 0x1fd775f 21 0x13b013802360233022402220218040f0132020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16862.length) := [(0x290b06204467853a08,1,14),(0x1110b6596f940bb8ac,1,47),(0x1cc2ff486f05af6ce8,1,49),(0x5ca9b8a7b208320728,3,43),(0x80f4c68ec26ba4f1fc,3,49),(0x7570a7da1654c8b266,12,51),(0x3dd95ea9223066f8c,13,46),(0x95d99af8f3fc3347a,13,58),(0x27322bd0b8c77a978,14,24),(0x118a6acd8cd4d9cee,14,51),(0x8d02d17dd8476d764,14,59),(0x334d29b6119f302d0,15,46),(0x5eec0669194f721e6,15,58),(0xd1147764bb331c3a8,16,36),(0x29cf2e88d639db3f2,16,46),(0x4b27b70cfd659720e,16,56),(0x30755ee905c2146f8,16,58),(0x1549955bc829e90c,17,51),(0x239d67ad108978860,17,52),(0x1266980cf3829a338,20,36),(0x45a8b8fd1f1ee4c3c,22,36),(0x2f46255ad606340a0,24,24),(0x4b46e674776981ac,24,39),(0x473abfdcbf911fa58,24,46),(0x3e545a6c266859168,24,51),(0x7e6f36263a41f7ab0,24,52),(0x1770cd293ed6cb6ea,24,53),(0x160116a283e397ba1c,24,54),(0xe54f25eb02683349a,24,56),(0x9e5f6e70e4c1bc9de,24,58),(0x22d45c7e8f8f7261e,25,46),(0x25bf193aa1344eecc,25,58),(0xa4495388d42f0e006,29,49),(0x116701e8c119f01256,29,59),(0x6ce83f9e53b3c613a,30,58),(0x21077bfd88ad56be,33,39),(0x42ca74e6614fdc898,34,52),(0x30d4c00b157209e86,36,41),(0x78ab7d1e2577fada,36,42),(0x1d2ba566722686311a,36,43),(0xd8379f1b0eb63e71c,36,55),(0x56fb03576bc1a43d8,36,57),(0x3bb3df871ae066d586,36,59),(0xaca296dee8bafd7,39,39),(0x109351171c6c4de8d,39,44),(0x1596e6ed4c2c96f42,39,46),(0x288687d2043391c9,39,54),(0x15c277d0efdcb02d8,39,57),(0x29bf95783a87cfaf9,39,59),(0x2e4a893521dd57cc6,41,46),(0xcb8032b37b181313,41,58),(0x1e71cb90b10c51ca4e,43,43),(0x1588907a8d6ce80d71,43,48),(0xcac06629704d5ec58,43,50),(0x3497d554064be2e48c,43,56),(0x560339686b3f00be,44,44),(0x8f160a063798b722,44,51),(0xb9f883cb278bfce4f,44,52),(0x28f83b837cc396387,44,54),(0x4f6f9493911e29f04,46,50),(0x2647f6c2f2ce22e91,46,54),(0x264dc9a815dba5f6d2,46,59),(0xa56e662835b836412,48,51),(0x3d578c9e1df2d23361,48,52),(0x36de0b22f223d97189,49,50),(0x17f026002d87755a84,49,53),(0x288cdac38ca195679,50,58),(0x38b43064b73a44cd57,51,52),(0x163cfbd3d2a27516e1,51,56),(0xa2273ef9a493d5a63,52,56),(0x15101a15e54caa4d36,52,58),(0x62f7ce0edb1a0fa32,53,54),(0xa2bf4556c256d2ab6,53,59),(0x6f75f93b2bb48854b,54,54),(0x1c62a9a4b2ea2fc0f5,54,56),(0xcf79bf6c92021d23b,56,56),(0x21f545aa919e30688f,57,58),(0x6c76ccc7a6167b4ec,58,58),(0x1fd548aa0b2b0e557e,58,59),(0x19dbdcb88b8248fb73,59,59)]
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
theorem conclusion : AffineWireTree.Solves t16862 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16862

namespace W113Vega13.C00.N16863
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16863
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16863.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x11d5f59d3dbb41e2bea75de,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x162d367594dadc61953eb68,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013b0133013206]⟩,⟨2,0x2647230461306920a677c62,0x110201010001,[.raw 2 0x35fddfd 8 0x12f02013b020104]⟩,⟨2,0x21a8aadb643e22a32b00fa2,0x121001010011,[.raw 2 0x377ddf5 8 0x132020b04013702]⟩,⟨2,0x522d0683afce80c8fe5686,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13b0133013206012d02]⟩,⟨2,0x12a6426194272ff6050776,0x201101110000,[.raw 2 0x3f5d5ff 6 0x13102013802]⟩,⟨2,0x98a39afdc09fef7c2b9948,0x1101110002,[.raw 2 0x3f5d5ff 14 0x13b01330132012f012e0a013802]⟩,⟨2,0xbacd6fcf8328691b98cee2,0x20110101100,[.raw 2 0x3fd775f 12 0x13902013301320130020b08]⟩,⟨2,0xdf0feaeec2b1cedc4b8c76,0x1020110101100,[.raw 2 0x1fd775f 8 0x137020132020b04]⟩,⟨2,0x233d1b10577f09a9ca08fa2,0x1110010001211,[.raw 2 0x15f7f75 10 0x13802013b0132012c06]⟩,⟨2,0x17f354f8fbf60462a633404,0x1002110101100,[.raw 2 0x1fd775f 8 0x13b020132020b04]⟩,⟨2,0x2e5bc932a9eef1eca446fc,0x112001010001,[.raw 2 0x35fddfd 12 0x13a0131013006013b020104]⟩,⟨2,0x31a18e5700baca1dbc9b76,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x7b08b37ae9af6d9004700,0x1101110200,[.raw 2 0x3f5d5ff 10 0x13b0132012c06013802]⟩,⟨2,0x64e59b935faa88cce55b56,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x23301320130012e080139020b04]⟩,⟨2,0x4c5259d2df14cda2fdbd4a,0x1101001210001,[.raw 2 0x177ddfd 16 0x13a023301310230012e0a0139020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16863.length) := [(0xebf517081960db5be05270,1,39),(0x7f40d23ec6d8c5e1411550,1,42),(0x5f3acd1abba63e2df780d08,14,56),(0x7fac00b6ebd1796dab8ccc0,15,46),(0x52da2df64ed79f4d44cc76,15,54),(0x4c8bcea97c72c95637aba04,15,58),(0xdecd2ab06dc5eb80cf4f99c,16,36),(0x12e8394103ec3fdadb5284,16,39),(0x13c74889cc15bf3f52f7afa,16,53),(0x3ff93b1aad1fb4f0e19d854,16,58),(0x3d5a07f84612f6628e90984,16,59),(0xd6de8f19904571a05dda86,17,44),(0x1bba4a1d5d5bbfe0eab7cce,17,52),(0x2a3ececdf9490513fc2f9d8,18,50),(0x5141de524c92cc44059256e,18,51),(0xf62387121fc2d7fffeed5a,19,51),(0xfbbf9cb50a8509676a05dc,20,36),(0x15b171ef08b803253532870,20,59),(0x46407cbebcccbb7d5d9344,21,36),(0x2dfbb3d9f94979c43d98c2c,22,36),(0x786a4472d5bcc33678d39c,22,46),(0x98ba8ef34b24d6258590f8,22,51),(0x16c744fa5ee91eeb0d93ffc,24,24),(0x110529984b7d788492f7a4,24,25),(0x51bb380c36d164d78549cc,24,39),(0x91fee4da876127d0df5805a,24,51),(0x368046defa1ec7ce678ce4,24,52),(0x588cecf382cfa06286e6612,24,54),(0x3554254dec96d90013f861c,25,43),(0x14e595bc838fd6cc7832a34,25,48),(0x2bdd7142095cc61ca103498,25,56),(0x45c5db0e3f76cf009ab4612,26,52),(0x25fe1fd8dc21c694320a3a,26,56),(0x1a5819582f6f0a34ffe0eb4,26,59),(0x1d30c32e4933c787948f044,28,46),(0x59faf2701bf1bb872a4b0c,29,29),(0x29e19d6f5fdd8b781f93be8,29,49),(0x16352247468668c4964cece,31,48),(0x249bee69a0ae167f9a1b20a,31,50),(0x9909beb55ab3f19107d61a,31,54),(0x73360ef31073d3e7abd845a,31,58),(0xf85979ad78bae4ebf2a544,32,46),(0x3e2d68b370287ffdee840e4,33,44),(0x76edbde68da0116ff0e4e0,33,58),(0xdd3f016df59bf8d8a5138,34,39),(0x253e4a04fcc363613b5dd1e,34,53),(0x9ba346edc36ded4aeaace,36,39),(0xbb0e40423bae1d83a26d1c,36,41),(0x11069f5dde02d48d11d48c6,36,42),(0x1947c2aaa821e85eac2406e,36,55),(0x3fb5802f2e1e6e89fc89c5,38,46),(0x186c227b58498b59b11ccb,38,51),(0x70741f4ef7ce3ea2e9a85,39,39),(0x9de6e82b9b4634fcf28bd5,39,44),(0x332b92813e89ab3fb95ff9,39,46),(0x2b0a2f65590095011cc9b0,39,49),(0x81fb522587ba98d54de6cf,39,50),(0x580586e6ac553a3d56d364,39,57),(0x328b3af4c5d7a24d9def3,40,50),(0x896e8c1b414b80f431fd12,40,58),(0xcd8e24bf8d592725f9a56d,41,46),(0x31ef60b43391481fca1a58,41,51),(0x903c6a09811116f61c3f35,41,58),(0x39b255acd23f7110a1a6ca,42,46),(0x45306fe24d6961339ba2c4,42,58),(0x8e2ffdba63fedd33fbdc290,43,43),(0x574d6d9f5fb2e2905516a3,44,44),(0xb298b379e86349c93c08e9e,44,52),(0x9010929a20beb19c8e813b,46,46),(0xba43339e19c02535554a88b,48,52),(0xbd78ae6c2703c623a8f46c4,49,50),(0xf21b244bcf8382ac17c9155,50,52),(0x6e1b7eb7859002ba65d5609,50,59),(0x27a7a4310d9c0b5bfb4b239,52,52),(0x50329fda81b1147e73d09f4,54,57),(0x105b0333f383ddf62c0ec85,57,57)]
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
theorem conclusion : AffineWireTree.Solves t16863 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16863

namespace W113Vega13.C00.N16866
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16866
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16866.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4d4b0,0x11012000011,[.raw 2 0x3d77ff5 8 0x13a020133020204]⟩,⟨2,41049,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,80424,0x121001010011,[.raw 2 0x377ddf5 8 0x132020b04013702]⟩,⟨2,0x38a3e,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,45834,0x1110012001111,[.raw 2 0x15f7f55 10 0x12d020c020306013802]⟩,⟨2,75729,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13802012d020c020306]⟩,⟨2,44671,0x1020110101100,[.raw 2 0x1fd775f 8 0x137020132020b04]⟩,⟨2,91054,0x1102111000,[.raw 2 0x3f5f57f 10 0x138020304012d020c04]⟩,⟨2,12601,0x1001102111000,[.raw 2 0x1f5f57f 10 0x138020c020306012d02]⟩,⟨2,1051,0x1112010001111,[.raw 2 0x15f7f55 10 0x130020b020306013802]⟩,⟨2,48298,0x1010210101100,[.raw 2 0x1df775f 10 0x1370201390131013006]⟩,⟨2,2987,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,7711,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16866.length) := [(23445,0,0),(46748,0,1),(47135,0,2),(47442,0,3),(47004,0,4),(46844,0,5),(46530,0,6),(46774,0,7),(46149,0,8),(46841,0,9),(46140,0,10),(47126,0,11),(47584,0,12),(23237,1,1),(46485,1,2),(45960,1,3),(46623,1,4),(46282,1,5),(46894,1,6),(46668,1,7),(47218,1,8),(46726,1,9),(47364,1,10),(46352,1,11),(46101,1,12),(23496,2,2),(46745,2,3),(47096,2,4),(46299,2,5),(46695,2,6),(46715,2,7),(46447,2,8),(46901,2,9),(46629,2,10),(46825,2,11),(47150,2,12),(22850,3,3),(47101,3,4),(45398,3,5),(46977,3,6),(46608,3,7),(47139,3,8),(46740,3,9),(47724,3,10),(46182,3,11),(46503,3,12),(0x3fada0,3,35),(0x24fef1,3,48),(0xa98d6,3,54),(0x1afa30,3,57),(23594,4,4),(46641,4,5),(46484,4,6),(46743,4,7),(46176,4,8),(47049,4,9),(46183,4,10),(47167,4,11),(47377,4,12),(22966,5,5),(47002,5,6),(46614,5,7),(47554,5,8),(46684,5,9),(47806,5,10),(46112,5,11),(45659,5,12),(23371,6,6),(46750,6,7),(46717,6,8),(46541,6,9),(46680,6,10),(46697,6,11),(46767,6,12),(23353,7,7),(46772,7,8),(46712,7,9),(46808,7,10),(46670,7,11),(46643,7,12),(23433,8,8),(46349,8,9),(46572,8,10),(46639,8,11),(46458,8,12),(23636,9,9),(46198,9,10),(47202,9,11),(46894,9,12),(23126,10,10),(46749,10,11),(46963,10,12),(23403,11,11),(46673,11,12),(0x65895,11,26),(0xdc284,11,34),(0x256de5,11,35),(0x1818e6,11,44),(0x31944,11,46),(0x49f03,11,48),(0x4f4b4,11,50),(0x3b05e,11,52),(0x1b1103,12,12),(0x142378,12,48),(0x34f23,13,46),(0x6ba47,13,57),(48725,14,34),(0x26195,14,50),(3356,15,39),(0x28ece,15,58),(63379,16,31),(0x36476,16,36),(0x89c35,16,47),(39698,16,53),(0x47880,16,54),(28474,16,55),(0x38b8e,17,44),(0x279c6,17,51),(0x86c02,17,57),(0x39be3,18,35),(11589,18,44),(12603,18,57),(48231,23,57),(89526,24,34),(0xde7c8,24,35),(0x4bcc9,24,46),(0x704f8,24,48),(0x309c6,24,50),(0x5cb06,24,57),(0x370a8,29,51),(0x34a68,29,54),(0x3a62b,29,57),(0x19ffb,31,34),(24799,31,50),(0x21a1a,31,57),(0x6af8e,32,57),(2060,33,57),(0x35bd6f,34,36),(3730,34,39),(0xe256b,34,45),(0x1769af,34,46),(0x1d32ee,34,51),(0x9f53c,35,53),(7949,39,54),(27519,44,47),(0x5e121,44,53),(0x1fecd7,45,48),(0x291bfb,46,50),(16106,46,52),(0x615f4,47,47),(0x8b64a,47,50),(23329,47,51),(0xb1148,47,54),(0x9afd0,47,56),(0xcbabb,47,57),(0x19dcbd,48,51),(0x138ed2,48,52),(0x174561,50,51),(0x7d20d,51,56),(0x339de,52,57),(0xb77c2,52,58),(0x9f4ad,54,58),(54333,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x349fb,![1,-1,-3,1,0,0,-1,4,0,0,0,0,-1]),(463,![33,-17,26,8,35,-30,-7,-1,-31,24,-20,20,40]),(94031,![1,-1,1,3,-1,-1,1,0,0,-4,2,-2,3]),(165,![12,-6,9,27,-9,-10,10,-1,3,-40,25,-24,29]),(1247,![17,-23,-3,-40,10,-39,7,-4,17,6,32,-15,-18])]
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
theorem conclusion : AffineWireTree.Solves t16866 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16866

namespace W113Vega13.C00.N16867
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16867
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16867.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x34a5d6bce792c76888df2a,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013a02]⟩,⟨2,0x448c8ba64edfdfc94f2cde,0x1100100111200,[.raw 2 0x17df57f 8 0x13a020136020904]⟩,⟨2,0xc43d0033ebba4428701a4,0x11011020011,[.raw 2 0x3d75ff5 8 0x132020704013a02]⟩,⟨2,0x82c8cd1da3fa5058db5b12,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x43b8c34d9829282ad607b6,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13802012d020c020306]⟩,⟨2,0x3fa105a596e8039b24c208,0x1101210000,[.raw 2 0x3f5ddff 14 0x138020139013701300223020b0a]⟩,⟨2,0x1e368bffa2b8278d6ba304,0x1020110101100,[.raw 2 0x1fd775f 8 0x137020132020b04]⟩,⟨2,0x58e906dd76495d271d8a96,0x121001010011,[.raw 2 0x377ddf5 8 0x132020b04013702]⟩,⟨2,0x1f8d5ff6626ff1f0cd3e8c,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x44831848356daded4f547a,0x11011000211,[.raw 2 0x3d75ff5 8 0x136020904013a02]⟩,⟨2,0x16e9cad277f6fe95e19c6c,0x1001100111200,[.raw 2 0x1f5f57f 12 0x13a01380130020308012d02]⟩,⟨2,0x10e300f6749232dbe4f564,0x1112010000111,[.raw 2 0x15f7fd5 10 0x130020b040138020304]⟩,⟨2,0x1ef971b8ce942fbc3fd62,0x1112010001111,[.raw 2 0x15f7f55 10 0x130020b020306013802]⟩,⟨2,0x124150f7a8081348846718,0x2101111000,[.raw 2 0x3fdd57f 10 0x1380203040130020b04]⟩,⟨2,0x22a041ecb4ba112ea2f968,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xbf6d762dcaaa9ecce8efe,0x1110010201111,[.raw 2 0x15f7f55 14 0x139013701300223020b0a013802]⟩,⟨2,0x14d45278c37580c37864be,0x1101211000,[.raw 2 0x3f5dd7f 12 0x138020304012d0222020c06]⟩,⟨2,0x5392d8053ba9b608c8ccc,0x110011000211,[.raw 2 0x35f5ff5 12 0x12d02013a01380130020308]⟩,⟨2,0x1a2553836ec032ae3324d6,0x1201110000,[.raw 2 0x3f7d5ff 12 0x13802013901370130020b08]⟩,⟨2,0xb845ed8d560326f2904b0,0x101201010011,[.raw 2 0x377ddf5 10 0x1390131013006013702]⟩,⟨2,0xcbf4a814e732839e9b282,0x1110210001111,[.raw 2 0x15f7f55 12 0x13901370130020b08013802]⟩,⟨2,0xe7cd42f44ee500747eb8,0x1012010001111,[.raw 2 0x1df7f55 8 0x130020304013102]⟩,⟨2,0x69bcd497ae004efb942a6,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16867.length) := [(0xc11f9d377c1bdceb6d66c,3,39),(0x32f3196c1ed7d07b011d80,3,40),(0x34b4742223fc133b1bb9e84,3,52),(0x7924e67353dca13516eae6,15,46),(0xc071ea0d5f518be43ebeee,15,57),(0x2545cc490eea83786757b98,16,34),(0x53509ead57e92b004b5878,16,36),(0x77aa841b0a939a08d67886,16,46),(0x180e32d26e6b49c1fe29108,16,47),(0x4360e2adbcdd262c8dfd44,16,57),(0x262c2dc8c92354ded6cd8fe,18,50),(0x5157c23193cc3aa034a8dc,18,51),(0x113e2ac257129092a89d6a4,18,52),(0x2ee158af0e8844228c9802,18,56),(0x19100e5b6dbfe9528826a,19,51),(0x2e246d56036461727a1ca4,20,35),(0x1bec5d06720df8fe8050484,24,35),(0xe993412d0868628b6cfc92,24,51),(0xfd346ca9c5c44214d653ca,24,52),(0x2805bc7b2bb6d717a409a8,24,58),(0x3a2c1c767fe3711e795b8,25,34),(0x36f9c3cc6725b8817047f2,26,46),(0x513f00c55622d578c10dd2,26,57),(0x13d7b50ceee71655f4d4aa6,29,52),(0x1c7c9bb908cdcb916ef68b2,29,54),(0x5317ed0fa87212b0820bdc,29,57),(0x65039f427f9c7f22dbd320,30,57),(0x71dfcf7b8a5c794eb6f094,31,47),(0x1a2df09928303b18b04fa0,31,54),(0x3d69b71983d148441b254,32,39),(0x72fdcee94c194fc0649abc,32,46),(0x1273485315b9a2daf5be308,32,57),(0x3c8074b3936e4d543a4d22,34,40),(0x3c513698b603d0245fa3326,35,46),(0x40e0dc68a4fbd8293f3e4f2,35,48),(0xd01c4bbb26018810cfd4e8,36,36),(0x3c833a2377811584bc1ce46,36,55),(0xfdddb2c815fef0dcac99,39,39),(0x74a3b2b5aed12c9e72d8f,39,47),(0x1d53f2cc9a5bcde0dffabe,39,50),(0x4645fbe45229e71d568f0,39,53),(0x1a15240f5b802dbd9699f8,39,54),(0x32c3c473713bc474d35d6,39,58),(0xb8299b1eefa76281d4561,40,47),(0x176b92a89c6087436539c5,40,54),(0xc7adce7dfdf29b3b8c07b,41,57),(0xe31a29f3dd0349efa21f90,43,43),(0xa54428c5b53c6db4176a47,43,50),(0xf54ff507dd0b2f46d38e20,43,51),(0x178cf882895dbccfe08e012,43,54),(0xa6eed4dafb05a9c61ff746,46,46),(0x23027fa9fb890016582bb6e,46,50),(0x2c560a2e8ab13d89c3e011,46,52),(0x15ab9cdd70e22e12f83f4f9,47,47),(0x5826b28be6ab6f4439190f,47,54),(0x54f82a2b6ce880aa4c527a,47,55),(0x2398442e42f942e53d3c431,47,56),(0x1289d45a5ac6b8ecf55104a,48,51),(0x340db34af5435862308f517,48,52),(0x22edee66906196671e18f1a,48,54),(0x301485b2dd2fc5ee52bf9b,50,57),(0x138e4a3e446c80b3da7273d,52,52),(0x199949248c9f11d5f1aa053,52,58),(0xc397d8579bee4c392dd6d8,53,54),(0x900c2162d801c6e18f02d,53,56),(0xdb7f2b2025802edd369185,55,55),(0x310a8ccfc49afac5478145d,56,56),(0x95c3e93db1b130a34f2925,57,57),(0x1c7b8a4a8096524385e1b9c,58,58)]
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
theorem conclusion : AffineWireTree.Solves t16867 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16867

namespace W113Vega13.C00.N16870
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16870
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16870.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x466d2,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x3e47d,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201330130012e020308]⟩,⟨2,0x25af5,0x110201000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,85702,0x121001010011,[.raw 2 0x377ddf5 8 0x132020b04013702]⟩,⟨2,45795,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013801330130020308]⟩,⟨2,0x213ae,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1380201330130012d020308]⟩,⟨2,34468,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16870.length) := [(4171,0,0),(8671,0,1),(8828,0,2),(8749,0,3),(8877,0,4),(8947,0,5),(8648,0,6),(8408,0,7),(8855,0,8),(9051,0,9),(8746,0,10),(8776,0,11),(7984,0,12),(4352,1,1),(8709,1,2),(8746,1,3),(8758,1,4),(8781,1,5),(8715,1,6),(8769,1,7),(8785,1,8),(8760,1,9),(8745,1,10),(8732,1,11),(8633,1,12),(4298,2,2),(8742,2,3),(8687,2,4),(8722,2,5),(8734,2,6),(9036,2,7),(8790,2,8),(8591,2,9),(8778,2,10),(8703,2,11),(8910,2,12),(0xbd9b7,3,3),(8741,3,4),(8728,3,5),(8743,3,6),(8736,3,7),(8744,3,8),(8746,3,9),(8742,3,10),(8735,3,11),(8740,3,12),(0x181be2,3,13),(0x3cfc7,3,15),(0x6837a,3,33),(0x3be003,3,35),(0x191292,3,47),(0x82640,3,50),(85930,3,51),(0x24b52f,3,54),(0x2024d2,3,58),(0xf0fe5,3,59),(4334,4,4),(8674,4,5),(8761,4,6),(8929,4,7),(8708,4,8),(8592,4,9),(8773,4,10),(8711,4,11),(9023,4,12),(4311,5,5),(8785,5,6),(8858,5,7),(8686,5,8),(8590,5,9),(8726,5,10),(8715,5,11),(9133,5,12),(4357,6,6),(8714,6,7),(8755,6,8),(8795,6,9),(8744,6,10),(8746,6,11),(8584,6,12),(4008,7,7),(8738,7,8),(9145,7,9),(8666,7,10),(8831,7,11),(8062,7,12),(4327,8,8),(8718,8,9),(8698,8,10),(8715,8,11),(8961,8,12),(4203,9,9),(8779,9,10),(8701,9,11),(9339,9,12),(4351,10,10),(8739,10,11),(8788,10,12),(4364,11,11),(8849,11,12),(0x26ec8,11,15),(58925,11,16),(0xa52ae,11,26),(0x212063,11,35),(0x39b7d,11,51),(0x4426d,11,54),(3597,12,12),(0x4ece8,13,52),(0x28022,13,54),(0x90389,13,59),(0x5ccdc,15,59),(0x3634c,16,45),(45751,16,57),(0x54298,16,59),(0x24587,17,52),(0xb0a1b,18,35),(0x2424a,18,52),(0x24ce0,19,52),(0x709f6,24,35),(0x204ba,24,47),(0x1dc70,24,51),(0x58d73,24,52),(0x1bd11,25,52),(0x1b580,25,57),(0x2d000,26,52),(0x353cf,26,59),(0x1951d,27,52),(0xb9b07,29,51),(97834,29,54),(0x34741,31,59),(64859,33,47),(0x1c0f7,34,45),(0x1a4978,34,46),(0x11de8b,34,47),(0x1fed2e,34,51),(0x122ea8,34,54),(0x976b7,34,57),(0x30278f,35,46),(0x29c019,36,57),(0x147901,36,59),(0x4b598,43,57),(0x1ad56,43,59),(0x98fa3,44,47),(0x301c1,44,52),(0xbf63d,44,58),(0x91317,45,50),(0x84760,45,58),(0x1f085a,46,47),(0x18a4f7,46,50),(0x5e455,46,51),(0x599d3,46,52),(95097,46,56),(0x1d1efa,46,58),(0x13d751,47,47),(0x8574c,47,52),(0x8e7ad,47,56),(0x154d30,47,58),(0x25a333,48,52),(0xeca55,48,57),(0x3b02e,48,59),(0xb490a,49,51),(0x18d34c,50,51),(0x60f10,50,54),(0x13061c,50,59),(0xb1b15,51,58),(0x5e6eb,52,57),(0x3ab0e,53,58),(0x60d2d,54,57),(27757,56,56),(0x4b930,57,57),(0x8f7e3,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1199,![11,11,24,-1,3,-12,7,-40,-16,10,-11,3,21]),(0x1d1bc,![2,0,-1,0,-1,-1,0,2,0,-2,0,0,4]),(2678,![20,2,-7,0,-8,-10,4,22,-4,-18,0,-3,40])]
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
theorem conclusion : AffineWireTree.Solves t16870 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16870

namespace W113Vega13.C00.N16871
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16871
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16871.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,28478,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201330130012e020308]⟩,⟨2,53227,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013b020104]⟩,⟨2,95816,0x120101010001,[.raw 2 0x37dddfd 10 0x12f0201390203020106]⟩,⟨2,29004,0x110101001210,[.raw 2 0x35ddf77 14 0x13a02013b01330130012f012e0a]⟩,⟨2,79852,0x110101000211,[.raw 2 0x35ddff5 14 0x13a01330130012f012e0a013b02]⟩,⟨2,78975,0x1001012110001,[.raw 2 0x1f775fd 14 0x13b0133012f012e012b0a013a02]⟩,⟨2,75349,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,24854,0x111001020011,[.raw 2 0x357dff5 10 0x132020b04013b022404]⟩,⟨2,0x1f095,0x1020110101100,[.raw 2 0x1fd775f 8 0x137020132020b04]⟩,⟨2,42240,0x1001010121110,[.raw 2 0x1f77757 8 0x13b020104012f02]⟩,⟨2,0x1ddc5,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13802012d020c020306]⟩,⟨2,3136,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1380133013006012d020304]⟩,⟨2,19861,0x1102111000,[.raw 2 0x3f5f57f 12 0x13802030401330130012d06]⟩,⟨2,7772,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13801330130020308012d02]⟩,⟨2,50708,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b02013b013a012f022208]⟩,⟨2,34263,0x1001010110201,[.raw 2 0x1f775fd 14 0x13b01330130012f012e0a013a02]⟩,⟨2,57494,0x1000110121100,[.raw 2 0x1fd775f 10 0x13b0224040132020b04]⟩,⟨2,4302,0x1110210001111,[.raw 2 0x15f7f55 12 0x1300224020b020308013802]⟩,⟨2,49893,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013801330130020308]⟩,⟨2,9215,0x1110012000111,[.raw 2 0x15f7fd5 12 0x1330130012d060138020304]⟩,⟨2,6126,0x1110010201111,[.raw 2 0x15f7f55 14 0x1330130012d022202030a013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16871.length) := [(791,0,0),(3299,0,1),(3864,0,2),(2624,0,3),(1654,0,4),(1564,0,5),(1771,0,6),(2080,0,7),(2176,0,8),(1895,0,9),(1650,0,10),(2984,0,11),(2000,0,12),(687,1,1),(645,1,2),(1039,1,3),(4433,1,4),(2146,1,5),(2482,1,6),(1383,1,7),(2282,1,8),(2100,1,9),(567,1,10),(1499,1,11),(3701,1,12),(1017,2,2),(994,2,3),(5324,2,4),(1312,2,5),(1124,2,6),(1542,2,7),(2557,2,8),(1683,2,9),(906,2,10),(1558,2,11),(3158,2,12),(354,3,3),(3460,3,4),(2795,3,5),(1992,3,6),(2198,3,7),(2186,3,8),(2513,3,9),(1406,3,10),(0x92eaa,3,11),(2648,3,12),(0x3a006,3,16),(0xc7aa4,3,35),(0x9c95f,3,44),(21336,3,51),(687,4,4),(409,4,5),(1377,4,6),(2208,4,7),(1801,4,8),(1759,4,9),(1620,4,10),(3740,4,11),(2312,4,12),(1413,5,5),(2839,5,6),(2588,5,7),(1916,5,8),(2418,5,9),(3633,5,10),(1999,5,11),(1342,5,12),(1463,6,6),(2354,6,7),(1786,6,8),(2644,6,9),(2169,6,10),(1914,6,11),(2419,6,12),(933,7,7),(2635,7,8),(1851,7,9),(2568,7,10),(1946,7,11),(1604,7,12),(865,8,8),(2394,8,9),(2533,8,10),(2116,8,11),(2094,8,12),(974,9,9),(2467,9,10),(2239,9,11),(1855,9,12),(1611,10,10),(1196,10,11),(846,10,12),(823,11,11),(3102,11,12),(0x4511c,11,16),(0x1350d9,11,34),(0xe5188,11,35),(0xa4cd8,11,50),(0xa5a11,11,52),(0x153b19,11,54),(0x2412b,11,57),(0x29a5d,11,58),(0x1ba184,11,59),(1505,12,12),(0x68c85,12,52),(29295,14,52),(0x9cf07,16,46),(0x6cbff,18,35),(5328,18,50),(0x37527,18,52),(0x7cb05,24,34),(0x92b83,24,35),(0x5ece7,24,51),(81444,24,58),(0x4814b,29,35),(15877,29,47),(0x62332,29,51),(29807,29,54),(0x2c999,31,34),(0x21471d,34,47),(0x24b802,34,51),(34594,34,53),(0x1257d6,34,57),(0x26c328,35,36),(13084,35,39),(0x3220c,35,43),(0x3e7da,35,46),(21091,35,52),(0xa1021,36,54),(0x10e859,36,57),(0xce804,36,59),(951,39,57),(0x1dc09,43,51),(31850,43,52),(0x5a384,43,57),(0xf4c28,46,50),(925,46,51),(0x4363f,46,52),(0xb097d,46,57),(0xc91d1,46,59),(0x7dcc0,47,47),(63027,47,50),(0x2d1cb,47,52),(0x4b94e,47,56),(0x184a2a,47,58),(0x113df1,48,52),(3244,48,54),(68778,51,56),(0x1b6c6,56,56),(0xd1452,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(14046,![0,2,-3,-1,-1,0,3,-4,-2,4,0,0,3]),(25054,![1,0,0,0,-1,-1,0,2,-1,-1,1,1,4]),(2369,![13,-3,-3,5,-8,-8,-2,18,-5,-14,6,7,40]),(347,![23,-40,-37,-14,39,7,4,-15,14,-9,-2,-18,6]),(11344,![2,2,4,0,4,-3,-2,-1,0,-1,-4,2,3]),(304,![16,23,38,0,36,-35,-16,-12,-2,-9,-40,17,30]),(283,![11,-39,31,-4,18,-11,-40,8,14,-14,26,-6,-33]),(883,![39,3,-12,18,-7,-34,-6,28,-40,12,40,-10,29]),(2634,![30,13,-23,-9,18,-13,16,-14,-4,1,0,14,-40]),(13,![10,-20,-21,-40,26,14,-9,11,-8,17,-18,-23,14])]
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
theorem conclusion : AffineWireTree.Solves t16871 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16871

namespace W113Vega13.C00.N16874
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16874
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16874.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xacfd60,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013b020104]⟩,⟨2,0x6b4b4d7,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x869f75e,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013b02]⟩,⟨2,0x68019dc,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x521684,0x1112010001111,[.raw 2 0x15f7f55 10 0x130020b020306013802]⟩,⟨2,0x4c120d0,0x1110012000111,[.raw 2 0x15f7fd5 10 0x13c0202040138020304]⟩,⟨2,0x349648e,0x1112010000111,[.raw 2 0x15f7fd5 10 0x130020b040138020304]⟩,⟨2,0x900e18,0x1001102111000,[.raw 2 0x1f5f57f 10 0x138020c020306012d02]⟩,⟨2,0x5729065,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13802013c0203020206]⟩,⟨2,0x29fa884,0x1110010201111,[.raw 2 0x15f7f55 12 0x13c02220203020208013802]⟩,⟨2,0x737ef50,0x1001010121100,[.raw 2 0x1f7775f 8 0x13b02012f020104]⟩,⟨2,0x5d12efc,0x1001010121110,[.raw 2 0x1f77757 8 0x13b020104012f02]⟩,⟨2,0x5dc014,0x1102111000,[.raw 2 0x3f5f57f 10 0x138020304013c020204]⟩,⟨2,0x1eddd5,0x1020110101100,[.raw 2 0x1fd775f 8 0x137020132020b04]⟩,⟨2,0x6ca6777,0x121001010011,[.raw 2 0x377ddf5 8 0x132020b04013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16874.length) := [(0x218c1,0,0),(0x4311a,0,1),(0x43680,0,2),(0x4323f,0,3),(0x43105,0,4),(0x436ab,0,5),(0x42fc0,0,6),(0x4364f,0,7),(0x43474,0,8),(0x430f0,0,9),(0x4355e,0,10),(0x4351a,0,11),(0x437a1,0,12),(0x21618,1,1),(0x4337a,1,2),(0x43277,1,3),(0x43114,1,4),(0x436c4,1,5),(0x432b8,1,6),(0x43985,1,7),(0x43424,1,8),(0x43127,1,9),(0x43570,1,10),(0x600d19cc,1,11),(0x43736,1,12),(0x21505,2,2),(0x43099,2,3),(0x43c2e,2,4),(0x430ca,2,5),(0x43e44,2,6),(0x43121,2,7),(0x43290,2,8),(0x43a07,2,9),(0x42d04,2,10),(0x42ed8,2,11),(0x431fa,2,12),(0x21579,3,3),(0x43803,3,4),(0x434ef,3,5),(0x43609,3,6),(0x43550,3,7),(0x43341,3,8),(0x437dc,3,9),(0x42d1b,3,10),(0x431e1,3,11),(0x43879,3,12),(0xe109f66,3,24),(0xafb9ff22,3,36),(0x2376b8d6,3,44),(0x4dce7125,3,47),(0x24d13b9f,3,51),(0x37c27b9d,3,54),(0x92f29310,3,59),(0xc8d3881,3,60),(0x214dd,4,4),(0x4372f,4,5),(0x42ba7,4,6),(0x437c1,4,7),(0x43618,4,8),(0x42b47,4,9),(0x43c76,4,10),(0x4325e,4,11),(0x436b5,4,12),(0x21808,5,5),(0x43833,5,6),(0x43237,5,7),(0x4320a,5,8),(0x438aa,5,9),(0x431ce,5,10),(0x431f5,5,11),(0x42fce,5,12),(0x213db,6,6),(0x4373d,6,7),(0x4359e,6,8),(0x42c80,6,9),(0x43a86,6,10),(0x43c0d,6,11),(0x436c3,6,12),(0x215a9,7,7),(0x4352d,7,8),(0x43454,7,9),(0x432fb,7,10),(0x4365b,7,11),(0x43105,7,12),(0x21879,8,8),(0x4387f,8,9),(0x4317a,8,10),(0x43466,8,11),(0x43266,8,12),(0x21474,9,9),(0x43bff,9,10),(0x435ab,9,11),(0x436a2,9,12),(0x2150c,10,10),(0x43298,10,11),(0x433fe,10,12),(0x210bb,11,11),(0x4348a,11,12),(0xef250e61,11,34),(0x8c22e1b8,11,35),(0x9248d054,11,50),(0x73151b97,11,54),(0x21724,12,12),(0x29a4290c,12,52),(0x45cdcf5,15,46),(0x4a685ec,15,60),(0x43a23d7,16,31),(0xffa448e,16,46),(0x8a56bc0,16,48),(0xa0c6127,16,53),(0x60b0330,16,60),(0x3056609,17,60),(0x15be507,18,50),(0xf310392,18,52),(0x3b8cab2,18,60),(0xb6c297c,20,60),(0x24c0d9bf,22,60),(0x8fb44d,24,24),(0x660c628,24,46),(0x8ecfd84,24,60),(0xdabf8c9,26,60),(0x617f700,29,51),(0x89221cb,29,56),(0x1b9d343f,29,60),(0x1c4785c2,31,35),(0x14f8f816,31,60),(0x121b82f3,33,60),(0x2c7e3541,34,53),(0x23ac7523,35,53),(0x2e46407,36,39),(0x5dcc235d,36,57),(0x524404,39,50),(0x55dddf,39,52),(0x4b4131,39,54),(0x3ca70a3,43,52),(0x2db5211,44,46),(0x63734cb0,46,50),(0x11bc5421,46,51),(0xfde538,46,56),(0x1a58452e,46,57),(0x57d27640,46,59),(0x10c897a8,47,51),(0x3bcf3b1,48,51),(0x359e3e92,48,52),(0xf8af259,48,54),(0x8370c3b,48,59),(0x3748e3ce,48,60),(0x282ca23,50,53),(0x2a92ba2,52,53),(0x87afd31,52,56),(0x1d1379a5,53,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x79b5754,![0,0,2,1,0,-2,1,-4,3,-3,3,2,-4]),(0x8aed5,![17,1,-32,14,23,-22,40,-14,-21,32,-4,-13,-26]),(0x113868,![3,15,-2,0,14,-1,-9,-18,-7,15,-2,40,-9]),(0x86c94,![22,12,-40,0,30,-14,40,-23,3,17,-22,-30,-14]),(0x31a993,![19,-2,-30,-3,4,-4,5,-23,17,-3,24,-1,-40]),(0x21b3f,![13,11,-3,-2,27,9,-3,-25,-11,0,-22,40,6]),(0xc6c5b,![8,16,32,40,-12,-16,-21,10,-5,-7,17,25,-24]),(0x43294,![8,32,11,-3,5,-4,-11,-40,9,-9,9,2,9]),(0xe8b99,![17,-12,14,19,19,-9,-19,11,-13,-13,-11,-9,40]),(0x14ab13,![18,-17,-40,-3,20,11,10,-23,-2,1,-1,-5,5]),(0x320912f,![0,4,1,0,0,-1,1,-3,1,0,0,1,-1]),(0x86ce5,![0,40,12,3,0,-9,6,-26,9,0,-5,13,-15]),(0x9abe9,![2,1,40,17,7,-10,-17,18,-15,-11,-13,20,16]),(0x497a1,![0,7,-9,-31,30,-13,12,15,-15,39,-40,7,1]),(0x182d82,![1,16,18,-2,-19,-10,-1,15,-8,14,4,-40,-3])]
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
theorem conclusion : AffineWireTree.Solves t16874 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16874

namespace W113Vega13.C00.N16877
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16877
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16877.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xa0c63b06cb09bb502da,0x2101001010011,[.raw 2 0x377ddf5 6 0x13e02013702]⟩,⟨2,0x655f90a0c5335be984c,0x1101002010011,[.raw 2 0x177fdf5 25 0x13e02053a0a390f380a370a3605330220061f021e1e031915]⟩,⟨2,0x2364fff936c85324c5c,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013c0133012d06]⟩,⟨2,0x32531ee34344f698940,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013b020104]⟩,⟨2,0x9788cff27f2e84fbc18,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013d0137012e06]⟩,⟨2,0x228b8e017de26ee6ce2,0x1101001010012,[.raw 2 0x177ddf7 12 0x13e020137012f012e020308]⟩,⟨2,0x10e331b5db7cf467d14,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13802013d0137012d06]⟩,⟨2,0x83ae15bab1810d88e2e,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13c020c04012d02]⟩,⟨2,0x1e891bcd29e07d7b72c,0x11001020011,[.raw 2 0x3d7dff5 10 0x13202013b0224020b06]⟩,⟨2,0x77749612b6478072b4,0x1001010121110,[.raw 2 0x1f77757 8 0x13b020104012f02]⟩,⟨2,0xee9700a1078c91360e,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x138020c04012d020304]⟩,⟨2,0x3889ad7e21926f533ce,0x1102111000,[.raw 2 0x3f5f57f 10 0x138020304012d020c04]⟩,⟨2,0x1adc336547100e2676a,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0xfecd3c52bd95e08788,0x1001010101112,[.raw 2 0x1f77757 10 0x13d0137012e06012f02]⟩,⟨2,0xca23b4820d4f62f7fe,0x1020110101100,[.raw 2 0x1fd775f 8 0x137020132020b04]⟩,⟨2,0x701fb1ddc780e4cdbaa,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d02013c020c04]⟩,⟨2,0xee61f8a7311ba2df76,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c040138020304]⟩,⟨2,0x1dc1ebf8c289eb0dfd4,0x1011010000211,[.raw 2 0x1d77ff5 10 0x13002013c0133012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16877.length) := [(0x54797fd7bf7d13f2998,3,15),(0x9185210793331d68ab0,3,26),(0x157e9c04f4d63af13bc,3,31),(0x43d6e50584f31789492,3,40),(0x108f3e4e40c0d380f4b60,11,51),(0x43ae416a8e0a434b45dc,11,54),(0x6c2543b353c11974ac0,13,46),(0x9486b853b492433fb5e,13,58),(0xd88abf4555cd51146e,13,62),(0x7e914822aeebdcf3d44,14,62),(0x2c3172f52f114addb80,15,61),(0xbd3980e094d1da3836c,16,36),(0xd528ab28c70d1c142,16,39),(0xed286fe280da09f3972,16,46),(0xb5e63f8c397dc80fa0e,16,48),(0x147a7fec043b4936046a,16,53),(0xa23c7a6554902643624,18,34),(0x30568e7bab9071290da4,18,35),(0x57efd2c70536b16dff0,18,52),(0xef7c4fb5fc6b3e13b1a,18,54),(0x8f28fc1d1996fee2e4,24,24),(0x77c717fa97b210d3fa8,24,36),(0xb81cba7849182c32db2,24,51),(0x12edec8a2a2eb4ed4976,24,58),(0x182d3246d5a2ff18aca0,24,60),(0x7b9b150e219b38c92f0,25,62),(0x1ab0594c7221a486cd8,27,34),(0x12cff7abb3d8e3722694,29,36),(0x160ccf0c3097d5f878ac,31,34),(0x3f801020cc8659f0a40,31,35),(0x15934bf4b3ed70faa01e,31,51),(0xc553fbf73b8e11489e4,31,52),(0x1d7ffb741e4981f8a16a,31,54),(0xd0a060ec8b7a6e75642,32,46),(0x4f27b253f6e7708c8b8,32,47),(0xbcd59feb98064b55e08,33,47),(0x21725266add5c887860,34,39),(0x3137a3719a9eaeed1a0,34,40),(0x393c30a245487216432c,35,46),(0x1420cf20d057f8a689f8,35,53),(0x1aa29cd70e16696fffe,35,62),(0x1c98e9e73994d957d28,36,39),(0x72cf626ca3083a60962,36,40),(0x4a54533607b8fa21f10,39,50),(0xc960258c5b5b53f997,39,52),(0x8b35a52902137e736e,39,54),(0x42f5e9215f7a948c1c,39,62),(0x3198bb251d8fad881df,40,50),(0x9b81458b42fb2efe0c,40,52),(0x6f1046f1eb7157935a,40,58),(0x62396eae21c94d72e57,44,60),(0x22fcfc3133a1f0743ccd,45,46),(0x90395d9261a0e5c660f,46,52),(0x15eb01b7fa8277ac6da,46,54),(0x24507162046e05568113,47,47),(0x272f8697931c6f040860,47,52),(0x27ab0bcfda12088f3f2,48,50),(0x1a08973b36bd5095f130,48,54),(0x30c45d0aa743a8e39000,48,58),(0xe9cd01953bf0acada26,49,56),(0x490e6fbd7fcb397f0347,50,53),(0x2a0b1a7128982ba41d9b,50,58),(0x23d86b0488265711ec4f,51,60),(0x64a137c4faea1d8a1a1,51,61),(0x2802745e7cfcdc8d0b3c,52,53),(0x2d5649575f8b958b18d,53,59),(0x164fd866befc06d4e566,54,61),(0xbfaf0c5d1ce1f2daab0,56,56),(0x69dc1f5b8c512b31159,58,58),(0x263201cf7fb47c94219d,58,59),(0x1230ee3aa2d6402f4ac5,59,61),(0x5aabff3472842515ea9,60,60),(0xed86b40787d9f421f0d,61,61),(0x2f2b2f4ff1670c923608,62,62)]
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
theorem conclusion : AffineWireTree.Solves t16877 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16877

namespace W113Vega13.C00.N16878
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16878
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16878.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2336280,0x1121001010011,[.raw 2 0x177ddf5 23 0x193d0f390f3205300f2f052c02130610020d1e13013e02]⟩,⟨2,0x6377855,0x1101021010011,[.raw 2 0x177ddf5 8 0x134020c04013e02]⟩,⟨2,0x14cb803,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013b020104]⟩,⟨2,0x61175ea,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013d0137012e06]⟩,⟨2,0x8796187,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013c0133012d06]⟩,⟨2,0x3fba84c,0x1101001210001,[.raw 2 0x177ddfd 16 0x13d01390133012f012e0a013e020104]⟩,⟨2,0x30caf0d,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13c020c04012d02]⟩,⟨2,0x41886ee,0x1001010121100,[.raw 2 0x1f7775f 25 0x13b020a3d053414320f2f052d052c28240a22041d06102815]⟩,⟨2,0x358c767,0x110101020011,[.raw 2 0x35ddff5 25 0xa3d053414320f2f052d052c28240a22041d06102815013b02]⟩,⟨2,0x3965de9,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d02013c020c04]⟩,⟨2,0x18abf74,0x1001010121110,[.raw 2 0x1f77757 8 0x13b020104012f02]⟩,⟨2,0x3eda4fe,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13c0133012b06012d02]⟩,⟨2,0x541843,0x1001010101112,[.raw 2 0x1f77757 10 0x13d0137012e06012f02]⟩,⟨2,0x72473e4,0x20110101100,[.raw 2 0x3fd775f 23 0x13e02193d0f390f3205300f2f052c02130610020d1e13]⟩,⟨2,0x27583c,0x1000110121100,[.raw 2 0x1fd775f 10 0x13b0224040132020b04]⟩,⟨2,0x28e444c,0x1110012001111,[.raw 2 0x15f7f55 10 0x13d0137012d06013802]⟩,⟨2,0xbce0c5,0x1110210001111,[.raw 2 0x15f7f55 12 0x1300224020b020308013802]⟩,⟨2,0xe4ee3c,0x1110010201111,[.raw 2 0x15f7f55 12 0x13d0137012d022208013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16878.length) := [(0x872ed,0,0),(0x10e6b8,0,1),(0x10e70f,0,2),(0x10e511,0,3),(0x10e5fe,0,4),(0x10e49d,0,5),(0x10e532,0,6),(0x10e676,0,7),(0x10e55c,0,8),(0x10e7ad,0,9),(0x10e570,0,10),(0x10e38d,0,11),(0x10e724,0,12),(0x87352,1,1),(0x10e859,1,2),(0x10e713,1,3),(0x10e4ae,1,4),(0x10e563,1,5),(0x10e516,1,6),(0x10e6be,1,7),(0x10e3e6,1,8),(0x10e6c7,1,9),(0x10e5f2,1,10),(0x10e565,1,11),(0x10e55e,1,12),(0x874c2,2,2),(0x10e81e,2,3),(0x10e409,2,4),(0x10e3ee,2,5),(0x10e2ed,2,6),(0x10e869,2,7),(0x10e3da,2,8),(0x10e6a7,2,9),(0x10e68d,2,10),(0x10e39a,2,11),(0x10e875,2,12),(0x87217,3,3),(0x10e655,3,4),(0x10e346,3,5),(0x10e57f,3,6),(0x10e687,3,7),(0x10e550,3,8),(0x10e92f,3,9),(0x10e52f,3,10),(0x10e0e4,3,11),(0x10e753,3,12),(0x5b08213d,3,51),(0x212c6649,3,58),(0x87346,4,4),(0x10e702,4,5),(0x10e64a,4,6),(0x10e5a0,4,7),(0x10e697,4,8),(0x10e48f,4,9),(0x10e5f0,4,10),(0x10e6c5,4,11),(0x10e606,4,12),(0x87356,5,5),(0x10e799,5,6),(0x10e3e3,5,7),(0x10e7d8,5,8),(0x10e5cb,5,9),(0x10e59f,5,10),(0x10e83e,5,11),(0x10e402,5,12),(0x87384,6,6),(0x10e49e,6,7),(0x10e823,6,8),(0x10e37c,6,9),(0x10e664,6,10),(0x10e9a3,6,11),(0x10e568,6,12),(0x873de,7,7),(0x10e3f9,7,8),(0x10e81a,7,9),(0x10e570,7,10),(0x10e0cf,7,11),(0x10e7f2,7,12),(0x87358,8,8),(0x10e4da,8,9),(0x10e5ac,8,10),(0x10e8a3,8,11),(0x10e2ba,8,12),(0x871d7,9,9),(0x10e703,9,10),(0x10e65c,9,11),(0x10e854,9,12),(0x872c4,10,10),(0x10e545,10,11),(0x10e508,10,12),(0x87695,11,11),(0x10df59,11,12),(0xda35f5c0,11,34),(0xdbf55ae4,11,36),(0xa474c57e,11,54),(0x1ed5b07c,11,60),(0x8737e,12,12),(0x6b75a6c,13,46),(0xf00c6b8,13,61),(0x1ea1c04e,14,61),(0x4974a96,15,46),(0x165028c0,15,61),(0x1cccf30,16,46),(0x115ca572,16,58),(0x50fd27c,16,61),(0xba70add,18,50),(0xf1de5e1,18,54),(0xa117d4a,19,61),(0x5e6ab78,24,61),(0xf1e41bd,29,36),(0x35650b25,31,35),(0xe9a0d06,31,54),(0x5eee4623,34,36),(0x208f6d8,34,39),(0x32fffb6d,34,47),(0x8d2a110,34,48),(0x4dbfcdaf,34,53),(0x1cddcbba,35,46),(0xb6c0f29,36,43),(0x123669e5,36,48),(0x49292a92,36,57),(0x5d46ab,39,50),(0xea81f5,39,54),(0x75107b,39,58),(0xdb6d334,43,52),(0x22ac2ff5,44,61),(0x25ce9b26,46,50),(0x35fe1daa,46,51),(0x1432192a,46,52),(0x53043a0,46,54),(0x2cd6798a,46,59),(0x33ae38fb,47,47),(0x28132e47,47,51),(0x33fd6347,47,52),(0xf528eba,47,56),(0x2556a3ea,47,61),(0x5137726,48,50),(0x21e38f1c,48,52),(0x213b0f9c,48,54),(0x786b5bb,49,61),(0xa024362,50,53),(0xaaaa195,51,58),(0x4e123135,51,60),(0x3c68d0f1,51,61),(0x10a82707,52,53),(0xcbcd3a3,52,57),(0x278864a1,52,61),(0x8f41fbc,53,54),(0x12057ca5,54,58),(0x3b2fcdbd,57,58),(0x29c50a9,57,60),(0x2da2c225,58,58),(0x16debf88,58,59),(0x405b7f6f,58,61),(0x294e47c6,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(23074,![23,-27,-4,40,-7,22,8,4,-24,-25,4,15,-25]),(0xbad6e,![8,-9,-6,20,5,-8,-6,19,-5,-7,2,-40,31]),(0x2f58cfb,![2,2,1,-1,-2,-4,2,2,-1,-2,3,0,-1]),(0x2b0692f,![1,-3,4,2,2,-1,-1,-1,-1,0,-1,1,-1]),(0x154c0a,![15,13,1,33,-12,-4,-28,24,0,-28,15,3,40]),(0x94313,![11,-3,-12,20,-10,4,19,-21,15,-38,20,40,-32]),(0x50391,![10,-32,-17,40,0,2,12,22,-15,-17,18,2,-5]),(0x9d5ef,![19,24,-40,-18,-8,-25,12,4,17,-8,34,-28,-1]),(0x99b51,![17,27,40,28,-19,-25,-37,31,-24,8,7,-34,37])]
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
theorem conclusion : AffineWireTree.Solves t16878 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16878

namespace W113Vega13.C00.N16881
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16881
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16881.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x552cf09,0x1001010121100,[.raw 2 0x1f7775f 8 0x13b02012f020104]⟩,⟨2,0x5603f10,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13c020c04012d02]⟩,⟨2,0x8324c3d,0x120101010001,[.raw 2 0x37dddfd 21 0x12f021e3f1e3e05391e3201260a160c140a035a11]⟩,⟨2,0x371e9cc,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013b020104]⟩,⟨2,0x24ead0e,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x289e279,0x1001010121110,[.raw 2 0x1f77757 8 0x13b020104012f02]⟩,⟨2,0x178ad01,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d02013c020c04]⟩,⟨2,0x1c308a3,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b02013f013e013c022f08]⟩,⟨2,0x3514788,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x28f9b0b,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013b02]⟩,⟨2,0x78366c6,0x20110101100,[.raw 2 0x3fd775f 14 0x13d020304013f0132012f020c08]⟩,⟨2,0x17bc8d3,0x1110010201111,[.raw 2 0x15f7f55 12 0x13f013e012f020008013802]⟩,⟨2,0x4488221,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13802012d020c020306]⟩,⟨2,0x36d7f2c,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13c0133012b06012d02]⟩,⟨2,0x1c2bc8b,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013c0133012b06]⟩,⟨2,0x284aaa5,0x1110210001111,[.raw 2 0x15f7f55 14 0x13f0130012f022402030a013802]⟩,⟨2,0x251c609,0x1101021010011,[.raw 2 0x177ddf5 10 0x134020c04013d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16881.length) := [(0x97659,0,0),(0x12e945,0,1),(0x12efc1,0,2),(0x12efce,0,3),(0x12ec76,0,4),(0x12eb3b,0,5),(0x12ea5f,0,6),(0x12eca4,0,7),(0x12ec3e,0,8),(0x12e9d3,0,9),(0x12ec04,0,10),(0x12eaa4,0,11),(0x12e877,0,12),(0x97496,1,1),(0x12e970,1,2),(0x12e975,1,3),(0x12ebbd,1,4),(0x12f03a,1,5),(0x12e8f8,1,6),(0x12e991,1,7),(0x12ee47,1,8),(0x12edca,1,9),(0x12eca3,1,10),(0x12ec13,1,11),(0x12ec72,1,12),(0x976ca,2,2),(0x12ef6b,2,3),(0x12f617,2,4),(0x12e7d2,2,5),(0x12ec46,2,6),(0x12edfb,2,7),(0x12ea53,2,8),(0x12ec9c,2,9),(0x12e355,2,10),(0x12efe1,2,11),(0x12eb8e,2,12),(0x97958,3,3),(0x12f090,3,4),(0x12e867,3,5),(0x12ead5,3,6),(0x12eee2,3,7),(0x12eacf,3,8),(0x12e97e,3,9),(0x12e8fc,3,10),(0x12ec56,3,11),(0x12e8ad,3,12),(0x1697d277,3,36),(0x3a5bf8b6,3,45),(0x5be6f95,3,46),(0x73487003,3,47),(0xfa0d5af,3,51),(0xaa52d42f,3,58),(0x439e485a,3,61),(0x1595267a,3,63),(0x97700,4,4),(0x12e5eb,4,5),(0x12ecdd,4,6),(0x12efa8,4,7),(0x12ec60,4,8),(0x12e815,4,9),(0x12e88c,4,10),(0x12ea20,4,11),(0x12e697,4,12),(0x97752,5,5),(0x12eca2,5,6),(0x12e81b,5,7),(0x12ec45,5,8),(0x12ed2a,5,9),(0x12f087,5,10),(0x12eeb9,5,11),(0x12e9f2,5,12),(0x974e8,6,6),(0x12ed65,6,7),(0x12ec7d,6,8),(0x12ea78,6,9),(0x12ebc7,6,10),(0x12e5bf,6,11),(0x12f290,6,12),(0x9784c,7,7),(0x12e992,7,8),(0x12ea73,7,9),(0x12e890,7,10),(0x12e882,7,11),(0x12ef0d,7,12),(0x976d5,8,8),(0x12edeb,8,9),(0x12ea28,8,10),(0x12f230,8,11),(0x12e639,8,12),(0x97552,9,9),(0x12eee9,9,10),(0x12e95b,9,11),(0x12ec88,9,12),(0x977ff,10,10),(0x12eda6,10,11),(0x12ef15,10,12),(0x9761a,11,11),(0x12e67b,11,12),(0x10f5af9f,11,51),(0x2ae4eb35,11,54),(0xb822eb4,11,58),(0x97907,12,12),(0x5dd0db48,12,52),(0x4efec726,12,63),(0x1a67e060,18,35),(0x7fdf312,18,51),(0x111712b6,18,52),(0x19b2681,18,58),(0x1de061ab,18,62),(0xba6186a,24,35),(0xca86b64,24,51),(0x3fd09af,24,62),(0x1decbfb,24,63),(0x98543fd,26,63),(0x2b03fe5,29,51),(0xd2f70de,31,35),(0x61a4116,31,51),(0x2be7a873,31,62),(0x402bbf23,34,61),(0x9e7dbd3a,35,36),(0x3d8b8ee,36,47),(0x17c0213e,36,52),(0x31a8a576,36,62),(0x3c3f2c,39,51),(0x77934b,40,51),(0x230fb6c6,46,52),(0x281af210,46,57),(0x2467f0cc,46,59),(0x16d7c204,46,61),(0x245b4d0c,47,47),(0x114d5acb,47,51),(0x2066f987,47,52),(0x136da737,48,51),(0x1985d378,48,52),(0x261064f,48,58),(0x13b069c,48,62),(0x1bafd2f3,50,58),(0x79d6ee99,51,60),(0x680729,52,53),(0x256f96,52,56),(0xd0bf53d,53,62),(0x1e5d3d70,54,63),(0x96c79e1,56,56),(0x13b0496f,57,58),(0x6748225,58,58),(0xbe0de42,58,59),(0x4d92136,58,60),(0x3dcff00,58,63),(0x194add05,59,63),(0x9799ee7,60,61),(0x19d80d2e,62,63),(0x6dcc4bb,63,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x22f4e,![15,0,40,2,28,-18,-3,-7,-8,-15,-20,-2,12]),(0x1d1429d,![2,-4,2,2,-2,2,1,2,-2,-2,0,0,-3]),(0x31ea7,![6,7,8,9,8,9,-29,-18,25,1,-3,32,-40]),(0x5b272,![16,-10,39,36,40,-36,0,30,0,-19,-37,-7,-11]),(0x1c77d,![25,-25,-6,40,-9,19,-24,-5,-8,-16,31,-1,-20]),(0x75b8da9,![4,2,-2,1,1,-2,1,-1,-1,-1,0,4,3]),(0x2ea113,![3,7,1,0,2,1,11,-18,12,7,-10,24,-40]),(0x5a09f,![8,29,31,-17,-39,-35,10,21,-6,-23,40,-4,-21]),(0x3143c,![25,40,20,2,27,-35,-4,4,5,-26,-28,-4,25]),(0x894bb4,![1,-2,0,2,0,-2,2,2,-4,1,1,-3,2]),(0x25276,![8,-19,-5,25,0,-19,24,22,-40,10,11,-34,24]),(0xa5b66,![11,15,-32,-9,11,-10,34,-3,-21,27,-18,40,-9]),(0x32112,![12,-27,-33,-3,37,21,-35,-3,4,9,-11,3,40])]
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
theorem conclusion : AffineWireTree.Solves t16881 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16881

namespace W113Vega13.C00.N16883
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16883
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16883.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x5ed8601,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13c020c04012d02]⟩,⟨2,0x505f020,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013b020104]⟩,⟨2,0x4228656,0x120101010001,[.raw 2 0x37dddfd 27 0x12f020540143e0f3b0532053001270a22041d021a041602142d17]⟩,⟨2,0x3a139d9,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13c0133012b06012d02]⟩,⟨2,0x567c8cf,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13802012d020c020306]⟩,⟨2,0x56fb528,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013b02]⟩,⟨2,0x52cd95d,0x1001010121100,[.raw 2 0x1f7775f 8 0x13b02012f020104]⟩,⟨2,0x1e36681,0x1001010121110,[.raw 2 0x1f77757 8 0x13b020104012f02]⟩,⟨2,0x7737be,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0x136b09d,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c040138020304]⟩,⟨2,0x1aacdd,0x1112010000111,[.raw 2 0x15f7fd5 10 0x130020b040138020304]⟩,⟨2,0x1a35b25,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d02013c020c04]⟩,⟨2,0x24a0ac3,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b02013e013c012f020b08]⟩,⟨2,0x24a3ebb,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xd80d65,0x1110210001111,[.raw 2 0x15f7f55 12 0x1300224020b020308013802]⟩,⟨2,0x22b4d01,0x1121001010011,[.raw 2 0x177ddf5 12 0x132020c020b06013d020304]⟩,⟨2,0x77d17c7,0x20110101100,[.raw 2 0x3fd775f 12 0x13d0203040132020c020b06]⟩,⟨2,0x2289719,0x1021010101110,[.raw 2 0x1f77757 27 0x540143e0f3b0532053001270a22041d021a041602142d17012f02]⟩,⟨2,0x123757e,0x1101021010011,[.raw 2 0x177ddf5 10 0x134020c04013d020304]⟩,⟨2,0x6e72d6,0x1010010201111,[.raw 2 0x1df7f55 8 0x13e020004013102]⟩,⟨2,0xc0aa68,0x1110010201111,[.raw 2 0x15f7f55 10 0x13e020b020006013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16883.length) := [(0x761cd,0,0),(0xec237,0,1),(0xebd44,0,2),(0xebe3b,0,3),(0xec2a8,0,4),(0xebe22,0,5),(0xec0df,0,6),(0xebb81,0,7),(0xec105,0,8),(0xec1de,0,9),(0xebf92,0,10),(0xebfa7,0,11),(0xec0e8,0,12),(0x760ba,1,1),(0xebf5f,1,2),(0xec100,1,3),(0xec1c3,1,4),(0xebf35,1,5),(0xebf36,1,6),(0xebf68,1,7),(0xec072,1,8),(0xebf11,1,9),(0xebf33,1,10),(0xec19c,1,11),(0xec0fb,1,12),(0x7621c,2,2),(0xec1cf,2,3),(0xebf1c,2,4),(0xec31d,2,5),(0xebc41,2,6),(0xec0ed,2,7),(0xec1a2,2,8),(0xebf10,2,9),(0xebe52,2,10),(0xebfdd,2,11),(0xec01c,2,12),(0x7601b,3,3),(0xebfed,3,4),(0xec298,3,5),(0xebcdc,3,6),(0xebf54,3,7),(0xec08d,3,8),(0xec1ef,3,9),(0xebe21,3,10),(0xebe90,3,11),(0xec251,3,12),(0x312c4919,3,44),(0x1c3af696,3,45),(0x179eb89d,3,47),(0x36e91fd7,3,51),(0x2eaab1ee,3,58),(0x18687f67,3,61),(0x17372109,3,63),(0x7605e,4,4),(0xebdf2,4,5),(0xec107,4,6),(0xebea3,4,7),(0xec033,4,8),(0xebf96,4,9),(0xec082,4,10),(0xec067,4,11),(0xebf72,4,12),(0x76005,5,5),(0xebf7b,5,6),(0xec4a6,5,7),(0xebe38,5,8),(0xebe58,5,9),(0xec026,5,10),(0xec081,5,11),(0xec0fe,5,12),(0x76192,6,6),(0xebce0,6,7),(0xec121,6,8),(0xec132,6,9),(0xec14b,6,10),(0xec017,6,11),(0xebcdf,6,12),(0x7607a,7,7),(0xebfbd,7,8),(0xec353,7,9),(0xebedf,7,10),(0xebeb2,7,11),(0xec18f,7,12),(0x760bc,8,8),(0xebd46,8,9),(0xebf97,8,10),(0xec001,8,11),(0xebf63,8,12),(0x75f3c,9,9),(0xec1ea,9,10),(0xec1e7,9,11),(0xebf2c,9,12),(0x7600f,10,10),(0xebe7e,10,11),(0xec144,10,12),(0x75eca,11,11),(0xec197,11,12),(0x4edc6ff,11,26),(0x31934df2,11,35),(0x3dc3c6f9,11,51),(0x3a403305,11,54),(0x10b74c6d,11,58),(0x9256655,11,62),(0x10b1a42a,11,63),(0x75fcd,12,12),(0x33a4acc6,18,35),(0x3055422,18,51),(0x172c4eac,18,52),(0x1db84ca7,18,62),(0xcde4d8d,24,35),(0x1bfe4372,24,51),(0xc283b6f,29,51),(0x56c4f0a,31,34),(0x1006d87b,31,35),(0x72f0c0b,31,51),(0x1c2da649,31,62),(0x1bf3cc5b,34,36),(0xb2e668e,34,43),(0x39a355c,34,48),(0x16b4ddf2,34,52),(0xbc51551d,35,36),(0x1385e6e,35,39),(0x21720329,36,51),(0xb1f4ff3,36,62),(0xf1aecea,36,64),(0x38b670,39,51),(0x82d794,39,52),(0x3f7dde,39,63),(0x189f1159,46,52),(0x2b7e1659,46,57),(0x2ec638d8,46,59),(0x949ee88,46,60),(0x1e208d01,46,62),(0x45d0d3c,47,52),(0xfc6c3f,47,64),(0xef22d6f,48,51),(0x14e783b0,48,52),(0x4286895,48,62),(0xf4e4b2a,49,63),(0x5f9d3293,51,60),(0x3b53d65,52,53),(0xb6f7ec3,52,63),(0x1b841bf5,58,59),(0x18874847,58,60),(0x1f18d38,58,62),(0x52dd180,58,64),(0x85951ef,61,64),(0x4a8852e,63,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(3065,![40,-28,-20,27,3,23,-26,8,-38,10,3,-5,32]),(0x4752c96,![0,1,3,1,2,-3,-1,1,-1,1,-2,1,4]),(0x1f82a6,![3,2,-21,0,4,3,-11,6,-15,13,5,-14,40]),(0x19c3c1,![40,8,-40,-16,23,-34,35,-28,-5,8,9,17,-9]),(0x4cf3a71,![1,2,0,1,-2,-2,0,0,1,-4,4,1,1]),(0x8475c,![3,-40,-8,30,17,7,-8,-20,10,-7,11,-4,0]),(0x1f402d,![12,4,3,12,7,-23,13,19,-27,4,-12,-1,40]),(0x64607,![2,40,-1,-9,8,-9,1,-8,15,-5,-18,16,1]),(0xf59ac,![26,-6,8,25,-1,-23,6,14,1,-40,18,26,-27]),(0x313da,![40,17,23,36,17,-19,-25,-7,4,-23,-12,11,18]),(0x1098d4,![5,-11,5,-7,-1,-6,8,-23,40,-36,17,-4,-39]),(0x1a8681,![10,9,-20,-11,15,-12,14,-20,1,15,-3,40,-4]),(0xb18bc,![3,-40,-18,5,23,19,-15,-8,7,-1,-3,0,14])]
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
theorem conclusion : AffineWireTree.Solves t16883 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16883

namespace W113Vega13.C00.N16884
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16884
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16884.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x9bb8729,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13c020c04012d02]⟩,⟨2,0x41b0058,0x1001010121100,[.raw 2 0x1f7775f 8 0x13b02012f020104]⟩,⟨2,0x1f4e1b5,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013b02]⟩,⟨2,0x816e876,0x120101010001,[.raw 2 0x37dddfd 23 0x12f02143e143b0532053001270a22061d06160a032d13]⟩,⟨2,0x6df3710,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013b020104]⟩,⟨2,0x4ccf430,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13802012d020c020306]⟩,⟨2,0x62f441,0x1102111000,[.raw 2 0x3f5f57f 10 0x138020304012d020c04]⟩,⟨2,0xc257c5,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13c0133012b06012d02]⟩,⟨2,0x27b05d4,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0xd2a2e4,0x1001010121110,[.raw 2 0x1f77757 8 0x13b020104012f02]⟩,⟨2,0x4ffbde3,0x20110101100,[.raw 2 0x3fd775f 12 0x13d0203040132020c020b06]⟩,⟨2,0x27b16ee,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0x46ca12a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1946621,0x1112010000111,[.raw 2 0x15f7fd5 10 0x130020b040138020304]⟩,⟨2,0xbc354a,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b02013e013c012f020b08]⟩,⟨2,0x2e25ed1,0x1101021010011,[.raw 2 0x177ddf5 10 0x134020c04013d020304]⟩,⟨2,0x27ee820,0x1110010201111,[.raw 2 0x15f7f55 10 0x13e020b020006013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16884.length) := [(0xb6f67,0,0),(0x16dd80,0,1),(0x16e032,0,2),(0x16ded9,0,3),(0x16ded5,0,4),(0x16dc0b,0,5),(0x16de4a,0,6),(0x16dc95,0,7),(0x16dc84,0,8),(0x16dcf0,0,9),(0x16db66,0,10),(0x16dd6d,0,11),(0x16dd84,0,12),(0xb6f45,1,1),(0x16dcee,1,2),(0x16dd85,1,3),(0x16de8f,1,4),(0x16dcfe,1,5),(0x16dcbb,1,6),(0x16ddbd,1,7),(0x16ddf0,1,8),(0x16dd9e,1,9),(0x16dc90,1,10),(0x16dd9b,1,11),(0x16de04,1,12),(0xb7243,2,2),(0x16de97,2,3),(0x16e0af,2,4),(0x16da98,2,5),(0x16dde5,2,6),(0x16dc6f,2,7),(0x16d9e0,2,8),(0x16dcba,2,9),(0x16d8d6,2,10),(0x16de2f,2,11),(0x16e3f8,2,12),(0xb6f42,3,3),(0x16def8,3,4),(0x16ddc1,3,5),(0x16dbb7,3,6),(0x16dc34,3,7),(0x16deee,3,8),(0x16dc67,3,9),(0x16dc95,3,10),(0x16ddec,3,11),(0x16db0b,3,12),(0xa87093d5,3,35),(0x2a914e40,3,44),(0x31e842ac,3,51),(0x345a6bfc,3,58),(0x63db7957,3,59),(0x25561caa,3,63),(0xfff831c,3,64),(0xb6e95,4,4),(0x16dac8,4,5),(0x16ddd3,4,6),(0x16dd24,4,7),(0x16dce9,4,8),(0x16db8b,4,9),(0x16de71,4,10),(0x16dd02,4,11),(0x16dc9d,4,12),(0xb6f95,5,5),(0x16dce7,5,6),(0x16dfa7,5,7),(0x16decf,5,8),(0x16dccd,5,9),(0x16e0ba,5,10),(0x16dcce,5,11),(0x16d9a9,5,12),(0xb6e7b,6,6),(0x16dc88,6,7),(0x16dbd6,6,8),(0x16de10,6,9),(0x16dd1d,6,10),(0x16dec9,6,11),(0x16e380,6,12),(0xb6d54,7,7),(0x16df97,7,8),(0x16ded5,7,9),(0x16ddd7,7,10),(0x16dd20,7,11),(0x16da4b,7,12),(0xb7071,8,8),(0x16dbd2,8,9),(0x16df98,8,10),(0x16dcd3,8,11),(0x16d64e,8,12),(0xb6ef4,9,9),(0x16df0e,9,10),(0x16dd79,9,11),(0x16e0dc,9,12),(0xb6e0b,10,10),(0x16dd43,10,11),(0x16da4e,10,12),(0xb6e7f,11,11),(0x16dd09,11,12),(0xe8ceb7fe,11,35),(0x6c95aa4,11,46),(0x6621ff9,11,50),(0x26756e8c,11,52),(0x31a47ef7,11,60),(0x21ba26fa,11,64),(0xb7490,12,12),(0x40d1a5fd,12,52),(0x1a4afb2,12,58),(0x12b7237,18,34),(0x26da5ef4,18,35),(0x1055b134,18,51),(0x2697f610,18,52),(0x26921da5,18,62),(0x16321831,24,51),(0x22535bd,26,58),(0xf6161b5,29,51),(0x44edfb6,29,52),(0x18dc4ac2,31,35),(0x224426a2,31,62),(0x62e98d0c,34,47),(0x3794b5c,34,53),(0x8f8d790,34,63),(0x392dbb90,35,64),(0x16e085ce,36,51),(0x1a7e989,39,64),(0xd9c22b7,43,52),(0x2bfe1a0f,46,57),(0x38f9341,46,60),(0x111e2b9,46,61),(0x1df16c9a,46,62),(0x1d11b4a,46,64),(0x1cf6e909,47,51),(0x649b89a,47,52),(0x3799e208,48,51),(0x3aeff885,48,52),(0x1bdb9043,48,58),(0x60e7f27,48,62),(0xf92fd97,49,63),(0xbe0b982,50,58),(0xa5b07f2,50,64),(0x2b03e5e3,51,60),(0x23ab06a,51,63),(0x1447836,52,52),(0xabbd62f,52,64),(0x51f1b7e,53,62),(0x1d90c341,56,63),(0x2f69f1b,58,58),(0x1f9c9a91,58,59),(0xa79e2f1,58,60),(0x1127155f,58,62),(0x8be8ffe,58,63),(0x2a6c311c,59,64),(0x6c14fc6,60,60),(0x11ae19c8,60,64),(0x1bef089,61,63),(0x2e23306e,62,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4dc46,![12,-1,40,2,21,-18,2,-11,-9,-9,-18,0,16]),(0x6a912,![12,1,6,24,9,0,-14,7,15,-18,-3,0,-40]),(0xb4e71c,![3,-3,0,3,1,2,-4,1,-4,3,1,0,1]),(0x4cd1fd,![12,8,11,3,-24,-19,-6,5,-5,-19,40,4,8]),(0xf111c,![13,24,12,-1,17,-24,-8,-9,-6,4,-14,8,40]),(0x74853,![3,-8,9,26,-7,-14,18,40,-22,-16,-3,-4,7]),(0x5ee425a,![1,3,1,0,0,-2,2,0,3,-4,-1,4,-4]),(0x673dc,![13,-9,35,10,-4,-17,21,2,-34,-1,-14,2,40]),(63999,![13,-2,-20,-5,25,3,-38,14,8,-5,-8,21,40]),(0x11c12d,![27,5,-19,7,12,-40,29,-6,10,-36,22,31,-9]),(0xa68fa,![2,-4,2,0,-1,2,-3,-3,-1,1,3,3,-2])]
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
theorem conclusion : AffineWireTree.Solves t16884 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16884

namespace W113Vega13.C00.N16885
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16885
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16885.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,50189,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013b020104]⟩,⟨2,0x1ba82,0x120101010001,[.raw 2 0x37dddfd 10 0x12f0201390203020106]⟩,⟨2,0x29da9,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,34705,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13c020c04012d02]⟩,⟨2,98931,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13802012d020c020306]⟩,⟨2,22340,0x1102111000,[.raw 2 0x3f5f57f 10 0x138020304012d020c04]⟩,⟨2,45586,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13c0133012b06012d02]⟩,⟨2,66259,0x1001010121100,[.raw 2 0x1f7775f 8 0x13b02012f020104]⟩,⟨2,32775,0x100102111100,[.raw 2 0x37df55f 10 0x13c0133012d06012b02]⟩,⟨2,9035,0x1001001210011,[.raw 2 0x1f7ddf5 16 0x1330132012e020c08013d020b020306]⟩,⟨2,413,0x1101001210001,[.raw 2 0x177ddfd 14 0x13e0223020c06013d0203020106]⟩,⟨2,37371,0x121001010011,[.raw 2 0x377ddf5 8 0x132020b04013702]⟩,⟨2,85559,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013c0133012d06]⟩,⟨2,75761,0x1101021010011,[.raw 2 0x177ddf5 10 0x134020c04013d020304]⟩,⟨2,75894,0x20110101100,[.raw 2 0x3fd775f 12 0x13d0203040132020c020b06]⟩,⟨2,13305,0x1001010121110,[.raw 2 0x1f77757 8 0x13b020104012f02]⟩,⟨2,45248,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,21914,0x10210101100,[.raw 2 0x3df775f 12 0x13d020304013e020c020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16885.length) := [(2321,0,0),(5410,0,1),(4828,0,2),(5205,0,3),(4682,0,4),(5324,0,5),(5390,0,6),(5528,0,7),(5234,0,8),(5168,0,9),(5068,0,10),(4959,0,11),(5047,0,12),(2409,1,1),(4924,1,2),(5047,1,3),(5266,1,4),(5112,1,5),(4810,1,6),(4890,1,7),(5050,1,8),(5178,1,9),(5438,1,10),(5187,1,11),(5185,1,12),(24538,1,39),(90357,1,50),(1794,2,2),(5175,2,3),(4474,2,4),(5693,2,5),(5004,2,6),(5400,2,7),(5231,2,8),(5476,2,9),(5896,2,10),(4727,2,11),(4917,2,12),(2547,3,3),(5189,3,4),(5149,3,5),(5021,3,6),(5026,3,7),(5154,3,8),(5052,3,9),(5065,3,10),(5124,3,11),(4951,3,12),(0x5f777,3,33),(0x529ae4,3,35),(0xb479e,3,44),(0x5e826,3,45),(0x7d733,3,52),(0x117562,3,54),(0x1d71a8,3,59),(2278,4,4),(5445,4,5),(5262,4,6),(5488,4,7),(5295,4,8),(5190,4,9),(5324,4,10),(4961,4,11),(4947,4,12),(2380,5,5),(5224,5,6),(4987,5,7),(4799,5,8),(5118,5,9),(4850,5,10),(5157,5,11),(5618,5,12),(2328,6,6),(4750,6,7),(5268,6,8),(5056,6,9),(5452,6,10),(5337,6,11),(4789,6,12),(2373,7,7),(5133,7,8),(5002,7,9),(5180,7,10),(5325,7,11),(5035,7,12),(2348,8,8),(5358,8,9),(5086,8,10),(4999,8,11),(5868,8,12),(2433,9,9),(4920,9,10),(5315,9,11),(4699,9,12),(2237,10,10),(5169,10,11),(5065,10,12),(2449,11,11),(5276,11,12),(53014,11,26),(0x6db45,11,51),(0xdc561,11,52),(0x147001,11,54),(1819,12,12),(0x1ca9da,12,35),(0x326bd2,12,52),(0x114142,12,59),(18447,14,52),(0x6360a,15,51),(7867,16,39),(0x3a568,16,46),(0x392f4,16,54),(0x89143,16,62),(0x39aa4,17,51),(51955,18,51),(0x5298f,24,35),(0x6ed95,26,51),(0x1b89d,26,52),(0x82d88,29,51),(0x2924e,32,46),(0x27307,32,51),(95537,32,54),(99022,33,51),(26260,33,52),(21998,33,54),(27335,34,39),(0x9247f,35,36),(16116,35,39),(0x396cb,35,43),(0x28b3c1,35,46),(0x123505,35,62),(14650,39,44),(8793,39,50),(3720,39,54),(0x238bc,43,44),(0x24d5b,43,50),(43178,43,59),(0x4bc85,44,46),(0xf71c1,44,62),(0x123225,46,50),(47098,46,57),(0x1d7afc,46,59),(0x582b9,48,48),(0x6c750,48,52),(0x34a88,48,54),(0xb89a7,50,51),(0x36b72,50,52),(0x7fa15,50,54),(0x265eef,50,62),(78718,51,51),(0x54eae,51,58),(0xca603,51,60),(0x4159b,52,52),(0x134011,52,62),(29888,54,60),(0x69932,56,61),(0x1e342,58,59),(0xa88e3,59,62),(83989,61,61),(0x309a3,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1229,![11,2,40,0,20,-19,3,-9,-11,-5,-18,8,19]),(69560,![1,-3,0,1,0,-1,0,4,-1,-1,-1,1,-1]),(386,![33,-36,-16,-2,19,-1,-40,-30,-8,5,38,11,14]),(2297,![5,0,15,-5,5,7,-14,-11,20,-17,-6,13,-40])]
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
theorem conclusion : AffineWireTree.Solves t16885 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16885

namespace W113Vega13.C00.N16886
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16886
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16886.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,68230,0x110201000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x2fd04,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201330130012e020308]⟩,⟨2,0x39082,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,59297,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0x190b8,0x121001010011,[.raw 2 0x377ddf5 8 0x132020b04013702]⟩,⟨2,0x23365,0x1001010110002,[.raw 2 0x1f775ff 10 0x13a02013b0203020206]⟩,⟨2,34236,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1380201330130012d020308]⟩,⟨2,4140,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1380133013006012d020304]⟩,⟨2,63677,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13801330130020308012d02]⟩,⟨2,20989,0x1112010000111,[.raw 2 0x15f7fd5 10 0x130020b040138020304]⟩,⟨2,43768,0x110101001112,[.raw 2 0x35ddf57 10 0x13b0203020206013a02]⟩,⟨2,29404,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16886.length) := [(18666,0,0),(37582,0,1),(38068,0,2),(37838,0,3),(38190,0,4),(37403,0,5),(38448,0,6),(37407,0,7),(38381,0,8),(37527,0,9),(37661,0,10),(38244,0,11),(37824,0,12),(18837,1,1),(37832,1,2),(37801,1,3),(38055,1,4),(37692,1,5),(38150,1,6),(37495,1,7),(38138,1,8),(37687,1,9),(37691,1,10),(38100,1,11),(37698,1,12),(0x9580d,1,52),(0x3e6dc,1,57),(18025,2,2),(37784,2,3),(38029,2,4),(39074,2,5),(37790,2,6),(36621,2,7),(38040,2,8),(37751,2,9),(37429,2,10),(38354,2,11),(38176,2,12),(18904,3,3),(37853,3,4),(37832,3,5),(37809,3,6),(37817,3,7),(37796,3,8),(37808,3,9),(37789,3,10),(37784,3,11),(37830,3,12),(0x1b3cbf,3,13),(0x9dba2,3,16),(0x21ae7,3,26),(0x3a58b,3,33),(0xd677f,3,35),(0x86731,3,45),(0x5fa3e,3,50),(0x431c4a,3,51),(0x215cd,3,52),(0x16b5f4,3,54),(0xe4295,3,59),(18885,4,4),(38106,4,5),(37210,4,6),(37646,4,7),(37236,4,8),(38113,4,9),(38006,4,10),(37531,4,11),(37765,4,12),(18329,5,5),(38339,5,6),(38117,5,7),(38000,5,8),(37646,5,9),(37893,5,10),(37840,5,11),(37772,5,12),(18401,6,6),(38475,6,7),(36953,6,8),(38277,6,9),(38151,6,10),(37117,6,11),(37572,6,12),(18948,7,7),(38669,7,8),(37418,7,9),(37448,7,10),(38247,7,11),(38129,7,12),(18482,8,8),(38184,8,9),(38173,8,10),(37077,8,11),(37712,8,12),(18822,9,9),(37650,9,10),(38157,9,11),(37945,9,12),(0x1c2df2,9,52),(18810,10,10),(38150,10,11),(37909,10,12),(18649,11,11),(37580,11,12),(0x2c61d,11,26),(0x1778f0,11,36),(0x206dc5,11,44),(0xeff48,11,46),(0x16605d,11,52),(0x9477b,11,54),(18643,12,12),(0x46a52b,12,52),(0x90a84,12,57),(0x4fced,12,58),(84093,13,46),(0x3496a,13,58),(0x39478,13,59),(99303,14,16),(0x8c605,15,59),(2741,16,39),(0x31aab,16,46),(0x6930d,16,57),(0x331cc,16,58),(0x894d8,16,59),(0x54112,24,35),(0x67b4d,24,51),(0x26fa5,24,54),(0x20e30,24,57),(0x3c532,24,59),(0x6ac12,25,57),(0x2c106,29,51),(54702,29,54),(0x305de2,34,51),(0x4a922,34,54),(0x61d07,35,46),(4322,39,52),(5925,39,54),(0x1a264,43,43),(0x1d164,43,48),(0x87adc,43,58),(55079,44,47),(0x3118d,44,49),(0xc4bf5,44,50),(0x169d3d,46,50),(0x13fbc1,46,51),(0xaab06,46,52),(0xd614d,47,59),(0x2495e,48,51),(0x595b5,48,52),(29114,49,54),(0x16fc99,50,51),(0x10fa4b,50,52),(0x32f1b,50,53),(0x2ff2b,50,56),(0x12ae57,50,59),(6439,51,57),(0x629d9,51,58),(98090,51,59),(25019,52,52),(0x85559,52,58),(0x6aa29,52,59),(0x6cf99,54,57),(0x1d496c,54,59),(28308,56,59),(0x9709f,57,58),(0x35728,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1513,![8,7,18,0,23,2,-8,-40,-14,7,1,6,-4]),(4019,![6,14,-1,0,-3,-11,7,-1,-11,-4,2,0,40]),(903,![16,6,-40,0,-9,36,-18,-10,-9,6,-2,-2,5]),(2870,![22,14,33,0,-19,-2,-39,33,-40,19,19,-33,-13])]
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
theorem conclusion : AffineWireTree.Solves t16886 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16886

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve16886 : AffineWireTree.Solves t16886 goal := N16886.conclusion
theorem solve16885 : AffineWireTree.Solves t16885 goal := N16885.conclusion
theorem solve16884 : AffineWireTree.Solves t16884 goal := N16884.conclusion
theorem solve16883 : AffineWireTree.Solves t16883 goal := N16883.conclusion
theorem solve16882 : AffineWireTree.Solves t16882 goal := AffineWireTree.combine t16882 l16882 goal solve16883 solve16884
theorem solve16881 : AffineWireTree.Solves t16881 goal := N16881.conclusion
theorem solve16880 : AffineWireTree.Solves t16880 goal := AffineWireTree.combine t16880 l16880 goal solve16881 solve16882
theorem solve16879 : AffineWireTree.Solves t16879 goal := AffineWireTree.combine t16879 l16879 goal solve16880 solve16885
theorem solve16878 : AffineWireTree.Solves t16878 goal := N16878.conclusion
theorem solve16877 : AffineWireTree.Solves t16877 goal := N16877.conclusion
theorem solve16876 : AffineWireTree.Solves t16876 goal := AffineWireTree.combine t16876 l16876 goal solve16877 solve16878
theorem solve16875 : AffineWireTree.Solves t16875 goal := AffineWireTree.combine t16875 l16875 goal solve16876 solve16879
theorem solve16874 : AffineWireTree.Solves t16874 goal := N16874.conclusion
theorem solve16873 : AffineWireTree.Solves t16873 goal := AffineWireTree.combine t16873 l16873 goal solve16874 solve16875
theorem solve16872 : AffineWireTree.Solves t16872 goal := AffineWireTree.combine t16872 l16872 goal solve16873 solve16886
theorem solve16871 : AffineWireTree.Solves t16871 goal := N16871.conclusion
theorem solve16870 : AffineWireTree.Solves t16870 goal := N16870.conclusion
theorem solve16869 : AffineWireTree.Solves t16869 goal := AffineWireTree.combine t16869 l16869 goal solve16870 solve16871
theorem solve16868 : AffineWireTree.Solves t16868 goal := AffineWireTree.combine t16868 l16868 goal solve16869 solve16872
theorem solve16867 : AffineWireTree.Solves t16867 goal := N16867.conclusion
theorem solve16866 : AffineWireTree.Solves t16866 goal := N16866.conclusion
theorem solve16865 : AffineWireTree.Solves t16865 goal := AffineWireTree.combine t16865 l16865 goal solve16866 solve16867
theorem solve16864 : AffineWireTree.Solves t16864 goal := AffineWireTree.combine t16864 l16864 goal solve16865 solve16868
theorem solve16863 : AffineWireTree.Solves t16863 goal := N16863.conclusion
theorem solve16862 : AffineWireTree.Solves t16862 goal := N16862.conclusion
theorem solve16861 : AffineWireTree.Solves t16861 goal := AffineWireTree.combine t16861 l16861 goal solve16862 solve16863
theorem solve16860 : AffineWireTree.Solves t16860 goal := N16860.conclusion
theorem solve16859 : AffineWireTree.Solves t16859 goal := N16859.conclusion
theorem solve16858 : AffineWireTree.Solves t16858 goal := AffineWireTree.combine t16858 l16858 goal solve16859 solve16860
theorem solve16857 : AffineWireTree.Solves t16857 goal := N16857.conclusion
theorem solve16856 : AffineWireTree.Solves t16856 goal := N16856.conclusion
theorem solve16855 : AffineWireTree.Solves t16855 goal := AffineWireTree.combine t16855 l16855 goal solve16856 solve16857
theorem solve16854 : AffineWireTree.Solves t16854 goal := N16854.conclusion
theorem solve16853 : AffineWireTree.Solves t16853 goal := AffineWireTree.combine t16853 l16853 goal solve16854 solve16855
theorem solve16852 : AffineWireTree.Solves t16852 goal := N16852.conclusion
theorem solve16851 : AffineWireTree.Solves t16851 goal := AffineWireTree.combine t16851 l16851 goal solve16852 solve16853
theorem solve16850 : AffineWireTree.Solves t16850 goal := N16850.conclusion
theorem solve16849 : AffineWireTree.Solves t16849 goal := N16849.conclusion
theorem solve16848 : AffineWireTree.Solves t16848 goal := AffineWireTree.combine t16848 l16848 goal solve16849 solve16850
theorem solve16847 : AffineWireTree.Solves t16847 goal := N16847.conclusion
theorem solve16846 : AffineWireTree.Solves t16846 goal := AffineWireTree.combine t16846 l16846 goal solve16847 solve16848
theorem solve16845 : AffineWireTree.Solves t16845 goal := AffineWireTree.combine t16845 l16845 goal solve16846 solve16851
theorem solve16844 : AffineWireTree.Solves t16844 goal := AffineWireTree.combine t16844 l16844 goal solve16845 solve16858
theorem solve16843 : AffineWireTree.Solves t16843 goal := N16843.conclusion
theorem solve16842 : AffineWireTree.Solves t16842 goal := AffineWireTree.combine t16842 l16842 goal solve16843 solve16844
theorem solve16841 : AffineWireTree.Solves t16841 goal := N16841.conclusion
theorem solve16840 : AffineWireTree.Solves t16840 goal := N16840.conclusion
theorem solve16839 : AffineWireTree.Solves t16839 goal := AffineWireTree.combine t16839 l16839 goal solve16840 solve16841
theorem solve16838 : AffineWireTree.Solves t16838 goal := AffineWireTree.combine t16838 l16838 goal solve16839 solve16842
theorem solve16837 : AffineWireTree.Solves t16837 goal := AffineWireTree.combine t16837 l16837 goal solve16838 solve16861
theorem solve16836 : AffineWireTree.Solves t16836 goal := N16836.conclusion
theorem solve16835 : AffineWireTree.Solves t16835 goal := AffineWireTree.combine t16835 l16835 goal solve16836 solve16837
theorem solve16834 : AffineWireTree.Solves t16834 goal := AffineWireTree.combine t16834 l16834 goal solve16835 solve16864
theorem solve16833 : AffineWireTree.Solves t16833 goal := N16833.conclusion
theorem solve16832 : AffineWireTree.Solves t16832 goal := AffineWireTree.combine t16832 l16832 goal solve16833 solve16834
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
    have v15749 : Valid t15749 x := by
      refine push_valid 38 t15748 ⟨l15748, false⟩ x v15748 ?_
      change 0 ≤ evalLinear l15748 x
      rw [e15748]
      exact hpos 3409 (by decide)
    have e15749 : evalLinear l15749 x = signedMass w 5767 := eval_mask w 5767 l15749 (by decide +kernel)
    have v15750 : Valid t15750 x := by
      refine push_valid 38 t15749 ⟨l15749, false⟩ x v15749 ?_
      change 0 ≤ evalLinear l15749 x
      rw [e15749]
      exact hpos 5767 (by decide)
    have e15750 : evalLinear l15750 x = signedMass w 5263 := eval_mask w 5263 l15750 (by decide +kernel)
    have v16282 : Valid t16282 x := by
      refine push_valid 38 t15750 ⟨negLinear l15750, true⟩ x v15750 ?_
      change 0 < evalLinear (negLinear l15750) x
      rw [evalLinear_neg, e15750]
      exact neg_pos.mpr (hneg 5263 (by decide))
    have e16282 : evalLinear l16282 x = signedMass w 1619 := eval_mask w 1619 l16282 (by decide +kernel)
    have v16283 : Valid t16283 x := by
      refine push_valid 38 t16282 ⟨l16282, false⟩ x v16282 ?_
      change 0 ≤ evalLinear l16282 x
      rw [e16282]
      exact hpos 1619 (by decide)
    have e16283 : evalLinear l16283 x = signedMass w 1671 := eval_mask w 1671 l16283 (by decide +kernel)
    have v16829 : Valid t16829 x := by
      refine push_valid 38 t16283 ⟨negLinear l16283, true⟩ x v16283 ?_
      change 0 < evalLinear (negLinear l16283) x
      rw [evalLinear_neg, e16283]
      exact neg_pos.mpr (hneg 1671 (by decide))
    have e16829 : evalLinear l16829 x = signedMass w 2771 := eval_mask w 2771 l16829 (by decide +kernel)
    have v16830 : Valid t16830 x := by
      refine push_valid 38 t16829 ⟨l16829, false⟩ x v16829 ?_
      change 0 ≤ evalLinear l16829 x
      rw [e16829]
      exact hpos 2771 (by decide)
    have e16830 : evalLinear l16830 x = signedMass w 877 := eval_mask w 877 l16830 (by decide +kernel)
    have v16831 : Valid t16831 x := by
      refine push_valid 38 t16830 ⟨l16830, false⟩ x v16830 ?_
      change 0 ≤ evalLinear l16830 x
      rw [e16830]
      exact hpos 877 (by decide)
    have e16831 : evalLinear l16831 x = signedMass w 1223 := eval_mask w 1223 l16831 (by decide +kernel)
    have v16832 : Valid t16832 x := by
      refine push_valid 38 t16831 ⟨l16831, false⟩ x v16831 ?_
      change 0 ≤ evalLinear l16831 x
      rw [e16831]
      exact hpos 1223 (by decide)
    exact solve16832 x (fun j => hw.nonneg _) (weights_mass w hw) v16832
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := W113Vega13.PhysicalCase.solution
