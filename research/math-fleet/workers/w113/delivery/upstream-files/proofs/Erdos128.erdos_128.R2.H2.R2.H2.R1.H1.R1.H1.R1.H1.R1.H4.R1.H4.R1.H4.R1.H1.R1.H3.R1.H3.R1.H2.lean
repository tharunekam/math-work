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
def t16887 := AffineClosure.negative t16831 l16831
def l16887 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t16888 := AffineClosure.positive t16887 l16887
def l16888 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t16889 := AffineClosure.positive t16888 l16888
def t16890 := AffineClosure.negative t16888 l16888
def l16890 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t16891 := AffineClosure.positive t16890 l16890
def l16891 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t16892 := AffineClosure.positive t16891 l16891
def t16893 := AffineClosure.negative t16891 l16891
def t16894 := AffineClosure.negative t16890 l16890
def l16894 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t16895 := AffineClosure.positive t16894 l16894
def t16896 := AffineClosure.negative t16894 l16894
def l16896 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t16897 := AffineClosure.positive t16896 l16896
def t16898 := AffineClosure.negative t16896 l16896
def t16899 := AffineClosure.negative t16887 l16887
def l16899 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t16900 := AffineClosure.positive t16899 l16899
def l16900 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t16901 := AffineClosure.positive t16900 l16900
def l16901 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t16902 := AffineClosure.positive t16901 l16901
def t16903 := AffineClosure.negative t16901 l16901
def l16903 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t16904 := AffineClosure.positive t16903 l16903
def t16905 := AffineClosure.negative t16903 l16903
def t16906 := AffineClosure.negative t16900 l16900
def t16907 := AffineClosure.negative t16899 l16899
def l16907 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t16908 := AffineClosure.positive t16907 l16907
def l16908 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t16909 := AffineClosure.positive t16908 l16908
def l16909 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t16910 := AffineClosure.positive t16909 l16909
def l16910 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t16911 := AffineClosure.positive t16910 l16910
def l16911 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t16912 := AffineClosure.positive t16911 l16911
def t16913 := AffineClosure.negative t16911 l16911
def t16914 := AffineClosure.negative t16910 l16910
def t16915 := AffineClosure.negative t16909 l16909
def t16916 := AffineClosure.negative t16908 l16908
def l16916 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t16917 := AffineClosure.positive t16916 l16916
def l16917 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t16918 := AffineClosure.positive t16917 l16917
def t16919 := AffineClosure.negative t16917 l16917
def t16920 := AffineClosure.negative t16916 l16916
def l16920 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t16921 := AffineClosure.positive t16920 l16920
def l16921 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t16922 := AffineClosure.positive t16921 l16921
def l16922 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t16923 := AffineClosure.positive t16922 l16922
def t16924 := AffineClosure.negative t16922 l16922
def l16924 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,1,1]
def t16925 := AffineClosure.positive t16924 l16924
def l16925 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t16926 := AffineClosure.positive t16925 l16925
def t16927 := AffineClosure.negative t16925 l16925
def t16928 := AffineClosure.negative t16924 l16924
def l16928 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t16929 := AffineClosure.positive t16928 l16928
def t16930 := AffineClosure.negative t16928 l16928
def t16931 := AffineClosure.negative t16921 l16921
def t16932 := AffineClosure.negative t16920 l16920
def t16933 := AffineClosure.negative t16907 l16907
def l16933 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t16934 := AffineClosure.positive t16933 l16933
def l16934 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t16935 := AffineClosure.positive t16934 l16934
def l16935 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t16936 := AffineClosure.positive t16935 l16935
def t16937 := AffineClosure.negative t16935 l16935
def l16937 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t16938 := AffineClosure.positive t16937 l16937
def l16938 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t16939 := AffineClosure.positive t16938 l16938
def l16939 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t16940 := AffineClosure.positive t16939 l16939
def t16941 := AffineClosure.negative t16939 l16939
def t16942 := AffineClosure.negative t16938 l16938
def t16943 := AffineClosure.negative t16937 l16937
def t16944 := AffineClosure.negative t16934 l16934
def l16944 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t16945 := AffineClosure.positive t16944 l16944
def l16945 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t16946 := AffineClosure.positive t16945 l16945
def t16947 := AffineClosure.negative t16945 l16945
def l16947 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t16948 := AffineClosure.positive t16947 l16947
def t16949 := AffineClosure.negative t16947 l16947
def l16949 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t16950 := AffineClosure.positive t16949 l16949
def l16950 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t16951 := AffineClosure.positive t16950 l16950
def t16952 := AffineClosure.negative t16950 l16950
def t16953 := AffineClosure.negative t16949 l16949
def t16954 := AffineClosure.negative t16944 l16944
def t16955 := AffineClosure.negative t16933 l16933
def l16955 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t16956 := AffineClosure.positive t16955 l16955
def t16957 := AffineClosure.negative t16955 l16955
end W113Vega13.C00

namespace W113Vega13.C00.N16889
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16889
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16889.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x945a19475c6b81ac66ebe0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1a9a6939d357d93fb017498,0x101001020011,[.raw 2 0x377dff5 23 0x1380205320530052b14240a2302200418040f0a030f13]⟩,⟨2,0x1aab7c32a49caa3c0f74f8,0x110101020001,[.raw 2 0x35ddffd 19 0x12f02053805370532052d0a23061804100a0f]⟩,⟨2,0x717f65abf08dda3ae08fe,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201330130012e020308]⟩,⟨2,0x73605c09b080c38cced866,0x110201010001,[.raw 2 0x35fddfd 27 0x12f0232370f36322e02273c24021f061b1618081402130e106917]⟩,⟨2,0x2893896a78a85537f367ba,0x110101011002,[.raw 2 0x35ddd7f 12 0x12f02030401330130012e06]⟩,⟨2,0x3ae2b084aa5815a1abdde2,0x102101111000,[.raw 2 0x37dd57f 8 0x131020304013002]⟩,⟨2,0x3544c5b1bcb4da25e6aa2,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x1bae41d8193e6608e6f2ea,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13602012d02]⟩,⟨2,0x168caae0a3eea2240e3198,0x102101110000,[.raw 2 0x37dd5ff 8 0x131020130020304]⟩,⟨2,0x217ffc2a6943dc8c9bf996,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013002]⟩,⟨2,0x36d0c0178c671d5fc9e61e,0x101101210000,[.raw 2 0x375ddff 12 0x13102013002240223020308]⟩,⟨2,0xa984a986f12b4d3a94a694,0x210011000111,[.raw 2 0x3df5fd5 6 0x12d02013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16889.length) := [(0x2d4e872b25c2d51a3b7dec4,3,31),(0x6585c9a124e229266b3940,3,32),(0xb15aa96bebe7299637b9fa,3,40),(0x670a9ec88046537ce57fbc,13,46),(0x1abcf4b6715f9ed6d25981c,14,36),(0x1144b845eb9c728d96c3d80,14,55),(0x9eb556d1aaf58c879cec4,15,31),(0xd9358aa68bdb5b37ea0a,15,40),(0x1669e4b9fca346e77a12662,15,45),(0x14d460fc0ba28671c055044,15,47),(0x550355cf83951a62737360,16,31),(0x21e9da702bf7945aefe8082,16,46),(0x362276fbe67ac3d7111634,16,51),(0x636e8aabc5d2096a94faac,16,53),(0xf3be5c6be25924af003004,16,55),(0x1c762ea1b861a4e39bb1ff8,18,35),(0x46fff7247efc6d38a926098,18,36),(0x13689eb6cc051857c98026,19,56),(0x71ff028067ed1fb7fa558,22,24),(0x64bc9f49a47d6dc221fc6c,24,24),(0x17071bac097141d13995b8,24,35),(0xb6985661e5f453574ac7a,24,38),(0x212e0a265f90a77a42ad88,24,40),(0x334a49d11af5367b854562,24,43),(0x66c3efc0413b52898bb3e2,24,48),(0x41df77e0f8a732dc6b0052,24,50),(0x188f323734a66061e0a00da,24,53),(0x824bed1b9ddf9cf8d23e8c,25,46),(0x1269bdecee7270f3a0ba086,25,48),(0x2c050c3aa63096316b45214,25,56),(0x1286e4c51ddaafdcd5a49dc,27,36),(0xd7484bf3e661815031e240,28,36),(0x1529c132bd5782ed8345d86,29,51),(0x1e4984e6564da0f1219500e,29,56),(0xb6d52bfb5098f1d13e9ae4,30,47),(0x732a8468390c9cbbef5682,30,53),(0x170d0a2cc1e3d3fc25e518c,30,56),(0xb02f363fa2731afb5553f8,31,34),(0x1484132139a830c96826168,31,35),(0x241ceef9de0a344ac469d48,31,36),(0x5747c0fa052bda28b18cde,31,47),(0x815a26c061fc5d8d0dd516,31,50),(0x471759aed8de8649921a60,31,52),(0x1514f6c2304a5b838caa230,31,56),(0x3d9bcff0354d49ae4b01a4,32,47),(0x921c4a0a486d28540d342a,32,53),(0xaa3157eb63a937a1102070,32,54),(0xef983fc037da6efa8cb654,33,56),(0x8f6fc5df2b3736c12ed8e0,35,40),(0x9030785fc4de006f23e1e,35,48),(0x17f912429d320eca55b1ac2,35,53),(0x53bf33987d290f92e848df4,35,54),(0x1859181576155e555ca7fa,36,38),(0x6d3338e887e732bb214638,36,39),(0xcb5d5c6cb2c8d739cdfe5a,36,40),(0x5f531cffce993a2c17063b0,36,56),(0x1e0f7aa6331d0b8753328,39,39),(0x9f91617121e97c57072a,39,43),(0x26bfc0c005fbafda87625,39,46),(0x1cc0d402add022b453dcc6,39,50),(0x64d4a897eb955528ec441,39,55),(0x188234687e5fdf80050fee,39,56),(0x223b962612de9587140604,40,43),(0x1d1914aa708d48cbd6d7ef,40,45),(0x3276377c49eef55bbc1e80,40,47),(0x47a786eaa7e2f43653f195,40,48),(0x2851c224ea624d2c8ac6eb,40,50),(0x2a2eb939d51dfa0558d208c,43,43),(0x2634ffffe5cb7df8950d332,46,50),(0x3481ed96320e895b670a9d,46,55),(0x9795ed4165d7e8d2485a80,47,51),(0x9bfd897a46c1b85b4eec1,48,51),(0xe08a79cea012223e35fa86,48,52),(0x709b1a3c4bb4781cacf80a4,50,53),(0x4bdfa8998a20ec8e7d78648,51,54),(0x1ece373ba74be7d593c756c,53,54),(0x5e0d4141386eba8710b342,53,56),(0x465c981ec73fcb1872b410c,54,55),(0x48caae4a0bbc5059e55c847,55,56)]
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
theorem conclusion : AffineWireTree.Solves t16889 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16889

namespace W113Vega13.C00.N16892
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16892
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16892.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x39d52eab1dc98f170c6,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x13a020138020b04]⟩,⟨2,0x10a27c9eb9e8759bb1c,0x1001002010011,[.raw 2 0x1f7fdf5 12 0x13a0201380131012d020308]⟩,⟨2,0xc92e0143fc38e11b52,0x2101001010011,[.raw 2 0x377ddf5 8 0x13a020b04013802]⟩,⟨2,0x129df569d3114f16aa2,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xb2b35224c304b66e82,0x110101021001,[.raw 2 0x35ddf7d 10 0x12f0203040139020104]⟩,⟨2,0x147b5f2061235e899ee,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201380137012e020b08]⟩,⟨2,0x2770152d74fdeec8cdc,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380137013106012d02]⟩,⟨2,0x10a335dd1ca46327190,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13a0138013106012d020304]⟩,⟨2,0x6c167a89bbc3009778,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x9b3c6ec4e841385340,0x111001020011,[.raw 2 0x357dff5 12 0x132020b0401390224020306]⟩,⟨2,0xbc7e66fd649fa1a7a6,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x4d74ccf225e4263e00,0x102101110000,[.raw 2 0x37dd5ff 8 0x131020130020304]⟩,⟨2,0x52f528feecc6f1e7ce,0x1001010120110,[.raw 2 0x1f777d7 10 0x139020104012f020304]⟩,⟨2,0x27bcad8124f6ad19a6,0x102101111000,[.raw 2 0x37dd57f 8 0x131020304013002]⟩,⟨2,0x131daf540a20b1e6ffc,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201380137013106]⟩,⟨2,0x2345ced521ae4ae4a4,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0x1a12f0194c5fc5e59e,0x210011000111,[.raw 2 0x3df5fd5 6 0x12d02013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16892.length) := [(0x9c2d9a11add20336684,3,24),(0x13d4a394f77e5ad8004,3,38),(0x1c7a85f6a986638bfec,3,40),(0xa603bda55b8f0b19ef8,14,34),(0x182a5815365c7063a44,14,35),(0xbec51de9c9031e361c,14,50),(0x6d4ed9bfa214e0efe1a,14,52),(0x31da4b9681048f3617a,14,57),(0x27d72592e39c59d09d6,15,46),(0x521fdcc8484baebbc5c,15,47),(0x31e597e7783daaf9c6c,15,54),(0x4c5e7972b7f8eeade72,16,46),(0x23c8e3b089813520484,16,48),(0x316c531ae6c7718e334,16,53),(0x6e4d32a99835100ec0c,16,54),(0x32a36b68d492c7c840a,16,56),(0xb699f09869b49df628,18,34),(0xc42ddf164406c63890c,18,58),(0x79aa95fc887f9908d2e,22,54),(0xbf2794618e93b7aac6,22,58),(0x105fd6b2e07ce27a9a,24,40),(0x750a9ccf29fceacb6f4,24,46),(0x764af8114bd608a6992,24,47),(0x5b4f80b92bfa7d9549c,24,51),(0x21125975cf83ae78592,24,57),(0x4a0ea4766a8797df35c,25,46),(0x2194826d9b07000fa8,25,58),(0x6b09b608780fb9e7170,29,45),(0x16b9697b0da31f98b96,29,47),(0x250db25849f357011b8,30,46),(0xc07752396244f65620,31,32),(0x4e9587767fef2817790,31,52),(0x45346e6939695665c12,32,46),(0x17bf97239bbc5d3e0fc,32,47),(0x1cb1a71f41b8d8751ae,32,53),(0x170d5cf22ac89185780,33,45),(0x20c59965ab436899200,34,40),(0xd7ed802b92c356b78f4,34,53),(0xa6fa66a2c17a18706e4,34,56),(0x1004b335ace41cd31184,35,48),(0x7c9a9f350001219b254,35,53),(0x1c6fd75c020e3578daac,35,54),(0x807cf10fb5d80f17782,35,58),(0x812861776dcc8b615c,36,39),(0x17f1af3daf7b4bc19c2,36,40),(0x2bb20ece674bec9342c,36,53),(0xfa0483e7dcb3b8af6a,36,56),(0x2a5989dc08898c4394,38,47),(0x7de2fcde119a6f72,39,39),(0x34a332eaf316ce81d0,39,50),(0x78dc40907f2176e57f,39,58),(0x63c1db5f20f1df0cee,40,47),(0x7ba7aaa0e7e4029cb5,40,50),(0x430598d1b513a5d810,40,52),(0x1a6158c783a25350d8,40,55),(0x90c29e0f7d1a2d9d1a,40,57),(0x1cb03707a311fba59,42,58),(0x74addc38feb54787a5e,43,43),(0xb13edd9d5dad527a82d,43,50),(0x353db8446f0c9705bfe,44,44),(0x4661a0ee8db4def1272,45,48),(0x6e7753c1d4a25f1c4e5,45,57),(0x3c82adb1d9e33bec2f4,46,50),(0x19370093c0ddef7939d,46,57),(0xd49fe5023e47bbb101,47,47),(0x436dd229e6d3dbaea45,47,52),(0xa08e9599da5876b43cc,48,57),(0xc13226e9b6cb79da129,49,49),(0x1409d0882b10d1014da1,50,51),(0xfec36e91d8f13e4574c,50,53),(0x168b408b335e8f345600,51,54),(0x1bf3540299da2023957,51,55),(0x71a9f9686ea65238736,52,53),(0xe0645cf3380f0c767c6,55,57),(0xcf455386be59f69971b,57,57)]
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
theorem conclusion : AffineWireTree.Solves t16892 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16892

namespace W113Vega13.C00.N16893
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16893
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16893.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x25455,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,6232,0x121001010011,[.raw 2 0x377ddf5 8 0x132020b04013802]⟩,⟨2,0x3d165,0x1001021010011,[.raw 2 0x1f7ddf5 15 0x13901370134012b0224020b013a02]⟩,⟨2,53630,0x110101020001,[.raw 2 0x35ddffd 23 0x12f020a390a3705340532052e0220021806100a030f13]⟩,⟨2,97944,0x110201010001,[.raw 2 0x35fddfd 27 0x12f0232370f36322e02273c24021f061b1618081402130e106917]⟩,⟨2,65870,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201380137012e020b08]⟩,⟨2,0x3e0f8,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380137013106012d02]⟩,⟨2,32266,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201380137013106]⟩,⟨2,31089,0x1000110121100,[.raw 2 0x1fd775f 12 0x13902240203060132020b04]⟩,⟨2,21915,0x1020110101100,[.raw 2 0x1fd775f 8 0x138020132020b04]⟩,⟨2,33979,0x1012010001111,[.raw 2 0x1df7f55 8 0x130020304013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16893.length) := [(5553,0,0),(11566,0,1),(11043,0,2),(11034,0,3),(11182,0,4),(11214,0,5),(11489,0,6),(11502,0,7),(11432,0,8),(11194,0,9),(11432,0,10),(11171,0,11),(11456,0,12),(5335,1,1),(12481,1,2),(12290,1,3),(11638,1,4),(11396,1,5),(10971,1,6),(10284,1,7),(11090,1,8),(11716,1,9),(10790,1,10),(12045,1,11),(10606,1,12),(5965,2,2),(10113,2,3),(11145,2,4),(10668,2,5),(11076,2,6),(10593,2,7),(11122,2,8),(11341,2,9),(11437,2,10),(12270,2,11),(12179,2,12),(4944,3,3),(10932,3,4),(11059,3,5),(11555,3,6),(12318,3,7),(11467,3,8),(10822,3,9),(11908,3,10),(10697,3,11),(12354,3,12),(0x138a1a,3,51),(0x436c3,3,54),(5610,4,4),(11153,4,5),(11365,4,6),(11412,4,7),(11353,4,8),(11180,4,9),(11464,4,10),(11293,4,11),(11574,4,12),(5695,5,5),(11499,5,6),(11933,5,7),(11436,5,8),(11125,5,9),(11530,5,10),(10807,5,11),(11495,5,12),(5629,6,6),(11577,6,7),(11294,6,8),(11222,6,9),(11341,6,10),(11008,6,11),(11231,6,12),(6008,7,7),(11523,7,8),(11298,7,9),(11188,7,10),(10385,7,11),(10574,7,12),(5640,8,8),(11288,8,9),(11324,8,10),(11065,8,11),(11247,8,12),(5608,9,9),(11466,9,10),(11477,9,11),(11716,9,12),(5534,10,10),(11243,10,11),(10794,10,12),(6163,11,11),(11703,11,12),(0x25c402,11,54),(5168,12,12),(0x937c6,12,52),(39287,13,55),(0x4753a,14,50),(0x479dd,14,52),(70153,14,57),(0x2aac0,15,55),(0x81917,16,46),(0x31c4a,16,54),(0x59f39,17,55),(16073,18,55),(0x3da15,24,35),(26457,24,45),(62988,24,46),(0x3cdc3,24,47),(0x6e88a,24,51),(0x54305,24,55),(0x1ed1b,24,57),(61454,25,43),(0xb4bb1,25,55),(0x1bbca,26,55),(82986,28,55),(0x1b155,31,44),(34525,31,47),(0xd3263,32,46),(0x8162e,32,47),(0x48dab,32,55),(58891,33,47),(0x451df,33,55),(0x252e1f,34,36),(0x20e479,34,43),(0x1f9bc3,34,53),(0xd076a,34,54),(0x15cd05,34,56),(0x18f2b,35,36),(0x148e5a,35,43),(0x646a9,35,53),(0x3b059d,35,54),(53621,36,40),(0xe47e7,36,43),(0x64810,36,46),(0x110a80,36,51),(0x9c618,36,52),(0x12a661,36,54),(0xf19da,36,58),(5512,39,46),(1182,40,55),(11603,40,57),(0x420f7,43,50),(0xc9b9e,43,52),(0x4d081,43,57),(0xcb324,44,44),(15509,44,54),(58540,45,47),(0x2bd14,46,47),(0x12e60b,46,50),(0x2fd1e,46,51),(0x2032c8,46,52),(0x3e0c2,46,54),(0xfe57d,46,57),(0x12a3f8,47,50),(0x1c0c0e,47,52),(0x66fcf,48,52),(0x76114,48,57),(0x2896dc,50,51),(0x90158,50,53),(0x1705fd,51,54),(0x1b985,52,53),(0x5fe21,52,54),(0x3743a,52,55),(0x5d18f,52,57),(0xc6276,54,57),(0x5f261,55,57),(0x51e95,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(114,![4,-22,-40,16,-1,17,12,38,9,-8,5,-40,-10]),(1061,![39,-28,-1,0,14,8,-40,6,-23,-14,13,6,38]),(33,![9,-31,20,40,10,11,-3,-16,-2,11,-15,5,-31]),(5185,![1,2,-1,2,-2,3,-1,-4,3,-3,0,-1,1])]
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
theorem conclusion : AffineWireTree.Solves t16893 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16893

namespace W113Vega13.C00.N16895
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16895
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16895.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x5a6c1890a52c1852,0x2101001010011,[.raw 2 0x377ddf5 8 0x13a020b04013802]⟩,⟨2,0x93df7ea14754fe38,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x16a393188b93129d0,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x13a020138020b04]⟩,⟨2,0xa66f31bdf68f7d80,0x1001002010011,[.raw 2 0x1f7fdf5 12 0x13a0201380131012d020308]⟩,⟨2,0x61f2d758a7856e3a,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380137013106012d02]⟩,⟨2,0x2f8cf94acdc2ac2,0x110201010001,[.raw 2 0x35fddfd 25 0x12f020f3a0f390a37192e0127041f1418041404130a103c15]⟩,⟨2,0x377d936f7746d72e,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201380137012e020b08]⟩,⟨2,0x6eedaded4448a698,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x8eade8c978720b0c,0x121001010011,[.raw 2 0x377ddf5 8 0x132020b04013802]⟩,⟨2,0x13b736c2f0ed29b2,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13a0138013106012d020304]⟩,⟨2,0x20dac38aa74d2422,0x1001210110100,[.raw 2 0x1f775df 19 0x5310a30052f052c0219061802100f0f013902]⟩,⟨2,0x15a48a7f3fdbe3dc,0x102101110000,[.raw 2 0x37dd5ff 8 0x131020130020304]⟩,⟨2,0xe05fd6bf733a7c14,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201380137013106]⟩,⟨2,0xd21cdd6fa97cd264,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0xe362973d23bff92,0x110201001011,[.raw 2 0x35fdf75 19 0x1390205310a30052f052c0219061802100f0f]⟩,⟨2,0x48f9309264c085f2,0x1021100111000,[.raw 2 0x1f5f57f 10 0x1380136013206012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16895.length) := [(0x3f2553ae8038f4ee,3,40),(0x44841f77228d0384,13,45),(0x50a88a76942531f48,14,34),(0x3cf290e91efd67b4,14,35),(0x14c72e74f0b44410,14,48),(0x43c1daa225a75a56,14,50),(0x22a8ad75132ac332c,14,52),(0x3a3b3acda690767a,14,55),(0x1c803896881f6d430,14,58),(0x1b5750ab9b48386d8,15,45),(0x32c61187be06a4ed8,15,48),(0x32fd1d6db66dcb9a6,16,46),(0x21c689ae1fcbab850,16,48),(0x16ac8525d342373f6,16,53),(0x1aaa657ca23c2f03c,16,54),(0x594fb029f88249d6,16,56),(0x1592fdf5581410cae,16,57),(0x49792b1b64bce9ba4,18,34),(0x11357d3bf50432566,18,55),(0x20da39a9adaacf1f8,18,58),(0xab198aec3d7e3dca,20,46),(0x1abd69d1fea9e86a,23,47),(0x6ad877343720e9fc,24,35),(0x25559161a3d0d8ae,24,40),(0xdbbeff9fe79cdc46,24,45),(0x57e05bbb217ad72e,24,46),(0x12d7b23bc0cba9c4,24,47),(0xfb82a81d22a3db42,25,46),(0xec431a4c0a63038,25,58),(0x13a9c07224585ed28,26,54),(0xcfb7cbc71e34736a,29,45),(0x1f9b20dbcb237f30,29,58),(0x229dc7873e2b0e114,30,46),(0x2e6cfdd1ba6e0db72,30,57),(0x19ec3f22c56132936,31,47),(0xcd463a41c7e53704,32,44),(0x4329c032cd9a85b2,32,57),(0x66b5275c1e8e5e64,33,45),(0xe7d7cca4cf91716,33,46),(0x255406c0e4b5c406,33,47),(0x13511805371693796,34,40),(0x104fe6adc8241f4ce,35,48),(0xb986e637250a8be6,36,40),(0x2ebaa4ffee232a45,38,52),(0x3b53bf258e3661d,39,46),(0xb690b8119ed3fa0,39,57),(0x4e3ab09fa68f0936,39,58),(0x231718a50efa3cef,40,47),(0x56facf34116878a9,40,50),(0x3dd226ba735ecf04,40,52),(0x476ba41e72d3b585,40,55),(0x1be72eb66e74809,41,46),(0xcfd17547fc497c6,41,57),(0x431b8f253ff1db9,42,58),(0x3721419ac2e12d46e,43,43),(0x6320edef22ef956,44,44),(0x11b0d9dd165346991,44,49),(0x4a0cf89abcd9acec4,45,48),(0x7991d8a5231dc138,45,50),(0x4ae8997f4996da206,45,52),(0x19b4198282455fdda,46,50),(0x408059eca07c669c6,46,58),(0x2fa2458de02993f54,47,52),(0x2a2eac97799cebf16,49,49),(0x12a2f23f15c572cfb,50,51),(0x7d687c2a985c5c8ec,50,53),(0x854a54bbc08c24ff9,51,54),(0x3a6eabf35861d8778,51,57),(0x10b1d2a0289d248f6,52,52),(0x555aefd87666cedec,52,53),(0x2248c8c26522b4cfd,52,55),(0x5c4c38fbcd2d8e03,52,58),(0x10078c4d4a10341d9,54,55),(0x4f66e4991ff9b3c2,56,56),(0x16573d666ff6068a7,57,57),(0x6a31249ffbf62ffec,58,58)]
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
theorem conclusion : AffineWireTree.Solves t16895 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16895

namespace W113Vega13.C00.N16897
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16897
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16897.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x22be22554c1450989e3a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2a6b8c9e6de414e66cc4,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201330130012e020308]⟩,⟨2,0x4235d9dd2056b9b7a13c,0x2101001010011,[.raw 2 0x377ddf5 6 0x13b02013802]⟩,⟨2,0x386b624d35af80452f2a,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13b02013a02]⟩,⟨2,0xffd8ef6a70738cbb7b2,0x110101011002,[.raw 2 0x35ddd7f 12 0x12f02030401330130012e06]⟩,⟨2,0xcb0bbbd0bf4a7634c2c,0x110201010001,[.raw 2 0x35fddfd 27 0x12f02053b0a391437192e01271424021b10180414021308103717]⟩,⟨2,0x46f977d6784e44037dc,0x121001010011,[.raw 2 0x377ddf5 8 0x132020b04013802]⟩,⟨2,0x2e15028338a181ed1230,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380137013106012d02]⟩,⟨2,0x3e2c14c3aab963d69bc4,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201380137013106]⟩,⟨2,0x96db441ff1c8f7e1f60,0x110201001011,[.raw 2 0x35fdf75 19 0x1390205310a30052f052c0219061802100f0f]⟩,⟨2,0x433db68c521b653913c,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16897.length) := [(0xa3549a45718717632f30,3,15),(0x49037254608462093bc,13,46),(0x1e58ba05d7b0d0b2a734,13,48),(0xdd6561fd0dca90bfd78,14,16),(0xc84511e870a6c0e65a98,14,34),(0x68eb177ea0a605620cb0,14,50),(0xa8a11c833d44d41dd2de,14,59),(0x4b9c9341caf1aabe644,15,46),(0x4ac98b14a3a205092348,15,47),(0x2cdee704dfabaf222374,15,48),(0x28c3e4a1e4b947882e00,15,58),(0xe0625f3304cfbc12c058,16,46),(0x1bacdaa0cf4c4c6f284e,16,53),(0x1b56acefdc994697cbfe,16,54),(0xa0457cae53cabe2b65c2,16,57),(0x8eff84daf83275ac5eac,18,35),(0xf282ec00f58138cc2ec,18,55),(0x2952049c88ff3a0585a,21,54),(0x8bce10f27d1eaa3bf0,24,24),(0x48b8003cba72f8ee7650,24,35),(0x23db89064bdc0a4ded72,24,45),(0x7fe5d02572ad06f583fa,24,47),(0x4f5e38f6b50148d9cec6,24,52),(0x222f84e45b5402b390fe,25,46),(0x434cc113da3cf5102e64,25,48),(0x4901f6758c2bbc088cfe,25,54),(0x1351e16d2214687e5660,26,35),(0x10c1c69705e5361c88c8,26,45),(0x1d1b73f4d1b12cae502e,26,55),(0x23c62a556114f25fe55c,31,35),(0x2e41477cc17ba7c389c2,31,47),(0x2d72d18ce390ae13473e,32,44),(0x544c8687d5ec8cf1df76,32,45),(0x723932413c9e02129cb4,32,46),(0x3c1c04fd485c10961f22,32,58),(0x4ce4d2bae856482cce46,32,59),(0x362c2f62cab3ad6e5436,33,45),(0x37da06f7053286fea5f6,34,40),(0x16321225454abacc5b36,34,53),(0x8668a230dbb8adbffe4c,35,46),(0x885b5a36b6b08b6ebf74,35,54),(0x2d469733e51e0c30cf16,35,55),(0xb60d026ff26eda43a90,36,39),(0x2a27fb832dc0385fdcbe,36,40),(0xc76591887f8e03fcbb76,36,48),(0x3780ba071d811d59f32,38,52),(0x283e09bc133473b2d22,39,49),(0x4863f67214f4b9b0288,39,50),(0x5f5475f641bbbda002,39,59),(0x1fb4c5fb11ee6684449,40,47),(0x77bcb9233d6c90aca59,40,50),(0x23232b5e7712d6a1d10,40,52),(0x1473b80b4c730cf6cee1,40,55),(0x8a8899595620703cb26a,43,43),(0xada35f7583e5b1d48429,43,50),(0xc12543070b7bde406e10,43,52),(0x9d6f8bef6fc3c34f7fcf,44,44),(0x1553cd5c835a109a13f86,44,54),(0x17754f638529064f0674b,44,57),(0x2ad4b6728b5ea19634f9f,45,52),(0x71c72f2c208ee8652085,46,50),(0x46d4055683ce5d4a3d11,46,51),(0x4219802f22ef2e0c3d70,46,52),(0x6d9d49de0d891bc9334b,46,59),(0xb246d7f4cfac6b4071c8,47,47),(0x16b4cdf9987c63d0c734a,47,52),(0xcde797246e1099f562f5,47,58),(0x4afbb291b4cf5e464205,49,49),(0x70c4c6a08b8664b54862,49,50),(0x1fe83e29991d825175e4b,50,51),(0x224f9499762ed342d3022,50,53),(0xdfd3f006933ceef7ec5c,50,57),(0x1de7a1589a12666a0dcba,51,54),(0xe83c7fb761d091cf724d,51,57),(0x4566141a94c2967b69a3,52,52),(0x124c0cee4021bdb6158c2,52,53),(0x2a0171af2034c9976d2fc,54,55),(0x66daa375e9cf21e410d5,54,56),(0x5a0daedda03bcc7534fa,55,58),(0x1017b15f3af9260bc7a45,57,57),(0x13faa4cff322a3214e397,59,59)]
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
theorem conclusion : AffineWireTree.Solves t16897 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16897

namespace W113Vega13.C00.N16898
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16898
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16898.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x333d0ed7cdf60,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x695848707d9a2,0x1101021010011,[.raw 2 0x177ddf5 10 0x1340133013006013b02]⟩,⟨2,0x3b5c5a02f378,0x1121001010011,[.raw 2 0x177ddf5 25 0xa370a360a3205300a2f052c0a230410040e020d1415013b02]⟩,⟨2,0x112e3235fb110,0x121001010011,[.raw 2 0x377ddf5 8 0x132020b04013802]⟩,⟨2,0xb721c194a970,0x110201010001,[.raw 2 0x35fddfd 31 0x12f02323978370f3001872e06276424061d081b581808140e13301002a219]⟩,⟨2,0x3006467352540,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201330130012e020308]⟩,⟨2,0xd42023fce1b6,0x1001100111200,[.raw 2 0x1f5f57f 14 0x13b013701360130012c0a012d02]⟩,⟨2,0x33b5156b0ea2c,0x110011000211,[.raw 2 0x35f5ff5 14 0x12d02013b013701360130012c0a]⟩,⟨2,0x4639d5859d99c,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380137013106012d02]⟩,⟨2,0x198671c99f9d8,0x20110101100,[.raw 2 0x3fd775f 25 0x13b020a370a360a3205300a2f052c0a230410040e020d1415]⟩,⟨2,0x1f279b05acc14,0x10110201100,[.raw 2 0x3dd7f5f 21 0x13b020a37052c14230a220613020e020d0a0b1911]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16898.length) := [(0x417f4775b53042,11,45),(0xd2d96c7944aba,13,55),(0x173b828972a20,14,15),(0x115f093d680dec,14,34),(0x9a5bf93351b58,14,36),(0x6d37f3db9e4a2,14,44),(0x7b39044eb1060,14,45),(0xe77b3e354bc7c,14,50),(0xdfb77f5c6f59a,14,52),(0xaa24efe059cf,14,55),(0xe04db8fc4ad60,15,47),(0x28738ddeb51a0,15,48),(0x93662ed81e64e,15,54),(0x12c12b8c6dba79,15,55),(0xcfe3decd8d0e4,16,46),(0xbf4f78d9e7d7c,16,54),(0x402e110d15801,16,55),(0x31ed53e03d092,16,57),(0x9b0352f09f5a6,17,55),(0x420d10a388f10,18,34),(0x63daa7c07a124,18,35),(0x83cb870f264e,18,45),(0x3de516d1f45c8,18,52),(0xdc899f627fe9b,18,55),(0x188162f7513e4,19,52),(0x241eab9eb9e0b,19,55),(0x9863137f3445c,22,36),(0x10fdf48c512194,24,34),(0x45b0c522f9050,24,35),(0x6268c96d76604,24,47),(0x1697eb6b7e338,24,50),(0x55547afda0ccc,25,46),(0x1a591b42a280c,25,52),(0xbcd45ccc42db4,26,45),(0x6f3e50e8de8a0,26,46),(0x88ec2ba649826,26,54),(0x376acbb484270,26,55),(0x1181193c30b9b0,31,35),(0xb32443789cbc4,32,46),(0x56c1ebc729088,33,44),(0xb75b038e8a26,33,45),(0x31ed53e03d092,33,47),(0x2f9c8bda5ae56,33,55),(0x3356becab8598,34,40),(0x1f87d55a6ada2a,34,51),(0x1a49d4e3e0b156,35,54),(0x633c3b6be9aa7,35,55),(0xd71fd3f79de0,36,40),(0x164bd8595d675c,36,48),(0x14a585da86744,36,50),(0x20a40745980222,36,57),(0x206fc2629fa3b2,36,58),(0x1e85ae2638d03d,44,44),(0x69ff1a14ea465,44,45),(0x425d5928dab4e,44,46),(0x3d8099746688e,44,47),(0xbd923335d653e,44,52),(0x4205e6ead49ac2,44,54),(0x28ab08d4e4a6c8,44,57),(0xe16e2a7749f47,45,47),(0x5474e5682654a,45,52),(0x3472a107e10d8,45,54),(0xeaae8d4d6507b,46,50),(0x5ddfaef58aebc,46,52),(0x399259121c9bc,46,59),(0x8f125f3c245f8,47,47),(0x2a5ecbdd2532ad,47,52),(0x94e1e1898743d,49,50),(0x97eccb3e9f928,49,52),(0x16bc83862d28e1,50,51),(0x466d7f36dfb1,50,52),(0x19fe36232d8ff9,50,53),(0xdadb23c431e86,50,57),(0x1fce71771c882,51,55),(0x24fefc3a28cc6,51,57),(0x3aeef8c35afbf,52,52),(0x22cc351d80859f,52,55),(0x160078cde0db41,54,55),(0x1d683518e68147,57,57),(0x9a2ff9e870f65,57,59),(0x3e28146503ae0,59,59)]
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
theorem conclusion : AffineWireTree.Solves t16898 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16898

namespace W113Vega13.C00.N16902
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16902
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16902.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1c5390443d373f7ad17e,0x11012000011,[.raw 2 0x3d77ff5 8 0x13a020133020204]⟩,⟨2,0x2e8bfb46fc8187ee3cfe,0x11021000011,[.raw 2 0x3d7dff5 10 0x13a0201390224020b06]⟩,⟨2,0x237f39ed0ae02352424c,0x12011000011,[.raw 2 0x3df5ff5 8 0x13a020136020204]⟩,⟨2,0x1aea8a2b000de0ac3160,0x1101001020011,[.raw 2 0x177dff5 14 0x13802013901370132022402030a]⟩,⟨2,0x177c4da06f5a814b9a58,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x138020137020304]⟩,⟨2,0x6cc7673c902470609ba,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020139020104]⟩,⟨2,0x195e6b86b9984b0cbbac,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x250d41d80fb60a436062,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x327c9226cbcffc94cba,0x110101020011,[.raw 2 0x35ddff5 25 0x538053405330f320f2f052e14240221021d06101e15013902]⟩,⟨2,0x86b3867112fbf945496,0x110021000111,[.raw 2 0x35fdfd5 12 0x12d02013a01390136022408]⟩,⟨2,0x13cd0670da073b29ccae,0x1001120111000,[.raw 2 0x1f5f57f 12 0x13a01390136022408012d02]⟩,⟨2,0xc25372786c2476e72d0,0x1001010121100,[.raw 2 0x1f7775f 25 0x139020538053405330f320f2f052e14240221021d06101e15]⟩,⟨2,0x257983948ebaace0060,0x101101210000,[.raw 2 0x375ddff 12 0x13102013002240223020308]⟩,⟨2,0x11b58a446eeb214ea06e,0x1001010121110,[.raw 2 0x1f77757 8 0x139020104012f02]⟩,⟨2,0x26a2d3eaac124339cda,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013002]⟩,⟨2,0xb2a922e0a35cdf555c6,0x102101110000,[.raw 2 0x37dd5ff 8 0x131020130020304]⟩,⟨2,0xa2503a987069cc52652,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13602012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16902.length) := [(0xa89f3de9e0e771d9791c,3,15),(0x3888fb2e40d51fee98d0,3,26),(0xabfbb35ec08c60b752e8,3,31),(0x1f30530f83067546cc00,3,40),(0x47fea8fd26d50537cdd0,12,22),(0x5918c6f04cf01aa0278,13,46),(0x33f48200ce3f1d8e508c,14,35),(0x563665af07e265d2a0aa,14,50),(0x3cf23944474fda87fa,15,46),(0x1fd357d6caa4ed7cb77a,15,47),(0x1d506ba72159f8a0e5fc,16,31),(0x35b2a31fc2589ffa4910,17,56),(0x1cc7f89ee6b035d52c88,18,35),(0x4f79cfcf293cf3dab8a0,19,56),(0xbaf0d729acf555f170d0,20,36),(0x134de19780611d77e3a8,20,51),(0x259486d68ffe1d5a031c,20,56),(0xe8aa2ca5483466da66f8,22,35),(0x61564c6d11b26d811490,22,36),(0x1fd5057fda52f20aee4,22,45),(0x170a48b7ef27390fbd3a,22,48),(0x2af389e48145323b8,23,34),(0x12a7bbf3a49b17c67d32,23,57),(0x11d576181d112a69ed58,24,24),(0xabc4b9b6a4b5983a736,24,47),(0xac4dfd9327666f5a86a,24,50),(0x8a8e8ffbfa083727721e,24,54),(0x1c2ab8f9741fb3027cdc,25,46),(0x912606f6c8559958dfec,25,48),(0x5c8a8990e8d965320ff4,25,54),(0x73f6d99b9341f426cb4,26,26),(0x300fbc9a7294078a30b4,26,46),(0x5669f424d6ee0cb2c06e,26,56),(0x26028c0970d482db6818,26,57),(0x138f6c1cf581fcd6c05dc,28,36),(0x3cbb6babcf78dd8d536c,29,36),(0x5d667d24bd3c793311ba,29,51),(0xb77e80a0165add2b750,29,56),(0x4fbdc801a0ed3b06941a,29,58),(0x1bd46cd0aa5ec3b19910,30,46),(0x108aa2340b9eda495048,31,33),(0x292a249390528023535c,31,34),(0x37637040b3fe6183be90,31,35),(0x2fcb6acf97e7b098e79c,32,46),(0x6911030d2e944a5c4f12,32,51),(0x1263007be8bc6570f96c,32,53),(0x43ab7918dc4f8aec9e7e,33,56),(0x5b5a2a4defd6b0b79c2,34,40),(0x792bec4fba4003b621a,35,40),(0xc3278384257da8b9ae2,35,42),(0x12b0d7627b5edd5a013c,36,38),(0xbbc78ee386e0d577e78,36,41),(0xe67ae41957cfc031d49,38,46),(0x7cadf81064c14397ab4,38,58),(0x1875f5729cad3364f7,39,39),(0x245e7017e2faa59cd28,39,44),(0x1f942739b7d3f817528,39,53),(0xa6c7d51e753f6ef651a,39,56),(0x5b214ca1c5eeb773908,39,58),(0x870829da1a5e623e940,40,47),(0x172c9e581d1f72b6a55,41,46),(0x29a200b77556e0fcfc,41,58),(0x373aff3e97b4180ae529,43,50),(0x6623681d35dbe970350,44,49),(0x8305f923bedada603f9b,44,53),(0x4143d1c7637174bc8cea,44,54),(0xfcb4ff7672247edd4810,46,52),(0x6b75f54a55b561722134,47,52),(0x2216e2df6ec4395c41eba,50,51),(0x156adacb3985657782c00,50,53),(0x116e21e2436b4b2ac1163,50,58),(0x8a8d7a9242043b11cbb3,51,54),(0x249d9117947dae33ea7f,52,52),(0xc055e4dfb42648faca91,52,54),(0x8868add1f98d9757ec63,58,58)]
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
theorem conclusion : AffineWireTree.Solves t16902 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16902

namespace W113Vega13.C00.N16904
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16904
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16904.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x3bbac3c61b71c206,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x138020137020304]⟩,⟨2,0x31b78b7c78eaf90,0x1101001020011,[.raw 2 0x177dff5 14 0x13802013901370132022402030a]⟩,⟨2,0x22c6fc3bc319a4ae,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020139020104]⟩,⟨2,0x1290dddac1fb3a70,0x110101011002,[.raw 2 0x35ddd7f 12 0x12f02030401330130012e06]⟩,⟨2,0xc3e706b3a0c9786,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0x17e553cd0b5d27f4,0x210011000111,[.raw 2 0x3df5fd5 6 0x12d02013602]⟩,⟨2,0x49ea16e8b4d39e6,0x1012010001111,[.raw 2 0x1df7f55 8 0x130020304013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16904.length) := [(0xb43dc406b7bff9e0,3,31),(0x698ee34024ce492,3,38),(0x143b2b92e4dd50ee,3,40),(0x6b95a630e58207f4,3,44),(0xdef9640815a6b62a,3,55),(0x858d93e4df9a516c,3,58),(0xd9bdeb2f4f90589c,7,47),(0x5f6bd1313ac23a1e,16,46),(0x5a8fa3bf8e9c924,16,51),(0x6ab4a552a7b54d5c,16,59),(0x20c8d4663d7b9ea2,22,51),(0x1a39020570d35218,24,24),(0x1c6cd64e638aad7a,24,43),(0xbfd6879ca649460,24,50),(0x69fcd5826d14fec,24,53),(0x37e293c5b9fa107c,24,56),(0x1ab52fa257acffa0,25,46),(0x3b05d83de40b96,25,52),(0x26f0a76977aa0f6a,26,43),(0x4bddccc8a2ff63e,26,46),(0xb500c112d620fe8,29,51),(0x10494aa424a8c9f8,30,46),(0x28b60fd90b45b1b8,30,52),(0x213c2e40adecf7a6,31,52),(0x2ca91ef3e375e100,32,46),(0x6d6486fbd784b1c,32,52),(0x18708c9692721738,32,59),(0x8e3f4af0a5fd332,33,51),(0x161dc82e3f869cc1c,34,43),(0x1655bbd955c1ee698,35,36),(0x9bc8f9b1ae98bca,35,40),(0x98a225ded88438bc,35,46),(0x651c18d9f03c1928,35,54),(0x218aef55c0930510,35,59),(0x20e27bf6624a7baa,36,39),(0x680de672a31a472,36,40),(0x25e00eba42042cc76,36,47),(0x180e4668f56d1774,36,49),(0x2a774e6264831466,36,50),(0x20080ae2f4b172ed2,36,54),(0x4ca44e163b398d,39,39),(0x165c58b7ad9b77d,39,46),(0x1167b225006baa3,39,50),(0x301cedd7f49bec7,39,56),(0x32f9e81b1c98291,40,47),(0x18c35783f2188063,43,47),(0x8269c8b855789886,43,48),(0x24bb7b1b6c29d8dc2,43,50),(0x13a33bddcbabee83,43,52),(0x2b8ea64f6348d547,43,54),(0x10c39f5b1744e4f3c,43,56),(0x18f2d9702f0cfa83,43,58),(0x9df6930e4500a3e,44,46),(0x7ef749bb07a215d4,45,46),(0x1301fd372f7a9749e,45,47),(0x4828af39c24823f0,45,51),(0x9628219444cd41ba,46,50),(0x71fad626bfa1cfb0,46,56),(0xa81ff5dc69998415,46,57),(0x94c851a2a71b07e4,47,55),(0xf50e9fdea2867f2f,47,57),(0xd70077520efad2a,48,51),(0xd057be476a31d0fb,48,56),(0x5d9c0b9d1274f1c6,49,49),(0xe7159f6148d86f44,49,50),(0xd1247319f8bc9dc,49,53),(0xdb167c6bfffacf5b,50,51),(0x92b2da5dfd8bc0b,50,53),(0x1ab1b1443b9ef5140,50,54),(0x25f849df6975e850a,50,59),(0x1cc4835bdec18fd8,51,52),(0x5d38bd61c0cff6f0,51,54),(0x24b5c05382478eaa,52,53),(0x373bb3d8863a3646,52,57),(0x18842463a6b52d89,52,59),(0x3acbd9fa3549fac9,53,56),(0x165e30cf5f05c83a6,54,56),(0x3e7035889b79e62e,54,57),(0xe4b47354fba12356,54,58),(0xb0c0e4897114114d,54,59),(0x901b2d22fd56636b,56,56),(0x63781e2cf51af5d3,56,57),(0x53c1a506695b38ab,56,58),(0xd07ed74fcfa37b4,57,59),(0x15f4494bdd332cf6,58,59)]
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
theorem conclusion : AffineWireTree.Solves t16904 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16904

namespace W113Vega13.C00.N16905
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16905
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16905.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,8616,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,13757,0x1101001020011,[.raw 2 0x177dff5 14 0x13802013901370132022402030a]⟩,⟨2,0x30f5f,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x138020137020304]⟩,⟨2,7615,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013a02]⟩,⟨2,0x220c0,0x110101021001,[.raw 2 0x35ddf7d 33 0x12f020304413b0a3a233905380a3228300a2e052d232c012714240821041a5a1b]⟩,⟨2,0x1b843,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020139020104]⟩,⟨2,64443,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201330130012e020308]⟩,⟨2,0x2ab0d,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13602012d02]⟩,⟨2,0x1bc3e,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0x22eb9,0x210011000111,[.raw 2 0x3df5fd5 6 0x12d02013602]⟩,⟨2,21243,0x1001010100112,[.raw 2 0x1f777d7 12 0x1330130012e06012f020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16905.length) := [(4142,0,0),(7317,0,1),(8040,0,2),(0x8c410,0,3),(7756,0,4),(8657,0,5),(6883,0,6),(8216,0,7),(8476,0,8),(7728,0,9),(8668,0,10),(7308,0,11),(8546,0,12),(4190,1,1),(8981,1,2),(7711,1,3),(7535,1,4),(8194,1,5),(7938,1,6),(9203,1,7),(8181,1,8),(6763,1,9),(8267,1,10),(7449,1,11),(6839,1,12),(4219,2,2),(8494,2,3),(9016,2,4),(6804,2,5),(8407,2,6),(8422,2,7),(7309,2,8),(7838,2,9),(7006,2,10),(8600,2,11),(8262,2,12),(0x167c9b,3,3),(8228,3,4),(8002,3,5),(7063,3,6),(9030,3,7),(8488,3,8),(7437,3,9),(8352,3,10),(0x229a2a,3,11),(0x388e8,3,12),(0x800caf,3,36),(0x1bb03e,3,43),(0xbaf43,3,45),(0xedd43,3,51),(0x446385,3,55),(4164,4,4),(8136,4,5),(8287,4,6),(10182,4,7),(7521,4,8),(6368,4,9),(8020,4,10),(7542,4,11),(6400,4,12),(3896,5,5),(7780,5,6),(5878,5,7),(8235,5,8),(9894,5,9),(7857,5,10),(8643,5,11),(9930,5,12),(3339,6,6),(8713,6,7),(8861,6,8),(7875,6,9),(8317,6,10),(7981,6,11),(7947,6,12),(0xfdb0d,6,47),(4407,7,7),(6603,7,8),(7958,7,9),(6178,7,10),(9274,7,11),(8414,7,12),(3996,8,8),(8963,8,9),(7970,8,10),(8374,8,11),(8403,8,12),(3872,9,9),(9502,9,10),(6970,9,11),(6752,9,12),(3874,10,10),(8590,10,11),(9456,10,12),(3772,11,11),(6472,11,12),(3697,12,12),(0x111216,12,54),(0x614d2,14,59),(30867,24,35),(0x36f49,24,51),(0x324af,24,56),(0x57b95,24,59),(21614,31,35),(39919,31,45),(0x4d3a6,31,50),(0x25480,32,46),(0x5fae7,34,43),(0x111374,35,36),(0xc8846,35,43),(98967,35,46),(47388,35,47),(0x6fde1,35,52),(0x1525bb,35,54),(0x18b0e,36,39),(0x2b103,36,45),(0x350ac,36,49),(0x103455,36,50),(0x1cff1e,36,51),(0x15b3b6,36,52),(0x29bdfd,36,55),(0x17efbd,36,59),(19493,38,46),(6446,39,46),(19371,39,56),(37497,40,50),(14277,40,59),(0x7ae66,43,47),(34602,43,48),(0x121aca,43,50),(95556,43,56),(0x385e1,43,58),(0x3959b,43,59),(26470,44,47),(0xa06af,45,46),(0x11b028,45,47),(0xc4001,46,51),(0x2066d,46,55),(0xe6449,46,59),(0x5e9dd,47,47),(0x86e02,47,49),(73701,47,51),(79261,47,53),(0x9097f,47,55),(0xe20b4,48,56),(11549,48,59),(0xe4ea2,50,51),(0x83ea1,50,53),(0x184d2f,50,54),(37916,50,55),(0x1dfd84,51,54),(0x928bd,53,54),(0x17b79d,53,59),(0xcc61f,54,56),(0x6f96a,54,57),(0x4c1ce,54,58),(0x48452,54,59),(0x2ceb3,56,56),(0x135d86,56,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(686,![40,-29,-3,7,20,6,-14,18,-20,-19,1,-13,33]),(634,![16,-2,-16,-6,-33,25,-2,-40,13,14,19,-13,25]),(215,![2,20,-13,1,30,-34,-10,-25,-4,33,-23,26,40]),(637,![27,-11,14,4,22,-12,-29,-23,-2,0,-1,-31,40]),(59049,![3,1,-4,2,1,1,-3,3,-2,-2,2,2,0]),(437,![3,-39,-34,-7,-14,29,-4,-33,19,40,21,3,-2]),(1827,![26,13,-12,29,0,-6,40,-25,-24,13,-17,12,7]),(65773,![1,1,2,0,-1,2,-2,2,-4,4,-2,-2,-2])]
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
theorem conclusion : AffineWireTree.Solves t16905 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16905

namespace W113Vega13.C00.N16906
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16906
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16906.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3172c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x33985,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x138020137020304]⟩,⟨2,0x4315e,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,8439,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩,⟨2,59813,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x262d7,0x210011000111,[.raw 2 0x3df5fd5 6 0x12d02013602]⟩,⟨2,2438,0x102101110000,[.raw 2 0x37dd5ff 8 0x131020130020304]⟩,⟨2,84280,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16906.length) := [(6608,0,0),(14932,0,1),(15681,0,2),(14515,0,3),(14462,0,4),(14348,0,5),(15337,0,6),(13717,0,7),(15143,0,8),(15092,0,9),(13783,0,10),(14808,0,11),(13053,0,12),(6817,1,1),(13831,1,2),(14522,1,3),(15088,1,4),(14722,1,5),(14531,1,6),(15479,1,7),(14981,1,8),(13800,1,9),(14913,1,10),(14442,1,11),(13797,1,12),(6192,2,2),(14552,2,3),(14701,2,4),(14577,2,5),(13894,2,6),(16260,2,7),(14678,2,8),(13959,2,9),(15618,2,10),(13747,2,11),(15512,2,12),(7278,3,3),(14536,3,4),(14564,3,5),(14529,3,6),(14515,3,7),(14559,3,8),(14538,3,9),(14531,3,10),(14554,3,11),(14544,3,12),(0x2b11d,3,16),(0x4d5b9,3,28),(0x3309f,3,30),(0x50067,3,32),(0x3c9e29,3,35),(3652,3,38),(0x2f728d,3,45),(0x2bf993,3,51),(0xdc7d5,3,52),(0x31d96f,3,54),(0xd2a1b,3,55),(7079,4,4),(14401,4,5),(14442,4,6),(14163,4,7),(14238,4,8),(14947,4,9),(14445,4,10),(14472,4,11),(15173,4,12),(7203,5,5),(14616,5,6),(14439,5,7),(14573,5,8),(14771,5,9),(14499,5,10),(14508,5,11),(14581,5,12),(7015,6,6),(14934,6,7),(14077,6,8),(14317,6,9),(14990,6,10),(14363,6,11),(15610,6,12),(6404,7,7),(14080,7,8),(15291,7,9),(13630,7,10),(15131,7,11),(14470,7,12),(6828,8,8),(14654,8,9),(14632,8,10),(14673,8,11),(15916,8,12),(6903,9,9),(14919,9,10),(14494,9,11),(14349,9,12),(6968,10,10),(14919,10,11),(13886,10,12),(7094,11,11),(14903,11,12),(0xafef9,11,46),(5772,12,12),(0x3cebf,13,46),(2362,14,16),(0x37c8f,14,34),(0xc2a3b,14,36),(0x1b965,15,57),(7942,16,40),(0x30d88,16,43),(23812,16,46),(71544,16,53),(0x1da09,20,57),(45653,21,57),(68114,22,57),(15849,23,57),(97686,24,35),(0x48d3a,24,47),(0x1cffa,24,49),(0x3bf0e,24,52),(0x3694e,24,54),(47504,25,56),(89486,25,57),(0x768a0,30,57),(0x219e2,31,52),(0x28203,32,46),(0x48f19,32,51),(0x2ec89,32,52),(42844,32,55),(0x4a48b,32,57),(43824,33,52),(0x2c563,33,57),(0x277725,34,45),(0x76706,35,36),(0x20631a,35,46),(0x5356f,36,49),(0x5266a,36,52),(0x19f2a2,36,54),(0xf0652,36,55),(2006,39,46),(5005,40,50),(3186,41,57),(0x5a380,43,48),(0xf8c10,43,52),(0x1aa951,43,56),(89139,44,51),(0x12cd86,44,54),(0xeea8a,44,55),(15722,45,50),(0x1089d4,45,52),(0x16a0ea,46,51),(0x87f09,46,54),(0x2f707,46,55),(30392,46,57),(0x10e046,47,51),(0x7dbdb,47,52),(0x3379b,47,54),(0x1561de,47,57),(0x107076,48,52),(0x26cae,49,51),(0x1a7148,50,51),(0xcd46f,50,52),(0x1c6956,50,53),(0x110c8e,50,55),(51930,50,56),(0x6f847,51,54),(0x4ab04,52,53),(0x358ec,53,54),(0x25c4cf,54,56),(0xb63b8,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(481,![40,-18,-29,0,8,10,-21,24,-16,-25,20,-3,31]),(457,![8,-25,24,0,19,-6,-7,23,0,-12,5,13,-40]),(2184,![15,3,-40,0,-9,-7,-13,28,1,5,20,-20,31]),(754,![7,26,18,0,-15,-3,-9,-28,-28,16,-6,6,40])]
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
theorem conclusion : AffineWireTree.Solves t16906 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16906

namespace W113Vega13.C00.N16912
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16912
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16912.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x9eabfe8628ca1fb2edf16,0x11021000011,[.raw 2 0x3d7dff5 12 0x13d02013c013a0137022408]⟩,⟨2,0x13b3faa062becd81807b16,0x11012000011,[.raw 2 0x3d77ff5 8 0x13d020133020204]⟩,⟨2,0x3a46ab1ca605b53568a08,0x12011000011,[.raw 2 0x3df5ff5 8 0x13d020136020204]⟩,⟨2,0x438c978dd1ddf9a24f0aa,0x1101001210011,[.raw 2 0x177ddf5 17 0xa3a0530052c1e230813020d1e0d013802]⟩,⟨2,0x7309ec56f852a40c29a36,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013c020104]⟩,⟨2,0x1c469c74f066570737712c,0x110101010002,[.raw 2 0x35dddff 14 0x12f02013a013801330130012e0a]⟩,⟨2,0x132ccaf6f333a0bc4931e,0x1101021010011,[.raw 2 0x177ddf5 10 0x13a0139013706013802]⟩,⟨2,0x556b85ef1dcc7222b4072,0x1001120111000,[.raw 2 0x1f5f57f 10 0x1390138013606012d02]⟩,⟨2,0x9a79f723368641ff811c,0x101101210000,[.raw 2 0x375ddff 8 0x13102013b020004]⟩,⟨2,0x5b9da738a92a63776f1ac,0x101101210001,[.raw 2 0x375ddfd 19 0x531052f1e2e192c01280a1d0c123c0f013b02]⟩,⟨2,0xff184bf5dbaa7afec3e,0x110021000111,[.raw 2 0x35fdfd5 10 0x12d0201390138013606]⟩,⟨2,0xfd2d9abe3632e5f4f000,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13002013a0138013106]⟩,⟨2,0x29a4a1455a03b3b18f4dc,0x1012010001111,[.raw 2 0x1df7f55 10 0x13a0138013006013102]⟩,⟨2,0x23c4633213e369d3d11f0,0x1102100111100,[.raw 2 0x17df55f 8 0x136020204013d02]⟩,⟨2,0x72b41a56b18cd4086d4b2,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13602012d02]⟩,⟨2,0x4afd33667bb728b56394c,0x1100120111100,[.raw 2 0x17df55f 12 0x13c013a0137022408013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16912.length) := [(0x441449d7fc3e316759a72,3,40),(0x9417b849a47616c21097c,13,36),(0x2e812c444edbe15c0511de,13,46),(0xe1b02dfdbc74691bb7228,14,47),(0x15eb89913529f57ae8f982,14,50),(0x3db47558d33246dece0dc,14,53),(0x33ecf227623a5baecd3b02,14,58),(0x5f26acded556706d682818,15,36),(0x8fe1803c64227e7531864,15,46),(0x35407b0052121914244898,18,35),(0x1ce3ba2483c819ef7fca2c,19,51),(0x13907e55c154bd2c26aa8,20,51),(0xeeb73cc2376ee8c1a0a28,22,35),(0x2154d1ed51dc3946d35b8e,22,51),(0x19000bacac89af362ab146,24,54),(0x16a19ff61191927f2b8ac4,24,57),(0xdc890ea7c7a70e9098bf0,25,58),(0x1c2d28de467d11e8d9d164,26,46),(0x298690e20c005fbbe8cd90,26,58),(0x892e226e70c284b15fe8b0,29,36),(0x18d066c55e238a86d220d8,29,44),(0x29f973f13759266d55b98,29,61),(0x1067b5f2db6a377d700dbc,30,36),(0xf72b732112714cc5ab2a0,31,34),(0xbdc5a51555d31357fe020,31,45),(0x967a987ae3e6ad7560c4a,31,47),(0x88c5d78426b984cf087ee,31,55),(0xcb7b665c4176f47f9bd80,31,59),(0x478f88c18799110dab6354,32,36),(0x16fe6b4f1bdad084c0f952,32,46),(0x259e602596e2ea7f948d74,32,58),(0x96f335aade872c8ebf30c,33,51),(0x2d0a8a42e8e8a82593668a,33,58),(0x1f439d98aed211cbd5789c,34,56),(0xcf4ab9bd143c6b3ca06836,35,48),(0x260d476e0533e0f085592e,35,53),(0x3d8e9db722da3de995674,36,38),(0x6742224311ad3f1af8bc,36,41),(0x990ce9a4c98f1b2951ab7c,36,50),(0x5ab7e77209ea124d502cfa,36,52),(0x10202e1492fe0149a9444,38,58),(0x377374a5beac16675e0,39,39),(0x23f3917776f13a5f81d68,39,44),(0x13a3a20cdbf5a7137c04b,39,50),(0x99177f79f7def05ffde,39,61),(0x37b4f0b03f4359e4e643,40,46),(0x3ef7887d1b2e8d158bf83,40,47),(0x1ccce850b8eea2c496eb9,40,58),(0x2b2224306ed5360207157,40,59),(0xba761dcd3fd96bb0b254,42,58),(0x357145761b3056632285fa,43,50),(0xd47863565f96c8f6b6f8c,44,44),(0x18255519aeb1bb9dfee82b,44,50),(0x4d9378c54ffbc5b2713855,44,53),(0x3a40410242ec6a626895de,44,54),(0x1c85ddfd8d67ba4eacf3b6,45,45),(0x443bd23afcb90d0b7f3d24,46,50),(0x2d6acb720c6f810dd73590,46,52),(0x233e4fccbb77a74d8f1277,46,59),(0x3166e96c4d8905c42fce7d,46,60),(0x25055081d7768c93916954,47,52),(0xcb765dd1d5d9309ded505,47,55),(0xef1f2fd823c929c422a73,47,60),(0xb2b5aa3dcd14590c632058,50,51),(0x2c5647c863a0b46fe69906,50,53),(0x7ff660af2c5e16901f4c0,50,57),(0x541623fb7226ff53790a3e,51,54),(0x1f39da0fb0676c1e3954b5,51,59),(0x354cfa64b8bc180d91fbdd,52,52),(0x8ab2f093ba1bffdaef3b17,52,54),(0x195c87bdf4b1aa2de2c1cc,54,57),(0x12460c0fd4e192262aed0,55,56),(0x9398efccf036ddcbedbd9,56,56),(0x6aa35911fc6d3611564d,57,57),(0x201fafefec75637ba962ba,59,59),(0x81a88d9b712cfbfac168c0,61,61)]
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
theorem conclusion : AffineWireTree.Solves t16912 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16912

namespace W113Vega13.C00.N16913
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16913
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16913.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,35185,0x1100100121100,[.raw 2 0x17df75f 19 0x13d020a3805340f32021f02190218040d140f]⟩,⟨2,0x18e97,0x2100100111100,[.raw 2 0x37df55f 6 0x13d02012b02]⟩,⟨2,79236,0x120101010001,[.raw 2 0x37dddfd 32 0x12f025f3c733b0a3805371e360a3423321430052e052704211a1d281601f01b]⟩,⟨2,0x2cda2,0x110101020001,[.raw 2 0x35ddffd 23 0x12f021e3d233b053a1e341e32052e0127081a0e183c13]⟩,⟨2,71383,0x1101001210011,[.raw 2 0x177ddf5 25 0xf3d193a0a32052e052c5a2302191a13060e060d6415013802]⟩,⟨2,4835,0x1101201010011,[.raw 2 0x177ddf5 12 0x13a01310130022408013802]⟩,⟨2,88094,0x1121001010011,[.raw 2 0x177ddf5 23 0x53d0a3b053a0a360f320a2f0213060e020d1913013802]⟩,⟨2,28524,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013d02]⟩,⟨2,24885,0x20110101100,[.raw 2 0x3fd775f 23 0x13802053d0a3b053a0a360f320a2f0213060e020d1913]⟩,⟨2,0x3132c,0x1001120111000,[.raw 2 0x1f5f57f 10 0x1390138013606012d02]⟩,⟨2,13898,0x120101011001,[.raw 2 0x37ddd7d 14 0x13a0138012f06013b0131013006]⟩,⟨2,56695,0x1012010001111,[.raw 2 0x1df7f55 10 0x13a0138013006013102]⟩,⟨2,73300,0x110021000111,[.raw 2 0x35fdfd5 10 0x12d0201390138013606]⟩,⟨2,30228,0x1001010121110,[.raw 2 0x1f77757 23 0x1e3d233b053a1e341e32052e0127081a0e183c13012f02]⟩,⟨2,1373,0x210011000111,[.raw 2 0x3df5fd5 6 0x12d02013602]⟩,⟨2,5096,0x1001010101112,[.raw 2 0x1f77757 14 0x13a013801330130012e0a012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16913.length) := [(5345,0,0),(9851,0,1),(10113,0,2),(10254,0,3),(10656,0,4),(10443,0,5),(10167,0,6),(10488,0,7),(10189,0,8),(10427,0,9),(10341,0,10),(10350,0,11),(10082,0,12),(5698,1,1),(10938,1,2),(11073,1,3),(9823,1,4),(9958,1,5),(10182,1,6),(10437,1,7),(10696,1,8),(9644,1,9),(10422,1,10),(10093,1,11),(11221,1,12),(5353,2,2),(10783,2,3),(10031,2,4),(10190,2,5),(10264,2,6),(10413,2,7),(10368,2,8),(9860,2,9),(10414,2,10),(10059,2,11),(11085,2,12),(5640,3,3),(10100,3,4),(9995,3,5),(9847,3,6),(10634,3,7),(10581,3,8),(9551,3,9),(10417,3,10),(10048,3,11),(11232,3,12),(0x521a2,3,47),(5369,4,4),(10429,4,5),(10137,4,6),(10432,4,7),(10333,4,8),(10667,4,9),(10205,4,10),(10578,4,11),(9642,4,12),(5270,5,5),(10532,5,6),(10241,5,7),(10128,5,8),(10610,5,9),(10322,5,10),(10379,5,11),(10117,5,12),(5442,6,6),(10049,6,7),(10110,6,8),(10590,6,9),(10454,6,10),(10315,6,11),(10307,6,12),(5260,7,7),(10379,7,8),(10139,7,9),(10353,7,10),(10274,7,11),(10504,7,12),(0x28509,7,51),(5332,8,8),(10306,8,9),(10256,8,10),(10505,8,11),(10219,8,12),(5550,9,9),(10182,9,10),(10769,9,11),(9259,9,12),(5227,10,10),(10209,10,11),(10679,10,12),(5335,11,11),(9642,11,12),(0x6ed62,11,36),(6028,12,12),(0x24bb58,12,58),(62253,14,50),(46972,15,51),(0xb6a4c,18,50),(0x29c6c,24,46),(0x97fe1,24,51),(0x35329,24,54),(0x34aea,26,46),(69500,26,51),(84071,28,51),(0x2e9de,29,51),(0x4020a,30,51),(0x46a58,31,50),(0x563f3,31,51),(0x36a5d,33,51),(0x378daa,35,36),(0x1bb70c,35,43),(0x900e2,35,53),(0x15ef6f,35,57),(0xa8716,35,58),(0xbf023,36,49),(20449,36,51),(0x65a68,36,52),(0x1fef5c,36,54),(0x16a0f5,36,56),(0x1a2d1,36,58),(55829,39,46),(3745,40,50),(0x14e6fe,43,50),(0x8bc29,43,52),(0x38714,43,56),(0xb545c,43,59),(0x6f722,43,61),(0x30a92,44,47),(0x46c99,44,58),(0x138ac6,45,58),(0xfceb3,46,49),(0xa32d4,46,50),(47075,46,52),(0x2dc7e,46,54),(0xa871c,46,57),(0x1b9e1,46,58),(0x60cd9,46,59),(0x2437f,46,60),(0x14214c,46,61),(0x112a53,47,49),(0xc7afe,47,50),(0x2e2a9,47,54),(0x1bcd5,47,58),(0xc4206,47,59),(0x1e5896,50,54),(30178,51,52),(0x163ec6,51,54),(0x1c973,51,56),(0x7c729,52,53),(0x323ff,52,57),(0xdbf82,53,59),(0x27ef0,54,54),(0x145b40,54,57),(0x94275,54,60),(0x166f44,54,61),(0x435bf,55,58),(0x3ca3d,56,56),(0x2a879,57,57),(0x100dfd,57,58),(29937,57,60),(0xce45d,58,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(76330,![4,-4,-1,1,2,1,-2,2,-2,-2,1,-2,2]),(280,![39,-40,-8,12,22,8,-18,19,-25,-16,9,-17,21]),(0x644c4,![1,0,1,1,-2,1,0,0,-2,-1,1,4,-1]),(679,![8,10,-5,29,20,-18,-40,17,30,-6,-11,18,-25]),(936,![8,-29,-19,-27,16,10,6,-5,-3,28,-6,15,-40])]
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
theorem conclusion : AffineWireTree.Solves t16913 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16913

namespace W113Vega13.C00.N16914
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16914
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16914.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x2d9939ff05c80bae7aa96,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013a0138012e020c08]⟩,⟨2,0x2d4573f5be7fbdfc734fc,0x110021000111,[.raw 2 0x35fdfd5 10 0x12d0201390138013606]⟩,⟨2,0x571ad612c322553a8bae,0x120101010001,[.raw 2 0x37dddfd 33 0x12f0201fa3b323a32387d364b347d327d30322e082702261e201e183c1603c21b]⟩,⟨2,0x158c3590a8f529eecc530,0x110101020001,[.raw 2 0x35ddffd 31 0x12f0201b93b413a3c365a343c321e30232e3c2c01270c21081a3e1801d219]⟩,⟨2,0x2e1207bd5c36f065727f2,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x2893ae1c65d9db4c88d4,0x1101001210011,[.raw 2 0x177ddf5 17 0xa3a0530052c1e230813020d1e0d013802]⟩,⟨2,0x3964604671f63bf217902,0x1101021010011,[.raw 2 0x177ddf5 8 0x134020c04013802]⟩,⟨2,0x9e08ed667a4e800890f4,0x1121001010011,[.raw 2 0x177ddf5 25 0xf3b0a3a0f360f3205300f2f052c0213060e020d1e15013802]⟩,⟨2,0x3dcd9f143d5dc2bd12a1c,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013a0138012c06]⟩,⟨2,0x114b07737edbe38267208,0x110101000021,[.raw 2 0x35ddffd 31 0x13c0201b93b413a3c365a343c321e30232e3c2c01270c21081a3e1801d219]⟩,⟨2,0x219d0982ed639adeff3fa,0x210011000111,[.raw 2 0x3df5fd5 6 0x12d02013602]⟩,⟨2,0x26b117da8a76800e2b196,0x110101011002,[.raw 2 0x35ddd7f 12 0x13a0138012f06012e020c04]⟩,⟨2,0x9ea2ae39ab2f64cf41fc,0x121001010011,[.raw 2 0x377ddf5 12 0x13a01370132060138020c04]⟩,⟨2,0x28072b31b304e018d669c,0x1001120111000,[.raw 2 0x1f5f57f 10 0x1390138013606012d02]⟩,⟨2,0x20e0606ca59a54e844ba4,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13902013a0138013706]⟩,⟨2,0x32c217d82459e7d74a516,0x1001010111120,[.raw 2 0x1f7755f 31 0x1b93b413a3c365a343c321e30232e3c2c01270c21081a3e1801d219013c02]⟩,⟨2,0x140cdb88e5fad7261321a,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13002013a0138013106]⟩,⟨2,0xcdda71c4daa0fc61c880,0x1012010001111,[.raw 2 0x1df7f55 10 0x13a0138013006013102]⟩,⟨2,0x2f83d6b8aeefa610ef38,0x1011010000211,[.raw 2 0x1d77ff5 10 0x13002013a0138012c06]⟩,⟨2,0x23dfdd83c49d145be82fe,0x20110101100,[.raw 2 0x3fd775f 25 0x138020f3b0a3a0f360f3205300f2f052c0213060e020d1e15]⟩,⟨2,0x172d8fc99c9a8c0c3136,0x10110201100,[.raw 2 0x3dd7f5f 17 0x138020a3a0530052c1e230813020d1e0d]⟩,⟨2,0x1491d09815995ede4237a,0x100102111100,[.raw 2 0x37df55f 10 0x13a0138012c06012b02]⟩,⟨2,0x18f88bc0032abf94f46ca,0x102101110000,[.raw 2 0x37dd5ff 10 0x13102013a0138013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16914.length) := [(0xaa96b91a06b6fac97ada,3,40),(0x8c229db8b58399961ba94,13,46),(0x4d5aa5beb65320be8ed74,13,48),(0x8ea2d11ca9a6100bfd6d0,14,52),(0x9ae00e8ce52f48b887498,14,59),(0x25e63e3147e4db6a7bf0a,15,54),(0xe6468c15d033d6795dcb4,15,58),(0x9325be4c5c8fca8e308d2,18,59),(0x77df237411f71799c2148,22,35),(0x46e59b3013d0308b63d02,22,59),(0x1bf0a26c015da93fb303a,23,50),(0x12adc4b1006d425db07500,23,54),(0x1ebcfa2ad9868b87f5e54,24,24),(0x5cfa55f29c77970ad72ee,24,50),(0xa680d82bfe1b97593b2,24,51),(0x133099cdc9e60c746556e,24,59),(0x16fafec568e108e8f538c,25,46),(0x39b26e9a69ab6f89649a8,25,54),(0x1353007c739458113a4a18,26,35),(0x1a85d552d25f0b111283e,26,51),(0x82db79f8e89947cd81368,27,60),(0x42c8f38bf6123b71eb93e,28,60),(0x88ed0c3c2a7ffbe73c0e,29,47),(0x6000d808a31039d29cf58,29,60),(0x175133057dfb7336a0cd64,31,35),(0x38c410fa7711cfa2d2264,31,59),(0x89e607a9e6e6c5b584142,31,60),(0x22fa14612e52c761c2272,32,44),(0xbd6400bce2dd044bcc92c,32,58),(0x1c61753d3d39ef809e4dc,32,60),(0x6e7be879cc81c381de186,33,51),(0x6764bc9e69581ed609f28,33,58),(0x2a465d899c86fba3ff9b86,35,46),(0x1764a9bc427c8058f74da,35,53),(0xa16b713d40320a6f0844,38,46),(0x700df57d6c63cb753dfc,38,54),(0x2f1f3549cfef6d87950c,39,44),(0xe081bf22bb42e88c6638,39,60),(0x9f30eaad531aa91aa00e,40,46),(0x28ff309d71e58cb1873e4,40,47),(0x6fed974369f0d65e7f09,40,52),(0xfefeb8c70c6e7944e630,40,57),(0x5582334e4ca9f6b52084,40,58),(0x17bf04b61e6bc01bf1c83,40,59),(0x5643d216309c1390ccbc,42,60),(0x36dacdcae20ea0208c8b0,43,43),(0x1e25cc1c12b1b4b7fd8bba,43,57),(0x1a51662010aeb998ac3818,44,49),(0xd6757dd9e8a66ecf35b67,44,54),(0xc987f3a8f4bd519b8a72c,45,45),(0xb3e47f2d6117265a530,45,58),(0xefb50bac0f1dd3e2cc435,46,51),(0x3dd6f9f51ad5cef0df710,46,59),(0x696b4fe998e68ce4f25a4,48,55),(0x2e29344491b64152df1b9,48,59),(0xd322973c66432753094f,49,49),(0x8e7ee9126a109ec9cd2e9,49,50),(0x159c8a935dbc6c7e53e1eb,50,51),(0x2bae46183a32319d64965,50,52),(0x1564512bb49b91a40ca3ab,50,53),(0x10243b1a7a13ec947c3fe7,50,57),(0x2fe2356888163605c63f2,51,54),(0x2e9e5664fe8d51e81f993,51,58),(0x1250549729e94d495c7f22,52,53),(0x7cb43dcd51b82e2753bdd,52,57),(0x1b88e8bd3c48aff8b68a15,52,58),(0x3f65edd83f7d80381f26c,53,59),(0x38a2b69a50a6dfb50a6384,56,56),(0x16658340222579a4a08e4,58,58)]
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
theorem conclusion : AffineWireTree.Solves t16914 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16914

namespace W113Vega13.C00.N16915
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16915
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16915.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x6395d84936c8,0x1101021010011,[.raw 2 0x177ddf5 10 0x1340133013006013802]⟩,⟨2,0xe1e27062c2e,0x1101001210011,[.raw 2 0x177ddf5 17 0xa3a0530052c1e230813020d1e0d013802]⟩,⟨2,0xc11fee917c1c,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201330130012e020308]⟩,⟨2,0x3ea0d2db716,0x110101011002,[.raw 2 0x35ddd7f 12 0x12f02030401330130012e06]⟩,⟨2,0x3436e0473e40,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x34d66b367ab4,0x1001120111000,[.raw 2 0x1f5f57f 10 0x1390138013606012d02]⟩,⟨2,0x100564a24b50,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x667b6f8c9cc,0x1001010100112,[.raw 2 0x1f777d7 12 0x1330130012e06012f020304]⟩,⟨2,0x3f8c08d1cd4,0x1001010101112,[.raw 2 0x1f77757 12 0x1330130012e020308012f02]⟩,⟨2,0x1a4b12723c1c,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16915.length) := [(0x71fb5e5d9a28,3,44),(0x27193aac1b0cc,12,35),(0x2446cc53b3da,12,52),(0x18703f8966af2,12,54),(0x372b01e296a,13,58),(0x9fa3c649548,14,47),(0xde25480308c6,15,46),(0x14949fd829f4,15,51),(0x734b73ed30dc,15,58),(0x13ff6de03db10,15,59),(0x6080db4be008,16,45),(0x1efb4a72da80,16,46),(0xdc8dc1d10160,16,51),(0x54cb9496cee,16,59),(0x9a7cfc66f94,18,58),(0x11dde58ceb30,24,24),(0x358126312cfc,24,44),(0x31f4f7fcc3b2,24,46),(0xac5da058b3c6,24,51),(0x2ae0f8e0e2a6,24,59),(0x837adabbab58,26,51),(0xf797de24de52,26,58),(0x1ab5cc23ce4e,28,58),(0x2b6cd7d2c02,29,39),(0x13fb205d63f6,31,47),(0x37211f9183a,31,50),(0x5b96ff58b49c,32,36),(0x728f37f48bd2,32,46),(0xb20126bbb2ee,32,51),(0x1c9f3997dc3c,32,58),(0x52ff07ec71a2,32,59),(0x23fbc6f1396c,33,59),(0x2e330030db9fc,35,35),(0x450e81006c992,35,45),(0x1e6da962968ec,35,46),(0x40c6c413dfd7a,35,48),(0x13d754f9068cc,35,53),(0x325b3894c6ff2,35,56),(0x1ff886846fae0,35,57),(0x354f90e1c5566,35,58),(0x120491e7c684,36,38),(0x3b7f9251ec94,36,39),(0x9957d8ac82cc8,36,47),(0xd335f0dde59c,36,50),(0x1718b70e3289e,36,52),(0xd66312427b82,36,54),(0x575d7185f6,39,39),(0x18f1d0933e5d,39,45),(0x2533069b411f,39,50),(0x97fe2321ffc,39,59),(0x130d98942e949,43,47),(0x151b0be90f97c,43,52),(0x1423ffb8d6e67,43,54),(0xcc1f2939f20a,44,44),(0x10e1c950fc876,44,46),(0xdb96901bb88d,44,51),(0x283076ef0ff1e,44,58),(0x1fe973dd12a11,44,59),(0x621a192d37b5,45,45),(0x81b9ff3df735,45,46),(0x3752ed800d622,45,58),(0xba8ed9797b5b,45,59),(0x1edbfc7f42eb1,46,50),(0xd1a64cf1f1a7,46,52),(0x16cecaa0a76c,46,57),(0x370d79c9e966,47,48),(0x2571c3f4a259,47,53),(0x116922516f2dc,47,58),(0x24ebd8c865c19,48,57),(0x46be7072e6cc5,50,51),(0x1203ca1d0fa26,50,53),(0x49891ed12b855,50,59),(0x83dc6e094a3d,51,51),(0x2aed9d31020fd,51,52),(0x28fe7a0a87315,51,54),(0xcfc2957cbdbb,52,58),(0x29e5853b6d194,52,59),(0x3ff53cb0ae1b,53,54),(0xd528df2f29a6,54,57),(0x13721759c4c02,57,57),(0x1610aaeed6479,58,58),(0x52783e552531,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t16915 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16915

namespace W113Vega13.C00.N16918
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16918
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16918.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xde524f035d7a7f588d6,0x110101020001,[.raw 2 0x35ddffd 10 0x12f02013c0202020106]⟩,⟨2,0x22d062b7d0c270148c4,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x14288dc0aa83df709a6e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1290762b5cd7bad2da02,0x1001020111000,[.raw 2 0x1f7f57f 32 0x13c02193a3239019b2d192c042a02290284241e21321f481b0a1a140f03e519]⟩,⟨2,0x2abc36cd84e3b5ec086,0x1001010121000,[.raw 2 0x1f7777f 21 0x13c022330052f232c01291a21021d021902104611]⟩,⟨2,0x5bee9c00d65ebcd91c8,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0xc39fac373c403d98ab0,0x110101020011,[.raw 2 0x35ddff5 10 0x12f020104013c020204]⟩,⟨2,0x9c006d0975c9e1118ec,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13602012d02]⟩,⟨2,0x5b5ee4b7bd11eaeaf38,0x102101111000,[.raw 2 0x37dd57f 8 0x131020304013002]⟩,⟨2,0x22d4e0c346f41c6ccc4,0x120101111000,[.raw 2 0x37dd57f 23 0x53c053b053a0a3305320420021d021c02101413013002]⟩,⟨2,0x1c4983998e24f26f9d8,0x1001010200111,[.raw 2 0x1f77fd5 25 0x12e020c04053c053b053a0a3305320420021d021c02101413]⟩,⟨2,0x9b0a2f69207d854be38,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x9ef9f33d43a97930584,0x20110101100,[.raw 2 0x3fd775f 12 0x1380201360132012d020c08]⟩,⟨2,0x1d696d0d61aa5284954,0x1010010201111,[.raw 2 0x1df7f55 12 0x13002240223020308013102]⟩,⟨2,0x4760a7358aa569c21ec,0x1101100211000,[.raw 2 0x175fd7f 35 0x136022d3a37392d3832355a320f3001822d022702982402ac230e1a0a150a0201dc1b]⟩,⟨2,0xbbff007eca19a4860a,0x1100101211000,[.raw 2 0x17ddd7f 17 0x13302053a0a2e0220021d0416020d0f0d]⟩,⟨2,0x403f0f35b059b64b3ce,0x10120101100,[.raw 2 0x3ddf75f 8 0x138020134020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16918.length) := [(0x4886288f8c1cf0263bb0,12,26),(0x9d05df8eb9707d54354,13,51),(0x1643cbd84b6111f1744,14,14),(0xc9972bd91e4fd4883c,14,39),(0x1a2749f2ae125e38e694,14,46),(0x28cd9c5fd11ecde2c7fa,14,48),(0x1cfd0ab5afcf7401b1de,14,51),(0x1e3c1949dbf6586b4c7e,14,57),(0x17724e8f7830b6b01fa,14,60),(0x104b2d407b5429503cac,15,59),(0xf68308a9eccdfe897ac,16,53),(0x1fcdd8f1f73289d25350,16,59),(0x58fd9d2fb11f5dc4652,18,51),(0x1eaca1b14b94b0aac4dc,18,60),(0x5ad217b4506c67d59c2,19,51),(0xda200f4ccf28811686c,20,51),(0x7ea79fb2211f368a19cc,22,36),(0xe197da8d58ccbbd7894,22,48),(0x1508ef9154206610e158,22,59),(0x69b88714a45de4e1394,24,35),(0x7416615dce99580212a,24,46),(0x34f212bf06688ef9c662,24,51),(0x11589ec105e95703cfcc,25,48),(0x181d868d92a1fa6cfc14,25,60),(0x1267ca2145831293b33c,26,35),(0x3df54bf1c48823fb823c,26,46),(0x16c44e037ba8bf55c25a,26,51),(0x1e5b568fa97010129b96,26,60),(0x104a01d553f922e30cb0,29,50),(0x90b37a82bde97054732,29,51),(0xf98eb37a69949ee7bf0,31,50),(0x67c52939462939bf4e0,31,59),(0x37f9db97421e355e2ba0,32,36),(0x6b9308b5a6bd24e8be4,32,54),(0x4e0f7e1ffcba8935a00,33,33),(0x27f884b4bbffd1e6b3c4,33,51),(0x36925cd765eb3ca6a60,33,59),(0x2d46ade603389128b246,35,48),(0x9a3044b88771474cf01a,35,53),(0xcd4047c56589e1750c6,36,39),(0x81f831230e149d6eb6e2,36,50),(0x27abdf73c59400bfd3e,38,46),(0x16a0d548f6fc1ad7709,38,54),(0x6ec8302381b992a21,39,39),(0x75245f2a40319ed1,39,44),(0x34020e26da12adb9b50,39,46),(0x311397d811045a4452e,39,49),(0xc7abb2edb1453b850,40,54),(0x186d98e068686c05b95,40,60),(0x29262cdca98cf367c41,41,54),(0x3d1a0f454b59d452b0,42,54),(0x47eb601a0ada61c27c45,43,43),(0x47adf6201e1745cf77eb,43,47),(0x203f1857eabbfcc3eeda,43,58),(0x209d43d81773d24b4560,44,46),(0x28c4672ba8b7d2f1d314,44,50),(0x3173113793a211d5a37a,44,53),(0x26e242d71a1b72a05ff8,44,54),(0x29e129d3aeb1b31ac1f8,46,50),(0xa7982c82cd35ee75432,47,50),(0x159d0d822204ced5a09d,47,53),(0x2fe03350160120771d7d,47,54),(0x24ed599badb73ea0d115,47,58),(0x76e09820f12a81e9e01e,47,59),(0x33115ab06c3cce50afc,48,51),(0x20f0dcf365c5586d9899,48,60),(0x6742dac3723526a5dbe,49,49),(0xeb1a518f37c12aaa23f,49,50),(0x165c9be2567708a2a6ef,50,53),(0x21e2b0801c8e769491f1,53,58),(0x1ac2af38b82a9f7110a5,54,58),(0x5ae8e84285330826f87,56,59),(0x41f3b23763c0397a85e2,58,58),(0x20b180f7fce8a563de60,59,59),(0xae1c66bdf58ff2ba27c,60,60)]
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
theorem conclusion : AffineWireTree.Solves t16918 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16918

namespace W113Vega13.C00.N16919
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16919
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16919.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3625e,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x42ae5,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,61791,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1a600,0x110201000111,[.raw 2 0x35fdfd5 10 0x13c0201390138013606]⟩,⟨2,0x1eb8f,0x1001210111000,[.raw 2 0x1f7757f 10 0x1390138013606013c02]⟩,⟨2,2040,0x210011001011,[.raw 2 0x3df5f75 10 0x13b0201360130012c06]⟩,⟨2,32229,0x120011001011,[.raw 2 0x37f5f75 27 0x13b02053c0f3a0f3614320f30052c0a22042004180211280c1917]⟩,⟨2,16239,0x1101201010011,[.raw 2 0x177ddf5 10 0x13c0139013606013802]⟩,⟨2,0x190be,0x20110101100,[.raw 2 0x3fd775f 12 0x1380201360132012d020c08]⟩,⟨2,56325,0x121001010011,[.raw 2 0x377ddf5 12 0x1360132012d060138020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16919.length) := [(855,0,0),(1995,0,1),(1453,0,2),(1672,0,3),(2230,0,4),(1442,0,5),(2036,0,6),(1692,0,7),(1465,0,8),(2312,0,9),(1563,0,10),(1478,0,11),(1515,0,12),(1341,1,1),(2502,1,2),(2375,1,3),(2591,1,4),(1423,1,5),(1827,1,6),(805,1,7),(1321,1,8),(2110,1,9),(1290,1,10),(1821,1,11),(1398,1,12),(0x38b75,1,51),(0x5d943,1,53),(0x76f8f,1,60),(1568,2,2),(2999,2,3),(2131,2,4),(1873,2,5),(1475,2,6),(413,2,7),(2307,2,8),(1162,2,9),(1680,2,10),(1803,2,11),(184,2,12),(1380,3,3),(2004,3,4),(1849,3,5),(1440,3,6),(676,3,7),(2079,3,8),(1151,3,9),(1665,3,10),(2046,3,11),(783,3,12),(0x3bda07,3,35),(0x33c287,3,44),(1246,4,4),(1306,4,5),(1886,4,6),(1246,4,7),(941,4,8),(2204,4,9),(1305,4,10),(1832,4,11),(2131,4,12),(1006,5,5),(1544,5,6),(1744,5,7),(2304,5,8),(1193,5,9),(2003,5,10),(1768,5,11),(1225,5,12),(990,6,6),(1754,6,7),(1259,6,8),(2280,6,9),(1529,6,10),(1792,6,11),(2243,6,12),(1600,7,7),(1630,7,8),(1825,7,9),(2021,7,10),(1478,7,11),(2875,7,12),(1265,8,8),(680,8,9),(2141,8,10),(1970,8,11),(1333,8,12),(1447,9,9),(1282,9,10),(1731,9,11),(2670,9,12),(989,10,10),(1789,10,11),(1692,10,12),(777,11,11),(1113,11,12),(1064,12,12),(0x15c801,12,54),(0x174082,12,59),(0x6eeab,13,46),(0x1dd5b,13,59),(0x970e4,14,36),(0x33322,14,46),(0x1b356,15,46),(0x256fe,15,54),(58604,15,59),(0x1ad37,16,36),(43692,16,46),(84819,16,48),(0x7790a,17,54),(7425,19,54),(0x32d22,19,59),(25058,21,54),(0x5ebe0,22,59),(87164,24,35),(0x5ada1,24,46),(0x5a0b9,24,51),(2437,29,54),(0x4396f,30,54),(0x2c8f1,31,50),(0x45522,32,46),(40078,32,54),(0x290cf,32,59),(88914,33,51),(0x1d340,33,54),(0x7f98d,33,59),(0xb765f,34,53),(0x3754e,34,60),(0x292510,35,36),(0x2562d9,35,46),(0x26594,35,57),(13667,36,39),(0x14b610,36,47),(0xc62fc,36,48),(0x1c20f9,36,50),(0xf8bf6,36,51),(0x67875,36,54),(0x2f0f0,36,58),(0x15b164,36,60),(1419,39,46),(3779,39,47),(8493,39,58),(11025,40,59),(0xfe49d,43,57),(0xd4bbc,43,59),(0x5326f,44,46),(0x1b4016,44,50),(0xe5278,44,51),(0x3409d,44,53),(0x1246df,44,60),(0x1f2fd,45,54),(0x351ed,46,51),(0xea6c7,47,54),(41082,47,57),(0x14ec3d,48,57),(0x963ef,50,51),(0x65dea,50,53),(73710,50,57),(0x98a26,50,60),(12520,51,52),(0x7f4b4,51,58),(0x495e5,51,59),(0x240e1,52,60),(0x213495,54,57),(0x65f90,58,60),(0x2017e,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(22,![12,36,40,33,27,-7,-12,-25,-14,-12,-10,7,5]),(680,![22,-12,-14,-1,25,-15,4,-24,13,6,0,-13,-40]),(1141,![3,19,27,19,9,-1,6,-40,4,5,-8,8,-36]),(19,![28,9,27,1,-1,1,-12,-8,-17,-14,-8,26,40]),(1466,![22,26,31,2,8,-6,-1,-40,-1,-3,-10,29,-1]),(1237,![6,5,9,14,-13,8,-12,5,-12,-12,6,-5,40]),(2433,![16,13,-22,-18,23,-20,18,5,-34,40,-16,-4,27])]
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
theorem conclusion : AffineWireTree.Solves t16919 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16919

namespace W113Vega13.C00.N16923
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16923
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16923.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1a2b5,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013c020104]⟩,⟨2,77991,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,36830,0x1021011000011,[.raw 2 0x1f75ff5 14 0x12b02013e013801360132012c0a]⟩,⟨2,0x1f744,0x1210010001111,[.raw 2 0x1df7f55 6 0x13e02013102]⟩,⟨2,0x18c2c,0x1001010121100,[.raw 2 0x1f7775f 25 0x13c020a3e05340a3314320a2f052e052c1e24061d04102315]⟩,⟨2,38971,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,12264,0x1001010121110,[.raw 2 0x1f77757 8 0x13c020104012f02]⟩,⟨2,95808,0x201101110000,[.raw 2 0x3f5d5ff 6 0x13102013e02]⟩,⟨2,0x19022,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13b020304012d02]⟩,⟨2,36099,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d02013b020304]⟩,⟨2,19386,0x1121001010011,[.raw 2 0x177ddf5 29 0x143e0a3b0f3614332832052f0a23021d021302100a0e040d3219013802]⟩,⟨2,0x1c58f,0x1101021010011,[.raw 2 0x177ddf5 25 0xf3e053b1e3905370a361e340f330213060e020d3c15013802]⟩,⟨2,91947,0x20110101100,[.raw 2 0x3fd775f 29 0x13802143e0a3b0f3614332832052f0a23021d021302100a0e040d3219]⟩,⟨2,34715,0x120100111100,[.raw 2 0x37df55f 14 0x13e013801360132012c0a012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16923.length) := [(6917,0,0),(14075,0,1),(12799,0,2),(13386,0,3),(13581,0,4),(13806,0,5),(14044,0,6),(13754,0,7),(13810,0,8),(14419,0,9),(13637,0,10),(13787,0,11),(13911,0,12),(7940,1,1),(12020,1,2),(12107,1,3),(13534,1,4),(13465,1,5),(15485,1,6),(13767,1,7),(13523,1,8),(14762,1,9),(12716,1,10),(13798,1,11),(15220,1,12),(0x5a907,1,47),(0x57f28,1,53),(7898,2,2),(15095,2,3),(14080,2,4),(13841,2,5),(12381,2,6),(13395,2,7),(14317,2,8),(13278,2,9),(14416,2,10),(13298,2,11),(12292,2,12),(7488,3,3),(14331,3,4),(14072,3,5),(11768,3,6),(13456,3,7),(13638,3,8),(13905,3,9),(14057,3,10),(14065,3,11),(12857,3,12),(0x33c88e,3,58),(0x220bf,3,61),(0x9538b,3,62),(6802,4,4),(13530,4,5),(13799,4,6),(13753,4,7),(13908,4,8),(13430,4,9),(14076,4,10),(13664,4,11),(13498,4,12),(6882,5,5),(13690,5,6),(13888,5,7),(13813,5,8),(13220,5,9),(14115,5,10),(13691,5,11),(13478,5,12),(7623,6,6),(13714,6,7),(13606,6,8),(14431,6,9),(12621,6,10),(13535,6,11),(14881,6,12),(6868,7,7),(13694,7,8),(14069,7,9),(13611,7,10),(13739,7,11),(13809,7,12),(6879,8,8),(13042,8,9),(13731,8,10),(13659,8,11),(13518,8,12),(6761,9,9),(13574,9,10),(14286,9,11),(14916,9,12),(0x16ff6e,9,51),(6931,10,10),(13808,10,11),(13120,10,12),(7032,11,11),(13854,11,12),(0x1500d5,11,51),(7431,12,12),(0x279e7,13,46),(92492,14,50),(0x1d027,16,53),(57480,17,51),(0x19f91,17,52),(0x599ba,24,51),(5063,24,54),(7161,31,35),(0xa74b3,33,51),(0x283214,35,36),(0xd8fce,35,46),(0xfd15e,35,53),(0x9115e,36,50),(0x2940b,36,54),(0xe1e0d,36,58),(0x22665,36,59),(31313,39,46),(2481,39,47),(3193,39,62),(0xd5ecb,43,50),(2323,44,46),(0x2534a,44,52),(0x3665d,44,54),(0x40aa3,46,50),(0x8d7b5,46,51),(0xcc713,46,52),(0x1e9d5,46,54),(0x97ebc,46,58),(0x9a33a,46,59),(0x149639,46,60),(0x22974,46,62),(0xa8b6b,47,50),(0x10f8fc,49,50),(0x141915,50,52),(0x110aff,50,53),(0x1d54a6,50,54),(60438,50,57),(0x14ded8,51,52),(0x81ba0,51,53),(0x1c0eff,51,54),(12570,51,59),(0x51757,51,60),(0x58b83,51,62),(1224,52,52),(0x95345,52,53),(0x349dc,52,57),(0xa80c7,52,62),(0x863da,53,58),(0x20b1c,54,56),(0xbdf33,54,57),(0x78e25,54,58),(0xda5a0,54,60),(64103,56,58),(0x3de92,57,57),(0x2b4a1,57,59),(0x8e5c0,57,60),(0x1920c9,57,62),(0x1d77c,60,61),(51060,60,62),(0x5e75a,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(541,![22,-19,-40,-1,-15,17,-11,13,-3,-11,20,9,-11]),(27138,![0,4,0,-2,-1,0,-1,-3,4,-1,0,3,-3]),(359,![2,-38,3,21,11,-3,9,25,-40,9,-5,-31,30]),(2,![18,40,-36,-21,-2,-6,22,4,-19,22,-21,16,39]),(0x1e3be,![2,0,-2,-2,-1,1,-1,-1,2,-2,1,4,-3]),(28455,![2,-1,-3,0,1,1,-4,1,2,-2,1,-4,3]),(167,![29,16,3,-28,27,7,-20,-2,-40,6,-39,29,38]),(1350,![19,12,6,21,-15,-14,17,13,-14,-40,13,11,16]),(72033,![0,3,-2,-4,-1,0,4,0,1,-1,-1,-2,1]),(125,![1,-27,21,39,7,0,-40,-2,-12,6,9,19,-6])]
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
theorem conclusion : AffineWireTree.Solves t16923 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16923

namespace W113Vega13.C00.N16926
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16926
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16926.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x394d50d18a9d3aac11504716,0x1001102110000,[.raw 2 0x1f5f5ff 15 0x13e013b0133012b0209012d020304]⟩,⟨2,0x19feea2e259d688efdc8e82c,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x24b08eb1a1f72d8522209df0,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x48912b2595ad468dd74262f0,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13e02012d020c020306]⟩,⟨2,0xa8fadfab7e27e043b1f3c80,0x1102100111000,[.raw 2 0x17df57f 12 0x13602013e0130012d020308]⟩,⟨2,0xa914c6d439fa06721b686c5e,0x120101010001,[.raw 2 0x37dddfd 29 0x12f020f40053b05380a320f30012714230421021a021604100a032319]⟩,⟨2,0xbb129ce00556ea02efb0382,0x110201010001,[.raw 2 0x35fddfd 14 0x12f02013f013e0130022404030a]⟩,⟨2,0x1be93ed3e716041283c1b784,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0xefd41095839eebc9e6bf51cc,0x1001020111000,[.raw 2 0x1f7f57f 32 0x14002193a3239019b2d192c042a02290284241e21321f481b0a1a140f03e519]⟩,⟨2,0x14cf08f7cbe23b2a4f31a920,0x1001010121000,[.raw 2 0x1f7777f 21 0x14002233b052f232d01291a21021d021902104611]⟩,⟨2,0xec65b468be213b6a46c974c,0x2101111000,[.raw 2 0x3fdd57f 10 0x13e0203040130020b04]⟩,⟨2,0x128a842b74d19e690cc690ac,0x1021010101110,[.raw 2 0x1f77757 29 0xf40053b05380a320f30012714230421021a021604100a032319012f02]⟩,⟨2,0x45e2959d9fc303b0fd35a50,0x1001010200111,[.raw 2 0x1f77fd5 14 0x12e020c04013701330132020308]⟩,⟨2,0x27f74fa40a093e858432e29c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x278d5593096fd6cb84e264d6,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013c02]⟩,⟨2,0xde431d68d062c7739507db2,0x1001010120010,[.raw 2 0x1f777f7 16 0x140013f0132022408012f0203020206]⟩,⟨2,0xe72e73dd391819e63042134,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0x30bdeb8d6001a54dee18b06,0x1112010001111,[.raw 2 0x15f7f55 10 0x130020b020306013e02]⟩,⟨2,0x26b2624edda40c53cc85746a,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x2174baff88a0c7ea1b0b8ff2,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13802013f01330132020008]⟩,⟨2,0x629d10eab44869638407b3a,0x1000110121100,[.raw 2 0x1fd775f 10 0x13c0224040132020b04]⟩,⟨2,0xc90f958720924ad075ea244,0x100101111002,[.raw 2 0x37dd57f 12 0x133012f012e020308013002]⟩,⟨2,0x376645b7a7c350dcebd46f94,0x110012000111,[.raw 2 0x35f7fd5 15 0x12d02013e013b0133012b0403020b]⟩,⟨2,0x881c601ac27f142de5db2ca,0x110012001111,[.raw 2 0x35f7f55 15 0x12d020304013e013b0133012b0209]⟩,⟨2,0x249be7f1db4377d6a07676d0,0x1100101211000,[.raw 2 0x17ddd7f 17 0x13302053a0a2e0220021d0416020d0f0d]⟩,⟨2,0x20ef52da5f69a67506e6b62a,0x10120101100,[.raw 2 0x3ddf75f 8 0x138020139020b04]⟩,⟨2,0x97665adc479ce81db639208,0x111001020011,[.raw 2 0x357dff5 10 0x132020b04013c022404]⟩,⟨2,0x1b04f494c626bc5cb41dca0,0x110101211000,[.raw 2 0x35ddd7f 14 0x13701330132020308012e020c04]⟩,⟨2,0x3025ff42899912ab3f514b8a,0x1010200111,[.raw 2 0x3f77fd5 23 0x12e0205360f330532052f0a2b042002160210020f1413]⟩,⟨2,0x2b73dc1c3eb22a70410d356e,0x1001010211000,[.raw 2 0x1f77d7f 23 0x140020f3f0f350f320f2f1e24142302210610020e1413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16926.length) := [(0x27efceb89d6df0668723d54,13,18),(0x1322be553ccaed3ff0c34f24,13,54),(0x538fdfa12e4d7ccd9f0fb454,14,14),(0x4b04f3de08e90aaf3233900,14,39),(0x3387f3737957def045c7c3ee,15,54),(0x3fbbd4b98c4b3fe60d9bd8d0,16,16),(0x2037df0cf28e71570af944d4,16,31),(0x1591587062d75bf5ad9b6dd32,16,53),(0x7c650eeaf9a6dac94eedc18c,17,51),(0xddb2f96b94d711ad9875f90e,17,63),(0x4b2e7c118ff592185f6eb1fc,18,25),(0x17fa4778bb8a8e1c5f4bf99f8,18,35),(0xe9997982baaff19c642ccb8,18,45),(0x7142b2a5f200bda09ef3b28,18,50),(0x8b02281b457d5bb126ad0f2c,18,51),(0xd44672be3d8698c73367665c,19,50),(0x4400965b4184b6c21c61ef4,20,58),(0x1079c4118fc18891146fd504,21,46),(0x7578674cd339f81f44f4b180,22,58),(0x2131c139cfe2b88f8e9e5698,22,61),(0x29c64eb98a5d040c38cc285ec,24,35),(0x1bd9ab60ca24dc66e96688a3a,24,51),(0x322934c4dafa696c9d57f844,25,48),(0x153c45e830bc61e6da52e04c,25,59),(0x2b1541721dbd72cfb90f6ac0,25,61),(0x11326c3b5c7c9d2aa454bbbc,26,26),(0x180a75536e7d4526d5e49112,26,61),(0xbcc60bd585e0c97715bc5ea0,26,63),(0x9ef19ed41f09f21e5df01bea,26,64),(0xd9d276db25d1c5e508712ce,27,63),(0x71493b2805b4299c0beabfc,29,62),(0x7a961c377307caf5b2b4896,30,46),(0x14b825642b1d30a23418a798,31,31),(0x99569153f9a9fbf3756b8162,31,45),(0xa6c24d3cb4be1800bdcb3914,32,54),(0x2bc11aeade102e880b29bf10,32,59),(0x198410d0817f54bbaed5dbb46,33,51),(0x1fcfd684a3cb50ce98f15966,36,38),(0x5f7a7cd52aff6cb6fc935d84,36,39),(0x48bcadda87c8d63810c5a42,38,51),(0xd36b0ea24eebbcfea856de,39,39),(0x12378b97301919e1c0065791,39,43),(0x1fef3c40200be401d3b46df8,39,47),(0x1418c7837ccf849591560fb2,39,58),(0x157cbd38cd27586a70d67b23,39,63),(0xa116ebb9bd02365c8915f2d,40,43),(0x152aea5794897d3dcaf1be12,40,47),(0xa5579c819042500ad8a31c8,40,64),(0x731b0440d49f8d88fb94c09,41,46),(0x216da9c49072c317de7acf10,41,54),(0x5edc1b5eec9bb76fb7d150e,42,43),(0x10ad6f520a823b84c063dd3e,42,46),(0x29158e7fdbbfaf457e7f2b22,42,50),(0x27fa4337991d1794ce03566,42,58),(0x1f1235cec449cd244b395ab7,42,63),(0x1930925996b6fb7d1ad8f221,42,64),(0x3af7ef61ff18e9817873022e,43,43),(0xe29b3e6fe8dbb6caf0d441ea,45,53),(0x163e2dcd17b6486f80dfd0b35,53,58),(0xa0cc4694d414ed2add7bf7ce,58,58),(0xc84de633314d82cad4f313fa,59,59),(0x1beac6ec983ebe884e95e6ff3,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t16926 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16926

namespace W113Vega13.C00.N16927
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16927
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16927.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x18a28b2de1939f2fc,0x1001010110002,[.raw 2 0x1f775ff 8 0x13d020140020304]⟩,⟨2,0xe30acae4ab3583b0,0x120101010001,[.raw 2 0x37dddfd 14 0x12f02013f01380132020c02030a]⟩,⟨2,0x7533c485f325650c,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013c020104]⟩,⟨2,0x9c16d53acb1f75c4,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x9044d611ed286ac8,0x1001102111000,[.raw 2 0x1f5f57f 15 0x13e013b0133012b0403020b012d02]⟩,⟨2,0x5e5c5f9cd1502140,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13e02012d020c020306]⟩,⟨2,0xd16b89a7c32619a4,0x1001010111200,[.raw 2 0x1f7757f 6 0x13c02014002]⟩,⟨2,0x5f7b99341faa49c,0x1001102110000,[.raw 2 0x1f5f5ff 15 0x13e013b0133012b0209012d020304]⟩,⟨2,0xc60fadb31b075828,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x4e8470669529ff0c,0x2101111000,[.raw 2 0x3fdd57f 10 0x13e0203040130020b04]⟩,⟨2,0x1e9993d63ce7e454,0x1101001210011,[.raw 2 0x177ddf5 12 0x13f01330132020008013802]⟩,⟨2,0x85f345266ddf7458,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x74a202a5e994f8c,0x1001010121110,[.raw 2 0x1f77757 8 0x13c020104012f02]⟩,⟨2,0x324be4c06aee432c,0x20110101100,[.raw 2 0x3fd775f 10 0x138020132020c020b06]⟩,⟨2,0x189ffd7daa6edcec,0x1000110121100,[.raw 2 0x1fd775f 10 0x13c0224040132020b04]⟩,⟨2,0x90f2f2297d13329c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x2e15f15a94a5710,0x111001020011,[.raw 2 0x357dff5 10 0x132020b04013c022404]⟩,⟨2,0x4f4427689b0e854c,0x110101000211,[.raw 2 0x35ddff5 6 0x14002013c02]⟩,⟨2,0x42ef130292d12ec,0x110101201110,[.raw 2 0x35ddf57 16 0x140013f01380133013202030c013d02]⟩,⟨2,0x29abe69d8ef90bbc,0x10120101100,[.raw 2 0x3ddf75f 8 0x138020139020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16927.length) := [(0x667a47bac62c8ef0,3,15),(0x62b5de2cd699a123c,3,60),(0x204168cdae5417f08,13,43),(0x1c46e9c2864429188,13,54),(0x36e2463a23718ec,14,63),(0x17971de7d7cdb7c06,15,54),(0x4ee803b4011e5d58,16,43),(0x1819bac617e4a02b8,16,53),(0x399916f52176af2,16,54),(0x2ca2ab6bfd42b768,16,61),(0x161b8a1849815a688,17,51),(0xcf82f58f27245604,18,63),(0xd4bca7184c4f0eb4,19,63),(0x23460b7eb714464d8,20,51),(0x15424497fccce4e38,22,60),(0x216a925a5fa5cece8,24,35),(0x4e84a6894ad5a1d74,24,51),(0x1e479cd45da4a11c,24,63),(0x37b9293052d734d36,25,54),(0x3800d89c16da55390,26,51),(0x4335a70fa121caac,27,63),(0x1a5b4eb2c61496784,28,51),(0x2bc31a24ce4758000,31,63),(0xb801b50c3f889568,32,51),(0xa162444c3347ab68,33,50),(0x4d70276b2265279c0,35,46),(0x791b39f0df0ccd758,35,54),(0xea42a28b1700688a4,35,61),(0xdc24f407d9a4228,39,51),(0xfc3ab5d8be9d646,39,52),(0x3c07eb3645b1e7f2,39,58),(0x682195e4ce4b14244,43,43),(0x48a8435953779f170,43,52),(0x7feabb63ec4739b4e,43,58),(0x2dae1f293be426626,43,61),(0x15f46588d1d54df90,44,44),(0x690fa504b1a5bb3e,44,50),(0x3447133ae9e098ec,45,45),(0x8fd77f19e8fbcc9fe,46,50),(0x6bcc68d718d5cdf80,46,58),(0xef63c896ca95c9a5a,46,60),(0x2e23a759f908e947c,47,47),(0x30510fc936ed89e4e,47,52),(0x404f1695c6b464f8,48,48),(0x5f1ece9ccee656524,48,60),(0x136aa2594b07affa2,48,63),(0x51b1a209d5414c5c,49,52),(0x2715745da19c7200,50,50),(0x9b03829da1aa08254,50,51),(0x3c5a04ddd5329961c,50,52),(0x197fb5e76c82c0344,50,53),(0x3e376a477df27ab3d,50,54),(0x5dfa88e2e07c164a6,50,59),(0x7dbc069b03014c2e,50,62),(0xadd0dd533cfb4c08,51,53),(0x93d76e0c79929ed8,51,62),(0x359df08cf8314ba94,52,53),(0x1c5f23abea0135157,52,54),(0x377e68114485b5d8,52,64),(0x2c9f62f4ef25af98c,53,60),(0x419359f8717c8b339,54,54),(0xa594d387934970950,54,58),(0x919178ea4d4461b9e,54,60),(0x1f7fb677991a9ab3e,54,62),(0x1f8e0015298e26893,54,63),(0x253cdd46370c5e998,56,56),(0x380350dbd66038a4c,57,63),(0x2a2d5ce6625de6578,58,58),(0x45afd15928da9cb08,58,62),(0x3a6933de425e2d126,60,64),(0x28b42c57d818ce4e,62,62),(0x3e79224b3a75be2ba,63,63)]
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
theorem conclusion : AffineWireTree.Solves t16927 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16927

namespace W113Vega13.C00.N16929
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16929
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16929.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x3da426437b6658aeaa,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13b020304012d02]⟩,⟨2,0x58081a5abf571f754,0x2100100111100,[.raw 2 0x37df55f 6 0x14002012b02]⟩,⟨2,0x32702ad6c04ccd4b36,0x1100100121100,[.raw 2 0x17df75f 19 0x140020a3805340f32021f02190218040d140f]⟩,⟨2,0x5e9d6e8dfcada63242,0x1100100111200,[.raw 2 0x17df57f 12 0x14002013e0130012d020308]⟩,⟨2,0x6816f66d095e841d6e,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13e020140012d012b020308]⟩,⟨2,0x3aa6f03c3b0c978cb6,0x1102111000,[.raw 2 0x3f5f57f 12 0x13e0203040140012d012b06]⟩,⟨2,0x507f6b4cad35ce6a80,0x110101010002,[.raw 2 0x35dddff 12 0x12f020140012e012b020308]⟩,⟨2,0x166eebf9a949a85a78,0x110101011002,[.raw 2 0x35ddd7f 12 0x12f0203040140012e012b06]⟩,⟨2,0x5b4acf1b7e32a2c556,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013c020104]⟩,⟨2,0x3c85bda9655760245c,0x1101210000,[.raw 2 0x3f5ddff 14 0x13e020140012d012b022202030a]⟩,⟨2,0x1f052d21c6b47968d2,0x1201110000,[.raw 2 0x3f7d5ff 12 0x13e0201300224020b020308]⟩,⟨2,0x26d063a1ca3c741ae6,0x120100111100,[.raw 2 0x37df55f 12 0x14001380132020b08012b02]⟩,⟨2,0x1997f91e14e66ab5a6,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013c02]⟩,⟨2,0x4a928f29df1337c4d8,0x11011000211,[.raw 2 0x3d75ff5 12 0x13e0130012d020308014002]⟩,⟨2,0x5b2f64ad3790da2f82,0x1001010121110,[.raw 2 0x1f77757 8 0x13c020104012f02]⟩,⟨2,0x997db7f4c5655d920,0x20110101100,[.raw 2 0x3fd775f 12 0x1380201400132012b020b08]⟩,⟨2,0x1422dcf89692edfd3c,0x10110201100,[.raw 2 0x3dd7f5f 16 0x13802014001330132012e012b020b0c]⟩,⟨2,0x1f8d9b4e88bb680c62,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x139020137020304]⟩,⟨2,0xbbeb42801056d55e4,0x1101021010011,[.raw 2 0x177ddf5 10 0x1400134012b06013802]⟩,⟨2,0x54c14a8efabb417096,0x1101001210011,[.raw 2 0x177ddf5 16 0x14001330132012e012b020b0c013802]⟩,⟨2,0x245115fd2bbe423222,0x1121001010011,[.raw 2 0x177ddf5 12 0x1400132012b020b08013802]⟩,⟨2,0x243f4f53aca5b5d396,0x110012000111,[.raw 2 0x35f7fd5 15 0x12d02013e013b0133012b0403020b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16929.length) := [(0x216116d5d5987fe4028,3,24),(0x195a9753446eda0410,14,45),(0x4fe6083b3565c88e1c,14,57),(0x3fe19e637e21cfb5e4,15,54),(0x19fc12388c3bc381f74,16,36),(0x6fdac03bfd02674e04,16,46),(0x971e7c3f47b48b610,16,51),(0x1447969f59c1d242fd4,16,54),(0x11466aa59caf2ff9884,16,63),(0x267032173e20b0a4f4e,18,50),(0x5056a28ebcc6ae3e30,18,51),(0x114a19637fee51785ea,18,52),(0x50ade92086cc2148e0,19,50),(0x27cb8415251fc0f15e,19,51),(0x15bf3dad9147bd8d1c,20,51),(0xddd07bd78b011da860,24,35),(0x26eb820f921a9ecf122,24,51),(0x1e3ab2b6dc68c547a,25,46),(0xfff42eced5fb7a08b4,26,46),(0x4e1d28b4b49af79f76,26,54),(0x2129db55a047e71feb4,26,57),(0x107dcb4bd0b34e16e46,26,64),(0xbeced018dda54c8714,29,36),(0x13b1e322a98d9de6286,29,51),(0x37fe159f413b72fa76,29,52),(0x1234d192c630cc9c22,29,62),(0x13f57962d3ac9628090,30,46),(0xe4029d6bc287dc3c8e,31,45),(0x49285b0094d78a839a,31,51),(0x1afe40e61581e76197c,32,36),(0x7fa125bb2b7051d61c,32,54),(0x45c3f89ec3515fbae4,32,63),(0x1188b3f4ee825b43fda,33,51),(0xc6ccf8451cedec447a,33,52),(0xef1a8c0d99e35ea832,35,43),(0x1377d8cac132959ed06,35,48),(0x4c960e2d3a22a295656,35,53),(0xad50ce9b8e2dc2b8bdc,35,54),(0xee08496c9df56ceae,35,61),(0x2bb4ddf53a6c80cfd0c,35,63),(0x1089c67554ce5f828f,38,46),(0x5aecd139e5e78b00,39,39),(0x6fad3e28a98bcab17,39,45),(0x70705ef4910bdefef,39,46),(0x28d9752c12917fda5e,39,57),(0x34ccf65154c0bcd23,39,62),(0x1c9ae7d521ea382bb2,40,63),(0x1ef1d54dff28b442e9,42,50),(0x256499e651abf766919,43,50),(0xce209e6fa3932c3cf9,46,50),(0x19e07266780a1deaa5c,46,58),(0xc23e32e44fe5f38aed,46,60),(0x8cad1deae135c31bf4,47,52),(0xc9c13e6b2970591dc9,50,53),(0x907867585c3aeed86,51,63),(0x15f2a43df60e13dd5cf,52,52),(0x3d13a7befdc399775e9,52,54),(0x12e9b71c34236dbc86a,54,56),(0x34ab19ee49678e5bec9,54,58),(0x25997c40327bca32421,54,63),(0x16223d5291464759c59,54,64),(0x26d9aa6940ff179f80b,56,58),(0xc7a98ba6536e15d627,56,63),(0xc38bf458b24e252f95,57,64),(0x274c5f337419d4fb5f,58,58),(0x6ee689d963c80b3f76,58,63),(0x204c2015a6e5b45b454,61,61),(0x2aae5cdfcfc7e2008b3,62,62),(0x178f2445c996d19fb6d,63,63),(0x1c71a33480f24767cc6,64,64)]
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
theorem conclusion : AffineWireTree.Solves t16929 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16929

namespace W113Vega13.C00.N16930
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16930
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16930.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x3608e156e004d0,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013c020104]⟩,⟨2,0x61e62cdd3b157c,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x348a72f998f574,0x1001010121100,[.raw 2 0x1f7775f 8 0x13c02012f020104]⟩,⟨2,0x482f601e79c4c,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x5f7243354bcb8,0x1001010121110,[.raw 2 0x1f77757 8 0x13c020104012f02]⟩,⟨2,0x12cbba78117c6c,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x4e8f6c3bda25dc,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13e02012d020c020306]⟩,⟨2,0x3e08e552170e0c,0x1001102111000,[.raw 2 0x1f5f57f 15 0x13e013b0133012b0403020b012d02]⟩,⟨2,0x38360acb8c8684,0x11012000011,[.raw 2 0x3d77ff5 8 0x140020133020204]⟩,⟨2,0xba8780d4aaea8,0x12011000011,[.raw 2 0x3df5ff5 8 0x140020136020204]⟩,⟨2,0x1c8103a152d6d4,0x11021000011,[.raw 2 0x3d7dff5 10 0x14002013c0224020b06]⟩,⟨2,0x60890b783ad04,0x1101001210011,[.raw 2 0x177ddf5 14 0x1330132012e020c020b0a013802]⟩,⟨2,0xb252df4e6e2e8,0x1100120111100,[.raw 2 0x17df55f 10 0x13c0224020b06014002]⟩,⟨2,0xc7fc74cb25e0c,0x20110101100,[.raw 2 0x3fd775f 10 0x138020132020c020b06]⟩,⟨2,0x443edffb640ad0,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13c0224040140020b04]⟩,⟨2,0xc1164f8d2eab0,0x121001010011,[.raw 2 0x377ddf5 10 0x132020b040138020c04]⟩,⟨2,0x6e517d928dba0,0x1101021010011,[.raw 2 0x177ddf5 8 0x139020b04013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16930.length) := [(0x3e7e5bd4777f8,1,14),(0x3a844181a91470,1,53),(0x9cf2547dd55de8,1,59),(0xf49092ce21e80,3,26),(0x11d7ead8d94e4cc,3,52),(0x427d6e44de49524,3,60),(0x9f41998771021c,3,61),(0x76cb7ae0223150,12,16),(0x1795400f10f24c,14,45),(0x95edbab328a680,15,51),(0x15587ddcd9e14f0,16,46),(0x42c809df39cbfc,16,51),(0x98ea135aaad534,20,51),(0x118aed9fce5ac4c,24,51),(0xb41e2b91ba87e2,25,51),(0x2a8e81648b3f00,26,26),(0x44216b369c102e,26,51),(0x3f035fadee814,26,60),(0x59d30896ded778,29,50),(0x942d49ac17c2be,29,51),(0xcf7068d6c72c0,32,36),(0x1caeebc9525d48,32,46),(0xe2d37623baeadc,32,51),(0x1f953892c369d50,33,36),(0x8335f41937fc50,33,48),(0x141baa947ce4a9e,33,51),(0xa49916d313b3c0,34,34),(0x1bc161cf0cf32ea,34,54),(0x130604437bad788,34,63),(0x5e3b5ecdde9695c,35,43),(0x2a8ed693d94298,35,46),(0x19723ef39fabf60,35,48),(0x36874b34377a3b8,35,53),(0x84df32a1ba40bc6,35,54),(0x14137a02550af0c,35,63),(0x562305086f3a41c,36,50),(0x109a6b7737a1f6c,36,52),(0x76c3858c719f84a,36,54),(0x77b98063be7f0e8,36,56),(0xe9887ebfb9c930,36,60),(0x329c70a6b6188c,36,62),(0x3081299333a0e0,36,63),(0xd65bf77fbaa,39,44),(0x74c70bf5fc048,39,50),(0x2e3240ff9e95bac,44,46),(0x388f7ae234e066,44,53),(0x58804729f0861c,44,54),(0xa5fc294963753f,45,45),(0x3632892e6cbae0a,46,50),(0x15565e088b3fcc0,46,52),(0xf610102bfd1ef6,46,58),(0x38328bd98ac8c08,46,60),(0xc32fc069d4bd1e,47,50),(0x1f36139f784634,47,64),(0x19df7fab5766d34,48,60),(0x186353da6ce3e52,50,51),(0xa5abec0aa0021a,50,53),(0xd728c715639fd4,50,54),(0x26706a4463bd94,50,62),(0x2cc8cac2af0c44,50,64),(0x12e1139ddf4d902,51,54),(0x1cb3aac03b0af2a,51,59),(0x361f2a46c9dd51,52,52),(0x24b5c10b61042d8,52,54),(0x19a2bd0786d7e9a,54,58),(0x2a827ef4ce4c92,54,60),(0x1c287a86e14868,54,61),(0xa4b9ae418a585b,57,57),(0x13cf752135df1d4,58,58),(0x10a5e5023bce008,58,64),(0x8b1a9b7ec25e47,59,59),(0x56d36156e32128,60,60),(0x67d3654277c134,61,61),(0x1d8fec20f96af,62,62),(0xb84d32c4995be5,64,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t16930 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16930

namespace W113Vega13.C00.N16931
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16931
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16931.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x2a298e605be94cf0,0x110101001120,[.raw 2 0x35ddf5f 8 0x13d020139022204]⟩,⟨2,0xa5050fd5317247e4,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013c020104]⟩,⟨2,0x3fcb6ac8b38c2246,0x120101010001,[.raw 2 0x37dddfd 29 0x12f020f3d143c05380a360a320530052e0f2b14230216021406102319]⟩,⟨2,0x207d209fccdc5466,0x110102001110,[.raw 2 0x35dff57 14 0x13d02013c0133012f012e012b0a]⟩,⟨2,0x2224af80cb4ed3c8,0x110102010001,[.raw 2 0x35dfdfd 14 0x12f02013d013c0133012e012b0a]⟩,⟨2,0xa5b8fd3d8c9cf284,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201330130012e020308]⟩,⟨2,0x974ffbec1cb5f59a,0x110201001110,[.raw 2 0x35fdf57 12 0x13d02013a01390136020008]⟩,⟨2,0x5ca5afe602755ed4,0x1001012110001,[.raw 2 0x1f775fd 14 0x13c0133012f012e012b0a013d02]⟩,⟨2,0x6c1f77967e3235c8,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xbe93243aab5ab66a,0x1001010110021,[.raw 2 0x1f775fd 8 0x139022204013d02]⟩,⟨2,0x2670106b7b749aa4,0x102100111100,[.raw 2 0x37df55f 14 0x13d013c0136012f012e0a012b02]⟩,⟨2,0x26d5d0df4caf1be0,0x1001010110201,[.raw 2 0x1f775fd 14 0x13c01330130012f012e0a013d02]⟩,⟨2,0x31ba4bccf54ec4d4,0x1001010111200,[.raw 2 0x1f7757f 14 0x13c02013d01330130012f012e0a]⟩,⟨2,0x3e5feee6ab839f24,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13b020304012d02]⟩,⟨2,0x113dd0ce8d65348e,0x1001120111000,[.raw 2 0x1f5f57f 10 0x1390138013606012d02]⟩,⟨2,0x1f134317cb9953ec,0x1001210101110,[.raw 2 0x1f77757 25 0xf3d05390a3605330f2e0a2b0a240618021602101415012f02]⟩,⟨2,0x1095e7406e13b3bc8,0x110101000211,[.raw 2 0x35ddff5 14 0x13d01330130012f012e0a013c02]⟩,⟨2,0x15b2a37691d65c22,0x1101001210011,[.raw 2 0x177ddf5 16 0x136023301320130012e012d0c013802]⟩,⟨2,0xa7bd883b0236b514,0x102101110000,[.raw 2 0x37dd5ff 8 0x131020130020304]⟩,⟨2,0xbc33e60c62b439a2,0x20110101100,[.raw 2 0x3fd775f 14 0x138020136013301320130012d0a]⟩,⟨2,0x753840dcfb7f4ee4,0x120100111100,[.raw 2 0x37df55f 12 0x13d013c012f022208012b02]⟩,⟨2,0x43db5cb460728b92,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b02013d013c012f022208]⟩,⟨2,0xa054c230ab8d51d4,0x1012011000011,[.raw 2 0x1df5ff5 14 0x12b02013d013c0136012f012e0a]⟩,⟨2,0x2757c4fcd89bccc4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x3a0cac4395fe08b0,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13602012d02]⟩,⟨2,0x53041db13e962a4,0x111001020011,[.raw 2 0x357dff5 12 0x1360132012d06013c022404]⟩,⟨2,0x2cad3498792d0462,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d02013b020304]⟩,⟨2,0x46f9243b315546a6,0x10120101100,[.raw 2 0x3ddf75f 10 0x1380201390136012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16931.length) := [(0x277bbde5d5e34b474,3,15),(0x1711d547fc43465c,3,22),(0x3d93fefcccca0bb8,13,46),(0x1be29d8a3c2976a8,14,14),(0xc7107a1092fe235c,14,48),(0x1ffde6aaf2664bfa2,14,52),(0x1647d49acbd08a1a6,15,46),(0x70a552f9e6604eee,15,54),(0x203e42cfaf845d30,16,51),(0x16b7914eab41c098c,22,47),(0x318b158c7ef8e1da4,23,35),(0x2d09163a05c7f818,23,47),(0x30c0a726c206684e8,24,54),(0x2b598a22383ffe544,25,54),(0x733cbf2ab1cc518ac,26,35),(0x306fedbb1b80de988,26,54),(0x18088b0050c37f1ec,26,60),(0x367d71406c59d5de2,29,51),(0x145f8ab635444d034,31,35),(0x264368ab2fc904dbe,31,45),(0x2acbb9c22de12b9e,31,47),(0x2b56c43beb31b563c,31,54),(0x2b4da3e6998edf248,32,36),(0x11ea4fc394676658e,32,46),(0x36aeb8561a13e4cd4,33,47),(0x26b9908d8e4d1070,33,54),(0x7eb64e5645e2f7b8c,34,60),(0x117c7c9fe82ce56b7c,35,36),(0x2074422c7c71ab4aa,35,46),(0xbff80c2a281988d94,36,44),(0xde34bd9c0524e9dea,36,60),(0x9d228dc70f0dbd52,38,54),(0x59d2a877b04fe8c0,40,47),(0x5e377cc71df111452,43,43),(0x795c3a62317468b38,43,58),(0x2f0ae40eb9bf9edf4,44,46),(0x7d16b1cf6bca70e63,44,54),(0xced26b7bf6529598,44,59),(0x22335d44b9c6547dc,44,61),(0x41f54e15bf895aa80,46,50),(0x38d61693f2c0c3def,46,52),(0x1620b5d3710cdf61e,46,58),(0x6199998784aedec07,46,60),(0x1820a92eb950191df,46,61),(0x558000d81a258aa0,47,50),(0x22789648eda6311b5,47,57),(0x8eca7974ccc318d8,48,60),(0x127a0da0a8e5e202c,49,49),(0x597a18dd66651e989,49,50),(0xc13bd42a618fbe8b,49,51),(0x5a14ad4401ba6368e,49,58),(0x93f3427e40365e83,50,53),(0x20192a166bcdcbed2,50,57),(0x378864a94561e8d2c,51,52),(0xbcf0f3d00589e52d,51,54),(0x55c574ab4e47eb85e,51,58),(0xe80d6cfdedfa10ec,52,53),(0x157bb0884f6a10e54,52,59),(0x20cd93ff2e83c61b9,53,58),(0x381935f764332e714,53,61),(0xec249d2f4ae3acce,54,57),(0x3718bbafe791a528d,56,56),(0x4af53e0739102e9ea,58,58),(0x518b37acd135d3393,61,61)]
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
theorem conclusion : AffineWireTree.Solves t16931 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16931

namespace W113Vega13.C00.N16932
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16932
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16932.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x35c0b,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x45e52,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,40353,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1b779,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013c02]⟩,⟨2,31770,0x1001100110200,[.raw 2 0x1f5f5ff 8 0x13b02012d020304]⟩,⟨2,30174,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13b020304012d02]⟩,⟨2,30672,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x1390201380136012d06]⟩,⟨2,78640,0x1101021010011,[.raw 2 0x177ddf5 8 0x134020c04013802]⟩,⟨2,0x1db95,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d02013b020304]⟩,⟨2,7761,0x110021000111,[.raw 2 0x35fdfd5 10 0x12d0201390138013606]⟩,⟨2,28258,0x20110101100,[.raw 2 0x3fd775f 12 0x1380201360132012d020c08]⟩,⟨2,11656,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16932.length) := [(13372,0,0),(27600,0,1),(27409,0,2),(27292,0,3),(27221,0,4),(27221,0,5),(27587,0,6),(27068,0,7),(27434,0,8),(27650,0,9),(27170,0,10),(27095,0,11),(27035,0,12),(13624,1,1),(27243,1,2),(27296,1,3),(27383,1,4),(27236,1,5),(27179,1,6),(27448,1,7),(27195,1,8),(27208,1,9),(27340,1,10),(27499,1,11),(27579,1,12),(0xf0d09,1,54),(13817,2,2),(27331,2,3),(27554,2,4),(27247,2,5),(27348,2,6),(27115,2,7),(27262,2,8),(27347,2,9),(27129,2,10),(27508,2,11),(26986,2,12),(0xd4f44,3,3),(27361,3,4),(27310,3,5),(27344,3,6),(27282,3,7),(27328,3,8),(27312,3,9),(27305,3,10),(27282,3,11),(27255,3,12),(0x8ccc6,3,15),(0x78557,3,26),(0x12a2e9,3,35),(0xf9529,3,36),(0x1693ed,3,45),(0x19cf3d,3,47),(0xb863a,3,50),(0x9022e,3,56),(0xf73fb,3,57),(13706,4,4),(27229,4,5),(27398,4,6),(27127,4,7),(27283,4,8),(27440,4,9),(27161,4,10),(27434,4,11),(27064,4,12),(13726,5,5),(27270,5,6),(27330,5,7),(27445,5,8),(27229,5,9),(27394,5,10),(27102,5,11),(27203,5,12),(13592,6,6),(27379,6,7),(27185,6,8),(27221,6,9),(27299,6,10),(27525,6,11),(27472,6,12),(13735,7,7),(27327,7,8),(27414,7,9),(27412,7,10),(27101,7,11),(27553,7,12),(13683,8,8),(27110,8,9),(27385,8,10),(27234,8,11),(27262,8,12),(13636,9,9),(27272,9,10),(27607,9,11),(27511,9,12),(13704,10,10),(27100,10,11),(27427,10,12),(13704,11,11),(27168,11,12),(40689,11,26),(13912,12,12),(0x4b50f,13,57),(34886,14,26),(0x5d7b4,14,35),(0x3f77d,14,36),(0x73ba2,15,46),(39598,16,18),(402,16,40),(0x2409b,16,43),(94781,16,46),(64582,16,53),(0x522b3,18,35),(0x32540,18,52),(52978,23,52),(0x3c128,24,35),(0x5f67d,24,58),(79583,24,60),(37845,25,52),(0x4e361,26,45),(0x607a7,31,35),(0x78f1d,31,60),(0x621d7,32,60),(39493,33,47),(0x8a59d,33,51),(52639,33,54),(0x5069a,33,60),(19470,34,54),(0x2bb60,35,45),(0xececd,35,46),(0x28bd1,35,51),(0xbb819,35,53),(0x6ac8f,36,52),(0x1df627,36,54),(15351,38,60),(0x7e964,43,52),(0x45a5c,44,47),(0x77e91,44,51),(0x8604f,44,54),(0x54a9a,44,60),(18395,45,45),(0xa5a3e,45,46),(0x54ebc,45,47),(0x14f8fa,45,60),(0x1ee899,46,50),(0xd0a40,46,51),(0x77c74,47,60),(0x6800e,48,52),(0x82f52,48,57),(0x259ceb,50,51),(0x634d7,50,52),(0x34f2d,50,53),(0x2a6cd,50,54),(0x5b979,50,56),(0x134088,50,60),(0xab815,51,54),(0x629ba,52,53),(0xa9455,52,54),(0x3fe86,52,57),(0x58e9b,52,59),(27421,52,60),(0x7da07,54,54),(0x3d93a,56,56),(0x3271b,57,60),(0x1603a6,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(180,![40,-17,-14,0,3,2,-19,21,-11,-21,11,16,31]),(2859,![9,0,-29,-3,-14,2,-8,25,-3,-9,17,-5,40]),(387,![14,17,8,-4,18,-33,16,1,-28,24,-16,40,28]),(0x18e00,![0,3,3,3,-4,3,0,1,-3,-3,0,3,0])]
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
theorem conclusion : AffineWireTree.Solves t16932 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16932

namespace W113Vega13.C00.N16936
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16936
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16936.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x279f0,0x211011000011,[.raw 2 0x3d75ff5 10 0x1390134012b06013a02]⟩,⟨2,2643,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0x1bd65,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13a0201390134012b06]⟩,⟨2,97498,0x100102111100,[.raw 2 0x37df55f 10 0x13c0138012c06012b02]⟩,⟨2,0x42e80,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013c0138012e020c08]⟩,⟨2,83445,0x1101021010011,[.raw 2 0x177ddf5 8 0x134020c04013802]⟩,⟨2,58817,0x1101201010011,[.raw 2 0x177ddf5 12 0x13c01310130022408013802]⟩,⟨2,42357,0x1101001210011,[.raw 2 0x177ddf5 25 0x193c0f3a0a32052e052c5a2302191a13060e060d6415013802]⟩,⟨2,16700,0x20110101100,[.raw 2 0x3fd775f 21 0x13802053c053a0a390f320213020e060d140c1911]⟩,⟨2,0x2016c,0x210011000111,[.raw 2 0x3df5fd5 6 0x12d02013602]⟩,⟨2,16746,0x1012010001111,[.raw 2 0x1df7f55 10 0x13c0138013006013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16936.length) := [(5623,0,0),(10897,0,1),(11003,0,2),(11159,0,3),(11106,0,4),(11199,0,5),(10944,0,6),(11145,0,7),(10887,0,8),(10869,0,9),(11133,0,10),(11024,0,11),(11135,0,12),(5570,1,1),(11120,1,2),(11020,1,3),(11035,1,4),(10964,1,5),(11107,1,6),(11026,1,7),(11205,1,8),(11167,1,9),(11026,1,10),(11039,1,11),(10978,1,12),(5546,2,2),(11020,2,3),(11039,2,4),(11036,2,5),(11117,2,6),(11008,2,7),(11161,2,8),(11127,2,9),(11018,2,10),(11083,2,11),(11024,2,12),(5541,3,3),(11101,3,4),(11124,3,5),(11039,3,6),(11072,3,7),(11030,3,8),(11002,3,9),(11060,3,10),(11079,3,11),(11082,3,12),(0xa52dd,3,51),(88077,3,53),(0x208ec5,3,57),(5539,4,4),(11093,4,5),(11024,4,6),(11083,4,7),(10992,4,8),(10998,4,9),(11103,4,10),(11052,4,11),(11071,4,12),(5591,5,5),(10989,5,6),(11110,5,7),(10966,5,8),(10934,5,9),(11094,5,10),(11041,5,11),(11100,5,12),(5554,6,6),(11017,6,7),(11132,6,8),(11140,6,9),(11041,6,10),(11054,6,11),(11057,6,12),(0xa73eb,6,57),(5550,7,7),(10995,7,8),(11031,7,9),(11080,7,10),(11051,7,11),(11090,7,12),(5603,8,8),(11232,8,9),(10995,8,10),(11074,8,11),(11011,8,12),(5605,9,9),(11013,9,10),(11082,9,11),(10963,9,12),(5536,10,10),(11067,10,11),(11100,10,12),(5532,11,11),(11073,11,12),(5530,12,12),(0xfd00b,12,46),(0x3d0f1,12,51),(0x15e2d5,13,36),(0x5f703,14,50),(0x1bfce,15,46),(0xb12b9,15,60),(27574,16,60),(0x1e8b5,17,46),(0x58cf5,18,60),(76892,19,36),(30888,20,46),(0x1b02f,21,60),(25565,22,60),(26686,23,43),(0x3e346,24,43),(0x19c6f,24,46),(0xb5d41,24,51),(0x33449,24,57),(0x41aee,25,57),(0x819f8,26,46),(0x7db55,28,36),(0x2efde,30,36),(0x73472,30,43),(0x3419e,30,57),(81122,31,43),(15734,31,49),(0x1f1c9,31,52),(0x5a2b9,31,57),(40515,32,36),(0x4aee9,32,46),(0x840fe,33,36),(81646,33,60),(0xe81c7,35,46),(0x1e8ae0,35,60),(0xd05b8,36,37),(0x1d23dc,36,44),(0x15e52d,36,47),(8645,36,49),(0x870c2,36,50),(0x6ed69,36,51),(31818,39,47),(2588,39,53),(0x3fc51,43,44),(0x1317ea,43,50),(0x537c5,43,52),(0x1d9224,44,57),(0x6fc70,45,54),(0x36cd3,45,57),(0x66d77,45,60),(0x1704c0,46,51),(0x3b419,46,58),(0xf9193,46,59),(0x29018,47,50),(0x95a25,47,54),(57122,49,53),(0x2c737a,50,51),(0x148df5,50,52),(0x197b00,50,53),(0x16b1c1,50,54),(49379,50,57),(0xe9c2a,51,51),(0x1d41c,51,53),(0x24246f,51,58),(0x99e48,51,59),(0x29a72,51,60),(0x1e293b,52,52),(0x100e0b,52,53),(30979,52,57),(0x8f1ef,53,54),(0xcc124,56,56),(0x61d64,56,57),(0x7bbb0,57,59),(0x18c9d7,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(29388,![4,-3,-2,1,1,3,-2,1,-3,-3,1,0,2]),(1703,![20,-14,-8,7,6,13,-9,6,-17,-17,6,-1,8]),(31624,![1,0,-2,2,1,-3,-2,4,1,1,1,2,-3])]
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
theorem conclusion : AffineWireTree.Solves t16936 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16936

namespace W113Vega13.C00.N16940
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16940
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16940.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x13390ffd67ffdff4,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13a0201390134012b06]⟩,⟨2,0x18ef37827796548e,0x110101020001,[.raw 2 0x35ddffd 27 0x12f02143f0a3e053a0f360f3205300a230a1a06190a1804102817]⟩,⟨2,0x1113d831c1720f5e,0x120101010001,[.raw 2 0x37dddfd 27 0x12f020f3f053b0a360a320a30052b282306180416081402102d17]⟩,⟨2,0x3fa4eee2a117bac,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x268d6ec28b5af68,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0x291f16b66b1299e,0x1100100111200,[.raw 2 0x17df57f 25 0x13a02053f053c05350f32052e052d052b021f0418040e1915]⟩,⟨2,0x5aa17af81cc22d4,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x602f65da8bc2f36,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0xfb818226bf597b2,0x20110101100,[.raw 2 0x3fd775f 12 0x1380201360132012d020c08]⟩,⟨2,0x290c002e9ad0ca2,0x1110110001120,[.raw 2 0x15d7f5f 16 0x13f0136013002240801330132012e06]⟩,⟨2,0xee2c91813a67b0a,0x101101210000,[.raw 2 0x375ddff 12 0x13102013002240223020308]⟩,⟨2,0x1b2144e11d129876,0x210011000111,[.raw 2 0x3df5fd5 6 0x12d02013602]⟩,⟨2,0x57c027a964a3208,0x210011001110,[.raw 2 0x3df5f57 12 0x13f020136012f012e020c08]⟩,⟨2,0x459874df31802bc,0x1001210100110,[.raw 2 0x1f777d7 25 0xf3e0a360f2e0a2b0a240219061802100a0c1413012f020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16940.length) := [(0x1f30c33eaca7d70,3,14),(0x3bd392d8b2829a24,3,15),(0xcb5e185fd723ec8,3,16),(0x33d674598fe873a,3,40),(0x58b2196e5b5146c,3,42),(0xbd2e99534f6b0b2,14,57),(0x97a1c74c9b0d9ce,16,46),(0x1a7cd1c253347082,17,54),(0x76f187e55221c,17,62),(0x722af5a79c5b1fe,18,50),(0x1f47440afa426288,18,63),(0x4e739cee8c742a78,24,36),(0x450e7a9d2cfdd404,24,43),(0x63a7c1ed03b8c1f4,24,46),(0x348709c95e624d18,24,51),(0xa654fbd30e48a2,24,52),(0x4bda2d06fc3bb5e0,24,54),(0x268b0989f28e18a4,24,62),(0x5c814eb8b29a2882,24,63),(0x1fbbe54b30c3d66a,25,51),(0x1959604ac4d7fc30,25,62),(0x5f950af025e8de64,26,36),(0x407dd503cc1ebc08,26,46),(0x14fdda3c9730e2ea,26,51),(0x9289c697febd3e8,29,54),(0x1282e0afd3f8471c,29,63),(0x1f126da353fd5418,30,36),(0x4a09dfb82f830eb2,31,50),(0x23a8c1daa465124e,31,57),(0x6220577621932f12,31,63),(0x9d32767aee8359b4,32,36),(0x38e5435f43facc5c,32,54),(0x2ee100f37ad727f0,33,36),(0x565cba3ffec4cfa6,33,54),(0x8e5eb8c78298d40c,35,53),(0x5d8cc3231983fa,36,40),(0xa0afceefca5c354,36,41),(0x4743d0173fe6bc5,39,62),(0x221c2a7aa4d2641,40,57),(0x95997ef9da74ad,42,57),(0xe5868fd99000c1f,43,48),(0x862ad60ac346c454,43,50),(0xc7d842be498ba61,43,53),(0x308b9b1b9ab43905,43,57),(0x2ab07ccfaa987895,44,54),(0x1b4d0594137cb77,46,56),(0x6c99672e295a608,46,57),(0x167620f407ff6e8e,46,58),(0x54e565eba30f1e0d,46,60),(0x99b4b4fd99842868,46,63),(0x35e4b2f0eb040c82,47,47),(0x43863df5e1056304,47,50),(0x431a4ab54a9b435b,47,52),(0x18181a027cef0c72,47,56),(0x587d9a4134f87e7a,47,60),(0x77d32830c3c6d196,47,63),(0x11c9134c99c948b,48,48),(0x2743d504eb489bd7,48,63),(0x469c8721c794e00a,49,62),(0x3aac259ff00f095f,50,51),(0x6dfa6af61485c5bd,50,52),(0xa196fdc9430a655c,50,53),(0x5f938fe2b7a8fd5a,50,54),(0x37b1e68b6ada25c1,50,60),(0x10ac2a102f76194,50,62),(0x34ff6ebfa31fc3d0,51,53),(0x12c798d6ebb41402,51,58),(0x580d5f02863d8d51,52,52),(0x65feac3ed0d4b96,52,60),(0x7945c33853fa256d,53,54),(0x2071ceffa59876ef,53,57),(0x3c77870055a663a1,53,60),(0xc1a7e63e4a05077,54,61),(0xbfc51a65117f105,54,62),(0xd12a1cd24bd891f,56,56),(0x32ca5470cc4c214f,56,60),(0x13b5e3be5de4ff3e,58,58),(0x5725c585553c5759,62,62)]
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
theorem conclusion : AffineWireTree.Solves t16940 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16940

namespace W113Vega13.C00.N16941
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16941
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16941.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xcabffc4ff646d0d04a4df8,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13a0201390134012b06]⟩,⟨2,0x3270f56e3935d2c7a0af5e8,0x110201000110,[.raw 2 0x35fdfd7 31 0x13e02283f0f380f3619340a300a2e0f2b02284624021f0c1a0a185a035a1b]⟩,⟨2,0x4814195073288b48b66de4,0x110201001110,[.raw 2 0x35fdf57 31 0x13e020304373f0f3c053a233419300a2e02283c24021a06190c1804105f19]⟩,⟨2,0x16d9b9136f81d55ffe074da,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x11ccfc323b5d6c9ccd2d006,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x11a338847c28e156807d808,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0x97db04b4d9e3ae9b60bcd2,0x120100110100,[.raw 2 0x37df5df 10 0x13d022204012b020304]⟩,⟨2,0xbbaef6a978c6d96cb8d9a,0x1100100111200,[.raw 2 0x17df57f 12 0x13a02013d012e012b020308]⟩,⟨2,0x2213f110815529ae6cd062,0x110201011001,[.raw 2 0x35fdd7d 25 0x12f0203040f3e0a360f2e0a2b0a240219061802100a0c1413]⟩,⟨2,0x190076f92172c9e433df62,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x569ac8f860581c4f0e95a8,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x86452a529f2e8a20223d84,0x20110101100,[.raw 2 0x3fd775f 12 0x1380201360132012d020c08]⟩,⟨2,0x133e33241599ccab7a34630,0x11211000011,[.raw 2 0x3d75ff5 16 0x13f013e01380134012b02030c013a02]⟩,⟨2,0x2d37e77f26fd9f4d7d87e4,0x110101010200,[.raw 2 0x35dddff 10 0x13d02012e020c020306]⟩,⟨2,0x13f1e3fde6ee731f92aa5d4,0x10110200100,[.raw 2 0x3dd7fdf 25 0x13c02013b0136013401330132012e0223020c020302000215]⟩,⟨2,0x876e7f322faa5ef8e005d2,0x110011000112,[.raw 2 0x35f5fd7 8 0x12d02013f020304]⟩,⟨2,0x1555d3a0d6e60dc77fc55e,0x1001210110001,[.raw 2 0x1f775fd 31 0x373f0f3c053a233419300a2e02283c24021a06190c1804105f19013e020304]⟩,⟨2,0x7c73853cab4e06f563b192,0x1121001010011,[.raw 2 0x177ddf5 12 0x1360132012d020c08013802]⟩,⟨2,0xc4b8391052f7b1032dec1a,0x102101110000,[.raw 2 0x37dd5ff 8 0x131020130020304]⟩,⟨2,0x335ec09d04a8712b7760e4,0x10120101100,[.raw 2 0x3ddf75f 8 0x138020134020c04]⟩,⟨2,0x50561eaef6597c5375604a,0x1101201010011,[.raw 2 0x177ddf5 10 0x13f013b013406013802]⟩,⟨2,0x3b9e2f5d3c914ab3e4c0da,0x1001210100110,[.raw 2 0x1f777d7 25 0xf3e0a360f2e0a2b0a240219061802100a0c1413012f020304]⟩,⟨2,0x54288b0bc060aa480986b0,0x1001100111002,[.raw 2 0x1f5f57f 8 0x13f020304012d02]⟩,⟨2,0x7b2822fc26df758fc2c2d2,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13602012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16941.length) := [(0x54029fbfd837c144de0ab6,3,38),(0xc9835ef34f2f27646fbf62,3,39),(0x1c84b6515420cb6aa0319a8,3,40),(0x8335d45358b424bd0585e0,14,16),(0x236c5926114703a821b08ae,14,48),(0xc4e30301f54eecb34446b6,14,58),(0x9f305db2bfd8e5c870c688,16,45),(0x1641bc76b5112fe908a64e2,16,62),(0x20d31fd7a3d7fa4a63fb2d4,17,36),(0x17e697695b67d78fb3c2b96,17,54),(0x4937178674ba8a1b82033c,18,47),(0x1aabec885deb7465099e7a2,19,50),(0x133c6dcc01af9226b4e9500,20,35),(0x5a34706d670f4793a5fb28,21,46),(0x404b2596254af73e6bd626,21,57),(0x2842220cfdf359fb9dd1754,23,47),(0x126805bfe22ab1dfd3d1144,24,35),(0x52d758c43cfe4988536956,24,40),(0x4da61355f57a7967e8245c2,24,43),(0x1926a50f669197cd3ca0d10,24,51),(0x35fa78eddd405fda1fca522,24,52),(0x2f281faf6874820246348f0,24,54),(0x6c9b84a9c25a5db216128ee,24,57),(0xf18d7bdb543f0cb56771c4,25,25),(0x511d231de6c1260c0e4ff0,25,46),(0x16a9d095e730cecf2d4e4c6,25,63),(0x52ed938d75f96ba197e82e,26,46),(0x21c9e233c9062ddc231187a,26,57),(0x1115d4cd868d4fc0efd86a8,26,58),(0x14341a9f50a7d3f6afc6d76,27,52),(0x1d4ef2e0ae5dfd3905ac954,29,47),(0x1b4188ea44d8817f851e1fe,29,51),(0x42f42681c69f46ed8426af4,29,62),(0x2e3e071f0c6f608acc93f10,30,62),(0x27a1d24816a5b64a8b55420,31,50),(0x2445fb1cea40a7171a06812,31,52),(0x766ad1877815325bc61a0ec,31,57),(0x186c1707b90715f67837cf20,32,36),(0x2acba28fc31e02fff65674a,32,46),(0x2f1dc2e6fe9c176a538a29e,32,54),(0x3ebc4c3e34f2dd79434f71c,33,52),(0xb64b1b1d50a1b13908383a,33,57),(0x386717d2f36bc04fded0a2,33,62),(0xb88d8a9ccfd5d2d2919dac2,34,53),(0x731ddeb14c86bf9f8087e,36,38),(0x25f41b4b2e42c13db8b7fa,38,43),(0xaf90143a2f149e25ec6928,38,46),(0x1687eb60aaeab02a42bc97,38,54),(0x17eb76c8c715b2e1870dee,38,57),(0xc25d70c6dfe7acc018a574,39,50),(0x755af2d74744513fd004c9,39,51),(0x15ba1e3836419eb6abf0fb,40,43),(0xdce133075fedae6ea28fc9,40,47),(0x93ff09bdd5c81762aed8b,40,56),(0xee184af15d57951fe6ef707,44,54),(0x2beba5405e564572380a3f6,45,48),(0x39096d085f64a16e82ff925,46,46),(0x3383852fb0f98ce6d71651,47,47),(0x190fa83a6f29b4b121ca0d7,47,53),(0xef9465d82b251a5c02c5c2,47,63),(0x535dc94802155246ae0fdb3,50,53),(0x7e3bbabec52aa32cfd2c51f,52,52),(0x28a64f0ade39fa9ea15fc32,53,63),(0x58de493a63fc6ad1e60e095,54,61),(0x9111b7fc3ebfad86c550c68,58,58),(0x4dc6711837f3eef53696e9,59,59),(0x78ff6813bc7c4450188ba13,60,60),(0x3b78cfcd53f11455c482310,62,62)]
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
theorem conclusion : AffineWireTree.Solves t16941 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16941

namespace W113Vega13.C00.N16942
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16942
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16942.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x437272db76b0664c4,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13a0201390134012b06]⟩,⟨2,0x34c803a1ad3213052,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0x4e89c35ab40970b16,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013e013b012e06]⟩,⟨2,0x1f9ff07217c1d0988,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x327ab9c04408d0390,0x1001010111002,[.raw 2 0x1f7757f 10 0x13e02013b012f012e06]⟩,⟨2,0x1b2356286265f47b6,0x10110201100,[.raw 2 0x3dd7f5f 16 0x13802013601330132012e012d020c0c]⟩,⟨2,0x310729e63c1e73b42,0x20110101100,[.raw 2 0x3fd775f 12 0x1380201360132012d020c08]⟩,⟨2,0x6d6b9d6b129254728,0x110101000112,[.raw 2 0x35ddfd7 10 0x13b012f012e06013e02]⟩,⟨2,0x1307779cd5ec8fc04,0x110101020110,[.raw 2 0x35ddfd7 8 0x13d020104013e02]⟩,⟨2,0x13d2c3654530b2154,0x120100111100,[.raw 2 0x37df55f 25 0x53c053a0f39053605340a3202210220021a040f1915012b02]⟩,⟨2,0x27715eddc5c5ad9e8,0x211011000011,[.raw 2 0x3d75ff5 10 0x1390134012b06013a02]⟩,⟨2,0x1dd146e052a437030,0x1101001210011,[.raw 2 0x177ddf5 16 0x13601330132012e012d020c0c013802]⟩,⟨2,0x4012a662b544d5f8,0x1001010101112,[.raw 2 0x1f77757 10 0x13e013b012e06012f02]⟩,⟨2,0x17b4868e414133356,0x1001020111001,[.raw 2 0x1f7f57d 10 0x13e02013c013b013406]⟩,⟨2,0xe066ed3a41ed46de,0x1101021010011,[.raw 2 0x177ddf5 8 0x134020c04013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16942.length) := [(0x203115a31b1ce257d4,3,16),(0x23268fd80b502ce900,3,25),(0xf107f8d625642f3bc,3,35),(0x63adfea128b2d0bdda,3,62),(0x342c015fc8f283870,14,36),(0x8cff95ea50cd84384,14,48),(0x56b21627f7bc92c2a,14,52),(0xefe741b8f7b666a,14,54),(0xefc6bf620ee1b98ac,14,59),(0x1775dfcc97a3b4928,16,51),(0x5b60a3c231293c11e,16,57),(0xb6873671df4506864,17,36),(0x31e9d3cfae1a5d034,17,54),(0xcea31ba0192f091c,17,59),(0x18aa6bb03ef46db70,18,50),(0xd52490ad262bf9fa4,20,51),(0x7430313942f5a5ae0,21,46),(0x1defa20c15bd3551e,23,50),(0x1ebd853dad54f60298,24,43),(0x3d077af6b542bab32,24,49),(0x8877a896a67d539e0,24,52),(0x2be3c0e1b3636cee40,24,57),(0x6a248c911bdc27fd4,25,46),(0x7790b2e134625ea32,25,51),(0x3442f140b28eed866,25,57),(0x315908d52a8a2cf16,26,46),(0xcbb754c8c5c545e1c,26,51),(0x4e9dfa47b4d49210a,27,52),(0x38e9d2c0283ed7c0,29,47),(0x92d01a90c91dbe9ca,29,53),(0x658a1649363ff91e,29,59),(0xb6b3e1143e3a9e524,29,61),(0x292fd4abdc9ec61c,30,57),(0x1970fec03fef93292,31,43),(0x7a68fb4f10cf5ad6c,31,50),(0xe669082281ddda42e,31,52),(0x21dcf8b20fbf51807e,31,57),(0xd918cf0afc398d98,32,36),(0x6c2ce748b6097069c,33,43),(0xe79a2b09250d93452,33,54),(0x13e8b193c316347158,33,59),(0x398f9222b66eaa3be,35,46),(0x39a51dfd979782c48,36,44),(0x8bf805541bc8ed46be,36,61),(0x224d0e57a84817b,39,39),(0x15fc51f86835d4a18,39,50),(0x5724287a4b88d894,39,57),(0xbf9ec44729aa1aca,39,60),(0xc9c86cbcd03c0050,42,59),(0x9670b72be9d1492f5,43,56),(0x655ee3e943f6fa83b,44,46),(0xb3bf9bb87d4a3af31,44,54),(0x12b43fa92155516523,44,59),(0x1542c467a3895d7ef0,46,48),(0x15efc8f1c4e2aa8270,46,50),(0x416d34c0c56d833462,46,58),(0x538d26552ab81abd7,46,60),(0x1a08bc3f3debce1d63,46,61),(0x15f5ec4c80aed0155b,47,47),(0x5eb245e92e8a79e25,49,49),(0x6a2786d2a2012e0b6,49,53),(0x4ad27239a76cf37b9,50,51),(0x1d9aa3440b31461be,50,54),(0xef58daaf88d7f2ee4,50,62),(0x19db1463659c23f4ce,51,51),(0x2cca762845aba7504a,51,62),(0x1ea0d4bb7959c1c43e,52,52),(0xe337aa27d7b599181,52,53),(0xa345aa2c6b02812a9,52,54),(0xc53f8da39ab7fe474,53,59),(0x16a4bc32df06016433,53,60),(0xbd4260ba137e0e937,53,61),(0x96e15be12bce9f236,54,58),(0x32aecda6c9e80ec7ea,54,61),(0x16ddc2165e179cb0f2,58,58),(0x164a25ec1a5830d060,59,61),(0x708bea584e507c212,60,60)]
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
theorem conclusion : AffineWireTree.Solves t16942 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16942

namespace W113Vega13.C00.N16943
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16943
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16943.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x724c0b32468e5fe025d901e,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13a0201390134012b06]⟩,⟨2,0x1b557f384bfe94129a6c7210,0x211011000011,[.raw 2 0x3d75ff5 10 0x1390134012b06013a02]⟩,⟨2,0x19aee0d1715af627f83dd12,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013a02]⟩,⟨2,0x171ce95c614b47b1756c24a2,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0x26e20141d93bb1843f82f84,0x1021011000011,[.raw 2 0x1f75ff5 23 0x12b020a3a0f39053805340a320220021d021a040f1913]⟩,⟨2,0x1d6fdea4e2a3110c59604ab4,0x110101010002,[.raw 2 0x35dddff 21 0x12f020f3d053b053a05380535052e061a040e1e11]⟩,⟨2,0x161cfe6ede1ebfa151407ab4,0x110201010001,[.raw 2 0x35fddfd 27 0x12f02193d193b192e01271424021f041d1618021402131e014617]⟩,⟨2,0x84e13be832aec4aaf166df2,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13602012d02]⟩,⟨2,0x658999b09629da94292b094,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x3e07723bfe233a8468f07c8,0x11011200011,[.raw 2 0x3d75ff5 41 0xdd63d09e23c09973901fa351bc5324b3106d22e0bdc2d112a5b28392703b81e06c81924dc1b013a02]⟩,⟨2,0x10af19605012b8c77bd9580,0x1110101001120,[.raw 2 0x15ddf5f 14 0x13b02013d013c013a013401320a]⟩,⟨2,0x231bea75320e167db039b4,0x1001210101110,[.raw 2 0x1f77757 27 0x193d193b192e01271424021f041d1618021402131e014617012f02]⟩,⟨2,0x9a8daa246ca259e36aa37ac,0x1001010101112,[.raw 2 0x1f77757 21 0xf3d053b053a05380535052e061a040e1e11012f02]⟩,⟨2,0x45f2b733a43446d566dcf68,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013902]⟩,⟨2,0x1907ef44f8c4c4e97d0fd1c,0x1101021010011,[.raw 2 0x177ddf5 10 0x13a0134012b06013802]⟩,⟨2,0x40633044a72ace8db049728,0x1121001010011,[.raw 2 0x177ddf5 29 0xa3d053b143a0a3905360a3323320530052f0213080e0a0d2d19013802]⟩,⟨2,0x1d1747e02efeee1e24e1fcce,0x210011000111,[.raw 2 0x3df5fd5 6 0x12d02013602]⟩,⟨2,0xa593a25171fcd01ecd62dea,0x1101001210011,[.raw 2 0x177ddf5 21 0x53d0a3a053405330a3214230613040e1911013802]⟩,⟨2,0x71733edbd8f09a0043d84bc,0x1010110021,[.raw 2 0x3f775fd 14 0x13d013c013a013401320a013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16943.length) := [(0x1115289ec6d915ac22f0318,3,42),(0x17d965c3910908c2a316270,13,31),(0x9e23845c57f3ada58c51112,13,48),(0x89c6b93a72d7ec1829ef80,14,61),(0x72aea7846b7c6f8f4e49504,15,31),(0x62388e54bec27c88d87a02c4,15,36),(0x27ae04b007c4ef8b27b0e084,15,61),(0x6a3f42499f86533d3bdaa4c,16,31),(0x128f9c1604c98a36ec7a3bf2,16,53),(0x3ebe75d3eb5fb60e948385c,17,50),(0xd117ba6d444a8bbe8785cde,17,57),(0x2df19c63afea5051b55d17f2,17,58),(0x4170e521011204c6f53b8864,18,50),(0x9e469d69bc81cb15cc65f22,18,51),(0xf9fbd5f4df50e6b00421d5e,19,50),(0x2efb480a6c0fd3f02e18634e,19,51),(0x21f5268bd394003fc86dbe72,19,58),(0x187617081df2a0b0cd4f87b0,21,61),(0x393f244caadab20f1f6ee764,23,50),(0x1418ee859ff5e6e0aa20959c,23,57),(0x26bf7354db1b7e3581cbd4,24,24),(0x2144982584c72c34878564a,24,39),(0x80d33da4153492acb456f9a,24,46),(0x2fc3558d8633e62486f678c4,24,49),(0xe61576affc84ab19826da2a,24,52),(0x1fc910f232f9859932821cc0,24,60),(0x3d2abffcff92bdc1769562b0,25,50),(0x25c1d6325e0378a3805b7186,25,61),(0x19183f9bd570022b7c91d376,26,45),(0x14c255532cc4f4f4e8a4e4ce,26,51),(0x1ed9a588f907328a3a3e8faa,26,52),(0x6058e4d4b7a0e949c6a646a8,26,61),(0x440059e15a5fb08e0b6c9476,27,52),(0xc56604e941ed971a5604870,28,36),(0x700c9352d197d274b6ba5f80,29,36),(0x402ad2828ac9854a40b045b8,29,52),(0x5bd15c101959fc16441ff96,29,59),(0x8c65475d92e851f66c8158a,30,46),(0x23531b5b9928c74940cab0ac,31,47),(0x324aea788c4da3922bad0e4c,31,52),(0x318a376ba5b95de4b8c55946,31,57),(0xc0565bc23ddda9db0ec4764,31,60),(0x1852c24ed73c21cbb5c7ef2a,31,61),(0x4d1cf703c0dea1bdd28de56,33,47),(0x18ed856809a9bf1d8a7ec9ea,33,51),(0x12ac9a7f00feda121c7e316a,35,53),(0x160c251350972d8c6d13d1c,36,40),(0x106a4c354004991d53e1c31,38,46),(0xfea3355c3d34cde514187c,38,60),(0xcc0116b81bad7a1284663c8,38,61),(0x3d191fdbd32686a9759dddc,39,46),(0xa14e052e8813929292dec33,39,50),(0x1f300044d671333f536d97e,39,53),(0x16140d0480bc1f68213bf7f,39,57),(0x9a9994b1dd2166c83602a15,39,59),(0x2fc4de6fad113048c938dbb,39,60),(0x5449d1b401e57dc0a8e7602,40,47),(0x2a416501520c199b38abcb5,40,61),(0x63d4256bd22d4ea64b58cf3,42,50),(0xc3c0969b7e25e8635c64d,42,57),(0xf52b575365c3c457dd121c,42,61),(0xb589c770d167dd30308be3b,43,43),(0x68c2235e39f1f57a5b03983e,44,54),(0xc4947d99852997a121d3f4e,44,57),(0xc9a431e19fdacbe3789de0d,46,52),(0x1f468067337ca9c50b43cef8,49,49),(0x7449c26e9407f70294148692,50,53),(0x51de9421dd5546ce16a89c85,51,53),(0x6b0180780e68a029a6feb09,53,54),(0x17f52b78337306b6b2df35f6,53,57),(0x10f55e6854e1c8e9112ebf9b,54,59),(0x73b4f96c9c988c9cd7bac605,58,58),(0x71ca5a9a31922a5fb819521c,60,60)]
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
theorem conclusion : AffineWireTree.Solves t16943 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16943

namespace W113Vega13.C00.N16946
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16946
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16946.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x1e7f0743b0099ca941debd9e,0x112011000011,[.raw 2 0x35f5ff5 10 0x1390134012b06013c02]⟩,⟨2,0x2019b7d08377599086202728,0x211011000011,[.raw 2 0x3d75ff5 10 0x1390134012b06013a02]⟩,⟨2,0x46af9b3bd4c6c8d6d967c6b6,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013a012e012b020308]⟩,⟨2,0xa35c2037b286372d21db174,0x121001010011,[.raw 2 0x377ddf5 25 0xa3d143905341432052e052c021d080d2311013a0138012b06]⟩,⟨2,0x342eb0f3bfe15985ec890ee8,0x1121001010011,[.raw 2 0x177ddf5 23 0x53d053a0a390a330f320a300213020e060d1913013802]⟩,⟨2,0x1579edb40100450d8afb5efe,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0x1e36e3d2b95a2c563e70032c,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13c0201390134012b06]⟩,⟨2,0x1ef112a4761b71860a996024,0x110101011002,[.raw 2 0x35ddd7f 12 0x12f020304013a012e012b06]⟩,⟨2,0x399261d2d3fe97fec1b49262,0x1001010210001,[.raw 2 0x1f77dfd 27 0x13b01330130060f3905330532052e01270a240a23082104191913]⟩,⟨2,0x1a195e43dc208832a6e1146,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x12e704eb96edb42fbd3009da,0x1101201010011,[.raw 2 0x177ddf5 12 0x13d01310130022408013802]⟩,⟨2,0x81d50eb0eee01e9e444da72,0x1101021010011,[.raw 2 0x177ddf5 10 0x13a0134012b06013802]⟩,⟨2,0x327c51f8a6ebf895086b7d40,0x120100111100,[.raw 2 0x37df55f 29 0x53b0a3a193905340f3202210420021d021a02180210060f2819012b02]⟩,⟨2,0xcb5806c3f34e840ce9ad292,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13602012d02]⟩,⟨2,0xf0d7c17157ff05a299841f0,0x1010110002,[.raw 2 0x3f775ff 14 0x13b02013d0139012b022402020a]⟩,⟨2,0x3cb1bc053d7d56608c210daa,0x110011000211,[.raw 2 0x35f5ff5 6 0x12d02013c02]⟩,⟨2,0x263ac7fca4d484c08146baba,0x110011000112,[.raw 2 0x35f5fd7 16 0x12d02013d013c013b0139012b02240c]⟩,⟨2,0x107c4106430b5b70feb03adc,0x1101001011012,[.raw 2 0x177dd77 34 0x13d0201aa3b1e3a5f397338283578304b2f1e2d052c012a02e8242215080e029d1b]⟩,⟨2,0x22757a9937ae5cce10b92c5e,0x10110201100,[.raw 2 0x3dd7f5f 25 0x13802193d0f3a0a32052e052c5a2302191a13060e060d6415]⟩,⟨2,0xef3e5342c9fb54b0d2280c,0x20110101100,[.raw 2 0x3fd775f 23 0x13802053d053a0a390a330f320a300213020e060d1913]⟩,⟨2,0x7b4fd17fddaf3a106fcc6a8,0x1001001210011,[.raw 2 0x1f7ddf5 31 0x23301320130012e08053b0f39143805360a340533021f0210020f040e1e15]⟩,⟨2,0x6f76b5212c3b445515062,0x1110101001112,[.raw 2 0x15ddf57 14 0x13d0139012b022402020a013b02]⟩,⟨2,0xeedeb9c901f8ea16cb4f4a,0x102101111000,[.raw 2 0x37dd57f 8 0x131020304013002]⟩,⟨2,0x385cf006d0b3b351b7363c8,0x1101001210001,[.raw 2 0x177ddfd 18 0x13d013b013a0139012c022b0c0138020104]⟩,⟨2,0x339e1d0572b60ba73ae1bbe,0x10110201110,[.raw 2 0x3dd7f57 18 0x138020104013d013b013a0139012c022b0c]⟩,⟨2,0x14885fe7ed15cb0aa1d866e2,0x110101201110,[.raw 2 0x35ddf57 27 0xf3905330532052e01270a240a23082104191913013b0133013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16946.length) := [(0x2e739a440957deab8e06074e,13,43),(0x13892a8ff83eb83a1b05ab25c,13,61),(0x26b25a3fa7a5b3782230fc4c,14,46),(0x96742545aab6a384f2027a28,14,48),(0x556844c143b2ed58e7933518,15,46),(0x7c17cedbead3a844b3353246,15,57),(0x3695d69d67975cd66af1bd74,16,31),(0x41e7108bfced8ccd47edda18,16,53),(0x2acf56da1417e7e1787b85f2,17,51),(0x1b7838342dcc06a1984eb756,17,58),(0x24998b25b84950834f49c03a,18,50),(0xae020bf0354f98f0ed21f522,19,58),(0xbe34a418ef93ce06ec6fcbc0,19,61),(0x84d7b6af2270234d9c0a0e6c,20,36),(0x5ea55369460f85d2bf0a17c,22,25),(0x1cdc7eabf1ae9522ba387e36,22,61),(0xf1d9d2a075e40a065dc06d7a,23,50),(0xbf696a6f21e57aa813c31d8e,24,54),(0x47d1f7db76a94dc9e9184044,24,60),(0xf14da0cb0db7db0d474a51e6,25,46),(0x9a1ffaf469820a14ef2f096a,25,57),(0x8ac3a29b112e3420c25f36,26,46),(0x5bd24ee9e6a15cc9c8089c1e,26,61),(0x83e98cc38eee01a471e53b50,27,50),(0x2b585ac0609ff9d7517586c,29,29),(0x7f0120823e4173a87f826c8,29,31),(0x9de3881772d9b508e7904c06,29,44),(0x4b3f4f359ba3e75e11427afc,29,47),(0x16169d80ff1bf3a4302006ce,29,50),(0x17639b00565213555434e74a,30,46),(0xbf40afc8bb183308f2574b4c,30,57),(0x143fc4592989d747b099bbac,31,31),(0xae6ab820743d77410545cade,31,47),(0x3f0e16db136bc72c7e190df4,31,57),(0x2a4e87bf5f1518acbc98b93e,32,51),(0x71f47871803597b2ce9a5c94,32,61),(0x2cfff7282509428e94cc4c34,33,51),(0x98af8dca2e31280327ffe95a,33,57),(0xb4eed5e5d0f11215b959f31e,33,61),(0x4a328ae0e6297c1f82013cea,36,38),(0x14c4fa6e254df0631d2ddc88,36,40),(0x337c335516176332afddc470,36,41),(0xbd2ff66d4683d981f67e346,38,43),(0x6ae76d270e2cb06706696ec,38,46),(0x1b2d8a7f8a28ba43f05acce9,38,57),(0x9dfcc8cabf742a88b8d7c5f,38,59),(0x11d4015e4ad69e32319c20c7,38,61),(0x143bdacb5cdaffd75a3eca7,39,39),(0x9af7695f2406a4f6061d174,39,44),(0x2b50c72392b4f96e6a4fbb5f,39,50),(0xca01c8653c5c3b21cd2be5,39,58),(0x8a08856a63e3e5568246911,40,43),(0x1c0bc56f4953451203f921,40,50),(0x1166cea93473ddd0838682b2,40,59),(0x194f89dbb0af00e1b54db97,40,61),(0x3620df7a8e02f505b7a9bfb,41,50),(0x9759e921877358fccf36baa,41,61),(0x3a504bfccdb62d0a0f45cfc,42,45),(0x24177c71854a17a24181e59,42,48),(0xd552ac5cad21fbe514cea2e,42,50),(0xbe6eb08257a025e1dea7c036,44,44),(0x369765e479ecee4d25cfd4d5,44,46),(0x422a85e891d3a45a1b89a0f3,44,49),(0xb16a73f6a2285a8ec07fd479,45,46),(0x11a88ae15dd111e0ad2942ec3,49,50),(0xdeb02ce6aa756b30c2547ce5,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t16946 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16946

namespace W113Vega13.C00.N16948
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16948
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16948.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x2027d7353f83c569bd88f0,0x211011000011,[.raw 2 0x3d75ff5 10 0x1390134012b06013a02]⟩,⟨2,0x64e50075dabb8ab83e2c74,0x112011000011,[.raw 2 0x35f5ff5 10 0x1390134012b06013c02]⟩,⟨2,0x540612fa76b62e3aceaa8e,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13c0201390134012b06]⟩,⟨2,0x8b320faf891ded4b1c36da,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13a0201390134012b06]⟩,⟨2,0xa66b0de42080a942f811e,0x11011020011,[.raw 2 0x3d75ff5 19 0xa3805340f32021f02190218040d140f013a02]⟩,⟨2,0x7a5866300eb324b0e6a68,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013a02]⟩,⟨2,0x3e190f3e5f8a09b9938e0,0x1021011000011,[.raw 2 0x1f75ff5 29 0x12b02053b0a3a193905340f3202210420021d021a02180210060f2819]⟩,⟨2,0x57a61da93921db55f7fb78,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13c02012d02]⟩,⟨2,0xc15ffa1ac4d8cffd04ff6,0x1100100121100,[.raw 2 0x17df75f 19 0x13a020a3805340f32021f02190218040d140f]⟩,⟨2,0x8eba9bf7782792d2fc1be0,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0xf033476d31b8dfa2fe87a8,0x1001010210001,[.raw 2 0x1f77dfd 25 0x13b020c040f3905330532052e01270a240a23082104191913]⟩,⟨2,0x32a22b9e75cf1218b31626,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x4cd8201177147014e70a04,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x13e012c012b06053b053905340221021e021404100f0f]⟩,⟨2,0x50a4fb2ae498347aba5ba4,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13602012d02]⟩,⟨2,0x398dcec43d430bfd52887c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x14bb105ce8cbc9b28b225e,0x1001100111002,[.raw 2 0x1f5f57f 31 0x18c3e0a3605350530012a78240a1f161d141802170a140812019119012d02]⟩,⟨2,0xfacb63bd76978897e79b62,0x121001010011,[.raw 2 0x377ddf5 27 0x53e053a0f390f3405331932021d0210040e020d1e150138020c04]⟩,⟨2,0x16d1e752b8df7e6a6770b0,0x1101001210011,[.raw 2 0x177ddf5 23 0x53e053a05340533053214230613040e0a011913013802]⟩,⟨2,0x686d4c72988ffc0f000cfa,0x110011000211,[.raw 2 0x35f5ff5 6 0x12d02013c02]⟩,⟨2,0x319ca8f9cdf32bba3a7734,0x110211000011,[.raw 2 0x35f5ff5 12 0x1390134012b022408013c02]⟩,⟨2,0x4ab9e457795ff1475a791a,0x110011000112,[.raw 2 0x35f5fd7 31 0x12d02018c3e0a3605350530012a78240a1f161d141802170a140812019119]⟩,⟨2,0x62b6eab29be606afa60c50,0x1001000111002,[.raw 2 0x1f7f57f 21 0x13e023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x376dd398c3ed6aab2e568,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x12c7e2ebaaf3b643e5df14,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x30340b3e2ce6f05a56f756,0x11011200011,[.raw 2 0x3d75ff5 21 0x53b0a390532052e0f2b041e021c04191411013a02]⟩,⟨2,0x9280f511ff079aa8fa4d2c,0x20110101100,[.raw 2 0x3fd775f 21 0x13802053e053a05330a32021d0210040e020d0f11]⟩,⟨2,0x1628227766c98c2c64fcae,0x120100110100,[.raw 2 0x37df5df 12 0x13a0137013206012b020304]⟩,⟨2,0xc9a727314baa0589ae02a,0x1101001210001,[.raw 2 0x177ddfd 25 0xf3e053b0a330531052f052c0a230213080e19130138020104]⟩,⟨2,0x286d971b3069eba1bcbf4a,0x1001000211011,[.raw 2 0x1f7fd75 23 0x13e020104323d322d322c012a0228012701260a1e7d11]⟩,⟨2,0x23d81070112bb2c8337a40,0x110110001112,[.raw 2 0x35d7f57 18 0x13901340130022402030a013e012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16948.length) := [(0x21f085b71640fb7593d2e88,1,26),(0x4e3f97132ec4b8650a3a54,13,31),(0x5cf60e57746530b03eaa4e,13,43),(0x2400670dc42d9b7b1dad840,13,62),(0x922544bf7577e5be4d3c34,14,14),(0x15b78272431849db5a58394,14,43),(0x15239f6e2c04db006423152,14,45),(0x1419abf6ed4c3c72887ac74,14,52),(0x1089e7039d230e00e6b7eb4,15,62),(0x69810d925ad234f02afffc,16,16),(0xb09cddb7f57c12a0cb3000,16,31),(0x18fd79d429e5dd77f628914,17,50),(0x1f9891e5596cf077eb917a,17,51),(0x3256eff16eb5f748a223a0c,17,58),(0xce6813c42962decf08ab6c,18,50),(0x16d70f470fd1f0fa6c2ba8e,19,50),(0x1d2d11ff25606374873d438,19,58),(0xdf2aa8d21d7b1665b4a48,22,36),(0x45f4dd57b8f6eb938be4dc,22,51),(0x18fb5d68f5573594b129ad4,23,50),(0x77fb7ab771b93bf7f1e998,24,29),(0x20ea95459a0e1090014bc2,24,39),(0x26fc643f5158107c755be9c,24,46),(0xc37243ba9ac4d6eb17d6ca,24,49),(0xa088e34e016ce935805fc4,24,57),(0x155eb21c95a88cb2d3e70f2,25,46),(0x299fb6efbba9c5793cbee56,25,62),(0xce4039ede97f5537290c8a,26,51),(0x29c33ef5cbf18d3364ad954,26,62),(0x1391714ccdfd21be8e9c436,27,50),(0xb64fb28c465f641dbcc46c,28,36),(0x1b34c246fea14d0cd4c5ac,29,29),(0xafbb1807a6302900c37dc0,29,44),(0x27812e5b1957a16739e2150,29,50),(0x356910aad19ad99d762f194,29,52),(0x50675d0371a0af6083711c,31,56),(0x23d1651db0445c678f5ae,32,51),(0x13981c149de8b67e382ed8,33,33),(0x152e19f81b7f4f961d90da6,33,51),(0x234cc86b2f848d85208568,33,62),(0x626e89f720318a3e5104fc,35,39),(0x5aabc61ecbc9734fb152ae,36,38),(0xa664f23087de2a52cf8140,36,40),(0xeadb27b2540d8b6b4e2a0,36,41),(0x13321b0734e2b1fe37048e,38,51),(0x1c88dacd76c9fbab44063d,38,52),(0x6844271bc36063ce9c31e2,38,62),(0x3c8a30cb78f5f6c93cb04,39,39),(0x1dd1864bb8cbcce861846,39,45),(0xbacf5192b9f242008e008a,39,50),(0x512ba21bf261440a4ea838,39,51),(0x11de32bf9c21052b15078a,39,52),(0x4d835e1a11f0b50866cb2e,39,58),(0x43db51df82b8ba769266e5,39,61),(0x1b70b69c7988b221549fd6,40,50),(0x12c3a417732ecd92581dfc,40,52),(0x2bdabd565b0f1931c6a588,40,62),(0x1f92d7c60bcd03989e9e1,42,52),(0xeb590efc0b3bdfc7cc67f6,44,53),(0xaff1e42019c03775933c12,49,49),(0xaeea241b136a845d1f062,53,61),(0x1b77bc9f39df7b37b5b4cbf,61,61)]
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
theorem conclusion : AffineWireTree.Solves t16948 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16948

namespace W113Vega13.C00.N16951
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16951
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16951.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0x41f12896029ee688eb97a52,0x210010000111,[.raw 2 0x3df7fd5 33 0x14002048d3601af3405a33302de320d281b273c1d3c1a46174612028e110ed317]⟩,⟨2,0x29a1d2ad6814320c05d678,0x210010001111,[.raw 2 0x3df7f55 12 0x140020304013a0131012b06]⟩,⟨2,0x9f582913bf6f0a53334166,0x110020000111,[.raw 2 0x35fffd5 25 0x140020f380f34283319320f2b0127041e14180e17040d4b15]⟩,⟨2,0x4b50a763e5d5e3aa5760566,0x120010000111,[.raw 2 0x37f7fd5 30 0x1400201fa3c1939193802933302933201fa2b0928012650205a1403f415]⟩,⟨2,0x1e7582fc9bee4ae173fe956,0x1110021000011,[.raw 2 0x15fdff5 35 0x1400133012b062d3b1e39053519341932052e01270e21041f0a1e021d34180a036e1b]⟩,⟨2,0x1b109f5d8d0f31cc6dd1fb2,0x120010001111,[.raw 2 0x37f7f55 36 0x14002030403903d02de3c01c83a4b397d3603db3305a33203db2b082a06290b2605ee17]⟩,⟨2,0x6f6634d9026ddd9e0f1f84,0x1012011000011,[.raw 2 0x1df5ff5 10 0x12b02013c0139013406]⟩,⟨2,0x102e125e2ae42764a5fa66,0x11011000211,[.raw 2 0x3d75ff5 10 0x13f012e012b06013a02]⟩,⟨2,0xa5045e50934849e889ee08,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13a0201390134012b06]⟩,⟨2,0xf751eee5cd80976fa17098,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0x2de3bf70da81338bc7a6760,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013a012e012b020308]⟩,⟨2,0x580967d63c95055b07d6a,0x120100111100,[.raw 2 0x37df55f 31 0x540053b053a0f3905360a3202210620021d021a02180210040f231b012b02]⟩,⟨2,0x16823347ea139b0d93003b4,0x110001020011,[.raw 2 0x35fdff5 26 0x1400133013206012a01290128012701261421141a461801af11]⟩,⟨2,0x33c27682bbc69d08b366f6,0x1110001020011,[.raw 2 0x15fdff5 39 0x140013a01330132012b0a2d3b1e39053519341932052e01270e21041f0a1e021d34180a036e1b]⟩,⟨2,0xc7a8bc75244ffae1827f92,0x120001010011,[.raw 2 0x37fddf5 31 0x140013301320601af3c01af384b3501fa300a28072703263c141e0f04bf13]⟩,⟨2,0x4d6a4767781f92a0c638a2,0x110101021110,[.raw 2 0x35ddf57 12 0x13f020104013b013a012b06]⟩,⟨2,0x11e1c8229d951741afb3312,0x1100100121100,[.raw 2 0x17df75f 19 0x13a020a3805340f32021f02190218040d140f]⟩,⟨2,0x1cded0e4ac06f56e7f761a0,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x13b013a012b06013e020304]⟩,⟨2,0xaa5af19327ced3fc263ecc,0x1001020111001,[.raw 2 0x1f7f57d 12 0x13b013a012b020308013e02]⟩,⟨2,0x1e33ee846611b6be7b9ed7c,0x120001011011,[.raw 2 0x37fdd75 37 0x1400133013202030805bc3d03a93c02933603a93002932b112a0329032811261e1409b015]⟩,⟨2,0x7909d4d81aef24b1471b6a,0x11011200011,[.raw 2 0x3d75ff5 21 0x53b0a390532052e0f2b041e021c04191411013a02]⟩,⟨2,0x27a396638a3acbe0ed7b9c,0x110101020110,[.raw 2 0x35ddfd7 16 0x13e013a013206013b013a012b020308]⟩,⟨2,0xea1c2b0f3cfda77b6bc9e0,0x210001010011,[.raw 2 0x3dfddf5 31 0x14001330132062840053b19360f3514330a2b0127021f0e180212040e2817]⟩,⟨2,0xa97fcab0c98ae52cdcc5c0,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13c0201390134012b06]⟩,⟨2,0x4dd85e820990b9dc1d39ae,0x21100111100,[.raw 2 0x3f5f55f 21 0x53905320220021d041802160a0d01400133012b06]⟩,⟨2,0xa8ca5ab4ce33285ce23098,0x1001010101112,[.raw 2 0x1f77757 12 0x13a012e012b020308012f02]⟩,⟨2,0x5aa5b020b0184d4433b5a0,0x1001010100112,[.raw 2 0x1f777d7 12 0x13a012e012b06012f020304]⟩,⟨2,0xcbc4bcf4aa52e467bccac4,0x20110100100,[.raw 2 0x3fd77df 27 0x13d020540053a0a360a330f32052b02210216040e020d1e031417]⟩,⟨2,0x3744bf8a7b5be3bad58faa,0x20110101100,[.raw 2 0x3fd775f 25 0x1380205400a3a053605331432052b02120210040e020d1415]⟩,⟨2,0x231cb67848be92b07934ff8,0x10110200100,[.raw 2 0x3dd7fdf 29 0x13d0223400a363c332d320f2e01270c1a021602130a12060e28033219]⟩,⟨2,0x18a2cb79f58cff495858088,0x110101021100,[.raw 2 0x35ddf5f 23 0x13f020540053b0a36053205300a24021a061902101413]⟩,⟨2,0xb08c3cc7dd6f48ebfa27f2,0x1010120011,[.raw 2 0x3f777f5 12 0x13b020104013f013a012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16951.length) := [(0xab0d19294c88d05057821c,1,42),(0x17a706825c2dd9ca4e5594c,3,40),(0x18233eb4d103cea043bdb36,3,41),(0x9567f2db76da26290d3600,13,14),(0x13bb831dc4589f01c175c0,14,39),(0x2d35fac7f2cd55642be6c4c,16,31),(0x3548d156ff6e5785de885c,16,53),(0x3a8a3c8abf2535fb40eccc,17,17),(0x28c865f7c9af96688785e96,17,51),(0x3fab0e6895790dda1a453d6,17,54),(0x49f9f3516bb1e1011a8e600,17,58),(0x9030e253e94a5c983dc2a9e,18,54),(0x220b243b3b76d02394d9e2e,19,54),(0x2c7f3a92ced7ba329b709e8,20,51),(0xba0eef56b9885147e9c0e2,21,39),(0x3154e5b580d90792a13f4c4,22,24),(0x4f7a24a07ce456821e30e76,22,52),(0x222248744b632bf1601e7ee,22,64),(0x26247d9940b93ab9c2a25f0,23,61),(0xd400f6a0de76770f0cf394,24,25),(0x1fa7029f64208e984148f76,24,53),(0x4e44c76c43a90632e70a568,24,61),(0x45514521c0bb1feb3dc92f4,25,25),(0x13dd58d2baa4d6d7bb3de1a,28,51),(0x29a882a95d35f0b866e6d34,29,29),(0xd3bb87146dac5280d59b08,29,33),(0x532a094b0bb94bd54c2de84,29,44),(0xb57ee62ba2ebf6330f2a04a,31,50),(0xb50e8519b231b5ba0c3742,32,51),(0x28b9b70dc364dc65d3e6ea,33,39),(0x56794073203abc6474a9dd0,33,51),(0x28d983d2898dbda2eb108f4,36,40),(0x2b1d60a07aa82d2afd3dce0,36,42),(0x7f2174d9c1b6125e3d75bb,38,51),(0x9e675e1bdd48d36f6899e2,38,53),(0x423e7365ff7bc255c05fac,38,57),(0x2518df0e233b92e2d98eb1,38,60),(0x89dd17179f491b1b449d9,39,39),(0xd29064808b3796cfea3c2b,39,44),(0x1dd6fe6eaf4f18063d1ebed,39,48),(0x9447f34f5d3eeb5cb5217b,39,50),(0xe593f4395ad7f5821c6b6c,39,53),(0x12a155d0d08df2c53dfe33e,39,57),(0xa383daedb617c0727272d9,39,58),(0xe446e6d670fde02c9b7724,39,64),(0x17dd2074293fac63d75ea59,40,43),(0x1ad99ddef90c8eaae255f4,40,46),(0x3d9518e154b50c582e163a,40,48),(0x16135f00eace1bbf9f2f8ca,40,50),(0x73c107df6beaa14cc79281,40,57),(0x4e0583f90cadf328f15030,40,59),(0xd8b2000125957ba3dfab9f,40,64),(0x3f0a17aa32678e2b1f0910,41,46),(0xb6a95001bfa252a1a57433,41,53),(0x24d01b1e85c9511d4ca5d5b,42,50),(0x15d1168cc4b1b47cd3d5944,42,51),(0x4b365496149232c07c9745,42,54),(0x193dee73da335c18470f73a,42,64),(0x5f8891e6411e798995f6529,56,56),(0x7197bbe6e75333e04bee462,56,61)]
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
theorem conclusion : AffineWireTree.Solves t16951 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16951

namespace W113Vega13.C00.N16952
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16952
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16952.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x380d72d6533f0b12a,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13c0201390134012b06]⟩,⟨2,0x5e9cee496c7ba3ef0,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013a012e012b020308]⟩,⟨2,0x314123995e24b8b02,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x13b013a012b06013e020304]⟩,⟨2,0xd237bdca57827060,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13c02012d02]⟩,⟨2,0x3747512303886a4cc,0x1001102111000,[.raw 2 0x1f5f57f 6 0x14002012d02]⟩,⟨2,0x24b38483f47c4ed4,0x1001010210001,[.raw 2 0x1f77dfd 27 0x13b013a012b060f3905330532052e01270a240a23082104191913]⟩,⟨2,0x171a9ac4a71cdaae6,0x120100111100,[.raw 2 0x37df55f 25 0x53f053b053a0a3905320220021d021a0210020f1415012b02]⟩,⟨2,0x298ffa04b81bcb51e,0x20110101100,[.raw 2 0x3fd775f 12 0x13802013a0132012b020b08]⟩,⟨2,0x9da4742bd5ba6804,0x10110201100,[.raw 2 0x3dd7f5f 16 0x13802013a01330132012e012b020b0c]⟩,⟨2,0x29ed2e6040b4312a2,0x11011000211,[.raw 2 0x3d75ff5 10 0x13f012e012b06013a02]⟩,⟨2,0xf00c255987ce9dd0,0x211011000011,[.raw 2 0x3d75ff5 10 0x1390134012b06013a02]⟩,⟨2,0x30eeae5fcdf8e6dca,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02014002]⟩,⟨2,0x1606132588f300976,0x110101020110,[.raw 2 0x35ddfd7 16 0x13e013a013206013b013a012b020308]⟩,⟨2,0x52f8cadf5618164c,0x110210000111,[.raw 2 0x35f7fd5 12 0x13901340130022408014002]⟩,⟨2,0x1876d609106e714f8,0x1001001210011,[.raw 2 0x1f7ddf5 33 0x13a01330132012e012b0a053b0f39143805360a340533021f0210020f040e1e15]⟩,⟨2,0x16ccb362ba92a0ab0,0x121001010011,[.raw 2 0x377ddf5 12 0x132020b04013a0138012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16952.length) := [(0x294e1bcc5fe06d3f4,1,17),(0xaf6cfacc239167078,1,25),(0x1601b935d05c20ce6,1,44),(0x31c2c1c55797d32510,1,58),(0x409c9cba4a39f8a4,3,18),(0x15bf4453b31fa68f08,3,22),(0x23f4ce674e7da39214,3,25),(0xb8905d92d52b25cf8,3,26),(0xa5222fcf4983152,3,40),(0xaa25fab6a98965e14,3,58),(0xebea18641905440,14,39),(0x9dd933dd0334ccc80,14,52),(0x4be6cf952fce31f66,16,43),(0x112394ca8739cc5c0,16,48),(0x91339600ad65dfd54,19,50),(0x1fc0eac5db30b0dbe,19,51),(0xb9a1bc10b48e1aa48,20,51),(0x1f2a672e956357346,23,50),(0xf3bcd04f0f9d7742,23,51),(0x7e22717ac2530e5e,24,43),(0xed219e14e57737e82,24,46),(0x3c24969e422b0f39a,24,50),(0x563df254c569c63a4,24,51),(0xa83e9d9dfeedd4dbe,24,57),(0x2944d51c0e483a1fa,26,54),(0x12f50eb91f8751d4e,26,58),(0x37ecaad472b89adde,27,50),(0x165d0a9fc7a378b4cc,29,36),(0x2f86ff83fba1f88b4,29,50),(0x9634dfe8bd68b5cc0,29,52),(0xac21b5f3abca2130c,31,36),(0x4cfd53781b7d80314,31,51),(0x5ec747d2fd4c3090a,31,57),(0x13748e70bae8bc5438,32,36),(0x497c1c2a64cde6b16,32,54),(0x42e8a18a1c2dc0440,33,36),(0x4f262845d084cfd04,33,57),(0xe93e9bb66b07f2d18,35,43),(0x2f3e82ce6a67665450,35,46),(0xce1a8f5471b1c6288,35,54),(0x8b7e053154aa41372,36,49),(0x28d3498e6172f74818,36,56),(0x1004bdee4d66587298,36,57),(0x20bb16747dafa78080,36,59),(0x117fd2a84653696aa4,36,63),(0xab28ec2dda01a978,39,43),(0xa73d385e68661be5,39,44),(0x9a473e092b293e58,39,46),(0x998925a6273dc4a6,39,48),(0x1460b10d5d0a19266,39,50),(0x26b39fef4b8ead98d,39,57),(0x6b4ce343bfa8844,42,50),(0x463c98aee0922eb1b,43,59),(0xd9fa223dd0321df6,44,46),(0x438283a11174cd3f5,46,50),(0x44cace5dac9385ad6,46,51),(0xd96c4e37cfb0dfd9e,46,58),(0x20d029542e3d8ae443,46,62),(0x97698562199d476cc,48,48),(0x310de6ab0f0dda9cf,49,50),(0x1fb5bf91e0cecd42dd,50,53),(0xb070891dd6a344d6c,50,54),(0x1cfe06811534f6fdab,51,54),(0x1b99baa9b6224f3949,51,64),(0x149132a48307afcbf,52,53),(0x2c1b1528037c3413,53,57),(0x1794389eaab3cdede,53,62),(0x5a250e1f1346c0516,54,56),(0x73b3ba1f4773fd14a,54,58),(0x11cce16dc4e54a6fd7,54,59),(0x775cefa696d43e38e,54,63),(0x2a5a7003a63d43f40,57,57),(0x4f8a6394da772d121,57,61),(0x57c8e11bdf33f7d57,57,63),(0x1c7815354547904b6d,58,58),(0x1478c677af19272e7b,59,59)]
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
theorem conclusion : AffineWireTree.Solves t16952 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16952

namespace W113Vega13.C00.N16953
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16953
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16953.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0x4c04012eadbcfff0079c452,0x112011000011,[.raw 2 0x35f5ff5 10 0x1390134012b06013c02]⟩,⟨2,0x6312db4c0d2c3bffd8b8df6,0x11011020011,[.raw 2 0x3d75ff5 19 0xa3805340f32021f02190218040d140f013a02]⟩,⟨2,0x122407ae69890facd67eae6,0x211011000011,[.raw 2 0x3d75ff5 10 0x1390134012b06013a02]⟩,⟨2,0x3efb604b4407fbfc57cd08a,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0x5890a2abd60efc309e53e5a,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13c0201390134012b06]⟩,⟨2,0x160f954523bcca889a70404,0x110201011001,[.raw 2 0x35fdd7d 12 0x12f020304013f013e013c06]⟩,⟨2,0x6c4e22dfbafbb77fa661cf4,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x3a842129429a3128aeae8c6,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x434cfa60fd0b9a5e5637ab2,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x56daf2862009ce08db4bb20,0x1001010210001,[.raw 2 0x1f77dfd 27 0x13b020c040a3f053905330532052e01270a240a23082104201915]⟩,⟨2,0xe7951a787156fb592a598a,0x1001200111100,[.raw 2 0x1f7f55f 12 0x13c02013f013e012f020308]⟩,⟨2,0x7759c91bfd49bc2ef7bdd2e,0x110011000211,[.raw 2 0x35f5ff5 6 0x12d02013c02]⟩,⟨2,0x3c6f9ce50ac7e8604328eba,0x110121001110,[.raw 2 0x35ddf57 10 0x13e020304013b020c04]⟩,⟨2,0x2e0562859564c3e35960374,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13602012d02]⟩,⟨2,0x4de63bc0cf537d2bde4d5ce,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13b020c04013e020304]⟩,⟨2,0xfb7544a38ea8a6db08da28,0x120100110100,[.raw 2 0x37df5df 12 0x13a0137013206012b020304]⟩,⟨2,0xdca8fa6034237421ff996,0x10110200100,[.raw 2 0x3dd7fdf 36 0x13d0201913f5a362d340187335a32022701d22342211a1a14120a112a0e01aa0301ff1b]⟩,⟨2,0x29c482c2934912a04eba650,0x20110101100,[.raw 2 0x3fd775f 25 0x13802053f053a0539053605330f320221040e040d0a0c1415]⟩,⟨2,0x2254062a4f2335737aabd68,0x110101020110,[.raw 2 0x35ddfd7 14 0x13e013a013206013b020c020306]⟩,⟨2,0x1a078f92979d9733964700a,0x121001010011,[.raw 2 0x377ddf5 27 0x53f053a143905360f3405331e320221040e040d23150138020c04]⟩,⟨2,0x1c2ef19fe92a41760fb29a6,0x1121001010011,[.raw 2 0x177ddf5 25 0x53f053a0539053605330f320221040e040d0a0c1415013802]⟩,⟨2,0x1f0edde39bb1c6b6541bc06,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013902]⟩,⟨2,0x17c4eefcad23fce1f48da06,0x210011000111,[.raw 2 0x3df5fd5 6 0x12d02013602]⟩,⟨2,0x6295c7c12dda21b6b1cb54,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0xc5c6958d7c2c2e398b6be,0x110110200100,[.raw 2 0x35d7fdf 14 0x1370201330132012e020c02030a]⟩,⟨2,0x3f8c32ca144219fedfae6b0,0x1001210100110,[.raw 2 0x1f777d7 12 0x13f013e013c06012f020304]⟩,⟨2,0x8d44eabc80f3cfa3f0d05a,0x110101210100,[.raw 2 0x35ddddf 23 0x53d053a05321430192c01291420020e3711013f020304]⟩,⟨2,0x8cc9a4d564ba0150b1c778,0x1101001210011,[.raw 2 0x177ddf5 29 0x193f143a0a360f3419331e3246230621021a101302110e0e5519013802]⟩,⟨2,0x232cefba8b650cf793e5a18,0x1001200110001,[.raw 2 0x1f7f5fd 12 0x13f013c012f06013e020304]⟩,⟨2,0xa99b48e9873dd1edb08e80,0x1001010101021,[.raw 2 0x1f7777d 12 0x13f020304013e013a013206]⟩,⟨2,0xbc4ab75f2552610d96c07e,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13f02012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16953.length) := [(0x61fa770107747a4573ec960,3,38),(0x25230adbecbcf237e9445d6,3,40),(0x11dcbb50a7d28ac8138c9cc,3,41),(0x40a5b97e12f86df240bbbfc,13,14),(0x1e4bc8c1b850d86fcf3eb60,13,43),(0xd7237c0e61d89fd29ab7e4a,13,48),(0x7f9462cf0f7c1f404588c72,13,63),(0x42c263947f9460a61f0194c,14,14),(0x378b669ea5a53a94834aa0,14,43),(0x587a46d7577523344e4b34e,14,63),(0x6ad9cd5a2a65191edfade88,15,31),(0x4930eb9f69d821207df33c6,15,63),(0x154a2c230385e2117cb0d8c,16,16),(0x2a9c821ff80754530e746cc,16,31),(0x960c3c6f157b0ead128aa,17,44),(0x5715fe85152adce980b04c4,17,50),(0x470c57a1d7f4268e6a879384,17,58),(0x17b1a98d5bbd4a9745928836,19,50),(0x1043d39b5cf07d95c95c3586,23,50),(0x21c47f2ba2ab2c191773600,23,57),(0x8c62f44b845dcb6b455f92c,24,24),(0x5c7576dbd308c6b81df446,24,46),(0x5455b4cd1390ae3ac6f364a,24,49),(0xcf0248bd4794921b54a1ff8,24,54),(0xc681f9580c6fbf62a329424,24,57),(0xc25deef46ce247f5453af22,25,50),(0x403a97c80fed4fda8725b50,25,63),(0x5a0f260c7bdf73adeaa9d0,26,58),(0x2dd5abba2d6cafcd08aada6a,26,63),(0xc29cd8d4ce576ad27e6b00,28,36),(0x7d570f419ebdd10c51b0030,28,51),(0x836bf60845308c62e5a35b0,29,44),(0x3962b0c18418b5c024c3b14,29,51),(0x1646f2cb7463bcf597289596,29,52),(0x11e6440f5b012d2f7efd1c2c,31,57),(0x5387ed136fd7ce6425b9580,33,33),(0x1611979dbcd942ffcaf5064,33,51),(0x1c7dcc552d006ea2ee9cc42,36,38),(0x13e5375fd48e164d8ceddc,36,40),(0x246cb766fda1fc7ef883a24,36,41),(0x3bf9ea1705d322e3e0efb51,38,50),(0x178c2e151b18af70b0b61d8,38,51),(0x2c5cf6fda212de821693437,38,57),(0x68cff305fbdb7530f695feb,38,63),(0x2290966c7367c65b4757bf,39,39),(0x134fb2a843edc6e5c00e8b0,39,44),(0xd845c784850eb02d4544f9,39,45),(0x7395e878a53a9ac64f8ca16,39,50),(0xa631c0442182d869a9f6e6,39,51),(0x304da44918b2dd22bbcc177,39,58),(0x1174e015bdcb77c25c6270f,39,61),(0x322e5bc40ab335e86ed4506,39,62),(0x187bf4aef2f7d016c34514d,39,63),(0xab7df14565571320aa9cef,40,47),(0x51148aae3821534d3552d7,40,50),(0xd31377077016ff078e00f0,42,50),(0xecfbfd82b8f124ff19b394,42,51),(0x64c8960a4585f99ef969c0,44,60),(0x21636f6600a3de1a6434b5d3,47,47),(0x2035a1f513e0cb6309cf5620,53,62),(0x1d48a5c6616ecde085d2946d,61,61)]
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
theorem conclusion : AffineWireTree.Solves t16953 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16953

namespace W113Vega13.C00.N16954
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16954
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16954.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x880496ddbdcdf700a37d4,0x110021000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0xba815f2151269a229f5e,0x210011000011,[.raw 2 0x3df5ff5 21 0x13c02053a05390536021d021a02180211020e0f11]⟩,⟨2,0x78234656c2c50bb0373d0,0x120011000011,[.raw 2 0x37f5ff5 25 0x13c02323a1e395032322f01261618141614140a113c0c6915]⟩,⟨2,0x4341a59ef5b2a13bce486,0x210011001011,[.raw 2 0x3df5f75 12 0x13c020304013a0131013006]⟩,⟨2,0x5330e7885384e636100f8,0x11211000011,[.raw 2 0x3d75ff5 31 0x463c0a390f36193523320f300a2e1e2b012750240e1d1c181403411b013a02]⟩,⟨2,0x8dece85580b4f92e8fbc,0x11011200011,[.raw 2 0x3d75ff5 38 0x3f43c4b3b4b3903a9384b3503f43201af2e072a03291427018c1c028e19641609971b013a02]⟩,⟨2,0xa542789dd7f5a1a1d0ac4,0x1110010000112,[.raw 2 0x15f7fd7 35 0x13c013a013006233b0a380a3632352333233214240221081d021808173c0314015f1b]⟩,⟨2,0x28621b980add3bb5b911a,0x1110020000111,[.raw 2 0x15fffd5 35 0x13c013a013006323c413b05380a3550335f321431052e03271424181f34183c03691b]⟩,⟨2,0x2e21954230ba90311e68a,0x1110020001111,[.raw 2 0x15fff55 43 0x13c013a013002030802cf3c5a3828350f3301cd32028e31322c282b032701b424241901c4180e17039a1b]⟩,⟨2,0x37dbec7c5328040a4392e,0x1200100111100,[.raw 2 0x1fdf55f 31 0x13a022d3c143b05390a36053505340a3205300127081d04180a0e28033c1b]⟩,⟨2,0x9273219577b299aaec4e8,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x26e49b774b6e334b57712,0x1120010001111,[.raw 2 0x17f7f55 36 0x13c013a013002030832391e3823374133018c322831052c322b012a0a2402191e186e19]⟩,⟨2,0x1140e8a733c5a0376350c,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0xdf10386927d1f79dcc32e,0x110001020011,[.raw 2 0x35fdff5 26 0x13c013a013206012a01290128012701261421141a461801af11]⟩,⟨2,0x38e540734df3e9136450c,0x120001010011,[.raw 2 0x37fddf5 30 0x13c013a013206053a14391938193532300228022608181e14280c019115]⟩,⟨2,0x4cd44fc5408b05963fd5a,0x201101110000,[.raw 2 0x3f5d5ff 12 0x13102013c013a0130020308]⟩,⟨2,0x5a2ab62dd46bf0ee96bd8,0x1101111002,[.raw 2 0x3f5d57f 35 0x233b0a380a3632352333233214240221081d021808173c0314015f1b013c013a013006]⟩,⟨2,0xc33c02f31cc95b8bd502e,0x210001010011,[.raw 2 0x3dfddf5 33 0x13c013a0132063c3c1e3a0a392d3614350f300a2e0127041f1a1802120a0e4119]⟩,⟨2,0x29c9ea3d9ccfeb5027c2e,0x120001011011,[.raw 2 0x37fdd75 35 0x13c013a0132020308323923371e320a310f30052c322b012a0a2402191e18460c5019]⟩,⟨2,0x1cc59f4834fed412e4356,0x210011000111,[.raw 2 0x3df5fd5 6 0x12d02013602]⟩,⟨2,0x2e3d10cedca1b53c82e,0x102101110000,[.raw 2 0x37dd5ff 8 0x131020130020304]⟩,⟨2,0x327830ac3661c86091e10,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x2297103520e3ada0b7ac2,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x1a9560b4edac3838052c8,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x66cd0a8e864711c9ddc,0x11010200111,[.raw 2 0x3d77fd5 22 0x37375032692e01290a200a1b2a160a0f01b911013302]⟩,⟨2,0x7ac5f9a36664f4c926a90,0x20110101100,[.raw 2 0x3fd775f 29 0x138020a3c0f3a05390f3605332332022102160213080e060d1e0c2d19]⟩,⟨2,0x1a1c9150cdd751b9513ea,0x1100101211000,[.raw 2 0x17ddd7f 22 0x1330237375032692e01290a200a1b2a160a0f01b911]⟩,⟨2,0x51dde3431e3c2c091de0,0x110101210000,[.raw 2 0x35dddff 14 0x1370133013206012e020c020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16954.length) := [(0x7f56d9c46a0b7d2065df6,1,42),(0x97642f8f7375ad09ab36e,3,40),(0x1175cae9960244b073970,3,42),(0xda4fee3ee2e779733f5c4,14,14),(0x1727929804bc8d6c68be,14,39),(0x459fb2060a15a225da04,16,31),(0x5d78d88d0484e763c698c,17,19),(0x2202c5b3b8934ad21a1ad8,17,58),(0x15a6c087ef7df126b20276,18,50),(0x199888e1a3264309cfe266,19,50),(0x1145271447de4231aaf2c8,20,53),(0x21598987cd6179dcd0037a,22,46),(0x3927332cfff5a7b92bef00,22,60),(0xe6a3f42f14e9233574260,23,24),(0x11bd3ce1eb19a54132db0,23,36),(0x16d23ad7378693d4d6329e,23,43),(0x590bd7ccd9e8a09f0e572,24,43),(0x7b6cb300a85891e2fa14,25,25),(0x5c7fd3724f787547e8110,25,43),(0x30d0800f79d1489fd46f4,26,26),(0x27409ec498df7817ee5516,27,50),(0x467678bfcebdbdef53bae,27,57),(0xacdeca688c5d8381c84c6,28,46),(0x22c46115ed1e3b7e7fe752,28,54),(0x9d3dce7a09db0177a42,28,57),(0x452d99426511764d26bb4,28,60),(0x66330b9df79051a9a370,29,29),(0x82bf8da087a982ab5155c,29,49),(0x1a563c1de6fca2ad86f76,29,50),(0x37e03be1255dd69b76c27e,29,60),(0x8c733b06b370cbda75b00,30,57),(0x147c67eb08524c0a5f5188,32,53),(0x65362941fd001997278a8,33,33),(0x1de56813e18d781f26004,33,51),(0x285244c65311f4a0c4e8e6,33,60),(0x1367c1b33f533db4a8814,36,38),(0x5ec4164db3bde747760d0,36,40),(0x69b636e11c7af5981c282,36,41),(0x2737daf8b2ccc3e689ee8,36,42),(0xd623fc1e5c698aa22eab,38,43),(0x2c0f0ae36911f9117b549,38,46),(0x2f3b36b370248463bc92,38,48),(0x967736c1a41242cf24ff,38,53),(0xdccda21e3fe39b8ebcdd,38,54),(0x7d7518992120b030cdc6,38,57),(0x2c3d9d177b6dd07f472e7,38,60),(0x189d3415f574fe53ce483,39,43),(0x1e15b86e2815a64ae4168,39,46),(0x5153c31d283e089808429,39,50),(0xaa6291afe818386a40a2,39,51),(0x25b94e0072b488b7ccae,39,53),(0x4345e9e3a25b7d5d44cfd,39,57),(0x4ea946953ebe2952f01d,39,58),(0xb425fdbf997a22e68980,39,60),(0x3e328a21828b29a1d7b6e,40,50),(0x1b0d57aa9a9e5cd56d5e,40,54),(0x1a46f887cce178111cefc,40,57),(0x17c8efe424507180a3682,41,46),(0x5b1869aafc538c613e2ce,41,53),(0x48c23b646bcd4c6c06043,41,60),(0x54adcd50e531103f5a5d,42,50),(0x345b039e6d42ac311a372,42,58),(0x185ce77439f4b0e8145e77,56,56),(0x2edbfa50bedf46d61e5bf2,59,59)]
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
theorem conclusion : AffineWireTree.Solves t16954 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16954

namespace W113Vega13.C00.N16956
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16956
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16956.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x24bc1,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013b020104]⟩,⟨2,71507,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013b02]⟩,⟨2,59798,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201330130012e020308]⟩,⟨2,39675,0x110101011002,[.raw 2 0x35ddd7f 12 0x12f02030401330130012e06]⟩,⟨2,92997,0x1100120111100,[.raw 2 0x17df55f 10 0x13b0224020b06013a02]⟩,⟨2,0x23c0f,0x1001120111000,[.raw 2 0x1f5f57f 12 0x13b013a0136022408012d02]⟩,⟨2,64390,0x120100111100,[.raw 2 0x37df55f 25 0x53b1939053605340f32052c0a240221021a060f1e15012b02]⟩,⟨2,77451,0x1120100111100,[.raw 2 0x17df55f 23 0xf39053614330a321430052c0221021a060f1913013a02]⟩,⟨2,29225,0x1001010121100,[.raw 2 0x1f7775f 8 0x13b02012f020104]⟩,⟨2,36766,0x11012000011,[.raw 2 0x3d77ff5 8 0x13a020133020204]⟩,⟨2,1385,0x110121000011,[.raw 2 0x35ddff5 10 0x13a0224020b06013b02]⟩,⟨2,0x20369,0x12011000011,[.raw 2 0x3df5ff5 23 0x13a0205390f360530052c0221021a02180211020e1413]⟩,⟨2,83665,0x1001010121110,[.raw 2 0x1f77757 8 0x13b020104012f02]⟩,⟨2,3213,0x110021000111,[.raw 2 0x35fdfd5 12 0x12d02013b013a0136022408]⟩,⟨2,11072,0x210011000111,[.raw 2 0x3df5fd5 6 0x12d02013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16956.length) := [(19767,0,0),(41224,0,1),(40695,0,2),(40964,0,3),(40025,0,4),(39696,0,5),(40407,0,6),(40829,0,7),(40849,0,8),(40945,0,9),(39825,0,10),(40900,0,11),(40474,0,12),(0x97a11,0,50),(0x1187f7,0,51),(19829,1,1),(39875,1,2),(0xe6aa8,1,3),(40494,1,4),(40405,1,5),(40025,1,6),(41033,1,7),(39865,1,8),(39818,1,9),(40697,1,10),(40482,1,11),(40289,1,12),(0x40617d,1,36),(59404,1,47),(19673,2,2),(40743,2,3),(40485,2,4),(40068,2,5),(40426,2,6),(41000,2,7),(40521,2,8),(40266,2,9),(40532,2,10),(40619,2,11),(39226,2,12),(19587,3,3),(40688,3,4),(40858,3,5),(40643,3,6),(38965,3,7),(40107,3,8),(40061,3,9),(40323,3,10),(40778,3,11),(40123,3,12),(0x536a4,3,26),(0x36c4f7,3,35),(0x55dd2d,3,36),(0x96f05,3,44),(0x32d393,3,45),(0x11b8ff,3,48),(0x4526d,3,57),(0x1914a5,3,59),(19984,4,4),(39914,4,5),(40868,4,6),(40623,4,7),(40351,4,8),(40406,4,9),(40541,4,10),(40714,4,11),(40724,4,12),(19802,5,5),(40949,5,6),(41044,5,7),(40745,5,8),(40659,5,9),(40458,5,10),(40711,5,11),(40075,5,12),(19632,6,6),(40658,6,7),(40534,6,8),(40588,6,9),(39904,6,10),(39559,6,11),(40601,6,12),(19343,7,7),(40098,7,8),(40155,7,9),(40362,7,10),(40495,7,11),(40476,7,12),(19900,8,8),(39904,8,9),(40876,8,10),(40061,8,11),(40881,8,12),(19949,9,9),(40883,9,10),(40162,9,11),(40564,9,12),(19918,10,10),(40041,10,11),(40280,10,12),(20195,11,11),(40753,11,12),(19338,12,12),(0x2e8ad,12,35),(0x5dbb4,15,51),(16919,16,31),(0x24612,16,46),(31976,16,53),(0x44d45,17,51),(0x3b884,18,50),(0x3cd95,18,57),(0x44cc9,19,51),(83449,20,57),(89789,22,51),(4686,23,57),(0x469b6,24,54),(26608,26,36),(0x70f12,26,51),(13585,28,36),(0x5bbb2,29,57),(0x3e684,32,36),(0x92191,32,51),(89649,33,36),(26828,33,51),(0x132034,34,36),(0x288931,35,48),(0xec4d8,35,53),(0x17f622,36,49),(0x24eb00,36,50),(5343,36,52),(0x45b700,36,54),(0x2d83e3,36,56),(0x227c66,36,59),(22421,39,46),(14468,39,57),(13063,40,57),(0x3a63f,43,50),(0xfa13a,44,46),(0x1ed3c,44,54),(0xf4c34,45,46),(0x7f4a7,45,48),(0x4b467,46,48),(0xfd329,46,50),(0x20ca72,46,59),(0x24f72,47,50),(0x28665,47,54),(0xe17fb,47,57),(0x7c5f2,47,58),(0x41622,48,51),(0x246a0,50,50),(0x12d88a,50,51),(0x1864ae,50,54),(0x10952c,50,58),(0x261f9,51,57),(0x2091da,52,54),(0x54f0c,53,59),(0x87556,54,57),(0x247074,54,59),(0x6d770,57,57),(0x10e82e,57,58),(0xb6830,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(797,![35,-40,-17,15,12,16,-19,18,-22,-22,15,-17,5]),(812,![26,27,6,21,6,-6,-14,3,-13,-13,-14,40,-1]),(513,![18,8,19,-32,8,23,1,-40,-14,-12,4,-4,13]),(886,![0,7,-9,-6,28,19,-40,-4,20,16,-30,-15,-26]),(155,![13,-4,-27,-17,4,-7,20,-9,2,-6,11,15,-40])]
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
theorem conclusion : AffineWireTree.Solves t16956 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16956

namespace W113Vega13.C00.N16957
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16957
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16957.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x55a34c1b38f8805e5b4c71a,0x21011000011,[.raw 2 0x3f75ff5 23 0x13a020f39053614330a321430052c0221021a060f1913]⟩,⟨2,0x40180aefe003310f846b4ae,0x12011000011,[.raw 2 0x3df5ff5 23 0x13a0205390f360530052c0221021a02180211020e1413]⟩,⟨2,0x590ba38ef7520d04e1f92a,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020139020404]⟩,⟨2,0xb3d743d7d159794bb660d2e,0x110201000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x79d6a3eb9085017cfab7cd0,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201330130012e020308]⟩,⟨2,0x21e1864e11492f8108da12e,0x110101011002,[.raw 2 0x35ddd7f 12 0x12f02030401330130012e06]⟩,⟨2,0x125931dce4a863de3112848,0x1102100111100,[.raw 2 0x17df55f 23 0x5390f360530052c0221021a02180211020e1413013a02]⟩,⟨2,0xdb132248c0b85980cec32e,0x11012001011,[.raw 2 0x3d77f75 12 0x13a02030401330130012c06]⟩,⟨2,0x539ea67b99125475f29ed38,0x120100111100,[.raw 2 0x37df55f 8 0x139020404012b02]⟩,⟨2,0x12ebb9ef9cd2aa60c76bb3c,0x20110101100,[.raw 2 0x3fd775f 12 0x13802013301320130020b08]⟩,⟨2,0x14b4dfea0ac899aba4de21c,0x100101110200,[.raw 2 0x37dd5ff 8 0x12c020130020304]⟩,⟨2,0x395a8f83bfe7621d745478e,0x1001210110100,[.raw 2 0x1f775df 29 0xa3b0a370536053305322d30282c012904192418020d5517013b020304]⟩,⟨2,0x341fe6866f8335a604171e8,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013902]⟩,⟨2,0x104aa33720eee0a3b1e9006,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13602012d02]⟩,⟨2,0x8bd2c0c2a8d0ffd2ee681a,0x110110200100,[.raw 2 0x35d7fdf 14 0x13702023301320130012e02030a]⟩,⟨2,0x3860f445d919d83773ce8d0,0x210011000111,[.raw 2 0x3df5fd5 6 0x12d02013602]⟩,⟨2,0x29c85d00981628d5859d466,0x110101210000,[.raw 2 0x35dddff 16 0x137013301320601330130012e020308]⟩,⟨2,0x2e98c316dde9004881c8a0,0x110100201100,[.raw 2 0x35dff5f 22 0x13902012a01290128012701261421141a461901af11]⟩,⟨2,0x2771350741b28f4dbb930c0,0x10120101100,[.raw 2 0x3ddf75f 10 0x1380201340133013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16957.length) := [(0x914c6ba02d68d1b521a8bec,3,33),(0x9a88a3a0be3be66d6faf80,13,18),(0x61caea370f51e0ae618ea30,13,31),(0x14c937a327e536d8f8b9866,13,54),(0x3fe58592d673f6cd09688ee,13,59),(0x4577d48006f22a8ed50a058,14,14),(0xcdb1daacf168149e547054,14,52),(0x3acf689d87a7bdc7415d592,15,47),(0x46b5a8a16132a18a10bf9f8,15,57),(0x3919fe9281737465dca460c,16,45),(0x2b5c59b97b3c16f56562232,16,47),(0xb1d7d1bcf9a872c293c016,16,53),(0x298d07f09fb973f512f4a8,17,39),(0x6b2070074ec56b08c6b1b9c,17,44),(0xe0f48beecdb7a3d44fcb352,17,51),(0x54b78f6327e83c8ea3459c,18,50),(0x2db6ae2a31bc409d46c656,18,52),(0x4dd48afe84e4340bf0db2c8,19,35),(0x84ccdcc1ecfe748ff7646ea,19,51),(0x3ece372909f4825d49924fc,20,45),(0xa6c92fd3fbdbe879f72bfac,20,51),(0x9fdd9d1ed497f1b30ac2704,21,59),(0x80880e28e7c622882b2deb0,22,45),(0x7c7d8841b99aa129a6e1aee,22,51),(0x20537f43c7c139432f2c2b6,23,50),(0x1559f3852cc215e9cec3718,24,35),(0x13bed4bbb2fcb9b623532fe,24,38),(0x1753489c734957e096a9dc,24,39),(0x8f8188f4d159db78ab3f2,24,44),(0x9b2955abe93d078c6d07bb4,24,49),(0x587f4a36eefc640b1d0fdb8,24,55),(0x1007594ed3b75862eff55f4c,24,57),(0x50bd6a4d03656df800e5d3c,25,50),(0x3ae6ab20bf43c4a5f8597ec,25,57),(0x3790f38db9e858003be56e4,25,59),(0x3cf067b100d669fb5c88540,26,26),(0x185387f78104f41ef6014968,26,35),(0xa3a08f515a2907ea816e37c,26,45),(0xe12f6b0a7e4e73e68787eee,26,51),(0x697ae4c6e4886f241a3602e,26,52),(0x1b7b301963f394ee2c12610,26,57),(0x1f00a627624727a93b11452,29,45),(0x569f48d754b768303d4087e,29,51),(0x9fbb54db7f284d4d7d3e74c,29,52),(0xa9a49ab69ef7ac83cb98602,30,57),(0x35719b50045cdccad15582c,31,48),(0x1ae374ad8eb490c9529c7fe2,31,57),(0xdf7993f9386de82b2eab774,32,51),(0x18fa9b4f1456165b3d621080,32,59),(0xbbd345c98f434825d6773c,33,33),(0x139f60e9be50e919aa3e1be2,33,51),(0x6dfea0f51659a3fa0ec45da,33,52),(0x1a71cde32a6bd707fa795340,33,59),(0x6a77e6fb123a2d8411761dc,35,53),(0x100969cf473268a04b38bbf,38,54),(0x2211e3838af3e59ae6de1e,39,44),(0x16e53564160748a489c4a4e,39,48),(0x181a0290dc58e3f28d1968c,39,50),(0x267aa0d54cc8712d523dd2,39,53),(0xe19849c3af1b332e4f7ed4,39,58),(0x7da3f890f7b96e2fd007a6,40,47),(0x2a23e12533b26e7bcab217,40,58),(0xbe05e0549c1b4f506519b,40,59),(0x1b4402151aca419e0150c51,41,59),(0x3c8dc0ad66267a0113066,42,57),(0xf262460f93cc48597142ee6,44,44),(0x51e534971092fa9c949328e,45,54),(0x2e627a6f583aed6aa3a183a9,50,53),(0x11866265e6c29cac1d6e103a,50,59),(0xad552b19e15b8316823e850,52,52),(0x60933930fcf5c2024f29487,52,54),(0x6b1b014dc07acc3702b82de,55,56),(0x5a511f403cada70f38dc85a,56,56)]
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
theorem conclusion : AffineWireTree.Solves t16957 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16957

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve16957 : AffineWireTree.Solves t16957 goal := N16957.conclusion
theorem solve16956 : AffineWireTree.Solves t16956 goal := N16956.conclusion
theorem solve16955 : AffineWireTree.Solves t16955 goal := AffineWireTree.combine t16955 l16955 goal solve16956 solve16957
theorem solve16954 : AffineWireTree.Solves t16954 goal := N16954.conclusion
theorem solve16953 : AffineWireTree.Solves t16953 goal := N16953.conclusion
theorem solve16952 : AffineWireTree.Solves t16952 goal := N16952.conclusion
theorem solve16951 : AffineWireTree.Solves t16951 goal := N16951.conclusion
theorem solve16950 : AffineWireTree.Solves t16950 goal := AffineWireTree.combine t16950 l16950 goal solve16951 solve16952
theorem solve16949 : AffineWireTree.Solves t16949 goal := AffineWireTree.combine t16949 l16949 goal solve16950 solve16953
theorem solve16948 : AffineWireTree.Solves t16948 goal := N16948.conclusion
theorem solve16947 : AffineWireTree.Solves t16947 goal := AffineWireTree.combine t16947 l16947 goal solve16948 solve16949
theorem solve16946 : AffineWireTree.Solves t16946 goal := N16946.conclusion
theorem solve16945 : AffineWireTree.Solves t16945 goal := AffineWireTree.combine t16945 l16945 goal solve16946 solve16947
theorem solve16944 : AffineWireTree.Solves t16944 goal := AffineWireTree.combine t16944 l16944 goal solve16945 solve16954
theorem solve16943 : AffineWireTree.Solves t16943 goal := N16943.conclusion
theorem solve16942 : AffineWireTree.Solves t16942 goal := N16942.conclusion
theorem solve16941 : AffineWireTree.Solves t16941 goal := N16941.conclusion
theorem solve16940 : AffineWireTree.Solves t16940 goal := N16940.conclusion
theorem solve16939 : AffineWireTree.Solves t16939 goal := AffineWireTree.combine t16939 l16939 goal solve16940 solve16941
theorem solve16938 : AffineWireTree.Solves t16938 goal := AffineWireTree.combine t16938 l16938 goal solve16939 solve16942
theorem solve16937 : AffineWireTree.Solves t16937 goal := AffineWireTree.combine t16937 l16937 goal solve16938 solve16943
theorem solve16936 : AffineWireTree.Solves t16936 goal := N16936.conclusion
theorem solve16935 : AffineWireTree.Solves t16935 goal := AffineWireTree.combine t16935 l16935 goal solve16936 solve16937
theorem solve16934 : AffineWireTree.Solves t16934 goal := AffineWireTree.combine t16934 l16934 goal solve16935 solve16944
theorem solve16933 : AffineWireTree.Solves t16933 goal := AffineWireTree.combine t16933 l16933 goal solve16934 solve16955
theorem solve16932 : AffineWireTree.Solves t16932 goal := N16932.conclusion
theorem solve16931 : AffineWireTree.Solves t16931 goal := N16931.conclusion
theorem solve16930 : AffineWireTree.Solves t16930 goal := N16930.conclusion
theorem solve16929 : AffineWireTree.Solves t16929 goal := N16929.conclusion
theorem solve16928 : AffineWireTree.Solves t16928 goal := AffineWireTree.combine t16928 l16928 goal solve16929 solve16930
theorem solve16927 : AffineWireTree.Solves t16927 goal := N16927.conclusion
theorem solve16926 : AffineWireTree.Solves t16926 goal := N16926.conclusion
theorem solve16925 : AffineWireTree.Solves t16925 goal := AffineWireTree.combine t16925 l16925 goal solve16926 solve16927
theorem solve16924 : AffineWireTree.Solves t16924 goal := AffineWireTree.combine t16924 l16924 goal solve16925 solve16928
theorem solve16923 : AffineWireTree.Solves t16923 goal := N16923.conclusion
theorem solve16922 : AffineWireTree.Solves t16922 goal := AffineWireTree.combine t16922 l16922 goal solve16923 solve16924
theorem solve16921 : AffineWireTree.Solves t16921 goal := AffineWireTree.combine t16921 l16921 goal solve16922 solve16931
theorem solve16920 : AffineWireTree.Solves t16920 goal := AffineWireTree.combine t16920 l16920 goal solve16921 solve16932
theorem solve16919 : AffineWireTree.Solves t16919 goal := N16919.conclusion
theorem solve16918 : AffineWireTree.Solves t16918 goal := N16918.conclusion
theorem solve16917 : AffineWireTree.Solves t16917 goal := AffineWireTree.combine t16917 l16917 goal solve16918 solve16919
theorem solve16916 : AffineWireTree.Solves t16916 goal := AffineWireTree.combine t16916 l16916 goal solve16917 solve16920
theorem solve16915 : AffineWireTree.Solves t16915 goal := N16915.conclusion
theorem solve16914 : AffineWireTree.Solves t16914 goal := N16914.conclusion
theorem solve16913 : AffineWireTree.Solves t16913 goal := N16913.conclusion
theorem solve16912 : AffineWireTree.Solves t16912 goal := N16912.conclusion
theorem solve16911 : AffineWireTree.Solves t16911 goal := AffineWireTree.combine t16911 l16911 goal solve16912 solve16913
theorem solve16910 : AffineWireTree.Solves t16910 goal := AffineWireTree.combine t16910 l16910 goal solve16911 solve16914
theorem solve16909 : AffineWireTree.Solves t16909 goal := AffineWireTree.combine t16909 l16909 goal solve16910 solve16915
theorem solve16908 : AffineWireTree.Solves t16908 goal := AffineWireTree.combine t16908 l16908 goal solve16909 solve16916
theorem solve16907 : AffineWireTree.Solves t16907 goal := AffineWireTree.combine t16907 l16907 goal solve16908 solve16933
theorem solve16906 : AffineWireTree.Solves t16906 goal := N16906.conclusion
theorem solve16905 : AffineWireTree.Solves t16905 goal := N16905.conclusion
theorem solve16904 : AffineWireTree.Solves t16904 goal := N16904.conclusion
theorem solve16903 : AffineWireTree.Solves t16903 goal := AffineWireTree.combine t16903 l16903 goal solve16904 solve16905
theorem solve16902 : AffineWireTree.Solves t16902 goal := N16902.conclusion
theorem solve16901 : AffineWireTree.Solves t16901 goal := AffineWireTree.combine t16901 l16901 goal solve16902 solve16903
theorem solve16900 : AffineWireTree.Solves t16900 goal := AffineWireTree.combine t16900 l16900 goal solve16901 solve16906
theorem solve16899 : AffineWireTree.Solves t16899 goal := AffineWireTree.combine t16899 l16899 goal solve16900 solve16907
theorem solve16898 : AffineWireTree.Solves t16898 goal := N16898.conclusion
theorem solve16897 : AffineWireTree.Solves t16897 goal := N16897.conclusion
theorem solve16896 : AffineWireTree.Solves t16896 goal := AffineWireTree.combine t16896 l16896 goal solve16897 solve16898
theorem solve16895 : AffineWireTree.Solves t16895 goal := N16895.conclusion
theorem solve16894 : AffineWireTree.Solves t16894 goal := AffineWireTree.combine t16894 l16894 goal solve16895 solve16896
theorem solve16893 : AffineWireTree.Solves t16893 goal := N16893.conclusion
theorem solve16892 : AffineWireTree.Solves t16892 goal := N16892.conclusion
theorem solve16891 : AffineWireTree.Solves t16891 goal := AffineWireTree.combine t16891 l16891 goal solve16892 solve16893
theorem solve16890 : AffineWireTree.Solves t16890 goal := AffineWireTree.combine t16890 l16890 goal solve16891 solve16894
theorem solve16889 : AffineWireTree.Solves t16889 goal := N16889.conclusion
theorem solve16888 : AffineWireTree.Solves t16888 goal := AffineWireTree.combine t16888 l16888 goal solve16889 solve16890
theorem solve16887 : AffineWireTree.Solves t16887 goal := AffineWireTree.combine t16887 l16887 goal solve16888 solve16899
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
    have v16887 : Valid t16887 x := by
      refine push_valid 38 t16831 ⟨negLinear l16831, true⟩ x v16831 ?_
      change 0 < evalLinear (negLinear l16831) x
      rw [evalLinear_neg, e16831]
      exact neg_pos.mpr (hneg 1223 (by decide))
    exact solve16887 x (fun j => hw.nonneg _) (weights_mass w hw) v16887
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := W113Vega13.PhysicalCase.solution
