import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
def t18341 := AffineClosure.positive t18340 l18340
def l18341 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t18342 := AffineClosure.positive t18341 l18341
def l18342 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t18343 := AffineClosure.positive t18342 l18342
def l18343 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t18344 := AffineClosure.positive t18343 l18343
def l18344 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t18345 := AffineClosure.positive t18344 l18344
def l18345 : Linear 13 := ![-1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t18346 := AffineClosure.positive t18345 l18345
def l18346 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,-1]
def t18347 := AffineClosure.positive t18346 l18346
def l18347 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t18348 := AffineClosure.positive t18347 l18347
def t18349 := AffineClosure.negative t18347 l18347
def t18350 := AffineClosure.negative t18346 l18346
def t18351 := AffineClosure.negative t18345 l18345
def l18351 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t18352 := AffineClosure.positive t18351 l18351
def t18353 := AffineClosure.negative t18351 l18351
def l18353 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t18354 := AffineClosure.positive t18353 l18353
def t18355 := AffineClosure.negative t18353 l18353
def t18356 := AffineClosure.negative t18344 l18344
def l18356 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t18357 := AffineClosure.positive t18356 l18356
def l18357 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t18358 := AffineClosure.positive t18357 l18357
def t18359 := AffineClosure.negative t18357 l18357
def t18360 := AffineClosure.negative t18356 l18356
def l18360 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t18361 := AffineClosure.positive t18360 l18360
def t18362 := AffineClosure.negative t18360 l18360
def t18363 := AffineClosure.negative t18343 l18343
def t18364 := AffineClosure.negative t18342 l18342
def l18364 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,-1]
def t18365 := AffineClosure.positive t18364 l18364
def t18366 := AffineClosure.negative t18364 l18364
def l18366 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t18367 := AffineClosure.positive t18366 l18366
def t18368 := AffineClosure.negative t18366 l18366
def l18368 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t18369 := AffineClosure.positive t18368 l18368
def l18369 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t18370 := AffineClosure.positive t18369 l18369
def l18370 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t18371 := AffineClosure.positive t18370 l18370
def t18372 := AffineClosure.negative t18370 l18370
def l18372 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t18373 := AffineClosure.positive t18372 l18372
def t18374 := AffineClosure.negative t18372 l18372
def t18375 := AffineClosure.negative t18369 l18369
def t18376 := AffineClosure.negative t18368 l18368
end W113Vega13.C00

namespace W113Vega13.C00.N18348
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18348
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18348.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,72785,0x11012000011,[.raw 2 0x3d77ff5 10 0x1340201350131012c06]⟩,⟨2,65776,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,89119,0x11021000011,[.raw 2 0x3d7dff5 34 0x13402193a02c53501af3201af2c0429012864243222018c18140d320c320b02f719]⟩,⟨2,58524,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,2384,0x11012000111,[.raw 2 0x3d77fd5 10 0x1340202040132020c04]⟩,⟨2,63776,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,78918,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13a020c040132020a020006]⟩,⟨2,0x20c4b,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013202]⟩,⟨2,53641,0x1100120111100,[.raw 2 0x17df55f 34 0x193a02c53501af3201af2c0429012864243222018c18140d320c320b02f719013402]⟩,⟨2,0x19f2e,0x110101011021,[.raw 2 0x35ddd7d 12 0x1300224020306013a020c04]⟩,⟨2,43579,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,43839,0x110101211001,[.raw 2 0x35ddd7d 12 0x132020a020006013a020c04]⟩,⟨2,9983,0x111001020011,[.raw 2 0x357dff5 8 0x130020137020c04]⟩,⟨2,0x1a448,0x1000110121100,[.raw 2 0x1fd775f 8 0x137020c04013002]⟩,⟨2,47676,0x110010002111,[.raw 2 0x35f7fd5 6 0x13802013102]⟩,⟨2,21902,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18348.length) := [(34954,0,0),(69583,0,1),(69341,0,2),(69449,0,3),(70117,0,4),(69304,0,5),(69390,0,6),(69952,0,7),(69455,0,8),(69244,0,9),(69488,0,10),(69481,0,11),(69535,0,12),(0x39581,0,13),(0x7d3db,0,25),(0x29681b,0,34),(52029,0,40),(0x13f1c8,0,53),(0xe2dbd,0,57),(34757,1,1),(69459,1,2),(69655,1,3),(69649,1,4),(69532,1,5),(69408,1,6),(69744,1,7),(69529,1,8),(69492,1,9),(69566,1,10),(69469,1,11),(69521,1,12),(34796,2,2),(69843,2,3),(69195,2,4),(69721,2,5),(69589,2,6),(69377,2,7),(69614,2,8),(69701,2,9),(69703,2,10),(69557,2,11),(69562,2,12),(0x2728fc,2,56),(0x2571ad,2,57),(34807,3,3),(69136,3,4),(69515,3,5),(69817,3,6),(69114,3,7),(69724,3,8),(69504,3,9),(69785,3,10),(69923,3,11),(69575,3,12),(35334,4,4),(69201,4,5),(69261,4,6),(70334,4,7),(69283,4,8),(69245,4,9),(69197,4,10),(69201,4,11),(69568,4,12),(34898,5,5),(69690,5,6),(69272,5,7),(69593,5,8),(69860,5,9),(69528,5,10),(69566,5,11),(69574,5,12),(34795,6,6),(69444,6,7),(69646,6,8),(69611,6,9),(69704,6,10),(69655,6,11),(69563,6,12),(34950,7,7),(69440,7,8),(69349,7,9),(69280,7,10),(69398,7,11),(69550,7,12),(34802,8,8),(69592,8,9),(69696,8,10),(69664,8,11),(69601,8,12),(34982,9,9),(69451,9,10),(69489,9,11),(69563,9,12),(34913,10,10),(69835,10,11),(69538,10,12),(0x87c640,10,36),(0x31b559,10,56),(34878,11,11),(69562,11,12),(0x38020c,12,12),(0x2910d,12,25),(0x549f7,12,46),(0x82614,12,48),(0x21190,12,51),(0x306626,12,58),(0xffa62,12,59),(0x1f0ad,13,59),(0x5e268,14,34),(0x3108b,14,35),(44602,17,34),(0x242ab,18,24),(10516,18,29),(95822,18,34),(3233,18,40),(0x6e963,18,48),(15228,22,44),(10632,24,24),(0x4c687,24,34),(0x74427,24,36),(0x458fd,24,50),(0x1bd1e,24,51),(0x23f95,24,56),(0x38e97,24,58),(0x332df,25,54),(0x2f753,25,59),(69646,26,54),(51297,29,29),(52019,29,36),(0x208da,29,50),(0x1dbb8,29,51),(0x240bf,29,56),(0x1b4f1,32,36),(0x1dbd8,32,50),(77072,32,58),(0x730fd,34,46),(0x12bf89,34,52),(0xfbf2c,34,56),(0x91016,35,58),(92874,35,59),(0x3cb364,36,44),(0x103ee7,36,48),(0xf536f,36,52),(0x1f126f,36,54),(0x10ef56,36,55),(0x3cf79e,36,59),(801,43,43),(0xa9722,43,57),(0x66c79,44,59),(0x792d4,46,57),(26075,49,57),(0x59f31,50,59),(0x5ea95,51,54),(0x105af6,52,52),(0x147931,53,59),(0x57128,54,56),(0x29060,54,58),(0x7aa9e,55,59),(0x5d8a5,57,59),(0xa4232,58,58),(0x7b319,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(52453,![2,-3,3,-2,0,4,3,0,-3,-3,4,-4,0]),(689,![20,4,-13,-16,40,-13,-11,26,-9,-12,-13,-12,0]),(1410,![9,26,24,-40,3,-12,19,-24,2,-4,-6,17,0]),(9,![16,1,-1,25,1,-26,4,0,10,-40,27,26,0])]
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
theorem conclusion : AffineWireTree.Solves t18348 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18348

namespace W113Vega13.C00.N18349
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18349
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18349.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x358a0a10f8f8,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0x1e948a2a4ccac,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0xf2f1815f39b6,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x48bd7e87b51a,0x210010001111,[.raw 2 0x3df7f55 25 0x13802283b14390f361422061d06180215081208111e0c3715]⟩,⟨2,0x90b477037a7c,0x11021000011,[.raw 2 0x3d7dff5 29 0x134022d3b2335061f061a12180213021202110210080f020e020d3c19]⟩,⟨2,0x193635a797d8a,0x11012000011,[.raw 2 0x3d77ff5 10 0x1340201350131012c06]⟩,⟨2,0x193e37d03100,0x1210010001111,[.raw 2 0x1df7f55 8 0x13502013b020904]⟩,⟨2,0xfb563ed67644,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1d2a705b021da,0x110101011021,[.raw 2 0x35ddd7d 12 0x1300224020306013a020c04]⟩,⟨2,0x6281ecb11db8,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13602013202]⟩,⟨2,0x193f8c275cba,0x1011010201110,[.raw 2 0x1d77f57 21 0x53905300a2f022004160214020f140f013b020004]⟩,⟨2,0xab591b68f046,0x1011010200110,[.raw 2 0x1d77fd7 12 0x13902220202060132020004]⟩,⟨2,0x13f0ca1589234,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013202]⟩,⟨2,0x11b470461d976,0x1100120111100,[.raw 2 0x17df55f 29 0x2d3b2335061f061a12180213021202110210080f020e020d3c19013402]⟩,⟨2,0xa4b12832d24,0x1001120111100,[.raw 2 0x1f5f55f 26 0x12a01290128012701261421141a461801af11013b0138012b06]⟩,⟨2,0x4aac66f25d2e,0x100101211100,[.raw 2 0x37ddd5f 10 0x12c020304012b022204]⟩,⟨2,0x11784970b05ca,0x110010002111,[.raw 2 0x35f7fd5 6 0x13802013102]⟩,⟨2,0xf1c7fb4a6d30,0x111001020011,[.raw 2 0x357dff5 8 0x130020137020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18349.length) := [(0x6b95145e930620,0,4),(0x1ad2a0d3cc54,0,10),(0x1b57e23c5de4cc,0,36),(0xbf240609b5c1e,0,43),(0x1c81be4030700e,0,48),(0x2d2d0404ce338c,0,53),(0xc09e2dddbaa6c,0,57),(0x6319fbfcaba20,0,59),(0x316205b3c2744,2,32),(0x1ecb2160c13b88,2,35),(0x660bc8159dc840,2,36),(0x1989bfd2f92c72,2,57),(0x8a97ca60ffe220,10,36),(0xac48d964be3f6,10,43),(0x1d04525c86b1c,10,52),(0x2b0cc986f8b9fc,10,56),(0x41fd5c1396c54,12,26),(0x1b6e90ea6d78c,14,22),(0x5a4a29826f3c,14,33),(0x5f1700636bfb0,14,34),(0x50b02f4ea1a76,14,58),(0x34d0fb60fa06c,18,24),(0x224f930a9678,18,48),(0x466602775d162,18,49),(0x2aea9aec7a2,18,58),(0x1db80b9df7890,22,32),(0x224f930a9678,22,35),(0x52d6345395cee,22,57),(0x72b9a9ffb1e74,22,58),(0x62f778c83b2c8,24,29),(0x553d52cec1008,24,36),(0x216c858ea54,24,40),(0x2bb125ffb5340,24,51),(0x94ed3c2d2c970,24,53),(0x111389afe3834,24,56),(0x200ebe1dbdd4e,24,57),(0xcdbcff6664b18,24,59),(0x5829759d48d2,26,54),(0x1f02922bba2d2,28,56),(0x1b52e348397dc,29,29),(0x6dd95fb8d7730,29,36),(0x37ff2c74c06d4,29,51),(0xc451554949174,29,56),(0x4422e0109af86,29,57),(0x5dd7ac0ae61ea,29,59),(0x2b376420f3c0,32,33),(0x5a475aac4a8,33,40),(0xcfe2ec6b17e2,33,56),(0x882c8d3b97cc,33,57),(0x6e18acc4f39ec,33,59),(0x1287e2611f11a6,36,52),(0x2bd7d21ea360a8,36,54),(0x132022c124bb22,43,43),(0x902f374d9cf06,43,48),(0x34085721b3330,43,52),(0x6be13382f5e3,48,52),(0xc0507c4d70c35,49,56),(0x38105b884c145,49,59),(0x153a64e115b65d,51,54),(0x1df7364a9101a,52,52),(0xf24fa38cdd96,52,54),(0x15fb863c1be1ca,52,59),(0x1df0c70f9bca0,53,53),(0x1210ee14acb055,53,56),(0xba38f15322875,54,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1c1522aac8818,![3,-1,-1,2,-1,2,-2,3,-1,1,-1,-4,0]),(0x7757f1212506c,![2,1,-1,-3,0,-1,2,-3,0,0,1,4,0]),(0x1b09c759df594,![3,-1,-1,-1,-2,4,-4,2,-2,3,-1,-2,0])]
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
theorem conclusion : AffineWireTree.Solves t18349 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18349

namespace W113Vega13.C00.N18350
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18350
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18350.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xc64e1d1e37b10,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12e020c020a06013202]⟩,⟨2,0x2b4c1cee8d11a,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0x39acec56856d4,0x1100120111100,[.raw 2 0x17df55f 21 0xa350532052c0a2402190618020f140b1411013402]⟩,⟨2,0x3c95732dea9e4,0x11012000011,[.raw 2 0x3d77ff5 10 0x1340201350131012c06]⟩,⟨2,0x29b39fd85ffc0,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201380131012c06]⟩,⟨2,0x120b0d421d31e,0x11021000011,[.raw 2 0x3d7dff5 21 0x134020a350532052c0a2402190618020f140b1411]⟩,⟨2,0x50a332eed4c72,0x1000120111100,[.raw 2 0x1fdf55f 10 0x137020c040134020b04]⟩,⟨2,0x7fc602f149c16,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x1b9f11964332e,0x110020001111,[.raw 2 0x35fff55 30 0x1380201e139193201c82c022a042904286424141d28196e18321703c217]⟩,⟨2,0x440e958eb2e0a,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x579dd11682610,0x110101211000,[.raw 2 0x35ddd7f 25 0x53a053905340f320a220420021d0216020f1413012e020c04]⟩,⟨2,0x6be9f1fb8398,0x100102111100,[.raw 2 0x37df55f 10 0x1380131012c06012b02]⟩,⟨2,0x2594e924da8da,0x111001020011,[.raw 2 0x357dff5 8 0x130020137020c04]⟩,⟨2,0x25fcfbfb38eaa,0x1000110121100,[.raw 2 0x1fd775f 8 0x137020c04013002]⟩,⟨2,0x34d8d8dffb1ce,0x110010002111,[.raw 2 0x35f7fd5 6 0x13802013102]⟩,⟨2,0x5b4d7a6179ea,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18350.length) := [(0x376f5b5dcadffa,0,50),(0x806359244f58d8,2,34),(0x4bb180c00ba9e4,2,35),(0x18ba71835ccf3b8,2,36),(0x1c16af38a70002,2,47),(0x16e2cc78ddaaa2,2,50),(0x8f54e879fe2b62,2,56),(0x10e850ad0a0d560,2,57),(0xe9daa57fc93f30,10,36),(0x6e2be6e47d2c50,10,56),(0xf6e370b8372c20,12,12),(0x2b4d3cfd6ccac0,12,26),(0x28bafa38d2f97c,12,33),(0x3441e7da9e6ac,14,26),(0x40999c674a520,14,29),(0x14cdc61188d10,16,46),(0x32d028b2e3098,17,35),(0xac949964ecac,18,18),(0x69e531553a448,18,24),(0xaa22191b76024,18,46),(0x71d621684378e,18,48),(0x3719d0ec252c0,18,52),(0x19141c3db78226,18,58),(0x1b3a4c0ad8a24,22,22),(0xae894d6572124,22,35),(0x19c67d8cc8bb28,22,36),(0x153b8c001c282a,22,46),(0x1cf4c05969dc5c,22,56),(0xe6dbbe30b787a,22,57),(0x1a91ff524f830,24,24),(0x2e610823214e30,24,36),(0x4b3e8368c7aea,24,47),(0x2fd6ac84ed43ba,24,50),(0x6df06b026462e,24,51),(0x4774a19b86706,24,56),(0x28d56b717e2a4,25,46),(0x380fbc306fb88,25,58),(0x1050a7abbf7cce,26,54),(0xb41fc5ddef5c,26,58),(0x4f9e7b0b48220,29,29),(0x2b7803e9f1526c,29,36),(0x1d1e29b484cb0,29,44),(0xc7e7c6662f6d4,29,46),(0x19bb790e6bfc4,29,51),(0xc356df6b22f28,29,56),(0x188118ec533c4,31,34),(0x53c720a7938298,32,36),(0x18b61c5d4d2c7a,33,44),(0x6996bcc36dcc36,34,46),(0x7b2a33fca5070a,34,52),(0x67ea4455deb458,34,58),(0x658ab046c8e38,36,48),(0x13a4c1e884e600,36,52),(0xbf516a23926a14,36,54),(0x391e0327d0fff8,36,56),(0x4adf02f028fc4a,36,57),(0x69a614679e17,40,46),(0x1edb9003522efb,43,57),(0x21dd9f30f7eb7a,46,51),(0x21dfa2e017e367,46,53),(0x59e4231ca88a81,46,57),(0x1bb07f0277c93,47,58),(0x2ec64ccebf6741,48,58),(0x390cb6bf994e8e,50,52),(0x417dee9f218070,50,58),(0x130c45f12ce1eb,51,54),(0x6e9ecaee4a512,52,52),(0x2cb4698f667126,52,56),(0x5e492fe6f548a9,52,57),(0x81e968694bd29,54,56),(0x11deb0d9449493,56,56),(0x6fee78f85a9563,56,58),(0x9bba882c20fd4f,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x32c558236471c,![0,4,-3,0,2,-2,-3,0,0,2,-4,3,1]),(0x1376d4ae9b7438,![4,0,-1,-1,2,-1,-1,1,2,-1,0,-3,1])]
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
theorem conclusion : AffineWireTree.Solves t18350 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18350

namespace W113Vega13.C00.N18352
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18352
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18352.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x221cc,0x11021000011,[.raw 2 0x3d7dff5 21 0x134020a350532052c0a2402190618020f140b1411]⟩,⟨2,37725,0x11012000011,[.raw 2 0x3d77ff5 10 0x1340201350131012c06]⟩,⟨2,0x1e840,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201380131012c06]⟩,⟨2,70455,0x1100120111100,[.raw 2 0x17df55f 21 0xa350532052c0a2402190618020f140b1411013402]⟩,⟨2,42221,0x1100102111100,[.raw 2 0x17df55f 10 0x1350131012c06013402]⟩,⟨2,97783,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x1bdc5,0x1000110121100,[.raw 2 0x1fd775f 8 0x137020c04013002]⟩,⟨2,63286,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13a02013202]⟩,⟨2,42,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12e020c020a06013202]⟩,⟨2,84831,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩,⟨2,0x2596b,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,6303,0x110010002111,[.raw 2 0x35f7fd5 6 0x13802013102]⟩,⟨2,64557,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18352.length) := [(7578,0,0),(15289,0,1),(15274,0,2),(15198,0,3),(15492,0,4),(15440,0,5),(15373,0,6),(15633,0,7),(14981,0,8),(15123,0,9),(15333,0,10),(15209,0,11),(15297,0,12),(0x3d214,0,36),(7646,1,1),(15312,1,2),(15342,1,3),(15392,1,4),(15551,1,5),(15291,1,6),(15409,1,7),(15033,1,8),(15327,1,9),(15214,1,10),(15304,1,11),(15447,1,12),(7874,2,2),(15839,2,3),(14831,2,4),(15600,2,5),(15312,2,6),(14821,2,7),(15419,2,8),(15383,2,9),(15394,2,10),(15363,2,11),(15604,2,12),(0x4f17ea,2,36),(7841,3,3),(14844,3,4),(15079,3,5),(15260,3,6),(15238,3,7),(15826,3,8),(14772,3,9),(15716,3,10),(15365,3,11),(15385,3,12),(8060,4,4),(14631,4,5),(14950,4,6),(16170,4,7),(15446,4,8),(14860,4,9),(15180,4,10),(15441,4,11),(15101,4,12),(7154,5,5),(15463,5,6),(15326,5,7),(16416,5,8),(14902,5,9),(16175,5,10),(15320,5,11),(14785,5,12),(7842,6,6),(14754,6,7),(15380,6,8),(15880,6,9),(15439,6,10),(15195,6,11),(15126,6,12),(7816,7,7),(14996,7,8),(15562,7,9),(14525,7,10),(15662,7,11),(15631,7,12),(7191,8,8),(15588,8,9),(14793,8,10),(15224,8,11),(15863,8,12),(7542,9,9),(16105,9,10),(14922,9,11),(14705,9,12),(7414,10,10),(15366,10,11),(15679,10,12),(0x783654,10,36),(11423,10,46),(0x2894ca,10,56),(7627,11,11),(15422,11,12),(7639,12,12),(0x15fa24,12,26),(0x468f4,12,29),(0xb03c0,12,49),(0x235766,12,58),(21884,13,57),(0x1c9e9,14,34),(65887,14,58),(14418,16,57),(37829,18,24),(0x18afe,18,34),(0x42633,18,48),(99092,18,55),(66939,20,56),(71737,22,47),(0x5e87d,23,34),(0x71b28,24,34),(0x7f191,24,36),(0x2c045,24,47),(0x1d80c,24,56),(14368,25,29),(0x271bd,25,52),(82098,29,29),(24342,29,36),(0x2681b,29,44),(32442,29,50),(5764,29,51),(0x227b8,32,36),(0x58b05,32,50),(0x222f9,32,56),(0x47e4b,34,35),(0x11248f,34,44),(0x7433e,34,46),(0x5af2b,34,47),(0xc6e72,34,50),(0x70aab,34,53),(45891,34,56),(27483,35,46),(0x3a68e,35,47),(0xfae3c,35,58),(0x1033e8,36,44),(0x176fc4,36,48),(0x108fcb,36,52),(0x7906e,36,54),(0x5f366,36,57),(14799,42,47),(7721,42,49),(0x29110,43,46),(0x7948e,43,52),(0xa8614,43,58),(67334,44,56),(0x1f2cf,46,47),(28266,46,52),(0x85f69,46,55),(0x16c3bf,46,58),(45487,47,56),(0x57f51,47,57),(0x76a38,49,50),(0x5e80c,50,57),(0x2451c6,50,58),(0x2304b,51,54),(0x3797d,52,52),(0x3d3e4,53,55),(0xb8d6c,53,58),(0x933b5,54,56),(0x4cb71,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(552,![17,6,-27,-14,40,-21,-26,26,1,0,-24,14,2]),(16728,![2,-4,-2,1,1,2,0,3,-2,-3,3,-3,1]),(652,![8,2,-16,-8,10,-11,27,-27,-9,-23,22,40,18]),(920,![3,-4,-27,-30,5,12,26,-12,-23,40,-5,-12,-19]),(515,![40,14,-31,-8,34,-36,-37,0,27,26,-33,29,4]),(7991,![4,2,0,-4,1,1,1,-1,-1,-3,0,-1,1]),(49814,![1,-2,-4,2,0,1,-2,4,0,-1,2,-4,3]),(395,![1,8,11,-8,-14,-40,-2,18,38,-32,31,-1,-16])]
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
theorem conclusion : AffineWireTree.Solves t18352 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18352

namespace W113Vega13.C00.N18354
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18354
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18354.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x173112463c293c58c,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xdbe1c808dfe26b76,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x210b004336a385fc,0x11021000011,[.raw 2 0x3d7dff5 29 0x13402053b2d3a1e35061f081a1018021202110410080f020e020d3c19]⟩,⟨2,0xe1d8f09257aff72,0x1011021000011,[.raw 2 0x1d7dff5 17 0x12b020a3a05390a38021e0618020d0f0d]⟩,⟨2,0xcada6a3bf30183ec,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1630c48e3570587e,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x4ee19291e2e67a2,0x110101210001,[.raw 2 0x35dddfd 10 0x13a020a020006012f02]⟩,⟨2,0x1ed246abb296064a,0x1010200111,[.raw 2 0x3f77fd5 10 0x12e020132020c020a06]⟩,⟨2,0x231672a1deb3b88e,0x1001010200111,[.raw 2 0x1f77fd5 10 0x12e020c040132020a04]⟩,⟨2,0x1bd8400e385c870,0x11010201011,[.raw 2 0x3d77f75 12 0x1340222020306012c020c04]⟩,⟨2,0x7fa177d90212a242,0x1100120111100,[.raw 2 0x17df55f 29 0x53b2d3a1e35061f081a1018021202110410080f020e020d3c19013402]⟩,⟨2,0x2a64b64d8f6742b2,0x100101211100,[.raw 2 0x37ddd5f 10 0x12c020304012b022204]⟩,⟨2,0x1de3c708a6a24708,0x1000110121100,[.raw 2 0x1fd775f 8 0x137020c04013002]⟩,⟨2,0x1daa8dcb3ef0ea50,0x100101211000,[.raw 2 0x37ddd7f 10 0x13202012b0222020206]⟩,⟨2,0x1747340c5881f4fc,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩,⟨2,0xb41e23377c5bc2,0x1100101211000,[.raw 2 0x17ddd7f 10 0x132020c04012e020a04]⟩,⟨2,0xced42826a8ef76be,0x111001020011,[.raw 2 0x357dff5 8 0x130020137020c04]⟩,⟨2,0x2f72639b528f3bb2,0x201101110000,[.raw 2 0x3f5d5ff 8 0x13a020904013502]⟩,⟨2,0x7d4ca3a4c97df12,0x100101210001,[.raw 2 0x37dddfd 10 0x13a020004012f020a04]⟩,⟨2,0x6cd84aa387a26ba,0x1001121110000,[.raw 2 0x1f5d5ff 26 0x693a692b012a012704266424141d28193e180a1701e615013802]⟩,⟨2,0x91c10a219d795fa,0x111001010021,[.raw 2 0x357ddfd 8 0x13002012f022404]⟩,⟨2,0x29c83f385bf3877e,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x96090247a6fd132,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18354.length) := [(0x4d25c82865c97636,12,40),(0x86e2a78a2e1c83e,12,41),(0x20aa8931048a3e28,12,42),(0x1415091071c366770,13,36),(0xd0fa5e3a47474ac2,13,52),(0x19bac3c5b7433defc,13,56),(0x2cc656ced2ba92d4c,13,59),(0x9e095a88a7340d5c,14,33),(0x4474d0e4e54d01648,14,36),(0x14fc33e8963179f96,14,58),(0x3ac061b645b121854,15,36),(0x1f83af00631feec6c,15,56),(0x1918b3237bbad9da8,15,59),(0x2fbb146816dc2dfb4,17,47),(0x6fb7dc62035b98cc,18,24),(0xabb6fb889dfd862c,18,32),(0x1e6369d336972a6fc,18,35),(0x2947517513e31792,19,48),(0x1c58a18824fb225f6,20,52),(0xa217b56e9dc7e216,20,56),(0x17fa065b3ae8b9ce4,21,52),(0x5a0120fb92b72588,22,32),(0x339c2f58486cb4ae4,22,35),(0x1847714461bff7072,22,47),(0x6308afbae12a2b34,22,52),(0x86d3f36a0111110,23,24),(0x151d34c3f8a2b624,24,25),(0x62cfb356b447a388,24,34),(0x40d1f257da0fcddd4,24,36),(0xbd74a18e13b1d84,24,40),(0x28a124c8b28f470a6,24,58),(0x11d5de358d528c778,24,59),(0x94ca1d95e58cb644,25,26),(0xb3262c3ca8d53b22,25,59),(0x1f69568d4e7ae3460,26,56),(0x19d2fbc392e6bc5b4,26,58),(0x2692056310efec9c0,26,59),(0x8569d5f8d9549844,29,29),(0x42dab81aec2d7138,29,33),(0x4d328ce5d4c95c9a0,29,36),(0x3e5be7094275a824,29,53),(0x5b66126ebc07cf034,29,58),(0xcead6ac2bba1c0f6,29,59),(0x630a7f45ec4cac78,31,32),(0xb6d99bb45f0c0c66,31,48),(0x617ca71a0cc2023c,32,32),(0x498cd283e8c6393ec,32,36),(0x600b31333eff868e,32,57),(0x13ac591e7a9f93584,32,58),(0x35d537520851b650,33,33),(0xa38abb68d668b16c,33,36),(0xde18f0f701e575dc,33,56),(0xd4f83f87a1c7c302,33,58),(0x22fbbbeb61de6b76e,33,59),(0xa03fcea33dc218e,36,38),(0x132d0c0447e3d8f8,38,52),(0x4fcf76a31e59710,38,56),(0x4bfb3b55c701f0d2,38,58),(0x126dfaa77e3b646b,39,56),(0x14e41f9c2df9c3bf,40,51),(0x12ff41d9d73ec4ed,40,55),(0xbef95794de18922,41,43),(0x9f841a5ab6ae73ca,47,47),(0x3f6064d92b0a0abf,47,54),(0x9feb5b5533af36c8,48,51),(0xee35912fefaba926,49,59),(0xe9cf87be63b5779c,51,56),(0x11c1185108db87481,52,52),(0x3323735d4f5f766f3,55,57)]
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
theorem conclusion : AffineWireTree.Solves t18354 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18354

namespace W113Vega13.C00.N18355
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18355
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18355.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x9fc60fa3608a6,0x11012000111,[.raw 2 0x3d77fd5 10 0x1340202040132020c04]⟩,⟨2,0x41a1265a40eb4,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0x4078434a72604,0x1100102111100,[.raw 2 0x17df55f 10 0x1350131012c06013402]⟩,⟨2,0xf5687f3db78a8,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x3faf4ee741882,0x1100120111100,[.raw 2 0x17df55f 29 0x2d3a2335061f061a12180213021202110210080f020e020d3c19013402]⟩,⟨2,0x3092ed5d90866a,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xda5aa0568048a,0x100120111100,[.raw 2 0x37df55f 17 0xa3a05390a38021e0618020d0f0d012b02]⟩,⟨2,0x27ff8c612fc3d4,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x106c33236c500,0x210010001111,[.raw 2 0x3df7f55 10 0x13802013a0136013106]⟩,⟨2,0x189a474c614ea2,0x11021000011,[.raw 2 0x3d7dff5 29 0x134022d3a2335061f061a12180213021202110210080f020e020d3c19]⟩,⟨2,0x2fa337daa536c,0x11012000011,[.raw 2 0x3d77ff5 10 0x1340201350131012c06]⟩,⟨2,0x14e1d8a305d694,0x1011021000011,[.raw 2 0x1d7dff5 17 0x12b020a3a05390a38021e0618020d0f0d]⟩,⟨2,0xf2204f9408f04,0x1001120111100,[.raw 2 0x1f5f55f 26 0x12a01290128012701261421141a461801af11013a0138012b06]⟩,⟨2,0x732a98999e46,0x1010010201110,[.raw 2 0x1df7f57 23 0x13b020c040a3a052e021d021c02180212020e0a000f11]⟩,⟨2,0xdf8719f21c108,0x110010002111,[.raw 2 0x35f7fd5 6 0x13802013102]⟩,⟨2,0x1315c2adbca67e,0x111001020011,[.raw 2 0x357dff5 8 0x130020137020c04]⟩,⟨2,0x61573979f689c,0x100101211000,[.raw 2 0x37ddd7f 10 0x13202012b0222020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18355.length) := [(0x3e260b1b99856,0,40),(0xba0350073eca0,12,40),(0xa9db7acf46d6e,13,53),(0x32aab454b33d2e,13,57),(0x23127ddd0d21c,14,26),(0x2525e90f007ecc,14,29),(0x1006b0ff7e3b20,14,34),(0x26a12800c058e2,14,47),(0x1627dab01cbc9a,14,58),(0x231ec4e126b816,15,57),(0xbbaf810521812,17,47),(0x1603403917b064,18,24),(0x147c752e3929a8,18,26),(0x32652074182f3c,18,35),(0x308911ac46cd24,18,48),(0x3966e18d3ee9a,18,49),(0x49fdec80d9616,18,51),(0x2a80fb1fa86086,18,59),(0x3e17894cfdf228,22,24),(0x6bd11987592fd0,22,36),(0x37d703bb9c7e3a,22,46),(0xb9cf23ddf107e,22,53),(0x5cf65152788060,22,56),(0x73a090a4a78a02,22,58),(0x2702031922a78c,22,59),(0x1428b9c19cbf38,24,29),(0x494d76ad6d48,24,33),(0x6bd11987592fd0,24,36),(0x37d703bb9c7e3a,24,47),(0x9bd17bbd637da,24,49),(0x38ae474f9ead86,24,50),(0xe60d8d42ba55ae,24,58),(0x9c72c63b49906,25,43),(0x21b86103454a14,25,52),(0x201aa4503138a8,25,57),(0xa68ff5cb2b4ce,26,43),(0x1ef5185fa98482,26,53),(0x3009b3e7f5562,28,56),(0x1a294faa52e40c,29,29),(0xb465aed73e540,29,33),(0x412ea4f19136b4,29,36),(0x37d703bb9c7e3a,29,51),(0x10e5fdf316e216e,29,58),(0x1e5bd45a7a54024,32,36),(0x4e98b4f6570462,32,52),(0xbfb8ecfa3dc7e,32,56),(0x2dd3e16b06213a,32,57),(0x9a507c0d00f590,33,36),(0x299a60c9620df2,33,43),(0x34b1e91cd84e42,33,54),(0x73f7f6cdede60,33,57),(0x2972585a745470,33,58),(0x2aaba6847939fce,36,54),(0x255db8728d380,38,56),(0x4364a56018675,39,56),(0x388ae672e55c6,40,49),(0x1cf6048665dea,40,57),(0xca09cf1a97d3bd,43,43),(0x3835cdc57e44eb,46,54),(0x4dda3efc1b5cbb,47,54),(0x8a9c0fc688a115,48,53),(0x37a6c59053d674,48,56),(0x4c509b607cf220,51,57),(0x85c0ac30f6cb1f,52,55),(0x371b4daccadc07,52,59),(0x7dfb363c62511,53,53),(0x155ecae1a67bc7,56,56),(0x3d324b46164a03,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2c08308bb6cbb0,![2,3,-3,-4,-3,-2,3,2,-3,3,3,-3,0]),(0x1e572e10ff6690,![2,-1,-2,-2,4,-4,-4,3,4,0,-1,0,0])]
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
theorem conclusion : AffineWireTree.Solves t18355 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18355

namespace W113Vega13.C00.N18358
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18358
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18358.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x800667d641a,0x1001010121000,[.raw 2 0x1f7777f 12 0x13902013a0130012c022408]⟩,⟨2,0x739f8ccca24,0x1001020111000,[.raw 2 0x1f7f57f 21 0x139023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x2d2676d6ec6,0x1100120111100,[.raw 2 0x17df55f 21 0x539373519321e2c01290a2416180a0b3c11013402]⟩,⟨2,0xe060bbc3828,0x11021000011,[.raw 2 0x3d7dff5 21 0x134020539373519321e2c01290a2416180a0b3c11]⟩,⟨2,0x4c0e3c1f418,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x14b50c713df2,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x513d754980c,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013802]⟩,⟨2,0x26b2afcdb7a,0x2110010001111,[.raw 2 0x35f7f55 6 0x13502013802]⟩,⟨2,0x1a897155ee2,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x4145ede74ae,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x4e33a8156a8,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13a02013202]⟩,⟨2,0x201b737d226,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13801370135060134020b04]⟩,⟨2,0x11ba344fa1e,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13802013502]⟩,⟨2,0x1b29e9011ce,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13802012d020304]⟩,⟨2,0x65021305574,0x110101020011,[.raw 2 0x35ddff5 12 0x130022404013a0139012c06]⟩,⟨2,0x47aaaa4d518,0x1121110000,[.raw 2 0x3f5d5ff 26 0x32390293347d3201962c012a042932240a1d6418029313013502]⟩,⟨2,0x53939a93db0,0x100102111000,[.raw 2 0x37df57f 10 0x13202013a0138012d06]⟩,⟨2,0x77884dec82c,0x100101211000,[.raw 2 0x37ddd7f 12 0x1320201380135012e020a08]⟩,⟨2,0xa7f50fdede,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x476e221dec8,0x1100102111100,[.raw 2 0x17df55f 10 0x1350131012c06013402]⟩,⟨2,0x4a0ba543068,0x110101211000,[.raw 2 0x35ddd7f 12 0x132020a0401380135012e06]⟩,⟨2,0xa267a80e968,0x111001020011,[.raw 2 0x357dff5 10 0x1300201380137013506]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18358.length) := [(0x1d839f209140,12,26),(0x6db3554cace0,12,33),(0x1ba481a54c,14,29),(0x735a0d1921e,14,56),(0x22548750ab6a,14,58),(0x17e5b61bc5a2,16,53),(0x16cb5fb0a9c8,17,50),(0xf897e13918a,18,46),(0x17e5b61bc5a2,18,53),(0x3f33100af096,18,57),(0x22ed8a60594,19,29),(0x1391c1eaa608,19,46),(0x873e129fe84,19,54),(0x1e01209ce4f8,19,56),(0x2ea477dd68d8,22,34),(0x3433d457f3f0,22,35),(0x60c8b2bf4e48,22,36),(0x7c397c7ba66,22,57),(0x5856ecedaa44,24,36),(0x4162a717c19a,24,46),(0xdd1e2c1b2e2,24,50),(0x2691db36960e,24,53),(0x28e7423d9a44,24,57),(0xd499b3d6240,25,29),(0x19e70a08bb04,26,34),(0x9a9a25bc034,26,57),(0x10664615d6d4,27,36),(0x465acf7bdf98,28,36),(0xf6e3d9cc8b8,29,29),(0x1abd2373dee4,29,36),(0x155313826740,29,44),(0x29ed82c95b5a,29,53),(0x11dff93b48f0,29,54),(0xa8cbcd2ce4c,29,56),(0x2f85b806e74,31,34),(0x16d8d7db800,32,32),(0x12c346942304,32,34),(0x3b8b6484e8da,32,50),(0x32edfa6e6d4,33,53),(0x10d6fc3236ea,34,45),(0x193149140e18,34,55),(0xcc94d021b4c0,35,58),(0x5536e1ed7f6,36,38),(0x31d65c1530c,36,40),(0x8ece41dceb0c,36,58),(0x18dbfcec1c1,39,46),(0x1e965d7875f,40,57),(0xab764cda16,42,58),(0xf6365ea87b5,43,56),(0x316128a962b1,44,58),(0x5c973835bc5,46,57),(0x248932bda463,50,54),(0xeb8d0f4caad,51,54),(0x790d4328690e,52,52),(0x19410d640228,53,53),(0xba5c7efc504,53,57),(0x17b8d76813f,53,58),(0x128ecd14b527,54,57),(0x67ecda0465e4,56,56),(0x5bc880ca770,56,58),(0x2dacb87f31b7,57,57),(0x2b69510f9674,57,58)]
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
theorem conclusion : AffineWireTree.Solves t18358 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18358

namespace W113Vega13.C00.N18359
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18359
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18359.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1b001c5554,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x11c00e3d62,0x11021000011,[.raw 2 0x3d7dff5 29 0x134022d3a2335061f061a12180213021202110210080f020e020d3c19]⟩,⟨2,0x6324d7c2,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0x1944fe6074,0x1001010121100,[.raw 2 0x1f7775f 10 0x1390202040130022404]⟩,⟨2,0x1cc304826,0x1100102111100,[.raw 2 0x17df55f 10 0x1350131012c06013402]⟩,⟨2,0x937b8def2,0x1100120111100,[.raw 2 0x17df55f 29 0x2d3a2335061f061a12180213021202110210080f020e020d3c19013402]⟩,⟨2,0x1976ba9f5a,0x100101211000,[.raw 2 0x37ddd7f 12 0x1320201380135012e020a08]⟩,⟨2,0xc62d3248e,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x619076e24,0x110101020011,[.raw 2 0x35ddff5 10 0x1300224040139020204]⟩,⟨2,0x1fabcd7e8,0x1011010201110,[.raw 2 0x1d77f57 10 0x12f020a04013a020004]⟩,⟨2,0x7a5099fe0,0x110101020111,[.raw 2 0x35ddfd5 10 0x1300224020206013902]⟩,⟨2,0x18a2e02a4,0x1001120111000,[.raw 2 0x1f5f57f 19 0xa3905340a24021d0418021202100f0f012d02]⟩,⟨2,0x8644d7c64,0x111001020011,[.raw 2 0x357dff5 10 0x1300201380137013506]⟩,⟨2,0x34f15bd16,0x2110010001111,[.raw 2 0x35f7f55 6 0x13502013802]⟩,⟨2,0x5ae4370ae,0x1210010001111,[.raw 2 0x1df7f55 8 0x13502013a020904]⟩,⟨2,0xddf0175a,0x1110020001111,[.raw 2 0x15fff55 35 0x1350202893a1937028934012902260a20141e141d0a1c141b28190188180a1703861b]⟩,⟨2,0x508b7f64,0x1211010001111,[.raw 2 0x1d77f55 8 0x135020904013a02]⟩,⟨2,0x419c69e64,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13802012d020304]⟩,⟨2,0x884cf93c,0x1121110000,[.raw 2 0x3f5d5ff 35 0x2893a1937028934012902260a20141e141d0a1c141b28190188180a1703861b013502]⟩,⟨2,0x6755ba830,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x559ee8e8,0x110021000111,[.raw 2 0x35fdfd5 19 0x12d020a3905340a24021d0418021202100f0f]⟩,⟨2,0x9b3a7e5d0,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18359.length) := [(0x54457e8f6c,0,13),(0x49ffc4f4c,0,25),(0xc4082504,0,26),(0x8a007208,0,40),(0x25ea78f126,0,57),(0x2245261300,3,58),(0x10702f8398c,12,33),(0x722d6c7ba,13,53),(0x2854c22ab4,14,36),(0x2faec01b8c,14,47),(0x12f4102302,14,52),(0x2ca3d1dc4,14,57),(0x131153c10c,15,24),(0x27e7bf2ea8,15,53),(0x59f1629b4,16,22),(0x331491cc,17,46),(0xe675bfac0,17,47),(0x2c27d29f44,17,53),(0x7edcf3d152,17,58),(0x2e178cbc0,18,18),(0x2aa456af0,18,33),(0x1d8090914,18,35),(0x972d4ef60,18,53),(0x74f3e8d952,18,57),(0x5bda906ce,18,58),(0x18e4ab1740,19,53),(0x722d6c7ba,20,53),(0x18291219fc,22,22),(0x716e5d1850,22,34),(0x146eb0fff4,22,36),(0x5c8d258f70,22,56),(0x932ba1cf2,22,57),(0x3dcf59c344,22,58),(0x2f96ff964,24,24),(0x57a1dd48e0,24,36),(0x1e8789daa,24,42),(0xf28b2eeae,24,45),(0x2fab51629e,24,46),(0x398eb9f3c6,24,53),(0xe72ee89c0,24,55),(0x4c72603ec0,24,57),(0x40bb019f04,24,58),(0x24dce2c4c,25,52),(0xd79778f4a,26,54),(0x4f4b0a8c9c,28,36),(0x24683cfe48,29,29),(0xc55f1b10,29,34),(0x1e24ab9694,29,36),(0x496f17b4e4,29,53),(0x15fe3ba948,29,54),(0x4c5d0bb57c,29,56),(0x943a3bfb68,29,58),(0x18ea137670,31,32),(0x396b7e1ce8,32,36),(0x31bd9d8444,33,34),(0x80c2f68b8,33,53),(0x37da4eeef6,36,54),(0x38773c0983,43,43),(0x1026f07ea,46,49),(0x1ebf95f0a0,46,52),(0x37cd945c0a,52,52),(0x57a124506,53,54),(0xacaeffdf0b,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t18359 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18359

namespace W113Vega13.C00.N18361
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18361
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18361.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x6192136dd81d3068,0x11012000011,[.raw 2 0x3d77ff5 10 0x1340201350131012c06]⟩,⟨2,0x40a12dc96a62171a,0x11021000011,[.raw 2 0x3d7dff5 21 0x134020a350532052c0a2402190618020f140b1411]⟩,⟨2,0x6b3643e10049164c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x280bce5814e5add8,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13802013502]⟩,⟨2,0x5a63f5b7813b973e,0x110101010021,[.raw 2 0x35dddfd 21 0xa3a0a350532052c28240a23081d020d1e11012f02]⟩,⟨2,0x332519e002256488,0x111021000011,[.raw 2 0x357dff5 12 0x134020b0401380137013506]⟩,⟨2,0x6d547c6d372eb67a,0x111001020011,[.raw 2 0x357dff5 10 0x1300201380137013506]⟩,⟨2,0x363db97dd0b7d2fa,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13801370135060134020b04]⟩,⟨2,0xa728b1ded3292ba,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x46c23291b8d761d4,0x1100102111100,[.raw 2 0x17df55f 10 0x1350131012c06013402]⟩,⟨2,0x87bd98d63611fa66,0x1110020001111,[.raw 2 0x15fff55 23 0x13502053819340a320a2c0a240a220818020d0a0b1413]⟩,⟨2,0xb1316c5ee646680,0x1000110121100,[.raw 2 0x1fd775f 10 0x1380137013506013002]⟩,⟨2,0x2dc3b1de9115b04,0x110101211000,[.raw 2 0x35ddd7f 12 0x132020a0401380135012e06]⟩,⟨2,0x3ff78983c17b27a2,0x1001010101120,[.raw 2 0x1f7775f 21 0x12f020a3a0a350532052c28240a23081d020d1e11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18361.length) := [(0x78819c889c65fad4,0,13),(0x28221663f9b4a1014,0,29),(0x45faecc2bf86f3ecc,3,35),(0x47a193291ee9829c6,11,58),(0x661041b6e8d78186,13,46),(0xa82c53536ab614c2,13,58),(0x1b2f983e43a773314,14,58),(0x1a2e1adf061e24d54,15,36),(0x2e9c06701e878bce,15,53),(0x2aaa13dca06f19e40,16,57),(0xe902dcef920223d0,17,47),(0xe178271d71dcce08,17,50),(0x191777693afef18,18,18),(0x426fec53e72c6f0,18,19),(0x224a058bd36dcea2,18,47),(0x7d7ce4dfaf11c3b2,18,53),(0x22ce27743052dc3ca,18,56),(0x5fce02fb64099832,19,53),(0x3b438f3106d80ca44,22,35),(0x27aa49e96a6d870,22,43),(0x5d2e9eadf5f8728,22,50),(0x6f03dcfd110801c,22,52),(0x97929da0821ecea,22,53),(0x394cbbf0cca707174,24,36),(0xce7dc5fceafe7708,24,46),(0x292629a9f48d15a0,24,52),(0x4a9a4cbc2b6a92da,24,55),(0x14ca66cf96235674c,25,34),(0xf6757bdfaa52bf08,25,36),(0x14fc78ebca6127636,28,50),(0x30f3ac05407319bc,28,53),(0x16f3383a6cca389c,29,29),(0xe0865842fa619de,29,44),(0x136ea5356168049b8,29,46),(0x5e31c18ac7e35abe,29,50),(0x24d1c7ce8dd8a286c,29,58),(0x712023c581699a,32,52),(0x6c2d2ceac3dc540,34,40),(0xdde058c3e09ac93a,34,45),(0x42fde024b34be6264,34,50),(0x8b5b8f62ef95b33e,34,53),(0x5155f0c697dfc6356,34,55),(0x24c925081d11936e,35,47),(0x143e3509b4ad99280,35,53),(0x3de293c351279bd58,36,36),(0x79d4248cc21dedca,36,40),(0x91191ab8c197f66,36,41),(0x27c6e44aa5fd02e,36,42),(0x2cca1c25cb8c0c8b0,36,44),(0x42915833de714010,36,46),(0x4f866920a13653cf0,36,54),(0x1064e89ca619030c82,36,58),(0x16253a28fa9396182,37,58),(0xe359142ec7ceb6b,39,57),(0x19b51ee2ee31e95,40,46),(0x12b0a78a9f8d3da5,40,53),(0x454726e3487a59c,40,55),(0x8ab8ca6531e8342,40,58),(0x421e07d5baffdcb,41,46),(0x1aaf038d4d9aecce7,43,46),(0x33b49f01d37ac3407,44,57),(0x1cf1c9b72389d8545,44,58),(0xf76f506964985dca,45,57),(0x34b21ea5917e8e8a4,46,54),(0xe7ef3608e678e51d,46,56),(0x4bebe3387586ee3f,47,47),(0x26d19d4885651ea9b,47,56),(0xf1f0d0ee4d5e748d,47,57),(0x60f181631d0f8a12f,48,53),(0x36a05e461c7863861,50,54),(0x200c4053b8f216cae,50,57),(0x3d4c6137a01f38815,50,58),(0x58086162cdf00a1fd,52,52),(0x2a28b03b5735f67aa,52,55),(0x2b49cde291cac79b2,53,54),(0xa52aca803d503aef,55,55),(0x1f5bd046ff76ffb1,56,57),(0x6aaba1b794d25dafd,56,58)]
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
theorem conclusion : AffineWireTree.Solves t18361 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18361

namespace W113Vega13.C00.N18362
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18362
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18362.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x8093242f2a6a54c2c8f739e,0x11012000011,[.raw 2 0x3d77ff5 10 0x1340201350131012c06]⟩,⟨2,0xd06e21b6c3b72dcfe2e3a36,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x406801641f01b0b694655b6c,0x11021000011,[.raw 2 0x3d7dff5 23 0x13402053a05370a350532052c04180213020f020d1413]⟩,⟨2,0x4604f79dcc7a0fe6652727f4,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x119463a3ba2fb3855c1181ba,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x7ff5ff16185032cd88fccf8,0x1100102111100,[.raw 2 0x17df55f 10 0x1350131012c06013402]⟩,⟨2,0xc7ca2cc1960c5c634dac672,0x1100120111100,[.raw 2 0x17df55f 23 0x53a05370a350532052c04180213020f020d1413013402]⟩,⟨2,0x40ef73d0cc91809293ac8216,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x4cdc87edcdca8c311e239c2,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013802]⟩,⟨2,0xbb9965e720cd2a881f5f9d6,0x2110010001111,[.raw 2 0x35f7f55 6 0x13502013802]⟩,⟨2,0x604771d64cb886e723cd72,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13802012d020304]⟩,⟨2,0x1d94729af6f1c44f541862e6,0x1000110121100,[.raw 2 0x1fd775f 10 0x1380137013506013002]⟩,⟨2,0xa7eb0420a8aa99b05a651a4,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13801370135060134020b04]⟩,⟨2,0x4347b5c9e014d496a29df5e,0x100101211000,[.raw 2 0x37ddd7f 12 0x1320201380135012e020a08]⟩,⟨2,0xa39ee87628fa747363cd95c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0xa8b1d2fdd21e20163b3ca6a,0x1011010200111,[.raw 2 0x1d77fd5 12 0x1380135012e020a08013202]⟩,⟨2,0xb4dce10de380872e6975c62,0x110101211000,[.raw 2 0x35ddd7f 12 0x132020a0401380135012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18362.length) := [(0xc756b8ca729803754241228,0,13),(0x7c2dfeaf2e8712cb993f8d58,0,15),(0xdac5085d756e42fae68416c,0,16),(0x27092de8d5d4d74d62c7b118,0,20),(0x9a2bd0b452f7e2310b31a600,0,25),(0xf5e994cf9f61541f3d6e53c,0,26),(0x8ad0daacce74671d536d7b28,0,32),(0x3864ea5b639478ed867af66c,0,47),(0x20e94944f201ee1d6a21596,3,40),(0x3dced1b3c2d796e1082a81a2,10,52),(0x11b97f5b89daa938a4f3d30c,13,57),(0x48e856d3b276b63263fd2174,14,34),(0x38bbd799d70a73b189f36790,14,36),(0xb2b5636e3f68e1051f0c98a,14,46),(0x7bcb63f386774fa81946b6,14,47),(0x1615505e533a9ef44b45bae6,15,53),(0x10269505b42862f31857adde,16,57),(0x37347d3b1a6750d56ad21f64,18,35),(0x166de8712d79a27f367513ea,18,47),(0x7f58065e50042027f76383a8,18,48),(0x733ceb45172f46d0b4054018,22,35),(0xbee8391e82fcd4255cec0aac,22,36),(0x6c6a16e48a5c139f8d401c,22,40),(0x9f74cad06eb604fba9b459a,22,44),(0x1cfd44e31d99a4408895d880,22,45),(0x1fb35351c136601e926f9fca,22,52),(0x2bf0e3e0055a310bd47e41bc,22,55),(0x95c38112f0f9708289810494,22,58),(0x9fbbf446a52c7b4d665340,24,25),(0xcbf7249f44810dc07d844c3c,24,34),(0xd9912fb0dd61c525b5cac7d8,24,35),(0xd1602507e756c579ce6cc5f0,24,36),(0x258e36c873820e43958e2c88,24,46),(0x11861d6f1198324a217bca058,24,50),(0xb1f1ad4bbe27eabf15dca96e,24,58),(0x1e96fdd2606deeb527047f8,25,53),(0x22c53e9153cdf9f1a31bd966,26,53),(0x7c9cb2dbfad77947410da760,29,44),(0x196288e4e5e311ae095771fc,29,45),(0x2e9a25196194b561ce80a10,29,50),(0x12bb5acf1f938f07cadc828,29,58),(0x2401de32656fb6e26d71e39a8,32,36),(0x204b422607ea7c7ca59938ba,32,50),(0x740643830f8f0f03b5b98c58,32,53),(0x4530f5acb6f4f4cd13634e0,32,58),(0x1563325eeeafdd963bf89344,33,35),(0x1474ccb5ea2bc9526cb67cfa,33,44),(0x2a8acc82a351e8a1d1037b7c,33,56),(0x3ee5aea9e933ea4031b601d4,33,58),(0x23698977d76e60ccff9853f2c,36,48),(0x1b7cf00178b789a59cfe62104,36,54),(0x5b90b143ecbb9458fc91678,38,53),(0xbe158b0569b90efb881e31,39,57),(0xccec2e07e7fff9a10dcaa9,40,52),(0xd31214b662c2af800d834,40,53),(0x238772cd0cd3920094d59cc,41,52),(0x110f8046b6b07ba8f864d60c7,43,52),(0x15d52a3710ec65b4e9077ad6,44,53),(0x1027157392abe917853c972a,44,57),(0x4bbdae277bc0dae486828e47,46,53),(0xfb3c42eef73e660219d35cb8,47,54),(0x41bcd99487cb6c1c7b4ada3a,47,57),(0x9e8c3913a8c138a00f640d6,48,52),(0x94487bc3800fc71c98679e4,49,56),(0xbf75073756747dcd179aba3c,50,54),(0x36112eeaa12b6ba56c2faf80,50,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1a0f37e7cc88ced143fc13f0,![0,1,1,-2,0,2,-2,1,-2,3,-2,-4,2]),(0x28c8275ef84075701ee6d094,![3,0,-3,-1,4,-3,-3,1,2,1,-1,1,1]),(0x2a48dd240d44e7703fd71ac4,![1,0,-1,2,1,2,0,-1,-3,2,-2,0,4]),(0x2a8e02bcd1eec1263b965eb4,![1,0,1,0,0,0,0,2,0,-1,0,-4,1]),(0x6f9bd57cd098f0be0cbb8,![0,16,-16,-27,-23,-16,9,20,-21,40,4,-5,-4]),(0x1d344c6d295e3b5b763f6124,![0,1,0,0,-1,1,0,1,-1,2,-1,-4,4]),(0x2c23d84e4f734eb320914500,![3,3,3,2,-3,-2,-3,3,-4,-2,3,2,2]),(0x5682dd67935b918456e674d0,![2,1,-1,-3,2,-4,0,0,3,-1,1,1,1])]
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
theorem conclusion : AffineWireTree.Solves t18362 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18362

namespace W113Vega13.C00.N18363
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18363
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18363.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3ec60,0x11021000011,[.raw 2 0x3d7dff5 21 0x134020a360a350f32052c0a2402190618020f1411]⟩,⟨2,28348,0x11012000011,[.raw 2 0x3d77ff5 10 0x1340201350131012c06]⟩,⟨2,8437,0x1110201000011,[.raw 2 0x15fdff5 21 0x137022404053505340532052e0220021d06180a0f]⟩,⟨2,41666,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,52470,0x1100102111100,[.raw 2 0x17df55f 10 0x1350131012c06013402]⟩,⟨2,0x3aee0,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x1b45b,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x18f8b,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013202]⟩,⟨2,67541,0x1100120111100,[.raw 2 0x17df55f 21 0xa360a350f32052c0a2402190618020f1411013402]⟩,⟨2,40288,0x2110111100,[.raw 2 0x3fd755f 19 0x53505340532052e0220021d06180a0f013702]⟩,⟨2,48763,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18363.length) := [(5758,0,0),(0x603bd,0,1),(11943,0,2),(11399,0,3),(11870,0,4),(10783,0,5),(11084,0,6),(11812,0,7),(12118,0,8),(12176,0,9),(11581,0,10),(12562,0,11),(10875,0,12),(0x61418,0,13),(0x677bd,0,25),(58422,0,34),(0x1451f6,0,47),(0x173c4a,0,48),(30908,0,50),(5624,1,1),(11059,1,2),(12051,1,3),(11373,1,4),(12112,1,5),(11389,1,6),(11743,1,7),(11404,1,8),(11853,1,9),(11729,1,10),(11868,1,11),(11530,1,12),(5504,2,2),(12222,2,3),(10928,2,4),(13092,2,5),(11875,2,6),(11475,2,7),(11053,2,8),(11218,2,9),(12132,2,10),(10795,2,11),(12306,2,12),(0xa66e7,2,52),(0x2292b0,2,53),(5792,3,3),(11752,3,4),(11552,3,5),(12383,3,6),(11319,3,7),(11483,3,8),(11188,3,9),(11550,3,10),(10939,3,11),(11938,3,12),(7411,3,40),(0x13966b,3,44),(0x6cdcc,3,46),(0x5665b,3,50),(6342,4,4),(10563,4,5),(10501,4,6),(12200,4,7),(11940,4,8),(12626,4,9),(11450,4,10),(13057,4,11),(10759,4,12),(20140,4,53),(0x1d536,4,55),(5959,5,5),(12864,5,6),(11013,5,7),(11513,5,8),(11108,5,9),(11808,5,10),(10881,5,11),(11708,5,12),(6364,6,6),(11111,6,7),(10764,6,8),(11227,6,9),(12126,6,10),(10741,6,11),(11990,6,12),(5951,7,7),(12044,7,8),(11949,7,9),(11309,7,10),(12178,7,11),(11425,7,12),(5947,8,8),(11935,8,9),(11568,8,10),(12128,8,11),(11549,8,12),(5804,9,9),(11214,9,10),(11646,9,11),(11936,9,12),(5929,10,10),(11063,10,11),(11934,10,12),(0x773b3d,10,36),(0x3c1e9,10,46),(0x170050,10,53),(5903,11,11),(12025,11,12),(5483,12,12),(10844,14,26),(0x845c8,14,34),(0x3cabd,15,46),(17065,17,55),(0x2449a,18,34),(71211,20,52),(0x5d367,22,50),(0x4aaef,22,53),(0x3e2ae,24,26),(0x975bd,24,34),(76611,24,35),(0x16a918,24,36),(24899,24,46),(0x29cec,24,47),(0x13376a,24,50),(0x24909,24,52),(0x6a5de,24,55),(75225,25,33),(0x21233,25,55),(12357,26,44),(0x198a5,26,55),(0xec98d,29,36),(0xa6c23,29,44),(87969,29,51),(31733,29,55),(0xc1136,32,36),(0x2a867,32,46),(6718,33,40),(0x1e0d6,33,45),(0x5a186,33,50),(0x26348,33,52),(0x2e63c,33,53),(37551,34,44),(0x8ddd5,34,45),(0x94feb,34,53),(0xf0140,35,46),(0x33e66,35,53),(0x1b71a7,36,48),(26795,36,52),(0x1a13be,36,53),(0x8e720,36,54),(0x111625,43,52),(0xb9ac9,46,47),(0x609f7,46,49),(27943,46,51),(0xa8507,46,52),(0x997a1,47,53),(0xecd46,47,55),(0x8956c,48,50),(0x126d05,48,55),(0x24fb2,49,55),(0x9ae5b,50,55),(3263,51,54),(0xb0dff,51,55),(0xadd9a,52,52),(0x2db86,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(904,![14,4,-26,-15,33,-33,-40,23,19,23,-22,38,-15]),(243,![34,10,-11,-22,36,-1,0,2,7,-28,-7,-38,40]),(648,![10,-22,-40,24,2,26,-9,7,-19,7,6,0,7]),(1572,![27,-6,-12,-8,40,-22,-19,7,11,1,6,4,3]),(45565,![3,0,-2,-1,-1,4,-1,0,-1,-3,1,-3,3]),(618,![8,15,37,-40,-19,-10,-11,-1,32,-14,2,-4,3])]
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
theorem conclusion : AffineWireTree.Solves t18363 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18363

namespace W113Vega13.C00.N18365
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18365
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18365.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2bd1e,0x11012000011,[.raw 2 0x3d77ff5 24 0x1340250365035372c012a0a210a192a110a0f6e0c01a013]⟩,⟨2,98661,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b020537053605350a320f2c0220021f021a04111e13]⟩,⟨2,0x23e70,0x11021000011,[.raw 2 0x3d7dff5 21 0x134020a350532052c0a2402190618020f140b1411]⟩,⟨2,0x22f67,0x1100120111100,[.raw 2 0x17df55f 21 0xa350532052c0a2402190618020f140b1411013402]⟩,⟨2,27190,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,27480,0x111001010021,[.raw 2 0x357ddfd 8 0x13002012f022404]⟩,⟨2,1938,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩,⟨2,94509,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩,⟨2,76470,0x1110010002111,[.raw 2 0x15f7fd5 8 0x135020136020904]⟩,⟨2,0x2ea16,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,13004,0x11010002111,[.raw 2 0x3d77fd5 8 0x137020132020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18365.length) := [(17002,0,0),(33946,0,1),(34043,0,2),(34351,0,3),(33864,0,4),(34232,0,5),(34211,0,6),(34087,0,7),(33638,0,8),(34228,0,9),(34021,0,10),(33853,0,11),(34070,0,12),(420,0,39),(0x113d04,0,43),(0x83d25,0,47),(0x3b4c3,0,54),(16987,1,1),(34005,1,2),(34233,1,3),(34014,1,4),(34086,1,5),(34077,1,6),(34233,1,7),(33882,1,8),(34192,1,9),(34041,1,10),(33821,1,11),(34041,1,12),(16962,2,2),(34114,2,3),(34155,2,4),(33968,2,5),(34001,2,6),(34280,2,7),(34031,2,8),(34125,2,9),(34030,2,10),(33888,2,11),(34032,2,12),(0xbcdc1,2,46),(0xb4b6b,2,54),(16724,3,3),(34385,3,4),(34014,3,5),(34047,3,6),(33694,3,7),(34459,3,8),(33587,3,9),(34318,3,10),(34442,3,11),(34055,3,12),(16836,4,4),(34209,4,5),(34166,4,6),(34135,4,7),(33744,4,8),(34312,4,9),(34051,4,10),(33891,4,11),(34082,4,12),(17022,5,5),(34083,5,6),(33988,5,7),(34004,5,8),(34015,5,9),(34001,5,10),(34165,5,11),(34051,5,12),(17009,6,6),(34009,6,7),(34051,6,8),(33994,6,9),(33974,6,10),(34156,6,11),(34070,6,12),(16804,7,7),(34690,7,8),(33826,7,9),(34146,7,10),(34606,7,11),(34086,7,12),(16858,8,8),(34443,8,9),(34032,8,10),(33403,8,11),(34053,8,12),(16800,9,9),(34342,9,10),(34295,9,11),(34069,9,12),(16877,10,10),(34100,10,11),(34048,10,12),(0x3dd2ad,10,36),(0x2fbe4,10,53),(16643,11,11),(34041,11,12),(0x149896,11,29),(0xad218,11,55),(17040,12,12),(0x9dc6b,12,18),(0x60bf0,12,19),(0x42260,12,33),(0x113166,12,45),(0x372a0a,12,46),(0x27d1fb,12,47),(0x1b303d,12,51),(0x45047f,12,53),(0x231940,12,54),(0x1cae9,13,36),(0xc8e86,14,34),(0x58a47,14,53),(0x4f4a2,14,54),(0xa4da2,14,55),(0x604e6,15,36),(10873,17,17),(7715,17,44),(0x3c736,17,54),(0x1d4ac,18,24),(0x3351b,18,44),(72098,20,46),(88597,20,53),(0x2a6a6,22,54),(48398,24,24),(0x3d80c,24,29),(0x1fabd9,24,34),(0x49946,24,36),(27012,24,46),(0x5574b,24,47),(0x20039,24,52),(0x73a3b,24,53),(84084,25,29),(0x1ff82,25,55),(0x237d3,29,36),(340,29,40),(0x6b6f6,29,44),(0x209fa,29,46),(0x3ab39,29,50),(0x805d2,29,53),(0xd2c42,32,53),(0xa19dc,32,54),(0xb084f,34,35),(53816,34,40),(0x1d01c6,34,46),(0x394cb,34,47),(0x1cc452,34,50),(0x1d01bb,34,52),(0x5396e2,34,53),(0x3694ce,34,54),(15078,35,42),(0xe3abb,36,43),(0x6958f,36,52),(0x357153,36,55),(19264,39,44),(20616,42,44),(19719,42,54),(0x82862,43,43),(0x11acd9,43,52),(0x25cdc,46,46),(0x776a1,46,47),(0x13d090,46,55),(0x298013,50,55),(0x2b4ff,52,52),(0xd478e,52,55),(0x7827e,53,53),(0x1166af,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(886,![28,1,-27,10,37,-24,-24,25,6,12,-40,10,0]),(377,![11,-6,-15,-31,28,-2,-2,26,-9,-36,33,-40,0]),(344,![30,-1,-14,3,7,19,19,-23,-40,-5,-4,10,0]),(1712,![18,15,8,-35,19,-5,-5,-34,39,-28,8,40,0])]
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
theorem conclusion : AffineWireTree.Solves t18365 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18365

namespace W113Vega13.C00.N18367
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18367
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18367.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1af77a78cd00b68,0x11012000011,[.raw 2 0x3d77ff5 27 0x1340219370f361935052c04210220021f021a041804150c113217]⟩,⟨2,0x43245627c61a31e,0x1000110121100,[.raw 2 0x1fd775f 25 0xf381437193623350a2e0a2d1e2418180215040f3715013002]⟩,⟨2,0x3d8da1ec870412e,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x788f77c75c5792e,0x111021000011,[.raw 2 0x357dff5 27 0x134020b040f381437193623350a2e0a2d1e2418180215040f3715]⟩,⟨2,0x2f93ef503badcd0,0x1000120111100,[.raw 2 0x1fdf55f 27 0xf381437193623350a2e0a2d1e2418180215040f37150134020b04]⟩,⟨2,0x3fdbce0abd216cc,0x1100102111100,[.raw 2 0x17df55f 27 0x19370f361935052c04210220021f021a041804150c113217013402]⟩,⟨2,0x354054b163f407c,0x1100120111100,[.raw 2 0x17df55f 27 0x1437283519320f2e0a2c041f021d14180213080f040d3c17013402]⟩,⟨2,0x5825a7501e80ba4,0x1110010001121,[.raw 2 0x15f7f5d 31 0x135020f38143719360a34232f0a2e0f2c0a24121d0219041804140210321b]⟩,⟨2,0xf618cae9d16fdca,0x111001020011,[.raw 2 0x357dff5 25 0x130020f381437193623350a2e0a2d1e2418180215040f3715]⟩,⟨2,0x1e71270f63cc5d2,0x1110020001111,[.raw 2 0x15fff55 23 0x135020a374b342332052e1e2c0129021d1c18020f4613]⟩,⟨2,0x31cf2c823e7ab28,0x1110010002111,[.raw 2 0x15f7fd5 8 0x135020136020904]⟩,⟨2,0xd7ff1423030797e,0x1001010101120,[.raw 2 0x1f7775f 27 0x12f020a380a370a360f350a2d1e240a2202210e1d0219020f2d17]⟩,⟨2,0x140cc366f1fa546,0x110101010021,[.raw 2 0x35dddfd 27 0xa380a370a360f350a2d1e240a2202210e1d0219020f2d17012f02]⟩,⟨2,0x879024cd56375f4,0x100101211000,[.raw 2 0x37ddd7f 19 0x1320205380a241422021802160215040e0f0f]⟩,⟨2,0x3016d8f668c4378,0x100102111000,[.raw 2 0x37df57f 8 0x13202012b020204]⟩,⟨2,0x4adcb11708db68,0x11010201111,[.raw 2 0x3d77f55 29 0xa38053614350a34052f142e0420061c04180216021402101e19013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18367.length) := [(0x99cf7ed222e5e9e4,0,24),(0x221e7ec7eb51faa,0,40),(0x40554b616dc8a8c,0,41),(0xe11bb60f957a64,0,42),(0x4e5f7b04f758c30,2,16),(0x567cf6e3f982bac,2,32),(0x553b3e3e1094396,2,42),(0x3a86cf641f8ec16e,2,55),(0xda48ecb71b6cf74,12,24),(0x1dd9f5d8bba308f0,12,26),(0x9fef3b44838451c4,12,56),(0x148178b52e258d60,14,36),(0x5cc4532e774c7e,14,39),(0x20a0de50bdc66a,14,42),(0x225d16334745fbe,14,43),(0x19a5b7eefe32604,14,47),(0x6661508a9ceca4c,14,52),(0x1b5e1f0c0e942552,14,54),(0x211476a083626cc,17,17),(0x14df02d6ebd79ef8,17,47),(0x70d66ab9c262092,17,50),(0x12c1bad18bdeee00,17,53),(0x4bf533b3265c0fa,17,54),(0xaf465b8190a4a84,17,55),(0x66807492298fafe,18,46),(0xaa9879e79899e52,18,47),(0x13cdd1f97efb2d7e,18,53),(0x1f888a7565613d4a,18,55),(0xdab3ec302872956,18,56),(0x66807492298fafe,20,46),(0x301b72488fd8b04,20,56),(0x4dbf68b050baf394,22,34),(0x2b3e7b71fcc15d6,22,46),(0xaa9879e79899e52,22,47),(0x502ce19a0de4330,22,55),(0x10cccd872ff82044,24,24),(0xeb35b93eb62858,24,26),(0xebb22da0045f5d0,24,36),(0xc8e2d4465f6a1b4,24,43),(0x1179704f9f274a4a,24,46),(0x324fb493dc492b80,24,54),(0x173e928dcf5249a6,24,55),(0x88fe77b2e55b94,27,27),(0x3fa6f44a35a6db0,27,44),(0x2d5f34f3ac11b7a8,28,54),(0x14208d5052b10e68,29,29),(0xc728e5ff1b4d152,29,44),(0xf6e0958200b07a8,29,45),(0x13c5769ebbeeaf26,29,46),(0xc49bf3f9c637c3e,29,54),(0xe6d571bdd2dad5e,29,55),(0x591b73ab8b42fda,29,56),(0x3f673ffa4ff48a,31,53),(0x195808b29c6e6ab8,32,36),(0x24a855aa54437da,32,53),(0x14b7ae4fee57dbdc,33,34),(0xb8f9565e4185fc2,33,44),(0x324e2b1e5e5ff078,33,53),(0x36aa4788401f8948,34,54),(0x1dc27a2ac2a1364,36,42),(0x18b0c458756f7ea2,36,44),(0x2b035340323a75c,38,54),(0x39f7ddc10a99da6,40,53),(0xa2ded6a85b7673,42,52),(0x1bd68d8b96bc83,42,53),(0x13f47ae7906da1a,42,54),(0xc35ab8684e9f7d,42,56),(0xa6751089052c9d3,43,43),(0x2cd190249e3b94ac,43,46),(0x465772eb35410060,43,56),(0x9a33aadfe14229,46,52),(0xbf9087ef68a4940,52,52),(0x2724280b4e78580d,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t18367 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18367

namespace W113Vega13.C00.N18371
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18371
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18371.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x225cd509f247fd4cb871f8,0x101001010021,[.raw 2 0x377ddfd 10 0x13a02012f0224020a06]⟩,⟨2,0x7fd61ae77275f4a8aafea,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xd204b9955d943697d3d52,0x201001010011,[.raw 2 0x3f7ddf5 8 0x13a020138020a04]⟩,⟨2,0x2a69391acdf53decc20eb4,0x11021000011,[.raw 2 0x3d7dff5 17 0x13402053a0a38022102190218040f0f0d]⟩,⟨2,0x73e25764e2e0e617481d8,0x11012000011,[.raw 2 0x3d77ff5 28 0x1340219386e37553673351e2c012620210a1a0c181615381101fa17]⟩,⟨2,0xd85d9ac63059f7d06e6b0,0x1011012000011,[.raw 2 0x1d77ff5 21 0x12b02053a05380536052c0420021f021a02111411]⟩,⟨2,0xf109b825b7c5e7c67a90e,0x100101012001,[.raw 2 0x37dddfd 12 0x13b0136013506012f020a04]⟩,⟨2,0x16c7ca09b9e976c2aef1a8,0x101002010011,[.raw 2 0x377fdf5 21 0x13a02053805360a2b0a24042002180216020e0a11]⟩,⟨2,0x13196d0e7f0f3449df9838,0x1001010200111,[.raw 2 0x1f77fd5 32 0x12e020c0419377d364b351934323002280227012664221e20141d0a0f01af19]⟩,⟨2,0x11cb5e2310b2fe5a8454a2,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x16a0fb10f55f2d75792f24,0x110101011002,[.raw 2 0x35ddd7f 14 0x13b01360135020a08012e020c04]⟩,⟨2,0x127b2fd59e2fc8a27174d0,0x100101211000,[.raw 2 0x37ddd7f 10 0x13202012b0222020206]⟩,⟨2,0x1cf21b298e21a8ba0f0e4,0x1120111100,[.raw 2 0x3f5f55f 21 0x53a05340a220220021f06180a0d01370135013406]⟩,⟨2,0x3b4ef602e5d7cdede5258,0x102101010001,[.raw 2 0x37dddfd 8 0x13b02012f020a04]⟩,⟨2,0x35eb5d4307a09b5ce177e,0x101201010001,[.raw 2 0x377ddfd 10 0x13b02012f0224020a06]⟩,⟨2,0x5a99cd3657b026ff9a2d8,0x101101010002,[.raw 2 0x375ddff 14 0x13b0201360135012b022202020a]⟩,⟨2,0x9c742d0c0dadae11436e2,0x1010200111,[.raw 2 0x3f77fd5 36 0x12e0201c8377d3601e13501af314b300328022732221e200a1d0a100a0f03900a02f71b]⟩,⟨2,0x30a0fc48d793b58e5de6,0x1110101011002,[.raw 2 0x15ddd7f 14 0x13b01360135020c020a0a012e02]⟩,⟨2,0x4fd64e69d73430ef73f32,0x1102111000,[.raw 2 0x3f5f57f 10 0x136020904012d020c04]⟩,⟨2,0x394cd8d73a1cd0f596dae,0x1102111100,[.raw 2 0x3f5f55f 29 0x53b053a0a3605340220021802160214021114020f1501370135013406]⟩,⟨2,0x4d7a5e92182daa9238fa,0x100101011102,[.raw 2 0x37ddd5f 14 0x13b01360135020208012b022204]⟩,⟨2,0x7b01a88ad23c76d071e02,0x100101211100,[.raw 2 0x37ddd5f 23 0x53a05380536052c0420021f021a02111411012b022204]⟩,⟨2,0x47ee788423e63693c8abc,0x1100101011102,[.raw 2 0x17ddd5f 16 0x13b01360135020c02020a0134022204]⟩,⟨2,0x704b95eb107bee66fd048,0x1101110002,[.raw 2 0x3f5d5ff 14 0x13b0136012b022202020a013502]⟩,⟨2,0x6ab0f1860c75932454b2e,0x1121110000,[.raw 2 0x3f5d5ff 23 0xa374b342332052e1e2c0129021d1c18020f4613013502]⟩,⟨2,0x17cd09d3e114a94ea32aa0,0x1200110101100,[.raw 2 0x1fd775f 6 0x13802013002]⟩,⟨2,0x6147902a8f4c7a566ef2c,0x1010110101120,[.raw 2 0x1dd775f 10 0x12f0224020a06013a02]⟩,⟨2,0x132e1c80cf193dd0bac46,0x1001012100010,[.raw 2 0x1f777f7 18 0x1370134012f06013b01360135020a02020a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18371.length) := [(0xa46568dd0f3fa446731d4,4,40),(0xe7f5475afe90eaae17298,10,42),(0x3155c631f15c2da7574990,13,14),(0x84a5a409eb27652d1b6732,13,59),(0xae68d4f6c8469903bf778,14,29),(0x363a92706bca4ad8722f0,14,33),(0x24dbd7227bb7a64735828c,15,15),(0x52413704025ebb0afa0150,16,53),(0xd390e160ea0beb4a6c7be,17,44),(0x200a10934a581d38c1a50a,17,55),(0x1a194e5c5b250c020926aa,17,58),(0x1078a7caa3c904192f2a30,19,24),(0x3afdd114f31480a0ac01c,20,39),(0x6d507f530a47cb6ee3316,20,43),(0x430301013f24b152cdcf1c,21,43),(0x11dcc2b243869951cf0108,22,25),(0x62272f935b86465b731c,23,34),(0xbb3a4ebb72ef3a36968a2,23,58),(0x9d512efd11d7bcb0792cc,24,25),(0xcd35631d70129bb3f530c,24,26),(0x1c723169e6e0344526dfe4,24,28),(0x1b813d34cde4cdacfdb4a,24,40),(0xbc4b2b3f1e64b46b73b0,24,41),(0x3c1dab381f99b0e3fe5a8,24,58),(0x1ae4e066f57bf2d6941ba6,25,59),(0xcabcad8274a0db7f12a84,26,26),(0x2845815fd5fbad4277c3e6,26,46),(0x2cf3d622c708609819d728,26,56),(0x3f5794561323f664a59de,26,59),(0x1e92c17757620bc39483ac,28,54),(0x92c13e5a1c0dfb50a8e8c,29,31),(0x757c75a8351076bf3a67a,29,52),(0xd03d965571dfc133f383ac,29,54),(0xf90f5560d7ec34e302ada,29,59),(0x8595578791c555d09c85c,30,53),(0x1592638e87bd1411b0901a,32,45),(0x25a8b5996b2d8341e4a712,32,56),(0x18172d7ddf9490bad41bbc,33,33),(0xa5c4bd9fb5efc62439f14,33,44),(0x9ff88473e487691e9b90e,33,45),(0x1101866ae18789c1815ef4,33,53),(0x875f3869cccd564b1641fc,33,59),(0x9783c286de93b8e19eef0,34,40),(0x1f9ab17dc35a04647b3c6,34,42),(0x64e986008f3ecd9c23ff2,36,38),(0xe8250bd1dad3216f1b704,36,39),(0xa2757c705c29d85047f5a,36,42),(0x4446d2c2f17b7b353cc8d,38,52),(0x13f8a419a6cd8d33471b17,38,54),(0x1f883e56afe29f0f5574e,38,58),(0x441664267c950966d9637,38,59),(0xf1285862b1b0c89b4aa65,40,53),(0xb61aafd4a6b399b84a72f,40,54),(0x564b95aa8c5b639371abe,41,43),(0x64e6f01df8f8411b668e4,41,46),(0xfae964282291c079f9ec,41,52),(0x4b02bcdcb411978d78cb8,41,53),(0xc1b137035f749f39629a3,41,59),(0x798de0074828443e04e7a,42,44),(0x63e6ee29da488a339487,42,45),(0x106eaf895a19462a447ff,42,46),(0x98c875ce61e66a932ac6f,42,54),(0xa6faad697636ab44c3a73,52,52)]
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
theorem conclusion : AffineWireTree.Solves t18371 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18371

namespace W113Vega13.C00.N18373
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18373
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18373.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x19ec1e2d8a0344,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0xa5d6c66b1698,0x1011012000011,[.raw 2 0x1d77ff5 21 0x12b02053a05380536052c0420021f021a02111411]⟩,⟨2,0x26e30b2f6d89c,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0x1a7b2f626cc006,0x1001010121100,[.raw 2 0x1f7775f 10 0x13c0202040130022404]⟩,⟨2,0xd0e59eb21119f,0x100102111100,[.raw 2 0x37df55f 21 0x53a05380536052c0420021f021a02111411012b02]⟩,⟨2,0x133280aa052d9e,0x1100120111100,[.raw 2 0x17df55f 17 0x53a0a38022102190218040f0f0d013402]⟩,⟨2,0x15fb0b01d03f90,0x111001020011,[.raw 2 0x357dff5 10 0x13002013c0224020206]⟩,⟨2,0x8d8b25cceec20,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x1f4e4059530b94,0x111021000011,[.raw 2 0x357dff5 14 0x1380134013006013c0224020206]⟩,⟨2,0xa300c4d59d1ec,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12e020c020a06013202]⟩,⟨2,0x658bb5a2bb579,0x100102111000,[.raw 2 0x37df57f 8 0x13202012b020204]⟩,⟨2,0x3cb65c210413e,0x101101010021,[.raw 2 0x375ddfd 19 0xa3905380536052e021f061d02180f0f013b02]⟩,⟨2,0x10e61700b6bd36,0x1010010101120,[.raw 2 0x1df775f 19 0x13b020a3905380536052e021f061d02180f0f]⟩,⟨2,0xf34b36fbc6816,0x100101211000,[.raw 2 0x37ddd7f 10 0x13202012e020c020a06]⟩,⟨2,0xb329efe73f5f,0x110101020111,[.raw 2 0x35ddfd5 10 0x1300224020206013c02]⟩,⟨2,0x4c0467df045a6,0x1110010002111,[.raw 2 0x15f7fd5 8 0x135020136020904]⟩,⟨2,0xfa0028e255c36,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x10384079ade979,0x110101020011,[.raw 2 0x35ddff5 10 0x130022404013c020204]⟩,⟨2,0x8e842cd723b00,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18373.length) := [(0x6b267250b5eab0,0,15),(0x4373abcd0b919c,0,24),(0x23adb92a456c30,0,26),(0xb1c905f114844,0,40),(0x7af3b13d95486,2,42),(0x492ad1d18d3382,9,46),(0x1db69b9ea8ecfc,12,33),(0xb69e5a6b8218e,12,57),(0x564a903cfa4a8,14,14),(0x10546d1de4434,14,31),(0xcf42e1b9e26c,14,39),(0x54903b636b5980,14,52),(0x1b2a8f3b66f372,14,58),(0x62ac7cf333412a,15,53),(0x3321b04c690e0a,17,44),(0x3077c657c6a1c2,17,46),(0x788d6f5524c0f0,17,53),(0x40ac71e8e0a398,17,54),(0x51cb81f1bec554,17,55),(0x236e1c381bfed2,17,56),(0x7ce8c95ce150,18,24),(0x17b50ed105ac6,18,46),(0x422b1a747c9862,18,57),(0x17a4c30d01b56c,18,58),(0x378ed1db566954,18,59),(0x49b1b9521c1400,18,60),(0x27163a5c63d88,21,22),(0x28d60fc2c89ed4,22,22),(0x4c5d0ea6a6434,22,25),(0x1522aabcc2790c,22,34),(0x143e53b4f5ce7c,22,36),(0x17e3632615a462,22,46),(0x7d4f5a100bbbfc,22,54),(0x599c6a4acb2bb8,22,55),(0x1e6ebde1445922,22,59),(0x2ea7407f42e044,24,24),(0x2a95f0e598434,24,40),(0x1d1315a2d12d8c,24,43),(0x665c35d6dd87f8,24,46),(0x68b69c0f29cf14,24,55),(0x1ff188a9fe6e4,24,56),(0x3ce78fa2efa28,24,60),(0x3779c2ffbfe032,26,53),(0x23def65692fc1c,27,53),(0x4315cd7ceed1b0,28,36),(0x17b50ed105ac6,28,53),(0x2ded9269557bd6,28,54),(0x202db5b5629c9c,29,29),(0x7dc87d2862ab8,29,32),(0x164508dc26e1d4,29,33),(0x308f879d4fb4c6,29,43),(0x90781e7008665e,29,55),(0x10a6503aa53708,31,32),(0x156a2d18bbf75a,31,53),(0x35a9e08edff66c,32,56),(0x4369a289cf1628,33,34),(0x242dde6049c3d0,33,53),(0x17e33a341e3016,33,55),(0x1cf606f8f1344,33,57),(0x483a720f498370,34,52),(0x438a9eaf83bf,38,52),(0xcb8655a5abaf2,38,54),(0xe9b25e022ed4,40,52),(0x44cc31bf4068f,42,52),(0x1d6548f4e55906,43,43),(0x6515e778c7e527,43,57),(0x3606ee26e8cfc3,46,52),(0x1e2b52b270ea6,49,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t18373 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18373

namespace W113Vega13.C00.N18374
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18374
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18374.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xc1f8ccac5ea7ea8,0x11021000011,[.raw 2 0x3d7dff5 17 0x13402053a0a38022102190218040f0f0d]⟩,⟨2,0x3c42623729825fa,0x11012000011,[.raw 2 0x3d77ff5 28 0x1340219386e37553673351e2c012620210a1a0c181615381101fa17]⟩,⟨2,0x5be0946f65d28ca,0x1011012000011,[.raw 2 0x1d77ff5 21 0x12b02053a05380536052c0420021f021a02111411]⟩,⟨2,0x63715f4b622274,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xab93859f8af032c,0x1100120111100,[.raw 2 0x17df55f 17 0x53a0a38022102190218040f0f0d013402]⟩,⟨2,0xaba25723e42ed8,0x1100102111100,[.raw 2 0x17df55f 28 0x19386e37553673351e2c012620210a1a0c181615381101fa17013402]⟩,⟨2,0x2541bfebf9acdd0,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12e020c020a06013202]⟩,⟨2,0x10b83c9819bbd314,0x100102111100,[.raw 2 0x37df55f 21 0x53a05380536052c0420021f021a02111411012b02]⟩,⟨2,0x18db0cdc82f2f83c,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0xad88d94bce78918,0x101001010021,[.raw 2 0x377ddfd 23 0x13a02193b322404210219021702150e140410020f4113]⟩,⟨2,0x292486af69ba724,0x201001010011,[.raw 2 0x3f7ddf5 8 0x13a020138020a04]⟩,⟨2,0xd6fcd27c9f26da0,0x110101211000,[.raw 2 0x35ddd7f 34 0x193b193764364b3519341932193002280127022664221e201e1d01af1b012e020c04]⟩,⟨2,0x1c286837f114e80,0x1110021000011,[.raw 2 0x15fdff5 23 0x1370135013406053505340532052e0220021d06180a0f]⟩,⟨2,0x169c1fb71a61f64,0x100101211000,[.raw 2 0x37ddd7f 10 0x13202012e020c020a06]⟩,⟨2,0x2d9788a33637f74,0x101002010011,[.raw 2 0x377fdf5 25 0x13a02053c0f380a3605351e2b0a240a200618021602151915]⟩,⟨2,0x12861088c4f8f5c,0x1110010002111,[.raw 2 0x15f7fd5 8 0x135020136020904]⟩,⟨2,0x3ccec4040acc208,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x1fcffd12c08a51a,0x111012000111,[.raw 2 0x3577fd5 27 0x53a053505341430192e01260220081f021b0a0e37150136020c04]⟩,⟨2,0x54185f471abb116,0x1111012000111,[.raw 2 0x1577fd5 22 0x22a0128012701261421141a3c0e0a0d01af11013602]⟩,⟨2,0xf97460066c5cbc,0x1111010002111,[.raw 2 0x1577fd5 8 0x135020904013602]⟩,⟨2,0x60c4d183e8f0dbc,0x1010110101120,[.raw 2 0x1dd775f 23 0x193b322404210219021702150e140410020f4113013a02]⟩,⟨2,0x623c2c07c2bc360,0x110102000111,[.raw 2 0x35dffd5 30 0x13c02643a19380196364b35192f7d2b0128042601962332180a0d01af17]⟩,⟨2,0x2cefef656f06820,0x1001012111000,[.raw 2 0x1f7757f 30 0x643a19380196364b35192f7d2b0128042601962332180a0d01af17013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18374.length) := [(0x298cd3be84f9de0,0,40),(0x69272fa0b95f1d0,10,40),(0xd251fb9f072b3b0,14,29),(0xf9d705b3a9ae2c,14,59),(0x4f5569262e99658,15,24),(0x3d14821e0fd0808,15,28),(0x61ab337215365cb4,15,53),(0x1584cbc9e4e8b430,15,58),(0x14417714b13c6df0,16,24),(0x33bf6e438835520,16,58),(0xece8a7ad0a15358,16,60),(0xc3fe6e8a71e3b20,17,34),(0x2f04ad52071e764,17,47),(0x3af9b5d3ced23070,17,53),(0x36a1e8b110282b0c,17,54),(0x1562cffb9ea2f6c,17,58),(0x62d76b166842da28,18,34),(0xbf9cec6de02fd68,18,53),(0x2da36a1b24e9a244,18,57),(0x20081d60f8c06568,19,24),(0x3471f4e9e5a3010,22,22),(0x5ae64dbe476fb00,22,43),(0x3c84c5c8daa7eaac,22,46),(0x5511c0054c727464,22,54),(0x55d134a34ae914f4,22,56),(0x311437f1fbff2390,22,59),(0x74d788260b27c30,24,24),(0x18401ab381c45e08,24,28),(0x3ac5bbca7e4d620,24,29),(0x14010db9d1605380,24,34),(0xe6a4296f68db70,24,40),(0x120a069ca200db8,24,41),(0x24db8541ca1cffac,24,46),(0x35d8ad63a68ce7d4,24,56),(0x189bb2b73875ef44,26,53),(0x1a4995e61e8ecd0,27,53),(0x16236c50efd78d0,28,36),(0xc7fcd65a4be6c44,28,53),(0x399b0631d3b02a90,28,54),(0x809eae41b75a9e4,28,55),(0xcfc022b898e1560,28,59),(0x198737bb71186a0,29,29),(0xcfb966e274cf868,29,33),(0x587ca9bf7af3bc,29,38),(0x22afdeca1f2ce94,29,40),(0x15c1af2bb1138018,29,44),(0x1e70260e52bbb330,29,45),(0x2a267977ca1625f4,31,53),(0xdc669bd19a55ed8,32,32),(0x502454b35beadfa8,32,56),(0x172871ab24115618,32,60),(0x544cf2ef942c4be8,33,34),(0x428c17b7014fbac,33,58),(0x6c7e3917bf75436,33,60),(0x6c7eef7d9e7dfe8c,34,52),(0x164d6c87ae6bcbe0,34,54),(0x6e10f1221739950,38,54),(0x2acfc8646fd1f10,39,60),(0x512e76a9ccaf07a,40,52),(0x34c66d37ae22aee,40,53),(0xced8feb9db8dae,40,54),(0x81a1d9b0c654a,42,52),(0x149d65823ea8057,42,60),(0x6acfcdb0bfebd44e,43,43),(0xfee05709dad3368,52,55),(0x164e56e8fca62d9a,53,58),(0x1da6cd02e952cb28,57,57),(0x357cd7be710e0597,60,60)]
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
theorem conclusion : AffineWireTree.Solves t18374 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18374

namespace W113Vega13.C00.N18375
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18375
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18375.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x70af301e96,0x1011012000011,[.raw 2 0x1d77ff5 25 0x12b02053605350a32052e052d052c02210220021804111915]⟩,⟨2,0x85dae295fe,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x612a640a60,0x1100120111100,[.raw 2 0x17df55f 25 0xf380a350a320a2c0a24021d041a0618040f040d2315013402]⟩,⟨2,0xc0c823a30,0x1020110101100,[.raw 2 0x1fd775f 6 0x13a02013002]⟩,⟨2,0x24bff7b6e,0x1100102111100,[.raw 2 0x17df55f 28 0x19386e37553673351e2c012620210a1a0c181615381101fa17013402]⟩,⟨2,0x4d9bc4cc8,0x2010110101100,[.raw 2 0x3dd775f 6 0x13a02013902]⟩,⟨2,0x197c812bc2,0x121001010011,[.raw 2 0x377ddf5 6 0x13002013a02]⟩,⟨2,0x3f782cb41c,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x212d0ee77a,0x110101211000,[.raw 2 0x35ddd7f 32 0x19377d364b351934323002280127022664221e20141d0a1001af19012e020c04]⟩,⟨2,0x1273d712d6,0x1120111100,[.raw 2 0x3f5f55f 23 0x53505340532052e0220021d06180a0f01370135013406]⟩,⟨2,0x1e63352614,0x111012000111,[.raw 2 0x3577fd5 23 0x5340530052e0220021f0218040e0a0b0f110136020c04]⟩,⟨2,0xdd252aa50,0x1111012000111,[.raw 2 0x1577fd5 22 0x12a01290128012701261421141a460e01af11013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18375.length) := [(0x59ef14568bc,0,4),(0x126ba3417f0,0,13),(0x935d1a0bf8,0,15),(0x3d92a76140,0,36),(0x33cce05bb4,2,14),(0x2fd510d10fa,2,54),(0x3b0c5136dba,2,55),(0x43c7859dfae,2,56),(0x2ede6e1d8dc,2,58),(0x5359e549d58,3,34),(0x15c0425d80,12,22),(0x883f408bf8,12,43),(0x12a1a4adcc,13,53),(0x6b0b1f2d88,14,22),(0x1cb4a2c864,14,35),(0x948b1840dc,14,46),(0x8683d9b7e6,14,52),(0xd1341a844c,14,53),(0xa2d6076d44,14,54),(0x1819e1f740,15,29),(0xf65fca8914,15,53),(0x125698ea28,16,24),(0x25ae3434c8,17,32),(0x146db9f218,17,44),(0x934617690a,17,46),(0x49ae8d05fc,17,47),(0x9639717bb6,17,53),(0xb86dd18ed8,17,54),(0x3909a012d8,17,56),(0x935d1a0bf8,18,34),(0x55ff14e63c,18,48),(0x584f7914a2,18,53),(0x30a270f8e6,18,54),(0x49ae8d05fc,18,57),(0x89f5d5821e,20,53),(0x4d5ffbb4ac,21,58),(0x38d89d95ac,22,43),(0x1c7c91f6458,22,46),(0x3f98b64888,22,53),(0x25e4695db1a,22,54),(0xb8ac0bc8ee,22,56),(0x59cc04aae4,22,57),(0x40f9d24314,24,24),(0x5d96fbaee8,24,29),(0x32d1296ba30,24,34),(0xaee9735f6c,24,36),(0x7f983b0dc,24,40),(0x859b37536,24,41),(0x415aa4f56,24,43),(0x16e8f0f606e,24,52),(0x13a2a23a9d2,24,54),(0x11aaa527e64,24,56),(0x28352572024,24,57),(0x6632c04296,26,53),(0x4040a150ce,26,58),(0xac6936190e,28,54),(0x54f6acab20,29,29),(0xc2ce45be9c,29,36),(0x2b373903c,29,40),(0x13a106baf30,29,44),(0x96a164e406,29,45),(0x7561f1f8ca,29,55),(0x671ba3a12e,29,56),(0x91f67ede4c,32,54),(0x977794ff2a,32,56),(0x61ff74dc0c,33,53),(0xbf1125164e,34,52),(0x1cf21843ae,34,54),(0xc554a8b8c,40,53),(0x1630042d31c,43,43),(0x3a109c20c1,43,58),(0x130cbe3a295,48,52),(0x601eebaa7c,48,56),(0x23a6eaf9a2e,57,57),(0x4187cfbd0e,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5868f10138,![0,0,4,0,3,-2,-1,-2,3,-2,0,3,-3])]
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
theorem conclusion : AffineWireTree.Solves t18375 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18375

namespace W113Vega13.C00.N18376
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18376
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18376.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x7194dde,0x1100120111100,[.raw 2 0x17df55f 25 0xf380a350a320a2c0a24021d041a0618040f040d2315013402]⟩,⟨2,0x5bc218,0x11021000011,[.raw 2 0x3d7dff5 25 0x134020f380a350a320a2c0a24021d041a0618040f040d2315]⟩,⟨2,0xb0641dc,0x1011012000011,[.raw 2 0x1d77ff5 25 0x12b02053605350a32052e052d052c02210220021804111915]⟩,⟨2,0xcc4f21c,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x48b7242,0x1020110101100,[.raw 2 0x1fd775f 8 0x139020c04013002]⟩,⟨2,0x1065f1e,0x1100102111100,[.raw 2 0x17df55f 28 0x19386e37553673351e2c012620210a1a0c181615381101fa17013402]⟩,⟨2,0x4e4b8e,0x100102111100,[.raw 2 0x37df55f 25 0x53605350a32052e052d052c02210220021804111915012b02]⟩,⟨2,0x16fa546,0x1120111100,[.raw 2 0x3f5f55f 21 0x53905320a30052e021f08180f0d01370135013406]⟩,⟨2,0x4754df2,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x1e89c46,0x121001010011,[.raw 2 0x377ddf5 8 0x130020139020c04]⟩,⟨2,0x518bc6e,0x110101211000,[.raw 2 0x35ddd7f 32 0x193919377d363235643003280127012632221e200a1d141001c819012e020c04]⟩,⟨2,0x56a5cf2,0x111012000111,[.raw 2 0x3577fd5 25 0x535053405320530052e0220021b0218040e0f130136020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18376.length) := [(0x1d32e160,0,13),(0xe9970b0,0,29),(0xd2d7898,0,43),(0x5884bf45,0,54),(0x247f99b8,0,55),(0x93213ebc,2,44),(0xcb6cde2,2,47),(0x2a9a83f8,2,55),(0x5b322fa2,2,56),(0x40e3d1dc,12,22),(0x32cc24f0,12,43),(0x230eb69,12,54),(0x45d0f0,13,24),(0x45024c0,14,22),(0xc6d0608,14,34),(0x3574ba0,14,35),(0x9bf5546,14,46),(0x12db9ff4,14,53),(0x12ed4597,14,54),(0x25494fce,15,53),(0xdb05b50,17,34),(0x2015912,17,44),(0x74cb858,17,47),(0x4097168,17,53),(0x2023b386,17,54),(0xbbbc226,17,56),(0x2b12a9c,18,24),(0x13ded420,18,34),(0x113c2268,18,48),(0x64f636,18,53),(0x6d4b47f,18,54),(0x4b54574,21,57),(0x19225ce,22,43),(0x3192fd70,22,46),(0x2a2b1b8,22,47),(0x1c360b48,22,53),(0x38a92d23,22,54),(0x1d963d64,22,56),(0x3df4b24,24,24),(0x19298b5c,24,29),(0x497312cc,24,34),(0xb6514a,24,40),(0x22cb7d26,24,46),(0x16fa3410,24,51),(0x12f5c028,24,52),(0x21ba6b54,24,53),(0x12d58493,24,54),(0x25ea483e,24,55),(0xf458a8,24,56),(0x98f5080,26,53),(0x10d72c32,28,53),(0x100f86d8,29,29),(0x55b2b10,29,34),(0x7c0d2ec,29,36),(0x42c02adc,29,44),(0x76c13ec,29,46),(0x322edcae,29,53),(0x11f4b053,29,54),(0x7b1de18,29,57),(0x1cb7bea4,32,54),(0xab9d124,32,57),(0x14c8e88a,33,53),(0x238cf4ba,34,52),(0x742c2878,34,54),(0xc0ddac,42,57),(0x333496d4,43,43),(0x252956f1,44,53),(0x130d2efc,45,57),(0xeccee68,46,53),(0x509797e4,48,52),(0x1fdeace6,48,56),(0x18a7f7c5,52,52),(0x235570d,52,57),(0xad81d0f,54,57),(0x24df78b,55,57),(0x24e4a885,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t18376 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18376

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve18376 : AffineWireTree.Solves t18376 goal := N18376.conclusion
theorem solve18375 : AffineWireTree.Solves t18375 goal := N18375.conclusion
theorem solve18374 : AffineWireTree.Solves t18374 goal := N18374.conclusion
theorem solve18373 : AffineWireTree.Solves t18373 goal := N18373.conclusion
theorem solve18372 : AffineWireTree.Solves t18372 goal := AffineWireTree.combine t18372 l18372 goal solve18373 solve18374
theorem solve18371 : AffineWireTree.Solves t18371 goal := N18371.conclusion
theorem solve18370 : AffineWireTree.Solves t18370 goal := AffineWireTree.combine t18370 l18370 goal solve18371 solve18372
theorem solve18369 : AffineWireTree.Solves t18369 goal := AffineWireTree.combine t18369 l18369 goal solve18370 solve18375
theorem solve18368 : AffineWireTree.Solves t18368 goal := AffineWireTree.combine t18368 l18368 goal solve18369 solve18376
theorem solve18367 : AffineWireTree.Solves t18367 goal := N18367.conclusion
theorem solve18366 : AffineWireTree.Solves t18366 goal := AffineWireTree.combine t18366 l18366 goal solve18367 solve18368
theorem solve18365 : AffineWireTree.Solves t18365 goal := N18365.conclusion
theorem solve18364 : AffineWireTree.Solves t18364 goal := AffineWireTree.combine t18364 l18364 goal solve18365 solve18366
theorem solve18363 : AffineWireTree.Solves t18363 goal := N18363.conclusion
theorem solve18362 : AffineWireTree.Solves t18362 goal := N18362.conclusion
theorem solve18361 : AffineWireTree.Solves t18361 goal := N18361.conclusion
theorem solve18360 : AffineWireTree.Solves t18360 goal := AffineWireTree.combine t18360 l18360 goal solve18361 solve18362
theorem solve18359 : AffineWireTree.Solves t18359 goal := N18359.conclusion
theorem solve18358 : AffineWireTree.Solves t18358 goal := N18358.conclusion
theorem solve18357 : AffineWireTree.Solves t18357 goal := AffineWireTree.combine t18357 l18357 goal solve18358 solve18359
theorem solve18356 : AffineWireTree.Solves t18356 goal := AffineWireTree.combine t18356 l18356 goal solve18357 solve18360
theorem solve18355 : AffineWireTree.Solves t18355 goal := N18355.conclusion
theorem solve18354 : AffineWireTree.Solves t18354 goal := N18354.conclusion
theorem solve18353 : AffineWireTree.Solves t18353 goal := AffineWireTree.combine t18353 l18353 goal solve18354 solve18355
theorem solve18352 : AffineWireTree.Solves t18352 goal := N18352.conclusion
theorem solve18351 : AffineWireTree.Solves t18351 goal := AffineWireTree.combine t18351 l18351 goal solve18352 solve18353
theorem solve18350 : AffineWireTree.Solves t18350 goal := N18350.conclusion
theorem solve18349 : AffineWireTree.Solves t18349 goal := N18349.conclusion
theorem solve18348 : AffineWireTree.Solves t18348 goal := N18348.conclusion
theorem solve18347 : AffineWireTree.Solves t18347 goal := AffineWireTree.combine t18347 l18347 goal solve18348 solve18349
theorem solve18346 : AffineWireTree.Solves t18346 goal := AffineWireTree.combine t18346 l18346 goal solve18347 solve18350
theorem solve18345 : AffineWireTree.Solves t18345 goal := AffineWireTree.combine t18345 l18345 goal solve18346 solve18351
theorem solve18344 : AffineWireTree.Solves t18344 goal := AffineWireTree.combine t18344 l18344 goal solve18345 solve18356
theorem solve18343 : AffineWireTree.Solves t18343 goal := AffineWireTree.combine t18343 l18343 goal solve18344 solve18363
theorem solve18342 : AffineWireTree.Solves t18342 goal := AffineWireTree.combine t18342 l18342 goal solve18343 solve18364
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
    have v18341 : Valid t18341 x := by
      refine push_valid 38 t18340 ⟨l18340, false⟩ x v18340 ?_
      change 0 ≤ evalLinear l18340 x
      rw [e18340]
      exact hpos 1731 (by decide)
    have e18341 : evalLinear l18341 x = signedMass w 7311 := eval_mask w 7311 l18341 (by decide +kernel)
    have v18342 : Valid t18342 x := by
      refine push_valid 38 t18341 ⟨l18341, false⟩ x v18341 ?_
      change 0 ≤ evalLinear l18341 x
      rw [e18341]
      exact hpos 7311 (by decide)
    exact solve18342 x (fun j => hw.nonneg _) (weights_mass w hw) v18342
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := W113Vega13.PhysicalCase.solution
