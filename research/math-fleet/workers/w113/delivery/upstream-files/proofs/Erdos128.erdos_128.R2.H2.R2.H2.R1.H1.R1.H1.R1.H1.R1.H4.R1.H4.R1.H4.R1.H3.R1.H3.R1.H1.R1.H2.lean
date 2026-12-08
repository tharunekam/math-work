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
def t18377 := AffineClosure.negative t18341 l18341
def l18377 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t18378 := AffineClosure.positive t18377 l18377
def l18378 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t18379 := AffineClosure.positive t18378 l18378
def l18379 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t18380 := AffineClosure.positive t18379 l18379
def l18380 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t18381 := AffineClosure.positive t18380 l18380
def t18382 := AffineClosure.negative t18380 l18380
def t18383 := AffineClosure.negative t18379 l18379
def l18383 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t18384 := AffineClosure.positive t18383 l18383
def t18385 := AffineClosure.negative t18383 l18383
def l18385 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t18386 := AffineClosure.positive t18385 l18385
def l18386 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t18387 := AffineClosure.positive t18386 l18386
def t18388 := AffineClosure.negative t18386 l18386
def t18389 := AffineClosure.negative t18385 l18385
def l18389 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t18390 := AffineClosure.positive t18389 l18389
def l18390 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t18391 := AffineClosure.positive t18390 l18390
def t18392 := AffineClosure.negative t18390 l18390
def t18393 := AffineClosure.negative t18389 l18389
def l18393 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,1,1,-1,-1]
def t18394 := AffineClosure.positive t18393 l18393
def l18394 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t18395 := AffineClosure.positive t18394 l18394
def l18395 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t18396 := AffineClosure.positive t18395 l18395
def t18397 := AffineClosure.negative t18395 l18395
def t18398 := AffineClosure.negative t18394 l18394
def l18398 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t18399 := AffineClosure.positive t18398 l18398
def l18399 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,-1]
def t18400 := AffineClosure.positive t18399 l18399
def l18400 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,-1,1]
def t18401 := AffineClosure.positive t18400 l18400
def l18401 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,-1]
def t18402 := AffineClosure.positive t18401 l18401
def t18403 := AffineClosure.negative t18401 l18401
def t18404 := AffineClosure.negative t18400 l18400
def l18404 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t18405 := AffineClosure.positive t18404 l18404
def t18406 := AffineClosure.negative t18404 l18404
def l18406 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,-1]
def t18407 := AffineClosure.positive t18406 l18406
def t18408 := AffineClosure.negative t18406 l18406
def t18409 := AffineClosure.negative t18399 l18399
def l18409 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t18410 := AffineClosure.positive t18409 l18409
def t18411 := AffineClosure.negative t18409 l18409
def t18412 := AffineClosure.negative t18398 l18398
def l18412 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t18413 := AffineClosure.positive t18412 l18412
def t18414 := AffineClosure.negative t18412 l18412
def t18415 := AffineClosure.negative t18393 l18393
def t18416 := AffineClosure.negative t18378 l18378
def l18416 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t18417 := AffineClosure.positive t18416 l18416
def l18417 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t18418 := AffineClosure.positive t18417 l18417
def l18418 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t18419 := AffineClosure.positive t18418 l18418
def t18420 := AffineClosure.negative t18418 l18418
def t18421 := AffineClosure.negative t18417 l18417
def l18421 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t18422 := AffineClosure.positive t18421 l18421
def l18422 : Linear 13 := ![1,1,-1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t18423 := AffineClosure.positive t18422 l18422
def t18424 := AffineClosure.negative t18422 l18422
def l18424 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t18425 := AffineClosure.positive t18424 l18424
def t18426 := AffineClosure.negative t18424 l18424
def l18426 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t18427 := AffineClosure.positive t18426 l18426
def t18428 := AffineClosure.negative t18426 l18426
def t18429 := AffineClosure.negative t18421 l18421
def l18429 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,1]
def t18430 := AffineClosure.positive t18429 l18429
def l18430 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,1,1,1,1]
def t18431 := AffineClosure.positive t18430 l18430
def t18432 := AffineClosure.negative t18430 l18430
def t18433 := AffineClosure.negative t18429 l18429
def l18433 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,1,1,-1]
def t18434 := AffineClosure.positive t18433 l18433
def t18435 := AffineClosure.negative t18433 l18433
def t18436 := AffineClosure.negative t18416 l18416
def l18436 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,-1]
def t18437 := AffineClosure.positive t18436 l18436
def l18437 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t18438 := AffineClosure.positive t18437 l18437
def l18438 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t18439 := AffineClosure.positive t18438 l18438
def l18439 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t18440 := AffineClosure.positive t18439 l18439
def l18440 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t18441 := AffineClosure.positive t18440 l18440
def t18442 := AffineClosure.negative t18440 l18440
def l18442 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t18443 := AffineClosure.positive t18442 l18442
def t18444 := AffineClosure.negative t18442 l18442
def l18444 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,1]
def t18445 := AffineClosure.positive t18444 l18444
def t18446 := AffineClosure.negative t18444 l18444
def t18447 := AffineClosure.negative t18439 l18439
def l18447 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t18448 := AffineClosure.positive t18447 l18447
def t18449 := AffineClosure.negative t18447 l18447
def t18450 := AffineClosure.negative t18438 l18438
def l18450 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t18451 := AffineClosure.positive t18450 l18450
def l18451 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t18452 := AffineClosure.positive t18451 l18451
def l18452 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,1]
def t18453 := AffineClosure.positive t18452 l18452
def t18454 := AffineClosure.negative t18452 l18452
def t18455 := AffineClosure.negative t18451 l18451
def t18456 := AffineClosure.negative t18450 l18450
def t18457 := AffineClosure.negative t18437 l18437
def l18457 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t18458 := AffineClosure.positive t18457 l18457
def t18459 := AffineClosure.negative t18457 l18457
def l18459 : Linear 13 := ![-1,-1,-1,-1,1,-1,1,-1,1,1,1,1,1]
def t18460 := AffineClosure.positive t18459 l18459
def t18461 := AffineClosure.negative t18459 l18459
def l18461 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t18462 := AffineClosure.positive t18461 l18461
def t18463 := AffineClosure.negative t18461 l18461
def t18464 := AffineClosure.negative t18436 l18436
def l18464 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t18465 := AffineClosure.positive t18464 l18464
def t18466 := AffineClosure.negative t18464 l18464
end W113Vega13.C00

namespace W113Vega13.C00.N18381
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18381
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18381.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,66756,0x1100120111100,[.raw 2 0x17df55f 10 0x1390224020b06013402]⟩,⟨2,64886,0x1102111000,[.raw 2 0x3f5f57f 12 0x1370135013206012d020c04]⟩,⟨2,14443,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1350201370132012d020c08]⟩,⟨2,22523,0x1100102111100,[.raw 2 0x17df55f 12 0x1370132012c020c08013402]⟩,⟨2,66665,0x1001010200111,[.raw 2 0x1f77fd5 10 0x12e020c040132020a04]⟩,⟨2,0x1b2cb,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,59319,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x1cc33,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390224040134020b04]⟩,⟨2,0x26ae8,0x11021000011,[.raw 2 0x3d7dff5 10 0x1340201390224020b06]⟩,⟨2,82183,0x11012000011,[.raw 2 0x3d77ff5 12 0x1340201370132012c020c08]⟩,⟨2,10155,0x1001010121100,[.raw 2 0x1f7775f 8 0x139020130022404]⟩,⟨2,74721,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404013902]⟩,⟨2,80771,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩,⟨2,70020,0x2101110000,[.raw 2 0x3fdd5ff 8 0x135020137020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18381.length) := [(3545,0,0),(7230,0,1),(5909,0,2),(6740,0,3),(7252,0,4),(5979,0,5),(6450,0,6),(7203,0,7),(6479,0,8),(6489,0,9),(6761,0,10),(7748,0,11),(0x2b69b,0,12),(0x2d704,0,13),(0x2b1eb,0,43),(0xf269f,0,47),(0x5fb6c,0,50),(0x914ff,0,53),(0x1459b6,0,57),(4175,1,1),(6347,1,2),(7820,1,3),(7480,1,4),(5588,1,5),(5768,1,6),(7097,1,7),(6612,1,8),(6629,1,9),(5879,1,10),(7976,1,11),(6617,1,12),(4258,2,2),(7945,2,3),(6181,2,4),(6707,2,5),(7245,2,6),(6934,2,7),(6812,2,8),(6817,2,9),(5568,2,10),(4871,2,11),(6804,2,12),(0x355ca0,2,36),(3946,3,3),(7524,3,4),(6131,3,5),(6674,3,6),(6561,3,7),(6596,3,8),(6572,3,9),(4775,3,10),(6870,3,11),(6525,3,12),(3788,4,4),(5927,4,5),(5992,4,6),(7947,4,7),(6379,4,8),(6375,4,9),(6065,4,10),(6872,4,11),(7249,4,12),(3238,5,5),(7899,5,6),(7225,5,7),(6614,5,8),(6568,5,9),(7687,5,10),(6097,5,11),(7130,5,12),(3129,6,6),(6257,6,7),(6970,6,8),(6946,6,9),(7141,6,10),(5572,6,11),(6508,6,12),(2947,7,7),(6296,7,8),(6311,7,9),(6122,7,10),(7535,7,11),(6607,7,12),(3302,8,8),(6582,8,9),(7392,8,10),(7349,8,11),(6761,8,12),(3290,9,9),(7445,9,10),(7369,9,11),(6764,9,12),(3544,10,10),(5757,10,11),(6078,10,12),(0x1619ff,10,36),(0x89533,10,50),(3597,11,11),(5823,11,12),(0x882b1,11,56),(0x206463,12,12),(47290,12,26),(0xb18b7,12,33),(0x10fffb,12,34),(0x1a7b2,12,35),(0x3f313,12,48),(0x2040fe,12,54),(0xa050f,12,55),(0x4f503,12,56),(0x48a8f,14,50),(47356,14,54),(0xc8402,15,36),(0x1e60f,18,35),(0x1d546,18,54),(0x5cbfc,24,35),(0xbcccc,24,36),(46403,24,50),(96530,26,56),(0x31d4e,28,36),(1857,29,36),(0x1a2be,29,50),(0x5fd7a,32,36),(0x67ae2,32,50),(0xc67bc,33,36),(0x2345a5,34,36),(0x3fb44,34,46),(0x67629,34,47),(0x14e9d1,34,50),(0x6be35,34,56),(52031,35,43),(86607,35,47),(0x2cc27d,35,55),(0xeba6a,36,54),(0x260ff,36,55),(0x2138b5,36,56),(0x1ca5e,43,54),(0x497fc,44,56),(0x6926e,45,54),(38139,45,56),(0x2419b,46,46),(0x3ea08,46,47),(80454,46,53),(64754,46,54),(0x1edb4,46,56),(0x958a1,50,53),(0xee4c9,50,54),(0x9502d,50,55),(0x128b39,50,56),(0x1f9c37,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(84,![18,-5,-12,0,40,-17,-23,32,-5,-5,-10,15,-6]),(285,![26,28,27,-17,13,-9,3,-40,5,5,-32,29,10]),(6502,![1,-1,2,3,0,0,-2,-1,-1,-1,4,4,0]),(318,![7,-6,16,33,-4,-2,-18,-15,-12,-12,40,35,-1]),(127,![2,-6,-29,-40,0,13,-4,-10,3,3,22,20,1]),(394,![0,15,-17,2,-9,-40,40,10,-4,-4,9,16,3]),(127,![21,40,-18,20,28,-24,-23,20,-3,-3,-30,22,2]),(82,![9,1,-40,-2,-17,16,4,29,2,2,-10,-34,-10]),(977,![1,-14,25,40,-17,18,-17,28,-19,-19,3,3,4]),(209,![5,-6,-20,-5,-20,-8,5,11,-2,-2,23,40,-16]),(850,![34,2,-10,5,30,-20,-31,2,2,2,-2,40,0]),(1149,![17,7,-11,9,10,7,-18,16,10,10,-31,-40,-4]),(44,![7,6,39,6,3,40,-18,-23,-14,-14,-18,8,14]),(252,![7,-1,-19,-40,24,15,13,-37,7,7,-4,-5,-12]),(173,![15,18,5,-19,40,-30,-9,3,5,5,-30,31,8]),(470,![14,-17,-26,-33,29,23,1,5,-1,-1,-10,-40,7]),(772,![7,3,-40,-20,-5,-15,17,-11,6,6,30,20,-17])]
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
theorem conclusion : AffineWireTree.Solves t18381 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18381

namespace W113Vega13.C00.N18382
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18382
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18382.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3642f63fb2a0de,0x12011000011,[.raw 2 0x3df5ff5 10 0x1340201380137012c06]⟩,⟨2,0xd03b45920c6de,0x11012000011,[.raw 2 0x3d77ff5 12 0x1340201370132012c020c08]⟩,⟨2,0x1653f31aed4a74,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xf0592ed8a427e,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,0x3603ef0065efd4,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201370132012c06]⟩,⟨2,0x23b5aac822704,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x6d219f047693a,0x1102111000,[.raw 2 0x3f5f57f 12 0x1370135013206012d020c04]⟩,⟨2,0x11dbe20fa990f2,0x100102111100,[.raw 2 0x37df55f 10 0x1370132012c06012b02]⟩,⟨2,0x25207d4929ad30,0x1001010111120,[.raw 2 0x1f7755f 8 0x12f020404013902]⟩,⟨2,0x1e721ede823e86,0x110101211000,[.raw 2 0x35ddd7f 25 0x5390538053605340f32052b04200216040f1413012e020c04]⟩,⟨2,0x3dda0bb92b28e6,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x99ebc45547606,0x110101000021,[.raw 2 0x35ddffd 8 0x13902012f020404]⟩,⟨2,0x105fced49be4cc,0x1110012000111,[.raw 2 0x15f7fd5 12 0x12d020c0401370135013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18382.length) := [(0xbf2ec9de60f054,0,13),(0x1046a34c0e2b44,0,26),(0x51f2ad3347a34,0,33),(0x1765f43d11d7b8,0,50),(0x765be5de7bb448,3,33),(0x2b27120d05084,11,11),(0xaffda7d742d24,11,26),(0x612053651dd03c,11,46),(0x5c8d32cadba7e0,12,13),(0x156ebc400960c,12,16),(0x177bd25f18c01b6,12,51),(0x1a7145c6c58af4,13,13),(0x19cd9ed552ff5c,13,46),(0x7d4773f29f8f28,13,57),(0x1b330d7fe99488,14,44),(0x57ae5bfdc591b2,14,47),(0x3e25a0319ed79a,14,50),(0x21fbf016946c00,15,15),(0xd08f8f7140c48,15,16),(0x555d60cedf4b70,15,36),(0x2406af72b713e,15,40),(0xf90b21384dab8,15,47),(0x123bca7f0f1f15c,15,52),(0x4b182c5fd4a672,15,55),(0x5597387d0a95e,16,55),(0x42dd56018c97a0,17,44),(0xab2e70fa152bc,18,54),(0xab75e2004b06,18,56),(0x1ad645144f3ae,18,57),(0x17af66b9e88104,19,57),(0x95bfb4ba0bcb0,20,35),(0x1bdce178e09794,21,35),(0xb4bdfdd4b8ac78,22,35),(0x23f4883d9ae470,22,36),(0x837c15861e3728,24,35),(0xaceb2c1dbe945c,24,56),(0xffcc97bf1eb9e,25,54),(0x22b302763c4b5c,25,57),(0x108e517ce31e17c,26,35),(0x37975687267c56,26,55),(0xdd7325cdeb570,26,56),(0x1a1cbe02611060,31,35),(0xa2eef33465f58,32,32),(0x108a0d44a998b3a,32,50),(0x4ad516637d7500,32,57),(0x10b1d8c7030414,33,33),(0xfa5265d2d3581c,33,35),(0x45a6e0b284291e,33,45),(0x221bbe58725458,33,50),(0x9ad0d1ddff1962,33,57),(0x60d31b1eca04,34,40),(0x88c14a14bab21c,34,45),(0x3ada0cb1f40dd1e,34,50),(0x124a55ec807175e,34,52),(0x581798f1372f40,35,36),(0xa568a8b881a0,36,40),(0x214363229f1d23e,36,55),(0xae0e50728afd,39,57),(0xd5362124cebb8,42,57),(0x505bc01e0b9485,43,54),(0x2e105507564934,44,44),(0xdca146b48aeb1,44,56),(0x167d854e4656bf,45,48),(0x1a124d73091ba44,45,55),(0x1e4cf1865e7f2c9,45,56),(0x2b62e287593ce,46,46),(0x8c1457bab92ca3,46,56),(0x6552902656fe0a,48,50),(0x18ed6a22cb7ee4c,50,54),(0xf709ec65befa48,50,55),(0xe14fa4268d7a3d,50,56),(0x6af4953b72e946,51,54),(0x1d7ab9addb215c7,51,56),(0x202a181a1086966,52,52),(0x9a5e591af6d49,53,53),(0x4c79793d75342,54,54),(0x128735568970432,56,56),(0x346ad55333c701,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t18382 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18382

namespace W113Vega13.C00.N18384
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18384.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,40940,0x1001020111000,[.raw 2 0x1f7f57f 21 0x139023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,61693,0x1001010121000,[.raw 2 0x1f7777f 19 0x139020538052e052c0421041d020f140c0f0f]⟩,⟨2,0x24426,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,64283,0x1102111000,[.raw 2 0x3f5f57f 12 0x1370135013206012d020c04]⟩,⟨2,36175,0x1001010200111,[.raw 2 0x1f77fd5 10 0x12e020c040132020a04]⟩,⟨2,63346,0x11021000011,[.raw 2 0x3d7dff5 14 0x1340201390137012c0224020b0a]⟩,⟨2,15441,0x111021000011,[.raw 2 0x357dff5 14 0x134020b0401390137012c022408]⟩,⟨2,31440,0x1001010121100,[.raw 2 0x1f7775f 12 0x1390137012c060130022404]⟩,⟨2,0x259cb,0x11012000011,[.raw 2 0x3d77ff5 12 0x1340201370132012c020c08]⟩,⟨2,6154,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201370132012c06]⟩,⟨2,82064,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1350201370132012d020c08]⟩,⟨2,72575,0x1010010201111,[.raw 2 0x1df7f55 12 0x13702240223060135020b04]⟩,⟨2,42567,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,24210,0x1110210001111,[.raw 2 0x15f7f55 10 0x1370224020b06013502]⟩,⟨2,14381,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩,⟨2,812,0x10010201111,[.raw 2 0x3df7f55 16 0x138013701320222080135020c020b06]⟩,⟨2,18223,0x1000120111100,[.raw 2 0x1fdf55f 14 0x1390137012c0224080134020b04]⟩,⟨2,33243,0x2101110000,[.raw 2 0x3fdd5ff 8 0x135020137020b04]⟩,⟨2,89876,0x1100120111100,[.raw 2 0x17df55f 14 0x1390137012c0224020b0a013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18384.length) := [(14766,0,0),(29496,0,1),(28970,0,2),(28369,0,3),(29913,0,4),(29188,0,5),(29242,0,6),(29576,0,7),(29904,0,8),(29677,0,9),(29033,0,10),(29594,0,11),(29412,0,12),(0x78654,0,47),(14736,1,1),(29202,1,2),(29060,1,3),(29614,1,4),(29322,1,5),(29331,1,6),(29490,1,7),(29539,1,8),(29559,1,9),(29291,1,10),(29469,1,11),(29402,1,12),(14977,2,2),(30478,2,3),(28978,2,4),(29836,2,5),(29813,2,6),(28908,2,7),(29026,2,8),(29026,2,9),(29955,2,10),(29035,2,11),(29437,2,12),(15312,3,3),(28853,3,4),(30186,3,5),(30130,3,6),(28492,3,7),(29022,3,8),(28881,3,9),(29905,3,10),(28713,3,11),(29421,3,12),(14863,4,4),(29039,4,5),(28988,4,6),(29958,4,7),(29641,4,8),(29781,4,9),(28979,4,10),(29816,4,11),(29475,4,12),(14838,5,5),(29614,5,6),(29192,5,7),(29175,5,8),(29211,5,9),(29677,5,10),(29237,5,11),(29415,5,12),(14833,6,6),(29197,6,7),(29147,6,8),(29183,6,9),(29746,6,10),(29273,6,11),(29407,6,12),(14806,7,7),(29787,7,8),(29605,7,9),(29115,7,10),(29569,7,11),(29394,7,12),(14779,8,8),(29582,8,9),(29260,8,10),(29685,8,11),(29427,8,12),(14745,9,9),(29338,9,10),(29538,9,11),(29395,9,12),(14742,10,10),(70762,10,11),(29428,10,12),(0x12e91b,10,36),(14765,11,11),(29416,11,12),(10643,11,16),(14688,12,12),(0x31e14,12,17),(0x411a4,12,18),(0xc56f8,12,19),(0x14b063,12,24),(0x34c81,12,26),(0x3c134,12,29),(0xdf7a9,12,33),(0x87eb8,12,47),(0x1bfe79,12,54),(0x2d473e,12,55),(54245,14,16),(0x233db,15,34),(0x3ce5e,15,36),(0x394b9,16,34),(0x1dc6d,18,34),(6961,18,47),(0x1ff07,18,54),(40113,18,56),(39000,20,57),(0x6f16d,22,34),(0x3d999,22,57),(0x13192f,24,34),(0x37e6b,24,47),(0xd1191,24,50),(0x5f4ea,26,34),(16083,27,57),(33227,28,34),(65209,28,57),(0x1914f,29,44),(21018,29,54),(0x328a3,29,56),(0x36858,31,34),(0x9e171,32,36),(52642,32,50),(0x70d8a,33,34),(94478,34,36),(0xfa7e1,34,46),(0x786cf,34,50),(0x27d3d9,36,36),(30530,36,40),(0xd45ec,36,54),(0x455e2b,36,55),(0xe2d13,36,56),(16192,38,57),(6766,39,46),(16028,39,56),(102,40,47),(6997,40,54),(18832,40,57),(510,42,57),(0xdcdf9,43,46),(0x1ea79d,45,55),(0xbe2be,46,53),(0x4cc4a,46,55),(0x213d2,47,55),(5603,52,52),(86440,52,56),(0xc142d,52,57),(0x9709e,53,56),(0x24108,53,57),(0x197bd2,55,56),(0x1e45ad,55,57),(0x1e31a,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(78001,![0,2,3,2,4,-2,-2,-2,0,0,-1,1,0]),(1572,![21,8,-27,-40,21,-17,-17,20,14,14,-16,14,0]),(441,![12,-5,-32,10,26,-4,-4,-9,-6,-26,40,-7,0]),(36057,![4,1,0,4,-2,-2,-2,3,-2,1,0,2,0]),(50,![35,8,-2,40,-23,-16,-16,27,-17,6,3,23,0])]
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
theorem conclusion : AffineWireTree.Solves t18384 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18384

namespace W113Vega13.C00.N18387
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18387
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18387.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x79274,0x11012000011,[.raw 2 0x3d77ff5 10 0x13402012c020c020306]⟩,⟨2,6455,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x1fc3c,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,6145,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,9607,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13502012d020c020306]⟩,⟨2,18439,0x1101210000,[.raw 2 0x3f5ddff 12 0x13502012d0222020c020308]⟩,⟨2,0x19494,0x101101210000,[.raw 2 0x375ddff 12 0x135020b0401370224022306]⟩,⟨2,2174,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x135020c04012d020304]⟩,⟨2,74839,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c040135020304]⟩,⟨2,21730,0x1110012001111,[.raw 2 0x15f7f55 10 0x12d020c020306013502]⟩,⟨2,10260,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13702013202]⟩,⟨2,0x1d66b,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18387.length) := [(1736,0,0),(2726,0,1),(2325,0,2),(2990,0,3),(3458,0,4),(3042,0,5),(3013,0,6),(3686,0,7),(2883,0,8),(2790,0,9),(3369,0,10),(2459,0,11),(3304,0,12),(10897,0,15),(0x71987,0,16),(0x48db6,0,24),(0x580a9,0,29),(1684,1,1),(3702,1,2),(3149,1,3),(2677,1,4),(3022,1,5),(3063,1,6),(2453,1,7),(3133,1,8),(3194,1,9),(2762,1,10),(3448,1,11),(2897,1,12),(2061,2,2),(3134,2,3),(2156,2,4),(3015,2,5),(3094,2,6),(2025,2,7),(3329,2,8),(3450,2,9),(2460,2,10),(3979,2,11),(2644,2,12),(0x42da7,2,59),(1822,3,3),(2748,3,4),(3021,3,5),(3045,3,6),(2739,3,7),(3095,3,8),(3226,3,9),(2847,3,10),(3112,3,11),(3212,3,12),(1812,4,4),(2870,4,5),(2854,4,6),(4039,4,7),(2938,4,8),(2851,4,9),(3393,4,10),(2592,4,11),(3094,4,12),(0x13d16e,4,34),(1589,5,5),(3224,5,6),(2835,5,7),(2957,5,8),(2981,5,9),(3061,5,10),(2901,5,11),(3123,5,12),(1561,6,6),(2842,6,7),(2940,6,8),(2946,6,9),(3058,6,10),(2835,6,11),(3145,6,12),(2153,7,7),(2830,7,8),(2707,7,9),(3599,7,10),(2474,7,11),(3177,7,12),(0x567ebc,7,34),(0x21eae1,7,55),(1563,8,8),(3197,8,9),(2895,8,10),(3316,8,11),(2942,8,12),(1615,9,9),(2778,9,10),(3369,9,11),(2935,9,12),(0x17526e,9,59),(1672,10,10),(2610,10,11),(3163,10,12),(1924,11,11),(2664,11,12),(0x296817,11,54),(0x8165d,11,57),(1655,12,12),(0x4bd759,12,36),(0x9c87b,12,58),(0x11328e,14,36),(53646,14,46),(0x1bcb9,14,56),(0x89f86,14,59),(0x1a192,15,34),(0xa0574,15,36),(0x2cdad,15,55),(0x1d1f9,15,56),(0x98716,15,57),(80030,15,58),(0x483cd,17,59),(34619,18,24),(0x3aa21,21,34),(0x3ae54,22,34),(0x53cb3,23,34),(0x6f2ae,24,36),(0xba138,24,52),(0x40d58,24,54),(0x3b3bd,24,57),(0x19d95,24,58),(0x4aa81,24,59),(0x31aeb,26,34),(49310,27,34),(69264,28,34),(0x3ce6c,28,59),(0xc54b7,29,36),(0x26e22,29,50),(0x10385a,29,56),(0x77c80,29,59),(0x327cd,31,34),(2993,34,38),(0x1464b0,35,55),(25137,36,38),(28865,36,40),(0x55ef7,36,53),(0x4aa92a,36,54),(0x140c3f,36,55),(0x1576f8,36,57),(17571,40,52),(4621,40,54),(23466,40,58),(0x11c9f0,45,52),(0x45803,45,56),(0x89a0f,46,52),(53689,46,54),(0x7ca44,46,59),(0x58076,47,55),(0x8181a,50,53),(0xd25a8,50,54),(0x19a70,50,55),(0x1b51b6,50,57),(0x14e3db,52,52),(0x2260c,52,56),(0xf5b2a,54,59),(0x2114be,55,56),(0xb0292,55,59),(15078,56,56),(0x4d0ed,57,59),(0x28cce,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1a030,![0,1,2,1,-2,2,2,-4,-1,0,-1,-1,1]),(1189,![5,-6,-16,-14,23,-17,-17,40,6,2,5,10,-12]),(1157,![5,-18,31,14,22,14,14,-40,-18,-18,8,-14,16]),(72332,![2,-2,-4,0,2,0,0,3,-1,-2,2,-3,1]),(97,![25,-20,-40,-4,24,4,4,30,-12,-15,20,-35,15]),(1817,![6,0,-8,40,-1,-7,-7,0,5,11,-7,1,12]),(44126,![3,4,2,-1,-2,-2,-2,1,1,-4,2,0,4])]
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
theorem conclusion : AffineWireTree.Solves t18387 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18387

namespace W113Vega13.C00.N18388
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18388
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18388.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x57d4d,0x11012000011,[.raw 2 0x3d77ff5 10 0x13402012c020c020306]⟩,⟨2,29411,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x18c1b,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13502012d020c020306]⟩,⟨2,98291,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x1dfb8,0x20110101100,[.raw 2 0x3fd775f 8 0x13b020130020c04]⟩,⟨2,75033,0x1020110101100,[.raw 2 0x1fd775f 8 0x13b020c04013002]⟩,⟨2,72606,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,68558,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,31666,0x1110012000111,[.raw 2 0x15f7fd5 15 0x12d020c04013b013a013501310209]⟩,⟨2,35307,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩,⟨2,5160,0x1110012001111,[.raw 2 0x15f7f55 10 0x12d020c020306013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18388.length) := [(4966,0,0),(9936,0,1),(10167,0,2),(10269,0,3),(10121,0,4),(10369,0,5),(10472,0,6),(9946,0,7),(10173,0,8),(10172,0,9),(10022,0,10),(9723,0,11),(0xea582,0,12),(0x21645,0,13),(0x196a6,0,15),(0x19c4a,0,16),(0x29dd3,0,24),(0x529e0,0,34),(0x18c87c,0,36),(0xbc699,0,47),(0x79558,0,54),(4779,1,1),(10099,1,2),(10443,1,3),(10360,1,4),(10733,1,5),(10760,1,6),(9299,1,7),(10357,1,8),(10165,1,9),(9836,1,10),(9343,1,11),(9913,1,12),(4805,2,2),(10642,2,3),(10005,2,4),(10148,2,5),(10185,2,6),(10526,2,7),(10195,2,8),(10145,2,9),(10207,2,10),(9716,2,11),(9925,2,12),(0x19505e,2,36),(3912,3,3),(10471,3,4),(9376,3,5),(10017,3,6),(11200,3,7),(9394,3,8),(10402,3,9),(10737,3,10),(11004,3,11),(8997,3,12),(4961,4,4),(10042,4,5),(10025,4,6),(10535,4,7),(10126,4,8),(10128,4,9),(10212,4,10),(10157,4,11),(10172,4,12),(4731,5,5),(9644,5,6),(11268,5,7),(9788,5,8),(10229,5,9),(10571,5,10),(10907,5,11),(9896,5,12),(4743,6,6),(10829,6,7),(10059,6,8),(10124,6,9),(10428,6,10),(11024,6,11),(10668,6,12),(3951,7,7),(10887,7,8),(10033,7,9),(9417,7,10),(9410,7,11),(11035,7,12),(4906,8,8),(10245,8,9),(10435,8,10),(10434,8,11),(9629,8,12),(5062,9,9),(10081,9,10),(10100,9,11),(10359,9,12),(4958,10,10),(9827,10,11),(10473,10,12),(4357,11,11),(9600,11,12),(0x8d8fb,11,34),(0x1f2883,11,54),(59292,11,55),(0xcb1a8,11,56),(0x147065,11,57),(4201,12,12),(11085,12,24),(0x424a8e,12,34),(0x34604b,12,36),(0x1db933,12,55),(0x393e1,12,57),(61190,13,46),(0x2043d,13,55),(468,13,56),(92129,14,36),(0x7d286,14,58),(6858,15,36),(78271,15,55),(0x3d359,15,56),(0x2e5cb,15,57),(40642,16,59),(0x75cee,18,34),(70673,18,58),(0x1957b2,24,34),(0x1cf57,24,43),(96191,24,54),(0x44103,24,56),(0x21d31,24,57),(0xaa113,24,58),(36216,26,55),(0x2f14d,28,58),(0xa88f5,29,36),(0x371c9,29,56),(0xac889,31,34),(0xca0f4,32,36),(90257,32,58),(0x13ee31,34,45),(0x19cdd3,34,46),(0xf1b1d,34,47),(0x2a9cd3,34,50),(0xe14a0,34,59),(0x12a84c,35,59),(0x1d2fd9,36,48),(0x2498b7,36,54),(0x27b25e,36,55),(0x10cd28,36,57),(2085,40,58),(0x42f8f,44,54),(0x68434,44,57),(98219,45,54),(0x21105b,45,55),(0x459bf,45,56),(73582,45,59),(57910,46,46),(0x246e6,46,47),(0xbb233,46,52),(0x3280c,46,54),(0x3e38a,47,55),(0x106b89,48,58),(0x135dee,50,57),(91698,50,59),(0x11ae08,52,56),(0x4bc1f,54,58),(0x33857,55,58),(0x42b0e,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2870,![1,2,-2,-4,0,0,0,0,1,2,-2,-2,1]),(1911,![23,-5,-40,-20,11,-10,-12,37,-4,0,20,-9,-15]),(1015,![5,-10,29,-40,23,7,5,-37,0,3,-4,19,10]),(1418,![5,19,5,-37,-3,-25,-15,40,-17,4,15,27,-16]),(62254,![0,1,-1,-2,-2,1,0,1,1,3,-4,-1,1]),(109,![12,16,3,19,-3,-6,-22,-2,8,-4,0,26,40])]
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
theorem conclusion : AffineWireTree.Solves t18388 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18388

namespace W113Vega13.C00.N18391
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18391
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18391.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x34d85,0x11021000011,[.raw 2 0x3d7dff5 10 0x13402013c0224020b06]⟩,⟨2,50153,0x11012000011,[.raw 2 0x3d77ff5 12 0x13402013c01390132020c08]⟩,⟨2,15819,0x111021000011,[.raw 2 0x357dff5 10 0x134020b04013c022404]⟩,⟨2,19744,0x1001010111200,[.raw 2 0x1f7757f 6 0x13c02013902]⟩,⟨2,45510,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,3457,0x1001010121100,[.raw 2 0x1f7775f 8 0x13c020130022404]⟩,⟨2,7864,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013c0139013206]⟩,⟨2,0x20cd5,0x1020110101100,[.raw 2 0x1fd775f 10 0x13a0137013206013002]⟩,⟨2,0x2bec3,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1350201370132012d020c08]⟩,⟨2,45888,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404013c02]⟩,⟨2,1662,0x100102111100,[.raw 2 0x37df55f 10 0x13c0139013206012b02]⟩,⟨2,95593,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,7200,0x1001010201110,[.raw 2 0x1f77f57 12 0x12f02013a01320130020008]⟩,⟨2,75349,0x110101000211,[.raw 2 0x35ddff5 6 0x13902013c02]⟩,⟨2,10628,0x1001010200111,[.raw 2 0x1f77fd5 10 0x12e020c040132020a04]⟩,⟨2,10406,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩,⟨2,36842,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13c0224040134020b04]⟩,⟨2,20914,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13702013202]⟩,⟨2,22253,0x2101110000,[.raw 2 0x3fdd5ff 8 0x135020137020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18391.length) := [(14509,0,0),(28825,0,1),(29180,0,2),(29869,0,3),(28628,0,4),(29065,0,5),(29039,0,6),(29490,0,7),(29020,0,8),(28892,0,9),(28958,0,10),(29081,0,11),(0x15c980,0,12),(0x234423,0,34),(0x92af4,0,54),(14584,1,1),(29271,1,2),(28928,1,3),(29203,1,4),(28960,1,5),(29157,1,6),(28657,1,7),(29188,1,8),(28813,1,9),(28935,1,10),(28858,1,11),(29204,1,12),(14323,2,2),(27815,2,3),(29320,2,4),(29032,2,5),(29217,2,6),(28336,2,7),(29171,2,8),(29188,2,9),(29306,2,10),(29223,2,11),(28647,2,12),(14129,3,3),(28279,3,4),(29208,3,5),(29296,3,6),(29283,3,7),(29033,3,8),(29349,3,9),(29841,3,10),(30102,3,11),(28207,3,12),(0xe5718,3,35),(0xbb9bf,3,58),(15336,4,4),(28566,4,5),(28427,4,6),(28878,4,7),(28969,4,8),(28952,4,9),(28994,4,10),(28795,4,11),(28838,4,12),(14762,5,5),(29108,5,6),(28936,5,7),(28865,5,8),(29503,5,9),(28740,5,10),(28732,5,11),(29121,5,12),(14691,6,6),(28785,6,7),(29253,6,8),(28755,6,9),(28995,6,10),(28965,6,11),(29319,6,12),(14993,7,7),(28817,7,8),(29226,7,9),(29472,7,10),(29759,7,11),(28561,7,12),(14644,8,8),(28646,8,9),(29133,8,10),(29070,8,11),(29144,8,12),(14816,9,9),(28604,9,10),(28607,9,11),(29112,9,12),(14513,10,10),(29099,10,11),(29321,10,12),(14630,11,11),(29251,11,12),(0x4b35c,11,33),(0x1f26c1,11,34),(42003,11,54),(0x3ddd8,11,55),(14380,12,12),(96853,12,18),(0x19657,12,54),(0x1c086e,12,55),(0x6a336,12,59),(88503,13,57),(0x1e732,14,46),(0x2354a,14,59),(0x4a4d3,15,34),(26730,15,57),(26463,18,35),(5140,18,47),(0x3c217,18,50),(0x35dbc,18,56),(26591,18,58),(0x2bfcb,22,35),(7861,22,58),(0x1dd52c,24,34),(0x65cf8,24,59),(50219,26,58),(0xb0566,29,56),(0x7f1d5,29,59),(0xf6bde,32,36),(0x1d4a33,34,34),(0x1cc815,34,36),(0xd76fa,34,57),(0xb62c7,34,59),(0xf3886,35,47),(0x79886,35,50),(0x116ea8,35,52),(0x74545,36,48),(0x11a69a,36,54),(0x6b00f,36,55),(18132,36,57),(0x1321b7,36,58),(10282,40,59),(0x20e7e,43,46),(0x5bc2e,44,54),(0x2183c,44,57),(0x32083,46,47),(0x36b95,46,53),(77262,46,59),(24735,48,54),(0x374c1,49,58),(0x2ab12,50,52),(0x64b1e,50,53),(0xabda3,50,54),(0x15ac95,50,55),(0xcdfa0,50,57),(0x5351e,52,52),(0x75386,53,53),(0x1bdb3,54,56),(11383,54,57),(0x2d2dc,54,58),(0x23d2b3,55,56),(0xdb4c6,55,59),(0x50af2,56,57),(0x644c3,56,58),(0x44774,58,58),(10976,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(892,![0,8,5,-4,-40,22,24,-31,6,6,-10,-16,13]),(113,![19,-13,-19,32,-40,6,6,31,-3,2,11,23,-4]),(1292,![14,3,-26,-40,-3,4,5,-10,1,9,17,18,-21]),(820,![1,11,5,2,-3,-25,18,-10,23,-40,18,16,7])]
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
theorem conclusion : AffineWireTree.Solves t18391 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18391

namespace W113Vega13.C00.N18392
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18392
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18392.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x7cd09,0x11012000011,[.raw 2 0x3d77ff5 10 0x134020132020c020206]⟩,⟨2,65552,0x110101010021,[.raw 2 0x35dddfd 8 0x13c020404012f02]⟩,⟨2,58640,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,55581,0x1110012000111,[.raw 2 0x15f7fd5 12 0x12d020c0401370135013206]⟩,⟨2,15511,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020132020204]⟩,⟨2,68607,0x121001010011,[.raw 2 0x377ddf5 10 0x13002013a0137013206]⟩,⟨2,45593,0x110101000021,[.raw 2 0x35ddffd 8 0x13c02012f020404]⟩,⟨2,0x25243,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,7349,0x110101211000,[.raw 2 0x35ddd7f 33 0x4b3c193a4b377d3601e132022802270126322332221420280f01fa19012e020c04]⟩,⟨2,19796,0x1011012000111,[.raw 2 0x1d77fd5 27 0x53a0f380a3705360f2b02210418021502130411060e2817013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18392.length) := [(42258,0,0),(84657,0,1),(84883,0,2),(84503,0,3),(84564,0,4),(84777,0,5),(84726,0,6),(84298,0,7),(84724,0,8),(84715,0,9),(84485,0,10),(84593,0,11),(84829,0,12),(0x9c3a0,0,47),(0x93d97,0,48),(0xe3ead,0,54),(0x11b7f8,0,58),(42258,1,1),(84508,1,2),(84822,1,3),(84729,1,4),(84680,1,5),(84611,1,6),(84835,1,7),(84685,1,8),(84502,1,9),(84758,1,10),(84524,1,11),(84506,1,12),(41840,2,2),(84595,2,3),(85142,2,4),(84322,2,5),(84288,2,6),(85871,2,7),(84774,2,8),(84808,2,9),(84696,2,10),(84630,2,11),(84018,2,12),(0x182ce4,2,34),(41769,3,3),(84777,3,4),(84591,3,5),(84592,3,6),(84436,3,7),(85064,3,8),(85501,3,9),(83821,3,10),(84739,3,11),(84733,3,12),(42183,4,4),(84818,4,5),(84843,4,6),(84051,4,7),(84543,4,8),(84486,4,9),(84692,4,10),(84668,4,11),(84968,4,12),(42238,5,5),(84503,5,6),(85091,5,7),(84618,5,8),(84801,5,9),(84639,5,10),(84746,5,11),(84477,5,12),(42263,6,6),(85079,6,7),(84688,6,8),(84767,6,9),(84667,6,10),(84728,6,11),(84461,6,12),(41536,7,7),(84663,7,8),(84529,7,9),(84397,7,10),(84501,7,11),(85379,7,12),(0x139447,7,60),(42206,8,8),(84348,8,9),(85004,8,10),(84744,8,11),(84690,8,12),(41980,9,9),(85262,9,10),(84532,9,11),(84678,9,12),(42014,10,10),(84720,10,11),(84752,10,12),(42278,11,11),(84630,11,12),(0x5d336,11,33),(0x37832c,11,46),(0x2b37d9,11,54),(42142,12,12),(0x7aaf3,12,54),(0x207716,12,60),(38878,13,14),(0xb36a2,13,34),(1784,13,40),(0x23c3c,13,52),(0x434c9,13,55),(0x239bb,14,15),(0x46ee1,14,36),(14816,14,56),(0x7d6e9,14,59),(0x25494,15,34),(0x4b8bf,15,58),(0x44833,15,60),(0x238b2,16,35),(0x9404e,16,60),(0x580f7,17,34),(17302,17,50),(0x5e860,17,59),(0x2c587,18,59),(0x32a54,18,60),(1330,19,60),(0x3cf65,23,60),(0x1ddd6,26,60),(0x4d8e5,28,59),(0x2979b,31,60),(0x6fcc0,32,34),(0x707bb,32,44),(0x3dd98,32,50),(0x5c12e,32,59),(0x4c3b3,33,34),(0x1943b,33,58),(0x39a431,34,35),(81276,34,40),(0x41175,34,45),(0x31f41,34,55),(0x9fa43,34,56),(0xd7901,34,59),(0x54d232,35,36),(0xd5a6e,35,47),(0x2010f,35,50),(0x113874,35,59),(0x429bd4,36,48),(0x81e2d,36,54),(0x4ee6d2,36,55),(0x2285a2,36,60),(17106,40,56),(0xe6af8,44,60),(0x77551,45,54),(0x1b17e6,45,55),(0x2ea48,46,47),(0x189627,46,52),(35031,46,59),(0xf8c57,47,55),(0x2dc66a,48,56),(0xb881c,48,59),(0x151524,50,54),(0x15276d,50,55),(0x9173f,50,57),(0xe6127,50,58),(0x142b10,50,60),(0xbe65a,52,52),(0x28eb9,52,56),(38118,53,59),(0xe1ea1,54,59),(0xc35a9,55,56),(0x1dad43,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(3177,![9,-5,-32,3,16,-11,-11,40,1,4,5,2,-19]),(24403,![0,1,-2,2,-4,1,0,1,1,0,-2,0,1]),(1785,![5,-5,5,40,-6,3,3,3,-16,-31,30,-3,-1]),(64892,![2,0,-1,0,1,-1,-1,-1,1,0,1,-2,4]),(674,![14,31,24,0,-14,-24,-11,21,-33,18,3,40,19])]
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
theorem conclusion : AffineWireTree.Solves t18392 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18392

namespace W113Vega13.C00.N18396
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18396
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18396.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x65141,0x11012000011,[.raw 2 0x3d77ff5 23 0x13402053d0a380f32052f052c02210611020f280c1e13]⟩,⟨2,91432,0x20110101100,[.raw 2 0x3fd775f 12 0x13b01370132060130020c04]⟩,⟨2,0x1afc8,0x1020110101100,[.raw 2 0x1fd775f 10 0x13a0137013206013002]⟩,⟨2,41898,0x110012001111,[.raw 2 0x35f7f55 12 0x1370132012d060135020c04]⟩,⟨2,40350,0x1110210001111,[.raw 2 0x15f7f55 10 0x1370224020b06013502]⟩,⟨2,0x23d26,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,76969,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,47603,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,30469,0x110101210001,[.raw 2 0x35dddfd 29 0xf3e193d283b0f3a0a39193619320f300a2302130a12080d3219012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18396.length) := [(1834,0,0),(1548,0,1),(1287,0,2),(1184,0,3),(3073,0,4),(1802,0,5),(1500,0,6),(2928,0,7),(1940,0,8),(3263,0,9),(1518,0,10),(2566,0,11),(1591,0,12),(1223,1,1),(1937,1,2),(3020,1,3),(1905,1,4),(2471,1,5),(2371,1,6),(1644,1,7),(1870,1,8),(2185,1,9),(1808,1,10),(1506,1,11),(2607,1,12),(0x4e29f,1,61),(1331,2,2),(2047,2,3),(1264,2,4),(2677,2,5),(2119,2,6),(2211,2,7),(2359,2,8),(968,2,9),(2741,2,10),(2189,2,11),(1898,2,12),(1943,3,3),(1867,3,4),(2103,3,5),(2601,3,6),(1324,3,7),(1715,3,8),(2416,3,9),(1724,3,10),(1178,3,11),(0x4223b,3,12),(0x282fa3,3,50),(1416,4,4),(2232,4,5),(1922,4,6),(2321,4,7),(1818,4,8),(3057,4,9),(1337,4,10),(1993,4,11),(1822,4,12),(788,5,5),(2663,5,6),(1256,5,7),(2423,5,8),(1898,5,9),(2431,5,10),(2156,5,11),(2164,5,12),(1306,6,6),(1324,6,7),(2056,6,8),(1845,6,9),(1931,6,10),(1500,6,11),(2074,6,12),(1710,7,7),(2274,7,8),(2387,7,9),(2504,7,10),(3138,7,11),(2213,7,12),(1150,8,8),(1498,8,9),(2444,8,10),(2294,8,11),(1633,8,12),(1878,9,9),(1003,9,10),(1799,9,11),(2494,9,12),(1438,10,10),(2460,10,11),(1769,10,12),(1383,11,11),(1535,11,12),(0x148da8,11,46),(0x148d7a,11,54),(0x2e8f1d,11,57),(29209,11,60),(1670,12,12),(0x2ff8b9,12,55),(17646,12,59),(0x36e9ce,12,61),(11346,13,54),(0x244e4,13,60),(0x72392,13,62),(0x229f3,14,36),(9554,14,46),(0xad02a,14,47),(0x454e6,14,54),(55239,14,61),(28981,15,57),(89650,15,61),(0x72673,15,62),(0x20603,16,61),(1403,16,62),(0x30bb7,17,61),(0x7fbed,18,34),(23900,18,46),(48401,18,56),(0x1278b5,24,34),(0x32900,24,46),(0xa0e93,24,54),(0x3901b,24,57),(56186,24,62),(61555,25,61),(0x285e0,26,62),(45139,27,62),(495,28,56),(83712,29,62),(71045,31,62),(0x8a9ae,32,61),(32746,33,62),(0x28370d,34,36),(0xb8540,34,56),(33582,34,59),(0x123c40,35,36),(30163,35,50),(0x2d891,35,61),(0x23416f,36,48),(0x31b4c7,36,54),(0x215bb0,36,55),(0x1e300e,36,57),(0x13c5c6,36,58),(0x172c64,36,59),(0x30d9b,36,60),(0x1a49b,36,62),(21618,40,56),(0x8c073,44,60),(42669,44,61),(0x1833ed,45,54),(0x49007,46,46),(0xd6ebe,46,48),(91716,46,51),(0x11503f,46,55),(0xb48df,46,62),(0xc7285,47,47),(0xa8c65,47,50),(0x1a01ad,47,59),(0xba3c1,47,61),(0x99790,48,56),(0x31a50,50,55),(0xe7b5c,50,57),(0x84cea,50,60),(0xae087,55,56),(0x1996b3,55,62),(0xaeed4,56,59),(0x6d9c6,56,61),(0x3d14a,58,59),(0xd1a4d,59,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(70792,![1,0,-1,-2,4,-3,-3,4,1,1,-1,2,-1]),(256,![16,-3,-4,-31,25,3,22,-40,9,5,-9,-3,-39]),(909,![40,-18,-15,-30,19,-12,-22,33,-1,22,-6,21,-13]),(2041,![7,12,18,-13,21,-40,18,-30,14,8,10,12,0]),(1133,![12,14,-26,29,20,-4,5,-12,-17,40,-31,-21,23])]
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
theorem conclusion : AffineWireTree.Solves t18396 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18396

namespace W113Vega13.C00.N18397
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18397
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18397.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,18162,0x1102100111100,[.raw 2 0x17df55f 12 0x13e01370132020b08013402]⟩,⟨2,61641,0x1002100111100,[.raw 2 0x1fdf55f 12 0x13e01370132060134020b04]⟩,⟨2,0x1fce2,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x30a8f,0x20110101100,[.raw 2 0x3fd775f 12 0x13b01370132060130020c04]⟩,⟨2,0x18995,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x135020c0401370132012d06]⟩,⟨2,0x2321a,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,47356,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13e0137013206012d02]⟩,⟨2,13201,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,6576,0x1102111000,[.raw 2 0x3f5f57f 12 0x1370135013206012d020c04]⟩,⟨2,0x1eeac,0x12011000011,[.raw 2 0x3df5ff5 12 0x13402013e01370132020b08]⟩,⟨2,0x1e92e,0x11012000011,[.raw 2 0x3d77ff5 23 0x13402053d0a380f32052f052c02210611020f280c1e13]⟩,⟨2,2804,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,24156,0x110101210001,[.raw 2 0x35dddfd 12 0x13a01320130020008012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18397.length) := [(1306,0,0),(2784,0,1),(4301,0,2),(3163,0,3),(2782,0,4),(3948,0,5),(4104,0,6),(2374,0,7),(2610,0,8),(3313,0,9),(2952,0,10),(2063,0,11),(3660,0,12),(0xa4c9c,0,56),(1648,1,1),(3680,1,2),(3058,1,3),(2737,1,4),(3404,1,5),(3124,1,6),(2939,1,7),(3612,1,8),(3101,1,9),(3279,1,10),(3026,1,11),(3277,1,12),(1505,2,2),(3359,2,3),(3682,2,4),(2961,2,5),(2501,2,6),(3953,2,7),(2550,2,8),(3827,2,9),(2721,2,10),(5133,2,11),(1800,2,12),(1817,3,3),(3269,3,4),(3604,3,5),(2912,3,6),(3168,3,7),(3214,3,8),(3325,3,9),(3018,3,10),(3270,3,11),(0x1f2fb,3,12),(0x1125c7,3,56),(0x7a3b7,3,61),(0x5f330,3,62),(1374,4,4),(4136,4,5),(3366,4,6),(2921,4,7),(2967,4,8),(3130,4,9),(3261,4,10),(2577,4,11),(3628,4,12),(1327,5,5),(3524,5,6),(3396,5,7),(2666,5,8),(3719,5,9),(2750,5,10),(3533,5,11),(3023,5,12),(1427,6,6),(4182,6,7),(2100,6,8),(3421,6,9),(3448,6,10),(4889,6,11),(2089,6,12),(1123,7,7),(3486,7,8),(3027,7,9),(3212,7,10),(1452,7,11),(4231,7,12),(2888,8,8),(2263,8,9),(4007,8,10),(2572,8,11),(3710,8,12),(1843,9,9),(2750,9,10),(3619,9,11),(3093,9,12),(1873,10,10),(2626,10,11),(3735,10,12),(1204,11,11),(4413,11,12),(0x1ebedc,11,56),(1969,12,12),(0x1dd8c1,12,55),(0x81e5f,12,59),(0x166442,12,61),(0x28521,14,34),(0x4671e,14,54),(51689,14,61),(62661,15,18),(0x32def,15,36),(92721,15,46),(82473,15,52),(7057,15,60),(0x2f449,17,50),(0x1f717,17,61),(0x94f66,18,34),(0x96a73,18,35),(0x215af,18,50),(0x3d675,18,54),(0x42975,18,62),(40563,22,50),(0x83cdc,24,34),(0xbd14e,24,35),(0x7a5a1,24,50),(0x4a391,24,54),(42003,24,57),(0x3fc34,24,61),(0x2b467,26,50),(0x38803,31,34),(1951,31,50),(0x47105,31,61),(0x12c3fa,32,36),(0x2c8dd,33,36),(79054,33,50),(0x1fc7e,33,61),(0x737a5,34,36),(0x36400,34,46),(0x79012,34,56),(0xf3586,34,59),(0x4fc12,35,46),(0x68256,35,52),(0x26f6e4,36,54),(0xc8c75,36,59),(0xec7bc,36,62),(0x3f1d0,46,47),(0x2c07c,46,59),(0x4eefc,46,62),(0x82f18,47,47),(0x6346b,47,59),(0x3ac33,47,60),(0xa6009,47,61),(0xaad8d,48,56),(0x99bdb,50,55),(0x13d163,50,57),(0x7f744,50,60),(0x294b0,50,61),(85182,51,54),(0x27f9c,52,54),(59193,52,62),(0x16576f,55,56),(0xadc62,56,59),(0x70dc7,56,60),(0x5675c,56,61),(0x1c06a,60,62),(6224,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1078,![6,7,-3,-20,-10,-9,18,3,0,-17,17,-7,-40]),(582,![25,2,-34,-2,6,4,-38,38,0,-3,11,40,-29]),(276,![30,-12,-40,11,33,2,-12,30,-9,-3,2,-25,-7]),(0x34763,![2,1,-1,-4,3,-4,1,-2,2,1,0,2,0]),(369,![7,-9,1,4,7,6,22,-3,-40,13,-6,16,11]),(585,![32,12,-31,11,40,-35,1,19,-5,10,-8,14,-9]),(156,![13,1,31,-3,1,11,12,-8,-38,19,-25,7,-40]),(24470,![3,-1,3,-3,2,-3,1,-4,3,-1,0,1,2]),(443,![0,3,19,40,9,9,-28,-9,1,24,-31,14,40])]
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
theorem conclusion : AffineWireTree.Solves t18397 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18397

namespace W113Vega13.C00.N18402
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18402
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18402.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xa0c8c3027d46c110c,0x11012000011,[.raw 2 0x3d77ff5 10 0x134020132020c020206]⟩,⟨2,0x225c5f11f6c8343c2e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020132020204]⟩,⟨2,0x15c825190327598136,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x2676eb43123e103e4a,0x11021000011,[.raw 2 0x3d7dff5 14 0x134020141013e01320224020c0a]⟩,⟨2,0xbfe53e65e4630b2fc,0x111001020011,[.raw 2 0x357dff5 10 0x1300201410224020c06]⟩,⟨2,0x17af823c816094c6f4,0x110101000211,[.raw 2 0x35ddff5 8 0x139020141020c04]⟩,⟨2,0x1819fd5ef2abcdc298,0x110101020011,[.raw 2 0x35ddff5 10 0x1300224040141020c04]⟩,⟨2,0x1b48fa9c6d320c8830,0x1001010111200,[.raw 2 0x1f7757f 8 0x141020c04013902]⟩,⟨2,0xa23a38b73c40a0a8e,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xe9ed75e2fe623b33a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x10f21707628f33e088,0x1001010200111,[.raw 2 0x1f77fd5 31 0x12e020c040a400a3d05370f36283201281e221220061d0610020f140c4b19]⟩,⟨2,0x25dc824db6414bc0c,0x11010002111,[.raw 2 0x3d77fd5 8 0x13f020132020c04]⟩,⟨2,0x3098fc8d73aaeb8bc,0x11010200111,[.raw 2 0x3d77fd5 19 0x53b0a2e0220021d0416020d0f0d0132020c04]⟩,⟨2,0x1d728c64f9b5983c8e,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1350201370132012d020c08]⟩,⟨2,0x11c32d23b6eb6f9e0,0x1010200111,[.raw 2 0x3f77fd5 30 0x12e020a400a3d05370f36283201281e221220061d0610020f01aa0c4b19]⟩,⟨2,0xf8b51034308c68e3c,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x135020c0401370132012d06]⟩,⟨2,0x1e548a0a3362a0a0a8,0x20110101100,[.raw 2 0x3fd775f 12 0x13f013a0132060130020c04]⟩,⟨2,0x8c0d214fbdae9698c,0x1020110101100,[.raw 2 0x1fd775f 10 0x13a0137013206013002]⟩,⟨2,0x11b5aa0c6f2fbd0ba,0x110101211000,[.raw 2 0x35ddd7f 31 0xa400a3d05370f36283201281e221220061d0610020f140c4b19012e020c04]⟩,⟨2,0xcda7df0b9eed7d568,0x1110101211000,[.raw 2 0x15ddd7f 30 0xa400a3d05370f36283201281e221220061d0610020f01aa0c4b19012e02]⟩,⟨2,0x186c62eb6b91c3143e,0x1000120111100,[.raw 2 0x1fdf55f 14 0x1410224020c06013e0134013206]⟩,⟨2,0x38c4526484b51584,0x1000110121100,[.raw 2 0x1fd775f 10 0x1410224020c06013002]⟩,⟨2,0x1f9b2100ec8b1f294,0x1100120111100,[.raw 2 0x17df55f 14 0x141013e01320224020c0a013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18402.length) := [(0x8438037baa69ff09c,12,26),(0x197edc2a22e59e9728,13,54),(0x6e5410251fdfab77fe,13,62),(0x3dc4604fb5ca91992a,14,50),(0x14ddd748e6e733c134,14,61),(0x445466f29b57ac8d9a,14,64),(0x690810df2525bed074,15,34),(0x6d2680f41beb3e807c,16,35),(0x15cbd23b7830c6fc22,16,56),(0x121f1f7afd5df26270,18,25),(0x7077165df1df62106a,18,46),(0x1ed6fdddba301244de,18,53),(0x3365e68781924f6e4a,18,61),(0x14500db83aabc4362c,22,36),(0x281dc7785b31e2aca4,22,50),(0x625dbae88918960320,23,34),(0x818dde2829a5a91b9c,24,34),(0x30d5ef40dd3f588e0c,25,54),(0x1233ecea9db74f0174,25,62),(0x79d7117629f0be3f8,26,26),(0x69e1e487737ccb5294,26,34),(0x186ff76a9283aa34e4,28,50),(0x6d8b011a89bdf741e8,29,50),(0x4e834ce3dec74db86,29,64),(0xaba7198d1402a09c30,31,34),(0x34f3a2b6cafce85514,31,62),(0x2c16dcb5a42b66050e,31,64),(0x73328085e7fbba3df0,32,36),(0xac8275f83c81bc786a,32,50),(0x163c0712d2b628c8e2,32,57),(0xfcb098ff300ed1f9c,33,33),(0x8473bed4453ccc260,33,62),(0x4736574f4036fecb7c,33,64),(0x27c979d91d6bc2372,34,42),(0xcb70bae8d31c6cf6cc,34,59),(0x1ec42eb69e8a60eb4,35,42),(0x9e72a743cc48e09cbc,35,46),(0x14cbee47b2c0f10f16,35,57),(0x146003efd3ab524af18,35,60),(0x13ca0aa723da5490df8,36,54),(0x537d12b8fe43270a0a,36,55),(0x7a15daf85af7b486f,38,50),(0xd04437cf1f413c1,39,57),(0xa4f792b03775bbed6,40,64),(0x578404afd3b3035f86,44,60),(0x340c5bc4b42adfa900,45,62),(0x14f84298578d156efd7,45,63),(0x31a1d7627564707894,46,46),(0x417b3b1ecbac38b40c,46,47),(0x86ccaf7543d64cc8cb,46,61),(0x6112290bbe5b8d49b7,47,47),(0x4cdf6f2c608052cf0d,50,59),(0x7bc81b90ce5e869292,50,60),(0x50a5a81a42b8026927,50,62),(0x638cd8a2f3e3b51e70,50,63),(0x6b2c44d0006495266,56,60),(0xdc8891d99d6918c94b,56,61),(0x1507b2b536b1586878a,57,57),(0x79a7090a97ae18c205,57,58),(0x260f9404d3c5f6a67d,57,61),(0x1ae73ce92210a84c33,57,64),(0x33a402d26f76b7453e,58,64),(0x8c6c6fdbda1e8c7f98,59,59),(0x2a2f229242d1e98e1,59,64),(0x73c91d521b32dc727a,60,61),(0x5bdd5fe19d6a6305e7,60,64),(0x1f6c97470592394a02,61,61),(0x963a277845e032992,62,64),(0x122882ae10290a4485,64,64)]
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
theorem conclusion : AffineWireTree.Solves t18402 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18402

namespace W113Vega13.C00.N18403
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18403
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18403.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x4a03c,0x11012000011,[.raw 2 0x3d77ff5 10 0x134020132020c020206]⟩,⟨2,12802,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,3119,0x1210111100,[.raw 2 0x3f7755f 36 0x18c3f193d1e3b01c33201be2e01283620201f361d0a1a01d0180a0f220d03d11b014102]⟩,⟨2,0x241df,0x1001210110100,[.raw 2 0x1f775df 21 0x53e053a052c021d021906180f0d0141013f013206]⟩,⟨2,0x22125,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,26655,0x10012000111,[.raw 2 0x3df7fd5 21 0x13802053d0532053002180412021102100a0c0f11]⟩,⟨2,0x209e6,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x2a379,0x20110101100,[.raw 2 0x3fd775f 12 0x13f013a0132060130020c04]⟩,⟨2,60241,0x110101211000,[.raw 2 0x35ddd7f 27 0x541053d05371936233201280a220c200810020f3c15012e020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18403.length) := [(9009,0,0),(17852,0,1),(17731,0,2),(17831,0,3),(18032,0,4),(17737,0,5),(17845,0,6),(17796,0,7),(17893,0,8),(17921,0,9),(17739,0,10),(17910,0,11),(17789,0,12),(0x2d92f0,0,34),(0x13f8f7,0,35),(0xede75,0,47),(0xb6c15,0,54),(0xbeb26,0,56),(8944,1,1),(17909,1,2),(17907,1,3),(17854,1,4),(17841,1,5),(17847,1,6),(17712,1,7),(17841,1,8),(17841,1,9),(17818,1,10),(17867,1,11),(17861,1,12),(9045,2,2),(17990,2,3),(17703,2,4),(17906,2,5),(17860,2,6),(17619,2,7),(17808,2,8),(17790,2,9),(17875,2,10),(17852,2,11),(17930,2,12),(8966,3,3),(17829,3,4),(17829,3,5),(17858,3,6),(17675,3,7),(17835,3,8),(17836,3,9),(17856,3,10),(17915,3,11),(17872,3,12),(0x52083a,3,34),(9026,4,4),(17725,4,5),(17858,4,6),(17836,4,7),(17868,4,8),(17943,4,9),(17751,4,10),(17938,4,11),(17787,4,12),(0x3dd80,4,65),(8949,5,5),(17830,5,6),(17865,5,7),(17827,5,8),(17813,5,9),(17886,5,10),(17787,5,11),(17882,5,12),(8941,6,6),(17769,6,7),(17845,6,8),(17833,6,9),(17854,6,10),(17885,6,11),(17837,6,12),(9111,7,7),(17855,7,8),(17819,7,9),(17876,7,10),(17695,7,11),(17763,7,12),(8924,8,8),(17878,8,9),(17816,8,10),(17863,8,11),(17847,8,12),(8962,9,9),(17744,9,10),(17867,9,11),(17824,9,12),(8967,10,10),(17816,10,11),(17838,10,12),(8977,11,11),(17833,11,12),(0x590ecd,11,35),(94253,11,47),(0x9fae2,11,54),(0x29cfb1,11,63),(8938,12,12),(0x25cb86,12,46),(0x2e04d2,12,65),(80081,13,63),(0x23946,15,62),(0x7c8de,15,65),(8211,16,62),(0x24740,17,50),(31083,18,26),(0x357a3,18,34),(59879,18,61),(29220,18,64),(0x1d076,18,65),(0xadafc,24,34),(0xbacfc,24,35),(9216,24,65),(0x502a3,26,62),(0x3f1c4,29,65),(92061,31,34),(0x7e5c6,32,36),(0x23f9e,32,50),(62385,32,56),(52320,33,44),(0x342c2,33,56),(58113,33,59),(0x3ee88,33,65),(0x1593be,34,44),(0xc3842,34,46),(0x235142,34,50),(0x637ca,34,57),(0x187d53,34,59),(0x120611,34,63),(0x2eb707,35,36),(0x31fc7,35,46),(0x118f7b,35,50),(0x27da15,35,64),(0x15b63c,36,54),(0x2377d,36,57),(0x2c4682,36,63),(0x17980d,36,65),(16359,44,44),(0x8a353,44,62),(0x5c0ec,44,65),(79453,45,54),(0x6cf77,45,59),(0xca92f,45,63),(0x86e20,46,46),(98273,46,47),(0x1091bb,46,61),(0x3b449,46,62),(0x281b3,46,64),(0x444d5,47,59),(0xe2045,50,54),(0x78238,50,55),(0x231747,50,57),(17035,50,63),(0x628f8,51,54),(65445,54,64),(95204,54,65),(0xae1bd,56,59),(0x104fab,56,62),(0x23696,59,62),(0x3ae6d,59,64),(10935,61,61),(0x6917d,61,62),(62560,61,63),(0x3145f,61,64),(0x9cc7d,62,62),(0xf688d,63,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2055,![19,-12,-40,-22,22,-11,-5,37,6,7,-6,-5,-13]),(129,![0,0,28,9,32,-27,3,18,-17,-40,35,18,-28]),(1000,![36,13,-1,15,38,-22,7,-40,7,22,-23,28,-2])]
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
theorem conclusion : AffineWireTree.Solves t18403 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18403

namespace W113Vega13.C00.N18405
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18405
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18405.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,46697,0x1102100111100,[.raw 2 0x17df55f 12 0x14001370132020c08013402]⟩,⟨2,5359,0x1001210101100,[.raw 2 0x1f7775f 18 0x1410140013d01370132020c0c0130022404]⟩,⟨2,0x3c4b7,0x20110101100,[.raw 2 0x3fd775f 12 0x13f013a0132060130020c04]⟩,⟨2,14633,0x1102111000,[.raw 2 0x3f5f57f 15 0x13f0135013201310209012d020c04]⟩,⟨2,45475,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,56944,0x1001010200111,[.raw 2 0x1f77fd5 10 0x12e020c040132020a04]⟩,⟨2,0x287e9,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1fa6d,0x12011000011,[.raw 2 0x3df5ff5 12 0x13402014001370132020c08]⟩,⟨2,98596,0x11012000011,[.raw 2 0x3d77ff5 10 0x134020132020c020206]⟩,⟨2,29585,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020132020204]⟩,⟨2,0x2374b,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,15008,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18405.length) := [(11809,0,0),(23953,0,1),(23946,0,2),(24177,0,3),(23696,0,4),(24342,0,5),(23892,0,6),(23870,0,7),(23479,0,8),(24379,0,9),(23660,0,10),(23937,0,11),(24046,0,12),(0x229b1,0,24),(11774,1,1),(23196,1,2),(23451,1,3),(23780,1,4),(24098,1,5),(24063,1,6),(24330,1,7),(23906,1,8),(24266,1,9),(23717,1,10),(23670,1,11),(24006,1,12),(11228,2,2),(22989,2,3),(23572,2,4),(24382,2,5),(24232,2,6),(24668,2,7),(23840,2,8),(24659,2,9),(23447,2,10),(23364,2,11),(24094,2,12),(11381,3,3),(23527,3,4),(23633,3,5),(24349,3,6),(24215,3,7),(24808,3,8),(23671,3,9),(24136,3,10),(23359,3,11),(0x365c51,3,12),(11676,4,4),(24150,4,5),(24188,4,6),(23832,4,7),(24057,4,8),(24156,4,9),(23859,4,10),(23618,4,11),(24004,4,12),(11512,5,5),(23961,5,6),(23637,5,7),(24987,5,8),(22776,5,9),(24623,5,10),(23945,5,11),(23670,5,12),(11864,6,6),(23869,6,7),(23564,6,8),(23962,6,9),(23864,6,10),(24182,6,11),(23879,6,12),(11706,7,7),(24221,7,8),(23462,7,9),(24283,7,10),(24036,7,11),(23873,7,12),(11139,8,8),(25227,8,9),(23005,8,10),(24188,8,11),(24163,8,12),(11218,9,9),(24891,9,10),(24018,9,11),(23624,9,12),(11619,10,10),(23899,10,11),(24101,10,12),(11810,11,11),(23955,11,12),(11942,12,12),(0x13c88d,12,17),(0x21969,12,24),(0x63760,12,56),(0x2046e9,12,63),(0x345e9,13,54),(81434,14,34),(16963,15,46),(98110,15,50),(0x4952f,15,57),(10382,15,61),(91762,15,62),(0x62a6b,17,34),(0x399d9,17,36),(0x743f2,17,50),(76037,18,36),(0x2637e,18,56),(96145,22,50),(0x87f0c,24,34),(0x86303,24,35),(0x1fa42,24,50),(0x1c229,24,54),(34165,24,57),(39580,24,65),(0x23398,26,50),(0x75fc0,26,62),(0x19a54,26,65),(0x27f5e,32,36),(0x30125,32,47),(0x6191d,32,50),(0x3968c,32,56),(0x5c80e,32,65),(0x116821,34,50),(0x2b258,34,56),(0x1c22e0,34,61),(0xa3792,34,63),(0x43e75,34,64),(0x323b05,34,65),(0x17fd01,35,47),(0x177497,35,50),(0x81b1d,35,56),(0x18c593,35,61),(0x1355ba,35,63),(0x28e8ec,35,65),(0x65e93,36,54),(0x2d282,36,57),(0x2c446,44,54),(34129,46,63),(0x4a88e,46,64),(0x45318,47,47),(20310,47,50),(0x2da5b,47,63),(0xc8812,47,65),(67361,48,64),(0x131772,50,55),(0xeec92,50,63),(0x12249d,50,64),(0xe1561,50,65),(0x44c60,54,56),(96361,54,64),(0x715bc,54,65),(0xb594d,55,56),(0x379a5,55,61),(0x13f3cd,55,65),(0x95132,56,57),(0x8970f,57,64),(0x4e48f,58,65),(0x5013e,59,61),(0xb6a70,61,63),(0x8403d,62,62),(0x525db,62,63),(0x235f6,63,65),(32516,65,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1310,![24,-10,-12,1,40,-14,-14,30,-8,-7,-3,10,-5]),(86446,![2,1,1,0,1,-2,1,-2,2,2,-4,-1,1]),(584,![17,15,7,-2,13,-19,11,-17,16,21,-40,-10,8]),(604,![6,-20,-40,-40,-15,-2,15,15,22,3,0,-20,2]),(1140,![12,9,19,-9,4,-31,3,-14,37,-40,27,1,-8])]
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
theorem conclusion : AffineWireTree.Solves t18405 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18405

namespace W113Vega13.C00.N18407
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18407
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18407.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 34 → CachedRows.Data := ![⟨2,0x57fa70c04cd8fdcc665e36,0x121001000011,[.raw 2 0x377dff5 21 0x142020a3a053605330532022102180216040f0f11]⟩,⟨2,0x7a761457f2104adef1602,0x1121001000011,[.raw 2 0x177dff5 31 0x142020c040a3f053d1e3b0f36053314320621041a0418021702160c0f2d19]⟩,⟨2,0x18a29c3e4c682ce49263bee,0x110201000011,[.raw 2 0x35fdff5 24 0x142022404012a01290128012701261421141a461801af11]⟩,⟨2,0x2cc81fb41449e40d07ea8a2,0x111002000011,[.raw 2 0x357fff5 31 0x14202233a28382333233214240221041a02190618021710110210060f411b]⟩,⟨2,0x1aab654e078c4553699d166,0x112001000011,[.raw 2 0x35fdff5 22 0x14202012a01290128012701261421141a461801af11]⟩,⟨2,0x16dc7fb431da03c4d5b3cba,0x1112001000011,[.raw 2 0x15fdff5 38 0x142020c04018c3f193d1e3b01c33201be2e01283620201f361d0a1a01d0180a0f220d03d11b]⟩,⟨2,0x85aa7fa0a457863b8282ce,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201370132012c06]⟩,⟨2,0xd2d09f8b4eafefd20026b8,0x110101000021,[.raw 2 0x35ddffd 21 0x14202240405410a2f0221021a02190218020f0f0f]⟩,⟨2,0x5bd2de317066e417429904,0x1110101000021,[.raw 2 0x15ddffd 27 0x1420224020c0605410540053f053d05380a32061a021802100f13]⟩,⟨2,0x1381c08086b377e9114c90,0x10011000211,[.raw 2 0x3df5ff5 12 0x13802014001370132020c08]⟩,⟨2,0x93bb61f1c5dd5fa095c9fa,0x1010011000211,[.raw 2 0x1df5ff5 12 0x138020c0401400137013206]⟩,⟨2,0x3b46f43fdb8bc64c5b1500,0x10011001211,[.raw 2 0x3df5f75 12 0x13801370132060140020c04]⟩,⟨2,0x5b100ed19ad06f75025ce2,0x110101011020,[.raw 2 0x35ddd7f 14 0x14101370132022408012e020c04]⟩,⟨2,0xa2f7370ac36804f78cdf1c,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1350201370132012d020c08]⟩,⟨2,0xf65e37cb5933f8ee99198,0x1102111000,[.raw 2 0x3f5f57f 15 0x13f0135013201310209012d020c04]⟩,⟨2,0x7ed4609e9ba571ed464e0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x7096397a120fbcde5ad53a,0x1102100111100,[.raw 2 0x17df55f 12 0x14001370132020c08013402]⟩,⟨2,0x18cf41ce6ca3dc01293318,0x121001010011,[.raw 2 0x377ddf5 10 0x13002013a0137013206]⟩,⟨2,0x1ac8fe364f423a0316a314,0x20110101100,[.raw 2 0x3fd775f 12 0x13f013a0132060130020c04]⟩,⟨2,0x3b423eaada6690df05b5c8,0x1020110101100,[.raw 2 0x1fd775f 10 0x13a0137013206013002]⟩,⟨2,0xf0ad1affb8011c17b2e2ec,0x1001010200111,[.raw 2 0x1f77fd5 25 0x12e020c040542053a05371e36283201280a200a10020f3c13]⟩,⟨2,0x4c23d35c136730b27648f8,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0xc144f60debdcd37616aae,0x110101211000,[.raw 2 0x35ddd7f 25 0x542053a05371e36283201280a200a10020f3c13012e020c04]⟩,⟨2,0x5128dd2e3c387358afa7b0,0x1110101211000,[.raw 2 0x15ddd7f 25 0x542053a05371e36283201280a200a10020f780c3c15012e02]⟩,⟨2,0x77a5c526ca198aecfa5528,0x1001010201110,[.raw 2 0x1f77f57 30 0x12f0237420f3a37360532412c03280182243223322204210c0f5a007819]⟩,⟨2,0x45a31dc1acccbbcef750aa,0x21010111100,[.raw 2 0x3f7755f 25 0xa42053f0538053605320a230618040f0a1101420224020c06]⟩,⟨2,0x18c3f509882f986885c2ba,0x10211000010,[.raw 2 0x3df5ff7 16 0x13d022404014001370132020c02000a]⟩,⟨2,0x12e806f9d78faf85a93e67a,0x110101200100,[.raw 2 0x35ddfdf 16 0x142013a01370132012c0a0133022204]⟩,⟨2,0x219a1d99ed359ebaf22a12,0x20011000111,[.raw 2 0x3ff5fd5 23 0x138021442053705360a320a240a220618040f140c0a13]⟩,⟨2,0x281e45dd4a5102fc70d7450,0x120101000011,[.raw 2 0x37ddff5 25 0x1420224040a4205380537053605320a230618040f0a0c0a13]⟩,⟨2,0x2aab22c8b9acf3918e68f2,0x1002110111100,[.raw 2 0x1fd755f 22 0x12a01290128012701261421141a461801af11014202]⟩,⟨2,0x1c9f5d30292b01f66b6468,0x1001010211011,[.raw 2 0x1f77d75 16 0x1330222040142013a01370132012c0a]⟩,⟨2,0xceb36cfdae723a7deddaf8,0x1010210101100,[.raw 2 0x1df775f 16 0x13a0137013206014201400133022408]⟩,⟨2,0x165c30dff1efed0fac0d22e,0x1100101112000,[.raw 2 0x17dd5ff 8 0x132020c04013f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18407.length) := [(0x452e84219c69e232a2a66e,0,40),(0x5196ec8752e8527c3aa406,12,41),(0x49b2ae49345313c193ac4c,13,13),(0x196fc4ef1d32efff85738,13,14),(0x132baa18869f948545538f0,13,33),(0xb1f6f26087d9961ea5447c,14,14),(0xc61a2723b63a06c068a6cc,15,15),(0xf6e17a0efe5f1e836d14a4,15,16),(0x1f3aa9b3fc990b988a8e04,15,40),(0xb525b4bb2164a5461654c,15,42),(0xa8086b56747ecfdae09736,15,45),(0x1313a9427a3cd298a83de64,16,26),(0x8266e8ce4d6addf65a0be0,16,45),(0x68249403f1ce60e4b63260,17,50),(0x1ac6254da1cda605d02834a,17,65),(0xc65ec4cf9fd46140650b10,18,24),(0xad8dee579b21184c31b4e,20,50),(0x1d5a36a43e23260f7d31310,22,56),(0x44f14bbb6c1138c0b14bcc,23,24),(0x1ef3844e276ef8f367d6064,24,24),(0x1172ee5daac1a9cc44a6db4,24,25),(0x1ccfd30b2e079bf292bf6a,24,39),(0x770018ce164ce9919e201e,24,49),(0x5963735f8b02a356348a188,24,53),(0x4e6376126c6aa448bd33ac,24,61),(0x28b85953e51f02e98964d04,25,26),(0x158b5ad575172ad9cc038f8,26,26),(0xaa8562771904acc783e578,27,61),(0x17762fb8d38995216916e20,27,65),(0x360576eafe82f53bd180f0e,28,50),(0x296caec92d5635cca52d12a,28,56),(0x4eb91e2e113eb4bdf9dc180,29,50),(0x807cfb3730207b7de62c,29,61),(0x56aa3c8e39e11d0048fa7c,30,33),(0x1f35ab459c321842ea4e94,31,63),(0x1c62a66cf9159d06255878c,32,33),(0x52b9b8c290d3838a0ee684,33,33),(0x6861a4ac14526c0f484dee6,33,45),(0x188ad70246e5d49769975b2,33,50),(0x267acec590b7bfa87307b8,33,56),(0x19eb87d8fd54b2227641afc,36,38),(0xd90e04fc03b09b88dedfda,38,50),(0x61d50a548c31e6b6cef8a1,38,56),(0x3085f6460d82f580b78754,38,61),(0x301639e97316acf93009aa,39,50),(0x4ed3dd38cb164dcfcd9079,39,56),(0x1d60584d7304250ce5acd3,39,64),(0x1812f294113d339046dca,40,40),(0x15edb0f6093a05595a1c4c,40,51),(0x1a8106f922774dbba89eb1,40,54),(0x33f7a980054dd7ace6ffa1,40,56),(0x4a82d84ac6e35eafd720f0,41,50),(0xf55bccc8f0523e7187580f,41,56),(0x116982a24d6f995a0b29b61,41,66),(0x71bc71abcf5499b4c96077,42,50),(0x35cd0ab8c4bdc3d7b0df40,42,56),(0x2ce7fd6d24f272dd736496,42,59),(0x5b1a43aabee6d44e692b616,53,53)]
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
theorem conclusion : AffineWireTree.Solves t18407 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18407

namespace W113Vega13.C00.N18408
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18408
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18408.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,56524,0x11012000011,[.raw 2 0x3d77ff5 12 0x1340201370132012c020c08]⟩,⟨2,57525,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201370132012c06]⟩,⟨2,0x22311,0x11021000011,[.raw 2 0x3d7dff5 8 0x134020142020b04]⟩,⟨2,43122,0x1100120111100,[.raw 2 0x17df55f 8 0x142020b04013402]⟩,⟨2,79768,0x1000120111100,[.raw 2 0x1fdf55f 8 0x142020134020b04]⟩,⟨2,88035,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,18727,0x1102111000,[.raw 2 0x3f5f57f 15 0x13f0135013201310209012d020c04]⟩,⟨2,0x23dee,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1350201370132012d020c08]⟩,⟨2,4189,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x135020c0401370132012d06]⟩,⟨2,33041,0x1001010200111,[.raw 2 0x1f77fd5 31 0x12e020c040f41143a053914370f36373201280a230a220421042004103719]⟩,⟨2,37628,0x1001010100121,[.raw 2 0x1f777dd 14 0x12e020c04014101370132022408]⟩,⟨2,29209,0x1000110121100,[.raw 2 0x1fd775f 6 0x14202013002]⟩,⟨2,0x1a192,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,30891,0x20110101100,[.raw 2 0x3fd775f 12 0x13b01370132060130020c04]⟩,⟨2,65747,0x110101011020,[.raw 2 0x35ddd7f 14 0x14101370132022408012e020c04]⟩,⟨2,27241,0x110210001111,[.raw 2 0x35f7f55 12 0x13f0224020b060135020c04]⟩,⟨2,6484,0x1110210001111,[.raw 2 0x15f7f55 10 0x1370224020b06013502]⟩,⟨2,27996,0x110101211000,[.raw 2 0x35ddd7f 31 0xf41143a053914370f36373201280a230a220421042004103719012e020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18408.length) := [(8499,0,0),(17835,0,1),(18119,0,2),(16934,0,3),(17704,0,4),(18933,0,5),(18580,0,6),(17801,0,7),(18570,0,8),(17700,0,9),(19001,0,10),(17963,0,11),(18276,0,12),(0x22d30,0,58),(0x6c7a9,0,59),(0x7923e,0,61),(9417,1,1),(19016,1,2),(17379,1,3),(18747,1,4),(18044,1,5),(18449,1,6),(17524,1,7),(18416,1,8),(18632,1,9),(17406,1,10),(18008,1,11),(18289,1,12),(10014,2,2),(18365,2,3),(18981,2,4),(17409,2,5),(18412,2,6),(17376,2,7),(18154,2,8),(18504,2,9),(17470,2,10),(18654,2,11),(18259,2,12),(9745,3,3),(16384,3,4),(19712,3,5),(18091,3,6),(18959,3,7),(17604,3,8),(17480,3,9),(19559,3,10),(17819,3,11),(18244,3,12),(0x375447,3,50),(96351,3,64),(9671,4,4),(18348,4,5),(18295,4,6),(17363,4,7),(18556,4,8),(18654,4,9),(17093,4,10),(17929,4,11),(18296,4,12),(8591,5,5),(18318,5,6),(18855,5,7),(18469,5,8),(17569,5,9),(19426,5,10),(19188,5,11),(18175,5,12),(9132,6,6),(18070,6,7),(18232,6,8),(18720,6,9),(17637,6,10),(18085,6,11),(18279,6,12),(9570,7,7),(18014,7,8),(17512,7,9),(19528,7,10),(18172,7,11),(18242,7,12),(9195,8,8),(18814,8,9),(17439,8,10),(17950,8,11),(18266,8,12),(8973,9,9),(18417,9,10),(18520,9,11),(18217,9,12),(9308,10,10),(17852,10,11),(18263,10,12),(8820,11,11),(18285,11,12),(91510,11,54),(9115,12,12),(0x9063e,12,18),(0x65ec0,12,24),(0x5548d,12,33),(0x7ab44,12,46),(6707,12,51),(0x114fe1,12,54),(0x50224,12,56),(0x402d0,12,63),(59623,14,54),(16158,14,56),(0x11204a,15,36),(0x7d9a0,18,35),(0x21b45,18,36),(0x236e5,18,50),(43385,18,54),(36440,18,56),(0x2cb08,18,65),(0xb6a33,24,34),(0x3dd18,24,35),(0x1d1dd,24,36),(0x29031,24,50),(3274,24,54),(0x37907,32,36),(0xeb515,33,36),(34593,34,34),(0x7aa7c,34,46),(37841,34,47),(0x83e04,34,59),(0x69ea4,34,62),(0xe431f,35,46),(89708,35,47),(0x5c83b,35,59),(0x3e473,35,61),(0x5c113,35,62),(12354,36,40),(0x7cb73,36,50),(0xb3e51,36,54),(0x112160,36,64),(3648,40,50),(3821,40,54),(0x2c4ba,44,60),(0x4bc86,44,63),(0x4d924,46,55),(5521,47,55),(40895,47,62),(10355,47,64),(0x1e78c2,50,54),(14194,50,55),(0xec1f1,50,58),(0x7546e,50,60),(0x22f110,50,64),(48625,54,58),(0x19217,54,64),(0xc0c22,56,60),(0x90689,56,61),(0x27c78,57,62),(22962,61,64),(0x1ebc9,62,65),(0x2989a,63,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(261,![10,5,-4,8,40,-20,-16,19,-4,-8,-3,12,0]),(127,![17,-31,-40,29,-25,18,-11,35,-9,-15,38,3,0]),(1185,![12,4,-40,-29,6,5,1,5,13,14,-15,-16,0]),(73554,![3,1,-1,3,3,-4,0,1,0,-1,1,3,0]),(758,![34,6,-12,34,28,-40,-5,14,3,-5,6,27,-1]),(2054,![14,3,4,-40,27,-10,3,-20,11,8,-14,6,1]),(684,![9,-15,-13,4,15,-2,5,-3,13,-12,13,-40,1]),(573,![39,-1,-10,8,-1,24,-18,19,-18,35,-40,-21,1])]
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
theorem conclusion : AffineWireTree.Solves t18408 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18408

namespace W113Vega13.C00.N18410
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18410
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18410.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x144f7f926123f0e68db0cc,0x11012000011,[.raw 2 0x3d77ff5 10 0x13402013f0203020206]⟩,⟨2,0x1fff4826a3654bf36f75c4,0x110201000011,[.raw 2 0x35fdff5 22 0x14002012a01290128012701261421141a461801af11]⟩,⟨2,0x963ba5ab9295ce6d9b3ba,0x110101000021,[.raw 2 0x35ddffd 21 0x14002053f053d05300a2f0221041a0218020f0f11]⟩,⟨2,0xa9503cf095595d0e133d2,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0xe6b8f6f094b3c4ae5f26a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0xf1b52a21b261e44105300,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x1d001492df58f3e39e3656,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020132020204]⟩,⟨2,0xb70c77722df78414fe350,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13502013f0137012d020308]⟩,⟨2,0xdab276d5c3d9626443fe,0x101101210000,[.raw 2 0x375ddff 12 0x135020b0401370224022306]⟩,⟨2,0x1053820e24c45eaab96434,0x1001010111120,[.raw 2 0x1f7755f 21 0x53f053d05300a2f0221041a0218020f0f11014002]⟩,⟨2,0xe3b00e427ac09c4e36fcc,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11014002]⟩,⟨2,0x120b9b51a19d1cf9024618,0x20110101100,[.raw 2 0x3fd775f 12 0x13b020304013f0137013006]⟩,⟨2,0x764447f44e2d3e78382c,0x1021001010011,[.raw 2 0x1f7ddf5 14 0x13f0137013606013b020b020306]⟩,⟨2,0x616a98bfb6f6107065b20,0x101102111000,[.raw 2 0x375f57f 12 0x132020904013f0138013706]⟩,⟨2,0x742d8c290c406de954de,0x101102110000,[.raw 2 0x375f5ff 14 0x135020b04013f01380137020308]⟩,⟨2,0x2040565f4f00d60d0b050,0x1101001210011,[.raw 2 0x177ddf5 25 0x5400a3f0a30052f0a23041a02130212020e1413013b020304]⟩,⟨2,0xc001fe8e049a2d6a79c78,0x110101211000,[.raw 2 0x35ddd7f 31 0x540053f053d1936193201280a220c200810020f14033c17013f0137012e06]⟩,⟨2,0x43427001d6f96a6f7d176,0x1011010200111,[.raw 2 0x1d77fd5 23 0x53e193a05361430012a0a220a1a0a1602153c13013202]⟩,⟨2,0x37dcabd605044c67d9b2a,0x100101211000,[.raw 2 0x37ddd7f 23 0x13202053e193a05361430012a0a220a1a0a1602153c13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18410.length) := [(0xe04a4648ed6c230e4c6dc,13,13),(0xb629bcbdf9ce4bfdae4e,13,40),(0x9aa2897a23560e9020c48,13,54),(0x2ca235c4cc1abcc732684,15,15),(0x8b01be04649202d6a2364,15,32),(0xe4bb3d5ef70dbbfd47982,15,45),(0x1845b56c7fd7e0e98890c2,15,50),(0x655a183adfaf49bbf6a044,15,55),(0xa94d3a1c4b969abd5e2f4,15,56),(0x25dad94dcf8ad951f5e784,16,35),(0x34a5b0ab7377ded1fa4dae,16,55),(0x15074e0aac7aeea0cbdc4,16,58),(0xe339b2fca6fc9c98d1a7e,16,59),(0x940eb49a1915a14133966,16,64),(0x33399e04ed6ec76d5950e2,17,63),(0x24fede6cb5e63248e788,18,26),(0x314b787fd9a90cb6734514,18,34),(0x179400df88fd9aab9ea8c4,20,63),(0x341de057e102be3bd45de8,22,35),(0x567311dd195e0a65f48d56,22,50),(0x6ee1479512192bf4f6da6,23,61),(0x1af3b20373c65a08dd8d2,23,62),(0x8d066fa9f4ca9834367afc,24,35),(0x45d1f38d6a787c40c338,24,40),(0x11c423ebbd3d7915d9bde,24,50),(0x16062c8c07a5bb6cf5e3a4,24,61),(0xafcc9364fdc75daa8748c,25,61),(0x15ae40b5c4b329fac7f8ac,25,62),(0x6472e6105edf0ef7c2ee50,26,35),(0x1c6262ef438c60d30fa670,26,54),(0x1177560b5f42dff2c79b16,26,55),(0x640821533e9795c2dbccc,28,50),(0x2a00a0a5a1e8393efa6bb8,29,50),(0x23871a27cd8a1b664b91da,29,63),(0x6bfa997864b0f44fe91b10,31,35),(0x16aea224663da86d4b2b80,31,61),(0x515e18a40fb119136d87f2,31,62),(0x692d63da9bbde9f483148,32,32),(0x2e1124ee8a5433b8a11b8,32,33),(0x92d2e687eff8f9899b7e,32,45),(0x8df98db0c539de55edd5ca,32,50),(0x1c28ae63f75921a9145c04,32,56),(0x8c04e38b7a00903730118,33,33),(0x2143002d4347616395361c,33,35),(0x5e029cf5e4fb5a68c01ca,33,63),(0x6061d274ecd3e956a0a5b4,33,64),(0xbc276e94fb91ac1d717b2,34,40),(0x13fc025ff56b7b2b49d058,34,46),(0xfaac7152ccd2ad97818198,35,46),(0x72d81730637959f0fa2,40,40),(0x90a75968f8d70875edc95,40,51),(0x4a4ccdd400e6d3f3c9116,40,59),(0x261c49a370e9a783577a6,40,61),(0x17415ce82f31a5212e1ed,41,62),(0x3bba5b8e5e6c7ba1cf19e,41,64),(0x9e5d8b8865de1c8b68,42,61),(0x67fbbc13339fbf1f75a28,44,54),(0x327760d0da3fcbb2229903,45,54),(0x41f81e6936db13425932f,45,55),(0xdcfa551615711a3c5cc54,46,48),(0x5dd40db84dcc6cab4807db,46,61),(0x24b60dc169a2685ef839ec,47,47),(0x965bb04737af04f5f36e,50,59),(0x415fcf5147f59824d47045,51,55),(0x2bf654efa1bbd252006d8b,54,63),(0xdc93c4d5559987fa244f15,55,56),(0x218df239670b54e80330b5,55,63),(0xcb462e548c8dba599aa949,56,64),(0x76135f6af50ea5db4178d1,59,59),(0x149944171cc3d85aada1c1,59,61),(0x12375d5c85acf67771e20d,60,63),(0x16a33f736f70e7f331dce7,61,61),(0x1537c473a57975a6fc43fa,64,64)]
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
theorem conclusion : AffineWireTree.Solves t18410 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18410

namespace W113Vega13.C00.N18411
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18411
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18411.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xc381d3459bf22162fc,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x47f732086ed149d860,0x1001010111200,[.raw 2 0x1f7757f 6 0x14002013902]⟩,⟨2,0x9191686a29b07ced90,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1400224040134020b04]⟩,⟨2,0x1d82c2e347c7e92d2fc,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13502013f0137012d020308]⟩,⟨2,0x8c456b1a0c1ba311d0,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13f0137013506012d020304]⟩,⟨2,0x7349937158dfb0a18e,0x1001010121100,[.raw 2 0x1f7775f 8 0x140020130022404]⟩,⟨2,0x71f072294aed7f6b5a,0x1001010200111,[.raw 2 0x1f77fd5 12 0x13f0137012e060132020a04]⟩,⟨2,0x964e0ccb378a9f02aa,0x1001010201110,[.raw 2 0x1f77f57 31 0x12f02233f193b05390a3805360532143001280a231e220821041c32003c1b]⟩,⟨2,0x18227ddd743517adac8,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1e96e2705ce29fe0ff6,0x11021000011,[.raw 2 0x3d7dff5 10 0x1340201400224020b06]⟩,⟨2,0xa6ff02a26765a11e72,0x11012000011,[.raw 2 0x3d77ff5 10 0x13402013f0203020206]⟩,⟨2,0xcac1a5bb54b08265d6,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x60c958432283f740bc,0x1000110121100,[.raw 2 0x1fd775f 8 0x140022404013002]⟩,⟨2,0x157291c93b6512280f8,0x20110101100,[.raw 2 0x3fd775f 12 0x13b020304013f0137013006]⟩,⟨2,0xa9ec3d711185c0f058,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404014002]⟩,⟨2,0x1635b0f36cadaedb766,0x110101000211,[.raw 2 0x35ddff5 6 0x13902014002]⟩,⟨2,0x51dffff59920fb6ade,0x110101211000,[.raw 2 0x35ddd7f 12 0x132020a04013f0137012e06]⟩,⟨2,0xa2ff03f3608dbd846,0x2101110000,[.raw 2 0x3fdd5ff 8 0x13502013e020304]⟩,⟨2,0x464da5ce26b7ae170,0x2101111000,[.raw 2 0x3fdd57f 8 0x135020304013e02]⟩,⟨2,0x6de317f8d399a4bcc6,0x100102111000,[.raw 2 0x37df57f 29 0x13202053c0a3a0f3805370536192b0421041a0418021506110a0e3719]⟩,⟨2,0x142f1d56784b023bae,0x100101112000,[.raw 2 0x37dd5ff 6 0x13202013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18411.length) := [(0x1cdf977d9be6494a628,0,13),(0x32169757143da505fe,0,40),(0xe629f436fc0aea8988,13,13),(0x2fee9be79fa7fcb9db2,13,62),(0xd8f2d15c1e4a372050,14,50),(0xa95265bf7354d4a7ea,14,56),(0x15085cf31b470c3c470,15,34),(0x583b0670876b9ebd5b0,15,36),(0x19d036d67fc8fff82d4,16,55),(0x572a77f41c702731f0,17,50),(0x1b96c17d1883712eca4,17,63),(0x298056d22fbfcc00a08,18,34),(0x2ea7ca603d1340d7c44,18,35),(0x21b848173cdd9ed77c0,18,46),(0x70f4345e342f1c97e6,18,47),(0x113ee6edfa0451f5e50,18,54),(0x2082b115b7422acb222,18,60),(0x24786e5247cc6d5d6cc,18,61),(0x221d03a3d960f96f5a8,22,34),(0x1a95590c7498d2b139c,22,50),(0xdefc70606fa3d384600,24,34),(0x84b58b494a38c978c2,24,61),(0x35789c2c97ffd0a2a4c,24,63),(0x198ee2ce5d995b04848,26,34),(0x22ef9d71eb621e2b20e,26,63),(0x24281ffac1e0c58de68,26,64),(0x3d682fbe4f4e7656066,28,50),(0x12c386a55178b1add40,29,54),(0x248b3f6465d6789ecfc,29,63),(0x2ceda692760c65cbae4,31,55),(0xa421919c73a7022b78,32,34),(0xa1b2cb90fc87314cad4,32,36),(0x19ed19a4cbe6c6a1aac,32,50),(0x51f52fb2bef85a4d98,33,33),(0x27e7d096cb709a6a250,33,56),(0x16884f328a5508a36ee,33,63),(0x196030f148cd818c914,34,34),(0xa951b823b924bb6264a,34,46),(0x2ac333685e1ba911ed4,34,64),(0x498fb57a36cc52bab4,35,39),(0x5d15a70b42f10139972,35,46),(0xbe4803c63ddfa2ef4a8,35,59),(0x6c45414f9c11f58896a,35,60),(0xea4843c4c13d487bdb8,36,54),(0x4bb39f310a367c2ed6,36,55),(0xbb336c20aef435f4890,36,62),(0x1965c95af86e0fb35b,38,50),(0x1448405db376eaa36,40,40),(0x288709108e88680b61,40,55),(0xdc93736eb6d159067,40,56),(0x127e81ea3198c2ebe95,45,62),(0x35036a5aa35f8475cbd,46,46),(0xd068e27c7a4123e3e,46,47),(0x71d2519887851945f9d,46,61),(0x3164965a631d264949e,47,47),(0x5b2294d937d826e282,47,64),(0xa556d4b392ed31ac077,50,59),(0x3586f7f63bbfb0ee5b0,50,62),(0x1fd786af47141886128,51,64),(0x8cfe11600e9cbe3e42,53,61),(0x103363eddf4ff664ae,54,60),(0x9b18f8e8498d292b22e,55,56),(0xce68dc8772be4245b5,55,58),(0xe59b2180a7726ab63d5,56,60),(0x1d38601d29c699f5e77,57,57),(0x28f181e283ed05fd297,58,58),(0x4cb982881b865778703,59,59),(0xec9874f013a73943f1,59,61),(0x1617c0facd7b50c103e,60,60),(0x1149a02b1f1e148a4fb8,60,63),(0x5835944000f8180c8af,61,61)]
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
theorem conclusion : AffineWireTree.Solves t18411 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18411

namespace W113Vega13.C00.N18413
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18413
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18413.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x82fc273,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x17c4889,0x1020110101100,[.raw 2 0x1fd775f 10 0x13a0137013206013002]⟩,⟨2,0x835379e,0x20110101100,[.raw 2 0x3fd775f 12 0x13b01370132060130020c04]⟩,⟨2,0x3612a4,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1350201370132012d020c08]⟩,⟨2,0x12e0bf5,0x1102111000,[.raw 2 0x3f5f57f 12 0x1370135013206012d020c04]⟩,⟨2,0xb36b61,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x135020c0401370132012d06]⟩,⟨2,0x6e4aae8,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x6db4be2,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xd82cc24,0x11012000011,[.raw 2 0x3d77ff5 12 0x1340201370132012c020c08]⟩,⟨2,0x29cea90,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201370132012c06]⟩,⟨2,0x1825d16,0x1100102111100,[.raw 2 0x17df55f 12 0x1370132012c020c08013402]⟩,⟨2,0x1f282a,0x1001012111000,[.raw 2 0x1f7757f 29 0xf3f233e0f3d05370533142306180211020f080e020d140c2319013902]⟩,⟨2,0x13a2fcf,0x110102000111,[.raw 2 0x35dffd5 29 0x139020f3f233e0f3d05370533142306180211020f080e020d140c2319]⟩,⟨2,0x3cdabc9,0x10121000110,[.raw 2 0x3dddfd7 25 0x143d053a05390538052f052c1e2404210418020e1915013f02]⟩,⟨2,0x10b148,0x1110012000111,[.raw 2 0x15f7fd5 12 0x12d020c0401370135013206]⟩,⟨2,0xa86688,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩,⟨2,0x17145a0,0x10101200110,[.raw 2 0x3dddfd7 37 0x2933e193d01fa3a03863902ca3601f02f732c05275a237822041324101e0c03e01b013f02]⟩,⟨2,0xee91a5,0x110101210001,[.raw 2 0x35dddfd 12 0x13a01320130020008012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18413.length) := [(0x49457,0,0),(0x92d82,0,1),(0x92c17,0,2),(0x92b4d,0,3),(0x927df,0,4),(0x9314e,0,5),(0x92ec2,0,6),(0x92ec4,0,7),(0x92fed,0,8),(0x92fa7,0,9),(0x92db8,0,10),(0x92a41,0,11),(0x92ef6,0,12),(0x4965c,1,1),(0x92db1,1,2),(0x92eb9,1,3),(0x92da5,1,4),(0x92fe8,1,5),(0x92c9e,1,6),(0x92e62,1,7),(0x92f63,1,8),(0x92d05,1,9),(0x92e16,1,10),(0x92f39,1,11),(0x93075,1,12),(0x495b6,2,2),(0x92ea6,2,3),(0x92cfe,2,4),(0x92e61,2,5),(0x92daf,2,6),(0x93255,2,7),(0x92d21,2,8),(0x92e43,2,9),(0x92df5,2,10),(0x92c3b,2,11),(0x92ece,2,12),(0x4971e,3,3),(0x92c6e,3,4),(0x92c8d,3,5),(0x930c1,3,6),(0x92c6d,3,7),(0x92fe7,3,8),(0x92c23,3,9),(0x9301b,3,10),(0x92d95,3,11),(0x92e39,3,12),(0x492e0,4,4),(0x93266,4,5),(0x92e50,4,6),(0x92efb,4,7),(0x92f16,4,8),(0x92f6e,4,9),(0x92e61,4,10),(0x929dd,4,11),(0x92e0f,4,12),(0x4935d,5,5),(0x93271,5,6),(0x92c86,5,7),(0x92f0e,5,8),(0x92b89,5,9),(0x930ea,5,10),(0x92ff9,5,11),(0x92a1f,5,12),(0x49432,6,6),(0x9310a,6,7),(0x92d19,6,8),(0x92e72,6,9),(0x92c14,6,10),(0x92ee7,6,11),(0x93129,6,12),(0x4922f,7,7),(0x932ce,7,8),(0x92b94,7,9),(0x93080,7,10),(0x932b9,7,11),(0x92f1d,7,12),(0x492a3,8,8),(0x9351e,8,9),(0x92985,8,10),(0x929cb,8,11),(0x92b96,8,12),(0x49373,9,9),(0x932a9,9,10),(0x9330e,9,11),(0x92dbe,9,12),(0x494ee,10,10),(0x92b07,10,11),(0x9303d,10,12),(0x4931c,11,11),(0x92ce3,11,12),(0x1ad59393,11,24),(0x564a6bd,11,33),(0x91423b5f,11,54),(0x493d4,12,12),(0x9937f67,12,18),(0xdb6a29c0,12,55),(0x203c8645,12,59),(0x7c86ee2c,12,62),(0x48644eac,14,34),(0x6ddc564,14,61),(0xc81bb05,15,57),(0x1b7fd228,17,62),(0x13391cce,18,34),(0x20339f4,18,47),(0x6c546b1,18,61),(0x30b27de,18,62),(0x8cc88e6,22,62),(0x3085aa9a,24,34),(0x387ccfc6,24,35),(0x15a1912,24,48),(0xb0c3935,24,57),(0x912674,24,61),(0x8574895,29,36),(0x15106d76,29,56),(0x6f3850b,31,34),(0x41ac7b12,32,36),(0x1059c3a,32,62),(0xf805a17,34,46),(0x34bafa49,34,47),(0x196d5d98,34,55),(0x35c222f9,34,59),(0xcc0532a6,34,62),(0x41c023e2,34,63),(0x446e6892,35,55),(0x112531da,35,62),(0xa43f54a1,36,54),(0x68844d4a,36,55),(0x4bf65a1c,36,59),(0x89db6c1,44,54),(0x3d6df755,44,57),(0x16314d79,44,60),(0x4869db9,45,54),(0x2ffe7a9,46,47),(0xc1177d,46,55),(0x8ebac8c,46,59),(0x1513ea00,46,61),(0x2db84a9,47,47),(0x50eb363,47,60),(0xe7cbba5,50,54),(0x434fa782,55,56),(0x577745a,55,61),(0x4088bd56,55,62),(0xb572132,56,59),(0x2adce79,56,60),(0x3a1be5f8,56,61),(0x193b7f3a,56,63),(0x2061cad1,58,62),(0x5350b31,59,61),(0xcc39e3f,59,63),(0x5bfdfd8,60,62),(0x88e3b9c,61,62),(0x3fe32dc3,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x22404,![27,6,-10,-1,40,-28,-2,16,-5,-7,1,5,-14]),(0x9752b5d,![1,0,-4,-3,3,-4,1,2,0,3,0,-1,-1]),(0x14abb1,![4,-2,0,2,2,1,-2,3,-4,-1,1,0,-3]),(0x560fe,![27,2,18,-5,24,-21,11,-39,13,-18,18,40,-15]),(0xb55a8,![30,0,-15,-40,18,-22,15,-2,4,7,0,3,-30]),(0x1784ce,![11,4,8,12,-16,5,-20,30,-5,-24,17,-4,-40]),(0x92702,![11,-7,4,3,6,24,3,3,-40,22,-21,-23,-10]),(0x56ebd,![20,-14,-29,-3,16,-17,1,40,-4,-16,9,16,-2]),(0xb42dd,![38,4,28,-1,40,-28,14,-26,6,-6,-14,4,16]),(0x541cf20,![1,-1,1,3,1,3,-4,1,-2,2,-2,1,3]),(0x790c6,![13,-8,6,32,14,32,-40,12,-23,16,-23,13,29]),(0x8f514,![9,13,-1,0,4,-12,14,12,-40,34,-14,-20,-27])]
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
theorem conclusion : AffineWireTree.Solves t18413 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18413

namespace W113Vega13.C00.N18414
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18414
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18414.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,87275,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x2f0fc,0x110101000120,[.raw 2 0x35ddfdf 10 0x13f020b040133022204]⟩,⟨2,5066,0x10101010021,[.raw 2 0x3ddddfd 10 0x136022404012f020b04]⟩,⟨2,24891,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,24099,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1350201370132012d020c08]⟩,⟨2,2885,0x1102111000,[.raw 2 0x3f5f57f 12 0x1370135013206012d020c04]⟩,⟨2,53761,0x101102111000,[.raw 2 0x375f57f 10 0x1320209040138020c04]⟩,⟨2,0x271e1,0x20110101100,[.raw 2 0x3fd775f 12 0x13b01370132060130020c04]⟩,⟨2,39841,0x1020110101100,[.raw 2 0x1fd775f 10 0x13a0137013206013002]⟩,⟨2,0x35898,0x11012000011,[.raw 2 0x3d77ff5 12 0x1340201370132012c020c08]⟩,⟨2,9935,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201370132012c06]⟩,⟨2,0x1cab0,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,12842,0x1001010200111,[.raw 2 0x1f77fd5 29 0x12e020c040f3f0a370a3623320a3001280a230a2204200410040f2d17]⟩,⟨2,3362,0x1111010002111,[.raw 2 0x1577fd5 8 0x137020b04013e02]⟩,⟨2,8402,0x10012000111,[.raw 2 0x3df7fd5 21 0x13802053d0532053002180412021102100a0c0f11]⟩,⟨2,24758,0x1010012000111,[.raw 2 0x1df7fd5 10 0x138020c040132020904]⟩,⟨2,13181,0x110101211000,[.raw 2 0x35ddd7f 29 0xf3f0a370a3623320a3001280a230a2204200410040f2d17012e020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18414.length) := [(1014,0,0),(2147,0,1),(2022,0,2),(2582,0,3),(1993,0,4),(2659,0,5),(2780,0,6),(2477,0,7),(2571,0,8),(2794,0,9),(2036,0,10),(2436,0,11),(1753,0,12),(0x4bf48,0,15),(24557,0,26),(0x8d263,0,61),(0x47791,0,63),(1080,1,1),(2283,1,2),(2801,1,3),(1778,1,4),(2900,1,5),(2338,1,6),(2842,1,7),(2351,1,8),(2531,1,9),(2308,1,10),(2436,1,11),(2252,1,12),(660,2,2),(2876,2,3),(3619,2,4),(1019,2,5),(3552,2,6),(3221,2,7),(1565,2,8),(2334,2,9),(3325,2,10),(2445,2,11),(2032,2,12),(1196,3,3),(3667,3,4),(1349,3,5),(2439,3,6),(1711,3,7),(2644,3,8),(1798,3,9),(3213,3,10),(2403,3,11),(3226,3,12),(0x3fcc04,3,34),(0x1dbd8d,3,35),(288,4,4),(3513,4,5),(926,4,6),(2454,4,7),(4072,4,8),(1729,4,9),(2724,4,10),(2398,4,11),(2271,4,12),(928,5,5),(3939,5,6),(3036,5,7),(394,5,8),(3385,5,9),(1934,5,10),(2418,5,11),(2759,5,12),(511,6,6),(2239,6,7),(3210,6,8),(2336,6,9),(1888,6,10),(2404,6,11),(2855,6,12),(296,7,7),(3370,7,8),(2595,7,9),(1394,7,10),(2472,7,11),(2807,7,12),(845,8,8),(2117,8,9),(3941,8,10),(2383,8,11),(2185,8,12),(1486,9,9),(1533,9,10),(2443,9,11),(2198,9,12),(1520,10,10),(2410,10,11),(2166,10,12),(1200,11,11),(0xe9170,11,12),(0x49384,11,33),(0x219a28,11,44),(0x126cb1,11,54),(0x3158c,11,58),(670,12,12),(0x61370,12,18),(28917,12,24),(0x27fee8,12,55),(23028,13,14),(51802,13,45),(4897,13,46),(7895,13,48),(0x1774c9,14,34),(0x30a1b,15,55),(0x21455,17,50),(0x22c03,17,62),(0x7d53f,18,62),(0x11c9f9,24,34),(0x1459c3,24,35),(0x323e6,24,54),(37420,24,57),(0x322e3,24,63),(2028,25,55),(0x7b962,26,55),(0x29b1b,29,45),(0x141826,32,36),(0x22f04,32,50),(0x4545f7,34,35),(0x8ca05,34,46),(0x51e3d,34,47),(0x33b546,34,50),(0x55af6,34,56),(0xe9e92,34,59),(0x167671,34,62),(1089,35,40),(0x377cc,35,51),(0x9f803,35,55),(0x170c99,35,62),(0x8bdc8,36,48),(0x47389,36,54),(0x3cf14,36,55),(13156,36,57),(0xe5d57,36,59),(0x64b15,36,63),(67447,44,55),(0x74626,45,54),(0xec326,45,55),(17733,46,46),(89524,46,54),(0x1d1a7b,50,55),(0x7cd16,50,63),(77221,54,61),(0x3ff42,55,58),(0x8ed95,56,61),(0x1d0eb,59,60),(0x1897b,59,61),(0x563a9,59,63),(0x366c2,62,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1058,![9,0,-22,6,15,-3,0,40,-27,-7,6,0,-19]),(282,![26,4,-13,-40,-1,6,11,-7,-4,29,-26,0,-16]),(1091,![18,15,24,-22,25,-15,-9,-40,24,-9,1,0,13]),(835,![30,4,-10,-40,11,-17,3,24,-8,17,-2,0,-35]),(1246,![26,-1,27,0,-26,20,-40,22,9,-15,10,0,-2]),(74,![8,3,-3,-6,-5,-26,6,19,-10,-2,24,0,40]),(421,![8,1,24,7,28,-39,-13,-25,40,-27,35,0,-2]),(431,![13,8,-26,-18,40,-36,27,19,-35,7,14,0,-5]),(1753,![0,0,1,4,2,1,-1,0,-2,-1,0,0,0]),(38,![8,-2,5,-7,-2,1,-14,5,-8,6,13,0,40])]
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
theorem conclusion : AffineWireTree.Solves t18414 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18414

namespace W113Vega13.C00.N18415
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18415
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18415.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x2901f3cb06bbdff4,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x385bc8c50ce40582,0x1102110000,[.raw 2 0x3f5f5ff 14 0x13502013c013901370132012b0a]⟩,⟨2,0x8002960251177f2,0x1001010201110,[.raw 2 0x1f77f57 12 0x12f02013a01320130020008]⟩,⟨2,0x1173fc8cc7544546,0x1101210000,[.raw 2 0x3f5ddff 12 0x13502013702240223020b08]⟩,⟨2,0xd41ca72be3a385e,0x1001010121100,[.raw 2 0x1f7775f 12 0x13c01370135060130022404]⟩,⟨2,0x14403fc80634753e,0x1001010111200,[.raw 2 0x1f7757f 10 0x13c0137013506013902]⟩,⟨2,0xbf7d180c7e772f6,0x20110101100,[.raw 2 0x3fd775f 12 0x13b01370132060130020c04]⟩,⟨2,0x2ed7b67750ff9822,0x1020110101100,[.raw 2 0x1fd775f 10 0x13a0137013206013002]⟩,⟨2,0x10e468a0108f4ab0,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x74ec5230fe6f8de,0x2101110000,[.raw 2 0x3fdd5ff 8 0x135020137020b04]⟩,⟨2,0x27cfabd14cb26450,0x11021000011,[.raw 2 0x3d7dff5 25 0x13402193c1424021f021d021b0618021302120210020f2315]⟩,⟨2,0x6e2b71ae67e1440,0x11012000011,[.raw 2 0x3d77ff5 21 0x13402053c0538053214240a2302210811140c1911]⟩,⟨2,0x14cc8f8bef3a7862,0x1011012000011,[.raw 2 0x1d77ff5 19 0x12b02053c053b05380f32052e04210611190f]⟩,⟨2,0x12900a7cd6ea9f68,0x110101020011,[.raw 2 0x35ddff5 12 0x130022404013c0137013506]⟩,⟨2,0x3653d46737bde76,0x1011010200110,[.raw 2 0x1d77fd7 12 0x13a0130012f060132020004]⟩,⟨2,0xb5977f8c232a7ea,0x1001101210000,[.raw 2 0x1f5ddff 14 0x135020c0401370132012d022208]⟩,⟨2,0x133f241ce4284b6a,0x100101112000,[.raw 2 0x37dd5ff 6 0x13202013702]⟩,⟨2,0x3ebcd69b9d6ea,0x100102111000,[.raw 2 0x37df57f 27 0x13202053a0f380a3705360f2b02210418021502130411060e2817]⟩,⟨2,0x99ae162dee8e35a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x194d8c8354e9fde,0x110012001111,[.raw 2 0x35f7f55 12 0x1370132012d060135020c04]⟩,⟨2,0x59660018653646,0x1001012111000,[.raw 2 0x1f7757f 10 0x13c0134013106013902]⟩,⟨2,0x228d9397c1f0fec,0x100101211001,[.raw 2 0x37ddd7d 12 0x132020004013a0130012f06]⟩,⟨2,0x25e2dc3cfa6e5776,0x110101000211,[.raw 2 0x35ddff5 10 0x13902013c0137013506]⟩,⟨2,0x15ff3134b84e0d54,0x1000110121100,[.raw 2 0x1fd775f 19 0xf3c0538053605312824081802161e0f013002]⟩,⟨2,0x16d5509466970d2,0x1100120111100,[.raw 2 0x17df55f 25 0x193c1424021f021d021b0618021302120210020f2315013402]⟩,⟨2,0x5ba220eca75629e,0x1110101211000,[.raw 2 0x15ddd7f 10 0x132020c020a06012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18415.length) := [(0x40c04d87628bae6,0,40),(0x1658284567e86d250,11,60),(0x4432d87104d69538,12,26),(0x41d97f4cb4179d1e,14,50),(0x73840d79236bec74,14,52),(0x56b0d67274ca88f6,16,55),(0xe00758ce9f329b6,16,59),(0x1a3fda192d4c3932,16,60),(0x97901500b48862a,17,47),(0x95225589f55dfc,17,50),(0x1a39894d0b016370,18,43),(0x19d7c77501f9232c,18,56),(0xc4144ff508919eb8,22,34),(0x33a022b2d6ec74b0,22,50),(0x1dd3ac0d25422f0a,22,58),(0x19a1b352cf872f4,23,54),(0xa1c36b1889362258,24,34),(0x15e692d61a717803c,24,35),(0x56e35298203bcbe,24,58),(0x71c5e652a78422c8,24,60),(0x19ee293c2764a6ce,25,55),(0x9f88244c3f8a28c,26,34),(0x88adab58a0db26a,26,58),(0x2199666e6809ff36,27,60),(0x167d43a30bed2bd4,28,34),(0x53348a8e05c41378,28,50),(0x44bf2351159a3fc,28,59),(0x15d4ea353c6c02a4,29,29),(0x1bcd9c7973e5da5e,29,48),(0x130af03d308670d8,29,52),(0x6c7b46ba8c801b6c,29,54),(0xdb59cf02b57ad85e,29,60),(0x199c456d34a8239c,30,59),(0x551bc353700609f8,31,54),(0x196e72f8253482748,32,36),(0x4f2152c554ba707a,32,50),(0x97901500b48862a,32,57),(0x33af8eea03f24658,33,36),(0x2d61f27770a24720,33,55),(0x34a17934ae472c0,33,57),(0xf0a27d4ad6990994,34,34),(0x82a22fce7cd968a,34,40),(0x148c5ae396b250366,34,46),(0x54f2cd5eb718a10c,35,46),(0x4c9c06a8e511715a,35,47),(0xc810707d15c4fe7e,36,58),(0x65b41931c5099fa,40,55),(0x545b08f03113e0,40,60),(0x1a41da6124f022e0,43,54),(0x63b411accb9abc6b,46,50),(0x25bebe72c9262701,46,59),(0x33f57e182e7c8367,46,60),(0x76dbe1df3d6ddedf,47,47),(0x3d6401646ce0bd7f,47,53),(0x5fe5cfe71f816e3,49,58),(0x322d1be83dcd53fc,50,55),(0x53c152105e0617e4,50,59),(0x7e5f6e5edcb59181,52,52),(0x10dc2000088e3ae87,53,53),(0x1630bbc60d991398d,55,56),(0x20fb0f8e1481d89e7,55,60),(0xf0b23dc9b97b02a,56,57),(0xc025418f6c4e048a,57,57),(0x26bbb092d2436c7b,58,58),(0x3e5d202c994cabc2,59,59),(0x9094abaf04d3c02d,60,60)]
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
theorem conclusion : AffineWireTree.Solves t18415 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18415

namespace W113Vega13.C00.N18419
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18419
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18419.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xbf594cdf49ece1c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2b83ccd45593bab4,0x11012000011,[.raw 2 0x3d77ff5 10 0x13402012c020c020306]⟩,⟨2,0x659c2ea979828a0,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x135020c04012d020304]⟩,⟨2,0x197497bd402758a2,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0xa7cf0881029f108,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013402]⟩,⟨2,0xd43625e393086f8,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0xf10863baf336de6,0x1011010200111,[.raw 2 0x1d77fd5 19 0xa3905360a241422021802160615190f013202]⟩,⟨2,0x38c4a9fabc38aaa,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x1e33413813e92d8,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c040135020304]⟩,⟨2,0x230a49914fa97160,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x25f088e19aed003c,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1292aae610a9a786,0x101001010021,[.raw 2 0x377ddfd 23 0x1380205360a2f052b1e240220021602140210020f1413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18419.length) := [(0x1962372cc97978ac4,0,15),(0x59f6f6b4a7d9ee84,0,34),(0x10f73872a8796142,0,47),(0x1646791b6555f0fcc,0,54),(0xc86856bf1169778a,0,55),(0x481bcf4ee5f8f702,0,56),(0x103617202c0ff0182,0,58),(0x131644052490ee90e,3,46),(0x9d73d62242d37006,3,55),(0x570abe5eef3aed3c,3,58),(0x1abcbfcce85139f74,12,12),(0xf0dbb6552aac125c,12,18),(0x14d822ecae333ffc4,12,22),(0xaed2fe93413cba4,12,24),(0x7c1add8ea932ad28,14,36),(0x143759e3c893492c,14,46),(0x96100cd3b8034e24,14,54),(0x47262158cdd5717c,14,56),(0x102764f5d27c70c,15,29),(0x495bd5873289a5f6,15,52),(0x61d766b21263264e,15,57),(0x170be8dc3028605c,16,24),(0x5d03410b1ebc7698,18,47),(0x5c3ddd3476f87056,18,56),(0x1d09d90abd9657c2,18,58),(0x3d7241a8e13a83a8,22,47),(0x1deb3993b52e3700,22,56),(0x2cf03afdd7aa227e,22,58),(0x6618fc8dad20a90,24,25),(0xa9889f1cc47bcd40,24,34),(0x2cbfc8ecabeab6d4,24,35),(0x2a4eb80c7d4ace68,24,36),(0x7d44ef4883102,24,42),(0x96626ffd45af8628,24,43),(0x36645680a2a6be86,24,45),(0x17209288a3f418e8,24,46),(0x1c2b4f3e460cc9d2,24,54),(0x910c4db90b89a7ec,24,55),(0x3449013dcf678758,24,56),(0xbf63559ed8ba157c,27,36),(0x8f40221ea56029c,28,36),(0x829f374879f77bf8,29,36),(0x1f4605d10ffd0e12,29,45),(0x8cd2b6d5fd66280,29,54),(0xc70ead7170af62e2,29,55),(0x5491ed24071476ee,29,58),(0x1b1fbe3904201774,31,34),(0x16abcd3e8437cf6a,31,52),(0x532405558d370,31,54),(0x82c4b06ec998f7e4,32,36),(0x817247e450daa488,33,36),(0xaa20aae6253c8d0,33,54),(0x17ebd993265a84e04,34,52),(0x24a4a4f0a9be912,36,40),(0x12716e8bb8ec4dab2,36,43),(0x32a6d851188ee40da,36,54),(0x302f36c2ae078a10c,36,57),(0x13c526892b95683,40,54),(0x400bdee723ec6f6e,43,56),(0x1094296c762826088,45,57),(0x3a485605076dcf56,46,52),(0x10bae7f35d636fce,46,57),(0xbb7c34c165cf70b3,47,57),(0x1a7085ccea0d8500f,52,52),(0x43519c6fbd58d87f,52,55),(0x3d1160e5d2fde023,52,56),(0x1eb45db3d66e5ec5d,52,57),(0x98b2202924877487,53,56),(0x686f3dd77b1102de,53,58),(0x1099d23bdd257e17a,54,56),(0xd9adf40c8789e94,54,57),(0xc84e283db344379,55,57),(0x1abce9bb90d8ae278,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x8033a2ab07d182c,![2,0,-2,2,-3,0,-2,4,0,0,0,0,2]),(0x1083d6b756fca5a8,![1,0,-3,-2,-2,0,-2,4,1,2,0,-2,1]),(0x1614c06016818204,![1,0,-3,3,0,0,3,0,0,-1,0,-3,-4]),(0x95ce6cad2ffef8,![10,-2,-9,3,30,-40,-5,14,7,7,-2,1,-2])]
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
theorem conclusion : AffineWireTree.Solves t18419 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18419

namespace W113Vega13.C00.N18420
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18420
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18420.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x4d8c0eb42cdf4dcd4,0x11012000011,[.raw 2 0x3d77ff5 10 0x13402012c020c020306]⟩,⟨2,0xdb168a034874aa58,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1322f5889375c207a,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13502012d020c020306]⟩,⟨2,0x10fdb07f422005dda,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x665ea95de50add44,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013402]⟩,⟨2,0x2c93282d52cac71fa,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x2f87e5edfa4adb99a,0x110101000120,[.raw 2 0x35ddfdf 8 0x13a020133022204]⟩,⟨2,0x49ab5e0446065f74,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0xd68b31a997c8230a,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x3537f43c0f3aef044,0x101001010021,[.raw 2 0x377ddfd 23 0x1380205360a2f052b1e240220021602140210020f1413]⟩,⟨2,0x7d9d6f5aac9eae7a,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩,⟨2,0x3cdca874cef5b59e,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x945d8741bac4e0b8,0x1001010111021,[.raw 2 0x1f7757d 8 0x133022204013a02]⟩,⟨2,0x7e741e5832bb2560,0x1112010000111,[.raw 2 0x15f7fd5 8 0x139020135020304]⟩,⟨2,0x4cb6547a8a873602,0x110101210001,[.raw 2 0x35dddfd 10 0x137020a020006012f02]⟩,⟨2,0x22d6dc9fa18e9b10e,0x1011010200111,[.raw 2 0x1d77fd5 19 0xa3905360a241422021802160615190f013202]⟩,⟨2,0xc769923d4bbd6aee,0x1011010201110,[.raw 2 0x1d77f57 10 0x12f020a040137020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18420.length) := [(0x14651112fbd89378a0,0,3),(0x1a60af159cebfb7404,0,15),(0x2cb5d2029034a2ac8,0,29),(0x600c5048bb3445fc,0,40),(0xc37637a10e9603bee,0,50),(0x4d4ce43607badc9210,0,54),(0xac250cf27ed4cbb0,0,56),(0x5ce897e358bb58848,3,32),(0x300405b2a343e8ef18,3,35),(0xefd9ea175df5a400,3,40),(0x19d164d302d60fa2a2,3,45),(0x1bddcb0ef04b317928,12,18),(0x14a9b3800998a04810,12,22),(0x1519a2f8d77beacde8,12,54),(0x106464b2cc3c7cfe22,12,56),(0x23076d0c3d49eebef0,12,58),(0x150acffe31561b23d8,14,34),(0x92bf38755b15f0364,14,36),(0xcf6fb1c35f91c234e,14,56),(0x54e55f6638ecf260,15,40),(0x61638d58ec080e0d4,15,54),(0x3f60a258ac5154fe0,15,57),(0x5497c99eb1a424e3c,16,52),(0x3cfb02c89ce31340,18,18),(0x3a11cdac944b9adbc,18,47),(0x2a09a54c2c5cc026c,18,49),(0x1c20ca7f5a634bf20,18,53),(0x2383b717d7effb9fe,18,56),(0x7080eaebe8e9948aa,22,47),(0xe96b21cd5124e2f4,24,29),(0x3f61c75d2aaba050,24,34),(0x20f9c2e2a8f1b95c8,24,36),(0x961361f7944c71a,24,40),(0x2b92f0dd6fa71df94,24,43),(0x8ec173580508ec0f8,24,52),(0x5b2b56186677bb706,24,55),(0xd0728f70c1c042868,24,56),(0x4eb2d4ea213e2de36,24,57),(0x44155d98022ea6cbe,26,56),(0xf4fe6b7b14fec086c,27,36),(0x30aba2dc419061be8,28,55),(0x6edc0cb29a071b23c,29,45),(0x33f89162dc225cac0,29,55),(0x318f2b2f1aa285d40,32,34),(0x686ef388646a38a00,32,36),(0x1e30f4f2a919728a0,32,56),(0x9fa043a201e95bb4c,33,36),(0x1128e7dd90d6e5838,33,56),(0x229ba41acf15175e42,34,46),(0x925f3d03dd3db482,36,38),(0x2970308614f988814,36,40),(0x20a40c70a5c18f9a00,36,54),(0x33f225e33ae5c5f40a,36,57),(0xd9d0ee493bc1696a6,36,58),(0x5f37272d041598d1,40,45),(0x31423457c98ae3b4,40,46),(0xad0e1671caf35fa3,40,52),(0x2e7cef7a8a1193d4,40,54),(0x13ebfff5531601974,40,56),(0x66934191a360ec529,43,43),(0x383b0537c8dfdcfa2,43,46),(0x4231500a06a72b27a,43,47),(0xd9f178e9f639f49b2,45,54),(0x22c1d41cebadb60a2b,45,57),(0xcca786d1bd11386d,51,54),(0x16f6e1c194bc80a73,51,56),(0xd985df03c0406b0b0,51,57),(0x27903a4480b0c9beab,52,52),(0x9786bcbc58d51cef6,52,57),(0xff8b8bb91dc4c48d,53,53),(0x8a6f3a63b5ca95e0d,53,55),(0x472f6018a552c3113,54,55),(0x1d57d9a3e54ee8fe06,54,56),(0x11bc2fdb69955affc8,56,56),(0x10609c29fe29916af0,58,58)]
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
theorem conclusion : AffineWireTree.Solves t18420 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18420

namespace W113Vega13.C00.N18423
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18423
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18423.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xb14d03aa730ddbc,0x1102100111100,[.raw 2 0x17df55f 8 0x13a020b04013402]⟩,⟨2,0x395a70fe6e7640e6,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13a020134020b04]⟩,⟨2,0x2e0f16255b1179a4,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13a02012d02]⟩,⟨2,0x3b78829361639839,0x11012000011,[.raw 2 0x3d77ff5 10 0x13402012c020c020306]⟩,⟨2,0x1d14e129974d8ddb,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x200b6a2773cd6e78,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x135020c04012d020304]⟩,⟨2,0x273e2d8ab6585c9e,0x1102111000,[.raw 2 0x3f5f57f 10 0x135020304012d020c04]⟩,⟨2,0x7d7e6e266a1cb98,0x1101210000,[.raw 2 0x3f5ddff 12 0x13502012d0222020c020308]⟩,⟨2,0x20534aacad91818,0x12011000011,[.raw 2 0x3df5ff5 8 0x13402013a020b04]⟩,⟨2,0x2cedda6d5a44c1e2,0x101001020011,[.raw 2 0x377dff5 25 0x1380205390a36052d052b1424022006180416080f0a0c1915]⟩,⟨2,0x43ae627050240192,0x101001010021,[.raw 2 0x377ddfd 25 0x1380205390536052f052d1424021604140210020f0a0c1415]⟩,⟨2,0x4a6046a4fdff810,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x26735d438f9afaac,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x18d011041a2d5556,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5360a241422021802160215040e0f0f013202]⟩,⟨2,0xf06100fdb6abcb,0x11012000111,[.raw 2 0x3d77fd5 10 0x1340202040132020c04]⟩,⟨2,0x1465350e8f1dd56f,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0x270ffafb3633d60e,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩,⟨2,0x2ec04789603edb2,0x1010110101120,[.raw 2 0x1dd775f 25 0x5390536052f052d1424021604140210020f0a0c1415013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18423.length) := [(0x1074b111692270ecc,0,15),(0x6efc1dc4108bc254,0,16),(0x67e8b5dab386c81c,0,31),(0xef58915c1c678764,0,33),(0xb19362d34dac6a2,0,40),(0xd5ffbdca220ec380,3,26),(0xaf3639ba77ebe834,3,33),(0x1b1fc119b1c5d2c94,12,14),(0x67e8b5dab386c81c,12,18),(0x9d2ba4f779f8dc,12,22),(0xead7b6909d426088,13,56),(0x143160a928204f4,14,15),(0x38b4f1950a1462b0,14,35),(0x88f42d2cf8153126,14,43),(0x5fee91e87993c078,14,54),(0x2c6e61f3ab16c38a,14,55),(0x5e5c5725308d772,14,59),(0x489585857c42e7ac,15,29),(0x549d0c4325a43a00,15,31),(0x123bee383f990550,15,40),(0x4e3030ef6b365498,15,56),(0x349ce953ae4f65e8,18,35),(0x5ef2d9fe77f7292e,18,56),(0x8777692fb83d057c,18,57),(0x90ab8e27bd1047bc,19,58),(0x116dcff49847a78f0,22,36),(0x5a25f092eecb213a,22,59),(0x2194291767b39838,24,24),(0x6dd772f2d1e5dc0,24,40),(0x2c2fe3577ff8ddf4,24,52),(0x86e0ba7860631f64,24,54),(0x33c6f2c7105735cc,24,56),(0x840d62edc92acfc8,24,59),(0x3d5db566cd88cf0,25,59),(0xceb0dd0c27baa64a,26,58),(0x109b9495bd4ad99ee,26,59),(0x18ce1ec71f0b62628,27,36),(0x2105f894d721c812,27,45),(0x254c4f8c3522fcb8,27,54),(0x41cefa534f10e39a,27,57),(0x48675a354617e960,27,59),(0xa26ff791f9afecfa,28,57),(0x9e6859ee8f52506,28,59),(0x62f925d82c830aa0,29,36),(0x122ca99cca1f132d6,29,45),(0x49a5eb46bd779a78,29,54),(0x10539cebc1d0dd1a2,29,56),(0xff2187f7e8ba9b20,29,57),(0xea3bd43713cd9980,29,59),(0x1804b2fc9530091a,31,45),(0x43827100fd2d2410,32,58),(0x4d9facee33b83c04,33,36),(0x86cc71191f7ca3c4,33,58),(0x182cf60feec2a144,34,39),(0x32de798e0b6eee6,34,42),(0x58098757d59d11e,35,39),(0xb891fc686b1c028a,35,58),(0x848fbc43e5fd7dc6,36,56),(0x189d9ab129cba30,38,59),(0x1eda29c2c289dd,39,55),(0xc441e068bea9048,39,57),(0x22afe26929df7257,40,54),(0x2d91ff6004d4a58,40,56),(0x1c80658e566697d5,40,59),(0x3c6d84ccefd0ca1,42,46),(0x11ac28e8be0b99361,44,58),(0xa83ba9069841eca5,46,52),(0x25cb53f4d1debc4f,46,59),(0x1ba26d245da27a72,51,56),(0xec8ef0eb2cc9449a,52,52),(0x62660bf31e9a8dc9,52,59),(0xd55cba0dcf02fc64,56,59),(0x38dec247ac14db9c,57,58),(0x74b8be19bf674d68,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t18423 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18423

namespace W113Vega13.C00.N18425
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18425
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18425.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0xc23e69fd20e75bee2eee,0x1101001010021,[.raw 2 0x177ddfd 16 0x138020c04013b0134012f022402220a]⟩,⟨2,0x2355e6a1c202b3fa3a98,0x11012000011,[.raw 2 0x3d77ff5 10 0x134020132020c020206]⟩,⟨2,0x7189e07e241151da6d92,0x21011000011,[.raw 2 0x3f75ff5 10 0x13402013b0222020c06]⟩,⟨2,0x3db172306df5dc717a,0x100102111100,[.raw 2 0x37df55f 8 0x132020204012b02]⟩,⟨2,0x176302c9d3019c2406f96,0x101001020011,[.raw 2 0x377dff5 27 0x13802053b0a390f36052d052b1e240818061602150e0f0a0c2817]⟩,⟨2,0xf2adf2204c95ba828a72,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020132020204]⟩,⟨2,0xc4d2d262d2161707aa9e,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13a020134020b04]⟩,⟨2,0x1ba22bbaf89586530712,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13502012d020c020306]⟩,⟨2,0x7b2ca818af2ba2c37682,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x135020c04012d020304]⟩,⟨2,0x275e9edbe1da3fefd992,0x1102111000,[.raw 2 0x3f5f57f 30 0x4b3c323b193a7d394b384b34192e0327022632220a1801af17012d020c04]⟩,⟨2,0x171ba48b153b71b9b9c9c,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13a02012d02]⟩,⟨2,0x56dd610a31f15e525c0,0x1102100111100,[.raw 2 0x17df55f 8 0x13a020b04013402]⟩,⟨2,0x5a91c29a3e76bd69f796,0x1101210000,[.raw 2 0x3f5ddff 12 0x13502012d0222020c020308]⟩,⟨2,0x243ccf5411b1e57e5576,0x110011000211,[.raw 2 0x35f5ff5 6 0x12d02013a02]⟩,⟨2,0x243e47ad329c597489ec,0x120100111100,[.raw 2 0x37df55f 8 0x13b022204012b02]⟩,⟨2,0x87e5eec6b766f81d54f8,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x50cd47b6d2321832a1fa,0x11001010021,[.raw 2 0x3d7ddfd 10 0x13602012f0224020b06]⟩,⟨2,0x2f2e4103421760a9cfd8,0x100101211000,[.raw 2 0x37ddd7f 25 0x13202053a0536052e052b0a24142202160215020f040e1415]⟩,⟨2,0xc4234269df49975aaaee,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩,⟨2,0x1239d0294b07290d47a6,0x100101210001,[.raw 2 0x37dddfd 12 0x13c0137012d06012f020a04]⟩,⟨2,0x2612667e4bab6752bb36,0x11012000111,[.raw 2 0x3d77fd5 12 0x13b012e012b060132020c04]⟩,⟨2,0x248566b04eb825d8d0e6,0x11012001111,[.raw 2 0x3d77f55 23 0x53b053905380534021f02180416020e0a110137020c04]⟩,⟨2,0x3148acbba000d9558960,0x1001011200011,[.raw 2 0x1f75ff5 14 0x132012e012b020c08013b022204]⟩,⟨2,0x28ceb1d52c06dccff82,0x1001010100211,[.raw 2 0x1f777f5 8 0x12e020c04013b02]⟩,⟨2,0x165be9ad3464d3cd96c2,0x10110101120,[.raw 2 0x3dd775f 16 0x13b0134012f022402220a0138020c04]⟩,⟨2,0x34460b7244b2ef78986a,0x1010110101120,[.raw 2 0x1dd775f 25 0x53b05390a36052f052b1e240418041602150a101e15013802]⟩,⟨2,0x4adcbb92a5d5d10841e8,0x1011010200111,[.raw 2 0x1d77fd5 25 0x53a0536052e052b0a24142202160215020f040e1415013202]⟩,⟨2,0x24a4c72a1ee7abefb424,0x1001010200111,[.raw 2 0x1f77fd5 10 0x12e020c040132020a04]⟩,⟨2,0x22e56ec940413b798aca,0x1001100211001,[.raw 2 0x1f5fd7d 29 0x13c02323714361934282f052e282d14230a2002150c10080f080e4619]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18425.length) := [(0x3ad6ffb83cfa1578e518,12,39),(0x3a96aeec5bd72774efd4,13,14),(0x37726feb234b48941e94c,13,56),(0x9b1e8218202e9f2c1ff4,14,15),(0x47b9d6908d6901ffaf58,14,25),(0x1fe7fd3f06c90ba783998,14,43),(0x106e187b0bcb97fa2d322,14,54),(0x7d270f1a89ebb3c42e8,15,31),(0x355effb74c78f47e60e7c,15,36),(0x4d5ffcc65928e21139aa,15,40),(0x3795934cb62f1ac0a3da0,15,60),(0x6a3e7de51690c90da4e0,16,16),(0x17639bdf435b97be17b98,16,45),(0x1ca0371d7c91cf971c616,17,57),(0xd42b9a06c4d13829e96e,17,58),(0x1994c720976bafcc50b26,18,54),(0x2a21d6c5fa9a4b8e3f97e,19,56),(0x10205ef0ac85cffacced0,20,46),(0xa60e69613ab13aacaa6c,22,36),(0x81767a3758a2bca60008,24,24),(0xa8c5b05546600c716ef0,24,25),(0x1272cecfadb579ec85a4c,24,46),(0x20863c859069aeba861de,24,54),(0x14ece11fac04de7b7c4e,24,55),(0x34453e29074a9321defe4,25,60),(0x1d89eaa218a9a97a7e2e2,26,56),(0x4ca2b37838cda5c3de406,26,60),(0x2cb6e71cc98ad26a4414c,27,36),(0x2feca870c99a68815752,27,55),(0x1c82d4b45a933ba41172e,27,57),(0x2cf14983d700a0e680d3c,28,36),(0x1b154200d6d63008bf0e2,28,57),(0x4b840d2584a77d41c2c80,29,57),(0x116058f4cb7a561363c7c,31,33),(0x55f900cd388861b2a6cd8,31,34),(0x1be14a3cd76c12431f758,31,36),(0x1ec8b1142a580d2cf2342,31,45),(0x269e3d20fffd056a905d0,32,55),(0x131d91f89b762a94782f4,32,58),(0x148e73c4f966a1b53b41a,32,59),(0x1bfcb671d7d929b3a6c6a,32,60),(0x349099e68e4daca2d514,33,33),(0x5627e65d800f76e8d880,33,36),(0x213995ae20cc91546560,33,55),(0x1bebfc22be307c4f669a,34,40),(0x4615996e2c1e7a244582,34,42),(0x3ecda0465c9eb9ccd88a,35,39),(0x6e85c20101258a6853be,36,40),(0x6b5295717ed0a1c30a1c,36,42),(0xcdfdb8e58d136ead8fe,38,56),(0x271d50b9b23d15cc7dc9,39,46),(0x349f707873d25056f5d6,39,57),(0x4997126faf7a9fa0ab37,40,52),(0x3659284e44decbf82a37,40,54),(0x60d2360fd591453b6fa,41,46),(0x4e12eb9e727ca38d88ac,41,56),(0x330b64e8806901a6393b,42,46),(0x4408cbcece252b2d1937,42,54),(0xa537974b4dc834ca89d,42,57),(0x72db0a4edd824460414,44,44),(0x2319682688d53e8993738,44,59),(0x148ebe4e2006ef99005cd,46,53),(0x48000d0a986d28574dd6b,52,52)]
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
theorem conclusion : AffineWireTree.Solves t18425 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18425

namespace W113Vega13.C00.N18427
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18427
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18427.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x27429a4865ad0fdbcda6e,0x112101010001,[.raw 2 0x35dddfd 12 0x13d013b0134022208012f02]⟩,⟨2,0x8a82887d726695b81f9484,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13a020134020b04]⟩,⟨2,0x13a8cfe49c3e74a1a72cd0,0x11012000011,[.raw 2 0x3d77ff5 10 0x134020132020c020206]⟩,⟨2,0x28d225ce62ef9c5fc39778,0x21011000011,[.raw 2 0x3f75ff5 10 0x13402013b0222020c06]⟩,⟨2,0x81fe7ee09287262e08282a,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13a02012d02]⟩,⟨2,0x801b1a766816c299855334,0x1101210001,[.raw 2 0x3f5ddfd 14 0x135020004013c0222020c020308]⟩,⟨2,0xc9d36516627eb029a2dd4,0x1101001010021,[.raw 2 0x177ddfd 16 0x138020c04013b0134012f022402220a]⟩,⟨2,0x2a28c0ce2993497117e00a,0x1102100111100,[.raw 2 0x17df55f 8 0x13a020b04013402]⟩,⟨2,0x438c10b533f9ed35069f44,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13a0137012b06012d020304]⟩,⟨2,0x656441171e455e6843e018,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020132020204]⟩,⟨2,0x85b616f9843c13785b2800,0x1102101010001,[.raw 2 0x17dddfd 12 0x13d02013b0134012f022208]⟩,⟨2,0xc1ec98f4ee32cf0847b842,0x101001020011,[.raw 2 0x377dff5 27 0x13802053b0a390f36052d052b1e240818061602150e0f0a0c2817]⟩,⟨2,0xcb535a17271fcb32dbeb1e,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xb40fb4e1036293b70b5738,0x101001010021,[.raw 2 0x377ddfd 31 0x13802143c143a19390a36192b5a240221061a0c1602150c141410060f641b]⟩,⟨2,0x12bc91fb31b0bdcf118df2,0x1120100111100,[.raw 2 0x17df55f 10 0x13b0222020c06013402]⟩,⟨2,0x157a7ba9bec84cc9593592,0x11011000021,[.raw 2 0x3d75ffd 16 0x13402013b0138012f02240222020c0c]⟩,⟨2,0x18f77c4a1025ce8ca3a5f4,0x11001010021,[.raw 2 0x3d7ddfd 10 0x13602012f0224020b06]⟩,⟨2,0xd3cc83203fd44da682d30,0x100101211000,[.raw 2 0x37ddd7f 19 0x1320205360a241422021802160215040e0f0f]⟩,⟨2,0x82fc76c8f1296785b78bb6,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩,⟨2,0x6ab751aea1c38df69848f6,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5360a241422021802160215040e0f0f013202]⟩,⟨2,0x19c6e7c34dcdd884c9b702,0x110101011200,[.raw 2 0x35ddd7f 8 0x13b02012e020c04]⟩,⟨2,0x8761ea2f5bc0b7f73545a0,0x1001010200111,[.raw 2 0x1f77fd5 10 0x12e020c040132020a04]⟩,⟨2,0x2150db148cbcad9da7d0cc,0x110012001110,[.raw 2 0x35f7f57 23 0x13c020304193d0f3905360a2414220218021606151911]⟩,⟨2,0x2d102665ab22f5697fea0c,0x1110012000110,[.raw 2 0x15f7fd7 25 0x13c020c04053d0a390536052e021f021c0218021602120f13]⟩,⟨2,0x1f0d4a57094ce2c70801f6,0x1010110101120,[.raw 2 0x1dd775f 31 0x143c143a19390a36192b5a240221061a0c1602150c141410060f641b013802]⟩,⟨2,0x24be093b78348c2ab6ab8,0x1010100211,[.raw 2 0x3f777f5 8 0x12e02013b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18427.length) := [(0x6df69c026d7925a3b3b30,0,40),(0xc6ea1ed4d1e080a2072ec8,13,56),(0x10f995b27b4bda35fc8e71c,13,61),(0x5758f5460cd704d6ea00,14,22),(0x80819ef3b42a47e370e650,15,15),(0x149d5a149c5d596c6ee6200,15,31),(0x3605037abc7f462042cb18,15,40),(0x1d637a3fbb192a8f72dc10,15,45),(0x5f530f7424fa5ca30d11a,16,46),(0x5d913f8d0e0e39b402e200,17,57),(0xd4f0efdf85a72ddcc4b996,17,58),(0x32e3ca794bcd3879d37b4,18,56),(0x3d01245d2b778afe511558,20,46),(0x12d44dcd027ff99729ed06,20,60),(0x18e86a65928a2db72f0f30,21,22),(0x433997c6d3fc208b16542,21,58),(0xebc2eb84f301c581959168,22,22),(0x1c7b4c126b9b5c9a91408,22,42),(0x16bf2d20da87b39db5df7d2,22,43),(0x7f20c2076b90e72d2b0988,22,47),(0x45bde82b7f2d87491d0a80,23,54),(0x140e719cf75008bae96bbc,24,25),(0x29bb94d1e9b20d370e8aea0,24,57),(0x34364e925bff2c3695c1fe,25,58),(0x654cdb8b06ddd5207e0574,26,26),(0x182150d2711ff4fdfbc18be,26,56),(0x23515db30ce0e7eff000402,26,61),(0x41c0be7e260f392dd90788c,27,36),(0x19a87ae0a0bea24a49b7df6,27,54),(0x23ceddf3f6809dbf288866,27,57),(0xfb185efc3bc8e1212a06cc,28,36),(0x2a283a3d6d77c0723f8991a,28,57),(0xc9486f2098e92ac1c4fa6c,29,55),(0x1d181724b7973efc6d721d8,29,57),(0xf6fc57c2a1714d4422f648,29,60),(0x81ca6fc13922686e646244,31,33),(0x170941a62cdad340e46696,31,45),(0x11ac6c4676c3423b028ce36,32,59),(0xd5d6f98e9d30076aee8d82,32,61),(0x3c4f3534920b2168afd99c,33,33),(0x18228bf67c1e34be8b6c716,33,55),(0x1673f523095dcacfe929aee,33,56),(0xe53692b5cf9aef36f72d22,33,61),(0x11a8286e438942b295b126,34,38),(0x1f3180a1ad4f8b20a7300a,34,39),(0xe43bbdcb5157cee69b55e,34,41),(0xe5b94bef33dae76a73140,34,42),(0xc405d81dd299ef6a3c902,36,39),(0x42b13a79e32eef884be676,38,57),(0x16e66fab7b23bcfcf841aa,38,61),(0x2d99571537e2ccd354f5c,39,52),(0x70d00befb2181a6badbf,39,54),(0x2b07e3166cf02ac6474767,39,60),(0x940abb105680a7b62816b,40,45),(0x2d668096a8acf34b39d78e,40,52),(0x3ef0b3095ba0e3e37e7e18,40,54),(0x334d159ffebc5b9afef989,40,56),(0xfb3ed7d003c3aca3ff9b4,40,61),(0x2befe2b7325012221ea804,41,46),(0x1a9f5853bc60f08dcd15bc,41,56),(0x4da738d2ea7b1ecfdd3f1d,41,61),(0x3f6092b6d3dab70500949b,42,57),(0x10b9d1a005863549cf77f4,42,59),(0x1f4a7103febb181174a2fa,42,60),(0x24632f64a8137d6e70fa865,51,56),(0x47ecb4ef938d3830062c6d3,52,52)]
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
theorem conclusion : AffineWireTree.Solves t18427 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18427

namespace W113Vega13.C00.N18428
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18428
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18428.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3fa919a8,0x1102100111100,[.raw 2 0x17df55f 8 0x13a020b04013402]⟩,⟨2,0xb97986b4,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13a02012d02]⟩,⟨2,0x7f523350,0x11012000011,[.raw 2 0x3d77ff5 10 0x134020132020c020206]⟩,⟨2,0x70c209e6,0x101101210001,[.raw 2 0x375ddfd 27 0x53b053a0f371e2e0f2c01280a1d0a12020e0a003715013d020c04]⟩,⟨2,0x62cbdbf0,0x1102111000,[.raw 2 0x3f5f57f 12 0x13a0134013206012d020c04]⟩,⟨2,0x50e8a8,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13a0137012b06012d020304]⟩,⟨2,0x3808e336,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x6e6c4bde,0x1120100111100,[.raw 2 0x17df55f 10 0x13b0222020c06013402]⟩,⟨2,0xac195468,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x13e206694,0x101001010021,[.raw 2 0x377ddfd 27 0x138020a3d0a3a05390f2b1e240221021a021504140810020f2817]⟩,⟨2,0xe193130e,0x1011012000111,[.raw 2 0x1d77fd5 17 0x53905360a2402180216060e0a0d013202]⟩,⟨2,0x7b935906,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5360a241422021802160215040e0f0f013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18428.length) := [(0x2cc735aa4,0,11),(0x2c2cc30b88,0,12),(0x98a0e534c,0,15),(0x2630b774,0,24),(0x64d7cd1e0,0,29),(0x1133aa76e,0,40),(0x30a22db84c,0,56),(0x202ac541e,0,59),(0x15721ee2e,0,60),(0x7b6fe712c,3,12),(0x92295f44,11,15),(0x16016c20c,11,54),(0x16f1fc352a,11,56),(0xaa8d89840,11,57),(0x585e80988,12,12),(0x8803fea70,12,14),(0x525309dd0,12,22),(0x5a4f8e590,12,24),(0xa088a43c,12,40),(0x230edd307a,12,56),(0x2815f91afe,12,58),(0x444780ee,12,59),(0x3a88e5fc,13,24),(0xcbff7410,14,14),(0x71bb267dc,14,36),(0xd2128df6,14,46),(0x2e5dce82,14,60),(0x6fb18568,15,24),(0x19ffb485c,15,29),(0x1c1da04e0,15,36),(0x672c08dc,16,34),(0x8259a8a8,16,36),(0x5d91037c,18,34),(0x10700cf0,18,35),(0x9cb710dc,18,54),(0xd2128df6,18,56),(0x46f981c64,18,57),(0x2e7bab0d2,18,61),(0x1133bde18,22,22),(0x8f9421150,22,36),(0xd2128df6,22,46),(0x4e09ad00,24,24),(0x185a5600,24,29),(0x1b7c20ed0,24,34),(0x1f588f274,24,36),(0x29e455d8,24,40),(0xeb133eb8,24,54),(0x6009abd92,24,56),(0x4ea2528,29,35),(0x64dce538,29,54),(0x13d12f6fe,29,55),(0x4e206c2dc,29,56),(0x4a681656e,29,57),(0x705153f4,31,34),(0x40e121b0c,31,36),(0x5f145c9e,31,61),(0xee4aab78c,34,36),(0x1a5b1fd4,34,39),(0x23a05cbc,34,40),(0x120b20a4a,34,46),(0xd1910088,34,47),(0xad6318ae,34,50),(0x2d56d2cd4,34,52),(0x18866038a,34,56),(0x12df103474,36,36),(0x11cb9a96,36,40),(0x68a9c7b8,36,42),(0x762332052,36,52),(0xaacf61952,36,59),(0x188fc6b40,36,60),(0x57093113b,43,56),(0x551b75245,46,52),(0xac24a6380,46,58),(0x95345421c,52,52),(0x946fbe538,57,58),(0x3d668d3fd,58,60),(0xc6f0702d,58,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t18428 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18428

namespace W113Vega13.C00.N18431
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18431
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18431.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3a2b5b0b1e99701635a,0x101001020011,[.raw 2 0x377dff5 21 0x1380205390536052b0a2402180216060f0a020f11]⟩,⟨2,0x23844504e739c8325de,0x101001010021,[.raw 2 0x377ddfd 23 0x1380205360a2f052b1e240220021602140210020f1413]⟩,⟨2,0x38c3a06c35b38e3470c,0x11012000011,[.raw 2 0x3d77ff5 10 0x134020132020c020206]⟩,⟨2,0x49500c00d66e2a59626,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x9e15a00f7740fce79c,0x1101210000,[.raw 2 0x3f5ddff 10 0x13502013b0224022306]⟩,⟨2,0xa00a5f76e87da53c34,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x135020c04013b0139012d06]⟩,⟨2,0x3ed978d997b26b18cde,0x110101010021,[.raw 2 0x35dddfd 23 0x53a0537053614240a220421041d020d0a0c1913012f02]⟩,⟨2,0x5007fbd9739b2d3302,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x118a47adc5526cbf356,0x1110012000111,[.raw 2 0x15f7fd5 12 0x12d020c04013b0139013506]⟩,⟨2,0x1700bba15230f7ff488,0x1011010200111,[.raw 2 0x1d77fd5 25 0xa3c05360a2e0a2b0a241422021802160215040f1915013202]⟩,⟨2,0xb8a64d9d39bf1b77b0,0x1100102111100,[.raw 2 0x17df55f 10 0x132020c020206013402]⟩,⟨2,0x1d1e1f5714f7b3cefbe,0x11012000111,[.raw 2 0x3d77fd5 10 0x1340202040132020c04]⟩,⟨2,0xb5d82b3a293b3dec8e,0x1111010002111,[.raw 2 0x1577fd5 6 0x13b02013902]⟩,⟨2,0x790c55fc8b33565470,0x1001010101120,[.raw 2 0x1f7775f 23 0x12f02053a0537053614240a220421041d020d0a0c1913]⟩,⟨2,0x574ea9ccab13f983b0,0x110012001111,[.raw 2 0x35f7f55 12 0x13b0139012d060135020c04]⟩,⟨2,0x15d12410791c9e83adc,0x1011010201110,[.raw 2 0x1d77f57 10 0x12f020a040137020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18431.length) := [(0x7592e3de4f99f001834,0,13),(0x2963b9fe86c1887066f4,0,15),(0xb104c5bb481b7c85a68,0,26),(0x1342658509599c99540,0,29),(0x3b22fd0c276598ce158,0,33),(0xff732f076174462060,0,40),(0x1d6d369457eb32e5fe28,12,18),(0x13046b7823f14f4379c,12,56),(0x19600548cb82ddd90ce,12,59),(0xf6157f0b9c5f71120,15,40),(0xb6986f91e63d79ef504,16,60),(0x15d665fb08942bff97c,18,22),(0xea0d22e64d84c977fa0,18,34),(0x53fa370668bb17d9442,18,54),(0xa89565c03cb19e48d6e,18,56),(0xa3e3a39faf1530790b2,18,57),(0x57c487c3c9cb7f6274c,19,34),(0x465e49db0ede57a15a0,19,56),(0x5fba5f419a1e64afa0,20,36),(0x36733c86b4c31c32112,20,46),(0x709b909427b83acef2c,22,36),(0x3d60f23d50e1ed263ac,22,47),(0x8f19961e541fb9aa4d0,22,58),(0x32df90eba475faed348,22,59),(0x1ee240aa0c6b7b3ee6c,24,24),(0xf8ca15454dd4429ab4,24,25),(0x770e5406eec961f744a,24,29),(0x4c68623f333bf81b464,24,34),(0xd3ee979e858a08c2298,24,36),(0x72fdc73cc6a968f600,24,40),(0xc07b69376de7c3ba8,24,41),(0x36107cd1c93e7aad766,24,43),(0x603d64e33a29f38ced2,24,54),(0x6af32045c001705b720,24,56),(0x142af0c5338b2585d44,25,59),(0x57dbc35cf3392053840,25,60),(0x35f58d754afcc02e1a4,26,59),(0x6f49d04c00a4a78a7c4,27,34),(0x92d19155bedfb126368,27,36),(0xa06aff347418903c6c,27,57),(0x575720797b9b2bacd48,27,58),(0xb034003945e3c70708,28,34),(0x962c1f96e184c7e8cdc,28,36),(0x43f3dd826fe610c666c,28,57),(0x6b4481978ddf3972b22,28,58),(0x2ed20f0bb2a34161ffa,29,34),(0x1600d7e0cb778f4109fa,29,36),(0x1d53da16768f8b43146,29,46),(0x9b54012802cdb992863,29,54),(0x1403fc296fcd82fa143,29,55),(0x75f68e43806cd56c984,29,56),(0x77d3398e6d89f0814f2,29,58),(0x9028343df038f57e1a,31,57),(0x722a2b63577b7a78c8,32,32),(0x4584e7ea71824220724,32,36),(0x130bb9ee89a7530c9fa4,33,36),(0x6156d01c41a7e9bef24,33,60),(0x7b3e47b3b4bebabd1e,34,39),(0x1b0dbc6bf7c3baac14a,34,46),(0x1e09902ba34739e08b0,36,38),(0x412753bc86bc995122,39,57),(0x1df5766675ddf66ee,40,40),(0x106826757153e6e34ee,40,54),(0x54da3391f63d742e8a,42,57),(0xe9d73aafd225b839bf0,43,43),(0x1b8cc4ac984c6f2ffc98,43,46),(0xe7e5b2a359445ced9b3,43,56),(0x786c613f14056543608,46,46),(0x43b5774a9673ccc7f2e,51,60),(0x36655a6db7421cc3ee1,52,52),(0xe95d24bb320b039074c,52,58),(0xfcf4d9a0fbb0492818d,56,56),(0x725056247361319a289,57,59),(0xa08ba6633a538d21b2d,57,60),(0x1e1ca08055e73d985bd6,58,59),(0x1027aa07c175e9936615,60,60)]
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
theorem conclusion : AffineWireTree.Solves t18431 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18431

namespace W113Vega13.C00.N18432
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18432.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2af93b66ecc6,0x1102111000,[.raw 2 0x3f5f57f 12 0x13b0139013506012d020c04]⟩,⟨2,0x796d7c54ed82,0x11012000111,[.raw 2 0x3d77fd5 10 0x1340202040132020c04]⟩,⟨2,0x54dbf0b7b1a,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x135020c04013b0139012d06]⟩,⟨2,0x159133de83f2,0x1101210000,[.raw 2 0x3f5ddff 10 0x13502013b0224022306]⟩,⟨2,0x240d4b153bdc,0x111021000011,[.raw 2 0x357dff5 14 0x13b0137013406013c020c020206]⟩,⟨2,0xcb24eb17026c,0x111001020011,[.raw 2 0x357dff5 10 0x13002013c020c020206]⟩,⟨2,0x698e75757af4,0x110101010021,[.raw 2 0x35dddfd 23 0x53a0537053614240a220421041d020d0a0c1913012f02]⟩,⟨2,0x165ffde08d10,0x100102111100,[.raw 2 0x37df55f 8 0x132020204012b02]⟩,⟨2,0x72555f223922,0x1001010101120,[.raw 2 0x1f7775f 23 0x12f02053a0537053614240a220421041d020d0a0c1913]⟩,⟨2,0x2233630c58a4,0x1100120111100,[.raw 2 0x17df55f 12 0x13c013b012c020c08013402]⟩,⟨2,0x505668490738,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5360a241422021802160215040e0f0f013202]⟩,⟨2,0x114045bca19a,0x1000110121100,[.raw 2 0x1fd775f 10 0x13c020c020206013002]⟩,⟨2,0xe83ab00d5908,0x1001120111000,[.raw 2 0x1f5f57f 12 0x13c013b0135020c08012d02]⟩,⟨2,0x628bc0023c8e,0x100101211000,[.raw 2 0x37ddd7f 19 0x1320205360a241422021802160215040e0f0f]⟩,⟨2,0x103d4f3e28d4,0x1100102111000,[.raw 2 0x17df57f 10 0x132020c040134020204]⟩,⟨2,0x2c503847b1a2,0x1211010001111,[.raw 2 0x1d77f55 6 0x13b02013702]⟩,⟨2,0x212644d11bc4,0x100101210001,[.raw 2 0x37dddfd 10 0x137020004012f020a04]⟩,⟨2,0x35f48f33af6,0x1010110101120,[.raw 2 0x1dd775f 23 0x5360a2f052b1e240220021602140210020f1413013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18432.length) := [(0x313c456c0ab94,0,15),(0x165979f86ed5c,0,24),(0x213b8bbb7140,0,40),(0x4765dc23a6a02,0,60),(0x5cd37275d5e4,12,14),(0xf3251452fcb0,12,17),(0x8514a70cd69f0,12,18),(0x5c177d6b80c58,12,22),(0x7e1a1cac27978,12,24),(0xa02353146e0c,12,26),(0x5ddcc59792774,12,29),(0x1f2c39d3d53ec,12,33),(0x3ba58baf960b6,12,54),(0x7643acc9a0c,14,14),(0xc0e1f1e86194,14,36),(0xd0d13b4d877a,14,43),(0x19601b6317668,14,56),(0x4114c3e5eb1a,17,47),(0x15b62ba2449c8,17,55),(0x85d2650827cc,17,56),(0x1bccb5974f5d0,18,35),(0x6a6293ab6c,18,47),(0x75c6b3bb372c,18,54),(0x22fa18375e09e,18,56),(0x302aceb14a2d8,18,60),(0x1842504d005bc,20,34),(0x771130ae6e50,22,22),(0x17cfb66a64624,22,34),(0xcf5a23c72642,22,46),(0x18d8ebb58630c,22,56),(0xd5a4a2645ac4,22,58),(0xf8955893f76,22,60),(0x799f528e882c,24,24),(0x50e6ed4ab224,24,34),(0xf92f4b116e70,24,36),(0x10757f539d2d0,24,46),(0xd575697c0e48,24,54),(0x15590e9e5b67e,24,56),(0x29d32028c29d0,24,60),(0xea9479fa2528,26,59),(0x7c0a7362cca4,27,36),(0x1f64673413cbc,28,36),(0x720ca4cdeb96,28,57),(0x1f65c9dad2fa4,29,34),(0x53c61f842ec30,29,36),(0x21cdf97cc39dc,29,54),(0xcb7d475407b4,29,55),(0x289c5d8358692,29,56),(0x1ce0880584884,29,60),(0x2a4bcef01d8f0,32,36),(0xcb6b3b340608,32,57),(0x9a2f21a83a8c,33,34),(0xbdaa7daf2446,33,59),(0x3c4a4e5c19394,34,54),(0x2781a2d3e942,34,57),(0x77ffbcc79e6,38,57),(0x4daf3086ee8,39,57),(0x47c7f4effba,40,54),(0xff4212a19d8,42,52),(0x484147e865a,42,54),(0x1caa21c0e1bb,43,43),(0x2e44d535f1d92,43,54),(0x1f141e6532f3f,46,52),(0x27b4c12ca42bc,46,53),(0x46cfe9ce2c19,47,53),(0xfb05c3b6018d,52,52),(0xb32f69ec82e4,53,53),(0x1dc6903b97b7b,53,56),(0x3b8d118e1ad7,53,60),(0x4059ef8cad45b,55,59),(0x39a897346d5a3,58,59)]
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
theorem conclusion : AffineWireTree.Solves t18432 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18432

namespace W113Vega13.C00.N18434
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18434
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18434.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x29d06fa1a4d,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x5e75a0c82a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x5a4c4a48b7,0x1001010101120,[.raw 2 0x1f7775f 21 0x12f02053b053a0a240a220421041d020d0a0c1411]⟩,⟨2,0x2a2974c670f,0x110101010021,[.raw 2 0x35dddfd 21 0x53b053a0a240a220421041d020d0a0c1411012f02]⟩,⟨2,0x1271302922e,0x11012000111,[.raw 2 0x3d77fd5 10 0x1340202040132020c04]⟩,⟨2,0x3388c709e8,0x111012000111,[.raw 2 0x3577fd5 27 0x53c19380534052e192d0126021f081b0816040e3c150139020c04]⟩,⟨2,0x748c312325,0x1011010200111,[.raw 2 0x1d77fd5 27 0x53b1e36192e012a0a24142202180e160a0f060e320c4117013202]⟩,⟨2,0x2d84950276,0x1011010201110,[.raw 2 0x1d77f57 10 0x12f020a040137020004]⟩,⟨2,0x21d464df50,0x111012001111,[.raw 2 0x3577f55 27 0x53c19380534052e052d01260a1f0816040e28032815013b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18434.length) := [(0x16d2a964815a,0,3),(0x2a13a7b35e4,0,15),(0x505ecf2fa8e,0,24),(0xef063ea1a84,0,34),(0x61f35db1154,0,36),(0x412af4dd4ae,0,56),(0x8cb740528fd,0,57),(0x1e9d7e88cb2b,0,58),(0x12cd1c57444,2,3),(0x471f28d3d86,3,59),(0x7bfb0670c56,3,60),(0x428b7de7554,9,15),(0x1d5b691a374,9,34),(0x2176e63c084c,9,58),(0x1055f64eebdc,9,59),(0x8118494c6c,12,17),(0x11f21ff18db2,12,18),(0x6eb2a38c91e,12,22),(0x6689779f62,12,31),(0x5a99c79b2ec,12,33),(0xf58649e6062,12,47),(0x7b3ebb4bc1,12,56),(0x611a066cb7,12,57),(0x5572d340e6,14,16),(0x55b5378278e,14,34),(0x36fdd31537b,14,54),(0x16a8885f194,14,58),(0x268080615ac,15,18),(0xd586007da,15,29),(0x355a3b71c30,17,34),(0x25fb2a38c82,18,24),(0x133718ca15e,18,34),(0x115767ddcfa,18,36),(0x63eaa161b17,18,54),(0x604140f362e,18,56),(0xa42b1d98e8,18,57),(0x3155a617fac,18,58),(0x163db6d8e3c,18,59),(0x2957b1cb07,20,54),(0xf2dca731c0,20,59),(0x8013c7a39c,20,60),(0xca82632836,22,22),(0x48095b046a8,22,34),(0x10e3b30d9ec,22,35),(0x3d9e1909c,22,47),(0x7c39e61300,22,56),(0x5404004b160,22,58),(0x1a23c36f76f,22,59),(0x1ed0eb1654,24,24),(0xde71a7c36e,24,29),(0xbe18c295b20,24,34),(0x15ed65a8ee,24,40),(0xf12b74006e,24,52),(0xee39912f3f,24,54),(0x2242eed7f3e,24,56),(0x20b1267d544,24,57),(0x2046097d5e5,24,59),(0x117d8b0fd1,27,54),(0x37a336ff94,28,36),(0x624f4b840c,29,29),(0x7a44e642afe,29,34),(0x10211b1abc,29,40),(0x1c499260d2c,29,55),(0x1b49895affd,29,56),(0x1821ebbe350,29,58),(0x3f196125666,29,59),(0x16654e3a0c22,32,36),(0x373f1673438,36,54),(0x6d807f54124,36,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x194c516a840,![1,1,1,0,3,-3,-2,1,4,-3,1,-2,0]),(0x14473022e6c,![1,0,-1,4,-3,3,1,-1,-3,-1,0,1,0]),(0x1e7dc861328,![1,-1,-4,1,4,1,0,-4,2,1,-1,0,0])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t18434 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18434

namespace W113Vega13.C00.N18435
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18435
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18435.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xbf4c3021ea,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0xb454a4de28,0x1001010101120,[.raw 2 0x1f7775f 19 0x12f023c3c01293c2216210c20241d0c0f730f]⟩,⟨2,0x110777ca55b,0x111021000011,[.raw 2 0x357dff5 29 0x13a020904143c0a3b052e06210220021a0e180216021202100a0f2d17]⟩,⟨2,0x4ba256ff40,0x1011010201110,[.raw 2 0x1d77f57 10 0x12f020a040137020004]⟩,⟨2,0xbf05207c5,0x101101210000,[.raw 2 0x375ddff 17 0x137020904053c053702210616020f0a0b]⟩,⟨2,0x50eba7b614,0x1000120111100,[.raw 2 0x1fdf55f 29 0x143c0a3b052e06210220021a0e180216021202100a0f2d17013a020904]⟩,⟨2,0xd2f7bd2687,0x111001020011,[.raw 2 0x357dff5 27 0x13002143c0a3b052e06210220021a0e180216021202100a0f2d17]⟩,⟨2,0x21c86e5de0,0x1000102111000,[.raw 2 0x1fdf57f 21 0x139020c04053a05380220021b02180216020e0a0f]⟩,⟨2,0x3f664ecce7,0x111012000111,[.raw 2 0x3577fd5 21 0x53a05380220021b02180216020e0a0f0139020c04]⟩,⟨2,0x533faddb65,0x1011010200111,[.raw 2 0x1d77fd5 27 0x233c5536042a018c22061a0e182216140f0e0e460201aa15013202]⟩,⟨2,0x17947f0086,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013702]⟩,⟨2,0x25091d65d3,0x1111012000111,[.raw 2 0x1577fd5 22 0x22a0128012701261421141a3c0e0a0d01af11013902]⟩,⟨2,0x912768214e,0x100101210000,[.raw 2 0x37dddff 22 0x13702012a01290128012701261421141a461601af11]⟩,⟨2,0x21bac46de8,0x100101210001,[.raw 2 0x37dddfd 10 0x137020004012f020a04]⟩,⟨2,0xed172a5ecc,0x110101010021,[.raw 2 0x35dddfd 19 0x3c3c01293c2216210c20241d0c0f730f012f02]⟩,⟨2,0x79d742232e,0x102111000,[.raw 2 0x3fdf57f 22 0x13902022a0128012701261421141a3c0e0a0d01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18435.length) := [(0xb36a9854892,0,15),(0xf17cc4ff18,0,23),(0x5ba9e79d084,0,24),(0x12f34391dcc,0,26),(0x2dbf03c0b44,0,31),(0x25cccc4a24,0,33),(0xa381b9a8,0,41),(0x2303f094c66,0,60),(0x483538b8dc0,2,36),(0xa304949b61,9,39),(0xe71844dfc,9,40),(0x1561f2f9998a,9,59),(0x971a4b217ad,9,60),(0x578b94f62da,12,15),(0x3cbd363abc6,12,17),(0x6db7e531294,12,33),(0x6c37ad0270,12,56),(0x85d207b92,14,14),(0x67059eb536,14,16),(0x81e0231db0,14,29),(0x7e3a72e90,14,42),(0x5a54071625,14,44),(0x1411c1b519e,14,45),(0x28992dfb7e,14,46),(0x358472ecb9,14,55),(0x309b22f50c1,14,56),(0x3bdeab47674,14,60),(0x1d5489ba080,15,29),(0x2712c65e8,16,17),(0x1599a3d8bc,17,20),(0x3e0245bfdbc,17,34),(0x79f79243f4,18,24),(0x110b018b9c,18,40),(0x12fc427ce42,18,54),(0x4f0b383a7fe,18,56),(0xb80af3bc6e,18,57),(0x17dacfb8a6c,18,59),(0x14d0dad99f3,18,60),(0x200f5d6cc34,22,22),(0x121a8da7bb2,22,29),(0x2fb59f714d8,22,34),(0x954a7fbfe,22,40),(0x142e8ceffaa,22,56),(0x43a09a33bd9,22,60),(0x2817bd10afa,24,24),(0x1cede2f2e1a,24,29),(0xa50548f49c,24,33),(0x6347463dbe4,24,34),(0x142e8ceffaa,24,54),(0x493ae0a9fb5,24,60),(0x506b7870c0,26,29),(0x2b6256db40,27,32),(0x23102b935c2,29,29),(0x10a151adbe4,29,33),(0xd18568a0a,29,42),(0x2cf814b352c,29,46),(0x1c13c9560c4,29,54),(0x590559761e9,29,60),(0xc66dabff8c,31,32),(0x489d7996dfc,32,36)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t18435 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18435

namespace W113Vega13.C00.N18441
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18441
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18441.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0xab5c760ce397e475552fa4b4,0x11021000011,[.raw 2 0x3d7dff5 14 0x13402013a013901380224020b0a]⟩,⟨2,0x9e9b53752a3aaee6107b386,0x11012000011,[.raw 2 0x3d77ff5 10 0x13402013a0138012c06]⟩,⟨2,0x18500c3bb2731be627597360,0x1100102111100,[.raw 2 0x17df55f 10 0x13a0138012c06013402]⟩,⟨2,0xf18bb6f4f1853c91995c5ce,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13d020134020b04]⟩,⟨2,0x1e31803b3a8c4a8adffd9b14,0x100102111100,[.raw 2 0x37df55f 8 0x132020204012b02]⟩,⟨2,0x2d519acd8cf9fb9a3ea79fe,0x1102111000,[.raw 2 0x3f5f57f 14 0x13c0138013506013b0138012d06]⟩,⟨2,0x1d808a504977e01bb755dbbc,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13d02012d02]⟩,⟨2,0x2f4f44c6874441a1897681e8,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13502013a0138012d06]⟩,⟨2,0x21b827bc5b48b723ba874234,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x13b0138013506013c0138012d06]⟩,⟨2,0x20548966c6591e52296dc296,0x1001010121100,[.raw 2 0x1f7775f 12 0x13a01390138060130022404]⟩,⟨2,0x9ff5c71f75ea01859392018,0x1001010201110,[.raw 2 0x1f77f57 10 0x12f020137020a020006]⟩,⟨2,0x749281d24d1ae5df5405faa8,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x34c7d4ee0d90a788698a33b0,0x100101211000,[.raw 2 0x37ddd7f 25 0x132020f3b0f3905380f36012a1e240a221016040f020e2d15]⟩,⟨2,0x3d398aebd90dcc8428189ec8,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xdbf087b1b40639aa34216ea,0x110101210001,[.raw 2 0x35dddfd 10 0x137020a020006012f02]⟩,⟨2,0x63c22c82c1c30c36ccc8504,0x1100120111100,[.raw 2 0x17df55f 14 0x13a013901380224020b0a013402]⟩,⟨2,0x37384929d3c5e8a91fe57b02,0x2010110101100,[.raw 2 0x3dd775f 6 0x13802013b02]⟩,⟨2,0x7e1ef5061e378ebd81433ce,0x121001010011,[.raw 2 0x377ddf5 6 0x13002013802]⟩,⟨2,0xe8db7a52ea813ad2efd0032,0x2101001010011,[.raw 2 0x377ddf5 6 0x13b02013802]⟩,⟨2,0x88cbbadd13b74d39e3ac4aa,0x111021000011,[.raw 2 0x357dff5 14 0x134020b04013a01390138022408]⟩,⟨2,0xf56656535a4f774dc1c8794,0x1000120111100,[.raw 2 0x1fdf55f 14 0x13a013901380224080134020b04]⟩,⟨2,0x5966e9e9327a3140b8161da,0x1020110101100,[.raw 2 0x1fd775f 6 0x13802013002]⟩,⟨2,0x6c8e6e7e6bb9c972c2d0c30,0x1001010200111,[.raw 2 0x1f77fd5 12 0x13b0138012e060132020a04]⟩,⟨2,0x945cb872fce324d89eba68c,0x100101210001,[.raw 2 0x37dddfd 10 0x137020004012f020a04]⟩,⟨2,0x404f744542e0b84580c3ee4,0x1011010200111,[.raw 2 0x1d77fd5 25 0xf3b0f3905380f36012a1e240a221016040f020e2d15013202]⟩,⟨2,0x291a52a95a368a9c4599b9b0,0x110101020011,[.raw 2 0x35ddff5 12 0x130022404013a0139013806]⟩,⟨2,0x166d316cfc0ab34ee2dc6c0c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x6facf3118937f6ffb4b542c,0x1000110121100,[.raw 2 0x1fd775f 12 0x13a01390138022408013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18441.length) := [(0x5dddba2e684ecb2c12cbff68,0,13),(0x158fac1e63e8eefdfe2357060,0,15),(0xf33ec6b0569fb5e036104804,0,26),(0x95c91b32f04b2c0aa9ca1494,0,33),(0xb01a1fec0392996336f97b4,0,40),(0xef53f2739f3d1aed280bfde,14,57),(0x62e374a2f70ad64149311a4e,14,60),(0xd2a0b6fa0c5eb03cfef6fc04,15,36),(0x507b886d2192cdb2b410e3b6,15,60),(0xfed9114ffc4bb1bc2a26e3cc,16,34),(0x5c71f2de0e91dc70b595b68,16,60),(0x146fd21e0fbe7ea568f630d70,18,35),(0x36bc058b8cd0055957fb982,18,40),(0x6b121ff596b5d1abdc72fd06,18,50),(0x805752574c9a18ab4098871e,18,54),(0xd6e7385bbb56a3240024339a,18,57),(0x4b6f9c881e99d3f5b6dd67fc,18,58),(0x2ad6d60cc0be986505216112,20,55),(0x2a5cc74f3abe8c762ba79288,22,22),(0x23a736007c656b88218c6e544,22,36),(0x1b41b6c3df5e9a32ad02e7e0,22,47),(0x89923af895d25c6fc819dd8,22,56),(0x3697b8b4e469a24bc77b372c,23,34),(0x210eaf0aefc7186bc3e6b008,23,59),(0x3ac4d1010acd53af78d2f5c60,24,34),(0x16f0bdef70f999f5465586c0,25,46),(0xe47cdc8d4c52ae931eb27cce,25,61),(0x625131705e64a60ca5ccb65c,26,34),(0x2afc3b0fc507724bfd191e1a,26,59),(0x7e5f28fcfb4eb92b07b071e,27,55),(0x1f533a601feb7c069357e940,27,57),(0x6e3d74ffc0661fef045528a0,28,36),(0x1d3301720b99f38f84be6aebc,29,36),(0x1b0960537c096454b5ec115c2,29,55),(0x5ed406cd95b06608baf3140e,29,59),(0x3062f7a3cfd4b7a698e0ea9c,31,33),(0x41827f1f20b5aa40267f4fce,31,60),(0x8a6aaa6ebc1af312ff5142ea,32,56),(0x18b647ba8db202732ab62b1a8,33,36),(0x3c6a512d517b45f59c5014e,34,39),(0x178ee103f05deaad43a26ac,34,47),(0x13018655860a532e7b3f2e902,35,46),(0x4f10560b1d6bf045985d9f40,36,38),(0x4144d77a1d6f9dcf00b2542,40,59),(0xb4cca4f95748c37c73bb93,41,59),(0x1725242945bcd2e9fd88bf3,42,52),(0x26720a6aab15ca145ba0d9d,42,59),(0x14e52a89f8d4de7dee2375bf4,43,43),(0x1b17079091831863981595652,43,54),(0x26cbfc8af4d5dd210080ffe6,46,46),(0x96060f5deddecec54c6a8180,46,47),(0x890457887266fee634614747,46,55),(0x8d0440267c1375f171fdbe6f,49,61),(0x246c98e07a9f97779e5cdec73,50,61),(0x2a08a1ab7a56c5a6e7a0c5a13,52,52),(0xa261d14e51a148626f88f63b,52,53),(0x309e159b9948bb2b39239736b,52,55),(0x8338b07fff456ec489deb0f5,55,61),(0x5b25d4398bd6c903d0717a7b,56,56),(0x548f1f947236c33008de4d79,56,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x8b412fe195b621b9c5bd40,![7,-9,-15,2,40,-24,-32,39,-2,-4,17,19,1]),(0xa1c09ea220e73c92c4d338,![24,14,-2,-37,5,-24,10,-34,35,-30,40,6,-11]),(0x2ad58e760b67a3cd1af0b9c0,![2,3,-3,-1,3,-3,3,-3,-4,4,-3,4,2])]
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
theorem conclusion : AffineWireTree.Solves t18441 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18441

namespace W113Vega13.C00.N18443
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18443
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18443.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0x73ba466acbc6a65ab78396,0x1001010101120,[.raw 2 0x1f7775f 29 0x12f023c3d1e3b1e373c36012901b4243c222221241d0c0f3c0c01eb17]⟩,⟨2,0x66d85284b7db0602aa6e04,0x11021000011,[.raw 2 0x3d7dff5 14 0x13402013a013901380224020b0a]⟩,⟨2,0x1d8178beb407d0fb849320,0x11012000011,[.raw 2 0x3d77ff5 10 0x13402013a0138012c06]⟩,⟨2,0x1b03b9891356e7c509053a,0x100102111100,[.raw 2 0x37df55f 8 0x132020204012b02]⟩,⟨2,0x1126326ea4a854951e80bd4,0x110101010021,[.raw 2 0x35dddfd 29 0x3c3d1e3b1e373c36012901b4243c222221241d0c0f3c0c01eb17012f02]⟩,⟨2,0xc45d1489f39a8af91390c0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020132020204]⟩,⟨2,0x1219bfc0ab5ad6a103437e0,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13502013a0138012d06]⟩,⟨2,0x1003fa1fe213829355c806,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x135020c04012d020304]⟩,⟨2,0x5aec569a2e2274b3c64618,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x30ef658d270c8b847d7da0,0x110101210001,[.raw 2 0x35dddfd 40 0x1af3d02933804f13702de36032a072803c222018c205a1d320f280e02de0c0bdc00079d1b012f02]⟩,⟨2,0x2726dd45f5dae636b08816,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013702]⟩,⟨2,0x152e74c19b8b7d396f0c8e,0x1010200111,[.raw 2 0x3f77fd5 10 0x12e020132020c020a06]⟩,⟨2,0xa11f82ff39a86374cc40f2,0x1001010200111,[.raw 2 0x1f77fd5 10 0x12e020c040132020a04]⟩,⟨2,0x19e64a2d964cf3862af73e,0x1101001020011,[.raw 2 0x177dff5 25 0x13b02053d05390a380536053405320a2204210418020f0f15]⟩,⟨2,0xf153eca1ed71ecc17092e,0x101102011001,[.raw 2 0x375fd7d 16 0x13e02013801370136012f012d020c0c]⟩,⟨2,0xd9ce22bea7d7e94d7b94a,0x111021000011,[.raw 2 0x357dff5 14 0x13d020904013a01390138022408]⟩,⟨2,0x2730d682950d652e58d3fa,0x1010121100,[.raw 2 0x3f7775f 32 0x1390203043c3d1e3b1e373c36012901b4243c222221241d0c0f04920c01eb17]⟩,⟨2,0xb054c584b77cb6cb2dfd5c,0x1120111100,[.raw 2 0x3f5f55f 33 0xa3c32390f341932052e1e220621121f061d081c021a2a180814731b013d020c04]⟩,⟨2,0x1118204737a8dfc494019c6,0x1001010121100,[.raw 2 0x1f7775f 33 0x13a01390138063c3d1e3b1e373c36012901b4243c222221241d0c0f3c0c01eb17]⟩,⟨2,0xaf57d9ac956e3c656ef32c,0x101021010011,[.raw 2 0x377ddf5 30 0x1a53d018c3c01913b0187390537052e0529341f041d401802a215013802]⟩,⟨2,0xa6ece90594f3433718b406,0x121001010011,[.raw 2 0x377ddf5 6 0x13002013802]⟩,⟨2,0xd6a6a9efadf16fbd44ad2,0x110101020011,[.raw 2 0x35ddff5 33 0x3c3d1e3b1e373c36012901b4243c222221241d0c0f3c0c01eb17013a0139013806]⟩,⟨2,0x3e7a6e55d62e753747d8ca,0x100120111100,[.raw 2 0x37df55f 12 0x1390224020b020308012b02]⟩,⟨2,0x8f6b7633bc8b9e6eb4150,0x1010210101100,[.raw 2 0x1df775f 23 0x13802053e0a3b0537052f052e0a24021f061d02181413]⟩,⟨2,0x37b0ea4b64acb373115aa2,0x1010110102100,[.raw 2 0x1dd77df 6 0x13802013c02]⟩,⟨2,0x5ab825681884920bbe18a,0x100101210001,[.raw 2 0x37dddfd 10 0x137020004012f020a04]⟩,⟨2,0x46b0b92d5cfff3ee598c6,0x120111100,[.raw 2 0x3fdf55f 12 0x1390224020306012b020b04]⟩,⟨2,0x20f236483b4c2861cf8b5c,0x110012001111,[.raw 2 0x35f7f55 10 0x12d0203040135020c04]⟩,⟨2,0x53faa746e2b426c1c0dc6a,0x1100101211000,[.raw 2 0x17ddd7f 32 0x132020c04193d1e391e3819364b2e052d012a0a220a20161d2016080f018719]⟩,⟨2,0x8b1b860b3f09bf6fd5edd0,0x110121000011,[.raw 2 0x35ddff5 32 0x4b3e01e13d4b34032a022902ac24141f1e1d1e181e1002de15013a0139013806]⟩,⟨2,0x57dda52d3146462dda1ac4,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩,⟨2,0x102c6fbacd522f0262f738,0x1110101211000,[.raw 2 0x15ddd7f 10 0x132020c020a06012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18443.length) := [(0x1531a9a894cc0fab697ff1c,0,15),(0x371bf02697d2b928dddd08e,13,59),(0x48e77c9e47c9dec97b7d282,13,62),(0x127a14e481e4f7308a0f96c,14,59),(0xf0241704d38fe7475a0664,14,61),(0x1e4b19cf328cfee590d0224,15,36),(0x190e66073ed05d7732cba70,15,56),(0xc9178e1a898beb7df26ffe,15,61),(0x2e69ef02d03d2e186094ab4,15,62),(0x329296f42f5f8b5600ede2,16,46),(0x58ea34af52c0c02e0ee60aa,17,55),(0x41d74fb94b9967a61d6a50,18,24),(0xdfb9166853d812c203cb0,18,26),(0x99b154427ca3fe54ac46da,18,58),(0x3f316bdcf7cd69189d85a0,20,55),(0xd879c9c0983cdc26ab95dc,22,25),(0x19f81c02c311b9606da01f4,22,47),(0x15b877da110e8cd937f4baa,22,55),(0x21fcad2f092d478344b3cb4,23,34),(0x485429b4ac5c73cce006c,24,40),(0x5d872aabd64d553b039d68,24,57),(0x18fa1ccb71dbde807e1ed36,25,57),(0x93f7a7a864d27133ee8f56,25,59),(0x3a2f11e06b28fc511656128,25,62),(0x10efa5736ef18daa4b38de0,26,34),(0x20f39776abf468986f7abc4,26,57),(0x298df8401ad6822785140fe,26,59),(0x2e6919c2b69a89a5b5a240,27,55),(0x2889671275d3e0389aed01c,27,61),(0xc4490bd1bec069ef8ec1c8,28,36),(0x21b8ec4c8a20c1a658ba80,28,55),(0x1c7e63d46c4aed152b5c01e,29,54),(0x81b40c3637b13d79a3d7878,29,55),(0x5e13f2d5eba7d52ea3b64,32,32),(0x123357f62889e0dc13aacb0,32,62),(0xe8e2f95b3233e551f57bb4,33,33),(0xe4781a163e757f07fbf5b4,33,55),(0x28d8d40704f2d08fa0c1cda,33,62),(0x622ce73ef2c949af9c8758,34,40),(0x7a86a025b830a784ca4ca8,34,41),(0x3a1002013885bfdbb230ba,36,40),(0x9a414c76d995a64cfa8b52,36,42),(0x271b5704f45261012863e4,38,55),(0x40ad8776779efe4da8e2df,38,56),(0x6960d4d75ce05f831d183c,38,61),(0x12ba9100404d2cd5fdebc,39,47),(0xaf7c610f0fca5cedde7c0,39,52),(0x1c141ec540c633e24f81c6,39,59),(0x33a4ff8980bbcc4637670,39,61),(0x555e4760bdaf79a47b1f5e,40,54),(0x1ba7b6c3d7ee6d00575695,40,57),(0xf18238fed2cf4ac36284b,40,60),(0x1a21cae1d04597853cd0d9,40,62),(0x3ae8e8af08ddfc60b53e85,42,47),(0x5e915f80d041ecd87316c3,42,54),(0xcd319d2d7f3cc83b4231,42,55),(0x684c213e81759e609e8496f,43,43),(0xcc0b4832830759891ed7d6,46,47),(0x43585de708fa6348bca3781,53,53),(0x2599108c420aeac1eeccdd3,57,57)]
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
theorem conclusion : AffineWireTree.Solves t18443 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18443

namespace W113Vega13.C00.N18445
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18445
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18445.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x5e26ea338877dbc,0x1112010001111,[.raw 2 0x15f7f55 6 0x13f02013502]⟩,⟨2,0x3c7516a7b78377608,0x1001010101120,[.raw 2 0x1f7775f 35 0x12f024b3e01963d01963b4b370196360229032804d8240196226e21781d1e0f05d519]⟩,⟨2,0xa69fec49adb1e0c6,0x1011010200111,[.raw 2 0x1d77fd5 29 0x463e233b23392d36052a0e1d041a0e183c16120f018c0001e617013202]⟩,⟨2,0x299d2b78ea4c2cb2,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013702]⟩,⟨2,0x241a06385220dc9bc,0x1211010001111,[.raw 2 0x1d77f55 6 0x13f02013702]⟩,⟨2,0x20a6b647dff1903a0,0x11012000011,[.raw 2 0x3d77ff5 10 0x13402013a0138012c06]⟩,⟨2,0x164d01bef0eb57842,0x11021000011,[.raw 2 0x3d7dff5 14 0x13402013f013901320224020c0a]⟩,⟨2,0x2901ce8453ef7fb8e,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x258cc2c482566d526,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x135020c04012d020304]⟩,⟨2,0x44e5ce9fcfddf470,0x1101210000,[.raw 2 0x3f5ddff 12 0x13502013f013e0132020008]⟩,⟨2,0x4da2c62730daf17a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x4683713721d7ebc2,0x1001101210000,[.raw 2 0x1f5ddff 12 0x135020c04012d0222020306]⟩,⟨2,0x4bbd6458cea4fd2a,0x1100102111100,[.raw 2 0x17df55f 10 0x13a0138012c06013402]⟩,⟨2,0x23119c1c21f291c1e,0x110101010021,[.raw 2 0x35dddfd 35 0x4b3e01963d01963b4b370196360229032804d8240196226e21781d1e0f05d519012f02]⟩,⟨2,0x233dbec56bd1fa8ae,0x111021000011,[.raw 2 0x357dff5 16 0x13f013d013506013a01390138022408]⟩,⟨2,0x2c3ee4ae0ccc33e58,0x1001010121100,[.raw 2 0x1f7775f 39 0x13a01390138064b3e01963d01963b4b370196360229032804d8240196226e21781d1e0f05d519]⟩,⟨2,0xa813da59b606247e,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013d02]⟩,⟨2,0x218c0959a4e03d5c2,0x101101210001,[.raw 2 0x375ddfd 30 0x32394b377d2e642c012a04283c1d0a1c0a1b5012640002f717013e020304]⟩,⟨2,0x306e1c5249dd4817a,0x110101020011,[.raw 2 0x35ddff5 39 0x4b3e01963d01963b4b370196360229032804d8240196226e21781d1e0f05d519013a0139013806]⟩,⟨2,0x11f310c4d84ffda56,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x19e7173637a26913a,0x1020110101100,[.raw 2 0x1fd775f 6 0x13802013002]⟩,⟨2,0x683e17502c19e36,0x1010110102100,[.raw 2 0x1dd77df 6 0x13802013c02]⟩,⟨2,0xa8b90cd25eb7ecde,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩,⟨2,0x10abb350990e52dfe,0x111001020011,[.raw 2 0x357dff5 12 0x13002013a01390138022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18445.length) := [(0x3d0f95856ee523030,0,13),(0x918b45c64e3e973a0,0,15),(0x76268de1c4245185c,0,24),(0x2bf7629c7371ad1ae,0,40),(0x982713c25e040f10,14,31),(0x42666898f95c25be8,14,45),(0x3670708c392ba0a70,14,59),(0x321bc5c4c791cad74,14,60),(0xb09579cc3d8f054c,14,61),(0xa2c5d4783b57332,15,56),(0x85d32acdb657bc6f6,16,56),(0x44efef3d8524443b2,17,55),(0x192648cc86dcbae804,18,35),(0x3418be4e08d72eb9c,18,47),(0x1ad05f34d7741c00,18,49),(0x30cdf4b918f70046c,18,58),(0xe75b17bddc27278,18,59),(0x39bcc36dca4918534,20,34),(0x4855b793fd29ba238,20,56),(0x2de7cce239711cdcc,22,24),(0x8940693137900545c,22,34),(0x9c043daa1aed63c14,22,36),(0x60da832e198d571aa,22,47),(0x3ab3373026f687ba0,22,55),(0x1417634a0e65760538,22,59),(0x8c74bcd28aa23d9f6,22,62),(0x18c2feab092e8fbbc,23,56),(0x25b4f53edab1e3a64,24,24),(0x2664ddbcc87aea14c,24,26),(0x7ecb74401ffcfa2b0,24,34),(0xa0ee685db73d9e74,24,40),(0x39c7a85ebcea1ee42,24,57),(0x185bd0dcaa90f82936,24,59),(0x7ee0199db1562513e,24,61),(0x3a379cc267f93fb60,26,56),(0x523d7e580be7d170,26,63),(0x2027c75ce5ce337d2,27,61),(0x7a3f1ebc833c56f64,29,34),(0x24785df14197d4f458,29,36),(0x8fed4234933828964,29,54),(0xe736a48e622e1877c,29,55),(0x10c0ebed88bf075c0e,29,59),(0x14a8f5d4a5aaa4c1ee,29,61),(0x4bdf6bfb1af7f4a48,29,62),(0x8698336e3e6dc260c,31,57),(0x1c5d9a3a3d9c103150,32,36),(0x276081a8b5765f6d8,33,33),(0x515d1efc838423ba,33,56),(0x21f39b31b303d8782,33,63),(0x15b718282579790706,36,63),(0x7016d091e0d875d0,39,53),(0x221cfebab70c04c2,40,52),(0x918a3098b1053a2d,40,54),(0x324b6fc3eee45aa8,40,60),(0x6b9b294703f83b13,42,53),(0x68f88f91ad47c4a7,42,54),(0x73c9a5fd4d7aea0d,42,59),(0x3c2690b3f9748902,43,43),(0x17e85f35bb25bb88f,43,46),(0x22a88252e7769e7a7,46,46),(0xedfc0231b4b11f6e7,46,57),(0x8214171a81a97bdc,46,59),(0x3715535c7962b54be,46,62),(0x184834d16f4e66ec56,52,52),(0x10638d1f3bf72a68b,55,63),(0x13790c634c70e0dc2f,59,59),(0x31cbe6a83634874b3b,61,63)]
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
theorem conclusion : AffineWireTree.Solves t18445 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18445

namespace W113Vega13.C00.N18446
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18446
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18446.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x31207f691231c,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013d02]⟩,⟨2,0xe153930ae5c4,0x1001010101120,[.raw 2 0x1f7775f 34 0x12f024b3f4b3e01963d01963b4b360229032803c2240196226e21781d1e0f058a19]⟩,⟨2,0x2fbc4ccda248e,0x111001020011,[.raw 2 0x357dff5 12 0x13002013a01390138022408]⟩,⟨2,0x29aab53f39216,0x111021000011,[.raw 2 0x357dff5 14 0x13d020904013a01390138022408]⟩,⟨2,0x2a88abc64eea,0x1120111100,[.raw 2 0x3f5f55f 31 0x53f0a3c233905360a321422101f041d061c021a1a1806144b19013d020c04]⟩,⟨2,0x1308ef8800556,0x1102111000,[.raw 2 0x3f5f57f 10 0x135020304012d020c04]⟩,⟨2,0x23251d7456cda,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x14c4f2b00d7aa,0x101101210001,[.raw 2 0x375ddfd 30 0x32394b377d2e642c012a04283c1d0a1c0a1b5012640002f717013e020304]⟩,⟨2,0x27e73b5091f6a,0x1001010121100,[.raw 2 0x1f7775f 38 0x13a01390138064b3f4b3e01963d01963b4b360229032803c2240196226e21781d1e0f058a19]⟩,⟨2,0x113f3da57f2fe,0x11012000111,[.raw 2 0x3d77fd5 10 0x1340202040132020c04]⟩,⟨2,0x5587c50d7ccc,0x1011012000111,[.raw 2 0x1d77fd5 17 0x53f052b022102180216040e0a0d013202]⟩,⟨2,0x8ff4130e6826,0x1011010200111,[.raw 2 0x1d77fd5 29 0x463e233b23392d36052a0e1d041a0e183c16120f018c0001e617013202]⟩,⟨2,0x4270d4d0fd1ec,0x110101010021,[.raw 2 0x35dddfd 34 0x4b3f4b3e01963d01963b4b360229032803c2240196226e21781d1e0f058a19012f02]⟩,⟨2,0x143e95fa3a98a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x1d7e749941b24,0x1020110101100,[.raw 2 0x1fd775f 6 0x13802013002]⟩,⟨2,0x13ec238d072a,0x1010110102100,[.raw 2 0x1dd77df 6 0x13802013c02]⟩,⟨2,0x82b9a62ee676,0x110101210001,[.raw 2 0x35dddfd 29 0x143f0f3e0a3d0f3701281e220e200c1d020f040e140c6e004119012f02]⟩,⟨2,0x71cc1c1316be,0x1010010200111,[.raw 2 0x1df7fd5 10 0x13e0200040132020904]⟩,⟨2,0x1c5e455b2b25e,0x1010010201110,[.raw 2 0x1df7f57 30 0x13e02030432394b377d2e642c012a04283c1d0a1c0a1b5012640002f717]⟩,⟨2,0xeaceebc48bb2,0x1010010201111,[.raw 2 0x1df7f55 12 0x13e02030200060135020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18446.length) := [(0x192ae2e5a78b98,0,15),(0xd9fce399a96c4,0,24),(0xb635c1697da70,0,26),(0x62a6eae64bc14,0,33),(0x2b596f24f84ae,0,40),(0x1783f257da9528,9,61),(0x9a9391d3a21884,9,63),(0x58b52a6d62d68,12,33),(0x4c28737d0a5c8,14,14),(0x686a905538a8c,14,46),(0x241e202e3a788,14,57),(0x667c3e227eb6,14,59),(0xa013df22bd30c,14,60),(0xc197e70514af0,14,61),(0x1a0e27305e752,14,63),(0x1a0e27305e752,15,56),(0x1a0e27305e752,15,58),(0x287d2bf475314,16,17),(0xaaefabef7324,16,22),(0x8b587f358c256,17,59),(0x8788acecb61a8,18,35),(0x2caad7509590,18,40),(0x1dda53f029838,18,55),(0x2f56786d27c2,18,57),(0x4010188006bd8,18,59),(0x120536cad883e,18,60),(0x1dacb383f8f74,18,61),(0x99553c43e1e56,18,63),(0x6003b5d2b4eec,20,34),(0x389a46ce7e8a0,20,56),(0x1920bcae0e97c,22,22),(0x7ed39c27815f4,22,43),(0x972c1c55ed672,22,47),(0x52330b14e85b8,22,58),(0x4602d2453ebb0,22,59),(0x49dcf5ad86442,22,61),(0x1ba278b000d70,24,24),(0x3fa8bad83f24,24,40),(0x687e95fde45a,24,54),(0x9704d2143e224,24,57),(0x11ab771028f75a,24,59),(0x2d946500dea4a,24,63),(0x2289b15dd6f14,28,60),(0x128dd8ff83118,29,29),(0x29c3316174da8,29,33),(0x3256e0a28cbd4,29,34),(0xd3d1c2a0f808,29,36),(0x4d47beb20348e,29,54),(0x8bbbbad3e5080,29,59),(0xcbdf9f6586ca8,29,61),(0x2d9dea679052a,29,62),(0x25d3ed9eb2c52,30,56),(0x25a6813ae0cf8,31,32),(0x1a0e27305e752,31,54),(0x64b72a644310c,31,57),(0x67e9447e8bab0,32,36),(0x32cd40d5aabc,32,56),(0x14aa2e3402305c,33,36),(0x2a0b6814ff72e,33,56),(0x9e4d298d71e6,33,58),(0x6dc2829cec0b4,36,54),(0xc31b70113524,38,56),(0xa66e891341d5,40,60),(0x5d7f99a426857,46,57),(0x858e41d867588,58,58),(0x22cc858a7360,59,59)]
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
theorem conclusion : AffineWireTree.Solves t18446 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18446

namespace W113Vega13.C00.N18448
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18448.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x2153f9878a6712cb3e5aec,0x1100102111100,[.raw 2 0x17df55f 10 0x13a0138012c06013402]⟩,⟨2,0x15db15defd68c3fcb3423a,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13d020134020b04]⟩,⟨2,0x53c91aef010654a1c81f3a,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13d02012d02]⟩,⟨2,0x2ba1835db4689589942e22,0x1100102110100,[.raw 2 0x17df5df 12 0x13c013a012c060134020304]⟩,⟨2,0x24de9eb139d87e69f19938,0x11012000011,[.raw 2 0x3d77ff5 10 0x13402013a0138012c06]⟩,⟨2,0xf66030c661e46e5ab3cc5c,0x11021000011,[.raw 2 0x3d7dff5 14 0x13402013a013901380224020b0a]⟩,⟨2,0x6afae1830568f7b1a2e8f6,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13502013a0138012d06]⟩,⟨2,0x138794ddb7b22dd97ccdc0,0x1102111000,[.raw 2 0x3f5f57f 12 0x135020304013c013a012d06]⟩,⟨2,0x82c097009aa1c896009be,0x1001102110000,[.raw 2 0x1f5f5ff 15 0x13c013b013501310209012d020304]⟩,⟨2,0x597967c8a4a408dded193e,0x1001010121100,[.raw 2 0x1f7775f 12 0x13a01390138060130022404]⟩,⟨2,0x98285e4dda9d4945dfc366,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x55991e54ea38550978840,0x1100120111100,[.raw 2 0x17df55f 14 0x13a013901380224020b0a013402]⟩,⟨2,0x3ce198d44da7f8a4a51672,0x1001010201110,[.raw 2 0x1f77f57 10 0x12f020137020a020006]⟩,⟨2,0x7ef773655d12c3eb46eaca,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x52cc6c6d61772d07cb9620,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x14fbf0c0dfba8799b91204,0x110101020011,[.raw 2 0x35ddff5 12 0x130022404013a0139013806]⟩,⟨2,0x53181d3b1a91c120d857c,0x100101211001,[.raw 2 0x37ddd7d 12 0x132020004013c0130012f06]⟩,⟨2,0x8f38e639fbb0d909daa06,0x100102111100,[.raw 2 0x37df55f 8 0x132020204012b02]⟩,⟨2,0x5e6bee20c1f7d866733472,0x2010110101100,[.raw 2 0x3dd775f 6 0x13802013b02]⟩,⟨2,0x36ec6009659180bf969f2e,0x2101001010011,[.raw 2 0x377ddf5 6 0x13b02013802]⟩,⟨2,0x414bd19128522ddd89e60,0x1020110101100,[.raw 2 0x1fd775f 6 0x13802013002]⟩,⟨2,0x12e073b79117d1c5e07804,0x100102111000,[.raw 2 0x37df57f 8 0x13202012b020204]⟩,⟨2,0x1eb9f2e645d0c6bf31b5f4,0x100101211000,[.raw 2 0x37ddd7f 19 0x132023c3c053b3730052e022a141a1816730f]⟩,⟨2,0x1549e233f963bfef2576d0,0x121001010011,[.raw 2 0x377ddf5 6 0x13002013802]⟩,⟨2,0x293202f350aa2c3dae9a,0x1110012000111,[.raw 2 0x15f7fd5 12 0x13c013a012d060135020304]⟩,⟨2,0x28a42758722167f592ecb2,0x110101211000,[.raw 2 0x35ddd7f 12 0x132020a04013c013a012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18448.length) := [(0x446c0bac6eb428c409abe38,0,15),(0xe26b75b1e9135499836728,0,26),(0x56223b47aa7953412e3200,0,33),(0x3b3df73ad89158ac135bb8,3,40),(0x14ee211e5e0a9f914ca55a,14,55),(0x12001b96167711be387269c,14,59),(0xad804fd6575d74ae98aa7c,15,36),(0x4625e61a2356d3058268ce,16,46),(0x1a385629f8ff0319c8cc600,18,35),(0x972519ea83a8414b1572a,18,40),(0x2cfff34af0812c47d2d250a,18,54),(0xe905af51c1db588844f8ae,18,55),(0x11933bfa2e0f1c11fb0f99c,18,57),(0x76fc49fb8ccd1d5950e608,18,58),(0x6ea717607b3ce8ad16c30e,18,59),(0x646f6df1d050011aca30d6,20,55),(0x3fb58a1f1a773e2e97e020c,22,36),(0x6a45cf9b1a5af82fab5920,22,46),(0xa61917c1190c6b98f9edba,22,60),(0x5f07f26df624afcded62708,24,34),(0x5be9ebf200e0cbc4f8b3fe,24,55),(0x2c232e8f8e5c4df9b64e84,24,59),(0x4f9ce9ed64fdfcb0d63e3a,25,52),(0x13e048b4115364ee33ea57a,25,61),(0x156ccef95c85f8c878823dc,26,59),(0x4766acc26c3d27acc3ebe2,27,55),(0x8c643f8835501cb6d90628,27,59),(0x18a38fbfcd9b6abdd84183c,28,36),(0x337e12f30c3d3fe23a0fa0c,29,36),(0x91be5c414cce25404d84ba,29,54),(0x309562f15a8da956be8e7cc,29,55),(0x94e03a211759de5d5fd75a,29,59),(0x7e17406358f20a790f0ea4,31,33),(0x25a6422ff97cabdc8f1466,31,45),(0x2707c7abe00c361e4b7336,32,56),(0x6f2c4723965d85a1ea7196,32,60),(0x1d2ad7c153a2f1832e4eb7c,33,36),(0x1440e0d8d7e8cfa621552ce,33,60),(0x2c65d3f0d7a68a8d2bf190,34,39),(0x24395e0eb2ec3e397bb210,34,40),(0x13d87a892472b16d351ec,34,42),(0x2b45a34d7061692b594f3be,34,46),(0x2c1a5674b37414009c16f3c,35,46),(0x306f82427d5a681d225592,36,38),(0x2a7a894e41b438875b868e,36,40),(0xbc99cf8af27c33b9aaa598,36,61),(0x1fcd2e4bc97fd6446cff5,40,52),(0xae084cc3a14e732e3e4b,40,61),(0xc410dcb63e135858cc3d8b,43,54),(0x118d9a907f79197cf9e58e7,46,47),(0x1549b91b72536d30860204,46,59),(0x5a4113e8847a292d6f1994,49,60),(0x30169aa07735df2af883519,50,61),(0x5f7af725a7872bf8d393d0f,52,52),(0x1190e5dc674c8d118cb971a,52,53),(0x7ad22e0a61497932092424,52,55),(0xa588cfa7522cdc4bda4719,52,57),(0x482197cf2fe6d802e99cbc,55,61),(0xef56e0fcfded1d822ba0de,56,56),(0x12edd6afc54097caf424539,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x584a79aa591aa3028cc2d0,![1,-1,-1,0,4,-3,-3,4,0,0,2,2,-1]),(0x77872de2f0498d28c57584,![1,-1,1,0,0,2,-1,2,-1,1,-4,0,-1]),(0x5a6b451afa9d310e17f1a4,![0,1,0,0,-2,-1,1,2,-4,3,1,-1,2]),(0x2bfa9abc04af0f0eb000b0,![1,1,0,4,1,0,0,-2,-1,0,-1,2,1]),(0x2442dd70cf21fbfd04764,![6,9,-2,40,9,3,-3,-17,-9,4,-8,17,8])]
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
theorem conclusion : AffineWireTree.Solves t18448 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18448

namespace W113Vega13.C00.N18449
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18449
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18449.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4c800174e,0x1001010101120,[.raw 2 0x1f7775f 38 0x12f0201c83d323c01c83b643701fa360329022805bc2401c822018221781d1410280f06eb1b]⟩,⟨2,0x19e3bc578,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13502013a0138012d06]⟩,⟨2,0x18dcf812e,0x1102111000,[.raw 2 0x3f5f57f 12 0x135020304013c013a012d06]⟩,⟨2,0x4f7570be2,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x4cd4ab43c,0x1011010200111,[.raw 2 0x1d77fd5 19 0x3c3c053b3730052e022a141a1816730f013202]⟩,⟨2,0x2028bd886,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013702]⟩,⟨2,0x3b1e336a2,0x1001010121100,[.raw 2 0x1f7775f 42 0x13a013901380601c83d323c01c83b643701fa360329022805bc2401c822018221781d1410280f06eb1b]⟩,⟨2,0x486c7061e,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013d02]⟩,⟨2,0x7ff166a90,0x111021000011,[.raw 2 0x357dff5 14 0x134020b04013a01390138022408]⟩,⟨2,0x225dcab3a,0x110101020011,[.raw 2 0x35ddff5 42 0x1c83d323c01c83b643701fa360329022805bc2401c822018221781d1410280f06eb1b013a0139013806]⟩,⟨2,0x76659574c,0x110101010021,[.raw 2 0x35dddfd 38 0x1c83d323c01c83b643701fa360329022805bc2401c822018221781d1410280f06eb1b012f02]⟩,⟨2,0x900927be,0x2010110101100,[.raw 2 0x3dd775f 6 0x13802013b02]⟩,⟨2,0x3bfdc8ea,0x1020110101100,[.raw 2 0x1fd775f 6 0x13802013002]⟩,⟨2,0x11e07003a,0x1110012000111,[.raw 2 0x15f7fd5 12 0x13c013a012d060135020304]⟩,⟨2,0x12c80ea30,0x110101210001,[.raw 2 0x35dddfd 43 0x1af3d06d23c01af3b06d23701af3601fa300329112803f42302de22028e2101aa1c0ac6000bf51b012f02]⟩,⟨2,0x94c24c06,0x111001020011,[.raw 2 0x357dff5 12 0x13002013a01390138022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18449.length) := [(0x3fff1895cc,0,15),(0x1d4cac4d60,0,24),(0x3906c80c,0,40),(0x42bd000f00,0,54),(0x3add6d1d30,0,61),(0x24cf23ef8,3,15),(0x32bb8b8d3a,9,47),(0x10bbaae08e6,9,55),(0x12760b2cbda,9,61),(0xb2c460244,11,33),(0xa5901dd54,14,36),(0xf9cfd376,14,45),(0x1cefb4f0f8,14,59),(0x1855b7fa94,14,61),(0x2f8e98d6a0,15,36),(0xd61279ca0,17,47),(0x2dbd14952,17,59),(0x39e7a6ce8,17,60),(0xc22a13fb4,18,34),(0x890195a0,18,40),(0xae741eb7c,18,47),(0x1a26b4579,18,49),(0x6ac69c41f,18,53),(0x106907de28,18,54),(0x60581e7ea,18,55),(0xbecc55f33,18,59),(0x313b2c08d,20,60),(0xac3b8228c,22,22),(0x2f56acbd4,22,24),(0xe4bc8d2d8,22,34),(0x5d2cb2910,22,43),(0x63b433334,22,47),(0x13f9a58842,22,52),(0x1fea4e2352,22,59),(0x11aedb8502,22,60),(0xf5de87ee,22,61),(0xc7ee4db60,24,24),(0x22a4a029d8,24,34),(0xfe6b39c,24,40),(0xbd3a01264,24,43),(0x18253c4a6e,24,54),(0x17ab07e4ec,24,59),(0xf5c0a663,24,60),(0x3b91c2cf1,27,60),(0x1e6566a82,28,60),(0xeb9d4ed34,29,34),(0x23cfa79070,29,36),(0x1f9999bfa2,29,54),(0x2fc071ada,29,57),(0x139524d800,29,59),(0x12b041fdc5,29,60),(0x461d358c8,31,33),(0x12a68c47e6,31,54),(0x40e315922,32,56),(0x4909bae94,33,36),(0x16b41de01e,33,56),(0x1579e6b142,33,59),(0x75615f10c,33,60),(0x3b91b0c468,34,58),(0x19a3c0b112,36,54),(0xe84a0df6,36,57),(0x113241a84,39,60),(0x39fb13549,46,60),(0x1dc8d86234,54,59),(0x4d8aa583e,57,58),(0x75b17d222,57,59),(0x1d5d6b9d77,57,60),(0xa711bac4e,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5b2b86fe8,![0,2,0,-4,-1,-1,0,0,-1,0,2,0,-4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t18449 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18449

namespace W113Vega13.C00.N18453
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18453
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18453.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x9130cb6391e73e9ee,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0xb0182ec2394c405be,0x1001010100120,[.raw 2 0x1f777df 12 0x13d02013e01360132022408]⟩,⟨2,0x59b6f8a55bc1a6284,0x1001010200110,[.raw 2 0x1f77fd7 10 0x13d020132020a020006]⟩,⟨2,0xbfa915950efcabea0,0x1102111000,[.raw 2 0x3f5f57f 12 0x13b013a013506012d020c04]⟩,⟨2,0x3d314e4ddda4091ba,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020132020204]⟩,⟨2,0x3dab05cae35842492,0x1001101210000,[.raw 2 0x1f5ddff 14 0x135020c04013b013a012d022208]⟩,⟨2,0x8ce012d96f2e520b2,0x1001010121000,[.raw 2 0x1f7777f 31 0x13c02373937361e2c012a01aa243c2242210c1d0a130a0f220e3c0c01c319]⟩,⟨2,0x6ffdc475fd65a50ea,0x1211010001111,[.raw 2 0x1d77f55 6 0x13e02013702]⟩,⟨2,0x3d98c75a84767582e,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x17ce1f90cb6bd5130,0x111021000011,[.raw 2 0x357dff5 14 0x13e0137013406013c0224020206]⟩,⟨2,0xddb5b50e5a800cb28,0x1001120111000,[.raw 2 0x1f5f57f 19 0xa3c05340a24021d0418021202100f0f012d02]⟩,⟨2,0x3e993aa175bb1f30,0x11010200111,[.raw 2 0x3d77fd5 40 0x2933b02933902933603db2e02932d0b2a042902de22282001961d02ac16280f0a94190132020c04]⟩,⟨2,0x2142e137f08ac3826,0x10120101100,[.raw 2 0x3ddf75f 23 0x13b020a3c0f3a05390537052e1e24021b040e040d1413]⟩,⟨2,0x5a866f46ac938b4fa,0x1020110101100,[.raw 2 0x1fd775f 6 0x13802013002]⟩,⟨2,0x11e4fd085caab55a,0x1010110201100,[.raw 2 0x1dd7f5f 23 0x138020a3a05370f321430192e142302200613020d2d13]⟩,⟨2,0x14d72acb06caa934e,0x100102111100,[.raw 2 0x37df55f 8 0x132020204012b02]⟩,⟨2,0xb62295caa30c1147e,0x110101020011,[.raw 2 0x35ddff5 10 0x130022404013c020204]⟩,⟨2,0x91922708e17ef174c,0x11012000111,[.raw 2 0x3d77fd5 10 0x1340202040132020c04]⟩,⟨2,0x15655b4d7e9bf45ac,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x11e22dae573327728,0x100101211001,[.raw 2 0x37ddd7d 10 0x132020004013d020a04]⟩,⟨2,0x62421236e14a0266e,0x110101211001,[.raw 2 0x35ddd7d 10 0x132020a020006013d02]⟩,⟨2,0x306ad61ef63291876,0x1100102110000,[.raw 2 0x17df5ff 14 0x137020c04013b013a0134020208]⟩,⟨2,0x10413f1a0c7376dea,0x110010201111,[.raw 2 0x35f7f55 14 0x13b013a012d0222080135020c04]⟩,⟨2,0x2ef4765628d6aab5c,0x101001210011,[.raw 2 0x377ddf5 23 0xa3a05370f321430192e142302200613020d2d13013802]⟩,⟨2,0xcef881a0358b14d6,0x120111100,[.raw 2 0x3fdf55f 16 0x13b013a0139022408013e0137012b06]⟩,⟨2,0xdcc401268fd4e0de,0x110101020111,[.raw 2 0x35ddfd5 31 0x373937361e2c012a01aa243c2242210c1d0a130a0f220e3c0c01c319013c02]⟩,⟨2,0x60de8dcc0b900f08c,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2d012a012946240a210a1f0e1b0a187811013c02]⟩,⟨2,0x5a90bd1db29623ae4,0x111001020011,[.raw 2 0x357dff5 10 0x13002013c0224020206]⟩,⟨2,0x23fa03ec9aee027b6,0x100120111100,[.raw 2 0x37df55f 12 0x13e01390132022408012b02]⟩,⟨2,0x27643b2e323e15230,0x1100120111100,[.raw 2 0x17df55f 12 0x13e013c012c022408013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18453.length) := [(0x4f596ee93a780b8d54,0,15),(0xab683799afcc5ad96,0,40),(0x3efd38a7aa4e8fcb44,12,24),(0x6889ed3bd2c6bced0,12,26),(0x23e3926338fea0d9e2,13,62),(0xb61f9e8c8de1af3bc,14,14),(0x1011be6aa6d8cd014,14,31),(0xaac26ed3f54ff2fe0,14,52),(0xd5c982e9d126d90d6,14,58),(0x14254a275d966d12be,16,59),(0xe465cf78217999304,16,62),(0x3fa1dabfea1ef3294,17,33),(0x78c6e4cc845006037c,17,36),(0x48f1ee0837821d2d8e,17,55),(0x2b6a6cc20eeda11a6,17,58),(0x15433b665ce590c608,18,34),(0x565978ab6de324816c,18,35),(0x3138815fcb15fcd49e,18,60),(0x1506cbcc40c2661546,19,54),(0x57245d67a5b9d25ec,20,34),(0x29bbdfac55cbbddeee,22,55),(0xfd71eaa16e3008922,22,60),(0x26c8987dd0b758bea6,22,61),(0xbd8b9c778d4011cc6,23,54),(0x84c3d885a0e301e84,24,34),(0x26fab94d10a7eb575a,24,55),(0x20387d85e38ba8ae6,24,57),(0x53d2b587bb3710b5e8,24,60),(0x1083b65d69b7362fd6,26,62),(0x4dab46ac8d0f04a32,27,55),(0xb920adc5f26546780,28,36),(0x7f98301800b065d38,29,29),(0x2fb175986cad821dac,29,36),(0x4afadc5b5eb3610b72,29,55),(0x1b0d1ed9c8c16f6378,31,34),(0x54acfaa3129eabbbc,31,57),(0x4c9fd1045cda01a2e,31,59),(0x1cea3762e8676c4198,32,36),(0xc0b9baab706328776,32,59),(0x51056fd943e10510c,33,33),(0xe307974bcd4783bf2,33,56),(0x17165fc8fc833b3cd0,33,62),(0x9fb5503cd60388b,39,54),(0x2f56a8f42c30a0a94,40,52),(0xabbecdd42350fc12,40,59),(0x6c013098fd249554,41,54),(0xb10d70856e3fe46d,42,54),(0x5fee70171ab826b,42,59),(0x1fe8385d1cf6c97bf,42,61),(0x5c288439188714357,45,62),(0x2cf5dc98e14ac0d055,46,57),(0x1fef7646ed3159e9d1,46,60),(0x285fd0b4d286d2f75b,46,61),(0x36747e425854986350,52,52),(0x135697f6350819418e,53,61),(0x2b78b5144010129464,55,59),(0x37615a9f7efb2a0f41,55,62),(0x215f1124cc0f51b42c,56,56),(0x7041ef0339026a58d,58,62),(0x24ddd96ff60d2fc552,59,59),(0x1ae9d8bc32796b8772,61,61)]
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
theorem conclusion : AffineWireTree.Solves t18453 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18453

namespace W113Vega13.C00.N18454
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18454
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18454.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x542a62dc7a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x15931f0d5ec,0x1001120111000,[.raw 2 0x1f5f57f 19 0xa3c05340a24021d0418021202100f0f012d02]⟩,⟨2,0xfada23e858,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0xa5a82a443c,0x1102111000,[.raw 2 0x3f5f57f 12 0x13b013a013506012d020c04]⟩,⟨2,0x3dd4ecca46,0x1001010100120,[.raw 2 0x1f777df 12 0x13d02013b013a0130022408]⟩,⟨2,0x8fc75fde46,0x111021000011,[.raw 2 0x357dff5 12 0x134020b04013c0224020206]⟩,⟨2,0x7354edb5e0,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13c023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0xe81569380a,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x5643836af4,0x102111000,[.raw 2 0x3fdf57f 26 0x13e013b013a06022a0128012701261421141a3c0e0a0d01af11]⟩,⟨2,0x3f166733e0,0x110101211001,[.raw 2 0x35ddd7d 10 0x132020a020006013d02]⟩,⟨2,0x7caee8066,0x120111100,[.raw 2 0x3fdf55f 14 0x13b013a0139022408012b020b04]⟩,⟨2,0x10bc518de,0x1001010121100,[.raw 2 0x1f7775f 10 0x13c0202040130022404]⟩,⟨2,0x8b59207dc0,0x111001020011,[.raw 2 0x357dff5 10 0x13002013c0224020206]⟩,⟨2,0x42964d3fc8,0x110101020011,[.raw 2 0x35ddff5 10 0x130022404013c020204]⟩,⟨2,0x98540ee5ac,0x1011010200111,[.raw 2 0x1d77fd5 26 0x23393736032a46244622081a2416080f0e0e460c019115013202]⟩,⟨2,0x737c205cc,0x102110000,[.raw 2 0x3fdf5ff 25 0x13e0201af3a0428042707262821461f281a46166e0e03c213]⟩,⟨2,0xbeaf0315d2,0x1020110101100,[.raw 2 0x1fd775f 6 0x13802013002]⟩,⟨2,0x2bf6608ce6,0x11012000111,[.raw 2 0x3d77fd5 10 0x1340202040132020c04]⟩,⟨2,0x6d0dd0139e,0x1011012000111,[.raw 2 0x1d77fd5 17 0x53e052b022102180216040e0a0d013202]⟩,⟨2,0x8ee7f252a0,0x100101210001,[.raw 2 0x37dddfd 23 0x137020004053c0536052f0220021602140210020e0f11]⟩,⟨2,0x7bc2bb3ca,0x1011012001111,[.raw 2 0x1d77f55 21 0x53e0a3b0a3a052b022102180216040e0a11013702]⟩,⟨2,0x4b9b32162a,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2d012a012946240a210a1f0e1b0a187811013c02]⟩,⟨2,0xdadcad76c,0x110121100,[.raw 2 0x3fd775f 14 0x13b013a01390224080130020c04]⟩,⟨2,0x95b2e06eda,0x1000110121100,[.raw 2 0x1fd775f 10 0x13c0224020206013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18454.length) := [(0x5717b44e980,0,15),(0x27c0a18c710,0,24),(0x4d7d5620348,0,33),(0xcdfe598680,0,40),(0x14ce11b7613e,9,55),(0x24052feb1ccc,9,62),(0x2628aca9dbc,12,15),(0x88b121e51f4,12,24),(0x6afa27db77c,12,33),(0xec9c6e1a8,13,29),(0x2238dffecd4,14,14),(0x18bfb7eecfc,14,46),(0xd803a8a3f0,14,52),(0x1e4af18a714,14,60),(0x15d6c4698,15,24),(0x13b70040360,15,58),(0x9736642c54,16,17),(0x2718b6c25ce,16,59),(0x77889c4e498,17,36),(0x14297907b6e,17,58),(0x1c6a6483802,17,61),(0x5ad94693c2c,18,35),(0x107271767ac,18,45),(0x5a0bb242a,18,50),(0xfb0892f80c,18,55),(0x2bcb2c14b04,18,60),(0x1948fbce47a,18,62),(0x2485bcb208c,20,34),(0xe14d631be0,22,22),(0x18cc5a56d58,22,34),(0x207ffa77b38,22,36),(0x205187abc9a,22,52),(0xdd3cba1c8c,22,58),(0x3f84889353e,22,60),(0x38d3f11b65e,22,61),(0xf64e896540,24,33),(0x5047ab7266c,24,34),(0x235ac2e58ae,24,57),(0xbd73f47870,24,58),(0x5247718c824,24,60),(0x2a02eacb95a,24,62),(0x866bc19246,26,58),(0x17af7cc5c90,27,34),(0x1d649ede8b2,28,58),(0x1b15d135680,29,29),(0x1a87c275a8,29,52),(0xb68c456936,29,60),(0x1837f65b45a,31,59),(0x31cb3cb4850,32,36),(0x22dd52c0e2,32,56),(0x261c4c5c8bc,32,59),(0x108aa77e666,33,56),(0x840eb7bc94,33,58),(0x96850fab8c6,36,54),(0xb767240314,36,57),(0x2c6c36fcaa2,50,59),(0x8d6119a6bf,56,56),(0xdf2457ab53,56,62),(0x8a6e6b474,57,58),(0x27e50c6cd40,58,58),(0x1994651ce4,59,59),(0x228202caac0,59,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t18454 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18454

namespace W113Vega13.C00.N18455
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18455
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18455.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x153d5321efcc3c,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x26e1cae94a636c,0x1001120111000,[.raw 2 0x1f5f57f 19 0xa3c05340a24021d0418021202100f0f012d02]⟩,⟨2,0x24f8b8a3c60896,0x110101012001,[.raw 2 0x35dddfd 6 0x13d02012f02]⟩,⟨2,0x13be61749398e2,0x110101021001,[.raw 2 0x35ddf7d 10 0x13d020139020c020106]⟩,⟨2,0x2dfa7592d4a1be,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x12295cf0626502,0x1001010120110,[.raw 2 0x1f777d7 10 0x139020c020106013d02]⟩,⟨2,0x38c40d6f58994e,0x1102111000,[.raw 2 0x3f5f57f 12 0x13b013a013506012d020c04]⟩,⟨2,0x2db35478917cb6,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13c023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x151792e5d3f0e4,0x111021000011,[.raw 2 0x357dff5 12 0x134020b04013c0224020206]⟩,⟨2,0x2f40041726ccc,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13c02240202060134020b04]⟩,⟨2,0x22787a4eee3a3c,0x11012000111,[.raw 2 0x3d77fd5 12 0x134020204013a0138013706]⟩,⟨2,0x1e4584f97fbdfe,0x110101020011,[.raw 2 0x35ddff5 10 0x130022404013c020204]⟩,⟨2,0x13a9f8827136de,0x1001010121100,[.raw 2 0x1f7775f 10 0x13c0202040130022404]⟩,⟨2,0x36adeebd6d25e,0x111001020011,[.raw 2 0x357dff5 10 0x13002013c0224020206]⟩,⟨2,0x15ae17d818e7f8,0x1100102111000,[.raw 2 0x17df57f 12 0x13a01380137060134020204]⟩,⟨2,0x6b33680fabed8,0x10120101100,[.raw 2 0x3ddf75f 23 0x13b020a3c0f3a05390537052e1e24021b040e040d1413]⟩,⟨2,0x26cde5897d2706,0x1020110101100,[.raw 2 0x1fd775f 6 0x13802013002]⟩,⟨2,0x46a88c990afc2,0x1010120101100,[.raw 2 0x1ddf75f 14 0x13802013a013901340224020b0a]⟩,⟨2,0x4c0cb53412d34,0x11012001111,[.raw 2 0x3d77f55 14 0x13b013a01340202080137020c04]⟩,⟨2,0x5394ec0478faa,0x1011012001111,[.raw 2 0x1d77f55 12 0x13a01380134020208013702]⟩,⟨2,0xa91723ee33186,0x100102110000,[.raw 2 0x37df5ff 12 0x13702013a01380134020208]⟩,⟨2,0xc496bed8cd156,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2d012a012946240a210a1f0e1b0a187811013c02]⟩,⟨2,0x46dfa8c88e874,0x1110101211000,[.raw 2 0x15ddd7f 34 0x1963d323c193a7d377d364b31192b04280127642346205a1004d80c03901b012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18455.length) := [(0x34726295b4b862,9,55),(0xb8af090e96a544,12,18),(0x1c841fca4060534,12,24),(0x618686e446ba6,12,40),(0x2eecee695de3c,13,24),(0x79a90993fd9378,14,14),(0xfd5b98352c28c,14,43),(0x701553ffb5eb44,14,46),(0x500bb45f2b9a16,14,52),(0x413b4e53a7882a,14,55),(0x179067b8f43c7c,15,18),(0x85da16ba108ac,15,24),(0x5fe16de27e5ca2,15,58),(0x2d48ee81f5278e,15,61),(0x1892d7db19a2ac,16,17),(0x18be91ecc4c4ec,16,22),(0x80e9aef0eeba74,16,47),(0xe2d5790e5dfd3c,17,36),(0x7e434a63f1d064,18,34),(0x19efa308c9c6bb4,18,35),(0xc8b2ed437ab910,18,54),(0xe79c31204d1518,18,55),(0x5fe16de27e5ca2,18,60),(0x2272523ebe45f4,20,34),(0xbd0e8be82003ba,20,55),(0xcc627eeebda20,22,22),(0x1c6d66e036f7920,22,36),(0x6d512c2bd5a0,22,43),(0x27646c24b5ff6a,22,46),(0x9ce3385a129db0,22,60),(0x108f5aa7036834,24,26),(0x26233cac71b8a8,24,54),(0xc32676bf84ecdc,24,55),(0x8dc79a85e7bd94,24,57),(0x3c539d1e4dd190,24,58),(0x588c68a207b10c,24,60),(0x2164945e4d43e2,26,58),(0x971a2167850ae,27,54),(0x519ee3b3d31c74,27,55),(0x1e74f3eab7b7dc,29,29),(0xc44b980c593328,29,36),(0x411861aa14fee,29,39),(0x4729b16c15c0fa,29,43),(0x18b7bc76689ba8,29,52),(0x1139291f5f22fa,29,53),(0xa77bbade0b7d2e,29,55),(0xb033cdb32f14ac,31,34),(0x2f8d0fa816c848,31,61),(0x12de6f9c8701afc,32,36),(0x1abf2066ff28fe,34,47),(0x31edaf3a559b3,38,46),(0x1cc22f8b0288c,39,46),(0x20a207dcd7eaa,39,47),(0x5e667f59ffbc4,39,59),(0xca2bf342ed8b0,40,61),(0xce2632316d789,42,59),(0xde546e447a3c09,46,48),(0x14833f1c44ebd2a,46,57),(0x13be4ac18932930,46,60),(0x13da996a4839af,55,59),(0x8412b5a0dddebf,56,56),(0x1dfc823db84bdb,58,58),(0xac40d1244488fa,59,59)]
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
theorem conclusion : AffineWireTree.Solves t18455 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18455

namespace W113Vega13.C00.N18456
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18456
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18456.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xa9a9c45df0430,0x11021000011,[.raw 2 0x3d7dff5 14 0x13402013a013901380224020b0a]⟩,⟨2,0xb02fc168973c,0x11012000011,[.raw 2 0x3d77ff5 10 0x13402013a0138012c06]⟩,⟨2,0x2387e605a7c18,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020132020204]⟩,⟨2,0x7b0a619951db6,0x1102111000,[.raw 2 0x3f5f57f 12 0x13b013a013506012d020c04]⟩,⟨2,0x45fddbdf1911a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x34b3169099548,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13502013a0138012d06]⟩,⟨2,0x86c0572c09cf6,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0xb1592a2f14b46,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x10cec1daf79c4,0x100102111100,[.raw 2 0x37df55f 8 0x132020204012b02]⟩,⟨2,0x44e86b08384a0,0x1100102111100,[.raw 2 0x17df55f 10 0x13a0138012c06013402]⟩,⟨2,0x14d3a6ebae91e,0x20110101100,[.raw 2 0x3fd775f 8 0x13b020130020c04]⟩,⟨2,0x14a165cb138ea,0x111001020011,[.raw 2 0x357dff5 12 0x13002013a01390138022408]⟩,⟨2,0x2d9c4f7c138e2,0x111021000011,[.raw 2 0x357dff5 14 0x134020b04013a01390138022408]⟩,⟨2,0x31cf6c0090e7e,0x1020110101100,[.raw 2 0x1fd775f 6 0x13802013002]⟩,⟨2,0x1c5d60c06257a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x1f3f3040b8160,0x110101020011,[.raw 2 0x35ddff5 12 0x130022404013a0139013806]⟩,⟨2,0x4ebf7ff4f93e,0x100101210001,[.raw 2 0x37dddfd 10 0x137020004012f020a04]⟩,⟨2,0x2d037c67a07bc,0x110101210001,[.raw 2 0x35dddfd 25 0x193c05382837193601280a230a220416080f32003215012f02]⟩,⟨2,0x5f4c34eb205ca,0x1011010200111,[.raw 2 0x1d77fd5 26 0x23393736032a46244622081a2416080f0e0e460c019115013202]⟩,⟨2,0x19be4bae49d6c,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩,⟨2,0x7bd5e81befa74,0x110101000211,[.raw 2 0x35ddff5 10 0x13c02013a0139013806]⟩,⟨2,0x27abd203a9f0,0x1001010200111,[.raw 2 0x1f77fd5 10 0x12e020c040132020a04]⟩,⟨2,0x5d27001258b10,0x1000110121100,[.raw 2 0x1fd775f 12 0x13a01390138022408013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18456.length) := [(0x86e3f92b89b8d8,0,12),(0x17daced2e51904,0,15),(0xcda2d0cb29ee8,0,16),(0x57276f3261782e,0,54),(0xf1acb56021836,0,56),(0x10f1bad6a05fb84,3,34),(0x15d01b83f0f3e6,3,59),(0xcc4b838948349a,9,55),(0x5620207b00cee2,11,54),(0x1571dcb9ffa204,12,15),(0x151d982692a784,12,33),(0x60fe977ae863b0,12,36),(0x1c87a82ec46128,14,36),(0x20f07b8ff17b30,14,52),(0x102bc3f0bc96f8,15,36),(0x5e04a42d50be8,15,56),(0xa82ebe34241de,15,58),(0x220d24db30ac3a,15,60),(0x1d5541a8954cd0,18,35),(0x28000fb02a3e0,18,50),(0xac4efc95ccd48,18,54),(0x14b6d5b2c4a8d0,18,55),(0x9c8a9e8edcf1a,18,58),(0x280498485c53e8,22,34),(0xcabe243887a4c,22,47),(0x97d6d4bf5cc58,22,52),(0x4a4b9af24d198,22,55),(0x5ee8dd2496660,22,58),(0x20d4eecbd337f4,24,34),(0x229f82f2d16b40,24,35),(0x12aa24c6aee7bc,24,50),(0x398878c991c5e,24,55),(0x1c42a2a68dca0,24,58),(0x231f7deb82a4c8,28,36),(0x1357bd69a4312a,28,58),(0x163dd53ae9f724,29,36),(0x17a1938a45bdc6,29,45),(0xd81e7b251b606,29,54),(0x33b56bc0abc664,29,55),(0x2403a4f4d5c120,32,36),(0x3bf9498bf5c1c,32,58),(0x4ec057eb2036c,32,59),(0x3faf6ec2b2910,32,60),(0xd20fe17c0006,33,58),(0x7940142827c22,33,60),(0x121e22fbfc8764,34,34),(0x1e32d84ab5568,34,40),(0x6f7f1e5d06626e,34,56),(0x918add72ec39a4,34,57),(0x4d6a5dfe684746,34,58),(0x2925f7c62678e,36,48),(0xc35141c511aeb0,36,54),(0x263747effe26e6,36,56),(0x3a1771ccaaa138,36,57),(0x2e94cffed53e64,45,60),(0x8187fbbea41d02,50,59),(0x3bd2a73f72ef3a,52,54),(0x7683eeef623e4,52,57),(0x102fd2dd330307,54,58),(0x103aa793f87089,56,56),(0x497d55275c227,56,59),(0x217c08bea21c5f,58,58),(0x39e5138fe487e,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x33f39fcdeb7c8,![1,-2,-4,0,1,-3,3,1,1,2,3,-4,-2]),(0x9692550fba440,![2,-1,0,0,3,-3,-2,4,1,-2,1,3,0]),(0xbd233eb2a7374,![4,1,-2,-2,-2,-1,2,-1,0,0,4,0,-3]),(0x36278a5ea2580,![0,0,1,2,0,0,1,-3,4,-4,0,0,1])]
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
theorem conclusion : AffineWireTree.Solves t18456 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18456

namespace W113Vega13.C00.N18458
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18458
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18458.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x38c63e63e52efabc,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13b020134020b04]⟩,⟨2,0x1481647bb38120448,0x11021000011,[.raw 2 0x3d7dff5 14 0x1340201390224020c020b02030a]⟩,⟨2,0x26e9fb2403b5f742,0x11012000011,[.raw 2 0x3d77ff5 10 0x13402012c020c020306]⟩,⟨2,0xcd3415b5eac1700,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13b02012d02]⟩,⟨2,0xad07a84d273f2c2,0x12011000011,[.raw 2 0x3df5ff5 8 0x13402013b020b04]⟩,⟨2,0x4dc27c9a55e0e20,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x8a8783a5bb3e261c,0x1001010121100,[.raw 2 0x1f7775f 12 0x139020c0203060130022404]⟩,⟨2,0xf5c3ef87699a17e,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x159cf67518a5b092,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x8c3b801acb2f0680,0x1020110101100,[.raw 2 0x1fd775f 6 0x13802013002]⟩,⟨2,0xb63af3741dc01a28,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x474342a9a6ecd240,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013402]⟩,⟨2,0x10680391eb1a83233,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13502012d020c020306]⟩,⟨2,0x36c87d5b6702bb39,0x1102111000,[.raw 2 0x3f5f57f 10 0x135020304012d020c04]⟩,⟨2,0x12c216a4c5a860c5,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x135020c04012d020304]⟩,⟨2,0x117ef2a3ee83fa8b,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x69bd624a18d85a66,0x1000120111100,[.raw 2 0x1fdf55f 14 0x1390224020c0203080134020b04]⟩,⟨2,0x1336dbcfd85188ae8,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x3513b7b8ee7cb7c8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x46a215acb44f44a,0x1010110201100,[.raw 2 0x1dd7f5f 12 0x1380201320130012e020c08]⟩,⟨2,0x242227aed35bf0e4,0x110101210001,[.raw 2 0x35dddfd 12 0x13801370130020008012f02]⟩,⟨2,0x1df84703b30390ec,0x110101020011,[.raw 2 0x35ddff5 12 0x1300224040139020c020306]⟩,⟨2,0x63be9f28e547a284,0x1001010200111,[.raw 2 0x1f77fd5 12 0x12e020c0401380132013006]⟩,⟨2,0x133b6092b1746250,0x1100101210001,[.raw 2 0x17dddfd 16 0x137020c020006013a0130012f020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18458.length) := [(0x44fb4bf0fd00755d8,0,13),(0x18e63e9e3f726dc44,0,15),(0x91042a70423c3d0,0,24),(0x14c1ed7b6dc010bcc,0,26),(0x1bac3aede7319a5fc,3,32),(0x23e9ea81e3d2e62,3,40),(0x29cfbf1eac77d2be0,11,11),(0x1341ae2b9ea1c3e4c,12,17),(0x1f1fa66da5c06abb8,12,18),(0xcf5c7424aaff570c,12,24),(0x37bced8f125f7d4a,12,42),(0x6d785c9b3305364,14,45),(0x4c59b029b114ffd8,15,18),(0x5153f7c66542c1768,15,36),(0x1508072d006dab860,16,34),(0x6be238fed78dcf90,18,26),(0x21df092bf02fd44cc,18,34),(0x383e479ffdf4986c0,18,35),(0x28cf07b87c6ac66,18,40),(0x2b57596cf078f2d4e,18,50),(0x85d15cfc1c8f701a,18,51),(0x24efc20fa40d269b6,18,54),(0xd73bb85e06308db2,18,57),(0x30bafc8f7496aea6,20,55),(0x25b70e3742d1fefc,22,34),(0xfaf1a19ab378a866,22,55),(0x2bf9b8b50677aed7e,22,58),(0x427ee28f5cdeaf078,24,34),(0x2f6db770351e5a268,24,35),(0x1d4cd79cd5351ce06,24,55),(0x1af78c081cec0500,25,58),(0x12901267baf9bc4aa,26,59),(0x4476c7ff153eb7b8,28,36),(0xe1fab30c0e40e8a4,29,36),(0x7622fed1f988b48c,29,48),(0xbf8509743beda3ac,29,54),(0x686b1cfc67b0b2598,29,55),(0x6648ff51d6668a38,31,45),(0xc1bee986457cc514,32,36),(0x70e75086434d4b360,33,36),(0xde920cd7328b56a0,34,34),(0x2495b6758cd280512,34,46),(0x66121b67e5aa9d36,34,59),(0x1dd561bf2c69c8ba,35,46),(0x7964994dd5398c72a,35,47),(0x43faa9ea4b487a9c,35,58),(0x42f7f6990b0a95ce2,35,59),(0x1c24d62f46450cae,36,40),(0xb4b12044c4874716e,36,54),(0x11b6260d67ed15249e,36,59),(0x488f2ca005aa76341,43,54),(0x11f51cc7807f21e04,46,46),(0xa4afcfb4fdfe5d22,46,47),(0x35347ad4d0a728b,46,57),(0x1c9c93c0270e48eee,47,47),(0x350a4dc0f706646db,50,58),(0x4cf3dc0090de8dfbd,50,59),(0x35190d5743e78e0a7,52,52),(0xa5aa6ea94a61e551,52,54),(0x2ec9cdbde2dfda363,52,55),(0x97216729f9b8a63,52,57),(0xa074810c117e0ecef,55,58),(0x16d0ca283f98af38c,55,59),(0x2c9242cde299ce540,56,56),(0x55aee45be49a6315,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xbb0788fd60fd4e8c,![1,0,-1,0,4,-2,-3,3,0,0,0,2,0]),(0x70754b22341c5a48,![1,0,4,0,0,-2,0,-2,0,-1,2,2,0])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t18458 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18458

namespace W113Vega13.C00.N18460
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18460
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18460.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1b8ed543d58,0x1001010101120,[.raw 2 0x1f7775f 23 0x12f02053b0537053614240a220421041d020d0a0c1913]⟩,⟨2,0x146d1d58398,0x1001010121100,[.raw 2 0x1f7775f 27 0x139020c020306053b0537053614240a220421041d020d0a0c1913]⟩,⟨2,0x3a5444e152,0x1000120111100,[.raw 2 0x1fdf55f 14 0x1390224020c020308013b020904]⟩,⟨2,0x1d4a91d4df8,0x111021000011,[.raw 2 0x357dff5 14 0x13b02090401390224020c020308]⟩,⟨2,0x183c999d8b4,0x110101010021,[.raw 2 0x35dddfd 23 0x53b0537053614240a220421041d020d0a0c1913012f02]⟩,⟨2,0x2ec23bcc0e,0x1020110101100,[.raw 2 0x1fd775f 6 0x13802013002]⟩,⟨2,0x9246e4cd90,0x11012000111,[.raw 2 0x3d77fd5 10 0x1340202040132020c04]⟩,⟨2,0x9349eb7c4e,0x1011010200111,[.raw 2 0x1d77fd5 23 0xa3a05360522021a05160313010f040e050c1413013202]⟩,⟨2,0x11b67659589,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13502012d020c020306]⟩,⟨2,0x7092e03903,0x1102111000,[.raw 2 0x3f5f57f 10 0x135020304012d020c04]⟩,⟨2,0x6bad0d8a55,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x135020c04012d020304]⟩,⟨2,0xd63161f9e1,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0xb7f2dc5bac,0x110101020011,[.raw 2 0x35ddff5 27 0x53b0537053614240a220421041d020d0a0c19130139020c020306]⟩,⟨2,0x34ba1be934,0x110101021011,[.raw 2 0x35ddf75 29 0xf3b0a3605330a321e24142208210a1d020f1e0c460332170139020c04]⟩,⟨2,0x54b7649082,0x110101210001,[.raw 2 0x35dddfd 34 0x53c733b733a733701a536022a78221621182042122a0f780c01f000029d1b012f02]⟩,⟨2,0x3871d2a532,0x110121001011,[.raw 2 0x35ddf75 23 0xf3b0a24021f021d02180214021214030f110139020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18460.length) := [(0x9961070e644,0,15),(0x504f8c604d8,0,24),(0x4f7d3cef818,0,26),(0x7b5e35137a4,0,54),(0x2e5368bc860,0,57),(0xa54e4babec,3,32),(0x1087d45dfe,3,40),(0x6edae00051c,3,56),(0x9bf4811ad1c,9,55),(0xe65f3f679aa,9,59),(0x19a20d00334,12,17),(0x122248bd7f0,12,18),(0xe6807c3152c,12,22),(0xd249fa46f48,12,24),(0x12f60731f85c,12,29),(0x134fa70c8c8,12,33),(0x19473647360,14,14),(0x91dbbd74f0,14,33),(0x221dba8c7fe,14,54),(0x1723ffe9c98,14,55),(0x19b5f1b77d0,14,57),(0x2d432fa0a56,14,59),(0x340cb2b7e4c,15,36),(0x39f8a30a14,18,18),(0x33abc9c9498,18,34),(0x7f7647a194,18,35),(0x2d43027fa6,18,40),(0x15048d2fa20,18,43),(0x79e6eaf8cfa,18,47),(0x303b1ae3c8,18,49),(0x3b81ba7c052,18,54),(0x5e94ac96a24,18,55),(0x16e0ac6cdba,18,57),(0x20e9a95e30e,19,60),(0x31c21fa860c,20,34),(0x23fa3a8fde2,20,58),(0x1bc886c1204,22,34),(0x40220180ae4,22,43),(0x3ed1c8b8726,22,55),(0x1b9b3f96672,22,59),(0x1147a4ffedc,24,24),(0x39b414753ee,24,54),(0x4ed9386dc4e,24,57),(0x5bbd4117156,24,59),(0x179659e8bf0,27,54),(0x45446710b58,27,59),(0x5a0b7a9e900,29,54),(0x6dd45a83378,29,55),(0x31e952c73e,29,57),(0x5bbd4117156,29,59),(0xcc36de8dc70,33,36),(0x323f64d345c,34,36),(0x961439fe7de,34,46),(0x9bfdf244660,36,57),(0x3a20042df38,36,58),(0x1b244b367f56,36,60),(0x4f79eff733d,46,54),(0x430b74c039c,46,55),(0x395470228c3,46,57),(0xab7db08c5c6,47,47),(0x4c6aac6f55f,47,53),(0x2cb6e63bfd7,47,55),(0x3ff9bc5e227,47,58),(0x151ab82c54b,47,60),(0x61ffae59023,50,58),(0x50da7f674ad,53,58),(0x820858ea6b8,55,60),(0x24cab952e4c,56,58),(0x194378a795c,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t18460 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18460

namespace W113Vega13.C00.N18462
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18462
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18462.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x627b16357288e9000162,0x1001010101120,[.raw 2 0x1f7775f 23 0x12f02053b0537053614240a220421041d020d0a0c1913]⟩,⟨2,0xe114ec9ea94230fc38,0x11012000011,[.raw 2 0x3d77ff5 23 0x13402053c0a32052d052c0221022002180411320c1913]⟩,⟨2,0x3c9e0f1ec2c32f94ce0c,0x1011012000011,[.raw 2 0x1d77ff5 21 0x12b02053c0a32052d052c02210220021804111911]⟩,⟨2,0xb20b500c196d741e5be,0x11021000011,[.raw 2 0x3d7dff5 23 0x134020a3d053c053b05370a3202210618020f140c0f13]⟩,⟨2,0x239cc4eb3c6e3ef9dd58,0x1011021000011,[.raw 2 0x1d7dff5 14 0x12b02013d01390132022402030a]⟩,⟨2,0x1152e576d089277ed508,0x1001010121100,[.raw 2 0x1f7775f 27 0x139020c020306053b0537053614240a220421041d020d0a0c1913]⟩,⟨2,0xe9e71cdf0f00caf5d60,0x111001020011,[.raw 2 0x357dff5 12 0x1300201390224020c020308]⟩,⟨2,0x6b5081c7e10df1e2fe4,0x111021000011,[.raw 2 0x357dff5 16 0x13d013401320601390224020c020308]⟩,⟨2,0x2ad5fc00e2d3453ee8ec,0x110101020011,[.raw 2 0x35ddff5 27 0x53b0537053614240a220421041d020d0a0c19130139020c020306]⟩,⟨2,0x1bdbab24d6454fa7b5c4,0x1020110101100,[.raw 2 0x1fd775f 6 0x13802013002]⟩,⟨2,0x80cc46ba722bef52652,0x121001010011,[.raw 2 0x377ddf5 6 0x13002013802]⟩,⟨2,0x23f5cf163ea073ecf14,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x898cd36f48532270884,0x110101010021,[.raw 2 0x35dddfd 23 0x53b0537053614240a220421041d020d0a0c1913012f02]⟩,⟨2,0xbfad777d0655b579550,0x1000110121100,[.raw 2 0x1fd775f 12 0x1390224020c020308013002]⟩,⟨2,0xc205a67a363f7708d6,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c040135020304]⟩,⟨2,0x20fbb9bb98303216c222,0x1112010000111,[.raw 2 0x15f7fd5 8 0x13d020135020304]⟩,⟨2,0x14cdc80f6cb3325143ee,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13502012d020c020306]⟩,⟨2,0x24843620cee42c401ad4,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x135020c04012d020304]⟩,⟨2,0xc7b988b1732da792f72,0x1001101210000,[.raw 2 0x1f5ddff 27 0x135020c040a3d0f3c053b053205300220021c02160210020f1415]⟩,⟨2,0x481af9b595a2713e78a,0x1101101210000,[.raw 2 0x175ddff 31 0x13d01370131061e3c0a3b053a05380f3602210220021c08160210040f2d17]⟩,⟨2,0x76fed78b4048b8972c6,0x100102111100,[.raw 2 0x37df55f 21 0x53c0a32052d052c02210220021804111911012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18462.length) := [(0x10f74f2dd719c0f085c6,3,40),(0x799887beff23d1d33e00,12,20),(0x353bb5de20f845b63ba0,12,23),(0xe6817b2120602211ae84,12,24),(0x109fd1cb60d8a0ca87c2,12,42),(0x121dad649f14e5a8850,13,18),(0x534fea665f1520367e0e,13,61),(0xab743ba0bf845be1df8,14,14),(0x551f546715b0381f490,14,33),(0x3436515fb07fd3d9465c,15,58),(0x5e04ef445d2f633e928a,15,61),(0x54289000061534d7f0da,16,58),(0x333a2b0b0ce636fd78,17,39),(0x93107742fd0844b200,17,55),(0x181bfa21337da35ac848,18,25),(0x5c77b0cf3bd6953389c4,18,34),(0xaaf1c9fda17788681ff4,18,35),(0x1e8ec3f3d234f9c5802,18,40),(0x9f219297d2b438677cda,18,47),(0x4deb849369f57caed36e,18,55),(0x444773d04b07c303c06,18,59),(0x46ad7ecc5c34fae871bc,20,60),(0x302a20658d76ee0c4590,22,36),(0xcf41fa186e83814234e2,22,55),(0x738aa9a19445ab6e9cd0,22,59),(0x11e4a1562ba2886866344,22,60),(0x105492317052d25dd2b2,23,54),(0x404a17c3e38e09c61e6c,24,25),(0x9b5875f8c586cc01160,24,40),(0x2dd8cf67846c3d520254,24,59),(0x924450df965a0d3320e8,24,60),(0x42ad70f1f0d10ee2a77a,25,54),(0x16f5a11254a36205bc6a,26,60),(0x64af8e7db79cdd14576a,26,61),(0x1b52cf1a1b392fe8db74,27,55),(0x16a98f5a6919fc66e638,29,29),(0x658d73ddc00403b3d60,29,36),(0xb8e51240ceaf418b48da,29,55),(0x3db1bbdd27721440f43a,29,58),(0xa404e9eca665e8e0d3a4,29,59),(0x120f633e8b4a360b3ec0,31,32),(0x5b90acbfe62d6e065fc4,31,54),(0x70abe1241efa280779da,31,59),(0x690c6b8f686ddf408a82,32,58),(0x2f48e3ac4ced1e9a5be4,33,33),(0x3fae092f2fd3ac2bfa7c,33,36),(0x653cb3f4ac4fa40a5a6,33,58),(0x6fcf24f8da64d8cd4c8,33,59),(0x3f28cf9438faf7da227a,33,61),(0x1ae3c97b628f6d3979d8,38,60),(0x71aba223e00b55c71ba,39,47),(0x2a1b8be2a655c66a16e,39,53),(0x66338872b2d209aaf34,39,54),(0x5fb79c273a8b9ca36c8,40,43),(0x35760be9fa3322e000b,40,56),(0x88d7d3c27d8bab38a95,41,54),(0x37c92d07f5899314a22,41,58),(0x1ac34a34d85d5cfc8f1,41,60),(0x107381919d4a30e2fd70,41,61),(0x7759665cbfab4a1e019,42,47),(0x68796c085a8f03cbfc,42,54),(0x90ba653a06ba2ff9b1,42,58),(0xf6d5d650acd812bdb871,43,43),(0x43a987f49c2db1b6cb0c,43,54),(0x64da13b31391e750207a,47,47),(0x46e535e979670c8093a9,51,54),(0x1a6ef5ba943672c91e0b,52,52),(0xa0c979bc80d176b3a09c,52,59),(0x12a2f108cc52243f67d55,53,53),(0x254f3bb8639527ffe357,58,58)]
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
theorem conclusion : AffineWireTree.Solves t18462 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18462

namespace W113Vega13.C00.N18463
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18463
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18463.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1bc0c4350,0x1001010101120,[.raw 2 0x1f7775f 23 0x12f02053b0537053614240a220421041d020d0a0c1913]⟩,⟨2,0x28a0ae780,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0x29f394308,0x1000110121100,[.raw 2 0x1fd775f 23 0x53d053c053b05390a2402210618020f1e0c1413013002]⟩,⟨2,0x2ab07e4a6,0x111021000011,[.raw 2 0x357dff5 25 0x13b020904053d053c053b05390a2402210618020f1e0c1413]⟩,⟨2,0x26881a6fc,0x1020110101100,[.raw 2 0x1fd775f 6 0x13802013002]⟩,⟨2,0x1539dc610,0x11012000111,[.raw 2 0x3d77fd5 23 0x53c053a0a360534021f02180211040e0f110132020c04]⟩,⟨2,0x4c26c3676,0x110101010021,[.raw 2 0x35dddfd 23 0x53b0537053614240a220421041d020d0a0c1913012f02]⟩,⟨2,0x1d600be50,0x1011010200111,[.raw 2 0x1d77fd5 23 0xa3a05360522021a05160313010f040e050c1413013202]⟩,⟨2,0x1db265db4,0x1011012000111,[.raw 2 0x1d77fd5 19 0x53c05380a3605310a240218080e0f0f013202]⟩,⟨2,0x1073a9728,0x1102110000,[.raw 2 0x3f5f5ff 21 0x13502053d053c053b0221020f060e140c14030f11]⟩,⟨2,0xbfd827be,0x1102111000,[.raw 2 0x3f5f57f 10 0x135020304012d020c04]⟩,⟨2,0x1ff6f98e,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x135020c04012d020304]⟩,⟨2,0x289729ad2,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x11d8273ec,0x1001010121100,[.raw 2 0x1f7775f 27 0x139020c020306053b0537053614240a220421041d020d0a0c1913]⟩,⟨2,0x7f85cc5e,0x111001020011,[.raw 2 0x357dff5 23 0x13002053d053c053b05390a2402210618020f1e0c1413]⟩,⟨2,0x990812c4,0x110101210001,[.raw 2 0x35dddfd 32 0x413b463a41375f36012a46220e210c202812180f020e460c780001a01b012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18463.length) := [(0x93097d220,0,13),(0x1eff550410,0,15),(0xe3e164fd0,0,24),(0x4fab7aa80,0,29),(0x1375c40288,0,54),(0x200b136bb0,3,3),(0x7388d08bc,3,32),(0x8083d9860,3,57),(0x68a1896ca,3,60),(0xdcd0dec58,3,61),(0x44ac310fa6,9,55),(0x13b609db1a,9,59),(0x17580cc41a,9,60),(0x43930b29ae,9,61),(0x1613d7d5ec,12,17),(0x6c31282d8,12,18),(0x23cabb60dc,12,22),(0x47a8a45f5c,12,24),(0x5a441b424,12,33),(0xa428274d0,12,54),(0x106c8a2ec0,12,57),(0x39dbd56b8,14,14),(0x4a4172d4a,14,54),(0xa3fc640aa,14,59),(0x37370604a,14,60),(0x19ebab40,16,58),(0xa3fc640aa,17,47),(0xac5c7f22,17,58),(0x1afe7d300,18,18),(0x1aaf3d0d50,18,34),(0x1092e8e0,18,40),(0x2d8f3ef8c,18,47),(0xa01e08976,18,54),(0x1ea58fbe2,18,55),(0x8a16d82ca,18,59),(0x7f9d52a7c,18,61),(0xb961a75d8,20,34),(0x7ac8805be,22,43),(0x6bbfdb31e,22,47),(0xcd3047b96,22,59),(0x92e03b790,22,60),(0x11127c1f4,24,24),(0x66c118b3c,24,34),(0x1e091e18,24,40),(0x7da1ff2e8,24,54),(0xc7a270f52,24,57),(0x750e25052,24,59),(0xa1f82a69e,24,60),(0x333000f68,29,29),(0x766b38fc2,29,54),(0x1c296104a,29,55),(0x60d4c1d10,29,57),(0x44af28638,31,57),(0x14537ab7d4,32,36),(0x2434f3356,32,56),(0xa6e362e0,32,58),(0x22deb2f600,33,36),(0x4603088f6,33,56),(0x24906a25c,33,58),(0x5dcda7e92,34,47),(0x1589ecfa6,34,58),(0xf2a343a44,36,54),(0x53394f43e,36,57),(0x147a0f47a2,47,58),(0x9d4f43575,54,60),(0x5876f4519,55,58),(0x356b826b8,57,60),(0x14a975baad,58,58),(0x7d3a38a1f,58,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t18463 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18463

namespace W113Vega13.C00.N18465
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18465
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18465.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x336f5,0x11012000011,[.raw 2 0x3d77ff5 10 0x13402012c020c020306]⟩,⟨2,0x2caa0,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,65004,0x12011000011,[.raw 2 0x3df5ff5 8 0x13402013a020b04]⟩,⟨2,21285,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13a020134020b04]⟩,⟨2,0x1a5bb,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13a02012d02]⟩,⟨2,43894,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,7261,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13502012d020c020306]⟩,⟨2,22156,0x1102111000,[.raw 2 0x3f5f57f 10 0x135020304012d020c04]⟩,⟨2,94127,0x1102100111100,[.raw 2 0x17df55f 8 0x13a020b04013402]⟩,⟨2,0x24f4c,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,72221,0x110101211000,[.raw 2 0x35ddd7f 12 0x1380132013006012e020c04]⟩,⟨2,21098,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c040135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18465.length) := [(10078,0,0),(20112,0,1),(19949,0,2),(19945,0,3),(20367,0,4),(19961,0,5),(20079,0,6),(20331,0,7),(20326,0,8),(20307,0,9),(20199,0,10),(20075,0,11),(20305,0,12),(0x1c20c,0,13),(0x8fe5f,0,15),(0x3d003,0,16),(0x1af48,0,24),(47399,0,36),(0x33411,0,45),(0xb416e,0,52),(0x5365e,0,54),(0xfbb36,0,55),(10080,1,1),(20198,1,2),(20188,1,3),(20193,1,4),(20354,1,5),(20092,1,6),(20014,1,7),(20102,1,8),(20251,1,9),(20154,1,10),(20018,1,11),(20335,1,12),(10360,2,2),(20580,2,3),(19633,2,4),(21059,2,5),(20340,2,6),(19274,2,7),(19664,2,8),(20124,2,9),(20090,2,10),(19910,2,11),(20493,2,12),(10485,3,3),(19655,3,4),(21159,3,5),(20225,3,6),(19412,3,7),(19681,3,8),(19998,3,9),(20102,3,10),(20180,3,11),(0x13f131,3,12),(11754,3,18),(0x16ee84,3,34),(0x1c837,3,35),(0x5637b,3,46),(0x3ebf5,3,47),(0x1181d0,3,55),(54579,3,57),(10384,4,4),(19261,4,5),(19902,4,6),(21019,4,7),(20697,4,8),(20325,4,9),(20241,4,10),(20295,4,11),(20000,4,12),(10661,5,5),(20491,5,6),(19193,5,7),(19479,5,8),(19698,5,9),(20034,5,10),(20368,5,11),(19885,5,12),(10200,6,6),(19724,6,7),(19974,6,8),(20166,6,9),(20160,6,10),(20026,6,11),(20366,6,12),(10569,7,7),(20786,7,8),(20630,7,9),(20328,7,10),(20022,7,11),(20341,7,12),(10306,8,8),(20358,8,9),(20231,8,10),(20153,8,11),(20180,8,12),(10005,9,9),(20136,9,10),(20442,9,11),(19848,9,12),(10095,10,10),(20200,10,11),(20119,10,12),(9990,11,11),(20458,11,12),(41800,11,54),(0x2eeb7,11,57),(9911,12,12),(24715,12,14),(0x36317,12,18),(0x198fef,12,35),(0x52d16,12,46),(0x17d2c7,12,58),(0x2d21f,13,52),(63308,13,54),(0x18715,13,57),(0x19149,14,34),(75529,14,54),(0x44a12,14,55),(0x1c094,14,57),(36088,15,31),(13460,15,45),(22671,15,46),(0x58b2d,15,57),(0x20acc,18,26),(28038,18,51),(0x196b8,18,54),(0x16a144,24,34),(63069,24,35),(33442,24,54),(0x57a86,24,55),(77945,24,57),(3932,26,40),(66885,26,57),(0x73370,29,36),(10601,29,54),(0x101746,29,55),(0xc1119,32,36),(0x3ec6d,33,36),(0x23361,33,57),(0x1448c3,34,45),(0x11ef06,34,46),(0x27ac2,34,47),(0xeea9b,34,51),(0xefb86,34,52),(1029,36,40),(0x12b2ac,36,45),(0x230936,36,54),(0x16c90a,36,56),(817,40,51),(29476,40,54),(8626,40,55),(0x27441,43,54),(0x1c447,45,56),(0x1cbd7,45,57),(0x4cb8e,48,55),(43070,48,57),(0x1348ca,50,58),(0x21d6d,52,54),(0xb26c2,55,58),(19900,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(795,![5,-1,-33,2,32,-22,-30,40,19,8,4,13,-14]),(39577,![1,3,4,-2,3,-3,-2,-3,2,2,-3,3,2]),(0x4a5c8,![2,3,0,-2,-1,-2,0,2,-3,3,0,-4,1]),(80211,![1,0,-2,-3,2,-4,0,3,2,1,0,0,0]),(711,![8,-3,-21,-33,24,-40,-4,30,22,10,3,-4,3]),(0x24114,![2,0,3,2,4,-2,0,-3,1,1,-2,1,1]),(63,![12,15,22,9,-10,-22,10,21,3,-30,-3,32,-40])]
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
theorem conclusion : AffineWireTree.Solves t18465 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18465

namespace W113Vega13.C00.N18466
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18466
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18466.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3ffd766d51f8d5d20a937c54972,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x3182ed73278c0e31dea3d596f4d,0x11012000011,[.raw 2 0x3d77ff5 10 0x13402012c020c020306]⟩,⟨2,0x2e15520b2de6d9ffd898857abfa,0x1001010101120,[.raw 2 0x1f7775f 23 0x12f02053a0537053614240a220421041d020d0a0c1913]⟩,⟨2,0xc26c996d54c77dfdee5b1bc5f7,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x241276e4eaa03b9984834464ca8,0x110021000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x3b5bba2949f6c9c042200e78474,0x110101010021,[.raw 2 0x35dddfd 23 0x53a0537053614240a220421041d020d0a0c1913012f02]⟩,⟨2,0x632c8826e084662a82d23ed161,0x11012000111,[.raw 2 0x3d77fd5 10 0x1340202040132020c04]⟩,⟨2,0xa9ac328bd4a271fd8ab13d5193,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0x25d9d938070977d68fb4dd9e74,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x752cabcf0a6c792e4a68373270,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x135020c04012d020304]⟩,⟨2,0x1121df7dde3b65b48677bd3ae50,0x1020110101100,[.raw 2 0x1fd775f 6 0x13802013002]⟩,⟨2,0x2b577de499e67610fe63e0444c,0x1011010201110,[.raw 2 0x1d77f57 12 0x1380130012f060137020004]⟩,⟨2,0x102ed07354177b227da72592558,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c040135020304]⟩,⟨2,0xcc180b9e3a5eb157965ff1ff6,0x1110012001111,[.raw 2 0x15f7f55 10 0x12d020c020306013502]⟩,⟨2,0xc31000b5aaaa83abac367f72,0x1001010201110,[.raw 2 0x1f77f57 42 0x12f0201af3a01af3904a6380b913706eb36062a0e2807842201d2206e1d01aa0f01960e17b8000eba1b]⟩,⟨2,0x1c6f2cd293f2d7d6db15a8be792,0x110101211000,[.raw 2 0x35ddd7f 36 0x323a323932387d3601af32012804260196221e200a1d0a100a0f320302931b012e020c04]⟩,⟨2,0x1b3f5d79e1b5174c5465643e1a,0x121001010011,[.raw 2 0x377ddf5 6 0x13002013802]⟩,⟨2,0x4cf33d9c655bbdad4ea4a5b020,0x110101210001,[.raw 2 0x35dddfd 42 0x1af3a01af3904a6380b913706eb36062a0e2807842201d2206e1d01aa0f01960e17b8000eba1b012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18466.length) := [(0x1b5897f966f70764546ce502128,0,13),(0x112ca62a927cd9d9e433469237fc,0,15),(0x149bde803d382327b2ec00d8b44,0,16),(0x8c04d53337182c03b9e9dc61d44,0,26),(0xad7783c3b570a91971a8c2ab964,0,51),(0x1856d7072507039d0197248b1376,0,54),(0x15533340e0bc134646ee814888,3,42),(0x1b77c058c9e979664ed3bd16ff16,9,58),(0x1e01200a9b2e5492524c2a2aa5d6,11,54),(0x8345be6320b032fabccf51765cc,12,18),(0xb1f44c738e04bb7688f7d45eeb8,12,22),(0x1488b18488f3eed57f809990240c,12,24),(0x803714d426be7a3cf8a07d7cea4,14,55),(0x453d4070be5db54f3306b860bb2,14,57),(0x946fe8ff98187daede5fa50fe58,14,58),(0xe6a9399156c05bc21776213a24,15,33),(0x6fed45d067d2ce7ffc2c817dea,15,46),(0x516240e60104df3847d0573fce8,15,57),(0xcd58617ec4e8751ba1966bceef4,17,34),(0x96bbcaa92c4d784a64ffd1801f4,18,34),(0x7ad5ac6aba081a85359a47e25dc,18,54),(0xb8c2a09ddd7d2f782d590ea5540,22,34),(0x1db2bdd9406d278c7bedcc171c0,22,47),(0x20ea99b4fbb2feea88291548c02,22,55),(0xa838e36c32a85b92b13f66da4c,22,57),(0x1218a8e2e00606f048662b8857bc,22,58),(0x21d75a8d1a2ac8ddbb6c13dbb98,24,24),(0x2544d415d3ec6c046f58b8dc4fec,24,34),(0xadb87e16d7e9609811b46f726ec,24,36),(0x263ec8917906f85997762c0f8e,24,40),(0x142890f06c75b19f3231aa7f0946,24,54),(0x3296483d67ff23251ce48c34432,24,55),(0x4ebf4638289368053a5e783f324,24,58),(0x2966c256adf6863392cc8e12bd4,26,57),(0x1e7fc7bc56879517375c7d09214,27,54),(0x7c1a89cbb8799f21b81527ab9e0,28,36),(0x234af71c69bcda1c527009ddfda,28,55),(0x1ece4052b0192edb73483d78e46,28,58),(0x67f6d27bbacc2340501a219bc58,29,36),(0x863defe9387b051c7001ee56a7c,29,54),(0xd7ee99a8588e4550a2f69bada4c,29,55),(0x58d351d025a4adf7457f3f5e9a4,29,58),(0x7039fe31b980a9a4c5b9475ecbc,31,34),(0x228b8ecc36e63218ac1ebc707a4,31,56),(0x2206ed6b20af6a55afee706a60,32,33),(0x1f048e9e8a93e60234879ddb230,32,36),(0x607eca85d7cd6194c691c7f0fa6,32,57),(0x653c3f31c88856d8591f997940,33,33),(0xa393a62d7701308e0e89587e6bc,33,36),(0x27d24a557cb418a9795f8b64f46,33,56),(0x113182fc8dc9e6834a2867fbec,34,39),(0x143526c0c43481020b5a92f100a,34,46),(0x1027da7f7f1615c1f80edf81b390,34,47),(0x10b727104197ee3bf03a40a70ec8,34,53),(0xb5e35735f7044cf10254fa01250,36,54),(0x5bd250de59157c8342039e0fb4,36,56),(0x330e08ee44aa3646cd52ec351a,40,54),(0x8c2a1bc8455ca2b7c4bdd24126c,44,56),(0x5bebd9d97f06a312bc14c382431,48,57),(0x2dab9d4097cefdeec14db5ee515,50,56),(0x107d119959b4720b4a84f1a44edd,54,58),(0x9fb7ea43299770c0e119c003b0,55,56),(0x68d580d3a4561556a49eb8712f6,56,56),(0x4fb2874dde3156bbaa807495347,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2ae8782fcf71c3f6b5b1fff82a0,![2,3,2,-2,-4,-1,-2,4,-4,1,2,-1,3]),(0x4fffae39b5c92f1748f8b6509c,![0,0,2,-1,1,-4,3,0,1,-1,0,-2,2]),(0x5b9b4b8af21a1ac810ec048710,![1,1,4,-1,3,-1,-1,-1,1,-3,-1,1,0]),(0xc60b6b3848fc9a1353ea8c0004,![3,0,1,1,1,2,0,-1,-3,1,-4,1,2]),(0x81a3b00ebfe9ee99a5723ab1f4,![1,1,3,0,-4,-1,0,4,-4,-3,3,1,0]),(0x6ad4a9a52aef1e6bb9f38b42a0c,![0,1,1,0,-1,0,-2,2,-1,2,0,-4,1]),(0x46382c83e597b6d597eea2058,![13,1,-17,-25,39,-40,-23,27,31,20,-14,19,1]),(0x28644a6cc1f48f649c38bb363c0,![1,-1,-4,2,-1,1,0,2,-3,2,-1,1,0]),(0x880f35e84ed7cd3e4b814f858,![8,14,8,7,13,-6,11,-19,-13,25,-26,-14,40])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 132
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t18466 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18466

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve18466 : AffineWireTree.Solves t18466 goal := N18466.conclusion
theorem solve18465 : AffineWireTree.Solves t18465 goal := N18465.conclusion
theorem solve18464 : AffineWireTree.Solves t18464 goal := AffineWireTree.combine t18464 l18464 goal solve18465 solve18466
theorem solve18463 : AffineWireTree.Solves t18463 goal := N18463.conclusion
theorem solve18462 : AffineWireTree.Solves t18462 goal := N18462.conclusion
theorem solve18461 : AffineWireTree.Solves t18461 goal := AffineWireTree.combine t18461 l18461 goal solve18462 solve18463
theorem solve18460 : AffineWireTree.Solves t18460 goal := N18460.conclusion
theorem solve18459 : AffineWireTree.Solves t18459 goal := AffineWireTree.combine t18459 l18459 goal solve18460 solve18461
theorem solve18458 : AffineWireTree.Solves t18458 goal := N18458.conclusion
theorem solve18457 : AffineWireTree.Solves t18457 goal := AffineWireTree.combine t18457 l18457 goal solve18458 solve18459
theorem solve18456 : AffineWireTree.Solves t18456 goal := N18456.conclusion
theorem solve18455 : AffineWireTree.Solves t18455 goal := N18455.conclusion
theorem solve18454 : AffineWireTree.Solves t18454 goal := N18454.conclusion
theorem solve18453 : AffineWireTree.Solves t18453 goal := N18453.conclusion
theorem solve18452 : AffineWireTree.Solves t18452 goal := AffineWireTree.combine t18452 l18452 goal solve18453 solve18454
theorem solve18451 : AffineWireTree.Solves t18451 goal := AffineWireTree.combine t18451 l18451 goal solve18452 solve18455
theorem solve18450 : AffineWireTree.Solves t18450 goal := AffineWireTree.combine t18450 l18450 goal solve18451 solve18456
theorem solve18449 : AffineWireTree.Solves t18449 goal := N18449.conclusion
theorem solve18448 : AffineWireTree.Solves t18448 goal := N18448.conclusion
theorem solve18447 : AffineWireTree.Solves t18447 goal := AffineWireTree.combine t18447 l18447 goal solve18448 solve18449
theorem solve18446 : AffineWireTree.Solves t18446 goal := N18446.conclusion
theorem solve18445 : AffineWireTree.Solves t18445 goal := N18445.conclusion
theorem solve18444 : AffineWireTree.Solves t18444 goal := AffineWireTree.combine t18444 l18444 goal solve18445 solve18446
theorem solve18443 : AffineWireTree.Solves t18443 goal := N18443.conclusion
theorem solve18442 : AffineWireTree.Solves t18442 goal := AffineWireTree.combine t18442 l18442 goal solve18443 solve18444
theorem solve18441 : AffineWireTree.Solves t18441 goal := N18441.conclusion
theorem solve18440 : AffineWireTree.Solves t18440 goal := AffineWireTree.combine t18440 l18440 goal solve18441 solve18442
theorem solve18439 : AffineWireTree.Solves t18439 goal := AffineWireTree.combine t18439 l18439 goal solve18440 solve18447
theorem solve18438 : AffineWireTree.Solves t18438 goal := AffineWireTree.combine t18438 l18438 goal solve18439 solve18450
theorem solve18437 : AffineWireTree.Solves t18437 goal := AffineWireTree.combine t18437 l18437 goal solve18438 solve18457
theorem solve18436 : AffineWireTree.Solves t18436 goal := AffineWireTree.combine t18436 l18436 goal solve18437 solve18464
theorem solve18435 : AffineWireTree.Solves t18435 goal := N18435.conclusion
theorem solve18434 : AffineWireTree.Solves t18434 goal := N18434.conclusion
theorem solve18433 : AffineWireTree.Solves t18433 goal := AffineWireTree.combine t18433 l18433 goal solve18434 solve18435
theorem solve18432 : AffineWireTree.Solves t18432 goal := N18432.conclusion
theorem solve18431 : AffineWireTree.Solves t18431 goal := N18431.conclusion
theorem solve18430 : AffineWireTree.Solves t18430 goal := AffineWireTree.combine t18430 l18430 goal solve18431 solve18432
theorem solve18429 : AffineWireTree.Solves t18429 goal := AffineWireTree.combine t18429 l18429 goal solve18430 solve18433
theorem solve18428 : AffineWireTree.Solves t18428 goal := N18428.conclusion
theorem solve18427 : AffineWireTree.Solves t18427 goal := N18427.conclusion
theorem solve18426 : AffineWireTree.Solves t18426 goal := AffineWireTree.combine t18426 l18426 goal solve18427 solve18428
theorem solve18425 : AffineWireTree.Solves t18425 goal := N18425.conclusion
theorem solve18424 : AffineWireTree.Solves t18424 goal := AffineWireTree.combine t18424 l18424 goal solve18425 solve18426
theorem solve18423 : AffineWireTree.Solves t18423 goal := N18423.conclusion
theorem solve18422 : AffineWireTree.Solves t18422 goal := AffineWireTree.combine t18422 l18422 goal solve18423 solve18424
theorem solve18421 : AffineWireTree.Solves t18421 goal := AffineWireTree.combine t18421 l18421 goal solve18422 solve18429
theorem solve18420 : AffineWireTree.Solves t18420 goal := N18420.conclusion
theorem solve18419 : AffineWireTree.Solves t18419 goal := N18419.conclusion
theorem solve18418 : AffineWireTree.Solves t18418 goal := AffineWireTree.combine t18418 l18418 goal solve18419 solve18420
theorem solve18417 : AffineWireTree.Solves t18417 goal := AffineWireTree.combine t18417 l18417 goal solve18418 solve18421
theorem solve18416 : AffineWireTree.Solves t18416 goal := AffineWireTree.combine t18416 l18416 goal solve18417 solve18436
theorem solve18415 : AffineWireTree.Solves t18415 goal := N18415.conclusion
theorem solve18414 : AffineWireTree.Solves t18414 goal := N18414.conclusion
theorem solve18413 : AffineWireTree.Solves t18413 goal := N18413.conclusion
theorem solve18412 : AffineWireTree.Solves t18412 goal := AffineWireTree.combine t18412 l18412 goal solve18413 solve18414
theorem solve18411 : AffineWireTree.Solves t18411 goal := N18411.conclusion
theorem solve18410 : AffineWireTree.Solves t18410 goal := N18410.conclusion
theorem solve18409 : AffineWireTree.Solves t18409 goal := AffineWireTree.combine t18409 l18409 goal solve18410 solve18411
theorem solve18408 : AffineWireTree.Solves t18408 goal := N18408.conclusion
theorem solve18407 : AffineWireTree.Solves t18407 goal := N18407.conclusion
theorem solve18406 : AffineWireTree.Solves t18406 goal := AffineWireTree.combine t18406 l18406 goal solve18407 solve18408
theorem solve18405 : AffineWireTree.Solves t18405 goal := N18405.conclusion
theorem solve18404 : AffineWireTree.Solves t18404 goal := AffineWireTree.combine t18404 l18404 goal solve18405 solve18406
theorem solve18403 : AffineWireTree.Solves t18403 goal := N18403.conclusion
theorem solve18402 : AffineWireTree.Solves t18402 goal := N18402.conclusion
theorem solve18401 : AffineWireTree.Solves t18401 goal := AffineWireTree.combine t18401 l18401 goal solve18402 solve18403
theorem solve18400 : AffineWireTree.Solves t18400 goal := AffineWireTree.combine t18400 l18400 goal solve18401 solve18404
theorem solve18399 : AffineWireTree.Solves t18399 goal := AffineWireTree.combine t18399 l18399 goal solve18400 solve18409
theorem solve18398 : AffineWireTree.Solves t18398 goal := AffineWireTree.combine t18398 l18398 goal solve18399 solve18412
theorem solve18397 : AffineWireTree.Solves t18397 goal := N18397.conclusion
theorem solve18396 : AffineWireTree.Solves t18396 goal := N18396.conclusion
theorem solve18395 : AffineWireTree.Solves t18395 goal := AffineWireTree.combine t18395 l18395 goal solve18396 solve18397
theorem solve18394 : AffineWireTree.Solves t18394 goal := AffineWireTree.combine t18394 l18394 goal solve18395 solve18398
theorem solve18393 : AffineWireTree.Solves t18393 goal := AffineWireTree.combine t18393 l18393 goal solve18394 solve18415
theorem solve18392 : AffineWireTree.Solves t18392 goal := N18392.conclusion
theorem solve18391 : AffineWireTree.Solves t18391 goal := N18391.conclusion
theorem solve18390 : AffineWireTree.Solves t18390 goal := AffineWireTree.combine t18390 l18390 goal solve18391 solve18392
theorem solve18389 : AffineWireTree.Solves t18389 goal := AffineWireTree.combine t18389 l18389 goal solve18390 solve18393
theorem solve18388 : AffineWireTree.Solves t18388 goal := N18388.conclusion
theorem solve18387 : AffineWireTree.Solves t18387 goal := N18387.conclusion
theorem solve18386 : AffineWireTree.Solves t18386 goal := AffineWireTree.combine t18386 l18386 goal solve18387 solve18388
theorem solve18385 : AffineWireTree.Solves t18385 goal := AffineWireTree.combine t18385 l18385 goal solve18386 solve18389
theorem solve18384 : AffineWireTree.Solves t18384 goal := N18384.conclusion
theorem solve18383 : AffineWireTree.Solves t18383 goal := AffineWireTree.combine t18383 l18383 goal solve18384 solve18385
theorem solve18382 : AffineWireTree.Solves t18382 goal := N18382.conclusion
theorem solve18381 : AffineWireTree.Solves t18381 goal := N18381.conclusion
theorem solve18380 : AffineWireTree.Solves t18380 goal := AffineWireTree.combine t18380 l18380 goal solve18381 solve18382
theorem solve18379 : AffineWireTree.Solves t18379 goal := AffineWireTree.combine t18379 l18379 goal solve18380 solve18383
theorem solve18378 : AffineWireTree.Solves t18378 goal := AffineWireTree.combine t18378 l18378 goal solve18379 solve18416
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
    have v18377 : Valid t18377 x := by
      refine push_valid 38 t18341 ⟨negLinear l18341, true⟩ x v18341 ?_
      change 0 < evalLinear (negLinear l18341) x
      rw [evalLinear_neg, e18341]
      exact neg_pos.mpr (hneg 7311 (by decide))
    have e18377 : evalLinear l18377 x = signedMass w 1619 := eval_mask w 1619 l18377 (by decide +kernel)
    have v18378 : Valid t18378 x := by
      refine push_valid 38 t18377 ⟨l18377, false⟩ x v18377 ?_
      change 0 ≤ evalLinear l18377 x
      rw [e18377]
      exact hpos 1619 (by decide)
    exact solve18378 x (fun j => hw.nonneg _) (weights_mass w hw) v18378
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := W113Vega13.PhysicalCase.solution
