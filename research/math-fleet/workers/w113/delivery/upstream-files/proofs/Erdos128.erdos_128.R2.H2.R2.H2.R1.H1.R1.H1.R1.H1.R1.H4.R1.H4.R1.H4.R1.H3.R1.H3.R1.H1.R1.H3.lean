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
def t18467 := AffineClosure.negative t18377 l18377
def l18467 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t18468 := AffineClosure.positive t18467 l18467
def l18468 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t18469 := AffineClosure.positive t18468 l18468
def l18469 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t18470 := AffineClosure.positive t18469 l18469
def l18470 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t18471 := AffineClosure.positive t18470 l18470
def l18471 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,1]
def t18472 := AffineClosure.positive t18471 l18471
def t18473 := AffineClosure.negative t18471 l18471
def t18474 := AffineClosure.negative t18470 l18470
def l18474 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,1,-1,-1,1]
def t18475 := AffineClosure.positive t18474 l18474
def t18476 := AffineClosure.negative t18474 l18474
def l18476 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,1,-1,1,1]
def t18477 := AffineClosure.positive t18476 l18476
def t18478 := AffineClosure.negative t18476 l18476
def t18479 := AffineClosure.negative t18469 l18469
def l18479 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t18480 := AffineClosure.positive t18479 l18479
def l18480 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t18481 := AffineClosure.positive t18480 l18480
def l18481 : Linear 13 := ![-1,1,-1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t18482 := AffineClosure.positive t18481 l18481
def t18483 := AffineClosure.negative t18481 l18481
def t18484 := AffineClosure.negative t18480 l18480
def l18484 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t18485 := AffineClosure.positive t18484 l18484
def t18486 := AffineClosure.negative t18484 l18484
def l18486 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t18487 := AffineClosure.positive t18486 l18486
def t18488 := AffineClosure.negative t18486 l18486
def l18488 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t18489 := AffineClosure.positive t18488 l18488
def t18490 := AffineClosure.negative t18488 l18488
def t18491 := AffineClosure.negative t18479 l18479
def l18491 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t18492 := AffineClosure.positive t18491 l18491
def t18493 := AffineClosure.negative t18491 l18491
def l18493 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t18494 := AffineClosure.positive t18493 l18493
def t18495 := AffineClosure.negative t18493 l18493
def l18495 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,1,1,-1]
def t18496 := AffineClosure.positive t18495 l18495
def t18497 := AffineClosure.negative t18495 l18495
def l18497 : Linear 13 := ![-1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t18498 := AffineClosure.positive t18497 l18497
def l18498 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t18499 := AffineClosure.positive t18498 l18498
def t18500 := AffineClosure.negative t18498 l18498
def l18500 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t18501 := AffineClosure.positive t18500 l18500
def t18502 := AffineClosure.negative t18500 l18500
def t18503 := AffineClosure.negative t18497 l18497
def t18504 := AffineClosure.negative t18468 l18468
def t18505 := AffineClosure.negative t18467 l18467
def l18505 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t18506 := AffineClosure.positive t18505 l18505
def t18507 := AffineClosure.negative t18505 l18505
def l18507 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,1,1]
def t18508 := AffineClosure.positive t18507 l18507
def l18508 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,1]
def t18509 := AffineClosure.positive t18508 l18508
def t18510 := AffineClosure.negative t18508 l18508
def t18511 := AffineClosure.negative t18507 l18507
def l18511 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t18512 := AffineClosure.positive t18511 l18511
def t18513 := AffineClosure.negative t18511 l18511
def l18513 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t18514 := AffineClosure.positive t18513 l18513
def t18515 := AffineClosure.negative t18513 l18513
def l18515 : Linear 13 := ![1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t18516 := AffineClosure.positive t18515 l18515
def t18517 := AffineClosure.negative t18515 l18515
end W113Vega13.C00

namespace W113Vega13.C00.N18472
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18472.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0xed370bb08630644b1e4ec,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x6fa270bde5c3a5cdd1668,0x11021000011,[.raw 2 0x3d7dff5 17 0x13402053a0a36022102190218040f0f0d]⟩,⟨2,0x25e603f99f5e1d7343f0a,0x1001010121100,[.raw 2 0x1f7775f 8 0x137020130022404]⟩,⟨2,0x105baaa3d042e85c4a8dc8,0x1100120111100,[.raw 2 0x17df55f 17 0x53a0a36022102190218040f0f0d013402]⟩,⟨2,0x13bd294ab4168af0902bd6,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x16b8bebba50814ffab62e8,0x1001020111000,[.raw 2 0x1f7f57f 21 0x139023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x1e87fe9086808de2538268,0x1001010121000,[.raw 2 0x1f7777f 10 0x1390201300224020206]⟩,⟨2,0x148a4a983ddbb7b8837ec6,0x11012000111,[.raw 2 0x3d77fd5 10 0x1340202040132020c04]⟩,⟨2,0x168c5d71ebd79009bbbd5e,0x100101211000,[.raw 2 0x37ddd7f 10 0x13202012b0222020206]⟩,⟨2,0xc003844350c501481bc5a,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x126b2a99dc871efd3162b6,0x1001010200111,[.raw 2 0x1f77fd5 10 0x12e020c040132020a04]⟩,⟨2,0x4e36d5d6da2089456c864,0x100102111000,[.raw 2 0x37df57f 8 0x13202012b020204]⟩,⟨2,0x606384b414d282dae38c8,0x201001010011,[.raw 2 0x3f7ddf5 8 0x13a020136020a04]⟩,⟨2,0xfd38b47e0aea812267b2a,0x101001020011,[.raw 2 0x377dff5 10 0x13a0201370224020a06]⟩,⟨2,0xd3ed34fd22888a1e118dc,0x101001010021,[.raw 2 0x377ddfd 29 0x13a021e38053305315024042102190216041512140610040f320c5a19]⟩,⟨2,0xb3fa93d53c0a3defbd41a,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224040134020b04]⟩,⟨2,0xbabc3fcc2f7ca00427960,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13502012d020c020306]⟩,⟨2,0x108ce5526cf0b338bc3cd0,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x5d85732030a32fa91fda4,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩,⟨2,0x8f2ee7927139321405e60,0x101101210001,[.raw 2 0x375ddfd 34 0x193b323a193632354b2e642c012a042832221e1d0a1c1412640001fa1b0138020c04]⟩,⟨2,0x5ee614180699d67a21fd2,0x1101101012001,[.raw 2 0x175ddfd 6 0x13b02013802]⟩,⟨2,0x1e56ac77004257804bb3a,0x1101101210001,[.raw 2 0x175ddfd 35 0x1af3a643501c82c082a072801c822281d28185a120a0d05ee0c03900004d819013802]⟩,⟨2,0x900cfe77b348b76eec2a8,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404013702]⟩,⟨2,0x417a6c3f0fcf048251d76,0x1010110101120,[.raw 2 0x1dd775f 29 0x1e38053305315024042102190216041512140610040f320c5a19013a02]⟩,⟨2,0x11e2d29fe7bb0b673e550,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2d012a012946240a210a1f0e1b0a187811013902]⟩,⟨2,0x884e9641a8804b8baa6dc,0x1010200111,[.raw 2 0x3f77fd5 10 0x12e020132020c020a06]⟩,⟨2,0x1753e6e38af348a68754c,0x1101210001,[.raw 2 0x3f5ddfd 12 0x1350200040138020c020b06]⟩,⟨2,0x25a345abba121f2168824,0x1110012001111,[.raw 2 0x15f7f55 10 0x12d020c020306013502]⟩,⟨2,0x5eef83d285a3f3d75dd44,0x1210110101100,[.raw 2 0x1dd775f 8 0x136020a04013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18472.length) := [(0x804d72ec4449d5e87f386,0,40),(0x326ff9ffd93cec295e7bf4,12,17),(0x1821cfd17aa23777671a,13,58),(0x346b1304808555486a20fc,13,59),(0x34db35c793e45b47304486,14,43),(0x2a624f71cd20b6321135a4,14,52),(0xe104f19c66349e815324e,14,57),(0x5b2c4f44a0669fe67dc5a,15,54),(0x2047c922188ca869b94dda,15,59),(0x799902a29efc0ba8cfb3ac,17,36),(0x1b7d18dde61509366e07e8,17,58),(0x403c9f7a26888d3198a70,18,33),(0x83af969aeb0965ca2f3d0,18,58),(0x752ed56c36d6b4e58fea2,18,59),(0x1886c15c37688283159ae8,19,58),(0x2523845ec5cb776c40bb4,20,36),(0x1359b08d90622a211ab132,20,44),(0x24198982b888fd155e6e8,22,22),(0x1d8fd91e3e8fb23e912098,22,25),(0x11ad07c24fa66b5dab84538,22,36),(0x1b36bf33eec839cdbda710,22,46),(0xd4fa66ef15660f9914c90,22,56),(0x1c0c57e1041837cb2b156c,23,34),(0x14cf7434e080a75dd062e8,24,25),(0x2ebec83e09538dfdd6bd1c,24,34),(0x802afedf4dbdfbe03c76e0,24,35),(0x983447f3c0cdcb1cfa158,24,44),(0x53e6fe5e8173057e7e9fe,24,53),(0x22758dfd426beb048e2338,24,54),(0x369a26de4feb2395f531aa,24,57),(0x43dc42d4840070cf2e08a,25,46),(0x5a8a4ba85380e4bd8e0ca2,25,59),(0x83b8cfc7e1269ae841c594,26,34),(0x5aafc563fa08d70a3c6b4,28,36),(0x5e214d56ed38724fecff0,29,32),(0x116ad060dca1d0ad7f7686c,29,36),(0x1b5d0c681f19a0900b1c2,29,40),(0x29445626875d88515fbbfa,29,44),(0x17e42fe6245299196762dc,31,34),(0x7d52fa62dfbde917556eca,31,54),(0x1d3fae4887c9e1c2847458,32,32),(0xb044dcd3c15d2553d02c,32,40),(0x2e42ae5e47edd4c5ab70fa,32,50),(0x20da6ccb34aae8f534a620,32,54),(0x1160e8eba1c1daa50c8e4,32,59),(0x428edcf8c08e329a2789b4,33,59),(0xf5dcb6ed37c81de28a800,36,38),(0x2cdc7bae8ecd66305c4b,38,54),(0x793d27e543a2e9b6d6aa,39,56),(0xdaba7c4f1354e277bfe,40,40),(0xebcc31e88879bc9718e74,40,57),(0x872911e8b33961824fa8,40,59),(0xe3a3d7b10ea2203aa5fc,42,52),(0x7895c2edd1dedf5e6f4b6,42,53),(0x15dc4012f3200fb251401,42,56),(0x354a14d5dc22d1a632bc1c,43,46),(0x504d356c789764bf376d1f,44,59),(0x242ed818cf1d680b53faea,46,47),(0x32f7c45d7e74e144e7b23c,47,47),(0xaf655a964d1cc50ad71925,52,52),(0x92653b43f7489828e46bd8,53,53),(0x8f0351212fc225abfed77,54,54),(0xbd54b8c54dc62add9f9aeb,58,58)]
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
theorem conclusion : AffineWireTree.Solves t18472 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18472

namespace W113Vega13.C00.N18473
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18473
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18473.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x4554403,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x674f82d,0x1001010121100,[.raw 2 0x1f7775f 8 0x137020130022404]⟩,⟨2,0x5f0a767,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x2509172,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x174d5a8,0x11012000111,[.raw 2 0x3d77fd5 10 0x1340202040132020c04]⟩,⟨2,0x2837dc6,0x110021000111,[.raw 2 0x35fdfd5 19 0x12d020f3905360a24041d021802170214140f]⟩,⟨2,0xa73959e,0x1011010200111,[.raw 2 0x1d77fd5 23 0x53b0a22021d021802160215020e0a0c0a000f13013202]⟩,⟨2,0x35f8653,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0x2ff814d,0x1011010200110,[.raw 2 0x1d77fd7 12 0x13b020c0209060132020004]⟩,⟨2,0x5d60f07,0x1001120111000,[.raw 2 0x1f5f57f 19 0xf3905360a24041d021802170214140f012d02]⟩,⟨2,0x2d43f75,0x111021000011,[.raw 2 0x357dff5 10 0x134020b040137022404]⟩,⟨2,0x349b579,0x111001020011,[.raw 2 0x357dff5 8 0x130020137022404]⟩,⟨2,0x496fc76,0x100101211001,[.raw 2 0x37ddd7d 12 0x132020004013b020c020906]⟩,⟨2,0x9befeda,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xe7877d,0x101101010021,[.raw 2 0x375ddfd 21 0xa3a0a24011d011b0118011401120a0f0138020c04]⟩,⟨2,0x138920b,0x101101210001,[.raw 2 0x375ddfd 31 0xa3a0a360f35142e192c01280a220a1d021c0812020e1e0041190138020c04]⟩,⟨2,0x5d6c740,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224040134020b04]⟩,⟨2,0x1bf9e28,0x110101020111,[.raw 2 0x35ddfd5 25 0xf3b0f2c0a240c21081d0418040e020d1e0c1e002815013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18473.length) := [(0xbfc3b76,0,14),(0x299a4902,0,15),(0x7686454,0,24),(0x13435ca2,0,29),(0x14fba43c,0,33),(0x6d81e30,0,40),(0xab2a7e6,0,57),(0x6cd4c6ca,0,58),(0x141167af,2,54),(0x49dc0fc,3,32),(0x6dc59352,3,54),(0x6dc59352,3,58),(0xfa2eccaa,9,59),(0x875cc65a,10,36),(0x8ff6344,12,15),(0x1a8c9c80,12,17),(0x1bc4d5ea,12,19),(0x520664c0,12,22),(0x145b836c,12,24),(0x2cfccae8,12,26),(0x43abf674,12,29),(0x5e001726,12,33),(0x1e32b522,14,36),(0x26ee48f7,14,43),(0x1670e70,14,45),(0x12097c9,14,52),(0x238f2f1e,14,54),(0x1411db31,14,57),(0x343bf36f,14,58),(0xa7dd21e,14,59),(0x2613168,15,33),(0x169fce80,17,53),(0x1347d133,17,54),(0x3ede33c,18,18),(0xa7dd21e,18,53),(0x9561dc9,18,54),(0x3cf16a3f,18,57),(0x214193af,18,58),(0xb960544,22,22),(0x2b015bfa,22,36),(0xd560a4c,22,43),(0x8d658aa,22,54),(0x1365c855,22,57),(0x20968343,22,58),(0x17bac4d2,22,59),(0x9e477afe,24,36),(0x47fb1a2,24,43),(0x44327f2d,24,57),(0x20968343,24,58),(0x170f46fc,24,59),(0x2370882a,28,36),(0x13a5702c,28,52),(0x883bb4a,29,29),(0x5495e760,29,36),(0x91dc5f,29,43),(0x107f4a21,29,53),(0x2004c5ca,29,57),(0x1feb72d7,29,58),(0x73b7ab1,29,59),(0x57a9510,32,33),(0xbce0aa8,32,36),(0xab106c,32,49),(0x14508098,32,54),(0x2a5ca24,33,33),(0xd3cf2b4,33,34)]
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
theorem conclusion : AffineWireTree.Solves t18473 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18473

namespace W113Vega13.C00.N18475
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18475
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18475.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x17884c405b14,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x55df3135906,0x1001010121100,[.raw 2 0x1f7775f 8 0x137020130022404]⟩,⟨2,0x228a20cb13e,0x1001010121000,[.raw 2 0x1f7777f 10 0x1390201300224020206]⟩,⟨2,0x9032cfaf4b2,0x1001020111000,[.raw 2 0x1f7f57f 21 0x139023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x4e1d9c756cf,0x100102111000,[.raw 2 0x37df57f 8 0x13202012b020204]⟩,⟨2,0x10036e80277,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1e6f82e45a6,0x1001010200111,[.raw 2 0x1f77fd5 12 0x12e020c04013a0132013006]⟩,⟨2,0xae9cfb1d408,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x330d6a97dbc,0x1011010200111,[.raw 2 0x1d77fd5 12 0x13a0130012e020c08013202]⟩,⟨2,0x3f2d453b865,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404013702]⟩,⟨2,0x61f65c0a432,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13502012d020c020306]⟩,⟨2,0xc759598a212,0x1020110101100,[.raw 2 0x1fd775f 6 0x13a02013002]⟩,⟨2,0x35db5d026ec,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x32d0266824a,0x110101211000,[.raw 2 0x35ddd7f 12 0x13a0132013006012e020c04]⟩,⟨2,0x2eeefbfe58,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0xad2ea452d76,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224040134020b04]⟩,⟨2,0x13ace59cf30,0x11012000111,[.raw 2 0x3d77fd5 10 0x1340202040132020c04]⟩,⟨2,0x83b4c5a7768,0x100101211000,[.raw 2 0x37ddd7f 12 0x13202013a0130012e020c08]⟩,⟨2,0x48a2b9222d3,0x110101020111,[.raw 2 0x35ddfd5 10 0x1300224020206013902]⟩,⟨2,0x112a3a0d054,0x1010010201110,[.raw 2 0x1df7f57 12 0x138020c040135020b020006]⟩,⟨2,0xa3c7c5b0c4,0x101101210001,[.raw 2 0x375ddfd 12 0x135020b0200060138020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18475.length) := [(0x3c8c873d5234,0,0),(0xcfb75f154,0,40),(0xb3c36e39090,3,32),(0x34d2c7839d150,3,35),(0x1f9ec22da188,3,44),(0x187a6a360460e,3,54),(0x1eb0dd36f0cc,3,56),(0x189e2c499106,9,54),(0x5ad83bb71128,12,12),(0x17094cef074c,12,17),(0x1a13af8ef8b4,12,24),(0x60c369ee6de8,12,26),(0x6c2e26600534,12,33),(0x1173e572ab0,14,14),(0x9d92d7be48,14,29),(0x3ad2339b272a,14,43),(0x3ad2339b272a,14,54),(0x17b5279acb8c,14,57),(0x30c44f36558,17,35),(0x4fee126915a4,17,36),(0x1245404f7990,17,44),(0xfcab5897b84,17,46),(0x44366c24f4a,17,50),(0xe6da784534,18,18),(0x18c6df321a4,18,44),(0x33a3c50e91be,18,57),(0x1280fadd5ada,19,59),(0x1ed98ff4af88,22,35),(0x95a47805528c,22,36),(0x7ab9875c1be,22,45),(0x2bf66fa1b71a,22,46),(0x6ffd235e8a4,22,56),(0xea34c09ebee,22,57),(0x1a1f3b96b26,23,57),(0x1426ec375894,24,34),(0x161db1654610,24,35),(0x4d30ef04d1f8,24,36),(0xa80aa03915e,24,57),(0x412019a614c,25,59),(0x15733ee20420,26,57),(0x293ff573ab0,28,36),(0x411ad7ea6a4,28,50),(0x48244595a04,28,52),(0x48244595a04,28,54),(0x795dc37af54,29,29),(0x64e2445350,29,40),(0xa13761bac4a,29,52),(0x6f2d9c4e758,32,46),(0x20b0ff10727a,32,50),(0x40e94db6a4,32,56),(0x9fe7f78a454,33,33),(0x1c8c72e4cbc0,33,36),(0x5cb7a5ff1d60,34,55),(0x599cf1b3c1fc,34,59),(0x984b1636bda8,35,59),(0x21e67e18e3a,40,57),(0x5a9a5d12e6,41,59),(0x4e24ff944a4,48,54),(0x3ddb00348e10,50,59),(0x437798f5318a,51,57),(0x36efcc23d7d5,53,59),(0x22b229df81aa,55,56),(0x1ebfe7d47f9,55,57),(0x1337817b4c80,56,59),(0x50d8dcb00594,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t18475 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18475

namespace W113Vega13.C00.N18477
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18477
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18477.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x29c9d95709fa2,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1d098c845a41c,0x1001010121100,[.raw 2 0x1f7775f 8 0x137020130022404]⟩,⟨2,0x1cc0f255de3a,0x1102100111100,[.raw 2 0x17df55f 8 0x13c020304013402]⟩,⟨2,0xe0627921599e,0x11021000011,[.raw 2 0x3d7dff5 23 0x134020a3b19360a2c0a24021d041a0618040f040d2313]⟩,⟨2,0x41aa7819b8d0,0x11012000011,[.raw 2 0x3d77ff5 17 0x13402013b01360131012c020c0202020d]⟩,⟨2,0x15b92b88edc90,0x1020110101100,[.raw 2 0x1fd775f 6 0x13a02013002]⟩,⟨2,0x128202079d5c2,0x111021000011,[.raw 2 0x357dff5 10 0x134020b040137022404]⟩,⟨2,0x186a9dd189176,0x1011010200111,[.raw 2 0x1d77fd5 14 0x13c013b013a012e012b0a013202]⟩,⟨2,0x4a78d97252ec,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0xf8dd354496bc,0x1100120111100,[.raw 2 0x17df55f 23 0xa3b19360a2c0a24021d041a0618040f040d2313013402]⟩,⟨2,0x8e2a3d81c5aa,0x1001010121000,[.raw 2 0x1f7777f 10 0x1390201300224020206]⟩,⟨2,0x5b4153cc3e40,0x1001020111000,[.raw 2 0x1f7f57f 21 0x139023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x9cfa04be1721,0x100102111000,[.raw 2 0x37df57f 8 0x13202012b020204]⟩,⟨2,0xa5af99ca41a,0x100101211000,[.raw 2 0x37ddd7f 14 0x13202013c013b013a012e012b0a]⟩,⟨2,0x1cec8ca94b01c,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13502013b0136012b020208]⟩,⟨2,0xf031e1658ddd,0x100102111100,[.raw 2 0x37df55f 8 0x132020204012b02]⟩,⟨2,0x352b0415fea2,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x135020c04012d020304]⟩,⟨2,0xc1cf052960ce,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x11347726e106a,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224040134020b04]⟩,⟨2,0x188b5fd58adf9,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404013702]⟩,⟨2,0x35c1d7592e30,0x1110010201111,[.raw 2 0x15f7f55 21 0x53b0536052d052203160113010f050c0a11013502]⟩,⟨2,0x134c90078085c,0x110101211000,[.raw 2 0x35ddd7f 25 0x143b0f3a053905350f320a250a220620041d2813012e020c04]⟩,⟨2,0x26721ad539c6,0x101101210001,[.raw 2 0x375ddfd 14 0x13c013401320200080138020c04]⟩,⟨2,0x895b4725648c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x3432cdf9cf23,0x110101020111,[.raw 2 0x35ddfd5 10 0x1300224020206013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18477.length) := [(0x16bb3daf646e,0,40),(0x2130ecbd1150b6,0,57),(0x3c2fcf9f838a6c,3,35),(0x149ade8219ed3e,3,44),(0xbab4d1d713c68,3,45),(0xf48038036c2f4,3,54),(0xb4193a6217d26,3,56),(0x112429b3efceac,3,59),(0x119a6d013322e0,9,54),(0x20eff7272de40,12,18),(0x4ca947d1c2d58,12,22),(0xf2499bc6ad9a0,12,24),(0x9e2cdfba465cc,12,26),(0xf44facd50a8a4,12,33),(0x7889fb2f57e54,12,49),(0xa146094aef30,14,14),(0x841982721a12,14,47),(0xfe1d007851e2,14,54),(0x9882b8f38058,17,44),(0x208f0b0889c5c,17,54),(0x1f6dba4baab0,18,18),(0x29f185645de8,18,34),(0xdcdae82a4c34,18,35),(0x6218c179a0680,18,57),(0x2c3b6f19ad47c,18,59),(0x2a1f5b901a40c,19,60),(0x9ab845ec79178,22,35),(0x18dd74df8a51fc,22,36),(0x84634285a3002,22,46),(0x234947be47a3c,22,53),(0x86a0f71f251a,22,56),(0x11a21c1f3af72,22,57),(0x5ac9c10b520e4,24,34),(0x393339cca775c,24,35),(0xbc0cb40d94c84,24,36),(0x7d48bf3ed39dc,24,46),(0x88717b441b206,24,54),(0xc6595502eed28,24,57),(0xadb996bb94570,24,59),(0x33e7c16ad29dc,28,36),(0x18fab9a01959c,28,54),(0xb1667dea96c8,29,29),(0x3283347f606d0,29,34),(0x31b685d4b9504,29,36),(0x1d74221070a2,29,40),(0x8f4ae5145d150,29,59),(0x10c64e7c50308,32,33),(0x54a9eba2e0bb4,32,54),(0x2206b4fc8ac3a,32,58),(0xffe86de3aaa34,33,36),(0x1847e1c23fbc,33,44),(0x11c8007858cde6,36,58),(0x292060933639a8,36,60),(0x2a106fab93a8,40,52),(0xd712d3059f2be,43,43),(0x3d004264ed547,46,53),(0x12e01b9bf7bfd,46,60),(0x48a1543e517c1,52,54),(0x186f322e58155a,53,53),(0x9133b08c0e70c,53,58),(0x6334b3dc698c5,53,60),(0x58b7427c3c432,54,55),(0x11c248310675f,56,58),(0x9c2c43e66b9ed,58,58),(0x8a69fbb56528e,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t18477 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18477

namespace W113Vega13.C00.N18478
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18478
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18478.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x6eb9d792b6e2,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x25c67d89dd2e,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b02053c053705360a32052e0a2c0421022004111e13]⟩,⟨2,0x8b7828725c84,0x1001010121100,[.raw 2 0x1f7775f 8 0x137020130022404]⟩,⟨2,0x620b8289cfb2,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404013702]⟩,⟨2,0x1ccba35c51e4,0x11012000111,[.raw 2 0x3d77fd5 10 0x1340202040132020c04]⟩,⟨2,0x3b106cd70332,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x33681158ff5a,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0x42d0bb38c71e,0x100102111100,[.raw 2 0x37df55f 23 0x53c053705360a32052e0a2c0421022004111e13012b02]⟩,⟨2,0x7964c558daa6,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12e020c020a06013202]⟩,⟨2,0x6864a27f5532,0x1020110101100,[.raw 2 0x1fd775f 6 0x13a02013002]⟩,⟨2,0x2985506a7d6c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x20121d1b29dc,0x1010010201110,[.raw 2 0x1df7f57 12 0x138020c040135020b020006]⟩,⟨2,0x4c88b3c8948c,0x110101211000,[.raw 2 0x35ddd7f 25 0x143b0f3a053905350f320a250a220620041d2813012e020c04]⟩,⟨2,0x8001d5c7c6c,0x101101210000,[.raw 2 0x375ddff 14 0x135020b04013b013a012e020c08]⟩,⟨2,0x655860e6716,0x101101210001,[.raw 2 0x375ddfd 12 0x135020b0200060138020c04]⟩,⟨2,0xa2bce6dec88a,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224040134020b04]⟩,⟨2,0xeb95003795e,0x100101211000,[.raw 2 0x37ddd7f 10 0x13202012e020c020a06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18478.length) := [(0x33035995a6214,0,0),(0xa5df68a49d98,0,13),(0x35f37a675cc,0,26),(0x1857dfb46d480,0,57),(0x28246583d7b6,0,59),(0x35a370bac55b8,2,36),(0x12bf0f3f4e1464,3,34),(0x3e00467cb0364,3,54),(0x67ac8e7800b16,3,59),(0xa2d614cc6c20,9,60),(0xb08a7aaf17948,12,12),(0x7f33a0ac11a8,12,14),(0x10447eb54b0cc,12,18),(0x3ea162ffe38b8,12,22),(0x322f698d45328,12,26),(0xbdb35764cf44,12,29),(0x36c6a09adaf88,12,33),(0x3fda7dbaa918,12,43),(0x6c580a9c89fc,14,14),(0x6c2a46684232,14,47),(0x202f1db0439e6,14,54),(0x24964ad9b9bca,14,57),(0x1c6c39aaf5dfe,14,60),(0x106f889b0ab24,17,36),(0x152859eb0ca80,17,44),(0x2e7df0acd91e,17,46),(0x245a47ec4fb2,17,47),(0x13f5c013e124e,17,53),(0x1927457e5be60,17,54),(0x46530a4f23da,17,60),(0xa455b55eefc,18,46),(0x292e5c953c8fe,18,57),(0x27ccc57ccfd6,18,59),(0x5ea38b3ade18,22,35),(0x3f180258c3a58,22,36),(0x10f5efff5375a,22,44),(0x21d36cb07b694,22,46),(0x132eefb990034,22,54),(0xd5a9ec555aa2,22,57),(0x1e7901b82700,22,59),(0xf6c0bb44244c,22,60),(0x109bf483ef8c,24,34),(0x395073b6cb4cc,24,35),(0x548e223af7dd4,24,36),(0xd34a49f9f1b6,24,46),(0x33d8220336278,24,57),(0x2812e32fc600,28,54),(0x2812e32fc600,28,60),(0x531e18baafa8,29,29),(0x77cfc3b092fc,29,36),(0xe1ba174a36,29,40),(0x1de5336ea2fe,29,58),(0x66b5a92cf888,29,59),(0x5660e86e7dd8,32,33),(0x147ab9ad9bce4,32,54),(0xb18aa130577c,32,58),(0x11842a6dd6934,32,60),(0x700e8667c00a,33,54),(0x1539d5d6f8aca,33,58),(0x2a33556dc772,33,59),(0x4275d81a03d90,36,58),(0x1de469e6e8b5,44,58),(0xf83711260b8d,48,60),(0x768661f6d138,53,58),(0x41480f52284e8,54,55),(0x1fe3712851779,55,60),(0x1e2edca6b7d6b,56,58),(0x19499336e331a,57,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x38fae95e7d20,![0,3,4,2,4,-2,-1,-1,-2,-2,-3,-1,2]),(0x93cd841c61c4,![1,3,2,-1,-4,0,-2,3,-4,2,3,-2,2])]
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
theorem conclusion : AffineWireTree.Solves t18478 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18478

namespace W113Vega13.C00.N18482
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18482
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18482.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x16d18148a2a,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x8d080b86f6,0x1001010100120,[.raw 2 0x1f777df 17 0x13c013a0139012f020901300224020306]⟩,⟨2,0x121a41e9e76,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0x15f85cb55c0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020132020204]⟩,⟨2,0xfbb53c2d8,0x11012000111,[.raw 2 0x3d77fd5 10 0x1340202040132020c04]⟩,⟨2,0x126496c1fc6,0x1011010200111,[.raw 2 0x1d77fd5 17 0x1e3a1e39052b01290a2216163c0d013202]⟩,⟨2,0x1d6eac90144,0x1001010121100,[.raw 2 0x1f7775f 8 0x137020130022404]⟩,⟨2,0x395c29cacc,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x966d947048,0x1001010200111,[.raw 2 0x1f77fd5 10 0x12e020c040132020a04]⟩,⟨2,0x67feedb7a0,0x110101011021,[.raw 2 0x35ddd7d 17 0x1300224020306013c013a0139012f0209]⟩,⟨2,0x3f1fe6f35a,0x1011010200110,[.raw 2 0x1d77fd7 31 0xa3c0a3a053905380220021d02160214020e0a0c0a0a1417013b0139013206]⟩,⟨2,0x10bf4ef1b7a,0x111001020011,[.raw 2 0x357dff5 8 0x130020137022404]⟩,⟨2,0x16543257f6a,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x2205965ce8,0x1010200111,[.raw 2 0x3f77fd5 10 0x12e020132020c020a06]⟩,⟨2,0xe01e1602e6,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0xf551aa88c,0x1010010201110,[.raw 2 0x1df7f57 14 0x138020c04013b01390135020b08]⟩,⟨2,0x18f0d96d78,0x110101210100,[.raw 2 0x35ddddf 30 0x193c01963a01963919300429012832246e20029311013c013b0139020308]⟩,⟨2,0x2ea6e8076a,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩,⟨2,0xb3289f01ea,0x110101000112,[.raw 2 0x35ddfd7 6 0x13902013b02]⟩,⟨2,0x951178f000,0x110101000211,[.raw 2 0x35ddff5 6 0x13902013702]⟩,⟨2,0x197d3cb6fc,0x110101211001,[.raw 2 0x35ddd7d 19 0x13b01390132020a08013c013a0139012f0209]⟩,⟨2,0x2d7046552ae,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224040134020b04]⟩,⟨2,0xa24bdc7062,0x100101211001,[.raw 2 0x37ddd7d 31 0x13b01390132060a3c0a3a053905380220021d02160214020e0a0c0a0a1417]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18482.length) := [(0x94ba5eafc3c,0,15),(0x1987bbb353ce,3,54),(0x5575d3d0536,3,55),(0x8052422dafe,3,59),(0xc54f21c61d4,9,50),(0x33b41c89f338,9,60),(0x10bd904102b8,10,36),(0x9831cf84e6,10,40),(0x431d64a3a06,10,43),(0x3e7d76b7ea8,12,13),(0x1af47bed424,12,19),(0x79017677308,12,22),(0xf5e7bd51af4,12,26),(0x1ba0ff7bdac,12,29),(0x1134c1697d44,12,33),(0x7de3db526ec,12,58),(0xa4c4add903c,14,36),(0x48c7e94ebe8,14,43),(0x75857f9cbba,14,45),(0xae84971a8e,14,51),(0x611c7a14544,14,54),(0x5299d39b856,14,59),(0x6817941897a,14,60),(0x55e82ee5ec,15,24),(0x91e41150d4,15,33),(0x173c432346a,15,57),(0x1fc299a9040,18,18),(0x321521b794,18,35),(0x332f9654526,18,48),(0xbd5242292,18,58),(0xafbbf7d616,18,59),(0x5f6b9072938,18,60),(0xaa0eb2fed4c,22,45),(0x18413a9946,22,50),(0x14a68bbd01a,22,51),(0x2212d310ee8,22,54),(0x6df7566dd06,22,56),(0x149b2126f4,22,59),(0x529adb69ae6,22,60),(0x3492bcab14,24,32),(0x1801c6df3394,24,36),(0x5a5eab69a,24,50),(0x218684deb76,24,56),(0x25a269e109c,24,58),(0xb2db82531e,24,59),(0x27f44d3cfb4,28,36),(0x6bf9bdc256,28,50),(0x4a5d2f57e1e,28,52),(0x54974e63c6,28,60),(0x512511f6edc,29,36),(0x95f5b60b44,29,43),(0x3c95a152bac,29,59),(0x12482d2436c,32,32),(0x20fa1e49460,32,53),(0x78c394f514c,32,54),(0xafcf8d0cf0,32,57),(0x81dfb9400,33,33),(0x5f0b878c018,33,48),(0x20b74d7f06,33,59),(0x1b71faee9d,42,57),(0x32bb645d00,49,58),(0xb1b80499809,54,55),(0x28fe359161b,57,57),(0xbc41bc73153,58,60),(0xe9cf732cc86,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t18482 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18482

namespace W113Vega13.C00.N18483
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18483
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18483.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x285d5,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,44586,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13502012d020c020306]⟩,⟨2,35561,0x1101210000,[.raw 2 0x3f5ddff 14 0x13502013b01390138020c020b0a]⟩,⟨2,826,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x135020c04012d020304]⟩,⟨2,84041,0x100102111100,[.raw 2 0x37df55f 13 0x13c0132012f012c0209012b02]⟩,⟨2,15096,0x1001010121100,[.raw 2 0x1f7775f 8 0x137020130022404]⟩,⟨2,0x1c603,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,80677,0x11012000011,[.raw 2 0x3d77ff5 15 0x13402013c0132012f012c040c020b]⟩,⟨2,3756,0x1011012000011,[.raw 2 0x1d77ff5 13 0x12b02013c0132012f012c0209]⟩,⟨2,19431,0x11012000111,[.raw 2 0x3d77fd5 10 0x1340202040132020c04]⟩,⟨2,31148,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,17792,0x100101211000,[.raw 2 0x37ddd7f 17 0x132021e3a1e39052b01290a2216163c0d]⟩,⟨2,23087,0x1001010111002,[.raw 2 0x1f7757f 6 0x13b02013902]⟩,⟨2,34961,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224040134020b04]⟩,⟨2,19470,0x1100120111100,[.raw 2 0x17df55f 25 0xa3a19360a320a240421021d041a0218040f040d2315013402]⟩,⟨2,13902,0x111001020011,[.raw 2 0x357dff5 8 0x130020137022404]⟩,⟨2,0x22d6e,0x1000110121100,[.raw 2 0x1fd775f 8 0x137022404013002]⟩,⟨2,12699,0x11010200111,[.raw 2 0x3d77fd5 25 0x53a05390a340a2e0a220220021d0416020f14130132020c04]⟩,⟨2,34354,0x1011010200111,[.raw 2 0x1d77fd5 17 0x1e3a1e39052b01290a2216163c0d013202]⟩,⟨2,60176,0x110101000211,[.raw 2 0x35ddff5 6 0x13902013702]⟩,⟨2,13833,0x110101000112,[.raw 2 0x35ddfd7 6 0x13902013b02]⟩,⟨2,440,0x1101210001,[.raw 2 0x3f5ddfd 14 0x13b01390135060138020c020b06]⟩,⟨2,18609,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩,⟨2,8204,0x1010200111,[.raw 2 0x3f77fd5 10 0x12e020132020c020a06]⟩,⟨2,2483,0x110010201111,[.raw 2 0x35f7f55 14 0x13b01390138020b080135020c04]⟩,⟨2,608,0x1010010201110,[.raw 2 0x1df7f57 14 0x138020c04013b01390135020b08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18483.length) := [(4137,0,0),(8253,0,1),(8195,0,2),(8282,0,3),(8468,0,4),(8231,0,5),(8311,0,6),(8169,0,7),(8376,0,8),(8273,0,9),(8152,0,10),(8475,0,11),(8251,0,12),(0x25115,0,58),(3351,1,1),(8344,1,2),(8121,1,3),(8045,1,4),(9028,1,5),(9182,1,6),(7346,1,7),(8697,1,8),(8322,1,9),(9119,1,10),(7926,1,11),(8235,1,12),(4153,2,2),(8359,2,3),(8567,2,4),(8207,2,5),(8394,2,6),(7926,2,7),(8327,2,8),(8249,2,9),(8187,2,10),(8452,2,11),(8215,2,12),(0x2c76ca,2,54),(4101,3,3),(8052,3,4),(8355,3,5),(8341,3,6),(8287,3,7),(8228,3,8),(8319,3,9),(8518,3,10),(7995,3,11),(8253,3,12),(0x1da64b,3,35),(0x1b0a70,3,54),(0x56df3,3,56),(0xb5622,3,58),(3566,4,4),(8567,4,5),(8153,4,6),(9181,4,7),(7845,4,8),(8420,4,9),(9018,4,10),(7105,4,11),(8291,4,12),(3958,5,5),(7897,5,6),(8483,5,7),(8136,5,8),(8245,5,9),(7783,5,10),(8575,5,11),(8281,5,12),(3873,6,6),(8982,6,7),(7912,6,8),(8292,6,9),(7935,6,10),(8168,6,11),(8263,6,12),(3427,7,7),(9037,7,8),(8193,7,9),(8201,7,10),(9178,7,11),(8249,7,12),(3977,8,8),(8289,8,9),(8330,8,10),(7914,8,11),(8276,8,12),(4125,9,9),(8091,9,10),(8450,9,11),(8303,9,12),(0x174e54,9,36),(0x1182e7,9,50),(3769,10,10),(9063,10,11),(8247,10,12),(0x2b97b2,10,36),(3597,11,11),(8273,11,12),(4164,12,12),(24035,12,18),(0x2f1ad,12,26),(0x50d06,12,45),(0x41013,12,46),(0xcc5b9,12,48),(0x50d07,12,51),(0x32690,12,59),(37199,14,36),(0x2fff6,14,43),(3399,17,50),(0xbba81,22,35),(69121,22,50),(55417,22,54),(0x29f37,22,56),(57142,22,58),(0xaec4d,24,35),(0x5b854,24,36),(8448,24,54),(93251,24,56),(0x1bfd7,29,36),(0x1d3d4,29,48),(0x454e7,29,59),(0x5b624,34,46),(0x287a4,34,47),(41760,34,57),(0x3de00,34,58),(0x2442b,35,49),(0x155d14,36,58),(0x30e6ed,36,60),(538,38,52),(4639,40,52),(78327,43,58),(0x3f51e,47,59),(0x255c1,48,59),(0x5595d,49,54),(5455,49,56),(40321,50,53),(28382,52,54),(0xb5b2f,53,53),(0x6048e,53,54),(0x72683,53,56),(0x57ce7,54,54),(0xc69cb,54,55),(0xe3854,54,56),(0x187b0,54,60),(0x4ed0f,55,59),(0x4d845,56,57),(0x7c2a5,56,60),(38818,57,57),(59792,58,59),(0x2f03f,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(115,![2,-40,3,-7,-20,21,18,-9,5,3,28,-22,0]),(758,![15,-17,-40,-22,-8,-8,-7,26,15,12,4,27,0]),(4658,![1,-1,-1,2,4,-3,-3,1,3,-3,4,-2,0]),(3473,![6,19,8,-5,-31,-4,-17,40,-20,4,10,-29,0]),(1232,![11,-14,-19,40,9,10,-1,7,-24,12,-6,-4,0])]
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
theorem conclusion : AffineWireTree.Solves t18483 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18483

namespace W113Vega13.C00.N18485
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18485
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18485.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x16c6e920afb710,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x6294d9c113f9c,0x1001010121100,[.raw 2 0x1f7775f 8 0x137020130022404]⟩,⟨2,0x4c2865bc1141c,0x11012000011,[.raw 2 0x3d77ff5 10 0x134020132020c020206]⟩,⟨2,0xce6b18a670ac,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0xd023e2ef0341c,0x11021000011,[.raw 2 0x3d7dff5 25 0x134020a3a19360a320a240421021d041a0218040f040d2315]⟩,⟨2,0xf4d38cebbc8,0x1001010200111,[.raw 2 0x1f77fd5 10 0x12e020c040132020a04]⟩,⟨2,0x7019d293c6c,0x1101210000,[.raw 2 0x3f5ddff 12 0x13502013c02240223020b08]⟩,⟨2,0x614533aa4f6ac,0x110101000210,[.raw 2 0x35ddff7 8 0x13b020137020004]⟩,⟨2,0x11e366951757ac,0x110101000120,[.raw 2 0x35ddfdf 8 0x13b020133022204]⟩,⟨2,0xcb2d1c05fb580,0x100102111100,[.raw 2 0x37df55f 8 0x132020204012b02]⟩,⟨2,0x1c8550d71be0c,0x1100102111100,[.raw 2 0x17df55f 10 0x132020c020206013402]⟩,⟨2,0x21dc7cae60940,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x41f3932bd1e4,0x1110010201111,[.raw 2 0x15f7f55 12 0x13c02240223020b08013502]⟩,⟨2,0x181c993bdaa0c,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404013702]⟩,⟨2,0x2bfaf85a393c8,0x1010010201110,[.raw 2 0x1df7f57 12 0x138020c040135020b020006]⟩,⟨2,0xf6dc6cac2a18,0x111001020011,[.raw 2 0x357dff5 8 0x130020137022404]⟩,⟨2,0x23869f40acfec,0x1100120111100,[.raw 2 0x17df55f 25 0xa3a19360a320a240421021d041a0218040f040d2315013402]⟩,⟨2,0x79c73a5b86928,0x1000110121100,[.raw 2 0x1fd775f 8 0x137022404013002]⟩,⟨2,0x5143e54aafca0,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224040134020b04]⟩,⟨2,0x7e1c7bba51500,0x1011010200111,[.raw 2 0x1d77fd5 17 0x1e3a1e39052b01290a2216163c0d013202]⟩,⟨2,0xe5c3f729d64c,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0x25dc0a959dbf8,0x11012000111,[.raw 2 0x3d77fd5 12 0x13c0135012d060132020c04]⟩,⟨2,0x3f14865139780,0x101101210001,[.raw 2 0x375ddfd 12 0x135020b0200060138020c04]⟩,⟨2,0x13b378d46a154,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩,⟨2,0x2c8b3b3424a54,0x10010201110,[.raw 2 0x3df7f57 21 0x13802053a052c052b0a240a22021d0612020e0f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18485.length) := [(0x1525ca194f394,0,40),(0x77b28b7aac1464,3,55),(0x10946c72401608,12,14),(0x2f5196387e96f0,12,26),(0x437ef87154929c,12,47),(0x9b03f4df414ec,12,48),(0xc32e09d8ca138,12,51),(0xdb9b78b840008,13,13),(0x9a620b1e8e0,15,15),(0x33c416d7efd248,15,36),(0x21a8126c46ad78,15,60),(0xd627f6a88aec4,17,54),(0x1f2d333d32f48,18,18),(0x30a8916f6f480,18,50),(0x224613c9545250,22,35),(0xf33b751ffd5c0,23,34),(0x16e30a4982aff8,24,34),(0x160055d9970a50,24,54),(0xcb7a363618418,26,34),(0x14e7101fe87418,26,60),(0x1dd96d92b3adca,28,54),(0x17089af5999882,31,54),(0xb15b580d88050,32,34),(0x920309962252d8,32,36),(0x182825ac21b508,32,50),(0x1611fe581772e8,32,54),(0x1354c04144d89c,32,56),(0x3d7c42b13328d8,33,34),(0x3ce0289c54c25c,34,44),(0x7d4fc3b15172f4,34,45),(0x248076e2900530,34,46),(0x6f1ca9b321244,34,55),(0x12582660411ef3c,34,58),(0x2019d2962c0b94,35,47),(0x9727d93b7a9864,35,49),(0x9a3ef9b03467cc,35,50),(0x596d86dd1f3e2c,35,56),(0x12c610356cfdeb4,35,60),(0x54c404867b84c,36,40),(0x232de2ad521710,36,57),(0xa4f7bbaebad040,36,58),(0x113021cec53ad08,36,59),(0x1cfd648aba97bbc,36,60),(0x11fe1f7659cef,39,54),(0x1c1f1090e7e,40,40),(0x894faee38c33c,43,46),(0x2314528b19194a,43,52),(0x2350b5bf1bface,43,53),(0x178c5bb8542ef2,43,59),(0x35163208ecd53a,45,60),(0x697e0f3dd65eb9,46,54),(0xb9cafe896bac8,47,47),(0xd1171479acdde,47,54),(0x4358cf9453d78e,50,55),(0x564f4da05a364,50,58),(0x10877f6bd5a584,50,60),(0x138b5f865b1c0e,51,58),(0x5729b85f4b8bc2,52,52),(0x26b4d532894f58,52,53),(0x2812b1b83a8fa0,52,54),(0x3880a147c16172,53,53),(0x5bc65ba193e6ac,54,55),(0x16187938cb8db2,56,56),(0x3dfab670d814ae,56,58),(0x67bdbe03fdee5e,56,60),(0x55aef79f9be60,58,60),(0x33be0cb681c7ca,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t18485 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18485

namespace W113Vega13.C00.N18487
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18487
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18487.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x3788f58c120298,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x14483f9007eed6,0x1001010121100,[.raw 2 0x1f7775f 8 0x137020130022404]⟩,⟨2,0x4ddc7b7f74ef0a,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x1b3f95d0af4b44,0x1001010201110,[.raw 2 0x1f77f57 12 0x12f02013d013c0130020a08]⟩,⟨2,0x18745d18ca451a,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404013702]⟩,⟨2,0x23610a76b6403a,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13702240401360134013006]⟩,⟨2,0x3cc40dc5dd8eb0,0x1000110121100,[.raw 2 0x1fd775f 8 0x137022404013002]⟩,⟨2,0xb702920469e38,0x1100102111100,[.raw 2 0x17df55f 29 0x53d053b0537053605330a320a2c0a23042102200411320c2319013402]⟩,⟨2,0x4f4b4ee73f9f4,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13502012d020c020306]⟩,⟨2,0x353dcd2ee9fc4,0x110101000210,[.raw 2 0x35ddff7 10 0x13b02013d0137013006]⟩,⟨2,0x345c49d932c896,0x100102111100,[.raw 2 0x37df55f 25 0x53d053b0a371432052e052d052c0421022004112315012b02]⟩,⟨2,0x9d920fe4acda4,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0xe018d64d27e51,0x11012000011,[.raw 2 0x3d77ff5 29 0x13402053d053b0537053605330a320a2c0a23042102200411320c2319]⟩,⟨2,0x16c69d34e50d02,0x111021000011,[.raw 2 0x357dff5 12 0x13601340130060137022404]⟩,⟨2,0x6574aad1cf21d,0x1011012000011,[.raw 2 0x1d77ff5 25 0x12b02053d053b0a371432052e052d052c0421022004112315]⟩,⟨2,0x603fb97fe1558,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013c02]⟩,⟨2,0x48e2fb1f43eab,0x11012000111,[.raw 2 0x3d77fd5 12 0x13901370134060132020c04]⟩,⟨2,0x5348c3934e606,0x1011010200111,[.raw 2 0x1d77fd5 17 0x1e3a1e39052b01290a2216163c0d013202]⟩,⟨2,0x22dae280b4735f,0x1011012000111,[.raw 2 0x1d77fd5 23 0x53d053b0a3a053405310a2b04210216040e1413013202]⟩,⟨2,0x101cbc070caaf4,0x1010010201110,[.raw 2 0x1df7f57 25 0x138020c04053d0f3c0a3a0a2e052d061d041c021b08122313]⟩,⟨2,0x398c76d16184,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x6f72b2902ed32,0x1011012001111,[.raw 2 0x1d77f55 25 0x53d053b0a37053405310a2b04210216040e14031415013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18487.length) := [(0x43f255ef0e8e6,3,40),(0x2710aa596ebcbac,3,54),(0xd693ed3a683660,9,60),(0x9a9a86e2bd5a1c,12,18),(0xf40704030cecf4,12,26),(0x1999aa370c2f5bc,12,33),(0xc8439d4dc87ca0,12,43),(0x4610ca5a5fe936a,12,48),(0x4248f41b7b5842e,12,58),(0x194edf1db84412,13,48),(0x54c66a63c1ca94,14,34),(0xb7460efe132a,14,40),(0xecebdb891641ec,14,43),(0x211abb1e41a1bc,14,52),(0x10bb0e751d24a7e,14,54),(0x92dcc18e21ccca,14,56),(0x2ec710b9811d62,14,61),(0x4d980be6dff084,15,33),(0xa1ef03ccc4bc0a,15,61),(0x501b0bb8b69840,17,34),(0xe9226b3a8df02,17,60),(0x598afc3841a6ac,17,61),(0x8be2d5944e93c,18,18),(0xf79a798676268,18,35),(0x9f9b522bad4d2,21,61),(0x4cc81b788c6c4,22,43),(0x6c20edd6651c28,22,47),(0x96430d00513984,22,50),(0x2cda0793e412e4,22,54),(0xbda5a746d6c4f4,22,56),(0x6430255b71f010,22,60),(0x99b3adea928074,22,61),(0x264c211c21147a,24,47),(0x41ab9a1920e7f2,24,52),(0x2e3c2eb48db326,24,53),(0x12fb094ba9f81e,24,56),(0x151efc884a08694,24,60),(0x4e33c252584326,24,61),(0x55f8834e4e3368,28,60),(0x1f9493acaa5f2,29,43),(0xa39519e45a9f92,29,60),(0xd84749da8b4b9e,32,50),(0x59b9d0db9f2c2e,32,56),(0x56828169db089e,32,59),(0x9acd1beceffb2a,32,61),(0x184b08d68dfc60,33,33),(0x65d2bfb7e53956,33,61),(0x17e98b3b92dd63a,34,55),(0x32c90ab274a0d98,34,59),(0xc61aa6ead5e0f4,36,58),(0x4796f8f2f5018f,47,58),(0x72c7b1122882c,50,55),(0x43fb59373311d2,53,59),(0x2387e2f759a98fb,54,55),(0x5e484fe1ca594a,55,56),(0x24b00455bea6bc,55,61),(0x70181e94efa813,56,58),(0x5d74aba230523,56,59),(0xfb8cdb806cb99a,56,61),(0x140b9680b7f0963,58,61),(0x18c1dff1e66624b,59,59),(0x48365a9b202d16,59,60),(0x113d63f370e0e0a,59,61),(0x7ae76ce197db36,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x802c50431f14,![40,-19,-32,-3,18,28,-4,-8,-12,20,-15,-4,-16]),(0x362d23bfebf348,![1,-1,-3,-1,1,-1,-2,2,3,0,4,-2,-1])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t18487 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18487

namespace W113Vega13.C00.N18489
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18489
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18489.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x40a5b3fb2,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0xc014b456,0x110101011020,[.raw 2 0x35ddd7f 12 0x13d0224020306012e020c04]⟩,⟨2,0x1468ff584,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xa04449e,0x110101000210,[.raw 2 0x35ddff7 8 0x13b020137020004]⟩,⟨2,0x1884fd4ce,0x110101000211,[.raw 2 0x35ddff5 6 0x13902013702]⟩,⟨2,0x2048e2436,0x110101000120,[.raw 2 0x35ddfdf 8 0x13b020133022204]⟩,⟨2,0x5bc59d32,0x1001010121100,[.raw 2 0x1f7775f 8 0x137020130022404]⟩,⟨2,0x35ca5788,0x1100102111100,[.raw 2 0x17df55f 12 0x13901370132020c08013402]⟩,⟨2,0x176306ba0,0x100102111100,[.raw 2 0x37df55f 10 0x1390137013206012b02]⟩,⟨2,0x104cf5f9a,0x11021000011,[.raw 2 0x3d7dff5 19 0x13402053c0a360221021a0218020f020d0f0f]⟩,⟨2,0x1d38b056c,0x11012000011,[.raw 2 0x3d77ff5 12 0x13402013901370132020c08]⟩,⟨2,0x9ac1951c,0x101101210001,[.raw 2 0x375ddfd 25 0x53e0a3c053a05391e2e0f2c01280a1d0c1237130138020c04]⟩,⟨2,0x10f763dbe,0x1011010201110,[.raw 2 0x1d77f57 32 0x53e233d143823370533053101271c1604150c1408101e0c018219013c020004]⟩,⟨2,0x9247940c,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x135020c04012d020304]⟩,⟨2,0xd6124992,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x17aef5308,0x1000110121100,[.raw 2 0x1fd775f 8 0x137022404013002]⟩,⟨2,0xce08d34,0x11012000111,[.raw 2 0x3d77fd5 12 0x13901370134060132020c04]⟩,⟨2,0x367d9ace,0x1011010200110,[.raw 2 0x1d77fd7 23 0x53d0a3b0f3a05350a2b0a220616041019110132020004]⟩,⟨2,0x15985874e,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13702240401360134013006]⟩,⟨2,0xb46a2ccc,0x1100120111100,[.raw 2 0x17df55f 19 0x53c0a360221021a0218020f020d0f0f013402]⟩,⟨2,0xf59ace38,0x111001020011,[.raw 2 0x357dff5 8 0x130020137022404]⟩,⟨2,0x7cbd4e7e,0x1011010200111,[.raw 2 0x1d77fd5 17 0x1e3a1e39052b01290a2216163c0d013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18489.length) := [(0x2acee5058,0,14),(0x1a13c58604,0,57),(0x263b7a491c,3,35),(0x3c65250764,3,55),(0x571ba754,3,58),(0x2d4491a3f4,3,62),(0x12c85d087e,9,60),(0x87b1c55c4,12,12),(0x714532530,12,17),(0x11d881d974,12,22),(0x2539e18bc,12,24),(0x701297d4c,12,26),(0x1a806516bc,12,47),(0xd05f57500,12,49),(0x5d4d35674,12,57),(0x485dccf1a,12,59),(0x21bf98c20,13,13),(0x4764faff4,14,36),(0xbe46ad14,18,18),(0xc535f14c8,18,35),(0xefc9c3b4,18,50),(0x45314545e,18,60),(0x253c84648,22,22),(0x573fc0c88,22,53),(0x5d3d8720e,22,54),(0xe37c0fb44,22,56),(0xa63525c7a,22,60),(0x329ed903c,24,34),(0x387ccc394,24,54),(0x219547c0a,24,56),(0xe4411ca54,24,60),(0x3d8c99d26,28,54),(0x207c1a878,29,36),(0x303014e6e,31,54),(0x3f95d3890,33,34),(0x26daf37158,34,36),(0x36196d61a,34,46),(0x136374ff56,34,51),(0x2200421c2a,34,58),(0x57d426fe4,34,59),(0x16c50bd570,34,62),(0x125d1b1ec,36,40),(0xf64fa290e,36,58),(0x6fb0b23b10,36,62),(0x4a72b2518,43,59),(0x125f3df2fe,46,54),(0x20e7ab79,47,54),(0x158da1c901,52,52),(0x744a5d73c,52,53),(0x9142e8764,52,54),(0x5c1673b5f,53,53),(0x537465956,53,60),(0x5bd89866e,54,54),(0x6f8a8fd28,54,55),(0x73133853c,54,56),(0x3b7316b99,54,61),(0x8e22d9598,54,62),(0x2f97af570,56,58),(0x638ad7f71,56,59),(0x48c6f2a1c,57,57),(0x9184ad16d,59,59),(0x147fcd7f83,59,60),(0x382a9d019,61,61)]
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
theorem conclusion : AffineWireTree.Solves t18489 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18489

namespace W113Vega13.C00.N18490
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18490
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18490.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1792f9502748c6e8,0x1001010100120,[.raw 2 0x1f777df 17 0x13e013b013a012f020901300224020306]⟩,⟨2,0x8e815cbdea0b188,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x27ea3cfd5a36b6e0,0x1001010121100,[.raw 2 0x1f7775f 8 0x137020130022404]⟩,⟨2,0x2ae40ca429bdb2f4,0x1001010200110,[.raw 2 0x1f77fd7 17 0x13e013b013a012f02090132020a020006]⟩,⟨2,0xff77fa2391786fc,0x1001010200111,[.raw 2 0x1f77fd5 10 0x12e020c040132020a04]⟩,⟨2,0x15cff565a2f59458,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x207d7813edecf81c,0x110101000120,[.raw 2 0x35ddfdf 8 0x13b020133022204]⟩,⟨2,0x3df4f4ee1cc3eac6,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x16659fa53f45747e,0x110101011021,[.raw 2 0x35ddd7d 17 0x1300224020306013e013b013a012f0209]⟩,⟨2,0x1e303a01e5156a98,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201390137013206]⟩,⟨2,0xb0de026bb130d9c,0x1102111000,[.raw 2 0x3f5f57f 10 0x135020304012d020c04]⟩,⟨2,0x12c35683164c337c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x13c2159bc209867c,0x11012000111,[.raw 2 0x3d77fd5 12 0x13901370134060132020c04]⟩,⟨2,0x13d091b85abb1d08,0x100102111100,[.raw 2 0x37df55f 10 0x1390137013206012b02]⟩,⟨2,0x6287d07afc151bc0,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13702240401360134013006]⟩,⟨2,0x27fc224cb152216c,0x111001020011,[.raw 2 0x357dff5 8 0x130020137022404]⟩,⟨2,0x48c9753fd4d6808,0x1011010200110,[.raw 2 0x1d77fd7 25 0x53e053d0a3b0a3a0535052b06160210020f14130132020004]⟩,⟨2,0x32aef611d0898520,0x1011010200111,[.raw 2 0x1d77fd5 17 0x53e1e3a1e39012916160a0a3c0d013202]⟩,⟨2,0x7272fe72b01b12c,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18490.length) := [(0xa9159408d3b03ea0,0,13),(0x19659cbd35e3261a0,0,15),(0xe2ac3e2ac9820458,0,33),(0xb4c5ac8ac05d6fc,0,40),(0x3688fa1f59b08dbc,3,14),(0x167cc8df0d7bd6f10,3,22),(0x4fb4e093df03216,3,38),(0x96284d81ee0d7ce,3,40),(0x1357be87ae01dc4be,3,54),(0x934afe85a0fa6fa6,3,58),(0x202583216358f1234,9,62),(0x78c864ad09581af18,10,36),(0x6000ce4b9b5f044,10,40),(0xa3378e7e8b24b120,12,14),(0xba1fcc6ad7fb318,12,15),(0x16436eee119620720,12,18),(0x2c59444b38b99a04,12,26),(0x105cd57302b10238c,12,33),(0x12e86b91b00b46d8,12,40),(0x4d29aaaf160d5370c,12,48),(0x3708824f81ef57d3c,12,55),(0xd2a9fca5e3c54e2a,12,58),(0xb2038c0e515728c0,14,43),(0x5e3963077a94c704,14,45),(0xac328daafa974f34,14,54),(0x1067f0fecaeeee798,14,56),(0x11c94fdc9ca7528be,14,62),(0x370da4ef06ab2f00,15,33),(0x5d0fe6356bfd98c,18,49),(0x420f44b29a5da0c4,18,50),(0x2b2d563f49f6464a,18,56),(0xe4ca2a6275e3f862,18,60),(0xb6dfb62ad2ff9ac,18,61),(0x72b25550786eae72,18,62),(0xba32c93fdb636eca,22,50),(0x5d0fe6356bfd98c,22,51),(0x916cff7c25a9c42e,22,56),(0x1255c42f3e50467d2,22,62),(0x234c926b5ef2dc280,24,36),(0x483d8f29a50c30,24,40),(0xea2967b372f09f0,24,43),(0xf03809bab39d19bc,24,50),(0x41dc9b0f1e509ec,24,55),(0x22b95f5167a45850,24,56),(0xc82f7dcc2afcc6ac,24,60),(0x67190e418e22ce88,28,36),(0x1acbb61c9c8ca28,28,43),(0x257491685d554664,28,52),(0x503ea0bae54a2610,29,36),(0x2e4bce65bfcfac0c,29,43),(0x63dcf9d4587de094,29,52),(0x8ef8b982499d720,32,32),(0x27214cca271e108c,32,54),(0xb8745991150edf8,33,54),(0x20d479c12dc06ec58,35,59),(0x81782b91a71038e,40,55),(0x7b0bd0fa477af118,53,61),(0x1b7aa7b4ddd4022c0,54,55),(0x1a19e7f122c2a29c6,54,59),(0x64ffd4be9664f81e,54,61),(0xb2d6003ce2754d9e,55,55),(0xa6652b782e3b989e,56,58),(0x7b2f5281f0a57aa2,56,59),(0x1bc28dbb6bbc0e697,58,62),(0x134a553f685d4f288,59,59),(0x3e535b6522c11848,59,60),(0x50377322e9cfa461,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3118d253bca0d0f8,![1,0,-4,1,1,-1,2,0,-3,4,-1,2,0]),(0x400578ca9dee534c,![1,4,0,0,2,-3,0,-2,0,1,-2,0,3]),(0x8ad0448a9a5450,![1,2,35,0,-23,9,-33,36,-5,1,-9,-33,40])]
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
theorem conclusion : AffineWireTree.Solves t18490 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18490

namespace W113Vega13.C00.N18492
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18492
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18492.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x56f2e85c2d6420380,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x26b4f7e66e8439932,0x11021000011,[.raw 2 0x3d7dff5 8 0x134020136020404]⟩,⟨2,0x12332499db9c467d0,0x11012000011,[.raw 2 0x3d77ff5 10 0x13402012c020c020306]⟩,⟨2,0x2f4a6f96bed5eb90,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x81d39d61db5fb3476,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x8e3ad9a6b6946488,0x110101210001,[.raw 2 0x35dddfd 37 0x8b33b193a02de38193502de3205d52e0c29032832233222019620141d6e1c08b31b012f02]⟩,⟨2,0x36ecdf8786e97da44,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x4d7af0b9d0730a858,0x110101000211,[.raw 2 0x35ddff5 6 0x13902013702]⟩,⟨2,0x2d7191983c3601bd6,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x384659b3cf850fcf4,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13502012d020c020306]⟩,⟨2,0x4d619f84bfbe64848,0x1001010121100,[.raw 2 0x1f7775f 8 0x137020130022404]⟩,⟨2,0x252cfde24737f2bc,0x1001010111200,[.raw 2 0x1f7757f 6 0x13702013902]⟩,⟨2,0x7d157e4ffcfe4240,0x110101001012,[.raw 2 0x35ddf77 10 0x13a02013b0137012e06]⟩,⟨2,0x101490e5eb5885e6,0x111021000011,[.raw 2 0x357dff5 10 0x134020b040137022404]⟩,⟨2,0x1411fc9070c042304,0x1000110121100,[.raw 2 0x1fd775f 8 0x137022404013002]⟩,⟨2,0x3f0b1d1736fb2c4d0,0x111001020011,[.raw 2 0x357dff5 8 0x130020137022404]⟩,⟨2,0x668d67fe055bdf1ca,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224040134020b04]⟩,⟨2,0x3d9fd4cd6f9031202,0x110101211000,[.raw 2 0x35ddd7f 34 0x4b3b193a7d387d323231323003280127012632221e20141d0a0f02931b012e020c04]⟩,⟨2,0x16d937f59d0774d44,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c040135020304]⟩,⟨2,0x7928b13b6b60cef4,0x1110012001111,[.raw 2 0x15f7f55 10 0x12d020c020306013502]⟩,⟨2,0x445f3d1d47e38476,0x1010010201111,[.raw 2 0x1df7f55 12 0x138020c0200060135020b04]⟩,⟨2,0x1ab36c9578030b4f6,0x1110010201111,[.raw 2 0x15f7f55 25 0xa3b053a05380536052d0a23041a04160210140b1415013502]⟩,⟨2,0x1753f197652cbeb0e,0x1101210001,[.raw 2 0x3f5ddfd 12 0x1350200040138020c020b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18492.length) := [(0x17b4fd738d263f0c0,11,26),(0x8b87da2bd518a590e,13,48),(0xa58c2eb53106dc792,13,58),(0x25e0f0143166ae5b8,14,35),(0xc4421170b3e4d05ea,14,43),(0xc7390da35b93765f2,14,47),(0x603d4bbfc51f0cdfe,14,57),(0xa23ea0aad2c6f936a,14,58),(0x218580d92f3ac4c40,15,24),(0x7fba4ba518603101c,17,50),(0x1a8e7f38cf022fba5c,18,35),(0x5c7721e5fee8d4f68,18,48),(0x6fcdbb52dbeda5810,19,48),(0x2caba1949776a1402,22,45),(0x78f9eb7942bd8c71c,22,46),(0x12284a180c75ad3838,22,50),(0x1e1cbbe5787d1d0b6,22,54),(0x66720b277d65ba7c8,22,56),(0x130083612389eab38,22,58),(0xdfa59365a1123ceb0,23,59),(0x15ce73469dab1be38,24,24),(0xd4e67a2a54e710224,24,36),(0x492d25f27448a2756,24,44),(0x17463c8997a37d52e,24,46),(0x19ccf2233cca017df6,24,50),(0x73ff915115b7edc10,24,59),(0x3fe45974da0eb1bd4,26,26),(0x4e8e969a3a144f720,26,34),(0xb6674f0ccaa4bc5b4,26,54),(0x1bebf8110adaf91d2,26,55),(0x14810bcca2ebc7690,27,56),(0x1a8cdb9f0dc4abd08,27,59),(0x4fec31fe3f7354ed8,28,50),(0x214b3b2a450d8629e,28,54),(0xeb9885dc4dac3a594,28,56),(0x1c6af4c8f62e7addf2,29,50),(0xe7bac86884fe57150,29,59),(0xd282e95ab9f153634,32,54),(0x6ea18f61ad9e58e2e,32,56),(0xda179947241b74772,32,57),(0xc93b33ab5da62e986,32,58),(0x1970a4eaca79998c4,33,34),(0x173c841b20f68a6236,33,50),(0x4d955a78a661c65ee,33,54),(0x1c78f3cfc50e930ee6,33,59),(0x35e4a72410490f1b,38,46),(0x82968298c95eefc8,38,52),(0x228dffda03405da84,38,54),(0xbc27d7e06e6ab7a5,38,56),(0x13513d1046a9bedb,38,58),(0xc65b27d74a5ac6f4,38,59),(0xc33aecf90f37f56,39,53),(0x70c71d9430274d9e,39,56),(0x1abacd9edeacba78,39,57),(0x30f19937365dee4b,39,58),(0xd2b80b565094363d,40,52),(0x81d5d03c3342bd0e,40,54),(0x24bdea67a56a6ef5,40,58),(0x7ebbbe3712be51f5,40,59),(0x320ea52036374457,41,55),(0xfbf7b86ff338c8ca,41,59),(0x3eb42ea3c25afc72,42,53),(0x3a5a2ca9c64d6e6b2,47,47),(0x1178ef83f0956cc25c,52,52),(0x33da33bb228f3608c7,53,53),(0x10b9fb85d47ce591aa,54,55),(0x90dac74e0a8db4dca,56,57),(0xd61117d7b21286092,56,58),(0x1481246687ea8254ff,57,57)]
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
theorem conclusion : AffineWireTree.Solves t18492 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18492

namespace W113Vega13.C00.N18494
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18494
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18494.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xa443bb8ee0a198829c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224040134020b04]⟩,⟨2,0x8cd0cd2a0f7cab13dc,0x11021000011,[.raw 2 0x3d7dff5 8 0x134020136020404]⟩,⟨2,0x9f4a8d34434da32e38,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x58192aa2010b8c4906,0x1000110121100,[.raw 2 0x1fd775f 8 0x137022404013002]⟩,⟨2,0x5b06f30f035c29334,0x1001010121100,[.raw 2 0x1f7775f 8 0x137020130022404]⟩,⟨2,0x13422a9c8c0c79483c,0x1001010111200,[.raw 2 0x1f7757f 6 0x13702013902]⟩,⟨2,0x302e9bad68c17a8fe,0x1100102111100,[.raw 2 0x17df55f 27 0x53c0538053605330a32052d0a2c022102200611320c2317013402]⟩,⟨2,0x70109ea237469b932c,0x111001020011,[.raw 2 0x357dff5 8 0x130020137022404]⟩,⟨2,0x6dc6e8317cfdbc74b8,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xad874962476f8c522,0x1200110101100,[.raw 2 0x1fd775f 6 0x13602013002]⟩,⟨2,0x31f763f58849adc6a4,0x211001010011,[.raw 2 0x3d7ddf5 6 0x13002013602]⟩,⟨2,0xce23e198dfa71f4aa,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x135020c04012d020304]⟩,⟨2,0x5b13405a7c247f616,0x110012001111,[.raw 2 0x35f7f55 10 0x12d0203040135020c04]⟩,⟨2,0x37d74f1419e3f37474,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c040135020304]⟩,⟨2,0xe9a69f68834d3755c,0x1110010201111,[.raw 2 0x15f7f55 25 0xa3c053a05380536052d0a2304160210040d140b1415013502]⟩,⟨2,0x354d92f403939b6e9a,0x1110012001111,[.raw 2 0x15f7f55 10 0x12d020c020306013502]⟩,⟨2,0x22f39035df7db72ece,0x110101000211,[.raw 2 0x35ddff5 6 0x13902013702]⟩,⟨2,0x97961579e8f1d15906,0x100102111100,[.raw 2 0x37df55f 25 0x53c053b05370f32052d0a2c02210220021f04112315012b02]⟩,⟨2,0x1e307fa57f4e50d224,0x101101210001,[.raw 2 0x375ddfd 12 0x135020b0200060138020c04]⟩,⟨2,0x23ce3a1cc92243ba88,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩,⟨2,0xb670539eaee822e46,0x1010010201110,[.raw 2 0x1df7f57 12 0x138020c040135020b020006]⟩,⟨2,0x14b2e97337d3b1663a,0x100101211000,[.raw 2 0x37ddd7f 21 0x13202053c0538052b1422021d02180215040e0f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18494.length) := [(0x22226cbdf98dc064198,12,14),(0x5354d6ddc38a323da4,12,18),(0x6024109f403a605852,12,48),(0x4361474f7cbe51d9f8,13,13),(0x3b5b484da1c0fff9fe,13,48),(0x5afb179c63fb14e268,13,58),(0x1230a8692022b56722c,14,35),(0x77e063e3c398960676,14,43),(0x161e881ab3a13e4f168,14,47),(0x1941314b2936fca5a4,14,56),(0x36829e69958dfb1524,14,58),(0x1d666807f601ed7e8dc,15,36),(0x8d4e765f4488779272,15,60),(0x22cf00e086d1411b00,17,35),(0xed6cf107ab8b418e00,17,50),(0x3a0b388cfa15be2d90,19,48),(0x1e3a80c2ee775ca19ec,22,35),(0x1896bf0339f04713aaa,22,50),(0x5d1a2a607016d99198,22,56),(0xdc0015281df5bf8808,22,59),(0x100deb24cb21b25f114,24,34),(0x934bdf08b5812d398c,24,36),(0x9d872ea1c47fea7c0,24,44),(0x4bcfae1ad688c0b942,25,58),(0xd843744e51ce90823e,26,54),(0x7f3af0551db633035a,26,58),(0x280dd133cf06175fd94,26,60),(0x5f79de412d107d1726,27,56),(0x8c6f10ebb454126654,28,50),(0x54ffd0865f5f7da07c,28,60),(0x3635631391cf38c4e4,29,29),(0x2b5e54f93e0e27e20ae,29,50),(0x61fe7dceb14578253c,30,60),(0x19a21cb57f68998d00e,31,54),(0x98a48b1df6a5a38d6,31,56),(0x197256e1cd82fc75ec0,32,54),(0xe8f6bf97b8dd502f4e,32,56),(0x1996f2424a83051506,32,57),(0x2383a42a9bc4268d706,32,58),(0xc769f5492a5c347ffa,33,54),(0xa968cb642e002ef84,33,58),(0x1cd512c6438b5805f2c,34,59),(0x10e6f93ca824baea74,35,39),(0x71ba2147368d3858da,35,58),(0xbd07d20f6e59f297c,36,38),(0x10e374521c5157994e,38,45),(0x15f92ef9ef32521a21,38,56),(0x2eba328c810e0f61fa,38,60),(0x3d67dbf211bb2f27f,39,57),(0x2a83a0a3e00dcc97c,39,59),(0x14c2aa2f3a9e15198b,40,45),(0x95db3024ecc06e9bf,40,52),(0x1891644b4569d8055,40,60),(0x1f61b6aa3721ed8187,41,60),(0xea882fcf325ed8af6,42,59),(0x313bf2e5031283f47d5,43,52),(0x39540c853564ebc2c5,45,54),(0xd19c387d611d761856,45,58),(0xc65df1881ab9c2408,46,54),(0x1bf91d667d22c4e9ba4,47,59),(0x9eb6daef01d2b758b,48,50),(0x16f055969eed2690173,48,51),(0x63378af08f4e03615b1,50,55),(0x1c90426ac8f95908ff,50,60),(0x24945f37de29cce9ba,52,52),(0x6f8ae97da2f2421520,52,56),(0x45e68a38f58d8a181ad,53,53),(0xca01806de0b6b46341,53,57),(0x5cd0d2a91b363673db7,54,55),(0x4bbd31550113fae7b9b,57,57)]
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
theorem conclusion : AffineWireTree.Solves t18494 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18494

namespace W113Vega13.C00.N18496
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18496
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18496.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x2467f1816cfb28afe74a2a,0x11012000011,[.raw 2 0x3d77ff5 12 0x13402013901370132020c08]⟩,⟨2,0x1d21926808e66a61591c80,0x11021000011,[.raw 2 0x3d7dff5 23 0x13402053d05370f3605320a240221021a0218040d1413]⟩,⟨2,0x4f5ca95cac4937caced9d6,0x110101000211,[.raw 2 0x35ddff5 6 0x13902013702]⟩,⟨2,0x343fe2aed2f8085da84958,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404013702]⟩,⟨2,0x9446c56976a58dbf6f372,0x120100111100,[.raw 2 0x37df55f 10 0x13d013a013706012b02]⟩,⟨2,0x95730370fae103dd75800,0x1001010121100,[.raw 2 0x1f7775f 8 0x137020130022404]⟩,⟨2,0x20f312214641a82c2f2b6,0x1001010111200,[.raw 2 0x1f7757f 6 0x13702013902]⟩,⟨2,0x481e23ebf028877cd2db48,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1c2fad044f975cd1e02ac8,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x10a353692d413be4aee9ac,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b02013d013a013706]⟩,⟨2,0x9fa74043437063f1ebbf4,0x1010200111,[.raw 2 0x3f77fd5 10 0x12e020132020c020a06]⟩,⟨2,0x225683f84cefdf75e473ee,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201390137013206]⟩,⟨2,0x2e5728c1f0ce6dc63bb738,0x100102111100,[.raw 2 0x37df55f 10 0x1390137013206012b02]⟩,⟨2,0xcaa45ac7163db360718c2,0x110100211100,[.raw 2 0x35dfd5f 16 0x13d013a0137060132012e012b020c08]⟩,⟨2,0x1178940dc7872f92a80e30,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13502013a0137012d020c08]⟩,⟨2,0x29b81ef27dc625bdc335ec,0x111001020011,[.raw 2 0x357dff5 8 0x130020137022404]⟩,⟨2,0x5f837c1e584f0353343bcc,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13702240401360134013006]⟩,⟨2,0xddfc09d42fd2d31240c62,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x6c6558bf2468c06efde8a,0x1011010200110,[.raw 2 0x1d77fd7 12 0x13d012f012b060132020004]⟩,⟨2,0x23c30784d1828456324272,0x1110012001111,[.raw 2 0x15f7f55 12 0x13a0137012d020c08013502]⟩,⟨2,0x41f8035dfd357346e6b036,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18496.length) := [(0x317ccec3c4afd9836508d0,0,15),(0x458d172c5b2a63ef5aa,0,38),(0xa9712c608054f0da1ba3a,0,39),(0x37b8c6b717991724d5b65a,0,43),(0x9a101b0b3e2bea6a3dbc08,0,56),(0x13ed76b7499eeb30ba41878,12,13),(0xc2e6cf0d1208ab1a2d32bc,12,18),(0x1c6f3282d1e7dd8d5e6e14,12,25),(0x24d754450b68f44530297d4,12,33),(0x763307b468536a1e57e82,12,40),(0xf63f32b42b1223b999386,13,58),(0x5ae18420cea5fac106c54,14,36),(0x99a92f6e2fc12ede357c2e,14,45),(0x234695b1736454c4dec87a,14,46),(0x4ae7abc982a30bba81612,14,52),(0x1b41cc26dc024105d68dfe,14,56),(0x15ff0444a0684382b06a504,14,58),(0xa24b2f5abbe0b1aaa9eabe,15,58),(0x19c1aabb004d69ae49f470,17,50),(0x1043b1cd6c41e20731a5dc,19,48),(0x69455ea8ddbc21394cd4ca,22,45),(0x75f441df752939736668c8,22,50),(0xbd31d784e6ca5ca006d50c,22,54),(0x9b7ff322df94cc28b411fe,22,56),(0x41b0f2f60a5009cc59e776,23,61),(0x3fdebf16037d72b940beec,24,36),(0x122dac29d59c3e9ae9ea,24,40),(0xac7d8a17cef42b27f9b852,24,50),(0x9899dc9813d37533b344bc,24,54),(0x286cecc15d3c529f89fcb4,24,61),(0x8650ccb5934fa1c75a6c2a,25,48),(0xa18037e4b99a2f5b7f1684,28,50),(0x2309e1f162925f1aa0aa78,28,56),(0x754e3671d2eaba4c74f5ce,29,50),(0x259d72e171cbdcdcc354fc,31,52),(0x4fceb71af4187d53611d9a,31,58),(0x82ae489ab236ff264da94a,31,61),(0x5761e9746584500d1086c,32,32),(0x47ac6a16fb2340a611e5ac,32,36),(0x74c0dfd64726ca51ca3e4,32,53),(0x2ae4497790272e34749354,32,54),(0x1c7e3956ce63c97e9efacce,32,58),(0xafa27cccff61e76be39f86,32,61),(0x17800f381d93d031e9c064,33,34),(0x420f47ab96be32f9167fb8,33,35),(0xcf30c0af57fa9b90000250,33,36),(0x8e16dfb864133320107ac2,33,50),(0xc5a4847968a3ec1872604,33,53),(0x5998bde4577b8eaf5a9a56,33,54),(0xa651498800aa3a7b11f2e,33,61),(0x1531d8d2fb724c55177e374,34,55),(0x3626292471178effdc17a,38,58),(0x7421ae62631a44f18a8d6,40,43),(0x5c2d19df5a4508c51563b,40,58),(0x118d2b3205f5edf7528b0b3,44,61),(0x1b5eaad8ad3860ca1ce9bd6,45,58),(0x747041c60983c8d9fcaf0a,47,48),(0x3db02ee899f9ed95ed596f,48,48),(0x2372009c4bd1f8ad1c3c66,50,55),(0x2e6bdb42c5770329c6c179,50,61),(0x64188e65c686ea1f87c333,52,52),(0xf5791e62d3e50bc593785b,53,53),(0x447670e1d937c9fe941869d,54,55),(0x4562390c18c7c9d32fabc4,55,56),(0x6894610dcbf562deafcffd,55,59),(0x31c5310e153e9265f6283c,56,61),(0xfa0d7855da8cceafa7d88c,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x98c246a32685d6831f7c,![40,4,-30,-13,-12,13,-5,4,12,9,-7,-37,0]),(0x99bf71b567fd86122098,![12,-17,-18,9,40,-27,-20,29,1,-9,22,9,0]),(0x3e14fdd814ceba9e755ffc,![4,2,0,4,2,1,-2,-2,-2,1,-3,0,0])]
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
theorem conclusion : AffineWireTree.Solves t18496 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18496

namespace W113Vega13.C00.N18499
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18499
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18499.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x54b9ff9fdaf2e93d6,0x110101000211,[.raw 2 0x35ddff5 6 0x13902013702]⟩,⟨2,0x19d19debc79a2595e,0x111021000011,[.raw 2 0x357dff5 27 0xf3f143c053a05360a340f2e0a220212040e040d28150137022404]⟩,⟨2,0x25d7bd0bed4f1809c,0x11012000011,[.raw 2 0x3d77ff5 23 0x13402053d053605320a2c02210420021a0211280c1913]⟩,⟨2,0xb69efcf0acf0b1da,0x1001010100112,[.raw 2 0x1f777d7 8 0x12e020c04013f02]⟩,⟨2,0x32d93623d9fac086a,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b02053d053705360a32052e0a2c0421042002111e13]⟩,⟨2,0x6918b8ec900f43932,0x11021000011,[.raw 2 0x3d7dff5 8 0x134020136020404]⟩,⟨2,0x2cb56046facaf32cc,0x110101011002,[.raw 2 0x35ddd7f 8 0x13f02012e020c04]⟩,⟨2,0x56c13e38f9b810386,0x1001010121100,[.raw 2 0x1f7775f 8 0x137020130022404]⟩,⟨2,0x7c7c9feed23ed8a2c,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x38b7368b78b0af448,0x110101211000,[.raw 2 0x35ddd7f 30 0x3c3f233e19383c321931193001290128462222200a1001aa17012e020c04]⟩,⟨2,0x24563b655956f8b88,0x111001020011,[.raw 2 0x357dff5 8 0x130020137022404]⟩,⟨2,0x37db4f083b04c6a20,0x100102111100,[.raw 2 0x37df55f 23 0x53d053705360a32052e0a2c0421042002111e13012b02]⟩,⟨2,0x2defff484dcd832c,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404013702]⟩,⟨2,0x2a92298481ba81c3a,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x9ca57fc7620195ea,0x110102000111,[.raw 2 0x35dffd5 27 0x139020a3f233e1e3d4137053605351e3201280a230a200c195f17]⟩,⟨2,0xdf6d6bec13c797fa,0x11010200111,[.raw 2 0x3d77fd5 10 0x12e020a040132020c04]⟩,⟨2,0x6a0ed0dd57de8468,0x120101011001,[.raw 2 0x37ddd7d 12 0x13f02013e01390137022208]⟩,⟨2,0x458b6d6658eab665c,0x1000120111100,[.raw 2 0x1fdf55f 27 0x1370224040f3f143c053a05360a340f2e0a220212040e040d2815]⟩,⟨2,0x45b2ce77ad64d404a,0x1000110121100,[.raw 2 0x1fd775f 8 0x137022404013002]⟩,⟨2,0x1eeabf9440af5a97c,0x1110012001111,[.raw 2 0x15f7f55 25 0x53f0a3d05380536052d0a230421020f040e140c1415013502]⟩,⟨2,0x13f0d04ba3583cd18,0x10010201110,[.raw 2 0x3df7f57 25 0x1380205360a35052c0a22021d0412020e020d140c14001415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18499.length) := [(0x7eff383fac12fd688,0,25),(0x33e846c2daf27a40c,12,19),(0x1117f35db8c8c3cd00,12,25),(0x1bcac3f560506d5510,12,33),(0x61dadbb64c108aaf4,13,34),(0x138324bf69277a5a48,14,35),(0x36980492d17dd88c4,14,36),(0x1f62797799b9f79c,14,46),(0x1493233b6756a4452,14,54),(0x9d6417613fdd6a1c,14,57),(0x2115c1c6aa87b35e2,14,58),(0xeed32523b5fe0ce9e,14,61),(0x6fa4c7297be2367be,14,62),(0x1496a85319e7ff0a8,16,63),(0x3e400baab3e133c9c,17,44),(0x68c43f60a71da2968,17,50),(0x42b780c25bd25934c,18,35),(0x72d9ceb49aa04f50,18,45),(0x139a59ebf957f66794,19,48),(0x1ca4d4e941f6822adc,22,35),(0x5cebeab92ff9e7124,22,36),(0xdd2fa53169b8066fc,22,45),(0xec40df67dad4e7b84,22,50),(0x1019e7f8f1b81d287e,22,54),(0x9dbe2340836f065a6,22,56),(0x69d3b46fce2d4a314,22,61),(0x5e04d05f0039c209e,24,50),(0xa6a6d2b81c06e30d0,24,54),(0x1b8e9a6753d94cf1c,24,56),(0x8c80d130543d18218,25,34),(0x4010796ca15e6360,26,26),(0x9d224e465b1820054,26,34),(0xa07858dbdcbb2938e,26,54),(0x1bbb7fb6e9c6fcff4,28,36),(0x698ea4d82f0e1538,28,62),(0x5e6d820c23fc18b76,29,50),(0x764df3e939ae635b8,29,54),(0x8431184dd914ab410,31,34),(0xb920d36900c82a1d6,31,63),(0xd800ecd2780f27b30,32,56),(0x11f1c9482636c81e5c,32,57),(0x178cc6d3df024c122c,32,58),(0x52f345c9f607616ea,32,63),(0x50f582ebcc56da142,33,50),(0xdba37efdf9f659b4,33,58),(0x126aa8a55b9e4c4e0,34,38),(0x17860d18665a873240,34,51),(0x243cae2f1ddecc850,35,42),(0x28189538b1f33042a,36,38),(0xa33a08d65a5fe29e,36,40),(0x2c262b8ba2861197c,36,63),(0x31185ce472f44e72c,38,54),(0x388bd12962eceeac,40,63),(0x2684ec6e6b129d3dc,41,63),(0x1f6fcf695407a95e7,42,57),(0x114699726f037f988,42,62),(0xc350cf8dc6bade7b8,46,46),(0x31a3a9b19348b8d0dd,48,50),(0x8fbc7b0e902cc2b4,48,54),(0x75f1bedeba3f3ba89,48,58),(0x227cd3d1a075adb628,48,61),(0xbfabdb3910ad97ce1,52,52),(0x28eec2674945b78f5c,52,62),(0x33eee741effd653a72,53,53),(0x213277b32f6ad867ca,54,59),(0x31d623e2b4b5e94d,56,63),(0xaa1f354a9cae82561,57,57),(0xfb84120ab24f7eb78,58,62),(0x3b8bf55f721aa4931,58,63),(0x271bc026e56e29c3e,60,60),(0xc0e045899d382909f,63,63)]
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
theorem conclusion : AffineWireTree.Solves t18499 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18499

namespace W113Vega13.C00.N18501
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18501
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18501.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x5552383f7bf8,0x11021000011,[.raw 2 0x3d7dff5 8 0x134020136020404]⟩,⟨2,0x73806db29f46,0x111021000011,[.raw 2 0x357dff5 10 0x134020b040137022404]⟩,⟨2,0xf1c7cd6c8394,0x1001010100120,[.raw 2 0x1f777df 8 0x13f02013a020404]⟩,⟨2,0x387b70853498,0x1100120111100,[.raw 2 0x17df55f 8 0x136020404013402]⟩,⟨2,0x684dddf051c0,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x69f3c79e101c,0x1001010121100,[.raw 2 0x1f7775f 8 0x137020130022404]⟩,⟨2,0x125336fa54c06,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224040134020b04]⟩,⟨2,0x7ccaaaca4f64,0x110101000211,[.raw 2 0x35ddff5 6 0x13902013702]⟩,⟨2,0x1e8c48150126,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404013702]⟩,⟨2,0x10b8f683ad414,0x111001020011,[.raw 2 0x357dff5 8 0x130020137022404]⟩,⟨2,0x37785f375a0c,0x1011012000011,[.raw 2 0x1d77ff5 25 0x12b020540053d053b05370a320f2c02210420021f02112315]⟩,⟨2,0x679c0307ede2,0x100102111100,[.raw 2 0x37df55f 25 0x540053d053b05370a320f2c02210420021f02112315012b02]⟩,⟨2,0x2c0cea5ad9c8,0x1100102111100,[.raw 2 0x17df55f 25 0x1940143e0a3d053805320f2c022102200411020f1e15013402]⟩,⟨2,0x9078f4d9bd26,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x5429c08d0090,0x1011010200111,[.raw 2 0x1d77fd5 15 0x140013f012e012b040a020b013202]⟩,⟨2,0x565f996b6ec0,0x110101211000,[.raw 2 0x35ddd7f 15 0x132020a040140013f012e012b0209]⟩,⟨2,0x2ef827e6dbde,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x1b4a63021ace,0x1110010201111,[.raw 2 0x15f7f55 23 0xa40053a05380536052d0a2304160210040d1413013502]⟩,⟨2,0x3610ee382b38,0x1110012001111,[.raw 2 0x15f7f55 12 0x140013e012d020308013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18501.length) := [(0x112b2ba5759c0e,2,54),(0x10f906cc0c03f0,4,64),(0x5656e41c1865c,9,36),(0x4cc24f0619334,9,50),(0x33a2e0374e9ec,9,56),(0x10077acaa7db02,9,61),(0x1de7cb59a70aec,10,36),(0x844b6d589fe8,12,33),(0x2e4deae0a7b6,13,48),(0x9c589a43c3028,14,35),(0x3aac2c8e03204,14,36),(0x64325621c2c,14,45),(0x77e62ed2436c,14,52),(0x11c4010793f3e,14,54),(0xa788bd55a9cc,14,56),(0xe0c44c127e78,14,58),(0x3bf30a964ffe,14,61),(0x6bc1e02ea528,14,62),(0x45278eed916c,17,34),(0x1f8ef6aa7b1fc,17,35),(0x227c1b0d6dd0,17,50),(0xeb73ad1a7c7a,17,63),(0x66174280975a,18,50),(0x765b38ba177b8,22,35),(0x1a879a479fa,22,45),(0x1893fb6180ff8,22,46),(0x10d934ff2eb80,22,54),(0x9ade54facb0c,22,56),(0x4c5b089e88e2,22,61),(0x2d5c67509e98,24,36),(0x4058c34932604,28,36),(0x13575d29981fc,29,61),(0x16e3e07c09752,29,64),(0x852e406037e8,32,32),(0x4de9c30726dc,32,35),(0x3f4e50bdd5c,32,40),(0x9ff7bbd0e3b6,32,54),(0x27bb047e2efb2,32,58),(0x18d1b919336,33,40),(0x114179aedc792,33,58),(0x264ab206cf656,33,62),(0x5f32d59548eb6,34,53),(0x39c944ca2b04,34,57),(0xe9a7a58963db0,36,55),(0x1d853e53a369,40,52),(0x361aa25672305,43,43),(0x155dcec33e567,43,62),(0x2a99657ed929,44,58),(0x380e91c0dcd28,45,58),(0x644d835603dbe,48,48),(0x9d7e944f4e2a,48,50),(0x584b0e4c53fae,48,58),(0x809ca5dea6602,48,62),(0x18364dd35f62b,48,64),(0x11c52f6ae7d2c,49,64),(0x2c7cf5a3fefe1,50,55),(0x59bbbbd81ab77,51,64),(0x997c7d4d0335,52,52),(0x156616004d10c,52,62),(0x6a77b330660e7,53,53),(0x24961ac0646f0,53,63),(0x4b029a219e3eb,54,55),(0x4ecdaee010927,54,58),(0x1171fd73fd9a0,55,58),(0x6f3c19bd731e5,57,57),(0x1873792dbcd68,57,62),(0xbbc72d6a741b,57,63),(0x4d88f1e7ca9e,58,59),(0x2a795f081efe0,58,64),(0x4a471d21c2081,61,62),(0x2bbeff039de3a,62,64),(0x2bbeff039de3a,64,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 74
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t18501 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18501

namespace W113Vega13.C00.N18502
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18502
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18502.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x10f2642e2a0c850e017942,0x1001010121100,[.raw 2 0x1f7775f 8 0x137020130022404]⟩,⟨2,0x70502e98e6bc58219b8ae8,0x11012000011,[.raw 2 0x3d77ff5 23 0x13402053d053605320a2c02210420021a0211280c1913]⟩,⟨2,0xa71cb652e8082adbcbc0e6,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224040134020b04]⟩,⟨2,0x3141bfc04b9bdfd62f0f34,0x1001010200110,[.raw 2 0x1f77fd7 25 0x13f020f3a0a350228142428231e220e21082002191e004115]⟩,⟨2,0x4ba3e7e3ee8da901aab702,0x110101000211,[.raw 2 0x35ddff5 6 0x13902013702]⟩,⟨2,0x1ce2b15ec09ac9ae14c574,0x1000110121100,[.raw 2 0x1fd775f 8 0x137022404013002]⟩,⟨2,0x3a17820c5e0a2f53520996,0x111001020011,[.raw 2 0x357dff5 8 0x130020137022404]⟩,⟨2,0x5395283f8298e41c4a0a9a,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x8ef02ed2238ac32f4c04e,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b02053d053b0537053605320f2c0421042002121e13]⟩,⟨2,0x30dcc9091043827c4f4280,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013202]⟩,⟨2,0x21ac9ad67b717a5e086c9e,0x100102111100,[.raw 2 0x37df55f 23 0x53d053b0537053605320f2c0421042002121e13012b02]⟩,⟨2,0x6d30f888d25d68e33ad900,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x5dd3f46006a845a01685f0,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04013f020004]⟩,⟨2,0x1a1ac8f5d65b92318090c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x26d85e1a5c05234f26e576,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c040135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18502.length) := [(0x304a362f7d6f090b25928,0,40),(0xf88365a9ca94455d224286,0,48),(0x27920d5804e630d4bef6888,2,54),(0x36ab027661870537198ec4,10,50),(0x17a85e5b5dfa40f8f57b510,12,18),(0x909d76515fb763b5e72f2c,12,26),(0x27c62de883eeff34cc4f8cc,12,33),(0x3526af7469e08de4df636de,12,46),(0x187d59c99e6d3ba50e8de2e,12,48),(0x659fea951d6a56fb46aba9a,12,55),(0xf1478ae306cb7e8240c70,14,34),(0x2637936480950ca48131f2c,14,35),(0x18ec568a3efde06c139d56c,14,36),(0x1e830a7303db72492503a0,14,45),(0x45dbc58200108b1ecf2344,14,50),(0x109b613a331bbd4a9233c36,14,54),(0x23720d426a097ff9f5921e,14,56),(0x1dbb459e71b911f0f71ddb2,14,58),(0x111404ffa49f2309d35426e,14,64),(0x3fba771f45329d0c7ccc28,15,58),(0x35def462ca3411834e2678,18,34),(0x513ea2ba3792655a1abc6c,18,44),(0x8b4bcb6f1cfa90bdbc5e5e,18,48),(0x1aef7a31651a08c1a7133c,18,53),(0x264b0f2550ff2192a8839f8,22,35),(0xca5ced4391951674c2f60,22,45),(0x219c2df02565ec7435ecc0,22,46),(0xafef314803bf1a7b364cc,22,50),(0x16a37fb98f55b81b3be876a,22,54),(0x3776e58091b2dfc145b272,22,56),(0x1122eafd8e928adc5020270,22,61),(0x58094bc00c32d3eebc84fa,22,64),(0x70fe559f0a558558c03a90,24,35),(0x32c7efddef2500f69778350,24,36),(0xc6ccaa054df1e528068a2,24,44),(0x1596d314940a8031b8e4704,24,50),(0xa4fa27cf22fa9f19c6f572,24,53),(0x927642b972f73b0ef5d8,24,63),(0x70ced21648e25c28ce1eb8,28,35),(0x232d4d7fd3d2117ec4f95c0,28,36),(0xd11ff61919ee9481e15e0,28,44),(0x9ce2e916dfe67abb52b1c,29,35),(0x3a7327d7b1eecddb3cdac4,29,36),(0x78a604084a02f66be2967a,29,50),(0x17038ffa7dc182521588f4,29,53),(0x6677d2743576cb34bdb188,29,61),(0x57f850f0ae9b9f8f950ca8,32,32),(0x101308873904f8304458388,32,36),(0x3b6978cc8b6b9620a14734,32,53),(0x3b6978cc8b6b9620a14734,32,54),(0x16a40095a9d14db0e1d6208,32,58),(0x232d95dbcfebe5f2a7089b4,33,34),(0x908db5f56d3bd0b61eb14,33,54),(0x4ddc200fd05501edd4e400,33,58),(0x7a85d467c85e8b6559d207a,34,55),(0x2dc864dfcbc95ca26e32022,34,58),(0xdc41f674d1d163bf9178f0,36,57),(0xa62950253ebdd270314a5,40,48),(0x37276c87d6c7a5fa8d95c3,44,57),(0x19c716385d7728dc071659d,48,61),(0x4699187df533cea757cec0e,54,55),(0x1560bd3c2377922a457d1a7,54,58),(0xcee04d499f7233e1c67281,55,58),(0xb742b537116eee9d2d4194,56,57),(0xb8ddec12a933988420b270,57,57),(0x73d32f9829ee990bfd3907,57,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x24e1c650eda4320decf024,![4,0,2,1,1,-1,0,-1,3,-4,0,0,3]),(0x2e6a88702ada0ad78a12e0,![2,0,-2,3,4,-3,0,2,-2,1,-1,0,1]),(0xf44ba8d0ac78c61936c4,![14,-24,-40,12,-22,9,3,20,6,1,30,3,-28]),(0x93383d6b470ebced30dc60,![2,1,1,-3,0,-3,1,1,0,-2,4,1,2]),(0x137c74ef21945e3c67f68,![17,20,13,-16,-16,1,-40,33,-12,27,-2,-40,-8]),(0x34dd7d5bad598e72d2984c,![1,1,-4,-4,1,1,1,-3,-1,4,-1,1,0])]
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
theorem conclusion : AffineWireTree.Solves t18502 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18502

namespace W113Vega13.C00.N18503
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18503
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18503.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xb1c2031952e40217a,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x7bd4cd10843225536,0x111001020011,[.raw 2 0x357dff5 8 0x130020137022404]⟩,⟨2,0x12e91d4f647a58ccc,0x1001010121100,[.raw 2 0x1f7775f 8 0x137020130022404]⟩,⟨2,0x6b6400f67c7c1b24a,0x110101000211,[.raw 2 0x35ddff5 6 0x13902013702]⟩,⟨2,0x2b9899b510acf5278,0x100120111100,[.raw 2 0x37df55f 12 0x13e013c0137022408012b02]⟩,⟨2,0x4343a43a5002aafcc,0x1100120111100,[.raw 2 0x17df55f 8 0x136020404013402]⟩,⟨2,0x11e4e65fbe1e7f07c,0x1011012000011,[.raw 2 0x1d77ff5 29 0x12b02053e0a3d053b053705360f32192c04210820021f021a04113c19]⟩,⟨2,0x76c5efdf2af77b3e0,0x11021000011,[.raw 2 0x3d7dff5 8 0x134020136020404]⟩,⟨2,0x7f450e4b3d31fe4ac,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x956a23912d55689c0,0x1000120111100,[.raw 2 0x1fdf55f 25 0x1370224040f3e143c053a053619340a220212040e040d2813]⟩,⟨2,0x20e56bb28c7460d82,0x1000110121100,[.raw 2 0x1fd775f 8 0x137022404013002]⟩,⟨2,0x2a0d044f3d4cbad02,0x100102111100,[.raw 2 0x37df55f 29 0x53e0a3d053b053705360f32192c04210820021f021a04113c19012b02]⟩,⟨2,0x32e1eb1c8a3fec11e,0x1100102111100,[.raw 2 0x17df55f 23 0x53d053605320a2c02210420021a0211280c1913013402]⟩,⟨2,0xbd668e12af88199e,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12e020c020a06013202]⟩,⟨2,0xa7d7bcb0781dbada,0x11012000111,[.raw 2 0x3d77fd5 12 0x13901370134060132020c04]⟩,⟨2,0x541caa986112047be,0x1011012000111,[.raw 2 0x1d77fd5 10 0x1390137012b06013202]⟩,⟨2,0x25722e05029925014,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩,⟨2,0x34967dd5a67f85eca,0x1110012001111,[.raw 2 0x15f7f55 12 0x13a0137012d020c08013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18503.length) := [(0x8b3af87a263ec7bad0,2,54),(0x1556d7d9174533d988,3,50),(0x7f40d4880ae1ec76c0,3,54),(0x4365adf56c2f983964,9,35),(0x274b0dc5764d5bbe640,10,36),(0xdcf20dcd876cdc73c,12,14),(0x2bf84244a9d4620614,12,18),(0x65087803ac91ae0e30,12,33),(0x7c238317c0b5b8ee8e,12,44),(0x2fa3cf44a07da43f1c,12,48),(0x542e92af9ed44ca7e2,12,51),(0x277ce1051e89a416e,12,55),(0xbf4d5e9a2db542098,13,48),(0x71afaec4a5253e170,14,54),(0x12437a6b0253a4a930,14,56),(0x14322659d7ee11c97a,15,62),(0x1fab4c310efa11e44,17,35),(0x8ea24419df07b45a8,17,47),(0x3916379756511d86,17,50),(0x6c885db0275ffa8a,17,53),(0xfc0c0e3e144d72ee6,17,56),(0x2cc96cf421a1e6090,17,59),(0x5f9988140949140b8,18,61),(0x5c33f3736b46eb5de0,22,35),(0x6c4068bb5f1abda2a,22,54),(0xa9740788dece86276,22,56),(0x1a9605d3c5b6c2eb3c,22,61),(0x17e2a52ea11bbd6c3c,24,34),(0xf04ffe02fbe506298,24,35),(0x49b4c2a4d44f8698c,24,36),(0x1569436b0139799cbe,24,54),(0xddd9cc60557030e8,24,56),(0xb2b1222ba2ac1ccb8,24,62),(0x234fa34a50ced7b124,29,50),(0x22badff1da8eef8fe,29,61),(0x20152f9e8f58f90318,29,62),(0xb88675ec8f518b4,32,32),(0x100bcdebf0d94ace38,32,56),(0x1f0bd2c099805a3778,32,58),(0x6a5eec6abcd986d4,33,40),(0x2e88d1fb8f1ce9fbda,34,55),(0x1beb4bf0b4894c3c32,34,61),(0xa3ebe3f9cd2fe3840,34,62),(0x13b25296e121f990f0,35,58),(0x9de6e32565d3eea4d2,36,55),(0x650371f80aa414ef3e,36,62),(0x60658ef9ad09d84,40,48),(0x3b6ffcff79aae9386c,43,52),(0xd5a4fd4c7c2d14f23,44,58),(0x35196de40e6bafebb3,45,58),(0x1e9b1338ce4f0d06c9,46,57),(0x2cfd99df7b70850ae,47,53),(0x105bc5f64ff896eea,48,48),(0xfc412cac1088ba2ed,48,50),(0x596a6f2fcbcd9e84e,49,62),(0x2eef50f651ff2c62e7,50,55),(0x42e43ee06869f81228,50,62),(0xb1892db7f16e01cbd,51,62),(0x51bfab4ac9c63a826,52,52),(0x4e65920e8a8b579215,53,53),(0x2982fff5c33c9f5005,53,58),(0x1feceb3137010d3d9,53,61),(0x215309ea4cca5842e5,54,55),(0xc10e9a75806ad9934,56,62),(0x399f6dd0944f91b563,57,57),(0xfeaa07a4847f067c6,57,59),(0x43c5845cb575d2711,57,61),(0x1587c348b0dd7157a5,58,60),(0x8c76ef5dc8b3b4b55,58,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x38a12bf484162ed6c,![1,-1,0,-4,2,1,2,-2,-1,1,0,1,4]),(0x26855eff886a288,![14,-4,-6,-11,17,24,-1,-26,-6,-1,7,2,-40]),(0x3f2b1a4fb99cb75a0,![3,1,0,2,0,1,0,0,-4,1,-1,0,1]),(0x3d122122688e5c920,![1,3,-2,0,4,-3,-3,-1,1,3,-2,0,0])]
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
theorem conclusion : AffineWireTree.Solves t18503 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18503

namespace W113Vega13.C00.N18504
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18504
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18504.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3761b,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,24360,0x1001010121100,[.raw 2 0x1f7775f 8 0x137020130022404]⟩,⟨2,0x301ed,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,56266,0x100102111100,[.raw 2 0x37df55f 8 0x132020204012b02]⟩,⟨2,4341,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013402]⟩,⟨2,0x249d7,0x11021000011,[.raw 2 0x3d7dff5 8 0x134020136020404]⟩,⟨2,35316,0x11012000011,[.raw 2 0x3d77ff5 10 0x13402012c020c020306]⟩,⟨2,45516,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020132020204]⟩,⟨2,2713,0x1001010200111,[.raw 2 0x1f77fd5 10 0x12e020c040132020a04]⟩,⟨2,8210,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x18e02,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224040134020b04]⟩,⟨2,13389,0x1000110121100,[.raw 2 0x1fd775f 8 0x137022404013002]⟩,⟨2,38271,0x1100120111100,[.raw 2 0x17df55f 8 0x136020404013402]⟩,⟨2,53045,0x100101211000,[.raw 2 0x37ddd7f 10 0x13202012e020c020a06]⟩,⟨2,28133,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩,⟨2,14631,0x100102111000,[.raw 2 0x37df57f 8 0x13202012b020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18504.length) := [(6416,0,0),(12558,0,1),(12715,0,2),(12884,0,3),(12936,0,4),(12689,0,5),(12680,0,6),(12860,0,7),(12786,0,8),(12622,0,9),(12835,0,10),(12781,0,11),(12651,0,12),(49890,0,26),(0x1e7ec2,0,55),(6456,1,1),(12803,1,2),(12598,1,3),(12540,1,4),(12835,1,5),(12922,1,6),(12524,1,7),(12870,1,8),(12750,1,9),(12697,1,10),(12829,1,11),(12665,1,12),(0x67ea1,1,56),(6142,2,2),(12921,2,3),(13183,2,4),(12628,2,5),(12172,2,6),(13371,2,7),(12497,2,8),(12966,2,9),(12654,2,10),(12804,2,11),(13028,2,12),(0x108de4,2,50),(0x13a0ad,3,3),(12776,3,4),(12723,3,5),(12883,3,6),(12620,3,7),(12874,3,8),(12593,3,9),(12843,3,10),(12735,3,11),(12557,3,12),(68582,3,26),(0x50d920,3,35),(0x1b8e8,3,45),(0xb8b32,3,54),(0x18b7ad,3,55),(5946,4,4),(13208,4,5),(13269,4,6),(12228,4,7),(12453,4,8),(13141,4,9),(12797,4,10),(12329,4,11),(13317,4,12),(0x1abe10,4,34),(0x273d35,4,56),(6261,5,5),(12564,5,6),(12874,5,7),(13013,5,8),(12440,5,9),(12737,5,10),(12972,5,11),(12341,5,12),(6050,6,6),(13419,6,7),(12500,6,8),(12924,6,9),(12669,6,10),(12835,6,11),(12986,6,12),(6031,7,7),(13077,7,8),(12435,7,9),(12893,7,10),(12677,7,11),(12333,7,12),(6011,8,8),(13521,8,9),(12611,8,10),(12408,8,11),(13770,8,12),(5986,9,9),(12806,9,10),(13146,9,11),(11646,9,12),(0x65b48,9,54),(6390,10,10),(12700,10,11),(12882,10,12),(0x90ddf4,10,36),(6265,11,11),(13250,11,12),(5621,12,12),(0x28698,12,52),(0xc3b67,12,55),(0x35463,13,56),(41311,14,52),(13027,15,36),(66591,20,54),(0xcbd5b,22,35),(75569,22,45),(72447,22,47),(0x3e9c1,22,54),(0xc3efd,24,34),(0xcfa58,24,36),(0x6da4d,24,50),(13601,24,54),(34734,27,54),(35541,29,29),(92704,29,45),(0x318ed,29,50),(87800,29,54),(0x1a0fb,29,56),(0x407bd,32,35),(0x23884,32,36),(69837,32,45),(0x329c7,32,50),(0x1140a4,33,36),(24174,33,45),(0x1e3bf,33,54),(0x3bc35,34,36),(0x3325e,34,44),(0x3211d,34,45),(0x8a65c,34,50),(0xcb097,34,55),(0x79974,34,56),(0xb8046,35,47),(0x7a171,35,52),(0x1106db,36,48),(0x11c516,36,55),(0xc34f9,36,56),(1583,39,52),(0xcaea6,43,52),(0x396ce,43,53),(0x3326b,43,55),(0x1f792,44,52),(0x20039,44,56),(40461,46,46),(23798,46,50),(0x23300,46,54),(91638,47,52),(0x560b9,47,53),(0x36fe8,47,54),(0x387b1,48,56),(0x80cb9,50,56),(0x21d50,52,53),(0x5b4cf,53,53),(0x519b5,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(664,![6,-9,31,-5,-40,17,35,-36,2,3,4,-12,4]),(83,![32,-40,8,23,11,-4,1,10,-8,-9,18,-14,0]),(21487,![1,3,3,3,4,-1,1,-3,-2,-2,-3,0,3]),(45325,![3,1,1,-4,1,1,-2,0,1,-1,-1,-4,1]),(63,![17,25,-15,-9,-11,-40,21,6,12,-13,30,-7,22]),(902,![2,2,-9,5,-13,10,-8,13,-28,29,-4,-13,40])]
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
theorem conclusion : AffineWireTree.Solves t18504 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18504

namespace W113Vega13.C00.N18506
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18506
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18506.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1a3d696dc296,0x11021000011,[.raw 2 0x3d7dff5 8 0x134020136020404]⟩,⟨2,0x834a185a758,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201380132012c06]⟩,⟨2,0x1538cc1d3d28,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x6489e1cfcae,0x110101010021,[.raw 2 0x35dddfd 8 0x137020404012f02]⟩,⟨2,0x3b1236d6198,0x1002110101100,[.raw 2 0x1fd775f 10 0x1380136013506013002]⟩,⟨2,0xb183fcd0c42,0x100102111100,[.raw 2 0x37df55f 10 0x1380132012c06012b02]⟩,⟨2,0x67b6b61278e,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x4f16930db0c,0x1001010111120,[.raw 2 0x1f7755f 8 0x12f020404013702]⟩,⟨2,0xaa14c05e604,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020137020404]⟩,⟨2,0xaf0431f6d8,0x112001010011,[.raw 2 0x35fddf5 10 0x1300201380136013506]⟩,⟨2,0x3fe00a9810,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x135020c0401380132012d06]⟩,⟨2,0x4060217cc5e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x39bbdbc3d82,0x1110012000111,[.raw 2 0x15f7fd5 12 0x12d020c0401380135013206]⟩,⟨2,0xbac6e75c2c2,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩,⟨2,0x489f523a38e,0x2101110000,[.raw 2 0x3fdd5ff 8 0x135020138020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18506.length) := [(0x29095e9db3f0,0,34),(0x32cbb3c164fa,2,47),(0x3ac3c0f9e69c,3,56),(0xca0aedd215a0,10,36),(0xa851b72e3b8,11,29),(0xc2d10415958,12,18),(0x6842392c575c,12,51),(0x820cdb0660,13,24),(0xf3f8d49b77c,13,29),(0x2a057f9b58,13,40),(0x9cfe836d64a,13,48),(0xa78697d8808,15,15),(0x3aff3ffdc4,15,36),(0xb65b85217a,15,40),(0x4369dac4f2c,15,50),(0x4542b4faaa0,15,52),(0xfa3da4923d8,15,54),(0xcfec51c207a,15,55),(0xaf0b369d008,16,55),(0x6168820acac,17,47),(0x8d2289e2584,18,48),(0x5eaadfa2344,18,50),(0x46b0f1f8474,20,54),(0xde179a597fa,21,55),(0x3b95663bce28,22,35),(0x2729e4fc820,24,35),(0x1451dddc34,24,40),(0x1bcc632e356,24,50),(0x40ae00530e1e,24,54),(0x39d4fbd605b0,26,34),(0xc7790622c4e,26,48),(0x1615539cf9ea,28,50),(0x71b5c47330c,29,48),(0xa509c30632a,29,50),(0xb3f3db9931c,31,35),(0xce0736dfd7c,32,32),(0x42e3adbff30,32,35),(0x26c08a9f2a88,32,36),(0x17b6b6b809c8,32,45),(0x11cef00044ea,32,47),(0x1bd1402e3560,32,50),(0x41666b1d282,32,52),(0xf82ee331546,32,56),(0x3097467c780c,33,35),(0x31268a250e72,33,55),(0x2250c13f8a2,33,56),(0x623bd1ca476,34,45),(0x658a44e8c0b8,34,50),(0x2ba5dff9e48e,34,51),(0x4787760c64e,34,54),(0xffcb0c6cbce,35,46),(0x1484af4ed9f8,35,47),(0x4844150c63ee,35,56),(0x15e0863edb0,36,40),(0x182249a79396,36,55),(0x1150ce2e7d876,36,56),(0x77c6f9a095,41,55),(0x4d4b286cdb51,43,43),(0x2d3f79666305,43,52),(0x1d43ab9b2a79,44,48),(0x888238d0ca8a,44,55),(0x2631365c37b1,45,55),(0x537d41b8b543,45,56),(0x379c7eb329ee,46,54),(0x2bbc09d94e23,47,54),(0x6e5d8def449,48,50),(0x5d695a56b023,48,51),(0x8e629bb32329,48,54),(0x12721079c1a8,49,50),(0x6f3c966f0d5,50,50),(0x73a33cbb5c76,50,56),(0x2631365c37b1,52,52),(0x5d22b938d82e,53,53),(0x37cb71fd976e,54,56),(0x40cef394bd6e,55,55)]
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
theorem conclusion : AffineWireTree.Solves t18506 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18506

namespace W113Vega13.C00.N18509
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18509
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18509.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x32e3fdc0913e2b745c,0x1001010111120,[.raw 2 0x1f7755f 8 0x12f020404013702]⟩,⟨2,0x3868f457455d0941bc,0x11021000011,[.raw 2 0x3d7dff5 19 0x1340205380a360221021a0218020f020d0f0f]⟩,⟨2,0x1cf40c5e1f53a1dc5c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0xaf7b8623b35914a488,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x2d5e4120124961a4e8,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020137020404]⟩,⟨2,0x1c4b41be394a0d0f80,0x110101010021,[.raw 2 0x35dddfd 8 0x137020404012f02]⟩,⟨2,0x62478a0f0a42f46188,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xd0c62b95aa7eefafc,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1a4a7efcd15a9e140,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13502012d020c020306]⟩,⟨2,0xe930fc6887609a18e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0xb07541708e30fd34,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x135020c04012d020304]⟩,⟨2,0x209e3f75a105c22db4,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩,⟨2,0x1d67fe6e8cf49a812,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c040135020304]⟩,⟨2,0xb265e76cd7ac8d0b8,0x100101210000,[.raw 2 0x37dddff 22 0x13802012a01290128012701261421141a461601af11]⟩,⟨2,0x125eea66660123700c,0x110101210000,[.raw 2 0x35dddff 10 0x138020a04012f020004]⟩,⟨2,0x4163c38e0fbc19218,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x15d9a670b28d31d058,0x211001010011,[.raw 2 0x3d7ddf5 6 0x13002013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18509.length) := [(0x19d5885daaf63379500,3,26),(0xa9a767934a574fe50,13,13),(0x2a329778990788dc88,13,29),(0x1608035ac3aa1fe98,13,40),(0x365293d02832f2500c,13,54),(0x27b4ad7c90f68dd578,15,15),(0x258f8c287b893b9368,15,31),(0x85408ccdc97067c0,15,36),(0x4f28b063a67fc1b40,15,40),(0x42b9d721ab03d98188,15,43),(0x262690cf3c7392b9d4,15,51),(0x237b55ce85d3a3bef4,15,54),(0x673d75b9ff87765a74,15,55),(0x143804955c46d11b80,16,45),(0x226c853dd1b9d1dcd8,16,58),(0x1c620a96b09fd699fc,17,50),(0x84df01cd0ebc6c1d3c,17,56),(0x48d3082a0a1df5010c,18,48),(0x95446c27d027b30780,19,58),(0x4c0c4a764f86d015f8,20,54),(0x2ebbf074bd612feab8,21,52),(0x1588165a0c2b7312530,22,35),(0xfcda24f0d984539620,22,36),(0xe2a0b1d2bd200bf744,22,45),(0xa69e54f9e9eb267f78,22,50),(0x7304bac0d490f43d98,22,54),(0x9924899ce3fbb3958,24,38),(0x171131e79ebf77204,24,40),(0x437d5befeb696031e4,24,50),(0x374ceb73913a853424,24,56),(0x432959e0c4cf3d71c0,24,58),(0x6c1a42b1f00b755a78,25,58),(0x27d4b3a04fc59fd48,26,34),(0xc6cbef9b9a750da240,26,35),(0xe2c312ef2ea1d584,26,40),(0x15a34b7c62d52cefbc,26,48),(0x26ab4d5987e440bd40,26,57),(0x7329760b5b8cbd550,26,58),(0x5111cb038bf8d53850,27,56),(0x3dd7c9cdda13cf54a0,28,56),(0x3927f8436e27341c,29,40),(0xee700340a3aa48350,29,45),(0x36cede9cbb2d30f318,29,54),(0xbdcbdd03aa999c305c,29,56),(0xf6d708e7240d55eac,30,52),(0x7786e59e0788a5494,31,52),(0x9aee1a7115766a96cc,31,58),(0x58b956370ddadc66d0,32,32),(0xa36c7428b26747a074,32,50),(0x9df3e3745d09b4e588,33,35),(0xbfed53494af7c71ed8,33,45),(0x11b45ff2271239c0320,33,55),(0x79c1cf14e33cf121e4,33,58),(0x35007855ac2652708,36,40),(0x344a714a4f15bedd1,38,43),(0x3f84618730d668c46,38,47),(0x2cc43ea2af225e0d0,38,51),(0xb029956d81e916e39,38,52),(0x8fc90615e1b3ec144,38,54),(0x3144ffd2a42776944,39,52),(0x62f2dc7c901fb2210,40,51),(0x3339b2dc38a3fdf66,40,52),(0x9176b0cfd754d9bac,41,52),(0x89283efea06c21bd2,41,58),(0xa43ab73276695a6e2,42,52),(0x7e2f5a923c7ff48791,43,43),(0x2385acb1cf95039dc78,45,55),(0xb00cbdc3901b4736d4,46,56),(0xe91c82feb30665c714,48,50),(0xccd81808415cda399c,48,51),(0x341a9d05f70712faee,48,54),(0x93b58556072a386697,52,52),(0x8a16aa05cd064f56a4,54,57),(0x65a1fc3c62fbfe66ec,57,57)]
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
theorem conclusion : AffineWireTree.Solves t18509 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18509

namespace W113Vega13.C00.N18510
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18510
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18510.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x8e76eb47ed88,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x2ad4dd293e84,0x11012000011,[.raw 2 0x3d77ff5 10 0x13402012c020c020306]⟩,⟨2,0x7379f455565c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1e0ac30d3a54,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1f3fe8ace1f4,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013402]⟩,⟨2,0x1269daa255ca,0x1001010111120,[.raw 2 0x1f7755f 8 0x12f020404013702]⟩,⟨2,0x12873cd3559e,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x58517a2da4d8,0x110101010021,[.raw 2 0x35dddfd 8 0x137020404012f02]⟩,⟨2,0x3b7f595c04c0,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020137020404]⟩,⟨2,0x3ef8aef45a18,0x1001010201110,[.raw 2 0x1f77f57 10 0x12f020138020a020006]⟩,⟨2,0x73c2e0d9980,0x1000110121100,[.raw 2 0x1fd775f 8 0x13a020c04013002]⟩,⟨2,0x52b968b34ee0,0x120111100,[.raw 2 0x3fdf55f 8 0x13a02012b020b04]⟩,⟨2,0x500c2c0cdf90,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a020c040134020b04]⟩,⟨2,0x14c741f91690,0x111021000011,[.raw 2 0x357dff5 10 0x134020b04013a020c04]⟩,⟨2,0x1f144a464878,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12e020c020a06013202]⟩,⟨2,0x3e3d4358cf68,0x111001020011,[.raw 2 0x357dff5 8 0x13002013a020c04]⟩,⟨2,0x79277060e3c,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c040135020304]⟩,⟨2,0xc1593d2dc18,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0x23a8c2ee3ff4,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x64ff97886368,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩,⟨2,0xdb25eea7368,0x100101211000,[.raw 2 0x37ddd7f 10 0x13202012e020c020a06]⟩,⟨2,0x40c7a079588,0x110101210001,[.raw 2 0x35dddfd 10 0x138020a020006012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18510.length) := [(0x110fb3a414c6c0,0,3),(0xfd7f9ccd6850,0,15),(0x80f821990670,0,33),(0x52bd87dcef5b4,2,55),(0xdadc8ddb4120,3,14),(0x433a9db8d5510,3,15),(0x1276033e384e0,3,32),(0x92a5c2fe3aa8,9,56),(0x207b75f190558,10,51),(0x1ca9a5c04c348,10,52),(0x4bc17e97cb98,10,54),(0x6b002a33d7f1e,10,55),(0x475575424a7f0,10,58),(0x44b1dde149998,12,12),(0xe7f58491610,12,13),(0xbd2034ced760,12,15),(0x200d227876cb0,12,18),(0x2031b3cb4468,12,29),(0x1908668a9f260,12,33),(0xa0ee83fc6a58,12,57),(0x233e52dd9d50,13,14),(0x472474e21980,14,15),(0x202f523dcd670,14,35),(0x12de3b00c8470,14,52),(0xb1cbfcbe8ff0,14,54),(0x1218bdcfe8a0,15,33),(0x3a7eb68bff50,17,56),(0x39b8e3aa530,18,32),(0x7ebfce66b428,18,53),(0x8c812eefc716,21,55),(0x1b277e71ac4e0,22,35),(0xa02a6fe1e698,22,47),(0x9c4cc68c7a8,22,50),(0x10eeef2e59cc8,22,52),(0x144b263cce808,22,54),(0x30485c14aaf8,22,56),(0xcea27f9bb8,24,40),(0x2196bb398438,24,43),(0x1689b79922b0,24,50),(0x8ce857348d8,24,52),(0xc02e1a9eb160,24,53),(0x1d4a61315c9a0,24,56),(0x1357e3af0a160,24,58),(0x39bbd86977d8,28,50),(0x8340a8408820,28,56),(0x7a31f9c9cea8,28,58),(0x754d176d44b0,29,36),(0xcf4e452d29b4,29,55),(0x42448bd9feb0,29,56),(0xcb537eb44640,32,32),(0x28a2a4b5b750,32,34),(0xa031ecf323c0,32,54),(0x150562b51d812,32,55),(0xa3c8e4129a70,33,34),(0xd6f7f0890228,33,54),(0x3b7eec82f6bc,33,55),(0x25866bbc5b7b,44,55),(0x29d58d8930cd5,45,55),(0x3c7e7f0b9a23c,48,50),(0x2d0d8fe7ef838,48,51),(0x470c70910815b,48,55),(0x1719609278681,52,55),(0x1907388a49010,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x22eafb677290,![4,1,4,-2,4,2,-2,-3,0,-3,0,-2,0]),(0x40f1c8ae6550,![2,-4,-4,-2,2,0,-1,4,0,-1,4,-1,0]),(0x759b2c45f0,![40,1,-40,22,34,23,5,-32,-28,24,-18,5,0])]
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
theorem conclusion : AffineWireTree.Solves t18510 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18510

namespace W113Vega13.C00.N18512
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18512
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18512.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x735522507e43aac04,0x11021000011,[.raw 2 0x3d7dff5 19 0x1340205380a360221021a0218020f020d0f0f]⟩,⟨2,0x16c4064fa89818bc,0x1100120111100,[.raw 2 0x17df55f 19 0x5380a360221021a0218020f020d0f0f013402]⟩,⟨2,0x25c8a4306014fc71a,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020137020404]⟩,⟨2,0x3bcd69444356bcdb4,0x110101010021,[.raw 2 0x35dddfd 8 0x137020404012f02]⟩,⟨2,0x2078338d8ab86fb16,0x211001010011,[.raw 2 0x3d7ddf5 6 0x13002013602]⟩,⟨2,0xe7d16f9633a3e678,0x1001010200111,[.raw 2 0x1f77fd5 30 0x12e020c047d3932386432643001280426642332220a200a14280f01fa17]⟩,⟨2,0x45041f36fa26244c8,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x114686bd3986e43f6,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x2076271d1f207d34a,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x3b833fd2ab7b79b96,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x17557313dc24b7ce,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13502012d020c020306]⟩,⟨2,0x8c065da5ce3e621e,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0xfe10f258ed272bc8,0x1200110101100,[.raw 2 0x1fd775f 6 0x13602013002]⟩,⟨2,0x6c43eb01e8fe9632,0x1001010201110,[.raw 2 0x1f77f57 10 0x12f020138020a020006]⟩,⟨2,0x2869d6fa9a0cac5ac,0x110101211000,[.raw 2 0x35ddd7f 30 0x7d3932386432643001280426642332220a200a14280f01fa17012e020c04]⟩,⟨2,0x4419ff888c891b536,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x26ae61c5aa5947eca,0x110101000021,[.raw 2 0x35ddffd 8 0x13702012f020404]⟩,⟨2,0x13311d8b7240c5ee,0x1010200111,[.raw 2 0x3f77fd5 33 0x12e027d3932384b321931643001280426642332220a200a10280f03c20c01fa1b]⟩,⟨2,0x94ab455297286762,0x2101111000,[.raw 2 0x3fdd57f 8 0x135020304013a02]⟩,⟨2,0x22b7eb9b73765f7e,0x110101210000,[.raw 2 0x35dddff 23 0x138020a0405390536052f052e041a02160212020e1411]⟩,⟨2,0x1e84a74eb4defdda6,0x100101210000,[.raw 2 0x37dddff 22 0x13802012a01290128012701261421141a461601af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18512.length) := [(0x4864f65b5969a852c,0,15),(0x7d028efea484d044,12,18),(0xcad92de46d406a36,12,40),(0xc1f48692c60f3174,13,14),(0x3d9d27aa5031ec74,13,24),(0x77ccf2852e8ee7526,13,58),(0x14025026129a15e6c,14,14),(0x1430c10405ff072f4,14,29),(0xae322bdd72e14e618,14,53),(0x252105feeb6062c2c,15,15),(0xbe2062b3c0c0bdec,15,33),(0x7b50735a923c29fc,15,40),(0x27a274b9a1f5147a0,15,45),(0x28d9cc9b28f58432c,15,54),(0x40ab086d70be21396,15,57),(0x8e2a4a30fa1c29082,15,58),(0x4fc0ce731d89d3812,16,57),(0x28af667fd19716c2a,16,58),(0x3f8443ac235613dc,17,17),(0x434bf2cf574847b30,17,47),(0xefd45da0825e4a12,17,48),(0x2a970133a813e7a04,18,26),(0x109f29a0c9391c1bf6,18,48),(0x1dbecc7beb5a7d3d8,18,51),(0x1e39882df4e95bb6c,20,54),(0xcb719730fc7e87c,21,56),(0xa138b820823eaf12c,21,57),(0x1763c7f7979945fae0,22,35),(0x915947d52bfeec338,22,45),(0xe145029f7b3841254,22,54),(0x49699cc3d654b359a,22,56),(0x44353175711fca0,24,39),(0xd7092937fd2c2e44,24,40),(0xa483b0c6600f02738,24,47),(0x1251e4df7ef874b04,24,56),(0x20ba2a9a89d68cb0e,24,58),(0x18a44e0daa5f29c62,25,53),(0x1588187a348cbd1c8,25,57),(0x9c886531b1b41a398,25,58),(0x2eda3fac16c0478e4,26,34),(0xa36cf785676e45804,26,35),(0x9df740bd6ab26349c,28,56),(0xa1b1c4feff4dae9c,29,45),(0x1358136841612f4020,29,56),(0x1dbecc7beb5a7d3d8,30,57),(0x75b56145fe2e83848,31,48),(0xc0f94b1c88e3a0198,31,58),(0x2767a2215df49293c,32,32),(0xd4c2b972cc085e54,32,33),(0x9f526a28a864fc59e,32,45),(0x817136fbfa1b700e,32,50),(0x10b69229ef78100d2,32,54),(0xdd4d337f197e952fc,32,57),(0xf5ed9b9c0d62ff4de,33,55),(0x188c0dc83583dd4c2,33,57),(0x530c6142168875d,38,47),(0x7f1317179abf5904,38,54),(0x217c508149a4d45ff,38,56),(0x229def66acb02ab1,39,47),(0x6c71173567bea37a,40,51),(0x10fe89ab1d8a1b431,40,57),(0x472c876d13f65826,41,57),(0xc2a9b564aabf4759,42,56),(0x1c6119adb7390a8f0e,43,43),(0x301ab961274750847,45,55),(0x1e7e49891033a2a28,47,47),(0x1622ad2e1d9fce58c1,48,51),(0x7ef6f74d5448242d7,48,54),(0x122c2afcbb58ee1b86,52,52),(0x6a61244338811d127,53,53),(0x32d28dc38eaf5d3bf,57,57)]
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
theorem conclusion : AffineWireTree.Solves t18512 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18512

namespace W113Vega13.C00.N18514
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18514
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18514.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4b766cbffc22f84,0x11021000011,[.raw 2 0x3d7dff5 19 0x1340205380a360221021a0218020f020d0f0f]⟩,⟨2,0x14285bb76bc290,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x5c9b4e31e7b1a76,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x477c20b19e0d108,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0xd0c8b60cbb88dc,0x211001010011,[.raw 2 0x3d7ddf5 6 0x13002013602]⟩,⟨2,0xaacc97c3953b1e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x1a0c849ea8c10b6,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x22ef17d3cd2834,0x1111012000011,[.raw 2 0x1577ff5 10 0x12b020b04013a020204]⟩,⟨2,0x121e4dfb13340a,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x10fe385d2b01852,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1bc57343121dde,0x1102111000,[.raw 2 0x3f5f57f 10 0x135020304012d020c04]⟩,⟨2,0x2db409f47b90542,0x110101211000,[.raw 2 0x35ddd7f 32 0x323a4b39193832326430022802270126322332221420280f01e119012e020c04]⟩,⟨2,0x81784572e0dde8,0x102111100,[.raw 2 0x3fdf55f 10 0x13a020204012b020b04]⟩,⟨2,0x4b81c7d8eaa426,0x110101210001,[.raw 2 0x35dddfd 10 0x138020a020006012f02]⟩,⟨2,0x17b4bdb7b8fb6da,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c040135020304]⟩,⟨2,0x207b6583b0e811a,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18514.length) := [(0x11b9e6dcffef0fe,4,40),(0x18017f9a11dd6762,10,45),(0xc1ff583df22c796,12,53),(0x2c08576e7c0be28,13,24),(0x2cd7ff22c9f960,13,40),(0x7260f5a81325394,13,59),(0x44432e88206408,14,14),(0xac1f383497d51c,14,15),(0x1755df6dddb848,14,21),(0x758f15f0bacb744,14,35),(0x61f07a8ae8daae4,14,43),(0x25a70a42367aefa,14,45),(0xb528e8528902ba,14,47),(0x12d644f43852f84,15,24),(0x6e534d6e2a223c,15,28),(0x43590fcc1f0e78,15,40),(0x4da95cbcb593a9c,15,54),(0x55c6e282038de76,15,55),(0x8c2d2da3b7f16de,15,57),(0x34024eb2243750e,15,59),(0x2d35fb1dec2a86a,17,47),(0x1fba3ef79116b6,17,58),(0xc267d2f73b6aa8,18,24),(0x6450362293cb886,18,48),(0x3dac28a83ba88b8,18,58),(0x3004e59c4d615d6,20,54),(0x54bee2439fd4110,21,57),(0xd0e36c91c1db6b8,22,35),(0x158197c9d3b98e,22,43),(0x344eee08ed10ff6,22,46),(0x2e9090cef15318c,22,47),(0x29f7a30fc3a5b58,22,52),(0x112bb987a61bc096,22,54),(0xb3667cef464c6ea,22,58),(0x3e5d19f18d786c,24,35),(0x1d124dbe7c264a,24,40),(0x1b81360438e1ab4,24,48),(0x1526ab89d38a374,24,50),(0xb9ceefa3156db88,24,54),(0x156d554610eb342,24,56),(0x18300d9de7b7c7a,24,59),(0x7f495e92b8acae0,26,59),(0x15beb5c40850afe,27,55),(0x202733fa0517b18,28,56),(0x24a775142fcab1e,28,58),(0x9842bd58f27ec4,29,29),(0x4ce2d1305ea4ee,29,48),(0x9c67e48eaa70c34,29,56),(0x19f1e8d38887d66,29,59),(0x61c317d63ac0fb0,31,34),(0x33db6e2d9e69fe4,32,32),(0xf64abb08adc194,32,33),(0x137e14992724a66,32,45),(0x930e513df8f095a,32,54),(0x10dd3801968c1dfc,32,55),(0x27c6763dd02f2c0,32,57),(0x1087bd57e5967f2,33,48),(0xcd3372c5e66edb4,33,55),(0xc8ad04ab32f41c,33,59),(0x41750f156379f7,38,45),(0x36eb240d8aa685,40,48),(0x32b6942a3f9b5,40,52),(0x4393543c129d95,40,57),(0x2981e370284037,41,57),(0xab6ec797def3324,43,43),(0x1bb834b959d278d,47,54),(0x4581670d88ef23b,48,50),(0x123dfdab1422849c,48,51),(0xa9d1b82d210a1d6,48,54),(0x5a31fa16a175f24,52,52),(0x1215cb8daebee2b6,53,53),(0x388f3a679051217,56,59),(0x6d8f4df92bf98ed,57,57),(0x58322a5e61a042d,57,58),(0x320d77c785be4a7,58,59),(0x3afd642177503db,59,59)]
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
theorem conclusion : AffineWireTree.Solves t18514 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18514

namespace W113Vega13.C00.N18516
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18516
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18516.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xfae1576f7fdb52bce9cd84a,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x7dfe1485d2f53d0b1a9b34a,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x51a2d936f02538a5ef53c18,0x11012000111,[.raw 2 0x3d77fd5 10 0x1340202040132020c04]⟩,⟨2,0xba444b29014a827dc0a2922,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x2723f2be063a9d954607adc,0x1001010200111,[.raw 2 0x1f77fd5 29 0x12e020c04053b143a05390a32193001280a220c200810020f0a0c3c17]⟩,⟨2,0x3feb31712fa859c67153bac,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x8f1dcde7a925045df5c7c06,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0x786a50bfa7f21cf7f1d4856,0x211001010011,[.raw 2 0x3d7ddf5 6 0x13002013602]⟩,⟨2,0x5322c5c60aea8f7ee863918,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020132020204]⟩,⟨2,0xc07bdc190459d490a47db06,0x100102111100,[.raw 2 0x37df55f 8 0x132020204012b02]⟩,⟨2,0x40f7821507a99a0d7902ebe,0x1100102111100,[.raw 2 0x17df55f 23 0x53a0a3605330a2c0a23042102200411280c1e13013402]⟩,⟨2,0x221148d424ce06cabb3a04a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x12de3e471fe9aae76dd71b4,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x645eab4a7937c9a44c8932c,0x1001010201110,[.raw 2 0x1f77f57 12 0x12f02013c01380137020a08]⟩,⟨2,0x78f07b5f50d3042f0b86458,0x110101211000,[.raw 2 0x35ddd7f 29 0x53b143a05390a32193001280a220c200810020f0a0c3c17012e020c04]⟩,⟨2,0xb34e0891d49930d58f68d0,0x1200110101100,[.raw 2 0x1fd775f 6 0x13602013002]⟩,⟨2,0x47ede53ceda0fc718f6d048,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18516.length) := [(0x56a008f542f2f17b9104712a,2,54),(0x94a3a995d7d10419e42655c,10,36),(0x977ad9801bd84dfc57b0c28a,10,58),(0x6653d4e90bc772737de217c,12,14),(0x1c9e6f45462e1ae5c48a5e8c,12,24),(0x3371bc65b609f4043043288,12,40),(0xe5890e751c533252cf278f92,12,54),(0x8105667db1ad6e78ff65044,13,14),(0xc2916201e0d240609c4edb0,14,15),(0x60fa3032ca4f1be3c7d50ec,14,26),(0x5e4692202d64ebd8908527d8,14,36),(0xe25efbd2235a38131595630,14,45),(0x3d952451d2334d420e74734a,14,59),(0x2aa473eb8e6239915c40248,15,17),(0x40a60d6a42323918c7585ec,15,18),(0x51b2d06893c4848d11253b8,15,24),(0xba3cdf8eb1dc88e80449388,15,32),(0x678ba1d713f21c31eb21d38,15,33),(0x733336624493918b6606b4,15,54),(0x16f52309e4cff303c14b83ae,15,55),(0x16c63813fc4e17f4fd76f868,15,57),(0x2066f5ffd615e09fccf7741a,15,60),(0x1a3bf5ad9324ef187ea20aa8,18,48),(0x64676e3f69e6d4385cb5b0c,21,57),(0x1ebe0b7c0ea78b9989aba64,22,26),(0x3fc2cf08d743dbbffdd2c7e,22,45),(0x602a6b46e42b2e9cde85f48,22,46),(0x3d41e44e1d86462d4110c692,22,54),(0x7f14df34e8c3f0144fc90a6,22,57),(0x16d77f52fcdfe77792cfc91e,22,60),(0x2fc100b9ce4846f9108a1b0,24,32),(0x683ed0f63ef40ed79d981f0,24,35),(0x4cebd3cab6b90f439f35c2,24,40),(0x2ea3443030db5d29973fa082,24,54),(0x4b80da7a261edb3fa467145a,24,56),(0x484b2187c7fcc4e225e3ecde,24,59),(0x239b545d01b4b655fc00738,28,36),(0x2a0469d33e11e2b2b3cc661e,28,56),(0x12a1562608d7f18d2382d716,28,58),(0x6bf0e42a5a0ce621c824c,28,59),(0x468e61eca6d2f9dc7a4ca5c,29,55),(0xa1ce9c5595a5702f8076fe4,29,56),(0x2391caf254adc7e8c304a68,32,33),(0x349465e03c754e20002a8f9e,32,54),(0xb25a398bfa058422280b48c,32,55),(0x173e9584ca5ace178a405f88,32,57),(0x1b8739361ff3a77f13961a4,33,48),(0x2078ccf65836f8e4626e1dc6,33,54),(0x366ac75cedfca816ec8cb026,33,55),(0x3558f5daeca5a4fc56925886,34,45),(0x9863e4c2f21656568158a22,34,46),(0x9ba2fd3371f51ecf8012605c,34,54),(0x6bcd90723c863bc93e2598fa,34,57),(0x6b765d5b410cebd50482dd10,34,59),(0x509f6f686b435388e601002,34,60),(0x1c44feb627124d54ead47c46,35,57),(0x1bcfff764625e6ef8fd69c9,40,48),(0x34cc2481b75329a00ecaaa0b,45,55),(0x13f57613ee18bcf12f7ef42e,48,48),(0x2aad6f70ab1af22e7a50064,48,54),(0x139b6154cbd22edd49b648f3,48,60),(0x1cc5cea785f294138d83a940,55,55),(0x8b4bbe7cd77cbfd9b9e1f230,55,59),(0x27a7f6f249c8b21f4f325a7d,57,58),(0xd524dd631dc01a6316d505a,57,60),(0x6b713d1797b0429506472f0,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x505bf4eb13acc0b3f2928fc,![4,1,-4,-1,1,-1,0,-1,1,3,-3,-1,4]),(0x139975e4ca2013f0a55c58,![35,9,-39,-13,12,-6,-3,-11,10,30,-32,-9,40]),(0xee4fdef7fd02fe7e833fe24,![2,-2,-2,0,1,-2,-1,4,1,1,2,0,0]),(0x3f25098d3de3fc50ef4532c,![0,1,-1,4,1,-1,0,0,-1,0,0,4,0]),(0x82c4124c3fdb45f7b0b28,![11,4,-5,-12,-6,8,-6,-16,26,-26,8,23,-40]),(0x21d34f27bc40feffa7fe9d4,![1,1,4,-4,-1,4,-2,-2,-1,-4,4,-4,1]),(0x5c8adfc2d390891c52bfc80,![0,0,4,1,2,0,2,-3,0,-2,-3,2,-1])]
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
theorem conclusion : AffineWireTree.Solves t18516 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18516

namespace W113Vega13.C00.N18517
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18517
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18517.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xadd0a03fc1913208890,0x11012000011,[.raw 2 0x3d77ff5 23 0x13402053a0a3605330a2c0a23042102200411280c1e13]⟩,⟨2,0x1cf5d67a5da26a55ce3a,0x211001010011,[.raw 2 0x3d7ddf5 6 0x13002013602]⟩,⟨2,0x230d77cc281c0ef19b02,0x110201000010,[.raw 2 0x35fdff7 17 0x13c02012a01280a210a1a181846003c0d]⟩,⟨2,0xfefdf3051989c9fce22,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x9a4b045d759d00bab24,0x110101000020,[.raw 2 0x35ddfff 20 0x13c02012a012901280127012614215a1a01af0f]⟩,⟨2,0x111021871780e9c4ad50,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x1df1ed5bbb5a4be3fc5c,0x1001010200111,[.raw 2 0x1f77fd5 25 0x12e020c04053c193a0532193001280a2002160810020f3713]⟩,⟨2,0x26e20841a55b5a76ee98,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x69482425c7bf6892d2,0x11012000111,[.raw 2 0x3d77fd5 10 0x1340202040132020c04]⟩,⟨2,0x13ee66672b887a12910,0x1011012000110,[.raw 2 0x1d77fd7 12 0x13b020c0202060132020004]⟩,⟨2,0x22a1741dd291298cd7e4,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0x163139ef7ece2f48882,0x1100102111100,[.raw 2 0x17df55f 23 0x53a0a3605330a2c0a23042102200411280c1e13013402]⟩,⟨2,0x2b5c2fa0758914712dcc,0x100102111100,[.raw 2 0x37df55f 8 0x132020204012b02]⟩,⟨2,0x10f391515a3a2a09b59a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x2152f47e1fef04e132f0,0x110101211000,[.raw 2 0x35ddd7f 25 0x53c193a0532193001280a2002160810020f3713012e020c04]⟩,⟨2,0xadd0a03fc1913208890,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18517.length) := [(0x22dd2fcd2c1ed84d9db8,0,13),(0xebc882ea0207faadfee,0,40),(0x53bb74b6777d1eb8e6,0,41),(0x15ac141f86976ddebe78,3,15),(0x562bcb56cdbddca42818,3,33),(0x24bac5e6b4345d32e7258,3,48),(0xe1cfa541ce22cd1b4f0c,3,54),(0xb11b7e7f90c227d80550,10,58),(0x588e370c9663fa3d218c,12,18),(0x81b672c27ac7d534514,12,22),(0xb7c1f94d95982515f40,12,23),(0x78518be5101b94b9988,12,40),(0x7037b92280f7bd413070,12,43),(0x141060acd9e408a773e2,12,57),(0x358e91f3895e280193ec,13,14),(0x4bbfb4355f680510708,13,18),(0x251beccc8f7211a3fde8,14,15),(0x22767f3e6271ec42b930,14,24),(0xd5f8719b3d1a1c4efaa8,14,36),(0x2eb1dd48d8727802b34e,14,45),(0x1fd044af5f621f654e6e,14,58),(0x60f2a2c2d6fc7d2fb052,14,59),(0xea5e04d41a380d98968,15,18),(0x298f8681d866b798448,15,24),(0xbbb471b06e590ecfb5c,15,28),(0x1e419c0efb2563ab923c,15,32),(0x7e1d3e58dca6229963ee,15,54),(0x5b079b399adf5e592486,15,57),(0x4479ccdf37c7fb2297cc,17,54),(0x75aa385bfd2ea275a4b8,18,48),(0x18cef812d02d7dd1a700,21,57),(0x39217f8e6039b235e210,21,60),(0x5fe47c5dcedc5e0c0f8,22,22),(0x6793d9f5561d475bd60,22,26),(0x3009bfe056b45206ac34,22,35),(0x7ed47e36760b1d850772,22,45),(0xbc0b49dcf92cc3b18ee2,22,54),(0x1ea7ba9ff26c21175c44,24,24),(0x12bfca4f978999760c25c,24,35),(0x5f9b98cb3d4b8f2e92a,24,40),(0x6ab31ce372c2e938ef54,24,43),(0x86f55f9a8b4d6a3db4e,24,45),(0x41a2c4aeb19e916d0d88,24,54),(0x2b973c74424ad5c1dab0,24,56),(0x1671251505e1e7246dd8,24,58),(0x17aad9d6974345473c12,28,56),(0xb3aa6934476c32359d0a,28,58),(0x73f84f11e8ed48d7e98,32,32),(0x11226b2c81813ba5fb4,32,33),(0x53de2c21c63586760e74,32,54),(0x215356e94c00428ba72,32,57),(0xb05f5a12b6228b93905a,32,60),(0x94702ff4094446243864,33,54),(0x4ec2bbb0ec020d552f5c,33,60),(0x2f4e9ed7e05ff0126bbc,34,46),(0xdd0a5183a6052ab5cae2,34,52),(0x51cdc7c911a11a443c34,34,54),(0xe01360e2a2c96e250212,34,57),(0xace0b5a36740694752a,40,48),(0xa219fcfb24f184bd84f,44,57),(0x5deea571f111e01ab7b4,45,60),(0x9fd76a37543355358ae,46,60),(0x13c517a249aa2ef9d9040,48,48),(0x12117d5ad41723e35784e,48,54),(0x4f319fe38035de16c199,48,60),(0x89c359aba4d1531e79a1,52,55),(0x3d469da36545f2fc08e3,52,60),(0xcc9fed9c80360ffe48b,55,55),(0x4e6704272422baccd77e,55,57),(0x467e8324ebb7e5d224bd,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x265ac0f51c0b3c8ae978,![1,-2,4,1,1,1,1,0,-1,-4,3,1,-2]),(0x19510b73a9e310526cb0,![4,2,-2,1,1,-1,1,-1,-3,1,3,-1,-1]),(0x327fe8f029cdb1a670,![40,5,9,-14,-24,-5,0,7,10,-9,-13,9,7]),(0x6b013b00e1aecc9740,![3,-25,-28,0,-2,-15,-5,40,12,12,21,0,-6])]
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
theorem conclusion : AffineWireTree.Solves t18517 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18517

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve18517 : AffineWireTree.Solves t18517 goal := N18517.conclusion
theorem solve18516 : AffineWireTree.Solves t18516 goal := N18516.conclusion
theorem solve18515 : AffineWireTree.Solves t18515 goal := AffineWireTree.combine t18515 l18515 goal solve18516 solve18517
theorem solve18514 : AffineWireTree.Solves t18514 goal := N18514.conclusion
theorem solve18513 : AffineWireTree.Solves t18513 goal := AffineWireTree.combine t18513 l18513 goal solve18514 solve18515
theorem solve18512 : AffineWireTree.Solves t18512 goal := N18512.conclusion
theorem solve18511 : AffineWireTree.Solves t18511 goal := AffineWireTree.combine t18511 l18511 goal solve18512 solve18513
theorem solve18510 : AffineWireTree.Solves t18510 goal := N18510.conclusion
theorem solve18509 : AffineWireTree.Solves t18509 goal := N18509.conclusion
theorem solve18508 : AffineWireTree.Solves t18508 goal := AffineWireTree.combine t18508 l18508 goal solve18509 solve18510
theorem solve18507 : AffineWireTree.Solves t18507 goal := AffineWireTree.combine t18507 l18507 goal solve18508 solve18511
theorem solve18506 : AffineWireTree.Solves t18506 goal := N18506.conclusion
theorem solve18505 : AffineWireTree.Solves t18505 goal := AffineWireTree.combine t18505 l18505 goal solve18506 solve18507
theorem solve18504 : AffineWireTree.Solves t18504 goal := N18504.conclusion
theorem solve18503 : AffineWireTree.Solves t18503 goal := N18503.conclusion
theorem solve18502 : AffineWireTree.Solves t18502 goal := N18502.conclusion
theorem solve18501 : AffineWireTree.Solves t18501 goal := N18501.conclusion
theorem solve18500 : AffineWireTree.Solves t18500 goal := AffineWireTree.combine t18500 l18500 goal solve18501 solve18502
theorem solve18499 : AffineWireTree.Solves t18499 goal := N18499.conclusion
theorem solve18498 : AffineWireTree.Solves t18498 goal := AffineWireTree.combine t18498 l18498 goal solve18499 solve18500
theorem solve18497 : AffineWireTree.Solves t18497 goal := AffineWireTree.combine t18497 l18497 goal solve18498 solve18503
theorem solve18496 : AffineWireTree.Solves t18496 goal := N18496.conclusion
theorem solve18495 : AffineWireTree.Solves t18495 goal := AffineWireTree.combine t18495 l18495 goal solve18496 solve18497
theorem solve18494 : AffineWireTree.Solves t18494 goal := N18494.conclusion
theorem solve18493 : AffineWireTree.Solves t18493 goal := AffineWireTree.combine t18493 l18493 goal solve18494 solve18495
theorem solve18492 : AffineWireTree.Solves t18492 goal := N18492.conclusion
theorem solve18491 : AffineWireTree.Solves t18491 goal := AffineWireTree.combine t18491 l18491 goal solve18492 solve18493
theorem solve18490 : AffineWireTree.Solves t18490 goal := N18490.conclusion
theorem solve18489 : AffineWireTree.Solves t18489 goal := N18489.conclusion
theorem solve18488 : AffineWireTree.Solves t18488 goal := AffineWireTree.combine t18488 l18488 goal solve18489 solve18490
theorem solve18487 : AffineWireTree.Solves t18487 goal := N18487.conclusion
theorem solve18486 : AffineWireTree.Solves t18486 goal := AffineWireTree.combine t18486 l18486 goal solve18487 solve18488
theorem solve18485 : AffineWireTree.Solves t18485 goal := N18485.conclusion
theorem solve18484 : AffineWireTree.Solves t18484 goal := AffineWireTree.combine t18484 l18484 goal solve18485 solve18486
theorem solve18483 : AffineWireTree.Solves t18483 goal := N18483.conclusion
theorem solve18482 : AffineWireTree.Solves t18482 goal := N18482.conclusion
theorem solve18481 : AffineWireTree.Solves t18481 goal := AffineWireTree.combine t18481 l18481 goal solve18482 solve18483
theorem solve18480 : AffineWireTree.Solves t18480 goal := AffineWireTree.combine t18480 l18480 goal solve18481 solve18484
theorem solve18479 : AffineWireTree.Solves t18479 goal := AffineWireTree.combine t18479 l18479 goal solve18480 solve18491
theorem solve18478 : AffineWireTree.Solves t18478 goal := N18478.conclusion
theorem solve18477 : AffineWireTree.Solves t18477 goal := N18477.conclusion
theorem solve18476 : AffineWireTree.Solves t18476 goal := AffineWireTree.combine t18476 l18476 goal solve18477 solve18478
theorem solve18475 : AffineWireTree.Solves t18475 goal := N18475.conclusion
theorem solve18474 : AffineWireTree.Solves t18474 goal := AffineWireTree.combine t18474 l18474 goal solve18475 solve18476
theorem solve18473 : AffineWireTree.Solves t18473 goal := N18473.conclusion
theorem solve18472 : AffineWireTree.Solves t18472 goal := N18472.conclusion
theorem solve18471 : AffineWireTree.Solves t18471 goal := AffineWireTree.combine t18471 l18471 goal solve18472 solve18473
theorem solve18470 : AffineWireTree.Solves t18470 goal := AffineWireTree.combine t18470 l18470 goal solve18471 solve18474
theorem solve18469 : AffineWireTree.Solves t18469 goal := AffineWireTree.combine t18469 l18469 goal solve18470 solve18479
theorem solve18468 : AffineWireTree.Solves t18468 goal := AffineWireTree.combine t18468 l18468 goal solve18469 solve18504
theorem solve18467 : AffineWireTree.Solves t18467 goal := AffineWireTree.combine t18467 l18467 goal solve18468 solve18505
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
    have v18467 : Valid t18467 x := by
      refine push_valid 38 t18377 ⟨negLinear l18377, true⟩ x v18377 ?_
      change 0 < evalLinear (negLinear l18377) x
      rw [evalLinear_neg, e18377]
      exact neg_pos.mpr (hneg 1619 (by decide))
    exact solve18467 x (fun j => hw.nonneg _) (weights_mass w hw) v18467
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := W113Vega13.PhysicalCase.solution
