import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
def t3354 := AffineClosure.negative t1212 l1212
def l3354 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t3355 := AffineClosure.positive t3354 l3354
def l3355 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,1]
def t3356 := AffineClosure.positive t3355 l3355
def l3356 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t3596 := AffineClosure.negative t3356 l3356
def l3596 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t3706 := AffineClosure.negative t3596 l3596
def l3706 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t3798 := AffineClosure.negative t3706 l3706
def l3798 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t4116 := AffineClosure.negative t3798 l3798
def l4116 : Linear 13 := ![1,-1,-1,-1,1,-1,-1,1,-1,-1,1,1,-1]
def t4117 := AffineClosure.positive t4116 l4116
def l4117 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t4118 := AffineClosure.positive t4117 l4117
def l4118 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,-1,1,-1,1,-1]
def t4119 := AffineClosure.positive t4118 l4118
def l4119 : Linear 13 := ![-1,1,1,-1,-1,1,1,1,-1,-1,1,-1,1]
def t4120 := AffineClosure.positive t4119 l4119
def l4120 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t4121 := AffineClosure.positive t4120 l4120
def t4122 := AffineClosure.negative t4120 l4120
def l4122 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t4123 := AffineClosure.positive t4122 l4122
def t4124 := AffineClosure.negative t4122 l4122
def l4124 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,1,1,-1,1]
def t4125 := AffineClosure.positive t4124 l4124
def t4126 := AffineClosure.negative t4124 l4124
def t4127 := AffineClosure.negative t4119 l4119
def l4127 : Linear 13 := ![1,-1,1,-1,1,-1,-1,-1,-1,-1,1,1,-1]
def t4128 := AffineClosure.positive t4127 l4127
def l4128 : Linear 13 := ![-1,1,-1,-1,1,1,1,1,-1,1,-1,-1,1]
def t4129 := AffineClosure.positive t4128 l4128
def l4129 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t4130 := AffineClosure.positive t4129 l4129
def l4130 : Linear 13 := ![1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1,-1]
def t4131 := AffineClosure.positive t4130 l4130
def t4132 := AffineClosure.negative t4130 l4130
def l4132 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t4133 := AffineClosure.positive t4132 l4132
def t4134 := AffineClosure.negative t4132 l4132
def t4135 := AffineClosure.negative t4129 l4129
def l4135 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t4136 := AffineClosure.positive t4135 l4135
def l4136 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t4137 := AffineClosure.positive t4136 l4136
def l4137 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,-1,-1,1,-1]
def t4138 := AffineClosure.positive t4137 l4137
def t4139 := AffineClosure.negative t4137 l4137
def t4140 := AffineClosure.negative t4136 l4136
def t4141 := AffineClosure.negative t4135 l4135
def l4141 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4142 := AffineClosure.positive t4141 l4141
def t4143 := AffineClosure.negative t4141 l4141
def l4143 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t4144 := AffineClosure.positive t4143 l4143
def t4145 := AffineClosure.negative t4143 l4143
def t4146 := AffineClosure.negative t4128 l4128
def l4146 : Linear 13 := ![1,-1,-1,1,-1,1,1,1,-1,1,-1,-1,1]
def t4147 := AffineClosure.positive t4146 l4146
def t4148 := AffineClosure.negative t4146 l4146
def l4148 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t4149 := AffineClosure.positive t4148 l4148
def t4150 := AffineClosure.negative t4148 l4148
def l4150 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t4151 := AffineClosure.positive t4150 l4150
def l4151 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,1]
def t4152 := AffineClosure.positive t4151 l4151
def l4152 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t4153 := AffineClosure.positive t4152 l4152
def t4154 := AffineClosure.negative t4152 l4152
def t4155 := AffineClosure.negative t4151 l4151
def t4156 := AffineClosure.negative t4150 l4150
def l4156 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t4157 := AffineClosure.positive t4156 l4156
def t4158 := AffineClosure.negative t4156 l4156
def l4158 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t4159 := AffineClosure.positive t4158 l4158
def t4160 := AffineClosure.negative t4158 l4158
def t4161 := AffineClosure.negative t4127 l4127
def l4161 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t4162 := AffineClosure.positive t4161 l4161
def l4162 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t4163 := AffineClosure.positive t4162 l4162
def l4163 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,-1]
def t4164 := AffineClosure.positive t4163 l4163
def t4165 := AffineClosure.negative t4163 l4163
def t4166 := AffineClosure.negative t4162 l4162
def t4167 := AffineClosure.negative t4161 l4161
def l4167 : Linear 13 := ![1,-1,-1,1,1,1,1,-1,-1,1,-1,-1,1]
def t4168 := AffineClosure.positive t4167 l4167
def l4168 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t4169 := AffineClosure.positive t4168 l4168
def t4170 := AffineClosure.negative t4168 l4168
def l4170 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t4171 := AffineClosure.positive t4170 l4170
def l4171 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t4172 := AffineClosure.positive t4171 l4171
def t4173 := AffineClosure.negative t4171 l4171
def l4173 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t4174 := AffineClosure.positive t4173 l4173
def l4174 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t4175 := AffineClosure.positive t4174 l4174
def t4176 := AffineClosure.negative t4174 l4174
def t4177 := AffineClosure.negative t4173 l4173
def t4178 := AffineClosure.negative t4170 l4170
def l4178 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t4179 := AffineClosure.positive t4178 l4178
def t4180 := AffineClosure.negative t4178 l4178
def l4180 : Linear 13 := ![1,-1,-1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t4181 := AffineClosure.positive t4180 l4180
def t4182 := AffineClosure.negative t4180 l4180
def t4183 := AffineClosure.negative t4167 l4167
def l4183 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,-1,1,1]
def t4184 := AffineClosure.positive t4183 l4183
def l4184 : Linear 13 := ![1,1,-1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t4185 := AffineClosure.positive t4184 l4184
def t4186 := AffineClosure.negative t4184 l4184
def t4187 := AffineClosure.negative t4183 l4183
def l4187 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t4188 := AffineClosure.positive t4187 l4187
def t4189 := AffineClosure.negative t4187 l4187
def l4189 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t4190 := AffineClosure.positive t4189 l4189
def t4191 := AffineClosure.negative t4189 l4189
def l4191 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t4192 := AffineClosure.positive t4191 l4191
def l4192 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t4193 := AffineClosure.positive t4192 l4192
def t4194 := AffineClosure.negative t4192 l4192
def t4195 := AffineClosure.negative t4191 l4191
def l4195 : Linear 13 := ![-1,-1,1,1,-1,1,1,1,1,-1,-1,-1,1]
def t4196 := AffineClosure.positive t4195 l4195
def t4197 := AffineClosure.negative t4195 l4195
def l4197 : Linear 13 := ![1,1,-1,1,1,-1,-1,1,-1,1,-1,-1,1]
def t4198 := AffineClosure.positive t4197 l4197
def t4199 := AffineClosure.negative t4197 l4197
def l4199 : Linear 13 := ![1,-1,-1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t4200 := AffineClosure.positive t4199 l4199
def t4201 := AffineClosure.negative t4199 l4199
end W113Vega13.C08

namespace W113Vega13.C08.N4121
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4121.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x47f41,0x101201010001,[.raw 2 0x377ddfd 23 0x12d0214370f32142f012b0f271e24021f181402104b13]⟩,⟨2,0x3562d,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012f020904]⟩,⟨2,37294,0x210010001111,[.raw 2 0x3df7f55 12 0x13502030401330130012f06]⟩,⟨2,63409,0x101201010011,[.raw 2 0x377ddf5 8 0x12d020104013102]⟩,⟨2,26582,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04012c02]⟩,⟨2,58217,0x110010001211,[.raw 2 0x35f7f75 10 0x1350203040133020604]⟩,⟨2,5581,0x1001100111200,[.raw 2 0x1f5f57f 21 0x133020304143814371436012b101f021e0a0e410f]⟩,⟨2,38818,0x200100110100,[.raw 2 0x3fdf5df 18 0x13801360133022402030a0130020c020306]⟩,⟨2,32296,0x200100111100,[.raw 2 0x3fdf55f 16 0x13801360133022404030a0130020c04]⟩,⟨2,72383,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,65912,0x1001100110200,[.raw 2 0x1f5f5ff 31 0x1330202ac380293370293360b2b0126322301fa1f0a1a780e0da403078415]⟩,⟨2,40605,0x110001020011,[.raw 2 0x35fdff5 24 0x13802012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,24997,0x210001010011,[.raw 2 0x3dfddf5 23 0x138020a360532052f052d021f0218041402120a0c0f13]⟩,⟨2,20514,0x210101010001,[.raw 2 0x3ddddfd 16 0x1380131012d060136020c0203020108]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4121.length) := [(7267,0,0),(12252,0,1),(13016,0,2),(13274,0,3),(12230,0,4),(12267,0,5),(13409,0,6),(14258,0,7),(13496,0,8),(13166,0,9),(13968,0,10),(13362,0,11),(14171,0,12),(7115,1,1),(13442,1,2),(13310,1,3),(13820,1,4),(13645,1,5),(13163,1,6),(13188,1,7),(13330,1,8),(13354,1,9),(12438,1,10),(13068,1,11),(12391,1,12),(0x135468,1,36),(58035,1,55),(6686,2,2),(13234,2,3),(13327,2,4),(13313,2,5),(13105,2,6),(13123,2,7),(13171,2,8),(13159,2,9),(13076,2,10),(13388,2,11),(13171,2,12),(6598,3,3),(13231,3,4),(13202,3,5),(13257,3,6),(13219,3,7),(13202,3,8),(13245,3,9),(13265,3,10),(13261,3,11),(13193,3,12),(0x7ffc9,3,16),(0x7a002,3,17),(53640,3,20),(0xa3a21,3,28),(0x81160,3,32),(0x8987e,3,37),(0x25a986,3,47),(0xf2f51,3,51),(7376,4,4),(14071,4,5),(13289,4,6),(12324,4,7),(13474,4,8),(12933,4,9),(12471,4,10),(12543,4,11),(13021,4,12),(7212,5,5),(13238,5,6),(11939,5,7),(12648,5,8),(13578,5,9),(12743,5,10),(13301,5,11),(12868,5,12),(6919,6,6),(13219,6,7),(13309,6,8),(13521,6,9),(13093,6,10),(13087,6,11),(13534,6,12),(0x32857,6,51),(7366,7,7),(13656,7,8),(13125,7,9),(13743,7,10),(13207,7,11),(13035,7,12),(6947,8,8),(12740,8,9),(13346,8,10),(12700,8,11),(13294,8,12),(7000,9,9),(13214,9,10),(13484,9,11),(12832,9,12),(7163,10,10),(13298,10,11),(13505,10,12),(7031,11,11),(13437,11,12),(7260,12,12),(0x29206,13,55),(0x1e05e,15,56),(0x464e1,16,55),(0x2518b,16,56),(0xabc3f,18,56),(0x7ca33,19,56),(0x378a9,20,39),(25874,20,43),(0x728c8,20,55),(15984,21,44),(0x40f95,21,45),(0x25a66,21,54),(0x52682,21,56),(38730,22,24),(0x4106a,22,25),(0x9d9c5,22,45),(0xc698e,22,47),(0x2179e,22,54),(0xe02e5,24,36),(17940,24,43),(0x5fc84,24,55),(42461,25,31),(6745,25,33),(9073,25,43),(0x62560,25,45),(27290,25,56),(0x3453e,29,45),(0x44433,30,55),(0x2f5d9,30,56),(0x9a72a,31,36),(0x2d54a,31,52),(0x1c97f,33,47),(0x44971,35,45),(0x99210,35,54),(0x52849,35,56),(0x2f4f10,36,36),(0x3fdb38,36,47),(0xb1f7b,36,48),(0x34169,36,52),(0x326b2c,36,54),(0x2d750f,36,56),(19338,38,55),(0x543a4,39,39),(8126,40,56),(8468,43,44),(23524,43,47),(80722,43,48),(52602,43,52),(0x1ada85,44,45),(0x11f43b,44,51),(0x616aa,45,51),(0x649d4,47,47),(0x126cdf,47,51),(0x828a9,47,54),(0x38b9d,47,55),(0x38777,49,54),(0xa8d01,51,51),(5677,54,55),(62784,55,55),(0xa94f9,55,56),(91152,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(440,![3,19,16,0,-6,-14,-3,5,-5,-19,-40,31,21]),(109,![7,-32,0,0,-12,28,5,-40,-34,16,9,29,35]),(231,![40,-25,-5,0,-34,-34,1,32,7,-5,26,6,19]),(485,![7,-17,-2,0,35,-4,11,-19,28,-35,-1,-27,40]),(1166,![10,6,-10,0,2,-2,40,7,0,27,-19,-10,8])]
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
theorem conclusion : AffineWireTree.Solves t4121 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4121

namespace W113Vega13.C08.N4123
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4123
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4123.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0xeaf1aa54c70b47537eeebbec,0x1001010101120,[.raw 2 0x1f7775f 25 0x1390214370f350532192f012b05271e24021f1a1d14034115]⟩,⟨2,0x48528be22334bf24c77441c0,0x1001010201110,[.raw 2 0x1f77f57 29 0x13902193719341931192f192d022b022a642464230a20141d141c7d19]⟩,⟨2,0x3d014df48b3f28a5549539a,0x110101210001,[.raw 2 0x35dddfd 29 0x193719341931192f192d022b022a642464230a20141d141c7d19013902]⟩,⟨2,0x17e42239609544fe389187348,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,0x366cc48e734a496b293e7286,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04012c02]⟩,⟨2,0x6a8594ef261e28bb81de49a0,0x110101010021,[.raw 2 0x35dddfd 25 0x14370f350532192f012b05271e24021f1a1d14034115013902]⟩,⟨2,0x125cf72a59c7561477f9158,0x1010010121110,[.raw 2 0x1df7757 29 0x2839283728340f33192f0a2e012b0a21041d02180c143c032d19012d02]⟩,⟨2,0x6d2dc7979587f7a24d90e684,0x1010210101100,[.raw 2 0x1df775f 8 0x13102012d020104]⟩,⟨2,0x2050498c79aee281464cd0e2,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x600f3b6102b77ad08affbd92,0x102101010001,[.raw 2 0x37dddfd 10 0x12d0201390131012e06]⟩,⟨2,0x1fe318d4df0e97079872c350,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xc46dc90b309b3ef2c38de92,0x110010000211,[.raw 2 0x35f7ff5 10 0x1350201330206020306]⟩,⟨2,0xa76350bf3b528e8e888a014e,0x1001010121100,[.raw 2 0x1f7775f 30 0x1939012b0126190714370f350532192f012b05271e24021f1a1d14034115]⟩,⟨2,0x1188ac57d84bbfcf16080338,0x1100101211000,[.raw 2 0x17ddd7f 21 0x12f021436012b0f27021e081d0816081502142811]⟩,⟨2,0x2bffc53064214bdc7d0dc004,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1330203040135020604]⟩,⟨2,0x5b1c78d74ce06df5e02bb9e6,0x1200100110100,[.raw 2 0x1fdf5df 12 0x1350133012f060130020304]⟩,⟨2,0x1971961b70fbcd2ac0ca7086,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,0x6b71598cf1199d7fa7189204,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x54e94e01f4a59df0edbd138,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x6a1e9ba2eeb38fa99f7e724,0x1000120111100,[.raw 2 0x1fdf55f 27 0xa390f37053405320f2f012b1e240220041f141802103717013002]⟩,⟨2,0x1c2e31ebf3368e31934064f8,0x110121010001,[.raw 2 0x35dddfd 28 0x4b370196344b2d022b02290526019624321f1e1d1e17029315013902]⟩,⟨2,0xb1e935c5c3781af3f51527a6,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x741e3075bbf900af673d559a,0x100101210001,[.raw 2 0x37dddfd 14 0x12d022402230601390131012e06]⟩,⟨2,0x3845dd6b87dc17145676fb2c,0x110011000211,[.raw 2 0x35f5ff5 10 0x1350206040133020304]⟩,⟨2,0x27359a72a2ac99fd90cdb0b4,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013802]⟩,⟨2,0x2f2445789d519ad37fb94c48,0x110120011001,[.raw 2 0x35dfd7d 34 0x7d380293347d2f062b01283c1f3c1d0a1832140a1002ac0302ac1701390137012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4123.length) := [(0x3ffd8c7be2be0ca097a8c584,3,40),(0x3ae4a5eaa16e0227419eb900,13,14),(0x2de437fe18295157481292d2,13,43),(0x3b2e82e6c471a206b890c5bc,14,25),(0x370ae853d19f423c14095ca0,14,47),(0x134a64ba1f72509d2db7892ca,14,55),(0x776af547f321a3ed505cfe48,15,36),(0x94679cc43ad3a7c079b83d8,16,16),(0x3b3fda1f28997fd5ee290e94,16,32),(0x17dbd4775e37a5bd9ee74d3a,16,47),(0x6e810e92f7a9f9450654b948,16,49),(0x50e1e0a9d82db691c6b434586,17,47),(0x274fa0638ac695336a1de2150,18,35),(0x1633807490129b069489c63e,20,54),(0x7473fad62faecb7320b2ad1c,20,55),(0x129ca06592093e1a0e8235910,22,25),(0xcf8a1678570864bc1e49cfa0,22,47),(0x23bbbd64e754442d0558e2ac,23,52),(0x2412cbe4b76e24c33376a836,23,54),(0x1efa8e44a1919673f14f5edfc,24,39),(0x142e02f1862ced278a5da4f6,24,43),(0x2840f07b1c15d1d3ac70c2a6,24,54),(0xa9105f1f98715d1c50c36a0c,24,55),(0x6a9a718195372ade8c97b0a8,25,48),(0x2ffce023ec9fe636d4ef7208,25,57),(0xa509750c9d1f8d790ad2480,26,43),(0x365f8dc6aa3a7586384312d4,26,54),(0xaafb30d81f04e916f4a660e0,26,55),(0x13386d2911e3027686fbd9ae,27,39),(0x11eb32b6967146bb5345b57ce,27,54),(0x19a723871315d083bc5f9159c,27,55),(0x19a2bd52e057c654de438c08c,29,29),(0x418a5b9d8cef01f6971fcba76,29,45),(0xd50290a479327d8c1df23bd8,31,31),(0x3a99ba6d542903e4c87d5710,31,32),(0x8ae7e516e8fbcf2b9108f202,31,39),(0x2484e897fdfb030ff6362ec2,31,43),(0x17e0886f22b6ec9e8ca05e674,31,52),(0x18ec44c94f571eae76188e098,31,55),(0x4ea3e7bbbbcdf25cceb6b44,32,42),(0xd02bca179327968103827fe,32,51),(0x9810bee7b695c8267e82b50a,32,56),(0x4778072cf9f4e5bd70483c08,33,36),(0x3a057f148d0a0e9085ec299fc,33,47),(0x5757d8a8e3362b472c0c2086,33,52),(0x77e8234d955b1fef705bc5c,35,42),(0x11445766645c3aa3ac9b2ae0,36,38),(0xd552860ca137978444ec5d,38,43),(0x3ade34d318810138ac92b17,38,49),(0xb80c26613aa936c7839210b,38,55),(0x2adee8e9eb190df8152baf1,40,43),(0x1abe96b5812b4bb579548f57,40,48),(0x969c27baa6ec19f0648d065,40,49),(0x142d2dc775872352b4ce76fd,40,52),(0x17da079d3586f0bb86e468eb,40,55),(0x13251b9ff795e7b8ae92287a,41,45),(0x639c8af45618fe42065e12fa,42,47),(0x233227d07549b6c236cdf972,42,52),(0x12629e2216a75e57d2077f4e,42,57),(0x15fe36517c32af0f64768b3,43,43),(0x4330fb646420b3c0f7a33d5,43,44),(0x99f1e56ecce45eb0902f2255,43,47),(0x226623cbfb05386653d0e02,43,50),(0x15e8f28e1965648aeb5cca,43,52),(0x41fc299d839eaa2e7259238e,43,54),(0x2c6d1425f146768251b071cb3,50,50)]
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
theorem conclusion : AffineWireTree.Solves t4123 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4123

namespace W113Vega13.C08.N4125
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4125
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4125.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4be99,0x120101010001,[.raw 2 0x37dddfd 8 0x13902013a022304]⟩,⟨2,13729,0x210010000111,[.raw 2 0x3df7fd5 10 0x135020138012f012e06]⟩,⟨2,63000,0x210010001111,[.raw 2 0x3df7f55 12 0x13502030401330130012f06]⟩,⟨2,97731,0x1021010101110,[.raw 2 0x1f77757 8 0x13a022304013902]⟩,⟨2,22160,0x1001210101110,[.raw 2 0x1f77757 8 0x138020104013902]⟩,⟨2,2649,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,64714,0x110010000211,[.raw 2 0x35f7ff5 10 0x1350201330206020306]⟩,⟨2,83731,0x110011000211,[.raw 2 0x35f5ff5 10 0x1350206040133020304]⟩,⟨2,9710,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,40243,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,15549,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1330203040135020604]⟩,⟨2,0x1f9b2,0x1200100110100,[.raw 2 0x1fdf5df 12 0x1350133012f060130020304]⟩,⟨2,4602,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,83290,0x1012010101110,[.raw 2 0x1df7757 8 0x13a022304012d02]⟩,⟨2,6923,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,51576,0x110201010001,[.raw 2 0x35fddfd 8 0x139020138020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4125.length) := [(2456,0,0),(5242,0,1),(5097,0,2),(4736,0,3),(5279,0,4),(5105,0,5),(4838,0,6),(5058,0,7),(5464,0,8),(4875,0,9),(4659,0,10),(4923,0,11),(5262,0,12),(2395,1,1),(4981,1,2),(5272,1,3),(5048,1,4),(5050,1,5),(0x1b92ea,1,6),(5046,1,7),(4637,1,8),(5063,1,9),(5163,1,10),(5211,1,11),(4942,1,12),(0x14314f,1,14),(0xb9348,1,29),(34661,1,42),(0x270be9,1,45),(0x216ee5,1,47),(0x4459d,1,48),(0xa8c75,1,54),(0x94685,1,56),(0x155556,1,57),(0x18825f,1,58),(1874,2,2),(5138,2,3),(4779,2,4),(6077,2,5),(4763,2,6),(4895,2,7),(4553,2,8),(6095,2,9),(5734,2,10),(4334,2,11),(5201,2,12),(2416,3,3),(5008,3,4),(5161,3,5),(4786,3,6),(5027,3,7),(5523,3,8),(5048,3,9),(4858,3,10),(5040,3,11),(5257,3,12),(0xccd73,3,16),(0xa80a4,3,22),(79104,3,31),(0x5290ec,3,36),(42739,3,40),(87747,3,42),(0x22b71,3,48),(0x14bb9f,3,50),(0x18b9ae,3,52),(0x1f9262,3,55),(2509,4,4),(5064,4,5),(5026,4,6),(5073,4,7),(4778,4,8),(5353,4,9),(5263,4,10),(4953,4,11),(4876,4,12),(2105,5,5),(5484,5,6),(5163,5,7),(5163,5,8),(4328,5,9),(4851,5,10),(5741,5,11),(4824,5,12),(1878,6,6),(5134,6,7),(5872,6,8),(5354,6,9),(5009,6,10),(4099,6,11),(5465,6,12),(0x1e4e7,6,47),(2483,7,7),(4995,7,8),(5152,7,9),(5069,7,10),(5045,7,11),(5076,7,12),(1944,8,8),(5489,8,9),(5817,8,10),(5327,8,11),(4573,8,12),(2058,9,9),(4355,9,10),(5669,9,11),(5062,9,12),(2159,10,10),(5318,10,11),(5361,10,12),(2059,11,11),(5361,11,12),(2403,12,12),(0x4c279,12,25),(0x2781a8,12,35),(68476,18,55),(57639,19,54),(17299,22,43),(0xa7dd1,22,54),(0x81c40,22,55),(51941,22,58),(25512,25,43),(33474,25,46),(0x32317,25,58),(89415,29,54),(88410,29,55),(7587,31,32),(0x60e62,31,47),(0x241ed,31,52),(0xc3994,32,36),(59283,33,36),(0x4d2d6,33,47),(0x1f9e1,35,43),(0x1cdd31,35,47),(0x785f0,35,54),(0x1b2845,35,58),(0x2cbe9,36,43),(0x256a91,36,46),(0x9ac42,36,47),(0x1071dc,36,52),(0x17dda5,36,54),(0x343185,36,55),(0x296d0f,36,58),(0x5f09c,39,54),(47941,42,54),(57140,42,55),(90725,43,47),(47982,43,48),(76310,43,53),(0x7abe5,45,46),(0x193abf,45,52),(0x45904,46,56),(0x191903,47,51),(0x89a67,47,54),(0x34473,47,55),(0x1299f6,47,56),(0x2d165,48,55),(0x5ad89,50,55),(0x5365b,51,54),(0xa6e4e,53,55),(0x8481a,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x28b81,![1,0,1,0,-1,0,-2,-2,-2,0,1,2,4]),(200,![3,0,-40,1,-7,30,-19,-3,-11,34,21,-29,4]),(2271,![17,-14,-7,14,-7,-7,36,-2,-40,7,21,19,-19]),(117,![9,-38,8,40,12,9,-13,20,-15,-22,-13,-22,11]),(1642,![22,15,29,11,-26,-40,-40,19,2,7,37,-17,-23])]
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
theorem conclusion : AffineWireTree.Solves t4125 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4125

namespace W113Vega13.C08.N4126
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4126.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,60101,0x1001210101100,[.raw 2 0x1f7775f 32 0x138020f3a23370f341432192f012b05275a240621021f321d14031e01018c1b]⟩,⟨2,73224,0x1001210101110,[.raw 2 0x1f77757 8 0x138020104013902]⟩,⟨2,0x343f6,0x110201010001,[.raw 2 0x35fddfd 8 0x139020138020104]⟩,⟨2,6453,0x110201010011,[.raw 2 0x35fddf5 32 0xf3a23370f341432192f012b05275a240621021f321d14031e01018c1b013802]⟩,⟨2,47968,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013802]⟩,⟨2,51162,0x1201101111000,[.raw 2 0x1f5d57f 10 0x138012f012e06013502]⟩,⟨2,0x19e5a,0x210010000111,[.raw 2 0x3df7fd5 10 0x135020138012f012e06]⟩,⟨2,45243,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,63994,0x1200100110100,[.raw 2 0x1fdf5df 12 0x1350133012f060130020304]⟩,⟨2,905,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,35646,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1330203040135020604]⟩,⟨2,90979,0x101201010011,[.raw 2 0x377ddf5 8 0x12d020104013102]⟩,⟨2,56177,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x1330201350206020306]⟩,⟨2,91464,0x1002100110100,[.raw 2 0x1fdf5df 8 0x133020130020304]⟩,⟨2,56604,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4126.length) := [(2872,0,0),(4780,0,1),(5145,0,2),(5494,0,3),(5342,0,4),(4852,0,5),(5041,0,6),(5887,0,7),(5193,0,8),(4554,0,9),(5702,0,10),(5136,0,11),(5244,0,12),(3014,1,1),(5708,1,2),(5276,1,3),(5443,1,4),(5676,1,5),(5592,1,6),(4666,1,7),(5324,1,8),(5910,1,9),(4714,1,10),(5723,1,11),(5532,1,12),(85443,1,17),(75941,1,33),(0x5ad8b,1,45),(0x22e99b,1,46),(0x2de919,1,47),(0x153b35,1,54),(0x177a94,1,55),(2923,2,2),(5273,2,3),(5420,2,4),(5100,2,5),(5311,2,6),(5136,2,7),(5186,2,8),(5264,2,9),(4763,2,10),(5931,2,11),(5765,2,12),(2615,3,3),(5468,3,4),(5307,3,5),(5260,3,6),(5285,3,7),(5293,3,8),(5298,3,9),(5283,3,10),(5291,3,11),(5316,3,12),(0xb102b,3,13),(0x30f47,3,14),(0x499a5,3,18),(0x18ea7,3,19),(0x82010,3,25),(0x574489,3,36),(43939,3,43),(0x2a1bf0,3,47),(0x22c7f,3,50),(0x136762,3,52),(0x1138e8,3,58),(2788,4,4),(5184,4,5),(5275,4,6),(5209,4,7),(5219,4,8),(5191,4,9),(5133,4,10),(5401,4,11),(5332,4,12),(3019,5,5),(5697,5,6),(4819,5,7),(5601,5,8),(6249,5,9),(5431,5,10),(5049,5,11),(4996,5,12),(2768,6,6),(4968,6,7),(5416,6,8),(5782,6,9),(5216,6,10),(5290,6,11),(5245,6,12),(0x5ba3b,6,25),(3036,7,7),(5252,7,8),(4583,7,9),(5737,7,10),(5153,7,11),(5371,7,12),(2738,8,8),(5564,8,9),(5465,8,10),(5123,8,11),(5157,8,12),(3212,9,9),(5179,9,10),(5217,9,11),(5164,9,12),(3002,10,10),(4660,10,11),(4936,10,12),(3013,11,11),(5870,11,12),(2888,12,12),(95885,12,43),(0xfa4d2,12,46),(8758,12,52),(0x7f82d,12,55),(0x1d9486,12,58),(15575,14,25),(7227,14,52),(0x21742,14,58),(0x18e04,16,55),(0x36894,20,45),(60591,20,51),(71719,22,46),(0x4565a,22,47),(0x330c9,25,45),(0x546d3,25,46),(0x5919a,25,51),(0x2f313,25,54),(65928,29,45),(0x1950d,29,51),(6089,31,43),(0x71deb,32,36),(0x8c1ee,32,56),(0x4f676,32,58),(0x50d0a,33,58),(0x62e86,36,39),(0x22f68,36,43),(0x10b512,36,47),(0x21f2e0,36,54),(0x16fb80,36,55),(1402,42,43),(7032,43,45),(84408,43,56),(0x26a1d,45,46),(0x12d318,46,56),(0x1ceb08,46,58),(0x7d409,47,50),(0x16bd72,47,51),(86915,47,53),(0x50b93,47,55),(0x222f9e,47,56),(0x8ad6d,47,58),(0x6a54e,48,55),(0xb4a26,50,55),(20049,50,58),(0x8c75f,51,51),(0xb1228,52,58),(0x4aa05,53,53),(0x1787af,54,56),(0x67313,55,55),(0x26b388,55,56),(0x73e2d,55,58),(0x1f5c55,57,58),(0x439d6,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(420,![1,13,33,0,8,-30,-9,3,-15,-24,-32,40,32]),(0x19be8,![0,3,-1,0,1,1,-1,3,2,-2,-4,-2,-3]),(192,![30,-36,-12,0,-4,-26,-18,38,-4,-40,24,-12,-1]),(0x5b909,![1,-1,-1,0,1,2,-2,2,-4,3,-3,-2,3])]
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
theorem conclusion : AffineWireTree.Solves t4126 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4126

namespace W113Vega13.C08.N4131
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4131
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4131.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x39986,0x2101001010011,[.raw 2 0x377ddf5 6 0x13a02013102]⟩,⟨2,0x22268,0x1201001010011,[.raw 2 0x1f7ddf5 30 0x13a02643b4b364b34012a322704261e20281f0a1e0a1628141e0f02c519]⟩,⟨2,0x4e3e4,0x1101001010021,[.raw 2 0x177ddfd 6 0x13a02012702]⟩,⟨2,57538,0x1200100111100,[.raw 2 0x1fdf55f 21 0x138013602330132022f0224040302010311013002]⟩,⟨2,34396,0x1200100110100,[.raw 2 0x1fdf5df 12 0x1350133012f060130020304]⟩,⟨2,16216,0x1002100110100,[.raw 2 0x1fdf5df 8 0x133020130020304]⟩,⟨2,54806,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,33103,0x110001020111,[.raw 2 0x35fdfd5 14 0x138020602010601390137013106]⟩,⟨2,20609,0x1010210101100,[.raw 2 0x1df775f 8 0x13102012d020104]⟩,⟨2,65374,0x1001011120010,[.raw 2 0x1f757f7 24 0x13902503869375031012b012a012634210a160a0f01d213]⟩,⟨2,21683,0x1001011121010,[.raw 2 0x1f75777 28 0x1390203046438193732331931012b012a3224141f141d0a0f019615]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4131.length) := [(9099,0,0),(18644,0,1),(18627,0,2),(18560,0,3),(18452,0,4),(18602,0,5),(18657,0,6),(18564,0,7),(18623,0,8),(19002,0,9),(18921,0,10),(18594,0,11),(18421,0,12),(9288,1,1),(18511,1,2),(18587,1,3),(18817,1,4),(18424,1,5),(18563,1,6),(18794,1,7),(18560,1,8),(18470,1,9),(18399,1,10),(18769,1,11),(18363,1,12),(9183,2,2),(18554,2,3),(19055,2,4),(18207,2,5),(18514,2,6),(18931,2,7),(18546,2,8),(18494,2,9),(18272,2,10),(18846,2,11),(18046,2,12),(9332,3,3),(18529,3,4),(18648,3,5),(18645,3,6),(18611,3,7),(18649,3,8),(18632,3,9),(18608,3,10),(18641,3,11),(18648,3,12),(0xa6761,3,14),(0x43b96,3,24),(0x349c2,3,25),(50317,3,38),(0x215c5,3,43),(0xe2f48,3,47),(0x3eab80,3,49),(0x97525,3,51),(0x1a5376,3,56),(9250,4,4),(18578,4,5),(18618,4,6),(18652,4,7),(18536,4,8),(18461,4,9),(18474,4,10),(18562,4,11),(18671,4,12),(9329,5,5),(18650,5,6),(18408,5,7),(18679,5,8),(19041,5,9),(19031,5,10),(18545,5,11),(18465,5,12),(9284,6,6),(18612,6,7),(18623,6,8),(18585,6,9),(18624,6,10),(18591,6,11),(18659,6,12),(0x19fdb7,6,24),(0x945d6,6,26),(0x2950cb,6,29),(0x162fd2,6,30),(0x20a34b,6,33),(10977,6,39),(0x2ab01,6,43),(0x103021,6,44),(0x4a91b4,6,46),(0x6b5866,6,54),(0x297032,6,57),(9543,7,7),(18525,7,8),(17993,7,9),(17901,7,10),(18901,7,11),(18623,7,12),(9330,8,8),(18646,8,9),(18697,8,10),(18572,8,11),(18708,8,12),(9387,9,9),(19093,9,10),(18215,9,11),(19130,9,12),(0x53ed3,9,43),(9705,10,10),(18190,10,11),(18960,10,12),(9371,11,11),(18738,11,12),(9051,12,12),(0x58e2a,12,43),(0x272b4c,12,57),(0x107ab4,14,39),(7624,18,43),(5128,20,20),(90903,20,21),(70041,20,49),(0x6d1c0,20,51),(13750,21,43),(63089,24,29),(0x7c62d,24,57),(0x8f729,24,59),(63805,29,59),(0x54467,30,59),(0x25751,31,57),(64515,33,45),(0xd9bf9,33,59),(0x562df,35,58),(0x11f5ec,36,52),(0xb5a67,36,54),(0x31a08a,36,56),(0x984af,36,57),(0x8a905,36,59),(2644,38,43),(0x2b184,39,45),(49976,39,49),(0x81288,39,52),(0x14a31b,39,59),(1897,40,43),(39810,43,45),(16350,43,49),(11866,43,51),(36257,43,56),(4863,43,59),(0x4f5f7,47,47),(0xaea95,47,56),(0x5d7ed,48,58),(0x10dba5,49,51),(0x7bd06,51,51),(0x362b2,51,59),(0x11b87b,52,56),(0x1975b6,52,57),(0xb5989,52,59),(25854,53,58),(0xb992a,53,59),(0x169941,54,56),(0xb9362,54,57),(0x58519,54,58),(0x56f8a,54,59),(0x4adef,55,56),(0xdac36,56,56),(94847,56,57),(0xd78f3,56,58),(78390,57,58),(0x211e77,57,59),(0x123bed,58,58),(0xfe861,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(404,![10,-12,-17,0,-5,18,0,-33,5,29,40,-20,11]),(1305,![20,11,28,0,-11,17,0,-13,-3,-26,-9,-14,40])]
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
theorem conclusion : AffineWireTree.Solves t4131 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4131

namespace W113Vega13.C08.N4133
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4133
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4133.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2deb9,0x2101001010011,[.raw 2 0x377ddf5 6 0x13a02013102]⟩,⟨2,0x3821a,0x110101020001,[.raw 2 0x35ddffd 12 0x13c02013901350133040308]⟩,⟨2,0x1afaa,0x110101021001,[.raw 2 0x35ddf7d 14 0x13c020304013901350133020308]⟩,⟨2,2545,0x1201001010011,[.raw 2 0x1f7ddf5 28 0x13a020f3814373c360534233102282d271020101f021c1410019617]⟩,⟨2,18821,0x1201001011011,[.raw 2 0x1f7dd75 29 0x13a0203044b3c053946360535143419332331012a2327081e0e107d17]⟩,⟨2,30551,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,15003,0x1200100111100,[.raw 2 0x1fdf55f 21 0x138013602330132022f0224040302010311013002]⟩,⟨2,70782,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013502]⟩,⟨2,68329,0x1201101110000,[.raw 2 0x1f5d5ff 12 0x1330130012f060135020304]⟩,⟨2,22928,0x1100101211000,[.raw 2 0x17ddd7f 21 0x12f021436012b0f27021e081d0816081502142811]⟩,⟨2,45227,0x1001010120110,[.raw 2 0x1f777d7 14 0x13901350133020308013c020304]⟩,⟨2,34757,0x1001010121110,[.raw 2 0x1f77757 12 0x13901350133040308013c02]⟩,⟨2,95686,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,17099,0x210010001111,[.raw 2 0x3df7f55 12 0x13502030401330130012f06]⟩,⟨2,15024,0x110020001111,[.raw 2 0x35fff55 12 0x13502030401390131012d06]⟩,⟨2,34738,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4133.length) := [(8323,0,0),(15562,0,1),(15784,0,2),(15841,0,3),(15535,0,4),(15025,0,5),(15763,0,6),(16327,0,7),(14990,0,8),(15046,0,9),(16599,0,10),(16550,0,11),(14425,0,12),(7693,1,1),(16088,1,2),(15847,1,3),(16205,1,4),(16111,1,5),(15815,1,6),(15397,1,7),(15846,1,8),(15940,1,9),(15411,1,10),(15588,1,11),(16459,1,12),(0x254b39,1,54),(7378,2,2),(15780,2,3),(15597,2,4),(16234,2,5),(15811,2,6),(15461,2,7),(16251,2,8),(16066,2,9),(16107,2,10),(15952,2,11),(15443,2,12),(7893,3,3),(15838,3,4),(15831,3,5),(15814,3,6),(15785,3,7),(15796,3,8),(15809,3,9),(15787,3,10),(15771,3,11),(15828,3,12),(0x6029d,3,19),(36788,3,25),(0x1e4d94,3,39),(0x21a17,3,43),(0x310e5f,3,47),(0x10e429,3,53),(0x82023,3,54),(0x699888,3,57),(7705,4,4),(15911,4,5),(15782,4,6),(15788,4,7),(16142,4,8),(16035,4,9),(15948,4,10),(15895,4,11),(15698,4,12),(8109,5,5),(15826,5,6),(15635,5,7),(16421,5,8),(16382,5,9),(15036,5,10),(15141,5,11),(16990,5,12),(7892,6,6),(15840,6,7),(15817,6,8),(15794,6,9),(15814,6,10),(15750,6,11),(15840,6,12),(0x87875,6,16),(0x1b31f,6,20),(0x27a12,6,30),(0x3f00e,6,39),(0x772961,6,46),(0x5a8dc,6,53),(0x2521af,6,54),(7866,7,7),(15336,7,8),(15389,7,9),(16322,7,10),(16439,7,11),(14908,7,12),(8197,8,8),(16407,8,9),(14945,8,10),(15126,8,11),(17177,8,12),(8137,9,9),(15063,9,10),(15290,9,11),(16949,9,12),(8033,10,10),(16251,10,11),(14902,10,12),(7848,11,11),(15515,11,12),(8188,12,12),(0x4b6757,12,35),(57282,12,43),(4327,14,43),(0x375dc,20,47),(0xed3ea,21,57),(4086,22,43),(0x20da6,22,47),(0x2df34,22,56),(42093,24,35),(5285,25,43),(94513,29,47),(0x1a508,31,56),(0x732f2,32,36),(0x4cb07,32,45),(3378,32,55),(24622,33,47),(0x1f3dd8,35,36),(8750,35,43),(0x5e5fe,35,45),(0xcc933,35,54),(0xe6f4a,35,55),(0x1820fd,35,56),(0x1db2b2,35,58),(0xe6e60,36,39),(0x1b93c5,36,46),(0x8d8c0,36,47),(0x2bb4e2,36,56),(0x537e8c,36,57),(0xe2d2c,39,54),(346,42,56),(16930,43,48),(65784,43,49),(41835,43,54),(50347,43,57),(0xe91f9,45,57),(0x568e1,45,58),(0x207b8,47,47),(0x9a220,47,51),(19973,47,58),(0xaaf55,48,56),(0x1bb16,51,54),(0xcbc88,51,57),(0x48a56,52,58),(0x1d288,54,56),(0x193b70,54,57),(0xf72d2,55,56),(0x64dad,55,57),(0xbf9c3,55,58),(0x356ae,56,58),(0x107aa0,57,58),(0xbccee,58,58),(0xc53f8,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2137,![13,-9,-22,0,-4,14,0,-23,4,16,40,-14,6]),(191,![13,-19,12,0,12,-9,0,12,-18,-15,5,-18,40]),(1074,![33,-11,-8,0,-6,-24,0,19,-30,-28,30,22,-40]),(1675,![3,40,-7,0,-23,-18,0,33,13,3,15,-23,9]),(1705,![6,5,-40,0,-11,10,0,-6,6,-2,22,15,-21]),(1957,![2,40,9,0,-18,-15,0,16,6,-34,-1,17,7]),(201,![7,-33,21,0,1,8,0,-34,-20,-34,20,40,13])]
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
theorem conclusion : AffineWireTree.Solves t4133 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4133

namespace W113Vega13.C08.N4134
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4134
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4134.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xec3c8232159c10f7623d1cc,0x110101010021,[.raw 2 0x35dddfd 8 0x12e022404013c02]⟩,⟨2,0xe9d6d8f26e3b148ccca1c22,0x1010210101100,[.raw 2 0x1df775f 26 0x131025f3c323a5f2d022b5a24021f141e281d02180213019615]⟩,⟨2,0x43daf745b647ca20e69cc36,0x1002010101110,[.raw 2 0x1ff7757 10 0x13c020131012e012d06]⟩,⟨2,0x8d03b1945306ce8c29ad66,0x1001010201110,[.raw 2 0x1f77f57 30 0x13c0219381931322d032b032a052802de2402de2328203c1d0a15029317]⟩,⟨2,0x2e21b1e0ce875407c7cbba,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xd42d3bd060b414fe35bc870,0x1001010101210,[.raw 2 0x1f77777 33 0x13c027d3b01e13801fa3103db2d0b2b062a03c22464210196202815640e06d217]⟩,⟨2,0x8b3d31b78e28f31433b1780,0x1001010101120,[.raw 2 0x1f7775f 8 0x13c02012e022404]⟩,⟨2,0x1117f60526be1c7501df066a,0x1101001010021,[.raw 2 0x177ddfd 6 0x13a02012702]⟩,⟨2,0x12f1a0aef7b37e231386b380,0x110100010201,[.raw 2 0x35dfdfd 28 0x6438193732331931012b012a3224141f141d0a0f019615013c020604]⟩,⟨2,0xe0a465f4fc383636a3a71e6,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x7fe1c5ac014a84bd10f89aa,0x1100101211000,[.raw 2 0x17ddd7f 21 0x12f021436012b0f27021e081d0816081502142811]⟩,⟨2,0x7949b30cfdca0c00f6d3574,0x1001010121100,[.raw 2 0x1f7775f 13 0x193c012b01261907012e022404]⟩,⟨2,0x373a92dadfa3b1b67880bea,0x1001121111000,[.raw 2 0x1f5d57f 12 0x13901370131020608013502]⟩,⟨2,0x8ccca1c015a2d4dfb10b0de,0x200100111100,[.raw 2 0x3fdf55f 31 0x413c193819371e360533232f012b0a27502404211020081d50190130020c04]⟩,⟨2,0x19245171380705117cb514be,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,0x1cce63e3bd56f77b046ec36,0x1200100110100,[.raw 2 0x1fdf5df 12 0x1350133012f060130020304]⟩,⟨2,0x8ef5e515681c6a3ee0dd242,0x1200100111100,[.raw 2 0x1fdf55f 23 0x1e3c1e380a370a331e2f012b28240e110e104b13013002]⟩,⟨2,0x205ce504f48a943760ae06c,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04012c02]⟩,⟨2,0x47890dde28136337690860a,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x708d5e8bf99518ece92bf3c,0x100101210001,[.raw 2 0x37dddfd 14 0x12d0224022306013c0131012e06]⟩,⟨2,0x4995124e71ed591c1dc9f50,0x110010000211,[.raw 2 0x35f7ff5 10 0x1350201330206020306]⟩,⟨2,0x358001ebc069ac95d05200,0x1100101121000,[.raw 2 0x17dd77f 29 0x12f02053c0f3b0538053705360530012b0a27021d021b021602141919]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4134.length) := [(0x760ab76d6ef27d789c92ce0,3,40),(0x22ad93337e178c768c7281a,3,42),(0x1bbd90453cf243294e076e6,6,38),(0x11981efaec412d48ac536de,13,43),(0x2eb921c3cf14fa5ce39acb8,14,14),(0xca148fc390539651ae4a518,14,25),(0x3221bdc8d6e7864d57a384,14,43),(0x1b058849a7c19b78ff0b810e,14,52),(0xbd96006a3c10cc0a62140b6,14,59),(0x12f77cf80a6f4e3f49a515c,16,43),(0x2a2adba79b81b0e70441f38e,16,47),(0x18982d287d9bb3c5e9d45166,16,56),(0x4ec116f1ae44b02696cb0d4,17,35),(0x47e7aaaf156c10697b5b28a4,17,47),(0x47d35cd9ae5f4cb25ab866a,17,56),(0x425ff1c1ed66aa38d4609e18,18,35),(0x27fc8fdf94d16d86a942f8a,18,43),(0x118a8b220e3aed311739f31a,18,56),(0x213b9d74aa1eb4f4c5a9398,19,43),(0xe9a15b2316fc85c49e9d34,21,31),(0x37e134c24367f0229605a0,21,49),(0x196594bb8b4cb59d79307c8,22,49),(0xb5802bd6edb36b87f19c644,23,35),(0x18a6720b9de522fe9d0911ee,23,39),(0x51d1a16be7d3455738a7664,23,46),(0x2119f2e767b0d65a86b0e14c,24,35),(0x136d87dd114c8f64a744190,25,31),(0x172f0bb5457af6e649a452c,25,38),(0x20fb40cf1603d9da83c8f136,25,45),(0x3b65a054ddb76d2db45fe36,25,54),(0xb99d4c5e807813d362bf8c6,25,55),(0x577d608c8a0c155d3eaed90,26,47),(0xbc17244dff534a982fd8676,26,52),(0x2d988a47af7ad496fcb0962,26,56),(0xa5d8aabffdd5f9ab0ad444c,28,47),(0x1ae045086ab241609ca02370,29,29),(0x641894eff4d703a77089f79a,29,45),(0x10e3e382843a180a9a42a1f0,30,31),(0x800cef2e3cd05bff984582,30,43),(0xcc05ad2a54803b0f112be6,30,54),(0x706fc9f6da59545520c92b8,31,31),(0x19ae9bf6ff54ce41b0c7834,31,32),(0x2ffda336c5b0cf167c8e53c,31,33),(0x2e5ddfaa4d6e6d07ac3e8c10,31,52),(0x1bcdc54a4d58d4ae97e9e030,31,56),(0x2ef535791e88e828eb1777a,31,59),(0x143c7593c3208f2b9f928104,32,36),(0x45f15393e371cccfbcd093f6,32,45),(0x1b170015729b958df6685384,32,54),(0x197a44538eab59fda6b25954,33,36),(0x4e949e7bf30a77d86b536180,33,47),(0x61bcc8ce59c9844f24234da,33,52),(0xc550710d429ba1e4cc5379e,36,38),(0xc2a7e7a0168e6530b40960,36,41),(0x721e265c64625f510959c4d,39,42),(0xbc294fbdd268d3aab60b3,40,43),(0x2f603a8c6fcbeba708670c0,40,49),(0x265bde878b9450c4fbdbadd,40,52),(0x4a7dfb1f4df89f0987adfd0,42,47),(0x1a9e657b9e2b0fe50af2fd7,42,52),(0xb5f310d5c5753916cbde36,42,56),(0x2d387e4f1437ce68c8afbc6,42,60),(0x333eb04803e147fa7d499b,43,43),(0x69789f6bd98c16def8f2909,43,47),(0xd9df6222f186fcb857392b,43,50),(0xa4d98f52f81655196ce0e53,43,52),(0x6d0def430442d19ad821174d,45,57),(0x1061af7cf86603a3cb8caac7,50,50),(0x3901754d30409ec25a2081d,54,54),(0x192031523ec37b9c475cb43,54,60)]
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
theorem conclusion : AffineWireTree.Solves t4134 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4134

namespace W113Vega13.C08.N4138
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4138.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,62793,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩,⟨2,3846,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x34a25,0x100201010011,[.raw 2 0x37fddf5 8 0x13d020131020904]⟩,⟨2,0x24a08,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,3664,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1330203040135020604]⟩,⟨2,78288,0x200100111100,[.raw 2 0x3fdf55f 23 0x13d023b01380136023301320127040303110130020c04]⟩,⟨2,34048,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13b0133013206013002]⟩,⟨2,0x28b85,0x110020000111,[.raw 2 0x35fffd5 12 0x1350201390131012d020308]⟩,⟨2,0x1c454,0x200101111000,[.raw 2 0x3fdd57f 19 0x13b0205370535053302160210040e020d0f0f]⟩,⟨2,46525,0x100101211000,[.raw 2 0x37ddd7f 22 0x13b024b38032a0229141a0a191e1614151e1401c811]⟩,⟨2,28548,0x20110101100,[.raw 2 0x3fd775f 8 0x13a02012e020c04]⟩,⟨2,59978,0x10120101100,[.raw 2 0x3ddf75f 23 0x13a02053d053b05390537053202190218040e020d0f13]⟩,⟨2,34113,0x110021000111,[.raw 2 0x35fdfd5 12 0x13502060401390137013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4138.length) := [(983,0,0),(2895,0,1),(2681,0,2),(3398,0,3),(1804,0,4),(3577,0,5),(3261,0,6),(3403,0,7),(3337,0,8),(3079,0,9),(3354,0,10),(3546,0,11),(3374,0,12),(1393,1,1),(3990,1,2),(2959,1,3),(3145,1,4),(5464,1,5),(2917,1,6),(2200,1,7),(1146,1,8),(2754,1,9),(1751,1,10),(1771,1,11),(2937,1,12),(28370,1,56),(1669,2,2),(2965,2,3),(2125,2,4),(3498,2,5),(2955,2,6),(2920,2,7),(2530,2,8),(2018,2,9),(2737,2,10),(3337,2,11),(2950,2,12),(1357,3,3),(3386,3,4),(2728,3,5),(2708,3,6),(2703,3,7),(2730,3,8),(2751,3,9),(2720,3,10),(2738,3,11),(0x19120a,3,12),(0x163f48,3,20),(0x8f5cc,3,22),(0x801e13,3,35),(0x116207,3,37),(3678,3,40),(0x65a1e,3,46),(0x3a41c5,3,47),(0x85376,3,48),(0x2a9e69,3,52),(0x24c656,3,54),(0x3bfc96,3,55),(682,4,4),(1699,4,5),(3337,4,6),(3843,4,7),(4757,4,8),(3319,4,9),(4270,4,10),(4394,4,11),(3407,4,12),(0x4159c,4,56),(1414,5,5),(2825,5,6),(2100,5,7),(3108,5,8),(806,5,9),(2643,5,10),(4321,5,11),(2733,5,12),(1224,6,6),(2707,6,7),(2817,6,8),(2653,6,9),(2700,6,10),(2721,6,11),(2724,6,12),(0x37c1c1,6,20),(24166,6,38),(0x283347,6,47),(0xc7e8c,6,51),(0x40f41d,6,52),(0x1a1c55,6,55),(0x18c686,6,60),(1244,7,7),(3332,7,8),(3736,7,9),(2933,7,10),(2313,7,11),(2709,7,12),(896,8,8),(3870,8,9),(2535,8,10),(1449,8,11),(2743,8,12),(1488,9,9),(3681,9,10),(3377,9,11),(2705,9,12),(1348,10,10),(1930,10,11),(2722,10,12),(684,11,11),(2721,11,12),(0x169d25,12,12),(3178,12,13),(0x2a869,12,20),(20955,12,23),(0x18df3,12,24),(0x3587e,12,50),(0x11d665,12,57),(0x24c52,13,56),(0xaddd1,14,56),(0xce89c,14,61),(0x4b80f,16,56),(0x4cd2f,18,56),(0x98530,21,59),(0x199d3a,22,61),(28457,25,49),(25151,26,56),(17591,29,43),(0x1b1ab,29,54),(0x4c968,29,55),(0x391b5,31,59),(0x252d4,32,59),(50605,33,56),(0x14eb79,35,57),(0x138199,36,47),(0x1fe673,36,59),(0x6a11f,37,56),(556,40,43),(13671,40,58),(1392,43,43),(23830,43,47),(20305,43,52),(4183,43,55),(5528,43,57),(0x1b7b92,45,57),(0x24cca,45,59),(0x31ccd,48,51),(0x6cc0e,48,57),(0x98511,48,61),(56120,49,49),(0x3a24d,49,52),(0x4b311,49,57),(0x150eef,51,59),(0x2334b,54,56),(82334,54,58),(0xaa0b7,55,56),(0x47414,55,57),(0x8d356,55,61),(0x12ddd2,56,59),(0x848d4,56,60),(0x5a457,59,59),(0x37bc84,59,61),(0xfbce1,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(308,![5,37,21,0,-20,40,0,-18,-24,-37,-20,11,0]),(1355,![2,-37,9,0,31,40,0,-6,-36,22,-21,-39,0]),(1192,![5,-30,4,0,14,-9,1,-20,24,40,7,-24,0]),(58,![5,-32,-32,0,27,7,3,40,-33,-1,4,-20,0]),(11410,![16,10,-3,0,5,-17,40,-4,-9,6,0,6,0])]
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
theorem conclusion : AffineWireTree.Solves t4138 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4138

namespace W113Vega13.C08.N4139
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4139
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4139.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x46265,0x120101010011,[.raw 2 0x37dddf5 8 0x12e022404013d02]⟩,⟨2,26285,0x102101010001,[.raw 2 0x37dddfd 8 0x12d02013d020104]⟩,⟨2,0x23301,0x200100111100,[.raw 2 0x3fdf55f 14 0x13b013501330203080130020c04]⟩,⟨2,72688,0x100101210001,[.raw 2 0x37dddfd 13 0x193b012b012a1907013d020104]⟩,⟨2,72805,0x1201101111000,[.raw 2 0x1f5d57f 25 0x53d053905370f2f052c021d021402120211020e1915013502]⟩,⟨2,75788,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1330203040135020604]⟩,⟨2,65375,0x110020000111,[.raw 2 0x35fffd5 12 0x1350201390131012d020308]⟩,⟨2,0x1a6c9,0x110020001111,[.raw 2 0x35fff55 12 0x13502030401390131012d06]⟩,⟨2,26810,0x110021000111,[.raw 2 0x35fdfd5 12 0x13502060401390137013106]⟩,⟨2,44,0x20110101100,[.raw 2 0x3fd775f 8 0x13a02012e020c04]⟩,⟨2,27678,0x10210101100,[.raw 2 0x3df775f 10 0x13a02012d020c020106]⟩,⟨2,64738,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,6271,0x1010210101100,[.raw 2 0x1df775f 8 0x13102012d020104]⟩,⟨2,20289,0x100101211000,[.raw 2 0x37ddd7f 22 0x13b024b38032a0229141a0a191e1614151e1401c811]⟩,⟨2,1536,0x1021010101100,[.raw 2 0x1f7775f 8 0x13d02012e022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4139.length) := [(14062,0,0),(26262,0,1),(26205,0,2),(26214,0,3),(28026,0,4),(26235,0,5),(26261,0,6),(26431,0,7),(26089,0,8),(26165,0,9),(26264,0,10),(26266,0,11),(26262,0,12),(13363,1,1),(26779,1,2),(26748,1,3),(26322,1,4),(26757,1,5),(26761,1,6),(26689,1,7),(26803,1,8),(26765,1,9),(26756,1,10),(26736,1,11),(0x2dfbc4,1,12),(0x180e7e,1,56),(0x29992,1,61),(13525,2,2),(26758,2,3),(26445,2,4),(26850,2,5),(26756,2,6),(26368,2,7),(26915,2,8),(26967,2,9),(26785,2,10),(26523,2,11),(26764,2,12),(0xc1489,3,3),(26248,3,4),(26777,3,5),(0x1be121,3,6),(26765,3,7),(26787,3,8),(26760,3,9),(26773,3,10),(26785,3,11),(26795,3,12),(0xa075f,3,25),(0x4fb8d4,3,47),(0x5472e9,3,48),(0x20eb71,3,49),(0xf3f7d,3,54),(0x177ae2,3,61),(14014,4,4),(26321,4,5),(26263,4,6),(26203,4,7),(26214,4,8),(26332,4,9),(26300,4,10),(26110,4,11),(26288,4,12),(13397,5,5),(26750,5,6),(26612,5,7),(26831,5,8),(26901,5,9),(26733,5,10),(26679,5,11),(26805,5,12),(0x3991b1,6,6),(26716,6,7),(26821,6,8),(26771,6,9),(26759,6,10),(26815,6,11),(26723,6,12),(0xa1556,6,29),(0xedb53,6,36),(0x1e8e3b,6,45),(0x14477d,6,47),(0x100c4d,6,49),(0xf096d,6,52),(0x20a2d4,6,60),(13615,7,7),(26567,7,8),(26453,7,9),(26739,7,10),(27045,7,11),(26739,7,12),(13452,8,8),(26868,8,9),(26777,8,10),(26735,8,11),(26751,8,12),(13481,9,9),(26755,9,10),(26583,9,11),(26778,9,12),(13368,10,10),(26748,10,11),(26731,10,12),(13518,11,11),(26743,11,12),(13400,12,12),(15175,12,25),(0x6a1d4,12,47),(0x40ef4,14,47),(0xe103a,14,56),(0x3b499,15,59),(0x398c6,17,47),(17621,19,56),(0x59a8e,21,57),(0x5865d,22,56),(19713,22,59),(0x3203f,22,61),(84648,24,29),(0x64619,24,36),(0x3a0e6,27,59),(15970,29,43),(0x3215e,29,45),(0x2713b,29,51),(98116,29,56),(16979,29,57),(0x28199,29,59),(34190,29,60),(0x19031,31,56),(2354,33,55),(0x6f705,33,59),(0x232dcf,34,59),(0x9c3b1,36,52),(0x3e1cd4,36,56),(0x18c77c,36,57),(0x3a8d6,36,58),(0x17c778,36,59),(0x9ea66,36,60),(0x188c4a,36,61),(3174,43,43),(92872,43,47),(4391,43,51),(3545,43,55),(38621,43,57),(34737,43,59),(2377,43,60),(58593,43,61),(0xeed3b,45,57),(0xbe9d5,48,56),(78780,48,57),(0x353fc,51,51),(0x19badd,51,59),(0x202abd,51,61),(0x40ac6,53,56),(0x19f593,55,56),(0x5a80d,55,57),(87514,55,59),(0x9063b,56,59),(19446,58,58),(0x43142,58,59),(0x1d864,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(53874,![1,3,3,0,-2,4,0,-1,-4,-3,-4,1,0]),(161,![8,-3,-32,0,-12,-12,0,40,-14,-23,-2,26,0]),(59524,![0,4,-1,0,1,-3,0,-3,0,1,0,4,0])]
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
theorem conclusion : AffineWireTree.Solves t4139 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4139

namespace W113Vega13.C08.N4140
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4140
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4140.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x34578f99c630778,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013a02]⟩,⟨2,0x1a597015f8e5ae2cc,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x10b7c5628f6c6a04,0x1001121111000,[.raw 2 0x1f5d57f 12 0x13901370131020608013502]⟩,⟨2,0x61e77027a74eb034,0x1201101111000,[.raw 2 0x1f5d57f 29 0xf3c05390f3705360a302d2f052c0525041d0a140c11040d4b19013502]⟩,⟨2,0xa6567d115e36e9c,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013a02]⟩,⟨2,0xa9fb0e20ad273004,0x200100111100,[.raw 2 0x3fdf55f 14 0x13b013501330203080130020c04]⟩,⟨2,0xf38bf7c062ea3f38,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x11183d59f0dc022bc,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1330203040135020604]⟩,⟨2,0x58e304c09278b148,0x1001120111000,[.raw 2 0x1f5f57f 12 0x13901370131060135020604]⟩,⟨2,0xa233b979c43d5608,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x8c36faacba2a34c8,0x210010001111,[.raw 2 0x3df7f55 12 0x13502030401330130012f06]⟩,⟨2,0x7e46ce030dd7ffe0,0x210101010011,[.raw 2 0x3ddddf5 12 0x12e0224040136020c020306]⟩,⟨2,0xc3d26a895ae95c,0x1001021111010,[.raw 2 0x1f7d577 12 0x13902030401350131012d06]⟩,⟨2,0x11d1a7eac6b31ad0,0x110100021101,[.raw 2 0x35dff5d 24 0x503869375031012b012a012634210a160a0f01d213013902]⟩,⟨2,0x2ad661d05ac15cac,0x110120001101,[.raw 2 0x35dff5d 33 0x7d3802de377d364b34193203c231042b022a022801c81f0a16280e05bc19013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4140.length) := [(0x1ca082efa74ead00,1,16),(0x2539f5a4b50294d8,1,20),(0xad5c28acac01ba7e8,1,35),(0x46b5e9aa9c4c2c3c,1,42),(0xa7c42f10760e3e4d8,1,47),(0x6c74f9435ede2df4,1,49),(0x7cc9f349180bc3bf8,1,54),(0x82cdae84f1b460f48,3,36),(0x151f599372e6f1a3a4,3,47),(0x1f4f55131e637fcf8,3,51),(0x77a2e108145c97968,6,6),(0x3c7790dac10d0fb70,6,25),(0x36283e787728e1d0c,6,45),(0x357506a561fafef30,6,54),(0x212026822add8954,12,43),(0x35d42e2d13c886b78,12,52),(0x1f327869f40eb3e3a,13,60),(0x8adac7b3bf1e498e,15,60),(0x1eafdc1b1735cbdec,16,56),(0xe77b34ed02834f64,16,60),(0x8df23f507877b5e,19,60),(0x110ed42905f93f84,20,43),(0x125fdd754c9cd0874,20,57),(0xc40f328e7753bd4c,22,57),(0x3fc4a77f17970a6e8,24,59),(0xa8f3f16358f1e90c,25,56),(0x27cfc53822be7af3c,25,57),(0x1d4ad107af9931838,26,60),(0xe7f89b760a8e5790,27,59),(0xa5fd8b586cf7f980,29,29),(0x173547f4600e7150,29,33),(0x12010d9bc97d15b0,29,43),(0x124740b394631495c,29,45),(0xfc8a746de889527c,29,51),(0x7165e39ec93486e0,29,55),(0x22872e0996619e2a4,29,57),(0x2b54e8592078fa730,29,59),(0x52a7bd12a01d1bf8,30,59),(0x25bf301ddb897ec88,31,59),(0x83042ba4ef007fc0,32,59),(0x1146ae4992cf591a8,33,51),(0x27d0b930753ae7e96,33,60),(0x44ab763bbe1b95e18,35,36),(0x30f378457248a642fc,36,53),(0xfed07f34a69b94ab4,36,58),(0x442663bbc4ad4da,38,43),(0xeef94bb80c2e278e,39,51),(0x212886b8f5659bfda,39,58),(0xb6f0952a9c71921ec,39,59),(0x41a3087f455bf00e,41,60),(0x54c1810200ff8300,42,59),(0x3a4dcfd9057c0201,42,60),(0x6dc99bb3b8155a78,43,47),(0x8b49ac3f04f6616,43,48),(0x8dc56b8ebb4b03c6,43,55),(0x5bb1b549acc207f8,43,60),(0xb867cb2e8341b6434,47,47),(0x4ec3818427091011a,47,56),(0x91dc99219761b35b6,48,56),(0x1f017fbfc7f49ec3e,48,57),(0x6505b0c30a7a68d4,50,56),(0x655700a9c31482a3a,51,51),(0x64c6a951cba56562,51,58),(0x218eaec37619f963a,51,59),(0x3fffb63baaad3120c,51,60),(0x25d649c1d8e7a462e,52,57),(0x69cf164b5835de49a,53,53),(0x4ce025c64c12a621c,54,56),(0x1e14ba2ede35b5cd2,54,57),(0x36f849accbb612e29,54,60),(0x10b51623d6fc84ecc,55,55),(0x491dde6fd03cc5258,55,56),(0xbccfdfc750ead214e,55,57),(0x5abe8369d84e0b298,56,60),(0x9dc597e18c235c8a,57,58),(0x43cbeb6b516990e22,58,59),(0x1077188a9e374bd34,59,59)]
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
theorem conclusion : AffineWireTree.Solves t4140 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4140

namespace W113Vega13.C08.N4142
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4142
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4142.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x54ed605,0x2100101111000,[.raw 2 0x37dd57f 6 0x12f02013b02]⟩,⟨2,0x3b3d81b,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x31b80ff,0x1201101111000,[.raw 2 0x1f5d57f 19 0x53c05300a2f021d021402120411140f013502]⟩,⟨2,0x6da9957,0x100101111002,[.raw 2 0x37dd57f 12 0x13702240223020608013b02]⟩,⟨2,0x2c53238,0x210010001111,[.raw 2 0x3df7f55 12 0x13502030401330130012f06]⟩,⟨2,0x1d9cd9f,0x210010000111,[.raw 2 0x3df7fd5 19 0x13502053c05300a2f021d021402120411140f]⟩,⟨2,0x1acc6c,0x20110101100,[.raw 2 0x3fd775f 8 0x13a02012e020c04]⟩,⟨2,0x67bca85,0x110101020011,[.raw 2 0x35ddff5 10 0x12e022404013c020204]⟩,⟨2,0x7b808d4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13b02012c02]⟩,⟨2,0x57b76d6,0x1001010121100,[.raw 2 0x1f7775f 10 0x13c020204012e022404]⟩,⟨2,0xab006c,0x1100101211000,[.raw 2 0x17ddd7f 21 0x12f021436012b0f27021e081d0816081502142811]⟩,⟨2,0xa79203,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013a02]⟩,⟨2,0x1c5e0e8,0x1101021010011,[.raw 2 0x177ddf5 25 0x783950370f350f32282f022b1e240a1f04102a0e7815013a02]⟩,⟨2,0x4ceeb,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x23a38de,0x1010210101110,[.raw 2 0x1df7757 8 0x131020104012d02]⟩,⟨2,0x18ea9fb,0x110121000111,[.raw 2 0x35ddfd5 27 0x4b3919383235022b052a022601962414213c1f1e1b029315013c02]⟩,⟨2,0x952c5fc,0x1001020111000,[.raw 2 0x1f7f57f 27 0x13c024b3919383235022b052a022601962414213c1f1e1b029315]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4142.length) := [(0x6d027,0,0),(0xd9f0d,0,1),(0xd9eff,0,2),(0xd9ff2,0,3),(0xd9f3a,0,4),(0xda0c7,0,5),(0xd9f5d,0,6),(0xd9d79,0,7),(0xda02e,0,8),(0xd9ff2,0,9),(0xd9f62,0,10),(0xd9dc6,0,11),(0xd9e93,0,12),(0x6cf68,1,1),(0xd9fe6,1,2),(0xd9e3f,1,3),(0xd9faf,1,4),(0xd9fe1,1,5),(0xd9f08,1,6),(0xd9e7c,1,7),(0xd9ed4,1,8),(0xd9f29,1,9),(0xd9f8f,1,10),(0xd9ee7,1,11),(0xd9ff2,1,12),(0x813a2989,1,35),(0x2ecefd93,1,47),(0x36113973,1,58),(0x6ce9c,2,2),(0xd9f41,2,3),(0xd9f83,2,4),(0xd9dbb,2,5),(0xd9f0b,2,6),(0xd9f78,2,7),(0xd9f3e,2,8),(0xd9ffd,2,9),(0xda077,2,10),(0xda05f,2,11),(0xd9fde,2,12),(0x6ceb9,3,3),(0xda048,3,4),(0xd9f05,3,5),(0xd9f09,3,6),(0xd9e85,3,7),(0xd9e7b,3,8),(0xd9fb9,3,9),(0xd9e80,3,10),(0xd9f20,3,11),(0xd9f57,3,12),(0x4bf5bc8b,3,35),(0x126d2b1c0,3,36),(0x4e110097,3,39),(0x18296769b,3,47),(0x9f82deda,3,52),(0x9a8f0c91,3,53),(0x2d68b25d,3,56),(0x458abc73,3,57),(0x7b85c363,3,60),(0x6cf9a,4,4),(0xd9f2d,4,5),(0xd9f6c,4,6),(0xd9eb7,4,7),(0xd9fb9,4,8),(0xd9f19,4,9),(0xd9fa6,4,10),(0xd9ee6,4,11),(0xd9f6f,4,12),(0x6d0b4,5,5),(0xd9f02,5,6),(0xd9d2b,5,7),(0xda00a,5,8),(0xda03f,5,9),(0xda039,5,10),(0xd9d35,5,11),(0xd9e6f,5,12),(0x6cfab,6,6),(0xd9f4d,6,7),(0xd9f31,6,8),(0xd9f68,6,9),(0xd9ee1,6,10),(0xd9f51,6,11),(0xd9ec9,6,12),(0x1829a985,6,14),(0x8d40255,6,29),(0x2c87f7a9,6,36),(0x412633a3,6,45),(0x63fa1be,6,53),(0x2c876842,6,54),(0x6a717c2,6,55),(0xc73d002,6,57),(0x46910bda,6,59),(0xbd0cf319,6,60),(0x6d11e,7,7),(0xd9e84,7,8),(0xd9e47,7,9),(0xd9e0d,7,10),(0xda19d,7,11),(0xd9f24,7,12),(0x6cfbd,8,8),(0xd9fe8,8,9),(0xd9e2c,8,10),(0xd9dba,8,11),(0xd9e62,8,12),(0x6cfbd,9,9),(0xd9eec,9,10),(0xd9dc4,9,11),(0xd9e5f,9,12),(0x6cfc8,10,10),(0xd9e68,10,11),(0xda103,10,12),(0x6d0d2,11,11),(0xda01d,11,12),(0x6d084,12,12),(0x50171a9,12,43),(0x24f0d3fa,12,57),(0x277c4ba3,12,60),(0xddd41e3,14,36),(0x8d5693,20,43),(0x5b25258,20,47),(0xc535b00,20,57),(0x1b3f7e5,21,57),(0xd22e6,22,43),(0x3aaaab0,22,56),(0x2723cc3d,22,60),(0xb691af,23,60),(0x313e595,24,60),(0xa163882,25,46),(0x1e0d9029,25,47),(0x35bee79,25,48),(0x18380dd,25,56),(0x29fec4,25,60),(0x10578ed,26,60),(0x790cc28,29,29),(0x1413d9b1,29,35),(0x76c9df,29,43),(0x9076c81,29,47),(0x9c1f60d,31,60),(0x10b1e3c61,35,36),(0x2b5b1d0,35,43),(0x635a37f,35,55),(0x72195da,36,54),(0x23c37c53,36,56),(0x6976366a,36,58),(0x63cf286e,39,47),(0x16c5ef8,43,48),(0x528ad7f,43,60),(0x7709f30,44,47),(0x85b7edbd,45,47),(0x4e5645cf,47,47),(0x294d4839,47,51),(0x2918b234,47,55),(0x5708322f,51,60),(0x449c9798,54,60),(0xca0ccd1,56,58),(0x2d96e9a,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x75f11,![29,4,-31,0,1,40,-4,-36,20,19,17,-34,-22]),(0x2789758,![1,-1,-4,0,-2,0,0,3,0,0,-1,2,-4]),(91698,![6,-13,-40,0,-16,-4,-1,30,4,-2,-10,25,-37]),(0x392f5,![3,-1,-40,0,1,3,0,6,1,-7,35,-1,-7]),(0x1045ea,![9,13,4,0,8,-8,-7,-10,-28,-11,14,14,40]),(0xccc5e,![40,-12,-16,0,21,-14,2,-25,-3,21,-14,-2,-8]),(0x3fb27f6,![1,0,-4,0,0,0,0,0,1,1,1,0,-2]),(0x8e189,![13,-1,-40,0,0,3,-2,-5,14,15,12,1,-22]),(0xa7733,![14,40,-19,35,-7,-19,1,1,-14,-1,10,15,34]),(0xee2b3,![30,-13,-13,-40,37,-17,-5,-21,-32,15,-20,9,26])]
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
theorem conclusion : AffineWireTree.Solves t4142 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4142

namespace W113Vega13.C08.N4144
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4144.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,16130,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩,⟨2,56777,0x100100111200,[.raw 2 0x37df57f 21 0x13d013801360133012f01270203020f013b020604]⟩,⟨2,73525,0x100101111200,[.raw 2 0x37dd57f 21 0x13d013801360133012f0127040602030211013b02]⟩,⟨2,0x1d6dc,0x200100111100,[.raw 2 0x3fdf55f 21 0x13d013801360133012f01270203020f0130020c04]⟩,⟨2,26227,0x1200100111100,[.raw 2 0x1fdf55f 21 0x13d0138013603330232032f012702030411013002]⟩,⟨2,36853,0x1101001210011,[.raw 2 0x177ddf5 23 0xa3d053905370533052e28230613040e140c1e13013a02]⟩,⟨2,0x1d881,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013a02]⟩,⟨2,0x1c872,0x100201011011,[.raw 2 0x37fdd75 13 0x13d02013b013a013301250209]⟩,⟨2,31912,0x1101021010011,[.raw 2 0x177ddf5 31 0x1e3d14390f3705360a34053305320a2f081906180210120e060d3c1b013a02]⟩,⟨2,54142,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,57921,0x10210101100,[.raw 2 0x3df775f 27 0x13a02143d053b0539053605330a2d041d02140213020e320c1e17]⟩,⟨2,24737,0x110020000111,[.raw 2 0x35fffd5 12 0x1350201390131012d020308]⟩,⟨2,32906,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,25959,0x1001101111200,[.raw 2 0x1f5d57f 10 0x1330206020306013502]⟩,⟨2,62332,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13b02012c02]⟩,⟨2,23216,0x1011010001211,[.raw 2 0x1d77f75 25 0x13b020304013d013c013a0139013801360133012f02060213]⟩,⟨2,0x1d0e4,0x110201000111,[.raw 2 0x35fdfd5 10 0x13c0201390137013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4144.length) := [(2684,0,0),(4597,0,1),(4309,0,2),(4480,0,3),(5380,0,4),(4458,0,5),(4735,0,6),(4640,0,7),(4335,0,8),(4974,0,9),(4366,0,10),(4180,0,11),(5067,0,12),(2376,1,1),(4152,1,2),(0x4e654f,1,3),(4701,1,4),(4267,1,5),(4916,1,6),(5229,1,7),(4502,1,8),(5075,1,9),(4645,1,10),(4699,1,11),(5452,1,12),(2481,2,2),(4727,2,3),(4583,2,4),(4455,2,5),(4688,2,6),(4381,2,7),(5114,2,8),(4985,2,9),(5035,2,10),(4801,2,11),(4364,2,12),(2367,3,3),(4480,3,4),(4752,3,5),(4703,3,6),(4716,3,7),(4727,3,8),(4724,3,9),(4706,3,10),(4700,3,11),(4753,3,12),(0x6b0fa,3,25),(0x113726,3,34),(0x1cb8c4,3,47),(0x1fa428,3,52),(0x3d2f0,3,54),(0x4216ea,3,55),(0x253ed9,3,57),(0x92942,3,59),(2591,4,4),(4716,4,5),(4553,4,6),(4380,4,7),(4425,4,8),(4674,4,9),(4394,4,10),(4236,4,11),(4677,4,12),(2205,5,5),(4299,5,6),(4806,5,7),(5460,5,8),(4477,5,9),(4794,5,10),(4682,5,11),(3865,5,12),(1908,6,6),(4225,6,7),(5554,6,8),(4031,6,9),(4609,6,10),(5209,6,11),(3658,6,12),(0xdcf72,6,20),(0x23c267,6,46),(0x5420a,6,48),(0x203992,6,52),(0x22892,6,54),(0xefe4c,6,55),(2521,7,7),(4753,7,8),(3612,7,9),(4438,7,10),(5172,7,11),(4063,7,12),(2016,8,8),(5516,8,9),(4729,8,10),(3895,8,11),(5602,8,12),(2355,9,9),(4400,9,10),(4766,9,11),(4231,9,12),(2436,10,10),(5056,10,11),(4297,10,12),(2569,11,11),(5447,11,12),(2170,12,12),(0x1b577,12,46),(0x7aa15,12,56),(0xe9f65,12,57),(89371,12,59),(0x27ccc1,12,61),(79725,13,47),(0x4380d,16,56),(2079,17,47),(63723,22,56),(0xbec03,24,47),(33634,25,47),(0x56956,25,56),(0x398aa,29,45),(25641,29,54),(38667,29,55),(0x208ee,32,47),(0x6536e,33,47),(0x37aee1,35,36),(0x2bae6,35,49),(0x137eb4,35,57),(0x19a4e1,35,59),(0x1fc203,35,61),(0x2a157,36,48),(0x6684a,36,56),(216,43,43),(57327,43,46),(92979,43,47),(9523,43,51),(32585,43,55),(1158,43,57),(0x189074,45,57),(44981,46,59),(0xc286a,47,57),(48717,48,51),(0xd256e,48,56),(0xb6812,48,57),(0x4babd,48,59),(0x1ec722,48,61),(0x5b768,49,56),(0xb57e4,49,61),(43360,50,56),(0x714d9,52,56),(0x381bc,52,58),(0x42b67,54,56),(0x3aa6c,54,57),(0x32435,54,58),(0x66344,54,61),(0xea0e3,55,56),(0x1fbc1,55,57),(0x45414,56,59),(0xa89f1,58,58),(0xdf7db,59,59),(0x26b8fd,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(935,![8,35,27,0,-16,40,-1,-26,-20,-22,-17,0,1]),(587,![6,-11,20,0,9,2,1,-40,22,36,-2,-24,0]),(68557,![1,0,-2,0,1,2,0,2,1,0,-2,-4,-1]),(908,![12,1,-21,0,11,21,-2,19,9,-5,-22,-40,-14]),(1264,![23,33,-21,0,8,-21,-9,-5,0,13,-21,4,40]),(380,![13,12,-6,0,5,-20,-38,-21,36,-26,-8,21,-40])]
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
theorem conclusion : AffineWireTree.Solves t4144 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4144

namespace W113Vega13.C08.N4145
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4145
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4145.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x22a00,0x120101010011,[.raw 2 0x37dddf5 10 0x12e022404013d020304]⟩,⟨2,53482,0x120101011011,[.raw 2 0x37ddd75 10 0x12e0224020306013d02]⟩,⟨2,54779,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013a02]⟩,⟨2,0x22109,0x1200100111100,[.raw 2 0x1fdf55f 21 0x138013602330132022f0224040302010311013002]⟩,⟨2,7732,0x1001101111200,[.raw 2 0x1f5d57f 10 0x1330206020306013502]⟩,⟨2,12946,0x1101201010011,[.raw 2 0x177ddf5 12 0x13c01390137020c08013a02]⟩,⟨2,54095,0x20110101100,[.raw 2 0x3fd775f 8 0x13a02012e020c04]⟩,⟨2,19108,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,5147,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1330203040135020604]⟩,⟨2,12206,0x120101111000,[.raw 2 0x37dd57f 10 0x13a012f012e06013b02]⟩,⟨2,93489,0x210010000111,[.raw 2 0x3df7fd5 27 0x13502053d053905370f2f052c021d021402120211020e0a031917]⟩,⟨2,47270,0x210010001111,[.raw 2 0x3df7f55 27 0x1350203040a3d053905360533192f0a2d041d02140213020e1e15]⟩,⟨2,23114,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04012c02]⟩,⟨2,83624,0x110020000111,[.raw 2 0x35fffd5 12 0x1350201390131012d020308]⟩,⟨2,41564,0x100101211001,[.raw 2 0x37ddd7d 31 0x283c283a28373c2f0f2d052c012b50230a1f101902121e035519013d020104]⟩,⟨2,79864,0x1012010100110,[.raw 2 0x1df77d7 10 0x13d020104012d020304]⟩,⟨2,0x1fcb3,0x1001010110002,[.raw 2 0x1f775ff 34 0x1963d01af37323632346431322f062b012a78190a160a10640c02de19013c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4145.length) := [(1538,0,0),(3380,0,1),(3436,0,2),(3238,0,3),(2907,0,4),(3108,0,5),(3477,0,6),(3373,0,7),(3260,0,8),(2901,0,9),(3537,0,10),(3670,0,11),(3197,0,12),(1334,1,1),(2804,1,2),(3241,1,3),(3527,1,4),(3532,1,5),(2820,1,6),(3393,1,7),(3402,1,8),(3385,1,9),(2997,1,10),(2890,1,11),(2451,1,12),(0x1e5526,1,61),(1280,2,2),(3238,2,3),(3713,2,4),(3221,2,5),(3121,2,6),(3155,2,7),(3833,2,8),(3811,2,9),(2961,2,10),(2820,2,11),(2077,2,12),(1609,3,3),(3203,3,4),(3245,3,5),(3253,3,6),(3248,3,7),(3225,3,8),(3237,3,9),(3240,3,10),(3205,3,11),(3240,3,12),(0x18a37,3,13),(0x1a4e3,3,16),(0x5a992,3,46),(0x29adcb,3,47),(254,3,48),(0x3839a,3,49),(0xe63dc,3,50),(0x24af21,3,52),(0x1878c3,3,57),(0x31b163,3,60),(0x153a92,3,61),(1307,4,4),(2914,4,5),(3626,4,6),(3300,4,7),(3340,4,8),(2894,4,9),(3672,4,10),(3875,4,11),(3498,4,12),(1358,5,5),(4009,5,6),(3370,5,7),(3664,5,8),(3084,5,9),(3563,5,10),(3590,5,11),(2820,5,12),(1073,6,6),(3286,6,7),(2735,6,8),(3262,6,9),(2841,6,10),(2665,6,11),(3524,6,12),(0x80d9d,6,20),(0x777cd,6,29),(0x1eec1b,6,36),(0x15057a,6,48),(0x36b2c,6,55),(0x87f62,6,57),(0x13120d,6,58),(1679,7,7),(2882,7,8),(2976,7,9),(3150,7,10),(3267,7,11),(3526,7,12),(1090,8,8),(3550,8,9),(2903,8,10),(2996,8,11),(4978,8,12),(1596,9,9),(3592,9,10),(3353,9,11),(3660,9,12),(1379,10,10),(2873,10,11),(3312,10,12),(1344,11,11),(3003,11,12),(171,12,12),(16870,12,43),(0x19e624,12,56),(0x50960,12,57),(88223,14,58),(66981,17,47),(3664,18,47),(15522,18,57),(0xb5d81,24,35),(15691,25,25),(4764,25,43),(0x69e95,25,47),(0x1b170,25,61),(0x1a277,26,47),(0x367a7,29,47),(0x21f71,29,54),(0x27bfb,29,56),(0x28670,32,47),(53103,32,55),(0x4cd81,33,47),(521,35,43),(0xf5616,35,47),(0x802b7,35,54),(0x244a1,35,55),(0x5d838,35,61),(0x11773b,36,56),(13698,43,46),(71601,43,47),(39001,43,48),(19654,43,52),(5504,43,56),(46067,43,57),(23180,43,61),(0x32a79,44,47),(0x697fe,46,55),(0x42e97,47,47),(0x185b82,47,51),(0xd6e84,48,56),(0x61e8e,48,57),(45109,51,61),(0x67047,52,60),(0x329ab,54,58),(0x4845c,54,60),(2549,55,57),(0x17c989,56,60),(0x22f448,57,60),(0xf8ff0,57,61),(5132,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(11846,![1,0,-1,0,-2,0,0,4,-1,-4,0,1,1]),(6,![4,-17,-23,0,5,6,-5,12,8,8,-12,-3,-40]),(411,![13,-3,-9,0,13,28,-40,-2,-22,-1,-17,-17,19]),(96328,![3,4,-4,0,3,-3,1,-1,-2,2,-2,2,0]),(2748,![1,-6,-15,0,6,-10,5,0,31,-1,8,-5,-40]),(906,![17,2,-32,0,-3,17,1,40,-30,-35,-13,13,-19]),(2005,![21,-18,-17,0,40,9,-18,-8,-15,23,-20,-34,0]),(2529,![16,33,-19,0,9,-24,40,-6,-7,21,-12,10,5])]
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
theorem conclusion : AffineWireTree.Solves t4145 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4145

namespace W113Vega13.C08.N4147
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4147
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4147.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x308a9,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,0x1ce27,0x110101010012,[.raw 2 0x35dddf7 14 0x12e022404013a01350133020308]⟩,⟨2,0x19b3e,0x110101011012,[.raw 2 0x35ddd77 14 0x12e0224020306013a0135013306]⟩,⟨2,0x18ad6,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,33434,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,74031,0x1001010110002,[.raw 2 0x1f775ff 23 0xa3a05370f340f33061902160210190f01390206020106]⟩,⟨2,22586,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04012c02]⟩,⟨2,81054,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,65279,0x1001010101102,[.raw 2 0x1f7775f 14 0x13a01350133020308012e022404]⟩,⟨2,0x23ab5,0x110010000211,[.raw 2 0x35f7ff5 10 0x1350201330206020306]⟩,⟨2,1194,0x110011000211,[.raw 2 0x35f5ff5 10 0x1350206040133020304]⟩,⟨2,19438,0x1010210101100,[.raw 2 0x1df775f 8 0x13102012d020104]⟩,⟨2,33392,0x1001011201011,[.raw 2 0x1f75f75 29 0x13a02010414380f36193432330a27282428231220101d02150e105a17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4147.length) := [(4054,0,0),(6826,0,1),(6994,0,2),(6692,0,3),(7658,0,4),(7108,0,5),(6374,0,6),(6743,0,7),(6673,0,8),(6899,0,9),(6798,0,10),(6326,0,11),(6801,0,12),(3521,1,1),(7234,1,2),(7216,1,3),(6942,1,4),(7344,1,5),(7876,1,6),(7419,1,7),(7607,1,8),(6947,1,9),(7308,1,10),(6594,1,11),(6541,1,12),(0x47b67,1,52),(0x49b18,1,54),(0x1d77f5,1,56),(0x3d3949,1,58),(3444,2,2),(7152,2,3),(7350,2,4),(6204,2,5),(6848,2,6),(6445,2,7),(7157,2,8),(7493,2,9),(7442,2,10),(8062,2,11),(7327,2,12),(3560,3,3),(6646,3,4),(6800,3,5),(7328,3,6),(7153,3,7),(7513,3,8),(6779,3,9),(7530,3,10),(7666,3,11),(0x92393,3,12),(0x15c185,3,57),(0x158763,3,58),(3306,4,4),(7606,4,5),(6328,4,6),(7289,4,7),(6627,4,8),(6127,4,9),(6910,4,10),(6612,4,11),(7243,4,12),(3460,5,5),(7238,5,6),(6933,5,7),(6499,5,8),(8257,5,9),(6674,5,10),(7324,5,11),(7821,5,12),(4322,6,6),(7727,6,7),(7867,6,8),(7277,6,9),(7232,6,10),(7030,6,11),(0x4bd8cb,6,12),(0x38f5a,6,29),(0xfeae9,6,48),(0x52788,6,52),(0x14814c,6,54),(0x7b54c,6,55),(0xdb8e5,6,57),(0x15c8d9,6,58),(3620,7,7),(7326,7,8),(8088,7,9),(6871,7,10),(6977,7,11),(6942,7,12),(4163,8,8),(6504,8,9),(7469,8,10),(7555,8,11),(5926,8,12),(2900,9,9),(6929,9,10),(6895,9,11),(7896,9,12),(3678,10,10),(7616,10,11),(6789,10,12),(3524,11,11),(6859,11,12),(4148,12,12),(0x1adbc,12,43),(66658,12,56),(0x44489,12,57),(0x62a78,12,58),(5081,13,43),(56688,19,47),(0x791d1,20,47),(53711,20,54),(18345,20,56),(39245,21,54),(32429,23,47),(0x5c234,24,35),(0x7e1fe,24,47),(79673,24,51),(0x2a8b2,24,56),(0x56c7f,24,58),(33965,25,46),(0x2ebbe,25,51),(37980,25,54),(0x71232,25,58),(87532,28,47),(230,29,43),(42521,29,47),(51365,29,52),(0x26b46,32,36),(0x36e5d,32,47),(0x28df5,32,54),(0x2ed7b,33,47),(76943,35,54),(0x38127,36,47),(0x1918f1,36,56),(182,38,43),(18000,38,58),(0x1d545,39,47),(0x42bab,39,49),(0x1e331,39,54),(59020,43,47),(46263,43,48),(6915,43,51),(14946,43,52),(24723,43,54),(0x11fab6,45,46),(95737,46,55),(0xc6e0b,47,47),(0x488de,47,51),(82233,49,57),(0x3fdd9,49,58),(38660,51,51),(0x3a919,51,54),(0x6f1a6,51,56),(0xeb2b3,52,57),(0x707c9,52,58),(0x1d896,54,56),(0x43e90,55,56),(0x16f627,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(326,![10,13,-6,17,33,-19,-7,-27,-10,40,-20,4,-8]),(31964,![1,1,-3,1,1,3,-4,2,-3,-2,-2,0,0]),(3060,![1,-4,-21,-4,13,-15,10,11,35,2,-2,-12,-40]),(25,![24,18,-34,-24,20,-40,-7,-16,-4,9,-3,33,22]),(966,![6,7,20,0,-20,17,-3,12,-15,-40,-6,5,15]),(509,![35,33,-40,-10,16,-25,8,-3,-22,-18,-10,37,-9]),(1029,![18,-29,-7,-15,29,12,-40,-7,-37,13,-20,-13,31]),(50,![5,-20,27,11,10,-31,-40,-30,15,-23,21,27,-12])]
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
theorem conclusion : AffineWireTree.Solves t4147 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4147

namespace W113Vega13.C08.N4149
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4149
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4149.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x122b2263,0x1201001010011,[.raw 2 0x1f7ddf5 28 0x13b024b394b360a3405310328462704201e1e04180610160f01e617]⟩,⟨2,0x1257d53f,0x2101001010011,[.raw 2 0x377ddf5 6 0x13b02013102]⟩,⟨2,0xf463763,0x1101001010021,[.raw 2 0x177ddfd 6 0x13b02012702]⟩,⟨2,0x1b6d939,0x1200100111100,[.raw 2 0x1fdf55f 21 0x138013602330132022f0224040302010311013002]⟩,⟨2,0x1726ddb,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x142f4e6,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04012c02]⟩,⟨2,0x99e492,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x10cd2c6,0x110100001102,[.raw 2 0x35dff5f 23 0x1390201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x160ee05,0x1001010110012,[.raw 2 0x1f775f7 33 0x1963b4b374b364b340c2b0229019622141a01b41978143c1004bf170139020604]⟩,⟨2,0x5db9a4,0x1001011110012,[.raw 2 0x1f755f7 23 0x1290521051e0a1a2019051705150511050d6913013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4149.length) := [(22494,0,0),(46050,0,1),(46658,0,2),(46040,0,3),(45551,0,4),(46386,0,5),(45763,0,6),(45754,0,7),(45875,0,8),(45430,0,9),(45683,0,10),(45828,0,11),(45603,0,12),(22638,1,1),(45493,1,2),(46165,1,3),(46389,1,4),(46663,1,5),(45732,1,6),(45670,1,7),(45897,1,8),(45564,1,9),(45490,1,10),(45771,1,11),(45819,1,12),(0xbd81c2f4,1,25),(0x3241d92d,1,35),(0x40653d9a,1,47),(0x7ba522b8,1,48),(0x13ebaf77,1,52),(0x252e3cde5,1,57),(22742,2,2),(45757,2,3),(46757,2,4),(45469,2,5),(45753,2,6),(45663,2,7),(45671,2,8),(45767,2,9),(45739,2,10),(45865,2,11),(45786,2,12),(0x2d70b47,3,3),(45509,3,4),(45566,3,5),(45977,3,6),(46083,3,7),(45991,3,8),(46239,3,9),(46160,3,10),(45816,3,11),(45952,3,12),(0x463fa577,3,25),(0x311d2fb7,3,35),(0x2a5d678,3,40),(0x1b68231,3,43),(0xf809824,3,46),(0x50e64bc9,3,49),(0x6aa5ad8b,3,51),(0xe64dee69,3,57),(22845,4,4),(45311,4,5),(45763,4,6),(45841,4,7),(45782,4,8),(45849,4,9),(46042,4,10),(45591,4,11),(45502,4,12),(22758,5,5),(45989,5,6),(46110,5,7),(45762,5,8),(46332,5,9),(46016,5,10),(45931,5,11),(46225,5,12),(22967,6,6),(45986,6,7),(45979,6,8),(45968,6,9),(45969,6,10),(45934,6,11),(46001,6,12),(0x17b167e0,6,19),(0x27bd180f,6,25),(0x3f55a00f,6,26),(0x164907a1,6,30),(0x460c77ad,6,31),(0x22a59848,6,43),(0x317ba82c4,6,44),(0xa0217e37,6,46),(0xe8dfee31,6,48),(0x19ac984a9,6,53),(0x66571328,6,54),(0x1155a406,6,58),(22951,7,7),(45852,7,8),(45748,7,9),(45804,7,10),(46211,7,11),(46071,7,12),(23022,8,8),(46268,8,9),(46002,8,10),(45846,8,11),(46119,8,12),(23163,9,9),(45936,9,10),(45607,9,11),(46063,9,12),(22939,10,10),(46024,10,11),(46009,10,12),(23094,11,11),(45806,11,12),(22959,12,12),(0x18a908f1,12,43),(0x214d0c15,20,25),(0x911f77a,21,36),(0x1860040f,25,39),(0x1a3ee113,25,51),(0x16e3fc53,25,57),(0x13ffb19d,25,58),(0x3ebd0eb,29,51),(0x661055,29,54),(0x1726496,32,54),(0x686519e2,35,36),(0x4c3128,35,47),(0x28e47544,35,48),(0x4011a69c,35,54),(0x41104fe,35,59),(0xb65c92,36,40),(0x18acfbd5,36,48),(0x3642c251,36,51),(0x3a922ef3,36,57),(0x2906eb22,39,47),(0x1b14ccb7,39,49),(0x20420539,39,52),(0x1d64d449,39,54),(0xdad2999e,39,57),(0x923b7d,40,43),(0x233281,43,43),(0x604cc4,43,51),(0xa54a94b,43,54),(0x1ada7dd,43,55),(0x46c204a,43,56),(0x146fd9b,43,57),(0x2995c01,43,59),(0x6ca9a88,45,56),(0xc53dae1,46,54),(0x6e50499,47,51),(0xe0c58ef,47,54),(0x13df49b1,47,56),(0x9331814,47,57),(0x32419f4f,47,58),(0x46b79ef,48,56),(0x8afe0f1,48,57),(0x9a4c704,48,59),(0xc88197c,52,58),(0x2716d37d,54,57),(0x2662d1ff,54,58),(0x1f61489f,55,57),(0x6b2aa76e,57,58),(0x1fc37c87,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5fa828a,![0,2,-1,0,-1,1,0,2,0,-3,-4,3,-3]),(0xab620eb,![1,0,4,1,0,-1,0,-2,1,2,1,-4,4]),(0x17d618,![7,10,-3,-8,-19,10,0,17,-21,-40,-9,35,-4]),(0x51005,![1,-37,17,-10,37,-40,0,2,-8,-20,13,14,-22]),(0xbb5a3,![19,0,-32,26,37,-7,0,-36,-19,3,-32,27,40]),(0xc7e17,![33,33,-6,-24,-8,-40,0,7,-10,16,9,-3,6])]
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
theorem conclusion : AffineWireTree.Solves t4149 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4149

namespace W113Vega13.C08.N4153
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4153
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4153.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1b54f,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013b02]⟩,⟨2,37843,0x1120001010011,[.raw 2 0x17fddf5 8 0x13d02013b020904]⟩,⟨2,0x302e9,0x200100111100,[.raw 2 0x3fdf55f 21 0x13e013801360133012f01270203020f0130020c04]⟩,⟨2,0x2403a,0x100201011011,[.raw 2 0x37fdd75 10 0x13e0201330131013006]⟩,⟨2,0x1ffe9,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x22fd7,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,85261,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04012c02]⟩,⟨2,18976,0x110010000211,[.raw 2 0x35f7ff5 10 0x1350201330206020306]⟩,⟨2,0x1d913,0x1101021010011,[.raw 2 0x177ddf5 19 0xf3e053c053604190418060e060d190f013b02]⟩,⟨2,5627,0x210101010001,[.raw 2 0x3ddddfd 16 0x13d013b012d060136020c0203020108]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4153.length) := [(14916,0,0),(29901,0,1),(29580,0,2),(29830,0,3),(29742,0,4),(29415,0,5),(29687,0,6),(29913,0,7),(29764,0,8),(29515,0,9),(29696,0,10),(29825,0,11),(29585,0,12),(14325,1,1),(31077,1,2),(28925,1,3),(29479,1,4),(30612,1,5),(29732,1,6),(28814,1,7),(29329,1,8),(29584,1,9),(28963,1,10),(29792,1,11),(30100,1,12),(0x1236fd,1,47),(14379,2,2),(30464,2,3),(29625,2,4),(29274,2,5),(29701,2,6),(30343,2,7),(30092,2,8),(29442,2,9),(29882,2,10),(29779,2,11),(29562,2,12),(14492,3,3),(29466,3,4),(29830,3,5),(29720,3,6),(29807,3,7),(29221,3,8),(29886,3,9),(29622,3,10),(29732,3,11),(0x37d092,3,12),(0x7dfd9,3,22),(0x13967c,3,25),(2534,3,40),(0x17dad9,3,45),(0x1a43eb,3,51),(0xa2f96,3,55),(0x1832e2,3,56),(0x463d98,3,57),(0x10b83b,3,61),(14885,4,4),(29399,4,5),(29701,4,6),(29885,4,7),(29617,4,8),(30029,4,9),(30127,4,10),(29698,4,11),(29389,4,12),(15161,5,5),(29729,5,6),(29120,5,7),(30102,5,8),(30184,5,9),(30146,5,10),(29649,5,11),(29512,5,12),(14869,6,6),(29745,6,7),(29687,6,8),(29716,6,9),(29701,6,10),(29711,6,11),(29744,6,12),(0x5b371,6,19),(0x669ad,6,25),(0xe7d7e,6,29),(0x60bcc,6,32),(0x4697b,6,35),(23248,6,39),(0xb94a7,6,44),(0x1aaad,6,51),(0x4fa16,6,54),(0xccedb,6,60),(0x206085,6,62),(15236,7,7),(29327,7,8),(28958,7,9),(28977,7,10),(29834,7,11),(30190,7,12),(14764,8,8),(30020,8,9),(29752,8,10),(29629,8,11),(29638,8,12),(15053,9,9),(29976,9,10),(29467,9,11),(29860,9,12),(14844,10,10),(29477,10,11),(30004,10,12),(14890,11,11),(29781,11,12),(14716,12,12),(36003,12,43),(0x28b42,14,25),(0x48ae5,14,61),(0x2836c,20,25),(8499,20,43),(0x8b5fb,20,62),(32115,24,57),(0x6b0a7,24,61),(35075,25,31),(0x25b9a,25,39),(81139,25,43),(0x5b462,25,48),(0x68cfa,25,57),(0xb13e3,25,58),(0x6e6c8,25,59),(4907,29,43),(0x2f2b0,29,56),(0x24bfc,29,62),(0xbc832,35,35),(0xeb397,35,44),(0x160ba5,35,47),(0xe8b45,35,59),(0x1e664f,35,62),(0x86020,39,47),(12827,42,62),(37902,43,45),(90240,43,47),(72149,43,48),(3558,43,55),(59791,43,57),(54095,43,60),(0x820c0,44,46),(0x8b3f9,44,51),(0x3e043,45,58),(0xc4675,46,47),(0x1b90b,46,60),(0xd4730,47,51),(0x4b246,47,58),(0x141605,47,62),(0x6f8be,48,56),(0x6f480,48,61),(0x188448,48,62),(0x3f89d,51,51),(0x8647d,52,61),(0xcb875,53,61),(0xebca9,54,59),(59,54,61),(0xbd32a,54,62),(0x347f0,56,60),(0x2844d7,57,58),(0x1c18d0,57,59),(0xc4589,57,62),(0x19425c,59,59),(0xc82ff,59,62),(0x7fcbd,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1095,![6,40,20,-4,-31,21,0,-8,0,-25,-29,16,0]),(1047,![8,-9,8,5,1,-31,0,40,-12,-25,-16,7,5]),(897,![6,-40,34,-21,1,13,0,-16,-13,-1,-15,0,9]),(2167,![0,7,11,-40,-32,-5,0,25,-21,27,26,4,-33])]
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
theorem conclusion : AffineWireTree.Solves t4153 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4153

namespace W113Vega13.C08.N4154
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4154
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4154.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xb42f833c00d173adc837f0,0x120100011001,[.raw 2 0x37dfd7d 14 0x13d013b013706013e0206020106]⟩,⟨2,0x56c3f0f6e69b56039c243e,0x120101010001,[.raw 2 0x37dddfd 14 0x13d013b012d06013e0203020106]⟩,⟨2,0x2d51744c8408974eb27dbe,0x110100001102,[.raw 2 0x35dff5f 23 0x1390201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x71dcedc5fbaf9978d72994,0x110010000211,[.raw 2 0x35f7ff5 10 0x1350201330206020306]⟩,⟨2,0xa2afec94b3ea34d521d78,0x110010001211,[.raw 2 0x35f7f75 10 0x1350203040133020604]⟩,⟨2,0x3285d63c075c8efb24e452,0x110011000211,[.raw 2 0x35f5ff5 10 0x1350206040133020304]⟩,⟨2,0x29ca807d738fa156346eb6,0x110100021110,[.raw 2 0x35dff57 31 0x13a0203047d3e4b364b2f092b032801265a193c170a151e0e01fa0603c217]⟩,⟨2,0x82625a79771920834dfca,0x110101021110,[.raw 2 0x35ddf57 42 0x13a020602030605bc3e02c53c03f4377d3601c8347d3201af31172b082a03ae191e1850171e160bc31b]⟩,⟨2,0x152f0f9e73fb8e23278ca2,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x5767aae77f78843b3609e4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x13c020204013002]⟩,⟨2,0x5d4bba83f21d23bc5874d4,0x110101020110,[.raw 2 0x35ddfd7 44 0x13a02060405a33e03a93c03a93701af3601fa3401af32152b012802fc19281801c817018c1612e0030dbd1b]⟩,⟨2,0x315efab8494b40ca9ef7e,0x1110001021011,[.raw 2 0x15fdf75 34 0x13d020304643b323a4b361933192d012b0a210220141d0c1b2a193418280601b41b]⟩,⟨2,0x223ca55f9b12b30f598f34,0x1121000010011,[.raw 2 0x177fdf5 14 0x13e013d0137020108013b020604]⟩,⟨2,0x8dc05bbf816edf122af8,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013b02]⟩,⟨2,0x49f922933855f1d092afce,0x102101010001,[.raw 2 0x37dddfd 10 0x12d02013e0203020106]⟩,⟨2,0x2b37df8628f83e28eaaee8,0x1101001210011,[.raw 2 0x177ddf5 21 0x53d05371423021904130211020e0a011411013b02]⟩,⟨2,0x661a1f9a93105709afd60e,0x210010001111,[.raw 2 0x3df7f55 25 0x135020304053e05360533142f052d041d02190214020e1413]⟩,⟨2,0x6d82dcfd1e98d8bf002a2a,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04012c02]⟩,⟨2,0x1ff80d51b44aa7ea312736,0x1002100110100,[.raw 2 0x1fdf5df 8 0x133020130020304]⟩,⟨2,0x163e47c9ae2c12a72b5eb8,0x1101000210001,[.raw 2 0x177fdfd 29 0x53e0a3d0a3c0a3905370a360533052e06190216021214170127020604]⟩,⟨2,0x3cf67829bf271b627300ee,0x1101001210001,[.raw 2 0x177ddfd 23 0x53e0a3d05390536052d0a230419041202111413012702]⟩,⟨2,0x5f7ef91c841181dbc356ea,0x20110101100,[.raw 2 0x3fd775f 25 0x13b02053e0f3d0537052e021d021902140211020e0a031415]⟩,⟨2,0x7bc2a1d815a379a3b86c74,0x1001010110002,[.raw 2 0x1f775ff 42 0x5bc3e02c53c03f4377d3601c8347d3201af31172b082a03ae191e1850171e160bc31b01390206020106]⟩,⟨2,0x122a2f0505514e52cdfc64,0x1012010101100,[.raw 2 0x1df775f 10 0x13e020304012d020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4154.length) := [(0x659e80636d4f436d91ac08,1,16),(0x22ded16a37ecb589e248f2,1,38),(0x2a79586efead438b3f42584,3,14),(0x60c62639f9aebb9670a9dc,3,17),(0x2c74a7a3f8531a255337c6,3,38),(0x3ba43f24d48a5dad24beec,3,40),(0x4567f13d56c794b077c8314,6,29),(0x14781fc1c866065604b3fd6,13,57),(0x934ec20bdd3d230dba3a42,14,61),(0xc57fc292253fbb2c57e4a0,17,58),(0x4938686d2954d0495fbe3e,17,60),(0xab4a63d36f416aef5a4c76,18,61),(0x17df20646076cade7da0a86,19,54),(0x177515fb484345395560ba6,19,61),(0x169a9f872c2f4927597484,20,20),(0xf61619a1ecdb2e5e59df7c,20,58),(0x15fd42f3d2f054ca86d540,20,62),(0xdf73370f35688b9660b48c,21,54),(0x2f08e548c9c488c9fb58a6,22,54),(0x47cb298ef0905440b1090,22,61),(0xc9fb79ac701440eb711be,24,57),(0xe1f56c53354fbe8aab1110,25,25),(0x4baaeb883814f06182a86,25,40),(0x35880ba9ebaccb8beb9b4,25,42),(0x12770c2ae3d72c59b2c7980,25,52),(0x9ec7297fca2e0255fd1ed4,25,54),(0x18970f083105403c6f57f06,25,57),(0xace9a8872bd0a7d0e9ee46,25,60),(0xff19d99e0aa27fdc08c24a,25,62),(0x6f1b32044cdef65c25178e,26,60),(0x11dc97397183a61042f7c68,26,61),(0x49c89826c751ad26b5c080,29,29),(0x2c74366c48f02a2965f070,29,32),(0x60d5bba373ab0d2610f6fc,29,44),(0x2edeef5121ebecade89004,29,46),(0xe89ff1b55d5c3930b5ab0,29,48),(0x7efd6200b1f214007c977c,29,58),(0x13ed46f1bab53744e5b45e,29,59),(0x8ccd31048a94483c839f86,30,54),(0xb6571fd77f3c0d300a70a0,31,54),(0x23e27127c6722da877d5938,31,61),(0xb6851b5250bc7fb75d2b16,32,47),(0xe505e2987027f12780f180,32,60),(0x1c2dbb0b487153e93b7703c,33,58),(0xa2940356257d65e7f7848a,35,60),(0x2bf2c5431f0a82de154e54,38,57),(0x3bd1378b3c96a83db9b21a,39,54),(0x7b03715004a3c01e70078,40,61),(0xf68666582ba2ad181c31b,42,58),(0x174b6b00f39186caec47f9,42,61),(0x1180175e7bff0c1009fb61,43,45),(0xea0c4c8e5ba87fa9779df,43,47),(0x588af2bf7f6f2458d71283,43,48),(0x2cdec5fb76c3957acb1e3b,43,52),(0x1557c6ebb5d2fbb78e167d,43,55),(0x6049a882092c0bd67e0752,43,60),(0x62f17e29d4d8414b013de,43,61),(0x36a3c3a5b5b549779667533,44,44),(0xdf0c5bf6ab59d7caeb9002,48,48),(0x9eba4c5151836709cb7dc5,48,59),(0x12772af2bf6e53d630c5100,50,61),(0x18384f68e7185fa00cb571b,51,51),(0x2ebc4223d01ac01363caf95,51,60),(0x132f94847ef26eb50fc1e2b,52,57),(0x3ec1eac9a03a2b2f6f22219,54,57),(0x1c4cd01102026d7f0bff960,57,58),(0x417b2eb2acb310b5f074bdf,59,59),(0xd3f5fd118ff709dccb0d22,60,60)]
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
theorem conclusion : AffineWireTree.Solves t4154 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4154

namespace W113Vega13.C08.N4155
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4155
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4155.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x33805,0x110201010011,[.raw 2 0x35fddf5 10 0x12e022404013d020c04]⟩,⟨2,0x3da48,0x200100111100,[.raw 2 0x3fdf55f 14 0x13d0138012f0201080130020c04]⟩,⟨2,34400,0x1200100111100,[.raw 2 0x1fdf55f 8 0x13c020204013002]⟩,⟨2,17803,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,7391,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1330203040135020604]⟩,⟨2,19532,0x1001101111200,[.raw 2 0x1f5d57f 10 0x1330206020306013502]⟩,⟨2,48826,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013b02]⟩,⟨2,54382,0x1001210101100,[.raw 2 0x1f7775f 10 0x13d020c04012e022404]⟩,⟨2,38947,0x1101000210011,[.raw 2 0x177fdf5 25 0xf3c0a39053605330a2e06190216020e14010f13013b020604]⟩,⟨2,52806,0x1101001210011,[.raw 2 0x177ddf5 23 0x53c0539052e0a23041902130211020e0a010f13013b02]⟩,⟨2,0x2eff2,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,15405,0x20110101100,[.raw 2 0x3fd775f 8 0x13b02012e020c04]⟩,⟨2,24841,0x10210101100,[.raw 2 0x3df775f 10 0x13b02012d020c020106]⟩,⟨2,20987,0x1010210101110,[.raw 2 0x1df7757 8 0x131020104012d02]⟩,⟨2,8745,0x1001010110012,[.raw 2 0x1f775f7 41 0x4d83c01963a02ac3702ac3603c235242b0b296e1a05d019781603a4143c13780d11b11b0139020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4155.length) := [(5729,0,0),(10312,0,1),(9612,0,2),(9825,0,3),(10198,0,4),(9924,0,5),(9949,0,6),(9213,0,7),(9604,0,8),(9586,0,9),(10044,0,10),(9491,0,11),(10912,0,12),(0x579a63,1,1),(9203,1,2),(9942,1,3),(10058,1,4),(9667,1,5),(9847,1,6),(9787,1,7),(10526,1,8),(9472,1,9),(9743,1,10),(10050,1,11),(9560,1,12),(0x4c4ff,1,25),(7720,1,29),(0x4f2b97,1,35),(0x110ba2,1,46),(0x4b9e9e,1,47),(0x2e5876,1,48),(5765,1,53),(0x3f4c4a,1,57),(5461,2,2),(9978,2,3),(9560,2,4),(11052,2,5),(9947,2,6),(9997,2,7),(9606,2,8),(9580,2,9),(10146,2,10),(9265,2,11),(9993,2,12),(5005,3,3),(9817,3,4),(9969,3,5),(9954,3,6),(9998,3,7),(9994,3,8),(9921,3,9),(9968,3,10),(9989,3,11),(0x9c7342,3,12),(0x16f009,3,25),(53375,3,40),(0x8fc0a,3,45),(0xf971e,3,46),(0x188ac6,3,47),(0x97e4c,3,48),(0xc44e0,3,52),(18746,3,55),(0x4667a2,3,57),(0x399a2,3,60),(5155,4,4),(9474,4,5),(9987,4,6),(9529,4,7),(9914,4,8),(10584,4,9),(9834,4,10),(10129,4,11),(9968,4,12),(5870,5,5),(9939,5,6),(9779,5,7),(9695,5,8),(8981,5,9),(10194,5,10),(8791,5,11),(9854,5,12),(4934,6,6),(9925,6,7),(9945,6,8),(9879,6,9),(9926,6,10),(9893,6,11),(9888,6,12),(0x30d8a,6,19),(58709,6,23),(0x7ad80,6,25),(0x3b2ff,6,28),(0xbeb46,6,30),(0x15711e,6,44),(5379,7,7),(9167,7,8),(9641,7,9),(9875,7,10),(11154,7,11),(9853,7,12),(4673,8,8),(10953,8,9),(9620,8,10),(11459,8,11),(9179,8,12),(5716,9,9),(9760,9,10),(9583,9,11),(9652,9,12),(4999,10,10),(9919,10,11),(10125,10,12),(4723,11,11),(9808,11,12),(5648,12,12),(0x1aa2b7,12,25),(0x162ecc,12,57),(66107,25,43),(0xadc1d,25,46),(38940,25,51),(65803,25,56),(0x652d8,25,57),(0xde4d4,25,58),(1544,29,43),(0x2af8e,29,45),(0x2be8a,29,47),(7251,29,61),(97583,32,47),(0x4e6ae,32,60),(89946,33,57),(0x1298d7,35,36),(64947,35,43),(0x277e2d,35,47),(55888,35,51),(0x1d0e0,35,54),(0x1f02c,35,57),(0x1bc2a,35,58),(0x26d2f4,35,61),(0x208a4f,36,57),(98909,43,47),(0x1b1d1,43,48),(30575,43,57),(56380,43,59),(49200,43,60),(39426,43,61),(0x21682,44,47),(0x2b672,46,47),(0x1f2d6d,46,57),(0xec449,47,51),(0x10a898,47,57),(0x80c54,47,61),(0x459c6,48,56),(0x18929,48,58),(0xead87,51,60),(0x30c5f,52,57),(0x111003,56,57),(0x1b6106,57,58),(0x8691f,59,59),(0xfe93e,59,61),(92920,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(915,![4,40,-6,0,-3,23,0,-21,15,-11,-6,-6,-29]),(2072,![1,-18,12,0,11,7,0,-33,9,40,0,-21,-5]),(500,![9,-14,27,0,-11,40,0,-3,-21,-26,8,-22,13]),(347,![40,13,-15,0,7,-11,0,-18,-4,-4,2,-5,30]),(235,![0,5,3,0,-6,9,0,-20,-40,14,-4,40,-4])]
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
theorem conclusion : AffineWireTree.Solves t4155 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4155

namespace W113Vega13.C08.N4157
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4157
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4157.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2794be9b4f06c6edeb03b90,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x40eeca0e8e05b3282416512,0x200100111100,[.raw 2 0x3fdf55f 25 0x43d023a023603330132012f02270423040305130130020c04]⟩,⟨2,0xfa7b251516ee464ca5d3c0,0x1200100111100,[.raw 2 0x1fdf55f 23 0x23d013a013604330332032f0127022302030513013002]⟩,⟨2,0x3743bcd2d8babed26dd6f14,0x100201011001,[.raw 2 0x37fdd7d 32 0x13d02193c01af3a193432331931092a052901261e192818281501aa1404bf19]⟩,⟨2,0x4870be31f2ffd8105e8838c,0x100101011002,[.raw 2 0x37ddd7f 37 0x13d0202c53a01c83601c833182b122a1529321a04a61602a21550141e10320f500e10b41b]⟩,⟨2,0x2e4b3e850375bbae8a9b6f4,0x100100110200,[.raw 2 0x37df5ff 21 0x13d013a0136013302240223020d013c020c020306]⟩,⟨2,0x13733a26af26521c39a99d4,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x1c8892a6bf951fd83063d16,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,0x250b2ab647435518cdb2d00,0x1101021010011,[.raw 2 0x177ddf5 21 0xa3d053602190218020e040d0a0c14010f11013b02]⟩,⟨2,0x2847017e1185150d9e1de98,0x200101011001,[.raw 2 0x3fddd7d 21 0x13d0205360533052e0a2302140410020e020d0f11]⟩,⟨2,0x5b5482e5818ded102a7176,0x110101001102,[.raw 2 0x35ddf5f 23 0x13c0139012f06053a0a37053405330c1904160410190f]⟩,⟨2,0xc4925f2ac530d85b52084a,0x10210101100,[.raw 2 0x3df775f 10 0x13b02012d020c020106]⟩,⟨2,0xad798fcf1659167b44abba,0x10120101100,[.raw 2 0x3ddf75f 21 0x13b020a3d053602190218020e040d0a0c14010f11]⟩,⟨2,0xcab87fc12173e5e2d1052,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x13f25f9fe7300ef28de0afa,0x1011011001211,[.raw 2 0x1d75f75 21 0x13c020c020306013d013a0136013302240223020d]⟩,⟨2,0x1dc743ccab6a722859be2ea,0x110010001211,[.raw 2 0x35f7f75 12 0x135020304013c0133012f06]⟩,⟨2,0x680ba5509be738f1bf2f7c,0x1001010110012,[.raw 2 0x1f775f7 23 0x53a0a37053405330c1904160410190f013c0139012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4157.length) := [(0xd370d3d055eb01ee1d34634,3,18),(0x31fd5a60a8f31f1b9568208,3,29),(0x26b8099ae2f31b7d8e4f9e,3,38),(0x11077ee03a8d779f3af452,3,40),(0x29c4dc42d4e9236de11224e,3,41),(0x11896364870a40a8994c13de,3,55),(0x2d2daacd04b6c813a2a00e4,13,13),(0x753b2a4c8e8caedc9d6cdc0,13,61),(0xd0c6e9c9f30720d2a7b500,14,14),(0xb056fb268151e9efab5f88,14,50),(0x19e71523490735c8ad01e8e,14,56),(0x26ab4e26f80d6556c9145ec,17,46),(0xbf5248f49a7889d6365afd4,18,58),(0x92ec7521662b06238e88edc,19,47),(0x19876767564bc34f88490fa,19,58),(0x1dbd530036760570477ae12,19,60),(0x2f8ad12abf7113d3eea154,20,38),(0x1c89827d8e2b894e262afa0,20,47),(0x2f0719b22a814f3c9373de4,20,58),(0x416cc6922707ca3e212e5a4,21,25),(0xa08d8fe2f1e9e993943a82,22,54),(0x2e917e8e353ec86718eeb6e,22,56),(0x18b059c800a29511a209f7a,23,58),(0x183af3e3e3a83c1ccba40d0,24,25),(0x57bacbf21c5ed670504371e,24,44),(0x55b70c67cbf0c5e9dd872d8,24,46),(0x61a4959ca828f9205c09fe0,24,47),(0x303d4bf94542d596b9640e0,25,28),(0x79374ce2a8f7ed36b91230,25,29),(0x15627169a12ccf8961f6ea,25,38),(0x582a3d5d9b6ec2d6be23ba,25,41),(0x639b8aaf93c8754b3d6952,25,42),(0x3e9b8403e156f5353e6e64,25,43),(0x63e6fe30c1fb76c7c36616e,25,54),(0x1b88f65eb36d4dad325719c,26,35),(0x2c9013d0195db319ab1cc02,26,47),(0x43760edd422417135b26340,28,47),(0xe89182a19ae96f64f51df0,28,58),(0xdb5ca178bea0edc8b2d6ffe,29,60),(0x83fb1a659a30ef31e3190ea,29,61),(0xea81e5b71cc2e37bea395c,30,39),(0x524d1dfb901b98108749df6,30,58),(0x193640667ae469158a29500,31,53),(0x3a38467d6d887a0eb34c42e,31,61),(0x6729a6a26de723915e32694,32,47),(0xa7a3fe0e96911887b89fe6,32,51),(0x1409336196e83f20f64d3c8,32,58),(0x80ed8a15ec7d8d9706b58b2,33,47),(0x7be1e2bc2e4154d7695d0a0,33,54),(0x4ad82b6c3307a0304f993d0,33,58),(0xaaeaad705d848dd932e6bc,35,42),(0x256aed6dd6714fa1bf0f0e4,35,43),(0x71d75359b6a98afe587ea8,38,46),(0xafc8bc7686c169cba781d,38,55),(0x6c1dc91af491d398e1bdaf,39,54),(0xbf488a7997ba5c097f2c72,40,61),(0x1508b03ec7be862fd505fb4,41,58),(0x1b2696d0090122542d67fb,41,60),(0x9fb8ae77f5f82e674de83,41,61),(0x29af032870ecbfd45689f4d,42,47),(0xedcb83dcb1e73597de9173,42,56),(0x2c59cd529641cf0d8272cb8,42,60),(0x73eb66b2ec217e3cf351b5,43,46),(0xeef5c6f6d3a4c02ea6748a,43,47),(0x3341abfd4b72471bd1a10d,43,48),(0xdeaf19114c92ab7ec23e24,43,52),(0x85223950be44aed99922a,43,54),(0xa6a54ad4bbbd22cd443c28,43,61),(0x103d3d1f68119fecc5702806,46,46),(0x5a6287fe5ec98a136e7ba44,49,52),(0x155f9c01a3a790996899bca,49,54),(0x5224e1512f367f4b24cdf52,50,50),(0x45c34cda0d3ca927f6e10e6,50,53),(0xbe4fbd098ca0d3b61e232d,51,51),(0x126a51ddc2faf378b3ee2355,59,59)]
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
theorem conclusion : AffineWireTree.Solves t4157 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4157

namespace W113Vega13.C08.N4159
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4159
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4159.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x33014,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013b02]⟩,⟨2,0x3990b,0x200100111100,[.raw 2 0x3fdf55f 21 0x13e013801360133012f01270203020f0130020c04]⟩,⟨2,0x1b36c,0x1200100111100,[.raw 2 0x1fdf55f 21 0x13e0138013603330232032f012702030411013002]⟩,⟨2,81108,0x100201011011,[.raw 2 0x37fdd75 10 0x13e0201330131013006]⟩,⟨2,97546,0x100101011021,[.raw 2 0x37ddd7d 6 0x13e02013d02]⟩,⟨2,99318,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,587,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,31620,0x10210101100,[.raw 2 0x3df775f 23 0x13b020f3e05360533052d041d02190214020e280c1413]⟩,⟨2,24230,0x100100111200,[.raw 2 0x37df57f 21 0x13e013801360133012f01270203020f013c020c04]⟩,⟨2,43951,0x110010000211,[.raw 2 0x35f7ff5 12 0x13502013c0133012f020308]⟩,⟨2,21455,0x1012010101110,[.raw 2 0x1df7757 8 0x13d020304012d02]⟩,⟨2,44014,0x1011011000211,[.raw 2 0x1d75ff5 21 0x13c020c04013e013801360133012f01270203020f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4159.length) := [(9850,0,0),(19578,0,1),(19817,0,2),(19574,0,3),(19246,0,4),(19776,0,5),(19499,0,6),(19572,0,7),(19414,0,8),(18979,0,9),(19368,0,10),(19659,0,11),(19559,0,12),(9912,1,1),(19919,1,2),(19504,1,3),(19232,1,4),(19782,1,5),(19541,1,6),(19370,1,7),(19314,1,8),(19283,1,9),(19384,1,10),(19703,1,11),(19759,1,12),(10229,2,2),(19424,2,3),(19194,2,4),(20323,2,5),(19529,2,6),(18746,2,7),(19317,2,8),(19208,2,9),(18932,2,10),(19386,2,11),(19315,2,12),(9768,3,3),(19613,3,4),(19426,3,5),(19528,3,6),(19593,3,7),(19543,3,8),(19503,3,9),(19556,3,10),(19542,3,11),(0xa77a90,3,12),(0x18fc4d,3,25),(93174,3,29),(0x2e661,3,45),(0x1e917c,3,46),(38941,3,48),(0x239782,3,55),(0x276429,3,56),(0x3b2cbe,3,57),(9975,4,4),(19180,4,5),(19547,4,6),(19366,4,7),(19875,4,8),(20291,4,9),(19805,4,10),(19424,4,11),(19325,4,12),(10160,5,5),(19553,5,6),(18854,5,7),(19428,5,8),(19309,5,9),(18966,5,10),(19283,5,11),(19187,5,12),(9772,6,6),(19547,6,7),(19538,6,8),(19556,6,9),(19532,6,10),(19533,6,11),(19540,6,12),(0x9fff3,6,45),(0x6a7dc,6,54),(0x1dfe70,6,57),(0x18b48c,6,59),(0xf756e,6,60),(10504,7,7),(19325,7,8),(18713,7,9),(19987,7,10),(19952,7,11),(20143,7,12),(9906,8,8),(20093,8,9),(19615,8,10),(19251,8,11),(19206,8,12),(10664,9,9),(19821,9,10),(19046,9,11),(19016,9,12),(9972,10,10),(19656,10,11),(19718,10,12),(9953,11,11),(20005,11,12),(10090,12,12),(0x79f4b,12,25),(25183,12,43),(0x97c60,12,55),(0x1dc03,17,25),(7800,20,25),(0x7ab45,20,60),(0x7803b,20,62),(0x1ec98,24,25),(0x4f0a9,24,46),(0x304c1,24,47),(0x53788,24,57),(0x1a09f,25,33),(42240,25,43),(0x67081,25,46),(0x683a4,25,51),(0x1c77c,25,55),(0x5a9ec,25,58),(67441,25,62),(0x9463b,26,47),(67578,27,47),(0x100cf4,29,47),(96578,29,51),(0x44466,29,56),(0x4f960,29,60),(0x6786f,30,62),(0xaa079,32,47),(815,35,43),(0x2e3a56,35,59),(0x791f0,35,62),(59282,36,43),(0x49652,36,60),(0x2517b,39,47),(0x281ce,39,62),(27562,40,62),(45322,43,47),(73207,43,48),(24467,43,52),(68804,43,57),(0x75ded,44,62),(0x1d7f7,45,58),(0x24f21,45,60),(4465,45,61),(0x4fe47,46,51),(79146,46,54),(0x3cec7,46,56),(44513,47,51),(0x6e896,47,58),(0x381f0,47,60),(0xcb1cb,48,56),(0x76e1e,48,58),(0x275488,48,60),(0x1e97dd,48,62),(0x8f68d,51,57),(16111,52,62),(0xfdf65,54,59),(92268,55,58),(0x46bc7,55,62),(0x22e621,57,58),(88601,57,60),(0x1ea91f,59,59),(0x1499ac,59,62),(0x3c753,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1227,![17,17,40,-3,-24,35,0,-21,-14,-34,-27,0,-2]),(882,![7,3,-12,2,-13,-14,0,40,-14,-40,7,20,25]),(294,![13,-35,-12,1,-1,17,0,30,19,-23,-10,-34,-40])]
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
theorem conclusion : AffineWireTree.Solves t4159 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4159

namespace W113Vega13.C08.N4160
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4160.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1d153,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,68486,0x120101010011,[.raw 2 0x37dddf5 10 0x12e022404013e020304]⟩,⟨2,0x1956e,0x120101011011,[.raw 2 0x37ddd75 10 0x12e0224020306013e02]⟩,⟨2,35220,0x1200100110100,[.raw 2 0x1fdf5df 12 0x1350133012f060130020304]⟩,⟨2,0x1d5b3,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013b02]⟩,⟨2,73349,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,6295,0x110100021110,[.raw 2 0x35dff57 31 0x13a0203047d3e7d3c4b3601c82f092b032801265a193c170a151e0e03c217]⟩,⟨2,0x251bd,0x110101021110,[.raw 2 0x35ddf57 43 0x13c013a012f02030804a63e193904a637643664344b3202933101af2f122b032a02fc192810320c08811b]⟩,⟨2,66819,0x210010001111,[.raw 2 0x3df7f55 25 0x135020304053e05360533142f052d041d02190214020e1413]⟩,⟨2,66902,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04012c02]⟩,⟨2,46872,0x110010000211,[.raw 2 0x35f7ff5 12 0x13502013c0133012f020308]⟩,⟨2,15729,0x10210101100,[.raw 2 0x3df775f 10 0x13b02012d020c020106]⟩,⟨2,221,0x1001010121001,[.raw 2 0x1f7777d 37 0x643e7d371936283419323c31412f032b501906180617161602de0301ff1b013c013a012f06]⟩,⟨2,26730,0x1021010101100,[.raw 2 0x1f7775f 10 0x13e020304012e022404]⟩,⟨2,98225,0x1001010110002,[.raw 2 0x1f775ff 43 0x4a63e193904a637643664344b3202933101af2f122b032a02fc192810320c08811b013c0139012f020108]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4160.length) := [(5761,0,0),(11370,0,1),(11304,0,2),(11397,0,3),(11456,0,4),(11428,0,5),(11421,0,6),(11701,0,7),(11424,0,8),(11236,0,9),(11436,0,10),(11343,0,11),(11337,0,12),(5973,1,1),(11942,1,2),(11433,1,3),(11188,1,4),(11474,1,5),(11419,1,6),(11201,1,7),(11234,1,8),(11168,1,9),(11314,1,10),(11769,1,11),(11919,1,12),(0x178e04,1,35),(0xbed5b,1,46),(0x8a2c2,1,47),(0x186dc7,1,56),(0x141cd8,1,58),(0x3212dd,1,62),(6025,2,2),(11437,2,3),(11216,2,4),(11518,2,5),(11451,2,6),(10957,2,7),(11246,2,8),(11596,2,9),(11310,2,10),(11703,2,11),(11971,2,12),(0x7923f,2,47),(5708,3,3),(11386,3,4),(11418,3,5),(11476,3,6),(11484,3,7),(11442,3,8),(11453,3,9),(11471,3,10),(11482,3,11),(0x27dd48,3,12),(0x39993,3,14),(21062,3,40),(25432,3,42),(0x9ae38,3,50),(0xab363,3,52),(0xad5dd,3,55),(0x2b4d8a,3,57),(0x1b4ff8,3,62),(5788,4,4),(11458,4,5),(11431,4,6),(11465,4,7),(11532,4,8),(11756,4,9),(11510,4,10),(11193,4,11),(11207,4,12),(5727,5,5),(11423,5,6),(11333,5,7),(11405,5,8),(11475,5,9),(11382,5,10),(11469,5,11),(11545,5,12),(5720,6,6),(11408,6,7),(11471,6,8),(11441,6,9),(11429,6,10),(11466,6,11),(11442,6,12),(6048,7,7),(11425,7,8),(10697,7,9),(11503,7,10),(11446,7,11),(11074,7,12),(5780,8,8),(11663,8,9),(11526,8,10),(11335,8,11),(11245,8,12),(6301,9,9),(11456,9,10),(11153,9,11),(11349,9,12),(5739,10,10),(11375,10,11),(11287,10,12),(5849,11,11),(11742,11,12),(5978,12,12),(0x11b607,12,56),(0x36d0d,13,47),(27912,14,46),(70486,15,47),(0x133515,20,47),(68342,20,54),(30666,20,56),(0x627e4,20,60),(12560,24,35),(0x388fc,24,57),(0x1b3b3,25,25),(166,25,43),(0x64b3c,25,52),(0x46916,25,54),(0x2066c,25,55),(0x571f6,25,57),(0x848e2,25,62),(0x6b006,27,47),(16834,29,43),(0xe4093,29,47),(0x2dbc1,29,54),(60962,29,56),(0xa7f7f,29,60),(0xdd779,32,47),(0xe8fa3,35,36),(0x6ef60,35,47),(0x66adc,36,60),(0x9a035,39,60),(0x24773,43,47),(13101,43,55),(1210,43,59),(30684,44,57),(0x23a44,44,59),(0x3390f,45,46),(0x89e4f,46,55),(89134,46,58),(0xdfb4a,47,54),(54550,47,56),(0x68672,47,58),(62803,48,54),(0x1107c7,48,56),(0x1d7148,48,60),(0xaff8b,51,62),(0xdf4c5,52,57),(0xa3e2d,54,57),(0xaa59a,54,59),(0x34b7d,54,62),(0x40541,55,55),(0x21df2c,57,58),(0x14c07c,57,59),(0x82f82,57,60),(0x15dbbe,57,62),(0x19d5b5,58,60),(0x526ce,59,59),(0xa8872,59,60),(0x1df77,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1328,![8,-35,-40,0,17,-6,0,25,14,1,10,-19,-37]),(1895,![8,8,-6,0,-9,-2,0,24,-7,-40,-1,10,3]),(31570,![1,0,-2,0,2,-4,0,-1,-1,0,4,1,4]),(0x22edb,![4,-4,1,0,0,0,0,0,-2,0,-2,-2,3])]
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
theorem conclusion : AffineWireTree.Solves t4160 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4160

namespace W113Vega13.C08.N4164
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4164
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4164.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x20eb4,0x1001010121110,[.raw 2 0x1f77757 10 0x13b020c020106013a02]⟩,⟨2,0x50d68,0x1200100111100,[.raw 2 0x1fdf55f 8 0x139020204013002]⟩,⟨2,11791,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1330203040135020604]⟩,⟨2,29375,0x1001101111200,[.raw 2 0x1f5d57f 10 0x1330206020306013502]⟩,⟨2,55391,0x1001010121100,[.raw 2 0x1f7775f 10 0x13b020c04012e022404]⟩,⟨2,62612,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,15904,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04012c02]⟩,⟨2,19169,0x11010200111,[.raw 2 0x3d77fd5 21 0x1436012b0f27021e081d0816081502142811012f02]⟩,⟨2,31382,0x110020000111,[.raw 2 0x35fffd5 11 0x135021938012b01261907]⟩,⟨2,60637,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,20232,0x101201010011,[.raw 2 0x377ddf5 8 0x12d020104013102]⟩,⟨2,0x194eb,0x110101020001,[.raw 2 0x35ddffd 10 0x13a02013b020c020106]⟩,⟨2,0x1e3fc,0x110201010001,[.raw 2 0x35fddfd 12 0x13a02013801350133020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4164.length) := [(7703,0,0),(13661,0,1),(14272,0,2),(14326,0,3),(15182,0,4),(14636,0,5),(14373,0,6),(13933,0,7),(14074,0,8),(14752,0,9),(14875,0,10),(13589,0,11),(14632,0,12),(8223,1,1),(14065,1,2),(0x32888f,1,3),(14591,1,4),(13777,1,5),(14036,1,6),(15246,1,7),(15191,1,8),(15243,1,9),(12570,1,10),(14376,1,11),(15401,1,12),(0x249a01,1,54),(0x18c91,1,56),(8817,2,2),(15269,2,3),(14348,2,4),(14472,2,5),(13913,2,6),(14767,2,7),(13100,2,8),(12300,2,9),(14477,2,10),(15073,2,11),(15858,2,12),(7474,3,3),(13862,3,4),(14724,3,5),(13933,3,6),(14707,3,7),(13925,3,8),(13634,3,9),(15090,3,10),(15020,3,11),(0x72c6f0,3,12),(0x43317,3,25),(70186,3,32),(0x74a0d6,3,35),(0x9272c,3,36),(85699,3,43),(0xad03e,3,47),(0x26b07a,3,52),(0x278481,3,53),(0x1f741,3,57),(0x8b05a,3,58),(8015,4,4),(14022,4,5),(14969,4,6),(13961,4,7),(14366,4,8),(15136,4,9),(13229,4,10),(13341,4,11),(15912,4,12),(7419,5,5),(14343,5,6),(14274,5,7),(14314,5,8),(14290,5,9),(15481,5,10),(14535,5,11),(13817,5,12),(8541,6,6),(13306,6,7),(15723,6,8),(15119,6,9),(14516,6,10),(13840,6,11),(15161,6,12),(0x74e238,6,35),(0x222e33,6,39),(0x746e8,6,51),(0x22f90c,6,55),(0x54182,6,56),(0x141e5f,6,57),(7912,7,7),(13824,7,8),(13979,7,9),(13376,7,10),(15308,7,11),(14215,7,12),(8258,8,8),(16134,8,9),(14403,8,10),(13271,8,11),(15077,8,12),(8528,9,9),(13685,9,10),(12405,9,11),(15282,9,12),(9024,10,10),(14980,10,11),(12293,10,12),(26496,10,43),(8693,11,11),(12185,11,12),(9218,12,12),(0x81d1e6,12,35),(48933,12,43),(0x3dfe3c,12,56),(0xdaabc,12,57),(46610,22,32),(0x27986,22,47),(0x3ddaa,22,57),(0x35c24,22,59),(0x663fc,24,35),(28363,25,54),(0x6c523,32,55),(0x1a643,32,56),(5987,33,35),(0x1e77e,33,49),(0xdc1fd,33,56),(0x30e09,33,57),(0x4374d5,35,36),(45619,35,43),(0x3e1fc,35,49),(0x3c69be,35,51),(22353,35,59),(0xaff70,36,39),(0xcb0dd,36,49),(0x9d1c3,36,57),(0x27790f,36,59),(67959,43,46),(27601,43,48),(594,43,52),(10123,43,54),(3349,43,55),(57913,43,57),(50941,43,58),(0x20433,46,54),(0x2b13d,46,55),(0x40b82,46,56),(0x18cd9,47,55),(0x3e783,47,56),(0xc7b7b,47,57),(0x946a4,49,51),(0x52be7,49,57),(21976,51,52),(0x18e1dd,51,57),(0x494fb,52,54),(0x8208c,52,56),(0x1dc66,53,59),(0xcf769,54,59),(0x2b7ead,56,59),(0x2b27d,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(153,![10,-20,-33,0,-14,14,0,-12,14,24,40,-15,-32]),(78639,![1,-2,-1,0,2,-2,0,-1,-2,4,-2,1,1]),(2625,![2,-6,40,9,2,0,-12,16,-16,-6,-19,-20,39]),(962,![12,-40,6,4,3,10,39,-13,-1,-10,15,-10,4]),(1587,![6,15,-29,-20,28,-11,28,-10,23,40,-34,-33,30]),(0x1a5d7,![1,-4,-4,0,0,-1,1,0,2,3,1,-1,-2]),(172,![15,-8,21,0,14,3,6,-29,12,7,20,-38,40]),(2899,![21,2,-11,0,15,1,-40,15,-21,12,-20,-20,5]),(1595,![23,-32,14,1,21,4,2,-16,-40,-24,18,17,-18])]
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
theorem conclusion : AffineWireTree.Solves t4164 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4164

namespace W113Vega13.C08.N4165
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4165
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4165.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x67aef,0x110201010001,[.raw 2 0x35fddfd 12 0x13a02013801350133020308]⟩,⟨2,0x201fd,0x110201011001,[.raw 2 0x35fdd7d 12 0x13a02030401380135013306]⟩,⟨2,0x24776,0x1200100111100,[.raw 2 0x1fdf55f 8 0x139020204013002]⟩,⟨2,0x253e9,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x18cbc,0x110020000111,[.raw 2 0x35fffd5 11 0x135021938012b01261907]⟩,⟨2,2152,0x110010001211,[.raw 2 0x35f7f75 10 0x1350203040133020604]⟩,⟨2,38098,0x1001210101110,[.raw 2 0x1f77757 12 0x13801350133020308013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4165.length) := [(5349,0,0),(10738,0,1),(11084,0,2),(10977,0,3),(11417,0,4),(11093,0,5),(11011,0,6),(11176,0,7),(11227,0,8),(11071,0,9),(10649,0,10),(10791,0,11),(10553,0,12),(0x12f8c9,1,1),(11234,1,2),(0x3fa72f,1,3),(10707,1,4),(11603,1,5),(10995,1,6),(11126,1,7),(10669,1,8),(10913,1,9),(11331,1,10),(10789,1,11),(0x1b0fb3,1,12),(0x3091c,1,13),(0x58d46,1,24),(0x2383c,1,25),(0x5cd8a,1,46),(0x34b53a,1,47),(0x1e792a,1,54),(0x1398a9,1,56),(5279,2,2),(11000,2,3),(10821,2,4),(10829,2,5),(10965,2,6),(10728,2,7),(10933,2,8),(11542,2,9),(11477,2,10),(11006,2,11),(10662,2,12),(5502,3,3),(10974,3,4),(10976,3,5),(10958,3,6),(11010,3,7),(11011,3,8),(10996,3,9),(10992,3,10),(10961,3,11),(0x80c0ea,3,12),(61365,3,13),(0x3bbf36,3,32),(0x4519d,3,33),(0x1bf24,3,43),(0x360d7b,3,46),(0x392fa3,3,47),(0xa972e,3,51),(0x6c00c2,3,52),(0x3ef00,3,59),(5464,4,4),(11057,4,5),(10983,4,6),(10603,4,7),(10653,4,8),(10747,4,9),(11394,4,10),(11163,4,11),(11069,4,12),(5321,5,5),(10983,5,6),(10957,5,7),(11152,5,8),(11173,5,9),(10875,5,10),(11070,5,11),(11022,5,12),(5492,6,6),(11003,6,7),(10979,6,8),(11011,6,9),(0x43306c,6,10),(10962,6,11),(11008,6,12),(0x754d5,6,13),(0x620bd,6,18),(0x6466c,6,19),(0x35572,6,25),(86623,6,28),(0xc784a,6,32),(0x167934,6,35),(59828,6,40),(96397,6,43),(0x16c363,6,47),(0x5ceda,6,59),(5373,7,7),(10753,7,8),(11241,7,9),(11511,7,10),(11111,7,11),(11031,7,12),(5323,8,8),(10823,8,9),(11457,8,10),(11096,8,11),(11198,8,12),(5005,9,9),(10607,9,10),(11235,9,11),(12006,9,12),(5004,10,10),(10897,10,11),(11265,10,12),(5378,11,11),(10633,11,12),(5027,12,12),(0xd3a50,12,33),(0x3bf481,12,35),(0x4338b,12,47),(0x381631,12,54),(0xc4e74,12,59),(0x59099,13,35),(45523,14,57),(13368,14,59),(0x3f8e7,20,57),(2477,22,32),(0x932e8,24,35),(0x46a64,24,57),(14366,25,47),(89634,25,54),(0x35a9c,26,57),(0x26f7b,31,32),(0xaa30f,32,39),(61830,32,43),(0x33a9f,32,49),(0x77b9c,32,51),(0x1df242,32,54),(28452,32,55),(0x8e8c7,32,56),(0x1c04e7,32,59),(0x47af6,33,35),(0x358e5,33,46),(88951,35,43),(0xabd6a,35,59),(0xa12f4,39,46),(2167,43,43),(0x1a9f2,43,46),(50917,43,47),(0x20366,43,52),(17647,43,54),(97308,43,58),(29905,43,59),(0x2a41d0,46,54),(0x80d14,46,56),(0x231f8f,46,59),(0x1cc060,47,51),(0x20442,51,53),(0x2c4333,52,54),(0x1c0377,52,56),(0x2e8b62,52,59),(39271,56,57),(0x719ec,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(12178,![2,-2,-4,0,-3,1,0,-1,1,3,4,-2,-3]),(22631,![3,-2,3,0,-2,0,0,-3,-2,-1,3,0,4]),(982,![2,2,24,0,3,2,0,13,2,-40,-28,7,35]),(0x1d10f,![3,-2,-1,0,-3,1,0,-2,-3,-2,4,2,2]),(237,![27,-21,-7,0,-30,11,0,-22,-33,-19,40,16,24]),(864,![13,40,-11,0,-4,-21,0,-9,4,3,0,13,11])]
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
theorem conclusion : AffineWireTree.Solves t4165 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4165

namespace W113Vega13.C08.N4166
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4166
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4166.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x277301df096b6475d3027446,0x1002010101110,[.raw 2 0x1ff7757 10 0x13a020131012e012d06]⟩,⟨2,0x3fc5d050aa689ae468cf3426,0x1001010201110,[.raw 2 0x1f77f57 28 0x13a0232311930192f192d032b022a0128642401962314201e1d7d17]⟩,⟨2,0x71cdec4697f5709a4e323c38,0x1001010101120,[.raw 2 0x1f7775f 8 0x13a02012e022404]⟩,⟨2,0x6a96e6a3d7e136443bf89300,0x110101010021,[.raw 2 0x35dddfd 8 0x12e022404013a02]⟩,⟨2,0x481cce4f1b26c3900d6ca640,0x110101210001,[.raw 2 0x35dddfd 28 0x32311930192f192d032b022a0128642401962314201e1d7d17013a02]⟩,⟨2,0x1224f46ada2847cf5416df9c,0x110121010001,[.raw 2 0x35dddfd 32 0x293344b2d012b01280a2603c224461f3c1d281914171e15640603c219013a02]⟩,⟨2,0x372b40e6e4c2ecb012f46786,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x7345d170962e1b4477b983fe,0x1200100111100,[.raw 2 0x1fdf55f 25 0x143a2839283514331431142f012b0821121102105515013002]⟩,⟨2,0x14776bfd099cc43e2c6b2e7e,0x110120010001,[.raw 2 0x35dfdfd 32 0x1939323702c5344b31012b032a032901c824281f3c1d3c18039017013a020604]⟩,⟨2,0x529e09ec79c5a0a67989de1a,0x1010210101100,[.raw 2 0x1df775f 8 0x13102012d020104]⟩,⟨2,0xe13a5eab08c841d04986504,0x101201010011,[.raw 2 0x377ddf5 8 0x12d020104013102]⟩,⟨2,0x51018e35e732c22e9a622b2,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x2dd43ddf2d0db39c25e89936,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x1ad1ae22a81aa234c29c638c,0x1010121101100,[.raw 2 0x1ddd75f 14 0x131020604013a0134012d020108]⟩,⟨2,0x326a764bfa09b4ebf5d9be32,0x1001010121100,[.raw 2 0x1f7775f 13 0x193a012b01261907012e022404]⟩,⟨2,0x65e72e8c8a1405847d19454e,0x210011000111,[.raw 2 0x3df5fd5 23 0x135020604023a0239023701330131012f022e01250411]⟩,⟨2,0x4dd2065b71e333da81a38552,0x110010000211,[.raw 2 0x35f7ff5 10 0x1350201330206020306]⟩,⟨2,0x14ee23cbc9666b8697e2aec2,0x101020010011,[.raw 2 0x377fdf5 14 0x13a0134012d0201080131020604]⟩,⟨2,0x1f754d997063f3d9d3f9a614,0x100101210001,[.raw 2 0x37dddfd 14 0x12d0224022306013a0131012e06]⟩,⟨2,0x4a8a9358693b642834e37094,0x1100101211000,[.raw 2 0x17ddd7f 21 0x12f021436012b0f27021e081d0816081502142811]⟩,⟨2,0x4da27c650ab585fd8b42d4c,0x210011001111,[.raw 2 0x3df5f55 14 0x135020602030601390133013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4166.length) := [(0x13d5f74cddd3f36fca691e20,3,40),(0xde48dce9bcec73e2b2b3153c,6,13),(0x3787fc0239f338915aa09dd0,6,38),(0x3aa7ec53b7a23a9ff2b67d46,6,40),(0x193668891e9f157be0af5bfc,14,14),(0xda1bb03f35bc4dac5558229a,14,47),(0x3dca6fa02868c58f58b1250,14,52),(0x1ed168d5a51c851dc25f456,15,43),(0xad3b3f100b89613f702a160,16,43),(0x359237b424ba38553adf949a,16,57),(0x6fbd7052d7f7d09fa42006c8,17,35),(0xb6b769665474c3f60f89549c,17,47),(0x293e83380c274ebd84e358b68,17,57),(0x1ca29d0a11593360c811273c4,18,35),(0x53926d0fc34b8ca3d4ffe17a,18,52),(0x630ba030f175a35edf2b4c1e,20,54),(0xa7ce2a4e6cb5a7ded5c24b2a,22,47),(0x33eda34d5a37f91c590947f6,22,49),(0x6ebc0d0e505562a9b430a64,23,32),(0x105e4b99d45421be146a070,23,43),(0x12da3f5d92a0fdd8d7695f44,24,25),(0x12304f6818efc1cc4d712b0d0,24,35),(0x139bef4a2ce8c599dfb677562,24,39),(0x36d5fb8b4105260602561a0,25,31),(0xd8124bb607c601b90a1afca,25,43),(0x182c899ba609bfd5c8bc6c7b2,25,45),(0x1125d8c83e58c595fc9cd0da,25,56),(0x1362eebc7fd58d4fb00ce32,26,43),(0x47c080610fcd7a574676498e,26,58),(0xf6ae7c27b65fc04ed45114c0,27,52),(0x6e0fc46ffc4f1b5ab5e35d2c,28,49),(0xc063210e5170923bb48882e4,29,29),(0x2fd5e48f15242c2d6759c2dcc,29,45),(0x8f2debfbd87d633ddc3b52cc,29,52),(0x2516df7f5510cca464d78932,29,56),(0x779ae718292ceeb9e85a034,30,31),(0x146784efb71c4fe5830f0f8e4,30,36),(0x192e126730d88ae46dcb20e,30,43),(0xa22aa92a98b4575999cd66c,31,31),(0x5eb61406afa235c5d8be625c,31,32),(0x1aee0de156c82fcbdf1a6624,31,53),(0xfb95f2227cc99248397778,32,36),(0x93f9beb6f07cfb9d63033aa,32,42),(0x23e1c857066c16acf3c53ac1e,32,45),(0x5949974d4db2be19a6f16e12,32,49),(0x4686b7e17488ff9aa21ca714,32,57),(0x251d3e9c9f816364cb34adc40,33,36),(0x12bf58eaed13a1dede66892f2,33,47),(0x3fccc9c5f3b41d5fe96b454a,33,52),(0x66d52752f9d8a1da5f25af12,33,53),(0x2898363110c3d41347e6a304a,35,50),(0x6435e7c2a33848be48e2661a,36,38),(0x9f80632a7d61876cd0a0ac7,39,42),(0x6a12f8befce4c91ba8a0b551,39,56),(0x12455d2f12689a0fb045bef,40,43),(0xe45559a6f870c9d1a6e3bfd,40,49),(0x1fe2a0fa22b6155512fe4cc1,40,52),(0x6e2a63fe369742eb86d941d,42,58),(0x15a10268ecd7ced6b7aceaf,43,43),(0x30da935084772949d8e26c48,43,47),(0x7e27f43834459578882f34,43,49),(0x31f4cf9d9aaec15819b25e7f,43,50),(0x1e0ec06d746c796374c29674,43,54),(0xe676db49a35c02086b89caef,50,50),(0x9f03cb83744e29e303e99a7a,50,53),(0x345dc26ca4822f4d2c80b33b,51,51),(0x395498af438e4d942bfe40c,51,57),(0xc37596d8f1c94b784f143710,52,55),(0x49978a24bb71ac83f876d5eb,53,53),(0x7d1603e0e01bd7e1dd163801,54,58),(0x115e94fdc66021fb54bab9f0,57,57)]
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
theorem conclusion : AffineWireTree.Solves t4166 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4166

namespace W113Vega13.C08.N4169
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4169
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4169.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x480bf0ba280d7396e0a0,0x110201011001,[.raw 2 0x35fdd7d 14 0x13b0131012e0601380135013306]⟩,⟨2,0x231e1edfcf2f52e4bb96,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x1125f04060747894e3ba,0x110101011002,[.raw 2 0x35ddd7f 16 0x13b0131012e06013a01380235013308]⟩,⟨2,0x56a9ed6096a5519d88ea,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,0x13638422d3e42bbd2558,0x1001010100112,[.raw 2 0x1f777d7 16 0x13a01380235013308013b0131012e06]⟩,⟨2,0x100a95e4ed94073ca35e,0x1010210101100,[.raw 2 0x1df775f 8 0x13102012d020104]⟩,⟨2,0x121b1d0b4a3b117f09ea,0x110020000111,[.raw 2 0x35fffd5 11 0x135021938012b01261907]⟩,⟨2,0x4f959ad40845ec61a10,0x210010000111,[.raw 2 0x3df7fd5 29 0x135020a3a05380a3705361e2f052e052c0525021d06140811040d3719]⟩,⟨2,0x693a3b1a47ed95c1062,0x110010001211,[.raw 2 0x35f7f75 10 0x1350203040133020604]⟩,⟨2,0xfd4e6300890f614730,0x11011201011,[.raw 2 0x3d75f75 14 0x13a013001270601350133012f06]⟩,⟨2,0xcd7cb3d0fb3eea22794,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x11cf8947320f6ea3bd84,0x110021010001,[.raw 2 0x35fddfd 14 0x134020604013801350133020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4169.length) := [(0x54eec10b4ccf9b1ea72c,1,13),(0xace631d0855d1acd0e3c,1,24),(0x6232024648b4c9847e18,1,25),(0x65a49c5dc23f8e28dd74,1,29),(0x1e493f3b745a0842d95d0,1,44),(0x15b72db6d0db0f4e572a,1,56),(0x5edc6f104ca76822d942,3,52),(0x1010ba65fdfb37d37338a,3,55),(0x224c3fe89327ce750858,12,14),(0xffe7985eec98ae227ab4,12,21),(0xf6bba4d83da6737fe68,12,53),(0x24243e0bb4c8388ab0fe6,12,58),(0xb24dcfb66519d1a91d8,13,25),(0x1420c22e9a0e53a73296,13,54),(0x2a15b63d1388f4b99e34,13,59),(0x8470c932689fbe97b398,14,53),(0x3e53dfc35ea052057fae,17,47),(0x9874a46489d50334fee,24,46),(0x2628eb057549bd6cd4c6,24,54),(0x196f9c3c69f282353910,24,56),(0x1a8caea60f08622aa5ac,25,25),(0x5490c1502359af7b284,25,29),(0xb7935a64cdf5428fa1c,25,32),(0x432ce4d487ac4b1c46,25,38),(0x8f8760c98615754396b0,25,47),(0xa4a045153866952e91a8,25,51),(0x4448e9ceafae03fc9cf6,25,54),(0x67608316bf7f7d52216e,25,57),(0x51f2202f9d1b1a4c4d28,25,59),(0x97629053611676654b6,26,47),(0x4c207f8717e2e1b37096,29,57),(0x123febb492aadcce855f4,29,59),(0xebac15e288ac3bb88d4,30,59),(0xc75b8fdedcf3d493bd68,32,36),(0xbb3ddeb1dab1fb58a2c,32,42),(0x659284bd1f74c6762e08,32,54),(0x31329cde73428b248c98,32,56),(0x40bd8060894259a2d402,32,58),(0x83624291a84d573bfe,32,59),(0x94cf5562d79472fdd84c,33,35),(0x24ba5e45aa8703e4dca4,33,47),(0x161c522eab3bd438b8,35,43),(0xfa0f6df7bc927302fe72,35,47),(0x1675feb4a63675783a49e,35,50),(0x14eec1f10e3c6f8d33a4c,35,51),(0x1b17f0cb335aa5ad0e590,36,53),(0x178786375fc2a40166a1,38,59),(0x5982a7bfffe03a5aeb06,39,39),(0x776145d7b3a5d05fb674,39,52),(0x8df05ff3a0e83cdfb622,39,56),(0xf332050e253bdf3fcfcc,39,59),(0x176e522f52a6df905b8,41,59),(0x3de790c95912a43cda,42,43),(0x197f1fe06c15d15dd4,42,57),(0x1556e554cc82906c6a12,43,47),(0xd04375ec11502db7a2a,43,48),(0x3264efe2f33423d2faf,43,49),(0x1a764bef30d64d5ef397,43,53),(0x396e4cf6435ae25b67e,43,54),(0x17c66ae3f8105a93cb89,43,58),(0x12990f6621ff61d13db1,43,59),(0x8b06a78e453c64a5267c,46,46),(0x3669a27ad72e30c11dfb,46,54),(0x12571ac55a3fa3852e3a4,46,55),(0x4ac2bac35eb5d76beda7,46,56),(0xa3c01bb3f7c18171f6b,47,47),(0x1bd1311307ff28924ed6b,47,50),(0x24a0b9e9ce66708626cf7,48,57),(0xa0dbca0ca6605c1e3159,49,58),(0x43b041970aab73a16f8,50,50),(0xa4dd189be7aaffb874e1,50,53),(0xf75e08052d9e9db140a,51,51),(0x1feacab68354d06d602b,51,58),(0x8565358bafe2054f6274,52,52),(0x345787b0bcc7d3f32f4d,52,55),(0xddd405736d6c3434d558,52,56),(0xf6685da25f96890e04a,52,57),(0x8565358bafe2054f6274,52,58),(0x3d955ec3334ed5a07098,52,59),(0xd1e3081f5b97f399a2,53,53)]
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
theorem conclusion : AffineWireTree.Solves t4169 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4169

namespace W113Vega13.C08.N4172
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4172
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4172.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x3c3ddd2968ff209ee2930,0x1101001010021,[.raw 2 0x177ddfd 6 0x13d02012702]⟩,⟨2,0x7623b82b7b271b893cc98,0x2101001010011,[.raw 2 0x377ddf5 6 0x13d02013102]⟩,⟨2,0xd92632d8f0ce40debaa60,0x1101001020011,[.raw 2 0x177dff5 11 0x13d02012b192701261907]⟩,⟨2,0x230dee4307bc182bb004f0,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x87141eb254665dcbe42c8,0x1101001210001,[.raw 2 0x177ddfd 39 0x48d3d03db3a01af3602933401963301962f022b142a022802de2346203c120a0f07e81b012702]⟩,⟨2,0xfc8b88869b9c0d03482a8,0x102101011001,[.raw 2 0x37ddd7d 8 0x12d020304013b02]⟩,⟨2,0xedbe52f13bdfa60c5bdd8,0x1101001010012,[.raw 2 0x177ddf7 39 0x13d0206b93a01af3901c83703a93602f73506eb310c2b022a03c22705bc246e1f01aa1d06eb19]⟩,⟨2,0xef6dca34a4fa495d03b40,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,0x2205ef0e080c165cd4d18,0x1001100111200,[.raw 2 0x1f5f57f 12 0x13302030401390135012f06]⟩,⟨2,0x44754c4b1f60ce827f298,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0xf9f76dc9fd6e01df44f90,0x210010000111,[.raw 2 0x3df7fd5 25 0x135021e3d053a0537232f1e2c012605250c14081202115f15]⟩,⟨2,0x1e00c872704b41cca690,0x110010000211,[.raw 2 0x35f7ff5 12 0x1350201390133012f020308]⟩,⟨2,0x5b3b266f2a7ba27e6fb38,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04012c02]⟩,⟨2,0x94bddc0958d192470c738,0x10110101102,[.raw 2 0x3dd775f 39 0x6b93a01af3901c83703a93602f73506eb310c2b022a03c22705bc246e1f01aa1d06eb19013d02]⟩,⟨2,0x1cc1ae0e6557a4c3291f70,0x1001001211001,[.raw 2 0x1f7dd7d 30 0x13a020a3b46365535323302293c275a240e20141e1c1d0e19261001d719]⟩,⟨2,0x298ab0eda20dae1c62850,0x1001101111002,[.raw 2 0x1f5d57f 34 0x4bf3a0293380293330293310b2b012a1421641f6e1d14170a147812078419013502]⟩,⟨2,0x48fde06df769a268720c8,0x1001121111000,[.raw 2 0x1f5d57f 11 0x1938012b01261907013502]⟩,⟨2,0xd0ed34e93c0ac925750,0x1010210101100,[.raw 2 0x1df775f 8 0x13102012d020104]⟩,⟨2,0x82acdaa8526d2a900fc30,0x1001021010011,[.raw 2 0x1f7ddf5 38 0x13c0201fa3706b93601fa3404f131032b0d2802f72701e62001e61f641c1e140298100fe919]⟩,⟨2,0x1601bc34b12ae603db5678,0x1001011020011,[.raw 2 0x1f75ff5 27 0x13c021e3b2837053605330a2e022b2620021604141410020f6417]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4172.length) := [(0x2bdbbe9c64aadd1546a00,3,14),(0x7e373afd5b9b7d0b97c238,3,52),(0x817ca0c1453e9431c55b8,14,39),(0x6bc3d598cf05cd43d6dac,14,43),(0x8384da4e5b7e2f3befec8,14,61),(0x12755422360174c97fe1d0,18,61),(0xe4648324132aa0e1be810,19,61),(0x3320498d60c99d2be54f80,20,49),(0x6e860a7c5b6d8e191896b0,20,58),(0x3798381b78de8d1f56280,22,36),(0xfe9b8603b933ced471070,23,61),(0x2232ba6c6dbf3dc1b4dd20,24,57),(0x237d2296f0fe3829320aa0,25,54),(0x1378a98148484da21ce8,25,57),(0x8aaed461a2ed933f153948,25,58),(0x17a1fce651974f8b010c38,25,61),(0x3f5fe0b4733a822c5c44b0,26,36),(0x11f9eb204a89ee88928cd8,27,61),(0xed436735df96762acdea8,29,29),(0x41fc12ae5b38995f49db4,29,45),(0x177c4d6073347fdaa286fc,29,51),(0xe864fdf8d09dbb6f7c2d0,29,54),(0xbae4cdbd62c02ba4fbf7c,29,55),(0x6c664bd2f0bc3aa86ad37c,29,57),(0x7debce60dc47def58474c,29,58),(0x31eb0c81124699aa26356c,29,60),(0x18df31a1a32ab01165976c,29,61),(0x26c6f121591b2f758c5460,30,36),(0x414e35593559b808506f0,31,36),(0x1cebeb8754a191a751de70,32,32),(0xe23b43568c0711d9f286c8,32,45),(0x1d434194186ad53c769628,32,52),(0xfc5ad44e0def05ba6fe78,32,53),(0xda59c283722db65e4c750,32,54),(0x730b2e975d502a35df3a58,32,58),(0x72fd1716c6f46ee6970e60,33,58),(0x15609aedb788ecf0a47f218,36,39),(0x6731393310ea82e3f8c8c8,36,55),(0x246fc19bd12f7d061e972,37,43),(0x299c0944f3afe7f37c92,38,43),(0x504b10a5f00ed01f1370,39,42),(0x510bf6b170d5ef86783914,39,45),(0x77af0ea05afc3c8d73d88,39,52),(0x2976fa8471937e4d773d4c,39,58),(0x5cc68d84bbca18c22fc0,40,43),(0xc3118382eafc83485cfc4,43,45),(0x1c11cfd662ab45e9b4ed56,43,49),(0x571d1c1e7c3342fa95e07,43,52),(0x5aae0993132a9bdf42a37,43,54),(0x9f0226a622fde19e7d7d5,43,55),(0x997df50d87a71ce83950,43,56),(0x903dfa60df2d4011e8990,43,58),(0x6d49dbc4dd746e49797af,43,60),(0x13aea36fc06977da882e52,43,61),(0x7577a9fb26e878d17d1ef0,44,57),(0xfef6cb93cf748561537e44,45,56),(0xa721068d8291623ae18cc0,47,53),(0x930e72cd8984cca5c3fbb0,47,55),(0x7cec08e0f94979fa162dd0,48,60),(0x37d520c781a0a13e47f6e8,49,49),(0x86fa3cbd2b790037d18308,49,59),(0x37d3d869a5c8c0193ca150,51,51),(0x724bbb94377ddd472c2968,51,58),(0x34c053c6294d9daa56a554,51,59),(0x5d71b54b11703365c94c78,53,53),(0x766ef5b7a30c1c6934efc8,54,57),(0x43ee5c4963d17b08085404,54,60),(0x1c97aca48228ee88653f70,55,60),(0xa48fa9e3dbea31919c3420,57,57),(0x88eae9a32fd291ca992230,57,60),(0x283716c72422e9343f0b50,58,60),(0x283716c72422e9343f0b50,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4172 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4172

namespace W113Vega13.C08.N4175
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4175
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4175.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x1d4892d484402bff9fbe51aa2,0x1001010201110,[.raw 2 0x1f77f57 29 0x13f020f3d053a0a34192f012b012a0a230420021e0a1d021602152319]⟩,⟨2,0x220006bfd668b3ae1be6c6a1c,0x1001010101210,[.raw 2 0x1f77777 27 0x13f02053e053a0a3505330531052d0a2402210420021d020e0f17]⟩,⟨2,0x15e906c4723179c905ca66f46,0x1010210101100,[.raw 2 0x1df775f 21 0x131020f3f0535052f0f2d0a240221061d02191411]⟩,⟨2,0x11e99c11ece051037127adfb2,0x20110101100,[.raw 2 0x3fd775f 8 0x13d02012e020c04]⟩,⟨2,0xba1a21858410af1b1bcf3b9a,0x1001010121100,[.raw 2 0x1f7775f 13 0x193f012b01261907012e022404]⟩,⟨2,0x111b67afb039486218b98d2da,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x251919ba2c5445d4a423a79a8,0x110101010021,[.raw 2 0x35dddfd 8 0x12e022404013f02]⟩,⟨2,0xcce2a5c989d7f822848aa0fa,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x39eb1897a31fb4a0cefd44b6,0x110101010201,[.raw 2 0x35dddfd 27 0x53e053a0a3505330531052d0a2402210420021d020e0f17013f02]⟩,⟨2,0x80127ede99e08ff52547d14,0x1001120111000,[.raw 2 0x1f5f57f 36 0x2d3f143e143d1e3a553819376e3419334b2f012b141d2418201401be1b01390135012f06]⟩,⟨2,0x13b66e7726e69290f13fc2554,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xddb21b1bf320954aea80e332,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x2603800a70de35343b03e5268,0x1100100111200,[.raw 2 0x17df57f 31 0x3c3f143d283705364b357d33413201a52f012b0a211020021001be19013902]⟩,⟨2,0xa6fe65466896e4bd509a0d6a,0x102101011001,[.raw 2 0x37ddd7d 8 0x12d020304013b02]⟩,⟨2,0xb9ba2cf5877936bd99918550,0x111001020011,[.raw 2 0x357dff5 33 0x12e025a3f5a3e0531052f042b01b42402212620021f04192c182810020e01c81b]⟩,⟨2,0x821965fffc7073a8db67de8,0x1001001211001,[.raw 2 0x1f7dd7d 30 0x13a020a3b46365535323302293c275a240e20141e1c1d0e19261001d719]⟩,⟨2,0x50fe8b816779da1031bc53a,0x1010010101112,[.raw 2 0x1df7757 17 0x13b023a0135013201270224020d012d02]⟩,⟨2,0xe20506a46a4f706da359fca4,0x1001021111000,[.raw 2 0x1f7d57f 37 0x13f013e013d012f012e0a643703f435092b042a04d824281d01821b281828145a1006b915]⟩,⟨2,0x11824636ab3b4e0a48b7e11b4,0x1100101211000,[.raw 2 0x17ddd7f 21 0x12f021436012b0f27021e081d0816081502142811]⟩,⟨2,0x3ada6e844a25d1e526eb3ff2,0x1001021010011,[.raw 2 0x1f7ddf5 26 0x13c02733d19375a361935022814201a1f101c2e10100f02a715]⟩,⟨2,0x8008cacff55b5a8ff39fa518,0x210010000111,[.raw 2 0x3df7fd5 26 0x1350201963f193a193701af2f0428012619253c1d321102c513]⟩,⟨2,0x761de634c2df631fea30ea62,0x110020000111,[.raw 2 0x35fffd5 11 0x135021938012b01261907]⟩,⟨2,0x3a34aa145377fb6d8b2273be,0x110010000211,[.raw 2 0x35f7ff5 12 0x1350201390133012f020308]⟩,⟨2,0x4c262ad8e212335087671a7c,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04012c02]⟩,⟨2,0xa6dac5b89ebff69a9f35577a,0x1110020000111,[.raw 2 0x15fffd5 12 0x135020c04013d013c012c06]⟩,⟨2,0x9dbada725920eb247e133ece,0x110010000112,[.raw 2 0x35f7fd7 34 0x1350204bf3a0293380293330293310b2b012a1421641f6e1d14170a147812078419]⟩,⟨2,0x376c911db5496b77c71e5b62,0x1110010000112,[.raw 2 0x15f7fd7 12 0x135020c04013a012d012706]⟩,⟨2,0x85f90615b9161f56a5ef57ba,0x1001011020011,[.raw 2 0x1f75ff5 27 0x13c021e3b2837053605330a2e022b2620021604141410020f6417]⟩,⟨2,0x18794eb771ddd8dd532b36756,0x1001011020001,[.raw 2 0x1f75ffd 17 0x13e02193f012b0c200c1d021a0c101e0d]⟩,⟨2,0x251afeea362d5fb3754351b0,0x11210000111,[.raw 2 0x3d77fd5 29 0x193f193e193d4b39323732351933012b012a6424141d1e147d19012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4175.length) := [(0x14c497386889a079a3283700c,14,14),(0x47d810d2dc926a11af3ec5e4,15,43),(0xf006d398f6e36c39cd38ea6c,16,16),(0x1195aaaa24f153521582089a,16,43),(0x366cb00444bab3eb6ee2330e,17,43),(0x46b7741a434649d08abc17ada,17,47),(0x412b0ddde10f59e2d9f91916,17,54),(0x69a6b27a84fe82c39bd81da8,18,43),(0xf653d9d80bd60fb6fed72122,18,54),(0x109b30848a16db30133941fce,20,49),(0x33199af5c501d64d7b88ec1f0,22,62),(0xc1ad512a11375e03b2c34,23,25),(0x4173bb2cd2dc73de9c9750dc,23,35),(0xe1c21ee0eb4664cb942b3438,24,25),(0x1a26965367dfeb875728ed224,24,32),(0x160a0b9977fc0b9173abda10c,24,35),(0x46ababef0b60c69e5b0a29036,25,57),(0x89285fe7cc002193ca397d18,26,47),(0x31cb3ba9642880c81b17ac79e,26,62),(0x1bb46d68a826e9135217df9fa,26,63),(0x428a02ba704e70092f6258fb8,28,47),(0x3d7ac116aa255cb70db2d4098,29,29),(0x22859065a27bc54af8656390,29,42),(0x2e684e042b727294eef020310,29,45),(0xb5fc486fff3908add33b7450,30,31),(0x120482bd736d58d2cab73bf6,30,43),(0x267b5c6dedb2d8a26b7d57ff6,30,45),(0x1c9b8c249afa377f51b16dd8c,30,61),(0x49424585cf4742deb08025fc,31,31),(0x25f62990e42eb7616d194c148,31,32),(0x11c38f23c202d0d3c6d5b244,31,43),(0x2762f31e780efb8bff383c406,31,52),(0x91af29a0d5b3d85c9dec6a64,31,53),(0x532827cf3acd184f9d390cb8,32,32),(0x1a88d9eafb2c010338098d6ec,32,33),(0x381273f27860c747f292ebde,32,42),(0x2bcc6a2bd43c829871b5440c,32,43),(0x26bfd9e76feaa63a93ec220de,32,45),(0x775e6372fc8e20368ee224d7a,33,47),(0xbdd6755f1dc01ed3d4ceef88,35,42),(0x7cb109a757011173c4f6ab46,36,38),(0xf946dd2c41741f7b73f3404a,38,47),(0x212c77f037e675bc4c265654,38,63),(0xae79ff6d3949dcd100b3caf6,39,42),(0xa24bbab5e804035aa0e832d2,40,53),(0x2f846fb5fa1491ff66945cf2,40,57),(0xc65239b6aba2ec179db437f2,40,58),(0xd89bf93bacd440aad6c705dc,40,61),(0x29c22957a2f5847785f5e1e2,40,62),(0x1650d0b56ff606f894d05d6d,41,45),(0x91a20cdbab2514e3fb7e3174,41,55),(0x50889e6a7295b8989458102c,41,58),(0xa57226bf7ab8cee4a9e6012,41,61),(0xcced64a7c2090dc59c18ab49,41,62),(0x29230764f66dca7913e8f508,42,57),(0x478f9bad91fb7200496b07b,42,58),(0x6dc5fb8e48ce3dd987e85206,42,63),(0x3b7d9e4ec12818c4736940e,43,43),(0x7ea0798b2427f3d5242e686b,43,47),(0x8b9e1fb4d1d30a2527ddfc0d,43,50),(0xb516845ba8e9e523a4b9cdc76,50,50),(0x5258bd08efae7d32df2cef0c7,61,61)]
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
theorem conclusion : AffineWireTree.Solves t4175 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4175

namespace W113Vega13.C08.N4176
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4176.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x53c0cdb87aa5f4b5bc2334,0x110201010001,[.raw 2 0x35fddfd 12 0x13f02013801350133020308]⟩,⟨2,0x3afc51a9ed9ed2cc890f58,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x718f3e24ffa803975ca8d4,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,0x3e490c3c74771f4f3919a,0x101201010011,[.raw 2 0x377ddf5 8 0x12d020104013102]⟩,⟨2,0x3f0cb50f35a4923c3ed70e,0x120101010001,[.raw 2 0x37dddfd 8 0x13f02013b020304]⟩,⟨2,0xecec874fbec743f9933ec,0x102101011001,[.raw 2 0x37ddd7d 8 0x12d020304013b02]⟩,⟨2,0x384067a4284adf474738ea,0x120101011001,[.raw 2 0x37ddd7d 8 0x13f020304013b02]⟩,⟨2,0x9d380e9cc0dd4beeee5e8,0x100101211001,[.raw 2 0x37ddd7d 29 0x53f2d3a19371436142f012b50242823081f0c1e061d02134619013b02]⟩,⟨2,0xec7a1589bceeeef9eb078,0x1001010100112,[.raw 2 0x1f777d7 14 0x13a01380235013308013f020304]⟩,⟨2,0x905ea2c46bc9d159f186c4,0x1001010101112,[.raw 2 0x1f77757 14 0x13a01380235013302030a013f02]⟩,⟨2,0x171b64994e06d146ea788e,0x1101001210001,[.raw 2 0x177ddfd 29 0xa3f193a0f360535053405330a2f052e0a230613040e140c2819012702]⟩,⟨2,0x6b21411b107452a9b417c2,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xb57d81bcc092a73aefa08,0x1001011201011,[.raw 2 0x1f75f75 27 0x13a0138013506053d053b0f3505340f330a2f0a220620041d1913]⟩,⟨2,0x24c14dcd066a6fde07e10a,0x1001100111200,[.raw 2 0x1f5f57f 12 0x13302030401390135012f06]⟩,⟨2,0xdf296c2ad83e613accaac,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x6f9a38bdecf3c2a569e20,0x201101111000,[.raw 2 0x3f5d57f 8 0x12c020135020c04]⟩,⟨2,0x20485447add38fe2940726,0x1001021010011,[.raw 2 0x1f7ddf5 26 0x13c02733d19375a361935022814201a1f101c2e10100f02a715]⟩,⟨2,0x291f5e5f8ba801049ac5aa,0x1001021010001,[.raw 2 0x1f7ddfd 30 0x13e02283728361434032b05270820461e181d101a08161614381001f019]⟩,⟨2,0x1ec94762e3074022473dea,0x1100100111200,[.raw 2 0x17df57f 12 0x1350133012f020308013902]⟩,⟨2,0x201fed894b7267dc6e46fc,0x1001011020001,[.raw 2 0x1f75ffd 25 0x13e02143b193705330a2e012b05271620021a0e1064013c15]⟩,⟨2,0x448f52fb162e3781fe4df6,0x210010000111,[.raw 2 0x3df7fd5 29 0x135020a3a05380a3705361e2f052e052c0525021d06140811040d3719]⟩,⟨2,0x82284999b2ea9634c9c6c,0x210010001111,[.raw 2 0x3df7f55 29 0x1350203040a3e0a3b053a053814361933372f0a250e1d0213040e4617]⟩,⟨2,0x2da069ef22423a6e144fb0,0x110020000111,[.raw 2 0x35fffd5 11 0x135021938012b01261907]⟩,⟨2,0x11e3cfa83cfbcab231a326,0x110020001111,[.raw 2 0x35fff55 42 0x13502030406d23e02ac3d4b3b048d38193602933406873302de2f0829072601d21e01821d5a190a941b]⟩,⟨2,0x2088e5592b179945a40cb2,0x10110201110,[.raw 2 0x3dd7f57 29 0x127020a3f193a0f360535053405330a2f052e0a230613040e140c2819]⟩,⟨2,0xa00c02ca40fe500fb5124,0x110010001112,[.raw 2 0x35f7f57 19 0x135020304193f193a19381933012b012a320d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4176.length) := [(0x31d595a1e24e141c11b01ac,1,17),(0x1100f4fc466188611277c1c,1,26),(0x1ada6c19d2d99ce743baac,1,42),(0x5b3cd3343189c03c1c0dc0,14,35),(0x7a89eb66113b9dbcd63614,14,47),(0xcf0b4a3a68445b47c91446,14,53),(0x7469b50cf2e4a9d96ebbf8,14,58),(0x82172ad1525212b5ca2f0e,15,53),(0x4eca7f64e6b3ee7926778,17,35),(0x2624ed2b292747c78619d18,17,47),(0x538b3676588a33fb2a2374,17,54),(0xd1b26f5c58aee16b8d95f6,17,58),(0x4723013d6bbe160a214268,21,53),(0xeecdf7de909b58c9dd6aa8,22,35),(0x12c16dedab5a99b650523c0,22,47),(0xcf0b983210ac1a32a70658,22,58),(0x4bea2ae98110632da908f0,24,54),(0x9510aed25fbea0d0458cea,25,55),(0x175f43bf508921dee6456c0,25,62),(0xd4c3d80485b408f208f84,26,47),(0x6171aa2ac82b6036066774,26,51),(0x86facb9e2900daf2413538,26,54),(0x3e9931c818f00f126281c0,26,58),(0x97281906f77da3257e607c,26,60),(0xf2563d5322623320a561e2,27,60),(0x8a5d121822a94693264f28,29,29),(0x190c5132abe72f0adb63316,29,62),(0x5226e5a6f1fa7ff89d1e00,31,32),(0xc8dc8bf85d40a753f3cb00,31,54),(0xbb486aefb20bf9c853cf9e,31,60),(0x16d6ae83e4b1e976af88264,32,36),(0xe8b6c512bdbf5ac9a24162,32,53),(0x7a898f30082b00c71627e0,32,54),(0x7a9cba83d9b1c2c3f6a9f2,32,55),(0xf3581ccd614914b8567f36,32,56),(0x7831525d85ce381dc7a6ca,33,47),(0x9aa395e95fa52228627e30,33,60),(0x2ac72b4a69bda68d429ae2,35,42),(0x4ae84bbae903847783ea6,35,43),(0x1356b0b57b33ce0bca8d04,36,38),(0x4014bf051057a40e20aa552,36,52),(0x86238f8880adc0df41a2f,38,47),(0x131e7f0891e06eb487565,38,53),(0x3608a475575e33ef6379cf,38,58),(0x17877b7a5c868b5d1ff709c,39,56),(0xcab6dd39e1aa35b5d5a09,40,62),(0x1749ac03844669f5d4c6b,42,53),(0x633091c836a81e993375a,43,46),(0x71b8064a6cdb0a1f355445,43,47),(0x16b2a79e9ba0d1c2ff89b9,43,48),(0x157305dde548c159086849,43,50),(0x741308336fce4e21d0e1f,43,52),(0xb1cae6bf045fd220cb8b0,43,53),(0xa0fbd7c570de1c03d3b2d,43,54),(0x41fe13a64426a1a687046e,43,58),(0x10460fde72e818987d4cc0,43,60),(0x45236d50af98bb3d0959284,45,46),(0x2275e96846a92d1f1bce2c5,50,50),(0x9b9beba9fdc04ea3811b6d,50,59),(0x13f3c64ef845318ab083272,51,51),(0x77f9f2c6a902fcd60aef1a,51,59),(0x28e22f40e2c5a6b685eec9f,52,55),(0xd8f532679d555fd4dfaf40,54,57),(0x9b2775768b67d8058f28a5,57,57),(0x23ff09d5bf3d06372814497,58,59),(0x50d804a53a4d97759ac317,61,61)]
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
theorem conclusion : AffineWireTree.Solves t4176 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4176

namespace W113Vega13.C08.N4177
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4177
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4177.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xa69a978,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,0x1a02324,0x1101201010011,[.raw 2 0x177ddf5 12 0x13e013c012d020c08013d02]⟩,⟨2,0x6b6c1da,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013d02]⟩,⟨2,0x25d0f97,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x75c694a,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x5bc0fa7,0x1001100111200,[.raw 2 0x1f5f57f 12 0x13302030401390135012f06]⟩,⟨2,0xd8f0d3,0x102101011001,[.raw 2 0x37ddd7d 8 0x12d020304013b02]⟩,⟨2,0xb65f4fb,0x1001010210001,[.raw 2 0x1f77dfd 18 0x13a01380135013401330a013e0139012f06]⟩,⟨2,0x9f69db,0x20110101100,[.raw 2 0x3fd775f 8 0x13d02012e020c04]⟩,⟨2,0x75072c,0x1010210101100,[.raw 2 0x1df775f 10 0x13102013e013c012d06]⟩,⟨2,0x315e041,0x210010000111,[.raw 2 0x3df7fd5 29 0x135020a3a05380a3705361e2f052e052c0525021d06140811040d3719]⟩,⟨2,0x59bec31,0x210010001111,[.raw 2 0x3df7f55 12 0x135020304013b012f012d06]⟩,⟨2,0x14deca8,0x1201101111000,[.raw 2 0x1f5d57f 29 0xa3a05380a3705361e2f052e052c0525021d06140811040d3719013502]⟩,⟨2,0x211a312,0x1012010101110,[.raw 2 0x1df7757 8 0x13b020304012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4177.length) := [(0x8e141,0,0),(0x11b824,0,1),(0x11ba08,0,2),(0x11bb88,0,3),(0x11b9bd,0,4),(0x11bc66,0,5),(0x11b829,0,6),(0x11be3a,0,7),(0x11bce1,0,8),(0x11b75f,0,9),(0x11b70a,0,10),(0x11ba52,0,11),(0x11b738,0,12),(0x8dfb9,1,1),(0x11bbc6,1,2),(0x11bb26,1,3),(0x11ba89,1,4),(0x11bcf2,1,5),(0x11bde5,1,6),(0x11bc62,1,7),(0x11bcb7,1,8),(0x11bda3,1,9),(0x11bac6,1,10),(0x11b9ce,1,11),(0x11beaa,1,12),(0x643e671d,1,51),(0x8dde8,2,2),(0x11ba36,2,3),(0x11bd4d,2,4),(0x11bab5,2,5),(0x11bc4b,2,6),(0x11b929,2,7),(0x11bb71,2,8),(0x11bd9e,2,9),(0x11bd62,2,10),(0x11bc5e,2,11),(0x11bb11,2,12),(0x8def3,3,3),(0x11b757,3,4),(0x11bcb5,3,5),(0x11c09d,3,6),(0x11be3d,3,7),(0x11b811,3,8),(0x11b9fe,3,9),(0x11ba8a,3,10),(0x11bfae,3,11),(0x11b979,3,12),(0x208f9ad4e,3,36),(0x408503c3,3,56),(0x18c96f743,3,58),(0x8e064,4,4),(0x11b95f,4,5),(0x11ba02,4,6),(0x11b547,4,7),(0x11bb32,4,8),(0x11bf90,4,9),(0x11be99,4,10),(0x11bd3b,4,11),(0x11bb21,4,12),(0x8de83,5,5),(0x11bb85,5,6),(0x11be7e,5,7),(0x11bd69,5,8),(0x11b9de,5,9),(0x11b93c,5,10),(0x11b900,5,11),(0x11bbd0,5,12),(0x8ddf9,6,6),(0x11bee5,6,7),(0x11baba,6,8),(0x11ba52,6,9),(0x11bd95,6,10),(0x11b9c5,6,11),(0x11c245,6,12),(0x8e0a1,7,7),(0x11bb43,7,8),(0x11b7f0,7,9),(0x11b6b6,7,10),(0x11bbba,7,11),(0x11b8f4,7,12),(0x8df29,8,8),(0x11bc44,8,9),(0x11b7d7,8,10),(0x11b991,8,11),(0x11b9c5,8,12),(0x8df8d,9,9),(0x11bf47,9,10),(0x11ba5f,9,11),(0x11bfd2,9,12),(0x8e088,10,10),(0x11c08c,10,11),(0x11bd0e,10,12),(0x8dde3,11,11),(0x11bf0a,11,12),(0x8dcc0,12,12),(0xfd3d379,12,43),(0x52b3e6e5,12,51),(0x1650190e8,12,58),(0x149dc72d1,12,60),(0x67ec8aa2,12,62),(0x35913b1,14,60),(0x3bd89d9,17,58),(0x204edcc,18,47),(0x1b014ea,20,62),(0x96dae0,22,47),(0x2a5cd1f,29,29),(0x579fb5b,29,33),(0xde9cbe,29,46),(0x106a3ec8,29,47),(0x10072fa6,29,51),(0x29bb069a,29,60),(0x647edca,29,62),(0xdf8cc,32,55),(0x9e50424,32,58),(0x207ea763,32,62),(0x70e47f6,33,35),(0xa3910f9,33,47),(0xb9a9994,33,52),(0x23c7394,33,54),(0x4dcd714,33,56),(0x127a21ee,35,55),(0x904c777,36,43),(0x4d96cd00,36,47),(0x9fec72d8,36,54),(0x8d61fd4,36,62),(0x60144,38,62),(0x3de0dd,42,47),(0x10b6044,42,60),(0xdff9e8,43,47),(0x3d4f3bc,43,48),(0x118168f,43,49),(0x2464b93,43,52),(0x1149cf7,43,53),(0x1b76d,43,54),(0xd8e316,43,55),(0x4391e31,43,56),(0x271d7bc,43,58),(0x9be213c,45,60),(0x423280b0,46,55),(0x592d6252,46,58),(0xf03cca7,47,49),(0x210c5baf,47,51),(0x2860d50,47,55),(0x1fcc3842,47,58),(0x13035b2b,47,61),(0x663f8df3,47,62),(0xc71f815,49,62),(0x194ca357,51,51),(0xdea585,51,53),(0x9c368,51,54),(0xc064cec2,51,58),(0x19319903,51,62),(0x4f8b42f8,52,58),(0x62117c9,52,62),(0x12f6ff20,54,55),(0x4afdd134,54,58),(0x1f29cf91,54,60),(0x2746134,58,58),(0x76406734,58,60),(0x2f1ecae9,59,62),(0x5c957a39,60,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2b65eb,![0,1,12,0,4,-7,-32,-6,-16,1,-2,19,40]),(0x18a4aee,![1,0,1,-2,-2,2,1,0,-1,0,-4,2,-1]),(36912,![9,-1,7,-24,-22,22,8,5,-10,-3,-40,23,-6]),(0x7fd29,![1,3,-10,-20,-6,5,33,-13,-8,15,-8,23,-40]),(0x392a7,![33,-4,-13,11,-34,19,-1,37,8,-31,-40,-10,-18]),(45013,![19,-40,-3,31,1,-21,-4,2,-36,-24,29,35,-13]),(0x165db7,![32,-23,3,-30,26,-7,-40,-23,18,-1,-9,-10,-25])]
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
theorem conclusion : AffineWireTree.Solves t4177 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4177

namespace W113Vega13.C08.N4179
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4179.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2545a,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,92752,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x2527b,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x25688,0x1001010110002,[.raw 2 0x1f775ff 20 0x13a01380135013401330a013d013c0139020108]⟩,⟨2,44515,0x1001010210001,[.raw 2 0x1f77dfd 20 0x13a01380135013401330a013c0139012f020108]⟩,⟨2,36265,0x1001101111200,[.raw 2 0x1f5d57f 12 0x1390133012f020308013502]⟩,⟨2,31656,0x110021011001,[.raw 2 0x35fdd7d 16 0x1390134012f02030801380135013306]⟩,⟨2,77582,0x10210101110,[.raw 2 0x3df7757 10 0x12702013d0133013006]⟩,⟨2,12936,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,72919,0x210010001111,[.raw 2 0x3df7f55 12 0x135020304013b012f012d06]⟩,⟨2,52688,0x110010000211,[.raw 2 0x35f7ff5 12 0x1350201390133012f020308]⟩,⟨2,52171,0x1001010210011,[.raw 2 0x1f77df5 26 0x1963b019637062b01290a1a78193c1002c50f013c0139012f06]⟩,⟨2,23543,0x110101001112,[.raw 2 0x35ddf57 20 0x13d013c0139020108013a01380135013401330a]⟩,⟨2,44515,0x1101201010001,[.raw 2 0x177ddfd 10 0x13d0133013006012702]⟩,⟨2,380,0x102101011001,[.raw 2 0x37ddd7d 13 0x13d01390137012c0209013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4179.length) := [(3795,0,0),(7488,0,1),(7703,0,2),(7380,0,3),(6980,0,4),(7062,0,5),(6952,0,6),(7648,0,7),(7293,0,8),(7509,0,9),(7521,0,10),(7011,0,11),(7197,0,12),(3712,1,1),(7401,1,2),(7412,1,3),(7276,1,4),(7226,1,5),(7278,1,6),(7450,1,7),(7273,1,8),(7443,1,9),(7427,1,10),(7235,1,11),(7237,1,12),(0x3561e,1,24),(0x26faa6,1,51),(0x10875c,1,52),(0x695a1,1,54),(0x399b8,1,55),(0x14147c,1,56),(0x25f249,1,59),(0x126eac,1,61),(3660,2,2),(7161,2,3),(7275,2,4),(7202,2,5),(7078,2,6),(7639,2,7),(7203,2,8),(7507,2,9),(7302,2,10),(7094,2,11),(7114,2,12),(3760,3,3),(7460,3,4),(7419,3,5),(7475,3,6),(7282,3,7),(7248,3,8),(7228,3,9),(7361,3,10),(7477,3,11),(7389,3,12),(3600,3,25),(43153,3,53),(0x3f08b,3,59),(0x24d181,3,61),(3741,4,4),(7509,4,5),(7576,4,6),(7101,4,7),(7578,4,8),(7217,4,9),(7362,4,10),(7552,4,11),(7446,4,12),(3822,5,5),(7597,5,6),(7149,5,7),(7409,5,8),(7091,5,9),(7225,5,10),(7691,5,11),(7654,5,12),(3854,6,6),(7071,6,7),(7519,6,8),(7277,6,9),(7275,6,10),(7623,6,11),(7402,6,12),(0x1c79ec,6,56),(0xb155b,6,58),(0x18b9af,6,60),(3795,7,7),(7195,7,8),(7501,7,9),(7405,7,10),(7099,7,11),(7341,7,12),(3697,8,8),(7355,8,9),(7275,8,10),(7419,8,11),(7350,8,12),(3887,9,9),(7439,9,10),(7053,9,11),(7038,9,12),(3681,10,10),(7256,10,11),(7234,10,12),(3835,11,11),(7598,11,12),(3712,12,12),(70908,12,43),(0x45d46,12,47),(33200,12,51),(0xc03db,12,58),(0x9da1e,13,58),(0x1eaa7,24,25),(0x608d8,24,36),(734,24,56),(0xc4f4f,24,58),(0xff708,24,60),(26589,25,43),(19242,25,51),(86487,25,54),(15148,25,56),(99407,25,58),(30701,29,32),(26992,29,43),(0x1e9a3,29,47),(0x30074,29,54),(88246,32,60),(0x26126,32,61),(0x27c81,33,61),(0x50b22,35,51),(0x1ef19,35,59),(0x69df3,36,52),(0x18902,36,59),(0x84c87,39,56),(33951,43,48),(15561,43,53),(647,43,54),(19732,43,55),(42815,43,56),(27662,43,58),(92268,43,60),(24488,43,61),(0xcbbe3,46,46),(0x78695,46,61),(0xf54e7,47,58),(91630,47,59),(0x1636d9,47,60),(0xbc8aa,49,53),(0x54a72,51,51),(51881,51,53),(0x107429,51,58),(0xa6576,51,61),(0x203fc,52,57),(0x66c55,52,58),(70883,54,56),(55996,54,57),(0x37077,54,58),(0x4c16d,55,57),(0x3df1a,56,57),(66707,58,58),(0x95590,58,59),(0xa6177,59,60),(96686,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1854,![16,-6,6,2,-12,19,-30,20,-24,-40,-11,5,33]),(788,![1,0,40,4,-1,-18,14,-23,-2,5,10,-1,36]),(19734,![0,4,-1,-1,2,-1,-3,-2,-1,3,-3,3,2]),(699,![7,20,-9,40,-4,-8,5,1,-14,-4,16,8,-4]),(367,![40,14,28,-14,-27,-35,-35,32,-15,32,10,-40,-23])]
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
theorem conclusion : AffineWireTree.Solves t4179 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4179

namespace W113Vega13.C08.N4181
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4181
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4181.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x82bc5d9fdccfaafbbdc,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,0xb83b636bdd6b8448c94,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x4cd0ba815e3a4e6068,0x1200100110100,[.raw 2 0x1fdf5df 12 0x1350133012f060130020304]⟩,⟨2,0xa155075c1c0a19bb8b0,0x110010000211,[.raw 2 0x35f7ff5 12 0x1350201390133012f020308]⟩,⟨2,0x4cb43ce4e12fb05d68,0x110101011102,[.raw 2 0x35ddd5f 25 0x193c193a1931192d022b02261e210a1f0a0e6413013e020104]⟩,⟨2,0xa556a4675cc78838d00,0x1001010210001,[.raw 2 0x1f77dfd 46 0xac63e06d23b02de364b3403a92f4b2c522b0e291c28018c1a01aa1902d41801aa0d19fd1b013c0139012f020108]⟩,⟨2,0x166a1610ca1cb6e4740,0x1001010210011,[.raw 2 0x1f77df5 26 0x1963b019637062b01290a1a78193c1002c50f013c0139012f06]⟩,⟨2,0x54807a0adf9246cb64,0x110020000111,[.raw 2 0x35fffd5 11 0x135021938012b01261907]⟩,⟨2,0x33bec837dabde57280,0x110020001111,[.raw 2 0x35fff55 16 0x1350203040139013801340133012f0a]⟩,⟨2,0x4b94fb4c1ee4f159bc,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013c02]⟩,⟨2,0x37c337b81a261a2a34,0x210010000111,[.raw 2 0x3df7fd5 31 0x135027d3e7d387d3703db2f01fa2e642c042801265a1401b411280d079d17]⟩,⟨2,0x78529e8eea4fd5398dc,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x1f818f123f58a368614,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x1b532b486ea5104e7e8,0x110021001111,[.raw 2 0x35fdf55 16 0x1390135012f02030801380134013306]⟩,⟨2,0x9a0b8294139d73ad730,0x110101010012,[.raw 2 0x35dddf7 12 0x12e022404013e0203020206]⟩,⟨2,0x1b5791e85769006e014,0x1001010100102,[.raw 2 0x1f777df 12 0x13e020204012e0224020306]⟩,⟨2,0xdd15cdcae3f3d60210,0x1001010101102,[.raw 2 0x1f7775f 12 0x13e0203020206012e022404]⟩,⟨2,0x6341245b0095bc9cf94,0x1001010200001,[.raw 2 0x1f77ffd 23 0x13e02053d052e052c0821062006190214021106101913]⟩,⟨2,0x2f3f409eff69446104,0x11010200011,[.raw 2 0x3d77ff5 12 0x13e012e012706012f020204]⟩,⟨2,0x10cdc564e5ae8f92ca0,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4181.length) := [(0xa9526171a8bb7fdd88,1,14),(0x10523f1823a1b6f8ea78,1,17),(0x188fbaa75050cc76a0,3,41),(0x264025d3f04713680d4,3,43),(0x602cf1f31476f89f088,12,14),(0x18b1f5fb5bd31d892850,12,26),(0x335bb590f1194f1070f0,12,35),(0x486d38d8bf4f2485558,12,43),(0x42875e78513020c2ece0,12,53),(0x217467a0c726cca9b3a4,12,54),(0x231213530ac8823fd068,13,58),(0x18ed1529cd10de297ec,17,47),(0xfdf60629639e830e430,17,51),(0x107a4aea710ddf144c6,18,47),(0x375fd17b48007184f24,19,47),(0x886112801cbaf8ca804,20,54),(0x1a1f2375a94501d2edca,22,47),(0x3bc15d9214f370225c8,24,33),(0x184fd4fad6a3de2278c0,24,36),(0x1ccec5907d95b28c6c0,24,51),(0x189e2e301a3a836ce138,24,56),(0x272bce7495cc22021cb8,24,58),(0x1d933b1047bff5a09bd4,24,60),(0x157ec6272ddd7a44607c,25,62),(0x6424aeef14cd2c28c0,26,58),(0x4fd4b00b3a3f87d3ec0,29,29),(0xa0972a200a406e626c0,29,46),(0x1becb8f0c4a72cadb8e0,29,52),(0x1e4ce4bb9b2f6238592c,29,56),(0x389e79f63b6cd30eebc,29,57),(0x6bcd3c1ea5b29bce054,31,52),(0x4c4f456cc63b3c420,31,61),(0x31c0bad7588439927fa,32,47),(0x2536c118629222fed5c,32,51),(0x2937743d4090cb3a2d8,32,56),(0x3c5bcad544e93b38670,33,47),(0x712c5d742473cdef2ac,33,51),(0x9915e7dd6041452ed0,36,43),(0x6600e83391a534e2a00c,36,49),(0x3ba08b73666545474be0,36,52),(0xd561e6a4314172400e,38,58),(0xa160ff4d71a0c39a7e,43,45),(0x2f2e31f1ee13676eb6,43,52),(0x392ed4c0bd475289e44,43,55),(0xfb988ebfc01a37d29c,43,56),(0x16a3078a4654a29fbc,43,57),(0x56e1ac28bd214e74f74,43,62),(0x23a48cb8deb79e75bca4,45,52),(0x943485b59b34e0f8dc2,46,55),(0x3f5598642c87fc5dd0ee,47,47),(0x95fb77b8e0685715637,47,58),(0x156811fef8979de2a84f,47,60),(0xde584001a7f03cb675e,49,49),(0x5d561ab0bfb01fd71a0,49,60),(0x1d1413332f161b59e3e,49,62),(0x232e608475b0ced73734,50,50),(0xa80e051bffc78d1b9b4,50,53),(0x381386c38f27fc02594c,50,58),(0x234fd52e28ae0191e328,50,59),(0x3888f686f46d62243f58,50,62),(0x81fb55599b319180216,51,51),(0x1267edf44af502e75cb8,52,57),(0x1529de5a4a05bfb08ba6,52,62),(0x36ea1f0c4d98031f2ae,55,61),(0x7e96c00c10536a39a6c,56,56),(0x1e6e1ecc7125f22f6c36,56,57),(0x9e32a73255694dc4584,56,61),(0x23d9c5dd0035ff0ad6bc,57,62),(0xcc8615ebdfa65fa5ca,58,58),(0x1b01bdd2c3309331fffe,58,59),(0x180de5f017e82973729a,59,60),(0x2e05b0160c6702feb41e,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4181 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4181

namespace W113Vega13.C08.N4182
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4182
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4182.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2e81f,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,33432,0x1001121111000,[.raw 2 0x1f5d57f 11 0x1938012b01261907013502]⟩,⟨2,6051,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,86657,0x1001100111200,[.raw 2 0x1f5f57f 12 0x13302030401390135012f06]⟩,⟨2,0x2e497,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,90376,0x110101021110,[.raw 2 0x35ddf57 14 0x13e02013a01380135013401330a]⟩,⟨2,35511,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,33126,0x210010001111,[.raw 2 0x3df7f55 12 0x135020304013b012f012d06]⟩,⟨2,0x19d5d,0x110010000211,[.raw 2 0x35f7ff5 12 0x1350201390133012f020308]⟩,⟨2,5714,0x110010001112,[.raw 2 0x35f7f57 14 0x135020304013b013a012d022408]⟩,⟨2,0x269aa,0x1001010120001,[.raw 2 0x1f777fd 14 0x13a01380135013401330a013e02]⟩,⟨2,34968,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,30136,0x1001010210011,[.raw 2 0x1f77df5 26 0x1963b019637062b01290a1a78193c1002c50f013c0139012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4182.length) := [(8000,0,0),(15318,0,1),(14539,0,2),(14418,0,3),(15311,0,4),(14396,0,5),(14467,0,6),(14374,0,7),(14444,0,8),(14572,0,9),(14479,0,10),(14452,0,11),(14530,0,12),(7514,1,1),(15639,1,2),(14694,1,3),(15503,1,4),(14900,1,5),(14147,1,6),(14138,1,7),(14308,1,8),(14358,1,9),(14191,1,10),(14890,1,11),(0x361bbc,1,12),(54251,1,51),(0x2ee8b,1,60),(0x2b2fb,1,62),(8182,2,2),(14932,2,3),(14778,2,4),(15131,2,5),(14270,2,6),(13977,2,7),(14281,2,8),(14587,2,9),(14242,2,10),(15353,2,11),(16269,2,12),(7332,3,3),(14723,3,4),(15046,3,5),(14693,3,6),(14816,3,7),(14903,3,8),(14952,3,9),(14690,3,10),(14901,3,11),(0x78b67c,3,12),(0x7eceb,3,25),(0x126128,3,47),(0x28d300,3,53),(0x344f0b,3,60),(7247,4,4),(14659,4,5),(14704,4,6),(14633,4,7),(14603,4,8),(14593,4,9),(14758,4,10),(14655,4,11),(14797,4,12),(7433,5,5),(14941,5,6),(14724,5,7),(14794,5,8),(14940,5,9),(14849,5,10),(15052,5,11),(15106,5,12),(7463,6,6),(15289,6,7),(15179,6,8),(14993,6,9),(14978,6,10),(14637,6,11),(14331,6,12),(7688,7,7),(15284,7,8),(15218,7,9),(15227,7,10),(14708,7,11),(14032,7,12),(7552,8,8),(15002,8,9),(15159,8,10),(14756,8,11),(14302,8,12),(7352,9,9),(15041,9,10),(14690,9,11),(14626,9,12),(7500,10,10),(14661,10,11),(14287,10,12),(7494,11,11),(15318,11,12),(8107,12,12),(0x1e728,12,43),(0xfe39e,12,47),(0x19bd86,12,58),(64673,20,54),(0x1cc02,24,56),(58128,24,58),(0x1fd3e,24,60),(0x3a64f,25,58),(22815,29,43),(0x2d292,29,45),(0x2fc7e,29,54),(61638,29,57),(0xd8db2,29,62),(0x4adf5,32,56),(0x20a47c,36,36),(0x484ec,36,39),(0x1d5d01,36,53),(0x8c782,36,54),(0x11bb7f,36,60),(0x79f3e,36,61),(1257,38,43),(74691,39,60),(7122,43,45),(24893,43,47),(58009,43,52),(18940,43,54),(74556,43,55),(92808,43,56),(16548,43,58),(6576,43,60),(37837,45,52),(0xb1913,45,56),(0x87de3,47,47),(0x39776,47,49),(0x32428,47,50),(0x1769d0,47,51),(0x805df,47,52),(0x44f22,47,54),(0x56d57,47,59),(0xa651f,47,60),(0x4d4e3,47,62),(22066,51,51),(0x149cb3,51,58),(0x424d9,51,60),(0xb9583,51,61),(19654,52,53),(0x2d9f3,52,54),(0x49d33,52,55),(0xb9310,52,56),(0x16209e,52,58),(0x350a6,54,55),(0x2e0c5,54,56),(46526,54,60),(0x6056a,55,56),(0x8af7f,55,57),(0x9034b,55,58),(0x2dc5c,55,61),(0x14b163,56,56),(0x13e1bb,56,58),(0x44b86,56,61),(0xa14c0,56,62),(0x1eec5d,58,62),(0x12945f,60,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(899,![1,26,40,3,2,6,-16,-24,-16,-9,-16,12,37]),(0x2476b,![1,-1,1,1,-2,1,0,2,0,-4,1,-1,1]),(680,![11,-11,6,10,-15,14,-2,17,-2,-40,7,-12,6]),(270,![4,18,5,40,-9,-24,37,-3,-10,0,24,14,-2]),(14104,![4,-3,0,1,1,-3,-2,0,-2,1,0,0,1]),(26445,![1,4,3,-4,-3,-3,-3,3,-1,0,3,0,-4])]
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
theorem conclusion : AffineWireTree.Solves t4182 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4182

namespace W113Vega13.C08.N4185
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4185
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4185.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x272d6,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,0x2c291,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,36997,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x187d6,0x110101010102,[.raw 2 0x35ddddf 32 0x733b193a323919372d335a31092b012a12216420121d221b360e02d41b013c02]⟩,⟨2,4449,0x110101210100,[.raw 2 0x35ddddf 31 0x193b01fa3a193401fa33192e082b122a03e02064190a15500d07cf17013c02]⟩,⟨2,14397,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04012c02]⟩,⟨2,76111,0x1101201010001,[.raw 2 0x177ddfd 8 0x13b020904012702]⟩,⟨2,0x24305,0x110010000211,[.raw 2 0x35f7ff5 10 0x1350201330206020306]⟩,⟨2,0x194fd,0x1001010201011,[.raw 2 0x1f77f75 31 0x13c02193b01fa3a193401fa33192e082b122a03e02064190a15500d07cf17]⟩,⟨2,0x1c672,0x1001010101012,[.raw 2 0x1f77777 32 0x13c02733b193a323919372d335a31092b012a12216420121d221b360e02d41b]⟩,⟨2,46864,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,11276,0x1010210101100,[.raw 2 0x1df775f 8 0x13102012d020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4185.length) := [(1474,0,0),(2913,0,1),(3347,0,2),(3055,0,3),(2904,0,4),(2903,0,5),(3561,0,6),(3192,0,7),(3560,0,8),(3012,0,9),(3252,0,10),(3157,0,11),(2639,0,12),(1471,1,1),(3224,1,2),(3160,1,3),(3015,1,4),(3172,1,5),(3678,1,6),(3185,1,7),(3175,1,8),(3411,1,9),(3105,1,10),(2992,1,11),(0x250d2,1,12),(0x20668,1,20),(0x208d92,1,48),(0x11cdbd,1,51),(0x3420e,1,55),(1117,2,2),(3268,2,3),(3681,2,4),(3297,2,5),(2744,2,6),(3335,2,7),(2852,2,8),(3317,2,9),(2803,2,10),(3012,2,11),(2814,2,12),(1439,3,3),(2851,3,4),(3015,3,5),(3254,3,6),(3211,3,7),(3300,3,8),(3263,3,9),(3083,3,10),(3122,3,11),(3052,3,12),(0x4726e,3,29),(0x2ac512,3,35),(0xcf0f1,3,46),(0x54858,3,59),(76253,3,60),(1589,4,4),(3008,4,5),(3069,4,6),(2728,4,7),(3275,4,8),(3122,4,9),(3288,4,10),(3187,4,11),(3133,4,12),(1459,5,5),(2922,5,6),(3020,5,7),(3639,5,8),(2948,5,9),(3295,5,10),(3328,5,11),(2697,5,12),(1573,6,6),(3229,6,7),(2573,6,8),(3367,6,9),(3073,6,10),(3130,6,11),(3512,6,12),(1619,7,7),(3183,7,8),(2850,7,9),(3280,7,10),(3205,7,11),(3301,7,12),(1079,8,8),(2941,8,9),(2844,8,10),(2961,8,11),(4182,8,12),(1697,9,9),(3410,9,10),(3239,9,11),(3419,9,12),(1407,10,10),(2919,10,11),(3225,10,12),(1478,11,11),(3252,11,12),(796,12,12),(0x5de67,12,56),(0x1b6458,12,57),(0xc5a84,12,60),(93741,17,59),(13317,20,43),(11535,20,57),(0x75e3d,24,35),(0x7190d,24,59),(17884,25,29),(0x52f54,25,55),(0x3c83c,25,56),(0x1d584,29,54),(25099,29,57),(0x1c8f8,32,51),(0x67ce6,32,52),(66906,32,54),(0x35e47,32,56),(0x30e78,32,58),(0x2a769,32,59),(67718,33,54),(2463,35,38),(0x8ade1,35,51),(0x196b2,36,51),(0x6fb61,36,54),(85650,36,58),(2285,38,59),(81035,43,48),(8310,43,49),(260,43,51),(26750,43,52),(18066,43,55),(37177,43,56),(77286,43,59),(559,43,60),(0x59fb7,46,46),(0xa7038,46,54),(97299,46,56),(0x77996,46,57),(0x2d1d84,46,59),(0xb60da,47,47),(0x102c5e,47,49),(0x11485e,47,56),(0xc44ee,48,57),(0x2f5cd,49,54),(61477,49,56),(97637,49,58),(0xc40d2,50,59),(0x19ba5,51,51),(31385,51,54),(28940,51,56),(0xa2337,51,57),(0xbad0f,51,59),(0x64648,52,56),(0x117125,52,57),(30469,54,58),(61619,54,59),(55065,55,59),(0x17da57,56,57),(0x21280,56,58),(9184,57,57),(0x50bbe,57,58),(0xdf6d6,58,59),(0xd9272,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1075,![14,7,17,8,-15,1,-8,-4,-20,-23,10,5,40]),(1898,![18,17,-40,24,18,-3,-7,9,-21,-2,1,3,-4]),(3567,![14,-4,7,8,-27,4,-10,16,0,-40,3,4,14]),(3564,![15,-6,-17,-3,14,27,-14,7,-40,11,-25,-16,36]),(408,![17,37,-13,-21,-4,-20,-40,-2,2,5,-6,12,-6]),(279,![22,25,-18,18,-13,-24,40,15,-20,12,10,2,7])]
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
theorem conclusion : AffineWireTree.Solves t4185 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4185

namespace W113Vega13.C08.N4186
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4186
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4186.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1e09e,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x23f13,0x1101201010001,[.raw 2 0x177ddfd 8 0x13b020904012702]⟩,⟨2,96601,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,0x34eea,0x110101021100,[.raw 2 0x35ddf5f 21 0x13c0203040537053405330619021602100a010f0f]⟩,⟨2,24323,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,41410,0x1001101111200,[.raw 2 0x1f5d57f 10 0x1330206020306013502]⟩,⟨2,20196,0x110010000211,[.raw 2 0x35f7ff5 10 0x1350201330206020306]⟩,⟨2,6432,0x210010001111,[.raw 2 0x3df7f55 21 0x135020304013b013801360233022f022e0125040f]⟩,⟨2,42383,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,85047,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04012c02]⟩,⟨2,27077,0x1010210101100,[.raw 2 0x1df775f 8 0x13102012d020104]⟩,⟨2,86897,0x1001010120011,[.raw 2 0x1f777f5 21 0x537053405330619021602100a010f0f013c020304]⟩,⟨2,78409,0x1001010121011,[.raw 2 0x1f77775 23 0x5370534052f021a0419021602140a030a010f13013c02]⟩,⟨2,4156,0x1001021111001,[.raw 2 0x1f7d57d 18 0x13b0139013801340133022304030e013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4186.length) := [(2490,0,0),(5626,0,1),(4814,0,2),(4814,0,3),(3889,0,4),(3946,0,5),(4763,0,6),(5489,0,7),(4995,0,8),(4068,0,9),(5169,0,10),(5047,0,11),(4820,0,12),(3075,1,1),(4238,1,2),(4842,1,3),(4185,1,4),(3934,1,5),(4307,1,6),(5503,1,7),(4357,1,8),(3862,1,9),(4983,1,10),(5261,1,11),(4992,1,12),(0x9c47b,1,48),(0x355e8,1,52),(0x11d876,1,55),(0xbf9a8,1,56),(2775,2,2),(4636,2,3),(4721,2,4),(4676,2,5),(5203,2,6),(4509,2,7),(4361,2,8),(4952,2,9),(4689,2,10),(4275,2,11),(5432,2,12),(2273,3,3),(4731,3,4),(4664,3,5),(4819,3,6),(4747,3,7),(4745,3,8),(4778,3,9),(4723,3,10),(4673,3,11),(4706,3,12),(0x630b0,3,16),(0x3ef29c,3,20),(0x93f06,3,29),(0xcbe192,3,35),(0x5b8df,3,47),(0x249540,3,48),(0x1c8849,3,49),(0x11b9d5,3,52),(0x5f4a89,3,55),(0xb26a8,3,58),(0x2409f2,3,59),(2449,4,4),(4903,4,5),(5200,4,6),(4354,4,7),(5694,4,8),(5207,4,9),(5108,4,10),(4610,4,11),(3721,4,12),(2706,5,5),(4261,5,6),(4529,5,7),(5423,5,8),(4510,5,9),(4325,5,10),(5111,5,11),(3984,5,12),(3067,6,6),(3974,6,7),(4638,6,8),(5855,6,9),(5522,6,10),(3886,6,11),(4627,6,12),(2724,7,7),(4078,7,8),(3811,7,9),(4342,7,10),(5146,7,11),(5543,7,12),(1940,8,8),(5667,8,9),(4330,8,10),(4228,8,11),(5109,8,12),(2903,9,9),(5389,9,10),(4389,9,11),(3362,9,12),(2625,10,10),(4122,10,11),(4927,10,12),(2561,11,11),(5291,11,12),(2542,12,12),(16603,12,43),(0x91769,12,56),(0x26db69,12,57),(0x24a909,12,59),(0x31aec,15,59),(688,20,43),(0x8bd75,22,54),(0x535bb,22,59),(0x3b320,24,59),(0xcc0b8,25,55),(0xc2e84,25,56),(1038,26,59),(0x50fba,29,54),(0x1bdb0,29,60),(81434,32,47),(0x1c252,32,59),(0x508e1,35,47),(0x292e0e,35,52),(0x3cd5c2,35,56),(0x9f76b,35,59),(0x7b4b4b,35,60),(0x130a14,36,47),(31012,38,59),(0x26130,39,54),(11240,43,47),(88736,43,48),(5959,43,49),(21197,43,55),(33222,43,56),(0x7800f,46,56),(0xedb83,46,57),(0x1a3519,46,59),(0xc10d2,47,57),(0x6827b,48,54),(0x1fa7b,48,58),(0xe0e4d,49,60),(3755,50,59),(0x66e3a,52,56),(0xef3c2,52,57),(67910,52,59),(86968,53,54),(0x20a12,53,56),(49872,54,55),(0xc12e6,54,56),(0x29a2a,54,57),(0x56d1e,55,57),(99200,55,58),(0x1a5e2a,55,59),(0x23e3ed,55,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2811,![1,3,-2,0,-1,-2,1,-1,0,4,-1,4,-4]),(17777,![1,0,1,0,2,0,0,-1,-4,3,-1,-2,4]),(25145,![3,1,-3,0,0,0,-3,4,0,-3,-1,-2,1]),(711,![16,15,-40,0,15,-3,-4,-7,-1,35,-6,5,-37]),(75768,![2,3,0,0,-1,-4,3,1,0,0,3,-1,0]),(1722,![18,27,4,0,-12,-40,31,8,1,-2,33,-9,1]),(10061,![3,3,0,0,-3,-1,-3,3,-3,-3,-2,2,4]),(550,![27,29,3,0,-26,-7,-32,31,-26,-34,-21,19,40]),(2061,![17,6,-23,0,27,1,0,-11,-31,40,-6,-11,5]),(1483,![16,-1,-12,-5,-2,18,-30,40,-29,-35,-22,-11,39]),(1719,![7,-27,11,40,20,2,-26,-19,-17,-15,0,24,-16]),(621,![7,36,-40,1,-1,4,-32,16,3,-26,-2,24,-13]),(4030,![19,1,-10,0,17,23,-19,-4,-40,14,-25,-11,34])]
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
theorem conclusion : AffineWireTree.Solves t4186 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4186

namespace W113Vega13.C08.N4188
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4188
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4188.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 33 → CachedRows.Data := ![⟨2,0x809674566c1a2c0719d8b6c,0x1001020100110,[.raw 2 0x1f7f7d7 32 0x13c0201af3801c8341931192f092b0628082632215a1f141d32066403039019]⟩,⟨2,0x6ef7caa961ee4c40fb03ecc,0x1001010200110,[.raw 2 0x1f77fd7 31 0x13c020a340a31282f012b052714241e2304200a1f081d101c06160415461b]⟩,⟨2,0x9954a4d7ff6c98ba68eb4dc,0x1001010100210,[.raw 2 0x1f777f7 32 0x13c02193901fa370293310c2b02280182216e200a1f14116e0e03c20604d817]⟩,⟨2,0x487aede35ab02b768a63e5e,0x1001010101120,[.raw 2 0x1f7775f 10 0x13c020304012e022404]⟩,⟨2,0xdd4480e5a874dde2f086b8,0x110101011201,[.raw 2 0x35ddd7d 32 0x193901fa370293310c2b02280182216e200a1f14116e0e03c20604d817013c02]⟩,⟨2,0xe1901488ce6477d6206896,0x1011010200110,[.raw 2 0x1d77fd7 16 0x13c0131012e06013702240223020608]⟩,⟨2,0x2666561f82698a586a04610,0x1200100111100,[.raw 2 0x1fdf55f 29 0x3c3c283705362d333c320531462f012b1e240421162002106e19013002]⟩,⟨2,0xd52e91cd2902404a7b91098,0x200100111100,[.raw 2 0x3fdf55f 29 0x413c2d370f350532192f012b05271e241a20021f140341170130020c04]⟩,⟨2,0x853946fc2995278e7a32834,0x110101011021,[.raw 2 0x35ddd7d 10 0x12e0224020306013c02]⟩,⟨2,0x2d43054d0818e9d104bc280,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x763e8cee8f20252bb13381a,0x1010210101100,[.raw 2 0x1df775f 21 0x131020a3c0537052f052d0221021f041d02190f11]⟩,⟨2,0x4a811b98400e3f233a9e9e8,0x110101010021,[.raw 2 0x35dddfd 10 0x12e022404013c020304]⟩,⟨2,0x63936617fb5ddb4433499fa,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x5a0ddf0326d7ba6f94d36ec,0x1001210100100,[.raw 2 0x1f777df 14 0x13c0131012d06012e0224020306]⟩,⟨2,0x13547ac9ff9ffacaddf3d7e,0x101001210011,[.raw 2 0x377ddf5 23 0xa3c0537052f052d1e230221021f041d02190f13013102]⟩,⟨2,0x20418b8788fdeaa2c5795ec,0x102101010001,[.raw 2 0x37dddfd 8 0x12d02013b020c04]⟩,⟨2,0x5baed4a1f8ebdd61afb8516,0x102101011001,[.raw 2 0x37ddd7d 12 0x137020604013c0131012e06]⟩,⟨2,0x2c8ec71e8c3b571a7056eec,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩,⟨2,0x33e5cac8d259474a72a7ea4,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x7f54b7892d9e9c4f13bb00,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x4018e2bdd1e24f8f3b313fe,0x1001010121100,[.raw 2 0x1f7775f 15 0x193c012b012632031909012e022404]⟩,⟨2,0xeaae684c7fd8df0ed436d9e,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,0x7602eabb32a2d24e2b39f4a,0x110020000111,[.raw 2 0x35fffd5 11 0x135021938012b01261907]⟩,⟨2,0x2837519b5125134e6a20fb0,0x100101211001,[.raw 2 0x37ddd7d 16 0x13702240223020608013c0131012e06]⟩,⟨2,0x715ea0bf8d1184c29e0866,0x110021000111,[.raw 2 0x35fdfd5 14 0x135020604013801340133020308]⟩,⟨2,0x370adb3224a1588e430ebc,0x1011011000211,[.raw 2 0x1d75ff5 29 0x139020c04413c2d370f350532192f012b05271e241a20021f14034117]⟩,⟨2,0x8d983aba54346c67fd5968,0x101021010011,[.raw 2 0x377ddf5 25 0x233c0a3814371934052f0a2e0621021f02193c061915013102]⟩,⟨2,0x8a8daba6c28008a1615c9f0,0x100100111200,[.raw 2 0x37df57f 29 0x413c2d370f350532192f012b05271e241a20021f140341170139020c04]⟩,⟨2,0x3b5a508fd1d9ec9ea6933c,0x110010000211,[.raw 2 0x35f7ff5 10 0x1350201330206020306]⟩,⟨2,0x77b034317fd2dab3fc1a8fe,0x110010001211,[.raw 2 0x35f7f75 10 0x1350203040133020604]⟩,⟨2,0x7a170f4968978c2dc70209c,0x111001020011,[.raw 2 0x357dff5 29 0x12e02193c053a05380a341431142f012b0621021f0a1814060a032819]⟩,⟨2,0xaee6e11ed7b2a2a737005e,0x1001020110001,[.raw 2 0x1f7f5fd 15 0x193c012b01281907013a0206020306]⟩,⟨2,0x8055563cd8c3de9aceaeae0,0x1001021110001,[.raw 2 0x1f7d5fd 15 0x193c012b012832061909013a020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4188.length) := [(0x9572b1011addd5d09df4c30,3,40),(0x82b30bc5ad4d633a192af72,3,41),(0xae23b1a930f31e2f714546a,6,42),(0x574d8e7d7a061155eb329f0,13,14),(0x6928dc021fac906ddb28260,14,14),(0x31a8df1966eb0268f3da4d4,14,52),(0x2766725e1d1af64a5597032,15,43),(0x40d0eca7cd0dfe586190b8,17,43),(0x4f1c943b2756f938b2615f42,17,47),(0xa6bd5d75c320f69850793b0,18,52),(0xc1d552c87ef40cca543e55c,20,47),(0xd56e23c54f917d4f8bba12e,20,56),(0x2d189d4a4a625f0f308f764,24,25),(0x8be379de44d2642ced2398,24,32),(0x1d2fbda1f41238bb37ad58f8,24,35),(0x15f5daefe1f6af20fb132e4e,24,39),(0x1ef81bdf1deb1ce7188c960,25,43),(0x81504ebe02ce44011411130,25,55),(0x3d018a87a224d3f62ceec97a,25,57),(0x3d22cca1cd6df957c39600,26,43),(0x2281af893569213df362f34a,26,47),(0x37c2227adeb4cf44283cb5c,28,47),(0x198415126c3347fc5656d070,29,29),(0xaa5cd6f4fe9f5366ca22f6,29,40),(0x7eeb896f6838760c190d6e8,29,45),(0x1059f9410f92618df388eaea,29,47),(0x1be5db4a15387bee03f92cc,30,43),(0x15219156a5cf8b2de8971fdc,30,49),(0xb94983bef04ffd74edba938,31,32),(0x12762f7cb6b7dea452ec49d8,31,33),(0x105d245b3efb14ecb9049e08,31,52),(0x108068217850a87ba0e89200,31,58),(0x8e5b73716d645c6b9f5c4d8,32,32),(0x788df814a8b2e629a38ecc,32,42),(0x1e25fc0b3b8ad558b837ee,32,43),(0x4d63205f3fd6c106ee44492,32,45),(0x5634d477921b459a8d2ed14,32,54),(0x4af84f9792395b56b724e78,32,58),(0x33300fb3ca12d9aba8af07e0,33,47),(0x4ae4c37e9818bb3b0614b08,35,38),(0x102f934072c997d6602009e,36,38),(0x1d33242b4cfe44fca35064,38,43),(0x18186dad42cb0645e427298,38,47),(0x7543c37e6caec9a11783813,38,49),(0x65e753d0b99693bd44ac6eb,38,56),(0x5853bd4d695597040a605b,40,43),(0xe32d62fa255d68731cdbc7,40,52),(0x1401662d9ccb4627b7c3d67,40,57),(0x3320242c561da3e1a5d6064,41,47),(0x64b66f5ece18695d7e0c84,41,55),(0x17f06e313fd5ec92bc9b7aa,41,57),(0x39195b95e4128b2236d6a4c,42,47),(0x29f7bd7d78ebeab23536b12,42,49),(0x3dcb74b556a0cb82bdb0c1c,42,52),(0x52f7d638667efcd10692352,42,60),(0xd9e8e17dc9016742f8f4e,43,43),(0x7018ce1bea12a0f943e5577,43,47),(0xa82c300692317eb2fd8edc,43,54),(0x3ed5ac7056c643c1b051aa82,50,50)]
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
theorem conclusion : AffineWireTree.Solves t4188 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4188

namespace W113Vega13.C08.N4190
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4190
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4190.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x5894fe0731ff99b2aa0,0x200100111100,[.raw 2 0x3fdf55f 14 0x13d013501330203080130020c04]⟩,⟨2,0x7f6a81550331bdb7d7c,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13d0133013206013002]⟩,⟨2,0x206dba7996e3acc91ba,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x205f806febb43acfae0,0x1101111200,[.raw 2 0x3f5d57f 14 0x13d013901330203080135020c04]⟩,⟨2,0xf991e99059dbe2a6c4,0x1001101111200,[.raw 2 0x1f5d57f 12 0x1390133012f020308013502]⟩,⟨2,0x1e990cd6b5da088c6b8,0x11010200111,[.raw 2 0x3d77fd5 11 0x193b012b012a1907012f02]⟩,⟨2,0x7549d53e4fe64cd776,0x1001210100110,[.raw 2 0x1f777d7 10 0x1380135013306013c02]⟩,⟨2,0x438debbd73d27712ade,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,0xefa61131e5bd639390,0x1001121111000,[.raw 2 0x1f5d57f 11 0x1938012b01261907013502]⟩,⟨2,0x23d9abb6bd3173a9c5e,0x102101010001,[.raw 2 0x37dddfd 8 0x12d02013b020c04]⟩,⟨2,0x64e5e22f8ed6b9b014,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩,⟨2,0x2a8289cfa949bea8598,0x101201010011,[.raw 2 0x377ddf5 8 0x12d020104013102]⟩,⟨2,0xf60c990ded9059e16,0x100100111200,[.raw 2 0x37df57f 14 0x13d013501330203080139020c04]⟩,⟨2,0xb043528ffc975793922,0x110201011001,[.raw 2 0x35fdd7d 10 0x13c0201380135013306]⟩,⟨2,0x4a962f030374f1d73e,0x12010101110,[.raw 2 0x3df7757 8 0x13b02012d020c04]⟩,⟨2,0x15ce3175e390f14b956,0x1012010101110,[.raw 2 0x1df7757 8 0x13b020c04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4190.length) := [(0x252d0b419d8950b62ec8,1,1),(0xc99346f71dc3263db74,1,25),(0x218e8fe9af9913917a78,1,51),(0x6765e54d9cea30e2fd8,3,16),(0x30c9d819c27287188a3c,3,20),(0x17af8f878f3cb0ea5bf0,3,22),(0x489864f5e517c55ae94,3,25),(0x7846395f1766366f238,3,52),(0x5018c4fc075918d88b8,6,25),(0x74c2e1dee763cd98fec,12,14),(0x213cd9477a937788b68,13,56),(0x12ced2481f3f4b6dc2c,14,58),(0x12a6bee61b4436f35f4,18,47),(0x8ff5731ad20f35ce1f6,18,61),(0x5f24dc066725878ddc,19,43),(0xf4bdd0b7a8343524610,19,47),(0x1bdb39270ce23a26f4a,19,61),(0x1f7f9df932153e0d56e,20,61),(0x56055493b47efb21534,22,32),(0x11022874ee42c2cf892,22,43),(0x28b41cd2bfd5d1f6238,22,51),(0xcfdc79356f650fe95b8,22,59),(0x7dff733a615de1e9cb6,23,61),(0x24e28b6b4575758a2f0,24,25),(0x160b03c93655f17bd1c4,24,56),(0x14e17394d28338754450,24,61),(0x10a7b9708791d75100,25,25),(0x4c02dcc4849a933a0be,25,56),(0xf3ec0acc617f8bae096,25,57),(0x1643c7e662742d16f0e2,26,47),(0x2717f33ebdfb17eb7bc,28,61),(0x28823d94f3295c083bc,29,33),(0x1c8e84e50366c8a624,29,43),(0x1a8f43f49551c2a167e8,29,57),(0x18d0723573062915592c,29,61),(0x6092e6ffa97337569630,32,36),(0xf4cebeb3075d0d7e980,32,54),(0x235dd610ca95ec8f192,32,56),(0x20038d2f582007105f7c,33,35),(0x1ae1302c89103c97120,34,43),(0x26a8f3ff38b00b97792e,35,51),(0xbf33d203c1fe9ce7a6,36,43),(0x19bd180ec2099359f36a,36,57),(0x7314d135f192670fd2,38,61),(0x511082683541099c1d,41,61),(0xbda3f2b4614903a7b,42,43),(0x1ed1c301a8a5f68373,42,57),(0x10ba6284db91581a8a7,43,47),(0x3c049a6c303e8d46d4b,43,52),(0x159a556a6ed7940268a,43,53),(0x2e40a8a3a7f12d83a23,43,55),(0x466558560a29b4d657d,43,56),(0x499661bc4dec489ecd9,45,46),(0x29e2539cd170572ad06f,45,57),(0x3778c82c9e93bb526911,46,55),(0x301e6098ae47a642e148,46,56),(0x174b1731d92d866f09bd,47,55),(0x454537f08f71062ef9f,48,57),(0x72370e4fd12befd3cfe,49,49),(0x6aa2f9ce836308e3def,49,53),(0xf467e6a8d061d585e5,49,54),(0x9e0c68ca84aff4fd28,50,50),(0x4a107e7859864f71b62,50,52),(0xa2daf1d718f7742f375,50,53),(0x1955b9aefde1defd1d95,51,51),(0xbf363463f871439ccb2,51,56),(0xda993da8745b34aa001,51,59),(0x1186db58faf9ca3c26bc,52,57),(0x2576ed5f067cd60d0a6,53,53),(0x37a5062189d7ec77e8ed,53,58),(0xf1b1499a3a16e3610ab,54,59),(0x2c3a6f3df4ca03de18bf,55,58),(0x7021d095cb555a0aab31,56,58),(0xf1b6a0acadf639559b9,56,59),(0x48b80882e0249fa242e,57,57)]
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
theorem conclusion : AffineWireTree.Solves t4190 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4190

namespace W113Vega13.C08.N4193
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4193.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x3e86bfe3d1597072741b4,0x110101011002,[.raw 2 0x35ddd7f 11 0x13c02193f012b012a1907]⟩,⟨2,0x7b24ff7cd1d6b7db5820c,0x110201011001,[.raw 2 0x35fdd7d 17 0x13c02193f193a19381933012b012a320d]⟩,⟨2,0x22f883f1f0ecaf81924ec,0x110101210001,[.raw 2 0x35dddfd 34 0x193c19344b31192f4b2d062b062a052803902403f4233c205a1d0a1503901b013f02]⟩,⟨2,0x2fd2c04602c7476b2e40c,0x112101010001,[.raw 2 0x35dddfd 8 0x12d020a04013f02]⟩,⟨2,0x82a5d7b66abc7ce214504,0x1001010201110,[.raw 2 0x1f77f57 34 0x13f02193c19344b31192f4b2d062b062a052803902403f4233c205a1d0a1503901b]⟩,⟨2,0x13ca7463a153dfa0fec22c,0x1001010101120,[.raw 2 0x1f7775f 8 0x13f02012e022404]⟩,⟨2,0xa0d9fb5cee3a551370198,0x1001020101110,[.raw 2 0x1f7f757 28 0x13f024b3c4b390196344b2d012b0429072602ac24281f1e1902c515]⟩,⟨2,0xc3a203db6ff4deeb0d330,0x1001010101210,[.raw 2 0x1f77777 33 0x13f02193d323c193a1939323319314b2d062b012a0196240a2146203c0e01fa1b]⟩,⟨2,0x4165d496aff7a64696838,0x110121010001,[.raw 2 0x35dddfd 28 0x4b3c4b390196344b2d012b0429072602ac24281f1e1902c515013f02]⟩,⟨2,0x117d5269bca4ebeba271f4,0x1200100111100,[.raw 2 0x1fdf55f 30 0x3c3f283705363735693341327d2f012b282402211820021001aa19013002]⟩,⟨2,0x15cccd6732ea6656077cb8,0x1010210101100,[.raw 2 0x1df775f 21 0x131020f3f0535052f0f2d0a240221061d02191411]⟩,⟨2,0x6414cf9f0fe9c906c4558,0x101201010011,[.raw 2 0x377ddf5 21 0xf3f0535052f0f2d0a240221061d02191411013102]⟩,⟨2,0xba8d159a4f3979f74e4ac,0x1101201010001,[.raw 2 0x177ddfd 10 0x13d012f012d06012702]⟩,⟨2,0x73db618d3b2c8fe32e90,0x1201001011011,[.raw 2 0x1f7dd75 30 0x13e02323a0196364b347d31042a0129192701962432222820141d02ac17]⟩,⟨2,0xb64de52f8eb5413994908,0x110100010201,[.raw 2 0x35dfdfd 14 0x13c0135013306013f0139012f06]⟩,⟨2,0x83655c483a02f426700b4,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x8ff36681d5a6653b496f0,0x101021010011,[.raw 2 0x377ddf5 42 0x9e23e089a3a04f13904d83804a63604a63401c82d02f72c242b06260182205a1f02f2190dd61b013102]⟩,⟨2,0x6321826ff88b840577cac,0x1001010121100,[.raw 2 0x1f7775f 13 0x193f012b01261907012e022404]⟩,⟨2,0x13b290cd3e3590e805286c,0x210010000111,[.raw 2 0x3df7fd5 17 0x13502023e01330131012f022c0125040d]⟩,⟨2,0x86e472c3bbb2946518fc4,0x110020000111,[.raw 2 0x35fffd5 11 0x135021938012b01261907]⟩,⟨2,0x8aa5584f7df87758c808c,0x1000120111100,[.raw 2 0x1fdf55f 29 0x193f193a0f391e312d2f022b02210220021f04190e18020e3c19013002]⟩,⟨2,0xa7d56a2d77a1a88b6310c,0x110010000211,[.raw 2 0x35f7ff5 14 0x13502013f013c01390133012f0a]⟩,⟨2,0xbff74f5cfb181b3700888,0x100101111200,[.raw 2 0x37dd57f 29 0x323f143919362d2f192d012b32240a211620021f021902115019013d02]⟩,⟨2,0x49a28b11d615ea39ee294,0x1100100111200,[.raw 2 0x17df57f 30 0x3c3f283705363735693341327d2f012b282402211820021001aa19013902]⟩,⟨2,0x3f442faff694bfe58b90,0x112001010011,[.raw 2 0x35fddf5 10 0x12e02013f0131012d06]⟩,⟨2,0xd47f2313c5ee648afe014,0x1100101121000,[.raw 2 0x17dd77f 36 0x12f027d3d03c23b02933a0293390196331d2b04263c21321d281a46180a0e780d06d21b]⟩,⟨2,0x47facb808b0fefd8a043c,0x10110201110,[.raw 2 0x3dd7f57 12 0x12702013d012f012d022308]⟩,⟨2,0x1862c4ba08450b260a1b8,0x111001020011,[.raw 2 0x357dff5 29 0x12e02193f193a0f391e312d2f022b02210220021f04190e18020e3c19]⟩,⟨2,0x878ba2b64d3af282d7654,0x1001020111001,[.raw 2 0x1f7f57d 15 0x193f012b01281907013a0139012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4193.length) := [(0x2896d46f69af0c406909c,13,43),(0x1b0207ec6cd3835f50364,13,54),(0xc6f539fa5d7623087b710,14,14),(0x513df2a69e063a3b2826,14,43),(0x290bf7a77913d0bc7cec0,15,43),(0x3db67b17809cb7f770078,15,47),(0x24b7b1272349d5cfdcc14,15,49),(0x17fbaa7c4d54c759928bc,16,43),(0x82e7068fab952141fe9b8,17,25),(0x47fd9c8a00cdb815fb29f0,17,47),(0x3aa0782fb04ca630214d4,18,43),(0x25c875b6a223d134905494,18,52),(0xdc0c9750c4909ef25620,22,43),(0x233c9fde082bf69595fa4,22,52),(0x33ee39a4f402004520558,23,52),(0xc20c01a5052ca8b0e62d0,24,25),(0xe7d37e0e518557e23c830,24,32),(0x406b5abeb0b3c09f9559c8,24,39),(0xf3403f500a52d493a69c,25,38),(0x28dcd65804d64a152de6e,25,43),(0x30c37ca10f420397887720,25,45),(0x12366fc38c53199f091410,25,55),(0x20738823631e705998ce54,25,57),(0x3a0f9a48cdf92b7449f08c,26,47),(0x569060dcab49bc82aed14,28,52),(0x1ca4f19233434535e8cb38,29,29),(0x6e0a530484e180de67b458,29,45),(0x19215398f8d12974a381b0,30,57),(0x17bd836c2cab6cb3f1a128,30,58),(0x1e8dfe8a2113816cf37af8,31,32),(0x3c9f88b49c1805b7bf4ae8,31,52),(0x3ffead55df7f30e255b848,31,57),(0x20353f34c6ce1c517625fc,31,58),(0x692f792852c7f375961910,32,36),(0x68008ed7a5956ec60454,32,42),(0x475101656d261b57cba7f0,32,45),(0x7dbf99d86411371baff9c,32,51),(0x963c9e8718f6077f46878,33,36),(0x725e0ac015339af9f63a10,33,47),(0x113e8d336ac04895b3cab8,33,52),(0x2801472601750fd85f5b00,33,53),(0x6cf56a129755bd401335c,33,58),(0x7dd332fed61ef08bd32cc,35,38),(0x4d92ead68d0cdf09b738a,38,47),(0x226b30362777757930c60,38,49),(0x245f0be84a3e228b88006,38,63),(0x1c8e616d2ab44ea98195,40,43),(0x7bed36c524919e0b8c270,40,49),(0x2000ad64af1315273878a,40,52),(0x137b81b2131ff1f5e7ea,40,59),(0x1c76f56659aa147930158,40,60),(0x5d83f2882a945de54472e,41,57),(0x5669ebcf26497ce5ccd10,41,63),(0x397cab5e662ba05e00820,42,47),(0x2a796fde42d80aace9002,42,63),(0x2c5294d355ccc189352b,43,43),(0x33ecc9e08221e0edd844f,43,47),(0x4219027a304c90d208478,43,50),(0x4c4a8e611233352b3eeeb,43,54),(0x71452db74fd0ea354044ae,45,46),(0xb47f0472673d9bf655532,45,59),(0x4de6f5bb17c77b276140c4,50,50),(0x107a6797c29624bfa026ae,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4193 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4193

namespace W113Vega13.C08.N4194
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4194
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4194.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2a613,0x110201010001,[.raw 2 0x35fddfd 21 0x13f02013e013d0138013601330127022402030211]⟩,⟨2,0x210b6,0x110201011001,[.raw 2 0x35fdd7d 10 0x13c0201380135013306]⟩,⟨2,97481,0x120101010001,[.raw 2 0x37dddfd 10 0x13f02013d013b012f06]⟩,⟨2,0x3b37a,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,61419,0x1201001011011,[.raw 2 0x1f7dd75 35 0x13e0201af3f7d3a029336193401c831192f032b052a0329642732222820141003f41b]⟩,⟨2,42029,0x1001101111200,[.raw 2 0x1f5d57f 12 0x1390133012f020308013502]⟩,⟨2,9722,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13d02012c02]⟩,⟨2,0x1f0a7,0x210010000111,[.raw 2 0x3df7fd5 17 0x13502023e01330131012f022c0125040d]⟩,⟨2,0x1b07b,0x1021010101110,[.raw 2 0x1f77757 10 0x13d013b012f06013f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4194.length) := [(8355,0,0),(13991,0,1),(14630,0,2),(14842,0,3),(16007,0,4),(14890,0,5),(15041,0,6),(15339,0,7),(14486,0,8),(14183,0,9),(15038,0,10),(14693,0,11),(14790,0,12),(8066,1,1),(15433,1,2),(15359,1,3),(14372,1,4),(15385,1,5),(15130,1,6),(14734,1,7),(15351,1,8),(15600,1,9),(15547,1,10),(15806,1,11),(15147,1,12),(0x69602,1,51),(7243,2,2),(15182,2,3),(14701,2,4),(15233,2,5),(15139,2,6),(14989,2,7),(15337,2,8),(15619,2,9),(15434,2,10),(15507,2,11),(14624,2,12),(7612,3,3),(14907,3,4),(15229,3,5),(15165,3,6),(15031,3,7),(15097,3,8),(15183,3,9),(15240,3,10),(15315,3,11),(0x4d7ada,3,12),(0x11c888,3,46),(0x2df8bd,3,52),(0xb5651,3,61),(7890,4,4),(14792,4,5),(15052,4,6),(15276,4,7),(15068,4,8),(14886,4,9),(14793,4,10),(14654,4,11),(14839,4,12),(7709,5,5),(15171,5,6),(14983,5,7),(14802,5,8),(14867,5,9),(15547,5,10),(15558,5,11),(15131,5,12),(7566,6,6),(15134,6,7),(15127,6,8),(15138,6,9),(15109,6,10),(15108,6,11),(15167,6,12),(0x7b8cb,6,35),(7720,7,7),(15267,7,8),(15182,7,9),(14815,7,10),(14684,7,11),(15165,7,12),(7974,8,8),(16013,8,9),(14489,8,10),(14650,8,11),(15431,8,12),(8029,9,9),(14567,9,10),(14792,9,11),(15513,9,12),(7878,10,10),(15777,10,11),(15210,10,12),(7948,11,11),(15213,11,12),(7364,12,12),(0x4dc8b3,12,35),(0x15eb10,12,36),(20635,12,54),(0x1139d7,12,62),(0x2a7db,22,47),(0x8d9a4,25,36),(9942,25,43),(0x2d0b3,25,51),(0x86e5e,25,54),(29218,25,56),(0x3cf49,25,62),(61,29,43),(0x5e65f,29,57),(0x2e610,29,62),(0x19c56,31,32),(0x16baa9,32,35),(0x17e602,32,36),(0x5af0f,32,45),(0x736d0,32,54),(0x220b6,32,55),(0x1fa55,33,47),(0x9095f,34,62),(90423,35,43),(0x1e79ab,35,47),(0x37de73,35,49),(0xc9a6f,35,51),(0x791a8,35,58),(0x1c1ccc,35,62),(0x1a1a7,36,46),(0x5fdb99,36,47),(0x54c2df,36,52),(0x2710d3,36,57),(0x346ef5,36,58),(0x396b61,36,59),(0xeef5f,39,61),(5905,41,62),(23638,42,47),(9388,42,59),(2486,43,43),(20531,43,45),(75851,43,48),(0x18d14,43,56),(5426,43,57),(252,43,61),(76952,43,63),(0x10a99e,45,58),(0x8a32c,46,54),(0x36874,46,62),(0x18311d,47,51),(0x219e94,47,55),(0x499b7c,47,56),(0x1d40be,47,57),(0x169cf8,47,62),(0x21b3cf,48,57),(0x3ea48,51,51),(0x141291,51,56),(0x2294a,51,62),(0x12462a,52,54),(0x77bef,52,56),(0x1278f7,52,62),(0x76b02,54,58),(0x110246,54,59),(0xa4719,54,61),(0x621ea,54,62),(0x2ca95,55,57),(24438,55,58),(0x9b0e5,55,59),(0x258fc6,56,57),(0x1bae2d,56,58),(0x22d027,56,59),(0xb7a02,56,62),(0x29381,57,63),(0x97b28,58,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2280,![1,5,40,1,7,-1,0,1,-7,-14,-10,-8,30]),(284,![16,3,0,4,-6,20,0,-12,-40,-40,34,30,-7]),(353,![40,-38,-14,-7,24,-7,0,16,-10,-19,-13,-24,-3])]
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
theorem conclusion : AffineWireTree.Solves t4194 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4194

namespace W113Vega13.C08.N4196
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4196
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4196.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1098b5124599893301758,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,0xf41a6f2d677c38ec3d60,0x110201011001,[.raw 2 0x35fdd7d 10 0x13c0201380135013306]⟩,⟨2,0x12beaf4e16b8791fa890,0x20110101100,[.raw 2 0x3fd775f 12 0x13e020304013d012f012e06]⟩,⟨2,0x78cfee99b74c327f9208,0x110201010011,[.raw 2 0x35fddf5 25 0x12e022404023f023d013b01380237013601330131012f0413]⟩,⟨2,0x1ec0ca34ae2ad55285c0,0x1200100110100,[.raw 2 0x1fdf5df 12 0x1350133012f060130020304]⟩,⟨2,0xef4c88a49d46d2732a30,0x1001010101102,[.raw 2 0x1f7775f 14 0x13f013d0137022308012e022404]⟩,⟨2,0x6d693de58e704db3c40,0x1001101111200,[.raw 2 0x1f5d57f 12 0x13f0133012e020308013502]⟩,⟨2,0x2b838f7d2942cb3d9378,0x110020000111,[.raw 2 0x35fffd5 11 0x135021938012b01261907]⟩,⟨2,0xa356d444eee7854d9058,0x210010000111,[.raw 2 0x3df7fd5 10 0x13502013d012f012c06]⟩,⟨2,0x9d2eaaf383341f8a50c0,0x10210101100,[.raw 2 0x3df775f 14 0x13e020304013d012f012d020108]⟩,⟨2,0x13db49a000a9f9524df0,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x5e67534fd97e088b1e8,0x1121001010011,[.raw 2 0x177ddf5 12 0x13d012f012e06013e020304]⟩,⟨2,0x138f868ece5491030298,0x1101201010011,[.raw 2 0x177ddf5 14 0x13d012f012d020108013e020304]⟩,⟨2,0x462143ff806904296878,0x120101111000,[.raw 2 0x37dd57f 15 0x13e013c013b022f012e020b013d02]⟩,⟨2,0x7661aba12b784499df20,0x110010000211,[.raw 2 0x35f7ff5 12 0x13502013f0133012e020308]⟩,⟨2,0x5946059d0d93bbc4d48,0x1201101110000,[.raw 2 0x1f5d5ff 12 0x1330130012f060135020304]⟩,⟨2,0xbb5f2b86edcc038f208,0x1101001211011,[.raw 2 0x177dd75 18 0x13f013d0137012f012e022302010e013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4196.length) := [(0x44dbd9c5be8140a1b7f20,3,16),(0x394b90f979c912afa4b00,3,20),(0x11639ea950f689c6ceb90,3,22),(0x168d97260c1dcc182d70,3,40),(0x3b767904febe3876bea8,3,43),(0x212f59fe8e91e545caf28,12,54),(0x34a957d7c5994892d95c0,16,35),(0x5651494c64f3081d25e8,16,63),(0x2b76a7fd35ac480c41b90,17,35),(0x1fd0b67349250e6f4f910,17,47),(0x16696a9a12f2ecf5ce808,19,47),(0x142067c10c4e25225b0,20,54),(0x8eef3d16492c3dff71c,22,43),(0x1d9c9daff58596754b710,22,47),(0x1188cb6468d28d0bcad9e,22,59),(0x17a72910d6dff363c1b00,24,59),(0xbd0ae4ab9dbdf3f4a770,24,63),(0xe14deab3768eddf8d70,25,43),(0x14f225cf88f4cf2e5ef20,25,57),(0xa435b3e484844fa779c8,25,63),(0x381a0381998d343043fc8,26,47),(0xf7aee94e99bcb0f3ce48,26,63),(0xb01a54d3b5fb64700ba0,29,29),(0x5d62eae5cabde08e888,29,48),(0xca4aa47ffa8c63802978,29,56),(0x34a81e468b4c1bdf1518,30,63),(0x1bb9402c049726238ab30,31,52),(0x3f8b61da8e6aa72bb90,32,35),(0x155d8ee3d9bede8c0aaf8,32,53),(0x13394d742504b64468628,32,55),(0x193c72b41e5c8d1096368,32,56),(0x155342cf5d41d934bcdc8,32,63),(0x2829083f9dcc1554668e8,33,53),(0x19b122862519d969a448,33,54),(0xb0e658d2b277fc707058,35,43),(0xd3f23a039b2240983828,35,49),(0x3c48c2f988b3a4113ffb0,35,50),(0x4de093dae4c7923c747d0,35,51),(0x2983f0b6f7262ba4d344,38,63),(0x8422ff21662da7095f8,43,48),(0x43b54fa5e08e07adf7a,43,50),(0x63171d22e356ff0cef42,43,52),(0x1bad213eb81b15ad1f54,43,53),(0x14c31c4778500fe17342,43,54),(0x254f8ef9378af1b06bec,43,55),(0x9fb1c34710a023065452,43,56),(0x175cdd7b8f92420121c0,43,59),(0x39d2cc705ca7c1c563c5c,46,55),(0x233de364061679e15d49c,46,56),(0x868500a4c20837634c0c,47,55),(0x134801a9102bdbfabc26a,47,59),(0x4b91e0e6b90d0f82360f4,48,57),(0x18a5e8228a47efcda8ea,49,59),(0xb3f817fbb7ef0282cebd,50,59),(0x51310a1efb87e3ae30500,50,61),(0x2bc2ab06d67609e081084,51,51),(0x2ac70a65cddaa93057aec,52,55),(0x2d1670f517a50b7c3d20,52,57),(0xbcc00366e3a0a5872c3b,52,59),(0x23471f809194a4e30d058,52,62),(0x23c5ba9ef8587e404d4e8,54,58),(0x7dc38c457daf839b847d3,54,59),(0xada6051353c433074b00,54,61),(0x540571cba2d12d7fca8c,54,63),(0x49d66dfafdfd10a4ea4,55,58),(0xbf0758ca8ce37e2a1236,55,59),(0x135473bb757156c8f6800,56,56),(0x734bf491489d2648a81d0,56,58),(0x6e39ee9e2f43db361c7cd,56,59),(0x377bac45914423656d3fa,59,61),(0x2cf826574d0e4b78441f8,59,63),(0x1a89178c94145b0f27efc,60,62),(0x660bab9589b916523300,62,62),(0x238685c8e90a02db5c480,62,63)]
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
theorem conclusion : AffineWireTree.Solves t4196 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4196

namespace W113Vega13.C08.N4198
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4198
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4198.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x39809,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,88853,0x1001010120110,[.raw 2 0x1f777d7 16 0x140013a01390133012f02230c013c02]⟩,⟨2,58218,0x1001101111200,[.raw 2 0x1f5d57f 12 0x1390133012f020308013502]⟩,⟨2,21347,0x120101111000,[.raw 2 0x37dd57f 15 0x13e013c013b022f012e020b013d02]⟩,⟨2,20020,0x100101111002,[.raw 2 0x37dd57f 12 0x12d02240223020308013d02]⟩,⟨2,15903,0x1101201010011,[.raw 2 0x177ddf5 14 0x13d012f012d020108013e020304]⟩,⟨2,84064,0x1001020110001,[.raw 2 0x1f7f5fd 22 0x140013e013d012f012d02230c013a0139012f020308]⟩,⟨2,8197,0x1001021110001,[.raw 2 0x1f7d5fd 20 0x140013e013d0139022f012d02230e013a020304]⟩,⟨2,31189,0x1101201010001,[.raw 2 0x177ddfd 10 0x13d012f012d06012702]⟩,⟨2,62017,0x10210101100,[.raw 2 0x3df775f 14 0x13e020304013d012f012d020108]⟩,⟨2,0x193c8,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13d02012c02]⟩,⟨2,0x18e46,0x210010001111,[.raw 2 0x3df7f55 12 0x13502030401330130012f06]⟩,⟨2,0x29578,0x110201011001,[.raw 2 0x35fdd7d 10 0x13c0201380135013306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4198.length) := [(8326,0,0),(17637,0,1),(17206,0,2),(17911,0,3),(17042,0,4),(17069,0,5),(16650,0,6),(17278,0,7),(18002,0,8),(17900,0,9),(17013,0,10),(16707,0,11),(17632,0,12),(8385,1,1),(17087,1,2),(17418,1,3),(17275,1,4),(17020,1,5),(17309,1,6),(17313,1,7),(16953,1,8),(17017,1,9),(17316,1,10),(17308,1,11),(16991,1,12),(0x16d674,1,51),(44222,1,53),(0xe63b0,1,54),(0xb3d48,1,61),(0x83a21,1,64),(8425,2,2),(16975,2,3),(17106,2,4),(17521,2,5),(17410,2,6),(17258,2,7),(17298,2,8),(17266,2,9),(17185,2,10),(17379,2,11),(16410,2,12),(8008,3,3),(17897,3,4),(17343,3,5),(18137,3,6),(16801,3,7),(16224,3,8),(17013,3,9),(17030,3,10),(17624,3,11),(17145,3,12),(0x5c31e7,3,35),(0x56f56c,3,47),(0x1191d0,3,58),(0x8a9c36,3,62),(0x3690c2,3,63),(0x459a38,3,64),(8533,4,4),(16943,4,5),(16774,4,6),(17354,4,7),(17720,4,8),(17606,4,9),(17155,4,10),(16845,4,11),(17412,4,12),(8654,5,5),(17060,5,6),(17355,5,7),(17307,5,8),(16939,5,9),(17410,5,10),(17272,5,11),(17205,5,12),(8257,6,6),(17428,6,7),(17993,6,8),(17520,6,9),(17295,6,10),(16867,6,11),(17512,6,12),(0x3d95db,6,35),(72486,6,55),(0x40ba7f,6,56),(0x5039c,6,62),(8565,7,7),(16966,7,8),(17124,7,9),(17171,7,10),(17347,7,11),(17196,7,12),(8040,8,8),(16526,8,9),(17299,8,10),(17731,8,11),(17204,8,12),(8446,9,9),(17251,9,10),(17371,9,11),(17504,9,12),(8599,10,10),(17310,10,11),(17045,10,12),(8543,11,11),(17267,11,12),(8148,12,12),(0x2f5a3,12,43),(0x81836,22,47),(0x349d2,22,64),(8799,25,43),(2417,29,43),(31881,29,47),(0x44984,32,35),(44144,32,36),(0x55e22,32,53),(0x1a5bd,32,54),(0x3ee24,32,55),(0x10574f,32,56),(0x69c47,33,47),(0x1c49a,33,53),(61135,33,63),(0x10f8c8,35,36),(0x524773,35,47),(0x312c4b,35,51),(0xdb1ad,35,58),(0x1ee875,35,62),(0x470079,35,64),(8110,36,43),(0x8c382,36,47),(0x10705b,36,58),(0x1ecb5e,36,62),(0x5ccc9f,36,64),(96,43,43),(0x1a589,43,46),(33794,43,47),(18004,43,48),(11743,43,60),(98400,43,62),(5272,43,63),(0x273b1,45,57),(0x70946,45,62),(0xa61bc,46,55),(0xddb9a,46,56),(0x269d04,47,51),(0x14a905,47,55),(0xb1e3d,47,56),(3569,47,57),(0x6b3a0,51,51),(71585,51,54),(0xcda4a,51,56),(0x120859,51,62),(0x6881f,51,64),(0x2714b,54,57),(0x20069,54,58),(75362,54,59),(0x2a71d,54,61),(0x33d0e,54,62),(0x2441a8,54,64),(0x17a350,56,58),(0x2fcce,56,62),(0x1f0afc,56,64),(0x2f10c,57,62),(0x22512,57,63),(0x22399c,59,61),(0x31fc1,64,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(3802,![2,-6,-28,1,-2,5,4,2,12,14,-5,0,-40]),(955,![22,-40,2,31,-8,-15,-6,13,-9,-21,15,3,-7]),(3487,![38,10,-31,24,37,-40,1,-10,-9,37,-23,-21,29]),(154,![30,-7,-6,-40,21,5,32,-10,-40,-19,-1,18,-10])]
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
theorem conclusion : AffineWireTree.Solves t4198 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4198

namespace W113Vega13.C08.N4200
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4200
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4200.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x4396e1ff090464cba322df16,0x110201010011,[.raw 2 0x35fddf5 16 0x12e0224040141013a0133020604030a]⟩,⟨2,0x1cbdab48e4ffc5f0d76a0522,0x110201011001,[.raw 2 0x35fdd7d 10 0x13c0201380135013306]⟩,⟨2,0xb2357ef91ea0e61e997aaea,0x1200100110100,[.raw 2 0x1fdf5df 12 0x1350133012f060130020304]⟩,⟨2,0x3a343495bad12895b921e03a,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,0x19f58be203a3cfdff671169e,0x1100100211100,[.raw 2 0x17dfd5f 29 0x1350133012f0203080241013e013c02390238032e0127022404230413]⟩,⟨2,0x2ac0af557ab41efb8ba79e4,0x1002100110100,[.raw 2 0x1fdf5df 8 0x133020130020304]⟩,⟨2,0x294f6f8d39401b93d89bf3cc,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0xca0b21c04f8995e8a69bafe,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x1330201350206020306]⟩,⟨2,0x15c02f331105fbd4571a0312,0x1001010210001,[.raw 2 0x1f77dfd 28 0x6441193f032b012902260a1a14190a180a0f01af1301400203020106]⟩,⟨2,0x313c42acf4a5473c6bfd2b0,0x1001210100100,[.raw 2 0x1f777df 16 0x141013a0133020602030a013c020104]⟩,⟨2,0x5ceaa3a7749468739c14686,0x1001210101100,[.raw 2 0x1f7775f 16 0x141013a0133020604030a012e022404]⟩,⟨2,0x475d6f458dffd23462e1dde,0x1001010101102,[.raw 2 0x1f7775f 12 0x1410203020206012e022404]⟩,⟨2,0x164aca5197138b29d34fccca,0x110100210100,[.raw 2 0x35dfddf 46 0x6d24008b33f03903e03c23a03a93609fb33442b12290682200a1503f410640f460d1ae11b014102060203020108]⟩,⟨2,0x6bbbf6becbc3aa56faf9dae,0x110101010112,[.raw 2 0x35dddd7 31 0x194001963a019633062b052a062901f02132203c193c0e04d8150141020304]⟩,⟨2,0x11e964354e6f01e1e4d291ae,0x1121001010011,[.raw 2 0x177ddf5 10 0x12e020c04013e020304]⟩,⟨2,0xa0048b4a7624a16913a8e70,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x8fa4e1b590a3939be6b4f80,0x112001010011,[.raw 2 0x35fddf5 14 0x12e020141013a0133020604030a]⟩,⟨2,0x2d4aa56acfd07aed2f33e716,0x20110101100,[.raw 2 0x3fd775f 10 0x13e020304012e020c04]⟩,⟨2,0x9f17e72765900ff1486c2aa,0x10110200100,[.raw 2 0x3dd7fdf 27 0x13e020541053f052f0a230221021902130211020e1e030a010f17]⟩,⟨2,0x11f7234fd869d1e3be662470,0x210010000111,[.raw 2 0x3df7fd5 21 0x1350205411e3f053c1e381e2f012608120e115511]⟩,⟨2,0x85a9e4ce5479c5bedfc534,0x110021000111,[.raw 2 0x35fdfd5 14 0x135020604013801340133020308]⟩,⟨2,0x81cb5840f8237163d68c980,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04012c02]⟩,⟨2,0x793e6a4f4e6f2119fd8f219c,0x1001010200001,[.raw 2 0x1f77ffd 21 0x14102053f04210420021e04190214021102100f11]⟩,⟨2,0x159157a3340faa46d6c1e4ac,0x1001010101012,[.raw 2 0x1f77777 34 0x14102030201060196404b3e4b3c4b334b2d0d2b012a072601962464215a0e03db17]⟩,⟨2,0x20898143cfd37a962f68bca6,0x110010000211,[.raw 2 0x35f7ff5 10 0x1350201330206020306]⟩,⟨2,0x11153688a0474e4523f64522,0x110011000211,[.raw 2 0x35f5ff5 10 0x1350206040133020304]⟩,⟨2,0x1b6ea69438e69046ce0ca1e6,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0x102fecdb240fd9c730a8b6fc,0x10210101100,[.raw 2 0x3df775f 12 0x13e020304012d020c020106]⟩,⟨2,0xb90624eeb4d323b9844b8fe,0x110010001112,[.raw 2 0x35f7f57 29 0x1350203042841193c19382d33192f052d012b0821081d0c151e064617]⟩,⟨2,0x26848e4930c2a50a9a2b24,0x102101010001,[.raw 2 0x37dddfd 8 0x12d02013b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4200.length) := [(0x2acaa34192964a70c291fbc4,3,38),(0x259083ed9a9a199f0a19eabe,3,40),(0x4ae6b2ba8facc3c22535008,3,41),(0x119ea1fc3bdd2e1dd3a255e,13,43),(0x2623651245be7e00e50e0488,13,46),(0x1e56de27aabbb21dc956857c,14,14),(0x87e81208c3478261b93f7a4,14,25),(0xa4ba16992fe5f352b606b22,14,43),(0x65d3b7d628d225711a3059e4,14,61),(0x597a2a8cb43afc10c7a98f1e,15,47),(0xec36c84e35b8d307d768a5bc,17,47),(0x6aa666910a8f0b122fde9e0c,17,51),(0x50334873d071598b14521ed8,20,47),(0xdf56446a958361cd67279e0,20,65),(0x34649b711bc48c1967bfb372,21,61),(0xf5938e9d2d32192a834e792,21,65),(0x6b1a5ca620c0f93ba4584786,22,47),(0x4044765ecae47a246aaaeda,22,50),(0x76da5882c4a1243cb2d2a80c,22,65),(0x6faf1481b43e47e6ed5cbf7a,24,51),(0xce92f5828b9600df2396399a,24,59),(0x7c792d218d10fdd786511c90,25,56),(0x11ee2ce0f54a49032f32c800,25,58),(0x508c4ca540ee74670fdcab16,26,47),(0x38774d58296608a6853e102,27,57),(0xc99fe76b306a43ec2a7349a,28,47),(0x99f2c07d1b731f643ffd996a,28,58),(0x2ff7306676734d051c9bd50,29,29),(0x6d234d5708c5bac3f706ce48,29,45),(0x6f0fa27f3b6ef13d6ce00840,29,46),(0xd13894e5337ae932a7085de,29,48),(0x2428b33dd4f83ff18ddc2750,29,52),(0x1086566892582a3ca8c489f8,31,57),(0x382cabe21f697436b6772e14,31,59),(0x60cee9fc5241b469581810c6,31,62),(0xfa3729a3b8dfde8779a6942,31,63),(0x44051eb4af354dec32c1e8ba,32,47),(0x2a41cd15b98b1644e47c7298,32,56),(0x5a1c0bfa09eaaa3066f0fd50,32,58),(0x91c93a9f821ec0a6c5e922f,38,47),(0x3167dcbe3b9278fa599cca6,38,51),(0x13c6aa7e370619457367cee4,38,65),(0x15a2418d89f5724fd3b38abc,40,57),(0x678a2b45bd1b3d0d1f11815,40,65),(0xaee9c7977e48fd701f0e78f,41,47),(0x40a5bc66980c4902f819847,42,59),(0x11de08db7997b5529ac8bb6,43,43),(0x19a5c23c8caac53f8b151000,43,47),(0x7ef8cc769a80981bbe5e4fa,43,50),(0x11aef25464912773969bef87,43,52),(0xdc875b031c9875424905645,43,55),(0x27fbfad861f815e0623d92bd,43,56),(0xb73a30e9ef0f7a301b504c1,43,60),(0x65ad2d9805eabccee4ef0e,43,61),(0x37eb6c9bc92106939db17ef5,43,65),(0xf9d9ffbfd3d4bcccd0b2c113,50,50),(0x101b38e15036c1ec3f9f96f1,52,55),(0x1e6c85cb5f4ea7a42bd574c3,54,58),(0x2866f6770f29078a43f77a65,55,63),(0xdb4b306576e73b7fa0495950,56,59),(0xc5671d7516fe1510bd66583e,62,62),(0x62aff12831333ddbadf316e9,62,65)]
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
theorem conclusion : AffineWireTree.Solves t4200 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4200

namespace W113Vega13.C08.N4201
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4201
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4201.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x491d2,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,0x22a54,0x1001101111200,[.raw 2 0x1f5d57f 10 0x1330206020306013502]⟩,⟨2,81245,0x1101201010011,[.raw 2 0x177ddf5 12 0x12d020c020106013e020304]⟩,⟨2,14306,0x210010000111,[.raw 2 0x3df7fd5 29 0x1350205400a3f1e38143705331e2f0f2e01261423041208111e0c5019]⟩,⟨2,71961,0x210010001111,[.raw 2 0x3df7f55 12 0x13502030401330130012f06]⟩,⟨2,98889,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13d02012c02]⟩,⟨2,0x3dc3f,0x110201011001,[.raw 2 0x35fdd7d 10 0x13c0201380135013306]⟩,⟨2,36716,0x1001010210011,[.raw 2 0x1f77df5 35 0x5a3f1e3d5f371e3605342333062b012901ae19161818160e14561003ae1b0140020304]⟩,⟨2,2511,0x1201001110001,[.raw 2 0x1f7d5fd 12 0x12d0223020c06013a020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4201.length) := [(1099,0,0),(2671,0,1),(2952,0,2),(3495,0,3),(1899,0,4),(2007,0,5),(2447,0,6),(2431,0,7),(2030,0,8),(2426,0,9),(2526,0,10),(2538,0,11),(2148,0,12),(1735,1,1),(2153,1,2),(2950,1,3),(2588,1,4),(2258,1,5),(3030,1,6),(2130,1,7),(1836,1,8),(2674,1,9),(2893,1,10),(3181,1,11),(0x70cdd5,1,12),(0x3904c3,1,36),(0x13eb2f,1,52),(0x2b161,1,61),(1862,2,2),(1425,2,3),(3857,2,4),(2721,2,5),(2201,2,6),(1369,2,7),(2240,2,8),(1878,2,9),(2604,2,10),(1682,2,11),(3152,2,12),(2051,3,3),(3504,3,4),(1695,3,5),(1996,3,6),(2988,3,7),(1498,3,8),(3015,3,9),(1803,3,10),(2447,3,11),(3007,3,12),(0x67335f,3,35),(0x4518a1,3,47),(0x2f9e9e,3,52),(0xd03c2,3,53),(0x1b3b72,3,61),(0x5e0bc4,3,62),(0x2c6ab1,3,63),(1010,4,4),(2454,4,5),(2006,4,6),(2368,4,7),(1995,4,8),(2059,4,9),(2465,4,10),(2033,4,11),(2799,4,12),(1441,5,5),(2662,5,6),(2136,5,7),(2911,5,8),(2873,5,9),(2595,5,10),(2109,5,11),(2829,5,12),(1670,6,6),(2258,6,7),(2431,6,8),(1971,6,9),(3149,6,10),(3481,6,11),(1943,6,12),(2324,6,43),(0x97763,6,51),(0xedfc7,6,64),(1891,7,7),(2921,7,8),(3333,7,9),(1413,7,10),(2023,7,11),(2447,7,12),(1818,8,8),(2494,8,9),(2238,8,10),(1984,8,11),(2224,8,12),(1188,9,9),(2140,9,10),(2460,9,11),(2770,9,12),(1785,10,10),(3354,10,11),(2410,10,12),(2221,11,11),(1578,11,12),(2121,12,12),(6200,13,43),(3146,17,43),(0x36213,17,47),(8192,18,43),(9869,19,43),(0xc43c3,22,47),(0x54808,24,56),(50322,25,55),(0x733d3,25,56),(67908,26,47),(29622,29,43),(0x53a6f,29,56),(0x54014,29,64),(9292,32,43),(0x7b31d,32,56),(57101,33,47),(0x2d611,33,63),(0x3af20a,35,51),(0xab265,35,61),(0x13c42e,36,47),(0x273a67,36,59),(0x2539f,36,62),(67082,36,64),(0x24b27,36,65),(15011,37,43),(2258,41,43),(35986,43,47),(44396,43,52),(35519,43,60),(0xe4c67,44,56),(0x6489e,46,55),(0x53b03,46,56),(0x129848,47,47),(0x28c77,47,50),(0x18ba62,47,51),(0xa0e71,47,54),(0x4b7f8,47,55),(4942,51,56),(0x1f628,51,59),(1988,51,62),(90713,52,56),(0xf526e,52,64),(0xb3a03,54,56),(0x7c2f2,54,62),(0x11358e,54,63),(0x83679,54,65),(0x497de,55,59),(0x201dd,55,63),(0xeb9a9,55,65),(0x2b233,56,59),(0x100bc8,56,63),(0x20ca7a,56,65),(0x39974,57,63),(0x66bc5,58,64),(0xd2496,59,61),(0xea198,62,64),(0xa035e,64,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(23,![2,6,21,1,9,5,-2,-19,-4,-6,20,-24,40]),(1213,![14,40,-7,3,3,-7,35,-36,-23,-5,32,39,-13]),(1028,![4,0,2,40,3,-13,-10,2,-5,7,1,1,0]),(0x216e7,![1,0,-2,0,-1,-2,4,2,1,-1,0,2,-4]),(820,![8,-1,-21,-4,-11,-18,40,24,5,-12,-4,19,-37]),(2540,![6,3,2,7,-11,17,-22,17,-7,-40,1,8,-2]),(323,![6,14,-22,40,2,-14,-10,29,-4,16,-23,-10,16]),(846,![9,-4,-40,3,-15,-7,1,8,3,5,7,23,-22]),(77994,![0,0,0,2,0,0,-4,1,2,-3,0,0,-1]),(822,![5,17,5,34,8,-10,-4,-2,-40,-3,7,26,14]),(504,![3,3,-29,32,2,16,-7,27,-8,39,-32,-40,16])]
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
theorem conclusion : AffineWireTree.Solves t4201 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4201

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve4201 : AffineWireTree.Solves t4201 goal := N4201.conclusion
theorem solve4200 : AffineWireTree.Solves t4200 goal := N4200.conclusion
theorem solve4199 : AffineWireTree.Solves t4199 goal := AffineWireTree.combine t4199 l4199 goal solve4200 solve4201
theorem solve4198 : AffineWireTree.Solves t4198 goal := N4198.conclusion
theorem solve4197 : AffineWireTree.Solves t4197 goal := AffineWireTree.combine t4197 l4197 goal solve4198 solve4199
theorem solve4196 : AffineWireTree.Solves t4196 goal := N4196.conclusion
theorem solve4195 : AffineWireTree.Solves t4195 goal := AffineWireTree.combine t4195 l4195 goal solve4196 solve4197
theorem solve4194 : AffineWireTree.Solves t4194 goal := N4194.conclusion
theorem solve4193 : AffineWireTree.Solves t4193 goal := N4193.conclusion
theorem solve4192 : AffineWireTree.Solves t4192 goal := AffineWireTree.combine t4192 l4192 goal solve4193 solve4194
theorem solve4191 : AffineWireTree.Solves t4191 goal := AffineWireTree.combine t4191 l4191 goal solve4192 solve4195
theorem solve4190 : AffineWireTree.Solves t4190 goal := N4190.conclusion
theorem solve4189 : AffineWireTree.Solves t4189 goal := AffineWireTree.combine t4189 l4189 goal solve4190 solve4191
theorem solve4188 : AffineWireTree.Solves t4188 goal := N4188.conclusion
theorem solve4187 : AffineWireTree.Solves t4187 goal := AffineWireTree.combine t4187 l4187 goal solve4188 solve4189
theorem solve4186 : AffineWireTree.Solves t4186 goal := N4186.conclusion
theorem solve4185 : AffineWireTree.Solves t4185 goal := N4185.conclusion
theorem solve4184 : AffineWireTree.Solves t4184 goal := AffineWireTree.combine t4184 l4184 goal solve4185 solve4186
theorem solve4183 : AffineWireTree.Solves t4183 goal := AffineWireTree.combine t4183 l4183 goal solve4184 solve4187
theorem solve4182 : AffineWireTree.Solves t4182 goal := N4182.conclusion
theorem solve4181 : AffineWireTree.Solves t4181 goal := N4181.conclusion
theorem solve4180 : AffineWireTree.Solves t4180 goal := AffineWireTree.combine t4180 l4180 goal solve4181 solve4182
theorem solve4179 : AffineWireTree.Solves t4179 goal := N4179.conclusion
theorem solve4178 : AffineWireTree.Solves t4178 goal := AffineWireTree.combine t4178 l4178 goal solve4179 solve4180
theorem solve4177 : AffineWireTree.Solves t4177 goal := N4177.conclusion
theorem solve4176 : AffineWireTree.Solves t4176 goal := N4176.conclusion
theorem solve4175 : AffineWireTree.Solves t4175 goal := N4175.conclusion
theorem solve4174 : AffineWireTree.Solves t4174 goal := AffineWireTree.combine t4174 l4174 goal solve4175 solve4176
theorem solve4173 : AffineWireTree.Solves t4173 goal := AffineWireTree.combine t4173 l4173 goal solve4174 solve4177
theorem solve4172 : AffineWireTree.Solves t4172 goal := N4172.conclusion
theorem solve4171 : AffineWireTree.Solves t4171 goal := AffineWireTree.combine t4171 l4171 goal solve4172 solve4173
theorem solve4170 : AffineWireTree.Solves t4170 goal := AffineWireTree.combine t4170 l4170 goal solve4171 solve4178
theorem solve4169 : AffineWireTree.Solves t4169 goal := N4169.conclusion
theorem solve4168 : AffineWireTree.Solves t4168 goal := AffineWireTree.combine t4168 l4168 goal solve4169 solve4170
theorem solve4167 : AffineWireTree.Solves t4167 goal := AffineWireTree.combine t4167 l4167 goal solve4168 solve4183
theorem solve4166 : AffineWireTree.Solves t4166 goal := N4166.conclusion
theorem solve4165 : AffineWireTree.Solves t4165 goal := N4165.conclusion
theorem solve4164 : AffineWireTree.Solves t4164 goal := N4164.conclusion
theorem solve4163 : AffineWireTree.Solves t4163 goal := AffineWireTree.combine t4163 l4163 goal solve4164 solve4165
theorem solve4162 : AffineWireTree.Solves t4162 goal := AffineWireTree.combine t4162 l4162 goal solve4163 solve4166
theorem solve4161 : AffineWireTree.Solves t4161 goal := AffineWireTree.combine t4161 l4161 goal solve4162 solve4167
theorem solve4160 : AffineWireTree.Solves t4160 goal := N4160.conclusion
theorem solve4159 : AffineWireTree.Solves t4159 goal := N4159.conclusion
theorem solve4158 : AffineWireTree.Solves t4158 goal := AffineWireTree.combine t4158 l4158 goal solve4159 solve4160
theorem solve4157 : AffineWireTree.Solves t4157 goal := N4157.conclusion
theorem solve4156 : AffineWireTree.Solves t4156 goal := AffineWireTree.combine t4156 l4156 goal solve4157 solve4158
theorem solve4155 : AffineWireTree.Solves t4155 goal := N4155.conclusion
theorem solve4154 : AffineWireTree.Solves t4154 goal := N4154.conclusion
theorem solve4153 : AffineWireTree.Solves t4153 goal := N4153.conclusion
theorem solve4152 : AffineWireTree.Solves t4152 goal := AffineWireTree.combine t4152 l4152 goal solve4153 solve4154
theorem solve4151 : AffineWireTree.Solves t4151 goal := AffineWireTree.combine t4151 l4151 goal solve4152 solve4155
theorem solve4150 : AffineWireTree.Solves t4150 goal := AffineWireTree.combine t4150 l4150 goal solve4151 solve4156
theorem solve4149 : AffineWireTree.Solves t4149 goal := N4149.conclusion
theorem solve4148 : AffineWireTree.Solves t4148 goal := AffineWireTree.combine t4148 l4148 goal solve4149 solve4150
theorem solve4147 : AffineWireTree.Solves t4147 goal := N4147.conclusion
theorem solve4146 : AffineWireTree.Solves t4146 goal := AffineWireTree.combine t4146 l4146 goal solve4147 solve4148
theorem solve4145 : AffineWireTree.Solves t4145 goal := N4145.conclusion
theorem solve4144 : AffineWireTree.Solves t4144 goal := N4144.conclusion
theorem solve4143 : AffineWireTree.Solves t4143 goal := AffineWireTree.combine t4143 l4143 goal solve4144 solve4145
theorem solve4142 : AffineWireTree.Solves t4142 goal := N4142.conclusion
theorem solve4141 : AffineWireTree.Solves t4141 goal := AffineWireTree.combine t4141 l4141 goal solve4142 solve4143
theorem solve4140 : AffineWireTree.Solves t4140 goal := N4140.conclusion
theorem solve4139 : AffineWireTree.Solves t4139 goal := N4139.conclusion
theorem solve4138 : AffineWireTree.Solves t4138 goal := N4138.conclusion
theorem solve4137 : AffineWireTree.Solves t4137 goal := AffineWireTree.combine t4137 l4137 goal solve4138 solve4139
theorem solve4136 : AffineWireTree.Solves t4136 goal := AffineWireTree.combine t4136 l4136 goal solve4137 solve4140
theorem solve4135 : AffineWireTree.Solves t4135 goal := AffineWireTree.combine t4135 l4135 goal solve4136 solve4141
theorem solve4134 : AffineWireTree.Solves t4134 goal := N4134.conclusion
theorem solve4133 : AffineWireTree.Solves t4133 goal := N4133.conclusion
theorem solve4132 : AffineWireTree.Solves t4132 goal := AffineWireTree.combine t4132 l4132 goal solve4133 solve4134
theorem solve4131 : AffineWireTree.Solves t4131 goal := N4131.conclusion
theorem solve4130 : AffineWireTree.Solves t4130 goal := AffineWireTree.combine t4130 l4130 goal solve4131 solve4132
theorem solve4129 : AffineWireTree.Solves t4129 goal := AffineWireTree.combine t4129 l4129 goal solve4130 solve4135
theorem solve4128 : AffineWireTree.Solves t4128 goal := AffineWireTree.combine t4128 l4128 goal solve4129 solve4146
theorem solve4127 : AffineWireTree.Solves t4127 goal := AffineWireTree.combine t4127 l4127 goal solve4128 solve4161
theorem solve4126 : AffineWireTree.Solves t4126 goal := N4126.conclusion
theorem solve4125 : AffineWireTree.Solves t4125 goal := N4125.conclusion
theorem solve4124 : AffineWireTree.Solves t4124 goal := AffineWireTree.combine t4124 l4124 goal solve4125 solve4126
theorem solve4123 : AffineWireTree.Solves t4123 goal := N4123.conclusion
theorem solve4122 : AffineWireTree.Solves t4122 goal := AffineWireTree.combine t4122 l4122 goal solve4123 solve4124
theorem solve4121 : AffineWireTree.Solves t4121 goal := N4121.conclusion
theorem solve4120 : AffineWireTree.Solves t4120 goal := AffineWireTree.combine t4120 l4120 goal solve4121 solve4122
theorem solve4119 : AffineWireTree.Solves t4119 goal := AffineWireTree.combine t4119 l4119 goal solve4120 solve4127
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
    have v3354 : Valid t3354 x := by
      refine push_valid 38 t1212 ⟨negLinear l1212, true⟩ x v1212 ?_
      change 0 < evalLinear (negLinear l1212) x
      rw [evalLinear_neg, e1212]
      exact neg_pos.mpr (hneg 5294 (by decide))
    have e3354 : evalLinear l3354 x = signedMass w 3667 := eval_mask w 3667 l3354 (by decide +kernel)
    have v3355 : Valid t3355 x := by
      refine push_valid 38 t3354 ⟨l3354, false⟩ x v3354 ?_
      change 0 ≤ evalLinear l3354 x
      rw [e3354]
      exact hpos 3667 (by decide)
    have e3355 : evalLinear l3355 x = signedMass w 6520 := eval_mask w 6520 l3355 (by decide +kernel)
    have v3356 : Valid t3356 x := by
      refine push_valid 38 t3355 ⟨l3355, false⟩ x v3355 ?_
      change 0 ≤ evalLinear l3355 x
      rw [e3355]
      exact hpos 6520 (by decide)
    have e3356 : evalLinear l3356 x = signedMass w 4412 := eval_mask w 4412 l3356 (by decide +kernel)
    have v3596 : Valid t3596 x := by
      refine push_valid 38 t3356 ⟨negLinear l3356, true⟩ x v3356 ?_
      change 0 < evalLinear (negLinear l3356) x
      rw [evalLinear_neg, e3356]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e3596 : evalLinear l3596 x = signedMass w 2643 := eval_mask w 2643 l3596 (by decide +kernel)
    have v3706 : Valid t3706 x := by
      refine push_valid 38 t3596 ⟨negLinear l3596, true⟩ x v3596 ?_
      change 0 < evalLinear (negLinear l3596) x
      rw [evalLinear_neg, e3596]
      exact neg_pos.mpr (hneg 2643 (by decide))
    have e3706 : evalLinear l3706 x = signedMass w 880 := eval_mask w 880 l3706 (by decide +kernel)
    have v3798 : Valid t3798 x := by
      refine push_valid 38 t3706 ⟨negLinear l3706, true⟩ x v3706 ?_
      change 0 < evalLinear (negLinear l3706) x
      rw [evalLinear_neg, e3706]
      exact neg_pos.mpr (hneg 880 (by decide))
    have e3798 : evalLinear l3798 x = signedMass w 3275 := eval_mask w 3275 l3798 (by decide +kernel)
    have v4116 : Valid t4116 x := by
      refine push_valid 38 t3798 ⟨negLinear l3798, true⟩ x v3798 ?_
      change 0 < evalLinear (negLinear l3798) x
      rw [evalLinear_neg, e3798]
      exact neg_pos.mpr (hneg 3275 (by decide))
    have e4116 : evalLinear l4116 x = signedMass w 3217 := eval_mask w 3217 l4116 (by decide +kernel)
    have v4117 : Valid t4117 x := by
      refine push_valid 38 t4116 ⟨l4116, false⟩ x v4116 ?_
      change 0 ≤ evalLinear l4116 x
      rw [e4116]
      exact hpos 3217 (by decide)
    have e4117 : evalLinear l4117 x = signedMass w 3207 := eval_mask w 3207 l4117 (by decide +kernel)
    have v4118 : Valid t4118 x := by
      refine push_valid 38 t4117 ⟨l4117, false⟩ x v4117 ?_
      change 0 ≤ evalLinear l4117 x
      rw [e4117]
      exact hpos 3207 (by decide)
    have e4118 : evalLinear l4118 x = signedMass w 2724 := eval_mask w 2724 l4118 (by decide +kernel)
    have v4119 : Valid t4119 x := by
      refine push_valid 38 t4118 ⟨l4118, false⟩ x v4118 ?_
      change 0 ≤ evalLinear l4118 x
      rw [e4118]
      exact hpos 2724 (by decide)
    exact solve4119 x (fun j => hw.nonneg _) (weights_mass w hw) v4119
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := W113Vega13.PhysicalCase.solution
