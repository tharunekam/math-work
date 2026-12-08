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
def t4202 := AffineClosure.negative t4118 l4118
def l4202 : Linear 13 := ![-1,1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t4203 := AffineClosure.positive t4202 l4202
def l4203 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t4204 := AffineClosure.positive t4203 l4203
def l4204 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4205 := AffineClosure.positive t4204 l4204
def l4205 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t4206 := AffineClosure.positive t4205 l4205
def t4207 := AffineClosure.negative t4205 l4205
def t4208 := AffineClosure.negative t4204 l4204
def t4209 := AffineClosure.negative t4203 l4203
def l4209 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t4210 := AffineClosure.positive t4209 l4209
def l4210 : Linear 13 := ![-1,-1,1,1,1,1,1,1,-1,1,-1,-1,1]
def t4211 := AffineClosure.positive t4210 l4210
def l4211 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4212 := AffineClosure.positive t4211 l4211
def l4212 : Linear 13 := ![1,1,-1,-1,1,-1,-1,-1,-1,-1,1,1,-1]
def t4213 := AffineClosure.positive t4212 l4212
def t4214 := AffineClosure.negative t4212 l4212
def l4214 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t4215 := AffineClosure.positive t4214 l4214
def t4216 := AffineClosure.negative t4214 l4214
def l4216 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t4217 := AffineClosure.positive t4216 l4216
def t4218 := AffineClosure.negative t4216 l4216
def t4219 := AffineClosure.negative t4211 l4211
def t4220 := AffineClosure.negative t4210 l4210
def t4221 := AffineClosure.negative t4209 l4209
def t4222 := AffineClosure.negative t4202 l4202
def l4222 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t4223 := AffineClosure.positive t4222 l4222
def l4223 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t4224 := AffineClosure.positive t4223 l4223
def t4225 := AffineClosure.negative t4223 l4223
def l4225 : Linear 13 := ![1,-1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t4226 := AffineClosure.positive t4225 l4225
def t4227 := AffineClosure.negative t4225 l4225
def t4228 := AffineClosure.negative t4222 l4222
def l4228 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t4229 := AffineClosure.positive t4228 l4228
def l4229 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t4230 := AffineClosure.positive t4229 l4229
def t4231 := AffineClosure.negative t4229 l4229
def l4231 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t4232 := AffineClosure.positive t4231 l4231
def t4233 := AffineClosure.negative t4231 l4231
def l4233 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t4234 := AffineClosure.positive t4233 l4233
def l4234 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t4235 := AffineClosure.positive t4234 l4234
def l4235 : Linear 13 := ![1,-1,-1,1,1,-1,-1,-1,1,-1,-1,1,-1]
def t4236 := AffineClosure.positive t4235 l4235
def l4236 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t4237 := AffineClosure.positive t4236 l4236
def t4238 := AffineClosure.negative t4236 l4236
def t4239 := AffineClosure.negative t4235 l4235
def l4239 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,-1,1,1]
def t4240 := AffineClosure.positive t4239 l4239
def l4240 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t4241 := AffineClosure.positive t4240 l4240
def t4242 := AffineClosure.negative t4240 l4240
def t4243 := AffineClosure.negative t4239 l4239
def t4244 := AffineClosure.negative t4234 l4234
def l4244 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t4245 := AffineClosure.positive t4244 l4244
def t4246 := AffineClosure.negative t4244 l4244
def t4247 := AffineClosure.negative t4233 l4233
def l4247 : Linear 13 := ![1,-1,-1,1,1,-1,-1,-1,1,-1,-1,1,-1]
def t4248 := AffineClosure.positive t4247 l4247
def l4248 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t4249 := AffineClosure.positive t4248 l4248
def t4250 := AffineClosure.negative t4248 l4248
def t4251 := AffineClosure.negative t4247 l4247
def l4251 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,1]
def t4252 := AffineClosure.positive t4251 l4251
def l4252 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4253 := AffineClosure.positive t4252 l4252
def t4254 := AffineClosure.negative t4252 l4252
def t4255 := AffineClosure.negative t4251 l4251
def t4256 := AffineClosure.negative t4228 l4228
def l4256 : Linear 13 := ![-1,1,1,1,1,-1,-1,-1,1,-1,1,1,-1]
def t4257 := AffineClosure.positive t4256 l4256
def l4257 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t4258 := AffineClosure.positive t4257 l4257
def t4259 := AffineClosure.negative t4257 l4257
def l4259 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t4260 := AffineClosure.positive t4259 l4259
def t4261 := AffineClosure.negative t4259 l4259
def t4262 := AffineClosure.negative t4256 l4256
end W113Vega13.C08

namespace W113Vega13.C08.N4206
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4206
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4206.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x12c619760d899d96cb8c,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,0x87cae9edd50b2caa566,0x110010000211,[.raw 2 0x35f7ff5 10 0x1350201390138013706]⟩,⟨2,0x6e2dc6d58cc03e3328,0x1201101110000,[.raw 2 0x1f5d5ff 12 0x1330130012f060135020304]⟩,⟨2,0x4efc2f5406c74d4dff6,0x110101020001,[.raw 2 0x35ddffd 12 0x13801370134060139020104]⟩,⟨2,0x2d1d6c183605b48d450,0x110001020011,[.raw 2 0x35fdff5 24 0x13a02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x95dbffaa118c8290ea,0x110101020011,[.raw 2 0x35ddff5 15 0x1e3a01293c240a210c1d550b013902]⟩,⟨2,0x9203604a0657416b2a0,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩,⟨2,0x15feca9285af827390e,0x101201010011,[.raw 2 0x377ddf5 8 0x12d020104013102]⟩,⟨2,0x42d260a20e9d051de3a,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xe16c0842c390fb6b200,0x120001010011,[.raw 2 0x37fddf5 8 0x13a020131020904]⟩,⟨2,0x169f8271ad48835c8c4,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1330203040135020604]⟩,⟨2,0x31022e58c8694923dc4,0x110011000211,[.raw 2 0x35f5ff5 10 0x1350206040133020304]⟩,⟨2,0x4e867d90042eb1874cc,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0xbcb836c4cbfbfae8da,0x210010001111,[.raw 2 0x3df7f55 12 0x13502030401330130012f06]⟩,⟨2,0x9ba0e6472a4d06706d0,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x5b9d54f308481f16160,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,0x1646ad4465711db3f42,0x110101000211,[.raw 2 0x35ddff5 8 0x138020104013902]⟩,⟨2,0x6dfce1be5e9942ffe7a,0x110101000201,[.raw 2 0x35ddffd 8 0x138020139020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4206.length) := [(0x6f3009924423592ba38,3,13),(0x15a514d73441a947f44,3,38),(0x270a08c9c5cd02487de,3,40),(0x29d22a50b4988d66df4,3,41),(0x274545f303d522f6878,3,43),(0xbb7514ad2ae19251fcc,13,35),(0x1bf3dc49c04e2b9606d0,14,35),(0xb7fcb8135abe7492ba4,14,56),(0x1ccf28aa1c3bbd8593fe,14,58),(0xcc6fc8bd7092d81e37c,16,35),(0x1dfa627e41347203c498,16,47),(0x4cb3a09e6f8e010d71c,16,56),(0x155161551cef86b8b8a2,16,58),(0x5a9149fa1d9e3282980,17,17),(0x685413564b795cfae14,17,35),(0x2b7254f0a9f25acd30c8,17,47),(0x179b0b32b439855a0dbc,17,55),(0x265937509230cc18dc8,18,18),(0xf561d78cbecf87a019c,18,22),(0xf664e8a559c7f6dc0bc,18,35),(0x32f49297b1d4be45cd4c,18,58),(0x151c13a9d8b9e377d1ac,19,35),(0x2adb8c79cd8799ff910,20,25),(0x45811ef23d4b56af3a,21,47),(0x1b2dc72e1bf8b297ae3c,21,48),(0x1cce580d58615161299c,22,47),(0xb6c263d8d276fb4d260,23,48),(0x33cd17ba80f566e4214,25,25),(0x1f2a7a94e9d60c80850,25,31),(0x6403e28497c7d5ac8b0,25,36),(0x1d521b071a7d49bb3696,25,52),(0x74b30b99e72a6e80424,25,54),(0x69dde10eea47c2007cc,28,45),(0x10f879c2aa909b68ed88,29,35),(0xdde663839a2e90e3b84,29,44),(0x31fa068fb360aafd39c,29,48),(0xdf32e4f8ccfe976d1d4,29,55),(0x89292e29c39ec67acd2,29,56),(0xe5f45a5f8f2ec80de4,30,30),(0x2c1a3860d0c49d8276b8,30,36),(0xb0a153725decf0947d4,30,39),(0x589de9f96ee310ef4a2,30,58),(0xdfe0b39a5f8c07cfe0,31,31),(0x20ff52f3c81ca7996ea,31,53),(0x51f41b88d9b96151494,32,58),(0x1b369cf975ce9b78f77c,33,58),(0x22a1119850362004308,37,56),(0x31719206fd5142bfa0,38,55),(0x1cfaac37379fb383180,38,56),(0x16e52a07d109be8742fb,39,49),(0x1330a8e880f2a4bce95d,39,52),(0x233300885d5c4fedd31,40,56),(0x2b31c6cd178f0902fce,40,58),(0x13d181b5ac839768ee0,41,58),(0x387eb50f2ac21788e,42,47),(0x18d80c9f8a0df20b19,42,55),(0x45808e02f4493ee6ca,42,56),(0x51587df2a402b25a49,42,58),(0x201ac2f183db4cbb6ad,43,45),(0x6d1dafa9d98de96ec9d,43,47),(0x517a73cd2e7a5449ac0,43,48),(0x3ce1d8299e75016a92a,43,52),(0x218446ed57f588f8eabc,45,45),(0x6049b70fc9438eed7a9,45,55),(0x13d5d85c9cb5e9142d8c,47,54),(0x32948a40b4719ab0cfa0,47,56),(0x3003402137fbc7e56859,48,48),(0x1f03888d3b7103df16c2,48,54),(0x1abc4ba13919737ded24,48,56),(0x2257e1c6d685f696287b,49,49),(0x105f8cbb03cf6bf065e0,50,50),(0xf770d884939010700d1,50,53),(0x52f37690904e5fb8381,52,54),(0x82dc9a297b733e2fdf0,53,53)]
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
theorem conclusion : AffineWireTree.Solves t4206 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4206

namespace W113Vega13.C08.N4207
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4207
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4207.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x4ff6b19,0x1001101111200,[.raw 2 0x1f5d57f 10 0x1390138013706013502]⟩,⟨2,0x180e295,0x110101020001,[.raw 2 0x35ddffd 12 0x13801370134060139020104]⟩,⟨2,0x68f1101,0x110201010001,[.raw 2 0x35fddfd 12 0x1380137013406013a020104]⟩,⟨2,0x9c6603a,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,0x40bb967,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x1ad7a,0x1001101111002,[.raw 2 0x1f5d57f 12 0x13a0136012d022308013502]⟩,⟨2,0x7126f89,0x110010000211,[.raw 2 0x35f7ff5 10 0x1350201390138013706]⟩,⟨2,0x74d8dea,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,0x392ba60,0x110020000111,[.raw 2 0x35fffd5 12 0x13502013a01370134020608]⟩,⟨2,0x238a10d,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x5a1a54b,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x5963e8f,0x1001010121110,[.raw 2 0x1f77757 12 0x13902010401380137013406]⟩,⟨2,0xd08fb8,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x83d7c5,0x1001010111200,[.raw 2 0x1f7757f 8 0x139020138020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4207.length) := [(0xd68a2,0,0),(0x1acb2d,0,1),(0x1acd69,0,2),(0x1ac7a5,0,3),(0x1aca42,0,4),(0x1ac7aa,0,5),(0x1ac96e,0,6),(0x1accac,0,7),(0x1ac53c,0,8),(0x1acd44,0,9),(0x1accb4,0,10),(0x1ac91e,0,11),(0x1acdd1,0,12),(0xd68c6,1,1),(0x1ac994,1,2),(0x1acee4,1,3),(0x1acbc7,1,4),(0x1acb18,1,5),(0x1acfc9,1,6),(0x1ac775,1,7),(0x1acd84,1,8),(0x1accf9,1,9),(0x1acb9d,1,10),(0x1ac873,1,11),(0x1acfe0,1,12),(0xd6791,2,2),(0x1ac7cc,2,3),(0x1ac9a1,2,4),(0x1aca0c,2,5),(0x1acc45,2,6),(0x1acc37,2,7),(0x1ac864,2,8),(0x1acc23,2,9),(0x1acafb,2,10),(0x1aca83,2,11),(0x1acbea,2,12),(0xd66eb,3,3),(0x1acebb,3,4),(0x1ace25,3,5),(0x1acd7d,3,6),(0x1ac607,3,7),(0x1ad0cb,3,8),(0x1ac947,3,9),(0x1ac97b,3,10),(0x1ace49,3,11),(0x1ac9ce,3,12),(0x3b075446,3,25),(0xb2ec032,3,32),(0x7e062d44,3,46),(0xcebade86,3,47),(0x5575ba3,3,51),(0x6c38f9a5,3,52),(0x6e741009,3,53),(0x52442543,3,54),(0xb68f30b,3,56),(0xd6623,4,4),(0x1acbd6,4,5),(0x1ac9fc,4,6),(0x1acc12,4,7),(0x1acc7c,4,8),(0x1acad4,4,9),(0x1ac9fc,4,10),(0x1ac81a,4,11),(0x1ad0bd,4,12),(0xd66b8,5,5),(0x1acb2e,5,6),(0x1acba2,5,7),(0x1ace75,5,8),(0x1ac96d,5,9),(0x1aca25,5,10),(0x1acbf7,5,11),(0x1acab4,5,12),(0xd6804,6,6),(0x1ac7e2,6,7),(0x1acd14,6,8),(0x1acde0,6,9),(0x1acb90,6,10),(0x1acbd2,6,11),(0x1acc13,6,12),(0x3f1a0a28,6,55),(0xd67ad,7,7),(0x1ac9f2,7,8),(0x1acae6,7,9),(0x1acabc,7,10),(0x1ac902,7,11),(0x1ac5a3,7,12),(0xd68a2,8,8),(0x1aca2b,8,9),(0x1ac9b1,8,10),(0x1acb61,8,11),(0x1acbd8,8,12),(0xd685c,9,9),(0x1acb9c,9,10),(0x1ac6de,9,11),(0x1acb57,9,12),(0xd66db,10,10),(0x1acf56,10,11),(0x1ac5d1,10,12),(0xd6a67,11,11),(0x1ac845,11,12),(0xd6ab6,12,12),(0x18eb2197d,12,35),(0x3b3e1e3,12,43),(0xe1a0036,22,52),(0x5bf9e,22,54),(0x1c7f8ff,23,35),(0x2c18c714,24,35),(0x21113ba6,25,46),(0x1fd6e0e,25,51),(0x6dc7c9c,25,55),(0x2ba58d,29,43),(0x81f8ed4,29,47),(0xde8759,32,48),(0xbea3f8a,32,55),(0x96e2390,32,58),(0x1be00a0,34,43),(0x295ff82f,34,54),(0x6642d4b,35,36),(0x440ca90,35,43),(0x73c8c1a,35,45),(0x4db65985,35,47),(0x1a1c414c,35,50),(0x34c66b9d,35,51),(0x50f26ba8,35,52),(0x142884b2,35,54),(0x224b9502,35,56),(0x7660cb87,35,58),(0x2343e24,38,55),(0x2a97f3b,39,55),(0x8b47ba,43,45),(0x6ad25c7,43,47),(0x6fa33ab,43,48),(20626,43,56),(0x22ecb5a4,45,46),(0x6ba4de9,45,54),(0x393307e,46,47),(0x1d1d2712,46,48),(0x632395a,46,56),(0x1e59c190,47,51),(0xa18bc36,47,53),(0x29f310fe,47,56),(0xcd0de6d,48,54),(0x9feb4a4,49,55),(0x29e8967d,51,55),(0x209e657c,52,55),(0x6bc9d813,52,56),(0xb096ae1,53,54),(0x25f541c3,53,55),(0x2b2aacc,53,56),(0x3007b2a1,54,58),(0x1ad1a175,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xb37b4e4,![2,-1,-1,0,3,-2,-4,3,0,-1,-1,-4,2]),(0x987745a,![1,-3,-3,0,3,-2,4,-4,3,3,-1,-1,1]),(0x106e0e8,![1,0,0,1,1,-1,-1,-2,-1,-2,0,3,4]),(0x14eb3a,![10,0,0,8,6,-6,-10,-24,-8,-21,1,26,40]),(0xa56dc,![9,-9,-18,9,-16,4,28,-21,4,-10,40,5,-15]),(87921,![5,8,-18,-33,40,14,-14,-30,16,-19,-15,20,-39]),(0x7cb975f,![2,-1,-1,-1,2,0,-2,-4,0,0,1,1,0]),(0x55948,![28,4,1,-20,0,-22,5,8,-22,40,1,-30,7]),(0x7c6c8,![11,28,7,16,-31,-8,37,-24,-8,1,40,16,-6]),(0x926c8,![2,1,-40,4,16,5,-10,-11,11,-10,15,20,-38]),(0xc6cf4c,![1,-1,0,0,3,1,-4,-2,-1,-2,-1,0,3]),(0x5c91d,![31,-7,-19,-40,23,-16,-5,16,-19,31,-22,-19,-10]),(0x1aa491e,![2,-1,-2,0,2,2,-1,-3,2,-4,1,0,-2]),(0x2ec93,![17,-10,-22,-1,19,17,-12,-27,19,-40,14,-3,-19]),(0x755e8,![17,-4,1,-7,6,-15,20,-40,-16,8,-1,39,15]),(77545,![40,18,-3,-28,28,-12,-22,5,-20,-3,-20,-33,34]),(0xc15f4,![24,-40,16,-34,-18,-12,-23,28,-36,-8,18,19,-36])]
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
theorem conclusion : AffineWireTree.Solves t4207 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4207

namespace W113Vega13.C08.N4208
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4208
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4208.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x199f4,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x2e5e4,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,45632,0x110011000211,[.raw 2 0x35f5ff5 10 0x1350206040133020304]⟩,⟨2,0x1a8ee,0x110011001211,[.raw 2 0x35f5f75 10 0x1350206020306013302]⟩,⟨2,41226,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,86976,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,15650,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013502]⟩,⟨2,0x3334d,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,20447,0x110101001012,[.raw 2 0x35ddf77 23 0x1390203040d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,69106,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,22260,0x1001010110102,[.raw 2 0x1f775df 23 0xd2b072a012602ac230a1a78183c0e02c50f0139020304]⟩,⟨2,23043,0x1001010111102,[.raw 2 0x1f7755f 29 0x534012b1e23041f021a0c180217061602120411060e0a032819013902]⟩,⟨2,62264,0x1001210111100,[.raw 2 0x1f7755f 26 0x12a01290128032614210a1f1e1a66180a140a13029815013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4208.length) := [(3245,0,0),(6322,0,1),(6770,0,2),(6695,0,3),(6671,0,4),(6795,0,5),(6671,0,6),(6513,0,7),(6897,0,8),(6428,0,9),(6801,0,10),(6924,0,11),(6387,0,12),(2790,1,1),(5990,1,2),(6670,1,3),(6747,1,4),(7060,1,5),(6769,1,6),(6879,1,7),(6988,1,8),(7426,1,9),(7453,1,10),(6214,1,11),(5389,1,12),(0x98eab,1,56),(2727,2,2),(6649,2,3),(6564,2,4),(6720,2,5),(6888,2,6),(7681,2,7),(6713,2,8),(7854,2,9),(7823,2,10),(5473,2,11),(5333,2,12),(3325,3,3),(6715,3,4),(6687,3,5),(6689,3,6),(6697,3,7),(6624,3,8),(6733,3,9),(6666,3,10),(6662,3,11),(6698,3,12),(0x28d4f,3,14),(0x8aba9,3,30),(0x34bdb,3,32),(28375,3,35),(0x57942e,3,47),(0x131c3a,3,49),(6846,3,50),(0x13ed42,3,52),(0x6a6e5,3,53),(0x2884e9,3,54),(3271,4,4),(6543,4,5),(6674,4,6),(6864,4,7),(6642,4,8),(7057,4,9),(6955,4,10),(6530,4,11),(6456,4,12),(3278,5,5),(6720,5,6),(6788,5,7),(6578,5,8),(6607,5,9),(6587,5,10),(6652,5,11),(6982,5,12),(40451,6,6),(6584,6,7),(6701,6,8),(6355,6,9),(6475,6,10),(6864,6,11),(6960,6,12),(0x38287,6,48),(2985,7,7),(6812,7,8),(5185,7,9),(5718,7,10),(7687,7,11),(7742,7,12),(3267,8,8),(6635,8,9),(6568,8,10),(6638,8,11),(7016,8,12),(3074,9,9),(5567,9,10),(8120,9,11),(7727,9,12),(0x13b632,9,55),(2740,10,10),(7790,10,11),(8070,10,12),(2662,11,11),(5437,11,12),(2468,12,12),(18375,12,53),(0x246a92,12,54),(0x4e3ab,13,57),(0xcc505,14,35),(93786,14,52),(0xdee3e,16,35),(0xbaadc,17,35),(73644,18,54),(48044,18,57),(39215,19,57),(0x258f1,22,25),(0x2d09e,22,53),(0x51155,23,35),(0x367bb,24,39),(14656,24,53),(0x326c8,25,39),(7765,25,43),(0x47f00,25,46),(0x35026,25,48),(0x418a0,30,35),(0xe7e1b,30,57),(82751,31,57),(0x23ebc,32,57),(0x19c5d,34,43),(47221,35,38),(14223,35,40),(0x2163d8,35,47),(0x154f80,35,54),(0x6f8ad,35,55),(6255,36,57),(0x80c5b,39,39),(0x27ec8,39,49),(5737,39,56),(520,42,57),(30289,43,44),(33699,43,47),(98452,43,48),(34578,43,52),(3444,43,53),(15685,43,57),(0x468ef,44,55),(0x34d84,45,46),(0xe71b4,45,54),(0x249ae,45,55),(0x9207e,46,46),(59578,46,47),(0x826f8,46,48),(0x240888,47,51),(0x11bf04,47,53),(0x57067,47,54),(0xbd223,47,57),(0x145b92,49,53),(0x49ccc,49,54),(0x25d0f,51,54),(0x894bd,51,55),(0x5d11f,52,55),(0x28072,52,57),(30897,53,56),(0x18810,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2429,![0,2,3,0,1,0,-1,-3,0,-3,-3,4,4]),(288,![0,23,34,0,6,-3,-6,-29,-3,-33,-34,35,40]),(1656,![3,-12,-1,0,-9,5,8,28,5,-40,1,-12,9]),(638,![24,40,-4,0,-10,-17,2,22,-17,14,-2,-19,23]),(23609,![2,-3,-3,0,2,-1,0,-2,-1,0,1,0,4])]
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
theorem conclusion : AffineWireTree.Solves t4208 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4208

namespace W113Vega13.C08.N4213
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4213
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4213.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x259119cf03a0482afbbe,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,0x6e2ca5801ed2093257c,0x110021000111,[.raw 2 0x35fdfd5 12 0x13502060401380131012d06]⟩,⟨2,0x1c8c0207af49f19b77fa,0x2100101111000,[.raw 2 0x37dd57f 6 0x12f02013902]⟩,⟨2,0x16f7d40fd921b4420e6,0x100101111002,[.raw 2 0x37dd57f 12 0x12d02240223020308013902]⟩,⟨2,0x3570c56c391127aef7a,0x120101111000,[.raw 2 0x37dd57f 12 0x13c0131012c020608013902]⟩,⟨2,0x16f5582c8fd84e73da0e,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1330203040135020604]⟩,⟨2,0x4789d533a16635ca3e,0x1001101111200,[.raw 2 0x1f5d57f 10 0x1330206020306013502]⟩,⟨2,0xa788c40d02ec50d8ed0,0x110101020001,[.raw 2 0x35ddffd 14 0x13c0131012d0206080138020204]⟩,⟨2,0x101ac967ff0b397060f6,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩,⟨2,0x1980f9bff4f2e46f0694,0x110010000211,[.raw 2 0x35f7ff5 10 0x1350201330206020306]⟩,⟨2,0x1f6fb32e4446995ff3c,0x110011000211,[.raw 2 0x35f5ff5 10 0x1350206040133020304]⟩,⟨2,0x25fad20a44635bc3262,0x110101021001,[.raw 2 0x35ddf7d 20 0x13c0131012d020602030a013801350133020608]⟩,⟨2,0x173d41a23d4ae51a2c6,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩,⟨2,0x633a645bbad96346f52,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x130ac90486d9c720f598,0x101201010011,[.raw 2 0x377ddf5 8 0x12d020104013102]⟩,⟨2,0x63b827be2f8098a5cda,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,0x9768f373f258285c5ec,0x1001010120011,[.raw 2 0x1f777f5 11 0x1938012b012a1907013b02]⟩,⟨2,0x82cf8461a567e8b560a,0x110100020011,[.raw 2 0x35dfff5 19 0x283c142d012b28240a1d08140a10410f013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4213.length) := [(0x5d361c931103db1534ec,3,14),(0x74c3f1e393b64ba23390,3,16),(0x233f2eb098ca15815574,3,18),(0x11d2911088480a3f844,3,42),(0x6387928753031d5a72ec,3,47),(0x602725c3790dcc205f30,6,14),(0x2d85830c894602993874,6,20),(0x9ae33d01b14b877a010c,6,27),(0xd603053ad217a18fe40,14,35),(0xdc0f30154cbac1d5c42,14,60),(0xe8070abe0a2cce41132,16,55),(0x32a425dd4375c3e36510,17,47),(0x3d2fd3f4ac1639334dbc,17,55),(0x7eb2bd8c4aeff0d9fc,17,60),(0xa7eacbbbeb69b78b4fda,18,60),(0x5448585b7ca9171af4a4,20,35),(0x478c5f2118be21f94f60,20,55),(0x22f20576ec2b2a29c4a8,22,48),(0x6ea66e16477e905679e0,22,56),(0x16fb1cace8809e9393dc,22,60),(0x544d6e5262eaf064de80,23,45),(0xbcd44ae96633891e116,24,55),(0x788a144d6bf6847d058,25,25),(0x4f91e8a6c8d1661258ec,25,36),(0x2770aec2623b0f8f84fe,27,60),(0x33ac996dd9477c13f1c6,28,45),(0x425bb63237fa5097ec4,28,54),(0x5250876f5afc7386a1a,28,60),(0x6fa5f04c7cc274f6d960,30,36),(0xe4f01bf46d0aa6ba0d2,30,55),(0x12a5f75779cb1c8f5318,31,31),(0x57b559b70f1134416d7a,31,47),(0x4845693b6b81602cc7f0,31,56),(0x3deeccf960cd06a8b66,31,60),(0x4830f666a52c4105f3dc,32,49),(0x3c844df5e96c1f8fa60,32,54),(0x1c66c80ec66ebf6a74d2,33,47),(0x66a71384d147c05b0354,33,60),(0x1338c23dd299a74f7cac,35,37),(0x5e0c99f72699c66d8a,35,38),(0x6c63f3d3c97ad7eff3c,35,40),(0x9cee69ef676fbeadfeb0,35,45),(0xb395cab5ca6b7275b904,35,47),(0x2fd4ad8b545a645c225e,35,54),(0x1090805f5c903babb96a,36,39),(0x8e24f548176f5b2f67c3,39,39),(0x6dc2dd5f7bcc923990de,39,45),(0xbb92800885f6bc051dc3,39,48),(0x7f3788aefbc00ea3307d,39,52),(0xa4d77253a0cfeac3c7e,39,55),(0x2648c6bbc6775f1b3cb,39,56),(0x35b67db7598c58e2e75,40,54),(0x476d6fad631c6874c89,42,60),(0x2822bb204c260ee5451,43,47),(0xb7e0f8c2d7187b463d3,43,48),(0xf709fb24607a23130af,43,49),(0x62b49c0d229678f996,43,52),(0x4757527d548ec20490e,43,54),(0x1284d481ca5e39e73435,43,56),(0x5f97b77051f68376b54d,44,45),(0x80bbbf42839be73b705f,44,55),(0x33a4c1b68a3a528ea64,45,60),(0x2baca1419598752b8c3a,47,47),(0x58109fd40f4c1455c3bd,47,55),(0x805b239412208b1e182d,48,54),(0xcc5c2ad34ebf2c3bb05d,49,49),(0x1523de8d037491f6107d,51,51),(0x141e02b6c4ed2ac3e9ad,51,55),(0xc3c3da592eb3ffcde42d,51,56),(0xc93055b968f2d5a6f1af,51,59),(0x7569b578733cde64b22,52,54),(0x284f6514175e10fa78d9,55,56),(0x3787f4dd08914287d247,57,57),(0x2ca3b45719752bf835e1,59,59)]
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
theorem conclusion : AffineWireTree.Solves t4213 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4213

namespace W113Vega13.C08.N4215
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4215
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4215.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2cf0aac,0x1001101111200,[.raw 2 0x1f5d57f 10 0x1330206020306013502]⟩,⟨2,0x1f8cce3,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1330203040135020604]⟩,⟨2,0x302f03c,0x1201101111000,[.raw 2 0x1f5d57f 10 0x13d013c012e06013502]⟩,⟨2,0x8971cf7,0x1200100111100,[.raw 2 0x1fdf55f 8 0x13d020204013002]⟩,⟨2,0x9c7a299,0x110101021100,[.raw 2 0x35ddf5f 11 0x13b021938012b012a1907]⟩,⟨2,0x45f5c2c,0x1101201010001,[.raw 2 0x177ddfd 10 0x139012f012d06012702]⟩,⟨2,0x5c9f57f,0x1101001210001,[.raw 2 0x177ddfd 12 0x139012f012d022308012702]⟩,⟨2,0x1f6517f,0x210010000111,[.raw 2 0x3df7fd5 10 0x13502013d013c012e06]⟩,⟨2,0xfae52f,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1390135012f06012c02]⟩,⟨2,0x5278eeb,0x110020000111,[.raw 2 0x35fffd5 10 0x13502013c0137013406]⟩,⟨2,0x9254105,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩,⟨2,0x2d9dbc9,0x110010000211,[.raw 2 0x35f7ff5 10 0x1350201330206020306]⟩,⟨2,0xb7534b,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x19a1ffa,0x1001010120011,[.raw 2 0x1f777f5 11 0x1938012b012a1907013b02]⟩,⟨2,0xde9b4f,0x1010210101100,[.raw 2 0x1df775f 8 0x13102012d020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4215.length) := [(0xd5bcf,0,0),(0x1ab266,0,1),(0x1ab57b,0,2),(0x1ab594,0,3),(0x1ab7d9,0,4),(0x1ab4bc,0,5),(0x1ab0a5,0,6),(0x1ab57f,0,7),(0x1ab319,0,8),(0x1ab520,0,9),(0x1ab304,0,10),(0x1ab124,0,11),(0x1ab747,0,12),(0xd5a37,1,1),(0x1ab44b,1,2),(0x1ab3f6,1,3),(0x1ab4ff,1,4),(0x1ab5bf,1,5),(0x1aba3b,1,6),(0x1ab42f,1,7),(0x1ab71e,1,8),(0x1ab67c,1,9),(0x1ab53a,1,10),(0x1ab4e6,1,11),(0x1ab209,1,12),(0xd5a9f,2,2),(0x1ab614,2,3),(0x1ab2be,2,4),(0x1ab50a,2,5),(0x1ab73b,2,6),(0x1ab150,2,7),(0x1ab12f,2,8),(0x1ab4f1,2,9),(0x1ab575,2,10),(0x1aba8b,2,11),(0x1ab95c,2,12),(0x269674c7,2,54),(0xd5a7b,3,3),(0x1ab5d5,3,4),(0x1ab4e9,3,5),(0x1ab3f0,3,6),(0x1ab45d,3,7),(0x1ab35d,3,8),(0x1ab4dc,3,9),(0x1ab45f,3,10),(0x1ab3eb,3,11),(0x1ab73b,3,12),(0x31bc727,3,25),(0x5a5d0ff8,3,35),(0xd0def79,3,45),(0x622397c,3,46),(0xab5d0d7c,3,48),(0x4fc5cc88,3,51),(0x48e56c8a,3,52),(0x4bd633ba,3,57),(0x2cc594e7,3,61),(0xd5a58,4,4),(0x1ab4a7,4,5),(0x1ab24c,4,6),(0x1ab552,4,7),(0x1ab3c0,4,8),(0x1ab419,4,9),(0x1ab3bd,4,10),(0x1ab66d,4,11),(0x1ab5c0,4,12),(0xd5a24,5,5),(0x1ab380,5,6),(0x1ab5b6,5,7),(0x1ab61d,5,8),(0x1ab41b,5,9),(0x1ab5f5,5,10),(0x1ab4c4,5,11),(0x1ab2b0,5,12),(0xd5a76,6,6),(0x1ab707,6,7),(0x1ab8e6,6,8),(0x1ab2f3,6,9),(0x1ab845,6,10),(0x1ab545,6,11),(0x1ab0f1,6,12),(0x3f0d9011,6,29),(0x462bad11,6,48),(0xd5aa5,7,7),(0x1ab6bf,7,8),(0x1ab5f5,7,9),(0x1ab40b,7,10),(0x1ab57d,7,11),(0x1ab0b6,7,12),(0xd5cba,8,8),(0x1ab586,8,9),(0x1ab4ac,8,10),(0x1ab533,8,11),(0x1aaec9,8,12),(0xd59da,9,9),(0x1ab578,9,10),(0x1ab53c,9,11),(0x1ab403,9,12),(0x4d2acc7d,9,54),(0xd5a80,10,10),(0x1ab592,10,11),(0x1ab6bf,10,12),(0xd57c1,11,11),(0x1ab79f,11,12),(0xd5d53,12,12),(0xecc2560,17,61),(0x67fe57b,20,35),(0x39de6c4,21,54),(0x70b4d19,22,54),(0x14fc1f24,22,56),(0xaa7729,22,59),(0xf4a5506,22,61),(0x1f32bca,24,54),(0xcab8e95,25,56),(0x156bdeb,31,48),(0x5c90070,31,52),(0xcc1cec5,31,54),(0x201bed08,31,61),(0x17f7a4f,32,54),(0x26d3838,33,61),(0x7b9f0ec0,35,36),(0x64e98300,35,45),(0xffd7a5,35,48),(0xbe69a3d,35,52),(0x1a107334,35,56),(0x8a798b9,35,57),(0x5d0801b,35,59),(0x5e2a721d,35,61),(0xe5ee15f,36,52),(0x32deac30,36,56),(0x164f4dd0,36,59),(0x1b57f896,39,39),(0x8ae024d,39,49),(0x13c73e41,39,54),(0x296c0737,39,59),(0x223e44e,43,45),(0x9023242,43,48),(0x85d355,43,49),(0x2b0acf,43,52),(0x370f2ae,43,54),(0x4791b8,43,56),(0x21f7d63,43,57),(0x1a20036,43,60),(0xb118bc2,43,61),(0x14344904,45,45),(0xe13ec7,45,46),(0x38f2c2ba,45,48),(0x3da0a6d9,45,55),(0x8eb05b,45,61),(0x1533b7b5,48,55),(0xcea6350,49,59),(0x17066e4b,51,61),(0x1b1e67a7,53,53),(0x5f20e0c,54,58),(0x3879986,54,59),(0x3aec653,54,60),(0x2f82519e,55,56),(0x559b36e9,55,61),(0xedb53b4,56,60),(0x2b2044d,60,61),(0x1ba6c601,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x30815,![8,34,-21,1,-10,-17,-9,37,22,-18,-40,13,-12]),(14310,![20,-1,-31,3,-6,7,7,-23,-15,8,-2,40,-5]),(0x1ab65,![38,-22,-12,4,21,5,-40,6,-24,1,-28,-23,28]),(0x1a00e7,![1,-8,29,10,-2,-9,-7,-22,-30,-4,9,16,40]),(0xaa0cd,![26,14,-40,4,-25,11,-3,16,-8,-13,-33,30,28]),(0x45e89,![2,19,12,-3,1,-5,-40,19,2,-14,-2,-21,8]),(0x24ac6c,![7,-22,-5,-10,23,20,9,1,-9,18,-29,-40,27])]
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
theorem conclusion : AffineWireTree.Solves t4215 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4215

namespace W113Vega13.C08.N4217
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4217
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4217.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2232cacee4bfcde15ad3a,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x1ef94a88ae8e3a20a606,0x100101111002,[.raw 2 0x37dd57f 12 0x12d02240223020308013902]⟩,⟨2,0x27f47b139285523bf0032,0x1101001010021,[.raw 2 0x177ddfd 6 0x13e02012702]⟩,⟨2,0x1785bc77f7b7691725e0,0x2101001010011,[.raw 2 0x377ddf5 6 0x13e02013102]⟩,⟨2,0xbb1932c23c1d941a776a,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x13e0201350131012c06]⟩,⟨2,0x3c1f0debc868db5ffa3c,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013902]⟩,⟨2,0x2e9e081f2d8496e3a82ba,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,0x10cc2ec773aa7127b83e8,0x110020000111,[.raw 2 0x35fffd5 10 0x13502013c0137013406]⟩,⟨2,0xc50ead365236b0a0e728,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩,⟨2,0x1aca3bffbef2d29eb623e,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,0x8ee4af4f946da10c6a44,0x110101021100,[.raw 2 0x35ddf5f 11 0x13b021938012b012a1907]⟩,⟨2,0x35abccf072e2f8fefac2,0x1010010101112,[.raw 2 0x1df7757 12 0x13902240223020308012d02]⟩,⟨2,0xacaef81809e693e8ba8,0x1010210101100,[.raw 2 0x1df775f 10 0x1310201370135012d06]⟩,⟨2,0x833cf66accda420319c8,0x1001010120011,[.raw 2 0x1f777f5 11 0x1938012b012a1907013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4217.length) := [(0x1602f7c66553dfc107144,3,25),(0x28587ada8cf14dc9498d4,3,29),(0x1c0fd66c71d11c95c7c0,3,32),(0xa9d59a19f5c24cc3d6a,3,43),(0x499c23e5dba01afe265a,14,54),(0x6e001609ca5db1c6cb614,17,35),(0x3030afca9f862cc94984e,17,54),(0x195fb982d9e4dfdb48830,18,35),(0x17177b2c2b86c0751e24,18,43),(0x6d91f5d65402399c7fc,20,43),(0x61355d491c11b3a92b198,20,54),(0x15477f217903ca6f9346e,21,56),(0x2b8b9a1f608d99301b44,22,52),(0x769a565998b9d1c4de040,22,54),(0x42bb5a5410253e702089c,22,56),(0xc27e657623f1a3dfecda,23,55),(0x503830970cabae0c498a,24,54),(0xb2e08a11172aab6e2208,24,61),(0x3a6b03891377d937e03c,25,25),(0x143cb4aefb58caf6b7010,25,56),(0x25e05598e38342ca14880,29,35),(0x2300bff3d2908308ab96c,29,45),(0x5247579960139d8bc8524,29,47),(0xa37fd2f7c0d25383f99e,29,54),(0x45abdd2c45728cc9905c0,29,61),(0x14dd349cee914bee01b08,31,36),(0x6dcb2e06ee8c149423c80,31,48),(0x1e921c3741e1687a3985a,31,52),(0x183f463cf3f95e37c99b6,32,59),(0x590d852391c18ae643034,33,47),(0x1bd8115d9aab98c038ac,33,52),(0x947c0b003c3e59ee0a26,35,40),(0x2af197fe832d235b3c532,35,45),(0x9a22a135a0d0a127074fe,35,59),(0x68dd208a469cc0e25581c,35,62),(0x57c23274ba5d3f2fa153a,36,39),(0x28c5b1d147ab144a6753a,36,48),(0xca8b3deb07ae2825176b0,36,56),(0x32f3dc0a24a50c100c47,38,61),(0x364daaba3c543cdaeb448,39,48),(0x221c9d64f7d00dd5f80,40,43),(0xd9ba54cc23dc09ca2f10,43,45),(0x2e308a3ee9d69e66451b8,43,47),(0x132016c38e37e754c4ab3,43,48),(0x1f10a7d65745295ebc94,43,49),(0x970fc47a495826843c5a,43,52),(0x5f78583512c23139c96e,43,56),(0x1d53050035f9779461255,43,57),(0x7df0c931658dc93ae3edf,44,45),(0x4f0dec001ad68515ebf4e,45,48),(0xe7c85b5f549dd0c85e5c8,45,54),(0x73ec8999b3dd95f47bc6a,45,55),(0x9d8515149d8dd1cbbdaeb,45,61),(0x35a932146b069d4443427,47,53),(0x122e6a83a432102a936d1,47,62),(0x93f8e2887569067274e1,48,48),(0x4a4599f7642d1dc65398f,49,51),(0x6867b98f08a265e0d520,50,54),(0x81d65ed34fa4951950ff,51,51),(0x94aea5ec856650c88a09a,51,57),(0x33577d4aeb23479ccebc2,52,53),(0x5a199205b6588c63c7eb1,52,54),(0x8579b233427bdc68eb98c,52,61),(0x146e556c698171f6a1459,52,62),(0x97837721a0c284d71cbec,53,53),(0x2bd1d99ca2f17ae8bd13,53,54),(0x3a642c31ef49bfb158d0d,54,57),(0x116d3a1833163bd78066,54,62),(0x6dc949d961b784fbd473f,56,57),(0x5e9d333cb80ce6e338d97,56,61),(0x6223b95009d7941556495,57,59),(0x5390b17d274772aec4b1a,57,61),(0x5b130ff9a876716a4f9d,58,62),(0x431f576b1df1e7bb5687e,59,59),(0x8efefda350c14861a821,59,61),(0x6fd99a53d7a6cfb970d07,59,62),(0xbabea4804c41ce610f9fe,61,61),(0x914b211f5d4e4b8ac5992,62,62)]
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
theorem conclusion : AffineWireTree.Solves t4217 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4217

namespace W113Vega13.C08.N4218
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4218
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4218.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,67260,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013502]⟩,⟨2,25920,0x1100100111200,[.raw 2 0x17df57f 12 0x1350133012f020308013d02]⟩,⟨2,37304,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,12112,0x1101201010011,[.raw 2 0x177ddf5 12 0x1370135012d020c08013e02]⟩,⟨2,11959,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1330203040135020604]⟩,⟨2,34378,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,78266,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,33163,0x101201010001,[.raw 2 0x377ddfd 10 0x12d0201370135013106]⟩,⟨2,25164,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013e02]⟩,⟨2,0x1cda6,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,62006,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩,⟨2,0x1bb2c,0x110010000211,[.raw 2 0x35f7ff5 10 0x1350201330206020306]⟩,⟨2,25456,0x2100101111000,[.raw 2 0x37dd57f 6 0x12f02013902]⟩,⟨2,54479,0x10210101100,[.raw 2 0x3df775f 12 0x13e0201370135012d020c08]⟩,⟨2,28813,0x1010210101100,[.raw 2 0x1df775f 10 0x1310201370135012d06]⟩,⟨2,0x1888c,0x1101021010011,[.raw 2 0x177ddf5 31 0xa3b5f381e352d2f462d012b32240221061f0c1902182c0e020d731b013e02]⟩,⟨2,41706,0x110101021100,[.raw 2 0x35ddf5f 11 0x13b021938012b012a1907]⟩,⟨2,97289,0x1001010120011,[.raw 2 0x1f777f5 11 0x1938012b012a1907013b02]⟩,⟨2,32600,0x210010001111,[.raw 2 0x3df7f55 12 0x13502030401330130012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4218.length) := [(989,0,0),(2144,0,1),(2642,0,2),(2288,0,3),(2275,0,4),(2146,0,5),(2268,0,6),(1975,0,7),(2050,0,8),(2390,0,9),(2461,0,10),(2324,0,11),(2670,0,12),(1090,1,1),(2452,1,2),(2218,1,3),(2315,1,4),(2134,1,5),(2254,1,6),(2039,1,7),(1989,1,8),(2397,1,9),(2347,1,10),(2318,1,11),(2536,1,12),(0xd7a23,1,36),(0x1175fd,1,47),(769,2,2),(2167,2,3),(2011,2,4),(2450,2,5),(2134,2,6),(2735,2,7),(2698,2,8),(1928,2,9),(1839,2,10),(1980,2,11),(1520,2,12),(1130,3,3),(2277,3,4),(2199,3,5),(2226,3,6),(2210,3,7),(2259,3,8),(2165,3,9),(2179,3,10),(2228,3,11),(2121,3,12),(0x598c9,3,29),(0x9c1db,3,36),(0x1390f7,3,47),(0xa5199,3,51),(0x116630,3,52),(0x5b723,3,54),(1010,4,4),(2325,4,5),(2263,4,6),(2428,4,7),(2547,4,8),(2137,4,9),(2110,4,10),(2179,4,11),(1957,4,12),(1049,5,5),(2252,5,6),(2083,5,7),(2010,5,8),(2310,5,9),(2353,5,10),(2310,5,11),(2436,5,12),(1111,6,6),(2265,6,7),(2218,6,8),(2232,6,9),(2169,6,10),(2222,6,11),(2144,6,12),(935,7,7),(1805,7,8),(2453,7,9),(2502,7,10),(2307,7,11),(2829,7,12),(906,8,8),(2394,8,9),(2445,8,10),(2304,8,11),(2718,8,12),(1080,9,9),(2075,9,10),(2154,9,11),(1988,9,12),(0xc39bd,9,54),(1007,10,10),(2101,10,11),(1817,10,12),(1153,11,11),(2022,11,12),(766,12,12),(0x28e25,12,43),(0x239cbf,12,55),(40081,14,54),(2423,14,55),(17429,17,54),(18958,20,43),(15863,20,55),(0x2464d,21,56),(0x30d65,22,54),(0x9a367,22,56),(9248,22,59),(39611,24,54),(0x27105,25,53),(0x50a33,25,56),(46,25,57),(33979,25,59),(95811,29,47),(0x31da0,29,55),(0x426ac,29,61),(0x48dc7,31,53),(82369,31,56),(0x168cfc,35,36),(0x1b2aaf,35,45),(0x176b3a,35,47),(0x84a3b,35,56),(0x17266a,35,57),(0x853a5,35,59),(990,36,43),(48065,36,46),(0x22455,36,55),(98155,36,59),(4543,42,59),(62410,43,45),(55009,43,47),(54881,43,48),(4480,43,49),(43288,43,52),(10401,43,56),(0xe8cef,45,46),(0x6834d,45,54),(0xc417b,45,55),(0x8e3be,46,47),(0x8147a,47,55),(90251,48,54),(0x12948b,48,61),(0x70c03,50,54),(12862,50,56),(0x32d94,51,55),(0x4e633,52,54),(0x520e5,53,53),(0xb2b3d,53,54),(0x4a788,53,56),(0x44942,54,62),(0x6b070,55,55),(0x92d20,55,59),(0x339e1,56,60),(9201,56,61),(14101,57,61),(0x4866c,59,62),(0x89488,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(29896,![2,2,-4,0,-2,1,0,3,3,-2,-2,-1,-4]),(881,![20,15,-39,-3,-17,14,-3,30,29,-15,-21,-10,-40]),(2951,![2,4,-13,7,5,-4,1,-17,-2,-2,-4,40,-9])]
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
theorem conclusion : AffineWireTree.Solves t4218 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4218

namespace W113Vega13.C08.N4219
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4219
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4219.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,94434,0x110010000211,[.raw 2 0x35f7ff5 10 0x1350201330206020306]⟩,⟨2,93213,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,6981,0x110010000112,[.raw 2 0x35f7fd7 21 0x13502013b013601330131022d0223020604030211]⟩,⟨2,10740,0x110020000111,[.raw 2 0x35fffd5 12 0x1350201380131012d020608]⟩,⟨2,58697,0x110010001211,[.raw 2 0x35f7f75 10 0x1350203040133020604]⟩,⟨2,0x215d9,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x1d947,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,32225,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩,⟨2,0x2236d,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,20546,0x101201010011,[.raw 2 0x377ddf5 8 0x12d020104013102]⟩,⟨2,26006,0x110011000211,[.raw 2 0x35f5ff5 10 0x1350206040133020304]⟩,⟨2,80175,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,9784,0x1001101111002,[.raw 2 0x1f5d57f 21 0x13b013601330131022d0223020604030211013502]⟩,⟨2,0x20b00,0x1001010100012,[.raw 2 0x1f777f7 34 0x13b0202933102932d0c2b012801260182216e200a1f0a160a116e0e03f40304d819]⟩,⟨2,35347,0x1001010200011,[.raw 2 0x1f77ff5 26 0x13b02012a0229012802261e2166200a1e141a0a160a11029815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4219.length) := [(3555,0,0),(7196,0,1),(7013,0,2),(7126,0,3),(7163,0,4),(7153,0,5),(7179,0,6),(7313,0,7),(7218,0,8),(7097,0,9),(7261,0,10),(6981,0,11),(6879,0,12),(3559,1,1),(7055,1,2),(7120,1,3),(7209,1,4),(7147,1,5),(7194,1,6),(7197,1,7),(7152,1,8),(7117,1,9),(7115,1,10),(7079,1,11),(7043,1,12),(3424,2,2),(7109,2,3),(7310,2,4),(7272,2,5),(7313,2,6),(7540,2,7),(7241,2,8),(7114,2,9),(7236,2,10),(6744,2,11),(6608,2,12),(3570,3,3),(7139,3,4),(7165,3,5),(7160,3,6),(7185,3,7),(7153,3,8),(7152,3,9),(7135,3,10),(7119,3,11),(7113,3,12),(0x2f6a0,3,25),(0x4786e,3,35),(0xf7069,3,36),(70978,3,43),(0xf6b02,3,47),(0x726e8,3,51),(0x617a4,3,53),(0x1a4aac,3,54),(0x65a94,3,56),(3558,4,4),(7068,4,5),(7008,4,6),(6986,4,7),(7083,4,8),(7192,4,9),(7202,4,10),(7230,4,11),(7344,4,12),(3559,5,5),(7071,5,6),(6986,5,7),(7081,5,8),(7192,5,9),(7078,5,10),(7322,5,11),(7399,5,12),(3551,6,6),(6917,6,7),(7078,6,8),(7165,6,9),(7093,6,10),(7410,6,11),(7471,6,12),(0x1ff0f,6,20),(0x17426b,6,48),(0xa992d,6,52),(0x1bd82,6,56),(0xfac57,6,57),(3310,7,7),(6983,7,8),(7192,7,9),(6954,7,10),(7640,7,11),(7858,7,12),(3563,8,8),(7131,8,9),(7059,8,10),(7345,8,11),(7334,8,12),(3573,9,9),(7160,9,10),(7066,9,11),(7088,9,12),(3524,10,10),(7284,10,11),(7374,10,12),(3344,11,11),(6444,11,12),(3102,12,12),(0x42bed7,12,35),(0x1ded2,12,43),(83258,12,55),(0x3e517,12,59),(0x4e610,14,54),(18504,14,59),(99693,16,54),(50584,17,54),(0x7a912,20,35),(16965,20,43),(15972,20,55),(0x28787,21,59),(0x2fdb7,22,56),(0x22fdc,24,54),(48902,25,59),(7839,29,43),(51937,29,46),(68760,29,59),(7404,32,36),(0x31455,32,47),(16186,33,47),(93403,33,52),(0x20d7b,35,45),(0x1e4ec9,35,47),(0xb7feb,35,52),(0x994f0,35,56),(0xb2d6e,35,59),(0x181a1f,36,39),(0x1922b,36,47),(0x3e276,36,49),(0x4fc2c,36,59),(2166,42,59),(58439,43,45),(36363,43,47),(53605,43,48),(42927,43,52),(28526,43,59),(0xb6d27,45,46),(0x3aa84,45,54),(0xc7ea3,45,55),(0xae493,45,56),(0xecf12,46,48),(37294,46,56),(0x252e4,47,47),(0x8d950,47,51),(0x6c1ca,47,54),(4241,48,48),(0x3f59a,48,53),(0x43a3e,50,54),(0xa06e7,52,54),(0x9bcc3,52,59),(0x32c62,53,54),(0x47608,53,59),(56710,54,56),(0xed2cc,55,55),(0x83bfa,55,57),(0x48a50,56,57),(61368,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x195e0,![1,0,2,0,-1,-1,-1,-3,-1,0,-1,3,4]),(471,![9,4,23,2,-9,-10,-13,-30,-9,3,-9,30,40]),(491,![25,12,-25,1,-39,-5,-2,8,35,-28,-21,40,-22]),(136,![0,1,40,7,-26,-17,16,32,12,-13,-7,-23,16])]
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
theorem conclusion : AffineWireTree.Solves t4219 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4219

namespace W113Vega13.C08.N4220
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4220
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4220.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x53fc4d984e835e3e251148,0x110020000111,[.raw 2 0x35fffd5 12 0x1350201380131012d020608]⟩,⟨2,0x1a8397fe8d5f1b66bf8ea3c,0x110010000211,[.raw 2 0x35f7ff5 10 0x1350201330206020306]⟩,⟨2,0x4bb145425d403d37d441f8,0x110010001211,[.raw 2 0x35f7f75 10 0x1350203040133020604]⟩,⟨2,0x3ade4a949666354d0969c0,0x110011001211,[.raw 2 0x35f5f75 10 0x1350206020306013302]⟩,⟨2,0x1a321c418b3653390356fa4,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0x184991435361f22d50e166c,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,0xc30515b5b6ccafc7c28330,0x210010001111,[.raw 2 0x3df7f55 12 0x13502030401330130012f06]⟩,⟨2,0x6e2c1c5383f3cdf12a42e8,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x1a78e0da38e966ec885f2c0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩,⟨2,0x1311dd793223d4078ecf428,0x110101020001,[.raw 2 0x35ddffd 15 0x193a012b0126320619090138020204]⟩,⟨2,0x307a294a8d02073775b354,0x1200100110100,[.raw 2 0x1fdf5df 12 0x1350133012f060130020304]⟩,⟨2,0x267819f708c9f0b90915e20,0x2100101111000,[.raw 2 0x37dd57f 6 0x12f02013902]⟩,⟨2,0x19cc24ad0ed430597f77940,0x110100020001,[.raw 2 0x35dfffd 15 0x193a012b0126190701380206020206]⟩,⟨2,0x239da4493dce58aa2a9514,0x1001010111102,[.raw 2 0x1f7755f 31 0x534012b1e23041f021a0c180217061602120411060e0a032819013a020604]⟩,⟨2,0x4457a9d66c5ec5706c31f4,0x1001010111120,[.raw 2 0x1f7755f 10 0x138020204013a020604]⟩,⟨2,0x829a6ade419f124e603db0,0x100100111002,[.raw 2 0x37df57f 30 0x553a0535282f1e2d0a2c022b01a023121f2218041246035a170139020604]⟩,⟨2,0x53823e6296bad4249927ec,0x1001011111102,[.raw 2 0x1f7555f 34 0x122b032604a623461f1e1a0196184617461646116e0e07840601c80304f119013a02]⟩,⟨2,0x1996567e073dba0da6dcbb8,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xd6fc8efe3e62a4322c9bc8,0x1001010110120,[.raw 2 0x1f775df 16 0x13801350133020608013a0206020306]⟩,⟨2,0xe8dd9b28371b1c7e4cd84,0x101200010011,[.raw 2 0x377fdf5 21 0x13a013801350133022d02030201020f0131020604]⟩,⟨2,0x182320552f0bab5991e5c,0x100100110002,[.raw 2 0x37df5ff 35 0x2c53a64357d2f02ac2d062b012a02de2406a0230a1e01821803a91501390206020306]⟩,⟨2,0x23ea0707fd8500c03220ac,0x1011010001112,[.raw 2 0x1d77f57 12 0x139020304012d0224022306]⟩,⟨2,0x56c50bf2f756ba981bfce0,0x1001020111010,[.raw 2 0x1f7f577 12 0x1380201350131012d020608]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4220.length) := [(0x16dc7ab7dac983421a38438,3,40),(0x1ca76957d4052a6092304,3,41),(0xb0a5e94983d4420085b64,6,38),(0x210ffe63271f81a1f30c2fc,6,40),(0x2a4da66c202c9d19e66db40,6,41),(0x62ddc6ac404ed53232bc58,13,32),(0x279ef3d0228495639a433e,13,43),(0x16a3b8a55add0b7ac338538,14,14),(0x2307d1ac8cb52995d80e38,14,32),(0x3fae956d48eef77e13115b0,14,35),(0x24000356dcc6f0b15606c60,15,58),(0x234b6f6aa00f6e3e32b7bfc,16,53),(0x163ea9d8e8330ff678ac0,16,58),(0xa802ae18a86f7261a1f5754,17,47),(0x322abe422617137fa8da1a8,17,55),(0x5a046f87ac0f5112f5a363c,18,56),(0x6d0bbb9e724d744ce849fc,19,56),(0x11b61aa363878ed4a432910,19,58),(0x14c9cecc322a7679108b030,20,25),(0xfa3c4da71ebee689f0c19c,20,52),(0x363ce58ea943babef66d30,21,52),(0x35b3592c759900cea9c47d4,21,57),(0x1e4c59ce98214482a990148,22,49),(0x626180138b95d88c014a518,22,52),(0x15010227b92fcf5266675b0,24,24),(0x379e3726e665997aa0bbc90,24,25),(0x15010227b92fcf5266675b0,24,32),(0x23645b54c57377ebc92d238,24,39),(0x14dc69119327b9f904a1a8,25,27),(0xe98c56bb94aec26b31160,25,33),(0x23953ff76ca1e4f0c368d2,25,43),(0x1507496da888cef1153a99c,26,54),(0x854a55cb6ed85bb2ab3b708,26,56),(0x2c07c729606d2089a0cb868,26,58),(0x38a0010fc6f5c0efc4cfb28,28,56),(0x1f6e0d973273a756777aa38,29,29),(0x1706a2c091ac821f7b71f1c,29,44),(0x21cf5856e8a51a1fa2fe5c4,30,39),(0x67ca8c66212598cf6547c,30,54),(0x47ea6425f095fa8080b214,31,39),(0x48d7c14a8bf4820da5ab4,32,38),(0x8bf52fdfa96c91fa29238,32,40),(0x2c153f9a3597e1c68b2f78,32,42),(0xce3c8eae50a531024b7cf8,33,35),(0x693b7ca6fad47c00ec09564,33,47),(0x4cf6c40b30c4961791e7a1c,33,53),(0x29c0667c34002879990c58,33,56),(0x68b0caf69283e4cf94b510,35,40),(0x16f5866bbf4c105aaeee354,35,42),(0x1f2a642cc4d134ff7e5867e,35,43),(0x7367b878eb6abfd5ee38b,38,43),(0x110ab640f316c0e9018d0a,39,40),(0x4cc55d351f1ecb4db19ba58,39,49),(0x441981b3898147a0c8172,40,43),(0x16b7bf119a2b7fd704f568,40,49),(0x6d7ed7b71e72ebc3a783aa,40,52),(0x1749788a3dd857f83a69a42,40,58),(0x5f6c6df2a4b473707b1f2e,41,58),(0x18d7e0bdb71286056df39c,42,54),(0xc6663a50ba00af8a505dbe,42,56),(0x6b8c9e5959e2d991db2616,42,58),(0x3f8922512b6bf644e8c12e,43,48),(0x325996387940f01d121994,43,52),(0x2ba763c597ca7736997fd0,43,56),(0x4a3c01cdd66aca69057d67,43,58),(0x68f8ef514ebab1088362780,49,49),(0xa1c2059592131fe81bdfe4,50,50),(0x1fe45499093b66cbace3e76,50,53),(0x925e100170efcefa8935524,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4220 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4220

namespace W113Vega13.C08.N4221
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4221
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4221.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1269339bda3cf8f23960,0x100101211000,[.raw 2 0x37ddd7f 28 0x13902029335029333042a0b29281d281a028416019615280f088113]⟩,⟨2,0x21b6921781e98912b94,0x101201010011,[.raw 2 0x377ddf5 8 0x12d020104013102]⟩,⟨2,0xa6ddc03edfeb5aa0f06,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x9db7c8df5520a5611ac,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xe7cf1e563dc948f2460,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,0x306bf00d03966b7fd8e,0x110021000111,[.raw 2 0x35fdfd5 12 0x13502060401380131012d06]⟩,⟨2,0x11bb9bce0f5b6a736fe8,0x200100111100,[.raw 2 0x3fdf55f 14 0x139013501330203080130020c04]⟩,⟨2,0xef49ecdb8116eaab7a0,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0xa2564f2440ab5f4a0e4,0x1011010200111,[.raw 2 0x1d77fd5 28 0x29335029333042a0b29281d281a028416019615280f088113013902]⟩,⟨2,0x91e07b57b8f29f4a8a4,0x1001120111000,[.raw 2 0x1f5f57f 12 0x1380131012d060135020604]⟩,⟨2,0x1063bda061eaaa8a2262,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x7490e33c7186ed87aae,0x210010001111,[.raw 2 0x3df7f55 12 0x13502030401330130012f06]⟩,⟨2,0xba75364103e29d926a,0x1001020111010,[.raw 2 0x1f7f577 12 0x1380201350131012d020608]⟩,⟨2,0x1d4969ef978add5714c,0x1001010121010,[.raw 2 0x1f77777 29 0x138020a3614350f330f31192d012b0a240e20021f021d0a0e14063219]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4221.length) := [(0x525d71cfe4c16123534,3,13),(0xce44d12d3c264e18cdc,3,25),(0x81a2fbf37fa40cb9a2,3,41),(0x73cb9469188280c11e7c,3,47),(0xb8fbe3ea24ea12d5558,6,25),(0x316204467af5f9c85db4,6,29),(0xec9c9986f340aa65d78,6,45),(0x30dee217cb05293894c6,6,48),(0x3a0881b356a942ad69a2,6,52),(0x813c21c0ed2e592cef6,13,54),(0x1536268bf0c2d1e8e716,13,56),(0x9274774dc43e5309548,14,54),(0x6d0da119cc2a29e9f2,14,56),(0x13b6c903cabf35e42c02,16,54),(0x2c04345dce0c328107bc,16,57),(0x1fad577edbb38006fca4,17,57),(0x2226779afefffc21810,18,43),(0xad158437e19a919a150,18,55),(0x20a7bdd1fc88bea88f0,20,43),(0x1475389c16da8c8ae90,21,54),(0xae7995c299b11734da4,22,35),(0x39f182ebeef684a7a928,22,51),(0x1e957277978d2af14a0e,22,54),(0x1aa9f33a05905aa28de8,22,56),(0x2c1bdb7252c95d03c096,24,57),(0xbf913882ccaf0cd94d8,25,39),(0x2c20c8b59dd5ebf097c,25,54),(0x25268622f609d045d3e,25,56),(0x698fc262fc8af412ff8,25,57),(0xfb66bc1f40b38146ce0,26,54),(0xed2cd85b61ed68d8026,26,56),(0x1c66426986b103c1a72,29,43),(0xe1c4c118fb47f99f250,29,46),(0x1a494de118f1b2cfe3c0,29,55),(0x7183a17d560e234ae2,30,54),(0x4d099cf2a4faf9227ac,30,57),(0x9c97ad47161e1261c14,31,36),(0xa4c5bb1ca044a8ee03c,31,56),(0x2e112f0c645ec7282fda,32,57),(0x23d7416604c4d48226e4,33,47),(0x634bf3e157a4c3fc60e,33,51),(0x204bcd038cf5c8d47e2,33,52),(0x67f346b8dd8800899d4,34,43),(0x243dcf128dca1dff0c54,36,39),(0x4133396a56ad215c023c,36,53),(0x21143dd12acb668f980,38,54),(0x89edefb69fe9fa595c4d,39,39),(0x1b4160ecebaa162571b3,39,49),(0x2394cedd3ce7c9ed5a06,39,52),(0x4e3f0959e6ee66ba44,40,43),(0xf8982b77e52a560407,40,54),(0x24d09bb4db7919f9d2c,42,57),(0x57361dc0d794387f6c9,43,45),(0x8ab36c00d377597329,43,47),(0x5725133da88114a2278,43,48),(0x1ecc6896e06d1167f40,43,52),(0x35dc2ba7f779e120b4c,43,56),(0x218df61a8a6726f645,43,57),(0x10cad40b47ebe5e99507,44,55),(0x28f413c58ddbc33d496,45,45),(0x2a0e1a2c4e9bc143b9c9,45,46),(0x68dca6ec522f9cabbfed,45,55),(0x2543d9c69b30f14815d6,46,48),(0x9153d6b33d7e9f0d726,46,56),(0x3a6af0273cf1ee3271cd,47,50),(0xbebf1238bf6067afda2,47,53),(0x32163c8776e783be7786,47,57),(0x62f04cd03f2dc9da4b47,48,48),(0x1f4ebb6fb12914c7ef7a,48,56),(0x19d5f1e69331aabd3c65,49,53),(0x13b7a537648d178dd6ef,49,57),(0x1500f1a3942aa835c002,50,50),(0x2b2bbbc34413655f09c8,50,53),(0x10c58a288f4d90e59d36,50,54),(0xa46a828c2e399105e85,51,51),(0x5c4a4a08f07db88ee70f,51,55),(0x3d95df2eea2975d4147,51,57),(0x65af621ce244f15ff76,55,55)]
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
theorem conclusion : AffineWireTree.Solves t4221 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4221

namespace W113Vega13.C08.N4224
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4224.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,19574,0x1101201010001,[.raw 2 0x177ddfd 10 0x1380131012d06012702]⟩,⟨2,0x3d67d,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0x25de9,0x2101001010011,[.raw 2 0x377ddf5 6 0x13802013102]⟩,⟨2,9911,0x1201001010011,[.raw 2 0x1f7ddf5 21 0x138020f3705310a2c0527021e021c021804101911]⟩,⟨2,0x38c7a,0x210010000111,[.raw 2 0x3df7fd5 10 0x1350201380131012c06]⟩,⟨2,33505,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x27d12,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,6486,0x1201101111000,[.raw 2 0x1f5d57f 10 0x1380131012c06013502]⟩,⟨2,29755,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,98478,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1330203040135020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4224.length) := [(4401,0,0),(9939,0,1),(10055,0,2),(9231,0,3),(9045,0,4),(9188,0,5),(9245,0,6),(9104,0,7),(9377,0,8),(9293,0,9),(9012,0,10),(9239,0,11),(9266,0,12),(4757,1,1),(8886,1,2),(9128,1,3),(9316,1,4),(9581,1,5),(9112,1,6),(9503,1,7),(9010,1,8),(8972,1,9),(9671,1,10),(9350,1,11),(8805,1,12),(0x11a84d,1,47),(4620,2,2),(9130,2,3),(10028,2,4),(8961,2,5),(9257,2,6),(9321,2,7),(8750,2,8),(9110,2,9),(9605,2,10),(9088,2,11),(9431,2,12),(4727,3,3),(9310,3,4),(9373,3,5),(0x77f635,3,6),(9369,3,7),(9525,3,8),(9483,3,9),(9297,3,10),(9436,3,11),(9461,3,12),(0xb40570,3,35),(0x5df0ad,3,36),(0x1a0869,3,39),(10589,3,43),(0x54611,3,44),(0x2e0a30,3,45),(0x10d9b9,3,49),(0x3f9401,3,54),(0x46a8b3,3,55),(5012,4,4),(8721,4,5),(9253,4,6),(8711,4,7),(9648,4,8),(9492,4,9),(8381,4,10),(8998,4,11),(9643,4,12),(4961,5,5),(9416,5,6),(9534,5,7),(9550,5,8),(9336,5,9),(9458,5,10),(9667,5,11),(8868,5,12),(4746,6,6),(9408,6,7),(9383,6,8),(0x1a1d75,6,9),(9445,6,10),(9400,6,11),(9428,6,12),(0xbb1a5,6,24),(0x36e055,6,39),(0x259025,6,44),(0x519423,6,45),(0x418057,6,46),(0x16483e,6,51),(0x375c6b,6,53),(0x17eec9,6,55),(4862,7,7),(9065,7,8),(9241,7,9),(9988,7,10),(9465,7,11),(9390,7,12),(5058,8,8),(9661,8,9),(8571,8,10),(9504,8,11),(9229,8,12),(4797,9,9),(9061,9,10),(9420,9,11),(9505,9,12),(10215,9,43),(5285,10,10),(9437,10,11),(9470,10,12),(4748,11,11),(9173,11,12),(5036,12,12),(0x1147a7,12,57),(76870,17,57),(0x5475e,18,57),(50771,20,43),(0x4a7d6,20,54),(0x43784,21,25),(0x33316,21,44),(43098,22,25),(684,22,57),(0x1126de,24,35),(0x317fa,24,54),(0x18cb4,25,31),(0x1aafa,25,36),(7074,25,45),(0x5941c,25,54),(0x83499,25,55),(0x537be,31,47),(22984,31,57),(0x5db6d,32,56),(24921,33,47),(0x2f351,33,57),(0xb2d73,35,36),(0xf023f,35,45),(0x24f127,35,47),(0xb0677,35,51),(0x341db,35,54),(0x9b220,35,55),(0x62c92,35,56),(0x214ee3,35,57),(0x1d4771,36,36),(0x18c6d0,36,39),(0x15f0c0,36,47),(0x3527c3,36,55),(0x1939be,36,57),(1982,38,43),(0x2413a,39,54),(0x1f11d9,39,55),(2648,40,43),(49588,42,57),(60009,43,44),(68221,43,45),(26494,43,51),(51140,43,52),(63352,43,55),(0x30236,43,56),(0xdc37c,44,51),(0x2a920,44,54),(0x24fd3,45,51),(0x1e225,47,56),(0xbf46f,47,57),(0x1c9672,49,51),(91426,51,51),(0x27e65,51,54),(0xef529,55,55),(0x110ccf,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(70556,![1,-2,-2,0,0,1,0,-2,1,4,4,-3,-1]),(80768,![0,2,-2,0,-2,3,0,0,2,0,-2,2,-4]),(494,![3,20,-25,-1,-18,34,-3,-4,25,0,-19,16,-40]),(218,![24,23,-27,-3,5,-13,-40,12,4,-14,0,-17,13]),(2061,![6,-23,-10,7,36,-10,0,-21,28,14,-40,-4,9])]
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
theorem conclusion : AffineWireTree.Solves t4224 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4224

namespace W113Vega13.C08.N4226
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4226
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4226.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xc423d970152ccfa,0x1201001010011,[.raw 2 0x1f7ddf5 26 0x1380219395f37322c012832270a20081e081c08181c1001a515]⟩,⟨2,0xa3bd827295a66b6,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0x82e58924739798e,0x110101011002,[.raw 2 0x35ddd7f 12 0x1370136012c06013a020104]⟩,⟨2,0x145801e3c0a5806,0x110201010011,[.raw 2 0x35fddf5 19 0x5360a35052f0a240220061d0219140f013902]⟩,⟨2,0x422848b1c541d78,0x1101001210001,[.raw 2 0x177ddfd 10 0x13a012f012e06012702]⟩,⟨2,0x602ea0c42a30b58,0x210010000111,[.raw 2 0x3df7fd5 10 0x1350201380131012c06]⟩,⟨2,0x1e0aeef16bc956,0x110010001211,[.raw 2 0x35f7f75 10 0x1350203040133020604]⟩,⟨2,0x183a28f8ea28a50,0x110011000211,[.raw 2 0x35f5ff5 10 0x1350206040133020304]⟩,⟨2,0x38ce3cfa9a10f20,0x110011001211,[.raw 2 0x35f5f75 10 0x1350206020306013302]⟩,⟨2,0x9c8e684740024e,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x43e6d2af9204812,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,0x5fa47364ede24d4,0x1001010100112,[.raw 2 0x1f777d7 12 0x13a02010401370136012c06]⟩,⟨2,0x1c9ce7f6c8a93b4,0x1001010101102,[.raw 2 0x1f7775f 21 0x13a02030405360a35052f0a240220061d0219140f]⟩,⟨2,0x12a4c8793acee36,0x1001010200101,[.raw 2 0x1f77fdd 10 0x13a02012f012e012706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4226.length) := [(0x70ee8e857ce08810,1,47),(0x96486b241ece75c,2,25),(0xff6c78555c9ee08,3,24),(0x404a8081eda2608,3,38),(0x1fe4c5e470fbf1a,3,43),(0x1a416b71fad64eac,3,46),(0xa71ee341e9796f10,3,52),(0x19a4d5d916aef78,6,30),(0x16ccec6c77951b64,6,31),(0x11cb2d8a65801598,6,33),(0x2d39e153b0992e46,6,39),(0x5648c66099a2314,6,43),(0xb4e0fb9c22b08ccc,6,45),(0x6652883eba43f4f6,6,46),(0x771b9ccc2cd2784,14,25),(0x8fd6779942b1cc4,14,35),(0xcbb03b25c0e34c0,16,35),(0x35e82421d68494c,16,56),(0x809e469dc63969c,20,35),(0x362e1af96234dcd2,20,54),(0x72bef3751718414,21,25),(0x12cb842ab725ffa0,21,35),(0x1352f074e1ea39ac,22,54),(0x8f964b6274dcf80,24,25),(0x13b2745d400ed990,24,51),(0x1005c247d1334e7e,24,55),(0xefa8954ce54e68c,24,58),(0x9d0380871b3e28,25,27),(0xf5643d844c5c6f8,25,39),(0xf79171e73b37f14,25,46),(0x8c148057240bfda,25,48),(0xb2006f423fe434c,25,51),(0x1e74a38c09b1316a,25,55),(0x59becaa565a8690,26,56),(0x113684d23622c98,29,47),(0x6f31272c176b3d8,30,30),(0x17ec85fe018e020,31,32),(0xe7e75a9e236162a,31,39),(0x70399be30c4c74a,32,45),(0x15b5df11d37f32a0,32,47),(0xdc75d6879f5a244,32,55),(0x9ee959602bd314a,32,58),(0x7df6c1c54feb320,33,56),(0x58b12bded0f0c,35,42),(0x55f344fed15287e,35,51),(0x608cb9beb2186ace,35,58),(0xf87387cc5ca6122,36,52),(0x1dfb45d240732d3e,39,45),(0xfff537a581a1f82,39,47),(0x338abb39b34dd7fb,39,55),(0x8bd731588cbfc1a,39,57),(0x34ee65c84e92983a,39,58),(0x8607fc9403e8d1f,43,47),(0x372032d8f241659,43,48),(0x2bbfecb268e977b,43,52),(0x179a3bb55ed1aeb,43,54),(0x2dcd00eba509ce0,43,56),(0x3d8fb678cc8307c,43,57),(0x141b65b81757940f,45,46),(0x4da78b307147ebff,45,48),(0x3651d1eedd134fc2,45,52),(0x3f1ef64869226360,45,54),(0x4b5619a6ba33911,46,58),(0x1518deb9e30bd7af,47,47),(0x69ac08beda87697,47,53),(0x15a05d9e882767c8,50,56),(0x194f79cb0962069f,51,51),(0x308791f0b4af107e,51,55),(0x2c35c8c443f44d59,51,56),(0x450045d392a8e2b,51,58),(0x35059d400c52b35d,52,54),(0x2297b52b003ab0a7,52,58),(0x86fc0389fc621b0c,53,55),(0x32a5648594d9e5a3,54,55),(0x47bdd29cb90104e5,54,56),(0x19507b68e5bd9f42,54,57),(0x1bab5faf0f729577,56,56),(0x519a92824af0d1ce,56,58)]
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
theorem conclusion : AffineWireTree.Solves t4226 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4226

namespace W113Vega13.C08.N4227
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4227
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4227.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x3b9d56d5aaab9bcf9e760,0x2101001010011,[.raw 2 0x377ddf5 6 0x13802013102]⟩,⟨2,0x18daf991413074fb3d0bc,0x1201001010011,[.raw 2 0x1f7ddf5 26 0x1380219395f37322c012832270a20081e081c08181c1001a515]⟩,⟨2,0x5809f13646f44641e5acc,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0x9c0a98c454d0333c06970,0x210010000111,[.raw 2 0x3df7fd5 10 0x1350201380131012c06]⟩,⟨2,0xf45508d08372afc95e54,0x210010001111,[.raw 2 0x3df7f55 12 0x13502030401330130012f06]⟩,⟨2,0x77371f5457cb2b8dafaf0,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩,⟨2,0x2b618f1db40e7c8f0514,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1380135013106012c02]⟩,⟨2,0xc7e777aedeb46e9c30dc,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,0xaab810f13465aeeac040,0x110011000211,[.raw 2 0x35f5ff5 10 0x1350206040133020304]⟩,⟨2,0x2995fd9ecea9976b888a4,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x18a3ae95caa4194999868,0x1101001210001,[.raw 2 0x177ddfd 12 0x1380131012d022308012702]⟩,⟨2,0x45b24aa5da64869cd6960,0x110101021100,[.raw 2 0x35ddf5f 35 0x13a01370133020602030a053a0f3914380a350a34052c012b1e2210190a1402103217]⟩,⟨2,0x3c4ef425092021e9e634,0x110201010011,[.raw 2 0x35fddf5 11 0x193a012b012a1907013902]⟩,⟨2,0x32a662f1bcff7f1f5a830,0x1001101111002,[.raw 2 0x1f5d57f 12 0x1390136012d022308013502]⟩,⟨2,0x1cca3399f89ee1b7a7928,0x1001010120011,[.raw 2 0x1f777f5 35 0x53a0f3914380a350a34052c012b1e2210190a1402103217013a01370133020602030a]⟩,⟨2,0xa0ae942e1a8e526f3d70,0x1001010121011,[.raw 2 0x1f77775 37 0xa3a1439143805350a340530012b2822021a1019081402106403371b013a01370133020608]⟩,⟨2,0x4556b6400782b98f91984,0x120100010100,[.raw 2 0x37dfddf 16 0x13a0137013306013901360130022308]⟩,⟨2,0x1748f38ab29196530f408,0x1010010101112,[.raw 2 0x1df7757 12 0x13901360135022308012d02]⟩,⟨2,0x78b43fabdc3f98b7afbc,0x1001020110011,[.raw 2 0x1f7f5f5 33 0x53a0f3914380a350a34052c012b1e2210190a1402103217013a01390137020608]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4227.length) := [(0x6d7220e2bef5407c012c24,1,47),(0x1fdfffad0a044c79149350,3,32),(0x22f52a564e28744644d30,3,42),(0x28a9deae20a89405f1e7a0,3,51),(0x9f1bf4f26ed8a8a729060,6,17),(0x1024ac065d1059684c6358,6,20),(0x12a92b185adee869fdabf8,6,21),(0x2925898000ebf7cd38a428,6,29),(0x931f78ba2f5c8e4bc030,6,38),(0xd6123524f378b08e432cc,6,44),(0x53667c79b30f73fbbce8b4,6,46),(0x6a73108346f2cef45a05a,13,55),(0xaf5b99dea46707f9f89e,14,55),(0x5b0c0b0f0171a15ef16c8,17,35),(0xa75abb5ee84ad63ce9590,17,51),(0x29341ef6519102390b8818,18,35),(0x131076eeaa5d19178aa8c,18,54),(0xbeae4cbdd56e512deef4,18,58),(0xa8a45a733d88840578be4,21,45),(0x249108934bbdfaa7333cc,21,48),(0xe40e1a93523548dd54a80,22,54),(0x4f99927549d061f65694c,22,58),(0x3c2571b3a0d6237c6aee0,25,25),(0x12a89091f6308c080e170,25,31),(0xd96838e06ab9d8528ed50,25,39),(0x9ba9ad44251b7c3505dc4,25,45),(0x469bb920242db676f5de0,25,48),(0x1e7801aff974b357b43bf4,25,53),(0x77b53996774d3aad7f04,25,55),(0xa2ecb7fd885c6709cd2a4,26,55),(0x88e4ffedbdd4481351ec0,30,55),(0x2b97f381d51afd37d2e58,31,36),(0xcfcedceae1d950cf06af8,31,57),(0xdd023ea6c50294cf720,32,32),(0xd1305c6048ef3cb5ec8f4,32,51),(0x1e13db7fd7560320fc5ee4,32,55),(0x590559d0fa4dda817065c,32,58),(0x7da50b5f6ed2fffb142c4,33,47),(0x85225dfe749dc5ded9b56,33,55),(0x2692d8dc7b4fb181f2d0c,33,57),(0x1fe8894d75ff565fca7ee8,33,58),(0x6c809f4d0e4d029c22dc,35,38),(0x683cbbc70626152f1a7820,35,45),(0x1c1f72225bd41dbe2292d8,36,36),(0x5e12da8a68d85c3596fbc4,36,53),(0x260f50839bc49049295d18,39,47),(0xdd8144a1f5afe3d348c90,39,48),(0x1a609a5ec08861a2c88d16,39,57),(0x2266bde5354a594f1e2a,40,43),(0x60a8574be4447923f0ca,40,54),(0x2020a72ee92e763a23952,42,58),(0xe1e8e78d83df832b319a,43,47),(0x8d3c437678af1d323368,43,48),(0x12edaaa2a91f2aa77b8d0,43,52),(0x6a1b1a78db36093e4954,43,54),(0x8c43da39506f4fc19f79,43,55),(0x49ce86a7ea59d3b6ceb02,43,56),(0x55d85e7702dad04b79c6e,43,57),(0x2fa5ebe239cbc1b2cb344,43,58),(0xc954978d9c691182cda,44,45),(0x174d829dbcbcb4c37b21ec,44,54),(0x575806f51fb95cf5962342,45,45),(0xccb8c19e84d7f276d770c,45,48),(0x1b6a3c92b876ce13cb2900,45,54),(0x3083db9e3f1f173bef41fe,47,47),(0x201d13903d80a537246906,50,56),(0x1793f114a54a487d311724,51,51),(0x15b692a3a934d2016946ba,51,54),(0x15bb99ba3970b32fe37c66,52,54),(0x3440ccb984d46c3cc0f3e4,53,55),(0x1ab267d461a80cadaf9a70,54,57),(0x4842a52127b66f1d2113b,55,58),(0xc6370a3744fab03792106,56,56)]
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
theorem conclusion : AffineWireTree.Solves t4227 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4227

namespace W113Vega13.C08.N4230
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4230
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4230.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x60f8e81cd16e12f31eb2c,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x1f60763ecca2a72b017aa,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013802]⟩,⟨2,0x5325a50e8f46bc1788e16,0x111001020011,[.raw 2 0x357dff5 19 0x12e02053a0a370536052f021e021906180f0f]⟩,⟨2,0x34d4f82baefab56461a7e,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x974930c52a5937b83ca78,0x200100111100,[.raw 2 0x3fdf55f 12 0x13a0137012c060130020c04]⟩,⟨2,0x548dab949d651097d143a,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,0x18273c558f0ed6756888e,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x332b3c368348e2a5903aa,0x110010001211,[.raw 2 0x35f7f75 10 0x1350203040133020604]⟩,⟨2,0x257a285cbdc92287c02cc,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13802012d0223020c020108]⟩,⟨2,0x3111e49924dbf026ca194,0x100101011002,[.raw 2 0x37ddd7f 28 0x13902029335029333042a0b29281d281a028416019615280f088113]⟩,⟨2,0x360c3711c24d73431bfdc,0x100201011001,[.raw 2 0x37fdd7d 25 0x1390205350f3305310a270525041d041906140210040e1e15]⟩,⟨2,0x4999aa5c04afaebbb5e6,0x110011001211,[.raw 2 0x35f5f75 10 0x1350206020306013302]⟩,⟨2,0x12bd5d7946e19b8e5a68a,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x24654f3848fe14b2c77a,0x210010001111,[.raw 2 0x3df7f55 12 0x13502030401330130012f06]⟩,⟨2,0x1e3f3c38694fffe0773bc,0x1011210100110,[.raw 2 0x1d777d7 25 0x5350f3305310a270525041d041906140210040e1e15013902]⟩,⟨2,0x956bca67032301b6f116,0x1000101111210,[.raw 2 0x1fdd577 10 0x13a0206040137020904]⟩,⟨2,0x4ca79655f47cc9904a28,0x1010010101112,[.raw 2 0x1df7757 19 0x53a0a370536052f021e021906160f0f012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4230.length) := [(0x113e4ef07e4db10663822,3,38),(0x96115c99bc38a71a78e6,3,43),(0x48a3d130d5c029ac2e324,6,29),(0x581b12bfcf89de3cf7b6,6,41),(0x6334afc44edcd5433cccc,6,42),(0x369a51e87b1a88cf80a04,13,14),(0xa39b584193505837aa522,13,48),(0x10caaab877e2ec2cb98ce4,13,54),(0x76e493d4e67b3db21470,14,14),(0x196cec881c5754e3b6200,14,47),(0x31be39b924f2febea40ee,14,48),(0x276dd43427b2929614c8,15,35),(0xb0835d99e344b091100b4,15,57),(0xb1a51e83b0fdb91d7c78,16,54),(0x12fcae87355e685e437142,16,55),(0x3e704c12fa2b90ed00602,16,57),(0x850d5e4a867859d92a4aa,16,58),(0x2bcc65fa3f420ba1643c,17,17),(0xbcad88f8d950fe759f8e6,17,44),(0x1879c2ae8b834e19081e60,18,58),(0x4abaa20c1ce3ad353a8a8,20,29),(0x6ded9cb4d5712c407bb50,21,44),(0x7248a92eb6e08f0b0b9e,21,48),(0x2040cb104d6e1bcc43db6,21,53),(0x1658349103b6273a2a78,22,25),(0xa9a82cb94aa49d9db280c,24,25),(0x16f65e1dda63caa1c26e0,24,51),(0x561f36117ce7466440206,24,54),(0x33827c938cbf1c4cde9a4,25,26),(0x6ff383863ce2da166800c,25,29),(0xd738508c5667fa571a6,25,42),(0x7240f5cce954019f3209c,25,48),(0x231a83b5f49d161c97f50,25,51),(0x48e8b9ce0fc1ab0de4e6,25,52),(0xa2b37d5a860648c647d32,25,55),(0xb12b5286385f52c47655c,26,35),(0x101b098e498e25b70a088a,28,57),(0x419722e7a44a8eec19166,28,58),(0x5b8706c3e935e7b635824,29,29),(0x1a5dc941a3a02a50273bc,29,44),(0x7049159945928e8d302a8,29,48),(0xaedbbb0a5117e09ce6ce,29,57),(0x294aac032d5ca37363150,30,30),(0x8a670866b5aa22eaae038,30,35),(0x52d094f74d7787603da5c,30,39),(0x11f1a3aaac88bcaa406a8,30,53),(0xd4a42ac3b7fe4234b38,30,58),(0x8e29ce903f78415331106,32,47),(0xa0092f5e7ffdab98de8c,32,58),(0x33afa1fe3429ae357444,33,44),(0x26b23cf272a57854fd470,33,47),(0xbf6b0bdbb903069bfbb0,35,38),(0x363eb412677cd3d3cf8f6,35,41),(0xc35c6de0f02e7baafdc4,35,42),(0x31657126b0f50cf2cf256,35,43),(0xbff5b0cb191957a4630,39,39),(0xa3e065853959aefeed2f,40,55),(0xcc760d0e01e273ef5840,40,57),(0xd6ce5cf7e67de7538fa,41,56),(0x893684aa5de03670be5,41,57),(0x1c059701b644c35e7c71a,42,55),(0x11a6bc8f6386de74e8012,42,57),(0x22095cb91ec214f9418c2,42,58),(0x14cddae60374e6c6afc3a,43,44),(0x186925c1728b89270e99a,43,47),(0x2372124700541327d3428,43,48),(0x218cdb401c1432035f35,43,52),(0x1aceb04de35dd579babb3,43,55),(0x7d6b1b0511ddf8270520,43,56),(0x23d5ce5dfb838c378c1f8,43,57),(0x6110dcc0b836164590575,50,50),(0x470f1ee82f42489a72d8d,52,54),(0x97d6ad9f34f3a966f46ed,53,54),(0x99ebf9ea673c96d5e022,55,55),(0x1e7fa6cc2a4d7d4acc3215,56,56)]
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
theorem conclusion : AffineWireTree.Solves t4230 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4230

namespace W113Vega13.C08.N4232
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4232
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4232.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x116f7efaee410e3d63e104,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x6c09ec559c028379d3380,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,0xda61edfc289d4b33f2d58,0x100201011001,[.raw 2 0x37fdd7d 29 0x139020a3519330f270a250a24041d041902150c140210040e020d3219]⟩,⟨2,0xbae8f52a45c3a9291a55a,0x111001020011,[.raw 2 0x357dff5 25 0x12e02143b053905350a34053205270a2404190c1804102815]⟩,⟨2,0x43eb304d6974400bdd4b6,0x1000120111100,[.raw 2 0x1fdf55f 25 0x143b053905350a34053205270a2404190c1804102815013002]⟩,⟨2,0x7a79c27b2e72cbb43c8c2,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x58d9b0112fb578e1c2a96,0x1000120111110,[.raw 2 0x1fdf557 25 0x193b0a3905360f350a3405270619101808105a013215013a02]⟩,⟨2,0x26fc9dec4e12899b9ae56,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,0x113de85450450bc57b8a8,0x110010000102,[.raw 2 0x35f7fdf 27 0x137020a3b14390536052c041d061908160614041302110a011e17]⟩,⟨2,0x71b566cf3b4f9c7838426,0x110010000112,[.raw 2 0x35f7fd7 29 0x13502053b0a3a19390a360f33052c0a23041904160215061404121e19]⟩,⟨2,0x2b005bc28efde308359a,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0x44c317e91609aaccea66a,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x108df67ae2ac8eb789e42,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x2f790c1c2e8e8ae7623cc,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x234eb3b73033df3e64240,0x1010010101112,[.raw 2 0x1df7757 25 0xf3b0a390f370f360a35052714230619101608103215012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4232.length) := [(0x8bc87ef28a02d8f67e848,1,17),(0x8c556b2f707083df85c8,1,38),(0x29413629ff70b5a62518e,1,42),(0x2290936e9b236a4f5139c,3,13),(0x6412e429201d7d89a7166,3,43),(0x143e1e8b98e0d9502cf02,12,43),(0xb84401da514ac0e99a6e0,13,35),(0x1a672ee3130c9fcddf14a,13,46),(0x353eccf9f63c7752b9834,14,25),(0x2a137ccf54117d116288ec,14,35),(0x1ee18a833ef99ce2e10c56,14,46),(0x9e123ccd4f38b115b9a06,14,59),(0x34ebef44809ada28691ed8,15,35),(0xafbe3a1ed12c8a433fba0,15,57),(0x1689f016f431730e8d330a,16,47),(0xe45faca49894148655ade,16,55),(0x25fd65ae6440d4008f0cea,16,59),(0x507afcb5a1e570a02a92,17,43),(0x41de39b9e25566d8fd4dc,17,57),(0x6e1f0507196017ee9af2e,17,59),(0x1afc53fce9a9d372e6dca0,18,59),(0x3dc1496854a0dea2e5f0ac,19,35),(0x19fc57fff5a01c33441454,19,57),(0x47fcd3dd2e6b8d370178,20,59),(0x3d08691800a7cec00f8c2,22,59),(0x14c8aa2aad05b02e2ec0,24,24),(0xc43938ddeed81f82fb7d4,24,25),(0x9268ae68c629e828f3bc,24,35),(0x7b49a64a7e7254643d60,24,43),(0x17f6d72ad725e527c32070,24,51),(0x9fc082faeeebbfb7a75a0,24,57),(0x559e8fa95d6b4e98473ce,24,59),(0x1e57f820bf36b33c52cf0,25,25),(0x1644b77865450ee5eb900,25,27),(0x9e1d6298cbb7acbdd04c,25,43),(0x6a9b0d0c7e4934319870,25,45),(0x14ae7110a887083a278484,25,46),(0xfeb65a789d0794ae5d578,25,51),(0x2a744c7ad5546e81900c16,25,58),(0x73546e74680fd99800ac,26,51),(0xe9bc5390cc288e87a9070,26,57),(0x6cad6b925da41f6d38ab2,28,57),(0xf859d52b90987667e4908,29,29),(0x519c53eebab6cb4383a44,29,39),(0x47702d9a50f95fc7e17ee,29,56),(0x8b378910db3ae1825f916,30,56),(0x2e7927970895610a68f3c,35,40),(0x1338d5f6b8bbc6584c134,35,41),(0x37f18b030276172fa058e,35,43),(0x23052f706ad35ec1e8fabe,35,54),(0x5947d72d345b31c335bbd,38,57),(0x1bbfffc527bbc8fe3e634,38,59),(0x78dff2ab1c7431aebfd99,39,44),(0x5b2dbb7e9dc0002eedb9e,39,45),(0x264892d0efe10679b3dc1,39,51),(0x4c45f1ee977b9cf36dedc,42,53),(0x3697222b94954ddb8c1bd,42,57),(0x6220f17a2214e9803a180,42,59),(0x28b3ea0edaa1d96993ed8,43,47),(0x11fe3b059bf964f934e7e,43,51),(0x91f568865693332d5d88e,43,57),(0x8a37e7671a2ee471c08,43,58),(0xfbed1c07dd05e5f549577,44,51),(0x1513a327028e78b7f72197,44,57),(0x5a87cf0f666f674cb4fec,46,46),(0x60be8b1aa38be24438bd8,46,54),(0xa368c82276e13c99c3832,47,50),(0xf5eea90403e2d366f3dbf,47,52),(0x178e3d4eed45eda0372b46,47,54),(0x23f5597f440aa71906e8bf,47,55),(0x17e8bb21664ce908bfd13d,50,50),(0x38fbc2abd90a24e3696ca,52,52),(0x268c6c2cafad3ca01e7a69,52,54),(0x7c5d27fa7a14ce7a644a0,54,55),(0x4249f5adab8a8ef9a63b44,55,55),(0x1f48dc29b2840368e4fb91,56,56),(0x3461300a4b939f2e960ab,58,59)]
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
theorem conclusion : AffineWireTree.Solves t4232 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4232

namespace W113Vega13.C08.N4237
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4237
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4237.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x9570819248288e746de6988,0x200100111100,[.raw 2 0x3fdf55f 27 0x13f013d0135013301270a0a3b053a05360a2f02190214060e140f]⟩,⟨2,0x60d7a47fa85608f45421316,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13d0133012706013002]⟩,⟨2,0x36036400aae4fa9f79e3b8e,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x2d145e5c82282961a00ac7c,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013802]⟩,⟨2,0x39f67822b9d4a08ba1e200a,0x1101021010011,[.raw 2 0x177ddf5 19 0x53f053e02190218040e020d0a010a0f013802]⟩,⟨2,0x82e0ba7fd94fa4ee7b5c6e,0x200100111110,[.raw 2 0x3fdf557 16 0x13f013c0135013301270a013a020c04]⟩,⟨2,0x4c5ab4a83afe9360a25932,0x1101001012001,[.raw 2 0x177ddfd 6 0x13d02012702]⟩,⟨2,0x2b1ed66fe1e586c1b3e6052,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x10ff2130ca344867c2049de,0x1101001012011,[.raw 2 0x177ddf5 6 0x13c02013802]⟩,⟨2,0xaec18711610d760f5ff8d2,0x100101211000,[.raw 2 0x37ddd7f 28 0x13f02029335029333042a0b29281d281a028416019615280f088113]⟩,⟨2,0x43f3141444a43b9dd707b90,0x100100210100,[.raw 2 0x37dfddf 31 0x13f01350133060a3f053d0a3a0a360530052f021e04190816021504141917]⟩,⟨2,0x281fda12c378d48f45e168,0x112011000001,[.raw 2 0x35f5ffd 10 0x13a02013c0133012706]⟩,⟨2,0xfb40d383c804cd963f4cc8,0x112011000011,[.raw 2 0x35f5ff5 10 0x13002013d0133012706]⟩,⟨2,0x41a039f53e7ee2419940c,0x1001100111210,[.raw 2 0x1f5f577 12 0x13c01330127060137020604]⟩,⟨2,0x373cf663ef2cbcca16f1e3c,0x110010001112,[.raw 2 0x35f7f57 33 0x13d0135012706323f323e053d2d3a14392d365a33012a12191c150a1406126e19]⟩,⟨2,0x5acdfe7583db4d281552f90,0x210010000111,[.raw 2 0x3df7fd5 23 0x135021e3d053c0533232f232c012905250c140a116413]⟩,⟨2,0x20070b535a30b90f7fbf7cc,0x110020000101,[.raw 2 0x35fffdd 21 0x137020a3f05360530021904180214020e0a010a11]⟩,⟨2,0x2c0ba09c2ef84d963b9b342,0x110010001211,[.raw 2 0x35f7f75 12 0x13d01350127060133020604]⟩,⟨2,0xd0045524accf832e0b933a,0x100201111000,[.raw 2 0x37fd57f 21 0x13f02053e053705360533021b02190414020e0a11]⟩,⟨2,0x8dd59f34686426d6df6c58,0x1001120111010,[.raw 2 0x1f5f577 21 0x53f053e021902180414020d0a010a0f0137020604]⟩,⟨2,0x2c260aebbe4b0a750f12c7e,0x100201011001,[.raw 2 0x37fdd7d 25 0x139020a350f3305250a24021e021d021902150a14020d1e15]⟩,⟨2,0x456595568114a677d2f194c,0x1011010200111,[.raw 2 0x1d77fd5 28 0x29335029333042a0b29281d281a028416019615280f088113013f02]⟩,⟨2,0x2b4e2010e1d60e5c6236130,0x1011010201011,[.raw 2 0x1d77f75 29 0x53e053b053a0536052f0a230219041604140f13013f01350133020608]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4237.length) := [(0x2939d3df6b7bb0d58a0f84e,1,40),(0x6ea1ec4f68db6a8b5477db4,1,42),(0x1f2c204e8521e1734ebe7e,6,41),(0xdd39967890c689c68cddfb8,13,46),(0x812d83f3cf725a2f111394a,13,54),(0xa24debaf9274d48b46ebee0,13,61),(0x2f35d4205f13b52c0412a00,14,14),(0x5bfcf884eef5bda4b4a89b8,14,54),(0x754ae5b50a38f6ea7d791f6,15,62),(0x7fb87b3f1b6c9cc88570750,16,35),(0xbaeaf492148d041d0349a64,16,53),(0x1acfb0e27640080f659f884,16,54),(0x1a9ca0b2427672864b549e6,16,60),(0x9f503a1a08085fe34d2f262,17,51),(0x2a806e2b5db7d64a290566a,17,60),(0x10fd32cf2525046a49e40fa4,17,62),(0xa2eb91b9c66c301d4639602,17,63),(0xca278944c45d44e420f8bc6,18,51),(0x30759efdcdd229bea23b5c0,20,20),(0x33bb9b40a7d9675213e682,20,43),(0xf983d0ad9d22887394c0d5e,20,54),(0x26ba2b1fa39a1b7e90b3e14,21,25),(0x6e5db0b8f17f1d3fc7516e,22,43),(0x1ceb7c5858372618b7013c6,22,49),(0xe040dff286b77326cb2f804,24,25),(0x258f19611f68d3bebbe4426,24,59),(0x3244698756a70645ab993e8,25,25),(0x8f850d716e38b646da12f4,25,28),(0xc2d58a83a78a9ddc9392018,25,29),(0x18fa814323100228d41cb24,25,32),(0xc7936334ad717ab2406df0,25,43),(0x152ccc65380646bfa7064fa,25,44),(0x10b69074450bcaec8f4c4ba,25,56),(0xb07b0faa6063155fdcad700,25,58),(0xb0894a0155e4d2f9ea566f4,26,35),(0x128ab8d5a5c94b954af05f26,26,54),(0x6258f85dde16b253a3ed15c,27,54),(0x48ee187b5c5b2f527156520,29,29),(0x2dd97f4544a15d3db82c2e0,29,57),(0x4a14d63af7226bd924565ac,29,58),(0x6aa6eb4bf9f2c412fc6a2bc,31,52),(0x331c2af769bddd290833f98,31,53),(0x1868b22aef5e4a9f8f1beca,31,54),(0x3c01a349a75b376dbcf84,32,42),(0x164bf94b2ab7f454ff36cbfe,32,63),(0x3e368ba5f570250d85c178c,33,47),(0x21cd42fe3eed4c18984eba2,33,62),(0x1feda3d1e2d4b73b0af8304,35,43),(0xdba38c43ac829010728e3,38,46),(0x2926a14f225cc6b976bf99,38,53),(0x3e8f7777de821f75ac1b17,38,59),(0x1a75c2eb73c73d600c5ec40,40,54),(0x102a70ef49c01225e2a71c,41,54),(0xd3fe98b03220ff58decea9,41,56),(0xa300b7066a916b9ae4373,42,43),(0xc3a4c8842c6e96eb15c0c0,42,53),(0xbcd100ae8c9706e0936ab4,42,63),(0x539bb4ed90b42e48607af91,43,47),(0x202e769064f3d7d7a093307,43,49),(0x4e563371b97dd40a3d65b7,43,51),(0x2620a3adef42cf5b538301b,43,54),(0x1df163f2d8f99299fb1e040,43,58),(0x6bc1ad2093313c1ae123800,43,59),(0x1823b0d10bd905d01e37820,43,62),(0x39123410900335658383402d,56,56),(0xd4fd642670b6f111f02d055,58,58),(0xdfe525c811748627588135,60,60)]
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
theorem conclusion : AffineWireTree.Solves t4237 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4237

namespace W113Vega13.C08.N4238
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4238
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4238.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1839043298417c,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013802]⟩,⟨2,0x12af4ace6db3d0,0x1200100111100,[.raw 2 0x1fdf55f 14 0x13d01350133012f01270a013002]⟩,⟨2,0xc9aabe3657478,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13d0133012706013002]⟩,⟨2,0x43961c3be3e5c,0x1101001210001,[.raw 2 0x177ddfd 35 0x2ac3d643a4b3701af337d2f192e042b072a022903f42314201e193c1304bf1b012702]⟩,⟨2,0xa8023881d769c,0x1101001012011,[.raw 2 0x177ddf5 6 0x13c02013802]⟩,⟨2,0x69e02027626fe,0x110010000211,[.raw 2 0x35f7ff5 12 0x13502013d01330127020608]⟩,⟨2,0x9a4ba356447d8,0x210010000111,[.raw 2 0x3df7fd5 23 0x135021e3d053c0533232f232c012905250c140a116413]⟩,⟨2,0x6587c7e21e6c0,0x110010001211,[.raw 2 0x35f7f75 12 0x13d01350127060133020604]⟩,⟨2,0x2204a3bb406d0,0x110011021011,[.raw 2 0x35f5f75 12 0x13c01340127020608013302]⟩,⟨2,0x2ab32187c4722,0x120101111000,[.raw 2 0x37dd57f 10 0x138012f012e06013f02]⟩,⟨2,0x5244b23b25f34,0x1021010000111,[.raw 2 0x1f77fd5 10 0x13f020138012f012e06]⟩,⟨2,0xb3390e5b7ba2e,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13f02012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4238.length) := [(0x1689e2e077adcc,1,16),(0x5ba05de1d809c,1,38),(0x1e5d8ae85e56a,1,40),(0x20e74f8d8895da,1,42),(0x2727144b6306e8,1,47),(0x2b4d605d0ca9be,6,25),(0x6fe6c94f87cc0a,6,46),(0x618f5b83fe197c,6,52),(0x16d06fd9de311a,13,54),(0x2e3f3d127bbee,14,54),(0x4b38d66a2f88d8,16,35),(0xe388210cfd568,16,54),(0x2ef7636f845dc,17,54),(0x127f7e3abe6726,18,62),(0x47e11548da04e,19,54),(0xd1cd144dc78c,20,51),(0x1c4141c940f0f2,20,54),(0x622e896d5ab70,21,32),(0xa4e56e6f54db2,22,25),(0xfd36993ae2452,22,54),(0x13018700a832b6,23,62),(0xba0009e435c90,24,25),(0xa93fa7ae584e6,24,54),(0xba0d8c95df3da,25,25),(0x89f8f7aea83d2,25,26),(0x52c5b66a1cb5e,25,33),(0x47c6a04a8cbc4f,25,45),(0x4c50d20c8aa9a5,25,46),(0x6ba6bb033ab9cc,25,56),(0x1f77ce1c97df07,25,57),(0xb524238e4350e,25,58),(0x10e2632ac2d938,25,60),(0x44048f09901e7,25,63),(0x28628d004618de,26,35),(0x311b365f231612,26,54),(0x253f4e152a392a,29,56),(0x34d267eb055050,29,57),(0x1cd4b749d06424,30,62),(0x1a426f752f786c,32,35),(0x5ee0dda6abbfd0,32,36),(0xf57b2825146,32,42),(0x3cef5cdc678f4e,32,56),(0x46a84e1e9e8b7a,32,57),(0x2d37b7c316dd2c,35,36),(0xe8cc72ef4fcfc8,35,47),(0x5906946d0c31b6,35,49),(0xa26c910a925d65,35,51),(0x6bc7e580ac8237,35,53),(0x154094bb63768,36,43),(0x706af52f495bb,39,55),(0x8747e24493eb9e,39,62),(0x19ba60bff654c,42,62),(0x1da6bf08515325,43,47),(0x25f33ec8c76d0,43,55),(0xf2ec92487168c,43,59),(0xf96238269479,43,62),(0x1257e486da495c,43,63),(0xad1ab2f9f9741d,46,46),(0x3a26407a4437d7,46,57),(0x2915363ed28d97,46,58),(0xca3b2376248bb,46,61),(0x28dc018cfb774f,47,51),(0x45ed09df9e6788,47,60),(0x737b4f4d6c035a,51,51),(0x3e34b1461b1849,51,54),(0x740f3c633dd178,51,60),(0x58d4ed4dce6b5d,51,61),(0x16d3be998efffc,52,57),(0xb1e399edd6368,52,61),(0x24abc4764eb0f5,53,57),(0x1e9e8fe87b75d9,53,61),(0x102e074e784f90,54,59),(0x138c04aa51c400,54,61),(0x476dc6c3b1a965,55,56),(0x5126e5629ef15a,55,63),(0x2afaeb4b9730a4,56,62),(0x1e28638c1e3b1b,57,57),(0x8371e099578063,60,60),(0x1538c85d486859,62,62)]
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
theorem conclusion : AffineWireTree.Solves t4238 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4238

namespace W113Vega13.C08.N4241
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4241
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4241.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0xf441cc0541944ef771c3a,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013802]⟩,⟨2,0x4d254c162717b615c7014,0x1101001012001,[.raw 2 0x177ddfd 6 0x13d02012702]⟩,⟨2,0x868f054dbab0e0a125fa,0x1101021010001,[.raw 2 0x177ddfd 29 0x1440233f233c233b0f3923370226041e14190a180411060e5f19012702]⟩,⟨2,0x25d733fc9ef003a7a9ce28,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xd6a9ad2263c5060550ab8,0x100201011001,[.raw 2 0x37fdd7d 35 0x1390232404b3f02de3e323602de3504f133022a172901af275a1b03a41428100c8e19]⟩,⟨2,0x4e696933e976a2beff964,0x1200100111110,[.raw 2 0x1fdf557 14 0x13c01350133012f01270a013a02]⟩,⟨2,0x16564508ec3e757c0615a4,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x2446554fcb610f3b28c72,0x1002100111110,[.raw 2 0x1fdf557 10 0x13c0133012706013a02]⟩,⟨2,0xe7034a511ceb74fa60878,0x100101011002,[.raw 2 0x37ddd7f 28 0x13902029335029333042a0b29281d281a028416019615280f088113]⟩,⟨2,0x644452977dc232d5992ac,0x1001021010001,[.raw 2 0x1f7ddfd 26 0x14002193b14352d2c012b2d270a200a1e0a1b0a1a2610018c15]⟩,⟨2,0x18b345733e3e7ccbbf6cc6,0x1001021010011,[.raw 2 0x1f7ddf5 21 0x14002010405380a37052c021e021c02180410140f]⟩,⟨2,0x25f054baf2585df09ff12,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04012c02]⟩,⟨2,0x3ece81bb5052ccb4b3fda,0x210010000111,[.raw 2 0x3df7fd5 23 0x135021e3d053c0533232f232c012905250c140a116413]⟩,⟨2,0x5f881b80e09e71f3b13d2,0x110020000101,[.raw 2 0x35fffdd 23 0x137020540053c052f0527021e021d0219021802140a13]⟩,⟨2,0x93d5414dec37e2578ce4c,0x110010000102,[.raw 2 0x35f7fdf 27 0x13702053c0a3905360533052c0527021902160215021402130f17]⟩,⟨2,0x2a42f17ac330c01ed6b8,0x110010000112,[.raw 2 0x35f7fd7 31 0x13502053d053a193905380a360f33052c0a23041902160415061404121e1b]⟩,⟨2,0x33d0ea548db85306fd214,0x110010001211,[.raw 2 0x35f7f75 12 0x135020304013e0139013306]⟩,⟨2,0x230eb3cfd3cbe47b411c2,0x1001011020001,[.raw 2 0x1f75ffd 25 0x14002193c193b1933012b19271620021d021a0c1032013715]⟩,⟨2,0x13d3dd7ec78fc4693df4c0,0x1001011020011,[.raw 2 0x1f75ff5 27 0x140020104053d193b05391433012b1620021a04140a1014033215]⟩,⟨2,0x28a5037f8c647d57187b28,0x100102011001,[.raw 2 0x37dfd7d 6 0x13902013e02]⟩,⟨2,0x2f89e555aff5b69af22a4,0x210011000111,[.raw 2 0x3df5fd5 16 0x13e0139013506013b0133012f020308]⟩,⟨2,0x16d7a9cbee6e930b2ada0,0x20110101100,[.raw 2 0x3fd775f 8 0x13802012e020c04]⟩,⟨2,0x45644760cd89afb7853b0,0x111001020011,[.raw 2 0x357dff5 16 0x12e02014001350133012f012702030c]⟩,⟨2,0x12a370a6bd6cf0b4393522,0x10210101110,[.raw 2 0x3df7757 27 0x127020540413f373d053b05330a2d022a141d1218041402117d17]⟩,⟨2,0x8bae83278b56bbf218978,0x10110201110,[.raw 2 0x3dd7f57 27 0x127021e3f373d1e3a1e33012b012a012901aa230c130a11018c15]⟩,⟨2,0x778d675a04058f422aeb0,0x1000120111110,[.raw 2 0x1fdf557 16 0x140013c01350133012f02270c013a02]⟩,⟨2,0x727e958539509a5d4ee4,0x1211010100100,[.raw 2 0x1d777df 31 0x233e193d283b0f3a2d373233142f01263223061402110e1055190139020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4241.length) := [(0x21e0470fb29ed44c89854,1,40),(0x1d069482848074acdf52f0,1,42),(0x2a119fa7ced5978607973a,13,61),(0x1669d03d5e6bc8229c79ac,14,46),(0x523333ff42a27d4eafee2,14,62),(0x9d93ff54cb277010f1010,15,35),(0x392c5f80d90c7843d90170,15,61),(0x2c6faced8e74ddad69892a,16,47),(0x514e0ee4076354dd43feca,16,54),(0xcb299de327ce293cefa836,16,55),(0x582996bb23612f86f84f72,17,51),(0x1d2d73748f7a9f32b8d644,17,60),(0x46fc36c3161ae439508f8,20,51),(0x1a1e5d726442ee7f568e74,21,32),(0x428aef81e443d1c0add39e,21,46),(0x9115d339488aa67ae05b8,21,51),(0x7d99e2301164f1e698440a,21,53),(0x21ae5cd4b142bd0883d492,21,62),(0x42cd1b8040bf9778436dde,21,64),(0x4c37fab3d619a26699b062,22,47),(0x13ac381f324b194a4d7a7c,22,51),(0x1954dc319dcb2de37e28e,22,52),(0x3520093c10dbdcdeb9bf8,22,53),(0x68b78a15a7cc884025790,23,51),(0x22ed2012e200a8dddcfb8,24,43),(0x12cf2e0cb30d5dcb2f4a08,25,25),(0x3e34c5851ca692a0e6aa8,25,29),(0x3b24e6bfd1269759082cfa,25,64),(0x1d8b9e35afab716d8b9d98,26,35),(0x97206eb121821742f32ee,26,60),(0x2000d3239e96120e37c14,27,57),(0x5cc6007fa964b72d8797dc,27,64),(0x3504a202d09499801e741a,28,57),(0x6620edd79a5e8d42f1d64,28,60),(0x4608bf5978267c2891a9c,29,32),(0x8194bf5ec69cefa6229e0,29,33),(0x5d97717f97980acd7f5236,29,46),(0x30597a4169df5109a9d092,29,62),(0x5fae484e9f6b7f58981cc8,29,64),(0x8d8fab4b4f49e533dd660,30,57),(0x6a74ab5a872ad70a58aa,32,42),(0x485b88c6d745244594d74c,32,45),(0xa09351a9d80b4dbd0b4550,32,57),(0x2d5447870b18c4cb60ed08,33,51),(0x1af08bee582728fb4fefac,35,38),(0x2999f42df1f1dd5983b490,35,42),(0x19acf4974d59c7e5cff86e,35,43),(0x9a15733feb3612921c12e,38,51),(0x208da756fb9636eec7de5,38,54),(0x3b02dc63039deda795ab7,38,61),(0xd341226c09012b5ce49a,41,54),(0xe61dda627a75fa879a7ae,42,51),(0x676cfe2f66721c7932845,42,53),(0xa06aa60bbee5b6ff90449,42,57),(0xb8e26d331367b5f0f0,43,43),(0x189d272afa35718e6c269,43,47),(0x3734dd636d4ba9d5799f2,43,51),(0x62a413b085bcc29310e92,43,52),(0x40db543bad6ba2d01b407,43,55),(0x196d93993c6e6c6c8b3b30,43,61),(0x40b407c4e309ddb02fe4a,43,64),(0xf9334ed6cd94cdc8f114e,46,46),(0xae5edfe8a5654f84ec2a2f,51,54),(0x2d8b636558bff55503b1de,52,54),(0x9518bc43a5e015396a1eef,60,60)]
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
theorem conclusion : AffineWireTree.Solves t4241 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4241

namespace W113Vega13.C08.N4242
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4242
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4242.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xb03774fa0f6e7ada770e,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013802]⟩,⟨2,0x2f7a568bbda63bce4534,0x1101001012011,[.raw 2 0x177ddf5 6 0x13c02013802]⟩,⟨2,0x2f1504b3dd32c7f2eb84,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x6db9ca04ec6edf470528,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,0xbe467280575235a1f1a4,0x1001010210001,[.raw 2 0x1f77dfd 42 0x2f73d05bc3b02f73802c53704bf3301fa3103c22f122b0328039a195018501609c9190140013e013906]⟩,⟨2,0x4fa3bdf898ed5fa35e82,0x110010000211,[.raw 2 0x35f7ff5 12 0x13502013e01390133020308]⟩,⟨2,0xad5a75edff8254c995d6,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x472269537c7f67f4892,0x1002100111110,[.raw 2 0x1fdf557 10 0x13c0133012706013a02]⟩,⟨2,0x971b4aaaa39ec814e544,0x210010000111,[.raw 2 0x3df7fd5 23 0x135021e3d053c0533232f232c012905250c140a116413]⟩,⟨2,0x226865d2df6942b78970,0x20110101100,[.raw 2 0x3fd775f 8 0x13802012e020c04]⟩,⟨2,0x3302ad2bab1f37a5cebc,0x210010001111,[.raw 2 0x3df7f55 17 0x135020304013e013b0133022f012d020b]⟩,⟨2,0x898e02b42bfac7537a70,0x100201011001,[.raw 2 0x37fdd7d 34 0x139024b3f01e13e193601e13502de33012a0e296427321b0a180284140a10079d19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4242.length) := [(0xcb174b7aea8d8bce6ec,1,16),(0x4638da9418ade0e4b74c,1,18),(0x266e00d2ad309148f6454,1,22),(0x1006c9f711fc74ba93c,1,40),(0xad7f165d63910a0a13ca,1,42),(0x1f9c2d196e636b0e3730,6,29),(0x29bbf8ec0673a7cf1b632,13,61),(0x25ef8e7a8aeaf3d66a0,14,61),(0xdfccfce483f582cb4636,16,54),(0x268ac89dde0a5454f26d6,17,51),(0x344028bb088127ada35e,20,43),(0x11ecac29dba9aa240760c,20,51),(0x61308dac67c26fe72c36,20,54),(0x279f7b2a228c6b29cabc,21,24),(0x7ca602c9bed3b0092cac,21,25),(0x41bbf259329324596784,21,32),(0xbed0507b4702d66aaaa6,21,47),(0x1ebea0852827017424aaa,21,52),(0x4a72007d5350f5fe65a4,22,25),(0xa80e22b171108e59f8ae,22,60),(0x41362f73a5dc7bc83e7e8,24,35),(0x1019c049493d08eccd254,24,54),(0x178b74a2c48c063dc31c4,24,57),(0x194dcd1a392cafacef9f6,24,64),(0x829bea2e779277ce5794,25,29),(0x2c246635d5db50181fe4,25,33),(0x24e5e6adeba99ec9f46a,25,43),(0x7e46ca43430be6f11d2,25,44),(0x1436248cb33b26ff77b90,25,45),(0x14da7833defeadd5f0a86,25,46),(0xa04dbabccdcbae06093e,25,56),(0x4fc36d7b254f9cb7f36,26,54),(0x7c7336046214a38c0980,29,32),(0x17509986cd5894d59028c,29,46),(0xcab33fc01227ca9e9fbc,29,57),(0xd6c99c956c00b996da36,30,57),(0x16a83880b887d8300ac4c,32,35),(0xca9dbbf1ef02af064e80,32,51),(0x1e609c58bfb642286690,32,54),(0x17a0b46c03357255ffd06,32,57),(0x286f044fa1f874786172,32,63),(0x1921496796ee6d6e4ab0e,32,64),(0x45b758b4a44f9d31344,33,35),(0x775e0ed468ffefb4d6950,35,47),(0x4a15983bbc273cf4a3a46,35,50),(0x95398754e25c331d13bc,35,54),(0xd3b6f2b02537e1e65a98,35,62),(0x25ffbd0f3402adcfc19e4,35,63),(0x1fc9b4c9017bd8b66b7b,38,54),(0xfaa5ecb0ac477ab68350,39,63),(0x1bc32fd9f7c06b7a943,43,43),(0x336f9fd6e0b4b8fa08e5,43,47),(0xd57d7a5b91722384008,43,49),(0x1fa59f85630bcdf7f82a,43,55),(0x43b2fcb2a4f6840a7a6f,43,56),(0x6207e5bc44b6e1c5958e,43,59),(0x6efc750b8473af32a143,43,61),(0x89d88258b453a7570854,43,63),(0x1d400a2ba78a7a1f98a81,46,46),(0x2b8b20d026eb9c6e491f,46,61),(0x12a81267c1b5d2937e51a,47,53),(0x207e8dd96be7862770df3,47,60),(0x2ace8a7c93a618d661cd7,47,64),(0xb772406649ce26dbc15d,51,51),(0x2d0a5df07657e0ba68ac1,51,54),(0x43a41e8a06caa970409d1,51,60),(0x27be76b433e538495f4f5,51,61),(0xf9548c3673bdd1c495d2,52,54),(0x18b3bef21bbb7c7e11513,52,57),(0xe09152ec4a5484f3e989,52,59),(0x3c30f96d104cc463b587b,52,64),(0x10fc3cc481c861e24460,53,55),(0x3c711b915fe533a70b575,54,60),(0x14f6baec1f209f32c4973,54,64),(0xb4dbf71645c6421cfc0e,55,55),(0x1fce7f42504c875a38f35,57,57),(0x339e4e35d856217b63f85,60,60),(0x22f6c87ba7ccdd5d1c527,60,64),(0xc04e6a8ecba9212ae9ed,61,62),(0xd18318fcf66b4aaaefd0,62,62)]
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
theorem conclusion : AffineWireTree.Solves t4242 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4242

namespace W113Vega13.C08.N4243
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4243
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4243.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x41f03a16458b821f994f361e,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013802]⟩,⟨2,0x3dc95f424a53fda27b91b6f0,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xe7619dca4114afde4a628cae,0x200100111100,[.raw 2 0x3fdf55f 27 0x13f013901350133012f0a0a3b053a05360a2f02190214060e140f]⟩,⟨2,0x61251ee507fb0b139e0f9dae,0x1101001210001,[.raw 2 0x177ddfd 35 0x2ac3d643a4b3701af337d2f192e042b072a022903f42314201e193c1304bf1b012702]⟩,⟨2,0x4a175756f270edd9cbbb1196,0x1002100111100,[.raw 2 0x1fdf55f 15 0x13f013c013902330131020b013002]⟩,⟨2,0x4bdd24e0fcea5d6d1f5ff320,0x110010000112,[.raw 2 0x35f7fd7 31 0x13502053d053a193905380a360f33052c0a23041902160415061404121e1b]⟩,⟨2,0x24d993db39f97909c7853884,0x210010000111,[.raw 2 0x3df7fd5 23 0x135021e3d053c0533232f232c012905250c140a116413]⟩,⟨2,0x4368cd0312ea6e7885eabb3c,0x110010000211,[.raw 2 0x35f7ff5 17 0x13502013f013c0139023301310406020d]⟩,⟨2,0x11799fba3a565d4dcbcdadfc,0x110010001211,[.raw 2 0x35f7f75 15 0x13f01390135013202090133020604]⟩,⟨2,0x84cf0b6932bdcd17498f9d0,0x112011001011,[.raw 2 0x35f5f75 27 0xa3f0f3d0a3b053a053905360530021f041e021902141917013302]⟩,⟨2,0x48e4919517b4f324c26ca0f2,0x210010001111,[.raw 2 0x3df7f55 17 0x13f013901350132020901330130012f06]⟩,⟨2,0x2fcd37997749d953af2a5d3a,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x168025df3a433b9982623b24,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x154b0909eb80c1e320d111dc,0x100101011002,[.raw 2 0x37ddd7f 23 0x13902193f1933022b012a012914160a150a100a0e6413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4243.length) := [(0x29f5f3f5fb365d7462c126f8,1,42),(0x190960cc07772ca9e7c477ad8,13,54),(0x54d609e31a2acdb2467a2ba0,13,58),(0xa760facc252c5bdd872196a2,13,61),(0x193a012337ab395a43fb48f8,14,29),(0x1036bbf723ae3d2d8f2071a8,14,46),(0x8d7741508daac8fdf0b2184,14,52),(0x47dbe5ae7985145621a8b28a,14,54),(0xce9b63825603fcde8ab2ed86,14,55),(0x6b66f98cb69b2fa263246dac,14,61),(0x164a51137651de60ae91878c8,16,35),(0x2f25fc163bdc172d7944d3fa,16,47),(0x6f5888cc9fd4de4c354aa122,16,53),(0xa740f9d440392d05e3d203b6,16,54),(0x1ec7faf62bca0d6e90b34139c,17,35),(0x2df14cd84a96bf6de819010,18,47),(0x8af2838e94a25bff8c1b42e4,18,51),(0x2fc906910ab63d8594219140,19,32),(0xc53c4ce2094167bd96d3df1a,19,47),(0xe3708e422350328a736fc48a,19,51),(0x370d079f5517f1198ea510f4,19,54),(0x6a9ea8b77e046fb7267d8a6,22,43),(0x288a7020a1e62578c2402096,22,47),(0x19df65c2c0d877e9e6046cc8,24,25),(0x19433894a074e4ef3e702ab2c,24,54),(0x81891131a574d5ff1e668b9e,24,63),(0x2db0db99fb8fbe14edf54cb4,25,25),(0x3ebd48de3277f4a3d543ab30,25,27),(0x40459ea4f3c80429f1a90be,25,38),(0x1625ba33f0b57da3e33736a8,25,43),(0xbb8e2d5fb245be1beb16eea2,25,58),(0xe979b956adf8136c9d901dde,25,63),(0x5a4cbbc46f50fc7dc271739c,26,35),(0x3eab312a2d03fdb9fbcaf73c,26,54),(0x3aac02421859ea5a4ae6c766,27,54),(0xaa31fc538e280b1980e9562e,28,51),(0x10d66f209a8aad639c29c1d0a,28,57),(0x11ff6170c5d4dc5b0d0dd52b2,29,46),(0xa62991524e65efff65755122,29,61),(0xf8bad026a638135dd5c4baec,29,62),(0x98551d12ce8a8e8f650b6130,30,63),(0xf3a045d95e98af3df1b4f26,31,53),(0xf67f113e697c68cc61b60408,32,35),(0x16c1be7a8c2bfe7553644b2,32,42),(0x665575457c646e47033429ec,32,47),(0x15c37b67299ca3629fb97554,32,51),(0x463f7b2413bc6b90286bd1c2,32,56),(0x1bc1d8788715bc467cc1bf5c0,32,57),(0x4e09c84fc06168a80d009eca,33,57),(0x4e49bc0955bfb6a57e5a8956,33,59),(0x3060488e96be4b859a5d46a2,35,43),(0x29f7ef960552faa2b9c439c4,36,43),(0xa5bcaefde5e1cafddaa37ad,38,55),(0x1f485262959956acf68e6611,38,63),(0x1604ab988160bf2bb80f1f183,39,39),(0x102d8c4a77a4265956d1c387,40,54),(0x119d2c4dc833786b1a4bef20,40,57),(0xd074aff257c20f0a4d6630b,40,63),(0x3e417b5ba2cabcd6b560768,41,54),(0x14e8b25edc4481c9544fffeb,41,57),(0x18b25aac6e81311294bb86dd,41,63),(0xb01edea06afbb2e9ccd5f,42,43),(0x213b9dd5b8fc0d09810a35d,42,51),(0x17dbc0c8ea8de8ff16e3c076,42,53),(0x104e681c25d7a6dd530828c2,42,57),(0x4c775af3af882749dd269c45,43,47),(0x54f001502ca832bca671330,43,49),(0x29f6350575aee64ddf2ab01,43,54),(0x199b0c25f54cbf1bbcec908b,43,56),(0xac82f53a7cba17f767f9972,43,57),(0x6b9165073b272a7ddf75b8bf,43,59),(0x1ed5be13eef4c0d4112e6968,50,54),(0x64e77eaae17f8bc3540d2cce,51,51),(0x567958b4d829443ee2668ee4,54,59),(0x12a74ec64cc1c6df4a79d5b19,56,56),(0x1c7d2b268c299a1fa755b0a7,59,62),(0x12e46936b0849d0efb41b4c53,61,61)]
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
theorem conclusion : AffineWireTree.Solves t4243 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4243

namespace W113Vega13.C08.N4245
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4245.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x41bb7f8aff47c123edd0a7c,0x1121001010011,[.raw 2 0x177ddf5 21 0x3c3e1e3c053a1e3301280c140a0e0a0c3c11013802]⟩,⟨2,0x359c36fbb4d121ea1491ec4,0x100201011001,[.raw 2 0x37fdd7d 27 0x1390201e13d01e1330b2a022902261421141a01c8145a0d05d513]⟩,⟨2,0xeb20901e87f2ecc46f37efa,0x120001010011,[.raw 2 0x37fddf5 21 0x13e02053a053905331931142d01260a160c143711]⟩,⟨2,0x45b9869e50b8c03ef180b1a,0x100101011002,[.raw 2 0x37ddd7f 28 0x13902029335029333042a0b29281d281a028416019615280f088113]⟩,⟨2,0x3ee36a7fc27f955da054a56,0x1101001210001,[.raw 2 0x177ddfd 30 0x283e323c2d3a2d3755332d2f012a7823101902151e12040e01a519012702]⟩,⟨2,0x1ba39f46bc28ff88a4f3fbe,0x1101001010211,[.raw 2 0x177ddf5 12 0x13c01350133020608013802]⟩,⟨2,0xa87ae4bd656ce551e60cf98,0x210010000111,[.raw 2 0x3df7fd5 24 0x13502373c053a1e333c2f372c012819250c140a1101a513]⟩,⟨2,0xc3009f7b4aeddebaa6d8174,0x110001020011,[.raw 2 0x35fdff5 26 0x13e02012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0x43a60f53ad6f63db20787ee,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,0xee40c5291235e00ad7834a,0x110020000101,[.raw 2 0x35fffdd 25 0x13702053e053d053c05390530052f0219041804140a060a15]⟩,⟨2,0x4cd9b07118ca433b0802470,0x110011000211,[.raw 2 0x35f5ff5 10 0x1350206040133020304]⟩,⟨2,0x22ba87a83dbbdc727debe10,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04012c02]⟩,⟨2,0x125f92357376d40d192f4ae,0x1201100111000,[.raw 2 0x1f5f57f 14 0x13b0133012f0203080135020604]⟩,⟨2,0x327a7f8e5dd162899a0d348,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0x60adb707d15d31a55d1bb04,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1330203040135020604]⟩,⟨2,0x396c040ddcf8163061bbb32,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0xcccb56bb1f439491994fde0,0x100101021001,[.raw 2 0x37ddf7d 25 0x13902283e0f350f3301260a23041a061906180e14020e2315]⟩,⟨2,0x3944ebddb2e2659212778d0,0x210010001111,[.raw 2 0x3df7f55 12 0x13502030401330130012f06]⟩,⟨2,0x36255cecc639af96623217a,0x20110101100,[.raw 2 0x3fd775f 21 0x138023c3e1e3c053a1e3301280c140a0e0a0c3c11]⟩,⟨2,0x1ff27e306f525ba79f82576,0x20100111100,[.raw 2 0x3fdf55f 25 0x13e013801330203080a3b053a05360a2f02190214060e140f]⟩,⟨2,0x1683177a752d7e8e6cd7266,0x1101000210001,[.raw 2 0x177fdfd 16 0x13b013901330223020c0a0127020604]⟩,⟨2,0x4b48ebd55aa2120c912b870,0x10110201110,[.raw 2 0x3dd7f57 30 0x12702283e323c2d3a2d3755332d2f012a7823101902151e12040e01a519]⟩,⟨2,0x31d0d34104ac58fff767b52,0x10100121100,[.raw 2 0x3ddf75f 29 0x13e01380133020308053e053d053c053b0539052f02190418040e0a13]⟩,⟨2,0xaffba8c8bbf42ed7821ea4,0x1011010120110,[.raw 2 0x1d777d7 25 0x283e0f350f3301260a23041a061906180e14020e2315013902]⟩,⟨2,0x780fc97e50139cbf2901c8,0x1011010100112,[.raw 2 0x1d777d7 28 0x29335029333042a0b29281d281a028416019615280f088113013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4245.length) := [(0x73897e16790d18ed5820e88,13,22),(0x87569882a0e4c5c62b70090,13,60),(0xb23da91b39c2be48730b178,14,14),(0xe333a3867ec8e7831c60db4,14,25),(0x997e3cac580369ecfcb590,16,17),(0x258d73d0ba47c1474b3bb08,16,22),(0x18eafd0b92b401ffb24188c,16,32),(0x104d380f8de4da58e2c3c986,16,50),(0xed1d9f04f7aa2bb44aefc88,17,17),(0x7be896a417303cd74d36630,17,18),(0x5c631de94e8f83d0f1a4a48,17,19),(0x145b086c47fc69dd6f101d8,17,47),(0x34d3f54b59f51bdbb4eedf6,18,60),(0x27480309b433ec71255fe2,21,38),(0x14f331a2c11061a4b5324ca,21,41),(0x1bc1a1a3c7789db264506c,21,42),(0x63366493ddd48b2237154a4,22,47),(0xcad3ec8116edd43ed99dfbe,23,51),(0x49cfcdf7beb956c2a8afd16,23,59),(0xe746f412a09da48d9f95764,23,61),(0x31de435c066c6c293e2c010,24,25),(0x1e4821bb9637b267305749c,24,43),(0x63b987aa67e3d1bc7491238,24,56),(0x2b10396c93c4473ed7f0,25,26),(0x4a558c4597586b54cc222ac,25,27),(0x26cb4872f24bc5e1d33683c,25,43),(0x140e44241547d3be9651e6d0,26,35),(0x10afdf06cbfddff39a8a769e,26,47),(0x62e7d8f98ccadaf2f03c55e,26,55),(0xa8f27d4ccfdfe3ec3da1c2,27,61),(0x646c93fab09dd7fbf7e3b60,29,29),(0x8cbb781e37cdddddf0106e0,30,30),(0x267598083348d4dff60880,30,42),(0xdf76799dbcc76129de5364,30,43),(0xa444bee63a04e738d08bd4,31,32),(0x13e6a95a6367756268773a40,31,55),(0x7637f2def853ebfe022d0e,32,42),(0x63e2627d21c43296b03a1bc,33,47),(0x3c2e0902296cdda78161988,33,55),(0x3505568cbcb72559cee45f6e,33,62),(0xbe4834d3b557f745a43216,35,40),(0x30fcc32c522601d7992daca,35,41),(0x3d5ebd7b168115124865492,35,42),(0x1dd212e158f05581573e84a,35,43),(0xc2e8d84143fc818f4047e8,38,51),(0x625b530cd105b95d4baac7,38,54),(0xb1a104d67123cf8381755c,38,55),(0x1bf97617901eaa0149fa203,38,56),(0x1e62fe83860ed08c1a7feea,38,57),(0x148557a1d1151b3ef4f1438,38,62),(0x907983d6402c3c3137a17,40,51),(0x124cfe7a28ede4cde56be2d,40,55),(0x7ce4d4491f9e573b65867b,40,59),(0x1694cb668f003ed9d7253bc,40,60),(0x188532a5c774241907c4cf2,40,62),(0x563f9ce7292394398a649c9,41,57),(0x12e5e4a970e1738c57e9a95,41,60),(0x234dfe65559bcd7db3b60a7,41,62),(0x34c4536c0295441b41654a,42,47),(0x1fdec57f86baac96bee2e1a,42,61),(0x234ef78999d2b87f333c70b,42,62),(0x109a9478d1b213dc9365e59,43,44),(0x5c4cba6b0c335a60c3e55f1,43,47),(0x5911405bd4089145ec1626e,43,55),(0x1c23c7d0e0e18f7fe2b1cfb,43,58),(0x757a68d32d81e8ec8f36d9,43,59),(0x4425c25f364a6420da6ec51,43,60)]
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
theorem conclusion : AffineWireTree.Solves t4245 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4245

namespace W113Vega13.C08.N4246
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4246
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4246.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x18e960d247f7bdc9f8f7c2,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013802]⟩,⟨2,0x1a22147c2037776efeac0e,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,0x11811e58718532ee80cf5c,0x210010000111,[.raw 2 0x3df7fd5 24 0x13502373c053a1e333c2f372c012819250c140a1101a513]⟩,⟨2,0x22f6b210069e3208d918ee,0x110201010001,[.raw 2 0x35fddfd 25 0x13d013a0139013701360133012f012e0211013e013d013c06]⟩,⟨2,0xba01e15376d3324e08136,0x110201010011,[.raw 2 0x35fddf5 27 0x233d0f3923363235372f012b0620021e241d0619080e7d17013e02]⟩,⟨2,0x9b98499171bb3fcd04a94,0x110021010001,[.raw 2 0x35fddfd 12 0x134020604013e013d013c06]⟩,⟨2,0x5cb624f32bc671bc66b48,0x110010000112,[.raw 2 0x35f7fd7 29 0x13502053e053a0f390a360a33052c0a23021902160215021402121419]⟩,⟨2,0x33da067e8204e56648fe8,0x110010000102,[.raw 2 0x35f7fdf 27 0x13702053c0a3905360533052c0527021902160215021402130f17]⟩,⟨2,0x33c94ba06b7fe7009bbb6,0x110011000211,[.raw 2 0x35f5ff5 10 0x1350206040133020304]⟩,⟨2,0x5d86dd6a2decdaf7a32,0x210011000111,[.raw 2 0x3df5fd5 14 0x135020604013b0133012f020308]⟩,⟨2,0x1e99819a12568abd5c614a,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x13b9c650e6200970e838c,0x20110101100,[.raw 2 0x3fd775f 8 0x13802012e020c04]⟩,⟨2,0x5ffbea98e5af5d488183e,0x10110201110,[.raw 2 0x3dd7f57 19 0x12702193c193a1933192f012b012a3223320f]⟩,⟨2,0x8793b3f497e9891e6b05c,0x100201011001,[.raw 2 0x37fdd7d 27 0x1390201e13d01e1330b2a022902261421141a01c8145a0d05d513]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4246.length) := [(0x1a52bd5233c97ce872bce2,12,43),(0x271e5851b2d8b878ae0a0,13,25),(0x15556a82ce86e66f1bdcfa,13,57),(0x309e43bd700af5e145e404,13,60),(0x4c19be81b901f2c839b4,14,25),(0x43d84f4ba8982108eb840,14,54),(0x2a5fcdd490e71500400ff6,14,55),(0x14f61d2055451ae4d8e14a,14,60),(0x81905a62e6d32d5d39b6ec,15,35),(0x12ba77a9c6571c962708c6,16,47),(0x10f7973542292dc7eca8e4,16,51),(0xd67040258c7b597643a2e,16,54),(0x12914b87d95d0399609178,16,60),(0x14d2e0fd67f8244975b140,17,35),(0x304fba461ac577be4e0b9c,17,51),(0x1ffc815201e6a488752786,17,54),(0x3df451fc1707566d02fab4,17,60),(0xbb1c41cbc38e2c4453b18,18,35),(0x22dd98a2d1ef4b134fe498,19,35),(0x1a9e6161c810dee7c6fe56,19,54),(0x1a70ca11222adbf0406378,19,60),(0x20fa7dfb7347f516de958a,20,57),(0x83af9c30d0bb1da0a38,21,32),(0x4e41047b8a2f0b1bf2474,21,46),(0x92c1154cba46c8a6c3cf0,21,52),(0xd1ab8ff6b732f6093af78,21,60),(0x227234a8b236efa1659564,22,32),(0x106914232ecd2a588f034,22,43),(0x18e7de3a577530a1a1a74,22,47),(0x3ad061939afd8d1d15e65c,22,54),(0x4a57f15ad79e9e11b2480,23,61),(0x1904aceab1719464a45094,24,51),(0x491a9f77dae13708b05ce,24,61),(0xd6693dd8d64ace40334d8,25,25),(0x32ef511c6ec3ea81da858,25,27),(0x9338310a1f18050d08494,25,29),(0x12406c328a9c293bf02a6,25,38),(0x32f26db2482f3b17c232c,25,43),(0x119f1691a4848829f766be,25,46),(0x277608063435d2d61dfede,25,58),(0x10422e8f38f399569a1a6,25,59),(0x2c40eb10ffd7394e0a4282,26,47),(0x3526fc727622dc11295288,27,61),(0xad6d719315251b3ad38ec,29,29),(0xc4a50f161302cda6dd90a,29,46),(0x5e94427df89f644db5d4c8,29,57),(0x135cd0f262acb1ebfcfa0,29,58),(0x17891afee4331245f4c08,29,59),(0x5d807a054b8cca86c8d2b0,30,57),(0x2deedf8371a82dac8fa4f8,30,61),(0x141ca6f33db1081baba5ae,31,55),(0x56c63be5aa886a44f14be,32,42),(0x26fd1717e8d20a4d7dd3a8,32,47),(0x8323b7d0f89524d41a101a,32,57),(0x2043fe1f04996061a63944,32,62),(0x41673ffd3440f63d859088,33,35),(0x1d3ffb9d65ef2a1d305196,33,47),(0xa22833ae4cb95a90c81b6,35,42),(0x8316f85dbe99cae81ee6e,35,43),(0x3120c32e1c09c33e87c20,36,43),(0xa5063458b9d06bfe70314,38,57),(0x18d732790e436899b6b6,42,43),(0x35354efda4011ce5272e1,42,46),(0x1b43c340a075d04a2e9e4,42,54),(0x2fd3ec90d7187a435b70b,42,55),(0x39e49078e428cafac491,42,60),(0x4efc4a4a8c830c072f5f0,43,47),(0x27f0cb26e2c5cb8ccd8bf,43,55),(0x1defffe949363bf7b61972,43,57),(0x98382cf809d835a65933b,43,59),(0x1b6c6fdcdb9d6a74c4af00,44,61),(0x226268e8242d9d59baf545,46,48),(0x4e1714820ba7a53fff3410,46,58),(0x898b07f13ecedb345eeb8,47,50),(0x222aa05a4a2a108c43e7c7,47,51),(0x29657af6ba7569767c6bdf,51,51),(0x18c70f8877c0d34702cc5c,54,55),(0x1417a56166d831bfb81fc0,58,58)]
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
theorem conclusion : AffineWireTree.Solves t4246 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4246

namespace W113Vega13.C08.N4249
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4249
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4249.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0xeeddc2653758ae406bc42,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,0x15bf0423c959e070bfe6ca,0x1121000010011,[.raw 2 0x177fdf5 16 0x13e013b0133020c02030a0138020604]⟩,⟨2,0xc1f8ac2ecb847ad9933c0,0x1200100110100,[.raw 2 0x1fdf5df 12 0x1350133012f060130020304]⟩,⟨2,0x7b77fe611eb28efe48b834,0x210010000111,[.raw 2 0x3df7fd5 19 0x13502053d053a0a2f052e0219041404110f0f]⟩,⟨2,0x4a841ab26302442e29eaa,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1330203040135020604]⟩,⟨2,0x27d436177ef961c7716962,0x110011000211,[.raw 2 0x35f5ff5 10 0x1350206040133020304]⟩,⟨2,0x2c7cad746862128faa828c,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x2d57828c87ba904f5ad664,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0x500f33aae88faec8acc948,0x110001020011,[.raw 2 0x35fdff5 26 0x13e02012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0xa0633b555d64daa07db906,0x120001010011,[.raw 2 0x37fddf5 30 0x13e02053d143a053805360a335531462d0326021820162614041101b919]⟩,⟨2,0x187186e0cda579c041f142,0x1101001210001,[.raw 2 0x177ddfd 23 0x53e053d053a0a33052f142302190412040e1413012702]⟩,⟨2,0x382226ea8726cb45b78c6e,0x100201011001,[.raw 2 0x37fdd7d 34 0x1390201c83c7d3503c2330d2a02293221321e1e1d501902e8141e1001820d08cc19]⟩,⟨2,0x12f2cc54751f2f2c79a20,0x112010000011,[.raw 2 0x35f7ff5 10 0x13b0201330206020306]⟩,⟨2,0x3f312fe0c10c64f9a7038,0x110020000101,[.raw 2 0x35fffdd 23 0x13702053e05390530052f0219041804140a060a010a13]⟩,⟨2,0x885503274a23cd7447a38,0x1200101111000,[.raw 2 0x1fdd57f 8 0x12f020135020904]⟩,⟨2,0xcfe08b842b8565a9de29e,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04012c02]⟩,⟨2,0xe8abcf167b20911e343da,0x1201100111000,[.raw 2 0x1f5f57f 14 0x13b0133012f0203080135020604]⟩,⟨2,0xf0c1f7d834072fae2a64c,0x100101011002,[.raw 2 0x37ddd7f 28 0x13902029335029333042a0b29281d281a028416019615280f088113]⟩,⟨2,0x1d452e2c68ebadbb463848,0x1001100111210,[.raw 2 0x1f5f577 12 0x13302030201060137020604]⟩,⟨2,0x4c69aef6861dd13e4b726,0x100200011001,[.raw 2 0x37ffd7d 41 0x13d0203903c04f13608cc33162a1c2603d61e01be1d3c1b03b8193c1504d81402fc0e0cc00614f31b]⟩,⟨2,0x5cfa5107a80fc81066202,0x120010000101,[.raw 2 0x37f7fdd 25 0x137020f3e053a05360a33052f052c021908140a0614030f15]⟩,⟨2,0x1a7adb5e1c9c16907fb542,0x1101021010001,[.raw 2 0x177ddfd 19 0x53e053d053a052f02190418040e0a0f012702]⟩,⟨2,0xe4639ab6269d04e3e8edc,0x20110100100,[.raw 2 0x3fd77df 10 0x13c02012e020c020306]⟩,⟨2,0x2264b4ae0614d33bd897d6,0x10110201110,[.raw 2 0x3dd7f57 23 0x12702053e053d053a0a33052f142302190412040e1413]⟩,⟨2,0x1b0bfa85f9aba847be25c6,0x20100111100,[.raw 2 0x3fdf55f 25 0x13e013801330203080a3b053a05360a2f02190214060e140f]⟩,⟨2,0x1eed455bd7f58e903ea046,0x20100110100,[.raw 2 0x3fdf5df 25 0x13e01380133060a3b053a05360a2f02190214060e28031411]⟩,⟨2,0xaaf6efc526e63730de74e0,0x200100011001,[.raw 2 0x3fdfd7d 34 0x13d0201823e5a3b7833322f0526052501fa234a1e34193e142a1110107c0e02fc1b]⟩,⟨2,0xf927045cf69ea013a4c0c,0x10100121100,[.raw 2 0x3ddf75f 27 0x13e01380133020308053e053b0539052f02190418040e0a010a11]⟩,⟨2,0x11bb1ad7428531f3f61714,0x10100121110,[.raw 2 0x3ddf757 25 0x13e01330127020308053e053d053a052f02190418040e0a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4249.length) := [(0x5211bbe4ac3ebbd283e9b0,13,14),(0x2c4451fac1d5029d55c258,13,22),(0x268dc02449002ec5180224,14,14),(0x1564c9396c7e4f79168390,14,25),(0x5aa5a83a32aebfc1f4160,14,40),(0xaa4f75d3e0e6197792ab8,16,17),(0xfae1ad644512af057f094,16,21),(0x184223322a6b516c600cf4,16,32),(0xc355f3da974289ae53c6,16,47),(0x49b677a229ce83bff5d53e,16,50),(0x82b6a3962103fd9074fbc8,17,17),(0x6bcef921f0482a48ed0c3c,17,19),(0x7dcc0b007a7aa86e54ae8,17,43),(0x6eaaccf2e49486895665dc,20,60),(0x4d1d7e0a84214d372b2b4,21,42),(0x8d7f5b9de15fa1b2fc814,21,59),(0x47ea45f3451de3dbb578e,22,38),(0x71dfaa8d04776c9fd65284,22,47),(0x1b1999a6e1aad3cba3302c,23,51),(0x286ad76acf798e7db2940c,23,60),(0x4d1180a01e3a7fa2163d0,24,43),(0xf9b025f4e9ee6aed1b3956,24,60),(0x36b6c7c013e9c9e98a87e0,25,27),(0x4880018d0234dec117a6a,25,38),(0x21506dc04864fbde479506,25,43),(0x409a1f402a7b1248af03cc,26,35),(0x2083bf6907e8d915c42f7e,26,47),(0x14ee7ffa39b491224ec7d4,27,58),(0x74db378ddb712759252550,27,60),(0x3af7c707d639755bd69fc0,29,29),(0x17175bbb3e4adee41a9dfc,30,30),(0x169bb636af7821a6d23ac8,30,32),(0xd149e047581f3ff9a77a8,30,33),(0x727f7b20ce76ac80f42cc,30,42),(0xb8d42c31baa95e3be5f536,31,55),(0x8244eccf02ef2474c20124,31,62),(0x2fa67ed79d3890c0a97808,32,32),(0x12c440b3943dce66e11a294,33,62),(0x1e460cd76fb902bbb06876,35,38),(0x4df6841259cdc4cd62e5a,35,40),(0x1c5415d590201b321df700,35,41),(0x32c8344d8cf2731dc681e4,35,42),(0x23cd6574ceb30655a61726,35,43),(0x7d1dd19e3685e15b6832c,38,51),(0xa33cabb6e138041216630,38,54),(0x73398ab08bf139e9e7a0d,38,56),(0x2703ecb8b48eb33895c785,38,57),(0x114c5d8d0f673323cf4b43,38,61),(0x7c31d67d04983fba5b633,40,51),(0x4c6b3a5ce0da6715bddb3,40,59),(0x15e2194c9403305237a39e,40,62),(0x1950f1ea5eebe039849400,41,57),(0x1337fe06806872ca3c2c2c,41,62),(0x711d5ef4567b9cbb7a001,42,47),(0x9e5c5cb00e971c4701d63,42,60),(0x11ccd51c8e49ea62afac09,42,62),(0x1327ccaf8bbf9b4763d195,43,44),(0x39f7491798bd93a0ef2e7f,43,47),(0xd7fc23d7645aebe0894c1,43,53),(0x2db6a3cf90021e7baad57e,43,55),(0x9dbc3840444a57fc0e497,43,59),(0x11409161a34f3d7024f4e3,43,61),(0xd794404bfb450194932af,43,62)]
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
theorem conclusion : AffineWireTree.Solves t4249 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4249

namespace W113Vega13.C08.N4250
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4250
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4250.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x117715aba57e0bcd698fe,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,0xbadb64fcd7c8d701780,0x1002101111100,[.raw 2 0x1fdd55f 10 0x1330206020306013b02]⟩,⟨2,0x256d695e5975018c7abd2,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x31b9a5fcfac3275572164,0x110201010001,[.raw 2 0x35fddfd 27 0x53c053a05390f370a3605330a2f0220061d02191915013e020104]⟩,⟨2,0x846846b3c925c1d4c3b8,0x110201010011,[.raw 2 0x35fddf5 19 0x5360a35052f0a240220061d0219140f013e02]⟩,⟨2,0xda81db519f92fad7271c,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013802]⟩,⟨2,0x6f64cbe3a2d63e825aa4,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xacd809c87c33b50e2054,0x1200100111110,[.raw 2 0x1fdf557 14 0x1350133012f020302010a013a02]⟩,⟨2,0x935cc77b5f95471a79a,0x1001100111210,[.raw 2 0x1f5f577 12 0x13302030201060137020604]⟩,⟨2,0xd4575e5d75d52abb928,0x110010000102,[.raw 2 0x35f7fdf 27 0x137021e390f360a330f2c0619081604150614041302111e012817]⟩,⟨2,0x1f7f7bf174768c0f3da18,0x210010000111,[.raw 2 0x3df7fd5 19 0x13502053d053a0a2f052e0219041404110f0f]⟩,⟨2,0x436851a7ea973a34275c,0x210011000111,[.raw 2 0x3df5fd5 14 0x135020604013b0133012f020308]⟩,⟨2,0x12dac1896d18ad858a8c,0x112011001011,[.raw 2 0x35f5f75 8 0x130020304013302]⟩,⟨2,0x6e8f7efa68b93b7cf330,0x110021010001,[.raw 2 0x35fddfd 10 0x134020604013e020104]⟩,⟨2,0x9e07b54e7c214580e882,0x110011000102,[.raw 2 0x35f5fdf 25 0x1370206040a3d05360533052c02190416021402130a010f13]⟩,⟨2,0x858c471408b394414450,0x110020010001,[.raw 2 0x35ffdfd 10 0x13402013e0206020106]⟩,⟨2,0x862af43ea800d3f49876,0x20110101100,[.raw 2 0x3fd775f 8 0x13802012e020c04]⟩,⟨2,0xdd03d71cb1bae5c6602,0x1101201011011,[.raw 2 0x177dd75 23 0x53d053b05390536021902140411020e0a010a13013c02]⟩,⟨2,0x1ed8209f8acba0cc04c6,0x100101011002,[.raw 2 0x37ddd7f 28 0x13902029335029333042a0b29281d281a028416019615280f088113]⟩,⟨2,0x7cf1b05c55ed70e74c98,0x100101011012,[.raw 2 0x37ddd77 30 0x139020104193c323a01af3701c833192f012b06285a164615320c039015]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4250.length) := [(0x14130c22377cbbeb77604,13,25),(0x330c8f0567cf27f1d00,14,14),(0x2de4a33d18cdb1332b86,14,43),(0x1c8b2f9d1c14da2250554,14,54),(0x3677e1fa5b29d5d69de70,14,55),(0xa79776c0b37f4f4eb592c,15,35),(0x14f7f307155f41dea47e,15,54),(0xb93a2e898f29398d98b4,15,61),(0x23e063640c0abe2a91788,17,35),(0x19fb2a9a5fadcc6048d0a,17,47),(0x579c520814b2aefadeb2a,17,51),(0x116cf59c15e5509198b2e,17,54),(0x6420b67d2c6079d53e1b8,18,35),(0x385dece9fe9d00826876e,18,54),(0x402dcf82e5c9092dc3cc,19,32),(0xc7545309d4c95434e64c,19,35),(0x1ee9709315dbb5490a07c,20,51),(0x3d86a967588b5bfe2982,20,60),(0x2b3e812dc0fa3b8a0054,21,25),(0x25bad699ca0db9e3ea430,21,32),(0x2a71337ed38aa8074c030,21,52),(0x1ab1eeebf8c7f461f25f4,22,32),(0x83404f8e045d1f0536de,22,47),(0x3aade481bc2fdeb4857b4,22,54),(0xb858c2c8d7a869cc26c8,25,25),(0x447dc8e30e43fb6cba,25,38),(0x3eba0b96732413fd24c6,25,43),(0x14dbf484be16dc565cd2,25,54),(0x130f42a40356aad573356,25,58),(0x2774e079395602472997c,25,60),(0x7e16a17544f56c6ebd0e,26,47),(0x3a9d1fd37ebc29356fd6,26,54),(0x2af8d83fc4e18acb3f916,27,60),(0x19591e42be8f3fcb2f0b8,29,46),(0x1b95d69f4ff4d71e62d2,29,48),(0x74faa3a00c1162c3cc514,29,57),(0x184e367edb94be2073e32,30,61),(0x8999e26125a71e02ec82,31,53),(0x280636eeb8011d2e1f09c,31,60),(0x28a2770be32490a45560,32,42),(0x1cfba3ae09b9d8f8f5664,32,47),(0x4c2e7867410e5acfe9b5a,32,57),(0x46ddd152fc5a27d53b6c2,32,61),(0x312f6b6c9c745ffa58504,32,62),(0x3155ee46b4a7bd5b10b4,33,35),(0x71df979a47eee9873374a,33,47),(0x2d148228d681c5849710,35,41),(0xdfd3034db4a5b3a134f4,35,42),(0x4570ca2cd4b3aa71b638,35,43),(0x5cd0f0aa7e078e73ae362,35,54),(0x97bf56d03b68fe5f8767,38,57),(0x660333f3ec9c2362b022,38,61),(0xf1d06d50220034fd6b83a,39,57),(0x7f2ae3a2e341f323e59a9,39,60),(0x65cb41054c60e992f21b,41,61),(0x8b2a721318a66590df53,42,46),(0x3e211f888c99f9517b59,42,54),(0x7d629a35d3dfdf6a912a,43,47),(0x114e1d7fe495bbd599f4,43,48),(0x23f962e23b1d5bf563c9,43,54),(0x143a1e3a08fe52cc79bf,43,57),(0x83a40937d8c24a8866ae,43,58),(0x19e54fde2f078771b621b,43,61),(0xbbd9d0fd6e35bae2429f5,46,48),(0x390bb28bc80de65abd0e4,46,58),(0x4d1fca05b39dfd336f0c2,47,50),(0x2d6e37fd3db4edb891a87,47,51),(0x229525291b2b567d3f88e,50,50),(0x3a07a50e2820efb17fecf,50,55),(0x1aa3f623d1632a8bdcc8b,52,57),(0xcd0afef2b9f217f5a946,58,58),(0x625f1c2c3732a7509f2a2,60,60)]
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
theorem conclusion : AffineWireTree.Solves t4250 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4250

namespace W113Vega13.C08.N4253
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4253
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4253.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3ba6c46834d20e52e7e,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013802]⟩,⟨2,0x2a677c88b31aa8149de,0x1101201011001,[.raw 2 0x177dd7d 12 0x12d020c020306013c020104]⟩,⟨2,0xb000a23b3a07f144df6,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,0xb45535c245d6c44f0f2,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x688b3e8ba6c033522c6,0x110010001211,[.raw 2 0x35f7f75 12 0x135020304013d0139013306]⟩,⟨2,0x85fa015696245f403f0,0x210010000111,[.raw 2 0x3df7fd5 25 0x135020a3b053a053605330f2f052c0219021406110a031915]⟩,⟨2,0xfb4400c6fe04825b90,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x53df3361a6889bacf0,0x1101021010011,[.raw 2 0x177ddf5 12 0x13f013e012d020108013802]⟩,⟨2,0x240266d6a63d0e1f46,0x110101020011,[.raw 2 0x35ddff5 23 0x193e012b322402210a20161d0219021028015013013f02]⟩,⟨2,0x2f0c31db22dc0bee9be,0x110011001211,[.raw 2 0x35f5f75 12 0x13d01390135020308013302]⟩,⟨2,0x300240ebde34213b504,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0xa9018c6add28fe9f66a,0x1001010121100,[.raw 2 0x1f7775f 23 0x13f02193e012b322402210a20161d0219021028015013]⟩,⟨2,0x34365f2020ab1bd2ff6,0x100201011001,[.raw 2 0x37fdd7d 30 0x13902193d283c19355a3303290a21061d0a1b101948141010100e01f519]⟩,⟨2,0x5edd6013fa0a68378c0,0x100101011002,[.raw 2 0x37ddd7f 28 0x13902029335029333042a0b29281d281a028416019615280f088113]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4253.length) := [(0x37ba155e5412163e5738,1,20),(0x191f0449816771e30438,1,22),(0x5dc29b0f3c47fa5eb98,1,23),(0xa34cd02cadfff2e29ea,1,42),(0x5e01587f58939d331ba,3,43),(0x16e23c3f47dd6d6c457e,3,52),(0x443582c27dbb7c0cf2,12,43),(0x62d119430a3dfc84268,13,54),(0x7a52f3ad484c7958daa,14,63),(0x6d2813eac24d21c117f8,16,35),(0x1168a615d1585ef2ae1e,16,57),(0x4e2519c38c03875ea3c8,17,35),(0x2f7bd064d41bc9c6e0,17,51),(0x4ea08cc64a21d2c83cc,17,54),(0x293aa134fc3ef7a80fe,18,54),(0x704ba03f3856977657c,19,35),(0x76434907908bef93f9c,19,57),(0x214ff3c023c4951e81c,20,25),(0xb5e58a8988c2356f2d6,21,60),(0xb08b58cbb503688494,22,25),(0x8a6329bbb1938f9d1bc,22,32),(0x1bb551f4aff09b1671e,22,43),(0x5b481a85859fafe5944,22,60),(0x2acef92a7c9bed4c8ad8,22,62),(0x61f2ca5568fa0714e54,22,63),(0x3925451947c2937b1a8,25,25),(0x155282c4d94f37c8acc,25,43),(0x19e7c7277ea5236e19d2,25,46),(0x9a410e990d2c3b26d2,25,56),(0x1522b043a2b2b59f7096,25,58),(0x15964b5d4e461d12baa,25,61),(0x8e2f1ff0376276a59c8,25,63),(0xa673b2bca5d953ae338,26,63),(0x23e7212c4655784300,28,57),(0x1a6c2c4c1bb68cb183b8,29,35),(0x312be651c5db2f9defc6,29,46),(0x1e59491bd7f6a67ffd4,29,57),(0x1923c251c2deb79facf0,30,57),(0x15ad6d233744115c78dc,32,35),(0x2b2a48a13603816befa,32,51),(0x1e4440bdfb0823496db2,32,57),(0x633fc6dc5a174843d3c,32,62),(0x13c67441c4150c52d8,33,47),(0x1d1618defcde53344be,33,57),(0x12c32ccae1ac7770c902,33,62),(0x85c320ac28fbf11f1e,35,42),(0x3ea432c1a127c6836ce,35,43),(0x4490f259027b5a9eb4cc,35,47),(0x223b18eecddbc87f0720,35,51),(0x555393c66a2c3b778e16,35,62),(0x4c917400178712b47951,39,60),(0x3726796485d22241767,41,57),(0x2e3c814f980f3301,43,43),(0x16c19ccb89d36aa0368,43,51),(0x16a7f8e4a0b342c7732,43,57),(0x13a6b59d2bf1cda4bfd,43,58),(0x2321ba9c992db41fe70,43,59),(0x13785faec9c69ba3e10a,44,46),(0x487e1513b1bf9d8ab53,46,46),(0x1f4cae0e0c28a26899cc,46,51),(0x8d2495282990939e09,46,54),(0x12ea0a2c5ea592d10f5f,46,58),(0x750eb1c67afa17b9b04e,47,51),(0x482c341e9fabe7067369,47,53),(0x98419c48ffb3f6b3bfb4,47,54),(0x6b981f7d47511f019b6,47,55),(0xb4f7828c6ebaf314bdf,48,60),(0x12cbfb534224d7aa8a37,50,54),(0x2665f40dec8912860f54,51,51),(0xbf4269039d6eaad5438,51,54),(0x517caac76bdce0bcb7e,51,61),(0x2e15d37fb628a5a005a3,51,62),(0xe69cfc74bcfc3bbed54,53,62),(0x39f56d41dff55f478cb9,54,59),(0xdb63589c6debad4aca0,55,55),(0x31960784c4b5afb549c9,55,62),(0x124f96c5ee78f831b78a,58,60),(0x25592846e6f885f666cd,61,61)]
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
theorem conclusion : AffineWireTree.Solves t4253 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4253

namespace W113Vega13.C08.N4254
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4254
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4254.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x3efb66f3f43ea97bc9fe50,0x110011020011,[.raw 2 0x35f5ff5 14 0x13d013901340201080133020304]⟩,⟨2,0xb39cbc41315e544151459c,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0x43d6ae165ad0ce3f684894,0x2110011000011,[.raw 2 0x35f5ff5 8 0x13e020133020304]⟩,⟨2,0xaca266dfccb051ff85e9a4,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,0x21b3b45f57a5f31cafd80b2,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x8081f3e71be3e1c3ab7b5e,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013802]⟩,⟨2,0x6bbb7e030f7d6721856696,0x110011001211,[.raw 2 0x35f5f75 12 0x13d01390135020308013302]⟩,⟨2,0x5a451adb98dad73ab40e64,0x110010001211,[.raw 2 0x35f7f75 12 0x135020304013d0139013306]⟩,⟨2,0x1c77e5d5c0e68d279454ad4,0x210010000111,[.raw 2 0x3df7fd5 25 0x135020a3b053a053605330f2f052c0219021406110a031915]⟩,⟨2,0x52c44552020ee06211106,0x110101001012,[.raw 2 0x35ddf77 30 0x13f02030402ac37019633112b0b2a0b266e1a78193c183c163c1105d515]⟩,⟨2,0x32fecb229539a4bed140de,0x110201000011,[.raw 2 0x35fdff5 26 0x13f02012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0x98ecd97b64eb4fb8ea604,0x210010001111,[.raw 2 0x3df7f55 17 0x135020304013d013b0133022f012d020b]⟩,⟨2,0xbd95217b44ccf108fe093e,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x391d0520eaaa779629dc92,0x1002101111100,[.raw 2 0x1fdd55f 12 0x13d01390133020308013b02]⟩,⟨2,0x82c2d37c29cf6a40bd1bcc,0x110101001102,[.raw 2 0x35ddf5f 35 0x13f013d01390137013304030c01963b4b334b2f062b0129281a5a191e141e1002c513]⟩,⟨2,0x5f20c697223729685bd488,0x1001010110012,[.raw 2 0x1f775f7 35 0x1963b4b334b2f062b0129281a5a191e141e1002c513013f013d01390137013304030c]⟩,⟨2,0x97bb9079f4af1af30b4508,0x1001010110102,[.raw 2 0x1f775df 30 0x2ac37019633112b0b2a0b266e1a78193c183c163c1105d515013f020304]⟩,⟨2,0x75159e614f0f7bf87cae4e,0x1001210111100,[.raw 2 0x1f7755f 26 0x12a02290128022614210a1f1e1a66180a140a11029815013f02]⟩,⟨2,0x4885d7d083465a337d693e,0x1101201011001,[.raw 2 0x177dd7d 12 0x12d020c020306013c020104]⟩,⟨2,0xe88f8b4830cfd86d1278a,0x100102011001,[.raw 2 0x37dfd7d 6 0x13902013d02]⟩,⟨2,0xde85ce7263a75bfc8c168,0x100201011001,[.raw 2 0x37fdd7d 30 0x13902193d283c19355a3303290a21061d0a1b101948141010100e01f519]⟩,⟨2,0x3db2f1e9fa81df59682f42,0x100101011002,[.raw 2 0x37ddd7f 28 0x13902029335029333042a0b29281d281a028416019615280f088113]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4254.length) := [(0x3ab353f650e7bf643a08f10,1,18),(0x3459c389586e5d4ec2bc880,1,22),(0x9a32aa455a755931afc474,1,42),(0x52d908e3ad75a564190696,3,38),(0x2b46e003bd38800d9f8a930,13,35),(0xba673cc854290bc2c9e56a,13,54),(0x855e06752bab384e7c5dc8,13,63),(0x77117b8a2e8ab7b279d8ac,14,32),(0x82caee09fcc8459d7100d2,14,54),(0x6d3567b7ceec94aa6dbdc5c,15,35),(0xc094c61e0eeb5b7b186270,15,54),(0x29323f66bc0deacfb0ec79e,15,63),(0x78c0175be1b0f9162f65450,16,35),(0x1ba7c0834b4679b67bc843a,16,54),(0x1f8f3984b50ff703d0dbc02,16,55),(0x1820afefa69e38998babb38,16,57),(0x2b7e3a1004992bda4aee98,16,63),(0x9c05db1ed33761a7fad1a38,17,35),(0x211d65ebc07b776cadb5646,17,47),(0x3655d3d4dbd2dfa0fdf5efe,17,51),(0xc3cb12dd8617bd935036d8,17,54),(0x6c9714428d93ac02e1ad28,17,63),(0x2f849348ad419574bb65e0c,18,35),(0x3a03b4effbe0690a077f9e8,18,54),(0x18d20bfc029ffb48e97156c,19,35),(0x1aad421b27fa1acf13297a4,20,57),(0x1e98b2583dc236c82cced78,22,25),(0x16bb9ed216a2c5aa3fdff8,22,32),(0x1f3bcbd88b45d4e51d170a0,22,52),(0x5e6fac01ff388bc7978d10,22,54),(0x1777bdf50f1e398a3bb1c88,22,62),(0xa21d7bf570dd857e959b90,25,25),(0x9342fecd014e9b70f05c6,25,43),(0x56fe82273723951e9e613f4,25,46),(0x156029dfdd11be130b4109c,25,58),(0x1bcfa897d8162fa1449438e,25,59),(0x548c4823d610dc84ed2fecc,25,60),(0x6b33a1fc471583a8193686,28,57),(0x41d594101401fbcafdb887c,29,46),(0x2afc1fc5087709aae8482b0,29,57),(0x1dbad6742cbdf187f05f434,30,55),(0x691fcf4f3274f5dbde4f9f8,30,63),(0x3c5a49f7159953c7440dbc,31,55),(0x1508698bfeb5bc87ec8e204,31,56),(0x9fd3f4f23035411a817b32,32,57),(0x59e8606289b8157e2538fe,32,62),(0xedb0419f3070d7e850a66e,33,47),(0x411b5bb0b73676279dd016,35,47),(0x33701abff28823bf1d18d,38,54),(0x1d6991fa3feaa7c0cb31d,38,55),(0x1c0558162595e9a421a939,38,63),(0x25bdf0b9d6c48245f55ba,43,43),(0xd756e97e62c3b14d39f3b2,43,47),(0x181c1e482fb8c739e6797b,43,51),(0x3c97fe86bd5a86b31b5804,43,57),(0x78a087b6bb22e02fc0f95a,43,58),(0x7aa86efdb99e619c18418e,43,59),(0x510bb289fd819005c09d337,46,46),(0x85ea212ba30c4467ec22e8e,46,58),(0x2a75eb0f8f7cf885cd5670,47,63),(0x4e1cca4ec024bdcf3a6e615,49,53),(0x18bfeb13bc28b8e902455c3,49,55),(0x13516d4aa813c708c8b6b2d,50,50),(0x15de67312feea345e7e6def,50,54),(0x2c7dba4ede71224c1ff1a,50,62),(0x1d152b676dd8d834bf50a05,55,55),(0x3ded20c5c49064a806c4bd4,55,62),(0x851211306a4c4bc48a24d09,56,56),(0xbb521b05b3433125b16f9a,60,60),(0x240276b5b78b8308a19c159,62,62)]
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
theorem conclusion : AffineWireTree.Solves t4254 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4254

namespace W113Vega13.C08.N4255
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4255
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4255.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2d99d082e6a96999c22c4,0x200100111100,[.raw 2 0x3fdf55f 23 0x13e0135012f060a3b053a05360a2f02190214060e140f]⟩,⟨2,0x112f4756383f791f7848a,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x86038c40088e8b386850,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013802]⟩,⟨2,0xb483466e28574b188bf0,0x110010001211,[.raw 2 0x35f7f75 12 0x135020304013d0139013306]⟩,⟨2,0xed23433163c1d7293e5a,0x110010000112,[.raw 2 0x35f7fd7 27 0x13502053e053a0a3905360533052f021902160215021402120f17]⟩,⟨2,0x168fe1caabbc6a6155bc,0x1211011000001,[.raw 2 0x1d75ffd 14 0x13a020c04013e0135012f020108]⟩,⟨2,0x1aed1ebb13df604877f8,0x1211011000011,[.raw 2 0x1d75ff5 23 0xa3b053a05360a2f02190214060e140f013e0135012f06]⟩,⟨2,0xc1bb2d736a91918a538,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002013e020c04]⟩,⟨2,0x11893cf2ec61165ccdce8,0x210010000111,[.raw 2 0x3df7fd5 21 0x13502053e0a3b053a05360f2f0219021406111411]⟩,⟨2,0x7aa4d3e6a75ae9cfefa6,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13e020c04013002]⟩,⟨2,0x3505f7f896ae7c4d8748,0x200100111110,[.raw 2 0x3fdf557 14 0x13e0135012f020108013a020c04]⟩,⟨2,0x34d77ef432af6cdd3e54,0x1002100111110,[.raw 2 0x1fdf557 10 0x1330203020106013a02]⟩,⟨2,0x57b33fdb18caab39e2c,0x1100101211000,[.raw 2 0x17ddd7f 30 0x12f024b3e193c323b3235012b012a0a200a1e0a1d14191e161415019619]⟩,⟨2,0xfc631a0c46bed80eb76,0x1100101211010,[.raw 2 0x17ddd77 42 0x12f02010406eb3e04bf3c01963b05bc3a02c5371c2b112a062604a6230a1c0a1902a21601b4150dd61b]⟩,⟨2,0x9a9fd46ae0b76de0992,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x681ef7441150a4dd95b8,0x1101001210001,[.raw 2 0x177ddfd 29 0x53b0a3a14391433052f052e3223021902130212040e1e0c2319012702]⟩,⟨2,0x92d6c4a85b6f559e6e08,0x1101001211001,[.raw 2 0x177dd7d 31 0x53e053b053a0f39052e1e230219021602120411280c0a031919013c020104]⟩,⟨2,0x74282475c577c474c1aa,0x100101011002,[.raw 2 0x37ddd7f 28 0x13902029335029333042a0b29281d281a028416019615280f088113]⟩,⟨2,0x7e2923af68f3e122c266,0x11010200111,[.raw 2 0x3d77fd5 30 0x4b3e193c323b3235012b012a0a200a1e0a1d14191e161415019619012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4255.length) := [(0x27f447e0855cf94e93e4,1,40),(0xdaae756f2e8b4277fd0c,1,42),(0xe4bf4ec976cc10ffa72c,13,25),(0x44ca99e7e8411916d3056,13,54),(0x35208c238d31ef423f99e,13,58),(0x4326cde01bb5b5608288,13,59),(0x8c90b82518afa3ae64e0,14,46),(0x3f3f53b01ed3a3881040,14,52),(0x1b47a34b56bafb21926f6,14,55),(0x2a1c38adac7c48d65e32,14,59),(0x205c700e8147243cf86a,15,57),(0x91bcd83b77fb7485861a8,16,35),(0x666eb1913659f8dd1c7e,16,47),(0x236f8cb6b3ce98042671a,16,54),(0x7328c9f6cb3a8379c1a2,16,57),(0x140cb27e5940735e78d04,17,35),(0x6a85f8c41d38595dd66,17,47),(0x9019858aa5c202bbc6b8,18,35),(0x5ee4d3afe7d0257e8a20,19,35),(0x1570026238418a8261952,19,47),(0xdf888972513f96eaca,19,51),(0x1da392300357ac5a7cc38,19,62),(0xfbf364059991e4765be,20,43),(0x85de3e472a7518f34e,21,43),(0x23599b7993d2601fa2ce,22,43),(0x4f869e6d70e3e972945c,24,25),(0xeefe593a8d92283a50d8,24,35),(0x328c43e5d6afbb9ef2922,24,54),(0x308a988cfd640cf56a164,24,59),(0x71da72e1a9cac5b5755c,25,25),(0x2def9ea2b11084adb26c,25,43),(0x22ae339da59f4db1cedc,25,52),(0x3b8ecee02ba8ff20c28cc,25,58),(0x1bbe564b8a5d74949af58,25,61),(0x5ff98c60f71832262e546,25,62),(0x1849c5d9d42229ab53652,26,54),(0x16b365473d53faf79eb52,26,60),(0x770732d193e778e62a32,27,54),(0x2b10a705b7d342b540fae,28,62),(0x2c9edf0b4ea699ec04728,29,46),(0x24759142fce8212442534,29,61),(0x214a94c93bcd72c29a8,31,53),(0x64f32638af5a32402f64c,32,35),(0x1886c60500e243a7fc052,32,47),(0x37c0f38c6592cca2d3cd6,32,57),(0xc22ace9c87230ade9088,32,60),(0x1265d514dd11dbe5ffa84,32,62),(0x2c12f715b89c1d2cba4e8,33,57),(0x17bbd653ea007aea03686,33,59),(0xad093f74b3b20ba507b8,35,43),(0x13cb8547215befc43222,38,59),(0x4cce7cfa85a43892893f5,39,39),(0x39be633a59ac0e7a0987,40,54),(0x4f64da470e298d188ebe,40,57),(0x958fbe1399f92db6b1d,41,54),(0x3d5c1acc4a51c3435031,41,57),(0x92d5d13e4faa2c419d5,41,62),(0x33f3fc1a75cb9b4fee29,42,53),(0x24c3b01124653921d852,42,54),(0x17a1c39143d78b4096a7,42,57),(0xf339b2eb421cf37c8e04,43,47),(0x33a1ea6774a46f3dc6d2,43,54),(0x50825cd55246681a8b13,43,57),(0x12ab3a1ca6d8da85a9ef3,43,59),(0x39ef7942fd4b94d9355b,43,60),(0xd9555b6b689c87905dd0,46,58),(0x26b4450d2680beae07021,47,51),(0x4c9c521f65b6f8ae15914,47,62),(0xbecd136caceeaf6b8f2b,51,51),(0x13d314c39cd778803ccf4,54,59),(0x7fafc507fbcb01528c9b2,56,60),(0x341a9f2f92c29972a1ed1,60,60),(0x10098dd15fff751f5c4c9,60,62)]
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
theorem conclusion : AffineWireTree.Solves t4255 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4255

namespace W113Vega13.C08.N4258
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4258
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4258.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x264ab,0x110010000211,[.raw 2 0x35f7ff5 8 0x13502013b020904]⟩,⟨2,0x1946b,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,0x380cf,0x120101011001,[.raw 2 0x37ddd7d 10 0x1370136012c06013902]⟩,⟨2,45118,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013802]⟩,⟨2,10577,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1330203040135020604]⟩,⟨2,55275,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x2a5c8,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,0x1d6ee,0x20110101100,[.raw 2 0x3fd775f 8 0x13802012e020c04]⟩,⟨2,49520,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,9081,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013802]⟩,⟨2,9859,0x1010210101100,[.raw 2 0x1df775f 8 0x13102012d020104]⟩,⟨2,36543,0x1021010100110,[.raw 2 0x1f777d7 10 0x1390201370136012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4258.length) := [(4960,0,0),(10931,0,1),(9245,0,2),(9744,0,3),(9701,0,4),(9951,0,5),(11047,0,6),(9950,0,7),(9317,0,8),(10558,0,9),(9229,0,10),(9952,0,11),(9465,0,12),(4422,1,1),(9580,1,2),(8707,1,3),(9640,1,4),(8631,1,5),(9564,1,6),(10163,1,7),(9239,1,8),(8809,1,9),(10520,1,10),(10753,1,11),(9180,1,12),(0x1529ca,1,47),(0x3f62a,1,51),(0x5ba62,1,53),(0x200041,1,55),(0x3f4892,1,57),(3960,2,2),(10601,2,3),(11292,2,4),(9751,2,5),(9672,2,6),(9229,2,7),(11445,2,8),(10185,2,9),(9664,2,10),(9059,2,11),(9508,2,12),(4526,3,3),(9759,3,4),(9598,3,5),(9439,3,6),(9681,3,7),(10096,3,8),(8914,3,9),(9998,3,10),(9715,3,11),(9674,3,12),(0x27ad9f,3,25),(0x33b1d,3,29),(0x2fc3fd,3,35),(0x29385c,3,47),(0x1ed36,3,51),(0x1f5164,3,52),(0x91522,3,56),(0x1c78e5,3,57),(0x6d892b,3,58),(4338,4,4),(10022,4,5),(9108,4,6),(10397,4,7),(9010,4,8),(9303,4,9),(10144,4,10),(9559,4,11),(10000,4,12),(4312,5,5),(9542,5,6),(9406,5,7),(10479,5,8),(8994,5,9),(10513,5,10),(10534,5,11),(9473,5,12),(3976,6,6),(11125,6,7),(8222,6,8),(9501,6,9),(10560,6,10),(9277,6,11),(10176,6,12),(0x89e3c,6,25),(0xf61b6,6,55),(3941,7,7),(9932,7,8),(10484,7,9),(8933,7,10),(11690,7,11),(10653,7,12),(4721,8,8),(9210,8,9),(10051,8,10),(9172,8,11),(10565,8,12),(4235,9,9),(10559,9,10),(10542,9,11),(8865,9,12),(4395,10,10),(9791,10,11),(10292,10,12),(3733,11,11),(9295,11,12),(4008,12,12),(76941,14,59),(0x15056b,16,35),(4200,20,35),(0x2090f,20,59),(14835,22,47),(53424,22,58),(0x4b6ce,24,35),(17151,24,54),(97072,25,29),(24107,25,43),(0x724d7,25,45),(49341,25,48),(0xa978f,25,54),(0x2b3ff,25,55),(72876,29,44),(34110,29,55),(0x27254,31,35),(0x1c8bd,31,58),(0x1bacb,32,45),(0xbe85d,35,36),(1748,35,42),(0x20b4b9,35,45),(0x11ca5a,35,51),(0xa0cac,35,55),(85961,35,56),(50180,35,59),(0x200189,36,58),(10112,42,58),(18065,42,59),(92635,43,47),(10640,43,48),(57073,43,55),(6981,43,56),(20135,43,57),(0x2275d,44,45),(0x5fc33,44,54),(0x50e29,44,59),(0x4e53e,45,46),(59257,45,52),(0x25011c,45,58),(0xb3699,46,47),(0xc45d9,46,48),(0x81937,46,55),(0x8469e,47,51),(0x8c59b,47,53),(0x204e1c,47,59),(0x3f315,48,55),(0xadd0f,48,59),(0x1b1b2,51,54),(0xe18a2,54,55),(0x152814,54,58),(0x614d0,56,56),(0x18ab2,56,59),(0x11697e,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(617,![8,-1,5,10,-4,-3,-26,-20,-13,10,1,16,40]),(4062,![2,-1,-4,0,1,3,-4,0,-2,2,-1,1,-3]),(516,![7,-27,-15,-8,21,-24,12,-29,20,-20,3,40,-9]),(852,![32,-18,10,-40,-12,-18,-15,23,-26,-16,14,-3,-3]),(0x24463,![1,0,0,3,1,-2,-1,-2,-2,1,1,0,4]),(327,![9,-8,-40,11,16,-7,-30,27,9,-2,18,-31,-15]),(1284,![6,1,5,-4,6,40,-22,4,-25,-9,-24,-14,12]),(1274,![40,17,-18,-35,-10,-15,18,24,-39,10,0,10,-8]),(668,![2,-22,40,7,-35,-8,-28,27,-19,-40,32,15,-17])]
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
theorem conclusion : AffineWireTree.Solves t4258 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4258

namespace W113Vega13.C08.N4260
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4260
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4260.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x1e712,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,0x2b984,0x110010000211,[.raw 2 0x35f7ff5 10 0x1350201330206020306]⟩,⟨2,0x3b635,0x1200100111100,[.raw 2 0x1fdf55f 15 0x13c013a01350133022f020b013002]⟩,⟨2,92531,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013802]⟩,⟨2,0x2abb5,0x120101011001,[.raw 2 0x37ddd7d 10 0x1370136012c06013902]⟩,⟨2,79044,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013802]⟩,⟨2,0x1a189,0x1001010101102,[.raw 2 0x1f7775f 19 0x13c0205360a35052f0a240220061d0219140f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4260.length) := [(2277,0,0),(4350,0,1),(4680,0,2),(4178,0,3),(4643,0,4),(4347,0,5),(4557,0,6),(4236,0,7),(4474,0,8),(4736,0,9),(4477,0,10),(4155,0,11),(4832,0,12),(2666,1,1),(4962,1,2),(3892,1,3),(4121,1,4),(4605,1,5),(0x1958bd,1,6),(4860,1,7),(4494,1,8),(4102,1,9),(3617,1,10),(4859,1,11),(4860,1,12),(0x27f20e,1,35),(0x1bd74a,1,47),(0x28f0ed,1,48),(0x19ee78,1,57),(0x17564d,1,58),(2055,2,2),(5524,2,3),(3579,2,4),(4958,2,5),(3693,2,6),(5064,2,7),(4077,2,8),(3132,2,9),(4437,2,10),(6119,2,11),(3492,2,12),(0x242f6c,3,3),(4997,3,4),(4232,3,5),(5211,3,6),(3968,3,7),(4709,3,8),(5382,3,9),(4441,3,10),(2999,3,11),(0x349f60,3,12),(54279,3,43),(0x2cac1c,3,47),(0x1a6ab,3,51),(0x2cf6a,3,52),(0xb8b41,3,55),(0x1d4e15,3,57),(0x233f7,3,58),(2449,4,4),(4247,4,5),(4144,4,6),(4155,4,7),(4572,4,8),(4997,4,9),(5036,4,10),(4256,4,11),(4123,4,12),(2303,5,5),(4624,5,6),(4606,5,7),(4440,5,8),(4195,5,9),(4244,5,10),(4574,5,11),(4703,5,12),(2106,6,6),(5069,6,7),(4423,6,8),(3827,6,9),(4356,6,10),(5450,6,11),(3455,6,12),(0xc8cae,6,45),(0x20a0f5,6,46),(0x229121,6,47),(0x655da,6,48),(0x45c30,6,53),(0x1e80c4,6,59),(2635,7,7),(4519,7,8),(3856,7,9),(3833,7,10),(4637,7,11),(4140,7,12),(2273,8,8),(4576,8,9),(4589,8,10),(4503,8,11),(4186,8,12),(2614,9,9),(5293,9,10),(4341,9,11),(4114,9,12),(2556,10,10),(3508,10,11),(4767,10,12),(2008,11,11),(5679,11,12),(2136,12,12),(0x3db673,12,35),(0xa92fe,12,54),(85049,14,54),(0x91a45,24,35),(0x2ead9,24,54),(22718,25,33),(0x5dec6,25,35),(91006,25,36),(3500,25,43),(0xb1434,25,45),(0x2ddab,25,51),(0x114c05,25,54),(0x46bc2,25,55),(49259,25,56),(0xbaae5,25,60),(67581,29,48),(0x24e56,29,59),(83298,31,55),(0x36d55,32,47),(0x2eb99,35,36),(0x264e8d,35,47),(0x5735b,35,51),(0x17ce77,35,53),(0xc3047,35,60),(37102,36,54),(0x3ffa8,36,58),(0x5b51a,39,56),(0x1faab,43,47),(20138,43,48),(45947,43,55),(26047,43,57),(0x19f7d,43,59),(13353,44,47),(0x87b5d,45,46),(0x72b09,45,52),(0x15b9bc,45,58),(0x1aa54,46,47),(44065,46,48),(0x1bfc22,47,51),(0x8c20e,47,54),(0xf74d8,47,58),(0x2ee50,48,58),(0x1c448,51,51),(0x3786c,51,54),(0x326e9,51,57),(0x7e9b6,52,54),(0x4306e,53,55),(0x9c2ac,54,55),(647,54,57),(0x1a9f0e,54,58),(41273,54,59),(39887,55,55),(0x43e4f,56,56),(0x63977,57,60),(0x7db37,58,59),(0x1582dd,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1999,![9,6,9,6,-10,7,-21,-29,-11,0,1,17,40]),(15780,![3,-1,0,3,2,-3,-2,4,-1,-2,-3,-3,3]),(18138,![1,-3,-3,2,3,-1,-1,-3,1,4,3,-3,0]),(286,![6,-31,-30,16,28,-13,-15,-31,6,40,34,-31,2]),(368,![10,8,-37,40,-9,5,-27,5,-6,-17,11,36,-32]),(37822,![0,4,-3,-1,1,-1,2,0,1,2,-2,1,1]),(710,![4,40,-35,-7,11,-10,16,-4,11,21,-22,8,12])]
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
theorem conclusion : AffineWireTree.Solves t4260 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4260

namespace W113Vega13.C08.N4261
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4261
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4261.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x4a0d30d97531f86ad93814,0x210010001111,[.raw 2 0x3df7f55 12 0x13502030401330130012f06]⟩,⟨2,0x1e1a6c15e638a2ae2bbf4,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013502]⟩,⟨2,0x40519196886ecc64fbfc7a,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,0x3a3f9c6a454908f0e0f508,0x120101010001,[.raw 2 0x37dddfd 25 0x33c0238053705360133012f062d0125062308130139020304]⟩,⟨2,0x1c5a4c038f803bc7b3f046,0x120101011001,[.raw 2 0x37ddd7d 10 0x1370136012c06013902]⟩,⟨2,0xa82b30764dcb8fff31b1e,0x110010000211,[.raw 2 0x35f7ff5 10 0x1350201330206020306]⟩,⟨2,0xe88efbbce60d35a1e9b1a,0x201101111000,[.raw 2 0x3f5d57f 8 0x12c020135020c04]⟩,⟨2,0x1a52cfb4d2a9b3a628b7bc,0x100101210001,[.raw 2 0x37dddfd 12 0x12d02240223060139020304]⟩,⟨2,0x1a23060d7fd6b36c6d3604,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020139020304]⟩,⟨2,0x43fd797c9ab4ffa37ee76,0x100101211001,[.raw 2 0x37ddd7d 12 0x12d02240223020308013902]⟩,⟨2,0xa306826a711e8620e0e80,0x102101011001,[.raw 2 0x37ddd7d 8 0x12d020304013902]⟩,⟨2,0x117193b871d47e55da49c,0x101201010011,[.raw 2 0x377ddf5 8 0x12d020104013102]⟩,⟨2,0x42cb3e0aaaed0c5f1c7dc,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x1330201350206020306]⟩,⟨2,0x1439edb5414a5cbcdb69f2,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1330203040135020604]⟩,⟨2,0x4ed11023983152c3498f8,0x110011000211,[.raw 2 0x35f5ff5 10 0x1350206040133020304]⟩,⟨2,0x1782057741983463a567f2,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,0xbf9a572908677f2e596ee,0x110021000101,[.raw 2 0x35fdfdd 27 0x137020604053c0a3b0533052f0a240419041802141e030a010f15]⟩,⟨2,0x23879d6a49c2412d9e1de4,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x8c5efbda4ec4e104b2876,0x110101020100,[.raw 2 0x35ddfdf 42 0x13c01370133020602030a048d3b323603f42f192c112b0228192701fa1a01be1901b41406d203089a17]⟩,⟨2,0xfdd026874175a829931c0,0x20110101100,[.raw 2 0x3fd775f 8 0x13802012e020c04]⟩,⟨2,0x9492912cef9795897d92,0x1001200110100,[.raw 2 0x1f7f5df 10 0x1330201300224020306]⟩,⟨2,0xff72109731f48bb2cd64e,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013802]⟩,⟨2,0x10c81eb790c1d2a88614e8,0x110101020010,[.raw 2 0x35ddff7 19 0x13c021937012b0126141a0a170a160a114b0f]⟩,⟨2,0xafc0ef87bcc80bfe47f28,0x1001010120011,[.raw 2 0x1f777f5 33 0x1963b4b334b2f062b0129281a5a191e141e1002c513013c01370133020604030a]⟩,⟨2,0x222e1cb832cbd4837028a,0x1001010120101,[.raw 2 0x1f777dd 30 0x2ac37019633112b0b2a0b266e1a78193c183c163c1105d515013c020304]⟩,⟨2,0x121cdb33ad8242975093de,0x1021010100110,[.raw 2 0x1f777d7 10 0x1390201370136012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4261.length) := [(0x51d7a62a73f060dd576ba,3,38),(0x11a74f64670e9fdd4a3eb8,3,40),(0x815ec76b8f75780948b86,3,41),(0x31c44b435a90e2691912a,3,43),(0x335b876d424e814b75000,13,43),(0x40572f7a834d0cf71630da,13,54),(0x245d867b2c97a8eae30d20,14,14),(0x1317c8e91ddbf0d6e47832,16,47),(0x2e2c77746721531f32e808,17,18),(0x75275b0c046d449dfbb24a,17,47),(0x82c5dbfa1e21e43306b85c,17,51),(0x7fe5b7f8af57a5d2296fcc,18,35),(0x475f77133c25e2f8894f36,18,55),(0xdd68f5a71298e99bb266a,18,59),(0x5c58f9a20b1a8b4605e842,18,60),(0x27538d0d8d68f4dd809b60,19,47),(0x24872f532b720751093f48,20,25),(0x3d722665969fd1452e62b4,20,60),(0xc4a8c11818e0d56e847a4,22,60),(0x143b2408fee9185cb914d6,24,31),(0x2fe70381e18af31c129ff4,24,33),(0x938795d9f8e55878da9b22,24,39),(0x219da47424235a4cd4a08,24,43),(0x14fb2455aaab9c75528e28,25,25),(0xeec49dab33ee67b226528,25,27),(0x4b4970808651c72a22ffa2,25,31),(0x369acb61dfe5d1d6212c4,25,42),(0xadeb3554dc4380cb37f3a,25,43),(0x354b99cbcc7a9f1a14dc96,25,59),(0x380bd2ebc7bd1459235240,26,36),(0xe462f45038d9e8c3db6,26,54),(0xd1b818ccad0c97aac55c4,26,55),(0x4d80cba638eaf8b103ffbc,27,60),(0x255bfb41a3a7102cb486ca,28,45),(0x3f2fb1bb82cb4860dfa9bc,28,60),(0x30a3ebb60ff52ad804cdaa,29,44),(0x59bad9528029ca5f440070,29,45),(0x44c67baaf6ba1f7f503828,30,31),(0x14abd5a95ff9a00b821e20,30,54),(0x13d17f80a591283fbd49ca,30,56),(0x3e94671599a5547ba7cb6,31,31),(0xbb34af5f759bde87502e,31,38),(0x3f6df9b20e26d9aa74dd3,31,43),(0x35f61b399876a6a228d097,31,52),(0x12ca3de8a41ae7983ad7a60,31,55),(0x6f128e374a01183019cd3e,31,60),(0x27eabc05ff1dc5829ae334,32,51),(0x122fe41cd791f81d752c,33,38),(0x10be3b9848103e89e6bc12a,33,47),(0xc58d3e8052ab77a32c7bc8,33,60),(0x183b149811aad6d024d912,35,40),(0x298da6cdb3fdce7d8dc11e,35,42),(0x194ba0828ef7a48c3f66c,38,45),(0x4165d6aaafc2ebbac062f,38,54),(0x3b46f72aad9000080ac5,40,55),(0x33d0557ebcaab8c6a90b,41,45),(0x178287d2936423de69787b,42,60),(0x54560b5bbe590473b9fd2,43,45),(0x2325e2c4a24adb94bad090,43,47),(0xbba878bdb631888b8897d,43,48),(0x143aa0de9f801de19dc6fe,43,52),(0xa69874625221ea7af23ed,43,59),(0x384ca12b9fbb7e4c857e7,43,60),(0x2517e9faf99b84104b749a,50,50),(0x22fc8c94e519882c5b459d,54,59),(0x9c72ddf2175a71b2080988,56,56)]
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
theorem conclusion : AffineWireTree.Solves t4261 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4261

namespace W113Vega13.C08.N4262
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4262
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4262.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x8ec7c53,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1350133012f020308013002]⟩,⟨2,0xdbac05,0x211011000011,[.raw 2 0x3d75ff5 12 0x1300201350133012f020308]⟩,⟨2,0x1634ee7,0x110010000201,[.raw 2 0x35f7ffd 12 0x13702013302060203020108]⟩,⟨2,0x75bf83d,0x110010000211,[.raw 2 0x35f7ff5 10 0x1350201330206020306]⟩,⟨2,0x30be543,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,0x680b9d3,0x110101010012,[.raw 2 0x35dddf7 25 0x5360a35052f0a240220061d0219140f013a01350133040308]⟩,⟨2,0x327cd29,0x110101011002,[.raw 2 0x35ddd7f 18 0x1370136012c06013a01350133020302010a]⟩,⟨2,0x3baa0cb,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x3d1037,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x92d92be,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013802]⟩,⟨2,0x353905b,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04012c02]⟩,⟨2,0x266e13f,0x110011000211,[.raw 2 0x35f5ff5 10 0x1350206040133020304]⟩,⟨2,0x5ecab2f,0x1001010101102,[.raw 2 0x1f7775f 25 0x13a0135013304030805360a35052f0a240220061d0219140f]⟩,⟨2,0x31e8719,0x1101001210001,[.raw 2 0x177ddfd 19 0x13a01330132012f012e012d0223020f012702]⟩,⟨2,0x7406a1,0x120101011001,[.raw 2 0x37ddd7d 10 0x1370136012c06013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4262.length) := [(0x3484e,0,0),(0x696f6,0,1),(0x69d43,0,2),(0x69b75,0,3),(0x692de,0,4),(0x69a55,0,5),(0x69258,0,6),(0x69948,0,7),(0x69d27,0,8),(0x6956d,0,9),(0x699b2,0,10),(0x6903b,0,11),(0x69a26,0,12),(0x34b95,1,1),(0x69734,1,2),(0x6973c,1,3),(0x69717,1,4),(0x69733,1,5),(0x6971c,1,6),(0x69725,1,7),(0x6973c,1,8),(0x69725,1,9),(0x5d27299,1,10),(0x6971c,1,11),(0x69730,1,12),(0x29e9e604,1,13),(0x342bc79,1,19),(0x18a0f6d9,1,22),(0x25c7e2ba,1,35),(0xb4a2f9,1,40),(0x3f4d08ee,1,46),(0xac9092e,1,47),(0x3feb8f2f,1,54),(0xf53933c,1,55),(0x65159874,1,58),(0x348e1,2,2),(0x693e8,2,3),(0x69b09,2,4),(0x69380,2,5),(0x69b62,2,6),(0x69363,2,7),(0x691f0,2,8),(0x6986e,2,9),(0x6960d,2,10),(0x69f96,2,11),(0x6928d,2,12),(0x34a1c,3,3),(0x698dd,3,4),(0x696b9,3,5),(0x6992c,3,6),(0x69739,3,7),(0x69294,3,8),(0x6973b,3,9),(0x693eb,3,10),(0x69c8e,3,11),(0x69203,3,12),(0x2ac9ab48,3,25),(0x12b87726,3,32),(0x188a848c5,3,35),(0x11a6dca4d,3,36),(0x634d0216,3,47),(0xdeb6563,3,54),(0x441323d3,3,56),(0x9c52369,3,57),(0x34a54,4,4),(0x699bb,4,5),(0x69420,4,6),(0x698ea,4,7),(0x69a5b,4,8),(0x696ed,4,9),(0x697fe,4,10),(0x6921b,4,11),(0x69910,4,12),(0x349cb,5,5),(0x69962,5,6),(0x694ab,5,7),(0x69540,5,8),(0x69860,5,9),(0x69863,5,10),(0x699e0,5,11),(0x69715,5,12),(0x34a71,6,6),(0x69913,6,7),(0x69b50,6,8),(0x69670,6,9),(0x6981f,6,10),(0x69143,6,11),(0x69ab3,6,12),(0x229724f,6,20),(0x4e082831,6,48),(0xfeb55ac,6,55),(0x64622993,6,58),(0x34b21,7,7),(0x69737,7,8),(0x697a5,7,9),(0x69886,7,10),(0x69931,7,11),(0x692b6,7,12),(0x3489e,8,8),(0x6974e,8,9),(0x692f9,8,10),(0x69cdc,8,11),(0x69589,8,12),(0x34d6c,9,9),(0x69649,9,10),(0x694a0,9,11),(0x695bd,9,12),(0x34964,10,10),(0x69a55,10,11),(0x6963a,10,12),(0x346ed,11,11),(0x69ffd,11,12),(0x3486c,12,12),(0x517e561,12,43),(0x1824b882,16,35),(0xa5cf44,16,43),(0x136cbd4,20,32),(0x11feddd2,20,54),(0x1194758,24,25),(0x631fb8a,24,35),(0x4184ba,24,43),(0x91dbf43,24,54),(0x10a85a83,25,51),(0x426f412,25,58),(0x3d5dc0e,32,47),(0x725bd2b,32,58),(0x216c4152,33,47),(0x27f504b1,35,47),(0x3d136291,35,50),(0x50a68c00,35,51),(0x25223a2d,35,53),(0x492dafb8,35,58),(0x445b11a9,39,55),(0x269816c,43,47),(0x2b38c81,43,48),(0x17d73e4,43,52),(0x4b64c7,43,53),(0xc2df1b,43,55),(0x1e57634,43,58),(0x343919b,44,54),(0x4bc1808c,45,46),(0x3a9231f9,45,52),(0x1f317733,45,54),(0xb080bee,46,47),(0xea3982e,46,53),(0x14199230,46,58),(0x54c1668,47,47),(0x552569d5,47,51),(0x82c5e83,48,53),(0x297a8efb,48,54),(0xac516a7,51,51),(0x293bb96f,52,54),(0x3ff090ed,52,58),(0xb8c8185,53,54),(0x1e50be93,53,55),(0x1952043,56,56),(0x1910ed3d,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x7954c,![4,0,30,4,-3,-3,-9,-21,-22,3,-2,14,40]),(0x1eccccb,![3,0,-2,1,3,-3,-4,2,1,-2,-1,-3,3]),(0x1edb00,![3,0,1,7,10,-4,-4,2,-18,40,-7,-12,-10]),(0xce02c,![9,0,-9,9,10,8,-26,-19,-29,-2,6,13,40]),(12674,![19,0,-19,-2,14,-40,11,-7,13,3,18,-7,9]),(0x1f015,![29,0,-25,-33,15,1,20,1,-33,1,-31,40,-28]),(0x5ca92,![19,0,4,40,-6,-14,-18,15,-13,-20,12,12,-29]),(0x35132e,![16,0,4,6,10,-12,-3,3,-30,13,-10,-5,40]),(0x8e7d1,![31,0,-40,-2,25,-31,24,-27,-16,11,15,40,-28])]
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
theorem conclusion : AffineWireTree.Solves t4262 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4262

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve4262 : AffineWireTree.Solves t4262 goal := N4262.conclusion
theorem solve4261 : AffineWireTree.Solves t4261 goal := N4261.conclusion
theorem solve4260 : AffineWireTree.Solves t4260 goal := N4260.conclusion
theorem solve4259 : AffineWireTree.Solves t4259 goal := AffineWireTree.combine t4259 l4259 goal solve4260 solve4261
theorem solve4258 : AffineWireTree.Solves t4258 goal := N4258.conclusion
theorem solve4257 : AffineWireTree.Solves t4257 goal := AffineWireTree.combine t4257 l4257 goal solve4258 solve4259
theorem solve4256 : AffineWireTree.Solves t4256 goal := AffineWireTree.combine t4256 l4256 goal solve4257 solve4262
theorem solve4255 : AffineWireTree.Solves t4255 goal := N4255.conclusion
theorem solve4254 : AffineWireTree.Solves t4254 goal := N4254.conclusion
theorem solve4253 : AffineWireTree.Solves t4253 goal := N4253.conclusion
theorem solve4252 : AffineWireTree.Solves t4252 goal := AffineWireTree.combine t4252 l4252 goal solve4253 solve4254
theorem solve4251 : AffineWireTree.Solves t4251 goal := AffineWireTree.combine t4251 l4251 goal solve4252 solve4255
theorem solve4250 : AffineWireTree.Solves t4250 goal := N4250.conclusion
theorem solve4249 : AffineWireTree.Solves t4249 goal := N4249.conclusion
theorem solve4248 : AffineWireTree.Solves t4248 goal := AffineWireTree.combine t4248 l4248 goal solve4249 solve4250
theorem solve4247 : AffineWireTree.Solves t4247 goal := AffineWireTree.combine t4247 l4247 goal solve4248 solve4251
theorem solve4246 : AffineWireTree.Solves t4246 goal := N4246.conclusion
theorem solve4245 : AffineWireTree.Solves t4245 goal := N4245.conclusion
theorem solve4244 : AffineWireTree.Solves t4244 goal := AffineWireTree.combine t4244 l4244 goal solve4245 solve4246
theorem solve4243 : AffineWireTree.Solves t4243 goal := N4243.conclusion
theorem solve4242 : AffineWireTree.Solves t4242 goal := N4242.conclusion
theorem solve4241 : AffineWireTree.Solves t4241 goal := N4241.conclusion
theorem solve4240 : AffineWireTree.Solves t4240 goal := AffineWireTree.combine t4240 l4240 goal solve4241 solve4242
theorem solve4239 : AffineWireTree.Solves t4239 goal := AffineWireTree.combine t4239 l4239 goal solve4240 solve4243
theorem solve4238 : AffineWireTree.Solves t4238 goal := N4238.conclusion
theorem solve4237 : AffineWireTree.Solves t4237 goal := N4237.conclusion
theorem solve4236 : AffineWireTree.Solves t4236 goal := AffineWireTree.combine t4236 l4236 goal solve4237 solve4238
theorem solve4235 : AffineWireTree.Solves t4235 goal := AffineWireTree.combine t4235 l4235 goal solve4236 solve4239
theorem solve4234 : AffineWireTree.Solves t4234 goal := AffineWireTree.combine t4234 l4234 goal solve4235 solve4244
theorem solve4233 : AffineWireTree.Solves t4233 goal := AffineWireTree.combine t4233 l4233 goal solve4234 solve4247
theorem solve4232 : AffineWireTree.Solves t4232 goal := N4232.conclusion
theorem solve4231 : AffineWireTree.Solves t4231 goal := AffineWireTree.combine t4231 l4231 goal solve4232 solve4233
theorem solve4230 : AffineWireTree.Solves t4230 goal := N4230.conclusion
theorem solve4229 : AffineWireTree.Solves t4229 goal := AffineWireTree.combine t4229 l4229 goal solve4230 solve4231
theorem solve4228 : AffineWireTree.Solves t4228 goal := AffineWireTree.combine t4228 l4228 goal solve4229 solve4256
theorem solve4227 : AffineWireTree.Solves t4227 goal := N4227.conclusion
theorem solve4226 : AffineWireTree.Solves t4226 goal := N4226.conclusion
theorem solve4225 : AffineWireTree.Solves t4225 goal := AffineWireTree.combine t4225 l4225 goal solve4226 solve4227
theorem solve4224 : AffineWireTree.Solves t4224 goal := N4224.conclusion
theorem solve4223 : AffineWireTree.Solves t4223 goal := AffineWireTree.combine t4223 l4223 goal solve4224 solve4225
theorem solve4222 : AffineWireTree.Solves t4222 goal := AffineWireTree.combine t4222 l4222 goal solve4223 solve4228
theorem solve4221 : AffineWireTree.Solves t4221 goal := N4221.conclusion
theorem solve4220 : AffineWireTree.Solves t4220 goal := N4220.conclusion
theorem solve4219 : AffineWireTree.Solves t4219 goal := N4219.conclusion
theorem solve4218 : AffineWireTree.Solves t4218 goal := N4218.conclusion
theorem solve4217 : AffineWireTree.Solves t4217 goal := N4217.conclusion
theorem solve4216 : AffineWireTree.Solves t4216 goal := AffineWireTree.combine t4216 l4216 goal solve4217 solve4218
theorem solve4215 : AffineWireTree.Solves t4215 goal := N4215.conclusion
theorem solve4214 : AffineWireTree.Solves t4214 goal := AffineWireTree.combine t4214 l4214 goal solve4215 solve4216
theorem solve4213 : AffineWireTree.Solves t4213 goal := N4213.conclusion
theorem solve4212 : AffineWireTree.Solves t4212 goal := AffineWireTree.combine t4212 l4212 goal solve4213 solve4214
theorem solve4211 : AffineWireTree.Solves t4211 goal := AffineWireTree.combine t4211 l4211 goal solve4212 solve4219
theorem solve4210 : AffineWireTree.Solves t4210 goal := AffineWireTree.combine t4210 l4210 goal solve4211 solve4220
theorem solve4209 : AffineWireTree.Solves t4209 goal := AffineWireTree.combine t4209 l4209 goal solve4210 solve4221
theorem solve4208 : AffineWireTree.Solves t4208 goal := N4208.conclusion
theorem solve4207 : AffineWireTree.Solves t4207 goal := N4207.conclusion
theorem solve4206 : AffineWireTree.Solves t4206 goal := N4206.conclusion
theorem solve4205 : AffineWireTree.Solves t4205 goal := AffineWireTree.combine t4205 l4205 goal solve4206 solve4207
theorem solve4204 : AffineWireTree.Solves t4204 goal := AffineWireTree.combine t4204 l4204 goal solve4205 solve4208
theorem solve4203 : AffineWireTree.Solves t4203 goal := AffineWireTree.combine t4203 l4203 goal solve4204 solve4209
theorem solve4202 : AffineWireTree.Solves t4202 goal := AffineWireTree.combine t4202 l4202 goal solve4203 solve4222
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
    have v4202 : Valid t4202 x := by
      refine push_valid 38 t4118 ⟨negLinear l4118, true⟩ x v4118 ?_
      change 0 < evalLinear (negLinear l4118) x
      rw [evalLinear_neg, e4118]
      exact neg_pos.mpr (hneg 2724 (by decide))
    exact solve4202 x (fun j => hw.nonneg _) (weights_mass w hw) v4202
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := W113Vega13.PhysicalCase.solution
