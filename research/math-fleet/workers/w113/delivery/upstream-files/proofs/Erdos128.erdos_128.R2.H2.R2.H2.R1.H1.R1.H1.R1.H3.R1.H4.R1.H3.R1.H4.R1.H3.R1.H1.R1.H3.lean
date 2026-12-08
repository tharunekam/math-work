import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
def t1213 := AffineClosure.positive t1212 l1212
def l1213 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t2139 := AffineClosure.negative t1213 l1213
def l2139 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t2383 := AffineClosure.negative t2139 l2139
def l2383 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t2787 := AffineClosure.negative t2383 l2383
def l2787 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2788 := AffineClosure.positive t2787 l2787
def l2788 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t2789 := AffineClosure.positive t2788 l2788
def l2789 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t2790 := AffineClosure.positive t2789 l2789
def l2790 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t2924 := AffineClosure.negative t2790 l2790
def l2924 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2925 := AffineClosure.positive t2924 l2924
def l2925 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,-1]
def t2926 := AffineClosure.positive t2925 l2925
def l2926 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t2927 := AffineClosure.positive t2926 l2926
def l2927 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2928 := AffineClosure.positive t2927 l2927
def t2929 := AffineClosure.negative t2927 l2927
def l2929 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2930 := AffineClosure.positive t2929 l2929
def t2931 := AffineClosure.negative t2929 l2929
def l2931 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2932 := AffineClosure.positive t2931 l2931
def t2933 := AffineClosure.negative t2931 l2931
def t2934 := AffineClosure.negative t2926 l2926
def l2934 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2935 := AffineClosure.positive t2934 l2934
def l2935 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,-1]
def t2936 := AffineClosure.positive t2935 l2935
def t2937 := AffineClosure.negative t2935 l2935
def t2938 := AffineClosure.negative t2934 l2934
def l2938 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t2939 := AffineClosure.positive t2938 l2938
def l2939 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t2940 := AffineClosure.positive t2939 l2939
def l2940 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2941 := AffineClosure.positive t2940 l2940
def t2942 := AffineClosure.negative t2940 l2940
def t2943 := AffineClosure.negative t2939 l2939
def l2943 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t2944 := AffineClosure.positive t2943 l2943
def t2945 := AffineClosure.negative t2943 l2943
def l2945 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2946 := AffineClosure.positive t2945 l2945
def t2947 := AffineClosure.negative t2945 l2945
def l2947 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t2948 := AffineClosure.positive t2947 l2947
def t2949 := AffineClosure.negative t2947 l2947
def t2950 := AffineClosure.negative t2938 l2938
def l2950 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t2951 := AffineClosure.positive t2950 l2950
def l2951 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2952 := AffineClosure.positive t2951 l2951
def t2953 := AffineClosure.negative t2951 l2951
def t2954 := AffineClosure.negative t2950 l2950
def l2954 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,-1]
def t2955 := AffineClosure.positive t2954 l2954
def l2955 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t2956 := AffineClosure.positive t2955 l2955
def t2957 := AffineClosure.negative t2955 l2955
def t2958 := AffineClosure.negative t2954 l2954
def t2959 := AffineClosure.negative t2925 l2925
def l2959 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2960 := AffineClosure.positive t2959 l2959
def t2961 := AffineClosure.negative t2959 l2959
def l2961 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t2962 := AffineClosure.positive t2961 l2961
def l2962 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2963 := AffineClosure.positive t2962 l2962
def t2964 := AffineClosure.negative t2962 l2962
def t2965 := AffineClosure.negative t2961 l2961
def l2965 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2966 := AffineClosure.positive t2965 l2965
def t2967 := AffineClosure.negative t2965 l2965
def l2967 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2968 := AffineClosure.positive t2967 l2967
def t2969 := AffineClosure.negative t2967 l2967
def l2969 : Linear 13 := ![1,-1,-1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2970 := AffineClosure.positive t2969 l2969
def t2971 := AffineClosure.negative t2969 l2969
def l2971 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2972 := AffineClosure.positive t2971 l2971
def t2973 := AffineClosure.negative t2971 l2971
def t2974 := AffineClosure.negative t2924 l2924
end W113Vega13.C08

namespace W113Vega13.C08.N2928
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2928
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2928.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xa6db05d506e43f9cd4caa,0x210010000111,[.raw 2 0x3df7fd5 8 0x13802012c020c04]⟩,⟨2,0x1e6d191adc984c8f6bca0,0x1210010000111,[.raw 2 0x1df7fd5 8 0x138020c04012c02]⟩,⟨2,0x2047f402407bc2f3cfdfc,0x21011000011,[.raw 2 0x3f75ff5 27 0x133022d340531322d022b0220141d021214110210140f5a0c6417]⟩,⟨2,0x492e7a31c7f84271811ea,0x11011000012,[.raw 2 0x3d75ff7 27 0x13302053814341432032b0a24061f081210110e10280c0a033c17]⟩,⟨2,0x1991de3cf628d8fc71ccc,0x11021000011,[.raw 2 0x3d7dff5 27 0x133022d382d370a2d012b6e240a1f0a190e181c1106100a0f6917]⟩,⟨2,0x328dc7fc6f5b3ab5b829c,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12e0219351e34012b0c200c1d021a0a10020f3c11]⟩,⟨2,0x31699be5273452479c214,0x110020000111,[.raw 2 0x35fffd5 25 0x1380205370f360f2e052d1e24041d04180417061102101e15]⟩,⟨2,0x15b1c4330b5e8599344bc,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x1512343341180675855d0,0x1100100111102,[.raw 2 0x17df55f 27 0x53814341432032b0a24061f081210110e10280c0a033c17013302]⟩,⟨2,0x10795f3160a75c3d50968,0x1100120111100,[.raw 2 0x17df55f 27 0x2d382d370a2d012b6e240a1f0a190e181c1106100a0f6917013302]⟩,⟨2,0x31ffb1a14860c0c2237c,0x100100111102,[.raw 2 0x37df55f 27 0x193823340f32192c022b3224041f081a04120a110a033c17012e02]⟩,⟨2,0x1d38316c4c49e5276f50a,0x120100111100,[.raw 2 0x37df55f 21 0x19351e34012b0c200c1d021a0a10020f3c11012e02]⟩,⟨2,0xf317f5d0259e2960e2bc,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012f02]⟩,⟨2,0x315e8204718f840dd20d4,0x1000120111110,[.raw 2 0x1fdf557 10 0x1350224020106013002]⟩,⟨2,0x194e9b350c0d4a03e0f26,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x2aab21b5341a89e3afc0e,0x110121000011,[.raw 2 0x35ddff5 8 0x12f022404013502]⟩,⟨2,0x3abdfc239387e4bb6d96a,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0xfe36af958239a16be950,0x121101010001,[.raw 2 0x375ddfd 36 0x4d83403a93004d82e2b2b072a1a2601fa24461f04a61d7818461201aa110d8b19012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2928.length) := [(0xe6a5f8114dfe5d0b9329c,1,20),(0x160813085a8b823e5aa188,1,26),(0xba70a367707e4eb54fd5c,1,33),(0x4f36e6564a91e350045ba,1,38),(0x3bab8b783af6e2df13162,1,41),(0xac5b2607d2c054813c458,3,18),(0x16b4b1c6374675c5dca4,3,19),(0x2b2b13fde81f4b6e0052c,3,40),(0x1146d3f809f51a425ccea,3,42),(0x3e13d1fe5db48918f6eac,13,45),(0x311574d1d1b7c32674482,14,46),(0x8e5bcb2a60a0398e35cc0,15,36),(0x1132ff5152228dd8a649a,16,43),(0x1bc530e1d26fd8e324dfdc,16,56),(0xdfc23afa8e47c634b060,17,17),(0x6a4132e5999a1c080e030,17,29),(0x15ca993be82ac9c60ff5b6,17,44),(0x52a5a7b7cc0e4d12db9ac,18,18),(0x386e59a18edb9aa096e62c,20,36),(0xadb6df8bf9994bc913c18,20,45),(0x10d5b69c0db972cc238c3e,20,54),(0x7cfd6ad6201da91ba95c,21,45),(0x138bbdc299a364f5c647e,21,54),(0x5e4b063e0f0bf5a6cc962,22,55),(0x69b33e15b8720e38bdc0e,23,45),(0x2d0666749e2e0a519b1dc,23,51),(0x7076ee470fbf9f063ddc4,24,24),(0xc01c1cde81d4ef043238,24,29),(0x3893446840516407de394,24,54),(0x1554cdd34b88f7ea55769a,24,56),(0x44d43675910772a7743f2,25,51),(0x7e8d395ae3ce14cf664b4,25,52),(0x7dc3410711c4107a8c91c,26,45),(0xfaaabda8c387415c9e774,26,46),(0x8e73b11bfacf913e650e,27,51),(0xd98f3f4b64d09e267ea70,28,36),(0x751e48ec8fce5df981424,29,31),(0xbcafe39e767b95337194,29,43),(0x5bf5cf01ca509a0362162,29,54),(0x6c4cd74a4fa42b980d5ce,29,56),(0x649e3eb15fd4ae9c3a9e,30,43),(0x10bef3556e8980d8723cd8,30,52),(0x60ffee017286ffc1e46d2,31,55),(0xaf432cca45c5358c078ee,31,56),(0x94fc99473d0d15aab0500,32,36),(0x1bc68bddc30b67f036b6,32,43),(0x22d6508f5b017c63ff928,33,33),(0x80d68f649a757f76eba40,33,36),(0x140274abf63292a7744034,33,45),(0x1f4a696e1b6b1d2656e72,36,38),(0x183329e80b762bbe82b4a,36,41),(0xa44a1a0f80ba0512e9ec,36,42),(0x4d018e1de421884f8264a,36,43),(0x230902d12b1702e98938b,38,45),(0x13464a7080794d736bab6,38,52),(0x122d644a4c9977d17bf2,40,43),(0xf5cd2703ff4a47dd83bf,40,52),(0x652e0cf0a5fdf416830b,40,56),(0xc77bd175a12fb8d6d6e,41,43),(0x15577f58f51c8abd1543,43,43),(0x22ea226404ca122f1e3e,43,44),(0xb98edca8e9a9c473e9d1,43,52),(0x345f97f586e2ad7b7c570,43,54),(0x255b394b1fd81d0337a33,43,55),(0x6a6bfc446842d1418af8c,46,46),(0x2cfeba80d62a898c56ae37,48,51),(0x7c5743dc81345bb9050b4,48,56),(0x143fd8cd72d0abfb9552bf,49,55),(0x4cd620f6978283f2426ec,50,55),(0x3399ce36b4d751f1a8bbe,51,51),(0x34c41ecd0dfa6b51ca815,51,54),(0x205968488b58106f15560c,52,54),(0xf95f0c320ca4a83cdeac1,55,56),(0x48b3b50c86eb89b43c9ce,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2928 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2928

namespace W113Vega13.C08.N2930
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2930
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2930.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x22a93,0x1100120111100,[.raw 2 0x17df55f 10 0x1350224020b06013302]⟩,⟨2,0x42d52,0x21011000011,[.raw 2 0x3f75ff5 25 0x133022d342d2d022b0220141d021614110210140f640c6415]⟩,⟨2,19811,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012f02]⟩,⟨2,6330,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12e0219351e34012b0c200c1d021a0a10020f3c11]⟩,⟨2,93569,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,80173,0x1100100111102,[.raw 2 0x17df55f 27 0xf340f32022b0a24041f04120a1108101e0c0a0b0a032817013302]⟩,⟨2,51499,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,64234,0x110121000101,[.raw 2 0x35ddfdd 10 0x1300224020206013902]⟩,⟨2,22790,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1b8af,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x1e2ba,0x1001020111010,[.raw 2 0x1f7f577 10 0x1390201300224020206]⟩,⟨2,9484,0x121101010001,[.raw 2 0x375ddfd 30 0x3238323432314b30052b012a0128032632240a1f461d141101e119012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2930.length) := [(543,0,0),(2144,0,1),(2107,0,2),(2112,0,3),(2941,0,4),(2525,0,5),(2215,0,6),(1430,0,7),(2520,0,8),(2595,0,9),(914,0,10),(2656,0,11),(2482,0,12),(1083,1,1),(1706,1,2),(2679,1,3),(3096,1,4),(1704,1,5),(1929,1,6),(2127,1,7),(1961,1,8),(1932,1,9),(1902,1,10),(2396,1,11),(0x2a72f,1,12),(30065,1,24),(0x19bd26,1,45),(0x979d8,1,49),(0x1624c1,1,55),(654,2,2),(2125,2,3),(2662,2,4),(2166,2,5),(2130,2,6),(2101,2,7),(2292,2,8),(2253,2,9),(1847,2,10),(2077,2,11),(1609,2,12),(81856,2,52),(0x87399,2,57),(1440,3,3),(2100,3,4),(785,3,5),(1463,3,6),(3066,3,7),(1527,3,8),(1496,3,9),(3184,3,10),(0x4ad6c2,3,11),(2208,3,12),(0x2470b,3,14),(34042,3,29),(0x106e17,3,35),(13806,3,43),(0x12b53f,3,48),(415,4,4),(972,4,5),(1788,4,6),(2943,4,7),(939,4,8),(1078,4,9),(3831,4,10),(1227,4,11),(1298,4,12),(1269,5,5),(1934,5,6),(2387,5,7),(2586,5,8),(2547,5,9),(2101,5,10),(1619,5,11),(1418,5,12),(546,6,6),(2939,6,7),(2171,6,8),(2126,6,9),(2203,6,10),(2457,6,11),(2167,6,12),(553,7,7),(2245,7,8),(2208,7,9),(1538,7,10),(2402,7,11),(2848,7,12),(1024,8,8),(2057,8,9),(2542,8,10),(1108,8,11),(1805,8,12),(981,9,9),(2523,9,10),(1093,9,11),(1777,9,12),(420,10,10),(3756,10,11),(3258,10,12),(570,11,11),(2098,11,12),(0x1f3435,11,49),(0x3015e0,11,52),(784,12,12),(73996,12,17),(0xea7c3,12,31),(0x13d224,12,35),(0x2556bc,12,36),(0x5204ba,12,45),(0x532324,12,54),(0x37fc6,13,36),(17901,13,43),(68418,14,52),(89733,14,57),(0x71122,15,36),(4710,15,43),(0x20785c,16,36),(2900,16,43),(0x2284f6,17,36),(0x6c5ba,17,52),(24786,18,43),(0xe4bd0,22,36),(0x60231,24,50),(18084,24,57),(0x64741,29,36),(0x24e2c,29,45),(0x21417,29,50),(0x9cb6e,30,52),(3314,31,46),(3310,31,52),(16838,31,57),(7078,32,43),(0x28b0e,32,57),(0x9e410,33,36),(0x1ff42,33,57),(21869,35,43),(0x198134,35,49),(0x19c2d,35,52),(0xa5fe7,35,56),(0x3b376,36,43),(0x3d835,36,45),(0x29c83,36,49),(0x348a54,36,52),(0x20a8b3,36,57),(1799,40,43),(65792,43,45),(70614,43,52),(6247,43,55),(66508,43,57),(8152,45,46),(0x15aa2c,45,49),(0x11023e,45,52),(0x10993a,46,50),(9875,46,54),(46404,49,50),(88856,50,51),(0x11a21b,52,53),(0x20b17f,52,54),(0x142d89,53,57),(0x1187a1,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(561,![14,-8,10,7,-15,24,40,-36,-8,-8,2,-38,11]),(1289,![0,3,-27,5,-18,11,-10,32,-9,-9,19,-40,-38]),(947,![18,14,37,-6,-15,-4,-36,15,-28,-28,22,-13,40]),(504,![12,2,19,5,-3,-21,-31,40,-3,-3,-15,36,4]),(566,![1,13,-6,-10,-13,3,-12,21,4,4,4,-23,-40]),(33,![10,-23,2,-38,-23,40,20,-25,18,18,-20,-32,-7]),(56346,![1,-1,3,-2,-1,0,-4,2,0,0,-1,1,2]),(1312,![27,11,4,-17,-40,-17,-7,25,-12,-12,39,-25,-33])]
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
theorem conclusion : AffineWireTree.Solves t2930 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2930

namespace W113Vega13.C08.N2932
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2932
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2932.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x11924466d76e5ae9ba44a,0x21011000011,[.raw 2 0x3f75ff5 29 0x1330205395a3405316e2d042b2a1d04122a1102102a0f01aa0c01c817]⟩,⟨2,0x79b8c1aa1b14475ca986e,0x11021000011,[.raw 2 0x3d7dff5 10 0x1330201350224020b06]⟩,⟨2,0x3f2cd34e291c2b14aaaac,0x1100120111100,[.raw 2 0x17df55f 10 0x1350224020b06013302]⟩,⟨2,0x53ac655b42a0ea78bde64,0x1120100111100,[.raw 2 0x17df55f 29 0x5395a3405316e2d042b2a1d04122a1102102a0f01aa0c01c817013302]⟩,⟨2,0x91e88cd08577880e3e056,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x189822b19d2f2906ef760a,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12e0219351e34012b0c200c1d021a0a10020f3c11]⟩,⟨2,0x3b38867c7c8998636cb74,0x120100111100,[.raw 2 0x37df55f 21 0x19351e34012b0c200c1d021a0a10020f3c11012e02]⟩,⟨2,0x6f23b02390f8b6c645908,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012f02]⟩,⟨2,0xeaf00d43609a4dae2431a,0x1001010111012,[.raw 2 0x1f77577 25 0xf3a2838193723330f32022b081a04120e1032013c15013902]⟩,⟨2,0x911ae487af45a67b5f2b0,0x110121000001,[.raw 2 0x35ddffd 10 0x1300224040135020104]⟩,⟨2,0x9d57e29dedcb971cc9f9e,0x1100100111102,[.raw 2 0x17df55f 27 0x53a053905340532012b0a24021a0412061106100a0c1917013302]⟩,⟨2,0xf5c15ad1651632df430e6,0x110010002111,[.raw 2 0x35f7fd5 6 0x13a02013802]⟩,⟨2,0x15cd123f843bdcbe41f16,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x59e0afecc02d9fae6998e,0x121101010001,[.raw 2 0x375ddfd 34 0x4a6393238323402933102c530182b0b28212605a81d5a1c6e186e1211ca19012d02]⟩,⟨2,0xec5b7141cd7406dc04c70,0x110010001112,[.raw 2 0x35f7f57 11 0x13a021938012b012a1907]⟩,⟨2,0x4af01f3d91bb8c4486a0,0x1020010101110,[.raw 2 0x1ff7757 34 0x12d0204a6393238323402933102c530182b0b28212605a81d5a1c6e186e1211ca19]⟩,⟨2,0xcc71f4f742adc91decc0,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13802013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2932.length) := [(0x3f2c4d6863c9926d954824,1,30),(0x178bd1fb3938081ca12ccc,1,33),(0x8ec3b6ff72d00679c38c2,1,38),(0x61aadbe1f5f5bd4548acc,1,41),(0x10193b52f779a288f4eeaa,1,42),(0x20d3bac8399f4c9adea2ec,3,13),(0x95408428ed56b9c0c6e62,13,52),(0x1130d1a111c1b52d8a6b54,13,56),(0x3ad34be241588c7e17e0c2,14,46),(0x6169221f06f40565e64e4,14,49),(0x1dd2e4403e8e20fc1be32,14,56),(0x257d859363fd26bc53944,16,24),(0x2c7c96349ccfda9178298,16,43),(0x6bc9bc3aeeaca8f9eef42,16,58),(0x2f711013fc422e113617c,17,29),(0x2887a7d1f38313fdeefa64,18,55),(0xb43517b38900368b604fa,18,57),(0xa848360a3d1cc65d278e,19,57),(0x4f7c702826b23c28b55bc,20,25),(0x839ab191faa3857a201804,20,36),(0x168332520ef6726a24b918,20,54),(0x134456aef580be24dfe8fe,20,55),(0x24ae23008ef6b9e1c1e802,22,45),(0x1ecd550ad9c01e4a05eb16,22,55),(0x353bf76974c2c48d20598,22,58),(0x1491c20083e5a0c6d3a4d0,23,45),(0x3aa2d8a8730e781a54d4,23,51),(0xff023e36be83a259de198,23,55),(0x6c2d81f848b81873f74b8,24,24),(0x33d695d6558a8287d8cdf8,24,36),(0x10754faf44a3623202ad18,24,45),(0x1db258972071710f06b432,24,51),(0x89707fd3c72e627e1ba20,25,29),(0x2226c4ca9bcaaafcde0536,25,51),(0x3d326a0f95cf8c6e22515c,25,52),(0x3aaea8d440956ece818a84,25,56),(0x71c5b79af7d6c760ea4e,26,45),(0x21313e6b84dfdb924e7202,26,55),(0x4a77255efa8a9a0d50ee58,28,36),(0x3c17faaf65c362346ba4,29,43),(0x10a37f6af0c9f247cbab46,29,57),(0x1f83880248b7ac3233b4c,30,43),(0x55e481bd55e46b89557032,30,52),(0x96b1a096ec254520d5308,31,45),(0x1a782fa3e8fcacc1f3561a,31,52),(0x273ae4008a8e28c8d1d12,31,55),(0xa5632054b181ac7522ac4,32,36),(0x79677696c9e8922e5a30,32,43),(0x1ceaae4b45b0ecac5b53ca,32,56),(0x314e532c6534d38f9eb91a,33,58),(0x464e102f018cea3ed9370,35,43),(0x442a4c0860600f976d72a,36,38),(0x46579c8baf413037653ba,36,41),(0x2bff905f3ab22b14cade0,36,43),(0xaa595f225315dec414212,38,52),(0x39938441c0c35f16dc0f,38,56),(0x32e0f2293ccd13988661,40,43),(0x4920c6d92653d592e8a7,41,43),(0x1259d0776f2cba80d58ec,42,50),(0x54a857ef29416cc3353a,43,43),(0x472b441fd55269fff3860,43,44),(0x67d333efc06bfb6d7aa5f,43,45),(0x1640c76e42501cfe72cd8,43,52),(0x4aff326e845a454ce9f6,43,55),(0x59893813db018ebe64f403,45,45),(0x7e3eb107f728559f83ff1,45,56),(0x10ebfbce0abbac04b1ebd4,46,51),(0x9673868008625b15f25f21,48,51),(0x48eb7525040ea22ab8dc6c,48,56),(0x557700c38e365368c44396,49,50),(0x3e0ee4d576b83866572f4,49,58),(0x61167b9f1e6920ad6ca88,51,51),(0x32f214b777f544d3452f06,54,56),(0x8e121edb7684cd234df0e,55,56),(0x20b74ad1cdc8b10b893dab,58,58)]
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
theorem conclusion : AffineWireTree.Solves t2932 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2932

namespace W113Vega13.C08.N2933
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2933
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2933.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x33a61,0x21011000011,[.raw 2 0x3f75ff5 29 0x1330205395a3405316e2d042b2a1d04122a1102102a0f01aa0c01c817]⟩,⟨2,0x1b4ce,0x1100120111100,[.raw 2 0x17df55f 10 0x1350224020b06013302]⟩,⟨2,0x46c95,0x1001010111002,[.raw 2 0x1f7757f 34 0x233855372d3414333c320f302d2e142d052b1e2408180c17780301961b0139020104]⟩,⟨2,69780,0x121101010001,[.raw 2 0x375ddfd 34 0x4a6393238323402933102c530182b0b28212605a81d5a1c6e186e1211ca19012d02]⟩,⟨2,4026,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,56977,0x110101000211,[.raw 2 0x35ddff5 8 0x139020104013502]⟩,⟨2,52597,0x110101001112,[.raw 2 0x35ddf57 36 0x13902030201067d3a73372334283378325530232e282d0a2b3c2410180217161001f51b]⟩,⟨2,45306,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x2692e,0x110010201111,[.raw 2 0x35f7f55 35 0x53701af3401af2f082b02c02302213e1f0e1e461a061604124610060e02e31b013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2933.length) := [(1240,0,0),(3582,0,1),(3113,0,2),(3429,0,3),(2327,0,4),(3537,0,5),(3806,0,6),(3683,0,7),(2953,0,8),(3545,0,9),(3734,0,10),(2800,0,11),(3718,0,12),(1661,1,1),(3392,1,2),(2987,1,3),(3572,1,4),(3144,1,5),(3138,1,6),(3148,1,7),(3237,1,8),(3117,1,9),(3013,1,10),(3184,1,11),(0x418bdc,1,12),(0xbdaf9,1,13),(0x33cc07,1,14),(0x198e9a,1,16),(0x61735,1,17),(0xba376,1,24),(0xa07ed,1,32),(0x62639,1,33),(94001,1,36),(86830,1,43),(0x263cfd,1,45),(2037,2,2),(3038,2,3),(4064,2,4),(3692,2,5),(2955,2,6),(2250,2,7),(4131,2,8),(3033,2,9),(2287,2,10),(3239,2,11),(3863,2,12),(1742,3,3),(3502,3,4),(3096,3,5),(3133,3,6),(3180,3,7),(3262,3,8),(3192,3,9),(3401,3,10),(3551,3,11),(2583,3,12),(0xd3a36,3,13),(0xf562a,3,14),(0x9bbb33,3,36),(0x28cb3,3,43),(0x51fed3,3,45),(0x224c7d,3,54),(0x4c89b,3,55),(0xd4683,3,58),(1387,4,4),(3654,4,5),(3367,4,6),(2864,4,7),(4222,4,8),(3410,4,9),(2903,4,10),(4035,4,11),(3655,4,12),(1622,5,5),(2833,5,6),(2964,5,7),(3815,5,8),(3167,5,9),(2681,5,10),(3799,5,11),(3139,5,12),(1611,6,6),(3585,6,7),(2812,6,8),(3198,6,9),(3452,6,10),(3350,6,11),(3154,6,12),(2076,7,7),(1992,7,8),(3366,7,9),(4101,7,10),(2319,7,11),(3063,7,12),(2245,8,8),(3003,8,9),(2186,8,10),(3441,8,11),(3331,8,12),(1594,9,9),(3342,9,10),(3035,9,11),(3095,9,12),(2108,10,10),(3052,10,11),(2564,10,12),(1166,11,11),(0x299a6,11,12),(0x1d635,11,43),(2356,12,12),(0x14c0b0,12,14),(0x817a41,12,36),(0x25b53,12,43),(0x1fc4ed,12,45),(0x57656a,12,54),(0x5d5ef2,12,57),(8172,14,36),(0x1f7f3,14,46),(0xf207d,14,52),(0x7b4a9,16,36),(3943,16,43),(0x46ba3,16,52),(99921,17,36),(0x2689b,18,54),(0x5725b,18,55),(20795,19,43),(0x1d547,19,45),(7164,20,55),(0xe56ed,22,55),(28072,23,55),(0x3594b,24,36),(0x234fb,24,50),(79662,29,31),(10169,29,43),(0x1ce96,29,50),(0x8d5b6,31,51),(0xa4bb7,31,52),(0x2b411,32,52),(10675,33,43),(0x75e19,33,52),(0x3de64,35,49),(0x61db7,35,51),(74715,36,43),(0x1f0a4d,36,45),(0x6a578,36,50),(0x33a491,36,52),(0xd54e7,36,55),(2243,43,43),(0x1e78c,43,45),(86460,43,47),(61751,43,52),(0x18304f,45,46),(0xb92a5,45,49),(0xcd2f2,45,50),(0x2283dd,45,52),(0x166c44,45,55),(0x3e8ec,48,51),(21247,49,50),(0x19a3aa,49,57),(0x1c74ae,50,51),(0x480b1,50,55),(0xae456,51,51),(0x172d52,52,54),(0x10613e,52,55),(93896,54,56),(13234,55,55),(0x1e040,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2023,![6,3,0,13,7,-28,12,-7,-8,-8,16,40,13]),(954,![5,12,18,-17,4,1,-1,-4,5,-2,-18,-1,40]),(3631,![16,0,8,-6,-7,-19,-7,12,5,1,-2,40,-1]),(382,![15,0,-28,-5,-21,-16,11,36,-40,6,28,-15,1])]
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
theorem conclusion : AffineWireTree.Solves t2933 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2933

namespace W113Vega13.C08.N2936
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2936
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2936.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x6ef67cc60ba8cea743c,0x21011000011,[.raw 2 0x3f75ff5 25 0x133022d342d2d022b0220141d021614110210140f640c6415]⟩,⟨2,0x728a5882c5557003600,0x11021000011,[.raw 2 0x3d7dff5 10 0x1330201350224020b06]⟩,⟨2,0x71667a16a28bdaa895e,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12e0219351e34012b0c200c1d021a0a10020f3c11]⟩,⟨2,0x39294884051f7b17e08,0x111021000011,[.raw 2 0x357dff5 8 0x12f020135022404]⟩,⟨2,0x5fd92c7f7b971e55faa,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x4926ee39966112555fe,0x120100111100,[.raw 2 0x37df55f 21 0x19351e34012b0c200c1d021a0a10020f3c11012e02]⟩,⟨2,0x3b515bc054dfc5a6178,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x7500e173b52a7f9250,0x1020010101110,[.raw 2 0x1ff7757 32 0x12d0201963701963401af300c2b0b28062601f01d3c183c11320e320c05ee17]⟩,⟨2,0xb8e8b0a9c01ed1af97c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012f02]⟩,⟨2,0xefb054b4f331f68757e,0x10010002111,[.raw 2 0x3df7fd5 8 0x13902012c020c04]⟩,⟨2,0x58da286e5ed095133ba,0x10010001112,[.raw 2 0x3df7f57 19 0x13902032b022a0128192514130a1214117d0f]⟩,⟨2,0x32a8a95f75f8c711060,0x121101010001,[.raw 2 0x375ddfd 32 0x1963701963401af300c2b0b28062601f01d3c183c11320e320c05ee17012d02]⟩,⟨2,0xb3162ea65729d51a3a,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x224fe5ade9922fe1e,0x110121000001,[.raw 2 0x35ddffd 10 0x1300224040135020104]⟩,⟨2,0x3e28608a9383a8ad874,0x110121000011,[.raw 2 0x35ddff5 8 0x12f022404013502]⟩,⟨2,0x5fe41bd0981c15fe4f4,0x110100201100,[.raw 2 0x35dff5f 26 0x13402012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x122bfd5352a74e05088,0x110100201110,[.raw 2 0x35dff57 41 0x1340201047d3701fa3405bc3002c52d1a2b032a082601fa2403cc196418501701b41103f40c09c91b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2936.length) := [(0x52d5a88b252a387e46c,1,14),(0x57a36090061471b41140,1,27),(0x6250035994fcbec012e,1,38),(0x1c72d5daa523a4bfc60,1,42),(0x8adbb142aa770f911e6,1,55),(0x1da8dd7143401a517a90,3,13),(0xbfee5a4376ffa33a3e,12,40),(0x1c6a6c899dab85f5a16,12,43),(0x2395f3d6a1b2995654c,13,52),(0x1639046b836df704da24,13,57),(0x9a03436e6b64cc567bc,14,16),(0x6f4931570c1ff12a80c,14,29),(0x11a7131ebd47670fe9a6,14,46),(0x78711bbe7dba1c117b6,14,52),(0x3d554d6853c721b0200,15,36),(0x1ccc2ad66f3b6fd549b4,16,16),(0xc1e25cafa9038e69ef8,16,24),(0x5dc19f7cd5beb66c538,16,43),(0x1527b1cb0f898b9e6fa,16,56),(0x6943478124e387e3ef8,17,29),(0x252eee2436720fd3bf8,17,36),(0x77a6e5d7b6842a026c0,17,46),(0x18203c23c61e41534d7e,18,48),(0x9dd25598eaaf1f6f708,18,54),(0x9c1bc8ace1948d91264,19,25),(0x894b2dd3aebc05273fc,20,25),(0x3a1eda317079613d0b30,20,36),(0x178777f1602de97d03be,20,54),(0xe09f8b868e34e90238e,21,57),(0x219058ebf0ee3ee9faca,22,57),(0xbbc279da71484e4e8c0,24,24),(0x4f98293055f311ed9e,24,43),(0x112a153627e31faf1648,25,45),(0x6fe948e3c19852f2bac,25,50),(0xd9fb50f9c338ef9efa,25,52),(0xbff6d980c053bbc63c8,26,36),(0xbfc034c350f6f01a774,26,57),(0x775f0fe796aa32b60bc,27,57),(0x334f2c52db996ff28448,28,36),(0x5c09340784f1a35cd4a,28,54),(0x5116ce4415965a405b4,29,32),(0x53ce38cea976c344cffc,29,36),(0x17fe15fca061fb69ba2,29,43),(0x11c1ecf77eee422979be,29,54),(0xb3b34b26c993cd0c478,29,55),(0x1872f0abc78d7be5bd0a,29,56),(0x2379adac37ed3a13d55c,30,52),(0x55435001184415b1962,30,57),(0x928e33263422ea3945c,31,52),(0x9109f628944fd1d5dda,31,57),(0x2570989ebff26cdb2c70,32,36),(0x15457b3460e621a984b4,32,45),(0x1ff5e098bb2539ceb3e8,33,45),(0x56510e81ccffb081f56,33,54),(0x29a3d3e9f3e20baca0a,34,43),(0x1e4aa0cdc486b0fa98c,36,38),(0x81448a568f9e829e25c,36,43),(0xe20d6bccfcc7d47ec2,38,44),(0x1aa9d18f433d0f930e0,38,52),(0xb6ad020d3157c77742,38,57),(0xa3e8036e28b0ce3c64,40,57),(0x4664634ce4d2004b25,43,43),(0x18952a11826b5d5cd42,43,44),(0x924e6124dd30f6df19,43,45),(0xbb01e82174b6c6683,43,52),(0x4432d58b082c824aedc,43,54),(0x13abe00ebc909db72265,44,54),(0x750428fb414b5db955a,45,45),(0x98ed8ea1a37144f6bc5,45,55),(0xc193cba9c68c91aab9a,46,56),(0x1e568646a1754c200f63,48,48),(0x3628125cac0ebd354b8,50,50),(0x2f40a32d9988eee4a85d,50,51),(0x34061c2ab0823679f60,52,54),(0xcc8fc0dffcb67b8c9e3,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2936 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2936

namespace W113Vega13.C08.N2937
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2937
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2937.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x4be83d7e2bd8bd8ed4e,0x21011000011,[.raw 2 0x3f75ff5 25 0x133022d342d2d022b0220141d021614110210140f640c6415]⟩,⟨2,0x4357ba77635e4e0b0d6,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12e0219351e34012b0c200c1d021a0a10020f3c11]⟩,⟨2,0x21953543472145cc952,0x11021000011,[.raw 2 0x3d7dff5 10 0x1330201350224020b06]⟩,⟨2,0x124c23becf09d99037e,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x3c408187354893aa190,0x1100120111100,[.raw 2 0x17df55f 10 0x1350224020b06013302]⟩,⟨2,0x396a609d3b2e0e570d0,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012f02]⟩,⟨2,0xb510c441a27849067e,0x1110010001112,[.raw 2 0x15f7f57 33 0x138020c042d393737053637343c33143205302d2c032b1424101912180a12691b]⟩,⟨2,0xa0af1b97b91e761170,0x1020010101110,[.raw 2 0x1ff7757 32 0x12d0201963701963401af300c2b0b28062601f01d3c183c11320e320c05ee17]⟩,⟨2,0x136b9ddbe2790b864c0,0x121101010001,[.raw 2 0x375ddfd 32 0x1963701963401af300c2b0b28062601f01d3c183c11320e320c05ee17012d02]⟩,⟨2,0x42241d00981c1773a1a,0x210010001111,[.raw 2 0x3df7f55 6 0x13802013902]⟩,⟨2,0x1917370ddadbbbc0544,0x110010001211,[.raw 2 0x35f7f75 10 0x1380201390137013506]⟩,⟨2,0x31206b896f89d531884,0x110010001112,[.raw 2 0x35f7f57 32 0x1380202933902933701e13401e12e0b2b0128641964180a150a146e1204a617]⟩,⟨2,0x16f7d13589bb1326ca6,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x19c24834b016622d8b2,0x110100201100,[.raw 2 0x35dff5f 26 0x13402012901260a210a1e141a40190a170a150a130a0d01d215]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2937.length) := [(0x1c3d2e2cfd12376f156c,1,15),(0x2c9e61cfb7b8b1a4c6a8,1,17),(0xffa4216655fae79077c,1,19),(0x9a1ae8e9a1341f06488,1,24),(0x368880df6cc911cb35c,1,27),(0x1905938f01ebce899f98,1,30),(0x7edd84cc2146407bca0,1,32),(0x7bec5f7c694fbd3c6d0,1,33),(0x27aee5e8f95af68ee1e,1,42),(0xfc5898afe08a60e5470,3,13),(0x1753d26a0dc118de0560,3,14),(0x826afe46f6e52c02a54,3,15),(0x1114c8371fe51acdc50,3,38),(0x4b749ffa82601080ebfa,3,48),(0x45f6d0d89fd145680a64,3,54),(0x25a89411d7160808992c,12,56),(0x8c199ea281c87326bc,13,43),(0x52a538612cff974074,13,45),(0x987a9c52295169370ce,13,55),(0x5f28c69cb398a85dae0,14,52),(0x6e983ef5787b9da00d8,16,16),(0x7b2c62c3dd186e18240,16,24),(0x29b2bf6c89fbb16d648,16,43),(0x4d7f4ec3b6c2f7f51a4,16,56),(0x8fad5c71f872cdf2a,18,43),(0x1bfab32bdddbc53b424,18,54),(0x48cd45161632f7046e4,18,57),(0x2ad8edd2372ab68738,19,25),(0x50bde986f3e41c7ca6,19,43),(0x3f7611a462f389047e,19,50),(0x67657c48e4771b9ad40,19,57),(0x3e53803b77383d8eb54,20,25),(0x3211d63e506dc6af47a4,20,36),(0x8176b76f7676a954190,20,54),(0x4eaecc8a36f76e0dca,23,43),(0x3d4803b0d38e6d5ad6c,24,24),(0x5df591af0353f7a036,24,51),(0x55262a784aa9625b2b0,24,54),(0xdb74a912ba46d107344,24,56),(0x103276af6af9a99b69c,25,29),(0xadef1b36fdfb7450e30,25,46),(0xaa19046fb1f74782956,25,52),(0x73c35ace905f8f38b28,26,36),(0xe978461858ee7bf65bc,29,36),(0x9a5a3a2d479c7748abe,29,54),(0x36289e16769d9da3e70,29,55),(0xa9462bd58459f1de5ec,29,56),(0x3866f9feb612fd56e6,30,43),(0x30b6c7ae6bdc624418a,30,52),(0xede894f85613a880e,31,43),(0xdffa4d38c7e18b420a0,31,52),(0x1fb03e6d35d6667b474,31,56),(0x1f2bdc83619426d1c268,32,36),(0x6317d5deadfd4628994,32,45),(0x1071643e0bdd83e2d930,32,52),(0x94b12895bd32d36d34,33,36),(0x45660465d4697f8ec42,36,43),(0x11426e5817987012dd44,36,44),(0x1ea24b859a1ae84702,36,45),(0x2cbf75ffd41c49256f70,36,52),(0x5984c84cd9b1762c2f,40,45),(0x3336c5a20c45bef15,41,43),(0x258446f468b761df29,43,43),(0x72e2de00612ea9149c,43,44),(0x2628c30f8c46789a3d7,43,54),(0x1243a4b6ad75c45ef81,43,57),(0xfdda663ca92a0ea6cfe,45,45),(0xf9b27ffbbf49f6e5227,45,46),(0x1529fca3331775d531d2,48,52),(0xbb74ca64d2c345ba730,49,56),(0x800bc5e00075cc59019,50,50),(0x33f955faed52339065c3,50,51),(0x14f35e18102f85fe6a4e,51,51),(0xdc4195ac0848333544c,52,54),(0x4fec58ca2a8cb022e86,54,54),(0x8e5d3642a52103ed3cc,54,55),(0xa49e21e6e6ccf42e83,55,57),(0x10721113a29ee93b26e5,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2937 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2937

namespace W113Vega13.C08.N2941
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2941
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2941.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x732fa48,0x21011000011,[.raw 2 0x3f75ff5 25 0x133022d342d2d022b0220141d021614110210140f640c6415]⟩,⟨2,0x791c96d,0x1100120111100,[.raw 2 0x17df55f 10 0x1350224020b06013302]⟩,⟨2,0x3166f4f,0x110012000111,[.raw 2 0x35f7fd5 8 0x13b020138020304]⟩,⟨2,0x6610f74,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020304013b02]⟩,⟨2,0x8ec276a,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012f02]⟩,⟨2,0x3ade455,0x110012001111,[.raw 2 0x35f7f55 8 0x13b020304013802]⟩,⟨2,0x17c9d7,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13802013b020304]⟩,⟨2,0x6eac828,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x8feb788,0x121101010001,[.raw 2 0x375ddfd 32 0x1963701963401af300c2b0b28062601f01d3c183c11320e320c05ee17012d02]⟩,⟨2,0x11887f9,0x110010201111,[.raw 2 0x35f7f55 33 0x53b46340530462f032b0182230221181f041e1e1a021602121e1001911b013802]⟩,⟨2,0x1d7b5e0,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x386caca,0x1101021010011,[.raw 2 0x177ddf5 37 0x1390202ac3702933606a03401e13304bf3004a62d0b2b012802c527089a2402ca180af817]⟩,⟨2,0x4c299f,0x10120101100,[.raw 2 0x3ddf75f 37 0x2ac3702933606a03401e13304bf3004a62d0b2b012802c527089a2402ca180af817013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2941.length) := [(0x87212,0,0),(0x10e311,0,1),(0x10e1d8,0,2),(0x10e3db,0,3),(0x10e6c6,0,4),(0x10e327,0,5),(0x10e4bc,0,6),(0x10e1d3,0,7),(0x10e367,0,8),(0x10e3af,0,9),(0x10e4eb,0,10),(0x10e472,0,11),(0x10e3a3,0,12),(0x87231,1,1),(0x10e377,1,2),(0x10e30c,1,3),(0x10e37a,1,4),(0x10e3f1,1,5),(0x10e47f,1,6),(0x10e3e6,1,7),(0x10e4e1,1,8),(0x10e328,1,9),(0x10e458,1,10),(0x10e3e3,1,11),(0x10e3ef,1,12),(0x7209e8,1,14),(0x86f4a,2,2),(0x10e56f,2,3),(0x10e577,2,4),(0x10e4ac,2,5),(0x10e846,2,6),(0x10de43,2,7),(0x10e156,2,8),(0x10e2a7,2,9),(0x10e969,2,10),(0x10e568,2,11),(0x10e7d4,2,12),(0x872ec,3,3),(0x10e3c1,3,4),(0x10e389,3,5),(0x10e236,3,6),(0x10e506,3,7),(0x10e21e,3,8),(0x10e63d,3,9),(0x10e2e1,3,10),(0x10e494,3,11),(0x10e341,3,12),(0x1f7d7971,3,13),(0xf44065d,3,32),(0x6f8e1a0b,3,36),(0x49d675,3,38),(0x2ac2bfb,3,43),(0xb4709a5c,3,45),(0x3de88250,3,46),(0x32546f69,3,48),(0x1b1b75f3,3,51),(0x75641833,3,54),(0x45af4d89,3,56),(0x871ee,4,4),(0x10e3ca,4,5),(0x10e206,4,6),(0x10e4c8,4,7),(0x10e3c8,4,8),(0x10e46b,4,9),(0x10e0fa,4,10),(0x10e285,4,11),(0x10e238,4,12),(0x8716d,5,5),(0x10e36d,5,6),(0x10e52b,5,7),(0x10e407,5,8),(0x10e3ad,5,9),(0x10e433,5,10),(0x10e4ce,5,11),(0x10e394,5,12),(0x87026,6,6),(0x10e8cb,6,7),(0x10e63d,6,8),(0x10e4c9,6,9),(0x10df91,6,10),(0x10e27a,6,11),(0x10e105,6,12),(0x86ef3,7,7),(0x10e1f6,7,8),(0x10e1eb,7,9),(0x10e998,7,10),(0x10e50d,7,11),(0x10e845,7,12),(0x87220,8,8),(0x10e0bf,8,9),(0x10e6c7,8,10),(0x10e3a0,8,11),(0x10e635,8,12),(0x87235,9,9),(0x10e638,9,10),(0x10e565,9,11),(0x10e5ff,9,12),(0x86eb8,10,10),(0x10e1d5,10,11),(0x10df81,10,12),(0x87164,11,11),(0x10e324,11,12),(0x8701f,12,12),(0xa9ea2610,12,54),(0x92105121,12,58),(0x18bdecc,13,43),(0x267c736,14,51),(0x6e9d8,15,43),(0x21de21f,16,31),(0x236fc73f,16,36),(0x2cdc577,16,43),(0x2abbda0c,16,45),(0x48e7f61,16,55),(0x1f937be2,17,58),(0x11ab43f,18,43),(0xd73b317,18,45),(0x5731eb6,18,54),(0x112717b,23,43),(0x3cb05fea,24,36),(0xed1b46,24,43),(0x5fd9fc0,24,45),(0x152c7a36,24,52),(0x13f2e28f,24,54),(0x1a29c9b7,24,58),(0x23d47896,29,35),(0x2dd0e5ca,29,36),(0xbfd703,29,43),(0x9ac2165,29,52),(0x1643c704,29,54),(0x69c9602,29,55),(0xddceb30,29,58),(0x131a593d,31,51),(0x1020c9c0,31,52),(0x1566e701,33,36),(0x8acfae3,33,52),(0x1b28ef9f,33,58),(0x555b821,34,54),(0x4ce1b8a,36,43),(0xd050d620,36,45),(0x74c34b3b,36,52),(0x18d5e803,36,54),(0x7ffab7d9,36,58),(0x14679f,43,43),(0x12896c5,43,54),(0x92a6a2,43,56),(0xc67a0d,43,58),(0xd2d1ad0,45,49),(0x5b0631d3,45,50),(0x1b50fb67,45,57),(0x14353a8d,48,55),(0x3516c65c,48,58),(0xa71b376,49,51),(0x14314512,50,51),(0xeef7de1,50,57),(0x5413ae55,51,53),(0x1ff5ad65,51,55),(0x1fff2f1a,51,59),(0x1b8dfd6e,52,52),(0x5b76dad5,52,54),(0x2fcdab15,52,58),(0xea98a48,54,56),(0x9671653,55,57),(0x150d1e05,56,56),(0x2a17f00b,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x7f105,![8,0,-28,16,-6,17,26,-40,-20,-10,21,-2,27]),(0xb29c9,![33,11,34,3,-26,-18,-33,25,-37,-33,25,9,40]),(0x4cdf2,![15,2,32,-2,-19,5,-25,29,12,13,-40,-15,-23]),(0x2204a3,![4,0,13,3,3,-31,6,14,2,-13,4,40,-15]),(0xbc742,![5,-15,8,40,3,1,-11,-6,-37,31,-2,13,4])]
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
theorem conclusion : AffineWireTree.Solves t2941 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2941

namespace W113Vega13.C08.N2942
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2942
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2942.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x210ad22ea81b3a13ee19290,0x1002100111000,[.raw 2 0x1fdf57f 23 0x13b0219361934012b021e021d0a1b021a160e28013713]⟩,⟨2,0x5597537a2acfa0ed789521f6,0x1001200111000,[.raw 2 0x1f7f57f 27 0x13b0219391937062b012a01fa240a1f3c1e3c1b0a0f320e02c515]⟩,⟨2,0x13f477373fbf3657223b704e,0x1002100111100,[.raw 2 0x1fdf55f 30 0x643b143a3c373c3528342831012b081d081a10180214221101cd19012f02]⟩,⟨2,0x1182c723ce89c6825fe289a,0x1102100111100,[.raw 2 0x17df55f 27 0x2d3b143a2d34012b0a1d0a1a121814110210120e5a0b7317013302]⟩,⟨2,0x13acb15567fd1149e0e10c82,0x1120100111100,[.raw 2 0x17df55f 23 0x503b032b02212020021602131e10040f200e5513013302]⟩,⟨2,0x30f516c8c772343c864834de,0x1001010111002,[.raw 2 0x1f7757f 33 0x463b193919361e324630462d042b081f061a0a1812120a101403781b0137020b04]⟩,⟨2,0x40234b3ee51a1528606a6bb8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012f02]⟩,⟨2,0x4e192586a5ad3f4c9b08199c,0x12011000011,[.raw 2 0x3df5ff5 27 0x133022d3b143a2d34012b0a1d0a1a121814110210120e5a0b7317]⟩,⟨2,0x140cbe4e43e942ae55c1881a,0x121011000011,[.raw 2 0x3775ff5 25 0x12f02643b05383237322d022b022114200216160f140e6915]⟩,⟨2,0xb2a10fdf807c87c12597780,0x1101021010011,[.raw 2 0x177ddf5 37 0x1390202ac3702933606a03401e13304bf3004a62d0b2b012802c527089a2402ca180af817]⟩,⟨2,0x571f1d2ef71c6856e5662f4,0x1101012010011,[.raw 2 0x1777df5 12 0x13902013701360134020c08]⟩,⟨2,0x26a25b06786e5cd81c3f57b6,0x1001011210001,[.raw 2 0x1f75dfd 35 0x7d3804bf3003c22d1a2b082a032601fa240284193218501701b41107cf170134020104]⟩,⟨2,0x53ffbca120900ac84a592f34,0x1201011010011,[.raw 2 0x1f75df5 6 0x13902013402]⟩,⟨2,0x18a7f6388688fe3cfbca0ac8,0x110211000111,[.raw 2 0x35f5fd5 27 0x19391937062b012a01fa240a1f3c1e3c1b0a0f320e02c515013b02]⟩,⟨2,0x1b04a75be1d9a2ee8a269d74,0x120100111100,[.raw 2 0x37df55f 21 0x19351e34012b0c200c1d021a0a10020f3c11012e02]⟩,⟨2,0x3f57c28c4193a4e8f050edc4,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x14e3cfaf5042d3348a817562,0x1100100111210,[.raw 2 0x17df577 10 0x13a0201370135013006]⟩,⟨2,0x308c82225f4c532f9de9c6a4,0x110110201100,[.raw 2 0x35d7f5f 37 0x3a934039030102b012801aa1e0a1b0a1a01a01801a0100a0f06d215013b01390137022308]⟩,⟨2,0xf48b445fa95e78ae7dba330,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13b02492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115]⟩,⟨2,0xcb04c3c17e596eee52df1a6,0x1110210000111,[.raw 2 0x15f7fd5 17 0x1310224020b06013b01370136012c0209]⟩,⟨2,0x1627a90e748d722db1b57690,0x110011200111,[.raw 2 0x35f5fd5 29 0x492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115013b02]⟩,⟨2,0x84620218335015ee0bf7b0,0x110121000001,[.raw 2 0x35ddffd 10 0x1300224040135020104]⟩,⟨2,0x10ff3f8e7bf834ebb39df398,0x110201000111,[.raw 2 0x35fdfd5 33 0x137020b0401963b3239323632331930022b0129012832240a1f3218281001e119]⟩,⟨2,0x571f1d2ef71c6856e5662f4,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xe6863b7ed11091dd7f272c0,0x121101010001,[.raw 2 0x375ddfd 35 0x1963b7d377d34019630102b012a09280b260a1f01d21d281b3211320e06871b012d02]⟩,⟨2,0x119737ea5df60bd0f4c1e914,0x110100201110,[.raw 2 0x35dff57 35 0x1340201047d3804bf3003c22d1a2b082a032601fa240284193218501701b41107cf17]⟩,⟨2,0x5af994b6b53f7222d73c4d2,0x1120010101110,[.raw 2 0x17f7757 37 0x12d020b0408cc3b0ac63706a0337d3103a930362b0a28362602c01d321c3218321110e619]⟩,⟨2,0x1db352245ee70847c6c8511a,0x1201111000,[.raw 2 0x3f7d57f 17 0x13b01370136012c020901310224020b06]⟩,⟨2,0x36d8b20b5954864605d14ce,0x110010201111,[.raw 2 0x35f7f55 33 0x5a3405305a2f042b01aa230221201f061e261a021602122610020e01b91b013802]⟩,⟨2,0xeda0f53faac66ccc8527a80,0x10010201111,[.raw 2 0x3df7f55 25 0x28341433142d012b081f021e081a081902162d130138020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2942.length) := [(0x2cecfd77c6dec4017a7c9308,3,40),(0x846eee8c68468aca346dd778,13,14),(0x60fde9e741bc157b42d257ac,14,14),(0x26c13a0593dbf89e4009f4ac,14,25),(0x4d1baf880ba3be88b3a3c1a,15,43),(0xd0684b3e0ac1206582b78978,16,16),(0x2e8e3f355116476ebcda5ed4,16,31),(0x1a667022a1213e55b4de7ace,16,43),(0x2b8e5bba0989da286e5b74fc,17,19),(0x1b7c26100a693ad117954020,17,56),(0xe1b0b51d81792c63202af28c,17,58),(0x8ceda4403d0ce5bfe217012,18,43),(0x82090ae7a8303042a4af298c,18,58),(0x2d48f7912521801184bdfb4,19,19),(0xa3368fea7293be1f717ecb2,19,44),(0x20a5724f99e3c1b033b3cafe,19,58),(0x9466163c5ff9985a9fb62f4,20,43),(0xe6dc05a617c69798df35b1c0,22,36),(0x1ef39fe5992b4ca22c88406,22,43),(0x149fb96db412ac63fdfe2f0a4,22,45),(0x55ce5c44d10286fe02229aa,23,43),(0x222cc250ca3f711dd5bb9c0,24,24),(0x5fa4ff6c88fcebf2577d24,24,25),(0x34ea2b5d24c3690deb52d4a,24,42),(0xf027130d32e23f5a9100468c,24,50),(0xa29293d80f4be53e6a6f088,24,56),(0x40776aac0398d113cc0ff1d8,25,26),(0x3aadbc504970c87db20bf69c,25,29),(0x13256b248d02a091fcc8912ea,25,49),(0x18fd856914f6ec15ff56b77ec,25,59),(0x177542b9462e2664e4212c,26,43),(0xeef8d627cc4b5140cde40464,27,52),(0x9fb84f5b36b0fd33ecf8d06,28,58),(0x1d7331fe2587df2a2c203228,29,30),(0x2f1d4de7f7a017e2b6fe4154,30,31),(0x48310d1b07bea72a1df43070,30,52),(0x7acf6ecfa367e7c57cbb7c0,31,32),(0x2e36c993d6e1663cc285716,31,41),(0x52ed0bd4dcbcfbe48b5fffd4,32,33),(0x1771e84ea6ca13783e026b6,32,43),(0x142eedf45a944bb535e779b8,32,55),(0xc0a893acded81793c111d82,33,43),(0x15514f5e422d872034012a84,33,55),(0xa391960eacd43935a316d38,38,45),(0x1aa678043b900cf007972315,38,52),(0xbe1b22814dbd84f786914ca,38,55),(0x59b09b35b19a1fdffdc5a7d2,38,59),(0x1fc36416b3ae5dcdf4e1896,40,43),(0xe77e86688ea7c7df8e51f15,40,45),(0x3742ad64de982106eda599d,40,51),(0x13fdc9b4d2acb23497a7c429,40,54),(0x157766d21ba3e299f09cd3f2,40,57),(0x150debfcb9d123af753a7e1d,41,52),(0x129b7508ee16b51438d8ad29,41,55),(0xee1e8854fa19d4f6df99bc,42,43),(0x650e93321609fdcaf75002d,42,48),(0x6836ba0d4feb1f93851e1ca,42,50),(0x17bfa3db403aded69da293fa,42,51),(0x2283ca04bfd438f86395728c,42,54),(0xfef8b31cca72b95267107b6,42,55),(0x740e906651b2ea3b31f194,43,43),(0x3fa7a7d9330fcd96a8f34145,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2942 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2942

namespace W113Vega13.C08.N2944
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2944
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2944.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4d648ffc14cbf2228ad8,0x21011000011,[.raw 2 0x3f75ff5 25 0x133022d342d2d022b0220141d021614110210140f640c6415]⟩,⟨2,0xadb472bec776ec177410,0x11021000001,[.raw 2 0x3d7dffd 12 0x13a0201350224020b020108]⟩,⟨2,0x3e9059c7a3c8574d248,0x111021000001,[.raw 2 0x357dffd 10 0x1300201350224020106]⟩,⟨2,0x1a9d2d0da109b3999c88,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x60472a78c03867def238,0x1100120111100,[.raw 2 0x17df55f 10 0x1350224020b06013302]⟩,⟨2,0xd6350956963aafd5dec8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012f02]⟩,⟨2,0x1b5c55ec8db1a05c83e78,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12e0219351e34012b0c200c1d021a0a10020f3c11]⟩,⟨2,0x16db435750e8f27d9138,0x1120100111100,[.raw 2 0x17df55f 25 0x2d342d2d022b0220141d021614110210140f640c6415013302]⟩,⟨2,0x127af49c2e46aa22749c8,0x110121000001,[.raw 2 0x35ddffd 10 0x1300224040135020104]⟩,⟨2,0x4c1d5ac91ccebcfdfae0,0x1100100111102,[.raw 2 0x17df55f 27 0xf340f32022b0a24041f04120a1108101e0c0a0b0a032817013302]⟩,⟨2,0x4721ceec1c381dd4b0a8,0x121101010001,[.raw 2 0x375ddfd 32 0x323a7d3701af347d300d2b0c280626322402841d3c184611460e06a019012d02]⟩,⟨2,0xf79ecfd10eabe1f79490,0x110012001111,[.raw 2 0x35f7f55 8 0x13b020204013802]⟩,⟨2,0x390ea79409b4f3cfa0f0,0x1101021010011,[.raw 2 0x177ddf5 32 0x13902018c3a0537018734412d032b4627782402201c1e381802170610029819]⟩,⟨2,0x15a5b69d2721877ea908,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x1f3ba55442c939630be8,0x110010201101,[.raw 2 0x35f7f5d 17 0x193b19351934012b012a190b0138020104]⟩,⟨2,0x5687e16437499ef0b9a8,0x110010201111,[.raw 2 0x35f7f55 36 0x5bc3b0af83405bc2f3b2b0e2a05bc2302b61e1e1c04ce1a02b61001aa0e10ff17013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2944.length) := [(0x2c342aa56ef0291fea10,1,14),(0x107ae4d82b4b70f8fe150,1,17),(0xa5f637d18d59fbd4a7370,1,30),(0x7f3f204b0e36587b0810,1,38),(0xb0e1c950b7928d4f2c0,1,42),(0x6022c60269eb7992d1270,3,14),(0x2d8cc03dab326f9d71a0,3,25),(0x1a1a7ca467055c070a940,3,30),(0x466f557d51c5f805f80,13,43),(0xb7f3f1d94b565501ccf0,13,50),(0x6d6f9aea04f15b034018,13,59),(0x185943e2a05d2199e8648,14,49),(0x63c92c366ec7f9184948,14,50),(0x823d9a52f3a956c95e28,14,59),(0x22a83c30d461bad7adac0,16,16),(0x207504a3076208508b660,16,24),(0xc75307a95599a2d4bd10,16,43),(0x4b22f87e91523c9d8fa0,17,29),(0x29f5b508a4569d946b990,17,52),(0x2061af6366d76c2b04280,18,35),(0x21f2ca185ca95e38e61c0,18,57),(0x49f40a34fb9b88e6db28,18,58),(0x132d54cef21330d06fe90,19,35),(0x119de8c82821e999d278,20,43),(0x1f7f7b1bee6ed3d39eea0,20,45),(0xd5e07510e5be28505b00,20,54),(0x219f9592416f3dfa328a8,22,59),(0x1c1ebfdaac0d00a90f040,24,24),(0x21aff88e83156fb07b5c8,24,51),(0x1dc59c9155507d5a9ebb8,25,46),(0xf33621830138340de378,25,49),(0x113856710a69a17b0f658,25,50),(0x4083723e78a4230507fa8,25,52),(0x1ced0e9a64378ed52d0c,26,43),(0x3a8d7e3f1308daf5f610,26,59),(0x11d9765619a7433f91028,27,59),(0x69ac30bc5f89c6a80a40,28,59),(0x8d35f56b8883932620500,29,36),(0x36da632d70f74285880,29,43),(0xf3af3d77dd1a63e05318,29,50),(0x3522dc0649294ce72c20,29,54),(0x188cc460041fbf7f9ccd0,29,57),(0x75177259a92cf2ff23e8,29,59),(0x5152bfdee7947ad6285e0,30,52),(0x459ef918a1d6cbdbd5320,31,52),(0x17ffb15468b025b86eb90,32,36),(0x3e6e341fed01a80674b6,32,43),(0x14182222a69dfa6f67cb8,32,55),(0xc33d639da03787f9df6,33,43),(0x77dfc0be055e5797748,36,38),(0x3b093ad51f3adbfe1a300,36,52),(0x9ae8c27ebf43cb656484,38,52),(0x35c239c73bbb19c7f5c,38,55),(0x9952a2618e163aba3334,38,59),(0x236efe2bac541330cbf,40,43),(0x18daf2970b078f111dd0,40,59),(0xd53f0d681780d26487,41,43),(0x12f8a420b8721ff3af24,41,55),(0x3877f003e0f721141980,42,52),(0x14c935411016ae286954,42,55),(0x1102c5c5e4bb55d96ff4,42,59),(0x65942661a4f5dbacc7e,43,43),(0x22eebf656a50b48ab94d,43,44),(0xb7b84a2178c7905456d,43,45),(0x7d02ae45de991cc55744,43,54),(0x39d17abaf3c156aa8ea34,45,45),(0xd43c60ca05e942158da4,45,46),(0xc2eaa6e78e768b07e690,45,49),(0x3ec973d69ff31577d9a7c,48,55),(0x4439e130ea4a6678f2b40,49,50),(0x4dd428a917504d6c46e78,49,57),(0x117e2b5156691d3f0db38,50,51),(0x1bad543ae99307683d588,51,54),(0x1114263a3a335fea5c840,52,56),(0x9c91e448119adead457d4,56,56),(0x6015fca69537ad4d5998,56,58)]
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
theorem conclusion : AffineWireTree.Solves t2944 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2944

namespace W113Vega13.C08.N2946
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2946
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2946.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x31131a01d6ed1fd1efdca,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13b020304012f02]⟩,⟨2,0x11e12b4fc3174e2746961a,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012f02]⟩,⟨2,0x23d8a451fc6ac7236eed0,0x1100120111100,[.raw 2 0x17df55f 10 0x1350224020b06013302]⟩,⟨2,0xfe96bb8c5fd01a2757a0e,0x1001010111002,[.raw 2 0x1f7757f 33 0x193c0f3a053605340f3214300f2d022b08180c120610140c1e033c1b0137020b04]⟩,⟨2,0x4cf8fb9bfd5f58517608c,0x1001010111200,[.raw 2 0x1f7757f 8 0x135020137020b04]⟩,⟨2,0x2a5bc045436396e936c4c,0x1001210111000,[.raw 2 0x1f7757f 25 0xf3c053a053405301424021d061802120a0c14130137020b04]⟩,⟨2,0xa1a8f0c6a87324f0b6638,0x12011000011,[.raw 2 0x3df5ff5 10 0x13302013b020b020306]⟩,⟨2,0xcf88ad18a5b60158a476c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x38921e7953e2621d75d60,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12e0219351e34012b0c200c1d021a0a10020f3c11]⟩,⟨2,0x10b984baa8edfa5241e9c4,0x120100111100,[.raw 2 0x37df55f 21 0x19351e34012b0c200c1d021a0a10020f3c11012e02]⟩,⟨2,0x53ed6031be23b451141e4,0x110211001011,[.raw 2 0x35f5f75 10 0x12f0224020306013b02]⟩,⟨2,0x8350f661a4ed519336382,0x1001101210000,[.raw 2 0x1f5ddff 27 0x138024634462f032b018c231c1f021e021c1e1a1e10020e019115]⟩,⟨2,0x1a5a78b1a55c41ac5702e,0x1101101210000,[.raw 2 0x175ddff 33 0x138020b04143c0a370a363234143314321e2d032b1423101f0a1e04190e165f1b]⟩,⟨2,0xb44e3890ab079b6bc9240,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x9ed9e071b6585822b7d0,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xa2af80d06421af58a7c2a,0x110101000211,[.raw 2 0x35ddff5 8 0x137020b04013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2946.length) := [(0xbf0a88833c60e230a488c,12,14),(0x24fb2a54e0e2414bae4810,12,31),(0x1cd425479800bb247b97f8,14,14),(0x104c679b301991516fd778,14,16),(0x1d96219d069082e7a8016a,14,46),(0x2a531b35e9c6386ce295aa,15,60),(0x53ac5d21cf5313752fec0,16,16),(0xb216cef8eb3ea75b184d0,16,18),(0x123e6eaa403c9abdb9fb84,16,31),(0x5acd52b974b2dcd888246,16,43),(0x2b0144ca3022d100fb232c,16,50),(0x2b8abfb57c35c7f1f03d7c,17,56),(0x9fa43f0dcec56d132141c,17,59),(0x3cc8ca01c2b1af01fd3540,18,35),(0x22ca12725131aec7f0b62,18,43),(0x40e0f45b32fb3edc25c78,18,45),(0x55274bcc0e18f7e63702a,18,48),(0x25219c1548a57679464ada,18,54),(0x33ed159656730be11b2424,18,57),(0x7a30b710752ed1c644f8,20,43),(0x9f99d6d44a250bdec60e6,21,58),(0x145b20ffb0f7add2b9ece6,21,60),(0xa19726ce9842aa61c6ce,22,43),(0x31562e78e7b204305bab60,22,45),(0x211cbc5726dd38fcbb8214,22,60),(0x338fbe0222a51d52d68d90,23,36),(0x12e22437a2c9b17214c0f4,23,52),(0x2f9c8a9e289f2fdc26322,23,58),(0x17e7032b60bb76fa1492da,24,50),(0x2857179a76d645f6274ec,24,59),(0x1e457fbfdebb7242c19f2a,25,49),(0xcebb4683e6f366fd013ea,25,55),(0x18ad242f30bbf4eed5a24e,25,60),(0x26c9adc6c1019f45a5a4f4,26,36),(0x1c3db566ace9d7f30d3464,26,52),(0xb55591a8fb75c836c7b18,27,36),(0x14a82a272a08df7667fcc8,27,52),(0x34554fbeca27de333b042,27,58),(0xc05559ed74f3f1571bb2,28,43),(0x3cc8ca01c2b1af01fd3540,29,35),(0x1a2dbbf44029408119df2,29,43),(0x12a8f8ba930ea760267ae2,29,54),(0x58b093c440dd794ede7c8,29,57),(0x3204dfc44fd9a501cb1d58,30,52),(0x3d84d22960a157b0371b54,30,60),(0x48070f82d60d4ae8113e4,31,36),(0x411e98c72eaf9441aeaf92,31,46),(0x2b7ea4248abe1a8a40fbea,31,52),(0x27228d20d80f4cc6f6760,31,56),(0x6a0d8cfcc07b434da885e,31,58),(0x2efe1a88d87b0d04738fcc,32,55),(0x6c02b2d7c6ed0e27d56064,33,36),(0x29a9917014d8d21aa420,33,43),(0xce2e912a8ea188c4b18ba,36,38),(0x6047c02be914459ee9488,36,42),(0xdcb45bbdcb14ac9ccd356,38,52),(0x8706ab8dce2e8fd3ac040,38,60),(0x365f0ae4708ea0ab81cf,40,43),(0x37779f721552a1b6f00ca,40,60),(0x4ffe8b4a774f07721493d,41,52),(0x4ec34de15965c67fdabfb,41,55),(0x3845fde416c0e7cdd3f1c,41,60),(0x23e1ead09981b78de4077,42,52),(0x176cf04715ee9b0dd3ca8,42,55),(0x4caf5c1f58e1f6d23fa77,42,58),(0x2a210d40c15784671a46,43,43),(0x561aea5dd34ce51477c86,43,45),(0x28ef7c1ac2f8d4ba39f9a,43,51),(0x1926c66351c4d209a75d4,43,52),(0x485a18dfbee340914809e,45,46),(0x4bef4f5f4dbaeb738a411,49,50),(0x8231e67e4125909340e40,54,56),(0x4c8f17710e5bc8dd86b22,55,55),(0x4384b4e8c50bd44e5499f4,58,58),(0x61d660d21c263ff168270,59,59)]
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
theorem conclusion : AffineWireTree.Solves t2946 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2946

namespace W113Vega13.C08.N2948
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2948
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2948.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 36 → CachedRows.Data := ![⟨2,0xa78da909dc97c6aecd2888,0x1000120111100,[.raw 2 0x1fdf55f 29 0x193d0f3905380f2d012b142402210620021e0e180210020d3719012f02]⟩,⟨2,0x622cc646284e407d0197ba,0x1120100111100,[.raw 2 0x17df55f 27 0x53b1e341e2d012b02210a1d02120a110c0f020d320c3c17013302]⟩,⟨2,0x20b71530c3a7afdb88055ae,0x11021000011,[.raw 2 0x3d7dff5 25 0x13302143d28391434012b0620021e081802110810020f2d15]⟩,⟨2,0x251fa754b617845216296b2,0x11011000002,[.raw 2 0x3d75fff 27 0x13a02193d1934032b0621061a06130a120a1110100a0e78014117]⟩,⟨2,0x39dd49f3be7f54863eb6732,0x112011000001,[.raw 2 0x35f5ffd 10 0x13002013b0203020106]⟩,⟨2,0xa277e18704f6d34b0a91972,0x1002100111110,[.raw 2 0x1fdf557 10 0x13b0203020106013002]⟩,⟨2,0x5e44158a3e513ae312abe76,0x111021000001,[.raw 2 0x357dffd 29 0x13002143d14390538142d012b1e2402210620021e101802106e013c19]⟩,⟨2,0x10b4e8a6dd7d3337c5bbb1ee,0x1000210101100,[.raw 2 0x1ff775f 23 0x13d0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x2de10908e0165b6c129400c,0x1000120101100,[.raw 2 0x1fdf75f 23 0x13d027d3501962f062b01263c1e3c1d0a1a3c0d02ac11]⟩,⟨2,0x3644bedd654e41a7d4a1be8,0x1000120101110,[.raw 2 0x1fdf757 13 0x13d020104192f012b01261907]⟩,⟨2,0xae9f771cf8b5e39396831d2,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x13d02012902b62314200a1e481d0a1c141a0a160a130a0e0a0d01cd17]⟩,⟨2,0x87d96b2059062688e499ee6,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12e0219351e34012b0c200c1d021a0a10020f3c11]⟩,⟨2,0x1277d2437b980edd7e60beea,0x120100111100,[.raw 2 0x37df55f 21 0x19351e34012b0c200c1d021a0a10020f3c11012e02]⟩,⟨2,0x537c07c9754fc0258a82e08,0x120100111110,[.raw 2 0x37df557 23 0x19351934012b0c200c1d021a0c1064013711013a020c04]⟩,⟨2,0x178b82d18af5e900151f4570,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x839b28aa173e13d1bfe9a2,0x1102100110100,[.raw 2 0x17df5df 12 0x13b01390134060133020304]⟩,⟨2,0x17624ec3acaa8d8de54b67a,0x1102100110110,[.raw 2 0x17df5d7 14 0x13b01390134020108013a020304]⟩,⟨2,0x64af4814bcdf9a387651008,0x1020010101110,[.raw 2 0x1ff7757 32 0x12d0201fa3c193a19347d317d300b2b0528102602c01d281c32183c12089a19]⟩,⟨2,0x6a016ecc9ef9728c3766d3a,0x1001200110110,[.raw 2 0x1f7f5d7 12 0x13b02010401300224020306]⟩,⟨2,0x428232273954c5e38d661a6,0x110211000011,[.raw 2 0x35f5ff5 10 0x12f022404013b020304]⟩,⟨2,0x66b71c10c86a02b0e69605c,0x110211001001,[.raw 2 0x35f5f7d 12 0x1300224020306013b020104]⟩,⟨2,0x274b991bf6965b52b6f98ee,0x110211001011,[.raw 2 0x35f5f75 10 0x12f0224020306013b02]⟩,⟨2,0x1dac0a67d0648bbc2cd2386,0x1101021010011,[.raw 2 0x177ddf5 17 0x13902193d193a1934012b322701264b0d]⟩,⟨2,0x2635c7de4f1007556391dc2,0x1001211010011,[.raw 2 0x1f75df5 19 0xa3d0539052e0221041d021902180a0f013402]⟩,⟨2,0x38cffaa2bef1069072fdcbe,0x101101211010,[.raw 2 0x375dd77 38 0x12c02010404f13d643a048d3804f13403a93009e22d4f2b1f2a042804266423028e0e0ac619]⟩,⟨2,0x6f3e9d9f0ab5c71df08888,0x1010210000111,[.raw 2 0x1df7fd5 27 0x1873d4b374631032b1c1d021802172010020e1c0d019115012c02]⟩,⟨2,0x34d1d3641b93de05d206c9a,0x1001101210010,[.raw 2 0x1f5ddf7 35 0x1380201041e3d0a35693469300f2d042b0196231e1f1a1a06121010080f060e01a51b]⟩,⟨2,0x1942365a9d2857e9b75d6c4,0x1001011010211,[.raw 2 0x1f75df5 10 0x1390137013506013402]⟩,⟨2,0xc818980d00aada13a3e408,0x110100201100,[.raw 2 0x35dff5f 23 0x1340201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x23d1f4b1e254f9e91bafe0c,0x110100201110,[.raw 2 0x35dff57 21 0x134020104193d1930022b02261e190a150a12640f]⟩,⟨2,0x1fcc665c377e41bdd0fcd08,0x10120101100,[.raw 2 0x3ddf75f 17 0x193d193a1934012b322701264b0d013902]⟩,⟨2,0x9cdbf6238311cad4590bf2,0x120100101110,[.raw 2 0x37df757 13 0x134020104192e012b01261907]⟩,⟨2,0x14c89b997dbb845751fb130,0x110200101110,[.raw 2 0x35ff757 35 0x13402010401873d0a3c2d3a37394138372e042b1a1f241d1e1804120e11160d01a51b]⟩,⟨2,0x2fb46c502be0c1b092021b4,0x11011001002,[.raw 2 0x3d75f7f 34 0x13a020304233d2d3c283b283923340532052b282310130a111c10060e01c801691b]⟩,⟨2,0x5a5d114359fa4e2b8d82106,0x1100100110102,[.raw 2 0x17df5df 39 0x1c83d01c83c01c83b01c83901c8341a2b012a01c82350133211018210280e048d190133020304]⟩,⟨2,0xc4f8e12594793b1cfd95d8,0x110010201101,[.raw 2 0x35f7f5d 35 0x1e3d0a35693469300f2d042b0196231e1f1a1a06121010080f060e01a51b0138020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2948.length) := [(0xac2f0eed9f31d04661d11d4,1,38),(0xdc7fcf2e66341fcd7b86f30,1,42),(0x64af4814bcdf9a387651008,3,40),(0x3390bf937f30f75d83092be0,13,14),(0x32f54f1591ad19af88442c4,14,14),(0x3f8c8442be29b4d398e0ce0,14,18),(0x9bc77be7aeea9e5c8b5017c,14,22),(0x20559eb0303e969350c1392,14,45),(0x292eef46a32f94213048a1ca,14,46),(0x22f57806cc8ccc598a64f00,15,43),(0xd776bb803fbc5468ef108a0,16,16),(0x66322051a16fecbe882a3d8,16,31),(0x483e3824b59f833f66f73d0,16,43),(0xbc963adf98fac4d2c23e764,17,17),(0x17f6a8a29bd30e5941ac1d88,17,19),(0xbd5d0b7019647b93ee98744,17,25),(0x1ce95db1e321f32cb583f6e,20,43),(0x158d992f586654a73f26d5a8,21,55),(0xa301bd17fc2dd46b622e72,22,43),(0x237850ad2d936af66d2090ee,22,45),(0x430e6dffc8e59f13dca3f62c,22,61),(0x2050bb3e0139314e5c9c7a7c,25,59),(0x17b4d6541d25ec961d8fadc0,26,45),(0x1cae1a5e7659696707e2da34,26,61),(0xd4a58daf2e2c27779f330e,28,43),(0x55fdb4f35da800386c02dcc,28,55),(0xda9673f4eac716a55e19900,29,29),(0x31b9dd1e299e5c8e2d7de472,29,54),(0x12e8c46ed10e336a314c2e8,29,55),(0x18a7e33d0340f261ed1f296,29,58),(0x2931e773e88821c68b5ce1e,30,43),(0x25695a0a93ab2327eca47752,31,52),(0x1aaf073f1f5e4ded45e9bca,32,43),(0xe10af325881750b56ee44d0,32,55),(0x449d9393167caafa87a144e2,33,52),(0x70f27b896e0aa49ce9de281,38,45),(0x11a94b0ec3625c39b6bee070,38,52),(0x71d25728be9353a3de48b7,38,54),(0xd89cf8136ce56be8610399c,38,61),(0xc51efc0d5a69c5d5946811,40,43),(0x560baab0aeae258d91ad0bc,40,47),(0x8024fa64f49a7c66de0abc2,40,54),(0x1c3976590e5ce14fa69fcd3,40,57),(0x43ac322644b15357d2c64d3,40,61),(0x7f9501f8e5f3687369924,41,43),(0x9282e3a28c48fad3764b937,41,52),(0x3acb094236a92d71f80ed0d,41,54),(0xeb272f053cd6a3594754b7,41,61),(0x4bdae5aeb743905655f4af,42,43),(0x37e3b4b908970cd59f03877,42,51),(0x96e8096af7e874b051cc2e6,42,52),(0x29799c5cda339260397abf9,42,55),(0x727c77e8ae8a4489cfd630f,42,61),(0x62d331ed693b7c2832c7eb,43,43),(0x14939291c16b13c120dc996e,55,55),(0x1b13d6003d84292011180fdf,59,59)]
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
theorem conclusion : AffineWireTree.Solves t2948 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2948

namespace W113Vega13.C08.N2949
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2949
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2949.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1aacd,0x12011000011,[.raw 2 0x3df5ff5 12 0x13302013b01390134020308]⟩,⟨2,5739,0x112011000011,[.raw 2 0x35f5ff5 8 0x12f02013b020304]⟩,⟨2,32354,0x1100120111100,[.raw 2 0x17df55f 12 0x13901350134022408013302]⟩,⟨2,17996,0x1102100111100,[.raw 2 0x17df55f 12 0x13b01390134020308013302]⟩,⟨2,49990,0x1120100111100,[.raw 2 0x17df55f 27 0x53b1e341e2d012b02210a1d02120a110c0f020d320c3c17013302]⟩,⟨2,49255,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13b020304012f02]⟩,⟨2,0x283e9,0x20110101100,[.raw 2 0x3fd775f 34 0x18c3a0537018734412d032b4627782402201c1e381802170610029819013d020c04]⟩,⟨2,8728,0x1020110101100,[.raw 2 0x1fd775f 26 0x193c233a19372334552d0228462422180a10460c019115013d02]⟩,⟨2,0x1b8f9,0x110101020011,[.raw 2 0x35ddff5 8 0x13d022404013502]⟩,⟨2,44901,0x1001010111200,[.raw 2 0x1f7757f 8 0x13502013c020104]⟩,⟨2,3493,0x1001010111210,[.raw 2 0x1f77577 8 0x135020104013c02]⟩,⟨2,85882,0x1101021010011,[.raw 2 0x177ddf5 32 0x13902018c3a0537018734412d032b4627782402201c1e381802170610029819]⟩,⟨2,35144,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,17322,0x1001101210000,[.raw 2 0x1f5ddff 31 0x138025f345a2f042b01aa23221f061e261a021602122410020e020d01b919]⟩,⟨2,4989,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x29985,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,5297,0x110101000201,[.raw 2 0x35ddffd 8 0x13c020135020104]⟩,⟨2,81546,0x110101000211,[.raw 2 0x35ddff5 8 0x13c020104013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2949.length) := [(1368,0,0),(2622,0,1),(2666,0,2),(3412,0,3),(2751,0,4),(3434,0,5),(3448,0,6),(3349,0,7),(3432,0,8),(3441,0,9),(3353,0,10),(3418,0,11),(3397,0,12),(1702,1,1),(3398,1,2),(3166,1,3),(2612,1,4),(3145,1,5),(3170,1,6),(3201,1,7),(3188,1,8),(3182,1,9),(3181,1,10),(3180,1,11),(0x570a8,1,12),(0x312c08,1,35),(0xf98c1,1,58),(0x224223,1,60),(0x1570eb,1,61),(1696,2,2),(3176,2,3),(2649,2,4),(3162,2,5),(3154,2,6),(3181,2,7),(3150,2,8),(3153,2,9),(3191,2,10),(3208,2,11),(3185,2,12),(1482,3,3),(3400,3,4),(2957,3,5),(2930,3,6),(2961,3,7),(2952,3,8),(2950,3,9),(2979,3,10),(2992,3,11),(2974,3,12),(0x3653e,3,16),(0x1039d6,3,35),(0x1d8068,3,36),(17075,3,43),(0x441df4,3,45),(0x4d732,3,48),(85978,3,52),(0xe8d9f,3,54),(0xfeab6,3,57),(0x16fead,3,59),(1405,4,4),(3457,4,5),(3413,4,6),(3338,4,7),(3409,4,8),(3438,4,9),(3360,4,10),(3397,4,11),(3404,4,12),(1480,5,5),(2898,5,6),(2949,5,7),(2948,5,8),(2925,5,9),(2967,5,10),(2946,5,11),(2979,5,12),(1500,6,6),(2969,6,7),(2970,6,8),(2951,6,9),(2957,6,10),(2942,6,11),(2923,6,12),(1497,7,7),(2981,7,8),(2966,7,9),(2992,7,10),(2995,7,11),(2968,7,12),(1469,8,8),(2941,8,9),(2975,8,10),(2966,8,11),(2924,8,12),(1470,9,9),(2982,9,10),(2961,9,11),(2925,9,12),(1480,10,10),(2945,10,11),(2980,10,12),(1475,11,11),(2965,11,12),(0x16497b,11,55),(1485,12,12),(0x20d1c,12,31),(0xad155,12,36),(0x1282f2,12,55),(8260,13,43),(24531,16,43),(0x3715f,16,45),(0x25010,16,55),(64807,18,31),(24947,18,43),(36513,18,45),(93437,19,31),(0x2498d,19,55),(99335,23,52),(0x2c130,24,52),(6105,29,52),(6054,31,43),(31699,31,52),(0x1e386,35,36),(0x5bae1,35,49),(31747,36,43),(0x5648f8,36,45),(0x8f501,36,46),(0x75027,36,50),(0x2e663b,36,52),(0x1a02c9,36,55),(0x26e43,36,56),(0x1c5642,36,61),(376,40,43),(1523,43,43),(44365,43,45),(8995,43,46),(43097,43,51),(41308,43,58),(0xab571,44,52),(24045,45,46),(0x157cc3,45,47),(0x12fbee,45,49),(0x1c7f24,45,50),(0x284d8,45,51),(0x20636,45,57),(0x69018,45,58),(0x5ae9d,46,58),(0x38dc8,47,55),(0x105f20,47,58),(0xe1a4c,51,51),(0x14dba2,51,52),(34250,51,58),(0x15c090,52,52),(0x1acea6,52,54),(0xbb4e4,52,55),(0x2da64,52,58),(0xb8cbd,54,56),(0xddc32,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2798,![10,4,-5,0,-2,-11,-11,24,-14,-9,8,40,2]),(15097,![4,1,4,1,-3,-3,3,-1,-1,-1,0,3,1]),(0x27645,![1,4,-1,2,0,-4,4,-2,-1,-1,4,3,-2]),(24606,![3,-1,4,-3,-3,-2,1,-2,0,0,0,1,3])]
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
theorem conclusion : AffineWireTree.Solves t2949 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2949

namespace W113Vega13.C08.N2952
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2952
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2952.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x3d10556e981056ddaa2941c,0x1002100111100,[.raw 2 0x1fdf55f 19 0x143b14391431012b081802141211410f012f02]⟩,⟨2,0x954306f7ea76df8795fcbe,0x1001210111000,[.raw 2 0x1f7757f 36 0x4bf3b02933604a6300b2b012804a62401f0180a1778100a0d03f40c0784170137020b04]⟩,⟨2,0x47805dd3f9667e812d19aec,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012f02]⟩,⟨2,0x1953ebdbfafc04a60ce16bc,0x1120100111100,[.raw 2 0x17df55f 23 0x5039032b02210216021320111e10040f200d5513013302]⟩,⟨2,0x1b86952053aa068c70f14fc,0x1001200111010,[.raw 2 0x1f7f577 27 0x13b020f370a360f341930012b4624041e081802110e0e140b2817]⟩,⟨2,0x2ad4b4702a5bdc429cc44fe,0x12011000011,[.raw 2 0x3df5ff5 29 0x13302323b053a3c34022b021d021a181802121611160e020d640b7319]⟩,⟨2,0xf64b5cac6e635cdf70810,0x21011000011,[.raw 2 0x3f75ff5 23 0x133025039032b02210216021320111e10040f200d5513]⟩,⟨2,0x39116c4205d6b170e8be53e,0x121011000011,[.raw 2 0x3775ff5 34 0x12f02323b01c83964383231192e642d062b012628211e11320f140d01960c02ac1b]⟩,⟨2,0x3689a2396cea8a6854fc14,0x11021000011,[.raw 2 0x3d7dff5 10 0x1330201350224020b06]⟩,⟨2,0x13ab62820c8f7a9e9d9d5d0,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013402]⟩,⟨2,0xc0d5f19f585d8cfa6871de,0x1101011210001,[.raw 2 0x1775dfd 29 0x5030032b021e021a2019021302121e111c10040f020e55170139020104]⟩,⟨2,0x609b9abea12895d8e1216d2,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x2c4f2fb6c8b5199424a9734,0x120100111100,[.raw 2 0x37df55f 21 0x19351e34012b0c200c1d021a0a10020f3c11012e02]⟩,⟨2,0x10b08eae8b16e847caf815c,0x1121011010011,[.raw 2 0x1775df5 27 0x22a0129022801261e210a1e1e1a0a140a11018e0d02ca15013902]⟩,⟨2,0x1bb9bd5779fa243ce33b1a8,0x110101000211,[.raw 2 0x35ddff5 8 0x137020b04013502]⟩,⟨2,0x2483e97bc27415d05c82bbe,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x1f186cdddbde152beafd0b8,0x1001101210000,[.raw 2 0x1f5ddff 33 0x138025a3405305a2f042b01aa230221201f061e261a021602122610020e01b91b]⟩,⟨2,0x3f78a3731f60982dc6778b4,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0xd3fed81e0ee6dc69080f98,0x10100201100,[.raw 2 0x3ddff5f 25 0x139021930012b0a1e0a1a12190a130a110a100a0d280b4615]⟩,⟨2,0x8be92d67c0752510e76aec,0x101201111000,[.raw 2 0x377d57f 8 0x12c020131022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2952.length) := [(0x1142856b2a2b7f080639edc,3,40),(0x34ffb60783b9b71a4203e6,3,41),(0x12ab20c4547100521781976,13,45),(0xfab52372b1c774d804729a,13,58),(0x587d1fe39639dd042d450a8,14,14),(0x7468976c3e2a629829308,14,25),(0x8954f2617c4131e63cf2e60,14,45),(0xca90778f4bf81ec1d985920,16,16),(0x363f8b8d6d68c4946b8df58,16,31),(0x2efb47643da8c4e9754d8de,16,43),(0x3c668d9c3507653530e3624,16,54),(0x4c12d4e47a17c5d02b3b4a0,17,36),(0xb7ff85235b548a4e0ac9e8,17,56),(0x15aacd69349852696c6b1a70,17,58),(0x1f93691bafcdb9705222a2,18,43),(0x4182a1449f0092ccadad2ea,19,55),(0x203ce486a69f3d933c8460,20,43),(0xabf6c1da9f1352dc5f6ab82,20,57),(0x4382f9f19aff6744604f08,22,43),(0x7a2d996af68caa977545196,22,45),(0xf0f63f081e62654cfa3e56,22,48),(0x44fc352b3203472adb6489c,23,36),(0x63538c3bb085d12bb087de,23,43),(0xa6ec33715f8c4d7c62159a0,23,58),(0x20775bc50e2f3e8a0611318,24,24),(0xc84c51a845ae3bae76bb842,24,50),(0x70238cff675456362897668,24,54),(0x76f7d3bc487a3424dff7e78,24,57),(0x1ce3f58c49404660220e5e0a,25,49),(0x178167f6f44f73acca17d4c0,26,36),(0xb381d2e369ace7699b669b0,26,59),(0x122ce0b35a0429ef3e127b8,27,36),(0xb3c32322c2af66daa2cd4fc,27,48),(0x5b1ba1fecb14b85322603fe,27,57),(0xc328fd275ccf893bf2c32cc,29,54),(0x2363d62aa012e99e398d12a,29,58),(0x1433a4ca5ec76e2c31875bb0,30,36),(0x3518c08ca538196ab7b5f0,30,48),(0x1515e236a9adcd2318ee2200,30,57),(0x123a53fe58352bf0418a09c4,30,59),(0x24d9140bcc7793058ed3706,31,52),(0x3c6d4ec6fef3055d9e595d0,32,59),(0x1358434faf7190b8096478fc,33,36),(0x6a96d0049d9df192ce6f04,33,43),(0x18c0037972e31f1b4349696,33,59),(0x45765683bb4dd6e08c23cde,36,38),(0x227f4ca534fa157f2942b6e,36,42),(0x1d01bce32d03aa32ce06947,38,57),(0x35cfd4fab22c4da4afa127,38,58),(0x1cd080cab92e049c1a20d8,40,43),(0x1b06e059c8714fc418ef945,40,54),(0x78ee3dba6da236241154c1,40,58),(0x2c066f20c7885b1b601322,40,59),(0xdd01b7102656f6c481557,41,43),(0xc55d4802cdf5eb1454776c,41,59),(0x17dde9591c4b1b587619a62,42,51),(0x502eb9fa5cd0a3593f540f,42,54),(0x12dcd0b0b91527f4abd1fcc,42,57),(0x15b6d59f28650e4e5ef183,43,43),(0x78601887251d79c774bff7,43,45),(0x15eaa80536e89b4f35cb7a9,43,55),(0x221e7108a9acbe02c788165,43,57),(0x365ae59904346b46c722ad,43,59),(0x20b7f1e5939ea66215b4c7b,45,46),(0x34b2b2f4561c7679a3b73551,45,49),(0x388786de7fb9260df3133a,47,48),(0x2967c635dee9170c83930bb,50,50),(0x3eb0f1cb90df8999c4a4da3,51,52),(0x9f676738b19bd2a36414ab8,52,54),(0xc98b7752518e9c42b69435b,55,55),(0x211c387718d57bf01d09182,59,59)]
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
theorem conclusion : AffineWireTree.Solves t2952 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2952

namespace W113Vega13.C08.N2953
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2953
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2953.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xee98aabc0650a3eb800,0x1001102111000,[.raw 2 0x1f5f57f 10 0x138020304013b020104]⟩,⟨2,0x10751bb77486b4d64338,0x1100120111100,[.raw 2 0x17df55f 27 0x1e3b1e3a1936012b3224161802120c10020d280c5a0b5017013302]⟩,⟨2,0x34550fe0f0d519f76328,0x1000120111100,[.raw 2 0x1fdf55f 31 0x2d3b2d3a2d36322d022b01be24021f02193a180211020f5a0c01c319012f02]⟩,⟨2,0x66e9521ddf7d4895e38,0x21011000011,[.raw 2 0x3f75ff5 23 0x133025039032b02210216021320111e10040f200d5513]⟩,⟨2,0x1962e66f76524fce4980,0x11021000011,[.raw 2 0x3d7dff5 27 0x133021e3b1e3a1936012b3224161802120c10020d280c5a0b5017]⟩,⟨2,0x2c65965b377fe9c2cd0,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x55212c430068420bf00,0x110012001111,[.raw 2 0x35f7f55 10 0x13b0203020106013802]⟩,⟨2,0xdfcb147dde77dcd50f0,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13802013b0203020106]⟩,⟨2,0x1a849866d5eea5030d60,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x6d9a1b1d76a5bc739d8,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x1a37214bd59f2a05ca78,0x121101010001,[.raw 2 0x375ddfd 32 0x32397d377d3401af300d2b0c280626322402841d3c184611460e06a019012d02]⟩,⟨2,0x68188ee7ad591323ee0,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x582d55d6ec45a778a88,0x110010201111,[.raw 2 0x35f7f55 31 0x53b46344b2f032b0182230221181f041e1e1a021602121e10019119013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2953.length) := [(0x81ad89a0cc3342055e38,3,13),(0x500bc9f2f72b25b6be48,3,33),(0x135d7c9cf26d46721efd0,3,35),(0x19866cc66f55155e53c22,3,45),(0x8d78caaa945243661f98,3,59),(0xcf7b67bbc73e6f4388,13,43),(0xc616878e5af9701088,13,58),(0x33ed79f1ab4164002598,15,58),(0xc73575ba0dcc2c2ec60,16,16),(0x117ea0bdc2cee6027b30,16,24),(0xbf142aba51983b53f380,16,36),(0xbbfbec2f4a62d9d7cda,16,43),(0xafdd4826b2821d4a387a,16,45),(0x22012d93b835212ff790,16,50),(0x27649f854268da4e2a24,16,51),(0x46ee17b0a67f1e16f620,16,54),(0x52431d2743ebccab9700,16,59),(0x498a193591a250e73e4c,18,45),(0x4f2200655d24b0777dc0,18,54),(0x192cefa339f0bb3c71c,20,43),(0x38bfd71ae521893b216,23,43),(0x27a7e1bdcf6371460600,23,57),(0x11d9f178265567efdc050,24,36),(0x93bee190be944ed6d60,24,45),(0xf95a64ad3a3017be950,24,50),(0x978bfcf1a99ca1bd70f0,24,54),(0x2a737f6dee9b6c420cd0,24,57),(0xd490e51fd6a7e1da334,24,58),(0x70712cbb3d4c6a84b80,24,59),(0x8411f18959861ba264d8,25,46),(0x6040430d5402ff0177a4,27,58),(0x11b139a6553fd393f4878,29,36),(0x8c492811bff57e27fe,29,43),(0x94eed7a6c852953eefb0,29,54),(0x4e496c69934b5315a550,29,57),(0x1275a6daf0775a5aa390,29,58),(0x708cd616e3d19a812d8,30,51),(0x675b31c5b5095a4a72fc,30,57),(0x369b77a1ae75ebe240,31,51),(0x311cf86d475e72509e90,32,36),(0x397a91cdb6be9af643e8,33,36),(0xc583493be1f99a0cf0,33,43),(0xfb148f4358693626c660,35,56),(0x7e356490f05f722e22f8,36,36),(0x20eaa470458ad47c2300,36,39),(0xcf4c4e70e1b7f9f59e3e,36,45),(0x50d131ffddc0d00c2bec,36,54),(0x8321c19f66f516869d68,36,58),(0x99b33f0a57a80e9f00e8,36,59),(0x50223777a2b0806d5b,40,43),(0x79cae3d4fadb47acc9,40,57),(0x26d1d9384af0a41fe84,40,58),(0x33a18704b714596409,41,43),(0x2b22663aa8bf7fc9c95,41,57),(0x94fd89245e896d05218,41,58),(0xb1559644fd51afbde9,43,43),(0x564cc38af01058a7cfc,43,45),(0x1d4f625b66d91b662e4,43,46),(0x5d021a5622f2ee67b7d,43,56),(0xe33bd15026596fcb31,43,58),(0x72db4d183ffb0e1d144,44,57),(0xe2bedb23991ee500fdff,45,46),(0x26cfff0c0b2cce92bf9b,45,50),(0x912093f5214f140a9208,45,51),(0x48160ae7cac9ccfd5cda,46,58),(0x297dc06c6acf4bf855ee,47,47),(0x996f8ab54cce43f8b81a,48,48),(0x49a93b48c9bcf17b7d18,49,50),(0x3dc6dd9097adcf11080,49,58),(0x1454cbe93fdb65bd047c,50,50),(0x3d2bc29288776f9541ce,50,51),(0xbb5c560e570314294e52,51,51),(0x6e4806cbe2e58665bcba,51,55),(0x1a86c7e8467e503dcb1f8,51,59),(0x1f7fda4aa72f81fe3802,54,56),(0x3d17525fe17d954d99cd,54,57),(0x48e0b50fd6ce41f36da6,56,56),(0x3c13de6bb595fa76297b,56,57),(0x4d06d65c81266bc9ca9,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2953 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2953

namespace W113Vega13.C08.N2956
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2956
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2956.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x33abafa7124e1ca8ceacb0a,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13c0137013506012f02]⟩,⟨2,0x6e51599e7bb24bed8463e22,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012f02]⟩,⟨2,0x65cde3dea056680c6d2f52a,0x1100120111100,[.raw 2 0x17df55f 10 0x1350224020b06013302]⟩,⟨2,0x5c9a6f1342f576550049480,0x1120100111100,[.raw 2 0x17df55f 23 0x5039032b02210216021320111e10040f200d5513013302]⟩,⟨2,0x1f1a6ab38d5558caf73fba6,0x1002100111110,[.raw 2 0x1fdf557 12 0x13c01370135020108013002]⟩,⟨2,0x52c7a0859315a00f5657b36,0x2100111100,[.raw 2 0x3fdf55f 12 0x13c013b013706012f020c04]⟩,⟨2,0x6d42fcbd2c4a18fe4138570,0x1001010111002,[.raw 2 0x1f7757f 29 0x193c0a3a0a360a3205300f2d012b041f021a0217140c1e170137020b04]⟩,⟨2,0x25c2417f566a049d9013cfe,0x1101200111000,[.raw 2 0x177f57f 31 0x13c020a3a41372333022b5024041f141e021b041916180410100e040d6e1b]⟩,⟨2,0x686c68d0b497ab1bd52b056,0x1012011000011,[.raw 2 0x1df5ff5 12 0x12e02013c013b0137020b08]⟩,⟨2,0x72171a6239571ebc50bc860,0x120100111100,[.raw 2 0x37df55f 25 0x193c193b23341931022b22200e1d041a1410040f7815012e02]⟩,⟨2,0x10d9079afc6e5228b6628cc,0x1001011210001,[.raw 2 0x1f75dfd 28 0x7d3a1930192d062b012a46190a173c1128100a0f01c8150134020104]⟩,⟨2,0x46b9dfa4b3ce8c6aa653e2c,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013402]⟩,⟨2,0x3a5b80ef93f030203f9b1a8,0x2101111000,[.raw 2 0x3fdd57f 12 0x13c01370136060131020b04]⟩,⟨2,0x330f8a5df404e670287cf18,0x1101011210001,[.raw 2 0x1775dfd 29 0x53b4b30032b021e2019021304121c111c10040f040e55170139020104]⟩,⟨2,0x67b6250dba3e78f32086fb2,0x10211000111,[.raw 2 0x3df5fd5 31 0xa3a41372333022b5024041f141e021b041916180410100e040d6e1b013c02]⟩,⟨2,0x3a0f977a5c7d4b9d06ae0dc,0x1121011010001,[.raw 2 0x1775dfd 22 0x1930062b05280626320e3c0d320c02ac0f0139020104]⟩,⟨2,0x29b0473a953cbaf6a6ac8a2,0x1121011010011,[.raw 2 0x1775df5 22 0x12902260a210a1f0a1a0a160a13420d01a511013902]⟩,⟨2,0x466ab7e038912af9d93936c,0x110101000211,[.raw 2 0x35ddff5 8 0x137020b04013502]⟩,⟨2,0x52df6a28ca054ef7618a48,0x110100201100,[.raw 2 0x35dff5f 26 0x13402012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x56444db54919b3323e7b6fa,0x110121000001,[.raw 2 0x35ddffd 10 0x1300224040135020104]⟩,⟨2,0x1347d428f0dcfd3678e4869,0x10100201110,[.raw 2 0x3ddff57 29 0x139020104053b4b30032b021e2019021304121c111c10040f040e5517]⟩,⟨2,0x9a87d1784acfae485547e5,0x10100201100,[.raw 2 0x3ddff5f 25 0x13902193b012b0a1e12190a130a120a100a0e0a0d280b4615]⟩,⟨2,0x6a381c45219ffcb295429a0,0x1110210000111,[.raw 2 0x15f7fd5 14 0x1310224020b06013c0137013606]⟩,⟨2,0x50beb02a99076bfdcbe8264,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x7e7e3e04736726d75c9401a,0x1201111000,[.raw 2 0x3f7d57f 14 0x13c013701360601310224020b06]⟩,⟨2,0x46f38a49a07cb2500e113a,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2956.length) := [(0x140b582348b7e7b5c2cb462,1,38),(0x908dabd8639f95c78c62225,1,40),(0x12aa9c31f15acc9fdb525a2,1,42),(0x15be6c5af3edcb7b2bb3df0,3,40),(0xb93dffc4ae100cb110d0dc,13,43),(0x71354dae3c6c2eeadf0f4bc,13,45),(0x11751445ac36358fc7d674b0,14,14),(0x389e3c153b691e292724eec,14,16),(0x8bea3ba1d535b0c5d634412,14,45),(0xe372470d188dc504c58da6,15,43),(0xbdbb2f9ada04e496deee53a,15,60),(0xe45ccb8667b52beab7f00cc,16,16),(0x33b411daabbaed1837ef250,16,24),(0x35d0144f9980df9fea126e0,16,26),(0x793334f3518a794d9bab6a4,16,31),(0x3dc7bab546cc27a3bba9678,16,43),(0x9c92229509de7780a3eff82,17,56),(0x113d9d8676b00119ed00aeb4,17,60),(0x4afa8e1c2dbd863516a9db0,18,25),(0x2e1c4da942f8d64573481c8,18,43),(0x1591255d458c003b3b550c,19,19),(0xa1b45cd257467605371c86,19,43),(0xd917146ac31f4fca749ed28,19,44),(0xe7c50b8113396d6ba4ef98,20,43),(0xce5ee3c5f9924c247c7e68a,20,54),(0x16044e88227ed31121b1956c,22,36),(0x36419bda9c776417b3fa3d64,22,45),(0x1838ae366fc64ab73b92cf4,23,54),(0x89a9ee65bb3cd93b9bbf88,24,25),(0x2674f2f25ea3a68c6f7f7810,24,50),(0x343906885ee6791b9a990438,24,57),(0x2750359efb4a987a8a096fb2,25,49),(0xcf5a56a3496a0ba34afcd16,25,60),(0x11081ed95f02fcc79090c3c0,26,36),(0x833eb9f78e0b5e24762a660,26,60),(0xc6d6c5a754bde2c9fc1e570,27,36),(0x18856c09c8b01ebcef3c682c,27,52),(0xcba061b0d5d245df585d0bc,28,54),(0x1745709f3c95391b9df0e288,29,35),(0x778cb75c8df013d7323404a,29,54),(0x142a1e763dd1cb01291630d2,29,55),(0x13a32ec2380041f69ada694,30,55),(0x2590925c1e03db4cbabd0148,30,57),(0x36908f9cc3715c662da60dfc,31,36),(0x13f02b07c4a1c0436cd6bc96,32,55),(0x1245e929f153e5eb9502cc9c,32,60),(0x39346a969a8bb0729d0d944,33,36),(0xf6bf57501a8d0bf659f850,33,43),(0x56579b7c8800ad4adede04c,33,56),(0x8ae59004f1a664a9406d8c6,36,38),(0x371db313637503b41bc8926,36,42),(0x3a896ce1af77fa1a4c9c49c,38,57),(0x938894a55e67a491a0b01bf,38,60),(0x42945979ad11e688402993,40,43),(0x1abef2afb17edcb63974fef,40,45),(0x1bab369d6e1ce00fc830e02,41,57),(0x84c17c3cbb6ae20295c12b,42,50),(0x2a431882051389b43724f78,42,51),(0x1328b0fe311e685ee3d1ff,43,43),(0x2742375bf0bc420062e1f2a,43,45),(0xf358cd2bb2514a4a97ab151,44,44),(0xb54458fc899f9cccb8ce89d,47,48),(0x2dd9683a71ca01f790349701,48,48),(0x429ec04ee846474cf99a64e,55,55),(0x39995eba0db9fa58ba1ea828,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t2956 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2956

namespace W113Vega13.C08.N2957
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2957
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2957.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2e350,0x21011000011,[.raw 2 0x3f75ff5 23 0x133025039032b02210216021320111e10040f200d5513]⟩,⟨2,58819,0x110012000111,[.raw 2 0x35f7fd5 10 0x13c020b040138020304]⟩,⟨2,47240,0x1001102111000,[.raw 2 0x1f5f57f 10 0x138020304013c020b04]⟩,⟨2,61607,0x101102111000,[.raw 2 0x375f57f 8 0x12c02013c020c04]⟩,⟨2,73961,0x110012001111,[.raw 2 0x35f7f55 10 0x13c020b020306013802]⟩,⟨2,0x3b7ad,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012f02]⟩,⟨2,10059,0x1100120111100,[.raw 2 0x17df55f 10 0x1350224020b06013302]⟩,⟨2,0x1fd4d,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,1110,0x110101000211,[.raw 2 0x35ddff5 8 0x137020b04013502]⟩,⟨2,23011,0x110121000011,[.raw 2 0x35ddff5 8 0x12f022404013502]⟩,⟨2,90308,0x121101010001,[.raw 2 0x375ddfd 32 0x32397d377d3401af300d2b0c280626322402841d3c184611460e06a019012d02]⟩,⟨2,27263,0x1021011010011,[.raw 2 0x1f75df5 35 0x7d3c01fa387d3604bf2e7d2d172b082601b4215019321801b41402ca0d09fb19013402]⟩,⟨2,807,0x1001011210001,[.raw 2 0x1f75dfd 28 0x7d3a1930192d062b012a46190a173c1128100a0f01c8150134020104]⟩,⟨2,19736,0x20100101100,[.raw 2 0x3fdf75f 22 0x13902012902260a210a1f0a1a0a160a13420d01a511]⟩,⟨2,4563,0x10100201110,[.raw 2 0x3ddff57 29 0x139020104053b4b30032b021e2019021304121c111c10040f040e5517]⟩,⟨2,18240,0x20100101110,[.raw 2 0x3fdf757 22 0x1390201041930062b05280626320e3c0d320c02ac0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2957.length) := [(1518,0,0),(2280,0,1),(1987,0,2),(2121,0,3),(4420,0,4),(2876,0,5),(2567,0,6),(1650,0,7),(2721,0,8),(2105,0,9),(1940,0,10),(2854,0,11),(2866,0,12),(1357,1,1),(2758,1,2),(2787,1,3),(2285,1,4),(2741,1,5),(2686,1,6),(2760,1,7),(2742,1,8),(2701,1,9),(2718,1,10),(2709,1,11),(2747,1,12),(0x173553,1,17),(0x86ad2,1,19),(0x41846,1,24),(0xf089b,1,27),(40692,1,29),(0x868b1,1,31),(0x779eb,1,46),(0x1242e5,1,51),(0xffeb2,1,56),(0x13bd10,1,58),(966,2,2),(3010,2,3),(2514,2,4),(3423,2,5),(3344,2,6),(1182,2,7),(2384,2,8),(2368,2,9),(3474,2,10),(3474,2,11),(3552,2,12),(1677,3,3),(2532,3,4),(2191,3,5),(2796,3,6),(3194,3,7),(3268,3,8),(2096,3,9),(2516,3,10),(0x574566,3,11),(3104,3,12),(0x8fec2,3,13),(0x1d3cec,3,16),(0x2bc96,3,36),(0x2e40a,3,43),(0x2a2a6c,3,45),(0x25f08e,3,54),(0x1171a2,3,56),(1388,4,4),(1350,4,5),(2561,4,6),(3182,4,7),(2014,4,8),(2491,4,9),(2699,4,10),(1931,4,11),(1808,4,12),(997,5,5),(1769,5,6),(4877,5,7),(2571,5,8),(3569,5,9),(2315,5,10),(1593,5,11),(1067,5,12),(1408,6,6),(2897,6,7),(2947,6,8),(2095,6,9),(2779,6,10),(3011,6,11),(2431,6,12),(368,7,7),(2562,7,8),(2828,7,9),(2619,7,10),(2715,7,11),(4778,7,12),(1213,8,8),(2558,8,9),(3182,8,10),(2569,8,11),(3063,8,12),(1629,9,9),(2370,9,10),(2387,9,11),(2289,9,12),(1193,10,10),(3188,10,11),(2693,10,12),(0xd6c7f,11,11),(2227,11,12),(0x1a2e3f,11,52),(862,12,12),(0x7c8398,12,36),(0x1d873a,12,54),(21855,13,43),(0xa7ba0,16,36),(32423,16,43),(0xd1784,16,45),(0x6c744,16,50),(0x9e5a1,16,60),(0x49bcd,17,36),(0x5a93f,17,57),(0x39853,18,54),(7926,19,43),(34635,19,56),(21509,20,43),(7067,23,43),(16507,24,25),(0x7e227,24,36),(7623,24,43),(76072,24,45),(46911,24,54),(21562,24,57),(23775,25,43),(71003,25,56),(1074,26,43),(0x642b9,29,35),(0x16f203,29,36),(0x494b5,29,45),(0x5c4ad,29,54),(0x7a21e,29,57),(33050,31,57),(0x27157,33,36),(10106,33,43),(0x27655,36,43),(0x245021,36,45),(0x466308,36,52),(0x2f10ac,36,57),(7906,39,43),(1562,43,43),(0xe2df3,44,57),(0x72576,45,49),(0xfb363,45,50),(17087,50,50),(40474,50,51),(0xca14d,50,58),(34974,52,54),(0x1d1a1b,54,57),(0xb2958,57,59),(0x519da,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2489,![2,0,-1,0,-2,4,-4,1,0,4,-3,-2,1]),(609,![4,0,34,0,-4,-32,-11,40,17,-2,-20,-13,-15]),(21879,![3,0,1,0,-4,-2,1,-1,-3,2,3,-1,-2]),(2133,![34,0,5,0,-40,-20,9,-5,-31,16,31,-9,-18]),(783,![9,0,21,15,0,-40,27,-20,3,-30,22,28,7]),(1911,![8,0,5,-3,-14,-23,-6,40,-1,-3,8,-3,-35]),(53,![13,0,-4,-36,-29,12,8,-40,-39,29,33,16,-33])]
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
theorem conclusion : AffineWireTree.Solves t2957 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2957

namespace W113Vega13.C08.N2958
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2958
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2958.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x3c86af61916d36ac693ec,0x21011000011,[.raw 2 0x3f75ff5 27 0x13302053b0a390a340a2d012b021d02140a110410040f060d1e17]⟩,⟨2,0x733a2a8ac9451b677017c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012f02]⟩,⟨2,0xd06c7f21080c0eee7fdc,0x1120100111100,[.raw 2 0x17df55f 27 0x53b0a390a340a2d012b021d02140a110410040f060d1e17013302]⟩,⟨2,0x20bdc5a2f5a8399a9efa8,0x11021000011,[.raw 2 0x3d7dff5 10 0x1330201350224020b06]⟩,⟨2,0x2b29cb5911ab821ce99b0,0x1000120111110,[.raw 2 0x1fdf557 10 0x1350224020106013002]⟩,⟨2,0x1a1f3128af0709ac245c8,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x11f66ead4d698d4341838,0x1101010111200,[.raw 2 0x177757f 8 0x135020b04013702]⟩,⟨2,0x6f7a29cae9ba723eb7ba0,0x110121000001,[.raw 2 0x35ddffd 10 0x1300224040135020104]⟩,⟨2,0x27b945c40717597bb18a4,0x110121000011,[.raw 2 0x35ddff5 8 0x12f022404013502]⟩,⟨2,0x52432aa10285586f8dd0,0x120100111100,[.raw 2 0x37df55f 21 0x19351e34012b0c200c1d021a0a10020f3c11012e02]⟩,⟨2,0x263ab4f20ac6254b6f164,0x110101000211,[.raw 2 0x35ddff5 8 0x137020b04013502]⟩,⟨2,0x1c52524b2d58dea1d26d8,0x1000100111102,[.raw 2 0x1fdf55f 29 0x233b23391e32232d042b1e24081f021a0e180812141114035519012f02]⟩,⟨2,0x796ea143d4adbb2c4574,0x1100100111102,[.raw 2 0x17df55f 29 0x53b0a340f320530022b0a24021f02120c110a100a0c14032319013302]⟩,⟨2,0x375d1305d8c0928537934,0x1121011010011,[.raw 2 0x1775df5 27 0x22a0129022801261e210a1e1e1a0a140a11018e0d02ca15013902]⟩,⟨2,0xebb371bdcaca86844c80,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013402]⟩,⟨2,0x51ebe575d4a0f0dae6be8,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x2ab41d40bbc0b878bca7c,0x1001011210001,[.raw 2 0x1f75dfd 28 0x7d3a1930192d062b012a46190a173c1128100a0f01c8150134020104]⟩,⟨2,0x4f5fd0305d9b15946d748,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x9f413d603bc6c0d2e290,0x1110101000012,[.raw 2 0x15ddff7 29 0x13b0205390f360f3405320f30012b0220021f041b0e1a041802112819]⟩,⟨2,0xbc4717cc023bb89958a8,0x1012111100,[.raw 2 0x3f7755f 8 0x136020204013b02]⟩,⟨2,0x1088af1274dc669136ecc,0x101201111000,[.raw 2 0x377d57f 8 0x12c020131022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2958.length) := [(0x454b84914ce312a905be4,1,38),(0xd8c1203c68f8d0558448,3,13),(0x82701801d9bd6328d2ee0,3,25),(0x5d271e0d0e0c2ac83040,3,38),(0x2c70b02d41b6c377d3e34,11,40),(0x13082123e1fd4441f6c38,13,16),(0xbbbea3dfbae0be145b38,13,26),(0xbb92fbdd46e36bc2761bc,13,45),(0x4e226f6770d20a41ce790,14,14),(0xff1615090729708a0820,14,22),(0x4335eb14d6a45d44d67c8,14,26),(0xaab9bf98b3ce3c11d2910,14,45),(0x551bf123b5321cdd31d3c,14,58),(0x105312d7478f2628e58a4,15,43),(0x73dac6ea8681fa686b7b8,16,16),(0x70dc8837947fef8e13f98,16,24),(0x1f2d1f05be89934d096c,16,43),(0xb1e08e8d3b7dcd77a328,17,17),(0x17f68819065dc95c53d48,17,19),(0x337004a3cee52413da96c,17,44),(0x48f80338810daa4623cd4,17,59),(0xbbbea3dfbae0be145b38,18,25),(0x18f5de201a5d75347a944,18,43),(0xa9065c5cb9fcee9512f68,18,54),(0x8afa7340702016038330,18,59),(0x1aed71e23cddca03cd52,19,43),(0x1d67ababe54ffec305b08,20,43),(0x8763153125d3acca1c984,21,59),(0x161a729276c11896b7d088,22,45),(0x3db30a203c5b4fd2dd0d4,22,54),(0xdcf3027e129a44d3af8,23,43),(0x5f57754d6d5dd2c6c56b0,24,24),(0xbf9e6246a49baf4c94eec,24,45),(0x478bea91bd1febfa44b70,24,56),(0xec4f924a3573a9c1f23a0,24,57),(0xe129cb674d34ffa44d864,25,49),(0x3e5cc4ef1da894bfde990,25,57),(0x3099abe9d32d492e4f114,25,58),(0x16c75175ce8c1370ef34d0,26,45),(0xa19f692795aea1f4d6658,27,57),(0xa72931c2b7ff8f0c48edc,28,54),(0x1ce7e04b21d2f4e53bdb8,29,36),(0xf82139e3067c42659bf30,29,54),(0x2398d109df24ea1334ccc,29,57),(0x2e47bba7f1924b89919c90,30,57),(0x1201f204f4cac3349a196c,30,59),(0xbdb616be3b9719bc6740c,31,48),(0x27470b08dbe1d590d05c,31,52),(0x89116cb5de2a528f2a06,32,43),(0x38a03da3fd3e902d44224,32,59),(0x17472ca65a6ae926e6478,33,36),(0xb9ff06115a8249d7658,33,43),(0x1b18779e8de3e6314e3798,33,59),(0x1acf856fb6eb96f17187c,36,38),(0x2c5a4ae4e274a0748161a,38,57),(0xffad55f75705df75a148,40,59),(0x16553e5942c468596e3,41,43),(0x1874cb1a98e025ba94db0,42,59),(0x2326ecac796b84e5e31d,43,43),(0x3dfa6abe4c52455981d7d,43,45),(0x2189a005912a95b6cd20,43,56),(0x18cc4a5b2669eb5e4befb,43,59),(0x2a1751af1723d54b1f070,47,48),(0xfd2809e1e58e216980948,48,48),(0x2b48c56100ca9320bf48c,48,50),(0x1ec75fe44c4b04d820118a,50,51),(0x4573e48d7f40913acf466,50,58),(0x12540b0818f354ef8c4b4,51,58),(0x15bc7f284f9bc1695aa2a,55,55),(0xa30c1e02502cbbf307a98,56,56),(0x4e7f93c55eb4a4bd0129c,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2958 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2958

namespace W113Vega13.C08.N2960
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2960
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2960.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xb7ef92d2f787cd4,0x12011000011,[.raw 2 0x3df5ff5 10 0x1330201360135012c06]⟩,⟨2,0x858d2a0c58db8fa,0x11021000011,[.raw 2 0x3d7dff5 10 0x1330201350224020b06]⟩,⟨2,0x3a57860eb476108,0x11011000012,[.raw 2 0x3d75ff7 32 0x133022d3719361e341e32322d072b32240c1f0a182a122c111a10020e01a51b]⟩,⟨2,0x1037533b30c9002,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12e0219351e34012b0c200c1d021a0a10020f3c11]⟩,⟨2,0xedbccd7086d7aa,0x1100120111100,[.raw 2 0x17df55f 10 0x1350224020b06013302]⟩,⟨2,0x843dda3802bfb44,0x1120100111100,[.raw 2 0x17df55f 28 0x19367d3401af2d062b01263c1d0a123c113c0f01c80c02ac15013302]⟩,⟨2,0x2b734cf44877908,0x1102100111100,[.raw 2 0x17df55f 10 0x1360135012c06013302]⟩,⟨2,0x114db624dc136582,0x210010000111,[.raw 2 0x3df7fd5 8 0x13702012c020c04]⟩,⟨2,0x199b154f0c03a44,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x29f690cbf21d0fa,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x569893d66a3584,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012f02]⟩,⟨2,0x4d22dcc345ae1e,0x1100100111102,[.raw 2 0x17df55f 32 0x2d3719361e341e32322d072b32240c1f0a182a122c111a10020e01a51b013302]⟩,⟨2,0xa8a941cdd69bc8,0x110100201110,[.raw 2 0x35dff57 37 0x1340201047d3402ac304b2e7d2d0c2b022601fa2401be193218141714156411640c048d1b]⟩,⟨2,0x17fea8514f41e36,0x1020010101110,[.raw 2 0x1ff7757 23 0x12d021936193419331930022b02261e1d0a170a116413]⟩,⟨2,0x25bd5e43c7bb346,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0xb794fb31f5616c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x628bd1be8289d4,0x121101010001,[.raw 2 0x375ddfd 23 0x1936193419331930022b02261e1d0a170a116413012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2960.length) := [(0x4227e37f7f8d17b4,1,13),(0x2d2f280c9ac6a40,1,14),(0x4fe2023dcf405de4,1,17),(0x2273becd49531cfc,1,20),(0x10f6bb05da02919c,1,23),(0xb72dbb5eed43c28,1,25),(0x284227a847ef5de,1,38),(0x73538d3871ecf088,3,16),(0x46432cc3ff722418,3,22),(0x18d160313c492638,3,26),(0xd5e847b4d74ea10,3,27),(0x1157bf02cfcd7c70,3,29),(0x1564072baf21768,3,40),(0x48469ab1f466d44,3,41),(0x630b64318e73392,3,43),(0xb22a1cb2c1df65c,6,29),(0x648b07e77739a34a,6,54),(0x20d410a36e814ea0,12,17),(0x237d8536245b9a4,13,43),(0x8ddc26ed575cffa,13,52),(0x6f911e493142aa6,13,54),(0x159aa1ed48c8f610,16,24),(0x1c0265fa8c0d8fc,16,43),(0x6cc7e93ca4196fdc,16,55),(0x306f2d58d13743f2,17,44),(0xdcb9b9655712964,17,54),(0x11a2f367b99a2b8,19,36),(0x71c1e6c4dd0d18,19,44),(0x26ef544f74fcb6a,19,45),(0xe740b0d5361a0a8,20,25),(0x35b4fd4e450a4828,20,36),(0x100ecc4356db98ac,20,44),(0x73dfc9d5ae207a,20,45),(0x20c7ff7fb0422f80,22,36),(0x9be23469d120d38,24,24),(0x110907ba40464cd8,24,34),(0x96568942fbc36e,24,43),(0x3f4091a4b7c88be8,24,55),(0x2d2c20af38c044a8,25,34),(0x15530344677186a,25,43),(0xd6bb6e3fcd33906,25,45),(0x151009e7837c1624,25,54),(0x19829038a90c47bc,28,36),(0x68355da3d6f81d8,29,31),(0x4fff7922d07b3994,29,36),(0x1049a6b7f8863f98,29,44),(0x2dec120730d4b972,29,55),(0x50a3b57bf0d09c4,30,51),(0x3356c1180b4da8,30,52),(0x14bd44b2a3abe8b8,32,36),(0x422d0ef73679d5e6,32,45),(0x32904832f07b876,32,51),(0x7b3075e66a94850,33,44),(0x8547661fbea590e,33,45),(0x3d4438cd6a8fa60,36,41),(0xa6484d8e2c11ed0,36,43),(0x5d86cbb0994d0a90,36,45),(0x76f911b90954182c,36,52),(0x1de0135657fdb73,38,51),(0x1257326699a4ff8,41,45),(0x92b980c0e404b4,42,44),(0x1dd74889dc950b,43,43),(0x4eea809e5b0421c,43,44),(0x17c87912c3df29b,43,45),(0x3e57b508530b76a,43,48),(0x289bd4d13b1bbb,43,51),(0x80ca5f7c182442,43,55),(0x10e6997d27f4e347,44,52),(0x738618ffe7d6cebf,45,46),(0x32c108a5562e8798,45,54),(0x20a7585aeb620726,48,51),(0x11241c580da9b625,48,52),(0x57ddbdc6f1d3a7f1,51,51),(0x4ca1acce8ede1a82,51,55),(0x2255463897a74de6,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2960 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2960

namespace W113Vega13.C08.N2963
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2963
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2963.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x195f9,0x12011000011,[.raw 2 0x3df5ff5 10 0x1330201360135012c06]⟩,⟨2,0x187dc,0x21011000011,[.raw 2 0x3f75ff5 27 0x1330232374b367d3401af2d062b0128281d46113c0f140d02ac15]⟩,⟨2,0x1d323,0x1100120111100,[.raw 2 0x17df55f 12 0x13801350134022408013302]⟩,⟨2,6871,0x1102100111100,[.raw 2 0x17df55f 10 0x1360135012c06013302]⟩,⟨2,0x23805,0x110012000111,[.raw 2 0x35f7fd5 6 0x13902013702]⟩,⟨2,72515,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012f02]⟩,⟨2,0x1d540,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13702013902]⟩,⟨2,8135,0x1101021010011,[.raw 2 0x177ddf5 12 0x13802013501340133022408]⟩,⟨2,86206,0x1001011210001,[.raw 2 0x1f75dfd 34 0x7d3703a93002ac2d132b072a022601fa2401be19321814177811058a170134020104]⟩,⟨2,50749,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,55756,0x110121000001,[.raw 2 0x35ddffd 10 0x1300224040135020104]⟩,⟨2,89794,0x10120101100,[.raw 2 0x3ddf75f 12 0x13501340133022408013802]⟩,⟨2,29875,0x121101010001,[.raw 2 0x375ddfd 28 0x390370293367d340390301b2b1626028e1d3c1c6e1b09c913012d02]⟩,⟨2,10726,0x110100201110,[.raw 2 0x35dff57 34 0x1340201047d3703a93002ac2d132b072a022601fa2401be19321814177811058a17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2963.length) := [(2877,0,0),(6247,0,1),(6341,0,2),(6273,0,3),(5738,0,4),(6592,0,5),(5802,0,6),(6097,0,7),(6338,0,8),(6244,0,9),(6403,0,10),(6046,0,11),(6147,0,12),(3097,1,1),(6141,1,2),(6166,1,3),(6189,1,4),(6156,1,5),(6180,1,6),(6170,1,7),(6132,1,8),(6197,1,9),(6122,1,10),(6162,1,11),(6200,1,12),(0x368e9,1,15),(0x1b0f9,1,19),(54370,1,23),(0x10845d,1,24),(0x52405,1,30),(44214,1,31),(0x4cb36,1,32),(0x6a9fa,1,33),(0x3b0a7,1,36),(65134,1,43),(0x10391b,1,44),(0x225e56,1,56),(3661,2,2),(5987,2,3),(6479,2,4),(5274,2,5),(7427,2,6),(5577,2,7),(5682,2,8),(5594,2,9),(6000,2,10),(6763,2,11),(5311,2,12),(3061,3,3),(6191,3,4),(6208,3,5),(6113,3,6),(6178,3,7),(6104,3,8),(6273,3,9),(6126,3,10),(6039,3,11),(0x103204,3,12),(0x59931,3,13),(7304,3,15),(72869,3,16),(0x42bec,3,24),(0x3027d,3,25),(0x91235,3,36),(69522,3,40),(6437,3,43),(0x1f9588,3,45),(0x1bd767,3,55),(0xae017,3,56),(3027,4,4),(5834,4,5),(6420,4,6),(6293,4,7),(6362,4,8),(5662,4,9),(6523,4,10),(6580,4,11),(5919,4,12),(3508,5,5),(4952,5,6),(6623,5,7),(6080,5,8),(7091,5,9),(5864,5,10),(5227,5,11),(7553,5,12),(3971,6,6),(5775,6,7),(6018,6,8),(5206,6,9),(6247,6,10),(7318,6,11),(5045,6,12),(17711,6,54),(2961,7,7),(6409,7,8),(6720,7,9),(6199,7,10),(6266,7,11),(5520,7,12),(3109,8,8),(6152,8,9),(6207,8,10),(6100,8,11),(6333,8,12),(3372,9,9),(6021,9,10),(4860,9,11),(7660,9,12),(3065,10,10),(6403,10,11),(6035,10,12),(3214,11,11),(5678,11,12),(2795,12,12),(30720,13,43),(2341,15,43),(0x1910a,16,24),(62345,16,25),(22296,16,43),(0x836db,16,45),(10697,16,51),(2129,18,43),(28790,23,43),(88862,24,25),(0xd2670,24,36),(0x2cbe7,24,45),(0x375cd,24,51),(0xcd1e4,24,52),(3615,25,43),(0xbd304,25,55),(5917,26,43),(0xb36e5,29,36),(22436,32,54),(1247,33,43),(0x618a3,33,52),(0x118fb4,34,45),(0x148d57,36,36),(82671,36,43),(0xb5a01,36,45),(0x1773cb,36,51),(0x56cde5,36,52),(0x10fe55,36,54),(0xc6f09,36,55),(11748,43,45),(6192,43,55),(0x19fe45,44,52),(0x10632f,44,54),(47510,45,50),(0x146d74,45,51),(0x1a4403,45,54),(36817,45,56),(0x1b0de,48,51),(0xcd328,50,51),(0x33413,50,56),(0x14337f,51,51),(0x1319a1,51,52),(0x1199f6,51,57),(0xecfab,52,56),(0x8cc5b,54,56),(0xee65a,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(88399,![0,0,1,0,0,0,-2,4,1,0,-2,0,-2]),(625,![15,0,-5,0,-16,33,-32,-9,-12,40,-15,-29,27]),(7,![18,0,14,0,-4,-23,9,-1,-14,24,-17,40,21]),(465,![5,0,0,0,-1,-12,1,27,-2,-23,1,-16,40]),(129,![0,0,40,-3,1,-25,38,-18,-13,-13,-5,23,-21]),(0x2a06c,![1,0,4,-2,-1,-1,-4,4,-1,-1,-1,1,0])]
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
theorem conclusion : AffineWireTree.Solves t2963 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2963

namespace W113Vega13.C08.N2964
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2964
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2964.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x137a7f1d83b7b7f45556dbc,0x12011000011,[.raw 2 0x3df5ff5 23 0x1330205390a38053605350f34021d021a021804111413]⟩,⟨2,0x2d46b06c2cf0803e6d29822,0x1002100111100,[.raw 2 0x1fdf55f 8 0x139020204012f02]⟩,⟨2,0x412ac2dfb245f4a3c0d0a3e,0x1001011210001,[.raw 2 0x1f75dfd 34 0x7d3703a93002ac2d132b072a022601fa2401be19321814177811058a170134020104]⟩,⟨2,0x1617392c4f2031f97ebbbba,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012f02]⟩,⟨2,0x12809a718d5ab6862df7fbc,0x1100120111100,[.raw 2 0x17df55f 12 0x13801350134022408013302]⟩,⟨2,0x1867865c53f8a31ce72ecf6,0x1100100111102,[.raw 2 0x17df55f 27 0x53814340f32022b0a24041f04120a1108101e0c0a032817013302]⟩,⟨2,0x611eb8e4cb0773707bd1264,0x110211000111,[.raw 2 0x35f5fd5 27 0xb2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815013902]⟩,⟨2,0x298966687eac172f097474c,0x1001200111000,[.raw 2 0x1f7f57f 27 0x139020b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩,⟨2,0x23e2b9613aaff45e36d64ea,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x3c914c4806bf080a61eab6e,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013402]⟩,⟨2,0x2d1b0b68a90cd41624b3da,0x1201011010011,[.raw 2 0x1f75df5 6 0x13802013402]⟩,⟨2,0x15f1b29c73ac15d3d236e7a,0x1101021010011,[.raw 2 0x177ddf5 12 0x13802013501340133022408]⟩,⟨2,0x2ac872c8f1c237d5d82b516,0x120100111100,[.raw 2 0x37df55f 21 0x19351e34012b0c200c1d021a0a10020f3c11012e02]⟩,⟨2,0xb9c3e52f231a886e23fdea,0x110121000001,[.raw 2 0x35ddffd 10 0x1300224040135020104]⟩,⟨2,0x488548e729b94b9c65acac,0x1000120111110,[.raw 2 0x1fdf557 10 0x1350224020106013002]⟩,⟨2,0x256c457f70d81dda746b196,0x1002100111110,[.raw 2 0x1fdf557 10 0x1390202020106013002]⟩,⟨2,0x10369a27d0b8d9a61552c02,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0xdb63448d7873b338b596e8,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x335f5418aaa9d7b28415a6,0x110011200101,[.raw 2 0x35f5fdd 14 0x130022402230202080139020104]⟩,⟨2,0x729c29a1e8313aed12121a,0x1001200111010,[.raw 2 0x1f7f577 12 0x13902010401300224020206]⟩,⟨2,0x23711ee5125d401d18cbf5c,0x101201111000,[.raw 2 0x377d57f 8 0x12c020131022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2964.length) := [(0x14a7c3cca78b4d37a7803ee,1,38),(0x7441c8a06165abf5c04446,1,42),(0x3ae0ecaf54cd0e5b22520c,3,13),(0x7cfab05f4bcab0d0db09b0,3,40),(0x2a11449d0488b3d83fa724,13,43),(0x13bfd806acd21825a4be358,14,14),(0x13ea1dd99560e99f2bd090c2,14,45),(0x112706b63cfd33bba8279504,14,56),(0xd346527db3bb977b1858,15,43),(0x626b7015ecb08402348eae8,16,16),(0x1d917e7218bcabacbd00c3c,16,24),(0x1e43f7bc81ba3dd871f7fc4,16,31),(0x193819af092e6e930b67c92,16,43),(0x2825319b419e9af46dcf174,17,17),(0x4593022824cd43d68e570b0,17,19),(0x1045eaa5f2a144e3b00124,17,33),(0x37f84f7f1c98a8a4ae015a4,17,35),(0x5e6edc14d75582b1271cf2,17,43),(0x24f606e66ca98959e9c19e,17,45),(0x9f3aee40813b7d818bcce5c,17,57),(0x100cddaaec975d1f0ad4abc,18,25),(0xb3f2a25902dfcada41f3082,18,45),(0xd6fd104f63f1fe8f2736cba,18,56),(0x991f7bb9a8ec150610cc0c,19,32),(0x67e3a74b6ae4289c6016dc,19,33),(0x5d7de418ca148cf59719f2,21,43),(0x1e357862c6942c04db7d3f8,22,25),(0x13047a2950d85930064792ee,22,45),(0x3fb29059950e57baaaf4c0e,22,56),(0xb2131ef967360ae468094c,23,43),(0x126224e1db16bc6e1392c20,24,24),(0xa1193bbb55114be68d1354c,24,36),(0x7991130f8b248b48a554e92,24,45),(0x143991038411ec1951ed831a,24,50),(0x16f3745f82cb236d380a86d4,24,52),(0x492662760bcbbd31604e8e,25,43),(0x13b9406a3accddbc6a57bd76,25,51),(0x18e12c30a1e45c0c8797ec90,26,36),(0x5d2138a1a21909c66f686b6,26,54),(0x38f0092c0c0854b2ff03146,26,57),(0x649043c30831e4c9841d200,27,36),(0xb3c3c8cf85c3163be834b3c,29,35),(0x27e28e430d82bbcc23bb4b0,30,31),(0xb1128b249b5cb12d7b9cca0,30,36),(0x57ec2904ed6d1c9616a1758,30,52),(0xc2a81359b57cea93036cbc,30,54),(0xfe1c80a807305a5e43e1a6,30,57),(0xbc695bcaa8f69456d439c,31,31),(0xa7552e074e65627e8aaed98,31,36),(0x30a1a66a75cafb2e7412fe,31,44),(0x5a7dfaff50ba6c52f5d0f42,32,54),(0x6591b19993e3b2ab394e948,32,57),(0x5c1d118ec054bf56f2d340,33,33),(0x96f809d113cd69a181b5ae,33,43),(0x4296be13161289db281e9f0,33,55),(0x111b96be1f7e3ee79431f40,36,42),(0x9fbc5f27d6b8ae868694,38,43),(0x74dc8aacea8952f56e4f48,38,45),(0xc5b8fa01cc860bb14c8ce7,38,51),(0x29f0aacf8ecb15d22f8991c,38,52),(0x3475311349d54455893aca7,38,57),(0x267c37f8f6956f9dca2aec,40,43),(0xa0c55c31caaa8dc017eb72,40,51),(0x170cf704808a9a259f1f5,41,43),(0xdacb54351d75ef5b86b4c5,41,52),(0x23cc952f246dbd4918eb36f,42,51),(0x88f44b84faef1e72ce1247,42,52),(0xa8893c1cfe38fe397c7c8,43,54),(0x1dc5dff247acd391591c3a,43,55),(0x9c45614bd98366f5dd2886d,48,48),(0x18ee4bad9b85a618f8a905c3,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2964 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2964

namespace W113Vega13.C08.N2966
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2966
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2966.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x12f8fd74a426f04d3dc4e,0x21011000011,[.raw 2 0x3f75ff5 27 0x133020a380f37193628343c2d022b0e1d04121811180f0a0d6e17]⟩,⟨2,0x3aa3cfa28f9f3070888a4,0x12011000011,[.raw 2 0x3df5ff5 10 0x1330201360135012c06]⟩,⟨2,0x1c08051d3d3badeccb80,0x11021000011,[.raw 2 0x3d7dff5 10 0x1330201350224020b06]⟩,⟨2,0xb9022344c0e101e73e68,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x1d5b6f73289b3a1526930,0x120100111100,[.raw 2 0x37df55f 21 0x19351e34012b0c200c1d021a0a10020f3c11012e02]⟩,⟨2,0x461b4847583a413c1eb4e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012f02]⟩,⟨2,0x1feb212414f0f02e796c,0x1120100111100,[.raw 2 0x17df55f 27 0xa380f37193628343c2d022b0e1d04121811180f0a0d6e17013302]⟩,⟨2,0x8c3e3f2aa29e05d4ba1e,0x1100100111102,[.raw 2 0x17df55f 23 0x53905380532012b0a24041206110610020e1413013302]⟩,⟨2,0x23a566a765e8bc9101b8,0x1021011010001,[.raw 2 0x1f75dfd 13 0x192e012b012619070134020104]⟩,⟨2,0xa7b34f90fc8df80ec8b0,0x1021011010011,[.raw 2 0x1f75df5 23 0x322e192d012b01260a210a1d0a190a180a0d4b13013402]⟩,⟨2,0x29cf456e8d6642ff14dd8,0x110121000001,[.raw 2 0x35ddffd 10 0x1300224040135020104]⟩,⟨2,0x2e3a8e53ddb15416e4595,0x110100201100,[.raw 2 0x35dff5f 26 0x13402012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x17ad4ab35828a47e2a7e0,0x1000120111110,[.raw 2 0x1fdf557 10 0x1350224020106013002]⟩,⟨2,0x635e9e29ce3d6cdb739,0x110100201110,[.raw 2 0x35dff57 38 0x1340201047d3804a63002ac2d182b072a072601fa2402d4193218461701aa1101fa0c088119]⟩,⟨2,0xe9a5fc4a4f32232edf76,0x1001011210001,[.raw 2 0x1f75dfd 38 0x7d3804a63002ac2d182b072a072601fa2402d4193218461701aa1101fa0c0881190134020104]⟩,⟨2,0x1484c584d65cc291da7d6,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013402]⟩,⟨2,0xf9e0d282a9f821511bd6,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x48be7140ef989b44304b4,0x110010002111,[.raw 2 0x35f7fd5 6 0x13902013702]⟩,⟨2,0xfa7386cd459909c41b8e,0x20100101110,[.raw 2 0x3fdf757 22 0x1380201041930062b05280626320e3c0d320c02ac0f]⟩,⟨2,0x3364be0a301d1ee3cf03,0x10100201100,[.raw 2 0x3ddff5f 15 0x13802193901260c190a130a0b1e0b]⟩,⟨2,0xd2409e2811ae17b5c6eb,0x10100201110,[.raw 2 0x3ddff57 31 0x138020104323902c5300b2b012a0196190a130a1201821164101e0f02f715]⟩,⟨2,0x27a275e8e2ee5a760635e,0x110010001112,[.raw 2 0x35f7f57 11 0x139021937012b012a1907]⟩,⟨2,0x11478d274efdd857ba1f6,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13702013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2966.length) := [(0x1579db0da2d2b218dc9bc,1,38),(0x1010c07f67e41627132ec,1,42),(0x54c470ee9bc6b4130828,3,13),(0x3bedf505995a54ebe9bbc,3,38),(0xe047b6e22101a1aa1614,13,13),(0x2bb4e92b394e1e6c1bd0,13,43),(0x3fc9cba9d4bca8fd0fda0,13,45),(0x1a8094b2f7ebe68783d9a,13,46),(0x3deb4ea1182548bc88332,13,54),(0x5e7b3ded3325cb80c5e,13,55),(0xd4b4b4d883fe3b0adbea,14,46),(0x371c508fd594bc3e6875c,14,54),(0xbd2d4773be974857e7b8,14,57),(0x1575f84618f05973a6dfc,16,16),(0x61c6294ce84f5cbaee678,16,24),(0x1c11bb7a8e53b066f5be8,16,26),(0xe7fc31ab2fceeb9cb82c,16,33),(0x1db453a4c0bb891b18522,16,43),(0x274f4a9a717b95231153e,16,54),(0x46aa733eb6077ae526910,16,57),(0xd01b0d49c4c3dd02ca8,17,19),(0x6356e3606b3070e6dfc1e,17,44),(0x533ad638900a61c566842,17,54),(0x114f0fbdc470823f1378,18,18),(0x93f2e941c1e07afc2d12e,18,48),(0x14dd6087285002caf0e8c,19,44),(0x870a292725381920927c,20,25),(0xaea371cbe2b48653cb790,20,36),(0x3bf3e8231f7382dfb9066,21,51),(0x3b5a011ad82f5e7dfa7a0,21,57),(0x1088c5d9a77c8089fba6e2,22,57),(0x459c95e9f6fa3d5cab3dc,24,24),(0x2a62f2fe6b8e54c37ab08,24,25),(0x4f24b560201492d7a850c,24,34),(0x2d6d6255dfd644c011f8,24,43),(0x7d6a889eaf2220b3d1a10,24,51),(0x68bd18aba4411ab6969b0,24,56),(0xb1aeec5081f9ab09cbfca,25,50),(0x26175c5ffa00a500d65a8,25,54),(0xcf2da79b3e7f02488b842,25,55),(0x3f9369774c90b59180a2a,27,36),(0x9c9ac86c7cc3928a23e82,28,36),(0x22108c25150660f7dd46c,29,30),(0x1d1d9f02f7f890986cc8,29,43),(0x7bc9b04d1225f4be5771e,30,36),(0x714cf5b8890a16c9b877e,30,54),(0xf4819e9ab36ae82bc40f4,30,56),(0x42c9463df0f0a84d66d52,32,55),(0x29bed4de639569e54428a,33,36),(0x4fd76256c4dd77c24d8ac,33,57),(0x692a6389c60a99f28f1f,36,38),(0x12d16210568717bb98ddf,36,41),(0x1ae40f3e6f503d581f1f2,36,43),(0x1e6262c3fe2da9d29b56,38,51),(0x5889e2cc52dbf601900d,38,54),(0x1fef7d7b5b372976aa958,38,55),(0x1650f1aece71a3b3df5ae,38,56),(0x8600f9f0bcc3e683eea5,40,57),(0x7e71ea5814a6703693,41,55),(0x16c7d4529b5e7e27159e7,41,56),(0x26c6071ea87ec1418c3e,43,43),(0x701e58b163fe924a0294,43,44),(0x1629b2d722716ec83f1cb,43,51),(0x329271d591f03e96c1dfa,43,55),(0x29fd2e2177600f09a8bd6,45,45),(0x9763733b5e7fdbc29de01,45,46),(0x6d05bda0aa1548326857d,46,46),(0x8cd495dbc587656cc2f96,48,48),(0x13d5026b3903b9332d4671,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t2966 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2966

namespace W113Vega13.C08.N2968
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2968
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2968.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x2ecb2db249fbfc440bd736e,0x1002100111100,[.raw 2 0x1fdf55f 27 0x193a1e380537193614330531012b021d021a0c1816114117012f02]⟩,⟨2,0x1f98c708c4fc02f78075f4e,0x1001010211010,[.raw 2 0x1f77d77 25 0x13a021938193619341930012b012a0a200a1f14190a113215]⟩,⟨2,0x64ce9c2051f1e872de6c26,0x21011000011,[.raw 2 0x3f75ff5 28 0x1330201fa3a02f7364b344b2d082b0d26782014163212140f03f415]⟩,⟨2,0x1b5613948dcc14cd149f114,0x12011000011,[.raw 2 0x3df5ff5 29 0x133022d3a283632340f30012b0a1d081a141802122211040e320b7319]⟩,⟨2,0x1cf5a92f038f7e866c3c584,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012f02]⟩,⟨2,0x25b3be4ebc16ff5597d30e,0x1120100111100,[.raw 2 0x17df55f 28 0x1fa3a02f7364b344b2d082b0d26782014163212140f03f415013302]⟩,⟨2,0x27484faf8e500e7fe150548,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0xce622bf686a323999535a0,0x1001010210011,[.raw 2 0x1f77df5 15 0x193a1932012b012932090134020604]⟩,⟨2,0x16ee891e303c7679e3516ac,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013402]⟩,⟨2,0x36ad16d7a0b39edca00a4a,0x1021011010011,[.raw 2 0x1f75df5 30 0x7d397d3302932e7d2d0b2b06266e213c1932183c1401a00d05a317013402]⟩,⟨2,0x313c45b521e90c7d633f60,0x1121011010011,[.raw 2 0x1775df5 22 0x22901260a210a1f0a1a0a160a11420d01a511013802]⟩,⟨2,0x13fdfa029ac3c3f504d50f0,0x20101111100,[.raw 2 0x3fdd55f 21 0x538052e02210420021902180a0d013a0136013006]⟩,⟨2,0x15e59e35cf9eaed97b0d534,0x1121010000011,[.raw 2 0x1777ff5 21 0x13a01360130060538052e02210420021902180a0d]⟩,⟨2,0x1d1ffab80fcf5af19568956,0x120100111100,[.raw 2 0x37df55f 21 0x19351e34012b0c200c1d021a0a10020f3c11012e02]⟩,⟨2,0x18a6a02085dd9564d3cf4c6,0x1001201110000,[.raw 2 0x1f7d5ff 27 0x13902193a193619340530142f012b161f021d021a0a1802103717]⟩,⟨2,0x6c04e17368ab7aabb036be,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0xe5ed4130b58097dea5537e,0x110101200101,[.raw 2 0x35ddfdd 25 0x1938193619341930012b012a0a200a1f14190a113215013a02]⟩,⟨2,0x459122a1e474939185215e,0x110121000011,[.raw 2 0x35ddff5 8 0x12f022404013502]⟩,⟨2,0x21786cf8cf5fdb95c94b744,0x110210001111,[.raw 2 0x35f7f55 27 0x193a193619340530142f012b161f021d021a0a1802103717013902]⟩,⟨2,0x1338cf5c8e5fabb1fd2af7e,0x20100101100,[.raw 2 0x3fdf75f 22 0x13802022901260a210a1f0a1a0a160a11420d01a511]⟩,⟨2,0xbc003d5c7ab6fb1f0d8fc,0x10111000012,[.raw 2 0x3dd5ff7 29 0x133022404193a0a361e340f320a30022b0a2302120e110a0e28032817]⟩,⟨2,0x1891faeba47f15d4538bba4,0x110111000002,[.raw 2 0x35d5fff 31 0x130022404193a1938143614330f32022b1423021a1211060e320332012d19]⟩,⟨2,0x1424ce9f717881a41ee1c10,0x101201111000,[.raw 2 0x377d57f 8 0x12c020131022404]⟩,⟨2,0xa34a2c0ded6c604aa22278,0x120111000001,[.raw 2 0x37d5ffd 25 0x1300224042d3a2d3805353c2d022b181d02161611120e3713]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2968.length) := [(0x1b180bcc3d327fd923dc20c,3,38),(0x326cdc4e8783126a75c384,11,40),(0x3ee225892187a09f048bf6c,14,14),(0x98b89bc5d40b062ebd4194,14,18),(0x905d6cecc1483cfbf218b06,14,46),(0x21457bf4b376459258038,14,48),(0x2536b51adf167988b0721f4,14,54),(0x1a63ce1abc6f8d0520f98f4,15,54),(0x38923ee8a95a70c8ed8c380,16,26),(0x4b1c1ab91767657833d553c,16,31),(0x5814ef775a43719e9c2792,16,43),(0x2bbcfcf67dbac672bc95678,17,17),(0x6300af41cd865e9f3bbc052,17,57),(0x108ea681253bf585f16c248,18,30),(0x534df04e4bd1e7b112dd06,18,43),(0x11a52a28782c2573e1fb4e6,19,44),(0xd915f28abf4c15540cbb4e8,20,36),(0x4ba7e03adeb83f217181c0,21,43),(0x28b4a6b8ec523720d02cf8,22,43),(0x75d56e47a54ed791c49ea52,22,45),(0x98567d050725558269990,23,43),(0x2c4c0d00f9dbacf21500e96,23,58),(0x14abc2bb696da29456ec070,24,25),(0x594d3466bff98c1d853e6a,24,45),(0x4959b62e4566e26f8182bb6,24,50),(0x6d0d787ea86cd21f9cd4b74,24,56),(0x31b45212e45bed0c4847f64,25,29),(0x1c44a9d7b149c43a5371050,25,31),(0x3b25523029053fe8039c4e6,25,56),(0x595baa88b62cee8df1db93c,26,36),(0x66d95a10e47ee94c797ffe0,26,58),(0x1909bd3ba74dff04d10f524,27,48),(0x1af302552ad70b915fe304,27,52),(0x523547ca37fdfd70611b49c,27,56),(0xfd54d71be1686da1eab2d2,28,48),(0x161f119eb81536550fbc17c,29,30),(0xeb9750d245a7c79535ebc0,29,44),(0x32b65cd511b45115b4b146c,29,57),(0x529d2e16af358e7cda3c10,30,31),(0xc7a75c5defc7694aff494,30,43),(0x24a47aec19389fb81ef97ca,30,48),(0x40980772878b7c3d302129c,30,54),(0x11842681e64c3177bfc78dfe,30,56),(0xbdda976a63c748d8863788,31,31),(0x903f94feec268b208f648,31,42),(0x3792f3299befdf4d352e5c,31,43),(0x250b81a9190b7834d5daa0a,32,54),(0xa4ddce5b86c86337f0363a8,33,36),(0x6dde79c68e9c3f8cecd6b8,33,43),(0x17d97bff460b1f9cd5f94ee,36,38),(0x3ca3d38d85a9ad5b3e9f3,38,54),(0x23a8dbe0124db7700e1a991,38,56),(0x89b95722cdde96c190c9b6,38,58),(0x13238c98dba6575d93a366,40,43),(0x2201bc92d0375c12644a59,40,48),(0x7ddc8f9d89cab772e5c08,40,58),(0x1cd004cd90ce46e64927cb,41,52),(0x26a64948c1af344ec7766,41,56),(0x3f931fb00f7ceca671d353,42,48),(0x22ac7aabd4b2bc6eb92d53,42,54),(0xfabce8c3fa57ed54345b77,42,56),(0xa032f654db5636d8be6f54,42,58),(0x3f8dcc9270bb7f3640f28,43,43),(0x3a72e420af054755b13340,43,45),(0x1c6d76807850eec3f9d7dbb,43,56),(0x12c2cc4643cdf29dfed946c,48,48),(0x89bb483ec1ba9aef6816b76,50,50),(0xdcac2eb683dce866c709d04,51,51)]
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
theorem conclusion : AffineWireTree.Solves t2968 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2968

namespace W113Vega13.C08.N2970
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2970
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2970.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x19baadfab049ee84e66538,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012f02]⟩,⟨2,0x12caa1f3d658c1b6b9ab8,0x1001010111200,[.raw 2 0x1f7757f 8 0x13502013a020104]⟩,⟨2,0xfaa34663f064ee89679c4,0x1001010111210,[.raw 2 0x1f77577 8 0x135020104013a02]⟩,⟨2,0x52728a923ff14a7767050,0x1100120111100,[.raw 2 0x17df55f 10 0x1350224020b06013302]⟩,⟨2,0xe55bd57c77e9e161e0410,0x1120100111100,[.raw 2 0x17df55f 27 0xa380f37193628343c2d022b0e1d04121811180f0a0d6e17013302]⟩,⟨2,0x14c724df9629edc43d728,0x1002100111110,[.raw 2 0x1fdf557 28 0x193b1e38053705360535012b021d021a0c18161101e6014117013002]⟩,⟨2,0x2f425ad2833b178b70788,0x1001010110012,[.raw 2 0x1f775f7 27 0x193b012b3222021d021a16190a180210320b5a015015013a020304]⟩,⟨2,0x11145ff147451e95d2cd44,0x12011000011,[.raw 2 0x3df5ff5 10 0x1330201360135012c06]⟩,⟨2,0xe0db81ad703ec3e9092c0,0x112011000011,[.raw 2 0x35f5ff5 27 0x12f02193b1e38053705360535012b021d021a0c18161164014117]⟩,⟨2,0x1cfaf30c94ae3d22521d4,0x1000120111110,[.raw 2 0x1fdf557 10 0x1350224020106013002]⟩,⟨2,0x123304fe52f907dec707c0,0x1001010210011,[.raw 2 0x1f77df5 27 0x193b012b3222021d021a16190a180210320b5a0150150134020604]⟩,⟨2,0xc04c549f4e0a8ac6807f0,0x1001011210001,[.raw 2 0x1f75dfd 30 0x193b323a19351930012b012632233c1914170a110a0f01af170134020104]⟩,⟨2,0x3c59fa3594f9de6f00abc,0x110211000001,[.raw 2 0x35f5ffd 30 0x130022404193b1e38053705360535012b021d021a0c18161101e6014117]⟩,⟨2,0xdfd876336c7b654ff9520,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x3fd0265581a7f371807e0,0x1121011010001,[.raw 2 0x1775dfd 22 0x1930062b05280626320e3c0d320c02ac0f0138020104]⟩,⟨2,0x18ae66e478fa12bff283c8,0x110101001102,[.raw 2 0x35ddf5f 27 0x13a020304193b012b3222021d021a16190a180210320b5a015015]⟩,⟨2,0x9d71efa511ba48e6e2c1c,0x110101001112,[.raw 2 0x35ddf57 29 0x13a0203020106143b0f340530012b0a2210190818021102101e0b2d15]⟩,⟨2,0x84404da16a959351f8b18,0x110121000001,[.raw 2 0x35ddffd 10 0x1300224040135020104]⟩,⟨2,0x124fb90ee080792dfff060,0x1001201110000,[.raw 2 0x1f7d5ff 25 0x13902193b1934012b161f021d021a0a180210320b5a013715]⟩,⟨2,0x79dedb476f64a23a11a4,0x1121010000001,[.raw 2 0x1777ffd 27 0x13b020b04053905380533052d0621062004190218021414011415]⟩,⟨2,0x426eed72118c3e7df16fc,0x1010210000101,[.raw 2 0x1df7fdd 40 0x48d3b048d3a193601fa31192e02932d0c2b012a01260c8e240a1f01dc18640e08b31b012c020104]⟩,⟨2,0xc18727109c8af1298bb74,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x176e610bdd3c4164df5be0,0x20100101100,[.raw 2 0x3fdf75f 27 0x13802022a0129022801261e210a1e1e1a0a140a11018e0d02ca15]⟩,⟨2,0x4224d052a62aee2bb1ae8,0x110100201110,[.raw 2 0x35dff57 30 0x134020104193b323a19351930012b012632233c1914170a110a0f01af17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2970.length) := [(0x111cc52c2acf82b48e698,1,41),(0x27dfbae5d485d187f345d4,3,38),(0x5a06d92151b1c06f90a90,3,40),(0x77d0ed3a059debca77de8,3,43),(0x8187e2e39db04d7a1904,13,43),(0x22444358ebfc4133eea674,13,45),(0x2653037ead988aeb8ba80,13,54),(0x8d8899fb3f443c2ccc50,14,14),(0x43b282ac57482d1490c080,14,45),(0x286fab94b440d8efb0b608,14,54),(0x1661228cd9024524739644,16,16),(0x1e6d40c4d889727440090,16,26),(0x11478028e687e40cfb1e8,16,31),(0x979968fa2b56a343b5ef0,16,43),(0x47a3c94619e4fe21c92de0,16,53),(0x10cce296b38ed71861f9e4,17,17),(0xaaf9d699f681b58799fc8,17,24),(0x3b28c3ba35e939a093830,18,43),(0xa140115f8ae5dd9cad074,18,53),(0x6189143774177b5097440,19,45),(0x1e49c3e03f31d114022468,19,53),(0x1819cd031cc6d1ce4c41ec,20,45),(0x3e2f8d75e5f95b6b4e3ee8,21,59),(0x1cac8db16ab9c7b0570e00,22,45),(0x23f0ff039f2469e33f20,22,59),(0x1c1f4bdc0ebac927aebe20,23,36),(0x9a41b6a1403c8b148b1f0,24,24),(0xc8f6374911d851452b2a8,24,50),(0x6894028a3501e0d763347c,24,56),(0x16114606d9acacb3c1de0,25,25),(0x286fab94b440d8efb0b608,25,50),(0x1c101f6ad617ea42d64ae0,25,59),(0x1aa51d41ead229b877ca28,26,59),(0x408dc51dcf9efe72531c0,29,32),(0x2f8cb7fc6bce3670ca2c8,30,44),(0x8559861ed1b1ae8d2803c8,30,52),(0x6e7d8c576e7b99d65dd1c4,30,56),(0x464f5d5c53dcbee41d8080,30,59),(0x213863eee71a2a9527aae8,31,31),(0x2b6877147afdbc56bd58d0,31,54),(0x2464ce6d3d6397200217ec,31,56),(0x93af6490833a372a58adc,31,59),(0x11d5420ce6f928f9c41188,32,36),(0x25a348b65de0b36f8b800,32,43),(0x5935b9e88c2634b6e36b28,32,57),(0x115e155f3475451d130c50,33,33),(0x113930866d57d3e66a6bb8,33,36),(0x2b603462c2e469180d610,36,38),(0x17e55e81701874db6934c,36,40),(0xae9b15ce352d88fdfcbcc,36,42),(0x340746c1deb6eaac511ec,36,43),(0x525f3f9148adad838aa76,38,54),(0x1d8ffb03c9aae7e41d438,38,56),(0x300b047960920f8d88890,38,59),(0x5a0fff97384b3d29b244,40,45),(0x284226f76adddac61a834,41,44),(0x544390a810e1e75d73c,41,45),(0xacc14b9c4c09ac875cdf,43,43),(0x2d5316132c12031148caa,43,44),(0xc51b4f2ad60d5d8143ff4,43,45),(0x49740ca509510c7460ce4,43,52),(0x98705c12a7642eea92f8a,43,55),(0xffa123adee6a32bb75b2a,43,59),(0x21d8a05084dc52065a7a40,45,54),(0x854aba98edc93fe5f68420,48,48),(0x4b458bf596bd133f2d8fb7,51,51),(0x1602adc16e2bd4020b48e6,53,54),(0x2a8e7ddeb8ab91d147f9dc,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2970 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2970

namespace W113Vega13.C08.N2972
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2972
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2972.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,23105,0x21011000011,[.raw 2 0x3f75ff5 27 0x133020a380f37193628343c2d022b0e1d04121811180f0a0d6e17]⟩,⟨2,0x26d3f,0x12011000011,[.raw 2 0x3df5ff5 10 0x1330201360135012c06]⟩,⟨2,11831,0x11021000011,[.raw 2 0x3d7dff5 10 0x1330201350224020b06]⟩,⟨2,53274,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13702013c02]⟩,⟨2,4353,0x1102100111100,[.raw 2 0x17df55f 10 0x1360135012c06013302]⟩,⟨2,0x33569,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012f02]⟩,⟨2,83000,0x110012000111,[.raw 2 0x35f7fd5 6 0x13c02013702]⟩,⟨2,16980,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,52343,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,40255,0x1001011210001,[.raw 2 0x1f75dfd 23 0x193a1930192d012b01261e190a180a124b110134020104]⟩,⟨2,31743,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013402]⟩,⟨2,75018,0x110100201100,[.raw 2 0x35dff5f 26 0x13402012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,32909,0x110100201110,[.raw 2 0x35dff57 23 0x134020104193a1930192d012b01261e190a180a124b11]⟩,⟨2,6282,0x120100101100,[.raw 2 0x37df75f 30 0x134027d397d3302932e7d2d0b2b06266e213c1932183c1401a00d05a317]⟩,⟨2,23941,0x110101000201,[.raw 2 0x35ddffd 8 0x13a020135020104]⟩,⟨2,47794,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,17499,0x110121000011,[.raw 2 0x35ddff5 8 0x12f022404013502]⟩,⟨2,47491,0x110121000001,[.raw 2 0x35ddffd 10 0x1300224040135020104]⟩,⟨2,49239,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13902013c020304]⟩,⟨2,13623,0x121101010001,[.raw 2 0x375ddfd 31 0x1fa3a19387d310196300b2b0b280a2602c01d281c32183c11089a17012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2972.length) := [(7183,0,0),(12800,0,1),(11231,0,2),(11865,0,3),(15440,0,4),(13515,0,5),(12940,0,6),(13110,0,7),(12431,0,8),(12657,0,9),(12781,0,10),(12379,0,11),(12672,0,12),(6486,1,1),(13304,1,2),(13326,1,3),(12855,1,4),(13074,1,5),(13019,1,6),(13020,1,7),(13040,1,8),(13040,1,9),(13027,1,10),(13055,1,11),(13016,1,12),(97995,1,13),(0x233d3,1,26),(46680,1,29),(0x77e2b,1,33),(4494,1,44),(58278,1,51),(0x245d19,1,53),(0x1751d6,1,57),(0x4e3f3,1,59),(6423,2,2),(13570,2,3),(12357,2,4),(14198,2,5),(13461,2,6),(13779,2,7),(12911,2,8),(13167,2,9),(13256,2,10),(12822,2,11),(13231,2,12),(6794,3,3),(11845,3,4),(13318,3,5),(13321,3,6),(13357,3,7),(13328,3,8),(13322,3,9),(13310,3,10),(13330,3,11),(13313,3,12),(0xab95c,3,13),(86572,3,30),(79238,3,32),(0x21acc,3,33),(51965,3,40),(0x29d07a,3,44),(0x21d140,3,45),(7599,3,55),(7314,4,4),(12120,4,5),(12690,4,6),(12393,4,7),(13073,4,8),(12935,4,9),(12837,4,10),(13099,4,11),(12849,4,12),(6010,5,5),(12891,5,6),(12551,5,7),(13548,5,8),(13291,5,9),(13117,5,10),(13649,5,11),(13197,5,12),(6514,6,6),(13000,6,7),(13155,6,8),(13051,6,9),(13065,6,10),(13179,6,11),(13076,6,12),(6376,7,7),(13319,7,8),(13180,7,9),(13090,7,10),(13388,7,11),(13122,7,12),(6447,8,8),(12938,8,9),(13015,8,10),(12812,8,11),(13005,8,12),(6486,9,9),(13055,9,10),(12934,9,11),(13050,9,12),(6512,10,10),(13012,10,11),(13058,10,12),(6378,11,11),(13010,11,12),(6515,12,12),(65878,12,43),(8331,13,43),(0x6c66c,13,56),(0x308cc,16,16),(0x1cc7b,16,24),(0x27c2d,16,25),(22271,16,43),(0x55ecd,16,45),(0x4aa21,18,36),(17279,20,43),(90584,22,51),(17594,23,43),(80997,24,25),(0x41afd,24,36),(0x49aa8,24,45),(0xaa1b0,24,56),(5689,25,43),(0x97f47,25,55),(86638,25,57),(0x117571,29,36),(194,29,43),(0x1caf9,30,56),(42465,31,36),(0x4ad15,32,56),(0x70a03,33,36),(10558,33,51),(0x1acfaa,35,51),(1056,36,40),(24055,36,43),(0x40c39,36,55),(0x2baa73,36,56),(0x553c9,36,58),(424,41,43),(2348,43,43),(50990,43,45),(7101,43,46),(210,43,55),(0x4344b,44,44),(0x162ed5,44,54),(0x10f9fd,44,56),(0x18ba9b,45,51),(0x1ed133,45,54),(0x5842e,45,56),(0x58a0f,47,51),(3277,48,54),(0xd7e5e,51,51),(0xa73a0,51,54),(0xd6fd9,51,56),(0x113af2,51,60),(0x138cf0,54,60),(69073,56,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2d494,![0,0,1,0,0,0,-2,4,1,0,-2,0,-2]),(49336,![2,0,2,0,-2,3,-3,0,-2,3,-3,-4,4]),(289,![29,0,33,0,-24,-40,-6,-21,18,8,2,22,4])]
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
theorem conclusion : AffineWireTree.Solves t2972 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2972

namespace W113Vega13.C08.N2973
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2973
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2973.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x2032a487714751119c2edc,0x1002100111100,[.raw 2 0x1fdf55f 21 0x283c143b14382831012b0818021412115511012f02]⟩,⟨2,0x24535180f13c786782698,0x1100120111100,[.raw 2 0x17df55f 10 0x1350224020b06013302]⟩,⟨2,0x659f9d30dc6a237bcb5d0,0x1120100111100,[.raw 2 0x17df55f 27 0x193c19360a340a2d012b102006160a1106100a0f0a0d4b17013302]⟩,⟨2,0x525fcb379023e62f3bcaa8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012f02]⟩,⟨2,0x79a5f8772a145e02322d4,0x1100100111102,[.raw 2 0x17df55f 27 0xf340f32022b0a24041f04120a1108101e0c0a0b0a032817013302]⟩,⟨2,0x68c4fec9745848321d8d4,0x1001010111210,[.raw 2 0x1f77577 8 0x135020104013a02]⟩,⟨2,0x18c729d132db429dd4ffd0,0x12011000011,[.raw 2 0x3df5ff5 23 0x13302053c053605350534021d021a02180411140b1413]⟩,⟨2,0x329c82dcd7cfe588dadb0,0x1001011210001,[.raw 2 0x1f75dfd 23 0x193a1930192d012b01261e190a180a124b110134020104]⟩,⟨2,0x3667df896fd5a9f064aa14,0x1001010111002,[.raw 2 0x1f7757f 36 0x233c19350f3228300a2d022b0a24021f0a1904120a1046034119013b013a013601330209]⟩,⟨2,0xa14fcae9c764cfa8ad404,0x1002100111000,[.raw 2 0x1fdf57f 23 0x13c02193b19381935372f012b02200c1b021a160e5513]⟩,⟨2,0x361ad708bd8b728cd9ca88,0x120100111100,[.raw 2 0x37df55f 21 0x19351e34012b0c200c1d021a0a10020f3c11012e02]⟩,⟨2,0x3316968492478eef049478,0x110211000111,[.raw 2 0x35f5fd5 27 0xb2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815013c02]⟩,⟨2,0x237916b6fb9bb59f3e228,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x3130479f5fa96943c567ac,0x1021011010011,[.raw 2 0x1f75df5 30 0x7d397d3302932e7d2d0b2b06266e213c1932183c1401a00d05a317013402]⟩,⟨2,0x1d6bb138411016ff2c2cf0,0x1121011010011,[.raw 2 0x1775df5 22 0x12902260a210a1f0a1a0a160a13420d01a511013802]⟩,⟨2,0x2959797fc09d1685ecf228,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x12c96daf48ee19672d3894,0x110100201100,[.raw 2 0x35dff5f 26 0x13402012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0xa9613161e73f489cf86ac,0x110100201110,[.raw 2 0x35dff57 23 0x134020104193a1930192d012b01261e190a180a124b11]⟩,⟨2,0x1b3c03b16dc5e4cc29e7e4,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0xbb4708174413135f95eac,0x1110210000101,[.raw 2 0x15f7fdd 16 0x13601350130022408013c013b013306]⟩,⟨2,0x1abd3e0289797811470e74,0x110121000001,[.raw 2 0x35ddffd 10 0x1300224040135020104]⟩,⟨2,0xbe79da428125e5d989768,0x110011200111,[.raw 2 0x35f5fd5 29 0x492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115013c02]⟩,⟨2,0xd9d8917831caa9bae6164,0x10100201100,[.raw 2 0x3ddff5f 25 0x13802143b2d30012b021e0a1a12190a130a1112100a0d4615]⟩,⟨2,0xab674eca28913e87fa590,0x110101000201,[.raw 2 0x35ddffd 8 0x13a020135020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2973.length) := [(0xde1c355ca21b140173a1e,1,38),(0x98fca19ded97c557221bf0,3,13),(0x342d084470075eb90e8db8,3,40),(0x3c595411b55d6f635c8268,12,33),(0x39179fff27719d9a811850,13,14),(0x214f838c34b3494abdc9cc,13,54),(0x6afe75b06cc1ea416b4808,14,14),(0x1bb94931c1c9ecd1babb04,14,45),(0xbe1e7c65dc653c48fb60,15,43),(0x23e48f125bd2f7b192a050,16,16),(0x2f56f3c733e1406dcaec8,16,17),(0x10e79678c0a5802941b448,16,24),(0x5b987f3567fe48db3ff6a0,16,26),(0x658039bb16a46a1226b940,16,31),(0xdf76839078ba2224f3378,16,43),(0x5d8703da5a9fcbd37240,17,19),(0xca32e5e4b562b551ac83c,17,54),(0x120b64fad70b1820dd114c,17,59),(0x2f8e36e0c518c387b4d518,17,60),(0x5dd8c6a5afba92ecb65e8,18,43),(0xd25515cceb5aaae88651d0,18,59),(0xa2842a3f59fbdc8a0e84c,19,59),(0x684a013c1ca1f634eebe6,20,43),(0x2d268623c60b3032329b60,22,25),(0x87d6e8a19942fb7f5854cc,22,45),(0x7de09449aa94d75edb68,24,24),(0x258312b4b9a885eb291ee8,24,36),(0xfb652754fe36cfdd89f4f8,24,50),(0x69574fe2d94ba80327c8ec,24,56),(0x15c66d615d1e995ec2a088,25,26),(0x5a43d82737a1e5eb3b5a90,25,49),(0x266fc985966d2283bdc228,25,51),(0x75cd1ad774ae5f70a68704,25,60),(0xaa03a39039b93c6c169c20,27,36),(0x1c9cd9c11197fc872b9180,27,48),(0x8adbfd77209f4aac215c54,27,56),(0x3d37c48ad8daf80c709c30,29,57),(0x98cc44f9df7734947c504c,29,59),(0x65e03a89ef9d5a68b2c0,30,31),(0xba7e85b19dd5fab56dba34,30,52),(0xde95392e669c1805043ad4,30,56),(0x141e6b66209354607bdf88,30,58),(0x158f00e12b840c3f4b8f8,31,31),(0xabe90c61452678419b46,32,43),(0x15062d75f7336a8651df4,32,54),(0x6fa3e94754933170faac8,32,59),(0x493d88265255b92e2e080,33,36),(0x3319ddae1ae5da793bf00,33,43),(0xf468c441df0ea9f2071c8,33,57),(0x199b1d00c9bc617dc058be,36,38),(0x18bb6a8e431d04dae7abec,36,42),(0xbaaad2793725a6181856b,38,52),(0x2dad79481b7dd1d36d2c9,38,54),(0xa33c93510e27aa8cbce4a,38,59),(0x4748cfb8d28b0c601509b3,38,60),(0x1950a8476900106a0600e,40,43),(0xa3932110d280002c7e4f4,40,45),(0x3d2364aac33d6ba99b5fc,41,56),(0x99d0ef20308f76b9813ca,42,48),(0xc9b4c7d0324926cf5e0aa,42,51),(0xff51b82e3bf774848db6,43,43),(0x497596d7c6fbc96f7ead,43,45),(0x2ac8d24955c1a57149803,43,54),(0x101ab348b90fc8e1104ef3,43,55),(0x6c55231f0d2a1cf3b5cac,43,56),(0x170211b9cf86c91a9d95b58,48,48),(0x1dc4825255dab5c5179866,50,50),(0x72a9318c1b63f548f164cc,51,51)]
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
theorem conclusion : AffineWireTree.Solves t2973 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2973

namespace W113Vega13.C08.N2974
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2974
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2974.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x428dd,0x110201000011,[.raw 2 0x35fdff5 24 0x13502012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,54336,0x1021011000011,[.raw 2 0x1f75ff5 25 0x12e021e34142d012b0c200a1d021a0a180210020d280b3715]⟩,⟨2,0x42dbf,0x1120100111100,[.raw 2 0x17df55f 25 0x5352d340531372d022b141d02121611160f500c6415013302]⟩,⟨2,0x2b9cf,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,13748,0x1001010111102,[.raw 2 0x1f7755f 28 0x23323730372d052b02260e1f1c1a16180e160e12161101a017013502]⟩,⟨2,51409,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a0229032614210a1f1e1a66180a140a12029813013502]⟩,⟨2,28935,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,45302,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013402]⟩,⟨2,81171,0x1021011010011,[.raw 2 0x1f75df5 23 0x322e192d012b01260a210a1d0a190a180a0d4b13013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2974.length) := [(938,0,0),(2697,0,1),(2241,0,2),(1831,0,3),(1433,0,4),(2374,0,5),(2802,0,6),(2324,0,7),(2234,0,8),(2622,0,9),(2380,0,10),(2370,0,11),(2510,0,12),(0x59040,0,45),(1150,1,1),(2258,1,2),(0x4b271,1,3),(2629,1,4),(1846,1,5),(2100,1,6),(2007,1,7),(1978,1,8),(2033,1,9),(2040,1,10),(0x1dbb93,1,11),(0x4954b6,1,12),(0x4a01d,1,17),(0xa55e3,1,25),(0x989fb,1,36),(0x1c40ea,1,48),(0x6a17cb,1,53),(1474,2,2),(1911,2,3),(1652,2,4),(2222,2,5),(2499,2,6),(1909,2,7),(1923,2,8),(2263,2,9),(2130,2,10),(1991,2,11),(2182,2,12),(0xf0a66,2,45),(1389,3,3),(2258,3,4),(2200,3,5),(0x1f1db2,3,6),(2262,3,7),(2338,3,8),(2097,3,9),(2232,3,10),(0x39f7d1,3,11),(2344,3,12),(0xab58b,3,13),(0x9c23d,3,25),(90369,3,30),(0x90ac2,3,44),(0x4caa4,3,47),(93252,3,53),(928,4,4),(2240,4,5),(2209,4,6),(2767,4,7),(2673,4,8),(2405,4,9),(2612,4,10),(2912,4,11),(2662,4,12),(1028,5,5),(1918,5,6),(2293,5,7),(2155,5,8),(2117,5,9),(2181,5,10),(2044,5,11),(1850,5,12),(1097,6,6),(2042,6,7),(1855,6,8),(2189,6,9),(2040,6,10),(2046,6,11),(1904,6,12),(0xe2b26,6,50),(0xdcb78,6,52),(0x29f147,6,53),(968,7,7),(2207,7,8),(2015,7,9),(2009,7,10),(1931,7,11),(2085,7,12),(1133,8,8),(1991,8,9),(2117,8,10),(2142,8,11),(2132,8,12),(1061,9,9),(1999,9,10),(1865,9,11),(1986,9,12),(36571,9,36),(1025,10,10),(2008,10,11),(2125,10,12),(1259,11,11),(2539,11,12),(0xebe0d,11,13),(0x325c0,11,17),(0x49b4e,11,24),(0x251095,11,36),(0xf3b0e,11,44),(1132,12,12),(0x176a62,12,17),(0x28ecf,12,24),(0xac45a,12,25),(0x93a1a,12,30),(0x140129,12,36),(0x4d150,12,43),(0x25fdb6,12,45),(66418,13,17),(0x3d889,13,24),(15642,13,43),(63464,13,50),(0x331da,14,53),(0x3399e,15,45),(21604,16,43),(0x4545e,16,45),(36580,17,25),(0x832ad,17,36),(11818,18,43),(0x55e69,19,45),(7120,20,45),(0x32e60,22,45),(86347,24,25),(0xc5a6d,24,36),(0x256b8,24,44),(0x1c545,24,45),(0x20c69,24,48),(43802,26,45),(0x705b7,30,52),(34161,31,49),(0x6977d,31,51),(0x2fcbf,31,53),(12432,32,43),(0x754c0,33,45),(0x1cd56,34,36),(29614,35,43),(12968,36,43),(0x14c5e9,36,44),(0x3735ee,36,52),(172,40,43),(647,41,43),(3292,43,43),(84305,43,44),(61475,43,45),(0x2b951,43,53),(0x114e6f,44,44),(14347,44,52),(0x53868,45,49),(0x202305,47,53),(0xd0454,48,49),(0x3c729,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(129,![22,-11,40,-33,-38,4,21,-11,-21,13,-6,-34,-20]),(14437,![2,2,-3,4,-1,0,2,1,-1,1,0,-2,-3]),(340,![16,17,-28,40,-13,-2,23,7,-13,9,-2,-15,-25]),(649,![21,-21,16,10,-22,-40,-35,39,-1,5,20,30,-27]),(675,![24,40,25,7,-1,-22,18,-18,-19,-6,-4,36,26])]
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
theorem conclusion : AffineWireTree.Solves t2974 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2974

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve2974 : AffineWireTree.Solves t2974 goal := N2974.conclusion
theorem solve2973 : AffineWireTree.Solves t2973 goal := N2973.conclusion
theorem solve2972 : AffineWireTree.Solves t2972 goal := N2972.conclusion
theorem solve2971 : AffineWireTree.Solves t2971 goal := AffineWireTree.combine t2971 l2971 goal solve2972 solve2973
theorem solve2970 : AffineWireTree.Solves t2970 goal := N2970.conclusion
theorem solve2969 : AffineWireTree.Solves t2969 goal := AffineWireTree.combine t2969 l2969 goal solve2970 solve2971
theorem solve2968 : AffineWireTree.Solves t2968 goal := N2968.conclusion
theorem solve2967 : AffineWireTree.Solves t2967 goal := AffineWireTree.combine t2967 l2967 goal solve2968 solve2969
theorem solve2966 : AffineWireTree.Solves t2966 goal := N2966.conclusion
theorem solve2965 : AffineWireTree.Solves t2965 goal := AffineWireTree.combine t2965 l2965 goal solve2966 solve2967
theorem solve2964 : AffineWireTree.Solves t2964 goal := N2964.conclusion
theorem solve2963 : AffineWireTree.Solves t2963 goal := N2963.conclusion
theorem solve2962 : AffineWireTree.Solves t2962 goal := AffineWireTree.combine t2962 l2962 goal solve2963 solve2964
theorem solve2961 : AffineWireTree.Solves t2961 goal := AffineWireTree.combine t2961 l2961 goal solve2962 solve2965
theorem solve2960 : AffineWireTree.Solves t2960 goal := N2960.conclusion
theorem solve2959 : AffineWireTree.Solves t2959 goal := AffineWireTree.combine t2959 l2959 goal solve2960 solve2961
theorem solve2958 : AffineWireTree.Solves t2958 goal := N2958.conclusion
theorem solve2957 : AffineWireTree.Solves t2957 goal := N2957.conclusion
theorem solve2956 : AffineWireTree.Solves t2956 goal := N2956.conclusion
theorem solve2955 : AffineWireTree.Solves t2955 goal := AffineWireTree.combine t2955 l2955 goal solve2956 solve2957
theorem solve2954 : AffineWireTree.Solves t2954 goal := AffineWireTree.combine t2954 l2954 goal solve2955 solve2958
theorem solve2953 : AffineWireTree.Solves t2953 goal := N2953.conclusion
theorem solve2952 : AffineWireTree.Solves t2952 goal := N2952.conclusion
theorem solve2951 : AffineWireTree.Solves t2951 goal := AffineWireTree.combine t2951 l2951 goal solve2952 solve2953
theorem solve2950 : AffineWireTree.Solves t2950 goal := AffineWireTree.combine t2950 l2950 goal solve2951 solve2954
theorem solve2949 : AffineWireTree.Solves t2949 goal := N2949.conclusion
theorem solve2948 : AffineWireTree.Solves t2948 goal := N2948.conclusion
theorem solve2947 : AffineWireTree.Solves t2947 goal := AffineWireTree.combine t2947 l2947 goal solve2948 solve2949
theorem solve2946 : AffineWireTree.Solves t2946 goal := N2946.conclusion
theorem solve2945 : AffineWireTree.Solves t2945 goal := AffineWireTree.combine t2945 l2945 goal solve2946 solve2947
theorem solve2944 : AffineWireTree.Solves t2944 goal := N2944.conclusion
theorem solve2943 : AffineWireTree.Solves t2943 goal := AffineWireTree.combine t2943 l2943 goal solve2944 solve2945
theorem solve2942 : AffineWireTree.Solves t2942 goal := N2942.conclusion
theorem solve2941 : AffineWireTree.Solves t2941 goal := N2941.conclusion
theorem solve2940 : AffineWireTree.Solves t2940 goal := AffineWireTree.combine t2940 l2940 goal solve2941 solve2942
theorem solve2939 : AffineWireTree.Solves t2939 goal := AffineWireTree.combine t2939 l2939 goal solve2940 solve2943
theorem solve2938 : AffineWireTree.Solves t2938 goal := AffineWireTree.combine t2938 l2938 goal solve2939 solve2950
theorem solve2937 : AffineWireTree.Solves t2937 goal := N2937.conclusion
theorem solve2936 : AffineWireTree.Solves t2936 goal := N2936.conclusion
theorem solve2935 : AffineWireTree.Solves t2935 goal := AffineWireTree.combine t2935 l2935 goal solve2936 solve2937
theorem solve2934 : AffineWireTree.Solves t2934 goal := AffineWireTree.combine t2934 l2934 goal solve2935 solve2938
theorem solve2933 : AffineWireTree.Solves t2933 goal := N2933.conclusion
theorem solve2932 : AffineWireTree.Solves t2932 goal := N2932.conclusion
theorem solve2931 : AffineWireTree.Solves t2931 goal := AffineWireTree.combine t2931 l2931 goal solve2932 solve2933
theorem solve2930 : AffineWireTree.Solves t2930 goal := N2930.conclusion
theorem solve2929 : AffineWireTree.Solves t2929 goal := AffineWireTree.combine t2929 l2929 goal solve2930 solve2931
theorem solve2928 : AffineWireTree.Solves t2928 goal := N2928.conclusion
theorem solve2927 : AffineWireTree.Solves t2927 goal := AffineWireTree.combine t2927 l2927 goal solve2928 solve2929
theorem solve2926 : AffineWireTree.Solves t2926 goal := AffineWireTree.combine t2926 l2926 goal solve2927 solve2934
theorem solve2925 : AffineWireTree.Solves t2925 goal := AffineWireTree.combine t2925 l2925 goal solve2926 solve2959
theorem solve2924 : AffineWireTree.Solves t2924 goal := AffineWireTree.combine t2924 l2924 goal solve2925 solve2974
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
    have v1213 : Valid t1213 x := by
      refine push_valid 38 t1212 ⟨l1212, false⟩ x v1212 ?_
      change 0 ≤ evalLinear l1212 x
      rw [e1212]
      exact hpos 5294 (by decide)
    have e1213 : evalLinear l1213 x = signedMass w 2364 := eval_mask w 2364 l1213 (by decide +kernel)
    have v2139 : Valid t2139 x := by
      refine push_valid 38 t1213 ⟨negLinear l1213, true⟩ x v1213 ?_
      change 0 < evalLinear (negLinear l1213) x
      rw [evalLinear_neg, e1213]
      exact neg_pos.mpr (hneg 2364 (by decide))
    have e2139 : evalLinear l2139 x = signedMass w 4412 := eval_mask w 4412 l2139 (by decide +kernel)
    have v2383 : Valid t2383 x := by
      refine push_valid 38 t2139 ⟨negLinear l2139, true⟩ x v2139 ?_
      change 0 < evalLinear (negLinear l2139) x
      rw [evalLinear_neg, e2139]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e2383 : evalLinear l2383 x = signedMass w 4414 := eval_mask w 4414 l2383 (by decide +kernel)
    have v2787 : Valid t2787 x := by
      refine push_valid 38 t2383 ⟨negLinear l2383, true⟩ x v2383 ?_
      change 0 < evalLinear (negLinear l2383) x
      rw [evalLinear_neg, e2383]
      exact neg_pos.mpr (hneg 4414 (by decide))
    have e2787 : evalLinear l2787 x = signedMass w 5767 := eval_mask w 5767 l2787 (by decide +kernel)
    have v2788 : Valid t2788 x := by
      refine push_valid 38 t2787 ⟨l2787, false⟩ x v2787 ?_
      change 0 ≤ evalLinear l2787 x
      rw [e2787]
      exact hpos 5767 (by decide)
    have e2788 : evalLinear l2788 x = signedMass w 4775 := eval_mask w 4775 l2788 (by decide +kernel)
    have v2789 : Valid t2789 x := by
      refine push_valid 38 t2788 ⟨l2788, false⟩ x v2788 ?_
      change 0 ≤ evalLinear l2788 x
      rw [e2788]
      exact hpos 4775 (by decide)
    have e2789 : evalLinear l2789 x = signedMass w 1731 := eval_mask w 1731 l2789 (by decide +kernel)
    have v2790 : Valid t2790 x := by
      refine push_valid 38 t2789 ⟨l2789, false⟩ x v2789 ?_
      change 0 ≤ evalLinear l2789 x
      rw [e2789]
      exact hpos 1731 (by decide)
    have e2790 : evalLinear l2790 x = signedMass w 4819 := eval_mask w 4819 l2790 (by decide +kernel)
    have v2924 : Valid t2924 x := by
      refine push_valid 38 t2790 ⟨negLinear l2790, true⟩ x v2790 ?_
      change 0 < evalLinear (negLinear l2790) x
      rw [evalLinear_neg, e2790]
      exact neg_pos.mpr (hneg 4819 (by decide))
    exact solve2924 x (fun j => hw.nonneg _) (weights_mass w hw) v2924
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1.H3 := W113Vega13.PhysicalCase.solution
