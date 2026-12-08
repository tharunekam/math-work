import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
def t1 := AffineClosure.positive t0 l0
def l1 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t2 := AffineClosure.positive t1 l1
def l2 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t3 := AffineClosure.positive t2 l2
def l3 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,-1]
def t4 := AffineClosure.positive t3 l3
def l4 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t5 := AffineClosure.positive t4 l4
def l5 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t185 := AffineClosure.negative t5 l5
def l185 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t483 := AffineClosure.negative t185 l185
def l483 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t484 := AffineClosure.positive t483 l483
def l484 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,1]
def t704 := AffineClosure.negative t484 l484
def l704 : Linear 13 := ![1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1,1]
def t705 := AffineClosure.positive t704 l704
def l705 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t706 := AffineClosure.positive t705 l705
def l706 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t707 := AffineClosure.positive t706 l706
def l707 : Linear 13 := ![1,1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1]
def t708 := AffineClosure.positive t707 l707
def l708 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t709 := AffineClosure.positive t708 l708
def t710 := AffineClosure.negative t708 l708
def l710 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,-1,1,1]
def t711 := AffineClosure.positive t710 l710
def l711 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t712 := AffineClosure.positive t711 l711
def t713 := AffineClosure.negative t711 l711
def l713 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t714 := AffineClosure.positive t713 l713
def t715 := AffineClosure.negative t713 l713
def t716 := AffineClosure.negative t710 l710
def t717 := AffineClosure.negative t707 l707
def l717 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t718 := AffineClosure.positive t717 l717
def l718 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t719 := AffineClosure.positive t718 l718
def t720 := AffineClosure.negative t718 l718
def l720 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t721 := AffineClosure.positive t720 l720
def l721 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t722 := AffineClosure.positive t721 l721
def t723 := AffineClosure.negative t721 l721
def t724 := AffineClosure.negative t720 l720
def l724 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t725 := AffineClosure.positive t724 l724
def t726 := AffineClosure.negative t724 l724
def t727 := AffineClosure.negative t717 l717
def l727 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t728 := AffineClosure.positive t727 l727
def l728 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t729 := AffineClosure.positive t728 l728
def t730 := AffineClosure.negative t728 l728
def l730 : Linear 13 := ![1,1,1,1,1,-1,-1,1,-1,-1,1,-1,1]
def t731 := AffineClosure.positive t730 l730
def l731 : Linear 13 := ![-1,1,1,1,-1,1,1,1,-1,1,-1,-1,1]
def t732 := AffineClosure.positive t731 l731
def t733 := AffineClosure.negative t731 l731
def l733 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t734 := AffineClosure.positive t733 l733
def t735 := AffineClosure.negative t733 l733
def t736 := AffineClosure.negative t730 l730
def t737 := AffineClosure.negative t727 l727
def t738 := AffineClosure.negative t706 l706
def l738 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,1,-1,-1]
def t739 := AffineClosure.positive t738 l738
def l739 : Linear 13 := ![-1,1,1,1,-1,1,-1,-1,-1,1,1,-1,1]
def t740 := AffineClosure.positive t739 l739
def l740 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t741 := AffineClosure.positive t740 l740
def t742 := AffineClosure.negative t740 l740
def t743 := AffineClosure.negative t739 l739
def l743 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t744 := AffineClosure.positive t743 l743
def t745 := AffineClosure.negative t743 l743
def l745 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t746 := AffineClosure.positive t745 l745
def l746 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t747 := AffineClosure.positive t746 l746
def l747 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,-1]
def t748 := AffineClosure.positive t747 l747
def l748 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t749 := AffineClosure.positive t748 l748
def l749 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t750 := AffineClosure.positive t749 l749
def t751 := AffineClosure.negative t749 l749
def t752 := AffineClosure.negative t748 l748
def t753 := AffineClosure.negative t747 l747
def t754 := AffineClosure.negative t746 l746
def l754 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t755 := AffineClosure.positive t754 l754
def l755 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t756 := AffineClosure.positive t755 l755
def t757 := AffineClosure.negative t755 l755
def t758 := AffineClosure.negative t754 l754
def t759 := AffineClosure.negative t745 l745
def t760 := AffineClosure.negative t738 l738
def l760 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t761 := AffineClosure.positive t760 l760
def l761 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t762 := AffineClosure.positive t761 l761
def l762 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t763 := AffineClosure.positive t762 l762
def l763 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t764 := AffineClosure.positive t763 l763
def l764 : Linear 13 := ![-1,-1,-1,1,1,-1,1,1,1,-1,1,1,-1]
def t765 := AffineClosure.positive t764 l764
def l765 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,-1,-1,-1,1]
def t766 := AffineClosure.positive t765 l765
def l766 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t767 := AffineClosure.positive t766 l766
def t768 := AffineClosure.negative t766 l766
def t769 := AffineClosure.negative t765 l765
def t770 := AffineClosure.negative t764 l764
def l770 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t771 := AffineClosure.positive t770 l770
def t772 := AffineClosure.negative t770 l770
def t773 := AffineClosure.negative t763 l763
def t774 := AffineClosure.negative t762 l762
def t775 := AffineClosure.negative t761 l761
def t776 := AffineClosure.negative t760 l760
def l776 : Linear 13 := ![-1,-1,1,1,1,1,1,1,-1,1,-1,-1,1]
def t777 := AffineClosure.positive t776 l776
def t778 := AffineClosure.negative t776 l776
def l778 : Linear 13 := ![-1,1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t779 := AffineClosure.positive t778 l778
def t780 := AffineClosure.negative t778 l778
end W113Vega13.C00

namespace W113Vega13.C00.N709
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t709
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t709.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1c85f,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12f02013802090206020308]⟩,⟨2,0x3180d,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201380209020606]⟩,⟨2,85090,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b0201340206020106]⟩,⟨2,92750,0x1001010111002,[.raw 2 0x1f7757f 10 0x1310203040137020604]⟩,⟨2,0x2b0ae,0x1001010110002,[.raw 2 0x1f775ff 10 0x1310201370206020306]⟩,⟨2,24755,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x12f02090401380206020306]⟩,⟨2,19062,0x110121000110,[.raw 2 0x35ddfd7 10 0x1360206040131020304]⟩,⟨2,52914,0x110121001110,[.raw 2 0x35ddf57 10 0x1360206020306013102]⟩,⟨2,0x18707,0x110010000112,[.raw 2 0x35f7fd7 8 0x138020132020604]⟩,⟨2,7630,0x210010000111,[.raw 2 0x3df7fd5 8 0x138020130020c04]⟩,⟨2,0x1abb9,0x1210010000111,[.raw 2 0x1df7fd5 8 0x138020c04013002]⟩,⟨2,6140,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1310201360206020306]⟩,⟨2,6160,0x1001020111001,[.raw 2 0x1f7f57d 10 0x1310203040136020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t709.length) := [(6767,0,0),(13611,0,1),(13599,0,2),(13823,0,3),(13924,0,4),(13748,0,5),(13876,0,6),(13770,0,7),(14006,0,8),(13751,0,9),(13836,0,10),(13339,0,11),(13797,0,12),(6911,1,1),(13892,1,2),(13737,1,3),(13943,1,4),(13797,1,5),(13441,1,6),(13035,1,7),(13409,1,8),(13760,1,9),(13353,1,10),(14344,1,11),(13972,1,12),(6949,2,2),(13675,2,3),(14121,2,4),(13553,2,5),(13753,2,6),(13167,2,7),(13402,2,8),(13595,2,9),(13731,2,10),(14026,2,11),(14241,2,12),(6822,3,3),(13737,3,4),(13683,3,5),(13731,3,6),(13714,3,7),(13688,3,8),(13687,3,9),(13723,3,10),(13726,3,11),(13690,3,12),(0xde4ae,3,16),(0xe3e23,3,28),(0xa9d22,3,37),(71885,3,41),(0xaf6c1,3,53),(6587,4,4),(13659,4,5),(13372,4,6),(13614,4,7),(12961,4,8),(14009,4,9),(13290,4,10),(14643,4,11),(14035,4,12),(6714,5,5),(14174,5,6),(14311,5,7),(14013,5,8),(13514,5,9),(14385,5,10),(12886,5,11),(13800,5,12),(6569,6,6),(13608,6,7),(13624,6,8),(13941,6,9),(12958,6,10),(14363,6,11),(12987,6,12),(0x64f7e,6,13),(0xa5438,6,25),(0x523ee,6,29),(0x32cb4,6,39),(0xe0fe3,6,52),(0x3433b5,6,54),(0xf8c57,6,56),(7124,7,7),(14701,7,8),(13763,7,9),(13428,7,10),(13043,7,11),(12245,7,12),(7084,8,8),(13834,8,9),(13696,8,10),(13207,8,11),(12683,8,12),(6775,9,9),(14026,9,10),(13341,9,11),(13844,9,12),(0x30868,9,29),(0x2889bf,9,36),(0x2a93b,9,39),(0x2389de,9,52),(0x96515,9,55),(6329,10,10),(14615,10,11),(12698,10,12),(6784,11,11),(15517,11,12),(7124,12,12),(0x6d967,12,25),(0xfafcc,13,35),(0x5a364,13,36),(0xaac19,13,44),(0x33830,13,52),(0x56c2c,13,53),(0x897f7,13,55),(0x2512d,18,46),(0x564e9,24,35),(29398,24,36),(14339,24,39),(0x8a128,24,53),(0x56235,24,55),(9096,25,29),(0x60589,25,35),(0x5a625,25,36),(4973,25,39),(20673,25,44),(0xbeb39,25,52),(0x75c08,25,53),(0x23b2f,25,55),(0x218a2,29,29),(0x92424,29,48),(0x2ba0f,32,53),(37233,35,38),(6835,35,40),(0x6cd65,35,44),(0x8d64e,35,46),(0x156c65,35,47),(0x12329e,35,48),(0x4a19e,35,49),(0x183e06,35,53),(0x64022,35,54),(0xa85d2,36,46),(26274,38,52),(2998,38,53),(12628,39,46),(37148,39,48),(2971,39,54),(0x1aec4,39,56),(0x6a10c,44,46),(0x61e53,44,48),(0x30b13,44,54),(0x73abd,46,47),(20519,46,48),(0x65d55,46,51),(0xf4a16,46,52),(0x98a96,46,53),(0x4690c,46,55),(0xe57aa,47,48),(0xbe32a,47,54),(0x3d446,48,52),(0x29215,48,55),(0x3b563,52,54),(0x171b1c,52,56),(0xc49b0,53,56),(0x15f044,54,55),(0x67cbf,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1167,![4,-16,-16,0,-16,12,3,34,29,2,4,-31,-40]),(521,![8,-11,3,0,-16,22,-29,-11,-7,12,-40,37,-32]),(2236,![10,13,12,0,-40,-9,0,28,-20,6,9,8,8])]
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
theorem conclusion : AffineWireTree.Solves t709 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N709

namespace W113Vega13.C00.N712
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t712
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t712.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,69336,0x1000100110200,[.raw 2 0x1fdf5ff 8 0x12f02013a020904]⟩,⟨2,0x2d728,0x1000200111100,[.raw 2 0x1fff55f 23 0x12c020538053605340533021f041d0219020e0a030a13]⟩,⟨2,0x2158f,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b0201340206020106]⟩,⟨2,61387,0x1001100110200,[.raw 2 0x1f5f5ff 8 0x12f020904013a02]⟩,⟨2,0x3a4ac,0x1001010110002,[.raw 2 0x1f775ff 10 0x13102013a0138013706]⟩,⟨2,90519,0x1001010111002,[.raw 2 0x1f7757f 10 0x1310203040137020604]⟩,⟨2,73246,0x110101201110,[.raw 2 0x35ddf57 14 0x13a02380137013602230a013102]⟩,⟨2,25204,0x110021001111,[.raw 2 0x35fdf55 10 0x13a0201380136013106]⟩,⟨2,97945,0x110011001211,[.raw 2 0x35f5f75 8 0x13a02012f020904]⟩,⟨2,20855,0x1010010200111,[.raw 2 0x1df7fd5 12 0x13a0134012f020108013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t712.length) := [(27210,0,0),(54180,0,1),(54274,0,2),(54262,0,3),(54036,0,4),(54144,0,5),(53830,0,6),(53821,0,7),(53902,0,8),(54397,0,9),(53675,0,10),(54481,0,11),(53975,0,12),(27455,1,1),(54946,1,2),(53548,1,3),(53494,1,4),(53930,1,5),(53978,1,6),(53793,1,7),(54354,1,8),(54673,1,9),(53435,1,10),(54113,1,11),(53837,1,12),(0x5eb77,1,54),(27560,2,2),(53890,2,3),(53415,2,4),(54088,2,5),(53913,2,6),(53592,2,7),(54209,2,8),(54948,2,9),(53006,2,10),(54164,2,11),(53868,2,12),(0xaf14a,2,54),(27781,3,3),(54291,3,4),(54624,3,5),(54525,3,6),(53902,3,7),(53727,3,8),(54422,3,9),(53590,3,10),(53830,3,11),(54576,3,12),(0x16103c,3,13),(0x347f4,3,25),(0x6151e,3,32),(0x191013,3,43),(0xbe7aa,3,46),(0x2afc12,3,47),(0xb9bd7,3,49),(0x481d24,3,58),(27293,4,4),(54131,4,5),(54100,4,6),(54450,4,7),(53960,4,8),(53501,4,9),(54885,4,10),(54287,4,11),(54216,4,12),(27183,5,5),(54045,5,6),(53991,5,7),(53951,5,8),(54274,5,9),(53837,5,10),(54171,5,11),(54223,5,12),(27741,6,6),(54506,6,7),(54284,6,8),(53783,6,9),(54649,6,10),(53069,6,11),(54670,6,12),(0x26471,6,29),(0x1b51b3,6,54),(27290,7,7),(54249,7,8),(53507,7,9),(54971,7,10),(53799,7,11),(54288,7,12),(27171,8,8),(54017,8,9),(54354,8,10),(53918,8,11),(54101,8,12),(27493,9,9),(52926,9,10),(54346,9,11),(53955,9,12),(0x4403a,9,29),(0x50da2,9,35),(54652,9,39),(0x18cff7,9,52),(0x165da0,9,54),(0x2af25,9,57),(27884,10,10),(53676,10,11),(54337,10,12),(27375,11,11),(53723,11,12),(27200,12,12),(31526,13,25),(10194,13,29),(0x12c422,13,35),(22096,13,36),(0x1a5b5,13,52),(0x47e62,13,53),(0xd9297,13,55),(0xf8890,13,56),(0x2e47d,13,57),(1325,14,39),(47292,14,57),(16052,22,25),(0x30c55,24,29),(12141,24,39),(0x9c495,24,52),(0x93ce8,24,53),(0xab9aa,24,57),(0x1d104,25,25),(69667,25,29),(57387,25,35),(0x3c31f,25,46),(0x79ae4,25,52),(0x1d130,25,53),(0x3a65f,25,54),(853,26,39),(0x1e663,26,52),(99028,29,29),(0x20856,29,32),(58192,29,46),(11974,29,48),(31359,29,54),(0x2dcad,29,58),(90815,35,35),(92227,35,39),(0x249e02,35,47),(0x9108b,35,48),(0x16f1f8,35,49),(0x81c59,35,53),(0x9525e,35,54),(0x14dcf1,35,56),(5583,39,43),(195,39,46),(55127,39,58),(0x322f2,43,48),(93939,43,56),(0x3ce7b,43,57),(34950,46,48),(0x175a59,46,52),(0xe9215,46,53),(0xcbd7d,46,54),(0xc3c67,46,56),(0x9dbad,46,57),(72199,48,48),(0x6066e,48,53),(0x199c7f,52,58),(72164,53,58),(0x89d1a,54,55),(0x2a5dd,54,58),(0x24175,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1f79e,![1,-2,-2,0,-2,1,0,4,2,2,-1,-2,-4]),(443,![11,21,29,0,-19,3,-19,-21,-3,29,-40,13,-10]),(1112,![10,-20,-18,2,21,7,-40,-4,-12,-5,0,29,-10]),(1543,![6,-15,-6,40,5,13,13,-6,-11,8,-14,-8,13])]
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
theorem conclusion : AffineWireTree.Solves t712 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N712

namespace W113Vega13.C00.N714
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t714
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t714.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x369b49990c27e7ad9315354,0x1001010110002,[.raw 2 0x1f775ff 10 0x1310201370206020306]⟩,⟨2,0x9b3eef9ac53e294a8a58b4,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b0201340206020106]⟩,⟨2,0xfe165e9bde6655a6418da4,0x1001010111200,[.raw 2 0x1f7757f 8 0x13b020137020604]⟩,⟨2,0x348de790d4716cbdd85e50,0x1000200110100,[.raw 2 0x1fff5df 23 0x12f020538053605340533021f041d0219020e1e030a13]⟩,⟨2,0x18998cab56c74abf43a0b7c,0x1001200110000,[.raw 2 0x1f7f5ff 22 0x13a02012a01290128012701261421461f141a01af11]⟩,⟨2,0xc85edac4c7cec8518e6620,0x1000100210100,[.raw 2 0x1fdfddf 34 0x12f02053b323432331e30022701be23221f2a1d14190c16020e0e0d01dc0301871b]⟩,⟨2,0x58e75974f6dbcfb5613864,0x110101000112,[.raw 2 0x35ddfd7 10 0x1370206040131020304]⟩,⟨2,0x289b5ec463b829441f0e8,0x110101001112,[.raw 2 0x35ddf57 10 0x1370206020306013102]⟩,⟨2,0x23a969339d157a5af88504,0x110101200110,[.raw 2 0x35ddfd7 16 0x13801370136022302060a0131020304]⟩,⟨2,0x77a2a728ccd24a0f4ad048,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1310201360206020306]⟩,⟨2,0x99415050d8727671fc0c70,0x1001100210000,[.raw 2 0x1f5fdff 23 0x13a02012a022802982314212e1f141e141a0a0e01a511]⟩,⟨2,0x14605ea7e75eb813fd8414,0x1001201111000,[.raw 2 0x1f7d57f 24 0x1380269375036502d01290a1f0a1b0a1a20190a0f01d213]⟩,⟨2,0x2a1d92536fa22a9da119c,0x110100200110,[.raw 2 0x35dffd7 16 0x1380137013602230801310206020306]⟩,⟨2,0x2d60abafe81e689ab7a6e0,0x110211000111,[.raw 2 0x35f5fd5 30 0xa371936232f192d022a06210e202a1f0e1b18190e0d019b17013a020304]⟩,⟨2,0x10552e760de8399bc4ed50,0x1011010200011,[.raw 2 0x1d77ff5 10 0x134020104012b020604]⟩,⟨2,0x3599646f07795f0379bb68,0x110011200111,[.raw 2 0x35f5fd5 23 0x53705330a230220021f02190215020d0a11013a020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t714.length) := [(0xa3ba3cf933847db3492190,3,38),(0xb88132771891df831d7b08,3,41),(0xf02a7fdd6e96a7cfe20640,6,39),(0x896fd3a7ce99600f6fd78,13,13),(0x97ba472baea5932eb89c70,13,14),(0xa7c6f1b66bbfca05525f28,13,17),(0x38d41d08467c9225816008,13,18),(0x1bedfe33ce5f19d3f6b4698,13,22),(0x167e137c0999f30fda94300,13,29),(0x29f12a0594cfc961ea19b80,13,33),(0x61de167f0cfaa555c019080,13,35),(0x3502b0ac319de51b92bfe4,13,53),(0xc377d4fbcf52a3bada3b1c,13,56),(0x3b720dd737e5973c4639674,13,57),(0x5969abca24d54b26886360,14,47),(0x23e2ed6fa28876fec6aa08,14,57),(0xe8457f3cfd05402e459c68,15,35),(0xdc44bfcddcaa681708254,17,57),(0x3b0d720876cdb4d50c8ce5e,18,59),(0x11229097a04185600fcbb06,19,59),(0x775495c07ed2748b408d78,20,35),(0xb0a61c4d0ffcbb59ba96cc,21,54),(0x153345dd099b6c9db50cefc,22,46),(0x421e52953f3f6272249bfe0,22,59),(0x7afbd926d8bbb05e198844,23,52),(0xfb37a88ec9e8e0ec45b100,24,29),(0x40c5cd8f4945a50a282f5c0,24,35),(0x3ca7d40cea8931cab6fd0c,24,52),(0xcf3079deffb6ac42572c10,25,25),(0xfc37d8a3ea027fb246b598,25,29),(0x9bddd3cb0db3622f25e6d8,25,31),(0x2449ce346c0314a232fe78,25,39),(0x1bdaac5151ca19b7ce12e4,25,40),(0x39fcfe640188e17dbe3edc8,25,52),(0x10360925bc7213762d4b0,26,29),(0x860430aea7140ef1bdfd1f0,26,35),(0x4677a5d6f8caaa481bad3de,26,58),(0x28778ce7309ef7065ac8ec,27,52),(0x1da6deb6e35c30951f1e658,28,54),(0xc73cbf4e8d10471be83994,28,58),(0x39cab19f4e1914f17ed638,29,29),(0xbdc7c985f1297cb03a5a8,29,32),(0x1dd3afd5e7e11cd16a5854,29,38),(0xfab49cc9b644167db5fd8,29,40),(0xee71f11074404da454fffc,29,43),(0x33220d3576f4bea20df8bf8,31,31),(0x2a864afb68111b6a3e9a0e0,31,52),(0x7624fcb39dea90af1159b8,32,33),(0x31401327dcdab85f87ac,32,39),(0x20f593c365699962d719e78,32,56),(0x2130f148d571ea4ef24a48,33,33),(0x230c36623ab39d1c5d59c64,33,53),(0x803d2adb923e48a2351c5c,33,56),(0x1d9b9cc139167b2fead46c4,33,57),(0xbef8d6a2fdf5df5e49fd28,35,38),(0x11db69bf543949bfaaa2c40,35,41),(0x57c79c2c404ade5773924c,38,52),(0x3971b56c535c5b94f44dc4,38,57),(0x60b2ace4463bed7b875359,38,58),(0x439375ac8d5c4b71de022,39,47),(0x413519da121132c44aef8c,39,49),(0x7acbffe1e68ae6feaf18d6,39,54),(0x7af513f731867d8f8145bc,39,59),(0x2fa946dc8d2c55b101ac4,40,46),(0xe2cdb08ce70db5a4e7a12,40,52),(0x430c8866bf553400f86a6,40,56),(0x6af43d5c7014ada2633c24,41,58),(0x3d191aeff5f714e2cc2d2a,42,54),(0x1879acfdddb22287b769f4,42,58),(0xa4cc4400472babe7a063cc,43,57),(0x127baf86eb76d0c5fb7e00a,47,57),(0x3bb5dd66e73562948f872b6,51,51),(0x8e23b4e1ea1a662662c968,52,52),(0x242f7a4790face28def7762,52,54),(0x1f258755360c82e73b79951,53,59),(0x16c7f2ba48f3201d80cb7d4,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t714 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N714

namespace W113Vega13.C00.N715
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t715
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t715.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x5ce67e0ddbb8,0x1001010110002,[.raw 2 0x1f775ff 10 0x1310201370206020306]⟩,⟨2,0xa3e233bb3f8c,0x100100211100,[.raw 2 0x37dfd5f 34 0x12b0202de3b643801c8347d2e06280e272820281f01e619018c1664155a0d079d19]⟩,⟨2,0x1bfa8129ad28,0x100101211100,[.raw 2 0x37ddd5f 26 0x12b0206043c3b3c363c35783401293c2318192e160c0d01eb13]⟩,⟨2,0x86f00b9b2ea4,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0xdc2dd2e0696,0x1001010110102,[.raw 2 0x1f775df 10 0x131020204013b020304]⟩,⟨2,0xd7b50f6bb58,0x1001210110000,[.raw 2 0x1f775ff 14 0x138013601310601370206020306]⟩,⟨2,0x17d0abfde90a,0x1001210111000,[.raw 2 0x1f7757f 14 0x138013601310203080137020604]⟩,⟨2,0x27bd22a097dc,0x110211000111,[.raw 2 0x35f5fd5 30 0xa371936232f192d022a06210e202a1f0e1b18190e0d019b17013a020304]⟩,⟨2,0x19ac9376179e,0x110101000112,[.raw 2 0x35ddfd7 10 0x1370206040131020304]⟩,⟨2,0x2c648ce3e688,0x110101001112,[.raw 2 0x35ddf57 10 0x1370206020306013102]⟩,⟨2,0x169c6cd045f4,0x10100211100,[.raw 2 0x3ddfd5f 21 0x12e02053b05390533053004190216020e020d0a11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t715.length) := [(0x23b3eb1756a2,2,39),(0xe791b9675c04,3,13),(0x18cb022b8c454,3,14),(0x481fea9ef972c,3,15),(0x2019311d371cc,3,26),(0x2fccf66f77eb8,3,33),(0x58655fb734ba,3,38),(0x43bd5451c5610,3,49),(0x24e54960248c,6,31),(0x1bfa8129ad28,6,39),(0x640dc919ff6a,6,59),(0x988b4db68fe8,9,13),(0x4722c66e85c4,13,13),(0x686d7d8789bc,13,17),(0x102ca474b710,13,22),(0x2c283c1be800,13,26),(0x1ebfe47bb6d0,13,28),(0xc37354ccd90,13,29),(0x1891db7d58a7c,13,35),(0x8e6c0e2e4f56,13,43),(0x3711018e93f8,13,46),(0x402571fec5d2,13,48),(0x211f8e8822e78,13,58),(0xad8be64e4a8,14,16),(0x4729377e1330,14,31),(0x27168f088e24,14,36),(0x4900949e5ae,14,39),(0x402dc986c6a8,14,44),(0x6956853eaac2,14,51),(0x17ef4925a10c0,14,52),(0x18b854490f92e,14,54),(0x19fe35de115f4,14,57),(0x2f780d53a278,21,25),(0x36f1b7d8e56c,22,25),(0x3c1c7f9b95c4,22,46),(0x1dcbd47dbba8,24,25),(0x1dc9752f2104,24,39),(0x262a9bc3810a6,24,52),(0xf7d4d94f58b6,24,57),(0x12a787d294b6a,24,58),(0xef4be730476,24,59),(0x1aeba7b64af4,25,25),(0xae1a2eed008,25,39),(0x1f109849ade6,25,44),(0x19bed6f22b290,25,52),(0xaefc5e15e758,25,56),(0xb0b332d4d000,26,35),(0xd8c44105aad0,26,44),(0x9fa146d8cb1a,26,54),(0x1ca6968ac654,31,31),(0x875d05c62cfa,32,44),(0x13bcc1086952,32,54),(0x51673b3f7dd6,32,57),(0x113f179259f16,32,58),(0xd63deda55742,32,59),(0x3f025e1d4d6,33,39),(0xf7d4d94f58b6,33,44),(0x238f02545fd8,33,54),(0x4fe515ed9c4e,33,58),(0x8a65f8420b74,33,59),(0xafdb7faf3006,35,46),(0x11daee2e05e8e,35,54),(0x298d726b1eac,39,46),(0x1fe8786ae2451,43,43),(0xf04968956256,43,48),(0x13df2e54d9515,43,57),(0x31264eed157b9,43,58),(0x4da97cb832bf,44,46),(0x478340dced45d,46,52),(0x6963e158d591,46,54),(0x397360c551095,46,59),(0x13dab03f412b1,51,51)]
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
theorem conclusion : AffineWireTree.Solves t715 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N715

namespace W113Vega13.C00.N716
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t716
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t716.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4c58e001edf57737f3201e,0x1000100120100,[.raw 2 0x1fdf7df 27 0x12f0214390f330530052b0a230221041d0216020e0a0d46032317]⟩,⟨2,0x3ab4948e897e5713359d4e,0x1001010110002,[.raw 2 0x1f775ff 10 0x1310201370206020306]⟩,⟨2,0xa925be340f1a046d27036,0x1001010111002,[.raw 2 0x1f7757f 10 0x1310203040137020604]⟩,⟨2,0x4027a70a414a6ebd2143e8,0x100100121100,[.raw 2 0x37df75f 8 0x12b020139020c04]⟩,⟨2,0xb7a7e4f82a1056e88ed26,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b020f3905381437193401270a24142302210a19140c1e061e032819]⟩,⟨2,0x19caf66a5730db8cdaa40a,0x1000200110100,[.raw 2 0x1fff5df 23 0x12f020538053605340533021f041d0219020e1e030a13]⟩,⟨2,0x2d1bd2df8c8b2a2e6ba68c,0x110210000111,[.raw 2 0x35f7fd5 22 0x69375036503101292a1f0a1b0a1a0a0f01d211013802]⟩,⟨2,0x172183e067315bc4641d38,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1310201360206020306]⟩,⟨2,0xe8b25ea0a05d3e16f09d2,0x110101001112,[.raw 2 0x35ddf57 10 0x1370206020306013102]⟩,⟨2,0x9a2ba1c9fcda41a1e83dc,0x110101200110,[.raw 2 0x35ddfd7 16 0x13801370136022302060a0131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t716.length) := [(0xa9b611e5938c3964991aa,2,39),(0x1006c94cb60168bf27cebd4,3,13),(0x22bb1fc2003d8f2d1cdb80,3,15),(0x27483d6847b50b3bfc0fa0,3,16),(0xf1db702ec0987d3cb2be0,3,26),(0x32e1c2b1e37fc7ffc3c0d6,3,40),(0x433dedfdc5726189e3c58,3,41),(0x6778018fc25c333bbac5e,6,39),(0x3b6cb3b96689d2d5e4282c,13,13),(0xa50d78e0103b2c289a78,13,29),(0x1291f829f00b11e2d74c8dc,13,35),(0x1bd83ccd4848e8c024670a,13,53),(0xc257b737d99e6d523f20,14,18),(0x9c21e43c28f4cd3bd31d6,14,39),(0x5cdc1753bade4f06acca0a,14,44),(0xa1e9076fce83644d3bd318,14,55),(0x2d71e7abf88aafedb54b60,15,35),(0x1fd2a39dd179e658991ff2,15,52),(0x7712fb448163b2e2b5ded6,15,55),(0x4f5ca0a65374cf7bfc3e1e,17,47),(0x1221cd3d2d45ba36c2d2d2,18,54),(0xc42a75435691a728d3b65c,20,35),(0x38aeb0d4c4f9fe5232a5ce,20,55),(0x1dc151074917f956b43696,21,51),(0xa105162e07b82757e4ee8,22,36),(0x18ba66430ea4b267fa48a0,22,51),(0x1e85d7e7ab012718e6088a,22,53),(0x28d30c155234c8d7f656fa,23,54),(0x9eacd4a7911f51eea53760,24,35),(0xd8dd0c3ef542d9badfc78,24,48),(0x59f8ce033da005f3865628,24,51),(0x3a4bb6175bb887e735fdbe,24,52),(0xbd66bac8ed295b829a957e,24,55),(0x173122748182f72511e16c,24,56),(0x9818bb80dbd437cc51af6c,25,52),(0xa3e6e6c1abf2c5c57d638,25,54),(0x438294580685ec5ffcb158,25,57),(0x36fbb82bf9fdbcd0649c18,26,53),(0x2056925ca8bac06e61c14e,26,55),(0x310258432e3e7058dc8530,26,56),(0x4eee02929186f2236bf094,27,51),(0x456bac9ebfa4244c39df5c,29,29),(0x1b609ae1df70b8edf2bab8,29,57),(0x107686904e251b47b46a9a,30,53),(0x389bfb86242643d6a06d96,30,57),(0x14bef0863670d707fb1808,31,51),(0xecb748e5ac2440ffe3f6a,31,52),(0x2e547aacab17789fb3f9aa,31,54),(0x6723b5f4b692ef52b6360c,31,55),(0x3c9ca3b66f277accb81c9c,31,57),(0x9bf78a838695ca927560,32,39),(0x30b3fc8de8cf3b571856,32,47),(0x3a5c179168a29c76f8da24,32,53),(0x37589e8342ba4d7348fa,33,39),(0x153f238887e5a2e39d8278,33,53),(0x664f224982defc17de58a,33,55),(0x1f49137144e98f2ffc272,35,38),(0xa79cc81be65138fe5c610,35,41),(0x19dcabe41a8a4a430f53b2,35,44),(0x220466fe300f279871f7b42,35,47),(0x2cda5fb165086054be830e2,36,57),(0x8e3d074ba08749ea62046,38,52),(0xd614b9eba7962267896d6,38,55),(0x24568547876f23e8ce1496,38,56),(0x689955c99ab99cd249d8,39,39),(0x625a28837ce05ff53839a,39,43),(0x18ac7e7af12df76ec0c437,39,44),(0xf0b036e96e7b90a3ae445,39,51),(0x19c86c8f96020368d2b3d3,39,57),(0x32cc0605f45c7f2afe425,40,54),(0x19f7eb38e964f0be40dc5,41,52),(0x1fae8ed0b21c095aa03bb,42,55),(0x8c431f56894e8edd699ef0,43,44),(0x24327a8b9fb931b5b68d79,46,52),(0xb2e98ba78dca09d7589423,47,47),(0x2512bfb6ca820840dad8e,47,52),(0xee0e379e116bb072d944e2,51,57),(0x1e18c322e2de6efff8689cb,52,57),(0x32ae544363f1658dd04d80,53,53),(0xe66c3854c2793a99a8942d,53,57),(0x1e739b6b4316a8d03f258,54,56),(0x7709b20519cfa51a545c96,56,57)]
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
theorem conclusion : AffineWireTree.Solves t716 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N716

namespace W113Vega13.C00.N719
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t719
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t719.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x936ecfad6c8a7a6d1424,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c02053805370536053305310a230221041d040d0f13]⟩,⟨2,0xacccbd57ae25d2418a68,0x1001010200110,[.raw 2 0x1f77fd7 25 0x1390205370534052d1424142302210220041d02120a030f15]⟩,⟨2,0x35c1c23cc1da533bd536,0x1000100110200,[.raw 2 0x1fdf5ff 8 0x12f020138020b04]⟩,⟨2,0x11d501a7bde6fb05ba88,0x1000100120100,[.raw 2 0x1fdf7df 25 0x12f02053805370536053305310a230221041d040d1e030f15]⟩,⟨2,0x32940d6f17d35e42d330,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1310201360206020306]⟩,⟨2,0x355f9e6e059eda7f8e0e,0x1001020111001,[.raw 2 0x1f7f57d 10 0x1310203040136020604]⟩,⟨2,0x953404402d2b704d0ea,0x110121000110,[.raw 2 0x35ddfd7 10 0x1360206040131020304]⟩,⟨2,0x4d576db852f0489515e,0x110121001110,[.raw 2 0x35ddf57 10 0x1360206020306013102]⟩,⟨2,0x56931b5ccc4e344a668,0x110210000110,[.raw 2 0x35f7fd7 8 0x136020132020604]⟩,⟨2,0x29d54b68697ded79b13e,0x110120001110,[.raw 2 0x35dff57 10 0x1360203040131020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t719.length) := [(0xd37afa0979ad69de4850,3,13),(0xabffe6d2ee3de5a52a4,3,17),(0xcdc65dc8d38031a6a294,3,26),(0x7adb28dae7a3d5a123da,3,38),(0x3c34f4c04ad3bc33b5250,12,14),(0x189108df678a0abcb668,12,33),(0x2cf723b99b0883e5338d4,12,43),(0x2af5ead9bd0ec55a041c,13,13),(0x1cbe6c09dfacefc65bea8,13,35),(0x2dfeebb5643e5c804324,13,44),(0xf2bfb0bdcef43b829e96,13,52),(0x12f82f081b72544a10c66,13,53),(0x24b55c24dc0c465c7b80,14,31),(0x1f6c1c0402d3f6ac213d4,14,35),(0x20a8b7c12a625d60d45a8,14,36),(0x16787606d85f67aa06e,14,39),(0x1152ef67aaec3f7c8a3a,16,54),(0x5a6448fcb505af17d07c,18,32),(0x1c742fa4c14923432b4a,18,43),(0x6003829398f85c124fdc,18,45),(0x15bf0a2f1597e31fba1e,18,46),(0x4eb9f34796b477385cb0,18,55),(0x371323b276dee8d31edc,18,56),(0x56cd7ae0a392564004dc,19,54),(0xea15ef03db70dbaca10,23,29),(0x55bb60a66f7d3eb84a50,23,52),(0xbcd35a7ee127e6a511a4,24,35),(0x1a826812257a8a56f1cc4,24,36),(0xb5c1cfb7f457c0d0bb1c,24,52),(0x45085fa3b29f766bd398,25,47),(0x41d52e79f011d672a8d4,25,55),(0xaf087ddd9f61f405b06e,26,44),(0x825b1b423c90e571dc78,29,29),(0x80caf42be8b3ac2cdea,29,39),(0x82e033a77211f307e5c,29,40),(0xae995438e19da2733e0c,29,45),(0xa303dbb3710fde764d6a,29,51),(0x4f1df9291f509930e98e,29,52),(0x3c2e9c8ad03640da8ba2,29,53),(0x3baf685933fe2c3eb678,29,54),(0x123ea23f5d78935d14dd6,29,55),(0x56c3c297e2756cebf062,31,51),(0x5ea40731c12df6cf0d7a,31,52),(0x5765e68986bad268b1e,32,39),(0x14f44c79c6e7b95415b72,32,47),(0x95144b5a6a8d1ff4f0e,32,51),(0x117e80dbf8acf8c1f7dae,32,52),(0xef3df31620c5d43aabfa,33,44),(0x5c630a3d58cb39a9736,33,47),(0x1ae8aa630a2f82e95508,33,52),(0x1de570d589c0a62832f2,35,38),(0x20a9a09b3a295a2a6dc2,35,39),(0x298b070d03707c87506d2,35,44),(0x1626acb91f78329d4501a,35,45),(0x1199852157f927cdb0ef4,35,55),(0x410e547f13b5992bdeca,36,38),(0x492ec13ac300f83c7fd16,36,43),(0x718122e688ccd378a2920,36,56),(0x6e22437b90e0b9aa53,39,39),(0x8deb981ae9b76c29ccc,39,43),(0xdfb7a1d3372565a0888,39,51),(0x6e635a49910a166d8db,39,54),(0x1a740deabdf39a9a8021,39,56),(0x183f6c8e7d1f4f20cba8,40,43),(0x5e7e24c910cd66512b1,40,52),(0xdec1018a62693979811,40,55),(0x143c31187587bc6e6b2a3,43,44),(0x8cb1af689ce103e437a2,43,53),(0x76b008b6e312392291a5,45,52),(0x431c7845b3890da05d4f,46,51),(0xc982063bbc50cc4981c3,46,52),(0x5d4facd64bdd01bd72a2,47,47),(0xa3fcdf2b96048cfe20e,49,49),(0x88b43e96b73d6d804372,49,52),(0x751468f63971fce3a67b,49,53),(0x1248634f9031f9c5d672a,51,54),(0x3b9df7f63b02ee4f0e45,51,56),(0x51485c0392a00771eae3,52,55),(0x2e2365982e2d555d1c09,52,56),(0x2e8e492cfb7ecbbfb8447,53,57),(0x521da6e25b0e338cceff,55,55),(0xf77f612ca441349e1ce9,57,57)]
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
theorem conclusion : AffineWireTree.Solves t719 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N719

namespace W113Vega13.C00.N722
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t722
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t722.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x20e67fce4c655c64992ed6,0x1001020101110,[.raw 2 0x1f7f757 31 0x13b024b39053814372d360a340f330f31142f0220021d041b0e19080e371b]⟩,⟨2,0x7acc24eac6bdef42eac8,0x1001010201110,[.raw 2 0x1f77f57 29 0x13b023c3919341933232f012a0129462306210a20041f0e1d0a195519]⟩,⟨2,0x21313c3fefe32998748054,0x1001010101210,[.raw 2 0x1f77777 29 0x13b021e390f3805360a3305311e2f052b0a230220061d02190a0e1e19]⟩,⟨2,0x13d8ffcc371e4353b794d4,0x1001010120110,[.raw 2 0x1f777d7 37 0x2f73b01a038019136463102b12f232e01c32b03266e233a1d021a4819720d03c21b013902]⟩,⟨2,0x822baded9fba9eac2fd4e,0x1000100110200,[.raw 2 0x1fdf5ff 8 0x12f020138020b04]⟩,⟨2,0x230173a6fcb739969652e6,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c020f3805360a330531052b0a230220061d02190a0e1e15]⟩,⟨2,0x872b715fbb24d0becdb32,0x110101021001,[.raw 2 0x35ddf7d 37 0x1390202f73b01a038019136463102b12f232e01c32b03266e233a1d021a4819720d03c21b]⟩,⟨2,0x34308273ef8e5090c91b54,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c020539143805370a360f330531052e0a2b14230a1d0419100d2d19]⟩,⟨2,0xc99840360a53c2245b778,0x100100211100,[.raw 2 0x37dfd5f 31 0x12b02233a193905380535463401270a23021f0c1e0c1d241908160c157d1b]⟩,⟨2,0xa6729ffa9a0313d0a3d88,0x1000100210100,[.raw 2 0x1fdfddf 32 0x12f027d3b3234193319300428012702de23461f461d0a190a0d01960301c819]⟩,⟨2,0x16c42ced05805b672528c,0x110101210001,[.raw 2 0x35dddfd 29 0x3c3919341933232f012a0129462306210a20041f0e1d0a195519013b02]⟩,⟨2,0x2b344edd90117a8a2b3606,0x1001020110001,[.raw 2 0x1f7f5fd 21 0x131020a3a05380f37143605300221061f021e2311]⟩,⟨2,0xf890f3c6647a4d8559d4a,0x110121000110,[.raw 2 0x35ddfd7 10 0x1360206040131020304]⟩,⟨2,0x8944fd1fc98181f12149c,0x110121001110,[.raw 2 0x35ddf57 21 0xa3a05380f37143605300221061f021e2311013102]⟩,⟨2,0x5718d7161714d71464c30,0x2110101001110,[.raw 2 0x35ddf57 6 0x13a02013102]⟩,⟨2,0x27c13e2f1a44afe8ee222,0x100110201100,[.raw 2 0x37d7f5f 31 0x13302143a0539053805370f34052e1e2c3223121d0a1904160415040d2d1b]⟩,⟨2,0x6a87765d57e0cdb719a16,0x110210000110,[.raw 2 0x35f7fd7 8 0x136020132020604]⟩,⟨2,0x2ba77d3e2fb6e595bf176,0x110120001110,[.raw 2 0x35dff57 10 0x1360203040131020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t722.length) := [(0x1593ad0397fb58bcfebe14,13,13),(0x1678e7576a990e24696f78,13,35),(0x51ca8ed1af0ec00a34dc94,13,53),(0x3d4d716a66c07a5bec5992,13,59),(0x1cda35b8359e92ed815310,14,16),(0x11007503ae6d9c23f9fffc,14,18),(0xfd15d27bfb17d23825fdc,14,22),(0x3127094dcb3541f8b7a2dc,14,25),(0xa2435dd635b34f4c23214,14,31),(0x9172cc2c6343846e912544,14,35),(0xfcf3e48c49f1f5fe3d14f8,14,58),(0x192905e38da7388cc0c5fe,14,59),(0x21d3933e944d5ca5828778,16,43),(0x3801e36ba33371985d0ac,16,59),(0xebd5657dd31c644fe0358,18,32),(0x108ca72869e6ee859537de,18,43),(0x5f59e96095d3ffdd29208,18,46),(0x330bbbc85e3a8b5ea02310,19,47),(0x2cd2a340c8097446123fe4,19,54),(0x198549d06213e1c16abe3c,19,55),(0xdf5bb33265281b3c8741e,22,49),(0x1da5b585ad49617e934e5c,23,29),(0x7038f6f267a7ce2f8a91f8,24,35),(0x28596cf5ab4775abfd7924,25,29),(0x107a41ea5c115747da7d10,25,32),(0x38c03c8ae5233a7146088,25,38),(0x1346f65b0710f448fe27f2,25,47),(0x1942f8066f52d2827a13b0,25,55),(0x1df9c35e06b89c3af61c28,25,56),(0x9dc64db9c5b7b273cb56a6,26,44),(0x1c74943028f7a46cd2fe3e,26,47),(0x25b981c8717a929a979612,26,49),(0x2e1b9b13c0e5097b2c5844,26,52),(0x73bb11f954539e1a503396,27,51),(0x14c496af6d336b10f5d238,27,52),(0x33c96f49ac13a6ffc5db84,29,29),(0x46e9e789b277093f046c0,29,31),(0xb00fc7072631f8ddeb616,29,39),(0x975665937ba859786aa9a,29,51),(0x28cd3a7c7b8344f1e095c0,29,52),(0x83e2755db3a915e8701c2,29,54),(0x4551123b580fb8e95d7968,30,47),(0x339c0d53cdb0087f56a50,31,56),(0x105b949fb5fae8e6d3cb68,32,36),(0x7404380e35b9f47250b670,32,47),(0xd03e289a34f98a0cfaba4,32,52),(0xb38d3be8badd527f548f7e,32,58),(0x3ac1f58b894a0e4c00e32,33,45),(0xe8ee67a4d00d5d746be48,33,49),(0x5812907b17af21cdbd9efe,33,51),(0x4529ab8474a4df91dff7f4,33,52),(0x8414b0090d2589e3939f08,33,57),(0x7c35ed2cc0fc47966bec8,35,38),(0x54ee76c4a247dfbb96472,35,39),(0x2527971c5022a660a8fbe0,35,40),(0x12137bcaf37479125d2e06,36,38),(0x28755ef18e6f5a77d2937f2,36,56),(0xf27962b875c1e93471d57,38,51),(0x177bb20e2e623f765d2570,38,52),(0x104dd528baf9016abff9e8,38,53),(0xc9e7f92c3ac8fd9807912,38,57),(0x2be76a91cf203f4f1e25c,38,58),(0x6bde11cae157e7a1da1a2,39,47),(0x14f5bb1403826acb6cfaaf,39,51),(0x915dfe6b52bf7f1c087e4,39,55),(0x1656700a493ee9f078a26b,39,56),(0xb98cc70da75d7f3dba0bb,40,57),(0x1b222db092d5ffbec95d5,41,54),(0xb2f09761b64838ef3004,42,47),(0x422ba21c1c761c6e27a30,42,54),(0x3c6bd329ef91f0b46356a,42,56),(0x6c74fe8a9a42cc22c437c3,43,58),(0xa2145551133ee4c6fae16e,52,56),(0x386e4a4a19a057549b0d16,53,54)]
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
theorem conclusion : AffineWireTree.Solves t722 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N722

namespace W113Vega13.C00.N723
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t723
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t723.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x311a9970335e3220,0x1001210101110,[.raw 2 0x1f77757 25 0x53a0f3805361935053414330a2f02190217060e1915013b02]⟩,⟨2,0x5bcaa45349495914,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c020f3805360a330531052b0a230220061d02190a0e1e15]⟩,⟨2,0x70c14f583609eb7c,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c020539143805370a360f330531052e0a2b14230a1d0419100d2d19]⟩,⟨2,0x18c5b1bfbc1045e0,0x110121000110,[.raw 2 0x35ddfd7 10 0x1360206040131020304]⟩,⟨2,0x294298c4ae56eb4c,0x110121001110,[.raw 2 0x35ddf57 21 0xa3a05380f37143605300221061f021e2311013102]⟩,⟨2,0x37eaf73619dae968,0x1001020110001,[.raw 2 0x1f7f5fd 21 0x131020a3a05380f37143605300221061f021e2311]⟩,⟨2,0xdc131d1ca589128,0x1001201111001,[.raw 2 0x1f7d57d 8 0x132020604013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t723.length) := [(0x30512277491b2ee8,1,14),(0x2cb14077648b4b098,3,13),(0x96fe6d3aac526798,3,15),(0x4042194a6ced5948,3,16),(0x60bb1f05b3631548,3,18),(0xef0ea769628f0d10,3,26),(0xb36586504aa9670,3,45),(0x6ea362b67205d8c0,3,49),(0x3367082a9594b0d0,6,39),(0xf399b9c701a319ba,6,56),(0x14f7ce6e880097bb8,9,51),(0x93c339680d192c00,9,53),(0x1e404e7b0acd89580,13,35),(0x39010c8bd098a948,13,52),(0xa25db36cf694510,14,14),(0x21f58e2f9b4223f0,14,22),(0x95f0a6983cde50b0,14,47),(0x66256458c5d4ae8c,14,49),(0xcad8f5769bf2c730,14,51),(0x676c986c699b7f0c,14,52),(0x1ecd06df8c3f102c8,14,53),(0x172bbe9d1353c3910,14,58),(0x66224a90c231e04,16,35),(0x10a0295e3ea25922c,17,35),(0x19381e73bab1a664,17,47),(0x7c484a863712493c,19,35),(0x780b774f73fc5edc,20,35),(0x587322878ef27d68,22,35),(0x8cdcd70002a884f8,24,35),(0x95ba8ccab5211530,24,53),(0xd2289fe74fa281a0,25,54),(0x1a25ce33bedb45c0,25,55),(0x60ceae464be683f8,26,44),(0x54fe4282e2ac7aec,26,52),(0x67aef098ce6c1ac8,29,29),(0xa44d1da35be9344,29,39),(0x360362a644df1b60,29,47),(0x116191835398219bc,29,51),(0x5acc38595b19b5a4,29,53),(0x97b8fa36cfd63818,29,56),(0x96c088fbd8e1f4ec,32,58),(0x4194349fe52937e,35,38),(0x10d99c656f458e14,35,39),(0x4da5820be82f1b6,35,40),(0xcbace34c317c130,35,47),(0xa984f0abcb218cc,35,52),(0x2591d234a88808496,35,53),(0x2b6be45a26ee150,36,39),(0x22ce28a386608de0c,36,43),(0x351924f5c90ca2cb8,36,46),(0x23889e6d3ffda3148,36,48),(0x2811b4d9df7e7078,36,55),(0x66a5ebde66e8d504,36,56),(0x23e4d4230e26404,38,51),(0xab7f24cacac6126,38,52),(0x25e1fe4a6af01314,39,51),(0xeb6f1b00c9999ef,39,56),(0x4fd26d76d82d0e1e4,43,44),(0x291a7c324e7452ddc,43,51),(0x26199dd42bb70891e,43,52),(0x15f98a9636fdb997e,43,53),(0x119de904e04f3d64a,43,58),(0x1a6d31548eacdb90,44,44),(0x15bd9f74e53e78a18,46,52),(0x16fda4692319e54a8,46,53),(0xc33e2b91bebeec7c,46,59),(0x2a02d32180e1900a,47,55),(0x1bf280807076db98e,47,56),(0x7afa48428468bb48,48,51),(0x1ed727104f079307,48,56),(0x2328105c1ae45e720,48,59),(0x128f898f18f4ef66,49,49),(0x1f3c8e0ae7e0baac9,50,56),(0x1d2a258e11bd957c6,51,54),(0x3ecd3e90d3e13420c,51,56),(0x10d43345ec2c6d166,52,54),(0x9d161f6c2cbc45ce,52,55),(0x12a04ee45e4e0a5b8,52,56),(0x17a1b52ca463cea48,53,53),(0x15f77da95a113dcf8,53,54),(0x2ab4000d3c82b58c4,53,55),(0x12de39e7bf13f86d0,54,58),(0xdac3fc64a415453d,56,56),(0x18193be0dac87e64e,56,58),(0x4f84bacb4ae1cf4,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t723 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N723

namespace W113Vega13.C00.N725
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t725
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t725.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x6d05daa9a93960bb9b49c,0x1000100110200,[.raw 2 0x1fdf5ff 8 0x12f020138020b04]⟩,⟨2,0x9a3d159510e31d81a2fac,0x1000200110100,[.raw 2 0x1fff5df 21 0x12f020537053505340533041f041d020e0a030a11]⟩,⟨2,0x34fff45d1a1898aa6853c,0x1000100120100,[.raw 2 0x1fdf7df 19 0x12f02053a0538052b021e021d060d1e030f0f]⟩,⟨2,0x2982b19eab66a465ec424,0x1000100210100,[.raw 2 0x1fdfddf 31 0x12f02373b143a05340533012714230a1f0c1d02191616080e080d1e03321b]⟩,⟨2,0x957a9ac6c871708429108,0x100101211000,[.raw 2 0x37ddd7f 29 0x13b02373a37366e2f072a16201a1d1a1a0188161a15040f2c0d039517]⟩,⟨2,0x1d84af01bfd2c7b34b360,0x100101121000,[.raw 2 0x37dd77f 21 0x13b02053a053805360f2c021d0216020e040d0a11]⟩,⟨2,0x4b0c4f7ff5bd32cc42f08,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1310201360206020306]⟩,⟨2,0x2a32f3a91af6759d54448,0x1001020111001,[.raw 2 0x1f7f57d 10 0x1310203040136020604]⟩,⟨2,0x21edf9a17a7c84760d88,0x110121000110,[.raw 2 0x35ddfd7 10 0x1360206040131020304]⟩,⟨2,0x30aa355ab54b062b2c8c,0x1011010020111,[.raw 2 0x1d77fd5 21 0x53a053805360f2c021d0216020e040d0a11013b02]⟩,⟨2,0xea2790522ba4a6c412b8,0x1011010200111,[.raw 2 0x1d77fd5 29 0x373a37366e2f072a16201a1d1a1a0188161a15040f2c0d039517013b02]⟩,⟨2,0x2bc57372495c61b3240a4,0x110120000110,[.raw 2 0x35dffd7 27 0x136020a390a38193705310f2d0a2c0a230a1902160612020e2d17]⟩,⟨2,0x14ca47ba8e7ee1df32f78,0x110120001110,[.raw 2 0x35dff57 31 0x1360203040f3a0f390f37053405330f2f02200a190417021502120a0e3219]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t725.length) := [(0x1506ca4867c970d88711f0,12,13),(0x45d16e1f13294e4dc7430,12,32),(0x236ca3e76074106ab3d20,13,25),(0x23a76220f52d5ba1181a10,13,35),(0xd754dd00e5ce1e3e36fa4,13,52),(0xd61e95ba0b576ca418520,13,53),(0x1368382c1ac34aaca2ca10,13,57),(0x3cc56254c847fef7c4c10,14,14),(0x109481cb5d80e72f69780,14,18),(0xa33a0a92a670b3bbf0b8,14,39),(0x18826aac0f56bde8fb5cbc,14,44),(0x3ddcdd58f0b15a5e7406c,15,53),(0x1427780e93a9524863210,18,54),(0x24e4edb0d4aee594b7340,19,57),(0x94deb1726f0a7dbf46c,20,52),(0x3b6edaf8b768b25a5244,20,56),(0x103ed4abf89c1f388d7208,21,47),(0x18446d608b0e8eac41f92,22,44),(0x5618b5abd79dc5bd431a2,22,52),(0x4be298b2b65118a7d11aa,22,53),(0x15b6a990cee39f0f438912,22,54),(0x3100116a7733aca951c9a,22,56),(0x54e402b58afe1bf690380,23,29),(0x93385cbadcfe03da91838,23,35),(0x1de2bbd89d2c1f011614c,23,54),(0xc217776c5aeb70e35e9a4,23,58),(0x1002eee507d75dabbe1bc,23,59),(0x302a8847350f638c00a24,25,47),(0x723ca7b2a60fa845e9e38,25,55),(0x516ffaca4f668bc8d8654,26,44),(0x1587c7a8f95c1c30410ec4,26,52),(0x22713d2f8baf56ce0a827c,26,53),(0x780b1c88c1044cde70044,26,57),(0x9b60fcf36008e8d3ace60,29,29),(0x2f0e1dc216c7708478308,29,31),(0x1d9d46e540c6d03e27a26,29,39),(0x2678dfb875948cbdee04,29,42),(0xb8d52d5f141fa20166020,29,51),(0x15371326f16142c51c3578,29,58),(0x1e6d75810a0828b238e4,29,59),(0x2906976834184c25658dc,30,53),(0x7b741e7abce598b5e116c,31,43),(0x9fc4eb9d55a201df892d0,31,48),(0xbf5b03cda1a96d3f9f450,31,54),(0x1b7a63dec46b10ee09d024,31,56),(0x105b79c3740e1da1dbfe40,31,58),(0x2c5b9aedd42da63216478,31,59),(0x19c84761a8ab7ce29434d0,32,36),(0x4a2dd6244b2b946e87154,32,44),(0x15f25586dced1f8c1191d0,32,53),(0x9fc4eb9d55a201df892d0,33,57),(0x16b9413b85a12f0039236,35,39),(0x94130e74332434107b00,38,47),(0x14b73e0b9b5894d8ac8fc,38,52),(0x2a1bdb4a6918cf3955c3a,38,59),(0x6ee23c99c628939e3e15,39,43),(0x171c26ba37a248fc2e0d,39,47),(0x2aaf1d3548a2bcedff719,39,51),(0x22037a098d5d6ac0ef60a,39,56),(0x12aa713b0f1ff98e4d88f,39,59),(0x52d1c3cde70485275728,40,47),(0x57287332e8369495236e,40,54),(0x253e25ea4cc085653870,41,53),(0x17fe66a1d8e6b7537a2e0,41,54),(0x17d92732dfc685f18b674,42,44),(0xbaacd5f970ce70ae8b34,42,54),(0x200f4c05a5bfa94327b46,42,56),(0x133ab276892e630d2dbff6,43,45),(0x5c7f17194139b3f065466,43,50),(0x4a03f3a94156421cbcfb2,43,57),(0xb4364be65d68f1c93dcb8,45,51),(0xc19deeeec350d3da55d02,46,50),(0x323ae88e113e866f46266a,46,52),(0x19d3055094787cad5f39f2,46,53),(0xa68339de25e62b2667ab2,50,54),(0x7249e27b3f28c45f87b9a,50,56),(0x33d0414d801e66fa484c9c,52,56),(0x9e8b08b81ca2afd46e25c,53,58),(0x6c4262c083acd2dd14462,56,56)]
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
theorem conclusion : AffineWireTree.Solves t725 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N725

namespace W113Vega13.C00.N726
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t726
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t726.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xb4594452b209cfc8dd5778e6,0x1021010100110,[.raw 2 0x1f777d7 34 0x28e3b233a3c3764362d3505345a2f502e0a2702f223161d10190c0d02e31b013902]⟩,⟨2,0x69c27c981bee4f634be91f26,0x1000100121100,[.raw 2 0x1fdf75f 17 0x12c02053a0538052b021e021d060d0f0d]⟩,⟨2,0x4b99dd634dd56ec698d72c16,0x1000200110100,[.raw 2 0x1fff5df 21 0x12f020537053505340533041f041d020e0a030a11]⟩,⟨2,0x602a5a76f46ce6818758b4e8,0x1000100110200,[.raw 2 0x1fdf5ff 8 0x12f020138020b04]⟩,⟨2,0xc202dd49c1bc003191dcb75c,0x100100111200,[.raw 2 0x37df57f 8 0x12b02013b020604]⟩,⟨2,0xaa2c443ecc163999431d750a,0x102101111000,[.raw 2 0x37dd57f 6 0x13002013b02]⟩,⟨2,0x52f0252cfc41473956ccfba6,0x120101011001,[.raw 2 0x37ddd7d 34 0x13902028e3b233a3c3764362d3505345a2f502e0a2702f223161d10190c0d02e31b]⟩,⟨2,0xe444f2810fc1c8228c93e04c,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1310201360206020306]⟩,⟨2,0x2bf053075776cd43be193f22,0x1010010200111,[.raw 2 0x1df7fd5 10 0x13b0224022306013002]⟩,⟨2,0x54b37441a68ed67561a629fa,0x110121000110,[.raw 2 0x35ddfd7 10 0x1360206040131020304]⟩,⟨2,0x29784a2c887ffe23d4335fa4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13b02013002]⟩,⟨2,0x94369a94cf56cf28f140eec,0x110120000110,[.raw 2 0x35dffd7 27 0x136020a390a38193705310f2d0a2c0a230a1902160612020e2d17]⟩,⟨2,0x2f40700e6254411aaf8d63b4,0x110120001110,[.raw 2 0x35dff57 31 0x1360203040f3a0f390f37053405330f2f02200a190417021502120a0e3219]⟩,⟨2,0x2e5c3dcbf8a914aa1a1ba114,0x110210000110,[.raw 2 0x35f7fd7 8 0x136020132020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t726.length) := [(0xeef590f89a22a69fe8d2da48,3,13),(0x49a51069e3751fdd5ffc8224c,12,14),(0x80e7da515a4a5e399fcd6fc,13,13),(0x374b87dda663798081a1bf0f4,13,35),(0x104dc69457e61166e948a9858,13,53),(0x13a9ecbd4ca126616ed0f66a0,13,57),(0x72279f7bd27221ab853a7264,14,14),(0x59fc9909f6d8495fefe659e,14,39),(0x15c0c93c48d0f55cc9a302da0,15,44),(0x81d71d2a71a6db3541b1a2,16,43),(0x251f310b9a7a368c835fef70,16,59),(0x2eb512f0cf38cd9d24dbb4a0,17,51),(0x199cfa055a4f1d31dc03a12a6,18,55),(0x5e38be51e9c46345fdb27cde,19,44),(0xe972a6baae085a03ab0ade9e,19,54),(0x113a950f7163ef6888066a3b4,19,55),(0x27bf720ca36d66e295fbfbd8c,20,35),(0x124cd6de1f527c62b1c017da,20,47),(0x2f76ead394c018523923b2c52,21,47),(0x9650daf571a47fa2bda8096e,22,53),(0x43ef5aed0345fee4c3574836,22,59),(0x80c37b6685205ac5e544ea50,23,29),(0x2476e2acd25d0212f1585696,23,47),(0x1bf9e8f3f9e6fdfb8738c4e78,24,35),(0x246f3baee2a122f8dfa1d2d4,24,51),(0xb8ce0ba015cdc38f1709674,25,39),(0x6a302b4990df8e22783087b8,25,46),(0x39639df4f7e144e048585b30,25,52),(0xffcf30ab0e11196cde0e95fa,25,55),(0x1c7a3f65f449316c23aa8ab8,25,58),(0x19620f0b93a0ecf8d7afc1214,25,59),(0xc6c52b5246f690bd67d50fdc,26,44),(0x1a02a330674c537f367a02aa4,26,53),(0xeafbcd709f521ca9c468e3da,26,54),(0x94b3aff2548fc083d1a65658,29,29),(0x18dfc020382ee843bcf635e48,29,36),(0x1773011348f00f98edc86962,29,39),(0x1eb647641b07ea682cc0a1ee,29,52),(0x1e38c4e4f60506e16bcc2302,29,53),(0x9c9a74341e08cc631f94066,29,57),(0x11ab6ba181cabc2ec1c5f7764,31,54),(0x205cc372e3ea4dd146c87ff9e,31,56),(0x1cb2f635e12f747ac654f80a0,32,36),(0xdc0b59bc1cf74c4f1526a12,32,57),(0xe1874d350750539062aae48c,33,51),(0xbf465bf22cc31d9da7eea970,33,57),(0x86715f0e7358bd4bcc24dcc,35,39),(0x41d6c82a25a4ac4b9ff9c5dd0,35,55),(0x9d97d6af72dc25f7151d8d1da,35,59),(0x1ec18681ca23bd4d29d37b10,36,38),(0x33bf40c65c1e079582c6a0c62,36,56),(0x69c5353ac590220c8864401,38,47),(0x2b5f4bdc459af6791908b0cd,38,51),(0x3bd084f950407b56e946f349,38,53),(0x3b47807a2c38f4162e985ec,39,39),(0x2df82b1bbc8f70236b5c144a,39,47),(0x28bec0bb8d91e909daff76a0,39,51),(0x5622d1c7da6e4421e3af1852,39,56),(0x62312ae58e01bddfd77d13c,39,58),(0x7f365cd6b11261cd1586542,40,47),(0x4816b0bb6583b72a34a8495e,40,54),(0xdb973396a79de00f69b0911,40,58),(0xd1e26130c6a9d40cef989bc,41,54),(0xe853ccfebfea346784c73396,43,44),(0x3b4f0c53992c2ad58567cbd21,43,53),(0x503e1e687955e87c20b44d6c0,43,57),(0x33d832ddfa3ba6b36cae5859e,46,52),(0x48f7f97e86945046d690cb3f,46,58),(0x41a58e0381d21ef15e9965ca,51,54),(0x2b0252da872ea84a9787656fe,52,55),(0x6e05f55d8dd5791e6c71320d8,52,56),(0x47d786a45582ceee76e9de77,52,58),(0x13e476bb65753c2281535d91b,52,59),(0xc173478a51e53c4053c31eb5,53,58),(0x3aea4b8b2d51623f7919767b,54,58),(0x44d1af79ed01e2ac7460de039,55,57),(0x1e2f2ff8aacc012059ac24ef5,55,58),(0x38f5dafaa05d80f1f02ad568,58,58)]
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
theorem conclusion : AffineWireTree.Solves t726 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N726

namespace W113Vega13.C00.N729
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t729
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t729.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x20594d966e8a989771ee,0x1001010201110,[.raw 2 0x1f77f57 19 0x13a02053805340420021f021d02190a000a0f]⟩,⟨2,0x28a44b6053598ea62300,0x1001010101210,[.raw 2 0x1f77777 8 0x13a020139020004]⟩,⟨2,0x11dd6a36083b83295094,0x1000200110100,[.raw 2 0x1fff5df 30 0x12f0201e13a323864374b34322d04280127781f01821d0a126403029317]⟩,⟨2,0x51a1eefd79d4350e7fa,0x1000200111100,[.raw 2 0x1fff55f 31 0x12c02193a0a380f37143628341e3301271a1f2e1d06190c170a0e020d691b]⟩,⟨2,0x2c0cf4a430a8038423f0,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1310201360206020306]⟩,⟨2,0x2967f774835f5099f7ac,0x1000100210100,[.raw 2 0x1fdfddf 32 0x12f027d3a3234193319300428012702de23461f461d0a190a0d01960301c819]⟩,⟨2,0xc2ef8ecb8bc5c4132fe,0x110101010201,[.raw 2 0x35dddfd 8 0x139020004013a02]⟩,⟨2,0x4b72a0cfede9958c208,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b0201340206020106]⟩,⟨2,0x10760ce907cacb007ac,0x110101020100,[.raw 2 0x35ddfdf 21 0x13902053805360531021d021a0419021628030f11]⟩,⟨2,0x14eb240a2c1ca3da6942,0x110101020110,[.raw 2 0x35ddfd7 10 0x1390201040131020304]⟩,⟨2,0x16ac746e8df110942a34,0x110121000110,[.raw 2 0x35ddfd7 10 0x1360206040131020304]⟩,⟨2,0x7705090d910ab4605e4,0x120101010100,[.raw 2 0x37ddddf 10 0x1390201340203020106]⟩,⟨2,0x65aef6435fd0aefb8ec,0x110210000110,[.raw 2 0x35f7fd7 8 0x136020132020604]⟩,⟨2,0x695ba8eb34179be1060,0x110120000110,[.raw 2 0x35dffd7 8 0x136020137020004]⟩,⟨2,0x49e64f3cc4e5693503c,0x1001201111001,[.raw 2 0x1f7d57d 8 0x132020604013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t729.length) := [(0x160b6274360fbb1a23b0,3,38),(0x25345ecd27681d7b2f00,3,40),(0x63e82e8c02e8e4223fe,3,42),(0x16301045b0066ccb23fc,6,39),(0x14607401445ce4ea9ec,6,40),(0x3236a0a77de08a9ce84,13,25),(0x703df77d102f0fe3cff8,13,35),(0x11add9c19b4e0f70e06,13,44),(0x2c6f702dcc0584ea61f6,13,47),(0x149cca571a2c2b2796f8,13,58),(0x122caf6febfdc5ed23b4,14,14),(0x1d738817101a437bdc8c,14,16),(0x149be6054a5e04351db0,14,22),(0x26b65296d2ca01002da0,14,25),(0x556394c1d2878979dce8,14,33),(0x272c56af7af52dca60,14,39),(0x2b4f1eefe7c4a28290ba,14,53),(0x442948626e5a75689b28,14,56),(0x5c919474c9dc5ac1938,17,31),(0x1a8b95e35d1255355488,17,52),(0x277022fd9d4e3ad00ff6,17,56),(0xa5ef1ee1dedcafbf4cc,18,31),(0x5d0112a565429ed5407e,18,57),(0x1f1fa467984e92f3da,21,39),(0x1126c14c9955e0c98758,23,52),(0x16a6f1d6adc1e3eeaf60,23,55),(0x5834b04b57410d203a4,24,25),(0x7e15df36e9c0600db24,24,29),(0x196a8b391125dcbd8110,24,35),(0x3205202a550315353a7e,24,51),(0x27cea7c98196c843ac5e,24,52),(0x5214cf4cb7c0fdf59418,25,29),(0x12572a4333153f5781c,25,39),(0x70125f42bb062edee982,25,45),(0x851dc49c03ac80ef1602,25,55),(0x6088a43db93f285fcf4e,26,56),(0x3ab931d880149290e86,27,39),(0xfaa3f49f92a519808a2,27,51),(0x431ce82e45925005104c,27,52),(0x2def124bbfb18cf4711c,29,29),(0x708d6b7c065ee4a7834,29,38),(0x4649a4eb38ab9e31142,29,39),(0x9feaaa38bd3752cba8,29,41),(0x5ae2cbe1e9b6393d17a0,29,51),(0x4b8f0250eafa3f3040ce,29,54),(0x5171f62ca19c90f91bcc,30,57),(0x26fd765da13c46acbae0,31,32),(0x403e1ea9d9a754ceb04,31,39),(0x8e2fed58da60fbbb12d8,31,45),(0x81f2b00534ebbf0c486,31,48),(0x1ff3ea1783a7368aa252,31,55),(0x723e85cdb546699fe750,31,57),(0x1e6c840606008237b1b0,32,36),(0x7f112d06e1d0791450b0,32,44),(0x297f59c2daf53b9fdafa,32,52),(0x24c458ca9b2a74418e76,32,56),(0xe4a2ccac54dec8e5d8,33,40),(0x12c62cbd5861618a50ba,33,52),(0x925444833b819b6214a,33,55),(0x12e9347955b26f35c584,33,56),(0x25a58596e2f350f9553e,33,57),(0x14505150c1a456fd7506,35,39),(0xe44b6aa747099e453ae,35,40),(0x1266e4ec406621c33ea5,38,52),(0xfd8d1844fd0c95b5cf2,38,56),(0xae81aeaeeed835f601,39,47),(0x5a0194f35507824b08d,39,51),(0x114dfcc00b32f3a42a20,39,57),(0x176819c6913d4dac3c2d,39,58),(0x2697bc65203f81ccd1,40,57),(0x70a5c2482ae16ccf974,41,57),(0x3e109c46e5cfab7dce3,42,52),(0x27779eda4be04d353d6,42,54),(0x54d22c17943a8cd7b93,45,51),(0x1ab62ce0d148bed2a4d1,51,51),(0xc56d055906d22d7d7b1f,54,58),(0x81d6e535f9e5c25cf5d3,58,58)]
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
theorem conclusion : AffineWireTree.Solves t729 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N729

namespace W113Vega13.C00.N732
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t732
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t732.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x4f6a4,0x1000200110100,[.raw 2 0x1fff5df 21 0x12f020537053505340533041f041d020e0a030a11]⟩,⟨2,0x25970,0x1001210101110,[.raw 2 0x1f77757 10 0x13c0136013206013a02]⟩,⟨2,0x28730,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1310201360206020306]⟩,⟨2,0x21da3,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b0201340206020106]⟩,⟨2,64646,0x110101021100,[.raw 2 0x35ddf5f 23 0x139020304053805360531021d021a041902160a030f11]⟩,⟨2,14579,0x110121000110,[.raw 2 0x35ddfd7 10 0x1360206040131020304]⟩,⟨2,59688,0x110121001110,[.raw 2 0x35ddf57 10 0x1360206020306013102]⟩,⟨2,77497,0x1001200111001,[.raw 2 0x1f7f57d 8 0x132020136020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t732.length) := [(1336,0,0),(2380,0,1),(1394,0,2),(2187,0,3),(2654,0,4),(1870,0,5),(2148,0,6),(1611,0,7),(2338,0,8),(2813,0,9),(2675,0,10),(2525,0,11),(1723,0,12),(584,1,1),(2778,1,2),(2237,1,3),(1712,1,4),(2970,1,5),(2662,1,6),(2103,1,7),(2040,1,8),(1791,1,9),(2539,1,10),(1031,1,11),(2943,1,12),(1268,2,2),(2245,2,3),(1944,2,4),(2234,2,5),(1558,2,6),(3515,2,7),(1906,2,8),(1997,2,9),(1123,2,10),(2637,2,11),(2499,2,12),(1125,3,3),(2149,3,4),(2201,3,5),(2211,3,6),(2220,3,7),(2233,3,8),(2202,3,9),(2248,3,10),(2228,3,11),(2176,3,12),(0x4184c,3,25),(0x21fea7,3,35),(0x359dff,3,44),(0x656d2,3,46),(0x31f5bf,3,47),(0x5c726d,3,51),(0x2a2343,3,55),(0x178a57,3,57),(0x22c481,3,58),(0x28a106,3,59),(1158,4,4),(2383,4,5),(2562,4,6),(1461,4,7),(2269,4,8),(2416,4,9),(2797,4,10),(1719,4,11),(2253,4,12),(1097,5,5),(1954,5,6),(2639,5,7),(1994,5,8),(2504,5,9),(1535,5,10),(2087,5,11),(2379,5,12),(471,6,6),(3607,6,7),(1692,6,8),(2337,6,9),(1183,6,10),(2939,6,11),(2137,6,12),(616,7,7),(2687,7,8),(1844,7,9),(2758,7,10),(1312,7,11),(2610,7,12),(1067,8,8),(2033,8,9),(2081,8,10),(2819,8,11),(1963,8,12),(1185,9,9),(2520,9,10),(1362,9,11),(2439,9,12),(0x1a411f,9,31),(0x114e2e,9,51),(0x3152f7,9,52),(0x190958,9,53),(0xb6d0d,9,56),(996,10,10),(3406,10,11),(1502,10,12),(1291,11,11),(1758,11,12),(1298,12,12),(0xbc95c,12,35),(0xc4897,14,35),(10346,14,39),(27239,14,47),(0xd3a0a,14,53),(0x59835,14,60),(65704,18,54),(0x2d449,18,55),(6417,22,56),(46040,24,60),(0x860db,26,52),(0x3ca23,26,53),(0x4f019,26,56),(6914,29,39),(0x618e6,29,46),(0x50cf3,29,48),(0xa1499,29,51),(0xa3c1a,29,55),(4400,31,39),(0x2c7d7,31,43),(0x45303,31,46),(0x3a894,31,54),(0x2539c,31,57),(7363,33,39),(85531,35,39),(0x102e67,35,45),(0x1aa86f,35,53),(0x5e590,35,54),(0x349ccc,35,55),(0xa02fe,35,56),(0x4cd75,35,58),(48484,39,46),(47133,39,51),(5442,39,54),(4371,39,57),(19904,39,60),(36072,43,52),(0x1341b5,44,52),(0x115e9a,44,56),(31454,44,60),(0x195c12,45,60),(0x2e486,46,52),(0x9910e,46,56),(0xf392c,47,56),(0x13fce4,47,60),(25430,48,55),(0x4aec0,49,53),(0x59080,50,54),(0x553d0,51,51),(20386,51,54),(0x2c986,51,55),(7265,51,57),(0xed098,52,54),(0x10b39c,52,55),(0x1459a0,52,57),(0xc95b0,53,53),(0x1eac2,53,54),(0x150b8c,53,55),(0x89e9c,54,56),(0xf831b,54,60),(0x8daef,55,56),(0x15fb67,55,60),(0x177f7b,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(879,![3,-26,25,0,-17,14,40,-39,14,-12,33,-29,8]),(0x1ee97,![2,-1,3,0,0,-1,-2,-3,-1,1,-1,3,4]),(2339,![18,-40,-6,0,-2,13,-18,21,-14,-17,-1,-10,11]),(1279,![19,14,-22,0,19,12,-2,-11,-13,35,-2,-40,15]),(1513,![40,-19,-36,0,20,-22,-7,-27,10,4,34,28,-33])]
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
theorem conclusion : AffineWireTree.Solves t732 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N732

namespace W113Vega13.C00.N734
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t734
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t734.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x18ca758d7ded6800fb831c,0x1001200111000,[.raw 2 0x1f7f57f 26 0x13d02373c6e393736082a0e217c1f0e1b161a3a190e0f039015]⟩,⟨2,0x10203a2664cb91cc13cb34,0x1000200110100,[.raw 2 0x1fff5df 32 0x12f02323d193705361e3432330127281f2a1d0c1908160c0e080d018203691b]⟩,⟨2,0x14e5f1e3a14f049e5e08e,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b0201340206020106]⟩,⟨2,0x2880dd69d063eec1fe5356,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1310201360206020306]⟩,⟨2,0x142b3f11354ce66fb83820,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13d020f3c0f360533012a5a2302210a20101f041a0c190215060e3c19]⟩,⟨2,0x30e8b8dccc0cdd87087c2,0x1000100120100,[.raw 2 0x1fdf7df 23 0x12f02053c0a3705360a23021f041d021a020e14030a13]⟩,⟨2,0x1932f29cdfdba9d09938e,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c02053c0a3705360a23021f041d021a020e0a11]⟩,⟨2,0xab9036c73900b70fb9d54,0x110101021100,[.raw 2 0x35ddf5f 29 0x139020304053c05380536053505330531021d041a08190416020d1e17]⟩,⟨2,0x14063a10f943fc9a4d35c6,0x120101010100,[.raw 2 0x37ddddf 10 0x1390201340203020106]⟩,⟨2,0x374837126a0ffdc17478c,0x110101020110,[.raw 2 0x35ddfd7 10 0x1390201040131020304]⟩,⟨2,0xdd866e84f7c64d042640,0x110101021110,[.raw 2 0x35ddf57 10 0x1390203020106013102]⟩,⟨2,0xe034c550010522d70f3d6,0x1021010100011,[.raw 2 0x1f777f5 10 0x1340201040139020304]⟩,⟨2,0x3d7329933d9d6c6fa76b0,0x110011020111,[.raw 2 0x35f5fd5 25 0x53c0539053705360a230221021f021a0219020e0a15013d02]⟩,⟨2,0xb3972a212d50304b5e94,0x110121000110,[.raw 2 0x35ddfd7 10 0x1360206040131020304]⟩,⟨2,0x1ead0e15bfe2d7fe1f1ea,0x110121001110,[.raw 2 0x35ddf57 10 0x1360206020306013102]⟩,⟨2,0x205844a9f29de9e140214,0x1001011121110,[.raw 2 0x1f75757 10 0x1370202020106013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t734.length) := [(0x276db19978c993b7be6050,3,16),(0x1b3c7dfc69645b97c54a8,3,40),(0x3e23c0a080c3a99bff932,3,41),(0x39db6d0fd89d14f3084e8,6,39),(0x31aabcba551de38e4244,9,42),(0x7e47f72d0cb37bf74ebd8,13,18),(0x8293ddb49b2d39cc6e560,13,25),(0x25a94741c366cae7067fc8,13,35),(0x70037a75b9dec8038d0e6,13,43),(0x1a6a9eba223dc23cd1822e,13,56),(0xa975c672ffa6041f62d8c,14,14),(0xbd532e06052efc9073d24,14,17),(0x23e27da372e1b942d66038,14,22),(0xdf1da176fce6cb7169538,14,26),(0x14d96db3e9ba32d5f970c,14,29),(0x4237e3e4403f7a115a08,14,32),(0x1748f2dd8b793a79cb4c4,14,33),(0x5cdc47df65ceafe8ca184,17,22),(0x31b3c310a16370ec958c4,17,29),(0x26a5729ff2885ae622c154,17,35),(0x37026cb911a5b02983852,17,53),(0x2f5826092a2267f5c58e3c,17,56),(0xff59c8d1e84b51abad78,17,61),(0x10784af418254d19e1a986,18,59),(0x1872da97dda4e724c3da8a,19,55),(0x9d5944307ac1dee06ee26,20,51),(0xb90d6ddb259c0a891aa4,21,39),(0x8d5fbb7b8a5ebff91308,22,26),(0x914f94d0c62bb638824d4,22,33),(0x10d3277dc54052e4a8758a,23,55),(0x407e800fb6419405a6ee8,24,25),(0x5a9e1545b34aac30d56384,24,35),(0x178d37635542605b1f4f86,24,51),(0xcce976b0c61b44dc90b24,24,52),(0x1c1109b0d1ea2d7a9662b6,25,29),(0x1400c4f500aa345331c40,25,40),(0x12dae76819cdca62a1e824,25,54),(0x88f9b8176f628ef76d560,25,55),(0xbaab65c4fec0a2b513a80,26,26),(0x3942612810b88adf0cc00,26,29),(0xf39fe94dc381d1053e8,26,53),(0x338e59a7658fcb124089e6,26,56),(0x2f39205628cb0eccf6d6e8,26,61),(0x12d596997f997e41531bb4,27,29),(0x28fed36601949b181ca5d4,27,51),(0x16c22a74931034650959c,27,52),(0x41d635a40b2921d909576,27,54),(0xd03bbbd459c9db51915a4,28,54),(0x799d3817a2722fa3201d6,29,29),(0x10b9e86252556c311f40d,29,38),(0x13cac154999aa0a6a59df,29,42),(0x1ef104769144db14d9b75,29,43),(0xe8a997c879845e7962e2b,29,48),(0x1a2a5c90eb26203a5efdec,30,31),(0x1897dc4a223a9c543845f4,31,31),(0x4e9d0b63f74079086d984,31,32),(0xd77995bf7cd3b186da9d8,31,55),(0x9538e67c6d1539d3d4790,33,35),(0x98af09c8f4883ed6b510,33,39),(0x1f14425cbdf09902b1ebe6,33,56),(0x3940b84a87e0ac50407040,33,60),(0x51c60983499b05e9ee5a2,35,38),(0x16a2cdb8aa77a83e6ec3c6,35,39),(0xba9f2056ef2524e420546,35,41),(0x115aa1e41eb93457c7b1e,35,42),(0x6932f3e15001ea6cb3f50,38,60),(0x504bebbfd251bab9d9bea,38,61),(0x2dcc4c5adc95559aa62a,39,39),(0x1b52749386b8d6d3bcd0e,39,44),(0x2049657b83cfebcc6c740,39,46),(0x182930d9ce7febcfd460c,39,47),(0x2d54e3bf8c384d199a0a6,41,55),(0x99874a649a06e27d99059,42,54),(0x34b6f4377a4f81fbda9b3,42,55),(0x86dd784b08f3e91318bc,42,57),(0x5f15e9b6585c0285ff770,42,61)]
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
theorem conclusion : AffineWireTree.Solves t734 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N734

namespace W113Vega13.C00.N735
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t735
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t735.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x289a494d37145b412ceb06,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013d02]⟩,⟨2,0x154538b5f6de0535fe92d0e,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13202013d02]⟩,⟨2,0x1e64e5652c770be0088f9f2,0x1000200110100,[.raw 2 0x1fff5df 21 0x12f020537053505340533041f041d020e0a030a11]⟩,⟨2,0x5d75ef9865824e046a9db2,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02013d020904]⟩,⟨2,0x21a58f95780328c31779238,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1310201360206020306]⟩,⟨2,0x72e5fb05d32c2ffd7d07cc,0x110100021001,[.raw 2 0x35dff7d 16 0x13c020304013d0137012f020902010a]⟩,⟨2,0xa685cc91160b4ad575f258,0x110101020100,[.raw 2 0x35ddfdf 21 0x13902053c05350533021a04190216020d14030f11]⟩,⟨2,0x8e2549596f8b2ef0874b94,0x110101020110,[.raw 2 0x35ddfd7 10 0x1390201040131020304]⟩,⟨2,0x75b2d77eb0e927fcfd48b8,0x110101021110,[.raw 2 0x35ddf57 10 0x1390203020106013102]⟩,⟨2,0xbfa0626054fa4500bac180,0x1010010200111,[.raw 2 0x1df7fd5 12 0x13d0134012c020108013002]⟩,⟨2,0x13cc42183a5eb698b50dc,0x210011001111,[.raw 2 0x3df5f55 10 0x13d0203040138020904]⟩,⟨2,0x4194f10365aeff14ebed9c,0x110021000111,[.raw 2 0x35fdfd5 25 0x13d020a3c14370a36143505340533052d04180417020e2315]⟩,⟨2,0xb0d94ed52caf10236e987c,0x101101211000,[.raw 2 0x375dd7f 12 0x13002013d0134012c020108]⟩,⟨2,0x2f0c2d04a7001903b79870,0x110121001110,[.raw 2 0x35ddf57 10 0x1360206020306013102]⟩,⟨2,0x587169efab317a1f439f24,0x120101011100,[.raw 2 0x37ddd5f 10 0x1390203040134020104]⟩,⟨2,0x5087b102a1c632adae5b68,0x1001011120110,[.raw 2 0x1f757d7 16 0x13d0137012f020902010a013c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t735.length) := [(0x8786f186e20844ab77eef38,3,16),(0x53702f26b4ab7fe1b97c8,3,41),(0xd1c89b8f0455474ffc282,3,42),(0x5f81566700d26fb6069430c,13,35),(0x20021aa1e2c5aa211fd96ea,13,56),(0x2a7de45944b7a98ebb25e4c,14,14),(0xa32c8d13631e363e2dbda2c,14,35),(0x1936ff05f30a526b18309e4,14,43),(0x32a075c44d9ff073b5c07c4,14,44),(0x1506fed7a1c0c22d4893e22,14,47),(0x163507361f1b0d841d9cb82,14,53),(0x482e0f1a239bd461691b64,14,56),(0x109e979eb03a2f9e830c848,16,53),(0x213ec39fa841ddc1280e492,17,53),(0x1a2e4458b84b2808878b466,17,56),(0x11b66081651f03d36c2781e,18,54),(0x5211de62e2ac21a46c21e74,18,55),(0x410ff1f61caa712618fd20,21,29),(0x22630bef398d3e61c3d651a,21,53),(0x974bb28b8c5395623da736,21,54),(0x3f158bac280a09bb93ec1fa,22,44),(0x235001c7f803e085119fd8,23,35),(0x55772166286a94352c8ee4,23,60),(0x2004f3e43416f6acc626438,24,35),(0x2021bfb4067d97bbb6a87ee,24,51),(0x1bd0eafe9f0b69a3417848c,24,52),(0x2d6e0307ac716cb9910fe8,25,29),(0x28fccd338584cae36d03aba,25,53),(0x1b80f79dc321b86149e9560,25,54),(0x4f830ccb93bc1924c0a5bec,25,55),(0x1f5ed342833d03e2b053d32,25,60),(0x41921d3b5ca47dba5e1063a,26,53),(0x35e9e1114454c30e1e1212,26,56),(0x36f18b8b65ae17874de0954,26,60),(0x9e4d8e0c393779ab3cf0d4,27,29),(0x72cc14906ab538dd945b8,27,39),(0xca09877c7883cbfb130cae,28,55),(0x300fcb9a051347b02b4c488,28,60),(0xa246a7af88767ae83598a8,29,30),(0x630122fd114fecae351d78,29,32),(0x112d5bbbd337d3686dc7e6,29,39),(0x13cf0038c73d75b7f781f02,29,52),(0xb4b77eaf8f55bfd66a3d1a,29,55),(0xe3f37ef6161c695eb62c58,29,57),(0x3367680e64fffe43bf3c6,29,58),(0x6310512f763021f177c24a,31,54),(0x4746121739eefd0e7f5ca16,32,44),(0x2d8077ef5682d3518e6556c,32,53),(0x195db9ffa50b625557fb898,32,60),(0x3f38e5da9f2ec7b14e391fc,33,60),(0x18ee75d00e1d016ce70cda,35,39),(0x1ea867e0e4fc533af52a9da,35,44),(0x2f443bb192b118a001615,39,39),(0x665a79d90c6cfc01666a4,39,43),(0xebac8cee92fcfbc3e63409,39,46),(0x1397d5d07715a7c904e0a8,39,47),(0x5c7a490a9835da14979a0f,39,48),(0x13bcf573f3f4da50b8b6b1,39,51),(0xd264edda8375ae568bd0a,39,53),(0x111447ae19da49077b40dc8,39,61),(0x3009ab89ed199b699d4ad4,40,60),(0x2a9e36d544782a533bf326,42,54),(0x14f54c24c20fd11a90ea0f1,44,53),(0xbda15c6be321db73d61f8d6,44,56),(0x1b571a4b25761250a8fbfb7,44,59),(0x574a1af431fd22f413e094d,46,52),(0x979044e067f812a90aed12,47,57),(0x56cd2b56fd55f16b1abb1fa,48,48),(0x257f74293598199ca02c969,50,54),(0x3e0f1e8aa839398df314a0e,50,55),(0x2202db62f1b4c855d177deb,51,51),(0x3eedd4f74e6903c206436a8,51,55),(0x265ce0e481dfd0b8b144937,52,54),(0x21f3aae95be5a0a9b6e5038,52,55),(0x27b627a1bac84523f6d384f,53,56),(0xe5145e5df8889b9ed5e89d,56,56)]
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
theorem conclusion : AffineWireTree.Solves t735 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N735

namespace W113Vega13.C00.N736
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t736
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t736.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xfaa2bbd1208926d8d63b1960,0x110101020100,[.raw 2 0x35ddfdf 21 0x13902053805360531021d021a0419021628030f11]⟩,⟨2,0x65b0b38f50981d91540a4e6c,0x110101020110,[.raw 2 0x35ddfd7 10 0x1390201040131020304]⟩,⟨2,0x211a47d402a70efa9c2906656,0x110201011001,[.raw 2 0x35fdd7d 25 0x13a020304053b05360535052f021f021902180216020e0a13]⟩,⟨2,0x9f1006f54a130fe9afe36c76,0x1000200111100,[.raw 2 0x1fff55f 31 0x12c020f3b053705360f3514340a33101f0a1d081b0219021702140a0d3c1b]⟩,⟨2,0x57507e74b5417e3f8cbae74a,0x1001210101110,[.raw 2 0x1f77757 25 0x53b05360535052c021f021902180216020e0a030a15013a02]⟩,⟨2,0x1477f834e44ccd0ad4c8ea0ce,0x120101010100,[.raw 2 0x37ddddf 10 0x1390201340203020106]⟩,⟨2,0x27615af3ce32d61b613900776,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1310201360206020306]⟩,⟨2,0xc840994ba837a37a1f55e050,0x1001020111001,[.raw 2 0x1f7f57d 10 0x1310203040136020604]⟩,⟨2,0x39162338718d309e61e6ebc6,0x1001010210001,[.raw 2 0x1f77dfd 21 0x131020a3b052e012714241e230a2102160a011e11]⟩,⟨2,0x1ed7ba3ddb0e7acab4cbfbbd8,0x1000100210100,[.raw 2 0x1fdfddf 34 0x12f022d3b0f3705342d330128019623181f0c1e241d0c192216180d01be0301871b]⟩,⟨2,0xd80f79cfca202083c5d693a6,0x1001210100110,[.raw 2 0x1f777d7 25 0x53b05360535052f021f021902180216020e0a13013a020304]⟩,⟨2,0xd44f3f47accaa0acac91a9a8,0x110121000110,[.raw 2 0x35ddfd7 10 0x1360206040131020304]⟩,⟨2,0x2bf1ca0b8ee9dab7b551ad3e,0x1001021111000,[.raw 2 0x1f7d57f 8 0x137020136020004]⟩,⟨2,0x30f9abbe3fdfb0a7e20c85c,0x1001201111001,[.raw 2 0x1f7d57d 8 0x132020604013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t736.length) := [(0x176e62e94437f0221f87a1976,1,39),(0x1b6a8590a86697d231e7938f4,3,38),(0x1595c15df28a3c9893fb4ae06,3,42),(0x42193e6eba5d4ca872ebcb98,13,14),(0x1a1d13f3a72eacf15e1ed9dd0,13,18),(0x7b069b33874433939831e11c,13,19),(0xfe66d52492a09883f1441240,13,25),(0x1b3e8678c9cec3326c7ff1fe0,13,26),(0xa53f1c14d1e93fa51f4d7cfc,13,47),(0x122bb0af8a5862e0827385f5c,14,16),(0x1b1adb741c49a0fb759b0c5b0,14,22),(0x1263660dc218c4d9aa1a46574,14,26),(0x4231004b81355bae179d3a14,14,32),(0x8f840e168560d7605f786c9c,14,33),(0xa532ac33cace55e3328dc0a,14,41),(0x3b2569525a2d398b4413f43e,14,42),(0x684fc08a852da326c23af89e,17,54),(0x9a0cbe3d1c204bb58fe4056,17,56),(0xa63ed061769d37263b89001c,18,35),(0x2f4269d3df1d2d86c35c1408,19,29),(0x26a13480b096c588bd868313e,20,59),(0x260727c2737aa53d07f69f0e8,21,52),(0x95b06d1219aa139f889ec0ea,21,54),(0x169670e6cace57ec09184d4ec,22,24),(0x11189e8cfa097963807a73098,22,31),(0x4357a2c09b9ee9396e1f3f2,22,39),(0x85dfc9b76f5f23935d8af704,23,52),(0x36136fab9006306e8cc981570,23,54),(0xb975120a5e3580de7f66a770,23,55),(0x1358e527279c10ca6f25f6ddc,24,26),(0xbaed4deba3edd139c633e560,24,52),(0x1b91242f575f68fc4c5db70,24,54),(0x3bd4433c6fb61541325fc0e98,24,59),(0x30058e388637d0c2818af95c,25,29),(0x740c72d29238b5f37f02688,25,39),(0x24ea8745f686586cf8b1488aa,25,53),(0x4192b47fa8668df4060689120,25,55),(0x2c292653ae44f0ba66f8f5ff6,25,59),(0x2ca52ecd84a822a0ca0b5774,26,26),(0x13cf920400b13f0a9d4e7f5e8,26,51),(0x4ff562d8ea41e70816e391712,26,53),(0x24c62d21efc4f70daff0d34bc,26,54),(0x6f81c6fdcc929e9d60e7faaf2,26,56),(0x128438c5525fb0e2fd283994,27,29),(0x24588328b50c676e4351564e2,27,54),(0x1fd8e0b5d2d656b7649003f80,27,59),(0x489bfc0133ca83962bb11fa0,28,29),(0x7d1c3d3e7b362fe7164856a4,28,31),(0xa111e57a48cf1dd7d191e78,28,45),(0x172d6e31fbd359f7b353ccb8,29,29),(0x5d32359e8a6b0a79e71fe7c,29,32),(0xcdbd75e01d08a6fce3d713a,29,42),(0x3b64a7f11c258e1bbb9436,30,59),(0x8181f76d506425b80a7e8b00,31,31),(0x2b58b2b1482f3b494fb9de3e,31,55),(0xeeb19a512af9e07726c66ebe,31,59),(0x37c4e1c2a60d4d8479d15ff98,32,50),(0x322a1d320e2f5f6c7effcec10,32,56),(0x2c36d4a8059b54f47eea27640,32,58),(0x83e51fcd47d39560543b1fbc,33,52),(0x2912313c80c94d8c865c3af66,33,59),(0x132c9ea6e3cdb2099fb0e367e,35,39),(0x2389c75103f980b25cee33a4,38,52),(0x27bd17bad694aa373edfa83a,38,53),(0x3a79bae6ec685438492fafe6,38,56),(0x49a4136aa81ae8634af86500,38,59),(0x8491202971ad807e529d74f,39,39),(0x6361d060c74ea535651d5d61,39,44),(0x41b1761d214b441b75332107,39,46),(0x1715d82c9388701edf98f1a,39,47),(0xaef83570a90e9d5612ac11aa,39,54),(0xb4baa7a4052b1388687306f,40,57),(0x10b8e27eb4ce4f0824c3eaaf,41,55),(0x6f92d7ee4a29c00de89be590,41,59),(0x2b471a37d06d5642b69e4c78,42,54),(0x3cdfc79dec0d16b8dde08f2b,42,55),(0xe0b91a80ccf6cec013babc42,42,57),(0x3da46b126ecfd68985b705182,56,57)]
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
theorem conclusion : AffineWireTree.Solves t736 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N736

namespace W113Vega13.C00.N737
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t737
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t737.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x33658,0x1000200110100,[.raw 2 0x1fff5df 20 0x12f027d391937192d01270426321f3c1d01960f]⟩,⟨2,0x5bc75,0x1000200111100,[.raw 2 0x1fff55f 32 0x12c02323919374b363234323302280327281f5a1d141b14191417140e02931b]⟩,⟨2,43672,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b0201340206020106]⟩,⟨2,13045,0x1000100210100,[.raw 2 0x1fdfddf 27 0x12f02193919371433052d01276423121f141d081c0816080d4617]⟩,⟨2,0x426c7,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1310201360206020306]⟩,⟨2,53538,0x1001010201011,[.raw 2 0x1f77f75 27 0x139020f360f31142f012a2620061d021b021a0619040e040d4b17]⟩,⟨2,31229,0x110101210100,[.raw 2 0x35ddddf 27 0xf360f31142f012a2620061d021b021a0619040e040d4b17013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t737.length) := [(38641,0,0),(76084,0,1),(76678,0,2),(76456,0,3),(76869,0,4),(76115,0,5),(76915,0,6),(76190,0,7),(75827,0,8),(76543,0,9),(76639,0,10),(76177,0,11),(76976,0,12),(38349,1,1),(76266,1,2),(76426,1,3),(76629,1,4),(76331,1,5),(76307,1,6),(76164,1,7),(76135,1,8),(76111,1,9),(76827,1,10),(76757,1,11),(77046,1,12),(37855,2,2),(76429,2,3),(77365,2,4),(76118,2,5),(76257,2,6),(77042,2,7),(75838,2,8),(75597,2,9),(76667,2,10),(76417,2,11),(76606,2,12),(0x1c8ea,2,39),(0xba5e4,2,52),(38214,3,3),(76469,3,4),(76450,3,5),(76435,3,6),(76454,3,7),(76437,3,8),(76433,3,9),(76422,3,10),(76454,3,11),(76450,3,12),(0x4a550,3,23),(0x72d74,3,24),(0x18a833,3,25),(0x8e316,3,26),(0x13fdc4,3,33),(0x193c45,3,44),(68093,3,46),(0x96fda,3,47),(0x5c0a18,3,48),(0xdeb19,3,49),(37812,4,4),(76778,4,5),(77342,4,6),(76011,4,7),(76982,4,8),(77328,4,9),(75916,4,10),(75858,4,11),(76017,4,12),(38123,5,5),(75916,5,6),(76394,5,7),(76117,5,8),(76118,5,9),(76890,5,10),(76926,5,11),(76918,5,12),(38351,6,6),(76099,6,7),(75192,6,8),(0x9b1c9a,6,9),(77112,6,10),(76466,6,11),(77849,6,12),(0x709a1,6,46),(0x31403a,6,54),(37796,7,7),(76422,7,8),(77193,7,9),(76805,7,10),(77003,7,11),(77156,7,12),(38074,8,8),(75972,8,9),(77114,8,10),(77412,8,11),(76908,8,12),(37813,9,9),(76706,9,10),(76606,9,11),(76447,9,12),(37823,10,10),(75690,10,11),(75479,10,12),(38054,11,11),(75167,11,12),(37722,12,12),(0x806c0,13,44),(0xf8b5e,14,35),(9774,14,39),(0x40037,14,47),(0x4a6d4,14,48),(0x6230e,14,56),(0x9a1c8,14,57),(0x487e2,25,29),(0x82161,25,55),(0x9791d,26,52),(0x4590c,26,56),(0x63c5e,26,57),(0xa5aa3,29,29),(0x2530ab,29,35),(0x38c02,29,43),(0xa9a45,29,45),(0x9814e,29,46),(0x8374a,29,49),(0xb644a,29,51),(0x10dadc,29,54),(0x1602ca,29,55),(0x578d0,29,56),(0xa86de,29,57),(0xde88e,31,35),(0x18c64,31,43),(0x1c577,31,51),(0x2c636,32,55),(5827,33,39),(0x250ca,33,52),(0x36eab,33,56),(65049,33,57),(51137,35,39),(0x2b7075,35,44),(0x4a8cc,35,51),(0x98677,35,54),(0x3a0376,35,55),(0x2c39f6,35,56),(0x19d8f4,35,57),(0x5b39f,36,46),(0xf32aa,36,55),(26275,39,43),(60691,39,46),(3822,39,54),(0x107d54,43,52),(0x3d19c,43,56),(0x6eeaf,43,57),(0x98c49,44,44),(0x59a81,44,56),(0x8b10b,46,52),(0x58c74,46,55),(0xe713f,46,56),(0x12a095,46,57),(0x606b7,47,53),(0x197b96,47,56),(0xde799,48,54),(0x9f3e4,51,51),(0x12c1b2,51,54),(0xfe826,51,55),(0xde8f6,52,54),(0x178c80,52,55),(0x27b212,54,57),(0x63be5,55,55),(0x25454b,55,56),(0x1bf63c,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(843,![7,15,20,0,-33,21,32,8,33,22,-34,-30,-40]),(406,![6,5,-31,0,23,-1,2,40,-3,-34,-9,-15,-25]),(560,![28,-40,6,0,8,-8,-18,10,0,21,-6,0,-13]),(0x3caf8,![1,1,-1,0,2,0,-2,-2,1,0,-4,0,2]),(605,![32,0,10,0,12,-7,40,-5,-26,-2,0,-25,23])]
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
theorem conclusion : AffineWireTree.Solves t737 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N737

namespace W113Vega13.C00.N741
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t741
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t741.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x36b6cec3c944,0x1000100110200,[.raw 2 0x1fdf5ff 21 0x12f0205380a3705360f330221021d060e14030f11]⟩,⟨2,0x4e97a0406d20,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c0214370f330530052b0a230221041d0216020e0a0d2315]⟩,⟨2,0x64f762883780,0x100100121100,[.raw 2 0x37df75f 8 0x12b020137020c04]⟩,⟨2,0x79dd0065fb84,0x1001200111000,[.raw 2 0x1f7f57f 26 0x13902373737334b2f042a14230e213c1f081d040e160d01b915]⟩,⟨2,0xc2b02f8e908,0x100100211100,[.raw 2 0x37dfd5f 31 0x12b021e380f364134022732240a2304210620121f0a1d20190615080d6e1b]⟩,⟨2,0xe898550faa0,0x1000200111100,[.raw 2 0x1fff55f 29 0x12c021e390a371934233301270a24141f181d041b0a19080e060d4b19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t741.length) := [(0x57b33801bd8a0,3,13),(0x2d5e77c04290,3,41),(0x11d05d06c877c,13,35),(0x10aed8f47df00,13,36),(0xb7c7af3381a8,15,36),(0x75567e556b4,19,55),(0x13fe5846592da,20,35),(0x39efa435a3c,21,29),(0x39df6b8a30a2,21,35),(0x74e94473169c,21,47),(0x2e6e1fedecb4,21,51),(0x5f82f5a5dac,22,29),(0xad5ef25892c0,22,47),(0x881dd5321132,23,35),(0xee7c11518f98,24,35),(0x2777fdff8088,24,51),(0x12114e815dc4e,24,57),(0x498312e16710,25,25),(0x522aa5e74440,25,29),(0xbb300819b8fc,25,31),(0x89d5c366a13e,25,46),(0x329f109c82ea,25,51),(0xd948e32fba6,25,55),(0x10caa188900c,26,29),(0x10327d0f7814e,26,35),(0x2bc1e47f0a68,26,36),(0xb9952f86f06e,26,57),(0x58bbae618c9c,27,29),(0x105e341ab69d8,27,51),(0x1cc0946696dc,27,54),(0x1cc0946696dc,27,56),(0xc7fa48c4520,28,29),(0x16c2d0e2edb8,29,30),(0x7a900974400,29,31),(0xd8261738e5ee,29,46),(0x19a7eed8a57c,29,54),(0x8bb3587a1c2c,29,55),(0x26b5eff17a5e,30,47),(0x1d02e3d1f65c,30,55),(0x752badb04374,31,31),(0x1d3f814404e76,31,46),(0x42c84e732cb06,31,51),(0x2100ebfebffac,31,54),(0x2100ebfebffac,31,56),(0x1d5149a693e0,32,36),(0x86a902671862,32,47),(0x177f8a542092,32,57),(0x1ead1915fbff0,33,36),(0x19ea61b259bb,35,38),(0x1260c4b859c4,35,40),(0xe73b645da03,35,41),(0x171a915a574,36,38),(0x80beb7817950e,36,55),(0x10355d51e196,38,57),(0x1629aaed7968,39,55),(0x1650a5cc586,41,55),(0x1013c4a4f98c,41,57),(0x5858280174a,42,57),(0xd5b688849c65,43,47),(0x7d739b947fa5,43,57),(0x7efe27ed626,46,47),(0x164474487a95b,46,51),(0x72dccd803109,46,53),(0xe5b99b006212,46,54),(0x72dccd803109,46,56),(0x3b43681732cc8,47,51),(0x1d616cb795086,47,54),(0x1754ff39d9e9b,47,56),(0x1e666ccdb18b4,51,54),(0x1e666ccdb18b4,51,56),(0x27298eabdc30e,52,55),(0x183bad1dc5760,54,54),(0x30775a3b8aec0,54,56),(0x183bad1dc5760,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t741 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N741

namespace W113Vega13.C00.N742
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t742
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t742.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x6af08,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c0205390a3705330530052b021d0216060d1411]⟩,⟨2,0x2d6f8,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c02053905380a3705360a33052b021d021b060e1413]⟩,⟨2,596,0x1001100111200,[.raw 2 0x1f5f57f 19 0x538053605330a2c041d0418020e0f0f013902]⟩,⟨2,0x1d2db,0x1001010210001,[.raw 2 0x1f77dfd 12 0x13102013901380130022408]⟩,⟨2,57341,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1390134012c020108013002]⟩,⟨2,0x1d7a7,0x110110200110,[.raw 2 0x35d7fd7 33 0x553923385f371434019633692f02271e233c22361d08193210020d01be1b013602]⟩,⟨2,14645,0x100110201100,[.raw 2 0x37d7f5f 32 0x13302053978383c363c341e2f02294624202118201a1d30190a15180d01cd1b]⟩,⟨2,63031,0x1001001211001,[.raw 2 0x1f7dd7d 33 0x13602553923385f371434019633692f02271e233c22361d08193210020d01be1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t742.length) := [(24038,0,0),(48725,0,1),(48844,0,2),(48479,0,3),(47924,0,4),(48503,0,5),(49101,0,6),(48430,0,7),(48620,0,8),(48530,0,9),(47903,0,10),(48424,0,11),(48637,0,12),(24399,1,1),(47249,1,2),(0x22832e,1,3),(48305,1,4),(48436,1,5),(47432,1,6),(49013,1,7),(48357,1,8),(49369,1,9),(49238,1,10),(48851,1,11),(47580,1,12),(0x4b20c,1,44),(24571,2,2),(48565,2,3),(49001,2,4),(48497,2,5),(48099,2,6),(47996,2,7),(48633,2,8),(47919,2,9),(48407,2,10),(47394,2,11),(48331,2,12),(24186,3,3),(48550,3,4),(48383,3,5),(48632,3,6),(48305,3,7),(48410,3,8),(48258,3,9),(48281,3,10),(48414,3,11),(48596,3,12),(46339,3,13),(0x6a930,3,16),(6219,3,25),(0x48854,3,26),(0x233972,3,55),(0x1317c4,3,57),(24374,4,4),(48610,4,5),(48891,4,6),(48107,4,7),(48157,4,8),(47523,4,9),(48177,4,10),(48770,4,11),(49392,4,12),(24192,5,5),(48532,5,6),(48319,5,7),(48368,5,8),(48240,5,9),(48366,5,10),(48475,5,11),(48572,5,12),(23513,6,6),(48561,6,7),(48569,6,8),(48777,6,9),(49408,6,10),(47693,6,11),(47480,6,12),(0x12623c,6,51),(0x29fd81,6,54),(24355,7,7),(48484,7,8),(48926,7,9),(48387,7,10),(48770,7,11),(48225,7,12),(24370,8,8),(48731,8,9),(48267,8,10),(47944,8,11),(48109,8,12),(24742,9,9),(48273,9,10),(48596,9,11),(47821,9,12),(0xd4f84,9,54),(23948,10,10),(49265,10,11),(49158,10,12),(24691,11,11),(48415,11,12),(24258,12,12),(0xd11dc,12,35),(0xbb3fc,12,55),(0x3dd29,12,57),(0x9443f,13,36),(8338,13,56),(0x107ab0,14,36),(0x1b523,14,51),(0xac434,14,56),(0x58e39,16,56),(0x1a5c3,20,51),(45721,24,29),(78159,24,36),(0x26bd8,24,51),(0x6a25b,24,54),(0x6c5f1,24,56),(0x1d0d0,26,52),(27279,27,51),(51541,27,54),(0x21cff,29,29),(33530,29,39),(0x598e7,29,45),(0x590e8,29,46),(0x5ee5d,29,47),(0x6b8b2,29,51),(72031,29,54),(0x5744b,29,55),(0x9a22d,31,47),(0xd9050,31,51),(0x89ff3,31,56),(54510,35,39),(0x248fea,35,53),(0x451648,36,43),(0x1fd8fd,36,45),(0x82aa0,36,51),(0x71e3ab,36,55),(0x10ce21,36,56),(0x10d81e,36,57),(57344,38,51),(31131,38,56),(33115,39,46),(49526,39,51),(2253,39,54),(30885,39,55),(1100,39,56),(18423,39,57),(0x99238,43,52),(0xdb2b9,43,53),(0x58a79,44,44),(8382,44,47),(11696,44,53),(0x46a11,44,55),(0x1e7d8,44,56),(0x127336,45,51),(5218,45,52),(0x16380d,45,54),(0x890d3,45,56),(0xb4c63,46,53),(0x10348c,47,47),(0x2c7a02,47,51),(0x12aecd,47,54),(0x1b547a,47,56),(0x7c678,49,52),(92833,51,55),(0x108862,52,55),(0x11324d,52,57),(0x607fd,53,55),(0x60aae,54,54),(0x7a498,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1232,![13,-7,17,-1,-24,-4,12,2,24,24,-18,-40,-26]),(63391,![4,1,1,0,-1,-1,-3,-1,0,0,-2,2,2]),(782,![16,-23,-13,5,15,3,-40,4,-1,6,27,-13,-22]),(1423,![1,40,-37,-6,-24,-5,-4,23,-1,38,8,24,-20])]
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
theorem conclusion : AffineWireTree.Solves t742 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N742

namespace W113Vega13.C00.N744
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t744
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t744.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x27a5e0f4202c258e0,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c0214370f330530052b0a230221041d0216020e0a0d2315]⟩,⟨2,0x267c51a22de7b4b40,0x1001010201110,[.raw 2 0x1f77f57 21 0x1390205380a340a240a2302210420021d02130f11]⟩,⟨2,0x2630a89d4d652b40,0x1001020101110,[.raw 2 0x1f7f757 8 0x139020138020a04]⟩,⟨2,0x6289a4608c03e1a0,0x100100121100,[.raw 2 0x37df75f 8 0x12b020137020c04]⟩,⟨2,0x421e0bbc2de33240,0x100120101100,[.raw 2 0x37df75f 8 0x133020137020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t744.length) := [(0x1106975d09d4e75380,3,13),(0xcde1fababa05533c0,3,32),(0x2d970e2650cdc0a0,3,40),(0x3353748182fcb4b80,11,12),(0x5cee5827751528a0,11,44),(0x463445c5257f19f80,12,14),(0x1f28f03c81fa25440,12,32),(0x1522ceca35675420,12,43),(0xa9c85cb21cdb8c60,13,13),(0x4c130b047364b720,13,35),(0x4c9ea0866f9b9cdc,13,52),(0x7cf9f027b99d178a0,14,35),(0x1766b0109062600500,14,36),(0x4cee3245cb9df80,14,39),(0xb5fcf8785ff70534,14,52),(0xafda3fcae74c6f40,14,54),(0x7debccc6853a0e80,16,54),(0x6ef4561514203f360,24,35),(0x6c42c26b90227e2e0,24,36),(0xd263a679957150d4,25,52),(0x152c5b0f6120d4b20,25,53),(0x4738816473d21a76,26,52),(0x2c0db92c50a92ef0e,28,52),(0x34629b886141de00,29,29),(0x364ffca6efa50e60,29,39),(0x20dd7521e109ce660,29,46),(0x54fffa9e321078c0,29,47),(0x26e58d5b1792f6a60,29,48),(0x9e7e43051863c4f0,29,51),(0x15b21dc26805f4aa0,29,53),(0x23365d7161be3fb40,29,56),(0x236f82650296ad00,31,31),(0x2646adec411d9ab40,31,36),(0x1a754356d632dfde0,31,47),(0x261a323f852b3d6f0,31,51),(0x677b0c55ae85b4b40,31,54),(0x75b63e7f63008e60,32,32),(0x2caa7fab452698ea0,32,36),(0x25a2d9c6fa9e0ee0,32,39),(0xafbffdacf150d00,32,51),(0x2285e9198b702e7ec,32,52),(0x2dfa1e38f8db4e220,32,54),(0x245b9640f23671d20,32,56),(0x20ec9cfb66a008000,33,47),(0x38b63e31f1732ca60,33,51),(0x37a7535ac1f0ee50,35,38),(0xa15366a08d7d6b0,35,39),(0x7a1640c4a70bf5d00,35,44),(0x5b3eb6b2e08edcbf0,35,54),(0x9f73f8755aa665540,35,56),(0x10a023d6c25aa90520,36,45),(0x222601eeef43fe4fa0,36,46),(0x66468a127fa8e8c30,36,51),(0x6545d3273beeba2a0,36,54),(0x1142cee87ed0fea8d0,36,55),(0x1c6f26e50953028890,36,57),(0x1f61dad9e6be4f58,38,52),(0x50b00ea796e6f4b8,39,43),(0x446af71eb105c960,39,47),(0x4826ce34b2f73e0,39,48),(0x1cf703caf31ac6d0,39,51),(0x1f502f4598c416a8,39,55),(0x495ab748a6d27d38,39,56),(0x9807b558a7bf9bb8,39,57),(0x9b0c73e35a3f735d0,43,44),(0x4dc926fe60fb53e60,43,47),(0x95d57f30458bed5d,43,52),(0x2e4ce7161c9c92d98,44,51),(0xad33ed14fd01bfe50,44,54),(0x5739189a9d8548948,45,51),(0x1c0db94404517ed70,45,54),(0x21aa1047ad6d64cd8,47,47),(0x494e6baab6726c710,47,54),(0x8fe7c454fe5c195af,48,52),(0x59a5b13e93d3956e0,48,56),(0x44137f9376454ea86,49,52),(0x102bb7dbb17d76adb,51,52),(0x135780795e9172c00,51,54),(0x2aa705c05488f24ee,52,55),(0xc455019dc7bea6bf,52,56),(0x331d308bcfcf8d3f0,53,55),(0xa88829d7ca0746970,53,56),(0x61bb29ee2e082e480,53,57),(0x1f80724cce083a888,54,54),(0xe902dbfd54d48bd0,55,56),(0x73a114298178798c8,56,56),(0x52f329046cf39c5a8,57,57)]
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
theorem conclusion : AffineWireTree.Solves t744 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N744

namespace W113Vega13.C00.N750
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t750
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t750.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x20ea1c1cbb4f730d9195b4,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c0214370f330530052b0a230221041d0216020e0a0d2315]⟩,⟨2,0xab9cff1f81ac518522f58,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c02053e053b05370533052d0a23021d080e0a030f13]⟩,⟨2,0x6ab041119d0fccb92fc290,0x100100121100,[.raw 2 0x37df75f 8 0x12b020137020c04]⟩,⟨2,0x4a389f315849661b8bfd64,0x1000100110200,[.raw 2 0x1fdf5ff 23 0x12f02053e053b05370533052d0a23021d080e28030f13]⟩,⟨2,0x4351427e0904cba290b5fc,0x1001210100110,[.raw 2 0x1f777d7 31 0xa3e193d1e3b143519341933142f0a2d0127021f041d100e28190139020304]⟩,⟨2,0x1c097fe2e09e11d7047ce4,0x1001210101110,[.raw 2 0x1f77757 32 0x143e5a3d3c3b37353c3323321e2f322d0527041b02181816140e019b1b013902]⟩,⟨2,0x55f7f220cde9c722773e20,0x1101210000,[.raw 2 0x3f5ddff 12 0x13e02012d0223020c020108]⟩,⟨2,0x544d8171ae546f450d4f98,0x1000100210100,[.raw 2 0x1fdfddf 27 0x12f024b3a19344b330228032702ac231e1f3c1d14163203019615]⟩,⟨2,0x47c3d4af3a131659292e5c,0x110201010001,[.raw 2 0x35fddfd 32 0x13902143e5a3d3c3b37353c3323321e2f322d0527041b02181816140e019b1b]⟩,⟨2,0x7f7233a1d910ad44de1dc,0x110201011001,[.raw 2 0x35fdd7d 31 0x1390203040a3e193d1e3b143519341933142f0a2d0127021f041d100e2819]⟩,⟨2,0x93263a8b36105cdcae2f50,0x1201110000,[.raw 2 0x3f7d5ff 10 0x13e02012d020c020106]⟩,⟨2,0x36468474cc5102b07dfb90,0x110100121100,[.raw 2 0x35df75f 23 0x5340a2e0f2b0220021d0210020e020d0a031413013d02]⟩,⟨2,0x405e903055e498d9ed61cc,0x110120101100,[.raw 2 0x35df75f 29 0x14343c33232e192d01270a230620041e041d021604100c0d5f19013d02]⟩,⟨2,0xad191407d3cbfc3853974,0x1110010201111,[.raw 2 0x15f7f55 12 0x12d0223020c020108013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t750.length) := [(0x14e1a7b2916c9ba57b557c,3,38),(0x5140b4f896741c7526be8,3,40),(0xd3aac74dbd0da848035da,9,39),(0x37a494115826e3e1fc5240,13,16),(0x3c8a00dfdd901f49de3334,13,52),(0xfdf7d5f88198213acbaa18,13,53),(0xc186a643d844b020ca074,13,58),(0x49618e38f49e8a8b354cf4,13,61),(0x27627a89d1d722a33d7280,14,14),(0x1245bdcdefe585f25dbf70,14,18),(0x1d30f6e839625c0d43cad08,14,35),(0x157b45be5ce422c0d037ae,14,39),(0xb8418ff0f428990a9453dc,14,51),(0x5c0a9d2fe5dbd6cd2743c4,14,54),(0x6094b81fe36812c3524088,15,36),(0x8eced44fe26c70949c6c8,16,16),(0xf3d8c78cd5a6d815cf7534,16,47),(0xcdb94a12697df8ae1b1828,16,59),(0x4cfc8b170e81e68d9070,16,61),(0x1c607abbb71092d84fcca8,18,43),(0x937207855bf408820ec154,18,46),(0x807f3f3385dd690fe43ad8,19,45),(0x1517b2fb0c15e9ced7430d0,20,35),(0xe5b521ed16e6c4054b4238,20,51),(0x5af2e9960e85510e7a81c0,20,59),(0x4d0a7408af0fc2339e612c,22,47),(0xe1790c0f31ef82c2c5fd00,22,52),(0x1ca427263d164853e470288,24,35),(0x4aa29b511ea11813aaf5e,24,39),(0x519a7c1388d30db11a9424,24,51),(0x65739532eacd8aea183750,24,54),(0x7115ec5e47ab101d9c8adc,25,45),(0x76037e2840df7f84f3eb2c,25,58),(0x1658bcb7dfc1ac266d917e8,25,61),(0x9a08539d5f1132d3916cc0,26,36),(0x9007367646ec3483cdcaec,26,47),(0x128d5dd1864fcbe34bf662c,26,51),(0x11780e9cd8c292bbfbe39e4,26,53),(0x3925fc45e3476fe4770ce8,27,35),(0xc59a1c510808702371fdb0,29,35),(0xd7749ec2a5789450c9008,29,51),(0x1a9d411c90ad25b63942f28,30,45),(0x2804c11c84f690f8d3ef14,30,53),(0xbb7293b1cb172ff15ec76c,30,61),(0x46d2486699a09ea68910d8,31,33),(0x12d1d4176c5c39d76b6d3ac,31,46),(0x7828105565650abd9d074,31,57),(0x121cde4a1a86574e8e9a98,31,60),(0x9492d14e8257faf4d5f244,32,47),(0x5fbb7512cfd30e0c2e0da0,32,50),(0x1a825ce2b0606026a846c0,33,47),(0x5c61f6b972af23ba3a852c,33,51),(0xb180faaae59a9d31efb2b8,33,54),(0x4ed6d9247bb0a88d0d1c204,35,50),(0x1dc7659153c7cb19760d0,36,38),(0xa3fb777d72411941fe6b70,36,46),(0xc119edea8876ff1cf711a,38,51),(0x4e19199c54bdc790aee98,38,52),(0xe06b20c50fe88b2f1835a,38,53),(0x156502908ac66205e6fb5,39,39),(0xc952b2a0e7562e0926720,39,53),(0x1614505116b85596e29132,39,55),(0xcfc6cc736ebb5ba4325d1,39,58),(0xea172de28a347024cacb9,39,59),(0x7532d2b8e8c57b40a7ddf,39,62),(0x43b6348c1e6d910cb7bc2,40,45),(0xf86f9d050a19edca70b2,40,58),(0x94db0e7312a244f839a24,41,45),(0x84641107347e8d80e8b4,41,52),(0x3749b23eb931b1275f4a8,41,61),(0xb0b11a21ca249e75f5b54,42,45),(0x1dc2d0135d24e711c9fb24,42,59),(0x6a9e776e5bd9e3a52690,42,60),(0x212ccc2605f70f0bdb2d176,45,57),(0x1344216a2d8a2c94eaa90ba,52,55),(0x283482bae7ffbf363260d16,53,55),(0xcaf5fec440d845518d3b3a,53,59),(0x41d3d37d4fcf6f921c6bf5a,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t750 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N750

namespace W113Vega13.C00.N751
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t751
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t751.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 4 → CachedRows.Data := ![⟨2,0x92f35,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c020a3e323719330a300f2b1423021e0a1d021c021a060e120d5019]⟩,⟨2,26771,0x1000200111100,[.raw 2 0x1fff55f 24 0x12c02193d323a4b344b33022903271e1f3c1d141b01c813]⟩,⟨2,0x29a94,0x100100121100,[.raw 2 0x37df75f 27 0x12b020a3e143a05391e3705360f34192f01270421021d060d2d17]⟩,⟨2,0x30fe5,0x1001001211001,[.raw 2 0x1f7dd7d 25 0x136020a3e143c0a3b053905380a370f340127021f14011415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t751.length) := [(1404,0,0),(3575,0,1),(2950,0,2),(3526,0,3),(4007,0,4),(3490,0,5),(2907,0,6),(3545,0,7),(3304,0,8),(3149,0,9),(3761,0,10),(4057,0,11),(3792,0,12),(2347,1,1),(2941,1,2),(0xa2600b,1,3),(3276,1,4),(3175,1,5),(3228,1,6),(3880,1,7),(3325,1,8),(3544,1,9),(4296,1,10),(3572,1,11),(2741,1,12),(2026,2,2),(3494,2,3),(3523,2,4),(3710,2,5),(3513,2,6),(2919,2,7),(3448,2,8),(3131,2,9),(4145,2,10),(2813,2,11),(3506,2,12),(0x94b0b,2,52),(1758,3,3),(3361,3,4),(3392,3,5),(3375,3,6),(3439,3,7),(3474,3,8),(3477,3,9),(3795,3,10),(3317,3,11),(3248,3,12),(0x182ab0,3,13),(0x27b54,3,16),(72784,3,39),(0x137f9f,3,53),(0x3cf6e0,3,56),(0x170977,3,57),(0xc79d9,3,62),(1590,4,4),(3522,4,5),(4174,4,6),(3768,4,7),(3560,4,8),(3600,4,9),(2598,4,10),(3136,4,11),(3177,4,12),(1709,5,5),(3157,5,6),(3073,5,7),(3544,5,8),(3553,5,9),(3431,5,10),(3663,5,11),(3829,5,12),(609,6,6),(2170,6,7),(3655,6,8),(3648,6,9),(3974,6,10),(5188,6,11),(5127,6,12),(1635,7,7),(3479,7,8),(3816,7,9),(3352,7,10),(5044,7,11),(4263,7,12),(1584,8,8),(3263,8,9),(3729,8,10),(3461,8,11),(3389,8,12),(1626,9,9),(3606,9,10),(3442,9,11),(3365,9,12),(0x6b418c,9,36),(0x2795b,9,39),(0x34694e,9,51),(0x136b7a,9,52),(0xa4405,9,53),(0x301881,9,54),(0xab5ef,9,57),(0x31738e,9,59),(2397,10,10),(1792,10,11),(2067,10,12),(1235,11,11),(2563,11,12),(1544,12,12),(0x529ed,13,52),(43331,14,51),(60871,14,52),(0x62536,14,53),(0x3a825,14,54),(0x2227f,16,52),(5358,22,39),(0x2b5ff,22,51),(3567,22,52),(33160,22,53),(11158,24,62),(16952,27,52),(36620,29,47),(24324,29,48),(0x8472c,29,51),(48670,29,52),(0x96274,29,53),(0x7df79,29,55),(0x7b233,29,56),(0x2629c,29,57),(0x1e87b,29,59),(0x39fe3,29,60),(94839,30,52),(58865,31,35),(0x1b8bf,31,60),(0x35e9bd,35,36),(7914,35,39),(0x37b2aa,35,53),(0x57d7d,35,57),(0xd71e9,35,58),(0xcdc84,35,61),(0x219770,36,43),(0x118101,36,55),(22487,38,52),(0x1ac50,39,43),(28063,39,46),(39032,39,55),(47637,39,59),(0x492c5,43,53),(0x1d5a2e,44,59),(0x9ceeb,44,62),(0x134528,45,51),(0x55860,45,53),(0x131e23,45,54),(0x156461,45,59),(0x1d68d0,46,51),(0x12c22c,46,54),(0x40c3a,46,57),(0xb2add,46,62),(0x14f0be,47,51),(0x1186e9,47,54),(0x1b864e,47,59),(0x71e80,51,55),(0x107a73,51,61),(0x1782bc,52,55),(0xa0070,52,60),(0x57b93,52,62),(0x376e0d,53,55),(0x19ab08,54,54),(0xc0071,54,55),(0x69bc4,54,59),(0xc3167,54,60),(0x9766b,54,62),(0x28a923,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1115,![29,-12,40,-2,-26,-4,5,-29,18,21,-10,-17,-1]),(1266,![8,11,-10,1,-11,6,40,34,2,-4,-17,-39,-33]),(0x21566,![0,2,-4,0,1,0,0,4,-1,0,-2,2,-1]),(245,![1,-22,40,0,-11,3,-2,-37,8,4,18,-18,6]),(1212,![10,-11,6,0,-10,5,40,9,-18,-4,-3,-7,-17]),(1317,![0,34,-2,10,-10,-5,-5,4,1,0,40,-19,-29])]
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
theorem conclusion : AffineWireTree.Solves t751 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N751

namespace W113Vega13.C00.N752
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t752
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t752.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x953e8,0x1000100111200,[.raw 2 0x1fdf57f 19 0x12c02053d053b0a3705360a33021d080e0f0f]⟩,⟨2,0x33b5e,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c0214370f330530052b0a230221041d0216020e0a0d2315]⟩,⟨2,0x25678,0x1001010210001,[.raw 2 0x1f77dfd 32 0x131024b3d01963b0196394b36022a0d2701fa2328211e1f0a0e01960102c517]⟩,⟨2,9586,0x110101201110,[.raw 2 0x35ddf57 32 0x4b3d01963b0196394b36022a0d2701fa2328211e1f0a0e01960102c517013102]⟩,⟨2,14096,0x1001100211010,[.raw 2 0x1f5fd77 27 0x13502053d0a390a37053605340f330a2f1e23041f060e0a061417]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t752.length) := [(1920,0,0),(3103,0,1),(3213,0,2),(3108,0,3),(3770,0,4),(3128,0,5),(3115,0,6),(3199,0,7),(3035,0,8),(3147,0,9),(3082,0,10),(3108,0,11),(3240,0,12),(1712,1,1),(3338,1,2),(3297,1,3),(3101,1,4),(3297,1,5),(3356,1,6),(3310,1,7),(3318,1,8),(3334,1,9),(3341,1,10),(3325,1,11),(3317,1,12),(1632,2,2),(3303,2,3),(3203,2,4),(3285,2,5),(3338,2,6),(3316,2,7),(3333,2,8),(3325,2,9),(3345,2,10),(3337,2,11),(3277,2,12),(1681,3,3),(3110,3,4),(3340,3,5),(3333,3,6),(3311,3,7),(3384,3,8),(3294,3,9),(3372,3,10),(3372,3,11),(0x10f9d24,3,12),(0x44d87,3,47),(1868,4,4),(3138,4,5),(3125,4,6),(3245,4,7),(3048,4,8),(3176,4,9),(3082,4,10),(3122,4,11),(3270,4,12),(1669,5,5),(3325,5,6),(3299,5,7),(3363,5,8),(3331,5,9),(3340,5,10),(3338,5,11),(3293,5,12),(1672,6,6),(3290,6,7),(3364,6,8),(3294,6,9),(3361,6,10),(3347,6,11),(3269,6,12),(1642,7,7),(3323,7,8),(3283,7,9),(3309,7,10),(3289,7,11),(3263,7,12),(1699,8,8),(3312,8,9),(3383,8,10),(3371,8,11),(3315,8,12),(0x2148c,8,58),(1664,9,9),(3311,9,10),(3293,9,11),(3288,9,12),(0x2039fd,9,36),(0x1f2c3a,9,51),(0x3f8d2a,9,54),(1697,10,10),(3370,10,11),(3286,10,12),(1684,11,11),(3290,11,12),(1627,12,12),(0x8709b3,12,35),(0x9f869,13,53),(0x5a058,13,54),(0x1dada,14,36),(41349,14,39),(0xd5fb2,14,52),(0x23139,15,58),(0x4fb70,15,61),(0x27995,17,61),(0x2f2ae,18,58),(0x554eb,20,54),(0x32aa3,22,51),(10589,22,52),(0x1b696d,24,36),(0x78977,24,61),(0x67ed4,25,61),(0x6cae9,26,54),(12091,26,61),(0x3625f,27,51),(0x2d2f4,29,29),(0x596dc,29,31),(41574,29,39),(0xf18d5,29,51),(0xde6eb,29,52),(24534,29,54),(0x74062,29,59),(0x50898,30,54),(0x38ab2,31,31),(24689,31,39),(0x295c9,31,51),(0x57f0a,31,52),(0x61b1f,31,59),(0x57024,32,61),(0x8fd733,35,36),(99881,35,39),(0xb28f4,35,44),(73312,35,47),(0x12cb26,35,50),(0x77a03,35,52),(0x19481,35,53),(0x80c6d,35,54),(0x4a9a0,35,57),(0x151b53,36,43),(0x346a39,36,55),(0x1b67e0,36,58),(0x2d6c74,36,60),(1332,39,39),(75120,39,51),(51223,39,55),(81384,39,59),(993,39,61),(29901,40,58),(48222,40,61),(0xf18ad,43,53),(0x5875d,44,47),(0xb7591,45,52),(0x15bc22,45,59),(0x126e27,46,53),(0x2e5ad,48,54),(0x18a5e,50,58),(0x13a9f2,51,51),(0x1b7bfa,51,52),(0x8455b,51,54),(0xe80fb,51,55),(0x6d364,51,58),(0x47fa4,51,59),(0x173ebf,52,55),(0x19225,52,59),(0x6aff1,53,53),(0x2ebff8,53,55),(0x126703,53,60),(9727,53,61),(0x163362,54,55),(0x467dc,54,59),(0xdb96c,54,60),(0x58e4e,56,58),(0x176703,57,57),(0xb9489,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(60129,![3,0,4,0,-3,-2,0,-2,3,4,-2,-3,-2]),(46328,![2,2,2,0,-1,0,-3,-2,-2,0,-2,4,4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t752 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N752

namespace W113Vega13.C00.N753
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t753
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t753.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1b144f345e44824291f052,0x1000200110100,[.raw 2 0x1fff5df 19 0x12f02233c2333012801270a1f181d0a1a3c0f]⟩,⟨2,0x9442057aa432de21f5f402,0x100100121100,[.raw 2 0x37df75f 27 0x12b02283c2837282f052e0621021902180417041504141c0d6917]⟩,⟨2,0x20339f6b29522ab3dd3912,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c0214370a3305300a2b0a23021f041d0216020e0a0d2315]⟩,⟨2,0x2721bb15b9d5382de3060e,0x1001210101100,[.raw 2 0x1f7775f 14 0x13c0133012f0209080139020104]⟩,⟨2,0x10833db6c4802a54041dd0,0x1000210101100,[.raw 2 0x1ff775f 26 0x13c0133012f06012a01290128012701261421461d141a01af11]⟩,⟨2,0x25320000eb2594d55a80e8,0x1001210101110,[.raw 2 0x1f77757 36 0x1c83c01963b01e13501fa331932642f022a0327281b141932181416500e03a91b013902]⟩,⟨2,0xc60674458dbd397971056,0x1000120101100,[.raw 2 0x1fdf75f 29 0x13c0133012f0614370a3305300a2b0a23021f041d0216020e0a0d2315]⟩,⟨2,0x296de388bbb284a3deeec2,0x110201010001,[.raw 2 0x35fddfd 36 0x1390201c83c01963b01e13501fa331932642f022a0327281b141932181416500e03a91b]⟩,⟨2,0x5b5f300ae8f775d5ac6ce,0x111011200011,[.raw 2 0x3575ff5 33 0xa3737345a33032701f0231e1f021e3a1d0a1c20190a160a0e0e0d01b41b012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t753.length) := [(0x1c2bde0be49425625f3aca,9,39),(0xa1021084d9e11da952e4cc,13,58),(0x282edeaed253a605e26ab4,14,14),(0x283c3408ae6e7a377ae168,14,16),(0x26639244d5c5ea620c9e70,14,18),(0x15cb92078327757cc480ae,14,39),(0x88a3ac464341ea0971a290,14,43),(0x377c4fbac3da1d3b5d269a,14,44),(0x59f3270555a6a09e1b4126,14,45),(0x352915d4128dc9a4bdb54a,14,51),(0x3a7982caa68a95c9a6e91a,15,60),(0x4a2c1dd5d57f057dda648e,17,47),(0x30e2323cb61b5216722d5e,19,46),(0x4c719df1d451555d029902,19,55),(0x109c6bec7fa7f44fa274988,20,35),(0x15a36284f133802d927e5e,21,47),(0x8a8b5f73adc17ec15e54c8,21,51),(0x26268ecf196eaea2e29108,21,52),(0xa143ad3a58298df81c02e4,21,54),(0x4658cc0086c3498c43c50c,22,31),(0xbee5a021c5b46a9ca35722,22,47),(0xa8699a0a812fc31a06686,22,59),(0x51aa72a24473eeebd6bf34,22,60),(0x22bca4c663b49f6f2d2d02,23,51),(0xd555245f1c7030f343e36,23,54),(0x11d5e2123c486d2a3b25a34,24,35),(0xebbf68654c34574a35f822,24,51),(0x141095654baa480c44d216a,24,53),(0x347c221225f72b0471064,25,25),(0x1d0dd9e83feb4182877c2a,25,55),(0x13e74849583642b7a904a6,25,58),(0x1b4847c576cb2319577aee,26,60),(0x9a46e0c53a1a05fa095eee,27,51),(0x2a0286be7aa8b57d5359f4,27,52),(0x962ccb350c29897d58f70,27,54),(0xb33b36ca5b0bc50278b662,27,57),(0xa6b041471c70db3302000,28,54),(0x468f06f6ab94fb6f61d16c,28,60),(0x1c02e7e542d19ab36e8f28,29,29),(0x9862d16cb2c9212940252,29,39),(0x467a968fa2fcea9403560,29,48),(0x32420152b8d6d974d197dc,29,52),(0x8f86d3718c9b8d8719ab66,29,55),(0xd90634312ca3589b074db6,30,59),(0xda21a85a12f0e6357f13fe,30,60),(0x13d93fcd9bdfbea44b2354,31,45),(0x1622fc765861ca1d3b4988,31,54),(0x80a457278090ebcd588d38,31,59),(0x54b6173af9565ed2b0bf70,32,47),(0x2c1e3679ad81585780e8e,32,52),(0xe97056e3cb71d7a5f8c2fe,32,57),(0xc0c5da71e58ae6f25830a0,33,43),(0x220d00130f91d91c909e48,33,44),(0xc4e7f47b53d819d5236e54,33,51),(0xb6d9e816d6822e3f387eac,33,54),(0x1737fc8f2db0883e96aa22,35,38),(0xfc8a26fd1b93ae7156b96,35,40),(0x170d4813abff2c26f54de9,38,47),(0x3cbb1b4f04279ec19a5aee,38,51),(0xab7e88cbccead0c6da57f,38,53),(0x2b0e6c046596e806b8a69b,38,60),(0x3b0e00768ea0e1e421b,39,45),(0x1d8334b12247f8c0ac505,39,46),(0xd9aeef8148a023d65c941,39,47),(0x49ce58f8f645ff240eff,39,52),(0x10e8342f5ca468d5c5b75f,39,55),(0xc6a1ee8cbd852a49e0002,39,59),(0x63d5a319397f58340a0a6,39,60),(0x28b6176e9ac609ae7f1fa,40,54),(0x32052c6331517e40b2968,40,60),(0xf1e554b4a50f19a1ca579,41,60),(0x32fb08e6666b12692c9dc,42,46),(0x7bf1dea03a31e73ba3d69,42,47),(0x8b69ec49951447b0051d8,42,51),(0x86ba96e239bc24ecaa31f,42,54),(0x1284e39e907d220b9cc8c3,42,59),(0x1fa6dd40b9288d93e72d90,46,52),(0x1b7f84724e19e2b3d519a9,46,54),(0x939f33b5eec015eed1aa5e,46,57),(0xe7625140c67e719260fed,52,52),(0x13a0671255c2c60f2333dd1,52,55),(0xc563c3258af50d9246816,53,55),(0x9fb9940b6368b862405d,53,58)]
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
theorem conclusion : AffineWireTree.Solves t753 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N753

namespace W113Vega13.C00.N756
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t756
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t756.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x54dab3fd7b1f462a44,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c0214370f330530052b0a230221041d0216020e0a0d2315]⟩,⟨2,0x134550e783cde8ef4b0,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013d02]⟩,⟨2,0x1b963aa7d8de76039e4,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02013b020104]⟩,⟨2,0x15082e026830cfaa6cc,0x1001010110002,[.raw 2 0x1f775ff 8 0x13102013d020304]⟩,⟨2,0x3ad15c910ca635c584,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02013b020104]⟩,⟨2,0x45f88f31be57b6cfcc,0x1001210110000,[.raw 2 0x1f775ff 16 0x13b013701350133012f0a013d020304]⟩,⟨2,0xb5d6ce409b5f16fae4,0x100100121100,[.raw 2 0x37df75f 8 0x12b02013c020a04]⟩,⟨2,0x243d410bb38ec8870c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x13b020104012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t756.length) := [(0x27c7828018dd4d219a0,3,13),(0x5d08f916c52684cad38,3,16),(0xa0137743bb6cd07528,3,33),(0x91e4c88d1dc000fe30,3,40),(0x4a5b2b953b31fc31068,13,35),(0x8d47c3dc721e9c9dc4,13,53),(0x15c6343f9e26288acf0,13,59),(0x14426aa3ba56df9fec,14,39),(0x1db25c21115c93e1ee4,14,59),(0x2f36353bf0abf395284,14,61),(0x349d9aa8b183dfcd30,15,52),(0x17772dab6643f714bf0,15,53),(0xd47713d1f8cf7fff90,15,54),(0xd8988d74099d6e64cc,16,59),(0x119df225f4080e5b9b0,18,43),(0xbd5878d4a31e927d84,21,51),(0x154816f7551af4ef08,24,39),(0x5348c73ebac30d3fe6c,24,51),(0x2a77fcf9c841e60ce20,24,52),(0x348f5e0f5b54fb8610,24,53),(0x24c19c11f72f9e55efc,24,54),(0x758b0a11f508fddeb80,24,61),(0xa683f9f4a35eafd168,25,35),(0x1eca539c18cd55e77d4,25,51),(0x2cbe02a9a9e757313b0,25,52),(0x19452755073fa264460,25,53),(0x1210f13ed1c70d86274,26,52),(0x3eea20cd72d47d61554,26,53),(0x1cac4a27782cd927070,26,54),(0x7a5bd569af143fbb90,27,51),(0x20c73cd2cf66ed119c,28,47),(0xb5f027214640121b60,29,29),(0x24592a3687adf04c668,29,47),(0x12f67dbfc5387412d14,29,60),(0x2b67a74424f4e96424,29,61),(0x5bea2e0d74a739d698,30,54),(0x86aa67db489d22f060,32,51),(0x1ed7152e116502dddb8,32,53),(0x1e283df9b1b16dc89bc,32,54),(0x1f5411a488c6bfa1f8,35,35),(0x444ec374ee1088ca90,35,38),(0x4a3371b29eeb8903ec,35,39),(0x63ec3dfa53d5c0ae0,35,40),(0x1d2d5c32b50478b8a4,35,41),(0xe2fc8c5f3d173276dc,35,49),(0x516ed05b0c2abb618e0,35,52),(0x15c2565912a9bb8558,36,46),(0x4ca4a4f8c4de895a,38,39),(0x3e9f494c2bd2e4ea64,38,52),(0x71b7c237e9b7d77502,38,53),(0x1a5cb2fc597d91fa9e,38,54),(0x2a087298002e26fa8c,39,43),(0x16a58817b70490f613,39,46),(0x6bb6699b1fef465f54,39,47),(0x4a009eaf3fb7946e36,39,51),(0x8f97eae5e78076e177,39,55),(0x284768a93854b5443b,39,58),(0x32b3beb63730ee86cc,39,59),(0x1d2f48cd47c764e800,41,53),(0x171e38bcf665d023044,43,43),(0x1fc22b47aededb378a3,43,47),(0x17221d528638d2e6020,43,52),(0x51b385301ab9c74902e,43,59),(0xb798cff2ffc62822ae,44,44),(0x11b9719f485f4d4fa3f,46,47),(0x38f17f120c9ad1892a4,46,51),(0x1c84069cb2a8f2691ea,46,52),(0xbb903645b20d84df46,46,53),(0x392761bd11b4542159f,46,57),(0x25861ac6688413cc650,46,61),(0xd72aec1142d8434e44,47,47),(0x1bbe0f36aa52852fd3b,47,50),(0x6dca1ae0c245bb1431,47,54),(0x28fca7fdc27daf098e8,49,52),(0x31badc07786cea68160,51,55),(0x3fb72e94b99a6f49b88,52,55),(0x2327552e69536faaa24,53,53),(0x5b1cf8b06659bf4522c,53,55),(0x3a0de750df286b51822,54,55),(0x6c50faf9e93d3899d3e,54,60),(0x51bb2e6618bc6ce4f65,55,57),(0x20a574913a878845b8a,57,57),(0x107292ebec94b0f360f,57,58),(0x12a3d58b8b9e8801fd0,59,59)]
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
theorem conclusion : AffineWireTree.Solves t756 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N756

namespace W113Vega13.C00.N757
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t757
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t757.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x26d200843e3d3596242204,0x1001010121100,[.raw 2 0x1f7775f 10 0x13d0202040139020104]⟩,⟨2,0x2f9d398605cd33d426a4,0x1001010121110,[.raw 2 0x1f77757 10 0x13d0202020106013902]⟩,⟨2,0x210d532f3131232de85874,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02013b020104]⟩,⟨2,0x55fd4b4d492d5605471478,0x1001020111000,[.raw 2 0x1f7f57f 28 0x13d0237386e373733552f062a1e232021441f0c1d16101c0e02b117]⟩,⟨2,0xa5857f547a40959d7c708,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02013b020104]⟩,⟨2,0x1b9a768b90b666555939f8,0x110101020001,[.raw 2 0x35ddffd 10 0x13902013d0202020106]⟩,⟨2,0x2f5deae9212eb50b21e6e0,0x100100121100,[.raw 2 0x37df75f 8 0x12b02013c020a04]⟩,⟨2,0x6bee41afb922f26ebd35c,0x110120101100,[.raw 2 0x35df75f 29 0x14343c33232e192d01270a230620041e041d021604100c0d5f19013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t757.length) := [(0x2e19d977b38f7b5555aec48,3,16),(0x26c14fd07aa0e92bad0d8,3,30),(0x932177be77408e1035840,3,32),(0x46141d113627170b0fad4,3,40),(0xe974005f24f512b80e720,3,41),(0x6116374a5fe12880f16fac,13,53),(0x1bc184a4eb147e5a5ef748,13,54),(0x691e3f1cc09e9979dc139c,13,59),(0x23fd22342b454962ec21e0,14,14),(0x2e89226b74a0e46d41af8,14,19),(0x537eef370650ea67b08da,14,39),(0x67109aa3ce88b502e3bd44,14,51),(0xebbe9cea002c7af6b60c4,14,52),(0x5feaf1d189da7a7a43758,16,33),(0x51b4ad023259e9812208,16,39),(0x9c938dde2d9e2fa34ad40,16,44),(0x7547190f3e04ad6cca2ec,16,45),(0x1e3e1c0c7e85aa9fab8c40,17,47),(0x2dca68ad6a5047ada5568c,18,47),(0x12518d96366f83d5fe0390,19,22),(0x6b8103d0c34f8c7083c1a8,21,51),(0x696314d9a66c82aa19b720,21,52),(0x165c71965e2f00d6a3a00,21,53),(0x3e0d528ace85977722b664,21,54),(0xa76596ce97a3b7970ce20,22,25),(0x902a99c65f6369aa18488,22,31),(0x46297482821fa464e03c68,22,36),(0x1c451affb62fa0cef7118,22,42),(0x6c935664f9bfad5f7c60b0,22,47),(0x932924787357dbf6188610,24,35),(0x416c12d80ffc7e2168b264,24,47),(0xa4b4ca0e065545666a3040,24,51),(0x3efe8ff155a44bae2d020,25,29),(0x8b3b5fc321cb8581346114,25,53),(0x409f4ff6dbe8136fc8694c,25,54),(0x202e8775437689c6959584,25,61),(0x24ef0d3fce501f0d01378,26,53),(0x45ba37acfca29939720708,26,54),(0xeaf7b207969bd997d8af0,27,35),(0x2c20b31db793463dac152,27,39),(0x4ba20f211cebdff023fbe4,27,51),(0x54289f7100d026c3d6ef0,27,52),(0x196ac3bb57e4c09d2826c8,29,29),(0x628389a22233b4d614946,29,39),(0x495422323e95c483190e34,29,47),(0x5a2a98fa0f984e7af6cfd8,29,52),(0x54a3290f43aff2b4376930,29,53),(0x16daf1040921b8483d548,30,39),(0x36057cbdff25c61ea0fabc,30,54),(0xe6886323632e38fbb9738,31,31),(0xb468463445024412f36f0,31,39),(0x898256b41ba591dc9c6c60,31,54),(0x108ea4b01f2d8a513c302c,32,53),(0x15af75796132dca761f140,32,57),(0x284cc230f80eed2d0fc7e0,32,59),(0x4da93802747d8daceafe18,33,35),(0x3fe994c11ec94d02e26ab0,33,51),(0x1d9f883838205ee174ae80,33,52),(0x3f8ccde1ff2fbd64ef9c9c,33,53),(0x90a858611612560a146330,33,54),(0x2c6142a697eebfb430ae0,35,38),(0x12297976cff335e28d6394,35,39),(0xcfa5ddc93662267fd734fc,36,46),(0x2dfb376532c6b80742f58,38,51),(0x39235a8a16d44cb499534,38,52),(0x15d0c9149ad5bbd5063888,38,53),(0xc66e0d689753ca0e88fa4,38,54),(0x83d8cbf3dfd4088597e88,38,59),(0x21a6c1f78bfaccdbfc69,39,42),(0x279a2f2a9287e545ea054b,39,47),(0x6ee2e3a1b41f47a778999,39,51),(0x10fbc60313bc42d47c1d81,39,55),(0x19b35665c2b84ed36dc56,39,57),(0x1687556b5d24a52646b4e,41,53),(0x3554f38d5fa042496b9a4,42,51),(0x42439235fdaa66fe2f1ce,42,53),(0x2e94adb39840b8d076c93e,43,47),(0x2b6986b3ed9be634c1c546,46,57),(0x54b6b60fb3a11705773336,47,50),(0x3908e3232ca010c7d47faa,47,51),(0x77c88a549c7090697cb098,52,55),(0x1211faaca527462581cf9c,54,55),(0x56a25e5e9e20ff3b931084,57,57),(0xb5ac43d49c09c945366e9a,61,61)]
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
theorem conclusion : AffineWireTree.Solves t757 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N757

namespace W113Vega13.C00.N758
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t758
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t758.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x5e9fb,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c0214370a3305300a2b0a23021f041d0216020e0a0d2315]⟩,⟨2,0x2ea20,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02013b020104]⟩,⟨2,59398,0x1001010210001,[.raw 2 0x1f77dfd 10 0x13102013c0206020106]⟩,⟨2,97115,0x100100121100,[.raw 2 0x37df75f 8 0x12b020137020c04]⟩,⟨2,19913,0x1001200111010,[.raw 2 0x1f7f577 25 0x135020a3c0a3b05380a37053605330f2f061f021b020e1415]⟩,⟨2,93310,0x110101201110,[.raw 2 0x35ddf57 10 0x13c0206020106013102]⟩,⟨2,0x2507d,0x1001001211001,[.raw 2 0x1f7dd7d 16 0x13602013c013b01370133012f04010c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t758.length) := [(10202,0,0),(21295,0,1),(20774,0,2),(21402,0,3),(21694,0,4),(21786,0,5),(22213,0,6),(21771,0,7),(21246,0,8),(20658,0,9),(21719,0,10),(21127,0,11),(20781,0,12),(10795,1,1),(21519,1,2),(21163,1,3),(21107,1,4),(21781,1,5),(20894,1,6),(21538,1,7),(21193,1,8),(21557,1,9),(21852,1,10),(20480,1,11),(21238,1,12),(52383,1,39),(0x8be88,1,53),(10015,2,2),(21330,2,3),(22094,2,4),(21916,2,5),(21075,2,6),(21969,2,7),(20748,2,8),(20412,2,9),(22183,2,10),(21293,2,11),(21125,2,12),(10692,3,3),(21410,3,4),(21170,3,5),(21569,3,6),(21325,3,7),(21610,3,8),(21502,3,9),(21189,3,10),(21379,3,11),(21115,3,12),(0x146ba0,3,13),(0x1394a4,3,53),(10246,3,58),(0x9ff35,3,59),(10412,4,4),(20934,4,5),(21397,4,6),(20999,4,7),(21780,4,8),(21860,4,9),(20837,4,10),(21589,4,11),(21511,4,12),(10832,5,5),(20261,5,6),(21203,5,7),(20830,5,8),(21612,5,9),(21599,5,10),(20757,5,11),(21973,5,12),(10404,6,6),(20948,6,7),(21801,6,8),(21577,6,9),(20562,6,10),(23144,6,11),(22002,6,12),(10471,7,7),(21191,7,8),(21633,7,9),(21046,7,10),(21546,7,11),(21972,7,12),(0x1330e5,7,60),(10659,8,8),(20841,8,9),(20879,8,10),(22869,8,11),(21751,8,12),(10209,9,9),(21653,9,10),(22059,9,11),(21571,9,12),(0x51e287,9,36),(0x55ca5,9,51),(0x121daa,9,52),(10740,10,10),(20866,10,11),(22006,10,12),(10372,11,11),(19488,11,12),(9955,12,12),(0x385e1,13,53),(70513,13,60),(10234,14,39),(0x2b22a,14,47),(35757,14,52),(0x64f4c,14,53),(0xf3ada,14,60),(0x25be0,15,60),(10787,16,53),(0x235d5,16,58),(0x19251,19,58),(0x2cf54,20,60),(21232,21,60),(6462,22,22),(0x3c808,22,44),(0x1afad,22,47),(65346,22,51),(83274,22,54),(0x2a5fd,24,53),(30578,24,59),(0x44827,25,55),(5320,26,39),(0x2f445,26,54),(0x6b529,27,51),(0x3ee87,27,54),(9652,29,29),(0x10a3d4,29,35),(17686,29,39),(0x71e81,29,54),(0x96264,29,55),(0x563ee,29,57),(0x1b1da,29,58),(0x2caac,30,60),(99296,31,43),(0x4316e,31,44),(0x662f5,31,46),(0x18b9e,31,54),(0x7e97a,31,58),(0x9c11f,32,60),(61647,35,39),(0xe077d,35,52),(0x4609cd,35,58),(0x293349,35,59),(0x2822a8,36,43),(0x380af7,36,55),(14320,39,43),(37178,39,53),(5660,40,58),(25507,41,60),(0xf44a7,43,52),(0x2cd102,43,53),(0xf537f,44,54),(0x2c961,45,54),(0x114096,46,51),(0xc4766,46,53),(0xc273e,46,54),(0x3e196,47,47),(0xbacb9,47,51),(0x6074d,47,52),(0x15a409,47,54),(0x7598e,51,51),(0xe8077,51,54),(0x8b15f,51,55),(0x762ef,52,58),(0x2aedf,52,59),(0x2bd32f,53,55),(0xa2233,54,54),(0x220a3d,55,59),(0x184870,58,59),(0x335a3,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1077,![20,-7,40,-5,-23,-10,2,-11,24,39,-14,-29,-12]),(1070,![22,6,14,3,-11,-13,-30,-17,-11,3,-14,35,40]),(1094,![22,-18,-29,-2,7,-9,-40,15,16,11,11,-3,-13]),(1413,![2,-23,-13,9,11,-30,33,-5,29,3,-27,40,-14])]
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
theorem conclusion : AffineWireTree.Solves t758 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N758

namespace W113Vega13.C00.N759
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t759
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t759.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x8855e,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c0214370f330530052b0a230221041d0216020e0a0d2315]⟩,⟨2,6252,0x1001010211001,[.raw 2 0x1f77d7d 12 0x131020304013a0206020106]⟩,⟨2,29466,0x1000200110100,[.raw 2 0x1fff5df 33 0x12f022d3832374b35643469330427341f521d0a190c17280e020d03f40301ff1b]⟩,⟨2,0x28c89,0x100100121100,[.raw 2 0x37df75f 8 0x12b020137020c04]⟩,⟨2,71309,0x110101200110,[.raw 2 0x35ddfd7 12 0x13a02060201060131020304]⟩,⟨2,0x28e46,0x1001001211001,[.raw 2 0x1f7dd7d 25 0x13602193a14370f33052f052b041b04190a10020d1e012815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t759.length) := [(7752,0,0),(18756,0,1),(17669,0,2),(17419,0,3),(16880,0,4),(17751,0,5),(17237,0,6),(17133,0,7),(18992,0,8),(17630,0,9),(17242,0,10),(17257,0,11),(17362,0,12),(8015,1,1),(17587,1,2),(17391,1,3),(17538,1,4),(17361,1,5),(18121,1,6),(17269,1,7),(16354,1,8),(17062,1,9),(17548,1,10),(17373,1,11),(17212,1,12),(0x1b3c2a,1,44),(9541,1,53),(8871,2,2),(17393,2,3),(17117,2,4),(17568,2,5),(18466,2,6),(17652,2,7),(17541,2,8),(17441,2,9),(16727,2,10),(16796,2,11),(17051,2,12),(8709,3,3),(17428,3,4),(17391,3,5),(17383,3,6),(17413,3,7),(17366,3,8),(17386,3,9),(17397,3,10),(17383,3,11),(17402,3,12),(67831,3,13),(0x557c5,3,15),(0x84679,3,19),(0x56c6a,3,20),(0x1727ad,3,23),(0x6ccf2,3,26),(0x6946f,3,27),(0x72c4d,3,30),(0x292ef,3,31),(28031,3,41),(8687,4,4),(17488,4,5),(16927,4,6),(17611,4,7),(17645,4,8),(17592,4,9),(17304,4,10),(17685,4,11),(17562,4,12),(8600,5,5),(17318,5,6),(17150,5,7),(17216,5,8),(17304,5,9),(17593,5,10),(17472,5,11),(17458,5,12),(8225,6,6),(17090,6,7),(17824,6,8),(17638,6,9),(16951,6,10),(17270,6,11),(18429,6,12),(8120,7,7),(17519,7,8),(16935,7,9),(18725,7,10),(17812,7,11),(17245,7,12),(8154,8,8),(17217,8,9),(17207,8,10),(17258,8,11),(17417,8,12),(8518,9,9),(18075,9,10),(17374,9,11),(17084,9,12),(0x49b131,9,36),(0x32b03,9,52),(0x18f986,9,54),(8166,10,10),(17543,10,11),(17884,10,12),(8638,11,11),(17237,11,12),(8265,12,12),(768,13,39),(0x1edff,13,53),(3634,14,39),(0x3f51e,14,52),(0xb3c5f,14,53),(62016,14,54),(0x60df6,14,58),(0x6fd64,20,51),(0x1bd30,22,44),(0x57abc,22,47),(0x1a29b,22,53),(0x3987b,24,51),(0xa58c0,24,58),(0x34767,26,36),(14569,26,39),(0x5fc54,26,54),(0x3d709,27,58),(0x3041c,29,35),(20756,29,39),(67941,29,48),(0x526e8,29,51),(0x4da4e,29,52),(0x4d39b,29,53),(0x4f7c4,29,54),(0x69b3e,29,55),(0xbda7f,29,56),(31332,29,57),(0x52677,29,58),(0x40dab,31,35),(0x964fa,31,43),(50547,31,51),(75069,31,55),(0xa7012,31,58),(97712,35,39),(0x21a76,35,45),(0x1c326c,35,52),(0x1114e4,35,53),(0x1e6729,35,57),(0x30383,36,43),(0x3e691b,36,55),(9828,39,43),(9898,39,51),(4043,39,53),(45654,39,55),(0x42034,43,52),(0x209784,43,53),(80219,44,51),(0x57084,45,51),(0x6ed98,45,54),(0xe4e87,47,47),(0x2cfc19,47,51),(0x2bec2d,47,54),(0xf2922,47,58),(0x3526b,48,52),(40224,51,51),(0x47d8a,51,52),(53298,51,58),(0x20ce61,52,55),(0x47530,53,53),(0x3a5267,53,55),(0x1744b4,53,58),(0x103678,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(60656,![3,-1,4,0,-2,-1,1,-1,3,4,-2,-4,-3]),(122,![23,-4,25,0,-7,-16,-40,-15,-12,15,-13,34,40]),(2696,![26,-5,-19,0,3,-1,8,40,-22,13,-31,-5,2]),(631,![40,-29,5,0,12,-11,18,-20,-27,-18,26,0,-14]),(0x1c29d,![1,1,4,0,-2,0,3,-2,1,0,-1,-2,0]),(106,![12,7,40,0,-17,2,25,-17,10,-5,-14,-19,1]),(2542,![8,9,17,0,-1,-5,-40,0,-5,-1,0,-9,29]),(588,![21,-40,2,0,-3,10,5,12,-23,0,-14,0,9])]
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
theorem conclusion : AffineWireTree.Solves t759 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N759

namespace W113Vega13.C00.N767
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t767
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t767.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x901a91c49b22bc2ebcc2982,0x1001020111000,[.raw 2 0x1f7f57f 25 0x13e021e3d1e2f012a0a21181f0c1e021d161b020e0a0d7315]⟩,⟨2,0x14e806ced34df80fd89f1db0,0x1001010211000,[.raw 2 0x1f77d7f 25 0x13e021437052f0f2e012a282304210a1f0a1d061902152315]⟩,⟨2,0x6658a3ef2ac9459f3cf949a,0x1000200110100,[.raw 2 0x1fff5df 29 0x12f0203903e7d3b4b347d3302280d2702a21f02841d64165012058a15]⟩,⟨2,0xb11815c88491d19ea6b884c,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b0201340206020106]⟩,⟨2,0x4fecd50c02ae9fa319965de,0x1000100121100,[.raw 2 0x1fdf75f 17 0x12c02053e05390a23041f041d020d0a0d]⟩,⟨2,0x44c3ee64c04ef1d7ea3b618,0x100101211100,[.raw 2 0x37ddd5f 10 0x12b0206040134020104]⟩,⟨2,0x2601803de6ad84607f21952,0x100100121100,[.raw 2 0x37df75f 8 0x12b02013b020a04]⟩,⟨2,0x33558b63d68b2605fc1b0ec,0x1001011020011,[.raw 2 0x1f75ff5 29 0x13b02053e05370534142e052d1e2b0820061d04160410020e060d3219]⟩,⟨2,0x67eddf9bde78d2255474670,0x110101020111,[.raw 2 0x35ddfd5 24 0x233d3739232f032a50210e1e1c1d060e080d01b413013e02]⟩,⟨2,0xa83b27581dc8646cbdca1c,0x110101200111,[.raw 2 0x35ddfd5 25 0x1437052f0f2e012a282304210a1f0a1d061902152315013e02]⟩,⟨2,0x2c38b18be94a4b4021fbd6,0x110121000111,[.raw 2 0x35ddfd5 25 0x1e3d1e2f012a0a21181f0c1e021d161b020e0a0d7315013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t767.length) := [(0x82f4f53d12d6c85d2ab0408,3,13),(0xaff33acc27af11c4c443280,3,41),(0x8c14e930c922a4d0022a80,13,13),(0x176f4387a38e4e99f99fc44,13,22),(0x2401519688d5759317309b8,13,33),(0x9fe43ad30cbd356fa046e64,13,53),(0x198fd074272f0f1f49148c8,13,54),(0x2d10417cac80b41589c3bec,14,14),(0x18ff73df9d8df58db61734c,14,29),(0x1ba9df2d984b52ca1d184e,14,39),(0x140f89d2a7c4696e9084112a,14,55),(0x2144fe3661d8a7cc84d7d70,15,29),(0x83922495b9eb482ae12938c,15,54),(0x14a59bbc37a2a20663fb2960,15,55),(0x4fdb327bc2dc2003027ead4,16,22),(0xa70c1961c216e6ab2aee0e8,16,33),(0x987af55d51756eb2f9b965c,17,55),(0x561b65a63f0293b0f2d311c,20,21),(0x3026a6a70a8d0a6eb4462e4,20,35),(0x563d67fcb54826986ea0b0e,20,46),(0x728ab203d20de732e1cdd50,21,21),(0x662bcef79d95d16fabb4b04,21,22),(0x2e7d81253144ef8e0b89d18,21,29),(0x8cf230a4e274e409be5e3c8,21,52),(0x2f4b919d1325bd93b3f5154,22,25),(0x28b3a2451312802833783d8,22,30),(0x6ca931002abbd0f9950d114,22,33),(0x839e9bcefe9145e6b89702,22,41),(0x6b438df1c2edb194a79e9ae,22,47),(0x4442d6785b781ee7dca2238,24,25),(0x49a383fae3e72fcf99ed68c,24,35),(0x1effa17d3af43142032c5456,24,52),(0x61578ab21cc514890a1c5c8,25,53),(0x44a5c8883271e03e448d8be,25,54),(0xef1b89dbdc7404757ccbe78,25,59),(0xe350a71ded403e4dec61e64,26,29),(0x2e4eb0931da1e6bdff3c9744,26,55),(0x1a9d71093f6b6f5c056ba1f4,27,51),(0x291b626e1f6d7835411bb12,27,52),(0x53c412297d66dddae292a04,28,31),(0x8d262dc09b056d28bee8c6a,28,47),(0x868be8274eaf2bf658c000e,28,59),(0xa2480d46c48fb82598134a8,29,29),(0x9b039a41411b62df3c4cdd8,29,32),(0x2d81fad09da20bf29852d0c,29,38),(0x15cd036816814c7010714ac,29,39),(0xcc80618e480f6b7e171b5c,29,41),(0x28d7e9b0fe3c6c872e7fd36,29,42),(0x4a4045d3d17c4a792a919d0,29,57),(0x1dab44e680d2ed4e94d7060,30,31),(0x17a81d467aedde371979bc2,30,39),(0x21c46d345b704cd6fb308b40,30,54),(0xbfd7fdcf91aa8f8ef8c4ed8,30,55),(0x634a90725e2d41948b6a41c,31,31),(0x3d538f8f94aee1d0f615ad2,31,39),(0xc53a9717d7a694e53f1f5d6,31,51),(0x17dc60a48765d9c9e93ccbc0,31,52),(0xc02b69e7b6a3e0b495bb608,32,53),(0xa130a5ae14f42edcaa06df8,33,33),(0xb0e55acf41937c41b14aee8,33,35),(0x235bc8ce06066422df686,33,39),(0x1419c7f52fcb54e62175981e,33,54),(0x5efe841ff6d222836392116,33,55),(0x81773fe447c9ea4931ef4,35,38),(0x61cbb760ee356f8894c80d2,35,40),(0x1c545c70a6c2b90a80c8ff6,38,52),(0xa4d86232dedb6c2c24130e,38,54),(0x6b4ad698c67e9785c6d9c17,38,55),(0x400b7962d1814c625db52b7,39,47),(0x713ab44baf1df36f5fa6c5d,39,57),(0x19169c8fbe842c28c339dc1,39,59),(0x138e339440598bc68a9f643,39,60),(0x136e5c3c1433c7e388b0078,39,61),(0x1b02e1276559f87702f23fd,40,46),(0x2c44c09ebf0ae8b43c77416,40,59),(0xe51282c732e641827b3c33,40,61),(0xd867b989b9a5c4492fb95d,42,47),(0xe773efc6126bfeeb5104fe9,43,55),(0x10aff3e0616f859351c2fb80,47,54),(0xf2c7e3ef9d0e3f48c1a6fad,54,60),(0x15489b3ca114fa06ddc9e388,60,60)]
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
theorem conclusion : AffineWireTree.Solves t767 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N767

namespace W113Vega13.C00.N768
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t768.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3534b9b72f9c568b95b4,0x1000200110100,[.raw 2 0x1fff5df 25 0x12f024b3b19344b33022803271e1f3c1d141601c803019613]⟩,⟨2,0x31c63a8beba1dbc5a3c4,0x1001010110200,[.raw 2 0x1f775ff 8 0x13902013e020304]⟩,⟨2,0x4e2a582d5238b49beb7c,0x1001010110002,[.raw 2 0x1f775ff 8 0x13102013e020304]⟩,⟨2,0x1e1ec52738001b227ca8,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013e02]⟩,⟨2,0x11dd67a8401ea32a2884,0x100100211100,[.raw 2 0x37dfd5f 31 0x12b02053e053d0a3b05361434052e01270a230421021f021d04190a01191b]⟩,⟨2,0x11b345f79103c2cc2dd4,0x100101211100,[.raw 2 0x37ddd5f 12 0x13e013a012b060134020104]⟩,⟨2,0x1ac097842b9e86eac9cc,0x1000100210100,[.raw 2 0x1fdfddf 31 0x12f02053a053614341e330a3001275a23101f161d08190816080d5a03411b]⟩,⟨2,0x41de497adc10d5899544,0x100100121100,[.raw 2 0x37df75f 8 0x12b02013b020a04]⟩,⟨2,0x99cbe3ad3e500240ca4,0x110201000111,[.raw 2 0x35fdfd5 28 0x13e022d3c283b053a05374b352d34283305320128021d1e18019b17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t768.length) := [(0x11597f2225aaaa61ae00,1,39),(0x18c3c694218f253eb158,3,38),(0x4460ca33c8660948b04,3,40),(0x5da6143637e06d604770,9,27),(0x36bc7317b1ac595b8544,9,51),(0x1c9e64a74c54b73a5da8,13,13),(0x2d7fa8434b182ab08a8,13,29),(0x4032c833da3ce2642298,13,53),(0x43572fe0d3d83380a9a,13,54),(0x177cbae751069ecef0a0,13,60),(0x8a94081a95fb996a5b0,14,14),(0xe1bdf333d151ceb3f728,14,55),(0x15b6916d11fa6d3a5a54,15,53),(0x17a44485185e940ec8b6,15,54),(0x7b2eddfd68081f8e2a0,15,55),(0x122af7ef9c64e78985c,16,53),(0x2437e11b0daef790cd0e,16,54),(0x141af3bf6cd351c93114,20,29),(0x23ef34c5045a67a08e08,20,52),(0xc53c03b2e5f9e0c7808,20,54),(0x4a0c934706d8c1cecefe,21,52),(0x21e80933a65491976f8,22,22),(0x1f50b58f65964e57d10,22,24),(0x783fa66c0d413ba388c,22,51),(0x14de8926ecb9f5d3a8e4,24,29),(0xb1532602db809e87f1b8,24,35),(0x1b3f6cb5614f23b48c,24,39),(0x7cde663dac9f4d146a84,24,51),(0x375639079c1e5af97d0a,24,52),(0x42a68a28277ee0e4e91e,24,54),(0x209504d6598dcdb97e78,24,55),(0x186386e4873cf81be1a0,25,29),(0x287befcbd6e3cd2ceaf6,25,52),(0x5973ae068928dbd36ecc,25,54),(0x1a3b251d57487b76b260,25,58),(0x5848a6f80a3e50b7038,26,29),(0x6f66061e3483e65639dc,26,52),(0xba7decdc370a4ec8a370,26,53),(0x242992ddce4a461cc13c,26,54),(0xcdf40d570953fe06a68,27,27),(0xb8fdcae4d6b058a0a64,27,29),(0x6f8b8e9d1253df6f5b78,27,51),(0x21a4a47a07e02b91be26,27,52),(0x4b186c5d95651569b7ec,28,59),(0x1b9da17f8258f39458ec,29,29),(0xbd87a42b332fe8a4b3c,29,38),(0x104e5497d80e02fa118e,29,60),(0x676e6d730ffd3e74ee72,30,52),(0x28693d2fd1b1a858d1f6,30,54),(0x33de0a4c9c08f8018280,31,31),(0x817f82f3bcb8d6ceef2,31,39),(0x7f5efa2319c3e03c89d0,32,53),(0x2be81b6e8092e6d02cfc,32,59),(0x156e502a9d4d9344874,33,39),(0x97501858b1132f8ea3a4,33,55),(0x18f0fc40b442a57413a4,35,38),(0xc04ebaec1cc1d7f7406,38,52),(0x152343b1cace9a25eb9c,38,55),(0x866c53fe9512c0076b,39,39),(0x1919b5547f7efc9ac16c,39,46),(0x55cf68f4372e4e1c990,39,47),(0x1127415a2b0d902056dd,39,51),(0x16e19b82326832a03b50,39,57),(0x2076f0c6a6ad4ec28deb,39,59),(0x5a80538b3a53ae38ff4,39,60),(0x53a125b9c8f3ad23ac6,40,46),(0x59be1a3da0bdf8333ee,41,46),(0x69d3d1aa3bc5263ab98,41,52),(0xa3db260549aa9f51002,41,53),(0x5c4b812d2afd7a7768e,41,58),(0xd5d5ad4c7917336545a,42,59),(0x4d37bcc7728d6a4022a2,44,55),(0x6ea4c95a180305eccd2f,46,52),(0x7e3cbee2b04d5db1970e,47,47),(0x4df2644fd8215533dff4,48,57),(0x40818b3e37443576675e,51,51),(0x37fd3de2784543e3e3dc,52,57),(0x16ea5ce28403dd5858ae,53,53),(0x80edb475bae9ca95f751,54,57),(0xe33d85485fb1b8b90d2b,54,60),(0x50889a5fd8844e5840f2,55,56),(0x41eb8b648cbab059f69a,55,57),(0x12fb51c9643eb0cd024a,60,60)]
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
theorem conclusion : AffineWireTree.Solves t768 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N768

namespace W113Vega13.C00.N769
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t769
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t769.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x51d2668e42229c69e0c44,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12f02013d013b012d022308]⟩,⟨2,0x151378ecfdbe73c7405f8,0x1000200110100,[.raw 2 0x1fff5df 25 0x12f024b3b19344b33022803271e1f3c1d141601c803019613]⟩,⟨2,0x7b16f9fdcc11d807846c4,0x1001010210001,[.raw 2 0x1f77dfd 10 0x13102013d0224022306]⟩,⟨2,0x4b956f9715730e7ef1458,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b0201340206020106]⟩,⟨2,0x3ff4c9b6b3c73422c25c,0x110120101100,[.raw 2 0x35df75f 29 0x14343c33232e192d01270a230620041e041d021604100c0d5f19013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t769.length) := [(0xfe72add68d4ffebe0f24,1,39),(0x8dcf5eb991732bc0120,3,41),(0x2519a578e197a6ce0168,3,42),(0x8e3ffe8c9178d81a5680,13,29),(0x28639b790394ef8e745c0,13,33),(0xd28ba2c5f8de6f093c520,13,55),(0x2245ce7ad107bbde8d0a8,13,60),(0x5ac0c17d4cc00e200268,14,31),(0x21182919d5ace9b455338,15,29),(0xecd348093116b150a04,15,53),(0x18712998f37f166ef0968,16,46),(0x12fa0b9a203bc359d306a,19,59),(0x327d243644e254190ddb0,21,46),(0xaf5efae7e5c16a8024d0,22,22),(0x1c6eb07b912288fb412a0,22,45),(0xbec5ab8382773f33b00f2,22,59),(0x30cce4c2d9bf2a17e9564,23,52),(0xe9108d716fc87293986c,23,59),(0xeb812a193c21d63730e0,24,25),(0x22bbd4d0f7f601d8b51c0,24,29),(0x488d413e76ad92fd20f30,24,31),(0xa9a5085c4546964334d0,24,53),(0xe4ecca0fea98c132d138,24,54),(0x6942fc559d76375c44994,25,46),(0xd5638a847c0fb65cf118,25,53),(0xb5a5d0b2ce6b9e6863cac,25,59),(0x430eadbc47a0af2e16d4c,25,61),(0x222c79798a3edb7fd9d68,26,29),(0xc4c0d2c904c54df7cc03e,26,52),(0x7f8aac490865de8431d3c,26,53),(0x482d425312e5230d75a20,26,54),(0xcdca3a67a8efe02c33e98,26,55),(0x1553ad434193203731454,26,59),(0x5bb5e384e301ba903b624,27,51),(0xbc7b7cd7e94a537f3974a,27,52),(0x1eea4b2a718867e7a5074,27,54),(0x7bad6cfc0e38ebee7d830,27,61),(0x6455bd11be9f796917eb6,28,59),(0x6635425c36510f4ec818,29,29),(0x1c36e246f5928ebf527c,29,38),(0x9f5ef23ce1426e92e90,29,40),(0x9b48f0cc9172578b59c,29,41),(0xaf5853f085c1abc9d08b4,29,43),(0x307804071432f4d44a178,29,48),(0x579651edc00f03b2401fc,29,53),(0x32773e4337d451fc9bf48,30,47),(0x5977ff945a647fd5701f6,30,59),(0xb5f984b22f6b4ec97da0c,31,51),(0x1a2a3a12f3e7aab1922de,31,52),(0x1c059097249fd2a662440,31,54),(0xaffd4ded9b436e953dcae,31,61),(0x6550f938a8155f24ee600,32,46),(0x47d4645f3f7932e99d260,32,52),(0x70e39d39ea79c37ca1ac0,32,53),(0x2ac43efe7740f84b96bcc,33,55),(0x31310a88c772e6aeb3000,35,39),(0x166ae47707e523c0e86b94,35,44),(0x168b2af64719b8aac6f01c,35,60),(0x808e3706bbdc9f6c9c9b4,36,60),(0x82fc731b27400dd1f1c8,38,54),(0xe7f0ac8f2d7821a1e20e,38,55),(0xff19e2ba45101ed92ae,39,39),(0x15239facb8fed08eb748a,39,46),(0x388263d388a2ef57d25,39,59),(0xb8b3244e600e27c1966,39,60),(0x7823cd45ff4c4ecd704b,39,61),(0x10767db9e76639a11315,40,52),(0x6239a57311bfdc3ff496,41,46),(0x9a9d4f502a6ad584183,41,59),(0x10506a907a71e23e0b695,42,59),(0x690c14fc6531a87c0f46e,43,53),(0x1a0af446d0b8c733bb0eac,43,55),(0x7c69d502fb69a06a913e2,45,52),(0x7b6b6da25ce167479d27c,45,54),(0xa41aebdbdf215322d7d0,46,46),(0x702ad157a447e0de65ca6,46,52),(0x8e93abac1664015a959f2,46,53),(0x85c0d6cfc4bc4beea6c4a,49,52),(0xd2f639d3dc626c0dd2ade,51,51),(0x25f97fd339a0a7f090099,51,61),(0x38642e03dd8ecd3777076,53,57),(0xb3835460715883bd5ce80,53,60),(0x4300a7d95a69ad0bdaa52,54,57),(0x322746ad52b3749a026fe,54,60),(0x1168b7b103686f8c2f2430,55,56),(0xbc076fdcf38cf1a80a3d6,55,57),(0x5218d0f02c19d39e7eca,55,60)]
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
theorem conclusion : AffineWireTree.Solves t769 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N769

namespace W113Vega13.C00.N771
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t771
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t771.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x42ff24f2d75519acfaf8f4c,0x1001010120100,[.raw 2 0x1f777df 10 0x13902013d0203020106]⟩,⟨2,0x1110dcd03acc29d146e880c,0x1001010121100,[.raw 2 0x1f7775f 8 0x13802013d020104]⟩,⟨2,0x503f0ce844c71ed41286926,0x1000200110100,[.raw 2 0x1fff5df 25 0x12f024b3b19344b33022803271e1f3c1d141601c803019613]⟩,⟨2,0xf0332a2552e640e36560aa,0x1000200111100,[.raw 2 0x1fff55f 26 0x12c024b3b32344b330129012803271e1f3c1d0a1b0a1601af15]⟩,⟨2,0x1cedd73a1ae76284eeba72c,0x1001010101112,[.raw 2 0x1f77757 24 0x373c373b373301270a1f141a20160a123c0301a013013d02]⟩,⟨2,0x67265908c04a064b346debe,0x110201010001,[.raw 2 0x35fddfd 30 0x13d0201af3c01af3b02933501af33042a0b276e1f281a6e18461405d515]⟩,⟨2,0x8ffce700fd283903f38fa,0x110101010002,[.raw 2 0x35dddff 24 0x13d02373c373b373301270a1f141a20160a123c0301a013]⟩,⟨2,0xa2782834c38f324249881c,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b02373d0a3c1e3b0a3623340f2e03271e23081f10190c1632015019]⟩,⟨2,0x3f92a301d0032cca730b41e,0x100100121100,[.raw 2 0x37df75f 8 0x12b02013b020a04]⟩,⟨2,0x40e0afae4e98219c64fb8,0x1001021010011,[.raw 2 0x1f7ddf5 29 0x13b0214343c33232e192d01270a230620041e041d021604100c0d5f19]⟩,⟨2,0x59e5cc3d41ca57a14bbc22,0x1001011020011,[.raw 2 0x1f75ff5 31 0x13b02193714345f2e192d01822b01270a231820121d10160810240d01c819]⟩,⟨2,0x2128be140098b053f6dce74,0x2001011010011,[.raw 2 0x3f75df5 8 0x13b020137020a04]⟩,⟨2,0xe29fda837b1e44b2505ca0,0x1001011010012,[.raw 2 0x1f75df7 27 0x13b020a3d053c0a370533052e052d0a23021f021d021c04161417]⟩,⟨2,0xfab4e9c4cb7ee523a8f49c,0x10100111200,[.raw 2 0x3ddf57f 19 0x12e02053c0f3b05370a3305300221080e140f]⟩,⟨2,0x1e98326c7b7bab59a4d8fe,0x10100121100,[.raw 2 0x3ddf75f 19 0x12e02053c0f3b05370a3305300221080d140f]⟩,⟨2,0x11b3e9c089885c6a4e0aa3c,0x1001001110002,[.raw 2 0x1f7d5ff 12 0x13d013c013a06012d020104]⟩,⟨2,0xbee2bc3fda06dd57ccbfe2,0x110120101100,[.raw 2 0x35df75f 29 0x14343c33232e192d01270a230620041e041d021604100c0d5f19013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t771.length) := [(0x12a51a3bab35a3c2405ae8a,1,39),(0x50107d3cf24e549b3dabd0,3,38),(0x4241eba71b3992c80abe34,3,40),(0x3775b37b0599ac1049c82be,3,41),(0x23a3b5cc0a95b4c97f2ddc,13,13),(0x264ef280a39e0ce53631f6,13,40),(0x8a42f1e2bf427e90ff52fd2,13,55),(0xf7d1720db2a4662592d5ac,14,14),(0x14c1b147be93c3690192960,14,25),(0xa6f13675cf019b11e9ab1c,14,31),(0x11adca14e2cd27bd6722e8,14,51),(0x447436dece57b70832bd3e0,14,52),(0x3fef25bf7572917a33e4882,14,55),(0x5e461e4964d976286e293ae,15,52),(0xe708c6a98e1559173517a80,15,55),(0x33e03b022162023d45d9dba,15,60),(0x4a7c420654cfea18b0ca792,16,56),(0x1c4f0761c8e277cd083419e,16,60),(0x3b898cd3d95fc4a9b4172b0,17,55),(0x8d26512ea86aa8e5a3a7e4,21,31),(0x2dd09d41721f8845d9ea996,21,52),(0x3d172b9a93dc4629b146040,21,60),(0xe22f7fc6e0345e6f7d18d4,22,31),(0x2398c92157223189a2aefa6,22,45),(0x2d050dc2e7cbe7aed3836c4,22,51),(0x16be7f7450f8734bb49f05bc,23,35),(0x2e73ba8d4dadf614d228452,23,58),(0x2bc048a98d70467e0cfeedc,24,25),(0xa52794ce225b6b25ca5d08,24,30),(0x4a83a11250d6c63e1c6e1da,24,51),(0x40597625b59ce7e11261b12,25,60),(0x5253436ee66d1af17840c60,26,55),(0x7ea55d7b43b75a428c44e8c,26,58),(0x1b1006f7e5dfddd129ed7fc,27,30),(0x8c584078e2df4ebb4bd290,27,31),(0xc44c3534029ba7987b05982,27,51),(0x2d88a4f984439cea13be468,27,58),(0xd0ff8d457fc511a8257680,28,31),(0x2b2f7198b76441b9845e5ec,28,59),(0x39aa2ae423be4552a57175c,29,29),(0x187052d9fe9494b899d93a8,29,30),(0x4da836d8879a1d2587073c,29,39),(0xdc6502e6b08daf6381a744,29,40),(0x44e27c33ec6f5bb0a2eba8,29,41),(0x2f0edec144fffba51f340e,30,39),(0x6ca0d39fe84f2d7399ff8a,30,60),(0x32a5d77331dc3b4e43a9404,31,32),(0x7c47e15394405d727007f4,32,44),(0x80be5d9c952a08ca37236f6,32,54),(0x5f3f93c61d93280fcce89ba,32,60),(0x1ce65e931fd1c4e8fcea28,33,39),(0x59313e0480ce04bbc358652,33,54),(0x9859920e766cd3942a1fcf4,33,55),(0x1d97be9ef6cf9951999788,35,42),(0x1bfeff21efa67dddbac7d0c,38,51),(0xf15c1f2ed2243858dfb038,38,52),(0x3893b3681c9f4ea461cb82,38,53),(0xd0fc092a34bfcd24b6d3bb,38,55),(0x1d02569452bf00312664965,38,59),(0x114970f8a4668f13be1a88,39,39),(0x2178dfe137626f92d4205e1,39,46),(0x6ced4b3d76c86f07b6fe1b,39,56),(0xf144ab3c571751688b11ae,39,57),(0xd3579f650a53eb813f5c28,39,59),(0x16d13358f9ebe0aec0d261e,40,46),(0x27bd4bb8897d74da05d59f,40,52),(0x64fd4d438b309985ca527e,40,59),(0x1b7f339898f8fddd539b42,40,61),(0x3d3b2a9d514b757c8c4357,41,46),(0x14dfa478d0eb91cbbc584e8,41,59),(0x3117dbcc9c1f2c108c254c,42,52),(0x796a57818e077b4c778d4f,42,60),(0xc09306b29b9d2a81ffe6e,45,52),(0xfcbe9d8ac1e2540e0005669,47,47),(0x5b6993fa839bfb56b95dab0,53,53)]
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
theorem conclusion : AffineWireTree.Solves t771 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N771

namespace W113Vega13.C00.N772
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t772
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t772.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3a34f212d6f18792f810,0x1001010201110,[.raw 2 0x1f77f57 25 0x13d02053605340533052f0a240a230220021f041d020d0a15]⟩,⟨2,0x2cb2004453d3acfa9104,0x1000200110100,[.raw 2 0x1fff5df 24 0x12f02643d193b1934193304280127321f3c1d6403019613]⟩,⟨2,0x5188249416dcdea7eb6c,0x1000200111100,[.raw 2 0x1fff55f 30 0x12c02643d01af3b01af3401af330429042807276e1f01b41d281b04a615]⟩,⟨2,0xe7a58bd629f6d6e7284,0x1001021010011,[.raw 2 0x1f7ddf5 29 0x13b0214343c33232e192d01270a230620041e041d021604100c0d5f19]⟩,⟨2,0x399fb1d71a011d0fa9d4,0x2001011010011,[.raw 2 0x3f75df5 8 0x13b020137020a04]⟩,⟨2,0xc61a5b36ac76df07268,0x1001011010012,[.raw 2 0x1f75df7 27 0x13b02053c0a370a340533052e052d0a230421021f021d021c1417]⟩,⟨2,0x1c4fadcf08715ca2d834,0x100100121100,[.raw 2 0x37df75f 8 0x12b02013b020a04]⟩,⟨2,0x4a0be391101140fa4e8,0x110101210001,[.raw 2 0x35dddfd 25 0x53605340533052f0a240a230220021f041d020d0a15013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t772.length) := [(0x1cc0d4d074609aec3e600,3,15),(0x850d3ccbbd2925cf2550,3,26),(0x8b01befcfd1ffc70c30,3,42),(0x153ff40e837c010db968,13,13),(0x2233e6c10d911c7a554,13,29),(0xb392dc7d246a34996e94,13,55),(0x67691457ee24cc774748,14,35),(0x1009bc3357decd28a0750,14,36),(0xea059d6fa8473864954,14,55),(0x991a9da6f701dac15234,15,52),(0x5eaaa2006510d1ac0560,15,55),(0x11ca17809565355020,16,46),(0x3d667c47d4193529c630,23,51),(0x5aa45a7ec7a08e92c38,24,25),(0x24df1d307592b7496b6c,24,29),(0x6f9c28a938620dafb718,24,35),(0x1810ed65067c5674fc1c,24,52),(0x61c0eee08e40831da80,25,27),(0x14ace2c7474fa53ccad8,25,29),(0x3cdc42593a621b10f060,25,45),(0xf6e64ed35b695c64d68,25,46),(0x5fa95cdff20457eb5044,25,54),(0x87cbeff26f1eb2763218,25,59),(0x3fe4ebbbaf3046f3b028,25,60),(0x191ed33b1069e48964b8,26,29),(0x97c64269df8146982234,26,52),(0xa1697cf977feac3aa1ac,26,55),(0x3cb50dac7c35c4ee34d8,26,59),(0x5e55fcc04dfea8b04b8e,27,29),(0x3c9416aae12dc82ec520,27,31),(0xbf8df6ef5274540d0058,27,35),(0x104d8697c4899b26650,27,51),(0x3250b30fc910acab9804,27,52),(0x2073957171e18de4248,27,58),(0x22c798923688daab1964,28,52),(0xfa906a25d3c3456dacc,28,59),(0x38ca5f6bc9242b552684,29,30),(0x20fc27d8c9738df2c59,29,38),(0x3ff520d429794ae2fd,29,39),(0x76438827d6f7876c1ef,29,40),(0x426aa8ad58deaa193d79,29,48),(0x7404ac3e693d9eab5e7f,29,51),(0x1119e41773439cee73ab,29,58),(0x5d8e30404fb9f71f0484,30,59),(0x2a7b1318c88aa6453178,31,31),(0x8a616f864604832973b8,31,46),(0x32f283f6724d7a743fe0,31,48),(0x9e5a5f6c8b0022fd0134,31,51),(0x6529011cedeaa5dd5250,31,54),(0x7d41f99ae6a7a79e9150,31,60),(0x3c81d661d52eebd04068,31,61),(0x145f750f3011db729b28,32,52),(0xe2751b66abbecc558910,32,54),(0x21a4069120893e277b68,33,54),(0xdf349e419c2d6a017fd4,33,55),(0x132719fb617262cc5184,35,39),(0xccbceede102521f23cf0,35,45),(0x182bc072350080c518320,36,46),(0x2542881e062c0f9c0a140,36,56),(0x92b39f6c46b37a5a804,39,46),(0x2f37e76ce39dc72bb34,39,47),(0x185d749f5dfc1256e08c,39,51),(0xa69ff6325132c0b4fe2,39,59),(0xfff270656d7c02b61d4,39,60),(0xe9103547146da8d59a8,39,61),(0xdc33d137f19e7f967c,40,45),(0x1003086f42dbedbf1080,41,46),(0x5820dd15defb529fe6e,42,52),(0xeae52847095676489688,43,52),(0x9a9e9106157ad3bc5e10,44,55),(0x4d4d47c1c698bf48c8e,47,53),(0x1aee99526ddd5a9f7b612,47,55),(0x236356202570d2f3c220,48,59),(0xd4e34cb79655a3be3024,49,54),(0x130e1036a09bf3899c2b8,51,51),(0x45fbdb230068c2512c30,51,52),(0x84d048c2a07c372ca42,51,54),(0x29e8be28f42ccaddb8a2,52,57),(0x4d5a272f655a9c384bcc,53,59),(0x2ff21a1633576178d064,53,60),(0x4e5e1fc43571050e812,53,61),(0x5f088ce5ead1f0725ee8,54,54),(0x1081d7ee8ade28c422908,55,57),(0x4769ce3bc47b385ebc16,60,60)]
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
theorem conclusion : AffineWireTree.Solves t772 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N772

namespace W113Vega13.C00.N773
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t773
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t773.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x1d1fd88b,0x1000200110100,[.raw 2 0x1fff5df 21 0x12f02053a053505340533041f041d020e0a030a11]⟩,⟨2,0x28c472f,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b0201340206020106]⟩,⟨2,0x139036bd,0x1001010210001,[.raw 2 0x1f77dfd 10 0x13102013b0206020106]⟩,⟨2,0x5c415dc,0x110101201110,[.raw 2 0x35ddf57 10 0x13b0206020106013102]⟩,⟨2,0x56deff,0x110100201100,[.raw 2 0x35dff5f 22 0x13b02012a01290128012701261421141a461901af11]⟩,⟨2,0x2437ead,0x110100201110,[.raw 2 0x35dff57 10 0x13b0201040131020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t773.length) := [(0xfd952,0,0),(0x1fba09,0,1),(0x1fb032,0,2),(0x1faeae,0,3),(0x1fb1bb,0,4),(0x1fad2f,0,5),(0x1fa928,0,6),(0x1fb176,0,7),(0x1faec1,0,8),(0x1fb1dd,0,9),(0x1fad5f,0,10),(0x1fac30,0,11),(0x1fb409,0,12),(0xfd764,1,1),(0x1faf63,1,2),(0x1fab09,1,3),(0x1fb36c,1,4),(0x1fae62,1,5),(0x1fac8b,1,6),(0x1fb023,1,7),(0x1fab38,1,8),(0x1fadf6,1,9),(0x1facca,1,10),(0x1fabb7,1,11),(0x1fb336,1,12),(0x2bfd89ea,1,14),(0xd7902b69,1,58),(0xfd8a6,2,2),(0x1fb0a6,2,3),(0x1fb002,2,4),(0x1fadd2,2,5),(0x1fb2f9,2,6),(0x1faee3,2,7),(0x1faedd,2,8),(0x1fadf5,2,9),(0x1fb44b,2,10),(0x1facdd,2,11),(0x1fb22d,2,12),(0x3354c0c4,2,52),(0xfd711,3,3),(0x1fafce,3,4),(0x1fb113,3,5),(0x1faf6d,3,6),(0x1faae7,3,7),(0x1fb070,3,8),(0x1faff0,3,9),(0x1fac9b,3,10),(0x1fb35a,3,11),(0x1fb15c,3,12),(0x1cf6db5f,3,21),(0x10b53350,3,22),(0x1059d3f0,3,25),(0x7b661011,3,47),(0xa38070af,3,51),(0x12d5128eb,3,59),(0xfda48,4,4),(0x1faf1a,4,5),(0x1fab9d,4,6),(0x1facf0,4,7),(0x1fafa8,4,8),(0x1faebb,4,9),(0x1fb004,4,10),(0x1faa07,4,11),(0x1fb394,4,12),(0xfd8f4,5,5),(0x1fafae,5,6),(0x1fb149,5,7),(0x1fb158,5,8),(0x1fafb8,5,9),(0x1faea4,5,10),(0x1fb1ce,5,11),(0x1fab45,5,12),(0xfdbb1,6,6),(0x1fad17,6,7),(0x1fb07d,6,8),(0x1faed5,6,9),(0x1fb4dd,6,10),(0x1fb2c0,6,11),(0x1fb0d8,6,12),(0xfd976,7,7),(0x1fae4b,7,8),(0x1fb23d,7,9),(0x1fa88d,7,10),(0x1fb575,7,11),(0x1fad64,7,12),(0x56a2cf1b,7,29),(0xfd866,8,8),(0x1faf70,8,9),(0x1faed0,8,10),(0x1fb16d,8,11),(0x1fadf2,8,12),(0xfd89b,9,9),(0x1fac98,9,10),(0x1fb259,9,11),(0x1fad64,9,12),(0xfda48,10,10),(0x1faedd,10,11),(0x1fb698,10,12),(0xfdb07,11,11),(0x1fa6e8,11,12),(0xfdb01,12,12),(0x3434736,13,29),(0xf2af9c,13,31),(0x2256348,13,47),(0x23daf623,13,54),(0x1401226f,13,55),(0x2168124a,13,59),(0xf44fbbf,14,31),(0x1d9ccf96,14,53),(0xdcde7,14,54),(0x95b3239,22,29),(0x2fb91b4,22,31),(0x166a764,22,58),(0xefed22,24,25),(0x1733752d,24,54),(0x1e2b02c8,25,44),(0x35cd60f,25,46),(0x27fdfde,26,29),(0x1351b43b,26,52),(0x1003810,27,29),(0x7b7efd8,27,52),(0x8e2f83d,29,29),(0x813c0a2,29,30),(0x623e49c,29,31),(0xcee9e79,29,35),(0x226d038c,29,46),(0x16418591,29,48),(0x96bdc4d,29,51),(0x241db39,29,56),(0x42527b7,31,35),(0x4e1d10,31,39),(0x276b774b,31,51),(0xa01670f,31,52),(0x2dc3c44,31,53),(0x84de6b7,31,56),(0x2151dfd4,31,57),(0x22716ce1,31,59),(0x8fb493,32,39),(0x1987f9c7,32,53),(0x5ea545,33,39),(0x108d98c,33,53),(0xf0228ee,33,55),(0x76d3e65,35,39),(0x5c9096b,35,53),(0x68d8ce0,36,59),(0x45b3475,39,46),(0x33cc63c,39,51),(0x15de676,39,57),(0xd558f9,39,59),(0x231662d6,43,53),(0x226f378,43,55),(0x2307c333,45,54),(0x137747d,45,55),(0x240ae41,46,52),(0x32a84e86,46,55),(0x44bf7887,47,52),(0x6b8dd2ee,47,55),(0xa01fe16,49,54),(0xa502eec,51,52),(0x471481e,51,54),(0x76379530,52,57),(0x18047a4b,54,58),(0x8277428e,55,57),(0x2e49250,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x9704e,![12,1,-21,7,-18,10,-24,37,3,28,-40,27,-40]),(0x1fbc6,![33,-17,27,26,-21,-28,-12,-35,-24,29,-4,40,26]),(0x54582,![40,-30,-21,12,17,2,-22,0,2,-7,10,-27,-3]),(0x6361a,![31,40,8,-29,-2,-13,-11,23,-25,-1,-4,-15,19]),(0x3da2f55,![3,-2,-1,2,-3,0,0,4,3,4,-3,-3,-3]),(7734,![32,11,19,-2,-4,-25,-9,-14,-9,25,-5,-13,40]),(0x9cacddc,![2,-2,-2,3,4,1,-4,-2,0,-1,-1,-1,-1]),(0x54ec6,![3,0,1,-4,0,-1,-2,2,0,-4,1,-1,-1]),(0xc6557,![25,5,8,9,-23,-7,-13,8,-6,40,-14,4,-6]),(0xc0056,![16,-27,18,-40,1,1,-1,-36,-14,-1,-25,19,35]),(0x2437ac,![31,-40,-15,6,7,3,8,11,-9,-10,2,-9,-17]),(0xd02b6,![25,23,-9,3,37,-1,-40,-8,0,-7,-13,-32,11])]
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
theorem conclusion : AffineWireTree.Solves t773 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N773

namespace W113Vega13.C00.N774
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t774
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t774.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x1fad2,0x1001010110002,[.raw 2 0x1f775ff 10 0x13102013a0206020306]⟩,⟨2,0x299b9,0x1001010111002,[.raw 2 0x1f7757f 10 0x131020304013a020604]⟩,⟨2,731,0x1001010110200,[.raw 2 0x1f775ff 10 0x13902013a0206020306]⟩,⟨2,0x2eace,0x1001010111200,[.raw 2 0x1f7757f 8 0x13802013a020604]⟩,⟨2,0x28b34,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b0201340206020106]⟩,⟨2,0x2dcdd,0x1000100210100,[.raw 2 0x1fdfddf 34 0x12f020538323432331e30022701be23221f2a1d14190c16020e0e0d01dc0301871b]⟩,⟨2,0x257fb,0x110101001112,[.raw 2 0x35ddf57 10 0x13a0206020306013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t774.length) := [(3945,0,0),(7153,0,1),(7704,0,2),(8070,0,3),(8506,0,4),(8841,0,5),(9395,0,6),(8001,0,7),(7744,0,8),(7579,0,9),(8402,0,10),(8481,0,11),(8140,0,12),(4212,1,1),(6894,1,2),(8102,1,3),(9359,1,4),(9031,1,5),(8668,1,6),(7858,1,7),(8442,1,8),(9126,1,9),(8235,1,10),(7166,1,11),(7593,1,12),(3863,2,2),(8154,2,3),(8632,2,4),(8792,2,5),(8911,2,6),(8030,2,7),(7770,2,8),(7866,2,9),(8403,2,10),(8777,2,11),(8002,2,12),(28119,2,39),(4082,3,3),(8121,3,4),(8185,3,5),(8143,3,6),(8148,3,7),(8153,3,8),(8202,3,9),(8130,3,10),(8134,3,11),(8174,3,12),(0x61d88,3,13),(0x17f6a9,3,15),(0xaff2a,3,31),(60775,3,33),(34977,3,36),(45189,3,40),(0x381949,3,44),(0xe9cb6,3,46),(3841,4,4),(7411,4,5),(7031,4,6),(8339,4,7),(8600,4,8),(8559,4,9),(8116,4,10),(7875,4,11),(8046,4,12),(3557,5,5),(6818,5,6),(8254,5,7),(8663,5,8),(8361,5,9),(8154,5,10),(8148,5,11),(8204,5,12),(3610,6,6),(8244,6,7),(8685,6,8),(7790,6,9),(8319,6,10),(8334,6,11),(8295,6,12),(0x1a9082,6,52),(3687,7,7),(8083,7,8),(7858,7,9),(8581,7,10),(8248,7,11),(8794,7,12),(0x1bd908,7,52),(4045,8,8),(8438,8,9),(7811,8,10),(7323,8,11),(8238,8,12),(4447,9,9),(8029,9,10),(7240,9,11),(8269,9,12),(3769,10,10),(7931,10,11),(8150,10,12),(4568,11,11),(8667,11,12),(3631,12,12),(84430,13,13),(0x21d15,13,22),(6431,13,28),(0x3b551,13,29),(23,13,32),(28101,13,33),(0xd7dca,13,35),(0x4008d,13,48),(0x343ab,13,53),(0x5e212,13,54),(0x99773,13,55),(13728,14,29),(8045,14,39),(40680,14,45),(24661,14,51),(0x26f82,14,55),(2073,15,39),(7597,21,39),(1577,23,39),(0x269ef,24,29),(0xb19ae,24,35),(14030,24,39),(6842,25,38),(36137,25,46),(21214,25,48),(0x7b6e0,25,52),(79,26,39),(13163,27,39),(85853,29,31),(13472,29,38),(0x5944a,29,45),(0xac994,29,47),(0x3e74e,29,52),(18774,31,39),(0x44196,31,52),(60726,31,55),(33814,32,55),(5059,33,39),(0xa3a2b,35,52),(0x2ad1ef,35,53),(80557,36,39),(22521,38,53),(23601,39,45),(47989,39,57),(85191,44,53),(0xb340e,45,55),(0xf3419,46,52),(0x35ca0,46,54),(0x10346b,46,55),(0x33787,48,48),(0x1870d,48,49),(0x9e550,48,53),(22325,48,57),(91743,51,51),(0xdb6e8,51,54),(0xe73fe,51,55),(0x4baaa,52,52),(0xfe241,52,56),(0xd4396,52,57),(0x2bab4,53,53),(0x82e51,53,54),(58260,53,56),(0x449aa,53,57),(0x158271,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(831,![40,3,7,0,-38,-25,26,5,21,-25,6,-15,3]),(497,![2,3,7,0,-2,10,16,40,-16,5,-35,-7,-21]),(8774,![0,2,-3,0,0,0,1,-1,3,4,2,-4,-4]),(55879,![3,3,3,0,-3,-4,-4,1,1,0,0,0,0]),(209,![34,30,27,0,-33,-40,-36,9,15,-2,-3,-1,4]),(13785,![1,-1,-1,0,-1,-1,1,-4,2,0,4,-1,1]),(99613,![0,1,1,0,0,1,1,-2,-2,-1,-1,-2,4]),(457,![1,-14,-13,0,-2,-6,-7,16,18,13,14,17,-40]),(580,![14,-37,18,0,-16,-4,8,5,-19,-31,2,40,8])]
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
theorem conclusion : AffineWireTree.Solves t774 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N774

namespace W113Vega13.C00.N775
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t775
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t775.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1cf8068141de411dfa6f6e5c,0x1000200110100,[.raw 2 0x1fff5df 10 0x12f0201390209020706]⟩,⟨2,0x59e61e222fe5516a8772bb8,0x1000210110100,[.raw 2 0x1ff75df 10 0x12f0207040139020904]⟩,⟨2,0x105f096570ff95ea425859f6,0x1001010110102,[.raw 2 0x1f775df 8 0x131020204013902]⟩,⟨2,0xb5fea72e9db89c73c613b20,0x1001010112100,[.raw 2 0x1f775df 6 0x13802013902]⟩,⟨2,0xa4df72eb2d97dc76bbe3772,0x1001210110100,[.raw 2 0x1f775df 32 0x1e1381933323102ac2f192e082902270a1d6e1b0a197818140d04bf19013902]⟩,⟨2,0x47d8c6fe181c8cf8f1e51cd0,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020139020204]⟩,⟨2,0x11030ddc3ef959d758994642,0x1001200110100,[.raw 2 0x1f7f5df 10 0x12f0209040139020704]⟩,⟨2,0x36e613d99ec977d725cf0814,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b0201963964344b2e0229022806275a19141650151e0d03a915]⟩,⟨2,0x1f6b7a84e99b9262f1bc10f6,0x1001010211100,[.raw 2 0x1f77d5f 38 0x138020af83901c83402de3305d52f01962e1b2a0d290dd623461f501e02a21d018c190ca719]⟩,⟨2,0x364703ba9ae183bc7243246,0x1001010210001,[.raw 2 0x1f77dfd 29 0x1310219390a2f0a2e142b022728230a21021e021d021b041904153719]⟩,⟨2,0x2a6e1b1f65e28bffb3a5413c,0x110101001112,[.raw 2 0x35ddf57 8 0x139020204013102]⟩,⟨2,0x48cc407ad627d127a7048d8c,0x1000100210100,[.raw 2 0x1fdfddf 33 0x12f026e397338323432331e30022701be23221f2a1d14190c16020e0e0d01871b]⟩,⟨2,0xb745e8c957fa4b57801d0e0,0x110101201110,[.raw 2 0x35ddf57 29 0x19390a2f0a2e142b022728230a21021e021d021b041904153719013102]⟩,⟨2,0x11671acde48d5c1ecfac734,0x10100211100,[.raw 2 0x3ddfd5f 32 0x12e024b39693719347d33323001273223161d5c1914160813320e1e0d01e11b]⟩,⟨2,0xc0d89eb16fbea62bfed348,0x111011201011,[.raw 2 0x3575f75 33 0x6e397338323432331e30022701be23221f2a1d14190c16020e0e0d01871b012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t775.length) := [(0x910b27de9cfceb9306b6910,6,39),(0x2ef098043466a48fb5e2de30,13,13),(0x102dfbcb46ca189911fa0568,13,29),(0x1c0944a18d0855d236f9f610,13,32),(0x11066b9b0916e48d77c24d654,13,35),(0x13820ee88b44c63f4592cdfc,13,43),(0x4d449e23b037936a829d2324,13,48),(0x8dd7e38719ce5283b8a73306,13,53),(0x5141394c31c273c6d04b5de0,13,54),(0x808aceec3126459ab34e7d64,13,55),(0x28dedc87d7829e5e649354dc,14,14),(0x156aa317d7078568051eb19c,14,31),(0x41f8b81105278e324bf160c,14,39),(0x587e6276f10facfea02c3862,14,47),(0x6a2476aa465e718bbeb6ee2c,15,35),(0x1bf18557d2ecf0ff58942184,16,35),(0x2f7e3dda2ae4e454ce7637fc,16,55),(0x3b69c6ecd98f38336e663be,17,51),(0x200dec9cea809caf97cf4e86,21,47),(0x12579b72086cda2aef59ac8c,22,22),(0x1e505ed8f2f9b21c43619c26,23,51),(0xfdd566b2972e187643f6e08,24,29),(0x93349dff83806c99c30cc94c,24,35),(0x18600f293e1336d647316aea,24,52),(0x3528b36f4e2041d6ce8f9910,25,25),(0x4d0d10454c24e0892b01ae4,25,29),(0x67274faaf6d1d7a97cabec0,25,39),(0x47280c8a262b261180acbb10,25,46),(0x55023b270505918251797b96,25,48),(0xd192604188ccc608603d321a,25,52),(0x5b9366c391f943058142d7cc,26,52),(0x6befcf5ba1e49c308180414c,26,57),(0x7f29ae3492debaf9484893c,27,27),(0x2aca0e3420389b2ff44ceb0,27,31),(0x630fbd951b3848c52f77cd2,27,39),(0x7fd9f2768442cda4f36c4aea,27,51),(0x6af7fd1ccf02d48d526479ce,27,52),(0x4ba65cba4a851caa531ea224,27,57),(0xf60a0763d3268153ae2fa9c,29,29),(0x109013cdb664f4b8147f3e84,29,30),(0x3790801ea7e2a64bd8cf678,29,38),(0x302f87c6a4305d74ed66dc2,29,40),(0x334822947027ed732795719c,29,48),(0xadd0e3b886ce5ad14ad8b2e2,29,53),(0x3ab555a0cc380345d4f8d5e,30,39),(0x15ba08b149875d3448a31946,30,54),(0x5c16da32f24671da05d3c6e,31,39),(0x15ebc96ae55dfde62611cf00,31,52),(0x6e174e18fe1125d4ed8a0f6e,31,57),(0x2700aad020c54d35580209a0,32,47),(0x2f7d6381e4ae6de3ae7fe336,32,52),(0x52e0944b087fda60555946d0,32,53),(0x236560cda258e08c32f276c,33,39),(0x261155e3ec4abc97a8276e3e,33,55),(0xab775c59246de0eaee7dad8c,33,57),(0x3d0ef03be3ededa5dcda228,35,41),(0x16536abb25851e2036ca34bb0,35,53),(0x3b3c1916524c5b2197f4f25,38,48),(0x1a429663d2fb1d832a1e420,38,51),(0x1366cfab8e701bd53d15a366,38,52),(0x2627b6d8e2f13037ca550224,38,57),(0x454b9262b589c7838f207,39,39),(0xa7ccb47ef97db1f7e65a01e,39,46),(0x1688c2d342dd6632d46ef06a,39,47),(0x266166f0681b01dad54840ae,39,56),(0x8b93000d172642451dabd66,40,46),(0xde54f146fc86e4b6adce7b0,40,56),(0x1dba4d89abf197d94b85477,41,46),(0x3b2bdee14cfc6d955896f7f,43,53),(0x1370ae9258cc0c0f571e6e2bf,43,55),(0x38031c0c267a636815e5e2ed,46,52),(0x3a8e5d8b556d89476d92b40b,46,53),(0xd4b812c972707d70d3ad037d,47,54),(0x279ff4d6614b3d8ffcde65f8,47,55),(0xd0da6d41b182f14781dd6992,48,51),(0xa8f95c7d16d46d289e815574,53,56),(0x227aadff4ae23c796e3e9112a,55,56)]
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
theorem conclusion : AffineWireTree.Solves t775 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N775

namespace W113Vega13.C00.N777
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t777
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t777.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x231fcc1961639eacf28e82,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c0201380209020706]⟩,⟨2,0x2918c312b9991c7fc7a3fc,0x1000200110100,[.raw 2 0x1fff5df 12 0x12f02013802090207020308]⟩,⟨2,0x3c431182c6d6b1300fed2a,0x100100211100,[.raw 2 0x37dfd5f 35 0x12b0204a638643601c83402c52e0e281a27281f02de1901b41601b41501820d0b9117]⟩,⟨2,0x1517b227efa64be25951bc,0x1001210110100,[.raw 2 0x1f775df 33 0x323101e12f192e192b022703260196225a1b2819018218320d03c2170138020304]⟩,⟨2,0x10826cc455604975ccf154,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x8e53f5143f3043d36ba68,0x1001200111100,[.raw 2 0x1f7f55f 10 0x12c0209040138020704]⟩,⟨2,0x23917e8f2a7b0b2aa3966e,0x1001010110102,[.raw 2 0x1f775df 10 0x1310202040138020304]⟩,⟨2,0x15d6358e7b4ff273da763c,0x1001010110002,[.raw 2 0x1f775ff 10 0x1310201380203020206]⟩,⟨2,0x3a1dc5cb55a6406f7ee8e,0x1001010210001,[.raw 2 0x1f77dfd 29 0x1310232380f360a35142e2d2b04273c2318210a1e021a02190a157819]⟩,⟨2,0x10985ec68bfe3fc705bd38,0x110101001112,[.raw 2 0x35ddf57 10 0x1380203020206013102]⟩,⟨2,0x2d7a6eb74f0425da35183c,0x110101000112,[.raw 2 0x35ddfd7 10 0x1380202040131020304]⟩,⟨2,0x871ac0c148c39215dfdfe,0x110101201110,[.raw 2 0x35ddf57 29 0x32380f360a35142e2d2b04273c2318210a1e021a02190a157819013102]⟩,⟨2,0x735f2b8f90b540a8c76fc,0x110211000011,[.raw 2 0x35f5ff5 10 0x138020704012c020904]⟩,⟨2,0x97716321ea440dfe502ee,0x10100211100,[.raw 2 0x3ddfd5f 21 0x12e02053805370533053004190216020e020d0a11]⟩,⟨2,0x4b82640d80d5144931fd6,0x1101011200011,[.raw 2 0x1775ff5 21 0x53805370533053004190216020e020d0a11012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t777.length) := [(0x6bb9674d7d51ae0a28828,1,39),(0x100fc6f8d5528a4654705e,2,39),(0x444d8bd7bb4df7cd5df624,3,15),(0x33219e8db1c6801c51f0,3,26),(0x89cf790aa3bedac2cb7e38,3,33),(0x11cf8eb722cf59481aa53a,3,38),(0x45573cdd08b520068c7734,13,13),(0x6286c14d3cfa55be346b68,13,35),(0xada0317126a0e8e02183de,13,48),(0x7e6474f3ba424e9be131e2,13,53),(0x57497c79a7f796ff211ac0,13,54),(0xbc15e7dc564e43d63ab72c,13,55),(0x35322833391c6527df134,14,14),(0x37fc3469809eefdda84b84,14,22),(0x52ccce17afbc6aacaf39c,14,24),(0x15693e87131c368e548d18,14,31),(0x3ec7b97da5c8297c24a9e,14,39),(0x3ffb07a86cae885e9836e4,14,45),(0x12f56c98335b72a1e546da8,14,47),(0x437da10178b71e7a86dc8e,14,51),(0x2b08de03bac4ea0567dc78,14,55),(0x58163d2a354f72eb1eba28,15,35),(0x98aeae251fdf2a8d4efee,20,46),(0x9491c33668c839b1e416,23,57),(0x4c5b3a1380a47c112fccfc,24,35),(0xd8fa6ae5ef8aee38bac,24,39),(0x75867637a0591b6f6e4ca8,24,48),(0x1a9cccbb32576321d5696e,24,51),(0x6274279c40a268d9a10dfa,24,52),(0x24a69e8795bb9cabe164fc,25,25),(0x1dff6c7a04be58cae4a630,25,48),(0x52900906563b52966a1f0a,25,52),(0x1abe9383fe851803e2a9b6,25,54),(0xb35a65978492ad702cc050,26,35),(0x4a7c505c72d3581c57890,26,39),(0x4aff408a7720f7428bc4a,26,51),(0x117f6cbbaae6ccc4eb18b6,26,52),(0x64531421c7b6287227380,27,39),(0x6c2443236bbdea90018f56,27,51),(0x3474793cdb998e73baff1a,27,52),(0xab0e5f79dc9041a0e442a6,27,56),(0x16ad77ff5cdae056ce1234,29,29),(0x246d75c81e09c71c3663e,29,56),(0x5d2a2c0bac43b9b3b60a0,31,31),(0x36064e072ab097a9a434,31,39),(0x2fb451f27b48a26291faf0,32,53),(0xa7d2ef346fb00952dfda94,32,56),(0x20f52c14231c4ba2c1f6,33,39),(0x861b648cd29e8bbc9028be,35,53),(0x38a87cd9b57b8cf21be3,38,44),(0x2c3c135968376550389b7,38,49),(0xdcdfb1744f30aedbb3,38,53),(0xc55846d57fdfa5087e46d,39,46),(0x114e9f128d9e331aaeee4b,39,47),(0x17437c8a72777f3745586a,39,57),(0xa87e00941177bedb657f0,40,46),(0xb51f14f13c770ea510c06,41,46),(0x51658918cbde0a13b2b9,42,46),(0x151165009580af555c8333,43,53),(0x1d8f2c06518622ce9aa087e,43,55),(0x1c167575c2cca17a985b908,44,44),(0x49e76f9069ce1f37b8be23,44,54),(0x50425bdc74fdeed587cda3,44,55),(0x69845065ff60e83754b59,45,45),(0xa1fc973f39f0602d00fc08,46,52),(0x721da343c5f3d935d26f33,46,53),(0x4eb94dca39921bfffc66bd,46,56),(0xa3782a242aabc5ea3e511b,47,47),(0x329c2bb5d66af56273251e,47,52),(0x2f6895fdc51a3f2453ad13,47,54),(0x75e4f24e808b5d2743ad9c,48,48),(0x7f97932e4d8385c786ed35,48,51),(0x3c330b62f1e4cdfccd1b89,49,49),(0x1a4da628d3cafaf51acff5,51,51),(0x12afe5acf7c2fdb055705c2,52,57),(0x31f38cb302ced355a728e4,55,57),(0x15b174c4a912563d7d963e9,56,57)]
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
theorem conclusion : AffineWireTree.Solves t777 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N777

namespace W113Vega13.C00.N779
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t779
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t779.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1baeb634edec94efd122c,0x1001200111100,[.raw 2 0x1f7f55f 10 0x12c0209040138020704]⟩,⟨2,0x2d4238dc0dbd46a981c2e,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x6a22f8379bd87bba1adda,0x100100211100,[.raw 2 0x37dfd5f 35 0x12b0204a638643601c83402c52e0e281a27281f02de1901b41601b41501820d0b9117]⟩,⟨2,0xeb280427c513228e60ea,0x1001010110102,[.raw 2 0x1f775df 10 0x1310202040138020304]⟩,⟨2,0x1efea2a794542a6e02934,0x110101021110,[.raw 2 0x35ddf57 6 0x13a02013102]⟩,⟨2,0x52eab0e3266d704f5dd2,0x110101000112,[.raw 2 0x35ddfd7 10 0x1380202040131020304]⟩,⟨2,0x266b9e846e3ac762f19b4,0x110101001112,[.raw 2 0x35ddf57 10 0x1380203020206013102]⟩,⟨2,0x1975f4ca66d6233b72c4c,0x1001010110002,[.raw 2 0x1f775ff 10 0x1310201380203020206]⟩,⟨2,0x8aa8d4a43750b84f9524,0x1001011210001,[.raw 2 0x1f75dfd 23 0x1310206041439052e052b01270a2302210420061a1911]⟩,⟨2,0xbeb9d3fb5fd7ba982fb2,0x10100211100,[.raw 2 0x3ddfd5f 33 0x12e026e39143705366e3314300527018c230e1f0e1a5e1930123a0e160d028e1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t779.length) := [(0x14859f2d5867d50f3504ac,3,15),(0xb70d9ea00e69a3d88b400,3,26),(0x203bb7c18f12b68dadac4,3,31),(0x7f4d735528ca4e5423124,3,32),(0x1c1591b13688f1d6cfd0f4,3,33),(0x2434cb9a857185bd13576,3,38),(0x3d21fc4d76c692275268,6,39),(0x1314dd4eb3600d9bc5ca0,13,29),(0x182156678124129ce972,13,40),(0x3c6bd2d45dc1e6599030e,13,46),(0x46a7d3b195e63680940e2,13,48),(0x38cf887aff2a9d699fdbc,13,52),(0x5220740ed36eb6f8944ee,13,54),(0x1e3d5d5ccd3eaffac3c96,13,57),(0x265226d4089ede173982c,14,14),(0xe62d7cf3e6a0a355873c,14,22),(0x263ed1d1ff9485bbf4e38,14,31),(0x14dce1921c5741f5a301a,14,39),(0x11571ee02346fa4e65d032,14,44),(0x3924beed9050d8572133e,14,45),(0x1711b96ba50ed8f3657c,14,46),(0x53c7c45f8d851436be63a,14,51),(0x4bd7bdd284db61ddb9642,14,57),(0x346f56aea99d7ae6f2b38,21,46),(0x213db7291aef57d872a3c,24,32),(0x2a7d639c31763f2208560,24,35),(0x9faf2b93dc0b2dd61758,24,38),(0xdce2139742042e16a848,24,39),(0x6a1b1d64d94e596b25fe,24,40),(0x3d4b37821cf59a4d6626,24,51),(0x3a167737120ab2e3053f0,24,52),(0x62fc8c57a0e5c1c698dee,24,54),(0x765bfcf65656588602872,24,55),(0x163db10e7ea669b0a698b4,24,57),(0x273f17527a1d7d1159d08,25,25),(0x17873ee2ac97cd3c63a0c,25,29),(0x8d41ed451d92e7e7c9da,25,38),(0x7f1f662f77f572b7511a,25,39),(0x2387b2f7749c24e1a53f4,25,46),(0x106edb8de25a39b83bd6e,25,47),(0xe6a170e7c8356599d4c,25,52),(0x5336ea7c850588eaecf6,25,53),(0x1c912dfaf67452d51af7c,25,54),(0xa0bf3e9f23779fe4bfc22,26,44),(0x67cbde5964defa895eb4,29,54),(0x27c8734b039b01a03694a,31,44),(0x19a3d886770027e8bac2c,31,58),(0x3c0bcfaee0e7926e7544,32,38),(0x1036e99dd3159646e96,32,39),(0x4da208e0ce9364abaa924,32,44),(0xc98525f472176287b4ed8,32,56),(0x113ca217e25c1bdc509bd0,32,57),(0x1afc67892c3fdb4d5f70,33,38),(0x31b16bed63042fec658a,33,39),(0xd066365eafb9e58017ac,33,44),(0x418d264567bfb88dca77c,33,55),(0xaf338ad26f1d48ccb0be4,33,57),(0xe9b0d8b41e67dae65964,38,43),(0xa5c7acaee1dc0b67394,38,46),(0x73bbf3536544c0234cf0,38,54),(0x104e85ce4c3d4a462f27a,38,58),(0x281e4c8a61d06b959e462,39,46),(0xfee3d18301b238ca2,39,49),(0x470dd09680433e668b3c,40,54),(0x2eaae1a88d6d0d3df2b4,41,54),(0x65d0e235d36761a1dbe43,43,55),(0x5a3795b1f27c7cf7dd1f,44,46),(0x602d68dab43f99d25e124,46,47),(0xeabdfbd4d39bbd6534bf,46,52),(0x95e018f6420654eca63ec,46,54),(0x73acfaf980c65b35ff3fb,47,54),(0x27f223ecdf12542a8754c,49,54),(0xdb6d1bc112d82d8e7487a,51,51),(0x6375203b8903841088739,55,58),(0xf13b9c1e3f09f1a8980f6,56,58),(0x20405107315e9f7e7e1d3,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1c82488b0cb13ba60c2f8,![1,-4,0,0,-2,-1,1,0,2,0,-2,3,0]),(0xb63d94e97ca12f954830,![1,-3,-2,0,3,-2,-2,1,0,1,4,0,1]),(0x100511dcf6a1b4ae68e8,![18,-4,3,0,-21,6,15,13,7,-8,16,-40,-8])]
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
theorem conclusion : AffineWireTree.Solves t779 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N779

namespace W113Vega13.C00.N780
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t780
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t780.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xfd94f90e064ff06,0x200100111100,[.raw 2 0x3fdf55f 26 0x12b02323a23390f3823360427141f06160612140e420d01d715]⟩,⟨2,0x218f584845d8afa4,0x2000100111100,[.raw 2 0x3fdf55f 26 0x12c02323a23390f3823360427141f06160612140e420d01d715]⟩,⟨2,0xbb03431edac5e04,0x1001210110100,[.raw 2 0x1f775df 31 0x7d3101e12f192e642b022703265a1b281964181e14320d03c2170138020304]⟩,⟨2,0x11364a249559506,0x100100211100,[.raw 2 0x37dfd5f 35 0x12b0204a638643601c83402c52e0e281a27281f02de1901b41601b41501820d0b9117]⟩,⟨2,0xa6d5cef11a948c0,0x1001010110002,[.raw 2 0x1f775ff 10 0x1310201380203020206]⟩,⟨2,0x86fbf8653ac9d86,0x110101001112,[.raw 2 0x35ddf57 10 0x1380203020206013102]⟩,⟨2,0x2d30688e6ff2b02,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af11013a020104]⟩,⟨2,0x6f12f241bd051cc,0x110101210100,[.raw 2 0x35ddddf 31 0x193901fa2f0429012601fa2301c820641b0a19320d03f413013a0203020106]⟩,⟨2,0x328cb96ffe7aa1c,0x1211011000011,[.raw 2 0x1d75ff5 26 0x323a23390f3823360427141f06160612140e420d01d715012b02]⟩,⟨2,0x124444cd256570f6,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x216d449197d9f20,0x1001010101002,[.raw 2 0x1f7777f 28 0x13a0203043c39732f02295a212e202e1b161a1819160e180d029d15]⟩,⟨2,0xa4bf180df80816a,0x1001010200011,[.raw 2 0x1f77ff5 24 0x13a020104012a012901280127012614214620141a01af11]⟩,⟨2,0x34e00ceae3bbcde,0x1001010201011,[.raw 2 0x1f77f75 31 0x13a0203020106193901fa2f0429012601fa2301c820641b0a19320d03f413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t780.length) := [(0x321489c493147fa8,3,13),(0x583d74249c95b4cc,3,26),(0x280c89d79920d74c,13,13),(0x7d12842002d8438,13,35),(0x190bb5479a24aa8,13,39),(0xaa57ac3abc108,13,40),(0xe3703ace19d2bd8,13,48),(0x1911a0296e6d4e0,13,53),(0x35b8d0cfe76f4c0a,13,54),(0x269df4f22764956,13,57),(0x45fce39aac06780,14,14),(0x99ce49d742cc0d0,14,22),(0x120ce1d76e2d48d0,14,31),(0x45360f38be9a854,14,39),(0x7d5e22ab6ce720,14,54),(0x1f78db82bdbf0a1e,14,55),(0x14b2a74fe7a2602,14,56),(0x41785c065c057576,14,58),(0x1b9c5d0378b30e58,16,35),(0x30ad428fa84b26e,16,46),(0x3a85da24c784d88,18,24),(0x5aaf6d361e684e0,18,32),(0x2562302742736b0,19,43),(0x1a635a1087d5808,22,26),(0x54af53d6f62a2cc,23,24),(0x12221cf573ad893c,23,46),(0x1f5e324bee2c74c,24,24),(0x5446f79050d7858,24,39),(0x2550a3f01f1adea,24,40),(0xd2c559bec0fea3a,24,47),(0x4f5d398f6ed6748,24,50),(0xed8dc92b1e6c8ca,24,55),(0xaca7e74a655eede,24,57),(0x122cfcd5b95776ee,24,58),(0x47e7a98a5660068,25,25),(0x12a81069d6b544c8,25,35),(0x1730e4f2cf5d3fe,25,39),(0x3c640dfaa560e0,25,40),(0x9d36b759931242,25,41),(0xcc125ca0501a01e,25,48),(0x1cf5f4e829cb9756,25,53),(0x8e60f7b2957ca54,25,57),(0x2d3d00bb8831ceba,25,58),(0x431d8407fbf2b6,26,39),(0x8b49044abdaaf7e,26,44),(0x4756ab07e6a954c,26,55),(0x25cc1ab764101ada,26,57),(0x145c106683f43af2,26,58),(0x512e9c5716ade9c,29,32),(0x543fdfbaa821b84,31,31),(0x86cc992aa69c5a,31,39),(0xd29faf52a4544ca,31,54),(0x2b735fbd4a4159e,32,39),(0x2587fc95f2ae930,32,40),(0xc288cd9dfca3d64,32,47),(0x21b436a19801ea0,32,48),(0x8e2905ec06e91ba,32,58),(0x1adc7b58f46bfa2,33,39),(0x98d309b4117f090,33,44),(0xe1abdaeb61a291c,33,54),(0x127801935cdec274,33,55),(0x32798800a1eb2b90,33,56),(0xf7a397d0624d22c,33,57),(0x3b600124298711a,39,43),(0x54e140eb9805c76,39,46),(0x358be4b8fef6164,40,43),(0x263cab9390a2cba,40,46),(0x13c01c74d1133d6,41,43),(0xe035c6320b9442,41,46),(0x8f05718f516c20,42,46),(0x1a0b86f2ea220793,43,53),(0x79b1266724bbe13,43,55)]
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
theorem conclusion : AffineWireTree.Solves t780 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N780

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve780 : AffineWireTree.Solves t780 goal := N780.conclusion
theorem solve779 : AffineWireTree.Solves t779 goal := N779.conclusion
theorem solve778 : AffineWireTree.Solves t778 goal := AffineWireTree.combine t778 l778 goal solve779 solve780
theorem solve777 : AffineWireTree.Solves t777 goal := N777.conclusion
theorem solve776 : AffineWireTree.Solves t776 goal := AffineWireTree.combine t776 l776 goal solve777 solve778
theorem solve775 : AffineWireTree.Solves t775 goal := N775.conclusion
theorem solve774 : AffineWireTree.Solves t774 goal := N774.conclusion
theorem solve773 : AffineWireTree.Solves t773 goal := N773.conclusion
theorem solve772 : AffineWireTree.Solves t772 goal := N772.conclusion
theorem solve771 : AffineWireTree.Solves t771 goal := N771.conclusion
theorem solve770 : AffineWireTree.Solves t770 goal := AffineWireTree.combine t770 l770 goal solve771 solve772
theorem solve769 : AffineWireTree.Solves t769 goal := N769.conclusion
theorem solve768 : AffineWireTree.Solves t768 goal := N768.conclusion
theorem solve767 : AffineWireTree.Solves t767 goal := N767.conclusion
theorem solve766 : AffineWireTree.Solves t766 goal := AffineWireTree.combine t766 l766 goal solve767 solve768
theorem solve765 : AffineWireTree.Solves t765 goal := AffineWireTree.combine t765 l765 goal solve766 solve769
theorem solve764 : AffineWireTree.Solves t764 goal := AffineWireTree.combine t764 l764 goal solve765 solve770
theorem solve763 : AffineWireTree.Solves t763 goal := AffineWireTree.combine t763 l763 goal solve764 solve773
theorem solve762 : AffineWireTree.Solves t762 goal := AffineWireTree.combine t762 l762 goal solve763 solve774
theorem solve761 : AffineWireTree.Solves t761 goal := AffineWireTree.combine t761 l761 goal solve762 solve775
theorem solve760 : AffineWireTree.Solves t760 goal := AffineWireTree.combine t760 l760 goal solve761 solve776
theorem solve759 : AffineWireTree.Solves t759 goal := N759.conclusion
theorem solve758 : AffineWireTree.Solves t758 goal := N758.conclusion
theorem solve757 : AffineWireTree.Solves t757 goal := N757.conclusion
theorem solve756 : AffineWireTree.Solves t756 goal := N756.conclusion
theorem solve755 : AffineWireTree.Solves t755 goal := AffineWireTree.combine t755 l755 goal solve756 solve757
theorem solve754 : AffineWireTree.Solves t754 goal := AffineWireTree.combine t754 l754 goal solve755 solve758
theorem solve753 : AffineWireTree.Solves t753 goal := N753.conclusion
theorem solve752 : AffineWireTree.Solves t752 goal := N752.conclusion
theorem solve751 : AffineWireTree.Solves t751 goal := N751.conclusion
theorem solve750 : AffineWireTree.Solves t750 goal := N750.conclusion
theorem solve749 : AffineWireTree.Solves t749 goal := AffineWireTree.combine t749 l749 goal solve750 solve751
theorem solve748 : AffineWireTree.Solves t748 goal := AffineWireTree.combine t748 l748 goal solve749 solve752
theorem solve747 : AffineWireTree.Solves t747 goal := AffineWireTree.combine t747 l747 goal solve748 solve753
theorem solve746 : AffineWireTree.Solves t746 goal := AffineWireTree.combine t746 l746 goal solve747 solve754
theorem solve745 : AffineWireTree.Solves t745 goal := AffineWireTree.combine t745 l745 goal solve746 solve759
theorem solve744 : AffineWireTree.Solves t744 goal := N744.conclusion
theorem solve743 : AffineWireTree.Solves t743 goal := AffineWireTree.combine t743 l743 goal solve744 solve745
theorem solve742 : AffineWireTree.Solves t742 goal := N742.conclusion
theorem solve741 : AffineWireTree.Solves t741 goal := N741.conclusion
theorem solve740 : AffineWireTree.Solves t740 goal := AffineWireTree.combine t740 l740 goal solve741 solve742
theorem solve739 : AffineWireTree.Solves t739 goal := AffineWireTree.combine t739 l739 goal solve740 solve743
theorem solve738 : AffineWireTree.Solves t738 goal := AffineWireTree.combine t738 l738 goal solve739 solve760
theorem solve737 : AffineWireTree.Solves t737 goal := N737.conclusion
theorem solve736 : AffineWireTree.Solves t736 goal := N736.conclusion
theorem solve735 : AffineWireTree.Solves t735 goal := N735.conclusion
theorem solve734 : AffineWireTree.Solves t734 goal := N734.conclusion
theorem solve733 : AffineWireTree.Solves t733 goal := AffineWireTree.combine t733 l733 goal solve734 solve735
theorem solve732 : AffineWireTree.Solves t732 goal := N732.conclusion
theorem solve731 : AffineWireTree.Solves t731 goal := AffineWireTree.combine t731 l731 goal solve732 solve733
theorem solve730 : AffineWireTree.Solves t730 goal := AffineWireTree.combine t730 l730 goal solve731 solve736
theorem solve729 : AffineWireTree.Solves t729 goal := N729.conclusion
theorem solve728 : AffineWireTree.Solves t728 goal := AffineWireTree.combine t728 l728 goal solve729 solve730
theorem solve727 : AffineWireTree.Solves t727 goal := AffineWireTree.combine t727 l727 goal solve728 solve737
theorem solve726 : AffineWireTree.Solves t726 goal := N726.conclusion
theorem solve725 : AffineWireTree.Solves t725 goal := N725.conclusion
theorem solve724 : AffineWireTree.Solves t724 goal := AffineWireTree.combine t724 l724 goal solve725 solve726
theorem solve723 : AffineWireTree.Solves t723 goal := N723.conclusion
theorem solve722 : AffineWireTree.Solves t722 goal := N722.conclusion
theorem solve721 : AffineWireTree.Solves t721 goal := AffineWireTree.combine t721 l721 goal solve722 solve723
theorem solve720 : AffineWireTree.Solves t720 goal := AffineWireTree.combine t720 l720 goal solve721 solve724
theorem solve719 : AffineWireTree.Solves t719 goal := N719.conclusion
theorem solve718 : AffineWireTree.Solves t718 goal := AffineWireTree.combine t718 l718 goal solve719 solve720
theorem solve717 : AffineWireTree.Solves t717 goal := AffineWireTree.combine t717 l717 goal solve718 solve727
theorem solve716 : AffineWireTree.Solves t716 goal := N716.conclusion
theorem solve715 : AffineWireTree.Solves t715 goal := N715.conclusion
theorem solve714 : AffineWireTree.Solves t714 goal := N714.conclusion
theorem solve713 : AffineWireTree.Solves t713 goal := AffineWireTree.combine t713 l713 goal solve714 solve715
theorem solve712 : AffineWireTree.Solves t712 goal := N712.conclusion
theorem solve711 : AffineWireTree.Solves t711 goal := AffineWireTree.combine t711 l711 goal solve712 solve713
theorem solve710 : AffineWireTree.Solves t710 goal := AffineWireTree.combine t710 l710 goal solve711 solve716
theorem solve709 : AffineWireTree.Solves t709 goal := N709.conclusion
theorem solve708 : AffineWireTree.Solves t708 goal := AffineWireTree.combine t708 l708 goal solve709 solve710
theorem solve707 : AffineWireTree.Solves t707 goal := AffineWireTree.combine t707 l707 goal solve708 solve717
theorem solve706 : AffineWireTree.Solves t706 goal := AffineWireTree.combine t706 l706 goal solve707 solve738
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
    have v1 : Valid t1 x := by
      refine push_valid 38 t0 ⟨l0, false⟩ x v0 ?_
      change 0 ≤ evalLinear l0 x
      rw [e0]
      exact hpos 2364 (by decide)
    have e1 : evalLinear l1 x = signedMass w 4412 := eval_mask w 4412 l1 (by decide +kernel)
    have v2 : Valid t2 x := by
      refine push_valid 38 t1 ⟨l1, false⟩ x v1 ?_
      change 0 ≤ evalLinear l1 x
      rw [e1]
      exact hpos 4412 (by decide)
    have e2 : evalLinear l2 x = signedMass w 3469 := eval_mask w 3469 l2 (by decide +kernel)
    have v3 : Valid t3 x := by
      refine push_valid 38 t2 ⟨l2, false⟩ x v2 ?_
      change 0 ≤ evalLinear l2 x
      rw [e2]
      exact hpos 3469 (by decide)
    have e3 : evalLinear l3 x = signedMass w 1340 := eval_mask w 1340 l3 (by decide +kernel)
    have v4 : Valid t4 x := by
      refine push_valid 38 t3 ⟨l3, false⟩ x v3 ?_
      change 0 ≤ evalLinear l3 x
      rw [e3]
      exact hpos 1340 (by decide)
    have e4 : evalLinear l4 x = signedMass w 4404 := eval_mask w 4404 l4 (by decide +kernel)
    have v5 : Valid t5 x := by
      refine push_valid 38 t4 ⟨l4, false⟩ x v4 ?_
      change 0 ≤ evalLinear l4 x
      rw [e4]
      exact hpos 4404 (by decide)
    have e5 : evalLinear l5 x = signedMass w 5255 := eval_mask w 5255 l5 (by decide +kernel)
    have v185 : Valid t185 x := by
      refine push_valid 38 t5 ⟨negLinear l5, true⟩ x v5 ?_
      change 0 < evalLinear (negLinear l5) x
      rw [evalLinear_neg, e5]
      exact neg_pos.mpr (hneg 5255 (by decide))
    have e185 : evalLinear l185 x = signedMass w 3406 := eval_mask w 3406 l185 (by decide +kernel)
    have v483 : Valid t483 x := by
      refine push_valid 38 t185 ⟨negLinear l185, true⟩ x v185 ?_
      change 0 < evalLinear (negLinear l185) x
      rw [evalLinear_neg, e185]
      exact neg_pos.mpr (hneg 3406 (by decide))
    have e483 : evalLinear l483 x = signedMass w 4921 := eval_mask w 4921 l483 (by decide +kernel)
    have v484 : Valid t484 x := by
      refine push_valid 38 t483 ⟨l483, false⟩ x v483 ?_
      change 0 ≤ evalLinear l483 x
      rw [e483]
      exact hpos 4921 (by decide)
    have e484 : evalLinear l484 x = signedMass w 5715 := eval_mask w 5715 l484 (by decide +kernel)
    have v704 : Valid t704 x := by
      refine push_valid 38 t484 ⟨negLinear l484, true⟩ x v484 ?_
      change 0 < evalLinear (negLinear l484) x
      rw [evalLinear_neg, e484]
      exact neg_pos.mpr (hneg 5715 (by decide))
    have e704 : evalLinear l704 x = signedMass w 5793 := eval_mask w 5793 l704 (by decide +kernel)
    have v705 : Valid t705 x := by
      refine push_valid 38 t704 ⟨l704, false⟩ x v704 ?_
      change 0 ≤ evalLinear l704 x
      rw [e704]
      exact hpos 5793 (by decide)
    have e705 : evalLinear l705 x = signedMass w 4922 := eval_mask w 4922 l705 (by decide +kernel)
    have v706 : Valid t706 x := by
      refine push_valid 38 t705 ⟨l705, false⟩ x v705 ?_
      change 0 ≤ evalLinear l705 x
      rw [e705]
      exact hpos 4922 (by decide)
    exact solve706 x (fun j => hw.nonneg _) (weights_mass w hw) v706
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := W113Vega13.PhysicalCase.solution
