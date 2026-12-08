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
def t781 := AffineClosure.negative t705 l705
def l781 : Linear 13 := ![-1,-1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t782 := AffineClosure.positive t781 l781
def l782 : Linear 13 := ![1,1,-1,1,1,-1,-1,1,-1,1,1,-1,-1]
def t783 := AffineClosure.positive t782 l782
def l783 : Linear 13 := ![1,1,-1,-1,-1,1,1,1,-1,1,-1,-1,1]
def t784 := AffineClosure.positive t783 l783
def t785 := AffineClosure.negative t783 l783
def l785 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t786 := AffineClosure.positive t785 l785
def t787 := AffineClosure.negative t785 l785
def t788 := AffineClosure.negative t782 l782
def l788 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,1,1,1,-1]
def t789 := AffineClosure.positive t788 l788
def l789 : Linear 13 := ![-1,-1,1,-1,-1,1,1,1,1,-1,-1,-1,-1]
def t790 := AffineClosure.positive t789 l789
def l790 : Linear 13 := ![-1,-1,1,1,-1,1,1,1,-1,1,-1,-1,1]
def t791 := AffineClosure.positive t790 l790
def l791 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,-1,-1,-1]
def t792 := AffineClosure.positive t791 l791
def t793 := AffineClosure.negative t791 l791
def t794 := AffineClosure.negative t790 l790
def t795 := AffineClosure.negative t789 l789
def l795 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t796 := AffineClosure.positive t795 l795
def l796 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t797 := AffineClosure.positive t796 l796
def l797 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t798 := AffineClosure.positive t797 l797
def l798 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t799 := AffineClosure.positive t798 l798
def t800 := AffineClosure.negative t798 l798
def t801 := AffineClosure.negative t797 l797
def t802 := AffineClosure.negative t796 l796
def t803 := AffineClosure.negative t795 l795
def t804 := AffineClosure.negative t788 l788
def l804 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t805 := AffineClosure.positive t804 l804
def l805 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,1,1,-1,-1,-1]
def t806 := AffineClosure.positive t805 l805
def l806 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t807 := AffineClosure.positive t806 l806
def l807 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t808 := AffineClosure.positive t807 l807
def t809 := AffineClosure.negative t807 l807
def l809 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t810 := AffineClosure.positive t809 l809
def t811 := AffineClosure.negative t809 l809
def t812 := AffineClosure.negative t806 l806
def t813 := AffineClosure.negative t805 l805
def l813 : Linear 13 := ![-1,1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t814 := AffineClosure.positive t813 l813
def t815 := AffineClosure.negative t813 l813
def t816 := AffineClosure.negative t804 l804
def t817 := AffineClosure.negative t781 l781
def l817 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t818 := AffineClosure.positive t817 l817
def l818 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t819 := AffineClosure.positive t818 l818
def l819 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,1,1,1,-1]
def t820 := AffineClosure.positive t819 l819
def l820 : Linear 13 := ![1,1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t821 := AffineClosure.positive t820 l820
def t822 := AffineClosure.negative t820 l820
def t823 := AffineClosure.negative t819 l819
def l823 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t824 := AffineClosure.positive t823 l823
def t825 := AffineClosure.negative t823 l823
def t826 := AffineClosure.negative t818 l818
def l826 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t827 := AffineClosure.positive t826 l826
def l827 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t828 := AffineClosure.positive t827 l827
def t829 := AffineClosure.negative t827 l827
def l829 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t830 := AffineClosure.positive t829 l829
def t831 := AffineClosure.negative t829 l829
def t832 := AffineClosure.negative t826 l826
def l832 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t833 := AffineClosure.positive t832 l832
def l833 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t834 := AffineClosure.positive t833 l833
def t835 := AffineClosure.negative t833 l833
def t836 := AffineClosure.negative t832 l832
def t837 := AffineClosure.negative t817 l817
def l837 : Linear 13 := ![-1,-1,1,-1,-1,1,1,1,1,-1,-1,-1,-1]
def t838 := AffineClosure.positive t837 l837
def l838 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t839 := AffineClosure.positive t838 l838
def l839 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t840 := AffineClosure.positive t839 l839
def l840 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t841 := AffineClosure.positive t840 l840
def l841 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t842 := AffineClosure.positive t841 l841
def t843 := AffineClosure.negative t841 l841
def l843 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t844 := AffineClosure.positive t843 l843
def l844 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,-1,-1,1,-1]
def t845 := AffineClosure.positive t844 l844
def t846 := AffineClosure.negative t844 l844
def l846 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t847 := AffineClosure.positive t846 l846
def t848 := AffineClosure.negative t846 l846
def t849 := AffineClosure.negative t843 l843
def t850 := AffineClosure.negative t840 l840
def t851 := AffineClosure.negative t839 l839
def l851 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t852 := AffineClosure.positive t851 l851
def l852 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,1]
def t853 := AffineClosure.positive t852 l852
def t854 := AffineClosure.negative t852 l852
def t855 := AffineClosure.negative t851 l851
def l855 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t856 := AffineClosure.positive t855 l855
def t857 := AffineClosure.negative t855 l855
def l857 : Linear 13 := ![-1,1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t858 := AffineClosure.positive t857 l857
def l858 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t859 := AffineClosure.positive t858 l858
def l859 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t860 := AffineClosure.positive t859 l859
def t861 := AffineClosure.negative t859 l859
def t862 := AffineClosure.negative t858 l858
def t863 := AffineClosure.negative t857 l857
def t864 := AffineClosure.negative t838 l838
def l864 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t865 := AffineClosure.positive t864 l864
def l865 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t866 := AffineClosure.positive t865 l865
def t867 := AffineClosure.negative t865 l865
def t868 := AffineClosure.negative t864 l864
def t869 := AffineClosure.negative t837 l837
def l869 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t870 := AffineClosure.positive t869 l869
def l870 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t871 := AffineClosure.positive t870 l870
def l871 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,-1,1,-1,1,1,-1]
def t872 := AffineClosure.positive t871 l871
def l872 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t873 := AffineClosure.positive t872 l872
def t874 := AffineClosure.negative t872 l872
def l874 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t875 := AffineClosure.positive t874 l874
def t876 := AffineClosure.negative t874 l874
def t877 := AffineClosure.negative t871 l871
def t878 := AffineClosure.negative t870 l870
def l878 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t879 := AffineClosure.positive t878 l878
def l879 : Linear 13 := ![1,1,-1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t880 := AffineClosure.positive t879 l879
def t881 := AffineClosure.negative t879 l879
def l881 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t882 := AffineClosure.positive t881 l881
def t883 := AffineClosure.negative t881 l881
def t884 := AffineClosure.negative t878 l878
def t885 := AffineClosure.negative t869 l869
def l885 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t886 := AffineClosure.positive t885 l885
def l886 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t887 := AffineClosure.positive t886 l886
def t888 := AffineClosure.negative t886 l886
def l888 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t889 := AffineClosure.positive t888 l888
def t890 := AffineClosure.negative t888 l888
def l890 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t891 := AffineClosure.positive t890 l890
def t892 := AffineClosure.negative t890 l890
def t893 := AffineClosure.negative t885 l885
end W113Vega13.C00

namespace W113Vega13.C00.N784
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t784
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t784.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,3544,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12f02013502090203020108]⟩,⟨2,0x20ff6,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350209020106]⟩,⟨2,0x2a4db,0x1000100120100,[.raw 2 0x1fdf7df 32 0x12f0201b937373501a53003276e2316210820341f1e1a0812600d460302de19]⟩,⟨2,77644,0x1000100121100,[.raw 2 0x1fdf75f 30 0x12c0255372d351430412b012728230820081e121d181b1a193a0d01d219]⟩,⟨2,0x248a4,0x1000210100100,[.raw 2 0x1ff77df 25 0x1380136012c0601af3704280b276e216e1d281a461203c20f]⟩,⟨2,14529,0x1000210100110,[.raw 2 0x1ff77d7 34 0x1380136012c02010805370a36193514340530142c1a1d04170811020d018c033717]⟩,⟨2,0x1b9c0,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1350134012c040108013002]⟩,⟨2,48605,0x1000120101100,[.raw 2 0x1fdf75f 36 0x1380136012c02030855372d351430412b012728230820081e121d181b1a193a0d01d219]⟩,⟨2,0x2e65f,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x13102013602060203020108]⟩,⟨2,94441,0x101101211000,[.raw 2 0x375dd7f 12 0x1300201350134012c040108]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t784.length) := [(13577,0,0),(25305,0,1),(26056,0,2),(25737,0,3),(27114,0,4),(25434,0,5),(25813,0,6),(25595,0,7),(25185,0,8),(25881,0,9),(25850,0,10),(26099,0,11),(26777,0,12),(12614,1,1),(26605,1,2),(26128,1,3),(25252,1,4),(25811,1,5),(26749,1,6),(25522,1,7),(25853,1,8),(27024,1,9),(26567,1,10),(26593,1,11),(27186,1,12),(0x102f73,1,22),(0x21a66,1,29),(0x2f0b6c,1,46),(0x1266e0,1,52),(13078,2,2),(26097,2,3),(26090,2,4),(25716,2,5),(25795,2,6),(26351,2,7),(25809,2,8),(25447,2,9),(26028,2,10),(26555,2,11),(26667,2,12),(13053,3,3),(25771,3,4),(26076,3,5),(26132,3,6),(26088,3,7),(26169,3,8),(26122,3,9),(26131,3,10),(26150,3,11),(26086,3,12),(0xbe24c,3,30),(0x41b1c9,3,35),(24992,3,39),(0x7643cf,3,53),(0x3f62a8,3,55),(13310,4,4),(25965,4,5),(26033,4,6),(25365,4,7),(25722,4,8),(26347,4,9),(25972,4,10),(25401,4,11),(25635,4,12),(13050,5,5),(26223,5,6),(26233,5,7),(26148,5,8),(26404,5,9),(26043,5,10),(26207,5,11),(26110,5,12),(12895,6,6),(26572,6,7),(26264,6,8),(25562,6,9),(25867,6,10),(26054,6,11),(25662,6,12),(0x343fb9,6,35),(0x26a8a0,6,56),(12799,7,7),(26290,7,8),(26844,7,9),(26377,7,10),(25920,7,11),(25944,7,12),(13124,8,8),(26443,8,9),(26124,8,10),(26284,8,11),(26207,8,12),(12633,9,9),(25627,9,10),(25834,9,11),(25100,9,12),(12989,10,10),(26239,10,11),(26069,10,12),(12948,11,11),(25802,11,12),(12871,12,12),(0x2e173,12,55),(0x11d412,13,35),(0x44eb6,13,56),(0x96676,14,35),(0x41ff7,14,56),(0x31928,16,55),(0x59903,17,35),(0x3a181,18,47),(0x34015,18,55),(0x26663,20,56),(0x3f275,21,54),(0x47d3e,21,56),(4352,22,36),(21154,22,39),(0xfecc3,22,44),(0x1a0f6,22,46),(0x21d96,22,47),(68846,22,53),(38771,22,54),(0x29ecd,23,47),(24324,24,35),(0x230e0,24,44),(0x3ae80,24,47),(0xfb76d,25,35),(0x86b61,25,44),(0x3ff5a,25,52),(0x72830,25,54),(49909,25,56),(0x34274,26,54),(32752,29,39),(0xbc879,29,46),(0xfcb65,29,53),(0x85fc5,29,55),(0x2cdf0,29,56),(85912,30,44),(0x1caba,31,54),(0xa1061,31,56),(28346,33,56),(55959,35,39),(0x318e04,35,44),(0x1d7c34,35,52),(0xf7924,35,54),(0x2728d4,36,43),(0x3490b,36,55),(72811,38,44),(32140,38,56),(1070,39,39),(53500,39,44),(5191,39,48),(52913,39,51),(22214,39,52),(56080,39,53),(54656,39,54),(0xad169,43,52),(0xc2b93,44,46),(0x29c577,44,53),(0xc04e8,44,55),(0x12413f,46,54),(29985,47,52),(0x119328,48,48),(91086,48,55),(0x1df253,52,53),(0x211eeb,52,55),(0x2619e9,53,54),(0x44db9,54,55),(0xa2e1f,54,56),(0xf600b,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(527,![27,7,34,0,-35,18,9,-34,18,9,14,-36,-40]),(569,![28,20,36,0,-11,-19,-7,-14,-19,-25,9,15,40]),(486,![19,39,-11,0,17,6,-24,20,6,-40,-15,-10,-28])]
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
theorem conclusion : AffineWireTree.Solves t784 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N784

namespace W113Vega13.C00.N786
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t786
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t786.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,44131,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12f02013502090203020108]⟩,⟨2,0x1f5e3,0x1000100121100,[.raw 2 0x1fdf75f 30 0x12c0255372d351430412b012728230820081e121d181b1a193a0d01d219]⟩,⟨2,30425,0x1000200110100,[.raw 2 0x1fff5df 29 0x12f020f370a3605340533053201270a1f081d06190612020e1e032319]⟩,⟨2,8046,0x1000200111100,[.raw 2 0x1fff55f 29 0x12c0205370a360a340f330a3201270a1f101d08190217040e020d2d19]⟩,⟨2,0x247d8,0x110120000110,[.raw 2 0x35dffd7 23 0x13602010405390537053504190217021202110a030f11]⟩,⟨2,0x1c62f,0x1010010200111,[.raw 2 0x1df7fd5 17 0x13901350134012f06010200020d013002]⟩,⟨2,25659,0x101101211000,[.raw 2 0x375dd7f 17 0x13002013901350134012f06010200020d]⟩,⟨2,74605,0x110101021110,[.raw 2 0x35ddf57 10 0x1380206020106013102]⟩,⟨2,30339,0x121101010001,[.raw 2 0x375ddfd 19 0x53805350534061d021702110f0d0139020104]⟩,⟨2,42643,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x13102013602060203020108]⟩,⟨2,23832,0x1001010120001,[.raw 2 0x1f777fd 10 0x1310201380206020106]⟩,⟨2,84354,0x1001100111002,[.raw 2 0x1f5f57f 8 0x132020135020104]⟩,⟨2,79485,0x100100121100,[.raw 2 0x37df75f 23 0x12b0205390f370536052f041d0419020e1e0c1e061413]⟩,⟨2,60686,0x1020010101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,37030,0x1020010101110,[.raw 2 0x1ff7757 19 0x139020104053805350534061d021702110f0d]⟩,⟨2,64545,0x1001201111001,[.raw 2 0x1f7d57d 10 0x1320206040136020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t786.length) := [(10857,0,0),(22814,0,1),(22740,0,2),(22719,0,3),(21652,0,4),(22656,0,5),(22676,0,6),(22663,0,7),(22787,0,8),(22530,0,9),(22743,0,10),(22718,0,11),(22569,0,12),(0x1d944a,1,1),(22426,1,2),(22434,1,3),(22800,1,4),(22401,1,5),(22371,1,6),(22311,1,7),(22395,1,8),(22200,1,9),(22397,1,10),(22359,1,11),(22365,1,12),(0x17c2fd,1,14),(0x8f4bf,1,22),(0x15e6a7,1,55),(0x342a91,1,56),(0xab1fd,1,57),(11209,2,2),(22396,2,3),(22728,2,4),(22401,2,5),(22376,2,6),(22373,2,7),(22414,2,8),(22334,2,9),(22407,2,10),(22382,2,11),(22393,2,12),(11197,3,3),(22693,3,4),(22369,3,5),(22417,3,6),(22400,3,7),(22361,3,8),(22428,3,9),(22418,3,10),(22421,3,11),(22387,3,12),(0x785cf,3,17),(0xc9cbf,3,22),(16269,3,38),(0x3d80a5,3,43),(0x147400,3,49),(0xae4a6,3,52),(0x13fb7f,3,53),(0x54e39,3,57),(10762,4,4),(22632,4,5),(22728,4,6),(22721,4,7),(22709,4,8),(22680,4,9),(22787,4,10),(22758,4,11),(22619,4,12),(11199,5,5),(22444,5,6),(22433,5,7),(22374,5,8),(22434,5,9),(22412,5,10),(22411,5,11),(22404,5,12),(11201,6,6),(22389,6,7),(22387,6,8),(22422,6,9),(22385,6,10),(22388,6,11),(22429,6,12),(11216,7,7),(22370,7,8),(22483,7,9),(22336,7,10),(22371,7,11),(22452,7,12),(11183,8,8),(22395,8,9),(22407,8,10),(22400,8,11),(22453,8,12),(11320,9,9),(22339,9,10),(22398,9,11),(22431,9,12),(11183,10,10),(22381,10,11),(22416,10,12),(11203,11,11),(22417,11,12),(11208,12,12),(0x1a8951,12,35),(0x67e28,14,57),(0x3d426,19,47),(0x5ed71,20,47),(0x235ed,22,57),(25440,23,47),(25655,25,25),(0x99109,25,35),(0x3c022,25,48),(62334,25,51),(79163,25,55),(0x2f1b3,25,57),(0x3c592,26,57),(0x218a7,28,44),(57515,29,39),(0x6ba52,29,43),(0x2a0fd,29,46),(83441,29,47),(0xc0588,29,53),(0x6529e,29,54),(0x95b55,29,55),(65893,29,56),(475,30,39),(18002,31,39),(0x1a978,31,54),(75243,31,57),(10343,32,39),(0x3be5a,32,44),(0x27aa1,33,54),(0x91000,34,44),(82443,35,39),(0x231a2f,35,54),(20100,36,53),(0x2c8a54,36,55),(0x24af7,36,56),(533,39,39),(4549,39,46),(7059,39,48),(81884,39,51),(48920,39,57),(33045,42,47),(0xb8936,43,44),(46130,44,51),(0x10ead9,44,54),(0x1705bf,44,57),(0xfa446,47,48),(0x99a25,47,51),(45558,48,48),(0x1165ee,48,55),(0xbea79,50,53),(0x18f92,50,56),(0x128f71,51,54),(0x358b8,51,55),(0x12857c,52,55),(0x11d8eb,53,54),(0xa509f,53,57),(0x9620b,55,57),(0x5ced1,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(57853,![1,0,2,0,-2,1,1,-1,2,2,1,-4,-3]),(70134,![1,1,4,0,-1,-1,-2,-2,-2,2,0,2,2]),(2356,![18,31,10,0,0,-4,-5,-8,2,-40,10,-2,-4])]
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
theorem conclusion : AffineWireTree.Solves t786 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N786

namespace W113Vega13.C00.N787
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t787
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t787.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x45d39,0x1000100121100,[.raw 2 0x1fdf75f 30 0x12c0255372d351430412b012728230820081e121d181b1a193a0d01d219]⟩,⟨2,13844,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b0201340206020106]⟩,⟨2,6877,0x1001100110002,[.raw 2 0x1f5f5ff 17 0x13901340132012f020901350203020106]⟩,⟨2,38548,0x1001100111002,[.raw 2 0x1f5f57f 8 0x132020135020104]⟩,⟨2,15276,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x12f02090401350203020106]⟩,⟨2,22286,0x110101021100,[.raw 2 0x35ddf5f 10 0x1380206040131020104]⟩,⟨2,0x34168,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x13102013602060203020108]⟩,⟨2,91599,0x110120001110,[.raw 2 0x35dff57 21 0x13602030201060538053505340619021702110f0d]⟩,⟨2,28015,0x100100120100,[.raw 2 0x37df7df 19 0x1390136012f012b0223020b0137020c020606]⟩,⟨2,18959,0x101101211000,[.raw 2 0x375dd7f 12 0x1300201350134012c040108]⟩,⟨2,84599,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1350134012c040108013002]⟩,⟨2,5593,0x1010010100102,[.raw 2 0x1df77df 14 0x1350134012c0201080139020304]⟩,⟨2,0x1b7a0,0x1010210100100,[.raw 2 0x1df77df 31 0xa372d360a352834142f0f2e2d2c0227502406190c15060d5f190139020304]⟩,⟨2,62497,0x101201011011,[.raw 2 0x377dd75 31 0x1390203040a372d360a352834142f0f2e2d2c0227502406190c15060d5f19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t787.length) := [(2881,0,0),(6398,0,1),(7361,0,2),(6948,0,3),(4873,0,4),(6522,0,5),(6904,0,6),(6771,0,7),(7188,0,8),(7338,0,9),(6798,0,10),(6526,0,11),(6997,0,12),(2784,1,1),(6101,1,2),(6474,1,3),(7170,1,4),(6242,1,5),(6053,1,6),(5853,1,7),(7027,1,8),(7770,1,9),(6402,1,10),(7065,1,11),(5959,1,12),(0x999cf,1,22),(0x238b5,1,53),(3463,2,2),(6410,2,3),(6462,2,4),(6129,2,5),(6285,2,6),(6136,2,7),(6772,2,8),(7141,2,9),(6314,2,10),(6168,2,11),(6444,2,12),(3186,3,3),(6903,3,4),(6402,3,5),(6483,3,6),(6456,3,7),(6388,3,8),(6464,3,9),(6433,3,10),(6401,3,11),(6443,3,12),(0xb15f7,3,15),(0xd1c38,3,22),(54856,3,23),(0x1b075,3,26),(0x20bff,3,31),(0x1b5794,3,35),(0x11df82,3,53),(2894,4,4),(7099,4,5),(6733,4,6),(6934,4,7),(6566,4,8),(6528,4,9),(6879,4,10),(7457,4,11),(6840,4,12),(3299,5,5),(6512,5,6),(6082,5,7),(6778,5,8),(6843,5,9),(6626,5,10),(6538,5,11),(5692,5,12),(3613,6,6),(6759,6,7),(6734,6,8),(6058,6,9),(6692,6,10),(5478,6,11),(6145,6,12),(3524,7,7),(6328,7,8),(6291,7,9),(6419,7,10),(6353,7,11),(7128,7,12),(3244,8,8),(5999,8,9),(6604,8,10),(5770,8,11),(5928,8,12),(2835,9,9),(6362,9,10),(6446,9,11),(6539,9,12),(3264,10,10),(6122,10,11),(6139,10,12),(3918,11,11),(7009,11,12),(4010,12,12),(0x5492c,12,14),(0x297ce,12,25),(0x6482f0,12,35),(0x8da38,12,56),(56333,13,25),(37029,13,35),(13415,13,55),(42091,14,36),(96777,15,44),(0x249b5,17,47),(0x3dedb,20,47),(4753,21,39),(32048,22,29),(13639,22,39),(0x1d651,22,44),(0x47782,24,44),(0x1e245,24,47),(55012,25,25),(0x102d95,25,35),(10243,25,39),(0x24723,25,44),(39221,25,48),(46043,25,49),(0x121a8b,25,52),(17046,25,55),(0x39aa0,26,44),(0x7014f,29,35),(0x1b986,29,51),(0x32794,29,55),(33464,29,57),(0x47799,31,54),(7897,35,39),(0x274411,35,44),(0x2983e0,35,54),(0x71022,35,55),(0x191af9,36,54),(0x102307,36,55),(0x9208b,36,57),(1324,39,39),(34187,39,46),(19373,39,47),(20507,39,48),(46759,39,51),(73741,39,52),(45662,39,53),(0xbf054,44,44),(0x93d68,44,46),(54832,44,51),(0x1681ca,44,52),(0x1d406f,44,53),(0x2da9b,44,55),(0x46f2f,46,54),(0xe7604,46,57),(0x80dfd,47,48),(0xd3192,48,48),(0xc6c07,48,55),(0x1f23e0,52,53),(0x74feb,52,54),(0x20a282,52,55),(0x1f041b,52,56),(0x588f6,52,57),(16968,54,54),(56007,55,55),(27495,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(809,![10,-6,8,0,-14,6,24,-5,19,-3,10,-40,-28]),(427,![31,12,40,0,-25,-10,-27,-24,5,28,-10,3,4]),(140,![16,-21,7,0,-13,-22,12,27,-7,-7,-4,-17,40]),(229,![10,40,13,0,-6,15,0,6,-18,-38,0,-7,5])]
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
theorem conclusion : AffineWireTree.Solves t787 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N787

namespace W113Vega13.C00.N792
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t792
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t792.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x2a3e6f922a1cb96fcf204,0x1000210100100,[.raw 2 0x1ff77df 19 0x13b020c04012801270a21181d0a1a46033c0d]⟩,⟨2,0x11266ca604ae853eb1b3c0,0x1000210101100,[.raw 2 0x1ff775f 26 0x13b020c020306012a01290128012701261421461d141a01af11]⟩,⟨2,0x4b001efd535676cc26738,0x1000100110200,[.raw 2 0x1fdf5ff 23 0x12f020a380a350533021d021a02190216020d14030f13]⟩,⟨2,0xa4129906fa35bf93c470,0x110101201110,[.raw 2 0x35ddf57 10 0x1380224022306013102]⟩,⟨2,0x1e1abcb659ecb9a40ca12,0x210100100,[.raw 2 0x3ff77df 19 0x13b02193201270a21021d0a0d0a0c0a031e0f]⟩,⟨2,0x1e62d1596f748b529ef8d2,0x110200100,[.raw 2 0x3fd7fdf 21 0x13b02193201273c230a21021d0a0d0a0c0a031e11]⟩,⟨2,0x3b06639c2c4e4057bce6e,0x1000200111100,[.raw 2 0x1fff55f 29 0x12c020a3b0534053305320f2d0127041f0e1d0819020e040d14032319]⟩,⟨2,0x115e4d5cfba777c9130fee,0x1000100210100,[.raw 2 0x1fdfddf 32 0x12f0205352d3432332330022701b423201f281d14191016100d01d203018719]⟩,⟨2,0x294ec27a7f14f03ddd1e6,0x210100110,[.raw 2 0x3ff77d7 31 0x13b020104053a053605350534232c0128121d02120a0e020d140c5a032819]⟩,⟨2,0x1c8a558a5757708970218,0x1000120101110,[.raw 2 0x1fdf757 31 0x13b020c0203020108053b053a053605350531052c0a23061d040d1e030a15]⟩,⟨2,0x2d485b54e2a89dd8038a,0x110121000100,[.raw 2 0x35ddfdf 12 0x13602060401310203020106]⟩,⟨2,0x45f02f99bf09c43a8d4fc,0x110121000110,[.raw 2 0x35ddfd7 12 0x13602060201060131020304]⟩,⟨2,0x55b91999fa1d846e331b8,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x13102013602060203020108]⟩,⟨2,0x2a80383af7d503377b708,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1310201380224022306]⟩,⟨2,0x1087958620b37ca287bb2,0x1010010200101,[.raw 2 0x1df7fdd 14 0x1350134012c0201080130020104]⟩,⟨2,0x832eb96cfb281d129fa30,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1350134012c040108013002]⟩,⟨2,0x542c87cef0315644cee80,0x101101211000,[.raw 2 0x375dd7f 12 0x1300201350134012c040108]⟩,⟨2,0x116b497f6b3e85f719ce6,0x1001100111002,[.raw 2 0x1f5f57f 8 0x132020135020104]⟩,⟨2,0x1c545e5fec86a680efa92,0x1001100111012,[.raw 2 0x1f5f577 8 0x132020104013502]⟩,⟨2,0x187a66bc66ab7439f684,0x110010200100,[.raw 2 0x35f7fdf 27 0x136022304053719320a2c01270821021f061d0e1902161e032315]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t792.length) := [(0x1d1109c4c9c9355798ce4,1,39),(0xb0f5005a6cc5d5f127c7c,3,38),(0x95ffaa74ffb5c6b23feec,3,41),(0xb8fb43c17d3e64d20f5d0,13,14),(0x25936bebc8484abeb0138,13,16),(0x2bae7599c08e8744df670,13,22),(0x25936bebc8484abeb0138,13,25),(0x6af7ee9feef780d6f648,13,26),(0x39ce852c77237f81a4cd10,13,35),(0x7ac0fe51b9a769e6cc94c,14,16),(0x80df9800d35246f54a35c,14,25),(0x608653b517ea7d8661e22,14,52),(0x5b931d3865ecdf2cb4724,16,33),(0x4daaecffb67a73b7b8d94,17,17),(0x3a537058639e74f1ecd38,17,18),(0x8e3916e95b94d8597d16a,17,44),(0x3f24ce117731c4bb3b328,18,26),(0x57a1a251818b70eb071c4,18,33),(0x1a8eb42ebb8c0b02e20aa,19,44),(0x4f4590c0b7c68dac54b0c,19,56),(0x266081c2f5b794e5ea586,20,46),(0xfe974ab2f1a9ebf92599e,20,47),(0x980d77bcc36c12286bf8c,20,59),(0xf4c8035c02b28a43a128,21,47),(0xf4c8035c02b28a43a128,21,59),(0x1386d82aaceeabbbb1c55c,22,22),(0xe0596f31c5217ac1aebc,22,26),(0x19230e9838118d553f4cc4,22,33),(0xdacaaca4439aac36e7e4,22,41),(0x7bdaac79da2c1cb90976b8,24,35),(0x119622577208ae9311fa48,24,52),(0x1aac1bca0b163e073c4c,25,25),(0x19dab36650af4f00b8380,25,39),(0x37b5bc34e5a1aa0fb9d6,25,58),(0x4319b141d0e9f4a5afae,26,39),(0x8f6bb98cc2306a1bc3eec,27,59),(0xe768414d39461050a4934,28,29),(0x1021f93de09596695b66c8,28,44),(0xd9e32c9aa46b2b6b456ac,28,56),(0x21807231e31bfd5f270c08,29,29),(0x205ac7cad182555d2234,29,42),(0xb4619091527abeed553be,29,46),(0x1b42b27407121d7fc449a8,29,57),(0xb3465cd331bb523b04778,29,59),(0x435057ee0186eebdb47644,31,35),(0x5dbe7a6158c4ab9f4a0,32,50),(0x70ffca1ac8421e6145990,33,33),(0xb8ca40e36f379e082f8c,33,39),(0xbfeeddfdb2268168476a6,33,43),(0x28f401dbb304e6ad9c8ec,33,55),(0x29fba3ff63409af5a10ac,35,38),(0xd72607359c2f02b84478,35,39),(0x1990050fd2865f9a7b988,35,40),(0x13c13f481911f15fc90f54,35,41),(0x1a7a8152871ef1a599c,35,42),(0x100ee7c68df4273cb155,38,55),(0x3dfda182ec1e7cb53ef57,39,43),(0x2021567f49d10344e1bad,39,53),(0x186c3eba7dc43e6af8a76,39,54),(0x41c36d5edc4ce955c4ed5,39,56),(0x156dfcf6e52372f4b84de,39,58),(0x4441c24a9b46af26b3cf,39,59),(0x1ceb2c004fe43670326cc,40,53),(0x5922c6bb0902a9b2c2f,40,54),(0xc751a9d50846d3ca8ef0,40,59),(0x5efd0511006730392be10,41,44),(0xe2c44b9f9a8adb72adb,41,58),(0xb99cbfb5ec8d2693b9aa,42,46),(0x7fc2bb2005c5db7d046e,42,47),(0x2736323c66b73283f02b3,42,53),(0x38eddbf84d8032e650406,42,56)]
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
theorem conclusion : AffineWireTree.Solves t792 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N792

namespace W113Vega13.C00.N793
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t793
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t793.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,92780,0x1000100120100,[.raw 2 0x1fdf7df 30 0x12f02053819360a350530052e1423021e0c1d061a0a190a0d018c032819]⟩,⟨2,0x1ea62,0x110101201110,[.raw 2 0x35ddf57 10 0x1380224022306013102]⟩,⟨2,0x2ba97,0x1000200111100,[.raw 2 0x1fff55f 27 0x12c020a360534053305320f2d0127041f0e1d0c19020e14032317]⟩,⟨2,0x459ac,0x20110100100,[.raw 2 0x3fd77df 15 0x13901360134012e0201020b013b02]⟩,⟨2,0x2bcdc,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x13102013602060203020108]⟩,⟨2,81739,0x101101211000,[.raw 2 0x375dd7f 12 0x1300201350134012c040108]⟩,⟨2,56583,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1350134012c040108013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t793.length) := [(5316,0,0),(10603,0,1),(11117,0,2),(10819,0,3),(11205,0,4),(10372,0,5),(10283,0,6),(10736,0,7),(10367,0,8),(11458,0,9),(10458,0,10),(11731,0,11),(11379,0,12),(5569,1,1),(10735,1,2),(10822,1,3),(10836,1,4),(10720,1,5),(10968,1,6),(10766,1,7),(10716,1,8),(10297,1,9),(11083,1,10),(10908,1,11),(11139,1,12),(0x213702,1,22),(0x11c9f9,1,29),(0x383452,1,35),(0x19a3b2,1,43),(0x7ef4c,1,52),(0x115c94,1,53),(0x1e09f3,1,54),(0x370c50,1,56),(0x41f0fe,1,57),(5637,2,2),(10784,2,3),(11142,2,4),(10318,2,5),(10288,2,6),(10591,2,7),(10328,2,8),(11308,2,9),(10529,2,10),(11576,2,11),(11216,2,12),(5391,3,3),(10803,3,4),(10782,3,5),(10813,3,6),(10804,3,7),(10785,3,8),(10834,3,9),(10791,3,10),(10780,3,11),(10790,3,12),(0xabbe1,3,30),(34849,3,32),(0x2b6f09,3,34),(0x2e6799,3,35),(17604,3,38),(0x1be01b,3,51),(0xf8c09,3,53),(0x1e7076,3,54),(0xf758a,3,55),(0x9ca83,3,57),(5318,4,4),(10867,4,5),(10770,4,6),(10639,4,7),(10864,4,8),(10583,4,9),(10785,4,10),(10612,4,11),(10592,4,12),(5456,5,5),(11007,5,6),(11018,5,7),(10921,5,8),(10879,5,9),(10841,5,10),(10658,5,11),(10721,5,12),(5588,6,6),(10997,6,7),(10976,6,8),(10379,6,9),(11095,6,10),(10488,6,11),(10826,6,12),(5467,7,7),(11018,7,8),(10739,7,9),(10870,7,10),(10427,7,11),(10543,7,12),(5465,8,8),(10895,8,9),(10852,8,10),(10637,8,11),(10749,8,12),(5798,9,9),(10326,9,10),(10677,9,11),(10300,9,12),(5557,10,10),(10727,10,11),(10951,10,12),(5413,11,11),(10752,11,12),(5414,12,12),(79170,15,44),(85602,20,47),(0x5c665,21,44),(29590,22,22),(0x49106,22,47),(0x8391c,22,54),(71337,24,47),(43258,25,29),(0x24b22d,25,35),(0x19216,25,50),(0x69c63,25,55),(63929,26,50),(0x4def6,26,52),(13181,29,29),(66068,29,32),(0x11a482,29,35),(0x9971f,29,36),(0x556d6,29,43),(0x2193a,29,48),(0xd0533,29,54),(57022,29,55),(0x9829f,29,57),(15045,33,51),(0x2067d,33,55),(0x23bd0,35,39),(0x1f42c2,35,44),(0x913fa,35,50),(0x203717,35,51),(0x551536,35,54),(0x1dd90f,35,57),(0x14b7a2,36,56),(31313,39,43),(16997,39,57),(0x15f63b,43,44),(35577,43,48),(0x32045,43,55),(0x45197,43,59),(0xd60c1,44,51),(0x822c0,44,52),(0xd55ba,44,55),(0x5d858,44,57),(1276,46,50),(0x107429,46,52),(61152,46,56),(69552,47,47),(0x5c6af,47,50),(0xb1fb3,51,53),(0xcc871,51,54),(0x5dd77,51,57),(0x165de6,52,53),(0x145266,52,56),(0x8dc43,52,57),(0xbe03f,53,56),(0x1827eb,54,55),(0x113960,54,57),(0xd9047,55,56),(0x91399,55,57),(0x509e2,55,58),(0xb4cfc,56,56),(0x6b91e,56,57),(0x14d39d,56,59),(0x4bb3e,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(416,![40,5,20,0,-22,11,4,-10,11,-20,4,-30,-26]),(175,![36,-11,40,0,5,-18,-32,-15,-18,31,-21,28,7]),(2071,![5,28,12,0,5,-14,4,-14,-14,-40,17,17,28])]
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
theorem conclusion : AffineWireTree.Solves t793 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N793

namespace W113Vega13.C00.N794
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t794
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t794.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2bfbb,0x1000100120100,[.raw 2 0x1fdf7df 30 0x12f02053819360a350530052e1423021e0c1d061a0a190a0d018c032819]⟩,⟨2,5855,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c02053819360a350530052e1423021e0c1d061a0a190a0d3c032819]⟩,⟨2,42801,0x1000100110200,[.raw 2 0x1fdf5ff 23 0x12f020a380a350533021d021a02190216020d14030f13]⟩,⟨2,0x222c6,0x1000200111100,[.raw 2 0x1fff55f 27 0x12c020a360534053305320f2d0127041f0e1d0c19020e14032317]⟩,⟨2,94657,0x110101200110,[.raw 2 0x35ddfd7 29 0x283a19390f380f370f2f022750230a21021e061d061546170131020304]⟩,⟨2,0x1a5d0,0x110101201110,[.raw 2 0x35ddf57 25 0xa3a0a390537052c01271e230621041d02161e031915013102]⟩,⟨2,0x396bd,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x13102013602060203020108]⟩,⟨2,3750,0x1001020111001,[.raw 2 0x1f7f57d 12 0x13102030401360206020106]⟩,⟨2,0x1e4f8,0x110121000110,[.raw 2 0x35ddfd7 12 0x13602060201060131020304]⟩,⟨2,18989,0x101101211000,[.raw 2 0x375dd7f 12 0x1300201350134012c040108]⟩,⟨2,46487,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1350134012c040108013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t794.length) := [(8026,0,0),(15061,0,1),(16086,0,2),(14652,0,3),(13867,0,4),(14115,0,5),(14416,0,6),(14111,0,7),(14426,0,8),(14247,0,9),(14378,0,10),(13927,0,11),(14657,0,12),(7400,1,1),(15029,1,2),(14546,1,3),(14324,1,4),(14432,1,5),(14565,1,6),(14440,1,7),(14481,1,8),(14510,1,9),(14523,1,10),(14368,1,11),(14604,1,12),(0x9baa0,1,35),(75432,1,39),(0x2e7d6e,1,54),(0xf441d,1,55),(0x4e0814,1,58),(7930,2,2),(14524,2,3),(14103,2,4),(14175,2,5),(14416,2,6),(14117,2,7),(14372,2,8),(14327,2,9),(14316,2,10),(13905,2,11),(14607,2,12),(7260,3,3),(14689,3,4),(14554,3,5),(14552,3,6),(14547,3,7),(14530,3,8),(14555,3,9),(14536,3,10),(14531,3,11),(14541,3,12),(0x185b7f,3,28),(0xa3f59,3,29),(0x333b6e,3,52),(0x9a106,3,54),(0x30196e,3,57),(7377,4,4),(14742,4,5),(14565,4,6),(14748,4,7),(14697,4,8),(14628,4,9),(14665,4,10),(14882,4,11),(14552,4,12),(7351,5,5),(14601,5,6),(14706,5,7),(14627,5,8),(14682,5,9),(14613,5,10),(14758,5,11),(14541,5,12),(7361,6,6),(14595,6,7),(14582,6,8),(14501,6,9),(14700,6,10),(14605,6,11),(14657,6,12),(0x31302,6,39),(0x21af7b,6,55),(0x19e872,6,58),(7360,7,7),(14631,7,8),(14704,7,9),(14625,7,10),(14780,7,11),(14532,7,12),(7285,8,8),(14619,8,9),(14580,8,10),(14639,8,11),(14536,8,12),(7370,9,9),(14535,9,10),(14716,9,11),(14516,9,12),(0xb8467,9,44),(7346,10,10),(14649,10,11),(14613,10,12),(0x2787f,10,55),(0xff4f7,10,56),(7439,11,11),(14506,11,12),(7312,12,12),(0x2b3063,12,35),(0x47517,13,52),(0x2ab70,13,55),(0x1d3c8,13,57),(0xd4cde,13,58),(34005,14,52),(0x864ff,14,56),(61973,15,56),(0xc004b,16,56),(0x7ff48,17,47),(93548,18,47),(0x6811f,22,47),(0x1dc75,24,52),(0x151dbe,25,35),(3441,25,39),(0xa04b9,25,52),(82701,25,57),(67146,26,47),(0x7d36b,26,52),(11426,28,56),(0x53cc5,29,29),(4587,29,39),(0x266a0,29,44),(0x8bc19,29,48),(0x72d72,29,52),(0xdb9bd,29,57),(5347,32,39),(30032,33,39),(0x17fa1d,34,56),(0x330cf,35,39),(0x17025e,35,44),(0x66be4,35,47),(14591,35,50),(0x8eaca,35,54),(0x244499,35,58),(6364,39,43),(23133,39,53),(20263,39,55),(11851,39,57),(0x2aa6e,43,44),(0x2fa7f,43,47),(0x66ff3,44,47),(0x172de5,44,49),(0x244993,44,58),(921,45,56),(0x100a59,46,52),(0x7042a,46,55),(0x489f2,46,57),(0xe6cee,46,58),(0x14d18d,50,54),(0xd8767,51,54),(0x70d06,52,53),(0x285885,52,54),(0x44ab4,52,56),(0x84d52,53,55),(0x26573,53,56),(0x2c01f6,53,58),(0x1145b5,54,55),(0x5c17b,54,56),(0x11fc14,54,57),(0x75db2,56,58),(0x78bfd,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(578,![1,4,8,0,2,5,-40,9,3,35,-32,11,-29]),(1133,![40,13,37,0,-16,-11,-3,-12,-5,-7,-6,-18,2])]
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
theorem conclusion : AffineWireTree.Solves t794 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N794

namespace W113Vega13.C00.N799
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t799
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t799.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x28118,0x110101201110,[.raw 2 0x35ddf57 10 0x1380224022306013102]⟩,⟨2,0x2382d,0x1000100121100,[.raw 2 0x1fdf75f 32 0x12c025f3d143814360f3505341e30192e0226201d2e190418160d0a0301821b]⟩,⟨2,63516,0x1000200111100,[.raw 2 0x1fff55f 31 0x12c02143d053919360f340f330a3202270c1f1e1d021b10190a17040e501b]⟩,⟨2,79270,0x110101000112,[.raw 2 0x35ddfd7 8 0x13b020131020304]⟩,⟨2,22041,0x110101001112,[.raw 2 0x35ddf57 6 0x13a02013102]⟩,⟨2,18497,0x110020001111,[.raw 2 0x35fff55 25 0x13d0205380f36053405300a2c021d08190a0c0a0614030a15]⟩,⟨2,0x515d4,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x13102013602060203020108]⟩,⟨2,4745,0x1001020111001,[.raw 2 0x1f7f57d 12 0x13102030401360206020106]⟩,⟨2,0x19992,0x110010001211,[.raw 2 0x35f7f75 25 0x13d020a38053505340a2f052c021d0419021802110a060f15]⟩,⟨2,59024,0x1001101110200,[.raw 2 0x1f5d5ff 25 0xa38053505340a2f052c021d0419021802110a060f15013d02]⟩,⟨2,5216,0x110120000110,[.raw 2 0x35dffd7 27 0x13602010405390a3505340530052c0619021802170a061e031415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t799.length) := [(477,0,0),(988,0,1),(1156,0,2),(1123,0,3),(903,0,4),(1102,0,5),(1005,0,6),(946,0,7),(1171,0,8),(968,0,9),(1092,0,10),(1077,0,11),(914,0,12),(574,1,1),(1010,1,2),(1009,1,3),(1003,1,4),(1010,1,5),(1099,1,6),(1006,1,7),(1077,1,8),(1080,1,9),(1100,1,10),(1085,1,11),(1040,1,12),(0x50dfd3,1,54),(0x679bdd,1,56),(493,2,2),(1035,2,3),(1179,2,4),(1021,2,5),(1008,2,6),(1039,2,7),(986,2,8),(1034,2,9),(1015,2,10),(1006,2,11),(1069,2,12),(517,3,3),(1126,3,4),(1014,3,5),(1017,3,6),(1056,3,7),(1027,3,8),(1069,3,9),(1048,3,10),(1035,3,11),(1070,3,12),(0x8f28f,3,37),(0x1dbaa,3,38),(0x7329c6,3,52),(0x107bd5,3,53),(0x2afb25,3,54),(0x2ed4ee,3,56),(412,4,4),(1079,4,5),(1018,4,6),(1035,4,7),(1146,4,8),(945,4,9),(1079,4,10),(1084,4,11),(969,4,12),(521,5,5),(1042,5,6),(1074,5,7),(1011,5,8),(1081,5,9),(1009,5,10),(1022,5,11),(1100,5,12),(545,6,6),(1066,6,7),(1032,6,8),(1063,6,9),(1051,6,10),(1062,6,11),(1060,6,12),(0x1d5333,6,29),(0x5d830,6,39),(0xd1991,6,51),(548,7,7),(1044,7,8),(1090,7,9),(1037,7,10),(1060,7,11),(1108,7,12),(486,8,8),(1026,8,9),(1009,8,10),(1016,8,11),(1000,8,12),(543,9,9),(1024,9,10),(1035,9,11),(1086,9,12),(520,10,10),(1029,10,11),(1033,10,12),(509,11,11),(1048,11,12),(568,12,12),(0x5e078,13,29),(19511,13,39),(0x49f72,13,44),(0x8d741,13,52),(57157,13,55),(1464,17,39),(0x3faaa,18,57),(59524,20,47),(20819,21,47),(0x3a920,21,57),(0x1a5c9,22,57),(0x2067f,25,29),(0x14d6ac,25,35),(40160,25,39),(0x5a50f,25,47),(0x15c474,25,52),(81398,25,55),(0x3f7c5,25,57),(77603,25,61),(0x73774,26,47),(0x2084d,26,57),(0x307e4,29,35),(16214,29,38),(0x3db0d,29,44),(0x80fc5,29,46),(0x43970,29,48),(0x7aab3,29,54),(0xea881,29,56),(3370,32,39),(90250,33,57),(0x241209,35,36),(0x39c7f,35,39),(0xb3fba,35,46),(0x24dfa2,35,47),(0x3423f4,35,57),(0x19cfb,38,44),(33905,39,43),(60843,39,44),(12873,39,53),(25731,39,54),(93967,39,56),(44857,39,61),(0x11df61,44,52),(0x9b765,44,54),(0x2800d4,44,56),(0xd35ea,44,57),(0x33b44,46,47),(0x93a00,46,51),(0xe4390,46,52),(0x5abd8,46,55),(19853,46,61),(0x9fa47,47,47),(0x1f2d2,48,52),(0x592a4,50,54),(0x3419c,51,56),(0x18a14,52,52),(0x4e0263,52,54),(0x358da1,52,56),(0x275eb9,54,55),(0x18ae2a,54,56),(0x173116,54,61),(0x15915a,55,56),(0x92a38,55,57),(0x167575,56,61),(0x707e7,57,57),(0xbe4fd,57,61),(61960,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x42c18,![2,2,1,0,-1,0,1,-1,0,-4,1,0,1]),(16827,![2,-1,3,0,-2,-4,1,-1,1,2,-1,-1,3])]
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
theorem conclusion : AffineWireTree.Solves t799 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N799

namespace W113Vega13.C00.N800
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t800
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t800.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x57517eda7f48bda,0x110101201110,[.raw 2 0x35ddf57 10 0x1380224022306013102]⟩,⟨2,0x55056c1f2b799ee,0x110101201100,[.raw 2 0x35ddf5f 32 0x13d013c01380136022404230403020f05390a3605320a22021a08190a01140f]⟩,⟨2,0x9c75eda4f5d5c6a,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c02053819360a350530052e1423021e0c1d061a0a190a0d3c032819]⟩,⟨2,0x63e9e7461ffb17c,0x1000100111200,[.raw 2 0x1fdf57f 29 0x12c0219380a3632350a3301270a23121d101a08190416040e020d4619]⟩,⟨2,0x2a4c2352a1d3f6c,0x1001201110000,[.raw 2 0x1f7d5ff 21 0x13d020539053605330a24041f021d021a02160f11]⟩,⟨2,0x7fae0406cad5f54,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13d0201350203020106]⟩,⟨2,0x241f8f13e57d0ac,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13d0203040135020104]⟩,⟨2,0x16d7feb95b9f92c6,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x13102013602060203020108]⟩,⟨2,0xf31b90ccae53bd6,0x1001020111001,[.raw 2 0x1f7f57d 12 0x13102030401360206020106]⟩,⟨2,0x6e8efb90aa1dc8e,0x1001010110002,[.raw 2 0x1f775ff 6 0x13102013a02]⟩,⟨2,0x6461fb3697d338a,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013b02]⟩,⟨2,0xb5353577c1a985e,0x110101000112,[.raw 2 0x35ddfd7 8 0x13b020131020304]⟩,⟨2,0x60f1d6d1fd9b3f4,0x110101001102,[.raw 2 0x35ddf5f 21 0x13c02030405390a3605320a22021a08190a01140f]⟩,⟨2,0x1974730b43fd1ca,0x110101001112,[.raw 2 0x35ddf57 6 0x13a02013102]⟩,⟨2,0x751d5be38d2f634,0x110210001111,[.raw 2 0x35f7f55 21 0x539053605330a24041f021d021a02160f11013d02]⟩,⟨2,0x1e286fedd5d14f6,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1350134012c040108013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t800.length) := [(0xdf9d934a3a543cc,1,22),(0x123ae287942ac7f4,1,26),(0xccd9750d072ecb8,1,39),(0xa2b266d56ce86d6,3,39),(0x1f778eb18df4cacc,3,40),(0x595adf2aa9a2316,3,42),(0xe140681132d1d1c,6,39),(0x21db12e79be65dec,13,29),(0xb6d405e21d0e3e,13,39),(0x93094c741f42816,13,51),(0x6ce625f1cd8e3d4c,13,52),(0x33400b191bab167c,13,55),(0x1078e1385b54092c,17,47),(0x9a86cc2c028ca0c,17,57),(0x194017f74d2f4f08,19,47),(0xc3a63ff7ee525b8,19,57),(0x6629457711e47e1c,20,35),(0x124c965b8e0f6782,20,56),(0x1a68c8cd330621b4,21,47),(0x14ac5ccc86ac8396,22,54),(0x35236f52d254ed44,24,35),(0x1450acb26f127e6e,24,47),(0x8a106500efc2214,25,29),(0x68f8a1bbda04210,25,35),(0x3227e18a17e29c8,25,47),(0x62a4a4bbfc3a39d2,25,51),(0x7b617818c488d920,25,52),(0x2030fb37ef0f2e0e,25,56),(0x1aaa77818bc23910,26,47),(0x585bda609cac2c00,26,57),(0x5aa1e1f8d0c4df4,29,32),(0xc4e374c90c09568,29,33),(0x330bfce4262a4c,29,38),(0x124c965b8e0f6782,29,46),(0x246bb3ff3781aa86,29,53),(0x16ace22f92418702,29,61),(0x2146868510ee174e,31,56),(0x16b8724a381df58,32,39),(0x2ef87b5fd8c3ae76,32,44),(0x9cbfbbc211e6a8c,32,47),(0x2cacbdeb841117f8,32,57),(0x9b741dd7938284ce,34,61),(0x9bd922c23ed682e,35,39),(0x12e865c8d4ad2474c,35,48),(0x9736787035f1d15a,35,54),(0x7a01c5139fbb3124,35,57),(0x403e650c4eadfb9,38,47),(0x1b4ed5d8492081c,38,57),(0xc8dcd8a165999f,39,44),(0x2f21433d061c3f5,39,53),(0x6c55aacb0e1c6a6,39,54),(0x4528b1d7b5b928d,39,56),(0xd76e88a126b58b,39,57),(0x1d8cf7a5923c2b,41,56),(0x6baccf5508517d,42,44),(0x617589519b33dc7,42,56),(0x4a8ce5365ec0e8,42,57),(0x14af4d61170c22a2,43,57),(0x7059e4200333c4e,44,46),(0x7ac1ca7debd2d17c,44,52),(0x2dbf77e4e32682c5,46,51),(0x454f0f56b23208c8,46,52),(0x81a761d99867fc17,48,61),(0xee928461c5354a21,50,54),(0xabfd4d0e0fb76a74,50,56),(0x2280fc6389fbcd77,50,61),(0x106d7a851bbb9c884,51,54),(0xcbb1c163ad9d0508,52,54),(0x1eb1732114ad7c08,52,61),(0x61747f0027cf144,53,55),(0xd5d8c5f997a14040,54,56),(0xa51bc75f01442990,54,58),(0x4f157cd26c489b2e,54,60),(0x1356d87e4d6734ec,57,57),(0x1577dc90a025b2e2,61,61)]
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
theorem conclusion : AffineWireTree.Solves t800 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N800

namespace W113Vega13.C00.N801
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t801
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t801.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3b6b316c87c297293e22,0x1001010111200,[.raw 2 0x1f7757f 14 0x13c013801350131012c0a013b02]⟩,⟨2,0x5622ebe4a003b4429f5e,0x110101201110,[.raw 2 0x35ddf57 10 0x1380224022306013102]⟩,⟨2,0x1ac8665644add763c221e,0x1000200110100,[.raw 2 0x1fff5df 29 0x12f020f3c0a361434143305320127101f1a1d06190617080e78034119]⟩,⟨2,0x23a3b70ce623244e77400,0x1000200111100,[.raw 2 0x1fff55f 32 0x12c02373c323650344b33143204273e1f661d021b1c19161702131e0e02841b]⟩,⟨2,0x1ea5ab880008ded83492e,0x1000100110200,[.raw 2 0x1fdf5ff 21 0x12f020a3c0a380f35021f021d021a021602120f11]⟩,⟨2,0x55fd0c68c06dd91866a2,0x1000100111200,[.raw 2 0x1fdf57f 21 0x12c02053c05380a350a23021d041b021a020e1411]⟩,⟨2,0x140ac58278cffde777f1c,0x1000100210100,[.raw 2 0x1fdfddf 33 0x12f022d3c2d39053819354b340a336930022701c823481f181d1619101601aa1b]⟩,⟨2,0x3fe30a2f20aa19cc89df2,0x110101000112,[.raw 2 0x35ddfd7 10 0x13b02013c0135013206]⟩,⟨2,0x15feff99c04e60aae1ae2,0x1001010111002,[.raw 2 0x1f7757f 10 0x13c0135013206013b02]⟩,⟨2,0xe08bc2838d11a44ed50e,0x1001100111002,[.raw 2 0x1f5f57f 10 0x13202013c013b013506]⟩,⟨2,0x851e9f8486e5cd1055c6e,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x13102013c01380135022408]⟩,⟨2,0x4ecd9328a545139a4e8c,0x1001021110001,[.raw 2 0x1f7d5fd 33 0x53919350f340a300f2c021d1019041804170211020d0a063219013c013a013606]⟩,⟨2,0x94bd4df1bbc745dfd054,0x1001021111001,[.raw 2 0x1f7d57d 29 0x53c053905380f35053405300a2c0619041714031415013c013b013606]⟩,⟨2,0x166ea97f57c7588212c8a,0x110120001110,[.raw 2 0x35dff57 33 0x13c013a013606053919350f340a300f2c021d1019041804170211020d0a063219]⟩,⟨2,0x7c7598c7cf7bac5a70ae,0x1010010200111,[.raw 2 0x1df7fd5 14 0x23c023b01350134012c0a013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t801.length) := [(0x186c603990c3be20812a8,3,38),(0x4564a0db4fb85c14e85c8,3,40),(0x111794c90b0672085ecee8,13,35),(0x7560b6ef8054c502359ee,13,52),(0x745d82ad8eed9d11cd32a,13,55),(0x1906e38831e10834816ca,13,57),(0x212a56df22637afb2b782,14,57),(0x6e1efb82306e20937a0,16,46),(0x41ca9878f139f32c7298,17,29),(0x4925fd3bdaaa9e3553902,17,47),(0x7804fed7d65f6352487bc,17,60),(0x623910bc706ba6340ec8,18,29),(0x2c614cc3e477bb3088b72,18,60),(0x7c83f09f847e4b5724276,19,47),(0x3cefe437f9e45afda3b0,22,39),(0xa63306e9ca7e6de86f9e6,22,47),(0x30af032130dfc4861de66,22,54),(0x172884e382748e470a126,22,56),(0x7eb98560e67725d7fd876,22,60),(0x2ae0db59eee2a7c381c2c,24,29),(0x3019d8ddc298528af3f42,24,55),(0x309125f446736b600e554,25,25),(0xb1750a06c82882767ddae,25,52),(0x3200a9ab099600191d20,25,55),(0x519c34ce6c017ce230fee,25,57),(0x23b3ce97160b2a8dbd46,26,39),(0x329ef1a2faf1d510b68f4,26,52),(0x84c13d634043e3704902,26,55),(0xb6c906294c8269d0317dc,26,57),(0x15307fc9e24605125133c,27,29),(0x9253eb2a897a760b97b4,27,56),(0x328c44037424b1d6bf604,28,29),(0x1e7193034156ba88559e6,28,54),(0x99c2843a10a863a4e274e,28,60),(0x23b863541452a6f203b40,29,29),(0x35c8a3fbaf5ed33d36bc0,29,32),(0x15b92322122179f0f4f40,29,33),(0xa1867b2d7f5e0253dd76,29,38),(0xf5a032f6e2f95bee48ada,31,56),(0x81a89631b35130cb71992,32,44),(0x478befaeb2c84fe63a016,32,47),(0x18e8d66ea5abebd16753e,32,50),(0xa7dfb0a43010548ed4a80,32,60),(0xe4618c8519c7bd9cbefa8,33,52),(0xbf4159bfa1287bd970218,33,55),(0x7edaf057f3a5fd04257dc,33,57),(0xfd9e5fd6b9b46d261e4e,35,38),(0x3459b01f585049a2c8720,35,39),(0x2f4ab354ec2b8338dbb0,35,41),(0x4fce5d4e847cc3600f07,38,44),(0x1e036b5c12db62c60283c,38,52),(0x178ae9f04fc3f032f521e,38,55),(0x1ea3cd72561bd98e837d,38,60),(0x52e20def25e058e60e66,39,43),(0x4b645ae79ac8b5753630,39,44),(0x16a16ab497823de683da,39,46),(0x72c987cf520340637daa,39,51),(0x457cb330118fb7391752,39,53),(0x6a9877c97939beef3b4c,39,56),(0xe391cf3daa800a39631a,39,58),(0x862ced1a78974fbe6c88,39,60),(0x74ef0c1d9f85675436ab,41,60),(0x127405daadb701d4d772f,42,54),(0x1db2adc25b739c475321c,42,56),(0x87c74c6185c286ec5ed04,46,50),(0x41aa95c9afe660621c5f8,46,52),(0x363cd475ac675ee43328e,47,47),(0x10df7c8c9be7541479d995,47,57),(0x1f9149926a323e448ba87,48,48),(0x18cbd1dedfc4e6f35a298b,50,53),(0x65b9e0d188e155f22bf46,50,56),(0xc1dbd9419b1c6ef2c78d6,51,54),(0x8473ee245cb590772e16,51,56),(0xe2803bd04d1df41c6f66d,52,54),(0x1de3d20fede7ca3b023852,53,58),(0xc107d261f8edc4af2843,56,58),(0xa4cb44201fa3626bac45d,57,57)]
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
theorem conclusion : AffineWireTree.Solves t801 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N801

namespace W113Vega13.C00.N802
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t802
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t802.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x3fe63960209fa5f353386,0x1001100111002,[.raw 2 0x1f5f57f 8 0x132020135020104]⟩,⟨2,0x6111f2f50f266bfb9068,0x1001200111001,[.raw 2 0x1f7f57d 10 0x1320201360206020106]⟩,⟨2,0x3d152924a12f8c00be9fe,0x1001010211000,[.raw 2 0x1f77d7f 29 0x13b02553a0a371935192f192e022a322346220a1e0e1d0e1906136e19]⟩,⟨2,0xca892adf6bdaaf5d7f2b8,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x13102013602060203020108]⟩,⟨2,0x80ad85a8990d0517ec9e,0x1000100111200,[.raw 2 0x1fdf57f 31 0x12c02053b19380a3637350a3301270a23021e161d121a08190416080e501b]⟩,⟨2,0x5294530172c4012a1db08,0x1000100121100,[.raw 2 0x1fdf75f 17 0x12c02053b0535021e041d021a020d0a0d]⟩,⟨2,0xb0460e1f8ed531a83d74,0x1001210110000,[.raw 2 0x1f775ff 26 0x643b7d364b32322f0229032732241e1d32191e1801e115013a02]⟩,⟨2,0x5dcb5f3e128e0b8a1d04,0x1001201110001,[.raw 2 0x1f7d5fd 29 0x5380537053505340f320a2f041d041902171406191501360203020106]⟩,⟨2,0xb646394d22d728ab865a,0x1001201111001,[.raw 2 0x1f7d57d 10 0x1320206040136020104]⟩,⟨2,0x3dd7c1168ba7858dd1c4e,0x1001010121010,[.raw 2 0x1f77777 37 0x13b02010408b33508b32f042a1128042603d62102ac1d01821c281a01821801820e0ea117]⟩,⟨2,0x4f219b9484348efe7a56c,0x1000200110100,[.raw 2 0x1fff5df 32 0x12f026e3b053914340f330f3203274a1f381d041b08190e161012040e01961b]⟩,⟨2,0x179116b6d5a5f9476fb8,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b0201340206020106]⟩,⟨2,0x1885fe588430431e94f38,0x1201001111001,[.raw 2 0x1f7d57d 29 0xa3b0a3905380f370f350a32052b0a23041d0619280314170136020104]⟩,⟨2,0x99f44cbadcfcd1c6c712,0x1000010121110,[.raw 2 0x1ff7757 29 0x13b0135012c040108193b19380196357d32192f012804266e1d029311]⟩,⟨2,0x1c1b45663041e39f68c9a,0x110201001111,[.raw 2 0x35fdf55 26 0x13a02643b7d364b32322f0229032732241e1d32191e1801e115]⟩,⟨2,0x4c329e1376c3761836fc6,0x110101001112,[.raw 2 0x35ddf57 6 0x13a02013102]⟩,⟨2,0x43cb0a00d9969dbd6dc06,0x110101020101,[.raw 2 0x35ddfdd 37 0x8b33508b32f042a1128042603d62102ac1d01821c281a01821801820e0ea117013b020104]⟩,⟨2,0x1519f16f63d64cbc3a458,0x1001021110001,[.raw 2 0x1f7d5fd 33 0x323b01af357d32192f012804260a1d78190a170a150a1102de1701360203020106]⟩,⟨2,0x15d4e39fa4a7a15a7875c,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1350134012c040108013002]⟩,⟨2,0x5b979e2c0ae59d1d1690,0x101101211000,[.raw 2 0x375dd7f 12 0x1300201350134012c040108]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t802.length) := [(0x3d5c7b887cf3506ff362e,1,39),(0x3d63c25cee7cb53d9f1f0,3,38),(0x3c0f63b1c4802f8b9ea60,3,40),(0x10a4d0cd56ec132446d84,13,22),(0x14bb0a465ecef63838c4e0,13,35),(0x13379e3571d01a569e6ad0,13,52),(0x20bc0e33229a69fe0374cc,13,55),(0x8775fb2ba3779d84dd73c,13,57),(0x510f2242ee35ace280296,13,58),(0x36966b107cf11c89dcc9c,14,22),(0x1648cbe34d1ad8e68c87c,14,29),(0x2271f81f865eac12ff29a,16,44),(0x12a5993c7925aa75a4c576,17,47),(0x30bb834345ade0128560e,17,57),(0x69206ea91cb4cd03908ec,18,59),(0x3d71b7c85aa34fdd89ff8,19,47),(0x2c3014ac21d9c8b07932e,19,57),(0xb947524c39e1735877c,20,35),(0xeaf3323adc233611a928,21,29),(0x91252aa51d71c5c3c4434,21,52),(0x837b25c908a09cbfa25a6,21,57),(0x42a7b79c23c04f3419a6,22,39),(0x18c814b691f6377aa98c52,22,47),(0x6cb660a73099b69fb3d80,22,54),(0x17a9c3b847686a127ff08,24,35),(0x58050c7a90998eaf7a110,25,25),(0x993bfb8c1aff0586003a4,25,29),(0xfd1cbf5bcdb4138bef50,25,39),(0x16f0343897b49f45ba6cc,25,57),(0xd4e69edc87c9fb447828,26,29),(0x256f09ca32390633d8f8,26,39),(0x39f8016db75a70774a084,26,47),(0x44ae1887a7f9b11ba7e08,26,52),(0xb02a1f19f6cfc6a18c900,26,55),(0x163e899bf25d1c5fd7f92a,26,57),(0x1ce5f96d887a30a19c9ec2,26,59),(0x4bd0236ca8183e2e20430,27,29),(0x44abe3afc42b0160d4c04,28,29),(0x6f395cd6300989a4dbf22,28,54),(0x4340006679b19b8a53b98,29,32),(0x36742de7792494c139a40,29,33),(0x135663a4676feb5955c20,29,38),(0xc8dfa75be5a45f1db1de,29,41),(0x1b4219462bc639e4e72c,29,42),(0x91c75fc38447f3be178e,29,53),(0x27184cc145174cc3c59ae,30,56),(0x35f82d0ea5a229817beec,31,31),(0xe5bb907682e226ea9e66,31,39),(0x5c931137d3f3853945d80,31,52),(0x74e4909c1bd226fa50baa,31,58),(0x1c348e28c339b8bb71f12e,32,44),(0x128ef0a15c9887dedb702a,32,50),(0x13bc6c845ed238c54e365e,33,52),(0x9b892711b4f5a7d63fca6,33,55),(0x165d44575247dd4a383472,33,57),(0x2c918d11aee20373eff10,35,38),(0x33980d83055e2728300f2,35,39),(0x17ebdb0769c10a2e89172,35,41),(0x2b5ea464a4923213d8a86,38,52),(0x2bebef5f7b4961bbf224a,38,55),(0x167f305d9ec841756fb8a,38,56),(0x99835b899166e1a35b7,38,59),(0x19899fc6fc8d3f2c15f1e,39,46),(0x3755a200e5966d0a9066e,39,51),(0xccd8d0f264a700b1b451,39,56),(0x54ad29e0a2381dcdf7d6,39,59),(0x1461e5b09e92172e9c419,40,59),(0x4e1f3a37b8d604da2bbe5,41,59),(0x1a2736a54394ad01289c1,42,47),(0x1e6eb388d2f355d589f52,42,56),(0x2a249d22f075919d0ef3f,51,54),(0x4bf5d9924f80329845c02,57,57)]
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
theorem conclusion : AffineWireTree.Solves t802 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N802

namespace W113Vega13.C00.N803
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t803
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t803.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x2aed1c612ef512f58d10,0x1001100111002,[.raw 2 0x1f5f57f 8 0x132020135020104]⟩,⟨2,0xa5c51d3e4c2e6c7ebdc,0x1001200111001,[.raw 2 0x1f7f57d 10 0x1320201360206020106]⟩,⟨2,0x76c22ac0fa7f16060fcc,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x13102013602060203020108]⟩,⟨2,0x13804f64622a5a0b64e4,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c02143a053805350530052e14230a1f081d041a080d1e15]⟩,⟨2,0x12c664b91220bce2c85a,0x1201100110000,[.raw 2 0x1f5f5ff 31 0x373a1e391e3714360a331932052f142b01270e1d0813501701350203020106]⟩,⟨2,0x7b38e03906dbe894208a,0x1001010120000,[.raw 2 0x1f777ff 20 0x13a02012a01290128012701265a21141a01af0f]⟩,⟨2,0x49358d3c7cc1ae707b2,0x110101201110,[.raw 2 0x35ddf57 10 0x1380224022306013102]⟩,⟨2,0x82197835315e93f5bb0,0x1002010110000,[.raw 2 0x1ff75ff 8 0x13a020138020004]⟩,⟨2,0x688cec564de1f835aa6,0x1001201110001,[.raw 2 0x1f7d5fd 29 0x5380537053505340f320a2f041d041902171406191501360203020106]⟩,⟨2,0x1f72853debf0bb3e85fe,0x1000200110100,[.raw 2 0x1fff5df 31 0x12f02233a143919381934143305320127221f141d0a19061702123c034b1b]⟩,⟨2,0x338ea5c8cdc71cd944fa,0x1001010120010,[.raw 2 0x1f777f7 37 0x13a02010432393238048d3502de321930192e7d2c02280d2602ca21141d0a181417079d1b]⟩,⟨2,0x17ae76efc73401d14128,0x1001021110001,[.raw 2 0x1f7d5fd 33 0xa3a053932350a341932052e052c0126021d241908170611691901360203020106]⟩,⟨2,0x15dc0050acb0a8951a62,0x1000100210100,[.raw 2 0x1fdfddf 31 0x12f02193a193905381e3405332d3001276e23281f0c1d0c1908161403501b]⟩,⟨2,0x322b058ed6d6fb84a2ac,0x110121000111,[.raw 2 0x35ddfd5 22 0x3736032a1e211e1f081b1e19080f01960f013a020304]⟩,⟨2,0x219c32f7232d15f593d8,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013a02]⟩,⟨2,0xe152245a18dd6e2ac1c,0x110101020101,[.raw 2 0x35ddfdd 39 0x8b33508b32f042a1128042603d62102ac1d01821c281a01821801820e0ea117013a0203020106]⟩,⟨2,0x14931ffb7b3c75da1246,0x110101021101,[.raw 2 0x35ddf5d 37 0x32393238048d3502de321930192e7d2c02280d2602ca21141d0a181417079d1b013a020104]⟩,⟨2,0x173d5bf9335df65995da,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1350134012c040108013002]⟩,⟨2,0x1aa562c3d3479f732512,0x101101211000,[.raw 2 0x375dd7f 12 0x1300201350134012c040108]⟩,⟨2,0x35ecf817c1fc427615a,0x112101001111,[.raw 2 0x35ddf55 8 0x138020004013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t803.length) := [(0x65a5384520827a7530c8,1,39),(0x23ece696d51bc2171786,3,38),(0x330c1351e13bd2c33be0,3,40),(0x3f58084d16c3f1ddb644,3,41),(0x322a862622c9c244359c,13,22),(0xca3bb7597896ba412cc,13,29),(0x8210206dba5a6828eb44,13,35),(0x113643dbbcc05cf67353c,13,52),(0xe58ca2681b3b21f2ae14,13,55),(0x1aa8c7764112a722e59c,13,57),(0x3aecd54cf20cd94f9030,14,29),(0x6aa0c091658ec652892,14,57),(0x85dfaf5faa03376959c,15,44),(0x3e237963cde7fe86225a,15,52),(0x1afd9df76b28401c8d16,15,55),(0x871b7b98bebca1999728,17,44),(0x236aa6bdfe7c18551f2e,17,57),(0x380e2e725216d6648338,19,44),(0x2442a27fde747637ec66,19,57),(0x676285f562b22f197308,20,35),(0x8842b072e1c80e2f8f90,20,46),(0x665d29e8444cded0a0bc,20,52),(0xacddf55fb26ffff7650,21,52),(0x585f51f8684ea12a477a,21,57),(0x9c03ce9eae13b994851c,22,47),(0x212374d9bfc31dc2915a,24,52),(0x84548aa1d5bcb43a65f0,24,58),(0x359cf472bb0a7d11eac8,25,25),(0x6394ad5fd5fcecee40ac,25,29),(0x3da67e964238e6d862a,25,39),(0x8249be09cde9a6b42ce,26,39),(0x6358e322b8fe67e14a02,26,47),(0xfcbce1703d1561dd224,26,52),(0xc4ad528314dd8b917ec,26,55),(0x1442dc29c8e77caafb066,26,57),(0x195c2d12131c5b6c16b9c,26,58),(0x1070ea08b58c7474979c,27,29),(0xca1f0fdefc641488e6c,27,56),(0x27c74425f3ce3266e188,28,29),(0x1f4d632a613dadc7c202,28,47),(0xe941f6a727791056174,28,58),(0x19bda99718d0099bca94,29,30),(0x41bb476a198bd52a735c,29,32),(0x75c60cf1d737c24e3bc4,29,33),(0xb61fef64345fe763cb2,29,38),(0x3d5cfebf3c683e5286a,29,40),(0x6aa2aab623d90966baa,29,41),(0x12af28fae5b96363cf8,30,56),(0x63df89ede56b8a3c27a,31,39),(0x8ac8fdfd1c6af4faeebe,31,52),(0xd80fe7749fd51670529a,32,44),(0xa48f43782bef290a9fcc,32,50),(0x18ab34e14bbe35b81050,32,56),(0x5b15648b51f29e44961e,33,52),(0x150cdb36a7e1d2bdd816a,33,55),(0x183e998b03a9caf87765a,33,57),(0x31945f51b05f3917b3f2,35,38),(0x61bd373165dc495e65b,38,44),(0x1911d8fa32509e48e55d,38,52),(0x1fbe93c96a2b9ad0a3a7,38,55),(0x1b9193d4e47aac23e986,38,56),(0x1ddfcfa372420e2ffb51,39,51),(0x4306d652b42308bc4d3,39,53),(0x25f8e6ed07579f4cc66,40,44),(0xba7b13f502f83f48eda,40,58),(0x1257c30b5d05a267dfa8,41,55),(0x2d126348d5aa93a3bfed,41,58),(0x86f8098b1d7f169049f,42,47),(0x40222509b9bf668f4b0,42,55),(0x146ddf85039edca35966,42,56),(0x66990c0a5f690a926321,51,54),(0x4f4517cace64115f02a2,57,57)]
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
theorem conclusion : AffineWireTree.Solves t803 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N803

namespace W113Vega13.C00.N808
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t808
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t808.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xa9c67e771bb794cbb8e4,0x100100210100,[.raw 2 0x37dfddf 23 0x13b0136012f012b02230201020d013402060203020108]⟩,⟨2,0x8c371b9b6434a372a34de,0x1000200111100,[.raw 2 0x1fff55f 26 0x12c02323c193b4b3a4b3402280327281f1e1d0a1b1e0d01c815]⟩,⟨2,0x1b5e04c911d8d45ec0ee,0x1000100210100,[.raw 2 0x1fdfddf 32 0x12f0205352d3432332330022701b423201f281d14191016100d01d203018719]⟩,⟨2,0x2ad0a9a64c5a8058f8e2e,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c02053c0f3a0a360f3505300a2e1423081d021a0419100d3c032819]⟩,⟨2,0x2ee3d145acd92b1d2a5e2,0x1000100110200,[.raw 2 0x1fdf5ff 23 0x12f020f3a0f350a230220061d021a080e020d64031e13]⟩,⟨2,0x2b417dc9b6b8e62580500,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c020f3a0f350a230220061d021a080e020d28031e13]⟩,⟨2,0x407e7812a50b7e462c84e,0x110101200110,[.raw 2 0x35ddfd7 25 0x143c05390f360f2f052e01272823061d061519130131020304]⟩,⟨2,0x304b5505253d735f9ab36,0x101101211000,[.raw 2 0x375dd7f 12 0x1300201350134012c040108]⟩,⟨2,0x18fe5749918d8050a9cfc,0x110101001112,[.raw 2 0x35ddf57 6 0x13902013102]⟩,⟨2,0x13e6a1baa41ec4372c352,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1350134012c040108013002]⟩,⟨2,0x15b65489f364ce71f3de4,0x1010210100100,[.raw 2 0x1df77df 16 0x1360134012c020602010a013c020904]⟩,⟨2,0x615f77e2aaf12d9cfd9e,0x1010210101100,[.raw 2 0x1df775f 18 0x1360134012c0206020302010c013b020104]⟩,⟨2,0x281cbcab5872ee16949e,0x1010010101112,[.raw 2 0x1df7757 14 0x1350134012c020304010a013b02]⟩,⟨2,0x819b86faedf4f11077dc,0x1011210100100,[.raw 2 0x1d777df 21 0x53b05361934192f0126081b02150c143711013c02]⟩,⟨2,0x4c5cea32e08d22b37a77e,0x1001010110002,[.raw 2 0x1f775ff 6 0x13102013902]⟩,⟨2,0x270bd99849f089ff32330,0x1001010211001,[.raw 2 0x1f77d7d 25 0x131020304143c05390f360f2f052e01272823061d06151913]⟩,⟨2,0x11c4fab6d1f52685e4a70,0x1010010200101,[.raw 2 0x1df7fdd 14 0x1350134012c0201080130020104]⟩,⟨2,0xae24a05a5f80acbc264,0x110011001211,[.raw 2 0x35f5f75 12 0x1350203020106012f020904]⟩,⟨2,0xe0f30b206f3d4677d6,0x110011001112,[.raw 2 0x35f5f57 19 0x1350203020106013b01340132012f0201020b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t808.length) := [(0x1f0afc7e06e61ab9d8b98,3,40),(0x2ce1c52572a380a7e8986,3,41),(0x409630d06a47b72b8d18c,3,42),(0x1bdab944e573cab82fe06,9,39),(0x295855c25fcbad04b9c78,13,29),(0x16cb2992436f53b95c0c1c,13,35),(0x9f5c399338ecce651e74,13,39),(0x15c207f222bb6640b0c538,13,47),(0x67681cac0aa4daf0aefc,14,14),(0x82382a9624235c969a460,14,22),(0x130fe69296e9caaeace50,14,39),(0x3a83c7029d3e6326416d0,14,55),(0x6e18ca134ea065a241d4c,17,47),(0xeeee99053e6fdab2d7d68,19,35),(0x49c39a706d43926ce70b4,20,35),(0xad4cf4e90f69dc4047a7c,20,46),(0x786d378209b6367c8eb18,20,53),(0x50fb488108e7ecec58f7c,21,60),(0x341e97bf5784160ba6e18,22,29),(0x62433a10dc0e20a99cda2,23,46),(0x309be9ad674245899fd22,23,53),(0x17836dac9da09e8d154c34,24,35),(0x16993ef1f03530ff894b6,24,39),(0x20565cb0b9ca2d910aef08,24,52),(0x27e01084266ed4871edce,24,59),(0x1538cfcee376f299771c8,25,25),(0x905895b0af57e40d81efc,25,29),(0x15554fac0650ec38e8e5e,25,39),(0x4cc944ad61d9d127ad700,25,48),(0x1b3742f767c1cab25a15b2,25,52),(0x34e457e5f8af469f9512,25,55),(0xb1f82281e32f2bfac3d8e,25,56),(0xa024d4f1229fc7ca9aada,25,59),(0x6a63b2def9eb948750404,25,60),(0x215c34aeca3306654b7cbe,26,44),(0x15890e466f36e4e00fb6b8,26,52),(0x1289271d7822745374e36a,26,60),(0xaf0c7ebe3de7f1d14a4a2,28,54),(0x750e29b95e3febc5d748c,29,29),(0x5fa506021f9e5c761e288,29,30),(0x1f9c7f4c0d4ac03fecbb0,29,31),(0x90d158c731a62f57ea0,29,40),(0x9c2136624c7f0c8a40660,29,46),(0x846411d0e3748dd376208,29,52),(0x49065f4936b19226a701a,29,53),(0x4d740b0d64d83217a69b8,30,60),(0x5f514f1c83b88d87dac1a,31,53),(0x29e6ed0d43d9cdbff9c1c,31,54),(0xb5ad68e4071b2f8d21a90,31,58),(0xa5bc51f92393bc7a6154e,31,60),(0x1a2f5c352bd5eee4d0be2,32,39),(0xd9b8906e0c17c4bbdf4f0,32,47),(0x2cc4a4c426ed70f8a5a32,32,52),(0x23a45caa51838faa68f82,32,56),(0x220b333060af0cace16fa,35,39),(0x2069fec2d88cf97b3c7dc,35,41),(0x632fd3c3bc46d3a5a275,38,47),(0x3d55433cc5efee308a1ab,38,60),(0x8fb4d5bfc8bdf642b1c3,39,46),(0xba4e963080a9e0634b3f,39,53),(0xd43d4e6fa5d767171ce5,39,58),(0xb2e460c02fc61f86788d,40,46),(0xb612dce015649b5424be,40,54),(0x1510cb11bd4f07ecaa42b,42,54),(0x171ef9a8f732f0e882a330,46,52),(0x51e733ed947f37fd0ef0d,46,60),(0x150963bc46458687b7abba,47,47),(0x47dc0cbad9936b81ba08c,48,48),(0x7cfa3f7ea3da608628736,48,59),(0x38a069aec9022ab6914d9c,52,53),(0x55c6a02d2605efca16295,52,58),(0x1579e877f36f6b973728f0,58,58),(0x1eb86fb3836be0bc0b67d9,59,59)]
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
theorem conclusion : AffineWireTree.Solves t808 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N808

namespace W113Vega13.C00.N810
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t810
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t810.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x7d9bf0879282407b4428f4,0x1000100110200,[.raw 2 0x1fdf5ff 26 0x12f02053d143a2d3501271423121d0c1a0a0e020d01be034115]⟩,⟨2,0x30792f4404b561e13c612,0x110101020100,[.raw 2 0x35ddfdf 10 0x13d0201310203020106]⟩,⟨2,0x3dfc44e84b91d2f2b20f0c,0x110101020110,[.raw 2 0x35ddfd7 10 0x13d0201040131020304]⟩,⟨2,0xba10b62b706434147646a6,0x110101021100,[.raw 2 0x35ddf5f 10 0x13d0203040131020104]⟩,⟨2,0x6d71f9a5dfd50ff76e8a6c,0x1000200111100,[.raw 2 0x1fff55f 32 0x12c02233b323a143841341e330f320427341f341d06190617200d280301c31b]⟩,⟨2,0x3cfd5f543bbcc448e04910,0x1000100210100,[.raw 2 0x1fdfddf 32 0x12f0205352d3432332330022701b423201f281d14191016100d01d203018719]⟩,⟨2,0x4ff151fe997310f4bade9a,0x1010210100100,[.raw 2 0x1df77df 12 0x13c022404013b0203020106]⟩,⟨2,0x183e9255dcdd00223a5532,0x1010210101100,[.raw 2 0x1df775f 12 0x13c0224020306013b020104]⟩,⟨2,0x208734e2570f0c93dbf5b4,0x1010010100102,[.raw 2 0x1df77df 14 0x13c0139013806013b0203020106]⟩,⟨2,0x50dadeb03f5f6595c7abb0,0x1010010100112,[.raw 2 0x1df77d7 14 0x13c01390138020108013b020304]⟩,⟨2,0x9528df95a9d2187a31064,0x1010010101112,[.raw 2 0x1df7757 14 0x13c01390138020302010a013b02]⟩,⟨2,0x798feaeb9374c4ed97da3e,0x1001010110002,[.raw 2 0x1f775ff 6 0x13102013902]⟩,⟨2,0x42891e53badc6269e26f8a,0x101101211000,[.raw 2 0x375dd7f 12 0x13002013c01390138020108]⟩,⟨2,0x63844bd44872b4c75573a2,0x1001010121001,[.raw 2 0x1f7777d 10 0x131020304013d020104]⟩,⟨2,0x18622ff53c270d7f16ca8,0x1010010200111,[.raw 2 0x1df7fd5 12 0x13c01390138020108013002]⟩,⟨2,0x81b2bbef414a29c85b452,0x1001020111001,[.raw 2 0x1f7f57d 12 0x13102030401360206020106]⟩,⟨2,0x203158b0cc5e29fe0aace6,0x102101010001,[.raw 2 0x37dddfd 10 0x13b02013c0203020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t810.length) := [(0x4db8333de5b0f3a7fb1e9c,1,19),(0x1457ff5095136cfb7aa426c,1,26),(0x477f2b93d262a8d3426206,3,38),(0x7054c2df40c5464f482f1c,3,40),(0x13c592f9c00de094005893c,3,41),(0x7adba41c2c9cd808bfe4e,6,39),(0xf8654f49d3a75d83621c24,13,35),(0x1e8a60eeb1166ae6ff4294e,13,55),(0x839b7d9d2142966b2052ac,14,22),(0x6f65f893f33bcd57fb9680,14,29),(0xff593a34b056dadb708098,14,44),(0x45029616ced0b917804c56,14,55),(0x60bde09159ad74150c9a6,16,44),(0x1ce689702578326f6da08a,17,39),(0xbaacd2e6e99a0e5286ed3a,17,55),(0x1d878cd74f2b5f9d9a75ef2,17,56),(0x24eb17157a5d5a2fb30a22,18,59),(0xc4fafc8c80a3696a60cd0e,19,43),(0x1f4fee7be6ecbb5270b83a,19,59),(0x35c9e1a37ec77af25365c,21,39),(0x5839914bf3bb22f1a1f8c4,23,35),(0x3228a6af0f7868ba21c608,23,58),(0x1c130a63d348dbf02e36494,24,35),(0x712f0fe130a74c68dc62a2,24,52),(0x579370fe623a1bec9c9c18,24,56),(0x26eed150c3d0108c3404528,25,29),(0xdf6aeb2d36f762c7cf650,25,31),(0x3cd5a967a1d569bf51918c,25,39),(0x7bfcb065098b9435b76b9a,25,48),(0x2579529214e0be4339d99c8,25,52),(0x120183603b64d50d50bc484,25,55),(0x6ae0f751c4bc58813c480d6,25,56),(0xac29d2200ba271928202e2,25,59),(0x9714018727de489f6cf30,26,39),(0x7ad1bbcddeb1803a06d2d8,26,44),(0xee275258940b3d78cfe08e,26,55),(0x911605746e0e23036baf1c,28,59),(0x3ab683432b173e9a53c94c,29,29),(0x1da15862ced155b4d042a64,29,48),(0x302a6b99df01915690d328,29,53),(0x78d2be682fd85889526bcc,29,58),(0x30d3c6fa366f7d045ea24c2,29,61),(0x344e9ac6fcbfe2ddce8fea,31,53),(0xe0ad8b6f4f77bccb8bdf2a,31,58),(0x177294cc1456824c8c2330,32,39),(0x20c6fc5ace8337fcf211b04,32,47),(0xda421fba12e18e68aa2e04,32,54),(0x788772d2ba4684b80e58e,33,39),(0x443308e869e4ae828292f8,35,39),(0xc3f3920eb0e47dc2e85f34,36,53),(0x12968c93c1c249b78f4992,38,56),(0xb9bd966aad73936b772,39,39),(0x23822a78fe28a6eb4f05b8,39,53),(0x34300a5411f9aea1e1feab,39,58),(0x1dded7565b7680fcacfeee,39,61),(0x2fadde285d7f3824de4325,40,54),(0x41d45c4294724c2737404,41,54),(0x4458728e259f059adbc5d4,42,54),(0x284b95d74657ace975b93e5,43,56),(0x438acce0ab992521b93578,46,46),(0x1099df65cfe2dd20a7b76be,46,61),(0x16efb7710bd59404a0d3d30,47,47),(0x3522e4c2323c376cbf8e1e,48,48),(0xab960f25844b2d60eb30a1,48,56),(0x15be226b9c0ba04009cc144,50,58),(0x1982e73ccb08d78acbbe016,51,56),(0x2842f3858913b9f4f917dcb,52,53),(0x8062bc3a8d68dc9a49905c,52,54),(0x1e63c268c3f7f8d7c6d6d1c,52,58),(0x2c2bf0156b21ff248367c,52,60),(0x328ec0384c41408402e812b,52,61),(0x16cab060aa0465e2f04f6ee,53,57),(0x2c31e6ed9e234fc346c94e9,57,61),(0xbdd0f1796abbd855c1df97,58,58)]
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
theorem conclusion : AffineWireTree.Solves t810 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N810

namespace W113Vega13.C00.N811
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t811
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t811.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xb4cf46ed8c742718448a24,0x1000200111100,[.raw 2 0x1fff55f 28 0x12c02643d193a4b36012905280427321f501d321b1e190a0d02de17]⟩,⟨2,0x106a3c799db33ef0abed330,0x1000100210100,[.raw 2 0x1fdfddf 25 0x12f020f3d0a350a300a23061e041d021c0416040d0a031915]⟩,⟨2,0x61af0cf0ee495b80012e18,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c020a3a0f360a350530052e14230221081d021a06190c0d3c032319]⟩,⟨2,0x1303631c016b15b7ef3e4a4,0x110101010102,[.raw 2 0x35ddddf 35 0x8b33508b32f042a1128042603d62102ac1d01821c281a01821801820e0ea117013d02]⟩,⟨2,0x7ec40cc2f9bca67eb4dc30,0x110101210100,[.raw 2 0x35ddddf 28 0x733a733501e62f0c291e2302aa202e1d221a500e060d059415013d02]⟩,⟨2,0x133a512814844698f2b3188,0x1001010110002,[.raw 2 0x1f775ff 6 0x13102013902]⟩,⟨2,0x713868103eb95b02156b94,0x1000210100100,[.raw 2 0x1ff77df 23 0x13d0136012f020608012801270a21181d0a1a46033c0d]⟩,⟨2,0x1c0ed0e504b044b06dcddc8,0x1000210101100,[.raw 2 0x1ff775f 28 0x13d0136012c020608012a01290128012701261421461d141a01af11]⟩,⟨2,0xf28d23fd53fafa7ee635c,0x1001010201011,[.raw 2 0x1f77f75 28 0x13d02733a733501e62f0c291e2302aa202e1d221a500e060d059415]⟩,⟨2,0x1105f0273d886195c388258,0x1001010101012,[.raw 2 0x1f77777 35 0x13d0208b33508b32f042a1128042603d62102ac1d01821c281a01821801820e0ea117]⟩,⟨2,0xbf6a02eb1682e3c77d3154,0x1000010101112,[.raw 2 0x1ff7757 29 0x13d0135012c020108053c193b0535142e052c01280e1d080e0a033713]⟩,⟨2,0x1109bfa298371d914db980,0x1012010100110,[.raw 2 0x1df77d7 10 0x13c020104013b020304]⟩,⟨2,0x2ed07cebebead03b094724,0x111021010011,[.raw 2 0x357ddf5 35 0xa3a0f360a350530052e14230221081d021a06190c0d3c032319013d0136012c020608]⟩,⟨2,0x31e251ed49c41d14fe9038,0x1011010200011,[.raw 2 0x1d77ff5 10 0x134020104012b020604]⟩,⟨2,0xfd2cf49bbdd45a8c511ec,0x1011010200001,[.raw 2 0x1d77ffd 10 0x13402012b0206020106]⟩,⟨2,0x13ecca45b9ef33ab348da0,0x1010010200111,[.raw 2 0x1df7fd5 12 0x13c01390138020108013002]⟩,⟨2,0x4b0ad9c20771b3bcdf018,0x110021001111,[.raw 2 0x35fdf55 35 0x13502030201060a3d0a3c053b143819360530192c01270e1d0a190618020d2803231b]⟩,⟨2,0x25d2ba96e780d9cfc73188,0x110011000112,[.raw 2 0x35f5fd7 8 0x135020104013202]⟩,⟨2,0x62e0ee9b773549dbb07ea4,0x110011001211,[.raw 2 0x35f5f75 12 0x1350203020106012f020904]⟩,⟨2,0x47206a94ceb334ec5dc5dc,0x1101201010001,[.raw 2 0x177ddfd 16 0x13b020c04013d0136012e020602010a]⟩,⟨2,0x60c8c33679748329c8114,0x102101011001,[.raw 2 0x37ddd7d 10 0x13b020304013c020104]⟩,⟨2,0x218b5fb51130e5999c33d0,0x111011020011,[.raw 2 0x3575ff5 29 0xa3a0f360a350530052e14230221081d021a06190c0d3c032319012c02]⟩,⟨2,0x48f170c9d19fa01b5d2cac,0x111011200011,[.raw 2 0x3575ff5 36 0x4f13d02933a04a6350e290b270af823018c1e01dc1d018c1c3c1b018c0d0aad17012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t811.length) := [(0xb5310bb9c071d2f6408ec0,3,39),(0x17ac36fe5761a16d9f87d24,3,40),(0xd338352db261924914e728,3,41),(0x1df1fc4a162eecd0006df8,13,32),(0x3190f6f350891208985da50,13,35),(0xc7a9f4a56d5408e9d5d44,13,39),(0x9394bddd87e812eaaaed54,13,43),(0x20c05b60c70c5265f18c338,13,55),(0x104e26f61cf5b308ea64f58,14,14),(0x1c5bbb1100687efeb708e8,14,16),(0xf4cee2e3c912f338505568,14,33),(0x10244ac96d002c20a39a330,14,55),(0xa2dc016b4f4d8e6dcd5828,15,44),(0x1e3ebd0105f468fd0e8564,15,54),(0x5c8378f243eb85f478d990,16,26),(0x440c96a31c00b1adeb4348,17,17),(0x1e3ebd0105f468fd0e8564,17,43),(0xa604d36179d7ebc0b9ef8c,17,47),(0x1573adf04f0e4c7b0916620,17,55),(0x2a20d570066e2f2411c5314,20,53),(0x451103bea844deafbc092,21,39),(0x895ca4e5d6664f4f174ed0,21,61),(0x16beb8535c88b830bc2d56,22,39),(0xb40569d6437c91c1863eb0,23,29),(0x215ce53b1705dd9887758,23,39),(0x22602b9260daa334419a4a4,23,54),(0x95b1b2342907bffbc8e280,24,35),(0xcfe7fe753648b74f9e0c80,25,25),(0xbf98206408795432e2aa10,25,29),(0x370cb0e6407a1a9757ebde,25,39),(0x4dc34405701031159fbef8,25,40),(0x3845d40c227be644f0970,25,41),(0x828cd20a5c38ead8678cb8,25,61),(0x28c786f5c7adbc5ed66fa58,26,55),(0x6544af8a3a99e6af1ce3980,26,61),(0xc9ff8ee461b0187c66fcb8,27,29),(0x1cfae7e6735396b21de62,28,39),(0x311e7aa82d642cdffeb22f0,29,29),(0x1f02bf04c4b91412a70b64,29,38),(0x7c09fd2f9cf371cb33a32,29,39),(0xafefc25c4fb1e9a9e6979c,29,48),(0xb82af27b9cabe7f866bf8c,29,58),(0x18fa9821c60ac5eee861eb4,29,59),(0xda7a118808ed5067748398,30,54),(0x52dd12c40bb7cf0ad03880,31,31),(0x10c4fc67e3b92ce8dd5a40,31,39),(0x4265904e62deba4d9f7096,32,39),(0x383a0637fc2bb9256eece58,32,59),(0x14859010f2b1fff2008f8f0,33,53),(0x192e3d1db3352f254b8f064,33,54),(0x2dbe90db7c2d0375751d5c,35,38),(0x7c67fc4deec5f9375d8cd4,35,40),(0xb2d379fcc9b745b37d10a0,35,41),(0x20bfeec068a0b070d91a1,38,39),(0xb94eba3f994bffc01f8edc,38,44),(0x7cc30137a63141d9a4acc,38,48),(0x7d17f123e4b61f6e5df8fe,38,54),(0xd165676cbffb06d176499c,38,61),(0x4742c3aa996a75fb4e61,39,39),(0x22389e9b4bf2b08b8fa548,39,46),(0x32fcc2f617f6cb4934e3e,40,46),(0x567bf4c30a5b93cd0c2dd4,40,53),(0xaa6458a7132b1d3a6c134,40,54),(0x50fc072a06d76ade924d2,40,58),(0x2ba3b28e35368287db017a,41,44),(0x1af32a3c16a6763e8df244,41,54),(0x75b0d681aa6383cf2f4a7e,42,54),(0x3b51a80bb5b2815bd7ce7e,42,60),(0x325fd8a9bf0e506199a0adc,58,58)]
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
theorem conclusion : AffineWireTree.Solves t811 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N811

namespace W113Vega13.C00.N812
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t812
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t812.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x285adb77d2f888300,0x1000100110200,[.raw 2 0x1fdf5ff 21 0x12f02053b053a0a350530041d021a040e28030f11]⟩,⟨2,0x162864a3ac95c8ed0,0x1000100111200,[.raw 2 0x1fdf57f 21 0x12c02053b053a0a350530041d021a040e0a030f11]⟩,⟨2,0x5cc359cebf92157e0,0x1000100120100,[.raw 2 0x1fdf7df 23 0x12f02053b053605350530041d021a0219020d1e030a13]⟩,⟨2,0x3d0551e082609950,0x1000200111100,[.raw 2 0x1fff55f 31 0x12c02053a0f360f340f330a3201270c1f141d0a190217040e040d1e03371b]⟩,⟨2,0x6bdff240d9d40fce0,0x110101001112,[.raw 2 0x35ddf57 6 0x13902013102]⟩,⟨2,0x4ad6d0cc3afb9072a,0x1020010101110,[.raw 2 0x1ff7757 27 0x13b02053614350f3405300f2c141d021802170411020d1e032817]⟩,⟨2,0x3dd922688b4195cf0,0x1010010200111,[.raw 2 0x1df7fd5 33 0x2f73b463a733902f7384635018c2f092a46233021541d5e162a0e04e219013002]⟩,⟨2,0x1db5b45b31e27ec0,0x101101211000,[.raw 2 0x375dd7f 33 0x1300202f73b463a733902f7384635018c2f092a46233021541d5e162a0e04e219]⟩,⟨2,0x22947552384b90630,0x1001010110002,[.raw 2 0x1f775ff 6 0x13102013902]⟩,⟨2,0x7bb848b99b787b36,0x1010010201110,[.raw 2 0x1df7f57 23 0x13b020a3a05370a3505310a2b061d041c041906121e13]⟩,⟨2,0x14b932ef497182570,0x1010010200101,[.raw 2 0x1df7fdd 33 0x5f3b5f38233701be3501c83401be2f012a012826210e1f3e16039f170130020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t812.length) := [(0xd71db76a287fc13e0,1,13),(0x470ac2df0a3324e880,1,14),(0xe5d27cef65887d6a0,1,16),(0xc211cc6f2371859e0,3,30),(0x178cd403629fd8a360,3,31),(0x69ed624965c48ce30,3,40),(0x38f088f9d98e63550,3,41),(0x2e99a30f637734700,3,42),(0x14d88b4c407175a460,13,35),(0x2789283756533bab0,13,43),(0x329a9e74b5d88f750,13,54),(0x31a4a224406567100,13,56),(0x2338d75e321b33420,14,22),(0x304d0119d53cc3560,14,52),(0xa750dcdae53bcb590,14,55),(0x88336b18f9da15040,14,59),(0x55d2386fea06c9b60,19,54),(0x126915d83cc2792116,20,59),(0x2edd5d4d481a94680,21,29),(0x75c45ad8a0e2e8c38,22,59),(0x2048f22b6c30a3bc0,23,29),(0x418c3d7494bed88b0,23,58),(0x280f3a04cf60a4c90,23,59),(0x1f2b18b39effb7b80,24,29),(0x9b36065d2ccd36e0,24,35),(0x39afd077b9f2efaa0,24,55),(0x13d90c302258278960,25,29),(0x2253e45f9b4026310,25,39),(0x43c8869d8951eb860,25,44),(0x4fc38c22c7fbff70,25,52),(0x82ddab36e5e72e760,25,55),(0x31eee2882fa2bba550,25,56),(0x1b4266b9476246d80,26,52),(0x804fb96ec0946ccd0,26,55),(0x43b011f819fc29770,26,56),(0x7e785f97f6a07de80,27,54),(0x8c2b7235348befd70,28,54),(0x5be6c1a1bab96fb40,29,29),(0x84d8433b5bc239be0,29,31),(0xba57b4db0ed8e6080,29,46),(0x5360f842c0940f8e0,29,47),(0x617397f250492f3c0,29,53),(0x96c91903da3c99aa0,30,44),(0xf8491eb6c5eb3d40,30,54),(0x2233dd4ad6c9e5ba0,31,54),(0xa19b3dbb4cbe7cd8,31,59),(0xf0a80254e06b3f200,33,44),(0x13e58e266116c4020,33,54),(0x37ad5908f5fd04440,33,55),(0x11049be9b02acd940,33,56),(0xe4bc4cbcc7a443bae,33,59),(0xc9c18fc0bf27d1c0,35,39),(0x126759a224f59bfb60,35,50),(0x4d3d5b3da795509690,35,56),(0x67ad23cfcf241dc2b0,36,53),(0x143cf959400460cd8,39,43),(0x1f5a2cb8c7a365698,39,47),(0x28b4236ffac448150,39,48),(0x317ab5627d62a2b40,39,53),(0xcae021071ea79e68,39,58),(0x12a2e7d3b1bddad88,41,54),(0x42337a79820dbd70,41,59),(0x6d76c776a928302d,42,59),(0x389adb8cdb24aaa88,43,44),(0x1f6127f4e8e72bb520,43,47),(0x51e44c500a1ba0440,43,56),(0x7a1c0de3c3314ac28,44,55),(0x34d650a915014e92e,44,59),(0x15d48df31d39655f10,46,56),(0x15bdcd39329c624d70,46,58),(0x15a3f3793b0113e18,47,47),(0xfcbe47720f7463ba7,47,59),(0x792ccb9b12938e0f0,48,48),(0x23a2b14bb3fb0ad44,50,59),(0x23beb74a0c5cb67758,52,53),(0x3ac00781255e82fa8,52,58),(0xc74078c3d1f84bb18,53,57),(0x83e45e71d8743ce8,53,58),(0x128509232189479370,57,58),(0x2eb827512453931d0,58,58)]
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
theorem conclusion : AffineWireTree.Solves t812 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N812

namespace W113Vega13.C00.N814
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t814
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t814.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x7074f5c5f18a8b0203026e0,0x110101001112,[.raw 2 0x35ddf57 6 0x13902013102]⟩,⟨2,0x98cc82ae92c531ff1ad7336,0x110101020100,[.raw 2 0x35ddfdf 16 0x13b0135012f02090801310203020106]⟩,⟨2,0x9689a5c9831f3760333198c,0x101101211000,[.raw 2 0x375dd7f 31 0x130021e3b23394b380a3728361e2f1e23041d1e1612150210060e50016e1b]⟩,⟨2,0x68b614da3e6455ed75d0d04,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350209020106]⟩,⟨2,0x17a3c7336338be12eee5ae0,0x1000200111100,[.raw 2 0x1fff55f 27 0x12c020a360534053305320f2d0127041f0e1d0c19020e14032317]⟩,⟨2,0xce7c4e8efd5c943be106f2,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12f02013502090203020108]⟩,⟨2,0x19d51b565f65b031cfaa72c,0x1000200110100,[.raw 2 0x1fff5df 27 0x12f020a360534053305320f2d0127041f0e1d0c19020e5a032317]⟩,⟨2,0x18c98e59a65df43f5cbffd2,0x110101021010,[.raw 2 0x35ddf77 30 0x13b020a3669357331462f012a01261c1d381a0e180e160415121101dc19]⟩,⟨2,0x3a70892c4ae93c30b2215bc,0x1000100210100,[.raw 2 0x1fdfddf 29 0x12f02283b283a2d3505345a33233002271423281d2419301632035f19]⟩,⟨2,0x3dcbeed83bb60ae01aa2a4,0x110011001211,[.raw 2 0x35f5f75 12 0x1350203020106012f020904]⟩,⟨2,0x5ecbc60e848b81c1c37826,0x110120000110,[.raw 2 0x35dffd7 23 0x136020104053a0535053004190218021702160a030f11]⟩,⟨2,0x148e94866ebbbb73243365e,0x110121000110,[.raw 2 0x35ddfd7 12 0x13602060201060131020304]⟩,⟨2,0x6ab8406e3d5395865d55a2e,0x1001010120101,[.raw 2 0x1f777dd 30 0xa3669357331462f012a01261c1d381a0e180e160415121101dc19013b02]⟩,⟨2,0x5bc0628364c67c9d6bd5c7a,0x1021010100101,[.raw 2 0x1f777dd 30 0xa3669357334462f012a01261c1d0e1a0e1838160415121101dc19013b02]⟩,⟨2,0x236f0f9690fc76581e3a6ee,0x1010010200111,[.raw 2 0x1df7fd5 31 0x1e3b23394b380a3728361e2f1e23041d1e1612150210060e50016e1b013002]⟩,⟨2,0x4ac7450d2dccf638a07c370,0x110120000100,[.raw 2 0x35dffdf 25 0x136020f3b0f3a05300127061f041c101a1219061702163c15]⟩,⟨2,0x857a1ec7fda71e2faa24d0,0x111011020011,[.raw 2 0x3575ff5 23 0x53b053605350530021d021a02190216020d0a13012c02]⟩,⟨2,0x6a3443024321b4417a0ea2,0x120110000100,[.raw 2 0x37d7fdf 21 0x13602053b053a0530052c021d0219041602150a11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t814.length) := [(0x59a151937c34b7b734f9b9e,2,39),(0x3d46ad08760d614f2be971c,3,41),(0x36d35606a0472c6d2845a6e,9,39),(0x21a15fcbf97155ce73a4b14,13,35),(0x21350e37f7bd0c8f6dc35be,13,43),(0x2203949e88c782b31b0f3c6,13,51),(0x5c999565504156779ed7d2c,13,55),(0xa2c17ef2aadd2d253070d56,13,58),(0x8c5b09d441293084ce78b50,14,22),(0x50d1d2070d657c65cb5b196,14,43),(0x9799946fcaf5a27d6ad0888,14,55),(0x989307d4db73d462686928e,16,44),(0x18683894d82d92c7ee96ea,16,58),(0xdea0b880702e08167bc7c4a,17,55),(0x7a9e87b47141cb2c4b1fb12,17,56),(0x9fc368c00f0bf48838a379e,18,48),(0x32de808c7ccaf6a5c70f036,19,58),(0x47be2db54b920565d30a97e,20,46),(0xaa5df507135c1ac30208f1c,21,29),(0x5afbfb8d94e2dec52fd828,21,39),(0x180d6395bb859145939279de,21,47),(0xab325cb1a17612915e5ccfa,21,52),(0x78f87d5cd69ab5d6ee4a848,22,22),(0x7fae3e00ce5927742e03f08,22,44),(0x67d74ff63a139036d2f3e28,22,47),(0x61f1ee8e9b3527b92bf92b0,23,48),(0xee34a6e0e9191a4115e39d6,23,52),(0xbd5caf692085177b079627c,23,53),(0x5de00e28b680bb09c8b6448,23,54),(0x31432a3fb9fe81dd7750c18,24,35),(0x75e726ff73f535acdbdbfc4,24,51),(0x6e1df65bcb2744ca2ea214e,24,52),(0x2691180de4b05ff6ff2ae2c,24,56),(0xc6f4d552db920de0967d27c,25,25),(0x95f42427b6d665dca5ebadc,25,29),(0x1548fa75ab55eb78d4ecfb4,25,39),(0x7e63e708098f4bd1e71bc96,25,48),(0xda72d92a88a1ae604e57264,25,52),(0xdf5636989d5e8b7a735712,26,39),(0x1f52b2239160e7576ee1dc0,26,51),(0xbd677ca09d09f7550967ad6,26,54),(0x58632a5f35f7b8e87dca03a,26,55),(0x233e2c4545c94dace0da6c74,26,56),(0x48de17851dbf610170578d2,26,58),(0x6ad60b020d059b53c47466,27,39),(0x2476e49a4e8b2cf294c5efc,28,29),(0x34bf55f665a401c2e2ba46e,28,59),(0xf4140df74ccf9fa3ea5ea,29,39),(0x91fb1fa0a14f052f1a2731c,29,53),(0x1528954fbb9c5c6deee1d74,31,31),(0xf55afa0ca6a904b4a62edcc,31,57),(0x1007b46c3ca65db222f3f3ca,32,47),(0x861b467e93befb6aab91b20,32,50),(0x175e6cdfd8031585fe62c14a,32,54),(0x136288530617028cd67dc1b0,32,59),(0xb7431a97fcd74a1c4aabdf6,33,44),(0x12bcd82d35e3789ff10df406,33,54),(0xa62527bbc0307517a977418,33,59),(0x532ec180b280705f699c4de,35,39),(0x185e20029eb42794601b64,38,52),(0xbc28d9deb9528f3c7401c9,38,54),(0xbd75e96150d94628ab04ed,38,55),(0x341048bfdfb9dd3347c15,39,39),(0x1416a726651fa70357f2953,39,46),(0x11263f52da79ebd82b225e9,39,48),(0x219803aade896981829f00a,39,53),(0xa523bdaa584db0c09c694d,39,57),(0x1ca3633ab6cd44dce5b6ba,40,54),(0x1b83c485511b25a726ae9c3,40,59),(0x56fd255a38ff33e50fb88ec,42,54),(0x23cc400b540f888e1235972,42,59),(0x5401e8a2f6dd789e9e6043,48,48),(0x5d4d3c0c6618cc953126197,50,53),(0x2abe84a7297307d715707f79,52,53)]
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
theorem conclusion : AffineWireTree.Solves t814 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N814

namespace W113Vega13.C00.N815
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t815
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t815.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x246a6707db7f3b555f1386,0x110101001112,[.raw 2 0x35ddf57 6 0x13902013102]⟩,⟨2,0x12950286eeb174939df7e6,0x110101010012,[.raw 2 0x35dddf7 21 0x53a0538052f021f021e061d0a010f0f013b020304]⟩,⟨2,0x125e8722a0174a8e30d2de,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12f02013502090203020108]⟩,⟨2,0x1b5e17dc3287ec58bcaf4,0x1000100120100,[.raw 2 0x1fdf7df 29 0x12f020f360a350530052e0a23061d021a0619060d0a095a0314011919]⟩,⟨2,0x11d981c648dd0c3fd81f72,0x1000200110100,[.raw 2 0x1fff5df 29 0x12f02053b0a360534053305320a2d0127061f0e1d0a19020d5a032319]⟩,⟨2,0x6821e19ca239a274b1c88,0x1000100210100,[.raw 2 0x1fdfddf 32 0x12f0205352d3432332330022701b423201f281d14191016100d01d203018719]⟩,⟨2,0x29d77c79bda79a334fcd4,0x201101111000,[.raw 2 0x3f5d57f 12 0x13002013b013a0136040108]⟩,⟨2,0x4baa1355a9299746257ec,0x1010010200111,[.raw 2 0x1df7fd5 31 0x193a32395f384136282f052e01272823061d1e161a1501be01019119013002]⟩,⟨2,0x9e3d1e68319a75b3e6a94,0x1210010000111,[.raw 2 0x1df7fd5 12 0x13b013a0136040108013002]⟩,⟨2,0xb0d25dce611bbf9c026b0,0x101101211000,[.raw 2 0x375dd7f 31 0x13002193a32395f384136282f052e01272823061d1e161a1501be01019119]⟩,⟨2,0x54535b36316c660f1e00e,0x1210010000101,[.raw 2 0x1df7fdd 14 0x13b013a01360201080130020104]⟩,⟨2,0x54d7bc3ae3025deaf41ea,0x1001010110002,[.raw 2 0x1f775ff 6 0x13102013902]⟩,⟨2,0x153299d39efa7facaf8e92,0x1001010100102,[.raw 2 0x1f777df 21 0x13b02053a05380a240221021e061d1e030a011411]⟩,⟨2,0xf792e12d5286a19988254,0x1001010101102,[.raw 2 0x1f7775f 21 0x13b020304053a0538052f021f021e061d0a010f0f]⟩,⟨2,0x1ee37384ad67df8d3da64,0x1001100111002,[.raw 2 0x1f5f57f 8 0x132020135020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t815.length) := [(0x9da0bfea3068d4fd89fa68,1,14),(0x142b7224088f73daa6271c,1,17),(0x61de596ffd94feb25eb58,1,24),(0x4127e2d6fe674e68c25dc8,1,26),(0x291ffa678cd925d8c11588,3,31),(0x1a00acbe4f80df97f8bc46,3,40),(0x6e8ee9033edf0baff65be,3,42),(0x68c8630cb9e252f1f32880,6,31),(0x52cc949db6256373f0efc,13,55),(0x2112c106427fffaf6390cc,13,56),(0x225184746fc5e89f8166c,14,39),(0xc653510d208f1357c85cc,14,55),(0xe7c41324191025668e240,14,56),(0x2be14f955e8e6d4f47f4fa,14,58),(0x87f01cfad2791f00dd194,14,59),(0xb0d7bdb4a526ab499936,17,39),(0x231a7dbab46fd0ed03578e,17,47),(0x79250bbfa7e29712f6de,17,56),(0x3212c182d6ee835302778e,19,58),(0x2a57ee26d817275aac4cc,21,39),(0x29b4d066be11e31ed50d9a,21,54),(0xab003ddedf19f95b9e6cc,22,22),(0x130d75d5f81e3017cab95c,23,29),(0xf178781627989d6ca5dd0,23,46),(0xfb6d5652e63fb8c288352,23,54),(0x2190dee831371a75d4936c,24,35),(0x2585a47ce527a620fdbf8e,24,55),(0xb649aee0f23d2e2b5604,24,58),(0x16f7dbeb2b6259113239f8,25,25),(0x444929ec96893c2676a70c,25,29),(0xe693fab38e2e83425038,25,39),(0x63aacc6b9167b9c9775994,25,52),(0x46bba06b62120bc9b71edc,25,55),(0x3695ae973f2f3ba633fb6e,25,56),(0x61c0089c9b6483b9ac0dd8,26,35),(0x60f7ee8c9e4946ab1baa4,26,39),(0xa82c22a218c57254d0f0,26,44),(0x3784e63d423185471a3f86,26,56),(0xa0b77e1c2d54d7f9b983e,26,58),(0x11c60b1159e9e151773d4a,26,59),(0x1b1fb2da050bbd5ad83f6,27,39),(0x1406b5c616b19b122059f2,27,54),(0x4ab76672312a008ce4b34,28,54),(0x19243ebb69160296f5991c,29,29),(0x4ccdaaea4fce9cecf7844,29,30),(0xa2343530abad897da26b0,29,32),(0x31cd44343ea93db394f70,29,39),(0xf6d3a5265bbb9dfa74e5a,29,46),(0x44290452f38bde6bc3145e,29,48),(0x2e8d9828b34fe686d569f6,29,52),(0x2965c7c62f5bfe6b21adce,29,53),(0x521cc95802ba3cd719dc8,31,31),(0x130d8120d0a361481fac5e,31,54),(0x8fa3294719c0e55043168,32,39),(0x38537a91209a0372463a8,32,50),(0x528fd00cc01cea932d73e,32,54),(0x2a688995106566e6876efe,32,56),(0x340e030f9d1746d5e8cf36,33,44),(0x2b36fe0245a5491aa8e70,33,50),(0x43939b9b1a935798b08780,33,54),(0x44b7531bf33cbac77104a4,35,50),(0xeb5f4f91e46e021627230,35,51),(0x17c2490ba2b97e73215e356,35,59),(0x1e5e2eac135a0afcd1fd,38,39),(0xae1958eefeba8e7eeadbe,38,56),(0x11e8e69343a9172f6e16,39,39),(0x2f944a12f37046d75cbc8,39,48),(0x74537548916d16e4f8ca8,39,59),(0x484d58fd3a8f68df48c1c,40,54),(0x188ca9f637b2ea2d14095,41,54),(0x65dbb1fda38c2eebf6307,42,54),(0x4a6420bf1f6c045940132b,46,50),(0x5ccb7c3115953cb45db53,46,51),(0x24eb98ee5d91e33de4230f,46,52),(0x1270bc80ea04b20351d213,47,47),(0x63563f0dcca77706470467,48,48),(0x8a08cc53db0aa22af8f8b2,50,53)]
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
theorem conclusion : AffineWireTree.Solves t815 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N815

namespace W113Vega13.C00.N816
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t816
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t816.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x36dffde53c9c,0x1001010121000,[.raw 2 0x1f7777f 31 0x1390203047336732f082a142301b02126202e1d261a2e19040e260d03b817]⟩,⟨2,0x130b69ae21bdd6,0x1001100111002,[.raw 2 0x1f5f57f 8 0x132020135020104]⟩,⟨2,0xcdf0b3e1c5964a,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x13102013602060203020108]⟩,⟨2,0x14ecfe496d2ec0,0x1000200110100,[.raw 2 0x1fff5df 29 0x12f02283905340533053201271a1f141d021906160612020e46033219]⟩,⟨2,0x4eb7faf940ff2e,0x1000100120100,[.raw 2 0x1fdf7df 19 0x12f0205390535021e041d021a020d1e030a0f]⟩,⟨2,0x18cf3207d05e3c,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c0205390535021e041d021a020d0a030a0f]⟩,⟨2,0x43696ddc850e2,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12f02013502090203020108]⟩,⟨2,0x471ad1c1a67d0,0x1001010121010,[.raw 2 0x1f77777 39 0x139020302010608b33508b32f042a1128042603d62102ac1d01821c281a01821801820e0ea117]⟩,⟨2,0xf4efe72b35c8,0x1001201110011,[.raw 2 0x1f7d5f5 19 0x53705320221021d041902140a0d0136020304]⟩,⟨2,0x3ad99597f46668,0x101101211000,[.raw 2 0x375dd7f 12 0x1300201350134012c040108]⟩,⟨2,0x10fe3046ad5360,0x110101200101,[.raw 2 0x35ddfdd 33 0xa38323719350a330532192e0a23081f121d061c04190e16371901390203020106]⟩,⟨2,0x113966bb97e3e0,0x110101200111,[.raw 2 0x35ddfd5 33 0x1e385f371e33052f1e2e012a46231621101f0c1e341d0c1926167d1b0139020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t816.length) := [(0xbbb119febafa10,1,22),(0x369f8187b66a1cc,3,13),(0x205fe8bc51c0a50,3,15),(0x4202c8db2eefd0,3,16),(0x1c32138acf50da0,3,19),(0xfbbe5736ba264,3,32),(0x1e3c3ad22d3270,3,41),(0x1dee7e8993f1732,6,50),(0x190e74953b4e3d8,6,52),(0x76887e343dc050,12,14),(0x3ea9a5f11d388,13,22),(0x89d8e9664a84d8,13,29),(0x200b1567bf8c1d8,13,35),(0xbc403df52433e6,13,44),(0xc8b447560040c2,13,55),(0x962b09fcc7ffc0,13,56),(0x4ed4f80e5899e8,14,14),(0x75533b6759255c,14,22),(0x4eb322bb49a1e4,14,56),(0xc01421a23aef2e,14,57),(0x38c8698cdf60c8,16,29),(0x49a776917ea164,17,29),(0x4e581a24aeac4c,17,55),(0x88476252ae05ae,17,57),(0xc7e7ec6f6a5f84,18,44),(0x7de1bbfdd6830a,18,57),(0x1be1d5948d80b20,19,57),(0x9434a00c47714,20,22),(0x5a5949b720fc92,20,52),(0x202dd6b5a0f800,21,29),(0x91c9c86e4665a8,21,57),(0x683a5354c1b480,22,33),(0xd8c977ea1e76c,22,39),(0x147cec9fbc68b9e,22,44),(0x4b653e09af1980,22,46),(0xd7b89edc311d0,22,54),(0x57ca6cd6f78946,22,57),(0x5dc61991f1be6c,24,47),(0x1c42aeac149268,25,29),(0x1126feb9ce6158,25,39),(0xe0960ebd119b6,25,50),(0x14608dda39f6e8,25,51),(0x781580a629e3e8,26,29),(0x114335d74fc368a,26,44),(0x91625a78eff2d8,26,56),(0x5e7429d1c15afc,29,32),(0x7bd1a5e67d9630,29,33),(0x23c2b2d53e08a,29,38),(0x249b2fee755e4,29,39),(0x81e45f4239676,29,41),(0x8655f0e8fa482,29,42),(0x11e35077c79ec8,29,47),(0x116f5db8a88c98,31,52),(0x30662d42c49b94,31,55),(0xbde40fcae09f62,32,57),(0xb1ba02c55dcde6,33,50),(0x1adfedb984b1a0a,33,52),(0x2df3b9c1f249fea,33,55),(0xab9b00d92ec36,35,39),(0x611a86663966fde,35,44),(0x7dce32d65a1310,35,54),(0x1fef918c947596a,35,57),(0x17eb6d93384088,36,51),(0x50609f7b9f99,39,39),(0x1f31d7c08c2aec,39,46),(0x2c011da45434d8,39,51),(0x9d7c42ded3df7,39,52),(0x3c83c7cb96f42b,39,55),(0x1732758d7bf01f0,43,44),(0x4382aaa8e631ec,46,52),(0x2952f4771bbf236,47,47),(0x18711fa93d655dd,47,57),(0x21fabcabbed83db,50,53),(0x73cd6935e1dc20,52,54),(0x462cb4e976aedf8,52,57),(0x2daa8f9c03cccc,53,54),(0x20337ecdf45545d,53,55),(0x32f162a190e944,54,54),(0x1559dc7217579fc,54,56),(0x6d377b8f22801c,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t816 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N816

namespace W113Vega13.C00.N821
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t821
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t821.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x345db,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350209020106]⟩,⟨2,0x2f40d,0x1000110120100,[.raw 2 0x1fd77df 8 0x12f020704013802]⟩,⟨2,61085,0x1001100111200,[.raw 2 0x1f5f57f 27 0xa3a0f3905380535053405320f2f052c0818021123150135020104]⟩,⟨2,0x279fa,0x110101001112,[.raw 2 0x35ddf57 12 0x13a01390135022408013102]⟩,⟨2,43950,0x100100211100,[.raw 2 0x37dfd5f 37 0x12b0201963801e13701963604a634642e02280827641f321e1e1d01dc193215141406b91b]⟩,⟨2,29972,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1310201390224022306]⟩,⟨2,0x47eff,0x1001010110002,[.raw 2 0x1f775ff 12 0x13102013a01390135022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t821.length) := [(1543,0,0),(3765,0,1),(3004,0,2),(3024,0,3),(3970,0,4),(4371,0,5),(4469,0,6),(4287,0,7),(3434,0,8),(3246,0,9),(3493,0,10),(3734,0,11),(3292,0,12),(2719,1,1),(3923,1,2),(3285,1,3),(2649,1,4),(4696,1,5),(3354,1,6),(4506,1,7),(2109,1,8),(2845,1,9),(2720,1,10),(3673,1,11),(5255,1,12),(0x517540,1,47),(0x2a36e3,1,52),(0x133594,1,58),(1459,2,2),(2420,2,3),(4030,2,4),(4541,2,5),(4811,2,6),(4849,2,7),(3119,2,8),(2717,2,9),(3409,2,10),(3768,2,11),(3430,2,12),(0x5d201,2,51),(2397,3,3),(4746,3,4),(4615,3,5),(3741,3,6),(3079,3,7),(4673,3,8),(5617,3,9),(3387,3,10),(2918,3,11),(2434,3,12),(0x6f788,3,43),(0x2aded,3,46),(0x99bb0,3,53),(0x2dbe8,3,56),(0x1a80fd,3,57),(1968,4,4),(2687,4,5),(3117,4,6),(2483,4,7),(4839,4,8),(4753,4,9),(4301,4,10),(3616,4,11),(3000,4,12),(1814,5,5),(2360,5,6),(3192,5,7),(3064,5,8),(3986,5,9),(3240,5,10),(3573,5,11),(5047,5,12),(1502,6,6),(3200,6,7),(3543,6,8),(2895,6,9),(4338,6,10),(4301,6,11),(4481,6,12),(2068,7,7),(2474,7,8),(2138,7,9),(3644,7,10),(4255,7,11),(5293,7,12),(59240,7,39),(2228,8,8),(4102,8,9),(4855,8,10),(4394,8,11),(3061,8,12),(2499,9,9),(4283,9,10),(4118,9,11),(3629,9,12),(2003,10,10),(3311,10,11),(2249,10,12),(1411,11,11),(2670,11,12),(1817,12,12),(0x4b6bc,13,36),(45482,13,39),(0xe3af7,13,47),(0x9b795,13,48),(87337,13,52),(0x133fec,13,53),(0x3052a,13,55),(0x1d90c7,13,58),(3083,14,51),(1395,15,39),(6344,17,51),(975,20,39),(53011,20,53),(0x39ed2,20,55),(0x695d1,21,51),(3282,22,39),(0x33cfd,24,36),(0xace65,24,46),(0x749c3,24,48),(0x85036,24,51),(0xd6348,24,52),(0xc55a7,24,53),(0xea0a2,24,55),(0x12f61a,24,58),(28313,25,39),(0x745e0,25,47),(1302,25,51),(0x63b9f,25,52),(26314,26,39),(76280,29,29),(0xb7812,29,35),(0x1b143,29,46),(0x43c6a,29,48),(0x4324c,29,52),(0x190fc,29,53),(0x28e65,29,57),(36425,34,39),(0x28bad5,35,44),(98593,35,47),(0xd4b45,35,48),(0x30a7ab,35,52),(0x85e31,36,43),(0x2bbfc,36,47),(0xe7bed,36,53),(0x3ab7f9,36,56),(7816,39,46),(20573,39,48),(19022,39,52),(53255,39,56),(15381,43,48),(0x6317b,43,58),(0x2a9a9,44,46),(0x123731,44,47),(0x3ad44,44,51),(0xb5559,46,50),(0x49766,46,52),(0x11f562,46,55),(0xeb00b,47,48),(0xa376e,47,51),(0x10aeaf,47,58),(0x24e62,48,48),(0xed303,51,51),(0xa2c2c,51,53),(0x107787,51,57),(0x16deaf,52,53),(0x228828,53,55),(0x177841,53,58),(0x1cb623,55,57),(0x26ed9b,56,58),(0x198f2,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(786,![26,12,33,-9,-24,-22,-7,5,28,29,-21,-40,-21]),(425,![26,-5,34,29,-18,-35,-40,-32,-10,-12,20,23,39]),(877,![6,40,16,-31,-31,13,4,33,-35,-34,-22,-2,31]),(555,![8,-30,16,-40,4,-38,24,13,11,-37,23,13,-18])]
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
theorem conclusion : AffineWireTree.Solves t821 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N821

namespace W113Vega13.C00.N822
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t822
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t822.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3fa4685,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350209020106]⟩,⟨2,0xb81798d,0x1000100121100,[.raw 2 0x1fdf75f 12 0x12c02013a01380131020108]⟩,⟨2,0x18fd2ce,0x110101021110,[.raw 2 0x35ddf57 12 0x13a0138012c020108013102]⟩,⟨2,0x67ddac7,0x110101020110,[.raw 2 0x35ddfd7 14 0x13a0138012f0201080131020304]⟩,⟨2,0x22b96e2,0x110121001110,[.raw 2 0x35ddf57 10 0x13a0203020106013102]⟩,⟨2,0x5dfb0c,0x1000110120100,[.raw 2 0x1fd77df 8 0x12f020704013802]⟩,⟨2,0xfdb6e7f,0x1020110100100,[.raw 2 0x1fd77df 12 0x13a0134012c020108013802]⟩,⟨2,0xc201c26,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13102013a0203020106]⟩,⟨2,0x178f371,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1350134012c040108013002]⟩,⟨2,0x4134c56,0x101101211000,[.raw 2 0x375dd7f 12 0x1300201350134012c040108]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t822.length) := [(0x89b8a,0,0),(0x1136c8,0,1),(0x1137d1,0,2),(0x113583,0,3),(0x1134e0,0,4),(0x1134d1,0,5),(0x113535,0,6),(0x113516,0,7),(0x113697,0,8),(0x113557,0,9),(0x113745,0,10),(0x1133ec,0,11),(0x11345f,0,12),(0x89975,1,1),(0x11350d,1,2),(0x11370b,1,3),(0x11376e,1,4),(0x1134f8,1,5),(0x11345d,1,6),(0x113462,1,7),(0x11370c,1,8),(0x1137fb,1,9),(0x113665,1,10),(0x11353e,1,11),(0x113383,1,12),(0x99b621bc,1,35),(0x41922441,1,52),(0xbf0f0c4,1,55),(0x6b462a95,1,57),(0x89ba1,2,2),(0x113642,2,3),(0x1134a7,2,4),(0x1135c7,2,5),(0x113348,2,6),(0x11362f,2,7),(0x113509,2,8),(0x11349c,2,9),(0x113828,2,10),(0x11338d,2,11),(0x11353c,2,12),(0x89aa1,3,3),(0x1134a9,3,4),(0x113675,3,5),(0x11358f,3,6),(0x113701,3,7),(0x113420,3,8),(0x113422,3,9),(0x1135a3,3,10),(0x113624,3,11),(0x1137de,3,12),(0x25e1e40,3,24),(0xe44bc3d,3,26),(0x4b44f66,3,29),(0x74517b2,3,46),(0x5859ab88,3,49),(0xa2d01d6e,3,53),(0x89ae4,4,4),(0x1136a6,4,5),(0x1136ff,4,6),(0x1136e6,4,7),(0x11345c,4,8),(0x1134af,4,9),(0x1133d9,4,10),(0x113772,4,11),(0x1137fb,4,12),(0x89a4b,5,5),(0x1136c0,5,6),(0x1133e7,5,7),(0x11382f,5,8),(0x1137e5,5,9),(0x1135ab,5,10),(0x1135df,5,11),(0x1133ad,5,12),(0x89b85,6,6),(0x1135bf,6,7),(0x1135f0,6,8),(0x113610,6,9),(0x1134fc,6,10),(0x113673,6,11),(0x11354c,6,12),(0x899bc,7,7),(0x113887,7,8),(0x1138f1,7,9),(0x113599,7,10),(0x1135de,7,11),(0x1133ad,7,12),(0x8997c,8,8),(0x113183,8,9),(0x113645,8,10),(0x113533,8,11),(0x113747,8,12),(0x89928,9,9),(0x1133f4,9,10),(0x1137a3,9,11),(0x113a9e,9,12),(0x89c68,10,10),(0x1132c3,10,11),(0x11341a,10,12),(0x89c7b,11,11),(0x1137bf,11,12),(0x89ae3,12,12),(0x411cce0d,12,35),(0xf0d5bbb,13,35),(0x31b41c,14,39),(0x1593491,15,47),(0x199bbc22,16,47),(0xd8bbdcc,17,51),(0xc29c5ba,18,47),(0x21e05307,20,35),(0x4113268,20,51),(0x185ec17,20,55),(0x12718741,20,57),(0x17aa6e73,21,47),(0xd7afe1c,21,51),(87623,23,51),(0x5315d357,24,35),(0x22a1f7c9,24,44),(0x427e4e4,24,51),(0xc268a1f,24,52),(0xa597b60,24,54),(0x82ba440,25,29),(0xab134e2,25,47),(0x2643e81,25,48),(0x11f6d106,25,52),(0x2f500a1,25,55),(0x8a1e15,26,44),(0xdce7d11,26,52),(0x14dcfbda,26,55),(0x43edcfa,27,51),(0xb3ac365,29,44),(0x1c86ad5a,29,46),(0x23e96615,29,53),(0x18fefd35,29,57),(0x6192931,29,58),(0x655901f,30,47),(0x72eaf2b,30,51),(0xe5953ee,31,51),(0x9ef8ad99,35,36),(0x42d5975,35,39),(0x2b49859c,35,49),(0x4e6b18c5,35,55),(0x15bc01fd,36,47),(0xbf24840f,36,57),(0x12bbf4,38,51),(0x2e9b356,39,53),(0xe3388b,39,54),(0x81e43f,39,55),(0x235b6dd,39,57),(0x193e9a58,43,44),(0x35d50427,44,53),(0xb1bc1df,45,51),(0xeb59273,46,50),(0x24a03335,46,51),(0xe8602f5,46,52),(0x2428fb9e,46,55),(0x5ff81fb,46,57),(0x2a90e82b,47,47),(0xe3eba28,47,55),(0x2cc8749e,51,58),(0x7545ea5e,52,58),(0x23f13d34,53,55),(0x32503041,54,58),(0x186fe93d,55,57),(0x2a1795cf,55,58),(0x253b758,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xc9c71,![4,-39,-16,18,27,-12,-8,-22,25,40,0,0,-31]),(0x1c022c2,![0,3,-3,0,0,3,0,0,3,-3,3,-4,-4]),(0x8cd5a19,![2,1,4,1,-2,-1,-3,0,-1,-1,2,-2,1]),(0x7c8e0,![22,14,40,5,-19,-15,-35,2,-9,-6,22,-19,6]),(0xeeeff,![15,-9,-25,-8,-3,29,-11,32,-40,-32,1,0,26]),(0x381de,![20,3,17,-8,-16,4,2,-4,14,-26,36,-40,-36]),(0xd06bd,![11,0,-15,-11,30,-9,-2,-12,21,6,-18,13,-40])]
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
theorem conclusion : AffineWireTree.Solves t822 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N822

namespace W113Vega13.C00.N824
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t824
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t824.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,27864,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12f02013502090203020108]⟩,⟨2,0x1fc83,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350209020106]⟩,⟨2,0x3641e,0x1000100120100,[.raw 2 0x1fdf7df 8 0x12f020138020704]⟩,⟨2,41171,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x12f02090401350203020106]⟩,⟨2,0x1ab23,0x110101020011,[.raw 2 0x35ddff5 21 0xa39053805370a240221021e061d140f013a020304]⟩,⟨2,52246,0x110101021011,[.raw 2 0x35ddf75 8 0x138022404013a02]⟩,⟨2,0x335f8,0x1001010121100,[.raw 2 0x1f7775f 21 0x13a0203040a39053805370a240221021e061d140f]⟩,⟨2,44600,0x1001010120100,[.raw 2 0x1f777df 8 0x13a020138022404]⟩,⟨2,0x2788b,0x1010010200111,[.raw 2 0x1df7fd5 21 0xa3905370535052f021e021d06160a010f11013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t824.length) := [(5232,0,0),(9972,0,1),(9991,0,2),(10615,0,3),(10448,0,4),(10585,0,5),(10384,0,6),(10745,0,7),(10254,0,8),(11363,0,9),(10910,0,10),(10655,0,11),(10323,0,12),(4239,1,1),(11941,1,2),(10527,1,3),(10638,1,4),(9362,1,5),(11582,1,6),(11153,1,7),(9755,1,8),(12335,1,9),(9420,1,10),(10437,1,11),(11181,1,12),(0x5014af,1,52),(0x17e01c,1,55),(5044,2,2),(10501,2,3),(10805,2,4),(11452,2,5),(9439,2,6),(9720,2,7),(10691,2,8),(9622,2,9),(11439,2,10),(10394,2,11),(10210,2,12),(5229,3,3),(10612,3,4),(10461,3,5),(10450,3,6),(10496,3,7),(10449,3,8),(10510,3,9),(10515,3,10),(10482,3,11),(10474,3,12),(0x3b6ed,3,13),(0x16a02c,3,16),(54744,3,19),(0x69837,3,25),(0x69e25,3,32),(0x9cff1,3,43),(0x123c5a,3,48),(0x199845,3,57),(5374,4,4),(10627,4,5),(10702,4,6),(10231,4,7),(10980,4,8),(9747,4,9),(10032,4,10),(10401,4,11),(10725,4,12),(4814,5,5),(11295,5,6),(10872,5,7),(10130,5,8),(11262,5,9),(9531,5,10),(10516,5,11),(10980,5,12),(4797,6,6),(9957,6,7),(10890,6,8),(9741,6,9),(11220,6,10),(10849,6,11),(10145,6,12),(5256,7,7),(10447,7,8),(10490,7,9),(11321,7,10),(10728,7,11),(10120,7,12),(5327,8,8),(10801,8,9),(9704,8,10),(10787,8,11),(10767,8,12),(4635,9,9),(11695,9,10),(10468,9,11),(9910,9,12),(6840,9,39),(0x16aae2,9,57),(4996,10,10),(10617,10,11),(10877,10,12),(5077,11,11),(10326,11,12),(5179,12,12),(90743,13,52),(23805,14,39),(0xad2db,14,57),(9767,17,39),(98546,17,57),(558,18,39),(5642,20,52),(97324,22,53),(0x26e1d,23,35),(3898,23,39),(5275,24,39),(0x546fe,24,47),(0x1af85,24,57),(0x37603,25,35),(0x34569,25,44),(0x69e67,25,51),(0x25a99,25,52),(47139,26,39),(0x92f26,26,57),(19447,27,39),(0x24354,29,29),(0xb962e,29,35),(0x2bd8e,29,55),(5936,29,56),(0x5e514,31,35),(20452,31,52),(17991,32,51),(0x2631d8,35,36),(0x15cc39,35,50),(0x3dc1bf,35,55),(61239,39,48),(10243,39,51),(86970,39,53),(28405,39,56),(28477,39,58),(0x5204a,43,51),(0x27dfa,44,51),(0x11e4ac,44,53),(0x30b49,46,47),(0x4f482,46,50),(0xb0569,46,51),(0xbfc48,46,52),(0x22aec,46,55),(0x5f5cd,47,53),(0xf7110,47,58),(0x1c564,48,51),(60856,48,56),(0x115e9d,48,57),(0xe506a,49,57),(28009,51,51),(0x9305a,51,53),(0x17c952,51,58),(0x173cff,52,53),(93879,52,55),(0xb609f,52,58),(0x2daa6,53,54),(0xc5582,53,57),(0x12df75,54,56),(0x5c575,54,57),(0x18ef64,54,58),(0x1bdad2,56,57),(0x30986,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(204,![0,40,-29,0,-1,22,-37,-20,-1,-25,24,24,-4]),(426,![38,31,40,0,-29,-15,5,10,-16,-33,-7,-2,13]),(715,![6,40,-24,0,-5,27,-13,-6,22,-34,29,-19,-20]),(88766,![2,2,4,0,-1,-1,-1,0,-3,-2,0,0,1]),(2009,![15,24,40,0,-12,-7,-11,-2,-29,-17,4,-4,13]),(618,![4,2,35,0,-2,-3,7,18,-2,7,-5,-40,-13]),(0x37400,![1,3,0,0,-1,0,0,0,1,-4,2,-1,1]),(1766,![40,4,-21,0,-34,-6,-8,29,-25,25,32,5,-16])]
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
theorem conclusion : AffineWireTree.Solves t824 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N824

namespace W113Vega13.C00.N825
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t825
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t825.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xb410427271536f3174282,0x1000100120100,[.raw 2 0x1fdf7df 8 0x12f020138020704]⟩,⟨2,0x13abdcee30f86e16a6efa90,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350209020106]⟩,⟨2,0x3869060e85137df6a647b8,0x1000200110100,[.raw 2 0x1fff5df 25 0x12f02193a05380a350a33021d041906180414040d14091415]⟩,⟨2,0x36f6e1f593d48809f7f504,0x1000100210100,[.raw 2 0x1fdfddf 38 0x12f0202de3a12c73801af3505bc340baa33172a1028152702f21e461c04c41902ac1613f619]⟩,⟨2,0x316fe0478fa38e8da2dee8,0x110101001012,[.raw 2 0x35ddf77 32 0x13a0269357331462f0a2b012a01261c1d341a12180e1604150e11040e01dc1b]⟩,⟨2,0x29659e9f1b3e4add6ecb2c,0x110101000112,[.raw 2 0x35ddfd7 16 0x13a0135012f020902010a0131020304]⟩,⟨2,0xe7b4fcd88ee2d3c767d886,0x110101001112,[.raw 2 0x35ddf57 8 0x13a020204013102]⟩,⟨2,0x2d89add9eabfcef47a15e6,0x111001021011,[.raw 2 0x357df75 8 0x13802012f020704]⟩,⟨2,0xc64317e348d8e500249058,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b0201963a64344b2e0229022806275a19141650151e0d03a915]⟩,⟨2,0x2e20ab083e9626e3941ef8,0x1001010110102,[.raw 2 0x1f775df 32 0x69357331462f0a2b012a01261c1d341a12180e1604150e11040e01dc1b013a02]⟩,⟨2,0x6ba680fed9644d581a5f2,0x110101201110,[.raw 2 0x35ddf57 29 0x193a0a2f0a2e142b022728230a21021e021d021b041904153719013102]⟩,⟨2,0x41733cc28ba1e666eb5036,0x1020110100100,[.raw 2 0x1fd77df 27 0xa3a1e390a37193505340f2f0a2e0127061d06180a142817013802]⟩,⟨2,0x601725b41769838faf1894,0x1001010210001,[.raw 2 0x1f77dfd 29 0x13102193a0a2f0a2e142b022728230a21021e021d021b041904153719]⟩,⟨2,0x1bf94c34aa979fb2311760,0x111011200011,[.raw 2 0x3575ff5 40 0x193a05d538193506873406a0330d2a022706d22302ac1e02d41d02c0190a1601a00e0ca71b012c02]⟩,⟨2,0xf60c3760512d72a935158,0x211001011011,[.raw 2 0x3d7dd75 10 0x1380201370133013106]⟩,⟨2,0x426ce527b06c89be557f14,0x1001100111002,[.raw 2 0x1f5f57f 8 0x132020135020104]⟩,⟨2,0x8802d644a6c6693d78bd6,0x1010010200111,[.raw 2 0x1df7fd5 21 0xa3905370535052f021e021d06160a010f11013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t825.length) := [(0xb46dde245b61fa2b9b08e,13,39),(0xcd5d36c306a5d3eaa5c730,13,43),(0x26e44d1f3c0f4c121a46aa6,13,44),(0x13df9680114d88b4d8a1d0,13,48),(0x1bc5d777503cc579601cf6e,13,56),(0x14aebc2927221222c052076,13,57),(0x678fae5ee6c1e1a84a28ec,14,14),(0x5293f4c53fafe6098d39f0,14,22),(0x2dd938c9c34ec47bab9ba8,14,39),(0x2ac71a3f22c56a286aead0,14,51),(0x264c4d7d02b5d2b811eba50,16,35),(0x189c9b4560aff5d96dcfc0a,16,43),(0xeddf5179a489a85c2fc058,16,44),(0x2491ec90448dacdace72938,16,56),(0x189c9b4560aff5d96dcfc0a,17,43),(0x15e7117eae3267b2d349416,20,46),(0x111bc55fdfef68ffb43b28e,20,53),(0xb33a6a8782714d304fae9c,21,29),(0x7030576cc9c038feaad2e8,22,22),(0xe4e8c27caae675a528c30,22,26),(0x16e888cb8fe3f2a5b0ddd46,22,47),(0x1bbc67924b1fd247dca554,23,29),(0x1b055e341ecd56cfff965a4,23,46),(0x40123270892f0d2c5189c,24,29),(0x8b7af8d9083caca62aecbe,24,32),(0x17eb084e0cdaac19feab0e,24,39),(0x54aa1feb296158adb3858b,24,43),(0x2d906286b656430c3f42df,24,46),(0x1db0e08de6c6336d3f9d3e0,24,48),(0x1a73519d92359bd61af775d,24,51),(0x1a563d04b053a414b05cbab,24,52),(0x64b0e01c709f658b01e597,24,53),(0x124bd2668a2902b47d2dddd,24,58),(0xeb5d39688fc39d1c43f678,25,25),(0xe433ed5a7db7d356d42dfc,25,29),(0x4bd6a647fc2adb15843924,25,35),(0x3abd6415204e396ab99ab4,25,39),(0xcafdeca1e6cc96768b0d86,25,47),(0x2e87c3bc8e1fca48d5a6ab4,25,52),(0x11c687ac3d1c228210288ce,25,57),(0x3925511cc70ebcf4cf0190,26,35),(0x123e5c6206f7bf691d2370,26,39),(0x10656086179f9115e7b81ae,26,47),(0x7f4d10c9ab31b39db53108,27,29),(0x18047468025947306e660a,27,39),(0xca9c007166427b9de0c88e,27,51),(0x1786ac1d7e194a70585a1ce,27,58),(0x433f6af22bb94b55128d50,29,31),(0x1b37fa08ef454502135594e,29,46),(0x1e0866ccbcb2e3df188768c,29,48),(0x2d9b868920b90d21ae3ea,30,39),(0x23801ae2b72b35b3ec8684,30,47),(0x2fb0513e381cbd3a1d500fe,30,58),(0xcfd5b1926ed1ce98410b4a,31,51),(0x12e0ed0278c38fcffd13890,31,52),(0x24ddc3af3d2866dd6d56bf8,32,47),(0x4d1fb0aff72af445616e0,38,39),(0x419dd6c69c98857719024,38,47),(0x72bc554fc373cf1fa1072b,38,57),(0x62da34525e0eadd771db52,38,58),(0x154cef839f3439ae1c857,39,39),(0x494d5eaf0e3be83e3d134,39,43),(0x630a0cbb29cefe0e1a0d2b,39,46),(0x204ad1394b34196e0aecff,39,47),(0xae649772ef9147da32274,40,46),(0x4c27d0ac02a3cadad675ae,40,56),(0x114769df996259c427be2c,41,47),(0x13cb6935f8273154e31c73,42,51),(0x351de52ee0f3d94417d136,42,53),(0x61b755812b6c009254d46c,46,50),(0x8a12351593062c661b80f6,46,58),(0xff02ef11bbe53b525e929b,50,53),(0x16c7c0f470922e97f7d1c5,51,51),(0x75b2c2051c1e052bcae900,52,53),(0x24aa7c069412787fa164f4b,57,57)]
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
theorem conclusion : AffineWireTree.Solves t825 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N825

namespace W113Vega13.C00.N828
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t828
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t828.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x24812f6afe13146796,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c02053a053905350530052e021d0419040d0a090a030f15]⟩,⟨2,0x3f1f928ab66aeab2e,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12f0201390209020606]⟩,⟨2,0x6973a3183069f1b28,0x100100211100,[.raw 2 0x37dfd5f 33 0x12b020a392d3750360a3501a034322e0427201f0a1e121d38190a150c0d01eb1b]⟩,⟨2,0x2a197a0d8c31cdc4,0x1000210100110,[.raw 2 0x1ff77d7 27 0x138020104053719350f340a300f2c141d06180212020d6e032815]⟩,⟨2,0x472ab712a74506ba8,0x1000210101110,[.raw 2 0x1ff7757 29 0x1380203020106053719350f340a300f2c141d06180212020d1e032815]⟩,⟨2,0x188f7e6e9d25b6e6da,0x1000210101100,[.raw 2 0x1ff775f 24 0x138020304012a01290128012701261421461d141a01af11]⟩,⟨2,0xeb6145384b6f5697e,0x110010001112,[.raw 2 0x35f7f57 25 0x139020a380a36053505340532052f061d021702110a061415]⟩,⟨2,0x447d3a9c068148bb0,0x210010001111,[.raw 2 0x3df7f55 10 0x1390201370131013006]⟩,⟨2,0xa01cba4544b8991c0,0x111021010011,[.raw 2 0x357ddf5 27 0x53a053905350530052e021d0419040d0a090a030f150138020304]⟩,⟨2,0x43336a383bcf81a92,0x111201011001,[.raw 2 0x357dd7d 27 0x53719350f340a300f2c141d06180212020d6e0328150138020104]⟩,⟨2,0xe0e9d7e3d7f41bd8a,0x1010010200111,[.raw 2 0x1df7fd5 21 0xa3905370a340a2f0221021e041902160f11013002]⟩,⟨2,0x1348328be51d60057e,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13102013a0206020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t828.length) := [(0xcb3e7a1f31795a3504,3,21),(0x66b2d55d67d84843d8,3,25),(0x123f9e1b3d5b679bfe,3,38),(0x9ff1404ed01a7d9c8,3,40),(0x79d22aaa9d4a7d1b4,3,53),(0x5c4f908358b6b44924,6,56),(0xf5e1a818778cf0d38,9,39),(0xc8789cf84a5209a286,9,56),(0xca820342e1119e6468,13,35),(0x29dad3eef2ad6547be,13,44),(0x8661a26408a675db2,13,52),(0x6f8c29b7e8067a64a,13,55),(0xabe021a08639727d2,13,57),(0x25096f85abee74b5ea,14,54),(0x16b7c716199ccae02,14,55),(0x43d71b6b094f375fba,14,56),(0x159fd0cff87289485e,14,57),(0x25821570c968c9aae0,16,57),(0xec2875d40d3ee98cc,17,35),(0x3bfb4ec2949427a846,17,47),(0x33fe8b5b76f4cdf80,20,46),(0x23b061918f880c3738,20,57),(0x14cd7112ab8e803dfc,21,54),(0x9f0f661a37625d8,22,29),(0x2b24b433a2060605f6,22,46),(0x910b0bb897a0e15da,22,57),(0x667f20ea73fe69ab0,24,54),(0x16d6161f33e72846b4,25,25),(0x14e2c7eab9c2d8675c,25,29),(0x7e01933750f72b36fc,25,36),(0x279a340fb50b7e2e,25,39),(0x4c920b5c885dbd34,25,46),(0x70996a5bcf3196ebe8,25,52),(0x19ccebe8a8b907cda4,25,56),(0x15ce4399a14642ee8,25,58),(0x1af1f2bee627f5b7c2,26,54),(0xf4c280dd6b761bea2,27,54),(0x3f847d0703af2b8e0c,29,29),(0x5842e693960c8a8e70,29,35),(0x36437582709b64af0,29,39),(0x72e7a23636a6de4648,29,46),(0x424a4ec6c925436288,29,53),(0x263818375f3649afa,29,54),(0xe8e37895c96f99b38,29,56),(0x4975769334d272f54,30,46),(0x23a4709661ab55ed68,31,46),(0x40f95450d445abf7cc,32,35),(0xba52a5c004fad2fd8,32,54),(0x176b8cc20632ca815e,33,54),(0x342459d2b54ccfd5e2,33,57),(0x2352d6b16dc33fb86,35,38),(0x14c7080d54291841d76,35,44),(0x755ee6cb484a1e38ae,35,55),(0x52786da5a5dd5d15e0,36,53),(0x8b46b2c0a80b3fc7,38,54),(0x292c77a5bd5021e5,39,39),(0x42c38a3271cd21ea1,39,46),(0x9c562e3ec7fcae0,39,48),(0xbdd2428f2d0e4dc27,39,53),(0x13cf082bd0da3511f7,39,54),(0xa6cefbde30324663d,39,56),(0xb07c6937d88eafe2b,39,58),(0x2bf0fb156e52d0d7c,40,57),(0x21c490087795f186e,42,57),(0x1d65d9b44246367f83,44,47),(0x1978e3ad107bd6379d,46,46),(0x3999351a100a58da27,46,51),(0x4ddede1d835f700552,46,52),(0x159b7d0462a2707df80,46,56),(0x9cd2471451e1b50b8c,47,54),(0xc5429ec6751eb3447,47,55),(0x605ef31d03133df442,48,48),(0x452ebaee22e3a1645e,52,53),(0x18163777cbb3e516c5,52,55),(0x2154718a3ba0ab9b2f,53,55),(0x2ec2b3b9f4395d7717,53,56),(0xcab64890c1c9353753,54,58),(0x12b44a08e0082c5504,55,55),(0x2769e59cd3ab1037da,55,57),(0x126a34d05c1cd2cd7e5,56,58)]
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
theorem conclusion : AffineWireTree.Solves t828 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N828

namespace W113Vega13.C00.N830
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t830
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t830.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x25987a0caece87c2e780,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b02053b053705360f34041e021d021902151411]⟩,⟨2,0x2423bf02c70fb5a16fdc,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350209020106]⟩,⟨2,0x8d5e11fcc26e61849976,0x1000100120100,[.raw 2 0x1fdf7df 29 0x12f02413b73390f342830192e0127022606201a1d041c14190a0d7319]⟩,⟨2,0x15827794f4a2a04e003a,0x2000100110100,[.raw 2 0x3fdf5df 14 0x12f02013b01390137013401300a]⟩,⟨2,0x6304f99680396bc6e342,0x1000210101100,[.raw 2 0x1ff775f 24 0x138020304012a01290128012701261421461d141a01af11]⟩,⟨2,0x14ff0ea0ba7362bf5808,0x111201010011,[.raw 2 0x357ddf5 24 0x12a01290128012701261421461d141a01af110138020304]⟩,⟨2,0x1fc0dcaa8c80cf3fdde0,0x111021011011,[.raw 2 0x357dd75 29 0x413b73390f342830192e0127022606201a1d041c14190a0d7319013802]⟩,⟨2,0xa9ea99f291b470ec020,0x1001021011011,[.raw 2 0x1f7dd75 29 0x13b0205391938143505341e33052f192e01270a231e220c1d0a0d3219]⟩,⟨2,0x23c40dfe0d67b0b6d222,0x111201010001,[.raw 2 0x357ddfd 31 0x53a05370f350a340a30052d0a2c0e1d0418020d0a031e1701380203020106]⟩,⟨2,0x5fdaa1b274cb6d59e9f0,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1390137013106013002]⟩,⟨2,0x5105d816854d635baa,0x1010010200111,[.raw 2 0x1df7fd5 21 0xa3905370a340a2f0221021e041902160f11013002]⟩,⟨2,0x2decbdfbe2bed1bf26,0x1010010200101,[.raw 2 0x1df7fdd 31 0xa3905370536193519340f2f052e0a2c0a2404190416021028190130020104]⟩,⟨2,0x3ccb0fbbfc9e2eb73b6e,0x1001001211001,[.raw 2 0x1f7dd7d 36 0x13a0201c839018738643301822f642e0827462301be22261e5e1d0c1b2819340d02a71b]⟩,⟨2,0x111a3fee2ea26cf00c7c,0x1001001111002,[.raw 2 0x1f7d57f 27 0x13a020187396e38192f192d02290a212c1d141b0a1a0a1001b915]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t830.length) := [(0x274c1b93c65bbb5a44b6,1,39),(0x2379f1e33ce8ec29da5a4,3,32),(0x259d7c9ac98b614deffa,13,54),(0x806148c83899d0db9a3a,13,57),(0xdcfa788bf9ab964168e8,13,58),(0x76deab443f701d6f4dea,14,56),(0x480a7129ee6785395a8,15,35),(0xd0bb19d80de0714d965c,16,35),(0x53702f9043f39570a260,16,47),(0xb60ebd845b2dea2b6536,16,57),(0x906ea3db630c207e8c5a,16,59),(0x12e80e7fbc9c8329e22c8,18,35),(0x7b5db16fb5734f6de44,18,57),(0x9275d60c050ec87ef9e8,19,47),(0x177414cb0d2c09f86ec34,20,35),(0x2b608a242678b7fd77cc,21,29),(0x5addca8fb9d5bff2630e,21,56),(0x139db23ca693d2e9863c,22,29),(0x1549d0c0e9a0974ef64e,22,47),(0x1572e13fd80322714b22c,24,54),(0x1899d5f40040c1c39361a,24,56),(0xcde7189b5e47de93f06,24,58),(0x23405da7168deb7a4040,25,29),(0x386d1e935b017111c76,25,39),(0x25729fe5e6d47c00d782,25,44),(0x1ede50bde0f9149b7928,25,46),(0x61afeb258e2faf8dfe3e,25,54),(0x310a3d97a0718f47cf96,25,55),(0x1093b656bdc6e19e2adea,25,58),(0x9dc8e6117f7ce523babc,27,29),(0xe48b37a936116701360a,27,56),(0x97970dc1f793c4c29f6c,29,29),(0x1a3d092990bfca56788a2,29,46),(0x144407534e10a5326b434,29,48),(0x16c21beb20bcb1c8dc5f0,29,51),(0xd5f37371996ab49fe7fc,29,54),(0xe8b3230c4c4bdee7907c,29,58),(0x4415b74b4fda8d6f9370,31,59),(0x1b0a82fee6927472bbc4,32,56),(0x8a017a3f61f4f3eb4d82,32,58),(0x1152cd18191dd80f74d08,33,35),(0x205dcbd05a1385c69e56,33,54),(0x1c9965c5e20c0a751b74,35,40),(0x27db635f70a3aa3cf330,35,42),(0x42bce49d5194a774bab2,36,43),(0x6e48ab81a180cc5a735a,36,59),(0x1e571d215a225543e909,38,56),(0x1a4280c0eda9d6aa240c,39,46),(0x499cf702bd3889242be,39,56),(0x17bafa5a53dfdd651fff,39,57),(0x1d46f70d4e5796f5494d,40,57),(0x63d87666c6370369f86,40,59),(0x15b5236fc45cf432499b,41,57),(0x17404ce6d90a7cb0e0579,43,44),(0x215e724ea8ca53ba5d59,43,52),(0x6cafe83cf686792396ef,43,58),(0x2891dddb9ea7f1fe113cd,44,57),(0x94076a093a0ee2160019,46,46),(0x1b72f68153d6487363bd7,46,48),(0x89770e0fac42e5484f0c,46,51),(0x2663ec3b556dc583e7acd,46,56),(0x29ddfe568630c0c0962a,46,58),(0xb50fd5d2d0f4af8182e1,47,52),(0x6850172337ce5b0055e2,47,54),(0xea485fb5190629c6eaa4,47,55),(0x1558ffe3c480998a4b4dc,47,57),(0x12f653ada410b5ea3eacb,48,48),(0x15bf439f8297eadf7b13c,52,59),(0xfa68ff896a351a857153,53,54),(0x4bc2ef0bd9df68947e67,54,59),(0x15b352009952e330bd31,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x33c31ec5b21a1a9bb380,![3,-1,-2,-1,-1,1,0,1,1,0,3,-4,-2]),(0x3d48670db3dbb31e9910,![0,0,4,-1,-4,0,3,-3,0,3,0,0,0]),(0xa6d88cc0c1f327c360,![16,-40,0,18,19,1,0,-28,1,0,-11,-13,15])]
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
theorem conclusion : AffineWireTree.Solves t830 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N830

namespace W113Vega13.C00.N831
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t831
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t831.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1da846567d0756ce634,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12f0201390209020606]⟩,⟨2,0x463918fa07ec44d8c28,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350209020106]⟩,⟨2,0xb60634471a2f6b6e18,0x1000200111100,[.raw 2 0x1fff55f 21 0x12c0214390a380535053101270e1d021906171911]⟩,⟨2,0x933f86733e6c49ddf2,0x100100211100,[.raw 2 0x37dfd5f 33 0x12b020a392d3750360a3501a034322e0427201f0a1e121d38190a150c0d01eb1b]⟩,⟨2,0x548a255b9b62aa3573e,0x1000210101100,[.raw 2 0x1ff775f 24 0x138020304012a01290128012701261421461d141a01af11]⟩,⟨2,0x15032158f855e556052,0x110100201100,[.raw 2 0x35dff5f 24 0x13b020304012a01290128012701261421141a461901af11]⟩,⟨2,0xc9dec03699be7c7e8,0x110101201100,[.raw 2 0x35ddf5f 12 0x13b02060203060131020104]⟩,⟨2,0x551d680cb455f4dfb2,0x110101201110,[.raw 2 0x35ddf57 12 0x13b02060203020108013102]⟩,⟨2,0x4534d4b82b3626a332,0x1001100111200,[.raw 2 0x1f5f57f 10 0x12c0209040135020104]⟩,⟨2,0x147d3648335e7f25014,0x111201010011,[.raw 2 0x357ddf5 24 0x12a01290128012701261421461d141a01af110138020304]⟩,⟨2,0x1a2dda4cc5d55038ac2,0x111201011011,[.raw 2 0x357dd75 17 0x12801270a21181d0a1a46033c0d013802]⟩,⟨2,0x34509a1d714904ed1c0,0x1001010210001,[.raw 2 0x1f77dfd 12 0x13102013b02060203020108]⟩,⟨2,0x1cf1ea490903f82c1fe,0x110010001211,[.raw 2 0x35f7f75 10 0x13902012f0209020606]⟩,⟨2,0x13e28d0a76cb37186ee,0x110010001112,[.raw 2 0x35f7f57 17 0x139021e3a0538192f012a0c1d0a17370d]⟩,⟨2,0x1b0242fe509f186b6b4,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1390137013106013002]⟩,⟨2,0x32937bd47145b796e4,0x1010010200111,[.raw 2 0x1df7fd5 31 0x53b2d390f3705361934192f0a2e142402210e190216081504103c1b013002]⟩,⟨2,0x2a3d641809a5d742044,0x1001010210011,[.raw 2 0x1f77df5 12 0x131020104013b0206020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t831.length) := [(0x303d3749ad762007ce2,1,39),(0x6b1b980360c0c871744,3,38),(0x6ac71ea76d13dfcd750,9,26),(0x51b410ddfaa7f6a9ca8,9,27),(0xb8c49270bfebc61c622,13,44),(0xbe6e1b6d40f0f586baa,13,47),(0x808fff630faa0ef8fb2,13,55),(0x1013612b5158507f2872,13,58),(0x740d75f89629329df6c,13,59),(0x7ecd3c189884f44a1a,14,39),(0x10746387a0b3cb3781bc,14,57),(0xfe9f5a6b5017f3b2b0,16,47),(0x30fddcb899ba09fa48a,16,57),(0x53a95651754b182e644,17,35),(0xc585df51ae59c8caf4c,18,35),(0x1f545737aa3218499c,19,35),(0x9a5a2c031e23e03f48,20,56),(0x4bf77903fe05d79308a,20,57),(0x567263bd532427c596c,21,29),(0x116682a8bb9af9eb328,22,24),(0x1c7c208f4037fb5a74c,22,25),(0x3792cfd0871b56d4d24,22,29),(0x3c57489ae56e2333cdc,22,56),(0x200bece9698d4297118,23,25),(0x1215bb9485ecd27b41e,23,56),(0x2ed199b53b80eb79530,24,29),(0xa34143ea469b0e8f98,24,39),(0x9c1412ba02cbee3552c,24,56),(0x3cbb43a646cf3895846,24,57),(0xb6dedc4aee59d7019be,24,58),(0x3f0b26131f62eebd544,24,59),(0x277bad514ac0271c54c,25,31),(0x5ff5d1502fb234fd00,25,39),(0xbf2e31894273861d08,25,50),(0xb0bf885706722500076,25,52),(0xe6cf67da746267ffc76,25,56),(0xb6e17fda1190eafb8e,25,58),(0xe83d49330478f052e8,26,29),(0xd97d4b3b7417a8dca5c,26,54),(0x99bf26201f4fd76e010,26,57),(0x38b77845ba71e43e01c,27,29),(0x2a39d5f36ba92ba7838,29,29),(0x2003ac3bb67472af7bcc,29,48),(0x5bfab83c0178ba0558,29,58),(0x1fb3af18635400a1ce6,29,59),(0x768736159e169b3a22,30,46),(0x27bc56774bfc3f2f8d0,31,46),(0x243ef103fee06f15062,31,52),(0x6340b1a0e6fb009a046,31,56),(0x1944a8b57ed4734cdba,31,57),(0x76be8646c2de558b16,32,39),(0x198d7faecb2c1675ca0,32,44),(0x305d4c6dc58b17c289e,32,48),(0xa361f54157f16d4446,35,39),(0x1e07d4beed2353152efe,35,55),(0x3195231cdbaffa39251,38,56),(0x22d1a497c705efc427e,38,58),(0x3712015ce1db99f67e,38,59),(0x11ad2f8e901305128e,39,39),(0x46eaabf89a1c303c8e,39,43),(0xcf6ae6a4d1ef4e7591,39,46),(0x17c4f9a9f88cd448c81,39,53),(0x86cacc89a4bb1334b5,40,46),(0x2c6e61badc9ea5a1923,40,57),(0xb79487e668615fbaa7,41,58),(0xa04770c6d3a44697e4,42,57),(0x1a585567c233ae8f740,43,43),(0x17148885f3833f1e4c0f,43,44),(0xc6a22b22703a154cec5,43,47),(0x48f5f303d14bf8910b4,44,47),(0x803484603f0f6293d33,46,46),(0xfc995a8a594ace39f47,46,59),(0x613400dfe15f31cd27,47,55),(0x15309c8966891977cf3,52,53),(0x272314e550ba1b17524,53,56)]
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
theorem conclusion : AffineWireTree.Solves t831 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N831

namespace W113Vega13.C00.N834
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t834
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t834.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1aa408c67047710b228,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12f02013502090203020108]⟩,⟨2,0x6b5369e674438166d4,0x110101020001,[.raw 2 0x35ddffd 8 0x13b02013a020104]⟩,⟨2,0x5829d79dc3b465bea0,0x110101020011,[.raw 2 0x35ddff5 8 0x13b020104013a02]⟩,⟨2,0x4c9d095a496d9cfad4,0x100100211100,[.raw 2 0x37dfd5f 31 0x12b02193728360a355034192e0227101f061e0a1d1e1904160215060d781b]⟩,⟨2,0xa954870d58c1cf476c,0x1001010121100,[.raw 2 0x1f7775f 8 0x13a02013b020104]⟩,⟨2,0x646fd2b8c93bb598a6,0x110201010001,[.raw 2 0x35fddfd 12 0x13b02013802090203020108]⟩,⟨2,0x148175b2277ba0e3a,0x110201011001,[.raw 2 0x35fdd7d 12 0x13b02030401380209020106]⟩,⟨2,0x16a6f0103cd6fa4c172,0x1000210101100,[.raw 2 0x1ff775f 24 0x138020304012a01290128012701261421461d141a01af11]⟩,⟨2,0xaa6d144cd55ad4ffe,0x1000210100100,[.raw 2 0x1ff77df 17 0x13802012801270a21181d0a1a46033c0d]⟩,⟨2,0xd5f2b1a2a9c0fb88,0x1000210100110,[.raw 2 0x1ff77d7 21 0x138020104053b05350534061d0218021128030f0f]⟩,⟨2,0x201f5f2c958bd08060,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1390201350203020106]⟩,⟨2,0x95b011fa9d14409200,0x110012000111,[.raw 2 0x35f7fd5 10 0x1350201040139020304]⟩,⟨2,0x8d087fc90a7329b80,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1350134012c040108013002]⟩,⟨2,0x51f39af0274266cb8,0x101101211000,[.raw 2 0x375dd7f 12 0x1300201350134012c040108]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t834.length) := [(0x1001d2c6ffdce0f79c8,1,22),(0x785b0e768b6dab934c,1,39),(0x2a74881bce3892882e4,3,15),(0x13cf2a9a20b8b92a7e4,3,20),(0x7aaeffc5c7b2096474,3,22),(0x6cfa7449bd1b228053c,3,33),(0x15bd9a00c403cf63eb4,3,38),(0x2c13961ac8f251cce2,3,40),(0x7f5b730c844f522122,3,41),(0x71c1b15470ef8f8ba0,9,39),(0x49eee1bdbe8179ad340,13,47),(0x6fe867f39586f59860,13,49),(0x188ea6c5bc0b432b84,13,52),(0x7ec56729ac24c6ca00,13,54),(0xd1b824cc9e8c892aa0,13,56),(0x8f8e58deb6e995c688,14,14),(0xc6d4f7db48969fd924,14,35),(0x17da21a0fc09daa28,14,39),(0x147fcdce2c1f619268,14,51),(0x18b15b738fdc0588720,15,35),(0x25bbfcd7acf3dee29c,16,44),(0x2e145417d55bc49adb4,17,35),(0x12faaf35a09f5925234,18,35),(0x4568421f4c16ed0db10,20,35),(0xa313a3982e1985f6c,22,22),(0x8ff596239858829ba0,22,31),(0xea733266d9b6336d0,22,39),(0x9b28f7b30fcf6dc3e4,22,53),(0xd7c795a9811373ac44,24,56),(0x7755bea12b07626c04,25,51),(0x1038a999352364b4f30,25,54),(0xc527930b395d252318,25,56),(0x375d39e193aa11a8e4,25,58),(0x3fbdd33211e9abfd2c4,26,35),(0x1b35a299005ad717ad4,27,51),(0x291e5f131bdd538ed64,29,29),(0x2a12b7b281268ce27c,29,39),(0x772b9185458ad4448f0,29,46),(0x20b0605b09a4e267134,29,48),(0x275682938eb37031588,29,51),(0xf9e00ef2934fdadd88,29,52),(0x211bc1f2f284019beb0,29,53),(0x2c7f701bd09a9ff750c,29,54),(0x1ab77ab6feb0ed8ca28,29,56),(0x631d94f849b68dd6c4,29,59),(0x3511b275bc4a5dbc818,30,56),(0x8fc02569773d719bf8,31,31),(0x999b66c1d367154648,31,46),(0x28f3e9957f3c008848,31,53),(0x72ece9cef7b73b9d8c,32,44),(0xd3830da99b7fe542a4,32,55),(0x9095e1697c62e7b5d8c,33,35),(0xcaff0eed69d42de164,33,51),(0x1fec8765746f9c06bc,33,55),(0xb4781805cfadcfbdb2,35,40),(0x3e72d86fe00c4c6066,35,41),(0x2ab24511d7f6b7f4f0,35,42),(0x40da7243a9b4368f74,38,56),(0xcbcb6c6bb74d5b77,39,39),(0x45184ce7f2615ef296,39,53),(0x1b0b9758643d2116ac,39,54),(0x25f26d18b33e4e4076c,43,43),(0x29c6dcb8875ccf97dae,43,47),(0x2a421c7a1c9f83b36cc,43,55),(0xe4ec210436f7dafe47,44,44),(0x6b49c2902eef640232,44,59),(0x52a5242ca9e7fa99,46,46),(0x1ccb2c732721f3ecfae,46,52),(0x3e75ea34daf7d027de6,46,54),(0xace99982bb1bf7f10be,46,56),(0xf46bc864c36bd08f10,49,58),(0x552d2a034ed605ce3ae,51,58),(0x41cce261a895f114f28,52,53),(0xbcb596595862cbebfd,53,53),(0xea34caa48c11749b28,53,55),(0x68d07399485863222a,54,58),(0x922d51052366e43ec18,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 97
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t834 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N834

namespace W113Vega13.C00.N835
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t835
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t835.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1d579efc199e4321e5f20,0x1000120101100,[.raw 2 0x1fdf75f 23 0x138020304053b05350533052e041d0219040d0a030a11]⟩,⟨2,0x1eb272b9485dfa2e7dcb4,0x1001010101210,[.raw 2 0x1f77777 35 0x13b0208b33508b32f042a1128042603d62102ac1d01821c281a01821801820e0ea117]⟩,⟨2,0x4282a16334c6b34dd9ff6,0x1002010101110,[.raw 2 0x1ff7757 27 0x13b0205390f350a340530052d0a2c0e1d02180211020d14031e17]⟩,⟨2,0x4eb5e68948c4d6c8dde2a,0x1000210100100,[.raw 2 0x1ff77df 17 0x13802012801270a21181d0a1a46033c0d]⟩,⟨2,0x113d94f899ad6595c8898,0x1000210101100,[.raw 2 0x1ff775f 24 0x138020304012a01290128012701261421461d141a01af11]⟩,⟨2,0x68c69e4427024d30e138,0x1000110200100,[.raw 2 0x1fd7fdf 27 0x1380205360530052b1e230221021e061d021c0416040d14031917]⟩,⟨2,0x639c73af8136adbe4ed8,0x100100211100,[.raw 2 0x37dfd5f 31 0x12b02193728360a355034192e0227101f061e0a1d1e1904160215060d781b]⟩,⟨2,0x1161cabf3d915899ef28c,0x110110200100,[.raw 2 0x35d7fdf 31 0xf3b23382835143441330f2f2d2e01271e230a221c1d0810100d5a1b013602]⟩,⟨2,0x1af1db432a558d2e1fcfa,0x1000100210100,[.raw 2 0x1fdfddf 32 0x12f027d3b3234193319300428012702de23461f461d0a190a0d01960301c819]⟩,⟨2,0x1f76a8c397b4fb0b5b4aa,0x110101010201,[.raw 2 0x35dddfd 35 0x8b33508b32f042a1128042603d62102ac1d01821c281a01821801820e0ea117013b02]⟩,⟨2,0x1ff482d6d94fc6f627caa,0x112101010001,[.raw 2 0x35dddfd 27 0x5390f350a340530052d0a2c0e1d02180211020d14031e17013b02]⟩,⟨2,0xa7b7e72dcfa39fa3553e,0x110101201110,[.raw 2 0x35ddf57 23 0x53b0a380a370530052e1e23041f061d1e030f13013102]⟩,⟨2,0x168221358f203c725c27c,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1390201350203020106]⟩,⟨2,0xa29f632ae2c49346a78e,0x1001010210001,[.raw 2 0x1f77dfd 23 0x13102053b0a380a370530052e1e23041f061d1e030f13]⟩,⟨2,0x48aef40f73192153ea14,0x1011010200011,[.raw 2 0x1d77ff5 27 0x134020104053b05370a3505330f300a2c052b0421022004191915]⟩,⟨2,0x279478f43ac17a2ff6760,0x2001010110001,[.raw 2 0x3f775fd 8 0x131020137020304]⟩,⟨2,0x82c0e67a7cb6414bfd70,0x1001001211011,[.raw 2 0x1f7dd75 31 0x136020f3b23382835143441330f2f2d2e01271e230a221c1d0810100d5a1b]⟩,⟨2,0x164c9a0e81faa8a3d5a24,0x111011200011,[.raw 2 0x3575ff5 39 0x1e13503903406d2330129222710b42301fa1f04ce1d5a1c02d41901b41601aa0d0da419012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t835.length) := [(0x531ca18c306750099590,1,42),(0x5a0ee57c3fe4f2305b6d2,3,38),(0xae1ab65dc8c8d3c18ac6,3,40),(0xea5ebb7f5cbdb4e48b6e,3,42),(0x1cf6b9e2080d03b939860,13,14),(0x19bdb710bddb6824eded0,13,18),(0xf88c5b363149dbe3d8a8,13,19),(0x197600eea353a2fe053e0,13,35),(0xd23dbcec54f9d5480200,14,14),(0x106024308d6d7caaee8e0,14,25),(0xf9db38eafe2e343ad41cc,14,35),(0x2e93d4384bbfb0af8feb4,14,55),(0x28149341a6f3ce5d952fe,14,59),(0x37b577eab7a643f7cb7da,15,43),(0x60a5d2641937fba31fe0a,15,55),(0x39c4a568cbaaf434ba6ac,16,53),(0x213b2853a4885d4a2f8bc,17,25),(0x13bd0fcc42660c00e45a0,18,32),(0x4abc82c89954c52a2b3ba,18,43),(0x49a979107e1426cd6750e,19,44),(0x8e0e4720c02152d5db70,20,25),(0x14e4f25cecfbd4747971e,20,51),(0x316bc5e7c32f591a31ad2,20,56),(0x56f5d77b73aab47003b0,21,25),(0xba94fd47447016c8f5b4,21,31),(0xb0ce6ac7e4ea01c2a5c4,22,26),(0x16ac6e806a9d9ca39ebac,22,53),(0xbf6df1ef47d5f720956c,23,25),(0xe8e459d8716185c5c35a,23,57),(0x616002ee24e2a9b14193c,24,35),(0x4403fbd6778b9a12636e,24,51),(0xc47e1a3564510c011d6,25,39),(0x2d22cce867284e922402a,25,57),(0x2e63b49036d14184a2c0c,26,59),(0x265a44746333d40fc5f40,28,29),(0x52e919f929c905c179b04,29,29),(0x5c3c0742b9e7ca26f2dcc,29,32),(0xc8a990aeb5edf4f7d146,29,39),(0xb1cabae7665ee1788b30,29,41),(0x4ff32b13728b11ab01216,29,48),(0x21b6c743ee4de43471b00,31,32),(0x26e12cfb4d8d076e6575e,31,53),(0x196340d9eb6989427fe88,32,33),(0x5fca267fb6203f08bf548,32,50),(0xe2dad857c6657b5735ce,32,55),(0x38bb0d7a430ee53f3d0a8,33,35),(0xe011782131194183e02,33,42),(0xced9b2a3f52c051864a8a,33,53),(0x31383c9a00cfc0c2d30fc,33,54),(0x4060edef7af36de917306,35,38),(0x18bf3b1b321934d964f46,35,40),(0x5afe30f08e25fa978050,36,38),(0x35e2e91368b3d6978738,36,40),(0x86966f6878ea489c568f,38,51),(0x1180bffe60220bb13bb2,38,54),(0x6b383c7db06d76d4a3c7,38,55),(0x25b1950690d447591a3ce,38,56),(0x6b925c04f0b7be2e6cb,39,39),(0xb90f553c08a3d7bca754,39,46),(0x2e07e307528245dbf0a3,39,53),(0xc968d004089723662be,39,57),(0xef99b3969f5e7264985,39,59),(0x10059aa811a6516e9a8b,40,44),(0x1f122641d70fceb8cd53,40,46),(0x45a6645d58031cb8af4,40,48),(0xd03631eba37327b91d0d,40,52),(0xa41226d81ce7965e9cd7,40,53),(0x1baa1be90f62485896a0,40,57),(0x380c96301d6c01ba3002,41,44),(0xed497200ca09012ecd21,41,47),(0x5d0c3c917833a7bec22b,41,52),(0x1cd3564dd7228ce527a2e,41,53),(0x3ec4338de95711ecdea5,42,53),(0xe2ece930895dbbc7d012,42,59)]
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
theorem conclusion : AffineWireTree.Solves t835 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N835

namespace W113Vega13.C00.N836
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t836
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t836.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xd5523aa7238573a0eca24,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c02013a0209020706]⟩,⟨2,0x2eebfdb5102b66e5bdce14,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12f02013502090203020108]⟩,⟨2,0x45e1d902e605c04377c8a4,0x100100211100,[.raw 2 0x37dfd5f 32 0x12b0201fa3a643601c83401af2e06280e27281f01aa193c166415460d068717]⟩,⟨2,0xc5b3214cb27f5bae26a52,0x111201010001,[.raw 2 0x357ddfd 31 0x5390f350a340530052d0a2c0e1d02180211020d14031e1701380203020106]⟩,⟨2,0x2115970328f1d15f2ef1a,0x110101001112,[.raw 2 0x35ddf57 10 0x13a0203020206013102]⟩,⟨2,0x537b9940830e630bd9348,0x1000210100100,[.raw 2 0x1ff77df 17 0x13802012801270a21181d0a1a46033c0d]⟩,⟨2,0x36cc204c457a1cf682b10c,0x1000210101100,[.raw 2 0x1ff775f 24 0x138020304012a01290128012701261421461d141a01af11]⟩,⟨2,0xb73dbfdfb060ffee33150,0x1001210100100,[.raw 2 0x1f777df 25 0x1380209040a3a052e052b0a240221021d0219040d28031413]⟩,⟨2,0x14d4493c8c1f97958e8540,0x110101000112,[.raw 2 0x35ddfd7 10 0x13a0202040131020304]⟩,⟨2,0x2b9030b8d48bbb39155c6c,0x110201010011,[.raw 2 0x35fddf5 25 0xa3a052e052b0a240221021d0219040d141101380209020306]⟩,⟨2,0x3631e734f575fa7aa186a,0x110201011011,[.raw 2 0x35fdd75 25 0xa3a052e052b0a240221021d0219040d280314130138020904]⟩,⟨2,0xe95225bb4efc389b1270,0x1000100210100,[.raw 2 0x1fdfddf 32 0x12f0205352d3432332330022701b423201f281d14191016100d01d203018719]⟩,⟨2,0x1a12ea197fbcde698b77c,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x263911af931db2743bb51c,0x110101000012,[.raw 2 0x35ddff7 27 0x13a022d3523320a31052e01261e1a041802160411020d14035a17]⟩,⟨2,0x268dc680bbb0b193b99982,0x1001010110102,[.raw 2 0x1f775df 34 0x69357331462f0a2b012a01261c1d341a12180e1604150e11040e01dc1b013a020304]⟩,⟨2,0x77851e6ddc95a9b838bfa,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0xbe1f966124839201e8894,0x110011001211,[.raw 2 0x35f5f75 12 0x1350203020106012f020904]⟩,⟨2,0xee8ab2f8808b5d20e13d0,0x110012000111,[.raw 2 0x35f7fd5 10 0x1350201040139020304]⟩,⟨2,0x5e3f568c3985a518fe04,0x110012001111,[.raw 2 0x35f7f55 10 0x1350203020106013902]⟩,⟨2,0xc28c7d947955487fab26e,0x110101200100,[.raw 2 0x35ddfdf 35 0x233a2d3505341930282f142e0a2b02271e23061d021604150211461b01310203020106]⟩,⟨2,0x25175b53b5dbcc24652300,0x110101200110,[.raw 2 0x35ddfd7 33 0x193a0a351e2f0a2e0a2b02273c230621021e061d061b04191401371b0131020304]⟩,⟨2,0x89022367b05847835e5bc,0x111011200011,[.raw 2 0x3575ff5 34 0x463a5f352d3401aa334130042701f0231c1e601d0c1c44194c16300d02cf1b012c02]⟩,⟨2,0xdf19320182420bd418b7a,0x101101211000,[.raw 2 0x375dd7f 25 0x130020a3a0a380535052e052c0a23021a0416040d0a010f15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t836.length) := [(0x1b59250a0c8b17cc5a96fe,3,38),(0x23b0aa0196c1dd27aa8570,3,40),(0x1cff7201ac068407dee40,3,41),(0x1a727a71ca19dca270acac,13,17),(0x24971cf389face66f79e98,13,35),(0x4ab78902d5738755496d18,13,43),(0xda57213fbb249940df6a96,13,44),(0x410cc1d98abbb31ab90de6,13,51),(0x5cfa0bd867528bb92e2f72,13,54),(0x34b491f6e021dc863f9cac,14,14),(0x18bcb16196d0928b5ed20c,14,22),(0x1eb495cd59d0c34e339b0,14,39),(0x63ee9c5c10cdd8fb6d0526,14,43),(0x27bac1df5bebff95702654,16,43),(0xfedd65a62e3abf1c46064,16,53),(0x6572ece517def4f4cbff22,16,55),(0x8b02b7d820326500551380,17,43),(0x3bd6167b595583eb1f1b54,19,35),(0xb3998ec3bb2af114dc1a14,20,35),(0x5defc1066f4b600af6237e,20,46),(0x321fe21d4908925b49ccc2,20,53),(0x48e84e20e41a85ad6f5be,21,39),(0x1ad0c4b2fde0ba818201a4,22,46),(0x2934ef2c25bb009bfa8804,23,46),(0x940ffae3d0e76e32112688,24,51),(0x74a7d693ccec4e0bf5c50a,24,52),(0x4afe159191f47323cea542,24,58),(0x260b3eeafe3a0946bd63b0,25,25),(0x33b92724483138e7a5948,25,39),(0x23f2f25483c03b18860232,25,46),(0x7c3160aa03ba176ac53a76,25,52),(0x7b02396fc0a72c93af38f6,25,58),(0x91419526b9dc4355ce50dc,26,35),(0x22c8a774f74c389b57d39c,26,55),(0x229cc817900d3cfac7c18,27,39),(0x20b915f7603f72145e1430,27,58),(0x4c189d72093a973f7af038,29,29),(0x66ab891784d6226fac2a2,29,39),(0x88d4779b88472179780444,29,48),(0x50fad93ea4aee9c82594dc,29,52),(0x2fce4e1dc1381f418c46aa,29,53),(0x85cc213ceeb62e225ce860,29,58),(0x136a3f6496f09c7f96cb6a,30,58),(0x5c148a728f79adcb351ac,31,39),(0x19849b0fbf833eb5fba2708,33,35),(0x176c1803c83ba0fc3cd3f0,33,51),(0x1a81bfd82f91829915d3da8,33,58),(0xb8794449b71cc0c22adb6,35,41),(0xb37523d7d92fd52049142,35,42),(0x5e5cd5468556394a9da1,38,39),(0xb372a004f1bf0b7938021,38,44),(0x112cee26b12a2a3a57886,38,51),(0x620e6f7be384aaee47e4d,38,56),(0xa56779453137f65d8f7f4,38,57),(0x100bff2f4b6ee4458c7075,38,58),(0x4f930d922892639df737,39,39),(0x19278c0a2cc99edfb5f8,39,42),(0x166983ea3606f97f5da77,39,53),(0x23b2dafbaf1c25690c7cc,39,55),(0x3cc6ee08175fa8f409525,40,53),(0xede38507c73002962a528,41,53),(0xfdde5f82901967d2885c0,42,46),(0x9ec52d865f9145786848b,42,53),(0x18e6aadc9879f3da90b8de2,43,43),(0x52d717d2f980ad62ccda7d,43,55),(0xdb9b746ef80c3cf48b8e5a,45,53),(0x6d24cc079d0c6e86524960,46,50),(0x2a89f0992652211d1723cb,46,56),(0x8a033cef98efecb295af42,57,57)]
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
theorem conclusion : AffineWireTree.Solves t836 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N836

namespace W113Vega13.C00.N842
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t842
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t842.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0xd8c64f791ff51ffdf9b8b2,0x1001010100120,[.raw 2 0x1f777df 8 0x13c020139022404]⟩,⟨2,0x6edeb0c408755fa5152d898,0x1002010100110,[.raw 2 0x1ff77d7 25 0x13c02053a0f350a3405300a2c0e1d02180211020d46031915]⟩,⟨2,0x5d685670132042e9a32aa8c,0x1001010101210,[.raw 2 0x1f77777 37 0x13c02030408b33508b32f042a1128042603d62102ac1d01821c281a01821801820e0ea117]⟩,⟨2,0x355f864214cbfc826a1ff58c,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x17325327b93753024eb87b14,0x1000110201100,[.raw 2 0x1fd7f5f 19 0x13a021939012a012978230a20181d0a1a550f]⟩,⟨2,0xbbf871ccafd6082ffe35174,0x1001210100100,[.raw 2 0x1f777df 21 0xa3c0f3a05350534061d021802110f0f0139022404]⟩,⟨2,0x10c4d0a3aecfbe6c8985fa8,0x100100121100,[.raw 2 0x37df75f 8 0x12b02013b020a04]⟩,⟨2,0xeba5a52afbad4593e85efc,0x1001010200110,[.raw 2 0x1f77fd7 29 0x13c021439053705350a34022801aa24782314210620181c0412018c17]⟩,⟨2,0x4c8727e15dbb78f493eef06,0x1000200110100,[.raw 2 0x1fff5df 33 0x12f0201af3b643964374b344b336432322d02280d276e1f641d1410640303901b]⟩,⟨2,0x69e059caf82efdfd7a67488,0x1000100210100,[.raw 2 0x1fdfddf 33 0x12f0203db3903db3701c834012a0a2901281c2707b62302981f0a165a1307b617]⟩,⟨2,0x12c17fdb5cba6756e2969f60,0x1001020100110,[.raw 2 0x1f7f7d7 21 0x13c020a3a053705350a240220041d040d14030a11]⟩,⟨2,0x2ab19bc3ebe0ebed67d1c4c,0x1001020101110,[.raw 2 0x1f7f757 21 0x13c0203040a3a053705350a240220041d040d0a0f]⟩,⟨2,0x1815dd7dc180f41c3be26aa,0x110100120100,[.raw 2 0x35df7df 27 0x53c05350534052f052e0a2b0220041d0210020d0f15013b020304]⟩,⟨2,0x69bafb72dbeccb3a3159bd6,0x110100121100,[.raw 2 0x35df75f 23 0x53905340a2e0f2b0220021d0210020f020e1913013b02]⟩,⟨2,0x1bb13152e245e839f9875868,0x1001010100102,[.raw 2 0x1f777df 12 0x13c01350132060139022404]⟩,⟨2,0x27b961b6d20a8f2d2fc31f6,0x112100100,[.raw 2 0x3fd77df 8 0x138020139020c04]⟩,⟨2,0x273f85b5b25304db87c3ec4,0x101110200,[.raw 2 0x3fdd5ff 16 0x1390138012f06013c0139012d020c08]⟩,⟨2,0x4a3d8929d83432d85c735d8,0x112101010001,[.raw 2 0x35dddfd 27 0x53a0f350a3405300a2c0e1d02180211020d14031915013c020304]⟩,⟨2,0x9162b3aa0cff1cbfb4168ca,0x110101011021,[.raw 2 0x35ddd7d 8 0x139022404013c02]⟩,⟨2,0x23c1cd62a07aaf710cfc2bc,0x1011011200011,[.raw 2 0x1d75ff5 29 0x53b0a390a360a351934052e01271e24021d0619041514012819012b02]⟩,⟨2,0x3e3cbf2bcf28e7273c595ee,0x110101010201,[.raw 2 0x35dddfd 37 0x8b33508b32f042a1128042603d62102ac1d01821c281a01821801820e0ea117013c020304]⟩,⟨2,0x224f206186a1ed0965d1980,0x110121010001,[.raw 2 0x35dddfd 21 0xa3a053705350a240220041d040d0a0f013c020304]⟩,⟨2,0x674f92ab65820afa60b5fee,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1350134012c040108013002]⟩,⟨2,0xb7cc49f6139258f10b3ca2c,0x111011200011,[.raw 2 0x3575ff5 32 0x1e13901fa3401fa33042a012702ac230a1f5a1e6e1d6419320e03f417012c02]⟩,⟨2,0x496d6d23c7f71f30c40cd08,0x1101011020011,[.raw 2 0x1775ff5 8 0x13b020b04012e02]⟩,⟨2,0x422440c283957cc6066e2c8,0x1111010001211,[.raw 2 0x1577f75 16 0x13c0139012d020c0801390138012f06]⟩,⟨2,0x180dec06c2deeb1dbcd706c,0x1110011000201,[.raw 2 0x15f5ffd 27 0x135020c04323c05381e37052e232c052b01270c21141d32032d15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t842.length) := [(0x71eabb3adf80e0df2c0aba0,3,41),(0x17d8bdd0f97e6eb6f7f064,13,13),(0xb91943c12e64c3bc50b7f6c,13,14),(0x2c049b4ef400dce7422cf964,14,16),(0x2a08d3a97c3ba03fa191fe7c,14,25),(0x1c048898b967bc04c99cb994,14,35),(0x31ec8182b06c4d6bb1532f6,14,53),(0x57c1d55ba0509914b5fbf6a,14,54),(0x7d8a58a5cd9e663ede3adcc,16,31),(0xf6fdcce3ae7acbffb89f940,16,33),(0x731573b815d386e8b63857c,17,19),(0xe5d1bf8c5cee1267caaa9f4,17,47),(0xc3977fcb46a9fac4d7281a8,20,51),(0x1c7e563ea024a626b7918f3e,20,52),(0x25237bace382fb4aae9bc3c,20,56),(0xe5d1bf8c5cee1267caaa9f4,20,58),(0x7027056f092d526347818b4,22,22),(0xd2dbf3303d1f4c32cd62004,22,31),(0x850e32ba6b32e2cb77c6bbc,22,51),(0x10e2403eacc87010206bf18e,23,56),(0x2cd4b3553837c54694d31854,24,35),(0x1611a3a1bc5da98f415eb48,24,39),(0x129715fcb9f2362f1508c9d2,24,51),(0x208eba29bbf26d3fbb74a8c,25,25),(0x122db6467907629e51daa548,25,26),(0x177dca267b9f735d8c5db94,25,59),(0x6510b74820f383c3b8af134,26,51),(0x12802fed041c311724edcd80,26,58),(0x4c568bbaeea28a1d9b81b254,27,35),(0x15f13d4dc3e133fc35893c70,28,29),(0x5e5eb432916e342731348cb4,29,29),(0xa62cc8e08723ccbace3ba38,29,32),(0xaeeaa36af56410833354e76,29,39),(0x3f5eeb6800bcebe6b7d021ac,29,56),(0xa49f09a03d5e17a854c42e6,30,58),(0x2bb5d9b3b584fe9b24d40f0,30,59),(0x197e1fa68af2e864801abb4,31,31),(0xe47695f6bc18e5c66f73bd0,32,33),(0xc01561248e344563ced871c,32,47),(0x958f66294e299d12730ec14,33,33),(0x54c0fe822c5bab97c568e148,33,53),(0x1f909ca44d1e0f3e78f33276,35,38),(0x187a48307927076c757475d6,35,42),(0x6a85addf336532e9fcd28a,36,38),(0x4808e61248b90fc1a74f5a1,38,53),(0x10d87d0e183e413704a1657,38,54),(0x1cea4eeffd78b0bbcd2de3e4,38,58),(0x30d6fcef63770117c62110,39,39),(0x4963ee2c3e919be2c490198,39,59),(0x7b6c31c19eb72ff325542d,40,53),(0xc12c4d4aef9c53f1cdb241,40,55),(0x7db5a2d33dfc69f8eab974,40,56),(0xef460f8c92f45f45f3c8405,40,57),(0xdd6868156b34f830286f8a1,41,44),(0x10270a3dd5d9711e128abe,41,52),(0x6d0a46813da6c38f8ebbe18,41,53),(0xcb64ae384d78344c1ccc5,41,54),(0xaac615f342d7b9e0b3df2db,41,55),(0xf9083fd3c1ba361510d6dc,41,58),(0x2732a263162603ead98b62e,42,47),(0x4a94f025e1d7890b25f11a4,42,52),(0x807f3d140254a537dcf7010,42,53),(0x66a6877fce713072a5bb8e,42,54),(0x7869e0f2870e73f20721db9,42,58),(0xf4fd0b1b69d151c8c0a5ad,42,60)]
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
theorem conclusion : AffineWireTree.Solves t842 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N842

namespace W113Vega13.C00.N845
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t845
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t845.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xe21f17ebfcdd6fa37b42,0x1000100110200,[.raw 2 0x1fdf5ff 19 0x12f020f3905380533021f02180216040e0f0f]⟩,⟨2,0x8aed59b58eb66922ce0e,0x1000200111100,[.raw 2 0x1fff55f 25 0x12c02323b193719341933192d012a01290327141f281d7d15]⟩,⟨2,0x5dc6e3a301365fd8e4dc,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x12f02090401350203020106]⟩,⟨2,0xaf998f80dee3db5454a2,0x1000100210100,[.raw 2 0x1fdfddf 33 0x12f0203db3903db3701c834012a0b291c2707b62302981f0a1650130a1207b617]⟩,⟨2,0x319b9ed3f2a1d44b8afa,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b02053b0a390a360a351934052e01271e24021d0619041514012819]⟩,⟨2,0x13606d67299d2f1572fde,0x1000120101100,[.raw 2 0x1fdf75f 27 0x13a02193b32373235192e192b0227061e1a1d061a240d46017317]⟩,⟨2,0x10d97bc55c4715381ff8c,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x59721e255e1988654d40,0x1000210101110,[.raw 2 0x1ff7757 33 0x13a020104553d233c3c355f340a30192f232e552d022601961d101c3011039019]⟩,⟨2,0xf72838e5b5172f6a376,0x1000100110210,[.raw 2 0x1fdf5f7 12 0x12f02010401350209020306]⟩,⟨2,0x705cc0ff496dec2e4b0,0x1001100110210,[.raw 2 0x1f5f5f7 12 0x12f02090201060135020304]⟩,⟨2,0x1168861ca1af68fa0e2c,0x1000100120110,[.raw 2 0x1fdf7d7 31 0x12f020104193d0f3c2d3923370f350a330a2e0f2d01270126021f0c0d5019]⟩,⟨2,0x249a1abdaf1f862296386,0x100101210000,[.raw 2 0x37dddff 22 0x13e02012a01290128012701261421141a461601af11]⟩,⟨2,0xf2d483d81511d4925086,0x1001100111002,[.raw 2 0x1f5f57f 8 0x132020135020104]⟩,⟨2,0x2bfafe692ca0dd8c324,0x1001100111012,[.raw 2 0x1f5f577 8 0x132020104013502]⟩,⟨2,0x71416cf61a48d4d7c1a,0x111001210011,[.raw 2 0x357ddf5 19 0x1939012a012978230a20181d0a1a550f013a02]⟩,⟨2,0x17d2967f6ee3b49b455a,0x111021010011,[.raw 2 0x357ddf5 27 0x193b32373235192e192b0227061e1a1d061a240d46017317013a02]⟩,⟨2,0x848289ea16660ea66f68,0x111001021011,[.raw 2 0x357df75 19 0x13902053805370f2f021f02180210040d0f0f]⟩,⟨2,0x821c699c3547c8270810,0x100201111000,[.raw 2 0x37fd57f 23 0x13e020304053b053a052f052d041d02160214020e0a11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t845.length) := [(0x91bae3e2ea2eb633170e,1,41),(0x4ed4552d7a84bea17bfa,3,38),(0x3732ccad3b177ed58adc,3,41),(0xf99dd2f0304385ad9264,13,13),(0x8dd131d80d81fc623cbd4,13,35),(0x7514a4be6a9edbfeffa4,14,14),(0x93724baf2723c63ae7a,14,39),(0x8b1890c53c642937442a,14,53),(0x573df5e5313dcce5e92a,14,61),(0x14d4f84f7bd4b241ad97e,15,58),(0xecadbd147a61b57979a,15,62),(0x62b0d40d17c81db1448,16,16),(0xf74ae00f933dd33132ca,16,46),(0x761d71cdc99e2cc94250,18,43),(0x15d5beb6a8d13920aa74c,19,43),(0x151a95331fb296611e82c,19,44),(0x1a6d587c4422a0147706c,20,22),(0xddf711ec8b7870be01c0,20,46),(0x2fb6e9000dae937490446,20,55),(0x1f210b71bbb533062f8de,21,47),(0x16a273f6c525b63329078,22,22),(0x3890611348824dc4e9028,22,29),(0x189bca6a569ef43892b3e,22,46),(0xe0d6b4ceb1a98a87cfe6,22,47),(0x1a1d1bdf4839cb948b376,23,47),(0x2c87f986e752fbe414768,23,55),(0x315c63e4db4fac63ce278,24,35),(0x907e9c586176d3f60ff4,24,62),(0x66110b5af9d5bed97482,25,61),(0x21f88c4efc66f054d5974,26,44),(0x2139692d30ec885cc0dbc,26,47),(0x3484f08cddbdd3b4fe38a,26,58),(0x1451cd32b2cf5f5de107e,27,55),(0x56c7fa93a81869c2aff2,27,56),(0x977e2b2ba616f71513c0,28,44),(0x2f789de6e5755a4eb22bc,29,29),(0x626c9943f54b70bb0e24,29,30),(0x2a500d0dbadb13375e06,29,39),(0x794ad3b87b8ac2c4bb160,29,43),(0x4bdd5e8f8c5d9d2892c4,29,46),(0xeda2cc98ea0c64b1a110,29,54),(0x44a18ac64c0ed55f267c,29,55),(0x8e08c9ddd9e356eab7ab0,29,56),(0x8404523a3f257c822e4b4,30,58),(0x76806b5e502a2e796d50,31,46),(0x59c39fdcc5d1b933154a,31,51),(0x74092aa8e0162d9b082e,31,62),(0x2d6e14d641dbbed47562a,33,57),(0x171c4c0a726bdc21d9ae8,33,62),(0x255737f8ad25143d6469,38,44),(0x29f1bcd54be0115d0570,38,58),(0x7750848a812b8cc4b846,38,62),(0x1a83b473f39265ccec8,39,39),(0xe16c3fdca506d18af2e,39,43),(0x5e6fb1464619fbcd682c,39,47),(0xe02ac950fd617544fe9,39,56),(0x6f2518073cbe75d12f79,39,57),(0x212a4be08be0def5b8aa,39,59),(0x27a470c1c17ba62abce8,39,61),(0x3ce7dc2c37716db30559,40,47),(0x12b2824a0f1129447fbb,40,53),(0x113384c8cf407978384d,40,57),(0x1789e3940d199e82eef,40,62),(0x4deccff5117accd1f24d,41,44),(0x2d74c9de42f56067ffb1,41,55),(0xaabddf908b8af663b29b,41,57),(0x21b2a86bc46073db17e6,41,62),(0x16fa6cb5e5908820a9ee,42,55),(0x51c20d124e2b4383e880,42,56),(0x4db26811df30c1c679a79,46,50),(0x283f870b1dea3db70fc75,46,60),(0x2b01712c54a35f002b23e,50,55),(0x146619220cb0654f7672e,51,51),(0xe045db4ba5fee606810e,60,60)]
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
theorem conclusion : AffineWireTree.Solves t845 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N845

namespace W113Vega13.C00.N847
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t847
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t847.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x51a22e1e1497d312f8e2,0x1000200111100,[.raw 2 0x1fff55f 25 0x12c02323b193719341933192d012a01290327141f281d7d15]⟩,⟨2,0x3fc3b077ccc635556550,0x1000100110200,[.raw 2 0x1fdf5ff 31 0x12f022d3e018c39143819374b3514330427141f141b1e1a0a11080e01d719]⟩,⟨2,0x7dd8a70de4f4f8419bcc,0x100100121100,[.raw 2 0x37df75f 8 0x12b02013b020a04]⟩,⟨2,0x373a008ad7f93f0f7c50,0x1001210100110,[.raw 2 0x1f777d7 29 0x233f0a3b0f3a0a370a362333232f0227101d021a061914013219013c02]⟩,⟨2,0x134d790d39361aebe078e,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x6046fe32455fa12d4cbc,0x110201011001,[.raw 2 0x35fdd7d 29 0x13c02233f0a3b0f3a0a370a362333232f0227101d021a061914013219]⟩,⟨2,0x7f2f1fba87d07ae03802,0x102101111000,[.raw 2 0x37dd57f 6 0x13002013f02]⟩,⟨2,0x6a73acb89c2546494ee,0x101101211010,[.raw 2 0x375dd77 19 0x130020104013f01350134012c02240223020d]⟩,⟨2,0x2e4c898def7da41792c0,0x1001100111012,[.raw 2 0x1f5f577 8 0x132020104013502]⟩,⟨2,0x15ebfbe372b7f53b51c6,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13f02013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t847.length) := [(0x9905ba565a2bcd894dbc,1,26),(0x3c7ede61e3b63d1bae60,3,40),(0x96929206f32f3b9aec9e,3,41),(0x96c3b7fc473775b56000,13,35),(0x707846255c7cc7b58278,13,61),(0x102a1775ab51dbfa6e0b0,14,35),(0x97ff820b5b46ade7684a,16,55),(0x3b1ac235bd91b65b827e,16,56),(0xb824a4ea4ae0dd2c662,17,43),(0x7082c1be41b02a1ea2aa,18,43),(0x45f4de69f117130c56ea,18,53),(0xb7ede64be3ae15b17dec,18,57),(0x4768ec2c2dd30cf0b5f38,20,35),(0x484b1ebb8ca57a78b706,21,47),(0x4e1a73f3299ec93af17c,22,22),(0x475f84d010c07068dfbc,22,29),(0x8fe6266b65626e5cc24,22,31),(0x660040dafb5aa18b7986,22,46),(0x2d8db1830814b21e4a10,22,54),(0xeb0a4907f13ac9c70e20,22,56),(0x2134cc4a39e9da0d4ac14,23,35),(0x2cf73296e704afa2481e,23,43),(0x268415b3b910c416935e,23,44),(0xa6a0c9ef0e25d7984c6e,23,58),(0xaebb846afdcd7157b7e6,24,51),(0x1ae07cbabc5896b7d3e92,24,58),(0xf86150dd39f903be7422,25,47),(0x4927c3a3946f8b28526e,25,55),(0xdba5d20831d3e3a6c918,25,59),(0x1560021739ceff9bb0112,25,61),(0x70f1f1e54d48a4954358,26,44),(0x1e832f94ab2cfbe31b4,26,58),(0x106e6fb5ca88506d8749c,27,35),(0x56098e628dab554ae208,27,57),(0x98f98e6354902f257030,28,29),(0x13c476dcd8e2f0b567934,29,29),(0x216f855305c57febdbbc,29,39),(0x1c6a3a10c37274d1b0ce6,29,46),(0x2ce72239f650e11a8964,29,51),(0x195ecd48f0535281c1c28,29,55),(0x431e15ddfb3be6eee933e,29,56),(0x14b3238f96f92c116d108,29,57),(0x2678b400e4624e14fa0da,30,58),(0x7568b49a6757c377c74,31,31),(0x720caf9151e32389395c,31,51),(0x76df3e5d836216ba161e,31,56),(0x10652b2e3b547b150b01a,32,58),(0x87efcc7a586a21701a8c,33,35),(0x2278c29f35e454f662ec8,33,43),(0x10854ba1667336c407ba,33,51),(0x8d346d20e3ce44b8eac0,33,54),(0x3cb1a4ffcba95b067786,35,38),(0x2f0a0c615f81106f290e,35,41),(0x644984dd994b61afc4d,38,47),(0x7d192dde72da91b27b0,38,51),(0x41230101f1511c5be71b,38,58),(0x20ae0b1215a4374d699,39,39),(0x385af5eedb854a0d32fb,39,43),(0x1e5c9da2f67cbe58506,39,46),(0x1106897345f74ea356c1,39,51),(0x62e25e3864af772ded0,39,56),(0x1ed1939169d29d68f787,39,57),(0x62f02fa65c8f83714c5e,39,59),(0x2f3364c0a933b0ef7be3,39,63),(0x1848a523dbdcb7b7286a,40,44),(0x5e0fa3b6000135399c1,40,57),(0x7b8c395fed59d32a22a,41,44),(0x39f6198cd5cb5235286,41,55),(0x91273aec85f3dd31b84,41,58),(0xc603000fc7ffc439eb3,42,44),(0x1bf271b9b92db416fba5,42,47),(0x15c3db4d00a3dbe39c3f,42,56),(0x1fd295c5e97267066c9d,42,57),(0x33dddae8f71f9e4273abf,43,48),(0x1f1a6a1155df467d51196,43,59),(0x112713009c316160a3d60,45,54),(0x147c30e2020e1d5e64828,46,54),(0x173da2b96c8672c9aafed,51,59),(0x3fecf4a40b3e2ab1a970,52,52),(0x1928e8a95c7874fd1cbea,52,56),(0x23b60f93d3119fa5d1bb8,53,53),(0x10e34e9ec08943fb61174,55,55)]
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
theorem conclusion : AffineWireTree.Solves t847 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N847

namespace W113Vega13.C00.N848
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t848
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t848.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xc02bfec51893ef75707e,0x100100111200,[.raw 2 0x37df57f 32 0x12b026e3e053d0a3c4b3b0a381e365535412f0a2e042702211a1d141501aa1b]⟩,⟨2,0x163a1de6a3ddcc54913d0,0x1000100110200,[.raw 2 0x1fdf5ff 31 0x12f022d3e018c39143819374b3514330427141f141b1e1a0a11080e01d719]⟩,⟨2,0x1af5d6239aaeb65db74b0,0x1000200110100,[.raw 2 0x1fff5df 37 0x12f02323f01fa3b019639019637643432330196327d2d01281327018c1f781d1e10048d1b]⟩,⟨2,0x3050c06d2a028e9a5f6c2,0x1000100210100,[.raw 2 0x1fdfddf 33 0x12f0203db3903db3701c834012a0b291c2707b62302981f0a1650130a1207b617]⟩,⟨2,0xeae64c2b520dffcce57c,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x12f02090401350203020106]⟩,⟨2,0x560d5587174fa9207ec8,0x1000210101110,[.raw 2 0x1ff7757 33 0x13a020104553d233c3c355f340a30192f232e552d022601961d101c3011039019]⟩,⟨2,0x3f3250d8541ed3236d5d8,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x2beea296b9ac528ffb842,0x1000120101110,[.raw 2 0x1fdf757 32 0x13a0201044b3d193964377d3519341933322e322b03270226321d3c0d01fa19]⟩,⟨2,0x4694974902c0164c79ae,0x1001100110210,[.raw 2 0x1f5f5f7 27 0xa3e053b0f370536232f0a2b0127081d040e1e0119150135020304]⟩,⟨2,0x2b4d2f17df8e6606d8cba,0x100102111000,[.raw 2 0x37df57f 32 0x13f026e3e053d0a3c4b3b0a381e365535412f0a2e042702211a1d141501aa1b]⟩,⟨2,0x272d1e4f6c3402c287c70,0x100101211000,[.raw 2 0x37ddd7f 17 0x13f02052f0a22021b04160215020d0f0d]⟩,⟨2,0x1c0ef43af4e4589c3f488,0x100201111000,[.raw 2 0x37fd57f 27 0x13f02283e1e3b0a3a0534232f192d012a101d041b0a1402104617]⟩,⟨2,0x66ad28e50015efb81056,0x100101112000,[.raw 2 0x37dd5ff 6 0x13f02013e02]⟩,⟨2,0x11afc1817c75d4d0dfb84,0x1001100111002,[.raw 2 0x1f5f57f 8 0x132020135020104]⟩,⟨2,0x88620a9d37c4501f9f2a,0x100121110000,[.raw 2 0x37dd5ff 21 0xa3f0a3805370533052f021d0210060d0f11013e02]⟩,⟨2,0xb941c0037c469c729aa,0x100101211010,[.raw 2 0x37ddd77 32 0x13f02010419373c353c344b2f012a01260e1d061c0a182c160411100e01a019]⟩,⟨2,0x729d4c890f8899874f6c,0x111001021011,[.raw 2 0x357df75 19 0x13902053805370f2f021f02180210040d0f0f]⟩,⟨2,0x3d8e8f1afc806d3d2744,0x111201010001,[.raw 2 0x357ddfd 33 0x553d233c3c355f340a30192f232e552d022601961d101c3011039019013a020104]⟩,⟨2,0xc18daac42251d8b96cba,0x111021010011,[.raw 2 0x357ddf5 27 0x193b32373235192e192b0227061e1a1d061a240d46017317013a02]⟩,⟨2,0x6f9a852b288a29bf8e56,0x1001021010011,[.raw 2 0x1f7ddf5 38 0x13b0203c23703903501e13404f13303902e01e12d102709266e2001a01d141b02e8100dd619]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t848.length) := [(0x22eaa42587a7727cffd18,13,13),(0x3e29d30657e3135b09714,13,35),(0x569c75205fd2763d40b0,13,52),(0x1ea85119f9d0261c251e,14,39),(0x97e9991b1e329851c575e,14,57),(0x804f91c18bc0da07af09a,14,61),(0x127d9e753eed8981dbf0,16,16),(0x378b77086a73f885c0852,16,46),(0x49711455655fbff50de0a,16,62),(0x5a7d19d90fcfbc7f976f4,18,43),(0x27c9cc6fb07888610bbe,18,57),(0xd3ae2c2319675e57d8c18,20,55),(0x8fc694945b7ab6426eaf2,21,47),(0x8953db35a8c4c482cc800,22,29),(0x7999a87cdc964995d2930,22,46),(0x72772e332daf4ca21632,22,62),(0x13720b61a8818e4fee0e4,23,47),(0x7c52a675a5125ecf43870,23,55),(0xe41d8adbdcbaa68322ea,23,63),(0x3c41783b66d6435a857bc,24,35),(0x16fdc8a7a5785a89e4e68,24,43),(0x2b3c1b63bb07ddd08f316,24,63),(0x2550aaf2f952de3c8b590,25,47),(0x47e5ad94b241b69717c08,26,44),(0x2c596a936ce12cdf6a076,26,58),(0x48845d4d470b23948d6ea,27,63),(0xb7c49c6e1f15fbbcfe64,28,29),(0x9ceab75816b322fcd5690,29,29),(0x37f3d2c924d59a7e45038,29,32),(0x84dfab4d825899f64638,29,33),(0x272c370b62cd1b8a3b94,29,39),(0x9ee27cc6b70cc04d925fe,29,43),(0x490456ce90c45239138aa,29,48),(0x37399e58ffd0711cbc5fa,29,54),(0x1448284fa76f66b1b1960a,29,56),(0x3b8f4717e1d20c8644776,30,58),(0x20343c12032092520425e,31,46),(0x87e99249c48d2c75cef68,31,51),(0x25285baa9f9e6080d1e1c,31,52),(0x11489e21467b28415b9fc,31,55),(0x7e45ccb9305ea0fee5876,32,58),(0x73bfb1afe81ceaa35168,33,57),(0x27ee7f0ab6b8359f58a1e,33,60),(0x7e35ab297d420385e80fa,33,63),(0x1fda0388178dd90ef0bca,35,40),(0x5aa8075139f236e1fea6,35,41),(0x4430cf491662dc1161b3,38,44),(0x4d792b3d37162b21b11b,38,58),(0xdf1da3c6aeb089a974ca,38,63),(0x38dd16910a044b0ad62,39,39),(0x113698e7879e61bcd63b,39,43),(0xc786b51631ad26651c64,39,47),(0x1566e64b6d10e8025170,39,56),(0x10ee0c9e8ad7d7a6af40,39,57),(0x25dfd39c389bb0826994,39,62),(0x8ba0fa5f433ca3a0bf32,40,44),(0x2d48840009686d61b0b0,40,53),(0x2dc9dc13dc7e350f8449,40,57),(0xa951b07f2d42bf101641,41,44),(0x380d8fed7ad7d8912fd8,41,55),(0x1ff9ec8f14936836a2d,41,58),(0x117b94d05d3d0a4c42e3b,41,63),(0x24e75b63e181510857c9,42,44),(0x12f8ea0e970e31fe6804a,42,56),(0xd7ede05a21d46e8da37,42,57),(0x2b453d1888dbdcdc71893,42,62),(0x90287bf24a433418cba5b,43,50),(0xc078dbd3c67ac6827f800,46,50),(0x3930c3fcf98a808d119fb,46,52),(0x7df42a727924131d64979,50,55),(0x33abf18b5275fcb0ba19a,52,59),(0x4ff7a623eb1726e6ed497,56,56)]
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
theorem conclusion : AffineWireTree.Solves t848 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N848

namespace W113Vega13.C00.N849
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t849
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t849.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x310b0c29bbe612b9d038,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c02193b32373235192e192b0227061e1a1d061a240d46017317]⟩,⟨2,0x3dca51d4ad853617427a,0x1000100111200,[.raw 2 0x1fdf57f 21 0x12c020539053805370533052e021d080e0a010f11]⟩,⟨2,0x11254242d4e0018a8332,0x1000100110200,[.raw 2 0x1fdf5ff 19 0x12f020f3905380533021f02180216040e0f0f]⟩,⟨2,0x504abd53ce932211bd10,0x1000100120100,[.raw 2 0x1fdf7df 17 0x12f020a390537021f021e0218040d0f0d]⟩,⟨2,0xb7e45363310bc472b670,0x1000120101100,[.raw 2 0x1fdf75f 27 0x13a02193b32373235192e192b0227061e1a1d061a240d46017317]⟩,⟨2,0xfb0f672856d16619af4,0x1000200110100,[.raw 2 0x1fff5df 37 0x12f02323c01fa3b019639019637643464330196324b2d01281327018c1f781d1e10048d1b]⟩,⟨2,0x16f0355e65725ba53e5a,0x1001100110200,[.raw 2 0x1f5f5ff 14 0x12f020904013a01390135020108]⟩,⟨2,0x2bca00899802838113c4,0x1001010210001,[.raw 2 0x1f77dfd 39 0x131020bc33d02c53c02c538058a3603db3501962f012a3b27028e21018c203c1d01c81910e619]⟩,⟨2,0x2a2d15597eef29e7a380,0x101101211000,[.raw 2 0x375dd7f 12 0x1300201350134012c040108]⟩,⟨2,0x296b67eb4555b952d80c,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1350134012c040108013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t849.length) := [(0x8cf7f43ec136bf02002,9,39),(0x4a63b1c5f2a1e19722780,13,35),(0xc3be3cd2bb9ca69f99e0,15,35),(0x38104804da511df2afd4,15,58),(0xface7f50e6e485c6614c,17,47),(0x233e85764d73800870c,17,54),(0x33e0880b4902500ce296,18,44),(0x650b46b77e94f7a7da90,18,53),(0x1813129bf4fce628b23c,18,56),(0x60940f442b9a918e4be,18,57),(0x5ad5caad2f0862232476,19,57),(0xbd78d6c1cb39afc5dcc,20,47),(0x537e87b1a02aa9b5e358,22,22),(0x9b6110d84e98bbf0d98e,22,47),(0xbb1643fa7b1e3a33a3e,22,52),(0x85c12c3fe21e47149772,22,56),(0x2917a6d3fe071e2a9584,22,61),(0x9431cbfd8e0bc33f3a8a,23,61),(0x10c6199d6f7a8cf83ac8,24,47),(0x44e64521917addfabc2c,24,54),(0x7d3737e8ae4d3cd3a74,25,35),(0x2f66b041c727023475ba,25,44),(0x3cd2e70a36bb38ae98c4,25,57),(0x23143785e32c81a71950,25,59),(0x7c5ec241de36afb7351a,26,52),(0x130be3badbf0137eb1b1e,26,54),(0xaa23c635619ffb566e88,26,58),(0x3f60ef9233a2c40fb358,26,61),(0x407138284946ec8f051e,28,47),(0x3eff691adc273406acee,28,56),(0x43b6b9af6503a3b80bea,29,52),(0x23b854909484b64c545c4,29,55),(0x145bb1e11f6a765a8072a,29,56),(0x108171ff35af845bdcbaa,29,61),(0x425beb876a23d33b1ee8,30,58),(0x105c845b47b80928553c,31,56),(0x7fe4bf14372d5d587c36,31,61),(0xb8354e8de2d831f4aeb4,32,58),(0x221997527a2db3c4822e,33,52),(0xfe0d00da6ce78105c4a6,33,61),(0x7145ff9324fe4dcae42,35,40),(0x5d7fce657456045023e,35,41),(0xb23f20bf50a9b186420,35,48),(0x9faa6b4cc8a2911361dc,36,36),(0x284a9b38252d9893d3db4,36,46),(0x1106a0fe273bdcf36ab50,36,59),(0x11f5ded06dfe4567520,39,39),(0xb964857d560f0a9e2e2,39,43),(0xc63498fe667c50aa85f,39,47),(0x7328a46f09a0a9382cc,39,48),(0x10751f73ba5965624689,39,53),(0x163ad41216520559504d,39,54),(0x8f35da0bd68b3999d48,39,55),(0x140e00abe6e6dff2ee94,39,56),(0x1701164d863711e0bad5,39,57),(0xdbc98816a62402703ab,40,55),(0x4144bf7b6118b78dd93d,40,57),(0x4587ffee31482cc38b3,41,55),(0x2102b33a7f1b926575d2,41,58),(0x7e17dbec72c74ec8127,41,61),(0x4d6c0fd6ddbcd19f355,42,56),(0x6d3099d1ef0adffc0a,42,57),(0x19ae7f133d171f531e949,43,48),(0x16adc1310d95ed293c2d8,43,54),(0xb5aee3283996dc256df,44,54),(0xb14c64fba0c134c12803,45,61),(0x52f7e1f277a3c560408c,46,46),(0x1195fd905832c4869f67c,46,47),(0x46817e0c9081b1f734a9,46,55),(0xd602385051babd801c10,46,61),(0x4ff93d2692a0e2243309,47,50),(0x14661d654f52cb3dc8c65,50,53),(0x1969497fe4e88daffbae4,50,56),(0x2a657ec0fa1e315ce23db,51,58),(0xb8591e2688bd03bbd9c0,53,53),(0x950f538e962fe383240f,53,54),(0x283f3fd5ef1ac975d582a,53,58),(0x4e3a1707a4dab03e720be,55,58),(0x4dfc38ea44a064596689,55,61),(0x13829be2538872794282f,56,56),(0x9c2fe31b2b449a3ac5b7,59,59),(0x32d12ca01ff5f18773a46,59,60)]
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
theorem conclusion : AffineWireTree.Solves t849 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N849

namespace W113Vega13.C00.N850
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t850
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t850.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x579da715409ccc71968a8,0x1000100121100,[.raw 2 0x1fdf75f 31 0x12c02143914381e371e350f33142e052b0127121d061a0218240d46015f1b]⟩,⟨2,0x2f62a30c16e87eca65f98,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x85d9ac9fce8f9b696f2fc,0x1000120101100,[.raw 2 0x1fdf75f 31 0x13a02143914381e371e350f33142e052b0127121d061a0218240d46015f1b]⟩,⟨2,0x8c9607cf4f844d8db06,0x1000110201100,[.raw 2 0x1fd7f5f 19 0x13a021939012a012978230a20181d0a1a550f]⟩,⟨2,0x16423a41be3ede816a078,0x1000100110200,[.raw 2 0x1fdf5ff 19 0x12f020f3905380533021f02180216040e0f0f]⟩,⟨2,0xeb44452367079fc97d8a,0x1000210101110,[.raw 2 0x1ff7757 27 0x13a020104053a0f350a3405300a2c0e1d02180211020d14031915]⟩,⟨2,0x350bb4b1e4914838e8c72,0x110101200110,[.raw 2 0x35ddfd7 41 0x4a63b02ac3801fa3605a33505d52f022a302704d8240a94235a21039a1d0f9e010bdc190137020c04]⟩,⟨2,0x555febbbd2db62b3b510,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b0201340206020106]⟩,⟨2,0x155888e71f616787ea93c,0x1000200110100,[.raw 2 0x1fff5df 29 0x12f02143a19370a340a330f320227141f1a1d0419040e0a0d50034619]⟩,⟨2,0x49bdd639c78bc2f69cbf2,0x1000100210100,[.raw 2 0x1fdfddf 33 0x12f0203db3903db3701c834012a0b291c2707b62302981f0a1650130a1207b617]⟩,⟨2,0x381718fa496421ba68b32,0x1001010210001,[.raw 2 0x1f77dfd 25 0x131020f3b0538053601270a2414230821021d02190a011e15]⟩,⟨2,0x3a7a8903fea781749f712,0x1001100111002,[.raw 2 0x1f5f57f 8 0x132020135020104]⟩,⟨2,0x21a5aa70b9becf83342da,0x101101211000,[.raw 2 0x375dd7f 12 0x1300201350134012c040108]⟩,⟨2,0x118f2534d041f00024d22,0x1010010200101,[.raw 2 0x1df7fdd 14 0x1350134012c0201080130020104]⟩,⟨2,0x6f101b325cf1bbe79812,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1350134012c040108013002]⟩,⟨2,0x45402e506cfe713789e,0x111201010001,[.raw 2 0x357ddfd 27 0x53a0f350a3405300a2c0e1d02180211020d14031915013a020104]⟩,⟨2,0x138c40d1ed9c31a9d4f28,0x111001010211,[.raw 2 0x357ddf5 23 0xf39053805370a2f052e052b021d080e0a010f13013a02]⟩,⟨2,0x1f713d61f7133b37b7cd0,0x110100201100,[.raw 2 0x35dff5f 22 0x13b02012a01290128012701261421141a461901af11]⟩,⟨2,0x703b63ca7d98a65d81ee,0x1001100110210,[.raw 2 0x1f5f5f7 12 0x12f02090201060135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t850.length) := [(0x731e7bc6c0f0d8539c7f0,1,20),(0x7d97f09216364f28ac90c,1,30),(0x27119ff1af8bbc29e2758,1,33),(0x6bf67de753b10223e140,1,39),(0x267998ab386943d80a07fc,13,35),(0x758e45e18b780ca9f7f50,13,57),(0x66441bf96558c500c4944,14,14),(0x43a51678eb68450f1284,14,39),(0x7b0758cea8c5e23f687d8,14,54),(0xbdad31c199ea946f0cbc,18,43),(0x53f7f5c102d20299fe3f8,18,44),(0x4b131127b2bf5b21f6a6,18,47),(0x53f7f5c102d20299fe3f8,19,43),(0xf8e2937c4fde87405bf54,19,47),(0x701ba109af2afb31cd43c,19,56),(0xf8464133b667ba187ea32,19,57),(0x8ac99ab4610f8a09f5d8c,20,56),(0x952ebc328039c99140354,20,59),(0x48a1539d30ab5531a3ac4,22,22),(0x6bb04c510510adfa4eef4,22,29),(0x10181cd4fb82ed303ffe02,22,47),(0x2f1486d008f0522337984,23,55),(0x81b8976999ce9265f7b66,23,56),(0x60a670e094df96c7ab9c0,24,54),(0xa2c864813b09856e04432,24,59),(0x9531bcf67a288bea4444,25,39),(0x20915c0a589f24a63126,25,56),(0xa83f52a6056b9554e6c5e,26,54),(0xa326f39a67f22d6e42f56,26,58),(0x4a8deb3d22ad453bfcf48,27,55),(0x6abe80a2160b92ee8a450,27,59),(0x31d4964f191bd92ff6878,28,47),(0x5be95892c91e7777ab9a8,29,29),(0x9145e2ca560327ac2f68,29,39),(0x937de1dc44a4249cdc6da,29,43),(0x2e81774558b47f3b1bfba,29,46),(0x46e48d59b7e4e289e0c7a,29,55),(0x27d5b46001c35fa853d8b8,29,56),(0xbedf76a59d8f58d0b4346,29,57),(0x41224d034f819eb4a262a,29,59),(0x1d903eb5f3adc064bb24b2,30,58),(0x45ebc9af3ac52bbab605e,31,55),(0x5b19ec72fa9a2a1615938,32,44),(0x5f03000d53e30e89d3dea,33,54),(0x129fa63d0121867ac1a62a,33,57),(0x17b86d3e997468ffb467a6,33,59),(0x1184cf3b9d7f6e7d93a2c,35,38),(0x1e44cd6d272fd470e14ea,35,39),(0xe39955adb2e790a9a88e,35,40),(0x7ff86fbd1f87d0990b25,38,54),(0x1ad0bb2b4829a43918ad0,38,58),(0x103a2d59b041141781e82,38,59),(0xb20f959d244fb9501fe,39,39),(0x188026e7f6110bbe9e534,39,43),(0x133718c996385336cae75,39,47),(0x1a1970a09967e0697e3d,39,53),(0xf5a23fe73bf5e051a0aa,39,56),(0x4be10ed77dfceca64c3c6,39,57),(0x3c7add52893a17b2d691,40,44),(0x36d8fc6a9997bac543df,40,53),(0xb5e183d5e285eb6d4783,40,57),(0x35efb72900f9757774df,40,59),(0x2c27d5d6b71271850553,41,56),(0x2f193837e764d0ef02e6c,41,57),(0xcfd71883567bc69ec79,41,59),(0x32534f97aa3b5512654,42,47),(0x563bb6bdc8c917fdbca4,42,55),(0x1a84ef65e5a1513cb604,42,56),(0x1a2cba1f372fbc9de720d,42,58),(0xf75d7247d55d73e71372,42,59),(0x3144c12bedce6d4c47620a,50,55),(0x640c68401b1917aa982ec,51,51),(0x1e49d64993b565f163d26,56,56)]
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
theorem conclusion : AffineWireTree.Solves t850 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N850

namespace W113Vega13.C00.N853
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t853
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t853.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2e63a,0x1020110100100,[.raw 2 0x1fd77df 15 0x13c01380134012e020c020b013902]⟩,⟨2,0x1f19d,0x1020110101100,[.raw 2 0x1fd775f 17 0x13c01380134012e020c0403020d013a02]⟩,⟨2,0x26de1,0x1000100110200,[.raw 2 0x1fdf5ff 19 0x12f020f3905380533021f02180216040e0f0f]⟩,⟨2,45964,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c020a3a0539053805350533021b021a0214040e1413]⟩,⟨2,19927,0x1000100120100,[.raw 2 0x1fdf7df 17 0x12f020a390537021f021e0218040d0f0d]⟩,⟨2,61014,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c02053c143a05380f370221041e021b02180a0d2313]⟩,⟨2,0x1a467,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x13102013c01390138020308]⟩,⟨2,31075,0x1001020111001,[.raw 2 0x1f7f57d 12 0x137020c04013c0139013806]⟩,⟨2,81320,0x1001100111002,[.raw 2 0x1f5f57f 8 0x132020135020104]⟩,⟨2,99466,0x101101211000,[.raw 2 0x375dd7f 12 0x1300201350134012c040108]⟩,⟨2,30328,0x110101021110,[.raw 2 0x35ddf57 12 0x13c02390138012c08013102]⟩,⟨2,46684,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1350134012c040108013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t853.length) := [(1170,0,0),(1800,0,1),(2710,0,2),(2866,0,3),(4157,0,4),(2428,0,5),(3334,0,6),(1876,0,7),(1329,0,8),(2308,0,9),(1288,0,10),(3259,0,11),(2511,0,12),(769,1,1),(300,1,2),(2513,1,3),(3365,1,4),(3672,1,5),(2590,1,6),(3154,1,7),(2913,1,8),(3010,1,9),(3666,1,10),(2311,1,11),(2033,1,12),(0x23c45d,1,52),(873,2,2),(2461,2,3),(3023,2,4),(3001,2,5),(3546,2,6),(4054,2,7),(424,2,8),(2418,2,9),(1876,2,10),(3743,2,11),(4895,2,12),(1265,3,3),(2635,3,4),(2780,3,5),(2747,3,6),(2769,3,7),(2705,3,8),(2752,3,9),(2747,3,10),(2702,3,11),(2791,3,12),(0xb3305,3,30),(0x109c7a,3,51),(2130,4,4),(1608,4,5),(605,4,6),(2133,4,7),(2693,4,8),(1705,4,9),(2675,4,10),(812,4,11),(1604,4,12),(1471,5,5),(2606,5,6),(2795,5,7),(3399,5,8),(2633,5,9),(3160,5,10),(2519,5,11),(2650,5,12),(206,6,6),(4654,6,7),(2297,6,8),(2408,6,9),(4940,6,10),(943,6,11),(3981,6,12),(296,7,7),(3544,7,8),(3936,7,9),(1890,7,10),(4277,7,11),(1461,7,12),(2030,8,8),(2948,8,9),(3667,8,10),(2140,8,11),(2095,8,12),(1277,9,9),(2874,9,10),(2667,9,11),(3815,9,12),(529,10,10),(4493,10,11),(2437,10,12),(721,11,11),(3948,11,12),(1331,12,12),(0x4ae7b8,12,35),(0x10d961,12,47),(0x2a5957,12,55),(0xdc11a,13,35),(11655,14,39),(0x2e6d3,15,44),(78958,15,47),(5603,16,39),(0x30374,16,44),(5555,18,39),(37193,18,44),(0x23786,18,47),(53622,19,44),(0x5a918,20,47),(4531,22,39),(76734,22,47),(0x1daab,22,56),(0x78b89,22,59),(0x95269,23,47),(0xf2cb7,24,35),(82,24,39),(253,25,39),(0x3c7df,25,44),(0x31306,25,55),(0x5c8ab,29,46),(0x96390,29,51),(0xd187b,29,56),(99263,29,57),(0xbfeda,29,58),(0x8efa6,29,59),(0x62d2b,30,44),(22339,31,51),(73740,35,39),(0x207486,35,44),(93155,35,48),(0xed320,35,55),(0x1d3b7c,35,56),(0xdefaa,35,59),(0x26d85f,35,60),(0xaa660,36,51),(0xd4f93,36,55),(225,39,39),(1176,39,40),(1009,39,42),(17430,39,52),(53620,39,56),(0x33d94,43,51),(0x2bbda,43,56),(0x604d5,44,51),(0x9844b,44,52),(0x59d35,46,50),(0x5ab19,46,51),(36895,46,52),(0x1c967,46,54),(0x131d69,47,47),(0xeb384,48,55),(0x3651e,50,56),(0x10cce9,50,57),(0x3ad3e,51,51),(0xa7b47,51,56),(0x4d415,51,59),(0x14dc50,52,53),(0x164418,52,55),(0x806ce,52,58),(96012,52,60),(0x4b537,53,56),(0x578af,53,59),(0x3f9eb,54,55),(0xadb93,54,56),(0x65d1f,54,60),(94639,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(435,![15,-17,40,0,-7,-21,18,2,-30,4,-32,28,37]),(509,![23,14,9,0,-22,-9,-40,38,-8,-23,19,-30,31]),(776,![17,11,37,0,-18,-4,-31,-21,16,13,40,-31,-34]),(28,![15,34,40,0,-3,-20,25,-30,12,-1,-40,25,-2]),(358,![21,-8,27,0,-21,8,-2,8,-40,-20,5,-2,26])]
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
theorem conclusion : AffineWireTree.Solves t853 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N853

namespace W113Vega13.C00.N854
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t854
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t854.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x22da3,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c020a3a0539053805350533021b021a0214040e1413]⟩,⟨2,27753,0x1000110120100,[.raw 2 0x1fd77df 19 0x53805370f2f021f02180210040d0f0f013902]⟩,⟨2,0x2ae0b,0x1000110101120,[.raw 2 0x1fd775f 6 0x13b02013a02]⟩,⟨2,0x22d46,0x1000110121100,[.raw 2 0x1fd775f 21 0x53b053805370f2c021f0218020f040d1411013a02]⟩,⟨2,92614,0x1000210101110,[.raw 2 0x1ff7757 21 0x13b020a3505340530052c081d02180a0c0a030f11]⟩,⟨2,0x2eeec,0x1000200110100,[.raw 2 0x1fff5df 21 0x12f02053b053805340533061d020e020d28030a11]⟩,⟨2,15329,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x12f020904013b0139013506]⟩,⟨2,17981,0x1001100111200,[.raw 2 0x1f5f57f 10 0x12c0209040135020104]⟩,⟨2,0x23344,0x1001100111002,[.raw 2 0x1f5f57f 8 0x132020135020104]⟩,⟨2,27991,0x101101211000,[.raw 2 0x375dd7f 12 0x1300201350134012c040108]⟩,⟨2,20857,0x111001010021,[.raw 2 0x357ddfd 6 0x13a02013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t854.length) := [(14533,0,0),(30148,0,1),(30642,0,2),(29998,0,3),(27781,0,4),(29997,0,5),(29820,0,6),(29331,0,7),(30322,0,8),(30454,0,9),(30210,0,10),(29977,0,11),(29890,0,12),(14828,1,1),(29750,1,2),(29592,1,3),(29969,1,4),(29619,1,5),(29540,1,6),(29557,1,7),(29648,1,8),(29628,1,9),(29600,1,10),(29563,1,11),(29626,1,12),(15182,2,2),(29677,2,3),(29299,2,4),(29589,2,5),(29308,2,6),(28919,2,7),(29854,2,8),(29952,2,9),(29686,2,10),(29527,2,11),(29414,2,12),(14822,3,3),(30048,3,4),(29659,3,5),(29568,3,6),(29626,3,7),(29638,3,8),(29556,3,9),(29581,3,10),(29628,3,11),(29627,3,12),(0x8aab7,3,15),(0x9e87a7,3,35),(94070,3,38),(64049,3,40),(14529,4,4),(30096,4,5),(30395,4,6),(30730,4,7),(29884,4,8),(29808,4,9),(30063,4,10),(30194,4,11),(30283,4,12),(14814,5,5),(29623,5,6),(29646,5,7),(29587,5,8),(29631,5,9),(29601,5,10),(29606,5,11),(29640,5,12),(14873,6,6),(29919,6,7),(29511,6,8),(29451,6,9),(29560,6,10),(29667,6,11),(29676,6,12),(15222,7,7),(29339,7,8),(29217,7,9),(29519,7,10),(29710,7,11),(29853,7,12),(14837,8,8),(29691,8,9),(29628,8,10),(29572,8,11),(29507,8,12),(14904,9,9),(29628,9,10),(29532,9,11),(29494,9,12),(14803,10,10),(29579,10,11),(29562,10,12),(14818,11,11),(29617,11,12),(14842,12,12),(0xd99b43,12,35),(0x30919,12,44),(0x12d947,12,55),(11867,14,39),(12906,14,44),(0x375e3,14,52),(0x4988b,14,53),(0x80ba0,16,44),(91273,16,59),(0x29f72,17,44),(35373,17,59),(67014,17,60),(95429,20,47),(0x3fcdc,20,51),(0x7edd2,20,52),(0x4afdd,20,60),(0x46b67,22,36),(4666,22,39),(97874,22,53),(35959,22,59),(0x656ae,23,44),(56126,23,51),(0x4e970,23,60),(0x5c978,24,35),(10404,24,51),(0x375ab,24,52),(0xb45f7,24,59),(0x425e8,24,60),(14878,26,39),(0x44948,26,44),(84920,26,59),(0x2176c,28,47),(0x8d2e9,28,51),(0x195d0,29,29),(0xa083b,29,46),(0x87628,29,51),(0xfeea2,29,60),(0x63ed5,31,51),(0xaf612,31,59),(0x64b3a,31,60),(0x1c9c7,32,59),(17449,33,39),(0x3d344,33,59),(0x5c41e,33,60),(20696,35,39),(0x411995,35,49),(0xb5dc4,35,56),(0x2586dc,36,46),(7062,36,51),(0x1dba87,36,58),(35526,38,44),(1650,39,39),(41135,39,43),(16363,39,46),(64126,39,56),(7500,39,57),(86843,39,58),(3348,41,51),(15486,42,47),(0x748d8,43,52),(0x6c740,44,44),(0x1209c9,44,53),(0x639df,46,50),(49561,46,51),(0x34e34,46,52),(0x46228,46,60),(0x8bbdf,47,48),(52566,50,51),(0xad6dc,51,55),(0xf2476,51,56),(0x1630e9,52,56),(0x1ab537,52,57),(0x69fbd,53,53),(0x4c868,56,60),(0x8f6c7,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(579,![36,5,37,0,-35,-2,-16,-40,13,19,4,-6,-11])]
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
theorem conclusion : AffineWireTree.Solves t854 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N854

namespace W113Vega13.C00.N856
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t856
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t856.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1fe2e6eb18327d93c0,0x1001100111002,[.raw 2 0x1f5f57f 8 0x132020135020104]⟩,⟨2,0x5852052458f2fe8bb0,0x1001010121110,[.raw 2 0x1f77757 31 0x1e3c0a390a38052f052e052c0a2b0221041a021802140a0e2319013b022404]⟩,⟨2,0xb5ac9d721b29a63ea0,0x1001100111200,[.raw 2 0x1f5f57f 10 0x12c0209040135020104]⟩,⟨2,0x4e47269e3085e76278,0x110101020001,[.raw 2 0x35ddffd 31 0x13b0224041e3c0a390a38052f052e052c0a2b0221041a021802140a0e2319]⟩,⟨2,0x34d6ff89bf7de18f8,0x110101021001,[.raw 2 0x35ddf7d 31 0x13b02240203062d3c0f3a0a3805351e2f052e0a2b061b021a02160a0e2817]⟩,⟨2,0x21e137cbff7333d2f8,0x101101211000,[.raw 2 0x375dd7f 12 0x1300201350134012c040108]⟩,⟨2,0x50d3665a4c96bc0648,0x110110200100,[.raw 2 0x35d7fdf 38 0x1be3c503a0f3802ed3501be3402de33028e2f01a02e022907277e1d1a1b4c10048d1b013602]⟩,⟨2,0x15ca0ded1cf3dfcce0,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1350134012c040108013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t856.length) := [(0x5210a387803aeea370,3,16),(0x35b049aa2cb966679f0,3,30),(0x23c64bc3e42cb89070,3,31),(0xa8cc1ef38030a98e80,3,40),(0x8a4f2acae6367f12460,12,35),(0x25864d9627a658b4e,13,51),(0x10aba080a80e7e34c8,13,52),(0x44047261724ca6600,14,14),(0xaf5d530ff4ba6920c0,14,35),(0x9aa0bd6320f5c106c0,14,47),(0x10f9b2b627ae330e5e8,14,54),(0x6e2c94ecee5c5193d6,14,60),(0x6aef1754faa3c388b8,17,47),(0x9b8dcb0a98359605f6,17,60),(0x1b6331b00857b568b8,18,54),(0xedf4256e9be2cc1f10,18,59),(0x2ab18da92d06fa2008,20,52),(0xe2f2ed28339b395480,22,60),(0xce713dc7f7efe966a0,24,35),(0xc2ad9b6f06ee227a70,24,47),(0x13fe12be06a8d2dc1fe,24,60),(0x12527a571a9e546a93a,25,60),(0xdced79203b5024e420,26,47),(0x1df1b971dd81b8bde,26,60),(0x356222b8bc287c428,27,39),(0x1555b7b34b13ec9a4e0,28,47),(0x80fe6b45b131e9d488,29,29),(0xb49d3a86816c547f58,29,36),(0x1851f82a1268046d00,29,39),(0x1fc0b7f7a5b9fb6caf8,29,44),(0xe6b59b2a52a7d8bd8,29,47),(0xee7821ab6c5b980b42,29,51),(0x291dafcdad3c0ca69b4,29,52),(0x1036795c74440899854,29,56),(0x271eb3c8edf67c066d0,29,59),(0x171e64ef00112595a50,29,60),(0x29a644b5c5f7dbc73e,32,51),(0x424492fdc18db6cce80,35,45),(0x48955cda20be39d3158,35,50),(0x77f85ff0987be90f5f0,36,36),(0x3a920848358e9912910,36,46),(0x47a831b667d50f2bdd0,36,59),(0x1540659c92a5ee7868,38,47),(0x38e3b29c1d96c030e,38,51),(0x12bcfa8ebe26ae368,39,39),(0xe18b9b1e2959564e,39,41),(0x4bcba0e0dfffb3088,39,46),(0x4c52b540f3a9d42722,39,47),(0x1cf728488be785b3dd,39,51),(0xee0d939e7d4d3d042,39,52),(0x4e273d8112733438ca,39,53),(0xa7aa94149dd1e6bb2,39,56),(0x120cfe88885095841c,39,58),(0x21ae3770f7309cd656,39,59),(0x46d7e76c88244a125c,39,60),(0x178d983fe02ce2afd4,40,44),(0x191957941bc22aa39,40,51),(0xfa5f4d9ecf6ede768,40,59),(0x75a7a977efb5bfb60,41,51),(0xb2ba8998f5fcf992f,42,60),(0x586c75cf3e95a3a3bc,45,52),(0xfb8f2189ff8e526574,46,52),(0x277ec96bf6eb9e55be8,47,55),(0xd1a35fcf687ad23ac0,47,59),(0x5d332ee7750d99a27c,48,56),(0x975fd0a167b871e60,50,54),(0x1aee30b485a25307404,50,59),(0x2985fb5f335d9594c20,50,60),(0x4320f4aa2d88561d4c,51,51),(0x94751bbbbc94dfdc20,51,53),(0x4b1ac7239b284b3ac0,51,56),(0xfc5a3e74c2ea9fdfb9,51,59),(0x10e70ef2ec5605b7b38,52,52),(0x45e8a7d7e007f98f7e8,52,53),(0xbef07ebe089621cc2c,52,56),(0x1459de1b1f288666e38,53,53),(0x52005f5f503ee4bc28,54,54),(0x337d431673ae848a0c4,54,56),(0x12bb63ad9a3d036151c,55,56),(0x224db39bfca55217fee,55,60),(0x7077c11b9fd4f60f0c,56,56),(0xe6996be407707c1490,56,59),(0x3b5402ac350d01adb20,59,59),(0x4388621ac9db440f820,59,60)]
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
theorem conclusion : AffineWireTree.Solves t856 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N856

namespace W113Vega13.C00.N860
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t860
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t860.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x7214dfb,0x100100121100,[.raw 2 0x37df75f 8 0x12b02013f020a04]⟩,⟨2,0x4ae3b20,0x1001010120110,[.raw 2 0x1f777d7 10 0x13d02013b0224020306]⟩,⟨2,0x4e13d23,0x1200110101110,[.raw 2 0x1fd7757 10 0x133020c020106013b02]⟩,⟨2,0x703c19f,0x1000110121100,[.raw 2 0x1fd775f 21 0xa3f053805370f2c021f02180210040f1911013a02]⟩,⟨2,0x189f92e,0x1000200110100,[.raw 2 0x1fff5df 38 0x12f0205bc3e05bc3702ac3402f72d02290128392703a41f04b01d1416018c120182100def19]⟩,⟨2,0xb50f424,0x110101020001,[.raw 2 0x35ddffd 10 0x13b022404013d020304]⟩,⟨2,0x2a1508f,0x110101021001,[.raw 2 0x35ddf7d 10 0x13b0224020306013d02]⟩,⟨2,0x17d55bc,0x101101211000,[.raw 2 0x375dd7f 12 0x1300201350134012c040108]⟩,⟨2,0x1fde376,0x110101000112,[.raw 2 0x35ddfd7 10 0x13c0201040137020c04]⟩,⟨2,0xe30a01,0x110101001112,[.raw 2 0x35ddf57 10 0x13c0203020106013102]⟩,⟨2,0x8c135b7,0x1001100111002,[.raw 2 0x1f5f57f 8 0x132020135020104]⟩,⟨2,0x74a8b58,0x110120101100,[.raw 2 0x35df75f 38 0x2933b7d37323501c834048d3302c52e01c82d022708266e1e141d1e1b01d21009e21b013f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t860.length) := [(64512,0,0),(0x1f63a,0,1),(0x1f4e1,0,2),(0x1f7fa,0,3),(0x1fb90,0,4),(0x1f9a5,0,5),(0x1f9cd,0,6),(0x1f5c0,0,7),(0x1fb5e,0,8),(0x1fa20,0,9),(0x1fb5c,0,10),(0x1fca7,0,11),(0x1f806,0,12),(64237,1,1),(0x1f64d,1,2),(0x1f964,1,3),(0x1fb00,1,4),(0x1f8e3,1,5),(0x1fabb,1,6),(0x1f55e,1,7),(0x1fb3e,1,8),(0x1fb94,1,9),(0x1f9a8,1,10),(0x1fc57,1,11),(0x1f684,1,12),(0x669a2017,1,62),(63907,2,2),(0x1fa02,2,3),(0x1f94d,2,4),(0x1f974,2,5),(0x1fa58,2,6),(0x1f933,2,7),(0x1fe13,2,8),(0x1fa0f,2,9),(0x1fb6b,2,10),(0x1fa46,2,11),(0x1f7fd,2,12),(64731,3,3),(0x1f7c8,3,4),(0x1f8f9,3,5),(0x1f94d,3,6),(0x1f933,3,7),(0x1f94c,3,8),(0x1f910,3,9),(0x1f94f,3,10),(0x1f943,3,11),(0x1f92e,3,12),(0x15beaa5e,3,15),(0x161272e1,3,19),(0xbcfe418,3,40),(0x105066b,3,41),(64752,4,4),(0x1f96b,4,5),(0x1f7fd,4,6),(0x1fc98,4,7),(0x1f6f6,4,8),(0x1f870,4,9),(0x1f6ec,4,10),(0x1f659,4,11),(0x1fb0c,4,12),(64611,5,5),(0x1f932,5,6),(0x1f71d,5,7),(0x1f9c7,5,8),(0x1f9a7,5,9),(0x1f901,5,10),(0x1f878,5,11),(0x1f6e7,5,12),(64358,6,6),(0x1fdb7,6,7),(0x1f637,6,8),(0x1f8ed,6,9),(0x1f741,6,10),(0x1f666,6,11),(0x1fbb1,6,12),(63592,7,7),(0x1f9b2,7,8),(0x1fa96,7,9),(0x1f86a,7,10),(0x2025f,7,11),(0x1f6b2,7,12),(64174,8,8),(0x1f9d2,8,9),(0x1f82c,8,10),(0x1f64d,8,11),(0x1f8fe,8,12),(64890,9,9),(0x1f658,9,10),(0x1f2f5,9,11),(0x1f5e4,9,12),(64994,10,10),(0x1f871,10,11),(0x1f9f4,10,12),(63892,11,11),(0x1ff17,11,12),(0x35f4b4,11,39),(64877,12,12),(0x3d5ba9c2,12,56),(0xa5289f,15,39),(0x28dfb50c,16,44),(0x1d360e4,17,51),(0x12c4592,18,44),(0xfc2f80e,19,44),(0x1c0bf6e8,20,47),(0x12815413,20,51),(0x11bc3aed,20,54),(0xcee01e,21,39),(0x2176f58,22,36),(0x4de74c,22,39),(0x6d0ae77,22,51),(0x5e10e41,22,63),(0x105a1573,23,44),(0x101dfb3c,23,47),(0x10689cec,24,51),(0x1095f73,25,39),(0xf7f434d,25,47),(0x3b9f95,26,39),(0xa9a3264,26,47),(0x19635798,26,51),(0x5c56d4,28,39),(0xf16b4d7,30,47),(0x155334a7,30,51),(0x11a48fd,31,39),(0xc636de5,33,44),(0x60878a,34,39),(0x92d2dccb,35,50),(0x38dc47a8,35,51),(0x361a6cef,35,52),(0x77098e92,35,60),(0x42c834bf,35,62),(0x11e0359c9,35,63),(0xd6f3f36,36,44),(0x526713c,36,53),(0x10475a6ac,36,59),(0xf2e8a,39,41),(0x56b7c5,39,55),(0x5d5f53,42,51),(0x507f95e,43,52),(0x3a8f7a4,44,44),(0x47741d3,46,50),(0x37cdc148,46,51),(0x3f955255,46,54),(0x3b97ad98,46,60),(0x1b2ae2c2,47,55),(0x125bfb5b,47,56),(0x916ec5c,50,56),(0x1ee50016,50,59),(0xacbcd08,51,51),(0x1b2ea13e,51,56),(0x61ee89b,52,53),(0xc9765e7,52,56),(0x234e58d3,52,57),(0x1579a99,52,58),(0x298fc237,52,59),(0x1a206e16,54,55),(0x8a22834,54,61),(0xc424cff,54,62),(0x27e8b1a3,55,63),(0x1a8b8fdc,56,63),(0x10d5809f,62,62),(0x93f55b8,63,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(85533,![10,-10,3,0,-5,-9,-10,12,-18,-36,22,24,40]),(0x11b89d,![15,10,40,0,-7,-14,-4,7,-34,-16,-12,18,32]),(0x62898,![8,-15,-15,0,-12,1,-3,8,12,-33,40,-14,6]),(0x1275064,![1,1,2,0,-1,1,-3,3,-4,-1,0,-1,3]),(0x179aa5,![14,13,23,0,-12,6,-29,30,-40,-6,-3,-13,28]),(0x2b4cc,![8,24,40,0,-5,-4,19,4,-23,-2,-36,-9,0]),(0x21492d,![11,5,-10,0,-11,3,-15,40,-1,-11,2,-32,19]),(0xcfe9c,![3,-12,-23,0,-9,11,-16,-14,27,0,40,-14,-19]),(0xcafbf,![14,27,4,0,-13,2,-7,29,7,-15,-5,-40,2])]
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
theorem conclusion : AffineWireTree.Solves t860 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N860

namespace W113Vega13.C00.N861
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t861
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t861.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,58148,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c02053d053b0537021f021e021d040d0f0f]⟩,⟨2,5044,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c02053d053a0a39053805350533041b0216040e1913]⟩,⟨2,61283,0x100100120100,[.raw 2 0x37df7df 12 0x13a0133012f06013e020a04]⟩,⟨2,0x23578,0x1000110121100,[.raw 2 0x1fd775f 23 0xa3e053805370a2f052c021f02180210040f1913013a02]⟩,⟨2,37800,0x1000110121110,[.raw 2 0x1fd7757 23 0xa3e0f3d05370f2c1424021f021e021d04101913013b02]⟩,⟨2,72755,0x1200110101110,[.raw 2 0x1fd7757 10 0x133020c020106013b02]⟩,⟨2,0x22c9f,0x110101020001,[.raw 2 0x35ddffd 10 0x13b022404013d020304]⟩,⟨2,16289,0x1001100111200,[.raw 2 0x1f5f57f 10 0x12c0209040135020104]⟩,⟨2,38019,0x1001010110002,[.raw 2 0x1f775ff 10 0x13102013c0203020106]⟩,⟨2,86160,0x110101000112,[.raw 2 0x35ddfd7 10 0x13c0201040137020c04]⟩,⟨2,11994,0x110101001112,[.raw 2 0x35ddf57 10 0x13c0203020106013102]⟩,⟨2,0x2e338,0x1001100111002,[.raw 2 0x1f5f57f 8 0x132020135020104]⟩,⟨2,0x2134c,0x110200101100,[.raw 2 0x35ff75f 29 0x13f02463e053805340a331931232f01273c24121d081b0214040e4119]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t861.length) := [(3025,0,0),(5733,0,1),(6376,0,2),(5842,0,3),(5100,0,4),(5735,0,5),(5685,0,6),(6149,0,7),(5700,0,8),(5160,0,9),(6123,0,10),(4939,0,11),(5771,0,12),(0x1ec185,1,1),(5787,1,2),(5739,1,3),(5843,1,4),(5764,1,5),(5456,1,6),(5716,1,7),(5639,1,8),(5709,1,9),(5578,1,10),(6084,1,11),(0x45b86,1,12),(0x34390f,1,51),(0x1179f0,1,60),(3331,2,2),(5638,2,3),(5458,2,4),(5199,2,5),(5869,2,6),(5795,2,7),(5266,2,8),(5362,2,9),(5807,2,10),(5415,2,11),(5983,2,12),(2872,3,3),(5852,3,4),(5691,3,5),(5721,3,6),(5725,3,7),(5678,3,8),(5740,3,9),(5687,3,10),(5659,3,11),(5761,3,12),(67587,3,40),(3146,4,4),(5919,4,5),(5833,4,6),(5171,4,7),(5984,4,8),(6398,4,9),(5149,4,10),(6689,4,11),(5423,4,12),(3218,5,5),(5142,5,6),(5716,5,7),(5373,5,8),(6219,5,9),(5660,5,10),(5842,5,11),(5718,5,12),(3063,6,6),(5700,6,7),(5805,6,8),(5283,6,9),(5868,6,10),(6138,6,11),(6136,6,12),(3145,7,7),(5989,7,8),(5121,7,9),(6344,7,10),(4508,7,11),(5604,7,12),(2947,8,8),(4978,8,9),(6029,8,10),(6333,8,11),(6453,8,12),(3348,9,9),(5101,9,10),(7491,9,11),(6153,9,12),(3186,10,10),(4454,10,11),(5644,10,12),(3301,11,11),(4452,11,12),(2306,12,12),(0x10c879,12,56),(0x19094,14,63),(0x7a00c,15,63),(0xa1d97,16,62),(0x2a042,17,47),(14553,18,39),(0x64820,18,44),(9468,19,47),(75475,19,62),(0x27367,20,44),(0x3f480,20,47),(83045,20,54),(0x29db4,20,63),(10,21,39),(26794,22,39),(0x3bff5,22,47),(0x663d8,22,51),(9003,23,39),(96708,23,47),(6517,25,39),(0x30657,25,62),(2621,26,39),(0xb0bbd,26,47),(0xa070d,26,62),(0x22d6c,27,63),(0x2d1e6,28,47),(94719,29,54),(0x60664,29,56),(0xb314d,29,63),(14511,30,39),(0x64a5f,30,47),(0x9d033,30,62),(10718,31,39),(0x199c34,34,47),(0x83302,34,62),(0x101586,35,50),(0xc1b77,35,51),(0x215ae8,35,52),(0x2b91ee,35,62),(0x31ef0e,36,44),(0x155071,36,55),(0x3cdec,36,56),(0x21e957,36,59),(0x20b261,36,63),(1639,38,63),(0x1c1d8,39,43),(42861,39,52),(11232,39,53),(26967,39,56),(42848,40,62),(395,41,62),(0x1b9a4f,44,51),(0x5acce,46,51),(0xb07b9,46,54),(0x6fafc,46,60),(0x5f149,47,54),(0xad31d,47,56),(0x10d1ed,50,55),(0x7e4d6,50,56),(0x1a3a5e,50,57),(0x7025a,50,59),(0x1175b3,51,53),(0x13e913,51,55),(0xd31a3,51,56),(0x483cd,51,61),(0x1c693,54,58),(0x5cd4c,54,59),(0x8e439,55,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(691,![6,-5,9,0,0,-5,-12,6,-29,-20,7,33,40]),(1002,![17,-12,8,0,-22,-8,6,22,3,-30,26,-40,7]),(2249,![16,5,40,0,-12,-9,-8,0,-28,-11,-1,7,19]),(703,![8,7,-12,0,-12,40,-35,14,-21,13,6,-22,-3]),(107,![11,35,2,0,-8,-11,-7,22,31,-40,11,-26,-7])]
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
theorem conclusion : AffineWireTree.Solves t861 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N861

namespace W113Vega13.C00.N862
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t862
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t862.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,7278,0x1000110120100,[.raw 2 0x1fd77df 19 0x53805370f2f021f02180210040d0f0f013902]⟩,⟨2,11682,0x1000110121100,[.raw 2 0x1fd775f 19 0x53805370f2c021f02180210040d0f0f013a02]⟩,⟨2,47079,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c02053d0a3a0a370535021f041e041d0218080d1e13]⟩,⟨2,0x1a2b5,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c02053d053a0a39053805350533041b0216040e1913]⟩,⟨2,19286,0x1000100120100,[.raw 2 0x1fdf7df 17 0x12f020a390537021f021e0218040d0f0d]⟩,⟨2,0x1bb2a,0x1000100110200,[.raw 2 0x1fdf5ff 19 0x12f020f3905380533021f02180216040e0f0f]⟩,⟨2,73072,0x1200110101110,[.raw 2 0x1fd7757 10 0x133020c020106013b02]⟩,⟨2,45523,0x1001010121110,[.raw 2 0x1f77757 10 0x13d020304013b022404]⟩,⟨2,0x1c422,0x110101000112,[.raw 2 0x35ddfd7 10 0x13c0201040137020c04]⟩,⟨2,0x281fe,0x110101020001,[.raw 2 0x35ddffd 10 0x13b022404013d020304]⟩,⟨2,22601,0x1001010111002,[.raw 2 0x1f7757f 10 0x137020c04013c020104]⟩,⟨2,64822,0x1001100111002,[.raw 2 0x1f5f57f 8 0x132020135020104]⟩,⟨2,29507,0x110101200110,[.raw 2 0x35ddfd7 31 0x463e193a0f380f360a350a2f03271e240a231421101932015a190137020c04]⟩,⟨2,13194,0x110100200100,[.raw 2 0x35dffdf 19 0x13e020536021e021a02190217020d0a030f0f]⟩,⟨2,2106,0x110100200110,[.raw 2 0x35dffd7 33 0x13e020104193b19374b366435322c042801273c191e180a170a0e02ac0301fa19]⟩,⟨2,0x27d2b,0x110110200100,[.raw 2 0x35d7fdf 29 0x553e0a3d2d3819370f33192d021e041d06140810060f180d7319013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t862.length) := [(12235,0,0),(24011,0,1),(24773,0,2),(23883,0,3),(23606,0,4),(23889,0,5),(23973,0,6),(24119,0,7),(23951,0,8),(24018,0,9),(24072,0,10),(24281,0,11),(24215,0,12),(0x5f7fb7,1,1),(23988,1,2),(24138,1,3),(24159,1,4),(24136,1,5),(24118,1,6),(24024,1,7),(24166,1,8),(24215,1,9),(24019,1,10),(23954,1,11),(0x6e0eee,1,12),(0x3736b6,1,51),(0x3936ab,1,60),(12487,2,2),(24042,2,3),(24223,2,4),(23580,2,5),(23686,2,6),(24228,2,7),(23218,2,8),(23625,2,9),(23799,2,10),(24388,2,11),(24606,2,12),(12094,3,3),(24059,3,4),(24128,3,5),(24116,3,6),(24136,3,7),(24120,3,8),(24103,3,9),(24113,3,10),(24114,3,11),(24136,3,12),(0x6ef80,3,13),(0x1ca9a,3,40),(0x246c3d,3,45),(0x19c9a3,3,50),(0x39056,3,60),(11613,4,4),(24315,4,5),(24337,4,6),(24133,4,7),(24557,4,8),(24390,4,9),(24376,4,10),(24225,4,11),(24021,4,12),(12134,5,5),(24184,5,6),(23914,5,7),(24400,5,8),(24285,5,9),(24095,5,10),(23830,5,11),(23765,5,12),(12086,6,6),(23962,6,7),(24252,6,8),(24195,6,9),(24093,6,10),(23922,6,11),(23884,6,12),(12213,7,7),(23698,7,8),(23631,7,9),(24129,7,10),(24370,7,11),(24528,7,12),(12338,8,8),(24541,8,9),(24023,8,10),(23518,8,11),(23369,8,12),(12338,9,9),(23924,9,10),(23591,9,11),(23461,9,12),(12053,10,10),(24061,10,11),(24121,10,12),(12210,11,11),(24602,11,12),(0x9d79e,11,44),(12411,12,12),(0x1ff5d3,12,35),(0x2f7c4,12,46),(0xc301b,12,56),(0xb492a,12,62),(2619,13,39),(0x1e7d2,13,52),(0x1bf33,13,62),(0x497b0,14,62),(3545,15,39),(43326,15,44),(31521,16,44),(0x20c28,16,47),(0x2a3cc,18,44),(13942,18,56),(0x465b5,19,44),(0x40a7f,20,47),(775,22,39),(46391,24,54),(0x5c181,24,62),(2064,26,39),(10871,27,39),(11876,28,39),(44951,29,44),(0x82648,29,59),(0x852f0,29,62),(13412,30,39),(0x37e4a,30,47),(10089,33,39),(11482,33,47),(0x6a839,34,44),(0x1105cd,35,50),(0x5ec25,35,51),(0xc3d11,35,52),(0x2eb208,36,46),(0x99872,36,56),(0x4f2540,36,59),(131,39,41),(428,39,42),(6920,39,45),(26624,39,53),(43224,39,62),(0xadfa1,43,47),(2205,44,62),(0x1be030,45,62),(0x6e690,46,47),(0x7825b,46,51),(0x89436,50,56),(0xd4863,50,59),(0x20295,51,52),(0x2dbb3,51,54),(0x832fb,51,56),(0x297c5,51,62),(0x8463a,52,53),(99863,52,61),(0x69564,53,60),(0x36533,54,55),(0x4372e,54,56),(0x5656d,54,61),(0x38bd9,57,60),(71692,59,59),(0x17b4cb,59,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(645,![16,12,40,0,-14,-8,-6,-20,-1,30,-19,-10,-14]),(1084,![15,-6,40,0,-10,-19,-13,22,-38,-31,-1,27,38]),(36111,![2,-1,2,0,-2,-2,3,-3,2,-3,4,-2,0]),(469,![16,18,3,0,-20,12,-19,40,15,-26,-7,-32,-19])]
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
theorem conclusion : AffineWireTree.Solves t862 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N862

namespace W113Vega13.C00.N863
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t863
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t863.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0xecf9ea0a490f8ff012912a,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c021e3a0a380a370a33052e041f021e021d021a02180214100d2d19]⟩,⟨2,0x4e47296dad44284f578d58,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c020a3a0539053805350533021b021a0214040e1413]⟩,⟨2,0x4c7f1fbc4ed7a3de137c84,0x1000200111100,[.raw 2 0x1fff55f 19 0x12c02053d0533021d021b02190214020d0a0f]⟩,⟨2,0x22d81641f9187fc6d2f3c,0x111001020001,[.raw 2 0x357dffd 21 0x13b02053805370f2c021f02180210040d1e010f11]⟩,⟨2,0x9b46a1927dfab4f4132328,0x111001020011,[.raw 2 0x357dff5 19 0x13a02053805370f2c021f02180210040d0f0f]⟩,⟨2,0x82d5b43fb5d3fb45c3d0b8,0x211001010001,[.raw 2 0x3d7ddfd 10 0x13b020133020c020106]⟩,⟨2,0x6e09db42a51b2663ecd530,0x100100210100,[.raw 2 0x37dfddf 36 0x13a0133012f0603c23d01c836192e02270826501e01be1901b41650145a0d320305a317]⟩,⟨2,0x1c3dc3ae5c0b420227250,0x111011020011,[.raw 2 0x3575ff5 29 0x1e3a0a380a370a33052e041f021e021d021a02180214100d2d19012c02]⟩,⟨2,0x90ff53f84d8ce745a8956,0x110101001002,[.raw 2 0x35ddf7f 27 0x13d02193a0f3805311e2f01290a22061b221a0210020f080e5017]⟩,⟨2,0xde10dff4b1b0d0c42b7b3e,0x110201001001,[.raw 2 0x35fdf7d 27 0x13d02193805331e2f0127141d141a0a18021408100c0d0a013717]⟩,⟨2,0x4d2139d7c4d39f3bd8f8f4,0x110201001011,[.raw 2 0x35fdf75 35 0x13d020104323a19381933323101962f022901270226281b141a46180a14140d02931b]⟩,⟨2,0x1774c2222aafc0a021199c,0x1000110121110,[.raw 2 0x1fd7757 21 0x53805370f2c021f02180210040d1e010f11013b02]⟩,⟨2,0x3d0afd59333b2f7fecbe52,0x111211000011,[.raw 2 0x3575ff5 19 0x53d0533021d021b02190214020d0a0f012c02]⟩,⟨2,0x3c8597a3e1fda9b4c81ee2,0x1001010110102,[.raw 2 0x1f775df 33 0x643c01af3b01af3502f73102932f072a0826281b02841a1e1806b915013d020104]⟩,⟨2,0x24e0fd2841a347c70aa6bc,0x111011200011,[.raw 2 0x3575ff5 41 0x2c53d09c93a03903701fa3404bf33152a10290d2703902302841e01e619018216500e0cd91b012c02]⟩,⟨2,0x4641a7abfd840fdba6eb2,0x111002010001,[.raw 2 0x357fdfd 12 0x13b020138020c0203020108]⟩,⟨2,0x6c53bae69c48665f8c549a,0x1001010210001,[.raw 2 0x1f77dfd 38 0x1310201eb3d4b38553601f52f01a02b1a2705802301a6216a1e621d4416041302980106b41b]⟩,⟨2,0x6e23f5b8ca531fb2eec87c,0x1001010210011,[.raw 2 0x1f77df5 40 0x1310201040af83d07b63c03db3803c236192f079d2b102a5e2707e82308c2200a1d02f216249119]⟩,⟨2,0x79c3abc630e8137d5975aa,0x1001010111002,[.raw 2 0x1f7757f 10 0x137020c04013c020104]⟩,⟨2,0xa7ba52519cab2fe3396d5c,0x110101200100,[.raw 2 0x35ddfdf 44 0x1823d03b33c01c83801b9355a346e3303ef2f142e1e2708a42301822001ea1d241009a11b01310203020106]⟩,⟨2,0x5f7f660d582b1f19e75b9a,0x1001100111002,[.raw 2 0x1f5f57f 8 0x132020135020104]⟩,⟨2,0x5592b220b5a3770b789e20,0x110011000211,[.raw 2 0x35f5ff5 10 0x135020104012c020904]⟩,⟨2,0x5bed6544965ea42a4df0c4,0x112101110,[.raw 2 0x3fd7757 12 0x1380203020106013b020c04]⟩,⟨2,0x17cc7fa21f947968f8d90a,0x1110101000112,[.raw 2 0x15ddfd7 19 0x53d05360a2f021f021d0210040e0a0f013702]⟩,⟨2,0x11f97aae8f942961caf1e2,0x1110101001002,[.raw 2 0x15ddf7f 29 0x13d020c040f3a05380f37053505330f2f021b041a0214020e1e011417]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t863.length) := [(0x6890ddc33db645bc2994ac,1,38),(0x120e2bffd5392fdcdd9af8,1,42),(0x62ce6026e45203399ecaac,13,18),(0x2ff6b73d068cfacbf39b88,13,32),(0x3fbf107d1dd2caedec80ee,13,39),(0x12d648bf6cb7d2a33c3f3c8,13,54),(0xf3a0300c17f0fb18c42c90,14,14),(0x24d9af9b0f5b994ac5ea8,14,17),(0xed033a840b73b78190148,14,32),(0xaf35d0388b5301c09462c,14,33),(0xd037e495b3bd9658df8454,16,16),(0x4762ea53c26013411a8470,16,17),(0x1228c3e8875a9a13f506b0,16,32),(0x1621bf6112047f55b692aa,16,43),(0x4af12c0ff07591cb85e6b2,16,53),(0x1349968f7d6d62cccade1b8,17,43),(0x248f9281695ed76f8d7cf2e,17,47),(0x69517f666320c2c23d3a5c,20,25),(0xa85caae829e8ee1dd2a94,20,55),(0x2d4daa77df0445e714cfd2,20,56),(0xa781ca93d0e178c64e77c0,20,61),(0xf197df5562b19326f24838,21,52),(0x1b553b2e6cace6be7b795e,22,61),(0x28fed622eabce3ae796a76,23,52),(0x161e49a316391993be97e42,23,55),(0xa0f43dec2154f88f30f1c,24,25),(0x68472713b712e5bf826c08,24,39),(0x5855cf008c3bd3ae86e017a,24,55),(0x25e1872018ec6457ccbbbc,25,29),(0xc94ba5a6bc59f2a4b4cc6,25,41),(0x1e51237e32187a3af44452,26,39),(0x18f24c8acd119f8db7942,26,42),(0x17a9b53087837181cfe5ce4,26,47),(0x335f3ca91a6b1732634dbc,27,29),(0x693ed114c5703bf5d919a4,27,56),(0x11528816ba1a4efbc45450c,29,29),(0x3bcaa139b6d2ecb6ecda48,29,33),(0x158c476bf292cf7e8237852,29,56),(0x5d9e9ddaf848e193e4b76,30,39),(0x1ca6d1247b573de9bc7604c,31,51),(0x1bc27058ab51e16ead83c06,31,52),(0x221a54a5a09c830c40b1402,31,61),(0x9980237709383f1ae33e2,32,39),(0x1a3f0686c913444ddfd622,33,52),(0x2658eafb4f5913baa76c56,35,38),(0x4baecd84340a3ae93e527a,35,40),(0x130a682e99c847da2ea5,38,39),(0xd3b5ab9c6e8e20d4c1d2bb,38,47),(0x10398ff6b4423d2f3352ba,38,51),(0xcc08b4a9f77aeef77009ae,38,61),(0x3d78de327dac8cfe6af21,39,39),(0x43c41a6a4a5f3e13d75fff,39,46),(0x839dcb4b263e13411ef4e2,39,56),(0x53fdf8d8bdd52b5d6c484d,39,57),(0x741ac48785d411f1ce3d25,39,58),(0x8aea3766dc78515074360,40,47),(0x4c73a74a97832e2c02a630,40,58),(0x1da5b1ee9ab22d0e3dc3f4,41,53),(0x18ca6e544a999651078a98,41,55),(0xcdea507e1800647a5913b,41,56),(0x3740d7d4859a5e05cd1b51,41,57),(0x1f8ddc40abadfa664497c7,41,61),(0xaa3b229b34badd31dfdc6,42,47),(0xb974e722718b3a11d0a13,42,53),(0x2b3090e2283888a1a2488e,42,56),(0x8b0a4ccbf088460cacc14,42,58),(0x12c981a6bf6735df52ff22,56,56)]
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
theorem conclusion : AffineWireTree.Solves t863 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N863

namespace W113Vega13.C00.N866
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t866
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t866.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,67160,0x1000100120100,[.raw 2 0x1fdf7df 23 0x12f02053b1e37053501270821021d0c0d1e0314012313]⟩,⟨2,95827,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c02053b0a37021e021d020e040d0a010f0f]⟩,⟨2,0x2cdcf,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12f02013502090203020108]⟩,⟨2,0x1f492,0x1000210101100,[.raw 2 0x1ff775f 24 0x139020304012a01290128012701261421461d141a01af11]⟩,⟨2,0x25202,0x1000120101100,[.raw 2 0x1fdf75f 21 0x139020304053b0a37021e021d020e040d0a010f0f]⟩,⟨2,53183,0x1000200111100,[.raw 2 0x1fff55f 29 0x12c022339233714341433143203271e1f2c1d021b0819060e100d7319]⟩,⟨2,0x1dd9c,0x1001010120001,[.raw 2 0x1f777fd 10 0x13102013b0203020106]⟩,⟨2,36406,0x1001100111002,[.raw 2 0x1f5f57f 8 0x132020135020104]⟩,⟨2,98695,0x101101211000,[.raw 2 0x375dd7f 12 0x1300201350134012c040108]⟩,⟨2,62490,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1350134012c040108013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t866.length) := [(6158,0,0),(13285,0,1),(13258,0,2),(13296,0,3),(12251,0,4),(13313,0,5),(13263,0,6),(13318,0,7),(13222,0,8),(13347,0,9),(13266,0,10),(13208,0,11),(13287,0,12),(0x8be6b,1,1),(12961,1,2),(0x91191b,1,3),(13361,1,4),(12967,1,5),(13003,1,6),(12965,1,7),(12985,1,8),(12966,1,9),(12947,1,10),(13022,1,11),(12954,1,12),(0xbe381,1,22),(0x47e3b8,1,29),(0x2f46a7,1,35),(0x12c5ea,1,52),(0x63381,1,54),(0xe51aeb,1,57),(6508,2,2),(12958,2,3),(13263,2,4),(12974,2,5),(13007,2,6),(12966,2,7),(13009,2,8),(12957,2,9),(12968,2,10),(13024,2,11),(13001,2,12),(6500,3,3),(13357,3,4),(12989,3,5),(12999,3,6),(12948,3,7),(13024,3,8),(12969,3,9),(12972,3,10),(12996,3,11),(12985,3,12),(0x20598a,3,16),(0x16c99c,3,26),(0x1fb978,3,33),(0x1f3a6,3,46),(0x18ef95,3,53),(0x143251,3,55),(0x43669c,3,56),(0x2ad456,3,59),(6051,4,4),(13334,4,5),(13272,4,6),(13371,4,7),(13261,4,8),(13384,4,9),(13347,4,10),(13217,4,11),(13336,4,12),(6493,5,5),(12999,5,6),(12941,5,7),(13023,5,8),(12979,5,9),(12972,5,10),(13012,5,11),(12982,5,12),(6483,6,6),(13007,6,7),(12976,6,8),(12968,6,9),(13011,6,10),(12989,6,11),(12996,6,12),(0xa0cab,6,47),(6470,7,7),(12974,7,8),(12955,7,9),(12968,7,10),(13020,7,11),(12939,7,12),(6525,8,8),(12982,8,9),(12995,8,10),(12991,8,11),(12963,8,12),(6477,9,9),(12967,9,10),(13003,9,11),(12954,9,12),(10506,9,39),(6473,10,10),(13026,10,11),(12979,10,12),(6501,11,11),(13015,11,12),(6491,12,12),(0x1d7fce,13,35),(38967,14,35),(32227,16,35),(0x3b165,16,44),(23333,18,56),(70285,22,22),(1289,22,39),(0x4b5e3,22,46),(42846,22,53),(0x22aad,25,35),(0x507d1,25,44),(44796,25,54),(0xc56c4,29,43),(0xfd211,29,46),(0xda64a,29,53),(0x105a91,29,56),(77403,29,58),(0x73a0b,30,35),(51703,30,44),(0x67c79,31,35),(0x35b04,32,47),(0xe955c,33,35),(52533,35,39),(0x174e34,35,44),(0x798e2,35,51),(0x6488e,35,53),(0x285077,35,58),(0x91320,36,43),(0x1fd5b9,36,55),(1607,39,39),(59547,39,43),(42003,39,47),(26614,39,50),(43271,39,53),(15623,39,54),(51169,39,56),(0x105cf5,43,44),(0xb08ee,44,47),(0x63d5f,44,53),(0x17f389,44,57),(0x77839,44,59),(0x67f10,46,52),(0x16c5db,46,57),(0x53193,48,48),(0xf4ba3,48,55),(0x3393c,50,56),(3505,51,51),(0x29957,51,53),(0x30738,51,56),(0x36a43,51,57),(0xc3edb,52,55),(0x24bd4,52,56),(0x1f5d3,52,58),(0x228b7,53,53),(0x43c842,53,57),(0x9a109,54,58),(0x66ef0,54,59),(0x164f8a,55,57),(0xbc294,56,57),(0x338bc,57,57),(0x1c9aae,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(70259,![3,0,4,0,-3,0,1,-3,0,1,0,-1,-2]),(1037,![5,-16,10,0,40,10,-22,-25,10,-21,-23,-15,4])]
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
theorem conclusion : AffineWireTree.Solves t866 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N866

namespace W113Vega13.C00.N867
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t867
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t867.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x17ae6c300ff7d928bec1406,0x1000200110100,[.raw 2 0x1fff5df 28 0x12f024b3b3237032805270421421f421d14180a0e0a0d500301d717]⟩,⟨2,0x41ba073fef949aa5a9b2d1c,0x1000200111100,[.raw 2 0x1fff55f 33 0x12c027d3b7d3919386437193419330229042809275a1f01a01d461b3c0d04a61b]⟩,⟨2,0xba94c87fffc189bbd2449a,0x1000100210100,[.raw 2 0x1fdfddf 31 0x12f0201f53b0182375535082701e6232e21461e281d401c180e340d038617]⟩,⟨2,0x22d418bc185b5002aa6de7a,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c02053a05370535021e041d040d0a010f0f]⟩,⟨2,0x32934f4d82026319bb6cc9a,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350209020106]⟩,⟨2,0x41d473ecf9173c98d7260a,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b0201340206020106]⟩,⟨2,0x28bf69e33da75fbd09e075a,0x1000210100100,[.raw 2 0x1ff77df 17 0x13902012801270a21181d0a1a46033c0d]⟩,⟨2,0x615b447c46068f07c7ede86,0x1000120101100,[.raw 2 0x1fdf75f 21 0x139020304053a05370535021e041d040d0a010f0f]⟩,⟨2,0x1e7e89736caaba9d1c0350,0x1000010101112,[.raw 2 0x1ff7757 27 0x13b0135012c0201080a3505340530052c081d02180a0c0a030f11]⟩,⟨2,0xe45d0aa0f55ce881a6f6c2,0x110101010102,[.raw 2 0x35ddddf 35 0x8b33508b32f042a1128042603d62102ac1d01821c281a01821801820e0ea117013b02]⟩,⟨2,0x1411b86a61866f82c249a40,0x1010010200111,[.raw 2 0x1df7fd5 19 0x13b02350134012f012e020c0601020f013002]⟩,⟨2,0x102554aa79405364d67d088,0x1001010201011,[.raw 2 0x1f77f75 30 0x13b02193503f42f0929012603f42302f2200a1e141d01b41b5a0d07cf15]⟩,⟨2,0x6e2b09e021dc94adda41692,0x1001010101012,[.raw 2 0x1f77777 35 0x13b0208b33508b32f042a1128042603d62102ac1d01821c281a01821801820e0ea117]⟩,⟨2,0x1bd51627f88b6e1ea4adfaa,0x110011001211,[.raw 2 0x35f5f75 12 0x1350203020106012f020904]⟩,⟨2,0x337e9092bee25a2d3d5b8c0,0x111021010011,[.raw 2 0x357ddf5 21 0x53a05370535021e041d040d0a010f0f0139020304]⟩,⟨2,0x7c7bc1d597d391169d6078,0x111201011001,[.raw 2 0x357dd7d 23 0xa3505340530052c081d02180a0c28030f110139020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t867.length) := [(0x13f3949d15b4508f2e162a4,1,40),(0x1ba34cde05bc92e995afcae,3,40),(0x25b25c11e66a2be96f0ba16,3,41),(0x3a0ce78b31d4927ada9f450,13,13),(0x2ce0945dbf736343062e2e74,13,35),(0x4c230084963d26a2bda488c,14,14),(0x4013a545c2a562ea63d67c,14,22),(0x2a777e0e4c1bd47ada06ae4,14,35),(0x62507f7c34fa53aa139a82,14,39),(0x1f2e3c18f9a58582d139be6,14,43),(0xf4665cdf940ec3df55e2788,14,47),(0xef43ab3ef8c6ee0e2db610,14,54),(0x13b099d262a292766fa250,16,51),(0x61ce9077fd0ab3080d2608,17,29),(0xc68009eed5277a6ea0c96d8,18,35),(0xce0cdb6fd5f9101f0db888,18,43),(0x66135b07ce552e69cc77e16,18,58),(0x1a3655a4a9192353e0c4aea,19,43),(0xc8d38b0accc05c7ba6443c,19,53),(0xea8595f8f58bcbbe4faf1e,19,58),(0x34b9ee4be641d29905700fa,20,51),(0x343b85b26e479572a07ba6,20,53),(0x230e4bf315c2228de421980,20,56),(0x20a6348029052101fa73b38,20,57),(0x2e15c5da1f07c8635c17470,22,22),(0x7e3b4d4ec66300dffac926,22,39),(0x67ecc5e62dda09391568be,22,53),(0x7429a0e0a48e64db09b7322,22,59),(0x6ea65d2b59d803b846143a8,23,35),(0xc1e1f562a6129c60899dea,23,53),(0x292cda02bf7867f78d43c4,24,29),(0x4f041f6f77c26d5043ad85a,24,51),(0x7592f42ec98a2bbe36c5bbc,24,56),(0x790898f97268b53f557ae2,24,57),(0x10153b51230a6758356acc4,26,47),(0x5b5683d2fd589932b7d378e,26,57),(0x644bc7e359140c27a94bc08,26,59),(0xb8fa1b4b154a9476e6cb3e8,27,29),(0x4cd97354d3e4c3cd332781a,27,56),(0xe176f9a8715620ea5f6d1aa,27,59),(0x3dd4e8e20e08b851fc3c76c,29,29),(0x4c0f6614c92dac96e8633c,29,39),(0x5059a3bebf1d31db8a556ba,29,43),(0x1460aa7a3c95bbed4d3fa18,29,46),(0x664afed1013116301bac688,29,55),(0xf20526f37f7703da1d685de,29,56),(0xc741391945a627a3f129eba,30,59),(0x361b2ae541a2b01046a644,31,46),(0x59b07b193f63fddcd4159a,31,51),(0x12d2c24f39b8d0a16513abc6,31,53),(0x451c28422c757d00432854,33,33),(0x5860f41697317e34a85326,33,39),(0x160ff24371e8077eebdfc88,35,39),(0x1f83df14f39b4a9b5ac87a6,35,40),(0x798ad769f6655ab7cbe63,39,39),(0x13369e9385954117dec5878,39,43),(0xc97b30a37a2c09570096b2,39,46),(0x805d0e8cdb88b835362354,39,53),(0x67e3f9f5603e065bd515d4,39,54),(0x1b00f78b41988935e07770f,39,56),(0x30aed68ae8e9ef5fc7c998,39,58),(0x72b4ad5c8dbb3c0321098,40,46),(0x9224656c581bf3962f9cfd,40,55),(0x37aaae69f1fe2c01b087cd,40,58),(0x45b885d5bd90b54ae1710,41,55),(0x5734d8969e199e4a762c80,42,43),(0x9d7b7da4814d2b8c832e0f,42,47),(0xcd73681d3509be039ae644,42,53),(0x11e5fd9a71db9e3db240db,42,56),(0xdca75911c266a89e15b3550,45,46),(0x178ff0458a5bf26d0506f1d5,46,57),(0x305a62884330c074e6a45b5,51,51),(0xaa2e2e938ae184c5de5852c,52,56),(0x8d8ebe385ea4d32f38e8359,55,56),(0x4a165925441e39b7100b337,55,57),(0x2d59f9f4d92c9ce890115ee,56,59)]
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
theorem conclusion : AffineWireTree.Solves t867 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N867

namespace W113Vega13.C00.N868
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t868
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t868.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x12107e103d1232d57d591c0,0x1000210101100,[.raw 2 0x1ff775f 24 0x139020304012a01290128012701261421461d141a01af11]⟩,⟨2,0x18eb5387a00399fa0f5bb5a,0x1000200110100,[.raw 2 0x1fff5df 25 0x12f020f3a1e3714320227121f0a1d0418020e0a0d14033715]⟩,⟨2,0x41538144ef6e3db18c9a766,0x1000200111100,[.raw 2 0x1fff55f 25 0x12c02323a193714330127081d121b021808170814120d5a15]⟩,⟨2,0x3b58d6246c58d96f6982e46,0x1000100210100,[.raw 2 0x1fdfddf 32 0x12f02733a0293370e2702d4232621381f1a1c1e161a130412040e400d02d419]⟩,⟨2,0x1152e262792018ca63f4e56,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12f02013502090203020108]⟩,⟨2,0x2fbc9f27798a15578b99d50,0x1001210101100,[.raw 2 0x1f7775f 25 0x13902090203060a3a052e052b0a240221021d0219040d1411]⟩,⟨2,0xdd06c0bd37aa00b3901bc0,0x100100211100,[.raw 2 0x37dfd5f 32 0x12b0201fa3a643601c83401af2e06280e27281f01aa193c166415460d068717]⟩,⟨2,0xbf7f71122f70cb23105cd8,0x1000210101110,[.raw 2 0x1ff7757 29 0x1390203020106053a0f350a3405300a2c0c1d04180211020d14031915]⟩,⟨2,0x922f4be6c6cc4cec07fd1c,0x111011000211,[.raw 2 0x3575ff5 10 0x1350209020106012c02]⟩,⟨2,0x26257032843a2af684cc7c,0x111011200011,[.raw 2 0x3575ff5 36 0x4a63a09c9370b2a1b2916270def2302a71e01f51d191c1916191303950e0eec19012c02]⟩,⟨2,0x1add9e0200a7655ab7a50e8,0x111011001211,[.raw 2 0x3575f75 12 0x13502090203020108012f02]⟩,⟨2,0x1bdd472330a9f5757c7ac86,0x110201010011,[.raw 2 0x35fddf5 25 0xa3a052e052b0a240221021d0219040d141101390209020306]⟩,⟨2,0x43e7e4c5b091d2f5d8294,0x110101000112,[.raw 2 0x35ddfd7 23 0xa3a0538052c052b0221021d0216040e0f110131020304]⟩,⟨2,0x1428a8041179ca3d3e00d2,0x110101001112,[.raw 2 0x35ddf57 23 0xf3a0538052c052b04210216040e0a091e031413013102]⟩,⟨2,0x2fba4a5c205521cd2cdf36,0x111201010011,[.raw 2 0x357ddf5 24 0x12a01290128012701261421461d141a01af110139020304]⟩,⟨2,0x5e95ff3833d0bbc7f65e56,0x111201010001,[.raw 2 0x357ddfd 29 0x53a0f350a3405300a2c0c1d04180211020d1403191501390203020106]⟩,⟨2,0x23ae31658d7d9f276d6e3fa,0x110101200110,[.raw 2 0x35ddfd7 35 0x3c3a1e385f2f052e1e2b042701aa2310211a1e261d0a16120e0a0101aa1b0131020304]⟩,⟨2,0x1451c72d54d2828b5a4324e,0x110101200100,[.raw 2 0x35ddfdf 35 0x373a143837351434282f1e2e142b032746230420101d02160e11731b01310203020106]⟩,⟨2,0x265b10445b6ff076b72a7a,0x1001010210001,[.raw 2 0x1f77dfd 32 0x131024b3a2836052f1e2e4b2b062746231e210420121e021d04160e1501c31b]⟩,⟨2,0x392b2837e1984b7b146c1ce,0x1001010110002,[.raw 2 0x1f775ff 23 0x131020f3a0538052c052b04210216040e0a091e031413]⟩,⟨2,0x1c08a85a7fa2daeb836d162,0x110101001012,[.raw 2 0x35ddf77 32 0x13a0203040a374b354b313c2f012a0126141d281a0a180a160a11040e01a019]⟩,⟨2,0x9d348a89b90a91a78d1098,0x1001100111002,[.raw 2 0x1f5f57f 8 0x132020135020104]⟩,⟨2,0xf173d7116f2cadfb2b2a3a,0x1010010200101,[.raw 2 0x1df7fdd 33 0xf3a0a3905371e350f340a2f052e192c0a2302190a160210060d2d1b0130020104]⟩,⟨2,0x74e1a4d6a93becdfdb62d4,0x101101211010,[.raw 2 0x375dd77 33 0x1300201040f3a0a3905371e350f340a2f052e192c0a2302190a160210060d2d1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t868.length) := [(0x10d5286f9ab1f40e50ced2,1,42),(0x2a36b74549de9e84386b6bc,3,38),(0x1d62cf38a7c083e91669924,13,17),(0x1dc25f0cda1b7566aba9268,13,18),(0x1aca315cbbf50df2c4b8f54,13,47),(0x4f8e29f77bf23b272cfb2d8,13,54),(0x297924d44c172f0a9c001e8,14,14),(0x42aae69a0504559b100e4ac,14,22),(0x297924d44c172f0a9c001e8,14,32),(0x2ad5737f435cfa5064f2e8,14,42),(0xe5f71805cb2d1367653e66,14,52),(0x35ab2d19035ecaebca2260,16,26),(0x168214cdd6de1ba90473318,16,33),(0x45121c3b216520381d08ac0,16,43),(0x3e19e7837630428e9bd2868,16,46),(0x1a5cb7636931f8977249ff0,17,17),(0x39ed063f66b059399990466,17,43),(0x9d1fcd233e6ac1067500bc,18,46),(0x4321260f7055d0f127830ec,19,35),(0x24037d711c49a6b4e8ca764,20,35),(0x22d2e51e49f828a7d383714,20,53),(0x1387d507a33b96b35b0dc4a,20,56),(0x147dd8e89e7dd6101a25d8,22,22),(0x12acebe4e9276a151b01c8,22,26),(0x3fd65529967b8c863b059e8,22,46),(0xd2ba2db613879dede5d6600,23,55),(0x4cac6ea6518f3e3ce9fd86,24,39),(0x5ee91dbb0fade88585c6b20,24,51),(0x9249f3b9d53167f59298d2a,24,52),(0x2c15a4dd326685682e01400,24,55),(0xac7ff3ec41ca41d20fc026,25,39),(0x58a4563358d3245826ae452,25,47),(0x1499bcf45e2bc3b880cb18e,25,52),(0x3e16fde8646fe9c07beaecc,26,58),(0xbb99cf527f618731452aca,27,39),(0x86751aa4c469b6219c4800a,27,53),(0xdb87799198682543d88f8d0,27,55),(0x5c38425ccc6d349581caa18,27,58),(0x98c1497c194d3e4b5f2af34,29,29),(0x8b3c4f78f7c29865fd1bf8,29,39),(0x6f834b7ab34dda98136258,29,48),(0xd97d8066a639fd649fb3f5e,29,55),(0x1173d57cba4f2c11aff7aa76,29,56),(0xed336cdf45c038a1b8d420,29,58),(0x223264dd8125b47f145b06,30,39),(0x520aef74cff9fcf0c7e976,31,39),(0x1a93f166837f486e455488,31,53),(0x1dac8a39813278f314e9086,31,55),(0xf5f81137d8e771c80f9236,32,58),(0x259ee894121975481886b04,33,35),(0xccce769ac4d9ce3cb7c4,33,39),(0x23fba8e274825b19bee52f2,33,51),(0x1e4639cedc306b95cad18a9a,33,58),(0x338c94b3500d038437cf32c,35,41),(0xe7d8a35e51e1c06e1d66a,38,39),(0x1ecc6a0d2d5f959add882d2,38,44),(0x2137de3203f651d710fb396,38,58),(0x26f0fc7fffa02b01a0920,39,39),(0x15ef07fbce3243e696accf,39,48),(0x11913332b930d37c5c700f,39,55),(0x471f80665a7db8b9ebe9ec,39,56),(0xfdd182df3bb06cbe76373b,40,46),(0xd89d2829257cc6f5cf023a,40,53),(0x351a6562a61d6e3b94dac,41,53),(0x13147c45f7d74455513932,42,46),(0x13a80629fe933bf6622f32,42,53),(0x52c98cc7f6ba35d3289d249,52,56),(0x2ba2a6220e64ed7d6ae5a18,56,57)]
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
theorem conclusion : AffineWireTree.Solves t868 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N868

namespace W113Vega13.C00.N873
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t873
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t873.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xf2cb8aab1d09f8194b089b2,0x1001010121100,[.raw 2 0x1f7775f 33 0x13c0137012f020902060a0f3c05370a360a35052f32240a230220101d02192315]⟩,⟨2,0x3f901ac4a61e47486d5f8c8,0x1001100111200,[.raw 2 0x1f5f57f 10 0x12c0209040139020604]⟩,⟨2,0x42f8cd0945e23ecc70757b4,0x1001101111200,[.raw 2 0x1f5d57f 10 0x12c0209020606013902]⟩,⟨2,0x62c4a707987355157a062f4,0x1000010121110,[.raw 2 0x1ff7757 33 0x13c0137012f020602010a053c0f350a3405300a2c0e1d0218021702110a031915]⟩,⟨2,0x8ce0b8f20691aed7b8acf7c,0x1000200110100,[.raw 2 0x1fff5df 31 0x12f02233c05382d370a340f3203271e1f201d021b04190c170412020e5f1b]⟩,⟨2,0x14ec0a2f59cf6e1bb0b4383e,0x1000100210100,[.raw 2 0x1fdfddf 35 0x12f0206d23903f43706b936019635132829270a1f01821e781d5a1c0a190a0d088119]⟩,⟨2,0xa23965920f5d9d0843687ee,0x210010000111,[.raw 2 0x3df7fd5 8 0x139020130020c04]⟩,⟨2,0x23782c73d1496cf44f1364e,0x110010001211,[.raw 2 0x35f7f75 12 0x139020304012f0209020606]⟩,⟨2,0x74b3a01f087646f3650cffc,0x110010000112,[.raw 2 0x35f7fd7 8 0x139020132020604]⟩,⟨2,0xd31afc75c86abbb4613754,0x1201101111000,[.raw 2 0x1f5d57f 8 0x130020c04013902]⟩,⟨2,0x4a763510b6b0f71ebcea66a,0x110101020011,[.raw 2 0x35ddff5 33 0xf3c05370a360a35052f32240a230220101d02192315013c0137012f020902060a]⟩,⟨2,0x1b54524243f4f49bc1967f9c,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13102013a020604]⟩,⟨2,0x85f795a6bf93b62d43a1c14,0x110120001110,[.raw 2 0x35dff57 23 0x13a02053705350534052f041902170211020d0a061413]⟩,⟨2,0x985b3bc6b8919f7050f10e,0x110121001110,[.raw 2 0x35ddf57 8 0x13a020604013102]⟩,⟨2,0x2ec6671f104aa325812dd82,0x1001101111002,[.raw 2 0x1f5d57f 8 0x132020604013902]⟩,⟨2,0x6d28d20d11f2e324840f932,0x1210010000111,[.raw 2 0x1df7fd5 25 0xa3c0f39053805340a2f0a24021f02190212040e1915013002]⟩,⟨2,0x2bef66c7206cbd1b7f67f42,0x201101111000,[.raw 2 0x3f5d57f 25 0x130020a3c0f39053805340a2f0a24021f02190212040e1915]⟩,⟨2,0x7c94d6c21e9100998aa7ae8,0x1010010200111,[.raw 2 0x1df7fd5 27 0xf3c0f3b053905350a340a2f1e2406210c190a1602152817013002]⟩,⟨2,0x5b3e8d179379f2aa39ccbc4,0x110101200110,[.raw 2 0x35ddfd7 29 0x13b02060201060f3c05381937053605340f310a2c06170212020e3215]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t873.length) := [(0x2ced93b83797daadf6846d4,13,54),(0xe4dc65c17ef0308bc9a5b8,14,14),(0xe1af193efbc6faa5f62fa9c,14,25),(0x25450af7b2ee4c795bcf1b7c,14,60),(0x36b48448906b9e37f0360f54,15,60),(0x2fb616c9d7a7af4292df240,16,22),(0x16e52a6cbddb9aec7e5f08c0,16,46),(0x114cb09aa1ce281a5c322a0,17,17),(0xc744468fdc950b60a16924,17,39),(0xe4a26697a57c77ffd7e55be,17,48),(0xf128b54da391290a007468c,18,60),(0x5efabd530e1473a1fcfb600,19,54),(0xf9bd2092ad58db8f56ea8da,19,60),(0x4064194478e6ed9b9767c64,20,21),(0x11227350830fb1032d7d0af8,20,25),(0x7b1042c39bcf7c25b61cf0c,20,31),(0xbe0bd2853093d4b8fc60340,20,52),(0x18f8aeced1f2f8256cef141e,20,55),(0xc9fd82970ccc68b1851cc28,21,25),(0xa54bcf005aa46339ea5ba8,21,31),(0x640aa053579538c6b020748,22,25),(0x1efbc8d6b92e4161c122fdc,22,30),(0x349ebe790afbf2b574e429a0,22,60),(0x1acf10347943a7891ee70286,23,53),(0x528f3f49b70f47f3f55195c,23,55),(0x6ff70dbac43110a138d9dc,24,39),(0x2e30f3c627eb14077eed5c18,24,55),(0x20caf2dcb121078d9b888e2,25,39),(0x2a094e8b7f08064ed290db82,26,47),(0x55a952ac9492a40a0470cde,27,39),(0x299b76b1f5dff015554f623a,27,52),(0x575eb2d2d7fa4217376ce14,28,29),(0x96764882ca6acde572b5544,29,29),(0x6b19c9408bb644dca7915ac,29,32),(0x1fe0bfcf17b4785237cbfae,29,40),(0x172e3adaa82181e1e7a6b8e,29,41),(0x2a8f5dcda6509441fbc8266,29,42),(0x283e2519b47765f08362e684,29,59),(0x66a81542162e78f29d00434,30,46),(0x1927b74d2702677cf57f171c,31,31),(0x17424ef463e6cce9530df48,31,46),(0x2d872fe37c9a68064b2b1680,31,52),(0x2626a2f0dce977b702494f2,32,39),(0x1ae61a22f8a029e683bea9be,32,50),(0x282ba043207e8939e007218,33,39),(0xb1c5230692d87e21646535a,33,59),(0x4dc8ca5eb6930165be733cb,38,47),(0x66c202da77e5129de71d40c,38,52),(0x5ae9629aa60e980ea24a161,38,54),(0x260ac0e0d2789ee92c094c1,38,55),(0x1f9f00c7ddff96c4a107c9f,38,59),(0x7bdb41f77d59e1691316a1,39,39),(0x54eff9f3f1fea5bbe4e4ca0,39,43),(0x794a9c2828a8b89d7e886f2,39,47),(0x14b41c78c981652b888f531,39,48),(0x559e6a32e3bbcc96c097c49,39,53),(0xf86a7fc5e2bee5f63ff7fb,39,55),(0x2bf4fa446d40c09e1878c10,40,44),(0xcc92b26272e1290900376e,40,46),(0xbf0b61f4fd7df123271684,40,47),(0x105df1ff25cc84e9ebc143e,40,54),(0x228ccd64019c9b63ce4761b,40,55),(0x1bfbd85bff17dec588de1d1,41,46),(0x1015ffe2330bb2b27ff9440,41,47),(0x83bf130aad8bb999461067,41,52),(0x75c7d8dc2aadd163c82f0ad,41,54),(0x279c58d186ea354c611760a,41,55),(0x6ee5a5b6459707f75673699,42,47),(0xa1ae96c9e6d2dd5af66434,42,53),(0x5ae20a6ddf350624b1b63f0,42,55),(0xab3b1c5f8c9d5cbe5f64ae9,42,60),(0x3f7c30cb20ff12fb66cf81bc,54,56),(0x4cdac2c3b3655ed4afb46b4,56,56)]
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
theorem conclusion : AffineWireTree.Solves t873 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N873

namespace W113Vega13.C00.N875
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t875
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t875.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x5fd866995d07eea8ec3e,0x1000100120100,[.raw 2 0x1fdf7df 23 0x12f020a3a0a3705360220021d020e040d0a060a030f13]⟩,⟨2,0x2168ea85ce926408571da,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c02053a05370220021d0219020e020d0a0f]⟩,⟨2,0x1ce820fbd6606a5ec636,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350209020106]⟩,⟨2,0x1224513d0800b8bbd76a4,0x1000120101100,[.raw 2 0x1fdf75f 19 0x13d02053a05370220021d0219020e020d0a0f]⟩,⟨2,0x1549a2009dbad133420aa,0x1000210101100,[.raw 2 0x1ff775f 22 0x13d02012a01290128012701261421461d141a01af11]⟩,⟨2,0x832d1cc7ce1344d7ff5e,0x1000210101110,[.raw 2 0x1ff7757 27 0x13d020104053d0f350a3405300a2c0e1d02180211020d14031915]⟩,⟨2,0x11628ca5f6e979efc82cc,0x1000200110100,[.raw 2 0x1fff5df 31 0x12f02143d0f381e3705340227141f141d021904170212020e040d0a033c1b]⟩,⟨2,0xdeaf9cbb0987d32a63fe,0x1000200111100,[.raw 2 0x1fff55f 29 0x12c020a3d0f3a05371434143301270a1f1c1d08190617080e020d4119]⟩,⟨2,0x12350493fffe95b039de0,0x1000100210100,[.raw 2 0x1fdfddf 35 0x12f0206d23903f43706b936019635132829270a1f01821e781d5a1c0a190a0d088119]⟩,⟨2,0x13aa0612360f4c48df52,0x1001101111200,[.raw 2 0x1f5d57f 10 0x12c0209020606013902]⟩,⟨2,0x2859a455136f4cb99bdda,0x1001010210001,[.raw 2 0x1f77dfd 12 0x13102013b013a0136020608]⟩,⟨2,0x39f13bdf8bf17f54575c,0x1001101110002,[.raw 2 0x1f5d5ff 27 0x53d053c053605340a2f041d02170212020e0a0614150139020304]⟩,⟨2,0x59110ff0581c836bdc50,0x1001101111002,[.raw 2 0x1f5d57f 8 0x132020604013902]⟩,⟨2,0xf628094d6984dfa5c5ba,0x1201101111000,[.raw 2 0x1f5d57f 8 0x130020c04013902]⟩,⟨2,0x10759efa1f6cc6fca44a2,0x210010000111,[.raw 2 0x3df7fd5 8 0x139020130020c04]⟩,⟨2,0x178de9e77e265e03bdfde,0x110010000112,[.raw 2 0x35f7fd7 8 0x139020132020604]⟩,⟨2,0x516780336a87312c490,0x1210010000111,[.raw 2 0x1df7fd5 8 0x139020c04013002]⟩,⟨2,0x4fb9f4f10142e38e1018,0x110100201100,[.raw 2 0x35dff5f 24 0x13b020304012a01290128012701261421141a461901af11]⟩,⟨2,0x16acceef644dbddccbca,0x1000010101112,[.raw 2 0x1ff7757 29 0x13d0139013606053d0f350a3405300a2c0e1d02180211020d14031915]⟩,⟨2,0x6bbbd6c9bade34be53b2,0x111021010011,[.raw 2 0x357ddf5 19 0x53a05370220021d0219020e020d0a0f013d02]⟩,⟨2,0x6542d0631e91190477f8,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13102013a020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t875.length) := [(0x1c04ec8cebb5c469cdef6,2,39),(0x18c44da5216998ee84d00,3,38),(0x11644fecb1d2a93d3bba6,3,41),(0x263b06c9f7674bca9a64,3,42),(0x2f2c870c639db3f10a510,13,35),(0xc711cbc4afd61bd2dac4,14,14),(0x13e1aa2063f3fe41f81d6,14,53),(0x13661bba3d45f97a5984e,16,46),(0x1ef8471a2ec224fdf4192,17,44),(0x3b0bc87538260bd63a7e,17,47),(0x29fe7133be6141cbef2a,17,56),(0x305b3ce3add727c3aea30,17,59),(0x35a320a1d7344243dd3c,19,44),(0x1d44fcd6132cf9ff00dd4,19,54),(0x2dbb55d071f113a6efb06,20,55),(0xfebeb13382f9978976d0,20,57),(0x17be0397266369efeae90,21,58),(0x2e5731fd9b6148991823e,21,61),(0x1c731ca547d0ff1a38b70,22,47),(0x47a7d90fb26bc24418c02,23,55),(0x1fb301c1676b6d7d09634,24,52),(0x1f120af632df4d40613a6,24,54),(0x8184ceb8a5880d8d2b6fa,24,59),(0x209e9eaf302b8551f192,24,61),(0x738bf6e47bd8e9085a7e,25,39),(0x2559e343c548bb016f228,25,52),(0x7fb9458ba9164865ff060,26,54),(0x62955de401c2d4bc5dba8,26,61),(0xd3059eb8609d9322cc36,27,55),(0x1a7645f5236a9d8c90604,29,29),(0x408e248406060eebdad18,29,30),(0x339aa424c73e385a6436,29,39),(0x54a0eb2c886def5a907c,29,43),(0x11eec58b330f2ddeac054,29,48),(0x70a96d4569d2b9cb90b80,29,55),(0x3f42f6678866b20380aa,29,59),(0x8c35b90c784d1c675f55c,29,60),(0x593dc1ef42af16738f264,30,61),(0x354b0ce4f93f778dc819a,31,46),(0x63a924e95954688040752,31,55),(0x4b8a4e1fd6d803d93a85c,31,58),(0x55ea4fed0514dc399928,32,44),(0x880727e3bb1ca1e1ffd2,32,47),(0x14f60b2402abd0e4a89d8,32,56),(0x1b98646e8e7c45331a9b4,32,59),(0x3c1b0a51c135752cdee4,33,39),(0x326e3577ded4e05d29164,33,54),(0x182aded38b9b82ab79776,33,59),(0x57878194d7b1a4886b3e,35,40),(0xf6d329d93b67369fe420,35,41),(0x150d182ab2c61920c74950,35,56),(0x37e132bf92c65214449b,38,52),(0x11f6d945e14652818dd8d,38,54),(0x42ffabd773671a1dd80e,38,59),(0x245672ca57f3869efc3a,38,61),(0xf4f63c1e682f03ea1a6,39,39),(0x66f4aa4a71a0ed876108,39,43),(0x8d85a0d85c0529ddf64b,39,46),(0x32173849747e1ab1c36c,39,53),(0x2404093c91f947e2ffcd,39,55),(0x18036c0b1b2f77c393c2,39,57),(0x610d04aaf32dc60a30cf,41,46),(0x49fb5ea1c4f8e2180f4d,41,54),(0x1a9adf44d677730b294a,42,55),(0x4405d740bd1791544512,42,57),(0x1f5926bbaf56834efbfbd,47,56),(0x18c171207df1f41a3ebea,50,55),(0x35c879001a8965af9d127,52,53),(0x6f889ddea43e11f9758cf,55,61),(0x890125146330be37b6515,56,56)]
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
theorem conclusion : AffineWireTree.Solves t875 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N875

namespace W113Vega13.C00.N876
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t876
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t876.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2f253d498d5ae367c4fa,0x1000100121100,[.raw 2 0x1fdf75f 30 0x12c026e3d413a2d3964370a3504261221121e161d121b2c193a0d02b619]⟩,⟨2,0x48ed4900b9627cbfac4e,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350209020106]⟩,⟨2,0x695a91963df2458a7968,0x1000100210100,[.raw 2 0x1fdfddf 33 0x12f027d3d01c83901963701af36323404280b271e1f321e141c0a19141202c519]⟩,⟨2,0x7f6d32748a70bd44db5c,0x1020110101100,[.raw 2 0x1fd775f 12 0x13a0134012c020608013d02]⟩,⟨2,0x28931945ac768b39caf6,0x1001101111200,[.raw 2 0x1f5d57f 10 0x12c0209020606013902]⟩,⟨2,0x84119590f40304b05b0,0x1001101110002,[.raw 2 0x1f5d5ff 10 0x13c020c040139020304]⟩,⟨2,0x3b719d39825d72df0ae,0x1001010210001,[.raw 2 0x1f77dfd 12 0x13102013b013a0136020608]⟩,⟨2,0x692599962a2da2215c1a,0x210010000111,[.raw 2 0x3df7fd5 8 0x139020130020c04]⟩,⟨2,0x415240687dc276fc9a66,0x110010000112,[.raw 2 0x35f7fd7 8 0x139020132020604]⟩,⟨2,0x1066395ae962172c76e,0x110010001112,[.raw 2 0x35f7f57 10 0x139020304013c020c04]⟩,⟨2,0x1d0fccf04302725a69cc,0x1210010000111,[.raw 2 0x1df7fd5 8 0x139020c04013002]⟩,⟨2,0x21a4318d1721d7716f8,0x110010000211,[.raw 2 0x35f7ff5 10 0x13902012c0209020606]⟩,⟨2,0xd569db0a2d11177e53fe,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13102013a020604]⟩,⟨2,0x25e4d744423d5cc4d798,0x110100200100,[.raw 2 0x35dffdf 21 0x13b02193a3236012801260a1f0a1a181914035511]⟩,⟨2,0x3f8d343543f98686666e,0x110101020110,[.raw 2 0x35ddfd7 14 0x13d013a012f0206080137020c04]⟩,⟨2,0x46018cfa1491f84993ec,0x110101021110,[.raw 2 0x35ddf57 12 0x13d013a012c020608013102]⟩,⟨2,0x1f3c0ff9c85643bb4678,0x1001010210011,[.raw 2 0x1f77df5 27 0x53a0539053805370531052f0619021402131413013b0206020306]⟩,⟨2,0x4b1d206ff51fe02d634,0x121001010011,[.raw 2 0x377ddf5 12 0x13d02013a0134012c020608]⟩,⟨2,0x6bc1da6747a290a07d2,0x121001011011,[.raw 2 0x377dd75 14 0x13d020304013a0134012f020608]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t876.length) := [(0x42500ab8638193639264,3,40),(0x15942afebc6a591815e8,3,41),(0x90be18bce693c846bf56,13,52),(0x135ce095166de2e542072,13,54),(0x20f3647be40dc27cd230,13,57),(0xc00c6c7ca83e2eca538,14,14),(0xa6289d939d616e22dcc0,14,56),(0x49293965f80a03079eac,14,57),(0xa0d1dc82947dbc442834,16,35),(0x258dcb70368f091f0fb4,16,57),(0xd5201ef7903d31c0b33a,17,56),(0x4462063aa9a96979f3e4,18,55),(0x9ab6172c5c54f1f02f8,19,47),(0xca885360f21d17d618b0,19,61),(0x24d3423aaa4c2e3b37e4,20,25),(0x11fb444ed0cc0d94ac4f2,20,53),(0xf4897f37b05986d20bc0,20,54),(0x2c07b958357020ba2ce,20,57),(0x216a5d180ad7d07f00f4,20,61),(0xa3f9c161865e7c89534,21,39),(0x3ea02571c4ee79a45f18,22,44),(0x30901923cdbaafc1b0292,22,58),(0x15b99bfca20aa7ab16802,23,55),(0x933719b0f3f918d27428,24,54),(0x3eaa44aef9387a64af86,24,55),(0xfd9bdd2a4f39e8fc258e,24,59),(0x1b0b4a2f701022a5b2c4,25,25),(0x145f88b3b2a7db3b2d0,25,39),(0xe6084a1074acd1ffdaac,25,52),(0x17ebd6d31fc9fcd3ad5e,25,54),(0x11011d91addd647368fc,26,39),(0x2048c2445b0a4fc55ab1a,26,44),(0x29effc31594edfe71732,26,47),(0x5d0b4000e9d51b8ac2fc,27,29),(0xdace14a2f2158f7c08e,27,39),(0x166e47b5acb78cb44ffc0,28,44),(0x8324de04ac98b5fefdb4,29,29),(0x430c67c4019fff45724,29,30),(0x83f22ca4d9a391c5b4e8,29,31),(0x7af98808e6fc24f58d4c,29,32),(0x13dc43abd63a5d7ec550,29,33),(0x760679d27b34f4137dc,29,39),(0x12274c0829017db5667c0,29,46),(0x207003d0924fd4fa0657a,29,55),(0x77029e9ef4a5a128e874,29,60),(0x3cc403cde162a5195e8,30,39),(0x353691f3d68bea53689c,31,31),(0x62935bcd7412058a77b2,31,52),(0x8659f5cb622083fa65ca,31,53),(0x2912b323389f13208468,31,57),(0xd62d0e68ab7600a8153c,32,36),(0x1608676b376110ee89d6,32,39),(0xedeb299f1409b3dfc884,32,44),(0xab7444a56ddd534567d2,32,47),(0x71b8fdc4bc0c9c04034c,32,56),(0x1499a3dfd2030b8c2452,33,39),(0x95da015366a512bd1fe,35,40),(0x75b7209c0df21c0325e,35,41),(0x1be490fe2d00651c5152,38,52),(0x926e7ffd47c8c1503b6,38,54),(0x135e2514ace3d577bb25,38,59),(0x2d7701a026324c321b8,39,39),(0xe9c612d69949214e32f,39,43),(0x15936a2a9ed9f4fe8d87,39,47),(0x22113002371d3c918205,39,60),(0x95797121c01326c8d1b,40,53),(0xf6adda9059fbfc4436,40,59),(0x1c9ee7247218ab2dcdda,41,44),(0x8ac7e8cf39593fc2c54,42,58),(0x9d2997d560923dd60236,56,56),(0x1f4fb0195f2f32eae77c3,58,59)]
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
theorem conclusion : AffineWireTree.Solves t876 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N876

namespace W113Vega13.C00.N877
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t877
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t877.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x47a0a,0x1000100121100,[.raw 2 0x1fdf75f 30 0x12c02323b64394137022702261a20061e2e1d061b061a1419260d01c319]⟩,⟨2,41724,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c02053b0f390a3705360f350127081d0219020e0a0928022317]⟩,⟨2,0x66a5f,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13102013a020604]⟩,⟨2,1882,0x1001101111002,[.raw 2 0x1f5d57f 8 0x132020604013902]⟩,⟨2,54006,0x1210010000111,[.raw 2 0x1df7fd5 8 0x139020c04013002]⟩,⟨2,0x27f95,0x110010000112,[.raw 2 0x35f7fd7 8 0x139020132020604]⟩,⟨2,24823,0x110120100100,[.raw 2 0x35df7df 38 0x4b3a02c5397d3701e13501af3402f73302de2f01c82e0d29122704261e205a1d06871b013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t877.length) := [(223,0,0),(457,0,1),(361,0,2),(340,0,3),(545,0,4),(546,0,5),(457,0,6),(457,0,7),(443,0,8),(565,0,9),(259,0,10),(394,0,11),(603,0,12),(246,1,1),(448,1,2),(501,1,3),(450,1,4),(481,1,5),(470,1,6),(470,1,7),(424,1,8),(418,1,9),(542,1,10),(447,1,11),(432,1,12),(21732,1,46),(241,2,2),(545,2,3),(324,2,4),(597,2,5),(522,2,6),(429,2,7),(456,2,8),(546,2,9),(511,2,10),(524,2,11),(431,2,12),(268,3,3),(291,3,4),(478,3,5),(507,3,6),(488,3,7),(477,3,8),(505,3,9),(552,3,10),(513,3,11),(450,3,12),(353,4,4),(477,4,5),(414,4,6),(442,4,7),(410,4,8),(444,4,9),(258,4,10),(335,4,11),(586,4,12),(52,5,5),(363,5,6),(554,5,7),(617,5,8),(301,5,9),(504,5,10),(473,5,11),(444,5,12),(221,6,6),(498,6,7),(500,6,8),(402,6,9),(522,6,10),(471,6,11),(442,6,12),(214,7,7),(392,7,8),(464,7,9),(533,7,10),(466,7,11),(404,7,12),(199,8,8),(514,8,9),(508,8,10),(505,8,11),(374,8,12),(230,9,9),(448,9,10),(465,9,11),(400,9,12),(0x1e5083,9,58),(297,10,10),(521,10,11),(479,10,12),(0x50924,10,47),(257,11,11),(420,11,12),(178,12,12),(0x7db8f,12,55),(0x53c2d,13,52),(58814,13,55),(0x39f1c,13,56),(63977,14,56),(52084,14,58),(0x1f493,15,47),(0x7a5fa,17,47),(0x3d9cc,17,56),(0x4153b,18,56),(5394,19,39),(31888,21,39),(94165,21,56),(0x73a7f,22,58),(8259,22,59),(9102,23,39),(0x69598,24,47),(0x3895d,25,29),(3871,25,39),(0x890d4,25,47),(0x59d46,25,55),(63731,25,56),(14195,28,39),(25496,29,29),(0x8d614,29,34),(0x1f47b,29,35),(0x10b70c,29,36),(0x2a52d,29,46),(0x44715,29,48),(0xafa43,29,52),(0x9119a,29,54),(0x50d35,29,55),(0x5e02b,29,56),(22989,30,39),(1301,31,39),(0x15c270,34,59),(0x256cc,35,39),(0x1f8adf,35,44),(0x397df7,35,47),(0x2a679d,35,52),(0x1cdc55,35,56),(0x2124b2,35,58),(0x132f7a,35,59),(221,36,39),(0x443e3,36,46),(0x21d827,36,59),(84937,39,50),(17590,39,52),(0x19bcb,39,54),(23322,40,55),(0x61294,44,48),(0x25293d,44,57),(0xf76b9,44,59),(0xcb7c5,46,47),(0x1c5f1c,46,50),(0x5f275,46,51),(0x4a7c6,46,52),(18692,47,47),(0x2cb463,47,52),(0x3a0715,47,54),(0x87efd,47,56),(0x6ced2,48,54),(0x971b6,48,55),(55564,49,56),(26617,51,59),(0x2068ec,52,53),(0x14eaa3,52,55),(0x8df0c,52,56),(0x181c53,52,58),(0x3003a5,52,59),(0x2fdc3c,53,54),(0x1fd7a6,54,55),(0x187b06,54,56),(0x4998a,54,57),(0x5cb42,54,58),(0x3adbfd,54,59),(0x196b0,55,59),(31440,56,56),(0x622be,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(3,![14,-14,28,8,-13,-40,-15,4,25,16,-19,8,2]),(3364,![7,-3,21,4,-7,-40,-13,11,22,-3,-6,4,5])]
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
theorem conclusion : AffineWireTree.Solves t877 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N877

namespace W113Vega13.C00.N880
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t880
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t880.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xac5260321861ba8,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12f02013902090206020308]⟩,⟨2,0x4e49426ad1238a1e,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350209020106]⟩,⟨2,0x35af29789b0d2e2,0x1000200111100,[.raw 2 0x1fff55f 26 0x12c027d3c19374b35022902280627461f641d28180a0d029315]⟩,⟨2,0x707de4fbda0aa92,0x110010000112,[.raw 2 0x35f7fd7 23 0x139021e3a1932052c01270821021f021d0a170a033713]⟩,⟨2,0x168e29b13b30cf54,0x1210010000111,[.raw 2 0x1df7fd5 8 0x139020c04013002]⟩,⟨2,0x3ccc33b0e408fc6,0x110110200110,[.raw 2 0x35d7fd7 43 0x8813902ac3302c52f02c52e02f72b012a1c291a2701961e01821d0182190a18018c140adf1b013a020304]⟩,⟨2,0xc9c3dfea959df74,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13c02012a012901280127012614214620141a01af11]⟩,⟨2,0x72e1d7c3236a582,0x1001010201011,[.raw 2 0x1f77f75 31 0x13c02030464397d2f052a0129042601a020281d0a1b0a1a28190a0d02f717]⟩,⟨2,0x1a60a29f30fdaba,0x1001001211001,[.raw 2 0x1f7dd7d 43 0x13a02030408813902ac3302c52f02c52e02f72b012a1c291a2701961e01821d0182190a18018c140adf1b]⟩,⟨2,0x3d803a05e184164,0x1001001211011,[.raw 2 0x1f7dd75 35 0x1360201af393237019635643402ac3301c82f01c82e07290c2701263c1d1e0d03db19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t880.length) := [(0x32e4a32a97fd4b83c,1,36),(0x6886a941ff830c0,1,52),(0xdc744ce9186aadfc,2,60),(0x30c16eae4f0d524c,3,13),(0xb94f18fad575f4d0,3,14),(0x1245c51661b54868,3,27),(0x8ef7bb489af19148,3,30),(0x619b97d5a0fc857c,3,31),(0x45b1d4254a505ce,3,40),(0x14c7993cd4743bb0,3,42),(0x9da7686e618a5a16,9,60),(0x1305aaba4e93f6f4,13,13),(0x5c2361c3497ac84c,13,35),(0x6d04eb21de286ac4,13,36),(0x812ef9853a1ecf8a,13,44),(0x414332bdb8e6f0,13,46),(0xca7b9eee58e160,13,52),(0x15f19ef4bda06cb8,13,56),(0x5a0c9ad53af5f030,14,60),(0x3ea946b001d5f4a,21,39),(0xf536c6539a9c6e,23,55),(0x5674975c99feda00,24,36),(0x4dec52fd4d343af0,24,46),(0x1506da0174f07240,24,60),(0xaf23bcd8541bff14,25,36),(0x1d684e004f2c4430,25,46),(0x4c452322b6e19a28,25,52),(0x16027651ec504cf0,25,58),(0x1aae3abed47d9268,26,36),(0x541f978047b671a,26,60),(0x437cd3011700680,27,39),(0x47db1e1f26f532c4,29,29),(0x288b39f60a621b80,29,31),(0x54bc4081d620220,29,39),(0x2d5085735861a0c,29,44),(0xabe819e10be09e72,29,46),(0x79ba2c75da00c0d4,29,51),(0xf562e949d53349c2,29,53),(0x4305ff89a30adeb0,29,58),(0x7f2f6ed4cd76b64,31,46),(0x29926f508a104eb4,31,53),(0x2d0efa5883aed82a,31,55),(0x4a431d6442ca912,32,39),(0xd54751a04ebd7bc8,32,44),(0x53bb8070074360a,32,60),(0x2ee82a0b4c473284,33,60),(0x34f951887d4f328,35,40),(0x65a84a7151e807f4,35,52),(0x661d10402ec64c7c,35,56),(0xcb4ef5f9cf7b92ea,36,46),(0x18380a65aa61193f4,36,55),(0x1263c803975925cb0,36,57),(0x1fdbd4ba2f3159,39,39),(0x2c5a5994b22042,39,42),(0x1c8736293d2d4cf,39,43),(0x1ce686f187339ca,39,46),(0x364312c26c1c9cf,39,47),(0x100670c819578466,39,53),(0x861c01c7bde1798,39,55),(0xbf3f65ccbbf76ec,39,57),(0x6843e90f38f5956,39,60),(0x5b1c1d91805608f,40,46),(0x12b25e3a9bb90640c,44,53),(0xddf9e327f78a132d,44,57),(0x496cff4f46b9a14,45,53),(0x6408beefa835a80e,46,51),(0x4175b31d703e3823,46,55),(0x5803f7c6bd184c73,46,60),(0x186b719d65d5ae9c,47,48),(0x6408beefa835a80e,48,48),(0x2940538f1034777,48,58),(0x560ba5bd2401f39f,50,55),(0x2b043f0ab2552ef6,51,53),(0x3398c2e8ee3e023b,51,57),(0x56650295656588c7,52,55),(0xd52d9997e427be92,52,57),(0x176123828e1f26bfd,53,53),(0xe25804de6a3d2858,53,60),(0x3245975074a6039b,55,58),(0x9884a0d6b95a20f,56,56),(0x378d99d34265e162,57,60),(0x1642ad7af5e3b79bc,59,60)]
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
theorem conclusion : AffineWireTree.Solves t880 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N880

namespace W113Vega13.C00.N882
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t882
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t882.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x313c2f3d16d26e704fb40,0x1000100120100,[.raw 2 0x1fdf7df 25 0x12f020f3c05390a38193701270421041f021d0619060d1e15]⟩,⟨2,0x6a87b3cdf91d92301048,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12f02013502090203020108]⟩,⟨2,0x23aa1ef4b30613b33f398,0x1000210101100,[.raw 2 0x1ff775f 22 0x13d02012a01290128012701261421461d141a01af11]⟩,⟨2,0xbeb8b6ea988edaabc6edc,0x1000120101100,[.raw 2 0x1fdf75f 29 0x13d027d3c7d3901af3703270226281e5a1d141a3219140e5a0d039017]⟩,⟨2,0x1cb552217aeeecf310588,0x100100210100,[.raw 2 0x37dfddf 16 0x1390130012f06013402060203020108]⟩,⟨2,0x21c1c1fa254907675702c,0x1000200110100,[.raw 2 0x1fff5df 27 0x12f020a3d0a3b0f3819370a340227141f0e1d0617040d0a033c17]⟩,⟨2,0x185e03c4457543344a324,0x1000100210100,[.raw 2 0x1fdfddf 35 0x12f0206d23903f43706b936019635132829270a1f01821e781d5a1c0a190a0d088119]⟩,⟨2,0x2545deae2987bb7593218,0x110101021110,[.raw 2 0x35ddf57 8 0x13c020104013102]⟩,⟨2,0x843a365171bf23901100,0x1201101111000,[.raw 2 0x1f5d57f 29 0xa3d053c053b0f3a0a38053319300f2c01270a240412080d2d19013902]⟩,⟨2,0x30f58918f64e8cfb5dd78,0x110101011200,[.raw 2 0x35ddd7f 14 0x13c02013d013a0139020902010a]⟩,⟨2,0x27384c79ea40e4681ebfc,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013d02]⟩,⟨2,0x5bfcb55ffa21fbf9a727c,0x1001010120001,[.raw 2 0x1f777fd 8 0x13102013c020104]⟩,⟨2,0x194e37f2ddca12b24573c,0x111201010001,[.raw 2 0x357ddfd 19 0x53c05350534061d021802120f0d013d020104]⟩,⟨2,0x39a8334c075a287f782c0,0x120101011100,[.raw 2 0x37ddd5f 8 0x13c020134020104]⟩,⟨2,0x73f97fc7d295be6294ca8,0x210010000111,[.raw 2 0x3df7fd5 29 0x139020a3d053c053b0f3a0a38053319300f2c01270a240412080d2d19]⟩,⟨2,0xfb98c33c29e7aaca62dc,0x110020000111,[.raw 2 0x35fffd5 27 0x13902193d0f3c053a0f370a2c0127081d06190217060d0a031917]⟩,⟨2,0x2fec093dc6a89809a7198,0x110010001211,[.raw 2 0x35f7f75 12 0x139020304012f0209020606]⟩,⟨2,0x10ab8a3c317cc6356bc5c,0x110010000211,[.raw 2 0x35f7ff5 17 0x13902013d013c0136012f04090206020d]⟩,⟨2,0x1ac2766cf50c581af2114,0x1010010100102,[.raw 2 0x1df77df 21 0x13d0139013601350134012f020a020f013b020304]⟩,⟨2,0x32765146a0a934e6fc5d0,0x1001001210001,[.raw 2 0x1f7ddfd 27 0x13a0219391937192b181e0c1d021c021b041a0a141810020f7317]⟩,⟨2,0x7d016d8d4382a26f5e8c,0x1001001111002,[.raw 2 0x1f7d57f 25 0x13a020304053d193b3739192f192d01290a1f021d0a145013]⟩,⟨2,0x115e9cb3af2cea1f693c,0x1001001210011,[.raw 2 0x1f7ddf5 22 0x13a02010464396433192e042801271e201e1401c80f]⟩,⟨2,0x36660a23312b97283182c,0x1001010120011,[.raw 2 0x1f777f5 23 0x53b0539053805370531052f0619021402101413013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t882.length) := [(0x4135028bc1c138c57bd10,3,38),(0x238fdac396d17aedab5b4,3,40),(0x31c8c10edbbc3876510ac,3,41),(0x1929971bd7e0b3af959c8,13,25),(0x2b0abeed3b85a13f22a8c0,13,35),(0x59e182fba8077c21481a0,13,53),(0x8f1a47f9ad884e9d3590,14,39),(0x4ae40c9ac112447c5408c,14,56),(0x5bd10c7f03b60a78a2e00,14,57),(0x64c4729671b781f429b90,15,35),(0x26ccab46b2c1970c37b84,15,57),(0xa44aae440ef951c8a7414,16,57),(0x4f74a6b431f723ab40954,17,44),(0x6e51d592b47b297b84ccc,17,47),(0xa7e36fad0f1165621e894,17,56),(0x5beeeecce48b406b7c034,19,44),(0xf33fcb3bea14ac6aa7ddc,20,55),(0x1b2fe5041cf15168a2a840,20,61),(0x6c79e36bb3eb980db552,21,39),(0xc20a61f72eec9ee770a4,22,39),(0x6301fd30df65e83b7708c,22,57),(0xb26d3c3766c1bac2f0fe4,23,55),(0x99494d2144ed058aade04,24,57),(0x28333855cfe00b5452f00,24,61),(0x3a5957ec89ab38d43b0c8,25,25),(0x9be4a869d6ce83897644,25,52),(0x1ad021856a2006275e206,26,39),(0x36d5e4a55839a741ea928,26,56),(0x5d63f296daf3773489e1c,26,57),(0x7350df77bc3f5d1f63108,27,29),(0xf8e7f8eb8aee5156ae88,27,55),(0x9be4a869d6ce83897644,28,46),(0x759f90ef507c2b09870,29,31),(0x2378559d0d1ee36617b70,29,32),(0x899431557a1ef70956890,29,33),(0x2af83530480b4d6ff966c,29,39),(0xbf9a0afee15ade8f5ff38,29,46),(0x9d82eb729b8731b3fbc08,29,48),(0xc71eb1c4fe1eab8236bbc,29,55),(0x1173bcaeca26acf78b6994,29,58),(0x714abd3f964d7c62fffc0,31,46),(0x837c4ffc850e43b181d60,31,52),(0x542a9dd8f2da9d8c96004,31,53),(0x20f2348d2c8165b34858a,32,39),(0x1a1075930ba5e917824940,32,44),(0x27f2a5986a9acc0f4af4,32,56),(0x2defbc7c395b88e361dd0,32,60),(0x1b60025ad98106da8624,33,39),(0x10f2a7b98f4e303fe72a0,33,46),(0xa811125e30f0b2070b608,33,56),(0x1417e33a1028ade45def8,35,38),(0x9841e05989fbf62636b8,35,40),(0x10396f36a91d242c85dd0,35,41),(0x2b8f1e07ef17338d20e0c,38,58),(0x16552494771ae36080526,38,61),(0x25c49509156192b9a998,39,39),(0x93ae8ac5a0f7f94b57,39,42),(0x3551fb9b7875bfe6470b,39,43),(0x2c7853b3b60a3d6890bde,39,47),(0xb651522d5fcfff41ae04,39,57),(0x31087da0a089fa49bdb8,40,53),(0xedba71716bb6bafb99f2,40,57),(0x57f22e26a45d0f4ac702,40,60),(0x166db2370d8595f94cf6,41,61),(0xce0be496b336b0ef386,42,46),(0x166da82a280aa91de4c524,43,43),(0x13100cc1063108efe1eb12,54,56),(0x1724365d2e05f7d505d1e,55,55),(0x1118041955c2a4f597a308,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t882 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N882

namespace W113Vega13.C00.N883
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t883
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t883.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x9bce5d0093b633027c,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c020a3d053c05390a37041e021d021b02190218080d1e15]⟩,⟨2,0x3888d35d74173a07d70,0x1000200110100,[.raw 2 0x1fff5df 25 0x12f020f3b0a370f3401270a240a1f061d0218040d32032315]⟩,⟨2,0x1b510ff3f5f2472ef50,0x1000110120100,[.raw 2 0x1fd77df 32 0x193c64393237193501af2f0327022601fa2428193218140d01fa17013d020304]⟩,⟨2,0x3982d89fa4ddea103b4,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013d02]⟩,⟨2,0x1e0eee0eed965f7f3ac,0x1001101111002,[.raw 2 0x1f5d57f 25 0x53c1e3a05361e32052c01270621041f021d0a173c15013902]⟩,⟨2,0x8e0d8ca7d840d78424,0x1200110101100,[.raw 2 0x1fd775f 8 0x133020c04013d02]⟩,⟨2,0x1ec44ce09cadcd63bf0,0x110101021110,[.raw 2 0x35ddf57 8 0x13c020104013102]⟩,⟨2,0x10526a489a94f7ceacc,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x12f02090401350203020106]⟩,⟨2,0x94f7cc62ece06d183c,0x110101021100,[.raw 2 0x35ddf5f 23 0x13c02053b0539053805370531052f0619021402101413]⟩,⟨2,0x98629f97979b0716c8,0x111001020011,[.raw 2 0x357dff5 8 0x13d02012c020704]⟩,⟨2,0x510610a45b0a27db40,0x210010000111,[.raw 2 0x3df7fd5 8 0x139020130020c04]⟩,⟨2,0x1a42ae17171512d02cc,0x110010000112,[.raw 2 0x35f7fd7 25 0x13902053c1e3a05361e32052c01270621041f021d0a173c15]⟩,⟨2,0x2525d6617a5b34e37c4,0x110010001211,[.raw 2 0x35f7f75 12 0x139020304012f0209020606]⟩,⟨2,0x73eb882f6ad7398a10,0x110010001112,[.raw 2 0x35f7f57 27 0x13902030401963a1932322f4b2c042a01270a1f321d3217029313]⟩,⟨2,0x2d652c176e8438091b8,0x1001010120001,[.raw 2 0x1f777fd 8 0x13102013c020104]⟩,⟨2,0xaed9a24e0ab35a5e4c,0x1001001210001,[.raw 2 0x1f7ddfd 27 0x13a0219391937192b181e0c1d021c021b041a0a141810020f7317]⟩,⟨2,0x2067fdc7c60ec660020,0x1001001211001,[.raw 2 0x1f7dd7d 43 0x13a02030408813902ac3302c52f02c52e02f72b012a1c291a2701961e01821d0182190a18018c140adf1b]⟩,⟨2,0x70764ca0165e091008,0x1001001111002,[.raw 2 0x1f7d57f 25 0x13a0203041e3b4139192f1e2d01291424081f021b0c145f13]⟩,⟨2,0xb08996ce2ca9ad292c,0x1001001211011,[.raw 2 0x1f7dd75 35 0x1360201af393237019635643402ac3301c82f01c82e07290c2701263c1d1e0d03db19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t883.length) := [(0xa5a793ab4a4f8404ee8,3,20),(0x86d0b9f9d314f1559f8,3,29),(0xc634cf6008639105c30,3,33),(0x1064bb732237089b848,3,38),(0x14c9719ecfd83700a28,13,25),(0x80bb94a042fb63f4d90,13,35),(0x47be91e19cbafcd7f00,13,52),(0x625b99d78e4d1180108,13,58),(0x51a4d43d15cf6098344,14,57),(0x8bf0b58d97ccb36ab58,15,44),(0x37b9a3fb252aaf23fd4,18,47),(0x707f451f312efc623bc,20,57),(0xe91bc52f9e55c2e7b98,23,55),(0x3771a6424e6786feec,24,39),(0x543c7d9e353eed12ae4,24,52),(0x50c0ea3cbbe39b2120,24,55),(0x78c4532b489fd8a21d0,24,57),(0x17046eedae7c1a42e98,25,25),(0x91239f24bb7e4bc55a,25,39),(0x7730a0aaee9cc068d0,25,47),(0x5da5d77474bb3572d08,25,52),(0x7ec8b75c4476d393c8,26,39),(0x1632b3b3d6a4cc8d5c78,26,47),(0x61672d0e01c2c8f7950,29,29),(0x4b7e42357944bd4382,29,39),(0x9430d4237b799aae08c,29,43),(0xbf3aaa051387df59d84,29,46),(0x262dbecdf1de1e40,29,48),(0x42af59b0a9da26ba134,29,54),(0xc3c363f82466bfabddc,29,58),(0x72a2436af8937025f0c,29,61),(0x244964e0ac4eba87574,30,55),(0x67ac0d57487d779de8,31,57),(0x4c1a3bf95e01d11e90c,32,44),(0x3d2e08991418276a9a4,32,47),(0x4f93d03b50e9c89a820,35,36),(0x1ca69db6c5a258a9d8,35,40),(0x46ae266c638053d53e0,35,51),(0x43c7a544493f299ec8c4,35,56),(0x23eba4ee8a9da4d9a5d4,36,46),(0x2317a5318340678b830,36,55),(0x49543ce4dbafd77cd144,36,61),(0xaf260da08d7299c2c,38,39),(0x9e7e33dcf5447812e0,38,44),(0x93915be0b8155fabe,39,39),(0x5c3d29841d939aefb,39,41),(0x11600cfc8bea8e352a,39,42),(0x1540b83685fc04152e1,39,43),(0x2988e92880f6608e1a7,39,46),(0x580502cb341beb4770,39,47),(0x732907539603ceebd2,39,55),(0x1a5282f09e986765765,39,61),(0x885609b8d2ab4b1670,40,44),(0x1a031f6f51d67883c6,40,47),(0x42567e82f443d616e6,41,44),(0x96d581d9c1d1a721ea,41,55),(0xdb972b8525d59cf08,42,47),(0x11827c02cb4ccf30c06,43,51),(0xcef32abb23236c3f380,45,57),(0x90c71766b047b2ad464,46,55),(0x4ab8cc352f8e6a0a0e6,47,51),(0x17ec5e2fd2c2dd031ba,48,48),(0x296eda329e0fac33dc0,51,52),(0xc1fac9b7fd2b52ce86,51,55),(0x7b7aef51a72e50b9f52,51,56),(0x45f17af9c896d1910dc,51,58),(0x652ff10b122800b4cdc,52,53),(0x122bf1b77f8cb0659066,52,60),(0x153b386b910d8485c84,53,56),(0x2f5f11af0db2c10de50,54,60),(0x98b00458545184c0aec,55,55),(0x15d8e614741e14596980,56,56),(0x5bcfc8cb5a7746bfbc6,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t883 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N883

namespace W113Vega13.C00.N884
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t884
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t884.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xa735a72af3fe804a35e,0x1000100120100,[.raw 2 0x1fdf7df 25 0x12f02053b0a3905370530041d0218040d14061e030a010f15]⟩,⟨2,0x1e7b15848ca8f095a0f2,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c02053b0a3905370530041d0218040d14060a010f13]⟩,⟨2,0x1c8465c4e01b82c1a1e4,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12f02013902090206020308]⟩,⟨2,0xb202cf00c56dd64a28e,0x1001101111002,[.raw 2 0x1f5d57f 23 0x1e3a1932052c01270821021f021d0a170a033713013902]⟩,⟨2,0x32843f628f1fdb98372,0x1201101111000,[.raw 2 0x1f5d57f 8 0x130020c04013902]⟩,⟨2,0xe34400caf01b5b4e854,0x110010001112,[.raw 2 0x35f7f57 27 0x13902030401963a1932322f4b2c042a01270a1f321d3217029313]⟩,⟨2,0x1e4c20ceebfa14fa7d74,0x110010000112,[.raw 2 0x35f7fd7 23 0x139021e3a1932052c01270821021f021d0a170a033713]⟩,⟨2,0x376c42135c7977bd06,0x110010001211,[.raw 2 0x35f7f75 12 0x139020304012f0209020606]⟩,⟨2,0x1d337b2269ab8ee328d0,0x210010000111,[.raw 2 0x3df7fd5 8 0x139020130020c04]⟩,⟨2,0xf011aa07e75e61c7e60,0x1000100210100,[.raw 2 0x1fdfddf 35 0x12f0206d23903f43706b936019635132829270a1f01821e781d5a1c0a190a0d088119]⟩,⟨2,0x6294ab279c028435e48,0x1001100111012,[.raw 2 0x1f5f577 8 0x132020104013502]⟩,⟨2,0x61590814a43af0786d0,0x1000100111210,[.raw 2 0x1fdf577 10 0x12c0201040135020904]⟩,⟨2,0xcfda8dd0168caa8f6aa,0x110110201110,[.raw 2 0x35d7f57 27 0x19391937192b181e0c1d021c021b041a0a141810020f7317013a02]⟩,⟨2,0xb4c446debe8149ea682,0x1020010101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x3b676ac03293748465e,0x1001001210001,[.raw 2 0x1f7ddfd 27 0x13a0219391937192b181e0c1d021c021b041a0a141810020f7317]⟩,⟨2,0xe905e47e921bea79992,0x1001001210011,[.raw 2 0x1f7ddf5 34 0x13a020104019639193401af337d2e192d042805270126141e141c0a14140f039019]⟩,⟨2,0x9636984184748b26a86,0x1010010201100,[.raw 2 0x1df7f5f 25 0x13b021437193605332d2b012a081e141d081b0a1910135a15]⟩,⟨2,0x12cd0c770edffcae878,0x101101210011,[.raw 2 0x375ddf5 25 0x1437193605332d2b012a081e141d081b0a1910135a15013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t884.length) := [(0x28907377565909b34bb8,1,20),(0xfac5e286c534efed9f54,1,24),(0xc5392f534b71195c6bb8,1,31),(0x803c3b4b58bfbd2d456,1,38),(0xcc8dcf55d7514afa2ec,1,40),(0x829b004d93d2b0ee002,1,42),(0x11f783e43b4638efe16c,2,39),(0x64e7a6b52c991ba468,3,31),(0x1375cbb20df191142d68,3,40),(0x32a36b5525c796ae4682,13,44),(0x1f6f25f323e4d7c116be,13,54),(0x8520e10131d1883a70,17,39),(0x2dfc1e73a583e65edd16,17,47),(0x3bd8e614b4d20f2a59cc,17,51),(0x1f6f25f323e4d7c116be,18,58),(0x5af908d26d53ea743e4,20,25),(0x146281f9001325cda206,20,55),(0x4c1211a20a670c28b2ea,20,57),(0x745d3c8b12768223b24e,23,55),(0x620e95997d8a9b675eb0,24,29),(0x3415d092a9f726735b9e,24,55),(0xc9c18f5e8ea60a5b49fc,24,59),(0x1fa58dddbcf85515ace4,25,25),(0x33b92ea42e7ced6fd2ec,25,29),(0x42730ef5493f507fcd48,25,36),(0x1c44d29f1181d5b96924,25,44),(0x769fd845baea2891f76,25,50),(0xe132b8d4531bbadcbde,25,54),(0x2670ca8293a3bf6ebfb0,25,58),(0x2a62ae6a350ed1034570,26,36),(0x38284acf457fef4f4f4,26,39),(0x4f7259210ead75ae81d0,26,47),(0xab81caef2043537d156,26,51),(0x497e8073ef505c8dc342,26,59),(0x3b43cd1d099b4c1f3b3c,29,29),(0x35797622b50478a37090,29,30),(0x1ebea10716eba74dc48,29,38),(0x71a5aa63c020e01ca22,29,40),(0xd7c5fd07916957d1e4e,29,48),(0x41aa775b14013b52f422,29,51),(0x24f538cd225e073d43a0,30,55),(0x6bfa352a3561ea9b05e0,31,55),(0x1b4b606856a663de754e,31,59),(0x2c463564864ab87d6ab4,32,36),(0x305f8511dbaa68264c1e,32,44),(0x3da4813bb63dd911639c,33,36),(0x2d4845bdd8a8a06de9a,33,39),(0x4e402172f63d42366d3c,35,51),(0xe220691197dda791068c,35,56),(0x149e9b8f25f327ab4c6de,36,46),(0x2b1cc9db1bdcbc7932bc,36,54),(0x9e93ffbe607f22ab557,38,59),(0xab52fd2bfcdfcd598e,39,39),(0x9d40c482ff574140a4d,39,43),(0x522de16a96e2b083f81,39,46),(0x4d728e9b847f75ae025,39,53),(0x80c228e4294365d6ca0,39,54),(0x32b198107670390b6f1,39,55),(0x50d3d67bae8003078bb,39,58),(0xb151b427e691479f6e3,40,59),(0x2030b896f3832656b39,41,55),(0x9bff808df42986d37cc,41,59),(0x92f510975de6cebec335,43,47),(0x89c80afebefbe883020d,43,56),(0x1193668390f31bcb5317,46,51),(0x31f454bf14745a34908c,47,48),(0xd4f105619179b5884c15,47,55),(0x137f068d08f9a4062ec5c,48,50),(0x2499202c310d006e7fa1,51,58),(0xbcbd2b24f4cf28ea942e,54,56),(0x65bfba49a8eded4bd28e,56,56),(0x96ac730b11c36ff3c3ec,56,57),(0x698537a3020aebecdc79,56,58),(0x26ad182ce5aef6afcd2,57,57)]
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
theorem conclusion : AffineWireTree.Solves t884 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N884

namespace W113Vega13.C00.N887
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t887
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t887.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x5aba6,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c02053b05370a350530041d0218040d14010f11]⟩,⟨2,49586,0x1001010110002,[.raw 2 0x1f775ff 8 0x13102013a020304]⟩,⟨2,0x3909e,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020135020104]⟩,⟨2,0x19ccf,0x110012000111,[.raw 2 0x35f7fd5 8 0x135020104013902]⟩,⟨2,0x26270,0x1020010101110,[.raw 2 0x1ff7757 27 0x13b020a3905382835053419320530052f052d01261e1d02184b17]⟩,⟨2,2393,0x121101010001,[.raw 2 0x375ddfd 27 0xa3905382835053419320530052f052d01261e1d02184b17013b02]⟩,⟨2,80818,0x110010200111,[.raw 2 0x35f7fd5 10 0x1350222020106013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t887.length) := [(2441,0,0),(5114,0,1),(4873,0,2),(4660,0,3),(4878,0,4),(5111,0,5),(5018,0,6),(5081,0,7),(4942,0,8),(5072,0,9),(4836,0,10),(4913,0,11),(4961,0,12),(2277,1,1),(5159,1,2),(5708,1,3),(5164,1,4),(4627,1,5),(4838,1,6),(4629,1,7),(5055,1,8),(4649,1,9),(5234,1,10),(5045,1,11),(4943,1,12),(0xd1c34,1,35),(0x3d5407,1,36),(0x271a59,1,47),(0x7b7af2,1,51),(0x7f190,1,52),(0x1740f1,1,53),(0x1b20b1,1,56),(2442,2,2),(4581,2,3),(4855,2,4),(5088,2,5),(5013,2,6),(5118,2,7),(4923,2,8),(5127,2,9),(4819,2,10),(4908,2,11),(4946,2,12),(0x1a951,2,47),(1823,3,3),(4616,3,4),(5547,3,5),(5182,3,6),(5547,3,7),(4804,3,8),(5540,3,9),(4454,3,10),(4787,3,11),(4963,3,12),(0xa78c4,3,25),(0x13de64,3,36),(0xfd39d,3,48),(0x3658a9,3,51),(0x2374b1,3,56),(0x273c41,3,57),(0x35e2aa,3,59),(2420,4,4),(5179,4,5),(5012,4,6),(5121,4,7),(4884,4,8),(5092,4,9),(4828,4,10),(4901,4,11),(4989,4,12),(2348,5,5),(4841,5,6),(4680,5,7),(5035,5,8),(4751,5,9),(5173,5,10),(5026,5,11),(4960,5,12),(2462,6,6),(4849,6,7),(4992,6,8),(4844,6,9),(5058,6,10),(4997,6,11),(4955,6,12),(0x132934,6,51),(2346,7,7),(5045,7,8),(4715,7,9),(5175,7,10),(5036,7,11),(4944,7,12),(2468,8,8),(5034,8,9),(4908,8,10),(4951,8,11),(4949,8,12),(2348,9,9),(5168,9,10),(5033,9,11),(4985,9,12),(2390,10,10),(4897,10,11),(4967,10,12),(2467,11,11),(4962,11,12),(2476,12,12),(0x2b4999,12,55),(0x5c304,13,29),(0x39cf3,13,54),(87090,13,55),(0x90585,13,59),(2336,14,47),(4567,14,56),(0x8bc17,14,59),(35787,18,55),(0x4d716,20,43),(77916,24,29),(0x4aa5e,24,35),(0x4c61b,24,51),(17839,24,52),(58019,24,54),(72818,24,58),(0xa17c1,24,59),(0x1df52,25,44),(96773,25,54),(0x73c14,25,55),(0x3d1cf,25,56),(0xacd3b,25,59),(0x3d45a,29,29),(0x469e2,29,31),(0x33b3e,29,36),(0x5da1d,29,51),(3968,29,53),(0xf4109,29,55),(0xe2ba9,29,59),(0xec1c3,31,59),(0x230f0,35,39),(0x82949,35,47),(0x25d93a,35,56),(0x11ef32,35,57),(0x119944,36,48),(0x171b16,36,53),(0x224890,36,55),(57390,39,47),(0x18c572,43,44),(0x750c8,43,47),(0x7f6dd,43,50),(0xe6c6c,43,52),(0x7ab6f,43,56),(0x1aa5e,44,48),(0x2864b9,44,59),(0xef235,46,51),(0x45475,47,47),(0xd4776,47,53),(0x10e1b5,47,54),(0x2f4cb,48,52),(0x1b2f9,49,55),(0x1fe5ef,51,53),(0x1715e9,51,55),(65884,52,53),(0x11cc6e,52,55),(0x207f8a,52,59),(0xff4b6,53,55),(0x20b57,53,56),(0x23ae1,54,57),(0xd990a,55,57),(6426,56,56),(0x542b8,56,59),(0x8e9b7,57,57),(0x19b8f,57,59),(20141,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(59690,![1,0,4,0,-1,-1,-1,-1,0,3,-1,-1,-1]),(0x2b903,![0,2,0,0,1,0,1,0,3,-1,1,-3,-4]),(1914,![9,-22,11,40,11,-18,-7,-18,5,-17,15,5,0])]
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
theorem conclusion : AffineWireTree.Solves t887 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N887

namespace W113Vega13.C00.N889
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t889
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t889.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x12f17dd29484e4,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12f02013502090203020108]⟩,⟨2,0x3fb40784bbf84,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350209020106]⟩,⟨2,0xdcd11296242f4,0x1001010110002,[.raw 2 0x1f775ff 8 0x13102013a020304]⟩,⟨2,0xeb9d8cb8fe1f8,0x1000210101100,[.raw 2 0x1ff775f 22 0x13c02012a01290128012701261421461d141a01af11]⟩,⟨2,0x222678b78e124,0x1000210101110,[.raw 2 0x1ff7757 36 0x13c02010403903b323919384b35323402de2e192d192c0d28022601c81d01820e06eb19]⟩,⟨2,0x1d30af8c829e8,0x1000200110100,[.raw 2 0x1fff5df 37 0x12f0201af3c7d3b02c53803a93764340129222702de1f01f01d28195a170a14280d07cf1b]⟩,⟨2,0x73a1e34f6bb98,0x1000200111100,[.raw 2 0x1fff55f 41 0x12c0204a63c7d3b7d3801fa3703a93402ac330329202702c01f04b01d01961b01aa1901aa0d0cc01b]⟩,⟨2,0x60cbc7fb9a474,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020135020104]⟩,⟨2,0xc218c1c8be70,0x1010210101110,[.raw 2 0x1df7757 10 0x13c020a020106013b02]⟩,⟨2,0x1e2ac2582c78c,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013c02]⟩,⟨2,0xae96f4c94969c,0x1010010200111,[.raw 2 0x1df7fd5 21 0x23c0138013604350334022f012e0e010411013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t889.length) := [(0x1286bfa23ae724,1,16),(0x3d41bf3c8ec888,1,20),(0x2b02c073bd5694,1,22),(0x12d9db867f1fff4,1,29),(0x8565849ba78798,1,36),(0x7b27cf1ab57bce,1,52),(0x7e5e50435f579c,1,54),(0x3aa2cf75712e502,1,60),(0x4df5fd20e7f66,2,39),(0x550780b7e5738,3,31),(0x17da54e4c6ea0,3,32),(0x7525546ad0788,9,29),(0x5efd97f806abc,9,39),(0x5aef9edc09d038,13,35),(0x1b91cb364c1dec,13,44),(0x94300370b2de4,13,54),(0xcc7a2db327218,13,56),(0x7643930cfde1bc,13,60),(0x1778d53d80918,14,22),(0x64a9954823604,14,54),(0x25c524ad83e3e,14,56),(0x256b68a9ee1d9c,15,35),(0x6e403c2d11e00,16,44),(0x15c6b583b62c8,16,47),(0x1737fba862062c,18,55),(0x83e0020bfa148,22,22),(0x2ce457e780d84c,22,53),(0x1bb54367c50060,24,29),(0x515971e503fd34,24,35),(0x5a6fd59830538,24,54),(0x4464c58fe731c,24,56),(0x314dcd88c49544,24,60),(0x3f1dcd12eaa880,25,35),(0x13598ea25410e4,25,47),(0xa309d5eac05b8,25,56),(0x23f152f457c248,26,35),(0x3c98d6c84fc9e,26,54),(0x1cf1a5ec852dc,26,56),(0x549b4442bcb38,29,29),(0x447e347456430,29,43),(0x554dca590ee018,29,46),(0xdbe63cdbd7818,29,47),(0x768b7beb8d9460,29,53),(0x6caa5b0aedbb98,29,55),(0x7c516bb884e6c,35,38),(0x1edfcf4abf37a,35,41),(0x1c90f0eadf6960,35,43),(0x3a7f638d106bac,35,46),(0x1acf5deabeba54,35,55),(0x2e60c24dc56c52,35,56),(0x8c69e8a7a858a,36,55),(0x19bfc54e7be5,39,39),(0x3c7c857ba15d,39,47),(0x924d772a2680,39,53),(0x2a7cbfe9c772c,39,55),(0x1388e2ac9f413,39,58),(0x47a12f19e857c,39,59),(0xd5b8b2cbbb348,39,60),(0x55ea25f8b63c,41,47),(0x388dd48f08a311,44,44),(0x693a8c4c89380d,44,56),(0x3fbe073d9c7ce0,44,57),(0x19c150aca36ff42,44,60),(0xc1589bd3f9ef0,46,46),(0x1704b13b159eda,46,52),(0x88a3a3acc76678,46,60),(0x3116c318bddce7,47,47),(0x2f7620027b6c78,47,48),(0xd404fea5c6c78,47,55),(0x1852948fa2c7b1,48,48),(0x2c3b1e13462d4e,52,55),(0x137f4ecc8fa4fa,53,54),(0x1ba3377fd38aef0,53,60),(0xa629567096749,54,55),(0xa24d4634cfe9e,55,57),(0x1bd99639038f427,55,60),(0x5aa0b5c9a9347,56,56),(0x13cf7e10137b05,57,57),(0x19759ee89ba521,59,59)]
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
theorem conclusion : AffineWireTree.Solves t889 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N889

namespace W113Vega13.C00.N891
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t891
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t891.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x50bbea37fcea95a872f48,0x1000200110100,[.raw 2 0x1fff5df 39 0x12f0201e13d01af3b01e13803a93701c8340128222702ca1f01aa1d141b5a175014500d08b31b]⟩,⟨2,0x1b33b229686a3fb5634970,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c02053c05370535021e021d0218040d0a010f11]⟩,⟨2,0x381ad0f69eaae7219b70,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350209020106]⟩,⟨2,0x9204d92fb9771d13f4550,0x111001020011,[.raw 2 0x357dff5 8 0x13c02012c020704]⟩,⟨2,0x85cb1716fb24a96617a30,0x100100210100,[.raw 2 0x37dfddf 16 0x13c0133012f06013402060203020108]⟩,⟨2,0x775cf2831b87a9032b68,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b0201340206020106]⟩,⟨2,0x54fc27da12455108d1b10,0x211001010011,[.raw 2 0x3d7ddf5 8 0x13c020133020c04]⟩,⟨2,0x294accce80cf014a304a8,0x110101001112,[.raw 2 0x35ddf57 8 0x13a020304013102]⟩,⟨2,0x2767d072e5865632ad4f0,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020135020104]⟩,⟨2,0xb2f04109a5a2c9d8b1408,0x1001010110002,[.raw 2 0x1f775ff 8 0x13102013a020304]⟩,⟨2,0x41199d1e81ab0e2e04b08,0x1001010210001,[.raw 2 0x1f77dfd 29 0x13102143d1e3a0a36142e052b022728230420041e021d021602104119]⟩,⟨2,0x18a856c9c2ba376791e90,0x1200110101100,[.raw 2 0x1fd775f 8 0x133020c04013c02]⟩,⟨2,0x216c5709a81c6b2fdd110,0x100101011012,[.raw 2 0x37ddd77 28 0x13d02193b0f37323528340a31412f012a02260a1d3216060e018c17]⟩,⟨2,0x84c4ec9bf33e98cd419f0,0x200101011011,[.raw 2 0x3fddd75 29 0x13d02283c2838373728351e3428335f2f0f2e052b0527120e0c0d5519]⟩,⟨2,0x23c8c29e5efb29aa7848,0x101101010002,[.raw 2 0x375ddff 14 0x13b0201350134012c020304010a]⟩,⟨2,0xe88d566eaeb3754a2d4f8,0x110012000111,[.raw 2 0x35f7fd5 8 0x135020104013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t891.length) := [(0x1ec8774c07a39a9012b08,1,42),(0xc809c750bb2794a29764,3,40),(0x52c57cd904bd4807c192e0,13,35),(0x9c77a2689a32f50557e8,13,39),(0x3ee0ab79180ccd34749180,13,52),(0x1dffae7514858964c5dfa0,13,61),(0x3115abc95f0de67e705c0,14,14),(0x11768281439d8a7903e858,14,53),(0x18b5d80b030f815d9e544c,15,53),(0x30c177a1f3e23e80e678f0,16,35),(0x107812cbc9b1e45904714c,16,53),(0x158e6e5856630667ac7a38,17,35),(0xc132843786dbcfbaef730,17,44),(0x13403235ff3a302d54c458,17,47),(0xf402df7be9be08f1e7fc8,17,56),(0x10b3b0efa4106b92b81ea8,18,35),(0x732402a5cb1261c7399e0,19,35),(0x2ff4024e1869e20c0e88,20,39),(0x159c5c7bc6e93379973df8,20,51),(0x7662779999a383059b2d0,20,53),(0xbbbac8e6cab57ecd05008,20,55),(0x137be1a11e19bfaaaca20,21,39),(0x98ad846e4e826b8bcc5f0,22,22),(0x131ac8cde638f32d247d0,22,26),(0x25e614e95e8164ade6afb8,23,55),(0xfa5654606b9f518fdc400,23,60),(0xb74d2d2c780baa3ac5fa0,24,35),(0x2283e3a270355adaa280a,24,39),(0x14f1f728ff6ce8524026f8,24,52),(0x2323de02846e5b4a8857d8,24,53),(0x2f2550197d55c85ceb220,25,29),(0x1aea07df47ca2c91bfca8,25,39),(0x362ab64a468aeead8e4170,25,52),(0x9904aed00123089de3c38,25,54),(0xdca171b26e72b2f9c4b0,25,57),(0x15676f90ce5a0fe73718a,26,39),(0x2b3277bdc8442544be5768,26,47),(0xbca6e65aa226615c8bc10,26,51),(0x167409d9084ed038c7f188,26,61),(0x191b9e388b84c9c4d544,27,39),(0x11dc2e40558e982862d1e8,28,47),(0xd67acda8fb9e1f5249a60,29,29),(0x7ed9cd04dbc20359bdd10,29,30),(0x5ea5ec8835274747dba10,29,31),(0x258af9876812660f56216,29,39),(0x34568a41d7cdbd0bca868,29,46),(0x2bd71ee29fd70cab4a5c80,29,55),(0x20e7330a6d379b59262e54,30,52),(0x712b8db9c457d4a028cec,30,61),(0x7278e0588a3f98386e690,31,31),(0x32214dae7f090d8723e08,31,55),(0x755a0081d99a5dcc1c4e0,32,47),(0x1dbc1266d61c216a510c8,33,39),(0x14882076c32eee8aa1d8c8,35,47),(0x5312db8a1f306dd4c26f,38,39),(0x3f66734afe92667a751c2,38,44),(0x2a29f067657ae57c7010a,38,47),(0x5bd3ef6558fb5c7b8619a,38,52),(0x7a99daf1bc1c53cc9914,38,56),(0xad2ba928f7e4f48092dae,38,61),(0x288e4c66a7acbcdb1cae,39,39),(0x27297316faf48c2ee985c,39,46),(0x18b5a37b5135105073d97,39,60),(0x24d9b781bd3839bd3bdfc,40,46),(0x5be0b8797090b149d2c2,40,53),(0x21b291fc6dc58b3d03ecc,40,60),(0x104ead80ee0e59df912b8,41,60),(0x3a1d5ce7e678ac6eb4d64,41,61),(0x23c3cb20b1ff7729a4180,42,47),(0x12da490640d42464e642c,42,53),(0x1308a5a9e34163d0f690,42,55),(0x1df0d18ff0c496d9c699a0,44,56),(0x36254932286911613929e0,46,52),(0x7ae220975af1ad46e62d0,50,55),(0x32988a298d3fc1648f31dc,51,51),(0x21b1dacb0f8b6a9bbee1cc,56,56)]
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
theorem conclusion : AffineWireTree.Solves t891 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N891

namespace W113Vega13.C00.N892
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t892
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t892.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,95222,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12f02013502090203020108]⟩,⟨2,0x2d277,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c02053c05370535021e021d0218040d0a010f11]⟩,⟨2,0x19d6d,0x1001010110002,[.raw 2 0x1f775ff 8 0x13102013a020304]⟩,⟨2,20582,0x1001010111002,[.raw 2 0x1f7757f 8 0x137020c04013a02]⟩,⟨2,91989,0x1020110100100,[.raw 2 0x1fd77df 10 0x13d022404013c020304]⟩,⟨2,92886,0x1020110101100,[.raw 2 0x1fd775f 10 0x13d0224020306013c02]⟩,⟨2,0x2c295,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020135020104]⟩,⟨2,83424,0x120101010011,[.raw 2 0x37dddf5 10 0x13c022404013d020304]⟩,⟨2,703,0x120101011011,[.raw 2 0x37ddd75 10 0x13c0224020306013d02]⟩,⟨2,24333,0x1021010100100,[.raw 2 0x1f777df 10 0x13d02013c0224020306]⟩,⟨2,34130,0x1001001211011,[.raw 2 0x1f7dd75 12 0x13602013d013c0133022408]⟩,⟨2,41175,0x110012000111,[.raw 2 0x35f7fd5 8 0x135020104013902]⟩,⟨2,43882,0x1010210100110,[.raw 2 0x1df77d7 12 0x13d0224020106013b020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t892.length) := [(11939,0,0),(23595,0,1),(23831,0,2),(23731,0,3),(23686,0,4),(23539,0,5),(23639,0,6),(23478,0,7),(23632,0,8),(23781,0,9),(23562,0,10),(24008,0,11),(23948,0,12),(11956,1,1),(23796,1,2),(23670,1,3),(23739,1,4),(23810,1,5),(23806,1,6),(23705,1,7),(23901,1,8),(23768,1,9),(23799,1,10),(23191,1,11),(23153,1,12),(0x17d099,1,51),(0x1584c0,1,52),(0x46009,1,58),(0x16fa15,1,59),(12188,2,2),(23691,2,3),(23535,2,4),(23363,2,5),(23664,2,6),(23453,2,7),(23744,2,8),(23950,2,9),(23689,2,10),(23577,2,11),(23425,2,12),(11820,3,3),(23739,3,4),(23678,3,5),(23652,3,6),(23703,3,7),(23663,3,8),(23674,3,9),(23681,3,10),(23655,3,11),(23675,3,12),(0x286f3,3,13),(0x421d3,3,56),(11929,4,4),(23720,4,5),(23831,4,6),(23620,4,7),(23911,4,8),(23581,4,9),(23754,4,10),(23612,4,11),(23516,4,12),(12013,5,5),(23652,5,6),(23944,5,7),(23637,5,8),(23820,5,9),(23674,5,10),(23422,5,11),(23551,5,12),(11956,6,6),(23669,6,7),(23953,6,8),(23418,6,9),(23917,6,10),(23423,6,11),(23313,6,12),(0x2348ae,6,51),(11946,7,7),(23629,7,8),(23781,7,9),(23666,7,10),(23654,7,11),(23768,7,12),(12042,8,8),(23437,8,9),(23981,8,10),(23153,8,11),(22996,8,12),(12109,9,9),(23417,9,10),(23521,9,11),(23675,9,12),(11972,10,10),(23450,10,11),(23336,10,12),(12337,11,11),(24792,11,12),(12506,12,12),(0x2e8a3d,12,35),(0x49c881,12,44),(0x19291e,12,55),(0x562a3,13,35),(0x249bc,13,52),(7169,18,39),(0x1bb01,18,47),(23399,19,39),(0x28914,20,35),(14178,22,39),(31419,22,44),(2820,23,47),(0x1e3285,24,35),(0xcbecb,25,35),(4272,25,39),(0x1c951,25,52),(0x3599e,25,54),(2888,26,39),(0x1ce50,28,47),(0x5352c,29,46),(0x26371,29,60),(5783,31,39),(6287,31,51),(0x5dfb1,33,44),(5640,34,39),(0x77e6d,35,36),(0x208e1e,35,56),(0x41e15,36,44),(0x380001,36,55),(0x2c154b,36,60),(29276,39,51),(0x18c62,39,52),(31579,39,53),(4108,39,55),(11971,39,56),(60256,42,47),(0x36cb1,43,57),(0x49b6b,44,44),(0x62d1c,44,46),(0x190baf,44,52),(0xaefe7,44,54),(0x4694c,44,57),(0x2e964,45,47),(0x166db9,46,51),(0x75498,46,57),(46895,46,59),(0x31059,47,47),(0xb6618,47,49),(0xe14ca,47,51),(24994,47,53),(0xaa557,48,57),(0x92a04,51,51),(0x31203,51,53),(0x1075a9,51,55),(23785,51,58),(0x3f2ad,51,59),(0x135fc1,52,53),(0x245a0d,52,55),(0xed72c,52,60),(0x757e2,53,54),(0x9154e,53,58),(0x7ebf9,53,59),(0xa3843,54,55),(0xb9a30,55,56),(0xc6e6f,55,58),(0x1690d5,55,59),(0x180083,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(724,![12,4,40,0,-10,-13,-11,-12,-6,27,-11,-4,-6]),(24545,![1,-2,-1,0,-1,0,-1,0,-2,0,-1,3,4]),(1086,![8,-16,-5,0,-6,-4,-12,1,-21,2,-12,33,40]),(183,![8,-7,22,0,0,-40,20,-24,20,-40,21,24,0])]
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
theorem conclusion : AffineWireTree.Solves t892 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N892

namespace W113Vega13.C00.N893
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t893
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t893.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x5d191812c403a31ccd9db2a,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020135020104]⟩,⟨2,0x522d4ea2bc1a6daa09bf6f4,0x1000100121100,[.raw 2 0x1fdf75f 17 0x12c02053a0535021e041d021a020d0a0d]⟩,⟨2,0x1fdfcf36821060110e1dbf2,0x1001010121000,[.raw 2 0x1f7777f 25 0x13a020f35232f012918210220061e0c1d021b081a080e4b15]⟩,⟨2,0x22f3dada7081a3282320e66,0x1001001211011,[.raw 2 0x1f7dd75 25 0x136020a3a143505340f330f2f0a23021e0a1d041404101915]⟩,⟨2,0x1e2e4c53ac304456184bde,0x110101020111,[.raw 2 0x35ddfd5 25 0xf35232f012918210220061e0c1d021b081a080e4b15013a02]⟩,⟨2,0xbff72fe80bf18852573a1c,0x110121000111,[.raw 2 0x35ddfd5 23 0x1e351e2f01290a21181f021d161b0c190c107313013a02]⟩,⟨2,0x5de68dccd29d0056acbae2,0x110101200111,[.raw 2 0x35ddfd5 33 0x1438463628351e343233019b2f012a032701be23401f3e1d0a1602127d1b013a02]⟩,⟨2,0x1aabeb9d1bbcfae01d84416,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1350134012c040108013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t893.length) := [(0x883623adbbea468c3373a8c,1,20),(0x3df687256689265f94d72e,2,39),(0x503891f7ff64cefbc7dbbc4,3,16),(0x146db21bea0c0363f20887e4,3,30),(0x2a98a4dffdf9196089bd410,3,40),(0xa6c72cfbe49a8887b1cc6a,3,41),(0x62b46ecf3d1459e48f49600,13,52),(0xd788f4f40dbbbce8d9843e,13,54),(0x14301e4fa539d59a32bdc6c0,14,35),(0x3bd0ddf88210594c09aa86,14,39),(0x3aa2919889338949b3e1498,14,47),(0xb3e10e9029db2f9b66af22,14,53),(0x71560f379b23e425163948a,16,44),(0x11bc74159fb5a1a7c5f338e,16,52),(0xbb51ed6cc54a3a8d8fe13c4,17,47),(0xcf6c86dea803af4c6d2ed4,18,35),(0x14c2ffd89b19b903b9c891c,18,47),(0x35d571a0ec0ed54c31b156,18,54),(0x631c111d78ebbffb1386fc,18,56),(0x16c6ec1cafca11751ed2ab4,19,58),(0xcb6c412eca600b3c7dc660,20,46),(0x73694f4fc4c963b33aac2,20,55),(0x205b1887044e8511aee620,21,29),(0xdcb70bea9fc2ea41de0cbaa,22,47),(0x355311ba4afcbb1af3572aa,22,52),(0xf0572dd335d520ba9e6c660,24,35),(0xb0117a9b69d3c18226f148,24,51),(0x24e4a6af7af9ffe325d77e4,25,29),(0x10dffe285281c5becbecb22,25,54),(0x278adca9b4fa35980aef12,26,39),(0x1ee44137db7affb78bd2acc,26,52),(0xb50fdf2962f4539935734,27,52),(0x4ec549b2c16f92f3dc35a9e,28,47),(0x409a7ec6b4fb154f4b44bd0,28,58),(0x1ea886c4c41158463ec8860,29,29),(0x4cc7a09bf075e6199d13408,29,30),(0x4e067a2dab1a620862eace8,29,32),(0x127ed80ab2e97e739acf40,29,40),(0x44d547e0f9c9422abeb310,29,41),(0xc8ee34cd06315c0cbf6bce,29,42),(0x2016a9c0bb613374c8c3fc2,29,52),(0xa8f57130f5cd034a0c9afb2,29,53),(0x4de92fc4aeee11531b7d7ec,30,36),(0x4360b43ba69fa5841a2fd50,30,52),(0x477d0a544e8ba10da0085b0,31,36),(0x1762a6934ebb64ff2231b48,31,46),(0xa540a9b84b02e99a76b94a2,32,44),(0x1df351c9b103798633cf62a,32,51),(0x22ed8f604c1211ea78377ee,35,39),(0xe835a324d0f3ef9f4d5384,35,40),(0x2151c40c4e1f20ce4c81789c,35,50),(0x11369181bc590152dd2f6db2,36,46),(0x1f23a6f763bdcfcfefe8d37a,36,54),(0x116ef368015bdf47c6d9ca08,36,55),(0x9ae9ce54e03c07e72e4632,38,58),(0x95465f5b94147038b5d24,39,39),(0x94e8aff6d9bac12f9ee5fe,39,43),(0x8d192bb7d1b87f407f07b4,39,47),(0xba635b6b3d437c69d9a102,39,53),(0x6bb6cc4e5ca8eaa841e79c,39,55),(0x15d66d64e07c1e504ee4c,39,58),(0x61deb07b635632513eb5da,40,51),(0x5fbeaba67e0bd255ebf420,40,58),(0x65008599c98f904ae5f2eb,41,51),(0x7ea49a49f7d2279b2139c,41,55),(0xe39f60a03f439c26265029,41,58),(0x33ff916873993d981701f5,42,58),(0x1c37a7254f8b5204215c3bf,43,57),(0x1a963799abc5c08266607e7,46,46),(0x24aa8787d871380354b6aa5,46,51),(0x7f4d969d1baed52dc275aa4,46,52),(0x4b33067e9b93d004fb8480c,47,51),(0x8a8f9cd9ded03873e2a0022,47,55),(0x5442937e7e8c404cee796ba,47,56),(0x4165bc8e158e8010fc172d7,50,53),(0x331323fbe0a00cbfc8d4c94,51,51),(0x1eab8ab5eee69bb2d8a797f,52,53),(0x2aac8777b3e2b085b27a215,52,55),(0x1c55740f63b4866cb421c82,53,56),(0x11f637e649e685700955c71a,54,54),(0xca5a7ed950bfba5268ad7b1,54,56),(0x4fe08c9522e3ed80c55080c,54,57),(0xd68e2ea34924faf6f1611e7,56,56),(0x79b03549ab636c8d18da0b,56,57)]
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
theorem conclusion : AffineWireTree.Solves t893 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N893

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve893 : AffineWireTree.Solves t893 goal := N893.conclusion
theorem solve892 : AffineWireTree.Solves t892 goal := N892.conclusion
theorem solve891 : AffineWireTree.Solves t891 goal := N891.conclusion
theorem solve890 : AffineWireTree.Solves t890 goal := AffineWireTree.combine t890 l890 goal solve891 solve892
theorem solve889 : AffineWireTree.Solves t889 goal := N889.conclusion
theorem solve888 : AffineWireTree.Solves t888 goal := AffineWireTree.combine t888 l888 goal solve889 solve890
theorem solve887 : AffineWireTree.Solves t887 goal := N887.conclusion
theorem solve886 : AffineWireTree.Solves t886 goal := AffineWireTree.combine t886 l886 goal solve887 solve888
theorem solve885 : AffineWireTree.Solves t885 goal := AffineWireTree.combine t885 l885 goal solve886 solve893
theorem solve884 : AffineWireTree.Solves t884 goal := N884.conclusion
theorem solve883 : AffineWireTree.Solves t883 goal := N883.conclusion
theorem solve882 : AffineWireTree.Solves t882 goal := N882.conclusion
theorem solve881 : AffineWireTree.Solves t881 goal := AffineWireTree.combine t881 l881 goal solve882 solve883
theorem solve880 : AffineWireTree.Solves t880 goal := N880.conclusion
theorem solve879 : AffineWireTree.Solves t879 goal := AffineWireTree.combine t879 l879 goal solve880 solve881
theorem solve878 : AffineWireTree.Solves t878 goal := AffineWireTree.combine t878 l878 goal solve879 solve884
theorem solve877 : AffineWireTree.Solves t877 goal := N877.conclusion
theorem solve876 : AffineWireTree.Solves t876 goal := N876.conclusion
theorem solve875 : AffineWireTree.Solves t875 goal := N875.conclusion
theorem solve874 : AffineWireTree.Solves t874 goal := AffineWireTree.combine t874 l874 goal solve875 solve876
theorem solve873 : AffineWireTree.Solves t873 goal := N873.conclusion
theorem solve872 : AffineWireTree.Solves t872 goal := AffineWireTree.combine t872 l872 goal solve873 solve874
theorem solve871 : AffineWireTree.Solves t871 goal := AffineWireTree.combine t871 l871 goal solve872 solve877
theorem solve870 : AffineWireTree.Solves t870 goal := AffineWireTree.combine t870 l870 goal solve871 solve878
theorem solve869 : AffineWireTree.Solves t869 goal := AffineWireTree.combine t869 l869 goal solve870 solve885
theorem solve868 : AffineWireTree.Solves t868 goal := N868.conclusion
theorem solve867 : AffineWireTree.Solves t867 goal := N867.conclusion
theorem solve866 : AffineWireTree.Solves t866 goal := N866.conclusion
theorem solve865 : AffineWireTree.Solves t865 goal := AffineWireTree.combine t865 l865 goal solve866 solve867
theorem solve864 : AffineWireTree.Solves t864 goal := AffineWireTree.combine t864 l864 goal solve865 solve868
theorem solve863 : AffineWireTree.Solves t863 goal := N863.conclusion
theorem solve862 : AffineWireTree.Solves t862 goal := N862.conclusion
theorem solve861 : AffineWireTree.Solves t861 goal := N861.conclusion
theorem solve860 : AffineWireTree.Solves t860 goal := N860.conclusion
theorem solve859 : AffineWireTree.Solves t859 goal := AffineWireTree.combine t859 l859 goal solve860 solve861
theorem solve858 : AffineWireTree.Solves t858 goal := AffineWireTree.combine t858 l858 goal solve859 solve862
theorem solve857 : AffineWireTree.Solves t857 goal := AffineWireTree.combine t857 l857 goal solve858 solve863
theorem solve856 : AffineWireTree.Solves t856 goal := N856.conclusion
theorem solve855 : AffineWireTree.Solves t855 goal := AffineWireTree.combine t855 l855 goal solve856 solve857
theorem solve854 : AffineWireTree.Solves t854 goal := N854.conclusion
theorem solve853 : AffineWireTree.Solves t853 goal := N853.conclusion
theorem solve852 : AffineWireTree.Solves t852 goal := AffineWireTree.combine t852 l852 goal solve853 solve854
theorem solve851 : AffineWireTree.Solves t851 goal := AffineWireTree.combine t851 l851 goal solve852 solve855
theorem solve850 : AffineWireTree.Solves t850 goal := N850.conclusion
theorem solve849 : AffineWireTree.Solves t849 goal := N849.conclusion
theorem solve848 : AffineWireTree.Solves t848 goal := N848.conclusion
theorem solve847 : AffineWireTree.Solves t847 goal := N847.conclusion
theorem solve846 : AffineWireTree.Solves t846 goal := AffineWireTree.combine t846 l846 goal solve847 solve848
theorem solve845 : AffineWireTree.Solves t845 goal := N845.conclusion
theorem solve844 : AffineWireTree.Solves t844 goal := AffineWireTree.combine t844 l844 goal solve845 solve846
theorem solve843 : AffineWireTree.Solves t843 goal := AffineWireTree.combine t843 l843 goal solve844 solve849
theorem solve842 : AffineWireTree.Solves t842 goal := N842.conclusion
theorem solve841 : AffineWireTree.Solves t841 goal := AffineWireTree.combine t841 l841 goal solve842 solve843
theorem solve840 : AffineWireTree.Solves t840 goal := AffineWireTree.combine t840 l840 goal solve841 solve850
theorem solve839 : AffineWireTree.Solves t839 goal := AffineWireTree.combine t839 l839 goal solve840 solve851
theorem solve838 : AffineWireTree.Solves t838 goal := AffineWireTree.combine t838 l838 goal solve839 solve864
theorem solve837 : AffineWireTree.Solves t837 goal := AffineWireTree.combine t837 l837 goal solve838 solve869
theorem solve836 : AffineWireTree.Solves t836 goal := N836.conclusion
theorem solve835 : AffineWireTree.Solves t835 goal := N835.conclusion
theorem solve834 : AffineWireTree.Solves t834 goal := N834.conclusion
theorem solve833 : AffineWireTree.Solves t833 goal := AffineWireTree.combine t833 l833 goal solve834 solve835
theorem solve832 : AffineWireTree.Solves t832 goal := AffineWireTree.combine t832 l832 goal solve833 solve836
theorem solve831 : AffineWireTree.Solves t831 goal := N831.conclusion
theorem solve830 : AffineWireTree.Solves t830 goal := N830.conclusion
theorem solve829 : AffineWireTree.Solves t829 goal := AffineWireTree.combine t829 l829 goal solve830 solve831
theorem solve828 : AffineWireTree.Solves t828 goal := N828.conclusion
theorem solve827 : AffineWireTree.Solves t827 goal := AffineWireTree.combine t827 l827 goal solve828 solve829
theorem solve826 : AffineWireTree.Solves t826 goal := AffineWireTree.combine t826 l826 goal solve827 solve832
theorem solve825 : AffineWireTree.Solves t825 goal := N825.conclusion
theorem solve824 : AffineWireTree.Solves t824 goal := N824.conclusion
theorem solve823 : AffineWireTree.Solves t823 goal := AffineWireTree.combine t823 l823 goal solve824 solve825
theorem solve822 : AffineWireTree.Solves t822 goal := N822.conclusion
theorem solve821 : AffineWireTree.Solves t821 goal := N821.conclusion
theorem solve820 : AffineWireTree.Solves t820 goal := AffineWireTree.combine t820 l820 goal solve821 solve822
theorem solve819 : AffineWireTree.Solves t819 goal := AffineWireTree.combine t819 l819 goal solve820 solve823
theorem solve818 : AffineWireTree.Solves t818 goal := AffineWireTree.combine t818 l818 goal solve819 solve826
theorem solve817 : AffineWireTree.Solves t817 goal := AffineWireTree.combine t817 l817 goal solve818 solve837
theorem solve816 : AffineWireTree.Solves t816 goal := N816.conclusion
theorem solve815 : AffineWireTree.Solves t815 goal := N815.conclusion
theorem solve814 : AffineWireTree.Solves t814 goal := N814.conclusion
theorem solve813 : AffineWireTree.Solves t813 goal := AffineWireTree.combine t813 l813 goal solve814 solve815
theorem solve812 : AffineWireTree.Solves t812 goal := N812.conclusion
theorem solve811 : AffineWireTree.Solves t811 goal := N811.conclusion
theorem solve810 : AffineWireTree.Solves t810 goal := N810.conclusion
theorem solve809 : AffineWireTree.Solves t809 goal := AffineWireTree.combine t809 l809 goal solve810 solve811
theorem solve808 : AffineWireTree.Solves t808 goal := N808.conclusion
theorem solve807 : AffineWireTree.Solves t807 goal := AffineWireTree.combine t807 l807 goal solve808 solve809
theorem solve806 : AffineWireTree.Solves t806 goal := AffineWireTree.combine t806 l806 goal solve807 solve812
theorem solve805 : AffineWireTree.Solves t805 goal := AffineWireTree.combine t805 l805 goal solve806 solve813
theorem solve804 : AffineWireTree.Solves t804 goal := AffineWireTree.combine t804 l804 goal solve805 solve816
theorem solve803 : AffineWireTree.Solves t803 goal := N803.conclusion
theorem solve802 : AffineWireTree.Solves t802 goal := N802.conclusion
theorem solve801 : AffineWireTree.Solves t801 goal := N801.conclusion
theorem solve800 : AffineWireTree.Solves t800 goal := N800.conclusion
theorem solve799 : AffineWireTree.Solves t799 goal := N799.conclusion
theorem solve798 : AffineWireTree.Solves t798 goal := AffineWireTree.combine t798 l798 goal solve799 solve800
theorem solve797 : AffineWireTree.Solves t797 goal := AffineWireTree.combine t797 l797 goal solve798 solve801
theorem solve796 : AffineWireTree.Solves t796 goal := AffineWireTree.combine t796 l796 goal solve797 solve802
theorem solve795 : AffineWireTree.Solves t795 goal := AffineWireTree.combine t795 l795 goal solve796 solve803
theorem solve794 : AffineWireTree.Solves t794 goal := N794.conclusion
theorem solve793 : AffineWireTree.Solves t793 goal := N793.conclusion
theorem solve792 : AffineWireTree.Solves t792 goal := N792.conclusion
theorem solve791 : AffineWireTree.Solves t791 goal := AffineWireTree.combine t791 l791 goal solve792 solve793
theorem solve790 : AffineWireTree.Solves t790 goal := AffineWireTree.combine t790 l790 goal solve791 solve794
theorem solve789 : AffineWireTree.Solves t789 goal := AffineWireTree.combine t789 l789 goal solve790 solve795
theorem solve788 : AffineWireTree.Solves t788 goal := AffineWireTree.combine t788 l788 goal solve789 solve804
theorem solve787 : AffineWireTree.Solves t787 goal := N787.conclusion
theorem solve786 : AffineWireTree.Solves t786 goal := N786.conclusion
theorem solve785 : AffineWireTree.Solves t785 goal := AffineWireTree.combine t785 l785 goal solve786 solve787
theorem solve784 : AffineWireTree.Solves t784 goal := N784.conclusion
theorem solve783 : AffineWireTree.Solves t783 goal := AffineWireTree.combine t783 l783 goal solve784 solve785
theorem solve782 : AffineWireTree.Solves t782 goal := AffineWireTree.combine t782 l782 goal solve783 solve788
theorem solve781 : AffineWireTree.Solves t781 goal := AffineWireTree.combine t781 l781 goal solve782 solve817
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
    have v781 : Valid t781 x := by
      refine push_valid 38 t705 ⟨negLinear l705, true⟩ x v705 ?_
      change 0 < evalLinear (negLinear l705) x
      rw [evalLinear_neg, e705]
      exact neg_pos.mpr (hneg 4922 (by decide))
    exact solve781 x (fun j => hw.nonneg _) (weights_mass w hw) v781
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := W113Vega13.PhysicalCase.solution
