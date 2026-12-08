import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
def t485 := AffineClosure.positive t484 l484
def l485 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t505 := AffineClosure.negative t485 l485
def l505 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,1]
def t663 := AffineClosure.negative t505 l505
def l663 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t664 := AffineClosure.positive t663 l663
def l664 : Linear 13 := ![-1,1,1,-1,-1,1,1,1,-1,1,-1,-1,1]
def t665 := AffineClosure.positive t664 l664
def l665 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t666 := AffineClosure.positive t665 l665
def l666 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t667 := AffineClosure.positive t666 l666
def t668 := AffineClosure.negative t666 l666
def t669 := AffineClosure.negative t665 l665
def l669 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t670 := AffineClosure.positive t669 l669
def t671 := AffineClosure.negative t669 l669
def l671 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t672 := AffineClosure.positive t671 l671
def t673 := AffineClosure.negative t671 l671
def l673 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t674 := AffineClosure.positive t673 l673
def t675 := AffineClosure.negative t673 l673
def t676 := AffineClosure.negative t664 l664
def t677 := AffineClosure.negative t663 l663
def l677 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t678 := AffineClosure.positive t677 l677
def l678 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t679 := AffineClosure.positive t678 l678
def l679 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t680 := AffineClosure.positive t679 l679
def l680 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t681 := AffineClosure.positive t680 l680
def t682 := AffineClosure.negative t680 l680
def t683 := AffineClosure.negative t679 l679
def l683 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t684 := AffineClosure.positive t683 l683
def l684 : Linear 13 := ![-1,1,1,-1,-1,1,1,1,-1,1,-1,-1,1]
def t685 := AffineClosure.positive t684 l684
def l685 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t686 := AffineClosure.positive t685 l685
def t687 := AffineClosure.negative t685 l685
def t688 := AffineClosure.negative t684 l684
def l688 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t689 := AffineClosure.positive t688 l688
def t690 := AffineClosure.negative t688 l688
def l690 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t691 := AffineClosure.positive t690 l690
def t692 := AffineClosure.negative t690 l690
def t693 := AffineClosure.negative t683 l683
def l693 : Linear 13 := ![-1,-1,1,1,1,-1,-1,-1,1,-1,1,1,-1]
def t694 := AffineClosure.positive t693 l693
def t695 := AffineClosure.negative t693 l693
def t696 := AffineClosure.negative t678 l678
def t697 := AffineClosure.negative t677 l677
def l697 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t698 := AffineClosure.positive t697 l697
def t699 := AffineClosure.negative t697 l697
def l699 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t700 := AffineClosure.positive t699 l699
def t701 := AffineClosure.negative t699 l699
def l701 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t702 := AffineClosure.positive t701 l701
def t703 := AffineClosure.negative t701 l701
end W113Vega13.C00

namespace W113Vega13.C00.N667
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t667
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t667.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,42158,0x110101021110,[.raw 2 0x35ddf57 12 0x1360134012c020108013102]⟩,⟨2,0x31aaa,0x1000100121100,[.raw 2 0x1fdf75f 12 0x12c02013601340131020108]⟩,⟨2,0x24e47,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,51691,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,16210,0x1001020111001,[.raw 2 0x1f7f57d 8 0x131020304013402]⟩,⟨2,0x375a0,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13202013402]⟩,⟨2,0x370d7,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201370133012d06]⟩,⟨2,83182,0x110102011001,[.raw 2 0x35dfd7d 8 0x136022404013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t667.length) := [(2346,0,0),(6961,0,1),(6737,0,2),(6079,0,3),(5886,0,4),(6201,0,5),(5442,0,6),(5137,0,7),(5794,0,8),(4372,0,9),(5413,0,10),(6370,0,11),(6311,0,12),(2673,1,1),(4982,1,2),(6003,1,3),(6439,1,4),(5520,1,5),(5871,1,6),(6132,1,7),(5331,1,8),(5955,1,9),(5100,1,10),(5699,1,11),(6226,1,12),(0x30c914,1,47),(0xcabc2,1,54),(2545,2,2),(5473,2,3),(5751,2,4),(5285,2,5),(6175,2,6),(6052,2,7),(5722,2,8),(7091,2,9),(6150,2,10),(5463,2,11),(5324,2,12),(3112,3,3),(6269,3,4),(5742,3,5),(5849,3,6),(5821,3,7),(5440,3,8),(5338,3,9),(5095,3,10),(6098,3,11),(6481,3,12),(0xd99cf,3,16),(0x2514b7,3,36),(58552,3,39),(0x3c8f88,3,45),(0x15f632,3,47),(0x595a90,3,49),(0x1f39da,3,51),(56482,3,53),(0x15b4a4,3,57),(3200,4,4),(5736,4,5),(5822,4,6),(5493,4,7),(5383,4,8),(4944,4,9),(4997,4,10),(6312,4,11),(6537,4,12),(2415,5,5),(6869,5,6),(5461,5,7),(5849,5,8),(6868,5,9),(5904,5,10),(6279,5,11),(5915,5,12),(2319,6,6),(6385,6,7),(5726,6,8),(4764,6,9),(5707,6,10),(5110,6,11),(5645,6,12),(0x3331d,6,53),(2632,7,7),(6068,7,8),(5913,7,9),(5992,7,10),(6365,7,11),(5910,7,12),(3006,8,8),(6505,8,9),(6495,8,10),(5330,8,11),(5072,8,12),(2573,9,9),(6589,9,10),(5160,9,11),(5053,9,12),(3398,10,10),(5169,10,11),(4778,10,12),(2695,11,11),(6117,11,12),(3390,12,12),(0xb2efa,13,53),(0x3cb8a,13,56),(47092,14,50),(62766,17,56),(0xb5043,18,51),(0x2b8ba,18,56),(0x2a2af,22,47),(64982,22,51),(0x63054,23,53),(66314,23,56),(0x177fbd,24,35),(0xab3c4,24,36),(14585,24,50),(0xaf5fe,24,53),(58843,24,56),(0x364ee,25,45),(0x389f0,25,51),(0x28453,25,53),(41282,25,54),(94976,25,56),(0x37e22,25,57),(3109,26,47),(96101,29,55),(14515,31,39),(0x65d95,31,51),(0x93ee9,31,53),(0x3a717,31,56),(0x41445,31,57),(0x57a84,32,53),(0x494a7,33,53),(49913,35,39),(0x1c9c39,35,51),(0x6973b,35,52),(22541,36,39),(0x9e429,36,44),(0x69c409,36,52),(10765,36,53),(0x4e3b3d,36,54),(0x218477,36,55),(787,39,39),(19006,39,46),(5222,39,50),(33319,39,51),(55221,39,55),(0x8303f,43,53),(0x967de,43,57),(0x9c5f2,44,45),(0xa6002,44,47),(90836,44,56),(0x477a4,45,50),(0xb89b5,46,57),(0x186d83,47,50),(0x3958a,47,55),(0x52643,47,56),(0x77832,48,53),(0x17f523,49,51),(0x281cd,50,51),(0x79c0d,52,57),(0x78a19,53,54),(0x682d5,54,56),(0x1747f6,54,57),(87727,55,57),(0x41690,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(10005,![1,1,0,0,2,-1,-3,0,-2,-1,-2,4,3]),(144,![22,2,40,-8,-17,-6,-29,-25,1,31,3,1,-10]),(0x2aaa1,![1,-4,2,-1,0,0,0,1,2,-2,-3,-1,1]),(983,![35,-20,-28,-3,8,-37,35,-6,-3,40,-4,11,4]),(0x21727,![2,-2,3,1,-2,-2,-3,-1,0,4,0,1,4]),(817,![17,19,-15,25,28,-3,2,-3,-24,-28,-40,20,39]),(966,![40,-26,-22,-4,15,13,-25,31,-14,5,-6,-33,-10]),(86,![11,18,-34,12,0,-13,21,-4,-29,40,23,14,-10])]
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
theorem conclusion : AffineWireTree.Solves t667 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N667

namespace W113Vega13.C00.N668
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t668
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t668.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1e1d7,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c020539053705360534052b021f021d0216040e0f13]⟩,⟨2,0x27129,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c02053905360534021e021d021a040d0f0f]⟩,⟨2,55972,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x1cb9a,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13202013402]⟩,⟨2,0x2590e,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201370133012d06]⟩,⟨2,3080,0x102100111000,[.raw 2 0x37df57f 10 0x1350201370133012d06]⟩,⟨2,0x23874,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,34389,0x110101021110,[.raw 2 0x35ddf57 12 0x1360134012c020108013102]⟩,⟨2,26191,0x1001012100110,[.raw 2 0x1f777d7 8 0x137020136022404]⟩,⟨2,97700,0x121101010001,[.raw 2 0x375ddfd 26 0x323964367d2f192d02280327141f3c1d0a17140e01af15013802]⟩,⟨2,82223,0x1020010101110,[.raw 2 0x1ff7757 26 0x13802323964367d2f192d02280327141f3c1d0a17140e01af15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t668.length) := [(2836,0,0),(5712,0,1),(5636,0,2),(5838,0,3),(6082,0,4),(5515,0,5),(6087,0,6),(5586,0,7),(5951,0,8),(5261,0,9),(6048,0,10),(5994,0,11),(5766,0,12),(3001,1,1),(5660,1,2),(5746,1,3),(5618,1,4),(6137,1,5),(5621,1,6),(6202,1,7),(5445,1,8),(6119,1,9),(5472,1,10),(5678,1,11),(5970,1,12),(0x4a1cc,1,54),(2734,2,2),(5824,2,3),(5956,2,4),(5652,2,5),(6217,2,6),(5796,2,7),(5954,2,8),(5405,2,9),(6036,2,10),(5874,2,11),(5668,2,12),(2897,3,3),(5872,3,4),(5635,3,5),(5846,3,6),(5636,3,7),(5914,3,8),(5633,3,9),(5868,3,10),(0xac6390,3,11),(5732,3,12),(0x115505,3,34),(0x983dc8,3,36),(0x142bf1,3,45),(0x4322e3,3,49),(0x2d9b06,3,54),(3043,4,4),(5180,4,5),(5879,4,6),(5250,4,7),(6082,4,8),(5339,4,9),(6190,4,10),(6246,4,11),(5738,4,12),(3461,5,5),(5306,5,6),(6772,5,7),(5058,5,8),(6945,5,9),(4991,5,10),(5085,5,11),(6138,5,12),(2899,6,6),(5199,6,7),(6208,6,8),(5622,6,9),(6109,6,10),(5887,6,11),(5463,6,12),(0xbbff7,6,51),(3319,7,7),(5056,7,8),(6827,7,9),(4976,7,10),(5212,7,11),(6192,7,12),(3238,8,8),(5115,8,9),(6441,8,10),(6121,8,11),(5400,8,12),(3281,9,9),(5091,9,10),(4961,9,11),(6065,9,12),(3191,10,10),(6114,10,11),(5388,10,12),(3280,11,11),(5848,11,12),(0x1ab917,11,44),(0x111c90,11,51),(3081,12,12),(0x58bac,12,51),(0xa2aa2,13,35),(0x1d503,13,51),(69472,13,53),(46327,18,47),(55095,18,56),(0x328ae,20,54),(15220,22,39),(0x2a705,23,53),(0x3b26b,24,35),(59332,24,50),(0x1b7aa,24,53),(10588,25,51),(0x7122c,25,53),(0x252a4,25,56),(0x277e0,26,47),(0x2caeb,29,54),(0x18a25,31,31),(47279,31,39),(0x9374a,31,47),(0x57448,31,54),(0x14e110,34,44),(0x109648,35,44),(0x13faca,35,52),(0x3b3bd,35,56),(0x3dc29,36,43),(0x1ed333,36,44),(0x1cec32,36,51),(0x94fc3f,36,52),(0x19a3e9,36,53),(0x353a84,36,54),(0x256ad9,36,55),(0x13fd99,36,56),(0x1c91fc,36,57),(24472,39,43),(8496,39,45),(898,39,46),(41156,39,47),(27423,39,53),(93769,39,54),(0x1993c,39,55),(51595,39,56),(15482,39,57),(1015,40,44),(2592,40,47),(0x5abd7,43,44),(0xf443a,44,44),(0x1452fc,44,50),(0x6e214,44,53),(0xba4db,44,54),(7355,45,55),(0x102e15,47,53),(0x56aa9,47,55),(0x87cdf,47,56),(0x110897,48,51),(0x231f2,49,51),(0x41406,50,54),(0x7b85c,50,56),(0xe5ff1,50,57),(0x3b8b02,52,53),(0xcce8a,53,53),(0x1d031f,53,54),(52321,54,55),(0x35df4,54,57),(0x5cb83,56,56),(0x1bc38,56,57),(0x71c45,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(791,![8,11,-7,0,15,-7,-20,6,-19,-16,-16,40,32]),(649,![31,3,40,0,-14,-12,-33,-20,2,32,-4,5,-3]),(128,![10,-13,9,6,18,-40,16,-36,29,-37,30,25,-14])]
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
theorem conclusion : AffineWireTree.Solves t668 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N668

namespace W113Vega13.C00.N670
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t670
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t670.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x46dc25572daf80d2c23e,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13202013402]⟩,⟨2,0x202c1f84c5806f61041e,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201370133012d06]⟩,⟨2,0x18559429cafadd215184,0x100100121100,[.raw 2 0x37df75f 31 0x12b026939693402b6336931322e0128521f1e191e180a150a143c0d039a19]⟩,⟨2,0x44f76b70773cfba85e6c,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x205d9632817b8f0c2e16,0x1001020111000,[.raw 2 0x1f7f57f 23 0x13902373437310a2f022a0a2312211e1f041d020e7813]⟩,⟨2,0x335e8cd824086eaae202,0x1001010121000,[.raw 2 0x1f7777f 28 0x1390237343731372f2d2b022a0a235421161d1215020e120d01d217]⟩,⟨2,0x365a94d7066ded4e52,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c02053905360a3405310a23021f041d021a020d0f13]⟩,⟨2,0x281faf13459b44e5cdae,0x1010210101110,[.raw 2 0x1df7757 23 0x5390533052f0a24021f021e0216021402100f13013802]⟩,⟨2,0xf8bb44913eff50cfc38,0x110101021110,[.raw 2 0x35ddf57 12 0x1360134012c020108013102]⟩,⟨2,0x1bc31d4a5bf177c597e6,0x1001201110010,[.raw 2 0x1f7d5f7 12 0x13701350133022408012d02]⟩,⟨2,0x88e9c7bc0a522871ea8,0x101201010001,[.raw 2 0x377ddfd 23 0x1380205390533052f0a24021f021e0216021402100f13]⟩,⟨2,0x4ba4f434d312190f0530,0x101101020001,[.raw 2 0x375dffd 27 0x1380214390a340a330a2f052d14230421021f021602100a010f17]⟩,⟨2,0xfeb34039b537a9adf28,0x1001012100110,[.raw 2 0x1f777d7 8 0x137020136022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t670.length) := [(0x11bb58ccd4ed60b75824c,1,16),(0x14e2efb84c2af150907b0,3,13),(0x9b3b9a78ff7422cad278,3,16),(0x6e183d01d6c65b8ca588,3,31),(0x5924e8ae1fc2c78e95b8,11,14),(0x2b8df1629946d575874,12,13),(0x46eefdd90f0b4daeb004,12,14),(0xf896b2acceb1fb4ac7dc,12,16),(0x194b695d62bdb4cd1f90,12,26),(0x1b19b6af2749127e7dec4,12,33),(0x103b5a7553922943cfa2c,13,35),(0x4e372bbda1ee2c19de50,13,44),(0x1c589438e653aa166f98,14,14),(0x270da07f79fe1b7c2bec,14,19),(0x2c0a07563463f26cad38,14,22),(0xd5c738b8e6269829262c,14,35),(0xe74d83df3ca54a56a09e,14,50),(0x3302184e68c423aeff0,16,16),(0x4511363a13a91f754b10,16,44),(0x13a3491cdc5894e6b294,16,57),(0x910280c1f0e6c95d53c8,17,35),(0x100710e9490d71e71e04e,18,44),(0x98b322d578132d58e308,18,57),(0x41f575f0218b87f9b6f0,19,47),(0x6b59e79ffb29c8f39118,19,51),(0x386e52c0565fc5c9ae34,20,51),(0x12d92f8506757d2e7d06,20,57),(0x56a06febcfade509b874,21,56),(0x904a222bb8d1820f320,22,22),(0x2359513886e8e70fa052,22,47),(0x2b9064093d8334d676c6,22,51),(0x748de698fadfddf183c8,22,55),(0x54c4ac281b5cdb5ace7c,22,56),(0x9018bdba51879457b8d4,22,57),(0xa017d6428e81fcb9fea,23,51),(0x2808d92f414bfcb24fcc,23,57),(0x19330f31f48825471ffd8,24,35),(0x9fbcc7e47afc60625f4e,24,47),(0xbc2a2bd4d0d3d19d4d4,25,39),(0x1bd50a64b811d3cc19cc,25,51),(0x2f25fedf606f3db1471c,25,53),(0x54d1116ea4f4fbe9e9d2,26,44),(0x96ec6eb2fe7816d02afa,26,47),(0x7c3f13b71c7bedf3cc92,26,51),(0xd30cedd230c5a48d605e,26,57),(0xb6f511511e91ae291824,27,35),(0x3fa1a335494765486f16,28,47),(0x26259bdd3c5924f86276,28,54),(0x6f8eba8294bbda68a3b0,29,35),(0x7fb8e50e48a254c2b24c,29,47),(0xa9fd5e8169768dad29d4,29,51),(0x8737b90a6fda240fd16,29,53),(0x13ef661cd732eea1bfa2,29,54),(0x8ab0fc6145224b06e162,29,56),(0x7ee2ecec478eb76d9908,31,36),(0x20882af05c36ea4e87e8,31,45),(0x2fb7238f347464515954,32,53),(0x110e197767222e2789308,33,35),(0x18dcd01da4b7cdcb9082,33,53),(0xfc2d2492fcdcb7ba17c,33,54),(0x16081ae41d0dd24c49be,36,39),(0x4dbaf88e031a59ad35,39,39),(0x169e14a1d4ea78788b2c,39,46),(0x1e419375fb903420a8f9,39,52),(0x58613421a056f969da2,39,55),(0xf243a037d19a8177c72,40,57),(0x2bd9eb30271a39925ae,41,47),(0x1d03ba2248e38685008e,41,57),(0x270c51654c74746ae22,42,51),(0x86575cb584889163251,42,57),(0x28906a14571476bb9bbc,44,50),(0x2480dd1a48df4c82926b,45,45),(0xbd13ec11fe64455dd19,45,54),(0xcb56cc9cfda5ebe08510,46,46),(0x74abe264d4a6ad181fe2,47,53),(0xf5ea1ccc2f7799e86ef8,50,54),(0x52c40d3a698abbb521c0,52,53),(0x212704e0ab26b1330c88,53,55),(0xbb2cfe53bbf4221d6b0b,56,56)]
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
theorem conclusion : AffineWireTree.Solves t670 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N670

namespace W113Vega13.C00.N672
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t672
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t672.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x27be30f34eb5f9c8,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13a0205391e341e2d012a0a210c193c0d]⟩,⟨2,0x131c4eb0128418cc,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020139020304]⟩,⟨2,0x90dcab958d4409e,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013902]⟩,⟨2,0x1d4f04c933893092,0x1000100121100,[.raw 2 0x1fdf75f 12 0x12c02013601340131020108]⟩,⟨2,0x195b7ca19ea4628e,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201370133012d06]⟩,⟨2,0x53be832f50e4b1a,0x110101021100,[.raw 2 0x35ddf5f 12 0x1360134012c060131020104]⟩,⟨2,0xb0a22b58e548254,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304013102]⟩,⟨2,0x699b0980df676d8,0x110101021110,[.raw 2 0x35ddf57 12 0x1360134012c020108013102]⟩,⟨2,0x1cca7904b777187e,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0xe1cdc9feaadd72,0x1001020111001,[.raw 2 0x1f7f57d 8 0x131020304013402]⟩,⟨2,0x1318fbc9a46b2c8,0x110101201110,[.raw 2 0x35ddf57 14 0x13a01390134022302030a013102]⟩,⟨2,0x6acb3ac47530706,0x1000110120100,[.raw 2 0x1fd77df 10 0x12f0207040136020104]⟩,⟨2,0x1f5b17f937883e2,0x120110101100,[.raw 2 0x37d775f 12 0x13a0134012d022308013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t672.length) := [(0x19067295af3f9f4,1,14),(0x2dee1a28bdb99300,1,16),(0xd06ded3a1d189f38,3,16),(0x39298de7dc2e66d4,3,18),(0x48d9da989a6482ac,3,19),(0x23391b902a9ee3f0,11,13),(0xdae82c104cb1ac0,13,16),(0xc578a7059bab240,13,18),(0x7bc078ac58ad5c00,13,35),(0x22d521ed67c9d754,13,36),(0x34cffa14c082a41e,13,53),(0x19ba2307a529696,13,54),(0xc05d51f22df2956,13,58),(0x214a49154c75103c,14,14),(0x511dee8ff6f21866,14,44),(0x4ddd20f6696710be,14,58),(0xd5e1209b46455c0,16,26),(0xc10ae40ee8a40a4,16,43),(0x2e0caebdd00e9224,16,44),(0x38623a2ca1d79fe0,16,54),(0x240571e4793d141a,19,51),(0x7093f38f8cf808a4,20,35),(0x1cafb4dc52a9b028,21,58),(0x15ca2a8697fbe00,22,47),(0x5d0870c28c3cd64,22,55),(0xb4b0ddd39f623da4,24,35),(0x5012d709c24b87ea,24,45),(0x5f8e4e2fb41f7d2,24,53),(0x5e72ef8076eb550c,24,57),(0x8523b224b95952ac,24,58),(0x3759cf9a0df304c,25,25),(0xe71e09de3410674,25,30),(0x1ad6b0a4cca93e14,25,35),(0x678476b34719a91c,25,36),(0x11f96f39a31928a,25,40),(0x33ede13df888f782,25,49),(0x35e6a731908b2222,25,53),(0x5157c5dba13b9908,26,35),(0x2460c6d4f7bd147a,26,47),(0x4aea6cd3da800ac,26,53),(0x258daeb1cc79dc24,26,57),(0x540e4f2a020d34fe,26,58),(0x297652764a492cf0,27,58),(0x3834c28558457ad8,29,35),(0x140bde66da1004c0,29,46),(0x26ae7fe56c1a242,29,52),(0x63d0c4cf0faacd1e,29,53),(0x5ee45f7851d5b8,30,36),(0x53d854f15d228d8,30,46),(0x2a430bbd62a1a354,31,45),(0x61b6947c954ff542,31,52),(0x1e0454c1cbb04cb8,33,44),(0x103da7d7250af31a,33,47),(0x3fb353360e61eb78,33,54),(0xe2b86f38f12d8c2,34,55),(0x181f14b480502c24,35,38),(0x13a24e38674df20,35,41),(0x16a6a0066887b29be,36,46),(0x6cb089a80bed6886,36,52),(0x719e144698fad45a,36,54),(0x132fb5a6f78d94ce,38,58),(0x56c705148bfcfd7,39,46),(0x1762f1cb55b2577,39,52),(0x31ca14d0f85d253,41,54),(0x25025bde317ed90,42,46),(0x12063094f2980955,42,52),(0xbc99fd9331c7ffab,43,44),(0x88718c424960bf5,43,47),(0x24b06dbe17e87c6e,43,51),(0x27792a2d8bb3190f,43,57),(0xd338d727ea8327f,44,57),(0x72041bddeeda039b,45,54),(0x412d7b78229d9e80,46,57),(0x21b57a43afa3c435,47,51),(0xa6e5054d4e36f448,47,53),(0x1e69df3339aef406,50,54),(0x7ebe0a7947012eaf,51,51),(0x178e81d988b5077d,51,54),(0x1b00c1ebab9abcf2,52,53)]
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
theorem conclusion : AffineWireTree.Solves t672 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N672

namespace W113Vega13.C00.N674
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t674
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t674.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,90413,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201370133012d06]⟩,⟨2,0x1f55c,0x1000100121100,[.raw 2 0x1fdf75f 12 0x12c02013a01350133020708]⟩,⟨2,20764,0x100100110200,[.raw 2 0x37df5ff 16 0x13a0135012f0601370133012d020308]⟩,⟨2,7333,0x110101021110,[.raw 2 0x35ddf57 12 0x1340133012b020308013102]⟩,⟨2,70716,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304013102]⟩,⟨2,22124,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020139020304]⟩,⟨2,0x19b68,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13202013a02]⟩,⟨2,20456,0x1001100111200,[.raw 2 0x1f5f57f 25 0x538053705360535142c021d021802160214020e1415013a02]⟩,⟨2,0x26886,0x1020110101100,[.raw 2 0x1fd775f 10 0x13b02013a0135013306]⟩,⟨2,22567,0x1000100110200,[.raw 2 0x1fdf5ff 21 0x12f02053a05370a360535041f021a0214020e0f11]⟩,⟨2,15562,0x110121000110,[.raw 2 0x35ddfd7 8 0x134020131020304]⟩,⟨2,46787,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,89131,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,71740,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13202013402]⟩,⟨2,7968,0x121001010011,[.raw 2 0x377ddf5 10 0x13a0135013306013b02]⟩,⟨2,27246,0x101201010011,[.raw 2 0x377ddf5 8 0x138020104013b02]⟩,⟨2,60287,0x101201010001,[.raw 2 0x377ddfd 8 0x13802013b020104]⟩,⟨2,35406,0x110102011001,[.raw 2 0x35dfd7d 8 0x136022404013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t674.length) := [(18712,0,0),(35369,0,1),(35182,0,2),(35838,0,3),(37691,0,4),(35449,0,5),(36001,0,6),(35837,0,7),(35709,0,8),(35753,0,9),(35934,0,10),(35694,0,11),(36180,0,12),(18547,1,1),(35901,1,2),(36146,1,3),(36004,1,4),(36386,1,5),(36658,1,6),(35812,1,7),(36524,1,8),(35204,1,9),(36165,1,10),(36527,1,11),(35885,1,12),(0x1e19e0,1,54),(17752,2,2),(36121,2,3),(35697,2,4),(36729,2,5),(36213,2,6),(36903,2,7),(35980,2,8),(35496,2,9),(36454,2,10),(36572,2,11),(36582,2,12),(18071,3,3),(35849,3,4),(36153,3,5),(36145,3,6),(36128,3,7),(36148,3,8),(36140,3,9),(36125,3,10),(36142,3,11),(36148,3,12),(82282,3,13),(0x2196c8,3,16),(0x73c73,3,18),(0x16c245,3,49),(0x13fc17,3,51),(0xed7b5,3,54),(18841,4,4),(35099,4,5),(36164,4,6),(35192,4,7),(35965,4,8),(35930,4,9),(35699,4,10),(35503,4,11),(35739,4,12),(0x59262,4,53),(18262,5,5),(35926,5,6),(36293,5,7),(36198,5,8),(36239,5,9),(36131,5,10),(36365,5,11),(35822,5,12),(18211,6,6),(35614,6,7),(36340,6,8),(36038,6,9),(35987,6,10),(36053,6,11),(35929,6,12),(18179,7,7),(35993,7,8),(36906,7,9),(36045,7,10),(35997,7,11),(35979,7,12),(30360,7,53),(18137,8,8),(35812,8,9),(36116,8,10),(36218,8,11),(36114,8,12),(18121,9,9),(36394,9,10),(36170,9,11),(36903,9,12),(18021,10,10),(36024,10,11),(36000,10,12),(18094,11,11),(35824,11,12),(3981,11,44),(18060,12,12),(51775,12,54),(0x83bad,12,55),(0xd2447,13,35),(52032,15,44),(64472,16,44),(71677,16,55),(0x6a14a,18,44),(34656,20,47),(0x2d0c1,22,47),(0x3cc86,23,53),(0x13eacd,24,35),(19542,24,47),(0x2c478,24,53),(42683,25,36),(0x59d3d,25,53),(0x5178d,26,47),(97386,27,53),(0x5ef89,29,53),(19768,29,54),(15174,31,39),(0x19738,31,47),(16214,31,53),(0x33d6b,31,54),(0x5337f,32,44),(0x16ca46,34,44),(71831,35,39),(0x111615,35,49),(0xb2675,35,51),(0x285561,36,46),(0x1645a4,36,52),(0x2db5d,36,54),(0x218aaa,36,55),(0x774b8,36,56),(722,39,39),(45636,39,46),(38477,39,47),(47831,39,54),(49194,39,55),(12,39,58),(0x6f7ad,44,44),(0xbd30b,44,45),(0x4e5d6,44,54),(0xae37e,45,54),(8340,45,55),(0xd6b3c,46,51),(0x1378e1,46,53),(0xc2c32,49,51),(0x8fe0f,50,54),(0x73feb,50,55),(0x578c4,51,54),(0xb1e7f,51,55),(0x8ac96,51,56),(0x31223,51,58),(0xd6197,52,53),(0xa687e,52,57),(0x56553,53,56),(0x71d92,54,56),(0x2d570,54,57),(19163,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(88261,![0,1,1,0,1,-2,-2,-1,-2,0,-1,4,3]),(1075,![16,13,40,0,-12,-12,-10,-24,5,30,-13,-14,-24]),(740,![7,-40,3,0,-11,1,-21,24,-16,29,3,-9,16]),(781,![31,-11,-22,0,40,-32,13,-20,1,9,-4,-17,14])]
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
theorem conclusion : AffineWireTree.Solves t674 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N674

namespace W113Vega13.C00.N675
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t675
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t675.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x4acc3919030656f5fba1a8,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020139020304]⟩,⟨2,0x1190bc94383e456614a7c,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c020a3b053a05360531052e021e021d0214040d14071415]⟩,⟨2,0x36d393185a133efb062e,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020704]⟩,⟨2,0x1614125192d7faa6fbe4d0a,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201370133012d06]⟩,⟨2,0x2a517784fba37b18d2dd54,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13202013402]⟩,⟨2,0x7a85f1397fe45afccdaf3c,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x1106ef7bc0edd870cfe2a3c,0x110102011001,[.raw 2 0x35dfd7d 8 0x136022404013702]⟩,⟨2,0x37e40ca37da47761ab1a14,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304013102]⟩,⟨2,0xd870b1b4e5831f523f61c,0x110101021110,[.raw 2 0x35ddf57 27 0x233b0536283405331e2e232c01270a2102100a0d46034117013102]⟩,⟨2,0x90ed197debbc490e3cf1b2,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13202013a02]⟩,⟨2,0x1fb6bc4bec517144dbbbc4e,0x201001010011,[.raw 2 0x3f7ddf5 29 0x13b027d2f02ac2d01af2c012a0c280c2702ac237810460f3c0e068715]⟩,⟨2,0x62ec81edbec68b55cd8136,0x1012110101100,[.raw 2 0x1dd775f 27 0xa3605330a310a2f052e0f2d012702180217021506141e17013b02]⟩,⟨2,0x62c27d8984ed9ed157ce66,0x1101001020011,[.raw 2 0x177dff5 10 0x13b020c04012e020704]⟩,⟨2,0x44c5feb956246b039a65e0,0x1201100111000,[.raw 2 0x1f5f57f 8 0x135020c04013a02]⟩,⟨2,0x879de546c09184a1de66f0,0x110101200110,[.raw 2 0x35ddfd7 28 0x323b32391934192f322e012a042764240196230a1d7d150131020304]⟩,⟨2,0x4d0335b05d22c9b113bc2c,0x110121000110,[.raw 2 0x35ddfd7 8 0x134020131020304]⟩,⟨2,0x37c5dae3fdfc3db6d9d17c,0x110211000110,[.raw 2 0x35f5fd7 6 0x13402013202]⟩,⟨2,0x9f96d29a1bf097d80b5476,0x110011000211,[.raw 2 0x35f5ff5 23 0x13a02053b05380536052f0a2c02180216041402111413]⟩,⟨2,0x74480fca389d5f44064d24,0x1001012100110,[.raw 2 0x1f777d7 8 0x137020136022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t675.length) := [(0x22f5e3a0932246223918350,3,16),(0x733089cd41d777041bd200,3,39),(0x7e429316f4ebad2b2fd310,3,40),(0x45a8b1650035ff93cbe3f0,13,18),(0x50f6da171a55f34968ec09c,13,35),(0x4361f6d96870a3216867536,13,45),(0x238a102596b1344b6db9d26,13,59),(0x1a9d891b51c9f9afbb5fb4,14,14),(0xa730a586a14e14be70ea74,14,16),(0x4ec43f8678e381c0e73a48,14,22),(0x247191432dad5a3b53a342,14,45),(0x315ed6a91c8908cba0f6f02,15,44),(0x14f33116fab674184c82a8,16,16),(0xdd5ae7f58293ec570f2650,16,31),(0x2bddf2b18d8b398a056448,16,39),(0x7ac8b11831a4e27f571f418,16,44),(0x43be7e9bf8b309881b1c96,16,45),(0xc7c1e05a07264390c1245e,16,54),(0x1c23aaffcb1980c91a7baf6,16,58),(0x7e38238553832ba2b4afc4,17,53),(0x126ad6ec281e95599a6dbe0,17,59),(0x243a2afc1afe43b5b7bef24,18,51),(0x604c6aa4aa02986b0a62b8,18,59),(0x8c2d716b0db51edf515e12,19,54),(0x2306f7c7f236db0b9604d6e,19,59),(0x3fd26d753fb69357fcab7c,20,21),(0x6cff38422c39290ace6d8,20,35),(0x14651b9973d9cd723e457c8,20,56),(0xf054d620b7b49bd4d2d390,21,49),(0xbd7b0c7cba64636328e234,22,22),(0x59861fccdb626bc2587d9c,22,24),(0x19dfaf3eca893cb21a9f5e4,23,46),(0x94c0d1047ac9738e7e344,23,47),(0x781e79556b7b2bc4da633a,23,53),(0x2730c79d173c62c891012f8,24,35),(0x183447f06c852887191322e,24,49),(0x2b0b7673b4d9af9cac3a7c6,24,53),(0xad4c0e23bc7b45aa1db1c4,24,54),(0x3f39cb7fe158627d298334,25,39),(0x8547fcf8b256206940bc,25,40),(0x73681c2b45478eefaf6ee,25,42),(0x3760a00360ca5ac4c4c3f38,25,49),(0x344b56a260f69b62e2ac1e2,26,47),(0x45fbbeba750d2dd6d4d7da,27,47),(0x241db56df2464907ccbc9b6,28,46),(0x28a64d7a588e607d363e66,29,39),(0xc0dfcf5a944d2bef154cf4,29,55),(0x2c036ab5e82409f8df3c7e,30,39),(0x12b4c2e8efec902aada1ba0,30,45),(0x14555a14ad7758ace576236,30,47),(0x96cb55f05c6ea70fe4a10,31,39),(0x7b2724b843982ee756c734,31,45),(0xe38df2a7e911fed7e2cf88,31,58),(0x33f0056d7875eece63519b4,32,36),(0x598fed272a7690ee7d16b2,33,45),(0xfccc591703d0cb3037e51a,33,54),(0x17d61173b21eb02cd4e7050,33,59),(0x2d6e397f59ecd8b2ac4baa,35,41),(0x77446353982c4cbd6d5ce,36,38),(0xadc2096c771ac4d6af2e5a,36,40),(0x2c8bf765f164420fb9e4f4,38,47),(0xff30faab1d07d851bb3ee,38,53),(0x1d1a6ed3cc059104866b23,39,46),(0x73f782a1fce7eed5e9ad2f,39,51),(0xc024079a7658a36014dd5,39,54),(0xc8b623f800944023b32c0,40,44),(0x1849988ed0d068933a2156,41,54),(0x2ff1abf9e0fccbcbf1762e,42,47),(0x229af6afa4854d15c054e1,42,51),(0x50e2972313f74c3f6f30ef,42,52),(0x322083ac79a930cc0bc32f,42,55),(0x84c17b5748d3ff9e1e257,46,46),(0x31014a1f0c469440e82aceb,46,56)]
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
theorem conclusion : AffineWireTree.Solves t675 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N675

namespace W113Vega13.C00.N676
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t676
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t676.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x44ee8,0x1000100121100,[.raw 2 0x1fdf75f 12 0x12c02013601340131020108]⟩,⟨2,0x2451e,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,61113,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020704]⟩,⟨2,0x208aa,0x110101021100,[.raw 2 0x35ddf5f 12 0x1360134012c060131020104]⟩,⟨2,20717,0x110101021110,[.raw 2 0x35ddf57 12 0x1360134012c020108013102]⟩,⟨2,55055,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,55287,0x1001020111001,[.raw 2 0x1f7f57d 8 0x131020304013402]⟩,⟨2,0x3b6e2,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13202013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t676.length) := [(4933,0,0),(8109,0,1),(9304,0,2),(8488,0,3),(9420,0,4),(8004,0,5),(8149,0,6),(7505,0,7),(8729,0,8),(8471,0,9),(8801,0,10),(8326,0,11),(7886,0,12),(4880,1,1),(9413,1,2),(8730,1,3),(8665,1,4),(8705,1,5),(9340,1,6),(7666,1,7),(8914,1,8),(8098,1,9),(8584,1,10),(9225,1,11),(8039,1,12),(0x23bd3,1,52),(0xcbf6e,1,54),(0xd04b4,1,55),(4354,2,2),(8645,2,3),(7683,2,4),(8959,2,5),(7813,2,6),(9221,2,7),(8531,2,8),(10080,2,9),(7419,2,10),(8536,2,11),(9315,2,12),(0x2e39f,2,39),(0x21ff6a,2,55),(4319,3,3),(8424,3,4),(8636,3,5),(8739,3,6),(8676,3,7),(8678,3,8),(8746,3,9),(8706,3,10),(8709,3,11),(0x331f8,3,12),(0xf3c65,3,14),(0x23464d,3,16),(0x1277da,3,35),(0x22a8bc,3,49),(0x222cc6,3,55),(4973,4,4),(8797,4,5),(8477,4,6),(8965,4,7),(7980,4,8),(7877,4,9),(7809,4,10),(8208,4,11),(8643,4,12),(4148,5,5),(9461,5,6),(8130,5,7),(9082,5,8),(7983,5,9),(9265,5,10),(8900,5,11),(7956,5,12),(4350,6,6),(9604,6,7),(8008,6,8),(8580,6,9),(7780,6,10),(8847,6,11),(9516,6,12),(66293,6,39),(0x145064,6,55),(3808,7,7),(9113,7,8),(7530,7,9),(10586,7,10),(8869,7,11),(7761,7,12),(4055,8,8),(9382,8,9),(8032,8,10),(8951,8,11),(9654,8,12),(4522,9,9),(9848,9,10),(8781,9,11),(7969,9,12),(0x17547a,9,55),(3679,10,10),(8475,10,11),(10277,10,12),(4232,11,11),(8389,11,12),(3604,12,12),(43053,12,22),(0x14e00f,12,51),(0x3774b,12,53),(18534,13,29),(241,13,31),(0xc7ecf,13,35),(69033,13,50),(64905,13,51),(0x95795,14,35),(0xb7882,14,44),(81353,14,50),(0x28c42,14,51),(0x29b28,15,53),(75112,16,53),(2704,18,22),(45045,18,44),(0x2e730,18,51),(0x29ae2,19,51),(0x2ac6e,19,53),(83070,20,53),(84252,21,53),(78467,22,44),(0xb22c9,22,47),(16747,22,51),(53485,23,53),(0x8828d,24,35),(0x6c2ab,24,50),(0x46c1f,25,51),(0x8c32a,25,53),(0x2b6f2,26,55),(3275,27,39),(6830,29,39),(94290,29,47),(73828,29,52),(455,30,39),(0x1d278,30,53),(0x126916,31,47),(0x5faa6,31,54),(5,32,39),(0x42e8f,32,53),(6520,33,39),(0x1fe76,35,39),(0x2bbfd3,35,44),(0x1ef482,35,51),(0x1a2bb8,35,52),(0x3f1106,36,52),(0xf5bdc,36,54),(549,39,39),(38940,39,46),(20365,39,48),(0x1a1a6,39,52),(68827,39,54),(28742,40,51),(0x18b175,44,44),(0x6c911,44,47),(0x2e6a6,46,55),(0x1889dd,47,47),(0x14e217,47,53),(0x169500,47,54),(0x618e0,49,51),(0xe5124,50,54),(0xe854e,52,55),(0x1e7cdc,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(284,![25,20,40,0,-16,-9,-19,-36,2,20,-14,24,4]),(469,![15,-40,-8,0,-18,-2,-33,17,-10,27,10,-4,31]),(542,![19,-3,26,0,-10,-15,-21,-14,-16,22,-23,40,38]),(421,![7,12,-29,0,-5,8,-5,40,-2,16,-34,-12,14]),(957,![22,-10,40,0,-19,-17,-22,-19,10,39,3,-5,-6]),(1164,![14,-4,-18,0,-12,20,-31,24,-26,21,-20,1,40])]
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
theorem conclusion : AffineWireTree.Solves t676 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N676

namespace W113Vega13.C00.N681
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t681
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t681.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x32bbe,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c02053a05390f3805350534052d021f0419040d1413]⟩,⟨2,84723,0x100100121100,[.raw 2 0x37df75f 17 0x12b0205390a33021f02190218040d0f0d]⟩,⟨2,0x1948f,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x1fd06,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13202013402]⟩,⟨2,5270,0x110101021001,[.raw 2 0x35ddf7d 10 0x13702013a0138013606]⟩,⟨2,18214,0x110101021110,[.raw 2 0x35ddf57 12 0x1380134012c020308013102]⟩,⟨2,75982,0x1001010120110,[.raw 2 0x1f777d7 10 0x13a0138013606013702]⟩,⟨2,94815,0x1020110101100,[.raw 2 0x1fd775f 8 0x139020c04013802]⟩,⟨2,3978,0x20110101100,[.raw 2 0x3fd775f 8 0x139020138020c04]⟩,⟨2,90594,0x101100211000,[.raw 2 0x375fd7f 25 0x1350205390533052f0a241423041f02190215020e0a0c0f15]⟩,⟨2,76684,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,68691,0x110201011001,[.raw 2 0x35fdd7d 8 0x137020136020904]⟩,⟨2,21213,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1360133012d022308013002]⟩,⟨2,18153,0x1121001010011,[.raw 2 0x177ddf5 8 0x138020c04013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t681.length) := [(2144,0,0),(5763,0,1),(5301,0,2),(5192,0,3),(4852,0,4),(5162,0,5),(5415,0,6),(4233,0,7),(6508,0,8),(5108,0,9),(5215,0,10),(4807,0,11),(4862,0,12),(2454,1,1),(4256,1,2),(0x830ff,1,3),(4721,1,4),(4067,1,5),(5464,1,6),(5720,1,7),(5031,1,8),(5513,1,9),(6588,1,10),(6384,1,11),(4051,1,12),(1883,2,2),(5111,2,3),(5611,2,4),(4490,2,5),(5354,2,6),(4334,2,7),(6572,2,8),(6085,2,9),(5598,2,10),(5798,2,11),(3889,2,12),(16175,2,39),(2564,3,3),(5187,3,4),(5117,3,5),(5177,3,6),(5124,3,7),(5124,3,8),(5133,3,9),(5111,3,10),(5139,3,11),(0x6408b5,3,12),(0xb4cb4,3,13),(0x4fd77,3,14),(0x624e8,3,16),(0x1ac47,3,33),(0x159bba,3,35),(0x84c98,3,43),(0x2cba11,3,45),(0x139809,3,51),(0xeffed,3,56),(3010,4,4),(6482,4,5),(4617,4,6),(5227,4,7),(4422,4,8),(4876,4,9),(3699,4,10),(3671,4,11),(6340,4,12),(2732,5,5),(4183,5,6),(4585,5,7),(5246,5,8),(6156,5,9),(4153,5,10),(4983,5,11),(5376,5,12),(2279,6,6),(5248,6,7),(4882,6,8),(5614,6,9),(5602,6,10),(6604,6,11),(4949,6,12),(0x1a11ff,6,36),(47920,6,39),(0x5e762,6,53),(2093,7,7),(6801,7,8),(5775,7,9),(5816,7,10),(5526,7,11),(3899,7,12),(1305,8,8),(4024,8,9),(4863,8,10),(5447,8,11),(6466,8,12),(1981,9,9),(4771,9,10),(3681,9,11),(6334,9,12),(2916,10,10),(6754,10,11),(4773,10,12),(2221,11,11),(4635,11,12),(2286,12,12),(28954,13,25),(0x6d03b,13,35),(0xc1814,14,44),(0x6e739,14,51),(0x2dea8,14,53),(0x19f29,14,54),(0x1cf6d,18,47),(93988,18,51),(0x3236d,18,57),(50950,21,47),(0x1eba0,22,47),(2281,22,58),(0x12c3f2,24,35),(0x4444a,24,53),(2737,25,39),(14683,25,55),(37645,29,53),(6350,31,39),(0xc93ca,31,47),(0x1921b,31,57),(0x1cc6f,35,39),(0x2068b3,35,44),(0xd91d4,35,51),(0x6653b,35,52),(0x70c33,35,55),(0x4a11b,35,57),(0x4979e,35,58),(5754,39,43),(33805,39,52),(657,39,56),(1097,39,57),(27189,39,58),(0x166fc7,44,44),(0x1feb4,45,57),(0x75765,47,47),(0xa9740,47,53),(0x24dab,47,57),(71802,48,53),(0x808c5,48,55),(0x1eb590,49,51),(0x10b97b,50,58),(0x3a60f,51,53),(0x94dbb,51,55),(0x1da53,52,53),(0x2ef1b,52,54),(0x9c4ee,53,55),(0x4cb53,53,58),(0xb1f00,54,56),(0x5af50,54,57),(0x197c80,54,58),(0x261d3,55,55),(0x1bd34,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(127,![10,6,37,0,-17,8,0,-40,23,10,7,-37,-25]),(252,![12,-3,27,0,-3,-18,-40,-12,-15,17,3,23,19]),(401,![15,-40,-5,0,-10,3,2,10,-10,8,27,-6,-9]),(203,![10,12,37,0,-18,17,10,25,-40,-38,1,-28,32]),(1005,![1,-34,-6,0,39,29,-20,-11,-5,10,-40,-32,21]),(597,![28,-18,40,0,-21,-12,-8,-30,9,-2,8,1,19]),(1825,![31,-22,-4,0,6,-5,-13,29,-40,6,-15,27,9]),(276,![18,-40,-24,0,19,-4,5,-5,7,7,31,-20,-17]),(72136,![1,1,1,0,-3,1,0,4,-2,-1,3,-4,0]),(452,![5,-7,7,0,-18,-11,2,19,24,-28,4,29,-40])]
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
theorem conclusion : AffineWireTree.Solves t681 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N681

namespace W113Vega13.C00.N682
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t682
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t682.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2c8846427d45a5381594,0x1000200110100,[.raw 2 0x1fff5df 23 0x12f020a3a05390535021b02190218020e020d1e030a13]⟩,⟨2,0xa852606496dfeccd992,0x110101001112,[.raw 2 0x35ddf57 10 0x13a0203020206013102]⟩,⟨2,0x60d66173de272ac65ab6,0x100100121100,[.raw 2 0x37df75f 17 0x12b0205390a33021f02190218040d0f0d]⟩,⟨2,0x2a33057cea2fe6a32caa,0x100100211100,[.raw 2 0x37dfd5f 37 0x12b02079d3a03c23903db330a292628252703c2230a1e04b01902fc1602fc155a0d168919]⟩,⟨2,0x70e2891fd40730599dc4,0x1001010110002,[.raw 2 0x1f775ff 10 0x13102013a0203020206]⟩,⟨2,0x650230a837de94f72a5c,0x1000100210100,[.raw 2 0x1fdfddf 33 0x12f02193a19394b384b35192d02280327019623281f281914160a0e640301961b]⟩,⟨2,0x13f058b62b0d4fa8f6ca,0x111011020011,[.raw 2 0x3575ff5 8 0x138020704012c02]⟩,⟨2,0xa34d4788d2874f3ecd2,0x1001200110100,[.raw 2 0x1f7f5df 12 0x12f020904013a0207020306]⟩,⟨2,0x31f993ad5b77aa692a00,0x1001210110100,[.raw 2 0x1f775df 31 0x1af3801af3601af3102932f04290b266e1b281a01b41805d513013a020304]⟩,⟨2,0x4b6481738d09d78603e,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x2169022d92b09fa9749a,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,0x2a8571059cd6b43c5674,0x110101020110,[.raw 2 0x35ddfd7 12 0x1380134012c060131020304]⟩,⟨2,0x4ece3b4954d9c0c0626,0x1011011020011,[.raw 2 0x1d75ff5 17 0x5390a33021f02190218040d0f0d012b02]⟩,⟨2,0x1689d1d5577641b9e94c,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x1b6769a21c4aac2b1e6a,0x10110201100,[.raw 2 0x3dd7f5f 23 0x139020a3a0535052c0a23021a02190211020e020d0a13]⟩,⟨2,0x43c7c73fd5b78c0e14c0,0x110201011001,[.raw 2 0x35fdd7d 8 0x137020136020904]⟩,⟨2,0x70ec05ccfab07a86a92,0x110101200110,[.raw 2 0x35ddfd7 31 0x2d3a19380f34192f0a2e2d2b022714230221041e04190e154b190131020304]⟩,⟨2,0xf09943b9dc3b004c85c,0x1121001010011,[.raw 2 0x177ddf5 27 0xa3a0f380a350f33142c0a2302120210080e080d0a032817013902]⟩,⟨2,0xb831533d7d7e9227250,0x1001210100110,[.raw 2 0x1f777d7 8 0x136020904013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t682.length) := [(0x8fcae846d6a2554da488,3,13),(0xf2da16fd4f7225bb65c0,3,15),(0x19beabc4b3b8896cda034,3,33),(0x5cce64fab6cc2589870c,3,38),(0x2c8b56be732ba69c1be,3,41),(0xb136659e68d855f8a48,6,39),(0xbe7d5172dbe6b433d16,6,40),(0x1c109044770dba6eb56e,6,42),(0x16aa36328540a4bc6b58,13,35),(0x6701e1735f5978b822c2,13,53),(0x90c3074ad69e15714e06,13,58),(0x328c36fde2e351c4814,14,14),(0x35ca3c869e560b95d1bc,14,16),(0x5cf175167e955702b378,14,17),(0x2742e2dd6c649003968,14,18),(0x8c26ee3bc6ba375932e8,14,31),(0xb2666542b81680b410,14,39),(0x4614e00083730abdae8,14,42),(0x69c92b372cb29c7234e8,14,44),(0x79f78b9db520b78ff318,14,45),(0x55a821b599c883c83d8a,14,54),(0x39eeace2b331780d85b2,15,44),(0xfe22f482a85152f33074,16,35),(0xd23a5cfba660f3f5ea96,17,43),(0x862794726faece80ecbe,17,44),(0x4946833e71f654a96f38,18,24),(0x9a61a9adfa630712ad5a,18,56),(0xe41d83e2141f4be2930c,20,35),(0x10b0906918fa2457203c,22,51),(0xee31c33f94a1f081eecc,23,57),(0x14f53b72afee0de8ba738,24,35),(0x238323f913df902b1306,24,39),(0x12dec7cd5eb2c908f42,24,42),(0x182a876475a56d2547532,24,53),(0x36547284eb36297d3e36,24,57),(0x20ed8b4b53190bcb772cc,24,58),(0x5bcba77855d097c1316c,25,25),(0x6f4c9b1fb95c7025a40c,25,35),(0x7258b45966583871c0e,25,40),(0x5bee8d2dd01e49372e62,25,49),(0x7db44961ff2c38d3c908,25,51),(0x9032509e42c63306e544,25,53),(0x77ec75eb3b3eb4e927be,25,58),(0x10189ff92b5484090d74,27,45),(0x6a721b125600e3491594,27,57),(0x950bb22928a94fb3f8ce,29,56),(0xc300f281edccfa67fb4,31,31),(0x1616726f3e5257701e6d4,31,53),(0x12bbee82d5ee9b811af74,31,58),(0x2589de7dbd05f9d960e,32,39),(0x16178788c93a677d5c,32,44),(0x23e74861bfcae47102b8,32,53),(0x1f7bf70ad808aa3f5de,32,54),(0x2a2749afeba85385743ee,32,58),(0x2756af60b0db899a3b40,33,53),(0x7cf7f388749146fdf948,33,58),(0x2c04460638aacd87d6d8,35,39),(0x5a4aa103b3f60e0756,35,41),(0x187c05c36e48ac0b6fe7,38,44),(0x379ae39674aa769b70bc,38,49),(0x1deff9eb7b0cdde8c0da,39,51),(0x406f86eb0d08988aa40b,39,52),(0x2e1b220889918a64483a,39,56),(0xe676146389f8da17d4,39,57),(0x1316bb1cbd1221736d5a,40,56),(0xdd323051b2d765cb1a2,41,51),(0x7e61ef716f6f514c30d,41,56),(0x9ddb49e7af1fadb0203,42,57),(0x21b0464c1de6b8f5b871,43,44),(0x273580a178439dd9517a,47,47),(0x95b3cf91916bf4a0fe69,56,58),(0x16c5039d93ce28ce85c48,57,57)]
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
theorem conclusion : AffineWireTree.Solves t682 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N682

namespace W113Vega13.C00.N686
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t686
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t686.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x993d36c8401300e85265e,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02013b0138012d06]⟩,⟨2,0x9b4494f4aa0813a2c5bc6,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020704]⟩,⟨2,0x3c8b903a6e4139979f34,0x100100111200,[.raw 2 0x37df57f 10 0x12b02013b0133012d06]⟩,⟨2,0x3abe1981bfe4403e5ddc,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020138020704]⟩,⟨2,0x260d43a71dda75ac067e2,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13202013402]⟩,⟨2,0xd766a5b470f762a80b6c4,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13102013c0134013006]⟩,⟨2,0xcdbda20c7108cf6f1f2a,0x1001010120001,[.raw 2 0x1f777fd 14 0x13102013c013401330130012b0a]⟩,⟨2,0x33ba477ed5231c9a80d6e,0x1001010101120,[.raw 2 0x1f7775f 12 0x13c013b0135060138022404]⟩,⟨2,0x35f91bc3f0efce9a93f5a,0x110102011001,[.raw 2 0x35dfd7d 6 0x13702013b02]⟩,⟨2,0x7d40ba96f9fcd33b03ec,0x110101012001,[.raw 2 0x35dddfd 10 0x13702013c013b013506]⟩,⟨2,0x2f68a3360f466e7652ca,0x110201011001,[.raw 2 0x35fdd7d 31 0x13702283c323b3c3632350f321431142f01270e1d0e1b06180414040e6e1b]⟩,⟨2,0x3a2cc1244692e3fb98aa8,0x2010010001111,[.raw 2 0x3df7f55 13 0x13c0201390130012f01250209]⟩,⟨2,0x398216f69349e0ec3ff66,0x1010020001111,[.raw 2 0x1dfff55 10 0x13c0201340131013006]⟩,⟨2,0x4e61ec7736be07fdca702,0x1001010101210,[.raw 2 0x1f77777 18 0x13c013b013506013b01380137012f012d0a]⟩,⟨2,0x291f943b6c6a63b0eb53e,0x1010211000111,[.raw 2 0x1df5fd5 12 0x13b0133012d022408013502]⟩,⟨2,0x3d549fe832ec819de4428,0x110101021110,[.raw 2 0x35ddf57 14 0x13c013401330130012b0a013102]⟩,⟨2,0x430e069883aa8cb11dffe,0x110211000110,[.raw 2 0x35f5fd7 6 0x13402013202]⟩,⟨2,0x45561ee9a8b9efcc409bc,0x1000110101120,[.raw 2 0x1fd775f 10 0x13c0136013006013802]⟩,⟨2,0x6af792ad0181c7642ce6,0x1001020101110,[.raw 2 0x1f7f757 14 0x13c013b01350601370134013106]⟩,⟨2,0x13ea9f307fd6bcc743ba4,0x111011000211,[.raw 2 0x3575ff5 10 0x13b0138012d06012c02]⟩,⟨2,0x66d6531ef9f982c63b06a,0x1101001020011,[.raw 2 0x177dff5 8 0x13902012e020704]⟩,⟨2,0xed793961b944214eff22,0x101100211000,[.raw 2 0x375fd7f 28 0x135027d3c32371934322f042a012764231e200a1f3219141501af17]⟩,⟨2,0x96d4ac64b152883414b8,0x1101011000211,[.raw 2 0x1775ff5 10 0x13b0139012d06012e02]⟩,⟨2,0x25aa8f8ac5c350e38316,0x111001010021,[.raw 2 0x357ddfd 10 0x13802013c0136013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t686.length) := [(0x1b9799fd58114d785c1f6,3,39),(0x6f848704788a187851334,6,39),(0xe8f876baa006e17ad708,13,25),(0x94ec9f3d420867b8e434,13,35),(0x8da319cd7e6956c635044,14,60),(0x126ae5c9b40c5fbd9611da,16,57),(0x13133011b9d45a258eb46a,16,60),(0x23f19885bed8d6658e77c,17,43),(0x41689e1fe09bbd0be35c4,17,47),(0x36ee99e0683fb6d515b98,17,53),(0xdf2f01da14ac343f0b30,21,29),(0x85fa1e2da7e6b4161098,23,29),(0x864501f043f918435c68,23,38),(0x2fdfa1b4291e320cc146,23,40),(0x164d8eedbc6d1d0131cf0e,23,49),(0x4f2153169392d7fbe77c4,23,53),(0xd9bafe370a76091e878bc,24,35),(0x16c8ba604296931755f2c,24,42),(0x3f9fe951e60f14b4d345e,24,46),(0x710f56223d122a81e58b4,24,47),(0x415cb6ba463dad13a785c,24,49),(0xfba7e6daf0e840ae316a4,24,53),(0x15500d891672292779e94,25,25),(0x329e3b3fa217337a13738,25,29),(0x14e2756f429877cf40030,25,38),(0x9990c5ace01f68301e3e0,25,49),(0x640f132e655abb81e66fc,25,51),(0x204edc73a76cc8e3418528,26,47),(0x473a20af75f75f8f1644c,26,57),(0x1b4b0a7f36958b1ef351a,26,58),(0x1afd5e036d1ea653ee4a0e,26,60),(0x2534ac6ae57c70854390,27,39),(0xcd9344e839f0522bdc1d2,28,51),(0x79b7d220a5949d0711fa0,31,32),(0xd72154957850f02fe30,31,39),(0xde16c77e8b1d8ee2ae84,31,40),(0xb9ea5fe083521dadcc3be,31,45),(0x16e00ae3b2efcbeff19e7c,32,47),(0x9885ca7e7a6b7871e3a12,32,54),(0x6dbac3543b3b2259aa7e4,33,43),(0x95873157da7b007a2d732,33,47),(0x8606c28c4b9578e464400,35,38),(0x2e70424d13e91a4bb9ac9,38,47),(0xa9d9b49c66a8881280f1f,38,53),(0xc03368a7b2e62eb606e0,38,54),(0x47ef4df63e072e0736281,38,55),(0x881dbcd7f2c3b77d7c2b0,38,60),(0x541836e3af63274ba9f72,39,45),(0x44e15156488196552a6ce,39,46),(0x6408175e87b729351ba6,39,48),(0x22ae6f3f0e5284af4c17b,39,56),(0x860ad3c4c42290afcb638,39,59),(0xcfb1d4243c53ce2c95c4,40,45),(0x179639389e0a2244ca37c,40,46),(0x1479d742d91574d481747,40,51),(0xd7af3d5850c108e57149,40,55),(0x1ef5aa50abc2c10480abe,40,59),(0x170338ae9f7f7d6973837,40,60),(0xd352931bdaf18bc05fbc,41,51),(0x1e6d1dfdb4c4a7828fa08,41,59),(0x328661d62cb35f25f98d,41,60),(0x12084262871019f7dccf,42,46),(0xfe2f7b8bc704c2c6723,42,51),(0x3b6832833867f5ebcaaf5,42,52),(0x1e559aec819b2b93860fc,42,53),(0x1ea8b67ca2489ab2561df,42,56),(0x189af8ff9336bb7d243b1,42,60),(0x2ad85a51a692bfabc112ab,57,57)]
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
theorem conclusion : AffineWireTree.Solves t686 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N686

namespace W113Vega13.C00.N687
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t687
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t687.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1b1d59dcd4223833dc72580a86,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02013b0138012d06]⟩,⟨2,0x494be1eec1f78afe7f4ea6928,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020704]⟩,⟨2,0xfab12bf4d80fddf0bf65548f2,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x5a6e0ff5e317b79b3342e4cb8,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13202013402]⟩,⟨2,0xd0a3dc0a098ea9b03d66f1982,0x100100111200,[.raw 2 0x37df57f 10 0x12b02013b0133012d06]⟩,⟨2,0x60161f1d6d7bc151261327164,0x110201011001,[.raw 2 0x35fdd7d 8 0x137020136020904]⟩,⟨2,0x8aeb7772317547f13488a6b5c,0x1210010001111,[.raw 2 0x1df7f55 10 0x13a0139012d06013c02]⟩,⟨2,0x4b20a58ef9310c8e6446be864,0x201101110000,[.raw 2 0x3f5d5ff 10 0x13c02013a0139012d06]⟩,⟨2,0xac3f5a0b1a18090bd252195d4,0x1001210100110,[.raw 2 0x1f777d7 8 0x136020904013702]⟩,⟨2,0x8488d8512fb109a1d22caa3c4,0x110121000110,[.raw 2 0x35ddfd7 8 0x134020131020304]⟩,⟨2,0x3cf1e16a2a92e84a52ec62ea0,0x110101021110,[.raw 2 0x35ddf57 12 0x1340133012b020308013102]⟩,⟨2,0xa31b950c7a6fde343277fa9ea,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x13902013c013a012d06]⟩,⟨2,0x3021d652de9643a408c4b8998,0x10110121100,[.raw 2 0x3dd775f 8 0x12e020704013902]⟩,⟨2,0x25f4ac0f2f9df9436f8eab68,0x102100111000,[.raw 2 0x37df57f 10 0x13502013b0133012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t687.length) := [(0x6208b623bfee719b93257466bc,3,13),(0x9f3b47e65bfabfa9f67c6e834,3,14),(0xccec2010a9341d0e4f01462d8,3,15),(0x35eebb77432fafe34f9a3efb2,3,38),(0x572755faedb4fb9b4e25751a2,3,39),(0x367e6ec09f3930cba55191d764,3,47),(0x8ad472ebb9a5d2e4f8ac91fd0,3,49),(0x72f4eb5e7c4d71dda41f326c,13,35),(0x4520fc86fbbb1b956b0086420,14,22),(0x195e5024583a637301caab59c,14,44),(0xb6d2ba8042a3e5172c1db9bb8,14,51),(0x7fcf82f8bcd4332f9d3613f0,16,59),(0xd740c603967bd431c30c4c83c,18,56),(0x4209cbedc94ab60280810bfbc,22,51),(0x623b2af0ca6a9a595cba745448,24,35),(0x9c8c63749f888d633d0b8057c,24,36),(0xa60218a8fc516f5887feb2ace,24,44),(0x196a3449c21b07ff87c170b492,24,47),(0x13b073f82c5648fbc6fe3d5f56,24,49),(0x4c27718ad0ce1fa91b5597e81e,24,50),(0x268821f74bf4ea8878bb0d67fe,24,53),(0x32bde81952a12a185806f71242,24,54),(0x1d37d5b253db6367c7a4f36838,24,58),(0x60f56a3f5e5db9ed5519ecd48,25,49),(0x39c7db86e70a0206b7afb85e6,25,53),(0x307e80c0240c0e56179caa2e26,25,55),(0xa99df865eab110d87f463972e,26,47),(0x180962b8cdeb0a3b4ad3a4d0f4,26,58),(0x10de5c78e4c159c02bf8801904,29,59),(0x3d1656776173be99d0c0e1214,31,39),(0x3ad4432491caf3674f1c07cb02,31,45),(0x34c5e1b9661d931e5533cce2e8,31,47),(0x1d5b0464892596c62b868aad92,32,47),(0x113824dd9d65cb6b0beebd6e7c,32,53),(0x8ffaca24d3b8d5f04932832d2,32,54),(0xae602fe97e74fe827127f528c,35,46),(0x86a240a64537f57f1aef8e7766,35,51),(0xb11c9881a2cb564a2bccd1f918,35,52),(0x24865a7bebe345734195b4db94,35,58),(0x56fee80857c57237ceb976b0f2,36,46),(0x36581e62c40094f7b2f82126c,39,45),(0x4199b7c99e8de5fc6fd1f413f,39,46),(0x84436b03c848e4f3dc355c2b2,39,56),(0xa7a8e6e1cca59fc4e27c9e1ac,39,59),(0x1d510168197c2408d3330922c,42,51),(0x987d8cd59ce480f13ae937e,42,56),(0x7cf854868ce695d7b488c87cf6,43,55),(0x42f57e2d827e30299cef1bf2bd,44,49),(0x893a6b4e64f20b269a26b4c343,44,57),(0x88623013bf17785255b04fce02,44,58),(0xab2824c8b3efcc4c2654a5977,45,51),(0x2b54e5b2aedb18513668b0fe5,45,54),(0x1244269db05c68448e225869a5,45,59),(0x52c879c25dbd03c17c15d3fce3,46,53),(0xb37f2f21a2d6a7cf283604754a,46,55),(0x28b193e9b050e267a5dfc3ea92,46,60),(0x275e61073cf9df4351db25e530,49,49),(0x2ee434d2ec6b4d46dc6dc744c1,49,57),(0x4a938df4a71a7334195d45a5fc,49,58),(0x124d5d7bfd0942a4a5a5c9eb06,50,52),(0xa2329337a542fed8be9dd00e24,50,56),(0x1748dd726e3afbc166fc150094,50,59),(0xb1521b1c7cf0f65a3c375ec1e,51,59),(0x15184171e65d38f47bb9c49876,52,53),(0x47dd8e3c4f90104ab7577f5826,52,54),(0x231ccb1f62106ddd75c958b804,53,56),(0x6bc9d9d53efc8274d234aecdb5,53,59),(0x86706904e59baa4b2a536b7b01,54,56),(0x5fe34a2d270e7859d90932489a,54,59),(0x21d60c89b99ca8261221d5648f,56,60),(0x2e2dc67805837178f129f20e95,57,57),(0x29c50db32796077ec59f9cd134,58,58),(0x8648935cbf442bd9b7d7a13ea,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1e0d344ff03118a42ef58d610,![3,-2,-2,0,2,-4,1,-2,4,-1,0,3,-3]),(0xb5fac079d8ef2810478f218,![40,15,-39,19,-5,-22,31,21,-35,39,7,-4,17]),(0x1a327c3a2f0b539fc3823be4,![10,-9,-2,-16,-8,22,34,7,7,3,13,-35,-40]),(0x457649294c246f69fafb8fc,![0,19,14,14,-40,-16,5,35,4,-10,10,16,-11])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 125
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t687 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N687

namespace W113Vega13.C00.N689
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t689
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t689.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xc6ef7f5b8c1ae5ef8cc3dbc,0x201100111000,[.raw 2 0x3f5f57f 23 0x13502053c053a05390531052f0a240a23041f060e0f13]⟩,⟨2,0x2a11e9e264c2509a783f394,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13202013402]⟩,⟨2,0x285b0efcef5c3e0ae73eac46,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020138020704]⟩,⟨2,0x983d8159ff0a21cf5809bdee,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x6d4494055dd30ac2b5cf0bf8,0x120101011000,[.raw 2 0x37ddd7f 24 0x13c02233823362331372e032a081a24160e0e080d019113]⟩,⟨2,0x709d4fbb0f0c44cb1d12500,0x110101021000,[.raw 2 0x35ddf7f 27 0x13c024b384b344b31642f042a01290a200a1b01821a0a0d02ac15]⟩,⟨2,0x1a3ba0021f7b62d06eb431ae,0x100100121100,[.raw 2 0x37df75f 23 0x12b02053c05340a330531021f021902180216020d0f13]⟩,⟨2,0x1fda9436c073b5e10f88a8d4,0x101100211000,[.raw 2 0x375fd7f 23 0x13502053a0537052f0a240a23021f02190415020e0f13]⟩,⟨2,0xf048a9aa5349ef67cc92416,0x1201001010011,[.raw 2 0x1f7ddf5 34 0x13902143c0f3b0f3a2336323532344131232e01872d0427018c230c20061e01c81b]⟩,⟨2,0x1f7f74d95a06995d3187d776,0x110101020110,[.raw 2 0x35ddfd7 12 0x1340133012b060131020304]⟩,⟨2,0x7e5ef4b8b19362ce9c4633c,0x110121000110,[.raw 2 0x35ddfd7 8 0x134020131020304]⟩,⟨2,0x2e6bf584b5dab95bb2dcf746,0x110211000110,[.raw 2 0x35f5fd7 6 0x13402013202]⟩,⟨2,0x403518a5fd01eafc6dadd4,0x111011020011,[.raw 2 0x3575ff5 8 0x138020704012c02]⟩,⟨2,0x2a674735466a530872ba0be4,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1360133012d022308013002]⟩,⟨2,0xda7314042b7147e00f13850,0x210101011000,[.raw 2 0x3dddd7f 29 0x13c0219391e3614350f310a2d0f2b2823041f041b081602120c0e2d19]⟩,⟨2,0x87b1953105baf0596085b1e,0x1001210100110,[.raw 2 0x1f777d7 8 0x136020904013702]⟩,⟨2,0xc51a47155265f0151cd50,0x1210011000111,[.raw 2 0x1df5fd5 23 0x53c053a05390531052f0a240a23041f060e0f13013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t689.length) := [(0x1dab7500e65ae7934659d378,3,15),(0x4597516b8193645abe05bb4,3,41),(0x870022e13cb3aa458ad91b10,13,57),(0x21f12bb9f173186c382a548,14,16),(0x44d653d9a6fc1b51e3456d98,14,18),(0x4d024f398691b4acca542a88,14,22),(0x4a1bf5372eb860a7e2496c7c,14,31),(0x41b0b7b8eccf60d282e1ece8,14,50),(0x168a71fe726beacaac4e7360,14,59),(0x18ec0e9a03e6891b78c1b448,15,44),(0x7074318e07501d7c369d3c,16,22),(0x108d2d55b3c7d65c07a5271c,16,31),(0x3d9007b938a5c6e45e126c42,16,44),(0x8b23a3a2ada7dd9601c42ba0,16,57),(0x8d602d0fc6792cf8832b6c32,17,47),(0x84084309659a0ec1ac4bde26,17,53),(0x6d973a6904656de6959f3872,17,57),(0x58422fb6b5d38f79f7e7edc4,18,24),(0x4710d0996bd671e2c6e0190,18,29),(0x2075b1498a398bb2756f3634,18,51),(0x2a962456390f770ff052cb82,18,59),(0x1e070cf564d9442f2aed384,20,21),(0x65c53e52f110474b8fdb454,20,31),(0x31d3898307163a7b26f8506a,20,45),(0x2d8152a37e4d4892bedc9074,21,29),(0x16bb3f6a4ec79b4f446f1a2,21,39),(0x368518f27c24d51a9d1aa7b2,21,51),(0x7be7a66b8055610755e9701a,21,54),(0x20af87b847a7f1d7eb06b0e4,22,22),(0x37c2405a225132128de0140,22,39),(0x4f50c7e546bc8efcd9968cea,22,44),(0x19912f81a375d70249068d7a,22,45),(0x2d91a161e9596d8b728b33a8,22,47),(0x498a258c6de22c33dd72d3ce,23,49),(0xb503c3ac16d3c15dfed0c54c,24,35),(0x47b81f958e1387b158b03ac,24,42),(0x4a6c06adf2f78afb072e966c,24,49),(0x29e651a61c0be351136d0e94,25,25),(0x11211db51d0e7caf1e10724,25,39),(0x44b5b5d136df718041fabfa,26,39),(0xbb1602f1c96f45f114339a6,26,47),(0xdbf5882456ccf44bea751814,26,59),(0x93b992e7080c03b3a68d27c,27,39),(0x492470d4fb976c95fd797f6,27,42),(0x16c42d202be89e71e1db67c,27,54),(0x16a7637e675b9e62d62032d2,28,47),(0xb7a20b0c4cb4c54484635b68,28,60),(0x4c8ae63580e7fe91c6843674,29,35),(0x6ca3b1914d84c3b71b7d9cc,31,31),(0xbb346f2c2b2d121c3c92468,31,39),(0x6d17700d702b4e8db41b0f8,31,42),(0x9d27624268bb003a4ae5a616,31,54),(0x10fe265c3410bbab44f903626,31,59),(0x233e820e6f95eae1328042c4,32,47),(0x12b37486ebbffefb2fc663e4,32,51),(0x72be38581e66c662e5eca018,33,44),(0x1608e39341d269f669ee28e8,33,47),(0x41f87b46d0350e41c092d3e6,33,57),(0x1983805c9491f5035191bc4,35,38),(0x4ce44d7d9c740b9d0557ea76,35,39),(0xf6172fccfdab16aa2ef7362,35,41),(0xc341f2867cf22e91a985131,38,53),(0x10201c7864aa66a9912d8523,38,54),(0x870feee5449f7bcd497e6f,39,39),(0x93980d054a23de86bb47280,39,46),(0x132626ba18c1b4de1986b4d3,39,54),(0x698fe953074ffd7c2cb6a93,39,56),(0x58bd5a9306c8dc140fcc5f6,39,58),(0x7c39564d10b8962aa196c88,40,51),(0xeec4ca746291d12c81bdbf8,40,60),(0x4d7cf9ff6b804af8710b0db,41,60),(0x3a0104f90aa4bd59f9f52d7,42,47),(0xf1125c33447bb9787754fae,42,51),(0x1515b38c7467447d0fb2296c,42,60),(0x34fe28b254cdfa15ea9b033b,57,57)]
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
theorem conclusion : AffineWireTree.Solves t689 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N689

namespace W113Vega13.C00.N691
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t691
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t691.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x490ec,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020138020704]⟩,⟨2,89517,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,95529,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13202013402]⟩,⟨2,72383,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020704]⟩,⟨2,83972,0x110101011002,[.raw 2 0x35ddd7f 6 0x13702013c02]⟩,⟨2,8165,0x110101021110,[.raw 2 0x35ddf57 12 0x1390134012e020308013102]⟩,⟨2,38657,0x101100211000,[.raw 2 0x375fd7f 23 0x13502053a0a370536052f0a23021f02190415020e0f13]⟩,⟨2,12373,0x110101020110,[.raw 2 0x35ddfd7 12 0x1390134012e060131020304]⟩,⟨2,33483,0x1201001010011,[.raw 2 0x1f7ddf5 27 0x13902053d0a3b053605350a340a31052e142d01271e2302202317]⟩,⟨2,45011,0x1001010100112,[.raw 2 0x1f777d7 6 0x13c02013702]⟩,⟨2,26236,0x110121000110,[.raw 2 0x35ddfd7 8 0x134020131020304]⟩,⟨2,77023,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,25484,0x1101001020011,[.raw 2 0x177dff5 35 0x1390203db3d01e13a4b384b343233323103902e322d092801263c1b0a14320d05bc1b]⟩,⟨2,92922,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1360133012d022308013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t691.length) := [(8054,0,0),(16593,0,1),(16483,0,2),(16470,0,3),(16333,0,4),(16602,0,5),(16676,0,6),(16425,0,7),(16528,0,8),(16161,0,9),(16083,0,10),(16631,0,11),(16134,0,12),(8273,1,1),(16272,1,2),(16347,1,3),(16420,1,4),(16367,1,5),(16221,1,6),(16494,1,7),(16161,1,8),(16334,1,9),(16406,1,10),(16362,1,11),(16555,1,12),(7938,2,2),(16429,2,3),(16501,2,4),(16341,2,5),(16031,2,6),(16796,2,7),(16038,2,8),(16443,2,9),(16420,2,10),(16766,2,11),(16656,2,12),(8175,3,3),(16466,3,4),(16366,3,5),(16406,3,6),(16347,3,7),(16423,3,8),(16396,3,9),(16445,3,10),(16277,3,11),(16347,3,12),(0x54f54,3,13),(0xae6a8,3,14),(22821,3,38),(0x37e11,3,39),(44192,3,40),(0x3e060c,3,44),(0x17c84f,3,47),(0x1cea17,3,49),(0x2b6f6e,3,57),(0x727a7,3,58),(0x46c4e6,3,59),(8129,4,4),(16388,4,5),(16248,4,6),(16398,4,7),(16391,4,8),(16331,4,9),(16395,4,10),(16561,4,11),(16438,4,12),(8121,5,5),(16165,5,6),(16370,5,7),(16283,5,8),(16495,5,9),(16582,5,10),(16304,5,11),(16562,5,12),(7424,6,6),(16703,6,7),(15428,6,8),(16966,6,9),(16063,6,10),(17595,6,11),(17487,6,12),(68676,6,39),(0x128984,6,52),(0xf4759,6,53),(0x31d59,6,59),(8005,7,7),(16686,7,8),(16334,7,9),(16454,7,10),(15994,7,11),(16143,7,12),(7895,8,8),(16787,8,9),(16183,8,10),(17169,8,11),(17094,8,12),(8253,9,9),(16441,9,10),(16107,9,11),(16089,9,12),(7858,10,10),(17214,10,11),(16518,10,12),(7407,11,11),(15632,11,12),(7819,12,12),(15930,14,25),(0xba454,14,35),(2263,14,39),(0x54ad5,14,44),(0x5f9e1,14,50),(0x81ce2,14,54),(0x3be39,14,57),(0x3c04e,14,59),(28324,22,59),(19206,23,56),(0xe5ea5,24,35),(980,25,38),(0x60b05,25,51),(0x7f340,25,56),(26393,25,59),(0x41f38,25,61),(1763,31,32),(6775,31,39),(47192,31,46),(0x282ba,31,52),(0x4ae91,31,58),(0x6915e,31,59),(0x35e58,31,61),(4216,32,39),(13168,32,54),(0x19b4c6,35,51),(0x2d0c7,35,52),(0x94754,35,57),(0x17904b,35,58),(0x58967,35,59),(0x92929,35,61),(0x13a93f,36,56),(8559,38,50),(17660,38,54),(57901,39,46),(30839,39,52),(0x2205b,39,56),(27768,39,61),(0x117538,43,47),(0x411fc,44,44),(0x1d98e,44,58),(0x9a479,46,47),(43151,46,54),(18289,46,58),(88100,49,49),(0xd90e7,49,51),(0xbde4c,49,53),(0x126ec4,50,61),(0x2fb3e,51,54),(0x94b07,51,57),(0x10fade,51,59),(0x8ddbf,51,60),(0x44363,53,61),(0x5c182,54,61),(61519,55,56),(0x25f9ae,56,59),(0xfb7b8,58,60),(0x14db33,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1867,![6,2,40,-1,-5,-7,-14,-35,4,11,-8,-2,8]),(735,![2,-3,-12,2,-4,-3,-40,12,-26,12,-13,38,28]),(505,![8,31,8,1,2,-3,-10,2,-14,-40,1,-1,-2]),(1421,![31,-7,-8,-4,1,-19,-15,2,-9,8,40,-30,16])]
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
theorem conclusion : AffineWireTree.Solves t691 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N691

namespace W113Vega13.C00.N692
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t692
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t692.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1c4107fff4ff6918,0x110101021110,[.raw 2 0x35ddf57 12 0x1390134012e020308013102]⟩,⟨2,0x161a2670619f40a8e,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0xef3a15b3f0c432ca,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02013d020704]⟩,⟨2,0xdc00ac482fdb7886,0x2000100110100,[.raw 2 0x3fdf5df 10 0x12f02013d0207020306]⟩,⟨2,0xc2f2cce2662a21ac,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02013d020704]⟩,⟨2,0xa2ce64fca261055c,0x110101020110,[.raw 2 0x35ddfd7 12 0x1390134012e060131020304]⟩,⟨2,0x222571a9954768,0x1001020111001,[.raw 2 0x1f7f57d 8 0x131020304013402]⟩,⟨2,0x9557c8e6ab1def66,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13202013402]⟩,⟨2,0x6660b5299b1cef7a,0x110101011002,[.raw 2 0x35ddd7f 6 0x13702013c02]⟩,⟨2,0x3061a66d888221d0,0x111011020011,[.raw 2 0x3575ff5 8 0x138020704012c02]⟩,⟨2,0xf4461a1c4d651cd4,0x1001010100112,[.raw 2 0x1f777d7 6 0x13c02013702]⟩,⟨2,0xcd725f372d9413e8,0x2111011000011,[.raw 2 0x3575ff5 8 0x13d020704012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t692.length) := [(0x429b09874083896e8,3,16),(0x29c3a6265ecd70f18,3,18),(0xa099adf343845de,3,40),(0xaa539be8a90abb4,3,41),(0x71806f73f140de62,6,39),(0x9edd723dff8264e,6,40),(0xc133759a1c0f7e6,6,42),(0xedb839cb4db5d930,13,25),(0x293732531e51dc03c,13,35),(0x423f975c70c650b7a,13,59),(0x7d2fc5a70e35a494,14,22),(0x44d8094cbeb89858,14,31),(0x54663e55dafa4251c,14,35),(0x2cecbd1be7e726d6,14,39),(0x17236eb8b2756873e,14,60),(0xefe7d4d363cf8544,14,61),(0x3149c560aaa9383c,16,58),(0x30f6570fe7ad8142a,21,47),(0x8b8fdce63714759c,22,43),(0xaa0a43109881478c,22,57),(0x184be1e0474d24ec4,23,24),(0x51d5877178720cc,24,49),(0x162a8b4893ae5f342,24,50),(0x36708f70ee983448a,24,53),(0x4f4c6835d0dd547bc,24,54),(0xe458adea54f38c82,24,60),(0x63b2e4ac9f5b30a6e,24,61),(0xabb688c1a8295c4c,25,25),(0x2c8ebc07c1055600,25,38),(0x155ebc73f694e57ca,25,47),(0x73ec5afb3510711a,25,51),(0x1fddd8f6fef96d888,25,53),(0x3f4a6a105a624daba,25,56),(0xb09a00fa83fd98b8,25,57),(0x110a95674f5308222,25,58),(0xd3cd3bf30b921608,26,35),(0xb1cb5215c4c7070,26,58),(0x3e9b3c4fb564044,29,32),(0x1fb48ba597eb5483e,29,46),(0x34bbef4b9e96c160,30,46),(0x10251eb51bd1b2ad4,30,51),(0x158ba5acb7321f978,31,47),(0x1d7d3b5240fc26df8,31,51),(0x226880209034dc15a,31,52),(0xe1de5784a0e92c2,32,46),(0x5301bc56864b7dbf2,32,53),(0x19612fc642a0cd5e8,32,54),(0xf15245ad2b9fb336,32,59),(0x1c5bdb5e52df36720,32,61),(0x1f4aeaff276542aa,33,53),(0x1ea6c1c17a882ef7c,33,61),(0x4321cea97fc0f522,35,38),(0x116e937d1fe3cfd50,35,39),(0x5d9dfee5682983e7,38,59),(0x4cbeb433011810af,39,46),(0x1fd65471bd4320e1,39,51),(0x87ab7f634974d188,39,52),(0xa157aa0919317f2,39,56),(0x21a2db1e2890a237,40,51),(0xfb40df376df88d6,42,46),(0x2b46bf253e4768ec,42,52),(0xed5aa3740316bff3,43,44),(0x995eb001170917f65,43,54),(0x10dbff367cf6b2599,43,60),(0x9c625def0dd40284,44,44),(0x35bd6e5cc4b11a728,47,47),(0x1549ec4531707d901,47,54),(0xe64af83e06023a6e,50,57),(0x5859d39688b27e48,51,53),(0x28d5b56301a3f4009,52,61),(0x1cac1d97dc7fc93f9,53,57),(0x7bb0ff2b53bedc4ab,54,56),(0x5f66333359acf235,54,58),(0xf112c63fc6c2dcdf,55,55),(0x2955b26999e817a8,56,59),(0x1675f1b5fadf483c4,56,61),(0x3a6c690d23513563d,57,59),(0xc7540f8dfd864bd5b,57,61),(0x193994a01c7ac4333,58,58)]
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
theorem conclusion : AffineWireTree.Solves t692 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N692

namespace W113Vega13.C00.N694
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t694
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t694.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x41d330717d51cebf640,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x301bced0ea647063c40,0x1001020111001,[.raw 2 0x1f7f57d 8 0x131020304013402]⟩,⟨2,0x376f65c9fb16934b00c,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13202013402]⟩,⟨2,0x167986cd67626add49c,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020704]⟩,⟨2,0x4184d793756b96b5038,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020138020704]⟩,⟨2,0x474bdfa66c76eef19b0,0x110201011001,[.raw 2 0x35fdd7d 8 0x137020136020904]⟩,⟨2,0x1cc61d6962ce8139e9c,0x1101001020011,[.raw 2 0x177dff5 8 0x13902012e020704]⟩,⟨2,0x83e1b9348a2c174f80,0x110121000110,[.raw 2 0x35ddfd7 8 0x134020131020304]⟩,⟨2,0x32c65393b6796f4afcc,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,0x11278a3e371d1526ba0,0x10110121100,[.raw 2 0x3dd775f 8 0x12e020704013902]⟩,⟨2,0x105b89f8dbb270f71ec,0x101101211000,[.raw 2 0x375dd7f 12 0x1300201360133012d022308]⟩,⟨2,0xca14618c2a30840360,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1360133012d022308013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t694.length) := [(0x1567679613a504bb0d78,1,57),(0x2057308b604af89fcc08,3,16),(0x306cece083c8ec10628,3,40),(0x1d3c82182db6d8c1522c,3,49),(0x2b29bba73afe64e73efc,3,57),(0x4ccf4e1aa982e785b4,6,40),(0xbcdf2d2b91975e158c,6,42),(0xd2f73602b7992f9e452,6,50),(0x6af1a75b28ddae06f04,6,53),(0x26bb4ffc2d2b191d7348,6,54),(0x13e2f7a888a1b54c0538,13,35),(0x1d7f6aa42577b67fdb0,14,45),(0xbbcfd5ec3479c9c8224,14,50),(0x93fb52377dd7fe8d35c,14,54),(0x7db3e330145d33f27d0,16,35),(0x468b5c955d20e0bf708,18,51),(0x14aebed30dfe38ea8370,18,59),(0x7ce0651f8d36d7d6f8,21,39),(0x28ef7bebe03c89cc9b8,22,24),(0xd7dfb9ea94314efde56,22,49),(0x9fe478257593a4f5f58,22,51),(0x2d59eb8ad0d05133550,22,57),(0x111c44d68c936cfd4e84,22,59),(0x54deeb557f288849a26,23,49),(0xeae52a07243998f55d0,24,35),(0x49074dbd0239c00e4f0,24,47),(0x7a41a1cf1e5a9e9346,24,49),(0x2e0eed1d54b63b923a0,24,50),(0x3d511f5b4afce0fc518,24,53),(0x26433f39adc1408b3d0,25,35),(0xcea361638744fb416,25,39),(0x54c4bcfd819e929178,25,40),(0x53cf52707c952fb65e0,25,51),(0x19f25f9b3889172041a0,25,53),(0x124245cbfe458c7f68,25,55),(0x9f418ff0e2e94c1cf0,25,57),(0xd09b0793d9564dde54c,26,47),(0x17f1785e1fb637bb660,26,57),(0x29e24a1814d8b52896,27,39),(0x7c3d6b149937d8806,29,39),(0x3b9c4a2b9bbb7898f2c,29,58),(0x7d858d9d62727be0fa,30,39),(0x2f6cd178481226e8524,31,59),(0x4917d7dcf318d6b1d1c,32,47),(0x74acbc22edb141b6ba8,32,58),(0xfae297cb5c7f2e81ccc,33,35),(0x653247893431280118,33,57),(0x114d9f8c8fd24db36e8,35,39),(0x2569e8167cddfe544c,35,44),(0xf69ce4f3fd83e705fac,36,52),(0x6686e05e6fd2c4f81,38,50),(0xadd068d64b3095df5,39,39),(0x15aad5c62368f95e808,39,43),(0xd4bb6d6a2f2acfb24d,39,46),(0x3acf78bb32f2b9cef,39,47),(0xf70aaa0c22bb1e065e,39,52),(0x12db824cbc4f267677f,39,53),(0x2014bff36b7f79a298,39,54),(0x9f1abfa57d9ef06c58,40,51),(0x55197988e086b62f7e,40,58),(0xcc40cc3d79421c488c,42,51),(0x93b3865d1015fb8c18,42,58),(0x55cad1c7ed3474c6976,44,44),(0x71386b7b40af8808364,44,53),(0xcb364bb0f19045a3c6c,44,57),(0x192d0bf14f4047819574,45,59),(0xdbf405cad265104b062,46,47),(0xbea63767be39445c180,47,48),(0x442359eba87eb496491,49,49),(0x3d7cdd70e4cb00bd197,49,51),(0x2c45da4d7f4ca3543ea,50,51),(0x108434a1399f28daa66d,50,59),(0x3d71293621aa24654b6,51,51),(0x13b18104ae881c65d680,52,55),(0x3461261c31b190b6562,52,58),(0x1a18f8d8a1cb6e0472b8,53,59),(0x56fe8a4de8d18081c0a,54,59),(0x767bf7cd92a9a42c69e,55,58),(0x1504a2ff48af8058b1d0,57,57),(0x450d17ae0c5faa1f580,58,58)]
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
theorem conclusion : AffineWireTree.Solves t694 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N694

namespace W113Vega13.C00.N695
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t695
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t695.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x730bd8622f3ea0ff4ba3e,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020704]⟩,⟨2,0x14efa0cd0c462832f2f88,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020138020704]⟩,⟨2,0x55022eca865bbcc1822cc,0x1000200110100,[.raw 2 0x1fff5df 16 0x12f02013b013501340133012d02030c]⟩,⟨2,0x1affe2f6d49f830392bc0,0x1000200111100,[.raw 2 0x1fff55f 14 0x12c02013b013501340133012d0a]⟩,⟨2,0x736baaf68c3641d686ca4,0x110201011001,[.raw 2 0x35fdd7d 8 0x137020136020904]⟩,⟨2,0x3a0f068329f048161fdba,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x2278c59696ae87d6867a0,0x1001020111001,[.raw 2 0x1f7f57d 8 0x131020304013402]⟩,⟨2,0xa895ab9cc56fade36d3a,0x111001010021,[.raw 2 0x357ddfd 8 0x138020136020304]⟩,⟨2,0x17c66e2900e73fa13d782,0x1001200110001,[.raw 2 0x1f7f5fd 16 0x13b01350133012f012d0a0134020304]⟩,⟨2,0x21fac409a8b9396c4e6f4,0x1101001020011,[.raw 2 0x177dff5 8 0x13902012e020704]⟩,⟨2,0xdc875e99c951078a5334,0x111011020011,[.raw 2 0x3575ff5 8 0x138020704012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t695.length) := [(0xb57aa3ab1123604cb936,2,39),(0x10cadd1d65de41df04f930,3,15),(0x20437b5ea653322fc01f3c,3,16),(0x956ac61fc9c128bba93c,3,41),(0x43c8adeb1759850c2a72ac,3,53),(0x30f0b64c06342b0a151b0,6,22),(0xac66813772b65f8a64c6,6,39),(0x6382067878636bc16592,6,42),(0x6a444710f3bfcffffcfb0,6,53),(0xdb7fd03fc28fc17bf445c,6,54),(0x748a8b7bc599159c2118,13,45),(0xe3f096ee65ea560b04090,14,44),(0x970f769809653f9e4e244,14,45),(0x66a60cf4d250f740eed5e,14,47),(0x7e5b54b82c3ece0879982,16,51),(0x3dfe901859f445f6bdb54,16,58),(0xb5dd5041b6acd97182298,18,35),(0x10249b3d240021b1dcc2c,18,51),(0x1e2552df9171fc314710c,19,35),(0x1225f316be0c60b7e788c,22,24),(0x311971f72be28b70603a2,22,57),(0xa94f40e665df3d499b794,23,35),(0x300e5441576e2bcccd5be,24,45),(0x20fc8802c181d265ed24c0,24,53),(0x6cdb18fb5d7a6f64cbb44,24,54),(0x28ccb911d122ce90b4e804,24,59),(0x982c7b4c1adce0a2bc3fc,25,51),(0x88f84af035569677ff748,25,53),(0x9b7a88c234a2003a6a29e,25,55),(0x364f3a061d979d4ff85f4,26,47),(0x42b3be7d5d726b5a71986,26,53),(0xcbbe338156b6212d8869a,26,55),(0x1b7b4f102aed6398580e8,26,57),(0x2b1ad736862dca2d1cdaa,29,52),(0x5b6fcb2257f56fa43ba00,29,58),(0x1b476fa6605928fc9a810,30,58),(0x1feac17610e11338322a4,31,32),(0x2942a761e94f997ae6944,31,56),(0x55e18379814bdd40d11cc,31,58),(0x960d6bea3060fae907a5c,32,45),(0x7584e12d437b1174e64c2,32,47),(0x21880f690f52e142d627a,32,58),(0x2156a22717000211f3eb0,35,39),(0x12fa7821a789f646addc,35,42),(0x1c3db1634ae33bb488078e,35,54),(0x4a0adbcf9cc7fb79b7a14,35,58),(0x33dfe4dc24eb57e8fca5c4,35,59),(0x3deb391bdb70e30a3e55,38,45),(0xeb36a8b0f6aee4b88b56,38,47),(0x29720de2240d8b83dec9e,39,46),(0x200dc04d13256c59cf49,39,51),(0x21bf56f9f11e78f750253,39,52),(0xdf0d0a2ddeedd77f8751,39,56),(0xb5b52f7c0b355cb6268,39,58),(0x182cd2f244acadc061a04,40,51),(0x2d36d81c728ba6c252d8,41,51),(0xe072a0c40cc423e6e63f0,43,57),(0x301b4399b4ae1d3558dea9,44,47),(0x31f93a619ed8853a0a12e,45,45),(0x22f5424a7f947f8938045c,45,52),(0x533b28b96a979c31be2a4,46,53),(0x159bc0b1ecc67f83443ffc,46,55),(0xd1df78934b4cf0c6641fb,47,57),(0x1152f5cde8c0d1de947d08,49,49),(0x2035aa70b389e5bdc0623b,49,55),(0x15f165b9c95a044cbd60a6,51,53),(0x8d30dbbb3c0cc68956c78,51,54),(0x2438db7c6fec13b03c3bef,51,59),(0x3ea90f39a2df653202680a,52,53),(0xe6d9103d3b5afd6389765,52,54),(0x1145a819c125f85880d70c,52,55),(0x6d8a2b83beef555face446,52,59),(0x89261501d93098b8add10,53,56),(0x15ad602cc185b199e385,55,56),(0x2b8015edf0519e6cbf4bd0,55,58),(0x11dac7755f80b109239146,56,57),(0x2262b237189ae08d6a0998,56,59),(0x80b8be46886d974c67b8e,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2b3cec8f85d9db594491c,![1,-1,4,0,-2,0,1,-3,0,3,0,-1,-2]),(0xc324309f1702318f320,![24,-5,-20,0,19,1,3,-17,2,-12,31,-4,-40])]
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
theorem conclusion : AffineWireTree.Solves t695 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N695

namespace W113Vega13.C00.N696
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t696
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t696.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x41435ccfa5a25b249fc,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020704]⟩,⟨2,0x31e2fdaaa6855613f86,0x1001200111000,[.raw 2 0x1f7f57f 27 0x1380135013306373437310a2f022a0a2312211e1f041d020e7813]⟩,⟨2,0x474267c1e54cb5f0ac,0x2000110101100,[.raw 2 0x3fd775f 8 0x138020133020b04]⟩,⟨2,0xac8d7a34a797f1a6d2,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x4c23f3e14f0dd9980c,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13202013402]⟩,⟨2,0x92d5be4c703bee591c,0x110101021110,[.raw 2 0x35ddf57 12 0x1340133012b020308013102]⟩,⟨2,0x3efb74a6c9462790b6,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,0x91dd03729f5811f8a4,0x110211000111,[.raw 2 0x35f5fd5 27 0x373437310a2f022a0a2312211e1f041d020e781301380135013306]⟩,⟨2,0xc88b39116e6eb13b74,0x110201011001,[.raw 2 0x35fdd7d 8 0x137020136020904]⟩,⟨2,0x4fdc9053f91f58b260,0x2111001010011,[.raw 2 0x357ddf5 8 0x133020b04013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t696.length) := [(0xa8ecc15b716615b6dd8,3,13),(0x6cc35a00a49133e132c,3,14),(0xc4b6dca50de39ee208,3,15),(0x11769dab80e64067249c,3,16),(0x613aeffcf2b7a5ee59c,3,22),(0x61f1217052c10d7e1c,3,31),(0x2ffda717eccb290ae74,3,33),(0x3d980cf2f4f32fafbb2,3,44),(0x80fb1759ae7c1159ff0,3,45),(0x222cb9e767d7d5af727e,3,47),(0x817ad35ef8fec5bad24,3,55),(0x24a81db161b7c3274c82,6,53),(0x1aae9641fb9290a23acc,6,54),(0x22cfd5732d122dba656,6,56),(0x192f87a8740ff48e0f8,13,25),(0x202a4ff62c6cc6e2938,13,51),(0x7a8a0abc152b4d3c45c,14,43),(0x322cba3d377591afe9e,14,46),(0x5b2039bc930f9ab618,14,53),(0x60ec6b83d1d53d370,16,25),(0x72453d9fcac63f88b2,18,46),(0x14cf7cf6505c18bd6ca,22,43),(0x20dd7852886b54283f0,22,51),(0x1875a26686cfb258d82,22,52),(0x3046c00f0c839743098,24,29),(0x171096d500c11e196dc4,24,35),(0x5bd035878baf1c25a90,24,36),(0xcd7174c6baa53f861d6,24,53),(0x1c3659d5c5be22c9680,24,55),(0x1183a3a289416ab9ae0a,24,56),(0x1626ef461c02619e04,25,25),(0x2a821103ab2391b5e0,25,29),(0x2a2597aab2778e01e90,25,31),(0x95f644675c71d92ea9c,25,35),(0x30455d866679860ac,25,39),(0x5ef99b74ef3f1c4fe9e,25,51),(0x491a22b6a7450e2eec8,25,55),(0x5b2039bc930f9ab618,26,56),(0x7d4deb5e5bb5980dd4,29,32),(0x4507faecad48efc5db8,29,35),(0x5b2039bc930f9ab618,29,43),(0x7727fc01b0cb841b786,29,46),(0x3c61d08d9a4bd443eca,29,52),(0x8e6271472aecaa88de0,31,35),(0x5658a62f5a56e161730,31,46),(0x52ae1ab1ffb088decd2,31,52),(0x6274a9ef8acd4c56b5c,31,55),(0x112019562c3065382a4,32,53),(0x2a6649b8b3b5bea5b4e,32,56),(0x3b05281b23c2569ceea,33,43),(0x9271b7c2bf42fb55d8,35,39),(0x21f6e5aebe6c1443eb3a,35,46),(0x285a35aaac5b21efdf4,35,48),(0xe8371b5cb1b2c0f1862,35,51),(0x59f73736a8d456d660e,35,52),(0x971a838ba6f8c9a184a,35,53),(0x16c08ac86048a430008a,35,56),(0x246280cee16da05eeb,38,51),(0x1ece3a0db7803a8730,39,46),(0xe230acdba12719fd21,39,51),(0x1c3d59431d650fdfcf,39,52),(0xba169f960271f37ff6,40,51),(0x847b3cb7de8a368a6,42,46),(0xad9304460a09068a283,43,43),(0x23b8976e2f5ab12a167,43,45),(0x15f7db22b502d7d1e8a5,44,51),(0x1daab301572730c2125,45,55),(0x50c687b2b2de7c93585,46,47),(0x3bf93af9ac15ac19a78,46,54),(0x8ee72a52640e316b396,46,56),(0x91a8e4511e0205c23bd,49,51),(0x3d48a6a701196cf548d,51,51),(0x15f7db22b502d7d1e8a5,51,53),(0x96f4896201bd92a9cf9,52,54),(0x5d8f66c36cbbd98f8ea,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x118708e437e4b6ed794,![0,0,0,3,-1,-1,4,-2,0,-2,4,2,-2]),(0xb834d66009cbdd7dec,![1,0,-4,0,2,-2,-2,4,1,0,0,1,0]),(0x165f7f4846900dd90,![9,24,40,4,8,-1,-16,-38,3,-5,-17,-10,-5]),(0x21f20ee7bc7abb940,![33,21,-11,-7,-9,33,11,18,-6,-39,10,-40,-39])]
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
theorem conclusion : AffineWireTree.Solves t696 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N696

namespace W113Vega13.C00.N698
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t698
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t698.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x5e51432f737256e912e6,0x1000100121100,[.raw 2 0x1fdf75f 14 0x12c02013801340133013101300a]⟩,⟨2,0x3c305e8480432c560d44,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x1cf3c7e31f99cb32e048,0x1001101110200,[.raw 2 0x1f5d5ff 10 0x12f0209020606013802]⟩,⟨2,0x42cc28d1c733fa3599a0,0x110010001211,[.raw 2 0x35f7f75 10 0x13802012f0209020606]⟩,⟨2,0x3749788b18e882394f1a,0x100100111200,[.raw 2 0x37df57f 12 0x12b0201370133012d020608]⟩,⟨2,0x12b634fa2fb676b23dd4,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020704]⟩,⟨2,0x528fa3b14167124c0062,0x1002010100110,[.raw 2 0x1ff77d7 10 0x1370201330130012d06]⟩,⟨2,0xf93285e293fd4478f54,0x1001010100120,[.raw 2 0x1f777df 12 0x13702013801330130022408]⟩,⟨2,0x19c767ab2436607dc8e2,0x110121000110,[.raw 2 0x35ddfd7 8 0x134020131020304]⟩,⟨2,0xa414581751f03928ac,0x1000210100110,[.raw 2 0x1ff77d7 10 0x1360201330130012d06]⟩,⟨2,0x4d896fd20c19ca6dd2c,0x1000110120100,[.raw 2 0x1fd77df 14 0x1340131012c0601380133013006]⟩,⟨2,0xa6da3b64220e0e1ab80,0x110101011021,[.raw 2 0x35ddd7d 12 0x13801330130022408013702]⟩,⟨2,0x5f38decabd3220662a,0x110101011201,[.raw 2 0x35ddd7d 12 0x133012d012b020608013702]⟩,⟨2,0x2b5d1aa7d78c5bc1997c,0x110101021110,[.raw 2 0x35ddf57 14 0x138013401330130012c0a013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t698.length) := [(0x14559c637c8dbf960446,2,39),(0x5266aa6f56adae9ae734,3,24),(0x11fd24994901f2815f1a,3,38),(0x17890b779b73877ee618,3,40),(0x4cd25ce4cf1dbc0e6ac8,6,39),(0x8011a6ccf27b6add544,6,40),(0x2bd9c8b24427ffc8c88c,13,18),(0xccb20cbeb685b562a070,13,51),(0x8c04324f57bc66ec0888,13,53),(0x1f52585d443a1e1575e8,14,39),(0x1532af8c0ebb6c234d1c,14,44),(0x15b468d27159789e553e8,14,56),(0x1b6111160489952ccc40,15,51),(0x734fe67031c7424d70d8,16,51),(0x102b86d0eb85af2c8f34c,16,56),(0x1d83a54323281af441710,17,47),(0x5f32891526a8f6a91ab4,17,51),(0x1d104e4c30f87c9d7ec6,17,53),(0x277e3b4f82bce7de0628,18,47),(0x28a3d847253da095d7da,18,51),(0x149d3ce5559962d2cb9ec,18,56),(0x4f8a3cf11cadd6257bac,19,51),(0x1420f3bb5652d383e676,20,46),(0x353ca6aba7e1903241d6,22,46),(0x16300e134f82a1da2160,22,55),(0x18da361184a189990c98,22,56),(0x281ce07f9584ef777b0,23,40),(0x8df3a8cd7d31c0e89f74,23,49),(0x467ddf672e8c3b67de72,23,53),(0x3b01d46810c5fe6e32c,24,25),(0xd3f7c55bd24c41643f50,24,35),(0x7e810e78af86cfc795e,24,39),(0x2c5f437cf13f115fac2,24,40),(0x2f8ff18e70f443bd476,25,40),(0x8cb0f3753a8095ba9f72,25,47),(0x652e4b42075afb73e64,25,49),(0x6339514e4a83181789a6,25,51),(0x7856ec6b82a88e04f642,25,52),(0x23be21daabe491506de48,27,36),(0xf7568918656456479c,27,39),(0x3a7af448daa08728907a,28,53),(0x839ff923fa2d6518858,29,30),(0x1161908708f03c087324,29,35),(0x1e6df60c561f70badb22,29,53),(0x8efbc94c76eb33afcfe,30,51),(0x197d41566136035b1ad64,32,36),(0x45952a034a2b46bd94,32,39),(0xe32bc7bdab62af74f28c,32,51),(0x1f5656bbd4bcf9850094,32,54),(0x4e00c82ca735267ad78,33,47),(0x9773d45c7596e3e2ff5a,33,53),(0x2a491291067fe75b4f80,35,38),(0x980ae14b14f5255aacc2,35,45),(0xf5d2571602a21d50ecc0,35,47),(0x43acf5ec041a7da111e8,36,38),(0x1a67c3043237b53245dae,36,52),(0x8cbd21ef89c96df5417,38,50),(0x1764cb217e2c3a69816d,38,53),(0x1ed7114d34c4d79311bd,39,46),(0x17f9b7530aeeb48d1ac,39,47),(0x24ac830410523d368dd0,39,48),(0x2f2653c7e144d9715a5,40,46),(0x467483b9cbd9acf344a,40,48),(0x4908fd586096275eb94,40,49),(0xd126519c11339c6a30d,40,51),(0xeb04accc041bdf9f5c78,44,44),(0x36399a693e8db6a3e38c,44,47),(0xa4464580b53fda3af153,44,55),(0x2098059558378a84fc56b,44,56),(0xdf1a78f11c4edf1cb32c,45,46),(0x4705b3a93ab0cd92acae,46,46),(0xccf1c9b09f6115b2dbef,46,54),(0x24f3ab75445534e8f2ea,46,55),(0x129e8cef2bad4eb9326be,47,55),(0x2095a9453ba07cc020ed7,47,56),(0xd359125854d213174536,48,53),(0xd93970c87d2c7c3e7f16,50,52),(0x923e845a5d4ddd5dae89,55,55)]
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
theorem conclusion : AffineWireTree.Solves t698 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N698

namespace W113Vega13.C00.N700
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t700
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t700.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3e1ff499362c165f2c7158,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x664e1983924af8db6ba42e,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x13802012d020104]⟩,⟨2,0xa2c9b20a45410dbd6311c,0x1001010100210,[.raw 2 0x1f777f7 12 0x137020133012d012b020608]⟩,⟨2,0x3e35092da664db2486434,0x1001010200110,[.raw 2 0x1f77fd7 14 0x1370201330130012d022402230a]⟩,⟨2,0x47a48dc931b5c3cb0f7058,0x1002010100110,[.raw 2 0x1ff77d7 10 0x1370201330130012d06]⟩,⟨2,0x21cecfb36213bf754430b8,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020704]⟩,⟨2,0x189aa1fd37450df015ded0,0x100100111200,[.raw 2 0x37df57f 12 0x12b0201370133012d020608]⟩,⟨2,0x25b58e5182abc22433cd2,0x1000210100110,[.raw 2 0x1ff77d7 10 0x1360201330130012d06]⟩,⟨2,0xbef0fe7de75fbf7fd7200,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,0x7c8e2a3a41bdab1d8d298,0x110101211001,[.raw 2 0x35ddd7d 14 0x1330130012d022402230a013702]⟩,⟨2,0x3273f969e50b7ffbf29ac,0x110101021110,[.raw 2 0x35ddf57 12 0x1340133012b020308013102]⟩,⟨2,0x123df03f568e40abfb4a64,0x110101011201,[.raw 2 0x35ddd7d 12 0x133012d012b020608013702]⟩,⟨2,0x2ffa4639f7c7e76212da0,0x102110101100,[.raw 2 0x37d775f 10 0x1370130012d06013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t700.length) := [(0x3b81302e871d20a774dec0,13,18),(0xc8bcd6022a7294211eb94,13,25),(0x4fb8e4bd7428063603fd8,13,31),(0x73f27f16f7e4187a817c0,14,14),(0x1b1cdd279a0bf000bb5260,14,18),(0x4ba2a5e012d059386de334,14,47),(0x5798f2e0bec90917fd734,16,16),(0x2b80736156f09c33c0ebc,16,29),(0x9d76afde96faa8dff587de,16,45),(0x3c0d334ae414b24bc6bce6,16,47),(0x7de9c7d2ec5dc9cd716cd4,16,51),(0x9f18af389e76d355fadb0,16,52),(0x998317e46a5083bd064cb6,16,53),(0x61cbf70ea0fff56e25654c,16,57),(0x10b3f60de455e5bfc82e66,17,47),(0x55901d00d40c33c632af68,17,53),(0xa8d5092a0c6d4e91f255c,18,29),(0x1f6a5d7b082a72e70481cc,18,45),(0x123a60cd5df81024911680,18,47),(0xa059212d658428866fcd0,18,52),(0x1d78c1fd927e680ed3d8b2,18,57),(0x3129185e9aa39c523f0482,19,45),(0xc1f33ae9b6d47f3eb6ff76,19,51),(0x5a429be55c5655c8d3a862,19,52),(0x817d5f460819a8f6372b06,19,53),(0x9ff8029872aee9bc865f7e,19,57),(0x7c9e2722d48d0db7c958e8,20,35),(0x29d5c6db7fff9aac388462,21,53),(0x50fe93944b30fece89e962,22,47),(0x364b58dda1a657db4658c4,22,51),(0x2a2187750158acfd47662e,22,57),(0x93a97ffa130bcf0260882e,23,53),(0x55921248e1920d25b22c24,23,56),(0x8c9c8dae5ceace1e93050,24,25),(0xb1c7329c13b55b8fafcd04,24,35),(0x2a1f6488a67f1f44adbbe,24,54),(0xb0253240f38e103823c7b6,25,45),(0x97ea5100843fb914b8b496,25,51),(0x35f41590c417ddf4413998,25,52),(0x2507fcb6cafcfde2375edc,25,53),(0x497d04f15b0d51caf55686,25,55),(0x1945e5f23202a3ac3aa4b0,26,47),(0x73b5560153e77a53fccf40,26,57),(0xd51b505fc6af75aa8093f0,27,36),(0x496f13ed152d4effcd7b8,28,51),(0x2d5c6c99c7eebf6b952ec,29,31),(0x45002a16b2561bcbfea5a4,29,35),(0x24e325b51e5a97d3f6d620,29,36),(0xb303192c6d6426405ec458,30,45),(0x1c089d954d8d8cf689f0fc,31,31),(0xfb6d6211606d44a1cdf380,31,36),(0x58d9dd5a202e499dd3e2c2,31,52),(0x2bf9a2be9f02035eccf680,33,53),(0xfc4eed60f576a31432e2,35,38),(0x1e926676bfcb442a7880764,35,45),(0x19355611f4a42166c105da,35,46),(0xea14d5e2346b5813fb7864,35,52),(0x6011b17c4da1705e0997c,38,55),(0x83aa53afcb7ba6c209f5,39,39),(0x64fb8b627d03b9e34a80,39,49),(0xe3e38c61974f578568c76,39,51),(0x22c74a12847dc67a5f585,39,52),(0x2ad4f889f5f48951dacb8,39,53),(0xebe826d62872b179d0335,39,55),(0x93b2269a31b15d885c24a,39,56),(0x4888dac84654c15b02f5,40,40),(0xad1d121fd0c035e997e9e,40,45),(0xab9802784d6c067d1d26c,40,46),(0xecef84c80e8872bcef674,40,51),(0x5217cae79760a15083459,40,56),(0xd0b516aed35d70af4b0e5,41,51),(0x93cc888080db371791357,41,53),(0xa9fef7648905251abc5c5,41,57),(0xa50141f463420327b8167,42,55),(0x76fc4f4331d857059947bc,43,47),(0x7020b56eb83cee5b4ac3e9,44,47),(0xaabe3720e41bf6e44d98f,45,54),(0xc9c275688caaedadacbe48,47,47),(0x2e6c0990e7d815eb42fc11,51,53)]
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
theorem conclusion : AffineWireTree.Solves t700 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N700

namespace W113Vega13.C00.N702
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t702
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t702.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x9e9676904c65ba6c72,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020704]⟩,⟨2,0x136a83a56aeda9c5f1e,0x100100111200,[.raw 2 0x37df57f 12 0x12b0201370133012d020608]⟩,⟨2,0x2babadbaeafb8c6d65c,0x100111200,[.raw 2 0x3fdf57f 22 0x13a02012a01290128012701261421141a460e01af11]⟩,⟨2,0x2029c707cada6532c94,0x1001010210001,[.raw 2 0x1f77dfd 21 0x13102053a0f390a2c01270a2428230821041e2311]⟩,⟨2,0x6063306bbdb31992056,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x13802012d020104]⟩,⟨2,0xcfb9463414ff5b3156,0x100121100,[.raw 2 0x3fdf75f 22 0x13a0202290128012701261421141a0a0e3c0d01af11]⟩,⟨2,0x468f0121c1e828e601c,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x20dc6c29e95d3022b8c,0x200111100,[.raw 2 0x3fff55f 33 0x13a02643901af3632334b32642d032807271e1f1e1d141714121e0e5a0d02de1b]⟩,⟨2,0x11b1772a00a1958ff2a,0x101200111000,[.raw 2 0x377f57f 12 0x1350201360133012d020608]⟩,⟨2,0x24d7f5d272707b520da,0x1002010100110,[.raw 2 0x1ff77d7 10 0x1370201330130012d06]⟩,⟨2,0xd46f7aa88121f3be70,0x1001010200110,[.raw 2 0x1f77fd7 19 0x13702053a053901281e2428230821041c230f]⟩,⟨2,0x7d5201d7b49f663012,0x1000210100110,[.raw 2 0x1ff77d7 10 0x1360201330130012d06]⟩,⟨2,0x17585847ddc475a630c,0x102110101100,[.raw 2 0x37d775f 10 0x1370130012d06013302]⟩,⟨2,0x1bac24f2f5bec4969e4,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,0xcd25a64ca688aa43b6,0x110101020110,[.raw 2 0x35ddfd7 12 0x1340133012b060131020304]⟩,⟨2,0xa5abd02f679b5fbae6,0x112101011001,[.raw 2 0x35ddd7d 10 0x1330130012d06013702]⟩,⟨2,0x13b831aad601cdb1f06,0x110101011201,[.raw 2 0x35ddd7d 23 0xa3a05330a2d022102200212020e020d0a060f13013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t702.length) := [(0x303b81345d84919d406,3,38),(0x7b7904e0ea26573f92,3,41),(0xaa5c40f5f1acfbba7c,6,39),(0x1d7af28e5079db71034,9,39),(0x20250c256d2a9b82718,13,16),(0x724c1be006bbfa145b0,13,18),(0x189de39af4bb4f673d04,13,35),(0x5a8eb6ec22b867834e,13,40),(0x20dd395b2b28f6a0f00,13,50),(0x3dd5338ea101a3b774e,13,54),(0x5e5a5180a2ee2868ca6,13,57),(0x744c44f833a62a01ca,14,39),(0x60feb52496f572d9034,14,47),(0x1068242dcccb1ff074a,15,53),(0x387cc3ce9dccc7c73fc,16,16),(0x6b10baa185737361596,16,58),(0x1dfabd764db1bba567a,17,44),(0x42d8b18b8dacfe47ea0,17,47),(0x5cd1ecf0e0a278c46a0,17,53),(0x8d37e9848a7ff3721f6,18,45),(0x403ee40f0483eb1a730,18,51),(0x20bf6330c96d0d55340,18,53),(0x4c09a6a41273026e992,18,58),(0x1073867cb98812333594,20,35),(0x30ff755e4358fcb51ac,20,58),(0x425273f03c1d27e8c96,22,47),(0x114c081861c169aee98,22,51),(0x204b0b6f821660c2f36,22,55),(0x11eeb4909836f3b68f2,23,53),(0xd7bf7d9fcadd71c1344,24,35),(0x1dcc8a32e68fc7560ce,24,47),(0x9a8827a908e048d5f00,24,49),(0x43dfd5ce7f238c482a,24,54),(0x29d654a8117eb61cbb8,25,51),(0x66e9399ec945d11aabe,25,53),(0x2810abe4d46725b12a4,26,44),(0xb016465fa3d574bc2a,26,47),(0x431c0250cf0a5ae8fb8,27,36),(0x1a71ffe218bd25fcc6,27,39),(0x9e7379091e605155244,28,58),(0x342fedd6fb2cf93cbf0,29,35),(0x485933ca1359eb97cb4,29,36),(0x52d8755471b751277d0,30,45),(0x2bd9d9fdfacb6a4a69c,31,31),(0x16668c4683dbce296940,31,36),(0x504d32044fc5cc2ff48,31,45),(0x605e9239f0e253e4a,32,53),(0x95dad2ce64f5fb0fcae,33,53),(0x10b9b5096db200755aa,35,38),(0x268770891f5cd9050256,35,45),(0x2965e3c48c5990cbe0a,36,38),(0x2253a3764120c1c06,38,39),(0x14ce9c7c4f33c70dc14,38,57),(0x33636452d533f6510,39,39),(0x434ebfd518acde4f1,39,40),(0xa7f7444ca49080a489,39,48),(0x8c53d9b15db76a85f8,39,55),(0xe029876b50d6720717,39,56),(0x5906677f259437263e,39,57),(0x8c198de3d5db02dae6,39,58),(0x98ec57a66b873c01a,40,40),(0x112c257a7f11e889e85,40,45),(0x1826fb3ec7016c43ad2,40,51),(0xb3aec923dd9e650ed9,40,53),(0x105fcfa442a73798c5b,40,55),(0x480fa82d3fa1f2c877,40,56),(0xd6384410f31b5f67a3,40,58),(0x155a9fc1bec2da49499,41,51),(0x16a3bc642dbb23a17e8,41,58),(0x314954e01bf7107eb8,42,45),(0xf1b1a39e292e5cfc7f8,44,44),(0xc4a47a359b07125b92d,44,53),(0x88504fddbf925218c7c,47,47),(0x5f442d16c1d732ea2e2,51,51),(0x2c613e749e38bf7f36a,52,57)]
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
theorem conclusion : AffineWireTree.Solves t702 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N702

namespace W113Vega13.C00.N703
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t703
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t703.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2da0f48fba5cf0,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020704]⟩,⟨2,0xce7b805fadca8,0x100100111200,[.raw 2 0x37df57f 12 0x12b0201370133012d020608]⟩,⟨2,0x562b5a5859e780,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013a02]⟩,⟨2,0x20d63065ff062c,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x244de55e6e7f34,0x1001010211001,[.raw 2 0x1f77d7d 14 0x13102030401390134012c022308]⟩,⟨2,0x3ea418d9f81630,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x13802012d020104]⟩,⟨2,0xfec90b3422a8,0x1211011000011,[.raw 2 0x1d75ff5 6 0x13a02012b02]⟩,⟨2,0xda6639f609454,0x1002010100110,[.raw 2 0x1ff77d7 10 0x1370201330130012d06]⟩,⟨2,0x1b023b53ea3dcc,0x1001010200110,[.raw 2 0x1f77fd7 14 0x1370201330130012d022402230a]⟩,⟨2,0xaf38fc9b05cf0,0x1001010100210,[.raw 2 0x1f777f7 12 0x137020133012d012b020608]⟩,⟨2,0x8f26d4d62a68c,0x110101011201,[.raw 2 0x35ddd7d 12 0x133012d012b020608013702]⟩,⟨2,0xe952dc7499d6c,0x110101020110,[.raw 2 0x35ddfd7 12 0x1340133012b060131020304]⟩,⟨2,0x113532207bb07c,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,0xae36463155044,0x112101011001,[.raw 2 0x35ddd7d 10 0x1330130012d06013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t703.length) := [(0xe2c2e7e4c9bae0,3,13),(0xc31d92d094eb2c,3,15),(0x18a6461217200c,3,17),(0x438edc148b2d5c,3,24),(0xd04caaa65ea74,3,29),(0x77c1606c47c9c,3,38),(0x618cad95bb0ae,3,39),(0x18b6c2e7ee1a46,3,41),(0x53ea263336938,3,47),(0x1111051d8bbe026,3,55),(0x3e8f372f6151c8,6,45),(0x12abedd0cfe9132,12,51),(0x63a8728504e80,13,18),(0x19425657f022a70,13,35),(0x12f8a0d5c223840,13,36),(0x45b0df06203330,13,53),(0x100e57b44c65d8,13,57),(0x82b5971c78c030,13,58),(0x5f0fb345ac885e,14,44),(0xac0f1357771052,14,47),(0x64922d813d53b0,14,53),(0x5e05ee59e439b8,14,58),(0x3678d7a99a5698,16,43),(0x1f123cdddf3ae0,16,51),(0xdc103e31a57b0,22,46),(0xcbc8e70557d6a0,24,35),(0x1a6fb4bc3587ca0,24,36),(0x1cddc8b276f88,24,39),(0x780f35d853fe8,24,40),(0x7921844cd2ea40,24,44),(0x5d7b24f17b6d00,24,53),(0xd7bd454c3b24d8,24,57),(0x174293c84fe6a0,25,36),(0x45944c3ee9ef8,25,51),(0x2e25d9679b09f8,25,53),(0x54b8a930fcda28,31,45),(0xb146883c2bd88,32,39),(0x507794df368f30,32,53),(0xa6ab1be115d458,32,57),(0x50d1bf5c44d1b0,33,36),(0x5f5d30a5dbc08,35,38),(0x4b785095070c368,35,45),(0x21566a05fce6148,35,46),(0x6646f74934a420,35,47),(0x2639c5b655ea408,35,51),(0xd96af40333a8b0,35,55),(0x222ece6ecb9fbd8,36,43),(0x378b0fc927c8dd0,36,46),(0xce896267dd45b0,36,52),(0xd23a80954d8aa,39,55),(0x3236e0f9d825a,40,49),(0xb064dfa3b5aac,40,51),(0x1bca5f099694f68,43,44),(0x13d8dca66358660,43,53),(0xd83406bfa31d8,43,58),(0x28b8c876cd4400,44,55),(0x8e64c8f5bcff50,45,45),(0x8717fe76894068,45,47),(0x13244748b1643c,45,56),(0xb976bc1bdd0c4,46,46),(0x5000071ccb9aa8,46,49),(0x4abcf76a95991c,46,50),(0x81b82428418698,46,54),(0x89f2db8eda9e2c,46,56),(0x59a0cdc6490758,47,49),(0xd50487c6e7c15b,47,51),(0x56c07df215831c,49,49),(0xdb876a835ee880,49,53),(0xca4e42800c66e8,49,56),(0xdca916263b8f54,51,51),(0x24830d605f0c1b0,51,53),(0x6acb59edee767c,51,54),(0x75e8a6874c468b,51,58),(0x113b09d4a651150,52,57),(0x1c1723be041264c,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t703 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N703

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve703 : AffineWireTree.Solves t703 goal := N703.conclusion
theorem solve702 : AffineWireTree.Solves t702 goal := N702.conclusion
theorem solve701 : AffineWireTree.Solves t701 goal := AffineWireTree.combine t701 l701 goal solve702 solve703
theorem solve700 : AffineWireTree.Solves t700 goal := N700.conclusion
theorem solve699 : AffineWireTree.Solves t699 goal := AffineWireTree.combine t699 l699 goal solve700 solve701
theorem solve698 : AffineWireTree.Solves t698 goal := N698.conclusion
theorem solve697 : AffineWireTree.Solves t697 goal := AffineWireTree.combine t697 l697 goal solve698 solve699
theorem solve696 : AffineWireTree.Solves t696 goal := N696.conclusion
theorem solve695 : AffineWireTree.Solves t695 goal := N695.conclusion
theorem solve694 : AffineWireTree.Solves t694 goal := N694.conclusion
theorem solve693 : AffineWireTree.Solves t693 goal := AffineWireTree.combine t693 l693 goal solve694 solve695
theorem solve692 : AffineWireTree.Solves t692 goal := N692.conclusion
theorem solve691 : AffineWireTree.Solves t691 goal := N691.conclusion
theorem solve690 : AffineWireTree.Solves t690 goal := AffineWireTree.combine t690 l690 goal solve691 solve692
theorem solve689 : AffineWireTree.Solves t689 goal := N689.conclusion
theorem solve688 : AffineWireTree.Solves t688 goal := AffineWireTree.combine t688 l688 goal solve689 solve690
theorem solve687 : AffineWireTree.Solves t687 goal := N687.conclusion
theorem solve686 : AffineWireTree.Solves t686 goal := N686.conclusion
theorem solve685 : AffineWireTree.Solves t685 goal := AffineWireTree.combine t685 l685 goal solve686 solve687
theorem solve684 : AffineWireTree.Solves t684 goal := AffineWireTree.combine t684 l684 goal solve685 solve688
theorem solve683 : AffineWireTree.Solves t683 goal := AffineWireTree.combine t683 l683 goal solve684 solve693
theorem solve682 : AffineWireTree.Solves t682 goal := N682.conclusion
theorem solve681 : AffineWireTree.Solves t681 goal := N681.conclusion
theorem solve680 : AffineWireTree.Solves t680 goal := AffineWireTree.combine t680 l680 goal solve681 solve682
theorem solve679 : AffineWireTree.Solves t679 goal := AffineWireTree.combine t679 l679 goal solve680 solve683
theorem solve678 : AffineWireTree.Solves t678 goal := AffineWireTree.combine t678 l678 goal solve679 solve696
theorem solve677 : AffineWireTree.Solves t677 goal := AffineWireTree.combine t677 l677 goal solve678 solve697
theorem solve676 : AffineWireTree.Solves t676 goal := N676.conclusion
theorem solve675 : AffineWireTree.Solves t675 goal := N675.conclusion
theorem solve674 : AffineWireTree.Solves t674 goal := N674.conclusion
theorem solve673 : AffineWireTree.Solves t673 goal := AffineWireTree.combine t673 l673 goal solve674 solve675
theorem solve672 : AffineWireTree.Solves t672 goal := N672.conclusion
theorem solve671 : AffineWireTree.Solves t671 goal := AffineWireTree.combine t671 l671 goal solve672 solve673
theorem solve670 : AffineWireTree.Solves t670 goal := N670.conclusion
theorem solve669 : AffineWireTree.Solves t669 goal := AffineWireTree.combine t669 l669 goal solve670 solve671
theorem solve668 : AffineWireTree.Solves t668 goal := N668.conclusion
theorem solve667 : AffineWireTree.Solves t667 goal := N667.conclusion
theorem solve666 : AffineWireTree.Solves t666 goal := AffineWireTree.combine t666 l666 goal solve667 solve668
theorem solve665 : AffineWireTree.Solves t665 goal := AffineWireTree.combine t665 l665 goal solve666 solve669
theorem solve664 : AffineWireTree.Solves t664 goal := AffineWireTree.combine t664 l664 goal solve665 solve676
theorem solve663 : AffineWireTree.Solves t663 goal := AffineWireTree.combine t663 l663 goal solve664 solve677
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
    have v485 : Valid t485 x := by
      refine push_valid 38 t484 ⟨l484, false⟩ x v484 ?_
      change 0 ≤ evalLinear l484 x
      rw [e484]
      exact hpos 5715 (by decide)
    have e485 : evalLinear l485 x = signedMass w 4665 := eval_mask w 4665 l485 (by decide +kernel)
    have v505 : Valid t505 x := by
      refine push_valid 38 t485 ⟨negLinear l485, true⟩ x v485 ?_
      change 0 < evalLinear (negLinear l485) x
      rw [evalLinear_neg, e485]
      exact neg_pos.mpr (hneg 4665 (by decide))
    have e505 : evalLinear l505 x = signedMass w 5319 := eval_mask w 5319 l505 (by decide +kernel)
    have v663 : Valid t663 x := by
      refine push_valid 38 t505 ⟨negLinear l505, true⟩ x v505 ?_
      change 0 < evalLinear (negLinear l505) x
      rw [evalLinear_neg, e505]
      exact neg_pos.mpr (hneg 5319 (by decide))
    exact solve663 x (fun j => hw.nonneg _) (weights_mass w hw) v663
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := W113Vega13.PhysicalCase.solution
