import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
def t894 := AffineClosure.negative t704 l704
def l894 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t992 := AffineClosure.negative t894 l894
def l992 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,1,-1,-1]
def t993 := AffineClosure.positive t992 l992
def l993 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t994 := AffineClosure.positive t993 l993
def l994 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t995 := AffineClosure.positive t994 l994
def l995 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t996 := AffineClosure.positive t995 l995
def t997 := AffineClosure.negative t995 l995
def l997 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t998 := AffineClosure.positive t997 l997
def t999 := AffineClosure.negative t997 l997
def t1000 := AffineClosure.negative t994 l994
def l1000 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,1]
def t1001 := AffineClosure.positive t1000 l1000
def l1001 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t1002 := AffineClosure.positive t1001 l1001
def l1002 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1003 := AffineClosure.positive t1002 l1002
def t1004 := AffineClosure.negative t1002 l1002
def t1005 := AffineClosure.negative t1001 l1001
def t1006 := AffineClosure.negative t1000 l1000
def l1006 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t1007 := AffineClosure.positive t1006 l1006
def l1007 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,-1]
def t1008 := AffineClosure.positive t1007 l1007
def l1008 : Linear 13 := ![1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t1009 := AffineClosure.positive t1008 l1008
def t1010 := AffineClosure.negative t1008 l1008
def t1011 := AffineClosure.negative t1007 l1007
def l1011 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1012 := AffineClosure.positive t1011 l1011
def t1013 := AffineClosure.negative t1011 l1011
def t1014 := AffineClosure.negative t1006 l1006
def l1014 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1015 := AffineClosure.positive t1014 l1014
def t1016 := AffineClosure.negative t1014 l1014
def t1017 := AffineClosure.negative t993 l993
def l1017 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,1,-1,-1,-1]
def t1018 := AffineClosure.positive t1017 l1017
def l1018 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t1019 := AffineClosure.positive t1018 l1018
def l1019 : Linear 13 := ![1,1,-1,1,1,-1,-1,1,-1,-1,1,1,1]
def t1020 := AffineClosure.positive t1019 l1019
def t1021 := AffineClosure.negative t1019 l1019
def t1022 := AffineClosure.negative t1018 l1018
def l1022 : Linear 13 := ![-1,-1,-1,-1,-1,1,-1,1,1,1,1,-1,1]
def t1023 := AffineClosure.positive t1022 l1022
def t1024 := AffineClosure.negative t1022 l1022
def t1025 := AffineClosure.negative t1017 l1017
def t1026 := AffineClosure.negative t992 l992
def l1026 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,-1]
def t1027 := AffineClosure.positive t1026 l1026
def l1027 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,-1,-1,1]
def t1028 := AffineClosure.positive t1027 l1027
def l1028 : Linear 13 := ![1,-1,1,-1,1,-1,-1,-1,1,-1,-1,1,-1]
def t1029 := AffineClosure.positive t1028 l1028
def t1030 := AffineClosure.negative t1028 l1028
def t1031 := AffineClosure.negative t1027 l1027
def l1031 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1032 := AffineClosure.positive t1031 l1031
def l1032 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1033 := AffineClosure.positive t1032 l1032
def t1034 := AffineClosure.negative t1032 l1032
def t1035 := AffineClosure.negative t1031 l1031
def t1036 := AffineClosure.negative t1026 l1026
def l1036 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,1,1,1,-1,-1,-1]
def t1037 := AffineClosure.positive t1036 l1036
def l1037 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t1038 := AffineClosure.positive t1037 l1037
def t1039 := AffineClosure.negative t1037 l1037
def l1039 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1040 := AffineClosure.positive t1039 l1039
def t1041 := AffineClosure.negative t1039 l1039
def t1042 := AffineClosure.negative t1036 l1036
def l1042 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1043 := AffineClosure.positive t1042 l1042
def l1043 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1044 := AffineClosure.positive t1043 l1043
def t1045 := AffineClosure.negative t1043 l1043
def t1046 := AffineClosure.negative t1042 l1042
end W113Vega13.C00

namespace W113Vega13.C00.N996
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t996
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t996.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xb4e7398995ee15341e,0x1000120101100,[.raw 2 0x1fdf75f 25 0x13902143605340f33052b0a23041d021c0216020e0a0d2315]⟩,⟨2,0x13f5e67731f93417716,0x1000210101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0x11ed47acf20c93d7fc,0x102101111000,[.raw 2 0x37dd57f 6 0x13002013702]⟩,⟨2,0xebfe957d03132e8222,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13902012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0x45d2d718df4e6bde34,0x100111200,[.raw 2 0x3fdf57f 22 0x13802022a0128012701261421141a3c0e0a0d01af11]⟩,⟨2,0x440520c100b545c1cc,0x100101111200,[.raw 2 0x37dd57f 19 0x53805340533042002190212020e0f0f013702]⟩,⟨2,0x3445927aafffb8b4d4,0x101101211000,[.raw 2 0x375dd7f 10 0x1300201370224022306]⟩,⟨2,0x697d2b1bc6d530d8,0x1100100120100,[.raw 2 0x17df7df 10 0x12f020b040136020304]⟩,⟨2,0xa3ca7a9a807bfbfa02,0x1001010120001,[.raw 2 0x1f777fd 8 0x131020134020a04]⟩,⟨2,0x55280a308b27a0c35e,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1370224022306013002]⟩,⟨2,0x50d94efe03117e0b36,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13702013002]⟩,⟨2,0x104ac3331b4dd57c60c,0x200111100,[.raw 2 0x3fff55f 17 0x138020f390a23061d020e020d0a03050d]⟩,⟨2,0x7d2e6b34ae0e5c230,0x111001210011,[.raw 2 0x357ddf5 27 0x12a02b62314200a1e481d0a1c141a0a160a13140d01cd15013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t996.length) := [(0x2b751f48fce4434b348,3,26),(0xe0e9b4d10d1cdf4560,3,38),(0xce5da1507db355a06,3,40),(0xc5817ae22eeddf6806,3,41),(0x133ec69b1a4c90514,3,42),(0x12e9197cd5c7fe429e,6,42),(0x287192942622536afc,13,13),(0x4b45dae29d00ca30a0,13,14),(0x46ae680838a521eae84,13,35),(0x56b441dd806533b3cc,14,14),(0x2e7327ad6523509a10,14,39),(0x124408370286a50036,14,40),(0xc474890a89a4cbb448,16,22),(0xd2fa56378daa61b0,16,31),(0x3c094aef1a899a3abc,16,33),(0xb0829a19c18f0729a6,16,52),(0x20f71d78ae229f438,17,57),(0x2c3bec759263a0a5cc,18,18),(0xc7320e1a151d17508,18,23),(0x4315e373e00232b6c0,18,26),(0x40fac379b740b804b4,18,31),(0x9da661b0fb9c7a888,18,39),(0x215982321b6c7189be8,18,52),(0x32ce96e8f27ed4cc30,20,35),(0x15f123e199ab9472b9c,20,56),(0xd461b37d8df7bd6b8,21,21),(0x7830f25bf5c13cee08,21,29),(0x20f71d78ae229f438,21,47),(0xc97650f178f816c8b4,22,22),(0x18d73881e759543b1c,22,25),(0x1bf297d741bc2fab40,22,26),(0x6da2512e9f94ff9b64,22,31),(0xa6237e28af1bdf1098,22,33),(0xba28272497d03853b0,23,35),(0x212f440b9e2eb598cc,23,51),(0x7c33e5c65f34a7ce6c,23,56),(0x3c951347a7d72b870b0,24,35),(0x3c27a76cdb37a2b34c,25,26),(0x58f0d74ac4a0e5c4c,25,38),(0x9c6ba1027d75a6f42,25,39),(0x125e5b9421e99294a54,28,29),(0xaf9403a0ab3205a602,28,57),(0x19f124a4acb6e28b30c,29,29),(0xb4e62403d6c361503c,29,32),(0x41ae4d7d7c4f9c8e0,29,38),(0x1880242eb3b2997458,29,39),(0x56f2cfd23816ef5d6,29,42),(0xc16ecc32547b3d1c2,29,46),(0x2daf21ea7cee7938ac2,29,56),(0x245fe5c9106e54c8b8,30,52),(0x14bed70424dd175ee8,31,31),(0x19f0d247b6fe46097c,31,32),(0x6cbb800b25cdc8066,32,39),(0x40da0db3497baf17b6,32,47),(0x3b6609ef1c544410be,32,56),(0x5cc09e064708a5cdc6,32,57),(0x792abc744c92d79c8c,33,33),(0x4c5bf7ffe4469c541e8,33,35),(0x9ca45fbd6b53d0a206,33,44),(0x8adc9da5e5416539da,35,38),(0x2623d08600d0c50938,35,39),(0xdc3c453df572f26be8,35,41),(0x469f015a9d83c90d5d,38,57),(0x1905bcfcfdc467100,39,42),(0x146897320e9c325848,39,43),(0x719a03a2937d4a2d2,39,48),(0x318b0545accd59034,39,51),(0x11a507b3ece3066e85,39,52),(0x55f64bbc4197d8f045,39,56),(0x1a07a65e260f67d3f0,40,49),(0x108260cb0b46558ae2,40,51),(0x12448378814c4c615,40,53),(0x5374f7a85d2dc9a11,40,57),(0xb5246c53eeaac5d54,41,53),(0x3a99af7ea0b1f71229,41,57),(0xad7da043dc81dd195,42,54),(0x332e56a5ba9aaba466,42,55),(0x355ea7314608ef95bf,42,56),(0x121093a96669ab2a28,42,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t996 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N996

namespace W113Vega13.C00.N998
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t998
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t998.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x1f50f3277a671482f20,0x1200110101100,[.raw 2 0x1fd775f 8 0x133020c04013902]⟩,⟨2,0x1789f3380b990e2515a,0x100100110200,[.raw 2 0x37df5ff 14 0x1390133012f0601370206020306]⟩,⟨2,0xcc63f8ec34a9f594c2,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020604]⟩,⟨2,0x8b89eef315257e42d0,0x1001101110200,[.raw 2 0x1f5d5ff 12 0x12f0209020606013a020304]⟩,⟨2,0x1361249025d8ffeb632,0x201101111000,[.raw 2 0x3f5d57f 8 0x13002013a020c04]⟩,⟨2,0x19b1be1c3089d052f8c,0x1201101111000,[.raw 2 0x1f5d57f 8 0x130020c04013a02]⟩,⟨2,0x118c26f8e39fe43ca12,0x210010000111,[.raw 2 0x3df7fd5 8 0x13a020130020c04]⟩,⟨2,0x1e7488fc646ac4de07a,0x110010000112,[.raw 2 0x35f7fd7 8 0x13a020132020604]⟩,⟨2,0x15b27a475a240b98b94,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13a020c04013002]⟩,⟨2,0x25157c50f14c3f484c,0x1000110100120,[.raw 2 0x1fd77df 10 0x1350224040139020304]⟩,⟨2,0x3429a3611e58f34cd48,0x1000110101120,[.raw 2 0x1fd775f 10 0x1350224020306013902]⟩,⟨2,0x1cd393812222c99bc0e,0x1110010000211,[.raw 2 0x15f7ff5 12 0x13a020c0401380209020606]⟩,⟨2,0x1ec394ff7fb441aaa8c,0x1100100120100,[.raw 2 0x17df7df 10 0x12f020b040136020304]⟩,⟨2,0x198e1d3386250660fc8,0x100211100,[.raw 2 0x3fdfd5f 36 0x1380201af3a01af39042a0b2907280d2703c2233c1f46193c163c12140e02de0c04f11b]⟩,⟨2,0x2adf1c34a707a0c7f16,0x100121100,[.raw 2 0x3fdf75f 22 0x1380202290128012701261421141a0a0e3c0d01af11]⟩,⟨2,0x3e252bf061a8c7bdb4,0x100120101100,[.raw 2 0x37df75f 8 0x133020136020c04]⟩,⟨2,0x1d07ce405f21b3e80c8,0x1001010100120,[.raw 2 0x1f777df 10 0x1350201390224020306]⟩,⟨2,0x18de9c433a224ee91f2,0x1001010101210,[.raw 2 0x1f77777 14 0x1350203040139012f012d020608]⟩,⟨2,0xfadc853949c53aef44,0x110101010021,[.raw 2 0x35dddfd 10 0x1390224040135020304]⟩,⟨2,0xae0f52d7da0a644110,0x110101010201,[.raw 2 0x35dddfd 14 0x139012f012d0206080135020304]⟩,⟨2,0x14a1a7fd5e7ade07806,0x1001010120001,[.raw 2 0x1f777fd 8 0x131020134020a04]⟩,⟨2,0x116eae9934a06f02bd2,0x110101021110,[.raw 2 0x35ddf57 8 0x134020a04013102]⟩,⟨2,0xcff3fc8a6b1e30f208,0x110121100,[.raw 2 0x3fd775f 10 0x1380207040139020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t998.length) := [(0x16ad6ff40118297460ac,3,16),(0x51b8314140d642e90a4,14,35),(0xf86cbfe2179871a744,14,39),(0x68948ed4c6734c0675c,14,58),(0x1f60dbb177014a7d1c0,16,31),(0x8cd47decd0caeed62e4,16,44),(0x32240645f95d3ad2090,16,55),(0xb3fb74d1414fa6d6fce,18,44),(0x21705ef3e7203b00344,20,25),(0x34b33ecbfcd6e4d7136,20,51),(0x73ff94922b4f4bad038,20,56),(0x1129ef3be2bb5aac5680,21,36),(0x70d771d060ef570140,21,39),(0x2e55bb140c52d7785e4,21,58),(0x21fecf9dff0fef48df0,22,22),(0x914525846737b665b28,22,36),(0x97d836bd07eaf8688,22,39),(0x9d57f8b744c6f69edc,22,40),(0xbac20e9704871e330,22,47),(0xcde2a83e24c32f3d1e,22,51),(0x125ffedd2627f0e665e,22,53),(0xab6ccc02ff72934c30,23,25),(0x1f6709871b782ea7f2,23,39),(0x66629842b9517ade7a,23,40),(0x2266b1bea2bc1ca9898,23,58),(0x1b50f2f916eb8a5f1e20,24,35),(0x6493f8d4df692926ca,24,39),(0x107e4f53eab0f4ac13a6,24,56),(0x2eca7556eb4f0132770,25,25),(0x471880eb06745b8ce0,25,29),(0x3b439d056469e32ed6,25,39),(0x753b10e5d2f43a21ae,25,40),(0x1efa552405fff74508,25,42),(0xa4f16d4f215d33a5afa,25,55),(0xa32b8345a2734cfdff8,26,36),(0x179c500b4d749982f22,27,56),(0xd2a2cfac8ba23acd28,28,39),(0xcec046ded92c4f6414,28,47),(0x4e58a592bc9a898b78,28,56),(0x3ffa465b204310514b0,29,29),(0x2f43cf908c700d7ea90,29,32),(0x2606156a536988572c,29,39),(0x1fc46d9c643b4f05e6,29,40),(0x48fc88d8e5fc7ca67f6,29,48),(0x12027bf4a1850d1a00,29,57),(0xa764db124451980f35c,30,36),(0x22d031c98b36ab709ee,30,47),(0xf158a87cf492b2705b8,30,56),(0x123cd704eab5770df36c,31,36),(0x1df9070e8aac528056,31,40),(0x8a38c466e951e0b2fc,31,47),(0x90aa01935ec618be75a,31,58),(0x14ec8d8ecfc79e45bf2,33,44),(0xe8dffd4cb04d64e734,35,38),(0x267c51c666b27827352,36,38),(0x601e11c8ec8672bc00,38,56),(0xacb619fd7d85b29b6,39,39),(0x44c8d94bf0d58412ed,39,48),(0xc7d8e310ee378b11e4,39,53),(0x4d673c1f79b2d4aa35,39,54),(0xe2c5320444d232a38e,39,55),(0x1186210b8e39ddd98,40,40),(0x16c6a46993138947a,40,42),(0x4e884140d3ec21e67f,40,45),(0x76d8e6e1265dce8c8b,40,51),(0x988d8860a2f58c79f2,40,54),(0x62e0890661166690be,41,56),(0x22fda4b3380fd2c0106,42,56),(0x7723e369e34ad091d52,55,58)]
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
theorem conclusion : AffineWireTree.Solves t998 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N998

namespace W113Vega13.C00.N999
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t999
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t999.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x17a5dce2385a219373aa,0x100100121100,[.raw 2 0x37df75f 8 0x12b020136020c04]⟩,⟨2,0x9c7ff8f38629d741e96c,0x1100100121100,[.raw 2 0x17df75f 8 0x12c020b04013602]⟩,⟨2,0x1534e789c1d51ba3fe216,0x1001201111000,[.raw 2 0x1f7d57f 12 0x13a0201390135012d022408]⟩,⟨2,0xcc0e37b69a55c8b7e81a,0x100111200,[.raw 2 0x3fdf57f 22 0x13802012a01290128012701261421141a460e01af11]⟩,⟨2,0x1c8382c63536e0c0f3b60,0x100121100,[.raw 2 0x3fdf75f 22 0x1380202290128012701261421141a0a0e3c0d01af11]⟩,⟨2,0xd883fec6e91c10cbb974,0x1002101111000,[.raw 2 0x1fdd57f 10 0x13a0201390135012d06]⟩,⟨2,0x115bd64ff6de7a9c1a34,0x1001101211000,[.raw 2 0x1f5dd7f 14 0x13a0201390135012d022402230a]⟩,⟨2,0x6602c82b03594e91ddfc,0x1001010200110,[.raw 2 0x1f77fd7 14 0x13502013a0139012d022402230a]⟩,⟨2,0x93fc218d4f07fdc07e82,0x1002010100110,[.raw 2 0x1ff77d7 10 0x13502013a0139012d06]⟩,⟨2,0x19df9f9ee616eb9c7792c,0x1001010100210,[.raw 2 0x1f777f7 12 0x135020139012d012c020608]⟩,⟨2,0x4358dfa5eb6b36ee58,0x1001010101210,[.raw 2 0x1f77777 14 0x1350203040139012f012d020608]⟩,⟨2,0x18db8a2e95d763a473286,0x1000110101120,[.raw 2 0x1fd775f 10 0x1350224020306013902]⟩,⟨2,0x1651bd040c0ff41c1c0a2,0x1200110101100,[.raw 2 0x1fd775f 8 0x133020c04013902]⟩,⟨2,0xec4b12b9278f8928e1a2,0x1001010120001,[.raw 2 0x1f777fd 8 0x131020134020a04]⟩,⟨2,0x9fc7c7c0c7d9c8f81e16,0x102101111000,[.raw 2 0x37dd57f 6 0x13002013702]⟩,⟨2,0x88fa57c8eeb6c56b0ea4,0x100101110200,[.raw 2 0x37dd5ff 14 0x1390133012f0206080137020304]⟩,⟨2,0x8d48b3532416886ced88,0x100120101100,[.raw 2 0x37df75f 8 0x133020136020c04]⟩,⟨2,0x8017a41a21c9aaa350a2,0x110101021110,[.raw 2 0x35ddf57 8 0x134020a04013102]⟩,⟨2,0xabc3a48ad8792856cd54,0x110210000111,[.raw 2 0x35f7fd5 12 0x1390135012d022408013a02]⟩,⟨2,0x2c8717a02c8510cc72e8,0x110101010021,[.raw 2 0x35dddfd 10 0x1390224040135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t999.length) := [(0x171105eab826568266ba0,3,15),(0x177ac8c587748366d29474,3,16),(0xca43a9145538f05faa10,3,24),(0x66a6bcec635c33055b6b8,3,26),(0x136b9135c4a99d2b9a76e,3,40),(0x1354f460693838cdf1c20,12,26),(0x192e858fdf951f8352250,13,35),(0x42d0104edcc2668da244,14,35),(0x63622b7a7111f2616f3a,14,39),(0x8b31945fc63ba7c8a370,15,36),(0x4bb4073cd8ab8e0ec3b4,15,51),(0x2cad1422b4a3762602bc,16,16),(0x32cc8e040cec078780818,16,35),(0x54209a54913338d19cb94,16,44),(0x19afb037e45b47cff7258,16,45),(0x1a27e2b356d7e82ab45a,16,49),(0x382b9ebc1000dc8713424,16,51),(0x370686045fd61dbca3692,18,44),(0x2461dfd06727ee303058c,20,56),(0x6a93876e04f42f712b9e8,21,36),(0x14e08174d933179c612a,21,39),(0xa03b539d9afdaddb77850,22,36),(0xe65fcb2efbf53bfffaf6,22,47),(0x1a23f80088a8c05cda6e0,22,49),(0x58117197ea8ddbf914d8c,22,55),(0x2047b0d2c0aae5f75dfe6,23,51),(0x2c124593ea75184be8ba4,23,56),(0x7029256ef4b01424f63dc,24,35),(0x66b8547f851deefb2fe1a,24,56),(0x222a194ee1ae58e357794,25,45),(0x7f876061ce9058f624d48,25,49),(0x7d5894d54dc247fb202e,25,54),(0x2ef181aa5a51b782d8356,25,55),(0x183fd927dc2d82a44b634,26,44),(0x16f628459fba6432f21f0,26,51),(0x28d7c71fa8c1c48b12ee8,27,36),(0xbb8bf69cabb788d4b18,28,39),(0x506fcdb09e3563972429a,28,56),(0xeac3e58b53d1b4229abc,29,29),(0x53c85136577261eca10c,29,39),(0x3abe102f0b03187e4eac,29,58),(0x330a0eb583ab4d44bdecc,30,36),(0x2154598948f10614319c8,30,56),(0x58ceeea3052647fdda3d4,31,36),(0x307e26292ad1e280eedba,31,51),(0x887a4db28589726eeaa68,32,36),(0x8cef32bce52acb9ac5f8,32,56),(0xfcd6ad742eb0594482a6,35,38),(0x9561aa3557681a665f02,35,39),(0xb83bea4ac14491604aada,35,45),(0x2398d3be015cc747b15f02,35,55),(0xb942a24ccd823ee4ab3c,36,38),(0xd07ab8e823f863f5a48e6,36,54),(0x7b7cea48692d24a8458,39,39),(0x15580d7ca826bef045441,39,49),(0x2f70385094bd1dd49d78,39,53),(0x2366098fd68403b910ec,39,54),(0x72faf9bf09c289269153,39,55),(0x37c8659aa321feaf47ef,39,56),(0xe615e9904d8e1f13f530,39,58),(0x43a0bc45f6814927dc0,40,40),(0x7f8bb3bee33c6af1fc9a,40,49),(0x2ccd17bd84d6cad24278,40,50),(0x1053734d881795020c7,40,54),(0x39749aa155e207ca4c8d,40,55),(0x5a6d976284d8c75b6e1d,42,45),(0x5769831ce0f8083f40c5,42,51),(0xfa17cb7dc0eefbd2fdd7,42,56),(0x3da96e811703e7f387cd1,43,44),(0x67ef4d1b59eb575bf6592,44,44),(0xf09442bc5f119a83cf59,51,51),(0x1581e70d75860f6798104,58,58)]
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
theorem conclusion : AffineWireTree.Solves t999 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N999

namespace W113Vega13.C00.N1003
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1003.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xa3a2fe5501b8d034,0x2000100110100,[.raw 2 0x3fdf5df 8 0x12f020138020304]⟩,⟨2,0x3146c0bd623a76c26,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013802]⟩,⟨2,0x1b5c05b4534454724,0x100100121100,[.raw 2 0x37df75f 8 0x12b020136020c04]⟩,⟨2,0x907dd70a77ec528,0x1000100120100,[.raw 2 0x1fdf7df 25 0x12f020a36053405330530052d0a23021d0216060d1e031415]⟩,⟨2,0x6c0c20a4a528cbe2,0x1000200110100,[.raw 2 0x1fff5df 23 0x12f020a3b0a38053605330530021f061d021614030f13]⟩,⟨2,0x170ba06c030b4e1cc,0x1010010200111,[.raw 2 0x1df7fd5 8 0x139022204013002]⟩,⟨2,0x27e795e6509d4cef0,0x102101111000,[.raw 2 0x37dd57f 6 0x13002013702]⟩,⟨2,0x536523829f72c2d90,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x3ba3c20a55ca0f9b6,0x1001010120001,[.raw 2 0x1f777fd 31 0x131020a3a05392d341e2e052d052c012706210420081d020e0c0d14034b1b]⟩,⟨2,0x28882d63d0ea68a24,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13702013002]⟩,⟨2,0xa3479d673c68d10,0x110101021110,[.raw 2 0x35ddf57 31 0xa3a05392d341e2e052d052c012706210420081d020e0c0d14034b1b013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1003.length) := [(0x16d458ef6a6bfc575c,0,58),(0x9a85f209ad8ce5bf4,3,15),(0x7da366f8b85c26008,3,19),(0x1025bd5bbc82e1d9d4,3,26),(0x2fff4f7dfe68c225c,3,40),(0xcd9684b70f9a9b1e,3,41),(0x5276b19db53ac232,3,42),(0x157b8f3fcf5d350930,13,35),(0x121aa91ee6cedb142,13,50),(0x13b3d5b497c9bdd54,14,14),(0x3adf88d44c71b3a8a,14,55),(0x18af2a78579714b00,16,49),(0xf46c631e90032974,16,50),(0x39b91f1260b5891c2,16,52),(0xaf3402a01c278358,17,53),(0xcaa3a89d808b5fbe8,18,52),(0xca49bcac27c6b0d4,19,52),(0x17e500ffdd622b2518,20,35),(0x1680435d2d929a8c0,20,51),(0x43f4a2122780265c2,20,53),(0x303aceabdbfee335c,21,29),(0xa76a0257186b0db8,21,53),(0x38b28ea545d1acbee,21,59),(0x7121112b27cc2c44,22,29),(0x6ea848015699a9fd8,22,46),(0xa726346a371ff75e,22,55),(0xbe5f3135e0dab078,22,57),(0x194d14a633785d760,23,53),(0x320bb02bc7b2a5fe4,24,35),(0xb3a3b37616304f69c,24,59),(0x248dede745568a400,25,29),(0x902ebe77401beb460,25,49),(0x1235311d6a1e9781a,25,58),(0x3554ff5bf6ebb8f08,26,29),(0x889e00a7fa5c9a58,26,50),(0x55b80d5e3bfda1768,26,58),(0xb6fbb040962a3cf8c,26,59),(0xf46c631e90032974,27,59),(0x43a4a3ce73fd955b8,28,29),(0x12273ea5d017cce5c,28,59),(0x2a86aaa298d2829a4,29,29),(0x1838e1c5b84b2255c8,29,46),(0x17b0f7d878713fc1e,29,48),(0x540634413e3a2defe,29,52),(0x233bfcf11ded28ea8,31,46),(0x10190fe2fae741ff2,31,55),(0x80bc049faad46fb2,32,53),(0x7d5a1a729a108dedc,32,59),(0x16eeb88e891230a1a,33,53),(0x3f0342dd101a51ff4,33,58),(0xa5f3c6c8b7ed9cf26,34,54),(0x14434b39760976f34,35,38),(0x507b19fc14dbe0c0,35,54),(0x75af8ce0c7ea01d,38,53),(0x43630d8f32ab276b,38,59),(0xff72a7b3550e290,39,46),(0x2c60d980749ae3c3,39,47),(0x41f6496ad6c545d2,39,48),(0xb3affb1aaff57b7c,39,52),(0x1b79905dd3faf927,39,53),(0x19e5a12e94e7799f,39,54),(0x2aad910695256f0a,39,55),(0x3b174744f8c5a23b,39,57),(0xbf5e23f6812903ec,40,49),(0x3b3d16bb567c5de6,40,51),(0xdb313db7518a9f7a,40,59),(0x10a8cc25b56072125,41,59),(0x3919ca80b32d4bd6,42,46),(0x604a926bd340573d,42,59),(0x2cc8f3e795764fff1,43,44),(0x25a9e9d3e1da1fbcd,43,52),(0x9cc1c9cca4a0d8a10,43,58),(0x3165463c9eb363365,46,47),(0x8f93fde4bbe11b401,46,58),(0xc1cdede99c59f1088,46,59),(0x54697980a107df489,47,47),(0xe2cad32acd60765b9,49,56),(0x4c89eb7b0b2776e75,50,52),(0x4c5a7fdc638832a43,55,57),(0x52f9e3645bf6ce793,57,57),(0x127404eb7feaffeb33,57,58)]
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
theorem conclusion : AffineWireTree.Solves t1003 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1003

namespace W113Vega13.C00.N1004
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1004
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1004.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1f2b5b4,0x1001010100120,[.raw 2 0x1f777df 10 0x13502013b0224020306]⟩,⟨2,0x12370bf4,0x1001010101120,[.raw 2 0x1f7775f 10 0x135020304013b022404]⟩,⟨2,0x1ee5d6d,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c02143b193619330220021e021d021c021b041a100d3c15]⟩,⟨2,0x2bd4d7d,0x100100121100,[.raw 2 0x37df75f 8 0x12b020136020c04]⟩,⟨2,0x6443e3e,0x110101021110,[.raw 2 0x35ddf57 31 0x53b053a05392334192e052d052c012706210220041d0a0d0a033c1b013102]⟩,⟨2,0x1f05005,0x110011000211,[.raw 2 0x35f5ff5 14 0x13b013901330601370130012c06]⟩,⟨2,0x31d0079,0x110011000112,[.raw 2 0x35f5fd7 10 0x13b0139013306013202]⟩,⟨2,0x94b5831,0x1000110121100,[.raw 2 0x1fd775f 32 0x323a323919364b3432333c310f2d5a2c022864240c192e18100f01ff1b013b02]⟩,⟨2,0x6654a15,0x102101111000,[.raw 2 0x37dd57f 6 0x13002013702]⟩,⟨2,0x6bcb25,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013702]⟩,⟨2,0xc15e3c,0x1010010200111,[.raw 2 0x1df7fd5 8 0x139022204013002]⟩,⟨2,0x121647f,0x110101010021,[.raw 2 0x35dddfd 10 0x13b0224040135020304]⟩,⟨2,0x2608099,0x2111011000011,[.raw 2 0x3575ff5 6 0x13802012c02]⟩,⟨2,0x3141df2,0x1211011000011,[.raw 2 0x1d75ff5 6 0x13802012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1004.length) := [(0x5e244,0,0),(0xbc0ce,0,1),(0xbc1b5,0,2),(0xbc2fc,0,3),(0xbc3de,0,4),(0xbc400,0,5),(0xbc322,0,6),(0xbc38a,0,7),(0xbc3d0,0,8),(0xbc454,0,9),(0xbc039,0,10),(0xbc358,0,11),(0xbc473,0,12),(0x5e39d,1,1),(0xbc587,1,2),(0xbc5ec,1,3),(0xbc118,1,4),(0xbc452,1,5),(0xbc12a,1,6),(0xbc48c,1,7),(0xbbf72,1,8),(0xbc1e4,1,9),(0xbc78f,1,10),(0xbbf3c,1,11),(0xbc205,1,12),(0x5e1fe,2,2),(0xbc44b,2,3),(0xbc17f,2,4),(0xbc449,2,5),(0xbc223,2,6),(0xbc47d,2,7),(0xbc12b,2,8),(0xbc2d9,2,9),(0xbc5f0,2,10),(0xbbfe1,2,11),(0xbc23c,2,12),(0x5e669,3,3),(0xbc506,3,4),(0xbc60e,3,5),(0xbbece,3,6),(0xbc3e0,3,7),(0xbbd85,3,8),(0xbc005,3,9),(0xbc7f5,3,10),(0xbbad2,3,11),(0xbc2d1,3,12),(0xdbf0d3f2,3,36),(0x771b213,3,39),(0x50f88b3,3,40),(0x1aad449b,3,43),(0xfe9fdfcf,3,47),(0x1640321,3,48),(0xe200b988,3,51),(0x1dbc7de0,3,52),(0x83ec5b1e,3,56),(0x70c135f3,3,58),(0x964e0088,3,59),(0x5e2eb,4,4),(0xbc2d4,4,5),(0xbc378,4,6),(0xbc118,4,7),(0xbc56b,4,8),(0xbc22d,4,9),(0xbc2ed,4,10),(0xbc2f4,4,11),(0xbc257,4,12),(0x5e214,5,5),(0xbc12e,5,6),(0xbc48c,5,7),(0xbbf61,5,8),(0xbc291,5,9),(0xbc35b,5,10),(0xbc0ee,5,11),(0xbc4c7,5,12),(0x5e2af,6,6),(0xbc190,6,7),(0xbc6f8,6,8),(0xbc3f4,6,9),(0xbc135,6,10),(0xbc736,6,11),(0xbc287,6,12),(0x5e305,7,7),(0xbbed6,7,8),(0xbc424,7,9),(0xbc277,7,10),(0xbc1c0,7,11),(0xbc55b,7,12),(0x5e519,8,8),(0xbc315,8,9),(0xbc02b,8,10),(0xbca1a,8,11),(0xbc1dd,8,12),(0x5e292,9,9),(0xbbfb1,9,10),(0xbc642,9,11),(0xbc4d3,9,12),(0x792b13bf,9,58),(0x5e4ce,10,10),(0xbbed7,10,11),(0xbc0ce,10,12),(0x5e4c2,11,11),(0xbc1db,11,12),(0x5e28f,12,12),(0x6ec7148,12,48),(0x1f72222,12,52),(0x8f25b167,14,36),(0xc0c9aa8,14,58),(0x20b5b2d,21,51),(0x51a746f,22,51),(0xefa5623,23,51),(0x346c2dda,24,36),(0x339b8a6,24,51),(0x9686bbd,24,58),(0x1c098f65,25,47),(0xbc247a,25,53),(0x9f52ebf,26,51),(0x280e67a,29,47),(0xa6f38ff,29,57),(0xb9d83e4,31,47),(0xad77cfa,32,51),(0x14fb8752,32,58),(0xfe1c488,34,57),(0x9456c6b,35,39),(0x86238100,35,44),(0x30b01ec1,35,45),(0x13a3ecb3,35,53),(0x601962da,35,55),(0x19f6c1b6,35,57),(0x12a783ba,36,45),(0x9008f3be,36,46),(0x3f239b52,36,52),(0x47dbdf21,36,55),(0xf875ec,38,50),(0x90a50b,38,56),(0x6c0ba3,39,49),(0x174ad6,39,50),(0x3a3f22,39,53),(0x16e448e,39,55),(0x139e648,40,49),(0x1938685,40,53),(0x4071a294,44,51),(0x2b4d2a7,45,51),(0x1cfeec58,45,57),(0x12872dfd,45,58),(0x27e161b4,46,47),(0x26001847,46,51),(0x2f2d181d,47,53),(0xfb257b,47,54),(0x13eed91c,48,50),(0x3e670acc,48,56),(0x2ba15095,49,56),(0x73addd8,50,53),(0x266b0bc,50,54),(0x2c5833ca,51,51),(0xb747ece,51,57),(0x8de643b,52,56),(0x3821f123,52,58),(0x15237c8b,54,56),(0x10fd1e97,54,58),(0x2b375bec,55,58),(0x1ceaa3ee,56,57),(0x21fd78b4,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x551995,![0,1,0,1,3,-2,-1,0,-2,-2,-2,4,2]),(0x4b81dd,![15,1,1,28,-5,25,-22,28,-40,9,-12,-32,24]),(0x43f18,![1,-1,-38,13,9,3,-6,10,-4,40,-8,22,-30]),(0x1291a7,![7,9,34,6,9,-29,0,-21,-18,-27,-3,40,18]),(0x208dfc,![12,-27,-17,34,40,0,-1,-24,20,-16,-1,-9,-3]),(30090,![15,-29,-17,-39,2,-7,17,-1,26,20,-40,35,11])]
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
theorem conclusion : AffineWireTree.Solves t1004 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1004

namespace W113Vega13.C00.N1005
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1005
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1005.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2f005,0x1002010100110,[.raw 2 0x1ff77d7 12 0x13502013a0138012e020308]⟩,⟨2,74260,0x1000100111200,[.raw 2 0x1fdf57f 29 0x12c02283a23361e3514340f2e232d01275a23081f061d0416180e5a19]⟩,⟨2,0x312f7,0x100100121100,[.raw 2 0x37df75f 10 0x12b0201380136012c06]⟩,⟨2,25889,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c02143605340f33052b0a23041d021c0216020e0a0d2315]⟩,⟨2,91380,0x1000100110200,[.raw 2 0x1fdf5ff 27 0x12f02193a0f3714361434142d01273c23021f0416060e3c032d17]⟩,⟨2,5294,0x1000100120100,[.raw 2 0x1fdf7df 25 0x12f020a36053405330530052d0a23021d0216060d1e031415]⟩,⟨2,40031,0x112101010001,[.raw 2 0x35dddfd 12 0x13a0138012e060135020304]⟩,⟨2,71552,0x112101011001,[.raw 2 0x35ddd7d 12 0x13a0138012e020308013502]⟩,⟨2,0x20237,0x1010210100110,[.raw 2 0x1df77d7 14 0x1380135012e022408013a020304]⟩,⟨2,42917,0x1012010100110,[.raw 2 0x1df77d7 12 0x1380135012e06013a020304]⟩,⟨2,19975,0x1010210101110,[.raw 2 0x1df7757 19 0x539052e0a240219041404100a03140f013a02]⟩,⟨2,40978,0x110101021110,[.raw 2 0x35ddf57 10 0x1380134012e06013102]⟩,⟨2,21857,0x110101011201,[.raw 2 0x35ddd7d 32 0x3c3a1e3914311e2e1e2d1e2c01280a231e211420140e020d6e0301871b013502]⟩,⟨2,21095,0x1211011000011,[.raw 2 0x1d75ff5 6 0x13802012b02]⟩,⟨2,19152,0x2111011000011,[.raw 2 0x3575ff5 6 0x13802012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1005.length) := [(3869,0,0),(7900,0,1),(6762,0,2),(6591,0,3),(7381,0,4),(6674,0,5),(6908,0,6),(6475,0,7),(6918,0,8),(7073,0,9),(7194,0,10),(7167,0,11),(6577,0,12),(2784,1,1),(5684,1,2),(7363,1,3),(8039,1,4),(7370,1,5),(7354,1,6),(7381,1,7),(7334,1,8),(7399,1,9),(7340,1,10),(7339,1,11),(7371,1,12),(0x58da6,1,47),(2789,2,2),(7664,2,3),(7157,2,4),(7570,2,5),(7746,2,6),(7407,2,7),(7878,2,8),(7805,2,9),(8064,2,10),(8003,2,11),(7343,2,12),(3575,3,3),(6775,3,4),(7165,3,5),(7101,3,6),(7125,3,7),(7109,3,8),(7092,3,9),(7082,3,10),(7082,3,11),(7122,3,12),(0x372f7,3,15),(0x143fc3,3,16),(12874,3,17),(62747,3,18),(0x32174,3,47),(0xe7265,3,57),(3429,4,4),(6777,4,5),(7029,4,6),(6798,4,7),(6981,4,8),(6976,4,9),(7143,4,10),(7098,4,11),(6754,4,12),(3533,5,5),(7134,5,6),(7157,5,7),(7160,5,8),(6995,5,9),(7202,5,10),(7145,5,11),(7047,5,12),(3465,6,6),(7089,6,7),(6936,6,8),(6983,6,9),(6798,6,10),(6853,6,11),(7157,6,12),(3483,7,7),(7227,7,8),(7220,7,9),(7285,7,10),(7288,7,11),(7018,7,12),(3439,8,8),(6921,8,9),(6652,8,10),(6719,8,11),(7315,8,12),(3405,9,9),(6821,9,10),(6812,9,11),(7112,9,12),(57640,9,51),(3122,10,10),(6413,10,11),(7423,10,12),(3256,11,11),(7350,11,12),(3460,12,12),(0x15f404,12,52),(0xbe5bd,12,58),(7174,13,39),(0x1b555,13,53),(6261,14,39),(0x62f53,14,51),(0xbf4c7,16,57),(0x19681,17,51),(0x6fa47,22,51),(0x44f50,24,35),(0x2aef7,25,49),(7413,29,39),(0x32da5,29,51),(0x2a3d4,29,57),(1211,32,51),(0x69289,34,57),(28244,35,38),(27033,35,39),(92234,35,40),(0x398b10,35,44),(0x99bef,35,45),(0x188713,35,51),(0x4e3c05,35,57),(0x391056,35,58),(0x2b8f3,36,38),(0x2951d8,36,44),(0x24e5f7,36,45),(0x12cee2,36,46),(0xf6c28,36,52),(0x1ce9d7,36,54),(0x289188,36,57),(0x4247eb,36,58),(729,38,39),(35813,38,50),(1162,38,56),(14003,39,43),(13939,39,45),(46222,39,51),(15142,39,53),(47394,39,54),(7865,39,58),(484,40,40),(11009,40,49),(6172,40,54),(4187,40,58),(0x10903a,43,51),(38162,44,52),(0x1568ea,44,53),(0x472b0,44,56),(0x3bd7e,45,58),(0x8abcd,46,51),(0x702a9,47,51),(0x8f26f,47,52),(0xc5f56,47,53),(14526,50,57),(0x113328,51,53),(0x656e3,51,58),(0x3d970,53,53),(0x23ff86,53,57),(0xef310,56,57),(0x5d6a0,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(78501,![0,1,1,0,1,-2,-2,0,-1,-2,0,4,3]),(52460,![4,-3,-1,0,3,0,-2,0,2,-4,0,-2,0]),(1241,![6,9,-6,0,-23,-26,19,11,20,-22,40,23,-25]),(0x1b271,![2,-3,4,0,-2,-1,3,-4,0,1,0,0,-2]),(29344,![1,-4,-4,0,0,3,2,2,1,4,-3,-1,0]),(13055,![3,-1,-2,0,2,-2,1,-1,4,-3,0,0,-1]),(342,![30,1,29,0,9,-2,-10,18,-23,-20,-40,-36,16])]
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
theorem conclusion : AffineWireTree.Solves t1005 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1005

namespace W113Vega13.C00.N1009
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1009
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1009.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,43846,0x210110101100,[.raw 2 0x3dd775f 10 0x1380133012e06013a02]⟩,⟨2,39621,0x1000100111200,[.raw 2 0x1fdf57f 21 0x12c02053c053b05390a3605330a23021b080e1411]⟩,⟨2,64031,0x1000100120100,[.raw 2 0x1fdf7df 23 0x12f020f390f360a230220061f021a020e080d28031e13]⟩,⟨2,50183,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c0205390a36052b0a23021f021b060d140f]⟩,⟨2,45139,0x100100111200,[.raw 2 0x37df57f 10 0x12b02013b0138013706]⟩,⟨2,7023,0x1001010110002,[.raw 2 0x1f775ff 10 0x13102013c013b013806]⟩,⟨2,36651,0x100101111200,[.raw 2 0x37dd57f 21 0x53b053a0533052b0420021f021902111411013702]⟩,⟨2,53830,0x102101111000,[.raw 2 0x37dd57f 6 0x13002013702]⟩,⟨2,85155,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013802]⟩,⟨2,0x23f2c,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x13a0201380133012e06]⟩,⟨2,0x3a169,0x1001010100210,[.raw 2 0x1f777f7 14 0x13502013b013a0138012e012d0a]⟩,⟨2,39529,0x1001010200110,[.raw 2 0x1f77fd7 23 0x135020f3c053b01280a24142302210420021d04191913]⟩,⟨2,0x2306b,0x110101001112,[.raw 2 0x35ddf57 10 0x13c013b013806013102]⟩,⟨2,6352,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13702013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1009.length) := [(6617,0,0),(13174,0,1),(12706,0,2),(12843,0,3),(12988,0,4),(12822,0,5),(12965,0,6),(12725,0,7),(12830,0,8),(13048,0,9),(12947,0,10),(12474,0,11),(13191,0,12),(6449,1,1),(13048,1,2),(12777,1,3),(12892,1,4),(12684,1,5),(12817,1,6),(12761,1,7),(13022,1,8),(12786,1,9),(13095,1,10),(12666,1,11),(12875,1,12),(6199,2,2),(12932,2,3),(13204,2,4),(13142,2,5),(12939,2,6),(12917,2,7),(12296,2,8),(13230,2,9),(12937,2,10),(12818,2,11),(13929,2,12),(20865,2,39),(6561,3,3),(12807,3,4),(12862,3,5),(12774,3,6),(12918,3,7),(12948,3,8),(12849,3,9),(12866,3,10),(0x6d601,3,11),(12916,3,12),(33659,3,13),(0xb0982,3,15),(0x2ae6c,3,29),(47079,3,38),(0x1b5c0d,3,60),(6399,4,4),(12642,4,5),(12877,4,6),(12885,4,7),(12889,4,8),(12527,4,9),(12981,4,10),(13142,4,11),(12429,4,12),(6405,5,5),(12767,5,6),(12939,5,7),(13260,5,8),(12726,5,9),(12735,5,10),(12996,5,11),(12165,5,12),(6521,6,6),(12770,6,7),(12954,6,8),(12756,6,9),(13054,6,10),(12899,6,11),(12966,6,12),(0x159776,6,60),(6472,7,7),(12968,7,8),(12858,7,9),(12674,7,10),(12989,7,11),(12524,7,12),(6370,8,8),(13483,8,9),(12664,8,10),(12423,8,11),(13444,8,12),(6391,9,9),(12832,9,10),(12629,9,11),(12158,9,12),(69142,9,39),(6567,10,10),(12793,10,11),(13548,10,12),(0x41886,10,44),(6774,11,11),(12973,11,12),(6328,12,12),(0x9e39b,12,50),(0x116d2e,12,60),(23633,13,40),(0x7e054,14,36),(7900,14,39),(3869,15,40),(0x3aa1b,22,47),(21,23,40),(1008,24,39),(51057,24,60),(5896,25,40),(0x1f7ee,25,47),(6306,26,39),(3601,27,39),(0x3ece7,29,36),(0x1c7ff,29,44),(0xf5b0f,32,36),(0x2fb73,32,59),(0x1e2d4,35,40),(0x2a1d79,35,45),(0xd70ee,35,47),(0x55c35,35,54),(0x1e9e4d,35,55),(0x16fd6c,35,59),(0x18c81,36,38),(0x558f01,36,45),(0x20c4c,36,48),(0x101a50,36,54),(0x11c7ab,36,58),(0x32b1fe,36,59),(10999,38,60),(1730,39,45),(7516,39,49),(7076,39,51),(1631,39,53),(10771,39,54),(5198,39,57),(19728,39,59),(23583,40,49),(1277,40,51),(6800,40,52),(29418,40,54),(40465,40,57),(44587,40,59),(0x5978f,44,47),(20367,44,55),(60273,44,57),(0x9375b,44,58),(0x2d6ab,45,46),(0x207be,45,50),(0x1f07f,45,57),(0xa2d4a,45,60),(0x222cd,46,47),(0x40594,46,51),(0x3365b,47,47),(54384,50,55),(0x42442,51,59),(0x24006,52,60),(996,56,60),(0x8d58d,57,59),(0x5dab9,58,58),(27235,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1180,![14,9,-9,-1,-16,7,-4,1,25,25,-9,-40,-11]),(22925,![2,-2,2,0,-2,4,1,4,-4,-2,1,-3,0]),(448,![20,16,16,-1,-5,-20,12,-19,2,-7,30,-17,40]),(320,![10,-9,33,-2,-17,-20,-4,-4,28,-25,12,7,-40]),(826,![4,2,8,40,0,-4,-31,3,-2,-2,-7,-1,8])]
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
theorem conclusion : AffineWireTree.Solves t1009 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1009

namespace W113Vega13.C00.N1010
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1010
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1010.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x5d8fb,0x1001010100210,[.raw 2 0x1f777f7 14 0x13502013b013a0138012e012d0a]⟩,⟨2,0x29c9d,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c0205390a36052b0a23021f021b060d140f]⟩,⟨2,0x26e52,0x210110101100,[.raw 2 0x3dd775f 10 0x1380133012e06013a02]⟩,⟨2,72357,0x102101111000,[.raw 2 0x37dd57f 6 0x13002013702]⟩,⟨2,44567,0x100101110200,[.raw 2 0x37dd5ff 27 0x53c053b053a0a330a2f0a230220021f041d020e0f150137020304]⟩,⟨2,18070,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x13a0201380133012e06]⟩,⟨2,28070,0x110101011201,[.raw 2 0x35ddd7d 14 0x13b013a0138012e012d0a013502]⟩,⟨2,52397,0x1101001020011,[.raw 2 0x177dff5 23 0x13a02053c0a3605330531142e041f02180210020f1913]⟩,⟨2,25389,0x1101001021011,[.raw 2 0x177df75 16 0x13a020304013801360133012f012e0a]⟩,⟨2,26231,0x110101021110,[.raw 2 0x35ddf57 10 0x1380134012e06013102]⟩,⟨2,19215,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13702013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1010.length) := [(3170,0,0),(6336,0,1),(6177,0,2),(6433,0,3),(6132,0,4),(6528,0,5),(6041,0,6),(6447,0,7),(6568,0,8),(6564,0,9),(6171,0,10),(6130,0,11),(6139,0,12),(3224,1,1),(6241,1,2),(6313,1,3),(6120,1,4),(6392,1,5),(6191,1,6),(6425,1,7),(6552,1,8),(6588,1,9),(6197,1,10),(6084,1,11),(6085,1,12),(3239,2,2),(6310,2,3),(6565,2,4),(6163,2,5),(6434,2,6),(6124,2,7),(6033,2,8),(5989,2,9),(6548,2,10),(6567,2,11),(6624,2,12),(3119,3,3),(6402,3,4),(6237,3,5),(6295,3,6),(6310,3,7),(6274,3,8),(6260,3,9),(6296,3,10),(6296,3,11),(6274,3,12),(0x2dd3c,3,13),(0x8fb58,3,15),(0x90974,3,16),(0x654e5,3,19),(0x31db1,3,26),(0xbca17,3,29),(0x5303b,3,31),(81606,3,33),(0x6ab66f,3,36),(0x196cc2,3,52),(3250,4,4),(6254,4,5),(6557,4,6),(6067,4,7),(5916,4,8),(5930,4,9),(6577,4,10),(6646,4,11),(6753,4,12),(3186,5,5),(6099,5,6),(6453,5,7),(6549,5,8),(6525,5,9),(6047,5,10),(6044,5,11),(5981,5,12),(3313,6,6),(6106,6,7),(5892,6,8),(5890,6,9),(6690,6,10),(6863,6,11),(6818,6,12),(0x4896f8,6,36),(3277,7,7),(6680,7,8),(6660,7,9),(6084,7,10),(6011,7,11),(5938,7,12),(3446,8,8),(6900,8,9),(5884,8,10),(5741,8,11),(5662,8,12),(3466,9,9),(5836,9,10),(5735,9,11),(5702,9,12),(3343,10,10),(6775,10,11),(6734,10,12),(3444,11,11),(6913,11,12),(3489,12,12),(0x1bb575,14,36),(0x9c082,16,45),(10671,22,39),(5601,22,40),(0x28dcd,22,45),(0x66340,22,55),(0x61e0f,22,60),(78450,23,45),(0x738f5,25,44),(0x4b98f,25,45),(21991,25,47),(34483,26,44),(10036,28,60),(23648,29,35),(0x20fdd7,29,36),(0x19c39,29,56),(0x3341d,29,60),(0xa7723,30,60),(0x1a06c,31,45),(0x3ff89,31,60),(0x1ba017,32,36),(7674,34,45),(0xbbf68,34,60),(35534,35,39),(46234,35,40),(0x4c3f0e,35,45),(0xef32e,35,50),(0x100168,35,55),(0x3dda01,35,59),(9753,35,60),(0x210f7b,36,44),(0x4c7dfc,36,45),(0x26332,36,46),(0x8be90,36,59),(0x2c0ce,36,60),(1054,39,46),(35825,39,53),(189,39,54),(61907,39,55),(61422,39,57),(57025,39,59),(14390,40,46),(43423,40,49),(12925,40,51),(18577,40,53),(6370,40,54),(15626,40,57),(19128,40,59),(47056,40,60),(0x809eb,44,44),(0x37157,44,50),(36889,44,52),(0x2b6d7,44,54),(0x8824d,45,45),(0xdddcc,45,46),(0x1ace1,45,51),(0x14b617,45,59),(70300,46,50),(3970,47,47),(0x96c51,47,49),(0x11620b,47,53),(0x146514,47,59),(95198,50,51),(76399,51,57),(0x574fa,51,60),(0xa35f9,54,60),(39599,55,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(832,![14,15,-18,0,-25,17,-29,22,38,38,-28,-37,-40]),(40,![19,-5,28,0,-13,4,40,-6,-3,-3,-3,-25,-11])]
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
theorem conclusion : AffineWireTree.Solves t1010 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1010

namespace W113Vega13.C00.N1012
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1012
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1012.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x516c984edbc9b2e7dc20,0x1000100120100,[.raw 2 0x1fdf7df 25 0x12f020a3c05390f360f300220041f021a02160a0d32032315]⟩,⟨2,0x13613ef4fa53d86dbad6,0x2000100110100,[.raw 2 0x3fdf5df 8 0x12f020138020304]⟩,⟨2,0xb7ae6b94e902362b9eda,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013802]⟩,⟨2,0xc47852dc48ba7254cce8,0x1001101111200,[.raw 2 0x1f5d57f 10 0x12c0209020606013c02]⟩,⟨2,0x62366ab4be7e84fbdc94,0x100100110200,[.raw 2 0x37df5ff 14 0x13c0130012f0601370206020306]⟩,⟨2,0xa7eaca10fca4a8fab254,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020604]⟩,⟨2,0x78cd642911c2e9896548,0x1001010120001,[.raw 2 0x1f777fd 10 0x1310201380134012e06]⟩,⟨2,0x1206e49c289f92458f280,0x110010000112,[.raw 2 0x35f7fd7 8 0x13c020132020604]⟩,⟨2,0x81cdb2c86125db2d8138,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13c020c04013002]⟩,⟨2,0x85bb94b77e9a96e514a,0x100100120100,[.raw 2 0x37df7df 14 0x13c0130012f060136020c020306]⟩,⟨2,0x220f471405a1c8212266,0x100100121100,[.raw 2 0x37df75f 8 0x12b020136020c04]⟩,⟨2,0x4eb55e8521c68ce9e998,0x110101011201,[.raw 2 0x35ddd7d 12 0x13a012e012d020608013502]⟩,⟨2,0x1609d3abd2964ded0f008,0x1001010100210,[.raw 2 0x1f777f7 12 0x13502013a012e012d020608]⟩,⟨2,0x446c8158b8f59bc120d0,0x110101021110,[.raw 2 0x35ddf57 10 0x1380134012e06013102]⟩,⟨2,0x117419e67969167c36538,0x1201001010011,[.raw 2 0x1f7ddf5 20 0x13a02643c6433192e042801271e201e1401c80f]⟩,⟨2,0x3488dfa932787bcae768,0x210110101100,[.raw 2 0x3dd775f 20 0x643c6433192e042801271e201e1401c80f013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1012.length) := [(0xd49eaea6bfd4cb971eda,0,39),(0x9f34176c4cec0632a3548,3,13),(0x3739d0a01af5438a672b8,3,16),(0x285906a5e3794ef08ae98,3,18),(0x1396afb2124ba5f5b3830,3,19),(0x3506096e70721aff690c8,3,22),(0x5988b389f4d76ec1fc3c,3,29),(0xa000f362e811b3174874,3,33),(0x4dbaa032e29cf40abf78,3,40),(0x4f71b9ad5e5b186ea559c,3,59),(0x8e2e97620d170e09a90a,6,39),(0x409fcc9535b03131dd1a0,14,36),(0x2ba0a46c9b92bb3d02a40,14,59),(0x2d48d020e03b17503bb70,16,44),(0x41a7666419c95c88a0818,18,44),(0xa4a4266e569df83ffa50,23,25),(0x6a183696d568aadd4680,23,46),(0x1cdbb6490f336b0854f08,23,54),(0x8148d293d05a1af94168,23,57),(0x109def3d92b0b09032f0,24,46),(0x11ec077a546d159f282f8,24,47),(0x76cc4357c1999602d850,25,29),(0x1a13e53c5171a5bd4d0c,25,40),(0x3280a5c65b4ba6a55e7b0,25,47),(0x10663a4540724c2bd7760,25,54),(0x12353f9d040b03f40041c,26,36),(0x1b2ae25ccd699a123cf10,28,36),(0xb496d8e28021135dcda0,28,54),(0x2531bd64ceb5006ea8a0,29,29),(0x56558c27954a780c6c70,29,32),(0x13c8ba683f08291e91c20,29,35),(0x236b2e48478c44516d2e,29,39),(0x10fc2f373a2fca8712ac,29,40),(0x54ce14dd2f476d559508,29,48),(0x27fde090c7c95fb4a8408,29,58),(0x173af49f52ef30f3d6c8,31,60),(0x1022a471bf944213bd280,32,32),(0x146e824ea677bc7d5ea00,32,36),(0x590e0c11d174c0f2dca7c,33,36),(0x552fe96173485d090db0,33,59),(0x8a033041022205c9e26c,35,40),(0xff25aed5df36f589b1be0,35,45),(0xbd5c6e0d761ad2bbb9118,35,55),(0x5696168507032f24f0ce,36,40),(0x1efd9bb36c5d0f50ada888,36,45),(0x75e987540ef7bb5202b58,36,54),(0x63c087f636cda279fc4,38,46),(0x9c5f2df5da02f2dd790,39,46),(0x1e323ec0c4e2eabee56f,39,48),(0x21f3a84e28869aaeb8b1,39,50),(0xa18521959d017cb8e3b,39,52),(0x9dc55990e6756d0d61f7,39,53),(0x4672083388680a8ccd93,39,54),(0x149f790547bcb9690029,39,55),(0xba2bb1a607debf2a0ba,39,58),(0x7f3e18f395749ae0c8,40,40),(0x218933766bf12cd6e998,40,49),(0x271161bf3d333286e06a,40,54),(0x200559e53f0309e3f238,40,57),(0x1ee9df3d84f1439ff806,40,58),(0xc13be1380b797efa6bc,40,59),(0x3ad00a4e5f599ef11d18,41,46),(0x1efceb631b61a0d9fa30,42,54),(0xbd05541274f274ec8835,44,44),(0x2914a0f1521020cf7e320,44,50),(0xa16d9470065649aea0858,44,59),(0x1066d2c36a91dae7f9a58,45,59),(0x61095c454ecec0e785e40,46,52),(0xd4d8195e81b879cbb663,47,47),(0x701e2ad1ecf2d68b6f348,50,54),(0x338e55912e1ef2fa46734,50,57),(0x142a69871a261c5a341f8,51,54),(0x53c808669865d2e275b3c,55,59),(0x1dcf95b663911a0fb2a78,55,60),(0x7533c5cc68f4dd41ba038,58,58),(0x2c673026f05a952880ce4,58,59)]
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
theorem conclusion : AffineWireTree.Solves t1012 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1012

namespace W113Vega13.C00.N1013
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1013
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1013.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1095a5f25d0d6acde78,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020604]⟩,⟨2,0x24ede12f8fdcfdacd5c,0x100100121100,[.raw 2 0x37df75f 8 0x12b020136020c04]⟩,⟨2,0x253cf8bd539ddee0dc2,0x1001201111000,[.raw 2 0x1f7d57f 25 0x13c02143b0a370a360f33192f052b0a230a220e1f061d2315]⟩,⟨2,0x3269d2d711818bff442,0x1001010120001,[.raw 2 0x1f777fd 10 0x1310201380134012e06]⟩,⟨2,0x22683f657c819c9c88,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c0205390a36052b0a23021f021b060d140f]⟩,⟨2,0x1f78ccb01c7601540e,0x102101111000,[.raw 2 0x37dd57f 6 0x13002013702]⟩,⟨2,0x148a75712c9fa87cb0,0x1000200110100,[.raw 2 0x1fff5df 21 0x12f020a3c0a3b053605330530061f021d02160f11]⟩,⟨2,0xc34fe862110e22ca76,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013802]⟩,⟨2,0x2a38d58d6e78ce19374,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013802]⟩,⟨2,0x1d609bc2b2f0353cffa,0x110210000111,[.raw 2 0x35f7fd5 25 0x143b0a370a360f33192f052b0a230a220e1f061d2315013c02]⟩,⟨2,0xc9d979240bcffbdad0,0x110101011201,[.raw 2 0x35ddd7d 12 0x13a012e012d020608013502]⟩,⟨2,0x4ffecea8bb980a484a6,0x1001010100210,[.raw 2 0x1f777f7 12 0x13502013a012e012d020608]⟩,⟨2,0x5bc4c82660716d1964,0x1001101211000,[.raw 2 0x1f5dd7f 25 0x13c02143b0a370a360f33192f052b50230a220e1f061d2315]⟩,⟨2,0x17c2c09d9b6b9a4e7a,0x110101021110,[.raw 2 0x35ddf57 10 0x1380134012e06013102]⟩,⟨2,0x30deaa3a271e1782c06,0x1201001010011,[.raw 2 0x1f7ddf5 33 0x13a027d3b193601af33192f7d2e4b2d022802270126322314201e1e0a1502c51b]⟩,⟨2,0xeacea176ac5c1bd7ba,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13702013002]⟩,⟨2,0x8f1d36da606ab97a76,0x10110121100,[.raw 2 0x3dd775f 34 0x323702933601af33192f01af2e01962c032802273223141f0a101e0f02c519013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1013.length) := [(0x1dc85c44e254c5a4bae0,3,13),(0xe3985d040eae08d064,3,16),(0x49df0438db50d2bf9a0,3,18),(0x24ad28a7456b5e54c1c,3,19),(0xcb5b5fdae557fbb57e4,3,22),(0x8c6d6bf76375a89c84,3,26),(0x49340ec6ce0aef7e7b4,3,33),(0x93daa52a302d47c3450,6,29),(0x5b3610c50fb5db517b8,13,50),(0x2e6719cfd5cff3f5704,13,59),(0x96c27dc1e578a22f622,16,45),(0x6ab0b23510f7507ecce,16,46),(0xb3972f47efaf9a37900,18,44),(0x9711736d5ca246f34c,20,35),(0xaef24f7c82843d9162,21,51),(0x329234e8377943c0ca8,22,44),(0x21aaf5efd251775e716,22,53),(0x145baaa32ab8fd5988c,22,59),(0x381b08645a6776b0ac,23,49),(0x2280adda7c15d2dec3a,23,51),(0x11e8461f2b1b4b2805a,23,53),(0x49088b563bb65f9d9c0,24,35),(0x6d6da3fc29d2a20518,24,60),(0xb8d94ed75d7ef9882e6,25,45),(0x2be3918b11c89feee8,25,46),(0x8101ed6d0db0ac8b1c6,25,54),(0xae85723e589d7f943e,25,57),(0x1121c56096dfdbe9020,25,60),(0x9d970d3451363cb5d94,26,36),(0x800313dbe06361673d2,26,59),(0x21005d64f43fa1d54cc,27,35),(0xf225ca62f51e6a0a14,27,36),(0x1eba0f735ce2dc8ec3e,27,51),(0x12008b4bcb7fd44b344,28,54),(0x33395ec0ef857feb1c,29,39),(0x404184555e4fc53eca,29,44),(0x18ef4709f1ce59a75c2,29,52),(0x403f3be8f15bbe87ce4,30,45),(0x57296b2cde8c192024,31,31),(0x19e7863b82a1bf5277c,31,32),(0x83097575b3f88d1cadc,31,35),(0x3832e7650afdee2e8ca,31,45),(0xee4aa54014292570860,33,36),(0x500154dae4cab9ba5b0,33,44),(0x274e05bbc2da6897b0e,35,38),(0xd0f39f5fc32b48206,35,39),(0x1a8b97c5c27beaa940c,36,38),(0x3350a3502a6f59593b6,36,45),(0x1e175845516c1b924b,38,47),(0x861975e16719a23ebe,38,60),(0x3aebc0946a6b05a044,39,53),(0xf2ec7554c39054ff61,39,55),(0x8d27738f5ee921e29,39,57),(0x10a4468b07b61ab3a36,39,58),(0xcbae9534076b47d510,39,60),(0xaea36ebe418e7db4e,40,44),(0x834cead79fe9b3c6da,40,47),(0xa14750ee8dcedd8ae9,40,49),(0xe75cfe9a80856b8703,40,54),(0x41bb6a45318f4b818d,40,58),(0x438306687810c8c1b9,40,59),(0x4985e6f4459c411ec,42,51),(0xaf74575f70fa0d4265,42,54),(0xbb0b46c1047dc18c5fc,44,50),(0x4f031c9d126f53291ea,44,58),(0x4206bc826d673ac7ee8,45,51),(0x828d527aa2cbad410c0,50,54),(0x6e14dd8d6968ac65ad8,51,51),(0x28afd50bec916d49bed,51,54),(0x195b707ebfd831d7f37a,53,53),(0x193dde2c7bc15167b43a,53,60),(0x11b614af6625effe9866,57,60),(0x115c774d2dfc4f234a91,58,58),(0x10397aa7ba695b090a1b,58,59),(0x506376eb6c937d37fc1,60,60)]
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
theorem conclusion : AffineWireTree.Solves t1013 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1013

namespace W113Vega13.C00.N1015
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1015
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1015.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x9be59f54a3a59ad804,0x100100110200,[.raw 2 0x37df5ff 14 0x13b0130012f0601370206020306]⟩,⟨2,0x81904d2103a9577e62,0x1000100120100,[.raw 2 0x1fdf7df 25 0x12f020a3b05390f360f300220041f021a02160a0d32032315]⟩,⟨2,0x5a830d2ada4f4cb9e0,0x1000200110100,[.raw 2 0x1fff5df 21 0x12f02053a05390a380535041f041d021714030f11]⟩,⟨2,0x19c481490b008042ba,0x100100120100,[.raw 2 0x37df7df 14 0x13b0130012f060136020c020306]⟩,⟨2,0x3c876c3dc043074bb6,0x1001101110200,[.raw 2 0x1f5d5ff 14 0x1370130012f020608013b020304]⟩,⟨2,0x759a12533c54880ac4,0x1201101110000,[.raw 2 0x1f5d5ff 12 0x1380130012f06013b020304]⟩,⟨2,0x31d1802a7387c018ba,0x1001101111002,[.raw 2 0x1f5d57f 8 0x132020604013b02]⟩,⟨2,0x5d18d10e85c9c5a42,0x100101110200,[.raw 2 0x37dd5ff 14 0x13b0130012f0206080137020304]⟩,⟨2,0xcb47fde7b8c60191c8,0x1001010120001,[.raw 2 0x1f777fd 10 0x1310201380134012e06]⟩,⟨2,0x8379a78043bdf1cbfc,0x110101021110,[.raw 2 0x35ddf57 10 0x1380134012e06013102]⟩,⟨2,0xd60488775ce56ad530,0x10120101100,[.raw 2 0x3ddf75f 10 0x13a0201380134013106]⟩,⟨2,0xfc8adfbcbf22d53bcc,0x10110201100,[.raw 2 0x3dd7f5f 21 0x13a02053b053505341423041d02190412140c0f11]⟩,⟨2,0xd7f4f450057c5427a2,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13b020c04013002]⟩,⟨2,0x926db32b2d0ba1c510,0x110010000112,[.raw 2 0x35f7fd7 8 0x13b020132020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1015.length) := [(0x5462138bf7e1c66d6e,0,39),(0xd66375a9d91609b7dc,3,15),(0x233c82b0a81f7d01158,3,22),(0x4371bd6ebfa7a4b94,3,26),(0x8bcbe719da52088b64,3,31),(0x3b696080bafa7c30b1c,3,33),(0x76631d2fbf1789f11a,3,40),(0x38b0a36ce0716f812,3,42),(0x300456c3487ba1394b4,6,29),(0x9881d9f9bc2e6ab9f4,6,39),(0x7e260fa702ac70e8d8,6,53),(0x27a7bf7da68cfb18908,13,35),(0x17e4ad495aee3a9b2,13,46),(0x28fb4f495786f3a076,13,49),(0x1e2a40b3e8a29d45f6e,13,55),(0x1496fdd34c472bcc796,13,59),(0x1755ae3f4cc53edfafc,15,44),(0x1227c57a66e70168696,16,44),(0x84a7d6b48c4d105978,16,55),(0x50399f1435a130cf14,17,29),(0x8bb87ec67fe282326e,17,47),(0x117974cced3523b4818,18,53),(0xc09158d0df30697130,18,57),(0x61df9cf41bed43e218,21,29),(0x9a0175a5fa918b002c,21,36),(0x15ecba12ddf245d8f38,21,53),(0x732e5726a6854fdc88,21,57),(0x74b402dc2fff44aaa2,21,58),(0x1a08a235387da75d17c,22,36),(0x5a0f6cedd782a057d0,22,52),(0x613fc9b5d0c1b244970,24,35),(0x1d5dab6565a4eb8367c,24,44),(0xc326a5dd3fcb0c8be0,24,47),(0xadc117a1dfa1ba2640,25,25),(0x13a3cd94656c21851f4,25,50),(0x108f46b9473fdd088a,25,57),(0x592caf403cd0f20314,27,29),(0x1667018527e9cb8f684,27,44),(0x2acd3c4ea56c74257c,29,29),(0xb9535a79f7b5cc6a40,29,31),(0x4e6480e855545f2e084,29,46),(0x328b0d9842c74ff2b4a,29,48),(0xd8dd6fe4ddf5b50e9e,29,50),(0x48e065c1c2d57d585f0,29,52),(0x1dc9d0b947af7d73a74,29,58),(0x10e884385e4d64636b2,31,58),(0x79e3a556b355a5c906,32,53),(0x26d3ab85e9b63b90194,33,36),(0x221745c15e21132fda0,33,44),(0x129aa21d0fe0bf2b31a0,35,36),(0x6551ce965af75dce9c,35,39),(0x1166638a9bb05d3f769a,35,52),(0x45283acabf810a5d51c,35,53),(0xfb3ecc6c69099e885c,35,54),(0x94931001084e503c958,35,57),(0x44578fdcb851811e44,36,50),(0x4d73e421154538af4a,39,46),(0x122421dfe29ad4edb9,39,47),(0x60a7e1eb7c2ce2627f,39,48),(0x828b7c01fe80f88ec,39,50),(0x6dc14c568d0cff0b5a,39,52),(0x38a2ab7dcb1327294,39,53),(0xc35fadd5016b1289a6,39,55),(0x70da353029a7be21b,40,49),(0x2c73ea1aff4c6770fc,40,54),(0xed7b904f1878ada113,43,44),(0x47ec0a0fe6fce99fb08,44,52),(0x36f9f53801eca975053,46,55),(0xdcc61a42a1eae1bd79,47,47),(0x14bd00a74a2cdd63b00,49,54),(0xea06a83aee4963e591,50,50),(0x2386b165a5ebd97f6b2,50,57),(0x1667498229451451a83,52,53),(0x68383ad950202caf00e,52,59),(0x61c7af8c52f04bfda27,55,59),(0x245c48118acb01d86e,56,57),(0x28c0f4276c3962a9f99,56,59),(0x7e1159e39cb85775872,58,58)]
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
theorem conclusion : AffineWireTree.Solves t1015 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1015

namespace W113Vega13.C00.N1016
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1016
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1016.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,22733,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013802]⟩,⟨2,98610,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013802]⟩,⟨2,4321,0x1000100120100,[.raw 2 0x1fdf7df 23 0x12f020f390f360a230220061f021a020e080d28031e13]⟩,⟨2,0x25580,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c020f39373628331e2306210220021e0a1d021c041a080e1a0d6419]⟩,⟨2,283,0x100100121100,[.raw 2 0x37df75f 8 0x12b020136020c04]⟩,⟨2,52426,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020604]⟩,⟨2,0x2ac24,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13102013a0138013406]⟩,⟨2,0x2c14c,0x102101111000,[.raw 2 0x37dd57f 6 0x13002013702]⟩,⟨2,0x3e1ad,0x10120101100,[.raw 2 0x3ddf75f 10 0x13a0201380134013106]⟩,⟨2,10687,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1370224022306013002]⟩,⟨2,47903,0x110121001110,[.raw 2 0x35ddf57 10 0x13a0138013406013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1016.length) := [(1908,0,0),(3662,0,1),(4986,0,2),(0x6214a,0,3),(3674,0,4),(4251,0,5),(4436,0,6),(4438,0,7),(4137,0,8),(4021,0,9),(4498,0,10),(4724,0,11),(4710,0,12),(0x9e007,0,36),(2139,1,1),(5112,1,2),(4214,1,3),(3502,1,4),(3921,1,5),(4802,1,6),(3686,1,7),(4260,1,8),(5188,1,9),(4078,1,10),(4938,1,11),(4846,1,12),(1270,2,2),(4186,2,3),(5856,2,4),(4341,2,5),(4158,2,6),(3728,2,7),(4242,2,8),(4606,2,9),(3862,2,10),(3810,2,11),(3312,2,12),(2125,3,3),(4369,3,4),(4254,3,5),(4243,3,6),(4217,3,7),(4253,3,8),(4262,3,9),(4248,3,10),(0xae8c22,3,11),(4248,3,12),(0xc9eb3,3,23),(0x56141,3,26),(0x42861,3,27),(0x25261,3,28),(0x2930e,3,45),(0x9cfda,3,51),(0xd6b43,3,57),(1412,4,4),(4147,4,5),(4350,4,6),(4884,4,7),(3456,4,8),(4484,4,9),(4612,4,10),(4514,4,11),(6072,4,12),(2102,5,5),(4213,5,6),(4131,5,7),(5177,5,8),(3813,5,9),(4435,5,10),(4511,5,11),(3523,5,12),(1993,6,6),(4100,6,7),(5062,6,8),(4142,6,9),(4054,6,10),(3922,6,11),(3484,6,12),(1910,7,7),(5448,7,8),(3500,7,9),(4552,7,10),(4848,7,11),(2902,7,12),(1824,8,8),(3506,8,9),(4226,8,10),(3528,8,11),(4188,8,12),(2844,9,9),(3730,9,10),(4438,9,11),(5354,9,12),(2228,10,10),(4072,10,11),(3980,10,12),(1608,11,11),(4690,11,12),(2163,12,12),(89938,13,50),(17804,13,57),(0x3d9ff,14,59),(46728,16,59),(0x3c920,24,50),(49618,25,57),(0x28000,29,44),(0xbe113,29,45),(13739,29,47),(44166,29,49),(0x392c0,29,52),(0x2a8ca,29,53),(43242,29,55),(0x34228,29,57),(0x730f7,29,59),(67708,31,44),(0x7bdbbe,35,36),(0x13344c,35,49),(0x61c68,35,51),(0x3b5059,35,52),(0x1da91b,35,53),(0x6a23c7,35,55),(0x3ff8e5,35,57),(0x4715ff,35,59),(0x1bd820,36,46),(0x222ee4,36,48),(0x1aa4eb,36,52),(0x56c75,36,54),(0xbaa8c,36,57),(0x919fb,36,58),(48668,39,45),(79785,39,52),(3738,39,54),(20252,39,58),(47865,39,59),(6726,40,57),(0x85e41,43,59),(0x2054d4,44,45),(0x20bf4,44,49),(0x158cc3,44,50),(0x1ff66,44,52),(0x19ab3,44,55),(0x579dc,45,59),(0x24d1a,46,56),(0x46781,47,50),(0xa2e70,47,52),(0xcdae6,47,53),(0xf9b29,47,59),(0x5e761,48,57),(0x139d25,50,52),(0xafd7c,50,54),(0x3d1d6,50,55),(0xec6ec,50,58),(0xd1596,51,58),(0x19a5c,52,57),(0x68ec0,53,58),(63973,53,59),(0x2726d,54,56),(0x79d7a,54,57),(0x7857d,55,58),(49709,55,59),(0x4f869,57,57),(0x653d1,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(194,![18,35,-21,1,14,8,-17,8,12,-3,-13,-40,-23]),(445,![5,-19,-5,0,-10,11,1,17,35,-40,12,-6,-40]),(137,![8,-29,-21,0,33,-3,-7,4,-40,-7,18,18,27]),(815,![5,-14,11,0,-34,-1,4,7,40,6,6,-14,-15]),(2544,![11,-3,-39,0,32,9,9,4,-40,9,2,-3,13]),(2853,![6,-9,7,0,-3,2,-5,8,-17,-17,-16,40,-7]),(484,![10,-4,-27,0,35,-10,-9,-28,35,-5,1,17,-40])]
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
theorem conclusion : AffineWireTree.Solves t1016 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1016

namespace W113Vega13.C00.N1020
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1020
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1020.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x30ca5,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c020a390a360a3305300a23021f041d02160c0e1913]⟩,⟨2,0x1cbc9,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c020a3a323619330a300f2b1423021e0a1d021c021a0a0e0e0d5019]⟩,⟨2,38552,0x100121100,[.raw 2 0x3fdf75f 22 0x1390202290128012701261421141a0a0e3c0d01af11]⟩,⟨2,55856,0x100111200,[.raw 2 0x3fdf57f 22 0x13902012a01290128012701261421141a460e01af11]⟩,⟨2,0x1ddd4,0x100101211000,[.raw 2 0x37ddd7f 32 0x13702143a0f36143514310f2f282e032a1e22081d081a1c1608150e0e01911b]⟩,⟨2,0x2189b,0x110101211001,[.raw 2 0x35ddd7d 10 0x137020a020006013502]⟩,⟨2,0x45a3c,0x1001010200110,[.raw 2 0x1f77fd7 10 0x135020137020a020006]⟩,⟨2,43102,0x110101021110,[.raw 2 0x35ddf57 8 0x134020a04013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1020.length) := [(1399,0,0),(2294,0,1),(4486,0,2),(3681,0,3),(1115,0,4),(3857,0,5),(4647,0,6),(2758,0,7),(3641,0,8),(3701,0,9),(4708,0,10),(3618,0,11),(3661,0,12),(0x2c861,0,40),(2844,1,1),(2900,1,2),(2719,1,3),(4237,1,4),(2521,1,5),(1759,1,6),(3952,1,7),(2863,1,8),(2895,1,9),(1674,1,10),(2966,1,11),(0x10076f,1,12),(2701,2,2),(2754,2,3),(2494,2,4),(2899,2,5),(3908,2,6),(1716,2,7),(2759,2,8),(2810,2,9),(4000,2,10),(2745,2,11),(2810,2,12),(0x4e5849,2,36),(1643,3,3),(3708,3,4),(3284,3,5),(3231,3,6),(3258,3,7),(3238,3,8),(3222,3,9),(0x2124d1,3,10),(0x964738,3,11),(3280,3,12),(89659,3,14),(0xadaec,3,22),(0x6da5f,3,29),(0x74f24,3,32),(0x32552,3,39),(0x17a48e,3,45),(0x3120db,3,47),(0x325444,3,58),(1195,4,4),(3641,4,5),(3106,4,6),(4498,4,7),(3792,4,8),(3844,4,9),(2999,4,10),(3829,4,11),(3703,4,12),(1651,5,5),(3351,5,6),(3105,5,7),(3231,5,8),(3208,5,9),(3365,5,10),(3218,5,11),(3277,5,12),(1988,6,6),(2286,6,7),(3136,6,8),(3104,6,9),(4075,6,10),(3063,6,11),(3203,6,12),(0x5dc7b,6,45),(2093,7,7),(3264,7,8),(3225,7,9),(2192,7,10),(3315,7,11),(3233,7,12),(1607,8,8),(3184,8,9),(3127,8,10),(3207,8,11),(3235,8,12),(1567,9,9),(3085,9,10),(3183,9,11),(3198,9,12),(2074,10,10),(3078,10,11),(3204,10,12),(18440,10,40),(0x8f1d3,10,45),(42918,10,56),(1596,11,11),(3221,11,12),(1633,12,12),(0x566eb,12,25),(0x6e49c1,12,35),(0x23a1b,12,39),(0x2526d3,12,44),(0x408e6,12,57),(0x24cf97,12,58),(0x54b67,13,50),(0x23e244,14,36),(0x10cfe9,14,55),(30009,22,29),(0x2a0ca,22,56),(0x44747,22,57),(27494,23,50),(38824,23,55),(0x1fd48,23,58),(0x276cc,25,47),(0x8552a,29,36),(24709,29,39),(14642,29,40),(2479,29,50),(0x3b58b,29,55),(0x3833b,29,58),(0xfe3c0,32,36),(0x32718,32,55),(13116,35,40),(0x12ad0f,35,45),(15913,36,38),(0x1560a7,36,43),(0x1325a9,36,45),(0x4bf93,36,47),(52490,36,52),(0x19b898,36,54),(0x13370c,36,56),(0x2a0adb,36,57),(18696,38,55),(236,39,39),(10205,39,44),(23365,39,53),(41985,39,54),(72811,39,56),(10633,39,58),(1420,40,40),(9658,40,45),(12688,40,46),(3750,40,50),(0x1ce34,40,55),(6950,44,47),(0xbfdb0,44,58),(92987,45,55),(0xdc7ca,47,55),(0x7e7b1,50,52),(0xe4bd6,50,54),(0xcea6a,50,56),(0x15cf03,50,57),(0xaf7a1,52,55),(0x14e95e,53,57),(0x84dba,54,55),(0x949a2,55,55),(0x3b36b,55,56),(0x1cde3d,55,57),(0x9ea13,56,58),(0xcb84b,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(526,![33,-40,39,0,-26,5,31,-34,-2,-2,34,-4,0]),(938,![19,-28,29,0,-17,-13,-3,-40,4,4,21,34,0]),(0x1ef1d,![1,-4,1,0,0,0,1,-1,0,0,4,0,0]),(4066,![4,-1,0,0,2,-1,-1,0,-2,-2,-2,1,0])]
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
theorem conclusion : AffineWireTree.Solves t1020 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1020

namespace W113Vega13.C00.N1021
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1021
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1021.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,20195,0x1100100121100,[.raw 2 0x17df75f 8 0x12c020b04013602]⟩,⟨2,20638,0x100120101100,[.raw 2 0x37df75f 8 0x133020136020c04]⟩,⟨2,0x1d1f8,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c02143605340f33052b0a23041d021c0216020e0a0d2315]⟩,⟨2,0x3164a,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c020a3a1e360f3419330a2d052b1e23081d021c0616180e4117]⟩,⟨2,0x19a96,0x100111200,[.raw 2 0x3fdf57f 22 0x13902012a01290128012701261421141a460e01af11]⟩,⟨2,0x2fd32,0x110101211001,[.raw 2 0x35ddd7d 27 0x53a05370532052d01281e2432230821041d0a0a0a032317013502]⟩,⟨2,0x37332,0x1001010200110,[.raw 2 0x1f77fd7 27 0x13502053a05370532052d01281e2432230821041d0a0a0a032317]⟩,⟨2,0x1a4ad,0x100101211000,[.raw 2 0x37ddd7f 28 0x1370201af3601af2f642e0b2a042902de22281a01b4166e0e05d513]⟩,⟨2,2774,0x110101021110,[.raw 2 0x35ddf57 8 0x134020a04013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1021.length) := [(8052,0,0),(13417,0,1),(15324,0,2),(14255,0,3),(13526,0,4),(14544,0,5),(16041,0,6),(12729,0,7),(13744,0,8),(13742,0,9),(15448,0,10),(13656,0,11),(14255,0,12),(7527,1,1),(13013,1,2),(14435,1,3),(14179,1,4),(13923,1,5),(13774,1,6),(15046,1,7),(15480,1,8),(15586,1,9),(13767,1,10),(15361,1,11),(14516,1,12),(7534,2,2),(14417,2,3),(14038,2,4),(14781,2,5),(14395,2,6),(13129,2,7),(13871,2,8),(14030,2,9),(14286,2,10),(14834,2,11),(14519,2,12),(0xc7ccb,2,36),(7167,3,3),(14278,3,4),(14296,3,5),(14286,3,6),(14300,3,7),(14314,3,8),(14255,3,9),(14293,3,10),(14313,3,11),(14294,3,12),(0x1922c6,3,13),(0x89010,3,14),(0x91f1f,3,15),(0x287f45,3,16),(0xb95fe,3,18),(59282,3,24),(0x1bbc01,3,43),(0x182f18,3,44),(0x68430,3,45),(0x16e892,3,47),(0x1a3868,3,49),(7744,4,4),(14614,4,5),(13291,4,6),(15337,4,7),(13869,4,8),(13847,4,9),(13838,4,10),(13888,4,11),(14285,4,12),(7389,5,5),(14283,5,6),(14200,5,7),(13652,5,8),(13615,5,9),(14426,5,10),(13660,5,11),(14264,5,12),(8445,6,6),(13344,6,7),(14258,6,8),(14202,6,9),(16085,6,10),(13375,6,11),(14239,6,12),(8153,7,7),(14572,7,8),(14527,7,9),(13921,7,10),(13977,7,11),(14254,7,12),(7587,8,8),(15112,8,9),(14095,8,10),(14898,8,11),(14279,8,12),(7545,9,9),(14049,9,10),(14810,9,11),(14225,9,12),(7828,10,10),(13362,10,11),(0x37d1b1,10,12),(0x57411,10,45),(0x1d1b0,10,58),(7746,11,11),(14259,11,12),(0x2070df,12,12),(0xe8042,12,13),(0x3cf2cf,12,34),(0x1c0b99,12,35),(0x2199c2,12,49),(0xa9b17,13,50),(0x134ff3,13,55),(83008,13,58),(0x29e813,14,36),(580,14,40),(0x4718b,15,36),(0x5ca32,16,58),(0x2b49e,18,55),(0x20af1,20,36),(0x1b88c,20,58),(45014,22,29),(0x7ea19,22,45),(0x573d6,22,57),(26191,22,58),(0x3973b,23,55),(0x7615d,29,35),(954,29,39),(30040,29,40),(0x733a7,29,45),(83661,29,55),(40350,29,58),(6952,31,40),(0x73a4b,32,36),(8017,33,40),(0x89768,33,55),(0x1559c1,35,36),(0x299df,35,40),(0x3fb679,36,43),(0x17e181,36,45),(0x2eded2,36,47),(0xd9719,36,49),(0x24d41,36,51),(0x3f6a32,36,54),(0xc7658,36,57),(5535,39,45),(7326,39,49),(6989,39,50),(6521,39,52),(23950,39,57),(1693,40,40),(67499,40,45),(49650,40,55),(18726,40,58),(0x4bfb2,44,55),(0x1b7f0d,45,55),(38127,47,50),(0x140bdd,47,55),(0xe5c58,49,53),(34966,49,56),(0x2b5f0,49,58),(0x23a9d,50,53),(0x11ccb0,50,54),(0x290d21,50,57),(0x64ac9,52,55),(0x107231,53,57),(80952,54,58),(0x15b2b6,55,57),(0x16164a,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(464,![40,-24,24,0,-17,13,35,-37,-17,-17,23,-17,0]),(2554,![33,-40,22,0,-1,-10,14,-22,-10,-10,13,14,0]),(368,![6,-24,-33,0,22,12,29,35,-11,-11,33,-40,0]),(1458,![12,20,-20,0,-30,-20,40,-7,29,29,22,8,0])]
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
theorem conclusion : AffineWireTree.Solves t1021 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1021

namespace W113Vega13.C00.N1023
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1023
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1023.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x28c7c1c38f5c6ec3ea,0x1000100110200,[.raw 2 0x1fdf5ff 27 0x12f020a380a360a3405300a2d1e23021f041d02160c0e46032317]⟩,⟨2,0x1d15353814225d7c6,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013902]⟩,⟨2,0x6e0c5470e260d6fd14,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013902]⟩,⟨2,0x6293474346b1007748,0x100101211000,[.raw 2 0x37ddd7f 28 0x1370201af3601af2f642e0b2a042902de22281a01b4166e0e05d513]⟩,⟨2,0x16ad36300fbd00e1ba,0x110101021110,[.raw 2 0x35ddf57 10 0x1390134012e06013102]⟩,⟨2,0x2d0051b6f10de30926,0x1001010120001,[.raw 2 0x1f777fd 10 0x1310201390134012e06]⟩,⟨2,0x2e409f8ef5f2b64d9e,0x1001010200110,[.raw 2 0x1f77fd7 12 0x1350201390137012e020008]⟩,⟨2,0x2671f2267b1e11131e,0x1001020101110,[.raw 2 0x1f7f757 16 0x135020304013901370136012f012d0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1023.length) := [(0x14ba98e5b6b1b881920,3,15),(0x1a6b6d7333d24cb0820,3,22),(0x1500fa3461ef494f874,3,26),(0x319c60860a8eb400e,3,41),(0x2a7531e18e5103374e,3,42),(0xc3ba0ddacf235b2f8,13,13),(0x1d9a0cd3be809ad1f0,13,16),(0x6df642582b318a098e,13,50),(0x93034f0506b5b0939c,13,57),(0x20be469900b527372c,14,22),(0x46700438815da6ec68,14,31),(0x6946c87b5e3ee093f0,14,55),(0xb7b21a66a15425110c,14,58),(0x741db438c033edaef0,16,44),(0x30727a7e7a75e82c96,18,45),(0x3b17619be9a4644c20,20,29),(0x67019dc4810abb30cc,21,47),(0x6210555d9f3ccf19ac,22,44),(0xdd4c7f81de25c722c8,22,45),(0x40f78a10ee7f957202,22,46),(0x3f15ae89e46c599f10,22,54),(0x66f108cf251341e96c,22,58),(0x23b10f68bdc258d3f8,23,29),(0x346309014b82efd21e,23,47),(0x6e8edf80986368a106,23,55),(0x18a6137b5111a9d594,24,34),(0x16635358238ea14f448,24,36),(0x4da3052a735db1f288,24,50),(0x29191e68fe8651ec0,24,55),(0x3e429c1b25eb9b32c,25,36),(0x4851a2e84053a59246,25,49),(0xeb54169bcf656664e,25,52),(0xe08791ca626078ef6,25,54),(0x7b075b47e5d5583c80,26,36),(0x954064133352d4df64,26,58),(0x6725a5fe4a6434c1c,29,31),(0x118bbf3b879cac36f4,29,33),(0x2637e94d979cf335e,29,39),(0x6eaa6d6e2989966d5e,29,46),(0xaa822ad557c73045c,29,52),(0x1fa5a966952e85c94,29,54),(0x91870468c890e60580,29,55),(0x1c77fb2f4e35c02bd0,31,31),(0x9e44817d2de1b2520,31,45),(0x32f44be903611002e6,31,47),(0x5ae442673993b0f0e4,31,56),(0x12350156ab27ef57c7c,32,36),(0x5d546eff98d8a1faf4,32,57),(0x7703a156ff0804fb8,33,36),(0xf4afbea1ac089c8128,33,47),(0x2a384fe6a785ec8d7cc,34,52),(0x890a09732048be53f2,34,54),(0x7e902b683139d8ab0,35,39),(0xb2ce01a54dd3e9c30e,35,44),(0xe1b61ff4168ef2c172,35,58),(0xc906382489f538a800,36,43),(0x916380d24a639ebaf6,36,47),(0x180126ca87f58fd638c,36,54),(0x18459b20fe543b9d61e,36,56),(0x235d02f142560e34d6,38,55),(0xa9a33e1cab7acb502,38,57),(0x9dffd013a33d8ca82,39,47),(0x5f303bdb9213abb34,40,45),(0x7fab9178a7a852ffb,40,47),(0xf063e20653673cf0a,40,55),(0x30a9e76ad08bf5df7,42,44),(0xa51e0212f6d053037d,43,50),(0x75a4e65c02b512961,43,58),(0x216fd5f1f0c54c4492,45,45),(0x4aaf8501a18a982810,45,50),(0x1229ccf9c084a63ee34,45,55),(0x22c5508a719db1fcb5b,46,58),(0xd161c953d211d801d3,49,49),(0x121ecc9b6c7b47686ce,49,58),(0x89b024deca262d9e8d,50,54),(0x14baa22137b2fe72ad,50,56),(0x69ba9cfeadf6bcbecf,52,55),(0x112423bc91c4d34a9cc,53,53),(0x2af2d5148e73d38c23,53,54),(0x623ed6c690eb3a08df,53,58),(0xef50340a6b76486e70,54,57),(0x38f77f640a7a213c41,55,56),(0x124829ed254b752290,56,56),(0xe8fc10c00286ac0a8c,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t1023 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1023

namespace W113Vega13.C00.N1024
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1024
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1024.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x9404c60,0x110101211001,[.raw 2 0x35ddd7d 12 0x1390137012e020008013502]⟩,⟨2,0x66d169d,0x1000100111200,[.raw 2 0x1fdf57f 35 0x12c02693a553801aa3601aa33012732231a20021f061e3c1d101c2a1601a00e03bd1b]⟩,⟨2,0xe0eeea6,0x1000100121100,[.raw 2 0x1fdf75f 32 0x12c02193a50365033012632230220021e201d021c021b041a0a16300d01aa1b]⟩,⟨2,0x6059440,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013902]⟩,⟨2,0xebe83e0,0x1001010200110,[.raw 2 0x1f77fd7 12 0x1350201390137012e020008]⟩,⟨2,0x881cc8c,0x100101211000,[.raw 2 0x37ddd7f 28 0x1370201af3601af2f642e0b2a042902de22281a01b4166e0e05d513]⟩,⟨2,0x9893b1,0x110101021110,[.raw 2 0x35ddf57 10 0x1390134012e06013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1024.length) := [(0x6b190,0,0),(0xd7086,0,1),(0xd6288,0,2),(0xd6a1f,0,3),(0xd6ba9,0,4),(0xd6c0a,0,5),(0xd662f,0,6),(0xd710b,0,7),(0xd6d05,0,8),(0xd6cb2,0,9),(0xd63c6,0,10),(0xd654c,0,11),(0xd6834,0,12),(0x6ae2f,1,1),(0xd7384,1,2),(0xd69e2,1,3),(0xd6433,1,4),(0xd6869,1,5),(0xd6da3,1,6),(0xd5ffe,1,7),(0xd6798,1,8),(0xd684a,1,9),(0xd7482,1,10),(0xd6e5c,1,11),(0xd688f,1,12),(0x1bcc906f,1,47),(0x6b17a,2,2),(0xd69c7,2,3),(0xd6ab5,2,4),(0xd6af3,2,5),(0xd6713,2,6),(0xd70f4,2,7),(0xd6b20,2,8),(0xd6bfc,2,9),(0xd63a4,2,10),(0xd6736,2,11),(0xd6b3d,2,12),(0xa9fb3a47,2,36),(0x6b4a2,3,3),(0xd6a18,3,4),(0xd6936,3,5),(0xd6949,3,6),(0xd6949,3,7),(0xd694f,3,8),(0xd6924,3,9),(0xd6969,3,10),(0xd695e,3,11),(0xd6936,3,12),(0x2024b094,3,13),(0x5cc227f,3,15),(0x5c43dfe8,3,16),(0x11ad52ba,3,17),(0x1c275895,3,22),(0x234c7a72,3,28),(0x690f2346,3,35),(0x10bbb4091,3,43),(0xb22bbed2,3,57),(0x6b32c,4,4),(0xd6b7b,4,5),(0xd683e,4,6),(0xd686e,4,7),(0xd6b44,4,8),(0xd6afb,4,9),(0xd6a75,4,10),(0xd6b49,4,11),(0xd67c9,4,12),(0x6b3e6,5,5),(0xd6b85,5,6),(0xd674d,5,7),(0xd67ca,5,8),(0xd67a7,5,9),(0xd6aff,5,10),(0xd69df,5,11),(0xd6a8e,5,12),(0x6b2c4,6,6),(0xd6d4a,6,7),(0xd6bde,6,8),(0xd6baf,6,9),(0xd65ef,6,10),(0xd682f,6,11),(0xd673f,6,12),(0x12bb5ef6,6,45),(0x4a540f0,6,55),(0x6b0b6,7,7),(0xd66c7,7,8),(0xd669c,7,9),(0xd7076,7,10),(0xd6cda,7,11),(0xd6977,7,12),(0x6b389,8,8),(0xd66d9,8,9),(0xd6ad6,8,10),(0xd6b36,8,11),(0xd6be0,8,12),(0x6b356,9,9),(0xd6aa6,9,10),(0xd6b00,9,11),(0xd6bb7,9,12),(0x6b012,10,10),(0xd6842,10,11),(0xd6b81,10,12),(0x24754f40,10,45),(0x8e9fdaf,10,57),(0x6b2e8,11,11),(0xd6771,11,12),(0x6b22c,12,12),(0xa5b65cc1,12,44),(0x26c44d8e,12,58),(0xadec77,13,40),(0x14c0503e,13,50),(0x24c9837a,13,57),(0x8628077c,14,36),(0xfd98208,14,55),(0x42375fa,14,57),(0x820713,16,23),(0xe3521c5,16,44),(0x53370aa,16,56),(0x2983ba3,17,55),(0x346f6a6,18,44),(0x471e38c,22,29),(0x2e167de3,22,44),(0x190d13ee,22,56),(0x5bfcd2,23,39),(0x1d24f110,23,55),(0x3897b6,24,50),(0x9337c27,25,47),(0xa5e65be,28,36),(0xc7d1f5,28,40),(0xf930bf,29,36),(0x156b60e,29,39),(0x51a0e5c,29,45),(0xdd6aa72,29,50),(0x36a1de54,29,55),(0x379a8d,30,40),(0x52c7c970,32,36),(0x1b1f31,32,40),(0x707fff,32,55),(0x36760a3,35,40),(0xa5d80e3,35,44),(0x4d449d41,36,43),(0x5a9b9fa6,36,45),(0x4dec96ce,36,46),(0x47032c19,36,49),(0xa4b1e43c,36,54),(0x4da0cff9,36,56),(0x2588a8e4,36,58),(0x2730b14,38,55),(0xedf98,39,40),(0xab8766,39,56),(0x1378d02,40,45),(0x66732f,40,48),(0x12d1e6e,40,54),(0x3324b96,40,55),(0xfe14a2,40,58),(0x2eaf2c0f,44,53),(0x43ab4501,45,50),(0x45ae45c3,45,55),(0x221767f6,45,57),(0xec5d9f1,46,50),(0xc08143e,46,56),(0x239e20d1,46,57),(0x2f392747,47,50),(0x12f99eff,47,51),(0xacb83715,47,55),(0x1cd96a73,49,50),(0x5c0285a8,50,54),(0x703ceaf,50,58),(0x1176634e,54,57),(0xf345ed9,55,56),(0x4116467f,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x8d6db,![30,-40,31,0,-28,1,3,-30,-5,-5,13,28,0]),(0x80cf0,![24,-36,30,0,9,-17,30,-35,-12,-12,40,0,-1]),(0x9787a46,![3,-4,1,0,0,0,1,-2,-1,-1,3,1,0]),(0x4f89b,![25,-40,13,0,4,-3,7,-19,-13,-13,34,10,4]),(0x6aadb,![13,16,-9,0,19,-12,17,-2,-22,-22,-20,15,40])]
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
theorem conclusion : AffineWireTree.Solves t1024 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1024

namespace W113Vega13.C00.N1025
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1025
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1025.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0xcf161a060a5cef9e532,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c0214360f330530052b0a230221041d0216020e0a0d2315]⟩,⟨2,0x3f5b4b09b840859e242,0x110101011021,[.raw 2 0x35ddd7d 27 0xf380537053605330532052e0a24041f061d0a030a011e17013502]⟩,⟨2,0x12bd2bb0772f5604ca6,0x110101211001,[.raw 2 0x35ddd7d 36 0x1fa387d377d3101fa2f7d2e0329072802de2404d82301c81f141d01fa1c079d19013502]⟩,⟨2,0x445de2983ef6a78e81a,0x110101021110,[.raw 2 0x35ddf57 23 0x5382334232e01270621021f021d020e0a0d3c13013102]⟩,⟨2,0x8d36199d5c88ce2cf96,0x1001010100120,[.raw 2 0x1f777df 27 0x135020f380537053605330532052e0a24041f061d0a030a011e17]⟩,⟨2,0x7fd74fa01413e7d6df2,0x100101211000,[.raw 2 0x37ddd7f 24 0x137022336232f142e032a4622081a24160e0e080d019113]⟩,⟨2,0x88144abf11e3322cec,0x1110120100,[.raw 2 0x3f577df 14 0x13601350130012f012d0a013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1025.length) := [(0x4315988f6f68844a2810,3,13),(0x1f07a71b8b3c9525a314,3,15),(0x31b79b1234800a4619a0,3,16),(0xb815f475198f3c42dac,3,22),(0x31fcc816397968d9d870,3,29),(0x1737edb8ad9a0e2d258,3,50),(0x89f1c0e2bec9b9e859c,12,51),(0x27f80160d64fb02f8c0,13,13),(0x52be4790fca8f7ad4e0,13,29),(0x1536eb55543263f8798,13,49),(0xed2ea0b66b76566a346,13,55),(0x3356463274b4aed75710,14,36),(0x86f30cfd3eb17ed43e,14,39),(0xc567d420644fdbea2c,14,40),(0x14775c8d0051603c40d4,14,47),(0x13f1b1faf6e84d634898,14,55),(0x12ebab19671389090346,14,56),(0x2b5ccf51250175b2108,16,45),(0x3ce25bf5f095cc44476,16,53),(0x800e45fb2a4a3ca624,18,45),(0x63a2e7a33d234f124c6,20,45),(0x2233f68a3173f21ce44,22,22),(0x10bec00907db32ebd04,23,29),(0x99706d697bb895e114,23,49),(0x6a50d042f185d53260c,23,51),(0x44c8404fba6aa7465d2,23,55),(0x2cfb60e18c12b6cde28,24,29),(0xd4ebaf4ba0dc5b0d0e,24,50),(0x206b15543c5cacb7fe0,24,51),(0x559cb5ac3f354f6c576,24,55),(0x5e002480b94d1b9fffe,24,56),(0x63936d9e9b9f1169182,25,49),(0x155456bb237e4a349416,25,53),(0xba2f8afde48a31a08f8,26,45),(0x1c8fd3ef3989657febc,29,29),(0x1f7e78beff45fbe467fc,29,36),(0xc3c68d192b8234757e,29,39),(0x20bd481094e591b4a2,29,40),(0x23ce7dc9c4ecbd46d86,29,52),(0x95bb559c5738083b832,29,54),(0x9e5a222a9615eb9301c,29,55),(0x8964b757804dd0208dc,31,45),(0x1bfba595b2db5b3c2e4,31,46),(0x2a39a13bf6241a810bb2,31,47),(0x238c225e749ca94ce218,32,36),(0x126e0649101deb7bc3e,32,39),(0x1184dd6176ab946c0d0,32,47),(0x7d1fd505eb3f8d7c4ea,33,45),(0x1313571acbe9977bc70,35,39),(0x789877e088111a57348e,35,47),(0x1f0c76d4c93f0efcb60,36,38),(0xb52a774e38c5b95b3ee,36,43),(0x21d714f21fe247ceff88,36,48),(0x109a723a5d5f35c3677c,36,51),(0x5bde033012d693b3ae4,36,52),(0x8c82a0cd8f515b3c751c,36,54),(0x363fe7a6ac483c877,38,39),(0xfaba91b53e39609e0a,38,50),(0x2066a142ff3e438d3ba,39,45),(0x8e6d6f11a61893d1c3,39,46),(0x18da2e4ecc79ca1e75,39,47),(0x3582b82a84a40de2560,39,53),(0x14dd204e2753488ac41,39,54),(0x2493716b34fc0183556,40,49),(0x3c545973a68187142f,40,51),(0x1e0a02fb4848758bf7,40,53),(0xd43ed8eafc242242ee,40,54),(0x35a66a2e76491e317de,40,55),(0x9be54c189c42648c423,43,44),(0xa793e55fb5ed47912e7,43,50),(0x2f7990b7fd9831040b38,44,44),(0x6a8a6afc5da1313f291,45,52),(0x3591bcbb1d369e00736,45,56),(0x2156a99faa98e6dfb5ed,46,50),(0x29615962f913b547120c,47,47),(0x22d7c32332a6b686248,47,51),(0x16e2ba68a2d92e610b59,47,53),(0x6beb38b8552840a442e,47,55),(0x268a766dee2aa12cc3c,50,52),(0x9d62025c7f4aeec0c8a,51,51),(0xf58541e22bded4a0e9b,51,55),(0x3d5575a329aba6567a03,52,55),(0x14774a13ff0b51fa9fd4,52,56),(0x2b0ddffe0dc580e3fde,53,56),(0x3229389bfeaf928da75,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1025 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1025

namespace W113Vega13.C00.N1029
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1029
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1029.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x25f0ba73bc577fd4aa8,0x1000210101100,[.raw 2 0x1ff775f 24 0x138020304012a01290128012701261421461d141a01af11]⟩,⟨2,0x146c0eb3a640eeec596,0x1001010200110,[.raw 2 0x1f77fd7 27 0x1350205370536052e0128142428230421021f061d0a030a001e17]⟩,⟨2,0x294a34bb8d4e01bd642,0x1000210100100,[.raw 2 0x1ff77df 15 0x13802193401280c1d0a160a031e0b]⟩,⟨2,0x319a0e2e787440f9206,0x1001010101210,[.raw 2 0x1f77777 12 0x1350203040139020a020606]⟩,⟨2,0x37a4c9238f2d9f13f4,0x110101010201,[.raw 2 0x35dddfd 12 0x139020a0206060135020304]⟩,⟨2,0x33a27551496fb5404f6,0x1000110200100,[.raw 2 0x1fd7fdf 23 0x138020f343223081d081c021906160210040d1e032313]⟩,⟨2,0x9684762bd557652d24,0x1001010120001,[.raw 2 0x1f777fd 8 0x131020134020a04]⟩,⟨2,0x315988a2ad7b3659f3c,0x101111200,[.raw 2 0x3fdd57f 25 0x1370205390a360f35052e0a2d041d0416040e080d0a031915]⟩,⟨2,0x3d5bdab67a28782568,0x111001011211,[.raw 2 0x357dd75 23 0x53905370535052e0a23041d040e020d28030a13013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1029.length) := [(0x8b7979db8e119225698,3,26),(0x6b758c9ea21d668165a,3,38),(0x108f5a0d8d94959470,3,39),(0x1c2e51f6920d39164ac,3,41),(0x1ccd12957de7dd981b2c,9,29),(0x73d14c456c190d0992,9,39),(0x3f374689f08fd7219dc,13,14),(0x110d4827cd626b911a1c,13,35),(0x10a44f020179f0c68a,13,38),(0xb73d8cd476271015dc,13,44),(0x7e7f2dbb71a79d0e18,13,49),(0x5312f900844f9124d00,13,55),(0x305c0cd712722bb8e1e,13,56),(0xe93284816bbc6a81b0,14,16),(0x19c6b4016135f56870,14,21),(0x74c9773b2d0c2bc094,14,25),(0x2e9e8c44d32da44c20,14,31),(0x4a78ba4d3933c30c08,14,33),(0x100b5873daace9ba010,14,35),(0x1390e54acf2e798f1484,14,36),(0xda192603b00afda408,14,54),(0x9f1da41ae61d333b76,15,54),(0x13f0f5b1ed6caaa8e84,16,35),(0x62d03caf3ae655150,16,49),(0xb253f4715be1ae27b2,16,54),(0x4bb7a7f936328b7dfb2,16,57),(0xd9f25740edd327e54a,18,57),(0x2fb8285ff0c99c703ca,19,57),(0x13350c8007a08303de0,20,35),(0x30d72fb0d618bcd66e4,20,53),(0x280b92530efb50163dc,22,22),(0x32506740d9565cf9c0c,22,45),(0x435496845b0063b0998,22,51),(0x755f4aebcd4106db4be,22,54),(0x4613089aaf2eb8e5d2,22,57),(0xedf586bd253d5b8349c,24,35),(0x62d03caf3ae655150,24,49),(0xf9eb9e06ef6447efe,25,38),(0x12b6cb8916382dc91e6,25,49),(0x18d591d127e22bb02a8,25,55),(0x350f07ef05cf67ee256,25,56),(0x35f2a589e374bbb1c04,26,35),(0x41fc8a5186b2ce4a3f4,26,49),(0x16ba32a69bda406132c,27,35),(0x30e54196f189f4a7b08,28,29),(0xd60a3a42ac41997eec,28,57),(0x500f3b9060e35d73aa,29,39),(0x2fe6e4cf36c9d6d6aaa,29,46),(0x29968e1767306eebb48,29,48),(0x41f4b8e57f423dff162,29,53),(0x14dfbdb0160aa4074a,29,55),(0x2d88290a09c38e2871e,30,57),(0x2a3cc5eb9f71138c50,31,46),(0x71633d6bc3bbcacd42,31,56),(0x145bbd1feeaa5e18f30,31,57),(0x1e18d87663663d7f72,32,40),(0x101b7594250abba652,32,56),(0xbdd2c1cfefef6407d44,33,35),(0x69c33a358eb91042a00,33,46),(0x690a681b230937c79c,33,54),(0x9b48b21b6431bd40c36,33,55),(0x21dab8b00df926eab4c,35,38),(0x5d8a259c43ad105cb4,35,39),(0x1e8244e20e4ad4cf952,35,40),(0x1368f2743184a1e9468,35,42),(0x221f5b00ba3bd63ca50,38,56),(0x897aea10d5cfaabe4c,39,53),(0x87665f1f80212e87a,40,45),(0x315eb05f2f616849,40,46),(0x2df861aa6c7e8c0e84,40,55),(0x5d3215fec4546693c1,40,56),(0xcd3ac173e1ce2b092e,41,46),(0x3b1e6312cc09807c4f,41,55),(0xea5901a5f8d3ea89b,42,57),(0x451217d7733f1d62393,43,54),(0x50a236d4f87a7681f5,45,45),(0x1df81acfc432d41f4ca,45,51),(0x23023e3d13ba7b876bf,45,54),(0x2867de5c4828303bce8,47,55),(0x3c17be9237545592a15,49,51),(0xb42969a0e39158ba481,53,53),(0xadadc750084c75c8798,55,55),(0x63b75e49861115ef45b,55,56)]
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
theorem conclusion : AffineWireTree.Solves t1029 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1029

namespace W113Vega13.C00.N1030
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1030
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1030.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x188eaab25a0848158206,0x1000210101100,[.raw 2 0x1ff775f 24 0x138020304012a01290128012701261421461d141a01af11]⟩,⟨2,0x1a2efd2c846ce6dcb350,0x1000210100100,[.raw 2 0x1ff77df 15 0x13802193401280c1d0a160a031e0b]⟩,⟨2,0x27f151ae1a6be36f485e,0x1001010200110,[.raw 2 0x1f77fd7 27 0x1350205370536052e0128142428230421021f061d0a030a001e17]⟩,⟨2,0xa27cc78cc4de20afbf2,0x1000200110100,[.raw 2 0x1fff5df 21 0x12f020539053805330531021f061d020e1e030a11]⟩,⟨2,0x1dfe20baa620ecac3dc2,0x1000200111100,[.raw 2 0x1fff55f 21 0x12c020539053805330531021f061d020e0a030a11]⟩,⟨2,0x9ec72b13b7148ae1f7c,0x1001010210001,[.raw 2 0x1f77dfd 32 0x131022839053814374b361435142e01275a2318210a1f141e201d061501871b]⟩,⟨2,0x1355ec3f94953c1b3758,0x1001010211001,[.raw 2 0x1f77d7d 25 0x13102030405390a3805360534052e1423021f061d020e0a13]⟩,⟨2,0x77c1faffddf50711844,0x1000100210100,[.raw 2 0x1fdfddf 25 0x12f02143914330f313223081f0e1d02160212040e28032315]⟩,⟨2,0x740554980c13758efaa,0x110101021110,[.raw 2 0x35ddf57 21 0x53905360f340f2e021f021d020e040d1411013102]⟩,⟨2,0x110bd90b8120ea034d0,0x110101200110,[.raw 2 0x35ddfd7 25 0x5390a3805360534052e1423021f061d020e0a130131020304]⟩,⟨2,0x10ed6e8231c27f3cd58,0x110101201110,[.raw 2 0x35ddf57 32 0x2839053814374b361435142e01275a2318210a1f141e201d061501871b013102]⟩,⟨2,0x6fb063f86d76d07dcc4,0x110101211001,[.raw 2 0x35ddd7d 27 0x5370536052e0128142428230421021f061d0a030a001e17013502]⟩,⟨2,0x4888974b8a8e2190b0c,0x1001010120001,[.raw 2 0x1f777fd 21 0x13102053905360f340f2e021f021d020e040d1411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1030.length) := [(0x62602f411206afdaab4c,3,26),(0xfd14f79eaa92eebf06a,3,41),(0x1a07538f5169418d988,3,42),(0x2575832c9fb79b4062c0,9,29),(0xd83bb57bf1015703c0c,13,14),(0x12ba8294978001c6978c,13,22),(0x29c2f20b2a3dea08e1c0,13,35),(0xdf283a2e9020f04f90e,13,49),(0x4788736f9672cd421a4c,13,54),(0x882814861b9d17a7218,13,56),(0x316528c5de32a1e276c,14,21),(0x14ac5eb33faf3c48d94,14,22),(0x4ef874d408381910460,14,25),(0x220c3b52216625dbd410,14,33),(0x31f74cc4599f9d933ffc,14,35),(0xaeaedb7a3bab2f4deb34,14,36),(0x4a079b7ff8d3e6234e6,14,40),(0x3fe6adbc191310570626,14,47),(0xcd6db347ed7f68be4c2,14,54),(0x468a763a079d7e55f06,15,56),(0x6f4c3c49380f892b8a88,17,35),(0xd3e9ef626cfd4a83b7a,18,45),(0x1c96665a7410495b9848,19,35),(0x6f133d78648f31582e6c,20,35),(0x105ef1734675991a3dc0,20,53),(0x765e3dd40d7c7fc42c6,22,45),(0x11e68b0d40133ef090ac,22,53),(0x1af4fc1361d6f726772c,23,35),(0x12cbbf2d792016a7be88,24,56),(0x439acdc60f4968c5ee22,25,53),(0x28efa3da9da6cc54c908,26,54),(0x4198939db01e6e1c07a8,28,45),(0x2ae3dec3a0e7eb76ca30,29,29),(0x15a2e77c0d416341eb2,29,38),(0x31fb49296de40a6982a4,29,45),(0x6d4350203ee02aeb52a2,29,46),(0x9cec778be1ae39c3892a,29,48),(0x5aa90f422a006055c19a,29,53),(0x336d90d261ee5fc6135e,29,55),(0x18b32f7255bb1e21a178,29,57),(0x20ec17633d1f7554f9c,31,38),(0x3b999f769bffbc0b264a,31,45),(0x256e4481a428b1eed180,31,46),(0x95e0d520b79762c8251c,31,53),(0x4821f7fa2047761a9692,31,55),(0x5a8f0ed9f760881c1c88,33,35),(0x92823fb7dc6ae0052c4,33,55),(0xaf90254d25d9d38440a,35,38),(0x9be8a2bc678f04b832a,35,40),(0x96fcb41a5fd95d6aaee8,35,47),(0xc51dd38ee9f5e91e942,36,38),(0xcbf36b4aeee3652ff91,38,54),(0x234b3da4d7d0f7ba9f,38,56),(0xc47794755ee6c2e4806,38,57),(0x3d67edb40826ecd622d,39,45),(0x7f0bd61ac2205cea4e2,39,53),(0x236f3e2eb42abe274c,39,55),(0x456976afa3ff7a2142d,40,45),(0xd39ebd0e0298e5b6d82,40,49),(0xed0da9dca2245959762,40,55),(0x40493471b1c4aff1af8,41,55),(0x963f2ca5e2924fe2d0,42,45),(0x122348a298b83097bb06,43,56),(0x27d76ca9b0cc5e109aaf,43,57),(0x1521be48fe6b780ee7d28,44,44),(0x10983b4950b5cc0c0125,44,54),(0x3f30c5f6810167ee3e1c,44,56),(0xe9dd3be3eec1fadedc2,45,45),(0xd8cdb747f987ab318ad,45,50),(0x6fcc595da6621dd1efde,46,54),(0x6ad1498d5a8cd1c99327,46,57),(0x45206b3ae6acf797f05e,49,49),(0x4d2c48fafb44eccd988c,49,56),(0x1e317b9efab06385b2e0,51,51),(0x39d683948e0fff4c71e0,51,56),(0x4ca13dcc6f937baa367b,52,54),(0x3e003cf16da23516f1f5,52,57),(0x82773a70521a861a8389,53,53),(0x4f7e2b388d0252305f3,54,55)]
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
theorem conclusion : AffineWireTree.Solves t1030 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1030

namespace W113Vega13.C00.N1033
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1033
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1033.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x713b63d27a86cd1bf2c2,0x1000100120100,[.raw 2 0x1fdf7df 8 0x12f020138020704]⟩,⟨2,0x37723d527463ef2ed0a,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12f0201380135012d020608]⟩,⟨2,0xa9d687afca5d6f845a2c,0x1001010120001,[.raw 2 0x1f777fd 8 0x131020139020104]⟩,⟨2,0x45eba7d25af31780c800,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13a02052f052d021f021e021d0219020e0a0f]⟩,⟨2,0x14740737c7020c4cc704,0x110101011200,[.raw 2 0x35ddd7f 8 0x139020135020004]⟩,⟨2,0x12a186b922f13921e47c,0x110101021100,[.raw 2 0x35ddf5f 8 0x139020131020104]⟩,⟨2,0x1b85c4aa003a067a4cc,0x110101211001,[.raw 2 0x35ddd7d 29 0x53805370536052e01281e2428230421021f041d021c0a002319013502]⟩,⟨2,0x170262a3f742448d3d74,0x1000110100120,[.raw 2 0x1fd77df 8 0x135022404013802]⟩,⟨2,0x106590df9c2d9e49ef0a,0x1001010100120,[.raw 2 0x1f777df 8 0x135020138022404]⟩,⟨2,0x135d67a83f8d17626272,0x1001010200110,[.raw 2 0x1f77fd7 29 0x13502053805370536052e01281e2428230421021f041d021c0a002319]⟩,⟨2,0x1d36096f6477f36c6cd6,0x1001010100210,[.raw 2 0x1f777f7 8 0x135020139020004]⟩,⟨2,0x946cf741ddbd690767c,0x1001100211000,[.raw 2 0x1f5fd7f 21 0x13a02052f052d1423021f021e021d0219020e0a11]⟩,⟨2,0x13f3cccfa33c83ba1e20,0x110101011021,[.raw 2 0x35ddd7d 8 0x138022404013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1033.length) := [(0x2bcdda9016493609fe58,3,16),(0x7db74a2dc91e17073a4,6,13),(0x2ff1815723e868bf5748,7,40),(0xf1752af9cc2e3785bd4,12,13),(0x58a84c9285a42c00e098,13,21),(0x45031b21d89fc7893338,13,25),(0x2260f37c87ddc8d9a32,13,40),(0x163bf4a02edb674d56644,13,54),(0x2445d081360e56b1983fc,13,56),(0x221074221d9ed4ad3bcc,13,58),(0x7ead86ff804b1f201de8,14,35),(0xbe84a269c101382847a,14,54),(0x4dae95fc2827a305b78,16,22),(0x690fed1fc5aeaec435b2,17,47),(0x13b6d7c27a98060fa2bc,18,46),(0x112be06842a0b100dd9e,20,58),(0x4eaa333fad9e9276a396,21,46),(0x1676b370171c3d7c864be,21,57),(0x47fc5379474d03ca5c8,22,39),(0xe58a72456a1b042d5f58,22,54),(0x70bce9517420fb02f8fc,24,35),(0x307d3546e8721d5e5a0,25,25),(0x2e977e986a3aff87ec,25,38),(0x3f5eaa7b0615f26a9f1a,25,51),(0xfee68d8ca7f46b8c37ac,26,36),(0x1c183d943d0b422a9df2,26,58),(0xe9bac4337f811cff3444,27,36),(0x4246d81e8bc52d182ca4,29,29),(0xcd6cf502e578248566a,29,39),(0x1b0e29d85adabd97c3d6,29,46),(0xac4d3acfb2fbf56085b2,29,51),(0x7c15b0fad589ac2362b8,29,55),(0xf8d9b28d332a8bb77cfc,29,57),(0x64d38a81029b3492b86c,32,36),(0xf27dd82010fe22e368a,32,47),(0x1d1c114a9239392cb9bc,33,46),(0x16a0e20626ea4163032,33,58),(0xe609f74b408300df6be,35,38),(0x5496c39499f18c543ee4,35,39),(0x10afbfdcee7be02a068f2,35,44),(0x1d2dfeb8ab7d41768d828,35,52),(0x1f9cf699d8f952b86a250,35,57),(0x1dfecd96ac508e3d264a,36,38),(0xef028e57097b1b3928ae,36,48),(0x1672c5b8493fa223f082,36,52),(0x68ca95530f9774923056,36,56),(0x6d271893d7abe8c970f,37,40),(0x2523f752f6fec11ed9,38,40),(0x10511538fc795d6e4f56,38,58),(0x2c50bdae312766dc48,39,39),(0x5c1980ce69e61beaa8,39,40),(0x8dcf7072121e13a4e6,39,46),(0x1b8ae7a4775fba47bd91,39,49),(0x4c6e853351acb0d9766,39,51),(0xb0b47a649945e35c9f2,39,55),(0xc2059fc1e324a5ede8c,39,58),(0xbef4732ea5e694a46c0,40,51),(0x8ab856ec1f2d4f2b602,40,53),(0x437c1818c54fef638cc,41,55),(0x20813c489a6bd15653d,42,51),(0x288f1c4630e4075aa7b3,42,53),(0xb8ee974b85d4892f48f1,44,47),(0x11eef8846a06b1d1e4239,44,54),(0x17647efd7476d2f87b9ea,44,56),(0x290f9955ce96c84cb5e4,46,58),(0xa664afb276cd66056ac8,47,55),(0x2fc0ef645c7824783a6a,47,56),(0x8fd500bc5f3a75f0dfad,47,57),(0x34921810728f93c2f2fc5,49,49),(0x8b7bc163dc6a4a91b299,51,51),(0x1cf67ecf1f358c62083f,51,53),(0x11efdf790ad48e0de39a2,52,54),(0x9582b58f2dd3fea3c83b,52,58),(0x1bc685b97053151eb8c7d,53,53),(0x8b16ccb6169939ed968b,53,54),(0x1c40615d10120d5de0e78,53,58),(0x468235382f648ed46535b,54,57),(0x39af2ce7ef6e32eb7f525,56,58)]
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
theorem conclusion : AffineWireTree.Solves t1033 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1033

namespace W113Vega13.C00.N1034
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1034
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1034.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2774b7bb0cc49cd7b46,0x110101021110,[.raw 2 0x35ddf57 8 0x139020104013102]⟩,⟨2,0x68b6162bbcec113f8de,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02013a020904]⟩,⟨2,0x17a92042017c8dcfdf4,0x110101011021,[.raw 2 0x35ddd7d 8 0x138022404013502]⟩,⟨2,0x26b076b3ffe45870dbc,0x110101211001,[.raw 2 0x35ddd7d 29 0x53a0a3805370536052e0128322428230421021d061c0a002d19013502]⟩,⟨2,0xcd5195e8997a4965cc,0x1000110120100,[.raw 2 0x1fd77df 8 0x12f020704013802]⟩,⟨2,0x17612aa2542782988ee,0x110101201110,[.raw 2 0x35ddf57 31 0x53a05380a370a36052e012714241e230221021f061d02160a011e1b013102]⟩,⟨2,0x3b90f5a43a2d430743e,0x1001010210001,[.raw 2 0x1f77dfd 31 0x13102053a05380a370a36052e012714241e230221021f061d02160a011e1b]⟩,⟨2,0x1137b5e5809d1897b8e,0x1001010120001,[.raw 2 0x1f777fd 8 0x131020139020104]⟩,⟨2,0x17f512597090a9f74d6,0x1000110100120,[.raw 2 0x1fd77df 8 0x135022404013802]⟩,⟨2,0x5390e709660ce1e4fd8,0x1001010100120,[.raw 2 0x1f777df 8 0x135020138022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1034.length) := [(0x47121f06334b02076bc0,3,13),(0x2ef75a1a7f9cb04609da,3,46),(0x218a2941a1809edbf4d0,6,13),(0x82c1a559d7562e3968,9,40),(0x1add9d30942385910a70,10,14),(0x48b7bae402f5e92d984,10,57),(0x5112de00008314123e8,12,13),(0x2841fe10caea3ddd098,13,25),(0x434219f7d7c41899d7c,13,44),(0x70679f4831043b366c,13,50),(0xcf4b026883d3471b1e2,13,54),(0x11520f1e87745bf34322,13,56),(0x7f37ab7a1ba037b1600,14,35),(0xa1a7b01acd6980c3750,14,36),(0x35e34a483b26796eb64,14,54),(0x7f84832d3c77d5efb8a,15,54),(0x28b6b18ce9c6acfcde4,20,46),(0x437ebc452ee04647fe,21,40),(0x8c7f606205d0c011c,21,47),(0xa334477e2bd33e84f0,21,58),(0x107dccb01c4c13e2a,22,40),(0x19e795769e539f4c088,22,45),(0x2b899078e049d1a186,22,51),(0x2d4fe2cb444e53ee51e,22,57),(0x8a9224fb2d39f307c,23,40),(0x63203a9b6cc7e5fc0c6,23,51),(0x62e1aea41cdc9a9b1d8,24,35),(0x9dfb05cbae50f46f3c,24,46),(0x34c3e6add7278913b2c,24,54),(0x26757e130d7abab97c,25,29),(0x1bfa4c19645fd318a516,25,47),(0x172b20635e87e30e896,25,51),(0x7f7afe368e6cdb0df1a,26,54),(0x5603805e6e9b876148,27,36),(0x24805d09ddd0ea7a75c,29,29),(0xc4a0436c626c9748280,29,36),(0xa20c7ebc28352e3848,29,39),(0x6273aa7864916abcf8,29,40),(0x2974d6bc42ee3e4a876,29,55),(0xc196e509df4937129ba,29,57),(0x962198c5180009db88,31,46),(0x2ae1c200d8a19450194,35,39),(0x4890ec5a8ee6d83cdb6,35,45),(0x1c626ef9933446446ca0,35,47),(0x242a745fd3ad0b3a95e,36,38),(0xc9c033bb1478e401e10,36,45),(0x61b5308f817697d812e,36,46),(0x3a80e3672423d2380624,36,53),(0x7e1037cc74f362cf3124,36,57),(0x147b98c4e60d0a5cdc5e,36,58),(0xc2941ce5da3c95a7c,38,54),(0x12785d91c52c1fc5ea,39,39),(0x70d151317c3e21539,39,40),(0x1303614deafef8a1c5a,39,46),(0x3c249ee186bbbd898b,39,48),(0x55311b6fdbca195e53,39,51),(0x13ea5159c200414b3b9,39,53),(0xacb8889e1a92dc8b40,39,55),(0x76290f38a9d90bf008,39,56),(0xe5de06426f569b924f,39,58),(0x379a5670d5eeb13f1,40,40),(0xb51e2deb4c52ee1e58,40,45),(0x18af520eeef12cb43fe,40,49),(0x1140f3209304f90670b,40,55),(0x97884e171df0fa84b5,42,58),(0x22edd43a21c1a651ffc9,44,46),(0xae1c41c9c4dbc0cb7ff,44,54),(0x22f104eac44625b47f52,44,56),(0xa68bb188d441beb640e,46,52),(0xc30eab17afdfc8d7d01,46,57),(0x2de7fd5e12ace18b80a,47,47),(0x37e35553d0f2032db7e,47,58),(0x10f7bc27ec082641cc09,50,51),(0x9883890f73aba38d514,51,53),(0x39ae00d8a1e46c86e9e,51,55),(0x1af157d6e7dc4ab53f8,52,54),(0x1ec6bad0f1266fd64cd,53,54),(0x2c9f1c6487004c4a12b,54,54),(0x2b6e37d58d9782ddb960,54,57),(0x7a10f21b5b87b37fe16,54,58),(0x11a9e9f268463139d9ed,56,57),(0xb8ccae618e732c29469,58,58)]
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
theorem conclusion : AffineWireTree.Solves t1034 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1034

namespace W113Vega13.C00.N1035
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1035
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1035.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x36b740ef619844c848cb8,0x1000100120100,[.raw 2 0x1fdf7df 8 0x12f020138020704]⟩,⟨2,0x12d2052d56255fbe63a19a,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12f0201380135012d020608]⟩,⟨2,0x939e5426afd091acdd98,0x1000110120100,[.raw 2 0x1fd77df 8 0x12f020704013802]⟩,⟨2,0x848036fae48e1e98b4e46,0x1001010100210,[.raw 2 0x1f777f7 12 0x135020138012f012d020608]⟩,⟨2,0x5b14e509b9c7d003112c0,0x1001010100120,[.raw 2 0x1f777df 8 0x135020138022404]⟩,⟨2,0x27c2bcf3e0568bd387a6,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020139020a020606]⟩,⟨2,0x236edd27172a5e8cddf64,0x110101021110,[.raw 2 0x35ddf57 8 0x134020a04013102]⟩,⟨2,0x3982933839e09a18dd17c,0x110101201110,[.raw 2 0x35ddf57 25 0x53905370536052e01270a241e230621021f041d1915013102]⟩,⟨2,0x9839b235f8dd1c32fa148,0x1000100210100,[.raw 2 0x1fdfddf 35 0x12f0202933903a93819377d334b2e0c28082703f423501f281e3c1b2819141604bf1b]⟩,⟨2,0x2d29f18bcfe267224fa50,0x1000110100120,[.raw 2 0x1fd77df 8 0x135022404013802]⟩,⟨2,0x981ac91ec10e34ecf8bca,0x1001010210001,[.raw 2 0x1f77dfd 25 0x13102053905370536052e01270a241e230621021f041d1915]⟩,⟨2,0x3a028fb5ff2bd08120d1a,0x1001010120001,[.raw 2 0x1f777fd 8 0x131020134020a04]⟩,⟨2,0x28ae8b178d5d9acb2f0b0,0x101111200,[.raw 2 0x3fdd57f 23 0x13702053805360a35052f0a2d021d0216020e040d0f13]⟩,⟨2,0xa00fad9715c88bc69b8a,0x110110201100,[.raw 2 0x35d7f5f 14 0x133020a0401390138012f020608]⟩,⟨2,0x2fd49125c5a2801502ef0,0x10100211100,[.raw 2 0x3ddfd5f 32 0x12e026e3973361433463001285a231c1f101e121d361906122c0e1a0d01dc1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1035.length) := [(0x11589427e3af6c8f163d70,6,13),(0x4eaccc66cde08ff96ac9ec,7,29),(0x21f05dc8d270c7cfcedc8c,10,13),(0x15f952a3f7e81c81714ea8,12,13),(0x14474e83392cfb9879695dc,12,35),(0x63bec8bd7a574186400c8,13,36),(0x8f84af13c03ff7e6b1b6,13,40),(0x13971719c9986aa9ee88aa,13,44),(0x2540dc7130b9e4ce77bdce,13,54),(0x4973e2976f29d16c891bc,14,21),(0x3018e1eec61c5d8aa94a0,14,36),(0x2cb499fcfeccce7dc7a44,14,39),(0xca6dbc1416425b8d51e10,20,46),(0xdb14e1c6fcd946b8cc8d0,21,45),(0x525e9b36f92219b4235c,24,29),(0x23936287189d565ff6264,24,32),(0xfe5372a231f4d4cc83430,24,46),(0x8f57dd741b820b8b18034,24,54),(0x26d87d875cd822a7bd954,24,55),(0x278f3763ee5f2ed01dfc74,24,57),(0xd327162d7f448922fb830,25,57),(0x80e419e6a92997b767afc,26,36),(0xacd135a730e061f4ff51a,26,54),(0x52009b6e6f0394a3dabfe,26,57),(0x171e24c9766d7258fae58e,27,55),(0x357d52ee1fbe61a89003a4,27,57),(0xe3097bbb2a58056b005c,28,45),(0xc561248ebfbc6c78761e8,29,29),(0x40e90b73070affe3c5c4,29,38),(0x11de7861b2b4974914836,29,39),(0x13717731e7961badfa7c,29,40),(0x124da012ded1b3dfbfd9ba,29,46),(0x112094fdf9d38ffb64d6fc,29,51),(0x81cc467c665507871b6ba,29,52),(0x35e67d79269eb1a18e26c,31,31),(0x864b8c65f8b0b37aaa96,31,39),(0x117d1a5603994653428bc0,32,36),(0x7d68e4928ae292aa3df6,32,39),(0x1a4079bf3fbda211173538,32,47),(0x2d07d8e85fead515b9b38,35,39),(0x2dcb95dde32012270527f2,35,44),(0x2e6d34ecf0a31e5d88ed94,35,47),(0x6e59e1e8530745bd33e92,36,38),(0x1c086d9dc8b6db3a68ecd6,36,53),(0x224a0b46c7e922f1cdf978,36,55),(0x1111822c15e7d5864eb4fa,36,56),(0x26d21da34902d423d6b9,38,39),(0xc87d8a46c6126189a74,38,40),(0x43f70a7ba5b7933aabac2,38,57),(0xfa9193ade358697bfa2,39,39),(0x41201269e06d940169ab7,39,46),(0x5276125a3bfc17ab1674e,39,51),(0x170d4ade5cb8fc4242017,39,53),(0x3b25c55a749a376b34eb3,39,55),(0x58ed2ffc1b72a41d187c9,39,56),(0x1c30c5d39d0a9506f0c5c,40,45),(0x4497c7449f09a742a29ca,40,49),(0x21bac92a40a12ea7f59fb,40,51),(0x34ed146c2e4729b3e1001,40,53),(0x4fd8bbdaf10d2673e5c16,40,55),(0x4288aedf38c75c4a4a0ba,40,56),(0x14b666e927f6022881dc7,42,45),(0x2ece472c5d5d6ffac84845,43,47),(0x1c3e138f9289e569564ff6,44,56),(0x2e726d142b47aac3283f09,45,45),(0xc74c8dfd4b5e4f0f3df20,45,46),(0xe849f837319cf54935916,45,51),(0x5205159af177777ad71f42,45,54),(0xd91294d5a0f8e2fd745c4,45,55),(0x32e3788b42b7a13d753fd,47,52),(0x541d8949290f65a69394db,47,55),(0x35a592bfeed1cac0180325,51,55),(0x273e2450b75de3cd8e7d80,51,57),(0x7adee3c4760cf96299f2b,52,54),(0x47bbbdc240470ed8c6358f,53,54),(0x3482673bdb18ded2b64c4e,53,57),(0x28531da22567ca32907977,54,56)]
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
theorem conclusion : AffineWireTree.Solves t1035 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1035

namespace W113Vega13.C00.N1038
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1038
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1038.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xa72b6143142319f524,0x110101020110,[.raw 2 0x35ddfd7 10 0x1390201040131020304]⟩,⟨2,0x625c2478fe59ca9410,0x110101021110,[.raw 2 0x35ddf57 8 0x134020a04013102]⟩,⟨2,0x8e65d0bb1838096368,0x110101011201,[.raw 2 0x35ddd7d 10 0x1390203020006013502]⟩,⟨2,0x174427000a023f44ca,0x110100021110,[.raw 2 0x35dff57 12 0x1370134012e060131020604]⟩,⟨2,0x12628222bd8c67710dc,0x1001010100210,[.raw 2 0x1f777f7 10 0x1350201390203020006]⟩,⟨2,0x6497bad155e8d1680e,0x1001010101210,[.raw 2 0x1f77777 10 0x1350203040139020004]⟩,⟨2,0x11985445ce06fd311f8,0x1001010120001,[.raw 2 0x1f777fd 8 0x131020134020a04]⟩,⟨2,0xf33b038b5ba2ef96cc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b020137020604]⟩,⟨2,0xc2d46a3b9643febe94,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020137020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1038.length) := [(0x381d81e53c617667b94,3,13),(0x149099d5756d6eed32c,3,15),(0x1a408f28ab1f35c82b4,3,16),(0x85f85c1cc716fa03f0,3,20),(0x3f6ea9e74ac6d671530,3,33),(0x53d56744048f7b6142,3,39),(0x10b3765a627acad77f8,3,40),(0xf4f970ea2e9d39464c,3,41),(0x1afa487d33ec71af37c,6,13),(0x3983a2330a6eae20f8,6,15),(0x6877574aa20eddd308,6,32),(0xa44efc8ff3951ac102,6,38),(0x564d1b1f97e1682eb2,6,40),(0x72665ad5a9fdc429ac,9,39),(0x14a27c954df2a1f3b9c,13,29),(0x7d23e1544ca4efbccc0,14,36),(0x2150b42c9852661764,14,39),(0x3030df41d23d0a382f2,14,55),(0x587d773cea97b11d5c,15,54),(0x1349be6c7a459624db4,18,36),(0x8b39f90f0884fee4a8,21,31),(0x3bbba62365605a0ce0,21,45),(0xe25d2b58b57d5cc41a,21,56),(0x290ac7892e2f6d8972,21,57),(0x11e92ac88d0dae4c4,22,29),(0x27ecced161da8783bd0,22,57),(0x1439426096200bb93dc,23,35),(0x979a9e9380b668ac90,23,36),(0x10bfbb4eb3d73c49218,23,56),(0x20c48258c67f1439b1a,24,54),(0xd4a289f4cce52b47a,25,39),(0x1796c88b1cd0370e78,25,40),(0x3359be7640892da2f4,25,56),(0xf9e375cddae248854e,25,57),(0x141c08fd7effbd29a0a,26,54),(0xb22ad5b6e497e3cb24,26,55),(0x99ca5bd09db6648c02,27,54),(0x4b316845d2579126da,27,55),(0x2b8fd72daafacb8f12,28,55),(0x7ae4dfd3d0e54cb304,29,33),(0x11d4dfd5e2d966edc38,29,35),(0x2e3aca5f9f42c65268,29,39),(0x2ed65f0cbe3878af548,29,44),(0x64e72b5054db44c65c,29,46),(0x4643ea1a7aba9360b6,29,52),(0x4e7cc7fa6cb457a05b8,29,57),(0x1ee603d252c20fa952,30,50),(0x185b4be00b6e0b7d45a,30,54),(0x10b2dfde191a229fc,31,40),(0xb933f73624eec0d02c,31,45),(0x163031f73209c2f5aec,31,46),(0x2dc4f9b788e8caeb7a,31,54),(0x908e7ba1a347dc10a0,31,57),(0xedc678f194acefefc4,32,54),(0x33aa30e6bacbcbc0c28,33,36),(0x9d9116591546d966d4,33,57),(0x11177f0f2ca2fb5cc2,35,39),(0xa1ace16f44127c650,35,40),(0xfca7a2a5794c9b5c1e,35,50),(0x16f90777c8dd56cc0f3e,35,57),(0xf3c4f0c585ff17332,36,38),(0x8273c4741a81df6fe0,36,40),(0x76aaf8a24b89f293aba,36,44),(0x1c348177445f55e7342e,36,57),(0x3c8d277a9edc99aa39,38,54),(0x3436a3697696bbadf8,38,55),(0x97a9e739c1a9ed887a,39,46),(0x3806734784fc8e83a,39,49),(0x6e98ae4be2a4ee8c5b,39,53),(0x20d0c078eb65a9f8d7,39,57),(0xccafed04aa2e0eece,40,44),(0x6f9778060519d8ebe7,40,49),(0x2ac9dc8e1a77610e6d,40,51),(0x3620afbf419654b58f,40,57),(0x2e9d772cbc45ce09a98,46,46),(0x7fc334fad468c07a97,46,50),(0x2e9d772cbc45ce09a98,46,54),(0x17f1f008b7a36701585,48,55),(0x1ba2a58133ab4ccb2ea,49,56),(0x19358e3fe735980917e,53,55),(0x7e2b5657476a953013,54,56),(0x162a4b4fce282f61656,55,56),(0x4bd92a6b3e3ba9c8c89,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1038 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1038

namespace W113Vega13.C00.N1040
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1040
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1040.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x28359584c35332e108,0x1001020111000,[.raw 2 0x1f7f57f 23 0x13a020538322f012932232a1f021d101b040e080d6413]⟩,⟨2,0x4b352e8ec4db0a18aa,0x1001010121000,[.raw 2 0x1f7777f 21 0x13a023c2f01293c232c21021f021d161b0c0d7311]⟩,⟨2,0x66c0cba1519aae9392,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b020137020604]⟩,⟨2,0x4bd043b8e291c9cd86,0x1001010120001,[.raw 2 0x1f777fd 8 0x131020134020a04]⟩,⟨2,0x51e5512ee88406245c,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c02053a05380a230221021f021d020e020d0a11]⟩,⟨2,0x3a53ecfd55ea132a0a,0x1001011121000,[.raw 2 0x1f7577f 23 0x13a02060405380a3705350a2f052d0a230821021d0f11]⟩,⟨2,0xe97c3dfc8794b09ca,0x110100210100,[.raw 2 0x35dfddf 25 0x5380a3705350a2f052d0a2302210620021d0f130139020604]⟩,⟨2,0x47f3bd24787928076c,0x110101210100,[.raw 2 0x35ddddf 25 0x538322f012932232820021f021d101b040e080d6415013902]⟩,⟨2,0xa7268aa884358d620,0x110100021110,[.raw 2 0x35dff57 12 0x1370134012e060131020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1040.length) := [(0x69c3c4cbda4b7d738,6,25),(0xab57d1f7204c27faa4,6,30),(0x662fa9bc280d31fbf6,6,41),(0xdd25279ff30c1ea0cc,6,52),(0x343188f966295c1df8c,10,33),(0x30cb210b310bedea18,13,35),(0x34a2b7451f2955cd16,13,46),(0x4393051f8c76c10f86,13,58),(0x11548948b7fdfab0bc,14,21),(0x4cd9685d9f24b5192c,14,29),(0x122c9a55e94f019ab8,14,39),(0xca0d3a1c4ed0c39d4,14,40),(0x494b44a76bcad2b714,14,47),(0x2e4c5d215172cfcb2a,14,54),(0x499ccbde9fcb569e64,15,29),(0x1b16b8fb328678dc98a,15,54),(0x81f699ad057e0682de,15,57),(0x2da50b0147757555ee,17,47),(0x7bab5ec49c33b2ad30,19,29),(0x6e711ad414795d7dc8,19,46),(0x6d395f5a4446ce708,21,21),(0x2d647ef5f5a1bf2a78,21,27),(0xfac5b6b216e7e30de6,21,45),(0x3bb71d2f1c930f1542,21,47),(0x51662c13f82fe0aca8,21,53),(0x4d3617c0737674f352,21,56),(0x2ba1863fa8433aebb0,22,46),(0x1a12a1915490728e2fe,22,47),(0x4349d44e9839c98ed0,22,55),(0x88e8e993871241627e,24,57),(0x2b8d8d17078ea3d34,25,29),(0x11dccf07ce35030d7c,25,46),(0xfab0e56f2ef56d6b02,25,54),(0x18fca1132daa0495c4,26,29),(0x73ddfc2a4f92ec528e,26,54),(0x15db88baf03642e546e,26,57),(0x3259c6614e2c10924,27,39),(0x16b5ce93900dbc5b864,27,54),(0x6e2ea2b7883e6bd358,28,46),(0x12d3294afdc3546ecc,28,47),(0x320e92e5fc685c0ecc,29,30),(0x3c085112edeeeec3c8,29,32),(0x7fb9b9e30475129d00,29,33),(0x99cffe1617904a55a,29,41),(0x10d4a328920cdb2e84,29,42),(0x4f3cc9fa9b3ea7830,29,52),(0xa9654c9cf2f6c31842,30,46),(0x503fef9b74f47834a6,30,54),(0x6e459f7e7bd43e00f4,30,57),(0x1902fca799613b1a9a,30,58),(0x3c9d0c2ff977b34be,31,39),(0xa14d7d8769a4c8196,31,40),(0xde74ef0e0119d5f078,31,57),(0x5d1969a212bba54916,32,46),(0xa04a4a72d3399894f0,32,54),(0xc5fa31f2072843c538,32,58),(0x140ce4c3016ca2df1c8,33,54),(0x10a60e4d2706c21cf64,35,36),(0x3231341d284a46de5e,35,39),(0x1c1c00179d4765e7934,35,44),(0xc18662541b3ea561a,39,45),(0x1820d826ba7f1a9633,39,46),(0x8f1c872f2a6713139,39,47),(0x53ce6b44052142502,39,52),(0xca20df65f809d3a40,39,53),(0x7652568bbfa761d66,39,56),(0x154289e8f96348b9d6,40,45),(0x7ca3171d37efc96a5,40,52),(0xe05b2a73fe166c149,40,53),(0x1c692e64613870a88a,40,58),(0xd737e792392b92647,41,46),(0x560195294e58799336,41,58),(0x40799f4a8257f5c80,42,54),(0x3ff7470e43bb90c465,43,54),(0x10d3a25aaa243aee11c,45,56),(0x189b21babd35d8a509a,47,48),(0x1a203ca458d53047dd7,47,54),(0x3c65432588201d04e5,52,54),(0x10261c104cd02a452b9,52,57),(0x6465a723a10ef67df1,53,57),(0xed9fb3d3201d717b6b,55,55),(0x133ad929fc44c421ad3,56,56),(0xbfd45665ba818d2e62,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t1040 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1040

namespace W113Vega13.C00.N1041
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1041.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,86161,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b020137020604]⟩,⟨2,0x75892,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020137020604]⟩,⟨2,0x20960,0x110101201110,[.raw 2 0x35ddf57 29 0x233a28390f34052f0f2e03271e2446230a211020021e081d5f19013102]⟩,⟨2,42333,0x1001010110002,[.raw 2 0x1f775ff 8 0x13102013a020304]⟩,⟨2,0x25c03,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013a02]⟩,⟨2,0x18e5d,0x1001010120001,[.raw 2 0x1f777fd 8 0x131020134020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1041.length) := [(2434,0,0),(3646,0,1),(5391,0,2),(3305,0,3),(3108,0,4),(4661,0,5),(3650,0,6),(3788,0,7),(3570,0,8),(4509,0,9),(4953,0,10),(3962,0,11),(4213,0,12),(2530,1,1),(4229,1,2),(3583,1,3),(4090,1,4),(3909,1,5),(3972,1,6),(4322,1,7),(4830,1,8),(4007,1,9),(2391,1,10),(3206,1,11),(3435,1,12),(2220,2,2),(3901,2,3),(3382,2,4),(4250,2,5),(3894,2,6),(3503,2,7),(3527,2,8),(4077,2,9),(4980,2,10),(4277,2,11),(4070,2,12),(1363,3,3),(4244,3,4),(4533,3,5),(0x744824,3,6),(4822,3,7),(5761,3,8),(4939,3,9),(2088,3,10),(3003,3,11),(3277,3,12),(0x29e878,3,35),(0x6d5cc,3,40),(0x298ba2,3,57),(0x4eb4ad,3,58),(2411,4,4),(3842,4,5),(4316,4,6),(4799,4,7),(5030,4,8),(4171,4,9),(2913,4,10),(3768,4,11),(3988,4,12),(1965,5,5),(4247,5,6),(4153,5,7),(4091,5,8),(3981,5,9),(4644,5,10),(4319,5,11),(4098,5,12),(2339,6,6),(4312,6,7),(4514,6,8),(4199,6,9),(3513,6,10),(4070,6,11),(3807,6,12),(0xa1883,6,13),(0x7b4a8,6,29),(0x4b4591,6,35),(0x31126a,6,36),(63542,6,39),(0x49174f,6,44),(0x9753c,6,52),(0x1e657b,6,55),(0x2f5941,6,56),(1874,7,7),(3254,7,8),(3788,7,9),(4627,7,10),(4780,7,11),(4567,7,12),(1128,8,8),(3337,8,9),(5347,8,10),(5464,8,11),(4907,8,12),(1891,9,9),(5318,9,10),(4847,9,11),(4551,9,12),(0x52eeb,9,29),(29320,9,40),(2194,10,10),(3331,10,11),(3930,10,12),(1691,11,11),(3709,11,12),(2041,12,12),(0x34ea2,13,29),(12730,13,40),(0x6ca38,13,54),(47769,14,29),(62312,14,39),(0x4dc41,14,54),(0x292b6,19,46),(0xb762b,20,46),(0x76582,24,54),(69425,25,54),(0x3961a,28,36),(0x42e9d,28,55),(0xc9935,29,35),(21303,29,38),(0x705ff,29,47),(4672,29,49),(0xe7061,29,52),(0x28a36,29,56),(21518,32,39),(0x4c4d1,32,47),(0x5ae0e,35,35),(0x3c944,35,36),(0x24cb9,35,39),(93363,35,40),(0x81c02,35,57),(0xdbec7,36,46),(0x7d71d,36,48),(47,38,40),(71708,38,57),(26258,39,45),(12338,39,46),(35478,39,47),(91567,39,52),(13252,39,56),(4608,39,58),(75448,40,44),(8614,40,48),(257,40,49),(2963,40,52),(42801,40,53),(67038,40,56),(0xec352,44,46),(0x1f87ac,44,57),(0xc8cc8,45,54),(0xe5e41,46,48),(0x52d6b,46,50),(0x1c5054,46,52),(0xa834c,46,54),(0x11f61a,46,55),(0x163df4,46,56),(0xc191f,46,57),(0x10e7ec,47,54),(6979,47,56),(0x9a2ff,48,57),(0x215ea,49,54),(0xda8ff,49,57),(0xcc2f5,50,58),(0x1ac5a8,52,54),(0x2a5a96,52,57),(0x25c20a,53,57),(0xed232,54,56),(0x222731,55,57),(43204,56,56),(0xc757f,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(10077,![2,-2,2,-1,-3,-1,0,2,4,1,-1,-2,-2]),(815,![24,-15,16,-10,-25,-14,-4,22,40,6,-10,-20,-16]),(215,![17,-11,11,-14,-13,-5,-25,-3,-11,3,40,7,20]),(858,![40,-20,27,-10,-33,9,0,-5,0,9,24,-2,-8]),(1355,![11,16,-2,40,4,-14,0,-13,-33,-22,38,26,16])]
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
theorem conclusion : AffineWireTree.Solves t1041 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1041

namespace W113Vega13.C00.N1044
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1044
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1044.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1e9bbcaf8a7ca0a6a2e8,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020137020604]⟩,⟨2,0x893a28647b209612930,0x2000100110100,[.raw 2 0x3fdf5df 10 0x12f0201370206020306]⟩,⟨2,0x136a222714b9e57b8ac,0x110101021110,[.raw 2 0x35ddf57 21 0x5382334232e01270621021f021d0c0d3c11013102]⟩,⟨2,0x120aedf22b66e909982c,0x110101201110,[.raw 2 0x35ddf57 23 0x5380f360534142e01271e23081f081d06191e13013102]⟩,⟨2,0x7efcde2ce81b063f292,0x100100111200,[.raw 2 0x37df57f 8 0x12b020139020604]⟩,⟨2,0xeda735958981a0a7646,0x1001010210001,[.raw 2 0x1f77dfd 23 0x1310205380f360534142e01271e23081f081d06191e13]⟩,⟨2,0x158434fd1e46af167b7a,0x1001010120001,[.raw 2 0x1f777fd 21 0x1310205382334232e01270621021f021d0c0d3c11]⟩,⟨2,0x1e51e56887ca99d0f49a,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x850639c7b3986f4da56,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x13a02012902b62314200a1e481d0a1c141a0a160a130a0e0a0d01cd17]⟩,⟨2,0xa219bc6e64d9dc97ba6,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13902013002]⟩,⟨2,0x33dfaa8f69834bc399e,0x102101111000,[.raw 2 0x37dd57f 6 0x13002013902]⟩,⟨2,0x9367f467286bbcbe530,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1390224022306013002]⟩,⟨2,0x4aaf9928dc2231db812,0x101101211000,[.raw 2 0x375dd7f 10 0x1300201390224022306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1044.length) := [(0x440fad18070c841c9c14,3,15),(0x2d21f328066d5ca7d96c,3,19),(0x6da929f9fb5c8c6dce04,3,26),(0xd03ba0cdee2aa393bfc,3,38),(0x7f6b02df8a4769687a6,3,40),(0x8ff7e215df54b84a7ce,3,41),(0x4dc6f3e52db70076d4,3,42),(0x13be261a265dd63a3984,6,39),(0x976547d1768306c0a5ec,13,35),(0xe64063774f707803d6,13,48),(0xde01db54f3547906dde,13,54),(0x24cc4c7558c8c042ed86,13,56),(0x285c0fba00a78623b92,14,39),(0x170fb7e1203b30ceb97c,14,55),(0x41ab6c791322a3a21cf4,15,35),(0x115cc62ca1bca7982fc2,15,58),(0x11770a3e6ac005463d4e,16,46),(0x1daa9e37d70b1929a15a,16,56),(0x9ec03e70c497bcc1148,17,29),(0x1cb81e9b80c52306fde,17,55),(0x179fc248a42b8dfa7390,19,46),(0xac140e5a44c2030809c,19,52),(0x2387a7513116985eb1a8,20,35),(0x4223624ea28ca22ff5fc,20,46),(0x105d0b31bd45505a1372,20,51),(0xaa46db7e7952afb6aa0,21,29),(0x29f84489cd25c8137a8,22,45),(0x2e286471fcd3b2a41488,22,52),(0x4a2d817dee97b0d436b0,22,57),(0x3dac8b1b3faf5636e338,23,49),(0x5d9a7dbb64e4ba763c4,23,51),(0x819516cb4e37b8d26ae,24,51),(0x41cccf7f765435003040,24,54),(0x1cff45d69495c970fe0,25,25),(0x5b8a18359dadd859dc4,25,31),(0x1e2eb567ac2431e5a7f2,25,47),(0xea0b4aee6aae1aaee7c,25,52),(0x5e9cc912fac330f6278,26,29),(0x40769f4492ca5a0a0b2,26,58),(0xb71925c6897510d3e4,27,39),(0x141ce16bcacdcabc1b60,27,55),(0x34f72de38e3d746eeb0,28,52),(0x1dcd3b893cfc1c00ad34,29,29),(0x365c5c7683149043e288,29,32),(0x137f9ae217134c19c48,29,38),(0xf1c96b8e1cde43ec2e,29,39),(0x26b0ba743c4b252cc1fa,29,46),(0x1e1101cf15b6fa5144e4,29,48),(0x30fff89145489180d5fc,29,52),(0xdcbc1df82321cee5f02,29,53),(0x233558493032245b0150,30,46),(0x4dc9476385363ab7626,30,47),(0xb3fbd61d2f0e543ef5a,30,52),(0x1f1d4fc1687c177c8dc,31,31),(0x74b29c566913486548a,31,57),(0x5dbebe377301be3944,32,39),(0x1278785376a521945186,32,56),(0x1ac29c87afc008d05aec,32,58),(0x182549e41cae3ddc4f9c,33,46),(0x22e7e848cbe659027438,33,56),(0x16cb5f0fc291ba4e458,35,38),(0x1c357fff97ec465ce810,35,39),(0x84bbc247846d595c68,35,41),(0x9292db59870ce96ff9f,38,58),(0x2c2ceac5d9a8b8b9e8,39,47),(0x96e8d1abbd5137bda36,39,52),(0xa13329b8d7316e27f5,39,53),(0xf8d350f9f48d5abf38,39,57),(0x546f9e8f1c822f0fdb,40,49),(0x2e31b31fdfae5e3085d,40,51),(0x4c4388b8831a01f874,40,53),(0x1f1975fa1fdabfd2da9,41,52),(0x51ccd6c6552ea2b1332,41,53),(0x27b646e621137a30156,42,46),(0x3279a239d3aa379caad,42,57),(0x72b153164919225e076,42,58),(0x34c6c5d75b93a725632,45,55),(0x1dfc9ce3a7965342fd5c,46,47),(0xb25ce02032d9f4595b30,52,54)]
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
theorem conclusion : AffineWireTree.Solves t1044 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1044

namespace W113Vega13.C00.N1045
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1045
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1045.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xe46f2e1b838294f2dfc2a,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c02013a0135012d020608]⟩,⟨2,0x4f374fadb56d70a4d8868,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c02013a020704]⟩,⟨2,0x429e3e2f8b70e62279bc58,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020137020604]⟩,⟨2,0x96b2cb16eacc548c0aae6,0x1000100110200,[.raw 2 0x1fdf5ff 14 0x12f02013a0135012d020602030a]⟩,⟨2,0x104d5002d263eaf960f16,0x110100021110,[.raw 2 0x35dff57 12 0x1370134012e060131020604]⟩,⟨2,0x273e34b11c43b3a4565f24,0x110101021110,[.raw 2 0x35ddf57 21 0x5382334232e01270621021f021d0c0d3c11013102]⟩,⟨2,0x940bc850482fe8e093f22,0x110101201110,[.raw 2 0x35ddf57 23 0x5380f360534142e01271e23081f081d06191e13013102]⟩,⟨2,0x1b031f33ab0ca8f5ba05b0,0x1001010100120,[.raw 2 0x1f777df 10 0x13502013a0224020306]⟩,⟨2,0x10df800dc43adfaca0d198,0x1000110101120,[.raw 2 0x1fd775f 10 0x1350224020306013a02]⟩,⟨2,0x6dbb81c1bb20ca18eb340,0x1200110101100,[.raw 2 0x1fd775f 8 0x133020c04013a02]⟩,⟨2,0x1008a9126aeb951bfa3b94,0x110101010021,[.raw 2 0x35dddfd 10 0x13a0224040135020304]⟩,⟨2,0xc05da3f7ded87572fa27c,0x110101011201,[.raw 2 0x35ddd7d 12 0x13a012d012c020608013502]⟩,⟨2,0x2803fe610f4670ddc6cf4e,0x1001010210001,[.raw 2 0x1f77dfd 23 0x1310205380f360534142e01271e23081f081d06191e13]⟩,⟨2,0x3dbc0e2c341b7bcad0f6a,0x1001010120001,[.raw 2 0x1f777fd 21 0x1310205382334232e01270621021f021d0c0d3c11]⟩,⟨2,0x23c3c581fb59d00ceecd9c,0x1001010101210,[.raw 2 0x1f77777 14 0x135020304013a012f012d020608]⟩,⟨2,0x6830ce01210b3ac7c0468,0x100100110200,[.raw 2 0x37df5ff 14 0x13a0133012f0601390206020306]⟩,⟨2,0x50588060a3fe80c8fdc26,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13902013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1045.length) := [(0x2e6635b68c3d13ee172ec8,3,13),(0x41fc14cf5d10f35b8b162a,3,38),(0x4b78d6f599f976156b436,3,39),(0x4ed971d402e7c93a7f718,3,40),(0x2efe5dd7c1fbb856b00bec,6,39),(0x138a9101541671f591720e,6,40),(0x9c1066279e697a1052cc0,6,41),(0x6d5afa851cb5ba5ebc98e0,13,56),(0xa21f6567dd256bbaaf782,13,58),(0xe6fc80e5d251ea058dd28c,14,35),(0xa231744989576d5e16c130,14,36),(0x2ce15870c42b3cfe94724,14,39),(0x1a0d8bebd702160fde665e,16,56),(0x3f9e362d0543bc0262cb70,17,36),(0x3b611696941d4e8e841ac,21,45),(0x4e072085e6eff6aa106490,22,45),(0x6ae9ea762fe1711b56d3a,22,57),(0x9e607cc45724c6dba05c,23,40),(0x179fb235a90e4b54f73b0e,23,45),(0x5fbf601d83786e605de1a4,23,49),(0x205f48ba1c8ffa8f147efa,23,51),(0x424bbafe86d717a58a313c,24,35),(0x872588444fc2f9eaa62f28,24,36),(0x1fe594839904286b24404,24,40),(0x29b77aae2f9535f2dbf4ba,24,54),(0x5dbd7fe9028a9f7958c8,25,38),(0x146cf09bf3a4ba71f4951c,25,47),(0xc40511c183566c26b7b2,25,52),(0x81513c52066d625ecf0400,26,54),(0x32fd4023506fbba5f11c4c,27,36),(0x1430261f3aed67815122d8,27,46),(0x14f1009812b204ce06f3b6,28,47),(0x4e6b30cabf75e5a53d34,29,29),(0x8e0ddbad0bd65a642f88,29,32),(0x980b7ebb78ea6916fd02a,29,38),(0x4871676c91bd89719c4ed8,29,46),(0x6a5238e6ecc1891cc714e4,29,52),(0x16a98ab78adaff769e11fe,30,56),(0x4155a7a9123d766addccf6,31,45),(0x332c5f75449fb9d02166bc,31,46),(0x24dfb1e8cc05c122194200,31,47),(0x348de664b38ff06e0b39ca,31,57),(0x1ee5b2758ecf3709db95604,32,36),(0x2096bd001700850154996e,35,38),(0x1436143e9b2707d700a1ac,36,38),(0x1671a652772f29c032bee7c,36,52),(0x5e4bfe73e2b2fdab5710,38,39),(0xd1469cd79f1395a17778d,38,54),(0x43aef39fffe63cacadb29,38,55),(0x13975deef1ffa0bf5836,39,39),(0x188ce203960aa819fe7332,39,46),(0x106487557d81613a878052,39,51),(0x157c55e5fcc5d860568335,39,53),(0xd04b6f2da0015b183801d,39,57),(0xfcdea7174f1b236daaad3,39,58),(0x2ec330864c595f81948ed,40,45),(0xb18d100029c608b650700,40,49),(0x1e4e5ed8b54ab0983e606,40,51),(0x2ecec16cf6032f0b8e332,40,52),(0xef87754c061bf5b16e1336,44,46),(0x74e89bf43aeb61f4e7ca92,45,54),(0x150ac976686fd428557254,46,46),(0x5032425ea1830e356e59f7,46,50),(0x463f00c1baea1226f099f,46,54),(0x232693aeebb69ac6453e01,46,56),(0xedb36641d5050ddc56a00,47,47),(0x1edc4463278b5a9407b694,48,55),(0x45febed5f034c49bb34ce2,49,49),(0x205c02eaba44e10b7a2ab0,51,54),(0x2f244abfe6279209fe49b,51,57),(0x454e275d025f5373d90365,52,55),(0x15dcac342366d3f2b6d29e,52,56),(0x3be9d48d0dbb2bb5188dce,53,54),(0x8479dec3860e4d7722c9d3,55,58),(0x77ea5ce503782b953c5cd6,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1045 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1045

namespace W113Vega13.C00.N1046
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1046
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1046.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xbeb6f651dac866db1ba,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b020137020604]⟩,⟨2,0x7b72a9d40500a7596533e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020137020604]⟩,⟨2,0x141b82cbd908ade20d6b6,0x110101211001,[.raw 2 0x35ddd7d 28 0x7d397d387d317d2e0429012832243223321f0a1d321c029317013502]⟩,⟨2,0x335c31ca280cee9ebfcfa,0x110101021110,[.raw 2 0x35ddf57 21 0x5382334232e01270621021f021d0c0d3c11013102]⟩,⟨2,0x588698e78a431e1b1282,0x110101201110,[.raw 2 0x35ddf57 29 0x37391e3819361e351e2e01270821021f141e161d0a160a156919013102]⟩,⟨2,0x531001c1543ac98596902,0x1001010200110,[.raw 2 0x1f77fd7 28 0x135027d397d387d317d2e0429012832243223321f0a1d321c029317]⟩,⟨2,0x1a48f67ed5e6ccf6fa5c0,0x1001010210001,[.raw 2 0x1f77dfd 29 0x1310237391e3819361e351e2e01270821021f141e161d0a160a156919]⟩,⟨2,0xb24ab57069ac4e39268c,0x1001010120001,[.raw 2 0x1f777fd 21 0x1310205382334232e01270621021f021d0c0d3c11]⟩,⟨2,0x34e5a19a47af4aad1640,0x110100201110,[.raw 2 0x35dff57 25 0xf3905380a3705360f350f2e041f041d02160f130131020604]⟩,⟨2,0x1045cc9c27fe194efd89e,0x200101111000,[.raw 2 0x3fdd57f 25 0x139021937052f052e0a2b0221021b021a021802160a0e2315]⟩,⟨2,0xb1b5380394ec41494714,0x1211010000111,[.raw 2 0x1d77fd5 25 0x1937052f052e0a2b0221021b021a021802160a0e2315013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1046.length) := [(0x8bf2f024f201e1c298e14,3,15),(0xf0e22953a74b7441bb8d4,3,16),(0x63459b96e275348dbd69c,3,17),(0x7ad26c3e86d47b3ed0b80,3,26),(0x94d7ab1935c79def5d988,3,29),(0x1a78a6231006af2143308,3,39),(0x105ed3d12563f60fee470e,3,55),(0x31f3b966cf6ae4437c2de,6,40),(0xdb17aa32c49a7bf189c,13,25),(0xb5f0dddda3af2bed3fd8,13,29),(0x2afce1818b7808346910,13,39),(0x24d63152e341a3a7ee086,13,55),(0x6a2a5713843fd846ee642,13,56),(0x24edde3dd4a1446cbf914,14,31),(0x1000dbaceb9c7cbf3ce06c,14,36),(0xf3ad51640b9b435ce09e,14,39),(0x7c9cf433e711b32124298,14,55),(0x5b476c4d1edb0dd22ef28,14,56),(0x36dbddc9c695bc86ceb40,17,36),(0x55d98ba5a3e8d9903c77e,17,57),(0x2e2e5a92d96d0b1935b60,20,52),(0x6e81bf1d5e88a5705072,22,38),(0x106f23f02bdd0f30da8fa,22,44),(0x322dce4fd89a205acd0b2,22,52),(0x5a9b75bb5e7a3639a0c98,23,45),(0x11c15aaec6835ccb0d6ee,23,47),(0xfd215a50f1631d0b40a28,24,36),(0x2e7539acbd16cc39b8c,24,39),(0x3011bac5aedea449e97fe,24,50),(0x348acc1fe45ded2c33f48,25,47),(0x1699980cb56f7d0590f00,25,52),(0x64567fd2b935243f98db4,26,55),(0x3ed7ff53c214a2fdd5774,27,36),(0x365598f18acc72b9ecaf6,27,57),(0x21e6bf8d84b935bcc93e,28,40),(0x14ef165ccf2e136ad635c,28,45),(0x852ea92fd8323f49e888,29,33),(0x50b63f73fe0002778572,29,38),(0x26d2e0e7c2bdc7e71f5e,29,39),(0x2d4ad7c83d8f748e29b8,29,40),(0xc23f6be87ebc98a199842,29,46),(0x4d746b51069e87fb9ec0e,29,52),(0x1fc2d2b6c7917f5c06d1a,29,56),(0x3f413c352b9fd516e6bba,29,57),(0x1be5bdc088aa4821f34dc,31,45),(0x35d1104bf3d8182666d06,31,46),(0x578c7179ba81e1bc20ab8,31,47),(0x234a396d8a1e82fc7814f0,32,36),(0x9f9cd7054007642b79e4c,32,56),(0x43ba0817002d55972ee0,33,56),(0x1a555cffa4739a1bec9bf6,36,52),(0x2a9ae86f415f8eb07c6b66,36,53),(0x926382b63939e4e1acc2,38,55),(0x2117e1dcc3c0c360e0377,38,57),(0x345574b15ae22a22cbe06,39,46),(0xa248e721b8ef4754158a,39,49),(0xad9d308ee233cc172ff9,39,52),(0x1b676f80ac231e22f07fd,39,53),(0x1247520fd774476c3a7,40,40),(0x748beb4f3463c25f28d3,40,45),(0x6777edf06d6cc1570586,40,46),(0x18c28c93bbef025f79470,40,49),(0x2b294710eea75d8fb53ea,44,46),(0x698549da8e34933d483b3,44,47),(0xc2900902cf22c2f3b6b5f,44,50),(0x131025e57c4f18e09d565,44,54),(0x583eea944d8d7c2398fe0,45,45),(0x1775ba307c4c2b5b5dba62,45,46),(0x2514b7d16508d444df590,45,50),(0xb3992200a6a4fdc3b25bc,45,54),(0x7027d430d309bae6719bf,45,56),(0x1a468918a34bccb96fb72,46,46),(0x79e17c954f8d9de933690,46,47),(0x5a2fb23a1085ea0a5be4f,46,56),(0x215f9e319b01de05764fa,47,47),(0x1e33b8ba4b30b381b1c9a,47,50),(0x66e7866df2500dcba466a,48,55),(0x6feb50ecdec1034175c6,50,54),(0xaa15af1b4c5942ce465d7,52,53),(0x955af6b8f16462b46f3bc,52,55),(0x142a8343ad78a5b61e177,55,56)]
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
theorem conclusion : AffineWireTree.Solves t1046 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1046

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve1046 : AffineWireTree.Solves t1046 goal := N1046.conclusion
theorem solve1045 : AffineWireTree.Solves t1045 goal := N1045.conclusion
theorem solve1044 : AffineWireTree.Solves t1044 goal := N1044.conclusion
theorem solve1043 : AffineWireTree.Solves t1043 goal := AffineWireTree.combine t1043 l1043 goal solve1044 solve1045
theorem solve1042 : AffineWireTree.Solves t1042 goal := AffineWireTree.combine t1042 l1042 goal solve1043 solve1046
theorem solve1041 : AffineWireTree.Solves t1041 goal := N1041.conclusion
theorem solve1040 : AffineWireTree.Solves t1040 goal := N1040.conclusion
theorem solve1039 : AffineWireTree.Solves t1039 goal := AffineWireTree.combine t1039 l1039 goal solve1040 solve1041
theorem solve1038 : AffineWireTree.Solves t1038 goal := N1038.conclusion
theorem solve1037 : AffineWireTree.Solves t1037 goal := AffineWireTree.combine t1037 l1037 goal solve1038 solve1039
theorem solve1036 : AffineWireTree.Solves t1036 goal := AffineWireTree.combine t1036 l1036 goal solve1037 solve1042
theorem solve1035 : AffineWireTree.Solves t1035 goal := N1035.conclusion
theorem solve1034 : AffineWireTree.Solves t1034 goal := N1034.conclusion
theorem solve1033 : AffineWireTree.Solves t1033 goal := N1033.conclusion
theorem solve1032 : AffineWireTree.Solves t1032 goal := AffineWireTree.combine t1032 l1032 goal solve1033 solve1034
theorem solve1031 : AffineWireTree.Solves t1031 goal := AffineWireTree.combine t1031 l1031 goal solve1032 solve1035
theorem solve1030 : AffineWireTree.Solves t1030 goal := N1030.conclusion
theorem solve1029 : AffineWireTree.Solves t1029 goal := N1029.conclusion
theorem solve1028 : AffineWireTree.Solves t1028 goal := AffineWireTree.combine t1028 l1028 goal solve1029 solve1030
theorem solve1027 : AffineWireTree.Solves t1027 goal := AffineWireTree.combine t1027 l1027 goal solve1028 solve1031
theorem solve1026 : AffineWireTree.Solves t1026 goal := AffineWireTree.combine t1026 l1026 goal solve1027 solve1036
theorem solve1025 : AffineWireTree.Solves t1025 goal := N1025.conclusion
theorem solve1024 : AffineWireTree.Solves t1024 goal := N1024.conclusion
theorem solve1023 : AffineWireTree.Solves t1023 goal := N1023.conclusion
theorem solve1022 : AffineWireTree.Solves t1022 goal := AffineWireTree.combine t1022 l1022 goal solve1023 solve1024
theorem solve1021 : AffineWireTree.Solves t1021 goal := N1021.conclusion
theorem solve1020 : AffineWireTree.Solves t1020 goal := N1020.conclusion
theorem solve1019 : AffineWireTree.Solves t1019 goal := AffineWireTree.combine t1019 l1019 goal solve1020 solve1021
theorem solve1018 : AffineWireTree.Solves t1018 goal := AffineWireTree.combine t1018 l1018 goal solve1019 solve1022
theorem solve1017 : AffineWireTree.Solves t1017 goal := AffineWireTree.combine t1017 l1017 goal solve1018 solve1025
theorem solve1016 : AffineWireTree.Solves t1016 goal := N1016.conclusion
theorem solve1015 : AffineWireTree.Solves t1015 goal := N1015.conclusion
theorem solve1014 : AffineWireTree.Solves t1014 goal := AffineWireTree.combine t1014 l1014 goal solve1015 solve1016
theorem solve1013 : AffineWireTree.Solves t1013 goal := N1013.conclusion
theorem solve1012 : AffineWireTree.Solves t1012 goal := N1012.conclusion
theorem solve1011 : AffineWireTree.Solves t1011 goal := AffineWireTree.combine t1011 l1011 goal solve1012 solve1013
theorem solve1010 : AffineWireTree.Solves t1010 goal := N1010.conclusion
theorem solve1009 : AffineWireTree.Solves t1009 goal := N1009.conclusion
theorem solve1008 : AffineWireTree.Solves t1008 goal := AffineWireTree.combine t1008 l1008 goal solve1009 solve1010
theorem solve1007 : AffineWireTree.Solves t1007 goal := AffineWireTree.combine t1007 l1007 goal solve1008 solve1011
theorem solve1006 : AffineWireTree.Solves t1006 goal := AffineWireTree.combine t1006 l1006 goal solve1007 solve1014
theorem solve1005 : AffineWireTree.Solves t1005 goal := N1005.conclusion
theorem solve1004 : AffineWireTree.Solves t1004 goal := N1004.conclusion
theorem solve1003 : AffineWireTree.Solves t1003 goal := N1003.conclusion
theorem solve1002 : AffineWireTree.Solves t1002 goal := AffineWireTree.combine t1002 l1002 goal solve1003 solve1004
theorem solve1001 : AffineWireTree.Solves t1001 goal := AffineWireTree.combine t1001 l1001 goal solve1002 solve1005
theorem solve1000 : AffineWireTree.Solves t1000 goal := AffineWireTree.combine t1000 l1000 goal solve1001 solve1006
theorem solve999 : AffineWireTree.Solves t999 goal := N999.conclusion
theorem solve998 : AffineWireTree.Solves t998 goal := N998.conclusion
theorem solve997 : AffineWireTree.Solves t997 goal := AffineWireTree.combine t997 l997 goal solve998 solve999
theorem solve996 : AffineWireTree.Solves t996 goal := N996.conclusion
theorem solve995 : AffineWireTree.Solves t995 goal := AffineWireTree.combine t995 l995 goal solve996 solve997
theorem solve994 : AffineWireTree.Solves t994 goal := AffineWireTree.combine t994 l994 goal solve995 solve1000
theorem solve993 : AffineWireTree.Solves t993 goal := AffineWireTree.combine t993 l993 goal solve994 solve1017
theorem solve992 : AffineWireTree.Solves t992 goal := AffineWireTree.combine t992 l992 goal solve993 solve1026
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
    have v894 : Valid t894 x := by
      refine push_valid 38 t704 ⟨negLinear l704, true⟩ x v704 ?_
      change 0 < evalLinear (negLinear l704) x
      rw [evalLinear_neg, e704]
      exact neg_pos.mpr (hneg 5793 (by decide))
    have e894 : evalLinear l894 x = signedMass w 3417 := eval_mask w 3417 l894 (by decide +kernel)
    have v992 : Valid t992 x := by
      refine push_valid 38 t894 ⟨negLinear l894, true⟩ x v894 ?_
      change 0 < evalLinear (negLinear l894) x
      rw [evalLinear_neg, e894]
      exact neg_pos.mpr (hneg 3417 (by decide))
    exact solve992 x (fun j => hw.nonneg _) (weights_mass w hw) v992
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := W113Vega13.PhysicalCase.solution
